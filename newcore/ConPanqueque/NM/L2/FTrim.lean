import ConPanqueque.NM.L2.RepF

/-!
# NM/L2/FTrim: trimming a packed frame (U8, L2b): `fr_for` and its shortcut

`eval` builds the frame of a node by trimming a frame with the node's mask (`trimGoI`,
`L2/Eval`); the program does it on the packed row (`fr_make_slow`, `10_store.pk:159-209` at
nm-pancake 552abcc): the mask words are intersected, the entries at the bits kept are copied,
the far list is kept whole or dropped.

* `trimGoI_getD`: slot `i` of a trimmed list is the slot where the mask keeps it;
  `trimGoI_congr`, `trimGoI_self` (a canonical list whose bound slots the mask keeps is its own
  trimming).
* `Mask.ofWord`: the mask a u64 mask word denotes (bits 0–62, and bit 63).
* `selE`, **`fPack_trim`**: the packing of a trimmed list from the packing of the list: the low
  masks intersected, the entries selected bit by bit, the far list kept or dropped.
* `fTrimW`, **`FRep.trim`**: the candidate row `fr_make_slow` hands to `fr_commit` (no new
  binding) holds the trimmed frame.
* `frForP`, **`frForP_ok`**: `fr_for` (`10_store.pk:227-241`), with its shortcut "the node's
  mask word is the frame's and the instance stays: the frame itself" (`frFor_self`: a frame
  trimmed by its own mask is itself, and `internF` of a stored frame is its id), is `frFor`.
* `frRootP_ok`: `fr_root` is `internF ⟨inst, []⟩`.

The frame cache of `fr_make_c` (`FRCB`) is in `L2/RepC`.
-/

namespace NM.L2

/-! ## Slots of a trimmed list -/

theorem take_getD (xs : List Nat) (n i : Nat) :
    (xs.take n).getD i 0 = if i < n then xs.getD i 0 else 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
  split <;> rfl

theorem drop_getD (xs : List Nat) (n i : Nat) : (xs.drop n).getD i 0 = xs.getD (n + i) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- **Slot `i` of a trimmed list**: the slot, where the mask keeps it. -/
theorem trimGoI_getD (m : Mask) : ∀ (xs : List Nat) (k i : Nat),
    (trimGoI m k xs).getD i 0 = if m.keep (k + i) then xs.getD i 0 else 0
  | [], k, i => by simp [trimGoI]
  | x :: xs, k, i => by
    have ih := trimGoI_getD m xs (k + 1)
    rw [trimGoI]
    dsimp only
    by_cases hc : ((trimGoI m (k + 1) xs).isEmpty && (if m.keep k = true then x else 0) == 0) = true
    · rw [ite_eq_left hc]
      simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hc
      cases i with
      | zero =>
        have := hc.2
        simp only [List.getD_nil, Nat.add_zero, List.getD_cons_zero]
        split <;> simp_all
      | succ i =>
        have h := ih i
        rw [hc.1] at h
        simp only [List.getD_nil, List.getD_cons_succ] at h ⊢
        rw [show k + (i + 1) = k + 1 + i by omega]
        exact h
    · rw [ite_eq_right hc]
      cases i with
      | zero => simp
      | succ i =>
        simp only [List.getD_cons_succ]
        rw [show k + (i + 1) = k + 1 + i by omega]
        exact ih i

theorem trimGoI_congr {m m' : Mask} (h : ∀ i, m.keep i = m'.keep i) :
    ∀ (xs : List Nat) (k : Nat), trimGoI m k xs = trimGoI m' k xs
  | [], _ => rfl
  | x :: xs, k => by rw [trimGoI, trimGoI, trimGoI_congr h xs (k + 1), h k]

/-- **A canonical list whose bound slots the mask keeps is its own trimming.** -/
theorem trimGoI_self {m : Mask} {xs : List Nat} (hn : NoTrail xs)
    (h : ∀ i, xs.getD i 0 ≠ 0 → m.keep i = true) : trimGoI m 0 xs = xs :=
  ext_getD _ _ (trimGoI_noTrail m xs 0) hn fun i => by
    rw [trimGoI_getD, Nat.zero_add]
    by_cases hk : m.keep i = true
    · rw [ite_eq_left hk]
    · rw [ite_eq_right hk]
      by_cases hx : xs.getD i 0 = 0
      · exact hx.symm
      · exact absurd (h i hx) hk

theorem NoTrail.drop : ∀ {xs : List Nat} (n : Nat), NoTrail xs → NoTrail (xs.drop n)
  | _xs, 0, h => h
  | [], _ + 1, _ => NoTrail.nil
  | _ :: xs, n + 1, h => NoTrail.drop (xs := xs) n h.tail

/-- Lists with the same slots have the same entries. -/
theorem filter_congr_getD : ∀ (xs ys : List Nat), (∀ i, xs.getD i 0 = ys.getD i 0) →
    xs.filter (· ≠ 0) = ys.filter (· ≠ 0)
  | [], [], _ => rfl
  | [], y :: ys, h => by
    have h0 : y = 0 := by simpa using (h 0).symm
    have := filter_congr_getD [] ys fun i => by simpa using h (i + 1)
    simpa [h0] using this
  | x :: xs, [], h => by
    have h0 : x = 0 := by simpa using h 0
    have := filter_congr_getD xs [] fun i => by simpa using h (i + 1)
    simpa [h0] using this
  | x :: xs, y :: ys, h => by
    have h0 : x = y := by simpa using h 0
    have := filter_congr_getD xs ys fun i => by simpa using h (i + 1)
    rw [h0, List.filter_cons, List.filter_cons, this]

/-! ## The mask of a mask word, and the selection of entries -/

/-- **The mask a u64 mask word denotes**: bits 0–62, and bit 63 as the overflow bit
(`00_defs.pk`: `LOW63`, `OVF`). -/
def Mask.ofWord (nm : Nat) : Mask := ⟨nm % 2 ^ 63, decide (2 ^ 63 ≤ nm)⟩

/-- The slots of `zs` at the bits of `tk`, the others emptied. -/
def keepL : Nat → List Nat → List Nat
  | _, [] => []
  | tk, z :: zs => (if tk % 2 = 1 then z else 0) :: keepL (tk / 2) zs

theorem keepL_getD : ∀ (zs : List Nat) (tk i : Nat),
    (keepL tk zs).getD i 0 = if tk.testBit i then zs.getD i 0 else 0
  | [], tk, i => by simp [keepL]
  | z :: zs, tk, 0 => by
    simp only [keepL, List.getD_cons_zero, Nat.testBit_zero]
    by_cases h : tk % 2 = 1 <;> simp [h]
  | z :: zs, tk, i + 1 => by
    simp only [keepL, List.getD_cons_succ, Nat.testBit_succ]
    exact keepL_getD zs (tk / 2) i

/-- **The entries `fr_make_slow` copies** (`10_store.pk:188-207`): along the bits of the source
mask `sm` (each set bit owns the next entry), the entries at the bits of `tk`. -/
def selE : Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, _ => []
  | _ + 1, _, _, [] => []
  | w + 1, sm, tk, e :: es =>
    if sm % 2 = 1 then (if tk % 2 = 1 then [e] else []) ++ selE w (sm / 2) (tk / 2) es
    else selE w (sm / 2) (tk / 2) (e :: es)

theorem selE_nil : ∀ (w sm tk : Nat), selE w sm tk [] = []
  | 0, _, _ => rfl
  | _ + 1, _, _ => rfl

theorem selE_even {w sm tk : Nat} {es : List Nat} (h : sm % 2 ≠ 1) :
    selE (w + 1) sm tk es = selE w (sm / 2) (tk / 2) es := by
  cases es with
  | nil => rw [selE_nil, selE_nil]
  | cons e es => rw [selE, ite_eq_right h]

theorem selE_zero : ∀ (w tk : Nat) (es : List Nat), selE w 0 tk es = []
  | 0, _, _ => rfl
  | w + 1, tk, es => by
    rw [selE_even (by omega), Nat.zero_div]
    exact selE_zero w (tk / 2) es

theorem selE_eq : ∀ (zs : List Nat) (w tk : Nat), zs.length ≤ w →
    selE w (maskLow zs) tk (zs.filter (· ≠ 0)) = (keepL tk zs).filter (· ≠ 0)
  | [], w, tk, _ => by simp [maskLow, selE_zero, keepL]
  | z :: zs, 0, tk, h => by simp at h
  | z :: zs, w + 1, tk, h => by
    have ih := selE_eq zs w (tk / 2) (by simpa using h)
    have h1 : ((if z = 0 then 0 else 1) + 2 * maskLow zs) / 2 = maskLow zs := by split <;> omega
    rw [maskLow, keepL]
    by_cases hz : z = 0
    · subst hz
      have h2 : ((if (0 : Nat) = 0 then 0 else 1) + 2 * maskLow zs) % 2 ≠ 1 := by simp
      rw [selE_even h2, h1]
      simpa using ih
    · have h2 : ((if z = 0 then 0 else 1) + 2 * maskLow zs) % 2 = 1 := by
        rw [ite_eq_right hz]; omega
      have hf : (z :: zs).filter (· ≠ 0) = z :: zs.filter (· ≠ 0) := by simp [hz]
      rw [hf, selE, ite_eq_left h2, h1, ih]
      by_cases ht : tk % 2 = 1 <;> simp [ht, hz]

/-! ## The packing of a trimmed list -/

/-- **The packing of a trimmed list**, from the packing of the list: the low masks are
intersected; the entries are those at the bits the mask keeps; the far list is kept whole where
the mask has the overflow bit and dropped otherwise. -/
theorem fPack_trim (m : Mask) {xs : List Nat} (hn : NoTrail xs) :
    (fPack (trimGoI m 0 xs)).low = m.low &&& (fPack xs).low ∧
    (fPack (trimGoI m 0 xs)).entries = selE 63 (fPack xs).low m.low (fPack xs).entries ∧
    (fPack (trimGoI m 0 xs)).far = (if m.ovf then (fPack xs).far else []) ∧
    (fPack (trimGoI m 0 xs)).ovf = (m.ovf && (fPack xs).ovf) := by
  have hslot : ∀ i, ((trimGoI m 0 xs).take 63).getD i 0 =
      if i < 63 then (if m.low.testBit i then xs.getD i 0 else 0) else 0 := by
    intro i
    rw [take_getD, trimGoI_getD, Nat.zero_add]
    by_cases hi : i < 63
    · simp only [hi, ↓reduceIte, Mask.keep]
    · simp only [hi, ↓reduceIte]
  have hfar : (trimGoI m 0 xs).drop 63 = if m.ovf then xs.drop 63 else [] := by
    refine ext_getD _ _ ((trimGoI_noTrail m xs 0).drop 63) ?_ fun i => ?_
    · split
      · exact hn.drop 63
      · exact NoTrail.nil
    · rw [drop_getD, trimGoI_getD, Nat.zero_add]
      have hk : m.keep (63 + i) = m.ovf := by
        unfold Mask.keep; rw [ite_eq_right (by omega)]
      rw [hk]
      cases m.ovf
      · simp
      · simp
  refine ⟨?_, ?_, hfar, ?_⟩
  · -- the low mask
    unfold fPack
    dsimp only
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [testBit_maskLow, Nat.testBit_and, testBit_maskLow, hslot, take_getD]
    by_cases hi : i < 63
    · simp only [hi, ↓reduceIte]
      cases m.low.testBit i <;> simp
    · simp only [hi, ↓reduceIte]
      simp
  · -- the entries
    unfold fPack
    dsimp only
    rw [selE_eq (xs.take 63) 63 m.low (by simp; omega)]
    refine filter_congr_getD _ _ fun i => ?_
    rw [hslot, keepL_getD, take_getD]
    by_cases hi : i < 63
    · simp only [hi, ↓reduceIte]
    · simp only [hi, ↓reduceIte]
      split <;> rfl
  · unfold fPack
    dsimp only
    rw [hfar]
    cases m.ovf <;> simp

/-! ## The candidate row of `fr_make_slow` without a new binding -/

/-- **The row `fr_make_slow(src, m, lp, 0, 0)` hands to `fr_commit`** (`10_store.pk:159-209`),
from the row `w` of the source frame and the node's mask word `nm`. -/
def fTrimW (nm : Nat) (lp : Bool) (w : FW) : FW where
  inst := if lp then w.inst else 0
  mask := (nm % 2 ^ 63 &&& w.mask % 2 ^ 63) + (if 2 ^ 63 ≤ nm ∧ w.far ≠ 0 then 2 ^ 63 else 0)
  far := if 2 ^ 63 ≤ nm then w.far else 0
  ents := selE 63 (w.mask % 2 ^ 63) (nm % 2 ^ 63) w.ents

theorem FPk.word_low {p : FPk} (h : p.low < 2 ^ 63) : p.word % 2 ^ 63 = p.low := by
  rw [word_mod (Nat.le_refl 63)]
  exact Nat.mod_eq_of_lt h

theorem FPk.word_ovf {p : FPk} (h : p.low < 2 ^ 63) : (2 ^ 63 ≤ p.word) ↔ p.ovf = true := by
  unfold FPk.word
  cases p.ovf <;> simp <;> omega

/-- The far id of a row is `0` exactly where the far list is empty. -/
theorem FRep.far_zero {cells : Array FCell} (hc : FarOK cells) {w : FW} {fr : FRec}
    (h : FRep cells w fr) : w.far ≠ 0 ↔ (fPack fr.slots).ovf = true := by
  obtain ⟨-, -, -, h4, h5⟩ := h
  have hov : (fPack fr.slots).ovf = !(fPack fr.slots).far.isEmpty := rfl
  rw [hov, ← h5]
  constructor
  · intro h0
    have := hc.ne_nil h4 (Nat.pos_of_ne_zero h0)
    cases hl : farL cells w.far with
    | nil => exact absurd hl this
    | cons _ _ => rfl
  · intro hne h0
    rw [h0, farL_zero] at hne
    exact nomatch hne

/-- **The trimmed row holds the trimmed frame.** -/
theorem FRep.trim {cells : Array FCell} (hc : FarOK cells) {w : FW} {fr : FRec}
    (h : FRep cells w fr) (hn : NoTrail fr.slots) (nm : Nat) (lp : Bool) :
    FRep cells (fTrimW nm lp w)
      ⟨if lp then fr.inst else 0, trimGoI (Mask.ofWord nm) 0 fr.slots⟩ := by
  have hz := h.far_zero hc
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨t1, t2, t3, t4⟩ := fPack_trim (Mask.ofWord nm) hn
  have hlow : w.mask % 2 ^ 63 = (fPack fr.slots).low := by
    rw [h2]; exact FPk.word_low (fPack_low_lt _)
  refine ⟨by simp only [fTrimW]; rw [h1], ?_, ?_, ?_, ?_⟩
  · -- the mask word
    show (nm % 2 ^ 63 &&& w.mask % 2 ^ 63) + (if 2 ^ 63 ≤ nm ∧ w.far ≠ 0 then 2 ^ 63 else 0) =
      (fPack (trimGoI (Mask.ofWord nm) 0 fr.slots)).word
    unfold FPk.word
    rw [t1, t4, hlow]
    congr 1
    by_cases hnm : 2 ^ 63 ≤ nm
    · by_cases hf : w.far ≠ 0
      · simp [Mask.ofWord, hnm, hf, hz.mp hf]
      · have : (fPack fr.slots).ovf = false := by
          cases ho : (fPack fr.slots).ovf with
          | false => rfl
          | true => exact absurd (hz.mpr ho) hf
        simp [Mask.ofWord, hnm, hf, this]
    · simp [Mask.ofWord, hnm]
  · show selE 63 (w.mask % 2 ^ 63) (nm % 2 ^ 63) w.ents = _
    rw [t2, hlow, h3]
    rfl
  · show (if 2 ^ 63 ≤ nm then w.far else 0) < cells.size
    split
    · exact h4
    · exact hc.pos
  · show farL cells (if 2 ^ 63 ≤ nm then w.far else 0) = _
    rw [t3]
    by_cases hnm : 2 ^ 63 ≤ nm
    · simp [Mask.ofWord, hnm, h5]
    · simp [Mask.ofWord, hnm, farL_zero]

/-! ## `fr_for` -/

/-- **A frame trimmed by its own mask word is itself.** -/
theorem trim_own {fr : FRec} (hn : NoTrail fr.slots) :
    trimGoI (Mask.ofWord (fPack fr.slots).word) 0 fr.slots = fr.slots := by
  refine trimGoI_self hn fun i hi => ?_
  have hlt := fPack_low_lt fr.slots
  unfold Mask.keep Mask.ofWord
  dsimp only
  by_cases h63 : i < 63
  · rw [ite_eq_left h63, FPk.word_low hlt]
    show (maskLow (fr.slots.take 63)).testBit i = true
    rw [testBit_maskLow, take_getD, ite_eq_left h63]
    simpa using hi
  · rw [ite_eq_right h63]
    have : (fPack fr.slots).ovf = true := by
      show (!(fr.slots.drop 63).isEmpty) = true
      cases hd : fr.slots.drop 63 with
      | nil =>
        exfalso
        apply hi
        have := drop_getD fr.slots 63 (i - 63)
        rw [hd, show 63 + (i - 63) = i by omega] at this
        simpa using this.symm
      | cons _ _ => rfl
    simpa using (FPk.word_ovf hlt).mpr this

/-- `internF` of a stored frame is its id. -/
theorem internF_stored {s : State} {f : Nat} {fr : FRec} (h : s.frames[f]? = some fr)
    (hnd : ∀ i j : Nat, s.frames[i]? = some fr → s.frames[j]? = some fr → i = j) :
    internF fr s = .ok (f, s) := by
  unfold internF
  rw [findIx_unique h hnd]

/-- **`fr_for(env, n)`** (`10_store.pk:227-241`) from the node's mask word `nm` and its
level-parameter flag: where the mask word is the frame's and the instance stays, the frame
itself; otherwise `fr_commit` of the trimmed row.  (`fr_make_c`'s cache in front of
`fr_make_slow` answers what this computes: `L2/RepC`.) -/
def frForP (home : Nat → FW → Nat) (maxn cap : Nat) (nm : Nat) (lp : Bool) (env : Nat) :
    MP PF Nat := fun p =>
  match p.rows[env]? with
  | none => .error .internal
  | some w =>
    if nm = w.mask ∧ (lp = true ∨ w.inst = 0) then .ok (env, p)
    else frCommitP home maxn cap (fTrimW nm lp w) p

/-- **`fr_for` is `frFor`**, where `nm` is the mask word of the node's mask. -/
theorem frForP_ok {home : Nat → FW → Nat} {homeF : Nat → Nat × Nat → Nat}
    (hh : ∀ n k, 0 < n → home n k < n) {maxn cap : Nat} (hcap : cap ≤ fCap) {p p' : PF}
    {s : State} (hR : RepF home homeF p s) {n env nm f : Nat} {e : NEnt}
    (he : s.nodes[n]? = some e) (hm : ∀ i, e.mask.keep i = (Mask.ofWord nm).keep i)
    (h : frForP home maxn cap nm e.lp env p = .ok (f, p')) :
    ∃ s', frFor env n s = .ok (f, s') ∧ RepF home homeF p' s' ∧ p'.far = p.far := by
  unfold frForP at h
  cases hw : p.rows[env]? with
  | none => rw [hw] at h; exact nomatch h
  | some w =>
    rw [hw] at h
    dsimp only at h
    obtain ⟨fr, hfr⟩ := get_of_lt (show env < s.frames.size by rw [← hR.size]; exact lt_of_get hw)
    obtain ⟨w', hw', hrep⟩ := hR.row env fr hfr
    obtain rfl : w = w' := Option.some.inj (hw.symm.trans hw')
    have hcan := hR.canon env fr hfr
    unfold frFor
    simp only [he, hfr]
    rw [trimGoI_congr hm]
    split at h
    · rename_i hsame
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      obtain ⟨hnm, hinst⟩ := hsame
      have e1 : trimGoI (Mask.ofWord nm) 0 fr.slots = fr.slots := by
        rw [hnm, hrep.2.1]; exact trim_own hcan
      have e2 : (if e.lp = true then fr.inst else 0) = fr.inst := by
        rcases hinst with hl | h0
        · rw [ite_eq_left hl]
        · split
          · rfl
          · rw [← hrep.1, h0]
      rw [e1, e2]
      exact ⟨s, internF_stored hfr (fun i j => hR.nodup i j fr), hR, rfl⟩
    · exact frCommitP_ok hh hcap hR (hrep.trim hR.far.cells hcan nm e.lp)
        (trimGoI_noTrail _ _ _) h

/-- **`fr_for` fails at a capacity, or where `frFor` fails** (no row at `env`). -/
theorem frForP_err {home : Nat → FW → Nat} {homeF : Nat → Nat × Nat → Nat} {maxn cap : Nat}
    {p : PF} {s : State} (hR : RepF home homeF p s) {n env nm : Nat} {lp : Bool} {e : Err}
    (h : frForP home maxn cap nm lp env p = .error e) :
    e = .cap ∨ ∃ e', frFor env n s = .error e' := by
  unfold frForP at h
  cases hw : p.rows[env]? with
  | none =>
    refine .inr ⟨.internal, ?_⟩
    have hn : s.frames[env]? = none := by
      rw [Array.getElem?_eq_none_iff] at hw ⊢
      rw [← hR.size]; exact hw
    unfold frFor
    rw [hn]
    cases s.nodes[n]? <;> rfl
  | some w =>
    rw [hw] at h
    dsimp only at h
    split at h
    · exact nomatch h
    · exact .inl (frCommitP_err h)

/-- **`fr_root(inst)`** (`10_store.pk:156-158`): the frame without slots. -/
def frRootP (home : Nat → FW → Nat) (maxn cap : Nat) (inst : Nat) : MP PF Nat :=
  frCommitP home maxn cap ⟨inst, 0, 0, []⟩

theorem frRootP_ok {home : Nat → FW → Nat} {homeF : Nat → Nat × Nat → Nat}
    (hh : ∀ n k, 0 < n → home n k < n) {maxn cap : Nat} (hcap : cap ≤ fCap) {p p' : PF}
    {s : State} (hR : RepF home homeF p s) {inst f : Nat}
    (h : frRootP home maxn cap inst p = .ok (f, p')) :
    ∃ s', internF ⟨inst, []⟩ s = .ok (f, s') ∧ RepF home homeF p' s' ∧ p'.far = p.far :=
  frCommitP_ok hh hcap hR
    (show FRep p.far.cells ⟨inst, 0, 0, []⟩ ⟨inst, []⟩ from
      ⟨rfl, by simp [fPack, FPk.word, maskLow], by simp [fPack], hR.far.cells.pos,
        by simp [fPack, farL_zero]⟩)
    NoTrail.nil h

end NM.L2

#print axioms NM.L2.fPack_trim
#print axioms NM.L2.FRep.trim
#print axioms NM.L2.frForP_ok
#print axioms NM.L2.frRootP_ok
