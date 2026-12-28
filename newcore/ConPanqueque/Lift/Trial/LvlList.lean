import ConPanqueque.Lift.Trial.LvlInst
import ConPanqueque.Lift.Trial.MemoPut
import ConPanqueque.Lift.Trial.BigTrim
import ConPanqueque.Lift.Loops

/-!
# Trial: `ll_mk`

**`ll_mk_wp`**: the list of the n ids at `p`: its id if it is stored, a new row if it is not.
-/

namespace ConPanqueque.Lift.Lvl
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Big (home_bw or_bw bw bw_toNat)
open ConPanqueque.Lift.Memo (slot4 slot4_toNat align8_toNat ld32_congr addK ne_of_toNat relName lo32_small pair pair_toNat pair_hi pair_lo pair_inj)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open ConLeche
open NM.L2 (Atoms)

variable {σ : Type}

/-! ### The probe of a table of words, for a word that stands for an equal one -/

theorem retag {home : W → Nat} {slots : List (Option W)} (h : OA.Inv id home slots) (x0 : W) (E : W → Prop) [DecidablePred E]
    (h1 : ∀ y, E y → home y = home x0) (h2 : ∀ y y', E y → E y' → y = y') (h3 : ∀ j : Nat, slots[j]? ≠ some (some x0)) :
    OA.Inv (fun y => if E y then x0 else y) home slots := by
  have e : ∀ y, home (if E y then x0 else y) = home y := fun y => by
    split
    · rename_i q; exact (h1 y q).symm
    · rfl
  refine ⟨h.home_lt, fun j x hx => ?_, fun j j' x x' hx hx' q => ?_, h.free⟩
  · rw [e]; exact h.reach j x hx
  · split at q <;> split at q
    · rename_i q1 q2; obtain rfl := h2 _ _ q1 q2; exact h.uniq j j' x x hx hx' rfl
    · exact absurd (q ▸ hx') (h3 j')
    · exact absurd (q ▸ hx) (h3 j)
    · exact h.uniq j j' x x' hx hx' q

theorem probe_same {key key' : W → W} {slots : List (Option W)} {h : Nat} {k : W}
    (e : ∀ (j : Nat) y, slots[j]? = some (some y) → (key y = k ↔ key' y = k)) :
    ∀ f d, OA.probe key slots h k f d = OA.probe key' slots h k f d
  | 0, _ => rfl
  | f + 1, d => by
    rw [OA.probe, OA.probe]
    split
    · rfl
    · rfl
    · rename_i x hx
      by_cases c : key x = k
      · rw [ite_eq_left c, ite_eq_left ((e _ x hx).mp c)]
      · rw [ite_eq_right c, ite_eq_right fun q => c ((e _ x hx).mpr q)]; exact probe_same e f (d + 1)

theorem home_pair {h : W} {i i' bits : Nat} (h1 : h.toNat < 2 ^ 32) (h2 : i < 2 ^ 32) (h3 : i' < 2 ^ 32) (hb : bits ≤ 28) :
    T8.home8 bits (pair h (nw i)) = T8.home8 bits (pair h (nw i')) := by
  have k : ∀ i, i < 2 ^ 32 → T8.home8 bits (pair h (nw i)) = h.toNat / 2 ^ (32 - bits) := fun i hi => by
    rw [T8.home8, BitVec.toNat_ushiftRight, pair_toNat h1 (by rw [nw_toNat hi]; exact hi), nw_toNat hi, Nat.shiftRight_eq_div_pow,
      show 64 - bits = 32 + (32 - bits) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    congr 1; omega
  rw [k i h2, k i' h3]

/-! ### Lists -/

theorem lhash_lt (nm : Bool) (l : List Nat) : (lhash nm l).toNat < 2 ^ 32 := by
  have := BitVec.isLt ((lhash nm l))
  unfold lhash
  dsimp only
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_of_lt_mul (BitVec.isLt _)

theorem lslot_pair (k : LsK) (j : Nat) : lslot k j = pair (lhash k.nm k.l) (nw j) := rfl

theorem LsRow.bytes {C : Ctx} {m : W → W} {a : Atoms} {j : Nat} {k : LsK} (h : LsRow C m a j k) (hj : j < 2 ^ 26) :
    ld8 C m (LLA j + 8) = some (if k.nm then 0 else bitL (a.lvls j)) ∧ ld8 C m (LLA j + 9) = some (bitN k.nm) := by
  obtain ⟨e0, e4, e8⟩ := LLA_toNat hj
  obtain ⟨h1, h2⟩ := ld8_of_ld32 (by omega) h.w8
  have e9 : LLA j + 8 + 1 = LLA j + 9 := by rw [BitVec.add_assoc]; rfl
  rw [e9] at h2
  have key : ∀ (b c : Bool), BitVec.ofNat 64 (((if b then 0 else if c then 1 else 0 : W) ||| bitN b <<< (8 : Nat)).toNat % 256) = (if b then 0 else if c then 1 else 0 : W) ∧
      BitVec.ofNat 64 (((if b then 0 else if c then 1 else 0 : W) ||| bitN b <<< (8 : Nat)).toNat / 256 % 256) = bitN b := by decide
  obtain ⟨k1, k2⟩ := key k.nm ((a.lvls j).any Level.hasParam)
  have k1 : BitVec.ofNat 64 (((if k.nm then 0 else bitL (a.lvls j)) ||| bitN k.nm <<< (8 : Nat)).toNat % 256) = if k.nm then 0 else bitL (a.lvls j) := k1
  have k2 : BitVec.ofNat 64 (((if k.nm then 0 else bitL (a.lvls j)) ||| bitN k.nm <<< (8 : Nat)).toNat / 256 % 256) = bitN k.nm := k2
  rw [k1] at h1; rw [k2] at h2
  exact ⟨h1, h2⟩

theorem slot4_LEA {o i : Nat} (h : o + i < 2 ^ 28) : slot4 (LEA o) i = LEA (o + i) := by
  apply BitVec.eq_of_toNat_eq
  have h1 := LEA_toNat (o := o) (by omega)
  have h2 := LEA_toNat h
  rw [slot4_toNat (n := i) (by omega) (Nat.le_refl _)]; omega

theorem LsRow.args {C : Ctx} {m : W → W} {a : Atoms} {j P : Nat} {k : LsK} (h : LsRow C m a j k) (hP : k.off + k.l.length ≤ P) (hP2 : P ≤ 2 ^ 28)
    (h0 : 0 < k.l.length) : ArgsAt C m (LEA k.off) (k.l.map nw) := by
  have e := LEA_toNat (o := k.off) (by omega)
  refine ⟨by omega, by rw [List.length_map]; omega, fun i x hx => ?_⟩
  rw [List.getElem?_map] at hx
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
  have hi := (List.getElem?_eq_some_iff.mp hy).1
  rw [slot4_LEA (by omega)]
  exact (h.el i y hy).1

theorem map_nw_inj : ∀ {l l' : List Nat}, (∀ x ∈ l, x < 2 ^ 32) → (∀ x ∈ l', x < 2 ^ 32) → l.map nw = l'.map nw → l = l'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, e => nomatch e
  | _ :: _, [], _, _, e => nomatch e
  | x :: l, y :: l', h, h', e => by
    rw [List.map_cons, List.map_cons] at e
    obtain ⟨e1, e2⟩ := List.cons.inj e
    rw [nw_inj (h x List.mem_cons_self) (h' y List.mem_cons_self) e1,
      map_nw_inj (fun z q => h z (List.mem_cons_of_mem _ q)) (fun z q => h' z (List.mem_cons_of_mem _ q)) e2]

theorem map_lvl_inj {a : Atoms} (hi : ∀ i j, i < a.nl → j < a.nl → a.lvl i = a.lvl j → i = j) :
    ∀ {l l' : List Nat}, (∀ x ∈ l, x < a.nl) → (∀ x ∈ l', x < a.nl) → l.map a.lvl = l'.map a.lvl → l = l'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, e => nomatch e
  | _ :: _, [], _, _, e => nomatch e
  | x :: l, y :: l', h, h', e => by
    rw [List.map_cons, List.map_cons] at e
    obtain ⟨e1, e2⟩ := List.cons.inj e
    rw [hi x y (h x List.mem_cons_self) (h' y List.mem_cons_self) e1,
      map_lvl_inj hi (fun z q => h z (List.mem_cons_of_mem _ q)) (fun z q => h' z (List.mem_cons_of_mem _ q)) e2]

/-- A level list that is not stored has a value that is not. -/
theorem Lists.fresh {C : Ctx} {m m' : W → W} {a : Atoms} {r : Nat → LsK} {P : Nat} (h : Lists C m a r P) (hv : LvRep C m' a) {l : List Nat}
    (hl : ∀ x ∈ l, x < a.nl) (hn : ∀ j, j < a.nls → ¬ ((r j).nm = false ∧ (r j).l = l)) : ∀ j, j < a.nls → a.lvls j ≠ l.map a.lvl := by
  intro j hj e
  rcases h.den j hj with ⟨h1, h2, h3⟩ | ⟨h1, p, h2, h0, h3⟩
  · exact hn j hj ⟨h1, map_lvl_inj hv.ok.inj h2 hl (h3.symm.trans e)⟩
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (fun q => h0 (List.length_eq_zero_iff.mp q))
    rw [h3, hn, List.replicate_succ] at e
    match l, hl, e with
    | [], _, e => exact nomatch e
    | x :: l, hl, e =>
      rw [List.map_cons] at e
      have e1 := (List.cons.inj e).1
      obtain ⟨t, x', y, -, -, -, hd⟩ := hv.row (hl x List.mem_cons_self) (by rw [← e1]; exact nofun)
      rw [← e1] at hd
      rcases hd with ⟨-, -, -, q⟩ | ⟨-, -, -, q⟩ | ⟨-, -, -, q⟩ | ⟨-, -, -, q⟩
      · exact nomatch q
      · exact nomatch q
      · exact nomatch q
      · exact h2 x' (Level.param.inj q).symm

/-- What `ll_mk` may write. -/
def LlOwn (q : W) : Prop := q.toNat = 68719476760 ∨ q.toNat = 68719476768 ∨ (91268055040 ≤ q.toNat ∧ q.toNat < 93415538688) ∨ T8.Own nLL.d nLL.p 26 q

theorem LlOwn.ls {q : W} (h : LlOwn q) : LsOwn q := by
  rcases h with h | h | h | h
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inr (.inl (by omega))
  · exact .inr (.inr h)

theorem LLt {q : W} (h : T8.Own nLL.d nLL.p 26 q) : (68719480896 ≤ q.toNat ∧ q.toNat < 68719480960) ∨ (162135015424 ≤ q.toNat ∧ q.toNat < 163208757248) := by
  have e3 : nLL.d.toNat = 68719480896 := rfl
  have e4 : nLL.p.toNat = 162135015424 := rfl
  unfold T8.Own at h; omega

/-- Nothing but the index changes. -/
theorem Lists.reindex {C : Ctx} {m m' : W → W} {a : Atoms} {r : Nat → LsK} {P : Nat} (h : Lists C m a r P) (h26 : a.nls < 2 ^ 26)
    (e : ∀ q, ¬ T8.Own nLL.d nLL.p 26 q → m' q = m q)
    (ht : T8.Set8 C m' nLL.d nLL.p 26 (fun x => ∃ j, 0 < j ∧ j < a.nls ∧ x = lslot (r j) j) (a.nls - 1)) : Lists C m' a r P := by
  have hc := h.cap
  refine { h with
    cnt := (e _ fun q => by have := LLt q; revert this; decide).trans h.cnt
    fil := (e _ fun q => by have := LLt q; revert this; decide).trans h.fil
    rows := fun j hj => (h.rows j hj).frame (by omega) (h.room j hj) hc.2 rfl fun b b1 b2 => ld32_congr b1 (e _ fun q => by
      have := LLt q; rw [align8_toNat] at this; omega)
    tab := ht }

/-- A list more. -/
def pushLs (a : Atoms) (V : List Level) : Atoms := { a with nls := a.nls + 1, lvls := fun j => if j = a.nls then V else a.lvls j }

theorem pushLs_ext (a : Atoms) (V : List Level) : a.Ext (pushLs a V) :=
  ⟨Nat.le_refl _, fun _ _ => rfl, Nat.le_succ _, fun j hj => ite_eq_right (Nat.ne_of_lt hj), Nat.le_refl _, fun _ _ => rfl, rfl, fun _ _ h => ⟨h, rfl⟩⟩

theorem bitL_snoc (Ls : List Level) (L : Level) : bitL (Ls ++ [L]) = bitL Ls ||| bitP L := by
  unfold bitL bitP
  rw [List.any_append, List.any_cons, List.any_nil, Bool.or_false]
  cases Ls.any Level.hasParam <;> cases L.hasParam <;> decide

theorem off4_shl {n : Nat} (h : n < 2 ^ 32) : nw n <<< (2 : Nat) = off4 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, nw_toNat h, Nat.shiftLeft_eq, off4_toNat (by omega)]; omega

/-! ### `ll_mk` -/

/-- What `ll_mk` answers: an old list, or a new one. -/
def LlPost (C : Ctx) (a : Atoms) (r : Nat → LsK) (P : Nat) (nmf : Bool) (l : List Nat) (V : List Level) (s : St σ) (w : W) (s' : St σ) : Prop :=
  SameF s.ffi s'.ffi ∧ (∀ q, ¬ LlOwn q → s'.mem q = s.mem q) ∧
    ((∃ j, j < a.nls ∧ (r j).nm = nmf ∧ (r j).l = l ∧ w = nw j ∧ Lists C s'.mem a r P) ∨
      ((∀ j, j < a.nls → ¬ ((r j).nm = nmf ∧ (r j).l = l)) ∧ w = nw a.nls ∧ ∃ r' P', P' < 2 ^ 28 ∧ (∀ j, j < a.nls → r' j = r j) ∧
        a.nls + 1 < 2 ^ 26 ∧ Lists C s'.mem (pushLs a V) r' P'))

/-- The same, with the row of the new list. -/
def LlPostN (C : Ctx) (a : Atoms) (r : Nat → LsK) (P : Nat) (nmf : Bool) (l : List Nat) (V : List Level) (s : St σ) (w : W) (s' : St σ) : Prop :=
  SameF s.ffi s'.ffi ∧ (∀ q, ¬ LlOwn q → s'.mem q = s.mem q) ∧
    ((∃ j, j < a.nls ∧ (r j).nm = nmf ∧ (r j).l = l ∧ w = nw j ∧ Lists C s'.mem a r P) ∨
      ((∀ j, j < a.nls → ¬ ((r j).nm = nmf ∧ (r j).l = l)) ∧ w = nw a.nls ∧ ∃ r' P', P' < 2 ^ 28 ∧ (∀ j, j < a.nls → r' j = r j) ∧
        a.nls + 1 < 2 ^ 26 ∧ ((r' a.nls).nm = nmf ∧ (r' a.nls).l = l) ∧ Lists C s'.mem (pushLs a V) r' P'))

theorem ll_mk_wpN {C : Ctx} {X : MlS → W → St σ → Prop} (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} {a : Atoms}
    {r : Nat → LsK} {P : Nat} (hl : Lists C s.mem a r P) (h26 : a.nls < 2 ^ 26) (hv : LvRep C s.mem a) (hf : DropOk s.ffi relName)
    {nmf : Bool} {l : List Nat} {p : W} (hp : ArgsAt C s.mem p (l.map nw)) (h0 : 0 < l.length) (hlen : l.length < 2 ^ 28)
    (h32 : ∀ x ∈ l, x < 2 ^ 32) (hap : 94489280512 ≤ p.toNat ∧ (p.toNat + 4 * l.length ≤ 148176371712 ∨ (171798691840 ≤ p.toNat ∧ p.toNat + 4 * l.length ≤ 335007449088))) {V : List Level}
    (hden : LsDen a V ⟨nmf, l, P⟩) (hV : nmf = true → ∀ j, j < a.nls → a.lvls j ≠ V) :
    wp (Nm.l_ll_mk C p (nw l.length) (bitN nmf)) (LlPostN C a r P nmf l V s) X s := by
  have hcap := hl.cap
  have hpos := hl.pos
  have hL := layLL hD
  unfold Nm.l_ll_mk
  show wp (Nm.s_ll_mk C _ _ _).1 _ _ _
  dsimp only [Nm.s_ll_mk]
  refine wp_ite (fun q => ?_) fun _ => wp_retS ?_
  · exact absurd (nw_inj (b := 0) (by omega) (by decide) q) (by omega)
  -- the hash
  obtain ⟨z0, hz0⟩ : ∃ z0, z0 = (nw l.length ||| bitN nmf <<< (40 : Nat)) * 11400714819323198485 := ⟨_, rfl⟩
  rw [← hz0]
  have pn : p + nw l.length <<< (2 : Nat) = slot4 p l.length := by rw [off4_shl (by omega)]; rfl
  have hpt : ∀ j, j ≤ l.length → (slot4 p j).toNat = p.toNat + 4 * j := fun j hj => hp.toNat (by rw [List.length_map]; exact hj)
  have pw : ∀ q : W, 94489280512 ≤ q.toNat → (q.toNat < 148176371712 ∨ 171798691840 ≤ q.toNat) → ¬ T8.Own nLL.d nLL.p 26 q := fun q q1 q2 h => by
    have := LLt h; omega
  let hh := lhash nmf l
  obtain ⟨hp1, hhp1⟩ : ∃ hp1 : W, hp1 = if nmf then 0 else bitL (l.map a.lvl) := ⟨_, rfl⟩
  have hpV : hp1 = if nmf then 0 else bitL V := by
    rw [hhp1]
    rcases hden with ⟨h1, -, h3⟩ | ⟨h1, -⟩
    · rw [h3]
    · have h1 : nmf = true := h1
      rw [h1]; rfl
  obtain ⟨z1, hz1⟩ : ∃ z1, z1 = (l.map nw).foldl lstep z0 := ⟨_, rfl⟩
  have hzh : ((z1 ^^^ z1 >>> (29 : Nat)) * 1609587929392839161) >>> (32 : Nat) = lhash nmf l := by rw [hz1, hz0]; rfl
  refine wp_seqI (fun vs s' => vs = [hp1, z1, p, nw l.length, bitN nmf] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) (wp_popS ?_) ?_
  · rw [pn]
    refine wp_while (fun vs s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∃ j, j ≤ l.length ∧
      vs = [slot4 p l.length, slot4 p j, if nmf then 0 else bitL ((l.take j).map a.lvl), ((l.take j).map nw).foldl lstep z0, p, nw l.length, bitN nmf]) ?_
      ⟨rfl, rfl, 0, Nat.zero_le _, by
        have e1 : slot4 p 0 = p := by simp [slot4]
        have e2 : (if nmf then (0 : W) else bitL []) = 0 := by cases nmf <;> rfl
        rw [e1, List.take_zero, List.map_nil, e2]; rfl⟩
    rintro vs s1 ⟨e1, e2, j, hj, rfl⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    have hlt : (slot4 p j < slot4 p l.length) ↔ j < l.length := by
      rw [BitVec.lt_def, hpt j hj, hpt _ (Nat.le_refl _)]; omega
    refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
    · have hj' : j = l.length := by
        by_cases c : j < l.length
        · rw [ite_eq_left (hlt.mpr c)] at q; exact absurd q (by decide)
        · omega
      refine ⟨?_, e1, e2⟩
      rw [hj', List.take_length, hhp1, hz1]; rfl
    have hj' : j < l.length := by
      by_cases c : j < l.length
      · exact c
      · rw [ite_eq_right (fun z => c (hlt.mp z))] at q; exact absurd rfl q
    obtain ⟨x, hx⟩ : ∃ x, l[j]? = some x := ⟨_, List.getElem?_eq_getElem hj'⟩
    have m1 : s1.dec.mem = s.mem := e1
    have tk : l.take (j + 1) = l.take j ++ [x] := by rw [List.take_add_one, hx]; rfl
    have hrd := hp.rd j (nw x) (by rw [List.getElem?_map, hx]; rfl)
    have qn : slot4 p j + 4 = slot4 p (j + 1) := by
      apply BitVec.eq_of_toNat_eq
      have e4 : (slot4 p j + 4).toNat = (slot4 p j).toNat + 4 := addK (slot4 p j) 4 (by have := hpt j hj; omega)
      rw [e4, hpt j hj, hpt _ hj']; omega
    refine wp_ev (a := nw x) (by rw [m1]; exact hrd) (wp_popS ?_)
    refine wp_seqI (fun vs s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ vs = [nw x, slot4 p l.length, slot4 p j,
      if nmf then 0 else bitL ((l.take (j + 1)).map a.lvl), ((l.take (j + 1)).map nw).foldl lstep z0, p, nw l.length, bitN nmf]) ?_ ?_
    · have hh : ((l.take (j + 1)).map nw).foldl lstep z0 = lstep (((l.take j).map nw).foldl lstep z0) (nw x) := by
        rw [tk, List.map_append, List.foldl_append]; rfl
      rw [hh]
      cases hn : nmf with
      | true => exact wp_ite (fun q => absurd q (by decide)) fun _ => wp_pure ⟨e1, e2, rfl⟩
      | false =>
        refine wp_ite (fun _ => ?_) fun q => absurd rfl q
        have hxl : x < a.nl := by
          rcases hden with ⟨-, h2, -⟩ | ⟨h1, -⟩
          · exact h2 x (List.mem_of_getElem? hx)
          · exact absurd (hn.symm.trans h1) (by decide)
        obtain ⟨fl, a1, -, a3, -⟩ := hv.flags hxl
        refine wp_ev (a := fl) (by rw [m1]; exact a1) (wp_pure ⟨e1, e2, ?_⟩)
        rw [tk, List.map_append, List.map_cons, List.map_nil, bitL_snoc, ← a3]; rfl
    · rintro vs s2 ⟨w1, w2, rfl⟩
      refine wp_pure ⟨w1, w2, j + 1, hj', ?_⟩
      show [slot4 p l.length, slot4 p j + 4, _, _, p, nw l.length, bitN nmf] = _
      rw [qn]
  rintro vs ⟨m1, c1, f1⟩ ⟨rfl, e1, e2⟩
  obtain rfl : m1 = s.mem := e1
  obtain rfl : f1 = s.ffi := e2
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
  rw [hzh]
  -- room in the index
  obtain ⟨ib, b, nb, bits, slots, hR, hld, hcnt, hA⟩ := hl.tab
  have q26 := hR.le; have q3 := hR.lo; have qi := hR.il
  obtain ⟨pw1, pw2, pw3⟩ := hR.pows
  have pwb : 2 ^ (bits - 1) ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) (by omega)
  refine wp_ev (a := BitVec.ofNat 64 (OA.load slots)) ((hL.rd _ (k := 24) (by decide) (by decide)).trans (congrArg some hR.desc.d3))
    (wp_ev (a := BitVec.ofNat 64 (2 ^ (bits - 1))) ((hL.rd _ (k := 32) (by decide) (by decide)).trans (congrArg some hR.desc.d4)) (wp_popS ?_))
  refine wp_seqI (fun vs s' => vs = [lhash nmf l, hp1, (z1 ^^^ z1 >>> (29 : Nat)) * 1609587929392839161, p, nw l.length, bitN nmf] ∧ SameF s.ffi s'.ffi ∧
    (∀ q, ¬ T8.Own nLL.d nLL.p 26 q → s'.mem q = s.mem q) ∧ ∃ b nb bits slots, T8.Rep C s'.mem nLL.d nLL.p 26 ib b nb bits slots ∧
      OA.load slots < 2 ^ (bits - 1) ∧ a.nls - 1 = OA.load slots ∧
      ∀ x, (∃ j, 0 < j ∧ j < a.nls ∧ x = lslot (r j) j) ↔ ∃ j : Nat, slots[j]? = some (some x)) ?_ ?_
  · refine wp_ite (fun _ => ?_) fun q => wp_pure ⟨rfl, .refl _, fun _ _ => rfl, b, nb, bits, slots, hR, ?_, hcnt, hA⟩
    · refine wp_call ((T8.itab_grow_wp (s := St.dec ⟨s.mem, c1, s.ffi⟩) hX hL hR hld hf).imp ?_ fun _ _ _ x => wp_throw x)
      rintro _ s2 ⟨y1, ⟨sl, y2, y3, y4⟩, y5⟩
      have hb1 : bits + 1 - 1 = bits := by omega
      exact wp_pure ⟨rfl, y1, y5, nb, b, bits + 1, sl, y2, by rw [hb1, y3]; omega, hcnt.trans y3.symm, fun x => (hA x).trans (y4 x).symm⟩
    · have q : ¬ (BitVec.ofNat 64 (2 ^ (bits - 1))).toNat ≤ (BitVec.ofNat 64 (OA.load slots)).toNat := q
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at q; omega
  clear hR hld hcnt hA pw1 pw2 pw3 pwb q26 q3 qi
  clear b nb bits slots
  rintro vs ⟨m1, c2, f1⟩ ⟨rfl, hf1, hm1, b, nb, bits, slots, hR, hld, hcnt, hA⟩
  have hf1 : SameF s.ffi f1 := hf1
  have hm1 : ∀ q, ¬ T8.Own nLL.d nLL.p 26 q → m1 q = s.mem q := hm1
  have hR : T8.Rep C m1 nLL.d nLL.p 26 ib b nb bits slots := hR
  have q26 := hR.le; have q3 := hR.lo; have qi := hR.il
  obtain ⟨pw1, pw2, pw3⟩ := hR.pows
  have pwb : 2 ^ (bits - 1) ≤ 2 ^ 25 := Nat.pow_le_pow_right (by decide) (by omega)
  have hl1 : Lists C m1 a r P := hl.reindex h26 hm1 ⟨ib, b, nb, bits, slots, hR, Nat.le_of_lt hld, hcnt, hA⟩
  have hp1' : ArgsAt C m1 p (l.map nw) := hp.congr fun q q1 q2 q3 => ld32_congr q1 (hm1 _ (by
    rw [List.length_map] at q3
    have := align8_toNat q; exact pw _ (by omega) (by omega)))
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  have hsh : (BitVec.ofNat 64 (64 - bits)).toNat = 64 - bits := by rw [BitVec.toNat_ofNat]; omega
  refine wp_ev ((hL.rd0 m1).trans (congrArg some hR.desc.d0)) (wp_ev ((hL.rd m1 (k := 8) (by decide) (by decide)).trans (congrArg some hR.desc.d1)) ?_)
  refine wp_ite (fun _ => ?_) fun hn => absurd (by rw [hsh]; omega) hn
  rw [hsh]
  obtain ⟨h', hh'⟩ : ∃ h', h' = (z1 ^^^ z1 >>> (29 : Nat)) * 1609587929392839161 := ⟨_, rfl⟩
  rw [← hh']
  -- the word of the list, if it were new
  have hhl := lhash_lt nmf l
  obtain ⟨x0, hx0⟩ : ∃ x0, x0 = pair (lhash nmf l) (nw a.nls) := ⟨_, rfl⟩
  have nwl : ∀ {i}, i < 2 ^ 32 → (nw i).toNat < 2 ^ 32 := fun {i} hi => by rw [nw_toNat hi]; exact hi
  have hhm : b + lhash nmf l <<< (32 : Nat) >>> (64 - bits) <<< (3 : Nat) = T8.s8 b (T8.home8 bits x0) := by
    have := home_bw (h := (lhash nmf l).toNat) (i := a.nls) (bits := bits) hhl (by omega) (by omega) b
    rw [← or_bw hhl (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    rw [hx0]; exact this
  rw [hhm]
  -- the entry of an equal list
  let E : W → Prop := fun y => ∃ j, 0 < j ∧ j < a.nls ∧ y = lslot (r j) j ∧ (r j).nm = nmf ∧ (r j).l = l
  have hE : ∀ i, 0 < i → i < a.nls → (E (lslot (r i) i) ↔ (r i).nm = nmf ∧ (r i).l = l) := fun i i0 i1 => by
    constructor
    · rintro ⟨j, j0, j1, e, h⟩
      obtain rfl : i = j := nw_inj (by omega) (by omega) (pair_inj (lhash_lt _ _) (nwl (by omega)) (lhash_lt _ _) (nwl (by omega)) e).2
      exact h
    · exact fun h => ⟨i, i0, i1, rfl, h⟩
  have hnew : ∀ (j : Nat) y, slots[j]? = some (some y) → y ≠ x0 := fun j y hy e => by
    obtain ⟨i, i0, i1, e2⟩ := (hA y).mpr ⟨j, hy⟩
    rw [e, hx0] at e2
    have := nw_inj (by omega) (by omega) (pair_inj hhl (nwl (by omega)) (lhash_lt _ _) (nwl (by omega)) e2).2
    omega
  have hI : OA.Inv (fun y => open Classical in if E y then x0 else y) (T8.home8 bits) slots := by
    refine @retag _ _ hR.inv x0 E (fun _ => Classical.propDecidable _) ?_ ?_ fun j q => hnew j x0 q rfl
    · rintro y ⟨j, j0, j1, rfl, h1, h2⟩
      rw [lslot_pair, h1, h2, hx0]; exact home_pair hhl (by omega) (by omega) (by omega)
    · rintro y y' ⟨j, j0, j1, rfl, h1, h2⟩ ⟨j', j0', j1', rfl, h1', h2'⟩
      rw [hl.dis j j' j1 j1' (h1.trans h1'.symm) (h2.trans h2'.symm)]
  refine wp_popS (wp_seqI (fun vs s' => ∃ j, slots[j]? = some none ∧ OA.put id (T8.home8 bits) slots x0 = slots.set j (some x0) ∧
    (∀ i, 0 < i → i < a.nls → ¬ ((r i).nm = nmf ∧ (r i).l = l)) ∧
    vs = [T8.s8 b j, lhash nmf l, hp1, h', p, nw l.length, bitN nmf] ∧ s'.mem = m1 ∧ s'.ffi = f1) ?_ ?_)
  · have hk0 : (open Classical in if E x0 then x0 else x0) = x0 := by split <;> rfl
    refine wp_probeC hI x0 (fun j => [T8.s8 b j, lhash nmf l, hp1, h', p, nw l.length, bitN nmf]) (fun s' => s'.mem = m1 ∧ s'.ffi = f1) ?_ ⟨rfl, rfl⟩
    rintro j o ⟨m2, c3, f2⟩ ⟨e1, e2⟩ ho hprobe
    obtain rfl : m2 = m1 := e1
    obtain rfl : f2 = f1 := e2
    have hj := T8.lt_len hR ho
    obtain ⟨-, nd1⟩ := hR.sides.slot hL (j := j) (by omega)
    refine ⟨1, rfl, fun e => absurd e (by decide), fun _ => ?_⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    refine wp_ev (a := T8.sw o) (by show ld64 C m2 (T8.s8 b j) = _; rw [ld64, ite_eq_left nd1]; exact congrArg some (hR.key j o ho)) (wp_popS ?_)
    cases o with
    | none =>
      refine wp_seqS (wp_ite (fun _ => wp_pure ?_) fun hn => absurd rfl hn)
      have hpr := hprobe fun _ e => nomatch e
      have hno : ∀ (j : Nat) y, slots[j]? = some (some y) → ¬ E y := fun j' y hy hEy => by
        have := OA.probe_hit hI hy
        simp only [hEy, ite_true] at this
        rw [this] at hpr
        exact nomatch (Prod.mk.inj (Option.some.inj hpr)).2
      refine ⟨j, ho, ?_, fun i i0 i1 q => ?_, rfl, rfl, rfl⟩
      · unfold OA.put
        rw [probe_same (key' := fun y => open Classical in if E y then x0 else y) (fun j' y hy => by
          dsimp only [id]; rw [ite_eq_right (hno j' y hy)])]
        dsimp only [id]
        rw [hpr]
      · obtain ⟨j', hj'⟩ := (hA _).mp ⟨i, i0, i1, rfl⟩
        exact hno j' _ hj' ((hE i i0 i1).mpr q)
    | some y =>
      obtain ⟨i, i0, i1, rfl⟩ := (hA y).mpr ⟨j, ho⟩
      have hhi := lhash_lt (r i).nm (r i).l
      have yhi : lslot (r i) i >>> (32 : Nat) = lhash (r i).nm (r i).l := pair_hi hhi (nwl (by omega))
      have ylo : lslot (r i) i &&& 4294967295 = nw i := pair_lo hhi (nwl (by omega))
      have ri := hl1.rows i i1
      have rmi := hl1.room i i1
      have rne : 0 < (r i).l.length := List.length_pos_iff.mpr (hl1.ne i i0 i1)
      refine wp_seqS (wp_ite (fun e => absurd ho (by rw [show lslot (r i) i = 0 from e]; exact hR.ne j)) fun _ => wp_pure ?_)
      show wp _ _ _ _
      have sw1 : T8.sw (some (lslot (r i) i)) = lslot (r i) i := rfl
      simp only [List.getD_cons_zero, List.getD_cons_succ, sw1]
      show wp (PM.seqS (if lslot (r i) i >>> (32 : Nat) = lhash nmf l then _ else _) _) _ _ _
      refine wp_seqI (fun vs s' => vs = [lslot (r i) i, T8.s8 b j, lhash nmf l, hp1, h', p, nw l.length, bitN nmf] ∧ s'.mem = m2 ∧ s'.ffi = f2 ∧
        ¬ ((r i).nm = nmf ∧ (r i).l = l)) ?_ ?_
      · refine wp_ite (fun _ => ?_) fun q => wp_pure ⟨rfl, rfl, rfl, fun ⟨h1, h2⟩ => q (by rw [yhi, h1, h2])⟩
        show wp (PM.ev (fun s => ld32 C s.mem (91268055040 + (lslot (r i) i &&& 4294967295) <<< (4 : Nat) + 4)) _) _ _ _
        rw [ylo]
        refine wp_ev (a := nw (r i).l.length) (by exact ri.w4) ?_
        refine wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, rfl, rfl, fun ⟨h1, h2⟩ => q (by rw [h2])⟩
        have hle : (r i).l.length = l.length := nw_inj (by omega) (by omega) q
        refine wp_ev (a := bitN (r i).nm) (by exact (ri.bytes (by omega)).2) ?_
        refine wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, rfl, rfl, fun ⟨h1, h2⟩ => q (by rw [h1])⟩
        have hnm : (r i).nm = nmf := by
          have : ∀ b c : Bool, bitN b = bitN c → b = c := by decide
          exact this _ _ q
        refine wp_ev (a := nw (r i).off) (by exact ri.w0) (wp_popS ?_)
        have ha1 := ri.args rmi hl1.cap.2 rne
        refine wp_seqI (fun vs s' => ∃ jj f, vs = [f, jj, LEA (r i).off, LLA i, nw i, lslot (r i) i, T8.s8 b j, lhash nmf l, hp1, h', p, nw l.length, bitN nmf] ∧
          s'.mem = m2 ∧ s'.ffi = f2 ∧ ((f = 1 ∧ (r i).l = l) ∨ (f = 0 ∧ (r i).l ≠ l))) ?_ ?_
        · have hmm : ∀ {l1 : List Nat}, (r i).l = l1 → (r i).l.map nw = l1.map nw := fun e => by rw [e]
          refine wp_cmp' (f0 := 1) ha1 hp1' (by rw [List.length_map, List.length_map, hle])
            (fun jj f => [f, jj, LEA (r i).off, LLA i, nw i, lslot (r i) i, T8.s8 b j, lhash nmf l, hp1, h', p, nw l.length, bitN nmf]) rfl
            (fun jj f s => ?_) (fun jj f => rfl) (fun jj f => rfl) (fun e jj c => ⟨jj, 1, rfl, rfl, rfl, .inl ⟨rfl, map_nw_inj (fun x hx => ?_) h32 e⟩⟩)
            (fun e jj c => ⟨jj, 0, rfl, rfl, rfl, .inr ⟨rfl, fun e2 => e (hmm e2)⟩⟩)
          · show some (if jj < nw l.length <<< (2 : Nat) then (1 : W) else 0) = _
            rw [off4_shl (by omega), List.length_map, hle]
          · obtain ⟨k, hk⟩ := List.getElem?_of_mem hx
            exact (ri.el k x hk).2
        · rintro vs ⟨m3, c4, f3⟩ ⟨jj, f, rfl, e1, e2, hor⟩
          obtain rfl : m3 = m2 := e1
          obtain rfl : f3 = f2 := e2
          rcases hor with ⟨rfl, hll⟩ | ⟨rfl, hll⟩
          · refine wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_pure ?_
            exact ⟨hf1, fun q hq => hm1 q fun c => hq (.inr (.inr (.inr c))), .inl ⟨i, i1, hnm, hll, rfl, hl1⟩⟩
          · exact wp_ite (fun _ => wp_pure ⟨rfl, rfl, rfl, fun ⟨_, h2⟩ => hll h2⟩) fun q => absurd rfl q
      · rintro vs ⟨m3, c4, f3⟩ ⟨rfl, e1, e2, hneq⟩
        obtain rfl : m3 = m2 := e1
        obtain rfl : f3 = f2 := e2
        have hkey : (open Classical in if E (lslot (r i) i) then x0 else lslot (r i) i) ≠ x0 := by
          rw [ite_eq_right fun q => hneq ((hE i i0 i1).mp q)]; exact hnew j _ ho
        have hpf := hL.fits
        obtain ⟨f1', f2', f3', f4', f5', f6', f7'⟩ := hR.sides.facts hL
        obtain ⟨x1, x2⟩ := T8.s8_next (b := b) (bits := bits) (i := j) (by omega) hj
        refine wp_ev ((hL.rd m3 (k := 16) (by decide) (by decide)).trans (congrArg some hR.desc.d2)) ?_
        refine wp_ite (fun hq => wp_ev ((hL.rd0 m3).trans (congrArg some hR.desc.d0)) (wp_pure ?_)) fun hq => wp_pure ?_
        · exact ⟨by rw [hR.len]; exact congrArg (fun z => [z, lhash nmf l, hp1, h', p, nw l.length, bitN nmf]) (x1 hq), ⟨rfl, rfl⟩, _, rfl, hkey⟩
        · exact ⟨by rw [hR.len]; exact congrArg (fun z => [z, lhash nmf l, hp1, h', p, nw l.length, bitN nmf]) (x2 hq), ⟨rfl, rfl⟩, _, rfl, hkey⟩
  -- a new row
  rintro vs ⟨m2, c3, f2⟩ ⟨j, hj, hput, hmiss, rfl, e1, e2⟩
  obtain rfl : m2 = m1 := e1
  obtain rfl : f2 = f1 := e2
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  have hc1 := hl1.cap
  have G1 : (68719476760 : W).toNat = 68719476760 := rfl
  have G2 : (68719476768 : W).toNat = 68719476768 := rfl
  have cG1 : C.dom 68719476760 = true := hD.reg.glob _ (by decide) (by decide) (by decide)
  have cG2 : C.dom 68719476768 = true := hD.reg.glob _ (by decide) (by decide) (by decide)
  refine wp_ev (a := nw a.nls) (by show ld64 C m2 68719476760 = _; rw [ld64, ite_eq_left cG1, hl1.cnt])
    (wp_ev (a := nw P) (by show ld64 C m2 68719476768 = _; rw [ld64, ite_eq_left cG2, hl1.fil]) ?_)
  have hPn : nw P + nw l.length = nw (P + l.length) := by
    apply BitVec.eq_of_toNat_eq
    simp only [nw, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hPn]
  refine wp_ite (fun _ => wp_throw (hX _)) fun q => ?_
  have hroom : P + l.length < 2 ^ 28 := by
    have q : ¬ (268435456 : W).toNat ≤ (nw (P + l.length)).toNat := q
    rw [nw_toNat (by omega), show (268435456 : W).toNat = 268435456 from rfl] at q; omega
  have hLE := LEA_toNat (o := P) (by omega)
  have hal : ∀ q : W, (align8 q).toNat = q.toNat / 8 * 8 := align8_toNat
  have dA : ∀ q : W, 91268055040 ≤ q.toNat → q.toNat < 93415538688 → C.dom (align8 q) = true := fun q q1 q2 => by
    have := hal q; exact hD.lv _ (by omega) (by omega) (by omega)
  have sl4 : ∀ i, i < l.length → (slot4 (LEA P) i).toNat = 92341796864 + 4 * (P + i) := fun i hi => by
    rw [slot4_LEA (by omega), LEA_toNat (by omega)]
  refine wp_popS (wp_seqI (fun vs s' => vs = [nw P, nw a.nls, T8.s8 b j, lhash nmf l, hp1, h', p, nw l.length, bitN nmf] ∧ s'.ffi = f2 ∧
    ArgsAt C s'.mem (LEA P) (l.map nw) ∧
    (∀ q : W, q.toNat % 4 = 0 → (q.toNat < 92341796864 + 4 * P ∨ 92341796864 + 4 * (P + l.length) ≤ q.toNat) → ld32 C s'.mem q = ld32 C m2 q) ∧
    (∀ q : W, ¬ (92341796864 ≤ q.toNat ∧ q.toNat < 93415538688) → s'.mem q = m2 q)) (wp_popS ?_) ?_)
  · refine wp_copy (s := ⟨m2, c3, f2⟩) (d := LEA P) hp1' (fun x hx => ?_) (by omega) (by rw [List.length_map]; omega) (fun i hi => ?_)
      (.inr (by rw [List.length_map]; omega))
      (fun jj => [jj, LEA P, nw P, nw a.nls, T8.s8 b j, lhash nmf l, hp1, h', p, nw l.length, bitN nmf]) (fun jj s => ?_) (fun jj => rfl) ?_
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact lo32_small (nwl (h32 y hy))
    · rw [List.length_map] at hi
      have := sl4 i hi
      exact dA _ (by omega) (by omega)
    · show some (if jj < nw l.length <<< (2 : Nat) then (1 : W) else 0) = _
      rw [off4_shl (by omega), List.length_map]
    · intro m3 c4 g1 g2 g3
      rw [List.length_map] at g2 g3
      refine ⟨rfl, rfl, g1, fun q q1 q2 => g2 q q1 (by omega), fun q hq => g3 q fun i hi e => hq ?_⟩
      have := sl4 i hi
      rw [e, hal]; omega
  rintro vs ⟨m3, c4, f3⟩ ⟨rfl, e3, g1, g2, g3⟩
  obtain rfl : f3 = f2 := e3
  have g1 : ArgsAt C m3 (LEA P) (l.map nw) := g1
  have g2 : ∀ q : W, q.toNat % 4 = 0 → (q.toNat < 92341796864 + 4 * P ∨ 92341796864 + 4 * (P + l.length) ≤ q.toNat) → ld32 C m3 q = ld32 C m2 q := g2
  have g3 : ∀ q : W, ¬ (92341796864 ≤ q.toNat ∧ q.toNat < 93415538688) → m3 q = m2 q := g3
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  rw [hPn]
  -- the row and the counters
  obtain ⟨p0, p4, p8⟩ := LLA_toNat h26
  obtain ⟨n1, u1, u2, u3, u4⟩ := st32_frame (C := C) (m := m3) (a := LLA a.nls) (nw P) (by omega) (dA _ (by omega) (by omega))
  obtain ⟨n2, v1, v2, v3, v4⟩ := st32_frame (C := C) (m := n1) (a := LLA a.nls + 4) (nw l.length) (by omega) (dA _ (by omega) (by omega))
  obtain ⟨n3, w1, w2, w3, w4⟩ := st32_frame (C := C) (m := n2) (a := LLA a.nls + 8) (hp1 ||| bitN nmf <<< (8 : Nat)) (by omega) (dA _ (by omega) (by omega))
  obtain ⟨n4, z1', z2, z3, z4⟩ := st64_frame (C := C) (m := n3) (a := 68719476760) (nw a.nls + 1) cG1
  obtain ⟨n5, x1, x2, x3, x4⟩ := st64_frame (C := C) (m := n4) (a := 68719476768) (nw (P + l.length)) cG2
  refine wp_upd (m := n1) (by exact u1) (wp_upd (m := n2) (by exact v1) (wp_upd (m := n3) (by exact w1) (wp_upd (m := n4) (by exact z1')
    (wp_upd (m := n5) (by exact x1) ?_))))
  have q0 := hal (LLA a.nls); have q4 := hal (LLA a.nls + 4); have q8 := hal (LLA a.nls + 8)
  have o64 : ∀ q : W, q.toNat ≠ 68719476760 → q.toNat ≠ 68719476768 → ¬ (91268055040 ≤ q.toNat ∧ q.toNat < 93415538688) → n5 q = m2 q := fun q h1 h2 h3 => by
    rw [x4 q (ne_of_toNat (by omega)), z4 q (ne_of_toNat (by omega)), w4 q (ne_of_toNat (by omega)), v4 q (ne_of_toNat (by omega)),
      u4 q (ne_of_toNat (by omega)), g3 q (by omega)]
  have o32 : ∀ q : W, q.toNat % 4 = 0 → 91268055040 ≤ q.toNat → q.toNat < 93415538688 →
      (q.toNat < 91268055040 + 16 * a.nls ∨ 91268055040 + 16 * a.nls + 16 ≤ q.toNat) → ld32 C n5 q = ld32 C m3 q := fun q h1 h2 h3 h4 => by
    have := hal q
    rw [x3 q h1 (ne_of_toNat (by omega)), z3 q h1 (ne_of_toNat (by omega)), w3 q h1 (ne_of_toNat (by omega)), v3 q h1 (ne_of_toNat (by omega)),
      u3 q h1 (ne_of_toNat (by omega))]
  -- the index
  have hR5 : T8.Rep C n5 nLL.d nLL.p 26 ib b nb bits slots := hR.frame hL fun q hq => by have := LLt hq; exact o64 q (by omega) (by omega) (by omega)
  have x00 : x0 ≠ 0 := fun e => by
    have := congrArg BitVec.toNat (hx0.symm.trans e)
    rw [pair_toNat hhl (nwl (by omega)), nw_toNat (by omega), show (0 : W).toNat = 0 from rfl] at this; omega
  obtain ⟨hR7, hl7, hA7⟩ := hR5.insert hL hld x00 hj hput hnew
  have hjb : j < 2 ^ 26 := by have := T8.lt_len hR hj; omega
  obtain ⟨s1', nd1⟩ := hR.sides.slot hL hjb
  have hpf := hL.fits
  obtain ⟨-, -, b1', -, b3', -⟩ := hR.sides.facts hL
  have d24 : (nLL.d + 24).toNat = 68719480920 := rfl
  have pL : nLL.p.toNat = 162135015424 := rfl
  refine wp_st64 (by exact nd1) ?_
  refine wp_ev (a := BitVec.ofNat 64 (OA.load slots)) ((hL.rd _ (k := 24) (by decide) (by decide)).trans
    (congrArg some ((upd1_ne _ _ (ne_of_toNat (by show (nLL.d + 24).toNat ≠ _; omega))).trans hR5.desc.d3))) ?_
  refine wp_st64 (hD.reg.glob _ (by decide) (by decide) (by decide)) (wp_pure ?_)
  have hld1 : BitVec.ofNat 64 (OA.load slots) + 1 = BitVec.ofNat 64 (OA.load slots + 1) := by rw [BitVec.ofNat_add]; rfl
  obtain ⟨m9, hm9⟩ : ∃ m9, m9 = upd1 (upd1 n5 (T8.s8 b j) x0) (nLL.d + 24) (BitVec.ofNat 64 (OA.load slots + 1)) := ⟨_, rfl⟩
  rw [← hm9] at hR7
  have o9 : ∀ q : W, ¬ T8.Own nLL.d nLL.p 26 q → m9 q = n5 q := fun q hq => by
    have h1 : T8.Own nLL.d nLL.p 26 (T8.s8 b j) := .inr (by omega)
    have h2 : T8.Own nLL.d nLL.p 26 (nLL.d + 24) := .inl (by decide)
    rw [hm9, upd1_ne _ _ fun e => hq (by rw [e]; exact h2), upd1_ne _ _ fun e => hq (by rw [e]; exact h1)]
  have o93 : ∀ q : W, q.toNat % 4 = 0 → 91268055040 ≤ q.toNat → q.toNat < 93415538688 → ld32 C m9 q = ld32 C n5 q := fun q h1 h2 h3 =>
    ld32_congr h1 (o9 _ fun hq => by have := LLt hq; have := hal q; omega)
  have ex : a.Ext (pushLs a V) := pushLs_ext a V
  have hfr : ∀ j, j < a.nls → a.lvls j ≠ V := by
    cases hn : nmf with
    | true => exact hV hn
    | false =>
      rcases hden with ⟨-, h2, h3⟩ | ⟨h1, -⟩
      · have h3 : V = l.map a.lvl := h3
        rw [h3]
        refine hl.fresh hv h2 fun i hi q => ?_
        rcases Nat.eq_zero_or_pos i with rfl | i0
        · rw [hl.r0.2] at q; have := q.2; rw [← this] at h0; exact absurd h0 (by decide)
        · exact hmiss i i0 hi (hn ▸ q)
      · exact absurd (hn.symm.trans h1) (by decide)
  have hmiss' : ∀ i, i < a.nls → ¬ ((r i).nm = nmf ∧ (r i).l = l) := fun i hi q => by
    rcases Nat.eq_zero_or_pos i with rfl | i0
    · rw [hl.r0.2] at q; have := q.2; rw [← this] at h0; exact absurd h0 (by decide)
    · exact hmiss i i0 hi q
  have h26' : a.nls + 1 < 2 ^ 26 := by omega
  obtain ⟨r', hr1, hr2⟩ : ∃ r' : Nat → LsK, r' a.nls = ⟨nmf, l, P⟩ ∧ ∀ j, j ≠ a.nls → r' j = r j :=
    ⟨fun j => if j = a.nls then ⟨nmf, l, P⟩ else r j, ite_eq_left rfl, fun j hj => ite_eq_right hj⟩
  have lvn : (pushLs a V).lvls a.nls = V := ite_eq_left rfl
  have lvo : ∀ i, i ≠ a.nls → (pushLs a V).lvls i = a.lvls i := fun i hi => ite_eq_right hi
  have lo : ∀ k, k < 2 ^ 32 → lo32 (nw k) = nw k := fun k hk => lo32_small (nwl hk)
  show LlPostN C a r P nmf l V s (nw a.nls) ⟨upd1 (upd1 n5 (T8.s8 b j) (lhash nmf l <<< (32 : Nat) ||| nw a.nls)) (nLL.d + 24) (BitVec.ofNat 64 (OA.load slots) + 1), _, _⟩
  rw [hld1, show lhash nmf l <<< (32 : Nat) ||| nw a.nls = x0 from hx0.symm, ← hm9]
  refine ⟨hf1, fun q hq => ?_, .inr ⟨hmiss', rfl, r', P + l.length, by omega, fun i hi => hr2 i (by omega), h26', by rw [hr1]; exact ⟨rfl, rfl⟩, ?_⟩⟩
  · simp only [LlOwn, not_or] at hq
    exact ((o9 q hq.2.2.2).trans (o64 q hq.1 hq.2.1 hq.2.2.1)).trans (hm1 q hq.2.2.2)
  have hsm : ∀ {i}, i < (pushLs a V).nls → i ≠ a.nls → i < a.nls := fun {i} h1 h2 => by
    have h1 : i < a.nls + 1 := h1
    omega
  refine {
    cnt := ?_
    fil := ?_
    pos := Nat.succ_pos _
    cap := ⟨by show a.nls + 1 ≤ _; omega, by omega⟩
    r0 := by rw [hr2 0 (by omega)]; exact hl.r0
    rows := fun i hi => ?_
    den := fun i hi => ?_
    room := fun i hi => ?_
    ne := fun i i0 hi => ?_
    dis := fun i i' hi hi' e1 e2 => ?_
    inj := fun i i' hi hi' e => ?_
    tab := ⟨ib, b, nb, bits, _, hR7, by omega, by show a.nls + 1 - 1 = _; omega, fun x => ?_⟩ }
  · show m9 68719476760 = _
    rw [o9 _ fun hq => by have := LLt hq; omega, x4 _ (ne_of_toNat (by omega)), z2]; exact nw_succ (by omega)
  · show m9 68719476768 = _
    rw [o9 _ fun hq => by have := LLt hq; omega, x2]
  · by_cases e : i = a.nls
    · subst e
      rw [hr1]
      refine ⟨?_, ?_, ?_, fun k y hy => ?_⟩
      · rw [o93 _ (by omega) (by omega) (by omega), x3 _ (by omega) (ne_of_toNat (by omega)), z3 _ (by omega) (ne_of_toNat (by omega)),
          w3 _ (by omega) (ne_of_toNat (by omega)), v3 _ (by omega) (ne_of_toNat (by omega)), u2, lo _ (by omega)]
      · rw [o93 _ (by omega) (by omega) (by omega), x3 _ (by omega) (ne_of_toNat (by omega)), z3 _ (by omega) (ne_of_toNat (by omega)),
          w3 _ (by omega) (ne_of_toNat (by omega)), v2, lo _ (by omega)]
      · rw [o93 _ (by omega) (by omega) (by omega), x3 _ (by omega) (ne_of_toNat (by omega)), z3 _ (by omega) (ne_of_toNat (by omega)), w2, lvn, hpV]
        have key : ∀ b c : Bool, lo32 ((if b then 0 else if c then 1 else 0 : W) ||| bitN b <<< (8 : Nat)) = (if b then 0 else if c then 1 else 0 : W) ||| bitN b <<< (8 : Nat) := by decide
        exact congrArg some (key nmf (V.any Level.hasParam))
      · have hk := (List.getElem?_eq_some_iff.mp hy).1
        have hk : k < l.length := hk
        have el := LEA_toNat (o := P + k) (by omega)
        refine ⟨?_, h32 y (List.mem_of_getElem? hy)⟩
        show ld32 C m9 (LEA (P + k)) = some (nw y)
        rw [o93 _ (by omega) (by omega) (by omega), o32 _ (by omega) (by omega) (by omega) (by omega), ← slot4_LEA (by omega)]
        exact g1.rd k _ (by rw [List.getElem?_map, show l[k]? = some y from hy]; rfl)
    · rw [hr2 i e]
      have hi' := hsm hi e
      refine (hl1.rows i hi').frame (P := P) (by omega) (hl1.room i hi') hc1.2 (lvo i e) fun q q1 q2 => ?_
      rw [o93 q q1 (by omega) (by omega), o32 q q1 (by omega) (by omega) (by omega), g2 q q1 (by omega)]
  · by_cases e : i = a.nls
    · subst e; rw [hr1, lvn]; exact hden.ext ex
    · rw [hr2 i e, lvo i e]; exact (hl.den i (hsm hi e)).ext ex
  · by_cases e : i = a.nls
    · subst e; rw [hr1]; exact Nat.le_refl _
    · rw [hr2 i e]; exact Nat.le_trans (hl.room i (hsm hi e)) (Nat.le_add_right _ _)
  · by_cases e : i = a.nls
    · subst e; rw [hr1]; exact List.length_pos_iff.mp h0
    · rw [hr2 i e]; exact hl.ne i i0 (hsm hi e)
  · by_cases e : i = a.nls <;> by_cases e' : i' = a.nls
    · rw [e, e']
    · subst e; rw [hr1, hr2 i' e'] at e1 e2; exact absurd ⟨e1.symm, e2.symm⟩ (hmiss' i' (hsm hi' e'))
    · subst e'; rw [hr1, hr2 i e] at e1 e2; exact absurd ⟨e1, e2⟩ (hmiss' i (hsm hi e))
    · rw [hr2 i e, hr2 i' e'] at e1 e2; exact hl.dis i i' (hsm hi e) (hsm hi' e') e1 e2
  · by_cases e1 : i = a.nls <;> by_cases e2 : i' = a.nls
    · rw [e1, e2]
    · subst e1; rw [lvn, lvo i' e2] at e; exact absurd e.symm (hfr i' (hsm hi' e2))
    · subst e2; rw [lvn, lvo i e1] at e; exact absurd e (hfr i (hsm hi e1))
    · rw [lvo i e1, lvo i' e2] at e; exact hl.inj i i' (hsm hi e1) (hsm hi' e2) e
  · rw [hA7]
    constructor
    · rintro ⟨i, i0, hi, rfl⟩
      by_cases e : i = a.nls
      · subst e; exact .inl (by rw [hr1, hx0]; rfl)
      · rw [hr2 i e]; exact .inr ((hA _).mp ⟨i, i0, hsm hi e, rfl⟩)
    · rintro (rfl | h)
      · exact ⟨a.nls, hpos, Nat.lt_succ_self _, by rw [hr1, hx0]; rfl⟩
      · obtain ⟨i, i0, i1, rfl⟩ := (hA x).mpr h
        exact ⟨i, i0, Nat.lt_succ_of_lt i1, by rw [hr2 i (by omega)]⟩

theorem ll_mk_wp {C : Ctx} {X : MlS → W → St σ → Prop} (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} {a : Atoms}
    {r : Nat → LsK} {P : Nat} (hl : Lists C s.mem a r P) (h26 : a.nls < 2 ^ 26) (hv : LvRep C s.mem a) (hf : DropOk s.ffi relName)
    {nmf : Bool} {l : List Nat} {p : W} (hp : ArgsAt C s.mem p (l.map nw)) (h0 : 0 < l.length) (hlen : l.length < 2 ^ 28)
    (h32 : ∀ x ∈ l, x < 2 ^ 32) (hap : 94489280512 ≤ p.toNat ∧ p.toNat + 4 * l.length ≤ 148176371712) {V : List Level}
    (hden : LsDen a V ⟨nmf, l, P⟩) (hV : nmf = true → ∀ j, j < a.nls → a.lvls j ≠ V) :
    wp (Nm.l_ll_mk C p (nw l.length) (bitN nmf)) (LlPost C a r P nmf l V s) X s :=
  (ll_mk_wpN hD hX hl h26 hv hf hp h0 hlen h32 ⟨hap.1, .inl hap.2⟩ hden hV).imp (fun _ _ ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.imp_right fun ⟨g1, g2, r', P', g3, g4, g5, _, g6⟩ => ⟨g1, g2, r', P', g3, g4, g5, g6⟩⟩) fun _ _ _ x => x

end ConPanqueque.Lift.Lvl
#print axioms ConPanqueque.Lift.Lvl.Lists.reindex
#print axioms ConPanqueque.Lift.Lvl.Lists.fresh
#print axioms ConPanqueque.Lift.Lvl.ll_mk_wp
