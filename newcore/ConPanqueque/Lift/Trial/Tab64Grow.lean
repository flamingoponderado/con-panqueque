import ConPanqueque.Lift.Trial.Tab64

/-!
# Trial: growth of a table with 16-byte slots

`tab_grow` moves the entries one by one into the other area, which was all empty, and clears the
key of each slot it leaves.  `GInv i sl m`: the first `i` slots are moved, and `sl` is what the
new area holds.  `tab_grow_wp`: the map is the same after it.
-/

namespace ConPanqueque.Lift.T64
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Model
open ConPanqueque.Lift.Trial ConPanqueque.Lift.Memo

variable {σ : Type}

theorem load_take_succ {ι : Type} : ∀ (l : List (Option ι)) (i : Nat) o, l[i]? = some o →
    OA.load (l.take (i + 1)) = OA.load (l.take i) + (if o.isSome then 1 else 0)
  | [], i, o, h => by simp at h
  | x :: l, 0, o, h => by
    obtain rfl : x = o := by simpa using h
    cases x <;> simp [OA.load]
  | x :: l, i + 1, o, h => by
    have ih := load_take_succ l i o (by simpa using h)
    rw [List.take_succ_cons, List.take_succ_cons]
    cases x with
    | none => simp only [OA.load]; exact ih
    | some y => simp only [OA.load]; rw [ih]; omega

theorem load_take_le {ι : Type} : ∀ (l : List (Option ι)) (i : Nat), OA.load (l.take i) ≤ OA.load l
  | [], i => by simp [OA.load]
  | x :: l, 0 => by simp [OA.load]
  | x :: l, i + 1 => by
    have ih := load_take_le l i
    rw [List.take_succ_cons]
    cases x <;> simp only [OA.load] <;> omega

/-- The state of the move after `i` slots.  `m0`: the memory before, `m1`: with the new
descriptor. -/
structure GInv (m0 m1 : W → W) (p : W) (cap bits : Nat) (b nb : W) (slots : List (Option (W × W)))
    (i : Nat) (sl : List (Option (W × W))) (m : W → W) : Prop where
  len : sl.length = 2 ^ (bits + 1)
  inv : OA.Inv Prod.fst (home4 (bits + 1)) sl
  load : OA.load sl = OA.load (slots.take i)
  mem : ∀ e, (∃ j : Nat, sl[j]? = some (some e)) ↔ ∃ j : Nat, j < i ∧ slots[j]? = some (some e)
  key : ∀ (j : Nat) o, sl[j]? = some o → m (s16 nb j) = kw o
  val : ∀ (j : Nat) e, sl[j]? = some (some e) → e.1 ≠ 0 ∧ lo32 (m (s16 nb j + 8)) = e.2
  z : ∀ j, 2 ^ (bits + 1) ≤ j → j < 2 ^ cap → m (s16 nb j) = 0
  old0 : ∀ j, j < i → m (s16 b j) = 0
  old : ∀ j, i ≤ j → j < 2 ^ cap → m (s16 b j) = m0 (s16 b j)
  oldv : ∀ j, j < 2 ^ cap → m (s16 b j + 8) = m0 (s16 b j + 8)
  out : ∀ a : W, (a.toNat < p.toNat ∨ p.toNat + 32 * 2 ^ cap ≤ a.toNat) → m a = m1 a

section
variable {C : Ctx} {m0 m1 m m' : W → W} {d p b nb : W} {cap ib bits i : Nat}
  {slots sl : List (Option (W × W))}

/-- An empty slot is passed over. -/
theorem GInv.skip (h : GInv m0 m1 p cap bits b nb slots i sl m)
    (ho : slots[i]? = some none) (hz : m (s16 b i) = 0) :
    GInv m0 m1 p cap bits b nb slots (i + 1) sl m :=
  { h with
    load := by rw [h.load, load_take_succ slots i none ho]; rfl
    mem := fun e => by
      rw [h.mem]
      constructor
      · rintro ⟨j, h1, h2⟩; exact ⟨j, by omega, h2⟩
      · rintro ⟨j, h1, h2⟩
        refine ⟨j, Decidable.byContradiction fun hc => ?_, h2⟩
        obtain rfl : j = i := by omega
        rw [ho] at h2; exact nomatch h2
    old0 := fun j hj => by
      by_cases e : j = i
      · rw [e]; exact hz
      · exact h.old0 j (by omega)
    old := fun j h1 h2 => h.old j (by omega) h2 }

/-- An entry is moved. -/
theorem GInv.move (h : GInv m0 m1 p cap bits b nb slots i sl m) (hL : Lay C d p cap)
    (hS : Sides p cap b nb) (hle : bits + 1 ≤ cap) {e : W × W} (ho : slots[i]? = some (some e))
    (hi : i < 2 ^ bits) (hr : OA.load sl + 1 < sl.length) {j : Nat} (hj : sl[j]? = some none)
    (hput : OA.put Prod.fst (home4 (bits + 1)) sl e = sl.set j (some e))
    (hnew : ∀ (j : Nat) y, sl[j]? = some (some y) → y.1 ≠ e.1) (he : e.1 ≠ 0)
    (w1 : m' (s16 nb j) = e.1) (w2 : lo32 (m' (s16 nb j + 8)) = e.2) (w3 : m' (s16 b i) = 0)
    (hk : ∀ a, a ≠ s16 nb j → a ≠ s16 nb j + 8 → a ≠ s16 b i → m' a = m a) :
    GInv m0 m1 p cap bits b nb slots (i + 1) (sl.set j (some e)) m' := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hS.facts hL
  have hpb : 2 ^ (bits + 1) ≤ 2 ^ cap := Nat.pow_le_pow_right (by decide) hle
  have hp1 : 2 ^ (bits + 1) = 2 * 2 ^ bits := Nat.pow_succ'
  have hjl : j < sl.length := (List.getElem?_eq_some_iff.mp hj).1
  have hjb : j < 2 ^ (bits + 1) := h.len ▸ hjl
  obtain ⟨n1, n2, -, -⟩ := hS.symm.slot hL (j := j) (by omega)
  obtain ⟨o1, o2, -, -⟩ := hS.slot hL (j := i) (by omega)
  have hnb : ∀ k, k < 2 ^ cap → k ≠ j → m' (s16 nb k) = m (s16 nb k) ∧
      m' (s16 nb k + 8) = m (s16 nb k + 8) := fun k hk' hn => by
    obtain ⟨q1, q2, -, -⟩ := hS.symm.slot hL hk'
    exact ⟨hk _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)),
      hk _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega))⟩
  have hb : ∀ k, k < 2 ^ cap → k ≠ i → m' (s16 b k) = m (s16 b k) := fun k hk' hn => by
    obtain ⟨q1, q2, -, -⟩ := hS.slot hL hk'
    exact hk _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega))
  obtain ⟨hI', -, hm⟩ := OA.put_inv h.inv e hr
  rw [hput] at hI' hm
  exact {
    len := by rw [List.length_set]; exact h.len
    inv := hI'
    load := by rw [OA.load_set_none sl j hj, h.load, load_take_succ slots i _ ho]; rfl
    mem := fun x => by
      rw [hm, h.mem]
      constructor
      · rintro (rfl | ⟨-, k, k1, k2⟩)
        · exact ⟨i, by omega, ho⟩
        · exact ⟨k, by omega, k2⟩
      · rintro ⟨k, k1, k2⟩
        by_cases e1 : k = i
        · subst e1; rw [ho] at k2
          exact .inl (Option.some.inj (Option.some.inj k2)).symm
        · obtain ⟨j', hj'⟩ := (h.mem x).mpr ⟨k, by omega, k2⟩
          exact .inr ⟨hnew j' x hj', k, by omega, k2⟩
    key := fun k o hk' => by
      by_cases e1 : j = k
      · subst e1
        rw [OA.get_set_self hjl] at hk'; obtain rfl := Option.some.inj hk'; exact w1
      · rw [OA.get_set_ne e1] at hk'
        have : k < 2 ^ (bits + 1) := h.len ▸ (List.getElem?_eq_some_iff.mp hk').1
        rw [(hnb k (by omega) (Ne.symm e1)).1]; exact h.key k o hk'
    val := fun k x hk' => by
      by_cases e1 : j = k
      · subst e1
        rw [OA.get_set_self hjl] at hk'
        obtain rfl := Option.some.inj (Option.some.inj hk'); exact ⟨he, w2⟩
      · rw [OA.get_set_ne e1] at hk'
        have : k < 2 ^ (bits + 1) := h.len ▸ (List.getElem?_eq_some_iff.mp hk').1
        rw [(hnb k (by omega) (Ne.symm e1)).2]; exact h.val k x hk'
    z := fun k k1 k2 => by rw [(hnb k k2 (by omega)).1]; exact h.z k k1 k2
    old0 := fun k k1 => by
      by_cases e1 : k = i
      · rw [e1]; exact w3
      · rw [hb k (by omega) e1]; exact h.old0 k (by omega)
    old := fun k k1 k2 => by rw [hb k k2 (by omega)]; exact h.old k (by omega) k2
    oldv := fun k k1 => by
      obtain ⟨q1, q2, -, -⟩ := hS.slot hL k1
      rw [hk _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega))]
      exact h.oldv k k1
    out := fun a ha => by
      rw [hk _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega))]
      exact h.out a ha }

/-- What the new descriptor says. -/
structure Desc (m : W → W) (d b nb : W) (bits cap ib n : Nat) : Prop where
  d0 : m d = b
  d1 : m (d + 8) = BitVec.ofNat 64 (64 - bits)
  d2 : m (d + 16) = s16 b (2 ^ bits)
  d3 : m (d + 24) = BitVec.ofNat 64 n
  d4 : m (d + 32) = BitVec.ofNat 64 (2 ^ (bits - 1))
  d5 : m (d + 40) = nb
  d6 : m (d + 48) = BitVec.ofNat 64 ib ||| BitVec.ofNat 64 cap <<< (8 : Nat)
  d7 : m (d + 56) = BitVec.ofNat 64 bits

/-- After the last slot, whatever happened to the words given back. -/
theorem GInv.finish (h0 : Rep C m0 d p cap ib b nb bits slots) (hL : Lay C d p cap)
    (hle : bits + 1 ≤ cap) (hload : OA.load slots ≤ 2 ^ (bits - 1))
    (hD : Desc m1 d nb b (bits + 1) cap ib (OA.load slots))
    (h : GInv m0 m1 p cap bits b nb slots (2 ^ bits) sl m)
    (hz : ∀ c, m c = 0 → m' c = 0)
    (ho : ∀ c : W, (c.toNat < b.toNat ∨ b.toNat + 16 * 2 ^ cap ≤ c.toNat) → m' c = m c) :
    Map64 C m' d p cap (fget bits slots) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := h0.sides.facts hL
  have hpb : 2 ^ (bits + 1) ≤ 2 ^ cap := Nat.pow_le_pow_right (by decide) hle
  obtain ⟨p1, p2, p3⟩ := h0.pows
  have hap := hL.ap; have hdf := hL.d_fits; have hf := hL.fits
  simp only [Apart] at hap
  have hl : OA.load sl = OA.load slots := by
    rw [h.load, List.take_of_length_le (by rw [h0.len]; exact Nat.le_refl _)]
  have dd : ∀ k : Nat, k < 64 → m' (d + BitVec.ofNat 64 k) = m1 (d + BitVec.ofNat 64 k) := fun k hk => by
    have := addK d k (by omega)
    rw [ho _ (by omega)]; exact h.out _ (by omega)
  have dd0 : m' d = m1 d := by rw [ho _ (by omega)]; exact h.out _ (by omega)
  have nn : ∀ j, j < 2 ^ cap → m' (s16 nb j) = m (s16 nb j) ∧ m' (s16 nb j + 8) = m (s16 nb j + 8) :=
    fun j hj => by
      obtain ⟨q1, q2, -, -⟩ := h0.sides.symm.slot hL hj
      exact ⟨ho _ (by omega), ho _ (by omega)⟩
  have hin : ∀ (j : Nat) o, sl[j]? = some o → j < 2 ^ cap := fun j o hj => by
    have : j < 2 ^ (bits + 1) := h.len ▸ (List.getElem?_eq_some_iff.mp hj).1
    omega
  refine ⟨ib, nb, b, bits + 1, sl, {
    lo := h0.lo
    il := by have := h0.il; omega
    le := hle
    sides := h0.sides.symm
    d0 := dd0.trans hD.d0
    d1 := (dd 8 (by decide)).trans hD.d1
    d2 := (dd 16 (by decide)).trans hD.d2
    d3 := by rw [hl]; exact (dd 24 (by decide)).trans hD.d3
    d4 := (dd 32 (by decide)).trans hD.d4
    d5 := (dd 40 (by decide)).trans hD.d5
    d6 := (dd 48 (by decide)).trans hD.d6
    d7 := (dd 56 (by decide)).trans hD.d7
    len := h.len
    inv := h.inv
    key := fun j o hj => by rw [(nn j (hin j o hj)).1]; exact h.key j o hj
    val := fun j e hj => by rw [(nn j (hin j _ hj)).2]; exact h.val j e hj
    z1 := fun j j1 j2 => by rw [(nn j j2).1]; exact h.z j j1 j2
    z2 := fun j hj => hz _ (by
      by_cases e : j < 2 ^ bits
      · exact h.old0 j e
      · rw [h.old j (by omega) hj]; exact h0.z1 j (by omega) hj) }, ?_, ?_⟩
  · rw [hl, Nat.add_sub_cancel]; omega
  · funext k
    unfold fget
    rw [OA.get_congr h0.inv h.inv (fun y => by
      rw [h.mem]
      constructor
      · rintro ⟨j, -, hj⟩; exact ⟨j, hj⟩
      · rintro ⟨j, hj⟩; exact ⟨j, lt_len h0 hj, hj⟩) k]

end

/-- **`tab_grow` keeps the map.** -/
theorem tab_grow_wp {C : Ctx} {X : MlS → W → St σ → Prop} (hX : ∀ s, X (nm [69, 114, 114]) 11 s)
    {s : St σ} {d p b nb : W} {cap ib bits : Nat} {slots : List (Option (W × W))}
    (hL : Lay C d p cap) (h : Rep C s.mem d p cap ib b nb bits slots)
    (hload : OA.load slots ≤ 2 ^ (bits - 1)) (hf : DropOk s.ffi relName) :
    wp (Nm.l_tab_grow C d) (fun _ s' => SameF s.ffi s'.ffi ∧
      Map64 C s'.mem d p cap (fget bits slots) ∧ ∀ a, ¬ Own d p cap a → s'.mem a = s.mem a) X s := by
  have h2 := h.lo; have h3 := h.il; have hc := h.le; have h28 := hL.cap_le
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := h.sides.facts hL
  obtain ⟨p1, p2, p3⟩ := h.pows
  have hap := hL.ap; have hda := hL.d_al; have hdf := hL.d_fits; have hpf := hL.fits
  simp only [Apart] at hap
  have h1w : (1 : W).toNat = 1 := rfl
  have h4w : (4 : W).toNat = 4 := rfl
  have hbits : (BitVec.ofNat 64 bits + 1).toNat = bits + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1w]; omega
  have e6 : s.mem (d + 48) >>> (8 : Nat) = BitVec.ofNat 64 cap := by
    have k : ∀ i, i < 29 → ∀ c, c < 29 →
        (BitVec.ofNat 64 i ||| BitVec.ofNat 64 c <<< (8 : Nat)) >>> (8 : Nat) = BitVec.ofNat 64 c := by
      decide
    rw [h.d6]; exact k ib (by omega) cap (by omega)
  have rd := fun (m : W → W) (k : Nat) h1 h2 => hL.rd m (k := k) h1 h2
  have D : ∀ k : Nat, k % 8 = 0 → k < 64 → C.dom (d + BitVec.ofNat 64 k) = true := fun k k1 k2 => by
    have := addK d k (by omega); exact hL.d_dom _ (by omega) (by omega) (by omega)
  have D0 : C.dom d = true := hL.d_dom _ (by omega) (by omega) (by omega)
  show wp (Nm.s_tab_grow C d).1 _ _ _
  dsimp only [Nm.s_tab_grow]
  refine wp_ev (rd _ 56 (by decide) (by decide)) (wp_ev (rd _ 48 (by decide) (by decide)) ?_)
  rw [show s.mem (d + BitVec.ofNat 64 56) = BitVec.ofNat 64 bits from h.d7,
    show s.mem (d + BitVec.ofNat 64 48) >>> (8 : Nat) = BitVec.ofNat 64 cap from e6]
  refine wp_ite (fun _ => wp_throw (hX _)) fun hle => ?_
  have hlt : bits + 1 ≤ cap := by
    have := hle; rw [BitVec.lt_def, hbits, BitVec.toNat_ofNat] at this; omega
  have hp1 : 2 ^ (bits + 1) = 2 * 2 ^ bits := Nat.pow_succ'
  have hpc : 2 ^ (bits + 1) ≤ 2 ^ cap := Nat.pow_le_pow_right (by decide) hlt
  refine wp_ev (hL.rd0 _) (wp_ev (rd _ 16 (by decide) (by decide)) (wp_ev (rd _ 40 (by decide) (by decide)) ?_))
  rw [h.d0, show s.mem (d + BitVec.ofNat 64 16) = _ from h.d2, show s.mem (d + BitVec.ofNat 64 40) = _ from h.d5]
  have hb5 : (BitVec.ofNat 64 bits + 1 + 4).toNat = bits + 5 := by
    rw [BitVec.toNat_add, hbits, h4w]; omega
  have hb1 : (BitVec.ofNat 64 bits + 1 - 1).toNat = bits := by
    rw [BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  have hsh : (64 - (BitVec.ofNat 64 bits + 1)).toNat = 64 - (bits + 1) := by
    rw [BitVec.toNat_sub, hbits, show (64 : W).toNat = 64 from rfl]; omega
  rw [hb5, hb1, ite_eq_left (by omega), ite_eq_left (by omega)]
  have k16 : nb + (1 : W) <<< (bits + 5) = s16 nb (2 ^ (bits + 1)) := by
    have hp3 : 2 ^ (bits + 5) = 16 * 2 ^ (bits + 1) := by
      rw [show bits + 5 = (bits + 1) + 4 by omega, Nat.pow_add, Nat.mul_comm]
    apply BitVec.eq_of_toNat_eq
    rw [s16, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, h1w,
      Nat.one_shiftLeft, hp3, BitVec.toNat_ofNat]
  rw [k16]
  refine wp_st64 D0 (wp_st64 (D 40 (by decide) (by decide)) (wp_st64 (D 8 (by decide) (by decide))
    (wp_st64 (D 16 (by decide) (by decide)) (wp_st64 (D 32 (by decide) (by decide))
    (wp_st64 (D 56 (by decide) (by decide)) ?_)))))
  dsimp only
  generalize hm1 : upd1 _ (d + 56) _ = m1
  have hD : Desc m1 d nb b (bits + 1) cap ib (OA.load slots) := by
    have up : ∀ (m : W → W) (a w c : W), upd1 m a w c = if c.toNat = a.toNat then w else m c :=
      fun m a w c => by simp only [upd1, BitVec.toNat_inj]
    have d8 : (d + 8).toNat = d.toNat + 8 := addK d 8 (by omega)
    have d16 : (d + 16).toNat = d.toNat + 16 := addK d 16 (by omega)
    have d24 : (d + 24).toNat = d.toNat + 24 := addK d 24 (by omega)
    have d32 : (d + 32).toNat = d.toNat + 32 := addK d 32 (by omega)
    have d40 : (d + 40).toNat = d.toNat + 40 := addK d 40 (by omega)
    have d48 : (d + 48).toNat = d.toNat + 48 := addK d 48 (by omega)
    have d56 : (d + 56).toNat = d.toNat + 56 := addK d 56 (by omega)
    have k8 : 64 - (BitVec.ofNat 64 bits + 1) = BitVec.ofNat 64 (64 - (bits + 1)) := by
      apply BitVec.eq_of_toNat_eq; rw [hsh, BitVec.toNat_ofNat]; omega
    have k32 : (1 : W) <<< bits = BitVec.ofNat 64 (2 ^ (bits + 1 - 1)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, h1w, Nat.one_shiftLeft, BitVec.toNat_ofNat, Nat.add_sub_cancel]
    have k56 : BitVec.ofNat 64 bits + 1 = BitVec.ofNat 64 (bits + 1) := by
      apply BitVec.eq_of_toNat_eq; rw [hbits, BitVec.toNat_ofNat]; omega
    rw [k8, k32, k56] at hm1
    have r3 := h.d3; have r6 := h.d6
    subst hm1
    constructor <;> simp only [up, d8, d16, d24, d32, d40, d48, d56] <;> simp <;>
      first | exact r3 | exact r6
  have qo : ∀ a : W, (a.toNat < d.toNat ∨ d.toNat + 64 ≤ a.toNat) → m1 a = s.mem a := fun a ha => by
    have k : ∀ j : Nat, j < 64 → a ≠ d + BitVec.ofNat 64 j := fun j hj =>
      ne_of_toNat (by rw [addK d j (by omega)]; omega)
    subst hm1
    exact (upd1_ne _ _ (k 56 (by decide))).trans ((upd1_ne _ _ (k 32 (by decide))).trans
      ((upd1_ne _ _ (k 16 (by decide))).trans ((upd1_ne _ _ (k 8 (by decide))).trans
      ((upd1_ne _ _ (k 40 (by decide))).trans (upd1_ne _ _ (ne_of_toNat (by omega)))))))
  clear hm1
  generalize hshv : 64 - (BitVec.ofNat 64 bits + 1) = sh at hsh ⊢
  generalize BitVec.ofNat 64 bits + 1 = b1
  -- the loop over the old slots
  refine wp_retS (wp_seqM (fun vs s' => vs = [s16 b (2 ^ bits), sh, s16 nb (2 ^ (bits + 1)), nb,
      s16 b (2 ^ bits), b, b1, d] ∧ SameF s.ffi s'.ffi ∧
      ∃ sl, GInv s.mem m1 p cap bits b nb slots (2 ^ bits) sl s'.mem) ?_ ?_)
  · refine wp_while (fun vs s' => ∃ i sl, i ≤ 2 ^ bits ∧ vs = [s16 b i, sh, s16 nb (2 ^ (bits + 1)), nb,
        s16 b (2 ^ bits), b, b1, d] ∧ SameF s.ffi s'.ffi ∧
        GInv s.mem m1 p cap bits b nb slots i sl s'.mem) ?_
      ⟨0, List.replicate (2 ^ (bits + 1)) none, Nat.zero_le _, by rw [s16_zero], SameF.refl _, ?_⟩
    · rintro vs ⟨m, c, f⟩ ⟨i, sl, hi, rfl, hff, G⟩
      have hff : SameF s.ffi f := hff
      have G : GInv s.mem m1 p cap bits b nb slots i sl m := G
      have si := s16_toNat (b := b) (j := i) (n := 2 ^ cap) (by omega) (by omega)
      have sN := s16_toNat (b := b) (j := 2 ^ bits) (n := 2 ^ cap) (by omega) (by omega)
      refine ⟨_, rfl, fun h0 => ?_, fun h1 => ?_⟩
      · have : ¬ s16 b i < s16 b (2 ^ bits) := b2w.mp h0
        rw [BitVec.lt_def, si, sN] at this
        obtain rfl : i = 2 ^ bits := by omega
        exact ⟨rfl, hff, sl, G⟩
      have hlt' : s16 b i < s16 b (2 ^ bits) := Decidable.byContradiction fun hn => h1 (b2w.mpr hn)
      rw [BitVec.lt_def, si, sN] at hlt'
      have hib : i < 2 ^ bits := by omega
      obtain ⟨o1, o2, od1, od2⟩ := h.sides.slot hL (j := i) (by omega)
      obtain ⟨o, ho⟩ := OA.get_in (slots := slots) (j := i) (by rw [h.len]; exact hib)
      have hmi : m (s16 b i) = kw o := (G.old i (Nat.le_refl _) (by omega)).trans (h.key i o ho)
      refine wp_ev (a := kw o) (by show ld64 C m (s16 b i) = _; rw [ld64, ite_eq_left od1, hmi]) ?_
      refine wp_popS (wp_seqM (fun vs s' => vs = [kw o, s16 b i, sh, s16 nb (2 ^ (bits + 1)), nb,
        s16 b (2 ^ bits), b, b1, d] ∧ SameF s.ffi s'.ffi ∧
        ∃ sl, GInv s.mem m1 p cap bits b nb slots (i + 1) sl s'.mem) ?_ ?_)
      · cases o with
        | none => exact wp_ite (fun _ => wp_pure ⟨rfl, hff, sl, G.skip ho hmi⟩) fun hn => absurd rfl hn
        | some e =>
          have he : e.1 ≠ 0 := (h.val i e ho).1
          refine wp_ite (fun hn => absurd hn he) fun _ => ?_
          refine wp_ite (fun _ => ?_) fun hn => absurd (by show sh.toNat < 64; rw [hsh]; omega) hn
          have hnew : ∀ (j : Nat) y, sl[j]? = some (some y) → y.1 ≠ e.1 := fun j y hy hk => by
            obtain ⟨j', j1, j2⟩ := (G.mem y).mp ⟨j, hy⟩
            have := h.inv.uniq j' i y e j2 ho hk; omega
          have hroom : OA.load sl + 1 < sl.length := by
            have := load_take_le slots i; rw [G.load, G.len]; omega
          have hstart : nb + (e.1 * GOLD) >>> sh.toNat <<< (4 : Nat) =
              s16 nb (home4 (bits + 1) e.1) := by rw [s16_shift, hsh]; rfl
          refine wp_popS (wp_seqM (fun vs s' => ∃ j, sl[j]? = some none ∧
            OA.put Prod.fst (home4 (bits + 1)) sl e = sl.set j (some e) ∧
            vs = [s16 nb j, e.1, s16 b i, sh, s16 nb (2 ^ (bits + 1)), nb, s16 b (2 ^ bits), b, b1, d] ∧
            s'.mem = m ∧ s'.ffi = f) ?_ ?_)
          · show wp (PM.while _ _ ((nb + (e.1 * GOLD) >>> sh.toNat <<< (4 : Nat)) :: _)) _ _ _
            rw [hstart]
            refine wp_probeC G.inv e.1 (fun j => [s16 nb j, e.1, s16 b i, sh, s16 nb (2 ^ (bits + 1)), nb,
              s16 b (2 ^ bits), b, b1, d]) (fun s' => s'.mem = m ∧ s'.ffi = f) ?_ ⟨rfl, rfl⟩
            rintro j o' ⟨m2, c2, f2⟩ ⟨hm2, hf2⟩ ho' hp
            obtain rfl : m2 = m := hm2
            obtain rfl : f2 = f := hf2
            have G : GInv s.mem m1 p cap bits b nb slots i sl m2 := G
            have hj : j < 2 ^ (bits + 1) := G.len ▸ (List.getElem?_eq_some_iff.mp ho').1
            obtain ⟨n1, n2, nd1, nd2⟩ := h.sides.symm.slot hL (j := j) (by omega)
            refine ⟨kw o', by show ld64 C m2 (s16 nb j) = _; rw [ld64, ite_eq_left nd1, G.key j o' ho'],
              fun hz => ?_, fun hn => ?_⟩
            · cases o' with
              | some y => exact absurd hz (G.val j y ho').1
              | none =>
                exact ⟨j, ho', by rw [OA.put, hp (fun _ e => nomatch e)], rfl, rfl, rfl⟩
            · cases o' with
              | none => exact absurd rfl hn
              | some y =>
                obtain ⟨x1, x2⟩ := s16_next (b := nb) (bits := bits + 1) (i := j) (by omega) hj
                refine wp_ite (fun hq => wp_pure ?_) fun hq => wp_pure ?_
                · exact ⟨by rw [G.len]; exact congrArg (fun z => [z, e.1, s16 b i, sh,
                    s16 nb (2 ^ (bits + 1)), nb, s16 b (2 ^ bits), b, b1, d]) (x1 hq), ⟨rfl, rfl⟩, y, rfl, hnew j y ho'⟩
                · exact ⟨by rw [G.len]; exact congrArg (fun z => [z, e.1, s16 b i, sh,
                    s16 nb (2 ^ (bits + 1)), nb, s16 b (2 ^ bits), b, b1, d]) (x2 hq), ⟨rfl, rfl⟩, y, rfl, hnew j y ho'⟩
          · rintro _ ⟨m2, c2, f2⟩ ⟨j, hj, hput, rfl, hm2, hf2⟩
            obtain rfl : m2 = m := hm2
            obtain rfl : f2 = f := hf2
            have G : GInv s.mem m1 p cap bits b nb slots i sl m2 := G
            have hjb : j < 2 ^ (bits + 1) := G.len ▸ (List.getElem?_eq_some_iff.mp hj).1
            obtain ⟨n1, n2, nd1, nd2⟩ := h.sides.symm.slot hL (j := j) (by omega)
            have n12 : s16 nb j + 8 ≠ s16 nb j := ne_of_toNat (by omega)
            have n13 : s16 b i ≠ s16 nb j := ne_of_toNat (by omega)
            have n23 : s16 b i ≠ s16 nb j + 8 := ne_of_toNat (by omega)
            have n14 : s16 b i + 8 ≠ s16 nb j := ne_of_toNat (by omega)
            refine wp_st64 nd1 (wp_ev (a := m2 (s16 b i + 8)) ?_ (wp_st64 nd2 (wp_st64 od1 (wp_pure
              ⟨rfl, hff, _, G.move hL h.sides hlt ho hib hroom hj hput hnew he ?_ ?_ ?_ ?_⟩))))
            · show ld64 C (upd1 m2 (s16 nb j) e.1) (s16 b i + 8) = _
              rw [ld64, ite_eq_left od2, upd1_ne _ _ n14]
            · show upd1 (upd1 (upd1 m2 (s16 nb j) e.1) (s16 nb j + 8) _) (s16 b i) 0 (s16 nb j) = _
              rw [upd1_ne _ _ n13.symm, upd1_ne _ _ n12.symm, upd1_self]
            · show lo32 (upd1 (upd1 (upd1 m2 (s16 nb j) e.1) (s16 nb j + 8) _) (s16 b i) 0 (s16 nb j + 8)) = _
              rw [upd1_ne _ _ n23.symm, upd1_self, G.oldv i (by omega)]; exact (h.val i e ho).2
            · exact upd1_self _ _ _
            · intro a a1 a2 a3
              show upd1 (upd1 (upd1 m2 (s16 nb j) e.1) (s16 nb j + 8) _) (s16 b i) 0 a = _
              rw [upd1_ne _ _ a3, upd1_ne _ _ a2, upd1_ne _ _ a1]
      · rintro _ s' ⟨rfl, hf', sl', G'⟩
        exact wp_pure ⟨i + 1, sl', hib, congrArg (fun z => [z, sh, s16 nb (2 ^ (bits + 1)), nb,
          s16 b (2 ^ bits), b, b1, d]) (s16_succ b i), hf', G'⟩
    · -- nothing moved
      have hin : ∀ j, j < 2 ^ cap → m1 (s16 nb j) = 0 ∧ m1 (s16 b j) = s.mem (s16 b j) ∧
          m1 (s16 b j + 8) = s.mem (s16 b j + 8) := fun j hj => by
        obtain ⟨q1, q2, -, -⟩ := h.sides.symm.slot hL hj
        obtain ⟨q3, q4, -, -⟩ := h.sides.slot hL hj
        exact ⟨(qo _ (by omega)).trans (h.z2 j hj), qo _ (by omega), qo _ (by omega)⟩
      exact {
        len := List.length_replicate
        inv := OA.Inv.empty (Nat.two_pow_pos _) fun k => home4_lt (by omega) k
        load := by rw [OA.load_replicate]; rfl
        mem := fun e => ⟨fun ⟨j, hj⟩ => absurd hj OA.replicate_get, fun ⟨j, hj, _⟩ => by omega⟩
        key := fun j o hj => by
          have hl := (List.getElem?_eq_some_iff.mp hj).1
          rw [List.length_replicate] at hl
          obtain rfl : o = none := (List.mem_replicate.mp (List.mem_of_getElem? hj)).2
          exact (hin j (by omega)).1
        val := fun j e hj => absurd hj OA.replicate_get
        z := fun j j1 j2 => (hin j j2).1
        old0 := fun j hj => by omega
        old := fun j _ hj => (hin j hj).2.1
        oldv := fun j hj => (hin j hj).2.2
        out := fun a _ => rfl }
  · rintro _ ⟨m, c, f⟩ ⟨rfl, hff, sl, G⟩
    have hff : SameF s.ffi f := hff
    have G : GInv s.mem m1 p cap bits b nb slots (2 ^ bits) sl m := G
    have out : ∀ m' : W → W, (∀ c : W, (c.toNat < b.toNat ∨ b.toNat + 16 * 2 ^ cap ≤ c.toNat) → m' c = m c) →
        ∀ a, ¬ Own d p cap a → m' a = s.mem a := fun m' hm a ha => by
      simp only [Own, not_or] at ha
      rw [hm a (by omega), G.out a (by omega), qo a (by omega)]
    refine wp_seqS (wp_ite (fun _ => ?_) fun _ => wp_pure (wp_pure ⟨hff,
      G.finish h hL hlt hload hD (fun _ h => h) (fun _ _ => rfl), out m fun _ _ => rfl⟩))
    have sN := s16_toNat (b := b) (j := 2 ^ bits) (n := 2 ^ cap) (by omega) (by omega)
    have hlen : (s16 b (2 ^ bits) - b).toNat = 16 * 2 ^ bits := by rw [BitVec.toNat_sub, sN]; omega
    refine wp_call_drop (hf.same hff) ?_ fun m' f' hf' hz ho => wp_pure (wp_pure ⟨hff.trans hf', ?_⟩)
    · show MapB C b (s16 b (2 ^ bits) - b).toNat
      rw [hlen]
      refine ⟨by omega, fun x x1 x2 => ?_⟩
      have := align8_toNat x
      exact hL.dom _ (by omega) (by omega) (by omega)
    · have ho' : ∀ c : W, (c.toNat < b.toNat ∨ b.toNat + 16 * 2 ^ cap ≤ c.toNat) → m' c = m c :=
        fun c hc => ho c fun x (x1 : b.toNat ≤ x.toNat)
          (x2 : x.toNat < b.toNat + (s16 b (2 ^ bits) - b).toNat) e => by
            have := align8_toNat x; rw [e] at this; omega
      exact ⟨G.finish h hL hlt hload hD hz ho', out m' ho'⟩

end ConPanqueque.Lift.T64

#print axioms ConPanqueque.Lift.T64.tab_grow_wp
