import ConPanqueque.Lift.Trial.BigArr

/-!
# Trial: limbs two at a time

The arithmetic reads and writes two limbs as one word of 64 bits.  `wd l i`: word `i` of the limbs `l`; `Src.rd2` reads it; `Tgt`: an array being
written from its start, with nothing changed outside what is written, so that the source may lie at the same place; `Tgt.push` one limb more,
`Tgt.push2` two; `wp_it`: a loop with any condition that ends at step `n`.
-/

namespace ConPanqueque.Lift.Big
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_toNat slot4_succ align8_toNat ld32_congr addK ne_of_toNat relName lo32_small)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl

variable {σ : Type}

/-! ### Offsets -/

theorem off4_add (j c : Nat) : off4 j + BitVec.ofNat 64 (4 * c) = off4 (j + c) := by
  rw [off4, off4, ← BitVec.ofNat_add, Nat.mul_add]

theorem at_add (p : W) (j c : Nat) : p + off4 j + BitVec.ofNat 64 (4 * c) = p + off4 (j + c) := by
  rw [BitVec.add_assoc, off4_add]

theorem at8 (p : W) (j : Nat) : p + off4 j + 8 = p + off4 (j + 2) := at_add p j 2
theorem at4 (p : W) (j : Nat) : p + off4 j + 4 = p + off4 (j + 1) := at_add p j 1
theorem off8 (j : Nat) : off4 j + 8 = off4 (j + 2) := off4_add j 2
theorem at0 (p : W) : p + off4 0 = p := by rw [off4_zero]; exact BitVec.add_zero p

/-- The bytes in whole words. -/
theorem half8 {n : Nat} (h : n < 2 ^ 32) : nw n >>> (1 : Nat) <<< (3 : Nat) = off4 (2 * (n / 2)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, nw_toNat h, off4_toNat (by omega), Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega

theorem half64 {i : Nat} (h : i < 2 ^ 32) : off4 (2 * i) >>> (6 : Nat) <<< (6 : Nat) = off4 (16 * (i / 8)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, off4_toNat (by omega), off4_toNat (by omega), Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega

theorem odd_iff {n : Nat} (h : n < 2 ^ 32) : nw n &&& 1 = 0 ↔ n % 2 = 0 := by
  have e : (nw n &&& 1).toNat = n % 2 := by
    rw [BitVec.toNat_and, nw_toNat h, show (1 : W).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  constructor
  · intro q; rw [q] at e; exact e.symm
  · intro q; exact BitVec.eq_of_toNat_eq (by rw [e, q]; rfl)

theorem off4_inj {i j : Nat} (hi : 4 * i < 2 ^ 64) (hj : 4 * j < 2 ^ 64) (h : off4 i = off4 j) : i = j := by
  have := congrArg BitVec.toNat h; rw [off4_toNat hi, off4_toNat hj] at this; omega

theorem at_inj {p : W} {i j : Nat} (hi : 4 * i < 2 ^ 64) (hj : 4 * j < 2 ^ 64) : p + off4 i = p + off4 j ↔ i = j :=
  ⟨fun h => off4_inj hi hj (by have := congrArg (· - p) h; simpa [BitVec.add_comm p, BitVec.add_sub_cancel] using this), fun h => by rw [h]⟩

/-! ### Words of an array -/

/-- Word `i` of the limbs. -/
def wd (l : List Nat) (i : Nat) : W := BitVec.ofNat 64 (l.getD (2 * i) 0 + 2 ^ 32 * l.getD (2 * i + 1) 0)

theorem Lim.getD {l : List Nat} (h : Lim l) (i : Nat) : l.getD i 0 < 2 ^ 32 := by
  rw [List.getD_eq_getElem?_getD]
  cases e : l[i]? with
  | none => decide
  | some x => exact h.get e

theorem wd_toNat {l : List Nat} (h : Lim l) (i : Nat) : (wd l i).toNat = l.getD (2 * i) 0 + 2 ^ 32 * l.getD (2 * i + 1) 0 := by
  have h1 := Lim.getD h (2 * i); have h2 := Lim.getD h (2 * i + 1)
  rw [wd, BitVec.toNat_ofNat]; omega

theorem getD_of {l : List Nat} {i x : Nat} (h : l[i]? = some x) : l.getD i 0 = x := by
  rw [List.getD_eq_getElem?_getD, h]; rfl

theorem get_getD {l : List Nat} {i : Nat} (h : i < l.length) : l[i]? = some (l.getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

/-- A word from its halves. -/
theorem ld64_of {C : Ctx} {m : W → W} {a : W} {x y : Nat} (h8 : a.toNat % 8 = 0) (hr : a.toNat + 8 < 2 ^ 64) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32)
    (h1 : ld32 C m a = some (nw x)) (h2 : ld32 C m (a + 4) = some (nw y)) : ld64 C m a = some (BitVec.ofNat 64 (x + 2 ^ 32 * y)) := by
  have e4 : (a + 4).toNat = a.toNat + 4 := addK a 4 (by omega)
  have a1 : align8 a = a := BitVec.eq_of_toNat_eq (by rw [align8_toNat]; omega)
  have a2 : align8 (a + 4) = a := BitVec.eq_of_toNat_eq (by rw [align8_toNat, e4]; omega)
  rw [ld32_eq C m (by omega), a1] at h1
  rw [ld32_eq C m (by omega), a2] at h2
  split at h1
  · rename_i hd
    rw [ite_eq_left hd, ite_eq_right (by omega)] at h2
    have h1 := Option.some.inj h1
    have h2 := Option.some.inj h2
    try rw [ite_eq_left h8] at h1
    have hv := (m a).isLt
    have hl : x = (m a).toNat % 4294967296 := by rw [← nw_toNat hx, ← h1, lo32, BitVec.toNat_ofNat]; omega
    have hh : y = (m a).toNat / 4294967296 := by rw [← nw_toNat hy, ← h2, hi32, BitVec.toNat_ofNat]; omega
    rw [ld64, ite_eq_left hd]
    refine congrArg some (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.toNat_ofNat]; omega
  · exact nomatch h1

section
variable {C : Ctx} {m0 m : W → W} {p d : W} {N : Nat} {l : List Nat}

theorem Src.rd2 (h : Src C m p l) (h8 : p.toNat % 8 = 0) {i : Nat} (hi : 2 * i + 1 < l.length) : ld64 C m (p + off4 (2 * i)) = some (wd l i) := by
  have e := h.toNat (j := 2 * i) (by omega)
  have hf := h.fits
  refine ld64_of (by omega) (by omega) (Lim.getD h.lim _) (Lim.getD h.lim _) (h.rd (get_getD (by omega))) ?_
  rw [at4]; exact h.rd (get_getD hi)

/-- Equal words and an equal last limb: equal lists. -/
theorem wd_ext {l l' : List Nat} (h : Lim l) (h' : Lim l') (hl : l.length = l'.length) (h2 : ∀ i, i < l.length / 2 → wd l i = wd l' i)
    (h1 : l.length % 2 = 1 → l.getD (l.length - 1) 0 = l'.getD (l.length - 1) 0) : l = l' := by
  apply List.ext_getElem? 
  intro j
  by_cases hj : j < l.length
  · rw [get_getD hj, get_getD (by omega)]
    refine congrArg some ?_
    by_cases c : j / 2 < l.length / 2
    · have e := congrArg BitVec.toNat (h2 _ c)
      rw [wd_toNat h, wd_toNat h'] at e
      have a1 := Lim.getD h (2 * (j / 2)); have a2 := Lim.getD h' (2 * (j / 2))
      have a3 := Lim.getD h (2 * (j / 2) + 1); have a4 := Lim.getD h' (2 * (j / 2) + 1)
      rcases Nat.mod_two_eq_zero_or_one j with q | q
      · have : j = 2 * (j / 2) := by omega
        rw [this]; omega
      · have : j = 2 * (j / 2) + 1 := by omega
        rw [this]; omega
    · have : j = l.length - 1 := by omega
      rw [this]; exact h1 (by omega)
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-! ### An array being written -/

/-- The limbs from `d` on are `l`, and nothing else is changed. -/
structure Tgt (C : Ctx) (m0 m : W → W) (d : W) (l : List Nat) : Prop where
  src : Src C m d l
  same : ∀ a : W, (a.toNat < d.toNat ∨ d.toNat + 4 * l.length ≤ a.toNat) → m a = m0 a
  s32 : ∀ a : W, a.toNat % 4 = 0 → (a.toNat < d.toNat ∨ d.toNat + 4 * l.length ≤ a.toNat) → ld32 C m a = ld32 C m0 a

theorem Tgt.arr (h : Tgt C m0 m d l) (hN : l.length ≤ N) : Arr C m0 m d N l := ⟨h.src, fun a ha => h.same a (by omega)⟩

theorem Tgt.start (hS : Slot C d N) : Tgt C m m d [] := ⟨(Arr.start (m := m) hS).src, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem Src.snoc {m' : W → W} (h : Src C m' d l) (hf : d.toNat + 4 * l.length + 4 < 2 ^ 64) {x : Nat} (hx : x < 2 ^ 32)
    (e : ld32 C m' (d + off4 l.length) = some (nw x)) : Src C m' d (l ++ [x]) := by
  refine ⟨?_, h.lim.append (.one hx)⟩
  rw [List.map_append]
  refine h.at_.append ?_
  rw [List.length_map]
  have e' : (slot4 d l.length).toNat = d.toNat + 4 * l.length := h.toNat (Nat.le_refl _)
  have := h.at_.al
  refine ⟨by omega, by simp only [List.map_cons, List.map_nil, List.length_singleton]; omega, fun j y hy => ?_⟩
  have hj : j = 0 := by
    have := (List.getElem?_eq_some_iff.mp hy).1; simp only [List.map_cons, List.map_nil, List.length_singleton] at this; omega
  subst hj
  obtain rfl : nw x = y := by simpa using hy
  rw [slot4_zero]; exact e

/-- One more limb. -/
theorem Tgt.push (hS : Slot C d N) (h : Tgt C m0 m d l) (hl : l.length < N) (w : W) :
    ∃ m', st32 C m (d + off4 l.length) w = some m' ∧ Tgt C m0 m' d (l ++ [w.toNat % 2 ^ 32]) := by
  have hf := hS.fits; have a8 := hS.al
  have e := h.src.toNat (Nat.le_refl _)
  obtain ⟨m', e1, e2, e3, e4⟩ := st32_frame (C := C) (m := m) (a := d + off4 l.length) w (by omega) (hS.dom _ (by omega) (by omega))
  have q := align8_toNat (d + off4 l.length)
  refine ⟨m', e1, (h.src.congr fun a a1 a2 a3 => e3 a a1 (ne_of_toNat (by omega))).snoc (by omega) (Nat.mod_lt _ (by decide)) e2, fun a ha => ?_, fun a a4 ha => ?_⟩
  · rw [List.length_append, List.length_singleton] at ha
    exact (e4 a (ne_of_toNat (by omega))).trans (h.same a (by omega))
  · rw [List.length_append, List.length_singleton] at ha
    exact (e3 a a4 (ne_of_toNat (by omega))).trans (h.s32 a a4 (by omega))

/-- Two more limbs. -/
theorem Tgt.push2 (hS : Slot C d N) (h : Tgt C m0 m d l) (h2 : l.length % 2 = 0) (hl : l.length + 1 < N) (w : W) :
    ∃ m', st64 C m (d + off4 l.length) w = some m' ∧ Tgt C m0 m' d (l ++ [w.toNat % 2 ^ 32, w.toNat / 2 ^ 32]) := by
  have hf := hS.fits; have a8 := hS.al
  have e := h.src.toNat (Nat.le_refl _)
  have q := align8_toNat (d + off4 l.length)
  have a1 : align8 (d + off4 l.length) = d + off4 l.length := BitVec.eq_of_toNat_eq (by omega)
  have hd : C.dom (d + off4 l.length) = true := by rw [← a1]; exact hS.dom _ (by omega) (by omega)
  obtain ⟨m', e1, e2, e3, e4⟩ := st64_frame (C := C) (m := m) (a := d + off4 l.length) w hd
  have e5 : (d + off4 l.length + 4).toNat = d.toNat + 4 * l.length + 4 := (addK _ 4 (by omega)).trans (by omega)
  have a2 : align8 (d + off4 l.length + 4) = d + off4 l.length := BitVec.eq_of_toNat_eq (by rw [align8_toNat]; omega)
  have hw := w.isLt
  have r1 : ld32 C m' (d + off4 l.length) = some (nw (w.toNat % 2 ^ 32)) := by
    rw [ld32_eq C _ (by omega), a1, ite_eq_left hd, ite_eq_left (by omega), e2]; rfl
  have r2 : ld32 C m' (d + off4 l.length + 4) = some (nw (w.toNat / 2 ^ 32)) := by
    rw [ld32_eq C _ (by omega), a2, ite_eq_left hd, ite_eq_right (by omega), e2]; rfl
  have s1 := (h.src.congr (m' := m') fun a b1 b2 b3 => e3 a b1 (ne_of_toNat (by have := align8_toNat a; omega))).snoc (by omega) (Nat.mod_lt _ (by decide)) r1
  have s2 := s1.snoc (x := w.toNat / 2 ^ 32) (by rw [List.length_append, List.length_singleton]; omega) (by omega)
    (by rw [List.length_append, List.length_singleton, ← at4]; exact r2)
  rw [List.append_assoc] at s2
  refine ⟨m', e1, s2, fun a ha => ?_, fun a a4 ha => ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil] at ha
    exact (e4 a (ne_of_toNat (by omega))).trans (h.same a (by omega))
  · simp only [List.length_append, List.length_cons, List.length_nil] at ha
    exact (e3 a a4 (ne_of_toNat (by have := align8_toNat a; omega))).trans (h.s32 a a4 (by omega))

/-- The source lies apart from the target, or at the same place. -/
def Ov (p : W) (n : Nat) (d : W) (N : Nat) : Prop := (p.toNat + 4 * n ≤ d.toNat ∨ d.toNat + 4 * N ≤ p.toNat) ∨ p = d

/-- A limb of the source that is not overwritten yet. -/
theorem Tgt.rdo {l' : List Nat} (h : Tgt C m0 m d l) (h' : Src C m0 p l') (ov : Ov p l'.length d N) (hN : l.length ≤ N) {j x : Nat} (hj : l.length ≤ j)
    (hx : l'[j]? = some x) : ld32 C m (p + off4 j) = some (nw x) := by
  have hi := (List.getElem?_eq_some_iff.mp hx).1
  have e := h'.toNat (Nat.le_of_lt hi)
  have al := h'.at_.al
  refine (h.s32 _ (by omega) ?_).trans (h'.rd hx)
  rcases ov with ov | rfl <;> omega

/-- Two limbs of the source that are not overwritten yet. -/
theorem Tgt.rdo2 {l' : List Nat} (h : Tgt C m0 m d l) (h' : Src C m0 p l') (h8 : p.toNat % 8 = 0) (d8 : d.toNat % 8 = 0) (ov : Ov p l'.length d N) (hN : l.length ≤ N)
    {i : Nat} (hj : l.length ≤ 2 * i) (hi : 2 * i + 1 < l'.length) : ld64 C m (p + off4 (2 * i)) = some (wd l' i) := by
  have e := h'.toNat (j := 2 * i) (by omega)
  have r := h'.rd2 h8 hi
  rw [ld64] at r ⊢
  rw [h.same _ (by rcases ov with ov | rfl <;> omega)]; exact r
end

/-! ### Loops -/

/-- **A loop of `n - lo` steps**, `c` what is carried along. -/
theorem wp_it {τ : Type} {cond : List W → St σ → Option W} {body : List W → PM σ SR} {n lo : Nat} (loc : Nat → τ → List W) (J : Nat → τ → St σ → Prop)
    {Q : SR → St σ → Prop} {X : MlS → W → St σ → Prop}
    (hc : ∀ k c s, k ≤ n → ∃ w, cond (loc k c) s = some w ∧ (w = 0 ↔ k = n))
    (hstep : ∀ k c s, k < n → J k c s → wp (body (loc k c)) (loopQ (fun vs s' => ∃ c', vs = loc (k + 1) c' ∧ J (k + 1) c' s') Q) X s.dec)
    (hend : ∀ c s, J n c s → Q (.norm (loc n c)) s) {c0 : τ} {s : St σ} (h0 : lo ≤ n) (hJ : J lo c0 s) {vs : List W} (hvs : vs = loc lo c0) :
    wp (PM.while cond body vs) Q X s := by
  subst hvs
  refine wp_while (fun vs s' => ∃ k c, k ≤ n ∧ vs = loc k c ∧ J k c s') ?_ ⟨lo, c0, h0, rfl, hJ⟩
  rintro vs s1 ⟨k, c, hk, rfl, hj⟩
  obtain ⟨w, hw, hw0⟩ := hc k c s1 hk
  refine ⟨w, hw, fun q => ?_, fun q => ?_⟩
  · obtain rfl : k = n := hw0.mp q
    exact hend c s1 hj
  · have hk' : k < n := by
      have : k ≠ n := fun z => q (hw0.mpr z)
      omega
    refine (hstep k c s1 hk' hj).imp (fun o s' h => ?_) fun _ _ _ x => x
    cases o with
    | norm vs => obtain ⟨c', h1, h2⟩ := h; exact ⟨k + 1, c', hk', h1, h2⟩
    | cont vs => obtain ⟨c', h1, h2⟩ := h; exact ⟨k + 1, c', hk', h1, h2⟩
    | brk vs => exact h
    | retv w => exact h

/-- The condition `a != b`. -/
theorem c_ne {a b : W} {k n : Nat} (h : a = b ↔ k = n) : (if a ≠ b then (1 : W) else 0) = 0 ↔ k = n := by
  by_cases c : a = b
  · rw [ite_eq_right (fun z => z c)]; exact ⟨fun _ => h.mp c, fun _ => rfl⟩
  · rw [ite_eq_left c]; exact ⟨fun z => absurd z (by decide), fun z => absurd (h.mpr z) c⟩

/-- The condition `a <+ b`. -/
theorem c_lt {a b : W} {k n : Nat} (h : a.toNat < b.toNat ↔ k ≠ n) : (if a < b then (1 : W) else 0) = 0 ↔ k = n := by
  by_cases c : a < b
  · rw [ite_eq_left c]; exact ⟨fun z => absurd z (by decide), fun z => absurd z (h.mp c)⟩
  · rw [ite_eq_right c]; exact ⟨fun _ => Decidable.of_not_not fun z => c (h.mpr z), fun _ => rfl⟩

theorem val_snoc2 (l : List Nat) (w : Nat) : val (l ++ [w % 2 ^ 32, w / 2 ^ 32]) = val l + 2 ^ (32 * l.length) * w := by
  rw [show l ++ [w % 2 ^ 32, w / 2 ^ 32] = (l ++ [w % 2 ^ 32]) ++ [w / 2 ^ 32] by simp, val_snoc, val_snoc, List.length_append, List.length_singleton,
    Nat.mul_add, Nat.pow_add, Nat.add_assoc, Nat.mul_assoc, ← Nat.mul_add]
  congr 2; omega

theorem val_take_two {l : List Nat} (h : Lim l) {i : Nat} (hi : 2 * i + 1 < l.length) :
    val (l.take (2 * i + 2)) = val (l.take (2 * i)) + 2 ^ (32 * (2 * i)) * (wd l i).toNat := by
  rw [val_take_succ (get_getD hi), val_take_succ (get_getD (l := l) (i := 2 * i) (by omega)), wd_toNat h, Nat.mul_add 32, Nat.pow_add, Nat.add_assoc,
    Nat.mul_assoc, ← Nat.mul_add]

end ConPanqueque.Lift.Big
