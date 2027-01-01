import ConPanqueque.Lift.Checker.ByteSt
import ConPanqueque.Lift.Checker.FrFor

/-!
# the second word of a node

The word at `N << 4 + 8` holds the third child, the tag, the flags and the range.  **`row_rd`**: what the loads of its parts give.
**`flag_st`**: storing the flags with bit 1 (`NF_OK`) set is an `or` on the word; `OkStep` is what such stores do to the memory, and **`OkStep.rd`**: every
other part of every row stays as it was.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores

/-- `NF_OK` in the second word of a node. -/
def okB : W := 2199023255552

theorem okB_toNat : okB.toNat = 2 ^ 41 := rfl

theorem and_okB (x : W) : x &&& okB = 0 ↔ x.toNat / 2 ^ 41 % 2 = 0 := by
  have e : okB = BitVec.twoPow 64 41 := by decide
  rw [e, BitVec.and_twoPow]
  have h : x.getLsbD 41 = decide (x.toNat / 2 ^ 41 % 2 = 1) := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  rw [h]
  by_cases q : x.toNat / 2 ^ 41 % 2 = 1
  · simp only [q, decide_true, ite_true]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · simp only [q, decide_false]
    exact ⟨fun _ => by omega, fun _ => rfl⟩

theorem or_okB (x : W) : (x ||| okB).toNat = if x.toNat / 2 ^ 41 % 2 = 0 then x.toNat + 2 ^ 41 else x.toNat := by
  have hx := x.isLt
  split
  · next h =>
    rw [← BitVec.add_eq_or_of_and_eq_zero _ _ ((and_okB x).2 h), BitVec.toNat_add, okB_toNat]; omega
  · next h =>
    have : x ||| okB = x := by
      have e : okB = BitVec.twoPow 64 41 := by decide
      have hb : x.getLsbD 41 = true := by
        rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]; exact decide_eq_true (by omega)
      refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
      rw [BitVec.getLsbD_or, e, BitVec.getLsbD_twoPow]
      by_cases q : 41 = i
      · subst q; simp [hb]
      · simp [q]
    rw [this]

theorem or_okB_idem (x : W) : x ||| okB ||| okB = x ||| okB := by rw [BitVec.or_assoc, BitVec.or_self]

theorem or_okB_and (x : W) : (x ||| okB) &&& okB ≠ 0 := by
  rw [Ne, and_okB, or_okB]; split <;> omega

/-! ### Reading the parts -/

/-- The address of the second word of the node `N`. -/
def w1A (N : W) : W := N <<< (4 : Nat) + 8

theorem node_ad {N : W} (h2 : N.toNat < 2 ^ 32) : (N <<< (4 : Nat)).toNat = 16 * N.toNat ∧
    ∀ o : W, o.toNat < 16 → (N <<< (4 : Nat) + o).toNat = 16 * N.toNat + o.toNat := by
  have e : (N <<< (4 : Nat)).toNat = 16 * N.toNat := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  exact ⟨e, fun o ho => by rw [BitVec.toNat_add, e]; omega⟩

theorem w1A_toNat {N : W} (h2 : N.toNat < 2 ^ 32) : (w1A N).toNat = 16 * N.toNat + 8 := (node_ad h2).2 8 (by decide)

theorem al_w1 {N : W} (h2 : N.toNat < 2 ^ 32) {o : W} (h8 : 8 ≤ o.toNat) (ho : o.toNat < 16) : align8 (N <<< (4 : Nat) + o) = w1A N :=
  BitVec.eq_of_toNat_eq (by rw [align8_toNat, (node_ad h2).2 o ho, w1A_toNat h2]; omega)

theorem row_rd {C : Ctx} (m : W → W) {N : W} (h2 : N.toNat < 2 ^ 32) (hd : C.dom (w1A N) = true) :
    ld8 C m (N <<< (4 : Nat) + 12) = some (BitVec.ofNat 64 ((m (w1A N)).toNat / 2 ^ 32 % 256)) ∧
    ld8 C m (N <<< (4 : Nat) + 13) = some (BitVec.ofNat 64 ((m (w1A N)).toNat / 2 ^ 40 % 256)) ∧
    ld32 C m (N <<< (4 : Nat) + 8) = some (BitVec.ofNat 64 ((m (w1A N)).toNat % 2 ^ 32)) ∧
    ld32 C m (N <<< (4 : Nat) + 12) = some (BitVec.ofNat 64 ((m (w1A N)).toNat / 2 ^ 32)) ∧
    ld64 C m (N <<< (4 : Nat) + 8) = some (m (w1A N)) := by
  obtain ⟨-, ea⟩ := node_ad h2
  have a12 := ea 12 (by decide); have a13 := ea 13 (by decide); have a8 := ea 8 (by decide)
  simp only [show (12 : W).toNat = 12 from rfl, show (13 : W).toNat = 13 from rfl, show (8 : W).toNat = 8 from rfl] at a12 a13 a8
  have l12 := al_w1 h2 (o := 12) (by decide) (by decide); have l13 := al_w1 h2 (o := 13) (by decide) (by decide)
  have l8 := al_w1 h2 (o := 8) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ld8_eq, l12, ite_eq_left hd, a12, show (16 * N.toNat + 12) % 8 = 4 by omega]
  · rw [ld8_eq, l13, ite_eq_left hd, a13, show (16 * N.toNat + 13) % 8 = 5 by omega]
  · rw [ld32_eq C _ (by omega), l8, ite_eq_left hd, ite_eq_left (by omega)]; rfl
  · rw [ld32_eq C _ (by omega), l12, ite_eq_left hd, ite_eq_right (by omega)]; rfl
  · rw [ld64, show N <<< (4 : Nat) + 8 = w1A N from rfl, ite_eq_left hd]

/-- **The flags are stored with `NF_OK` set.** -/
theorem flag_st {C : Ctx} (m : W → W) {N fl : W} (h2 : N.toNat < 2 ^ 32) (hd : C.dom (w1A N) = true)
    (hfl : ld8 C m (N <<< (4 : Nat) + 13) = some fl) :
    st8 C m (N <<< (4 : Nat) + 13) (fl ||| 2) = some (upd1 m (w1A N) (m (w1A N) ||| okB)) := by
  obtain ⟨-, r13, -⟩ := row_rd m h2 hd
  have ef : fl = BitVec.ofNat 64 ((m (w1A N)).toNat / 2 ^ 40 % 256) := Option.some.inj (hfl.symm.trans r13)
  have l13 := al_w1 h2 (o := 13) (by decide) (by decide)
  have a13 := (node_ad h2).2 13 (by decide)
  simp only [show (13 : W).toNat = 13 from rfl] at a13
  obtain ⟨v, e, -, -⟩ := st8_word C m (a := N <<< (4 : Nat) + 13) (fl ||| 2) (by rw [l13]; exact hd)
  have ev : v = panSetByteHOL (N <<< (4 : Nat) + 13) (BitVec.ofNat 64 (BitVec.ofNat 8 (fl ||| 2).toNat).toNat) (m (w1A N)) false := by
    rw [l13] at e
    rw [st8_def] at e
    simp only [panMemStoreByteWord8HOL, panByteAlign_eq, l13, wrapM, Dom, hd, ite_true, Option.map_some] at e
    have := congrFun (Option.some.inj e) (w1A N)
    simpa [unwM, wrapM, upd1] using this.symm
  have hv := setByte_toNat (N <<< (4 : Nat) + 13) (BitVec.ofNat 64 (BitVec.ofNat 8 (fl ||| 2).toNat).toNat) (m (w1A N)) _ rfl
  rw [← ev, a13, show (16 * N.toNat + 13) % 8 = 5 by omega] at hv
  rw [e, l13]
  refine congrArg (fun x => some (upd1 m (w1A N) x)) (BitVec.eq_of_toNat_eq ?_)
  have hf : fl.toNat < 256 := by rw [ef, BitVec.toNat_ofNat]; omega
  have hf2 : (fl ||| 2).toNat = if fl.toNat / 2 % 2 = 0 then fl.toNat + 2 else fl.toNat := by
    have : ∀ x : Nat, x < 256 → (x ||| 2) = if x / 2 % 2 = 0 then x + 2 else x := by
      set_option maxRecDepth 100000 in decide
    rw [BitVec.toNat_or]; exact this _ hf
  have ef' : fl.toNat = (m (w1A N)).toNat / 2 ^ 40 % 256 := by rw [ef, BitVec.toNat_ofNat]; omega
  have hb : (BitVec.ofNat 64 (BitVec.ofNat 8 (fl ||| 2).toNat).toNat).toNat % 256 = (fl ||| 2).toNat := by
    have : (fl ||| 2).toNat < 256 := by rw [hf2]; split <;> omega
    simp only [BitVec.toNat_ofNat]; omega
  rw [hb, hf2] at hv
  have hl := (m (w1A N)).isLt
  rw [hv, or_okB]
  simp only [Nat.reducePow] at ef' hl ⊢
  split <;> split <;> omega

/-! ### The step -/

/-- The table of the nodes that are known to resolve: a byte per node. -/
def OkT (q : W) : Prop := 120259084288 ≤ q.toNat ∧ q.toNat < 120393302016

/-- The byte of the node `N`. -/
def okA (N : W) : W := 118111600640 + N

theorem okA_nat {N : W} (h1 : 2 ^ 31 ≤ N.toNat) (h2 : N.toNat < 2281701376) : (okA N).toNat = 118111600640 + N.toNat ∧ OkT (okA N) ∧ OkT (align8 (okA N)) := by
  have e : (okA N).toNat = 118111600640 + N.toNat := by
    unfold okA; rw [BitVec.toNat_add, show (118111600640 : W).toNat = 118111600640 from rfl]; omega
  exact ⟨e, by unfold OkT; omega, by unfold OkT; rw [align8_toNat]; omega⟩

/-- The words the resolution walk writes: the counter of its calls, the flags of the literals, the end of the last sweep, and the table. -/
def DepC (q : W) : Prop := q = 68719483224 ∨ q = 68719476792 ∨ q = 68719476800 ∨ q = 68719476808 ∨ q = 68719478160 ∨ OkT q

theorem DepC.num {q : W} (h : DepC q) : q.toNat = 68719483224 ∨ q.toNat = 68719476792 ∨ q.toNat = 68719476800 ∨ q.toNat = 68719476808 ∨ q.toNat = 68719478160 ∨
    (120259084288 ≤ q.toNat ∧ q.toNat < 120393302016) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | h
  iterate 5 decide
  exact .inr (.inr (.inr (.inr (.inr h))))

/-- **What the resolution walk does to the memory**: it sets `NF_OK` in some nodes, and writes its cells. -/
def OkStep (m m' : W → W) : Prop := ∀ q, ¬ DepC q → m' q = m q ∨ (2 ^ 35 ≤ q.toNat ∧ q.toNat < 36507222016 ∧ q.toNat % 16 = 8 ∧ m' q = m q ||| okB)

theorem OkStep.refl (m : W → W) : OkStep m m := fun _ _ => .inl rfl

theorem OkStep.cell {m m' : W → W} (h : ∀ q, ¬ DepC q → m' q = m q) : OkStep m m' := fun q hq => .inl (h q hq)

theorem OkStep.trans {m m' m'' : W → W} (h : OkStep m m') (k : OkStep m' m'') : OkStep m m'' := fun q hq => by
  rcases h q hq with h | ⟨a, b, c, h⟩ <;> rcases k q hq with k | ⟨a', b', c', k⟩
  · exact .inl (k.trans h)
  · exact .inr ⟨a', b', c', by rw [k, h]⟩
  · exact .inr ⟨a, b, c, by rw [k, h]⟩
  · exact .inr ⟨a, b, c, by rw [k, h, or_okB_idem]⟩

theorem OkStep.set (m : W → W) {N : W} (h1 : 2 ^ 31 ≤ N.toNat) (h2 : N.toNat < 2281701376) : OkStep m (upd1 m (w1A N) (m (w1A N) ||| okB)) := fun q _ => by
  by_cases e : q = w1A N
  · subst e
    have := w1A_toNat (N := N) (by omega)
    exact .inr ⟨by omega, by omega, by omega, upd1_self _ _ _⟩
  · exact .inl (upd1_ne _ _ e)

theorem OkStep.out {m m' : W → W} (h : OkStep m m') {q : W} (hc : ¬ DepC q) (hq : q.toNat < 2 ^ 35 ∨ 2 ^ 36 ≤ q.toNat ∨ q.toNat % 16 ≠ 8) : m' q = m q := by
  rcases h q hc with h | ⟨a, b, c, -⟩
  · exact h
  · omega

/-- The second word of a row after the step: the same but for `NF_OK`. -/
theorem OkStep.word {m m' : W → W} (h : OkStep m m') {q : W} (hc : ¬ DepC q) : m' q = m q ∨ m' q = m q ||| okB := by
  rcases h q hc with h | ⟨-, -, -, h⟩
  · exact .inl h
  · exact .inr h

theorem okB_parts (x : W) : (x ||| okB).toNat % 2 ^ 40 = x.toNat % 2 ^ 40 ∧ (x ||| okB).toNat / 2 ^ 42 = x.toNat / 2 ^ 42 ∧
    (x ||| okB).toNat / 2 ^ 40 % 2 = x.toNat / 2 ^ 40 % 2 := by
  rw [or_okB]; split <;> omega

/-- **The parts of a row after the step.** -/
theorem OkStep.rd {C : Ctx} {m m' : W → W} (h : OkStep m m') {N : W} (h2 : N.toNat < 2 ^ 32) (hd : C.dom (w1A N) = true) :
    ld8 C m' (N <<< (4 : Nat) + 12) = ld8 C m (N <<< (4 : Nat) + 12) ∧ ld32 C m' (N <<< (4 : Nat) + 8) = ld32 C m (N <<< (4 : Nat) + 8) ∧
    ld32 C m' (N <<< (4 : Nat)) = ld32 C m (N <<< (4 : Nat)) ∧ ld32 C m' (N <<< (4 : Nat) + 4) = ld32 C m (N <<< (4 : Nat) + 4) := by
  have hnc : ∀ q : W, q.toNat < 2 ^ 36 → ¬ DepC q := fun q hq hc => by have := hc.num; omega
  have hw : (m' (w1A N)).toNat % 2 ^ 40 = (m (w1A N)).toNat % 2 ^ 40 := by
    rcases h.word (hnc (w1A N) (by rw [w1A_toNat h2]; omega)) with e | e <;> rw [e]
    exact (okB_parts _).1
  obtain ⟨a1, -, a3, -⟩ := row_rd (C := C) m h2 hd
  obtain ⟨b1, -, b3, -⟩ := row_rd (C := C) m' h2 hd
  obtain ⟨e0, ea⟩ := node_ad h2
  have a4 := ea 4 (by decide)
  simp only [show (4 : W).toNat = 4 from rfl] at a4
  refine ⟨?_, ?_, ld32_congr (by omega) (h.out (hnc _ ?_) ?_), ld32_congr (by omega) (h.out (hnc _ ?_) ?_)⟩
  · rw [a1, b1, show (m' (w1A N)).toNat / 2 ^ 32 % 256 = (m (w1A N)).toNat / 2 ^ 32 % 256 by omega]
  · rw [a3, b3, show (m' (w1A N)).toNat % 2 ^ 32 = (m (w1A N)).toNat % 2 ^ 32 by omega]
  all_goals rw [align8_toNat]; omega

end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.flag_st
#print axioms ConPanqueque.Lift.Front.OkStep.rd
