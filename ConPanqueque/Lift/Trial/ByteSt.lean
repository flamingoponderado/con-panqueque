import ConPanqueque.Lift.Trial.LvlInit

/-!
# Trial: a byte is stored

**`st8_frame`**: what a byte store leaves alone: every other byte, every other half word, and the upper half of its own half word when the byte is
the second one of it.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo

theorem byte_put {c v b i : Nat} (hi : i < 8) (hc : c < 2 ^ 64) (hb : b < 256) (hv : v = (c % 256 ^ i + b * 256 ^ i + c / (256 ^ i * 256) * (256 ^ i * 256)) % 2 ^ 64) :
    (∀ j, j < 8 → j ≠ i → v / 256 ^ j % 256 = c / 256 ^ j % 256) ∧ (4 ≤ i → v % 4294967296 = c % 4294967296) ∧ (i < 4 → v / 4294967296 = c / 4294967296) ∧
      (i = 1 → v % 4294967296 / 65536 = c % 4294967296 / 65536) ∧ (i = 5 → v / 4294967296 / 65536 = c / 4294967296 / 65536) := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow, Nat.reduceMul] at hv <;>
    refine ⟨fun j hj hne => ?_, fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega⟩ <;>
    (have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
     rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow] <;> omega)

theorem st8_frame {C : Ctx} {m : W → W} {a : W} (w : W) (hd : C.dom (align8 a) = true) : ∃ m', st8 C m a w = some m' ∧
    ld8 C m' a = some (BitVec.ofNat 64 (w.toNat % 256)) ∧ (∀ c, c ≠ align8 a → m' c = m c) ∧ (∀ b, b ≠ a → ld8 C m' b = ld8 C m b) ∧
    (∀ b : W, b.toNat % 4 = 0 → ¬ (b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + 4) → ld32 C m' b = ld32 C m b) ∧
    ∀ (b : W) x, b.toNat % 4 = 0 → a.toNat = b.toNat + 1 → ld32 C m b = some x → ∃ x', ld32 C m' b = some x' ∧ x' >>> (16 : Nat) = x >>> (16 : Nat) := by
  obtain ⟨v, e, e1, -⟩ := st8_word C m w hd
  have ev : v = panSetByteHOL a (BitVec.ofNat 64 (BitVec.ofNat 8 w.toNat).toNat) (m (align8 a)) false := by
    rw [st8_def] at e
    simp only [panMemStoreByteWord8HOL, panByteAlign_eq, wrapM, Dom, hd, ite_true, Option.map_some] at e
    have := congrFun (Option.some.inj e) (align8 a)
    simpa [unwM, wrapM, upd1] using this.symm
  have hv := setByte_toNat a (BitVec.ofNat 64 (BitVec.ofNat 8 w.toNat).toNat) (m (align8 a)) _ rfl
  rw [← ev] at hv
  have hb8 : (BitVec.ofNat 64 (BitVec.ofNat 8 w.toNat).toNat).toNat % 256 < 256 := Nat.mod_lt _ (by decide)
  have hi : a.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
  obtain ⟨p1, p2, p3, p4, p5⟩ := byte_put hi (m (align8 a)).isLt hb8 hv
  have a8 := align8_toNat a
  have hm : ∀ c, c ≠ align8 a → upd1 m (align8 a) v c = m c := fun c hc => upd1_ne _ _ hc
  have hs : upd1 m (align8 a) v (align8 a) = v := upd1_self _ _ _
  refine ⟨_, e, e1, hm, fun b hb => ?_, fun b b1 b2 => ?_, fun b x b1 b2 hx => ?_⟩
  · by_cases q : align8 b = align8 a
    · have b8 := align8_toNat b
      have hne : b.toNat % 8 ≠ a.toNat % 8 := fun e => hb (BitVec.eq_of_toNat_eq (by have := congrArg BitVec.toNat q; omega))
      rw [ld8_eq, ld8_eq, q, hs, p1 _ (Nat.mod_lt _ (by decide)) hne]
    · rw [ld8_eq, ld8_eq, hm _ q]
  · by_cases q : align8 b = align8 a
    · have b8 := align8_toNat b
      have q' := congrArg BitVec.toNat q
      rw [ld32_eq C _ b1, ld32_eq C _ b1, q, hs]
      by_cases h0 : b.toNat % 8 = 0
      · rw [ite_eq_left h0, ite_eq_left h0]; unfold lo32; rw [p2 (by omega)]
      · rw [ite_eq_right h0, ite_eq_right h0]; unfold hi32; rw [p3 (by omega)]
    · rw [ld32_eq C _ b1, ld32_eq C _ b1, hm _ q]
  · have q : align8 b = align8 a := by
      have b8 := align8_toNat b
      exact BitVec.eq_of_toNat_eq (by omega)
    rw [ld32_eq C _ b1, q, ite_eq_left hd] at hx ⊢
    rw [hs]
    have hx := Option.some.inj hx
    refine ⟨_, rfl, BitVec.eq_of_toNat_eq ?_⟩
    rw [← hx]
    have l1 := v.isLt; have l2 := (m (align8 a)).isLt
    by_cases h0 : b.toNat % 8 = 0
    · have p4 := p4 (by omega)
      rw [ite_eq_left h0, ite_eq_left h0]
      simp only [lo32, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
    · have p5 := p5 (by omega)
      rw [ite_eq_right h0, ite_eq_right h0]
      simp only [hi32, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.st8_frame
