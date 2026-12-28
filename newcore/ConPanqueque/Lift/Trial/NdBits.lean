import ConPanqueque.Lift.Trial.NdMask

/-!
# Trial: the mask of a new node, as words

The operations of `nd_new` on mask words are those of `NM.Mask`; `nd_mask` reads the whole mask.
-/

namespace ConPanqueque.Lift.Nd
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Front

variable {σ : Type}

/-- The mask of a word. -/
def ow (M : W) : NM.Mask := NM.L2.Mask.ofWord M.toNat

theorem mask_ext {a b : NM.Mask} (h1 : a.low = b.low) (h2 : a.ovf = b.ovf) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

theorem top_bit {x : Nat} (h : x < 2 ^ 64) : decide (2 ^ 63 ≤ x) = x.testBit 63 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]; exact decide_eq_decide.2 (by omega)

theorem ow_zero : ow 0 = NM.Mask.empty := mask_ext rfl rfl

theorem ow_or (A B : W) : ow (A ||| B) = (ow A).or (ow B) := by
  refine mask_ext ?_ ?_
  · show (A ||| B).toNat % 2 ^ 63 = A.toNat % 2 ^ 63 ||| B.toNat % 2 ^ 63
    rw [BitVec.toNat_or, Nat.or_mod_two_pow]
  · show decide (2 ^ 63 ≤ (A ||| B).toNat) = (decide (2 ^ 63 ≤ A.toNat) || decide (2 ^ 63 ≤ B.toNat))
    rw [top_bit (A ||| B).isLt, top_bit A.isLt, top_bit B.isLt, BitVec.toNat_or, Nat.testBit_or]

theorem one_shl {r : Nat} (h : r ≤ 63) : ((1 : W) <<< r).toNat = 2 ^ r := by
  have : 2 ^ r < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1 : W).toNat = 1 from rfl, Nat.one_mul, Nat.mod_eq_of_lt this]

theorem ow_bvar1 {i : Nat} (h : i < 63) : ow ((1 : W) <<< i) = NM.Mask.bvar i := by
  have : 2 ^ i < 2 ^ 63 := Nat.pow_lt_pow_right (by decide) h
  unfold NM.Mask.bvar; rw [ite_eq_left h]
  refine mask_ext ?_ ?_
  · show ((1 : W) <<< i).toNat % 2 ^ 63 = 1 <<< i
    rw [one_shl (by omega), Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt this]
  · show decide (2 ^ 63 ≤ ((1 : W) <<< i).toNat) = false
    rw [one_shl (by omega)]; exact decide_eq_false (by omega)

theorem ow_bvar2 {i : Nat} (h : ¬ i < 63) : ow 9223372036854775808 = NM.Mask.bvar i := by
  unfold NM.Mask.bvar; rw [ite_eq_right h]; exact mask_ext (by decide) (by decide)

theorem ow_down1 {M : W} (h : M.toNat < 2 ^ 63) : ow (M >>> (1 : Nat)) = (ow M).down := by
  have e : (M >>> (1 : Nat)).toNat = M.toNat / 2 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have o : decide (2 ^ 63 ≤ M.toNat) = false := decide_eq_false (by omega)
  refine mask_ext ?_ ?_
  · show (M >>> (1 : Nat)).toNat % 2 ^ 63 = (M.toNat % 2 ^ 63) >>> 1 ||| (if decide (2 ^ 63 ≤ M.toNat) = true then 1 <<< 62 else 0)
    rw [o, e, ite_eq_right (by decide), Nat.or_zero, Nat.shiftRight_eq_div_pow]; omega
  · show decide (2 ^ 63 ≤ (M >>> (1 : Nat)).toNat) = decide (2 ^ 63 ≤ M.toNat)
    rw [e]; exact decide_eq_decide.2 (by omega)

theorem ow_down2 {M : W} (h : 2 ^ 63 ≤ M.toNat) : ow (M >>> (1 : Nat) ||| 9223372036854775808) = (ow M).down := by
  have := M.isLt
  have e : (M >>> (1 : Nat)).toNat = M.toNat / 2 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have e2 : (M >>> (1 : Nat) ||| 9223372036854775808).toNat = 2 ^ 63 + M.toNat / 2 := by
    rw [BitVec.toNat_or, e, Nat.or_comm, show (9223372036854775808 : W).toNat = 2 ^ 63 * 1 by decide, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  have o : decide (2 ^ 63 ≤ M.toNat) = true := decide_eq_true h
  refine mask_ext ?_ ?_
  · show (M >>> (1 : Nat) ||| 9223372036854775808).toNat % 2 ^ 63 = (M.toNat % 2 ^ 63) >>> 1 ||| (if decide (2 ^ 63 ≤ M.toNat) = true then 1 <<< 62 else 0)
    rw [o, e2, ite_eq_left rfl, Nat.shiftRight_eq_div_pow, Nat.or_comm, show 1 <<< 62 = 2 ^ 62 * 1 by decide, ← Nat.two_pow_add_eq_or_of_lt (by omega)]; omega
  · show decide (2 ^ 63 ≤ (M >>> (1 : Nat) ||| 9223372036854775808).toNat) = decide (2 ^ 63 ≤ M.toNat)
    rw [e2]; exact decide_eq_decide.2 (by omega)

theorem ow_clip1 {r : Nat} (h : r ≤ 63) (M : W) : ow (M &&& ((1 : W) <<< r - 1)) = (ow M).clip r := by
  have p : 2 ^ r ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) h
  have p0 : 0 < 2 ^ r := Nat.two_pow_pos r
  have e1 : ((1 : W) <<< r - 1).toNat = 2 ^ r - 1 := by
    rw [BitVec.toNat_sub, one_shl h, show (1 : W).toNat = 1 from rfl]; omega
  have e : (M &&& ((1 : W) <<< r - 1)).toNat = M.toNat % 2 ^ r := by rw [BitVec.toNat_and, e1, Nat.and_two_pow_sub_one_eq_mod]
  have l : M.toNat % 2 ^ r < 2 ^ 63 := Nat.lt_of_lt_of_le (Nat.mod_lt _ p0) p
  unfold NM.Mask.clip; rw [ite_eq_left h]
  refine mask_ext ?_ ?_
  · show (M &&& ((1 : W) <<< r - 1)).toNat % 2 ^ 63 = (M.toNat % 2 ^ 63) &&& (2 ^ r - 1)
    rw [e, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt l, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)]
  · show decide (2 ^ 63 ≤ (M &&& ((1 : W) <<< r - 1)).toNat) = false
    rw [e]; exact decide_eq_false (by omega)

theorem ow_clip2 {r : Nat} (h : ¬ r ≤ 63) (M : W) : ow M = (ow M).clip r := by
  unfold NM.Mask.clip; rw [ite_eq_right h]

/-- **`nd_mask`**: the whole mask is read. -/
theorem nd_mask_wp {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} {N M : W} (h : MaskAt C s.mem N M) : wp (Nm.l_nd_mask C N) (fun r s' => r = M ∧ Still s s') X s := by
  obtain ⟨w, h1, h2⟩ := h.ok
  dsimp only [Nm.l_nd_mask, Nm.s_nd_mask]
  refine wp_ev (a := w) (by exact h1) (wp_retS (wp_seqS (wp_ite (fun g => ?_) fun g => ?_)))
  · rcases h2 with ⟨c, -⟩ | ⟨-, -, c, -⟩
    · exact absurd g c
    · refine wp_ev (a := M) (by exact c) (wp_pure ?_)
      show wp _ _ _ _
      exact wp_pure ⟨rfl, rfl, rfl⟩
  · rcases h2 with ⟨-, c⟩ | ⟨c, -⟩
    · refine wp_pure ?_
      show wp _ _ _ _
      exact wp_pure ⟨c.symm, rfl, rfl⟩
    · exact absurd c g
end ConPanqueque.Lift.Nd
#print axioms ConPanqueque.Lift.Nd.ow_or
#print axioms ConPanqueque.Lift.Nd.ow_down2
#print axioms ConPanqueque.Lift.Nd.ow_clip1
#print axioms ConPanqueque.Lift.Nd.nd_mask_wp
