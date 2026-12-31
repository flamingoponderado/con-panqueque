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

theorem ow_down1 {M : W} (h : M.toNat < 2 ^ 63) (fr : Nat) : ow (M >>> (1 : Nat)) = (ow M).down fr := by
  have e : (M >>> (1 : Nat)).toNat = M.toNat / 2 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have o : decide (2 ^ 63 ≤ M.toNat) = false := decide_eq_false (by omega)
  refine mask_ext ?_ ?_
  · show (M >>> (1 : Nat)).toNat % 2 ^ 63 = (M.toNat % 2 ^ 63) >>> 1 ||| (if (decide (2 ^ 63 ≤ M.toNat) && fr == 63) = true then 1 <<< 62 else 0)
    rw [o, e, Bool.false_and, ite_eq_right (by decide), Nat.or_zero, Nat.shiftRight_eq_div_pow]; omega
  · show decide (2 ^ 63 ≤ (M >>> (1 : Nat)).toNat) = decide (2 ^ 63 ≤ M.toNat)
    rw [e]; exact decide_eq_decide.2 (by omega)

/-- `MSHIFT`, `FSHIFT` -/
def shM (M F : W) : W := (M &&& 9223372036854775807) >>> (1 : Nat) ||| (9223372036854775808 : W) ||| (if F = 63 then (1 : W) else 0) <<< (62 : Nat)
def shF (F : W) : W := F - if F ≠ 63 then 1 else 0

theorem or_hi {A C : W} {c : Nat} (l : A.toNat < 2 ^ 62) (h : C.toNat = 2 ^ 62 * c) : (A ||| C).toNat = 2 ^ 62 * c + A.toNat := by
  rw [BitVec.toNat_or, h, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt l]

theorem shM_nat (M F : W) : (shM M F).toNat = 2 ^ 63 + (if F.toNat = 63 then 2 ^ 62 else 0) + M.toNat % 2 ^ 63 / 2 := by
  have e : ((M &&& 9223372036854775807) >>> (1 : Nat)).toNat = M.toNat % 2 ^ 63 / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_and, show (9223372036854775807 : W).toNat = 2 ^ 63 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have c : F = 63 ↔ F.toNat = 63 := ⟨fun x => by rw [x]; rfl, fun x => BitVec.eq_of_toNat_eq x⟩
  have l : M.toNat % 2 ^ 63 / 2 < 2 ^ 62 := by omega
  unfold shM
  by_cases q : F.toNat = 63
  · rw [ite_eq_left (c.2 q), ite_eq_left q]
    exact (congrArg BitVec.toNat (BitVec.or_assoc _ _ _)).trans ((or_hi (c := 3) (by rw [e]; exact l) (by decide)).trans (by rw [e]))
  · rw [ite_eq_right (fun x => q (c.1 x)), ite_eq_right q]
    exact (congrArg BitVec.toNat (BitVec.or_assoc _ _ _)).trans ((or_hi (c := 2) (by rw [e]; exact l) (by decide)).trans (by rw [e]))

theorem ow_down2 {M F : W} (h : 2 ^ 63 ≤ M.toNat) : ow (shM M F) = (ow M).down F.toNat := by
  have := M.isLt
  have e2 := shM_nat M F
  have o : decide (2 ^ 63 ≤ M.toNat) = true := decide_eq_true h
  refine mask_ext ?_ ?_
  · show (shM M F).toNat % 2 ^ 63 = (M.toNat % 2 ^ 63) >>> 1 ||| (if (decide (2 ^ 63 ≤ M.toNat) && F.toNat == 63) = true then 1 <<< 62 else 0)
    rw [o, e2, Bool.true_and, Nat.shiftRight_eq_div_pow]
    by_cases q : F.toNat = 63
    · rw [ite_eq_left q, ite_eq_left (by rw [q]; rfl), Nat.or_comm, show 1 <<< 62 = 2 ^ 62 * 1 by decide, ← Nat.two_pow_add_eq_or_of_lt (by omega)]; omega
    · rw [ite_eq_right q, ite_eq_right (by simpa using q), Nat.or_zero]; omega
  · show decide (2 ^ 63 ≤ (shM M F).toNat) = decide (2 ^ 63 ≤ M.toNat)
    rw [e2]; exact decide_eq_decide.2 (by omega)

theorem shF_nat {F : W} (h : 63 ≤ F.toNat) : (shF F).toNat = if F.toNat = 63 then 63 else F.toNat - 1 := by
  have := F.isLt
  have c : F = 63 ↔ F.toNat = 63 := ⟨fun x => by rw [x]; rfl, fun x => BitVec.eq_of_toNat_eq x⟩
  unfold shF
  by_cases q : F.toNat = 63
  · rw [ite_eq_right (fun x => x (c.2 q)), ite_eq_left q, BitVec.toNat_sub, show (0 : W).toNat = 0 from rfl]; omega
  · rw [ite_eq_left (fun x => q (c.1 x)), ite_eq_right q, BitVec.toNat_sub, show (1 : W).toNat = 1 from rfl]; omega

/-- The mask word `M` and the bound `F` say what `p` says. -/
def Cm (M F : W) (p : NM.Mask × Nat) : Prop := ow M = p.1 ∧ F.toNat = p.2

theorem ow_ovf {M : W} : (ow M).ovf = true ↔ 2 ^ 63 ≤ M.toNat := by
  show decide (2 ^ 63 ≤ M.toNat) = true ↔ _; exact decide_eq_true_iff

/-- A mask has one word. -/
theorem ow_inj {A B : W} (h : ow A = ow B) : A = B := by
  have h1 : A.toNat % 2 ^ 63 = B.toNat % 2 ^ 63 := congrArg NM.Mask.low h
  have h2 : decide (2 ^ 63 ≤ A.toNat) = decide (2 ^ 63 ≤ B.toNat) := congrArg NM.Mask.ovf h
  have h2 := decide_eq_decide.1 h2
  exact BitVec.eq_of_toNat_eq (by have := A.isLt; have := B.isLt; omega)

/-- **Seen from outside a binder**: with the overflow bit, and without. -/
theorem Cm.down2 {M F : W} (h : 2 ^ 63 ≤ M.toNat) (h63 : 63 ≤ F.toNat) : Cm (shM M F) (shF F) ((ow M).down F.toNat, (ow M).fdown F.toNat) :=
  ⟨ow_down2 h, by rw [shF_nat h63]; unfold NM.Mask.fdown; rw [ite_eq_left (ow_ovf.2 h)]⟩
theorem Cm.down1 {M F : W} (h : M.toNat < 2 ^ 63) : Cm (M >>> (1 : Nat)) 4294967295 ((ow M).down F.toNat, (ow M).fdown F.toNat) :=
  ⟨ow_down1 h _, by unfold NM.Mask.fdown; rw [ite_eq_right (fun x => by have := ow_ovf.1 x; omega)]; rfl⟩
/-- The bound after the cut: it stays with the overflow bit, else there is none. -/
def Fcut (M F : W) (fr : Nat) : Prop := (2 ^ 63 ≤ M.toNat → F.toNat = fr) ∧ (M.toNat < 2 ^ 63 → F = 4294967295)

/-- The cut, from the cut mask. -/
theorem Cm.cut {M F : W} {m : NM.Mask} {r fr : Nat} (h : ow M = m.clip r) (h1 : Fcut M F fr) : Cm M F (NM.Mask.cut r m fr) := by
  refine ⟨h, ?_⟩
  show _ = if (m.clip r).ovf = true then fr else NM.Mask.nofar
  rw [← h]
  by_cases q : 2 ^ 63 ≤ M.toNat
  · rw [ite_eq_left (ow_ovf.2 q), h1.1 q]
  · rw [ite_eq_right (fun x => q (ow_ovf.1 x)), h1.2 (by omega)]; rfl

/-- What a term's mask and bound are like. -/
theorem Cm.no {M F : W} {t : ConLeche.Expr} (h : Cm M F (NM.nmaskF t)) : (M.toNat < 2 ^ 63 → F = 4294967295) ∧ 63 ≤ F.toNat ∧ F.toNat ≤ 4294967295 := by
  obtain ⟨h1, h2⟩ := h
  have g : F.toNat = NM.nfar t := h2
  have := NM.nfar_ge t
  refine ⟨fun q => ?_, by omega, by rw [g]; exact this.2⟩
  have o : (NM.nmask t).ovf = false := by
    show (NM.nmaskF t).1.ovf = false
    rw [← h1]; exact decide_eq_false (by omega)
  exact BitVec.eq_of_toNat_eq (by rw [g, NM.nfar_no o]; rfl)

/-- The smaller bound. -/
theorem min_far {P : W → Prop} {x y : W} (h1 : x < y → P x) (h2 : ¬ x < y → P y) : ∃ z, z.toNat = min x.toNat y.toNat ∧ P z := by
  by_cases h : x < y
  · exact ⟨x, by rw [BitVec.lt_def] at h; omega, h1 h⟩
  · exact ⟨y, by rw [BitVec.lt_def] at h; omega, h2 h⟩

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
