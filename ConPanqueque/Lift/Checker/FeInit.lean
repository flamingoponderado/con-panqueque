import ConPanqueque.Lift.Checker.WatchInt
import ConPanqueque.Lift.Checker.LvlInit
import ConPanqueque.Lift.Checker.NdRoom
import ConPanqueque.Lift.Checker.LnCls
import ConPanqueque.Lift.Checker.AuxEnd

/-!
# `fe_init`
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Txt
open ConLeche

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

def nNAM : NT := ⟨68719482880, 172603998208, 28, 3⟩
def nPSET : NT := ⟨68719482944, 176898965504, 17, 3⟩
def nBLOB : NT := ⟨68719483008, 176901062656, 27, 3⟩
def nRWT : NT := ⟨68719483072, 179048546304, 26, 4⟩
def nXFT : NT := ⟨68719482112, 181196029952, 24, 4⟩
def feTabs : List NT := [nXFT, nRWT, nBLOB, nPSET, nNAM]

/-! ### The classes of the characters -/

/-- The table of the classes while it is written: those below `k` have their class. -/
def CtI (C : Ctx) (m0 : W → W) (k : Nat) (m : W → W) : Prop :=
  (∀ b, b < 256 → ld8 C m (136366260224 + nw b) = some (if 32 ≤ b ∧ b < k then 1 else 0)) ∧ ∀ q : W, ¬ (136366260224 ≤ q.toNat ∧ q.toNat < 136366260480) → m q = m0 q

theorem clA_nat {b : Nat} (h : b < 256) : (136366260224 + nw b : W).toNat = 136366260224 + b := by
  rw [BitVec.toNat_add, nw64 (by omega), show (136366260224 : W).toNat = 136366260224 from rfl]; omega

theorem cls_wp0 (hA : DomAll C) {s : St σ} (hz : ∀ q : W, q.toNat % 8 = 0 → 136366260224 ≤ q.toNat → q.toNat < 136366260480 → s.mem q = 0) {k : List W → PM σ SR} {Q : SR → St σ → Prop}
    (hK : ∀ s', s'.ffi = s.ffi → ClsT C s'.mem → (∀ q : W, ¬ (136366260224 ≤ q.toNat ∧ q.toNat < 136366260480) → s'.mem q = s.mem q) → wp (k []) Q X s') :
    wp ((PM.popS List.tail ((PM.while (fun x1 x2 => some (if x1.getD 0 0 < 128 then 1 else 0))
      (fun x => PM.upd (fun x_1 => st8 C x_1 (136366260224 + x.getD 0 0) 1) (PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1))))) (32 :: [])).seqS
        fun x => PM.upd (fun x => st8 C x (136366260224 + 34) 0) (PM.upd (fun x => st8 C x (136366260224 + 92) 0) (PM.pure (SR.norm x))))).seqS k) Q X s := by
  have dm : ∀ b, b < 256 → C.dom (align8 (136366260224 + nw b)) = true := fun b hb => by
    have h := clA_nat hb
    have h' := align8_toNat (136366260224 + nw b)
    exact hA _ (by omega) (by omega) (by omega)
  have fr : ∀ {b : Nat}, b < 256 → ∀ {m m' : W → W}, (∀ c, c ≠ align8 (136366260224 + nw b) → m' c = m c) → (∀ q : W, ¬ (136366260224 ≤ q.toNat ∧ q.toNat < 136366260480) → m q = s.mem q) →
      ∀ q : W, ¬ (136366260224 ≤ q.toNat ∧ q.toNat < 136366260480) → m' q = s.mem q := fun {b} hb {m m'} h h0 q hq => by
    have e := clA_nat hb
    have e' := align8_toNat (136366260224 + nw b)
    exact (h q (ne_of_toNat (by omega))).trans (h0 q hq)
  have ne : ∀ {a b : Nat}, a < 256 → b < 256 → a ≠ b → (136366260224 + nw a : W) ≠ 136366260224 + nw b := fun {a b} ha hb hab => ne_of_toNat (by rw [clA_nat ha, clA_nat hb]; omega)
  refine wp_seqS (wp_popS (wp_seqS ?_))
  refine wp_while (fun vs s' => ∃ k, 32 ≤ k ∧ k ≤ 128 ∧ vs = [nw k] ∧ CtI C s.mem k s'.mem ∧ s'.ffi = s.ffi) ?_ ⟨32, by decide, by decide, rfl, ⟨fun b hb => ?_, fun _ _ => rfl⟩, rfl⟩
  · rintro _ ⟨m1, k1, f1⟩ ⟨k, k0, k9, rfl, ⟨h1, h2⟩, f2⟩
    dsimp only at h1 h2 f2
    subst f2
    refine ⟨if k < 128 then 1 else 0, by show some (if nw k < nw 128 then (1 : W) else 0) = _; simp only [Txt.nw_lt (a := k) (b := 128) (by omega) (by omega)], fun y => ?_, fun y => ?_⟩
    · have hk : k = 128 := Decidable.byContradiction fun z => by rw [ite_eq_left (by omega)] at y; exact absurd y (by decide)
      subst hk
      obtain ⟨m2, a1, a2, a3, a4, -⟩ := st8_frame (C := C) (m := m1) (a := 136366260224 + nw 34) 0 (dm 34 (by decide))
      obtain ⟨m3, b1, b2, b3, b4, -⟩ := st8_frame (C := C) (m := m2) (a := 136366260224 + nw 92) 0 (dm 92 (by decide))
      refine wp_upd a1 (wp_upd b1 (wp_pure (hK _ rfl (fun b hb => ?_) (fr (b := 92) (by decide) b3 (fr (b := 34) (by decide) a3 h2)))))
      show ld8 C m3 _ = _
      by_cases c : b = 92
      · subst c; exact b2
      by_cases c' : b = 34
      · subst c'; exact (b4 _ (ne (by decide) (by decide) (by decide))).trans a2
      refine (b4 _ (ne hb (by decide) c)).trans ((a4 _ (ne hb (by decide) c')).trans ((h1 b hb).trans (congrArg some ?_)))
      unfold Txt.Plain
      by_cases d : 32 ≤ b ∧ b < 128
      · rw [ite_eq_left d, ite_eq_left (by omega)]
      · rw [ite_eq_right d, ite_eq_right (by omega)]
    · have hk : k < 128 := Decidable.not_not.mp fun z => y (ite_eq_right z)
      obtain ⟨m2, a1, a2, a3, a4, -⟩ := st8_frame (C := C) (m := m1) (a := 136366260224 + nw k) 1 (dm k (by omega))
      refine wp_upd a1 (wp_pure ⟨k + 1, by omega, by omega, ?_, ⟨fun b hb => ?_, fr (b := k) (by omega) a3 h2⟩, rfl⟩)
      · show [nw k + 1] = _
        rw [show nw k + 1 = nw (k + 1) from (BitVec.ofNat_add k 1).symm]
      · show ld8 C m2 _ = _
        by_cases c : b = k
        · subst c; rw [ite_eq_left (by omega)]; exact a2
        · refine (a4 _ (ne hb (by omega) c)).trans ((h1 b hb).trans (congrArg some ?_))
          by_cases d : 32 ≤ b ∧ b < k
          · rw [ite_eq_left d, ite_eq_left (by omega)]
          · rw [ite_eq_right d, ite_eq_right (by omega)]
  · have e := clA_nat hb
    have e' := align8_toNat (136366260224 + nw b)
    rw [ld8_eq, ite_eq_left (dm b hb), hz _ (by omega) (by omega) (by omega), ite_eq_right (by omega), show (0 : W).toNat = 0 from rfl, Nat.zero_div]; rfl

/-! ### The first name -/

/-- An empty index, and no name but the anonymous one. -/
theorem NmT.zero {m : W → W} {A : Nat → Nat} (h : Fresh' C m nNAM) (h1 : m 68719476784 = 1) (h2 : m 68719483416 = 118111600640) : NmT C m 1 Kw A 118111600640 := by
  refine ⟨by decide, by decide, h1, h2, by decide, by decide, by decide, fun i i1 i2 => absurd i2 (by omega), fun i i1 i2 => absurd i2 (by omega), fun i i1 i2 => absurd i2 (by omega), fun i i1 i2 => absurd i2 (by omega),
    fun i j i1 i2 => absurd i2 (by omega), ?_, fun i i1 i2 => absurd i2 (by omega)⟩
  obtain ⟨ib, b, nb, bits, slots, hR, l1, l2, l3⟩ := (show T8.Set8 C m aN pN 28 (fun _ => False) 0 from h)
  have b3 : 3 ≤ bits := Nat.le_trans hR.lo hR.il
  have b28 := hR.le
  have e : m (aN + 32) = BitVec.ofNat 64 (2 ^ (bits - 1)) := hR.desc.d4
  refine ⟨ib, b, nb, bits, slots, 2 ^ (bits - 1), ?_, e, l1, ?_, l2, fun x => ⟨fun ⟨i, i1, i2, _⟩ => absurd i2 (by omega), fun q => ((l3 x).2 q).elim⟩⟩
  · rw [← e]
    have u : upd1 m (aN + 32) (m (aN + 32)) = m := funext fun q => by
      by_cases c : q = aN + 32
      · rw [c, upd1_self]
      · exact upd1_ne _ _ c
    rw [u]; exact hR
  · have : 2 ^ (bits - 1) = 2 * 2 ^ (bits - 2) := by rw [← Nat.pow_succ']; congr 1; omega
    omega

end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.cls_wp0
#print axioms ConPanqueque.Lift.Front.NmT.zero
