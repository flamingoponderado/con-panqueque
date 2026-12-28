import ConPanqueque.Lift.Trial.QrQuot
import ConPanqueque.Lift.Trial.RunMain

/-!
# Trial: what is left to ask of the records

**`oddOk_of`**: the quotient's records are checked, so that only the gated names and the blocks are left.  **`nmRun_wp'`**: the run, with that.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Txt ConPanqueque.Lift.Nd
open ConLeche ConLeche.Frontend
open NM.L2 (State Snap)

universe w

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- **The gated names and the blocks can be checked** by their second reading. -/
def GateOk (V : Type w) [ConLeche.SetTheory V] (pins : List NatOpPinSet) (R : Tb3 σ C X) : Prop :=
  ∀ r (t : RowD) env g s1 kd, MdAt V env g → Iv3 R env g s1 → Rw3 R s1.mem r t.D t.a t.k t.l t.d t.st → P3 s1.mem t.k (t.k + (dcEs t.d).length) → (∃ fl, ld32 C s1.mem (rkrA r + 28) = some fl ∧ kd = fl &&& 255) →
    (GateD t.D ∨ ∃ tys cts rcs, t.d = .ind tys cts rcs) → (s1.mem 68719484768 ≠ 0 → StoOk env t.D) →
    wp (Nm.l_fe_rread C (nw t.a) kd) (fun _ s2 => ∃ env' g', StpM V (RecS R.cmp) (NM.L2.Oth2 V) (TyS R.cmp) pins (s1.mem 68719484768 = 0) env g t.D env' g' ∧ Iv3 R env' g' s2 ∧
      SameF s1.ffi s2.ffi ∧ ∀ q, Kp3 q → s2.mem q = s1.mem q) X s1

theorem oddOk_of {V : Type w} [ConLeche.SetTheory V] {pins : List NatOpPinSet} {R : Tb3 σ C X} (h : GateOk V pins R) : OddOk V pins R := fun r t env g s1 kd h0 h1 h2 h3 h5 o hS => by
  rcases o with o | o | o | o
  · exact h r t env g s1 kd h0 h1 h2 h3 h5 (.inl o) hS
  · exact (rec3_quot h1 h2 h3 (.inl o)).imp (fun _ _ ⟨e', g', a, b⟩ => ⟨e', g', a.m, b⟩) fun _ _ _ x => x
  · exact (rec3_quot h1 h2 h3 (.inr o)).imp (fun _ _ ⟨e', g', a, b⟩ => ⟨e', g', a.m, b⟩) fun _ _ _ x => x
  · exact h r t env g s1 kd h0 h1 h2 h3 h5 (.inr o) hS
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.oddOk_of
