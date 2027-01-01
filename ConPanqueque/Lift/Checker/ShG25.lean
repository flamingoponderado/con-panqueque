import ConPanqueque.Lift.Checker.ShG24

/-!
# the group

`grp`: every function of the group answers what it says, for any clock.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model NM.L2 NM.Sh

theorem grp {σ : Type} {p : Pm} {φ : HolFfiState σ} {X : MlS → W → St σ → Prop} (K : Kx p φ X) (N : Nat) : Grp p φ X N := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    exact {
      core := fun _ _ _ h => step_core K ih h
      core1 := fun _ _ _ h => step_core1 K ih h
      whnf := fun _ _ _ h => step_whnf K ih h
      run := fun _ _ _ h => step_run K ih h
      runF := fun _ _ _ h => step_runF K ih h
      fld := fun _ _ _ h => step_fld K ih h
      nat := fun _ _ _ h => step_nat K ih h
      big := fun _ _ _ h => step_big K ih h
      blk := fun _ _ _ h => step_blk K ih h
      etaf := fun _ _ _ h => step_etaf K ih h
      major := fun _ _ _ h => step_major K ih h
      certs := fun _ _ _ h => step_certs K ih h
      dstep := fun _ _ _ h => step_dstep K ih h
      uc := fun _ _ _ h => step_uc K ih h
      dproj := fun _ _ _ h => step_dproj K ih h
      inf := fun _ _ _ h => step_inf K ih h
      inf1 := fun _ _ _ h => step_inf1 K ih h
      sort := fun _ _ _ h => step_sort K ih h
      ca := fun _ _ _ h => step_ca K ih h
      guard := fun _ _ _ h => step_guard K ih h
      pty := fun _ _ _ h => step_pty K ih h
      lets := fun _ _ _ h => step_lets K ih h
      chk := fun _ _ _ h => step_chk K ih h
      isprop := fun _ _ _ h => step_isprop K ih h
      eq := fun _ _ _ h => step_eq K ih h
      eq1 := fun _ _ _ h => step_eq1 K ih h
      eqb := fun _ _ _ h => step_eqb K ih h
      eqargs := fun _ _ _ h => step_eqargs K ih h
      eta := fun _ _ _ h => step_eta K ih h
      seta := fun _ _ _ h => step_seta K ih h }

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.grp
