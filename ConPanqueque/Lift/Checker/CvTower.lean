import ConPanqueque.Lift.Checker.CvProj
import ConPanqueque.Lift.Checker.InferFKnot
import ConPanqueque.Lift.Checker.CvUnitR
import ConPanqueque.Lift.Checker.CvApp
import ConPanqueque.Lift.Checker.CvUWp
import ConPanqueque.Lift.Checker.CvSeta
import ConPanqueque.Lift.Checker.CvHead
import ConPanqueque.Lift.Checker.CvLam
import ConPanqueque.Lift.Checker.CvPi

/-!
# conversion at a level of the tower

`towC`, `towL`, `towU`: `cv`, `cv_lazy`, `conv_u` of the model at a level; `towM`: what `cv_lazy` calls there.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName addK optW)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open NM.L2

variable {σ : Type}

section
variable (slot : Nat → Nat → Nat) (cmp : LvlCmp)

/-- The oracle of a level. -/
noncomputable def towOr (k : Nat) : Orc6 := towO (lvlOps slot) (lvlInst slot) litOps lvlLo cmp (k, 0)
/-- The rules of conversion of a level. -/
noncomputable def towCa (k : Nat) : CvArms := (partsOf (lvlOps slot) (lvlInst slot) litOps lvlLo cmp k).cva (towOr slot cmp k)
/-- `whnf_core` of a level. -/
noncomputable def towWc (ch : Bool) (i : Nat × Nat) (v : Nat) : K Nat := whnfCore2 (lvlOps slot) (towSx (lvlOps slot) (lvlInst slot) litOps lvlLo cmp i.1) i.2 ch v
/-- `cv` at a level. -/
noncomputable def towC (i : Nat × Nat) : Nat → Nat → Option Nat → K Bool := convT2 (towOr slot cmp i.1).isProof (towCa slot cmp i.1) (fun n => towWc slot cmp true (i.1, n)) i.2
/-- `cv_lazy` at a level. -/
noncomputable def towL (i : Nat × Nat) : Nat → Nat → Option Nat → K Bool := lazy2 (towOr slot cmp i.1).isProof (towCa slot cmp i.1) (fun n => towWc slot cmp true (i.1, n)) i.2
/-- `conv_u` at a level. -/
noncomputable def towU (i : Nat × Nat) : Nat → Nat → K Bool := convU2 (towOr slot cmp i.1).isProof (towCa slot cmp i.1) (fun n => towWc slot cmp true (i.1, n)) i.2
/-- `app_rule` at a level. -/
noncomputable def towAt (i : Nat × Nat) : Nat → Nat → K Bool := appT2 (towOr slot cmp i.1).isProof (towCa slot cmp i.1) (fun n => towWc slot cmp true (i.1, n)) i.2
/-- The last rules of `cv_lazy` at a level. -/
noncomputable def towFi (i : Nat × Nat) : Nat → Nat → Option Nat → K Bool := finT2 (towOr slot cmp i.1).isProof (towCa slot cmp i.1) (fun n => towWc slot cmp true (i.1, n)) i.2
/-- `cv_proj` at a level. -/
noncomputable def towPj (i : Nat × Nat) : Nat → Nat → Nat → Nat → K Bool := projT2 (towOr slot cmp i.1).isProof (towCa slot cmp i.1) (fun n => towWc slot cmp true (i.1, n)) i.2
noncomputable def towIv (i : Nat × Nat) (v : Nat) : K Nat := towIo (lvlOps slot) (lvlInst slot) litOps lvlLo cmp i v

/-- **What `cv_lazy` calls at a level.** -/
noncomputable def towM : LzM where
  Cv := towC slot cmp
  Cu := towU slot cmp
  Wh := towWh slot cmp
  Aa i := applyAll2 (lvlOps slot) (towSx (lvlOps slot) (lvlInst slot) litOps lvlLo cmp i.1) i.2
  Lt i v := lit2 litOps (towWh slot cmp i) v
  Wc := towWc slot cmp true
  Wf := towWc slot cmp false
  Um i v := unfoldM2 (lvlOps slot) (towSx (lvlOps slot) (lvlInst slot) litOps lvlLo cmp i.1) i.2 v
  Ap i := appRuleP2 (lvlOps slot) i.1 (headOk2 cmp (towPj slot cmp i)) (headTy2 (towP slot cmp i) (towIv slot cmp i)) (towC slot cmp i) (towWh slot cmp i)
  Os i := oneSided2 (str2 litOps) (towWc slot cmp false i)
  Se i := seta2 cmp (towC slot cmp i) (towWh slot cmp i) (towIv slot cmp i)
  Un i := unitRule2 (unitLike2 (lvlInst slot) (lvlOps slot) cmp i.1 (towWh slot cmp i) (towP slot cmp i) 64) (towP slot cmp i) (towCk slot cmp i) (towIv slot cmp i)
  Lz := towL slot cmp
  At := towAt slot cmp
  Pj := towPj slot cmp
  Fi := towFi slot cmp
  Pr i := (towSx (lvlOps slot) (lvlInst slot) litOps lvlLo cmp i.1).proj

theorem towL_succ (k n u v : Nat) (A : Option Nat) : towL slot cmp (k, n + 1) u v A = (towM slot cmp).Arm (lvlOps slot) cmp (k, n) u v A := by
  unfold towL; rw [lazy2]; rfl

theorem towAt_succ (k n u v : Nat) : towAt slot cmp (k, n + 1) u v = (towM slot cmp).Ap (k, n) u v := by
  unfold towAt; rw [appT2]; rfl

theorem towFi_succ (k n u v : Nat) (A : Option Nat) : towFi slot cmp (k, n + 1) u v A = (towM slot cmp).Fa (lvlOps slot) (k, n) u v A := by
  unfold towFi; rw [finT2]; rfl

theorem towPj_succ (k n sn i u v : Nat) : towPj slot cmp (k, n + 1) sn i u v =
    projRule2 ((towM slot cmp).Wc (k, n)) ((towM slot cmp).Um (k, n)) ((towM slot cmp).At (k, n)) ((towM slot cmp).Pr (k, n)) ((towM slot cmp).Cv (k, n)) sn i u v := by
  unfold towPj; rw [projT2]; rfl

theorem towC_succ (k n u v : Nat) (A : Option Nat) : towC slot cmp (k, n + 1) u v A =
    cvShell (same2 (fun w => dropP2 (towP slot cmp (k, n)) w) (towOr slot cmp k).isProof (towU slot cmp (k, n))) (towOr slot cmp k).isProof (towWc slot cmp true (k, n)) (towL slot cmp (k, n)) u v A := by
  unfold towC; rw [convT2]; rfl

theorem towU_succ (k n u v : Nat) : towU slot cmp (k, n + 1) u v =
    convUStep2 (lvlOps slot) k (towC slot cmp (k, n)) (towU slot cmp (k, n)) (towP slot cmp (k, n)) (towCk slot cmp (k, n)) u v := by
  unfold towU; rw [convU2]; rfl

theorem towL_arm {fs fs' : State} {u v : Nat} {A : Option Nat} {r : Bool} (h : Runs (fun k => (towM slot cmp).Arm (lvlOps slot) cmp k u v A) fs r fs') : Runs (fun k => towL slot cmp k u v A) fs r fs' :=
  Runs.succ (h.eq fun i => congrFun (towL_succ slot cmp i.1 i.2 u v A) fs)

theorem towAt_arm {fs fs' : State} {u v : Nat} {r : Bool} (h : Runs (fun k => (towM slot cmp).Ap k u v) fs r fs') : Runs (fun k => towAt slot cmp k u v) fs r fs' :=
  Runs.succ (h.eq fun i => congrFun (towAt_succ slot cmp i.1 i.2 u v) fs)
theorem towFi_arm {fs fs' : State} {u v : Nat} {A : Option Nat} {r : Bool} (h : Runs (fun k => (towM slot cmp).Fa (lvlOps slot) k u v A) fs r fs') : Runs (fun k => towFi slot cmp k u v A) fs r fs' :=
  Runs.succ (h.eq fun i => congrFun (towFi_succ slot cmp i.1 i.2 u v A) fs)
end
end ConPanqueque.Lift.Stores
