import ConPanqueque.Lift.Trial.EvalTop
import ConPanqueque.Lift.Trial.LvlStart

/-!
# Trial: the evaluator over the program's own level functions
-/

namespace ConPanqueque.Lift.Lvl
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Stores

/-- **`eval` and `evalw` are the model's evaluator** without and with the origins (`wr`), with levels substituted by the program's `linst` and `lsinst`: no contract of a function of the
program is assumed. -/
theorem eval_lvl {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop} (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C)
    (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (S : SPar) {wr : Bool} {cells : Array NM.L2.FCell} {nn : Nat} {ty : Gh} (N : Nat) :
    EvalAt (lvlSvc hctx hD hX slot S) cells nn ty wr N (lEval C wr) :=
  eval_all hctx (lvlOps_ok slot) N

end ConPanqueque.Lift.Lvl
#print axioms ConPanqueque.Lift.Lvl.eval_lvl
