import ConPanqueque.T.Core.ReduceProj
import ConPanqueque.T.Str.Proj
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# `litProj` as `reduceProjCore` takes it

`T/Core/ReduceProj.lean` calls `litProj` by name and asks for `LitPjAt`; `T/Str/Proj.lean`'s `pjBody` gives it.
-/

namespace ConPanqueque.T.Str

variable {σ : Type}

theorem fLitProj_eq : fLitProj = WC.fLitPj := rfl
theorem pjParams_eq : pjParams = WC.lpjParams := rfl

/-- **`LitPjAt`**, from the code of `litProj` and the flag function `litByteFound` at every heap image. -/
theorem litPjAt (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : ProjCodes C)
    (B : ProgHOL 64) (hLB : ∀ H, LitByteAt σ (ctxH C H) B)
    (hpj : C.code.lookup fLitProj = some (pjParams.map (fun p => (p, ShapeHOL.one)), pjBody C, .one)) :
    WC.LitPjAt σ C :=
  fun H => ⟨pjBody C, hpj, fun s sn i c hi => pj_spec ra (ctxH C H) (ctxOK_H hok H) (projCodes_H hc H) B (hLB H) s sn i c hi⟩

end ConPanqueque.T.Str
