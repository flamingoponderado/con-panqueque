import ConPanqueque.T.Ind.ConsCtors
import ConPanqueque.T.Decl.PinNames
import ConPanqueque.T.Ind.LpsEq
import ConPanqueque.Start.PinName

/-!
# Shared by the recursor pin checks (`targetRecPins`; `RecPinsAll`)
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC
open ConPanqueque.Start (vPn vKa strStepP strStep_spec strBytes)
open ConPanqueque.Front (FrontOK frontOK_H)

/-- The stream-side part of `targetRecPins` the port does not re-check: the block splits with one former per
member, the recursors as read, and the constructors in block order. -/
def SplitOK (p : BlockShape) (block : List IConstantInfo) : Prop :=
  ∃ cvTs cs rs, blockSplit block = some (cvTs, cs, rs) ∧ cvTs.length = p.k ∧ rs.length = p.recs.length ∧
    p.allCtors.map (·.1.name) = cs.map (·.1.name)

theorem am_bind_run {α β : Type} {x : AM α} {f : α → AM β} {s s1 : AState} {a : α} (h : x s = .ok (a, s1)) :
    (x >>= f) s = f a s1 := by rw [AM.bind_apply, h]; rfl

end ConPanqueque.T.Ind
