import ConPanqueque.T.Str.StrCtor
import ConPanqueque.T.Core.WcStep
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# The literal word's string bit
-/

namespace ConPanqueque.T.WC

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.Str
open ConPanqueque.V.Enc



theorem litW_and2 (fe : IFEnv) : litW fe &&& 2#64 = 2 * boolW fe.strLit := by
  unfold litW boolW; cases fe.natLit <;> cases fe.strLit <;> decide

end ConPanqueque.T.WC
