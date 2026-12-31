import ConPanqueque.Lift.Trial.Verd
import ConPanqueque.Lift.Trial.NmLift

/-!
# Trial: only `main` gives a verdict: the check of the program's text
-/

namespace ConPanqueque.Lift
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact

def mainName : MlS := nm [109, 97, 105, 110]

set_option maxRecDepth 100000 in
theorem prog_noVd : (Nm.prog.all fun p => decide (p.1 = mainName) || noVd mainName p.2.2) = true := by decide +kernel

end ConPanqueque.Lift
#print axioms ConPanqueque.Lift.prog_noVd
