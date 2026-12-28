import ConPanqueque.Lift.Trial.Rk3Rec

/-!
# Trial: the definition of the machine's first state
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart Carry)

/-- The atoms at the start; small numbers stand for themselves. -/
def atomsI (name : Nat → Name) : Atoms := { atoms0 name (fun _ x => .natVal x) with litR := fun k x => k = 2 ∧ x < 2 ^ 32 }

/-- The cells of the special constants, as `fe_wintern` leaves them. -/
def cfgI : LitCfg := { natTy := 1, natZero := 2, natSucc := 3, boolTrue := 21, boolFalse := 22, strTy := 30, strOfList := 32, bytesTy := 33, arrayMk := 39, uint8 := 40, uint8OfNat := 41, listNil := 43, listCons := 44, charC := 46, charOfNat := 47 }

/-- **The first state.** -/
def fsI (name : Nat → Name) : State := { atoms := atomsI name, nodes := #[], vals := #[.none], frames := #[], cfg := cfgI }

end ConPanqueque.Lift.Front
