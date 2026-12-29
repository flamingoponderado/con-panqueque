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
def cfgI : LitCfg := { natTy := 2, natZero := 3, natSucc := 4, boolTrue := 22, boolFalse := 23, strTy := 31, strOfList := 33, bytesTy := 34, arrayMk := 40, uint8 := 41, uint8OfNat := 42, listNil := 44, listCons := 45, charC := 47, charOfNat := 48 }

/-- **The first state.** -/
def fsI (name : Nat → Name) : State := { atoms := atomsI name, nodes := #[], vals := #[.none], frames := #[], cfg := cfgI }

end ConPanqueque.Lift.Front
