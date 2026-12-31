import ConPanqueque.Lift.Checker.NmLift
import ConPanqueque.Lift.Checker.ValsGrow
import ConPanqueque.Lift.Checker.MemoFlat

/-!
# The proved functions are functions of the whole program

The trials lift small files cut out of `nm.pnk`; the functions they prove are the ones of the whole
program (`Checker/NmLift.lean`, generated: `docs/new-machine/LIFT.md`).
-/

namespace ConPanqueque.Lift
open Flapjack.Pancake.PanLang
variable {σ : Type}
theorem br_double (C : Ctx) (d : W) : Nm.l_rtab_double (σ := σ) C d = Memo.l_rtab_double C d := rfl
theorem br_enter (C : Ctx) (a b c : W) : Nm.l_rtab_enter (σ := σ) C a b c = Memo.l_rtab_enter C a b c := rfl
theorem br_grow (C : Ctx) (a : W) : Nm.l_vt_grow_ret (σ := σ) C a = Vals.l_vt_grow_ret C a := rfl
theorem br_new (C : Ctx) (a b c d e f : W) : Nm.l_intern_new (σ := σ) C a b c d e f = Vals.l_intern_new C a b c d e f := rfl
theorem br_intern (C : Ctx) (a b c d : W) : Nm.l_intern (σ := σ) C a b c d = Vals.l_intern C a b c d := rfl
theorem br_put (C : Ctx) (a b c : W) : Nm.l_memo_put (σ := σ) C a b c = Memo.l_memo_put C a b c := rfl
theorem br_ev (C : Ctx) (a : W) : Nm.l_ev_get (σ := σ) C a = Memo.l_ev_get C a := rfl
theorem br_ty (C : Ctx) (a : W) : Nm.l_tyt_get (σ := σ) C a = Memo.l_tyt_get C a := rfl
end ConPanqueque.Lift
#print axioms ConPanqueque.Lift.br_intern
#print axioms ConPanqueque.Lift.br_put
