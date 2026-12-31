import ConPanqueque.Lift.Trial.Rk3Val
import ConPanqueque.Lift.Trial.LnMisc

/-!
# Trial: the third phase, the literals' flags between two records

**`Iv3.litsUpd`**: `fe_lits_upd` keeps the invariant between two records of the third phase.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend
open NM.L2 (State)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop} {R : Tb3 σ C X} {env : Env} {g : State} {s : St σ}

/-- **The flags of the literals, between two records.** -/
theorem Iv3.litsUpd (h : Iv3 R env g s) {Q : W → St σ → Prop} (hQ : ∀ w s', Iv3 R env g s' → s'.ffi = s.ffi → (∀ q, ¬ LitC q → s'.mem q = s.mem q) → Q w s') : wp (Nm.l_fe_lits_upd C) Q X s := by
  obtain ⟨slot, B, Rl, nn, S, Lp, ty, b, I, fs, l, c, h1, h2, h3, h4, h5, ho, hx, h6⟩ := h
  refine (lits_upd_wp R.hA h6.fr.dep.kinds h6.fr.dep.lits.toO).imp (fun w s' ⟨e1, e2, e3, e4⟩ => ?_) fun _ _ _ x => x
  obtain ⟨b1, b2⟩ := h6.fr.lits R.hA e2 (e3.toI e4)
  have pin : ∀ q, PinA q → s'.mem q = s.mem q := fun q hq => e2 q fun c => by
    rcases c with rfl | rfl | rfl <;> revert hq <;> unfold PinA <;> decide
  exact hQ w s' ⟨slot, B, Rl, nn, { S with fe := s'.mem }, Lp, ty, b, I, fs, l, c, h1, h2, h3, h4, h5.keep pin rfl (fun _ _ => rfl) rfl (fun _ _ x => x), ho.keep R.hA ho.of fun q hq => e2 q fun c => by rcases c with rfl | rfl | rfl <;> revert hq <;> decide,
    hx.keep R.hA fun q hq => e2 q fun c => by rcases c with rfl | rfl | rfl <;> revert hq <;> unfold ExW <;> decide, h6.step (by rw [e1]; exact .refl _) b1.p b2⟩ e1 e2

end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.Iv3.litsUpd
