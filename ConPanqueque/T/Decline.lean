import ConPanqueque.T.Spec

/-! # The declining exit

`declineHang`: the harness's `decline` (exit 2, the arena's code for a stream the checker does not handle),
then the endless loop, like `hang` with `decline` in place of `reject`.  It never returns, so it proves
like `hang`.  Used where con-leche declines (`notImplemented`) an axiom it does not support: the front
end's axiom record (`ConPanqueque/Front/AxiomRec.lean`) and `checkDecl` at an axiom
(`ConPanqueque/T/Decl/Axiom.lean`). -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic
open ConRon.Arena

namespace ConPanqueque.T

/-- The declining FFI call (a non-standard axiom): no arguments, nothing read or written.  The harness
exits with the decline verdict (exit 2); any other oracle answer continues into the endless loop. -/
def fDecline := ofString "decline"
def declineP : ProgHOL 64 := .extCall fDecline (.const 0) (.const 0) (.const 0) (.const 0)

/-- `hang` with `decline` in place of `reject`: like `hang`, it never returns. -/
def declineHang : ProgHOL 64 := .seq declineP (.seq hangLoop (.return (.const 0)))

theorem declineP_spec {σ : Type} (s : PanSemStateFiniteExact 64 σ) :
    Stop (evaluateHOLFiniteState s declineP).1 ∨ (evaluateHOLFiniteState s declineP).1 = none := by
  unfold declineP
  rw [evaluateHOLFiniteState_extCall_source]
  simp only [evalHOLFinite]
  simp [evalHOLExact]
  split
  · split
    · rename_i ev _; exact Or.inl (Or.inr ⟨ev, rfl⟩)
    · exact Or.inr rfl
  · rename_i hn; exact (hn [] [] rfl rfl).elim

theorem declineHang_stop {σ : Type} (s : PanSemStateFiniteExact 64 σ) :
    Stop (evaluateHOLFiniteState s declineHang).1 := by
  unfold declineHang
  rcases declineP_spec s with h | h
  · exact seq_stop _ _ _ h
  · rw [seq_normal _ (show evaluateHOLFiniteState s declineP = (none, (evaluateHOLFiniteState s declineP).2) by
      rw [← h])]
    rw [hangTail_spec _ _ rfl]; exact stop_timeOut

theorem specR_declineHangI {σ α : Type} {P : PState σ → Prop} {s : AState} {m : AM α}
    {R : α → BitVec 64 → AState → PState σ → Prop} : SpecR P declineHang s m R := by
  intro t _
  exact Or.inl (declineHang_stop t)

end ConPanqueque.T
