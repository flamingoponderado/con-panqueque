import ConPanqueque.T.SameLay
import ConPanqueque.T.Ind.CheckBlockK

/-!
# `checkBlock` at any block

`cbk_spec_any`: `cbk_spec` at any block (its facts bundled as `CBKFacts`).
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

section
variable {σ : Type}

/-- **`checkBlock` at any block** (`cbk_spec`, its facts bundled as `CBKFacts`). -/
theorem cbk_spec_any (mode : ConLeche.CheckMode) (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hs : C.side = false) (hpl : C.saved = none) (hc : CBKCodes mode C) (hf : ConPanqueque.Front.FrontOK C)
    (hg : TblGate C.fe) (hF : FlagsOK C.fe) (hL : LitsPinned C.fe C.pins)
    (heqS : ∀ (C' : Ctx), SameLay C C' → CtxOK C' → ∀ (H : List (BitVec 64)) (u v : LIdx) (s : AState)
      (lu lv : ConLeche.Level), denoteL s.store.ls u = some lu → denoteL s.store.ls v = some lv → CachesOK s →
      SpecR (σ := σ) (Pre (ctxH C' H) s [(LEq.pLa, Enc.idxW u), (LEq.pLb, Enc.idxW v)]) LLeq.eqvBody s (lvlEq? u v)
        (fun o w s' st => LLeq.PostOB (ctxH C' H) o w s' st))
    (block : List IConstantInfo) (p₀ : BlockShape) (osh : Nat) (hsh : ShapeRep C C.H osh p₀)
    (hfacts : CBKFacts mode C block p₀) (s : AState)
    (hck : ∃ env, CheckOK false env C.fe s ∧ ConLeche.EnvWF env ∧ ConRon.Bridge.Inductives.EnvRel env C.fe s.store)
    (hpa : ∀ sa : AState, sa.pins = C.pins → Ext C.St sa.store → PinsOK sa) :
    SpecR (σ := σ) (Pre C s (cbkParams.zip [cellA C osh])) (cbkBody C) s (checkBlock mode C.fe block p₀) (PostBlk C) :=
  cbk_spec mode ra C hok hs hpl hc hf hg hF hL heqS block p₀ osh hsh hfacts s hck hpa

end

end ConPanqueque.T.Ind
