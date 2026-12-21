import ConPanqueque.T.Copy
import ConPanqueque.T.Ex.Small
import ConPanqueque.T.Ex.CapBlk
import ConPanqueque.T.Ex.SpineLoop
import ConPanqueque.T.Knot
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# `getAppArgs`

The arguments of an application spine, as a block: the spine's two loops (`SW.spineP`, `T/Ex/SpineLoop.lean`)
build `[head, args, nodes]` and the argument block is returned. The twin's `getAppArgs` is the spine's argument
vector (`SW.getAppArgs_of_spine`).
-/

namespace ConPanqueque.T.ExG
open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExM

def fGaa := ofString "getAppArgs"

/-- The locals of the earlier recursive `getAppArgs` (other walks still declare these). -/
def gaaLocals : List MlS := inst1Locals ++ [lSrc, lDst, lCi, lCz, lCn]

def gaaBody (C : Ctx) : ProgHOL 64 := prologue SW.spLocals (SW.spineP C pFu pH (.return (vv SW.sT)))

abbrev DG : List MlS := ctxLocals ++ gaaLocals

section
variable {σ : Type}

/-- The plain-block statement. -/
theorem gaa_spec (C : Ctx) (hok : CtxOK C)
    (_hcode : C.code.lookup fGaa = some ([(pFu, .one), (pH, .one)], gaaBody C, .one)) :
    ∀ n, n < 2 ^ 64 → ∀ (H : List (BitVec 64)) (h : EIdx) (s : AState),
      SpecR (Pre (σ := σ) (ctxH C H) s [(pFu, BitVec.ofNat 64 n), (pH, Enc.idxW h)]) (gaaBody C) s
        (getAppArgs n h) (PostA (ctxH C H)) := by
  intro n hn H h s
  refine specR_prologue (postA_locals _)
    (fun x hx => Knot.params_none (ctxH C H) SW.spLocals [pFu, pH] [BitVec.ofNat 64 n, Enc.idxW h]
      (by decide) (by decide) x hx) ?_
  have e : SW.spineP (ctxH C H) pFu pH (.return (vv SW.sT)) = SW.spineP C pFu pH (.return (vv SW.sT)) := rfl
  rw [← e]
  refine SW.spine_spec (ctxH C H) (ctxOK_H hok H) s _ pFu pH n h hn (by decide) (by decide)
    (by simp +decide [Env.get, ctxEnv]) (by simp +decide [Env.get, ctxEnv])
    (by simp +decide [Env.get, ctxEnv] <;> rfl) (by simp +decide [Env.get, ctxEnv] <;> rfl)
    (fun r H' o pn Γ' hrun hp _ gT' _ _ _ ba _ => ?_)
  refine specR_congr (m' := pure r.2.1.toList) (SW.getAppArgs_of_spine n h s r s hrun) ?_
  exact specR_returnI (vv SW.sT) (cellA (ctxH C H) (o + 3)) (by simp only [sev, vv]; exact gT')
    (fun t ht => ⟨H', o + 3, hp, rfl, ba, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.ExG
