import ConPanqueque.T.Core.NatLitCtor
import ConPanqueque.T.Core.ProjLit
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# `litToCtorIfNat`: a `Nat` literal major premise in constructor form

A `Nat` literal (row word `0`) under `natLit` goes one layer (`natLitToCtor`); every other handle is returned as is.
-/

namespace ConPanqueque.T.WC

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.Str
open ConPanqueque.V.Enc

def lmH := ofString "lmh"
def lmW := ofString "lmw"
def lmL := ofString "lml"
def lmR := ofString "lmr"
def fLm := ofString "litToCtorIfNat"

@[simp] theorem lm_lmW_ne_lmL : lmW ≠ lmL := by decide
@[simp] theorem lm_lmW_ne_lmR : lmW ≠ lmR := by decide
@[simp] theorem lm_lmW_ne_lFl : lmW ≠ lFl := by decide
@[simp] theorem lm_lFl_ne_lmW : lFl ≠ lmW := by decide
@[simp] theorem lm_lmW_ne_lDh : lmW ≠ lDh := by decide
@[simp] theorem lm_lDh_ne_lmW : lDh ≠ lmW := by decide
@[simp] theorem lm_lmW_ne_lDt : lmW ≠ lDt := by decide
@[simp] theorem lm_lDt_ne_lmW : lDt ≠ lmW := by decide
@[simp] theorem lm_lmW_ne_lDg : lmW ≠ lDg := by decide
@[simp] theorem lm_lDg_ne_lmW : lDg ≠ lmW := by decide
@[simp] theorem lm_lmW_ne_lDi : lmW ≠ lDi := by decide
@[simp] theorem lm_lDi_ne_lmW : lDi ≠ lmW := by decide
@[simp] theorem lm_lmW_ne_lRp : lmW ≠ lRp := by decide
@[simp] theorem lm_lRp_ne_lmW : lRp ≠ lmW := by decide
@[simp] theorem lm_lmW_ne_lRn : lmW ≠ lRn := by decide
@[simp] theorem lm_lRn_ne_lmW : lRn ≠ lmW := by decide
@[simp] theorem lm_lmW_ne_lFle : lmW ≠ lFle := by decide
@[simp] theorem lm_lFle_ne_lmW : lFle ≠ lmW := by decide
@[simp] theorem lm_lmW_ne_lDir : lmW ≠ lDir := by decide
@[simp] theorem lm_lDir_ne_lmW : lDir ≠ lmW := by decide
@[simp] theorem lm_lmW_ne_lKb : lmW ≠ lKb := by decide
@[simp] theorem lm_lKb_ne_lmW : lKb ≠ lmW := by decide
@[simp] theorem lm_lmW_ne_kFu : lmW ≠ kFu := by decide
@[simp] theorem lm_kFu_ne_lmW : kFu ≠ lmW := by decide
@[simp] theorem lm_lmW_ne_kD : lmW ≠ kD := by decide
@[simp] theorem lm_kD_ne_lmW : kD ≠ lmW := by decide
@[simp] theorem lm_lmW_ne_kE : lmW ≠ kE := by decide
@[simp] theorem lm_kE_ne_lmW : kE ≠ lmW := by decide
@[simp] theorem lm_lmL_ne_lmW : lmL ≠ lmW := by decide
@[simp] theorem lm_lmL_ne_lmR : lmL ≠ lmR := by decide
@[simp] theorem lm_lmL_ne_lFl : lmL ≠ lFl := by decide
@[simp] theorem lm_lFl_ne_lmL : lFl ≠ lmL := by decide
@[simp] theorem lm_lmL_ne_lDh : lmL ≠ lDh := by decide
@[simp] theorem lm_lDh_ne_lmL : lDh ≠ lmL := by decide
@[simp] theorem lm_lmL_ne_lDt : lmL ≠ lDt := by decide
@[simp] theorem lm_lDt_ne_lmL : lDt ≠ lmL := by decide
@[simp] theorem lm_lmL_ne_lDg : lmL ≠ lDg := by decide
@[simp] theorem lm_lDg_ne_lmL : lDg ≠ lmL := by decide
@[simp] theorem lm_lmL_ne_lDi : lmL ≠ lDi := by decide
@[simp] theorem lm_lDi_ne_lmL : lDi ≠ lmL := by decide
@[simp] theorem lm_lmL_ne_lRp : lmL ≠ lRp := by decide
@[simp] theorem lm_lRp_ne_lmL : lRp ≠ lmL := by decide
@[simp] theorem lm_lmL_ne_lRn : lmL ≠ lRn := by decide
@[simp] theorem lm_lRn_ne_lmL : lRn ≠ lmL := by decide
@[simp] theorem lm_lmL_ne_lFle : lmL ≠ lFle := by decide
@[simp] theorem lm_lFle_ne_lmL : lFle ≠ lmL := by decide
@[simp] theorem lm_lmL_ne_lDir : lmL ≠ lDir := by decide
@[simp] theorem lm_lDir_ne_lmL : lDir ≠ lmL := by decide
@[simp] theorem lm_lmL_ne_lKb : lmL ≠ lKb := by decide
@[simp] theorem lm_lKb_ne_lmL : lKb ≠ lmL := by decide
@[simp] theorem lm_lmL_ne_kFu : lmL ≠ kFu := by decide
@[simp] theorem lm_kFu_ne_lmL : kFu ≠ lmL := by decide
@[simp] theorem lm_lmL_ne_kD : lmL ≠ kD := by decide
@[simp] theorem lm_kD_ne_lmL : kD ≠ lmL := by decide
@[simp] theorem lm_lmL_ne_kE : lmL ≠ kE := by decide
@[simp] theorem lm_kE_ne_lmL : kE ≠ lmL := by decide
@[simp] theorem lm_lmR_ne_lmW : lmR ≠ lmW := by decide
@[simp] theorem lm_lmR_ne_lmL : lmR ≠ lmL := by decide
@[simp] theorem lm_lmR_ne_lFl : lmR ≠ lFl := by decide
@[simp] theorem lm_lFl_ne_lmR : lFl ≠ lmR := by decide
@[simp] theorem lm_lmR_ne_lDh : lmR ≠ lDh := by decide
@[simp] theorem lm_lDh_ne_lmR : lDh ≠ lmR := by decide
@[simp] theorem lm_lmR_ne_lDt : lmR ≠ lDt := by decide
@[simp] theorem lm_lDt_ne_lmR : lDt ≠ lmR := by decide
@[simp] theorem lm_lmR_ne_lDg : lmR ≠ lDg := by decide
@[simp] theorem lm_lDg_ne_lmR : lDg ≠ lmR := by decide
@[simp] theorem lm_lmR_ne_lDi : lmR ≠ lDi := by decide
@[simp] theorem lm_lDi_ne_lmR : lDi ≠ lmR := by decide
@[simp] theorem lm_lmR_ne_lRp : lmR ≠ lRp := by decide
@[simp] theorem lm_lRp_ne_lmR : lRp ≠ lmR := by decide
@[simp] theorem lm_lmR_ne_lRn : lmR ≠ lRn := by decide
@[simp] theorem lm_lRn_ne_lmR : lRn ≠ lmR := by decide
@[simp] theorem lm_lmR_ne_lFle : lmR ≠ lFle := by decide
@[simp] theorem lm_lFle_ne_lmR : lFle ≠ lmR := by decide
@[simp] theorem lm_lmR_ne_lDir : lmR ≠ lDir := by decide
@[simp] theorem lm_lDir_ne_lmR : lDir ≠ lmR := by decide
@[simp] theorem lm_lmR_ne_lKb : lmR ≠ lKb := by decide
@[simp] theorem lm_lKb_ne_lmR : lKb ≠ lmR := by decide
@[simp] theorem lm_lmR_ne_kFu : lmR ≠ kFu := by decide
@[simp] theorem lm_kFu_ne_lmR : kFu ≠ lmR := by decide
@[simp] theorem lm_lmR_ne_kD : lmR ≠ kD := by decide
@[simp] theorem lm_kD_ne_lmR : kD ≠ lmR := by decide
@[simp] theorem lm_lmR_ne_kE : lmR ≠ kE := by decide
@[simp] theorem lm_kE_ne_lmR : kE ≠ lmR := by decide
@[simp] theorem lm_lmW_ne_lmH : lmW ≠ lmH := by decide
@[simp] theorem lm_lmL_ne_lmH : lmL ≠ lmH := by decide
@[simp] theorem lm_lmH_ne_lmW : lmH ≠ lmW := by decide
@[simp] theorem lm_lmH_ne_lmL : lmH ≠ lmL := by decide
@[simp] theorem lm_lmH_ne_lmR : lmH ≠ lmR := by decide
@[simp] theorem lm_lmH_ne_lFl : lmH ≠ lFl := by decide
@[simp] theorem lm_lFl_ne_lmH : lFl ≠ lmH := by decide
@[simp] theorem lm_lmH_ne_lDh : lmH ≠ lDh := by decide
@[simp] theorem lm_lDh_ne_lmH : lDh ≠ lmH := by decide
@[simp] theorem lm_lmH_ne_lDt : lmH ≠ lDt := by decide
@[simp] theorem lm_lDt_ne_lmH : lDt ≠ lmH := by decide
@[simp] theorem lm_lmH_ne_lDg : lmH ≠ lDg := by decide
@[simp] theorem lm_lDg_ne_lmH : lDg ≠ lmH := by decide
@[simp] theorem lm_lmH_ne_lDi : lmH ≠ lDi := by decide
@[simp] theorem lm_lDi_ne_lmH : lDi ≠ lmH := by decide
@[simp] theorem lm_lmH_ne_lRp : lmH ≠ lRp := by decide
@[simp] theorem lm_lRp_ne_lmH : lRp ≠ lmH := by decide
@[simp] theorem lm_lmH_ne_lRn : lmH ≠ lRn := by decide
@[simp] theorem lm_lRn_ne_lmH : lRn ≠ lmH := by decide
@[simp] theorem lm_lmH_ne_lFle : lmH ≠ lFle := by decide
@[simp] theorem lm_lFle_ne_lmH : lFle ≠ lmH := by decide
@[simp] theorem lm_lmH_ne_lDir : lmH ≠ lDir := by decide
@[simp] theorem lm_lDir_ne_lmH : lDir ≠ lmH := by decide
@[simp] theorem lm_lmH_ne_lKb : lmH ≠ lKb := by decide
@[simp] theorem lm_lKb_ne_lmH : lKb ≠ lmH := by decide
@[simp] theorem lm_lmH_ne_kFu : lmH ≠ kFu := by decide
@[simp] theorem lm_kFu_ne_lmH : kFu ≠ lmH := by decide
@[simp] theorem lm_lmH_ne_kD : lmH ≠ kD := by decide
@[simp] theorem lm_kD_ne_lmH : kD ≠ lmH := by decide
@[simp] theorem lm_lmH_ne_kE : lmH ≠ kE := by decide
@[simp] theorem lm_kE_ne_lmH : kE ≠ lmH := by decide
@[simp] theorem lm_lmR_ne_lmH : lmR ≠ lmH := by decide

def lmLocals : List MlS := [lFl, lDh, lDt, lDg, lDi, lRp, lRn, lmW, lmL, lmR]

def lmCore : ProgHOL 64 :=
  .ite (tagIsE lmH 8)
    (.seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv lmH)) (.seq eViewP
    (.seq (.assign .local lmW (.load .one (vv lRp)))
    (.ite (.cmp .equal (vv lmW) (.const 0))
      (.seq (.assign .local lmL (.var .global gLit))
      (.ite (.op .and [vv lmL, .const 1])
        (.seq (.call (some (some (.local, lmR), none)) fNl [vv lmH]) (.return (vv lmR)))
        (.return (vv lmH))))
      (.return (vv lmH)))))))
    (.return (vv lmH))

def lmBody : ProgHOL 64 := prologue lmLocals lmCore

section
variable {σ : Type}

theorem lm_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ lmLocals → (ctxEnv C ++ [lmH].zip vals).get x = none :=
  Knot.params_none C lmLocals [lmH] vals (by decide) (by decide)

theorem lm_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx)
    (hok : CtxOK C) (hcn : NlCodes C)
    (hcl : C.code.lookup fNl = some ([(nlH, ShapeHOL.one)], nlBody C, .one))
    (s : AState) (h : EIdx) :
    SpecR (σ := σ) (Pre C s [(lmH, Enc.idxW h)]) lmBody s (litToCtorIfNat C.fe h) (PostK C) := by
  refine specR_prologue (Knot.postK_locals C) (lm_none C [Enc.idxW h]) ?_
  unfold lmCore litToCtorIfNat
  have hret : ∀ {Γ : Env} {M : Mem}, Γ.get lmH = some (Enc.idxW h) →
      SpecR (σ := σ) (Inv C s Γ M (ctxLocals ++ lmLocals)) (.return (vv lmH)) s (pure h) (PostK C) :=
    fun hE => specR_returnI _ (Enc.idxW h) (by simpa using hE)
      (fun t ht => ⟨C.H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  refine Knot.specR_tagIteV lmH h 8 (by decide) (by decide) (by simp +decide [Env.get, ctxEnv])
    (fun htg => ?_) (fun htg => ?_)
  · rw [ite_eq_left (show (h.tag == ETag.lit) = true by simp [htg, ETag.lit])]
    refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [Env.get, ctxEnv]) ?_
    refine specR_assignI lDh (vv lmH) (Enc.idxW h) (by decide) (by simp +decide [Env.get, ctxEnv]) ?_
    refine ILP.specR_viewIv h (by simp) (by simp +decide [Env.get]) (by simp +decide [Env.get, ctxEnv]) (by decide)
      (fun v P hv htn _ => ?_)
    have h8 : v.tagN = 8 := by rw [htn, htg]; rfl
    obtain ⟨l, rfl⟩ := tagN_lit h8
    cases l with
    | natVal m =>
      refine specR_loadI' lmW (vv lRp) P (P + BitVec.ofNat 64 0) 0 (by decide) (by simp) (by simp)
        (by simpa [encEView, Enc.encLit] using wordsAt_mem0 P 0 (limbs m) []) ?_
      refine specR_ifI _ 1 (by simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
        (fun h => absurd h (by decide))
      dsimp only
      refine specR_gLitI lmL (by decide) ?_
      by_cases hnl : C.fe.natLit = true
      · refine specR_ifI _ 1 (by simp [sev, litW_and1, hnl, boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
        rw [ite_eq_left hnl]
        refine specR_dropM ?_
        refine specR_congr (m' := natLitToConstructor m >>= fun r => pure r) (by simp) ?_
        refine specR_callKH lmR fNl [nlH] [vv lmH] (nlBody C) [Enc.idxW h] (by decide) rfl (by decide) hcl
          ⟨by simp +decide [Env.get, ctxEnv], trivial⟩ (nl_spec ra C hok hcn s h m hv)
          (fun r s1 H1 hp1 => ?_)
        exact specR_returnI _ (Enc.idxW r) (by simp)
          (fun t ht => ⟨H1, hp1, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
      · have hf : C.fe.natLit = false := by simpa using hnl
        refine specR_ifI _ 0 (by simp [sev, litW_and1, hf, boolW]) (fun h => absurd rfl h) (fun _ => ?_)
        rw [ite_eq_right hnl]
        exact hret (by simp +decide [Env.get, ctxEnv])
    | strVal str =>
      refine specR_loadI' lmW (vv lRp) P (P + BitVec.ofNat 64 0) 1 (by decide) (by simp) (by simp)
        (by simpa [encEView, Enc.encLit] using wordsAt_mem0 P 1 (strW str) []) ?_
      refine specR_ifI _ 0 (by simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h)
        (fun _ => ?_)
      exact hret (by simp +decide [Env.get, ctxEnv])
    | byteArrayVal b =>
      refine specR_loadI' lmW (vv lRp) P (P + BitVec.ofNat 64 0) 2 (by decide) (by simp) (by simp)
        (by simpa [encEView, Enc.encLit] using wordsAt_mem0 P 2 (bytesW b) []) ?_
      refine specR_ifI _ 0 (by simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h)
        (fun _ => ?_)
      exact hret (by simp +decide [Env.get, ctxEnv])
  · rw [ite_eq_right (show ¬ (h.tag == ETag.lit) = true by simpa [ETag.lit] using htg)]
    exact hret (by simp +decide [Env.get, ctxEnv])

end

end ConPanqueque.T.WC
