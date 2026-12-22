import ConPanqueque.T.Core.LamBody
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# `dropArgs`: an application node without its last `k` arguments

A recursive function over `k`: an `app` handle recurses on its function; anything else (or `k = 0`) is returned.
-/

namespace ConPanqueque.T.WC

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big
open ConPanqueque.V.Enc

def drpK := ofString "dak"
def drpH := ofString "dah"
def drpF := ofString "daf"
def drpR := ofString "dar"
def fDrp := ofString "dropArgs"

def drpParams : List MlS := [drpK, drpH]
def drpLocals : List MlS := [lFl, lDh, lDt, lDg, lDi, lRp, lRn, drpF, drpR]

def drpCore : ProgHOL 64 :=
  .ite (.cmp .equal (vv drpK) (.const 0))
    (.return (vv drpH))
    (.ite (isAppE (vv drpH))
      (.seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv drpH)) (.seq eViewP
      (.seq (.assign .local drpF (.load .one (vv lRp)))
      (.seq (.call (some (some (.local, drpR), none)) fDrp [.op .sub [vv drpK, .const 1], vv drpF])
        (.return (vv drpR)))))))
      (.return (vv drpH)))

def drpBody : ProgHOL 64 := prologue drpLocals drpCore

section
variable {σ : Type}

theorem drp_spec (C : Ctx)
    (hcl : C.code.lookup fDrp = some (drpParams.map (fun p => (p, ShapeHOL.one)), drpBody, .one)) :
    ∀ k (h : EIdx) (s : AState), k < 2 ^ 64 →
      SpecR (σ := σ) (Pre C s (drpParams.zip [BitVec.ofNat 64 k, Enc.idxW h])) drpBody s (dropArgs k h) (PostK C) := by
  intro k
  induction k with
  | zero =>
    intro h s _
    refine specR_prologue (Knot.postK_locals C) (Knot.params_none C drpLocals drpParams _ (by decide) (by decide)) ?_
    unfold drpCore
    rw [dropArgs]
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, drpParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    exact specR_returnI _ (Enc.idxW h) (by simp +decide [Env.get, drpParams, ctxEnv])
      (fun t ht => ⟨C.H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ k ih =>
    intro h s hk
    refine specR_prologue (Knot.postK_locals C) (Knot.params_none C drpLocals drpParams _ (by decide) (by decide)) ?_
    unfold drpCore
    rw [dropArgs]
    have hne : BitVec.ofNat 64 (k + 1) ≠ 0 := by
      intro e; have := congrArg BitVec.toNat e; simp at this; omega
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, drpParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
      (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ (isAppW (Enc.idxW h)) (Ex2.sev_isApp _ drpH _ (by simp +decide [Env.get, drpParams, ctxEnv]))
      (fun hne' => ?_) (fun heq => ?_)
    · have htg : h.tag = 4 := (isApp_iff h).mp hne'
      rw [ite_eq_left (show (h.tag == ETag.app) = true by simp [htg, ETag.app])]
      refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [Env.get, ctxEnv]) ?_
      refine specR_assignI lDh (vv drpH) (Enc.idxW h) (by decide) (by simp +decide [Env.get, drpParams, ctxEnv]) ?_
      refine specR_viewP h (by simp) (by simp +decide [Env.get]) (by simp +decide [Env.get, ctxEnv]) (by decide)
        (fun v P hv htn _ => ?_)
      have h4 : v.tagN = 4 := by rw [htn, htg]; rfl
      obtain ⟨f, a, rfl⟩ := Big.tagN_app h4
      have hva : s.store.viewApp h = some (f, a) := viewApp_of_view (by rw [htg]; rfl) hv
      refine specR_runBind (by rw [viewApp_run, hva]) ?_
      refine specR_loadI' drpF (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW f) (by decide) (by simp +decide [Env.get]) (by simp)
        (by simpa [encEView, Enc.encApp] using wordsAt_mem0 P (Enc.idxW f) [Enc.idxW a] []) ?_
      refine specR_dropM ?_
      refine specR_congr (m' := dropArgs k f >>= fun r => pure r) (by simp) ?_
      refine specR_callKH drpR fDrp drpParams [.op .sub [vv drpK, .const 1], vv drpF] drpBody
        [BitVec.ofNat 64 k, Enc.idxW f] (by decide) rfl (by decide) hcl
        ⟨by simp +decide [sev, Env.get, drpParams, ctxEnv]; exact Ex.ofNat_succ_sub_one _, by simp +decide [Env.get], trivial⟩
        (ih f s (by omega)) (fun r s' H' hp => ?_)
      exact specR_returnI _ (Enc.idxW r) (by simp +decide [Env.get])
        (fun t ht => ⟨H', hp, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    · have htg : ¬ h.tag = 4 := fun t => by have := (isApp_iff h).mpr t; exact this heq
      rw [ite_eq_right (show ¬ (h.tag == ETag.app) = true by simpa [ETag.app] using htg)]
      exact specR_returnI _ (Enc.idxW h) (by simp +decide [Env.get, drpParams, ctxEnv])
        (fun t ht => ⟨C.H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.WC
