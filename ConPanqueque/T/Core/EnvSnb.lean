import ConPanqueque.T.Core.EnvOd
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# `spineNoBVar`: is the application spine's head certainly not a bound variable?

The env walk's argument check (`envArgChk`, `Arena/Core.lean`) reads the open argument when this says yes.
A walk down the `app` spine, `0` on fuel out or a `bvar` head, `1` on any other head.
-/

namespace ConPanqueque.T.WC

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big
open ConPanqueque.V.Enc

def fSnb := ofString "spineNoBVar"
def snbParams : List MlS := [wsF, wsH]

def snbCore : ProgHOL 64 :=
  .ite (.cmp .equal (vv wsF) (.const 0)) (.return (.const 0))
  (.seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv wsH)) (.seq eViewP
  (.ite (.cmp .equal (vv lDg) (.const 4))
    (.seq (.assign .local wsC1 (.load .one (vv lRp)))
      (.seq (.call (some (some (.local, wsR), none)) fSnb [.op .sub [vv wsF, .const 1], vv wsC1]) (.return (vv wsR))))
  (.ite (.cmp .equal (vv lDg) (.const 0)) (.return (.const 0)) (.return (.const 1)))))))

def snbBody : ProgHOL 64 := prologue wsLocals snbCore

section
variable {σ : Type}

def PostSnb (C : Ctx) (s : AState) (b : Bool) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  s' = s ∧ w = boolW b ∧ SR C s st

theorem postSnb_locals (C : Ctx) (s : AState) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostSnb C s a w s' st → PostSnb C s a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, sr_of_eq h3 rfl rfl rfl rfl⟩

theorem snb_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ wsLocals → (ctxEnv C ++ snbParams.zip vals).get x = none :=
  Knot.params_none C wsLocals snbParams vals (by decide) (by decide)

theorem snb_spec (C : Ctx) (hc : C.code.lookup fSnb = some (snbParams.map (fun p => (p, ShapeHOL.one)), snbBody, .one)) :
    ∀ n, n < 2 ^ 64 → ∀ (H : List (BitVec 64)) (h : EIdx) (s : AState),
      SpecR (σ := σ) (Pre (ctxH C H) s (snbParams.zip [BitVec.ofNat 64 n, Enc.idxW h])) snbBody s
        (pure (spineNoBVar s.store n h)) (PostSnb (ctxH C H) s) := by
  intro n
  induction n with
  | zero =>
    intro _ H h s
    refine specR_prologue (postSnb_locals _ _) (snb_none _ _) ?_
    unfold snbCore
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, snbParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    exact specR_returnI _ 0 rfl (fun t ht => ⟨rfl, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ n ih =>
    intro hn H h s
    refine specR_prologue (postSnb_locals _ _) (snb_none _ _) ?_
    unfold snbCore
    have hne := ofNat_succ_ne n (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, snbParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
      (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [Env.get, ctxEnv] <;> rfl) ?_
    refine specR_assignI lDh (vv wsH) (Enc.idxW h) (by decide) (by simp +decide [Env.get, snbParams, ctxEnv]) ?_
    refine specR_viewP (C := ctxH C H) h (by simp) (by simp +decide [Env.get] <;> rfl)
      (by simp +decide [Env.get, ctxEnv] <;> rfl) (by decide) (fun v P hv htn hsh => ?_)
    have hsp : spineNoBVar s.store (n + 1) h = (match v with
        | .app g _ => spineNoBVar s.store n g | .bvar _ => false | _ => true) := by
      cases v <;> simp only [spineNoBVar, hv]
    rw [hsp]
    rcases v with i | ⟨idx, ty⟩ | u | ⟨cn, cus⟩ | ⟨fx, ax⟩ | ⟨ty, b⟩ | ⟨ty, b⟩ | ⟨ty, vl, b⟩ | l | ⟨pn, pi, sub⟩
    · refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
      exact specR_returnI _ 0 rfl (fun t ht => ⟨rfl, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    · refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
      exact specR_returnI _ 1 rfl (fun t ht => ⟨rfl, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    · refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
      exact specR_returnI _ 1 rfl (fun t ht => ⟨rfl, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    · refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
      exact specR_returnI _ 1 rfl (fun t ht => ⟨rfl, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    · refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
      refine specR_loadI' wsC1 (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW fx) (by decide) (by simp) (by simp)
        (by simpa [encEView, Enc.encApp] using wordsAt_mem0 P _ _ []) ?_
      refine specR_congr (m' := (pure (spineNoBVar s.store n fx) : AM Bool) >>= fun r => pure r) (by simp) ?_
      refine specR_callNIH (C := ctxH C H) wsR fSnb snbParams [.op .sub [vv wsF, .const 1], vv wsC1] snbBody
        [BitVec.ofNat 64 n, Enc.idxW fx] (by decide) rfl (by decide) hc
        ⟨by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, snbParams, ctxEnv]; exact Ex.ofNat_succ_sub_one _,
          by simp +decide [sev, Env.get], trivial⟩
        (PostSnb (ctxH C H) s) (fun r w s' H' => w = boolW r ∧ s' = s ∧ H' = H)
        (fun r w s' st ⟨h1, h2, h3⟩ => ⟨H, List.prefix_refl _, ⟨h2, h1, rfl⟩, by subst h1; exact h3⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu snbParams _ rfl hlk) (ih (by omega) H fx s))
        (fun r w s' H' _ ⟨hw, hs', hH'⟩ => ?_)
      subst hw hs' hH'
      exact specR_returnI _ (boolW r) (by simp [sev, Env.get]) (fun t ht => ⟨rfl, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    · refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
      exact specR_returnI _ 1 rfl (fun t ht => ⟨rfl, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    · refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
      exact specR_returnI _ 1 rfl (fun t ht => ⟨rfl, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    · refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
      exact specR_returnI _ 1 rfl (fun t ht => ⟨rfl, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    · refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
      exact specR_returnI _ 1 rfl (fun t ht => ⟨rfl, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    · refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
      exact specR_returnI _ 1 rfl (fun t ht => ⟨rfl, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.WC
