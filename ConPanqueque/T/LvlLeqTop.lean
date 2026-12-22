import ConPanqueque.T.LvlEqQ
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# `Level.leq`

con-leche's `leq`, decided by `LvlAlg.leqTop` over level words; the program stops where that has no answer.
-/

namespace ConPanqueque.T.LLeq
open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExM ConPanqueque.T.LEq
open ConPanqueque.T.NEq ConPanqueque.T.LComb ConPanqueque.T.LSimp ConPanqueque.T.LSub

def fLeqTop := ofString "lvlLeqTop"

def leqTopBody : ProgHOL 64 :=
  prologue leqLocals
  (.seq (.call (some (some (.local, lA1), none)) fSimp [vv pLa])
  (.seq (.call (some (some (.local, lZ), none)) fSimp [vv pLb])
  (.seq (callLeqC lA1 lZ) (.ite (eqC lV 0) hang (.return (vv lV))))))

section
variable {σ : Type}

theorem leqTop_spec (C : Ctx) (hok : CtxOK C)
    (hcS : C.code.lookup fSubst = some (substParams.map (fun p => (p, ShapeHOL.one)), substBody C, .one))
    (hcN : C.code.lookup fNeq = some ([(pNa, .one), (pNb, .one)], neqBody, .one))
    (hcM : C.code.lookup fSimp = some ([(pLa, .one)], simpBody C, .one))
    (hcZn : C.code.lookup fNz = some ([(pLa, .one)], nzBody, .one))
    (hcC : C.code.lookup fComb = some ([(pLa, .one), (pLb, .one)], combBody C, .one))
    (hcB : C.code.lookup fByC = some (bcParams.map (fun p => (p, ShapeHOL.one)), bcBody C, .one))
    (hcI : C.code.lookup fITag = some ([(pLa, .one)], itagBody, .one))
    (hcR : C.code.lookup fImax = some (leqParams.map (fun p => (p, ShapeHOL.one)), imBody C, .one))
    (hcE : C.code.lookup fLvlEq = some ([(pLa, .one), (pLb, .one)], lvlEqBody, .one))
    (hcT : C.code.lookup fRest = some (leqParams.map (fun p => (p, ShapeHOL.one)), restBody, .one))
    (hcL : C.code.lookup fLeq = some (leqParams.map (fun p => (p, ShapeHOL.one)), leqBody, .one))
    (hcX : LvlXC C) :
    ∀ (H : List (BitVec 64)) (l r : ConLeche.Level) (wl wr : BitVec 64) (s : AState),
      LRep C.HB H s.store.ls wl l → LRep C.HB H s.store.ls wr r →
      SpecR (Pre (σ := σ) (ctxH C H) s [(pLa, wl), (pLb, wr)]) leqTopBody s
        (pure (ConLeche.Level.leq l r)) (PostLB (ctxH C H)) := by
  intro H l r wl wr s hl hr
  have RL := leqXAll (σ := σ) C hok hcS hcN hcM hcZn hcC hcB hcI hcR hcE hcT hcL hcX 10000 (by decide)
  refine specR_some (o := LvlAlg.leqTop l r) (fun b h => LvlAlg.leqTop_eq h) ?_
  refine specR_prologue (fun a w s' st L h => ⟨h.1, postOB_locals _ a w s' st L h.2⟩) (params_noneE _ _ _) ?_
  unfold LvlAlg.leqTop LvlAlg.defaultFuel
  generalize hsl : ConPanqueque.LvlAlg.simplify l = sl
  generalize hsr : ConPanqueque.LvlAlg.simplify r = sr
  refine specR_congr (m' := pure sl >>= fun _ => pure sr >>= fun _ => pure (LvlAlg.leqX 10000 sl sr))
    (by simp) ?_
  refine callLv_spec (C := ctxH C H) lA1 fSimp [pLa] [vv pLa] (simpBody C) [wl] (by decide) rfl (by decide) hcM
    ⟨by simp +decide [ctxEnv], trivial⟩ _ (hsl ▸ simp_spec C hok hcM hcZn hcC l H wl s hl) (fun H1 c1 hp1 hc1 => ?_)
  refine callLv_spec (C := ctxH C H1) lZ fSimp [pLa] [vv pLb] (simpBody C) [wr] (by decide) rfl (by decide) hcM
    ⟨by simp +decide [ctxEnv], trivial⟩ _ (hsr ▸ simp_spec C hok hcM hcZn hcC r H1 wr s (lrep_mono hp1 r wr hr))
    (fun H2 c2 hp2 hc2 => ?_)
  have hc1' := lrep_mono hp2 sl c1 hc1
  have hpre : H <+: H2 := hp1.trans hp2
  refine specR_congr (m' := pure (LvlAlg.leqX 10000 sl sr) >>= fun o => pure o) (by simp) ?_
  refine callOB_spec (C := ctxH C H2) lV fLeqX leqParams [.const (BitVec.ofNat 64 10000), vv lA1, vv lZ, .const 0] leqXBody
    [BitVec.ofNat 64 10000, c1, c2, iW 0]
    (by decide) rfl (by decide) hcX.leqX ⟨rfl, by simp +decide, by simp +decide, by rw [iW_zero]; rfl, trivial⟩ _
    (RL H2 sl sr c1 c2 0 s hc1' hc2 (by decide)) ?_
  rcases LvlAlg.leqX 10000 sl sr with _ | b1
  · refine specR_ifI _ 1 (by simp +decide [eqC, sev, obW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
  refine specR_ifI _ 0 (by cases b1 <;> simp +decide [eqC, sev, obW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
    (fun h => absurd rfl h) (fun _ => ?_)
  exact specR_returnI (vv lV) _ (by simp) (fun t ht => ⟨⟨_, rfl⟩, rfl, sr_weakenH (C := ctxH C H) (H := H2)
    (sr_of_eq ht.sr rfl rfl rfl rfl) hpre⟩)

end

end ConPanqueque.T.LLeq
