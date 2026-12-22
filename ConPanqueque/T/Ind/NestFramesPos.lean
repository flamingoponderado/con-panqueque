import ConPanqueque.T.Ind.NestFramesCont

/-!
# Nested positivity through container frames: `nestPosF`

At fuel `n + 1` from itself and `nestContF` at `n` (the container's levels read off the current store, so the
container is walked at the floor raised to it).
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

theorem contains_findIdx (l : List NIdx) (x : NIdx) : l.contains x = (l.findIdx? (· == x)).isSome := by
  rw [List.findIdx?_isSome, Bool.eq_iff_iff]; simp [List.any_eq_true]

section
variable {σ : Type}

theorem nqf_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ gaaLocals ++ nqfLocals → (ctxEnv C ++ nqfParams.zip vals).get x = none :=
  Knot.params_none C (gaaLocals ++ nqfLocals) nqfParams vals (by decide) (by decide)

theorem postNQF_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostNQF C a w s' st → PostNQF C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', o, on, hp, hw, h1, h2, h3, h4, hs⟩ => ⟨H', o, on, hp, hw, h1, h2, h3, h4, sr_of_eq hs rfl rfl rfl rfl⟩

/-- The answer `[k, x, ns]`. -/
theorem nqf_ret (C : Ctx) (hok : CtxOK C) {s : AState} {Γ : Env} {M : Mem} (H Hb : List (BitVec 64)) (hbH : Hb <+: H)
    (ke xe ne : ExpHOL 64) (k : NestFieldKind) (x : EIdx) (ns : NestState) (on : Nat) (hns : NSRep C H on ns)
    (hk : ∀ v, sev ((nqfR, v) :: Γ) ke = some (kindW k)) (hx : ∀ v, sev ((nqfR, v) :: Γ) xe = some (Enc.idxW x))
    (hn : ∀ v, sev ((nqfR, v) :: Γ) ne = some (cellA C on)) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M (ctxLocals ++ (gaaLocals ++ nqfLocals))) (nqfRet C ke xe ne) s
      (pure (k, x, ns)) (PostNQF (ctxH C Hb)) := by
  unfold nqfRet
  refine specR_alloc3I (ctxOK_H hok H) nqfR ke xe ne (kindW k) (Enc.idxW x) (cellA C on) (by decide) hk hx hn
    (fun H2 ws hp2 hws => ?_)
  obtain ⟨g0, g1, g2⟩ := img3_get H2 ws (kindW k) (Enc.idxW x) (cellA C on) hws
  have h3 := img3_prefix H2 ws (kindW k) (Enc.idxW x) (cellA C on) hws
  have hp3 : H <+: _ := (hp2 : H <+: H2).trans h3
  exact specR_returnI (vv nqfR) (cellA C H2.length) (by simp [sev, Env.get_cons]; rfl) (fun t ht =>
    ⟨_, H2.length, on, hbH.trans hp3, rfl, g0, g1, g2, nsRep_mono hp3 hns, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

/-- **`nestPosF`** at fuel `0` hangs. -/
theorem nqf_zero (mode : ConLeche.CheckMode) (C : Ctx) (om : Nat) (ctx : NestCtx) (pp : Nat) :
    NQFSpec (σ := σ) mode C om ctx pp 0 := by
  intro prog pg ns ons dep kb e H s hp hpg hns hd hk hn
  refine specR_prologue (postNQF_locals _) (nqf_none _ _) ?_
  exact specR_ifI _ 1 (by simp +decide [sev, Env.get, nqfParams, cxW, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
    (fun _ => specR_hangI) (fun h => absurd h (by decide))

set_option maxHeartbeats 200000000 in
/-- **`nestPosF`** at fuel `n + 1`, from itself and `nestContF` (at every good context) at `n`. -/
theorem nqf_succ (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (C : Ctx)
    (ms : List MemberShape) (om : Nat) (ctx : NestCtx) (pp : Nat) (hG : NGood σ mode C ms om ctx pp) (n : Nat)
    (hnq : NQFSpec (σ := σ) mode C om ctx pp n)
    (hncf : ∀ C', NGood σ mode C' ms om ctx pp → NCFSpec (σ := σ) mode C' om ctx pp n) :
    NQFSpec (σ := σ) mode C om ctx pp (n + 1) := by
  intro prog pg ns ons dep kb e H s hp hpg hns hd hkb hn58
  have hok := hG.hok
  have hc := hG.hc
  have hE := hG.hE
  have hM := hE.hM
  have hml := hE.hml
  have hnP := hE.hnP
  have hplg := hpg.2.1
  have hW : ∀ (H' : List (BitVec 64)) s1, C.H <+: H' → ∀ d e', d < 2 ^ 63 → Callee (σ := σ) (ctxH C H') kParams
      [BitVec.ofNat 64 checkFuel, BitVec.ofNat 64 d, Enc.idxW e'] (whnfE C fWB) s1 (whnf mode C.fe checkFuel d e')
      (PostK (ctxH C H')) := fun H' s1 _ d e' hd =>
    whnfTop ra mode (ctxOK_H hok H') (kcodes_H hG.hk H') (allCodes_H hG.hac H') hG.hs s1 d hd e'
  refine specR_prologue (postNQF_locals _) (nqf_none _ _) ?_
  have hne : BitVec.ofNat 64 (n + 1) ≠ 0#64 := ofNat_ne_zero (n + 1) (by omega) (by omega)
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get, nqfParams, cxW, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hne])
    (fun h => absurd rfl h) (fun _ => ?_)
  rw [nestPos]
  have hhi : ctx.hiAt prog.length = ctx.nP + ms.length + prog.length := by simp [NestCtx.hiAt, hE.hN]
  have hhi0 : ctx.hiAt 0 = ctx.nP + ms.length := by simp [NestCtx.hiAt, hE.hN]
  have hhib : ctx.hiAt prog.length < 2 ^ 58 := by omega
  refine UD.specR_heapLoadI' (C := ctxH C H) nqfLm (vv nqfMs) om _ (get_prefix hM.1 hp) (by decide) (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv] <;> rfl) ?_
  refine specR_assignI nqfHi0 _ (BitVec.ofNat 64 (ctx.hiAt 0)) (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv, hhi0]; rw [BitVec.ofNat_add_ofNat]) ?_
  obtain ⟨osg, hlg, hbg, hrg⟩ := hpg.1
  refine UD.specR_heapLoadI' (C := ctxH C H) nqfLp (vv nqfPg) pg _
    (show H[pg]? = some (BitVec.ofNat 64 prog.length) by simpa [hlg] using hbg.1) (by decide) (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv] <;> rfl) ?_
  refine specR_assignI nqfHi _ (BitVec.ofNat 64 (ctx.hiAt prog.length)) (by decide)
    (by simp +decide [sev, Env.get_cons, hhi, hhi0]; try rw [BitVec.ofNat_add_ofNat]) ?_
  refine Big.specR_callKC (C := ctxH C H) nqfW fW kParams [.const (BitVec.ofNat 64 checkFuel), vv nqfD, vv nqfE]
    (whnfE C fWB) [BitVec.ofNat 64 checkFuel, BitVec.ofNat 64 dep, Enc.idxW e] (by decide) rfl (by decide) hc.w
    ⟨rfl, (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv]), trivial⟩ (hW H s (hp.trans (List.prefix_refl _)) dep e (by omega)) (fun w s1 H1 hp1 _ => ?_)
  have hp1' : H <+: H1 := hp1
  have hpH1 : C.H <+: H1 := hp.trans hp1'
  refine specR_callNIH (C := ctxH C H1) nqfO fNocTop ntParams [vv nqfW, vv nqfMs, vv nqfNp, vv nqfHi] ntBody
    [Enc.idxW w, cellA C om, BitVec.ofNat 64 ctx.nP, BitVec.ofNat 64 (ctx.hiAt prog.length)] (by decide) rfl (by decide)
    hc.nt.top ⟨by simp +decide [sev, Env.get_cons], (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv]), by simp +decide [sev, Env.get_cons], trivial⟩
    (PostB (ctxH C H1)) (fun a w _ _ => w = boolW a) (fun a w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ntParams _ rfl hlk) (by
      have h := nt_spec (σ := σ) C hok hc.nt ms om hM (by omega) ctx.nP (ctx.hiAt prog.length) (by omega) (by omega) w H1 s1
        hpH1
      rw [← hE.hN] at h; exact h))
    (fun b2 w2 s2 H2 hp2 hw2 => ?_)
  subst hw2
  have hp2' : H1 <+: H2 := hp2
  have hpH2 : H <+: H2 := hp1'.trans hp2'
  cases b2
  · refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    simp only [Bool.not_false, ↓reduceIte]
    refine specR_callNIH (C := ctxH C H2) nqfO fNocTop ntParams [vv nqfE, vv nqfMs, vv nqfNp, vv nqfHi] ntBody
      [Enc.idxW e, cellA C om, BitVec.ofNat 64 ctx.nP, BitVec.ofNat 64 (ctx.hiAt prog.length)] (by decide) rfl
      (by decide) hc.nt.top ⟨(by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv]), by simp +decide [sev, Env.get_cons], trivial⟩
      (PostB (ctxH C H2)) (fun a w _ _ => w = boolW a) (fun a w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ntParams _ rfl hlk) (by
        have h := nt_spec (σ := σ) C hok hc.nt ms om hM (by omega) ctx.nP (ctx.hiAt prog.length) (by omega) (by omega) e
          H2 s2 (hp.trans hpH2)
        rw [← hE.hN] at h; exact h))
      (fun b3 w3 s3 H3 hp3 hw3 => ?_)
    subst hw3
    have hp3' : H2 <+: H3 := hp3
    have hpH3 : H <+: H3 := hpH2.trans hp3'
    cases b3
    · refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact nqf_ret C hok H3 H hpH3 (.const 0) (vv nqfE) (vv nqfNs) .ordinary e ns ons (nsRep_mono hpH3 hns)
        (fun _ => by simp [sev, kindW]) (fun _ => (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv])) (fun _ => (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv] <;> rfl))
    · refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      simp only [↓reduceIte]
      exact nqf_ret C hok H3 H hpH3 (.const 0) (vv nqfW) (vv nqfNs) .ordinary w ns ons (nsRep_mono hpH3 hns)
        (fun _ => by simp [sev, kindW]) (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv] <;> rfl))
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
    (fun h => absurd rfl h) (fun _ => ?_)
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine Knot.specR_tagIteV nqfW w 6 (by decide) (by decide) (by simp +decide [Env.get_cons]) (fun htg => ?_) (fun htg => ?_)
  · rw [ite_eq_left (show (w.tag == ETag.forallE) = true by simp [htg, ETag.forallE])]
    unfold nqfForall
    refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [Env.get_cons, Env.get, nqfParams, cxW, ctxEnv] <;> rfl) ?_
    refine specR_assignI lDh (vv nqfW) (Enc.idxW w) (by decide) (by simp +decide [sev, Env.get_cons]) ?_
    refine ConPanqueque.T.Big.specR_viewP (C := ctxH C H2) w (by simp) (by simp +decide [Env.get_cons, Env.get] <;> rfl)
      (by simp +decide [Env.get_cons, Env.get, nqfParams, cxW, ctxEnv] <;> rfl) (by decide) (fun v P hv htn _ => ?_)
    have h6 : v.tagN = 6 := by rw [htn, htg]; rfl
    obtain ⟨ty, b, rfl⟩ : ∃ ty b, v = .forallE ty b := by
      cases v <;> simp [ENodeView.tagN] at h6 ⊢
    have hvb : s2.store.viewBind w = some (ty, b) := WC.viewBind_of_view_forallE (by rw [htg]; rfl) hv
    refine specR_runBind (by rw [WC.viewBind_run, hvb]) ?_
    dsimp only
    refine specR_loadI' nqfA (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW ty) (by decide) (by simp [sev, Env.get_cons]) (by simp)
      (by simpa [encEView, Enc.encBind] using wordsAt_mem0 P (Enc.idxW ty) [Enc.idxW b] []) ?_
    refine specR_loadI' nqfB _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW b) (by decide) (by simp +decide [sev, Env.get_cons]) rfl
      (by simpa [encEView, Enc.encBind] using wordsAt_mem1 P (Enc.idxW ty) (Enc.idxW b) [] []) ?_
    refine specR_callNIH (C := ctxH C H2) nqfO fNocTop ntParams [vv nqfA, vv nqfMs, vv nqfNp, vv nqfHi] ntBody
      [Enc.idxW ty, cellA C om, BitVec.ofNat 64 ctx.nP, BitVec.ofNat 64 (ctx.hiAt prog.length)] (by decide) rfl (by decide)
      hc.nt.top ⟨by simp +decide [sev, Env.get_cons], (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv]), by simp +decide [sev, Env.get_cons], trivial⟩
      (PostB (ctxH C H2)) (fun a w _ _ => w = boolW a) (fun a w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ntParams _ rfl hlk) (by
        have h := nt_spec (σ := σ) C hok hc.nt ms om hM (by omega) ctx.nP (ctx.hiAt prog.length) (by omega) (by omega) ty
          H2 s2 (hp.trans hpH2)
        rw [← hE.hN] at h; exact h))
      (fun b3 w3 s3 H3 hp3 hw3 => ?_)
    subst hw3
    have hp3' : H2 <+: H3 := hp3
    have hpH3 : H <+: H3 := hpH2.trans hp3'
    cases b3
    · refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ILP.specR_internFVarI ra (ctxOK_H hok H3) hc.fv nqfF (vv nqfA) (vv nqfD) ty dep (by omega) (by decide)
        (by simp +decide [sev, Env.get_cons]) (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv]) (fun fv s4 => ?_)
      refine ILP.callE_spec (C := ctxH C H3) nqfB2 ExI.fInst1F [pFu, pH, ExI.pV, ExI.pD]
        [.const (BitVec.ofNat 64 coreWalkFuel), vv nqfB, vv nqfF, .const 0] (ExI.fastBody C)
        [BitVec.ofNat 64 coreWalkFuel, Enc.idxW b, Enc.idxW fv, BitVec.ofNat 64 0] (by decide) rfl (by decide) hc.i1
        ⟨rfl, by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], rfl, trivial⟩
        (ExI.fast_spec ra (ctxH C H3) (ctxOK_H hok H3) (ExIS.codes_H C H3 hc.i1c) s4 coreWalkFuel b fv 0
          CV.coreWalkFuel_lt (by decide)) (fun b2 s5 => ?_)
      refine specR_callNIH (C := ctxH C H3) nqfQ fNqf nqfParams
        ([.op .sub [vv nqfFu, .const 1], .op .add [vv nqfD, .const 1], .op .add [vv nqfKb, .const 1], vv nqfB2,
          vv nqfPg, vv nqfNs] ++ cxArgs nqfMs nqfNp nqfLv nqfPp nqfSrt nqfBd) (nqfBody C)
        ([BitVec.ofNat 64 n, BitVec.ofNat 64 (dep + 1), BitVec.ofNat 64 (kb + 1), Enc.idxW b2, cellA C pg, cellA C ons] ++
          cxW C om ctx pp) (by decide) rfl (by decide) hc.nqf
        ⟨by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv]; exact ofNat_succ_sub_one n,
          by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv]; exact e_succ dep,
          by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv]; exact e_succ kb,
          by simp +decide [sev, Env.get_cons], (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv]), trivial⟩
        (PostNQF (ctxH C H3)) (fun r w _ H' => ∃ op on, w = cellA C op ∧ H'[op]? = some (kindW r.1) ∧
          H'[op + 1]? = some (Enc.idxW r.2.1) ∧ H'[op + 2]? = some (cellA C on) ∧ NSRep C H' on r.2.2)
        (fun r w s' st ⟨H', op, on, hp', hw, h1, h2, h3, h4, hsr⟩ => ⟨H', hp', ⟨op, on, hw, h1, h2, h3, h4⟩, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu nqfParams _ rfl hlk)
          (hnq prog pg ns ons (dep + 1) (kb + 1) b2 H3 s5 (hp.trans hpH3) (progOK_mono hpH3 ⟨⟨osg, hlg, hbg, hrg⟩, hpg.2⟩)
            (nsRep_mono hpH3 hns) (by omega) (by omega) (by omega)))
        (fun r wq s6 H4 hp4 ⟨oq, on4, hwq, hq0, hq1, hq2, hns4⟩ => ?_)
      obtain ⟨k, nb, ns2⟩ := r
      simp only at hq0 hq1 hq2 hns4
      subst hwq
      have hp4' : H3 <+: H4 := hp4
      simp only
      refine UD.specR_heapLoadI' (C := ctxH C H4) nqfK (vv nqfQ) oq _ hq0 (by decide) (by simp [sev, Env.get_cons]; rfl) ?_
      refine UD.specR_heapLoadI' (C := ctxH C H4) nqfNb _ (oq + 1) _ hq1 (by decide)
        (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C oq) ?_
      refine UD.specR_heapLoadI' (C := ctxH C H4) nqfNs2 _ (oq + 2) _ hq2 (by decide)
        (by simp +decide [sev, Env.get_cons]; exact cellA_add16F C oq) ?_
      refine ILP.callE_spec (C := ctxH C H4) nqfNb2 ExA.fAbs1F [pFu, ExA.pAd, ExI.pD, pH]
        [.const (BitVec.ofNat 64 coreWalkFuel), vv nqfD, .const 0, vv nqfNb] (ExA.fastBodyA C)
        [BitVec.ofNat 64 coreWalkFuel, BitVec.ofNat 64 dep, BitVec.ofNat 64 0, Enc.idxW nb] (by decide) rfl (by decide)
        hc.a1 ⟨rfl, (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv]), rfl, by simp +decide [sev, Env.get_cons], trivial⟩
        (ExA.fastA_spec ra (ctxH C H4) (ctxOK_H hok H4) (codesA_H hc.a1c H4) s6 coreWalkFuel dep 0 nb
          CV.coreWalkFuel_lt (by omega) (by decide)) (fun nb2 s7 => ?_)
      refine specR_congr (m' := internForallEE ty nb2 >>= fun r => pure (k, r, ns2)) (by simp) ?_
      refine specR_internForallEI ra (ctxOK_H hok H4) (codesR_H hc.cR H4).internForallE nqfR2 (vv nqfA) (vv nqfNb2)
        ty nb2 (by decide) (by simp +decide [sev, Env.get_cons]) (by simp +decide [sev, Env.get_cons]) (fun r2 s8 => ?_)
      exact nqf_ret C hok H4 H (hpH3.trans hp4') (vv nqfK) (vv nqfR2) (vv nqfNs2) k r2 ns2 on4 hns4
        (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => by simp +decide [sev, Env.get_cons])
        (fun _ => by simp +decide [sev, Env.get_cons])
    · exact specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => specR_hangI)
  · rw [ite_eq_right (show ¬ (w.tag == ETag.forallE) = true by simpa [ETag.forallE] using htg)]
    unfold nqfApp
    refine specR_callNIH (C := ctxH C H2) nqfG ExG.fGaa [pFu, pH] [.const (BitVec.ofNat 64 coreWalkFuel), vv nqfW]
      (ExG.gaaBody C) [BitVec.ofNat 64 coreWalkFuel, Enc.idxW w] (by decide) rfl (by decide) hc.gaa
      ⟨rfl, by simp +decide [sev, Env.get_cons], trivial⟩
      (PostA (ctxH C H2)) (fun a w _ H3 => ∃ o3, w = cellA C o3 ∧ BlkAt H3 o3 (a.map Enc.idxW))
      (fun a w s' st ⟨H3, o3, hp, hw, hb, hsr⟩ => ⟨H3, hp, ⟨o3, hw, hb⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [pFu, pH] _ rfl hlk)
        (ExG.gaa_spec (ctxH C H2) (ctxOK_H hok H2) hc.gaa coreWalkFuel CV.coreWalkFuel_lt H2 w s2))
      (fun args wg s3 H3 hp3 ⟨oa, hwg, hba⟩ => ?_)
    subst hwg
    have hp3' : H2 <+: H3 := hp3
    have hpH3 : H <+: H3 := hpH2.trans hp3'
    have hp3all : C.H <+: H3 := hp.trans hpH3
    refine specR_atEntry fun t3 ht3 => ?_
    have hargl := Big.blk_small0 (ctxOK_H hok H3) ht3.sr hba
    simp only [List.length_map] at hargl
    refine specR_callNIM nqfHd fGetAppFn [pFu, pH] [.const (BitVec.ofNat 64 coreWalkFuel), vv nqfW]
      getAppFnBody [BitVec.ofNat 64 coreWalkFuel, Enc.idxW w] (by decide) rfl (by decide) hc.gf
      ⟨rfl, by simp +decide [sev, Env.get_cons], trivial⟩
      (fun a w' s' st => getAppFn coreWalkFuel w s3 = .ok (a, s') ∧ Post (ctxH C H3) s3 a w' s' st)
      (fun a w s' st ⟨_, _, hs, hsr⟩ => hs ▸ hsr)
      (fun u hu _ hlk => specR_run (fun t ht => by
        subst ht
        exact getAppFn_spec (ctxH C H3) hc.gf coreWalkFuel w s3 CV.coreWalkFuel_lt t
          ⟨hu, hlk 0 (by decide), hlk 1 (by decide)⟩))
      (fun hd wh s' st ⟨_, hwh, hs, _⟩ => ?_)
    subst hwh
    have hs' : s3 = s' := hs.symm
    subst hs'
    refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [Env.get_cons, Env.get, nqfParams, cxW, ctxEnv] <;> rfl) ?_
    refine specR_assignI lDh (vv nqfHd) (Enc.idxW hd) (by decide) (by simp +decide [sev, Env.get_cons]) ?_
    refine ConPanqueque.T.Big.specR_viewP hd (by simp) (by simp +decide [Env.get_cons, Env.get, nqfParams, cxW, ctxEnv] <;> rfl)
      (by simp +decide [Env.get_cons, Env.get, nqfParams, cxW, ctxEnv] <;> rfl) (by decide) (fun v P hv htn hlen => ?_)
    refine specR_runBind (show ConRon.Arena.view hd s3 = .ok (v, s3) by rw [view_run, hv]) ?_
    have htb : v.tagN < 16 := by cases v <;> simp [ENodeView.tagN]
    by_cases hv1 : v.tagN = 1
    · obtain ⟨i, ty, rfl⟩ : ∃ i ty, v = .fvar i ty := by cases v <;> simp [ENodeView.tagN] at hv1 ⊢
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      simp only
      have hlen1 : (encEView (.fvar i ty)).length = 1 + (Enc.limbs i).length := by simp [encEView, Enc.encFVar]; omega
      by_cases i0 : i = 0
      · have hlim : (Enc.limbs i).length = 0 := by subst i0; simp [Enc.limbs]
        have hib : i < 2 ^ 64 := by omega
        refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, hlen1, hlim, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun _ => ?_) (fun hw => absurd hw (by decide))
        refine specR_assignI nqfI (.const 0) (BitVec.ofNat 64 i) (by decide) (by rw [i0]; rfl) ?_
        unfold nqfHole
        have hiw := ConPanqueque.T.Decl.nd_lt_iff i (2 ^ 63) hib (by omega)
        by_cases hi63 : i < 2 ^ 63
        swap
        · exact specR_ifI _ 1 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;> (rw [Nat.mod_eq_of_lt (by omega)]; try omega)) (fun _ => specR_hangI) (fun h => absurd h (by decide))
        refine specR_ifI _ 0 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;> (rw [Nat.mod_eq_of_lt (by omega)]; try omega)) (fun h => absurd rfl h) (fun _ => ?_)
        have hMH : PtrsRep C H3 om (MemberRep C H3) ms := ptrsRep_mono hp3all (fun _ _ => memberRep_mono hp3all) hM
        have hPg3 : PRep C H3 pg (HoleRep C) prog := pRep_mono hpH3 (fun _ _ => holeRep_mono hpH3) ⟨osg, hlg, hbg, hrg⟩
        refine specR_pureBind ((nestHoleAt ctx prog i).map (·.nIdx)) ?_
        refine specR_callNIH (C := ctxH C H3) nqfHn fHoleAt hlaParams [vv nqfI, vv nqfNp, vv nqfMs, vv nqfPg] hlaBody
          [BitVec.ofNat 64 i, BitVec.ofNat 64 ctx.nP, cellA C om, cellA C pg] (by decide) rfl (by decide) hc.hla
          ⟨by simp +decide [sev, Env.get_cons], (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv] <;> rfl), trivial⟩
          (fun a w s' st => (pure ((nestHoleAt ctx prog i).map (·.nIdx)) : AM (Option Nat)) s3 = .ok (a, s') ∧
            PostOW (ctxH C H3) a w s' st)
          (fun a w s' _ => (pure ((nestHoleAt ctx prog i).map (·.nIdx)) : AM (Option Nat)) s3 = .ok (a, s') ∧
            w = optNatW a)
          (fun a w s' st ⟨hrun, H', hp', hw, hsr⟩ => ⟨H', hp', ⟨hrun, hw⟩, hsr⟩)
          (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu hlaParams _ rfl hlk)
            (hla_spec C hok ctx ms om prog pg H3 hMH hPg3 hE.hN hE.hI (by omega)
              (fun m hm => by obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hm; exact hE.hnI t ht)
              (fun h hh => by obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hh; exact (hpg.2.2 t ht).2) i hi63 s3)))
          (fun ho wh s4 H4 hp4 ⟨hrun4, hwh⟩ => ?_)
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun4
        obtain ⟨hho, hs4⟩ := hrun4
        subst hs4; subst hwh; subst hho
        have hp4' : H3 <+: H4 := hp4
        rcases hha : nestHoleAt ctx prog i with _ | hh
        · refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, optNatW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
            (fun _ => ?_) (fun h => absurd h (by decide))
          exact specR_hangI
        have hhn : hh.nIdx < 2 ^ 62 := by
          unfold nestHoleAt at hha
          split at hha
          · rcases List.getElem?_eq_some_iff.mp hha with ⟨hlt, hget⟩
            by_cases hr : i - ctx.nP < ctx.rootHoles.length
            · rw [List.getElem_append_left hr] at hget
              subst hget
              simp only [NestCtx.rootHoles, List.getElem_mapIdx]
              have hlt2 : i - ctx.nP < ms.length := by simpa [NestCtx.rootHoles, hE.hN] using hr
              simp [hE.hI, hlt2]; exact hE.hnI _ hlt2
            · rw [List.getElem_append_right (by omega)] at hget
              subst hget; exact (hpg.2.2 _ (by simp [NestCtx.rootHoles, hE.hN] at hlt hr ⊢; omega)).2
          · cases hha
        have hnz : optNatW (some hh.nIdx) ≠ 0 := by
          simp only [optNatW]; intro e; have := congrArg BitVec.toNat e; simp at this; omega
        refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hnz)
          (fun h => absurd rfl h) (fun _ => ?_)
        simp only [Option.map_some]
        have hpH4 : H <+: H4 := hpH3.trans hp4'
        refine specR_callNIH (C := ctxH C H4) nqfO fAnyNoc ayParams [vv nqfG, .const 0, vv nqfMs, vv nqfNp, vv nqfHi] ayBody
          [cellA C oa, BitVec.ofNat 64 0, cellA C om, BitVec.ofNat 64 ctx.nP, BitVec.ofNat 64 (ctx.hiAt prog.length)]
          (by decide) rfl (by decide) hc.nt.any
          ⟨by simp +decide [sev, Env.get_cons] <;> rfl, rfl, (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv]), by simp +decide [sev, Env.get_cons], trivial⟩
          (PostB (ctxH C H4)) (fun a w _ _ => w = boolW a) (fun a w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
          (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ayParams _ rfl hlk) (by
            have h := ay_spec (σ := σ) C hok hc.nt ms om hM (by omega) ctx.nP (ctx.hiAt prog.length) (by omega) (by omega)
              args oa hargl _ 0 H4 s3 rfl (by omega) (hp.trans hpH4) (blkAt_mono hba hp4')
            rw [← hE.hN, List.drop_zero] at h; exact h))
          (fun ba wa s9 H9 hp9 hwa => ?_)
        subst hwa
        have hp9' : H4 <+: H9 := hp9
        have hpH9 : H <+: H9 := hpH4.trans hp9'
        cases ba
        swap
        · refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
            (fun h => absurd rfl h) (fun _ => ?_)
          simp only [ite_true]
          exact specR_hangI
        refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun _ => ?_) (fun h => absurd h (by decide))
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine UD.specR_heapLoadI' (C := ctxH C H9) nqfLg (vv nqfG) oa _
          (show H9[oa]? = some (BitVec.ofNat 64 args.length) by simpa using (blkAt_mono hba (hp4'.trans hp9')).1)
          (by decide) (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
        by_cases hln : args.length = hh.nIdx
        · have hbq : (args.length == hh.nIdx) = true := by simp [hln]
          rw [if_pos hbq]
          have heq1 : BitVec.ofNat 64 args.length + 1#64 = BitVec.ofNat 64 (hh.nIdx + 1) := by
            rw [hln, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat]
          refine specR_ifI _ 1 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, optNatW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, heq1])
            (fun _ => ?_) (fun h => absurd h (by decide))
          have hiw0 := ConPanqueque.T.Decl.nd_lt_iff i (ctx.hiAt 0) hib (by omega)
          by_cases hroot : i < ctx.hiAt 0
          · refine specR_ifI _ 1 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hiw0.mpr hroot])
              (fun _ => ?_) (fun h => absurd h (by decide))
            simp only [hroot, ↓reduceIte]
            have hinP : ctx.nP ≤ i := by
              unfold nestHoleAt at hha; split at hha
              · assumption
              · cases hha
            refine specR_assignI nqfT _ (BitVec.ofNat 64 (i - ctx.nP)) (by decide)
              (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Env.get, nqfParams, cxW, ctxEnv]
                  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega) ?_
            by_cases hk0 : kb = 0
            · subst hk0
              simp only [beq_self_eq_true, ↓reduceIte]
              refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
                (fun _ => ?_) (fun h => absurd h (by decide))
              refine specR_assignI nqfK _ (BitVec.ofNat 64 (4 * (i - ctx.nP) + 1)) (by decide)
                (by simp +decide [sev, Env.get_cons]; exact shl2_eq (i - ctx.nP) (by omega) 1 (by decide)) ?_
              exact nqf_ret C hok H9 H hpH9 (vv nqfK) (vv nqfW) (vv nqfNs) (.recursive (i - ctx.nP)) w ns ons
                (nsRep_mono hpH9 hns) (fun _ => by simp +decide [sev, Env.get_cons, kindW])
                (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv] <;> rfl))
            · have hkw : BitVec.ofNat 64 kb ≠ 0#64 := ofNat_ne_zero kb hk0 (by omega)
              refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hkw)
                (fun h => absurd rfl h) (fun _ => ?_)
              simp only [show (kb == 0) = false by simpa using hk0, Bool.false_eq_true, ↓reduceIte]
              refine specR_assignI nqfK _ (BitVec.ofNat 64 (4 * (i - ctx.nP) + 2)) (by decide)
                (by simp +decide [sev, Env.get_cons]; exact shl2_eq (i - ctx.nP) (by omega) 2 (by decide)) ?_
              exact nqf_ret C hok H9 H hpH9 (vv nqfK) (vv nqfW) (vv nqfNs) (.reflexive (i - ctx.nP)) w ns ons
                (nsRep_mono hpH9 hns) (fun _ => by simp +decide [sev, Env.get_cons, kindW])
                (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv] <;> rfl))
          · refine specR_ifI _ 0 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hiw0.not.mpr hroot])
              (fun h => absurd rfl h) (fun _ => ?_)
            simp only [hroot, ↓reduceIte]
            exact nqf_ret C hok H9 H hpH9 (.const 3) (vv nqfW) (vv nqfNs) .inProgress w ns ons (nsRep_mono hpH9 hns)
              (fun _ => by simp [sev, kindW]) (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv] <;> rfl))
        · have hbq : (args.length == hh.nIdx) = false := by simp [hln]
          rw [if_neg (by simp [hbq])]
          have hlw : BitVec.ofNat 64 args.length + 1#64 ≠ BitVec.ofNat 64 (hh.nIdx + 1) := by
            rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat]; intro e; apply hln
            have h1 := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at h1
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
          exact specR_ifI _ 0 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, optNatW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
            (fun h => absurd rfl h) (fun _ => specR_hangI)
      by_cases ib : i < 2 ^ 64
      · have hib : i < 2 ^ 64 := ib
        have hl : Enc.limbs i = [BitVec.ofNat 64 i] := by rw [limbs_small i ib]; simp [i0]
        refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, hlen1, hl, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun hw => absurd rfl hw) (fun _ => ?_)
        refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, hlen1, hl, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun _ => ?_) (fun hw => absurd hw (by decide))
        refine specR_loadI' nqfI _ (P + 8) (P + BitVec.ofNat 64 8) (BitVec.ofNat 64 i) (by decide)
          (by simp +decide [sev, Env.get_cons]) rfl
          (by have := wordsAt_mem1 P (Enc.idxW ty) (BitVec.ofNat 64 i) [] (M := [])
              simpa [encEView, Enc.encFVar, hl] using this) ?_
        unfold nqfHole
        have hiw := ConPanqueque.T.Decl.nd_lt_iff i (2 ^ 63) hib (by omega)
        by_cases hi63 : i < 2 ^ 63
        swap
        · exact specR_ifI _ 1 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;> (rw [Nat.mod_eq_of_lt (by omega)]; try omega)) (fun _ => specR_hangI) (fun h => absurd h (by decide))
        refine specR_ifI _ 0 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;> (rw [Nat.mod_eq_of_lt (by omega)]; try omega)) (fun h => absurd rfl h) (fun _ => ?_)
        have hMH : PtrsRep C H3 om (MemberRep C H3) ms := ptrsRep_mono hp3all (fun _ _ => memberRep_mono hp3all) hM
        have hPg3 : PRep C H3 pg (HoleRep C) prog := pRep_mono hpH3 (fun _ _ => holeRep_mono hpH3) ⟨osg, hlg, hbg, hrg⟩
        refine specR_pureBind ((nestHoleAt ctx prog i).map (·.nIdx)) ?_
        refine specR_callNIH (C := ctxH C H3) nqfHn fHoleAt hlaParams [vv nqfI, vv nqfNp, vv nqfMs, vv nqfPg] hlaBody
          [BitVec.ofNat 64 i, BitVec.ofNat 64 ctx.nP, cellA C om, cellA C pg] (by decide) rfl (by decide) hc.hla
          ⟨by simp +decide [sev, Env.get_cons], (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv] <;> rfl), trivial⟩
          (fun a w s' st => (pure ((nestHoleAt ctx prog i).map (·.nIdx)) : AM (Option Nat)) s3 = .ok (a, s') ∧
            PostOW (ctxH C H3) a w s' st)
          (fun a w s' _ => (pure ((nestHoleAt ctx prog i).map (·.nIdx)) : AM (Option Nat)) s3 = .ok (a, s') ∧
            w = optNatW a)
          (fun a w s' st ⟨hrun, H', hp', hw, hsr⟩ => ⟨H', hp', ⟨hrun, hw⟩, hsr⟩)
          (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu hlaParams _ rfl hlk)
            (hla_spec C hok ctx ms om prog pg H3 hMH hPg3 hE.hN hE.hI (by omega)
              (fun m hm => by obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hm; exact hE.hnI t ht)
              (fun h hh => by obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hh; exact (hpg.2.2 t ht).2) i hi63 s3)))
          (fun ho wh s4 H4 hp4 ⟨hrun4, hwh⟩ => ?_)
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun4
        obtain ⟨hho, hs4⟩ := hrun4
        subst hs4; subst hwh; subst hho
        have hp4' : H3 <+: H4 := hp4
        rcases hha : nestHoleAt ctx prog i with _ | hh
        · refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, optNatW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
            (fun _ => ?_) (fun h => absurd h (by decide))
          exact specR_hangI
        have hhn : hh.nIdx < 2 ^ 62 := by
          unfold nestHoleAt at hha
          split at hha
          · rcases List.getElem?_eq_some_iff.mp hha with ⟨hlt, hget⟩
            by_cases hr : i - ctx.nP < ctx.rootHoles.length
            · rw [List.getElem_append_left hr] at hget
              subst hget
              simp only [NestCtx.rootHoles, List.getElem_mapIdx]
              have hlt2 : i - ctx.nP < ms.length := by simpa [NestCtx.rootHoles, hE.hN] using hr
              simp [hE.hI, hlt2]; exact hE.hnI _ hlt2
            · rw [List.getElem_append_right (by omega)] at hget
              subst hget; exact (hpg.2.2 _ (by simp [NestCtx.rootHoles, hE.hN] at hlt hr ⊢; omega)).2
          · cases hha
        have hnz : optNatW (some hh.nIdx) ≠ 0 := by
          simp only [optNatW]; intro e; have := congrArg BitVec.toNat e; simp at this; omega
        refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hnz)
          (fun h => absurd rfl h) (fun _ => ?_)
        simp only [Option.map_some]
        have hpH4 : H <+: H4 := hpH3.trans hp4'
        refine specR_callNIH (C := ctxH C H4) nqfO fAnyNoc ayParams [vv nqfG, .const 0, vv nqfMs, vv nqfNp, vv nqfHi] ayBody
          [cellA C oa, BitVec.ofNat 64 0, cellA C om, BitVec.ofNat 64 ctx.nP, BitVec.ofNat 64 (ctx.hiAt prog.length)]
          (by decide) rfl (by decide) hc.nt.any
          ⟨by simp +decide [sev, Env.get_cons] <;> rfl, rfl, (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv]), by simp +decide [sev, Env.get_cons], trivial⟩
          (PostB (ctxH C H4)) (fun a w _ _ => w = boolW a) (fun a w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
          (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ayParams _ rfl hlk) (by
            have h := ay_spec (σ := σ) C hok hc.nt ms om hM (by omega) ctx.nP (ctx.hiAt prog.length) (by omega) (by omega)
              args oa hargl _ 0 H4 s3 rfl (by omega) (hp.trans hpH4) (blkAt_mono hba hp4')
            rw [← hE.hN, List.drop_zero] at h; exact h))
          (fun ba wa s9 H9 hp9 hwa => ?_)
        subst hwa
        have hp9' : H4 <+: H9 := hp9
        have hpH9 : H <+: H9 := hpH4.trans hp9'
        cases ba
        swap
        · refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
            (fun h => absurd rfl h) (fun _ => ?_)
          simp only [ite_true]
          exact specR_hangI
        refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun _ => ?_) (fun h => absurd h (by decide))
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine UD.specR_heapLoadI' (C := ctxH C H9) nqfLg (vv nqfG) oa _
          (show H9[oa]? = some (BitVec.ofNat 64 args.length) by simpa using (blkAt_mono hba (hp4'.trans hp9')).1)
          (by decide) (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
        by_cases hln : args.length = hh.nIdx
        · have hbq : (args.length == hh.nIdx) = true := by simp [hln]
          rw [if_pos hbq]
          have heq1 : BitVec.ofNat 64 args.length + 1#64 = BitVec.ofNat 64 (hh.nIdx + 1) := by
            rw [hln, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat]
          refine specR_ifI _ 1 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, optNatW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, heq1])
            (fun _ => ?_) (fun h => absurd h (by decide))
          have hiw0 := ConPanqueque.T.Decl.nd_lt_iff i (ctx.hiAt 0) hib (by omega)
          by_cases hroot : i < ctx.hiAt 0
          · refine specR_ifI _ 1 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hiw0.mpr hroot])
              (fun _ => ?_) (fun h => absurd h (by decide))
            simp only [hroot, ↓reduceIte]
            have hinP : ctx.nP ≤ i := by
              unfold nestHoleAt at hha; split at hha
              · assumption
              · cases hha
            refine specR_assignI nqfT _ (BitVec.ofNat 64 (i - ctx.nP)) (by decide)
              (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Env.get, nqfParams, cxW, ctxEnv]
                  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega) ?_
            by_cases hk0 : kb = 0
            · subst hk0
              simp only [beq_self_eq_true, ↓reduceIte]
              refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
                (fun _ => ?_) (fun h => absurd h (by decide))
              refine specR_assignI nqfK _ (BitVec.ofNat 64 (4 * (i - ctx.nP) + 1)) (by decide)
                (by simp +decide [sev, Env.get_cons]; exact shl2_eq (i - ctx.nP) (by omega) 1 (by decide)) ?_
              exact nqf_ret C hok H9 H hpH9 (vv nqfK) (vv nqfW) (vv nqfNs) (.recursive (i - ctx.nP)) w ns ons
                (nsRep_mono hpH9 hns) (fun _ => by simp +decide [sev, Env.get_cons, kindW])
                (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv] <;> rfl))
            · have hkw : BitVec.ofNat 64 kb ≠ 0#64 := ofNat_ne_zero kb hk0 (by omega)
              refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hkw)
                (fun h => absurd rfl h) (fun _ => ?_)
              simp only [show (kb == 0) = false by simpa using hk0, Bool.false_eq_true, ↓reduceIte]
              refine specR_assignI nqfK _ (BitVec.ofNat 64 (4 * (i - ctx.nP) + 2)) (by decide)
                (by simp +decide [sev, Env.get_cons]; exact shl2_eq (i - ctx.nP) (by omega) 2 (by decide)) ?_
              exact nqf_ret C hok H9 H hpH9 (vv nqfK) (vv nqfW) (vv nqfNs) (.reflexive (i - ctx.nP)) w ns ons
                (nsRep_mono hpH9 hns) (fun _ => by simp +decide [sev, Env.get_cons, kindW])
                (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv] <;> rfl))
          · refine specR_ifI _ 0 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hiw0.not.mpr hroot])
              (fun h => absurd rfl h) (fun _ => ?_)
            simp only [hroot, ↓reduceIte]
            exact nqf_ret C hok H9 H hpH9 (.const 3) (vv nqfW) (vv nqfNs) .inProgress w ns ons (nsRep_mono hpH9 hns)
              (fun _ => by simp [sev, kindW]) (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv] <;> rfl))
        · have hbq : (args.length == hh.nIdx) = false := by simp [hln]
          rw [if_neg (by simp [hbq])]
          have hlw : BitVec.ofNat 64 args.length + 1#64 ≠ BitVec.ofNat 64 (hh.nIdx + 1) := by
            rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat]; intro e; apply hln
            have h1 := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at h1
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
          exact specR_ifI _ 0 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, optNatW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
            (fun h => absurd rfl h) (fun _ => specR_hangI)
      have hge : 2 ≤ (Enc.limbs i).length := by
        have := (Big.limbs_length_lt_iff i 1).not.mpr (by simp [Big.B]; omega); omega
      have hsh' : 1 + (Enc.limbs i).length < 2 ^ 61 := by rw [← hlen1]; exact hlen
      have hn1 : BitVec.ofNat 64 (1 + (Enc.limbs i).length) ≠ 1#64 := by
        intro e; have := congrArg BitVec.toNat e; simp at this; omega
      have hn2 : BitVec.ofNat 64 (1 + (Enc.limbs i).length) ≠ 2#64 := by
        intro e; have := congrArg BitVec.toNat e; simp at this; omega
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, hlen1, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hn1)
        (fun hw => absurd rfl hw) (fun _ => ?_)
      exact specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, hlen1, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hn2)
        (fun hw => absurd rfl hw) (fun _ => specR_hangI)
    have hw1 : BitVec.ofNat 64 v.tagN ≠ 1#64 := by
      intro e; have := congrArg BitVec.toNat e; simp at this; omega
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hw1)
      (fun h => absurd rfl h) (fun _ => ?_)
    by_cases hv3 : v.tagN = 3
    swap
    · have hw3 : BitVec.ofNat 64 v.tagN ≠ 3#64 := by
        intro e; have := congrArg BitVec.toNat e; simp at this; omega
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hw3)
        (fun h => absurd rfl h) (fun _ => ?_)
      cases v <;> simp [ENodeView.tagN] at hv1 hv3 <;> exact specR_hangI
    obtain ⟨cn, us, rfl⟩ : ∃ cn us, v = .const cn us := by cases v <;> simp [ENodeView.tagN] at hv3 ⊢
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    unfold nqfConst
    simp only
    refine specR_loadI' nqfN (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW cn) (by decide) (by simp [sev, Env.get_cons])
      (by simp) (by simpa [encEView, Enc.encConst] using wordsAt_mem0 P (Enc.idxW cn) [Enc.idxW us] []) ?_
    refine specR_loadI' nqfUs _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW us) (by decide)
      (by simp +decide [sev, Env.get_cons]) rfl
      (by simpa [encEView, Enc.encConst] using wordsAt_mem1 P (Enc.idxW cn) (Enc.idxW us) [] []) ?_
    -- the container's levels denote (a child of a stored node)
    obtain ⟨rk, wwf⟩ := ht3.sr.twf
    have hcus := wwf.lschildOK hd _ hv us (by simp [ENodeView.lschildren])
    obtain ⟨vsU, hvsU⟩ := Option.isSome_iff_exists.mp (denoteLs_total' (sr_lswf ht3.sr) hcus.1)
    have hMH : PtrsRep C H3 om (MemberRep C H3) ms := ptrsRep_mono hp3all (fun _ _ => memberRep_mono hp3all) hM
    rw [hE.hN, contains_findIdx]
    refine specR_pureBind ((((ms.map (·.cvT.name)).drop 0).findIdx? (· == cn)).map (· + 0)) ?_
    refine specR_callNIH (C := ctxH C H3) nqfM fMemFindIdx mfiParams [vv nqfMs, vv nqfN, .const 0, vv nqfLm] mfiBody
      [cellA C om, Enc.idxW cn, BitVec.ofNat 64 0, BitVec.ofNat 64 ms.length] (by decide) rfl (by decide) hc.mfi
      ⟨(by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv] <;> rfl), by simp +decide [sev, Env.get_cons], rfl, (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv]), trivial⟩
      (fun a w s' st => (pure ((((ms.map (·.cvT.name)).drop 0).findIdx? (· == cn)).map (· + 0)) : AM (Option Nat)) s3 =
        .ok (a, s') ∧ PostON (ctxH C H3) a w s' st)
      (fun a w s' _ => (pure ((((ms.map (·.cvT.name)).drop 0).findIdx? (· == cn)).map (· + 0)) : AM (Option Nat)) s3 =
        .ok (a, s') ∧ w = optNatW a)
      (fun a w s' st ⟨hrun, hw, _, hsr⟩ => ⟨H3, List.prefix_refl _, ⟨hrun, hw⟩, hsr⟩)
      (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu mfiParams _ rfl hlk)
        (mfi_spec C hok hc.mfi ms cn om H3 hMH (by omega) _ 0 s3 rfl (by omega))))
      (fun mo wm s4 H4 hp4 ⟨hrun4, hwm⟩ => ?_)
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, List.drop_zero] at hrun4
    obtain ⟨hmo, hs4⟩ := hrun4
    subst hs4; subst hwm
    have hp4' : H3 <+: H4 := hp4
    rcases hfi : (ms.map (·.cvT.name)).findIdx? (· == cn) with _ | m
    swap
    · rw [hfi] at hmo; subst hmo
      have hnz : optNatW (some (m + 0)) ≠ 0 := by
        simp only [optNatW]; intro e; have := congrArg BitVec.toNat e
        have hm : m < ms.length := by
          have := (List.findIdx?_eq_some_iff_getElem.mp hfi).1; simpa using this
        simp at this; omega
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hnz)
        (fun h => absurd rfl h) (fun _ => ?_)
      try simp only [Option.isSome_some, ↓reduceIte]
      exact specR_hangI
    rw [hfi] at hmo; subst hmo
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, optNatW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    simp only [List.drop_zero] at *
    try rw [hfi]
    try simp only [Option.isSome_none, Option.map_none, Bool.false_eq_true, ↓reduceIte, bind_assoc]
    -- raise the floor to the store the levels come from, then the container
    have hx3 : Ext C.St s3.store := ht3.sr.floor
    refine specR_invRaise (R' := PostNQF (ctxSt (ctxH C H) s3.store)) ?_
      (fun a w s' t hx hpost => by
        obtain ⟨H', o, on, hp', hw, h1, h2, h3, h4, hs⟩ := hpost
        exact ⟨H', o, on, hp', hw, h1, h2, h3, h4, sr_lower (C := ctxH C H') hs hx⟩)
    set C2 := ctxSt (ctxH (ctxH C H3) H4) s3.store with hC2
    have hpH4 : H <+: H4 := hpH3.trans hp4'
    have hG2 : NGood σ mode C2 ms om ctx pp := nGood_St (nGood_H (nGood_H hG H3 hp3all) H4 hp4') s3.store hx3
    refine specR_callNIH (C := C2) nqfQ fNcf ncfParams
      ([.op .sub [vv nqfFu, .const 1], vv nqfKb, vv nqfN, vv nqfUs, vv nqfG, vv nqfPg, vv nqfNs] ++
        cxArgs nqfMs nqfNp nqfLv nqfPp nqfSrt nqfBd) (ncfBody C)
      ([BitVec.ofNat 64 n, BitVec.ofNat 64 kb, Enc.idxW cn, Enc.idxW us, cellA C oa, cellA C pg, cellA C ons] ++
        cxW C om ctx pp) (by decide) rfl (by decide) hc.ncf
      ⟨by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv]; exact ofNat_succ_sub_one n, (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv]),
        by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons] <;> rfl,
        (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nqfParams, cxW, ctxEnv]), trivial⟩
      (PostKNS C2) (fun r w _ H' => ∃ o on, w = cellA C o ∧ H'[o]? = some (kindW r.1) ∧
        H'[o + 1]? = some (cellA C on) ∧ NSRep C H' on r.2)
      (fun r w s' st ⟨H', o, on, hp', hw, h1, h2, h3, hsr⟩ => ⟨H', hp', ⟨o, on, hw, h1, h2, h3⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ncfParams _ rfl hlk)
        (hncf C2 hG2 prog pg ns ons kb cn us args oa H4 s3 (List.prefix_refl _) ⟨vsU, hvsU⟩
          (progOK_mono (C := C) hpH4 ⟨⟨osg, hlg, hbg, hrg⟩, hpg.2⟩) (nsRep_mono (C := C) hpH4 hns)
          (blkAt_mono hba hp4') (by omega) (by omega) (by omega)))
      (fun r wq s5 H5 hp5 ⟨oq, on5, hwq, hq0, hq1, hns5⟩ => ?_)
    subst hwq
    obtain ⟨k, ns2⟩ := r
    simp only at hq0 hq1 hns5
    refine UD.specR_heapLoadI' (C := ctxH C2 H5) nqfK (vv nqfQ) oq _ hq0 (by decide) (by simp [sev, Env.get_cons]; rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C2 H5) nqfNs2 _ (oq + 1) _ hq1 (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C oq) ?_
    refine specR_congr (m' := (pure (k, w, ns2) : AM (NestFieldKind × EIdx × NestState))) (by simp) ?_
    exact nqf_ret C2 hG2.hok H5 H (hpH4.trans hp5) (vv nqfK) (vv nqfW) (vv nqfNs2) k w ns2
      on5 hns5 (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => by simp +decide [sev, Env.get_cons])
      (fun _ => by simp +decide [sev, Env.get_cons] <;> rfl)

end

end ConPanqueque.T.Ind
