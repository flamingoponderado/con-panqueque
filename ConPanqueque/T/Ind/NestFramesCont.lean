import ConPanqueque.T.Ind.NestFramesKey

/-!
# Nested positivity through container frames: `nestContF`

From `nestContKeyF` at the same fuel and context.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

section
variable {σ : Type}

theorem ncf_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ ncfLocals → (ctxEnv C ++ ncfParams.zip vals).get x = none :=
  Knot.params_none C ncfLocals ncfParams vals (by decide) (by decide)

set_option maxHeartbeats 64000000 in
/-- **`nestContF`** at fuel `n`, from `nestContKeyF` at `n`. -/
theorem ncf_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (C : Ctx)
    (ms : List MemberShape) (om : Nat) (ctx : NestCtx) (pp : Nat) (hG : NGood σ mode C ms om ctx pp) (n : Nat)
    (hnck : NCKSpec (σ := σ) mode C om ctx pp n) : NCFSpec (σ := σ) mode C om ctx pp n := by
  intro prog pg ns ons kb c us args oa H s hp hus hpg hns hba hal hkb hn58
  have hok := hG.hok
  have hc := hG.hc
  have hE := hG.hE
  have hml := hE.hml
  have hnP := hE.hnP
  have hplg := hpg.2.1
  refine specR_prologue (postKNS_locals _) (ncf_none _ _) ?_
  rw [nestCont]
  refine specR_callNIH (C := ctxH C H) ncfC fNestContainer ntcParams [vv ncfN] (ntcBody C) [Enc.idxW c] (by decide) rfl
    (by decide) hc.ntc.self ⟨(by simp +decide [sev, Env.get_cons, Env.get, ncfParams, cxW, ctxEnv]), trivial⟩
    (PostNC (ctxH C H)) (fun o w _ H' => (o = none → w = 0) ∧ ∀ np cs, o = some (np, cs) → ∃ r op, w = cellA C r ∧
      NatE H' r np ∧ H'[r + 1]? = some (cellA C op) ∧ CtorsRep C H' op cs)
    (fun o w s' st ⟨H', hp', hs', h1, h2⟩ => ⟨H', hp', ⟨h1, fun np cs h => by
      obtain ⟨r, op, a, b, c, d⟩ := h2 np cs h; exact ⟨r, op, a, b, c, d⟩⟩, hs'⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ntcParams _ rfl hlk) (ntc_spec C hok hc.ntc c H s))
    (fun o w s1 H1 hp1 ⟨hn1, hs1⟩ => ?_)
  have hp1' : H <+: H1 := hp1
  rcases o with _ | ⟨np, cs⟩
  · rw [hn1 rfl]
    exact specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
  obtain ⟨r, op, hw, hnp, -, -⟩ := hs1 np cs rfl
  subst hw
  simp only
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
  have hHN' : H1.length ≤ C.HN := hHN
  have hcap := hok.heapCap
  have hrl : r < H1.length := (List.getElem?_eq_some_iff.mp hnp.1).1
  have hne : cellA C r ≠ 0 := cellA_ne0 C hok r (by omega)
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
    (fun h => absurd rfl h) (fun _ => ?_)
  refine UD.specR_heapLoadI' (C := ctxH C H1) ncfNpc (vv ncfC) r _ hnp.1 (by decide)
    (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
  have hnp63 := hnp.2
  by_cases hnp56 : np < 2 ^ 56
  swap
  · exact specR_ifI _ 1 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;> (rw [Nat.mod_eq_of_lt (by omega)]; try omega)) (fun _ => specR_hangI) (fun h => absurd h (by decide))
  refine specR_ifI _ 0 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;> (rw [Nat.mod_eq_of_lt (by omega)]; try omega)) (fun h => absurd rfl h) (fun _ => ?_)
  refine UD.specR_heapLoadI' (C := ctxH C H1) ncfLm (vv ncfMs) om _ (get_prefix hE.hM.1 (hp.trans hp1')) (by decide) (by simp +decide [sev, Env.get_cons, Env.get, ncfParams, cxW, ctxEnv] <;> rfl) ?_
  obtain ⟨osg, hlg, hbg, hrg⟩ := (progOK_mono hp1' hpg).1
  refine UD.specR_heapLoadI' (C := ctxH C H1) ncfLp (vv ncfPg) pg _
    (show H1[pg]? = some (BitVec.ofNat 64 prog.length) by simpa [hlg] using hbg.1) (by decide) (by simp +decide [sev, Env.get_cons, Env.get, ncfParams, cxW, ctxEnv] <;> rfl) ?_
  refine specR_assignI ncfHp _ (BitVec.ofNat 64 (ctx.hiAt prog.length)) (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, ncfParams, cxW, ctxEnv, NestCtx.hiAt, hE.hN]; rw [BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat]) ?_
  have hhp : ctx.hiAt prog.length < 2 ^ 58 := by simp only [NestCtx.hiAt, hE.hN, List.length_map]; omega
  refine UD.specR_heapLoadI' (C := ctxH C H1) ncfLa (vv ncfArgs) oa _
    (show H1[oa]? = some (BitVec.ofNat 64 args.length) by simpa using (blkAt_mono hba hp1').1) (by decide) (by simp +decide [sev, Env.get_cons, Env.get, ncfParams, cxW, ctxEnv] <;> rfl) ?_
  have hlw := ConPanqueque.T.Decl.nd_lt_iff args.length np (by omega) (by omega)
  by_cases hlt : args.length < np
  · rw [if_pos hlt]
    exact specR_ifI _ 1 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hlt])
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
  rw [if_neg hlt]
  refine specR_ifI _ 0 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.not.mpr hlt])
    (fun h => absurd rfl h) (fun _ => ?_)
  have hba1 := blkAt_mono hba hp1'
  refine specR_callNIH (C := ctxH C H1) ncfO fAnyNoc ayParams [vv ncfArgs, vv ncfNpc, vv ncfMs, vv ncfNp, vv ncfHp]
    ayBody [cellA C oa, BitVec.ofNat 64 np, cellA C om, BitVec.ofNat 64 ctx.nP, BitVec.ofNat 64 (ctx.hiAt prog.length)]
    (by decide) rfl (by decide) hc.nt.any
    ⟨(by simp +decide [sev, Env.get_cons, Env.get, ncfParams, cxW, ctxEnv] <;> rfl), by simp +decide [sev, Env.get_cons], (by simp +decide [sev, Env.get_cons, Env.get, ncfParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncfParams, cxW, ctxEnv]), by simp +decide [sev, Env.get_cons], trivial⟩
    (PostB (ctxH C H1)) (fun a w _ _ => w = boolW a) (fun a w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ayParams _ rfl hlk) (by
      have h := ay_spec (σ := σ) C hok hc.nt ms om hE.hM (by omega) ctx.nP (ctx.hiAt prog.length) (by omega) (by omega)
        args oa (by omega) _ np H1 s1 rfl (by omega) (hp.trans hp1') hba1
      rw [← hE.hN] at h; exact h))
    (fun occ wo s2 H2 hp2 hwo => ?_)
  subst hwo
  have hp2' : H1 <+: H2 := hp2
  cases occ
  swap
  · refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun h => absurd rfl h) (fun _ => ?_)
    simp only [ite_true]
    exact specR_hangI
  refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
    (fun _ => ?_) (fun h => absurd h (by decide))
  simp only [Bool.false_eq_true, ite_false]
  have hokH := ctxOK_H hok H2
  rw [show (pinQuot : AM NIdx) = pinAt PIN_QUOT from rfl]
  refine specR_pinAtI hokH PIN_QUOT (by decide) ncfQ (by decide) ?_
  generalize (ctxH C H2).pins.names[PIN_QUOT]'(by rw [hokH.pinsRel.1]; decide) = q
  by_cases hq : c = q
  · subst hq
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Env.get, ncfParams, cxW, ctxEnv,
      Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
    simp only [beq_self_eq_true, ite_true]
    exact specR_hangI
  have hneq : Enc.idxW c ≠ Enc.idxW q := fun e => hq (Enc.idxW_inj e)
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, ncfParams, cxW, ctxEnv,
    Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hneq]) (fun h => absurd rfl h) (fun _ => ?_)
  rw [if_neg (by simpa using hq)]
  have hp12 : H <+: H2 := hp1'.trans hp2'
  have helems : ElemsAt H2 oa args := fun j hj => by
    have := (blkAt_mono hba hp12).2 j (by simpa using hj); simpa using this
  refine specR_pureBind ((args.take np).drop 0) ?_
  refine specR_callNIH (C := ctxH C H2) ncfDs fTkb tkbParams [vv ncfArgs, .const 0, vv ncfNpc] (tkbBody C)
    [cellA C oa, BitVec.ofNat 64 0, BitVec.ofNat 64 np] (by decide) rfl (by decide) hc.tkb
    ⟨(by simp +decide [sev, Env.get_cons, Env.get, ncfParams, cxW, ctxEnv] <;> rfl), rfl, by simp +decide [sev, Env.get_cons], trivial⟩
    (fun a w s' st => (pure ((args.take np).drop 0) : AM (List EIdx)) s2 = .ok (a, s') ∧ PostA (ctxH C H2) a w s' st)
    (fun a w s' H' => (pure ((args.take np).drop 0) : AM (List EIdx)) s2 = .ok (a, s') ∧
      ∃ o, w = cellA C o ∧ BlkAt H' o (a.map Enc.idxW))
    (fun a w s' st ⟨hrun, H', o, hp', hw, hb, hsr⟩ => ⟨H', hp', ⟨hrun, o, hw, hb⟩, hsr⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu tkbParams _ rfl hlk)
      (tkb_spec C hok hc.tkb args oa np (by omega) (by omega) H2 (hp.trans hp12) helems _ 0 H2 s2 rfl (by omega)
        (List.prefix_refl _))))
    (fun ds wd s3 H3 hp3 ⟨hrun3, od, hwd, hod⟩ => ?_)
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, List.drop_zero] at hrun3
  obtain ⟨hds, hs3⟩ := hrun3
  subst hds; subst hs3; subst hwd
  have hp3' : H2 <+: H3 := hp3
  have hdl : (args.take np).length = np := by simp; omega
  refine specR_callNIH (C := ctxH C H3) ncfPc fClosedAll cklParams [vv ncfDs, .const 0, vv ncfNpc, vv ncfHp] cklBody
    [cellA C od, BitVec.ofNat 64 0, BitVec.ofNat 64 np, BitVec.ofNat 64 (ctx.hiAt prog.length)] (by decide) rfl
    (by decide) hc.ckl ⟨by simp +decide [sev, Env.get_cons] <;> rfl, rfl, by simp +decide [sev, Env.get_cons], (by simp +decide [sev, Env.get_cons, Env.get, ncfParams, cxW, ctxEnv]), trivial⟩
    (PostB (ctxH C H3)) (fun a w _ _ => w = boolW a) (fun a w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu cklParams _ rfl hlk) (by
      have h := ckl_spec (σ := σ) C hok hc.ckl hc.cB hc.bvb hc.cF hc.fvb (args.take np) od (ctx.hiAt prog.length)
        (by omega) H3 hod _ 0 s2 rfl (by omega)
      rw [hdl] at h; simp only [List.drop_zero] at h; exact h))
    (fun pc wpc s4 H4 hp4 hwpc => ?_)
  subst hwpc
  have hp4' : H3 <+: H4 := hp4
  have hpclos : (args.take np).allM (closedAt (ctx.hiAt prog.length)) =
      (args.take np).allM (fun x => do
        let bb ← bvarB coreWalkFuel x
        if bb != 0 then pure false
        else do
          let fb ← fvarB coreWalkFuel x
          pure (decide (fb ≤ ctx.hiAt prog.length))) := rfl
  cases pc
  · refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    exact specR_hangI
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
    (fun h => absurd rfl h) (fun _ => ?_)
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  have hp14 : H <+: H4 := (hp12.trans hp3').trans hp4'
  refine specR_callNIH (C := ctxH C H4) ncfNi fNestInstType nitParams
    [vv ncfN, vv ncfUs, vv ncfDs, vv ncfNpc, vv ncfMs, vv ncfNp, vv ncfHp, vv ncfSrt] (nitBody C)
    [Enc.idxW c, Enc.idxW us, cellA C od, BitVec.ofNat 64 (args.take np).length, cellA C om, BitVec.ofNat 64 ctx.nP,
      BitVec.ofNat 64 (ctx.hiAt prog.length), Enc.idxW ctx.sort] (by decide) rfl (by decide) hc.nit.self
    ⟨(by simp +decide [sev, Env.get_cons, Env.get, ncfParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncfParams, cxW, ctxEnv]), by simp +decide [sev, Env.get_cons] <;> rfl, by simp +decide [sev, Env.get_cons, hdl], (by simp +decide [sev, Env.get_cons, Env.get, ncfParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncfParams, cxW, ctxEnv]),
      by simp +decide [sev, Env.get_cons], (by simp +decide [sev, Env.get_cons, Env.get, ncfParams, cxW, ctxEnv]), trivial⟩
    (PostNIT (ctxH C H4)) (fun a w _ H' => ∃ o, w = cellA C o ∧ H'[o]? = some (BitVec.ofNat 64 a.1) ∧
      H'[o + 1]? = some (Enc.idxW a.2) ∧ a.1 < 2 ^ 62)
    (fun a w s' st ⟨H', o, hp', hw, h1, h2, h3, hsr⟩ => ⟨H', hp', ⟨o, hw, h1, h2, h3⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu nitParams _ rfl hlk) (by
      obtain ⟨lsrt, hSd⟩ := hE.hSd
      exact nit_spec (σ := σ) mode ra C hok hc.nit (hG.heq C rfl hok) ctx ms om hE.hM (by omega) hE.hN (by omega)
        (ctx.hiAt prog.length) (by omega) lsrt hSd ⟨c, us, args.take np⟩ od H4 (hp.trans hp14)
        (blkAt_mono hod hp4') s4))
    (fun nic wn s5 H5 hp5 ⟨oni, hwn, hn0, hn1, hnI62⟩ => ?_)
  subst hwn
  have hp5' : H4 <+: H5 := hp5
  obtain ⟨nI, cty⟩ := nic
  simp only at hn0 hn1 hnI62
  refine UD.specR_heapLoadI' (C := ctxH C H5) ncfNI (vv ncfNi) oni _ hn0 (by decide)
    (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H5) ncfCty _ (oni + 1) _ hn1 (by decide)
    (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C oni) ?_
  by_cases hnI : nI < 2 ^ 56
  swap
  · exact specR_ifI _ 1 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;> (rw [Nat.mod_eq_of_lt (by omega)]; try omega)) (fun _ => specR_hangI) (fun h => absurd h (by decide))
  refine specR_ifI _ 0 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;> (rw [Nat.mod_eq_of_lt (by omega)]; try omega)) (fun h => absurd rfl h) (fun _ => ?_)
  by_cases hfull : args.length = np + nI
  · have hbne : (args.length != np + nI) = false := by simp [hfull]
    rw [if_neg (by simp [hbne])]
    refine specR_ifI _ 1 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hfull]; rw [BitVec.ofNat_add_ofNat])
      (fun _ => ?_) (fun h => absurd h (by decide))
    have hp15 : H <+: H5 := hp14.trans hp5'
    refine specR_congr (m' := nestContKey mode C.fe ctx n prog kb c us (args.take np) np cty ns >>= fun r => pure r)
      (by simp only [bind_pure]) ?_
    refine specR_callNIH (C := ctxH C H5) ncfR fNck nckParams
      ([vv ncfFu, vv ncfKb, vv ncfN, vv ncfUs, vv ncfDs, vv ncfNpc, vv ncfCty, vv ncfPg, vv ncfNs] ++
        cxArgs ncfMs ncfNp ncfLv ncfPp ncfSrt ncfBd) (nckBody C)
      ([BitVec.ofNat 64 n, BitVec.ofNat 64 kb, Enc.idxW c, Enc.idxW us, cellA C od, BitVec.ofNat 64 np,
        Enc.idxW cty, cellA C pg, cellA C ons] ++ cxW C om ctx pp) (by decide) rfl (by decide) hc.nck
      ⟨(by simp +decide [sev, Env.get_cons, Env.get, ncfParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncfParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncfParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncfParams, cxW, ctxEnv]), by simp +decide [sev, Env.get_cons] <;> rfl, by simp +decide [sev, Env.get_cons],
        by simp +decide [sev, Env.get_cons], (by simp +decide [sev, Env.get_cons, Env.get, ncfParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncfParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncfParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncfParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncfParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncfParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncfParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncfParams, cxW, ctxEnv]), trivial⟩
      (PostKNS (ctxH C H5)) (fun r w _ H' => ∃ o on, w = cellA C o ∧ H'[o]? = some (kindW r.1) ∧
        H'[o + 1]? = some (cellA C on) ∧ NSRep C H' on r.2)
      (fun r w s' st ⟨H', o, on, hp', hw, h1, h2, h3, hsr⟩ => ⟨H', hp', ⟨o, on, hw, h1, h2, h3⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu nckParams _ rfl hlk)
        (hnck prog pg ns ons kb c us (args.take np) od np cty H5 s5 (hp.trans hp15) hus (progOK_mono hp15 hpg)
          (nsRep_mono hp15 hns) (blkAt_mono hod (hp4'.trans hp5')) (by omega) hnp56 hkb hn58))
      (fun r w s6 H6 hp6 ⟨o6, on6, hw6, h1, h2, h3⟩ => ?_)
    subst hw6
    exact specR_returnI _ _ (by simp [sev, Env.get_cons] <;> rfl) (fun t ht =>
      ⟨H6, o6, on6, hp15.trans hp6, rfl, h1, h2, h3, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  · have hbne : (args.length != np + nI) = true := by simp [hfull]
    rw [if_pos hbne]
    have hfw : BitVec.ofNat 64 args.length ≠ BitVec.ofNat 64 np + BitVec.ofNat 64 nI := by
      rw [BitVec.ofNat_add_ofNat]; intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact hfull this
    refine specR_ifI _ 0 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hfw])
      (fun h => absurd rfl h) (fun _ => specR_hangI)

end

end ConPanqueque.T.Ind
