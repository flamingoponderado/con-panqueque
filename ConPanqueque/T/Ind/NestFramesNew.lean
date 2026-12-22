import ConPanqueque.T.Ind.NestFramesFrame

/-!
# Nested positivity through container frames: `nestContNewF`

From `nestFrameF` at the same fuel and context.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

section
variable {σ : Type}

theorem ncn_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ ncnLocals → (ctxEnv C ++ ncnParams.zip vals).get x = none :=
  Knot.params_none C ncnLocals ncnParams vals (by decide) (by decide)

theorem postKNS_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostKNS C a w s' st → PostKNS C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', o, on, hp, hw, h1, h2, h3, hs⟩ => ⟨H', o, on, hp, hw, h1, h2, h3, sr_of_eq hs rfl rfl rfl rfl⟩

set_option maxHeartbeats 128000000 in
/-- **`nestContNewF`** at fuel `n`, from `nestFrameF` at `n`. -/
theorem ncn_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (C : Ctx)
    (ms : List MemberShape) (om : Nat) (ctx : NestCtx) (pp : Nat) (hG : NGood σ mode C ms om ctx pp) (n : Nat)
    (hnfr : NFRSpec (σ := σ) mode C om ctx pp n) : NCNSpec (σ := σ) mode C om ctx pp n := by
  intro prog pg ns ons kb c us ds od nPc cty H s hp hus hpg hns hod hdl hnPc hkb hn58
  have hok := hG.hok
  have hc := hG.hc
  have hE := hG.hE
  have hml := hE.hml
  have hnP := hE.hnP
  have hplg := hpg.2.1
  refine specR_prologue (postKNS_locals _) (ncn_none _ _) ?_
  rw [nestContNew, nestWalkStack]
  simp only [bind_assoc]
  refine UD.specR_heapLoadI' (C := ctxH C H) ncnLm (vv ncnMs) om _ (get_prefix hE.hM.1 hp) (by decide) (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv] <;> rfl) ?_
  refine specR_assignI ncnHi0 _ (BitVec.ofNat 64 (ctx.hiAt 0)) (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv, NestCtx.hiAt, hE.hN]; rw [BitVec.ofNat_add_ofNat]) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H) ncnDl (vv ncnDs) od _
    (show H[od]? = some (BitVec.ofNat 64 ds.length) by simpa using hod.1) (by decide) (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv] <;> rfl) ?_
  have hhi0 : ctx.hiAt 0 < 2 ^ 58 := by simp only [NestCtx.hiAt, hE.hN, List.length_map]; omega
  refine specR_callNIH (C := ctxH C H) ncnCl fFvClosedAll fclParams [vv ncnDs, .const 0, vv ncnDl, vv ncnHi0] fclBody
    [cellA C od, BitVec.ofNat 64 0, BitVec.ofNat 64 ds.length, BitVec.ofNat 64 (ctx.hiAt 0)] (by decide) rfl
    (by decide) hc.fcl ⟨(by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv] <;> rfl), rfl, by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], trivial⟩
    (PostB (ctxH C H)) (fun b w _ _ => w = boolW b) (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu fclParams _ rfl hlk) (by
      have h := fcl_spec (σ := σ) C hok hc.fcl hc.cF hc.fvb ds od (ctx.hiAt 0) (by omega) H hod _ 0 s rfl (by omega)
      simp only [List.drop_zero] at h; exact h))
    (fun cl wc s1 H1 hp1 hwc => ?_)
  subst hwc
  have hp1' : H <+: H1 := hp1
  cases cl
  · refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    refine specR_assignI ncnWp (vv ncnPg) (cellA C pg) (by decide) (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv]) ?_
    have hwp : ProgOK C H1 pg prog := progOK_mono hp1' hpg
    unfold ncnMid
    have hpCB : C.H <+: H1 := hp.trans hp1'
    refine specR_pureBind (nestFrameMates C.fe c) ?_
    refine specR_callNIH (C := ctxH C H1) ncnMt fNestFrameMates nfmParams [vv ncnN] (nfmBody C) [Enc.idxW c] (by decide) rfl
      (by decide) hc.nfm.self ⟨(by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv]), trivial⟩
      (fun a w s' st => (pure (nestFrameMates C.fe c) : AM (List NIdx)) s1 = .ok (a, s') ∧ PostNmB (ctxH C H1) a w s' st)
      (fun a w s' H' => (pure (nestFrameMates C.fe c) : AM (List NIdx)) s1 = .ok (a, s') ∧
        ∃ o, w = cellA C o ∧ BlkAt H' o (a.map Enc.idxW))
      (fun a w s' st ⟨hrun, H', o, hp', hw, hb, hsr⟩ => ⟨H', hp', ⟨hrun, o, hw, hb⟩, hsr⟩)
      (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu nfmParams _ rfl hlk)
        (nfm_spec C hok hc.nfm c H1 s1)))
      (fun mates wm s2 H2 hp2 ⟨hrunm, om2, hwm, hmb⟩ => ?_)
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrunm
    obtain ⟨hmates, hs2⟩ := hrunm
    subst hmates; subst hs2
    subst hwm
    have hp2' : H1 <+: H2 := hp2
    have hpH2 : H <+: H2 := hp1'.trans hp2'
    obtain ⟨osw, hlw, hbw, hrw⟩ := (progOK_mono hp2' hwp).1
    refine UD.specR_heapLoadI' (C := ctxH C H2) ncnLw (vv ncnWp) pg _
      (show H2[pg]? = some (BitVec.ofNat 64 (prog).length) by simpa [hlw] using hbw.1) (by decide)
      (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
    have hwpl := (hwp).2.1
    refine specR_assignI ncnHw _ (BitVec.ofNat 64 (ctx.hiAt (prog).length)) (by decide)
      (by simp +decide [sev, Env.get_cons, NestCtx.hiAt]; try (rw [BitVec.ofNat_add_ofNat] <;> (try congr 1) <;> omega)) ?_
    refine specR_alloc2I (ctxOK_H hok H2) ncnG0n (.const 1) (vv ncnN) 1 (Enc.idxW c) (by decide)
      (fun _ => rfl) (fun _ => (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv])) (fun Hg1 wsg1 hpg1 hwsg1 => ?_)
    obtain ⟨n0, n1⟩ := img2_get Hg1 wsg1 1 (Enc.idxW c) hwsg1
    have hpg1' : H2 <+: _ := (hpg1 : H2 <+: Hg1).trans (img2_prefix Hg1 wsg1 1 (Enc.idxW c) hwsg1)
    refine specR_alloc2I (ctxOK_H hok _) ncnG0t (.const 1) (vv ncnCty) 1 (Enc.idxW cty) (by decide)
      (fun _ => rfl) (fun _ => (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv])) (fun Hg2 wsg2 hpg2 hwsg2 => ?_)
    obtain ⟨t0, t1⟩ := img2_get Hg2 wsg2 1 (Enc.idxW cty) hwsg2
    have hpg2' : _ <+: _ := (hpg2 : _ <+: Hg2).trans (img2_prefix Hg2 wsg2 1 (Enc.idxW cty) hwsg2)
    set H3 := ((((Hg2 ++ wsg2).set Hg2.length 1).set (Hg2.length + 1) (Enc.idxW cty))) with hH3
    have hp23 : H2 <+: H3 := hpg1'.trans hpg2'
    have hgn0 : BlkAt H3 Hg1.length ([(c, cty)].map (fun p => Enc.idxW p.1)) :=
      ⟨by simpa using get_prefix n0 hpg2', fun i hi => by
        simp at hi; subst hi; simpa using get_prefix n1 hpg2'⟩
    have hgt0 : BlkAt H3 Hg2.length ([(c, cty)].map (fun p => Enc.idxW p.2)) :=
      ⟨by simpa using t0, fun i hi => by simp at hi; subst hi; simpa using t1⟩
    refine UD.specR_heapLoadI' (C := ctxH C H3) ncnLmt (vv ncnMt) om2 _
      (show H3[om2]? = some (BitVec.ofNat 64 (nestFrameMates C.fe c).length) by simpa using (blkAt_mono hmb hp23).1) (by decide)
      (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
    have hpH3 : C.H <+: H3 := hpH2.trans hp23 |> (hp.trans ·)
    refine specR_callNIH (C := ctxH C H3) ncnGrp fNestGrowGroup nggParams
      [vv ncnMt, .const 0, vv ncnLmt, vv ncnMs, vv ncnNp, vv ncnHw, vv ncnSrt, vv ncnUs, vv ncnDs, vv ncnDl,
        vv ncnG0n, vv ncnG0t] (nggBody C)
      [cellA C om2, BitVec.ofNat 64 0, BitVec.ofNat 64 (nestFrameMates C.fe c).length, cellA C om, BitVec.ofNat 64 ctx.nP,
        BitVec.ofNat 64 (ctx.hiAt (prog).length), Enc.idxW ctx.sort, Enc.idxW us, cellA C od, BitVec.ofNat 64 ds.length,
        cellA C Hg1.length, cellA C Hg2.length] (by decide) rfl (by decide) hc.ngg.self
      ⟨by simp +decide [sev, Env.get_cons] <;> rfl, rfl, by simp +decide [sev, Env.get_cons], (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv]),
        by simp +decide [sev, Env.get_cons], (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv]), by simp +decide [sev, Env.get_cons] <;> rfl,
        by simp +decide [sev, Env.get_cons] <;> rfl, trivial⟩
      (PostGrp (ctxH C H3)) (fun g w _ H' => ∃ o on ot, w = cellA C o ∧ H'[o]? = some (cellA C on) ∧
        H'[o + 1]? = some (cellA C ot) ∧ BlkAt H' on (g.map (fun p => Enc.idxW p.1)) ∧
        BlkAt H' ot (g.map (fun p => Enc.idxW p.2)))
      (fun g w s' st ⟨H', o, on, ot, hp', hw, h1, h2, h3, h4, hsr⟩ => ⟨H', hp', ⟨o, on, ot, hw, h1, h2, h3, h4⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu nggParams _ rfl hlk) (by
        obtain ⟨lsrt, hSd⟩ := hE.hSd
        have h := ngg_spec (σ := σ) mode ra C hok hc.ngg (hG.heq C rfl hok) ctx ms om hE.hM (by omega) hE.hN (by omega)
          (ctx.hiAt (prog).length) (by simp only [NestCtx.hiAt, hE.hN, List.length_map]; omega) lsrt hSd us ds (nestFrameMates C.fe c) om2 od
          H3 hpH3 (blkAt_mono hmb hp23) (blkAt_mono hod (hpH2.trans hp23)) _ 0 H3 s1 [(c, cty)] Hg1.length Hg2.length rfl
          (by omega) (List.prefix_refl _) hgn0 hgt0
        simp only [List.drop_zero] at h; exact h))
      (fun grp wg s3 H4 hp4 ⟨og, ogn, ogt, hwg, hg0, hg1, hgn, hgt⟩ => ?_)
    subst hwg
    have hp4' : H3 <+: H4 := hp4
    have hpH4 : H <+: H4 := (hpH2.trans hp23).trans hp4'
    refine UD.specR_heapLoadI' (C := ctxH C H4) ncnGn (vv ncnGrp) og _ hg0 (by decide)
      (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H4) ncnGt _ (og + 1) _ hg1 (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C og) ?_
    obtain ⟨⟨ok, hk0, hkr⟩, ⟨oa, ha0, har⟩, ⟨on, hn0, hnr⟩⟩ := nsRep_mono hpH4 hns
    refine UD.specR_heapLoadI' (C := ctxH C H4) ncnAct _ (ons + 1) _ ha0 (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv]; exact cellA_add8 C ons) ?_
    obtain ⟨osa, hla, hba, hra⟩ := har
    refine UD.specR_heapLoadI' (C := ctxH C H4) ncnLa (vv ncnAct) oa _
      (show H4[oa]? = some (BitVec.ofNat 64 ns.active.length) by simpa [hla] using hba.1) (by decide)
      (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
    refine specR_atEntry fun t4 ht4 => ?_
    have hal58 := Big.blk_small0 (ctxOK_H hok H4) ht4.sr hba
    simp only [List.length_map] at hal58
    by_cases hal : ns.active.length < 2 ^ 56
    swap
    · exact specR_ifI _ 1 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;> (rw [Nat.mod_eq_of_lt (by omega)]; try omega)) (fun _ => specR_hangI) (fun h => absurd h (by decide))
    refine specR_ifI _ 0 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;> (rw [Nat.mod_eq_of_lt (by omega)]; try omega)) (fun h => absurd rfl h) (fun _ => ?_)
    have hgnl := blkAt_len_le hgn
    simp only [List.length_map] at hgnl
    refine specR_alloc1I (ctxOK_H hok H4) ncnA0 (.const 0) 0 (by decide) (fun _ => rfl) (fun Ha wsa hpa hwsa => ?_)
    have ga : ((Ha ++ wsa).set Ha.length 0)[Ha.length]? = some 0 := by simp [List.getElem?_set, hwsa]
    have hpa' : H4 <+: _ := (hpa : H4 <+: Ha).trans (img1_prefix Ha wsa 0 hwsa)
    have hA0 : PRep C ((Ha ++ wsa).set Ha.length 0) Ha.length (NKRep C) ([] : List NestKey) :=
      ⟨[], rfl, ⟨by simpa using ga, fun i hi => by simp at hi⟩, fun i hi => by simp at hi⟩
    have hgn1 : BlkAt H4 ogn ((grp.map (·.1)).map Enc.idxW) := by simpa [List.map_map, Function.comp_def] using hgn
    refine specR_pureBind ([] ++ ((grp.map (·.1)).drop 0).map (fun c => (⟨c, us, ds⟩ : NestKey))) ?_
    refine specR_callNIH (C := ctxH C _) ncnKs fKso ksoParams [vv ncnGn, .const 0, vv ncnA0, vv ncnUs, vv ncnDs]
      (ksoBody C) [cellA C ogn, BitVec.ofNat 64 0, cellA C Ha.length, Enc.idxW us, cellA C od] (by decide) rfl (by decide)
      hc.kso ⟨by simp +decide [sev, Env.get_cons] <;> rfl, rfl, by simp +decide [sev, Env.get_cons] <;> rfl, (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv] <;> rfl), trivial⟩
      (fun r w s' st => (pure ([] ++ ((grp.map (·.1)).drop 0).map (fun c => (⟨c, us, ds⟩ : NestKey))) :
        AM (List NestKey)) s3 = .ok (r, s') ∧ PostNAG (ctxH C _) r w s' st)
      (fun r w s' H' => (pure ([] ++ ((grp.map (·.1)).drop 0).map (fun c => (⟨c, us, ds⟩ : NestKey))) :
        AM (List NestKey)) s3 = .ok (r, s') ∧ ∃ o, w = cellA C o ∧ PRep C H' o (NKRep C) r)
      (fun r w s' st ⟨hrun, H', o, hp', hw, hr, hsr⟩ => ⟨H', hp', ⟨hrun, o, hw, hr⟩, hsr⟩)
      (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu ksoParams _ rfl hlk)
        (kso_spec C hok hc us ds (grp.map (·.1)) ogn od H4 hgn1 (blkAt_mono hod hpH4) _ 0 _ s3 [] Ha.length rfl
          (by omega) hpa' hA0)))
      (fun ks wk s4 H5 hp5 ⟨hrun5, oks, hwk, hks⟩ => ?_)
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, List.drop_zero, List.nil_append,
      List.map_map] at hrun5
    obtain ⟨hks', hs4⟩ := hrun5
    subst hks'; subst hs4; subst hwk
    have hp5' : _ <+: H5 := hp5
    have hpH5 : H <+: H5 := (hpH4.trans hpa').trans hp5'
    obtain ⟨osk, hlk, hbk, hrk⟩ := hks
    refine specR_callPure (C := ctxH C H5) ncnAct2 fCat catParams [vv ncnKs, vv ncnAct, .const 0] catBody
      [cellA C oks, cellA C oa, BitVec.ofNat 64 0] (osk.map (cellA C) ++ (osa.map (cellA C)).drop 0) (by decide) rfl
      (by decide) hc.cat.self ⟨by simp +decide [sev, Env.get_cons] <;> rfl, by simp +decide [sev, Env.get_cons] <;> rfl, rfl, trivial⟩
      (fun r w s' st => ∃ H' o, H5 <+: H' ∧ s' = s3 ∧ w = cellA C o ∧ BlkAt H' o r ∧ SR (ctxH C H') s' st)
      (fun r w s' H' => ∃ o, w = cellA C o ∧ BlkAt H' o r)
      (fun r w s' st ⟨H', o, hp', hs', hw, hb', hsr⟩ => ⟨H', hp', ⟨o, hw, hb'⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu catParams _ rfl hlk)
        (cat_spec C hok hc.cat (osa.map (cellA C)) oa (by simp; omega) _ 0 (osk.map (cellA C)) oks H5 s3 rfl (by omega)
          hbk (blkAt_mono hba (hpa'.trans hp5'))))
      (fun w H6 hp6 ⟨oact2, hw6, hb6⟩ => ?_)
    subst hw6
    have hp6' : H5 <+: H6 := hp6
    simp only [List.drop_zero] at hb6
    have hact2 : PRep C H6 oact2 (NKRep C)
        (List.map (fun p => (⟨p.1, us, ds⟩ : NestKey)) grp ++ ns.active) :=
      pRep_append osk osa (by rw [hlk]; simp) hla (fun i hi ho => nkRep_mono hp6' (hrk i hi ho))
        (fun i hi ho => nkRep_mono ((hpa'.trans hp5').trans hp6') (hra i hi ho)) hb6
    have hp46 : H4 <+: H6 := (hpa'.trans hp5').trans hp6'
    refine UD.specR_heapLoadI' (C := ctxH C H6) ncnKy (vv ncnNs) ons _ (get_prefix hk0 hp46) (by decide) (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv] <;> rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H6) ncnNfs _ (ons + 2) _ (get_prefix hn0 hp46) (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv]; exact cellA_add16F C ons) ?_
    refine specR_alloc3I (ctxOK_H hok H6) ncnNs1 (vv ncnKy) (vv ncnAct2) (vv ncnNfs) (cellA C ok) (cellA C oact2)
      (cellA C on) (by decide) (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => by simp +decide [sev, Env.get_cons])
      (fun _ => by simp +decide [sev, Env.get_cons]) (fun H7 ws7 hp7 hws7 => ?_)
    obtain ⟨m0, m1, m2⟩ := img3_get H7 ws7 (cellA C ok) (cellA C oact2) (cellA C on) hws7
    have hp7' : H6 <+: _ := (hp7 : H6 <+: H7).trans (img3_prefix H7 ws7 (cellA C ok) (cellA C oact2) (cellA C on) hws7)
    set H8 := (((H7 ++ ws7).set H7.length (cellA C ok)).set (H7.length + 1) (cellA C oact2)).set (H7.length + 2)
      (cellA C on) with hH8
    have hns1 : NSRep C H8 H7.length (⟨ns.keys, List.map (fun p => (⟨p.1, us, ds⟩ : NestKey)) grp ++ ns.active, ns.ctorNfs⟩ : NestState) :=
      ⟨⟨ok, m0, pRep_mono (hp46.trans hp7') (fun _ _ => nkRep_mono (hp46.trans hp7')) hkr⟩,
        ⟨oact2, m1, pRep_mono hp7' (fun _ _ => nkRep_mono hp7') hact2⟩,
        ⟨on, m2, pRep_mono (hp46.trans hp7') (fun _ _ => nfRep_mono (hp46.trans hp7')) hnr⟩⟩
    have hp48 : H4 <+: H8 := hp46.trans hp7'
    have hpH8 : H <+: H8 := hpH4.trans hp48
    refine specR_callNIH (C := ctxH C H8) ncnNs2 fNfr nfrParams
      ([vv ncnFu, vv ncnWp, vv ncnHw, vv ncnUs, vv ncnDs, vv ncnNpc, vv ncnGn, vv ncnGt, vv ncnNs1] ++
        cxArgs ncnMs ncnNp ncnLv ncnPp ncnSrt ncnBd) (nfrBody C)
      ([BitVec.ofNat 64 n, cellA C pg, BitVec.ofNat 64 (ctx.hiAt (prog).length), Enc.idxW us, cellA C od,
        BitVec.ofNat 64 nPc, cellA C ogn, cellA C ogt, cellA C H7.length] ++ cxW C om ctx pp) (by decide) rfl (by decide)
      hc.nfr
      ⟨(by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv]), by simp +decide [sev, Env.get_cons] <;> rfl, by simp +decide [sev, Env.get_cons], (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv]),
        by simp +decide [sev, Env.get_cons] <;> rfl, by simp +decide [sev, Env.get_cons] <;> rfl,
        by simp +decide [sev, Env.get_cons] <;> rfl, (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv]), trivial⟩
      (PostNS (ctxH C H8)) (fun r w _ H' => ∃ o, w = cellA C o ∧ NSRep C H' o r)
      (fun r w s' st ⟨H', o, hp', hw, hr, hsr⟩ => ⟨H', hp', ⟨o, hw, hr⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu nfrParams _ rfl hlk)
        (hnfr prog pg _ H7.length (ctx.hiAt (prog).length) us ds od nPc grp ogn ogt H8 s3 (hp.trans hpH8) hus
          (progOK_mono ((((hp23.trans hp4').trans hpa').trans hp5').trans (hp6'.trans hp7')) (progOK_mono hp2' hwp))
          hns1 (blkAt_mono hod hpH8) hdl hnPc (blkAt_mono hgn hp48) (blkAt_mono hgt hp48) rfl hn58))
      (fun ns2 wn s5 H9 hp9 ⟨ons2, hwn, hns2⟩ => ?_)
    subst hwn
    have hp9' : H8 <+: H9 := hp9
    have hpH9 : H <+: H9 := hpH8.trans hp9'
    refine specR_callNIH (C := ctxH C H9) ncnCl2 fFvClosedAll fclParams [vv ncnDs, .const 0, vv ncnDl, vv ncnHi0] fclBody
      [cellA C od, BitVec.ofNat 64 0, BitVec.ofNat 64 ds.length, BitVec.ofNat 64 (ctx.hiAt 0)] (by decide) rfl
      (by decide) hc.fcl ⟨(by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv] <;> rfl), rfl, (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv]), trivial⟩
      (PostB (ctxH C H9)) (fun b w _ _ => w = boolW b) (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu fclParams _ rfl hlk) (by
        have h := fcl_spec (σ := σ) C hok hc.fcl hc.cF hc.fvb ds od (ctx.hiAt 0) (by omega) H9 (blkAt_mono hod hpH9) _ 0 s5
          rfl (by omega)
        simp only [List.drop_zero] at h; exact h))
      (fun cl2 wc s6 H10 hp10 hwc => ?_)
    subst hwc
    have hp10' : H9 <+: H10 := hp10
    obtain ⟨⟨ok2, hk2, hkr2⟩, ⟨oa2, ha2, har2⟩, ⟨on2, hn2, hnr2⟩⟩ := nsRep_mono hp10' hns2
    refine UD.specR_heapLoadI' (C := ctxH C H10) ncnKy2 (vv ncnNs2) ons2 _ hk2 (by decide)
      (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
    cases cl2
    · refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine specR_assignI ncnKy3 (vv ncnKy2) (cellA C ok2) (by decide) (by simp +decide [sev, Env.get_cons]) ?_
      have hky3 : PRep C H10 ok2 (NKRep C) ns2.keys.toList := hkr2
      unfold ncnEnd
      have hH10 : H10 <+: H10 := (List.prefix_refl _)
      refine UD.specR_heapLoadI' (C := ctxH C H10) ncnNfs2 _ (ons2 + 2) _ (get_prefix hn2 hH10) (by decide)
        (by simp +decide [sev, Env.get_cons]; exact cellA_add16F C ons2) ?_
      refine specR_alloc3I (ctxOK_H hok H10) ncnNs3 (vv ncnKy3) (vv ncnAct) (vv ncnNfs2) (cellA C ok2) (cellA C oa)
        (cellA C on2) (by decide) (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => by simp +decide [sev, Env.get_cons])
        (fun _ => by simp +decide [sev, Env.get_cons]) (fun H12 ws12 hp12 hws12 => ?_)
      obtain ⟨e0, e1, e2⟩ := img3_get H12 ws12 (cellA C ok2) (cellA C oa) (cellA C on2) hws12
      have hp12' : H10 <+: _ := (hp12 : H10 <+: H12).trans (img3_prefix H12 ws12 (cellA C ok2) (cellA C oa) (cellA C on2) hws12)
      have hpA : H4 <+: _ := (hp48.trans (hp9'.trans hp10')).trans (hH10.trans hp12')
      have hns3 : NSRep C _ H12.length (⟨ns2.keys, ns.active, ns2.ctorNfs⟩ : NestState) :=
        ⟨⟨ok2, e0, by simpa [nestAcceptGroup_toList] using pRep_mono hp12' (fun _ _ => nkRep_mono hp12') hky3⟩,
          ⟨oa, e1, pRep_mono hpA (fun _ _ => nkRep_mono hpA) ⟨osa, hla, hba, hra⟩⟩,
          ⟨on2, e2, pRep_mono (hH10.trans hp12') (fun _ _ => nfRep_mono (hH10.trans hp12')) hnr2⟩⟩
      have hpH10 : H <+: _ := (hpH9.trans hp10').trans (hH10.trans hp12')
      by_cases hkb0 : kb = 0
      · subst hkb0
        refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv,
            Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
        refine specR_alloc2I (ctxOK_H hok _) ncnR (.const 7) (vv ncnNs3) 7 (cellA C H12.length) (by decide)
          (fun _ => rfl) (fun _ => by simp +decide [sev, Env.get_cons] <;> rfl) (fun H13 ws13 hp13 hws13 => ?_)
        obtain ⟨f0, f1⟩ := img2_get H13 ws13 7 (cellA C H12.length) hws13
        have hp13' : _ <+: _ := (hp13 : _ <+: H13).trans (img2_prefix H13 ws13 7 (cellA C H12.length) hws13)
        exact specR_returnI _ _ (by simp [sev, Env.get_cons]; rfl) (fun t ht =>
          ⟨_, H13.length, H12.length, hpH10.trans hp13', rfl, by simpa [kindW] using f0, f1, nsRep_mono hp13' hns3,
            sr_of_eq ht.sr rfl rfl rfl rfl⟩)
      · have hkbw : BitVec.ofNat 64 kb ≠ 0#64 := by intro e; have := congrArg BitVec.toNat e; simp at this; omega
        refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv,
            Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hkbw]) (fun h => absurd rfl h) (fun _ => ?_)
        refine specR_alloc2I (ctxOK_H hok _) ncnR (.const 11) (vv ncnNs3) 11 (cellA C H12.length) (by decide)
          (fun _ => rfl) (fun _ => by simp +decide [sev, Env.get_cons] <;> rfl) (fun H13 ws13 hp13 hws13 => ?_)
        obtain ⟨f0, f1⟩ := img2_get H13 ws13 11 (cellA C H12.length) hws13
        have hp13' : _ <+: _ := (hp13 : _ <+: H13).trans (img2_prefix H13 ws13 11 (cellA C H12.length) hws13)
        exact specR_returnI _ _ (by simp [sev, Env.get_cons]; rfl) (fun t ht =>
          ⟨_, H13.length, H12.length, hpH10.trans hp13', rfl, by
            have hb : (kb != 0) = true := by simpa using hkb0
            rw [hb]; exact f0, f1, nsRep_mono hp13' hns3,
            sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    · refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      simp only [↓reduceIte]
      refine UD.specR_heapLoadI' (C := ctxH C H10) ncnLg (vv ncnGn) ogn _
        (show H10[ogn]? = some (BitVec.ofNat 64 (grp.map (·.1)).length) by
          simpa using (blkAt_mono hgn (hp48.trans (hp9'.trans hp10'))).1) (by decide)
        (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
      refine specR_pureBind (acceptL us ds ((grp.map (·.1)).drop 0) ns2.keys.toList) ?_
      refine specR_callNIH (C := ctxH C H10) ncnKy3 fNestAcceptGroup nagParams
        [vv ncnGn, .const 0, vv ncnLg, vv ncnUs, vv ncnDs, vv ncnKy2] (nagBody C)
        [cellA C ogn, BitVec.ofNat 64 0, BitVec.ofNat 64 (grp.map (·.1)).length, Enc.idxW us, cellA C od, cellA C ok2]
        (by decide) rfl (by decide) hc.nag.self
        ⟨by simp +decide [sev, Env.get_cons] <;> rfl, rfl, by simp +decide [sev, Env.get_cons], (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv] <;> rfl),
          by simp +decide [sev, Env.get_cons] <;> rfl, trivial⟩
        (fun r w s' st => (pure (acceptL us ds ((grp.map (·.1)).drop 0) ns2.keys.toList) : AM (List NestKey)) s6 =
          .ok (r, s') ∧ PostNAG (ctxH C H10) r w s' st)
        (fun r w s' H' => (pure (acceptL us ds ((grp.map (·.1)).drop 0) ns2.keys.toList) : AM (List NestKey)) s6 =
          .ok (r, s') ∧ ∃ o, w = cellA C o ∧ PRep C H' o (NKRep C) r)
        (fun r w s' st ⟨hrun, H', o, hp', hw, hr, hsr⟩ => ⟨H', hp', ⟨hrun, o, hw, hr⟩, hsr⟩)
        (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu nagParams _ rfl hlk)
          (nag_spec (σ := σ) C hok hc.nag us ds (grp.map (·.1)) ogn od H10
            (blkAt_mono hgn1 (((hpa'.trans hp5').trans hp6').trans (hp7'.trans (hp9'.trans hp10'))))
            (blkAt_mono hod (hpH9.trans hp10')) _ 0 H10 s6 ns2.keys.toList ok2 rfl (by omega) (List.prefix_refl _) hkr2)))
        (fun ky3 wk s7 H11 hp11 ⟨hrun11, oky, hwk, hky⟩ => ?_)
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, List.drop_zero] at hrun11
      obtain ⟨hky3, hs7⟩ := hrun11
      subst hky3; subst hs7
      subst hwk
      have hp11' : H10 <+: H11 := hp11
      unfold ncnEnd
      have hH11 : H10 <+: H11 := hp11'
      refine UD.specR_heapLoadI' (C := ctxH C H11) ncnNfs2 _ (ons2 + 2) _ (get_prefix hn2 hH11) (by decide)
        (by simp +decide [sev, Env.get_cons]; exact cellA_add16F C ons2) ?_
      refine specR_alloc3I (ctxOK_H hok H11) ncnNs3 (vv ncnKy3) (vv ncnAct) (vv ncnNfs2) (cellA C oky) (cellA C oa)
        (cellA C on2) (by decide) (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => by simp +decide [sev, Env.get_cons])
        (fun _ => by simp +decide [sev, Env.get_cons]) (fun H12 ws12 hp12 hws12 => ?_)
      obtain ⟨e0, e1, e2⟩ := img3_get H12 ws12 (cellA C oky) (cellA C oa) (cellA C on2) hws12
      have hp12' : H11 <+: _ := (hp12 : H11 <+: H12).trans (img3_prefix H12 ws12 (cellA C oky) (cellA C oa) (cellA C on2) hws12)
      have hpA : H4 <+: _ := (hp48.trans (hp9'.trans hp10')).trans (hH11.trans hp12')
      have hns3 : NSRep C _ H12.length (⟨nestAcceptGroup us ds grp ns2.keys, ns.active, ns2.ctorNfs⟩ : NestState) :=
        ⟨⟨oky, e0, by simpa [nestAcceptGroup_toList] using pRep_mono hp12' (fun _ _ => nkRep_mono hp12') hky⟩,
          ⟨oa, e1, pRep_mono hpA (fun _ _ => nkRep_mono hpA) ⟨osa, hla, hba, hra⟩⟩,
          ⟨on2, e2, pRep_mono (hH11.trans hp12') (fun _ _ => nfRep_mono (hH11.trans hp12')) hnr2⟩⟩
      have hpH11 : H <+: _ := (hpH9.trans hp10').trans (hH11.trans hp12')
      by_cases hkb0 : kb = 0
      · subst hkb0
        refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv,
            Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
        refine specR_alloc2I (ctxOK_H hok _) ncnR (.const 7) (vv ncnNs3) 7 (cellA C H12.length) (by decide)
          (fun _ => rfl) (fun _ => by simp +decide [sev, Env.get_cons] <;> rfl) (fun H13 ws13 hp13 hws13 => ?_)
        obtain ⟨f0, f1⟩ := img2_get H13 ws13 7 (cellA C H12.length) hws13
        have hp13' : _ <+: _ := (hp13 : _ <+: H13).trans (img2_prefix H13 ws13 7 (cellA C H12.length) hws13)
        exact specR_returnI _ _ (by simp [sev, Env.get_cons]; rfl) (fun t ht =>
          ⟨_, H13.length, H12.length, hpH11.trans hp13', rfl, by simpa [kindW] using f0, f1, nsRep_mono hp13' hns3,
            sr_of_eq ht.sr rfl rfl rfl rfl⟩)
      · have hkbw : BitVec.ofNat 64 kb ≠ 0#64 := by intro e; have := congrArg BitVec.toNat e; simp at this; omega
        refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv,
            Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hkbw]) (fun h => absurd rfl h) (fun _ => ?_)
        refine specR_alloc2I (ctxOK_H hok _) ncnR (.const 11) (vv ncnNs3) 11 (cellA C H12.length) (by decide)
          (fun _ => rfl) (fun _ => by simp +decide [sev, Env.get_cons] <;> rfl) (fun H13 ws13 hp13 hws13 => ?_)
        obtain ⟨f0, f1⟩ := img2_get H13 ws13 11 (cellA C H12.length) hws13
        have hp13' : _ <+: _ := (hp13 : _ <+: H13).trans (img2_prefix H13 ws13 11 (cellA C H12.length) hws13)
        exact specR_returnI _ _ (by simp [sev, Env.get_cons]; rfl) (fun t ht =>
          ⟨_, H13.length, H12.length, hpH11.trans hp13', rfl, by
            have hb : (kb != 0) = true := by simpa using hkb0
            rw [hb]; exact f0, f1, nsRep_mono hp13' hns3,
            sr_of_eq ht.sr rfl rfl rfl rfl⟩)

  · refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun h => absurd rfl h) (fun _ => ?_)
    simp only [↓reduceIte, pure_bind]
    refine specR_alloc1I (ctxOK_H hok H1) ncnWp (.const 0) 0 (by decide) (fun _ => rfl) (fun Hw wsw hpw hwsw => ?_)
    have gw : ((Hw ++ wsw).set Hw.length 0)[Hw.length]? = some 0 := by simp [List.getElem?_set, hwsw]
    have hpw' : H1 <+: _ := (hpw : H1 <+: Hw).trans (img1_prefix Hw wsw 0 hwsw)
    have hwp : ProgOK C ((Hw ++ wsw).set Hw.length 0) Hw.length ([] : List NestHole) :=
      ⟨⟨[], rfl, ⟨by simpa using gw, fun i hi => by simp at hi⟩, fun i hi => by simp at hi⟩, by simp,
        fun k hk => by simp at hk⟩
    have hpw1 : H <+: ((Hw ++ wsw).set Hw.length 0) := hp1'.trans hpw'
    unfold ncnMid
    have hpCB : C.H <+: ((Hw ++ wsw).set Hw.length 0) := hp.trans hpw1
    refine specR_pureBind (nestFrameMates C.fe c) ?_
    refine specR_callNIH (C := ctxH C ((Hw ++ wsw).set Hw.length 0)) ncnMt fNestFrameMates nfmParams [vv ncnN] (nfmBody C) [Enc.idxW c] (by decide) rfl
      (by decide) hc.nfm.self ⟨(by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv]), trivial⟩
      (fun a w s' st => (pure (nestFrameMates C.fe c) : AM (List NIdx)) s1 = .ok (a, s') ∧ PostNmB (ctxH C ((Hw ++ wsw).set Hw.length 0)) a w s' st)
      (fun a w s' H' => (pure (nestFrameMates C.fe c) : AM (List NIdx)) s1 = .ok (a, s') ∧
        ∃ o, w = cellA C o ∧ BlkAt H' o (a.map Enc.idxW))
      (fun a w s' st ⟨hrun, H', o, hp', hw, hb, hsr⟩ => ⟨H', hp', ⟨hrun, o, hw, hb⟩, hsr⟩)
      (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu nfmParams _ rfl hlk)
        (nfm_spec C hok hc.nfm c ((Hw ++ wsw).set Hw.length 0) s1)))
      (fun mates wm s2 H2 hp2 ⟨hrunm, om2, hwm, hmb⟩ => ?_)
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrunm
    obtain ⟨hmates, hs2⟩ := hrunm
    subst hmates; subst hs2
    subst hwm
    have hp2' : ((Hw ++ wsw).set Hw.length 0) <+: H2 := hp2
    have hpH2 : H <+: H2 := hpw1.trans hp2'
    obtain ⟨osw, hlw, hbw, hrw⟩ := (progOK_mono hp2' hwp).1
    refine UD.specR_heapLoadI' (C := ctxH C H2) ncnLw (vv ncnWp) Hw.length _
      (show H2[Hw.length]? = some (BitVec.ofNat 64 (([] : List NestHole)).length) by simpa [hlw] using hbw.1) (by decide)
      (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
    have hwpl := (hwp).2.1
    refine specR_assignI ncnHw _ (BitVec.ofNat 64 (ctx.hiAt (([] : List NestHole)).length)) (by decide)
      (by simp +decide [sev, Env.get_cons, NestCtx.hiAt]; try (rw [BitVec.ofNat_add_ofNat] <;> (try congr 1) <;> omega)) ?_
    refine specR_alloc2I (ctxOK_H hok H2) ncnG0n (.const 1) (vv ncnN) 1 (Enc.idxW c) (by decide)
      (fun _ => rfl) (fun _ => (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv])) (fun Hg1 wsg1 hpg1 hwsg1 => ?_)
    obtain ⟨n0, n1⟩ := img2_get Hg1 wsg1 1 (Enc.idxW c) hwsg1
    have hpg1' : H2 <+: _ := (hpg1 : H2 <+: Hg1).trans (img2_prefix Hg1 wsg1 1 (Enc.idxW c) hwsg1)
    refine specR_alloc2I (ctxOK_H hok _) ncnG0t (.const 1) (vv ncnCty) 1 (Enc.idxW cty) (by decide)
      (fun _ => rfl) (fun _ => (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv])) (fun Hg2 wsg2 hpg2 hwsg2 => ?_)
    obtain ⟨t0, t1⟩ := img2_get Hg2 wsg2 1 (Enc.idxW cty) hwsg2
    have hpg2' : _ <+: _ := (hpg2 : _ <+: Hg2).trans (img2_prefix Hg2 wsg2 1 (Enc.idxW cty) hwsg2)
    set H3 := ((((Hg2 ++ wsg2).set Hg2.length 1).set (Hg2.length + 1) (Enc.idxW cty))) with hH3
    have hp23 : H2 <+: H3 := hpg1'.trans hpg2'
    have hgn0 : BlkAt H3 Hg1.length ([(c, cty)].map (fun p => Enc.idxW p.1)) :=
      ⟨by simpa using get_prefix n0 hpg2', fun i hi => by
        simp at hi; subst hi; simpa using get_prefix n1 hpg2'⟩
    have hgt0 : BlkAt H3 Hg2.length ([(c, cty)].map (fun p => Enc.idxW p.2)) :=
      ⟨by simpa using t0, fun i hi => by simp at hi; subst hi; simpa using t1⟩
    refine UD.specR_heapLoadI' (C := ctxH C H3) ncnLmt (vv ncnMt) om2 _
      (show H3[om2]? = some (BitVec.ofNat 64 (nestFrameMates C.fe c).length) by simpa using (blkAt_mono hmb hp23).1) (by decide)
      (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
    have hpH3 : C.H <+: H3 := hpH2.trans hp23 |> (hp.trans ·)
    refine specR_callNIH (C := ctxH C H3) ncnGrp fNestGrowGroup nggParams
      [vv ncnMt, .const 0, vv ncnLmt, vv ncnMs, vv ncnNp, vv ncnHw, vv ncnSrt, vv ncnUs, vv ncnDs, vv ncnDl,
        vv ncnG0n, vv ncnG0t] (nggBody C)
      [cellA C om2, BitVec.ofNat 64 0, BitVec.ofNat 64 (nestFrameMates C.fe c).length, cellA C om, BitVec.ofNat 64 ctx.nP,
        BitVec.ofNat 64 (ctx.hiAt (([] : List NestHole)).length), Enc.idxW ctx.sort, Enc.idxW us, cellA C od, BitVec.ofNat 64 ds.length,
        cellA C Hg1.length, cellA C Hg2.length] (by decide) rfl (by decide) hc.ngg.self
      ⟨by simp +decide [sev, Env.get_cons] <;> rfl, rfl, by simp +decide [sev, Env.get_cons], (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv]),
        by simp +decide [sev, Env.get_cons], (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv]), by simp +decide [sev, Env.get_cons] <;> rfl,
        by simp +decide [sev, Env.get_cons] <;> rfl, trivial⟩
      (PostGrp (ctxH C H3)) (fun g w _ H' => ∃ o on ot, w = cellA C o ∧ H'[o]? = some (cellA C on) ∧
        H'[o + 1]? = some (cellA C ot) ∧ BlkAt H' on (g.map (fun p => Enc.idxW p.1)) ∧
        BlkAt H' ot (g.map (fun p => Enc.idxW p.2)))
      (fun g w s' st ⟨H', o, on, ot, hp', hw, h1, h2, h3, h4, hsr⟩ => ⟨H', hp', ⟨o, on, ot, hw, h1, h2, h3, h4⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu nggParams _ rfl hlk) (by
        obtain ⟨lsrt, hSd⟩ := hE.hSd
        have h := ngg_spec (σ := σ) mode ra C hok hc.ngg (hG.heq C rfl hok) ctx ms om hE.hM (by omega) hE.hN (by omega)
          (ctx.hiAt (([] : List NestHole)).length) (by simp only [NestCtx.hiAt, hE.hN, List.length_map]; omega) lsrt hSd us ds (nestFrameMates C.fe c) om2 od
          H3 hpH3 (blkAt_mono hmb hp23) (blkAt_mono hod (hpH2.trans hp23)) _ 0 H3 s1 [(c, cty)] Hg1.length Hg2.length rfl
          (by omega) (List.prefix_refl _) hgn0 hgt0
        simp only [List.drop_zero] at h; exact h))
      (fun grp wg s3 H4 hp4 ⟨og, ogn, ogt, hwg, hg0, hg1, hgn, hgt⟩ => ?_)
    subst hwg
    have hp4' : H3 <+: H4 := hp4
    have hpH4 : H <+: H4 := (hpH2.trans hp23).trans hp4'
    refine UD.specR_heapLoadI' (C := ctxH C H4) ncnGn (vv ncnGrp) og _ hg0 (by decide)
      (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H4) ncnGt _ (og + 1) _ hg1 (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C og) ?_
    obtain ⟨⟨ok, hk0, hkr⟩, ⟨oa, ha0, har⟩, ⟨on, hn0, hnr⟩⟩ := nsRep_mono hpH4 hns
    refine UD.specR_heapLoadI' (C := ctxH C H4) ncnAct _ (ons + 1) _ ha0 (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv]; exact cellA_add8 C ons) ?_
    obtain ⟨osa, hla, hba, hra⟩ := har
    refine UD.specR_heapLoadI' (C := ctxH C H4) ncnLa (vv ncnAct) oa _
      (show H4[oa]? = some (BitVec.ofNat 64 ns.active.length) by simpa [hla] using hba.1) (by decide)
      (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
    refine specR_atEntry fun t4 ht4 => ?_
    have hal58 := Big.blk_small0 (ctxOK_H hok H4) ht4.sr hba
    simp only [List.length_map] at hal58
    by_cases hal : ns.active.length < 2 ^ 56
    swap
    · exact specR_ifI _ 1 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;> (rw [Nat.mod_eq_of_lt (by omega)]; try omega)) (fun _ => specR_hangI) (fun h => absurd h (by decide))
    refine specR_ifI _ 0 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;> (rw [Nat.mod_eq_of_lt (by omega)]; try omega)) (fun h => absurd rfl h) (fun _ => ?_)
    have hgnl := blkAt_len_le hgn
    simp only [List.length_map] at hgnl
    refine specR_alloc1I (ctxOK_H hok H4) ncnA0 (.const 0) 0 (by decide) (fun _ => rfl) (fun Ha wsa hpa hwsa => ?_)
    have ga : ((Ha ++ wsa).set Ha.length 0)[Ha.length]? = some 0 := by simp [List.getElem?_set, hwsa]
    have hpa' : H4 <+: _ := (hpa : H4 <+: Ha).trans (img1_prefix Ha wsa 0 hwsa)
    have hA0 : PRep C ((Ha ++ wsa).set Ha.length 0) Ha.length (NKRep C) ([] : List NestKey) :=
      ⟨[], rfl, ⟨by simpa using ga, fun i hi => by simp at hi⟩, fun i hi => by simp at hi⟩
    have hgn1 : BlkAt H4 ogn ((grp.map (·.1)).map Enc.idxW) := by simpa [List.map_map, Function.comp_def] using hgn
    refine specR_pureBind ([] ++ ((grp.map (·.1)).drop 0).map (fun c => (⟨c, us, ds⟩ : NestKey))) ?_
    refine specR_callNIH (C := ctxH C _) ncnKs fKso ksoParams [vv ncnGn, .const 0, vv ncnA0, vv ncnUs, vv ncnDs]
      (ksoBody C) [cellA C ogn, BitVec.ofNat 64 0, cellA C Ha.length, Enc.idxW us, cellA C od] (by decide) rfl (by decide)
      hc.kso ⟨by simp +decide [sev, Env.get_cons] <;> rfl, rfl, by simp +decide [sev, Env.get_cons] <;> rfl, (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv] <;> rfl), trivial⟩
      (fun r w s' st => (pure ([] ++ ((grp.map (·.1)).drop 0).map (fun c => (⟨c, us, ds⟩ : NestKey))) :
        AM (List NestKey)) s3 = .ok (r, s') ∧ PostNAG (ctxH C _) r w s' st)
      (fun r w s' H' => (pure ([] ++ ((grp.map (·.1)).drop 0).map (fun c => (⟨c, us, ds⟩ : NestKey))) :
        AM (List NestKey)) s3 = .ok (r, s') ∧ ∃ o, w = cellA C o ∧ PRep C H' o (NKRep C) r)
      (fun r w s' st ⟨hrun, H', o, hp', hw, hr, hsr⟩ => ⟨H', hp', ⟨hrun, o, hw, hr⟩, hsr⟩)
      (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu ksoParams _ rfl hlk)
        (kso_spec C hok hc us ds (grp.map (·.1)) ogn od H4 hgn1 (blkAt_mono hod hpH4) _ 0 _ s3 [] Ha.length rfl
          (by omega) hpa' hA0)))
      (fun ks wk s4 H5 hp5 ⟨hrun5, oks, hwk, hks⟩ => ?_)
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, List.drop_zero, List.nil_append,
      List.map_map] at hrun5
    obtain ⟨hks', hs4⟩ := hrun5
    subst hks'; subst hs4; subst hwk
    have hp5' : _ <+: H5 := hp5
    have hpH5 : H <+: H5 := (hpH4.trans hpa').trans hp5'
    obtain ⟨osk, hlk, hbk, hrk⟩ := hks
    refine specR_callPure (C := ctxH C H5) ncnAct2 fCat catParams [vv ncnKs, vv ncnAct, .const 0] catBody
      [cellA C oks, cellA C oa, BitVec.ofNat 64 0] (osk.map (cellA C) ++ (osa.map (cellA C)).drop 0) (by decide) rfl
      (by decide) hc.cat.self ⟨by simp +decide [sev, Env.get_cons] <;> rfl, by simp +decide [sev, Env.get_cons] <;> rfl, rfl, trivial⟩
      (fun r w s' st => ∃ H' o, H5 <+: H' ∧ s' = s3 ∧ w = cellA C o ∧ BlkAt H' o r ∧ SR (ctxH C H') s' st)
      (fun r w s' H' => ∃ o, w = cellA C o ∧ BlkAt H' o r)
      (fun r w s' st ⟨H', o, hp', hs', hw, hb', hsr⟩ => ⟨H', hp', ⟨o, hw, hb'⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu catParams _ rfl hlk)
        (cat_spec C hok hc.cat (osa.map (cellA C)) oa (by simp; omega) _ 0 (osk.map (cellA C)) oks H5 s3 rfl (by omega)
          hbk (blkAt_mono hba (hpa'.trans hp5'))))
      (fun w H6 hp6 ⟨oact2, hw6, hb6⟩ => ?_)
    subst hw6
    have hp6' : H5 <+: H6 := hp6
    simp only [List.drop_zero] at hb6
    have hact2 : PRep C H6 oact2 (NKRep C)
        (List.map (fun p => (⟨p.1, us, ds⟩ : NestKey)) grp ++ ns.active) :=
      pRep_append osk osa (by rw [hlk]; simp) hla (fun i hi ho => nkRep_mono hp6' (hrk i hi ho))
        (fun i hi ho => nkRep_mono ((hpa'.trans hp5').trans hp6') (hra i hi ho)) hb6
    have hp46 : H4 <+: H6 := (hpa'.trans hp5').trans hp6'
    refine UD.specR_heapLoadI' (C := ctxH C H6) ncnKy (vv ncnNs) ons _ (get_prefix hk0 hp46) (by decide) (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv] <;> rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H6) ncnNfs _ (ons + 2) _ (get_prefix hn0 hp46) (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv]; exact cellA_add16F C ons) ?_
    refine specR_alloc3I (ctxOK_H hok H6) ncnNs1 (vv ncnKy) (vv ncnAct2) (vv ncnNfs) (cellA C ok) (cellA C oact2)
      (cellA C on) (by decide) (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => by simp +decide [sev, Env.get_cons])
      (fun _ => by simp +decide [sev, Env.get_cons]) (fun H7 ws7 hp7 hws7 => ?_)
    obtain ⟨m0, m1, m2⟩ := img3_get H7 ws7 (cellA C ok) (cellA C oact2) (cellA C on) hws7
    have hp7' : H6 <+: _ := (hp7 : H6 <+: H7).trans (img3_prefix H7 ws7 (cellA C ok) (cellA C oact2) (cellA C on) hws7)
    set H8 := (((H7 ++ ws7).set H7.length (cellA C ok)).set (H7.length + 1) (cellA C oact2)).set (H7.length + 2)
      (cellA C on) with hH8
    have hns1 : NSRep C H8 H7.length (⟨ns.keys, List.map (fun p => (⟨p.1, us, ds⟩ : NestKey)) grp ++ ns.active, ns.ctorNfs⟩ : NestState) :=
      ⟨⟨ok, m0, pRep_mono (hp46.trans hp7') (fun _ _ => nkRep_mono (hp46.trans hp7')) hkr⟩,
        ⟨oact2, m1, pRep_mono hp7' (fun _ _ => nkRep_mono hp7') hact2⟩,
        ⟨on, m2, pRep_mono (hp46.trans hp7') (fun _ _ => nfRep_mono (hp46.trans hp7')) hnr⟩⟩
    have hp48 : H4 <+: H8 := hp46.trans hp7'
    have hpH8 : H <+: H8 := hpH4.trans hp48
    refine specR_callNIH (C := ctxH C H8) ncnNs2 fNfr nfrParams
      ([vv ncnFu, vv ncnWp, vv ncnHw, vv ncnUs, vv ncnDs, vv ncnNpc, vv ncnGn, vv ncnGt, vv ncnNs1] ++
        cxArgs ncnMs ncnNp ncnLv ncnPp ncnSrt ncnBd) (nfrBody C)
      ([BitVec.ofNat 64 n, cellA C Hw.length, BitVec.ofNat 64 (ctx.hiAt (([] : List NestHole)).length), Enc.idxW us, cellA C od,
        BitVec.ofNat 64 nPc, cellA C ogn, cellA C ogt, cellA C H7.length] ++ cxW C om ctx pp) (by decide) rfl (by decide)
      hc.nfr
      ⟨(by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv]), by simp +decide [sev, Env.get_cons] <;> rfl, by simp +decide [sev, Env.get_cons], (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv]),
        by simp +decide [sev, Env.get_cons] <;> rfl, by simp +decide [sev, Env.get_cons] <;> rfl,
        by simp +decide [sev, Env.get_cons] <;> rfl, (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv]), trivial⟩
      (PostNS (ctxH C H8)) (fun r w _ H' => ∃ o, w = cellA C o ∧ NSRep C H' o r)
      (fun r w s' st ⟨H', o, hp', hw, hr, hsr⟩ => ⟨H', hp', ⟨o, hw, hr⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu nfrParams _ rfl hlk)
        (hnfr ([] : List NestHole) Hw.length _ H7.length (ctx.hiAt (([] : List NestHole)).length) us ds od nPc grp ogn ogt H8 s3 (hp.trans hpH8) hus
          (progOK_mono ((((hp23.trans hp4').trans hpa').trans hp5').trans (hp6'.trans hp7')) (progOK_mono hp2' hwp))
          hns1 (blkAt_mono hod hpH8) hdl hnPc (blkAt_mono hgn hp48) (blkAt_mono hgt hp48) rfl hn58))
      (fun ns2 wn s5 H9 hp9 ⟨ons2, hwn, hns2⟩ => ?_)
    subst hwn
    have hp9' : H8 <+: H9 := hp9
    have hpH9 : H <+: H9 := hpH8.trans hp9'
    refine specR_callNIH (C := ctxH C H9) ncnCl2 fFvClosedAll fclParams [vv ncnDs, .const 0, vv ncnDl, vv ncnHi0] fclBody
      [cellA C od, BitVec.ofNat 64 0, BitVec.ofNat 64 ds.length, BitVec.ofNat 64 (ctx.hiAt 0)] (by decide) rfl
      (by decide) hc.fcl ⟨(by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv] <;> rfl), rfl, (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv]), trivial⟩
      (PostB (ctxH C H9)) (fun b w _ _ => w = boolW b) (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu fclParams _ rfl hlk) (by
        have h := fcl_spec (σ := σ) C hok hc.fcl hc.cF hc.fvb ds od (ctx.hiAt 0) (by omega) H9 (blkAt_mono hod hpH9) _ 0 s5
          rfl (by omega)
        simp only [List.drop_zero] at h; exact h))
      (fun cl2 wc s6 H10 hp10 hwc => ?_)
    subst hwc
    have hp10' : H9 <+: H10 := hp10
    obtain ⟨⟨ok2, hk2, hkr2⟩, ⟨oa2, ha2, har2⟩, ⟨on2, hn2, hnr2⟩⟩ := nsRep_mono hp10' hns2
    refine UD.specR_heapLoadI' (C := ctxH C H10) ncnKy2 (vv ncnNs2) ons2 _ hk2 (by decide)
      (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
    cases cl2
    · refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine specR_assignI ncnKy3 (vv ncnKy2) (cellA C ok2) (by decide) (by simp +decide [sev, Env.get_cons]) ?_
      have hky3 : PRep C H10 ok2 (NKRep C) ns2.keys.toList := hkr2
      unfold ncnEnd
      have hH10 : H10 <+: H10 := (List.prefix_refl _)
      refine UD.specR_heapLoadI' (C := ctxH C H10) ncnNfs2 _ (ons2 + 2) _ (get_prefix hn2 hH10) (by decide)
        (by simp +decide [sev, Env.get_cons]; exact cellA_add16F C ons2) ?_
      refine specR_alloc3I (ctxOK_H hok H10) ncnNs3 (vv ncnKy3) (vv ncnAct) (vv ncnNfs2) (cellA C ok2) (cellA C oa)
        (cellA C on2) (by decide) (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => by simp +decide [sev, Env.get_cons])
        (fun _ => by simp +decide [sev, Env.get_cons]) (fun H12 ws12 hp12 hws12 => ?_)
      obtain ⟨e0, e1, e2⟩ := img3_get H12 ws12 (cellA C ok2) (cellA C oa) (cellA C on2) hws12
      have hp12' : H10 <+: _ := (hp12 : H10 <+: H12).trans (img3_prefix H12 ws12 (cellA C ok2) (cellA C oa) (cellA C on2) hws12)
      have hpA : H4 <+: _ := (hp48.trans (hp9'.trans hp10')).trans (hH10.trans hp12')
      have hns3 : NSRep C _ H12.length (⟨ns2.keys, ns.active, ns2.ctorNfs⟩ : NestState) :=
        ⟨⟨ok2, e0, by simpa [nestAcceptGroup_toList] using pRep_mono hp12' (fun _ _ => nkRep_mono hp12') hky3⟩,
          ⟨oa, e1, pRep_mono hpA (fun _ _ => nkRep_mono hpA) ⟨osa, hla, hba, hra⟩⟩,
          ⟨on2, e2, pRep_mono (hH10.trans hp12') (fun _ _ => nfRep_mono (hH10.trans hp12')) hnr2⟩⟩
      have hpH10 : H <+: _ := (hpH9.trans hp10').trans (hH10.trans hp12')
      by_cases hkb0 : kb = 0
      · subst hkb0
        refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv,
            Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
        refine specR_alloc2I (ctxOK_H hok _) ncnR (.const 7) (vv ncnNs3) 7 (cellA C H12.length) (by decide)
          (fun _ => rfl) (fun _ => by simp +decide [sev, Env.get_cons] <;> rfl) (fun H13 ws13 hp13 hws13 => ?_)
        obtain ⟨f0, f1⟩ := img2_get H13 ws13 7 (cellA C H12.length) hws13
        have hp13' : _ <+: _ := (hp13 : _ <+: H13).trans (img2_prefix H13 ws13 7 (cellA C H12.length) hws13)
        exact specR_returnI _ _ (by simp [sev, Env.get_cons]; rfl) (fun t ht =>
          ⟨_, H13.length, H12.length, hpH10.trans hp13', rfl, by simpa [kindW] using f0, f1, nsRep_mono hp13' hns3,
            sr_of_eq ht.sr rfl rfl rfl rfl⟩)
      · have hkbw : BitVec.ofNat 64 kb ≠ 0#64 := by intro e; have := congrArg BitVec.toNat e; simp at this; omega
        refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv,
            Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hkbw]) (fun h => absurd rfl h) (fun _ => ?_)
        refine specR_alloc2I (ctxOK_H hok _) ncnR (.const 11) (vv ncnNs3) 11 (cellA C H12.length) (by decide)
          (fun _ => rfl) (fun _ => by simp +decide [sev, Env.get_cons] <;> rfl) (fun H13 ws13 hp13 hws13 => ?_)
        obtain ⟨f0, f1⟩ := img2_get H13 ws13 11 (cellA C H12.length) hws13
        have hp13' : _ <+: _ := (hp13 : _ <+: H13).trans (img2_prefix H13 ws13 11 (cellA C H12.length) hws13)
        exact specR_returnI _ _ (by simp [sev, Env.get_cons]; rfl) (fun t ht =>
          ⟨_, H13.length, H12.length, hpH10.trans hp13', rfl, by
            have hb : (kb != 0) = true := by simpa using hkb0
            rw [hb]; exact f0, f1, nsRep_mono hp13' hns3,
            sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    · refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      simp only [↓reduceIte]
      refine UD.specR_heapLoadI' (C := ctxH C H10) ncnLg (vv ncnGn) ogn _
        (show H10[ogn]? = some (BitVec.ofNat 64 (grp.map (·.1)).length) by
          simpa using (blkAt_mono hgn (hp48.trans (hp9'.trans hp10'))).1) (by decide)
        (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
      refine specR_pureBind (acceptL us ds ((grp.map (·.1)).drop 0) ns2.keys.toList) ?_
      refine specR_callNIH (C := ctxH C H10) ncnKy3 fNestAcceptGroup nagParams
        [vv ncnGn, .const 0, vv ncnLg, vv ncnUs, vv ncnDs, vv ncnKy2] (nagBody C)
        [cellA C ogn, BitVec.ofNat 64 0, BitVec.ofNat 64 (grp.map (·.1)).length, Enc.idxW us, cellA C od, cellA C ok2]
        (by decide) rfl (by decide) hc.nag.self
        ⟨by simp +decide [sev, Env.get_cons] <;> rfl, rfl, by simp +decide [sev, Env.get_cons], (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv] <;> rfl),
          by simp +decide [sev, Env.get_cons] <;> rfl, trivial⟩
        (fun r w s' st => (pure (acceptL us ds ((grp.map (·.1)).drop 0) ns2.keys.toList) : AM (List NestKey)) s6 =
          .ok (r, s') ∧ PostNAG (ctxH C H10) r w s' st)
        (fun r w s' H' => (pure (acceptL us ds ((grp.map (·.1)).drop 0) ns2.keys.toList) : AM (List NestKey)) s6 =
          .ok (r, s') ∧ ∃ o, w = cellA C o ∧ PRep C H' o (NKRep C) r)
        (fun r w s' st ⟨hrun, H', o, hp', hw, hr, hsr⟩ => ⟨H', hp', ⟨hrun, o, hw, hr⟩, hsr⟩)
        (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu nagParams _ rfl hlk)
          (nag_spec (σ := σ) C hok hc.nag us ds (grp.map (·.1)) ogn od H10
            (blkAt_mono hgn1 (((hpa'.trans hp5').trans hp6').trans (hp7'.trans (hp9'.trans hp10'))))
            (blkAt_mono hod (hpH9.trans hp10')) _ 0 H10 s6 ns2.keys.toList ok2 rfl (by omega) (List.prefix_refl _) hkr2)))
        (fun ky3 wk s7 H11 hp11 ⟨hrun11, oky, hwk, hky⟩ => ?_)
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, List.drop_zero] at hrun11
      obtain ⟨hky3, hs7⟩ := hrun11
      subst hky3; subst hs7
      subst hwk
      have hp11' : H10 <+: H11 := hp11
      unfold ncnEnd
      have hH11 : H10 <+: H11 := hp11'
      refine UD.specR_heapLoadI' (C := ctxH C H11) ncnNfs2 _ (ons2 + 2) _ (get_prefix hn2 hH11) (by decide)
        (by simp +decide [sev, Env.get_cons]; exact cellA_add16F C ons2) ?_
      refine specR_alloc3I (ctxOK_H hok H11) ncnNs3 (vv ncnKy3) (vv ncnAct) (vv ncnNfs2) (cellA C oky) (cellA C oa)
        (cellA C on2) (by decide) (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => by simp +decide [sev, Env.get_cons])
        (fun _ => by simp +decide [sev, Env.get_cons]) (fun H12 ws12 hp12 hws12 => ?_)
      obtain ⟨e0, e1, e2⟩ := img3_get H12 ws12 (cellA C oky) (cellA C oa) (cellA C on2) hws12
      have hp12' : H11 <+: _ := (hp12 : H11 <+: H12).trans (img3_prefix H12 ws12 (cellA C oky) (cellA C oa) (cellA C on2) hws12)
      have hpA : H4 <+: _ := (hp48.trans (hp9'.trans hp10')).trans (hH11.trans hp12')
      have hns3 : NSRep C _ H12.length (⟨nestAcceptGroup us ds grp ns2.keys, ns.active, ns2.ctorNfs⟩ : NestState) :=
        ⟨⟨oky, e0, by simpa [nestAcceptGroup_toList] using pRep_mono hp12' (fun _ _ => nkRep_mono hp12') hky⟩,
          ⟨oa, e1, pRep_mono hpA (fun _ _ => nkRep_mono hpA) ⟨osa, hla, hba, hra⟩⟩,
          ⟨on2, e2, pRep_mono (hH11.trans hp12') (fun _ _ => nfRep_mono (hH11.trans hp12')) hnr2⟩⟩
      have hpH11 : H <+: _ := (hpH9.trans hp10').trans (hH11.trans hp12')
      by_cases hkb0 : kb = 0
      · subst hkb0
        refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv,
            Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
        refine specR_alloc2I (ctxOK_H hok _) ncnR (.const 7) (vv ncnNs3) 7 (cellA C H12.length) (by decide)
          (fun _ => rfl) (fun _ => by simp +decide [sev, Env.get_cons] <;> rfl) (fun H13 ws13 hp13 hws13 => ?_)
        obtain ⟨f0, f1⟩ := img2_get H13 ws13 7 (cellA C H12.length) hws13
        have hp13' : _ <+: _ := (hp13 : _ <+: H13).trans (img2_prefix H13 ws13 7 (cellA C H12.length) hws13)
        exact specR_returnI _ _ (by simp [sev, Env.get_cons]; rfl) (fun t ht =>
          ⟨_, H13.length, H12.length, hpH11.trans hp13', rfl, by simpa [kindW] using f0, f1, nsRep_mono hp13' hns3,
            sr_of_eq ht.sr rfl rfl rfl rfl⟩)
      · have hkbw : BitVec.ofNat 64 kb ≠ 0#64 := by intro e; have := congrArg BitVec.toNat e; simp at this; omega
        refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, ncnParams, cxW, ctxEnv,
            Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hkbw]) (fun h => absurd rfl h) (fun _ => ?_)
        refine specR_alloc2I (ctxOK_H hok _) ncnR (.const 11) (vv ncnNs3) 11 (cellA C H12.length) (by decide)
          (fun _ => rfl) (fun _ => by simp +decide [sev, Env.get_cons] <;> rfl) (fun H13 ws13 hp13 hws13 => ?_)
        obtain ⟨f0, f1⟩ := img2_get H13 ws13 11 (cellA C H12.length) hws13
        have hp13' : _ <+: _ := (hp13 : _ <+: H13).trans (img2_prefix H13 ws13 11 (cellA C H12.length) hws13)
        exact specR_returnI _ _ (by simp [sev, Env.get_cons]; rfl) (fun t ht =>
          ⟨_, H13.length, H12.length, hpH11.trans hp13', rfl, by
            have hb : (kb != 0) = true := by simpa using hkb0
            rw [hb]; exact f0, f1, nsRep_mono hp13' hns3,
            sr_of_eq ht.sr rfl rfl rfl rfl⟩)


end

end ConPanqueque.T.Ind
