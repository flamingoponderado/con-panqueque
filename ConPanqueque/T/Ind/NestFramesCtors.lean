import ConPanqueque.T.Ind.NestFramesFields

/-!
# Nested positivity through container frames: `nestCtorsF`

One statement for the root frame (`rt = true`: each constructor at its own walk fuel) and a container frame's
(`rt = false`: at the enclosing fuel), from `nestFieldsF`'s.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

section
variable {σ : Type}

theorem ncg_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ ncgLocals → (ctxEnv C ++ ncgParams.zip vals).get x = none :=
  Knot.params_none C ncgLocals ncgParams vals (by decide) (by decide)

theorem postNCG_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostNCG C a w s' st → PostNCG C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', o, oo, on, hp, hw, h1, h2, h3, h4, hs⟩ => ⟨H', o, oo, on, hp, hw, h1, h2, h3, h4, sr_of_eq hs rfl rfl rfl rfl⟩

def rtW (rt : Bool) : BitVec 64 := if rt then 1 else 0

set_option maxHeartbeats 128000000 in
/-- **`nestCtorsF`** from constructor `j`, root or not. -/
theorem ncg_gen (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (C : Ctx) (hok : CtxOK C)
    (hs : C.side = false) (hk : KCodes C Comp.kBodies) (hac : Comp.AllCodes mode C) (hc : NFRCodes C)
    (ms : List MemberShape) (om : Nat) (ctx : NestCtx) (pp : Nat) (hE : NEnv C ms om ctx pp) (rt : Bool) (n : Nat)
    (hnfg : ∀ m, (rt = true → m < 2 ^ 58) → (rt = false → m = n) → NFGSpec (σ := σ) mode C om ctx pp m)
    (hn : rt = false → n < 2 ^ 58)
    (prog : List NestHole) (pg hi : Nat) (us : LsIdx) (hus : ∃ vsU, denoteLs C.St.lss us = some vsU)
    (ds holes : List EIdx) (od pdh : Nat) (names : List NIdx) (onm : Nat) (cs : List (IConstantVal × Nat)) (ol : Nat)
    (H0 : List (BitVec 64)) (hp0 : C.H <+: H0) (hpg : ProgOK C H0 pg prog) (hod : BlkAt H0 od (ds.map Enc.idxW))
    (hdh : BlkAt H0 pdh ((ds ++ holes).map Enc.idxW)) (hdl : ds.length < 2 ^ 56)
    (hnm : PtrsRep C H0 onm (NameRep C H0) names) (hnml : names.length < 2 ^ 58)
    (hcs : CtorsRep C H0 ol cs) (hcsl : cs.length < 2 ^ 58) (hcv : ∀ c ∈ cs, CVDen c.1 C.St)
    (hhi : hi = ctx.hiAt prog.length) :
    ∀ f j (ns : NestState) (ons : Nat) (outs : List (List NestFieldKind × EIdx)) (oouts : Nat) (H : List (BitVec 64))
      (s : AState), cs.length - j = f → j ≤ cs.length → H0 <+: H → NSRep C H ons ns → PRep C H oouts (OutRep C) outs →
      SpecR (σ := σ) (Pre (ctxH C H) s (ncgParams.zip ([cellA C ol, BitVec.ofNat 64 j, cellA C ons, cellA C oouts,
        BitVec.ofNat 64 hi, Enc.idxW us, cellA C od, cellA C pdh, BitVec.ofNat 64 ds.length, cellA C onm, cellA C pg,
        BitVec.ofNat 64 n, rtW rt] ++ cxW C om ctx pp))) (ncgBody C) s
        (nestCtors mode C.fe ctx rt n prog hi us ds names holes (cs.drop j) ns outs) (PostNCG (ctxH C H)) := by
  obtain ⟨vsU, hvsU⟩ := hus
  have hM := hE.hM
  have hml := hE.hml
  have hnP := hE.hnP
  have hplg := hpg.2.1
  have hhi' : hi < 2 ^ 58 := by rw [hhi]; simp only [NestCtx.hiAt, hE.hN, List.length_map]; omega
  have hhiE : hi = ctx.nP + ms.length + prog.length := by rw [hhi]; simp [NestCtx.hiAt, hE.hN]
  intro f
  induction f with
  | zero =>
    intro j ns ons outs oouts H s hf hj hp hns houts
    have hjl : j = cs.length := by omega
    subst hjl
    refine specR_prologue (postNCG_locals _) (ncg_none _ _) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) ncgL (vv ncgCs) ol _ (get_prefix hcs.1 hp) (by decide)
      (by simp +decide [sev, Env.get, ncgParams, cxW, ctxEnv]; rfl) ?_
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv,
        Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_length, nestCtors]
    refine specR_alloc2I (ctxOK_H hok H) ncgR (vv ncgOuts) (vv ncgNs) (cellA C oouts) (cellA C ons) (by decide)
      (fun _ => (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv])) (fun _ => (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv])) (fun H2 ws hp2 hws => ?_)
    obtain ⟨g0, g1⟩ := img2_get H2 ws (cellA C oouts) (cellA C ons) hws
    have h2 := img2_prefix H2 ws (cellA C oouts) (cellA C ons) hws
    have hp2' : H <+: _ := (hp2 : H <+: H2).trans h2
    exact specR_returnI (vv ncgR) (cellA C H2.length) (by simp [sev, Env.get_cons]; rfl) (fun t ht =>
      ⟨_, H2.length, oouts, ons, hp2', rfl, g0, pRep_mono hp2' (fun _ _ => outRep_mono hp2') houts, g1,
        nsRep_mono hp2' hns, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro j ns ons outs oouts H s hf hj hp hns houts
    have hjl : j < cs.length := by omega
    have hpH : C.H <+: H := hp0.trans hp
    refine specR_prologue (postNCG_locals _) (ncg_none _ _) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) ncgL (vv ncgCs) ol _ (get_prefix hcs.1 hp) (by decide)
      (by simp +decide [sev, Env.get, ncgParams, cxW, ctxEnv]; rfl) ?_
    have hlw := ConPanqueque.T.Decl.nd_lt_iff j cs.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp only [sev, sev_vv, Env.get_cons]; simp +decide [Env.get, ncgParams, cxW, ctxEnv,
        Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hjl]) (fun _ => ?_) (fun h => absurd h (by decide))
    unfold ncgStep
    obtain ⟨oc, hoc, hcvr, hnfe⟩ := hcs.2 j hjl
    have hcvj := hcv cs[j] (List.getElem_mem hjl)
    rw [List.drop_eq_getElem_cons hjl]
    generalize hcj : cs[j] = c at hoc hcvr hnfe hcvj
    obtain ⟨cv, nF⟩ := c
    rw [nestCtors]
    simp only
    refine UD.specR_heapLoadI' (C := ctxH C H) ncgQ _ (ol + 1 + 2 * j) _ (get_prefix hoc hp) (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]; exact cellA_ctor_ptr C ol j (by omega)) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) ncgNF _ (ol + 2 + 2 * j) _ (get_prefix hnfe.1 hp) (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]; exact cellA_ctor_nf C ol j (by omega)) ?_
    have hnF63 : nF < 2 ^ 63 := hnfe.2
    by_cases hnF : nF < 2 ^ 56
    swap
    · exact specR_ifI _ 1 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        (fun _ => specR_hangI) (fun h => absurd h (by decide))
    refine specR_ifI _ 0 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      (fun h => absurd rfl h) (fun _ => ?_)
    obtain ⟨hcn, ⟨wl, hwl, olp, hwlo, hlpb⟩, hct⟩ := hcvr
    subst hwlo
    refine UD.specR_heapLoadI' (C := ctxH C H) ncgLp _ (oc + 1) _ (get_prefix hwl hp) (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C oc) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) ncgLn (vv ncgLp) olp _ (get_prefix hlpb.1 hp) (by decide)
      (by simp +decide [sev, Env.get_cons]; rfl) ?_
    simp only at hcvj
    have hlpl : cv.levelParams.length < 2 ^ 62 := by have := hcvj.2.2; omega
    have hlpH : BlkAt H olp (cv.levelParams.map Enc.idxW) := blkAt_mono hlpb hp
    refine specR_callPure (C := ctxH C H) ncgNd fNdg ndgParams [vv ncgLp, .const 0, vv ncgLn] ndgBody
      [cellA C olp, BitVec.ofNat 64 0, BitVec.ofNat 64 cv.levelParams.length] (nameNodup (cv.levelParams.drop 0))
      (by decide) rfl (by decide) hc.ndg ⟨by simp +decide [sev, Env.get_cons]; rfl, rfl, by simp +decide [sev, Env.get_cons], trivial⟩
      (PostB (ctxH C H)) (fun b w _ _ => w = boolW b) (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ndgParams _ rfl hlk)
        (ndg_spec C hc.ndh hc.ndg cv.levelParams olp hlpl _ 0 H s hpH hlpH rfl (Nat.zero_le _)))
      (fun w H1 hp1 hw => ?_)
    subst hw
    have hp1' : H <+: H1 := hp1
    simp only [List.drop_zero]
    by_cases hnd : nameNodup cv.levelParams = true
    swap
    · exact specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hnd])
        (fun _ => specR_hangI) (fun h => absurd h (by decide))
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hnd])
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [if_neg (by simp [hnd])]
    refine UD.specR_heapLoadI' (C := ctxH C H1) ncgTp _ (oc + 2) _ (get_prefix hct (hp.trans hp1')) (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C oc 2) ?_
    refine specR_callNIH (C := ctxH C H1) ncgCty ILP.fInstLPF ILP.ilpParams
      [.const (BitVec.ofNat 64 coreWalkFuel), vv ncgTp, vv ncgLp, vv ncgUs] (ILP.ilpfBody C)
      [BitVec.ofNat 64 coreWalkFuel, Enc.idxW cv.type, cellA C olp, Enc.idxW us] (by decide) rfl (by decide) hc.ilpf
      ⟨rfl, by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons]; rfl, (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), trivial⟩
      (ILP.PostILP (ctxH C H1)) (fun a w _ _ => w = Enc.idxW a) (fun a w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
      (fun u hu _ hlk => by
        have hcvs := cvDen_ext hcvj hu.floor
        obtain ⟨ks, hks⟩ := denoteNList_total' cv.levelParams hcvs.1
        exact Knot.specR_of_pre u (pre_of_lookups hu ILP.ilpParams _ rfl hlk)
          (ILP.ilpf_spec ra C hok hc.ilp coreWalkFuel CV.coreWalkFuel_lt olp cv.levelParams ks us vsU H1 s cv.type
            hks (denoteLs_ext hvsU hu.floor) (sr_stateOK hu) hu.cok.rn hu.cok.rl hu.cok.rls hcvs.2.1
            (blkAt_mono hlpH hp1')))
      (fun cty w s2 H2 hp2 hw => ?_)
    subst hw
    have hp2' : H1 <+: H2 := hp2
    have hpH2 : C.H <+: H2 := (hpH.trans hp1').trans hp2'
    have hp02 : H0 <+: H2 := (hp.trans hp1').trans hp2'
    have hcr2 : CrestCodes (ctxH C H2) := by ctx_tr hc.crest
    refine specR_callNIH (C := ctxH C H2) ncgCr fNcr ncrParams [vv ncgNmb, vv ncgUs, vv ncgDn, vv ncgDh, vv ncgCty]
      ncrBody [cellA C onm, Enc.idxW us, BitVec.ofNat 64 ds.length, cellA C pdh, Enc.idxW cty] (by decide) rfl
      (by decide) hc.crest.ncr ⟨(by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), by simp [sev, Env.get_cons], trivial⟩
      (PostSomeH (ctxH C H2)) (fun o w _ _ => ∃ t, o = some t ∧ w = Enc.idxW t)
      (fun o w s' st ⟨H', t, hp', ho, hw, hsr⟩ => ⟨H', hp', ⟨t, ho, hw⟩, hsr⟩)
      (fun u hu _ hlk => by
        have hnm2 : PtrsRep (ctxH C H2) (ctxH C H2).H onm (NameRep (ctxH C H2) (ctxH C H2).H) names :=
          ptrsRep_mono hp02 (fun _ _ => nameRep_mono hp02) hnm
        have h := ncr_spec (σ := σ) ra (ctxH C H2) (ctxOK_H hok H2) hcr2 names onm (by omega) hnm2 us ds holes
          (by omega) pdh cty H2 (List.prefix_refl _) (blkAt_mono hdh hp02) s2
        exact Knot.specR_of_pre u (pre_of_lookups hu ncrParams _ rfl hlk) h)
      (fun o w s3 H3 hp3 ⟨cr, ho, hw⟩ => ?_)
    subst ho; subst hw
    have hp3' : H2 <+: H3 := hp3
    have hpH3 : C.H <+: H3 := hpH2.trans hp3'
    simp only
    have hkH3 := kcodes_H hk H3
    refine Big.specR_callKC (C := ctxH C H3) ncgTy fI kParams [.const (BitVec.ofNat 64 checkFuel), vv ncgHi, vv ncgCr]
      (inferE (ctxH C H3) fIB) [BitVec.ofNat 64 checkFuel, BitVec.ofNat 64 hi, Enc.idxW cr] (by decide) rfl
      (by decide) hkH3.ei ⟨rfl, (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), by simp [sev, Env.get_cons], trivial⟩
      (Comp.inferTop ra mode (ctxOK_H hok H3) hkH3 (allCodes_H hac H3) hs s3 hi (by omega) cr)
      (fun ty s4 H4 hp4 _ => ?_)
    have hp4' : H3 <+: H4 := hp4
    have hpH4 : C.H <+: H4 := hpH3.trans hp4'
    refine specR_callNIH (C := ctxH C H4) ncgU fEns kParams [.const (BitVec.ofNat 64 checkFuel), vv ncgHi, vv ncgTy]
      ensBody [BitVec.ofNat 64 checkFuel, BitVec.ofNat 64 hi, Enc.idxW ty] (by decide) rfl (by decide) hc.ens
      ⟨rfl, (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), by simp [sev, Env.get_cons], trivial⟩
      (PostLH (ctxH C H4)) (fun u w s' H' => w = Enc.idxW u) (fun u w s' st ⟨H', hp', hw, hsr, _⟩ => ⟨H', hp', hw, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu kParams _ rfl hlk)
        (ens_topD ra mode (ctxOK_H hok H4) (kcodes_H hk H4) (allCodes_H hac H4) hs s4 hi (by omega) ty))
      (fun u w s5 H5 hp5 hw => ?_)
    have hp5' : H4 <+: H5 := hp5
    have hpH5 : C.H <+: H5 := hpH4.trans hp5'
    have hp05 : H <+: H5 := (((hp1'.trans hp2').trans hp3').trans hp4').trans hp5'
    cases rt
    · -- a container frame: the enclosing fuel
      have hn58 := hn rfl
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv, rtW,
          Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
      simp only [Bool.false_eq_true, ↓reduceDIte, bind_assoc]
      refine specR_assignI ncgFu2 (vv ncgFu) (BitVec.ofNat 64 n) (by decide) (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]) ?_
      have hnf := hnfg n (fun h => absurd h (by simp)) (fun _ => rfl)
      unfold ncgAfter
      have hfwA := ConPanqueque.T.Decl.nd_lt_iff n (2 ^ 58) (by omega) (by omega)
      refine specR_ifI _ 0 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; omega)
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_alloc1I (ctxOK_H hok H5) ncgK0 (.const 0) 0 (by decide) (fun _ => rfl) (fun Ha wsa hpa hwsa => ?_)
      have ga : ((Ha ++ wsa).set Ha.length 0)[Ha.length]? = some 0 := by simp [List.getElem?_set, hwsa]
      have hpa' : H5 <+: _ := (hpa : H5 <+: Ha).trans (img1_prefix Ha wsa 0 hwsa)
      refine specR_alloc1I (ctxOK_H hok _) ncgN0 (.const 0) 0 (by decide) (fun _ => rfl) (fun Hb wsb hpb hwsb => ?_)
      have gb : ((Hb ++ wsb).set Hb.length 0)[Hb.length]? = some 0 := by simp [List.getElem?_set, hwsb]
      have hpb' : _ <+: _ := (hpb : _ <+: Hb).trans (img1_prefix Hb wsb 0 hwsb)
      have hpH57 : H5 <+: ((Hb ++ wsb).set Hb.length 0) := hpa'.trans hpb'
      have hpH7 : C.H <+: ((Hb ++ wsb).set Hb.length 0) := hpH5.trans hpH57
      have hp07 : H <+: ((Hb ++ wsb).set Hb.length 0) := hp05.trans hpH57
      have hk0 : BlkAt ((Hb ++ wsb).set Hb.length 0) Ha.length (([] : List NestFieldKind).map kindW) :=
        ⟨by have := get_prefix ga hpb'; simpa using this, fun i hi => by simp at hi⟩
      have hn0 : BlkAt ((Hb ++ wsb).set Hb.length 0) Hb.length (([] : List EIdx).map Enc.idxW) :=
        ⟨by simpa using gb, fun i hi => by simp at hi⟩
      refine specR_callNIH (C := ctxH C _) ncgR3 fNfg nfgParams
        ([vv ncgFu2, vv ncgHi, vv ncgNF, .const 0, vv ncgCr, vv ncgK0, vv ncgN0, vv ncgPg, vv ncgNs] ++
          cxArgs ncgMs ncgNp ncgLv ncgPp ncgSrt) (nfgBody C)
        ([BitVec.ofNat 64 n, BitVec.ofNat 64 hi, BitVec.ofNat 64 nF, BitVec.ofNat 64 0, Enc.idxW cr,
          cellA C Ha.length, cellA C Hb.length, cellA C pg, cellA C ons] ++ cxW C om ctx pp)
        (by decide) rfl (by decide) hc.nfg
        ⟨by simp +decide [sev, Env.get_cons], (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), rfl, (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), trivial⟩
        (PostNFG (ctxH C _)) (fun r w _ H' => ∃ o ok on ons, w = cellA C o ∧ H'[o]? = some (cellA C ok) ∧
          BlkAt H' ok (r.1.map kindW) ∧ H'[o + 1]? = some (cellA C on) ∧ BlkAt H' on (r.2.1.map Enc.idxW) ∧
          H'[o + 2]? = some (Enc.idxW r.2.2.1) ∧ H'[o + 3]? = some (cellA C ons) ∧ NSRep C H' ons r.2.2.2)
        (fun r w s' st ⟨H', o, ok, on, ons, hp', hw, h1, h2, h3, h4, h5, h6, h7, hsr⟩ =>
          ⟨H', hp', ⟨o, ok, on, ons, hw, h1, h2, h3, h4, h5, h6, h7⟩, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu nfgParams _ rfl hlk)
          (hnf prog pg ns ons hi nF 0 cr [] [] Ha.length Hb.length _ s5 hpH7
            (progOK_mono (hp.trans hp07) hpg) (nsRep_mono hp07 hns) hk0 hn0 (by omega) (by omega)))
        (fun r w s7 H7 hp7 ⟨o7, ok, on, ons7, hw7, h70, hks, h71, hnds, h72, h73, hns2⟩ => ?_)
      subst hw7
      obtain ⟨ks, nds, cur, ns2⟩ := r
      simp only at hks hnds h72 h73 hns2
      have hp7' : _ <+: H7 := hp7
      have hpH7' : C.H <+: H7 := hpH7.trans hp7'
      have hp7H : H <+: H7 := hp07.trans hp7'
      simp only
      refine UD.specR_heapLoadI' (C := ctxH C H7) ncgKs (vv ncgR3) o7 _ h70 (by decide) (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
      refine UD.specR_heapLoadI' (C := ctxH C H7) ncgNds _ (o7 + 1) _ h71 (by decide)
        (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C o7) ?_
      refine UD.specR_heapLoadI' (C := ctxH C H7) ncgCur _ (o7 + 2) _ h72 (by decide)
        (by simp +decide [sev, Env.get_cons]; exact cellA_add16F C o7) ?_
      refine UD.specR_heapLoadI' (C := ctxH C H7) ncgNs2 _ (o7 + 3) _ h73 (by decide)
        (by simp +decide [sev, Env.get_cons]; exact cellA_add24F C o7) ?_
      refine specR_atEntry fun t7 ht7 => ?_
      have hndl := Big.blk_small0 (ctxOK_H hok H7) ht7.sr hnds
      have hksl := Big.blk_small0 (ctxOK_H hok H7) ht7.sr hks
      simp only [List.length_map] at hndl hksl
      unfold closeTelescope
      refine specR_callNIH (C := ctxH C H7) ncgCl fCtg ctgParams [vv ncgHi, .const 0, vv ncgNds, .const 0, vv ncgCur] ctgBody
        [BitVec.ofNat 64 hi, BitVec.ofNat 64 0, cellA C on, BitVec.ofNat 64 0, Enc.idxW cur] (by decide) rfl
        (by decide) hc.ctg.self
        ⟨(by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), rfl, by simp +decide [sev, Env.get_cons] <;> rfl, rfl, by simp +decide [sev, Env.get_cons], trivial⟩
        (PostK (ctxH C H7)) (fun r w _ _ => w = Enc.idxW r) (fun r w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ctgParams _ rfl hlk)
          (ctg_spec ra C hok hc.ctg hi (by omega) nds on hndl cur _ 0 0 H7 s7 rfl (by omega) (by omega)
            hpH7' hnds))
        (fun cl w s8 H8 hp8 hw => ?_)
      subst hw
      have hp8' : H7 <+: H8 := hp8
      have hpH8 : C.H <+: H8 := hpH7'.trans hp8'
      have hrg : (List.range nF).anyM (fun i => if (ks[i]?.map (· == NestFieldKind.ordinary)).getD true then pure false
          else structUsedLater cl 0 i) = (List.range' 0 (nF - 0)).anyM (u4G ks cl) := by
        simp [List.range_eq_range']; rfl
      rw [hrg]
      refine specR_callNIH (C := ctxH C H8) ncgU4 fU4 u4Params [vv ncgKs, .const 0, vv ncgNF, vv ncgCl] u4Body
        [cellA C ok, BitVec.ofNat 64 0, BitVec.ofNat 64 nF, Enc.idxW cl] (by decide) rfl (by decide) hc.cc.u4
        ⟨by simp +decide [sev, Env.get_cons] <;> rfl, rfl, (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), by simp [sev, Env.get_cons], trivial⟩
        (PostB (ctxH C H8)) (fun a w _ _ => w = boolW a) (fun a w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu u4Params _ rfl hlk)
          (u4_spec C hok hc.cc ks cl nF ok (by omega) (by omega) _ 0 H8 s8 rfl (by omega) hpH8 (blkAt_mono hks hp8')))
        (fun u4 w s9 H9 hp9 hw => ?_)
      subst hw
      have hp9' : H8 <+: H9 := hp9
      have hpH9 : C.H <+: H9 := hpH8.trans hp9'
      cases u4
      swap
      · exact specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h)
          (fun _ => specR_hangI)
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold ncgTail
      simp only [bind_assoc, hE.hN]
      refine specR_callNIH (C := ctxH C H9) ncgRh fNrh nrhParams [vv ncgCur] nrhBody [Enc.idxW cur] (by decide) rfl
        (by decide) hc.cc.nrh ⟨(by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), trivial⟩
        (PostB (ctxH C H9)) (fun a w _ _ => w = boolW a) (fun a w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu nrhParams _ rfl hlk) (nrh_spec C hc.cc cur H9 s9))
        (fun rh w s10 H10 hp10 hw => ?_)
      subst hw
      have hp10' : H9 <+: H10 := hp10
      have hpH10 : C.H <+: H10 := hpH9.trans hp10'
      cases rh
      · exact specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => specR_hangI)
          (fun h => absurd h (by decide))
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
      simp only [↓reduceIte, bind_assoc]
      refine specR_callNIH (C := ctxH C H10) ncgG ExG.fGaa [pFu, pH] [.const (BitVec.ofNat 64 coreWalkFuel), vv ncgCur]
        (ExG.gaaBody C) [BitVec.ofNat 64 coreWalkFuel, Enc.idxW cur] (by decide) rfl (by decide) hc.gaa
        ⟨rfl, (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), trivial⟩
        (PostA (ctxH C H10)) (fun a w _ H' => ∃ o3, w = cellA C o3 ∧ BlkAt H' o3 (a.map Enc.idxW))
        (fun a w s' st ⟨H', o3, hp, hw, hb, hsr⟩ => ⟨H', hp, ⟨o3, hw, hb⟩, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [pFu, pH] _ rfl hlk)
          (ExG.gaa_spec (ctxH C H10) (ctxOK_H hok H10) hc.gaa coreWalkFuel CV.coreWalkFuel_lt H10 cur s10))
        (fun args wg s11 H11 hp11 ⟨oa, hwg, hba⟩ => ?_)
      subst hwg
      have hp11' : H10 <+: H11 := hp11
      have hpH11 : C.H <+: H11 := hpH10.trans hp11'
      refine specR_atEntry fun t11 ht11 => ?_
      have hargl := Big.blk_small0 (ctxOK_H hok H11) ht11.sr hba
      simp only [List.length_map] at hargl
      refine specR_callNIH (C := ctxH C H11) ncgOcc fAnyNoc ayParams [vv ncgG, .const 0, vv ncgMs, vv ncgNp, vv ncgHi]
        ayBody [cellA C oa, BitVec.ofNat 64 0, cellA C om, BitVec.ofNat 64 ctx.nP, BitVec.ofNat 64 hi]
        (by decide) rfl (by decide) hc.nt.any
        ⟨by simp +decide [sev, Env.get_cons] <;> rfl, rfl, (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), trivial⟩
        (PostB (ctxH C H11)) (fun a w _ _ => w = boolW a) (fun a w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ayParams _ rfl hlk)
          (ay_spec C hok hc.nt ms om hM (by omega) ctx.nP hi (by omega) (by omega) args oa hargl _ 0 H11 s11
            rfl (by omega) hpH11 hba))
        (fun occ w s12 H12 hp12 hw => ?_)
      subst hw
      have hp12' : H11 <+: H12 := hp12
      have hpH12 : C.H <+: H12 := hpH11.trans hp12'
      try simp only [List.drop_zero]
      cases occ
      swap
      · exact specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => specR_hangI)
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
      simp only [Bool.not_false, pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hHH12 : H <+: H12 := ((((hp7H.trans hp8').trans hp9').trans hp10').trans hp11').trans hp12'
      refine UD.specR_heapLoadI' (C := ctxH C H12) ncgNm (vv ncgQ) oc _ (get_prefix hcn (hp.trans hHH12)) (by decide)
        (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
      have hpg12 := progOK_mono (hp.trans hHH12) hpg
      have hpgl : H12[pg]? = some (BitVec.ofNat 64 prog.length) := by
        obtain ⟨os, hl, hb, -⟩ := hpg12.1; simpa [hl] using hb.1
      refine UD.specR_heapLoadI' (C := ctxH C H12) ncgLpg (vv ncgPg) pg _ hpgl (by decide) (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv] <;> rfl) ?_
      have hpp12 : BlkAt H12 pp (ctx.params.map Enc.idxW) := blkAt_mono hE.hpp hpH12
      refine specR_callNIH (C := ctxH C H12) ncgNnf fNnff nnffParams
        [vv ncgNm, vv ncgUs, vv ncgDs, vv ncgCl, vv ncgMs, vv ncgNp, vv ncgPp, vv ncgPg, vv ncgLpg, vv ncgLv] (nnffBody C)
        [Enc.idxW cv.name, Enc.idxW us, cellA C od, Enc.idxW cl, cellA C om, BitVec.ofNat 64 ctx.nP, cellA C pp,
          cellA C pg, BitVec.ofNat 64 prog.length, Enc.idxW ctx.lvls]
        (by decide) rfl (by decide) hc.nnff.self
        ⟨by simp +decide [sev, Env.get_cons], (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv] <;> rfl), by simp +decide [sev, Env.get_cons], (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv] <;> rfl),
          by simp +decide [sev, Env.get_cons], (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), trivial⟩
        (PostNNFF (ctxH C H12)) (fun nf w _ H' => ∃ o, w = cellA C o ∧ NfRep C H' o nf)
        (fun nf w s' st ⟨H', o, hp', hw, h1, hsr⟩ => ⟨H', hp', ⟨o, hw, h1⟩, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu nnffParams _ rfl hlk)
          (nnff_spec ra C hok hc.nnff ctx ms om ctx.nP pp (by omega) hM hE.hN rfl (by omega) (by have := hE.hpl; omega) prog pg
            (by omega) (fun k hk => by have := (hpg.2.2 k hk).1; omega) us ds od (by omega) cv cl H12 hpH12
            ⟨hpp12, hpg12.1⟩ (blkAt_mono hod (hp.trans hHH12)) s12))
        (fun nf w s13 H13 hp13 ⟨onf, hwn, hnf⟩ => ?_)
      subst hwn
      have hp13' : H12 <+: H13 := hp13
      have hp7_13 : H7 <+: H13 := ((((hp8'.trans hp9').trans hp10').trans hp11').trans hp12').trans hp13'
      obtain ⟨⟨ok2, hk2a, hk2b⟩, ⟨oa2, ha2a, ha2b⟩, ⟨on2, hn2a, hn2b⟩⟩ := nsRep_mono hp7_13 hns2
      refine UD.specR_heapLoadI' (C := ctxH C H13) ncgNfs _ (ons7 + 2) _ hn2a (by decide)
        (by simp +decide [sev, Env.get_cons]; exact cellA_add16F C ons7) ?_
      obtain ⟨os2, hl2, hb2, hr2⟩ := hn2b
      refine specR_appendI hok hc.app H13 ncgNfs2 (vv ncgNfs) (vv ncgNnf) (os2.map (cellA C)) (cellA C onf) on2 hb2
        (by decide) (by simp +decide [sev, Env.get_cons]) (by simp +decide [sev, Env.get_cons]) (fun H14 on3 hp14 hb14 => ?_)
      have hnsP : PRep C H14 on3 (NfRep C) (ns2.ctorNfs.toList ++ [nf]) :=
        pRep_snoc os2 hl2 (fun i hi ho => nfRep_mono hp14 (hr2 i hi ho)) (nfRep_mono hp14 hnf) hb14
      refine UD.specR_heapLoadI' (C := ctxH C H14) ncgKy (vv ncgNs2) ons7 _ (get_prefix hk2a hp14) (by decide)
        (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
      refine UD.specR_heapLoadI' (C := ctxH C H14) ncgAct _ (ons7 + 1) _ (get_prefix ha2a hp14) (by decide)
        (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C ons7) ?_
      refine specR_alloc3I (ctxOK_H hok H14) ncgNs3 (vv ncgKy) (vv ncgAct) (vv ncgNfs2) (cellA C ok2) (cellA C oa2)
        (cellA C on3) (by decide) (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => by simp +decide [sev, Env.get_cons])
        (fun _ => by simp +decide [sev, Env.get_cons]) (fun H15 ws15 hp15 hws15 => ?_)
      obtain ⟨m0, m1, m2⟩ := img3_get H15 ws15 (cellA C ok2) (cellA C oa2) (cellA C on3) hws15
      have hp15' : H14 <+: _ := (hp15 : H14 <+: H15).trans (img3_prefix H15 ws15 (cellA C ok2) (cellA C oa2) (cellA C on3) hws15)
      have hns3 : NSRep C _ H15.length { ns2 with ctorNfs := ns2.ctorNfs.push nf } :=
        ⟨⟨ok2, m0, pRep_mono (hp14.trans hp15') (fun _ _ => nkRep_mono (hp14.trans hp15')) hk2b⟩,
          ⟨oa2, m1, pRep_mono (hp14.trans hp15') (fun _ _ => nkRep_mono (hp14.trans hp15')) ha2b⟩,
          ⟨on3, m2, by simpa using pRep_mono hp15' (fun _ _ => nfRep_mono hp15') hnsP⟩⟩
      have hks15 : BlkAt _ ok (ks.map kindW) := blkAt_mono hks (((hp7_13.trans hp14).trans hp15'))
      refine specR_alloc2I (ctxOK_H hok _) ncgOp (vv ncgKs) (vv ncgCl) (cellA C ok) (Enc.idxW cl) (by decide)
        (fun _ => (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv])) (fun _ => (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv])) (fun H16 ws16 hp16 hws16 => ?_)
      obtain ⟨k0, k1⟩ := img2_get H16 ws16 (cellA C ok) (Enc.idxW cl) hws16
      have hp16' : _ <+: _ := (hp16 : _ <+: H16).trans (img2_prefix H16 ws16 (cellA C ok) (Enc.idxW cl) hws16)
      have hH16 : H <+: _ := ((((hHH12.trans hp13').trans hp14).trans hp15').trans hp16')
      obtain ⟨os1, hl1, hb1, hr1⟩ := pRep_mono hH16 (fun _ _ => outRep_mono hH16) houts
      refine specR_appendI hok hc.app _ ncgOuts2 (vv ncgOuts) (vv ncgOp) (os1.map (cellA C)) (cellA C H16.length)
        oouts hb1 (by decide) (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]) (by simp +decide [sev, Env.get_cons] <;> rfl) (fun H17 oo2 hp17 hb17 => ?_)
      have hout2 : PRep C H17 oo2 (OutRep C) (outs ++ [(ks, cl)]) :=
        pRep_snoc os1 hl1 (fun i hi ho => outRep_mono hp17 (hr1 i hi ho))
          (outRep_mono hp17 ⟨⟨ok, k0, blkAt_mono hks15 hp16'⟩, k1⟩) hb17
      have hH17 : H <+: H17 := hH16.trans hp17
      refine specR_congr (m' := nestCtors mode C.fe ctx false n prog hi us ds names holes (cs.drop (j + 1))
        { ns2 with ctorNfs := ns2.ctorNfs.push nf } (outs ++ [(ks, cl)]) >>= fun r => pure r) (by simp only [bind_pure]) ?_
      refine specR_callNIH (C := ctxH C H17) ncgR fNcg ncgParams
        ([vv ncgCs, .op .add [vv ncgJ, .const 1], vv ncgNs3, vv ncgOuts2, vv ncgHi, vv ncgUs, vv ncgDs, vv ncgDh,
          vv ncgDn, vv ncgNmb, vv ncgPg, vv ncgFu, vv ncgRt] ++ cxArgs ncgMs ncgNp ncgLv ncgPp ncgSrt) (ncgBody C)
        ([cellA C ol, BitVec.ofNat 64 (j + 1), cellA C H15.length, cellA C oo2, BitVec.ofNat 64 hi, Enc.idxW us,
          cellA C od, cellA C pdh, BitVec.ofNat 64 ds.length, cellA C onm, cellA C pg, BitVec.ofNat 64 n, rtW false] ++
          cxW C om ctx pp)
        (by decide) rfl (by decide) hc.ncg
        ⟨(by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv] <;> rfl), by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]; exact e_succ j,
          by simp +decide [sev, Env.get_cons] <;> rfl, by simp +decide [sev, Env.get_cons] <;> rfl,
          (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv, rtW],
          (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), trivial⟩
        (PostNCG (ctxH C H17)) (fun r w _ H' => ∃ o oo on, w = cellA C o ∧ H'[o]? = some (cellA C oo) ∧
          PRep C H' oo (OutRep C) r.1 ∧ H'[o + 1]? = some (cellA C on) ∧ NSRep C H' on r.2)
        (fun r w s' st ⟨H', o, oo, on, hp', hw, h1, h2, h3, h4, hsr⟩ => ⟨H', hp', ⟨o, oo, on, hw, h1, h2, h3, h4⟩, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ncgParams _ rfl hlk)
          (ih (j + 1) { ns2 with ctorNfs := ns2.ctorNfs.push nf } H15.length (outs ++ [(ks, cl)]) oo2 H17 s13
            (by omega) (by omega) (hp.trans hH17) (nsRep_mono (hp16'.trans hp17) hns3) hout2))
        (fun r w s18 H18 hp18 ⟨o18, oo18, on18, hw18, h1, h2, h3, h4⟩ => ?_)
      subst hw18
      exact specR_returnI _ (cellA C o18) (by simp [sev, Env.get_cons])
        (fun t ht => ⟨H18, o18, oo18, on18, hH17.trans hp18, rfl, h1, h2, h3, h4, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    · -- the root frame: the constructor's own walk fuel
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv, rtW,
          Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
      simp only [↓reduceDIte, bind_assoc]
      refine specR_callNIH (C := ctxH C H5) ncgFu2 fWwf wwParams [vv ncgCr] wwBody [Enc.idxW cr] (by decide) rfl
        (by decide) hc.cc.ww ⟨(by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), trivial⟩
        (PostNB (ctxH C H5)) (fun r w _ _ => w = BitVec.ofNat 64 r ∧ r < 2 ^ 63)
        (fun r w s' st ⟨H', hp', hw, hr, hsr⟩ => ⟨H', hp', ⟨hw, hr⟩, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu wwParams _ rfl hlk) (ww_spec C hok hc.cc cr H5 hpH5 s5))
        (fun fu w s6 H6 hp6 ⟨hw, hfu⟩ => ?_)
      subst hw
      have hp6' : H5 <+: H6 := hp6
      have hpH6 : C.H <+: H6 := hpH5.trans hp6'
      have hp06 : H <+: H6 := hp05.trans hp6'
      have hfw := ConPanqueque.T.Decl.nd_lt_iff fu (2 ^ 58) (by omega) (by omega)
      by_cases hfu58 : fu < 2 ^ 58
      swap
      · unfold ncgAfter
        exact specR_ifI _ 1 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; omega)
          (fun _ => specR_hangI) (fun h => absurd h (by decide))
      have hnf := hnfg fu (fun _ => hfu58) (fun h => absurd h (by simp))
      unfold ncgAfter
      have hfwA := ConPanqueque.T.Decl.nd_lt_iff fu (2 ^ 58) (by omega) (by omega)
      refine specR_ifI _ 0 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; omega)
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_alloc1I (ctxOK_H hok H6) ncgK0 (.const 0) 0 (by decide) (fun _ => rfl) (fun Ha wsa hpa hwsa => ?_)
      have ga : ((Ha ++ wsa).set Ha.length 0)[Ha.length]? = some 0 := by simp [List.getElem?_set, hwsa]
      have hpa' : H6 <+: _ := (hpa : H6 <+: Ha).trans (img1_prefix Ha wsa 0 hwsa)
      refine specR_alloc1I (ctxOK_H hok _) ncgN0 (.const 0) 0 (by decide) (fun _ => rfl) (fun Hb wsb hpb hwsb => ?_)
      have gb : ((Hb ++ wsb).set Hb.length 0)[Hb.length]? = some 0 := by simp [List.getElem?_set, hwsb]
      have hpb' : _ <+: _ := (hpb : _ <+: Hb).trans (img1_prefix Hb wsb 0 hwsb)
      have hpH67 : H6 <+: ((Hb ++ wsb).set Hb.length 0) := hpa'.trans hpb'
      have hpH7 : C.H <+: ((Hb ++ wsb).set Hb.length 0) := hpH6.trans hpH67
      have hp07 : H <+: ((Hb ++ wsb).set Hb.length 0) := hp06.trans hpH67
      have hk0 : BlkAt ((Hb ++ wsb).set Hb.length 0) Ha.length (([] : List NestFieldKind).map kindW) :=
        ⟨by have := get_prefix ga hpb'; simpa using this, fun i hi => by simp at hi⟩
      have hn0 : BlkAt ((Hb ++ wsb).set Hb.length 0) Hb.length (([] : List EIdx).map Enc.idxW) :=
        ⟨by simpa using gb, fun i hi => by simp at hi⟩
      refine specR_callNIH (C := ctxH C _) ncgR3 fNfg nfgParams
        ([vv ncgFu2, vv ncgHi, vv ncgNF, .const 0, vv ncgCr, vv ncgK0, vv ncgN0, vv ncgPg, vv ncgNs] ++
          cxArgs ncgMs ncgNp ncgLv ncgPp ncgSrt) (nfgBody C)
        ([BitVec.ofNat 64 fu, BitVec.ofNat 64 hi, BitVec.ofNat 64 nF, BitVec.ofNat 64 0, Enc.idxW cr,
          cellA C Ha.length, cellA C Hb.length, cellA C pg, cellA C ons] ++ cxW C om ctx pp)
        (by decide) rfl (by decide) hc.nfg
        ⟨by simp +decide [sev, Env.get_cons], (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), rfl, (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), trivial⟩
        (PostNFG (ctxH C _)) (fun r w _ H' => ∃ o ok on ons, w = cellA C o ∧ H'[o]? = some (cellA C ok) ∧
          BlkAt H' ok (r.1.map kindW) ∧ H'[o + 1]? = some (cellA C on) ∧ BlkAt H' on (r.2.1.map Enc.idxW) ∧
          H'[o + 2]? = some (Enc.idxW r.2.2.1) ∧ H'[o + 3]? = some (cellA C ons) ∧ NSRep C H' ons r.2.2.2)
        (fun r w s' st ⟨H', o, ok, on, ons, hp', hw, h1, h2, h3, h4, h5, h6, h7, hsr⟩ =>
          ⟨H', hp', ⟨o, ok, on, ons, hw, h1, h2, h3, h4, h5, h6, h7⟩, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu nfgParams _ rfl hlk)
          (hnf prog pg ns ons hi nF 0 cr [] [] Ha.length Hb.length _ s6 hpH7
            (progOK_mono (hp.trans hp07) hpg) (nsRep_mono hp07 hns) hk0 hn0 (by omega) (by omega)))
        (fun r w s7 H7 hp7 ⟨o7, ok, on, ons7, hw7, h70, hks, h71, hnds, h72, h73, hns2⟩ => ?_)
      subst hw7
      obtain ⟨ks, nds, cur, ns2⟩ := r
      simp only at hks hnds h72 h73 hns2
      have hp7' : _ <+: H7 := hp7
      have hpH7' : C.H <+: H7 := hpH7.trans hp7'
      have hp7H : H <+: H7 := hp07.trans hp7'
      simp only
      refine UD.specR_heapLoadI' (C := ctxH C H7) ncgKs (vv ncgR3) o7 _ h70 (by decide) (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
      refine UD.specR_heapLoadI' (C := ctxH C H7) ncgNds _ (o7 + 1) _ h71 (by decide)
        (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C o7) ?_
      refine UD.specR_heapLoadI' (C := ctxH C H7) ncgCur _ (o7 + 2) _ h72 (by decide)
        (by simp +decide [sev, Env.get_cons]; exact cellA_add16F C o7) ?_
      refine UD.specR_heapLoadI' (C := ctxH C H7) ncgNs2 _ (o7 + 3) _ h73 (by decide)
        (by simp +decide [sev, Env.get_cons]; exact cellA_add24F C o7) ?_
      refine specR_atEntry fun t7 ht7 => ?_
      have hndl := Big.blk_small0 (ctxOK_H hok H7) ht7.sr hnds
      have hksl := Big.blk_small0 (ctxOK_H hok H7) ht7.sr hks
      simp only [List.length_map] at hndl hksl
      unfold closeTelescope
      refine specR_callNIH (C := ctxH C H7) ncgCl fCtg ctgParams [vv ncgHi, .const 0, vv ncgNds, .const 0, vv ncgCur] ctgBody
        [BitVec.ofNat 64 hi, BitVec.ofNat 64 0, cellA C on, BitVec.ofNat 64 0, Enc.idxW cur] (by decide) rfl
        (by decide) hc.ctg.self
        ⟨(by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), rfl, by simp +decide [sev, Env.get_cons] <;> rfl, rfl, by simp +decide [sev, Env.get_cons], trivial⟩
        (PostK (ctxH C H7)) (fun r w _ _ => w = Enc.idxW r) (fun r w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ctgParams _ rfl hlk)
          (ctg_spec ra C hok hc.ctg hi (by omega) nds on hndl cur _ 0 0 H7 s7 rfl (by omega) (by omega)
            hpH7' hnds))
        (fun cl w s8 H8 hp8 hw => ?_)
      subst hw
      have hp8' : H7 <+: H8 := hp8
      have hpH8 : C.H <+: H8 := hpH7'.trans hp8'
      have hrg : (List.range nF).anyM (fun i => if (ks[i]?.map (· == NestFieldKind.ordinary)).getD true then pure false
          else structUsedLater cl 0 i) = (List.range' 0 (nF - 0)).anyM (u4G ks cl) := by
        simp [List.range_eq_range']; rfl
      rw [hrg]
      refine specR_callNIH (C := ctxH C H8) ncgU4 fU4 u4Params [vv ncgKs, .const 0, vv ncgNF, vv ncgCl] u4Body
        [cellA C ok, BitVec.ofNat 64 0, BitVec.ofNat 64 nF, Enc.idxW cl] (by decide) rfl (by decide) hc.cc.u4
        ⟨by simp +decide [sev, Env.get_cons] <;> rfl, rfl, (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), by simp [sev, Env.get_cons], trivial⟩
        (PostB (ctxH C H8)) (fun a w _ _ => w = boolW a) (fun a w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu u4Params _ rfl hlk)
          (u4_spec C hok hc.cc ks cl nF ok (by omega) (by omega) _ 0 H8 s8 rfl (by omega) hpH8 (blkAt_mono hks hp8')))
        (fun u4 w s9 H9 hp9 hw => ?_)
      subst hw
      have hp9' : H8 <+: H9 := hp9
      have hpH9 : C.H <+: H9 := hpH8.trans hp9'
      cases u4
      swap
      · exact specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h)
          (fun _ => specR_hangI)
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold ncgTail
      simp only [bind_assoc, hE.hN]
      refine specR_callNIH (C := ctxH C H9) ncgRh fNrh nrhParams [vv ncgCur] nrhBody [Enc.idxW cur] (by decide) rfl
        (by decide) hc.cc.nrh ⟨(by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), trivial⟩
        (PostB (ctxH C H9)) (fun a w _ _ => w = boolW a) (fun a w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu nrhParams _ rfl hlk) (nrh_spec C hc.cc cur H9 s9))
        (fun rh w s10 H10 hp10 hw => ?_)
      subst hw
      have hp10' : H9 <+: H10 := hp10
      have hpH10 : C.H <+: H10 := hpH9.trans hp10'
      cases rh
      · exact specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => specR_hangI)
          (fun h => absurd h (by decide))
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
      simp only [↓reduceIte, bind_assoc]
      refine specR_callNIH (C := ctxH C H10) ncgG ExG.fGaa [pFu, pH] [.const (BitVec.ofNat 64 coreWalkFuel), vv ncgCur]
        (ExG.gaaBody C) [BitVec.ofNat 64 coreWalkFuel, Enc.idxW cur] (by decide) rfl (by decide) hc.gaa
        ⟨rfl, (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), trivial⟩
        (PostA (ctxH C H10)) (fun a w _ H' => ∃ o3, w = cellA C o3 ∧ BlkAt H' o3 (a.map Enc.idxW))
        (fun a w s' st ⟨H', o3, hp, hw, hb, hsr⟩ => ⟨H', hp, ⟨o3, hw, hb⟩, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [pFu, pH] _ rfl hlk)
          (ExG.gaa_spec (ctxH C H10) (ctxOK_H hok H10) hc.gaa coreWalkFuel CV.coreWalkFuel_lt H10 cur s10))
        (fun args wg s11 H11 hp11 ⟨oa, hwg, hba⟩ => ?_)
      subst hwg
      have hp11' : H10 <+: H11 := hp11
      have hpH11 : C.H <+: H11 := hpH10.trans hp11'
      refine specR_atEntry fun t11 ht11 => ?_
      have hargl := Big.blk_small0 (ctxOK_H hok H11) ht11.sr hba
      simp only [List.length_map] at hargl
      refine specR_callNIH (C := ctxH C H11) ncgOcc fAnyNoc ayParams [vv ncgG, .const 0, vv ncgMs, vv ncgNp, vv ncgHi]
        ayBody [cellA C oa, BitVec.ofNat 64 0, cellA C om, BitVec.ofNat 64 ctx.nP, BitVec.ofNat 64 hi]
        (by decide) rfl (by decide) hc.nt.any
        ⟨by simp +decide [sev, Env.get_cons] <;> rfl, rfl, (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), trivial⟩
        (PostB (ctxH C H11)) (fun a w _ _ => w = boolW a) (fun a w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ayParams _ rfl hlk)
          (ay_spec C hok hc.nt ms om hM (by omega) ctx.nP hi (by omega) (by omega) args oa hargl _ 0 H11 s11
            rfl (by omega) hpH11 hba))
        (fun occ w s12 H12 hp12 hw => ?_)
      subst hw
      have hp12' : H11 <+: H12 := hp12
      have hpH12 : C.H <+: H12 := hpH11.trans hp12'
      try simp only [List.drop_zero]
      cases occ
      swap
      · exact specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => specR_hangI)
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
      simp only [Bool.not_false, pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hHH12 : H <+: H12 := ((((hp7H.trans hp8').trans hp9').trans hp10').trans hp11').trans hp12'
      refine UD.specR_heapLoadI' (C := ctxH C H12) ncgNm (vv ncgQ) oc _ (get_prefix hcn (hp.trans hHH12)) (by decide)
        (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
      have hpg12 := progOK_mono (hp.trans hHH12) hpg
      have hpgl : H12[pg]? = some (BitVec.ofNat 64 prog.length) := by
        obtain ⟨os, hl, hb, -⟩ := hpg12.1; simpa [hl] using hb.1
      refine UD.specR_heapLoadI' (C := ctxH C H12) ncgLpg (vv ncgPg) pg _ hpgl (by decide) (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv] <;> rfl) ?_
      have hpp12 : BlkAt H12 pp (ctx.params.map Enc.idxW) := blkAt_mono hE.hpp hpH12
      refine specR_callNIH (C := ctxH C H12) ncgNnf fNnff nnffParams
        [vv ncgNm, vv ncgUs, vv ncgDs, vv ncgCl, vv ncgMs, vv ncgNp, vv ncgPp, vv ncgPg, vv ncgLpg, vv ncgLv] (nnffBody C)
        [Enc.idxW cv.name, Enc.idxW us, cellA C od, Enc.idxW cl, cellA C om, BitVec.ofNat 64 ctx.nP, cellA C pp,
          cellA C pg, BitVec.ofNat 64 prog.length, Enc.idxW ctx.lvls]
        (by decide) rfl (by decide) hc.nnff.self
        ⟨by simp +decide [sev, Env.get_cons], (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv] <;> rfl), by simp +decide [sev, Env.get_cons], (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv] <;> rfl),
          by simp +decide [sev, Env.get_cons], (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), trivial⟩
        (PostNNFF (ctxH C H12)) (fun nf w _ H' => ∃ o, w = cellA C o ∧ NfRep C H' o nf)
        (fun nf w s' st ⟨H', o, hp', hw, h1, hsr⟩ => ⟨H', hp', ⟨o, hw, h1⟩, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu nnffParams _ rfl hlk)
          (nnff_spec ra C hok hc.nnff ctx ms om ctx.nP pp (by omega) hM hE.hN rfl (by omega) (by have := hE.hpl; omega) prog pg
            (by omega) (fun k hk => by have := (hpg.2.2 k hk).1; omega) us ds od (by omega) cv cl H12 hpH12
            ⟨hpp12, hpg12.1⟩ (blkAt_mono hod (hp.trans hHH12)) s12))
        (fun nf w s13 H13 hp13 ⟨onf, hwn, hnf⟩ => ?_)
      subst hwn
      have hp13' : H12 <+: H13 := hp13
      have hp7_13 : H7 <+: H13 := ((((hp8'.trans hp9').trans hp10').trans hp11').trans hp12').trans hp13'
      obtain ⟨⟨ok2, hk2a, hk2b⟩, ⟨oa2, ha2a, ha2b⟩, ⟨on2, hn2a, hn2b⟩⟩ := nsRep_mono hp7_13 hns2
      refine UD.specR_heapLoadI' (C := ctxH C H13) ncgNfs _ (ons7 + 2) _ hn2a (by decide)
        (by simp +decide [sev, Env.get_cons]; exact cellA_add16F C ons7) ?_
      obtain ⟨os2, hl2, hb2, hr2⟩ := hn2b
      refine specR_appendI hok hc.app H13 ncgNfs2 (vv ncgNfs) (vv ncgNnf) (os2.map (cellA C)) (cellA C onf) on2 hb2
        (by decide) (by simp +decide [sev, Env.get_cons]) (by simp +decide [sev, Env.get_cons]) (fun H14 on3 hp14 hb14 => ?_)
      have hnsP : PRep C H14 on3 (NfRep C) (ns2.ctorNfs.toList ++ [nf]) :=
        pRep_snoc os2 hl2 (fun i hi ho => nfRep_mono hp14 (hr2 i hi ho)) (nfRep_mono hp14 hnf) hb14
      refine UD.specR_heapLoadI' (C := ctxH C H14) ncgKy (vv ncgNs2) ons7 _ (get_prefix hk2a hp14) (by decide)
        (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
      refine UD.specR_heapLoadI' (C := ctxH C H14) ncgAct _ (ons7 + 1) _ (get_prefix ha2a hp14) (by decide)
        (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C ons7) ?_
      refine specR_alloc3I (ctxOK_H hok H14) ncgNs3 (vv ncgKy) (vv ncgAct) (vv ncgNfs2) (cellA C ok2) (cellA C oa2)
        (cellA C on3) (by decide) (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => by simp +decide [sev, Env.get_cons])
        (fun _ => by simp +decide [sev, Env.get_cons]) (fun H15 ws15 hp15 hws15 => ?_)
      obtain ⟨m0, m1, m2⟩ := img3_get H15 ws15 (cellA C ok2) (cellA C oa2) (cellA C on3) hws15
      have hp15' : H14 <+: _ := (hp15 : H14 <+: H15).trans (img3_prefix H15 ws15 (cellA C ok2) (cellA C oa2) (cellA C on3) hws15)
      have hns3 : NSRep C _ H15.length { ns2 with ctorNfs := ns2.ctorNfs.push nf } :=
        ⟨⟨ok2, m0, pRep_mono (hp14.trans hp15') (fun _ _ => nkRep_mono (hp14.trans hp15')) hk2b⟩,
          ⟨oa2, m1, pRep_mono (hp14.trans hp15') (fun _ _ => nkRep_mono (hp14.trans hp15')) ha2b⟩,
          ⟨on3, m2, by simpa using pRep_mono hp15' (fun _ _ => nfRep_mono hp15') hnsP⟩⟩
      have hks15 : BlkAt _ ok (ks.map kindW) := blkAt_mono hks (((hp7_13.trans hp14).trans hp15'))
      refine specR_alloc2I (ctxOK_H hok _) ncgOp (vv ncgKs) (vv ncgCl) (cellA C ok) (Enc.idxW cl) (by decide)
        (fun _ => (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv])) (fun _ => (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv])) (fun H16 ws16 hp16 hws16 => ?_)
      obtain ⟨k0, k1⟩ := img2_get H16 ws16 (cellA C ok) (Enc.idxW cl) hws16
      have hp16' : _ <+: _ := (hp16 : _ <+: H16).trans (img2_prefix H16 ws16 (cellA C ok) (Enc.idxW cl) hws16)
      have hH16 : H <+: _ := ((((hHH12.trans hp13').trans hp14).trans hp15').trans hp16')
      obtain ⟨os1, hl1, hb1, hr1⟩ := pRep_mono hH16 (fun _ _ => outRep_mono hH16) houts
      refine specR_appendI hok hc.app _ ncgOuts2 (vv ncgOuts) (vv ncgOp) (os1.map (cellA C)) (cellA C H16.length)
        oouts hb1 (by decide) (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]) (by simp +decide [sev, Env.get_cons] <;> rfl) (fun H17 oo2 hp17 hb17 => ?_)
      have hout2 : PRep C H17 oo2 (OutRep C) (outs ++ [(ks, cl)]) :=
        pRep_snoc os1 hl1 (fun i hi ho => outRep_mono hp17 (hr1 i hi ho))
          (outRep_mono hp17 ⟨⟨ok, k0, blkAt_mono hks15 hp16'⟩, k1⟩) hb17
      have hH17 : H <+: H17 := hH16.trans hp17
      refine specR_congr (m' := nestCtors mode C.fe ctx true n prog hi us ds names holes (cs.drop (j + 1))
        { ns2 with ctorNfs := ns2.ctorNfs.push nf } (outs ++ [(ks, cl)]) >>= fun r => pure r) (by simp only [bind_pure]) ?_
      refine specR_callNIH (C := ctxH C H17) ncgR fNcg ncgParams
        ([vv ncgCs, .op .add [vv ncgJ, .const 1], vv ncgNs3, vv ncgOuts2, vv ncgHi, vv ncgUs, vv ncgDs, vv ncgDh,
          vv ncgDn, vv ncgNmb, vv ncgPg, vv ncgFu, vv ncgRt] ++ cxArgs ncgMs ncgNp ncgLv ncgPp ncgSrt) (ncgBody C)
        ([cellA C ol, BitVec.ofNat 64 (j + 1), cellA C H15.length, cellA C oo2, BitVec.ofNat 64 hi, Enc.idxW us,
          cellA C od, cellA C pdh, BitVec.ofNat 64 ds.length, cellA C onm, cellA C pg, BitVec.ofNat 64 n, rtW true] ++
          cxW C om ctx pp)
        (by decide) rfl (by decide) hc.ncg
        ⟨(by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv] <;> rfl), by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]; exact e_succ j,
          by simp +decide [sev, Env.get_cons] <;> rfl, by simp +decide [sev, Env.get_cons] <;> rfl,
          (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv, rtW],
          (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, ncgParams, cxW, ctxEnv]), trivial⟩
        (PostNCG (ctxH C H17)) (fun r w _ H' => ∃ o oo on, w = cellA C o ∧ H'[o]? = some (cellA C oo) ∧
          PRep C H' oo (OutRep C) r.1 ∧ H'[o + 1]? = some (cellA C on) ∧ NSRep C H' on r.2)
        (fun r w s' st ⟨H', o, oo, on, hp', hw, h1, h2, h3, h4, hsr⟩ => ⟨H', hp', ⟨o, oo, on, hw, h1, h2, h3, h4⟩, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ncgParams _ rfl hlk)
          (ih (j + 1) { ns2 with ctorNfs := ns2.ctorNfs.push nf } H15.length (outs ++ [(ks, cl)]) oo2 H17 s13
            (by omega) (by omega) (hp.trans hH17) (nsRep_mono (hp16'.trans hp17) hns3) hout2))
        (fun r w s18 H18 hp18 ⟨o18, oo18, on18, hw18, h1, h2, h3, h4⟩ => ?_)
      subst hw18
      exact specR_returnI _ (cellA C o18) (by simp [sev, Env.get_cons])
        (fun t ht => ⟨H18, o18, oo18, on18, hH17.trans hp18, rfl, h1, h2, h3, h4, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

/-- **`nestCtorsF`** at a container frame, from `nestFieldsF` at the same fuel. -/
theorem ncg_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (C : Ctx) (hok : CtxOK C)
    (hs : C.side = false) (hk : KCodes C Comp.kBodies) (hac : Comp.AllCodes mode C) (hc : NFRCodes C)
    (ms : List MemberShape) (om : Nat) (ctx : NestCtx) (pp : Nat) (hE : NEnv C ms om ctx pp) (n : Nat)
    (hnf : NFGSpec (σ := σ) mode C om ctx pp n) : NCGSpec (σ := σ) mode C om ctx pp n := by
  intro prog pg ns ons outs oouts hi us ds holes od pdh names onm cs ol j H s hp hus hpg hns houts hod hdh hdl hnm hnml
    hcs hcsl hcv hj hhi hn
  have h := ncg_gen (σ := σ) ra mode C hok hs hk hac hc ms om ctx pp hE false n (fun m _ h => by rw [h rfl]; exact hnf)
    (fun _ => hn) prog pg hi us hus ds holes od pdh names onm cs ol H hp hpg hod hdh hdl hnm hnml hcs hcsl hcv hhi
    (cs.length - j) j ns ons outs oouts H s rfl hj (List.prefix_refl _) hns houts
  exact h


end

end ConPanqueque.T.Ind
