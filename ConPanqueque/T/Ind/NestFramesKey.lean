import ConPanqueque.T.Ind.NestFramesNew

/-!
# Nested positivity through container frames: `nestContKeyF`

From `nestContNewF` at the same fuel and context.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

section
variable {σ : Type}

theorem nck_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ nckLocals → (ctxEnv C ++ nckParams.zip vals).get x = none :=
  Knot.params_none C nckLocals nckParams vals (by decide) (by decide)

set_option maxHeartbeats 32000000 in
/-- **`nestContKeyF`** at fuel `n`, from `nestContNewF` at `n`. -/
theorem nck_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (C : Ctx)
    (ms : List MemberShape) (om : Nat) (ctx : NestCtx) (pp : Nat) (hG : NGood σ mode C ms om ctx pp) (n : Nat)
    (hncn : NCNSpec (σ := σ) mode C om ctx pp n) : NCKSpec (σ := σ) mode C om ctx pp n := by
  intro prog pg ns ons kb c us ds od nPc cty H s hp hus hpg hns hod hdl hnPc hkb hn58
  have hok := hG.hok
  have hc := hG.hc
  have hE := hG.hE
  have hml := hE.hml
  have hnP := hE.hnP
  refine specR_prologue (postKNS_locals _) (nck_none _ _) ?_
  rw [nestContKey]
  simp only []
  obtain ⟨⟨ok, hk0, hkr⟩, ⟨oa, ha0, har⟩, ⟨on, hn0, hnr⟩⟩ := hns
  have hns' : NSRep C H ons ns := ⟨⟨ok, hk0, hkr⟩, ⟨oa, ha0, har⟩, ⟨on, hn0, hnr⟩⟩
  refine UD.specR_heapLoadI' (C := ctxH C H) nckAct _ (ons + 1) _ ha0 (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv]; exact cellA_add8 C ons) ?_
  obtain ⟨osa, hla, hba, hra⟩ := har
  refine UD.specR_heapLoadI' (C := ctxH C H) nckLa (vv nckAct) oa _
    (show H[oa]? = some (BitVec.ofNat 64 ns.active.length) by simpa [hla] using hba.1) (by decide)
    (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
  refine specR_pureBind ((ns.active.drop 0).contains ⟨c, us, ds⟩) ?_
  refine specR_callNIH (C := ctxH C H) nckM fKeyMem kmParams [vv nckAct, .const 0, vv nckLa, vv nckN, vv nckUs, vv nckDs]
    kmBody [cellA C oa, BitVec.ofNat 64 0, BitVec.ofNat 64 ns.active.length, Enc.idxW c, Enc.idxW us, cellA C od]
    (by decide) rfl (by decide) hc.km.km
    ⟨by simp +decide [sev, Env.get_cons] <;> rfl, rfl, by simp +decide [sev, Env.get_cons], (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv] <;> rfl), trivial⟩
    (fun r w s' st => (pure ((ns.active.drop 0).contains ⟨c, us, ds⟩) : AM Bool) s = .ok (r, s') ∧
      PostB (ctxH C H) r w s' st)
    (fun r w s' _ => (pure ((ns.active.drop 0).contains ⟨c, us, ds⟩) : AM Bool) s = .ok (r, s') ∧ w = boolW r)
    (fun r w s' st ⟨hrun, H', hp', hw, hsr⟩ => ⟨H', hp', ⟨hrun, hw⟩, hsr⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu kmParams _ rfl hlk)
      (km_spec (σ := σ) C hok hc.km ns.active c us ds oa od H ⟨osa, hla, hba, hra⟩ hod _ 0 H s rfl (by omega)
        (List.prefix_refl _))))
    (fun m wm s1 H1 hp1 ⟨hrun1, hwm⟩ => ?_)
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, List.drop_zero] at hrun1
  obtain ⟨hm, hs1⟩ := hrun1
  subst hs1
  rw [hm]
  subst hwm
  have hp1' : H <+: H1 := hp1
  cases m
  swap
  · refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun h => absurd rfl h) (fun _ => ?_)
    simp only [ite_true, pure_bind]
    exact specR_hangI
  refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
    (fun _ => ?_) (fun h => absurd h (by decide))
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  refine UD.specR_heapLoadI' (C := ctxH C H1) nckDl (vv nckDs) od _
    (show H1[od]? = some (BitVec.ofNat 64 ds.length) by simpa using (blkAt_mono hod hp1').1) (by decide) (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv] <;> rfl) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H1) nckLm (vv nckMs) om _ (get_prefix hE.hM.1 (hp.trans hp1')) (by decide) (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv] <;> rfl) ?_
  refine specR_assignI nckHi0 _ (BitVec.ofNat 64 (ctx.hiAt 0)) (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv, NestCtx.hiAt, hE.hN]; rw [BitVec.ofNat_add_ofNat]) ?_
  have hhi0 : ctx.hiAt 0 < 2 ^ 58 := by simp only [NestCtx.hiAt, hE.hN, List.length_map]; omega
  refine specR_callNIH (C := ctxH C H1) nckCl fFvClosedAll fclParams [vv nckDs, .const 0, vv nckDl, vv nckHi0] fclBody
    [cellA C od, BitVec.ofNat 64 0, BitVec.ofNat 64 ds.length, BitVec.ofNat 64 (ctx.hiAt 0)] (by decide) rfl
    (by decide) hc.fcl ⟨(by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv] <;> rfl), rfl, by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], trivial⟩
    (PostB (ctxH C H1)) (fun b w _ _ => w = boolW b) (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu fclParams _ rfl hlk) (by
      have h := fcl_spec (σ := σ) C hok hc.fcl hc.cF hc.fvb ds od (ctx.hiAt 0) (by omega) H1 (blkAt_mono hod hp1') _ 0 s
        rfl (by omega)
      simp only [List.drop_zero] at h; exact h))
    (fun cl wc s2 H2 hp2 hwc => ?_)
  subst hwc
  have hp2' : H1 <+: H2 := hp2
  have hpH2 : H <+: H2 := hp1'.trans hp2'
  cases cl
  · refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    unfold nckNew
    refine specR_congr (m' := nestContNew mode C.fe ctx n prog kb c us ds nPc cty ns >>= fun r => pure r)
      (by simp only [bind_pure]) ?_
    refine specR_callNIH (C := ctxH C H2) nckR fNcn ncnParams
      ([vv nckFu, vv nckKb, vv nckN, vv nckUs, vv nckDs, vv nckNpc, vv nckCty, vv nckPg, vv nckNs] ++
        cxArgs nckMs nckNp nckLv nckPp nckSrt nckBd) (ncnBody C)
      ([BitVec.ofNat 64 n, BitVec.ofNat 64 kb, Enc.idxW c, Enc.idxW us, cellA C od, BitVec.ofNat 64 nPc,
        Enc.idxW cty, cellA C pg, cellA C ons] ++ cxW C om ctx pp) (by decide) rfl (by decide) hc.ncn
      ⟨(by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv]), trivial⟩
      (PostKNS (ctxH C H2)) (fun r w _ H' => ∃ o on, w = cellA C o ∧ H'[o]? = some (kindW r.1) ∧
        H'[o + 1]? = some (cellA C on) ∧ NSRep C H' on r.2)
      (fun r w s' st ⟨H', o, on, hp', hw, h1, h2, h3, hsr⟩ => ⟨H', hp', ⟨o, on, hw, h1, h2, h3⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ncnParams _ rfl hlk)
        (hncn prog pg ns ons kb c us ds od nPc cty H2 s2 (hp.trans hpH2) hus (progOK_mono hpH2 hpg)
          (nsRep_mono hpH2 hns') (blkAt_mono hod hpH2) hdl hnPc hkb hn58))
      (fun r w s9 H9 hp9 ⟨o9, on9, hw9, h1, h2, h3⟩ => ?_)
    subst hw9
    exact specR_returnI _ _ (by simp [sev, Env.get_cons] <;> rfl) (fun t ht =>
      ⟨H9, o9, on9, hpH2.trans hp9, rfl, h1, h2, h3, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  · refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun h => absurd rfl h) (fun _ => ?_)
    simp only [Bool.true_and]
    obtain ⟨osk, hlk0, hbk, hrk⟩ := hkr
    refine UD.specR_heapLoadI' (C := ctxH C H2) nckKy (vv nckNs) ons _ (get_prefix hk0 hpH2) (by decide) (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv] <;> rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H2) nckLk (vv nckKy) ok _
      (show H2[ok]? = some (BitVec.ofNat 64 ns.keys.toList.length) by simpa [hlk0] using (blkAt_mono hbk hpH2).1)
      (by decide) (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
    refine specR_pureBind ((ns.keys.toList.drop 0).contains ⟨c, us, ds⟩) ?_
    refine specR_callNIH (C := ctxH C H2) nckM2 fKeyMem kmParams
      [vv nckKy, .const 0, vv nckLk, vv nckN, vv nckUs, vv nckDs]
      kmBody [cellA C ok, BitVec.ofNat 64 0, BitVec.ofNat 64 ns.keys.toList.length, Enc.idxW c, Enc.idxW us, cellA C od]
      (by decide) rfl (by decide) hc.km.km
      ⟨by simp +decide [sev, Env.get_cons] <;> rfl, rfl, by simp +decide [sev, Env.get_cons], (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv] <;> rfl), trivial⟩
      (fun r w s' st => (pure ((ns.keys.toList.drop 0).contains ⟨c, us, ds⟩) : AM Bool) s2 = .ok (r, s') ∧
        PostB (ctxH C H2) r w s' st)
      (fun r w s' _ => (pure ((ns.keys.toList.drop 0).contains ⟨c, us, ds⟩) : AM Bool) s2 = .ok (r, s') ∧ w = boolW r)
      (fun r w s' st ⟨hrun, H', hp', hw, hsr⟩ => ⟨H', hp', ⟨hrun, hw⟩, hsr⟩)
      (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu kmParams _ rfl hlk)
        (km_spec (σ := σ) C hok hc.km ns.keys.toList c us ds ok od H2
          (pRep_mono hpH2 (fun _ _ => nkRep_mono hpH2) ⟨osk, hlk0, hbk, hrk⟩) (blkAt_mono hod hpH2) _ 0 H2 s2 rfl
          (by omega) (List.prefix_refl _))))
      (fun m2 wm2 s3 H3 hp3 ⟨hrun3, hwm2⟩ => ?_)
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, List.drop_zero] at hrun3
    obtain ⟨hm2, hs3⟩ := hrun3
    subst hs3
    subst hwm2
    have hp3' : H2 <+: H3 := hp3
    have hpH3 : H <+: H3 := hpH2.trans hp3'
    rw [show ns.keys.contains ⟨c, us, ds⟩ = ns.keys.toList.contains ⟨c, us, ds⟩ by rw [Array.contains_toList], hm2]
    cases m2
    · refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      simp only [Bool.false_eq_true, ite_false]
      unfold nckNew
      refine specR_congr (m' := nestContNew mode C.fe ctx n prog kb c us ds nPc cty ns >>= fun r => pure r)
        (by simp only [bind_pure]) ?_
      refine specR_callNIH (C := ctxH C H3) nckR fNcn ncnParams
        ([vv nckFu, vv nckKb, vv nckN, vv nckUs, vv nckDs, vv nckNpc, vv nckCty, vv nckPg, vv nckNs] ++
          cxArgs nckMs nckNp nckLv nckPp nckSrt nckBd) (ncnBody C)
        ([BitVec.ofNat 64 n, BitVec.ofNat 64 kb, Enc.idxW c, Enc.idxW us, cellA C od, BitVec.ofNat 64 nPc,
          Enc.idxW cty, cellA C pg, cellA C ons] ++ cxW C om ctx pp) (by decide) rfl (by decide) hc.ncn
        ⟨(by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv]), trivial⟩
        (PostKNS (ctxH C H3)) (fun r w _ H' => ∃ o on, w = cellA C o ∧ H'[o]? = some (kindW r.1) ∧
          H'[o + 1]? = some (cellA C on) ∧ NSRep C H' on r.2)
        (fun r w s' st ⟨H', o, on, hp', hw, h1, h2, h3, hsr⟩ => ⟨H', hp', ⟨o, on, hw, h1, h2, h3⟩, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ncnParams _ rfl hlk)
          (hncn prog pg ns ons kb c us ds od nPc cty H3 s2 (hp.trans hpH3) hus (progOK_mono hpH3 hpg)
            (nsRep_mono hpH3 hns') (blkAt_mono hod hpH3) hdl hnPc hkb hn58))
        (fun r w s9 H9 hp9 ⟨o9, on9, hw9, h1, h2, h3⟩ => ?_)
      subst hw9
      exact specR_returnI _ _ (by simp [sev, Env.get_cons] <;> rfl) (fun t ht =>
        ⟨H9, o9, on9, hpH3.trans hp9, rfl, h1, h2, h3, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    · refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      simp only [ite_true]
      unfold nckRet
      by_cases hkb0 : kb = 0
      · subst hkb0
        refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv,
            Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
        refine specR_alloc2I (ctxOK_H hok H3) nckR (.const 7) (vv nckNs) 7 (cellA C ons) (by decide)
          (fun _ => rfl) (fun _ => (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv])) (fun H4 ws4 hp4 hws4 => ?_)
        obtain ⟨f0, f1⟩ := img2_get H4 ws4 7 (cellA C ons) hws4
        have hp4' : H3 <+: _ := (hp4 : H3 <+: H4).trans (img2_prefix H4 ws4 7 (cellA C ons) hws4)
        exact specR_returnI _ _ (by simp [sev, Env.get_cons]; rfl) (fun t ht =>
          ⟨_, H4.length, ons, hpH3.trans hp4', rfl, by simpa [kindW] using f0, f1, nsRep_mono (hpH3.trans hp4') hns',
            sr_of_eq ht.sr rfl rfl rfl rfl⟩)
      · have hkbw : BitVec.ofNat 64 kb ≠ 0#64 := by intro e; have := congrArg BitVec.toNat e; simp at this; omega
        refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv,
            Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hkbw]) (fun h => absurd rfl h) (fun _ => ?_)
        refine specR_alloc2I (ctxOK_H hok H3) nckR (.const 11) (vv nckNs) 11 (cellA C ons) (by decide)
          (fun _ => rfl) (fun _ => (by simp +decide [sev, Env.get_cons, Env.get, nckParams, cxW, ctxEnv])) (fun H4 ws4 hp4 hws4 => ?_)
        obtain ⟨f0, f1⟩ := img2_get H4 ws4 11 (cellA C ons) hws4
        have hp4' : H3 <+: _ := (hp4 : H3 <+: H4).trans (img2_prefix H4 ws4 11 (cellA C ons) hws4)
        exact specR_returnI _ _ (by simp [sev, Env.get_cons]; rfl) (fun t ht =>
          ⟨_, H4.length, ons, hpH3.trans hp4', rfl, by
            have hb : (kb != 0) = true := by simpa using hkb0
            rw [hb]; exact f0, f1, nsRep_mono (hpH3.trans hp4') hns', sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Ind
