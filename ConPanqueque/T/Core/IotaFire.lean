import ConPanqueque.T.Core.RuleBody
import ConPanqueque.T.Core.DropArgs
import ConPanqueque.T.Ex.Small
import ConPanqueque.T.CtxTr
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# `iotaFire`: the reduct of a certified ι step

The spine node without the arguments past the recursor's prefix (`dropArgs`). When it is closed, the rule body with
that prefix folded (`ruleBodyAt`) is substituted once with the node first (`iotaValsAt`); otherwise the plain body
(`ruleRaw`) with the plain values (`iotaVals`).
-/

namespace ConPanqueque.T.WC

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.Str
open ConPanqueque.V.Enc

def fiT := ofString "fit"
def fiD := ofString "fid"
def fiP := ofString "fip"
def fiB := ofString "fib"

def fiLocals : List MlS := [ioMl, ioT1, ioP, ioT2, ioQq, fiT, fiD, fiP, fiB, ioBd, ioV, ioVl, ioX]

def fiTail : ProgHOL 64 :=
  .seq (.assign .local ioVl (.load .one (vv ioV)))
  (.seq (.call (some (some (.local, ioX), none)) ExQ.fIrr
    [vv ioV, .const 0, vv ioVl, .const (BitVec.ofNat 64 coreWalkFuel), vv ioBd, .const 0])
  (.return (vv ioX)))

def fiCore : ProgHOL 64 :=
  .seq (.assign .local ioMl (.load .one (vv ioMa)))
  (.seq (.assign .local ioT1 (.cmp .lower (vv ioRp) (vv iK)))
  (.seq (.assign .local ioP (.op .add [vv iK, .op .and [.op .sub [vv ioRp, vv iK], .op .sub [.const 0, vv ioT1]]]))
  (.seq (.assign .local ioT2 (.cmp .lower (vv ioNp) (vv ioMl)))
  (.seq (.assign .local ioQq (.op .add [vv ioMl, .op .and [.op .sub [vv ioNp, vv ioMl], .op .sub [.const 0, vv ioT2]]]))
  (.seq (.assign .local fiT (.cmp .lower (vv ioRp) (vv iN)))
  (.seq (.assign .local fiD (.op .and [.op .sub [vv iN, vv ioRp], .op .sub [.const 0, vv fiT]]))
  (.seq (.call (some (some (.local, fiP), none)) fDrp [vv fiD, vv iE])
  (.seq (.call (some (some (.local, fiB), none)) ExM.fLBB [.const (BitVec.ofNat 64 coreWalkFuel), .const 0, vv fiP])
  (.ite (vv fiB)
    (.seq (.call (some (some (.local, ioBd), none)) fRb
      [vv iC, vv ioRc, vv ioLp, vv ioRh, vv ioRp, vv ioNf, vv iU])
    (.seq (.call (some (some (.local, ioV), none)) fIva [vv fiP, vv iA, vv ioP, vv ioMa, vv ioQq]) fiTail))
    (.seq (.call (some (some (.local, ioBd), none)) fRr
      [.op .add [vv ioRp, vv ioNf], vv ioRh, vv ioLp, vv iU])
    (.seq (.call (some (some (.local, ioV), none)) fIv [vv iA, vv ioP, vv ioMa, vv ioQq]) fiTail)))))))))))

def fiBody : ProgHOL 64 := prologue fiLocals fiCore

/-- The code `iotaFire` calls (the two rule bodies are given by their specs). -/
structure FiCodes (C : Ctx) : Prop where
  da : C.code.lookup fDrp = some (drpParams.map (fun p => (p, ShapeHOL.one)), drpBody, .one)
  lbb : C.code.lookup ExM.fLBB = some ([pFu, ExM.pKb, pH].map (fun p => (p, ShapeHOL.one)), ExM.lbbBody, .one)
  cB : ExB.CodesB C (ExB.bodyB C)
  bvb : C.code.lookup ExB.fBvarB = some ([(pFu, .one), (pH, .one)], ExB.bvbBody C, .one)
  rb : C.code.lookup fRb = some (rbParams.map (fun p => (p, ShapeHOL.one)), rbBody C, .one)
  rr : C.code.lookup fRr = some (rrParams.map (fun p => (p, ShapeHOL.one)), rrBody C, .one)
  iv : C.code.lookup fIv = some (ivParams.map (fun p => (p, ShapeHOL.one)), ivBody C, .one)
  iva : C.code.lookup fIva = some (ivaParams.map (fun p => (p, ShapeHOL.one)), ivaBody C, .one)
  irr : C.code.lookup ExQ.fIrr = some (ExQ.irrParams.map (fun p => (p, ShapeHOL.one)), ExQ.irrBody C, .one)
  q : ExQ.CodesQ C

section
variable {σ : Type}

/-- `ne - rP`, truncated. -/
theorem sub_word (a b : Nat) (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (BitVec.ofNat 64 b - BitVec.ofNat 64 a) &&&
      (0#64 - if BitVec.ofNat 64 a < BitVec.ofNat 64 b then 1#64 else 0#64) = BitVec.ofNat 64 (b - a) := by
  have hlt := word_lt_iff a b (by unfold B; omega) (by unfold B; omega)
  by_cases h : a < b
  · rw [ite_eq_left (hlt.mpr h), show (0#64 : BitVec 64) - 1#64 = BitVec.allOnes 64 from by decide, BitVec.and_allOnes]
    exact w_sub _ _ (by omega) (by omega)
  · rw [ite_eq_right (fun x => h (hlt.mp x)), show (0#64 : BitVec 64) - 0#64 = 0#64 from by decide,
      BitVec.and_zero, show b - a = 0 by omega]

/-- One substitution of a value block into a body. -/
theorem fiTail_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hirr : C.code.lookup ExQ.fIrr = some (ExQ.irrParams.map (fun p => (p, ShapeHOL.one)), ExQ.irrBody C, .one))
    (hq : ExQ.CodesQ C) (H : List (BitVec 64)) (hH : C.H <+: H) (vs : List EIdx) (ov : Nat)
    (hbv : BlkAt H ov (vs.map Enc.idxW)) (s : AState) (body : EIdx) {Γ : Env} {D : List MlS}
    (hV : Γ.get ioV = some (cellA C ov)) (hB : Γ.get ioBd = some (Enc.idxW body)) (h1 : ioVl ∈ D) (h2 : ioX ∈ D) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ [] D) fiTail s (instantiateListFast coreWalkFuel body vs.toArray 0) (PostK C) := by
  have hok8 := ctxOK_H hok H
  unfold fiTail
  refine UD.specR_heapLoadI' (C := ctxH C H) ioVl (vv ioV) ov _ hbv.1 h1 (by simp [hV]; rfl) ?_
  refine specR_atEntry fun t8 ht8 => ?_
  have hvsz := blk_small0 hok8 ht8.sr hbv
  simp only [List.length_map] at hvsz
  refine specR_congr (m' := instantiateListFast coreWalkFuel body vs.toArray 0 >>= fun r => pure r) (by simp) ?_
  refine ILP.callE_spec (C := ctxH C H) ioX ExQ.fIrr ExQ.irrParams
    [vv ioV, .const 0, vv ioVl, .const (BitVec.ofNat 64 coreWalkFuel), vv ioBd, .const 0] (ExQ.irrBody C)
    [cellA C ov, BitVec.ofNat 64 0, BitVec.ofNat 64 vs.toArray.size,
      BitVec.ofNat 64 coreWalkFuel, Enc.idxW body, BitVec.ofNat 64 0] (by decide) rfl h2 hirr
    ⟨by simp +decide [Env.get_cons, hV], rfl, by simp +decide [Env.get_cons], rfl, by simp +decide [Env.get_cons, hB], rfl, trivial⟩
    (ExQ.ilFast_spec ra (ctxH C H) hok8 (codesQ_H hq H) _ ov hbv (by simp; omega) s coreWalkFuel 0 body
      CV.coreWalkFuel_lt (by decide)) (fun x s9 => ?_)
  exact specR_returnI _ (Enc.idxW x) (by simp [sev, vv])
    (fun t ht => ⟨H, hH, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

theorem fi_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : FiCodes C)
    (s : AState) (c : NIdx) (us : LsIdx) (lps : List NIdx) (ctor : NIdx) (rhs : EIdx) (nf rP : Nat) (e : EIdx)
    (sargs : List EIdx) (mI : Nat) (margs : List EIdx) (cnP : Nat) (wl : BitVec 64) (oa om : Nat)
    (hba : BlkAt C.H oa (sargs.map Enc.idxW)) (hle : mI + 1 ≤ sargs.length) (hbm : BlkAt C.H om (margs.map Enc.idxW))
    (hrP : rP < 2 ^ 63) (hcnP : cnP < 2 ^ 62)
    (hRb : ∀ (H : List (BitVec 64)) s1, C.H <+: H → SpecR (σ := σ) (Pre (ctxH C H) s1 (rbParams.zip [Enc.idxW c,
      Enc.idxW ctor, wl, Enc.idxW rhs, BitVec.ofNat 64 rP, BitVec.ofNat 64 nf, Enc.idxW us])) (rbBody C) s1
      (ruleBodyAt c ctor lps rhs rP nf us) (PostK (ctxH C H)))
    (hRr : ∀ (H : List (BitVec 64)) s1, C.H <+: H → SpecR (σ := σ) (Pre (ctxH C H) s1 (rrParams.zip
      [BitVec.ofNat 64 (rP + nf), Enc.idxW rhs, wl, Enc.idxW us])) (rrBody C) s1 (ruleRaw (rP + nf) rhs lps us)
      (PostK (ctxH C H))) :
    SpecR (σ := σ) (Pre C s (fiParams.zip [Enc.idxW c, Enc.idxW us, Enc.idxW ctor, wl, Enc.idxW rhs,
        BitVec.ofNat 64 nf, BitVec.ofNat 64 rP, Enc.idxW e, BitVec.ofNat 64 sargs.length, cellA C oa,
        BitVec.ofNat 64 (mI + 1), cellA C om, BitVec.ofNat 64 cnP])) fiBody s
      (iotaFire c us lps ctor rhs nf rP e sargs.length (sargs.take (mI + 1)) margs cnP) (PostK C) := by
  refine specR_prologue (postK_locals C) (Knot.params_none C fiLocals fiParams _ (by decide) (by decide)) ?_
  unfold fiCore iotaFire
  refine specR_atEntry fun t0 ht0 => ?_
  have hsl := blk_small0 hok ht0.sr hba
  have hml := blk_small0 hok ht0.sr hbm
  simp only [List.length_map] at hsl hml
  have hlen1 : (List.take (mI + 1) sargs).length = mI + 1 := by simp; omega
  simp only [hlen1]
  set pp := if rP < mI + 1 then rP else mI + 1 with hpp
  set qq := if cnP < margs.length then cnP else margs.length with hqq
  have hpl : pp ≤ sargs.length := by rw [hpp]; split <;> omega
  have hql : qq ≤ margs.length := by rw [hqq]; split <;> omega
  refine UD.specR_heapLoadI' ioMl (vv ioMa) om _ hbm.1 (by decide) (by simp +decide [Env.get, fiParams, ctxEnv]) ?_
  refine specR_assignI ioT1 _ (if BitVec.ofNat 64 rP < BitVec.ofNat 64 (mI + 1) then 1#64 else 0#64) (by decide)
    (by simp +decide [sev, Env.get, fiParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) ?_
  refine specR_assignI ioP _ (BitVec.ofNat 64 pp) (by decide)
    (by simp +decide [sev, Env.get, fiParams, ctxEnv]; exact min_word rP (mI + 1) (by omega) (by omega)) ?_
  refine specR_assignI ioT2 _ (if BitVec.ofNat 64 cnP < BitVec.ofNat 64 margs.length then 1#64 else 0#64)
    (by decide) (by simp +decide [sev, Env.get, fiParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) ?_
  refine specR_assignI ioQq _ (BitVec.ofNat 64 qq) (by decide)
    (by simp +decide [sev, Env.get, fiParams, ctxEnv]; exact min_word cnP margs.length (by omega) (by omega)) ?_
  refine specR_assignI fiT _ (if BitVec.ofNat 64 rP < BitVec.ofNat 64 sargs.length then 1#64 else 0#64) (by decide)
    (by simp +decide [sev, Env.get, fiParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) ?_
  refine specR_assignI fiD _ (BitVec.ofNat 64 (sargs.length - rP)) (by decide)
    (by simp +decide [sev, Env.get, fiParams, ctxEnv]; exact sub_word rP sargs.length (by omega) (by omega)) ?_
  refine specR_callKH fiP fDrp drpParams [vv fiD, vv iE] drpBody [BitVec.ofNat 64 (sargs.length - rP), Enc.idxW e]
    (by decide) rfl (by decide) hc.da
    ⟨by simp +decide [Env.get], by simp +decide [Env.get, fiParams, ctxEnv], trivial⟩
    (drp_spec C hc.da _ e s (by omega)) (fun pn s1 H1 hp1 => ?_)
  have hok1 := ctxOK_H hok H1
  refine specR_callNIH (C := ctxH C H1) fiB ExM.fLBB [pFu, ExM.pKb, pH]
    [.const (BitVec.ofNat 64 coreWalkFuel), .const 0, vv fiP] ExM.lbbBody
    [BitVec.ofNat 64 coreWalkFuel, BitVec.ofNat 64 0, Enc.idxW pn] (by decide) rfl (by decide) hc.lbb
    ⟨rfl, rfl, by simp +decide [Env.get], trivial⟩ (ExM.PostB (ctxH C H1)) (fun b w _ H' => H' = H1 ∧ w = boolW b)
    (fun b w s' st ⟨hw, hsr⟩ => ⟨H1, List.prefix_refl _, ⟨rfl, by rw [hw]; cases b <;> rfl⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [pFu, ExM.pKb, pH] _ rfl hlk)
      (ExM.lbb_spec (ctxH C H1) hok1 (by ctx_tr hc.cB) hc.bvb s1 coreWalkFuel 0 pn CV.coreWalkFuel_lt (by decide)))
    (fun b w s2 H2 hp2 ⟨eH, hw⟩ => ?_)
  subst hw; subst H2
  cases b
  · refine specR_ifI _ 0 (by simp +decide [Env.get, boolW]) (fun h => absurd rfl h) (fun _ => ?_)
    simp only [Bool.false_eq_true, ite_false]
    refine specR_callKH (C := ctxH C H1) ioBd fRr rrParams [.op .add [vv ioRp, vv ioNf], vv ioRh, vv ioLp, vv iU] (rrBody C)
      [BitVec.ofNat 64 (rP + nf), Enc.idxW rhs, wl, Enc.idxW us] (by decide) rfl (by decide) hc.rr
      ⟨by simp +decide [sev, Env.get, fiParams, ctxEnv, BitVec.ofNat_add_ofNat], by simp +decide [Env.get, fiParams, ctxEnv],
        by simp +decide [Env.get, fiParams, ctxEnv], by simp +decide [Env.get, fiParams, ctxEnv], trivial⟩
      (hRr H1 s2 hp1) (fun body s3 H3 hp3 => ?_)
    have hp13 := hp1.trans hp3
    have hvals : iotaVals (List.take (mI + 1) sargs).toArray pp margs.toArray qq =
        (sargs.take pp ++ margs.drop qq).toArray := by
      rw [iotaVals_eq]
      simp only [List.toList_toArray, List.take_take]
      rw [show min pp (mI + 1) = pp by rw [hpp]; split <;> omega]
    rw [hvals]
    refine specR_callPG (C := ctxH C H3) ioV fIv ivParams [vv iA, vv ioP, vv ioMa, vv ioQq] (ivBody C)
      [cellA C oa, BitVec.ofNat 64 pp, cellA C om, BitVec.ofNat 64 qq]
      ((sargs.take pp ++ margs.drop qq).map Enc.idxW) (by decide) rfl (by decide) hc.iv
      ⟨by simp +decide [Env.get, fiParams, ctxEnv], by simp +decide [Env.get], by simp +decide [Env.get, fiParams, ctxEnv],
        by simp +decide [Env.get], trivial⟩
      (iv_spec (ctxH C H3) (ctxOK_H hok H3) sargs margs oa om pp qq (blkAt_mono hba hp13)
        (blkAt_mono hbm hp13) hpl hql s3) (fun H8 ov hp8 hbv => ?_)
    exact fiTail_spec ra C hok hc.irr hc.q H8 (hp13.trans hp8) _ ov hbv s3 body (by simp +decide [Env.get]; rfl)
      (by simp +decide [Env.get]) (by decide) (by decide)
  · refine specR_ifI _ 1 (by simp +decide [Env.get, boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
    simp only [ite_true]
    refine specR_callKH (C := ctxH C H1) ioBd fRb rbParams [vv iC, vv ioRc, vv ioLp, vv ioRh, vv ioRp, vv ioNf, vv iU]
      (rbBody C) [Enc.idxW c, Enc.idxW ctor, wl, Enc.idxW rhs, BitVec.ofNat 64 rP, BitVec.ofNat 64 nf, Enc.idxW us]
      (by decide) rfl (by decide) hc.rb
      ⟨by simp +decide [Env.get, fiParams, ctxEnv], by simp +decide [Env.get, fiParams, ctxEnv],
        by simp +decide [Env.get, fiParams, ctxEnv], by simp +decide [Env.get, fiParams, ctxEnv],
        by simp +decide [Env.get, fiParams, ctxEnv], by simp +decide [Env.get, fiParams, ctxEnv],
        by simp +decide [Env.get, fiParams, ctxEnv], trivial⟩
      (hRb H1 s2 hp1) (fun body s3 H3 hp3 => ?_)
    have hp13 := hp1.trans hp3
    have hvals : iotaValsAt pn (List.take (mI + 1) sargs).toArray pp margs.toArray qq =
        (pn :: (sargs.take pp ++ margs.drop qq)).toArray := by
      rw [iotaValsAt_eq]
      simp only [List.toList_toArray, List.take_take]
      rw [show min pp (mI + 1) = pp by rw [hpp]; split <;> omega]
    rw [hvals]
    refine specR_callPG (C := ctxH C H3) ioV fIva ivaParams [vv fiP, vv iA, vv ioP, vv ioMa, vv ioQq] (ivaBody C)
      [Enc.idxW pn, cellA C oa, BitVec.ofNat 64 pp, cellA C om, BitVec.ofNat 64 qq]
      ((pn :: (sargs.take pp ++ margs.drop qq)).map Enc.idxW) (by decide) rfl (by decide) hc.iva
      ⟨by simp +decide [Env.get], by simp +decide [Env.get, fiParams, ctxEnv], by simp +decide [Env.get],
        by simp +decide [Env.get, fiParams, ctxEnv], by simp +decide [Env.get], trivial⟩
      (iva_spec (ctxH C H3) (ctxOK_H hok H3) pn sargs margs oa om pp qq (blkAt_mono hba hp13)
        (blkAt_mono hbm hp13) hpl hql s3) (fun H8 ov hp8 hbv => ?_)
    exact fiTail_spec ra C hok hc.irr hc.q H8 (hp13.trans hp8) _ ov hbv s3 body (by simp +decide [Env.get]; rfl)
      (by simp +decide [Env.get]) (by decide) (by decide)

end

end ConPanqueque.T.WC
