import ConPanqueque.T.Ind.NestFramesPos

/-!
# Nested positivity through container frames: the whole group

One induction on the fuel: `nestPosF` at `n + 1` from itself and `nestContF` at `n`, the latter from the chain
`nestContKeyF`, `nestContNewF`, `nestFrameF`, `nestCtorsF` (frames), `nestFieldsF`, `nestPosF` at `n`, each at every
good context.  Then `nestCtorsF` at the root frame (each constructor at its own walk fuel).
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

section
variable {σ : Type}

/-- **`nestPosF`** at every fuel and good context. -/
theorem nqf_all (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (ms : List MemberShape)
    (om : Nat) (ctx : NestCtx) (pp : Nat) :
    ∀ n (C : Ctx), NGood σ mode C ms om ctx pp → NQFSpec (σ := σ) mode C om ctx pp n := by
  intro n
  induction n with
  | zero => intro C _; exact nqf_zero mode C om ctx pp
  | succ n ih =>
    intro C hG
    refine nqf_succ ra mode C ms om ctx pp hG n (ih C hG) (fun C1 hG1 => ?_)
    refine ncf_spec ra mode C1 ms om ctx pp hG1 n ?_
    refine nck_spec ra mode C1 ms om ctx pp hG1 n ?_
    refine ncn_spec ra mode C1 ms om ctx pp hG1 n ?_
    refine nfr_spec ra mode C1 ms om ctx pp hG1 n (fun C2 hG2 => ?_)
    exact ncg_spec ra mode C2 hG2.hok hG2.hs hG2.hk hG2.hac hG2.hc ms om ctx pp hG2.hE n
      (nfg_spec ra mode C2 hG2.hok hG2.hc om ctx pp n (ih C2 hG2))

/-- **`nestFieldsF`** at every fuel and good context. -/
theorem nfg_all (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (ms : List MemberShape)
    (om : Nat) (ctx : NestCtx) (pp : Nat) (n : Nat) (C : Ctx) (hG : NGood σ mode C ms om ctx pp) :
    NFGSpec (σ := σ) mode C om ctx pp n :=
  nfg_spec ra mode C hG.hok hG.hc om ctx pp n (nqf_all ra mode ms om ctx pp n C hG)

/-- **`nestCtorsF` at the root frame** (`rt = true`): every constructor at its own walk fuel. -/
theorem ncg_root (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (C : Ctx)
    (ms : List MemberShape) (om : Nat) (ctx : NestCtx) (pp : Nat) (hG : NGood σ mode C ms om ctx pp)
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
        BitVec.ofNat 64 0, rtW true] ++ cxW C om ctx pp))) (ncgBody C) s
        (nestCtors mode C.fe ctx true 0 prog hi us ds names holes (cs.drop j) ns outs) (PostNCG (ctxH C H)) :=
  ncg_gen ra mode C hG.hok hG.hs hG.hk hG.hac hG.hc ms om ctx pp hG.hE true 0
    (fun m _ _ => nfg_all ra mode ms om ctx pp m C hG) (fun h => absurd h (by simp)) prog pg hi us hus ds holes od pdh
    names onm cs ol H0 hp0 hpg hod hdh hdl hnm hnml hcs hcsl hcv hhi

end

end ConPanqueque.T.Ind
