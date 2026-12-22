import ConPanqueque.T.Ind.NestFrames

/-!
# Nested positivity through container frames: representations and the specs' statements

`NSRep` (the walk's state), `ProgOK` (the frames), the answers' posts, and one statement per procedure of the group
(`NQFSpec` … `NFGSpec`), each at a fuel.  The group's proof: every statement but `nestPosF`'s follows from those of the
procedures it calls at the same fuel; `nestPosF`'s at `n + 1` from `nestContF`'s at `n` (`NestFramesAll`).
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

/-- The walk's state at `o`: `[keys, active, ctorNfs]`, each a pointer block. -/
def NSRep (C : Ctx) (H : List (BitVec 64)) (o : Nat) (ns : NestState) : Prop :=
  (∃ ok, H[o]? = some (cellA C ok) ∧ PRep C H ok (NKRep C) ns.keys.toList) ∧
  (∃ oa, H[o + 1]? = some (cellA C oa) ∧ PRep C H oa (NKRep C) ns.active) ∧
  (∃ on, H[o + 2]? = some (cellA C on) ∧ PRep C H on (NfRep C) ns.ctorNfs.toList)

theorem nsRep_mono {C : Ctx} {H H' : List (BitVec 64)} (hp : H <+: H') {o : Nat} {ns : NestState}
    (h : NSRep C H o ns) : NSRep C H' o ns :=
  let ⟨⟨ok, h1, h2⟩, ⟨oa, h3, h4⟩, ⟨on, h5, h6⟩⟩ := h
  ⟨⟨ok, get_prefix h1 hp, pRep_mono hp (fun _ _ => nkRep_mono hp) h2⟩,
    ⟨oa, get_prefix h3 hp, pRep_mono hp (fun _ _ => nkRep_mono hp) h4⟩,
    ⟨on, get_prefix h5 hp, pRep_mono hp (fun _ _ => nfRep_mono hp) h6⟩⟩

/-- The frames at `pg`, with the bounds the walk relies on. -/
def ProgOK (C : Ctx) (H : List (BitVec 64)) (pg : Nat) (prog : List NestHole) : Prop :=
  PRep C H pg (HoleRep C) prog ∧ prog.length < 2 ^ 56 ∧
    ∀ k (hk : k < prog.length), prog[k].key.ds.length < 2 ^ 56 ∧ prog[k].nIdx < 2 ^ 62

theorem progOK_mono {C : Ctx} {H H' : List (BitVec 64)} (hp : H <+: H') {pg : Nat} {prog : List NestHole}
    (h : ProgOK C H pg prog) : ProgOK C H' pg prog :=
  ⟨pRep_mono hp (fun _ _ => holeRep_mono hp) h.1, h.2.1, h.2.2⟩

/-- The fixed inputs of the walk: the members, the block's context, its canonical parameters (a block in `C.H`). -/
structure NEnv (C : Ctx) (ms : List MemberShape) (om : Nat) (ctx : NestCtx) (pp : Nat) : Prop where
  hM : PtrsRep C C.H om (MemberRep C C.H) ms
  hml : ms.length < 2 ^ 56
  hnP : ctx.nP < 2 ^ 56
  hN : ctx.names = ms.map (·.cvT.name)
  hI : ctx.nIdxs = ms.map (·.nIdx)
  hnI : ∀ t (ht : t < ms.length), ms[t].nIdx < 2 ^ 62
  hpp : BlkAt C.H pp (ctx.params.map Enc.idxW)
  hpl : ctx.params.length < 2 ^ 56
  hSd : ∃ lsrt, denoteL C.St.ls ctx.sort = some lsrt
  hlv : ∃ vsL, denoteLs C.St.lss ctx.lvls = some vsL

/-- The context words every member of the group passes on. -/
def cxW (C : Ctx) (om : Nat) (ctx : NestCtx) (pp : Nat) : List (BitVec 64) :=
  [cellA C om, BitVec.ofNat 64 ctx.nP, Enc.idxW ctx.lvls, cellA C pp, Enc.idxW ctx.sort, boolW ctx.bound]

section
variable {σ : Type}

/-- `nestPosF`'s answer `[kind, expr, ns']`. -/
def PostNQF (C : Ctx) (r : NestFieldKind × EIdx × NestState) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H' o on, C.H <+: H' ∧ w = cellA C o ∧ H'[o]? = some (kindW r.1) ∧ H'[o + 1]? = some (Enc.idxW r.2.1) ∧
    H'[o + 2]? = some (cellA C on) ∧ NSRep C H' on r.2.2 ∧ SR (ctxH C H') s' st

/-- A kind and a state, `[kind, ns']` (`nestCont`, `nestContKey`, `nestContNew`). -/
def PostKNS (C : Ctx) (r : NestFieldKind × NestState) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H' o on, C.H <+: H' ∧ w = cellA C o ∧ H'[o]? = some (kindW r.1) ∧ H'[o + 1]? = some (cellA C on) ∧
    NSRep C H' on r.2 ∧ SR (ctxH C H') s' st

/-- A state (`nestFrame`). -/
def PostNS (C : Ctx) (r : NestState) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H' o, C.H <+: H' ∧ w = cellA C o ∧ NSRep C H' o r ∧ SR (ctxH C H') s' st

/-- `nestCtorsF`' answer `[outs, ns']`. -/
def PostNCG (C : Ctx) (r : List (List NestFieldKind × EIdx) × NestState) (w : BitVec 64) (s' : AState)
    (st : PState σ) : Prop :=
  ∃ H' o oo on, C.H <+: H' ∧ w = cellA C o ∧ H'[o]? = some (cellA C oo) ∧ PRep C H' oo (OutRep C) r.1 ∧
    H'[o + 1]? = some (cellA C on) ∧ NSRep C H' on r.2 ∧ SR (ctxH C H') s' st

/-- `nestFieldsF`' answer `[ks, nds, cur, ns']`. -/
def PostNFG (C : Ctx) (r : List NestFieldKind × List EIdx × EIdx × NestState) (w : BitVec 64) (s' : AState)
    (st : PState σ) : Prop :=
  ∃ H' o ok on ons, C.H <+: H' ∧ w = cellA C o ∧ H'[o]? = some (cellA C ok) ∧ BlkAt H' ok (r.1.map kindW) ∧
    H'[o + 1]? = some (cellA C on) ∧ BlkAt H' on (r.2.1.map Enc.idxW) ∧ H'[o + 2]? = some (Enc.idxW r.2.2.1) ∧
    H'[o + 3]? = some (cellA C ons) ∧ NSRep C H' ons r.2.2.2 ∧ SR (ctxH C H') s' st

variable (mode : ConLeche.CheckMode) (C : Ctx) (ms : List MemberShape) (om : Nat) (ctx : NestCtx) (pp : Nat)

/-- **`nestPosF`** at fuel `n`. -/
def NQFSpec (n : Nat) : Prop :=
  ∀ (prog : List NestHole) (pg : Nat) (ns : NestState) (ons dep kb : Nat) (e : EIdx) (H : List (BitVec 64))
    (s : AState), C.H <+: H → ProgOK C H pg prog → NSRep C H ons ns → dep + n < 2 ^ 62 → kb + n < 2 ^ 62 → n < 2 ^ 58 →
    SpecR (σ := σ) (Pre (ctxH C H) s (nqfParams.zip ([BitVec.ofNat 64 n, BitVec.ofNat 64 dep, BitVec.ofNat 64 kb,
      Enc.idxW e, cellA C pg, cellA C ons] ++ cxW C om ctx pp))) (nqfBody C) s
      (nestPos mode C.fe ctx n prog dep kb e ns) (PostNQF (ctxH C H))

/-- **`nestContF`** at fuel `n` (the walk's own, one lower). -/
def NCFSpec (n : Nat) : Prop :=
  ∀ (prog : List NestHole) (pg : Nat) (ns : NestState) (ons kb : Nat) (c : NIdx) (us : LsIdx) (args : List EIdx)
    (oa : Nat) (H : List (BitVec 64)) (s : AState), C.H <+: H → (∃ vsU, denoteLs C.St.lss us = some vsU) → ProgOK C H pg prog → NSRep C H ons ns →
    BlkAt H oa (args.map Enc.idxW) → args.length < 2 ^ 58 → kb + n < 2 ^ 62 → n < 2 ^ 58 →
    SpecR (σ := σ) (Pre (ctxH C H) s (ncfParams.zip ([BitVec.ofNat 64 n, BitVec.ofNat 64 kb, Enc.idxW c, Enc.idxW us,
      cellA C oa, cellA C pg, cellA C ons] ++ cxW C om ctx pp))) (ncfBody C) s
      (nestCont mode C.fe ctx n prog kb c us args ns) (PostKNS (ctxH C H))

/-- **`nestContKeyF`** at fuel `n`. -/
def NCKSpec (n : Nat) : Prop :=
  ∀ (prog : List NestHole) (pg : Nat) (ns : NestState) (ons kb : Nat) (c : NIdx) (us : LsIdx) (ds : List EIdx)
    (od nPc : Nat) (cty : EIdx) (H : List (BitVec 64)) (s : AState), C.H <+: H → (∃ vsU, denoteLs C.St.lss us = some vsU) → ProgOK C H pg prog →
    NSRep C H ons ns → BlkAt H od (ds.map Enc.idxW) → ds.length < 2 ^ 56 → nPc < 2 ^ 56 → kb + n < 2 ^ 62 → n < 2 ^ 58 →
    SpecR (σ := σ) (Pre (ctxH C H) s (nckParams.zip ([BitVec.ofNat 64 n, BitVec.ofNat 64 kb, Enc.idxW c, Enc.idxW us,
      cellA C od, BitVec.ofNat 64 nPc, Enc.idxW cty, cellA C pg, cellA C ons] ++ cxW C om ctx pp))) (nckBody C) s
      (nestContKey mode C.fe ctx n prog kb c us ds nPc cty ns) (PostKNS (ctxH C H))

/-- **`nestContNewF`** at fuel `n`. -/
def NCNSpec (n : Nat) : Prop :=
  ∀ (prog : List NestHole) (pg : Nat) (ns : NestState) (ons kb : Nat) (c : NIdx) (us : LsIdx) (ds : List EIdx)
    (od nPc : Nat) (cty : EIdx) (H : List (BitVec 64)) (s : AState), C.H <+: H → (∃ vsU, denoteLs C.St.lss us = some vsU) → ProgOK C H pg prog →
    NSRep C H ons ns → BlkAt H od (ds.map Enc.idxW) → ds.length < 2 ^ 56 → nPc < 2 ^ 56 → kb + n < 2 ^ 62 → n < 2 ^ 58 →
    SpecR (σ := σ) (Pre (ctxH C H) s (ncnParams.zip ([BitVec.ofNat 64 n, BitVec.ofNat 64 kb, Enc.idxW c, Enc.idxW us,
      cellA C od, BitVec.ofNat 64 nPc, Enc.idxW cty, cellA C pg, cellA C ons] ++ cxW C om ctx pp))) (ncnBody C) s
      (nestContNew mode C.fe ctx n prog kb c us ds nPc cty ns) (PostKNS (ctxH C H))

/-- **`nestFrameF`** at fuel `n`: the group `grp` as its name and type blocks. -/
def NFRSpec (n : Nat) : Prop :=
  ∀ (prog : List NestHole) (pg : Nat) (ns : NestState) (ons hi : Nat) (us : LsIdx) (ds : List EIdx)
    (od nPc : Nat) (grp : List (NIdx × EIdx)) (gn gt : Nat) (H : List (BitVec 64)) (s : AState), C.H <+: H → (∃ vsU, denoteLs C.St.lss us = some vsU) →
    ProgOK C H pg prog → NSRep C H ons ns → BlkAt H od (ds.map Enc.idxW) → ds.length < 2 ^ 56 → nPc < 2 ^ 56 →
    BlkAt H gn (grp.map (fun p => Enc.idxW p.1)) → BlkAt H gt (grp.map (fun p => Enc.idxW p.2)) →
    hi = ctx.hiAt prog.length → n < 2 ^ 58 →
    SpecR (σ := σ) (Pre (ctxH C H) s (nfrParams.zip ([BitVec.ofNat 64 n, cellA C pg, BitVec.ofNat 64 hi, Enc.idxW us,
      cellA C od, BitVec.ofNat 64 nPc, cellA C gn, cellA C gt, cellA C ons] ++ cxW C om ctx pp))) (nfrBody C) s
      (nestFrame mode C.fe ctx n prog hi us ds nPc grp ns) (PostNS (ctxH C H))

/-- **`nestCtorsF`** at a container frame (`root = false`), at fuel `n`: the constructors from `j`, the names as a
members-shaped block, `ds ++ holes` as one block. -/
def NCGSpec (n : Nat) : Prop :=
  ∀ (prog : List NestHole) (pg : Nat) (ns : NestState) (ons : Nat) (outs : List (List NestFieldKind × EIdx))
    (oouts hi : Nat) (us : LsIdx) (ds holes : List EIdx) (od pdh : Nat) (names : List NIdx) (onm : Nat)
    (cs : List (IConstantVal × Nat)) (ol j : Nat) (H : List (BitVec 64)) (s : AState), C.H <+: H → (∃ vsU, denoteLs C.St.lss us = some vsU) →
    ProgOK C H pg prog → NSRep C H ons ns → PRep C H oouts (OutRep C) outs → BlkAt H od (ds.map Enc.idxW) →
    BlkAt H pdh ((ds ++ holes).map Enc.idxW) → ds.length < 2 ^ 56 → PtrsRep C H onm (NameRep C H) names →
    names.length < 2 ^ 58 → CtorsRep C H ol cs → cs.length < 2 ^ 58 → (∀ c ∈ cs, CVDen c.1 C.St) →
    j ≤ cs.length → hi = ctx.hiAt prog.length → n < 2 ^ 58 →
    SpecR (σ := σ) (Pre (ctxH C H) s (ncgParams.zip ([cellA C ol, BitVec.ofNat 64 j, cellA C ons, cellA C oouts,
      BitVec.ofNat 64 hi, Enc.idxW us, cellA C od, cellA C pdh, BitVec.ofNat 64 ds.length, cellA C onm, cellA C pg,
      BitVec.ofNat 64 n, 0] ++ cxW C om ctx pp))) (ncgBody C) s
      (nestCtors mode C.fe ctx false n prog hi us ds names holes (cs.drop j) ns outs) (PostNCG (ctxH C H))

/-- **`nestFieldsF`** at fuel `n`: the accumulators as cons lists (newest first). -/
def NFGSpec (n : Nat) : Prop :=
  ∀ (prog : List NestHole) (pg : Nat) (ns : NestState) (ons base nF j : Nat) (cur : EIdx)
    (ks : List NestFieldKind) (nds : List EIdx) (pks pnds : BitVec 64) (H : List (BitVec 64)) (s : AState), C.H <+: H →
    ProgOK C H pg prog → NSRep C H ons ns → ExRL.RL C H pks (ks.reverse.map kindW) →
    ExRL.RL C H pnds (nds.reverse.map Enc.idxW) → ks.length ≤ j → nds.length ≤ j →
    base + j + nF + n < 2 ^ 62 → n < 2 ^ 58 →
    SpecR (σ := σ) (Pre (ctxH C H) s (nfgParams.zip ([BitVec.ofNat 64 n, BitVec.ofNat 64 base, BitVec.ofNat 64 nF,
      BitVec.ofNat 64 j, Enc.idxW cur, pks, pnds, cellA C pg, cellA C ons] ++ cxW C om ctx pp)))
      (nfgBody C) s (nestFields mode C.fe ctx n prog base nF j cur ns ks nds) (PostNFG (ctxH C H))

end

end ConPanqueque.T.Ind
