import ConPanqueque.T.Decl.DefnGates
import ConPanqueque.T.Ind.CtxTrG
import ConPanqueque.T.SameLay
import ConPanqueque.T.Ind.CheckPass
import ConPanqueque.T.Ind.BlockTail
import ConPanqueque.T.Ind.CtorNames
import ConPanqueque.T.Ind.CtorsFresh
import ConPanqueque.T.Ind.CtorNamesAll
import ConPanqueque.T.Ind.MembersOk
import ConPanqueque.T.Ind.CtorsFreshAll
import ConPanqueque.T.Ind.CheckBlock
import ConPanqueque.T.Ind.ReduceMembers
import ConPanqueque.T.Ind.BlockIsRec
import ConPanqueque.T.Ind.CheckBlockInst
import ConPanqueque.T.Ind.PassCls
import ConPanqueque.T.Ind.BlockTablesAll
import ConPanqueque.T.Ind.CheckBlockLoops

/-!
# `checkBlock` (one member, one recursor at it, unnested)

`cbkBody`: the constructors' names distinct, the member not at a `Bool` constructor's name, its declared name
fresh, the members reduced to their telescopes in a fresh shape (`rms`, what the pass reads), the flush, `blockIsRec`, the pass, the constructors
fresh at the formers' environment, the projection tables, the pass's pieces read (one class, at member 0; the
recursor's class `[0]`; slot 0 a motive; the field kinds flat; the recursor at member 0 — else hang), the tail,
the recursor installed (its rules fire `.plain`), the table (if any) installed.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

def cbkSh := ofString "cbk_sh"
def cbkOm := ofString "cbk_om"
def cbkNm0 := ofString "cbk_nm0"
def cbkOmr := ofString "cbk_omr"
def cbkOc := ofString "cbk_oc"
def cbkNm := ofString "cbk_nm"
def cbkOd := ofString "cbk_od"
def cbkDnm := ofString "cbk_dnm"
def cbkOct := ofString "cbk_oct"
def cbkNct := ofString "cbk_nct"
def cbkOrl := ofString "cbk_orl"
def cbkNrl := ofString "cbk_nrl"
def cbkOrr := ofString "cbk_orr"
def cbkX := ofString "cbk_x"
def cbkF := ofString "cbk_f"
def cbkA := ofString "cbk_a"
def cbkNb := ofString "cbk_nb"
def cbkBt := ofString "cbk_bt"
def cbkBf := ofString "cbk_bf"
def cbkY := ofString "cbk_y"
def cbkIr := ofString "cbk_ir"
def cbkQ := ofString "cbk_q"
def cbkO1 := ofString "cbk_o1"
def cbkNp := ofString "cbk_np"
def cbkTq := ofString "cbk_tq"
def cbkOm1 := ofString "cbk_om1"
def cbkOmr1 := ofString "cbk_omr1"
def cbkOc1 := ofString "cbk_oc1"
def cbkOlw := ofString "cbk_olw"
def cbkTy0 := ofString "cbk_ty0"
def cbkNm1 := ofString "cbk_nm1"
def cbkOr1 := ofString "cbk_or1"
def cbkOrr1 := ofString "cbk_orr1"
def cbkOb := ofString "cbk_ob"
def cbkOpp := ofString "cbk_opp"
def cbkNpp := ofString "cbk_npp"
def cbkOcb := ofString "cbk_ocb"
def cbkOrd := ofString "cbk_ord"
def cbkOs := ofString "cbk_os"
def cbkNsl := ofString "cbk_nsl"
def cbkOrc := ofString "cbk_orc"
def cbkNrc := ofString "cbk_nrc"
def cbkRc0 := ofString "cbk_rc0"
def cbkS0p := ofString "cbk_s0p"
def cbkTag := ofString "cbk_tag"
def cbkOms := ofString "cbk_oms"
def cbkNcl := ofString "cbk_ncl"
def cbkOp := ofString "cbk_op"
def cbkNi := ofString "cbk_ni"
def cbkOq := ofString "cbk_oq"
def cbkNq := ofString "cbk_nq"
def cbkMb := ofString "cbk_mb"
def cbkOa := ofString "cbk_oa"
def cbkInd := ofString "cbk_ind"
def cbkLv := ofString "cbk_lv"
def cbkPa := ofString "cbk_pa"
def cbkNd := ofString "cbk_nd"
def cbkNpc := ofString "cbk_npc"
def cbkOcp := ofString "cbk_ocp"
def cbkOo := ofString "cbk_oo"
def cbkNoo := ofString "cbk_noo"
def cbkOn := ofString "cbk_on"
def cbkNtb := ofString "cbk_ntb"
def cbkTgt := ofString "cbk_tgt"
def cbkNp1 := ofString "cbk_np1"
def cbkRs1 := ofString "cbk_rs1"
def cbkNqq := ofString "cbk_nqq"
def cbkR := ofString "cbk_r"
def cbkT := ofString "cbk_t"
def cbkTn := ofString "cbk_tn"
def fCbk := ofString "checkBlock"

def cbkCcm := ofString "cbk_ccm"
def cbkNct2 := ofString "cbk_nct2"
def cbkSh2 := ofString "cbk_sh2"

def cbkParams : List MlS := [cbkSh]
def cbkLocals : List MlS := [cbkOm, cbkNm0, cbkOrl, cbkNrl, cbkX, cbkBt, cbkBf, cbkIr, cbkQ, cbkO1, cbkNp, cbkTq,
  cbkOm1, cbkOmr1, cbkOc1, cbkOlw, cbkOr1, cbkOb, cbkOpp, cbkNpp, cbkOcb, cbkOrd, cbkOs, cbkNsl, cbkOrc, cbkOms,
  cbkNcl, cbkOcp, cbkOo, cbkNoo, cbkOn, cbkNtb, cbkNp1, cbkRs1, cbkNqq, cbkR, cbkT, cbkTn, cbkY, cbkNct2, lJ0,
  cbkF, cbkA, cbkNb, cbkSh2]

def cbkBody (C : Ctx) : ProgHOL 64 := prologue cbkLocals
  (.seq (.assign .local cbkOm (.load .one (vv cbkSh)))
  (.seq (.assign .local cbkNm0 (.load .one (vv cbkOm)))
  (guardP cbkNm0 55
  (.ite (.cmp .equal (vv cbkNm0) (.const 0)) hang
  (.seq (.assign .local cbkOrl (.load .one (.op .add [vv cbkSh, .const 8])))
  (.seq (.assign .local cbkNrl (.load .one (vv cbkOrl)))
  (.ite (.cmp .equal (vv cbkNrl) (.const 0)) hang
  (.seq (.call (some (some (.local, cbkX), none)) fCnk [vv cbkOm, vv cbkNm0])
  (.ite (.cmp .equal (vv cbkX) (.const 0)) hang
  (.seq (.assign .local cbkBt (.load .one (.const (ecell C (C.PO + PIN_BOOL_TRUE)))))
  (.seq (.assign .local cbkBf (.load .one (.const (ecell C (C.PO + PIN_BOOL_FALSE)))))
  (.seq (.call (some (some (.local, cbkX), none)) fMok [vv cbkOm, .const 0, vv cbkNm0, vv cbkBt, vv cbkBf])
  (.seq (.call (some (some (.local, cbkSh2), none)) fRms [vv cbkSh])
  (flushCode C (flushRegions false)
  (.seq (.call (some (some (.local, cbkIr), none)) fBlockIsRec [vv cbkOm, vv cbkNm0])
  (.seq (.call (some (some (.local, cbkQ), none)) fCps [vv cbkSh2, vv cbkIr])
  (.seq (.call (some (some (.local, cbkX), none)) fCfa [vv cbkOm, .const 0, vv cbkNm0])
  (.seq (.assign .local cbkNp (.load .one (.op .add [vv cbkSh, .const 16])))
  (.seq (.call (some (some (.local, cbkTq), none)) fBta [vv cbkOm, .const 0, vv cbkNm0, vv cbkNp, vv cbkSh])
  (.seq (.assign .local cbkO1 (.load .one (vv cbkQ)))
  (.seq (.assign .local cbkOm1 (.load .one (vv cbkO1)))
  (.seq (.assign .local cbkOmr1 (.load .one (.op .add [vv cbkOm1, .const 8])))
  (.seq (.assign .local cbkOc1 (.load .one (vv cbkOmr1)))
  (.seq (.assign .local cbkOlw (.load .one (.op .add [vv cbkOc1, .const 8])))
  (.seq (.assign .local cbkOr1 (.load .one (.op .add [vv cbkO1, .const 8])))
  (.seq (.assign .local cbkOb (.load .one (.op .add [vv cbkQ, .const 8])))
  (.seq (.assign .local cbkOpp (.load .one (vv cbkOb)))
  (.seq (.assign .local cbkNpp (.load .one (vv cbkOpp)))
  (guardP cbkNpp 56
  (.seq (.assign .local cbkOcb (.load .one (.op .add [vv cbkQ, .const 16])))
  (.seq (.assign .local cbkOrd (.load .one (vv cbkOcb)))
  (.seq (.assign .local cbkOs (.load .one (vv cbkOrd)))
  (.seq (.assign .local cbkNsl (.load .one (vv cbkOs)))
  (guardP cbkNsl 56
  (.seq (.assign .local cbkOrc (.load .one (.op .add [vv cbkOrd, .const 8])))
  (.seq (.assign .local cbkOms (.load .one (.op .add [vv cbkOcb, .const 8])))
  (.seq (.assign .local cbkNcl (.load .one (vv cbkOms)))
  (guardP cbkNcl 58
  (.seq (.call (some (some (.local, cbkX), none)) fCcm [vv cbkOms, .const 0, vv cbkNcl])
  (.seq (.assign .local cbkOcp (.load .one (.op .add [vv cbkQ, .const 24])))
  (.seq (.assign .local cbkOo (.load .one (vv cbkOcp)))
  (.seq (.assign .local cbkNoo (.load .one (vv cbkOo)))
  (.seq (.call (some (some (.local, cbkF), none)) fKf3 [vv cbkOo, .const 0, vv cbkNoo])
  (.seq (.assign .local cbkOn (.load .one (.op .add [vv cbkOcp, .const 8])))
  (.seq (.assign .local cbkNtb (.load .one (vv cbkOn)))
  (guardP cbkNtb 58
  (.seq (.call (some (some (.local, cbkA), none)) fRtk [vv cbkOr1, .const 0, vv cbkNrl, vv cbkNm0])
  (.seq (.assign .local cbkNp1 (.load .one (.op .add [vv cbkO1, .const 16])))
  (.seq (.assign .local cbkRs1 (.load .one (.op .add [vv cbkO1, .const 32])))
  (.seq (.call (some (some (.local, cbkNct2), none)) fCct [vv cbkOm, .const 0, vv cbkNm0])
  (.seq (.assign .local cbkNqq (.load .one (vv cbkTq)))
  (guardP cbkNqq 58
  (.seq (.assign .local cbkNb (.op .or [.op .xor [vv cbkF, .const 1], vv cbkA]))
  (.seq (.call (some (some (.local, cbkR), none)) fCtb [vv cbkO1, vv cbkOpp, vv cbkOn, vv cbkNtb, vv cbkOlw,
      vv cbkOpp, vv cbkNpp, vv cbkOs, vv cbkNsl, vv cbkOm1, vv cbkNct2, vv cbkNp1, vv cbkRs1, vv cbkTq, vv cbkOms,
      vv cbkNcl, vv cbkOrc, vv cbkNb])
  (cbkInst C)))))))))))))))))))))))))))))))))))))))))))))))))))))))

structure CBKCodes (mode : ConLeche.CheckMode) (C : Ctx) : Prop where
  cnn : CNNCodes C
  cnk : CNKCodes C
  mok : MOKCodes C
  cfa : C.code.lookup fCfa = some (cfaParams.map (fun p => (p, ShapeHOL.one)), cfaBody, .one)
  ccm : C.code.lookup fCcm = some (ccmParams.map (fun p => (p, ShapeHOL.one)), ccmBody, .one)
  cfb : C.code.lookup fCfb = some (cfbParams.map (fun p => (p, ShapeHOL.one)), cfbBody, .one)
  rtk : C.code.lookup fRtk = some (rtkParams.map (fun p => (p, ShapeHOL.one)), rtkBody, .one)
  fs : C.code.lookup WC.fFs = some ([(WC.fsT, ShapeHOL.one)], WC.fsBody, .one)
  pir : C.code.lookup ExM.fPir = some ([(pFu, .one), (pH, .one)], ExM.pirBody, .one)
  rms : RMSCodes mode C
  bi : BICodes C
  nm : C.code.lookup fNmFill = some (nmParams.map (fun p => (p, ShapeHOL.one)), nmBody, .one)
  biS : C.code.lookup fBlockIsRec = some (biParams.map (fun p => (p, ShapeHOL.one)), biBody C, .one)
  cps : CPSCodes mode C
  cfh : CFHCodes C
  bt : BTCodes C
  bta : C.code.lookup fBta = some (btaParams.map (fun p => (p, ShapeHOL.one)), btaBody C, .one)
  kf1 : C.code.lookup fKf1 = some (kf1Params.map (fun p => (p, ShapeHOL.one)), kf1Body, .one)
  kf2 : C.code.lookup fKf2 = some (kf2Params.map (fun p => (p, ShapeHOL.one)), kf2Body, .one)
  kf3 : C.code.lookup fKf3 = some (kf3Params.map (fun p => (p, ShapeHOL.one)), kf3Body, .one)
  ctb : CTBCodes mode C
  rin : RINCodes C
  ria : C.code.lookup fRia = some (riaParams.map (fun p => (p, ShapeHOL.one)), riaBody, .one)
  cp : C.code.lookup fCpy = some (Decl.cpParams.map (fun p => (p, ShapeHOL.one)), cpyBody, .one)
  ms : C.code.lookup fMemoSet = some ([(pG, .one), (pLen, .one), (pVal, .one)], memoSetBody, .one)
  mi : C.code.lookup fMemoIns = some ([(pG, .one), (pLen, .one), (pVal, .one)], memoInsBody, .one)
  tw : C.code.lookup fTw = some (twParams.map (fun p => (p, ShapeHOL.one)), twBody C, .one)
  ti : TICodes C
  btaCat : CatCodes C
  self : C.code.lookup fCbk = some (cbkParams.map (fun p => (p, ShapeHOL.one)), cbkBody C, .one)

/-- The twin's steps of `checkBlock` before the pass: the members at their telescopes, the flush, official's
`is_rec`. -/
def cbkPre (mode : ConLeche.CheckMode) (fe : IFEnv) (p₀ : BlockShape) : AM (List MemberShape × Bool) := do
  let ms ← reduceMembers mode fe p₀.nP p₀.members
  flushCaches
  let isRec ← blockIsRec p₀
  pure (ms, isRec)

theorem pairsRep_len {H : List (BitVec 64)} {o : Nat} {ps : List (Nat × Nat)} (h : PairsRep H o ps) :
    ps.length < H.length := by
  have h0 := (List.getElem?_eq_some_iff.mp h.1).1
  rcases Nat.eq_zero_or_pos ps.length with he | hp
  · omega
  · have := (List.getElem?_eq_some_iff.mp (h.2.1 (ps.length - 1) (by omega)).1).1; omega

/-- **The twin-run facts** `checkBlock` relies on, each at the twin's states the port's run reaches: the walk's
context at a well-formed store, the pass after `cbkPre` from a checking state (con-ron's `CheckOK` at a
well-formed environment related to the index), the tables at a well-formed store. -/
structure CBKRun (mode : ConLeche.CheckMode) (C : Ctx) (block : List IConstantInfo) (p₀ : BlockShape) : Prop where
  /-- The walk's context at the reduced members, along the twin's run from a checking state (`bn_discharge`). -/
  bn : ∀ (env : ConLeche.Env) (s0 : AState) (ms : List MemberShape) (isRec : Bool) (s : AState) (r0 : LIdx) (ip : Bool)
    (sa sb : AState) (ctx : NestCtx) (holes : List EIdx),
    CheckOK false env C.fe s0 → ConLeche.EnvWF env → ConRon.Bridge.Inductives.EnvRel env C.fe s0.store →
    Ext C.St s0.store → cbkPre mode C.fe p₀ s0 = .ok ((ms, isRec), s) → StateOK sa → Ext s.store sa.store →
    (denoteL sa.store.ls r0).isSome = true →
    blockNestCtx { p₀ with members := ms, resSort := r0, isProp := ip } sa = .ok ((ctx, holes), sb) →
    (∃ vs, denoteLs sb.store.lss ctx.lvls = some vs) ∧ ctx.params.length < 2 ^ 56 ∧ holes.length < 2 ^ 56
  /-- The generated recursor types denote, along the twin's run from a checking state (`crt_discharge`). -/
  crt : ∀ (nb : Bool) (env : ConLeche.Env) (s0 : AState) (ms : List MemberShape) (isRec : Bool) (s : AState) (q : BlockPass)
    (s5 : AState) (Q : List IProjTable) (s6 s3 : AState) (g0 : ClassGen) (cvRis : List IConstantVal)
    (s7 : AState) (pre : List EIdx) (s1 s' : AState) (cvs : List IConstantVal),
    CheckOK false env C.fe s0 → ConLeche.EnvWF env → ConRon.Bridge.Inductives.EnvRel env C.fe s0.store →
    Ext C.St s0.store → cbkPre mode C.fe p₀ s0 = .ok ((ms, isRec), s) →
    checkBlockPass mode C.fe { p₀ with members := ms } isRec s = .ok (q, s5) →
    blockTables p₀ p₀.projMembers s5 = .ok (some Q, s6) →
    ctbPre mode q.env1 q q.p s6 = .ok ((), s3) →
    gaPreL mode (consBlockCtors q.p.nP q.p.ctorGroups q.env1) q.p nb q.params q.tbl q.rd q.cls block s3 =
      .ok ((g0, cvRis), s7) →
    g0.prefixBinders s7 = .ok (some pre, s1) →
    classRecTysOk mode (consBlockCtors q.p.nP q.p.ctorGroups q.env1) { g0 with pre := pre } q.p.k q.p.recs cvRis
      q.rd.recCls s1 = .ok (cvs, s') → ∀ cv ∈ cvs, (denoteE s'.store cv.type).isSome = true
  tables : ∀ (s : AState) (Q : List IProjTable) (s' : AState), StateOK s → Ext C.St s.store →
    blockTables p₀ p₀.projMembers s = .ok (some Q, s') → ∀ t ∈ Q, NewTblDen t s'.store ∧
      (∃ ks : List ConLeche.Name, ∃ hkl : ks.length = t.levelParams.length,
        ∀ j (hj : j < t.levelParams.length), denoteN s'.store.ns t.levelParams[j] = some (ks[j]'(by rw [hkl]; exact hj))) ∧
      t.levelParams.length < 2 ^ 59 ∧ t.numParams < 2 ^ 62 ∧ t.numFields < 2 ^ 63 ∧ t.bodies.size < 2 ^ 58
  /-- The install's firing modes denote, along the twin's run (`recFires_den`). -/
  fires : ∀ rc ∈ p₀.recs, ∀ (sa sb : AState) (f : IRecRuleFire), StateOK sa → PinsOK sa → Ext C.St sa.store →
    recFire p₀ rc sa = .ok (f, sb) → FireDen f sb.store

/-- What `checkBlock` needs of one member. -/
def CBKMember (C : Ctx) (nP : Nat) (ms : MemberShape) : Prop :=
  ms.cvT.levelParams.length < 2 ^ 58 ∧ ms.nIdx < 2 ^ 56 ∧ ms.ctors.length < 2 ^ 58 ∧
  (∀ c ∈ ms.ctors, nP + c.2 < 2 ^ 56) ∧
  (∃ ks : List ConLeche.Name, ∃ hkl : ks.length = ms.cvT.levelParams.length,
    ∀ j (hj : j < ms.cvT.levelParams.length), denoteN C.St.ns ms.cvT.levelParams[j] = some (ks[j]'(by omega))) ∧
  CVDen ms.declared C.St ∧ ∀ c ∈ ms.ctors, CVDen c.1 C.St ∧ SumCtorOK C nP c

/-- What `checkBlock` needs of one recursor record. -/
def CBKRec (C : Ctx) (rc : RecShape) : Prop :=
  rc.mI < 2 ^ 56 ∧ rc.rP < 2 ^ 61 ∧ rc.rules.length < 2 ^ 58 ∧ rc.cvR.levelParams.length < 2 ^ 59 ∧
  (∃ kr : List ConLeche.Name, ∃ hkr : kr.length = rc.cvR.levelParams.length,
    ∀ j (hj : j < rc.cvR.levelParams.length), denoteN C.St.ns rc.cvR.levelParams[j] = some (kr[j]'(by omega))) ∧
  CVDen rc.cvR C.St

/-- The facts `cbk_spec` takes of a block. -/
structure CBKFacts (mode : ConLeche.CheckMode) (C : Ctx) (block : List IConstantInfo) (p₀ : BlockShape) : Prop where
  sp : SplitOK p₀ block
  nP : p₀.nP < 2 ^ 55
  rl : p₀.recs.length < 2 ^ 58
  lps : ∀ ms ∈ p₀.members, p₀.lps = ms.cvT.levelParams
  mem : ∀ ms ∈ p₀.members, CBKMember C p₀.nP ms
  recs : ∀ rc ∈ p₀.recs, CBKRec C rc
  run : CBKRun mode C block p₀

theorem flatCtors_of_ctors : ∀ {r ms : List MemberShape}, r.map (·.ctors) = ms.map (·.ctors) →
    flatCtors r = flatCtors ms
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: r, b :: ms, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [flatCtors_cons, flatCtors_cons, h.1, flatCtors_of_ctors h.2]

theorem lps_eq_head (p : BlockShape) (h : 0 < p.members.length) : p.lps = (p.members[0]'h).cvT.levelParams := by
  cases p with
  | mk members recs nP elim resSort large isProp =>
    cases members with
    | nil => simp at h
    | cons m ms => rfl

theorem numCtorsOf_flat : ∀ ms : List MemberShape, numCtorsOf ms = (flatCtors ms).length
  | [] => rfl
  | m :: ms => by simp [numCtorsOf, flatCtors_cons, numCtorsOf_flat ms]

section
variable {σ : Type}

theorem cellA_NewS (C : Ctx) (St : EStore) (fe : IFEnv) (EH : List (BitVec 64)) (envM tblM : Std.HashMap NIdx (BitVec 64))
    (H : List (BitVec 64)) (n : Nat) : cellA (ctxNewS C St fe EH envM tblM H) n = cellA C n := rfl

section
variable (C : Ctx) (St St' : EStore) (fe fe' : IFEnv) (EH EH' : List (BitVec 64))
  (envM envM' tblM : Std.HashMap NIdx (BitVec 64)) (H H' : List (BitVec 64))

theorem ctxH_newS : ctxH C H = ctxNewS C C.St C.fe C.EH C.envM C.tblM H := rfl
theorem ctxSt_newS : ctxSt (ctxNewS C St fe EH envM tblM H) St' = ctxNewS C St' fe EH envM tblM H := rfl
theorem ctxH_newS' : ctxH (ctxNewS C St fe EH envM tblM H) H' = ctxNewS C St fe EH envM tblM H' := rfl
theorem ctxNew_newS :
    ctxNew (ctxNewS C St fe EH envM tblM H) fe' EH' envM' H' = ctxNewS C St fe' EH' envM' tblM H' := rfl

end

/-- The contexts of a pass, one step. -/
theorem ctx_flat (C : Ctx) (H4 : List (BitVec 64)) (St4 : EStore) (fe : IFEnv) (EH : List (BitVec 64))
    (envM : Std.HashMap NIdx (BitVec 64)) (H5 : List (BitVec 64)) (St5 : EStore) (H6 : List (BitVec 64)) (St6 : EStore) :
    ctxSt (ctxH (ctxSt (ctxNew (ctxSt (ctxH C H4) St4) fe EH envM H5) St5) H6) St6 =
      ctxNewS C St6 fe EH envM C.tblM H6 := by
  rw [ctxH_newS C H4, ctxSt_newS, ctxNew_newS, ctxSt_newS, ctxH_newS', ctxSt_newS]

theorem cbk_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ cbkLocals → (ctxEnv C ++ cbkParams.zip vals).get x = none :=
  Knot.params_none C cbkLocals cbkParams vals (by decide) (by decide)

set_option maxHeartbeats 200000000 in
/-- **`checkBlock`** of an unnested block: any member and recursor count. -/
theorem cbk_spec (mode : ConLeche.CheckMode) (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hs : C.side = false) (hpl : C.saved = none) (hc : CBKCodes mode C) (hf : ConPanqueque.Front.FrontOK C)
    (hg : TblGate C.fe) (hF : FlagsOK C.fe) (hL : LitsPinned C.fe C.pins)
    (heqS : ∀ (C' : Ctx), SameLay C C' → CtxOK C' → ∀ (H : List (BitVec 64)) (u v : LIdx) (s : AState)
      (lu lv : ConLeche.Level), denoteL s.store.ls u = some lu → denoteL s.store.ls v = some lv → CachesOK s →
      SpecR (σ := σ) (Pre (ctxH C' H) s [(LEq.pLa, Enc.idxW u), (LEq.pLb, Enc.idxW v)]) LLeq.eqvBody s (lvlEq? u v)
        (fun o w s' st => LLeq.PostLB (ctxH C' H) o w s' st))
    (block : List IConstantInfo) (p₀ : BlockShape) (osh : Nat) (hsh : ShapeRep C C.H osh p₀)
    (hfa : CBKFacts mode C block p₀) (s : AState)
    (hck : ∃ env, CheckOK false env C.fe s ∧ ConLeche.EnvWF env ∧
      ConRon.Bridge.Inductives.EnvRel env C.fe s.store)
    (hpa : ∀ sa : AState, sa.pins = C.pins → Ext C.St sa.store → PinsOK sa) :
    SpecR (σ := σ) (Pre C s (cbkParams.zip [cellA C osh])) (cbkBody C) s (checkBlock mode C.fe block p₀) (PostBlk C) := by
  refine specR_prologue (postBlk_locals C) (cbk_none C _) ?_
  obtain ⟨hsp, hnP, hrl58, hlpsA, hmemA, hrecA, hrun⟩ := hfa
  refine specR_atEntry fun t00 ht00 => ?_
  have hx00 : Ext C.St s.store := ht00.sr.floor
  obtain ⟨env, hck0, henv0, hrel0⟩ := hck
  simp only [checkBlock]
  obtain ⟨⟨om, hom, hM⟩, ⟨orl, horl, hR⟩, hnP0, hel0, hrs0, hlg0, hip0, hfl0⟩ := id hsh
  refine UD.specR_heapLoadI' (C := C) cbkOm _ osh _ hom (by decide) (by simp +decide [sev, Env.get, cbkParams, ctxEnv]) ?_
  refine UD.specR_heapLoadI' (C := C) cbkNm0 (vv cbkOm) om _ hM.1 (by decide) (by simp [sev, Env.get_cons]) ?_
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN0 => ?_)
  have hml61 : p₀.members.length < 2 ^ 61 := by
    have hlay := hok.heapLay
    have : C.H.length ≤ C.HN := hHN0
    rcases Nat.eq_zero_or_pos p₀.members.length with h0 | hpos
    · omega
    · obtain ⟨oi, h1', -⟩ := hM.2 (p₀.members.length - 1) (by omega)
      have := (List.getElem?_eq_some_iff.mp h1').1; omega
  refine specR_guardI cbkNm0 p₀.members.length 55 (by decide) (by simp [Env.get_cons]) (by omega) (fun hml55 => ?_)
  rcases hmm : p₀.members with _ | ⟨ms0, mrest⟩
  · refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hmm])
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
  have hne : p₀.members ≠ [] := by rw [hmm]; simp
  rw [← hmm]
  have hpos0 : 0 < p₀.members.length := by rw [hmm]; simp
  refine specR_ifI _ 0 (by
      simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
      intro h; have := congrArg BitVec.toNat h; simp at this; omega)
    (fun h => absurd rfl h) (fun _ => ?_)
  refine UD.specR_heapLoadI' (C := C) cbkOrl _ (osh + 1) _ horl (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, cbkParams, ctxEnv]; exact cellA_add8 C osh) ?_
  refine UD.specR_heapLoadI' (C := C) cbkNrl (vv cbkOrl) orl _ hR.1 (by decide) (by simp [sev, Env.get_cons]) ?_
  rcases hrr0 : p₀.recs with _ | ⟨rc0, rrest⟩
  · refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hrr0])
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
  rw [← hrr0]
  have hrrl : p₀.recs.length < 2 ^ 58 := hrl58
  have hposr : 0 < p₀.recs.length := by rw [hrr0]; simp
  refine specR_ifI _ 0 (by
      simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
      intro h; have := congrArg BitVec.toNat h; simp at this; omega)
    (fun h => absurd rfl h) (fun _ => ?_)
  have hcl0 : ∀ m ∈ p₀.members, m.ctors.length < 2 ^ 58 := fun m hm => (hmemA m hm).2.2.1
  refine specR_congr (m' := (pure (nameNodup ((flatCtors p₀.members).map (·.1.name)) &&
      nameNodup (p₀.members.map (·.cvT.name))) : AM Bool) >>= fun b =>
      if (!b) = true then fail (CheckError.invalid "direct rec: duplicate constructor") else _)
    (by rw [pure_bind, Bool.not_and]; rfl) ?_
  refine specR_callNIH (C := C) cbkX fCnk cnkParams [vv cbkOm, vv cbkNm0] (cnkBody C)
    [cellA C om, BitVec.ofNat 64 p₀.members.length] (by decide) rfl (by decide) hc.cnk.self
    ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], trivial⟩
    (fun a w s' st => (pure (nameNodup ((flatCtors p₀.members).map (·.1.name)) &&
      nameNodup (p₀.members.map (·.cvT.name))) : AM Bool) s = .ok (a, s') ∧ PostB C a w s' st)
    (fun r w s' _ => r = (nameNodup ((flatCtors p₀.members).map (·.1.name)) &&
      nameNodup (p₀.members.map (·.cvT.name))) ∧ s' = s ∧ w = boolW r)
    (fun r w s' st ⟨hrun', H', hp', hw, hsr⟩ => by
      obtain ⟨e1, e2⟩ := AM.pure_ok hrun'
      exact ⟨H', hp', ⟨e1, e2, hw⟩, hsr⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu cnkParams _ rfl hlk)
      (cnk_spec (σ := σ) C hok hc.cnk p₀.members om hM (by omega) hcl0 C.H (List.prefix_refl _) s)))
    (fun b w s1 H1 hp1 ⟨eb, es1, hw⟩ => ?_)
  subst hw es1
  have hp1' : C.H <+: H1 := hp1
  cases hb : b
  · exact specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, boolW])
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, boolW])
    (fun h => absurd rfl h) (fun _ => ?_)
  have hnd : ((p₀.members.map (·.ctors)).flatten.map (·.1.name)).Nodup := by
    have h1 : nameNodup ((flatCtors p₀.members).map (·.1.name)) = true := by
      rw [eb] at hb; exact (Bool.and_eq_true _ _ ▸ hb).1
    exact nameNodup_nodup h1
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hok1 := ctxOK_H hok H1
  simp only [pinBoolTrue, pinBoolFalse, bind_assoc]
  refine specR_pinAtI hok1 PIN_BOOL_TRUE (by decide) cbkBt (by decide) ?_
  refine specR_pinAtI hok1 PIN_BOOL_FALSE (by decide) cbkBf (by decide) ?_
  refine specR_callPure (C := ctxH C H1) cbkX fMok mokParams [vv cbkOm, .const 0, vv cbkNm0, vv cbkBt, vv cbkBf]
    (mokBody C) [cellA C om, BitVec.ofNat 64 0, BitVec.ofNat 64 p₀.members.length,
      Enc.idxW ((ctxH C H1).pins.names[PIN_BOOL_TRUE]'(by rw [hok1.pinsRel.1]; decide)),
      Enc.idxW ((ctxH C H1).pins.names[PIN_BOOL_FALSE]'(by rw [hok1.pinsRel.1]; decide))] () (by decide) rfl
    (by decide) (by ctx_trg hc.mok.self)
    ⟨by simp +decide [sev, Env.get_cons], by simp [sev], by simp +decide [sev, Env.get_cons],
      by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], trivial⟩
    (PostKF (ctxH C H1) s1 (MembersOk (ctxH C H1).fe ((ctxH C H1).pins.names[PIN_BOOL_TRUE]'(by rw [hok1.pinsRel.1]; decide))
      ((ctxH C H1).pins.names[PIN_BOOL_FALSE]'(by rw [hok1.pinsRel.1]; decide)) (p₀.members.drop 0)))
    (fun _ _ _ H' => H' = H1 ∧ MembersOk C.fe ((ctxH C H1).pins.names[PIN_BOOL_TRUE]'(by rw [hok1.pinsRel.1]; decide))
      ((ctxH C H1).pins.names[PIN_BOOL_FALSE]'(by rw [hok1.pinsRel.1]; decide)) p₀.members)
    (fun a w s' st ⟨_, hP, hsr⟩ => ⟨H1, List.prefix_refl _, ⟨rfl, by simp only [List.drop_zero] at hP; exact hP⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu mokParams _ rfl hlk)
      (mok_spec (ctxH C H1) hok1 (by ctx_trg hc.mok) p₀.members om (ptrsRep_mono hp1' (fun _ _ h => memberRep_mono hp1' h) hM)
        (by omega) _ _ _ 0 s1 rfl (Nat.zero_le _)))
    (fun w H1' hpH ⟨eH, hmok⟩ => ?_)
  subst H1'
  rw [membersOk_contains hmok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hfresh : ∀ ms ∈ p₀.members, C.fe.find? ms.declared.name = none := fun ms hm => (hmok ms hm).2.2
  have hrmf : ∀ m ∈ p₀.members, RMMember C m := fun m hm => by
    obtain ⟨a1, a2, -, -, a5, -⟩ := hmemA m hm
    exact ⟨a2, by omega, a5⟩
  refine specR_callNIH (C := ctxH C H1) cbkSh2 fRms rmsParams [vv cbkSh] (rmsBody C) [cellA C osh] (by decide) rfl
    (by decide) (by ctx_trg hc.rms.self)
    ⟨by simp +decide [sev, Env.get_cons, Env.get, cbkParams, ctxEnv] <;> rfl, trivial⟩
    (fun r w s' st => reduceMembers mode C.fe p₀.nP p₀.members s1 = .ok (r, s') ∧ PostRMS (ctxH C H1) p₀ r w s' st)
    (fun r w s' H' => reduceMembers mode C.fe p₀.nP p₀.members s1 = .ok (r, s') ∧ ∃ o2, w = cellA C o2 ∧
      ShapeRep C H' o2 { p₀ with members := r })
    (fun r w s' st ⟨hrr, H', o2, hp', hw, hsh', hsr⟩ => ⟨H', hp', ⟨hrr, o2, hw, hsh'⟩, hsr⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu rmsParams _ rfl hlk)
      (rms_spec mode ra C hok hs hpl hc.rms p₀ osh H1
        (shapeRep_mono hp1' ⟨⟨om, hom, hM⟩, ⟨orl, horl, hR⟩, hnP0, hel0, hrs0, hlg0, hip0, hfl0⟩) (by omega) hrmf s1)))
    (fun ms' w s2 H2 hp2 ⟨hrmr, o2, ew, hsh2⟩ => ?_)
  subst ew
  have hp2' : H1 <+: H2 := hp2
  have hok2 := ctxOK_H hok H2
  refine specR_flushTopI hok2 hpl false flushCaches rfl (by decide) ?_
  generalize hsF : flushedS false s2 = s3
  have hbi := bi_spec (σ := σ) C hok hc.bi hc.nm p₀ om hM H2 (hp1'.trans hp2') s3
  refine specR_callNIH (C := ctxH C H2) cbkIr fBlockIsRec biParams [vv cbkOm, vv cbkNm0] (biBody C)
    [cellA C om, BitVec.ofNat 64 p₀.members.length] (by decide) rfl (by decide) (by ctx_trg hc.biS)
    ⟨by simp +decide [sev, Env.get_cons, Env.kill], by simp +decide [sev, Env.get_cons, Env.kill], trivial⟩
    (fun r w s' st => blockIsRec p₀ s3 = .ok (r, s') ∧ PostB (ctxH C H2) r w s' st)
    (fun r w s' _ => blockIsRec p₀ s3 = .ok (r, s') ∧ w = boolW r)
    (fun r w s' st ⟨hbr, H', hp', hw, hsr⟩ => ⟨H', hp', ⟨hbr, hw⟩, hsr⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu biParams _ rfl hlk)
      hbi))
    (fun isRec w s4 H4 hp4 ⟨hbir, hw⟩ => ?_)
  subst hw
  have hpre : cbkPre mode C.fe p₀ s1 = .ok ((ms', isRec), s4) := by
    unfold cbkPre
    rw [am_bind_run hrmr, am_bind_run (show flushCaches s2 = .ok ((), s3) by rw [← hsF]; rfl), am_bind_run hbir]
    rfl
  have hp4' : H2 <+: H4 := hp4
  have hp14 : C.H <+: H4 := hp1'.trans (hp2'.trans hp4')
  refine specR_atEntry fun t4 ht4 => ?_
  have hx4 : Ext C.St s4.store := ht4.sr.floor
  have hkeep := reduceMembers_keep p₀.members s1 s2 ms' hrmr
  have hlen' : ms'.length = p₀.members.length := memKeep_len hkeep
  have hne' : ms' ≠ [] := fun h => by rw [h] at hlen'; simp at hlen'; omega
  -- the reduced types live past the entry's floor: the pass runs at the floor `s4`
  refine specR_invRaise (R' := PostBlk (ctxSt C s4.store)) ?_
    (fun a w s' t hx h => postBlk_lower (C := C) hx a w s' t h)
  set C4 := ctxSt (ctxH C H4) s4.store with hC4
  have hok4' : CtxOK C4 := ctxOK_St (ctxOK_H hok H4) _
  have hsh4 : ShapeRep C H4 o2 { p₀ with members := ms' } := shapeRep_mono hp4' hsh2
  refine specR_callNC (C := C4) cbkQ fCps cpsParams [vv cbkSh2, vv cbkIr] (cpsBody C) [cellA C o2, boolW isRec]
    (by decide) rfl (by decide) (by ctx_trg hc.cps.self)
    ⟨by simp +decide [sev, Env.get_cons, Env.get, Env.kill, cbkParams, ctxEnv] <;> rfl,
      by simp +decide [sev, Env.get_cons], trivial⟩
    (fun a w s' st => checkBlockPass mode C.fe { p₀ with members := ms' } isRec s4 = .ok (a, s') ∧
      PostCPS C4 { p₀ with members := ms' } a w s' st)
    (fun q w s' C' => checkBlockPass mode C.fe { p₀ with members := ms' } isRec s4 = .ok (q, s') ∧ ∃ EH envM H o,
      C' = ctxNew C4 q.env1 EH envM H ∧ C.EH <+: EH ∧ H4 <+: H ∧ CtxOK (ctxNew C4 q.env1 EH envM H) ∧
      TblGate q.env1 ∧ FlagsOK q.env1 ∧ LitsPinned q.env1 C.pins ∧
      (∀ n, (∀ ms ∈ ms', ms.declared.name ≠ n) → q.env1.find? n = C.fe.find? n) ∧ w = cellA C o ∧
      (∃ o1, H[o]? = some (cellA C o1) ∧ ShapeRep C H o1 q.p) ∧
      (∃ s0 ip, q.p = { ({ p₀ with members := ms' } : BlockShape) with resSort := s0, isProp := ip } ∧
        ∃ l, denoteL s'.store.ls s0 = some l) ∧
      (∃ ob opp, H[o + 1]? = some (cellA C ob) ∧ H[ob]? = some (cellA C opp) ∧ BlkAt H opp (q.params.map Enc.idxW)) ∧
      (∃ ocb ord oms, H[o + 2]? = some (cellA C ocb) ∧ H[ocb]? = some (cellA C ord) ∧ ClassReadRep C H ord q.rd ∧
        H[ocb + 1]? = some (cellA C oms) ∧ TMBlk C H oms q.params q.cls) ∧
      (∃ ocp oo on outs, H[o + 3]? = some (cellA C ocp) ∧ H[ocp]? = some (cellA C oo) ∧ PRep C H oo (OutsRep C) outs ∧
        q.kinds = nestOutKinds outs ∧ H[ocp + 1]? = some (cellA C on) ∧ PRep C H on (NfRep C) q.tbl))
    (fun a w s' st ⟨hrun', EH, envM, H, o, h1, h2, h3, h4, h5⟩ => ⟨_, ⟨hrun', EH, envM, H, o, rfl, h1, h2, h3, h5⟩, h4⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu cpsParams _ rfl hlk)
      (cps_spec mode ra C4 hok4' hs hpl (by ctx_trg hc.cps) hg hF hL heqS { p₀ with members := ms' } hne' o2 hsh4
        isRec hnP (by show ms'.length < _; omega) (by show p₀.recs.length < _; omega)
        (fun m hm => by
          obtain ⟨m0, hm0, ed, en, ec, -, elp⟩ := memKeep_mem hkeep m hm
          obtain ⟨a1, a2, a3, -, ⟨ks, hkl, hks⟩, a6, a7⟩ := hmemA m0 hm0
          refine ⟨by rw [elp]; omega, by rw [en]; exact a2, by rw [ec]; exact a3,
            ⟨ks, by rw [elp]; exact hkl, fun j hj => ?_⟩, by rw [ed]; exact cvDen_ext a6 hx4,
            by rw [ed]; exact hfresh m0 hm0, fun c hc' => ?_⟩
          · rw [List.getElem_of_eq elp hj]
            exact hx4.lss.ls.ns _ _ (hks j (by rw [← elp]; exact hj))
          · rw [ec] at hc'
            exact ⟨cvDen_ext (a7 c hc').1 hx4, sumCtorOK_ext (C := ctxH C H4) hx4 (a7 c hc').2⟩)
        (fun r hr => ⟨(hrecA r hr).1, (hrecA r hr).2.1⟩)
        (fun r0 ip sa sb ctx holes hst hxa hd hb =>
          hrun.bn env s1 ms' isRec s4 r0 ip sa sb ctx holes hck0 henv0 hrel0 hx00 hpre hst hxa hd hb) s4)))
    (fun q w s5 C5 ⟨hqrun, EH5, envM5, H5, o, eC, hpE5, hp5, hok5, hg5, hF5, hL5, hf5, ew, ⟨o1, ho1, hsh1⟩,
      ⟨s0, ip, hqp, l0, hl0⟩, ⟨ob, opp, hob, hopp, hppb⟩, ⟨ocb, ord, oms, hocb, hord, hcrd, homs, htm⟩,
      ⟨ocp, oo, on, outs, hocp, hoo, houts, hkinds, hon, htbl⟩⟩ => ?_)
  subst eC ew
  have hqrun' : checkBlockPass mode C.fe { p₀ with members := ms' } isRec s4 = .ok (q, s5) := hqrun
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN5 => ?_)
  have hH5 : H5.length < 2 ^ 61 := by
    have := hok.heapLay; have h' : H5.length ≤ C.HN := hHN5; omega
  have hqpm : q.p.members = ms' := by rw [hqp]
  have hqpr : q.p.recs = p₀.recs := by rw [hqp]
  have hrd5 := checkBlockPass_rd hqrun
  have hrc0m : rc0 ∈ q.p.recs := by rw [hqpr, hrr0]; exact List.mem_cons_self
  have hrdB := hrd5 rc0 (by rw [hqpr, hrr0]; rfl)
  have hrP0 := (hrecA rc0 (by rw [hrr0]; exact List.mem_cons_self)).2.1
  have hrcB : ∀ c ∈ q.rd.recCls, c < 2 ^ 63 := fun c hc' => by have := hrdB.1 c hc'; omega
  have hcb : ∀ sl ∈ q.rd.slots, ∀ c C' ihs, sl = .minor c C' ihs → c < 2 ^ 63 ∧ ihs.length < 2 ^ 63 := by
    intro sl hsl c C' ihs hm
    refine ⟨by have := hrdB.2 sl hsl c C' ihs hm; omega, ?_⟩
    obtain ⟨os, orc, -, ⟨ps, hpl, -, hps⟩, -, -⟩ := hcrd
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hsl
    obtain ⟨op, -, hrep⟩ := hps k hk
    rw [hm] at hrep
    obtain ⟨-, -, -, oi, -, hpr⟩ := hrep
    have := pairsRep_len hpr; omega
  have hel : ∀ e ∈ q.tbl, e.ds.length < 2 ^ 61 := fun e he => by
    obtain ⟨os, hosl, -, hos⟩ := htbl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    obtain ⟨-, -, ⟨od, -, hb⟩, -⟩ := hos i hi (by omega)
    have := ConPanqueque.T.blkAt_len hb; simp only [List.length_map] at this; omega
  have hp5' : H4 <+: H5 := hp5
  have hpC5 : C.H <+: H5 := hp14.trans hp5'
  set C5 := ctxNew C4 q.env1 EH5 envM5 H5 with hC5
  refine specR_callPure (C := C5) cbkX fCfa cfaParams [vv cbkOm, .const 0, vv cbkNm0] cfaBody
    [cellA C om, BitVec.ofNat 64 0, BitVec.ofNat 64 p₀.members.length] () (by decide) rfl (by decide)
    (by ctx_trg hc.cfa)
    ⟨by simp +decide [sev, Env.get_cons, Env.get, Env.kill, cbkParams, ctxEnv], by simp [sev],
      by simp +decide [sev, Env.get_cons, Env.get, Env.kill, cbkParams, ctxEnv], trivial⟩
    (PostKF C5 s5 (∀ m ∈ p₀.members.drop 0, ∀ c ∈ m.ctors, C5.fe.find? c.1.name = none))
    (fun _ _ _ H' => H' = H5 ∧ ∀ m ∈ p₀.members, ∀ c ∈ m.ctors, q.env1.find? c.1.name = none)
    (fun a w s' st ⟨_, hP, hsr⟩ => ⟨H5, List.prefix_refl _, ⟨rfl, by simp only [List.drop_zero] at hP; exact hP⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu cfaParams _ rfl hlk)
      (cfa_spec C5 hok5 ⟨by ctx_trg hc.cfh, by ctx_trg hc.cfa⟩ p₀.members om
        (ptrsRep_mono hpC5 (fun _ _ h => memberRep_mono hpC5 h) hM) (by omega) hcl0 _ 0 s5 rfl (Nat.zero_le _)))
    (fun w H' _ ⟨eH, hcnew⟩ => ?_)
  subst H'
  refine specR_atEntry fun t5 ht5 => ?_
  have hx5 : Ext C.St s5.store := hx4.trans ht5.sr.floor
  refine specR_invRaise (R' := PostBlk (ctxSt C s5.store)) ?_
    (fun a w s' t hx h => postBlk_lower (C := ctxSt C s4.store) hx a w s' t h)
  set C5' := ctxSt C5 s5.store with hC5'
  have hok5' : CtxOK C5' := ctxOK_St hok5 _
  refine UD.specR_heapLoadI' (C := C5') cbkNp _ (osh + 2) _ (ConPanqueque.T.Decl.get_prefix hnP0.1 hpC5) (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, Env.kill, cbkParams, ctxEnv]; exact cellA_add_ofNat C osh 2) ?_
  have hbt := bta_spec (σ := σ) ra C5' hok5' ⟨by ctx_trg hc.cps.bdp.fga, by ctx_trg hc.bt, by ctx_trg hc.bta, by ctx_trg hc.btaCat⟩ p₀
    osh (shapeRep_mono hpC5 hsh) om
    (ptrsRep_mono hpC5 (fun _ _ h => memberRep_mono hpC5 h) hM) (by omega) (by omega) hlpsA
    (fun ms hm => by have := (hmemA ms hm).2.1; omega)
    (fun ms hm => fun c hc' => by have := (hmemA ms hm).2.2.2.1 c hc'; omega)
    (fun ms hm => by have := (hmemA ms hm).2.2.1; omega) _ 0 C5'.H s5 rfl (Nat.zero_le _)
    (List.prefix_refl _)
  rw [List.drop_zero, show projMembersFrom p₀ 0 p₀.members = p₀.projMembers from rfl] at hbt
  refine specR_callNIH (C := C5') cbkTq fBta btaParams [vv cbkOm, .const 0, vv cbkNm0, vv cbkNp, vv cbkSh] (btaBody C)
    [cellA C om, BitVec.ofNat 64 0, BitVec.ofNat 64 p₀.members.length, BitVec.ofNat 64 p₀.nP, cellA C osh] (by decide) rfl
    (by decide) (by ctx_trg hc.bta)
    ⟨by simp +decide [sev, Env.get_cons, Env.kill] <;> rfl, by simp +decide [sev, Env.get_cons, Env.kill],
      by simp +decide [sev, Env.get_cons, Env.kill] <;> rfl, by simp +decide [sev, Env.get_cons, Env.kill],
      by simp +decide [sev, Env.get_cons, Env.get, Env.kill, cbkParams, ctxEnv], trivial⟩
    (fun a w s' st => blockTables p₀ p₀.projMembers s5 = .ok (a, s') ∧ PostBTb C5' a w s' st)
    (fun o w s' H' => blockTables p₀ p₀.projMembers s5 = .ok (o, s') ∧ ∃ Q ob, o = some Q ∧ w = cellA C ob ∧
      PRep C H' ob (fun H o t => TblVRep C H o t) Q)
    (fun a w s' st ⟨hr, Q, H', ob, h1, h2, h3, h4, h5⟩ => ⟨H', h2, ⟨hr, Q, ob, h1, h3, h4⟩, h5⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu btaParams _ rfl hlk) hbt))
    (fun o w s6 H6 hp6 ⟨hbrun, Q, oQ, eo, ew, hqQ⟩ => ?_)
  subst eo ew
  simp only [unwrapOr, pure_bind]
  have hp6' : H5 <+: H6 := hp6
  have hpC6 : C.H <+: H6 := hpC5.trans hp6'
  refine specR_atEntry fun t6 ht6 => ?_
  have hx56 : Ext s5.store s6.store := ht6.sr.floor
  refine specR_invRaise (R' := PostBlk (ctxSt (ctxSt C s5.store) s6.store)) ?_
    (fun a w s' t hx h => postBlk_lower (C := ctxSt C s5.store) hx a w s' t h)
  have hok6 : CtxOK (ctxSt (ctxH C5' H6) s6.store) := ctxOK_St (ctxOK_H hok5' H6) _
  have eC6 : ctxSt (ctxH C5' H6) s6.store = ctxNewS C s6.store q.env1 EH5 envM5 C.tblM H6 :=
    ctx_flat C H4 s4.store q.env1 EH5 envM5 H5 s5.store H6 s6.store
  rw [eC6] at hok6 ⊢
  clear eC6
  set C6 := ctxNewS C s6.store q.env1 EH5 envM5 C.tblM H6 with hC6
  have hcell6 : ∀ n, cellA C6 n = cellA C n := fun n => cellA_NewS C _ _ _ _ _ _ n
  have hx6 : Ext C.St s6.store := hx5.trans hx56
  have htab := hrun.tables s5 Q s6 ⟨ht5.sr.twf⟩ hx5 hbrun
  have hsh6 := shapeRep_mono hp6' hsh1
  obtain ⟨⟨om1, hom1, hM1⟩, ⟨or1, hor1, hR1⟩, hnP1, hel1, hrs1, hlg1, hip1, hfl1⟩ := hsh6
  have h0q : 0 < q.p.members.length := by rw [hqpm]; omega
  obtain ⟨omr1, homr1, hmr1⟩ := hM1.2 0 h0q
  have hlp0 : (q.p.members[0]'h0q).cvT.levelParams = ms0.cvT.levelParams := by
    rw [List.getElem_of_eq hqpm h0q]
    have e := memKeep_get hkeep 0 (by rw [← hqpm]; exact h0q)
    simp only [memKeep, Prod.mk.injEq] at e
    rw [e.2.2.2.2]; simp [hmm]
  obtain ⟨⟨oc1, hoc1, hcv1⟩, -, -, -⟩ := hmr1
  obtain ⟨wl1, hwl1, olp1, hwo1, hlpb1⟩ := hcv1.2.1
  rw [hlp0] at hlpb1
  have hlpq : q.p.lps = ms0.cvT.levelParams := by rw [← hlp0]; exact lps_eq_head q.p h0q
  refine UD.specR_heapLoadI' (C := C6) cbkO1 (vv cbkQ) o _ (ConPanqueque.T.Decl.get_prefix ho1 hp6') (by decide)
    (by simp +decide [sev, Env.get_cons, hcell6, Env.kill] <;> rfl) ?_
  refine UD.specR_heapLoadI' (C := C6) cbkOm1 (vv cbkO1) o1 _ hom1 (by decide) (by simp [sev, Env.get_cons, hcell6] <;> rfl) ?_
  refine UD.specR_heapLoadI' (C := C6) cbkOmr1 _ (om1 + 1 + 0) _ homr1 (by decide)
    (by simp +decide [sev, Env.get_cons, hcell6]; exact cellA_add8 C om1) ?_
  refine UD.specR_heapLoadI' (C := C6) cbkOc1 (vv cbkOmr1) omr1 _ hoc1 (by decide) (by simp [sev, Env.get_cons, hcell6] <;> rfl) ?_
  refine UD.specR_heapLoadI' (C := C6) cbkOlw _ (oc1 + 1) _ hwl1 (by decide)
    (by simp +decide [sev, Env.get_cons, hcell6]; exact cellA_add8 C oc1) ?_
  rw [hwo1]
  refine UD.specR_heapLoadI' (C := C6) cbkOr1 _ (o1 + 1) _ hor1 (by decide)
    (by simp +decide [sev, Env.get_cons, hcell6]; exact cellA_add8 C o1) ?_
  refine UD.specR_heapLoadI' (C := C6) cbkOb _ (o + 1) _ (ConPanqueque.T.Decl.get_prefix hob hp6') (by decide)
    (by simp +decide [sev, Env.get_cons, hcell6, Env.kill]; exact cellA_add8 C o) ?_
  refine UD.specR_heapLoadI' (C := C6) cbkOpp (vv cbkOb) ob _ (ConPanqueque.T.Decl.get_prefix hopp hp6') (by decide) (by simp [sev, Env.get_cons, hcell6] <;> rfl) ?_
  have hppb6 := blkAt_mono hppb hp6'
  have hnpp : H6[opp]? = some (BitVec.ofNat 64 q.params.length) := by simpa using hppb6.1
  refine UD.specR_heapLoadI' (C := C6) cbkNpp (vv cbkOpp) opp _ hnpp (by decide) (by simp [sev, Env.get_cons, hcell6] <;> rfl) ?_
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
  have hbpp := blkAt_len hok6 hHN hppb6
  simp only [List.length_map] at hbpp
  refine specR_guardI cbkNpp q.params.length 56 (by decide) (by simp [Env.get_cons]) (by omega) (fun hpml => ?_)
  refine UD.specR_heapLoadI' (C := C6) cbkOcb _ (o + 2) _ (ConPanqueque.T.Decl.get_prefix hocb hp6') (by decide)
    (by simp +decide [sev, Env.get_cons, hcell6, Env.kill]; exact cellA_add_ofNat C o 2) ?_
  refine UD.specR_heapLoadI' (C := C6) cbkOrd (vv cbkOcb) ocb _ (ConPanqueque.T.Decl.get_prefix hord hp6') (by decide) (by simp [sev, Env.get_cons, hcell6] <;> rfl) ?_
  obtain ⟨os, orc, hos, hsb, horc, hrcb⟩ := classReadRep_mono hp6' hcrd
  refine UD.specR_heapLoadI' (C := C6) cbkOs (vv cbkOrd) ord _ hos (by decide) (by simp [sev, Env.get_cons, hcell6] <;> rfl) ?_
  obtain ⟨sps, hspl, hspb, hspr⟩ := hsb
  have hnsl : H6[os]? = some (BitVec.ofNat 64 q.rd.slots.length) := by simpa [hspl] using hspb.1
  refine UD.specR_heapLoadI' (C := C6) cbkNsl (vv cbkOs) os _ hnsl (by decide) (by simp [sev, Env.get_cons, hcell6] <;> rfl) ?_
  have hbsl := blkAt_len hok6 hHN hspb
  simp only [List.length_map] at hbsl
  refine specR_guardI cbkNsl q.rd.slots.length 56 (by decide) (by simp [Env.get_cons]) (by omega) (fun hsl => ?_)
  refine UD.specR_heapLoadI' (C := C6) cbkOrc _ (ord + 1) _ horc (by decide)
    (by simp +decide [sev, Env.get_cons, hcell6]; exact cellA_add8 C ord) ?_
  refine UD.specR_heapLoadI' (C := C6) cbkOms _ (ocb + 1) _ (ConPanqueque.T.Decl.get_prefix homs hp6') (by decide)
    (by simp +decide [sev, Env.get_cons, hcell6]; exact cellA_add8 C ocb) ?_
  have htm6 := tmBlk_mono hp6' htm
  obtain ⟨tps, htpl, htpb, htpr⟩ := htm6
  have hncl : H6[oms]? = some (BitVec.ofNat 64 q.cls.length) := by simpa [htpl] using htpb.1
  refine UD.specR_heapLoadI' (C := C6) cbkNcl (vv cbkOms) oms _ hncl (by decide) (by simp [sev, Env.get_cons, hcell6] <;> rfl) ?_
  have hbcl := blkAt_len hok6 hHN htpb
  simp only [List.length_map] at hbcl
  refine specR_guardI cbkNcl q.cls.length 58 (by decide) (by simp [Env.get_cons]) (by omega) (fun hclsl => ?_)
  refine specR_callPure (C := C6) cbkX fCcm ccmParams [vv cbkOms, .const 0, vv cbkNcl] ccmBody
    [cellA C oms, BitVec.ofNat 64 0, BitVec.ofNat 64 q.cls.length] () (by decide) rfl (by decide) (by ctx_trg hc.ccm)
    ⟨by simp +decide [sev, Env.get_cons, hcell6] <;> rfl, by simp [sev], by simp +decide [sev, Env.get_cons, hcell6], trivial⟩
    (PostKF C6 s6 (∀ m ∈ q.cls.drop 0, m.ds.length < 2 ^ 58 ∧ ∀ c ∈ m.ctors, c.2 < 2 ^ 56))
    (fun _ _ _ H' => H' = H6 ∧ ∀ m ∈ q.cls, m.ds.length < 2 ^ 58 ∧ ∀ c ∈ m.ctors, c.2 < 2 ^ 56)
    (fun a w s' st ⟨_, hP, hsr⟩ => ⟨H6, List.prefix_refl _, ⟨rfl, by simpa using hP⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ccmParams _ rfl hlk)
      (ccm_spec C6 hok6 (by ctx_trg hc.ccm) (by ctx_trg hc.cfb) q.cls oms (tmBlkR_of_tmBlk ⟨tps, htpl, htpb, htpr⟩) _ 0 s6 rfl (Nat.zero_le _)))
    (fun w H' _ ⟨eH, hclsF⟩ => ?_)
  subst H'
  refine UD.specR_heapLoadI' (C := C6) cbkOcp _ (o + 3) _ (ConPanqueque.T.Decl.get_prefix hocp hp6') (by decide)
    (by simp +decide [sev, Env.get_cons, hcell6, Env.kill]; exact cellA_add_ofNat C o 3) ?_
  refine UD.specR_heapLoadI' (C := C6) cbkOo (vv cbkOcp) ocp _ (ConPanqueque.T.Decl.get_prefix hoo hp6') (by decide) (by simp [sev, Env.get_cons, hcell6] <;> rfl) ?_
  have houts6 := pRep_mono hp6' (fun _ _ h => outsRep_mono hp6' h) houts
  have hnoo : H6[oo]? = some (BitVec.ofNat 64 outs.length) := by
    obtain ⟨ops, hopl, hopb, -⟩ := houts6; simpa [hopl] using hopb.1
  refine UD.specR_heapLoadI' (C := C6) cbkNoo (vv cbkOo) oo _ hnoo (by decide) (by simp [sev, Env.get_cons, hcell6] <;> rfl) ?_
  refine specR_callPure (C := C6) cbkF fKf3 kf3Params [vv cbkOo, .const 0, vv cbkNoo] kf3Body
    [cellA C oo, BitVec.ofNat 64 0, BitVec.ofNat 64 outs.length] () (by decide) rfl (by decide) (by ctx_trg hc.kf3)
    ⟨by simp +decide [sev, Env.get_cons, hcell6] <;> rfl, by simp [sev], by simp +decide [sev, Env.get_cons, hcell6], trivial⟩
    (PostKB C6 s6 (∀ x ∈ outs.drop 0, ∀ y ∈ x, ∀ k ∈ y.1, k.flat = true))
    (fun _ w _ H' => H' = H6 ∧ ∃ b : Bool, w = boolW b ∧ (b = true ↔ ∀ x ∈ outs, ∀ y ∈ x, ∀ k ∈ y.1, k.flat = true))
    (fun a w s' st ⟨_, ⟨b, hw, hb⟩, hsr⟩ => ⟨H6, List.prefix_refl _, ⟨rfl, b, hw, by simpa using hb⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu kf3Params _ rfl hlk)
      (kf3_spec C6 hok6 (by ctx_trg hc.kf1) (by ctx_trg hc.kf2) (by ctx_trg hc.kf3) outs oo houts6 _ 0 s6 rfl (Nat.zero_le _)))
    (fun w H' _ ⟨eH, bF, hwF, hbF⟩ => ?_)
  subst H' hwF
  refine UD.specR_heapLoadI' (C := C6) cbkOn _ (ocp + 1) _ (ConPanqueque.T.Decl.get_prefix hon hp6') (by decide)
    (by simp +decide [sev, Env.get_cons, hcell6]; exact cellA_add8 C ocp) ?_
  have htbl6 := pRep_mono hp6' (fun _ _ h => nfRep_mono hp6' h) htbl
  obtain ⟨tbps, htbl_l, htbl_b, -⟩ := htbl6
  have hntb : H6[on]? = some (BitVec.ofNat 64 q.tbl.length) := by simpa [htbl_l] using htbl_b.1
  refine UD.specR_heapLoadI' (C := C6) cbkNtb (vv cbkOn) on _ hntb (by decide) (by simp [sev, Env.get_cons, hcell6] <;> rfl) ?_
  have hbtb := blkAt_len hok6 hHN htbl_b
  simp only [List.length_map] at hbtb
  refine specR_guardI cbkNtb q.tbl.length 58 (by decide) (by simp [Env.get_cons]) (by omega) (fun htl => ?_)
  have hR1' : PtrsRep C H6 or1 (RecRep C H6) p₀.recs := by rw [← hqpr]; exact hR1
  refine specR_callPure (C := C6) cbkA fRtk rtkParams [vv cbkOr1, .const 0, vv cbkNrl, vv cbkNm0] rtkBody
    [cellA C or1, BitVec.ofNat 64 0, BitVec.ofNat 64 p₀.recs.length, BitVec.ofNat 64 p₀.members.length] () (by decide)
    rfl (by decide) (by ctx_trg hc.rtk)
    ⟨by simp +decide [sev, Env.get_cons, hcell6, Env.get, Env.kill, cbkParams, ctxEnv] <;> rfl, by simp [sev],
      by simp +decide [sev, Env.get_cons, hcell6, Env.get, Env.kill, cbkParams, ctxEnv] <;> rfl,
      by simp +decide [sev, Env.get_cons, hcell6, Env.get, Env.kill, cbkParams, ctxEnv] <;> rfl, trivial⟩
    (PostKB C6 s6 (∃ rc ∈ p₀.recs.drop 0, p₀.members.length ≤ rc.tgt))
    (fun _ w _ H' => H' = H6 ∧ ∃ b : Bool, w = boolW b ∧ (b = true ↔ ∃ rc ∈ p₀.recs, p₀.members.length ≤ rc.tgt))
    (fun a w s' st ⟨_, ⟨b, hw, hb⟩, hsr⟩ => ⟨H6, List.prefix_refl _, ⟨rfl, b, hw, by simpa using hb⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu rtkParams _ rfl hlk)
      (rtk_spec C6 hok6 (by ctx_trg hc.rtk) p₀.recs or1 hR1' p₀.members.length (by omega) _ 0 s6 rfl (Nat.zero_le _)))
    (fun w H' _ ⟨eH, bA, hwA, hbA⟩ => ?_)
  subst H' hwA
  refine UD.specR_heapLoadI' (C := C6) cbkNp1 _ (o1 + 2) _ hnP1.1 (by decide)
    (by simp +decide [sev, Env.get_cons, hcell6]; exact cellA_add_ofNat C o1 2) ?_
  refine UD.specR_heapLoadI' (C := C6) cbkRs1 _ (o1 + 4) _ hrs1 (by decide)
    (by simp +decide [sev, Env.get_cons, hcell6]; exact cellA_add_ofNat C o1 4) ?_
  have hM6 : PtrsRep C H6 om (MemberRep C H6) p₀.members := ptrsRep_mono hpC6 (fun _ _ h => memberRep_mono hpC6 h) hM
  refine specR_pureBind () ?_
  refine specR_callNIM (C := C6) cbkNct2 fCct cctParams [vv cbkOm, .const 0, vv cbkNm0] cctBody
    [cellA C om, BitVec.ofNat 64 0, BitVec.ofNat 64 p₀.members.length] (by decide) rfl (by decide) (by ctx_trg hc.cnk.cct)
    ⟨by simp +decide [sev, Env.get_cons, hcell6, Env.get, Env.kill, cbkParams, ctxEnv] <;> rfl, rfl,
      by simp +decide [sev, Env.get_cons, hcell6, Env.get, Env.kill, cbkParams, ctxEnv] <;> rfl, trivial⟩
    (PostCnt C6 s6 (flatCtors (p₀.members.drop 0)).length) (fun _ _ _ _ h => h.2.2.2)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu cctParams _ rfl hlk)
      (cct_spec C6 (by ctx_trg hc.cnk.cct) p₀.members om hM6 (by omega) hcl0 _ 0 s6 rfl (Nat.zero_le _)))
    (fun _ w s6' st ⟨hs6', hlt, hw, _⟩ => ?_)
  subst s6' hw
  simp only [List.drop_zero] at hlt
  obtain ⟨qps, hqQl, hqQb, hqQr⟩ := hqQ
  have hnqq : H6[oQ]? = some (BitVec.ofNat 64 Q.length) := by simpa [hqQl] using hqQb.1
  refine UD.specR_heapLoadI' (C := C6) cbkNqq (vv cbkTq) oQ _ hnqq (by decide)
    (by simp +decide [sev, Env.get_cons, hcell6, Env.kill] <;> rfl) ?_
  have hbq := blkAt_len hok6 hHN hqQb
  simp only [List.length_map] at hbq
  refine specR_guardI cbkNqq Q.length 58 (by decide) (by simp [Env.get_cons]) (by omega) (fun hQ1 => ?_)
  have hnc_eq : q.p.numCtors = (flatCtors p₀.members).length := by
    simp only [BlockShape.numCtors, hqpm]; rw [numCtorsOf_flat, flatCtors_of_ctors (memKeep_ctors hkeep)]
  have hclsL : ∀ m ∈ q.cls, m.ctors.length < 2 ^ 58 := by
    intro m hm
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
    obtain ⟨op, -, hrep, -⟩ := htpr k hk
    obtain ⟨-, -, -, -, -, -, -, ⟨oc, -, hcr⟩, -, -⟩ := hrep
    have hcap := hok6.heapCap
    rcases Nat.eq_zero_or_pos q.cls[k].ctors.length with h0 | hpos
    · omega
    · obtain ⟨o', h1, -⟩ := hcr.2 (q.cls[k].ctors.length - 1) (by omega)
      have := (List.getElem?_eq_some_iff.mp h1).1
      have : H6.length ≤ C6.HN := hHN
      omega
  have hiffF : nestKindsFlat q.kinds = true ↔ ∀ x ∈ outs, ∀ y ∈ x, ∀ k ∈ y.1, k.flat = true := by
    rw [hkinds]
    simp [nestKindsFlat, nestOutKinds, List.all_map, List.all_eq_true]
  have hbFeq : bF = nestKindsFlat q.kinds := Bool.eq_iff_iff.mpr (hbF.trans hiffF.symm)
  have hbAeq : bA = q.p.recs.any (fun rc => !(decide (rc.tgt < q.p.k))) := by
    apply Bool.eq_iff_iff.mpr
    rw [hbA, hqpr]
    simp [List.any_eq_true, BlockShape.k, hqpm, hlen']
  have hnbv : (boolW bF ^^^ 1#64) ||| boolW bA = boolW (blockNestedBit q.p q.kinds) := by
    unfold blockNestedBit
    rw [← hbFeq]
    cases bF
    · simp only [Bool.false_eq_true, ite_false]
      cases bA <;> decide
    · simp only [ite_true]
      rw [← hbAeq]
      cases bA <;> decide
  refine specR_assignI cbkNb _ (boolW (blockNestedBit q.p q.kinds)) (by decide)
    (by simp +decide [sev, Env.get_cons, hcell6]; exact hnbv) ?_
  have hcF : CTBCodes mode ({ C with fe := q.env1, EH := EH5, envM := envM5, H := H6, St := s6.store } : Ctx) := by
    ctx_trg hc.ctb
  refine specR_callNC (C := C6) cbkR fCtb ctbParams
    [vv cbkO1, vv cbkOpp, vv cbkOn, vv cbkNtb, vv cbkOlw, vv cbkOpp, vv cbkNpp, vv cbkOs, vv cbkNsl, vv cbkOm1,
      vv cbkNct2, vv cbkNp1, vv cbkRs1, vv cbkTq, vv cbkOms, vv cbkNcl, vv cbkOrc, vv cbkNb] ctbBody
    [cellA C o1, cellA C opp, cellA C on, BitVec.ofNat 64 q.tbl.length, cellA C olp1, cellA C opp,
      BitVec.ofNat 64 q.params.length, cellA C os, BitVec.ofNat 64 q.rd.slots.length, cellA C om1,
      BitVec.ofNat 64 q.p.numCtors, BitVec.ofNat 64 q.p.nP, Enc.idxW q.p.resSort, cellA C oQ, cellA C oms,
      BitVec.ofNat 64 q.cls.length, cellA C orc, boolW (blockNestedBit q.p q.kinds)] (by decide) rfl (by decide) hcF.self
    ⟨by simp +decide [sev, Env.get_cons, hcell6, Env.get, Env.kill, cbkParams, ctxEnv] <;> rfl,
      by simp +decide [sev, Env.get_cons, hcell6, Env.get, Env.kill, cbkParams, ctxEnv] <;> rfl,
      by simp +decide [sev, Env.get_cons, hcell6, Env.get, Env.kill, cbkParams, ctxEnv] <;> rfl,
      by simp +decide [sev, Env.get_cons, hcell6, Env.get, Env.kill, cbkParams, ctxEnv] <;> rfl,
      by simp +decide [sev, Env.get_cons, hcell6, Env.get, Env.kill, cbkParams, ctxEnv] <;> rfl,
      by simp +decide [sev, Env.get_cons, hcell6, Env.get, Env.kill, cbkParams, ctxEnv] <;> rfl,
      by simp +decide [sev, Env.get_cons, hcell6, Env.get, Env.kill, cbkParams, ctxEnv] <;> rfl,
      by simp +decide [sev, Env.get_cons, hcell6, Env.get, Env.kill, cbkParams, ctxEnv] <;> rfl,
      by simp +decide [sev, Env.get_cons, hcell6, Env.get, Env.kill, cbkParams, ctxEnv] <;> rfl,
      by simp +decide [sev, Env.get_cons, hcell6, Env.get, Env.kill, cbkParams, ctxEnv] <;> rfl,
      by simp +decide [sev, Env.get_cons, hcell6, Env.get, Env.kill, cbkParams, ctxEnv, hnc_eq] <;> rfl,
      by simp +decide [sev, Env.get_cons, hcell6, Env.get, Env.kill, cbkParams, ctxEnv] <;> rfl,
      by simp +decide [sev, Env.get_cons, hcell6, Env.get, Env.kill, cbkParams, ctxEnv] <;> rfl,
      by simp +decide [sev, Env.get_cons, hcell6, Env.get, Env.kill, cbkParams, ctxEnv] <;> rfl,
      by simp +decide [sev, Env.get_cons, hcell6, Env.get, Env.kill, cbkParams, ctxEnv] <;> rfl,
      by simp +decide [sev, Env.get_cons, hcell6, Env.get, Env.kill, cbkParams, ctxEnv] <;> rfl,
      by simp +decide [sev, Env.get_cons, hcell6, Env.get, Env.kill, cbkParams, ctxEnv] <;> rfl, by simp +decide [sev, Env.get_cons, hcell6], trivial⟩
    (PostCB C6 (consBlockCtors q.p.nP q.p.ctorGroups C6.fe))
    (fun fe₂ w s' C' => ∃ EH envM H, C' = ctxNew C6 fe₂ EH envM H ∧ C6.EH <+: EH ∧ C6.H <+: H ∧
      CtxOK (ctxNew C6 fe₂ EH envM H) ∧ TblGate fe₂ ∧ FlagsOK fe₂ ∧ LitsPinned fe₂ C6.pins ∧
      (∀ n, fe₂.find? n = (consBlockCtors q.p.nP q.p.ctorGroups C6.fe).find? n) ∧
      (∀ n, fe₂.findTable? n = (consBlockCtors q.p.nP q.p.ctorGroups C6.fe).findTable? n))
    (fun a w s' st ⟨EH, envM, H, h1, h2, h3, h4, h5⟩ => ⟨_, ⟨EH, envM, H, rfl, h1, h2, h3, h5⟩, h4⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ctbParams _ rfl hlk)
      (ctb_spec mode ra C6 hok6 hs hpl hcF (by obtain ⟨⟩ := hf; constructor <;> assumption) hg5 hF5 hL5
        (heqS C6 rfl hok6) q q.p rfl rfl (by rw [hqpm]; exact hne') (by rw [hqpm, hlen']; omega) block
        (by
          rw [hqp]
          obtain ⟨cvTs, cs, rs, h1, h2, h3, h4⟩ := hsp
          refine ⟨cvTs, cs, rs, h1, ?_, h3, ?_⟩
          · rw [h2]; show p₀.members.length = ms'.length; rw [hlen']
          · rw [← h4]
            show (ms'.map (·.ctors)).flatten.map (·.1.name) = (p₀.members.map (·.ctors)).flatten.map (·.1.name)
            rw [memKeep_ctors hkeep]) o1 (shapeRep_mono hp6' hsh1)
        (by rw [hlpq]; exact (hmemA ms0 (by rw [hmm]; exact List.mem_cons_self)).1)
        (fun rc hrc => by rw [hqpr] at hrc; exact (hrecA rc hrc).2.2.2.1)
        (fun rc hrc => by
          rw [hqpr] at hrc
          obtain ⟨kr, hkr, hkrs⟩ := (hrecA rc hrc).2.2.2.2.1
          exact ⟨kr, hkr, fun j hj => hx6.lss.ls.ns _ _ (hkrs j hj)⟩)
        (fun rc hrc => by rw [hqpr] at hrc; exact (hrecA rc hrc).2.2.1) (by rw [hqpr]; exact hrl58) l0
        (by show denoteL s6.store.ls q.p.resSort = _; rw [hqp]; exact denoteL_ext hl0 hx56)
        (by rw [hnc_eq]; omega) (by rw [hqp]; show p₀.nP < _; omega) opp hppb6 hpml on
        (pRep_mono hp6' (fun _ _ h => nfRep_mono hp6' h) htbl) htl hel hclsl
        (fun m hm => ⟨hclsL m hm, (hclsF m hm).1⟩)
        (fun m hm c hc' => (hclsF m hm).2 c hc')
        (by rw [hqpm]; intro m hm; obtain ⟨m0, hm0, -, -, ec, -, -⟩ := memKeep_mem hkeep m hm; rw [ec]; exact hcl0 m0 hm0)
        (by rw [hqpm]; intro m hm c hc'; obtain ⟨m0, hm0, -, -, ec, -, -⟩ := memKeep_mem hkeep m hm; rw [ec] at hc'; exact cvDen_ext ((hmemA m0 hm0).2.2.2.2.2.2 c hc').1 hx6)
        (by rw [hqpm, memKeep_ctors hkeep]; exact hnd)
        (by rw [hqpm]; intro m hm c hc'; obtain ⟨m0, hm0, -, -, ec, -, -⟩ := memKeep_mem hkeep m hm; rw [ec] at hc'; exact hcnew m0 hm0 c hc')
        (by rw [hqpm]; intro m hm; obtain ⟨m0, hm0, -, en, -, -, -⟩ := memKeep_mem hkeep m hm; rw [en]; exact (hmemA m0 hm0).2.1)
        olp1 (by rw [hlpq]; exact hlpb1) opp hppb6 (by omega) os ⟨sps, hspl, hspb, hspr⟩ hsl hcb
        om1 hM1 (by rw [hqp]; simp only [BlockShape.k]; omega) orc hrcb hrcB oms ⟨tps, htpl, htpb, htpr⟩ Q
        hQ1 oQ ⟨qps, hqQl, hqQb, hqQr⟩
        (fun t ht => (htab t ht).2.1)
        (fun t ht => by obtain ⟨-, -, b1, b2, b3, b4⟩ := htab t ht; exact ⟨by omega, b2, by omega, b4⟩)
        (by
          rw [hqpm]; intro m hm
          obtain ⟨m0, hm0, -, en, ec, -, -⟩ := memKeep_mem hkeep m hm
          have hm1 := hmemA m0 hm0
          refine ⟨by rw [en]; exact hm1.2.1, by rw [ec]; exact hm1.2.2.1, fun i hi => ?_⟩
          have hci : m.ctors[i] ∈ m0.ctors := by rw [← ec]; exact List.getElem_mem hi
          have hso := sumCtorOK_ext (C := C) (St := s6.store) hx6 (hm1.2.2.2.2.2.2 _ hci).2
          rw [hqp]; exact hso) s6
        (fun s3 g0 cvRis s7 pre s1' s' cvs hc3 hga hpb h => by
          rw [show C6.fe = q.env1 from rfl] at hga h
          exact hrun.crt _ env s1 ms' isRec s4 q s5 Q s6 s3 g0 cvRis s7
            pre s1' s' cvs hck0 henv0 hrel0 hx00 hpre hqrun' hbrun hc3 hga hpb h)))
    (fun fe₂ w s7 C7 ⟨EH7, envM7, H7, eC, hpE7, hp7, hok7, hg7, hF7, hL7, hf7, ht7⟩ => ?_)
  subst eC
  have hp7' : H6 <+: H7 := hp7
  simp only [IFEnv.pushDelta]
  let CF7 : Ctx := { C with fe := fe₂, EH := EH7, envM := envM7, H := H7, St := s6.store }
  have hcR : RIACodes CF7 := ⟨by ctx_trg hc.rin, by ctx_trg hc.ria⟩
  have hti : TICodes CF7 :=
    ⟨by ctx_trg hc.ti.self, by ctx_trg hc.ti.tw, hc.ti.cp, hc.ti.mS, hc.ti.mI, hc.ti.mG, hc.ti.mP⟩
  have hok7F : CtxOK CF7 := hok7
  have hqQF : PRep CF7 CF7.H oQ (fun H o t => TblVRep CF7 H o t) Q :=
    pRep_mono (hp7' : H6 <+: H7) (fun _ _ h => tblVRep_mono hp7' h) ⟨qps, hqQl, hqQb, hqQr⟩
  refine specR_mono (P := Inv CF7 s7 _ [] _) (R := PostBlk CF7)
    (ci_spec ra CF7 hok7F hcR hti hc.cp hc.ms hc.mi hc.cfh.g hc.cfh.p hg7 hF7 hL7 p₀ (by simp [BlockShape.k]; omega)
      p₀.recs or1
      (ptrsRep_mono hp7' (fun _ _ h => recRep_mono hp7' h) hR1') (by omega)
      (fun rc hrc sa sb f hst hpins hx h =>
        hrun.fires rc hrc sa sb f hst (hpa sa hpins (hx6.trans hx)) (hx6.trans hx) h)
      (fun r hr => by have := (hrecA r hr).2.2.2.1; omega)
      (fun r hr => cvDen_ext (hrecA r hr).2.2.2.2.2 hx6) Q hQ1 oQ hqQF
      (fun t ht => by obtain ⟨b0, -, b1, b2, b3, b4⟩ := htab t ht; exact ⟨b0, by omega, by omega, by omega, b3⟩)
      s7 _ _ (by decide) (by simp +decide [Env.get_cons, Env.get, Env.kill, cbkParams, ctxEnv] <;> rfl)
      (by simp +decide [Env.get_cons, Env.get, Env.kill, cbkParams, ctxEnv] <;> rfl)
      (by simp +decide [Env.get_cons, Env.get, Env.kill, cbkParams, ctxEnv] <;> rfl)
      (by simp +decide [Env.get_cons, Env.get, Env.kill, cbkParams, ctxEnv] <;> rfl)
      (by simp +decide [Env.get_cons, Env.get, Env.kill, cbkParams, ctxEnv] <;> rfl)
      (by simp +decide [Env.get_cons, Env.get, Env.kill, cbkParams, ctxEnv, BlockShape.k] <;> rfl))
    (fun t ht => ht)
    (fun a w s' t ⟨EH, envM, tblM, H, h1, h2, h3, h4, h5⟩ =>
      ⟨EH, envM, tblM, H, hpE5.trans (hpE7.trans h1), hpC6.trans (hp7'.trans h2), h3, h4, h5⟩)


end

end ConPanqueque.T.Ind
