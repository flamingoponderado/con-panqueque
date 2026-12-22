import ConPanqueque.T.Ind.CtxTrG
import ConPanqueque.T.Ind.RecInstall
import ConPanqueque.T.Decl.FeSwitch
import ConPanqueque.T.Ind.IdxSorts
import ConPanqueque.T.Ind.IdxSortsAll
import ConPanqueque.T.Ind.ConsCtorsAll
import ConPanqueque.T.Ind.StreamPush
import ConPanqueque.T.Ind.BlockFlags
import ConPanqueque.T.Ind.BlockBound

/-!
# `checkBlockTail` (one member, one recursor)

`cqBody`: the block's tables (none or one) checked.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

def cqQ := ofString "cq_q"
def cqN := ofString "cq_n"
def cqT := ofString "cq_t"
def cqX := ofString "cq_x"
def fCq := ofString "checkBlockTables"

def cqParams : List MlS := [cqQ]
def cqLocals : List MlS := [cqN, cqT, cqX]

def cqlQ := ofString "cql_q"
def cqlI := ofString "cql_i"
def cqlN := ofString "cql_n"
def cqlT := ofString "cql_t"
def cqlX := ofString "cql_x"
def cqlR := ofString "cql_r"
def fCql := ofString "checkBlockTablesFrom"

def cqlParams : List MlS := [cqlQ, cqlI, cqlN]
def cqlLocals : List MlS := [cqlT, cqlX, cqlR]

def cqlBody : ProgHOL 64 := prologue cqlLocals
  (.ite (.cmp .lower (vv cqlI) (vv cqlN))
    (.seq (.assign .local cqlT (.load .one (.op .add [vv cqlQ, .op .add [.panop .mul [vv cqlI, .const 8], .const 8]])))
    (.seq (.call (some (some (.local, cqlX), none)) fCst [vv cqlT])
    (.seq (.call (some (some (.local, cqlR), none)) fCql [vv cqlQ, .op .add [vv cqlI, .const 1], vv cqlN])
      (.return (.const 0)))))
    (.return (.const 0)))

def cqBody : ProgHOL 64 := prologue cqLocals
  (.seq (.assign .local cqN (.load .one (vv cqQ)))
  (.seq (.call (some (some (.local, cqX), none)) fCql [vv cqQ, .const 0, vv cqN]) (.return (.const 0))))

structure CQCodes (C : Ctx) : Prop where
  cst : CSTCodes C
  self : C.code.lookup fCq = some (cqParams.map (fun p => (p, ShapeHOL.one)), cqBody, .one)
  cql : C.code.lookup fCql = some (cqlParams.map (fun p => (p, ShapeHOL.one)), cqlBody, .one)

/-- `checkBlockTail` after the generated recursor stage. -/
def tailS (mode : ConLeche.CheckMode) (p : BlockShape) (Q : List IProjTable)
    (r : IFEnv × List (IConstantVal × TargetMajor × List EIdx)) : AM IFEnv :=
  match r with
  | (fe₂b, out) => do
    streamKCheck p p.recs out
    let (feB, prevs) := consBlockRecsBareTemp p 0 out fe₂b []
    flushCaches
    streamRecsCheck mode feB p.recs (if p.noRules then ruleOutAll out else out)
    let fe₃ := (prevs.foldr (fun (n, prev) acc => acc.popTemp n prev) feB).setFlags fe₂b.natLit fe₂b.strLit
    flushCaches
    checkBlockTables fe₃ Q
    pure fe₃

/-- `checkBlockTail` past the flags and the bound, before the recursor stage: the index binders' sorts, the flush. -/
def ctbPreI (mode : ConLeche.CheckMode) (fe : IFEnv) (p : BlockShape) : AM Unit := do
  checkBlockIdxSorts mode fe p p.members
  flushCaches

/-- `checkBlockTail` before the recursor stage: the flags, the bound, the index binders' sorts, the flush. -/
def ctbPre (mode : ConLeche.CheckMode) (fe : IFEnv) (q : BlockPass) (p : BlockShape) : AM Unit := do
  checkBlockFlags q
  checkBlockBound mode fe p
  ctbPreI mode fe p

/-- `checkBlockTail` past the flags and the bound. -/
def ctbRest (mode : ConLeche.CheckMode) (block : List IConstantInfo) (q : BlockPass) (Q : List IProjTable) :
    AM IFEnv := do
  checkBlockIdxSorts mode q.env1 q.p q.p.members
  let fe₂ := consBlockCtors q.p.nP q.p.ctorGroups q.env1
  flushCaches
  let r ← checkBlockRec mode fe₂ q.p (blockNestedBit q.p q.kinds) q.params q.tbl q.rd q.cls block
  tailS mode q.p Q r

theorem checkBlockTail_eq (mode : ConLeche.CheckMode) (block : List IConstantInfo) (q : BlockPass)
    (Q : List IProjTable) :
    checkBlockTail mode block q Q = (do
      checkBlockFlags q
      checkBlockBound mode q.env1 q.p
      ctbRest mode block q Q) := by
  have h : ∀ (feB : IFEnv) (out : List (IConstantVal × TargetMajor × List EIdx)),
      (if q.p.noRules then streamRecsCheck mode feB q.p.recs (ruleOutAll out)
        else streamRecsCheck mode feB q.p.recs out) =
      streamRecsCheck mode feB q.p.recs (if q.p.noRules then ruleOutAll out else out) := by
    intro feB out; split <;> rfl
  unfold checkBlockTail ctbRest tailS
  dsimp only
  simp only [h]

/-- The pops give back an index answering as the pushes' start, its flags set back. -/
theorem tail_fe (p : BlockShape) (out : List (IConstantVal × TargetMajor × List EIdx)) (fe : IFEnv) :
    let fe₃ := ((consBlockRecsBareTemp p 0 out fe []).2.foldr
      (fun (x : NIdx × Option IConstantInfo) acc => acc.popTemp x.1 x.2)
      (consBlockRecsBareTemp p 0 out fe []).1).setFlags fe.natLit fe.strLit
    (∀ n, fe₃.find? n = fe.find? n) ∧ (∀ n, fe₃.findTable? n = fe.findTable? n) ∧ fe₃.base = fe.base ∧
      fe₃.natLit = fe.natLit ∧ fe₃.strLit = fe.strLit ∧ (∀ n, fe₃.rawTable? n = fe.rawTable? n) := by
  intro fe₃
  obtain ⟨news, hn, hf⟩ := ConRon.Bridge.Inductives.BT.consBlockRecsBareTemp_pop p 0 out fe []
  simp only [List.nil_append] at hn
  have hq : ConRon.Bridge.Inductives.GR.FEq fe₃ fe := by
    have : fe₃ = (news.foldr (fun (x : NIdx × Option IConstantInfo) acc => acc.popTemp x.1 x.2)
      (consBlockRecsBareTemp p 0 out fe []).1).setFlags fe.natLit fe.strLit := by simp only [fe₃, hn]
    rw [this]; exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2⟩
  refine ⟨hq.find?, fun n => ?_, hq.2.2.1, rfl, rfl, hq.rawTable?⟩
  simp only [IFEnv.findTable?, hq.find?, hq.rawTable?]

def ctsR := ofString "cts_r"
def ctsOsh := ofString "cts_osh"
def ctsQ := ofString "cts_q"
def ctsOr := ofString "cts_or"
def ctsNr := ofString "cts_nr"
def ctsNo := ofString "cts_no"
def ctsX := ofString "cts_x"
def ctsFg := ofString "cts_fg"
def ctsLg := ofString "cts_lg"
def ctsZ := ofString "cts_z"
def fCts := ofString "checkBlockTailS"

def ctsParams : List MlS := [ctsR, ctsOsh, ctsQ]
def ctsLocals : List MlS := [ctsOr, ctsNr, ctsNo, ctsX, ctsFg, ctsLg, ctsZ, lJ0]

def ctsBody (C : Ctx) : ProgHOL 64 := prologue ctsLocals
  (.seq (.assign .local ctsOr (.load .one (.op .add [vv ctsOsh, .const 8])))
  (.seq (.assign .local ctsNr (.load .one (vv ctsOr)))
  (.seq (.assign .local ctsNo (.load .one (vv ctsR)))
  (.ite (.cmp .equal (vv ctsNr) (vv ctsNo))
    (.seq (.call (some (some (.local, ctsX), none)) fSqk [vv ctsOr, vv ctsR, .const 0, vv ctsNr, vv ctsOsh])
    (.seq (.assign .local ctsFg (.load .one (.op .add [vv ctsOsh, .const 56])))
    (.seq (.assign .local ctsLg (.load .one (.op .add [vv ctsOsh, .const 40])))
    (.seq (.assign .local ctsZ (nrlE (vv ctsFg) (vv ctsLg)))
    (.seq (.call (some (some (.local, ctsX), none)) fGps [vv ctsOr, vv ctsR, .const 0, vv ctsNr, vv ctsZ])
    (flushCode C (flushRegions false)
    (.seq (.call (some (some (.local, ctsX), none)) fCq [vv ctsQ])
      (.return (.const 0)))))))))
    hang))))

structure CTSCodes (mode : ConLeche.CheckMode) (C : Ctx) : Prop where
  ckl : SQKCodes C
  gps : GPSCodes mode C
  cq : CQCodes C
  self : C.code.lookup fCts = some (ctsParams.map (fun p => (p, ShapeHOL.one)), ctsBody C, .one)

def ctrSh := ofString "ctr_sh"
def ctrNb := ofString "ctr_nb"
def ctrPm := ofString "ctr_pm"
def ctrOt := ofString "ctr_ot"
def ctrNt := ofString "ctr_nt"
def ctrOlp := ofString "ctr_olp"
def ctrPp := ofString "ctr_pp"
def ctrNpp := ofString "ctr_npp"
def ctrOsl := ofString "ctr_osl"
def ctrNsl := ofString "ctr_nsl"
def ctrOm := ofString "ctr_om"
def ctrNc := ofString "ctr_nc"
def ctrNP := ofString "ctr_np"
def ctrRs := ofString "ctr_rs"
def ctrQ := ofString "ctr_q"
def ctrOms := ofString "ctr_oms"
def ctrNcl := ofString "ctr_ncl"
def ctrX := ofString "ctr_x"
def ctrR := ofString "ctr_r"
def ctrK := ofString "ctr_k"
def ctrOrc := ofString "ctr_orc"
def fCtr := ofString "checkBlockTailR"

def ctrParams : List MlS := [ctrSh, ctrPm, ctrOt, ctrNt, ctrOlp, ctrPp, ctrNpp, ctrOsl, ctrNsl, ctrOm, ctrNc, ctrNP,
  ctrRs, ctrQ, ctrOms, ctrNcl, ctrOrc, ctrNb]
def ctrLocals : List MlS := [ctrX, ctrR, ctrK, lJ0]

def ctrBody (C : Ctx) : ProgHOL 64 := prologue ctrLocals
  (.seq (.assign .local ctrK (.load .one (vv ctrOm)))
  (.seq (.call (some (some (.local, ctrX), none)) fBsa [vv ctrOm, .const 0, vv ctrK, vv ctrNP, vv ctrRs])
  (.seq (.call (some (some (.local, ctrX), none)) fCca [vv ctrOm, .const 0, vv ctrK, vv ctrNP])
  (flushCode C (flushRegions false)
  (.seq (.call (some (some (.local, ctrR), none)) fGa [vv ctrSh, vv ctrPm, vv ctrOt, vv ctrNt, vv ctrOlp, vv ctrPp,
      vv ctrNpp, vv ctrOsl, vv ctrNsl, vv ctrOm, vv ctrNc, vv ctrOms, vv ctrNcl, vv ctrOrc, vv ctrNb])
  (.seq (.call (some (some (.local, ctrX), none)) fCts [vv ctrR, vv ctrSh, vv ctrQ])
    (.return (vv ctrX))))))))

structure CTRCodes (mode : ConLeche.CheckMode) (C : Ctx) : Prop where
  bis : BISCodes C
  k : KCodes C Comp.kBodies
  ac : Comp.AllCodes mode C
  csc : CSCCodes C
  bsa : C.code.lookup fBsa = some (bsaParams.map (fun p => (p, ShapeHOL.one)), bsaBody, .one)
  cca : C.code.lookup fCca = some (ccaParams.map (fun p => (p, ShapeHOL.one)), ccaBody C, .one)
  ga : GACodes mode C
  cts : CTSCodes mode C
  self : C.code.lookup fCtr = some (ctrParams.map (fun p => (p, ShapeHOL.one)), ctrBody C, .one)


/-! The whole tail: the flags, the bound, then the rest. -/

def ctbSh := ofString "ctb_sh"
def ctbNb := ofString "ctb_nb"
def ctbPm := ofString "ctb_pm"
def ctbOt := ofString "ctb_ot"
def ctbNt := ofString "ctb_nt"
def ctbOlp := ofString "ctb_olp"
def ctbPp := ofString "ctb_pp"
def ctbNpp := ofString "ctb_npp"
def ctbOsl := ofString "ctb_osl"
def ctbNsl := ofString "ctb_nsl"
def ctbOm := ofString "ctb_om"
def ctbNc := ofString "ctb_nc"
def ctbNP := ofString "ctb_np"
def ctbRs := ofString "ctb_rs"
def ctbQ := ofString "ctb_q"
def ctbOms := ofString "ctb_oms"
def ctbNcl := ofString "ctb_ncl"
def ctbX := ofString "ctb_x"
def ctbOrc := ofString "ctb_orc"
def fCtb := ofString "checkBlockTail"

def ctbParams : List MlS := [ctbSh, ctbPm, ctbOt, ctbNt, ctbOlp, ctbPp, ctbNpp, ctbOsl, ctbNsl, ctbOm, ctbNc, ctbNP,
  ctbRs, ctbQ, ctbOms, ctbNcl, ctbOrc, ctbNb]
def ctbLocals : List MlS := [ctbX, lJ0]

def ctbBody : ProgHOL 64 := prologue ctbLocals
  (.seq (.call (some (some (.local, ctbX), none)) fCbf [vv ctbSh, vv ctbOms, vv ctbNcl, vv ctbNc])
  (.seq (.call (some (some (.local, ctbX), none)) fCbb [vv ctbSh, vv ctbOm, vv ctbOlp, vv ctbNP, vv ctbRs])
  (.seq (.call (some (some (.local, ctbX), none)) fCtr [vv ctbSh, vv ctbPm, vv ctbOt, vv ctbNt, vv ctbOlp, vv ctbPp,
      vv ctbNpp, vv ctbOsl, vv ctbNsl, vv ctbOm, vv ctbNc, vv ctbNP, vv ctbRs, vv ctbQ, vv ctbOms, vv ctbNcl,
      vv ctbOrc, vv ctbNb])
    (.return (vv ctbX)))))

structure CTBCodes (mode : ConLeche.CheckMode) (C : Ctx) : Prop where
  cbf : CBFCodes C
  cbb : CBBCodes mode C
  ctr : CTRCodes mode C
  self : C.code.lookup fCtb = some (ctbParams.map (fun p => (p, ShapeHOL.one)), ctbBody, .one)

section
variable {σ : Type}

theorem cq_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ cqLocals → (ctxEnv C ++ cqParams.zip vals).get x = none :=
  Knot.params_none C cqLocals cqParams vals (by decide) (by decide)

theorem cql_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ cqlLocals → (ctxEnv C ++ cqlParams.zip vals).get x = none :=
  Knot.params_none C cqlLocals cqlParams vals (by decide) (by decide)

set_option maxHeartbeats 8000000 in
/-- **`checkBlockTables`** from table `i`. -/
theorem cql_spec (C : Ctx) (hok : CtxOK C) (hc : CQCodes C) (Q : List IProjTable) (oq : Nat)
    (hq : PRep C C.H oq (fun H o t => TblVRep C H o t) Q) (hQl : Q.length < 2 ^ 58)
    (hden : ∀ t ∈ Q, ∃ ks : List ConLeche.Name, ∃ hkl : ks.length = t.levelParams.length,
      ∀ j (hj : j < t.levelParams.length), denoteN C.St.ns t.levelParams[j] = some (ks[j]'(by rw [hkl]; exact hj)))
    (hbd : ∀ t ∈ Q, t.levelParams.length < 2 ^ 62 ∧ t.numParams < 2 ^ 62 ∧ t.numFields < 2 ^ 64 ∧ t.bodies.size < 2 ^ 58) :
    ∀ f i (H : List (BitVec 64)) (s : AState), Q.length - i = f → i ≤ Q.length → C.H <+: H →
      SpecR (σ := σ) (Pre (ctxH C H) s (cqlParams.zip [cellA C oq, BitVec.ofNat 64 i, BitVec.ofNat 64 Q.length]))
        cqlBody s (checkBlockTables C.fe (Q.drop i)) (Decl.PostU (ctxH C H)) := by
  obtain ⟨os, hosl, hosb, hosr⟩ := hq
  intro f
  induction f with
  | zero =>
    intro i H s hf hi hp
    have hin : i = Q.length := by omega
    subst hin
    refine specR_prologue (Decl.postU_locals _) (cql_none _ _) ?_
    have hlw := nd_lt_iff Q.length Q.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, cqlParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_length, checkBlockTables]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H, List.prefix_refl _, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro i H s hf hi hp
    have hin : i < Q.length := by omega
    refine specR_prologue (Decl.postU_locals _) (cql_none _ _) ?_
    have hlw := nd_lt_iff i Q.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, cqlParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hin])
      (fun _ => ?_) (fun h => absurd h (by decide))
    rw [List.drop_eq_getElem_cons hin, checkBlockTables]
    have hx := hosb.2 i (by simp [hosl]; omega)
    simp only [List.getElem_map] at hx
    refine UD.specR_heapLoadI' (C := ctxH C H) cqlT _ (oq + 1 + i) _ (get_prefix hx hp) (by decide)
      (by simp +decide [sev, Env.get, cqlParams, ctxEnv]; exact cellA_mulIdx C oq i (by omega)) ?_
    have htv : TblVRep C H (os[i]'(by omega)) Q[i] := tblVRep_mono hp (hosr i hin (by omega))
    obtain ⟨ks, hkl, hks⟩ := hden Q[i] (List.getElem_mem hin)
    obtain ⟨b1, b2, b3, b4⟩ := hbd Q[i] (List.getElem_mem hin)
    refine specR_callNIH (C := ctxH C H) cqlX fCst cstParams [vv cqlT] (cstBody C) [cellA C (os[i]'(by omega))]
      (by decide) rfl (by decide) (by ctx_trg hc.cst.self) ⟨by simp +decide [sev, Env.get_cons], trivial⟩
      (Decl.PostU (ctxH C H)) (fun _ _ _ _ => True)
      (fun (a : Unit) (w : BitVec 64) (s' : AState) (st : PState σ) ⟨H', hp', hsr⟩ => ⟨H', hp', trivial, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu cstParams _ rfl hlk)
        (cst_spec (ctxH C H) (ctxOK_H hok H) (by ctx_trg hc.cst) Q[i] _ htv ks hkl hks b1 b2 b3 b4 s))
      (fun _ w s1 H1 hp1 _ => ?_)
    have hp1' : H <+: H1 := hp1
    refine specR_congr (m' := checkBlockTables C.fe (Q.drop (i + 1)) >>= fun _ => pure ()) (by simp) ?_
    refine specR_callNIH (C := ctxH C H1) cqlR fCql cqlParams [vv cqlQ, .op .add [vv cqlI, .const 1], vv cqlN] cqlBody
      [cellA C oq, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 Q.length] (by decide) rfl (by decide) (by ctx_trg hc.cql)
      ⟨by simp +decide [sev, Env.get_cons, Env.get, cqlParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, cqlParams, ctxEnv]; exact word_add1_eq i,
        by simp +decide [sev, Env.get_cons, Env.get, cqlParams, ctxEnv], trivial⟩
      (Decl.PostU (ctxH C H1)) (fun _ _ _ _ => True)
      (fun (a : Unit) (w : BitVec 64) (s' : AState) (st : PState σ) ⟨H', hp', hsr⟩ => ⟨H', hp', trivial, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu cqlParams _ rfl hlk)
        (ih (i + 1) H1 s1 (by omega) (by omega) (hp.trans hp1')))
      (fun _ w s2 H2 hp2 _ => ?_)
    exact specR_returnI _ 0 rfl (fun tt htt => ⟨H2, hp1'.trans hp2, sr_of_eq htt.sr rfl rfl rfl rfl⟩)

/-- **`checkBlockTables`**. -/
theorem cq_spec (C : Ctx) (hok : CtxOK C) (hc : CQCodes C) (Q : List IProjTable) (hQ : Q.length < 2 ^ 58) (oq : Nat)
    (hq : PRep C C.H oq (fun H o t => TblVRep C H o t) Q)
    (hden : ∀ t ∈ Q, ∃ ks : List ConLeche.Name, ∃ hkl : ks.length = t.levelParams.length,
      ∀ j (hj : j < t.levelParams.length), denoteN C.St.ns t.levelParams[j] = some (ks[j]'(by rw [hkl]; exact hj)))
    (hbd : ∀ t ∈ Q, t.levelParams.length < 2 ^ 62 ∧ t.numParams < 2 ^ 62 ∧ t.numFields < 2 ^ 64 ∧ t.bodies.size < 2 ^ 58)
    (s : AState) :
    SpecR (σ := σ) (Pre C s (cqParams.zip [cellA C oq])) cqBody s (checkBlockTables C.fe Q) (Decl.PostU C) := by
  refine specR_prologue (Decl.postU_locals C) (cq_none C _) ?_
  have hq0 := hq
  obtain ⟨os, hosl, hosb, hosr⟩ := hq
  have hn : C.H[oq]? = some (BitVec.ofNat 64 Q.length) := by simpa [hosl] using hosb.1
  refine UD.specR_heapLoadI' (C := C) cqN _ oq _ hn (by decide) (by simp +decide [sev, Env.get, cqParams, ctxEnv]) ?_
  refine specR_congr (m' := checkBlockTables C.fe (Q.drop 0) >>= fun _ => pure ()) (by simp) ?_
  refine specR_callNIH (C := C) cqX fCql cqlParams [vv cqQ, .const 0, vv cqN] cqlBody
    [cellA C oq, BitVec.ofNat 64 0, BitVec.ofNat 64 Q.length] (by decide) rfl (by decide) hc.cql
    ⟨by simp +decide [sev, Env.get_cons, Env.get, cqParams, ctxEnv], rfl, by simp +decide [sev, Env.get_cons], trivial⟩
    (Decl.PostU C) (fun _ _ _ _ => True)
    (fun (a : Unit) (w : BitVec 64) (s' : AState) (st : PState σ) ⟨H', hp', hsr⟩ => ⟨H', hp', trivial, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu cqlParams _ rfl hlk)
      (by
        have h := cql_spec (σ := σ) C hok hc Q oq hq0 hQ hden hbd Q.length 0 C.H s (by omega) (by omega)
          (List.prefix_refl _)
        exact h))
    (fun _ w s1 H1 hp1 _ => ?_)
  exact specR_returnI _ 0 rfl (fun t' ht => ⟨H1, hp1, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

theorem cts_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ ctsLocals → (ctxEnv C ++ ctsParams.zip vals).get x = none :=
  Knot.params_none C ctsLocals ctsParams vals (by decide) (by decide)

theorem boolW_inj' {a b : Bool} (h : boolW a = boolW b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- After the stream's checks: the environment the pops give back, answering as the context's. -/
def PostTS (C : Ctx) (r : IFEnv) (_ : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ EH envM H, C.EH <+: EH ∧ C.H <+: H ∧ CtxOK (ctxNew C r EH envM H) ∧ SR (ctxNew C r EH envM H) s' st ∧
    (∀ n, r.find? n = C.fe.find? n) ∧
    (∀ n, r.findTable? n = C.fe.findTable? n) ∧ r.base = C.fe.base ∧ r.natLit = C.fe.natLit ∧ r.strLit = C.fe.strLit ∧
    (∀ n, r.rawTable? n = C.fe.rawTable? n)

theorem postTS_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostTS C a w s' st → PostTS C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨EH, envM, H, h0, h1, hk, h2, h3⟩ => ⟨EH, envM, H, h0, h1, hk, sr_of_eq h2 rfl rfl rfl rfl, h3⟩

set_option maxHeartbeats 32000000 in
/-- **`checkBlockTail` after the recursor stage**: every recursor at a member. -/
theorem cts_spec (mode : ConLeche.CheckMode) (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hs : C.side = false) (hpl : C.saved = none) (hc : CTSCodes mode C)
    (hg : TblGate C.fe) (hF : FlagsOK C.fe) (hL : LitsPinned C.fe C.pins)
    (p : BlockShape) (osh : Nat) (hsh : ShapeRep C C.H osh p) (hne : 0 < p.members.length)
    (hni : ∀ ms, p.members[0]? = some ms → ms.nIdx < 2 ^ 64)
    (hrl : ∀ rc ∈ p.recs, rc.rules.length < 2 ^ 58)
    (hlr : ∀ rc ∈ p.recs, rc.cvR.levelParams.length < 2 ^ 59)
    (hks : ∀ rc ∈ p.recs, ∃ ks : List ConLeche.Name, ∃ _ : ks.length = rc.cvR.levelParams.length,
      ∀ j (hj : j < rc.cvR.levelParams.length), denoteN C.St.ns rc.cvR.levelParams[j] = some (ks[j]'(by omega)))
    (out : List (IConstantVal × TargetMajor × List EIdx)) (oo : Nat) (hO : PRep C C.H oo (fun H o t => RRRep C H o t) out)
    (Q : List IProjTable) (hQ : Q.length < 2 ^ 58) (oQ : Nat)
    (hq : PRep C C.H oQ (fun H o t => TblVRep C H o t) Q)
    (hden : ∀ t ∈ Q, ∃ ks : List ConLeche.Name, ∃ hkl : ks.length = t.levelParams.length,
      ∀ j (hj : j < t.levelParams.length), denoteN C.St.ns t.levelParams[j] = some (ks[j]'(by rw [hkl]; exact hj)))
    (hbd : ∀ t ∈ Q, t.levelParams.length < 2 ^ 62 ∧ t.numParams < 2 ^ 62 ∧ t.numFields < 2 ^ 64 ∧ t.bodies.size < 2 ^ 58)
    (s : AState) :
    SpecR (σ := σ) (Pre C s (ctsParams.zip [cellA C oo, cellA C osh, cellA C oQ])) (ctsBody C) s
      (tailS mode p Q (C.fe, out)) (PostTS C) := by
  refine specR_prologue (postTS_locals C) (cts_none C _) ?_
  obtain ⟨-, ⟨or_, hor, hR⟩, -, -, -, hlgc, -, ⟨fw, bw, hfw, -, hfl⟩⟩ := id hsh
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
  have hHN' : C.H.length ≤ C.HN := hHN
  have hlay := hok.heapLay
  refine UD.specR_heapLoadI' (C := C) ctsOr _ (osh + 1) _ hor (by decide)
    (by simp +decide [sev, Env.get, ctsParams, ctxEnv]; exact cellA_add8 C osh) ?_
  refine UD.specR_heapLoadI' (C := C) ctsNr (vv ctsOr) or_ _ hR.1 (by decide) (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
  have hO0 := hO
  obtain ⟨os, hosl, hosb, -⟩ := hO0
  have hno : C.H[oo]? = some (BitVec.ofNat 64 out.length) := by simpa [hosl] using hosb.1
  refine UD.specR_heapLoadI' (C := C) ctsNo (vv ctsR) oo _ hno (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, ctsParams, ctxEnv]) ?_
  have hrl61 : p.recs.length < 2 ^ 61 := by
    rcases Nat.eq_zero_or_pos p.recs.length with h0 | hpos
    · omega
    · obtain ⟨o', h1, -⟩ := hR.2 (p.recs.length - 1) (by omega)
      have := (List.getElem?_eq_some_iff.mp h1).1; omega
  have hol61 : out.length < 2 ^ 61 := by
    rcases Nat.eq_zero_or_pos out.length with h0 | hpos
    · omega
    · have h1 := hosb.2 (out.length - 1) (by simp; omega)
      have := (List.getElem?_eq_some_iff.mp h1).1; omega
  by_cases hl : p.recs.length = out.length
  swap
  · have hne : BitVec.ofNat 64 p.recs.length ≠ BitVec.ofNat 64 out.length := fun h => hl (by
      have := congrArg BitVec.toNat h; simp at this; omega)
    exact specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
      (fun h => absurd rfl h) (fun _ => specR_hangI)
  refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hl])
    (fun _ => ?_) (fun h => absurd h (by decide))
  simp only [tailS]
  refine specR_callNIH (C := C) ctsX fSqk sqkParams [vv ctsOr, vv ctsR, .const 0, vv ctsNr, vv ctsOsh] sqkBody
    [cellA C or_, cellA C oo, BitVec.ofNat 64 0, BitVec.ofNat 64 p.recs.length, cellA C osh] (by decide) rfl
    (by decide) hc.ckl.self
    ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons, Env.get, ctsParams, ctxEnv], rfl,
      by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons, Env.get, ctsParams, ctxEnv], trivial⟩
    (PostSQK C p s p.recs out) (fun _ _ s' H' => s = s' ∧ H' = C.H ∧ (∀ t ∈ out, OutOK t) ∧
      List.Forall₂ (fun rc t => rc.isK = recKExpected p t.2.1) p.recs out)
    (fun a w s' st ⟨h1, h2, h3, h4⟩ => ⟨C.H, List.prefix_refl _, ⟨h1.symm, rfl, h3, h4⟩, h2⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu sqkParams _ rfl hlk)
      (by
        have h := sqk_spec (σ := σ) C hok hc.ckl p osh hsh hne hni p.recs or_ hR out oo hO hl _ 0 s rfl (Nat.zero_le _)
        simp only [List.drop_zero] at h
        exact h))
    (fun _ w s1 H1 _ ⟨e1, e2, hout, hisK⟩ => ?_)
  subst e1 e2
  have hfwE : fw = boolW p.flags.isSome := by
    cases hpf : p.flags with
    | none => rw [hpf] at hfl; exact hfl
    | some fl => rw [hpf] at hfl; exact hfl.1
  subst hfwE
  refine UD.specR_heapLoadI' (C := ctxH C C.H) ctsFg _ (osh + 7) _ hfw (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, ctsParams, ctxEnv]; exact cellA_add_ofNat C osh 7) ?_
  refine UD.specR_heapLoadI' (C := ctxH C C.H) ctsLg _ (osh + 5) _ hlgc (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, ctsParams, ctxEnv]; exact cellA_add_ofNat C osh 5) ?_
  refine specR_assignI ctsZ _ (boolW p.noRules) (by decide)
    (sev_nrlE (by simp +decide [sev, Env.get_cons]) (by simp +decide [sev, Env.get_cons])) ?_
  rw [← outR_map]
  refine specR_congr (m' := gpsM mode p out (out.map (outR p.noRules)) 0 C.fe >>= fun _ =>
      (do flushCaches
          checkBlockTables ((List.foldr (fun (x : NIdx × Option IConstantInfo) acc => acc.popTemp x.1 x.2)
            (consBlockRecsBareTemp p 0 out C.fe []).1 (consBlockRecsBareTemp p 0 out C.fe []).2).setFlags
              C.fe.natLit C.fe.strLit) Q
          pure ((List.foldr (fun (x : NIdx × Option IConstantInfo) acc => acc.popTemp x.1 x.2)
            (consBlockRecsBareTemp p 0 out C.fe []).1 (consBlockRecsBareTemp p 0 out C.fe []).2).setFlags
              C.fe.natLit C.fe.strLit)))
    (by simp only [gpsM, List.drop_zero, bind_assoc]) ?_
  refine specR_callNC (C := C) ctsX fGps gpsParams [vv ctsOr, vv ctsR, .const 0, vv ctsNr, vv ctsZ] (gpsBody C)
    [cellA C or_, cellA C oo, BitVec.ofNat 64 0, BitVec.ofNat 64 out.length, boolW p.noRules] (by decide) rfl (by decide) hc.gps.self
    ⟨by simp +decide [sev, Env.get_cons, Env.get, ctsParams, ctxEnv],
      by simp +decide [sev, Env.get_cons, Env.get, ctsParams, ctxEnv], rfl,
      by simp +decide [sev, Env.get_cons, Env.get, ctsParams, ctxEnv, hl], by simp +decide [sev, Env.get_cons], trivial⟩
    (PostGS C)
    (fun _ _ _ C' => ∃ EH envM H, C' = ctxNew C C.fe EH envM H ∧ C.EH <+: EH ∧ C.H <+: H ∧
      (∀ n : NIdx, envM[n]? = C.envM[n]?) ∧ CtxOK (ctxNew C C.fe EH envM H))
    (fun _ w s' st ⟨EH, envM, H, h1, h2, h3, h4, h5⟩ => ⟨_, ⟨EH, envM, H, rfl, h1, h2, h3, h4⟩, h5⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu gpsParams _ rfl hlk)
      (gps_spec (σ := σ) mode ra p out or_ oo hl p.noRules hout hrl hlr _ 0 C s rfl (Nat.zero_le _) hok hs hpl hc.gps
        hg hF hL hks hR hO))
    (fun _ w s4 C4 ⟨EH4, envM4, H4, eC, hpE4, hp4, hm4, hok4⟩ => ?_)
  subst eC
  obtain ⟨hf3, ht3, hb3, hn3, hs3, hr3⟩ := tail_fe p out C.fe
  generalize ((List.foldr (fun (x : NIdx × Option IConstantInfo) acc => acc.popTemp x.1 x.2)
    (consBlockRecsBareTemp p 0 out C.fe []).1
    (consBlockRecsBareTemp p 0 out C.fe []).2).setFlags C.fe.natLit C.fe.strLit) = fe₃ at hf3 ht3 hb3 hn3 hs3 hr3 ⊢
  refine specR_flushTopI hok4 hpl false flushCaches rfl (by decide) ?_
  generalize flushedS false _ = s5
  refine specR_atEntry fun t5 ht5 => ?_
  refine specR_feI (fe := fe₃) (by unfold litW; rw [hn3, hs3]; rfl) (Decl.envDen_congr hf3 ht3 ht5.sr.envd) ?_
  have hLp : LitsPinned fe₃ C.pins := by unfold LitsPinned; rw [hb3]; exact hL
  have hok4' : CtxOK (ctxFe (ctxNew C C.fe EH4 envM4 H4) fe₃) := ctxOK_fe hok4 hf3 ht3
  refine specR_callNIH (C := ctxFe (ctxNew C C.fe EH4 envM4 H4) fe₃) ctsX fCq cqParams [vv ctsQ] cqBody [cellA C oQ]
    (by decide) rfl (by decide) hc.cq.self ⟨by simp +decide [sev, Env.get_cons, Env.get, Env.kill, ctsParams, ctxEnv], trivial⟩
    (Decl.PostU (ctxFe (ctxNew C C.fe EH4 envM4 H4) fe₃)) (fun _ _ _ _ => True)
    (fun a w s' st ⟨H', hp', hsr⟩ => ⟨H', hp', trivial, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu cqParams _ rfl hlk)
      (cq_spec (ctxFe (ctxNew C C.fe EH4 envM4 H4) fe₃) hok4' (by ctx_trg hc.cq) Q hQ oQ
        (pRep_mono hp4 (fun _ _ h => tblVRep_mono hp4 h) hq) hden hbd s5))
    (fun _ w s6 H6 hp6 _ => ?_)
  have hp6' : H4 <+: H6 := hp6
  exact specR_returnI _ 0 rfl (fun t ht => ⟨EH4, envM4, H6, hpE4, hp4.trans hp6', ctxOK_H hok4' H6,
    sr_of_eq ht.sr rfl rfl rfl rfl, hf3, ht3, hb3, hn3, hs3, hr3⟩)

/-- After the block's tail: the constructors' environment the pops give back. -/
def PostCB (C : Ctx) (fe₂ : IFEnv) (r : IFEnv) (_ : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ EH envM H, C.EH <+: EH ∧ C.H <+: H ∧ CtxOK (ctxNew C r EH envM H) ∧ SR (ctxNew C r EH envM H) s' st ∧
    TblGate r ∧ FlagsOK r ∧ LitsPinned r C.pins ∧ (∀ n, r.find? n = fe₂.find? n) ∧
    (∀ n, r.findTable? n = fe₂.findTable? n)

theorem postCB_locals (C : Ctx) (fe₂ : IFEnv) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostCB C fe₂ a w s' st → PostCB C fe₂ a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨EH, envM, H, h1, h2, h3, h4, h5⟩ => ⟨EH, envM, H, h1, h2, h3, sr_of_eq h4 rfl rfl rfl rfl, h5⟩

theorem ctr_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ ctrLocals → (ctxEnv C ++ ctrParams.zip vals).get x = none :=
  Knot.params_none C ctrLocals ctrParams vals (by decide) (by decide)

set_option maxHeartbeats 64000000 in
/-- **`checkBlockTail`** past the flags and the bound, of an unnested block: any member, class and recursor count. -/
theorem ctr_spec (mode : ConLeche.CheckMode) (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hs : C.side = false) (hpl : C.saved = none) (hc : CTRCodes mode C) (hf : ConPanqueque.Front.FrontOK C)
    (hg : TblGate C.fe) (hF : FlagsOK C.fe) (hL : LitsPinned C.fe C.pins)
    (heqS : ∀ (H : List (BitVec 64)) (u v : LIdx) (s : AState) (lu lv : ConLeche.Level),
      denoteL s.store.ls u = some lu → denoteL s.store.ls v = some lv → CachesOK s →
      SpecR (σ := σ) (Pre (ctxH C H) s [(LEq.pLa, Enc.idxW u), (LEq.pLb, Enc.idxW v)]) LLeq.eqvBody s (lvlEq? u v)
        (fun o w s' st => LLeq.PostLB (ctxH C H) o w s' st))
    (q : BlockPass) (p : BlockShape) (hqp : q.p = p) (hq1 : q.env1 = C.fe)
    (hne : p.members ≠ []) (hml : p.members.length < 2 ^ 58) (block : List IConstantInfo)
    (hsp : SplitOK p block) (osh : Nat) (hsh : ShapeRep C C.H osh p)
    (hlq : p.lps.length < 2 ^ 58) (hlr : ∀ rc ∈ p.recs, rc.cvR.levelParams.length < 2 ^ 59)
    (hks : ∀ rc ∈ p.recs, ∃ ks : List ConLeche.Name, ∃ _ : ks.length = rc.cvR.levelParams.length,
      ∀ j (hj : j < rc.cvR.levelParams.length), denoteN C.St.ns rc.cvR.levelParams[j] = some (ks[j]'(by omega)))
    (hrl : ∀ rc ∈ p.recs, rc.rules.length < 2 ^ 58) (hrl58 : p.recs.length < 2 ^ 58)
    (lsr : ConLeche.Level) (hSd : denoteL C.St.ls p.resSort = some lsr) (hnc : p.numCtors < 2 ^ 63)
    (hnP : p.nP < 2 ^ 56)
    (opm : Nat) (hpm : BlkAt C.H opm (q.params.map Enc.idxW)) (hpml : q.params.length < 2 ^ 56)
    (ot : Nat) (htb : PRep C C.H ot (fun H o nf => NfRep C H o nf) q.tbl)
    (htl : q.tbl.length < 2 ^ 58) (hel : ∀ e ∈ q.tbl, e.ds.length < 2 ^ 61)
    (hclsl : q.cls.length < 2 ^ 58)
    (hmsb : ∀ m ∈ q.cls, m.ctors.length < 2 ^ 58 ∧ m.ds.length < 2 ^ 58)
    (hnfc : ∀ m ∈ q.cls, ∀ c ∈ m.ctors, c.2 < 2 ^ 56)
    (hmc : ∀ ms ∈ p.members, ms.ctors.length < 2 ^ 58) (hcden : ∀ ms ∈ p.members, ∀ c ∈ ms.ctors, CVDen c.1 C.St)
    (hcnd : ((p.members.map (·.ctors)).flatten.map (·.1.name)).Nodup)
    (hcnew : ∀ ms ∈ p.members, ∀ c ∈ ms.ctors, C.fe.find? c.1.name = none)
    (hni0 : ∀ ms ∈ p.members, ms.nIdx < 2 ^ 56)
    (olp : Nat) (hlp : EBlk C.H olp (p.lps.map Enc.idxW)) (pp : Nat)
    (hpf : BlkAt C.H pp (q.params.map Enc.idxW)) (hppl : q.params.length < 2 ^ 58)
    (osl : Nat) (hsb : SlotBlk C C.H osl q.rd.slots) (hsl : q.rd.slots.length < 2 ^ 56)
    (hcb : ∀ sl ∈ q.rd.slots, ∀ c C' ihs, sl = .minor c C' ihs → c < 2 ^ 63 ∧ ihs.length < 2 ^ 63)
    (om : Nat) (hM : PtrsRep C C.H om (MemberRep C C.H) p.members) (hnk : p.nP + p.k < 2 ^ 56)
    (orc : Nat) (hRC : BlkAt C.H orc (q.rd.recCls.map (BitVec.ofNat 64))) (hrcb : ∀ c ∈ q.rd.recCls, c < 2 ^ 63)
    (oms : Nat) (hT : TMBlk C C.H oms q.params q.cls) (Q : List IProjTable) (hQ : Q.length < 2 ^ 58) (oQ : Nat)
    (hqQ : PRep C C.H oQ (fun H o t => TblVRep C H o t) Q)
    (hden : ∀ t ∈ Q, ∃ ks : List ConLeche.Name, ∃ hkl : ks.length = t.levelParams.length,
      ∀ j (hj : j < t.levelParams.length), denoteN C.St.ns t.levelParams[j] = some (ks[j]'(by rw [hkl]; exact hj)))
    (hbd : ∀ t ∈ Q, t.levelParams.length < 2 ^ 62 ∧ t.numParams < 2 ^ 62 ∧ t.numFields < 2 ^ 64 ∧ t.bodies.size < 2 ^ 58)
    (s : AState)
    (hcvd : ∀ (s3 : AState) (g0 : ClassGen) (cvRis : List IConstantVal) (s7 : AState) (pre : List EIdx) s1 s' cvs,
      ctbPreI mode C.fe p s = .ok ((), s3) →
      gaPreL mode (consBlockCtors p.nP p.ctorGroups C.fe) p (blockNestedBit p q.kinds || q.cls.any (·.member.isNone))
        q.params q.tbl q.rd q.cls block s3 = .ok ((g0, cvRis), s7) →
      g0.prefixBinders s7 = .ok (some pre, s1) →
      classRecTysOk mode (consBlockCtors p.nP p.ctorGroups C.fe) { g0 with pre := pre } p.k p.recs cvRis q.rd.recCls s1 =
        .ok (cvs, s') → ∀ cv ∈ cvs, (denoteE s'.store cv.type).isSome = true) :
    SpecR (σ := σ) (Pre C s (ctrParams.zip [cellA C osh, cellA C opm, cellA C ot, BitVec.ofNat 64 q.tbl.length,
        cellA C olp, cellA C pp, BitVec.ofNat 64 q.params.length, cellA C osl, BitVec.ofNat 64 q.rd.slots.length,
        cellA C om, BitVec.ofNat 64 p.numCtors, BitVec.ofNat 64 p.nP, Enc.idxW p.resSort, cellA C oQ, cellA C oms,
        BitVec.ofNat 64 q.cls.length, cellA C orc, boolW (blockNestedBit p q.kinds)])) (ctrBody C) s
      (ctbRest mode block q Q) (PostCB C (consBlockCtors p.nP p.ctorGroups C.fe)) := by
  refine specR_prologue (postCB_locals C _) (ctr_none C _) ?_
  unfold ctbRest
  rw [hqp, hq1]
  refine UD.specR_heapLoadI' (C := C) ctrK (vv ctrOm) om _ hM.1 (by decide)
    (by simp +decide [sev, Env.get, ctrParams, ctxEnv]) ?_
  refine specR_callNIH (C := C) ctrX fBsa bsaParams [vv ctrOm, .const 0, vv ctrK, vv ctrNP, vv ctrRs] bsaBody
    [cellA C om, BitVec.ofNat 64 0, BitVec.ofNat 64 p.members.length, BitVec.ofNat 64 p.nP, Enc.idxW p.resSort]
    (by decide) rfl (by decide) hc.bsa
    ⟨by simp +decide [sev, Env.get_cons, Env.get, ctrParams, ctxEnv], by simp [sev], by simp [sev, Env.get_cons],
      by simp +decide [sev, Env.get_cons, Env.get, ctrParams, ctxEnv],
      by simp +decide [sev, Env.get_cons, Env.get, ctrParams, ctxEnv], trivial⟩
    (fun a w s' st => checkBlockIdxSorts mode C.fe p p.members s = .ok (a, s') ∧ Decl.PostU C a w s' st)
    (fun a _ s' _ => checkBlockIdxSorts mode C.fe p p.members s = .ok (a, s'))
    (fun a w s' st ⟨hr, H', hp', hsr⟩ => ⟨H', hp', hr, hsr⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu bsaParams _ rfl hlk)
      (by
        have h := bsa_spec (σ := σ) mode ra C hok hs hc.k hc.ac ⟨hc.bis, hc.bsa⟩ heqS p om hM hml lsr hSd
          (by omega) hni0 _ 0 C.H s rfl (Nat.zero_le _) (List.prefix_refl _)
        rw [List.drop_zero] at h
        exact h)))
    (fun _ w s1 H1 hp1 hbisr => ?_)
  have hp1' : C.H <+: H1 := hp1
  have hok1 := ctxOK_H hok H1
  refine specR_congr (m' := pure (consBlockCtors p.nP ((p.members.map memberGroup).drop 0) C.fe) >>= fun fe₂ =>
      flushCaches >>= fun _ => genRecCheck mode fe₂ p (blockNestedBit p q.kinds) q.params q.tbl q.rd q.cls block >>= fun r => tailS mode p Q r)
    (by simp only [List.drop_zero, pure_bind]; try rfl) ?_
  refine specR_callNC (C := ctxH C H1) ctrX fCca ccaParams [vv ctrOm, .const 0, vv ctrK, vv ctrNP]
    (ccaBody C) [cellA C om, BitVec.ofNat 64 0, BitVec.ofNat 64 p.members.length, BitVec.ofNat 64 p.nP]
    (by decide) rfl (by decide) (by ctx_trg hc.cca)
    ⟨by simp +decide [sev, Env.get_cons, Env.get, ctrParams, ctxEnv], by simp [sev],
      by simp +decide [sev, Env.get_cons, Env.get, ctrParams, ctxEnv],
      by simp +decide [sev, Env.get_cons, Env.get, ctrParams, ctxEnv], trivial⟩
    (fun a w s' st => (pure (consBlockCtors p.nP ((p.members.map memberGroup).drop 0) C.fe) : AM IFEnv) s1 = .ok (a, s') ∧
      PostEnv (ctxH C H1) a w s' st)
    (fun r w s' C' => r = consBlockCtors p.nP p.ctorGroups C.fe ∧ s' = s1 ∧ ∃ EH envM H,
      C' = ctxNew (ctxH C H1) r EH envM H ∧ C.EH <+: EH ∧ H1 <+: H ∧ CtxOK (ctxNew (ctxH C H1) r EH envM H) ∧
      TblGate r ∧ FlagsOK r ∧ LitsPinned r C.pins)
    (fun a w s' st ⟨hrun, EH, envM, H, h1, h2, h3, h4, h5, h6, h7⟩ => by
      obtain ⟨e1, e2⟩ := AM.pure_ok hrun
      exact ⟨_, ⟨by rw [e1, List.drop_zero]; rfl, e2, EH, envM, H, rfl, h1, h2, h3, h5, h6, h7⟩, h4⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu ccaParams _ rfl hlk)
      (cca_spec (ctxH C H1) ⟨by ctx_trg hc.csc, by ctx_trg hc.cca⟩ p.nP (by omega) p.members om
        (ptrsRep_mono hp1' (fun _ _ h => memberRep_mono hp1' h) hM) hml hmc hcden hcnd
        _ 0 C.fe C.EH C.envM H1 s1 rfl (by omega) (List.prefix_refl _)
        (List.prefix_refl _) hok1 hg hF hL
        (fun m' hm => by rw [List.drop_zero] at hm; exact hcnew m' hm))))
    (fun r w s2 C2 ⟨er, es, EH2, envM2, H2, eC, hpE2, hp2, hok2, hg2, hF2, hL2⟩ => ?_)
  subst eC er es
  have hpC2 : C.H <+: H2 := hp1'.trans hp2
  refine specR_flushTopI hok2 hpl false flushCaches rfl (by decide) ?_
  generalize hs3 : flushedS false s2 = s3
  have hpre3 : ctbPreI mode C.fe p s = .ok ((), s3) := by
    unfold ctbPreI
    rw [am_bind_run hbisr]
    rw [← hs3]; rfl
  set fe₂ := consBlockCtors p.nP p.ctorGroups C.fe with hfe₂
  set C2 := ctxNew (ctxH C H1) fe₂ EH2 envM2 H2 with hC2
  refine specR_callNC (C := C2) ctrR fGa gaParams
    [vv ctrSh, vv ctrPm, vv ctrOt, vv ctrNt, vv ctrOlp, vv ctrPp, vv ctrNpp, vv ctrOsl, vv ctrNsl, vv ctrOm, vv ctrNc,
      vv ctrOms, vv ctrNcl, vv ctrOrc, vv ctrNb] (gaBody C)
    [cellA C osh, cellA C opm, cellA C ot, BitVec.ofNat 64 q.tbl.length, cellA C olp, cellA C pp,
      BitVec.ofNat 64 q.params.length, cellA C osl, BitVec.ofNat 64 q.rd.slots.length, cellA C om,
      BitVec.ofNat 64 p.numCtors, cellA C oms, BitVec.ofNat 64 q.cls.length, cellA C orc, boolW (blockNestedBit p q.kinds)]
    (by decide) rfl (by decide) (by ctx_trg hc.ga.self)
    ⟨by simp +decide [sev, Env.get_cons, Env.get, Env.kill, ctrParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, Env.kill, ctrParams, ctxEnv],
      by simp +decide [sev, Env.get_cons, Env.get, Env.kill, ctrParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, Env.kill, ctrParams, ctxEnv],
      by simp +decide [sev, Env.get_cons, Env.get, Env.kill, ctrParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, Env.kill, ctrParams, ctxEnv],
      by simp +decide [sev, Env.get_cons, Env.get, Env.kill, ctrParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, Env.kill, ctrParams, ctxEnv],
      by simp +decide [sev, Env.get_cons, Env.get, Env.kill, ctrParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, Env.kill, ctrParams, ctxEnv],
      by simp +decide [sev, Env.get_cons, Env.get, Env.kill, ctrParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, Env.kill, ctrParams, ctxEnv],
      by simp +decide [sev, Env.get_cons, Env.get, Env.kill, ctrParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, Env.kill, ctrParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, Env.kill, ctrParams, ctxEnv], trivial⟩
    (PostGRK C2)
    (fun r w s' C' => ∃ EH envM H o, C' = ctxNew C2 r.1 EH envM H ∧ C2.EH <+: EH ∧ C2.H <+: H ∧
      CtxOK (ctxNew C2 r.1 EH envM H) ∧ TblGate r.1 ∧ FlagsOK r.1 ∧ LitsPinned r.1 C2.pins ∧
      (∀ n, r.1.find? n = C2.fe.find? n) ∧ (∀ n, r.1.findTable? n = C2.fe.findTable? n) ∧
      w = cellA C o ∧ PRep C H o (fun H o t => RRRep C H o t) r.2)
    (fun r w s' st ⟨EH, envM, H, o, h1, h2, h3, h4, h5⟩ => ⟨_, ⟨EH, envM, H, o, rfl, h1, h2, h3, h5⟩, h4⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu gaParams _ rfl hlk)
      (ga_spec mode ra C2 hok2 hs hpl (by ctx_trg hc.ga) (by obtain ⟨⟩ := hf; constructor <;> assumption) hg2 hF2 hL2
        p hne hml block (blockNestedBit p q.kinds) hsp osh (shapeRep_mono hpC2 hsh) hlq hlr hrl58 hks lsr hSd hnc q.params opm (blkAt_mono hpm hpC2) hpml
        q.tbl ot (pRep_mono hpC2 (fun _ _ h => nfRep_mono hpC2 h) htb) htl hel q.cls hclsl hmsb hnfc
        olp (eblk_mono hlp hpC2) pp (blkAt_mono hpf hpC2) hppl q.rd osl (slotBlk_mono hpC2 hsb) hsl hcb
        om (ptrsRep_mono hpC2 (fun _ _ h => memberRep_mono hpC2 h) hM) hnk orc (blkAt_mono hRC hpC2) hrcb
        oms (tmBlk_mono hpC2 hT) s3 hu.pins
        (fun g0 cvRis s7 pre s1' s' cvs hga hpb h => hcvd s3 g0 cvRis s7 pre s1' s' cvs hpre3
          hga hpb h)))
    (fun r w s4 C3 ⟨EH3, envM3, H3, o, eC, hpE3, hp3, hok3, hg3, hF3, hL3, hf3, ht3, ew, hout⟩ => ?_)
  subst eC ew
  obtain ⟨fe₂b, out⟩ := r
  simp only at hf3 ht3 hg3 hF3 hL3 hok3 hout ⊢
  have hp3' : H2 <+: H3 := hp3
  have hpC3 : C.H <+: H3 := hpC2.trans hp3'
  set C3 := ctxNew C2 fe₂b EH3 envM3 H3 with hC3
  refine specR_congr (m' := tailS mode p Q (C3.fe, out) >>= fun r => pure r) (by rw [bind_pure]; rfl) ?_
  refine specR_callNC (C := C3) ctrX fCts ctsParams [vv ctrR, vv ctrSh, vv ctrQ]
    (ctsBody C) [cellA C o, cellA C osh, cellA C oQ]
    (by decide) rfl (by decide) (by ctx_trg hc.cts.self)
    ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons, Env.get, Env.kill, ctrParams, ctxEnv],
      by simp +decide [sev, Env.get_cons, Env.get, Env.kill, ctrParams, ctxEnv], trivial⟩
    (PostTS C3)
    (fun r w s' C' => ∃ EH envM H, C' = ctxNew C3 r EH envM H ∧ C3.EH <+: EH ∧ C3.H <+: H ∧
      CtxOK (ctxNew C3 r EH envM H) ∧ (∀ n, r.find? n = C3.fe.find? n) ∧
      (∀ n, r.findTable? n = C3.fe.findTable? n) ∧ r.base = C3.fe.base ∧ r.natLit = C3.fe.natLit ∧
      r.strLit = C3.fe.strLit ∧ (∀ n, r.rawTable? n = C3.fe.rawTable? n))
    (fun r w s' st ⟨EH, envM, H, h0, h1, hk, h2, h3⟩ => ⟨_, ⟨EH, envM, H, rfl, h0, h1, hk, h3⟩, h2⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ctsParams _ rfl hlk)
      (cts_spec mode ra C3 hok3 hs hpl (by ctx_trg hc.cts) hg3 hF3 hL3 p osh (shapeRep_mono hpC3 hsh)
        (List.length_pos_iff.mpr hne) (fun ms hm => by have := hni0 ms (List.mem_of_getElem? hm); omega) hrl
        hlr hks out o hout Q hQ oQ (pRep_mono hpC3 (fun _ _ h => tblVRep_mono hpC3 h) hqQ) hden hbd s4))
    (fun fe₃ w s5 C5 ⟨EH5, envM5, H5, eC, hpE5, hp5, hok5, hf5, ht5, hb5, hn5, hs5, hr5⟩ => ?_)
  subst eC
  exact specR_returnI _ w (by simp [sev, Env.get_cons]) (fun t ht => ⟨EH5, envM5, H5, hpE2.trans (hpE3.trans hpE5),
    hpC3.trans hp5, hok5, sr_of_eq ht.sr rfl rfl rfl rfl,
    fun n t' h' => by rw [hf5]; rw [hr5] at h'; exact hg3 n t' h',
    FlagsOK.of_same hF3 (by rw [hb5]; rfl) hf5 hn5 hs5, by unfold LitsPinned; rw [hb5]; exact hL3,
    fun n => (hf5 n).trans (hf3 n), fun n => (ht5 n).trans (ht3 n)⟩)

theorem ctb_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ ctbLocals → (ctxEnv C ++ ctbParams.zip vals).get x = none :=
  Knot.params_none C ctbLocals ctbParams vals (by decide) (by decide)

set_option maxHeartbeats 64000000 in
/-- **`checkBlockTail`** of an unnested block: any member, class and recursor count. -/
theorem ctb_spec (mode : ConLeche.CheckMode) (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hs : C.side = false) (hpl : C.saved = none) (hc : CTBCodes mode C) (hf : ConPanqueque.Front.FrontOK C)
    (hg : TblGate C.fe) (hF : FlagsOK C.fe) (hL : LitsPinned C.fe C.pins)
    (heqS : ∀ (H : List (BitVec 64)) (u v : LIdx) (s : AState) (lu lv : ConLeche.Level),
      denoteL s.store.ls u = some lu → denoteL s.store.ls v = some lv → CachesOK s →
      SpecR (σ := σ) (Pre (ctxH C H) s [(LEq.pLa, Enc.idxW u), (LEq.pLb, Enc.idxW v)]) LLeq.eqvBody s (lvlEq? u v)
        (fun o w s' st => LLeq.PostLB (ctxH C H) o w s' st))
    (q : BlockPass) (p : BlockShape) (hqp : q.p = p) (hq1 : q.env1 = C.fe)
    (hne : p.members ≠ []) (hml : p.members.length < 2 ^ 58) (block : List IConstantInfo)
    (hsp : SplitOK p block) (osh : Nat) (hsh : ShapeRep C C.H osh p)
    (hlq : p.lps.length < 2 ^ 58) (hlr : ∀ rc ∈ p.recs, rc.cvR.levelParams.length < 2 ^ 59)
    (hks : ∀ rc ∈ p.recs, ∃ ks : List ConLeche.Name, ∃ _ : ks.length = rc.cvR.levelParams.length,
      ∀ j (hj : j < rc.cvR.levelParams.length), denoteN C.St.ns rc.cvR.levelParams[j] = some (ks[j]'(by omega)))
    (hrl : ∀ rc ∈ p.recs, rc.rules.length < 2 ^ 58) (hrl58 : p.recs.length < 2 ^ 58)
    (lsr : ConLeche.Level) (hSd : denoteL C.St.ls p.resSort = some lsr) (hnc : p.numCtors < 2 ^ 63)
    (hnP : p.nP < 2 ^ 56)
    (opm : Nat) (hpm : BlkAt C.H opm (q.params.map Enc.idxW)) (hpml : q.params.length < 2 ^ 56)
    (ot : Nat) (htb : PRep C C.H ot (fun H o nf => NfRep C H o nf) q.tbl)
    (htl : q.tbl.length < 2 ^ 58) (hel : ∀ e ∈ q.tbl, e.ds.length < 2 ^ 61)
    (hclsl : q.cls.length < 2 ^ 58)
    (hmsb : ∀ m ∈ q.cls, m.ctors.length < 2 ^ 58 ∧ m.ds.length < 2 ^ 58)
    (hnfc : ∀ m ∈ q.cls, ∀ c ∈ m.ctors, c.2 < 2 ^ 56)
    (hmc : ∀ ms ∈ p.members, ms.ctors.length < 2 ^ 58) (hcden : ∀ ms ∈ p.members, ∀ c ∈ ms.ctors, CVDen c.1 C.St)
    (hcnd : ((p.members.map (·.ctors)).flatten.map (·.1.name)).Nodup)
    (hcnew : ∀ ms ∈ p.members, ∀ c ∈ ms.ctors, C.fe.find? c.1.name = none)
    (hni0 : ∀ ms ∈ p.members, ms.nIdx < 2 ^ 56)
    (olp : Nat) (hlp : EBlk C.H olp (p.lps.map Enc.idxW)) (pp : Nat)
    (hpf : BlkAt C.H pp (q.params.map Enc.idxW)) (hppl : q.params.length < 2 ^ 58)
    (osl : Nat) (hsb : SlotBlk C C.H osl q.rd.slots) (hsl : q.rd.slots.length < 2 ^ 56)
    (hcb : ∀ sl ∈ q.rd.slots, ∀ c C' ihs, sl = .minor c C' ihs → c < 2 ^ 63 ∧ ihs.length < 2 ^ 63)
    (om : Nat) (hM : PtrsRep C C.H om (MemberRep C C.H) p.members) (hnk : p.nP + p.k < 2 ^ 56)
    (orc : Nat) (hRC : BlkAt C.H orc (q.rd.recCls.map (BitVec.ofNat 64))) (hrcb : ∀ c ∈ q.rd.recCls, c < 2 ^ 63)
    (oms : Nat) (hT : TMBlk C C.H oms q.params q.cls) (Q : List IProjTable) (hQ : Q.length < 2 ^ 58) (oQ : Nat)
    (hqQ : PRep C C.H oQ (fun H o t => TblVRep C H o t) Q)
    (hden : ∀ t ∈ Q, ∃ ks : List ConLeche.Name, ∃ hkl : ks.length = t.levelParams.length,
      ∀ j (hj : j < t.levelParams.length), denoteN C.St.ns t.levelParams[j] = some (ks[j]'(by rw [hkl]; exact hj)))
    (hbd : ∀ t ∈ Q, t.levelParams.length < 2 ^ 62 ∧ t.numParams < 2 ^ 62 ∧ t.numFields < 2 ^ 64 ∧ t.bodies.size < 2 ^ 58)
    (hsum : ∀ ms ∈ p.members, SumMemberOK C p.nP ms) (s : AState)
    (hcvd : ∀ (s3 : AState) (g0 : ClassGen) (cvRis : List IConstantVal) (s7 : AState) (pre : List EIdx) s1 s' cvs,
      ctbPre mode C.fe q p s = .ok ((), s3) →
      gaPreL mode (consBlockCtors p.nP p.ctorGroups C.fe) p (blockNestedBit p q.kinds || q.cls.any (·.member.isNone))
        q.params q.tbl q.rd q.cls block s3 = .ok ((g0, cvRis), s7) →
      g0.prefixBinders s7 = .ok (some pre, s1) →
      classRecTysOk mode (consBlockCtors p.nP p.ctorGroups C.fe) { g0 with pre := pre } p.k p.recs cvRis q.rd.recCls s1 =
        .ok (cvs, s') → ∀ cv ∈ cvs, (denoteE s'.store cv.type).isSome = true) :
    SpecR (σ := σ) (Pre C s (ctbParams.zip [cellA C osh, cellA C opm, cellA C ot, BitVec.ofNat 64 q.tbl.length,
        cellA C olp, cellA C pp, BitVec.ofNat 64 q.params.length, cellA C osl, BitVec.ofNat 64 q.rd.slots.length,
        cellA C om, BitVec.ofNat 64 p.numCtors, BitVec.ofNat 64 p.nP, Enc.idxW p.resSort, cellA C oQ, cellA C oms,
        BitVec.ofNat 64 q.cls.length, cellA C orc, boolW (blockNestedBit p q.kinds)])) ctbBody s
      (checkBlockTail mode block q Q) (PostCB C (consBlockCtors p.nP p.ctorGroups C.fe)) := by
  refine specR_prologue (postCB_locals C _) (ctb_none C _) ?_
  rw [checkBlockTail_eq, hqp, hq1]
  have hneL : 0 < p.members.length := List.length_pos_iff.mpr hne
  refine specR_callNIH (C := C) ctbX fCbf cbfParams [vv ctbSh, vv ctbOms, vv ctbNcl, vv ctbNc] cbfBody
    [cellA C osh, cellA C oms, BitVec.ofNat 64 q.cls.length, BitVec.ofNat 64 p.numCtors] (by decide) rfl (by decide)
    hc.cbf.self
    ⟨by simp +decide [sev, Env.get_cons, Env.get, ctbParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, ctbParams, ctxEnv],
      by simp +decide [sev, Env.get_cons, Env.get, ctbParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, ctbParams, ctxEnv],
      trivial⟩
    (fun a w s' st => checkBlockFlags q s = .ok (a, s') ∧ Decl.PostU C a w s' st)
    (fun a _ s' _ => checkBlockFlags q s = .ok (a, s'))
    (fun a w s' st ⟨hr, H', hp', hsr⟩ => ⟨H', hp', hr, hsr⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu cbfParams _ rfl hlk)
      (cbf_spec C hok hc.cbf q p hqp hq1 osh hsh hneL hml hni0 hmc lsr hSd hnc oms hT hclsl
        (fun M hM' => (hmsb M hM').1) s)))
    (fun _ w s1 H1 hp1 hr1 => ?_)
  have hp1' : C.H <+: H1 := hp1
  have hok1 := ctxOK_H hok H1
  refine specR_callNIH (C := ctxH C H1) ctbX fCbb cbbParams [vv ctbSh, vv ctbOm, vv ctbOlp, vv ctbNP, vv ctbRs] cbbBody
    [cellA C osh, cellA C om, cellA C olp, BitVec.ofNat 64 p.nP, Enc.idxW p.resSort] (by decide) rfl (by decide)
    hc.cbb.self
    ⟨by simp +decide [sev, Env.get_cons, Env.get, ctbParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, ctbParams, ctxEnv],
      by simp +decide [sev, Env.get_cons, Env.get, ctbParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, ctbParams, ctxEnv],
      by simp +decide [sev, Env.get_cons, Env.get, ctbParams, ctxEnv], trivial⟩
    (fun a w s' st => checkBlockBound mode C.fe p s1 = .ok (a, s') ∧ Decl.PostU (ctxH C H1) a w s' st)
    (fun a _ s' _ => checkBlockBound mode C.fe p s1 = .ok (a, s'))
    (fun a w s' st ⟨hr, H', hp', hsr⟩ => ⟨H', hp', hr, hsr⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu cbbParams _ rfl hlk)
      (cbb_spec mode ra (ctxH C H1) hok1 hs (by ctx_trg hc.cbb) (fun H => heqS H) p osh (shapeRep_mono hp1' hsh) hneL om olp
        (ptrsRep_mono hp1' (fun _ _ h => memberRep_mono hp1' h) hM) hml lsr hSd (by omega) (eblk_mono hlp hp1') hsum s1)))
    (fun _ w s2 H2 hp2 hr2 => ?_)
  have hpC : C.H <+: H2 := hp1'.trans hp2
  have hok2 := ctxOK_H hok H2
  refine specR_congr (m' := ctbRest mode block q Q >>= fun r => pure r) (by rw [bind_pure]) ?_
  refine specR_callNC (C := ctxH C H2) ctbX fCtr ctrParams
    [vv ctbSh, vv ctbPm, vv ctbOt, vv ctbNt, vv ctbOlp, vv ctbPp, vv ctbNpp, vv ctbOsl, vv ctbNsl, vv ctbOm, vv ctbNc,
      vv ctbNP, vv ctbRs, vv ctbQ, vv ctbOms, vv ctbNcl, vv ctbOrc, vv ctbNb] (ctrBody C)
    [cellA C osh, cellA C opm, cellA C ot, BitVec.ofNat 64 q.tbl.length,
        cellA C olp, cellA C pp, BitVec.ofNat 64 q.params.length, cellA C osl, BitVec.ofNat 64 q.rd.slots.length,
        cellA C om, BitVec.ofNat 64 p.numCtors, BitVec.ofNat 64 p.nP, Enc.idxW p.resSort, cellA C oQ, cellA C oms,
        BitVec.ofNat 64 q.cls.length, cellA C orc, boolW (blockNestedBit p q.kinds)]
    (by decide) rfl (by decide) (by ctx_trg hc.ctr.self)
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
      simp +decide [sev, Env.get_cons, Env.get, ctbParams, ctxEnv])
    (PostCB (ctxH C H2) (consBlockCtors p.nP p.ctorGroups C.fe))
    (fun r _ s' C' => ∃ EH envM H, C' = ctxNew C r EH envM H ∧ C.EH <+: EH ∧ H2 <+: H ∧ CtxOK (ctxNew C r EH envM H) ∧
      TblGate r ∧ FlagsOK r ∧ LitsPinned r C.pins ∧
      (∀ n, r.find? n = (consBlockCtors p.nP p.ctorGroups C.fe).find? n) ∧
      (∀ n, r.findTable? n = (consBlockCtors p.nP p.ctorGroups C.fe).findTable? n))
    (fun r w s' st ⟨EH, envM, H, h1, h2, h3, h4, h5⟩ => ⟨_, ⟨EH, envM, H, rfl, h1, h2, h3, h5⟩, h4⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ctrParams _ rfl hlk)
      (ctr_spec mode ra (ctxH C H2) hok2 hs hpl (by ctx_trg hc.ctr) (by obtain ⟨⟩ := hf; constructor <;> assumption)
        hg hF hL (fun H => heqS H) q p hqp hq1 hne hml block hsp osh (shapeRep_mono hpC hsh) hlq hlr hks hrl hrl58 lsr hSd hnc
        hnP opm (blkAt_mono hpm hpC) hpml ot (pRep_mono hpC (fun _ _ h => nfRep_mono hpC h) htb) htl hel hclsl hmsb hnfc
        hmc hcden hcnd hcnew hni0 olp (eblk_mono hlp hpC) pp (blkAt_mono hpf hpC) hppl osl (slotBlk_mono hpC hsb) hsl hcb
        om (ptrsRep_mono hpC (fun _ _ h => memberRep_mono hpC h) hM) hnk orc (blkAt_mono hRC hpC) hrcb
        oms (tmBlk_mono hpC hT) Q hQ oQ (pRep_mono hpC (fun _ _ h => tblVRep_mono hpC h) hqQ) hden hbd s2
        (fun s3 g0 cvRis s7 pre s1' s' cvs hpre => hcvd s3 g0 cvRis s7 pre s1' s' cvs (by
          unfold ctbPre
          rw [am_bind_run hr1, am_bind_run hr2]
          exact hpre))))
    (fun r w s4 C4 ⟨EH, envM, H, eC, h1, h2, h3, h5⟩ => ?_)
  subst eC
  exact specR_returnI _ w (by simp [sev, Env.get_cons]) (fun t ht => ⟨EH, envM, H, h1, hpC.trans h2, h3,
    sr_of_eq ht.sr rfl rfl rfl rfl, h5⟩)

end

end ConPanqueque.T.Ind
