import ConPanqueque.T.Decl.StepDefn
import ConPanqueque.T.Decl.DmTop
import ConPanqueque.T.Decl.DefnGates
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# A definition record, with the certificate gates

`checkDecl` at a `def`: the front door, the value check, the structural `Nat` gate, the byte array operations'
gate, the division family's gate and the gate of `String.ofList` and `Char.ofNat` (the last two read the pin sets
at the word `kdS`), the install, the flush and the reserved names.  Kept apart from `StepDefn` so the inductive
files, which import `StepDefn`, do not depend on the gates.
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.WC
open ConPanqueque.V.Enc

/-- The code of the division family's, the byte operations' and the `String.ofList` gates. -/
structure DmKdCodes (mode : ConLeche.CheckMode) (C : Ctx) : Prop where
  dmm : DmmCodes mode C
  fdmm : C.code.lookup fDmm = some (dmParams.map (fun p => (p, ShapeHOL.one)), dmmBody C, .one)
  dg : DgCodes mode C

def kdS := ofString "kd_s"
/-- A definition's check also takes the pin sets' word. -/
def kddParams : List MlS := [kdQ, kdV, kdHn, kdS]

/-- `checkDecl` at a definition (its constant value at `kdQ`, value `kdV`, hint `kdHn`). -/
def kdBody (C : Ctx) : ProgHOL 64 := prologue kdLocals
  (.seq (.assign .local kdN (.load .one (vv kdQ)))
  (callR kdX fCcv [vv kdQ, .const 1, .const 0, .const 0]
  (callR kdX fDv [vv kdQ, vv kdV]
  (callR kdX fNpm [vv kdQ, vv kdV]
  (callR kdX fByo [vv kdQ, vv kdV]
  (callR kdX fDmm [vv kdQ, vv kdV, vv kdS]
  (callR kdX fOfg [vv kdQ, vv kdV, vv kdS]
  (callR kdX fInst [.const 1, vv kdQ, vv kdV, vv kdHn]
  (callR kdX fFlags []
  (flushCode C (flushRegions false)
  (.seq (.assign .local kdL (.load .one (.const (ecell C (C.PO + pinCount + 4)))))
  (.seq (.assign .local kdLn (.load .one (vv kdL)))
  (callR kdX fRsm [vv kdN, vv kdL, .const 0, vv kdLn]
  (.ite (.cmp .notEqual (vv kdX) (.const 0)) rejectP (.return (.const 0))))))))))))))))


section
variable {σ : Type}

theorem kdd_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ kdLocals → (ctxEnv C ++ kddParams.zip vals).get x = none :=
  Knot.params_none C kdLocals kddParams vals (by decide) (by decide)

/-- An environment answering as the context's: what each gate hands on. -/
structure SameEnv (C : Ctx) (fe : IFEnv) : Prop where
  find : ∀ m, fe.find? m = C.fe.find? m
  raw : ∀ m, fe.rawTable? m = C.fe.rawTable? m
  nat : fe.natLit = C.fe.natLit
  str : fe.strLit = C.fe.strLit
  base : fe.base = C.fe.base

theorem SameEnv.table {C : Ctx} {fe : IFEnv} (h : SameEnv C fe) (n : NIdx) : fe.findTable? n = C.fe.findTable? n := by
  unfold IFEnv.findTable?; rw [h.find, h.raw]

theorem SameEnv.ok {C : Ctx} {fe : IFEnv} (h : SameEnv C fe) (hok : CtxOK C) (H : List (BitVec 64)) :
    CtxOK (ctxFe (ctxH C H) fe) := ctxOK_fe (ctxOK_H hok H) h.find h.table

/-- One gate of a definition: its call, from an environment answering as the record's to another. -/
theorem specR_gateI {β : Type} {C : Ctx} {H : List (BitVec 64)} {fe0 : IFEnv} (hH : C.H <+: H) (h0 : SameEnv C fe0)
    {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64} {m : AM IFEnv} {K : IFEnv → AM β}
    {R : β → BitVec 64 → AState → PState σ → Prop} (x f : MlS) (ps : List MlS) (es : List (ExpHOL 64)) (B : ProgHOL 64)
    (vs : List (BitVec 64)) (hnd : ps.Nodup) (hlv : vs.length = ps.length) (hx : x ∈ D)
    (hc : C.code.lookup f = some (ps.map (fun p => (p, ShapeHOL.one)), B, .one))
    (hes : EvAll (fun e v => sev Γ e = some v) es vs)
    (hB : SpecR (σ := σ) (Pre (ctxFe (ctxH C H) fe0) s (ps.zip vs)) B s m (PostNP (ctxFe (ctxH C H) fe0)))
    (hk : ∀ fe1 w s1 H1, C.H <+: H1 → SameEnv C fe1 →
      SpecR (Inv (ctxFe (ctxH C H1) fe1) s1 ((x, w) :: Γ) [] D) rest s1 (K fe1) R) :
    SpecR (Inv (ctxFe (ctxH C H) fe0) s Γ M D) (callR x f es rest) s (m >>= K) R := by
  refine specR_callNC (C := ctxFe (ctxH C H) fe0) x f ps es B vs hnd hlv hx hc hes
    (PostNP (ctxFe (ctxH C H) fe0)) (fun a _ _ C' => ∃ H', C' = ctxFe (ctxH C H') a ∧ C.H <+: H' ∧ SameEnv C a)
    (fun a w s' st ⟨H', hp', hsr, h1, h2, h3, h4, h5⟩ => ⟨_, ⟨H', rfl, hH.trans hp', fun m => (h1 m).trans (h0.find m),
      fun m => (h2 m).trans (h0.raw m), h3.trans h0.nat, h4.trans h0.str, h5.trans h0.base⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ps _ hlv hlk) hB)
    (fun fe1 w s1 C1 ⟨H1, eC, hp1, h1⟩ => ?_)
  subst eC
  exact hk fe1 w s1 H1 hp1 h1

/-- `checkDecl` at a definition, its gates one after another. -/
theorem checkDecl_defn (mode : ConLeche.CheckMode) (pins : List INatOpPinSet) (fe : IFEnv) (cv : IConstantVal) (v : EIdx)
    (hint : ConLeche.ReducibilityHint) : checkDecl mode pins fe (.defnDecl cv v hint) = (do
      strGateBefore mode pins fe (.defnDecl cv v hint)
      checkConstantVal mode fe cv true false false
      let ci ← checkDefnVal mode fe cv v hint
      let fe ← natOpNames >>= fun l => if l.contains cv.name = true then checkStructuralNatPin mode fe ci cv.name else pure fe
      let fe ← byteOpNames >>= fun l => if l.contains cv.name = true then checkByteOp mode fe ci cv.name else pure fe
      let fe ← natDivModNames >>= fun l => if l.contains cv.name = true then checkDivModPin mode pins fe ci cv.name else pure fe
      let fe ← checkOfListGate mode pins fe ci cv.name
      pure (fe.push ci) >>= fun fe₂ => do
        strGateAfter fe₂ (.defnDecl cv v hint)
        flushCaches
        let b ← basisNamesOk (.defnDecl cv v hint)
        if b = true then pure fe₂ else do
          let e ← basisNamesError (.defnDecl cv v hint)
          fail e) := by
  unfold checkDecl checkDeclKind
  simp only [bind_assoc, ite_bindM, pure_bind]

set_option maxHeartbeats 16000000 in
/-- **`checkDecl` at a definition**. -/
theorem kd_spec (mode : ConLeche.CheckMode) (pins : List INatOpPinSet) (C : Ctx) (hok : CtxOK C)
    (hc : DeclCodes mode C) (hdk : DmKdCodes mode C) (ra : ConPanqueque.Hash.RuntimeAssumptions) (hs : C.side = false)
    (hpl : C.saved = none) (hg : TblGate C.fe) (hF : FlagsOK C.fe) (hL : LitsPinned C.fe C.pins)
    (cv : IConstantVal) (hstr : cv.name ≠ C.pins.names[PIN_STRING]!) (v : EIdx) (hint : ConLeche.ReducibilityHint) (q o : Nat)
    (hn : C.H[q]? = some (Enc.idxW cv.name)) (hl : C.H[q + 1]? = some (cellA C o))
    (ht : C.H[q + 2]? = some (Enc.idxW cv.type)) (hb : BlkAt C.H o (cv.levelParams.map Enc.idxW))
    (hlen : cv.levelParams.length < 2 ^ 59) (ks : List ConLeche.Name) (hkl : ks.length = cv.levelParams.length)
    (hks : ∀ j (hj : j < cv.levelParams.length), denoteN C.St.ns cv.levelParams[j] = some (ks[j]'(by omega)))
    (htyD : (denoteE C.St cv.type).isSome = true) (hvD : (denoteE C.St v).isSome = true)
    (hhint : hintN hint < 2 ^ 63) (s : AState) (wS : BitVec 64) (hS : wS = 0 ∨ SetsRep C.HB C.H wS pins) :
    SpecR (σ := σ) (Pre C s (kddParams.zip [cellA C q, Enc.idxW v, BitVec.ofNat 64 (hintN hint), wS])) (kdBody C) s
      (checkDecl mode pins C.fe (.defnDecl cv v hint)) (PostStep C) := by
  refine specR_prologue (postStep_locals C) (kdd_none C _) ?_
  rw [checkDecl_defn]
  refine specR_atEntry fun t0 ht0 => ?_
  refine specR_runBind (strBefore_run hok ht0.sr.pins rfl hstr mode pins C.fe) ?_
  refine UD.specR_heapLoadI' (C := C) kdN _ q _ hn (by decide) (by simp +decide [Env.get, kddParams, ctxEnv]) ?_
  -- the front door
  refine specR_callNIH (C := C) kdX fCcv ccvParams [vv kdQ, .const 1, .const 0, .const 0] (ccvBody C)
    [cellA C q, boolW true, boolW false, boolW false] (by decide) rfl (by decide) hc.ccv
    ⟨(by simp +decide [Env.get, kddParams, ctxEnv]), rfl, rfl, rfl, trivial⟩
    (fun a w s' st => checkConstantVal mode C.fe cv true false false s = .ok (a, s') ∧ PostU C a w s' st)
    (fun a w s' H' => checkConstantVal mode C.fe cv true false false s = .ok (a, s'))
    (fun a w s' st ⟨hrun, H', hp', hsr⟩ => ⟨H', hp', hrun, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ccvParams _ rfl hlk)
      (specR_run (ccv_full mode C hok hc.k.g hc.k.p hc.pim hc.non ra hs hc.k hc.ac hc.lso hc.lsoc hc.ndh hc.ndg hc.lbb hc.cB
        hc.bvb hc.hf hc.cF hc.fvb hc.atc hc.al hc.crff hc.crf hc.ens C.fe rfl cv true false false q o hn hl ht hb
        (by omega) ks hkl hks s)))
    (fun _ w s1 H1 hp1 hrun1 => ?_)
  have hnew := ccv_fresh hrun1
  have hok1 := ctxOK_H hok H1
  -- the value check
  refine specR_callNIH (C := ctxH C H1) kdX fDv dvParams [vv kdQ, vv kdV] dvBody [cellA C q, Enc.idxW v]
    (by decide) rfl (by decide) hc.dv ⟨(by simp +decide [Env.get, kddParams, ctxEnv]), (by simp +decide [Env.get, kddParams, ctxEnv]), trivial⟩
    (fun a w s' st => checkDefnVal mode C.fe cv v hint s1 = .ok (a, s') ∧ PostCI (ctxH C H1) a w s' st)
    (fun a w s' H' => checkDefnVal mode C.fe cv v hint s1 = .ok (a, s'))
    (fun a w s' st ⟨hrun, H', hp', hsr⟩ => ⟨H', hp', hrun, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu dvParams _ rfl hlk)
      (specR_run (defn_spec mode (ctxH C H1) hok1 ra hs (kcodes_H hc.k H1) (allCodes_H hc.ac H1) hc.vg cv v q
        (fun H s' hp => vg_spec (ctxH C H) (ctxOK_H hok H) hc.lbb (by ctx_tr hc.cB) hc.bvb hc.hf (by ctx_tr hc.cF) hc.fvb
          hc.atc (by ctx_tr hc.al) hc.crff (by ctx_tr hc.crf) C.fe rfl cv v q o (get_prefix hl (hp1.trans hp))
          (blkAt_mono hb (hp1.trans hp)) (by omega) ks hkl hks s')
        (get_prefix ht hp1) hint s1)))
    (fun ci w s2 H2 hp2 hrun2 => ?_)
  have hci := checkDefnVal_ci hrun2
  subst hci
  have hp12 : C.H <+: H2 := hp1.trans hp2
  have hok2 := ctxOK_H hok H2
  -- the certificate gates: the structural operations, the byte array operations, the division family, the
  -- old string rule's two constants
  have h0 : SameEnv C C.fe := ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩
  have hsets : ∀ H, C.H <+: H → wS = 0 ∨ SetsRep C.HB H wS pins := fun H hp => hS.imp id (setsRep_mono hp pins wS)
  refine specR_gateI (C := C) (fe0 := C.fe) hp12 h0 kdX fNpm npParams [vv kdQ, vv kdV] (npmBody C)
    [cellA C q, Enc.idxW v] (by decide) rfl (by decide) hc.fnpm
    ⟨by simp +decide [Env.get, kddParams, ctxEnv], by simp +decide [Env.get, kddParams, ctxEnv], trivial⟩
    (npm_spec ra mode (ctxH C H2) hok2 (by ctx_tr hc.npm) hs s2 cv v hint q o (get_prefix hn hp12)
        (get_prefix hl hp12) (get_prefix ht hp12) (blkAt_mono hb hp12) (by omega))
    (fun fe0 w s3 H3 hp13 e0 => ?_)
  refine specR_gateI (C := C) hp13 e0 kdX fByo npParams [vv kdQ, vv kdV] (byoBody C)
    [cellA C q, Enc.idxW v] (by decide) rfl (by decide) hdk.dg.byo
    ⟨by simp +decide [Env.get, kddParams, ctxEnv], by simp +decide [Env.get, kddParams, ctxEnv], trivial⟩
    (byo_spec ra mode (ctxFe (ctxH C H3) fe0) (e0.ok hok H3) (dgCodes_new hdk.dg (congrArg (fun b => b.lits) e0.base) C.EH C.envM C.tblM H3)
        hs s3 cv v hint q o (get_prefix hn hp13) (get_prefix hl hp13) (get_prefix ht hp13) (blkAt_mono hb hp13) (by omega))
    (fun fe2 wb s3b H3b hp13b e2 => ?_)
  refine specR_gateI (C := C) hp13b e2 kdX fDmm dmParams [vv kdQ, vv kdV, vv kdS] (dmmBody C)
    [cellA C q, Enc.idxW v, wS] (by decide) rfl (by decide) hdk.fdmm
    ⟨by simp +decide [Env.get, kddParams, ctxEnv], by simp +decide [Env.get, kddParams, ctxEnv],
      by simp +decide [Env.get, kddParams, ctxEnv], trivial⟩
    (dmm_spec ra mode (ctxFe (ctxH C H3b) fe2) (e2.ok hok H3b) (by rw [← fe_setBase e2.base]; ctx_tr hdk.dmm)
        hs s3b cv v hint q o (get_prefix hn hp13b) (get_prefix hl hp13b) (get_prefix ht hp13b) (blkAt_mono hb hp13b) (by omega)
        pins wS (hsets H3b hp13b))
    (fun fe3 wd s3c H3c hp13c e3 => ?_)
  refine specR_gateI (C := C) hp13c e3 kdX fOfg dmParams [vv kdQ, vv kdV, vv kdS] (ofgBody C)
    [cellA C q, Enc.idxW v, wS] (by decide) rfl (by decide) hdk.dg.ofg
    ⟨by simp +decide [Env.get, kddParams, ctxEnv], by simp +decide [Env.get, kddParams, ctxEnv],
      by simp +decide [Env.get, kddParams, ctxEnv], trivial⟩
    (ofg_spec ra mode (ctxFe (ctxH C H3c) fe3) (e3.ok hok H3c) (dgCodes_new hdk.dg (congrArg (fun b => b.lits) e3.base) C.EH C.envM C.tblM H3c)
        hs s3c cv v hint q o (get_prefix hn hp13c) (get_prefix hl hp13c) (get_prefix ht hp13c) (blkAt_mono hb hp13c) (by omega)
        pins wS (hsets H3c hp13c))
    (fun fe1 wo s3d H4 hp14 e1 => ?_)
  have hf1' := e1.find
  have ht1 := e1.table
  have hg1 : TblGate fe1 := fun n t h => by rw [hf1']; rw [e1.raw] at h; exact hg n t h
  have hF1 : FlagsOK fe1 := FlagsOK.of_same hF (by rw [e1.base]) hf1' e1.nat e1.str
  have hL1 : LitsPinned fe1 C.pins := litsPinned_fe e1.base hL
  have hnew1 : fe1.find? cv.name = none := by rw [hf1']; exact hnew
  refine specR_atEntry fun t3d ht3d => ?_
  -- install
  have hok4 : CtxOK (ctxFe (ctxH C H4) fe1) := ctxOK_fe (ctxOK_H hok H4) hf1' ht1
  have hden : NewDen (.defnInfo cv v hint) s3d.store := by
    refine ⟨fun n hn' => ?_, denoteE_isSome_ext ht3d.sr.floor htyD, by show cv.levelParams.length + 1 < 2 ^ 60; omega,
      fun cv' v' h' e => by cases e; exact denoteE_isSome_ext ht3d.sr.floor hvD, fun _ _ e => by cases e⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn'
    exact Option.isSome_iff_exists.mpr ⟨_, denoteN_ext (hks j hj) ht3d.sr.floor⟩
  refine specR_callNC (C := ctxFe (ctxH C H4) fe1) (D := ctxLocals ++ kdLocals) kdX fInst inParams
    [.const 1, vv kdQ, vv kdV, vv kdHn] (instBody C)
    [1, cellA C q, Enc.idxW v, BitVec.ofNat 64 (hintN hint)] (by decide) rfl (by decide) hc.inst ?_
    (fun a w s' st => (pure (fe1.push (.defnInfo cv v hint)) : AM IFEnv) s3d = .ok (a, s') ∧
      PostInst (ctxFe (ctxH C H4) fe1) (.defnInfo cv v hint) a w s' st)
    (fun a w s' C' => s' = s3d ∧ a = fe1.push (.defnInfo cv v hint) ∧ ∃ EH ox, C' = ctxIns (ctxFe (ctxH C H4) fe1)
        ((fe1.push (.defnInfo cv v hint)).setFlags fe1.natLit fe1.strLit) EH
        (C.envM.insert cv.name (ecell C ox)) ∧ C.EH <+: EH ∧ CIE C.EB EH ox (.defnInfo cv v hint))
    (fun a w s' st ⟨hrun, ⟨EH, ox, hpE, hcie, hsr⟩⟩ => by
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
      exact ⟨_, ⟨hrun.2.symm, hrun.1.symm, EH, ox, rfl, hpE, hcie⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu inParams _ rfl hlk)
      (specR_run (inst_spec (ctxFe (ctxH C H4) fe1) hok4 hc.cp hc.k.s hc.k.i s3d (.defnInfo cv v hint) q o
        (get_prefix hn hp14) (get_prefix hl hp14) (get_prefix ht hp14) (blkAt_mono hb hp14)
        (by show cv.levelParams.length < 2 ^ 60; omega)
        1 (Enc.idxW v) (BitVec.ofNat 64 (hintN hint)) (fun EH ox b h => cie_defn hhint h) hg1 hnew1 hden
        (fun _ _ _ _ _ e => by cases e))))
    (fun a w s4 C4 ⟨hs4, ha, EH, ox, eC, hpE, hcie⟩ => ?_)
  · exact ⟨rfl, (by simp +decide [Env.get, kddParams, ctxEnv]), (by simp +decide [Env.get, kddParams, ctxEnv]), (by simp +decide [Env.get, kddParams, ctxEnv]), trivial⟩
  subst eC hs4 ha
  -- the literal flags
  set ci : IConstantInfo := .defnInfo cv v hint with hcidef
  set CI := ctxIns (ctxFe (ctxH C H4) fe1) ((fe1.push ci).setFlags fe1.natLit fe1.strLit) EH
    (C.envM.insert cv.name (ecell C ox)) with hCI
  have hokI : CtxOK CI := ctxOK_ins hok4 hpE hcie (pushOld_find fe1 ci) (pushOld_findTable hg1 ci hnew1)
  have hfP : ∀ n, (fe1.push ci).find? n = CI.fe.find? n := fun n => (IFEnv.setFlags_find? _ _ _ n).symm
  have htP : ∀ n, (fe1.push ci).findTable? n = CI.fe.findTable? n := fun n => by
    show _ = ((fe1.push ci).setFlags fe1.natLit fe1.strLit).findTable? n
    unfold IFEnv.findTable?; rw [IFEnv.setFlags_find?, IFEnv.setFlags_rawTable?]
  obtain ⟨hfn, hfs⟩ := push_flags_found (C := ctxFe (ctxH C H4) fe1) hF1 hL1 ci ox EH
  refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => (pure (fe1.push ci) >>= fun fe₂ => (do
      strGateAfter fe₂ (IDeclaration.defnDecl cv v hint)
      flushCaches
      let b ← basisNamesOk (IDeclaration.defnDecl cv v hint)
      if b = true then pure fe₂ else do
        let e ← basisNamesError (IDeclaration.defnDecl cv v hint)
        fail e))) rfl ?_
  refine specR_callNC (C := CI) (D := ctxLocals ++ kdLocals) kdX fFlags [] [] flBody [] (by decide) rfl (by decide)
    hc.flags trivial (fun a w s' st => PostFl CI (fe1.push ci) a w s' st ∧ s' = s4)
    (fun _ w s' C' => s' = s4 ∧ ∃ H5, C' = ctxFe (ctxH CI H5) (fe1.push ci) ∧ CI.H <+: H5)
    (fun a w s' st ⟨⟨H5, hp5, hsr⟩, hs'⟩ => ⟨_, ⟨hs', H5, rfl, hp5⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [] _ rfl hlk)
      (specR_pureState (fl_spec CI hokI hc.natF hc.strF hc.k.g hc.k.p s4 hfP htP hfn hfs)))
    (fun _ w s5 C5 ⟨hs5, H5, eC, hp5⟩ => ?_)
  subst eC hs5
  simp only [pure_bind]
  -- the string gate, the flush
  have hokF : CtxOK (ctxFe (ctxH CI H5) (fe1.push ci)) :=
    ctxOK_fe (ctxOK_H hokI H5) (fun n => hfP n) (fun n => htP n)
  refine specR_atEntry fun tg htg => ?_
  refine specR_runBind (strAfter_run hokF htg.sr.pins rfl hstr _) ?_
  refine specR_flushTopI hokF hpl false flushCaches rfl (by decide) ?_
  -- the reserved names
  simp only [basisNamesOk]
  refine specR_atEntry fun t4 ht4 => ?_
  refine specR_runBind (basisUnres_run hokF ht4.sr.pins cv.name) ?_
  obtain ⟨wR, hwR, oR, hwoR, hblkR⟩ := hokF.pinsRel.2.2.2.2.2.2
  have hblkR' : EBlk EH oR (C.pins.reserved.map Enc.idxW) := hblkR
  refine specR_envLoadI kdL _ (C.PO + pinCount + 4) wR (by decide) rfl hwR ?_
  have hlR : (ctxFe (ctxH CI H5) (fe1.push ci)).EH[oR]? = some (BitVec.ofNat 64 C.pins.reserved.length) := by
    have h := hblkR'.1; simp only [List.length_map] at h; exact h
  refine specR_envLoadI kdLn (vv kdL) oR _ (by decide) (by simp [Env.get, hwoR]; rfl) hlR ?_
  refine specR_atEntry fun t5 ht5 => ?_
  have hlenR : C.pins.reserved.length < 2 ^ 62 := by
    have hl2 : EH.length ≤ C.EN := ht5.sr.env.1.len
    have hlay : C.EB.toNat + 8 * C.EN + 8 < 2 ^ 64 := hokF.envLay
    rcases Nat.eq_zero_or_pos C.pins.reserved.length with h0 | hpos
    · omega
    · have h1 := hblkR'.2 (C.pins.reserved.length - 1) (by simp; omega)
      have hlt : oR + 1 + (C.pins.reserved.length - 1) < EH.length := (List.getElem?_eq_some_iff.mp h1).1
      omega
  refine specR_callPure (C := ctxFe (ctxH CI H5) (fe1.push ci)) kdX fRsm rmParams
    [vv kdN, vv kdL, .const 0, vv kdLn] rsmBody
    [Enc.idxW cv.name, ecell C oR, BitVec.ofNat 64 0, BitVec.ofNat 64 C.pins.reserved.length]
    (C.pins.reserved.contains cv.name) (by decide) rfl (by decide) hc.rsm
    ⟨by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, kddParams, ctxEnv], by simp [Env.get, hwoR]; rfl,
      rfl, by simp +decide [Env.get], trivial⟩
    (PostB (ctxFe (ctxH CI H5) (fe1.push ci))) (fun b w _ _ => w = boolW b)
    (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu rmParams _ rfl hlk)
      (rsm_spec (ctxFe (ctxH CI H5) (fe1.push ci)) hc.rsm C.pins.reserved oR hblkR' hlenR cv.name _ _ 0
        (ctxFe (ctxH CI H5) (fe1.push ci)).H (List.prefix_refl _) rfl (Nat.zero_le _)))
    (fun w H6 hp6 hw => ?_)
  subst hw
  refine specR_failIteF (c := !C.pins.reserved.contains cv.name) _ (boolW (C.pins.reserved.contains cv.name))
    (by simp +decide [sev, Env.get]; exact nez_b _)
    (fun h => by
      have e : C.pins.reserved.contains cv.name = false := by simpa using h
      rw [e]; rfl)
    (fun h => by
      have e : C.pins.reserved.contains cv.name = true := by simpa using h
      rw [e]; decide) (fun _ => ?_)
  exact specR_returnI _ 0 rfl (fun t ht => ⟨EH, C.envM.insert cv.name (ecell C ox), C.tblM, H6, hpE,
    hp14.trans (hp5.trans hp6), ctxOK_H hokF H6, sr_of_eq ht.sr rfl rfl rfl rfl, hg1.push ci, hF1.push ci,
    by unfold LitsPinned; rw [IFEnv.push_base]; exact hL1⟩)



end

end ConPanqueque.T.Decl
