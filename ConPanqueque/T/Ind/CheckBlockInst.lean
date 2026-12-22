import ConPanqueque.T.Ind.CtxTrG
import ConPanqueque.T.Ind.TblWrite
import ConPanqueque.T.Ind.RecInstall
import ConPanqueque.T.Ind.RecInstallAll
import ConPanqueque.T.Ind.BlockTables
import ConPanqueque.T.Ind.CtorsFresh

/-!
# `checkBlock`'s install: the recursors, then the table (if any)

`cbkInst`: every recursor installed (`ria`, their rules fire `.plain`); with one table, its structure looked up (absent hangs)
and the table installed.  Stated over a plain context `K`, so no nested context is unfolded.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

def ciX := ofString "cbk_x"
def ciOr1 := ofString "cbk_or1"
def ciNrl := ofString "cbk_nrl"
def ciNqq := ofString "cbk_nqq"
def ciTq := ofString "cbk_tq"
def ciT := ofString "cbk_t"
def ciTn := ofString "cbk_tn"
def ciY := ofString "cbk_y"
def ciK := ofString "cbk_nm0"

def fTablesInstall := ofString "tablesInstall"

/-- The install: the recursors, then every table. -/
def cbkInst (C : Ctx) : ProgHOL 64 :=
  .seq (.call (some (some (.local, ciX), none)) fRia [vv ciOr1, .const 0, vv ciNrl, vv ciK])
  (.seq (.call (some (some (.local, ciY), none)) fTablesInstall [vv ciTq, .const 0, vv ciNqq]) (.return (.const 0)))

/-- The context with an environment, its heap, constant table, table memo and value heap replaced. -/
def ctxNT (C : Ctx) (fe : IFEnv) (EH : List (BitVec 64)) (envM tblM : Std.HashMap NIdx (BitVec 64))
    (H : List (BitVec 64)) : Ctx := { C with fe := fe, EH := EH, envM := envM, tblM := tblM, H := H }

theorem tblGate_pushTable {fe : IFEnv} (h : TblGate fe) (t : IProjTable) (hs : (fe.find? t.structName).isSome = true) :
    TblGate (fe.pushTable t) := by
  intro n t' ht
  rw [find?_pushTable]
  rw [rawTable?_pushTable] at ht
  by_cases e : (t.structName == n) = true
  · have : t.structName = n := by simpa using e
    rw [← this]; exact hs
  · simp only [e, Bool.false_eq_true, ↓reduceIte] at ht; exact h n t' ht

section
variable {σ : Type}

/-- After the block: its install's context. -/
def PostBlk (C : Ctx) (fe : IFEnv) (_ : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ EH envM tblM H, C.EH <+: EH ∧ C.H <+: H ∧ CtxOK (ctxNT C fe EH envM tblM H) ∧ SR (ctxNT C fe EH envM tblM H) s' st ∧
    TblGate fe ∧ FlagsOK fe ∧ LitsPinned fe C.pins

theorem postBlk_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostBlk C a w s' st → PostBlk C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨EH, envM, tblM, H, h1, h2, h3, h4, h5⟩ =>
    ⟨EH, envM, tblM, H, h1, h2, h3, sr_of_eq h4 rfl rfl rfl rfl, h5⟩

theorem postBlk_lower {C : Ctx} {St : EStore} (hx : Ext C.St St) :
    ∀ a w s' (st : PState σ), PostBlk (ctxSt C St) a w s' st → PostBlk C a w s' st :=
  fun _ _ _ _ ⟨EH, envM, tblM, H, h1, h2, h3, h4, h5⟩ =>
    ⟨EH, envM, tblM, H, h1, h2, ctxOK_unSt h3, sr_lower (C := ctxNT C _ EH envM tblM H) h4 hx, h5⟩


/-! ## The tables, one after another -/

def tiQ := ofString "ti_q"
def tiI := ofString "ti_i"
def tiN := ofString "ti_n"
def tiT := ofString "ti_t"
def tiTn := ofString "ti_tn"
def tiY := ofString "ti_y"
def tiX := ofString "ti_x"
def tiR := ofString "ti_r"

def tiParams : List MlS := [tiQ, tiI, tiN]
def tiLocals : List MlS := [tiT, tiTn, tiY, tiX, tiR]

def tiBody (C : Ctx) : ProgHOL 64 := prologue tiLocals
  (.ite (.cmp .lower (vv tiI) (vv tiN))
    (.seq (.assign .local tiT (.load .one (.op .add [vv tiQ, .op .add [.panop .mul [vv tiI, .const 8], .const 8]])))
    (.seq (.assign .local tiTn (.load .one (vv tiT)))
    (envFindP C tiY (vv tiTn)
    (.ite (.cmp .equal (vv tiY) (.const 0)) hang
    (.seq (.call (some (some (.local, tiX), none)) fTw [vv tiT])
    (.seq (.call (some (some (.local, tiR), none)) fTablesInstall [vv tiQ, .op .add [vv tiI, .const 1], vv tiN])
      (.return (.const 0))))))))
    (.return (.const 0)))

/-- The code the tables' install runs. -/
structure TICodes (C : Ctx) : Prop where
  self : C.code.lookup fTablesInstall = some (tiParams.map (fun p => (p, ShapeHOL.one)), tiBody C, .one)
  tw : C.code.lookup fTw = some (twParams.map (fun p => (p, ShapeHOL.one)), twBody C, .one)
  cp : C.code.lookup fCpy = some (Decl.cpParams.map (fun p => (p, ShapeHOL.one)), cpyBody, .one)
  mS : C.code.lookup fMemoSet = some ([(pG, .one), (pLen, .one), (pVal, .one)], memoSetBody, .one)
  mI : C.code.lookup fMemoIns = some ([(pG, .one), (pLen, .one), (pVal, .one)], memoInsBody, .one)
  mG : C.code.lookup fMemoGet = some ([(pG, .one), (pLen, .one)], memoGetBody, .one)
  mP : C.code.lookup fMemoProbe = some ([(pG, .one), (pLen, .one)], memoProbeBody, .one)

section
variable {σ : Type}

theorem ti_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ tiLocals → (ctxEnv C ++ tiParams.zip vals).get x = none :=
  Knot.params_none C tiLocals tiParams vals (by decide) (by decide)

theorem ctxNT_tb (K : Ctx) (fe fe' : IFEnv) (EH EH' : List (BitVec 64)) (tblM tblM' : Std.HashMap NIdx (BitVec 64))
    (envM : Std.HashMap NIdx (BitVec 64)) (H : List (BitVec 64)) :
    ctxNT (ctxTb K fe EH tblM) fe' EH' envM tblM' H = ctxNT K fe' EH' envM tblM' H := rfl

set_option maxHeartbeats 16000000 in
/-- **`tablesInstall`** from table `i`: each table's structure looked up (absent halts), the table installed. -/
theorem ti_spec (Q : List IProjTable) (oQ : Nat) (hQl : Q.length < 2 ^ 58) :
    ∀ f i (K : Ctx) (s : AState), Q.length - i = f → i ≤ Q.length → CtxOK K → TICodes K →
      TblGate K.fe → FlagsOK K.fe → LitsPinned K.fe K.pins →
      PRep K K.H oQ (fun H o t => TblVRep K H o t) Q →
      (∀ t ∈ Q, NewTblDen t K.St ∧ t.levelParams.length < 2 ^ 60 ∧ t.bodies.size < 2 ^ 60 ∧
        t.numParams < 2 ^ 63 ∧ t.numFields < 2 ^ 63) →
      SpecR (σ := σ) (Pre K s (tiParams.zip [cellA K oQ, BitVec.ofNat 64 i, BitVec.ofNat 64 Q.length])) (tiBody K) s
        (pure (IFEnv.pushTables (Q.drop i) K.fe)) (PostBlk K) := by
  intro f
  induction f with
  | zero =>
    intro i K s hf hi hok hc hg hF hL hqQ htab
    have hin : i = Q.length := by omega
    subst hin
    refine specR_prologue (postBlk_locals _) (ti_none _ _) ?_
    have hlw := nd_lt_iff Q.length Q.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, tiParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_length, IFEnv.pushTables]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨K.EH, K.envM, K.tblM, K.H, List.prefix_refl _, List.prefix_refl _, hok,
      sr_of_eq ht.sr rfl rfl rfl rfl, hg, hF, hL⟩)
  | succ f ih =>
    intro i K s hf hi hok hc hg hF hL hqQ htab
    have hin : i < Q.length := by omega
    refine specR_prologue (postBlk_locals _) (ti_none _ _) ?_
    have hlw := nd_lt_iff i Q.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, tiParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hin])
      (fun _ => ?_) (fun h => absurd h (by decide))
    rw [List.drop_eq_getElem_cons hin, IFEnv.pushTables]
    obtain ⟨qps, hqQl, hqQb, hqQr⟩ := hqQ
    have hq0 := hqQb.2 i (by simp [hqQl]; omega)
    simp only [List.getElem_map] at hq0
    refine UD.specR_heapLoadI' (C := K) tiT _ (oQ + 1 + i) _ hq0 (by decide)
      (by simp +decide [sev, Env.get, tiParams, ctxEnv]; exact cellA_mulIdx K oQ i (by omega)) ?_
    have htv : TblVRep K K.H (qps[i]'(by omega)) Q[i] := hqQr i hin (by omega)
    refine UD.specR_heapLoadI' (C := K) tiTn (vv tiT) _ _ htv.1 (by decide) (by simp [sev, Env.get_cons] <;> rfl) ?_
    refine specR_envFindI hok hc.mG hc.mP tiY (vv tiTn) Q[i].structName (by decide)
      (by simp +decide [sev, Env.get_cons]) (by simp +decide [Env.get_cons, Env.get, tiParams, ctxEnv] <;> rfl) ?_
    have hrel := find_rel hok Q[i].structName
    revert hrel
    rcases hfn : K.fe.find? Q[i].structName with _ | ci0
    · intro hrel
      simp only at hrel
      rw [hrel]
      exact specR_ifI _ 1 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => specR_hangI) (fun h => absurd h (by decide))
    intro ⟨o', hm, hci⟩
    rw [hm]
    refine specR_atEntry fun t8 ht8 => ?_
    have hoE : o' < K.EN := Nat.lt_of_lt_of_le (cie_lt hci) ht8.sr.env.1.len
    refine specR_ifI _ 0 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact ecell_succ_ne hok hoE)
      (fun h => absurd rfl h) (fun _ => ?_)
    have hs : (K.fe.find? Q[i].structName).isSome = true := by rw [hfn]; rfl
    obtain ⟨hnew, b1, b2, b3, b4⟩ := htab Q[i] (List.getElem_mem hin)
    refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => pure (IFEnv.pushTables (Q.drop (i + 1)) (K.fe.pushTable Q[i])))
      (by rw [pure_bind]) ?_
    refine specR_callNC (C := K) tiX fTw twParams [vv tiT] (twBody K) [cellA K (qps[i]'(by omega))]
      (by decide) rfl (by decide) hc.tw ⟨by simp +decide [sev, Env.get_cons] <;> rfl, trivial⟩
      (PostTW K Q[i] s)
      (fun _ w s' C' => s' = s ∧ ∃ EH tblM, C' = ctxTb K (K.fe.pushTable Q[i]) EH tblM ∧ K.EH <+: EH ∧
        CtxOK (ctxTb K (K.fe.pushTable Q[i]) EH tblM))
      (fun a w s' st ⟨hs', EH, tblM, h1, h2, h3⟩ => ⟨_, ⟨hs', EH, tblM, rfl, h1, h2⟩, h3⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu twParams _ rfl hlk)
        (tw_spec K hok hc.cp hc.mS hc.mI Q[i] _ htv hs hnew b1 b2 b3 b4 s))
      (fun _ w s9 C9 ⟨es9, EH9, tblM9, eC, hpE9, hok9⟩ => ?_)
    subst eC es9
    have hc9 : TICodes (ctxTb K (K.fe.pushTable Q[i]) EH9 tblM9) :=
      ⟨by ctx_trg hc.self, by ctx_trg hc.tw, hc.cp, hc.mS, hc.mI, hc.mG, hc.mP⟩
    have hg9 : TblGate (K.fe.pushTable Q[i]) := tblGate_pushTable hg Q[i] hs
    have hF9 : FlagsOK (K.fe.pushTable Q[i]) := FlagsOK.of_same hF rfl (fun n => find?_pushTable _ Q[i] n) rfl rfl
    have hL9 : LitsPinned (K.fe.pushTable Q[i]) K.pins := by unfold LitsPinned; exact hL
    refine specR_congr (m' := (pure (IFEnv.pushTables (Q.drop (i + 1)) (K.fe.pushTable Q[i])) : AM IFEnv) >>=
      fun a => pure a) (by simp) ?_
    refine specR_callNC (C := ctxTb K (K.fe.pushTable Q[i]) EH9 tblM9) tiR fTablesInstall tiParams
      [vv tiQ, .op .add [vv tiI, .const 1], vv tiN] (tiBody K)
      [cellA K oQ, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 Q.length] (by decide) rfl (by decide) hc.self
      ⟨by simp +decide [sev, Env.get_cons, Env.get, tiParams, ctxEnv] <;> rfl,
        by simp +decide [sev, Env.get_cons, Env.get, tiParams, ctxEnv]; exact word_add1_eq i,
        by simp +decide [sev, Env.get_cons, Env.get, tiParams, ctxEnv], trivial⟩
      (PostBlk (ctxTb K (K.fe.pushTable Q[i]) EH9 tblM9))
      (fun a w s' C' => ∃ EH envM tblM H, C' = ctxNT K a EH envM tblM H ∧ K.EH <+: EH ∧ K.H <+: H ∧
        CtxOK (ctxNT K a EH envM tblM H) ∧ TblGate a ∧ FlagsOK a ∧ LitsPinned a K.pins)
      (fun (a : IFEnv) (w : BitVec 64) (s' : AState) (st : PState σ) ⟨EH, envM, tblM, H, h1, h2, h3, h4, h5⟩ =>
        ⟨ctxNT K a EH envM tblM H, ⟨EH, envM, tblM, H, rfl, hpE9.trans h1, h2, h3, h5⟩, h4⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu tiParams _ rfl hlk)
        (ih (i + 1) (ctxTb K (K.fe.pushTable Q[i]) EH9 tblM9) s9 (by omega) (by omega) hok9 hc9 hg9 hF9 hL9
          ⟨qps, hqQl, hqQb, hqQr⟩ htab))
      (fun a w s10 C10 ⟨EH, envM, tblM, H, eC, h1, h2, h3, h4, h5, h6⟩ => ?_)
    subst eC
    exact specR_returnI _ 0 rfl (fun t' ht => ⟨EH, envM, tblM, H, h1, h2, h3, sr_of_eq ht.sr rfl rfl rfl rfl,
      h4, h5, h6⟩)

end

set_option maxHeartbeats 8000000 in
/-- **The block's install** at a plain context. -/
theorem ci_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (K : Ctx) (hok : CtxOK K) (hcR : RIACodes K)
    (hti : TICodes K)
    (hcp : K.code.lookup fCpy = some (Decl.cpParams.map (fun p => (p, ShapeHOL.one)), cpyBody, .one))
    (hcS : K.code.lookup fMemoSet = some ([(pG, .one), (pLen, .one), (pVal, .one)], memoSetBody, .one))
    (hcI : K.code.lookup fMemoIns = some ([(pG, .one), (pLen, .one), (pVal, .one)], memoInsBody, .one))
    (hcG : K.code.lookup fMemoGet = some ([(pG, .one), (pLen, .one)], memoGetBody, .one))
    (hcP : K.code.lookup fMemoProbe = some ([(pG, .one), (pLen, .one)], memoProbeBody, .one))
    (hg : TblGate K.fe) (hF : FlagsOK K.fe) (hL : LitsPinned K.fe K.pins)
    (p : BlockShape) (hkb : p.k < 2 ^ 63)
    (rcs : List RecShape) (or1 : Nat) (hR : PtrsRep K K.H or1 (RecRep K K.H) rcs) (hrl : rcs.length < 2 ^ 58)
    (hfd : ∀ rc ∈ rcs, ∀ sa sb f, StateOK sa → sa.pins = K.pins → Ext K.St sa.store → recFire p rc sa = .ok (f, sb) →
      FireDen f sb.store)
    (hlps : ∀ rc ∈ rcs, rc.cvR.levelParams.length < 2 ^ 60) (hden : ∀ rc ∈ rcs, CVDen rc.cvR K.St) (Q : List IProjTable) (hQl : Q.length < 2 ^ 58) (oQ : Nat)
    (hqQ : PRep K K.H oQ (fun H o t => TblVRep K H o t) Q)
    (htab : ∀ t ∈ Q, NewTblDen t K.St ∧ t.levelParams.length < 2 ^ 60 ∧ t.bodies.size < 2 ^ 60 ∧
      t.numParams < 2 ^ 63 ∧ t.numFields < 2 ^ 63)
    (s : AState) (Γ : Env) (D : List MlS) (hD : ciX ∈ D ∧ ciT ∈ D ∧ ciTn ∈ D ∧ ciY ∈ D)
    (hor : Γ.get ciOr1 = some (cellA K or1)) (hnr : Γ.get ciNrl = some (BitVec.ofNat 64 rcs.length)) (htq : Γ.get ciTq = some (cellA K oQ))
    (hnq : Γ.get ciNqq = some (BitVec.ofNat 64 Q.length)) (hkb' : Γ.get lKb = some K.KB)
    (hk : Γ.get ciK = some (BitVec.ofNat 64 p.k)) :
    SpecR (σ := σ) (Inv K s Γ [] D) (cbkInst K) s
      (blockRecs p rcs >>= fun recs => pure (IFEnv.pushTables Q (IFEnv.pushAll recs K.fe))) (PostBlk K) := by
  obtain ⟨hdX, hdT, hdTn, hdY⟩ := hD
  unfold cbkInst
  refine specR_congr (m' := (blockRecs p rcs >>= fun recs => pure (IFEnv.pushAll recs K.fe) : AM IFEnv) >>=
      fun fe' => pure (IFEnv.pushTables Q fe')) (by simp only [bind_assoc, pure_bind]) ?_
  refine specR_callNC (C := K) ciX fRia riaParams [vv ciOr1, .const 0, vv ciNrl, vv ciK] riaBody
    [cellA K or1, BitVec.ofNat 64 0, BitVec.ofNat 64 rcs.length, BitVec.ofNat 64 p.k]
    (by decide) rfl hdX hcR.self ⟨by simp [sev, hor], by simp [sev], by simp [sev, hnr], by simp [sev, hk], trivial⟩
    (PostEnv K)
    (fun r w s' C' => ∃ EH envM H, C' = ctxNew K r EH envM H ∧
      K.EH <+: EH ∧ K.H <+: H ∧ CtxOK (ctxNew K r EH envM H) ∧ TblGate r ∧ FlagsOK r ∧ LitsPinned r K.pins)
    (fun a w s' st ⟨EH, envM, H, h1, h2, h3, h4, h5, h6, h7⟩ =>
      ⟨_, ⟨EH, envM, H, rfl, h1, h2, h3, h5, h6, h7⟩, h4⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu riaParams _ rfl hlk)
      (by
        have h := ria_spec (σ := σ) ra K hcR p hkb rcs or1 hR hrl hlps hden hfd _ 0 K.fe K.EH K.envM K.H s rfl
          (Nat.zero_le _) (List.prefix_refl _) (List.prefix_refl _) hok hg hF hL
        rw [List.drop_zero] at h
        exact h))
    (fun fe' w s8 C8 ⟨EH8, envM8, H8, eC, hpE8, hp8, hok8, hg8, hF8, hL8⟩ => ?_)
  subst eC
  have hp8' : K.H <+: H8 := hp8
  have hti8 : TICodes (ctxNew K fe' EH8 envM8 H8) :=
    ⟨by ctx_trg hti.self, by ctx_trg hti.tw, hti.cp, hti.mS, hti.mI, hti.mG, hti.mP⟩
  obtain ⟨qps, hqQl, hqQb, hqQr⟩ := hqQ
  have hqQ8 : PRep (ctxNew K fe' EH8 envM8 H8) H8 oQ
      (fun H o t => TblVRep K H o t) Q :=
    ⟨qps, hqQl, blkAt_mono hqQb hp8', fun j hj ho => tblVRep_mono hp8' (hqQr j hj ho)⟩
  refine specR_congr (m' := (pure (IFEnv.pushTables (Q.drop 0) fe') : AM IFEnv) >>=
    fun a => pure a) (by simp) ?_
  refine specR_callNC (C := ctxNew K fe' EH8 envM8 H8) ciY fTablesInstall tiParams
    [vv ciTq, .const 0, vv ciNqq] (tiBody K) [cellA K oQ, BitVec.ofNat 64 0, BitVec.ofNat 64 Q.length] (by decide) rfl
    hdY hti.self ⟨by simp +decide [sev, Env.get_cons, htq], rfl, by simp +decide [sev, Env.get_cons, hnq], trivial⟩
    (PostBlk (ctxNew K fe' EH8 envM8 H8))
    (fun a w s' C' => ∃ EH envM tblM H, C' = ctxNT K a EH envM tblM H ∧ K.EH <+: EH ∧ K.H <+: H ∧
      CtxOK (ctxNT K a EH envM tblM H) ∧ TblGate a ∧ FlagsOK a ∧ LitsPinned a K.pins)
    (fun (a : IFEnv) (w : BitVec 64) (s' : AState) (st : PState σ) ⟨EH, envM, tblM, H, h1, h2, h3, h4, h5⟩ =>
      ⟨ctxNT K a EH envM tblM H, ⟨EH, envM, tblM, H, rfl, hpE8.trans h1, hp8'.trans h2, h3, h5⟩, h4⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu tiParams _ rfl hlk)
      (ti_spec Q oQ hQl Q.length 0 _ s8 (by omega) (by omega) hok8 hti8 hg8 hF8 hL8 hqQ8 htab))
    (fun a w s10 C10 ⟨EH, envM, tblM, H, eC, h1, h2, h3, h4, h5, h6⟩ => ?_)
  subst eC
  exact specR_returnI _ 0 rfl (fun t' ht => ⟨EH, envM, tblM, H, h1, h2, h3, sr_of_eq ht.sr rfl rfl rfl rfl, h4, h5, h6⟩)

end

end ConPanqueque.T.Ind
