import ConPanqueque.T.Decl.DefnGates
import ConPanqueque.T.Ind.IndBlkRel
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# The string gates at an inductive block

con-ron's `strGateBefore` and `strGateAfter` at a block: when one of the block's constants is `String`, the UTF-8
certificates run before the block's check (`blockStringBefore`), and after the install the structure's table and
the string literal's flag are tested (`blockStringAfter`, a stop when they fail).
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.WC ConPanqueque.T.Decl.Gen
open ConPanqueque.V.Enc

set_option autoImplicit false

def bgO := ofString "bg_o"
def bgI := ofString "bg_i"
def bgN := ofString "bg_n"
def bgW := ofString "bg_w"
def bgP := ofString "bg_p"
def bgX := ofString "bg_x"
def bgS := ofString "bg_s"
def bgH := ofString "bg_h"
def fBhn := ofString "blockHasString"
def fBgb := ofString "blockStringBefore"
def fBga := ofString "blockStringAfter"
def bhnParams : List MlS := [bgO, bgI, bgN]
def bgbParams : List MlS := [bgO, bgN, bgW]
def bgLocals : List MlS := [bgP, bgX, bgS]

/-- Is `String` the name of one of the block's constants from `bgI` on? -/
def bhnBody (C : Ctx) : ProgHOL 64 := prologue bgLocals <|
  .ite (.cmp .lower (vv bgI) (vv bgN))
    (.seq (.assign .local bgP (.load .one (.op .add [vv bgO, .op .add [.panop .mul [vv bgI, .const 8], .const 8]]))) <|
     .seq (.assign .local bgX (.load .one (.op .add [vv bgP, .const 8]))) <|
     .seq (.assign .local bgS (.load .one (.const (ecell C (C.PO + PIN_STRING))))) <|
     .ite (.cmp .equal (vv bgX) (vv bgS)) (.return (.const 1)) <|
     callX bgX fBhn [vv bgO, .op .add [vv bgI, .const 1], vv bgN] (.return (vv bgX)))
    (.return (.const 0))

/-- The gate before the block's check; answers whether the block stores `String`. -/
def bgbBody : ProgHOL 64 := prologue bgLocals <|
  callX bgX fBhn [vv bgO, .const 0, vv bgN] <|
  .ite (vv bgX) (callX bgS fScp [vv bgW] (.return (.const 1))) (.return (.const 0))

/-- The gate after the block's install, at `blockStringBefore`'s answer. -/
def bgaBody : ProgHOL 64 := prologue bgLocals <|
  .ite (vv bgH)
    (callX bgX Str.fStrTbl [] <| orStop bgX <|
     .seq (.assign .local bgS (.var .global gLit)) <|
     .ite (.cmp .equal (.op .and [vv bgS, .const 2]) (.const 2)) (.return (.const 0)) hang)
    (.return (.const 0))

/-- The block gates' code. -/
structure BgCodes (mode : ConLeche.CheckMode) (C : Ctx) : Prop where
  w : GwCodes mode C
  bhn : C.code.lookup fBhn = some (bhnParams.map (fun p => (p, ShapeHOL.one)), bhnBody C, .one)
  bgb : C.code.lookup fBgb = some (bgbParams.map (fun p => (p, ShapeHOL.one)), bgbBody, .one)
  bga : C.code.lookup fBga = some ([bgH].map (fun p => (p, ShapeHOL.one)), bgaBody, .one)

theorem bgCodes_new {mode : ConLeche.CheckMode} {C : Ctx} (h : BgCodes mode C) {fe : IFEnv}
    (hb : fe.base.lits = C.fe.base.lits) (EH : List (BitVec 64)) (envM tblM : Std.HashMap NIdx (BitVec 64))
    (H : List (BitVec 64)) : BgCodes mode (ctxNewT C fe EH envM tblM H) :=
  ⟨gwCodes_new h.w hb EH envM tblM H, h.bhn, h.bgb, h.bga⟩

theorem bgCodes_newS {mode : ConLeche.CheckMode} {C : Ctx} (h : BgCodes mode C) {fe : IFEnv}
    (hb : fe.base.lits = C.fe.base.lits) (St : EStore) (EH : List (BitVec 64)) (envM tblM : Std.HashMap NIdx (BitVec 64))
    (H : List (BitVec 64)) : BgCodes mode (ctxNewS C St fe EH envM tblM H) :=
  ⟨gwCodes_newS h.w hb St EH envM tblM H, h.bhn, h.bgb, h.bga⟩

/-- Does the block store `String`? -/
def hasStr (C : Ctx) (block : List IConstantInfo) : Bool := blockHasName block C.pins.names[PIN_STRING]!

theorem declStores_ind {C : Ctx} (hok : CtxOK C) {s : AState} (hp : s.pins = C.pins) (block : List IConstantInfo) (nP : Nat) :
    declStoresString (.indDecl block nP) s = .ok (hasStr C block, s) := by
  unfold declStoresString
  exact (pinAt_step hok hp PIN_STRING (by decide) _).trans rfl

section
variable {σ : Type}

macro "bgv" : tactic => `(tactic| (
  simp +decide [sev, Env.get, bhnParams, bgbParams, ctxEnv] <;> try rfl))

theorem bg_len {C : Ctx} (hok : CtxOK C) {H : List (BitVec 64)} (hH : H.length ≤ C.HN) {o : Nat}
    {xs : List (BitVec 64)} (hb : BlkAt H o xs) : xs.length < 2 ^ 61 := by
  have hlay := hok.heapLay
  have h := blkAt_len hb
  omega

/-- **`blockHasName`** at the pinned `String`, from position `i` on. -/
theorem bhn_spec {mode : ConLeche.CheckMode} (C : Ctx) (hok : CtxOK C) (hc : BgCodes mode C) (blk : List IConstantInfo)
    (ob : Nat) (hblk : Ind.IndBlk C C.H ob blk) :
    ∀ f i (H : List (BitVec 64)) (s : AState), blk.length - i = f → i ≤ blk.length → C.H <+: H →
      SpecR (σ := σ) (Pre (ctxH C H) s (bhnParams.zip [cellA C ob, BitVec.ofNat 64 i, BitVec.ofNat 64 blk.length]))
        (bhnBody C) s (pure (hasStr C (blk.drop i))) (PostB (ctxH C H)) := by
  obtain ⟨os, hosl, hosb, hosr, -⟩ := hblk
  intro f
  induction f with
  | zero =>
    intro i H s hf hi hpH
    have hil : i = blk.length := by omega
    subst hil
    refine specR_prologue (postB_locals _) (Knot.params_none _ _ bhnParams _ (by decide) (by decide)) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hbl := bg_len (ctxOK_H hok H) hHN (blkAt_mono hosb hpH)
    simp only [List.length_map] at hbl
    have hlw := nd_lt_iff blk.length blk.length (by omega) (by omega)
    refine specR_ifI _ 0 (by
        simp +decide [sev, Env.get, bhnParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_length]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro i H s hf hi hpH
    have hil : i < blk.length := by omega
    refine specR_prologue (postB_locals _) (Knot.params_none _ _ bhnParams _ (by decide) (by decide)) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hosbH := blkAt_mono hosb hpH
    have hbl := bg_len (ctxOK_H hok H) hHN hosbH
    simp only [List.length_map] at hbl
    have hlw := nd_lt_iff i blk.length (by omega) (by omega)
    refine specR_ifI _ 1 (by
        simp +decide [sev, Env.get, bhnParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hil])
      (fun _ => ?_) (fun h => absurd h (by decide))
    have hio : i < os.length := by omega
    have h1 := hosbH.2 i (by simpa using hio)
    simp only [List.getElem_map] at h1
    refine UD.specR_heapLoadI' (C := ctxH C H) bgP _ (ob + 1 + i) _ h1 (by decide)
      (by simp +decide [sev, Env.get, bhnParams, ctxEnv]; exact cellA_idx C ob i) ?_
    have hnm : H[os[i] + 1]? = some (Enc.idxW blk[i].name) := by
      have e : blk[i].name = blk[i].toConstantVal.name := by cases blk[i] <;> rfl
      rw [e]; exact get_prefix (hosr i hil hio).1.1 hpH
    refine UD.specR_heapLoadI' (C := ctxH C H) bgX _ (os[i] + 1) _ hnm (by decide)
      (by simp +decide [sev, Env.get]; exact cellA_add8 C os[i]) ?_
    refine specR_envLoadI bgS _ (C.PO + PIN_STRING) _ (by decide) rfl (name_cell (ctxOK_H hok H) PIN_STRING (by decide)) ?_
    rw [List.drop_eq_getElem_cons hil]
    refine Str.specR_boolI _ (blk[i].name == C.pins.names[PIN_STRING]!) (Str.sev_eqB (v1 := Enc.idxW blk[i].name)
      (v2 := Enc.idxW C.pins.names[PIN_STRING]!) (by bgv) (by bgv) (Str.idx_eqB _ _)) (fun he => ?_) (fun he => ?_)
    · have e : hasStr C (blk[i] :: blk.drop (i + 1)) = true := by simp only [hasStr, blockHasName, he, ite_true]
      rw [e]
      exact specR_returnI _ 1 rfl (fun t ht => ⟨H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    · have e : hasStr C (blk[i] :: blk.drop (i + 1)) = hasStr C (blk.drop (i + 1)) := by
        simp only [hasStr, blockHasName, he, Bool.false_eq_true, ite_false]
      rw [e]
      exact specR_tailB (C := C) (H0 := H) (H := H) (List.prefix_refl _)
        (fn_of bhnParams _ hc.bhn (by decide) rfl (fun s => ih (i + 1) H s (by omega) (by omega) hpH)) bgX _ (by decide)
        ⟨by bgv, by bgv; exact word_add1_eq i, by bgv, trivial⟩

/-- **`strGateBefore`** at a block. The answer's word says whether the block stores `String`. -/
theorem bgb_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) {mode : ConLeche.CheckMode} (C : Ctx) (hok : CtxOK C)
    (hc : BgCodes mode C) (hs : C.side = false) (blk : List IConstantInfo) (nP ob : Nat) (hblk : Ind.IndBlk C C.H ob blk)
    (pins : List INatOpPinSet) (w : BitVec 64) (H : List (BitVec 64)) (hp : C.H <+: H) (hS : w = 0 ∨ SetsRep C.HB H w pins)
    (s : AState) :
    SpecR (σ := σ) (Pre (ctxH C H) s (bgbParams.zip [cellA C ob, BitVec.ofNat 64 blk.length, w])) bgbBody s
      (strGateBefore mode pins C.fe (.indDecl blk nP))
      (fun _ wr s' st => wr = boolW (hasStr C blk) ∧ PostU (ctxH C H) () wr s' st) := by
  refine specR_prologue (fun a w' s' st L ⟨h1, h2⟩ => ⟨h1, postU_locals _ a w' s' st L h2⟩)
    (Knot.params_none _ _ bgbParams _ (by decide) (by decide)) ?_
  refine specR_atEntry fun t0 ht0 => ?_
  unfold strGateBefore
  refine specR_runBind (declStores_ind hok ht0.sr.pins blk nP) ?_
  refine specR_callPure (C := ctxH C H) bgX fBhn bhnParams [vv bgO, .const 0, vv bgN] (bhnBody C)
    [cellA C ob, BitVec.ofNat 64 0, BitVec.ofNat 64 blk.length] (hasStr C (blk.drop 0)) (by decide) rfl (by decide) hc.bhn
    ⟨by bgv, rfl, by bgv, trivial⟩ (PostB (ctxH C H)) (fun b w _ _ => w = boolW b)
    (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu bhnParams _ rfl hlk)
      (bhn_spec C hok hc blk ob hblk _ 0 H s rfl (Nat.zero_le _) hp)) (fun wb H1 hp1 hb => ?_)
  rw [show hasStr C (blk.drop 0) = hasStr C blk by rw [List.drop_zero]] at hb
  subst hb
  refine Str.specR_boolI _ (hasStr C blk) ((sev_vv _ _).trans get_cons_eq) (fun he => ?_) (fun he => ?_)
  swap
  · rw [he]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨rfl, H1, hp1, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  rw [he]
  simp only [ite_true]
  refine specR_congr (m' := checkStrCertPin mode pins C.fe >>= fun u => pure u) (by simp) ?_
  obtain ⟨ps, B, h1, h2, h3, h4⟩ := scp_fn (σ := σ) ra hok (gateFns_of ra hok hc.w hs) hc.w.by_.g pins w H1 (hp.trans hp1)
    (hS.imp id (setsRep_mono hp1 pins w))
  refine specR_fnQ (C := ctxH C H1) (Q := fun _ _ _ => True) ⟨ps, B, h1, h2, h3, fun s u hu hlk =>
    specR_mono (h4 s u hu hlk) (fun _ h => h) (fun _ _ _ _ ⟨H', h1, h2⟩ => ⟨H', h1, trivial, h2⟩)⟩ bgS _ (by decide)
    ⟨by bgv, trivial⟩ (fun _ _ s' H' hp' _ => ?_)
  exact specR_returnI _ 1 rfl (fun t ht => ⟨rfl, H', List.IsPrefix.trans hp1 hp', sr_of_eq ht.sr rfl rfl rfl rfl⟩)

/-- **`strGateAfter`** at a block, in the context the install left. -/
theorem bga_spec {mode : ConLeche.CheckMode} (C : Ctx) (hok : CtxOK C) (hc : BgCodes mode C) (blk : List IConstantInfo)
    (nP : Nat) (s : AState) :
    SpecR (σ := σ) (Pre C s ([bgH].zip [boolW (hasStr C blk)])) bgaBody s (strGateAfter C.fe (.indDecl blk nP)) (PostU C) := by
  refine specR_prologue (postU_locals _) (Knot.params_none _ _ [bgH] _ (by decide) (by decide)) ?_
  refine specR_atEntry fun t0 ht0 => ?_
  unfold strGateAfter
  refine specR_runBind (declStores_ind hok ht0.sr.pins blk nP) ?_
  refine Str.specR_boolI _ (hasStr C blk) (by bgv) (fun he => ?_) (fun he => ?_)
  swap
  · rw [he]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨C.H, List.prefix_refl _, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  rw [he]
  simp only [ite_true, strGateOk, bind_assoc, pure_bind]
  refine specR_fnB (C := C) (fn_of [] _ hc.w.by_.g.tow.p.st (by decide) rfl (fun s => Str.st_spec C hok hc.w.by_.g.tow.p s))
    bgX _ (by decide) trivial (fun b s1 H1 hp1 => ?_)
  cases b
  · exact specR_ifZ bgX get_cons_eq specR_hangI
  refine specR_ifNZ bgX (w := 1) get_cons_eq (by decide) ?_
  refine specR_gLitI bgS (by decide) ?_
  refine Str.specR_boolI _ C.fe.strLit (Str.sev_eqB (v1 := litW C.fe &&& 2) (v2 := 2) (by bgv) rfl (Str.litW_strLit C.fe).symm)
    (fun hb => ?_) (fun _ => specR_hangI)
  rw [hb]
  exact specR_returnI _ 0 rfl (fun t ht => ⟨H1, hp1, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Decl
