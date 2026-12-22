import ConPanqueque.T.Decl.Fold
import ConPanqueque.Bridge.PoolFold
import ConPanqueque.Front.Top
import Flapjack.Pancake.Semantics.PanProps.EvalInvariant
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# The pool's job loop

A worker walks the records in stream order (`ConPanqueque/Bridge/PoolFold.lean`): at each position it asks
the C side (FFI `claim`) whether the position is its own; its own positions get the fold's bracketed step, a
value record claimed by another worker is installed (`installStep`: the front door `checkConstantVal`, the
value's guards, the constant pushed), any other record is checked.  This file is the install.
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.WC
open ConPanqueque.V.Enc

def isQ := ofString "is_q"
def isT := ofString "is_t"
def isV := ofString "is_v"
def isH := ofString "is_h"
def isX := ofString "is_x"
def fIns := ofString "installStep"
def isParams : List MlS := [isQ]
def isLocals : List MlS := [isT, isV, isH, isX, lJ0]

/-- The record's constant value block, one word after its tag. -/
def isQ8 : ExpHOL 64 := .op .add [vv isQ, .const 8]

/-- **Install a value record** whose pointer is `isQ`: the caches flushed, then by kind the front door, a
definition's value guards, the install and the literal flags. -/
def insBody (C : Ctx) : ProgHOL 64 := prologue isLocals
  (.seq (.assign .local isT (.load .one (vv isQ)))
  (flushCode C (flushRegions true)
  (.seq (.assign .local isV (.load .one (.op .add [vv isQ, .const 32])))
  (.ite (.cmp .equal (vv isT) (.const 1))
    (.seq (.assign .local isH (.load .one (.op .add [vv isQ, .const 40])))
    (callR isX fCcv [isQ8, .const 1, .const 0, .const 0]
    (callR isX fVg [isQ8, vv isV]
    (callR isX fInst [.const 1, isQ8, vv isV, vv isH]
    (callR isX fFlags [] (.return (.const 0)))))))
  (.ite (.cmp .equal (vv isT) (.const 2))
    (callR isX fCcv [isQ8, .const 0, .const 0, .const 0]
    (callR isX fInst [.const 2, isQ8, vv isV, .const 0]
    (callR isX fFlags [] (.return (.const 0)))))
  (.ite (.cmp .equal (vv isT) (.const 3))
    (callR isX fCcv [isQ8, .const 0, .const 1, .const 0]
    (callR isX fInst [.const 0, isQ8, vv isV, .const 0]
    (callR isX fFlags [] (.return (.const 0)))))
    rejectP))))))

section
variable {σ : Type}

theorem is_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ isLocals → (ctxEnv C ++ isParams.zip vals).get x = none :=
  Knot.params_none C isLocals isParams vals (by decide) (by decide)

/-- The install's tail after the front door (and the guards): the constant installed, the literal flags. -/
theorem ins_tail (mode : ConLeche.CheckMode) (C : Ctx) (hok : CtxOK C) (hc : DeclCodes mode C)
    (hg : TblGate C.fe) (hF : FlagsOK C.fe) (hL : LitsPinned C.fe C.pins)
    (ci : IConstantInfo) (q o : Nat)
    (hn : C.H[q]? = some (Enc.idxW ci.name)) (hl : C.H[q + 1]? = some (cellA C o))
    (ht : C.H[q + 2]? = some (Enc.idxW ci.toConstantVal.type)) (hb : BlkAt C.H o (ci.toConstantVal.levelParams.map Enc.idxW))
    (hlen : ci.toConstantVal.levelParams.length < 2 ^ 59)
    (tW vW hW : BitVec 64) (hcie : ∀ EH ox b, Lay6 C EH ox b tW vW hW ci → CIE C.EB EH ox ci)
    (hnew : C.fe.find? ci.name = none) (s : AState) (hden : NewDen ci s.store)
    (hrec : ∀ cv mI rP isK rules, ci ≠ .recInfo cv mI rP isK rules)
    (Γ : Env) (hE : ExpHOL 64)
    (hes : EvAll (fun e v => sev Γ e = some v) [.const tW, isQ8, vv isV, hE] [tW, cellA C q, vW, hW]) :
    SpecR (σ := σ) (Inv C s Γ [] (ctxLocals ++ isLocals))
      (callR isX fInst [.const tW, isQ8, vv isV, hE] (callR isX fFlags [] (.return (.const 0)))) s
      (pure (C.fe.push ci)) (PostStep C) := by
  refine specR_congr (m' := (pure (C.fe.push ci) : AM IFEnv) >>= fun fe₂ => (pure () : AM Unit) >>= fun _ => pure fe₂)
    (by simp) ?_
  refine specR_callNC (C := C) (D := ctxLocals ++ isLocals) isX fInst inParams
    [.const tW, isQ8, vv isV, hE] (instBody C) [tW, cellA C q, vW, hW] (by decide) rfl (by decide) hc.inst hes
    (fun a w s' st => (pure (C.fe.push ci) : AM IFEnv) s = .ok (a, s') ∧ PostInst C ci a w s' st)
    (fun a w s' C' => s' = s ∧ a = C.fe.push ci ∧ ∃ EH ox, C' = ctxIns C
        ((C.fe.push ci).setFlags C.fe.natLit C.fe.strLit) EH
        (C.envM.insert ci.name (ecell C ox)) ∧ C.EH <+: EH ∧ CIE C.EB EH ox ci)
    (fun a w s' st ⟨hrun, ⟨EH, ox, hpE, hcie, hsr⟩⟩ => by
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
      exact ⟨_, ⟨hrun.2.symm, hrun.1.symm, EH, ox, rfl, hpE, hcie⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu inParams _ rfl hlk)
      (specR_run (inst_spec C hok hc.cp hc.k.s hc.k.i s ci q o hn hl ht hb (by omega)
        tW vW hW hcie hg hnew hden hrec)))
    (fun a w s3 C3 ⟨hs3, ha, EH, ox, eC, hpE, hcie⟩ => ?_)
  subst eC hs3 ha
  set CI := ctxIns C ((C.fe.push ci).setFlags C.fe.natLit C.fe.strLit) EH (C.envM.insert ci.name (ecell C ox))
    with hCI
  have hokI : CtxOK CI := ctxOK_ins hok hpE hcie (pushOld_find C.fe ci) (pushOld_findTable hg ci hnew)
  have hfP : ∀ n, (C.fe.push ci).find? n = CI.fe.find? n := fun n => (IFEnv.setFlags_find? _ _ _ n).symm
  have htP : ∀ n, (C.fe.push ci).findTable? n = CI.fe.findTable? n := fun n => by
    show _ = ((C.fe.push ci).setFlags C.fe.natLit C.fe.strLit).findTable? n
    unfold IFEnv.findTable?; rw [IFEnv.setFlags_find?, IFEnv.setFlags_rawTable?]
  obtain ⟨hfn, hfs⟩ := push_flags_found (C := C) hF hL ci ox EH
  refine specR_callNC (C := CI) (D := ctxLocals ++ isLocals) isX fFlags [] [] flBody [] (by decide) rfl (by decide)
    hc.flags trivial (fun a w s' st => PostFl CI (C.fe.push ci) a w s' st ∧ s' = s3)
    (fun _ w s' C' => s' = s3 ∧ ∃ H5, C' = ctxFe (ctxH CI H5) (C.fe.push ci) ∧ CI.H <+: H5)
    (fun a w s' st ⟨⟨H5, hp5, hsr⟩, hs'⟩ => ⟨_, ⟨hs', H5, rfl, hp5⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [] _ rfl hlk)
      (specR_pureState (fl_spec CI hokI hc.natF hc.strF hc.k.g hc.k.p s3 hfP htP hfn hfs)))
    (fun _ w s5 C5 ⟨hs5, H5, eC, hp5⟩ => ?_)
  subst eC hs5
  have hokF : CtxOK (ctxFe (ctxH CI H5) (C.fe.push ci)) :=
    ctxOK_fe (ctxOK_H hokI H5) (fun n => hfP n) (fun n => htP n)
  exact specR_returnI _ 0 rfl (fun t ht => ⟨EH, C.envM.insert ci.name (ecell C ox), C.tblM, H5, hpE,
    hp5, hokF, sr_of_eq ht.sr rfl rfl rfl rfl, hg.push ci, hF.push ci,
    by unfold LitsPinned; rw [IFEnv.push_base]; exact hL⟩)

theorem postStep_ctxH {C : Ctx} {H : List (BitVec 64)} (hp : C.H <+: H) {a : IFEnv} {w : BitVec 64} {s' : AState}
    {st : PState σ} (h : PostStep (ctxH C H) a w s' st) : PostStep C a w s' st := by
  obtain ⟨EH, envM, tblM, H', h1, h2, h3, h4, h5⟩ := h
  exact ⟨EH, envM, tblM, H', h1, hp.trans h2, h3, h4, h5⟩

theorem instPrep_flush (s : AState) : ConPanqueque.Bridge.instPrep s = .ok ((), flushedS true s) :=
  stepFlush_run s

/-- **The install** of a value record (`installValue`): the flush, the front door, a definition's value guards,
the constant installed and the literal flags. -/
theorem ins_spec (C : Ctx) (hok : CtxOK C) (hc : DeclCodes .verified C) (ra : ConPanqueque.Hash.RuntimeAssumptions)
    (hs : C.side = false) (hpl : C.saved = none) (hg : TblGate C.fe) (hF : FlagsOK C.fe) (hL : LitsPinned C.fe C.pins)
    (o : Nat) (d : IDeclaration) (hrec : RecOK C o d) (hi : ConPanqueque.Bridge.isInst d = true) (s : AState) :
    SpecR (σ := σ) (Pre C s (isParams.zip [cellA C o])) (insBody C) s (ConPanqueque.Bridge.installValue C.fe d)
      (PostStep C) := by
  refine specR_prologue (postStep_locals C) (is_none C _) ?_
  refine UD.specR_heapLoadI' (C := C) isT _ o _ (recOK_tag hrec) (by decide)
    (by simp +decide [Env.get, isParams, ctxEnv]) ?_
  unfold ConPanqueque.Bridge.installValue
  refine specR_flushTopI hok hpl true _ (instPrep_flush s) (by decide) ?_
  generalize hs1 : flushedS true s = s1
  have hx1 : s1.store = s.store := by rw [← hs1]; rfl
  cases d with
  | defnDecl cv v hint =>
    obtain ⟨h1, ⟨ol, ks, hn, hl, ht, hb, hlen, hkl, hks, htyD⟩, hv, hh, hhint, hvD⟩ := hrec
    refine UD.specR_heapLoadI' (C := C) isV _ (o + 4) _ hv (by decide)
      (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, isParams, ctxEnv]
          exact cellA_add_ofNat C o 4) ?_
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, tagOf,
      Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
    refine UD.specR_heapLoadI' (C := C) isH _ (o + 5) _ hh (by decide)
      (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, isParams, ctxEnv]
          exact cellA_add_ofNat C o 5) ?_
    simp only [ConPanqueque.Bridge.installCore]
    refine specR_callNIH (C := C) isX fCcv ccvParams [isQ8, .const 1, .const 0, .const 0] (ccvBody C)
      [cellA C (o + 1), boolW true, boolW false, boolW false] (by decide) rfl (by decide) hc.ccv
      ⟨(by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, isParams, ctxEnv, isQ8]
           exact cellA_add8 C o), rfl, rfl, rfl, trivial⟩
      (fun a w s' st => checkConstantVal .verified C.fe cv true false false s1 = .ok (a, s') ∧ PostU C a w s' st)
      (fun a w s' H' => checkConstantVal .verified C.fe cv true false false s1 = .ok (a, s'))
      (fun a w s' st ⟨hrun, H', hp', hsr⟩ => ⟨H', hp', hrun, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ccvParams _ rfl hlk)
        (specR_run (ccv_full .verified C hok hc.k.g hc.k.p hc.pim hc.non ra hs hc.k hc.ac hc.lso hc.lsoc hc.ndh hc.ndg hc.lbb
          hc.cB hc.bvb hc.hf hc.cF hc.fvb hc.atc hc.al hc.crff hc.crf hc.ens C.fe rfl cv true false false (o + 1) ol
          hn hl ht hb (by omega) ks hkl hks s1)))
      (fun _ w s2 H1 hp1 hrun1 => ?_)
    have hnew := ccv_fresh hrun1
    have hok1 := ctxOK_H hok H1
    refine specR_callNIH (C := ctxH C H1) isX fVg vgParams [isQ8, vv isV] vgBody [cellA C (o + 1), Enc.idxW v]
      (by decide) rfl (by decide) hc.vg
      ⟨(by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, isParams, ctxEnv, isQ8]
           exact cellA_add8 C o),
        (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem]), trivial⟩
      (fun a w s' st => valueGuards C.fe cv v s2 = .ok (a, s') ∧ PostU (ctxH C H1) a w s' st)
      (fun a w s' H' => valueGuards C.fe cv v s2 = .ok (a, s'))
      (fun a w s' st ⟨hrun, H', hp', hsr⟩ => ⟨H', hp', hrun, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu vgParams _ rfl hlk)
        (specR_run (vg_spec (ctxH C H1) hok1 hc.lbb (by ctx_tr hc.cB) hc.bvb hc.hf (by ctx_tr hc.cF) hc.fvb hc.atc
          (by ctx_tr hc.al) hc.crff (by ctx_tr hc.crf) C.fe rfl cv v (o + 1) ol (get_prefix hl hp1) (blkAt_mono hb hp1)
          (by omega) ks hkl hks s2)))
      (fun _ w s3 H2 hp2 hrun2 => ?_)
    have hp12 : C.H <+: H2 := hp1.trans hp2
    refine specR_atEntry fun t3 ht3 => ?_
    have hden : NewDen (.defnInfo cv v hint) s3.store := by
      refine ⟨fun n hn' => ?_, denoteE_isSome_ext ht3.sr.floor htyD, by show cv.levelParams.length + 1 < 2 ^ 60; omega,
        fun cv' v' h' e => by cases e; exact denoteE_isSome_ext ht3.sr.floor hvD, fun _ _ e => by cases e⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn'
      exact Option.isSome_iff_exists.mpr ⟨_, denoteN_ext (hks j hj) ht3.sr.floor⟩
    refine specR_mono (ins_tail (σ := σ) .verified (ctxH C H2) (ctxOK_H hok H2) (by ctx_tr hc) hg hF hL
      (.defnInfo cv v hint) (o + 1) ol (get_prefix hn hp12) (get_prefix hl hp12) (get_prefix ht hp12)
      (blkAt_mono hb hp12) hlen 1 (Enc.idxW v) (BitVec.ofNat 64 (hintN hint)) (fun EH ox b h => cie_defn hhint h)
      hnew s3 hden (fun _ _ _ _ _ e => by cases e) _ (vv isH)
      ⟨rfl, by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, isParams, ctxEnv, isQ8]
               exact cellA_add8 C o,
        by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem],
        by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem], trivial⟩)
      (fun t ht => ht) (fun a w s' st h => postStep_ctxH hp12 h)
  | thmDecl cv v =>
    obtain ⟨h1, ⟨ol, ks, hn, hl, ht, hb, hlen, hkl, hks, htyD⟩, hv⟩ := hrec
    refine UD.specR_heapLoadI' (C := C) isV _ (o + 4) _ hv (by decide)
      (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, isParams, ctxEnv]
          exact cellA_add_ofNat C o 4) ?_
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, tagOf,
      Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, tagOf,
      Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
    simp only [ConPanqueque.Bridge.installCore]
    refine specR_callNIH (C := C) isX fCcv ccvParams [isQ8, .const 0, .const 0, .const 0] (ccvBody C)
      [cellA C (o + 1), boolW false, boolW false, boolW false] (by decide) rfl (by decide) hc.ccv
      ⟨(by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, isParams, ctxEnv, isQ8]
           exact cellA_add8 C o), rfl, rfl, rfl, trivial⟩
      (fun a w s' st => checkConstantVal .verified C.fe cv false false false s1 = .ok (a, s') ∧ PostU C a w s' st)
      (fun a w s' H' => checkConstantVal .verified C.fe cv false false false s1 = .ok (a, s'))
      (fun a w s' st ⟨hrun, H', hp', hsr⟩ => ⟨H', hp', hrun, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ccvParams _ rfl hlk)
        (specR_run (ccv_full .verified C hok hc.k.g hc.k.p hc.pim hc.non ra hs hc.k hc.ac hc.lso hc.lsoc hc.ndh hc.ndg hc.lbb
          hc.cB hc.bvb hc.hf hc.cF hc.fvb hc.atc hc.al hc.crff hc.crf hc.ens C.fe rfl cv false false false (o + 1) ol
          hn hl ht hb (by omega) ks hkl hks s1)))
      (fun _ w s3 H2 hp12 hrun1 => ?_)
    have hnew := ccv_fresh hrun1
    refine specR_atEntry fun t3 ht3 => ?_
    have hden : NewDen (.thmInfo cv) s3.store := by
      refine ⟨fun n hn' => ?_, denoteE_isSome_ext ht3.sr.floor htyD, by show cv.levelParams.length + 1 < 2 ^ 60; omega,
        fun cv' v' h' e => (by cases e), fun _ _ e => (by cases e)⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn'
      exact Option.isSome_iff_exists.mpr ⟨_, denoteN_ext (hks j hj) ht3.sr.floor⟩
    refine specR_mono (ins_tail (σ := σ) .verified (ctxH C H2) (ctxOK_H hok H2) (by ctx_tr hc) hg hF hL
      (.thmInfo cv) (o + 1) ol (get_prefix hn hp12) (get_prefix hl hp12) (get_prefix ht hp12)
      (blkAt_mono hb hp12) hlen 2 (Enc.idxW v) 0 (fun EH ox b h => cie_thm h)
      hnew s3 hden (fun _ _ _ _ _ e => by cases e) _ (.const 0)
      ⟨rfl, by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, isParams, ctxEnv, isQ8]
               exact cellA_add8 C o,
        by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem], rfl, trivial⟩)
      (fun t ht => ht) (fun a w s' st h => postStep_ctxH hp12 h)
  | opaqueDecl cv v =>
    obtain ⟨h1, ⟨ol, ks, hn, hl, ht, hb, hlen, hkl, hks, htyD⟩, hv⟩ := hrec
    refine UD.specR_heapLoadI' (C := C) isV _ (o + 4) _ hv (by decide)
      (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, isParams, ctxEnv]
          exact cellA_add_ofNat C o 4) ?_
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, tagOf,
      Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, tagOf,
      Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, tagOf,
      Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
    simp only [ConPanqueque.Bridge.installCore]
    refine specR_callNIH (C := C) isX fCcv ccvParams [isQ8, .const 0, .const 1, .const 0] (ccvBody C)
      [cellA C (o + 1), boolW false, boolW true, boolW false] (by decide) rfl (by decide) hc.ccv
      ⟨(by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, isParams, ctxEnv, isQ8]
           exact cellA_add8 C o), rfl, rfl, rfl, trivial⟩
      (fun a w s' st => checkConstantVal .verified C.fe cv false true false s1 = .ok (a, s') ∧ PostU C a w s' st)
      (fun a w s' H' => checkConstantVal .verified C.fe cv false true false s1 = .ok (a, s'))
      (fun a w s' st ⟨hrun, H', hp', hsr⟩ => ⟨H', hp', hrun, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ccvParams _ rfl hlk)
        (specR_run (ccv_full .verified C hok hc.k.g hc.k.p hc.pim hc.non ra hs hc.k hc.ac hc.lso hc.lsoc hc.ndh hc.ndg hc.lbb
          hc.cB hc.bvb hc.hf hc.cF hc.fvb hc.atc hc.al hc.crff hc.crf hc.ens C.fe rfl cv false true false (o + 1) ol
          hn hl ht hb (by omega) ks hkl hks s1)))
      (fun _ w s3 H2 hp12 hrun1 => ?_)
    have hnew := ccv_fresh hrun1
    refine specR_atEntry fun t3 ht3 => ?_
    have hden : NewDen (.axiomInfo cv) s3.store := by
      refine ⟨fun n hn' => ?_, denoteE_isSome_ext ht3.sr.floor htyD, by show cv.levelParams.length + 1 < 2 ^ 60; omega,
        fun cv' v' h' e => (by cases e), fun _ _ e => (by cases e)⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn'
      exact Option.isSome_iff_exists.mpr ⟨_, denoteN_ext (hks j hj) ht3.sr.floor⟩
    refine specR_mono (ins_tail (σ := σ) .verified (ctxH C H2) (ctxOK_H hok H2) (by ctx_tr hc) hg hF hL
      (.axiomInfo cv) (o + 1) ol (get_prefix hn hp12) (get_prefix hl hp12) (get_prefix ht hp12)
      (blkAt_mono hb hp12) hlen 0 (Enc.idxW v) 0 (fun EH ox b h => cie_axiom h)
      hnew s3 hden (fun _ _ _ _ _ e => by cases e) _ (.const 0)
      ⟨rfl, by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, isParams, ctxEnv, isQ8]
               exact cellA_add8 C o,
        by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem], rfl, trivial⟩)
      (fun t ht => ht) (fun a w s' st h => postStep_ctxH hp12 h)
  | axiomDecl _ => simp [ConPanqueque.Bridge.isInst] at hi
  | indDecl _ _ => simp [ConPanqueque.Bridge.isInst] at hi
  | quotDecl _ _ => simp [ConPanqueque.Bridge.isInst] at hi


/-! ## An FFI call that writes heap cells, at any byte order

The claim and spawn calls write their answer into fresh heap cells (`@f(0, 0, x, 8·L)`).  The byte order
(`t.be`) is not part of the invariant, so the written image is `writeHB … be`, and the continuation is
told the byte order of the state it runs in (it never changes); the verdict theorems fix it to
little-endian (`be = false`, where `writeHB` is the front end's `writeH`). -/

/-- `writeH` at a byte order. -/
def writeHB (H : List (BitVec 64)) (A0 : BitVec 64) (j0 : Nat) : Nat → List (BitVec 8) → Bool → List (BitVec 64)
  | _, [], _ => H
  | a, x :: xs, b =>
    let H1 := writeHB H A0 j0 (a + 1) xs b
    H1.set (j0 + a / 8) (panSetByteHOL (A0 + BitVec.ofNat 64 a) (BitVec.ofNat 64 x.toNat)
      (H1[j0 + a / 8]?.getD 0) b)

theorem writeHB_false (H : List (BitVec 64)) (A0 : BitVec 64) (j0 : Nat) :
    ∀ a xs, writeHB H A0 j0 a xs false = ConPanqueque.Front.writeH H A0 j0 a xs
  | _, [] => rfl
  | a, x :: xs => by simp only [writeHB, ConPanqueque.Front.writeH, writeHB_false H A0 j0 (a + 1) xs]

theorem writeHB_length (H : List (BitVec 64)) (A0 : BitVec 64) (j0 : Nat) (b : Bool) :
    ∀ a xs, (writeHB H A0 j0 a xs b).length = H.length
  | _, [] => rfl
  | a, x :: xs => by simp [writeHB, writeHB_length H A0 j0 b (a + 1) xs]

theorem writeHB_prefix (H : List (BitVec 64)) (A0 : BitVec 64) (j0 : Nat) (b : Bool) (P : List (BitVec 64))
    (hP : P <+: H) (hj : P.length ≤ j0) : ∀ a xs, P <+: writeHB H A0 j0 a xs b
  | _, [] => hP
  | a, x :: xs => by
    simp only [writeHB]
    exact prefix_set_ge (writeHB_prefix H A0 j0 b P hP hj (a + 1) xs) _ (by omega) _

/-- **A byte-array write into heap cells keeps the representation**, at any byte order. -/
theorem sr_writeB {C : Ctx} (hok : CtxOK C) {s : AState} (j0 : Nat) (hal : (cellA C j0).toNat % 8 = 0) (b : Bool) :
    ∀ (xs : List (BitVec 8)) (a : Nat) (t : PState σ) [inst : DecidablePred t.memaddrs], SR C s t →
      j0 + (a + xs.length + 7) / 8 ≤ C.H.length → (cellA C j0).toNat + a + xs.length < 2 ^ 64 →
      SR (ctxH C (writeHB C.H (cellA C j0) j0 a xs b)) s
        { t with memory := (@panWriteBytearrayWord8HOL 64 _ (cellA C j0 + BitVec.ofNat 64 a) xs t.memory t.memaddrs
            inst b) }
  | [], a, t, inst, h, _, _ => by
    simp only [writeHB, panWriteBytearrayWord8HOL]; rw [ConPanqueque.Front.ctxH_self]; exact h
  | x :: xs, a, t, inst, h, hr, hov => by
    have ih := sr_writeB hok j0 hal b xs (a + 1) t h (by simp at hr; omega) (by simp at hov; omega)
    let H1 := writeHB C.H (cellA C j0) j0 (a + 1) xs b
    let t1 : PState σ := { t with memory := (@panWriteBytearrayWord8HOL 64 _ (cellA C j0 + BitVec.ofNat 64 (a + 1)) xs
      t.memory t.memaddrs inst b) }
    have hj : j0 + a / 8 < H1.length := by
      simp only [H1, writeHB_length]; simp at hr; omega
    have hc := heap_cell (C := ctxH C H1) ih (j0 + a / 8) hj
    have hal' : panByteAlignHOL (cellA C j0 + BitVec.ofNat 64 a) = cellA C (j0 + a / 8) := by
      rw [ConPanqueque.Front.align_cell _ _ hal (by simp at hov; omega), ConPanqueque.Front.cellA_add]
    have hadd : cellA C j0 + BitVec.ofNat 64 a + 1 = cellA C j0 + BitVec.ofNat 64 (a + 1) := by
      rw [BitVec.add_assoc, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ConPanqueque.Scan.ofNat_add64]
    have hst := sr_heapStore (ConPanqueque.Front.ctxOK_ctxH hok) ih (j0 + a / 8) hj
      (panSetByteHOL (cellA C j0 + BitVec.ofNat 64 a) (BitVec.ofNat 64 x.toNat) (H1[j0 + a / 8]?.getD 0) b)
    have e : (@panWriteBytearrayWord8HOL 64 _ (cellA C j0 + BitVec.ofNat 64 a) (x :: xs) t.memory t.memaddrs inst b) =
        fun c => if c = cellA (ctxH C H1) (j0 + a / 8) then
          .word (panSetByteHOL (cellA C j0 + BitVec.ofNat 64 a) (BitVec.ofNat 64 x.toNat) (H1[j0 + a / 8]?.getD 0) b)
          else t1.memory c := by
      simp only [panWriteBytearrayWord8HOL, hadd]
      have hm : (@panWriteBytearrayWord8HOL 64 _ (cellA C j0 + BitVec.ofNat 64 (a + 1)) xs t.memory t.memaddrs inst b)
          (cellA C (j0 + a / 8)) = .word H1[j0 + a / 8] := hc.2
      have hd : t.memaddrs (cellA C (j0 + a / 8)) := hc.1
      simp only [panMemStoreByteWord8HOL, hal', hm, ite_eq_left hd, List.getElem?_eq_getElem hj, Option.getD_some]
      rfl
    rw [show ({ t with memory := (@panWriteBytearrayWord8HOL 64 _ (cellA C j0 + BitVec.ofNat 64 a) (x :: xs) t.memory
      t.memaddrs inst b) } : PState σ) = { t1 with memory := (fun c => if c = cellA (ctxH C H1) (j0 + a / 8) then
        .word (panSetByteHOL (cellA C j0 + BitVec.ofNat 64 a) (BitVec.ofNat 64 x.toNat) (H1[j0 + a / 8]?.getD 0) b)
        else t1.memory c) } by rw [e]]
    exact hst

/-- **An FFI call writing `8·L` bytes into heap cells `j0 …`** (`@f(0, 0, x, 8·L)`): either a stop, or the
oracle's bytes `nb` written (at the state's byte order `b`), the event recorded, and the continuation runs at
the written image. -/
theorem specR_ffiwI {α : Type} {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} {rest : ProgHOL 64}
    (C : Ctx) (hok : CtxOK C) (s : AState) (Γ : Env) (M : Mem) (D : List MlS) (j0 L : Nat) (f x : MlS)
    (hal : (cellA C j0).toNat % 8 = 0) (hcells : j0 + L ≤ C.H.length) (hov : (cellA C j0).toNat + 8 * L < 2 ^ 64)
    (hx : Γ.get x = some (cellA C j0)) (hf : f ≠ MlString.implode []) (hL : 8 * L < 2 ^ 64)
    (hk : ∀ (nb bs : List (BitVec 8)) (b : Bool), nb.length = 8 * L → bs.length = 8 * L →
      SpecR (fun u => Inv (ctxH C (writeHB C.H (cellA C j0) j0 0 nb b)) s Γ [] D u ∧
        (⟨.extCall f, [], bs.zip nb⟩ : HolIoEvent) ∈ u.ffi.ioEvents ∧ u.be = b) rest s m R) :
    SpecR (Inv C s Γ M D) (.seq (.extCall f (.const 0) (.const 0) (vv x) (.const (BitVec.ofNat 64 (8 * L))))
      rest) s m R := by
  refine specR_step (Q := fun t' => ∃ (nb bs : List (BitVec 8)) (b : Bool), nb.length = 8 * L ∧ bs.length = 8 * L ∧
    Inv (ctxH C (writeHB C.H (cellA C j0) j0 0 nb b)) s Γ [] D t' ∧
      (⟨.extCall f, [], bs.zip nb⟩ : HolIoEvent) ∈ t'.ffi.ioEvents ∧ t'.be = b) ?_
    (fun t ⟨nb, bs, b, hl, hbl, ht, hev, hb⟩ => hk nb bs b hl hbl t ⟨ht, hev, hb⟩)
  intro t ht
  rw [evaluateHOLFiniteState_extCall_source]
  have e1 : @evalHOLFinite 64 σ _ t (fun a => Classical.propDecidable (t.memaddrs a)) (.const 0) =
      some (.val (.word 0)) := by simp only [evalHOLFinite]; exact inv_ev ht rfl
  have e3 : @evalHOLFinite 64 σ _ t (fun a => Classical.propDecidable (t.memaddrs a)) (vv x) =
      some (.val (.word (cellA C j0))) := by simp only [evalHOLFinite]; exact inv_ev ht (by simpa [sev, vv] using hx)
  have e4 : @evalHOLFinite 64 σ _ t (fun a => Classical.propDecidable (t.memaddrs a)) (.const (BitVec.ofNat 64 (8 * L))) =
      some (.val (.word (BitVec.ofNat 64 (8 * L)))) := by simp only [evalHOLFinite]; exact inv_ev ht rfl
  rw [e1, e3, e4]
  simp only
  have hL' : (BitVec.ofNat 64 (8 * L)).toNat = 8 * L := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL]
  have hload : ∀ i, i < 8 * L → (@panMemLoadByteWord8HOL 64 _ t.memory t.memaddrs
      (fun a => Classical.propDecidable (t.memaddrs a)) t.be (cellA C j0 + BitVec.ofNat 64 i)).isSome := by
    intro i hi
    have hc := heap_cell ht.sr (j0 + i / 8) (by omega)
    have hal' : panByteAlignHOL (cellA C j0 + BitVec.ofNat 64 i) = cellA C (j0 + i / 8) := by
      rw [ConPanqueque.Front.align_cell _ _ hal (by omega), ConPanqueque.Front.cellA_add]
    unfold panMemLoadByteWord8HOL
    simp only [hal', hc.2]
    rw [ite_eq_left (by rw [hal']; exact hc.1)]; rfl
  obtain ⟨bs2, hbs2⟩ := Option.isSome_iff_exists.mp
    (ConPanqueque.Front.readBA_isSome _ (8 * L) (cellA C j0) hload)
  have hbl := ConPanqueque.Front.readBA_length _ _ _ _ hbs2
  have h0 : ∀ g, readBytearrayWordHOL (byteWidth := 8) (0 : BitVec 64) (BitVec.toNat (0 : BitVec 64)) g = some [] :=
    fun g => rfl
  rw [hL', hbs2, h0]
  simp only
  cases hffi : callFFIHOL t.ffi (.extCall f) [] bs2 with
  | final ev => simp only; exact Or.inl (Or.inr ⟨ev, rfl⟩)
  | ret ffi' nb =>
    simp only
    have hnl : nb.length = 8 * L := by rw [ConPanqueque.Front.callFFI_ret_length hffi, hbl]
    refine Or.inr ⟨trivial, nb, bs2, t.be, hnl, hbl, ⟨?_, fun y v hy => ht.env y v hy, fun _ _ h => absurd h (by simp),
      fun y hy => ht.decl y hy⟩, ?_, rfl⟩
    · have hw := sr_writeB (σ := σ) hok j0 hal t.be nb 0 t (inst := fun a => Classical.propDecidable (t.memaddrs a)) ht.sr
        (by omega) (by omega)
      rw [BitVec.add_zero] at hw
      exact sr_of_eq hw rfl rfl rfl rfl
    · show _ ∈ ffi'.ioEvents
      unfold callFFIHOL at hffi
      rw [ite_eq_right (by intro h; exact hf (HolFfiName.extCall.inj h))] at hffi
      split at hffi
      · split at hffi
        · simp only [HolFfiResult.ret.injEq] at hffi; rw [← hffi.1]; simp [hffi.2]
        · cases hffi
      · cases hffi


/-! ## Programs whose twin is chosen after an FFI answer

The job loop's twin step depends on the claim answer, which the program reads from the C side: a judgement
with the trivial twin `pure ()` and every fact about the twin's run in the answer relation `R` (which may
mention the run's states and the final Pancake state). -/

theorem eval_be' (p : ProgHOL 64) (t : PState σ) : (evaluateHOLFiniteState t p).2.be = t.be := by
  classical
  have hevalProps : PanPropsEvalStateFiniteExact.evaluateHOLFinitePair
      (PanPropsEvalStateFiniteExact.ofPanSemFinite t) p =
      ((evaluateHOLFiniteState t p).1, PanPropsEvalStateFiniteExact.ofPanSemFinite (evaluateHOLFiniteState t p).2) := by
    simpa [PanPropsEvalStateFiniteExact.evaluateHOLFinitePair] using
      congrArg (fun pair => (pair.1, PanPropsEvalStateFiniteExact.ofPanSemFinite pair.2))
        (rfl : evaluateHOLFiniteState t p = evaluateHOLFiniteState t p)
  have hinv := evaluateInvariantsHOLFinite p (PanPropsEvalStateFiniteExact.ofPanSemFinite t) _ _ hevalProps
  exact hinv.2.2.1

/-- A twin run, forgotten into the answer relation. -/
theorem specR_forget {α : Type} {P : PState σ → Prop} {c : ProgHOL 64} {s : AState} {m : AM α}
    {R : α → BitVec 64 → AState → PState σ → Prop} {R' : Unit → BitVec 64 → AState → PState σ → Prop}
    (h : SpecR P c s m R) (hR : ∀ a w s' st, m s = .ok (a, s') → R a w s' st → R' () w s st) :
    SpecR P c s (pure ()) R' := by
  intro t ht
  rcases h t ht with hs | ⟨w, hn, a, s', hm, hr⟩
  · exact Or.inl hs
  · exact Or.inr ⟨w, hn, (), s, rfl, hR a w s' _ hm hr⟩

/-- A fact about the Pancake state that every run keeps: an FFI event in the trace and the byte order. -/
def Keeps (Φ : PState σ → Prop) : Prop := ∀ (t : PState σ) (c : ProgHOL 64), Φ t → Φ (evaluateHOLFiniteState t c).2

theorem keeps_ev_be (e : HolIoEvent) (b : Bool) : Keeps (σ := σ) (fun t => e ∈ t.ffi.ioEvents ∧ t.be = b) := by
  intro t c ⟨he, hb⟩
  refine ⟨?_, by rw [eval_be']; exact hb⟩
  have hp := evaluateHOLFiniteState_ioEvents_mono c t (evaluateHOLFiniteState t c).1
    (evaluateHOLFiniteState t c).2 rfl
  exact hp.subset he

theorem keeps_and {Φ Ψ : PState σ → Prop} (h1 : Keeps Φ) (h2 : Keeps Ψ) : Keeps (fun t => Φ t ∧ Ψ t) :=
  fun t c ⟨a, b⟩ => ⟨h1 t c a, h2 t c b⟩

/-- A kept fact passes through any program into the answer relation. -/
theorem specR_keep {α : Type} {P : PState σ → Prop} {c : ProgHOL 64} {s : AState} {m : AM α}
    {R : α → BitVec 64 → AState → PState σ → Prop} {Φ : PState σ → Prop} (hΦ : Keeps Φ) (h : SpecR P c s m R) :
    SpecR (fun t => P t ∧ Φ t) c s m (fun a w s' st => R a w s' st ∧ Φ st) := by
  intro t ⟨ht, hf⟩
  rcases h t ht with hs | ⟨w, hn, a, s', hm, hr⟩
  · exact Or.inl hs
  · exact Or.inr ⟨w, hn, a, s', hm, hr, hΦ t c hf⟩

theorem specR_pre {α : Type} {P P' : PState σ → Prop} {c : ProgHOL 64} {s : AState} {m : AM α}
    {R : α → BitVec 64 → AState → PState σ → Prop} (h : SpecR P c s m R) (hP : ∀ t, P' t → P t) : SpecR P' c s m R :=
  specR_mono h hP (fun _ _ _ _ h => h)


def fClaim := ofString "claim"
def fPos := ofString "jobPos"
def jpC := ofString "jp_c"
def jpA := ofString "jp_a"
def jpB := ofString "jp_b"
def jpParams : List MlS := [foP, foI, foS]
def jpLocals : List MlS := [foQ, foR, foM, foT, lJ0, jpC, jpA, jpB]

theorem fClaim_ne : fClaim ≠ MlString.implode [] := by decide

/-- After a position's work: the heap back to the mark, the page release, the answer `0` (continue). -/
def jpTail : ProgHOL 64 :=
  .seq (.assign .global gHt (vv foM))
  (.seq (.extCall fRel (.const 0) (.const 0) (.const 0) (.const 0)) (.return (.const 0)))

/-- An unclaimed value record (answer `0`, kind tag 1–3) is installed. -/
def instE : ExpHOL 64 :=
  .op .and [.cmp .equal (vv jpA) (.const 0), .cmp .lower (.op .sub [vv foT, .const 1]) (.const 3)]

/-- **Position `i` of a worker's walk**: the claim (two fresh cells for the answer and the position, freed
after), the position checked, then — answer `0` or `1` — the install of an unclaimed value record or the fold's
bracketed step, and `0`; any other answer returns `1` (stop). -/
def jpBody (C : Ctx) : ProgHOL 64 := prologue jpLocals
  (.seq (.assign .local foQ (.load .one (.op .add [vv foP, .op .add [.panop .mul [vv foI, .const 8], .const 8]])))
  (.seq (.assign .local foM (.var .global gHt))
  (allocP C jpC (.const (BitVec.ofNat 64 (8 * 2)))
  (.seq (.extCall fClaim (.const 0) (.const 0) (vv jpC) (.const (BitVec.ofNat 64 (8 * 2))))
  (.seq (.assign .local jpA (.load .one (vv jpC)))
  (.seq (.assign .local jpB (.load .one (.op .add [vv jpC, .const 8])))
  (.seq (.assign .global gHt (vv foM))
  (.ite (.cmp .notEqual (vv jpB) (vv foI)) hang
  (.ite (.cmp .lower (vv jpA) (.const 2))
    (.seq (.assign .local foT (.load .one (vv foQ)))
    (.seq (.ite scrOnE hang .skip)
    (.ite instE
      (.seq (.call (some (some (.local, foR), none)) fIns [vv foQ]) jpTail)
      (.ite valE (openK C (stepCallP (closeK C jpTail))) (stepCallP jpTail)))))
    (.return (.const 1)))))))))))

/-- **A claim event** in a trace: position `k`'s answer `a` (the two words the C side wrote, at byte order `b`). -/
def ClaimEv (tr : List HolIoEvent) (b : Bool) (k a : Nat) : Prop :=
  ∃ nb bs : List (BitVec 8), nb.length = 16 ∧ bs.length = 16 ∧
    (⟨.extCall fClaim, [], bs.zip nb⟩ : HolIoEvent) ∈ tr ∧
    ∃ (H : List (BitVec 64)) (A0 : BitVec 64) (j0 : Nat), A0.toNat % 8 = 0 ∧ A0.toNat + 16 < 2 ^ 64 ∧
      j0 + 2 ≤ H.length ∧ ((writeHB H A0 j0 0 nb b)[j0]?.getD 0).toNat = a ∧
      ((writeHB H A0 j0 0 nb b)[j0 + 1]?.getD 0).toNat = k

theorem claimEv_keeps (b : Bool) (k a : Nat) :
    Keeps (σ := σ) (fun t => ClaimEv t.ffi.ioEvents b k a ∧ t.be = b) := by
  intro t c ⟨⟨nb, bs, h1, h2, he, rest⟩, hb⟩
  obtain ⟨he', hb'⟩ := keeps_ev_be (σ := σ) _ b t c ⟨he, hb⟩
  exact ⟨⟨nb, bs, h1, h2, he', rest⟩, hb'⟩

theorem claimEv_keeps' (k a : Nat) : Keeps (σ := σ) (fun t => ClaimEv t.ffi.ioEvents t.be k a) := by
  intro t c ⟨nb, bs, h1, h2, he, rest⟩
  have hb := eval_be' c t
  refine ⟨nb, bs, h1, h2, (evaluateHOLFiniteState_ioEvents_mono c t _ _ rfl).subset he, ?_⟩
  rw [hb]; exact rest

/-- What position `i`'s work leaves: its claim event with answer `a`; a stop, or the walk's step run by the twin
and the next context. -/
def PostPos (pins : List INatOpPinSet) (C : Ctx) (s : AState) (d : IDeclaration) (i : Nat) :
    Unit → BitVec 64 → AState → PState σ → Prop :=
  fun _ w _ st => ∃ a, ClaimEv st.ffi.ioEvents st.be i a ∧
    ((2 ≤ a ∧ w = 1 ∧ ∃ H, C.H <+: H ∧ SR (ctxH C H) s st) ∨ (a < 2 ∧ w = 0 ∧ ∃ fe' s',
      ConPanqueque.Bridge.jobStep .verified pins (a == 1) C.fe d s = .ok (fe', s') ∧
      ∃ EH envM tblM H, C.H <+: H ∧ CtxOK (ctxNewT C fe' EH envM tblM H) ∧
        SR (ctxNewT C fe' EH envM tblM H) s' st ∧ TblGate fe' ∧ FlagsOK fe' ∧ LitsPinned fe' C.pins))

theorem postPos_locals (pins : List INatOpPinSet) (C : Ctx) (s : AState) (d : IDeclaration) (i : Nat) :
    ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
      PostPos pins C s d i a w s' st → PostPos pins C s d i a w s' { st with locals := L } := by
  intro a w s' st L ⟨x, hx, h⟩
  refine ⟨x, hx, h.imp (fun ⟨h1, h2, H, h3, h4⟩ => ⟨h1, h2, H, h3, sr_of_eq h4 rfl rfl rfl rfl⟩)
    fun ⟨h1, h2, fe', s'', h3, EH, envM, tblM, H, h4, h5, h6, h7⟩ =>
    ⟨h1, h2, fe', s'', h3, EH, envM, tblM, H, h4, h5, sr_of_eq h6 rfl rfl rfl rfl, h7⟩⟩

theorem jp_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ jpLocals → (ctxEnv C ++ jpParams.zip vals).get x = none :=
  Knot.params_none C jpLocals jpParams vals (by decide) (by decide)

/-- Every function the pool calls: the fold's, the install, the position and the walk. -/
structure PoolCodes (C : Ctx) : Prop where
  fc : FoldCodes .verified C
  ins : C.code.lookup fIns = some (isParams.map (fun p => (p, ShapeHOL.one)), insBody C, .one)
  pos : C.code.lookup fPos = some (jpParams.map (fun p => (p, ShapeHOL.one)), jpBody C, .one)


theorem cellA_al {C : Ctx} (hHB : C.HB.toNat % 8 = 0) (j : Nat) (hj : C.HB.toNat + 8 * j < 2 ^ 64) :
    (cellA C j).toNat % 8 = 0 := by
  simp only [cellA, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show 8 * j < 2 ^ 64 by omega), Nat.mod_eq_of_lt hj]; omega

theorem cellA_toNat {C : Ctx} (j : Nat) (hj : C.HB.toNat + 8 * j < 2 ^ 64) :
    (cellA C j).toNat = C.HB.toNat + 8 * j := by
  simp only [cellA, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show 8 * j < 2 ^ 64 by omega), Nat.mod_eq_of_lt hj]

/-- The install condition, evaluated: an unclaimed (answer `0`) value record. -/
theorem specR_instE {α : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {c1 c2 : ProgHOL 64}
    {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (d : IDeclaration) (wa : BitVec 64) (ha : wa.toNat < 2)
    (hA : Γ.get jpA = some wa) (hT : Γ.get foT = some (BitVec.ofNat 64 (tagOf d)))
    (h1 : (!(wa.toNat == 1) && ConPanqueque.Bridge.isInst d) = true → SpecR (Inv C s Γ M D) c1 s m R)
    (h2 : (!(wa.toNat == 1) && ConPanqueque.Bridge.isInst d) = false → SpecR (Inv C s Γ M D) c2 s m R) :
    SpecR (Inv C s Γ M D) (.ite instE c1 c2) s m R := by
  have hw : wa = 0 ∨ wa = 1 := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with h | h
    · left; apply BitVec.eq_of_toNat_eq; simp; omega
    · right; apply BitVec.eq_of_toNat_eq; simp; omega
  have hv : sev Γ instE = some ((if wa = 0 then 1 else 0) &&&
      (if Flapjack.Compiler.Encoders.Asm.wordCmpHOL .lower (BitVec.ofNat 64 (tagOf d) - 1) 3 then 1 else 0)) := by
    simp only [instE, sev, vv, hA, hT]
    simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
  refine specR_ifI instE _ hv (fun h0 => h1 ?_) (fun h0 => h2 ?_) <;> revert h0 <;>
    rcases hw with rfl | rfl <;> cases d <;>
    simp +decide [tagOf, ConPanqueque.Bridge.isInst, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]

/-- `checkDeclStepB` as the fold body runs it, at a value record. -/
theorem stepB_value_eq (mode : ConLeche.CheckMode) (pins : List INatOpPinSet) (fe : IFEnv) (d : IDeclaration)
    (hv : ConPanqueque.Bridge.isValueB d = true) :
    ConPanqueque.Bridge.checkDeclStepB mode pins fe d =
      ConPanqueque.Bridge.requireOff >>= fun _ => ConPanqueque.Bridge.openScratch >>= fun _ =>
        checkDeclStep mode pins fe d >>= fun a => ConRon.Arena.dropScratch >>= fun _ => pure a := by
  simp only [ConPanqueque.Bridge.checkDeclStepB, hv, ↓reduceIte, bind_assoc]

theorem stepB_other_eq (mode : ConLeche.CheckMode) (pins : List INatOpPinSet) (fe : IFEnv) (d : IDeclaration)
    (hv : ConPanqueque.Bridge.isValueB d = false) :
    ConPanqueque.Bridge.checkDeclStepB mode pins fe d =
      ConPanqueque.Bridge.requireOff >>= fun _ => checkDeclStep mode pins fe d >>= fun a => pure a := by
  simp only [ConPanqueque.Bridge.checkDeclStepB, hv, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]


theorem jobStep_eq (mode : ConLeche.CheckMode) (pins : List INatOpPinSet) (b : Bool) (fe : IFEnv) (d : IDeclaration) :
    ConPanqueque.Bridge.jobStep mode pins b fe d = ConPanqueque.Bridge.requireOff >>= fun _ =>
      (if (!b && ConPanqueque.Bridge.isInst d) = true then ConPanqueque.Bridge.installValue fe d
       else ConPanqueque.Bridge.checkDeclStepB mode pins fe d) := by
  unfold ConPanqueque.Bridge.jobStep
  split
  · rfl
  · funext s
    simp only [ConPanqueque.Bridge.checkDeclStepB, bind, StateT.bind, ConPanqueque.Bridge.requireOff]
    cases h : s.store.scratchOn <;> simp [h, Except.bind]

/-- What a position's step leaves, before the answer is folded in. -/
def RStep (C : Ctx) (fe' : IFEnv) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  w = 0 ∧ ∃ EH envM tblM H, C.H <+: H ∧ CtxOK (ctxNewT C fe' EH envM tblM H) ∧
    SR (ctxNewT C fe' EH envM tblM H) s' st ∧ TblGate fe' ∧ FlagsOK fe' ∧ LitsPinned fe' C.pins

set_option maxHeartbeats 8000000 in
/-- **Position `i` of a worker's walk**: the claim, then by the answer the install, the bracketed step, or a
stop. -/
theorem jobPos_spec (pins : List INatOpPinSet) (ra : ConPanqueque.Hash.RuntimeAssumptions)
    (rs : List (Nat × IDeclaration)) (ob : Nat) (hlenR : rs.length < 2 ^ 62) (wS : BitVec 64)
    (i : Nat) (hi : i < rs.length) (C : Ctx) (s : AState) (hok : CtxOK C) (hc : PoolCodes C)
    (hfr : ConPanqueque.Front.FrontOK C) (hsl : ScrLay C) (hHB : C.HB.toNat % 8 = 0)
    (hSt : (StoreWF C.St ∧ C.St.scratchOn = false) ∨ C.St = s.store)
    (hS : wS = 0 ∨ SetsRep C.HB C.H wS pins) (hA : denoteN C.St.ns default = some .anonymous)
    (hs : C.side = false) (hpl : C.saved = none) (hg : TblGate C.fe) (hF : FlagsOK C.fe)
    (hL : LitsPinned C.fe C.pins)
    (hb : BlkAt C.H ob (rs.map (fun r => cellA C r.1))) (hrec : RecOK C rs[i].1 rs[i].2)
    (env : ConLeche.Env) (pinsP : List ConLeche.NatOpPinSet) (hseq : ConPanqueque.Bridge.SeqOK env C.fe s)
    (hpins : PinsDenote s.store pins pinsP) (hdi : ∃ d, Frontend.denoteDecl s.store rs[i].2 = some d)
    (hvi : ConPanqueque.Bridge.IsChecked s.store.ns rs[i].2) :
    SpecR (σ := σ) (Pre C s (jpParams.zip [cellA C ob, BitVec.ofNat 64 i, wS])) (jpBody C) s (pure ())
      (PostPos pins C s rs[i].2 i) := by
  have hcf := hc.fc
  obtain ⟨di, hdi⟩ := hdi
  refine specR_prologue (postPos_locals pins C s rs[i].2 i) (jp_none C _) ?_
  have hw : C.H[ob + 1 + i]? = some (cellA C rs[i].1) := by
    have := hb.2 i (by simp; omega); simpa using this
  refine UD.specR_heapLoadI' (C := C) foQ _ (ob + 1 + i) _ hw (by decide)
    (by simp +decide [sev, Env.get, jpParams, ctxEnv]; exact cellA_idx C ob i) ?_
  refine specR_markI foM (by decide) (fun H0 hp0 => ?_)
  let C0 := ctxNewT C C.fe C.EH C.envM C.tblM H0
  have hok0 : CtxOK C0 := ctxOK_H hok H0
  have hc0 : FoldCodes .verified C0 := foldCodes_new hcf (fe := C.fe) rfl C.EH C.envM C.tblM H0
  have hfr0 : ConPanqueque.Front.FrontOK C0 := by ctx_tr hfr
  have hsl0 : ScrLay C0 := scrLay_new hsl C.fe C.EH C.envM C.tblM H0
  have hS0 : wS = 0 ∨ SetsRep C0.HB C0.H wS pins := hS.imp id (setsRep_mono hp0 pins wS)
  have hrec0 : RecOK C0 rs[i].1 rs[i].2 := recOK_new hrec hp0
  refine specR_atEntry fun t0 ht0 => ?_
  obtain ⟨Hx, -, hax⟩ := ht0.sr.heap
  have hlay : C.HB.toNat + 8 * C.HN < 2 ^ 64 := hax.lay
  refine specR_allocI jpC _ 2 (by decide) (by decide) (fun v => rfl) (fun H' ws hpH' hws hroom => ?_)
  have hHN : H'.length + 2 ≤ C.HN := hroom
  refine specR_ffiwI (ctxH (ctxH C H0) (H' ++ ws)) (ctxOK_H hok _) s _ _ _ H'.length 2 fClaim jpC
    (cellA_al hHB _ (by show C.HB.toNat + 8 * H'.length < 2 ^ 64; omega)) (by simp [ctxH, hws])
    (by rw [cellA_toNat _ (by show C.HB.toNat + 8 * H'.length < 2 ^ 64; omega)]
        show C.HB.toNat + 8 * H'.length + 8 * 2 < 2 ^ 64; omega)
    (by simp [Env.get]; rfl) fClaim_ne (by decide) (fun nb bs b hnb hbs => ?_)
  generalize hHw : writeHB (H' ++ ws) (cellA C H'.length) H'.length 0 nb b = Hw
  have hHw' : writeHB (ctxH (ctxH C H0) (H' ++ ws)).H (cellA (ctxH (ctxH C H0) (H' ++ ws)) H'.length) H'.length 0 nb b
      = Hw := hHw
  rw [hHw']
  have hHwl : Hw.length = H'.length + 2 := by rw [← hHw, writeHB_length]; simp [hws]
  have hp0w : H0 <+: Hw := by
    rw [← hHw]
    exact writeHB_prefix _ _ _ _ H0 (hpH'.trans (List.prefix_append _ _)) hpH'.length_le 0 nb
  have hΦ := keeps_ev_be (σ := σ) (⟨.extCall fClaim, [], bs.zip nb⟩ : HolIoEvent) b
  refine specR_mono (specR_keep hΦ (R := fun _ w _ st => st.be = b →
      (⟨.extCall fClaim, [], bs.zip nb⟩ : HolIoEvent) ∈ st.ffi.ioEvents → PostPos pins C s rs[i].2 i () w s st) ?_)
    (fun t ht => ht) (fun a w s' st ⟨h1, he, hb'⟩ => h1 hb' he)
  -- the answer and the position
  have hjA : H'.length < Hw.length := by omega
  have hjB : H'.length + 1 < Hw.length := by omega
  refine UD.specR_heapLoadI' (C := ctxH C Hw) jpA (vv jpC) H'.length (Hw[H'.length]'hjA)
    (List.getElem?_eq_getElem hjA) (by decide) (by simp [sev, Env.get]; rfl) ?_
  refine UD.specR_heapLoadI' (C := ctxH C Hw) jpB (.op .add [vv jpC, .const 8]) (H'.length + 1) (Hw[H'.length + 1]'hjB)
    (List.getElem?_eq_getElem hjB) (by decide)
    (by simp +decide [sev, Env.get]; exact (ConPanqueque.Front.cellA_add C H'.length 1).symm) ?_
  refine specR_resetI foM H0 hp0w (by simp +decide [Env.get]; rfl) ?_
  generalize hwa : Hw[H'.length]'hjA = wa
  generalize hwb : Hw[H'.length + 1]'hjB = wb
  -- the claim event this answer makes
  have hev : ∀ (st : PState σ), st.be = b → (⟨.extCall fClaim, [], bs.zip nb⟩ : HolIoEvent) ∈ st.ffi.ioEvents →
      wb = BitVec.ofNat 64 i → ClaimEv st.ffi.ioEvents st.be i wa.toNat := by
    intro st hbe he hwi
    rw [hbe]
    have hHN' : H'.length + 2 ≤ C.HN := hHN
    refine ⟨nb, bs, by rw [hnb], by rw [hbs], he, H' ++ ws, cellA C H'.length, H'.length,
      cellA_al hHB _ (by omega), by rw [cellA_toNat _ (by omega)]; omega, by simp [hws], ?_, ?_⟩
    · rw [hHw, List.getElem?_eq_getElem hjA, Option.getD_some, hwa]
    · rw [hHw, List.getElem?_eq_getElem hjB, Option.getD_some, hwb, hwi, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
  refine specR_ifI _ (if Flapjack.Compiler.Encoders.Asm.wordCmpHOL .notEqual wb (BitVec.ofNat 64 i) then 1 else 0)
    (by simp +decide [sev, Env.get, jpParams, ctxEnv]) (fun _ => specR_hangI) (fun hne => ?_)
  have hwi : wb = BitVec.ofNat 64 i := by
    refine Classical.byContradiction fun hc' => ?_
    have h1 : Flapjack.Compiler.Encoders.Asm.wordCmpHOL .notEqual wb (BitVec.ofNat 64 i) = true := by
      simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hc']
    rw [h1] at hne; exact absurd hne (by decide)
  by_cases ha : wa.toNat < 2
  swap
  · refine specR_ifI _ 0 (by
      simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, BitVec.lt_def, BitVec.le_def]
      omega) (fun h => absurd rfl h) (fun _ => ?_)
    exact specR_returnI _ 1 rfl (fun t ht hbe he => ⟨wa.toNat, hev t hbe he hwi,
      Or.inl ⟨by omega, rfl, H0, hp0, sr_of_eq ht.sr rfl rfl rfl rfl⟩⟩)
  refine specR_ifI _ 1 (by
    simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, BitVec.lt_def, BitVec.le_def]
    omega) (fun _ => ?_) (fun h => absurd h (by decide))
  -- the step, against the walk's twin step
  refine specR_forget (m := ConPanqueque.Bridge.jobStep .verified pins (wa.toNat == 1) C.fe rs[i].2)
    (R := RStep C) ?_
    (fun fe' w s' st hrun ⟨hw0, EH, envM, tblM, H, hpH, hokN, hsr, hgt, hfl, hlp⟩ hbe he =>
      ⟨wa.toNat, hev st hbe he hwi, Or.inr ⟨ha, hw0, fe', s', hrun, EH, envM, tblM, H, hpH, hokN, hsr, hgt, hfl, hlp⟩⟩)
  -- after the work: the reset, the release, `0`
  have tail : ∀ (Γ' : Env) (a : IFEnv) (s2 : AState) (EH : List (BitVec 64))
      (envM tblM : Std.HashMap NIdx (BitVec 64)) (H1 : List (BitVec 64)),
      Γ'.get foM = some (cellA C H0.length) → H0 <+: H1 → CtxOK (ctxNewT C0 a EH envM tblM H1) → TblGate a →
      FlagsOK a → LitsPinned a C.pins →
      SpecR (σ := σ) (Inv (ctxNewT C0 a EH envM tblM H1) s2 Γ' [] (ctxLocals ++ jpLocals)) jpTail s2 (pure a)
        (RStep C) := by
    intro Γ' a s2 EH envM tblM H1 hM hpH hokN hgt hfl hlp
    refine specR_resetI foM H0 hpH hM ?_
    refine specR_ffiNopI fRel ?_
    exact specR_returnI _ 0 rfl (fun t ht => ⟨rfl, EH, envM, tblM, H0, hp0, ctxOK_H hokN H0,
      sr_of_eq ht.sr rfl rfl rfl rfl, hgt, hfl, hlp⟩)
  -- the record's step, at the state the boundary leaves (`fold_spec`'s)
  have stepAt : ∀ (s' : AState) (Γ : Env) (rest : ProgHOL 64) {β : Type} (kk : IFEnv → AM β)
      (R : β → BitVec 64 → AState → PState σ → Prop),
      sev Γ (vv foQ) = some (cellA C rs[i].1) → sev Γ (vv foS) = some wS → foR ∈ ctxLocals ++ jpLocals →
      ConPanqueque.Bridge.SeqOK env C.fe s' → (∃ d, Frontend.denoteDecl s'.store rs[i].2 = some d) →
      PinsDenote s'.store pins pinsP →
      (∀ a w s1 EH envM tblM H1, checkDeclStep .verified pins C.fe rs[i].2 s' = .ok (a, s1) → H0 <+: H1 →
        CtxOK (ctxNewT C0 a EH envM tblM H1) → TblGate a → FlagsOK a → LitsPinned a C.pins →
        SpecR (σ := σ) (Inv (ctxNewT C0 a EH envM tblM H1) s1 ((foR, w) :: Γ) [] (ctxLocals ++ jpLocals)) rest s1
          (kk a) R) →
      SpecR (σ := σ) (Inv C0 s' Γ [] (ctxLocals ++ jpLocals)) (stepCallP rest) s'
        (checkDeclStep .verified pins C.fe rs[i].2 >>= kk) R := by
    intro s' Γ rest β kk R hq hs' hR hseq' hden' hpins' hk'
    refine specR_callNC (C := C0) (D := ctxLocals ++ jpLocals) foR fStep [stQ, stS] [vv foQ, vv foS] (stepBody C0)
      [cellA C rs[i].1, wS]
      (by decide) rfl hR hc0.step ⟨hq, hs', trivial⟩
      (fun a w s1 st => checkDeclStep .verified pins C.fe rs[i].2 s' = .ok (a, s1) ∧ PostStep C0 a w s1 st)
      (fun a w s1 C' => checkDeclStep .verified pins C.fe rs[i].2 s' = .ok (a, s1) ∧
        ∃ EH envM tblM H, C' = ctxNewT C0 a EH envM tblM H ∧ H0 <+: H ∧ CtxOK C' ∧ TblGate a ∧
        FlagsOK a ∧ LitsPinned a C.pins)
      (fun a w s1 st ⟨hstr, EH, envM, tblM, H, hpE, hpH, hokN, hsr, hgt, hfl, hlp⟩ =>
        ⟨ctxNewT C0 a EH envM tblM H, ⟨hstr, EH, envM, tblM, H, rfl, hpH, hokN, hgt, hfl, hlp⟩, hsr⟩)
      (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu [stQ, stS] _ rfl hlk)
        (step_spec .verified pins C0 hok0 hc0.dc hc0.dk ra hs hpl hg hF hL hc0.kd hc0.kt hc0.ko hc0.ka
          (eqvS_of hok0 hc0.lc) hc0.ic hc0.kq hc0.qc hfr0 hc0.rp hA (eqvA_of hc0.lc)
          (hLE_of hok0 hc0.lc) rs[i].1 rs[i].2 hrec0 s' rfl env hseq' hden' wS hS0 pinsP hpins')))
      (fun a w s1 C1 ⟨hstr, EH, envM, tblM, H1, eC, hpH, hokN, hgt, hfl, hlp⟩ => ?_)
    subst eC
    exact hk' a w s1 EH envM tblM H1 hstr hpH hokN hgt hfl hlp
  rw [jobStep_eq]
  refine UD.specR_heapLoadI' (C := C0) foT (vv foQ) rs[i].1 _ (recOK_tag hrec0) (by decide)
    (by simp +decide [sev, Env.get]; rfl) ?_
  refine specR_requireOffI (fun hoff => ?_)
  have hSt' : StoreWF C.St ∧ C.St.scratchOn = false := by
    rcases hSt with h | e
    · exact h
    · rw [e]; exact ⟨hseq.state.wf, hoff⟩
  have hoffE : ConPanqueque.Bridge.requireOff s = .ok ((), s) := by simp [ConPanqueque.Bridge.requireOff, hoff]
  refine specR_instE rs[i].2 wa ha (by simp +decide [Env.get]) (by simp +decide [Env.get]) (fun hins => ?_)
    (fun hins => ?_)
  · -- an unclaimed value record: the install
    rw [if_pos hins]
    have hii : ConPanqueque.Bridge.isInst rs[i].2 = true := by
      cases h : ConPanqueque.Bridge.isInst rs[i].2 <;> simp_all
    refine specR_congr (m' := ConPanqueque.Bridge.installValue C.fe rs[i].2 >>= fun fe' => pure fe') (by simp) ?_
    refine specR_callNC (C := C0) (D := ctxLocals ++ jpLocals) foR fIns isParams [vv foQ] (insBody C0)
      [cellA C rs[i].1] (by decide) rfl (by decide) (by ctx_tr hc.ins)
      ⟨by simp +decide [sev, Env.get], trivial⟩ (PostStep C0)
      (fun a w s' C' => ∃ EH envM tblM H, C' = ctxNewT C0 a EH envM tblM H ∧ H0 <+: H ∧ CtxOK C' ∧
        TblGate a ∧ FlagsOK a ∧ LitsPinned a C.pins)
      (fun a w s' st ⟨EH, envM, tblM, H, hpE, hpH, hokN, hsr, hgt, hfl, hlp⟩ =>
        ⟨ctxNewT C0 a EH envM tblM H, ⟨EH, envM, tblM, H, rfl, hpH, hokN, hgt, hfl, hlp⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu isParams _ rfl hlk)
        (ins_spec C0 hok0 hc0.dc ra hs hpl hg hF hL rs[i].1 rs[i].2 hrec0 hii s))
      (fun a w s5 C5 ⟨EH, envM, tblM, H1, eC, hpH, hokN, hgt, hfl, hlp⟩ => ?_)
    subst eC
    exact tail _ a s5 EH envM tblM H1 (by simp +decide [Env.get]) hpH hokN hgt hfl hlp
  · -- the fold's bracketed step
    rw [if_neg (by simp [hins])]
    cases hv : ConPanqueque.Bridge.isValueB rs[i].2 with
    | true =>
      rw [stepB_value_eq _ _ _ _ hv]
      refine specR_congr (m' := ConPanqueque.Bridge.openScratch >>= fun _ =>
        checkDeclStep .verified pins C.fe rs[i].2 >>= fun a => ConRon.Arena.dropScratch >>= fun _ => pure a)
        (by rw [AM.bind_apply, hoffE]; rfl) ?_
      refine specR_valE rs[i].2 (by simp [Env.get]) (fun _ => ?_) (fun h0 => absurd hv (by simp [h0]))
      refine specR_openI hok0 hsl0 (by decide) hoff ?_
      have hxo := ConPanqueque.Bridge.ext_open hseq.state hoff
      refine stepAt _ _ _ _ _ (by rw [sev_vv, get_kill1 _ foQ (by decide)]; simp +decide [Env.get])
        (by rw [sev_vv, get_kill1 _ foS (by decide)]; simp +decide [Env.get, jpParams, ctxEnv])
        (by decide) (ConPanqueque.Bridge.seqOK_open hseq hoff) ⟨di, Frontend.denoteDecl_ext hxo hdi⟩
        (PinsDenote.mono hxo _ _ hpins) ?_
      intro a w1 s1 EH envM tblM H1 hstr hpH hokN hgt hfl hlp
      have hout1 := (ConPanqueque.Bridge.step_value (pinsP := pinsP) ConRon.Bridge.CoreSpec.of_core
        ConRon.Bridge.Inductives.indSpec_of_bridge (ConPanqueque.Bridge.seqOK_open hseq hoff)
        (PinsDenote.mono hxo _ _ hpins) (Frontend.denoteDecl_ext hxo hdi)
        (ConPanqueque.Bridge.isChecked_ext hxo hvi) hstr).1
      refine specR_closeI hokN (scrLay_new hsl0 a EH envM tblM H1) hpl (by decide)
        (ConPanqueque.Bridge.persFE_after hseq hoff hdi hv hstr) (hseq.persPins.mono hout1.pins) hSt'.1 hSt'.2 ?_
      exact tail _ a _ EH envM tblM H1 (by rw [get_kk _ _ foM (by decide) (by decide)]; simp +decide [Env.get])
        hpH hokN hgt hfl hlp
    | false =>
      rw [stepB_other_eq _ _ _ _ hv]
      refine specR_congr (m' := checkDeclStep .verified pins C.fe rs[i].2 >>= fun a => pure a)
        (by rw [AM.bind_apply, hoffE]; rfl) ?_
      refine specR_valE rs[i].2 (by simp [Env.get]) (fun h0 => absurd hv (by simp [h0])) (fun _ => ?_)
      refine stepAt _ _ _ _ _ (by simp +decide [sev, Env.get]) (by simp +decide [sev, Env.get, jpParams, ctxEnv])
        (by decide) hseq ⟨di, hdi⟩ hpins ?_
      intro a w1 s1 EH envM tblM H1 hstr hpH hokN hgt hfl hlp
      exact tail _ a s1 EH envM tblM H1 (by simp +decide [Env.get]) hpH hokN hgt hfl hlp


/-- The caller's state after a call keeps the callee's FFI state and byte order. -/
theorem trace_mono_all (t : PState σ) (c : ProgHOL 64) :
    ∀ e, e ∈ t.ffi.ioEvents → e ∈ (evaluateHOLFiniteState t c).2.ffi.ioEvents := fun e he =>
  (evaluateHOLFiniteState_ioEvents_mono c t _ _ rfl).subset he

/-- **A call of a pure-twin callee** whose answer names the caller's next context and twin state (`Qc`),
and a trace fact `Ψ` that the continuation starts with. -/
theorem specR_callP {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {R : Unit → BitVec 64 → AState → PState σ → Prop}
    (x f : MlS) (ps : List MlS) (es : List (ExpHOL 64)) (B : ProgHOL 64) (vs : List (BitVec 64))
    (hnd : ps.Nodup) (hl : vs.length = ps.length)
    (hx : x ∈ D) (hC : C.code.lookup f = some (ps.map (fun p => (p, ShapeHOL.one)), B, .one))
    (hes : EvAll (fun e v => sev Γ e = some v) es vs)
    (Rf : Unit → BitVec 64 → AState → PState σ → Prop)
    (Qc : Nat → BitVec 64 → AState → Ctx → Prop) (Ψ : Nat → PState σ → Prop)
    (hΨ : ∀ a (st : PState σ) L v, Ψ a st → Ψ a (setKvarHOLFinite .local x v { st with locals := L }))
    (hRf : ∀ w st, Rf () w s st → ∃ a s' C', Qc a w s' C' ∧ SR C' s' st ∧ Ψ a st)
    (hB : ∀ u : PState σ, SR C s u → (∀ a v, (a, v) ∈ M → u.memaddrs a ∧ u.memory a = .word v) →
      (∀ i (hi : i < ps.length), u.locals.lookup ps[i] = some (.val (.word (vs[i]'(by omega))))) →
      SpecR (· = u) B s (pure ()) Rf)
    (hk : ∀ a w s' C', Qc a w s' C' →
      SpecR (fun t => Inv C' s' ((x, w) :: Γ) [] D t ∧ Ψ a t) rest s' (pure ()) R) :
    SpecR (Inv C s Γ M D) (.seq (.call (some (some (.local, x), none)) f es) rest) s (pure ())
      (fun _ w _ st => ∃ s'', R () w s'' st) := by
  intro t ht
  obtain ⟨cal, hlk, hcal⟩ := lookupCodeN t f ps B vs hnd hl (by rw [ht.sr.code]; exact hC)
  have hc := spec_callN (P := (· = t)) (s := s) (m := (pure () : AM Unit))
    (Q := fun _ _ t' => ∃ a w s' C', Qc a w s' C' ∧ Inv C' s' ((x, w) :: Γ) [] D t' ∧ Ψ a t')
    x f es B (fun _ => vs.map fun v => .val (.word v)) (fun _ => cal)
    (fun u hu => by subst hu; exact evalList_words u es vs (evAll_imp (fun e v h => inv_ev ht h) es vs hes))
    (fun u hu => by subst hu; exact hlk) (fun u hu => by rw [hu]; exact ht.decl x hx)
    (fun _ a w s' st => (pure () : AM Unit) s = .ok (a, s') ∧ Rf a w s' st)
    (fun u hu => by
      subst hu
      exact specR_run (hB _ (sr_of_eq ht.sr rfl rfl rfl rfl) (fun a v ha => ht.mem a v ha) hcal))
    (fun u hu a w s' st ⟨hpure, hr⟩ => by
      subst hu
      obtain ⟨-, hs'⟩ := AM.pure_ok hpure
      rw [hs'] at hr
      obtain ⟨a', s'', C', hq, hs, hψ⟩ := hRf w st (by cases a; exact hr)
      refine ⟨a', w, s'', C', hq, ⟨sr_of_eq hs rfl rfl rfl rfl, fun y v hy => ?_, fun _ _ h => absurd h (by simp),
        fun y hy => ?_⟩, hΨ a' st u.locals _ hψ⟩
      · simp only [setKvarHOLFinite, Env.get] at hy ⊢
        split at hy
        · rename_i e; subst e; simp at hy; subst hy; exact lookup_setVar_same _ _ _
        · rename_i e; rw [lookup_setVar_other _ _ e]; exact ht.env y v hy
      · simp only [setKvarHOLFinite]
        by_cases e : y = x
        · subst e; exact ⟨w, lookup_setVar_same _ _ _⟩
        · rw [lookup_setVar_other _ _ e]; exact ht.decl y hy)
  rcases hc t rfl with hs | ⟨hn, a, s1, -, a', w, s', C', hq, hinv, hψ⟩
  · exact Or.inl (seq_stop t _ _ hs)
  · have e : evaluateHOLFiniteState t (.call (some (some (.local, x), none)) f es) =
        (none, (evaluateHOLFiniteState t (.call (some (some (.local, x), none)) f es)).2) := by rw [← hn]
    rw [seq_normal _ e]
    rcases hk a' w s' C' hq _ ⟨hinv, hψ⟩ with hs2 | ⟨w2, hr2, a2, s2, -, hR2⟩
    · exact Or.inl hs2
    · exact Or.inr ⟨w2, hr2, (), s, rfl, s2, by cases a2; exact hR2⟩

/-- An answer relation that only reads the trace (as a set of events) and the byte order. -/
def TraceMono (R : Unit → BitVec 64 → AState → PState σ → Prop) : Prop :=
  ∀ w s1 (st st' : PState σ), (∀ e, e ∈ st.ffi.ioEvents → e ∈ st'.ffi.ioEvents) → st'.be = st.be →
    R () w s1 st → R () w s1 st'

/-- **`x := f(…); return x`** for a pure-twin callee whose answer only reads the trace and byte order. -/
theorem specR_callRetP {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS}
    (x f : MlS) (ps : List MlS) (es : List (ExpHOL 64)) (B : ProgHOL 64) (vs : List (BitVec 64))
    (hnd : ps.Nodup) (hl : vs.length = ps.length)
    (hx : x ∈ D) (hC : C.code.lookup f = some (ps.map (fun p => (p, ShapeHOL.one)), B, .one))
    (hes : EvAll (fun e v => sev Γ e = some v) es vs)
    (Rf : Unit → BitVec 64 → AState → PState σ → Prop) (hRm : TraceMono Rf)
    (hB : ∀ u : PState σ, SR C s u → (∀ a v, (a, v) ∈ M → u.memaddrs a ∧ u.memory a = .word v) →
      (∀ i (hi : i < ps.length), u.locals.lookup ps[i] = some (.val (.word (vs[i]'(by omega))))) →
      SpecR (· = u) B s (pure ()) Rf) :
    SpecR (Inv C s Γ M D) (.seq (.call (some (some (.local, x), none)) f es) (.return (vv x))) s (pure ()) Rf := by
  intro t ht
  obtain ⟨cal, hlk, hcal⟩ := lookupCodeN t f ps B vs hnd hl (by rw [ht.sr.code]; exact hC)
  have hc := spec_callN (P := (· = t)) (s := s) (m := (pure () : AM Unit))
    (Q := fun _ _ t' => ∃ w, t'.locals.lookup x = some (.val (.word w)) ∧ Rf () w s t')
    x f es B (fun _ => vs.map fun v => .val (.word v)) (fun _ => cal)
    (fun u hu => by subst hu; exact evalList_words u es vs (evAll_imp (fun e v h => inv_ev ht h) es vs hes))
    (fun u hu => by subst hu; exact hlk) (fun u hu => by rw [hu]; exact ht.decl x hx)
    (fun _ a w s' st => (pure () : AM Unit) s = .ok (a, s') ∧ Rf a w s' st)
    (fun u hu => by
      subst hu
      exact specR_run (hB _ (sr_of_eq ht.sr rfl rfl rfl rfl) (fun a v ha => ht.mem a v ha) hcal))
    (fun u hu a w s' st ⟨hpure, hr⟩ => by
      subst hu
      obtain ⟨-, hs'⟩ := AM.pure_ok hpure
      rw [hs'] at hr
      refine ⟨w, by simp only [setKvarHOLFinite]; exact lookup_setVar_same _ _ _, ?_⟩
      cases a
      exact hRm w s st _ (fun e he => by simpa [setKvarHOLFinite, setVarHOLFinite] using he)
        (by simp [setKvarHOLFinite, setVarHOLFinite]) hr)
  rcases hc t rfl with hs | ⟨hn, a, s1, -, w, hw, hr⟩
  · exact Or.inl (seq_stop t _ _ hs)
  · have e : evaluateHOLFiniteState t (.call (some (some (.local, x), none)) f es) =
        (none, (evaluateHOLFiniteState t (.call (some (some (.local, x), none)) f es)).2) := by rw [← hn]
    rw [seq_normal _ e]
    generalize (evaluateHOLFiniteState t (.call (some (some (.local, x), none)) f es)).2 = t1 at hw hr
    refine Or.inr ⟨w, return_word t1 _ w (eval_vv _ x _ hw), (), s, rfl, ?_⟩
    exact hRm w s t1 _ (trace_mono_all t1 _) (eval_be' _ t1) hr


def fJobs := ofString "checkJobsGo"
def joR := ofString "jo_r"
def joParams : List MlS := [foP, foI, foN, foS]
def joLocals : List MlS := [joR]

/-- **A worker's walk** from position `foI`: position `foI`'s work (`jobPos`), then — answer `0` — the rest of
the walk; a stop or the end returns `0`. -/
def joBody : ProgHOL 64 := prologue joLocals
  (.ite (.cmp .lower (vv foI) (vv foN))
    (.seq (.call (some (some (.local, joR), none)) fPos [vv foP, vv foI, vv foS])
      (.ite (.cmp .notEqual (vv joR) (.const 0)) (.return (.const 0))
        (.seq (.call (some (some (.local, joR), none)) fJobs [vv foP, .op .add [vv foI, .const 1], vv foN, vv foS])
          (.return (vv joR)))))
    (.return (.const 0)))

/-- **What a worker's walk from position `i` leaves**: its claim answers `as` (position `i + k`'s is `as[k]`,
an event in the trace), the walk reaching every position below `n` unless it stopped before it, every answer but
the last `0` or `1`, and at every position it claimed, con-leche's step. -/
def JobsPost (pinsP : List ConLeche.NatOpPinSet) (dsP : List ConLeche.Declaration) (n i : Nat) :
    Unit → BitVec 64 → AState → PState σ → Prop :=
  fun _ _ _ st => ∃ as : List Nat,
    (∀ k (hk : k < as.length), ClaimEv st.ffi.ioEvents st.be (i + k) as[k]) ∧
    (∀ k, i + k < n → k < as.length ∨ ∃ j < k, ∃ hj : j < as.length, as[j] ≠ 0 ∧ as[j] ≠ 1) ∧
    (∀ k (hk : k + 1 < as.length), as[k] = 0 ∨ as[k] = 1) ∧
    (∀ k (hk : k < as.length), as[k] = 1 → (∀ j ≤ i + k, ConPanqueque.Bridge.PrefixP pinsP dsP j) →
      ConPanqueque.Bridge.PrefixP pinsP dsP (i + k + 1))

theorem claimEv_mono {tr tr' : List HolIoEvent} {b : Bool} {k a : Nat} (h : ClaimEv tr b k a)
    (hm : ∀ e, e ∈ tr → e ∈ tr') : ClaimEv tr' b k a := by
  obtain ⟨nb, bs, h1, h2, he, rest⟩ := h
  exact ⟨nb, bs, h1, h2, hm _ he, rest⟩

theorem jobsPost_mono (pinsP : List ConLeche.NatOpPinSet) (dsP : List ConLeche.Declaration) (n i : Nat) :
    TraceMono (σ := σ) (JobsPost pinsP dsP n i) := by
  intro w s1 st st' hm hb ⟨as, h1, h2, h3, h4⟩
  exact ⟨as, fun k hk => by rw [hb]; exact claimEv_mono (h1 k hk) hm, h2, h3, h4⟩

theorem jobsPost_locals (pinsP : List ConLeche.NatOpPinSet) (dsP : List ConLeche.Declaration) (n i : Nat) :
    ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
      JobsPost pinsP dsP n i a w s' st → JobsPost pinsP dsP n i a w s' { st with locals := L } :=
  fun a w s' st L h => jobsPost_mono pinsP dsP n i w s' st _ (fun e he => he) rfl (by cases a; exact h)

theorem jo_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ joLocals → (ctxEnv C ++ joParams.zip vals).get x = none :=
  Knot.params_none C joLocals joParams vals (by decide) (by decide)

/-- The walk's code. -/
structure JobsCodes (C : Ctx) : Prop where
  pc : PoolCodes C
  jobs : C.code.lookup fJobs = some (joParams.map (fun p => (p, ShapeHOL.one)), joBody, .one)

theorem poolCodes_new {C : Ctx} (hc : PoolCodes C) {fe : IFEnv}
    (hb : fe.base.lits = C.fe.base.lits) (EH : List (BitVec 64))
    (envM tblM : Std.HashMap NIdx (BitVec 64)) (H : List (BitVec 64)) : PoolCodes (ctxNewT C fe EH envM tblM H) :=
  ⟨foldCodes_new hc.fc hb EH envM tblM H, by ctx_tr hc.ins, by ctx_tr hc.pos⟩

theorem jobsCodes_new {C : Ctx} (hc : JobsCodes C) {fe : IFEnv}
    (hb : fe.base.lits = C.fe.base.lits) (EH : List (BitVec 64))
    (envM tblM : Std.HashMap NIdx (BitVec 64)) (H : List (BitVec 64)) : JobsCodes (ctxNewT C fe EH envM tblM H) :=
  ⟨poolCodes_new hc.pc hb EH envM tblM H, hc.jobs⟩

theorem jobsCodes_H {C : Ctx} (hc : JobsCodes C) (H : List (BitVec 64)) : JobsCodes (ctxH C H) :=
  jobsCodes_new hc (fe := C.fe) rfl C.EH C.envM C.tblM H

set_option maxHeartbeats 8000000 in
/-- **A worker's walk** from position `i` (`JobsPost`), from the fold's invariants at the boundary and the walk's
invariant (`WalkInv`). -/
theorem jobs_spec (pins : List INatOpPinSet) (ra : ConPanqueque.Hash.RuntimeAssumptions)
    (rs : List (Nat × IDeclaration)) (ob : Nat) (hlenR : rs.length < 2 ^ 62) (wS : BitVec 64)
    (pinsP : List ConLeche.NatOpPinSet) (dsP : List ConLeche.Declaration) :
    ∀ k i (C : Ctx) (s : AState), CtxOK C → JobsCodes C → ConPanqueque.Front.FrontOK C → ScrLay C →
      C.HB.toNat % 8 = 0 →
      ((StoreWF C.St ∧ C.St.scratchOn = false) ∨ C.St = s.store) →
      (wS = 0 ∨ SetsRep C.HB C.H wS pins) →
      denoteN C.St.ns default = some .anonymous → C.side = false → C.saved = none →
      TblGate C.fe → FlagsOK C.fe → LitsPinned C.fe C.pins → BlkAt C.H ob (rs.map (fun r => cellA C r.1)) →
      (∀ j (hj : j < rs.length), i ≤ j → RecOK C rs[j].1 rs[j].2) → rs.length - i = k → i ≤ rs.length →
      ConPanqueque.Bridge.WalkInv pins pinsP (rs.map Prod.snd) dsP i C.fe s →
      SpecR (σ := σ) (Pre C s (joParams.zip [cellA C ob, BitVec.ofNat 64 i, BitVec.ofNat 64 rs.length, wS]))
        joBody s (pure ()) (JobsPost pinsP dsP rs.length i) := by
  intro k
  induction k with
  | zero =>
    intro i C s hok hc hfr hsl hHB hSt hS hA hs hpl hg hF hL hb hrec hk hi _
    have hil : i = rs.length := by omega
    subst hil
    refine specR_prologue (jobsPost_locals pinsP dsP _ _) (jo_none C _) ?_
    have hlw := nd_lt_iff rs.length rs.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, joParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    exact specR_returnI _ 0 rfl (fun t ht => ⟨[], fun k hk => absurd hk (by simp), fun k hk => by omega,
      fun k hk => absurd hk (by simp), fun k hk => absurd hk (by simp)⟩)
  | succ k ih =>
    intro i C s hok hc hfr hsl hHB hSt hS hA hs hpl hg hF hL hb hrec hk hi hinv
    have hil : i < rs.length := by omega
    refine specR_prologue (jobsPost_locals pinsP dsP _ _) (jo_none C _) ?_
    have hlw := nd_lt_iff i rs.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, joParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL,
      hlw.mpr hil]) (fun _ => ?_) (fun h => absurd h (by decide))
    obtain ⟨hseq, hval, hpins, hden⟩ := hinv
    obtain ⟨hlenD, hget⟩ := denoteDecls_getElem hden
    have hil' : i < (rs.map Prod.snd).length := by simp; omega
    obtain ⟨hiP, hdk⟩ := hget i hil'
    have hrsi : (rs.map Prod.snd)[i] = rs[i].2 := by simp
    rw [hrsi] at hdk
    have hvi : ConPanqueque.Bridge.IsChecked s.store.ns rs[i].2 := hval _ (by rw [← hrsi]; exact List.getElem_mem _)
    refine specR_mono (specR_callP (C := C) (D := ctxLocals ++ joLocals) (R := JobsPost pinsP dsP rs.length i) joR fPos jpParams [vv foP, vv foI, vv foS]
      (jpBody C) [cellA C ob, BitVec.ofNat 64 i, wS] (by decide) rfl (by decide) hc.pc.pos
      ⟨by simp +decide [sev, Env.get, joParams, ctxEnv], by simp +decide [sev, Env.get, joParams, ctxEnv],
        by simp +decide [sev, Env.get, joParams, ctxEnv], trivial⟩
      (PostPos pins C s rs[i].2 i)
      (fun a w s' C' => (2 ≤ a ∧ w = 1 ∧ s' = s ∧ ∃ H, C' = ctxH C H ∧ C.H <+: H) ∨
        (a < 2 ∧ w = 0 ∧ ∃ fe' EH envM tblM H, ConPanqueque.Bridge.jobStep .verified pins (a == 1) C.fe rs[i].2 s =
          .ok (fe', s') ∧ C' = ctxNewT C fe' EH envM tblM H ∧ C.H <+: H ∧ CtxOK C' ∧ TblGate fe' ∧ FlagsOK fe' ∧
          LitsPinned fe' C.pins))
      (fun a t => ClaimEv t.ffi.ioEvents t.be i a)
      (fun a st L v h => by simpa [setKvarHOLFinite, setVarHOLFinite] using h)
      (fun w st ⟨a, hcl, h⟩ => by
        rcases h with ⟨h1, h2, H, hpH, hsr⟩ | ⟨h1, h2, fe', s', hrun, EH, envM, tblM, H, hpH, hokN, hsr, hgt, hfl, hlp⟩
        · exact ⟨a, s, ctxH C H, Or.inl ⟨h1, h2, rfl, H, rfl, hpH⟩, hsr, hcl⟩
        · exact ⟨a, s', ctxNewT C fe' EH envM tblM H, Or.inr ⟨h1, h2, fe', EH, envM, tblM, H, hrun, rfl, hpH, hokN,
            hgt, hfl, hlp⟩, hsr, hcl⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu jpParams _ rfl hlk)
        (jobPos_spec pins ra rs ob hlenR wS i hil C s hok hc.pc hfr hsl hHB hSt hS hA hs hpl hg hF hL hb
          (hrec i hil (le_refl _)) _ pinsP hseq hpins ⟨_, hdk⟩ hvi))
      (fun a w s' C' hq => ?_)) (fun t ht => ht) (fun _ w _ st ⟨_, h⟩ => h)
    rcases hq with ⟨ha, hw, hs', H, hC, hpH⟩ | ⟨ha, hw, fe', EH, envM, tblM, H, hrun, hC, hpH, hokN, hgt, hfl, hlp⟩
    · -- a stop: return
      subst hw hC
      subst s'
      refine specR_mono (specR_keep (claimEv_keeps' i a) (R := fun _ w _ st => ClaimEv st.ffi.ioEvents st.be i a →
        JobsPost pinsP dsP rs.length i () w s st) ?_) (fun t ht => ht) (fun _ w _ st ⟨h1, h2⟩ => h1 h2)
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      refine specR_returnI _ 0 rfl (fun t ht hcl => ⟨[a], fun k hk => ?_, fun k hk => ?_,
        fun k hk => absurd hk (by simp), fun k hk h1 => ?_⟩)
      · obtain rfl : k = 0 := by simpa using hk
        simpa using hcl
      · rcases Nat.eq_zero_or_pos k with rfl | hpos
        · exact Or.inl (by simp)
        · exact Or.inr ⟨0, hpos, by simp, by simp; omega, by simp; omega⟩
      · obtain rfl : k = 0 := by simpa using hk
        simp at h1; omega
    · -- the next position
      subst hw hC
      have hrun' : ConPanqueque.Bridge.jobStep .verified pins (a == 1) C.fe (rs.map Prod.snd)[i] s = .ok (fe', s') := by
        rw [hrsi]; exact hrun
      obtain ⟨hinv', hclaim⟩ := ConPanqueque.Bridge.jobStep_inv hil' ⟨hseq, hval, hpins, hden⟩ hrun'
      have hoff : s.store.scratchOn = false := by
        rw [jobStep_eq] at hrun
        obtain ⟨u0, s0, h0, -⟩ := AM.bind_ok hrun
        exact (ConPanqueque.Bridge.requireOff_ok h0).1
      have hSt' : (StoreWF C.St ∧ C.St.scratchOn = false) ∨ C.St = s'.store := by
        rcases hSt with h | e
        · exact Or.inl h
        · rw [e]; exact Or.inl ⟨hseq.state.wf, hoff⟩
      refine specR_mono (specR_keep (claimEv_keeps' i a) (R := fun _ w _ st => ClaimEv st.ffi.ioEvents st.be i a →
        JobsPost pinsP dsP rs.length i () w s st) ?_) (fun t ht => ht) (fun _ w _ st ⟨h1, h2⟩ => h1 h2)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_mono (specR_callRetP (C := ctxNewT C fe' EH envM tblM H) joR fJobs joParams
        [vv foP, .op .add [vv foI, .const 1], vv foN, vv foS] joBody
        [cellA C ob, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 rs.length, wS] (by decide) rfl (by decide)
        (jobsCodes_new hc (hlp.trans hL.symm) EH envM tblM H).jobs
        ⟨by simp +decide [sev, Env.get, joParams, ctxEnv],
          by simp +decide [sev, Env.get, joParams, ctxEnv]; exact word_add1_eq i,
          by simp +decide [sev, Env.get, joParams, ctxEnv], by simp +decide [sev, Env.get, joParams, ctxEnv], trivial⟩
        (JobsPost pinsP dsP rs.length (i + 1)) (jobsPost_mono pinsP dsP _ _)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu joParams _ rfl hlk)
          (ih (i + 1) (ctxNewT C fe' EH envM tblM H) s' hokN (jobsCodes_new hc (hlp.trans hL.symm) EH envM tblM H) (by ctx_tr hfr)
            (scrLay_new hsl fe' EH envM tblM H) hHB hSt' (hS.imp id (setsRep_mono hpH pins wS)) hA hs hpl
            hgt hfl hlp (blkAt_mono hb hpH) (fun j hj hij => recOK_new (hrec j hj (by omega)) hpH) (by omega)
            (by omega) hinv')))
        (fun t ht => ht) (fun _ w _ st hJ hcl => ?_)
      obtain ⟨as, h1, h2, h3, h4⟩ := hJ
      refine ⟨a :: as, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk hk1 hall => ?_⟩
      · cases k with
        | zero => simpa using hcl
        | succ k => simpa [show i + (k + 1) = i + 1 + k by omega] using h1 k (by simpa using hk)
      · cases k with
        | zero => exact Or.inl (by simp)
        | succ k =>
          rcases h2 k (by omega) with h | ⟨j, hj, hjl, hj0, hj1⟩
          · exact Or.inl (by simp; omega)
          · exact Or.inr ⟨j + 1, by omega, by simp; omega, by simpa using hj0, by simpa using hj1⟩
      · cases k with
        | zero => simp; omega
        | succ k => simpa using h3 k (by simpa using hk)
      · cases k with
        | zero =>
          have ha1 : a = 1 := by simpa using hk1
          exact hclaim (by simp [ha1]) (fun j hj => hall j (by omega))
        | succ k =>
          have := h4 k (by simpa using hk) (by simpa using hk1)
            (fun j hj => hall j (by omega))
          simpa [show i + 1 + k + 1 = i + (k + 1) + 1 by omega] using this

end

end ConPanqueque.T.Decl
