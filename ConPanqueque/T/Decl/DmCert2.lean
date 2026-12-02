import ConPanqueque.T.Decl.DmCert
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# The division family's certificates: guards and checks

con-ron's `divModCertGuard`, `divModCertsGuardGo`, `divModCertApplied`, `checkDivModCerts` and
`checkTypePins`.
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.WC
open ConPanqueque.V.Enc

/-! ## `divModCertGuard` -/

def cgH := ofString "cg_h"
def cgE := ofString "cg_e"
def cgP := ofString "cg_p"
def cgX := ofString "cg_x"
def cgR := ofString "cg_r"
def cgL := ofString "cg_l"
def cgZ := ofString "cg_z"
def fCg := ofString "divModCertGuard"
def cgParams : List MlS := [npN, npV, cgH, cgE, cgP]
def cgLocals : List MlS := [cgX, cgR, cgL, cgZ]

/-- One certificate's guards: the operation `npN`, its value `npV`, the statement's hypotheses `cgH` and
equation `cgE`, the proof `cgP`. -/
def cgBody (C : Ctx) : ProgHOL 64 := prologue cgLocals
  (callX cgX fSa [cwfE, vv cgP, vv npN, vv npV]
  (callX cgR ExM.fLBB [cwfE, .const 0, vv cgX]
  (.ite (.cmp .equal (vv cgR) (.const 0)) (.return (.const 0))
  (callX cgR ExM.fHasFvar [cwfE, vv cgX]
  (.ite (.cmp .notEqual (vv cgR) (.const 0)) (.return (.const 0))
  (alloc1 C cgZ (.const 0)
  (callX cgR fAt [vv cgX, vv cgZ, .const 0]
  (.ite (.cmp .equal (vv cgR) (.const 0)) (.return (.const 0))
  (callX cgR fCrff [vv cgX]
  (.ite (.cmp .equal (vv cgR) (.const 0)) (.return (.const 0))
  (callX cgL fSl [vv npN, vv npV, vv cgH]
  (callX cgR fCra [vv cgL]
  (.ite (.cmp .equal (vv cgR) (.const 0)) (.return (.const 0))
  (callX cgX fSub [cwfE, vv cgE, vv npN, vv npV]
  (callX cgR fCrff [vv cgX] (.return (vv cgR)))))))))))))))))

structure CgCodes (C : Ctx) : Prop where
  gg : GgCodes C
  sa : SaCodes C
  sl : SlCodes C
  cra : C.code.lookup fCra = some ([eqW].map (fun p => (p, ShapeHOL.one)), craBody, .one)
  self : C.code.lookup fCg = some (cgParams.map (fun p => (p, ShapeHOL.one)), cgBody C, .one)

section
variable {σ : Type}

theorem cg_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ cgLocals → (ctxEnv C ++ cgParams.zip vals).get x = none :=
  Knot.params_none C cgLocals cgParams vals (by decide) (by decide)

/-- **`divModCertGuard`**. -/
theorem cg_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : CgCodes C) (c : NIdx)
    (v : EIdx) (hs : List EIdx) (wh : BitVec 64) (e pr : EIdx) (H : List (BitVec 64)) (s : AState) (hp : C.H <+: H)
    (hl : EList C.HB H wh hs) :
    SpecR (σ := σ) (Pre (ctxH C H) s (cgParams.zip [Enc.idxW c, Enc.idxW v, wh, Enc.idxW e, Enc.idxW pr])) (cgBody C) s
      (divModCertGuard C.fe c v hs e pr) (PostB (ctxH C H)) := by
  refine specR_prologue (postB_locals _) (cg_none _ _) ?_
  have hokH := ctxOK_H hok H
  unfold divModCertGuard
  refine ILP.callE_spec cgX fSa sbParams [cwfE, vv cgP, vv npN, vv npV] (saBody (ctxH C H))
    [BitVec.ofNat 64 coreWalkFuel, Enc.idxW pr, Enc.idxW c, Enc.idxW v] (by decide) rfl (by decide) hc.sa.self
    ⟨rfl, by simp +decide [sev, Env.get, cgParams, ctxEnv], by simp +decide [sev, Env.get, cgParams, ctxEnv],
      by simp +decide [sev, Env.get, cgParams, ctxEnv], trivial⟩
    (sa_spec ra (ctxH C H) hokH (by ctx_tr hc.sa) c v _ CV.coreWalkFuel_lt s pr) (fun p s0 => ?_)
  refine specR_lbbI hokH (by ctx_tr hc.gg) cgR (vv cgX) p (by decide) (by simp +decide [Env.get]) (fun b1 s1 H1 hp1 => ?_)
  cases b1
  · refine specR_ifI _ 1 (by simp +decide [sev, Env.get, boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
    exact specR_retF H1 hp1
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get, boolW]) (fun h => absurd rfl h) (fun _ => ?_)
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  have hok1 := ctxOK_H hok H1
  refine specR_hfI hok1 (by ctx_tr hc.gg) cgR (vv cgX) p (by decide) (by simp +decide [Env.get]) (fun b2 s2 H2 hp2 => ?_)
  cases b2
  swap
  · refine specR_ifI _ 1 (by simp +decide [sev, Env.get, boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
    exact specR_retF H2 (hp1.trans hp2)
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get, boolW]) (fun h => absurd rfl h) (fun _ => ?_)
  simp only [Bool.false_eq_true, ite_false]
  have hok2 := ctxOK_H hok H2
  refine specR_alloc1I hok2 cgZ (.const 0) 0 (by decide) (fun _ => rfl) (fun H3 ws hp3 hws => ?_)
  have g0 := img1_get H3 ws (0 : BitVec 64) hws
  have h3 := img1_prefix H3 ws (0 : BitVec 64) hws
  set H4 := (H3 ++ ws).set H3.length (0 : BitVec 64) with hH4
  have hp24 : H2 <+: H4 := (hp3 : H2 <+: H3).trans h3
  have hL : LpsAt (ctxH C H4) s2 H3.length ([] : List NIdx) [] :=
    ⟨⟨by show H4[H3.length]? = _; simpa using g0, fun i hi => absurd hi (by simp)⟩, rfl,
      fun j hj => absurd hj (by simp), by simp⟩
  have hok4 := ctxOK_H hok H4
  refine specR_boolCall (C := ctxH C H4) cgR fAt atParams [vv cgX, vv cgZ, .const 0] atBody
    [Enc.idxW p, cellA C H3.length, BitVec.ofNat 64 0] (by decide) rfl (by decide) hc.gg.atc
    ⟨by simp +decide [Env.get], by simp +decide [Env.get]; rfl, rfl, trivial⟩
    (at_spec (ctxH C H4) hok4 (by ctx_tr hc.gg.al) s2 p hL) (fun b3 s3 H5 hp5 => ?_)
  have hp15 : H <+: H5 := hp1.trans (hp2.trans (hp24.trans hp5))
  cases b3
  · refine specR_ifI _ 1 (by simp +decide [sev, Env.get, boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
    exact specR_retF (C := ctxH C H) H5 hp15
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get, boolW]) (fun h => absurd rfl h) (fun _ => ?_)
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  have hok5 := ctxOK_H hok H5
  refine specR_crffI hok5 (by ctx_tr hc.gg) cgR (vv cgX) p (by decide) (by simp +decide [Env.get])
    (fun b4 s4 H6 hp6 => ?_)
  have hp16 : H <+: H6 := hp15.trans hp6
  cases b4
  · refine specR_ifI _ 1 (by simp +decide [sev, Env.get, boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
    exact specR_retF (C := ctxH C H) H6 hp16
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get, boolW]) (fun h => absurd rfl h) (fun _ => ?_)
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  have hok6 := ctxOK_H hok H6
  refine specR_callNIH (C := ctxH C H6) cgL fSl slParams [vv npN, vv npV, vv cgH] (slBody (ctxH C H))
    [Enc.idxW c, Enc.idxW v, wh] (by decide) rfl (by decide) (by have := hc.sl.self; ctx_tr this)
    ⟨by simp +decide [sev, Env.get, cgParams, ctxEnv], by simp +decide [sev, Env.get, cgParams, ctxEnv],
      by simp +decide [sev, Env.get, cgParams, ctxEnv], trivial⟩
    (PostEL (ctxH (ctxH C H) H6)) (fun L' w _ H' => EList C.HB H' w L')
    (fun L' w s' st ⟨H', hp', hl', hsr⟩ => ⟨H', hp', hl', hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu slParams _ rfl hlk)
      (sl_spec ra (ctxH C H) hokH (by ctx_tr hc.sl) c v hs wh H6 s4 hp16 (eList_mono hp16 hs wh hl)))
    (fun L' wL s5 H7 hp7 hl7 => ?_)
  have hok7 := ctxOK_H hok H7
  refine specR_boolCall (C := ctxH C H7) cgR fCra [eqW] [vv cgL] craBody [wL] (by decide) rfl (by decide) hc.cra
    ⟨by simp +decide [sev, Env.get], trivial⟩
    (cra_spec (ctxH C H7) hok7 (by ctx_tr hc.gg) hc.cra L' wL H7 s5 (List.prefix_refl _) hl7)
    (fun b5 s6 H8 hp8 => ?_)
  have hp18 : H <+: H8 := hp16.trans (hp7.trans hp8)
  cases b5
  · refine specR_ifI _ 1 (by simp +decide [sev, Env.get, boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
    exact specR_retF (C := ctxH C H) H8 hp18
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get, boolW]) (fun h => absurd rfl h) (fun _ => ?_)
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  have hok8 := ctxOK_H hok H8
  refine ILP.callE_spec cgX fSub sbParams [cwfE, vv cgE, vv npN, vv npV] (sbBody (ctxH C H8))
    [BitVec.ofNat 64 coreWalkFuel, Enc.idxW e, Enc.idxW c, Enc.idxW v] (by decide) rfl (by decide)
    (by have := hc.sl.sb.self; ctx_tr this)
    ⟨rfl, by simp +decide [sev, Env.get, cgParams, ctxEnv], by simp +decide [sev, Env.get, cgParams, ctxEnv],
      by simp +decide [sev, Env.get, cgParams, ctxEnv], trivial⟩
    (sb_spec ra (ctxH C H8) hok8 (by ctx_tr hc.sl.sb) c v _ CV.coreWalkFuel_lt s6 e) (fun e' s7 => ?_)
  refine specR_congr (m' := constsResolveFFast (ctxH C H8).fe e' >>= fun b => pure b) (by simp; rfl) ?_
  refine specR_crffI hok8 (by ctx_tr hc.gg) cgR (vv cgX) e' (by decide) (by simp +decide [Env.get])
    (fun b6 s8 H9 hp9 => ?_)
  exact specR_returnI _ (boolW b6) (by simp +decide [Env.get]) (fun t ht =>
    ⟨H9, hp18.trans hp9, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

/-! ## `divModCertsGuardGo` -/

def fCgs := ofString "divModCertsGuard"
def cgsParams : List MlS := [npN, npV, eqW, cgP]
def cgsLocals : List MlS := [sbA, sbB, sbC, sbX, sbY, sbZ]

def cgsBody : ProgHOL 64 := prologue cgsLocals
  (.ite (.cmp .equal (vv eqW) (.const 0)) (.return (.const 1))
  (.ite (.cmp .equal (vv cgP) (.const 0)) (.return (.const 1))
  (.seq (.assign .local sbA (.load .one (vv eqW)))
  (.seq (.assign .local sbB (.load .one (.op .add [vv eqW, .const 8])))
  (.seq (.assign .local sbC (.load .one (vv cgP)))
  (callX sbX fCg [vv npN, vv npV, vv sbA, vv sbB, vv sbC]
  (.ite (.cmp .equal (vv sbX) (.const 0)) (.return (.const 0))
  (.seq (.assign .local sbY (.load .one (.op .add [vv eqW, .const 16])))
  (.seq (.assign .local sbZ (.load .one (.op .add [vv cgP, .const 8])))
  (callX sbX fCgs [vv npN, vv npV, vv sbY, vv sbZ] (.return (vv sbX))))))))))))

section
variable {σ : Type}

theorem cgs_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ cgsLocals → (ctxEnv C ++ cgsParams.zip vals).get x = none :=
  Knot.params_none C cgsLocals cgsParams vals (by decide) (by decide)

/-- **`divModCertsGuardGo`**. -/
theorem cgs_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : CgCodes C)
    (hcs : C.code.lookup fCgs = some (cgsParams.map (fun p => (p, ShapeHOL.one)), cgsBody, .one)) (c : NIdx) (v : EIdx) :
    ∀ (L : List (List EIdx × EIdx)) (P : List EIdx) (w wp : BitVec 64) (H : List (BitVec 64)) (s : AState),
      C.H <+: H → StList C.HB H w L → EList C.HB H wp P →
      SpecR (σ := σ) (Pre (ctxH C H) s (cgsParams.zip [Enc.idxW c, Enc.idxW v, w, wp])) cgsBody s
        (divModCertsGuardGo C.fe c v L P) (PostB (ctxH C H))
  | [], P, w, wp, H, s, hp, hl, _ => by
    refine specR_prologue (postB_locals _) (cgs_none _ _) ?_
    simp only [StList] at hl; subst hl
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, cgsParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    simp only [divModCertsGuardGo]
    exact specR_returnI _ 1 rfl (fun t ht => ⟨H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | (hs, e) :: L, [], w, wp, H, s, hp, hl, hP => by
    obtain ⟨o, wh, w', rfl, h0, hh, h1, h2, hL⟩ := hl
    simp only [EList] at hP; subst hP
    refine specR_prologue (postB_locals _) (cgs_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hol : o < H.length := (List.getElem?_eq_some_iff.mp h0).1
    have hHN' : H.length ≤ C.HN := hHN
    have hne : cellA C o ≠ 0 := ExSP.cellA_ne0 C hok o (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, cgsParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
      (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, cgsParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    simp only [divModCertsGuardGo]
    exact specR_returnI _ 1 rfl (fun t ht => ⟨H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | (hs, e) :: L, pr :: P, w, wp, H, s, hp, hl, hP => by
    obtain ⟨o, wh, w', rfl, h0, hh, h1, h2, hL⟩ := hl
    obtain ⟨op, wp', rfl, hp0, hq1, hPL⟩ := hP
    refine specR_prologue (postB_locals _) (cgs_none _ _) ?_
    have hokH := ctxOK_H hok H
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hol : o < H.length := (List.getElem?_eq_some_iff.mp h0).1
    have hopl : op < H.length := (List.getElem?_eq_some_iff.mp hp0).1
    have hHN' : H.length ≤ C.HN := hHN
    have hne : cellA C o ≠ 0 := ExSP.cellA_ne0 C hok o (by omega)
    have hnep : cellA C op ≠ 0 := ExSP.cellA_ne0 C hok op (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, cgsParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
      (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, cgsParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hnep)
      (fun h => absurd rfl h) (fun _ => ?_)
    refine UD.specR_heapLoadI' (C := ctxH C H) sbA (vv eqW) o _ h0 (by decide)
      (by simp +decide [sev, Env.get, cgsParams, ctxEnv]; rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) sbB _ (o + 1) _ h1 (by decide)
      (by simp +decide [sev, Env.get, cgsParams, ctxEnv]; exact cellA_add8 C o) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) sbC (vv cgP) op _ hp0 (by decide)
      (by simp +decide [sev, Env.get, cgsParams, ctxEnv]; rfl) ?_
    simp only [divModCertsGuardGo]
    refine specR_boolCall (C := ctxH C H) sbX fCg cgParams [vv npN, vv npV, vv sbA, vv sbB, vv sbC] (cgBody C)
      [Enc.idxW c, Enc.idxW v, wh, Enc.idxW e, Enc.idxW pr] (by decide) rfl (by decide) (by have := hc.self; ctx_tr this)
      ⟨by simp +decide [sev, Env.get, cgsParams, ctxEnv], by simp +decide [sev, Env.get, cgsParams, ctxEnv],
        by simp +decide [sev, Env.get], by simp +decide [sev, Env.get], by simp +decide [sev, Env.get], trivial⟩
      (cg_spec ra C hok hc c v hs wh e pr H s hp hh) (fun b s1 H1 hp1 => ?_)
    cases b
    · refine specR_ifI _ 1 (by simp +decide [sev, Env.get, boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
      exact specR_retF H1 hp1
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, boolW]) (fun h => absurd rfl h) (fun _ => ?_)
    simp only [ite_true]
    refine UD.specR_heapLoadI' (C := ctxH (ctxH C H) H1) sbY _ (o + 2) _ (get_prefix h2 hp1) (by decide)
      (by simp +decide [sev, Env.get, cgsParams, ctxEnv]; exact cellA_add_ofNat C o 2) ?_
    refine UD.specR_heapLoadI' (C := ctxH (ctxH C H) H1) sbZ _ (op + 1) _ (get_prefix hq1 hp1) (by decide)
      (by simp +decide [sev, Env.get, cgsParams, ctxEnv]; exact cellA_add8 C op) ?_
    refine specR_congr (m' := divModCertsGuardGo C.fe c v L P >>= fun x => pure x) (by simp) ?_
    refine specR_callNIH (C := ctxH C H1) sbX fCgs cgsParams [vv npN, vv npV, vv sbY, vv sbZ] cgsBody
      [Enc.idxW c, Enc.idxW v, w', wp'] (by decide) rfl (by decide) hcs
      ⟨by simp +decide [sev, Env.get, cgsParams, ctxEnv], by simp +decide [sev, Env.get, cgsParams, ctxEnv],
        by simp +decide [sev, Env.get], by simp +decide [sev, Env.get], trivial⟩
      (PostB (ctxH C H1)) (fun b w _ _ => w = boolW b)
      (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu cgsParams _ rfl hlk)
        (cgs_spec ra C hok hc hcs c v L P w' wp' H1 s1 (hp.trans hp1) (stList_mono hp1 L w' hL)
          (eList_mono hp1 P wp' hPL)))
      (fun b w s2 H2 hp2 hw => ?_)
    subst hw
    exact specR_returnI _ _ (by simp +decide [sev, Env.get]) (fun t ht => ⟨H2, hp1.trans hp2, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Decl
