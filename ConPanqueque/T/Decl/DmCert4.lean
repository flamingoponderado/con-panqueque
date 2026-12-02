import ConPanqueque.T.Decl.DmCert3
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# The division family's certificate checks: the loops

con-ron's `checkDivModCerts` and `checkTypePins`, by the knot's `inferTypeCore` and `isDefEqCore`.
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.WC
open ConPanqueque.V.Enc

/-! ## `checkDivModCerts` -/

def fCc := ofString "checkDivModCerts"
def ccLocals : List MlS := [sbA, sbB, sbC, sbX, sbY, sbZ, sbW]

def ccBody : ProgHOL 64 := prologue ccLocals
  (.ite (.cmp .equal (vv eqW) (.const 0))
    (.ite (.cmp .equal (vv cgP) (.const 0)) (.return (.const 1)) (.return (.const 0)))
  (.ite (.cmp .equal (vv cgP) (.const 0)) (.return (.const 0))
  (.seq (.assign .local sbA (.load .one (vv eqW)))
  (.seq (.assign .local sbB (.load .one (.op .add [vv eqW, .const 8])))
  (.seq (.assign .local sbC (.load .one (vv cgP)))
  (callX sbX fCg [vv npN, vv npV, vv sbA, vv sbB, vv sbC]
  (.ite (.cmp .equal (vv sbX) (.const 0)) (.return (.const 0))
  (callX sbX fSa [cwfE, vv sbC, vv npN, vv npV]
  (callX sbY fSl [vv npN, vv npV, vv sbA]
  (callX sbZ fAppl [vv sbX, vv sbY]
  (callX sbW fI [.const (BitVec.ofNat 64 checkFuel), .const 4, vv sbZ]
  (callX sbX fSub [cwfE, vv sbB, vv npN, vv npV]
  (callX sbY fD [.const (BitVec.ofNat 64 checkFuel), .const 4, vv sbW, vv sbX]
  (.ite (.cmp .equal (vv sbY) (.const 0)) (.return (.const 0))
  (.seq (.assign .local sbA (.load .one (.op .add [vv eqW, .const 16])))
  (.seq (.assign .local sbB (.load .one (.op .add [vv cgP, .const 8])))
  (callX sbX fCc [vv npN, vv npV, vv sbA, vv sbB] (.return (vv sbX)))))))))))))))))))

structure CcCodes (mode : ConLeche.CheckMode) (C : Ctx) : Prop where
  cg : CgCodes C
  ap : ApplCodes C
  k : KCodes C Comp.kBodies
  ac : Comp.AllCodes mode C
  appl : C.code.lookup fAppl = some (applParams.map (fun p => (p, ShapeHOL.one)), applBody C, .one)
  self : C.code.lookup fCc = some (cgsParams.map (fun p => (p, ShapeHOL.one)), ccBody, .one)

section
variable {σ : Type}

theorem cc_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ ccLocals → (ctxEnv C ++ cgsParams.zip vals).get x = none :=
  Knot.params_none C ccLocals cgsParams vals (by decide) (by decide)

set_option maxHeartbeats 4000000 in
/-- **`checkDivModCerts`**. -/
theorem cc_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (C : Ctx) (hok : CtxOK C)
    (hc : CcCodes mode C) (hs0 : C.side = false) (c : NIdx) (v : EIdx) :
    ∀ (L : List (List EIdx × EIdx)) (P : List EIdx) (w wp : BitVec 64) (H : List (BitVec 64)) (s : AState),
      C.H <+: H → StList C.HB H w L → EList C.HB H wp P →
      SpecR (σ := σ) (Pre (ctxH C H) s (cgsParams.zip [Enc.idxW c, Enc.idxW v, w, wp])) ccBody s
        (checkDivModCerts mode C.fe c v L P) (PostB (ctxH C H))
  | [], P, w, wp, H, s, hp, hl, hP => by
    refine specR_prologue (postB_locals _) (cc_none _ _) ?_
    simp only [StList] at hl; subst hl
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, cgsParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    match P, wp, hP with
    | [], wp, hP =>
      simp only [EList] at hP; subst hP
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get, cgsParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      simp only [checkDivModCerts]
      exact specR_returnI _ 1 rfl (fun t ht => ⟨H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    | pr :: P, wp, hP =>
      obtain ⟨op, wp', rfl, hp0, -, -⟩ := hP
      have hopl : op < H.length := (List.getElem?_eq_some_iff.mp hp0).1
      have hHN' : H.length ≤ C.HN := hHN
      have hnep : cellA C op ≠ 0 := ExSP.cellA_ne0 C hok op (by omega)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, cgsParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hnep)
        (fun h => absurd rfl h) (fun _ => ?_)
      simp only [checkDivModCerts]
      exact specR_returnI _ 0 rfl (fun t ht => ⟨H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | (hs, e) :: L, P, w, wp, H, s, hp, hl, hP => by
    obtain ⟨o, wh, w', rfl, h0, hh, h1, h2, hL⟩ := hl
    refine specR_prologue (postB_locals _) (cc_none _ _) ?_
    have hokH := ctxOK_H hok H
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hol : o < H.length := (List.getElem?_eq_some_iff.mp h0).1
    have hHN' : H.length ≤ C.HN := hHN
    have hne : cellA C o ≠ 0 := ExSP.cellA_ne0 C hok o (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, cgsParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
      (fun h => absurd rfl h) (fun _ => ?_)
    match P, wp, hP with
    | [], wp, hP =>
      simp only [EList] at hP; subst hP
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get, cgsParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      simp only [checkDivModCerts]
      exact specR_returnI _ 0 rfl (fun t ht => ⟨H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    | pr :: P, wp, hP =>
      obtain ⟨op, wp', rfl, hp0, hq1, hPL⟩ := hP
      have hopl : op < H.length := (List.getElem?_eq_some_iff.mp hp0).1
      have hnep : cellA C op ≠ 0 := ExSP.cellA_ne0 C hok op (by omega)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, cgsParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hnep)
        (fun h => absurd rfl h) (fun _ => ?_)
      refine UD.specR_heapLoadI' (C := ctxH C H) sbA (vv eqW) o _ h0 (by decide)
        (by simp +decide [sev, Env.get, cgsParams, ctxEnv]; rfl) ?_
      refine UD.specR_heapLoadI' (C := ctxH C H) sbB _ (o + 1) _ h1 (by decide)
        (by simp +decide [sev, Env.get, cgsParams, ctxEnv]; exact cellA_add8 C o) ?_
      refine UD.specR_heapLoadI' (C := ctxH C H) sbC (vv cgP) op _ hp0 (by decide)
        (by simp +decide [sev, Env.get, cgsParams, ctxEnv]; rfl) ?_
      simp only [checkDivModCerts]
      refine specR_boolCall (C := ctxH C H) sbX fCg cgParams [vv npN, vv npV, vv sbA, vv sbB, vv sbC] (cgBody C)
        [Enc.idxW c, Enc.idxW v, wh, Enc.idxW e, Enc.idxW pr] (by decide) rfl (by decide)
        (by have := hc.cg.self; ctx_tr this)
        ⟨by simp +decide [sev, Env.get, cgsParams, ctxEnv], by simp +decide [sev, Env.get, cgsParams, ctxEnv],
          by simp +decide [sev, Env.get], by simp +decide [sev, Env.get], by simp +decide [sev, Env.get], trivial⟩
        (cg_spec ra C hok hc.cg c v hs wh e pr H s hp hh) (fun b s1 H1 hp1 => ?_)
      cases b
      · refine specR_ifI _ 1 (by simp +decide [sev, Env.get, boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
        simp only [Bool.false_eq_true, ite_false]
        exact specR_retF H1 hp1
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, boolW]) (fun h => absurd rfl h) (fun _ => ?_)
      simp only [ite_true]
      have hok1 := ctxOK_H hok H1
      have hp01 : C.H <+: H1 := hp.trans hp1
      refine ILP.callE_spec sbX fSa sbParams [cwfE, vv sbC, vv npN, vv npV] (saBody (ctxH C H1))
        [BitVec.ofNat 64 coreWalkFuel, Enc.idxW pr, Enc.idxW c, Enc.idxW v] (by decide) rfl (by decide)
        (by have := hc.cg.sa.self; ctx_tr this)
        ⟨rfl, by simp +decide [sev, Env.get], by simp +decide [sev, Env.get, cgsParams, ctxEnv],
          by simp +decide [sev, Env.get, cgsParams, ctxEnv], trivial⟩
        (sa_spec ra (ctxH C H1) hok1 (by ctx_tr hc.cg.sa) c v _ CV.coreWalkFuel_lt s1 pr) (fun p s2 => ?_)
      refine specR_callNIH (C := ctxH C H1) sbY fSl slParams [vv npN, vv npV, vv sbA] (slBody C)
        [Enc.idxW c, Enc.idxW v, wh] (by decide) rfl (by decide) hc.cg.sl.self
        ⟨by simp +decide [sev, Env.get, cgsParams, ctxEnv], by simp +decide [sev, Env.get, cgsParams, ctxEnv],
          by simp +decide [sev, Env.get], trivial⟩
        (PostEL (ctxH C H1)) (fun L' w _ H' => EList C.HB H' w L')
        (fun L' w s' st ⟨H', hp', hl', hsr⟩ => ⟨H', hp', hl', hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu slParams _ rfl hlk)
          (sl_spec ra C hok hc.cg.sl c v hs wh H1 s2 hp01 (eList_mono hp1 hs wh hh)))
        (fun hs' wL s3 H2 hp2 hl2 => ?_)
      have hok2 := ctxOK_H hok H2
      refine ILP.callE_spec sbZ fAppl applParams [vv sbX, vv sbY] (applBody (ctxH C H2))
        [Enc.idxW p, wL] (by decide) rfl (by decide) (by have := hc.appl; ctx_tr this)
        ⟨by simp +decide [sev, Env.get], by simp +decide [sev, Env.get], trivial⟩
        (appl_spec ra (ctxH C H2) hok2 (by ctx_tr hc.ap) s3 p hs' wL hl2) (fun ap s4 => ?_)
      have hk2 := kcodes_H hc.k H2
      refine Big.specR_callKC (C := ctxH C H2) sbW fI kParams [.const (BitVec.ofNat 64 checkFuel), .const 4, vv sbZ]
        (inferE (ctxH C H2) fIB) [BitVec.ofNat 64 checkFuel, BitVec.ofNat 64 4, Enc.idxW ap] (by decide) rfl
        (by decide) hk2.ei ⟨rfl, rfl, by simp +decide [Env.get], trivial⟩
        (Comp.inferTop ra mode hok2 hk2 (allCodes_H hc.ac H2) hs0 s4 4 (by decide) ap) (fun tp s5 H3 hp3 _ => ?_)
      have hok3 := ctxOK_H hok H3
      refine ILP.callE_spec sbX fSub sbParams [cwfE, vv sbB, vv npN, vv npV] (sbBody (ctxH C H3))
        [BitVec.ofNat 64 coreWalkFuel, Enc.idxW e, Enc.idxW c, Enc.idxW v] (by decide) rfl (by decide)
        (by have := hc.cg.sl.sb.self; ctx_tr this)
        ⟨rfl, by simp +decide [sev, Env.get], by simp +decide [sev, Env.get, cgsParams, ctxEnv],
          by simp +decide [sev, Env.get, cgsParams, ctxEnv], trivial⟩
        (sb_spec ra (ctxH C H3) hok3 (by ctx_tr hc.cg.sl.sb) c v _ CV.coreWalkFuel_lt s5 e) (fun rhs s6 => ?_)
      have hk3 := kcodes_H hc.k H3
      refine specR_callCB (C := ctxH C H3) sbY fD dParams [.const (BitVec.ofNat 64 checkFuel), .const 4, vv sbW, vv sbX]
        (dE (ctxH C H3)) [BitVec.ofNat 64 checkFuel, BitVec.ofNat 64 4, Enc.idxW tp, Enc.idxW rhs] (by decide) rfl
        (by decide) hk3.ed ⟨rfl, rfl, by simp +decide [Env.get], by simp +decide [Env.get], trivial⟩
        (Comp.defeqTop ra mode hok3 hk3 (allCodes_H hc.ac H3) hs0 s6 4 (by decide) tp rhs) (fun d s7 H4 hp4 _ => ?_)
      have hp14 : H <+: H4 := hp1.trans (hp2.trans (hp3.trans hp4))
      cases d
      · refine specR_ifI _ 1 (by simp +decide [sev, Env.get, boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
        simp only [Bool.false_eq_true, ite_false]
        exact specR_retF (C := ctxH C H) H4 hp14
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, boolW]) (fun h => absurd rfl h) (fun _ => ?_)
      simp only [ite_true]
      refine UD.specR_heapLoadI' (C := ctxH (ctxH C H3) H4) sbA _ (o + 2) _ (get_prefix h2 hp14) (by decide)
        (by simp +decide [sev, Env.get, cgsParams, ctxEnv]; exact cellA_add_ofNat C o 2) ?_
      refine UD.specR_heapLoadI' (C := ctxH (ctxH C H3) H4) sbB _ (op + 1) _ (get_prefix hq1 hp14) (by decide)
        (by simp +decide [sev, Env.get, cgsParams, ctxEnv]; exact cellA_add8 C op) ?_
      refine specR_congr (m' := checkDivModCerts mode C.fe c v L P >>= fun x => pure x) (by simp) ?_
      refine specR_callNIH (C := ctxH C H4) sbX fCc cgsParams [vv npN, vv npV, vv sbA, vv sbB] ccBody
        [Enc.idxW c, Enc.idxW v, w', wp'] (by decide) rfl (by decide) hc.self
        ⟨by simp +decide [sev, Env.get, cgsParams, ctxEnv], by simp +decide [sev, Env.get, cgsParams, ctxEnv],
          by simp +decide [sev, Env.get], by simp +decide [sev, Env.get], trivial⟩
        (PostB (ctxH C H4)) (fun b w _ _ => w = boolW b)
        (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu cgsParams _ rfl hlk)
          (cc_spec ra mode C hok hc hs0 c v L P w' wp' H4 s7 (hp.trans hp14) (stList_mono hp14 L w' hL)
            (eList_mono hp14 P wp' hPL)))
        (fun b w s8 H5 hp5 hw => ?_)
      subst hw
      exact specR_returnI _ _ (by simp +decide [sev, Env.get]) (fun t ht => ⟨H5, hp14.trans hp5, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

/-! ## `checkTypePins` -/

def fCtp := ofString "checkTypePins"
def ctpLocals : List MlS := [sbA, sbB, sbX, sbZ, tpW, tpQ]

def ctpRest : ProgHOL 64 :=
  callX sbX fD [.const (BitVec.ofNat 64 checkFuel), .const 0, vv sbX, vv sbB]
  (.ite (.cmp .equal (vv sbX) (.const 0)) (.return (.const 0))
  (.seq (.assign .local sbZ (.load .one (.op .add [vv eqW, .const 16])))
  (callX sbX fCtp [vv sbZ] (.return (vv sbX)))))

def ctpBody (C : Ctx) : ProgHOL 64 := prologue ctpLocals
  (.ite (.cmp .equal (vv eqW) (.const 0)) (.return (.const 1))
  (.seq (.assign .local sbA (.load .one (vv eqW)))
  (.seq (.assign .local sbB (.load .one (.op .add [vv eqW, .const 8])))
  (envFindP C tpW (vv sbA)
  (.ite (.cmp .equal (vv tpW) (.const 0))
    (.seq (.assign .local sbZ (.load .one (.const (ecell C (C.PO + pinCount + 1)))))
      (callX sbX fInternSort [vv sbZ] ctpRest))
    (.seq (.assign .local tpQ (.op .sub [vv tpW, .const 1]))
    (.seq (.assign .local sbX (.load .one (.op .add [vv tpQ, .const 24]))) ctpRest)))))))

structure CtpCodes (mode : ConLeche.CheckMode) (C : Ctx) : Prop where
  k : KCodes C Comp.kBodies
  ac : Comp.AllCodes mode C
  srt : C.code.lookup fInternSort = some ([(lEu, .one)], sortBody, .one)
  self : C.code.lookup fCtp = some ([eqW].map (fun p => (p, ShapeHOL.one)), ctpBody C, .one)

section
variable {σ : Type}

theorem ctp_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ ctpLocals → (ctxEnv C ++ [eqW].zip vals).get x = none :=
  Knot.params_none C ctpLocals [eqW] vals (by decide) (by decide)

/-- **`checkTypePins`**. -/
theorem ctp_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (C : Ctx) (hok : CtxOK C)
    (hc : CtpCodes mode C) (hs0 : C.side = false) :
    ∀ (L : List (NIdx × EIdx)) (w : BitVec 64) (H : List (BitVec 64)) (s : AState), C.H <+: H →
      TPList C.HB H w L →
      SpecR (σ := σ) (Pre (ctxH C H) s [(eqW, w)]) (ctpBody C) s (checkTypePins mode C.fe L) (PostB (ctxH C H))
  | [], w, H, s, hp, hl => by
    refine specR_prologue (postB_locals _) (ctp_none _ [w]) ?_
    simp only [TPList] at hl; subst hl
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    simp only [checkTypePins]
    exact specR_returnI _ 1 rfl (fun t ht => ⟨H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | (n, ty) :: L, w, H, s, hp, hl => by
    obtain ⟨o, w', rfl, h0, h1, h2, hL⟩ := hl
    refine specR_prologue (postB_locals _) (ctp_none _ [_]) ?_
    have hokH := ctxOK_H hok H
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hol : o < H.length := (List.getElem?_eq_some_iff.mp h0).1
    have hHN' : H.length ≤ C.HN := hHN
    have hne : cellA C o ≠ 0 := ExSP.cellA_ne0 C hok o (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
      (fun h => absurd rfl h) (fun _ => ?_)
    refine UD.specR_heapLoadI' (C := ctxH C H) sbA (vv eqW) o _ h0 (by decide)
      (by simp +decide [sev, Env.get, ctxEnv]; rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) sbB _ (o + 1) _ h1 (by decide)
      (by simp +decide [sev, Env.get, ctxEnv]; exact cellA_add8 C o) ?_
    simp only [checkTypePins, bind_assoc]
    -- the comparison and the rest of the list, at a stored type in `sbX`
    have hrest : ∀ (stT : EIdx) (s1 : AState) (Γ : Env), Γ.get sbX = some (Enc.idxW stT) →
        Γ.get sbB = some (Enc.idxW ty) → Γ.get eqW = some (cellA C o) →
        SpecR (σ := σ) (Inv (ctxH C H) s1 Γ [] (ctxLocals ++ ctpLocals)) ctpRest s1
          (isDefEqCore mode C.fe checkFuel 0 stT ty >>= fun b =>
            if b = true then checkTypePins mode C.fe L else pure false) (PostB (ctxH C H)) := by
      intro stT s1 Γ gX gB gW
      have hkH := kcodes_H hc.k H
      unfold ctpRest
      refine specR_callCB (C := ctxH C H) sbX fD dParams [.const (BitVec.ofNat 64 checkFuel), .const 0, vv sbX, vv sbB]
        (dE (ctxH C H)) [BitVec.ofNat 64 checkFuel, BitVec.ofNat 64 0, Enc.idxW stT, Enc.idxW ty] (by decide) rfl
        (by decide) hkH.ed ⟨rfl, rfl, by simp [sev, gX], by simp [sev, gB], trivial⟩
        (Comp.defeqTop ra mode hokH hkH (allCodes_H hc.ac H) hs0 s1 0 (by decide) stT ty) (fun d s2 H1 hp1 _ => ?_)
      cases d
      · refine specR_ifI _ 1 (by simp +decide [sev, Env.get, boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
        simp only [Bool.false_eq_true, ite_false]
        exact specR_retF H1 hp1
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, boolW]) (fun h => absurd rfl h) (fun _ => ?_)
      simp only [ite_true]
      refine UD.specR_heapLoadI' (C := ctxH (ctxH C H) H1) sbZ _ (o + 2) _ (get_prefix h2 hp1) (by decide)
        (by simp +decide [sev, Env.get_cons, gW]; exact cellA_add_ofNat C o 2) ?_
      refine specR_congr (m' := checkTypePins mode C.fe L >>= fun x => pure x) (by simp) ?_
      refine specR_callNIH (C := ctxH C H1) sbX fCtp [eqW] [vv sbZ] (ctpBody C) [w'] (by decide) rfl (by decide)
        (by have := hc.self; ctx_tr this) ⟨by simp +decide [sev, Env.get], trivial⟩ (PostB (ctxH C H1))
        (fun b w _ _ => w = boolW b) (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [eqW] _ rfl hlk)
          (ctp_spec ra mode C hok hc hs0 L w' H1 s2 (hp.trans hp1) (tpList_mono hp1 L w' hL)))
        (fun b w s3 H2 hp2 hw => ?_)
      subst hw
      exact specR_returnI _ _ (by simp +decide [sev, Env.get]) (fun t ht => ⟨H2, hp1.trans hp2, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    unfold typePinStored
    refine specR_envFindI hokH hc.k.g hc.k.p tpW (vv sbA) n (by decide) (by simp +decide [sev, Env.get])
      (by simp +decide [Env.get, ctxEnv]; try rfl) ?_
    have hrel := find_rel hokH n
    revert hrel
    rcases hfind : (ctxH C H).fe.find? n with _ | ci
    · intro hrel; simp only at hrel
      rw [hrel]
      have hf0 : C.fe.find? n = none := hfind
      rw [hf0]
      refine specR_ifI _ 1 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
        (fun h => absurd h (by decide))
      simp only [zeroLevel, bind_assoc]
      refine specR_pinXI hokH pinZeroLevel 1 C.pins.zeroLevel _ (fun s hp => pinZeroLevel_run hokH hp)
        (pin_zeroLevel_cell hokH) sbZ (by decide) ?_
      refine ILP.callE_spec sbX fInternSort [lEu] [vv sbZ] sortBody [Enc.idxW C.pins.zeroLevel] (by decide) rfl
        (by decide) hc.srt ⟨by simp [sev, Env.get_cons]; rfl, trivial⟩
        (sort_body_spec ra (ctxH C H) hokH s C.pins.zeroLevel) (fun st s1 => ?_)
      exact hrest st s1 _ (by simp +decide [Env.get]) (by simp +decide [Env.get]) (by simp +decide [Env.get, ctxEnv]; rfl)
    intro ⟨o', hm, hci⟩
    rw [hm]
    have hf0 : C.fe.find? n = some ci := hfind
    rw [hf0]
    refine specR_atEntry fun t ht => ?_
    have hoE : o' < (ctxH C H).EN := Nat.lt_of_lt_of_le (cie_lt hci) ht.sr.env.1.len
    refine specR_ifI _ 0 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact ecell_succ_ne hokH hoE)
      (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_assignI tpQ _ (ecell (ctxH C H) o') (by decide) (by simp [sev, optWG]; exact ecell_succ_sub _ o') ?_
    obtain ⟨-, -, hty⟩ := hci.1
    refine specR_envLoadI sbX (.op .add [vv tpQ, .const 24]) (o' + 3) _ (by decide)
      (by simp +decide [sev, vv]; exact ecell_add24 _ o') (by simpa using hty) ?_
    simp only [pure_bind]
    exact hrest _ s _ (by simp +decide [Env.get]) (by simp +decide [Env.get]) (by simp +decide [Env.get, ctxEnv]; rfl)

end

end ConPanqueque.T.Decl
