import ConPanqueque.T.Decl.DmSel
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# The pin-set loop (`checkDivModPinLoop`)

Each pin set in turn: the pin's ground guards and type-pin guards, the certificates' guards, then the type
pins, the value against the pin and the certificates; the first set passing all of them ends the loop, every
other outcome moves to the next set.  No set left: the twin fails and the port stops.
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.WC
open ConPanqueque.V.Enc

def lpS := ofString "lp_s"
def lpO := ofString "lp_o"
def lpI := ofString "lp_i"
def lpP := ofString "lp_p"
def lpPin := ofString "lp_pin"
def lpPrf := ofString "lp_prf"
def lpTp := ofString "lp_tp"
def lpR := ofString "lp_r"
def lpSt := ofString "lp_st"
def fLoop := ofString "checkDivModPinLoop"
def dlpParams : List MlS := [npN, npV, lpS]
def lpLocals : List MlS := [lpO, lpI, lpP, lpPin, lpPrf, lpTp, lpR, lpSt]

/-- The next pin set. -/
def lpNext : ProgHOL 64 :=
  .seq (.assign .local lpO (.load .one (.op .add [vv lpS, .const 8]))) <|
  callX lpR fLoop [vv npN, vv npV, vv lpO] (.return (.const 0))

def lpBody : ProgHOL 64 := prologue lpLocals <|
  .ite (.cmp .equal (vv lpS) (.const 0)) hang <|
  .seq (.assign .local lpO (.load .one (vv lpS))) <|
  callX lpI fDmIdx [vv npN] <|
  callX lpP fNth [vv lpO, vv lpI] <|
  .seq (.assign .local lpPin (.load .one (vv lpP))) <|
  .seq (.assign .local lpPrf (.load .one (.op .add [vv lpP, .const 8]))) <|
  .seq (.assign .local lpTp (.load .one (.op .add [vv lpP, .const 16]))) <|
  callX lpR fGg [vv lpPin] <| .ite (.cmp .equal (vv lpR) (.const 0)) lpNext <|
  callX lpR fTpgs [vv lpTp] <| .ite (.cmp .equal (vv lpR) (.const 0)) lpNext <|
  callX lpSt fCs [vv npN] <| callX lpR fCgs [vv npN, vv npV, vv lpSt, vv lpPrf] <|
  .ite (.cmp .equal (vv lpR) (.const 0)) lpNext <|
  callX lpR fCtp [vv lpTp] <| .ite (.cmp .equal (vv lpR) (.const 0)) lpNext <|
  callX lpR fD [.const (BitVec.ofNat 64 checkFuel), .const 0, vv npV, vv lpPin] <|
  .ite (.cmp .equal (vv lpR) (.const 0)) lpNext <|
  callX lpSt fCs [vv npN] <| callX lpR fCc [vv npN, vv npV, vv lpSt, vv lpPrf] <|
  .ite (.cmp .equal (vv lpR) (.const 0)) lpNext <|
  .return (.const 0)

structure DlpCodes (mode : ConLeche.CheckMode) (C : Ctx) : Prop where
  tpg : TpgCodes C
  cs : CsCodes C
  cc : CcCodes mode C
  ctp : CtpCodes mode C
  dmIdx : C.code.lookup fDmIdx = some ([diC].map (fun p => (p, ShapeHOL.one)), dmIdxBody C, .one)
  nth : C.code.lookup fNth = some ([ntW, ntI].map (fun p => (p, ShapeHOL.one)), nthBody, .one)
  gg : C.code.lookup fGg = some ([ggP].map (fun p => (p, ShapeHOL.one)), ggBody C, .one)
  csf : C.code.lookup fCs = some ([dsC].map (fun p => (p, ShapeHOL.one)), csBody C, .one)
  cgs : C.code.lookup fCgs = some (cgsParams.map (fun p => (p, ShapeHOL.one)), cgsBody, .one)
  self : C.code.lookup fLoop = some (dlpParams.map (fun p => (p, ShapeHOL.one)), lpBody, .one)

section
variable {σ : Type}

theorem lp_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ lpLocals → (ctxEnv C ++ dlpParams.zip vals).get x = none :=
  Knot.params_none C lpLocals dlpParams vals (by decide) (by decide)

set_option maxHeartbeats 8000000 in
/-- **`checkDivModPinLoop`**. -/
theorem lp_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (C : Ctx) (hok : CtxOK C)
    (hc : DlpCodes mode C) (hs0 : C.side = false) (c : NIdx) (v : EIdx) :
    ∀ (pins : List INatOpPinSet) (tried : List String) (w : BitVec 64) (H : List (BitVec 64)) (s : AState),
      C.H <+: H → SetsRep C.HB H w pins →
      SpecR (σ := σ) (Pre (ctxH C H) s (dlpParams.zip [Enc.idxW c, Enc.idxW v, w])) lpBody s
        (checkDivModPinLoop mode C.fe c v pins tried) (PostU (ctxH C H))
  | [], tried, w, H, s, hp, hr => by
    refine specR_prologue (postU_locals _) (lp_none _ _) ?_
    simp only [SetsRep] at hr; subst hr
    exact specR_ifI _ 1 (by simp +decide [sev, Env.get, dlpParams, ctxEnv]) (fun _ => specR_hangI)
      (fun h => absurd h (by decide))
  | ps :: rest, tried, w, H, s, hp, hr => by
    obtain ⟨o, w1, w', rfl, h0, hops, h1, hrest⟩ := hr
    refine specR_prologue (postU_locals _) (lp_none _ _) ?_
    have hokH := ctxOK_H hok H
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hol : o < H.length := (List.getElem?_eq_some_iff.mp h0).1
    have hHN' : H.length ≤ C.HN := hHN
    have hne : cellA C o ≠ 0 := ExSP.cellA_ne0 C hok o (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, dlpParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
      (fun h => absurd rfl h) (fun _ => ?_)
    refine UD.specR_heapLoadI' (C := ctxH C H) lpO (vv lpS) o _ h0 (by decide)
      (by simp +decide [sev, Env.get, dlpParams, ctxEnv]; rfl) ?_
    -- the next set, from any later heap
    have hnext : ∀ (H' : List (BitVec 64)) (s' : AState) (Γ : Env) (tried' : List String), H <+: H' →
        Γ.get npN = some (Enc.idxW c) → Γ.get npV = some (Enc.idxW v) → Γ.get lpS = some (cellA C o) →
        SpecR (σ := σ) (Inv (ctxH C H') s' Γ [] (ctxLocals ++ lpLocals)) lpNext s'
          (checkDivModPinLoop mode C.fe c v rest tried') (PostU (ctxH C H)) := by
      intro H' s' Γ tried' hp' gN gV gS
      unfold lpNext
      refine UD.specR_heapLoadI' (C := ctxH C H') lpO _ (o + 1) _ (get_prefix h1 hp') (by decide)
        (by simp only [sev, sev_vv]; rw [gS]; simp; exact cellA_add8 C o) ?_
      refine specR_congr (m' := checkDivModPinLoop mode C.fe c v rest tried' >>= fun x => pure x) (by simp) ?_
      refine specR_callNIH (C := ctxH C H') lpR fLoop dlpParams [vv npN, vv npV, vv lpO] lpBody
        [Enc.idxW c, Enc.idxW v, w'] (by decide) rfl (by decide) hc.self
        ⟨by simp +decide [sev, Env.get_cons, gN], by simp +decide [sev, Env.get_cons, gV], by simp [sev, Env.get_cons],
          trivial⟩
        (PostU (ctxH C H')) (fun _ _ _ _ => True) (fun a w s'' st ⟨H'', hp'', hsr⟩ => ⟨H'', hp'', trivial, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu dlpParams _ rfl hlk)
          (lp_spec ra mode C hok hc hs0 c v rest tried' w' H' s' (hp.trans hp') (setsRep_mono hp' rest w' hrest)))
        (fun _ _ s2 H2 hp2 _ => ?_)
      exact specR_returnI _ 0 rfl (fun t ht => ⟨H2, hp'.trans hp2, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    -- the operation
    refine specR_callPure (C := ctxH C H) lpI fDmIdx [diC] [vv npN] (dmIdxBody C) [Enc.idxW c] (dmIdx C c)
      (by decide) rfl (by decide) (by have := hc.dmIdx; ctx_tr this) ⟨by simp +decide [sev, Env.get, dlpParams, ctxEnv], trivial⟩
      (PostIx (ctxH C H)) (fun a w _ H' => H' = H ∧ w = BitVec.ofNat 64 a)
      (fun a w s' st ⟨hw, hsr⟩ => ⟨H, List.prefix_refl _, ⟨rfl, hw⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [diC] _ rfl hlk) (by
        have := dmIdx_spec (σ := σ) (ctxH C H) hokH s c
        exact this)) (fun wi H' _ ⟨eH, hwi⟩ => ?_)
    subst H'; subst hwi
    have hix := dmIdx_lt C c
    refine specR_callPure (C := ctxH (ctxH C H) H) lpP fNth [ntW, ntI] [vv lpO, vv lpI] nthBody
      [w1, BitVec.ofNat 64 (dmIdx C c)] ((opsOf ps)[dmIdx C c]'(by rw [opsOf_length]; exact hix))
      (by decide) rfl (by decide) hc.nth ⟨by simp +decide [sev, Env.get], by simp +decide [sev, Env.get], trivial⟩
      (PostOp (ctxH C H)) (fun a w _ H' => H' = H ∧ OpCell C.HB H w a)
      (fun a w s' st ⟨hw, hsr⟩ => ⟨H, List.prefix_refl _, ⟨rfl, hw⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [ntW, ntI] _ rfl hlk)
        (nth_spec (ctxH C H) hokH hc.nth (dmIdx C c) (opsOf ps) w1 s (by rw [opsOf_length]; exact hix) hix hops))
      (fun wp H' _ ⟨eH, hcell⟩ => ?_)
    subst H'
    set op := (opsOf ps)[dmIdx C c]'(by rw [opsOf_length]; exact hix) with hop
    obtain ⟨pin, prf, tp⟩ := op
    obtain ⟨oc, wPrf, wTp, rfl, c0, c1, cPrf, c2, cTp⟩ := hcell
    refine UD.specR_heapLoadI' (C := ctxH C H) lpPin (vv lpP) oc _ c0 (by decide) (by simp +decide [sev, Env.get]; rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) lpPrf _ (oc + 1) _ c1 (by decide)
      (by simp +decide [sev, Env.get]; exact cellA_add8 C oc) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) lpTp _ (oc + 2) _ c2 (by decide)
      (by simp +decide [sev, Env.get]; exact cellA_add_ofNat C oc 2) ?_
    -- the selectors, on the twin
    have hgi : (opsOf ps)[dmIdx C c]! = (pin, prf, tp) := by
      rw [getElem!_pos (opsOf ps) (dmIdx C c) (by rw [opsOf_length]; exact hix)]; exact hop.symm
    have hsel : ∀ s' : AState, s'.pins = C.pins → divModDeclPin ps c s' = .ok (pin, s') ∧
        divModCertProofs ps c s' = .ok (prf, s') ∧ divModTypePins ps c s' = .ok (tp, s') := by
      intro s' hp'
      obtain ⟨a1, a2, a3⟩ := sel_run hok hp' ps c
      rw [hgi] at a1 a2 a3
      exact ⟨a1, a2, a3⟩
    simp only [checkDivModPinLoop]
    -- the pin's guards
    unfold divModPinGuard
    simp only [bind_assoc]
    refine specR_atEntry fun tq htq => ?_
    refine specR_runBind (hsel s htq.sr.pins).1 ?_
    refine specR_boolCall (C := ctxH C H) lpR fGg [ggP] [vv lpPin] (ggBody (ctxH C H)) [Enc.idxW pin] (by decide) rfl
      (by decide) (by have := hc.gg; ctx_tr this) ⟨by simp +decide [sev, Env.get], trivial⟩
      (gg_spec (ctxH C H) hokH (by ctx_tr hc.tpg.gg) s pin) (fun b1 s1 H1 hp1 => ?_)
    have gS : ∀ (Γ : Env), Γ.get lpS = some (cellA C o) → Γ.get lpS = some (cellA C o) := fun _ h => h
    cases b1
    · refine specR_ifI _ 1 (by simp +decide [sev, Env.get, boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
      simp only [Bool.false_eq_true, ite_false, pure_bind, bind_assoc]
      exact hnext H1 s1 _ _ hp1 (by simp +decide [Env.get, dlpParams, ctxEnv] <;> rfl) (by simp +decide [Env.get, dlpParams, ctxEnv] <;> rfl)
        (by simp +decide [Env.get, dlpParams, ctxEnv] <;> rfl)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, boolW]) (fun h => absurd rfl h) (fun _ => ?_)
    simp only [ite_true, bind_assoc]
    refine specR_atEntry fun tq htq => ?_
    refine specR_runBind (hsel s1 htq.sr.pins).2.2 ?_
    have hok1 := ctxOK_H hok H1
    refine specR_boolCall (C := ctxH C H1) lpR fTpgs [eqW] [vv lpTp] tpgsBody [wTp] (by decide) rfl
      (by decide) hc.tpg.tpgs ⟨by simp +decide [sev, Env.get], trivial⟩
      (tpgs_spec C hok hc.tpg tp wTp H1 s1 (hp.trans hp1) (tpList_mono hp1 tp wTp cTp)) (fun b2 s2 H2 hp2 => ?_)
    cases b2
    · refine specR_ifI _ 1 (by simp +decide [sev, Env.get, boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
      simp only [Bool.false_eq_true, ite_false, pure_bind, bind_assoc]
      exact hnext H2 s2 _ _ (hp1.trans hp2) (by simp +decide [Env.get, dlpParams, ctxEnv] <;> rfl)
        (by simp +decide [Env.get, dlpParams, ctxEnv] <;> rfl) (by simp +decide [Env.get, dlpParams, ctxEnv] <;> rfl)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, boolW]) (fun h => absurd rfl h) (fun _ => ?_)
    simp only [ite_true, bind_assoc]
    -- the certificates' guards
    unfold divModCertsGuard
    simp only [bind_assoc]
    have hok2 := ctxOK_H hok H2
    refine specR_callNIH (C := ctxH C H2) lpSt fCs [dsC] [vv npN] (csBody (ctxH C H2)) [Enc.idxW c] (by decide) rfl
      (by decide) (by have := hc.csf; ctx_tr this) ⟨by simp +decide [sev, Env.get, dlpParams, ctxEnv], trivial⟩
      (PostSt (ctxH C H2)) (fun L w _ H' => StList C.HB H' w L)
      (fun L w s' st ⟨H', hp', hl', hsr⟩ => ⟨H', hp', hl', hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [dsC] _ rfl hlk)
        (cs_spec ra (ctxH C H2) hok2 (by ctx_tr hc.cs) s2 c))
      (fun L wL s3 H3 hp3 hL => ?_)
    refine specR_atEntry fun tq htq => ?_
    refine specR_runBind (hsel s3 htq.sr.pins).2.1 ?_
    have hp03 : H <+: H3 := hp1.trans (hp2.trans hp3)
    refine specR_boolCall (C := ctxH C H3) lpR fCgs cgsParams [vv npN, vv npV, vv lpSt, vv lpPrf] cgsBody
      [Enc.idxW c, Enc.idxW v, wL, wPrf] (by decide) rfl (by decide) hc.cgs
      ⟨by simp +decide [sev, Env.get, dlpParams, ctxEnv], by simp +decide [sev, Env.get, dlpParams, ctxEnv],
        by simp +decide [sev, Env.get], by simp +decide [sev, Env.get], trivial⟩
      (cgs_spec ra C hok hc.cc.cg hc.cgs c v L prf wL wPrf H3 s3 (hp.trans hp03) hL (eList_mono hp03 prf wPrf cPrf))
      (fun b3 s4 H4 hp4 => ?_)
    cases b3
    · refine specR_ifI _ 1 (by simp +decide [sev, Env.get, boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
      simp only [Bool.false_eq_true, ite_false, pure_bind, bind_assoc]
      exact hnext H4 s4 _ _ (hp03.trans hp4) (by simp +decide [Env.get, dlpParams, ctxEnv] <;> rfl)
        (by simp +decide [Env.get, dlpParams, ctxEnv] <;> rfl) (by simp +decide [Env.get, dlpParams, ctxEnv] <;> rfl)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, boolW]) (fun h => absurd rfl h) (fun _ => ?_)
    simp only [ite_true, bind_assoc]
    -- the type pins
    unfold checkDivModPinAt
    simp only [bind_assoc]
    refine specR_atEntry fun tq htq => ?_
    refine specR_runBind (hsel s4 htq.sr.pins).2.2 ?_
    have hp04 : H <+: H4 := hp03.trans hp4
    refine specR_boolCall (C := ctxH C H4) lpR fCtp [eqW] [vv lpTp] (ctpBody C) [wTp] (by decide) rfl
      (by decide) hc.ctp.self ⟨by simp +decide [sev, Env.get], trivial⟩
      (ctp_spec ra mode C hok hc.ctp hs0 tp wTp H4 s4 (hp.trans hp04) (tpList_mono hp04 tp wTp cTp))
      (fun b4 s5 H5 hp5 => ?_)
    cases b4
    · refine specR_ifI _ 1 (by simp +decide [sev, Env.get, boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
      simp only [Bool.false_eq_true, ite_false, pure_bind, bind_assoc]
      exact hnext H5 s5 _ _ (hp04.trans hp5) (by simp +decide [Env.get, dlpParams, ctxEnv] <;> rfl)
        (by simp +decide [Env.get, dlpParams, ctxEnv] <;> rfl) (by simp +decide [Env.get, dlpParams, ctxEnv] <;> rfl)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, boolW]) (fun h => absurd rfl h) (fun _ => ?_)
    simp only [ite_true, bind_assoc]
    -- the value against the pin
    unfold checkDivModPinValue
    simp only [bind_assoc]
    refine specR_atEntry fun tq htq => ?_
    refine specR_runBind (hsel s5 htq.sr.pins).1 ?_
    have hp05 : H <+: H5 := hp04.trans hp5
    have hok5 := ctxOK_H hok H5
    have hk5 := kcodes_H hc.cc.k H5
    refine specR_callCB (C := ctxH C H5) lpR fD dParams [.const (BitVec.ofNat 64 checkFuel), .const 0, vv npV, vv lpPin]
      (dE (ctxH C H5)) [BitVec.ofNat 64 checkFuel, BitVec.ofNat 64 0, Enc.idxW v, Enc.idxW pin] (by decide) rfl
      (by decide) hk5.ed ⟨rfl, rfl, by simp +decide [sev, Env.get, dlpParams, ctxEnv], by simp +decide [sev, Env.get], trivial⟩
      (Comp.defeqTop ra mode hok5 hk5 (allCodes_H hc.cc.ac H5) hs0 s5 0 (by decide) v pin) (fun b5 s6 H6 hp6 _ => ?_)
    cases b5
    · refine specR_ifI _ 1 (by simp +decide [sev, Env.get, boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
      simp only [Bool.false_eq_true, ite_false, pure_bind, bind_assoc]
      exact hnext H6 s6 _ _ (hp05.trans hp6) (by simp +decide [Env.get, dlpParams, ctxEnv] <;> rfl)
        (by simp +decide [Env.get, dlpParams, ctxEnv] <;> rfl) (by simp +decide [Env.get, dlpParams, ctxEnv] <;> rfl)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, boolW]) (fun h => absurd rfl h) (fun _ => ?_)
    simp only [ite_true, bind_assoc]
    -- the certificates
    have hp06 : H <+: H6 := hp05.trans hp6
    have hok6 := ctxOK_H hok H6
    refine specR_callNIH (C := ctxH C H6) lpSt fCs [dsC] [vv npN] (csBody (ctxH C H6)) [Enc.idxW c] (by decide) rfl
      (by decide) (by have := hc.csf; ctx_tr this) ⟨by simp +decide [sev, Env.get, dlpParams, ctxEnv], trivial⟩
      (PostSt (ctxH C H6)) (fun L w _ H' => StList C.HB H' w L)
      (fun L w s' st ⟨H', hp', hl', hsr⟩ => ⟨H', hp', hl', hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [dsC] _ rfl hlk)
        (cs_spec ra (ctxH C H6) hok6 (by ctx_tr hc.cs) s6 c))
      (fun L2 wL2 s7 H7 hp7 hL2 => ?_)
    refine specR_atEntry fun tq htq => ?_
    refine specR_runBind (hsel s7 htq.sr.pins).2.1 ?_
    have hp07 : H <+: H7 := hp06.trans hp7
    refine specR_boolCall (C := ctxH C H7) lpR fCc cgsParams [vv npN, vv npV, vv lpSt, vv lpPrf] ccBody
      [Enc.idxW c, Enc.idxW v, wL2, wPrf] (by decide) rfl (by decide) hc.cc.self
      ⟨by simp +decide [sev, Env.get, dlpParams, ctxEnv], by simp +decide [sev, Env.get, dlpParams, ctxEnv],
        by simp +decide [sev, Env.get], by simp +decide [sev, Env.get], trivial⟩
      (cc_spec ra mode C hok hc.cc hs0 c v L2 prf wL2 wPrf H7 s7 (hp.trans hp07) hL2 (eList_mono hp07 prf wPrf cPrf))
      (fun b6 s8 H8 hp8 => ?_)
    cases b6
    · refine specR_ifI _ 1 (by simp +decide [sev, Env.get, boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
      simp only [Bool.false_eq_true, ite_false, pure_bind, bind_assoc]
      exact hnext H8 s8 _ _ (hp07.trans hp8) (by simp +decide [Env.get, dlpParams, ctxEnv] <;> rfl)
        (by simp +decide [Env.get, dlpParams, ctxEnv] <;> rfl) (by simp +decide [Env.get, dlpParams, ctxEnv] <;> rfl)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, boolW]) (fun h => absurd rfl h) (fun _ => ?_)
    simp only [ite_true, bind_assoc]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H8, hp07.trans hp8, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Decl
