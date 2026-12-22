import ConPanqueque.T.Core.RecEtaPartial
import ConPanqueque.T.Core.StructEtaArms
import ConPanqueque.T.Ex.Abstract1
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# `iotaRecSpine`, `recEtaTele`, `recEtaCert`: recursor η

`iotaRecSpine` splits the spine and calls `whnfAppIota`. `recEtaTele` applies the recursor to fresh variables along
its type's binders, reduces, and abstracts the reduct again; the verified mode's typing certificate is static.
`recEtaCert` runs on every stuck comparison: the head test of `a` and `recEtaPartial` of `b` come first, without a
knot call.
-/

namespace ConPanqueque.T.WC

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big
open ConPanqueque.V.Enc

def irsE := ofString "irs_e"
def irsHd := ofString "irs_hd"
def irsVa := ofString "irs_va"
def irsN := ofString "irs_n"
def irsR := ofString "irs_r"
def fIrs := ofString "iotaRecSpine"

def irsParams : List MlS := [kFu, kD, irsE]
def irsLocals : List MlS := [irsHd, irsVa, irsN, irsR]
def irsRest : ProgHOL 64 :=
  .seq (.assign .local irsN (.load .one (vv irsVa)))
  (.seq (.call (some (some (.local, irsR), none)) fWai [vv kFu, vv kD, vv irsHd, vv irsVa, vv irsN, vv irsE])
  (.return (vv irsR)))
def irsBody (C : Ctx) : ProgHOL 64 := prologue irsLocals
  (.ite (tagIs4E irsE)
    (.seq (.call (some (some (.local, irsHd), none)) fGetAppFn [.const (BitVec.ofNat 64 coreWalkFuel), vv irsE])
    (.seq (.call (some (some (.local, irsVa), none)) ExG.fGaa [.const (BitVec.ofNat 64 coreWalkFuel), vv irsE])
      irsRest))
    (.seq (.assign .local irsHd (vv irsE)) (allocP C irsVa (.const 8) (.seq (.store (vv irsVa) (.const 0)) irsRest))))

def retK := ofString "ret_k"
def retF := ofString "ret_f"
def retT := ofString "ret_t"
def retR := ofString "ret_r"
def retE := ofString "ret_e"
def retY := ofString "ret_y"
def retQ := ofString "ret_q"
def retW := ofString "ret_w"
def retDm := ofString "ret_dm"
def retBd := ofString "ret_bd"
def retV := ofString "ret_v"
def retB2 := ofString "ret_b2"
def retF2 := ofString "ret_f2"
def retD1 := ofString "ret_d1"
def retK1 := ofString "ret_k1"
def retA := ofString "ret_a"
def retL := ofString "ret_l"
def fRet := ofString "recEtaTele"

def retParams : List MlS := [kFu, retK, kD, retF, retT]
def retLocals : List MlS := [lFl, lDh, lDt, lDg, lDi, lRp, lRn, retR, retE, retY, retQ, retW, retDm, retBd, retV, retB2, retF2,
  retD1, retK1, retA, retL]

/-- The full application: the ι step, and in the verified mode the reduct's type against the codomain. -/
def retZero (v : Bool) : ProgHOL 64 :=
  .seq (.call (some (some (.local, retR), none)) fIrs [vv kFu, vv kD, vv retF])
  (.ite (.cmp .equal (vv retR) (.const 0)) (.return (.const 0))
  (if v then
    .seq (.assign .local retE (.op .sub [vv retR, .const 1]))
    (.seq (.call (some (some (.local, retY), none)) fI [vv kFu, vv kD, vv retE])
    (.seq (.call (some (some (.local, retQ), none)) fD [vv kFu, vv kD, vv retY, vv retT])
    (.ite (vv retQ) (.return (vv retR)) (.return (.const 0)))))
  else .return (vv retR)))

def retSucc : ProgHOL 64 :=
  .seq (.call (some (some (.local, retW), none)) fW [vv kFu, vv kD, vv retT])
  (.ite (tagIsE retW 6)
    (.seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv retW)) (.seq eViewP
    (.seq (.assign .local retDm (.load .one (vv lRp)))
    (.seq (.assign .local retBd (.load .one (.op .add [vv lRp, .const 8])))
    (.seq (.call (some (some (.local, retV), none)) fInternFVar [vv retDm, vv kD])
    (.seq (.call (some (some (.local, retB2), none)) ExI.fInst1F
      [.const (BitVec.ofNat 64 coreWalkFuel), vv retBd, vv retV, .const 0])
    (.seq (.call (some (some (.local, retF2), none)) fInternApp [vv retF, vv retV])
    (.seq (.assign .local retD1 (.op .add [vv kD, .const 1]))
    (.seq (.assign .local retK1 (.op .sub [vv retK, .const 1]))
    (.seq (.call (some (some (.local, retR), none)) fRet [vv kFu, vv retK1, vv retD1, vv retF2, vv retB2])
    (.ite (.cmp .equal (vv retR) (.const 0)) (.return (.const 0))
    (.seq (.assign .local retE (.op .sub [vv retR, .const 1]))
    (.seq (.call (some (some (.local, retA), none)) ExA.fAbs1F
      [.const (BitVec.ofNat 64 coreWalkFuel), vv kD, .const 0, vv retE])
    (.seq (.call (some (some (.local, retL), none)) fInternLam [vv retDm, vv retA])
    (.return (.op .add [vv retL, .const 1])))))))))))))))))
    (.return (.const 0)))

def retBody (v : Bool) : ProgHOL 64 := prologue retLocals
  (.ite (.cmp .equal (vv retK) (.const 0)) (retZero v)
  (.ite (.cmp .lower (vv kD) (.const (BitVec.ofNat 64 (2 ^ 62)))) retSucc hang))

def recA := ofString "rec_a"
def recB := ofString "rec_b"
def recN := ofString "rec_n"
def recP := ofString "rec_p"
def recT := ofString "rec_t"
def recL := ofString "rec_l"
def recR := ofString "rec_r"
def fRec := ofString "recEtaCert"

def recParams : List MlS := [kFu, kD, recA, recB]
def recLocals : List MlS := [recN, recP, recT, recL, recR]
def recBody : ProgHOL 64 := prologue recLocals
  (.seq (.call (some (some (.local, recN), none)) fNu [vv recA])
  (.ite (vv recN)
    (.seq (.call (some (some (.local, recP), none)) fRep [vv recB])
    (.ite (.cmp .equal (vv recP) (.const 0)) (.return (.const 0))
    (.seq (.call (some (some (.local, recT), none)) fIO [vv kFu, vv kD, vv recB])
    (.seq (.call (some (some (.local, recL), none)) fRet [vv kFu, .op .sub [vv recP, .const 1], vv kD, vv recB, vv recT])
    (.ite (.cmp .equal (vv recL) (.const 0)) (.return (.const 0))
    (.seq (.call (some (some (.local, recR), none)) fD [vv kFu, vv kD, vv recA, .op .sub [vv recL, .const 1]])
    (.return (vv recR))))))))
    (.return (.const 0))))

/-- The code recursor η calls (`v`: the verified mode). -/
structure RecEtaCodes (C : Ctx) (v : Bool) : Prop where
  gaf : C.code.lookup fGetAppFn = some ([(pFu, .one), (pH, .one)], getAppFnBody, .one)
  gaa : C.code.lookup ExG.fGaa = some ([(pFu, .one), (pH, .one)], ExG.gaaBody C, .one)
  wai : C.code.lookup fWai = some (waiParams.map (fun p => (p, ShapeHOL.one)), waiBody C, .one)
  irs : C.code.lookup fIrs = some (irsParams.map (fun p => (p, ShapeHOL.one)), irsBody C, .one)
  i : C.code.lookup fI = some (pmap kParams, inferE C fIB, .one)
  io : C.code.lookup fIO = some (pmap kParams, inferIOE C fIOB, .one)
  w : C.code.lookup fW = some (pmap kParams, whnfE C fWB, .one)
  d : C.code.lookup fD = some (pmap dParams, dE C, .one)
  fv : C.code.lookup fInternFVar = some ([(lEty, .one), (lIw, .one)], fvarBody, .one)
  ap : C.code.lookup fInternApp = some ([(lEf, .one), (lEa, .one)], internAppBody, .one)
  lam : C.code.lookup fInternLam = some ([(lEf, .one), (lEa, .one)], bin2Body lamDataE 14, .one)
  i1 : C.code.lookup ExI.fInst1F = some ([pFu, pH, ExI.pV, ExI.pD].map (fun p => (p, ShapeHOL.one)), ExI.fastBody C, .one)
  i1c : ExI.Codes C (ExI.body C)
  a1 : C.code.lookup ExA.fAbs1F = some ([pFu, ExA.pAd, ExI.pD, pH].map (fun p => (p, ShapeHOL.one)), ExA.fastBodyA C, .one)
  a1c : ExA.CodesA C (ExA.bodyA C)
  rt : C.code.lookup fRet = some (retParams.map (fun p => (p, ShapeHOL.one)), retBody v, .one)
  nu : C.code.lookup fNu = some ([(nuE, .one)], nuBody, .one)
  rp : C.code.lookup fRep = some ([(repE, .one)], repBody C, .one)
  rpc : RepCodes C

section
variable {σ : Type}

theorem optW_sub1 (e : EIdx) : optW (some e) - 1#64 = Enc.idxW e := by
  simp only [optWG]; exact BitVec.add_sub_cancel _ _

/-- The specification of `whnfAppIota` that `iotaRecSpine` uses. -/
def WaiSpec (σ : Type) (mode : ConLeche.CheckMode) (n : Nat) (C : Ctx) : Prop :=
  ∀ (H : List (BitVec 64)) s1 d' (node hd : EIdx) (va : Array EIdx) o, C.H <+: H → d' < 2 ^ 63 →
    BlkAt H o (va.toList.map Enc.idxW) → va.size < 2 ^ 63 →
    SpecR (σ := σ) (Pre (ctxH C H) s1 (waiParams.zip [BitVec.ofNat 64 n, BitVec.ofNat 64 d', Enc.idxW hd, cellA C o,
      BitVec.ofNat 64 va.size, Enc.idxW node])) (waiBody C) s1
      (whnfAppIota mode (knot mode C n) C.fe d' node hd va va.size) (UD.PostO (ctxH C H))

theorem irs_spec (mode : ConLeche.CheckMode) (n : Nat) (C : Ctx) (hok : CtxOK C) {v : Bool} (hc : RecEtaCodes C v)
    (hAI : WaiSpec σ mode n C) :
    ∀ (H : List (BitVec 64)) (s : AState) (d : Nat) (e : EIdx), C.H <+: H → d < 2 ^ 63 →
      SpecR (σ := σ) (Pre (ctxH C H) s (irsParams.zip [BitVec.ofNat 64 n, BitVec.ofNat 64 d, Enc.idxW e]))
        (irsBody C) s (iotaRecSpine mode (knot mode C n) C.fe d e) (UD.PostO (ctxH C H)) := by
  intro H s d e hpH hd
  refine specR_prologue (UD.postO_locals _) (Knot.params_none _ irsLocals irsParams _ (by decide) (by decide)) ?_
  unfold iotaRecSpine headAndArgs
  have hrest : ∀ {Γ : Env} {H3 : List (BitVec 64)} {s3 : AState} (hd' : EIdx) (va : Array EIdx) (o : Nat), H <+: H3 →
      BlkAt H3 o (va.toList.map Enc.idxW) → Γ.get kFu = some (BitVec.ofNat 64 n) →
      Γ.get kD = some (BitVec.ofNat 64 d) → Γ.get irsE = some (Enc.idxW e) → Γ.get irsHd = some (Enc.idxW hd') →
      Γ.get irsVa = some (cellA C o) →
      SpecR (σ := σ) (Inv (ctxH C H3) s3 Γ [] (ctxLocals ++ irsLocals)) irsRest s3
        (whnfAppIota mode (knot mode C n) C.fe d e hd' va va.size) (UD.PostO (ctxH C H)) := by
    intro Γ H3 s3 hd' va o hp3 hb g1 g2 g3 g4 g5
    refine specR_atEntry fun t1 ht1 => ?_
    have hsv := blk_small0 (C := ctxH C H3) (ctxOK_H hok _) ht1.sr hb
    simp only [List.length_map, Array.length_toList] at hsv
    have h0 := hb.1
    simp only [List.length_map, Array.length_toList] at h0
    unfold irsRest
    refine UD.specR_heapLoadI' (C := ctxH C H3) irsN (vv irsVa) o _ h0 (by decide) (by rw [sev_vv]; exact g5) ?_
    refine specR_congr (m' := whnfAppIota mode (knot mode C n) C.fe d e hd' va va.size >>= fun r => pure r) (by simp) ?_
    refine specR_callNIH (C := ctxH C H3) irsR fWai waiParams [vv kFu, vv kD, vv irsHd, vv irsVa, vv irsN, vv irsE]
      (waiBody C) [BitVec.ofNat 64 n, BitVec.ofNat 64 d, Enc.idxW hd', cellA C o, BitVec.ofNat 64 va.size, Enc.idxW e]
      (by decide) rfl (by decide) hc.wai
      ⟨by simp +decide [Env.get, g1], by simp +decide [Env.get, g2], by simp +decide [Env.get, g4],
        by simp +decide [Env.get, g5], by simp +decide [Env.get], by simp +decide [Env.get, g3], trivial⟩
      (UD.PostO (ctxH C H3)) (fun r w _ _ => w = optW r) (fun r w s' st ⟨H', hp, hw, hsr⟩ => ⟨H', hp, hw, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu waiParams _ rfl hlk)
        (hAI H3 s3 d e hd' va o (hpH.trans hp3) hd hb (by omega)))
      (fun r w s4 H4 hp4 hw => ?_)
    exact specR_returnI _ w (by simp) (fun t ht => ⟨H4, hp3.trans hp4, hw, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  refine specR_tag4IteE irsE e (by simp +decide [Env.get, irsParams, ctxEnv]) (fun ht4 => ?_) (fun ht4 => ?_)
  · rw [ite_eq_left (show (e.tag == ETag.app) = true by simp [ht4, ETag.app])]
    simp only [bind_assoc, pure_bind]
    refine specR_callNIM (C := ctxH C H) irsHd fGetAppFn [pFu, pH] [.const (BitVec.ofNat 64 coreWalkFuel), vv irsE]
      getAppFnBody [BitVec.ofNat 64 coreWalkFuel, Enc.idxW e] (by decide) rfl (by decide) hc.gaf
      ⟨rfl, by simp +decide [Env.get, irsParams, ctxEnv], trivial⟩
      (fun a w s' st => getAppFn coreWalkFuel e s = .ok (a, s') ∧ Post (ctxH C H) s a w s' st)
      (fun a w s' st ⟨_, _, hs, hsr⟩ => hs ▸ hsr)
      (fun u hu _ hlk => specR_run (fun t ht => by
        subst ht
        exact getAppFn_spec (ctxH C H) hc.gaf coreWalkFuel e s CV.coreWalkFuel_lt t ⟨hu, hlk 0 (by decide),
          hlk 1 (by decide)⟩))
      (fun hd' w s' st ⟨_, hw, hs, _⟩ => ?_)
    subst hw
    have hs' : s = s' := hs.symm
    subst hs'
    refine specR_callNIH (C := ctxH C H) irsVa ExG.fGaa [pFu, pH] [.const (BitVec.ofNat 64 coreWalkFuel), vv irsE]
      (ExG.gaaBody C) [BitVec.ofNat 64 coreWalkFuel, Enc.idxW e] (by decide) rfl (by decide) hc.gaa
      ⟨rfl, by simp +decide [Env.get, irsParams, ctxEnv], trivial⟩
      (PostA (ctxH C H)) (fun a w _ H3 => ∃ o3, w = cellA C o3 ∧ BlkAt H3 o3 (a.map Enc.idxW))
      (fun a w s' st ⟨H3, o3, hp, hw, hb, hsr⟩ => ⟨H3, hp, ⟨o3, hw, hb⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [pFu, pH] _ rfl hlk)
        (ExG.gaa_spec C hok hc.gaa coreWalkFuel CV.coreWalkFuel_lt H e s))
      (fun va w s3 H3 hp3 ⟨o3, hw, hb3⟩ => ?_)
    subst hw
    exact hrest hd' va.toArray o3 hp3 (by simpa using hb3) (by simp +decide [Env.get, irsParams, ctxEnv])
      (by simp +decide [Env.get, irsParams, ctxEnv]) (by simp +decide [Env.get, irsParams, ctxEnv])
      (by simp +decide [Env.get]) (by simp +decide [Env.get])
  · rw [ite_eq_right (show ¬ (e.tag == ETag.app) = true by simpa [ETag.app] using ht4), pure_bind]
    refine specR_assignI irsHd (vv irsE) (Enc.idxW e) (by decide) (by simp +decide [Env.get, irsParams, ctxEnv]) ?_
    refine specR_emptyBlk (C0 := C) (H := H) hok irsVa (by decide) (fun H3 o3 hp3 hb3 => ?_)
    exact hrest e #[] o3 hp3 (by simpa using hb3) (by simp +decide [Env.get, irsParams, ctxEnv])
      (by simp +decide [Env.get, irsParams, ctxEnv]) (by simp +decide [Env.get, irsParams, ctxEnv])
      (by simp +decide [Env.get]) (by simp +decide [Env.get])

theorem ret_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (n : Nat) (C : Ctx)
    (hok : CtxOK C) (hc : RecEtaCodes C mode.verifiedChecks)
    (hI : ∀ (H : List (BitVec 64)) s1 d' e', C.H <+: H → d' < 2 ^ 63 → Callee (σ := σ) (ctxH C H) kParams
      [BitVec.ofNat 64 n, BitVec.ofNat 64 d', Enc.idxW e'] (inferE C fIB) s1 ((knot mode C n).infer d' e')
      (PostK (ctxH C H)))
    (hW : ∀ (H : List (BitVec 64)) s1 d' e', C.H <+: H → d' < 2 ^ 63 → Callee (σ := σ) (ctxH C H) kParams
      [BitVec.ofNat 64 n, BitVec.ofNat 64 d', Enc.idxW e'] (whnfE C fWB) s1 ((knot mode C n).whnf d' e')
      (PostK (ctxH C H)))
    (hD : ∀ (H : List (BitVec 64)) s1 d' a b, C.H <+: H → d' < 2 ^ 63 → Callee (σ := σ) (ctxH C H) dParams
      [BitVec.ofNat 64 n, BitVec.ofNat 64 d', Enc.idxW a, Enc.idxW b] (dE C) s1 ((knot mode C n).defeq d' a b)
      (PostB (ctxH C H)))
    (hAI : WaiSpec σ mode n C) :
    ∀ (k : Nat) (H : List (BitVec 64)) (s : AState) (d : Nat), d < 2 ^ 63 → ∀ (f T : EIdx), C.H <+: H →
      k + 1 < 2 ^ 64 →
      SpecR (σ := σ) (Pre (ctxH C H) s (retParams.zip [BitVec.ofNat 64 n, BitVec.ofNat 64 k, BitVec.ofNat 64 d,
        Enc.idxW f, Enc.idxW T])) (retBody mode.verifiedChecks) s (recEtaTele mode (knot mode C n) C.fe k d f T)
        (UD.PostO (ctxH C H)) := by
  intro k
  have hnone : ∀ {Γ : Env} {M : Mem} {D : List MlS} {H H' : List (BitVec 64)} {s : AState}, H <+: H' →
      SpecR (σ := σ) (Inv (ctxH C H') s Γ M D) (.return (.const 0)) s (pure (none : Option EIdx)) (UD.PostO (ctxH C H)) :=
    fun {Γ M D H H' s} hp => specR_returnI _ 0 rfl (fun t ht => ⟨H', hp, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  induction k with
  | zero =>
    intro H s d hd f T hpH _
    refine specR_prologue (UD.postO_locals _) (Knot.params_none _ retLocals retParams _ (by decide) (by decide)) ?_
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, retParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    rw [recEtaTele]
    unfold retZero
    refine specR_callNIH (C := ctxH C H) retR fIrs irsParams [vv kFu, vv kD, vv retF] (irsBody C)
      [BitVec.ofNat 64 n, BitVec.ofNat 64 d, Enc.idxW f] (by decide) rfl (by decide) hc.irs
      ⟨by simp +decide [Env.get, retParams, ctxEnv], by simp +decide [Env.get, retParams, ctxEnv],
        by simp +decide [Env.get, retParams, ctxEnv], trivial⟩
      (UD.PostO (ctxH C H)) (fun r w _ _ => w = optW r) (fun r w s' st ⟨H', hp, hw, hsr⟩ => ⟨H', hp, hw, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu irsParams _ rfl hlk)
        (irs_spec mode n C hok hc hAI H s d f hpH hd))
      (fun r w s1 H1 hp1 hw => ?_)
    subst hw
    rcases r with _ | e
    · refine specR_ifI _ 1 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
        (fun h => absurd h (by decide))
      exact hnone hp1
    have hne : optW (some e) ≠ 0 := WB.idxW_succ_ne e
    refine specR_ifI _ 0 (by simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
      (fun h => absurd rfl h) (fun _ => ?_)
    dsimp only
    cases hv : mode.verifiedChecks
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact specR_returnI _ (optW (some e)) (by simp) (fun t ht => ⟨H1, hp1, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    simp only [↓reduceIte]
    have hp01 : C.H <+: H1 := hpH.trans hp1
    refine specR_assignI retE _ (Enc.idxW e) (by decide)
      (by simp only [sev, sev_vv]; simp +decide only [Env.get, ↓reduceIte]; exact congrArg some (optW_sub1 e)) ?_
    refine Big.specR_callKC (C := ctxH C H1) retY fI kParams [vv kFu, vv kD, vv retE] (inferE C fIB)
      [BitVec.ofNat 64 n, BitVec.ofNat 64 d, Enc.idxW e] (by decide) rfl (by decide) hc.i
      ⟨by simp +decide [Env.get, retParams, ctxEnv], by simp +decide [Env.get, retParams, ctxEnv], by simp, trivial⟩
      (hI H1 s1 d e hp01 hd) (fun te s2 H2 hp2 _ => ?_)
    have hp02 : C.H <+: H2 := hp01.trans hp2
    refine specR_callNIH (C := ctxH C H2) retQ fD dParams [vv kFu, vv kD, vv retY, vv retT] (dE C)
      [BitVec.ofNat 64 n, BitVec.ofNat 64 d, Enc.idxW te, Enc.idxW T] (by decide) rfl (by decide) hc.d
      ⟨by simp +decide [Env.get, retParams, ctxEnv], by simp +decide [Env.get, retParams, ctxEnv], by simp,
        by simp +decide [Env.get, retParams, ctxEnv], trivial⟩
      (PostB (ctxH C H2)) (fun r_ w _ _ => w = boolW r_) (fun r_ w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
      (fun u hu _ hlk => hD H2 s2 d te T hp02 hd u hu (fun i hi _ => hlk i (by omega)))
      (fun q w4 s4 H4 hp4 hw4 => ?_)
    subst hw4
    have hpA : H <+: H4 := hp1.trans (hp2.trans hp4)
    cases q
    · refine specR_ifI _ 0 (by simp [boolW]) (fun h => absurd rfl h) (fun _ => ?_)
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hnone hpA
    refine specR_ifI _ 1 (by simp [boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
    simp only [↓reduceIte]
    exact specR_returnI _ (optW (some e)) (by simp +decide [Env.get])
      (fun t ht => ⟨H4, hpA, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ k ih =>
    intro H s d hd f T hpH hk
    refine specR_prologue (UD.postO_locals _) (Knot.params_none _ retLocals retParams _ (by decide) (by decide)) ?_
    have hne := ofNat_succ_ne k (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, retParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [recEtaTele]
    have hlt : (BitVec.ofNat 64 d < BitVec.ofNat 64 (2 ^ 62)) ↔ d < 2 ^ 62 := by
      rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by decide)]
    have hgd : ∀ (Γ : Env), Γ.get kD = some (BitVec.ofNat 64 d) →
        sev Γ (.cmp .lower (vv kD) (.const (BitVec.ofNat 64 (2 ^ 62)))) = some (boolW (decide (d < 2 ^ 62))) := by
      intro Γ hg
      exact sev_lowerB Γ _ _ _ _ (by rw [sev_vv]; exact hg) rfl _ hlt
    refine specR_ifI _ _ (hgd _ (by simp +decide [Env.get, retParams, ctxEnv])) (fun hnz => ?_) (fun _ => specR_hangI)
    have hd2 : d < 2 ^ 62 := Classical.byContradiction fun hx => hnz (by rw [decide_eq_false hx]; rfl)
    unfold retSucc
    refine Big.specR_callKC (C := ctxH C H) retW fW kParams [vv kFu, vv kD, vv retT] (whnfE C fWB)
      [BitVec.ofNat 64 n, BitVec.ofNat 64 d, Enc.idxW T] (by decide) rfl (by decide) hc.w
      ⟨by simp +decide [Env.get, retParams, ctxEnv], by simp +decide [Env.get, retParams, ctxEnv],
        by simp +decide [Env.get, retParams, ctxEnv], trivial⟩ (hW H s d T hpH hd) (fun w0 s1 H1 hp1 _ => ?_)
    have hp01 : C.H <+: H1 := hpH.trans hp1
    refine Knot.specR_tagIteV retW w0 6 (by decide) (by decide) (by simp) (fun htg => ?_) (fun htg => ?_)
    swap
    · rw [ite_eq_right (show ¬ (w0.tag == ETag.forallE) = true by simpa [ETag.forallE] using htg)]
      exact hnone hp1
    rw [ite_eq_left (show (w0.tag == ETag.forallE) = true by simp [htg, ETag.forallE])]
    refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [Env.get, ctxEnv] <;> rfl) ?_
    refine specR_assignI lDh (vv retW) (Enc.idxW w0) (by decide) (by simp +decide [Env.get]) ?_
    refine specR_viewP (C := ctxH C H1) w0 (by simp) (by simp +decide [Env.get] <;> rfl)
      (by simp +decide [Env.get, ctxEnv] <;> rfl) (by decide) (fun v P hv htn _ => ?_)
    have h6 : v.tagN = 6 := by rw [htn, htg]; rfl
    obtain ⟨dom, body, rfl⟩ : ∃ dom b, v = .forallE dom b := by cases v <;> simp [ENodeView.tagN] at h6 ⊢
    have hvb : s1.store.viewBind w0 = some (dom, body) := viewBind_of_view_forallE (by rw [htg]; rfl) hv
    refine specR_runBind (by rw [viewBind_run, hvb]) ?_
    dsimp only
    refine specR_loadI' retDm (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW dom) (by decide) (by simp) (by simp)
      (by simpa [encEView, Enc.encBind] using wordsAt_mem0 P (Enc.idxW dom) [Enc.idxW body] []) ?_
    refine specR_loadI' retBd _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW body) (by decide) (by simp +decide [sev]) rfl
      (by simpa [encEView, Enc.encBind] using wordsAt_mem1 P (Enc.idxW dom) (Enc.idxW body) [] []) ?_
    refine specR_dropM ?_
    have hok1 := ctxOK_H hok H1
    refine ILP.specR_internFVarI (C := ctxH C H1) ra hok1 hc.fv retV (vv retDm) (vv kD) dom d (by omega)
      (by decide) (by simp +decide [Env.get]) (by simp +decide [Env.get, retParams, ctxEnv]) (fun fv s2 => ?_)
    refine ILP.callE_spec (C := ctxH C H1) retB2 ExI.fInst1F [pFu, pH, ExI.pV, ExI.pD]
      [.const (BitVec.ofNat 64 coreWalkFuel), vv retBd, vv retV, .const 0] (ExI.fastBody C)
      [BitVec.ofNat 64 coreWalkFuel, Enc.idxW body, Enc.idxW fv, BitVec.ofNat 64 0] (by decide) rfl (by decide) hc.i1
      ⟨rfl, by simp +decide [Env.get], by simp +decide [Env.get], rfl, trivial⟩
      (ExI.fast_spec ra (ctxH C H1) hok1 (ExIS.codes_H C H1 hc.i1c) s2 coreWalkFuel body fv 0
        CV.coreWalkFuel_lt (by decide)) (fun body2 s3 => ?_)
    refine specR_internAppI (C := ctxH C H1) ra hok1 hc.ap retF2 (vv retF) (vv retV) f fv (by decide)
      (by simp +decide [Env.get, retParams, ctxEnv]) (by simp +decide [Env.get]) (fun f2 s4 => ?_)
    refine specR_assignI retD1 _ (BitVec.ofNat 64 (d + 1)) (by decide)
      (by simp +decide [sev, Env.get, retParams, ctxEnv]; exact word_add1_eq d) ?_
    refine specR_assignI retK1 _ (BitVec.ofNat 64 k) (by decide)
      (by simp +decide [sev, Env.get, retParams, ctxEnv]; exact Ex.ofNat_succ_sub_one _) ?_
    refine specR_callNIH (C := ctxH C H1) retR fRet retParams [vv kFu, vv retK1, vv retD1, vv retF2, vv retB2]
      (retBody mode.verifiedChecks)
      [BitVec.ofNat 64 n, BitVec.ofNat 64 k, BitVec.ofNat 64 (d + 1), Enc.idxW f2, Enc.idxW body2] (by decide) rfl
      (by decide) hc.rt
      ⟨by simp +decide [Env.get, retParams, ctxEnv], by simp +decide [Env.get], by simp +decide [Env.get],
        by simp +decide [Env.get], by simp +decide [Env.get], trivial⟩
      (UD.PostO (ctxH C H1)) (fun r w _ _ => w = optW r) (fun r w s' st ⟨H', hp, hw, hsr⟩ => ⟨H', hp, hw, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu retParams _ rfl hlk)
        (ih H1 s4 (d + 1) (by omega) f2 body2 hp01 (by omega)))
      (fun r w s5 H5 hp5 hw => ?_)
    subst hw
    have hpA : H <+: H5 := hp1.trans hp5
    rcases r with _ | e
    · refine specR_ifI _ 1 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
        (fun h => absurd h (by decide))
      exact hnone hpA
    have hne : optW (some e) ≠ 0 := WB.idxW_succ_ne e
    refine specR_ifI _ 0 (by simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
      (fun h => absurd rfl h) (fun _ => ?_)
    dsimp only
    refine specR_assignI retE _ (Enc.idxW e) (by decide)
      (by simp only [sev, sev_vv]; simp +decide only [Env.get, ↓reduceIte]; exact congrArg some (optW_sub1 e)) ?_
    have hok5 := ctxOK_H hok H5
    refine ILP.callE_spec (C := ctxH C H5) retA ExA.fAbs1F [pFu, ExA.pAd, ExI.pD, pH]
      [.const (BitVec.ofNat 64 coreWalkFuel), vv kD, .const 0, vv retE] (ExA.fastBodyA C)
      [BitVec.ofNat 64 coreWalkFuel, BitVec.ofNat 64 d, BitVec.ofNat 64 0, Enc.idxW e] (by decide) rfl (by decide) hc.a1
      ⟨rfl, by simp +decide [Env.get, retParams, ctxEnv], rfl, by simp, trivial⟩
      (ExA.fastA_spec ra (ctxH C H5) hok5 (codesA_H hc.a1c H5) s5 coreWalkFuel d 0 e CV.coreWalkFuel_lt
        hd (by decide)) (fun ea s6 => ?_)
    refine specR_internLamI (C := ctxH C H5) ra hok5 hc.lam retL (vv retDm) (vv retA) dom ea (by decide)
      (by simp +decide [Env.get]) (by simp) (fun lam s7 => ?_)
    exact specR_returnI _ (optW (some lam)) (by simp [sev, optWG])
      (fun t ht => ⟨H5, hpA, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

theorem rec_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (n : Nat) (C : Ctx)
    (hok : CtxOK C) (hc : RecEtaCodes C mode.verifiedChecks)
    (hI : ∀ (H : List (BitVec 64)) s1 d' e', C.H <+: H → d' < 2 ^ 63 → Callee (σ := σ) (ctxH C H) kParams
      [BitVec.ofNat 64 n, BitVec.ofNat 64 d', Enc.idxW e'] (inferE C fIB) s1 ((knot mode C n).infer d' e')
      (PostK (ctxH C H)))
    (hIO : ∀ (H : List (BitVec 64)) s1 d' e', C.H <+: H → d' < 2 ^ 63 → Callee (σ := σ) (ctxH C H) kParams
      [BitVec.ofNat 64 n, BitVec.ofNat 64 d', Enc.idxW e'] (inferIOE C fIOB) s1 ((knot mode C n).inferIO d' e')
      (PostK (ctxH C H)))
    (hW : ∀ (H : List (BitVec 64)) s1 d' e', C.H <+: H → d' < 2 ^ 63 → Callee (σ := σ) (ctxH C H) kParams
      [BitVec.ofNat 64 n, BitVec.ofNat 64 d', Enc.idxW e'] (whnfE C fWB) s1 ((knot mode C n).whnf d' e')
      (PostK (ctxH C H)))
    (hD : ∀ (H : List (BitVec 64)) s1 d' a b, C.H <+: H → d' < 2 ^ 63 → Callee (σ := σ) (ctxH C H) dParams
      [BitVec.ofNat 64 n, BitVec.ofNat 64 d', Enc.idxW a, Enc.idxW b] (dE C) s1 ((knot mode C n).defeq d' a b)
      (PostB (ctxH C H)))
    (hAI : WaiSpec σ mode n C) :
    ∀ (H : List (BitVec 64)) (s : AState) (d : Nat), d < 2 ^ 63 → ∀ (a b : EIdx), C.H <+: H →
      SpecR (σ := σ) (Pre (ctxH C H) s (recParams.zip [BitVec.ofNat 64 n, BitVec.ofNat 64 d, Enc.idxW a, Enc.idxW b]))
        recBody s (recEtaCert mode (knot mode C n) C.fe d a b) (PostB (ctxH C H)) := by
  intro H s d hd a b hpH
  refine specR_prologue (postB_locals _) (Knot.params_none _ recLocals recParams _ (by decide) (by decide)) ?_
  unfold recEtaCert
  have hfalse : ∀ {Γ : Env} {M : Mem} {D : List MlS} {H' : List (BitVec 64)} {s : AState}, H <+: H' →
      SpecR (σ := σ) (Inv (ctxH C H') s Γ M D) (.return (.const 0)) s (pure false) (PostB (ctxH C H)) :=
    fun {Γ M D H' s} hp => specR_returnI _ 0 rfl (fun t ht => ⟨H', hp, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  refine specR_callNIH (C := ctxH C H) recN fNu [nuE] [vv recA] nuBody
    [Enc.idxW a] (by decide) rfl (by decide) hc.nu
    ⟨by simp +decide [Env.get, recParams, ctxEnv], trivial⟩
    (PostB (ctxH C H)) (fun r_ w _ _ => w = boolW r_) (fun r_ w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [nuE] _ rfl hlk) (nu_spec (ctxH C H) hc.gaf s a))
    (fun g w1 s1 H1 hp1 hw1 => ?_)
  subst hw1
  cases g
  · refine specR_ifI _ 0 (by simp [boolW]) (fun h => absurd rfl h) (fun _ => ?_)
    simp only [Bool.not_false, ↓reduceIte]
    exact hfalse hp1
  refine specR_ifI _ 1 (by simp [boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hp01 : C.H <+: H1 := hpH.trans hp1
  refine specR_callNIH (C := ctxH C H1) recP fRep [repE] [vv recB] (repBody C)
    [Enc.idxW b] (by decide) rfl (by decide) hc.rp
    ⟨by simp +decide [Env.get, recParams, ctxEnv], trivial⟩
    (PostONat (ctxH C H1)) (fun o w _ _ => w = optWG (BitVec.ofNat 64) o ∧ ∀ k, o = some k → k + 1 < 2 ^ 64)
    (fun o w s' st ⟨H', hp', hw, hb, hsr⟩ => ⟨H', hp', ⟨hw, hb⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [repE] _ rfl hlk)
      (rep_spec (ctxH C H1) (ctxOK_H hok H1) ⟨hc.rpc.gaf, hc.rpc.mg, hc.rpc.mp, hc.rpc.na, hc.rpc.rme⟩ s1 b))
    (fun o w s2 H2 hp2 ⟨hw, hkb⟩ => ?_)
  subst hw
  have hp02 : C.H <+: H2 := hp01.trans hp2
  rcases o with _ | k
  · refine specR_ifI _ 1 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
      (fun h => absurd h (by decide))
    exact hfalse (hp1.trans hp2)
  have hk := hkb k rfl
  have hkw : optWG (BitVec.ofNat 64) (some k) = BitVec.ofNat 64 (k + 1) := by
    simp only [optWG]; exact word_add1_eq k
  rw [hkw]
  have hne := ofNat_succ_ne k (by omega)
  refine specR_ifI _ 0 (by simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
    (fun h => absurd rfl h) (fun _ => ?_)
  dsimp only
  refine Big.specR_callKC (C := ctxH C H2) recT fIO kParams [vv kFu, vv kD, vv recB] (inferIOE C fIOB)
    [BitVec.ofNat 64 n, BitVec.ofNat 64 d, Enc.idxW b] (by decide) rfl (by decide) hc.io
    ⟨by simp +decide [Env.get, recParams, ctxEnv], by simp +decide [Env.get, recParams, ctxEnv],
      by simp +decide [Env.get, recParams, ctxEnv], trivial⟩ (hIO H2 s2 d b hp02 hd) (fun tb s3 H3 hp3 _ => ?_)
  have hp03 : C.H <+: H3 := hp02.trans hp3
  refine specR_callNIH (C := ctxH C H3) recL fRet retParams
    [vv kFu, .op .sub [vv recP, .const 1], vv kD, vv recB, vv recT] (retBody mode.verifiedChecks)
    [BitVec.ofNat 64 n, BitVec.ofNat 64 k, BitVec.ofNat 64 d, Enc.idxW b, Enc.idxW tb] (by decide) rfl
    (by decide) hc.rt
    ⟨by simp +decide [Env.get, recParams, ctxEnv],
      by simp +decide [sev, Env.get]; exact Ex.ofNat_succ_sub_one _,
      by simp +decide [Env.get, recParams, ctxEnv], by simp +decide [Env.get, recParams, ctxEnv], by simp, trivial⟩
    (UD.PostO (ctxH C H3)) (fun r w _ _ => w = optW r) (fun r w s' st ⟨H', hp, hw, hsr⟩ => ⟨H', hp, hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu retParams _ rfl hlk)
      (ret_spec ra mode n C hok hc hI hW hD hAI k H3 s3 d hd b tb hp03 hk))
    (fun r w s4 H4 hp4 hw => ?_)
  subst hw
  have hpA : H <+: H4 := hp1.trans (hp2.trans (hp3.trans hp4))
  have hp04 : C.H <+: H4 := hpH.trans hpA
  rcases r with _ | lam
  · refine specR_ifI _ 1 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
      (fun h => absurd h (by decide))
    exact hfalse hpA
  have hne : optW (some lam) ≠ 0 := WB.idxW_succ_ne lam
  refine specR_ifI _ 0 (by simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
    (fun h => absurd rfl h) (fun _ => ?_)
  dsimp only
  refine specR_congr (m' := (knot mode C n).defeq d a lam >>= fun r => pure r) (by simp) ?_
  refine specR_callNIH (C := ctxH C H4) recR fD dParams [vv kFu, vv kD, vv recA, .op .sub [vv recL, .const 1]] (dE C)
    [BitVec.ofNat 64 n, BitVec.ofNat 64 d, Enc.idxW a, Enc.idxW lam] (by decide) rfl (by decide) hc.d
    ⟨by simp +decide [Env.get, recParams, ctxEnv], by simp +decide [Env.get, recParams, ctxEnv],
      by simp +decide [Env.get, recParams, ctxEnv],
      by simp only [sev, sev_vv]; simp +decide only [Env.get, ↓reduceIte]; exact congrArg some (optW_sub1 lam), trivial⟩
    (PostB (ctxH C H4)) (fun r_ w _ _ => w = boolW r_) (fun r_ w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => hD H4 s4 d a lam hp04 hd u hu (fun i hi _ => hlk i (by omega)))
    (fun q w5 s5 H5 hp5 hw5 => ?_)
  subst hw5
  exact specR_returnI _ (boolW q) (by simp) (fun t ht => ⟨H5, hpA.trans hp5, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.WC
