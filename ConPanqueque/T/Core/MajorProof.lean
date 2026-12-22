import ConPanqueque.T.Core.RecEtaFam
import ConPanqueque.T.Core.ProofPW
import ConPanqueque.T.Core.IsPropType
import ConPanqueque.T.SRFacts
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# `majorIsProof`, `prepareMajorProof`

`majorIsProof`: the rules' family (`rulesNeverZero`), the two head-symbol readers, and only then the inferred type.
`prepareMajorProof` takes the classified major as its word (`encMV`) and returns that word where the major is a proof.
-/

namespace ConPanqueque.T.WC

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big
open ConPanqueque.V.Enc

def mpR := ofString "mip_r"
def mpM := ofString "mip_m"
def mpB := ofString "mip_b"
def mpT := ofString "mip_t"
def fMip := ofString "majorIsProof"

def mipParams : List MlS := [kFu, kD, mpR, mpM]
def mipLocals : List MlS := [mpB, mpT]
def mipBody : ProgHOL 64 := prologue mipLocals
  (.seq (.call (some (some (.local, mpB), none)) fRnz [vv mpR])
  (.ite (vv mpB) (.return (.const 0))
  (.seq (.call (some (some (.local, mpB), none)) fNpf [.const (BitVec.ofNat 64 coreWalkFuel), vv mpM])
  (.ite (vv mpB) (.return (.const 0))
  (.seq (.call (some (some (.local, mpB), none)) fIpf [.const (BitVec.ofNat 64 coreWalkFuel), vv mpM])
  (.ite (vv mpB) (.return (.const 1))
  (.seq (.call (some (some (.local, mpT), none)) fIO [vv kFu, vv kD, vv mpM])
  (.seq (.call (some (some (.local, mpB), none)) fIpy [vv kFu, vv kD, vv mpT])
  (.return (vv mpB))))))))))

def pmpE := ofString "pmp_e"
def pmpX := ofString "pmp_x"
def pmpLocals : List MlS := [pmpE, pmpX]
/-- Parameters `pmParams`; the last word is the classified major (`encMV`). -/
def pmpBody : ProgHOL 64 := prologue pmpLocals
  (.seq (.assign .local pmpE (.shift .lsr (vv pmM) (.const 1)))
  (.seq (.call (some (some (.local, pmpX), none)) fMip [vv kFu, vv kD, vv pmR, vv pmpE])
  (.ite (vv pmpX) (.return (vv pmM))
  (.seq (.call (some (some (.local, pmpX), none)) fPw [vv kFu, vv kD, vv pmC, vv pmK, vv pmR, vv pmpE])
  (.return (vv pmpX))))))

/-- The code `majorIsProof` calls. -/
structure MipCodes (C : Ctx) : Prop where
  rnz : C.code.lookup fRnz = some (rmfParams.map (fun p => (p, ShapeHOL.one)), rnzBody C, .one)
  mg : C.code.lookup fMemoGet = some ([(pG, .one), (pLen, .one)], memoGetBody, .one)
  mp : C.code.lookup fMemoProbe = some ([(pG, .one), (pLen, .one)], memoProbeBody, .one)
  np : C.code.lookup fNpf = some (npfParams.map (fun p => (p, ShapeHOL.one)), npfBody C, .one)
  ip : C.code.lookup fIpf = some (ipfParams.map (fun p => (p, ShapeHOL.one)), ipfBody C, .one)
  ipc : IpfCodes C
  ipy : C.code.lookup fIpy = some (ipyParams.map (fun p => (p, ShapeHOL.one)), ipyBody C, .one)
  ipyc : IpyCodes C

/-- The code `prepareMajorProof` calls. -/
structure PmpCodes (C : Ctx) (Brs : ProgHOL 64) : Prop where
  mip : C.code.lookup fMip = some (mipParams.map (fun p => (p, ShapeHOL.one)), mipBody, .one)
  mipc : MipCodes C
  pm : PmCodes C Brs

section
variable {σ : Type}

theorem mip_spec (mode : ConLeche.CheckMode) (n : Nat) (C : Ctx) (hok : CtxOK C) (hc : MipCodes C)
    (s : AState) (d : Nat) (rules : List IRecRule) (rw : BitVec 64) (hr : RulesE C.EB C.EH rw rules) (m : EIdx)
    (hIO : ∀ (H : List (BitVec 64)) s1, C.H <+: H → ∀ e', Callee (σ := σ) (ctxH C H) kParams
      [BitVec.ofNat 64 n, BitVec.ofNat 64 d, Enc.idxW e'] (inferIOE C fIOB) s1 ((knot mode C n).inferIO d e')
      (PostK (ctxH C H)))
    (hW : ∀ (H : List (BitVec 64)) s1, C.H <+: H → ∀ e', Callee (σ := σ) (ctxH C H) kParams
      [BitVec.ofNat 64 n, BitVec.ofNat 64 d, Enc.idxW e'] (whnfE C fWB) s1 ((knot mode C n).whnf d e')
      (PostK (ctxH C H)))
    (hLE : ∀ (H : List (BitVec 64)) s1 (u v : LIdx), C.H <+: H → (denoteL s1.store.ls u).isSome = true →
      (denoteL s1.store.ls v).isSome = true →
      SpecR (σ := σ) (Pre (ctxH C H) s1 [(LEq.pLa, Enc.idxW u), (LEq.pLb, Enc.idxW v)]) LLeq.eqvBody s1 (lvlEq? u v)
        (LLeq.PostLB (ctxH C H))) :
    ∀ (H : List (BitVec 64)), C.H <+: H →
      SpecR (σ := σ) (Pre (ctxH C H) s (mipParams.zip [BitVec.ofNat 64 n, BitVec.ofNat 64 d, rw, Enc.idxW m]))
        mipBody s (majorIsProof (knot mode C n) C.fe d rules m) (PostB (ctxH C H)) := by
  intro H hpH
  refine specR_prologue (Knot.postB_locals _) (Knot.params_none _ mipLocals mipParams _ (by decide) (by decide)) ?_
  unfold majorIsProof
  refine specR_callPure (C := ctxH C H) mpB fRnz rmfParams [vv mpR] (rnzBody C) [rw] (rulesNeverZero C.fe rules)
    (by decide) rfl (by decide) hc.rnz ⟨by simp +decide [Env.get, mipParams, ctxEnv], trivial⟩
    (PostB (ctxH C H)) (fun b w _ _ => w = boolW b) (fun b w s' st ⟨H', hp, hw, hsr⟩ => ⟨H', hp, hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu rmfParams _ rfl hlk)
      (rmf_spec false (ctxH C H) (ctxOK_H hok H) hc.mg hc.mp s rw rules hr)) (fun w1 H1 hp1 hw1 => ?_)
  subst hw1
  have hp01 : C.H <+: H1 := hpH.trans hp1
  have hret : ∀ (b : Bool) {Γ : Env} {M : Mem} {D : List MlS} {H' : List (BitVec 64)} {s' : AState} (e : ExpHOL 64),
      H <+: H' → sev Γ e = some (boolW b) →
      SpecR (σ := σ) (Inv (ctxH C H') s' Γ M D) (.return e) s' (pure b) (PostB (ctxH C H)) :=
    fun b Γ M D H' s' e hp he => specR_returnI _ (boolW b) he
      (fun t ht => ⟨H', hp, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  cases rulesNeverZero C.fe rules
  swap
  · refine specR_ifI _ 1 (by simp [boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
    rw [ite_eq_left rfl]
    exact hret false _ hp1 rfl
  refine specR_ifI _ 0 (by simp [boolW]) (fun h => absurd rfl h) (fun _ => ?_)
  rw [ite_eq_right (by decide)]
  refine specR_atEntry fun t0 ht0 => ?_
  have h0 : SR C s t0 := sr_weakenH (show SR (ctxH C H1) s t0 from ht0.sr) hp01
  refine specR_callNIH (C := ctxH C H1) mpB fNpf npfParams [.const (BitVec.ofNat 64 coreWalkFuel), vv mpM] (npfBody C)
    [BitVec.ofNat 64 coreWalkFuel, Enc.idxW m] (by decide) rfl (by decide) hc.np
    ⟨by simp [sev], by simp +decide [Env.get, mipParams, ctxEnv], trivial⟩
    (PostRB (ctxH C H1) s) (fun b w s' H' => RdStep s s' ∧ w = boolW b)
    (fun b w s' st ⟨hst, hw, H', hp', hsr⟩ => ⟨H', hp', ⟨hst, hw⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu npfParams _ rfl hlk)
      (npf_spec C hok hc.ipc s (sr_lwf h0) ⟨h0.cok.rn, h0.cok.rl, h0.cok.rls⟩ (sr_sortDen h0) (sr_lpDen h0)
        (sr_lpLen' h0) (sr_lsDen h0) (fun T tb hT => sr_tblSize h0 hT) coreWalkFuel m H1 hp01 (by decide)))
    (fun x w s2 H2 hp2 ⟨_, hw⟩ => ?_)
  subst hw
  have hp02 : C.H <+: H2 := hp01.trans hp2
  cases x
  swap
  · refine specR_ifI _ 1 (by simp [boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
    rw [ite_eq_left rfl]
    exact hret false _ (hp1.trans hp2) rfl
  refine specR_ifI _ 0 (by simp [boolW]) (fun h => absurd rfl h) (fun _ => ?_)
  rw [ite_eq_right (by decide)]
  refine specR_atEntry fun t1 ht1 => ?_
  have h1 : SR C s2 t1 := sr_weakenH (show SR (ctxH C H2) s2 t1 from ht1.sr) hp02
  refine specR_callNIH (C := ctxH C H2) mpB fIpf ipfParams [.const (BitVec.ofNat 64 coreWalkFuel), vv mpM] (ipfBody C)
    [BitVec.ofNat 64 coreWalkFuel, Enc.idxW m] (by decide) rfl (by decide) hc.ip
    ⟨by simp [sev], by simp +decide [Env.get, mipParams, ctxEnv], trivial⟩
    (PostRB (ctxH C H2) s2) (fun b w s' H' => RdStep s2 s' ∧ w = boolW b)
    (fun b w s' st ⟨hst, hw, H', hp', hsr⟩ => ⟨H', hp', ⟨hst, hw⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ipfParams _ rfl hlk)
      (ipf_spec C hok hc.ipc s2 (sr_lwf h1) ⟨h1.cok.rn, h1.cok.rl, h1.cok.rls⟩ (sr_sortDen h1) (sr_lpDen h1)
        (sr_lpLen' h1) (sr_lsDen h1) (fun T tb hT => sr_tblSize h1 hT) coreWalkFuel m H2 hp02 (by decide)))
    (fun x w s3 H3 hp3 ⟨_, hw⟩ => ?_)
  subst hw
  have hp03 : C.H <+: H3 := hp02.trans hp3
  cases x
  swap
  · refine specR_ifI _ 1 (by simp [boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
    rw [ite_eq_left rfl]
    exact hret true _ (hp1.trans (hp2.trans hp3)) rfl
  refine specR_ifI _ 0 (by simp [boolW]) (fun h => absurd rfl h) (fun _ => ?_)
  rw [ite_eq_right (by decide)]
  refine Big.specR_callKC (C := ctxH C H3) mpT fIO kParams [vv kFu, vv kD, vv mpM] (inferIOE C fIOB)
    [BitVec.ofNat 64 n, BitVec.ofNat 64 d, Enc.idxW m] (by decide) rfl (by decide) hc.ipyc.io
    ⟨by simp +decide [Env.get, mipParams, ctxEnv], by simp +decide [Env.get, mipParams, ctxEnv],
      by simp +decide [Env.get, mipParams, ctxEnv], trivial⟩ (hIO H3 s3 hp03 m) (fun ta s4 H4 hp4 _ => ?_)
  have hp04 : C.H <+: H4 := hp03.trans hp4
  refine specR_congr (m' := isPropType (knot mode C n) d ta >>= fun r => pure r) (by simp) ?_
  refine specR_callNIH (C := ctxH C H4) mpB fIpy ipyParams [vv kFu, vv kD, vv mpT] (ipyBody C)
    [BitVec.ofNat 64 n, BitVec.ofNat 64 d, Enc.idxW ta] (by decide) rfl (by decide) hc.ipy
    ⟨by simp +decide [Env.get, mipParams, ctxEnv], by simp +decide [Env.get, mipParams, ctxEnv], by simp, trivial⟩
    (PostB (ctxH C H4)) (fun b w s' H' => w = boolW b)
    (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ipyParams _ rfl hlk)
      (ipy_spec mode n C hok hc.ipyc s4 d ta hIO hW hLE H4 hp04))
    (fun r w s5 H5 hp5 hw => ?_)
  subst hw
  exact hret r _ (hp1.trans (hp2.trans (hp3.trans (hp4.trans hp5)))) (by simp)

theorem pmp_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (n : Nat) (C : Ctx)
    (hok : CtxOK C) (Brs : ProgHOL 64) (hc : PmpCodes C Brs)
    (s : AState) (d : Nat) (c : NIdx) (isK : Bool) (rules : List IRecRule) (rw : BitVec 64)
    (hr : RulesE C.EB C.EH rw rules) (vE : MajorView)
    (hIO : ∀ (H : List (BitVec 64)) s1, C.H <+: H → ∀ e', Callee (σ := σ) (ctxH C H) kParams
      [BitVec.ofNat 64 n, BitVec.ofNat 64 d, Enc.idxW e'] (inferIOE C fIOB) s1 ((knot mode C n).inferIO d e')
      (PostK (ctxH C H)))
    (hW : ∀ (H : List (BitVec 64)) s1, C.H <+: H → ∀ e', Callee (σ := σ) (ctxH C H) kParams
      [BitVec.ofNat 64 n, BitVec.ofNat 64 d, Enc.idxW e'] (whnfE C fWB) s1 ((knot mode C n).whnf d e')
      (PostK (ctxH C H)))
    (hLE : ∀ (H : List (BitVec 64)) s1 (u v : LIdx), C.H <+: H → (denoteL s1.store.ls u).isSome = true →
      (denoteL s1.store.ls v).isSome = true →
      SpecR (σ := σ) (Pre (ctxH C H) s1 [(LEq.pLa, Enc.idxW u), (LEq.pLb, Enc.idxW v)]) LLeq.eqvBody s1 (lvlEq? u v)
        (LLeq.PostLB (ctxH C H)))
    (hRs : ∀ (m' : EIdx) (H : List (BitVec 64)) s1, C.H <+: H →
      SpecR (σ := σ) (Pre (ctxH C H) s1 (pmParams.zip [BitVec.ofNat 64 n, BitVec.ofNat 64 d, Enc.idxW c, boolW isK, rw,
        Enc.idxW m'])) Brs s1 (majorToCtorRescue mode (knot mode C n) C.fe d c isK rules m') (PostK (ctxH C H))) :
    ∀ (H : List (BitVec 64)), C.H <+: H →
      SpecR (σ := σ) (Pre (ctxH C H) s (pmParams.zip [BitVec.ofNat 64 n, BitVec.ofNat 64 d, Enc.idxW c, boolW isK, rw,
        encMV vE])) pmpBody s (prepareMajorProof mode (knot mode C n) C.fe d c isK rules vE) (PostMV (ctxH C H)) := by
  intro H hpH
  refine specR_prologue (postMV_locals _) (Knot.params_none _ pmpLocals pmParams _ (by decide) (by decide)) ?_
  unfold prepareMajorProof
  refine specR_assignI pmpE _ (Enc.idxW vE.expr) (by decide)
    (by simp +decide [sev, Env.get, pmParams, ctxEnv]; exact encMV_shr1 _) ?_
  refine specR_callNIH (C := ctxH C H) pmpX fMip mipParams [vv kFu, vv kD, vv pmR, vv pmpE] mipBody
    [BitVec.ofNat 64 n, BitVec.ofNat 64 d, rw, Enc.idxW vE.expr] (by decide) rfl (by decide) hc.mip
    ⟨by simp +decide [Env.get, pmParams, ctxEnv], by simp +decide [Env.get, pmParams, ctxEnv],
      by simp +decide [Env.get, pmParams, ctxEnv], by simp, trivial⟩
    (PostB (ctxH C H)) (fun b w s' H' => w = boolW b)
    (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu mipParams _ rfl hlk)
      (mip_spec mode n C hok hc.mipc s d rules rw hr vE.expr hIO hW hLE H hpH))
    (fun b w s1 H1 hp1 hw => ?_)
  subst hw
  have hp01 : C.H <+: H1 := hpH.trans hp1
  cases b
  swap
  · refine specR_ifI _ 1 (by simp [boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
    rw [ite_eq_left rfl]
    exact specR_returnI _ (encMV vE) (by simp +decide [Env.get, pmParams, ctxEnv])
      (fun t ht => ⟨H1, hp1, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  refine specR_ifI _ 0 (by simp [boolW]) (fun h => absurd rfl h) (fun _ => ?_)
  rw [ite_eq_right (by decide)]
  refine specR_congr (m' := prepareMajorWhnf mode (knot mode C n) C.fe d c isK rules vE.expr >>= fun r => pure r)
    (by simp) ?_
  refine specR_callNIH (C := ctxH C H1) pmpX fPw pmParams [vv kFu, vv kD, vv pmC, vv pmK, vv pmR, vv pmpE] pwBody
    [BitVec.ofNat 64 n, BitVec.ofNat 64 d, Enc.idxW c, boolW isK, rw, Enc.idxW vE.expr] (by decide) rfl
    (by decide) hc.pm.pw
    ⟨by simp +decide [Env.get, pmParams, ctxEnv], by simp +decide [Env.get, pmParams, ctxEnv],
      by simp +decide [Env.get, pmParams, ctxEnv], by simp +decide [Env.get, pmParams, ctxEnv],
      by simp +decide [Env.get, pmParams, ctxEnv], by simp +decide [Env.get, pmParams, ctxEnv], trivial⟩
    (PostMV (ctxH C H1)) (fun v w _ _ => w = encMV v) (fun v w s' st ⟨H', hp, hw, hsr⟩ => ⟨H', hp, hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu pmParams _ rfl hlk)
      (pw_spec ra mode n (ctxH C H1) (ctxOK_H hok H1) Brs (pmCodes_H hc.pm H1) s1 d c isK rules rw vE.expr
        (fun H s2 hp e' => hW H s2 (hp01.trans hp) e') (fun m' H s2 hp => hRs m' H s2 (hp01.trans hp))))
    (fun v' w s3 H3 hp3 hw => ?_)
  subst hw
  exact specR_returnI _ (encMV v') (by simp)
    (fun t ht => ⟨H3, hp1.trans hp3, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.WC
