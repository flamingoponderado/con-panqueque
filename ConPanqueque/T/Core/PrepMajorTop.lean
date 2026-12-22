import ConPanqueque.T.Core.MajorProof
import ConPanqueque.T.Core.IotaBody
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# `prepareMajor`

The K path classifies the major as found. Otherwise the structure rescues run on the major as found; a constructor
application other than `Nat.succ`'s is the answer, and every other major is head-normalized unless it is a proof
(`majorIsProof`), which stays stuck. A `Nat.succ` application that is a proof hangs: `Nat` is not a proposition.
-/

namespace ConPanqueque.T.WC

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.Str
open ConPanqueque.V.Enc

def pmLocals : List MlS := [pmB, pmV, pmE, pmS, pmX]
/-- The head-normalizing arm, on `pmE`. -/
def pmWhnf : ProgHOL 64 :=
  .seq (.call (some (some (.local, pmX), none)) fPw [vv kFu, vv kD, vv pmC, vv pmK, vv pmR, vv pmE])
    (.return (vv pmX))
def pmBody : ProgHOL 64 := prologue pmLocals
  (.ite (vv pmK)
    (.seq (.call (some (some (.local, pmX), none)) fMc [vv kFu, vv kD, vv pmC, vv pmK, vv pmR, vv pmM])
    (.return (vv pmX)))
    (.seq (.call (some (some (.local, pmV), none)) fMc [vv kFu, vv kD, vv pmC, vv pmK, vv pmR, vv pmM])
    (.seq (.assign .local pmE (.shift .lsr (vv pmV) (.const 1)))
    (.ite (.op .and [vv pmV, .const 1])
      (.seq (.call (some (some (.local, pmS), none)) fNs [vv pmE])
      (.ite (vv pmS)
        (.seq (.call (some (some (.local, pmS), none)) fMip [vv kFu, vv kD, vv pmR, vv pmE])
        (.ite (vv pmS) hang pmWhnf))
        (.return (vv pmV))))
      (.seq (.call (some (some (.local, pmS), none)) fMip [vv kFu, vv kD, vv pmR, vv pmE])
      (.ite (vv pmS) (.return (vv pmV)) pmWhnf))))))

section
variable {σ : Type}

theorem pm_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ pmLocals → (ctxEnv C ++ pmParams.zip vals).get x = none :=
  Knot.params_none C pmLocals pmParams vals (by decide) (by decide)

theorem postMVc_locals (C : Ctx) : ∀ (a : MajorView) w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostMVc C a w s' st → PostMVc C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨⟨H', hp, hw, hsr⟩, hv⟩ => ⟨⟨H', hp, hw, sr_of_eq hsr rfl rfl rfl rfl⟩, hv⟩

theorem pm_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (n : Nat) (C : Ctx)
    (hok : CtxOK C) (Brs : ProgHOL 64) (hc : PmpCodes C Brs)
    (s : AState) (d : Nat) (c : NIdx) (isK' : Bool) (rules : List IRecRule) (rw : BitVec 64) (m : EIdx)
    (hr : RulesE C.EB C.EH rw rules)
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
      SpecR (σ := σ) (Pre (ctxH C H) s1 (pmParams.zip [BitVec.ofNat 64 n, BitVec.ofNat 64 d, Enc.idxW c, boolW isK',
        rw, Enc.idxW m'])) Brs s1 (majorToCtorRescue mode (knot mode C n) C.fe d c isK' rules m')
        (PostK (ctxH C H))) :
    SpecR (σ := σ) (Pre C s (pmParams.zip [BitVec.ofNat 64 n, BitVec.ofNat 64 d, Enc.idxW c, boolW isK', rw,
      Enc.idxW m])) pmBody s (prepareMajor mode (knot mode C n) C.fe d c isK' rules m) (PostMVc C) := by
  refine specR_prologue (postMVc_locals C) (pm_none C _) ?_
  unfold prepareMajor
  cases isK'
  swap
  · refine specR_ifI _ 1 (by simp +decide [Env.get, pmParams, ctxEnv, boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
    simp only [ite_true]
    refine specR_congr (m' := majorToCtor mode (knot mode C n) C.fe d c true rules m >>= fun r => pure r) (by simp) ?_
    refine specR_callNIH pmX fMc pmParams [vv kFu, vv kD, vv pmC, vv pmK, vv pmR, vv pmM] mcBody
      [BitVec.ofNat 64 n, BitVec.ofNat 64 d, Enc.idxW c, boolW true, rw, Enc.idxW m] (by decide) rfl (by decide)
      hc.pm.mc
      ⟨by simp +decide [Env.get, pmParams, ctxEnv], by simp +decide [Env.get, pmParams, ctxEnv],
        by simp +decide [Env.get, pmParams, ctxEnv], by simp +decide [Env.get, pmParams, ctxEnv],
        by simp +decide [Env.get, pmParams, ctxEnv], by simp +decide [Env.get, pmParams, ctxEnv], trivial⟩
      (PostMVc C) (fun v w s' _ => CtorOK C.fe v s' ∧ w = encMV v)
      (fun v w s' st ⟨⟨H', hp, hw, hsr⟩, hv⟩ => ⟨H', hp, ⟨hv, hw⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu pmParams _ rfl hlk)
        (specR_mono (specR_run (mc_spec mode n C hok hc.pm.cw Brs hc.pm.rs s d c true rules rw m
          (fun H s2 hp => hRs m H s2 hp))) (fun _ h => h)
          (fun v w s' st ⟨hr, h⟩ => ⟨h, majorToCtor_view _ _ _ _ _ _ _ _ _ _ _ hr⟩)))
        (fun v w s1 H1 hp1 ⟨hv, hw⟩ => ?_)
    subst hw
    exact specR_returnI _ (encMV v) (by simp)
        (fun t ht => ⟨⟨H1, hp1, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩, hv⟩)
  refine specR_ifI _ 0 (by simp +decide [Env.get, pmParams, ctxEnv, boolW]) (fun h => absurd rfl h) (fun _ => ?_)
  simp only [Bool.false_eq_true, ite_false]
  refine specR_callNIH pmV fMc pmParams [vv kFu, vv kD, vv pmC, vv pmK, vv pmR, vv pmM] mcBody
    [BitVec.ofNat 64 n, BitVec.ofNat 64 d, Enc.idxW c, boolW false, rw, Enc.idxW m] (by decide) rfl (by decide)
    hc.pm.mc
    ⟨by simp +decide [Env.get, pmParams, ctxEnv], by simp +decide [Env.get, pmParams, ctxEnv],
      by simp +decide [Env.get, pmParams, ctxEnv], by simp +decide [Env.get, pmParams, ctxEnv],
      by simp +decide [Env.get, pmParams, ctxEnv], by simp +decide [Env.get, pmParams, ctxEnv], trivial⟩
    (PostMVc C) (fun v w s' _ => CtorOK C.fe v s' ∧ w = encMV v)
    (fun v w s' st ⟨⟨H', hp, hw, hsr⟩, hv⟩ => ⟨H', hp, ⟨hv, hw⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu pmParams _ rfl hlk)
      (specR_mono (specR_run (mc_spec mode n C hok hc.pm.cw Brs hc.pm.rs s d c false rules rw m
        (fun H s2 hp => hRs m H s2 hp))) (fun _ h => h)
        (fun v w s' st ⟨hr, h⟩ => ⟨h, majorToCtor_view _ _ _ _ _ _ _ _ _ _ _ hr⟩)))
    (fun vE w s1 H1 hp1 ⟨hv, hw⟩ => ?_)
  subst hw
  have hok1 := ctxOK_H hok H1
  refine specR_assignI pmE _ (Enc.idxW vE.expr) (by decide) (by simp [sev]; exact encMV_shr1 _) ?_
  -- the head-normalizing arm
  have hwh : ∀ (Γ : Env) (M : Mem) (H2 : List (BitVec 64)) (s2 : AState), C.H <+: H2 →
      Γ.get kFu = some (BitVec.ofNat 64 n) → Γ.get kD = some (BitVec.ofNat 64 d) → Γ.get pmC = some (Enc.idxW c) →
      Γ.get pmK = some (boolW false) → Γ.get pmR = some rw → Γ.get pmE = some (Enc.idxW vE.expr) →
      SpecR (σ := σ) (Inv (ctxH C H2) s2 Γ M (ctxLocals ++ pmLocals)) pmWhnf s2
        (prepareMajorWhnf mode (knot mode C n) C.fe d c false rules vE.expr) (PostMVc C) := by
    intro Γ M H2 s2 hp2 g1 g2 g3 g4 g5 g6
    refine specR_congr (m' := prepareMajorWhnf mode (knot mode C n) C.fe d c false rules vE.expr >>= fun r => pure r)
      (by simp) ?_
    refine specR_callNIH (C := ctxH C H2) pmX fPw pmParams [vv kFu, vv kD, vv pmC, vv pmK, vv pmR, vv pmE] pwBody
      [BitVec.ofNat 64 n, BitVec.ofNat 64 d, Enc.idxW c, boolW false, rw, Enc.idxW vE.expr] (by decide) rfl
      (by decide) hc.pm.pw
      ⟨by simpa using g1, by simpa using g2, by simpa using g3, by simpa using g4, by simpa using g5,
        by simpa using g6, trivial⟩
      (PostMVc (ctxH C H2)) (fun v w s' _ => CtorOK C.fe v s' ∧ w = encMV v)
      (fun v w s' st ⟨⟨H', hp, hw, hsr⟩, hv⟩ => ⟨H', hp, ⟨hv, hw⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu pmParams _ rfl hlk)
        (specR_mono (specR_run (pw_spec ra mode n (ctxH C H2) (ctxOK_H hok H2) Brs (pmCodes_H hc.pm H2) s2 d c false
          rules rw vE.expr (fun H s3 hp e' => hW H s3 (hp2.trans hp) e')
          (fun m' H s3 hp => hRs m' H s3 (hp2.trans hp)))) (fun _ h => h)
          (fun v w s' st ⟨hr, h⟩ => ⟨h, prepareMajorWhnf_view _ _ _ _ _ _ _ _ _ _ _ hr⟩)))
      (fun v' w s3 H3 hp3 ⟨hv, hw⟩ => ?_)
    subst hw
    exact specR_returnI _ (encMV v') (by simp)
      (fun t ht => ⟨⟨H3, hp2.trans hp3, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩, hv⟩)
  cases hct : vE.isCtor
  · refine specR_ifI _ 0 (by simp [sev, encMV_and1, hct]) (fun h => absurd rfl h) (fun _ => ?_)
    simp only [Bool.false_eq_true, ite_false]
    unfold prepareMajorProof
    refine specR_callNIH (C := ctxH C H1) pmS fMip mipParams [vv kFu, vv kD, vv pmR, vv pmE] mipBody
      [BitVec.ofNat 64 n, BitVec.ofNat 64 d, rw, Enc.idxW vE.expr] (by decide) rfl (by decide) hc.mip
      ⟨by simp +decide [Env.get, pmParams, ctxEnv], by simp +decide [Env.get, pmParams, ctxEnv],
        by simp +decide [Env.get, pmParams, ctxEnv], by simp, trivial⟩
      (Knot.PostB (ctxH C H1)) (fun b w s' H' => w = boolW b)
      (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu mipParams _ rfl hlk)
        (mip_spec mode n C hok hc.mipc s1 d rules rw hr vE.expr hIO hW hLE H1 hp1))
      (fun b w s3 H3 hp3 hw => ?_)
    subst hw
    have hp03 : C.H <+: H3 := hp1.trans hp3
    cases b
    swap
    · refine specR_ifI _ 1 (by simp [sev, boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
      rw [ite_eq_left rfl]
      exact specR_returnI _ (encMV vE) (by simp)
        (fun t ht => ⟨⟨H3, hp03, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩, fun h => by rw [hct] at h; cases h⟩)
    refine specR_ifI _ 0 (by simp [sev, boolW]) (fun h => absurd rfl h) (fun _ => ?_)
    rw [ite_eq_right (by decide)]
    exact hwh _ _ H3 s3 hp03 (by simp +decide [Env.get, pmParams, ctxEnv]) (by simp +decide [Env.get, pmParams, ctxEnv])
      (by simp +decide [Env.get, pmParams, ctxEnv]) (by simp +decide [Env.get, pmParams, ctxEnv])
      (by simp +decide [Env.get, pmParams, ctxEnv]) (by simp)
  · refine specR_ifI _ 1 (by simp [sev, encMV_and1, hct]) (fun _ => ?_) (fun h => absurd h (by decide))
    simp only [ite_true]
    refine specR_callNIH (C := ctxH C H1) pmS fNs [nsE] [vv pmE] (nsBody C) [Enc.idxW vE.expr] (by decide) rfl
      (by decide) hc.pm.ns ⟨by simp, trivial⟩ (fun b w s' st => isNatSuccApp vE.expr s1 = .ok (b, s') ∧
        Knot.PostB (ctxH C H1) b w s' st) (fun b w s' _ => s' = s1 ∧ w = boolW b)
      (fun b w s' st ⟨hr, H', hp, hw, hsr⟩ => ⟨H', hp, ⟨RO.isNatSuccApp vE.expr s1 b s' hr, hw⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [nsE] _ rfl hlk)
        (specR_run (ns_spec (ctxH C H1) hok1 s1 vE.expr)))
      (fun b w s2 H2 hp2 ⟨hs, hw⟩ => ?_)
    subst hs; subst hw
    have hp02 : C.H <+: H2 := hp1.trans hp2
    cases b
    · refine specR_ifI _ 0 (by simp [sev, boolW]) (fun h => absurd rfl h) (fun _ => ?_)
      simp only [Bool.false_eq_true, ite_false]
      exact specR_returnI _ (encMV vE) (by simp)
        (fun t ht => ⟨⟨H2, hp02, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩, hv⟩)
    refine specR_ifI _ 1 (by simp [sev, boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
    simp only [ite_true]
    unfold prepareMajorProof
    refine specR_callNIH (C := ctxH C H2) pmS fMip mipParams [vv kFu, vv kD, vv pmR, vv pmE] mipBody
      [BitVec.ofNat 64 n, BitVec.ofNat 64 d, rw, Enc.idxW vE.expr] (by decide) rfl (by decide) hc.mip
      ⟨by simp +decide [Env.get, pmParams, ctxEnv], by simp +decide [Env.get, pmParams, ctxEnv],
        by simp +decide [Env.get, pmParams, ctxEnv], by simp, trivial⟩
      (Knot.PostB (ctxH C H2)) (fun b w s' H' => w = boolW b)
      (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu mipParams _ rfl hlk)
        (mip_spec mode n C hok hc.mipc _ d rules rw hr vE.expr hIO hW hLE H2 hp02))
      (fun b w s3 H3 hp3 hw => ?_)
    subst hw
    have hp03 : C.H <+: H3 := hp02.trans hp3
    cases b
    swap
    · refine specR_ifI _ 1 (by simp [sev, boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
      exact specR_hangI
    refine specR_ifI _ 0 (by simp [sev, boolW]) (fun h => absurd rfl h) (fun _ => ?_)
    rw [ite_eq_right (by decide)]
    exact hwh _ _ H3 s3 hp03 (by simp +decide [Env.get, pmParams, ctxEnv]) (by simp +decide [Env.get, pmParams, ctxEnv])
      (by simp +decide [Env.get, pmParams, ctxEnv]) (by simp +decide [Env.get, pmParams, ctxEnv])
      (by simp +decide [Env.get, pmParams, ctxEnv]) (by simp)

end

end ConPanqueque.T.WC
