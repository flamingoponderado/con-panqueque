import ConPanqueque.T.Core.RecEtaFam
import ConPanqueque.T.Core.CtorTarget
import ConPanqueque.T.Core.EtaShape
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# `recEtaPartial`: a partially applied recursor that η-expands

The head's stored record, the counted spine against `mI`, then the K flag or `recMajorEta`. The answer is `0` or the
missing count plus one. No knot call.
-/

namespace ConPanqueque.T.WC

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big
open ConPanqueque.V.Enc

def repE := ofString "rep_e"
def repH := ofString "rep_h"
def repC := ofString "rep_c"
def repP := ofString "rep_p"
def repQ := ofString "rep_q"
def repK := ofString "rep_k"
def repM := ofString "rep_m"
def repN := ofString "rep_n"
def repX := ofString "rep_x"
def repR := ofString "rep_r"
def fRep := ofString "recEtaPartial"

def repLocals : List MlS := [lFl, lDh, lDt, lDg, lDi, lRp, lRn, repH, repC, repP, repQ, repK, repM, repN, repX, repR]

/-- `return mI + 2 - n`: the missing count plus one. -/
def repRet : ProgHOL 64 := .return (.op .sub [.op .add [vv repM, .const 2], vv repN])

def repBody (C : Ctx) : ProgHOL 64 := prologue repLocals
  (.seq (.call (some (some (.local, repH), none)) fGetAppFn [.const (BitVec.ofNat 64 coreWalkFuel), vv repE])
  (.ite (tagIsE repH 3)
    (.seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv repH)) (.seq eViewP
    (.seq (.assign .local repC (.load .one (vv lRp)))
    (envFindP C repP (vv repC)
    (.ite (.cmp .equal (vv repP) (.const 0)) (.return (.const 0))
    (.seq (.assign .local repQ (.op .sub [vv repP, .const 1]))
    (rmfLoad repK repQ 0
    (.ite (.cmp .notEqual (vv repK) (.const 5)) (.return (.const 0))
    (rmfLoad repM repQ 4
    (.seq (.call (some (some (.local, repN), none)) fNa [.const (BitVec.ofNat 64 coreWalkFuel), vv repE])
    (.ite (.cmp .lower (vv repM) (vv repN)) (.return (.const 0))
    (rmfLoad repX repQ 6
    (.ite (vv repX) repRet
    (rmfLoad repR repQ 7
    (.seq (.call (some (some (.local, repX), none)) fRme [vv repR])
    (.ite (vv repX) repRet (.return (.const 0)))))))))))))))))))
    (.return (.const 0))))

structure RepCodes (C : Ctx) : Prop where
  gaf : C.code.lookup fGetAppFn = some ([(pFu, .one), (pH, .one)], getAppFnBody, .one)
  mg : C.code.lookup fMemoGet = some ([(pG, .one), (pLen, .one)], memoGetBody, .one)
  mp : C.code.lookup fMemoProbe = some ([(pG, .one), (pLen, .one)], memoProbeBody, .one)
  na : C.code.lookup fNa = some (naParams.map (fun p => (p, ShapeHOL.one)), naBody, .one)
  rme : C.code.lookup fRme = some (rmfParams.map (fun p => (p, ShapeHOL.one)), rmeBody C, .one)

section
variable {σ : Type}

theorem sev_lowerB (Γ : Env) (e1 e2 : ExpHOL 64) (x y : BitVec 64) (h1 : sev Γ e1 = some x) (h2 : sev Γ e2 = some y)
    (p : Prop) [Decidable p] (hp : x < y ↔ p) : sev Γ (.cmp .lower e1 e2) = some (boolW (decide p)) := by
  simp only [sev, h1, h2]
  by_cases h : p
  · have h5 := hp.mpr h
    simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, h5, h, boolW]
  · simp only [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, decide_eq_false h, boolW]
    exact congrArg some (ite_eq_right (fun q => h (hp.mp (of_decide_eq_true q))))

theorem rep_word (mI n : Nat) (hm : mI < 2 ^ 63) (hn : n ≤ mI) :
    BitVec.ofNat 64 mI + 2#64 - BitVec.ofNat 64 n = BitVec.ofNat 64 (mI + 1 - n) + 1#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem rep_spec (C : Ctx) (hok : CtxOK C) (hc : RepCodes C) (s : AState) (e : EIdx) :
    SpecR (σ := σ) (Pre C s [(repE, Enc.idxW e)]) (repBody C) s (recEtaPartial C.fe e) (PostONat C) := by
  refine specR_prologue (postONat_locals C) (Knot.params_none C repLocals [repE] [Enc.idxW e] (by decide) (by decide)) ?_
  unfold recEtaPartial
  refine specR_callNIM (C := C) repH fGetAppFn [pFu, pH] [.const (BitVec.ofNat 64 coreWalkFuel), vv repE]
    getAppFnBody [BitVec.ofNat 64 coreWalkFuel, Enc.idxW e] (by decide) rfl (by decide) hc.gaf
    ⟨rfl, by simp +decide [Env.get, ctxEnv], trivial⟩
    (fun a w' s' st => getAppFn coreWalkFuel e s = .ok (a, s') ∧ Post C s a w' s' st)
    (fun a w' s' st ⟨_, _, hs, hsr⟩ => hs ▸ hsr)
    (fun u hu _ hlk => specR_run (fun t ht => by
      subst ht
      exact getAppFn_spec C hc.gaf coreWalkFuel e s CV.coreWalkFuel_lt t ⟨hu, hlk 0 (by decide), hlk 1 (by decide)⟩))
    (fun h w' s' st ⟨hrun, hw, hs, _⟩ => ?_)
  subst hw
  have hs' : s = s' := hs.symm
  subst hs'
  have hnone : ∀ {Γ : Env} {M : Mem} {D : List MlS} {H : List (BitVec 64)}, C.H <+: H →
      SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) (.return (.const 0)) s (pure (none : Option Nat)) (PostONat C) :=
    fun {Γ M D H} hp => specR_returnI _ 0 rfl
      (fun t ht => ⟨H, hp, rfl, (by intro k hk; cases hk), sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  have hr0 : C.H <+: C.H := List.prefix_refl _
  refine Knot.specR_tagIteV repH h 3 (by decide) (by decide) (by simp) (fun htc => ?_) (fun htc => ?_)
  swap
  · rw [ite_eq_right (show ¬ (h.tag == ETag.const) = true by simpa [ETag.const] using htc)]
    exact hnone hr0
  rw [ite_eq_left (show (h.tag == ETag.const) = true by simp [htc, ETag.const])]
  refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [Env.get, ctxEnv]) ?_
  refine specR_assignI lDh (vv repH) (Enc.idxW h) (by decide) (by simp +decide [Env.get]) ?_
  refine specR_viewP h (by simp) (by simp +decide [Env.get]) (by simp +decide [Env.get, ctxEnv]) (by decide)
    (fun v P hv htn _ => ?_)
  refine specR_congr (Big.view_bind_eq h v _ s hv) ?_
  have h3 : v.tagN = 3 := by rw [htn, htc]; rfl
  obtain ⟨c, us, rfl⟩ := UD.tagN_const h3
  dsimp only
  refine specR_loadI' repC (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW c) (by decide) (by simp) (by simp)
    (by simpa [encEView, Enc.encConst] using wordsAt_mem0 P (Enc.idxW c) [Enc.idxW us] []) ?_
  refine specR_dropM ?_
  refine specR_envFindI hok hc.mg hc.mp repP (vv repC) c (by decide) (by simp) (by simp +decide [Env.get, ctxEnv] <;> rfl) ?_
  have hrel := find_rel hok c
  revert hrel
  rcases hfind : C.fe.find? c with _ | ci
  · intro hrel; simp only at hrel; rw [hrel]
    refine specR_ifI _ 1 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
      (fun h => absurd h (by decide))
    exact hnone hr0
  intro ⟨q, hm, hci⟩
  rw [hm]
  refine specR_atEntry fun t ht => ?_
  have hoE : q < C.EN := Nat.lt_of_lt_of_le (cie_lt hci) ht.sr.env.1.len
  refine specR_ifI _ 0 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact ecell_succ_ne hok hoE)
    (fun h => absurd rfl h) (fun _ => ?_)
  refine specR_assignI repQ _ (ecell C q) (by decide) (by simp [sev, optWG]; exact BitVec.add_sub_cancel _ _) ?_
  refine rmf_loadI repK repQ q 0 _ (by decide) (by simp) (UD.cie_tag hci) ?_
  cases ci
  case recInfo cv mI rP isK rules =>
    refine specR_ifI _ 0 (by simp [sev, UD.ciTag, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h)
      (fun _ => ?_)
    obtain ⟨_, _, ⟨hmi, hmil⟩, _, hisk, rw_, hrw, hrules⟩ := hci
    refine rmf_loadI repM repQ q 4 _ (by decide) (by simp +decide [Env.get]) hmi ?_
    dsimp only
    refine specR_callNIM (C := C) repN fNa naParams [.const (BitVec.ofNat 64 coreWalkFuel), vv repE]
      naBody [BitVec.ofNat 64 coreWalkFuel, Enc.idxW e] (by decide) rfl (by decide) hc.na
      ⟨rfl, by simp +decide [Env.get, ctxEnv], trivial⟩
      (fun a w' s' st => PostNa C s coreWalkFuel a w' s' st)
      (fun a w' s' st ⟨hs, _, _, hsr⟩ => hs ▸ hsr)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu naParams _ rfl hlk)
        (na_spec C hc.na coreWalkFuel e s (by unfold coreWalkFuel; decide)))
      (fun n w' s' st ⟨hs, hn, hw, _⟩ => ?_)
    subst hw
    have hs2 : s = s' := hs.symm
    subst hs2
    have hnl : n < 2 ^ 63 := Nat.lt_of_le_of_lt hn (by unfold coreWalkFuel; decide)
    have hlt : (BitVec.ofNat 64 mI < BitVec.ofNat 64 n) ↔ mI < n := by
      rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hgd : ∀ (Γ : Env), Γ.get repM = some (BitVec.ofNat 64 mI) → Γ.get repN = some (BitVec.ofNat 64 n) →
        sev Γ (.cmp .lower (vv repM) (vv repN)) = some (boolW (decide (mI < n))) := by
      intro Γ h1 h2
      exact sev_lowerB Γ _ _ _ _ (by rw [sev_vv]; exact h1) (by rw [sev_vv]; exact h2) _ hlt
    refine specR_ifI _ _ (hgd _ (by simp +decide [Env.get]) (by simp +decide [Env.get])) (fun hnz => ?_) (fun hz => ?_)
    · have hle : ¬ n ≤ mI := fun hx => hnz (by rw [decide_eq_false (by omega)]; rfl)
      rw [ite_eq_right hle]
      exact hnone hr0
    have hle : n ≤ mI := Classical.byContradiction fun hx => by
      rw [decide_eq_true (by omega)] at hz; exact absurd hz (by decide)
    rw [ite_eq_left hle]
    have hsome : ∀ {Γ : Env} {M : Mem} {D : List MlS} {H : List (BitVec 64)}, C.H <+: H →
        Γ.get repM = some (BitVec.ofNat 64 mI) → Γ.get repN = some (BitVec.ofNat 64 n) →
        SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) repRet s (pure (some (mI + 1 - n))) (PostONat C) :=
      fun {Γ M D H} hp h1 h2 => specR_returnI _ (BitVec.ofNat 64 (mI + 1 - n) + 1#64)
        (by simp only [sev, sev_vv, h1, h2]; exact congrArg some (rep_word mI n hmil hle))
        (fun t ht => ⟨H, hp, rfl, (by intro k hk; cases hk; omega), sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    refine rmf_loadI repX repQ q 6 _ (by decide) (by simp +decide [Env.get]) hisk ?_
    cases isK
    swap
    · refine specR_ifI _ 1 (by simp [sev, boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
      rw [ite_eq_left rfl]
      exact hsome hr0 (by simp +decide [Env.get]) (by simp +decide [Env.get])
    refine specR_ifI _ 0 (by simp [sev, boolW]) (fun h => absurd rfl h) (fun _ => ?_)
    rw [ite_eq_right (by decide)]
    refine rmf_loadI repR repQ q 7 _ (by decide) (by simp +decide [Env.get]) hrw ?_
    refine specR_callPure (C := C) repX fRme rmfParams [vv repR] (rmeBody C) [rw_] (recMajorEta C.fe rules)
      (by decide) rfl (by decide) hc.rme ⟨by simp, trivial⟩
      (PostB C) (fun b w _ _ => w = boolW b) (fun b w s' st ⟨H', hp, hw, hsr⟩ => ⟨H', hp, hw, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu rmfParams _ rfl hlk)
        (rmf_spec true C hok hc.mg hc.mp s rw_ rules hrules)) (fun w1 H1 hp1 hw1 => ?_)
    subst hw1
    cases recMajorEta C.fe rules
    · refine specR_ifI _ 0 (by simp [sev, boolW]) (fun h => absurd rfl h) (fun _ => ?_)
      rw [ite_eq_right (by decide)]
      exact hnone hp1
    · refine specR_ifI _ 1 (by simp [sev, boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
      rw [ite_eq_left rfl]
      exact hsome hp1 (by simp +decide [Env.get]) (by simp +decide [Env.get])
  all_goals
    refine specR_ifI _ 1 (by simp [sev, UD.ciTag, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
      (fun h => absurd h (by decide))
    exact hnone hr0

end

end ConPanqueque.T.WC
