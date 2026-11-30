import ConPanqueque.T.Ind.NestInst

/-!
# An outside class's former type (GENERAL.md §17 step 8)

`cfoBody` (params `[ind, us]`): the twin's `classFormerTy` at a class with no member: the container's `indInfo`
record (else hang), its level parameters (a level-list count other than theirs hangs), the family telescope (a
definition-headed former hangs), `instLPFast` at the class's levels.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

/-- The twin's `classFormerTy` at a class with no member. -/
def classFormerOut (mode : ConLeche.CheckMode) (fe : IFEnv) (ind : NIdx) (lvls : LsIdx) : AM EIdx :=
  match fe.find? ind with
  | some (.indInfo cv caps) => do
    let ty ← familyTelescope mode fe cv caps
    instLPFast coreWalkFuel cv.levelParams lvls ty
  | _ => fail (.internal "generated recursor: a class's former vanished")

theorem classFormerTy_out (mode : ConLeche.CheckMode) (fe : IFEnv) (formers : List IConstantVal) (m : TargetMajor)
    (h : m.member = none) : classFormerTy mode fe formers m = classFormerOut mode fe m.ind m.lvls := by
  unfold classFormerTy classFormerOut
  rw [h]
  rfl

def cfoC := ofString "cfo_c"
def cfoUs := ofString "cfo_us"
def cfoNl := ofString "cfo_nl"
def cfoW := ofString "cfo_w"
def cfoQ := ofString "cfo_q"
def cfoT := ofString "cfo_t"
def cfoLw := ofString "cfo_lw"
def cfoLb := ofString "cfo_lb"
def cfoTy := ofString "cfo_ty"
def cfoR := ofString "cfo_r"
def cfoTl := ofString "cfo_tl"
def fCfo := ofString "classFormerOut"

def cfoParams : List MlS := [cfoC, cfoUs]
def cfoLocals : List MlS := [cfoNl, cfoW, cfoQ, cfoT, cfoLw, cfoLb, cfoTy, cfoR, cfoTl,
  lCn, lSrc, lDst, lCi, lCz, lFl, lDh, lDt, lDg, lDi, lRp, lRn]

def cfoTail (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local cfoTy (.load .one (.op .add [vv cfoQ, .const 24])))
  (.seq (.call (some (some (.local, cfoR), none)) WC.fFs [vv cfoTy])
  (.ite (.cmp .equal (vv cfoR) (.const 0)) hang
  (.seq (.call (some (some (.local, cfoTl), none)) ILP.fInstLPF
      [.const (BitVec.ofNat 64 coreWalkFuel), vv cfoTy, vv cfoLb, vv cfoUs])
    (.return (vv cfoTl)))))

def cfoInd (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local cfoLw (.load .one (.op .add [vv cfoQ, .const 16])))
  (envBlkCopyP C cfoLb cfoLw
    (.ite (.cmp .notEqual (vv lCn) (vv cfoNl)) hang (cfoTail C)))

def cfoBody (C : Ctx) : ProgHOL 64 := prologue cfoLocals
  (.seq (.assign .local lDh (vv cfoUs)) (.seq (.assign .local lFl (vv lFls)) (.seq lsViewP
  (.seq (.assign .local cfoNl (vv lRn))
  (envFindP C cfoW (vv cfoC)
    (.ite (.cmp .equal (vv cfoW) (.const 0)) hang
    (.seq (.assign .local cfoQ (.op .sub [vv cfoW, .const 1]))
    (.seq (.assign .local cfoT (.load .one (vv cfoQ)))
    (.ite (.cmp .equal (vv cfoT) (.const 3)) (cfoInd C) hang)))))))))

structure CFOCodes (C : Ctx) : Prop where
  self : C.code.lookup fCfo = some (cfoParams.map (fun p => (p, ShapeHOL.one)), cfoBody C, .one)
  mg : C.code.lookup fMemoGet = some ([(pG, .one), (pLen, .one)], memoGetBody, .one)
  mp : C.code.lookup fMemoProbe = some ([(pG, .one), (pLen, .one)], memoProbeBody, .one)
  fs : C.code.lookup WC.fFs = some ([(WC.fsT, ShapeHOL.one)], WC.fsBody, .one)
  pir : C.code.lookup ExM.fPir = some ([(pFu, .one), (pH, .one)], ExM.pirBody, .one)
  ilpf : C.code.lookup ILP.fInstLPF = some (ILP.ilpParams.map (fun p => (p, ShapeHOL.one)), ILP.ilpfBody C, .one)
  ilp : ILP.CodesILP C (ILP.ilpBody C)

variable {σ : Type}

theorem cfo_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ cfoLocals → (ctxEnv C ++ cfoParams.zip vals).get x = none :=
  Knot.params_none C cfoLocals cfoParams vals (by decide) (by decide)

set_option maxHeartbeats 16000000 in
/-- **An outside class's former type.** -/
theorem cfo_spec (mode : ConLeche.CheckMode) (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hc : CFOCodes C) (ind : NIdx) (lvls : LsIdx) (H : List (BitVec 64)) (s : AState) :
    SpecR (σ := σ) (Pre (ctxH C H) s (cfoParams.zip [Enc.idxW ind, Enc.idxW lvls]))
      (cfoBody C) s (classFormerOut mode C.fe ind lvls) (ILP.PostILP (ctxH C H)) := by
  refine specR_prologue (ILP.postILP_locals _) (cfo_none _ _) ?_
  have hokH := ctxOK_H hok H
  refine specR_assignI lDh (vv cfoUs) (Enc.idxW lvls) (by decide) (by simp +decide [Env.get, cfoParams, ctxEnv]) ?_
  refine specR_assignI lFl (vv lFls) C.FLs (by decide) (by simp +decide [Env.get, cfoParams, ctxEnv] <;> rfl) ?_
  refine specR_lsviewPI lvls (by simp +decide) (by simp +decide <;> rfl)
    (by simp +decide [Env.get, cfoParams, ctxEnv] <;> rfl) ⟨by decide, by decide, by decide, by decide, by decide⟩
    (fun v0 P0 hv0 _ hlen0 => ?_)
  refine specR_assignI cfoNl (vv lRn) (BitVec.ofNat 64 (v0.map Enc.idxW).length) (by decide)
    (by simp +decide [sev, Env.get_cons]) ?_
  refine specR_atEntry fun t0 ht0 => ?_
  obtain ⟨vsL, hus⟩ := Option.isSome_iff_exists.mp (denoteLs_total' (sr_lswf ht0.sr) (by rw [hv0]; rfl))
  have hst := sr_stateOK ht0.sr
  have hcn := ht0.sr.cok.rn
  have hcl := ht0.sr.cok.rl
  have hcls := ht0.sr.cok.rls
  refine specR_dropMem ?_
  refine specR_envFindI hokH hc.mg hc.mp cfoW (vv cfoC) ind (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, cfoParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, ctxEnv]) ?_
  have hrel := find_rel hokH ind
  revert hrel
  show (match C.fe.find? ind with
    | none => C.envM[ind]? = none
    | some ci => ∃ o, C.envM[ind]? = some (ecell C o) ∧ CIE C.EB C.EH o ci) → _
  unfold classFormerOut
  rcases hfind : C.fe.find? ind with _ | ci
  · intro hrel; simp only at hrel
    rw [show (ctxH C H).envM = C.envM from rfl, hrel]
    exact specR_ifI _ 1 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
  intro ⟨o, hm, hci⟩
  rw [show (ctxH C H).envM = C.envM from rfl, hm]
  refine specR_atEntry fun t ht => ?_
  have hoE : o < C.EN := Nat.lt_of_lt_of_le (cie_lt hci) ht.sr.env.1.len
  refine specR_ifI _ 0 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact ecell_succ_ne hok hoE)
    (fun h => absurd rfl h) (fun _ => ?_)
  refine specR_assignI cfoQ _ (ecell C o) (by decide) (by simp [sev, optWG]; exact ecell_succ_sub C o) ?_
  refine specR_envLoadI (C := ctxH C H) cfoT (vv cfoQ) o _ (by decide) (by simp; rfl) (UD.cie_tag hci) ?_
  cases ci
  case indInfo cvI capsI =>
    obtain ⟨hcv, -⟩ := id hci
    obtain ⟨-, ⟨wl, hwl, olp, rfl, hlpb⟩, hty⟩ := hcv
    obtain ⟨ks, hks⟩ := sr_lpDen ht.sr ind _ hfind
    have hden := sr_tyDen ht.sr ind _ hfind
    simp only [IConstantInfo.toConstantVal] at hks hden
    dsimp only
    refine specR_ifI _ 1 (by simp +decide [sev, UD.ciTag, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    unfold cfoInd
    refine specR_envLoadI (C := ctxH C H) cfoLw _ (o + 2) _ (by decide)
      (by simp +decide [sev, Env.get_cons]; exact ecell_addk C o 2) (by show C.EH[o + 2]? = _; simpa [Nat.add_assoc] using hwl) ?_
    refine specR_envBlkCopyI hokH cfoLb cfoLw olp (cvI.levelParams.map Enc.idxW)
      ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩ (by simp +decide [Env.get_cons]; rfl) hlpb
      (by simp +decide [Env.get_cons]; exact cfo_none _ _ lCz (by decide)) (by decide) (by decide)
      (fun H4 o4 hp4 _ hb4 => ?_)
    have hp4' : H <+: H4 := hp4
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H4.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hbl := blkAt_len_le hb4
    simp only [List.length_map] at hbl hlen0
    have hlp : cvI.levelParams.length < 2 ^ 64 := by omega
    have hv0l : v0.length < 2 ^ 64 := by omega
    have hiff := word_eq_iff cvI.levelParams.length v0.length hlp hv0l
    by_cases hl : v0.length = cvI.levelParams.length
    case neg =>
      refine specR_ifI _ 1 (by
          simp +decide [sev, Env.get_cons, List.length_map, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
          intro e; exact hl (hiff.mp e).symm)
        (fun _ => specR_hangI) (fun h => absurd h (by decide))
    refine specR_ifI _ 0 (by
        simp +decide [sev, Env.get_cons, List.length_map, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hl])
      (fun h => absurd rfl h) (fun _ => ?_)
    unfold cfoTail
    refine specR_envLoadI (C := ctxH C H4) cfoTy _ (o + 3) _ (by decide)
      (by simp +decide [sev, Env.get_cons]; exact ecell_addk C o 3) (by show C.EH[o + 3]? = _; simpa [Nat.add_assoc] using hty) ?_
    unfold familyTelescope formerDefHeaded
    simp only [bind_assoc]
    refine specR_callNIH (C := ctxH C H4) cfoR WC.fFs [WC.fsT] [vv cfoTy] WC.fsBody [Enc.idxW cvI.type] (by decide) rfl
      (by decide) hc.fs ⟨by simp +decide [sev, Env.get_cons]; rfl, trivial⟩
      (fun a w s' st => formerResSort cvI.type s = .ok (a, s') ∧ PostOL (ctxH C H4) s a w s' st)
      (fun a w s' _ => formerResSort cvI.type s = .ok (a, s') ∧ s' = s ∧ w = optWG Enc.idxW a)
      (fun a w s' st ⟨hrun, h1, h2, H', hp, h3⟩ => ⟨H', hp, ⟨hrun, h1, h2⟩, by subst h1; exact h3⟩)
      (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu [WC.fsT] _ rfl hlk)
        (WC.fs_spec (ctxH C H4) hc.pir s cvI.type)))
      (fun r w s1 H1 hp1 ⟨_, hs1, hw⟩ => ?_)
    subst s1 hw
    have hp1' : H4 <+: H1 := hp1
    rcases r with _ | u
    · exact specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => specR_hangI) (fun h => absurd h (by decide))
    have hne2 : ¬ Enc.idxW u + 1 = 0 := lidxW_add_one_ne u
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne2)
      (fun h => absurd rfl h) (fun _ => ?_)
    simp only [pure_bind, Bool.false_eq_true, ite_false]
    show SpecR _ _ _ (instLPFast coreWalkFuel cvI.levelParams lvls cvI.type) _
    rw [← bind_pure (instLPFast coreWalkFuel cvI.levelParams lvls cvI.type)]
    refine specR_callNIH (C := ctxH C H1) cfoTl ILP.fInstLPF ILP.ilpParams
      [.const (BitVec.ofNat 64 coreWalkFuel), vv cfoTy, vv cfoLb, vv cfoUs] (ILP.ilpfBody C)
      [BitVec.ofNat 64 coreWalkFuel, Enc.idxW cvI.type, cellA C o4, Enc.idxW lvls] (by decide) rfl (by decide) hc.ilpf
      ⟨rfl, by simp +decide [sev, Env.get_cons]; rfl, by simp +decide [sev, Env.get_cons]; rfl,
        by simp +decide [sev, Env.get_cons, Env.get, cfoParams, ctxEnv], trivial⟩
      (fun a w s' st => instLPFast coreWalkFuel cvI.levelParams lvls cvI.type s = .ok (a, s') ∧
        ILP.PostILP (ctxH C H1) a w s' st)
      (fun a w s' _ => instLPFast coreWalkFuel cvI.levelParams lvls cvI.type s = .ok (a, s') ∧ w = Enc.idxW a)
      (fun a w s' st ⟨hrun, H'', hp, hw, hsr⟩ => ⟨H'', hp, ⟨hrun, hw⟩, hsr⟩)
      (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu ILP.ilpParams _ rfl hlk)
        (ILP.ilpf_spec ra C hok hc.ilp coreWalkFuel CV.coreWalkFuel_lt o4 cvI.levelParams ks lvls vsL H1 s cvI.type
          hks hus hst hcn hcl hcls hden (blkAt_mono hb4 hp1'))))
      (fun tl w s3 H3 hp3 ⟨_, hw⟩ => ?_)
    subst hw
    have hp3' : H1 <+: H3 := hp3
    exact specR_returnI _ (Enc.idxW tl) (by simp [sev, Env.get_cons])
      (fun t ht => ⟨H3, hp4'.trans (hp1'.trans hp3'), rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  all_goals
    refine specR_ifI _ 0 (by simp +decide [sev, UD.ciTag, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun h => absurd rfl h) (fun _ => specR_hangI)

end ConPanqueque.T.Ind
