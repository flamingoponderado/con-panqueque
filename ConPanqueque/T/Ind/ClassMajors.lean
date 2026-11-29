import ConPanqueque.T.Ind.NestCont
import ConPanqueque.T.Ind.FamilyKey
import ConPanqueque.T.Ind.NestPos
import ConPanqueque.T.Ind.K53
import ConPanqueque.T.Ind.NestCtx
import ConPanqueque.T.Ind.PiTele
import ConPanqueque.T.Core.FormerSort
import ConPanqueque.T.InstLPFast
import ConPanqueque.T.LvlEqQ

/-!
# A class as a major premise (`targetMajorOf`), `classMajors` and `checkBlockClasses`

Moved here from `TargetMajor`/`ClassPass` so that the outside branch (a nested block's container, GENERAL.md §17
step 3) can call `nestContainer`, `blockSlice` and `anyNestOcc`.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

/-! ## `targetOutsideInst`: an outside major's instantiated type former -/

/-- `specR_viewI`, the continuation told the store's view. -/
theorem specR_viewIs {σ β : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {k : ENodeView → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (h : EIdx)
    (hdh : Γ.get lDh = some (Enc.idxW h)) (hfl : Γ.get lFl = some C.FLe) (hdir : Γ.get lDir = some C.L.DIR)
    (hD : lDt ∈ D ∧ lDg ∈ D ∧ lDi ∈ D ∧ lRp ∈ D ∧ lRn ∈ D)
    (hk : ∀ v P, s.store.view h = some v → v.tagN = h.tag.toNat → (encEView v).length < 2 ^ 61 → SpecR (Inv C s ((lRp, P) ::
      (lRn, BitVec.ofNat 64 (encEView v).length) :: (lDt, BitVec.ofNat 64 h.tier.toNat) ::
      (lDg, BitVec.ofNat 64 v.tagN) :: (lDi, BitVec.ofNat 64 h.idxNat) :: Γ)
      (wordsAt P (encEView v) ++ M) D) rest s (k v) R) :
    SpecR (Inv C s Γ M D) (.seq eViewP rest) s (ConRon.Arena.view h >>= k) R := by
  intro t ht
  rcases eView_spec t C.L C.FLe s.store ht.sr.rep.e h (ht.env _ _ hdh) (ht.env _ _ hdir) (ht.env _ _ hfl)
      (ht.decl _ hD.1) (ht.decl _ hD.2.1) (ht.decl _ hD.2.2.1) (ht.decl _ hD.2.2.2.1) (ht.decl _ hD.2.2.2.2) with
    hs | ⟨v, hv, htg, hr⟩
  · exact Or.inl (seq_stop t _ _ hs)
  obtain ⟨hn, hm, hd, hc, hg, _, ⟨P, hrp, hW⟩, hrn, hsh, hdt, hdg, hdi, hfr⟩ := hr
  have e : evaluateHOLFiniteState t eViewP = (none, (evaluateHOLFiniteState t eViewP).2) := by rw [← hn]
  rw [seq_normal rest e]
  have hInv : Inv C s ((lRp, P) :: (lRn, BitVec.ofNat 64 (encEView v).length) ::
      (lDt, BitVec.ofNat 64 h.tier.toNat) :: (lDg, BitVec.ofNat 64 v.tagN) :: (lDi, BitVec.ofNat 64 h.idxNat) :: Γ)
      (wordsAt P (encEView v) ++ M) D (evaluateHOLFiniteState t eViewP).2 := by
    refine ⟨sr_of_eq ht.sr hm hd hg hc, fun y w hy => ?_, fun b w hb => ?_, fun y hy => ?_⟩
    · simp only [Env.get] at hy
      split at hy
      · rename_i e; subst e; simp at hy; subst hy; exact hrp
      split at hy
      · rename_i e; subst e; simp at hy; subst hy; exact hrn
      split at hy
      · rename_i e; subst e; simp at hy; subst hy; exact hdt
      split at hy
      · rename_i e; subst e; simp at hy; subst hy; rw [htg]; exact hdg
      split at hy
      · rename_i e; subst e; simp at hy; subst hy; exact hdi
      rename_i e1 e2 e3 e4 e5
      rw [hfr y e1 e2 e3 e4 e5]; exact ht.env y w hy
    · simp only [List.mem_append] at hb
      rcases hb with hb | hb
      · rw [hm, hd]; exact wordsAt_mem hW b w hb
      · rw [hm, hd]; exact ht.mem b w hb
    · by_cases e1 : y = lRp
      · subst e1; exact ⟨P, hrp⟩
      by_cases e2 : y = lRn
      · subst e2; exact ⟨_, hrn⟩
      by_cases e3 : y = lDt
      · subst e3; exact ⟨_, hdt⟩
      by_cases e4 : y = lDg
      · subst e4; exact ⟨_, hdg⟩
      by_cases e5 : y = lDi
      · subst e5; exact ⟨_, hdi⟩
      obtain ⟨w, hw⟩ := ht.decl y hy; exact ⟨w, by rw [hfr y e1 e2 e3 e4 e5]; exact hw⟩
  rcases hk v P hv htg hsh _ hInv with hs | ⟨w, hr', a, s', hk', hR⟩
  · exact Or.inl hs
  refine Or.inr ⟨w, hr', a, s', ?_, hR⟩
  show (do let r ← ConRon.Arena.view h s; match r with | (a, s) => k a s) = _
  rw [view_run, hv]; exact hk'


/-- `piBinders` read through `piTele`, when the continuation looks at the binder count and the body. -/
theorem specR_piBinders2 {σ β : Type} {P : PState σ → Prop} {c : ProgHOL 64} {s : AState}
    {R : β → BitVec 64 → AState → PState σ → Prop} (fuel : Nat) (h : EIdx) (k : List EIdx × EIdx → AM β)
    (hk : ∀ bs e, k (bs, e) = k (List.replicate bs.length default, e))
    (hs : SpecR P c s (piTele fuel h >>= fun r => k (List.replicate r.1 default, r.2)) R) :
    SpecR P c s (piBinders fuel h >>= k) R := by
  refine specR_okMono (fun a s' hrun => ?_) hs
  obtain ⟨r, s1, h1, h2⟩ := WC.bind_ok_inv hrun
  obtain ⟨n, e⟩ := r
  obtain ⟨bs, hb, hl⟩ := piTele_piBinders fuel h s n e s1 h1
  simp only [bind, StateT.bind, hb]
  show k (bs, e) s1 = _
  rw [hk, hl]; exact h2

def tooI := ofString "too_i"
def tooUs := ofString "too_us"
def tooD := ofString "too_d"
def tooN := ofString "too_n"
def tooW := ofString "too_w"
def tooQ := ofString "too_q"
def tooT := ofString "too_t"
def tooTy := ofString "too_ty"
def tooR := ofString "too_r"
def tooLw := ofString "too_lw"
def tooLb := ofString "too_lb"
def tooTl := ofString "too_tl"
def tooX := ofString "too_x"
def tooPt := ofString "too_pt"
def tooNn := ofString "too_nn"
def tooE := ofString "too_e"
def tooLv := ofString "too_lv"
def tooZ := ofString "too_z"
def fTargetOutsideInst := ofString "targetOutsideInst"

def tooParams : List MlS := [tooI, tooUs, tooD, tooN]
def tooLocals : List MlS := [tooW, tooQ, tooT, tooTy, tooR, tooLw, tooLb, tooTl, tooX, tooPt, tooNn, tooE, tooLv, tooZ,
  lCn, lSrc, lDst, lCi, lCz, lFl, lDh, lDt, lDg, lDi, lRp, lRn]

def tooTail (C : Ctx) : ProgHOL 64 :=
  .seq (.call (some (some (.local, tooTl), none)) ILP.fInstLPF
      [.const (BitVec.ofNat 64 coreWalkFuel), vv tooTy, vv tooLb, vv tooUs])
  (.seq (.call (some (some (.local, tooX), none)) fInstPis [vv tooD, .const 0, vv tooN, vv tooTl])
  (.seq (.call (some (some (.local, tooPt), none)) fPiTele [.const (BitVec.ofNat 64 coreWalkFuel), vv tooX])
  (.seq (.assign .local tooNn (.load .one (vv tooPt)))
  (.seq (.assign .local tooE (.load .one (.op .add [vv tooPt, .const 8])))
  (.seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv tooE)) (.seq eViewP
  (.ite (.cmp .equal (vv lDg) (.const 2))
    (.seq (.assign .local tooLv (.load .one (vv lRp)))
      (alloc2 C tooZ (vv tooNn) (vv tooLv) (.return (vv tooZ))))
    hang))))))))

def tooInd (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local tooTy (.load .one (.op .add [vv tooQ, .const 24])))
  (.seq (.call (some (some (.local, tooR), none)) WC.fFs [vv tooTy])
  (.ite (.cmp .equal (vv tooR) (.const 0)) hang
  (.seq (.assign .local tooLw (.load .one (.op .add [vv tooQ, .const 16])))
  (envBlkCopyP C tooLb tooLw (tooTail C)))))

def tooBody (C : Ctx) : ProgHOL 64 := prologue tooLocals
  (.seq (.assign .local lDh (vv tooUs)) (.seq (.assign .local lFl (vv lFls)) (.seq lsViewP
  (envFindP C tooW (vv tooI)
    (.ite (.cmp .equal (vv tooW) (.const 0)) hang
    (.seq (.assign .local tooQ (.op .sub [vv tooW, .const 1]))
    (.seq (.assign .local tooT (.load .one (vv tooQ)))
    (.ite (.cmp .equal (vv tooT) (.const 3)) (tooInd C) hang))))))))

/-- The code `targetOutsideInst` runs. -/
structure TOOCodes (C : Ctx) : Prop where
  self : C.code.lookup fTargetOutsideInst = some (tooParams.map (fun p => (p, ShapeHOL.one)), tooBody C, .one)
  mg : C.code.lookup fMemoGet = some ([(pG, .one), (pLen, .one)], memoGetBody, .one)
  mp : C.code.lookup fMemoProbe = some ([(pG, .one), (pLen, .one)], memoProbeBody, .one)
  fs : C.code.lookup WC.fFs = some ([(WC.fsT, ShapeHOL.one)], WC.fsBody, .one)
  pir : C.code.lookup ExM.fPir = some ([(pFu, .one), (pH, .one)], ExM.pirBody, .one)
  ilpf : C.code.lookup ILP.fInstLPF = some (ILP.ilpParams.map (fun p => (p, ShapeHOL.one)), ILP.ilpfBody C, .one)
  ilp : ILP.CodesILP C (ILP.ilpBody C)
  ipw : C.code.lookup fInstPis = some (ipwParams.map (fun p => (p, ShapeHOL.one)), ipwBody, .one)
  i1f : C.code.lookup fInst1F = some ([(pFu, .one), (pH, .one), (pV, .one), (pD, .one)], fastBody C, .one)
  ci : Codes C (ExI.body C)
  pt : C.code.lookup fPiTele = some ([(pFu, .one), (pH, .one)], ptBody C fPiTele, .one)

section
variable {σ : Type}

theorem too_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ tooLocals → (ctxEnv C ++ tooParams.zip vals).get x = none :=
  Knot.params_none C tooLocals tooParams vals (by decide) (by decide)

/-- An outside instantiation: a fresh record `[nIdx, sI]`, the level valid. -/
def PostTOO (C : Ctx) (a : Nat × LIdx) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H' r, C.H <+: H' ∧ w = cellA C r ∧ NatE H' r a.1 ∧ H'[r + 1]? = some (Enc.idxW a.2) ∧
    (denoteL s'.store.ls a.2).isSome = true ∧ SR (ctxH C H') s' st

theorem postTOO_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostTOO (σ := σ) C a w s' st → PostTOO C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', r, hp, hw, h1, h2, h3, hs⟩ => ⟨H', r, hp, hw, h1, h2, h3, sr_of_eq hs rfl rfl rfl rfl⟩

/-- The twin, with `familyTelescope` at a former that shows its telescope. -/
theorem targetOutsideInst_eq (mode : ConLeche.CheckMode) (fe : IFEnv) (I : NIdx) (us : LsIdx) (ds : List EIdx) :
    targetOutsideInst mode fe I us ds = (match fe.find? I with
      | some (.indInfo cvI capsI) => formerResSort cvI.type >>= fun r =>
          (match r with
           | some _ => pure cvI.type
           | none => do let cvR ← reducedFormer mode fe cvI (capsI.nparams + capsI.nIdx); pure cvR.type) >>= fun tyI =>
          instLPFast coreWalkFuel cvI.levelParams us tyI >>= fun tl =>
          instPisWith (ds.drop 0) tl >>= fun o =>
          match o with
          | none => fail (.invalid "target rec: the major's type former does not bind its \
              parameters (official: ill-formed inductive type)")
          | some ty => piBinders coreWalkFuel ty >>= fun q =>
              view q.2 >>= fun v =>
              match v with
              | .sort l => pure (q.1.length, l)
              | _ => fail (.invalid "target rec: the major's type former is not a telescope ending \
                  in a sort (official: type expected)")
      | _ => fail (.invalid "target rec: the recursor's major is not a stored inductive")) := by
  unfold targetOutsideInst familyTelescope formerDefHeaded
  simp only [List.drop_zero]
  rcases fe.find? I with _ | ci
  · rfl
  · cases ci <;> try rfl
    simp only [bind_assoc]
    congr 1; funext r; cases r <;> simp [bind_assoc] <;> rfl


set_option maxHeartbeats 16000000 in
/-- **`targetOutsideInst`** (a former stored at a definition halts: the twin reduces it). -/
theorem too_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : TOOCodes C)
    (mode : ConLeche.CheckMode) (I : NIdx) (us : LsIdx) (ds : List EIdx) (od : Nat) (H : List (BitVec 64))
    (hds : BlkAt H od (ds.map Enc.idxW)) (s : AState) :
    SpecR (σ := σ) (Pre (ctxH C H) s (tooParams.zip [Enc.idxW I, Enc.idxW us, cellA C od, BitVec.ofNat 64 ds.length]))
      (tooBody C) s (targetOutsideInst mode C.fe I us ds) (PostTOO (ctxH C H)) := by
  refine specR_prologue (postTOO_locals _) (too_none _ _) ?_
  rw [targetOutsideInst_eq]
  have hokH := ctxOK_H hok H
  refine specR_assignI lDh (vv tooUs) (Enc.idxW us) (by decide) (by simp +decide [Env.get, tooParams, ctxEnv]) ?_
  refine specR_assignI lFl (vv lFls) C.FLs (by decide) (by simp +decide [Env.get, tooParams, ctxEnv] <;> rfl) ?_
  refine specR_lsviewPI us (by simp +decide) (by simp +decide <;> rfl)
    (by simp +decide [Env.get, tooParams, ctxEnv] <;> rfl) ⟨by decide, by decide, by decide, by decide, by decide⟩
    (fun v0 P0 hv0 _ _ => ?_)
  refine specR_atEntry fun t0 ht0 => ?_
  obtain ⟨vsL, hus⟩ := Option.isSome_iff_exists.mp (denoteLs_total' (sr_lswf ht0.sr) (by rw [hv0]; rfl))
  have hst := sr_stateOK ht0.sr
  have hcn := ht0.sr.cok.rn
  have hcl := ht0.sr.cok.rl
  have hcls := ht0.sr.cok.rls
  refine specR_dropMem ?_
  refine specR_envFindI hokH hc.mg hc.mp tooW (vv tooI) I (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, tooParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, ctxEnv]) ?_
  have hrel := find_rel hokH I
  revert hrel
  show (match C.fe.find? I with
    | none => C.envM[I]? = none
    | some ci => ∃ o, C.envM[I]? = some (ecell C o) ∧ CIE C.EB C.EH o ci) → _
  rcases hfind : C.fe.find? I with _ | ci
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
  refine specR_assignI tooQ _ (ecell C o) (by decide) (by simp [sev, optWG]; exact ecell_succ_sub C o) ?_
  refine specR_envLoadI (C := ctxH C H) tooT (vv tooQ) o _ (by decide) (by simp; rfl) (UD.cie_tag hci) ?_
  cases ci
  case indInfo cvI capsI =>
    obtain ⟨hcv, -⟩ := id hci
    obtain ⟨-, ⟨wl, hwl, olp, rfl, hlpb⟩, hty⟩ := hcv
    obtain ⟨ks, hks⟩ := sr_lpDen ht.sr I _ hfind
    have hden := sr_tyDen ht.sr I _ hfind
    simp only [IConstantInfo.toConstantVal] at hks hden
    dsimp only
    refine specR_ifI _ 1 (by simp +decide [sev, UD.ciTag, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    unfold tooInd
    refine specR_envLoadI (C := ctxH C H) tooTy _ (o + 3) _ (by decide)
      (by simp +decide [sev, Env.get_cons]; exact ecell_addk C o 3) (by show C.EH[o + 3]? = _; simpa [Nat.add_assoc] using hty) ?_
    refine specR_callNIH (C := ctxH C H) tooR WC.fFs [WC.fsT] [vv tooTy] WC.fsBody [Enc.idxW cvI.type] (by decide) rfl (by decide)
      hc.fs ⟨by simp +decide [sev, Env.get_cons]; rfl, trivial⟩
      (fun a w s' st => formerResSort cvI.type s = .ok (a, s') ∧ PostOL (ctxH C H) s a w s' st)
      (fun a w s' _ => formerResSort cvI.type s = .ok (a, s') ∧ s' = s ∧ w = optWG Enc.idxW a)
      (fun a w s' st ⟨hrun, h1, h2, H', hp, h3⟩ => ⟨H', hp, ⟨hrun, h1, h2⟩, by subst h1; exact h3⟩)
      (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu [WC.fsT] _ rfl hlk)
        (WC.fs_spec (ctxH C H) hc.pir s cvI.type)))
      (fun r w s1 H1 hp1 ⟨_, hs1, hw⟩ => ?_)
    subst s1 hw
    have hp1' : H <+: H1 := hp1
    rcases r with _ | u
    · exact specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => specR_hangI) (fun h => absurd h (by decide))
    have hne : ¬ Enc.idxW u + 1 = 0 := lidxW_add_one_ne u
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
      (fun h => absurd rfl h) (fun _ => ?_)
    simp only [pure_bind]
    refine specR_envLoadI (C := ctxH C H1) tooLw _ (o + 2) _ (by decide)
      (by simp +decide [sev, Env.get_cons]; exact ecell_addk C o 2) (by show C.EH[o + 2]? = _; simpa [Nat.add_assoc] using hwl) ?_
    refine specR_envBlkCopyI (ctxOK_H hok H1) tooLb tooLw olp (cvI.levelParams.map Enc.idxW)
      ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩ (by simp +decide [Env.get_cons]; rfl) hlpb
      (by simp +decide [Env.get_cons]; exact too_none _ _ lCz (by decide)) (by decide) (by decide)
      (fun H4 o4 hp4 _ hb4 => ?_)
    have hp4' : H1 <+: H4 := hp4
    unfold tooTail
    refine specR_callNIH (C := ctxH C H4) tooTl ILP.fInstLPF ILP.ilpParams
      [.const (BitVec.ofNat 64 coreWalkFuel), vv tooTy, vv tooLb, vv tooUs] (ILP.ilpfBody C)
      [BitVec.ofNat 64 coreWalkFuel, Enc.idxW cvI.type, cellA C o4, Enc.idxW us] (by decide) rfl (by decide) hc.ilpf
      ⟨rfl, by simp +decide [sev, Env.get_cons]; rfl, by simp +decide [sev, Env.get_cons]; rfl,
        by simp +decide [sev, Env.get_cons, Env.get, tooParams, ctxEnv], trivial⟩
      (fun a w s' st => instLPFast coreWalkFuel cvI.levelParams us cvI.type s = .ok (a, s') ∧
        ILP.PostILP (ctxH C H4) a w s' st)
      (fun a w s' _ => instLPFast coreWalkFuel cvI.levelParams us cvI.type s = .ok (a, s') ∧ w = Enc.idxW a)
      (fun a w s' st ⟨hrun, H'', hp, hw, hsr⟩ => ⟨H'', hp, ⟨hrun, hw⟩, hsr⟩)
      (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu ILP.ilpParams _ rfl hlk)
        (ILP.ilpf_spec ra C hok hc.ilp coreWalkFuel CV.coreWalkFuel_lt o4 cvI.levelParams ks us vsL H4 s cvI.type
          hks hus hst hcn hcl hcls hden hb4)))
      (fun tl w s2 H2 hp2 ⟨_, hw⟩ => ?_)
    subst hw
    have hp2' : H4 <+: H2 := hp2
    have hp02 : H <+: H2 := hp1'.trans (hp4'.trans hp2')
    refine specR_callNIH (C := ctxH C H2) tooX fInstPis ipwParams [vv tooD, .const 0, vv tooN, vv tooTl] ipwBody
      [cellA C od, BitVec.ofNat 64 0, BitVec.ofNat 64 ds.length, Enc.idxW tl] (by decide) rfl (by decide) hc.ipw
      ⟨by simp +decide [sev, Env.get_cons, Env.get, tooParams, ctxEnv], rfl,
        by simp +decide [sev, Env.get_cons, Env.get, tooParams, ctxEnv], by simp +decide [sev, Env.get_cons], trivial⟩
      (PostSome (ctxH C H2)) (fun o w _ H' => H' = H2 ∧ ∃ t, o = some t ∧ w = Enc.idxW t)
      (fun o w s' st ⟨t, h1, h2, h3⟩ => ⟨H2, List.prefix_refl _, ⟨rfl, t, h1, h2⟩, h3⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ipwParams _ rfl hlk)
        (ipw_spec ra C hok hc.ipw hc.i1f hc.ci ds od H2 (blkAt_mono hds hp02) _ 0 s2 tl rfl (by omega)))
      (fun ox w s3 H3 hp3 ⟨e3, x, hox, hw⟩ => ?_)
    subst e3 hox hw
    simp only
    refine specR_piBinders2 coreWalkFuel x _ (fun bs e => by simp) ?_
    refine specR_callNIH (C := ctxH C H3) tooPt fPiTele [pFu, pH] [.const (BitVec.ofNat 64 coreWalkFuel), vv tooX]
      (ptBody C fPiTele) [BitVec.ofNat 64 coreWalkFuel, Enc.idxW x] (by decide) rfl (by decide) hc.pt
      ⟨rfl, by simp +decide [sev, Env.get_cons], trivial⟩
      (PostPT (ctxH C H3) coreWalkFuel) (fun a w _ H' => a.1 < coreWalkFuel ∧
        ∃ ob, w = cellA C ob ∧ H'[ob]? = some (BitVec.ofNat 64 a.1) ∧ H'[ob + 1]? = some (Enc.idxW a.2))
      (fun a w s' st ⟨H', hp', hs', h1, h2⟩ => ⟨H', hp', ⟨h1, h2⟩, hs'⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [pFu, pH] _ rfl hlk)
        (pt_spec C hok hc.pt coreWalkFuel coreWalkFuel_lt63 H3 s3 x))
      (fun q w s4 H5 hp5 ⟨hq1, ob, hw, hq2, hq3⟩ => ?_)
    subst hw
    have hp5' : H3 <+: H5 := hp5
    refine UD.specR_heapLoadI' (C := ctxH C H5) tooNn (vv tooPt) ob _ hq2 (by decide) (by simp [sev, Env.get_cons]; rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H5) tooE _ (ob + 1) _ hq3 (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C ob) ?_
    refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [Env.get_cons, Env.get, tooParams, ctxEnv] <;> rfl) ?_
    refine specR_assignI lDh (vv tooE) (Enc.idxW q.2) (by decide) (by simp +decide [sev, Env.get_cons]) ?_
    refine specR_viewIs q.2 (by simp) (by simp +decide [Env.get_cons, Env.get, tooParams, ctxEnv] <;> rfl)
      (by simp +decide [Env.get_cons, Env.get, tooParams, ctxEnv] <;> rfl) (by decide) (fun vw P hv htg hsh => ?_)
    have htl : vw.tagN < 2 ^ 64 := by cases vw <;> simp [ENodeView.tagN]
    refine specR_ifI _ (if vw.tagN = 2 then 1 else 0)
      (by simp only [sev, sev_vv, Env.get_cons]; simp +decide [Flapjack.Compiler.Encoders.Asm.wordCmpHOL,
        ofNat_eq_c_iff _ 2 htl (by decide)]) (fun hw2 => ?_) (fun hw2 => ?_)
    · have h2 : vw.tagN = 2 := by split at hw2 <;> simp_all
      cases vw with
      | sort l =>
        simp only
        refine specR_loadI' tooLv (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW l) (by decide)
          (by simp [sev, Env.get_cons]) (by simp)
          (by simpa [encEView, Enc.encSort] using wordsAt_mem0 P (Enc.idxW l) [] []) ?_
        refine specR_dropMem ?_
        refine specR_atEntry fun t5 ht5 => ?_
        obtain ⟨lv, hlv⟩ := sr_sortDen ht5.sr q.2 l hv
        refine specR_alloc2I (ctxOK_H hok H5) tooZ (vv tooNn) (vv tooLv) (BitVec.ofNat 64 q.1) (Enc.idxW l) (by decide)
          (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => by simp +decide [sev, Env.get_cons])
          (fun H6 ws6 hp6 hws6 => ?_)
        obtain ⟨k0, k1⟩ := img2_get H6 ws6 (BitVec.ofNat 64 q.1) (Enc.idxW l) hws6
        have h6 := img2_prefix H6 ws6 (BitVec.ofNat 64 q.1) (Enc.idxW l) hws6
        have hp56 : H5 <+: _ := (hp6 : H5 <+: H6).trans h6
        refine specR_returnI (vv tooZ) (cellA C H6.length) (by simp [sev, Env.get_cons]; rfl) (fun tt htt => ?_)
        refine ⟨_, H6.length, hp02.trans (hp3.trans (hp5'.trans hp56)), rfl,
          ⟨by simpa using k0, by simp only [List.length_replicate]; have := coreWalkFuel_lt63; omega⟩, k1, by rw [hlv]; rfl, sr_of_eq htt.sr rfl rfl rfl rfl⟩
      | _ => revert h2; simp [ENodeView.tagN]
    · have h2 : vw.tagN ≠ 2 := by intro c; simp [c] at hw2
      cases vw with
      | sort _ => revert h2; simp [ENodeView.tagN]
      | _ => exact specR_hangI
  all_goals
    dsimp only
    refine specR_ifI _ 0 (by simp +decide [sev, UD.ciTag, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun h => absurd rfl h) (fun _ => ?_)
    exact specR_hangI

end


/-! ## `targetMajorOf`'s outside branch (a nested block's container) -/

/-- The twin's `none` arm of `targetMajorOf`: an outside inductive at one of the block's auxiliary types. -/
def targetMajorOutside (mode : ConLeche.CheckMode) (fe : IFEnv) (p : BlockShape) (pfvs args : List EIdx) (I : NIdx)
    (us : LsIdx) : AM TargetMajor := do
        let q ← pinQuot
        if I == q then
          fail (.invalid "target rec: the recursor's major is Quot, which is no inductive")
        else
          match ← targetCtorsOf fe I with
          | none => fail (.invalid "target rec: the recursor's major is not a stored inductive")
          | some (nPc, ctors) => do
            let ds := args.take nPc
            if ds.length != nPc then
              fail (.invalid "target rec: the major's parameters mention more than the \
                recursor's parameters")
            else
              let closed ← ds.allM fun x => do
                if (← bvarB coreWalkFuel x) != 0 then pure false
                else pure (decide ((← fvarB coreWalkFuel x) ≤ p.nP))
              if !closed then
                fail (.invalid "target rec: the major's parameters mention more than the \
                  recursor's parameters")
              else
                let names := p.memberNames
                unless ← ds.anyM (fun x => nestOcc names 0 0 x) do
                  fail (.invalid "target rec: the recursor's major is an outside inductive \
                    at an instantiation that is no auxiliary type of the block (official \
                    generates no such auxiliary recursor: `elim_nested_inductive`, \
                    `is_nested`)")
                let (nIdx, sI) ← targetOutsideInst mode fe I us ds
                unless ← liftFueled "level comparison" (← lvlEq? sI p.resSort) do
                  fail (.invalid "target rec: the recursor's major lives in another \
                    universe than the block (Q1)")
                pure { ind := I, lvls := us, ds := ds, nPc := nPc, nIdx := nIdx,
                       ctors := ctors, member := none, nfs := [], pfvs := pfvs }

def tmxM := ofString "tmx_m"
def tmxP := ofString "tmx_p"
def tmxI := ofString "tmx_i"
def tmxUs := ofString "tmx_us"
def tmxA := ofString "tmx_a"
def tmxRs := ofString "tmx_rs"
def tmxQ := ofString "tmx_q"
def tmxNc := ofString "tmx_nc"
def tmxNp := ofString "tmx_np"
def tmxCs := ofString "tmx_cs"
def tmxAl := ofString "tmx_al"
def tmxDs := ofString "tmx_ds"
def tmxB := ofString "tmx_b"
def tmxO := ofString "tmx_o"
def tmxTi := ofString "tmx_ti"
def tmxNi := ofString "tmx_ni"
def tmxSi := ofString "tmx_si"
def tmxE := ofString "tmx_e"
def tmxRa := ofString "tmx_ra"
def tmxW := ofString "tmx_w"
def fTargetMajorOut := ofString "targetMajorOut"

def tmxParams : List MlS := [tmxM, tmxP, tmxI, tmxUs, tmxA, tmxRs]
def tmxLocals : List MlS := [tmxQ, tmxNc, tmxNp, tmxCs, tmxAl, tmxDs, tmxB, tmxO, tmxTi, tmxNi, tmxSi, tmxE, tmxRa, tmxW]

def tmxInst (C : Ctx) : ProgHOL 64 :=
  .seq (.call (some (some (.local, tmxTi), none)) fTargetOutsideInst [vv tmxI, vv tmxUs, vv tmxDs, vv tmxNp])
  (.seq (.assign .local tmxNi (.load .one (vv tmxTi)))
  (.seq (.assign .local tmxSi (.load .one (.op .add [vv tmxTi, .const 8])))
  (.seq (.call (some (some (.local, tmxE), none)) LLeq.fEqv [vv tmxSi, vv tmxRs])
  (.ite (.cmp .equal (vv tmxE) (.const 2))
    (alloc4 C tmxRa (vv tmxI) (vv tmxUs) (vv tmxDs) (vv tmxNp)
    (alloc4 C tmxW (vv tmxNi) (vv tmxCs) (.const 0) (vv tmxRa) (.return (vv tmxW))))
    hang))))

def tmxDsP (C : Ctx) : ProgHOL 64 :=
  .seq (.call (some (some (.local, tmxDs), none)) fTkb [vv tmxA, .const 0, vv tmxNp])
  (.seq (.call (some (some (.local, tmxB), none)) fClosedAll [vv tmxDs, .const 0, vv tmxNp, vv tmxP])
  (.ite (.cmp .equal (vv tmxB) (.const 0)) hang
  (.seq (.call (some (some (.local, tmxO), none)) fAnyNoc [vv tmxDs, .const 0, vv tmxM, .const 0, .const 0])
  (.ite (.cmp .equal (vv tmxO) (.const 0)) hang (tmxInst C)))))

def tmxBody (C : Ctx) : ProgHOL 64 := prologue tmxLocals
  (.seq (.assign .local tmxQ (.load .one (.const (ecell C (C.PO + PIN_QUOT)))))
  (.ite (.cmp .equal (vv tmxI) (vv tmxQ)) hang
  (.seq (.call (some (some (.local, tmxNc), none)) fNestContainer [vv tmxI])
  (.ite (.cmp .equal (vv tmxNc) (.const 0)) hang
  (.seq (.assign .local tmxNp (.load .one (vv tmxNc)))
  (.seq (.assign .local tmxCs (.load .one (.op .add [vv tmxNc, .const 8])))
  (.seq (.assign .local tmxAl (.load .one (vv tmxA)))
  (.ite (.cmp .lower (vv tmxAl) (vv tmxNp)) hang (tmxDsP C)))))))))

/-- The code `targetMajorOut` runs. -/
structure TMXCodes (C : Ctx) : Prop where
  self : C.code.lookup fTargetMajorOut = some (tmxParams.map (fun p => (p, ShapeHOL.one)), tmxBody C, .one)
  nct : NTCCodes C
  tkb : C.code.lookup fTkb = some (tkbParams.map (fun p => (p, ShapeHOL.one)), tkbBody C, .one)
  ckl : C.code.lookup fClosedAll = some (cklParams.map (fun p => (p, ShapeHOL.one)), cklBody, .one)
  cB : ExB.CodesB C (ExB.bodyB C)
  bvb : C.code.lookup ExB.fBvarB = some ([(pFu, .one), (pH, .one)], ExB.bvbBody C, .one)
  cF : ExF.CodesF C (ExF.bodyF C)
  fvb : C.code.lookup ExF.fFvarB = some ([(pFu, .one), (pH, .one)], ExF.fvbBody C, .one)
  nt : NTCodes C
  too : TOOCodes C
  eqv : C.code.lookup LLeq.fEqv = some ([LEq.pLa, LEq.pLb].map (fun p => (p, ShapeHOL.one)), LLeq.eqvBody, .one)

section
variable {σ : Type}

theorem tmx_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ tmxLocals → (ctxEnv C ++ tmxParams.zip vals).get x = none :=
  Knot.params_none C tmxLocals tmxParams vals (by decide) (by decide)

set_option maxHeartbeats 32000000 in
/-- **`targetMajorOf`'s outside branch**: an outside inductive at one of the block's auxiliary types. -/
theorem tmx_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : TMXCodes C)
    (mode : ConLeche.CheckMode)
    (heqS : ∀ (H : List (BitVec 64)) (u v : LIdx) (s : AState) (lu lv : ConLeche.Level),
      denoteL s.store.ls u = some lu → denoteL s.store.ls v = some lv → CachesOK s →
      SpecR (σ := σ) (Pre (ctxH C H) s [(LEq.pLa, Enc.idxW u), (LEq.pLb, Enc.idxW v)]) LLeq.eqvBody s (lvlEq? u v)
        (fun o w s' st => LLeq.PostOB (ctxH C H) o w s' st))
    (p : BlockShape) (pfvs args : List EIdx) (I : NIdx) (us : LsIdx) (om oa : Nat) (H : List (BitVec 64))
    (hp : C.H <+: H) (hM : PtrsRep C H om (MemberRep C H) p.members) (hml : p.members.length < 2 ^ 59)
    (hpnP : p.nP < 2 ^ 63) (hba : BlkAt H oa (args.map Enc.idxW)) (lrs : ConLeche.Level)
    (hSd : denoteL C.St.ls p.resSort = some lrs) (s : AState) :
    SpecR (σ := σ) (Pre (ctxH C H) s (tmxParams.zip [cellA C om, BitVec.ofNat 64 p.nP, Enc.idxW I, Enc.idxW us,
      cellA C oa, Enc.idxW p.resSort])) (tmxBody C) s (targetMajorOutside mode C.fe p pfvs args I us)
      (PostTM (ctxH C H) pfvs) := by
  refine specR_prologue (postTM_locals _ _) (tmx_none _ _) ?_
  unfold targetMajorOutside
  have hokH := ctxOK_H hok H
  rw [show (pinQuot : AM NIdx) = pinAt PIN_QUOT from rfl]
  refine specR_pinAtI hokH PIN_QUOT (by decide) tmxQ (by decide) ?_
  generalize (ctxH C H).pins.names[PIN_QUOT]'(by rw [hokH.pinsRel.1]; decide) = q
  by_cases hq : I = q
  · subst hq
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Env.get, tmxParams, ctxEnv,
      Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
    simp only [beq_self_eq_true, ite_true]
    exact specR_hangI
  have hne : Enc.idxW I ≠ Enc.idxW q := fun e => hq (Enc.idxW_inj e)
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, tmxParams, ctxEnv,
    Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hne]) (fun h => absurd rfl h) (fun _ => ?_)
  rw [if_neg (by simpa using hq)]
  unfold targetCtorsOf
  refine specR_callNIH (C := ctxH C H) tmxNc fNestContainer ntcParams [vv tmxI] (ntcBody C) [Enc.idxW I] (by decide) rfl
    (by decide) hc.nct.self ⟨by simp +decide [sev, Env.get_cons, Env.get, tmxParams, ctxEnv], trivial⟩
    (PostNC (ctxH C H)) (fun o w _ H' => (o = none → w = 0) ∧ ∀ np cs, o = some (np, cs) → ∃ r op, w = cellA C r ∧
      NatE H' r np ∧ H'[r + 1]? = some (cellA C op) ∧ CtorsRep C H' op cs)
    (fun o w s' st ⟨H', hp', hs', h1, h2⟩ => ⟨H', hp', ⟨h1, fun np cs h => by
      obtain ⟨r, op, a, b, c, d⟩ := h2 np cs h; exact ⟨r, op, a, b, c, d⟩⟩, hs'⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ntcParams _ rfl hlk) (ntc_spec C hok hc.nct I H s))
    (fun o w s1 H1 hp1 ⟨hn1, hs1⟩ => ?_)
  have hp1' : H <+: H1 := hp1
  rcases o with _ | ⟨np, cs⟩
  · rw [hn1 rfl]
    exact specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
  obtain ⟨r, op, rfl, hnp, hr1, hcs⟩ := hs1 np cs rfl
  refine specR_fact (fun t ht' => inv_heapLen ht') (fun hHN => ?_)
  have hHN' : H1.length ≤ C.HN := hHN
  have hrl : r < H1.length := (List.getElem?_eq_some_iff.mp hnp.1).1
  have hne0 : cellA C r ≠ 0 := cellA_ne0 C hok r (by omega)
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne0)
    (fun h => absurd rfl h) (fun _ => ?_)
  simp only
  refine UD.specR_heapLoadI' (C := ctxH C H1) tmxNp (vv tmxNc) r _ hnp.1 (by decide) (by simp [sev, Env.get_cons]; rfl) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H1) tmxCs _ (r + 1) _ hr1 (by decide)
    (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C r) ?_
  have hba1 := blkAt_mono hba hp1'
  refine UD.specR_heapLoadI' (C := ctxH C H1) tmxAl (vv tmxA) oa _ hba1.1 (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, tmxParams, ctxEnv]; rfl) ?_
  refine specR_atEntry fun t1 ht1 => ?_
  have hal := Big.blk_small0 (ctxOK_H hok H1) ht1.sr hba1
  simp only [List.length_map] at hal
  have hnp63 := hnp.2
  have hlw := ConPanqueque.T.Decl.nd_lt_iff args.length np (by omega) (by omega)
  by_cases hge : np ≤ args.length
  swap
  · have hb : ((args.take np).length != np) = true := by simp; omega
    rw [if_pos hb]
    exact specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Env.get, tmxParams, ctxEnv,
        Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr (by omega)]) (fun _ => specR_hangI)
      (fun h => absurd h (by decide))
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, tmxParams, ctxEnv,
    Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; omega) (fun h => absurd rfl h) (fun _ => ?_)
  have htl : (args.take np).length = np := by simp; omega
  rw [if_neg (by simp [htl])]
  unfold tmxDsP
  refine specR_callPure (C := ctxH C H1) tmxDs fTkb tkbParams [vv tmxA, .const 0, vv tmxNp] (tkbBody C)
    [cellA C oa, BitVec.ofNat 64 0, BitVec.ofNat 64 np] ((args.take np).drop 0) (by decide) rfl (by decide) hc.tkb
    ⟨by simp +decide [sev, Env.get_cons, Env.get, tmxParams, ctxEnv], rfl, by simp +decide [sev, Env.get_cons], trivial⟩
    (PostA (ctxH C H1)) (fun rs w _ H' => ∃ o, w = cellA C o ∧ BlkAt H' o (rs.map Enc.idxW))
    (fun rs w s' st ⟨H', o, hp', hw, hr, hsr⟩ => ⟨H', hp', ⟨o, hw, hr⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu tkbParams _ rfl hlk)
      (tkb_spec C hok hc.tkb args oa np hge (by omega) H1 (hp.trans hp1') (elemsAt_of_blk (ys := []) (by simpa using hba1))
        np 0 H1 s1 (by omega) (by omega) (List.prefix_refl _)))
    (fun w H2 hp2 ⟨od, hw, hds⟩ => ?_)
  subst hw
  simp only [List.drop_zero] at hds
  have hp2' : H1 <+: H2 := hp2
  refine specR_callNIH (C := ctxH C H2) tmxB fClosedAll cklParams [vv tmxDs, .const 0, vv tmxNp, vv tmxP] cklBody
    [cellA C od, BitVec.ofNat 64 0, BitVec.ofNat 64 (args.take np).length, BitVec.ofNat 64 p.nP] (by decide) rfl
    (by decide) hc.ckl
    ⟨by simp +decide [sev, Env.get_cons], rfl, by simp +decide [sev, Env.get_cons, htl],
      by simp +decide [sev, Env.get_cons, Env.get, tmxParams, ctxEnv], trivial⟩
    (PostB (ctxH C H2)) (fun b w _ _ => w = boolW b) (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu cklParams _ rfl hlk)
      (by
        have h := ckl_spec (σ := σ) C hok hc.ckl hc.cB hc.bvb hc.cF hc.fvb (args.take np) od p.nP hpnP H2 hds _ 0 s1 rfl (by omega)
        simp only [List.drop_zero] at h; exact h))
    (fun b w s3 H3 hp3 hw => ?_)
  subst hw
  have hp3' : H2 <+: H3 := hp3
  cases b
  · simp only [Bool.not_false, ite_true]
    exact specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
    (fun h => absurd rfl h) (fun _ => ?_)
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, BlockShape.memberNames]
  have hp13 : H1 <+: H3 := hp2'.trans hp3'
  have hM3 : PtrsRep C H3 om (MemberRep C H3) p.members :=
    ptrsRep_mono (hp1'.trans hp13) (fun _ _ h => memberRep_mono (hp1'.trans hp13) h) hM
  have hds3 := blkAt_mono hds hp3'
  refine specR_callNIH (C := ctxH C H3) tmxO fAnyNoc ayParams [vv tmxDs, .const 0, vv tmxM, .const 0, .const 0] ayBody
    [cellA C od, BitVec.ofNat 64 0, cellA C om, BitVec.ofNat 64 0, BitVec.ofNat 64 0] (by decide) rfl (by decide) hc.nt.any
    ⟨by simp +decide [sev, Env.get_cons], rfl, by simp +decide [sev, Env.get_cons, Env.get, tmxParams, ctxEnv], rfl, rfl,
      trivial⟩
    (PostB (ctxH C H3)) (fun b w _ _ => w = boolW b) (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ayParams _ rfl hlk)
      (by
        have h := ay_spec (σ := σ) (ctxH C H3) (ctxOK_H hok H3) (by ctx_tr hc.nt) p.members om hM3 hml 0 0 (by decide) (by decide)
          (args.take np) od (by omega) _ 0 H3 s3 rfl (by omega) (List.prefix_refl _) hds3
        simp only [List.drop_zero] at h; exact h))
    (fun b w s4 H4 hp4 hw => ?_)
  subst hw
  have hp4' : H3 <+: H4 := hp4
  cases b
  · exact specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
    (fun h => absurd rfl h) (fun _ => ?_)
  simp only [ite_true, pure_bind]
  unfold tmxInst
  have hds4 := blkAt_mono hds3 hp4'
  refine specR_callNIH (C := ctxH C H4) tmxTi fTargetOutsideInst tooParams [vv tmxI, vv tmxUs, vv tmxDs, vv tmxNp]
    (tooBody C) [Enc.idxW I, Enc.idxW us, cellA C od, BitVec.ofNat 64 (args.take np).length] (by decide) rfl (by decide)
    hc.too.self
    ⟨by simp +decide [sev, Env.get_cons, Env.get, tmxParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, tmxParams, ctxEnv],
      by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons, htl], trivial⟩
    (PostTOO (ctxH C H4)) (fun a w s' H' => ∃ rt, w = cellA C rt ∧ NatE H' rt a.1 ∧ H'[rt + 1]? = some (Enc.idxW a.2) ∧
      (denoteL s'.store.ls a.2).isSome = true)
    (fun a w s' st ⟨H', rt, hp', hw, h1, h2, h3, hsr⟩ => ⟨H', hp', ⟨rt, hw, h1, h2, h3⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu tooParams _ rfl hlk)
      (too_spec ra C hok hc.too mode I us (args.take np) od H4 hds4 s4))
    (fun ti w s5 H5 hp5 ⟨rt, hw, hni, hsi, hsd⟩ => ?_)
  subst hw
  have hp5' : H4 <+: H5 := hp5
  obtain ⟨nI, sI⟩ := ti
  simp only at hni hsi hsd ⊢
  refine UD.specR_heapLoadI' (C := ctxH C H5) tmxNi (vv tmxTi) rt _ hni.1 (by decide) (by simp [sev, Env.get_cons]; rfl) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H5) tmxSi _ (rt + 1) _ hsi (by decide)
    (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C rt) ?_
  refine specR_atEntry fun t5 ht5 => ?_
  obtain ⟨lsI, hlsI⟩ := Option.isSome_iff_exists.mp hsd
  have hrsD : denoteL s5.store.ls p.resSort = some lrs := ConRon.Bridge.denoteL_ext hSd ht5.sr.floor
  refine specR_callNIH (C := ctxH C H5) tmxE LLeq.fEqv [LEq.pLa, LEq.pLb] [vv tmxSi, vv tmxRs] LLeq.eqvBody
    [Enc.idxW sI, Enc.idxW p.resSort] (by decide) rfl (by decide) hc.eqv
    ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons, Env.get, tmxParams, ctxEnv], trivial⟩
    (LLeq.PostOB (ctxH C H5)) (fun o w s' H' => H' = H5 ∧ w = LLeq.obW o)
    (fun o w s' st ⟨hw, hsr⟩ => ⟨H5, List.prefix_refl _, ⟨rfl, hw⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [LEq.pLa, LEq.pLb] _ rfl hlk)
      (heqS H5 sI p.resSort s5 lsI lrs hlsI hrsD ht5.sr.cok))
    (fun o w s6 H6 hp6 ⟨eH6, hw⟩ => ?_)
  subst hw; subst eH6
  rcases o with _ | ⟨_ | _⟩
  · exact specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, LLeq.obW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun h => absurd rfl h) (fun _ => specR_hangI)
  · exact specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, LLeq.obW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun h => absurd rfl h) (fun _ => specR_hangI)
  refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, LLeq.obW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
    (fun _ => ?_) (fun h => absurd h (by decide))
  simp only [liftFueled, pure_bind, ite_true]
  refine specR_alloc4I (ctxOK_H hok H6) tmxRa (vv tmxI) (vv tmxUs) (vv tmxDs) (vv tmxNp)
    (Enc.idxW I) (Enc.idxW us) (cellA C od) (BitVec.ofNat 64 np) (by decide)
    (fun _ => by simp +decide [sev, Env.get_cons, Env.get, tmxParams, ctxEnv])
    (fun _ => by simp +decide [sev, Env.get_cons, Env.get, tmxParams, ctxEnv])
    (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => by simp +decide [sev, Env.get_cons])
    (fun H7 ws7 hp7 hws7 _ => ?_)
  obtain ⟨a0, a1, a2, a3⟩ := img4_get H7 ws7 (Enc.idxW I) (Enc.idxW us) (cellA C od) (BitVec.ofNat 64 np) hws7
  have h7 := img4_prefix H7 ws7 (Enc.idxW I) (Enc.idxW us) (cellA C od) (BitVec.ofNat 64 np) hws7
  have hp67 : H6 <+: _ := (hp7 : H6 <+: H7).trans h7
  refine specR_alloc4I (ctxOK_H hok _) tmxW (vv tmxNi) (vv tmxCs) (.const 0) (vv tmxRa)
    (BitVec.ofNat 64 nI) (cellA C op) 0 (cellA C H7.length) (by decide)
    (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => by simp +decide [sev, Env.get_cons])
    (fun _ => rfl) (fun _ => by simp +decide [sev, Env.get_cons]; rfl) (fun H8 ws8 hp8 hws8 _ => ?_)
  obtain ⟨b0, b1, b2, b3⟩ := img4_get H8 ws8 (BitVec.ofNat 64 nI) (cellA C op) 0 (cellA C H7.length) hws8
  have h8 := img4_prefix H8 ws8 (BitVec.ofNat 64 nI) (cellA C op) 0 (cellA C H7.length) hws8
  have hp78 : _ <+: _ := (hp8 : _ <+: H8).trans h8
  have hp18 : H1 <+: _ := hp13.trans (hp4'.trans (hp5'.trans (hp6.trans (hp67.trans hp78))))
  refine specR_returnI (vv tmxW) (cellA C H8.length) (by simp [sev, Env.get_cons]; rfl) (fun tt htt => ?_)
  refine ⟨_, H8.length, hp1'.trans hp18, rfl, ⟨H7.length, b3, get_prefix a0 hp78, get_prefix a1 hp78,
    ⟨od, get_prefix a2 hp78, blkAt_mono hds (hp3'.trans (hp4'.trans (hp5'.trans (hp6.trans (hp67.trans hp78)))))⟩,
    ⟨get_prefix a3 hp78, hnp63⟩, ⟨b0, hni.2⟩,
    ⟨op, b1, ctorsRep_mono hp18 hcs⟩, by simpa [optNatW] using b2, fun t' ht' => by simp at ht'⟩,
    rfl, rfl, sr_of_eq htt.sr rfl rfl rfl rfl⟩

end


/-! ## `targetMajorOf` -/

def tmoM := ofString "tmo_m"
def tmoP := ofString "tmo_p"
def tmoL := ofString "tmo_l"
def tmoF := ofString "tmo_f"
def tmoT := ofString "tmo_t"
def tmoA := ofString "tmo_a"
def tmoHd := ofString "tmo_hd"
def tmoI := ofString "tmo_i"
def tmoUs := ofString "tmo_us"
def tmoK := ofString "tmo_k"
def tmoTi := ofString "tmo_ti"
def tmoMp := ofString "tmo_mp"
def tmoNx := ofString "tmo_nx"
def tmoCs := ofString "tmo_cs"
def tmoBl := ofString "tmo_bl"
def tmoAl := ofString "tmo_al"
def tmoFl := ofString "tmo_fl"
def tmoR := ofString "tmo_r"
def tmoRa := ofString "tmo_ra"
def tmoW := ofString "tmo_w"
def tmoRs := ofString "tmo_rs"
def fTargetMajor := ofString "targetMajorOf"

def tmoParams : List MlS := [tmoM, tmoP, tmoL, tmoF, tmoT, tmoRs]
def tmoLocals : List MlS := gaaLocals ++ [tmoA, tmoHd, tmoI, tmoUs, tmoK, tmoTi, tmoMp, tmoNx, tmoCs, tmoBl, tmoAl, tmoFl,
  tmoR, tmoRa, tmoW]

def tmoRec (C : Ctx) : ProgHOL 64 :=
  alloc4 C tmoRa (vv tmoI) (vv tmoUs) (vv tmoF) (vv tmoP)
    (alloc4 C tmoW (vv tmoNx) (vv tmoCs) (.op .add [vv tmoTi, .const 1]) (vv tmoRa) (.return (vv tmoW)))

def tmoArgs (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local tmoAl (.load .one (vv tmoA)))
  (.ite (.cmp .lower (vv tmoAl) (vv tmoP)) hang
  (.seq (.assign .local tmoFl (.load .one (vv tmoF)))
  (.ite (.cmp .equal (vv tmoFl) (vv tmoP))
    (.seq (.call (some (some (.local, tmoR), none)) fPrefEq [vv tmoA, vv tmoF, .const 0, vv tmoP])
      (.ite (.cmp .equal (vv tmoR) (.const 0)) hang (tmoRec C)))
    hang)))

def tmoMember (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local tmoK (.load .one (vv tmoM)))
  (.seq (.call (some (some (.local, tmoTi), none)) fMemFindIdx [vv tmoM, vv tmoI, .const 0, vv tmoK])
  (.ite (.cmp .equal (vv tmoTi) (.const 0))
    (.seq (.call (some (some (.local, tmoW), none)) fTargetMajorOut [vv tmoM, vv tmoP, vv tmoI, vv tmoUs, vv tmoA, vv tmoRs])
      (.return (vv tmoW)))
  (.seq (.assign .local tmoTi (.op .sub [vv tmoTi, .const 1]))
  (.seq (.assign .local tmoMp (.load .one (.op .add [vv tmoM, .op .add [.panop .mul [vv tmoTi, .const 8], .const 8]])))
  (.seq (.assign .local tmoNx (.load .one (.op .add [vv tmoMp, .const 16])))
  (.seq (.assign .local tmoCs (.load .one (.op .add [vv tmoMp, .const 24])))
  (.seq (.call (some (some (.local, tmoBl), none)) fParamLevels [vv tmoL])
  (.ite (.cmp .equal (vv tmoUs) (vv tmoBl)) (tmoArgs C) hang))))))))

def tmoBody (C : Ctx) : ProgHOL 64 := prologue tmoLocals
  (.seq (.call (some (some (.local, tmoA), none)) ExG.fGaa [.const (BitVec.ofNat 64 coreWalkFuel), vv tmoT])
  (.seq (.call (some (some (.local, tmoHd), none)) fGetAppFn [.const (BitVec.ofNat 64 coreWalkFuel), vv tmoT])
  (.ite (tagIsE tmoHd 3)
    (.seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv tmoHd)) (.seq eViewP
    (.seq (.assign .local tmoI (.load .one (vv lRp)))
    (.seq (.assign .local tmoUs (.load .one (.op .add [vv lRp, .const 8]))) (tmoMember C))))))
    hang)))

/-- The code `targetMajorOf` runs. -/
structure TMOCodes (C : Ctx) : Prop where
  self : C.code.lookup fTargetMajor = some (tmoParams.map (fun p => (p, ShapeHOL.one)), tmoBody C, .one)
  tmx : TMXCodes C
  gaa : C.code.lookup ExG.fGaa = some ([(pFu, .one), (pH, .one)], ExG.gaaBody C, .one)
  gf : C.code.lookup fGetAppFn = some ([(pFu, .one), (pH, .one)], getAppFnBody, .one)
  mfi : C.code.lookup fMemFindIdx = some (mfiParams.map (fun p => (p, ShapeHOL.one)), mfiBody, .one)
  pl : C.code.lookup fParamLevels = some (plParams.map (fun p => (p, ShapeHOL.one)), plBody C, .one)
  pf : C.code.lookup fPlFill = some (pfParams.map (fun p => (p, ShapeHOL.one)), pfBody, .one)
  ilp1 : C.code.lookup fInternLParam = some ([(lEn, .one)], internLParamBody, .one)
  ils : C.code.lookup fInternLs = some ([(pKey, .one), (lEc, .one)], internLsBody, .one)
  pe : C.code.lookup fPrefEq = some (peParams.map (fun p => (p, ShapeHOL.one)), peBody, .one)

section
variable {σ : Type}

theorem tmo_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ tmoLocals → (ctxEnv C ++ tmoParams.zip vals).get x = none :=
  Knot.params_none C tmoLocals tmoParams vals (by decide) (by decide)

set_option maxHeartbeats 16000000 in
/-- **`targetMajorOf`** at the openers (a non-member major halts). -/
theorem tmo_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : TMOCodes C)
    (mode : ConLeche.CheckMode)
    (heqS : ∀ (H : List (BitVec 64)) (u v : LIdx) (s : AState) (lu lv : ConLeche.Level),
      denoteL s.store.ls u = some lu → denoteL s.store.ls v = some lv → CachesOK s →
      SpecR (σ := σ) (Pre (ctxH C H) s [(LEq.pLa, Enc.idxW u), (LEq.pLb, Enc.idxW v)]) LLeq.eqvBody s (lvlEq? u v)
        (fun o w s' st => LLeq.PostOB (ctxH C H) o w s' st))
    (p : BlockShape) (pfvs : List EIdx) (mty : EIdx) (om ol pf : Nat)
    (H : List (BitVec 64)) (hp : C.H <+: H) (hM : PtrsRep C H om (MemberRep C H) p.members)
    (hml : p.members.length < 2 ^ 59) (hpnP : p.nP < 2 ^ 63)
    (hnI : ∀ i (hi : i < p.members.length), p.members[i].nIdx < 2 ^ 63)
    (hlps : EBlk H ol (p.lps.map Enc.idxW)) (hlpl : p.lps.length < 2 ^ 59) (hpf : BlkAt H pf (pfvs.map Enc.idxW))
    (lrs : ConLeche.Level) (hSd : denoteL C.St.ls p.resSort = some lrs) (s : AState) :
    SpecR (σ := σ) (Pre (ctxH C H) s (tmoParams.zip [cellA C om, BitVec.ofNat 64 p.nP, cellA C ol, cellA C pf,
      Enc.idxW mty, Enc.idxW p.resSort])) (tmoBody C) s (targetMajorOf mode C.fe p pfvs pfvs mty) (PostTM (ctxH C H) pfvs) := by
  refine specR_prologue (postTM_locals _ _) (tmo_none _ _) ?_
  unfold targetMajorOf
  have hokH := ctxOK_H hok H
  refine specR_callNIH (C := ctxH C H) tmoA ExG.fGaa [pFu, pH] [.const (BitVec.ofNat 64 coreWalkFuel), vv tmoT]
    (ExG.gaaBody C) [BitVec.ofNat 64 coreWalkFuel, Enc.idxW mty] (by decide) rfl (by decide) hc.gaa
    ⟨rfl, by simp +decide [sev, Env.get, tmoParams, ctxEnv], trivial⟩
    (PostA (ctxH C H)) (fun a w _ H3 => ∃ o3, w = cellA C o3 ∧ BlkAt H3 o3 (a.map Enc.idxW))
    (fun a w s' st ⟨H3, o3, hp, hw, hb, hsr⟩ => ⟨H3, hp, ⟨o3, hw, hb⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [pFu, pH] _ rfl hlk)
      (ExG.gaa_spec (ctxH C H) hokH hc.gaa coreWalkFuel CV.coreWalkFuel_lt H mty s))
    (fun args w s1 H1 hp1 ⟨oa, hw, hba⟩ => ?_)
  subst hw
  have hp1' : H <+: H1 := hp1
  refine specR_callNIM tmoHd fGetAppFn [pFu, pH] [.const (BitVec.ofNat 64 coreWalkFuel), vv tmoT]
    getAppFnBody [BitVec.ofNat 64 coreWalkFuel, Enc.idxW mty] (by decide) rfl (by decide) hc.gf
    ⟨rfl, by simp +decide [sev, Env.get_cons, Env.get, tmoParams, ctxEnv], trivial⟩
    (fun a w s' st => getAppFn coreWalkFuel mty s1 = .ok (a, s') ∧ Post (ctxH C H1) s1 a w s' st)
    (fun a w s' st ⟨_, _, hs, hsr⟩ => hs ▸ hsr)
    (fun u hu _ hlk => specR_run (fun t ht => by
      subst ht
      exact getAppFn_spec (ctxH C H1) hc.gf coreWalkFuel mty s1 CV.coreWalkFuel_lt t
        ⟨hu, hlk 0 (by decide), hlk 1 (by decide)⟩))
    (fun hd w s' st ⟨_, hw, hsA, _⟩ => ?_)
  subst hw
  have hs' : s1 = s' := hsA.symm
  subst hs'
  refine Knot.specR_tagIteV tmoHd hd 3 (by decide) (by decide) (by simp +decide [Env.get_cons]) (fun htc => ?_)
    (fun htc => ?_)
  swap
  · rw [ite_eq_right (show ¬ (hd.tag == ETag.const) = true by simpa [ETag.const] using htc)]
    exact specR_hangI
  rw [ite_eq_left (show (hd.tag == ETag.const) = true by simp [htc, ETag.const])]
  refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [Env.get_cons, Env.get, tmoParams, ctxEnv] <;> rfl) ?_
  refine specR_assignI lDh (vv tmoHd) (Enc.idxW hd) (by decide) (by simp +decide [sev, Env.get_cons]) ?_
  refine ConPanqueque.T.Big.specR_viewP hd (by simp) (by simp +decide [Env.get_cons, Env.get, tmoParams, ctxEnv] <;> rfl)
    (by simp +decide [Env.get_cons, Env.get, tmoParams, ctxEnv] <;> rfl) (by decide) (fun v P hv htn _ => ?_)
  have h3 : v.tagN = 3 := by rw [htn, htc]; rfl
  obtain ⟨iName, us, rfl⟩ := UD.tagN_const h3
  have hvc : s1.store.viewConst hd = some (iName, us) := ConPanqueque.T.WC.viewConst_of_view (by rw [htc]; rfl) hv
  refine specR_runBind (by rw [ConPanqueque.T.WC.viewConst_run, hvc]) ?_
  dsimp only
  refine specR_loadI' tmoI (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW iName) (by decide)
    (by simp [sev, Env.get_cons]) (by simp)
    (by simpa [encEView, Enc.encConst] using wordsAt_mem0 P (Enc.idxW iName) [Enc.idxW us] []) ?_
  refine specR_loadI' tmoUs _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW us) (by decide)
    (by simp +decide [sev, Env.get_cons]) rfl
    (by simpa [encEView, Enc.encConst] using wordsAt_mem1 P (Enc.idxW iName) (Enc.idxW us) [] []) ?_
  unfold tmoMember
  have hM1 : PtrsRep C H1 om (MemberRep C H1) p.members := ptrsRep_mono hp1' (fun _ _ h => memberRep_mono hp1' h) hM
  refine UD.specR_heapLoadI' (C := ctxH C H1) tmoK (vv tmoM) om _ hM1.1 (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, tmoParams, ctxEnv]; rfl) ?_
  have hfi : p.memberNames.findIdx? (· == iName) =
      (((p.members.map (·.cvT.name)).drop 0).findIdx? (· == iName)).map (· + 0) := by
    simp [BlockShape.memberNames]
  rw [hfi]
  refine specR_pureBind ((((p.members.map (·.cvT.name)).drop 0).findIdx? (· == iName)).map (· + 0)) ?_
  refine specR_callNIM tmoTi fMemFindIdx mfiParams [vv tmoM, vv tmoI, .const 0, vv tmoK] mfiBody
    [cellA C om, Enc.idxW iName, BitVec.ofNat 64 0, BitVec.ofNat 64 p.members.length] (by decide) rfl (by decide) hc.mfi
    ⟨by simp +decide [sev, Env.get_cons, Env.get, tmoParams, ctxEnv], by simp +decide [sev, Env.get_cons], rfl,
      by simp +decide [sev, Env.get_cons], trivial⟩
    (fun a w s' st => (pure ((((p.members.map (·.cvT.name)).drop 0).findIdx? (· == iName)).map (· + 0)) : AM (Option Nat)) s1 =
      .ok (a, s') ∧ PostON (ctxH C H1) a w s' st) (fun _ _ _ _ h => h.2.2.2)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu mfiParams _ rfl hlk)
      (mfi_spec C hok hc.mfi p.members iName om H1 hM1 hml _ 0 s1 rfl (by omega))))
    (fun a w s2 st ⟨hrun, hw, hb, _⟩ => ?_)
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨hra, hs2⟩ := hrun
  subst hw; subst hs2
  rw [hra]
  rcases a with _ | t
  · refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, optNatW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    refine specR_congr (m' := targetMajorOutside mode C.fe p pfvs args iName us >>= fun r => pure r)
      (by rw [bind_pure]; rfl) ?_
    refine specR_callNIH (C := ctxH C H1) tmoW fTargetMajorOut tmxParams [vv tmoM, vv tmoP, vv tmoI, vv tmoUs, vv tmoA, vv tmoRs]
      (tmxBody C) [cellA C om, BitVec.ofNat 64 p.nP, Enc.idxW iName, Enc.idxW us, cellA C oa, Enc.idxW p.resSort]
      (by decide) rfl (by decide) hc.tmx.self
      ⟨by simp +decide [sev, Env.get_cons, Env.get, tmoParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, tmoParams, ctxEnv],
        by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons],
        by simp +decide [sev, Env.get_cons, Env.get, tmoParams, ctxEnv], trivial⟩
      (PostTM (ctxH C H1) pfvs) (fun m w _ H' => ∃ o, w = cellA C o ∧ TMRep C H' o m ∧ m.pfvs = pfvs ∧ m.nfs = [])
      (fun m w s' st ⟨H', o, hp', hw, h1, h2, h3, hsr⟩ => ⟨H', hp', ⟨o, hw, h1, h2, h3⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu tmxParams _ rfl hlk)
        (tmx_spec ra C hok hc.tmx mode heqS p pfvs args iName us om oa H1 (hp.trans hp1') hM1 hml hpnP hba lrs hSd s1))
      (fun m w s3 H3 hp3 ⟨o3, hw3, h1, h2, h3⟩ => ?_)
    exact specR_returnI _ _ (by simp [Env.get]) (fun tt htt => ⟨H3, o3, hp1'.trans (hp3 : H1 <+: H3), hw3, h1, h2, h3,
      sr_of_eq htt.sr rfl rfl rfl rfl⟩)
  have ht63 := hb t rfl
  have htl : t < p.members.length := by
    have h1 : ((p.members.map (·.cvT.name)).drop 0).findIdx? (· == iName) = some t := by
      have := hra; simp only [Option.map_eq_some_iff] at this; obtain ⟨a, ha, he⟩ := this; simp at he; rw [← he]; exact ha
    have := List.findIdx?_eq_some_iff_getElem.mp h1
    obtain ⟨hlt, -⟩ := this; simpa using hlt
  have hnt : BitVec.ofNat 64 (t + 1) ≠ 0#64 := by intro e; have := congrArg BitVec.toNat e; simp at this; omega
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, optNatW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hnt)
    (fun h => absurd rfl h) (fun _ => ?_)
  refine specR_assignI tmoTi _ (BitVec.ofNat 64 t) (by decide)
    (by simp +decide [sev, Env.get_cons, optNatW]; exact word_sub_eq (t + 1) 1 (by omega) (by omega)) ?_
  obtain ⟨omt, hmt, hrep⟩ := hM1.2 t htl
  obtain ⟨-, -, hnx, ⟨oc, hcs, hcr⟩⟩ := hrep
  refine UD.specR_heapLoadI' (C := ctxH C H1) tmoMp _ (om + 1 + t) _ hmt (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, tmoParams, ctxEnv]; exact cellA_mulIdx C om t (by omega)) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H1) tmoNx _ (omt + 2) _ hnx (by decide)
    (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C omt 2) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H1) tmoCs _ (omt + 3) _ hcs (by decide)
    (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C omt 3) ?_
  simp only [List.getElem?_eq_getElem htl, unwrapOr, pure_bind]
  refine specR_callNIH (C := ctxH C H1) tmoBl fParamLevels plParams [vv tmoL] (plBody C) [cellA C ol] (by decide) rfl
    (by decide) hc.pl ⟨by simp +decide [sev, Env.get_cons, Env.get, tmoParams, ctxEnv], trivial⟩
    (PostLsH (ctxH C H1)) (fun h w _ _ => w = Enc.idxW h) (fun h w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu plParams _ rfl hlk)
      (pl_spec ra C hok hc.pl hc.pf hc.ilp1 hc.ils p.lps ol hlpl H1 s1 (eblk_mono hlps hp1')))
    (fun blvls wu s3 H3 hp3 hwu => ?_)
  subst hwu
  have hp3' : H1 <+: H3 := hp3
  by_cases hus : us = blvls
  swap
  · have hne : Enc.idxW us ≠ Enc.idxW blvls := fun e => hus (Enc.idxW_inj e)
    exact specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hne])
      (fun h => absurd rfl h) (fun _ => specR_hangI)
  subst hus
  refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
    (fun _ => ?_) (fun h => absurd h (by decide))
  unfold tmoArgs
  have hba3 : BlkAt H3 oa (args.map Enc.idxW) := blkAt_mono hba hp3'
  have hpf3 : BlkAt H3 pf (pfvs.map Enc.idxW) := blkAt_mono hpf (hp1'.trans hp3')
  refine UD.specR_heapLoadI' (C := ctxH C H3) tmoAl (vv tmoA) oa _ hba3.1 (by decide) (by simp +decide [sev, Env.get_cons]; rfl) ?_
  refine specR_atEntry fun t3 ht3 => ?_
  have hal := Big.blk_small0 (ctxOK_H hok H3) ht3.sr hba3
  have hfl := Big.blk_small0 (ctxOK_H hok H3) ht3.sr hpf3
  simp only [List.length_map] at hal hfl
  have hlw := ConPanqueque.T.Decl.nd_lt_iff args.length p.nP (by omega) (by omega)
  by_cases hge : p.nP ≤ args.length
  swap
  · exact specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Env.get, tmoParams, ctxEnv,
        Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr (by omega)]) (fun _ => specR_hangI) (fun h => absurd h (by decide))
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, tmoParams, ctxEnv,
      Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; omega) (fun h => absurd rfl h) (fun _ => ?_)
  refine UD.specR_heapLoadI' (C := ctxH C H3) tmoFl (vv tmoF) pf _ hpf3.1 (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, tmoParams, ctxEnv]; rfl) ?_
  by_cases hfe : pfvs.length = p.nP
  swap
  · have hne : BitVec.ofNat 64 pfvs.length ≠ BitVec.ofNat 64 p.nP := by
      intro e; have := congrArg BitVec.toNat e; simp at this; omega
    exact specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, tmoParams, ctxEnv,
        Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne) (fun h => absurd rfl h) (fun _ => specR_hangI)
  refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Env.get, tmoParams, ctxEnv,
      Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hfe]) (fun _ => ?_) (fun h => absurd h (by decide))
  refine specR_pureBind ((args.take p.nP).drop 0 == pfvs.drop 0) ?_
  refine specR_callCB (C := ctxH C H3) tmoR fPrefEq peParams [vv tmoA, vv tmoF, .const 0, vv tmoP] peBody
    [cellA C oa, cellA C pf, BitVec.ofNat 64 0, BitVec.ofNat 64 p.nP] (by decide) rfl (by decide) hc.pe
    ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons, Env.get, tmoParams, ctxEnv], rfl,
      by simp +decide [sev, Env.get_cons, Env.get, tmoParams, ctxEnv], trivial⟩
    (callee_of_pre rfl (pe_spec C hok hc.pe args pfvs oa pf p.nP hge hfe H3 hba3 hpf3 _ 0 s3 rfl
      (by omega))) (fun rb s4 H4 hp4 hrun => ?_)
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨hrb, hs4⟩ := hrun
  subst hs4
  have hp4' : H3 <+: H4 := hp4
  by_cases hb2 : rb = true
  swap
  · have hb2' : rb = false := by simpa using hb2
    subst hb2'
    exact specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
  subst hb2
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
    (fun h => absurd rfl h) (fun _ => ?_)
  have htk : (List.take p.nP args == List.take p.nP pfvs) = true := by
    rw [List.take_of_length_le (show pfvs.length ≤ p.nP by omega)]; simpa only [List.drop_zero] using hrb
  rw [if_pos (by simp only [beq_self_eq_true, htk, Bool.true_and])]
  unfold tmoRec
  have hp34 : H1 <+: H4 := hp3'.trans hp4'
  refine specR_alloc4I (ctxOK_H hok H4) tmoRa (vv tmoI) (vv tmoUs) (vv tmoF) (vv tmoP)
    (Enc.idxW iName) (Enc.idxW us) (cellA C pf) (BitVec.ofNat 64 p.nP) (by decide)
    (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => by simp +decide [sev, Env.get_cons])
    (fun _ => by simp +decide [sev, Env.get_cons, Env.get, tmoParams, ctxEnv])
    (fun _ => by simp +decide [sev, Env.get_cons, Env.get, tmoParams, ctxEnv]) (fun H5 ws5 hp5 hws5 _ => ?_)
  obtain ⟨a0, a1, a2, a3⟩ := img4_get H5 ws5 (Enc.idxW iName) (Enc.idxW us) (cellA C pf) (BitVec.ofNat 64 p.nP) hws5
  have h5 := img4_prefix H5 ws5 (Enc.idxW iName) (Enc.idxW us) (cellA C pf) (BitVec.ofNat 64 p.nP) hws5
  have hp45 : H4 <+: _ := (hp5 : H4 <+: H5).trans h5
  refine specR_alloc4I (ctxOK_H hok _) tmoW (vv tmoNx) (vv tmoCs) (.op .add [vv tmoTi, .const 1]) (vv tmoRa)
    (BitVec.ofNat 64 p.members[t].nIdx) (cellA C oc) (BitVec.ofNat 64 (t + 1)) (cellA C H5.length) (by decide)
    (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => by simp +decide [sev, Env.get_cons])
    (fun _ => by simp +decide [sev, Env.get_cons]; exact word_add1_eq t)
    (fun _ => by simp +decide [sev, Env.get_cons]; rfl) (fun H6 ws6 hp6 hws6 _ => ?_)
  obtain ⟨b0, b1, b2, b3⟩ := img4_get H6 ws6 (BitVec.ofNat 64 p.members[t].nIdx) (cellA C oc) (BitVec.ofNat 64 (t + 1))
    (cellA C H5.length) hws6
  have h6 := img4_prefix H6 ws6 (BitVec.ofNat 64 p.members[t].nIdx) (cellA C oc) (BitVec.ofNat 64 (t + 1))
    (cellA C H5.length) hws6
  have hp56 : _ <+: _ := (hp6 : _ <+: H6).trans h6
  have hpf6 := blkAt_mono hpf3 (hp4'.trans (hp45.trans hp56))
  refine specR_returnI (vv tmoW) (cellA C H6.length) (by simp [sev, Env.get_cons]; rfl) (fun tt htt => ?_)
  refine ⟨_, H6.length, (hp1'.trans hp34).trans (hp45.trans hp56), rfl, ⟨H5.length, b3, get_prefix a0 hp56,
    get_prefix a1 hp56, ⟨pf, get_prefix a2 hp56, by rw [List.take_of_length_le (by omega)]; exact hpf6⟩,
    ⟨get_prefix a3 hp56, hpnP⟩, ⟨b0, hnI t htl⟩, ⟨oc, b1, ctorsRep_mono (hp34.trans (hp45.trans hp56)) hcr⟩, by
      simpa [optNatW] using b2, fun t' ht' => by simp at ht'; omega⟩, rfl, rfl, sr_of_eq htt.sr rfl rfl rfl rfl⟩

end

/-! ## `classMajors` -/

def cmjK := ofString "cmj_k"
def cmjI := ofString "cmj_i"
def cmjN := ofString "cmj_n"
def cmjM := ofString "cmj_m"
def cmjP := ofString "cmj_p"
def cmjL := ofString "cmj_l"
def cmjF := ofString "cmj_f"
def cmjKp := ofString "cmj_kp"
def cmjIn := ofString "cmj_in"
def cmjLv := ofString "cmj_lv"
def cmjDs := ofString "cmj_ds"
def cmjHd := ofString "cmj_hd"
def cmjDn := ofString "cmj_dn"
def cmjMt := ofString "cmj_mt"
def cmjR := ofString "cmj_r"
def cmjMb := ofString "cmj_mb"
def cmjRs := ofString "cmj_rs"
def fClassMajors := ofString "classMajors"

def cmjParams : List MlS := [cmjK, cmjI, cmjN, cmjM, cmjP, cmjL, cmjF, cmjRs]
def cmjLocals : List MlS := gaaLocals ++ [cmjKp, cmjIn, cmjLv, cmjDs, cmjHd, cmjDn, cmjMt, cmjR, cmjMb]

def cmjBody (C : Ctx) : ProgHOL 64 := prologue cmjLocals
  (.ite (.cmp .lower (vv cmjI) (vv cmjN))
    (.seq (.assign .local cmjKp (.load .one (.op .add [vv cmjK, .op .add [.panop .mul [vv cmjI, .const 8], .const 8]])))
    (.seq (.assign .local cmjIn (.load .one (vv cmjKp)))
    (.seq (.assign .local cmjLv (.load .one (.op .add [vv cmjKp, .const 8])))
    (.seq (.assign .local cmjDs (.load .one (.op .add [vv cmjKp, .const 16])))
    (.seq (.call (some (some (.local, cmjHd), none)) fInternConst [vv cmjIn, vv cmjLv])
    (.seq (.assign .local cmjDn (.load .one (vv cmjDs)))
    (.seq (.call (some (some (.local, cmjMt), none)) ExK.fMka [vv cmjHd, vv cmjDs, .const 0, vv cmjDn])
    (.seq (.call (some (some (.local, cmjR), none)) fTargetMajor [vv cmjM, vv cmjP, vv cmjL, vv cmjF, vv cmjMt, vv cmjRs])
    (.seq (.call (some (some (.local, cmjMb), none)) fTargetMajorPins [vv cmjR, vv cmjP])
    (.seq (.call (some (some (.local, ExS.lY), none)) fClassMajors
        [vv cmjK, .op .add [vv cmjI, .const 1], vv cmjN, vv cmjM, vv cmjP, vv cmjL, vv cmjF, vv cmjRs])
      (prependP C cmjR)))))))))))
    (alloc1 C lW (.const 0) (.return (vv lW))))

/-- The code `classMajors` runs. -/
structure CMJCodes (C : Ctx) : Prop where
  self : C.code.lookup fClassMajors = some (cmjParams.map (fun p => (p, ShapeHOL.one)), cmjBody C, .one)
  tmo : TMOCodes C
  ic : C.code.lookup fInternConst = some ([(lEn, .one), (lEus, .one)], constBody, .one)
  mka : C.code.lookup ExK.fMka = some ([(ExK.pF, .one), (ExK.pP, .one), (ExK.pI, .one), (ExK.pN, .one)], ExK.mkaBody, .one)
  app : C.code.lookup fInternApp = some ([(lEf, .one), (lEa, .one)], internAppBody, .one)
  tmp : TMPCodes C

section
variable {σ : Type}

theorem cmj_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ cmjLocals → (ctxEnv C ++ cmjParams.zip vals).get x = none :=
  Knot.params_none C cmjLocals cmjParams vals (by decide) (by decide)

theorem classMajors_drop (mode : ConLeche.CheckMode) (fe : IFEnv) (p : BlockShape) (pfvs : List EIdx)
    (keys : List ClassKey) (i : Nat) (hi : i < keys.length) :
    classMajors mode fe p pfvs (keys.drop i) = (do
      let hd ← internE (.const keys[i].ind keys[i].lvls)
      let mty ← mkAppN hd keys[i].ds
      let m ← targetMajorOf mode fe p pfvs pfvs mty
      targetMajorPins mode fe p.nP m
      let ms ← classMajors mode fe p pfvs (keys.drop (i + 1))
      pure (m :: ms)) := by
  rw [List.drop_eq_getElem_cons hi, classMajors]

set_option maxHeartbeats 8000000 in
/-- **`classMajors`** from key `i` (a non-member class halts). -/
theorem cmj_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : CMJCodes C)
    (mode : ConLeche.CheckMode) (hs : C.side = false) (hk : KCodes C Comp.kBodies) (hac : Comp.AllCodes mode C)
    (heqS : ∀ (H : List (BitVec 64)) (u v : LIdx) (s : AState) (lu lv : ConLeche.Level),
      denoteL s.store.ls u = some lu → denoteL s.store.ls v = some lv → CachesOK s →
      SpecR (σ := σ) (Pre (ctxH C H) s [(LEq.pLa, Enc.idxW u), (LEq.pLb, Enc.idxW v)]) LLeq.eqvBody s (lvlEq? u v)
        (fun o w s' st => LLeq.PostOB (ctxH C H) o w s' st))
    (p : BlockShape) (pfvs : List EIdx) (keys : List ClassKey)
    (ok om ol pf : Nat) (H0 : List (BitVec 64)) (hK : KeyBlk C H0 ok keys) (hM : PtrsRep C H0 om (MemberRep C H0) p.members)
    (hml : p.members.length < 2 ^ 59) (hpnP : p.nP < 2 ^ 62)
    (hnI : ∀ i (hi : i < p.members.length), p.members[i].nIdx < 2 ^ 63)
    (hlps : EBlk H0 ol (p.lps.map Enc.idxW)) (hlpl : p.lps.length < 2 ^ 59) (hpf : BlkAt H0 pf (pfvs.map Enc.idxW))
    (hkl : keys.length < 2 ^ 59) (lrs : ConLeche.Level) (hSd : denoteL C.St.ls p.resSort = some lrs) :
    ∀ f i (H : List (BitVec 64)) (s : AState), keys.length - i = f → i ≤ keys.length → C.H <+: H → H0 <+: H →
      SpecR (σ := σ) (Pre (ctxH C H) s (cmjParams.zip [cellA C ok, BitVec.ofNat 64 i, BitVec.ofNat 64 keys.length,
        cellA C om, BitVec.ofNat 64 p.nP, cellA C ol, cellA C pf, Enc.idxW p.resSort])) (cmjBody C) s
        (classMajors mode C.fe p pfvs (keys.drop i)) (PostTMs (ctxH C H) pfvs) := by
  obtain ⟨ps, hpl, hpb, hpr⟩ := hK
  intro f
  induction f with
  | zero =>
    intro i H s hf hi hp h0
    have hin : i = keys.length := by omega
    subst hin
    refine specR_prologue (postTMs_locals _ _) (cmj_none _ _) ?_
    have hlw := nd_lt_iff keys.length keys.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, cmjParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_length, classMajors]
    refine specR_alloc1I (ctxOK_H hok H) lW (.const 0) 0 (by decide) (fun _ => rfl) (fun H2 ws hp2 hws => ?_)
    have hg : ((H2 ++ ws).set H2.length (0 : BitVec 64))[H2.length]? = some 0 := List.getElem?_set_self (by simp [hws])
    have hpr' : H2 <+: (H2 ++ ws).set H2.length (0 : BitVec 64) := prefix_set (List.prefix_append _ _) (Nat.le_refl _) _
    exact specR_returnI _ (cellA C H2.length) (by simp [sev, Env.get_cons]; rfl) (fun t ht => ⟨_, H2.length,
      hp2.trans hpr', rfl, ⟨[], rfl, ⟨by simpa using hg, fun i hi => absurd hi (by simp)⟩, fun k hk => absurd hk (by simp)⟩,
      sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro i H s hf hi hp h0
    have hin : i < keys.length := by omega
    refine specR_prologue (postTMs_locals _ _) (cmj_none _ _) ?_
    have hlw := nd_lt_iff i keys.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, cmjParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hin])
      (fun _ => ?_) (fun h => absurd h (by decide))
    rw [classMajors_drop mode C.fe p pfvs keys i hin]
    obtain ⟨okp, hokp, hkr⟩ := hpr i hin
    obtain ⟨hki, hkl', od, hkd, hds⟩ := hkr
    have hpi : (ps.map (cellA C))[i]'(by simp; omega) = cellA C okp := by
      simp only [List.getElem_map]; rw [List.getElem?_eq_some_iff] at hokp; obtain ⟨_, h⟩ := hokp; rw [h]
    have hcell := hpb.2 i (by simp; omega)
    rw [hpi] at hcell
    refine UD.specR_heapLoadI' (C := ctxH C H) cmjKp _ (ok + 1 + i) _ (get_prefix hcell h0) (by decide)
      (by simp +decide [sev, Env.get, cmjParams, ctxEnv]; exact cellA_mulIdx C ok i (by omega)) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) cmjIn (vv cmjKp) okp _ (get_prefix hki h0) (by decide)
      (by simp +decide [sev, Env.get_cons]; rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) cmjLv _ (okp + 1) _ (get_prefix hkl' h0) (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C okp) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) cmjDs _ (okp + 2) _ (get_prefix hkd h0) (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C okp 2) ?_
    have hokH := ctxOK_H hok H
    refine ILP.callE_spec (C := ctxH C H) cmjHd fInternConst [lEn, lEus] [vv cmjIn, vv cmjLv] constBody
      [Enc.idxW keys[i].ind, Enc.idxW keys[i].lvls] (by decide) rfl (by decide) hc.ic
      ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], trivial⟩
      (by exact const_body_spec ra (ctxH C H) hokH s _ _) (fun hd s1 => ?_)
    have hdsH := blkAt_mono hds h0
    refine UD.specR_heapLoadI' (C := ctxH C H) cmjDn (vv cmjDs) od _ hdsH.1 (by decide) (by simp +decide [sev, Env.get_cons]; rfl) ?_
    refine specR_atEntry fun t1 ht1 => ?_
    have hdl := Big.blk_small0 hokH ht1.sr hdsH
    simp only [List.length_map] at hdl
    refine ILP.callE_spec (C := ctxH C H) cmjMt ExK.fMka [ExK.pF, ExK.pP, ExK.pI, ExK.pN]
      [vv cmjHd, vv cmjDs, .const 0, vv cmjDn] ExK.mkaBody
      [Enc.idxW hd, cellA C od, BitVec.ofNat 64 0, BitVec.ofNat 64 keys[i].ds.length] (by decide) rfl (by decide) hc.mka
      ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], rfl,
        by simp +decide [sev, Env.get_cons, List.length_map], trivial⟩
      (by have := ExK.mkAppN_spec (σ := σ) ra (ctxH C H) hokH hc.mka hc.app od keys[i].ds hdsH (by omega) 0 (by omega) hd s1
          simp only [List.drop_zero] at this; exact this)
      (fun mty s2 => ?_)
    have hM' := ptrsRep_mono h0 (fun _ _ h => memberRep_mono h0 h) hM
    refine specR_callNIH (C := ctxH C H) cmjR fTargetMajor tmoParams [vv cmjM, vv cmjP, vv cmjL, vv cmjF, vv cmjMt, vv cmjRs]
      (tmoBody C) [cellA C om, BitVec.ofNat 64 p.nP, cellA C ol, cellA C pf, Enc.idxW mty, Enc.idxW p.resSort] (by decide) rfl
      (by decide) hc.tmo.self
      ⟨by simp +decide [sev, Env.get_cons, Env.get, cmjParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, cmjParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, cmjParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, cmjParams, ctxEnv],
        by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons, Env.get, cmjParams, ctxEnv], trivial⟩
      (PostTM (ctxH C H) pfvs) (fun m w _ H' => ∃ o, w = cellA C o ∧ TMRep C H' o m ∧ m.pfvs = pfvs ∧ m.nfs = [])
      (fun m w s' st ⟨H', o, hp', hw, h1, h2, h3, hsr⟩ => ⟨H', hp', ⟨o, hw, h1, h2, h3⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu tmoParams _ rfl hlk)
        (tmo_spec ra C hok hc.tmo mode heqS p pfvs mty om ol pf H hp hM' hml (by omega) hnI (eblk_mono hlps h0) hlpl
          (blkAt_mono hpf h0) lrs hSd s2))
      (fun m w s3 H3 hp3 ⟨om3, hw, htm, hpv, hnf⟩ => ?_)
    subst hw
    have hp3a : H <+: H3 := hp3
    refine specR_callNIH (C := ctxH C H3) cmjMb fTargetMajorPins tmpParams [vv cmjR, vv cmjP] tmpBody
      [cellA C om3, BitVec.ofNat 64 p.nP] (by decide) rfl (by decide) hc.tmp.self
      ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons, Env.get, cmjParams, ctxEnv], trivial⟩
      (Decl.PostU (ctxH C H3)) (fun _ _ _ _ => True)
      (fun (_ : Unit) (_ : BitVec 64) (_ : AState) (_ : PState σ) ⟨H', hp', hsr⟩ => ⟨H', hp', trivial, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu tmpParams _ rfl hlk)
        (tmp_spec mode ra C hok hs hk hac hc.tmp m om3 p.nP hpnP H3 htm s3))
      (fun _ w s3b H3b hp3b _ => ?_)
    have hp3b' : H3 <+: H3b := hp3b
    have hp3' : H <+: H3b := hp3a.trans hp3b'
    refine specR_callNIH (C := ctxH C H3b) ExS.lY fClassMajors cmjParams
      [vv cmjK, .op .add [vv cmjI, .const 1], vv cmjN, vv cmjM, vv cmjP, vv cmjL, vv cmjF, vv cmjRs] (cmjBody C)
      [cellA C ok, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 keys.length, cellA C om, BitVec.ofNat 64 p.nP, cellA C ol,
        cellA C pf, Enc.idxW p.resSort] (by decide) rfl (by decide) hc.self
      ⟨by simp +decide [sev, Env.get_cons, Env.get, cmjParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, cmjParams, ctxEnv]; exact word_add1_eq i,
        by simp +decide [sev, Env.get_cons, Env.get, cmjParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, cmjParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, cmjParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, cmjParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, cmjParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, cmjParams, ctxEnv],
        trivial⟩
      (PostTMs (ctxH C H3b) pfvs) (fun ms w _ H' => ∃ o, w = cellA C o ∧ TMBlk C H' o pfvs ms)
      (fun ms w s' st ⟨H', o, hp', hw, hb, hsr⟩ => ⟨H', hp', ⟨o, hw, hb⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu cmjParams _ rfl hlk)
        (ih (i + 1) H3b s3b (by omega) (by omega) (hp.trans hp3') (h0.trans hp3')))
      (fun ms w s4 H4 hp4 ⟨o4, hw, hb4⟩ => ?_)
    subst hw
    have hp4' : H3b <+: H4 := hp4
    obtain ⟨qs, hql, hqb, hqr⟩ := hb4
    refine ExPre.prepend_spec C hok (H := H4) cmjR (cellA C om3) o4 (qs.map (cellA C)) (by decide)
      (by simp +decide [Env.get_cons]) (by simp +decide [Env.get_cons]) hqb (by decide)
      (by simp +decide [Env.get_cons, Env.get, cmjParams, ctxEnv]) (by decide) (fun H' o t hp' hb hsr => ?_)
    exact ⟨H', o, (hp3'.trans hp4').trans hp', rfl, ⟨om3 :: qs, by simp [hql], by simp only [List.map_cons]; exact hb, fun k hk => by
      cases k with
      | zero => exact ⟨om3, rfl, tmRep_mono ((hp3b'.trans hp4').trans hp') htm, hpv, hnf⟩
      | succ k =>
        obtain ⟨op, h1, h2, h3, h4⟩ := hqr k (by simpa using hk)
        exact ⟨op, by simpa using h1, tmRep_mono hp' h2, h3, h4⟩⟩, hsr⟩

end

/-! ## `checkBlockClasses` -/

def cbcM := ofString "cbc_m"
def cbcNp := ofString "cbc_np"
def cbcRs := ofString "cbc_rs"
def cbcL := ofString "cbc_l"
def cbcPp := ofString "cbc_pp"
def cbcRd := ofString "cbc_rd"
def cbcSs := ofString "cbc_ss"
def cbcSn := ofString "cbc_sn"
def cbcKs := ofString "cbc_ks"
def cbcKn := ofString "cbc_kn"
def cbcKs2 := ofString "cbc_ks2"
def cbcKn2 := ofString "cbc_kn2"
def cbcMs := ofString "cbc_ms"
def cbcMn := ofString "cbc_mn"
def cbcK := ofString "cbc_k"
def cbcU := ofString "cbc_u"
def cbcW := ofString "cbc_w"
def cbcSo := ofString "cbc_so"
def fCheckBlockClasses := ofString "checkBlockClasses"

def cbcParams : List MlS := [cbcM, cbcNp, cbcRs, cbcL, cbcPp, cbcSo]
def cbcLocals : List MlS := [cbcRd, cbcSs, cbcSn, cbcKs, cbcKn, cbcKs2, cbcKn2, cbcMs, cbcMn, cbcK, cbcU, cbcW]

def cbcBody (C : Ctx) : ProgHOL 64 := prologue cbcLocals
  (.seq (.call (some (some (.local, cbcRd), none)) fClassRead [vv cbcM, vv cbcNp, vv cbcNp, vv cbcRs])
  (.seq (.assign .local cbcSs (.load .one (vv cbcRd)))
  (.seq (.assign .local cbcSn (.load .one (vv cbcSs)))
  (.seq (.call (some (some (.local, cbcKs), none)) fSlotKeys [vv cbcSs, .const 0, vv cbcSn])
  (.seq (.assign .local cbcKn (.load .one (vv cbcKs)))
  (.seq (.call (some (some (.local, cbcKs2), none)) fKeysOf [vv cbcKs, .const 0, vv cbcKn, vv cbcPp, vv cbcNp])
  (.seq (.assign .local cbcKn2 (.load .one (vv cbcKs2)))
  (.seq (.call (some (some (.local, cbcMs), none)) fClassMajors [vv cbcKs2, .const 0, vv cbcKn2, vv cbcM, vv cbcNp, vv cbcL, vv cbcPp, vv cbcSo])
  (.seq (.assign .local cbcMn (.load .one (vv cbcMs)))
  (.seq (.assign .local cbcK (.load .one (vv cbcM)))
  (.seq (.call (some (some (.local, cbcU), none)) fOnePerMember [vv cbcMs, vv cbcMn, .const 0, vv cbcK])
  (.ite (.cmp .equal (vv cbcU) (.const 0)) Decl.rejectP
  (alloc2 C cbcW (vv cbcRd) (vv cbcMs) (.return (vv cbcW)))))))))))))))

/-- The code `checkBlockClasses` runs. -/
structure CBCCodes (C : Ctx) : Prop where
  self : C.code.lookup fCheckBlockClasses = some (cbcParams.map (fun p => (p, ShapeHOL.one)), cbcBody C, .one)
  crd : CRDCodes C
  crdc : C.code.lookup fClassRead = some (crdParams.map (fun p => (p, ShapeHOL.one)), crdBody C, .one)
  cls : C.code.lookup fSlotKeys = some (clsParams.map (fun p => (p, ShapeHOL.one)), clsBody C, .one)
  cko : CKOCodes C
  ckm : C.code.lookup fKeysOf = some (ckmParams.map (fun p => (p, ShapeHOL.one)), ckmBody C, .one)
  cmj : CMJCodes C
  cnt : C.code.lookup fCountMember = some (cntParams.map (fun p => (p, ShapeHOL.one)), cntBody, .one)
  unq : C.code.lookup fOnePerMember = some (unqParams.map (fun p => (p, ShapeHOL.one)), unqBody, .one)

section
variable {σ : Type}

theorem cbc_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ cbcLocals → (ctxEnv C ++ cbcParams.zip vals).get x = none :=
  Knot.params_none C cbcLocals cbcParams vals (by decide) (by decide)

/-- The class pass's answer: `[classRead record, majors block]`. -/
def PostCBC (C : Ctx) (pfvs : List EIdx) (r : ClassRead × List TargetMajor) (w : BitVec 64) (s' : AState)
    (st : PState σ) : Prop :=
  ∃ H' o ord oms, C.H <+: H' ∧ w = cellA C o ∧ H'[o]? = some (cellA C ord) ∧ ClassReadRep C H' ord r.1 ∧
    H'[o + 1]? = some (cellA C oms) ∧ TMBlk C H' oms pfvs r.2 ∧ SR (ctxH C H') s' st

theorem postCBC_locals (C : Ctx) (pfvs : List EIdx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostCBC (σ := σ) C pfvs a w s' st → PostCBC C pfvs a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', o, ord, oms, hp, hw, h1, h2, h3, h4, hs⟩ =>
    ⟨H', o, ord, oms, hp, hw, h1, h2, h3, h4, sr_of_eq hs rfl rfl rfl rfl⟩

end

section
variable {σ : Type}

set_option maxHeartbeats 16000000 in
/-- **`checkBlockClasses`** (an off-shape family, an outside class, or a member not of exactly one class halts). -/
theorem cbc_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : CBCCodes C)
    (mode : ConLeche.CheckMode) (hs : C.side = false) (hk : KCodes C Comp.kBodies) (hac : Comp.AllCodes mode C)
    (heqS : ∀ (H : List (BitVec 64)) (u v : LIdx) (s : AState) (lu lv : ConLeche.Level),
      denoteL s.store.ls u = some lu → denoteL s.store.ls v = some lv → CachesOK s →
      SpecR (σ := σ) (Pre (ctxH C H) s [(LEq.pLa, Enc.idxW u), (LEq.pLb, Enc.idxW v)]) LLeq.eqvBody s (lvlEq? u v)
        (fun o w s' st => LLeq.PostOB (ctxH C H) o w s' st))
    (p : BlockShape) (pfvs : List EIdx) (om orr ol pp : Nat) (H : List (BitVec 64))
    (hp : C.H <+: H) (hM : PtrsRep C H om (MemberRep C H) p.members) (hR : PtrsRep C H orr (RecRep C H) p.recs)
    (hml : p.members.length < 2 ^ 59) (hpnP : p.nP < 2 ^ 56) (hrl : p.recs.length < 2 ^ 59)
    (hmI : ∀ i (hi : i < p.recs.length), p.recs[i].mI < 2 ^ 56) (hrP : ∀ i (hi : i < p.recs.length), p.recs[i].rP < 2 ^ 61)
    (hnI : ∀ i (hi : i < p.members.length), p.members[i].nIdx < 2 ^ 63)
    (hlps : EBlk H ol (p.lps.map Enc.idxW)) (hlpl : p.lps.length < 2 ^ 59) (hpf : BlkAt H pp (pfvs.map Enc.idxW))
    (lrs : ConLeche.Level) (hSd : denoteL C.St.ls p.resSort = some lrs) (s : AState) :
    SpecR (σ := σ) (Pre (ctxH C H) s (cbcParams.zip [cellA C om, BitVec.ofNat 64 p.nP, cellA C orr, cellA C ol, cellA C pp,
      Enc.idxW p.resSort]))
      (cbcBody C) s (checkBlockClasses mode C.fe p pfvs) (PostCBC (ctxH C H) pfvs) := by
  refine specR_prologue (postCBC_locals _ _) (cbc_none _ _) ?_
  unfold checkBlockClasses
  refine specR_callNIH (C := ctxH C H) cbcRd fClassRead crdParams [vv cbcM, vv cbcNp, vv cbcNp, vv cbcRs] (crdBody C)
    [cellA C om, BitVec.ofNat 64 p.nP, BitVec.ofNat 64 p.nP, cellA C orr] (by decide) rfl (by decide) hc.crdc
    ⟨by simp +decide [sev, Env.get, cbcParams, ctxEnv], by simp +decide [sev, Env.get, cbcParams, ctxEnv],
      by simp +decide [sev, Env.get, cbcParams, ctxEnv], by simp +decide [sev, Env.get, cbcParams, ctxEnv], trivial⟩
    (PostCR (ctxH C H)) (fun o w _ H' => ∃ rd ob, o = some rd ∧ w = cellA C ob ∧ ClassReadRep C H' ob rd)
    (fun o w s' st ⟨H', hp', hsr, h⟩ => ⟨H', hp', h, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu crdParams _ rfl hlk)
      (crd_spec ra C hok hc.crd p p.nP p.recs om orr H hp hM hR hml (by omega) hpnP hrl hmI hrP s))
    (fun o w s1 H1 hp1 ⟨rd, ord, ho, hw, hrd⟩ => ?_)
  subst ho; subst hw
  simp only
  have hp1' : H <+: H1 := hp1
  obtain ⟨os, orc, hos, hS, horc, hrc⟩ := id hrd
  refine UD.specR_heapLoadI' (C := ctxH C H1) cbcSs (vv cbcRd) ord _ hos (by decide) (by simp [sev, Env.get_cons]; rfl) ?_
  obtain ⟨ps, hpl, hpb, hpr⟩ := id hS
  refine UD.specR_heapLoadI' (C := ctxH C H1) cbcSn (vv cbcSs) os _ hpb.1 (by decide) (by simp [sev, Env.get_cons]; rfl) ?_
  refine specR_atEntry fun t1 ht1 => ?_
  have hsl := Big.blk_small0 (ctxOK_H hok H1) ht1.sr hpb
  simp only [List.length_map] at hsl
  rw [classes_eq]
  refine specR_pureBind (slotKeys (rd.slots.drop 0)) ?_
  refine specR_callNIH (C := ctxH C H1) cbcKs fSlotKeys clsParams [vv cbcSs, .const 0, vv cbcSn] (clsBody C)
    [cellA C os, BitVec.ofNat 64 0, BitVec.ofNat 64 rd.slots.length] (by decide) rfl (by decide) hc.cls
    ⟨by simp +decide [sev, Env.get_cons], rfl, by simp +decide [sev, Env.get_cons, List.length_map, hpl], trivial⟩
    (fun a w s' st => (pure (slotKeys (rd.slots.drop 0)) : AM (List ClassKey)) s1 = .ok (a, s') ∧
      PostKeys (ctxH C H1) a w s' st)
    (fun a w s' H' => (pure (slotKeys (rd.slots.drop 0)) : AM (List ClassKey)) s1 = .ok (a, s') ∧
      ∃ o, w = cellA C o ∧ KeyBlk C H' o a)
    (fun a w s' st ⟨hrun, H', o, hp', hw, hb, hsr⟩ => ⟨H', hp', ⟨hrun, o, hw, hb⟩, hsr⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu clsParams _ rfl hlk)
      (cls_spec C hok hc.cls rd.slots os H1 hS (by omega) _ 0 H1 s1 rfl (by omega) (List.prefix_refl _))))
    (fun ks w s2 H2 hp2 ⟨hrun, oks, hw, hks⟩ => ?_)
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨hra, hs2⟩ := hrun
  subst hw; subst hs2; subst hra
  simp only [List.drop_zero] at hks ⊢
  have hp2' : H1 <+: H2 := hp2
  obtain ⟨qs, hql, hqb, hqr⟩ := id hks
  refine UD.specR_heapLoadI' (C := ctxH C H2) cbcKn (vv cbcKs) oks _ hqb.1 (by decide) (by simp [sev, Env.get_cons]; rfl) ?_
  refine specR_atEntry fun t2 ht2 => ?_
  have hkl := Big.blk_small0 (ctxOK_H hok H2) ht2.sr hqb
  simp only [List.length_map] at hkl
  refine specR_congr (m' := ((slotKeys rd.slots).drop 0).mapM (classKeyOf p.nP pfvs) >>= fun keys => _)
    (by rw [List.drop_zero]) ?_
  have hpH2 : H <+: H2 := hp1'.trans hp2'
  refine specR_callNIH (C := ctxH C H2) cbcKs2 fKeysOf ckmParams [vv cbcKs, .const 0, vv cbcKn, vv cbcPp, vv cbcNp]
    (ckmBody C) [cellA C oks, BitVec.ofNat 64 0, BitVec.ofNat 64 (slotKeys rd.slots).length, cellA C pp,
      BitVec.ofNat 64 p.nP] (by decide) rfl (by decide) hc.ckm
    ⟨by simp +decide [sev, Env.get_cons], rfl, by simp +decide [sev, Env.get_cons, List.length_map, hql],
      by simp +decide [sev, Env.get_cons, Env.get, cbcParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, cbcParams, ctxEnv],
      trivial⟩
    (PostKeys (ctxH C H2)) (fun r w _ H' => ∃ o, w = cellA C o ∧ KeyBlk C H' o r)
    (fun r w s' st ⟨H', o, hp', hw, hb, hsr⟩ => ⟨H', hp', ⟨o, hw, hb⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ckmParams _ rfl hlk)
      (ckm_spec ra C hok hc.cko hc.ckm p.nP (by omega) pfvs (slotKeys rd.slots) oks pp H2 hks (blkAt_mono hpf hpH2)
        (by omega) _ 0 H2 s1 rfl (by omega) (hp.trans hpH2) (List.prefix_refl _)))
    (fun keys w s3 H3 hp3 ⟨oky, hw, hky⟩ => ?_)
  subst hw
  have hp3' : H2 <+: H3 := hp3
  obtain ⟨qs2, hql2, hqb2, -⟩ := id hky
  refine UD.specR_heapLoadI' (C := ctxH C H3) cbcKn2 (vv cbcKs2) oky _ hqb2.1 (by decide) (by simp [sev, Env.get_cons]; rfl) ?_
  refine specR_atEntry fun t3 ht3 => ?_
  have hkl2 := Big.blk_small0 (ctxOK_H hok H3) ht3.sr hqb2
  simp only [List.length_map] at hkl2
  have hpH3 : H <+: H3 := hpH2.trans hp3'
  refine specR_congr (m' := classMajors mode C.fe p pfvs (keys.drop 0) >>= fun ms => _) (by rw [List.drop_zero]) ?_
  refine specR_callNIH (C := ctxH C H3) cbcMs fClassMajors cmjParams
    [vv cbcKs2, .const 0, vv cbcKn2, vv cbcM, vv cbcNp, vv cbcL, vv cbcPp, vv cbcSo] (cmjBody C)
    [cellA C oky, BitVec.ofNat 64 0, BitVec.ofNat 64 keys.length, cellA C om, BitVec.ofNat 64 p.nP, cellA C ol, cellA C pp,
      Enc.idxW p.resSort]
    (by decide) rfl (by decide) hc.cmj.self
    ⟨by simp +decide [sev, Env.get_cons], rfl, by simp +decide [sev, Env.get_cons, List.length_map, hql2],
      by simp +decide [sev, Env.get_cons, Env.get, cbcParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, cbcParams, ctxEnv],
      by simp +decide [sev, Env.get_cons, Env.get, cbcParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, cbcParams, ctxEnv],
      by simp +decide [sev, Env.get_cons, Env.get, cbcParams, ctxEnv], trivial⟩
    (PostTMs (ctxH C H3) pfvs) (fun ms w _ H' => ∃ o, w = cellA C o ∧ TMBlk C H' o pfvs ms)
    (fun ms w s' st ⟨H', o, hp', hw, hb, hsr⟩ => ⟨H', hp', ⟨o, hw, hb⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu cmjParams _ rfl hlk)
      (cmj_spec ra C hok hc.cmj mode hs hk hac heqS p pfvs keys oky om ol pp H3 hky (ptrsRep_mono hpH3 (fun _ _ h => memberRep_mono hpH3 h) hM)
        hml (by omega) hnI (eblk_mono hlps hpH3) hlpl (blkAt_mono hpf hpH3) (by omega) lrs hSd _ 0 H3 s3 rfl (by omega)
        (hp.trans hpH3) (List.prefix_refl _)))
    (fun ms w s4 H4 hp4 ⟨oms, hw, hms⟩ => ?_)
  subst hw
  have hp4' : H3 <+: H4 := hp4
  obtain ⟨qs3, hql3, hqb3, -⟩ := id hms
  refine UD.specR_heapLoadI' (C := ctxH C H4) cbcMn (vv cbcMs) oms _ hqb3.1 (by decide) (by simp [sev, Env.get_cons]; rfl) ?_
  have hM4 := ptrsRep_mono (hpH3.trans hp4') (fun _ _ h => memberRep_mono (hpH3.trans hp4') h) hM
  refine UD.specR_heapLoadI' (C := ctxH C H4) cbcK (vv cbcM) om _ hM4.1 (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, cbcParams, ctxEnv]; rfl) ?_
  refine specR_atEntry fun t4 ht4 => ?_
  have hml4 := Big.blk_small0 (ctxOK_H hok H4) ht4.sr hqb3
  simp only [List.length_map] at hml4
  refine specR_pureBind (((List.range p.k).drop 0).all (fun t => (ms.filter (·.member == some t)).length == 1)) ?_
  refine specR_callNIH (C := ctxH C H4) cbcU fOnePerMember unqParams [vv cbcMs, vv cbcMn, .const 0, vv cbcK] unqBody
    [cellA C oms, BitVec.ofNat 64 ms.length, BitVec.ofNat 64 0, BitVec.ofNat 64 p.k] (by decide) rfl (by decide) hc.unq
    ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons, List.length_map, hql3], rfl,
      by simp +decide [sev, Env.get_cons, BlockShape.k], trivial⟩
    (fun a w s' st => (pure (((List.range p.k).drop 0).all (fun t => (ms.filter (·.member == some t)).length == 1)) :
      AM Bool) s4 = .ok (a, s') ∧ PostB (ctxH C H4) a w s' st)
    (fun a w s' _ => (pure (((List.range p.k).drop 0).all (fun t => (ms.filter (·.member == some t)).length == 1)) :
      AM Bool) s4 = .ok (a, s') ∧ w = boolW a)
    (fun a w s' st ⟨hrun, H', hp', hw, hsr⟩ => ⟨H', hp', ⟨hrun, hw⟩, hsr⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu unqParams _ rfl hlk)
      (unq_spec C hok hc.unq hc.cnt pfvs ms oms p.k (by simp [BlockShape.k]; omega) (by omega) _ 0 H4 s4 rfl (by omega) hms)))
    (fun b w s5 H5 hp5 ⟨hrun, hw⟩ => ?_)
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨hrb, hs5⟩ := hrun
  subst hw; subst hs5; subst hrb
  try simp only [List.drop_zero]
  have hp5' : H4 <+: H5 := hp5
  refine specR_failIteF (c := (List.range p.k).all (fun t => (ms.filter (·.member == some t)).length == 1)) _ _
    (by simp +decide [sev, Env.get_cons]; exact eqz_b _) (boolW_not_eq _) (boolW_not_ne _) (fun _ => ?_)
  refine specR_alloc2I (ctxOK_H hok H5) cbcW (vv cbcRd) (vv cbcMs) (cellA C ord) (cellA C oms) (by decide)
    (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => by simp +decide [sev, Env.get_cons])
    (fun H6 ws hp6 hws => ?_)
  obtain ⟨g0, g1⟩ := img2_get H6 ws (cellA C ord) (cellA C oms) hws
  have h6 := img2_prefix H6 ws (cellA C ord) (cellA C oms) hws
  have hp56 : H5 <+: _ := (hp6 : H5 <+: H6).trans h6
  refine specR_returnI (vv cbcW) (cellA C H6.length) (by simp [sev, Env.get_cons]; rfl) (fun t ht => ?_)
  have hp16 : H1 <+: _ := ((hp2'.trans hp3').trans hp4').trans (hp5'.trans hp56)
  exact ⟨_, H6.length, ord, oms, (hp1'.trans hp16), rfl, g0,
    ⟨os, orc, get_prefix hos hp16, slotBlk_mono hp16 hS, get_prefix horc hp16, blkAt_mono hrc hp16⟩, g1,
    tmBlk_mono (hp5'.trans hp56) hms, sr_of_eq ht.sr rfl rfl rfl rfl⟩

end

end ConPanqueque.T.Ind
