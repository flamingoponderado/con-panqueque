import ConPanqueque.T.Ind.TargetMajor
import ConPanqueque.T.Ind.RuleReads
import ConPanqueque.T.Ind.RecTarget
import ConRon.Arena.Inductives.Positivity

/-!
# A stored constructor's entry as a constructor of a container (`nestCtorEntry`)

`nce(c, n)`: the constant named `n` looked up; a constructor record whose type, past its `nPc + nF`
binders (`stripPis`), is headed by the constant `c` answers a fresh record `[cv, nPc, nF]`, its constant
`[name, lps, type]` copied into the value heap (the level-parameter block copied out of the environment heap);
anything else answers `0`.  The twin: `nestContainer`'s per-name step, `fe.find? n` then `nestCtorEntry c`.
A building block of `nestContainer` (nested blocks, GENERAL.md §17 step 2); not yet called.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

/-- The twin's step: the constant named `n`, as a constructor of `c`. -/
def nestEntryOf (fe : IFEnv) (c n : NIdx) : AM (Option (IConstantVal × Nat × Nat)) :=
  match fe.find? n with
  | some ci => nestCtorEntry c ci
  | none => pure none

def nceC := ofString "nce_c"
def nceN := ofString "nce_n"
def nceW := ofString "nce_w"
def nceQ := ofString "nce_q"
def nceT := ofString "nce_t"
def nceP := ofString "nce_p"
def nceF := ofString "nce_f"
def nceTy := ofString "nce_ty"
def nceR := ofString "nce_r"
def nceL := ofString "nce_l"
def nceB := ofString "nce_b"
def nceHd := ofString "nce_hd"
def nceNm := ofString "nce_nm"
def nceLw := ofString "nce_lw"
def nceLb := ofString "nce_lb"
def nceNn := ofString "nce_nn"
def nceCv := ofString "nce_cv"
def nceX := ofString "nce_x"
def fNce := ofString "nestCtorEntry"

def nceParams : List MlS := [nceC, nceN]
def nceLocals : List MlS := [lFl, lDh, lDt, lDg, lDi, lRp, lRn, nceW, nceQ, nceT, nceP, nceF, nceTy, nceR, nceL, nceB,
  nceHd, nceNm, nceLw, nceLb, nceNn, nceCv, nceX, lCn, lSrc, lDst, lCi, lCz]

/-- The hit: the constant copied, the record. -/
def nceHit (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local nceLw (.load .one (.op .add [vv nceQ, .const 16])))
  (envBlkCopyP C nceLb nceLw
  (.seq (.assign .local nceNn (.load .one (.op .add [vv nceQ, .const 8])))
  (alloc3 C nceCv (vv nceNn) (vv nceLb) (vv nceTy)
  (alloc3 C nceX (vv nceCv) (vv nceP) (vv nceF) (.return (vv nceX))))))

def nceCtor (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local nceP (.load .one (.op .add [vv nceQ, .const 32])))
  (.seq (.assign .local nceF (.load .one (.op .add [vv nceQ, .const 40])))
  (.seq (.assign .local nceTy (.load .one (.op .add [vv nceQ, .const 24])))
  (.seq (.call (some (some (.local, nceR), none)) fStripPis [.op .add [vv nceP, vv nceF], vv nceTy])
  (.ite (.cmp .equal (vv nceR) (.const 0)) (.return (.const 0))
  (.seq (.assign .local nceL (.load .one (vv nceR)))
  (.seq (.assign .local nceB (.load .one (.op .add [vv nceR, .shift .lsl (vv nceL) (.const 3)])))
  (.seq (.call (some (some (.local, nceHd), none)) fGetAppFn [.const (BitVec.ofNat 64 coreWalkFuel), vv nceB])
  (.ite (tagIsE nceHd 3)
    (.seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv nceHd)) (.seq eViewP
    (.seq (.assign .local nceNm (.load .one (vv lRp)))
    (.ite (.cmp .equal (vv nceNm) (vv nceC)) (nceHit C) (.return (.const 0)))))))
    (.return (.const 0))))))))))

def nceBody (C : Ctx) : ProgHOL 64 := prologue nceLocals
  (envFindP C nceW (vv nceN)
    (.ite (.cmp .equal (vv nceW) (.const 0)) (.return (.const 0))
    (.seq (.assign .local nceQ (.op .sub [vv nceW, .const 1]))
    (.seq (.assign .local nceT (.load .one (vv nceQ)))
    (.ite (.cmp .equal (vv nceT) (.const 4)) (nceCtor C) (.return (.const 0)))))))

/-- The code `nestCtorEntry` runs. -/
structure NCECodes (C : Ctx) : Prop where
  self : C.code.lookup fNce = some (nceParams.map (fun p => (p, ShapeHOL.one)), nceBody C, .one)
  mg : C.code.lookup fMemoGet = some ([(pG, .one), (pLen, .one)], memoGetBody, .one)
  mp : C.code.lookup fMemoProbe = some ([(pG, .one), (pLen, .one)], memoProbeBody, .one)
  sp : C.code.lookup fStripPis = some ([(pFu, .one), (pH, .one)], stripBody C fStripPis 6, .one)
  gf : C.code.lookup fGetAppFn = some ([(pFu, .one), (pH, .one)], getAppFnBody, .one)

section
variable {σ : Type}

theorem nce_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ nceLocals → (ctxEnv C ++ nceParams.zip vals).get x = none :=
  Knot.params_none C nceLocals nceParams vals (by decide) (by decide)

/-- The entry: `0` at `none`, else a fresh record `[cv, nPc, nF]` with its constant in the value heap. -/
def PostNE (C : Ctx) (o : Option (IConstantVal × Nat × Nat)) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H', C.H <+: H' ∧ SR (ctxH C H') s' st ∧ (o = none → w = 0) ∧
    ∀ cv np nf, o = some (cv, np, nf) → ∃ r ocv, w = cellA C r ∧ H'[r]? = some (cellA C ocv) ∧
      CVRep C H' ocv cv ∧ NatE H' (r + 1) np ∧ NatE H' (r + 2) nf

theorem postNE_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostNE (σ := σ) C a w s' st → PostNE C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', hp, hs, h1, h2⟩ => ⟨H', hp, sr_of_eq hs rfl rfl rfl rfl, h1, h2⟩

/-- **`nestCtorEntry`** of the constant named `n`, as a constructor of `c`. -/
theorem nce_spec (C : Ctx) (hok : CtxOK C) (hc : NCECodes C) (c n : NIdx) (H : List (BitVec 64)) (s : AState) :
    SpecR (σ := σ) (Pre (ctxH C H) s (nceParams.zip [Enc.idxW c, Enc.idxW n])) (nceBody C) s
      (nestEntryOf C.fe c n) (PostNE (ctxH C H)) := by
  refine specR_prologue (postNE_locals _) (nce_none _ _) ?_
  unfold nestEntryOf
  have hokH := ctxOK_H hok H
  have ret0 : ∀ (Γ : Env) (H2 : List (BitVec 64)) (s2 : AState), H <+: H2 →
      SpecR (σ := σ) (Inv (ctxH C H2) s2 Γ [] (ctxLocals ++ nceLocals)) (.return (.const 0)) s2
        (pure (none : Option (IConstantVal × Nat × Nat))) (PostNE (ctxH C H)) :=
    fun Γ H2 s2 h2 => specR_returnI _ 0 rfl (fun t ht => ⟨H2, h2, sr_of_eq ht.sr rfl rfl rfl rfl, fun _ => rfl,
      fun _ _ _ h => by cases h⟩)
  refine specR_envFindI hokH hc.mg hc.mp nceW (vv nceN) n (by decide)
    (by simp +decide [sev, Env.get, nceParams, ctxEnv]) (by simp +decide [Env.get, ctxEnv]) ?_
  have hrel := find_rel hokH n
  revert hrel
  show (match C.fe.find? n with
    | none => C.envM[n]? = none
    | some ci => ∃ o, C.envM[n]? = some (ecell C o) ∧ CIE C.EB C.EH o ci) → _
  rcases hfind : C.fe.find? n with _ | ci
  · intro hrel; simp only at hrel
    rw [show (ctxH C H).envM = C.envM from rfl, hrel]
    exact specR_ifI _ 1 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ret0 _ H s (List.prefix_refl _)) (fun h => absurd h (by decide))
  intro ⟨o, hm, hci⟩
  rw [show (ctxH C H).envM = C.envM from rfl, hm]
  refine specR_atEntry fun t ht => ?_
  have hoE : o < C.EN := Nat.lt_of_lt_of_le (cie_lt hci) ht.sr.env.1.len
  refine specR_ifI _ 0 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact ecell_succ_ne hok hoE)
    (fun h => absurd rfl h) (fun _ => ?_)
  refine specR_assignI nceQ _ (ecell C o) (by decide) (by simp [sev, optWG]; exact ecell_succ_sub C o) ?_
  refine specR_envLoadI (C := ctxH C H) nceT (vv nceQ) o _ (by decide) (by simp; rfl) (UD.cie_tag hci) ?_
  cases ci
  case ctorInfo cv np nf ind =>
    obtain ⟨⟨hnm, ⟨lw, hlw, hlE⟩, hty⟩, -, ⟨hnpW, hnpB⟩, ⟨hnfW, hnfB⟩, -⟩ := hci
    dsimp only
    refine specR_ifI _ 1 (by simp +decide [sev, UD.ciTag, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    unfold nceCtor
    refine specR_envLoadI (C := ctxH C H) nceP _ (o + 4) _ (by decide)
      (by simp +decide [sev, Env.get_cons]; exact ecell_addk C o 4) hnpW ?_
    refine specR_envLoadI (C := ctxH C H) nceF _ (o + 5) _ (by decide)
      (by simp +decide [sev, Env.get_cons]; exact ecell_addk C o 5) hnfW ?_
    refine specR_envLoadI (C := ctxH C H) nceTy _ (o + 3) _ (by decide)
      (by simp +decide [sev, Env.get_cons]; exact ecell_addk C o 3) (by show C.EH[o + 3]? = _; simpa [Nat.add_assoc] using hty) ?_
    simp only [nestCtorEntry]
    refine specR_callNIH (C := ctxH C H) nceR fStripPis [pFu, pH] [.op .add [vv nceP, vv nceF], vv nceTy]
      (stripBody C fStripPis 6) [BitVec.ofNat 64 (np + nf), Enc.idxW cv.type] (by decide) rfl
      (by simp +decide [ctxLocals, nceLocals]) hc.sp
      ⟨by simp +decide [sev, Env.get_cons, BitVec.ofNat_add_ofNat], by simp +decide [sev, Env.get_cons]; rfl, trivial⟩
      (PostSP (ctxH C H)) (fun o w s' H' => (o = none → w = 0) ∧
        ∀ tys b, o = some (tys, b) → ∃ ob', w = cellA C ob' ∧ BlkAt H' ob' (tys.map Enc.idxW ++ [Enc.idxW b]))
      (fun o w s' st ⟨H', hp', hs', h1, h2⟩ => ⟨H', hp', ⟨h1, h2⟩, hs'⟩)
      (fun u hu _ hlk => fun w hw => by
        subst hw; exact stripPis_spec C hok hc.sp (np + nf) (by omega) H s _ _ (pre_of_lookups hu [pFu, pH] _ rfl hlk))
      (fun or w s1 H1 hp1 ⟨hn, hsm⟩ => ?_)
    have hpH : H <+: H1 := hp1
    rcases or with _ | ⟨tys, b⟩
    · have e0 := hn rfl
      subst e0
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ret0 _ H1 s1 hpH) (fun h => absurd h (by decide))
    obtain ⟨ob', rfl, hblk⟩ := hsm tys b rfl
    refine specR_fact (fun t ht' => inv_heapLen ht') (fun hHN => ?_)
    have hol := blkAt_lt hblk
    have hHN' : H1.length ≤ C.HN := hHN
    have hne : cellA C ob' ≠ 0 := cellA_ne0 C hok ob' (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
      (fun h => absurd rfl h) (fun _ => ?_)
    have hl0 : (ctxH C H1).H[ob']? = some (BitVec.ofNat 64 (tys.length + 1)) := by
      show H1[ob']? = _; rw [hblk.1]; simp
    refine UD.specR_heapLoadI' (C := ctxH C H1) nceL (vv nceR) ob' _ hl0 (by simp +decide [ctxLocals, nceLocals])
      (by simp [sev, Env.get_cons]; rfl) ?_
    have hbw : (ctxH C H1).H[ob' + 1 + tys.length]? = some (Enc.idxW b) := by
      show H1[ob' + 1 + tys.length]? = _
      have := hblk.2 tys.length (by simp); simpa using this
    refine UD.specR_heapLoadI' (C := ctxH C H1) nceB _ (ob' + 1 + tys.length) _ hbw
      (by simp +decide [ctxLocals, nceLocals])
      (by
        simp only [sev, sev_vv, Env.get_cons]; simp +decide
        show cellA C ob' + _ = cellA C _
        rw [cellA_shl3]; congr 1; omega) ?_
    refine specR_callNIM nceHd fGetAppFn [pFu, pH] [.const (BitVec.ofNat 64 coreWalkFuel), vv nceB]
      getAppFnBody [BitVec.ofNat 64 coreWalkFuel, Enc.idxW b] (by decide) rfl (by simp +decide [ctxLocals, nceLocals])
      hc.gf ⟨rfl, by simp [sev, Env.get_cons], trivial⟩
      (fun a w s' st => getAppFn coreWalkFuel b s1 = .ok (a, s') ∧ Post (ctxH C H1) s1 a w s' st)
      (fun a w s' st ⟨_, _, hs, hsr⟩ => hs ▸ hsr)
      (fun u hu _ hlk => specR_run (fun t ht => by
        subst ht
        exact getAppFn_spec (ctxH C H1) hc.gf coreWalkFuel b s1 CV.coreWalkFuel_lt t
          ⟨hu, hlk 0 (by decide), hlk 1 (by decide)⟩))
      (fun hh w s' st ⟨hrun2, hw, hs, _⟩ => ?_)
    subst hw
    have hs' : s1 = s' := hs.symm
    subst hs'
    refine Knot.specR_tagIteV nceHd hh 3 (by decide) (by decide) (by simp [Env.get_cons]) (fun htc => ?_)
      (fun htc => ?_)
    swap
    · rw [ite_eq_right (show ¬ (hh.tag == ETag.const) = true by simpa [ETag.const] using htc)]
      exact ret0 _ H1 s1 hpH
    rw [ite_eq_left (show (hh.tag == ETag.const) = true by simp [htc, ETag.const])]
    refine specR_assignI lFl (vv lFle) C.FLe (by simp +decide [ctxLocals, nceLocals])
      (by simp +decide [Env.get_cons, Env.get, nceParams, ctxEnv] <;> rfl) ?_
    refine specR_assignI lDh (vv nceHd) (Enc.idxW hh) (by simp +decide [ctxLocals, nceLocals])
      (by simp +decide [sev, Env.get_cons]) ?_
    refine ConPanqueque.T.Big.specR_viewP hh (by simp) (by simp +decide [Env.get_cons, Env.get, nceParams, ctxEnv] <;> rfl)
      (by simp +decide [Env.get_cons, Env.get, nceParams, ctxEnv] <;> rfl) (by simp +decide [ctxLocals, nceLocals])
      (fun v P' hv htn _ => ?_)
    have h3 : v.tagN = 3 := by rw [htn, htc]; rfl
    obtain ⟨cj, us, rfl⟩ := UD.tagN_const h3
    have hvc : s1.store.viewConst hh = some (cj, us) := ConPanqueque.T.WC.viewConst_of_view (by rw [htc]; rfl) hv
    refine specR_runBind (by rw [ConPanqueque.T.WC.viewConst_run, hvc]) ?_
    dsimp only
    refine specR_loadI' nceNm (vv lRp) P' (P' + BitVec.ofNat 64 0) (Enc.idxW cj) (by simp +decide [ctxLocals, nceLocals])
      (by simp [sev, Env.get_cons]) (by simp)
      (by simpa [encEView, Enc.encConst] using wordsAt_mem0 P' (Enc.idxW cj) [Enc.idxW us] []) ?_
    by_cases hcj : cj = c
    swap
    · have hne' : Enc.idxW cj ≠ Enc.idxW c := fun e => hcj (Enc.idxW_inj e)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, nceParams, ctxEnv,
          Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hne']) (fun h => absurd rfl h) (fun _ => ?_)
      rw [ite_eq_right (by simpa using hcj)]
      exact specR_dropMem (ret0 _ H1 s1 hpH)
    subst hcj
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Env.get, nceParams, ctxEnv,
        Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
    rw [if_pos (by simp)]
    unfold nceHit
    obtain ⟨os, rfl, hos⟩ := hlE
    refine specR_envLoadI (C := ctxH C H1) nceLw _ (o + 2) _ (by simp +decide [ctxLocals, nceLocals])
      (by simp +decide [sev, Env.get_cons]; exact ecell_addk C o 2) (by show C.EH[o + 2]? = _; simpa [Nat.add_assoc] using hlw) ?_
    refine specR_envBlkCopyI hokH nceLb nceLw os (cv.levelParams.map Enc.idxW)
      ⟨by simp +decide [ctxLocals, nceLocals], by simp +decide [ctxLocals, nceLocals],
        by simp +decide [ctxLocals, nceLocals], by simp +decide [ctxLocals, nceLocals],
        by simp +decide [ctxLocals, nceLocals], by simp +decide [ctxLocals, nceLocals]⟩
      (by simp [Env.get_cons]; rfl) hos
      (by simp +decide [Env.get_cons]; exact nce_none _ _ lCz (by decide)) (by decide) (by decide)
      (fun H4 o4 hp4 hl4 hb4 => ?_)
    have hp4' : H1 <+: H4 := hp4
    refine specR_envLoadI (C := ctxH C H4) nceNn _ (o + 1) _ (by simp +decide [ctxLocals, nceLocals])
      (by simp +decide [sev, Env.get_cons]; exact ecell_addk C o 1) hnm ?_
    refine specR_alloc3I (ctxOK_H hok H4) nceCv (vv nceNn) (vv nceLb) (vv nceTy) (Enc.idxW cv.name) (cellA C o4)
      (Enc.idxW cv.type) (by simp +decide [ctxLocals, nceLocals]) (fun _ => by simp +decide [sev, Env.get_cons]; rfl)
      (fun _ => by simp +decide [sev, Env.get_cons]; rfl) (fun _ => by simp +decide [sev, Env.get_cons]; rfl)
      (fun H5 ws5 hp5 hws5 => ?_)
    obtain ⟨g0, g1, g2⟩ := img3_get H5 ws5 (Enc.idxW cv.name) (cellA C o4) (Enc.idxW cv.type) hws5
    have hp5' := (hp5 : H4 <+: H5).trans (img3_prefix H5 ws5 (Enc.idxW cv.name) (cellA C o4) (Enc.idxW cv.type) hws5)
    refine specR_alloc3I (ctxOK_H hok _) nceX (vv nceCv) (vv nceP) (vv nceF) (cellA C H5.length)
      (BitVec.ofNat 64 np) (BitVec.ofNat 64 nf) (by simp +decide [ctxLocals, nceLocals])
      (fun _ => by simp +decide [sev, Env.get_cons]; rfl) (fun _ => by simp +decide [sev, Env.get_cons])
      (fun _ => by simp +decide [sev, Env.get_cons]) (fun H6 ws6 hp6 hws6 => ?_)
    obtain ⟨k0, k1, k2⟩ := img3_get H6 ws6 (cellA C H5.length) (BitVec.ofNat 64 np) (BitVec.ofNat 64 nf) hws6
    have hp6' := (hp6 : _ <+: H6).trans
      (img3_prefix H6 ws6 (cellA C H5.length) (BitVec.ofNat 64 np) (BitVec.ofNat 64 nf) hws6)
    refine specR_returnI (vv nceX) (cellA C H6.length) (by simp [sev, Env.get_cons]; rfl) (fun tt htt => ?_)
    refine ⟨_, hpH.trans (hp4'.trans (hp5'.trans hp6')), sr_of_eq htt.sr rfl rfl rfl rfl, fun h => absurd h (by simp),
      fun cv' np' nf' he => ?_⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    refine ⟨H6.length, H5.length, rfl, k0, ⟨get_prefix g0 hp6', ⟨cellA C o4, get_prefix g1 hp6', o4, rfl,
      blkAt_mono hb4 (hp5'.trans hp6')⟩, get_prefix g2 hp6'⟩, ⟨k1, hnpB⟩, ⟨k2, hnfB⟩⟩
  all_goals
    dsimp only
    refine specR_ifI _ 0 (by simp +decide [sev, UD.ciTag, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun h => absurd rfl h) (fun _ => ?_)
    exact ret0 _ H s (List.prefix_refl _)

end

/-! ## Prepending a pair to a pair block -/

/-- A pair block: `[n, w₀, …, w₂ₙ₋₁]` (the count word counts pairs). -/
def PairBlk (H : List (BitVec 64)) (o n : Nat) (ws : List (BitVec 64)) : Prop :=
  H[o]? = some (BitVec.ofNat 64 n) ∧ ws.length = 2 * n ∧ ∀ j (hj : j < ws.length), H[o + 1 + j]? = some ws[j]

theorem pairBlk_mono {H H' : List (BitVec 64)} {o n : Nat} {ws : List (BitVec 64)} (h : PairBlk H o n ws)
    (hp : H <+: H') : PairBlk H' o n ws :=
  ⟨get_prefix h.1 hp, h.2.1, fun j hj => get_prefix (h.2.2 j hj) hp⟩

/-- `lW := [lCn + 1, a, b, …]`, the pair block at `ExS.lY` with the pair `(a, b)` in front. -/
def prepend2P (C : Ctx) (a b : MlS) : ProgHOL 64 :=
  .seq (.assign .local lCn (.load .one (vv ExS.lY)))
  (allocP C lW (.shift .lsl (.op .add [.op .add [vv lCn, vv lCn], .const 3]) (.const 3))
  (.seq (.store (vv lW) (.op .add [vv lCn, .const 1]))
  (.seq (.store (.op .add [vv lW, .const 8]) (vv a))
  (.seq (.store (.op .add [vv lW, .const 16]) (vv b))
  (.seq (.assign .local lCn (.op .add [vv lCn, vv lCn]))
  (.seq (.assign .local lSrc (.op .add [vv ExS.lY, .const 8]))
  (.seq (.assign .local lDst (.op .add [vv lW, .const 24]))
  (.seq (.assign .local lCi (.const 0))
  (.seq copyLoop (.return (vv lW)))))))))))

section
variable {σ : Type}

theorem prepend2_spec {α : Type} (C : Ctx) (hok : CtxOK C) {H : List (BitVec 64)} {s : AState} {Γ : Env} {M : Mem}
    {D : List MlS} {r : α} {R : α → BitVec 64 → AState → PState σ → Prop}
    (a b : MlS) (av bv : BitVec 64) (oy n : Nat) (ws : List (BitVec 64))
    (hD : lCn ∈ D ∧ lW ∈ D ∧ lSrc ∈ D ∧ lDst ∈ D ∧ lCi ∈ D ∧ lCz ∈ D)
    (hy : Γ.get ExS.lY = some (cellA C oy)) (ha : Γ.get a = some av) (hb : Γ.get b = some bv) (hblk : PairBlk H oy n ws)
    (han : a ≠ lCn ∧ a ≠ lW) (hbn : b ≠ lCn ∧ b ≠ lW) (hz : Γ.get lCz = none)
    (hz2 : ExS.lY ≠ lCn ∧ ExS.lY ≠ lW ∧ ExS.lY ≠ lSrc ∧ ExS.lY ≠ lDst ∧ ExS.lY ≠ lCi)
    (hR : ∀ H' o (t : PState σ), H <+: H' → PairBlk H' o (n + 1) (av :: bv :: ws) → SR (ctxH C H') s t →
      R r (cellA C o) s t) :
    SpecR (Inv (σ := σ) (ctxH C H) s Γ M D) (prepend2P C a b) s (pure r) R := by
  obtain ⟨h0, hwl, hws⟩ := hblk
  have hol : oy < H.length := by
    rcases (List.getElem?_eq_some_iff.mp h0) with ⟨h, -⟩; exact h
  have hlen : oy + 1 + ws.length ≤ H.length := by
    rcases Nat.eq_zero_or_pos ws.length with e | hpos
    · omega
    · have := hws (ws.length - 1) (by omega)
      rcases (List.getElem?_eq_some_iff.mp this) with ⟨h, -⟩; omega
  refine specR_heapLoadI (C := ctxH C H) lCn (vv ExS.lY) oy hol hD.1 (by simp [hy, cellA, ctxH]) ?_
  rw [show (ctxH C H).H[oy]'hol = BitVec.ofNat 64 n by
    show H[oy]'hol = _
    have := h0; rw [List.getElem?_eq_getElem hol] at this; simpa using this]
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
  have hlay := hok.heapLay
  have hHN' : H.length ≤ C.HN := hHN
  refine specR_allocI (C := ctxH C H) lW _ (2 * n + 3) (by omega) hD.2.1 (fun v => ?_)
    (fun H2 ws2 hp2 hws2 hroom => ?_)
  · simp +decide [sev]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq]
    omega
  have hp2' : H <+: H2 := hp2
  have hH12 := hp2'.length_le
  have hroom' : H2.length + (2 * n + 3) ≤ C.HN := hroom
  have hq0 : H2.length < (ctxH C (H2 ++ ws2)).H.length := by show H2.length < (H2 ++ ws2).length; simp; omega
  refine specR_heapStoreI (ctxOK_H hok (H2 ++ ws2)) (vv lW) (.op .add [vv lCn, .const 1]) H2.length hq0
    (BitVec.ofNat 64 (n + 1)) (by simp +decide [cellA, ctxH]) (by simp +decide [sev]; exact word_add1_eq _) ?_
  generalize hB1 : (ctxH C (H2 ++ ws2)).H.set H2.length (BitVec.ofNat 64 (n + 1)) = B1
  have hB1len : B1.length = H2.length + (2 * n + 3) := by
    rw [← hB1]; show ((H2 ++ ws2).set _ _).length = _; simp [hws2]
  have hq1 : H2.length + 1 < (ctxH C B1).H.length := by show _ < B1.length; omega
  refine specR_heapStoreI (ctxOK_H hok B1) (.op .add [vv lW, .const 8]) (vv a) (H2.length + 1) hq1 av
    (by simp +decide [sev]; exact cellA_add8 C _) (by simp +decide [ha, Ne.symm han.1, Ne.symm han.2, han.1, han.2]) ?_
  generalize hB2 : (ctxH C B1).H.set (H2.length + 1) av = B2
  have hB2len : B2.length = H2.length + (2 * n + 3) := by rw [← hB2]; show (B1.set _ _).length = _; simp [hB1len]
  have hq2 : H2.length + 2 < (ctxH C B2).H.length := by show _ < B2.length; omega
  refine specR_heapStoreI (ctxOK_H hok B2) (.op .add [vv lW, .const 16]) (vv b) (H2.length + 2) hq2 bv
    (by simp +decide [sev]; rw [show (16#64) = BitVec.ofNat 64 (8 * 2) from rfl]; exact cellA_off C _ 2)
    (by simp +decide [hb, Ne.symm hbn.1, Ne.symm hbn.2, hbn.1, hbn.2]) ?_
  generalize hB : (ctxH C B2).H.set (H2.length + 2) bv = B
  have hBlen : B.length = H2.length + (2 * n + 3) := by rw [← hB]; show (B2.set _ _).length = _; simp [hB2len]
  refine specR_assignI lCn (.op .add [vv lCn, vv lCn]) (BitVec.ofNat 64 ws.length) hD.1
    (by simp +decide [sev]; rw [BitVec.ofNat_add_ofNat]; congr 1; omega) ?_
  refine specR_assignI lSrc _ (cellA C (oy + 1)) hD.2.2.1
    (by simp +decide [sev, hz2.1, hz2.2.1, hy]; exact cellA_add8 C oy) ?_
  refine specR_assignI lDst _ (cellA C (H2.length + 3)) hD.2.2.2.1
    (by simp +decide [sev]; rw [show (24#64) = BitVec.ofNat 64 (8 * 3) from rfl]; exact cellA_off C _ 3) ?_
  refine specR_assignI lCi (.const 0) (BitVec.ofNat 64 0) hD.2.2.2.2.1 rfl ?_
  have hsrc : ∀ j (hj : j < ws.length), B[oy + 1 + j]? = some ws[j] := by
    intro j hj
    rw [← hB]; show (B2.set _ _)[oy + 1 + j]? = _
    rw [List.getElem?_set_ne (by omega), ← hB2]; show (B1.set _ _)[oy + 1 + j]? = _
    rw [List.getElem?_set_ne (by omega), ← hB1]; show ((H2 ++ ws2).set _ _)[oy + 1 + j]? = _
    rw [List.getElem?_set_ne (by omega), List.getElem?_append_left (by omega)]
    exact get_prefix (hws j hj) hp2'
  refine specR_copyI (C := C) hok B ws (oy + 1) (H2.length + 3) ⟨hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2⟩
    hsrc (by omega) (by omega) (by omega) (by simp +decide [hz2.1]) (by decide) (by simp +decide [hz]) ?_
  generalize hF : fillI B ws (H2.length + 3) ws.length = F
  have hFlen : F.length = B.length := by rw [← hF, fillI_length]
  refine specR_returnI (vv lW) (cellA C H2.length) (by simp +decide <;> rfl) (fun t ht => ?_)
  have hFg : ∀ k, F[k]? = if H2.length + 3 ≤ k ∧ k < H2.length + 3 + ws.length ∧ k < B.length
      then some (ws.getD (k - (H2.length + 3)) 0) else B[k]? := by
    intro k; rw [← hF, fillI_get?]
  have hBk : ∀ k, k < H2.length + 3 → B[k]? = if k = H2.length + 2 then some bv else if k = H2.length + 1 then some av
      else if k = H2.length then some (BitVec.ofNat 64 (n + 1)) else H2[k]? := by
    intro k hk
    rw [← hB]; show (B2.set _ _)[k]? = _
    by_cases e2 : k = H2.length + 2
    · subst e2; rw [List.getElem?_set_self (by omega)]; simp
    rw [List.getElem?_set_ne (by omega), ← hB2, if_neg e2]; show (B1.set _ _)[k]? = _
    by_cases e1 : k = H2.length + 1
    · subst e1; rw [List.getElem?_set_self (by omega)]; simp
    rw [List.getElem?_set_ne (by omega), ← hB1, if_neg e1]; show ((H2 ++ ws2).set _ _)[k]? = _
    by_cases e0 : k = H2.length
    · subst e0; rw [List.getElem?_set_self (by simp; omega)]; simp
    rw [List.getElem?_set_ne (by omega), if_neg e0]
    by_cases hk2 : k < H2.length
    · rw [List.getElem?_append_left hk2]
    · omega
  refine hR F H2.length _ ?_ ⟨?_, by simp [hwl]; omega, fun j hj => ?_⟩ (sr_of_eq ht.sr rfl rfl rfl rfl)
  · refine hp2'.trans (prefix_of_get? (by omega) (fun k hk => ?_))
    rw [hFg k, ite_eq_right (by omega), hBk k (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · rw [hFg, ite_eq_right (by omega), hBk _ (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  · simp only [List.length_cons] at hj
    rcases j with _ | _ | j
    · rw [hFg, ite_eq_right (by omega), hBk _ (by omega), if_neg (by omega), if_pos rfl]; simp
    · rw [hFg, ite_eq_right (by omega), hBk _ (by omega), if_pos (by omega)]; simp
    · rw [show H2.length + 1 + (j + 1 + 1) = H2.length + 3 + j by omega, hFg, ite_eq_left ⟨by omega, by omega, by omega⟩]
      simp [List.getD_eq_getElem?_getD, show j < ws.length by omega]

end


/-! ## `prependPair`: `prepend2P` as a procedure -/

def pprA := ofString "ppr_a"
def pprB := ofString "ppr_b"
def fPrependPair := ofString "prependPair"

def pprParams : List MlS := [pprA, pprB, ExS.lY]
def pprLocals : List MlS := [lCn, lW, lSrc, lDst, lCi, lCz]

def pprBody (C : Ctx) : ProgHOL 64 := prologue pprLocals (prepend2P C pprA pprB)

section
variable {σ : Type}

theorem ppr_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ pprLocals → (ctxEnv C ++ pprParams.zip vals).get x = none :=
  Knot.params_none C pprLocals pprParams vals (by decide) (by decide)

/-- A fresh pair block `[n + 1, ws…]`. -/
def PostPPR (C : Ctx) (n : Nat) (ws : List (BitVec 64)) (_ : Unit) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H' o, C.H <+: H' ∧ w = cellA C o ∧ PairBlk H' o (n + 1) ws ∧ SR (ctxH C H') s' st

theorem postPPR_locals (C : Ctx) (n : Nat) (ws : List (BitVec 64)) : ∀ a w s' (st : PState σ)
    (L : HolFiniteMapExact MlS (ValueHOL 64)), PostPPR (σ := σ) C n ws a w s' st → PostPPR C n ws a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', o, hp, hw, hb, hs⟩ => ⟨H', o, hp, hw, hb, sr_of_eq hs rfl rfl rfl rfl⟩

/-- **`prependPair(a, b, y)`**: the pair block at `y` with `(a, b)` in front, fresh. -/
theorem ppr_spec (C : Ctx) (hok : CtxOK C) (av bv : BitVec 64) (oy n : Nat) (ws : List (BitVec 64))
    (H : List (BitVec 64)) (hblk : PairBlk H oy n ws) (s : AState) :
    SpecR (σ := σ) (Pre (ctxH C H) s (pprParams.zip [av, bv, cellA C oy])) (pprBody C) s (pure ())
      (PostPPR (ctxH C H) n (av :: bv :: ws)) := by
  refine specR_prologue (postPPR_locals _ _ _) (ppr_none _ _) ?_
  exact prepend2_spec C hok pprA pprB av bv oy n ws (by simp +decide [ctxLocals, pprLocals])
    (by simp +decide [Env.get, pprParams, ctxEnv]) (by simp +decide [Env.get, pprParams, ctxEnv])
    (by simp +decide [Env.get, pprParams, ctxEnv]) hblk (by decide) (by decide)
    (ppr_none _ _ lCz (by decide)) (by decide)
    (fun H' o t hp hb hsr => ⟨H', o, hp, rfl, hb, hsr⟩)

end

/-! ## `CtorsRep` through a pair block -/

/-- The words of a pair block at `o` with `n` pairs, read off the heap. -/
def pairWords (H : List (BitVec 64)) (o n : Nat) : List (BitVec 64) :=
  (List.range (2 * n)).map fun j => (H[o + 1 + j]?).getD 0

theorem ctorsRep_pairBlk {C : Ctx} {H : List (BitVec 64)} {o : Nat} {cs : List (IConstantVal × Nat)}
    (h : CtorsRep C H o cs) : PairBlk H o cs.length (pairWords H o cs.length) := by
  refine ⟨h.1, by simp [pairWords], fun j hj => ?_⟩
  simp only [pairWords, List.length_map, List.length_range] at hj
  simp only [pairWords, List.getElem_map, List.getElem_range]
  obtain ⟨i, rfl | rfl⟩ : ∃ i, j = 2 * i ∨ j = 2 * i + 1 := ⟨j / 2, by omega⟩
  · obtain ⟨oc, h1, -, -⟩ := h.2 i (by omega)
    rw [h1]; rfl
  · obtain ⟨oc, -, -, h3, -⟩ := h.2 i (by omega)
    rw [show o + 1 + (2 * i + 1) = o + 2 + 2 * i by omega, h3]; rfl

theorem ctorsRep_cons {C : Ctx} {H H' : List (BitVec 64)} {o o' oc nf : Nat} {cv : IConstantVal}
    {cs : List (IConstantVal × Nat)} (h : CtorsRep C H o cs) (hp : H <+: H')
    (hb : PairBlk H' o' (cs.length + 1) (cellA C oc :: BitVec.ofNat 64 nf :: pairWords H o cs.length))
    (hcv : CVRep C H' oc cv) (hnf : nf < 2 ^ 63) : CtorsRep C H' o' ((cv, nf) :: cs) := by
  obtain ⟨h0, -, hw⟩ := hb
  refine ⟨by simpa using h0, fun i hi => ?_⟩
  rcases i with _ | k
  · have e0 := hw 0 (by simp)
    have e1 := hw 1 (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at e0 e1
    exact ⟨oc, by simpa using e0, hcv, by simpa [show o' + 1 + 1 = o' + 2 by omega] using e1, hnf⟩
  · simp only [List.length_cons] at hi
    obtain ⟨ok, h1, h2, h3, h4⟩ := h.2 k (by omega)
    have e1 := hw (2 * k + 2) (by simp [pairWords]; omega)
    have e2 := hw (2 * k + 3) (by simp [pairWords]; omega)
    simp only [List.getElem_cons_succ, pairWords, List.getElem_map, List.getElem_range] at e1 e2
    rw [h1] at e1
    rw [show o + 1 + (2 * k + 1) = o + 2 + 2 * k by omega, h3] at e2
    refine ⟨ok, ?_, cvRep_mono hp h2, ?_, h4⟩
    · rw [show o' + 1 + 2 * (k + 1) = o' + 1 + (2 * k + 2) by omega]; simpa using e1
    · show H'[o' + 2 + 2 * (k + 1)]? = _
      rw [show o' + 2 + 2 * (k + 1) = o' + 1 + (2 * k + 3) by omega]; simpa using e2

/-! ## The loop over a container's constructor names -/

def nclC := ofString "ncl_c"
def nclW := ofString "ncl_w"
def nclI := ofString "ncl_i"
def nclN := ofString "ncl_n"
def nclX := ofString "ncl_x"
def nclE := ofString "ncl_e"
def nclR := ofString "ncl_r"
def nclY := ofString "ncl_y"
def nclCv := ofString "ncl_cv"
def nclF := ofString "ncl_f"
def nclP := ofString "ncl_p"
def nclQ := ofString "ncl_q"
def nclZ := ofString "ncl_z"
def fNestCtorsLoop := ofString "nestCtorsLoop"

def nclParams : List MlS := [nclC, nclW, nclI, nclN]
def nclLocals : List MlS := [nclX, nclE, nclR, nclY, nclCv, nclF, nclP, nclQ, nclZ]

/-- The hit: the pair `(cv, nF)` in front of the tail's constructors, the hit's `nPc` in the record. -/
def nclHit (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local nclY (.load .one (.op .add [vv nclR, .const 8])))
  (.seq (.assign .local nclCv (.load .one (vv nclE)))
  (.seq (.assign .local nclF (.load .one (.op .add [vv nclE, .const 16])))
  (.seq (.call (some (some (.local, nclQ), none)) fPrependPair [vv nclCv, vv nclF, vv nclY])
  (.seq (.assign .local nclP (.load .one (.op .add [vv nclE, .const 8])))
  (alloc2 C nclZ (vv nclP) (vv nclQ) (.return (vv nclZ)))))))

def nclBody (C : Ctx) : ProgHOL 64 := prologue nclLocals
  (.ite (.cmp .lower (vv nclI) (vv nclN))
    (.seq (.assign .local nclX (.load .one (.op .add [vv nclW, .op .add [.panop .mul [vv nclI, .const 8], .const 8]])))
    (.seq (.call (some (some (.local, nclE), none)) fNce [vv nclC, vv nclX])
    (.seq (.call (some (some (.local, nclR), none)) fNestCtorsLoop
        [vv nclC, vv nclW, .op .add [vv nclI, .const 1], vv nclN])
    (.ite (.cmp .equal (vv nclE) (.const 0)) (.return (vv nclR)) (nclHit C)))))
    (alloc1 C nclY (.const 0) (alloc2 C nclZ (.const 0) (vv nclY) (.return (vv nclZ)))))

/-- The code `nestCtorsLoop` runs. -/
structure NCLCodes (C : Ctx) : Prop where
  self : C.code.lookup fNestCtorsLoop = some (nclParams.map (fun p => (p, ShapeHOL.one)), nclBody C, .one)
  nce : NCECodes C
  ppr : C.code.lookup fPrependPair = some (pprParams.map (fun p => (p, ShapeHOL.one)), pprBody C, .one)

section
variable {σ : Type}

theorem ncl_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ nclLocals → (ctxEnv C ++ nclParams.zip vals).get x = none :=
  Knot.params_none C nclLocals nclParams vals (by decide) (by decide)

/-- The loop's answer: a fresh record `[nPc, ctors]`, `nPc` the first entry's (garbage at no entry). -/
def PostNCL (C : Ctx) (cs : List (IConstantVal × Nat × Nat)) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H' r op, C.H <+: H' ∧ w = cellA C r ∧ (∀ x, cs.head? = some x → NatE H' r x.2.1) ∧
    H'[r + 1]? = some (cellA C op) ∧ CtorsRep C H' op (cs.map fun c => (c.1, c.2.2)) ∧ SR (ctxH C H') s' st

theorem postNCL_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostNCL (σ := σ) C a w s' st → PostNCL C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', r, op, hp, hw, h1, h2, h3, hs⟩ => ⟨H', r, op, hp, hw, h1, h2, h3, sr_of_eq hs rfl rfl rfl rfl⟩

theorem filterMapM_cons_bind {β : Type} (f : NIdx → AM (Option β)) (a : NIdx) (l : List NIdx) :
    (a :: l).filterMapM f = (f a >>= fun o => l.filterMapM f >>= fun cs =>
      pure (match o with | none => cs | some b => b :: cs)) := by
  rw [List.filterMapM_cons]
  congr 1; funext o
  cases o <;> simp

set_option maxHeartbeats 8000000 in
/-- **`nestCtorsLoop`** from name `i`: the constructors among `names.drop i` that build `c`. -/
theorem ncl_spec (C : Ctx) (hok : CtxOK C) (hc : NCLCodes C) (c : NIdx) (names : List NIdx) (on : Nat)
    (hnm : EBlk C.EH on (names.map Enc.idxW)) (hnl : names.length < 2 ^ 61) :
    ∀ f i (H : List (BitVec 64)) (s : AState), names.length - i = f → i ≤ names.length →
      SpecR (σ := σ) (Pre (ctxH C H) s (nclParams.zip [Enc.idxW c, ecell C on, BitVec.ofNat 64 i,
        BitVec.ofNat 64 names.length])) (nclBody C) s ((names.drop i).filterMapM (nestEntryOf C.fe c))
        (PostNCL (ctxH C H)) := by
  intro f
  induction f with
  | zero =>
    intro i H s hf hi
    have hin : i = names.length := by omega
    subst hin
    refine specR_prologue (postNCL_locals _) (ncl_none _ _) ?_
    have hlw := nd_lt_iff names.length names.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, nclParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_length, List.filterMapM_nil]
    refine specR_alloc1I (ctxOK_H hok H) nclY (.const 0) 0 (by decide) (fun _ => rfl) (fun H2 ws hp2 hws => ?_)
    have g0 := img1_get H2 ws (0 : BitVec 64) hws
    have h1 := img1_prefix H2 ws (0 : BitVec 64) hws
    refine specR_alloc2I (ctxOK_H hok _) nclZ (.const 0) (vv nclY) 0 (cellA C H2.length) (by decide)
      (fun _ => rfl) (fun _ => by simp +decide [sev, Env.get_cons]; rfl) (fun H3 ws3 hp3 hws3 => ?_)
    obtain ⟨k0, k1⟩ := img2_get H3 ws3 (0 : BitVec 64) (cellA C H2.length) hws3
    have h3 := img2_prefix H3 ws3 (0 : BitVec 64) (cellA C H2.length) hws3
    have hp23 : _ <+: _ := (hp3 : _ <+: H3).trans h3
    refine specR_returnI (vv nclZ) (cellA C H3.length) (by simp [sev, Env.get_cons]; rfl) (fun t ht => ?_)
    refine ⟨_, H3.length, H2.length, (hp2 : H <+: H2).trans (h1.trans hp23), rfl, fun x hx => by simp at hx, k1,
      ⟨get_prefix g0 hp23, fun i hi => by simp at hi⟩, sr_of_eq ht.sr rfl rfl rfl rfl⟩
  | succ f ih =>
    intro i H s hf hi
    have hin : i < names.length := by omega
    refine specR_prologue (postNCL_locals _) (ncl_none _ _) ?_
    have hlw := nd_lt_iff i names.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, nclParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hin])
      (fun _ => ?_) (fun h => absurd h (by decide))
    rw [List.drop_eq_getElem_cons hin, filterMapM_cons_bind]
    have hx := hnm.2 i (by simp; omega)
    simp only [List.getElem_map] at hx
    refine specR_envLoadI (C := ctxH C H) nclX _ (on + 1 + i) _ (by decide)
      (by simp +decide [sev, Env.get, nclParams, ctxEnv]; exact ConPanqueque.T.WC.ecell_idx C on i) hx ?_
    have hokH := ctxOK_H hok H
    refine specR_callNIH (C := ctxH C H) nclE fNce nceParams [vv nclC, vv nclX] (nceBody C)
      [Enc.idxW c, Enc.idxW names[i]] (by decide) rfl (by decide) hc.nce.self
      ⟨by simp +decide [sev, Env.get_cons, Env.get, nclParams, ctxEnv], by simp +decide [sev, Env.get_cons], trivial⟩
      (PostNE (ctxH C H)) (fun o w _ H' => (o = none → w = 0) ∧
        ∀ cv np nf, o = some (cv, np, nf) → ∃ r ocv, w = cellA C r ∧ H'[r]? = some (cellA C ocv) ∧
          CVRep C H' ocv cv ∧ NatE H' (r + 1) np ∧ NatE H' (r + 2) nf)
      (fun o w s' st ⟨H', hp', hs', h1, h2⟩ => ⟨H', hp', ⟨h1, h2⟩, hs'⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu nceParams _ rfl hlk)
        (nce_spec C hok hc.nce c names[i] H s))
      (fun o w s1 H1 hp1 ⟨hn1, hs1⟩ => ?_)
    have hp1' : H <+: H1 := hp1
    refine specR_callNIH (C := ctxH C H1) nclR fNestCtorsLoop nclParams
      [vv nclC, vv nclW, .op .add [vv nclI, .const 1], vv nclN] (nclBody C)
      [Enc.idxW c, ecell C on, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 names.length] (by decide) rfl (by decide) hc.self
      ⟨by simp +decide [sev, Env.get_cons, Env.get, nclParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, nclParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, nclParams, ctxEnv]; exact word_add1_eq i,
        by simp +decide [sev, Env.get_cons, Env.get, nclParams, ctxEnv], trivial⟩
      (PostNCL (ctxH C H1)) (fun cs w _ H' => ∃ r op, w = cellA C r ∧ (∀ x, cs.head? = some x → NatE H' r x.2.1) ∧
        H'[r + 1]? = some (cellA C op) ∧ CtorsRep C H' op (cs.map fun c => (c.1, c.2.2)))
      (fun cs w s' st ⟨H', r, op, hp', hw, h1, h2, h3, hs'⟩ => ⟨H', hp', ⟨r, op, hw, h1, h2, by exact h3⟩, hs'⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu nclParams _ rfl hlk) (ih (i + 1) H1 s1 (by omega) (by omega)))
      (fun cs w2 s2 H2 hp2 ⟨r2, op2, hw2, hhd, hr2, hcs⟩ => ?_)
    subst hw2
    have hp2' : H1 <+: H2 := hp2
    rcases o with _ | ⟨cv, np, nf⟩
    · rw [hn1 rfl]
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      exact specR_returnI (vv nclR) (cellA C r2) (by simp [sev, Env.get_cons]) (fun t ht =>
        ⟨H2, r2, op2, hp1'.trans hp2', rfl, hhd, hr2, hcs, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    obtain ⟨re, ocv, rfl, hre, hcv, hnp, hnf⟩ := hs1 cv np nf rfl
    refine specR_fact (fun t ht' => inv_heapLen ht') (fun hHN => ?_)
    have hol : re < H1.length := (List.getElem?_eq_some_iff.mp hre).1
    have hHN' : H2.length ≤ C.HN := hHN
    have hne : cellA C re ≠ 0 := cellA_ne0 C hok re (by have := hp2'.length_le; omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
      (fun h => absurd rfl h) (fun _ => ?_)
    simp only
    unfold nclHit
    refine UD.specR_heapLoadI' (C := ctxH C H2) nclY _ (r2 + 1) _ hr2 (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C r2) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H2) nclCv (vv nclE) re _ (get_prefix hre hp2') (by decide)
      (by simp +decide [sev, Env.get_cons]; rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H2) nclF _ (re + 2) _ (get_prefix hnf.1 hp2') (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C re 2) ?_
    refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => pure ((cv, np, nf) :: cs)) (by simp) ?_
    refine specR_callNIH (C := ctxH C H2) nclQ fPrependPair pprParams [vv nclCv, vv nclF, vv nclY] (pprBody C)
      [cellA C ocv, BitVec.ofNat 64 nf, cellA C op2] (by decide) rfl (by decide) hc.ppr
      ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], trivial⟩
      (PostPPR (ctxH C H2) (cs.map fun c => (c.1, c.2.2)).length
        (cellA C ocv :: BitVec.ofNat 64 nf :: pairWords H2 op2 (cs.map fun c => (c.1, c.2.2)).length))
      (fun _ w _ H' => ∃ o, w = cellA C o ∧ PairBlk H' o ((cs.map fun c => (c.1, c.2.2)).length + 1)
        (cellA C ocv :: BitVec.ofNat 64 nf :: pairWords H2 op2 (cs.map fun c => (c.1, c.2.2)).length))
      (fun _ w s' st ⟨H', o, hp', hw, hb, hs'⟩ => ⟨H', hp', ⟨o, hw, hb⟩, hs'⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu pprParams _ rfl hlk)
        (ppr_spec C hok _ _ op2 _ _ H2 (ctorsRep_pairBlk hcs) s2))
      (fun _ w3 s3 H3 hp3 ⟨o3, hw3, hb3⟩ => ?_)
    subst hw3
    have hp3' : H2 <+: H3 := hp3
    have hp13 : H1 <+: H3 := hp2'.trans hp3'
    refine UD.specR_heapLoadI' (C := ctxH C H3) nclP _ (re + 1) _ (get_prefix hnp.1 hp13) (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C re) ?_
    refine specR_alloc2I (ctxOK_H hok H3) nclZ (vv nclP) (vv nclQ) (BitVec.ofNat 64 np) (cellA C o3) (by decide)
      (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => by simp +decide [sev, Env.get_cons])
      (fun H4 ws4 hp4 hws4 => ?_)
    obtain ⟨k0, k1⟩ := img2_get H4 ws4 (BitVec.ofNat 64 np) (cellA C o3) hws4
    have h4 := img2_prefix H4 ws4 (BitVec.ofNat 64 np) (cellA C o3) hws4
    have hp34 : H3 <+: _ := (hp4 : H3 <+: H4).trans h4
    refine specR_returnI (vv nclZ) (cellA C H4.length) (by simp [sev, Env.get_cons]; rfl) (fun t ht => ?_)
    refine ⟨_, H4.length, o3, hp1'.trans (hp13.trans hp34), rfl, fun x hx => ?_, k1, ?_, sr_of_eq ht.sr rfl rfl rfl rfl⟩
    · simp only [List.head?_cons, Option.some.injEq] at hx
      subst hx; exact ⟨k0, hnp.2⟩
    · simp only [List.map_cons]
      exact ctorsRep_cons (ctorsRep_mono hp3' hcs |> fun _ => hcs) (hp3'.trans hp34) (pairBlk_mono hb3 hp34)
        (cvRep_mono (hp13.trans hp34) hcv) hnf.2

end


/-! ## `nestContainer` -/

def ntcC := ofString "ntc_c"
def ntcW := ofString "ntc_w"
def ntcQ := ofString "ntc_q"
def ntcT := ofString "ntc_t"
def ntcP := ofString "ntc_p"
def ntcS := ofString "ntc_s"
def ntcN := ofString "ntc_n"
def ntcR := ofString "ntc_r"
def ntcO := ofString "ntc_o"
def ntcK := ofString "ntc_k"
def ntcX := ofString "ntc_x"
def fNestContainer := ofString "nestContainer"

def ntcParams : List MlS := [ntcC]
def ntcLocals : List MlS := [ntcW, ntcQ, ntcT, ntcP, ntcS, ntcN, ntcR, ntcO, ntcK, ntcX]

def ntcInd (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local ntcP (.load .one (.op .add [vv ntcQ, .const 48])))
  (.seq (.assign .local ntcS (.load .one (.op .add [vv ntcQ, .const 64])))
  (.seq (.assign .local ntcN (.load .one (vv ntcS)))
  (.seq (.call (some (some (.local, ntcR), none)) fNestCtorsLoop [vv ntcC, vv ntcS, .const 0, vv ntcN])
  (.seq (.assign .local ntcO (.load .one (.op .add [vv ntcR, .const 8])))
  (.seq (.assign .local ntcK (.load .one (vv ntcO)))
  (.ite (.cmp .equal (vv ntcK) (.const 0))
    (alloc2 C ntcX (vv ntcP) (vv ntcO) (.return (vv ntcX)))
    (.return (vv ntcR))))))))

def ntcBody (C : Ctx) : ProgHOL 64 := prologue ntcLocals
  (envFindP C ntcW (vv ntcC)
    (.ite (.cmp .equal (vv ntcW) (.const 0)) (.return (.const 0))
    (.seq (.assign .local ntcQ (.op .sub [vv ntcW, .const 1]))
    (.seq (.assign .local ntcT (.load .one (vv ntcQ)))
    (.ite (.cmp .equal (vv ntcT) (.const 3)) (ntcInd C) (.return (.const 0)))))))

/-- The code `nestContainer` runs. -/
structure NTCCodes (C : Ctx) : Prop where
  self : C.code.lookup fNestContainer = some (ntcParams.map (fun p => (p, ShapeHOL.one)), ntcBody C, .one)
  ncl : NCLCodes C

section
variable {σ : Type}

theorem ntc_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ ntcLocals → (ctxEnv C ++ ntcParams.zip vals).get x = none :=
  Knot.params_none C ntcLocals ntcParams vals (by decide) (by decide)

/-- A container: `0` at `none`, else a fresh record `[nPc, ctors]`. -/
def PostNC (C : Ctx) (o : Option (Nat × List (IConstantVal × Nat))) (w : BitVec 64) (s' : AState) (st : PState σ) :
    Prop :=
  ∃ H', C.H <+: H' ∧ SR (ctxH C H') s' st ∧ (o = none → w = 0) ∧
    ∀ np cs, o = some (np, cs) → ∃ r op, w = cellA C r ∧ NatE H' r np ∧ H'[r + 1]? = some (cellA C op) ∧
      CtorsRep C H' op cs

theorem postNC_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostNC (σ := σ) C a w s' st → PostNC C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', hp, hs, h1, h2⟩ => ⟨H', hp, sr_of_eq hs rfl rfl rfl rfl, h1, h2⟩

theorem nestContainer_eq (fe : IFEnv) (c : NIdx) : nestContainer fe c = (match fe.find? c with
    | some (.indInfo _ caps) => (caps.ctors.drop 0).filterMapM (nestEntryOf fe c) >>= fun cs =>
        match cs with
        | [] => pure (some (caps.nparams, []))
        | x :: _ => pure (some (x.2.1, cs.map fun c => (c.1, c.2.2)))
    | _ => pure none) := by
  simp only [List.drop_zero]; rfl

theorem eblk_len_lt {H : List (BitVec 64)} {o N : Nat} {xs : List (BitVec 64)} (h : EBlk H o xs) (hN : H.length ≤ N) :
    xs.length ≤ N := by
  rcases Nat.eq_zero_or_pos xs.length with e | hpos
  · omega
  · have := h.2 (xs.length - 1) (by omega)
    have := (List.getElem?_eq_some_iff.mp this).1; omega

set_option maxHeartbeats 8000000 in
/-- **`nestContainer`** of `c`: its parameter count and the constructors that build it. -/
theorem ntc_spec (C : Ctx) (hok : CtxOK C) (hc : NTCCodes C) (c : NIdx) (H : List (BitVec 64)) (s : AState) :
    SpecR (σ := σ) (Pre (ctxH C H) s (ntcParams.zip [Enc.idxW c])) (ntcBody C) s
      (nestContainer C.fe c) (PostNC (ctxH C H)) := by
  refine specR_prologue (postNC_locals _) (ntc_none _ _) ?_
  rw [nestContainer_eq]
  have hokH := ctxOK_H hok H
  have ret0 : ∀ (Γ : Env) (s2 : AState),
      SpecR (σ := σ) (Inv (ctxH C H) s2 Γ [] (ctxLocals ++ ntcLocals)) (.return (.const 0)) s2
        (pure (none : Option (Nat × List (IConstantVal × Nat)))) (PostNC (ctxH C H)) :=
    fun Γ s2 => specR_returnI _ 0 rfl (fun t ht => ⟨H, List.prefix_refl _, sr_of_eq ht.sr rfl rfl rfl rfl, fun _ => rfl,
      fun _ _ h => by cases h⟩)
  refine specR_envFindI hokH hc.ncl.nce.mg hc.ncl.nce.mp ntcW (vv ntcC) c (by decide)
    (by simp +decide [sev, Env.get, ntcParams, ctxEnv]) (by simp +decide [Env.get, ctxEnv]) ?_
  have hrel := find_rel hokH c
  revert hrel
  show (match C.fe.find? c with
    | none => C.envM[c]? = none
    | some ci => ∃ o, C.envM[c]? = some (ecell C o) ∧ CIE C.EB C.EH o ci) → _
  rcases hfind : C.fe.find? c with _ | ci
  · intro hrel; simp only at hrel
    rw [show (ctxH C H).envM = C.envM from rfl, hrel]
    exact specR_ifI _ 1 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ret0 _ s) (fun h => absurd h (by decide))
  intro ⟨o, hm, hci⟩
  rw [show (ctxH C H).envM = C.envM from rfl, hm]
  refine specR_atEntry fun t ht => ?_
  have hoE : o < C.EN := Nat.lt_of_lt_of_le (cie_lt hci) ht.sr.env.1.len
  have hEN := ht.sr.env.1.len
  have hlayE := ht.sr.env.1.lay
  refine specR_ifI _ 0 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact ecell_succ_ne hok hoE)
    (fun h => absurd rfl h) (fun _ => ?_)
  refine specR_assignI ntcQ _ (ecell C o) (by decide) (by simp [sev, optWG]; exact ecell_succ_sub C o) ?_
  refine specR_envLoadI (C := ctxH C H) ntcT (vv ntcQ) o _ (by decide) (by simp; rfl) (UD.cie_tag hci) ?_
  cases ci
  case indInfo cv caps =>
    obtain ⟨-, -, -, -, ⟨hnpW, hnpB⟩, -, ⟨w8, hw8, os, rfl, hos⟩, -⟩ := hci
    dsimp only
    refine specR_ifI _ 1 (by simp +decide [sev, UD.ciTag, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    unfold ntcInd
    refine specR_envLoadI (C := ctxH C H) ntcP _ (o + 6) _ (by decide)
      (by simp +decide [sev, Env.get_cons]; exact ecell_addk C o 6) hnpW ?_
    refine specR_envLoadI (C := ctxH C H) ntcS _ (o + 8) _ (by decide)
      (by simp +decide [sev, Env.get_cons]; exact ecell_addk C o 8) hw8 ?_
    refine specR_envLoadI (C := ctxH C H) ntcN (vv ntcS) os _ (by decide)
      (by simp +decide [sev, Env.get_cons]; rfl) hos.1 ?_
    have hcl : caps.ctors.length < 2 ^ 61 := by
      have := eblk_len_lt hos hEN; simp only [List.length_map] at this; omega
    refine specR_callNIH (C := ctxH C H) ntcR fNestCtorsLoop nclParams [vv ntcC, vv ntcS, .const 0, vv ntcN] (nclBody C)
      [Enc.idxW c, ecell C os, BitVec.ofNat 64 0, BitVec.ofNat 64 caps.ctors.length] (by decide) rfl (by decide) hc.ncl.self
      ⟨by simp +decide [sev, Env.get_cons, Env.get, ntcParams, ctxEnv], by simp +decide [sev, Env.get_cons]; rfl, rfl,
        by simp +decide [sev, Env.get_cons, List.length_map], trivial⟩
      (PostNCL (ctxH C H)) (fun cs w _ H' => ∃ r op, w = cellA C r ∧ (∀ x, cs.head? = some x → NatE H' r x.2.1) ∧
        H'[r + 1]? = some (cellA C op) ∧ CtorsRep C H' op (cs.map fun c => (c.1, c.2.2)))
      (fun cs w s' st ⟨H', r, op, hp', hw, h1, h2, h3, hs'⟩ => ⟨H', hp', ⟨r, op, hw, h1, h2, by exact h3⟩, hs'⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu nclParams _ rfl hlk)
        (ncl_spec C hok hc.ncl c caps.ctors os hos hcl _ 0 H s rfl (by omega)))
      (fun cs w1 s1 H1 hp1 ⟨r1, op1, hw1, hhd, hr1, hcs⟩ => ?_)
    subst hw1
    have hp1' : H <+: H1 := hp1
    refine UD.specR_heapLoadI' (C := ctxH C H1) ntcO _ (r1 + 1) _ hr1 (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C r1) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H1) ntcK (vv ntcO) op1 _ hcs.1 (by decide)
      (by simp +decide [sev, Env.get_cons]; rfl) ?_
    rcases cs with _ | ⟨x, cs'⟩
    · refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      refine specR_alloc2I (ctxOK_H hok H1) ntcX (vv ntcP) (vv ntcO) (BitVec.ofNat 64 caps.nparams) (cellA C op1)
        (by decide) (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => by simp +decide [sev, Env.get_cons])
        (fun H2 ws2 hp2 hws2 => ?_)
      obtain ⟨k0, k1⟩ := img2_get H2 ws2 (BitVec.ofNat 64 caps.nparams) (cellA C op1) hws2
      have h2 := img2_prefix H2 ws2 (BitVec.ofNat 64 caps.nparams) (cellA C op1) hws2
      have hp12 : H1 <+: _ := (hp2 : H1 <+: H2).trans h2
      refine specR_returnI (vv ntcX) (cellA C H2.length) (by simp [sev, Env.get_cons]; rfl) (fun t ht => ?_)
      refine ⟨_, hp1'.trans hp12, sr_of_eq ht.sr rfl rfl rfl rfl, fun h => absurd h (by simp), fun np cs he => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨H2.length, op1, rfl, ⟨k0, hnpB⟩, k1, by have := ctorsRep_mono hp12 hcs; exact this⟩
    · refine specR_fact (fun t ht' => inv_heapLen ht') (fun hHN => ?_)
      have hHN' : H1.length ≤ C.HN := hHN
      have hlay := hok.heapLay
      have hne : BitVec.ofNat 64 (cs'.length + 1) ≠ 0#64 := by
        obtain ⟨oc, h1, -⟩ := hcs.2 cs'.length (by simp)
        have := (List.getElem?_eq_some_iff.mp h1).1
        intro e; have := congrArg BitVec.toNat e; simp at this; omega
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_returnI (vv ntcR) (cellA C r1)
        (by simp [sev, Env.get_cons, show ntcR ≠ ntcK by decide, show ntcR ≠ ntcO by decide]) (fun t ht => ?_)
      refine ⟨H1, hp1', sr_of_eq ht.sr rfl rfl rfl rfl, fun h => absurd h (by simp), fun np cs he => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨r1, op1, rfl, hhd x rfl, hr1, hcs⟩
  all_goals
    dsimp only
    refine specR_ifI _ 0 (by simp +decide [sev, UD.ciTag, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun h => absurd rfl h) (fun _ => ?_)
    exact ret0 _ s

end

end ConPanqueque.T.Ind
