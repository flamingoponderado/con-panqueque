import ConPanqueque.T.Ind.NestCont
import ConPanqueque.T.Ind.NestCtx
import ConPanqueque.T.Ind.SumCtor
import ConPanqueque.T.Core.FormerSort
import ConPanqueque.T.InstLPFast
import ConPanqueque.T.Ind.NestPos
import ConPanqueque.T.Ind.K53
import ConPanqueque.T.Ind.PiTele
import ConPanqueque.T.LvlEqQ
import ConPanqueque.T.Ind.TargetMajor

/-!
# An outside major's pins: `targetPinTys`, `checkSpineAt`, `familyKeyCheck`

`tptBody(a, i, n, d)`: the twin's `targetPinTys mode fe d (xs.drop i)`: each element inferred at depth `d` (the
knot's `infer`, the answer dropped).
`csaBody(d, t, a, i, n)`: the twin's `checkSpineAt mode fe d t (as.drop i)`: `t` a `∀`, the argument's inferred type
defeq to the domain, the body instantiated at the argument; a failure hangs.
`fkcBody(d, c, us, a, n)`: the twin's `familyKeyCheck`: `c` a stored inductive, the level list as long as its level
parameters, its type (a former stored at a definition hangs: `reducedFormer` is not ported) instantiated at `us`,
then `checkSpineAt`.  Nested blocks, GENERAL.md §17 step 4.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

/-! ## `targetPinTys` -/

def tptA := ofString "tpt_a"
def tptI := ofString "tpt_i"
def tptN := ofString "tpt_n"
def tptD := ofString "tpt_d"
def tptX := ofString "tpt_x"
def tptR := ofString "tpt_r"
def tptZ := ofString "tpt_z"
def fTargetPinTys := ofString "targetPinTys"

def tptParams : List MlS := [tptA, tptI, tptN, tptD]
def tptLocals : List MlS := [tptX, tptR, tptZ]

def tptBody : ProgHOL 64 := prologue tptLocals
  (.ite (.cmp .lower (vv tptI) (vv tptN))
    (.seq (.assign .local tptX (.load .one (.op .add [vv tptA, .op .add [.panop .mul [vv tptI, .const 8], .const 8]])))
    (.seq (.call (some (some (.local, tptR), none)) fI [.const (BitVec.ofNat 64 checkFuel), vv tptD, vv tptX])
    (.seq (.call (some (some (.local, tptZ), none)) fTargetPinTys [vv tptA, .op .add [vv tptI, .const 1], vv tptN, vv tptD])
      (.return (.const 0)))))
    (.return (.const 0)))

section
variable {σ : Type}

theorem tpt_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ tptLocals → (ctxEnv C ++ tptParams.zip vals).get x = none :=
  Knot.params_none C tptLocals tptParams vals (by decide) (by decide)

set_option maxHeartbeats 8000000 in
/-- **`targetPinTys`** from position `i`. -/
theorem tpt_spec (mode : ConLeche.CheckMode) (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hs : C.side = false) (hk : KCodes C Comp.kBodies) (hac : Comp.AllCodes mode C)
    (hc : C.code.lookup fTargetPinTys = some (tptParams.map (fun p => (p, ShapeHOL.one)), tptBody, .one))
    (xs : List EIdx) (pa d : Nat) (hd : d < 2 ^ 63) (H0 : List (BitVec 64)) (hA : BlkAt H0 pa (xs.map Enc.idxW)) :
    ∀ f i (H : List (BitVec 64)) (s : AState), xs.length - i = f → i ≤ xs.length → C.H <+: H → H0 <+: H →
      SpecR (σ := σ) (Pre (ctxH C H) s (tptParams.zip [cellA C pa, BitVec.ofNat 64 i, BitVec.ofNat 64 xs.length,
        BitVec.ofNat 64 d])) tptBody s (targetPinTys mode C.fe d (xs.drop i)) (Decl.PostU (ctxH C H)) := by
  intro f
  induction f with
  | zero =>
    intro i H s hf hi hp h0
    have hin : i = xs.length := by omega
    subst hin
    refine specR_prologue (Decl.postU_locals _) (tpt_none _ _) ?_
    have hal := blkAt_len_le (blkAt_mono hA h0)
    simp only [List.length_map] at hal
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hlw := nd_lt_iff xs.length xs.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, tptParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_length, targetPinTys]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H, List.prefix_refl _, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro i H s hf hi hp h0
    have hin : i < xs.length := by omega
    refine specR_prologue (Decl.postU_locals _) (tpt_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hal := blkAt_len_le (blkAt_mono hA h0)
    simp only [List.length_map] at hal
    have hlw := nd_lt_iff i xs.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, tptParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hin])
      (fun _ => ?_) (fun h => absurd h (by decide))
    rw [List.drop_eq_getElem_cons hin, targetPinTys]
    have hx := (blkAt_mono hA h0).2 i (by simp; omega)
    simp only [List.getElem_map] at hx
    refine UD.specR_heapLoadI' (C := ctxH C H) tptX _ (pa + 1 + i) _ hx (by decide)
      (by simp +decide [sev, Env.get, tptParams, ctxEnv]; exact cellA_mulIdx C pa i (by omega)) ?_
    have hokH := ctxOK_H hok H
    have hkH := kcodes_H hk H
    refine Big.specR_callKC (C := ctxH C H) tptR fI kParams [.const (BitVec.ofNat 64 checkFuel), vv tptD, vv tptX]
      (inferE (ctxH C H) fIB) [BitVec.ofNat 64 checkFuel, BitVec.ofNat 64 d, Enc.idxW xs[i]] (by decide) rfl
      (by decide) hkH.ei
      ⟨rfl, by simp +decide [sev, Env.get_cons, Env.get, tptParams, ctxEnv], by simp +decide [sev, Env.get_cons], trivial⟩
      (Comp.inferTop ra mode hokH hkH (allCodes_H hac H) hs s d hd xs[i]) (fun _ s1 H1 hp1 _ => ?_)
    have hp1' : H <+: H1 := hp1
    refine specR_congr (m' := targetPinTys mode C.fe d (xs.drop (i + 1)) >>= fun _ => pure ()) (by simp) ?_
    refine specR_callNIH (C := ctxH C H1) tptZ fTargetPinTys tptParams
      [vv tptA, .op .add [vv tptI, .const 1], vv tptN, vv tptD] tptBody
      [cellA C pa, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 xs.length, BitVec.ofNat 64 d] (by decide) rfl (by decide) hc
      ⟨by simp +decide [sev, Env.get_cons, Env.get, tptParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, tptParams, ctxEnv]; exact word_add1_eq i,
        by simp +decide [sev, Env.get_cons, Env.get, tptParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, tptParams, ctxEnv],
        trivial⟩
      (Decl.PostU (ctxH C H1)) (fun _ _ _ _ => True) (fun _ _ _ _ ⟨H', hp', hsr⟩ => ⟨H', hp', trivial, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu tptParams _ rfl hlk)
        (ih (i + 1) H1 s1 (by omega) (by omega) (hp.trans hp1') (h0.trans hp1')))
      (fun _ w s2 H2 hp2 _ => ?_)
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H2, hp1'.trans hp2, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

/-! ## `checkSpineAt` -/

def csaD := ofString "csa_d"
def csaT := ofString "csa_t"
def csaA := ofString "csa_a"
def csaI := ofString "csa_i"
def csaN := ofString "csa_n"
def csaTy := ofString "csa_ty"
def csaBd := ofString "csa_bd"
def csaX := ofString "csa_x"
def csaTa := ofString "csa_ta"
def csaB := ofString "csa_b"
def csaE := ofString "csa_e"
def csaZ := ofString "csa_z"
def fCheckSpineAt := ofString "checkSpineAt"

def csaParams : List MlS := [csaD, csaT, csaA, csaI, csaN]
def csaLocals : List MlS := gaaLocals ++ [csaTy, csaBd, csaX, csaTa, csaB, csaE, csaZ]

def csaBody : ProgHOL 64 := prologue csaLocals
  (.ite (.cmp .lower (vv csaI) (vv csaN))
    (.ite (tagIsE csaT 6)
      (.seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv csaT)) (.seq eViewP
      (.seq (.assign .local csaTy (.load .one (vv lRp)))
      (.seq (.assign .local csaBd (.load .one (.op .add [vv lRp, .const 8])))
      (.seq (.assign .local csaX (.load .one (.op .add [vv csaA, .op .add [.panop .mul [vv csaI, .const 8], .const 8]])))
      (.seq (.call (some (some (.local, csaTa), none)) fI [.const (BitVec.ofNat 64 checkFuel), vv csaD, vv csaX])
      (.seq (.call (some (some (.local, csaB), none)) fD [.const (BitVec.ofNat 64 checkFuel), vv csaD, vv csaTa, vv csaTy])
      (.ite (.cmp .equal (vv csaB) (.const 0)) hang
      (.seq (.call (some (some (.local, csaE), none)) fInst1F
          [.const (BitVec.ofNat 64 coreWalkFuel), vv csaBd, vv csaX, .const 0])
      (.seq (.call (some (some (.local, csaZ), none)) fCheckSpineAt
          [vv csaD, vv csaE, vv csaA, .op .add [vv csaI, .const 1], vv csaN])
        (.return (.const 0)))))))))))))
      hang)
    (.return (.const 0)))

/-- The code `checkSpineAt` runs besides the knot. -/
structure CSACodes (C : Ctx) : Prop where
  self : C.code.lookup fCheckSpineAt = some (csaParams.map (fun p => (p, ShapeHOL.one)), csaBody, .one)
  i1f : C.code.lookup fInst1F = some ([(pFu, .one), (pH, .one), (pV, .one), (pD, .one)], fastBody C, .one)
  ci : Codes C (ExI.body C)

section
variable {σ : Type}

theorem csa_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ csaLocals → (ctxEnv C ++ csaParams.zip vals).get x = none :=
  Knot.params_none C csaLocals csaParams vals (by decide) (by decide)

set_option maxHeartbeats 16000000 in
/-- **`checkSpineAt`** from argument `i`. -/
theorem csa_spec (mode : ConLeche.CheckMode) (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hs : C.side = false) (hk : KCodes C Comp.kBodies) (hac : Comp.AllCodes mode C) (hc : CSACodes C)
    (as : List EIdx) (pa d : Nat) (hd : d < 2 ^ 62) (H0 : List (BitVec 64)) (hA : BlkAt H0 pa (as.map Enc.idxW)) :
    ∀ f i (H : List (BitVec 64)) (s : AState) (t : EIdx), as.length - i = f → i ≤ as.length → C.H <+: H → H0 <+: H →
      SpecR (σ := σ) (Pre (ctxH C H) s (csaParams.zip [BitVec.ofNat 64 d, Enc.idxW t, cellA C pa, BitVec.ofNat 64 i,
        BitVec.ofNat 64 as.length])) csaBody s (checkSpineAt mode C.fe d t (as.drop i)) (Decl.PostU (ctxH C H)) := by
  intro f
  induction f with
  | zero =>
    intro i H s t hf hi hp h0
    have hin : i = as.length := by omega
    subst hin
    refine specR_prologue (Decl.postU_locals _) (csa_none _ _) ?_
    have hal := blkAt_len_le (blkAt_mono hA h0)
    simp only [List.length_map] at hal
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hlw := nd_lt_iff as.length as.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, csaParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_length, checkSpineAt]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H, List.prefix_refl _, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro i H s t hf hi hp h0
    have hin : i < as.length := by omega
    refine specR_prologue (Decl.postU_locals _) (csa_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hal := blkAt_len_le (blkAt_mono hA h0)
    simp only [List.length_map] at hal
    have hlw := nd_lt_iff i as.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, csaParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hin])
      (fun _ => ?_) (fun h => absurd h (by decide))
    rw [List.drop_eq_getElem_cons hin, checkSpineAt]
    obtain ⟨w, hw, hiff⟩ := sev_tagIs (ctxEnv (ctxH C H) ++ csaParams.zip [BitVec.ofNat 64 d, Enc.idxW t, cellA C pa,
      BitVec.ofNat 64 i, BitVec.ofNat 64 as.length]) csaT t (by simp +decide [Env.get, csaParams, ctxEnv]) 6 (by omega) (by omega)
    by_cases ht : t.tag = UInt32.ofNat 6
    case neg =>
      have hb : (t.tag == ETag.forallE) = false := by simp; intro e; exact ht e
      rw [hb]; simp only [Bool.false_eq_true, ite_false]
      exact specR_ifI _ w hw (fun e' => absurd (hiff.mp e') ht) (fun _ => specR_hangI)
    have hb : (t.tag == ETag.forallE) = true := by simp [ht]; rfl
    rw [hb]; simp only [ite_true]
    refine specR_ifI _ w hw (fun _ => ?_) (fun e' => absurd (hiff.mpr ht) (by simp [e']))
    refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [Env.get, csaParams, ctxEnv] <;> rfl) ?_
    refine specR_assignI lDh (vv csaT) (Enc.idxW t) (by decide) (by simp +decide [Env.get_cons, Env.get, csaParams, ctxEnv]) ?_
    refine specR_viewXI ConRon.Arena.viewBind projBind t (fun vw hvw => viewBind_run t (Or.inr ht) s vw hvw)
      (by simp) (by simp +decide <;> rfl) (by simp +decide [Env.get_cons, Env.get, csaParams, ctxEnv] <;> rfl) (by decide)
      (fun vw P htg hsh => ?_)
    obtain ⟨ty, b, hpb, hwv⟩ : ∃ ty b, projBind vw = some (ty, b) ∧ encEView vw = [Enc.idxW ty, Enc.idxW b] := by
      have htT : t.tag.toNat = 6 := by rw [ht]; simp
      rw [htT] at htg
      cases vw with
      | lam ty b => exact ⟨ty, b, rfl, rfl⟩
      | forallE ty b => exact ⟨ty, b, rfl, rfl⟩
      | _ => simp [ENodeView.tagN] at htg <;> omega
    rw [hpb]; simp only
    refine specR_loadI' csaTy (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW ty) (by decide) (by simp +decide [sev]) (by simp)
      (by rw [hwv]; exact wordsAt_mem0 _ _ _ _) ?_
    refine specR_loadI' csaBd _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW b) (by decide) (by simp +decide [sev, Env.get_cons]) rfl
      (by rw [hwv]; exact wordsAt_mem1 _ _ _ _ _) ?_
    refine specR_dropMem ?_
    have hx := (blkAt_mono hA h0).2 i (by simp; omega)
    simp only [List.getElem_map] at hx
    refine UD.specR_heapLoadI' (C := ctxH C H) csaX _ (pa + 1 + i) _ hx (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, csaParams, ctxEnv]; exact cellA_mulIdx C pa i (by omega)) ?_
    have hokH := ctxOK_H hok H
    have hkH := kcodes_H hk H
    refine Big.specR_callKC (C := ctxH C H) csaTa fI kParams [.const (BitVec.ofNat 64 checkFuel), vv csaD, vv csaX]
      (inferE (ctxH C H) fIB) [BitVec.ofNat 64 checkFuel, BitVec.ofNat 64 d, Enc.idxW as[i]] (by decide) rfl
      (by decide) hkH.ei
      ⟨rfl, by simp +decide [sev, Env.get_cons, Env.get, csaParams, ctxEnv], by simp +decide [sev, Env.get_cons], trivial⟩
      (Comp.inferTop ra mode hokH hkH (allCodes_H hac H) hs s d (by omega) as[i]) (fun ta s1 H1 hp1 _ => ?_)
    have hp1' : H <+: H1 := hp1
    have hok1 := ctxOK_H hok H1
    have hk1 := kcodes_H hk H1
    refine specR_callCB (C := ctxH C H1) csaB fD dParams
      [.const (BitVec.ofNat 64 checkFuel), vv csaD, vv csaTa, vv csaTy]
      (dE (ctxH C H1)) [BitVec.ofNat 64 checkFuel, BitVec.ofNat 64 d, Enc.idxW ta, Enc.idxW ty] (by decide) rfl
      (by decide) hk1.ed
      ⟨rfl, by simp +decide [sev, Env.get_cons, Env.get, csaParams, ctxEnv],
        by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], trivial⟩
      (Comp.defeqTop ra mode hok1 hk1 (allCodes_H hac H1) hs s1 d (by omega) ta ty) (fun bq s2 H2 hp2 _ => ?_)
    have hp2' : H1 <+: H2 := hp2
    cases bq
    · exact specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => specR_hangI) (fun h => absurd h (by decide))
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun h => absurd rfl h) (fun _ => ?_)
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, pure_bind]
    refine ILP.callE_spec (C := ctxH C H2) csaE fInst1F [pFu, pH, pV, pD]
      [.const (BitVec.ofNat 64 coreWalkFuel), vv csaBd, vv csaX, .const 0]
      (fastBody C) [BitVec.ofNat 64 coreWalkFuel, Enc.idxW b, Enc.idxW as[i], BitVec.ofNat 64 0] (by decide) rfl
      (by decide) hc.i1f ⟨rfl, by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], rfl, trivial⟩
      (fast_spec ra (ctxH C H2) (ctxOK_H hok H2) (by ctx_tr hc.ci) s2 coreWalkFuel b as[i] 0 (by decide) (by decide))
      (fun e1 s3 => ?_)
    have hp12 : H <+: H2 := hp1'.trans hp2'
    refine specR_congr (m' := checkSpineAt mode C.fe d e1 (as.drop (i + 1)) >>= fun _ => pure ()) (by simp) ?_
    refine specR_callNIH (C := ctxH C H2) csaZ fCheckSpineAt csaParams
      [vv csaD, vv csaE, vv csaA, .op .add [vv csaI, .const 1], vv csaN] csaBody
      [BitVec.ofNat 64 d, Enc.idxW e1, cellA C pa, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 as.length] (by decide) rfl
      (by decide) hc.self
      ⟨by simp +decide [sev, Env.get_cons, Env.get, csaParams, ctxEnv], by simp +decide [sev, Env.get_cons],
        by simp +decide [sev, Env.get_cons, Env.get, csaParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, csaParams, ctxEnv]; exact word_add1_eq i,
        by simp +decide [sev, Env.get_cons, Env.get, csaParams, ctxEnv], trivial⟩
      (Decl.PostU (ctxH C H2)) (fun _ _ _ _ => True) (fun _ _ _ _ ⟨H', hp', hsr⟩ => ⟨H', hp', trivial, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu csaParams _ rfl hlk)
        (ih (i + 1) H2 s3 e1 (by omega) (by omega) (hp.trans hp12) (h0.trans hp12)))
      (fun _ w s4 H4 hp4 _ => ?_)
    exact specR_returnI _ 0 rfl (fun tt htt => ⟨H4, hp12.trans hp4, sr_of_eq htt.sr rfl rfl rfl rfl⟩)

end


/-! ## `familyKeyCheck` -/

def fkcD := ofString "fkc_d"
def fkcC := ofString "fkc_c"
def fkcUs := ofString "fkc_us"
def fkcA := ofString "fkc_a"
def fkcN := ofString "fkc_n"
def fkcNl := ofString "fkc_nl"
def fkcW := ofString "fkc_w"
def fkcQ := ofString "fkc_q"
def fkcT := ofString "fkc_t"
def fkcTy := ofString "fkc_ty"
def fkcR := ofString "fkc_r"
def fkcLw := ofString "fkc_lw"
def fkcLb := ofString "fkc_lb"
def fkcTl := ofString "fkc_tl"
def fkcZ := ofString "fkc_z"
def fFamilyKeyCheck := ofString "familyKeyCheck"

def fkcParams : List MlS := [fkcD, fkcC, fkcUs, fkcA, fkcN]
def fkcLocals : List MlS := [fkcNl, fkcW, fkcQ, fkcT, fkcTy, fkcR, fkcLw, fkcLb, fkcTl, fkcZ,
  lCn, lSrc, lDst, lCi, lCz, lFl, lDh, lDt, lDg, lDi, lRp, lRn]

def fkcTail : ProgHOL 64 :=
  .seq (.assign .local fkcTy (.load .one (.op .add [vv fkcQ, .const 24])))
  (.seq (.call (some (some (.local, fkcR), none)) WC.fFs [vv fkcTy])
  (.ite (.cmp .equal (vv fkcR) (.const 0)) hang
  (.seq (.call (some (some (.local, fkcTl), none)) ILP.fInstLPF
      [.const (BitVec.ofNat 64 coreWalkFuel), vv fkcTy, vv fkcLb, vv fkcUs])
  (.seq (.call (some (some (.local, fkcZ), none)) fCheckSpineAt [vv fkcD, vv fkcTl, vv fkcA, .const 0, vv fkcN])
    (.return (.const 0))))))

def fkcInd (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local fkcLw (.load .one (.op .add [vv fkcQ, .const 16])))
  (envBlkCopyP C fkcLb fkcLw
    (.ite (.cmp .notEqual (vv lCn) (vv fkcNl)) hang fkcTail))

def fkcBody (C : Ctx) : ProgHOL 64 := prologue fkcLocals
  (.seq (.assign .local lDh (vv fkcUs)) (.seq (.assign .local lFl (vv lFls)) (.seq lsViewP
  (.seq (.assign .local fkcNl (vv lRn))
  (envFindP C fkcW (vv fkcC)
    (.ite (.cmp .equal (vv fkcW) (.const 0)) hang
    (.seq (.assign .local fkcQ (.op .sub [vv fkcW, .const 1]))
    (.seq (.assign .local fkcT (.load .one (vv fkcQ)))
    (.ite (.cmp .equal (vv fkcT) (.const 3)) (fkcInd C) hang)))))))))

/-- The code `familyKeyCheck` runs besides the knot. -/
structure FKCCodes (C : Ctx) : Prop where
  self : C.code.lookup fFamilyKeyCheck = some (fkcParams.map (fun p => (p, ShapeHOL.one)), fkcBody C, .one)
  mg : C.code.lookup fMemoGet = some ([(pG, .one), (pLen, .one)], memoGetBody, .one)
  mp : C.code.lookup fMemoProbe = some ([(pG, .one), (pLen, .one)], memoProbeBody, .one)
  fs : C.code.lookup WC.fFs = some ([(WC.fsT, ShapeHOL.one)], WC.fsBody, .one)
  pir : C.code.lookup ExM.fPir = some ([(pFu, .one), (pH, .one)], ExM.pirBody, .one)
  ilpf : C.code.lookup ILP.fInstLPF = some (ILP.ilpParams.map (fun p => (p, ShapeHOL.one)), ILP.ilpfBody C, .one)
  ilp : ILP.CodesILP C (ILP.ilpBody C)
  csa : CSACodes C

section
variable {σ : Type}

theorem fkc_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ fkcLocals → (ctxEnv C ++ fkcParams.zip vals).get x = none :=
  Knot.params_none C fkcLocals fkcParams vals (by decide) (by decide)

set_option maxHeartbeats 16000000 in
/-- **`familyKeyCheck`** (a former stored at a definition halts: the twin reduces it). -/
theorem fkc_spec (mode : ConLeche.CheckMode) (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hs : C.side = false) (hk : KCodes C Comp.kBodies) (hac : Comp.AllCodes mode C) (hc : FKCCodes C)
    (c : NIdx) (us : LsIdx) (ds : List EIdx) (pa d : Nat) (hd : d < 2 ^ 62) (H : List (BitVec 64))
    (hA : BlkAt H pa (ds.map Enc.idxW)) (s : AState) :
    SpecR (σ := σ) (Pre (ctxH C H) s (fkcParams.zip [BitVec.ofNat 64 d, Enc.idxW c, Enc.idxW us, cellA C pa,
      BitVec.ofNat 64 ds.length])) (fkcBody C) s (familyKeyCheck mode C.fe d c us ds) (Decl.PostU (ctxH C H)) := by
  refine specR_prologue (Decl.postU_locals _) (fkc_none _ _) ?_
  have hokH := ctxOK_H hok H
  refine specR_assignI lDh (vv fkcUs) (Enc.idxW us) (by decide) (by simp +decide [Env.get, fkcParams, ctxEnv]) ?_
  refine specR_assignI lFl (vv lFls) C.FLs (by decide) (by simp +decide [Env.get, fkcParams, ctxEnv] <;> rfl) ?_
  refine specR_lsviewPI us (by simp +decide) (by simp +decide <;> rfl)
    (by simp +decide [Env.get, fkcParams, ctxEnv] <;> rfl) ⟨by decide, by decide, by decide, by decide, by decide⟩
    (fun v0 P0 hv0 _ hlen0 => ?_)
  refine specR_assignI fkcNl (vv lRn) (BitVec.ofNat 64 (v0.map Enc.idxW).length) (by decide)
    (by simp +decide [sev, Env.get_cons]) ?_
  refine specR_atEntry fun t0 ht0 => ?_
  obtain ⟨vsL, hus⟩ := Option.isSome_iff_exists.mp (denoteLs_total' (sr_lswf ht0.sr) (by rw [hv0]; rfl))
  have hst := sr_stateOK ht0.sr
  have hcn := ht0.sr.cok.rn
  have hcl := ht0.sr.cok.rl
  have hcls := ht0.sr.cok.rls
  refine specR_dropMem ?_
  refine specR_envFindI hokH hc.mg hc.mp fkcW (vv fkcC) c (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, fkcParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, ctxEnv]) ?_
  have hrel := find_rel hokH c
  revert hrel
  show (match C.fe.find? c with
    | none => C.envM[c]? = none
    | some ci => ∃ o, C.envM[c]? = some (ecell C o) ∧ CIE C.EB C.EH o ci) → _
  unfold familyKeyCheck
  rcases hfind : C.fe.find? c with _ | ci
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
  refine specR_assignI fkcQ _ (ecell C o) (by decide) (by simp [sev, optWG]; exact ecell_succ_sub C o) ?_
  refine specR_envLoadI (C := ctxH C H) fkcT (vv fkcQ) o _ (by decide) (by simp; rfl) (UD.cie_tag hci) ?_
  cases ci
  case indInfo cvI capsI =>
    obtain ⟨hcv, -⟩ := id hci
    obtain ⟨-, ⟨wl, hwl, olp, rfl, hlpb⟩, hty⟩ := hcv
    obtain ⟨ks, hks⟩ := sr_lpDen ht.sr c _ hfind
    have hden := sr_tyDen ht.sr c _ hfind
    simp only [IConstantInfo.toConstantVal] at hks hden
    dsimp only
    refine specR_ifI _ 1 (by simp +decide [sev, UD.ciTag, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    refine specR_runBind (WC.viewLsLen_run us s v0 hv0) ?_
    unfold fkcInd
    refine specR_envLoadI (C := ctxH C H) fkcLw _ (o + 2) _ (by decide)
      (by simp +decide [sev, Env.get_cons]; exact ecell_addk C o 2) (by show C.EH[o + 2]? = _; simpa [Nat.add_assoc] using hwl) ?_
    refine specR_envBlkCopyI hokH fkcLb fkcLw olp (cvI.levelParams.map Enc.idxW)
      ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩ (by simp +decide [Env.get_cons]; rfl) hlpb
      (by simp +decide [Env.get_cons]; exact fkc_none _ _ lCz (by decide)) (by decide) (by decide)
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
      have hne : (v0.length != cvI.levelParams.length) = true := by simp [hl]
      simp only [hne, ite_true]
      refine specR_ifI _ 1 (by
          simp +decide [sev, Env.get_cons, List.length_map, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
          intro e; exact hl (hiff.mp e).symm)
        (fun _ => specR_hangI) (fun h => absurd h (by decide))
    have hne : (v0.length != cvI.levelParams.length) = false := by simp [hl]
    simp only [hne, Bool.false_eq_true, ite_false]
    refine specR_ifI _ 0 (by
        simp +decide [sev, Env.get_cons, List.length_map, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hl])
      (fun h => absurd rfl h) (fun _ => ?_)
    unfold fkcTail
    refine specR_envLoadI (C := ctxH C H4) fkcTy _ (o + 3) _ (by decide)
      (by simp +decide [sev, Env.get_cons]; exact ecell_addk C o 3) (by show C.EH[o + 3]? = _; simpa [Nat.add_assoc] using hty) ?_
    unfold familyTelescope formerDefHeaded
    simp only [bind_assoc]
    refine specR_callNIH (C := ctxH C H4) fkcR WC.fFs [WC.fsT] [vv fkcTy] WC.fsBody [Enc.idxW cvI.type] (by decide) rfl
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
    refine specR_callNIH (C := ctxH C H1) fkcTl ILP.fInstLPF ILP.ilpParams
      [.const (BitVec.ofNat 64 coreWalkFuel), vv fkcTy, vv fkcLb, vv fkcUs] (ILP.ilpfBody C)
      [BitVec.ofNat 64 coreWalkFuel, Enc.idxW cvI.type, cellA C o4, Enc.idxW us] (by decide) rfl (by decide) hc.ilpf
      ⟨rfl, by simp +decide [sev, Env.get_cons]; rfl, by simp +decide [sev, Env.get_cons]; rfl,
        by simp +decide [sev, Env.get_cons, Env.get, fkcParams, ctxEnv], trivial⟩
      (fun a w s' st => instLPFast coreWalkFuel cvI.levelParams us cvI.type s = .ok (a, s') ∧
        ILP.PostILP (ctxH C H1) a w s' st)
      (fun a w s' _ => instLPFast coreWalkFuel cvI.levelParams us cvI.type s = .ok (a, s') ∧ w = Enc.idxW a)
      (fun a w s' st ⟨hrun, H'', hp, hw, hsr⟩ => ⟨H'', hp, ⟨hrun, hw⟩, hsr⟩)
      (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu ILP.ilpParams _ rfl hlk)
        (ILP.ilpf_spec ra C hok hc.ilp coreWalkFuel CV.coreWalkFuel_lt o4 cvI.levelParams ks us vsL H1 s cvI.type
          hks hus hst hcn hcl hcls hden (blkAt_mono hb4 hp1'))))
      (fun tl w s2 H2 hp2 ⟨_, hw⟩ => ?_)
    subst hw
    have hp2' : H1 <+: H2 := hp2
    have hp02 : H <+: H2 := hp4'.trans (hp1'.trans hp2')
    refine specR_congr (m' := checkSpineAt mode C.fe d tl (ds.drop 0) >>= fun _ => pure ()) (by simp) ?_
    refine specR_callNIH (C := ctxH C H2) fkcZ fCheckSpineAt csaParams
      [vv fkcD, vv fkcTl, vv fkcA, .const 0, vv fkcN] csaBody
      [BitVec.ofNat 64 d, Enc.idxW tl, cellA C pa, BitVec.ofNat 64 0, BitVec.ofNat 64 ds.length] (by decide) rfl
      (by decide) hc.csa.self
      ⟨by simp +decide [sev, Env.get_cons, Env.get, fkcParams, ctxEnv], by simp +decide [sev, Env.get_cons],
        by simp +decide [sev, Env.get_cons, Env.get, fkcParams, ctxEnv], rfl,
        by simp +decide [sev, Env.get_cons, Env.get, fkcParams, ctxEnv], trivial⟩
      (Decl.PostU (ctxH C H2)) (fun _ _ _ _ => True) (fun _ _ _ _ ⟨H', hp', hsr⟩ => ⟨H', hp', trivial, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu csaParams _ rfl hlk)
        (csa_spec mode ra (ctxH C H) hokH hs (kcodes_H hk H) (allCodes_H hac H)
          ⟨hc.csa.self, by ctx_tr hc.csa.i1f, by ctx_tr hc.csa.ci⟩ ds pa d hd H hA
          ds.length 0 H2 s2 tl (by omega) (by omega) hp02 hp02))
      (fun _ w s3 H3 hp3 _ => ?_)
    exact specR_returnI _ 0 rfl (fun tt htt => ⟨H3, hp02.trans hp3, sr_of_eq htt.sr rfl rfl rfl rfl⟩)
  all_goals
    dsimp only
    refine specR_ifI _ 0 (by simp +decide [sev, UD.ciTag, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun h => absurd rfl h) (fun _ => ?_)
    exact specR_hangI

end


/-! ## `targetMajorPins` -/

def tmpR := ofString "tmp_r"
def tmpD := ofString "tmp_d"
def tmpMb := ofString "tmp_mb"
def tmpOa := ofString "tmp_oa"
def tmpPi := ofString "tmp_pi"
def tmpPl := ofString "tmp_pl"
def tmpPd := ofString "tmp_pd"
def tmpPn := ofString "tmp_pn"
def tmpZ1 := ofString "tmp_z1"
def tmpZ2 := ofString "tmp_z2"
def fTargetMajorPins := ofString "targetMajorPins"

def tmpParams : List MlS := [tmpR, tmpD]
def tmpLocals : List MlS := [tmpMb, tmpOa, tmpPi, tmpPl, tmpPd, tmpPn, tmpZ1, tmpZ2]

def tmpBody : ProgHOL 64 := prologue tmpLocals
  (.seq (.assign .local tmpMb (.load .one (.op .add [vv tmpR, .const 16])))
  (.ite (.cmp .notEqual (vv tmpMb) (.const 0)) (.return (.const 0))
  (.seq (.assign .local tmpOa (.load .one (.op .add [vv tmpR, .const 24])))
  (.seq (.assign .local tmpPi (.load .one (vv tmpOa)))
  (.seq (.assign .local tmpPl (.load .one (.op .add [vv tmpOa, .const 8])))
  (.seq (.assign .local tmpPd (.load .one (.op .add [vv tmpOa, .const 16])))
  (.seq (.assign .local tmpPn (.load .one (vv tmpPd)))
  (.seq (.call (some (some (.local, tmpZ1), none)) fTargetPinTys [vv tmpPd, .const 0, vv tmpPn, vv tmpD])
  (.seq (.call (some (some (.local, tmpZ2), none)) fFamilyKeyCheck [vv tmpD, vv tmpPi, vv tmpPl, vv tmpPd, vv tmpPn])
    (.return (.const 0)))))))))))

/-- The code `targetMajorPins` runs besides the knot. -/
structure TMPCodes (C : Ctx) : Prop where
  self : C.code.lookup fTargetMajorPins = some (tmpParams.map (fun p => (p, ShapeHOL.one)), tmpBody, .one)
  tpt : C.code.lookup fTargetPinTys = some (tptParams.map (fun p => (p, ShapeHOL.one)), tptBody, .one)
  fkc : FKCCodes C

section
variable {σ : Type}

theorem tmp_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ tmpLocals → (ctxEnv C ++ tmpParams.zip vals).get x = none :=
  Knot.params_none C tmpLocals tmpParams vals (by decide) (by decide)

set_option maxHeartbeats 8000000 in
/-- **`targetMajorPins`**: nothing at a member; an outside major's parameters typed at depth `d`, then its family at
the key. -/
theorem tmp_spec (mode : ConLeche.CheckMode) (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hs : C.side = false) (hk : KCodes C Comp.kBodies) (hac : Comp.AllCodes mode C) (hc : TMPCodes C)
    (m : TargetMajor) (o d : Nat) (hd : d < 2 ^ 62) (H : List (BitVec 64)) (hm : TMRep C H o m) (s : AState) :
    SpecR (σ := σ) (Pre (ctxH C H) s (tmpParams.zip [cellA C o, BitVec.ofNat 64 d])) tmpBody s
      (targetMajorPins mode C.fe d m) (Decl.PostU (ctxH C H)) := by
  refine specR_prologue (Decl.postU_locals _) (tmp_none _ _) ?_
  obtain ⟨oa, hoa, hind, hlv, ⟨od, hod, hds⟩, -, -, -, hmb, hmt⟩ := hm
  refine UD.specR_heapLoadI' (C := ctxH C H) tmpMb _ (o + 2) _ hmb (by decide)
    (by simp +decide [sev, Env.get, tmpParams, ctxEnv]; exact cellA_add_ofNat C o 2) ?_
  unfold targetMajorPins
  rcases hmm : m.member with _ | t
  case some =>
    have ht := hmt t hmm
    have hz : optNatW (some t) ≠ 0#64 := by
      simp only [optNatW]; intro e; have := congrArg BitVec.toNat e; simp at this; omega
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hz)
      (fun _ => ?_) (fun h => absurd h (by decide))
    exact specR_returnI _ 0 rfl (fun tt htt => ⟨H, List.prefix_refl _, sr_of_eq htt.sr rfl rfl rfl rfl⟩)
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, optNatW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
    (fun h => absurd rfl h) (fun _ => ?_)
  refine UD.specR_heapLoadI' (C := ctxH C H) tmpOa _ (o + 3) _ hoa (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, tmpParams, ctxEnv]; exact cellA_add_ofNat C o 3) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H) tmpPi (vv tmpOa) oa _ hind (by decide) (by simp +decide [sev, Env.get_cons]; rfl) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H) tmpPl _ (oa + 1) _ hlv (by decide)
    (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C oa) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H) tmpPd _ (oa + 2) _ hod (by decide)
    (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C oa 2) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H) tmpPn (vv tmpPd) od _ hds.1 (by decide)
    (by simp +decide [sev, Env.get_cons]; rfl) ?_
  have hokH := ctxOK_H hok H
  have hkH := kcodes_H hk H
  have hacH := allCodes_H hac H
  refine specR_congr (m' := targetPinTys mode C.fe d (m.ds.drop 0) >>= fun _ =>
    familyKeyCheck mode C.fe d m.ind m.lvls m.ds) (by simp) ?_
  refine specR_callNIH (C := ctxH C H) tmpZ1 fTargetPinTys tptParams
    [vv tmpPd, .const 0, vv tmpPn, vv tmpD] tptBody
    [cellA C od, BitVec.ofNat 64 0, BitVec.ofNat 64 m.ds.length, BitVec.ofNat 64 d] (by decide) rfl
    (by decide) hc.tpt
    ⟨by simp +decide [sev, Env.get_cons], rfl, by simp +decide [sev, Env.get_cons, List.length_map],
      by simp +decide [sev, Env.get_cons, Env.get, tmpParams, ctxEnv], trivial⟩
    (Decl.PostU (ctxH C H)) (fun _ _ _ _ => True)
    (fun (_ : Unit) (_ : BitVec 64) (_ : AState) (_ : PState σ) ⟨H', hp', hsr⟩ => ⟨H', hp', trivial, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu tptParams _ rfl hlk)
      (tpt_spec mode ra (ctxH C H) hokH hs hkH hacH hc.tpt m.ds od d (by omega) H hds
        m.ds.length 0 H s (by omega) (by omega) (List.prefix_refl _) (List.prefix_refl _)))
    (fun _ w s1 H1 hp1 _ => ?_)
  have hp1' : H <+: H1 := hp1
  refine specR_congr (m' := familyKeyCheck mode C.fe d m.ind m.lvls m.ds >>= fun _ => pure ()) (by simp) ?_
  refine specR_callNIH (C := ctxH C H1) tmpZ2 fFamilyKeyCheck fkcParams
    [vv tmpD, vv tmpPi, vv tmpPl, vv tmpPd, vv tmpPn] (fkcBody C)
    [BitVec.ofNat 64 d, Enc.idxW m.ind, Enc.idxW m.lvls, cellA C od, BitVec.ofNat 64 m.ds.length] (by decide) rfl
    (by decide) hc.fkc.self
    ⟨by simp +decide [sev, Env.get_cons, Env.get, tmpParams, ctxEnv], by simp +decide [sev, Env.get_cons],
      by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons],
      by simp +decide [sev, Env.get_cons, List.length_map], trivial⟩
    (Decl.PostU (ctxH C H1)) (fun _ _ _ _ => True)
    (fun (_ : Unit) (_ : BitVec 64) (_ : AState) (_ : PState σ) ⟨H', hp', hsr⟩ => ⟨H', hp', trivial, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu fkcParams _ rfl hlk)
      (fkc_spec mode ra C hok hs hk hac hc.fkc m.ind m.lvls m.ds od d hd H1 (blkAt_mono hds hp1') s1))
    (fun _ w s2 H2 hp2 _ => ?_)
  exact specR_returnI _ 0 rfl (fun tt htt => ⟨H2, hp1'.trans hp2, sr_of_eq htt.sr rfl rfl rfl rfl⟩)

end


/-! ## `familyKeyChecks` -/

def fksD := ofString "fks_d"
def fksUs := ofString "fks_us"
def fksA := ofString "fks_a"
def fksN := ofString "fks_n"
def fksC := ofString "fks_c"
def fksI := ofString "fks_i"
def fksM := ofString "fks_m"
def fksX := ofString "fks_x"
def fksZ1 := ofString "fks_z1"
def fksZ2 := ofString "fks_z2"
def fFamilyKeyChecks := ofString "familyKeyChecks"

def fksParams : List MlS := [fksD, fksUs, fksA, fksN, fksC, fksI, fksM]
def fksLocals : List MlS := [fksX, fksZ1, fksZ2]

def fksBody : ProgHOL 64 := prologue fksLocals
  (.ite (.cmp .lower (vv fksI) (vv fksM))
    (.seq (.assign .local fksX (.load .one (.op .add [vv fksC, .op .add [.panop .mul [vv fksI, .const 8], .const 8]])))
    (.seq (.call (some (some (.local, fksZ1), none)) fFamilyKeyCheck [vv fksD, vv fksX, vv fksUs, vv fksA, vv fksN])
    (.seq (.call (some (some (.local, fksZ2), none)) fFamilyKeyChecks
        [vv fksD, vv fksUs, vv fksA, vv fksN, vv fksC, .op .add [vv fksI, .const 1], vv fksM])
      (.return (.const 0)))))
    (.return (.const 0)))

/-- The code `familyKeyChecks` runs besides the knot. -/
structure FKSCodes (C : Ctx) : Prop where
  self : C.code.lookup fFamilyKeyChecks = some (fksParams.map (fun p => (p, ShapeHOL.one)), fksBody, .one)
  fkc : FKCCodes C

section
variable {σ : Type}

theorem fks_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ fksLocals → (ctxEnv C ++ fksParams.zip vals).get x = none :=
  Knot.params_none C fksLocals fksParams vals (by decide) (by decide)

set_option maxHeartbeats 8000000 in
/-- **`familyKeyChecks`** from name `i`: every family of `cs` at the key `(us, ds)`. -/
theorem fks_spec (mode : ConLeche.CheckMode) (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hs : C.side = false) (hk : KCodes C Comp.kBodies) (hac : Comp.AllCodes mode C) (hc : FKSCodes C)
    (us : LsIdx) (ds : List EIdx) (cs : List NIdx) (pa pc d : Nat) (hd : d < 2 ^ 62) (H0 : List (BitVec 64))
    (hA : BlkAt H0 pa (ds.map Enc.idxW)) (hC : BlkAt H0 pc (cs.map Enc.idxW)) :
    ∀ f i (H : List (BitVec 64)) (s : AState), cs.length - i = f → i ≤ cs.length → C.H <+: H → H0 <+: H →
      SpecR (σ := σ) (Pre (ctxH C H) s (fksParams.zip [BitVec.ofNat 64 d, Enc.idxW us, cellA C pa,
        BitVec.ofNat 64 ds.length, cellA C pc, BitVec.ofNat 64 i, BitVec.ofNat 64 cs.length])) fksBody s
        (familyKeyChecks mode C.fe d us ds (cs.drop i)) (Decl.PostU (ctxH C H)) := by
  intro f
  induction f with
  | zero =>
    intro i H s hf hi hp h0
    have hin : i = cs.length := by omega
    subst hin
    refine specR_prologue (Decl.postU_locals _) (fks_none _ _) ?_
    have hcl := blkAt_len_le (blkAt_mono hC h0)
    simp only [List.length_map] at hcl
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hlw := nd_lt_iff cs.length cs.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, fksParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_length, familyKeyChecks]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H, List.prefix_refl _, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro i H s hf hi hp h0
    have hin : i < cs.length := by omega
    refine specR_prologue (Decl.postU_locals _) (fks_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hcl := blkAt_len_le (blkAt_mono hC h0)
    simp only [List.length_map] at hcl
    have hlw := nd_lt_iff i cs.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, fksParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hin])
      (fun _ => ?_) (fun h => absurd h (by decide))
    rw [List.drop_eq_getElem_cons hin, familyKeyChecks]
    have hx := (blkAt_mono hC h0).2 i (by simp; omega)
    simp only [List.getElem_map] at hx
    refine UD.specR_heapLoadI' (C := ctxH C H) fksX _ (pc + 1 + i) _ hx (by decide)
      (by simp +decide [sev, Env.get, fksParams, ctxEnv]; exact cellA_mulIdx C pc i (by omega)) ?_
    refine specR_callNIH (C := ctxH C H) fksZ1 fFamilyKeyCheck fkcParams
      [vv fksD, vv fksX, vv fksUs, vv fksA, vv fksN] (fkcBody C)
      [BitVec.ofNat 64 d, Enc.idxW cs[i], Enc.idxW us, cellA C pa, BitVec.ofNat 64 ds.length] (by decide) rfl
      (by decide) hc.fkc.self
      ⟨by simp +decide [sev, Env.get_cons, Env.get, fksParams, ctxEnv], by simp +decide [sev, Env.get_cons],
        by simp +decide [sev, Env.get_cons, Env.get, fksParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, fksParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, fksParams, ctxEnv], trivial⟩
      (Decl.PostU (ctxH C H)) (fun _ _ _ _ => True)
      (fun (_ : Unit) (_ : BitVec 64) (_ : AState) (_ : PState σ) ⟨H', hp', hsr⟩ => ⟨H', hp', trivial, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu fkcParams _ rfl hlk)
        (fkc_spec mode ra C hok hs hk hac hc.fkc cs[i] us ds pa d hd H (blkAt_mono hA h0) s))
      (fun _ w s1 H1 hp1 _ => ?_)
    have hp1' : H <+: H1 := hp1
    refine specR_congr (m' := familyKeyChecks mode C.fe d us ds (cs.drop (i + 1)) >>= fun _ => pure ()) (by simp) ?_
    refine specR_callNIH (C := ctxH C H1) fksZ2 fFamilyKeyChecks fksParams
      [vv fksD, vv fksUs, vv fksA, vv fksN, vv fksC, .op .add [vv fksI, .const 1], vv fksM] fksBody
      [BitVec.ofNat 64 d, Enc.idxW us, cellA C pa, BitVec.ofNat 64 ds.length, cellA C pc, BitVec.ofNat 64 (i + 1),
        BitVec.ofNat 64 cs.length] (by decide) rfl (by decide) hc.self
      ⟨by simp +decide [sev, Env.get_cons, Env.get, fksParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, fksParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, fksParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, fksParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, fksParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, fksParams, ctxEnv]; exact word_add1_eq i,
        by simp +decide [sev, Env.get_cons, Env.get, fksParams, ctxEnv], trivial⟩
      (Decl.PostU (ctxH C H1)) (fun _ _ _ _ => True)
      (fun (_ : Unit) (_ : BitVec 64) (_ : AState) (_ : PState σ) ⟨H', hp', hsr⟩ => ⟨H', hp', trivial, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu fksParams _ rfl hlk)
        (ih (i + 1) H1 s1 (by omega) (by omega) (hp.trans hp1') (h0.trans hp1')))
      (fun _ w s2 H2 hp2 _ => ?_)
    exact specR_returnI _ 0 rfl (fun tt htt => ⟨H2, hp1'.trans hp2, sr_of_eq htt.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Ind
