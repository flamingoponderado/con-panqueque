import ConPanqueque.T.Ind.RecTyOpen
import ConPanqueque.T.Ind.ClassConst

/-!
# `recTyCheck`: a stored recursor type against the generated one, up to definitional equality

`rdaBody(sl, gl, j, k)`: the twin's `recDomsAt` over two linked variable lists (`ELink`), binder `j` on, `k` of them:
each pair's domains (`fvarTypeD`) defeq at depth `j` (the knot's `defeq`).
`rtcBody(s, g, lps, nl, n)`: the twin's `recTyCheck`: `s` closed (`streamClosed`), at the level parameters, resolving,
a type (inferred, a sort), both types opened `n` binders deep (`openPisAtFvars`, linked), the domains (`rda`), the
residues defeq at depth `n`. A failure hangs.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.Decl ConPanqueque.T.WC

/-! ## `recDomsAt` -/

def rdaS := ofString "rda_s"
def rdaG := ofString "rda_g"
def rdaJ := ofString "rda_j"
def rdaK := ofString "rda_k"
def rdaSv := ofString "rda_sv"
def rdaGv := ofString "rda_gv"
def rdaA := ofString "rda_a"
def rdaB := ofString "rda_b"
def rdaR := ofString "rda_r"
def rdaSn := ofString "rda_sn"
def rdaGn := ofString "rda_gn"
def fRda := ofString "recDomsAtL"

def rdaParams : List MlS := [rdaS, rdaG, rdaJ, rdaK]
def rdaLocals : List MlS := [rdaSv, rdaGv, rdaA, rdaB, rdaR, rdaSn, rdaGn]

def rdaBody : ProgHOL 64 := prologue rdaLocals
  (.ite (.cmp .equal (vv rdaK) (.const 0)) (.return (.const 0))
  (.ite (.cmp .equal (vv rdaS) (.const 0)) hang
  (.ite (.cmp .equal (vv rdaG) (.const 0)) hang
  (.seq (.assign .local rdaSv (.load .one (vv rdaS)))
  (.seq (.assign .local rdaGv (.load .one (vv rdaG)))
  (.seq (.call (some (some (.local, rdaA), none)) fFvt [vv rdaSv])
  (.seq (.call (some (some (.local, rdaB), none)) fFvt [vv rdaGv])
  (.seq (.call (some (some (.local, rdaR), none)) fD
      [.const (BitVec.ofNat 64 checkFuel), vv rdaJ, vv rdaA, vv rdaB])
  (.ite (.cmp .equal (vv rdaR) (.const 0)) Decl.rejectP
  (.seq (.assign .local rdaSn (.load .one (.op .add [vv rdaS, .const 8])))
  (.seq (.assign .local rdaGn (.load .one (.op .add [vv rdaG, .const 8])))
  (.seq (.call (some (some (.local, rdaR), none)) fRda
      [vv rdaSn, vv rdaGn, .op .add [vv rdaJ, .const 1], .op .sub [vv rdaK, .const 1]])
    (.return (.const 0))))))))))))))

section
variable {σ : Type}

theorem rda_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ rdaLocals → (ctxEnv C ++ rdaParams.zip vals).get x = none :=
  Knot.params_none C rdaLocals rdaParams vals (by decide) (by decide)

theorem getElem?_of_drop_cons {l : List EIdx} {j : Nat} {x : EIdx} {rest : List EIdx} (h : l.drop j = x :: rest) :
    l[j]? = some x ∧ l.drop (j + 1) = rest := by
  refine ⟨?_, ?_⟩
  · have : (l.drop j)[0]? = some x := by rw [h]; rfl
    rwa [List.getElem?_drop, Nat.add_zero] at this
  · rw [← List.drop_drop, h]; rfl

theorem getElem?_of_drop_nil {l : List EIdx} {j : Nat} (h : l.drop j = []) : l[j]? = none := by
  have : (l.drop j)[0]? = none := by rw [h]; rfl
  rwa [List.getElem?_drop, Nat.add_zero] at this

set_option maxHeartbeats 16000000 in
/-- **`recDomsAt`** from binder `j`, `k` binders, over linked lists. -/
theorem rda_spec (mode : ConLeche.CheckMode) (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hs : C.side = false) (hk : KCodes C Comp.kBodies) (hac : Comp.AllCodes mode C)
    (hc : C.code.lookup fRda = some (rdaParams.map (fun p => (p, ShapeHOL.one)), rdaBody, .one))
    (hcF : C.code.lookup fFvt = some ([(pH, .one)], ExM.fvtBody, .one))
    (sfvs gfvs : List EIdx) :
    ∀ k j (sw gw : BitVec 64) (H : List (BitVec 64)) (s : AState), j + k < 2 ^ 62 → C.H <+: H →
      ELink C.HB H sw (sfvs.drop j) → ELink C.HB H gw (gfvs.drop j) →
      SpecR (σ := σ) (Pre (ctxH C H) s (rdaParams.zip [sw, gw, BitVec.ofNat 64 j, BitVec.ofNat 64 k]))
        rdaBody s (recDomsAt mode C.fe sfvs gfvs j k) (Decl.PostU (ctxH C H)) := by
  intro k
  induction k with
  | zero =>
    intro j sw gw H s _ _ _ _
    refine specR_prologue (Decl.postU_locals _) (rda_none _ _) ?_
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, rdaParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    rw [recDomsAt]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H, List.prefix_refl _, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ k ih =>
    intro j sw gw H s hjk hpH hS hG
    refine specR_prologue (Decl.postU_locals _) (rda_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hne := ofNat_succ_ne k (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, rdaParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [recDomsAt]
    rcases hsd : sfvs.drop j with _ | ⟨sv, srest⟩
    · rw [hsd] at hS
      simp only [ELink] at hS
      subst hS
      exact specR_ifI _ 1 (by simp +decide [sev, Env.get, rdaParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => specR_hangI) (fun h => absurd h (by decide))
    rw [hsd] at hS
    obtain ⟨os, rfl, hos, swn, hosn, hS'⟩ := hS
    have hosl : os < H.length := (List.getElem?_eq_some_iff.mp hos).1
    have hne1 : cellA C os ≠ 0 := cellA_ne0 C hok os (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, rdaParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne1)
      (fun h => absurd rfl h) (fun _ => ?_)
    rcases hgd : gfvs.drop j with _ | ⟨gv, grest⟩
    · rw [hgd] at hG
      simp only [ELink] at hG
      subst hG
      exact specR_ifI _ 1 (by simp +decide [sev, Env.get, rdaParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => specR_hangI) (fun h => absurd h (by decide))
    rw [hgd] at hG
    obtain ⟨og, rfl, hog, gwn, hogn, hG'⟩ := hG
    have hogl : og < H.length := (List.getElem?_eq_some_iff.mp hog).1
    have hne2 : cellA C og ≠ 0 := cellA_ne0 C hok og (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, rdaParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne2)
      (fun h => absurd rfl h) (fun _ => ?_)
    obtain ⟨hsj, hsd'⟩ := getElem?_of_drop_cons hsd
    obtain ⟨hgj, hgd'⟩ := getElem?_of_drop_cons hgd
    rw [hsj, hgj]
    simp only [bind_assoc]
    refine UD.specR_heapLoadI' (C := ctxH C H) rdaSv (vv rdaS) os _ hos (by decide)
      (by simp +decide [sev, Env.get, rdaParams, ctxEnv]; rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) rdaGv (vv rdaG) og _ hog (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, rdaParams, ctxEnv]; rfl) ?_
    refine ILP.callE_spec (C := ctxH C H) rdaA fFvt [pH] [vv rdaSv] ExM.fvtBody [Enc.idxW sv] (by decide) rfl
      (by decide) hcF ⟨by simp +decide [sev, Env.get_cons], trivial⟩
      (ExM.fvt_spec (ctxH C H) s sv) (fun ta s1 => ?_)
    refine ILP.callE_spec (C := ctxH C H) rdaB fFvt [pH] [vv rdaGv] ExM.fvtBody [Enc.idxW gv] (by decide) rfl
      (by decide) hcF ⟨by simp +decide [sev, Env.get_cons], trivial⟩
      (ExM.fvt_spec (ctxH C H) s1 gv) (fun tb s2 => ?_)
    have hokH := ctxOK_H hok H
    have hkH := kcodes_H hk H
    refine specR_callCB (C := ctxH C H) rdaR fD dParams
      [.const (BitVec.ofNat 64 checkFuel), vv rdaJ, vv rdaA, vv rdaB]
      (dE (ctxH C H)) [BitVec.ofNat 64 checkFuel, BitVec.ofNat 64 j, Enc.idxW ta, Enc.idxW tb] (by decide) rfl
      (by decide) hkH.ed
      ⟨rfl, by simp +decide [sev, Env.get_cons, Env.get, rdaParams, ctxEnv],
        by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], trivial⟩
      (Comp.defeqTop ra mode hokH hkH (allCodes_H hac H) hs s2 j (by omega) ta tb) (fun b s3 H2 hp2 _ => ?_)
    refine specR_failIteF (c := b) _ (boolW (!b)) (by simp +decide [sev, Env.get_cons]; exact eqz_b b)
      (boolW_not_eq _) (boolW_not_ne _) (fun _ => ?_)
    have hp2' : H <+: H2 := hp2
    refine UD.specR_heapLoadI' (C := ctxH C H2) rdaSn _ (os + 1) _ (get_prefix hosn hp2') (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, rdaParams, ctxEnv]; exact cellA_add8 C os) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H2) rdaGn _ (og + 1) _ (get_prefix hogn hp2') (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, rdaParams, ctxEnv]; exact cellA_add8 C og) ?_
    refine specR_congr (m' := recDomsAt mode C.fe sfvs gfvs (j + 1) k >>= fun _ => pure ()) (by simp) ?_
    refine specR_callNIH (C := ctxH C H2) rdaR fRda rdaParams
      [vv rdaSn, vv rdaGn, .op .add [vv rdaJ, .const 1], .op .sub [vv rdaK, .const 1]] rdaBody
      [swn, gwn, BitVec.ofNat 64 (j + 1), BitVec.ofNat 64 k] (by decide) rfl (by decide) hc
      ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons],
        by simp +decide [sev, Env.get_cons, Env.get, rdaParams, ctxEnv]; exact word_add1_eq j,
        by simp +decide [sev, Env.get_cons, Env.get, rdaParams, ctxEnv]; exact Ex.ofNat_succ_sub_one _, trivial⟩
      (Decl.PostU (ctxH C H2)) (fun _ _ _ _ => True) (fun a w s' st ⟨H', hp', hsr⟩ => ⟨H', hp', trivial, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu rdaParams _ rfl hlk)
        (ih (j + 1) swn gwn H2 s3 (by omega) (hpH.trans hp2')
          (by rw [hsd']; exact eLink_mono hp2' _ _ hS') (by rw [hgd']; exact eLink_mono hp2' _ _ hG')))
      (fun _ w s4 H3 hp3 _ => ?_)
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H3, hp2'.trans hp3, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

/-! ## `recTyCheck` -/

def rtcS := ofString "rtc_s"
def rtcG := ofString "rtc_g"
def rtcL := ofString "rtc_l"
def rtcLn := ofString "rtc_ln"
def rtcN := ofString "rtc_n"
def rtcR := ofString "rtc_r"
def rtcX := ofString "rtc_x"
def rtcA := ofString "rtc_a"
def rtcB := ofString "rtc_b"
def rtcSl := ofString "rtc_sl"
def rtcGl := ofString "rtc_gl"
def rtcSr := ofString "rtc_sr"
def rtcGr := ofString "rtc_gr"
def fRtc := ofString "recTyCheck"

def rtcParams : List MlS := [rtcS, rtcG, rtcL, rtcLn, rtcN]
def rtcLocals : List MlS := [rtcR, rtcX, rtcA, rtcB, rtcSl, rtcGl, rtcSr, rtcGr]

def rtcBody : ProgHOL 64 := prologue rtcLocals
  (callR rtcR ExM.fLBB [.const (BitVec.ofNat 64 coreWalkFuel), .const 0, vv rtcS]
  (.ite (.cmp .equal (vv rtcR) (.const 0)) Decl.rejectP
  (callR rtcR ExM.fHasFvar [.const (BitVec.ofNat 64 coreWalkFuel), vv rtcS]
  (.ite (.cmp .notEqual (vv rtcR) (.const 0)) Decl.rejectP
  (callR rtcR ExM.fHasFvar [.const (BitVec.ofNat 64 coreWalkFuel), vv rtcG]
  (.ite (.cmp .notEqual (vv rtcR) (.const 0)) Decl.rejectP
  (callR rtcR fAt [vv rtcS, vv rtcL, vv rtcLn]
  (.ite (.cmp .equal (vv rtcR) (.const 0)) Decl.rejectP
  (callR rtcR fCrff [vv rtcS]
  (.ite (.cmp .equal (vv rtcR) (.const 0)) Decl.rejectP
  (callR rtcX fI [.const (BitVec.ofNat 64 checkFuel), .const 0, vv rtcS]
  (callR rtcX fEns [.const (BitVec.ofNat 64 checkFuel), .const 0, vv rtcX]
  (callR rtcA fOa [vv rtcN, vv rtcS, .const 0]
  (callR rtcB fOa [vv rtcN, vv rtcG, .const 0]
  (.ite (.cmp .equal (vv rtcA) (.const 0)) Decl.rejectP
  (.ite (.cmp .equal (vv rtcB) (.const 0)) Decl.rejectP
  (.seq (.assign .local rtcSl (.load .one (vv rtcA)))
  (.seq (.assign .local rtcGl (.load .one (vv rtcB)))
  (callR rtcX fRda [vv rtcSl, vv rtcGl, .const 0, vv rtcN]
  (.seq (.assign .local rtcSr (.load .one (.op .add [vv rtcA, .const 8])))
  (.seq (.assign .local rtcGr (.load .one (.op .add [vv rtcB, .const 8])))
  (callR rtcR fD [.const (BitVec.ofNat 64 checkFuel), vv rtcN, vv rtcSr, vv rtcGr]
  (.ite (.cmp .equal (vv rtcR) (.const 0)) Decl.rejectP (.return (.const 0)))))))))))))))))))))))))

structure RTCCodes (mode : ConLeche.CheckMode) (C : Ctx) : Prop where
  gcc : GCCCodes C
  k : KCodes C Comp.kBodies
  ac : Comp.AllCodes mode C
  oa : OACodes C
  fvt : C.code.lookup fFvt = some ([(pH, .one)], ExM.fvtBody, .one)
  rda : C.code.lookup fRda = some (rdaParams.map (fun p => (p, ShapeHOL.one)), rdaBody, .one)
  self : C.code.lookup fRtc = some (rtcParams.map (fun p => (p, ShapeHOL.one)), rtcBody, .one)

section
variable {σ : Type}

theorem rtc_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ rtcLocals → (ctxEnv C ++ rtcParams.zip vals).get x = none :=
  Knot.params_none C rtcLocals rtcParams vals (by decide) (by decide)

theorem bind_ite' {α β : Type} (c : Prop) [Decidable c] (x y : AM α) (f : α → AM β) :
    (if c then x else y) >>= f = if c then x >>= f else y >>= f := by split <;> rfl

set_option maxHeartbeats 32000000 in
/-- **`recTyCheck`**: the stored type `s` against the generated `g`, `n` binders deep, at the level parameters
`lps` (block `ol`, their names denoting at the floor). -/
theorem rtc_spec (mode : ConLeche.CheckMode) (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hs : C.side = false) (hc : RTCCodes mode C) (lps : List NIdx) (ol : Nat)
    (hb : BlkAt C.H ol (lps.map Enc.idxW)) (hlen : lps.length < 2 ^ 62) (ks : List ConLeche.Name)
    (hkl : ks.length = lps.length)
    (hks : ∀ j (hj : j < lps.length), denoteN C.St.ns lps[j] = some (ks[j]'(by omega)))
    (n : Nat) (hn : n < 2 ^ 56) (sT gT : EIdx) (s : AState) :
    SpecR (σ := σ) (Pre C s (rtcParams.zip [Enc.idxW sT, Enc.idxW gT, cellA C ol, BitVec.ofNat 64 lps.length,
      BitVec.ofNat 64 n])) rtcBody s (recTyCheck mode C.fe lps n sT gT) (Decl.PostU C) := by
  refine specR_prologue (Decl.postU_locals C) (rtc_none C _) ?_
  have hcg := hc.gcc
  unfold recTyCheck streamClosed
  simp only [bind_assoc, bind_ite', pure_bind]
  -- looseBVarsBoundedFast
  refine specR_callNIH (C := C) rtcR ExM.fLBB [pFu, ExM.pKb, pH]
    [.const (BitVec.ofNat 64 coreWalkFuel), .const 0, vv rtcS] ExM.lbbBody
    [BitVec.ofNat 64 coreWalkFuel, BitVec.ofNat 64 0, Enc.idxW sT] (by decide) rfl (by decide) hcg.hlbb
    ⟨rfl, rfl, (by simp +decide [Env.get, rtcParams, ctxEnv]), trivial⟩ (ExM.PostB C) (fun b w _ H' => H' = C.H ∧ w = boolW b)
    (fun b w s' st ⟨hw, hsr⟩ => ⟨C.H, List.prefix_refl _, ⟨rfl, by rw [hw]; cases b <;> rfl⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [pFu, ExM.pKb, pH] _ rfl hlk)
      (ExM.lbb_spec C hok hcg.hcB hcg.hbvb s coreWalkFuel 0 sT CV.coreWalkFuel_lt (by decide)))
    (fun b w s1 H1 hp1 ⟨eH1, hw⟩ => ?_)
  subst hw; subst H1
  refine specR_failIteF (c := b) _ (boolW (!b)) (by simp +decide [sev, Env.get]; exact eqz_b b)
    (boolW_not_eq _) (boolW_not_ne _) (fun _ => ?_)
  -- hasFvarFast, twice
  refine specR_callNIH (C := C) rtcR ExM.fHasFvar [pFu, pH]
    [.const (BitVec.ofNat 64 coreWalkFuel), vv rtcS] ExM.hasFvarBody
    [BitVec.ofNat 64 coreWalkFuel, Enc.idxW sT] (by decide) rfl (by decide) hcg.hhf
    ⟨rfl, (by simp +decide [Env.get, rtcParams, ctxEnv]), trivial⟩ (ExM.PostB C) (fun b w _ H' => H' = C.H ∧ w = boolW b)
    (fun b w s' st ⟨hw, hsr⟩ => ⟨C.H, List.prefix_refl _, ⟨rfl, by rw [hw]; cases b <;> rfl⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [pFu, pH] _ rfl hlk)
      (ExM.hasFvar_spec C hok hcg.hcF hcg.hfvb s1 coreWalkFuel sT CV.coreWalkFuel_lt))
    (fun h1 w s2 H2 hp2 ⟨eH2, hw⟩ => ?_)
  subst hw; subst H2
  refine specR_failIteT (c := h1) _ (boolW h1) (by simp +decide [sev, Env.get]; exact nez_b h1)
    (boolW_ne _) (boolW_eq _) (fun _ => ?_)
  refine specR_callNIH (C := C) rtcR ExM.fHasFvar [pFu, pH]
    [.const (BitVec.ofNat 64 coreWalkFuel), vv rtcG] ExM.hasFvarBody
    [BitVec.ofNat 64 coreWalkFuel, Enc.idxW gT] (by decide) rfl (by decide) hcg.hhf
    ⟨rfl, (by simp +decide [Env.get, rtcParams, ctxEnv]), trivial⟩ (ExM.PostB C) (fun b w _ H' => H' = C.H ∧ w = boolW b)
    (fun b w s' st ⟨hw, hsr⟩ => ⟨C.H, List.prefix_refl _, ⟨rfl, by rw [hw]; cases b <;> rfl⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [pFu, pH] _ rfl hlk)
      (ExM.hasFvar_spec C hok hcg.hcF hcg.hfvb s2 coreWalkFuel gT CV.coreWalkFuel_lt))
    (fun h2 w s3 H3 hp3 ⟨eH3, hw⟩ => ?_)
  subst hw; subst H3
  cases h2
  swap
  · exact specR_ifI _ 1 (by simp +decide [sev, Env.get, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => specR_rejectI) (fun h => absurd h (by decide))
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
    (fun h => absurd rfl h) (fun _ => ?_)
  simp only [Bool.not_false, ite_true]
  -- allLevelParamsDefined
  refine specR_atEntry fun t3 ht3 => ?_
  have hL : LpsAt (ctxH C C.H) s3 ol lps ks :=
    ⟨hb, hkl, fun j hj => denoteN_ext (hks j hj) ht3.sr.floor, hlen⟩
  refine specR_callNIH (C := ctxH C C.H) rtcR fAt atParams [vv rtcS, vv rtcL, vv rtcLn] atBody
    [Enc.idxW sT, cellA C ol, BitVec.ofNat 64 lps.length] (by decide) rfl (by decide) hcg.hat
    ⟨(by simp +decide [Env.get, rtcParams, ctxEnv]), (by simp +decide [Env.get, rtcParams, ctxEnv]),
      by simp +decide [Env.get, rtcParams, ctxEnv], trivial⟩ (PostB (ctxH C C.H)) (fun b w _ _ => w = boolW b)
    (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu atParams _ rfl hlk)
      (at_spec (ctxH C C.H) (ctxOK_H hok C.H) (by ctx_tr hcg.hal) s3 sT hL))
    (fun b4 w s4 H4 hp4 hw => ?_)
  subst hw
  refine specR_failIteF (c := b4) _ (boolW (!b4)) (by simp +decide [sev, Env.get]; exact eqz_b _)
    (boolW_not_eq _) (boolW_not_ne _) (fun _ => ?_)
  -- constsResolveFFast
  have hp4' : C.H <+: H4 := hp4
  have hok4 := ctxOK_H hok H4
  refine specR_callNIH (C := ctxH C H4) rtcR fCrff [crffE] [vv rtcS] crffBody [Enc.idxW sT] (by decide) rfl
    (by decide) hcg.hcrff ⟨(by simp +decide [Env.get, rtcParams, ctxEnv]), trivial⟩ (PostB (ctxH C H4))
    (fun b w _ _ => w = boolW b)
    (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [crffE] _ rfl hlk)
      (crff_spec (ctxH C H4) hok4 (by ctx_tr hcg.hcrf) s4 sT))
    (fun b5 w s5 H5 hp5 hw => ?_)
  subst hw
  refine specR_failIteF (c := b5) _ (boolW (!b5)) (by simp +decide [sev, Env.get]; exact eqz_b _)
    (boolW_not_eq _) (boolW_not_ne _) (fun _ => ?_)
  -- inferType, ensureSort
  have hp5' : C.H <+: H5 := hp4'.trans hp5
  have hok5 := ctxOK_H hok H5
  have hk5 := kcodes_H hc.k H5
  have hac5 := allCodes_H hc.ac H5
  refine Big.specR_callKC (C := ctxH C H5) rtcX fI kParams [.const (BitVec.ofNat 64 checkFuel), .const 0, vv rtcS]
    (inferE (ctxH C H5) fIB) [BitVec.ofNat 64 checkFuel, BitVec.ofNat 64 0, Enc.idxW sT] (by decide) rfl
    (by decide) hk5.ei ⟨rfl, rfl, by simp +decide [sev, Env.get, rtcParams, ctxEnv], trivial⟩
    (Comp.inferTop ra mode hok5 hk5 hac5 hs s5 0 (by decide) sT)
    (fun st s6 H6 hp6 _ => ?_)
  have hp6' : C.H <+: H6 := hp5'.trans hp6
  have hok6 := ctxOK_H hok H6
  refine specR_callNIH (C := ctxH C H6) rtcX fEns kParams [.const (BitVec.ofNat 64 checkFuel), .const 0, vv rtcX]
    ensBody [BitVec.ofNat 64 checkFuel, BitVec.ofNat 64 0, Enc.idxW st] (by decide) rfl (by decide) hcg.hens
    ⟨rfl, rfl, by simp [sev, Env.get], trivial⟩ (PostLH (ctxH C H6)) (fun _ _ _ _ => True)
    (fun u w s' st' ⟨H', hp', _, hsr, _⟩ => ⟨H', hp', trivial, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu kParams _ rfl hlk)
      (ens_top ra mode hok6 (kcodes_H hc.k H6) (allCodes_H hc.ac H6) hs s6 st))
    (fun u w s7 H7 hp7 _ => ?_)
  have hp7' : C.H <+: H7 := hp6'.trans hp7
  -- the two telescopes
  refine specR_callNIH (C := ctxH C H7) rtcA fOa oaParams [vv rtcN, vv rtcS, .const 0] (oaBody C)
    [BitVec.ofNat 64 n, Enc.idxW sT, BitVec.ofNat 64 0] (by decide) rfl (by decide) hc.oa.self
    ⟨by simp +decide [sev, Env.get, rtcParams, ctxEnv], by simp +decide [sev, Env.get, rtcParams, ctxEnv], rfl, trivial⟩
    (PostOA (ctxH C H7)) (fun o w _ H' => (o = none → w = 0) ∧ ∀ fvs e', o = some (fvs, e') → ∃ ob wl,
      w = cellA C ob ∧ H'[ob]? = some wl ∧ H'[ob + 1]? = some (Enc.idxW e') ∧ ELink C.HB H' wl fvs)
    (fun o w s' st ⟨H', hp', hsr, h1, h2⟩ => ⟨H', hp', ⟨h1, h2⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu oaParams _ rfl hlk)
      (oa_spec ra C hok hc.oa n sT 0 H7 s7 hp7' (by omega) (by omega)))
    (fun so wa s8 H8 hp8 ⟨hna, hsa⟩ => ?_)
  have hp8' : C.H <+: H8 := hp7'.trans hp8
  refine specR_callNIH (C := ctxH C H8) rtcB fOa oaParams [vv rtcN, vv rtcG, .const 0] (oaBody C)
    [BitVec.ofNat 64 n, Enc.idxW gT, BitVec.ofNat 64 0] (by decide) rfl (by decide) hc.oa.self
    ⟨by simp +decide [sev, Env.get, rtcParams, ctxEnv], by simp +decide [sev, Env.get, rtcParams, ctxEnv], rfl, trivial⟩
    (PostOA (ctxH C H8)) (fun o w _ H' => (o = none → w = 0) ∧ ∀ fvs e', o = some (fvs, e') → ∃ ob wl,
      w = cellA C ob ∧ H'[ob]? = some wl ∧ H'[ob + 1]? = some (Enc.idxW e') ∧ ELink C.HB H' wl fvs)
    (fun o w s' st ⟨H', hp', hsr, h1, h2⟩ => ⟨H', hp', ⟨h1, h2⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu oaParams _ rfl hlk)
      (oa_spec ra C hok hc.oa n gT 0 H8 s8 hp8' (by omega) (by omega)))
    (fun go wb s9 H9 hp9 ⟨hnb, hsb⟩ => ?_)
  have hp9' : H8 <+: H9 := hp9
  refine specR_fact (fun t ht' => inv_heapLen ht') (fun hHN9 => ?_)
  have hHN9' : H9.length ≤ C.HN := hHN9
  rcases so with _ | ⟨sfvs, srest⟩
  · rw [hna rfl]
    exact specR_ifI _ 1 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => specR_rejectI) (fun h => absurd h (by decide))
  obtain ⟨oba, wla, rfl, hoba, hoba1, hla⟩ := hsa sfvs srest rfl
  have hobal : oba < H9.length := by
    have := (List.getElem?_eq_some_iff.mp hoba).1; have := hp9'.length_le; omega
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact cellA_ne0 C hok oba (by omega))
    (fun h => absurd rfl h) (fun _ => ?_)
  rcases go with _ | ⟨gfvs, grest⟩
  · rw [hnb rfl]
    exact specR_ifI _ 1 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => specR_rejectI) (fun h => absurd h (by decide))
  obtain ⟨obb, wlb, rfl, hobb, hobb1, hlb⟩ := hsb gfvs grest rfl
  have hobbl : obb < H9.length := (List.getElem?_eq_some_iff.mp hobb).1
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact cellA_ne0 C hok obb (by omega))
    (fun h => absurd rfl h) (fun _ => ?_)
  simp only [recTyOpened]
  refine UD.specR_heapLoadI' (C := ctxH C H9) rtcSl (vv rtcA) oba _ (get_prefix hoba hp9') (by decide)
    (by simp +decide [sev, Env.get]; rfl) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H9) rtcGl (vv rtcB) obb _ hobb (by decide)
    (by simp +decide [sev, Env.get]; rfl) ?_
  -- the domains
  refine specR_callNIH (C := ctxH C H9) rtcX fRda rdaParams [vv rtcSl, vv rtcGl, .const 0, vv rtcN] rdaBody
    [wla, wlb, BitVec.ofNat 64 0, BitVec.ofNat 64 n] (by decide) rfl (by decide) hc.rda
    ⟨by simp +decide [sev, Env.get], by simp +decide [sev, Env.get], rfl,
      by simp +decide [sev, Env.get, rtcParams, ctxEnv], trivial⟩
    (Decl.PostU (ctxH C H9)) (fun _ _ _ _ => True) (fun a w s' st ⟨H', hp', hsr⟩ => ⟨H', hp', trivial, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu rdaParams _ rfl hlk)
      (rda_spec mode ra C hok hs hc.k hc.ac hc.rda hc.fvt sfvs gfvs n 0 wla wlb H9 s9 (by omega) (hp8'.trans hp9')
        (by simpa using eLink_mono hp9' _ _ hla) (by simpa using hlb)))
    (fun _ w s10 H10 hp10 _ => ?_)
  have hp10' : H9 <+: H10 := hp10
  refine UD.specR_heapLoadI' (C := ctxH C H10) rtcSr _ (oba + 1) _ (get_prefix hoba1 (hp9'.trans hp10')) (by decide)
    (by simp +decide [sev, Env.get]; exact cellA_add8 C oba) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H10) rtcGr _ (obb + 1) _ (get_prefix hobb1 hp10') (by decide)
    (by simp +decide [sev, Env.get]; exact cellA_add8 C obb) ?_
  -- the residues
  have hok10 := ctxOK_H hok H10
  have hk10 := kcodes_H hc.k H10
  refine specR_callCB (C := ctxH C H10) rtcR fD dParams
    [.const (BitVec.ofNat 64 checkFuel), vv rtcN, vv rtcSr, vv rtcGr]
    (dE (ctxH C H10)) [BitVec.ofNat 64 checkFuel, BitVec.ofNat 64 n, Enc.idxW srest, Enc.idxW grest] (by decide) rfl
    (by decide) hk10.ed
    ⟨rfl, by simp +decide [sev, Env.get, rtcParams, ctxEnv], by simp +decide [sev, Env.get], by simp +decide [sev, Env.get], trivial⟩
    (Comp.defeqTop ra mode hok10 hk10 (allCodes_H hc.ac H10) hs s10 n (by omega) srest grest)
    (fun b11 s11 H11 hp11 _ => ?_)
  refine specR_failIteF (c := b11) _ (boolW (!b11)) (by simp +decide [sev, Env.get]; exact eqz_b b11)
    (boolW_not_eq _) (boolW_not_ne _) (fun _ => ?_)
  exact specR_returnI _ 0 rfl (fun t ht => ⟨H11, hp10'.trans hp11 |> (hp9'.trans ·) |> (hp8'.trans ·),
    sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

/-! ## `unless s == g do recTyCheck …` -/

theorem cellA_inj' (C : Ctx) (hok : CtxOK C) {o1 o2 : Nat} (h1 : o1 < C.HN) (h2 : o2 < C.HN)
    (e : cellA C o1 = cellA C o2) : o1 = o2 := by
  have hlay := hok.heapLay
  have hhi := hok.heapHigh
  have := congrArg BitVec.toNat e; simp [cellA, BitVec.toNat_add] at this; omega

theorem eblk_unique {H : List (BitVec 64)} {o : Nat} {xs ys : List (BitVec 64)} (hx : EBlk H o xs) (hy : EBlk H o ys)
    (hxl : xs.length < 2 ^ 64) (hyl : ys.length < 2 ^ 64) : xs = ys := by
  have hl : xs.length = ys.length := by
    have := hx.1.symm.trans hy.1
    simp only [Option.some.injEq] at this
    have := congrArg BitVec.toNat this; simp at this
    omega
  refine List.ext_getElem hl (fun i h1 h2 => ?_)
  have := (hx.2 i h1).symm.trans (hy.2 i h2)
  simpa using this

def rtqS := ofString "rtq_s"
def rtqG := ofString "rtq_g"
def rtqLg := ofString "rtq_lg"
def rtqLr := ofString "rtq_lr"
def rtqMi := ofString "rtq_mi"
def rtqLn := ofString "rtq_ln"
def rtqO := ofString "rtq_o"
def rtqX := ofString "rtq_x"
def fRtq := ofString "recTyCompare"

def rtqParams : List MlS := [rtqS, rtqG, rtqLg, rtqLr, rtqMi]
def rtqLocals : List MlS := [rtqLn, rtqO, rtqX]

/-- The types hash-cons equal, else the generated type's level-parameter block the record's (a hang otherwise), the
major index below `2^55`, and `recTyCheck` at `mI + 1` binders. -/
def rtqBody : ProgHOL 64 := prologue rtqLocals
  (.ite (.cmp .equal (vv rtqS) (vv rtqG)) (.return (.const 0))
  (.ite (.cmp .notEqual (vv rtqLg) (vv rtqLr)) hang
  (guardP rtqMi 55
  (.seq (.assign .local rtqLn (.load .one (vv rtqLg)))
  (callR rtqX fRtc [vv rtqS, vv rtqG, vv rtqLg, vv rtqLn, .op .add [vv rtqMi, .const 1]]
    (.return (.const 0)))))))

structure RTQCodes (mode : ConLeche.CheckMode) (C : Ctx) : Prop where
  rtc : RTCCodes mode C
  self : C.code.lookup fRtq = some (rtqParams.map (fun p => (p, ShapeHOL.one)), rtqBody, .one)

section
variable {σ : Type}

theorem rtq_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ rtqLocals → (ctxEnv C ++ rtqParams.zip vals).get x = none :=
  Knot.params_none C rtqLocals rtqParams vals (by decide) (by decide)

set_option maxHeartbeats 16000000 in
/-- **The stored type against the generated one**: `unless s == g do recTyCheck …` at the generated constant's
level parameters (block word `wg`), which must be the record's (block word `wr`, names denoting). -/
theorem rtq_spec (mode : ConLeche.CheckMode) (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hs : C.side = false) (hc : RTQCodes mode C) (lpsG lpsR : List NIdx) (wg wr : BitVec 64)
    (hG : ENList C.HB C.H wg lpsG) (hR : ENList C.HB C.H wr lpsR) (hlen : lpsR.length < 2 ^ 59)
    (ks : List ConLeche.Name) (hkl : ks.length = lpsR.length)
    (hks : ∀ j (hj : j < lpsR.length), denoteN C.St.ns lpsR[j] = some (ks[j]'(by omega)))
    (mI : Nat) (hmI : mI < 2 ^ 63) (sT gT : EIdx) (s : AState) :
    SpecR (σ := σ) (Pre C s (rtqParams.zip [Enc.idxW sT, Enc.idxW gT, wg, wr, BitVec.ofNat 64 mI])) rtqBody s
      (unless sT == gT do recTyCheck mode C.fe lpsG (mI + 1) sT gT) (Decl.PostU C) := by
  refine specR_prologue (Decl.postU_locals C) (rtq_none C _) ?_
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
  have hHN' : C.H.length ≤ C.HN := hHN
  by_cases he : sT = gT
  · subst he
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, rtqParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    simp only [beq_self_eq_true]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨C.H, List.prefix_refl _, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  refine specR_ifI _ 0 (by
      simp +decide [sev, Env.get, rtqParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
      exact fun h => he (Enc.idxW_inj h)) (fun h => absurd rfl h) (fun _ => ?_)
  have hne : (sT == gT) = false := by simpa using he
  simp only [hne]
  by_cases hw : wg = wr
  swap
  · exact specR_ifI _ 1 (by simp +decide [sev, Env.get, rtqParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hw)
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get, rtqParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hw])
    (fun h => absurd rfl h) (fun _ => ?_)
  subst hw
  obtain ⟨og, hog, hbg⟩ := enlist_cell hG
  obtain ⟨orr, hor, hbr⟩ := enlist_cell hR
  have hogl : og < C.H.length := (List.getElem?_eq_some_iff.mp hbg.1).1
  have horl : orr < C.H.length := (List.getElem?_eq_some_iff.mp hbr.1).1
  have e1 : og = orr := cellA_inj' C hok (by omega) (by omega) (hog.symm.trans hor)
  subst e1
  have hlay := hok.heapLay
  have hgl := blkAt_len_le (show BlkAt C.H og (lpsG.map Enc.idxW) from hbg)
  have hrl := blkAt_len_le (show BlkAt C.H og (lpsR.map Enc.idxW) from hbr)
  simp only [List.length_map] at hgl hrl
  have heq : lpsG = lpsR := Enc.map_inj (fun a b h => Enc.idxW_inj h) _ _
    (eblk_unique hbg hbr (by simp; omega) (by simp; omega))
  subst heq
  refine specR_guardI rtqMi mI 55 (by decide) (by simp +decide [Env.get, rtqParams, ctxEnv]) (by omega)
    (fun hm55 => ?_)
  refine UD.specR_heapLoadI' (C := C) rtqLn (vv rtqLg) og _ hbg.1 (by decide)
    (by simp +decide [sev, Env.get, rtqParams, ctxEnv]; exact hog) ?_
  refine specR_congr (m' := recTyCheck mode C.fe lpsG (mI + 1) sT gT >>= fun _ => pure ()) (by simp) ?_
  refine specR_callNIH (C := C) rtqX fRtc rtcParams
    [vv rtqS, vv rtqG, vv rtqLg, vv rtqLn, .op .add [vv rtqMi, .const 1]] rtcBody
    [Enc.idxW sT, Enc.idxW gT, cellA C og, BitVec.ofNat 64 lpsG.length, BitVec.ofNat 64 (mI + 1)]
    (by decide) rfl (by decide) hc.rtc.self
    ⟨by simp +decide [sev, Env.get, rtqParams, ctxEnv], by simp +decide [sev, Env.get, rtqParams, ctxEnv],
      by simp +decide [sev, Env.get, rtqParams, ctxEnv]; exact hog, by simp +decide [sev, Env.get],
      by simp +decide [sev, Env.get, rtqParams, ctxEnv]; exact word_add1_eq mI, trivial⟩
    (Decl.PostU C) (fun _ _ _ _ => True) (fun a w s' st ⟨H', hp', hsr⟩ => ⟨H', hp', trivial, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu rtcParams _ rfl hlk)
      (rtc_spec mode ra C hok hs hc.rtc lpsG og hbg (by omega) ks hkl hks (mI + 1) (by omega) sT gT s))
    (fun _ w s1 H1 hp1 _ => ?_)
  exact specR_returnI _ 0 rfl (fun t ht => ⟨H1, hp1, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

/-! ## `unless s == g do ruleAgree …` -/

def ragS := ofString "rag_s"
def ragG := ofString "rag_g"
def ragLg := ofString "rag_lg"
def ragLr := ofString "rag_lr"
def ragLn := ofString "rag_ln"
def ragR := ofString "rag_r"
def ragTs := ofString "rag_ts"
def ragTg := ofString "rag_tg"
def fRag := ofString "ruleAgreeU"

def ragParams : List MlS := [ragS, ragG, ragLg, ragLr]
def ragLocals : List MlS := [ragLn, ragR, ragTs, ragTg]

/-- A rule's right-hand side `s` against the generated `g`: hash-cons equal, else (the generated constant's
level-parameter block the record's) closed, at the level parameters, resolving, both inferred, their types defeq,
and they defeq. A failure hangs. -/
def ragBody : ProgHOL 64 := prologue ragLocals
  (.ite (.cmp .equal (vv ragS) (vv ragG)) (.return (.const 0))
  (.ite (.cmp .notEqual (vv ragLg) (vv ragLr)) hang
  (.seq (.assign .local ragLn (.load .one (vv ragLg)))
  (callR ragR ExM.fLBB [.const (BitVec.ofNat 64 coreWalkFuel), .const 0, vv ragS]
  (.ite (.cmp .equal (vv ragR) (.const 0)) Decl.rejectP
  (callR ragR ExM.fHasFvar [.const (BitVec.ofNat 64 coreWalkFuel), vv ragS]
  (.ite (.cmp .notEqual (vv ragR) (.const 0)) Decl.rejectP
  (callR ragR ExM.fHasFvar [.const (BitVec.ofNat 64 coreWalkFuel), vv ragG]
  (.ite (.cmp .notEqual (vv ragR) (.const 0)) Decl.rejectP
  (callR ragR fAt [vv ragS, vv ragLg, vv ragLn]
  (.ite (.cmp .equal (vv ragR) (.const 0)) Decl.rejectP
  (callR ragR fCrff [vv ragS]
  (.ite (.cmp .equal (vv ragR) (.const 0)) Decl.rejectP
  (callR ragTs fI [.const (BitVec.ofNat 64 checkFuel), .const 0, vv ragS]
  (callR ragTg fI [.const (BitVec.ofNat 64 checkFuel), .const 0, vv ragG]
  (callR ragR fD [.const (BitVec.ofNat 64 checkFuel), .const 0, vv ragTs, vv ragTg]
  (.ite (.cmp .equal (vv ragR) (.const 0)) Decl.rejectP
  (callR ragR fD [.const (BitVec.ofNat 64 checkFuel), .const 0, vv ragS, vv ragG]
  (.ite (.cmp .equal (vv ragR) (.const 0)) Decl.rejectP (.return (.const 0)))))))))))))))))))))

structure RAGCodes (mode : ConLeche.CheckMode) (C : Ctx) : Prop where
  gcc : GCCCodes C
  k : KCodes C Comp.kBodies
  ac : Comp.AllCodes mode C
  self : C.code.lookup fRag = some (ragParams.map (fun p => (p, ShapeHOL.one)), ragBody, .one)

section
variable {σ : Type}

theorem rag_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ ragLocals → (ctxEnv C ++ ragParams.zip vals).get x = none :=
  Knot.params_none C ragLocals ragParams vals (by decide) (by decide)

set_option maxHeartbeats 32000000 in
/-- **A rule's right-hand side against the generated one**: `unless s == g do ruleAgree …` at the generated
constant's level parameters (block word `wg`), which must be the record's (block word `wr`, names denoting). -/
theorem rag_spec (mode : ConLeche.CheckMode) (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hs : C.side = false) (hc : RAGCodes mode C) (lpsG lpsR : List NIdx) (wg wr : BitVec 64)
    (hG : ENList C.HB C.H wg lpsG) (hR : ENList C.HB C.H wr lpsR) (hlen : lpsR.length < 2 ^ 59)
    (ks : List ConLeche.Name) (hkl : ks.length = lpsR.length)
    (hks : ∀ j (hj : j < lpsR.length), denoteN C.St.ns lpsR[j] = some (ks[j]'(by omega)))
    (sT gT : EIdx) (s : AState) :
    SpecR (σ := σ) (Pre C s (ragParams.zip [Enc.idxW sT, Enc.idxW gT, wg, wr])) ragBody s
      (unless sT == gT do ruleAgree mode C.fe lpsG sT gT) (Decl.PostU C) := by
  refine specR_prologue (Decl.postU_locals C) (rag_none C _) ?_
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
  have hHN' : C.H.length ≤ C.HN := hHN
  have hcg := hc.gcc
  by_cases he : sT = gT
  · subst he
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ragParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    simp only [beq_self_eq_true]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨C.H, List.prefix_refl _, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  refine specR_ifI _ 0 (by
      simp +decide [sev, Env.get, ragParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
      exact fun h => he (Enc.idxW_inj h)) (fun h => absurd rfl h) (fun _ => ?_)
  have hne : (sT == gT) = false := by simpa using he
  simp only [hne]
  by_cases hw : wg = wr
  swap
  · exact specR_ifI _ 1 (by simp +decide [sev, Env.get, ragParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hw)
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ragParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hw])
    (fun h => absurd rfl h) (fun _ => ?_)
  subst hw
  obtain ⟨og, hog, hbg⟩ := enlist_cell hG
  obtain ⟨orr, hor, hbr⟩ := enlist_cell hR
  have hogl : og < C.H.length := (List.getElem?_eq_some_iff.mp hbg.1).1
  have horl : orr < C.H.length := (List.getElem?_eq_some_iff.mp hbr.1).1
  have e1 : og = orr := cellA_inj' C hok (by omega) (by omega) (hog.symm.trans hor)
  subst e1
  have hlay := hok.heapLay
  have hgl := blkAt_len_le (show BlkAt C.H og (lpsG.map Enc.idxW) from hbg)
  have hrl := blkAt_len_le (show BlkAt C.H og (lpsR.map Enc.idxW) from hbr)
  simp only [List.length_map] at hgl hrl
  have heq : lpsG = lpsR := Enc.map_inj (fun a b h => Enc.idxW_inj h) _ _
    (eblk_unique hbg hbr (by simp; omega) (by simp; omega))
  subst heq
  refine UD.specR_heapLoadI' (C := C) ragLn (vv ragLg) og _ hbg.1 (by decide)
    (by simp +decide [sev, Env.get, ragParams, ctxEnv]; exact hog) ?_
  unfold ruleAgree streamClosed
  simp only [bind_assoc, bind_ite', pure_bind]
  -- looseBVarsBoundedFast
  refine specR_callNIH (C := C) ragR ExM.fLBB [pFu, ExM.pKb, pH]
    [.const (BitVec.ofNat 64 coreWalkFuel), .const 0, vv ragS] ExM.lbbBody
    [BitVec.ofNat 64 coreWalkFuel, BitVec.ofNat 64 0, Enc.idxW sT] (by decide) rfl (by decide) hcg.hlbb
    ⟨rfl, rfl, (by simp +decide [Env.get, ragParams, ctxEnv]), trivial⟩ (ExM.PostB C) (fun b w _ H' => H' = C.H ∧ w = boolW b)
    (fun b w s' st ⟨hw, hsr⟩ => ⟨C.H, List.prefix_refl _, ⟨rfl, by rw [hw]; cases b <;> rfl⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [pFu, ExM.pKb, pH] _ rfl hlk)
      (ExM.lbb_spec C hok hcg.hcB hcg.hbvb s coreWalkFuel 0 sT CV.coreWalkFuel_lt (by decide)))
    (fun b w s1 H1 hp1 ⟨eH1, hw⟩ => ?_)
  subst hw; subst H1
  refine specR_failIteF (c := b) _ (boolW (!b)) (by simp +decide [sev, Env.get]; exact eqz_b b)
    (boolW_not_eq _) (boolW_not_ne _) (fun _ => ?_)
  refine specR_callNIH (C := C) ragR ExM.fHasFvar [pFu, pH]
    [.const (BitVec.ofNat 64 coreWalkFuel), vv ragS] ExM.hasFvarBody
    [BitVec.ofNat 64 coreWalkFuel, Enc.idxW sT] (by decide) rfl (by decide) hcg.hhf
    ⟨rfl, (by simp +decide [Env.get, ragParams, ctxEnv]), trivial⟩ (ExM.PostB C) (fun b w _ H' => H' = C.H ∧ w = boolW b)
    (fun b w s' st ⟨hw, hsr⟩ => ⟨C.H, List.prefix_refl _, ⟨rfl, by rw [hw]; cases b <;> rfl⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [pFu, pH] _ rfl hlk)
      (ExM.hasFvar_spec C hok hcg.hcF hcg.hfvb s1 coreWalkFuel sT CV.coreWalkFuel_lt))
    (fun h1 w s2 H2 hp2 ⟨eH2, hw⟩ => ?_)
  subst hw; subst H2
  refine specR_failIteT (c := h1) _ (boolW h1) (by simp +decide [sev, Env.get]; exact nez_b h1)
    (boolW_ne _) (boolW_eq _) (fun _ => ?_)
  refine specR_callNIH (C := C) ragR ExM.fHasFvar [pFu, pH]
    [.const (BitVec.ofNat 64 coreWalkFuel), vv ragG] ExM.hasFvarBody
    [BitVec.ofNat 64 coreWalkFuel, Enc.idxW gT] (by decide) rfl (by decide) hcg.hhf
    ⟨rfl, (by simp +decide [Env.get, ragParams, ctxEnv]), trivial⟩ (ExM.PostB C) (fun b w _ H' => H' = C.H ∧ w = boolW b)
    (fun b w s' st ⟨hw, hsr⟩ => ⟨C.H, List.prefix_refl _, ⟨rfl, by rw [hw]; cases b <;> rfl⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [pFu, pH] _ rfl hlk)
      (ExM.hasFvar_spec C hok hcg.hcF hcg.hfvb s2 coreWalkFuel gT CV.coreWalkFuel_lt))
    (fun h2 w s3 H3 hp3 ⟨eH3, hw⟩ => ?_)
  subst hw; subst H3
  cases h2
  swap
  · exact specR_ifI _ 1 (by simp +decide [sev, Env.get, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => specR_rejectI) (fun h => absurd h (by decide))
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
    (fun h => absurd rfl h) (fun _ => ?_)
  simp only [Bool.not_false, ite_true]
  -- allLevelParamsDefined
  refine specR_atEntry fun t3 ht3 => ?_
  have hL : LpsAt (ctxH C C.H) s3 og lpsG ks :=
    ⟨hbg, hkl, fun j hj => denoteN_ext (hks j hj) ht3.sr.floor, by omega⟩
  refine specR_callNIH (C := ctxH C C.H) ragR fAt atParams [vv ragS, vv ragLg, vv ragLn] atBody
    [Enc.idxW sT, cellA C og, BitVec.ofNat 64 lpsG.length] (by decide) rfl (by decide) hcg.hat
    ⟨(by simp +decide [Env.get, ragParams, ctxEnv]), (by simp +decide [Env.get, ragParams, ctxEnv]; exact hog),
      by simp +decide [Env.get, ragParams, ctxEnv], trivial⟩ (PostB (ctxH C C.H)) (fun b w _ _ => w = boolW b)
    (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu atParams _ rfl hlk)
      (at_spec (ctxH C C.H) (ctxOK_H hok C.H) (by ctx_tr hcg.hal) s3 sT hL))
    (fun b4 w s4 H4 hp4 hw => ?_)
  subst hw
  refine specR_failIteF (c := b4) _ (boolW (!b4)) (by simp +decide [sev, Env.get]; exact eqz_b _)
    (boolW_not_eq _) (boolW_not_ne _) (fun _ => ?_)
  -- constsResolveFFast
  have hp4' : C.H <+: H4 := hp4
  have hok4 := ctxOK_H hok H4
  refine specR_callNIH (C := ctxH C H4) ragR fCrff [crffE] [vv ragS] crffBody [Enc.idxW sT] (by decide) rfl
    (by decide) hcg.hcrff ⟨(by simp +decide [Env.get, ragParams, ctxEnv]), trivial⟩ (PostB (ctxH C H4))
    (fun b w _ _ => w = boolW b)
    (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [crffE] _ rfl hlk)
      (crff_spec (ctxH C H4) hok4 (by ctx_tr hcg.hcrf) s4 sT))
    (fun b5 w s5 H5 hp5 hw => ?_)
  subst hw
  refine specR_failIteF (c := b5) _ (boolW (!b5)) (by simp +decide [sev, Env.get]; exact eqz_b _)
    (boolW_not_eq _) (boolW_not_ne _) (fun _ => ?_)
  -- the two types
  have hp5' : C.H <+: H5 := hp4'.trans hp5
  have hok5 := ctxOK_H hok H5
  have hk5 := kcodes_H hc.k H5
  refine Big.specR_callKC (C := ctxH C H5) ragTs fI kParams [.const (BitVec.ofNat 64 checkFuel), .const 0, vv ragS]
    (inferE (ctxH C H5) fIB) [BitVec.ofNat 64 checkFuel, BitVec.ofNat 64 0, Enc.idxW sT] (by decide) rfl
    (by decide) hk5.ei ⟨rfl, rfl, by simp +decide [sev, Env.get, ragParams, ctxEnv], trivial⟩
    (Comp.inferTop ra mode hok5 hk5 (allCodes_H hc.ac H5) hs s5 0 (by decide) sT)
    (fun ts s6 H6 hp6 _ => ?_)
  have hp6' : C.H <+: H6 := hp5'.trans hp6
  have hok6 := ctxOK_H hok H6
  have hk6 := kcodes_H hc.k H6
  refine Big.specR_callKC (C := ctxH C H6) ragTg fI kParams [.const (BitVec.ofNat 64 checkFuel), .const 0, vv ragG]
    (inferE (ctxH C H6) fIB) [BitVec.ofNat 64 checkFuel, BitVec.ofNat 64 0, Enc.idxW gT] (by decide) rfl
    (by decide) hk6.ei ⟨rfl, rfl, by simp +decide [sev, Env.get, ragParams, ctxEnv], trivial⟩
    (Comp.inferTop ra mode hok6 hk6 (allCodes_H hc.ac H6) hs s6 0 (by decide) gT)
    (fun tg s7 H7 hp7 _ => ?_)
  have hp7' : C.H <+: H7 := hp6'.trans hp7
  have hok7 := ctxOK_H hok H7
  have hk7 := kcodes_H hc.k H7
  refine specR_callCB (C := ctxH C H7) ragR fD dParams
    [.const (BitVec.ofNat 64 checkFuel), .const 0, vv ragTs, vv ragTg]
    (dE (ctxH C H7)) [BitVec.ofNat 64 checkFuel, BitVec.ofNat 64 0, Enc.idxW ts, Enc.idxW tg] (by decide) rfl
    (by decide) hk7.ed
    ⟨rfl, rfl, by simp +decide [sev, Env.get], by simp +decide [sev, Env.get], trivial⟩
    (Comp.defeqTop ra mode hok7 hk7 (allCodes_H hc.ac H7) hs s7 0 (by decide) ts tg)
    (fun b8 s8 H8 hp8 _ => ?_)
  refine specR_failIteF (c := b8) _ (boolW (!b8)) (by simp +decide [sev, Env.get]; exact eqz_b b8)
    (boolW_not_eq _) (boolW_not_ne _) (fun _ => ?_)
  have hp8' : C.H <+: H8 := hp7'.trans hp8
  have hok8 := ctxOK_H hok H8
  have hk8 := kcodes_H hc.k H8
  refine specR_callCB (C := ctxH C H8) ragR fD dParams
    [.const (BitVec.ofNat 64 checkFuel), .const 0, vv ragS, vv ragG]
    (dE (ctxH C H8)) [BitVec.ofNat 64 checkFuel, BitVec.ofNat 64 0, Enc.idxW sT, Enc.idxW gT] (by decide) rfl
    (by decide) hk8.ed
    ⟨rfl, rfl, by simp +decide [sev, Env.get, ragParams, ctxEnv], by simp +decide [sev, Env.get, ragParams, ctxEnv], trivial⟩
    (Comp.defeqTop ra mode hok8 hk8 (allCodes_H hc.ac H8) hs s8 0 (by decide) sT gT)
    (fun b9 s9 H9 hp9 _ => ?_)
  refine specR_failIteF (c := b9) _ (boolW (!b9)) (by simp +decide [sev, Env.get]; exact eqz_b b9)
    (boolW_not_eq _) (boolW_not_ne _) (fun _ => ?_)
  exact specR_returnI _ 0 rfl (fun t ht => ⟨H9, hp8'.trans hp9, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Ind
