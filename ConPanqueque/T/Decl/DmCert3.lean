import ConPanqueque.T.Decl.DmCert2
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# The division family's certificate checks

con-ron's `divModCertApplied`, `checkDivModCerts` and `checkTypePins`.
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.WC
open ConPanqueque.V.Enc

/-! ## `divModCertApplied` -/

def apP := ofString "ap_p"
def apL := ofString "ap_l"
def apM := ofString "ap_m"
def apT := ofString "ap_t"
def apX := ofString "ap_x"
def apY := ofString "ap_y"
def apH := ofString "ap_h"
def apK := ofString "ap_k"
def fAppl := ofString "divModCertApplied"
def applParams : List MlS := [apP, apL]
def applLocals : List MlS := [apA, apM, apT, apX, apY, apB, apF, apH, apK]

def ldEm (C : Ctx) (x : MlS) (k : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local x (.load .one (.const (ecell C (C.PO + pinCount + 0))))) k

/-- The proof `apP` applied to `x`, `y` and one free variable per hypothesis of the list `apL`. -/
def applBody (C : Ctx) : ProgHOL 64 := prologue applLocals
  (ldPin C apA PIN_NAT (ldEm C apM (callX apT fInternConst [vv apA, vv apM]
  (callX apX fInternFVar [vv apT, .const 0]
  (ldPin C apA PIN_NAT (ldEm C apM (callX apT fInternConst [vv apA, vv apM]
  (callX apY fInternFVar [vv apT, .const 1]
  (callX apB fInternApp [vv apP, vv apX] (callX apB fInternApp [vv apB, vv apY]
  (.ite (.cmp .equal (vv apL) (.const 0)) (.return (vv apB))
  (.seq (.assign .local apH (.load .one (vv apL)))
  (.seq (.assign .local apK (.load .one (.op .add [vv apL, .const 8])))
  (.ite (.cmp .equal (vv apK) (.const 0))
    (callX apF fInternFVar [vv apH, .const 2] (callX apB fInternApp [vv apB, vv apF] (.return (vv apB))))
  (.seq (.assign .local apX (.load .one (vv apK)))
  (.seq (.assign .local apK (.load .one (.op .add [vv apK, .const 8])))
  (.ite (.cmp .equal (vv apK) (.const 0))
    (callX apF fInternFVar [vv apH, .const 2] (callX apB fInternApp [vv apB, vv apF]
      (callX apF fInternFVar [vv apX, .const 3] (callX apB fInternApp [vv apB, vv apF] (.return (vv apB))))))
    (.return (vv apB)))))))))))))))))))

structure ApplCodes (C : Ctx) : Prop where
  ic : C.code.lookup fInternConst = some ([(lEn, .one), (lEus, .one)], constBody, .one)
  fv : C.code.lookup fInternFVar = some ([(lEty, .one), (lIw, .one)], fvarBody, .one)
  app : C.code.lookup fInternApp = some ([(lEf, .one), (lEa, .one)], internAppBody, .one)

section
variable {σ : Type}

theorem appl_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ applLocals → (ctxEnv C ++ applParams.zip vals).get x = none :=
  Knot.params_none C applLocals applParams vals (by decide) (by decide)

/-- **`divModCertApplied`**. -/
theorem appl_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : ApplCodes C)
    (s : AState) (p : EIdx) (hs : List EIdx) (w : BitVec 64) (hl : EList C.HB C.H w hs) :
    SpecR (σ := σ) (Pre C s (applParams.zip [Enc.idxW p, w])) (applBody C) s (divModCertApplied p hs) (PostE C) := by
  refine specR_prologue (postE_locals C) (appl_none C _) ?_
  unfold divModCertApplied
  simp only [natVar, pinNat, constE, emptyLevels, bind_assoc]
  unfold ldPin ldEm
  refine specR_pinAtI' hok PIN_NAT (by decide) apA (by decide) ?_
  refine specR_pinXI hok pinEmptyLevels 0 C.pins.emptyLevels _ (fun s hp => pinEmptyLevels_run hok hp)
    (pin_emptyLevels_cell hok) apM (by decide) ?_
  refine ILP.callE_spec apT fInternConst [lEn, lEus] [vv apA, vv apM] constBody [_, Enc.idxW C.pins.emptyLevels]
    (by decide) rfl (by decide) hc.ic ⟨(by simp +decide [sev, Env.get, ctxEnv]; try rfl), (by simp +decide [sev, Env.get, ctxEnv]), trivial⟩
    (by exact const_body_spec ra C hok _ _ _) (fun nt s1 => ?_)
  refine ILP.specR_internFVarI ra hok hc.fv apX (vv apT) (.const 0) _ 0 (by decide) (by decide)
    (by simp +decide [sev, Env.get, ctxEnv]) rfl (fun x s2 => ?_)
  refine specR_pinAtI' hok PIN_NAT (by decide) apA (by decide) ?_
  refine specR_pinXI hok pinEmptyLevels 0 C.pins.emptyLevels _ (fun s hp => pinEmptyLevels_run hok hp)
    (pin_emptyLevels_cell hok) apM (by decide) ?_
  refine ILP.callE_spec apT fInternConst [lEn, lEus] [vv apA, vv apM] constBody [_, Enc.idxW C.pins.emptyLevels]
    (by decide) rfl (by decide) hc.ic ⟨(by simp +decide [sev, Env.get, ctxEnv]; try rfl), (by simp +decide [sev, Env.get, ctxEnv]), trivial⟩
    (by exact const_body_spec ra C hok _ _ _) (fun nt' s3 => ?_)
  refine ILP.specR_internFVarI ra hok hc.fv apY (vv apT) (.const 1) _ 1 (by decide) (by decide)
    (by simp +decide [sev, Env.get, ctxEnv]) rfl (fun y s4 => ?_)
  refine specR_internAppI ra hok hc.app apB (vv apP) (vv apX) p x (by decide)
    (by simp +decide [sev, Env.get, ctxEnv, applParams]) (by simp +decide [sev, Env.get]) (fun b1 s5 => ?_)
  refine specR_internAppI ra hok hc.app apB (vv apB) (vv apY) b1 y (by decide)
    (by simp +decide [sev, Env.get]) (by simp +decide [sev, Env.get]) (fun base s6 => ?_)
  have hret : ∀ (Γ : Env) (M : Mem) (r : EIdx) (s' : AState), Γ.get apB = some (Enc.idxW r) →
      SpecR (σ := σ) (Inv C s' Γ M (ctxLocals ++ applLocals)) (.return (vv apB)) s' (pure r) (PostE C) :=
    fun Γ M r s' g => specR_returnI _ _ (by simp [sev, g]) (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
  have hHN' : C.H.length ≤ C.HN := hHN
  match hs, w, hl with
  | [], w, hl =>
    simp only [EList] at hl; subst hl
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ctxEnv, applParams, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    exact hret _ _ _ _ (by simp +decide [Env.get])
  | h1 :: rest, w, hl =>
    obtain ⟨o, w', rfl, h0, h1w, hL⟩ := hl
    have hol : o < C.H.length := (List.getElem?_eq_some_iff.mp h0).1
    have hne : cellA C o ≠ 0 := ExSP.cellA_ne0 C hok o (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ctxEnv, applParams, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
      (fun h => absurd rfl h) (fun _ => ?_)
    refine UD.specR_heapLoadI' (C := C) apH (vv apL) o _ h0 (by decide)
      (by simp +decide [sev, Env.get, ctxEnv, applParams]; rfl) ?_
    refine UD.specR_heapLoadI' (C := C) apK _ (o + 1) _ h1w (by decide)
      (by simp +decide [sev, Env.get, ctxEnv, applParams]; exact cellA_add8 C o) ?_
    match rest, w', hL with
    | [], w', hL =>
      simp only [EList] at hL; subst hL
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      refine ILP.specR_internFVarI ra hok hc.fv apF (vv apH) (.const 2) _ 2 (by decide) (by decide)
        (by simp +decide [sev, Env.get]) rfl (fun f2 s7 => ?_)
      refine specR_congr (m' := internAppE base f2 >>= fun z => pure z) (by simp only [bind_pure]; rfl) ?_
      refine specR_internAppI ra hok hc.app apB (vv apB) (vv apF) base f2 (by decide)
        (by simp +decide [sev, Env.get]) (by simp +decide [sev, Env.get]) (fun r s8 => ?_)
      exact hret _ _ _ _ (by simp +decide [Env.get])
    | h2 :: rest2, w', hL =>
      obtain ⟨o2, w2, rfl, g0, g1, hL2⟩ := hL
      have hol2 : o2 < C.H.length := (List.getElem?_eq_some_iff.mp g0).1
      have hne2 : cellA C o2 ≠ 0 := ExSP.cellA_ne0 C hok o2 (by omega)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne2)
        (fun h => absurd rfl h) (fun _ => ?_)
      refine UD.specR_heapLoadI' (C := C) apX (vv apK) o2 _ g0 (by decide) (by simp +decide [sev, Env.get]; rfl) ?_
      refine UD.specR_heapLoadI' (C := C) apK _ (o2 + 1) _ g1 (by decide)
        (by simp +decide [sev, Env.get]; exact cellA_add8 C o2) ?_
      match rest2, w2, hL2 with
      | [], w2, hL2 =>
        simp only [EList] at hL2; subst hL2
        refine specR_ifI _ 1 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun _ => ?_) (fun h => absurd h (by decide))
        refine ILP.specR_internFVarI ra hok hc.fv apF (vv apH) (.const 2) _ 2 (by decide) (by decide)
          (by simp +decide [sev, Env.get]) rfl (fun f2 s7 => ?_)
        refine specR_internAppI ra hok hc.app apB (vv apB) (vv apF) base f2 (by decide)
          (by simp +decide [sev, Env.get]) (by simp +decide [sev, Env.get]) (fun a1 s8 => ?_)
        refine ILP.specR_internFVarI ra hok hc.fv apF (vv apX) (.const 3) _ 3 (by decide) (by decide)
          (by simp +decide [sev, Env.get]) rfl (fun f3 s9 => ?_)
        refine specR_congr (m' := internAppE a1 f3 >>= fun z => pure z) (by simp only [bind_pure]; rfl) ?_
        refine specR_internAppI ra hok hc.app apB (vv apB) (vv apF) a1 f3 (by decide)
          (by simp +decide [sev, Env.get]) (by simp +decide [sev, Env.get]) (fun r s10 => ?_)
        exact hret _ _ _ _ (by simp +decide [Env.get])
      | h3 :: rest3, w2, hL2 =>
        obtain ⟨o3, w3, rfl, k0, -, -⟩ := hL2
        have hol3 : o3 < C.H.length := (List.getElem?_eq_some_iff.mp k0).1
        have hne3 : cellA C o3 ≠ 0 := ExSP.cellA_ne0 C hok o3 (by omega)
        refine specR_ifI _ 0 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne3)
          (fun h => absurd rfl h) (fun _ => ?_)
        exact hret _ _ _ _ (by simp +decide [Env.get])

end

end ConPanqueque.T.Decl
