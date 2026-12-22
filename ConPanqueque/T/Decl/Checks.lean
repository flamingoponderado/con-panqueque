import ConPanqueque.T.Decl.Fn
import ConPanqueque.T.InstLP
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# Checking certificate statements

con-ron checks two lists of certificates in the same way: the string literals' (`checkStrCerts`) and those of
`String.ofList` and `Char.ofNat` (`checkTeleCerts`).  They differ in how a proof is applied to its statement's
hypotheses and in the depth, so `checkCerts(statements, proofs, str)` has a flag for that.  Its twin is `certsG`.
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.Decl.Gen
open ConPanqueque.V.Enc

set_option autoImplicit false

/-! ## What the checks call -/

/-- The guards and the knot's entries, by their specs, at every later heap. -/
structure ChkFns (σ : Type) (mode : ConLeche.CheckMode) (C : Ctx) : Prop where
  gg : ∀ H, C.H <+: H → ∀ p, Fn (σ := σ) (ctxH C H) fGg [Enc.idxW p] (groundGuards C.fe p) (PostB (ctxH C H))
  cra : ∀ H, C.H <+: H → ∀ hs w, EList C.HB H w hs →
    Fn (σ := σ) (ctxH C H) fCra [w] (constsResolveAll C.fe hs) (PostB (ctxH C H))
  crff : ∀ H, C.H <+: H → ∀ e, Fn (σ := σ) (ctxH C H) fCrff [Enc.idxW e] (constsResolveFFast C.fe e) (PostB (ctxH C H))
  tpgs : ∀ H, C.H <+: H → ∀ tp w, TPList C.HB H w tp →
    Fn (σ := σ) (ctxH C H) fTpgs [w] (typePinsGuard C.fe tp) (PostB (ctxH C H))
  ctp : ∀ H, C.H <+: H → ∀ tp w, TPList C.HB H w tp →
    Fn (σ := σ) (ctxH C H) fCtp [w] (checkTypePins mode C.fe tp) (PostB (ctxH C H))
  sa : ∀ H, C.H <+: H → ∀ n v e,
    Fn (σ := σ) (ctxH C H) fSa [BitVec.ofNat 64 coreWalkFuel, Enc.idxW e, Enc.idxW n, Enc.idxW v]
      (substConstAll n v coreWalkFuel e) (PostK (ctxH C H))
  infer : ∀ H, C.H <+: H → ∀ d e, d < 2 ^ 63 →
    Fn (σ := σ) (ctxH C H) fI [BitVec.ofNat 64 checkFuel, BitVec.ofNat 64 d, Enc.idxW e]
      (inferTypeCore mode C.fe checkFuel d e) (PostK (ctxH C H))
  defeq : ∀ H, C.H <+: H → ∀ d a b, d < 2 ^ 63 →
    Fn (σ := σ) (ctxH C H) fD [BitVec.ofNat 64 checkFuel, BitVec.ofNat 64 d, Enc.idxW a, Enc.idxW b]
      (isDefEqCore mode C.fe checkFuel d a b) (PostB (ctxH C H))

theorem chkFns_H {σ : Type} {mode : ConLeche.CheckMode} {C : Ctx} (h : ChkFns σ mode C) {H : List (BitVec 64)}
    (hp : C.H <+: H) : ChkFns σ mode (ctxH C H) where
  gg := fun H' hp' => h.gg H' (hp.trans hp')
  cra := fun H' hp' => h.cra H' (hp.trans hp')
  crff := fun H' hp' => h.crff H' (hp.trans hp')
  tpgs := fun H' hp' => h.tpgs H' (hp.trans hp')
  ctp := fun H' hp' => h.ctp H' (hp.trans hp')
  sa := fun H' hp' => h.sa H' (hp.trans hp')
  infer := fun H' hp' => h.infer H' (hp.trans hp')
  defeq := fun H' hp' => h.defeq H' (hp.trans hp')

/-! ## Names -/

def ceS := ofString "ce_s"
def ceP := ofString "ce_p"
def ceF := ofString "ce_f"
def ceH := ofString "ce_h"
def ceC := ofString "ce_c"
def ceA := ofString "ce_a"
def ceR := ofString "ce_r"
def ceD := ofString "ce_d"
def ceT := ofString "ce_t"
def ceI := ofString "ce_i"
def ceQ := ofString "ce_q"

def fLcg := ofString "litCertGuard"
def fTele := ofString "teleApplied"
def fStrBase := ofString "strCertBase"
def fAppd := ofString "certApplied"
def fDepth := ofString "certDepth"
def fPgs := ofString "certsGuard"
def fCks := ofString "checkCerts"

/-! ## `litCertGuard(hyps, concl, proof)` -/

def lcgParams : List MlS := [ceH, ceC, ceP]
def lcgBody : ProgHOL 64 := prologue [ceR] <|
  callX ceR fGg [vv ceP] <| orF ceR <|
  callX ceR fCra [vv ceH] <| orF ceR <|
  callX ceR fCrff [vv ceC] (.return (vv ceR))

/-! ## `teleApplied(e, i, tys)` -/

def teleParams : List MlS := [ceA, ceI, ceH]
def teleBody : ProgHOL 64 := prologue [ceT, ceQ] <|
  .ite (.cmp .equal (vv ceH) (.const 0)) (.return (vv ceA)) <|
  ldC ceT ceH 0 <|
  .seq (.call (some (some (.local, ceT), none)) fInternFVar [vv ceT, vv ceI]) <|
  .seq (.call (some (some (.local, ceT), none)) fInternApp [vv ceA, vv ceT]) <|
  ldC ceQ ceH 1 <|
  callX ceT fTele [vv ceT, .op .add [vv ceI, .const 1], vv ceQ] (.return (vv ceT))

/-! ## `certApplied(proof, hyps, str)`, `certDepth(hyps, str)` -/

def appdParams : List MlS := [ceP, ceH, ceF]
def appdBody : ProgHOL 64 := prologue [ceT] <|
  .ite (.cmp .equal (vv ceF) (.const 0)) (callX ceT fTele [vv ceP, .const 0, vv ceH] (.return (vv ceT))) <|
  .ite (.cmp .equal (vv ceH) (.const 0)) (.return (vv ceP)) <|
  callX ceT fStrBase [vv ceP] <| callX ceT fTele [vv ceT, .const 2, vv ceH] (.return (vv ceT))

def depthParams : List MlS := [ceH, ceF]
def depthBody : ProgHOL 64 := prologue [ceT] <|
  .ite (.cmp .equal (vv ceF) (.const 0))
    (.ite (.cmp .equal (vv ceH) (.const 0)) (.return (.const 0)) <|
      ldC ceT ceH 1 <| callX ceT fDepth [vv ceT, vv ceF] (.return (.op .add [vv ceT, .const 1])))
    (.return (.const 4))

/-! ## The loops -/

/-- `certsGuard(statements, proofs)`: each statement's guard, as far as both lists go. -/
def pgsParams : List MlS := [ceS, ceP]
def pgsBody : ProgHOL 64 := prologue [ceH, ceC, ceT, ceR] <|
  .ite (.cmp .equal (vv ceS) (.const 0)) (.return (.const 1)) <|
  .ite (.cmp .equal (vv ceP) (.const 0)) (.return (.const 1)) <|
  ldC ceH ceS 0 <| ldC ceC ceS 1 <| ldC ceT ceP 0 <|
  callX ceR fLcg [vv ceH, vv ceC, vv ceT] <| orF ceR <|
  ldC ceH ceS 2 <| ldC ceT ceP 1 <|
  callX ceR fPgs [vv ceH, vv ceT] (.return (vv ceR))

/-- `checkCerts(statements, proofs, str)`. -/
def cksParams : List MlS := [ceS, ceP, ceF]
def cksBody : ProgHOL 64 := prologue [ceH, ceC, ceT, ceR, ceD, ceA] <|
  .ite (.cmp .equal (vv ceS) (.const 0)) (.return (.cmp .equal (vv ceP) (.const 0))) <|
  .ite (.cmp .equal (vv ceP) (.const 0)) (.return (.const 0)) <|
  ldC ceH ceS 0 <| ldC ceC ceS 1 <| ldC ceT ceP 0 <|
  callX ceR fLcg [vv ceH, vv ceC, vv ceT] <| orF ceR <|
  callX ceA fAppd [vv ceT, vv ceH, vv ceF] <|
  callX ceD fDepth [vv ceH, vv ceF] <|
  callX ceA fI [.const (BitVec.ofNat 64 checkFuel), vv ceD, vv ceA] <|
  callX ceR fD [.const (BitVec.ofNat 64 checkFuel), vv ceD, vv ceA, vv ceC] <| orF ceR <|
  ldC ceH ceS 2 <| ldC ceT ceP 1 <|
  callX ceR fCks [vv ceH, vv ceT, vv ceF] (.return (vv ceR))

/-! ## The twins of the shared functions -/

/-- The two variables of a string certificate, applied. -/
def strBase (proof : EIdx) : AM EIdx := do
  let n ← natVar 0
  let lty ← listU8Ty
  let l ← internE (.fvar 1 lty)
  let b1 ← internE (.app proof n)
  internE (.app b1 l)

def gStrBase : Gen.G Nat := do
  let n ← Gen.gNatVar 0
  let lty ← Gen.gListU8
  let l ← Gen.emit (.fv 1 lty)
  let b1 ← Gen.emit (.app 0 n)
  Gen.emit (.app b1 l)

/-- A proof applied to its statement's hypotheses. -/
def appdG (str : Bool) (proof : EIdx) (hyps : List EIdx) : AM EIdx :=
  if str then (if hyps.isEmpty then pure proof else do teleApplied (← strBase proof) 2 hyps)
  else teleApplied proof 0 hyps

def depthG (str : Bool) (hyps : List EIdx) : Nat := if str then 4 else hyps.length

def certsG (mode : ConLeche.CheckMode) (fe : IFEnv) (str : Bool) : List (List EIdx × EIdx) → List EIdx → AM Bool
  | [], [] => pure true
  | (hs, concl) :: srest, proof :: prest => do
    if ← litCertGuard fe hs concl proof then do
      let a ← appdG str proof hs
      let tp ← inferTypeCore mode fe checkFuel (depthG str hs) a
      if ← isDefEqCore mode fe checkFuel (depthG str hs) tp concl then certsG mode fe str srest prest
      else pure false
    else pure false
  | _, _ => pure false

theorem checkTeleCerts_eq (mode : ConLeche.CheckMode) (fe : IFEnv) : ∀ (L : List (List EIdx × EIdx)) (P : List EIdx),
    checkTeleCerts mode fe L P = certsG mode fe false L P
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | (hs, c) :: L, p :: P => by
    simp only [checkTeleCerts, certsG, checkTeleCerts_eq mode fe L P]; rfl

/-- A string statement without its variable count. -/
def dropV (st : Nat × List EIdx × EIdx) : List EIdx × EIdx := (st.2.1, st.2.2)

theorem strCertApplied_eq (p : EIdx) (v : Nat) (hs : List EIdx) (c : EIdx) (h : Gen.StrVars (v, hs, c)) :
    strCertApplied p v hs = appdG true p hs := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h⟩
  · simp only at h1 h2; subst h1; subst h2; rfl
  · simp only at h1; subst h1
    match hs, h with
    | [a], _ => simp [strCertApplied, appdG, strBase, teleApplied, bind_assoc]
    | [a, b], _ => simp [strCertApplied, appdG, strBase, teleApplied, bind_assoc]
    | [], h => rcases h with h | h <;> simp at h
    | _ :: _ :: _ :: _, h => rcases h with h | h <;> simp at h

theorem checkStrCerts_eq (mode : ConLeche.CheckMode) (fe : IFEnv) : ∀ (L : List (Nat × List EIdx × EIdx)) (P : List EIdx),
    (∀ st, st ∈ L → Gen.StrVars st) → checkStrCerts mode fe L P = certsG mode fe true (L.map dropV) P
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | (v, hs, c) :: L, p :: P, h => by
    simp only [checkStrCerts, certsG, List.map_cons, dropV, strCertApplied_eq p v hs c (h _ List.mem_cons_self),
      checkStrCerts_eq mode fe L P (fun st hst => h st (List.mem_cons_of_mem _ hst))]; rfl

theorem strPinGuardGo_eq (fe : IFEnv) : ∀ (L : List (Nat × List EIdx × EIdx)) (P : List EIdx),
    strPinGuardGo fe L P = ofListPinGuardGo fe (L.map dropV) P
  | [], _ => rfl
  | _ :: _, [] => rfl
  | (_, _, _) :: L, _ :: P => by simp only [strPinGuardGo, ofListPinGuardGo, List.map_cons, dropV, strPinGuardGo_eq fe L P]

/-! ## The refinements -/

/-- The code of the functions of this file, and of what they build terms with. -/
structure ChkCodes (C : Ctx) : Prop where
  gen : GenCodes C
  lcg : C.code.lookup fLcg = some (lcgParams.map (fun p => (p, ShapeHOL.one)), lcgBody, .one)
  tele : C.code.lookup fTele = some (teleParams.map (fun p => (p, ShapeHOL.one)), teleBody, .one)
  base : C.code.lookup fStrBase = some ([ceP].map (fun p => (p, ShapeHOL.one)), bldBody C [ceP] gStrBase outE, .one)
  appd : C.code.lookup fAppd = some (appdParams.map (fun p => (p, ShapeHOL.one)), appdBody, .one)
  depth : C.code.lookup fDepth = some (depthParams.map (fun p => (p, ShapeHOL.one)), depthBody, .one)
  pgs : C.code.lookup fPgs = some (pgsParams.map (fun p => (p, ShapeHOL.one)), pgsBody, .one)
  cks : C.code.lookup fCks = some (cksParams.map (fun p => (p, ShapeHOL.one)), cksBody, .one)

macro "cenv" : tactic => `(tactic| (
  simp +decide [sev, Env.get, ctxEnv, lcgParams, teleParams, appdParams, depthParams, pgsParams, cksParams] <;> try rfl))

section
variable {σ : Type}

theorem lcg_fn {mode : ConLeche.CheckMode} {C : Ctx} (hf : ChkFns σ mode C) (hc : ChkCodes C)
    {H : List (BitVec 64)} (hp : C.H <+: H) (hs : List EIdx) (wh : BitVec 64) (hl : EList C.HB H wh hs) (c p : EIdx) :
    Fn (σ := σ) (ctxH C H) fLcg [wh, Enc.idxW c, Enc.idxW p] (litCertGuard C.fe hs c p) (PostB (ctxH C H)) := by
  refine fn_of lcgParams _ hc.lcg (by decide) rfl (fun s => ?_)
  refine specR_prologue (postB_locals _) (Knot.params_none _ [ceR] lcgParams _ (by decide) (by decide)) ?_
  unfold litCertGuard
  refine specR_fnB (hf.gg H hp p) ceR _ (by decide) ⟨by cenv, trivial⟩ (fun b1 s1 H1 hp1 => ?_)
  refine specR_guardNI (C := C) hp1 ceR get_cons_eq (fun _ => ?_)
  refine specR_fnB (C := ctxH C H1) (hf.cra H1 (hp.trans hp1) hs wh (eList_mono hp1 _ _ hl)) ceR _ (by decide)
    ⟨by cenv, trivial⟩ (fun b2 s2 H2 hp2 => ?_)
  refine specR_guardNI (C := C) (List.IsPrefix.trans hp1 hp2) ceR get_cons_eq (fun _ => ?_)
  exact specR_tailB (C := C) (List.IsPrefix.trans hp1 hp2) (hf.crff H2 ((hp.trans hp1).trans hp2) c) ceR _ (by decide)
    ⟨by cenv, trivial⟩

theorem tele_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : ChkCodes C) :
    ∀ (tys : List EIdx) (e : EIdx) (i : Nat) (w : BitVec 64) (H : List (BitVec 64)) (s : AState), C.H <+: H →
      EList C.HB H w tys → i + tys.length < 2 ^ 63 →
      SpecR (σ := σ) (Pre (ctxH C H) s (teleParams.zip [Enc.idxW e, BitVec.ofNat 64 i, w])) teleBody s
        (teleApplied e i tys) (PostK (ctxH C H))
  | [], e, i, w, H, s, hp, hl, _ => by
    refine specR_prologue (postK_locals _) (Knot.params_none _ [ceT, ceQ] teleParams _ (by decide) (by decide)) ?_
    simp only [EList] at hl; subst hl
    refine specR_ifZ ceH (by cenv) ?_
    exact specR_returnI _ (Enc.idxW e) (by cenv) (fun t ht => ⟨H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | ty :: tys, e, i, w, H, s, hp, hl, hi => by
    obtain ⟨o, w', rfl, h0, h1, hL⟩ := hl
    simp only [List.length_cons] at hi
    refine specR_prologue (postK_locals _) (Knot.params_none _ [ceT, ceQ] teleParams _ (by decide) (by decide)) ?_
    have hokH := ctxOK_H hok H
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    refine specR_ifNZ ceH (w := cellA C o) (by cenv) (cell_ne hok hHN h0) ?_
    refine specR_ldCI (C := ctxH C H) ceT ceH o 0 _ (by decide) (by cenv) h0 ?_
    unfold teleApplied
    refine ILP.specR_internFVarI ra hokH hc.gen.fv ceT _ _ ty i (by omega) (by decide) (by cenv) (by cenv) (fun f s1 => ?_)
    refine specR_internAppI ra hokH hc.gen.app ceT _ _ e f (by decide) (by cenv) (by cenv) (fun a s2 => ?_)
    refine specR_ldCI (C := ctxH C H) ceQ ceH o 1 _ (by decide) (by cenv) h1 ?_
    refine specR_tailK (C := C) (H0 := H) (H := H) (List.prefix_refl _) (vs := [Enc.idxW a, BitVec.ofNat 64 (i + 1), w'])
      (fn_of teleParams _ hc.tele (by decide) rfl (fun s => tele_spec ra hok hc tys a (i + 1) w' H s hp hL (by omega)))
      ceT _ (by decide) ⟨by cenv, by simp +decide [sev, Env.get, ctxEnv, teleParams, BitVec.ofNat_add], by cenv, trivial⟩

theorem tele_fn (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : ChkCodes C)
    {H : List (BitVec 64)} (hp : C.H <+: H) (tys : List EIdx) (e : EIdx) (i : Nat) (w : BitVec 64)
    (hl : EList C.HB H w tys) (hi : i + tys.length < 2 ^ 63) :
    Fn (σ := σ) (ctxH C H) fTele [Enc.idxW e, BitVec.ofNat 64 i, w] (teleApplied e i tys) (PostK (ctxH C H)) :=
  fn_of teleParams _ hc.tele (by decide) rfl (fun s => tele_spec ra hok hc tys e i w H s hp hl hi)

theorem gStrBase_ok : opsOK 1 (gStrBase 1).2 = true := by decide +kernel

theorem sim_strBase {P : Pins} (hP : PinsFull P) (p : EIdx) : Sim P [p] gStrBase (strBase p) At := by
  have h0 : At [p] 0 p := rfl
  unfold gStrBase strBase
  sim_step (sim_natVar hP 0)
  sim_step (sim_listU8 hP)
  sim_step (sim_fv (i := 1) (by at_tac))
  sim_step (sim_app (by at_tac) (by at_tac))
  exact sim_app (by at_tac) (by at_tac)

/-- Return a register's term. -/
theorem specR_outE {C : Ctx} {H0 H : List (BitVec 64)} (hp : H0 <+: H) {o N : Nat} {rg : List EIdx} {s : AState} {Γ : Env}
    {D : List MlS} (hD : Gen.gX ∈ D) (hr : RegsAt H o N rg) (hb : Γ.get gB = some (cellA C o)) {r : Nat} {e : EIdx}
    (h : At rg r e) : SpecR (σ := σ) (Inv (ctxH C H) s Γ [] D) (outE r) s (pure e) (PostK (ctxH C H0)) := by
  unfold outE
  refine specR_ldRI (C := ctxH C H) hr hb Gen.gX hD r (List.getElem?_eq_some_iff.mp h).1 ?_
  rw [h.getD]
  exact specR_returnI _ _ (by rw [sev_vv, get_cons_eq]) (fun t ht => ⟨H, hp, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

theorem base_fn (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hP : PinsFull C.pins)
    (hc : ChkCodes C) {H : List (BitVec 64)} (p : EIdx) :
    Fn (σ := σ) (ctxH C H) fStrBase [Enc.idxW p] (strBase p) (PostK (ctxH C H)) := by
  refine fn_of [ceP] _ hc.base (by decide) rfl (fun s => ?_)
  refine bld_spec ra (ctxH C H) (ctxOK_H hok H) (by have := hc.gen; ctx_tr this) [ceP] [p] rfl gStrBase outE _
    (sim_strBase hP p) gStrBase_ok (by decide +kernel)
    (Knot.params_none _ bL [ceP] _ (by decide) (by decide)) (fun i h h' => ?_) (by decide) s _ (postK_locals _)
    (fun H' rg' s' Γ' b o hp hr hb hq => specR_outE hp (by decide) hr hb hq)
  have : i = 0 := by simpa using h
  subst this; cenv

theorem appd_fn (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hP : PinsFull C.pins)
    (hc : ChkCodes C) {H : List (BitVec 64)} (hp : C.H <+: H) (str : Bool) (p : EIdx) (hs : List EIdx) (w : BitVec 64)
    (hl : EList C.HB H w hs) (hi : hs.length < 2 ^ 62) :
    Fn (σ := σ) (ctxH C H) fAppd [Enc.idxW p, w, boolW str] (appdG str p hs) (PostK (ctxH C H)) := by
  refine fn_of appdParams _ hc.appd (by decide) rfl (fun s => ?_)
  refine specR_prologue (postK_locals _) (Knot.params_none _ [ceT] appdParams _ (by decide) (by decide)) ?_
  cases str
  · refine specR_ifZ ceF (by cenv) ?_
    exact specR_tailK (C := C) (H0 := H) (H := H) (List.prefix_refl _) (tele_fn ra hok hc hp hs p 0 w hl (by omega)) ceT _ (by decide)
      ⟨by cenv, rfl, by cenv, trivial⟩
  refine specR_ifNZ ceF (w := 1) (by cenv) (by decide) ?_
  simp only [appdG, ite_true]
  cases hs with
  | nil =>
    simp only [EList] at hl; subst hl
    refine specR_ifZ ceH (by cenv) ?_
    exact specR_returnI _ (Enc.idxW p) (by cenv) (fun t ht => ⟨H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | cons a hs =>
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hl' := hl
    obtain ⟨o, w', rfl, h0, -, -⟩ := hl'
    refine specR_ifNZ ceH (w := cellA C o) (by cenv) (cell_ne hok hHN h0) ?_
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
    refine specR_fnK (base_fn ra hok hP hc p) ceT _ (by decide) ⟨by cenv, trivial⟩ (fun b s1 H1 hp1 => ?_)
    exact specR_tailK (C := C) (H0 := H) (H := H1) hp1 (tele_fn ra hok hc (hp.trans hp1) (a :: hs) b 2 _ (eList_mono hp1 _ _ hl) (by omega))
      ceT _ (by decide) ⟨by cenv, rfl, by cenv, trivial⟩

/-- The word of a number the twin computes outside the monad. -/
def QW (n : Nat) (_ : Nat) (w : BitVec 64) (_ : List (BitVec 64)) : Prop := w = BitVec.ofNat 64 n

theorem depth_spec {C : Ctx} (hok : CtxOK C) (hc : ChkCodes C) (str : Bool) :
    ∀ (hs : List EIdx) (w : BitVec 64) (H : List (BitVec 64)) (s : AState), EList C.HB H w hs →
      SpecR (σ := σ) (Pre (ctxH C H) s (depthParams.zip [w, boolW str])) depthBody s (pure (depthG str hs))
        (PostQ (ctxH C H) (QW (depthG str hs))) := by
  have hloc : ∀ n H, ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
      PostQ (ctxH C H) (QW n) a w s' st → PostQ (ctxH C H) (QW n) a w s' { st with locals := L } :=
    fun _ _ _ _ _ _ _ ⟨H', hp, hl, hsr⟩ => ⟨H', hp, hl, sr_of_eq hsr rfl rfl rfl rfl⟩
  intro hs
  induction hs with
  | nil =>
    intro w H s hl
    refine specR_prologue (hloc _ H) (Knot.params_none _ [ceT] depthParams _ (by decide) (by decide)) ?_
    simp only [EList] at hl; subst hl
    cases str
    · refine specR_ifZ ceF (by cenv) (specR_ifZ ceH (by cenv) ?_)
      exact specR_returnI _ 0 rfl (fun t ht => ⟨H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    · refine specR_ifNZ ceF (w := 1) (by cenv) (by decide) ?_
      exact specR_returnI _ 4 rfl (fun t ht => ⟨H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | cons a hs ih =>
    intro w H s hl
    refine specR_prologue (hloc _ H) (Knot.params_none _ [ceT] depthParams _ (by decide) (by decide)) ?_
    obtain ⟨o, w', rfl, h0, h1, hL⟩ := hl
    cases str
    · refine specR_ifZ ceF (by cenv) ?_
      refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
      refine specR_ifNZ ceH (w := cellA C o) (by cenv) (cell_ne hok hHN h0) ?_
      refine specR_ldCI (C := ctxH C H) ceT ceH o 1 _ (by decide) (by cenv) h1 ?_
      refine specR_congr (m' := pure (depthG false hs) >>= fun n => pure (n + 1)) (by simp [depthG]) ?_
      refine specR_fnQ (C := ctxH C H) (Q := QW (depthG false hs)) (vs := [w', boolW false]) (fn_of depthParams _ hc.depth (by decide) rfl (fun s => ih w' H s hL)) ceT _ (by decide)
        ⟨by cenv, by cenv, trivial⟩ (fun n v s1 H1 hp1 hv => ?_)
      exact specR_returnI _ (BitVec.ofNat 64 (depthG false hs + 1)) (by rw [show v = _ from hv]; simp +decide [sev, Env.get, BitVec.ofNat_add])
        (fun t ht => ⟨H1, hp1, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    · refine specR_ifNZ ceF (w := 1) (by cenv) (by decide) ?_
      exact specR_returnI _ 4 rfl (fun t ht => ⟨H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

theorem pgs_spec {mode : ConLeche.CheckMode} {C : Ctx} (hok : CtxOK C) (hf : ChkFns σ mode C) (hc : ChkCodes C) :
    ∀ (L : List (List EIdx × EIdx)) (P : List EIdx) (w wp : BitVec 64) (H : List (BitVec 64)) (s : AState), C.H <+: H →
      StList C.HB H w L → EList C.HB H wp P →
      SpecR (σ := σ) (Pre (ctxH C H) s (pgsParams.zip [w, wp])) pgsBody s (ofListPinGuardGo C.fe L P) (PostB (ctxH C H))
  | [], P, w, wp, H, s, hp, hl, hq => by
    refine specR_prologue (postB_locals _) (Knot.params_none _ [ceH, ceC, ceT, ceR] pgsParams _ (by decide) (by decide)) ?_
    simp only [StList] at hl; subst hl
    refine specR_ifZ ceS (by cenv) ?_
    rw [show ofListPinGuardGo C.fe [] P = pure true from by cases P <;> rfl]
    exact specR_retT (C := ctxH C H) H (List.prefix_refl _)
  | (hs, c) :: L, [], w, wp, H, s, hp, hl, hq => by
    refine specR_prologue (postB_locals _) (Knot.params_none _ [ceH, ceC, ceT, ceR] pgsParams _ (by decide) (by decide)) ?_
    simp only [EList] at hq; subst hq
    obtain ⟨o, wh, w', rfl, h0, hh, h1, h2, hL⟩ := hl
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    refine specR_ifNZ ceS (w := cellA C o) (by cenv) (cell_ne hok hHN h0) (specR_ifZ ceP (by cenv) ?_)
    exact specR_retT (C := ctxH C H) H (List.prefix_refl _)
  | (hs, c) :: L, p :: P, w, wp, H, s, hp, hl, hq => by
    refine specR_prologue (postB_locals _) (Knot.params_none _ [ceH, ceC, ceT, ceR] pgsParams _ (by decide) (by decide)) ?_
    obtain ⟨o, wh, w', rfl, h0, hh, h1, h2, hL⟩ := hl
    obtain ⟨q, wq, rfl, q0, q1, hP⟩ := hq
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    refine specR_ifNZ ceS (w := cellA C o) (by cenv) (cell_ne hok hHN h0)
      (specR_ifNZ ceP (w := cellA C q) (by cenv) (cell_ne hok hHN q0) ?_)
    refine specR_ldCI (C := ctxH C H) ceH ceS o 0 _ (by decide) (by cenv) h0 ?_
    refine specR_ldCI (C := ctxH C H) ceC ceS o 1 _ (by decide) (by cenv) h1 ?_
    refine specR_ldCI (C := ctxH C H) ceT ceP q 0 _ (by decide) (by cenv) q0 ?_
    unfold ofListPinGuardGo
    refine specR_fnB (lcg_fn hf hc hp hs wh hh c p) ceR _ (by decide) ⟨by cenv, by cenv, by cenv, trivial⟩
      (fun b s1 H1 hp1 => ?_)
    refine specR_guardI (C := C) hp1 ceR get_cons_eq (fun _ => ?_)
    refine specR_ldCI (C := ctxH C H1) ceH ceS o 2 _ (by decide) (by cenv) (get_prefix h2 hp1) ?_
    refine specR_ldCI (C := ctxH C H1) ceT ceP q 1 _ (by decide) (by cenv) (get_prefix q1 hp1) ?_
    exact specR_tailB (C := C) (H0 := H) (H := H1) hp1 (vs := [w', wq]) (fn_of pgsParams _ hc.pgs (by decide) rfl
      (fun s => pgs_spec hok hf hc L P w' wq H1 s (hp.trans hp1) (stList_mono hp1 _ _ hL) (eList_mono hp1 _ _ hP)))
      ceR _ (by decide) ⟨by cenv, by cenv, trivial⟩

theorem cks_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) {mode : ConLeche.CheckMode} {C : Ctx} (hok : CtxOK C)
    (hPf : PinsFull C.pins) (hf : ChkFns σ mode C) (hc : ChkCodes C) (str : Bool) :
    ∀ (L : List (List EIdx × EIdx)) (P : List EIdx) (w wp : BitVec 64) (H : List (BitVec 64)) (s : AState), C.H <+: H →
      StList C.HB H w L → EList C.HB H wp P → (∀ st, st ∈ L → st.1.length < 2 ^ 62) →
      SpecR (σ := σ) (Pre (ctxH C H) s (cksParams.zip [w, wp, boolW str])) cksBody s (certsG mode C.fe str L P)
        (PostB (ctxH C H))
  | [], P, w, wp, H, s, hp, hl, hq, _ => by
    refine specR_prologue (postB_locals _) (Knot.params_none _ [ceH, ceC, ceT, ceR, ceD, ceA] cksParams _ (by decide) (by decide)) ?_
    simp only [StList] at hl; subst hl
    refine specR_ifZ ceS (by cenv) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    cases P with
    | nil =>
      simp only [EList] at hq; subst hq
      exact specR_returnI _ 1 (by cenv) (fun t ht => ⟨H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    | cons p P =>
      obtain ⟨q, wq, rfl, q0, q1, hP⟩ := hq
      have hne : cellA C q ≠ 0 := cell_ne hok hHN q0
      exact specR_returnI _ 0 (by simp +decide [sev, Env.get, ctxEnv, cksParams, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
        (fun t ht => ⟨H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | (hs, c) :: L, [], w, wp, H, s, hp, hl, hq, _ => by
    refine specR_prologue (postB_locals _) (Knot.params_none _ [ceH, ceC, ceT, ceR, ceD, ceA] cksParams _ (by decide) (by decide)) ?_
    simp only [EList] at hq; subst hq
    obtain ⟨o, wh, w', rfl, h0, hh, h1, h2, hL⟩ := hl
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    refine specR_ifNZ ceS (w := cellA C o) (by cenv) (cell_ne hok hHN h0) (specR_ifZ ceP (by cenv) ?_)
    exact specR_retF (C := ctxH C H) H (List.prefix_refl _)
  | (hs, c) :: L, p :: P, w, wp, H, s, hp, hl, hq, hn => by
    refine specR_prologue (postB_locals _) (Knot.params_none _ [ceH, ceC, ceT, ceR, ceD, ceA] cksParams _ (by decide) (by decide)) ?_
    obtain ⟨o, wh, w', rfl, h0, hh, h1, h2, hL⟩ := hl
    obtain ⟨q, wq, rfl, q0, q1, hP⟩ := hq
    have hlen := hn _ List.mem_cons_self
    have hdep : depthG str hs < 2 ^ 63 := by unfold depthG; split <;> simp only at hlen <;> omega
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    refine specR_ifNZ ceS (w := cellA C o) (by cenv) (cell_ne hok hHN h0)
      (specR_ifNZ ceP (w := cellA C q) (by cenv) (cell_ne hok hHN q0) ?_)
    refine specR_ldCI (C := ctxH C H) ceH ceS o 0 _ (by decide) (by cenv) h0 ?_
    refine specR_ldCI (C := ctxH C H) ceC ceS o 1 _ (by decide) (by cenv) h1 ?_
    refine specR_ldCI (C := ctxH C H) ceT ceP q 0 _ (by decide) (by cenv) q0 ?_
    unfold certsG
    refine specR_fnB (lcg_fn hf hc hp hs wh hh c p) ceR _ (by decide) ⟨by cenv, by cenv, by cenv, trivial⟩
      (fun b s1 H1 hp1 => ?_)
    refine specR_guardI (C := C) hp1 ceR get_cons_eq (fun _ => ?_)
    refine specR_fnK (C := ctxH C H1) (appd_fn ra hok hPf hc (hp.trans hp1) str p hs wh (eList_mono hp1 _ _ hh) hlen) ceA _
      (by decide) ⟨by cenv, by cenv, by cenv, trivial⟩ (fun a s2 H2 hp2 => ?_)
    have hp02 : H <+: H2 := List.IsPrefix.trans hp1 hp2
    refine specR_fnN (C := ctxH C H2) (Q := QW (depthG str hs))
      (fn_of (vs := [wh, boolW str]) depthParams _ hc.depth (by decide) rfl (fun s =>
        depth_spec hok hc str hs wh H2 s (eList_mono hp02 _ _ hh))) ceD _ (by decide)
      ⟨by cenv, by cenv, trivial⟩ (fun n v s3 H3 hp3 hv => ?_)
    obtain rfl : v = _ := hv
    have hp03 : H <+: H3 := List.IsPrefix.trans hp02 hp3
    refine specR_fnK (C := ctxH C H3) (hf.infer H3 (hp.trans hp03) (depthG str hs) a hdep) ceA _ (by decide)
      ⟨rfl, by cenv, by cenv, trivial⟩ (fun tp s4 H4 hp4 => ?_)
    have hp04 : H <+: H4 := List.IsPrefix.trans hp03 hp4
    refine specR_fnB (C := ctxH C H4) (hf.defeq H4 (hp.trans hp04) (depthG str hs) tp c hdep) ceR _ (by decide)
      ⟨rfl, by cenv, by cenv, by cenv, trivial⟩ (fun b2 s5 H5 hp5 => ?_)
    have hp05 : H <+: H5 := List.IsPrefix.trans hp04 hp5
    refine specR_guardI (C := C) hp05 ceR get_cons_eq (fun _ => ?_)
    refine specR_ldCI (C := ctxH C H5) ceH ceS o 2 _ (by decide) (by cenv) (get_prefix h2 hp05) ?_
    refine specR_ldCI (C := ctxH C H5) ceT ceP q 1 _ (by decide) (by cenv) (get_prefix q1 hp05) ?_
    exact specR_tailB (C := C) (H0 := H) (H := H5) hp05 (vs := [w', wq, boolW str]) (fn_of cksParams _ hc.cks (by decide) rfl
      (fun s => cks_spec ra hok hPf hf hc str L P w' wq H5 s (hp.trans hp05) (stList_mono hp05 _ _ hL)
        (eList_mono hp05 _ _ hP) (fun st h => hn st (List.mem_cons_of_mem _ h))))
      ceR _ (by decide) ⟨by cenv, by cenv, by cenv, trivial⟩

end

end ConPanqueque.T.Decl
