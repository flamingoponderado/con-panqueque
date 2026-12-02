import ConPanqueque.T.Decl.DmSubst
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# The division family's certificates

con-ron's `substConst0List`, `constsResolveAll`, `divModCertGuard`, `divModCertsGuardGo`,
`divModCertApplied`, `checkDivModCerts` and `checkTypePins`, over statement, proof and type-pin lists in the
value heap.
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.WC
open ConPanqueque.V.Enc

/-- The certificate statements at word `w`: `[hypotheses, equation, next]` cells, `0` at the end. -/
def StList (HB : BitVec 64) (H : List (BitVec 64)) : BitVec 64 → List (List EIdx × EIdx) → Prop
  | w, [] => w = 0
  | w, (hs, e) :: L => ∃ o wh w', w = HB + BitVec.ofNat 64 (8 * o) ∧ H[o]? = some wh ∧ EList HB H wh hs ∧
      H[o + 1]? = some (Enc.idxW e) ∧ H[o + 2]? = some w' ∧ StList HB H w' L

theorem stList_mono {HB : BitVec 64} {H H' : List (BitVec 64)} (hp : H <+: H') :
    ∀ (L : List (List EIdx × EIdx)) (w : BitVec 64), StList HB H w L → StList HB H' w L
  | [], _, h => h
  | (_, _) :: L, _, ⟨o, wh, w', h1, h2, h3, h4, h5, h6⟩ =>
    ⟨o, wh, w', h1, get_prefix h2 hp, eList_mono hp _ _ h3, get_prefix h4 hp, get_prefix h5 hp, stList_mono hp L w' h6⟩

section
variable {σ : Type}

def PostEL (C : Ctx) (L : List EIdx) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H', C.H <+: H' ∧ EList C.HB H' w L ∧ SR (ctxH C H') s' st

theorem postEL_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostEL C a w s' st → PostEL C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', hp, hl, hsr⟩ => ⟨H', hp, hl, sr_of_eq hsr rfl rfl rfl rfl⟩

end

/-! ## `substConst0List` -/

def fSl := ofString "substConst0List"
def slParams : List MlS := [npN, npR, eqW]
def slLocals : List MlS := [sbA, sbX, sbY, sbZ, eqV]

def slBody (C : Ctx) : ProgHOL 64 := prologue slLocals
  (.ite (.cmp .equal (vv eqW) (.const 0)) (.return (.const 0))
  (.seq (.assign .local sbA (.load .one (vv eqW)))
  (callX sbX fSub [cwfE, vv sbA, vv npN, vv npR]
  (.seq (.assign .local sbZ (.load .one (.op .add [vv eqW, .const 8])))
  (callX sbY fSl [vv npN, vv npR, vv sbZ]
  (alloc2 C eqV (vv sbX) (vv sbY) (.return (vv eqV))))))))

structure SlCodes (C : Ctx) : Prop where
  sb : SbCodes C
  self : C.code.lookup fSl = some (slParams.map (fun p => (p, ShapeHOL.one)), slBody C, .one)

section
variable {σ : Type}

theorem sl_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ slLocals → (ctxEnv C ++ slParams.zip vals).get x = none :=
  Knot.params_none C slLocals slParams vals (by decide) (by decide)

/-- **`substConst0List`**. -/
theorem sl_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : SlCodes C) (n : NIdx)
    (r : EIdx) : ∀ (L : List EIdx) (w : BitVec 64) (H : List (BitVec 64)) (s : AState), C.H <+: H →
      EList C.HB H w L →
      SpecR (σ := σ) (Pre (ctxH C H) s (slParams.zip [Enc.idxW n, Enc.idxW r, w])) (slBody C) s
        (substConst0List n r L) (PostEL (ctxH C H))
  | [], w, H, s, hp, hl => by
    refine specR_prologue (postEL_locals _) (sl_none _ _) ?_
    simp only [EList] at hl; subst hl
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, slParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | a :: L, w, H, s, hp, hl => by
    obtain ⟨o, w', rfl, h0, h1, hL⟩ := hl
    refine specR_prologue (postEL_locals _) (sl_none _ _) ?_
    have hokH := ctxOK_H hok H
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hol : o < H.length := (List.getElem?_eq_some_iff.mp h0).1
    have hHN' : H.length ≤ C.HN := hHN
    have hne : cellA C o ≠ 0 := ExSP.cellA_ne0 C hok o (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, slParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
      (fun h => absurd rfl h) (fun _ => ?_)
    refine UD.specR_heapLoadI' (C := ctxH C H) sbA (vv eqW) o _ h0 (by decide)
      (by simp +decide [sev, Env.get, slParams, ctxEnv]; rfl) ?_
    simp only [substConst0List, bind_assoc]
    refine ILP.callE_spec sbX fSub sbParams [cwfE, vv sbA, vv npN, vv npR]
      (sbBody (ctxH C H)) [BitVec.ofNat 64 coreWalkFuel, Enc.idxW a, Enc.idxW n, Enc.idxW r] (by decide) rfl
      (by decide) hc.sb.self ⟨rfl, by simp +decide [sev, Env.get], by simp +decide [sev, Env.get, slParams, ctxEnv],
        by simp +decide [sev, Env.get, slParams, ctxEnv], trivial⟩
      (sb_spec ra (ctxH C H) hokH (by ctx_tr hc.sb) n r _ CV.coreWalkFuel_lt s a) (fun a' s1 => ?_)
    refine UD.specR_heapLoadI' (C := ctxH C H) sbZ _ (o + 1) _ h1 (by decide)
      (by simp +decide [sev, Env.get, slParams, ctxEnv]; exact cellA_add8 C o) ?_
    refine specR_callNIH (C := ctxH C H) sbY fSl slParams [vv npN, vv npR, vv sbZ] (slBody C)
      [Enc.idxW n, Enc.idxW r, w'] (by decide) rfl (by decide) hc.self
      ⟨by simp +decide [sev, Env.get, slParams, ctxEnv], by simp +decide [sev, Env.get, slParams, ctxEnv],
        by simp +decide [sev, Env.get], trivial⟩
      (PostEL (ctxH C H)) (fun L' w _ H' => EList C.HB H' w L')
      (fun L' w s' st ⟨H', hp', hl', hsr⟩ => ⟨H', hp', hl', hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu slParams _ rfl hlk)
        (sl_spec ra C hok hc n r L w' H s1 hp hL))
      (fun L' wL s2 H2 hp2 hl2 => ?_)
    refine specR_alloc2I (ctxOK_H hok H2) eqV (vv sbX) (vv sbY) (Enc.idxW a') wL (by decide)
      (fun _ => by simp +decide [sev, Env.get]) (fun _ => by simp +decide [sev, Env.get]) (fun H3 ws hp3 hws => ?_)
    obtain ⟨g0, g1⟩ := img2_get H3 ws (Enc.idxW a') wL hws
    have h4 := img2_prefix H3 ws (Enc.idxW a') wL hws
    have hp34 : H2 <+: _ := (hp3 : H2 <+: H3).trans h4
    refine specR_congr (m' := pure (a' :: L')) (by simp) ?_
    exact specR_returnI _ (cellA C H3.length) (by simp [sev, Env.get_cons]; rfl) (fun t ht =>
      ⟨_, hp2.trans hp34, ⟨H3.length, wL, rfl, g0, g1, eList_mono hp34 L' wL hl2⟩, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

/-! ## `constsResolveAll` -/

def fCra := ofString "constsResolveAll"

def craBody : ProgHOL 64 := prologue [sbA, sbX, sbZ]
  (.ite (.cmp .equal (vv eqW) (.const 0)) (.return (.const 1))
  (.seq (.assign .local sbA (.load .one (vv eqW)))
  (callX sbX fCrff [vv sbA]
  (.ite (.cmp .equal (vv sbX) (.const 0)) (.return (.const 0))
  (.seq (.assign .local sbZ (.load .one (.op .add [vv eqW, .const 8])))
  (callX sbX fCra [vv sbZ] (.return (vv sbX))))))))

section
variable {σ : Type}

theorem cra_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ [sbA, sbX, sbZ] → (ctxEnv C ++ [eqW].zip vals).get x = none :=
  Knot.params_none C [sbA, sbX, sbZ] [eqW] vals (by decide) (by decide)

/-- **`constsResolveAll`**. -/
theorem cra_spec (C : Ctx) (hok : CtxOK C) (hc : GgCodes C)
    (hcc : C.code.lookup fCra = some ([eqW].map (fun p => (p, ShapeHOL.one)), craBody, .one)) :
    ∀ (L : List EIdx) (w : BitVec 64) (H : List (BitVec 64)) (s : AState), C.H <+: H → EList C.HB H w L →
      SpecR (σ := σ) (Pre (ctxH C H) s [(eqW, w)]) craBody s (constsResolveAll C.fe L) (PostB (ctxH C H))
  | [], w, H, s, hp, hl => by
    refine specR_prologue (postB_locals _) (cra_none _ [w]) ?_
    simp only [EList] at hl; subst hl
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    exact specR_returnI _ 1 rfl (fun t ht => ⟨H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | a :: L, w, H, s, hp, hl => by
    obtain ⟨o, w', rfl, h0, h1, hL⟩ := hl
    refine specR_prologue (postB_locals _) (cra_none _ [_]) ?_
    have hokH := ctxOK_H hok H
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hol : o < H.length := (List.getElem?_eq_some_iff.mp h0).1
    have hHN' : H.length ≤ C.HN := hHN
    have hne : cellA C o ≠ 0 := ExSP.cellA_ne0 C hok o (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
      (fun h => absurd rfl h) (fun _ => ?_)
    refine UD.specR_heapLoadI' (C := ctxH C H) sbA (vv eqW) o _ h0 (by decide)
      (by simp +decide [sev, Env.get, ctxEnv]; rfl) ?_
    simp only [constsResolveAll]
    refine specR_crffI hokH (by ctx_tr hc) sbX (vv sbA) a (by decide) (by simp +decide [Env.get])
      (fun b s1 H1 hp1 => ?_)
    cases b
    · refine specR_ifI _ 1 (by simp +decide [sev, Env.get, boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
      exact specR_retF H1 hp1
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, boolW]) (fun h => absurd rfl h) (fun _ => ?_)
    simp only [ite_true]
    refine UD.specR_heapLoadI' (C := ctxH (ctxH C H) H1) sbZ _ (o + 1) _ (get_prefix h1 hp1) (by decide)
      (by simp +decide [sev, Env.get, ctxEnv]; exact cellA_add8 C o) ?_
    refine specR_congr (m' := constsResolveAll C.fe L >>= fun x => pure x) (by simp) ?_
    refine specR_callNIH (C := ctxH C H1) sbX fCra [eqW] [vv sbZ] craBody [w'] (by decide) rfl (by decide) hcc
      ⟨by simp +decide [sev, Env.get], trivial⟩ (PostB (ctxH C H1)) (fun b w _ _ => w = boolW b)
      (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [eqW] _ rfl hlk)
        (cra_spec C hok hc hcc L w' H1 s1 (hp.trans hp1) (eList_mono hp1 L w' hL)))
      (fun b w s2 H2 hp2 hw => ?_)
    subst hw
    exact specR_returnI _ _ (by simp +decide [sev, Env.get]) (fun t ht => ⟨H2, hp1.trans hp2, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Decl
