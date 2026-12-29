import ConPanqueque.NM.Sem
import ConLeche.Model.ReduceOps

/-!
# NM/Gate: the records at a gated name, from rows

A definition at a certified name (`natOpName`), and an opaque constant at a compiler-trust name, install laws that the literal rules read.  con-leche's steps for them are stated over the runs of its checker;
here they are stated over what the runs establish (`GateSem`, `ReducePinSem`), and packed as `SemStep`s.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory

universe w
variable {V : Type w} [SetTheory V] {env : Env}

/-- **The `def` step from the rows, at any name**: `GateSem` is vacuous at a name without a gate. -/
theorem gateStepSem (m : EnvModel V env) (hcov : LfpCover m [])
    {cv : ConstantVal} {value : Expr} (hint : ReducibilityHint)
    (g : HeaderG env cv) (gv : ValueGuards env cv value) (rows : ValueRows m.M cv value)
    (gate : GateSem m.M env cv value hint) :
    StepS V env m.M (env.consC (defnC cv value hint)) := by
  have hfresh := g.fresh
  have hwf₂ := envWF_defn m.wf hint g gv
  let L := valueLeaf m.M cv.levelParams value
  have hag := agreeOn_MWith (M := m.M) L hfresh
  have hdef : Defn (MWith m.M cv.name L) (defnC cv value hint) := by
    intro cv₂ value₂ hint₂ he vals
    injection he with h1 h2
    subst h1; subst h2
    exact ⟨by rw [show (defnC cv value hint).name = cv.name from rfl, MWith_self,
        ← eval_congr_M hag ρ₀ gv.resolve]; rfl,
      (WD_congr_M hag ρ₀ gv.resolve).mp (rows _).2.1⟩
  obtain ⟨m', hM', hL⟩ := harvestCons m (c₀ := defnC cv value hint) L hfresh hwf₂ g.unreserved
    (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
    (constTyS_of_rows m hfresh g.resolve fun vals _ => ⟨(rows _).1, (rows _).2.2⟩)
    hdef
    (reduceOpsS_cons_fresh m.laws.reduce_ops hfresh hag (Or.inl fun _ h => nomatch h))
    (ownedLawsS_defn m hfresh hwf₂ gv.closed gv.nofvar gv.lps (fun φ => (rows φ).2) gate)
    (consTransport.lfp m hfresh hwf₂ hag)
  have hag' : AgreeOn env m.M m'.M := by rw [hM']; exact hag
  refine ⟨m', hag', hcov.consValue hfresh hL (fun _ _ h => nomatch h)
    (fun _ _ _ _ h => nomatch h), newProofs_consC hfresh (fun _ h => nomatch h) fun _ hs => ?_⟩
  have hs' : SemPropType m.M cv.levelParams cv.type := (semPropTypeS_congr hag' g.resolve _).mpr hs
  rw [hM']; show MWith m.M cv.name _ cv.name = _; rw [MWith_self]
  exact valueLeafS_pt_all gv.lps
    (valueLeafS_pt (fun vals _ => (rows (Level.assign cv.levelParams vals)).2.2) hs')

/-- **The step of a compiler-trust opaque constant**, from the rows of its value and its identity
certificate. -/
theorem reduceStepSem (m : EnvModel V env) (hcov : LfpCover m [])
    {cv : ConstantVal} {value : Expr} (g : HeaderG env cv) (gv : ValueGuards env cv value)
    (hop : natOpName cv.name = false) (hred : cv.name ∈ reduceOpNames)
    (rows : ValueRows m.M cv value)
    (hR : ReducePinSem m.M (fun _ => 0) env (env.consC (.axiomInfo cv)) cv.name value) :
    StepS V env m.M (env.consC (.axiomInfo cv)) := by
  have hfresh := g.fresh
  have hwf₂ := envWF_axiom m.wf g
  let φ₀ : Name → Nat := fun _ => 0
  have hrow := rows φ₀
  have hR' := reduceOpsS_install m (cv := cv) (type' := cv.type) hfresh gv.nofvar gv.closed φ₀
    hrow.2.1 hrow.2.2 fun _ => hR
  -- the operation is level-free (its pin)
  have hlp : cv.levelParams = [] := by
    have hstored := hR.1
    unfold ConLeche.reduceStoredOk at hstored
    simp only [ConLeche.Env.consC, ConLeche.Env.find?_cons, ConstantInfo.name,
      ConstantInfo.toConstantVal, ↓reduceIte] at hstored
    rw [(ConLeche.Verify.matchesPin_invT hstored).2]
    have hc : cv.name = ConLeche.reduceNatName ∨ cv.name = ConLeche.reduceBoolName := by
      simpa [ConLeche.reduceOpNames] using hred
    rcases hc with h | h <;> rw [h] <;> rfl
  let L : List Nat → V := fun _ => Sem.eval m.M φ₀ σ₀ ρ₀ value
  have hag := agreeOn_MWith (M := m.M) L hfresh
  have hvpt : cv.type.allLevelParamsDefined [] = true := by rw [← hlp]; exact g.lps
  have he := eval_congr_φ (M := m.M) (φ := Level.assign [] []) (ps := []) (φ' := φ₀)
    (σ := σ₀) (fun _ h => nomatch h) ρ₀ hvpt
  have hw := WD_congr_φ (M := m.M) (φ := Level.assign [] []) (ps := []) (φ' := φ₀)
    (σ := σ₀) (fun _ h => nomatch h) ρ₀ hvpt
  have hty : ConstTy (MWith m.M cv.name L) (.axiomInfo cv) := by
    refine constTyS_of_rows m (c₀ := .axiomInfo cv) hfresh g.resolve fun vals hl => ?_
    have hl' : vals = [] := by
      have : vals.length = 0 := by rw [hl]; show cv.levelParams.length = 0; rw [hlp]; rfl
      exact List.eq_nil_of_length_eq_zero this
    subst hl'
    show WellDenotedTy m.M (Level.assign cv.levelParams []) σ₀ ρ₀ cv.type ∧
      Sem.eval m.M φ₀ σ₀ ρ₀ value ∈ˢ Sem.eval m.M (Level.assign cv.levelParams []) σ₀ ρ₀ cv.type
    rw [hlp]
    exact ⟨⟨hw.mpr hrow.1.1, by rw [he]; exact hrow.1.2⟩, by rw [he]; exact hrow.2.2⟩
  obtain ⟨m', hM', hL⟩ := harvestCons m (c₀ := .axiomInfo cv) L hfresh hwf₂ g.unreserved
    (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h) hty
    (Defn.of_not_defn fun _ _ _ h => nomatch h) hR'
    (ownedLawsS_fresh m (c₀ := .axiomInfo cv) hfresh hwf₂ hop fun _ _ _ _ _ h => nomatch h)
    (consTransport.lfp m hfresh hwf₂ hag)
  have hag' : AgreeOn env m.M m'.M := by rw [hM']; exact hag
  refine ⟨m', hag', hcov.consValue hfresh hL (fun _ _ h => nomatch h)
    (fun _ _ _ _ h => nomatch h), newProofs_consC hfresh (fun _ h => nomatch h) fun _ hs => ?_⟩
  have h1 := (semPropTypeS_congr hag' g.resolve _).mpr hs []
    (by show 0 = cv.levelParams.length; rw [hlp]; rfl)
  simp only [ConstantInfo.toConstantVal, hlp] at h1
  rw [he] at h1
  rw [hM']; show MWith m.M cv.name _ cv.name = _; rw [MWith_self]
  funext _
  exact eq_pt_of_mem_univZero h1 hrow.2.2

/-- **A definition at a gated name is justified by its rows and its gate's.** -/
theorem SemStep.gate {cv : ConstantVal} {value : Expr} {hint : ReducibilityHint}
    (g : HeaderG env cv) (gv : ValueGuards env cv value) :
    SemStep V env (.defnDecl cv value hint) (env.consC (defnC cv value hint))
      fun m => ValueRows m.M cv value ∧ GateSem m.M env cv value hint where
  step m _ hcov _ h := gateStepSem m hcov hint g gv h.1 h.2
  nat hN := (PlainStep.cons (c := defnC cv value hint) g.unreserved).nat hN
  fresh c hc := by rw [List.mem_singleton.mp hc]; exact g.fresh
  nodup := List.pairwise_singleton _ _
  tables _ ht := nomatch ht
  push := rfl
  rd _ _ h := nomatch h

/-- **An opaque constant at a compiler-trust name is justified by its rows and its pin's.** -/
theorem SemStep.reduce {cv : ConstantVal} {value : Expr}
    (g : HeaderG env cv) (gv : ValueGuards env cv value) (hop : natOpName cv.name = false)
    (hred : cv.name ∈ reduceOpNames) :
    SemStep V env (.opaqueDecl cv value) (env.consC (.axiomInfo cv)) fun m =>
      ValueRows m.M cv value ∧
        ReducePinSem m.M (fun _ => 0) env (env.consC (.axiomInfo cv)) cv.name value where
  step m _ hcov _ h := reduceStepSem m hcov g gv hop hred h.1 h.2
  nat hN := (PlainStep.cons (c := .axiomInfo cv) g.unreserved).nat hN
  fresh c hc := by rw [List.mem_singleton.mp hc]; exact g.fresh
  nodup := List.pairwise_singleton _ _
  tables _ ht := nomatch ht
  push := rfl
  rd _ _ h := nomatch h

end NM
#print axioms NM.SemStep.gate
#print axioms NM.SemStep.reduce
