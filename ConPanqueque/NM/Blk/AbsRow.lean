import ConPanqueque.NM.Blk.AbsSem

/-!
# NM/Blk/AbsRow: the rows of a closed query, at the models of an extension

From the rows of the engine's terms (`GradedAt`, `ConvAt`, `ChkAt`, `SortAt`) at a model `M` of the
environment before the block, the rows of the block's own terms at a model `M'` of an extension
that has the block's constants.
-/

namespace NM.Blk
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules

universe w
variable {V : Type w} [SetTheory V]

/-- **What the variables of the block's constants need at every level valuation**: a valuation of
the engine's variables for every one of the block's terms, with the constants typed. -/
def KOk (K : Nat → Name → List Level → Expr → Prop) (q : Nat) (M M' : Name → List Nat → V) : Prop :=
  ∀ (φ : Name → Nat) (σ : Nat → V), ∃ σ', AbsV K q M' φ σ σ' ∧ ConstsOk K M φ σ'

section
variable {K : Nat → Name → List Level → Expr → Prop} {q : Nat} {env : Env}
  {M M' : Name → List Nat → V}

/-- **A graded term.** -/
theorem graded_abs (hM : AgreeOn env M M') (hK : KOk K q M M') {n : Nat} {e e' : Expr}
    (h : AbsR K q e e') (hr : e'.constsResolve env = true) (hf : Sem.Frame n e')
    (hg : GradedAt M n e') (φ : Name → Nat) (σ : Nat → V) (hσ : FvarsOk M' φ σ e) :
    WellDenoted M' φ σ ρ₀ e := by
  obtain ⟨σ', h1, h2⟩ := hK φ σ
  exact (WD_abs hM h1 h ρ₀ hr).mp (hg φ hf σ' (fvarsOk_abs hM h1 h2 h hr hσ))

/-- **Two graded and convertible terms are equal where they are not the point.** -/
theorem conv_abs (hM : AgreeOn env M M') (hK : KOk K q M M') {n d : Nat} {a a' b b' : Expr}
    (ha : AbsR K q a a') (hb : AbsR K q b b') (hra : a'.constsResolve env = true)
    (hrb : b'.constsResolve env = true) (hfa : Sem.Frame n a') (hfb : Sem.Frame n b')
    (hc : ConvAt M n a' b') (φ : Name → Nat) : DefEqSem M' φ d a b := by
  intro _ _ σ hσa hσb wa wb na nb
  obtain ⟨σ', h1, h2⟩ := hK φ σ
  rw [← eval_abs hM h1 ha ρ₀ hra] at na ⊢
  rw [← eval_abs hM h1 hb ρ₀ hrb] at nb ⊢
  exact hc φ hfa hfb σ' (fvarsOk_abs hM h1 h2 ha hra hσa) (fvarsOk_abs hM h1 h2 hb hrb hσb)
    ((WD_abs hM h1 ha ρ₀ hra).mpr wa) ((WD_abs hM h1 hb ρ₀ hrb).mpr wb) na nb

/-- **A term that has a type.** -/
theorem has_abs (hM : AgreeOn env M M') (hK : KOk K q M M') {n d : Nat} {a a' T T' : Expr}
    (ha : AbsR K q a a') (hT : AbsR K q T T') (hra : a'.constsResolve env = true)
    (hrT : T'.constsResolve env = true) (hfa : Sem.Frame n a') (hfT : Sem.Frame n T')
    (hc : ChkAt M n a' T') (φ : Name → Nat) : HasTySem M' φ d a T := by
  intro _ _ σ hσa hσT wT
  obtain ⟨σ', h1, h2⟩ := hK φ σ
  obtain ⟨r1, r2⟩ := hc φ hfa hfT σ' (fvarsOk_abs hM h1 h2 ha hra hσa)
    (fvarsOk_abs hM h1 h2 hT hrT hσT) ((WDTy_abs hM h1 hT ρ₀ hrT).mpr wT)
  rw [eval_abs hM h1 ha ρ₀ hra, eval_abs hM h1 hT ρ₀ hrT] at r2
  exact ⟨(WD_abs hM h1 ha ρ₀ hra).mp r1, r2⟩

/-- **A type with its sort**: the inference row at the sort. -/
theorem sort_abs (hM : AgreeOn env M M') (hK : KOk K q M M') {n d : Nat} {e e' : Expr} {u : Level}
    (h : AbsR K q e e') (hr : e'.constsResolve env = true) (hf : Sem.Frame n e')
    (hs : SortAt M n e' u) (φ : Name → Nat) : InferSemFull M' φ d e (.sort u) := by
  intro _
  refine ⟨⟨by simp [Expr.WScoped], by simp [Expr.looseBVarsBounded], by
    intro l hl; simp [Expr.fvarLeaves] at hl⟩, fun l hl => by simp [Expr.fvarLeaves] at hl, fun σ hσ => ?_⟩
  obtain ⟨σ', h1, h2⟩ := hK φ σ
  obtain ⟨s, hi, hred⟩ := hs
  have hσ' := fvarsOk_abs hM h1 h2 h hr hσ
  obtain ⟨hfs, hsub, hrow⟩ := hi φ hf
  obtain ⟨hwd, hgs, hm⟩ := hrow σ' hσ'
  obtain ⟨-, -, hrd⟩ := hred φ hfs
  have heq := (hrd σ' (hσ'.of_subset hsub) hgs.1 hgs.2.ne_pt).2
  rw [heq, eval_sort] at hm
  refine ⟨(WD_abs hM h1 h ρ₀ hr).mp hwd, ⟨by simp, by rw [eval_sort]; exact IsTy_univ _⟩, ?_⟩
  rw [← eval_abs hM h1 h ρ₀ hr, eval_sort]
  exact hm
end

#print axioms NM.Blk.has_abs
#print axioms NM.Blk.sort_abs
end NM.Blk
