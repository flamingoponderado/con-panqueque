import ConPanqueque.NM.S.Ctx

/-!
# NM/Blk/AbsSem: the block's constants as variables

A judgement of the block checker speaks of terms with the block's own constants, which no model
of the environment before the block interprets.  The engine is asked about the terms with those
constants made free variables.

* `AbsR K q e e'`: `e'` is `e` with every constant that `K` lists made the variable `K` gives it
  (with its type), and the variables of `e` moved up by `q`.
* **`eval_abs`**, **`WD_abs`**: `e'` in a model `M` of the environment reads as `e` in a model `M'` of
  an extension, if the variables have the values of the constants.
* **`fvarsOk_abs`**: the variables of `e'` are placed if those of `e` are and the constants are typed.
-/

namespace NM.Blk
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory

universe w
variable {V : Type w} [SetTheory V]

/-- **The constants of a block made variables**: `K j c us T` says that the constant `c` at the
levels `us` is the variable `j`, of type `T`. -/
inductive AbsR (K : Nat → Name → List Level → Expr → Prop) (q : Nat) : Expr → Expr → Prop
  | bvar (i : Nat) : AbsR K q (.bvar i) (.bvar i)
  | sort (u : Level) : AbsR K q (.sort u) (.sort u)
  | lit (l : Literal) : AbsR K q (.lit l) (.lit l)
  | old (c : Name) (us : List Level) : AbsR K q (.const c us) (.const c us)
  | new {j : Nat} {c : Name} {us : List Level} {T : Expr} (h : K j c us T) :
      AbsR K q (.const c us) (.fvar j T)
  | fvar (i : Nat) {A A' : Expr} (h : AbsR K q A A') : AbsR K q (.fvar i A) (.fvar (q + i) A')
  | app {f f' a a' : Expr} (h1 : AbsR K q f f') (h2 : AbsR K q a a') : AbsR K q (.app f a) (.app f' a')
  | lam {t t' b b' : Expr} (h1 : AbsR K q t t') (h2 : AbsR K q b b') : AbsR K q (.lam t b) (.lam t' b')
  | forallE {t t' b b' : Expr} (h1 : AbsR K q t t') (h2 : AbsR K q b b') :
      AbsR K q (.forallE t b) (.forallE t' b')
  | letE {t t' v v' b b' : Expr} (h1 : AbsR K q t t') (h2 : AbsR K q v v') (h3 : AbsR K q b b') :
      AbsR K q (.letE t v b) (.letE t' v' b')
  | proj (s : Name) (i : Nat) {e e' : Expr} (h : AbsR K q e e') : AbsR K q (.proj s i e) (.proj s i e')

section
variable {K : Nat → Name → List Level → Expr → Prop} {q : Nat} {env : Env}
  {M M' : Name → List Nat → V} {φ : Name → Nat} {σ σ' : Nat → V}

/-- The valuation of the variables of the engine's terms: a block constant's variable has its
value, the others are moved up. -/
structure AbsV (K : Nat → Name → List Level → Expr → Prop) (q : Nat) (M' : Name → List Nat → V)
    (φ : Name → Nat) (σ σ' : Nat → V) : Prop where
  new : ∀ {j c us T}, K j c us T → σ' j = M' c (us.map (Level.eval φ))
  old : ∀ i, σ' (q + i) = σ i

theorem eval_abs (hM : AgreeOn env M M') (hσ : AbsV K q M' φ σ σ') {e e' : Expr}
    (h : AbsR K q e e') : ∀ (ρ : BVarIdx → V), e'.constsResolve env = true →
      Sem.eval M φ σ' ρ e' = Sem.eval M' φ σ ρ e := by
  induction h with
  | bvar | sort => intro _ _; rfl
  | lit l =>
    intro ρ hr
    have e1 : Sem.eval M φ σ' ρ (.lit l) = Sem.eval M' φ σ' ρ (.lit l) := eval_congr_M hM ρ hr
    rw [e1]; cases l <;> rfl
  | old c us => intro ρ hr; simp only [Expr.constsResolve] at hr; simp only [eval_const, hM c hr]
  | new h => intro ρ _; rw [eval_fvar, eval_const, hσ.new h]
  | fvar i _ _ => intro ρ _; rw [eval_fvar, eval_fvar, hσ.old]
  | app _ _ i1 i2 =>
    intro ρ hr; simp only [Expr.constsResolve, Bool.and_eq_true] at hr
    rw [eval_app, eval_app, i1 ρ hr.1, i2 ρ hr.2]
  | lam _ _ i1 i2 =>
    intro ρ hr; simp only [Expr.constsResolve, Bool.and_eq_true] at hr
    rw [eval_lam, eval_lam, i1 ρ hr.1]; congr 1; funext x; exact i2 _ hr.2
  | forallE _ _ i1 i2 =>
    intro ρ hr; simp only [Expr.constsResolve, Bool.and_eq_true] at hr
    rw [eval_forallE, eval_forallE, i1 ρ hr.1]; congr 1; funext x; exact i2 _ hr.2
  | letE _ _ _ _ i2 i3 =>
    intro ρ hr; simp only [Expr.constsResolve, Bool.and_eq_true] at hr
    rw [eval_letE, eval_letE, i2 ρ hr.1.2]; exact i3 _ hr.2
  | proj s i _ ih =>
    intro ρ hr; simp only [Expr.constsResolve, Bool.and_eq_true] at hr
    rw [eval_proj, eval_proj, ih ρ hr.2]

theorem WD_abs (hM : AgreeOn env M M') (hσ : AbsV K q M' φ σ σ') {e e' : Expr}
    (h : AbsR K q e e') : ∀ (ρ : BVarIdx → V), e'.constsResolve env = true →
      (WellDenoted M φ σ' ρ e' ↔ WellDenoted M' φ σ ρ e) := by
  induction h with
  | bvar | sort => intro _ _; simp
  | lit l =>
    intro ρ hr
    refine (WD_congr_M hM ρ hr).trans ?_
    cases l <;> simp [WellDenoted]
  | old c us | new h | fvar i _ _ => intro ρ _; simp
  | app h1 h2 i1 i2 =>
    intro ρ hr; simp only [Expr.constsResolve, Bool.and_eq_true] at hr
    rw [WD_app, WD_app, i1 ρ hr.1, i2 ρ hr.2, eval_abs hM hσ h1 ρ hr.1, eval_abs hM hσ h2 ρ hr.2]
  | lam h1 _ i1 i2 =>
    intro ρ hr; simp only [Expr.constsResolve, Bool.and_eq_true] at hr
    rw [WD_lam, WD_lam, i1 ρ hr.1, eval_abs hM hσ h1 ρ hr.1]
    exact and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun x =>
      imp_congr Iff.rfl (i2 _ hr.2)))
  | forallE h1 h2 i1 i2 =>
    intro ρ hr; simp only [Expr.constsResolve, Bool.and_eq_true] at hr
    rw [WD_forallE, WD_forallE, i1 ρ hr.1, eval_abs hM hσ h1 ρ hr.1]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr (forall_congr' fun x =>
      imp_congr Iff.rfl (i2 _ hr.2)) (forall_congr' fun x => imp_congr Iff.rfl ?_)))
    rw [eval_abs hM hσ h2 _ hr.2]
  | letE _ h2 _ _ i2 i3 =>
    intro ρ hr; simp only [Expr.constsResolve, Bool.and_eq_true] at hr
    rw [WD_letE, WD_letE, i2 ρ hr.1.2, eval_abs hM hσ h2 ρ hr.1.2, i3 _ hr.2]
  | proj s i h ih =>
    intro ρ hr; simp only [Expr.constsResolve, Bool.and_eq_true] at hr
    rw [WD_proj, WD_proj, ih ρ hr.2, eval_abs hM hσ h ρ hr.2]

theorem WDTy_abs (hM : AgreeOn env M M') (hσ : AbsV K q M' φ σ σ') {e e' : Expr}
    (h : AbsR K q e e') (ρ : BVarIdx → V) (hr : e'.constsResolve env = true) :
    WellDenotedTy M φ σ' ρ e' ↔ WellDenotedTy M' φ σ ρ e := by
  unfold WellDenotedTy
  rw [WD_abs hM hσ h ρ hr, eval_abs hM hσ h ρ hr]

/-- **The leaves of the engine's term**: the constants' variables with what is in their types, and
the term's own variables. -/
theorem leaves_abs {e e' : Expr} (h : AbsR K q e e') : ∀ l ∈ e'.fvarLeaves,
    (∃ j c us T, K j c us T ∧ (l = (j, T) ∨ l ∈ T.fvarLeaves)) ∨
      ∃ i A A', (i, A) ∈ e.fvarLeaves ∧ AbsR K q A A' ∧ l = (q + i, A') := by
  induction h with
  | bvar | sort | lit | old => intro l hl; simp [Expr.fvarLeaves] at hl
  | new h =>
    intro l hl
    rw [Expr.fvarLeaves] at hl
    exact .inl ⟨_, _, _, _, h, (List.mem_cons.mp hl).imp id id⟩
  | fvar i h ih =>
    intro l hl
    rw [Expr.fvarLeaves] at hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact .inr ⟨i, _, _, by rw [Expr.fvarLeaves]; exact .head _, h, rfl⟩
    · exact (ih l hl).imp id fun ⟨a, b, c, d, r⟩ => ⟨a, b, c, by rw [Expr.fvarLeaves]; exact .tail _ d, r⟩
  | app _ _ i1 i2 | lam _ _ i1 i2 | forallE _ _ i1 i2 =>
    intro l hl
    rw [Expr.fvarLeaves] at hl
    rcases List.mem_append.mp hl with hl | hl
    · exact (i1 l hl).imp id fun ⟨a, b, c, d, r⟩ => ⟨a, b, c, by rw [Expr.fvarLeaves]; exact List.mem_append_left _ d, r⟩
    · exact (i2 l hl).imp id fun ⟨a, b, c, d, r⟩ => ⟨a, b, c, by rw [Expr.fvarLeaves]; exact List.mem_append_right _ d, r⟩
  | letE _ _ _ i1 i2 i3 =>
    intro l hl
    rw [Expr.fvarLeaves] at hl
    rcases List.mem_append.mp hl with hl | hl
    · rcases List.mem_append.mp hl with hl | hl
      · exact (i1 l hl).imp id fun ⟨a, b, c, d, r⟩ => ⟨a, b, c, by rw [Expr.fvarLeaves]; exact List.mem_append_left _ (List.mem_append_left _ d), r⟩
      · exact (i2 l hl).imp id fun ⟨a, b, c, d, r⟩ => ⟨a, b, c, by rw [Expr.fvarLeaves]; exact List.mem_append_left _ (List.mem_append_right _ d), r⟩
    · exact (i3 l hl).imp id fun ⟨a, b, c, d, r⟩ => ⟨a, b, c, by rw [Expr.fvarLeaves]; exact List.mem_append_right _ d, r⟩
  | proj s i _ ih =>
    intro l hl
    rw [Expr.fvarLeaves] at hl
    exact (ih l hl).imp id fun ⟨a, b, c, d, r⟩ => ⟨a, b, c, by rw [Expr.fvarLeaves]; exact d, r⟩

theorem resolve_leaf : ∀ {e : Expr}, e.constsResolve env = true → ∀ l ∈ e.fvarLeaves, l.2.constsResolve env = true := by
  intro e
  induction e with
  | bvar | sort | lit | const => intro _ l hl; simp [Expr.fvarLeaves] at hl
  | fvar i A ih =>
    intro hr l hl
    rw [Expr.constsResolve] at hr
    rw [Expr.fvarLeaves] at hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact hr
    · exact ih hr l hl
  | app _ _ i1 i2 | lam _ _ i1 i2 | forallE _ _ i1 i2 =>
    intro hr l hl
    simp only [Expr.constsResolve, Bool.and_eq_true] at hr
    rw [Expr.fvarLeaves] at hl
    exact (List.mem_append.mp hl).elim (i1 hr.1 l) (i2 hr.2 l)
  | letE _ _ _ i1 i2 i3 =>
    intro hr l hl
    simp only [Expr.constsResolve, Bool.and_eq_true] at hr
    rw [Expr.fvarLeaves] at hl
    exact (List.mem_append.mp hl).elim (fun h => (List.mem_append.mp h).elim (i1 hr.1.1 l) (i2 hr.1.2 l)) (i3 hr.2 l)
  | proj _ _ _ ih =>
    intro hr l hl
    simp only [Expr.constsResolve, Bool.and_eq_true] at hr
    rw [Expr.fvarLeaves] at hl
    exact ih hr.2 l hl

/-- **The constants are typed**: what the engine's variables for them need. -/
def ConstsOk (K : Nat → Name → List Level → Expr → Prop) (M : Name → List Nat → V) (φ : Name → Nat)
    (σ' : Nat → V) : Prop :=
  ∀ {j c us T}, K j c us T → σ' j ∈ˢ Sem.eval M φ σ' ρ₀ T ∧ WellDenotedTy M φ σ' ρ₀ T ∧ FvarsOk M φ σ' T

theorem fvarsOk_abs (hM : AgreeOn env M M') (hσ : AbsV K q M' φ σ σ') (hK : ConstsOk K M φ σ')
    {e e' : Expr} (h : AbsR K q e e') (hr : e'.constsResolve env = true) (hf : FvarsOk M' φ σ e) :
    FvarsOk M φ σ' e' := fun l hl => by
  have r := resolve_leaf hr l hl
  rcases leaves_abs h l hl with ⟨j, c, us, T, k, rfl | hl⟩ | ⟨i, A, A', hi, hA, rfl⟩
  · exact ⟨(hK k).1, (hK k).2.1⟩
  · exact (hK k).2.2 l hl
  · obtain ⟨a1, a2⟩ := hf (i, A) hi
    refine ⟨?_, (WDTy_abs hM hσ hA ρ₀ r).mpr a2⟩
    show σ' (q + i) ∈ˢ Sem.eval M φ σ' ρ₀ A'
    rw [hσ.old, eval_abs hM hσ hA ρ₀ r]
    exact a1
end

#print axioms NM.Blk.WD_abs
#print axioms NM.Blk.fvarsOk_abs
end NM.Blk
