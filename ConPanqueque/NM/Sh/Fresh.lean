import ConPanqueque.NM.Sem

/-!
# NM/Sh/Fresh: opening a binder at any fresh variable

con-leche's rules open a binder at the variable numbered by the depth.  The core on shared terms
(`pancake/nm/src/61_sc.pk`) names a variable by its type and by how many of that type are open, so
the same opened body is the same term under whatever binders it stands.  Here the opening lemmas
are proved for any variable `i` that does not occur in the body (`Fresh`) and whose type is scoped
below it.
-/

namespace NM.Sh
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory ConLeche.Model.Rules

universe w
variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {φ : Name → Nat}

/-- The variable `i` occurs nowhere in `e`, the types of its variables included. -/
def Fresh (i : Nat) (e : Expr) : Prop := ∀ l ∈ e.fvarLeaves, l.1 ≠ i

theorem Fresh.of_scoped {i : Nat} {e : Expr} (h : Expr.WScoped i e) : Fresh i e := fun l hl =>
  Nat.ne_of_lt (Expr.WScoped_leaves e h l hl).1

theorem Fresh.sub {i : Nat} {e e' : Expr} (h : Fresh i e) (hs : LeavesSub e' e) : Fresh i e' :=
  fun l hl => h l (hs l hl)

/-- The leaves of a leaf's type are leaves. -/
theorem leaves_trans : ∀ (e : Expr) {l l' : Nat × Expr}, l ∈ e.fvarLeaves → l' ∈ l.2.fvarLeaves → l' ∈ e.fvarLeaves := by
  intro e
  induction e with
  | fvar idx ty ih =>
    intro l l' hl hl'
    rw [Expr.fvarLeaves] at hl ⊢
    rcases List.mem_cons.mp hl with rfl | hl
    · exact List.mem_cons_of_mem _ hl'
    · exact List.mem_cons_of_mem _ (ih hl hl')
  | app f a ihf iha =>
    intro l l' hl hl'
    rw [Expr.fvarLeaves, List.mem_append] at hl ⊢
    exact hl.imp (ihf · hl') (iha · hl')
  | lam t b iht ihb | forallE t b iht ihb =>
    intro l l' hl hl'
    rw [Expr.fvarLeaves, List.mem_append] at hl ⊢
    exact hl.imp (iht · hl') (ihb · hl')
  | letE t v b iht ihv ihb =>
    intro l l' hl hl'
    rw [Expr.fvarLeaves, List.mem_append, List.mem_append] at hl ⊢
    exact hl.imp (Or.imp (iht · hl') (ihv · hl')) (ihb · hl')
  | proj s i e ih => intro l l' hl hl'; rw [Expr.fvarLeaves] at hl ⊢; exact ih hl hl'
  | _ => intro l l' hl; simp [Expr.fvarLeaves] at hl

/-! ## Evaluation sees the leaves only -/

theorem eval_congr_leaves {σ σ' : Nat → V} : ∀ {e : Expr} (ρ : BVarIdx → V),
    (∀ l ∈ e.fvarLeaves, σ l.1 = σ' l.1) → eval M φ σ ρ e = eval M φ σ' ρ e := by
  intro e
  induction e with
  | bvar | sort | const => intro ρ _; rfl
  | lit l => intro ρ _; cases l <;> rfl
  | fvar l ty => intro ρ h; exact h (l, ty) (by simp [Expr.fvarLeaves])
  | app f a ihf iha =>
    intro ρ h
    simp only [Expr.fvarLeaves, List.mem_append] at h
    simp only [eval_app, ihf ρ fun l hl => h l (.inl hl), iha ρ fun l hl => h l (.inr hl)]
  | lam ty b iht ihb =>
    intro ρ h
    simp only [Expr.fvarLeaves, List.mem_append] at h
    simp only [eval_lam, iht ρ fun l hl => h l (.inl hl)]
    congr 1; funext x; exact ihb _ fun l hl => h l (.inr hl)
  | forallE ty b iht ihb =>
    intro ρ h
    simp only [Expr.fvarLeaves, List.mem_append] at h
    simp only [eval_forallE, iht ρ fun l hl => h l (.inl hl)]
    congr 1; funext x; exact ihb _ fun l hl => h l (.inr hl)
  | letE ty v b _ ihv ihb =>
    intro ρ h
    simp only [Expr.fvarLeaves, List.mem_append] at h
    simp only [eval_letE, ihv ρ fun l hl => h l (.inl (.inr hl))]
    exact ihb _ fun l hl => h l (.inr hl)
  | proj s i e ih => intro ρ h; simp only [Expr.fvarLeaves] at h; simp only [eval_proj, ih ρ h]

theorem WD_congr_leaves {σ σ' : Nat → V} : ∀ {e : Expr} (ρ : BVarIdx → V),
    (∀ l ∈ e.fvarLeaves, σ l.1 = σ' l.1) → (WellDenoted M φ σ ρ e ↔ WellDenoted M φ σ' ρ e) := by
  intro e
  induction e with
  | bvar | fvar | sort | const => intro _ _; simp
  | lit l => intro _ _; cases l <;> simp
  | app f a ihf iha =>
    intro ρ h
    simp only [Expr.fvarLeaves, List.mem_append] at h
    have h1 := fun l hl => h l (.inl hl); have h2 := fun l hl => h l (.inr hl)
    rw [WD_app, WD_app, ihf ρ h1, iha ρ h2, eval_congr_leaves ρ h1, eval_congr_leaves ρ h2]
  | lam ty b iht ihb =>
    intro ρ h
    simp only [Expr.fvarLeaves, List.mem_append] at h
    have h1 := fun l hl => h l (.inl hl); have h2 := fun l hl => h l (.inr hl)
    rw [WD_lam, WD_lam, iht ρ h1, eval_congr_leaves ρ h1]
    simp only [ihb _ h2]
  | forallE ty b iht ihb =>
    intro ρ h
    simp only [Expr.fvarLeaves, List.mem_append] at h
    have h1 := fun l hl => h l (.inl hl); have h2 := fun l hl => h l (.inr hl)
    rw [WD_forallE, WD_forallE, iht ρ h1, eval_congr_leaves ρ h1]
    simp only [ihb _ h2, eval_congr_leaves (M := M) (φ := φ) _ h2]
  | letE ty v b _ ihv ihb =>
    intro ρ h
    simp only [Expr.fvarLeaves, List.mem_append] at h
    have h1 := fun l hl => h l (.inl (.inr hl)); have h2 := fun l hl => h l (.inr hl)
    rw [WD_letE, WD_letE, ihv ρ h1, eval_congr_leaves ρ h1, ihb _ h2]
  | proj s i e ih =>
    intro ρ h; simp only [Expr.fvarLeaves] at h
    rw [WD_proj, WD_proj, ih ρ h, eval_congr_leaves ρ h]

omit [SetTheory V] in
theorem setF_ne {σ : Nat → V} {i l : Nat} (x : V) (h : l ≠ i) : setF σ i x l = σ l := by simp [setF, h]

omit [SetTheory V] in
theorem Fresh.agree {i : Nat} {e : Expr} (h : Fresh i e) (σ : Nat → V) (x : V) : ∀ l ∈ e.fvarLeaves, setF σ i x l.1 = σ l.1 :=
  fun l hl => setF_ne x (h l hl)

/-! ## Opening -/

variable {σ : Nat → V} {i : Nat} {ty : Expr}

theorem eval_openK {e : Expr} (he : Fresh i e) (x : V) (k : Nat) (ρ : BVarIdx → V) :
    eval M φ (setF σ i x) ρ (e.instantiate1 (.fvar i ty) k) = eval M φ σ (instE k x ρ) e := by
  rw [eval_instantiate1 (by simp [Expr.looseBVarsBounded]), eval_fvar, setF_same]
  exact eval_congr_leaves _ (he.agree σ x)

theorem WD_openK {e : Expr} (he : Fresh i e) (x : V) (k : Nat) (ρ : BVarIdx → V) :
    WellDenoted M φ (setF σ i x) ρ (e.instantiate1 (.fvar i ty) k) ↔ WellDenoted M φ σ (instE k x ρ) e := by
  rw [WD_instantiate1 (by simp [Expr.looseBVarsBounded]) _ k ρ (by simp), eval_fvar, setF_same]
  exact WD_congr_leaves _ (he.agree σ x)

theorem eval_openF {e : Expr} (he : Fresh i e) (x : V) (ρ : BVarIdx → V) :
    eval M φ (setF σ i x) ρ (e.instantiate1 (.fvar i ty)) = eval M φ σ (push x ρ) e := by
  rw [eval_openK he, instE_zero]

theorem WD_openF {e : Expr} (he : Fresh i e) (x : V) (ρ : BVarIdx → V) :
    WellDenoted M φ (setF σ i x) ρ (e.instantiate1 (.fvar i ty)) ↔ WellDenoted M φ σ (push x ρ) e := by
  rw [WD_openK he, instE_zero]

/-- A placement of the leaves of `e` is one at any value of a variable that is not in `e`. -/
theorem FvarsOk_setF {e : Expr} (he : Fresh i e) (x : V) (h : FvarsOk M φ σ e) : FvarsOk M φ (setF σ i x) e := by
  intro l hl
  have hf : Fresh i l.2 := fun l' hl' => he l' (leaves_trans e hl hl')
  obtain ⟨h1, h2, h3⟩ := h l hl
  rw [WellDenotedTy, WD_congr_leaves _ (hf.agree σ x), eval_congr_leaves _ (hf.agree σ x), setF_ne x (he l hl)]
  exact ⟨h1, h2, h3⟩

theorem FvarsOk_fvarF (hty : Fresh i ty) {x : V} (hσ : FvarsOk M φ σ ty) (hx : x ∈ˢ eval M φ σ ρ₀ ty) (hT : WellDenotedTy M φ σ ρ₀ ty) :
    FvarsOk M φ (setF σ i x) (.fvar i ty) := by
  intro l hl
  rw [Expr.fvarLeaves] at hl
  rcases List.mem_cons.mp hl with rfl | hl
  · dsimp only
    rw [setF_same, WellDenotedTy, WD_congr_leaves _ (hty.agree σ x), eval_congr_leaves _ (hty.agree σ x)]
    exact ⟨hx, hT⟩
  · exact FvarsOk_setF hty x hσ l hl

theorem FvarsOk_openF {body : Expr} (hty : FvarsOk M φ σ ty) (hbody : FvarsOk M φ σ body) (hfty : Fresh i ty) (hfb : Fresh i body)
    {x : V} (hx : x ∈ˢ eval M φ σ ρ₀ ty) (hT : WellDenotedTy M φ σ ρ₀ ty) :
    FvarsOk M φ (setF σ i x) (body.instantiate1 (.fvar i ty)) := by
  intro l hl
  rcases Expr.fvarLeaves_instantiate1 body 0 hl with h | h
  · exact FvarsOk_setF hfb x hbody l h
  · exact FvarsOk_fvarF hfty hty hx hT l h

/-- The frame of an opened body, at any depth beyond the variable. -/
theorem Frame_openF {d : Nat} {body : Expr} (hty : Frame d ty) (hs : Expr.WScoped i ty) (hwb : Expr.WScoped d body)
    (hbb : body.looseBVarsBounded 1 = true) (hLb : Expr.LeavesBounded body) :
    Frame (max d (i + 1)) (body.instantiate1 (.fvar i ty)) := by
  refine ⟨Expr.WScoped.instantiate1_gen ?_ 0 (Expr.WScoped.mono (Nat.le_max_left _ _) hwb), ConLeche.looseBVarsBounded_instantiate1 body 0 hbb, fun l hl => ?_⟩
  · simp only [Expr.WScoped]; exact ⟨by omega, hs⟩
  · rcases Expr.fvarLeaves_instantiate1 body 0 hl with h | h
    · exact hLb l h
    · rw [Expr.fvarLeaves] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact hty.2.1
      · exact hty.2.2 l h

end NM.Sh
