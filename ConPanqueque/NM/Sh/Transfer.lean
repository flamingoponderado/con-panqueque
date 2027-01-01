import ConPanqueque.NM.Sh.Fresh

/-!
# NM/Sh/Transfer: a claim at a fresh variable is the claim at the depth's variable

A claim about a body opened at a variable `i` that does not occur in it gives the claim about the body
opened at `d`, the variable con-leche's binder rules use: at a valuation `σ` for the latter, the former
is read at `σ` with `σ d` for `i`.
-/

namespace NM.Sh
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory ConLeche.Model.Rules

universe w
variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {φ : Name → Nat}

/-- What `Frame.binder` gives of a binder's domain and body. -/
structure Body (d : Nat) (A b : Expr) : Prop where
  dom : Frame d A
  ws : Expr.WScoped d b
  lb : b.looseBVarsBounded 1 = true
  lv : Expr.LeavesBounded b

theorem Frame_body {d : Nat} {A b e : Expr} (he : e = .lam A b ∨ e = .forallE A b) (h : Frame d e) : Body d A b :=
  let ⟨h1, h2, h3, h4, _, _⟩ := Frame.binder he h; ⟨h1, h2, h3, h4⟩

/-- `i` can open the body `b` over the domain `A`. -/
structure Opens (i : Nat) (A b : Expr) : Prop where
  ws : Expr.WScoped i A
  fresh : Fresh i b

theorem Opens.dom {i : Nat} {A b : Expr} (h : Opens i A b) : Fresh i A := Fresh.of_scoped h.ws

/-! ## Leaves of an opened body -/

theorem leaves_inst_of {a : Expr} : ∀ (e : Expr) (k : Nat) {l}, l ∈ e.fvarLeaves → l ∈ (e.instantiate1 a k).fvarLeaves := by
  intro e
  induction e with
  | app f x ihf iha | lam f x ihf iha | forallE f x ihf iha =>
    intro k l hl
    rw [Expr.fvarLeaves, List.mem_append] at hl
    rw [Expr.instantiate1, Expr.fvarLeaves, List.mem_append]
    exact hl.imp (ihf _) (iha _)
  | letE t v b iht ihv ihb =>
    intro k l hl
    rw [Expr.fvarLeaves, List.mem_append, List.mem_append] at hl
    rw [Expr.instantiate1, Expr.fvarLeaves, List.mem_append, List.mem_append]
    exact hl.imp (Or.imp (iht _) (ihv _)) (ihb _)
  | proj s i e ih => intro k l hl; rw [Expr.fvarLeaves] at hl; rw [Expr.instantiate1, Expr.fvarLeaves]; exact ih _ hl
  | fvar => intro k l hl; exact hl
  | bvar | sort | const | lit => intro k l hl; simp [Expr.fvarLeaves] at hl

/-- A leaf that comes with the term put in comes with every term put in. -/
theorem leaves_inst {a : Expr} : ∀ (e : Expr) (k : Nat) {l}, l ∈ (e.instantiate1 a k).fvarLeaves →
    l ∈ e.fvarLeaves ∨ (l ∈ a.fvarLeaves ∧ ∀ a' : Expr, ∀ l' ∈ a'.fvarLeaves, l' ∈ (e.instantiate1 a' k).fvarLeaves) := by
  intro e
  induction e with
  | bvar i =>
    intro k l hl
    by_cases h : i = k
    · subst h; simp only [Expr.instantiate1, ↓reduceIte] at hl ⊢; exact .inr ⟨hl, fun a' l' h => h⟩
    · simp only [Expr.instantiate1, h, ↓reduceIte] at hl; split at hl <;> simp [Expr.fvarLeaves] at hl
  | app f x ihf iha | lam f x ihf iha | forallE f x ihf iha =>
    intro k l hl
    rw [Expr.instantiate1, Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with hl | hl
    · rcases ihf _ hl with h | ⟨h, h'⟩
      · exact .inl (by rw [Expr.fvarLeaves, List.mem_append]; exact .inl h)
      · exact .inr ⟨h, fun a' l' hl' => by rw [Expr.instantiate1, Expr.fvarLeaves, List.mem_append]; exact .inl (h' a' l' hl')⟩
    · rcases iha _ hl with h | ⟨h, h'⟩
      · exact .inl (by rw [Expr.fvarLeaves, List.mem_append]; exact .inr h)
      · exact .inr ⟨h, fun a' l' hl' => by rw [Expr.instantiate1, Expr.fvarLeaves, List.mem_append]; exact .inr (h' a' l' hl')⟩
  | letE t v b iht ihv ihb =>
    intro k l hl
    rw [Expr.instantiate1, Expr.fvarLeaves, List.mem_append, List.mem_append] at hl
    rcases hl with (hl | hl) | hl
    · rcases iht _ hl with h | ⟨h, h'⟩
      · exact .inl (by simp [Expr.fvarLeaves, h])
      · exact .inr ⟨h, fun a' l' hl' => by simp [Expr.instantiate1, Expr.fvarLeaves, h' a' l' hl']⟩
    · rcases ihv _ hl with h | ⟨h, h'⟩
      · exact .inl (by simp [Expr.fvarLeaves, h])
      · exact .inr ⟨h, fun a' l' hl' => by simp [Expr.instantiate1, Expr.fvarLeaves, h' a' l' hl']⟩
    · rcases ihb _ hl with h | ⟨h, h'⟩
      · exact .inl (by simp [Expr.fvarLeaves, h])
      · exact .inr ⟨h, fun a' l' hl' => by simp [Expr.instantiate1, Expr.fvarLeaves, h' a' l' hl']⟩
  | proj s i e ih =>
    intro k l hl
    rw [Expr.instantiate1, Expr.fvarLeaves] at hl
    rcases ih _ hl with h | ⟨h, h'⟩
    · exact .inl (by rw [Expr.fvarLeaves]; exact h)
    · exact .inr ⟨h, fun a' l' hl' => by rw [Expr.instantiate1, Expr.fvarLeaves]; exact h' a' l' hl'⟩
  | fvar => intro k l hl; exact .inl hl
  | sort | const | lit => intro k l hl; simp [Expr.instantiate1, Expr.fvarLeaves] at hl

/-- Abstraction leaves the other variables only, if none of their types has the variable. -/
theorem leaves_abs {i : Nat} : ∀ (e : Expr) (k : Nat), (∀ l ∈ e.fvarLeaves, l.1 ≠ i → Fresh i l.2) →
    ∀ l ∈ (e.abstract1 i k).fvarLeaves, l ∈ e.fvarLeaves ∧ l.1 ≠ i := by
  intro e
  induction e with
  | fvar idx ty _ =>
    intro k hf l hl
    simp only [Expr.abstract1] at hl
    split at hl
    · simp [Expr.fvarLeaves] at hl
    · next hne =>
      refine ⟨hl, ?_⟩
      rw [Expr.fvarLeaves] at hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact hne
      · exact hf (idx, ty) (by simp [Expr.fvarLeaves]) hne l hl
  | app f a ihf iha | lam f a ihf iha | forallE f a ihf iha =>
    intro k hf l hl
    simp only [Expr.abstract1, Expr.fvarLeaves, List.mem_append] at hl hf ⊢
    rcases hl with hl | hl
    · exact (ihf _ (fun l h => hf l (.inl h)) l hl).imp .inl id
    · exact (iha _ (fun l h => hf l (.inr h)) l hl).imp .inr id
  | letE t v b iht ihv ihb =>
    intro k hf l hl
    simp only [Expr.abstract1, Expr.fvarLeaves, List.mem_append] at hl hf ⊢
    rcases hl with (hl | hl) | hl
    · exact (iht _ (fun l h => hf l (.inl (.inl h))) l hl).imp (.inl ∘ .inl) id
    · exact (ihv _ (fun l h => hf l (.inl (.inr h))) l hl).imp (.inl ∘ .inr) id
    · exact (ihb _ (fun l h => hf l (.inr h)) l hl).imp .inr id
  | proj s j e ih =>
    intro k hf l hl
    simp only [Expr.abstract1, Expr.fvarLeaves] at hl hf ⊢
    exact ih _ hf l hl
  | bvar | sort | const | lit => intro k hf l hl; simp [Expr.abstract1, Expr.fvarLeaves] at hl

/-- Opening and closing again. -/
theorem instantiate1_abstract1 {d : Nat} {A : Expr} : ∀ (b : Expr) (k : Nat), Expr.fvarsBelow d b → b.looseBVarsBounded (k + 1) = true →
    (b.instantiate1 (.fvar d A) k).abstract1 d k = b := by
  intro b
  induction b with
  | bvar i =>
    intro k _ h
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    by_cases h1 : i = k
    · subst h1; simp [Expr.instantiate1, Expr.abstract1]
    · simp [Expr.instantiate1, Expr.abstract1, h1, show ¬ i > k by omega]
  | fvar idx ty _ =>
    intro k h _
    simp only [Expr.fvarsBelow] at h
    simp [Expr.instantiate1, Expr.abstract1, show idx ≠ d by omega]
  | sort | const | lit => intro _ _ _; rfl
  | app f a ihf iha | lam f a ihf iha | forallE f a ihf iha =>
    intro k h hb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.instantiate1, Expr.abstract1, ihf _ h.1 hb.1, iha _ h.2 hb.2]
  | letE t v b iht ihv ihb =>
    intro k h hb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.instantiate1, Expr.abstract1, iht _ h.1 hb.1.1, ihv _ h.2.1 hb.1.2, ihb _ h.2.2 hb.2]
  | proj s i e ih => intro k h hb; simp only [Expr.looseBVarsBounded] at hb; simp only [Expr.instantiate1, Expr.abstract1, ih _ h hb]

/-! ## Values -/

variable {σ : Nat → V} {i d : Nat} {A A' b : Expr}

theorem eval_tr (hb : Fresh i b) (k : Nat) (ρ : BVarIdx → V) :
    eval M φ σ ρ (b.instantiate1 (.fvar d A) k) = eval M φ (setF σ i (σ d)) ρ (b.instantiate1 (.fvar i A') k) := by
  rw [eval_openK hb, eval_instantiate1 (by simp [Expr.looseBVarsBounded]), eval_fvar]

theorem WD_tr (hb : Fresh i b) (k : Nat) (ρ : BVarIdx → V) :
    WellDenoted M φ σ ρ (b.instantiate1 (.fvar d A) k) ↔ WellDenoted M φ (setF σ i (σ d)) ρ (b.instantiate1 (.fvar i A') k) := by
  rw [WD_openK hb, WD_instantiate1 (by simp [Expr.looseBVarsBounded]) _ k ρ (by simp), eval_fvar]

theorem IOMem_tr (hb : Fresh i b) (k : Nat) (ρ : BVarIdx → V) (v : V) :
    IOMem M φ σ ρ (b.instantiate1 (.fvar d A) k) v ↔ IOMem M φ (setF σ i (σ d)) ρ (b.instantiate1 (.fvar i A') k) v := by
  rw [IOMem, IOMem, WellDenotedTy, WellDenotedTy, WD_tr (A' := A') hb, eval_tr (A' := A') hb]

theorem IORel_tr : ∀ (b : Expr) (_ : Fresh i b) (k : Nat) (ρ : BVarIdx → V) (v : V),
    IORel M φ σ ρ (b.instantiate1 (.fvar d A) k) v ↔ IORel M φ (setF σ i (σ d)) ρ (b.instantiate1 (.fvar i A') k) v := by
  intro b
  induction b with
  | forallE T B _ ihB =>
    intro hb k ρ v
    have hT : Fresh i T := hb.sub fun l h => by simp [Expr.fvarLeaves, h]
    have hB : Fresh i B := hb.sub fun l h => by simp [Expr.fvarLeaves, h]
    unfold IORel
    rw [IOMem_tr (A' := A') hb]
    refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
    rw [Expr.instantiate1, Expr.instantiate1, IOHered_forallE, IOHered_forallE, WellDenotedTy, WellDenotedTy,
      eval_tr (A' := A') hT, WD_tr (A' := A') hT]
    exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
      (forall_congr' fun y => imp_congr Iff.rfl (ihB hB (k + 1) (push y ρ) _))))
  | _ =>
    intro hb k ρ v
    unfold IORel
    rw [IOMem_tr (A' := A') hb]
    refine or_congr Iff.rfl (or_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩) <;>
    · obtain ⟨_, _, h'⟩ := h.forallE
      simp [Expr.instantiate1] at h'
      first | done | (split at h' <;> (try split at h') <;> exact nomatch h')

theorem FvarsOk_tr (hb : Opens i A b) (h : FvarsOk M φ σ (b.instantiate1 (.fvar d A))) :
    FvarsOk M φ (setF σ i (σ d)) (b.instantiate1 (.fvar i A)) := by
  have old : ∀ l : Nat × Expr, l ∈ (b.instantiate1 (.fvar d A)).fvarLeaves → l.1 ≠ i → Fresh i l.2 →
      setF σ i (σ d) l.1 ∈ˢ eval M φ (setF σ i (σ d)) ρ₀ l.2 ∧ WellDenotedTy M φ (setF σ i (σ d)) ρ₀ l.2 := by
    intro l hl hne hf
    obtain ⟨h1, h2, h3⟩ := h l hl
    rw [WellDenotedTy, WD_congr_leaves _ (hf.agree σ _), eval_congr_leaves _ (hf.agree σ _), setF_ne _ hne]
    exact ⟨h1, h2, h3⟩
  intro l hl
  rcases leaves_inst b 0 hl with h1 | ⟨h1, h2⟩
  · exact old l (leaves_inst_of b 0 h1) (hb.fresh l h1) fun l' h' => hb.fresh l' (leaves_trans b h1 h')
  · rw [Expr.fvarLeaves] at h1
    rcases List.mem_cons.mp h1 with rfl | h1
    · obtain ⟨g1, g2, g3⟩ := h (d, A) (h2 _ _ (by simp [Expr.fvarLeaves]))
      dsimp only at g1 g2 g3 ⊢
      rw [setF_same, WellDenotedTy, WD_congr_leaves _ (hb.dom.agree σ _), eval_congr_leaves _ (hb.dom.agree σ _)]
      exact ⟨g1, g2, g3⟩
    · exact old l (h2 _ _ (by rw [Expr.fvarLeaves]; exact List.mem_cons_of_mem _ h1)) (hb.dom l h1)
        fun l' h' => hb.dom l' (leaves_trans A h1 h')

theorem Body.openF (hB : Body d A b) (hi : Opens i A b) : Frame (max d (i + 1)) (b.instantiate1 (.fvar i A)) :=
  Frame_openF hB.dom hi.ws hB.ws hB.lb hB.lv

theorem Body.open (hB : Body d A b) : Frame (d + 1) (b.instantiate1 (.fvar d A)) := Frame.open hB.dom hB.ws hB.lb hB.lv

/-! ## Results: closed at `i`, opened at `d` -/

/-- A term whose leaves are the opened body's. -/
theorem abs_result {t : Expr} (hB : Body d A b) (hi : Opens i A b) (ht : t.looseBVarsBounded 0 = true)
    (hs : LeavesSub t (b.instantiate1 (.fvar i A))) :
    Body d A (t.abstract1 i) ∧ Opens i A (t.abstract1 i) ∧ (t.abstract1 i).instantiate1 (.fvar i A) = t ∧
      LeavesSub ((t.abstract1 i).instantiate1 (.fvar d A)) (b.instantiate1 (.fvar d A)) := by
  have hcls : ∀ l ∈ (b.instantiate1 (.fvar i A)).fvarLeaves, l = (i, A) ∨ ((l ∈ b.fvarLeaves ∨ l ∈ A.fvarLeaves) ∧ l.1 ≠ i ∧ Fresh i l.2) := by
    intro l hl
    rcases leaves_inst b 0 hl with h | ⟨h, -⟩
    · exact .inr ⟨.inl h, hi.fresh l h, fun l' h' => hi.fresh l' (leaves_trans b h h')⟩
    · rw [Expr.fvarLeaves] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact .inl rfl
      · exact .inr ⟨.inr h, hi.dom l h, fun l' h' => hi.dom l' (leaves_trans A h h')⟩
  have habs := leaves_abs (i := i) t 0 fun l hl hne => by
    rcases hcls l (hs l hl) with rfl | ⟨-, -, h⟩
    · exact absurd rfl hne
    · exact h
  have hround : (t.abstract1 i).instantiate1 (.fvar i A) = t := by
    refine ConLeche.abstract1_instantiate1 t 0 (Expr.fvarConsistent_of_leafCond t fun l hl h1 => ?_) ht
    rcases hcls l (hs l hl) with rfl | ⟨-, h, -⟩
    · rfl
    · exact absurd h1 h
  have hor : ∀ l ∈ (t.abstract1 i).fvarLeaves, l ∈ b.fvarLeaves ∨ l ∈ A.fvarLeaves := fun l hl => by
    obtain ⟨h1, h2⟩ := habs l hl
    rcases hcls l (hs l h1) with rfl | ⟨h, -⟩
    · exact absurd rfl h2
    · exact h
  refine ⟨⟨hB.dom, Expr.WScoped_of_leaves _ fun l hl => ?_, ConLeche.looseBVarsBounded_abstract1 t 0 ht, fun l hl => ?_⟩,
    ⟨hi.ws, fun l hl => (habs l hl).2⟩, hround, fun l hl => ?_⟩
  · rcases hor l hl with h | h
    · exact Expr.WScoped_leaves b hB.ws l h
    · exact Expr.WScoped_leaves A hB.dom.1 l h
  · rcases hor l hl with h | h
    · exact hB.lv l h
    · exact hB.dom.2.2 l h
  · rcases leaves_inst (t.abstract1 i) 0 hl with h | ⟨h, h'⟩
    · obtain ⟨h1, h2⟩ := habs l h
      rcases leaves_inst b 0 (hs l h1) with h3 | ⟨h3, h4⟩
      · exact leaves_inst_of b 0 h3
      · rw [Expr.fvarLeaves] at h3
        rcases List.mem_cons.mp h3 with rfl | h3
        · exact absurd rfl h2
        · exact h4 _ _ (by rw [Expr.fvarLeaves]; exact List.mem_cons_of_mem _ h3)
    · have h1 : (i, A) ∈ t.fvarLeaves := hround ▸ h' (.fvar i A) (i, A) (by simp [Expr.fvarLeaves])
      rcases leaves_inst b 0 (hs _ h1) with h2 | ⟨-, h2⟩
      · exact absurd rfl (hi.fresh _ h2)
      · exact h2 _ l h

/-! ## The claims -/

theorem defEq_tr {b₁ b₂ : Expr} (h₁ : Body d A b₁) (h₂ : Body d A b₂) (i₁ : Opens i A b₁) (i₂ : Opens i A b₂)
    (h : ∀ d, DefEqSem M φ d (b₁.instantiate1 (.fvar i A)) (b₂.instantiate1 (.fvar i A))) :
    DefEqSem M φ (d + 1) (b₁.instantiate1 (.fvar d A)) (b₂.instantiate1 (.fvar d A)) := by
  intro _ _ σ hσ₁ hσ₂ hw₁ hw₂ hn₁ hn₂
  rw [eval_tr (A' := A) i₁.fresh] at hn₁ ⊢
  rw [eval_tr (A' := A) i₂.fresh] at hn₂ ⊢
  exact h _ (h₁.openF i₁) (h₂.openF i₂) _ (FvarsOk_tr i₁ hσ₁) (FvarsOk_tr i₂ hσ₂)
    ((WD_tr i₁.fresh 0 _).mp hw₁) ((WD_tr i₂.fresh 0 _).mp hw₂) hn₁ hn₂

theorem defEqU_tr {b₁ b₂ : Expr} (h₁ : Body d A b₁) (h₂ : Body d A b₂) (i₁ : Opens i A b₁) (i₂ : Opens i A b₂)
    (h : ∀ d, DefEqSemU M φ d (b₁.instantiate1 (.fvar i A)) (b₂.instantiate1 (.fvar i A))) :
    DefEqSemU M φ (d + 1) (b₁.instantiate1 (.fvar d A)) (b₂.instantiate1 (.fvar d A)) := by
  intro _ _ σ hσ₁ hσ₂ hw₁ hw₂
  rw [eval_tr (A' := A) i₁.fresh, eval_tr (A' := A) i₂.fresh]
  exact h _ (h₁.openF i₁) (h₂.openF i₂) _ (FvarsOk_tr i₁ hσ₁) (FvarsOk_tr i₂ hσ₂)
    ((WD_tr i₁.fresh 0 _).mp hw₁) ((WD_tr i₂.fresh 0 _).mp hw₂)

theorem full_tr {t : Expr} (hB : Body d A b) (hi : Opens i A b)
    (h : ∀ d, InferSemFull M φ d (b.instantiate1 (.fvar i A)) t) :
    InferSemFull M φ (d + 1) (b.instantiate1 (.fvar d A)) ((t.abstract1 i).instantiate1 (.fvar d A)) := by
  intro _
  obtain ⟨hf, hs, hrow⟩ := h _ (hB.openF hi)
  obtain ⟨hB', hi', hr, hs'⟩ := abs_result hB hi hf.2.1 hs
  refine ⟨hB'.open, hs', fun σ hσ => ?_⟩
  have := hrow _ (FvarsOk_tr hi hσ)
  rw [← hr] at this
  rw [WellDenotedTy, WD_tr (A' := A) hi.fresh, WD_tr (A' := A) hi'.fresh, eval_tr (A' := A) hi.fresh, eval_tr (A' := A) hi'.fresh]
  exact this

theorem ioNeutral_open {x y : Nat} : ∀ (b : Expr) (k : Nat),
    (b.instantiate1 (.fvar x A) k).ioNeutral = (b.instantiate1 (.fvar y A) k).ioNeutral := by
  intro b
  induction b with
  | app f a ihf _ =>
    intro k
    have := ihf k
    simpa [Expr.instantiate1, Expr.ioNeutral, Expr.getAppFn] using this
  | bvar i =>
    intro k
    simp only [Expr.instantiate1]
    split
    · rfl
    · rfl
  | _ => intro k; rfl

theorem io_tr {t : Expr} (hB : Body d A b) (hi : Opens i A b)
    (h : ∀ d, InferSemIO M φ d (b.instantiate1 (.fvar i A)) t) :
    InferSemIO M φ (d + 1) (b.instantiate1 (.fvar d A)) ((t.abstract1 i).instantiate1 (.fvar d A)) := by
  intro _
  obtain ⟨hf, hs, hrow⟩ := h _ (hB.openF hi)
  obtain ⟨hB', hi', hr, hs'⟩ := abs_result hB hi hf.2.1 hs
  refine ⟨hB'.open, hs', fun σ hσ hw => ?_⟩
  have := hrow _ (FvarsOk_tr hi hσ) ((WD_tr hi.fresh 0 _).mp hw)
  rw [← hr] at this
  rw [IORelN, ioNeutral_open (y := i), IORel_tr (A' := A) _ hi'.fresh, IOMem_tr (A' := A) hi'.fresh, eval_tr (A' := A) hi.fresh]
  exact this

theorem red_tr {t : Expr} (hB : Body d A b) (hi : Opens i A b)
    (h : ∀ d, RedSem M φ d (b.instantiate1 (.fvar i A)) t) :
    RedSem M φ (d + 1) (b.instantiate1 (.fvar d A)) ((t.abstract1 i).instantiate1 (.fvar d A)) := by
  intro _
  obtain ⟨hf, hs, hrow⟩ := h _ (hB.openF hi)
  obtain ⟨hB', hi', hr, hs'⟩ := abs_result hB hi hf.2.1 hs
  refine ⟨hB'.open, hs', fun σ hσ hw hn => ?_⟩
  rw [eval_tr (A' := A) hi.fresh] at hn
  have := hrow _ (FvarsOk_tr hi hσ) ((WD_tr hi.fresh 0 _).mp hw) hn
  rw [← hr] at this
  rw [WD_tr (A' := A) hi'.fresh, eval_tr (A' := A) hi.fresh, eval_tr (A' := A) hi'.fresh]
  exact this

theorem propPt_tr (hB : Body d A b) (hi : Opens i A b) (h : ∀ d, PropPt M φ d (b.instantiate1 (.fvar i A))) :
    PropPt M φ (d + 1) (b.instantiate1 (.fvar d A)) := by
  intro _ σ v hσ hv
  exact h _ (hB.openF hi) _ v (FvarsOk_tr hi hσ) ((IORel_tr (A' := A) _ hi.fresh 0 _ v).mp hv)

end NM.Sh
