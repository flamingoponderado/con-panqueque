import ConPanqueque.NM.Blk.AbsOpen
import ConLeche.Model.Inductives.OpsLane

/-!
# NM/Blk/SemOps: an operations record that answers what is true

con-leche's block theorem holds for any operations record whose answers are semantic rows
(`OpsSoundAt`).  `semOps V env₀ M₀ s` is the record that answers `ok` exactly where the row holds, at the
models of every extension.  So a checker shows that con-leche's block check accepts by showing rows, and
need not say what its own inference would have answered.

`inferType` must give one type.  Where a sort is one, it is preferred: first one that is `0`, then one
that is at most `s` (the sort of the block's families), then any.  These are the sorts for which the block
check asks.
-/

namespace NM.Blk
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules
open ConLeche.Verify (Res EnvExt)

universe w

/-- **At the models of the extensions of `env`** that agree with `M₀` on `env₀`. -/
def AtExt (V : Type w) [SetTheory V] (env₀ : Env) (M₀ : Name → List Nat → V) (env : Env)
    (P : (Name → List Nat → V) → (Name → Nat) → Prop) : Prop :=
  ∀ env', env' = env ∨ EnvExt env env' → ∀ m : EnvModel V env', AgreeOn env₀ M₀ m.M → OffBase env' m.M → ∀ φ, P m.M φ

section
variable (V : Type w) [SetTheory V] (env₀ : Env) (M₀ : Name → List Nat → V)

/-- A term that `inferType` may be asked about. -/
def SynOk (env : Env) (e : Expr) : Prop := Res env e ∧ e.looseBVarsBounded 0 = true

/-- `t` is a type of `e`. -/
def InfRow (env : Env) (d : Nat) (e t : Expr) : Prop :=
  SynOk env e ∧ AtExt V env₀ M₀ env fun M φ => InferSemFull M φ d e t

open Classical in
/-- The answer of `inferType`. -/
noncomputable def semInfer (s : Level) (env : Env) (d : Nat) (e : Expr) : CheckM Expr :=
  if h : ∃ u : Level, Level.isEquiv u .zero = true ∧ InfRow V env₀ M₀ env d e (.sort u) then
    .ok (.sort h.choose)
  else if h : ∃ u : Level, Level.leq u s = true ∧ InfRow V env₀ M₀ env d e (.sort u) then
    .ok (.sort h.choose)
  else if h : ∃ u : Level, InfRow V env₀ M₀ env d e (.sort u) then .ok (.sort h.choose)
  else if h : ∃ t, InfRow V env₀ M₀ env d e t then .ok h.choose
  else .error (.internal "no type")

open Classical in
/-- **The record.** -/
noncomputable def semOps (s : Level) : CheckerOps CheckM where
  inferType := semInfer V env₀ M₀ s
  isDefEq env d a b := .ok (decide (AtExt V env₀ M₀ env fun M φ => DefEqSem M φ d a b))
  ensureSort _ _ t := match t with
    | .sort u => .ok u
    | _ => .error (.internal "no sort")
  whnf := ConLeche.whnf .verified false
  hasType env d a ty := .ok (decide (Res env a ∧ AtExt V env₀ M₀ env fun M φ => HasTySem M φ d a ty))
  eqTyped env d a b := .ok (decide (AtExt V env₀ M₀ env fun M φ => EqTySem M φ d a b))
end

section
variable {V : Type w} [SetTheory V] {env₀ : Env} {M₀ : Name → List Nat → V} {s : Level}

theorem semInfer_row {env : Env} {d : Nat} {e t : Expr} (h : semInfer V env₀ M₀ s env d e = .ok t) :
    InfRow V env₀ M₀ env d e t := by
  unfold semInfer at h
  split at h
  · rename_i q; obtain rfl := Except.ok.inj h; exact q.choose_spec.2
  split at h
  · rename_i q; obtain rfl := Except.ok.inj h; exact q.choose_spec.2
  split at h
  · rename_i q; obtain rfl := Except.ok.inj h; exact q.choose_spec
  split at h
  · rename_i q; obtain rfl := Except.ok.inj h; exact q.choose_spec
  · exact nomatch h

/-- **`inferType` answers where there is a type.** -/
theorem semInfer_ok {env : Env} {d : Nat} {e t : Expr} (h : InfRow V env₀ M₀ env d e t) :
    ∃ t', (semOps V env₀ M₀ s).inferType env d e = .ok t' := by
  show ∃ t', semInfer V env₀ M₀ s env d e = .ok t'
  unfold semInfer
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  · rw [dite_eq_left ⟨t, h⟩]; exact ⟨_, rfl⟩

/-- **`inferType`, then `ensureSort`, at a type**: a sort, `0` if `0` is one, and at most `s` if a sort
at most `s` is one. -/
theorem semSort_ok {env : Env} {d : Nat} {e : Expr} {u : Level}
    (h : InfRow V env₀ M₀ env d e (.sort u)) :
    ∃ t v, (semOps V env₀ M₀ s).inferType env d e = .ok t ∧ (semOps V env₀ M₀ s).ensureSort env d t = .ok v ∧
      (Level.isEquiv u .zero = true → Level.isEquiv v .zero = true) ∧
      (Level.leq u s = true → Level.isEquiv v .zero = true ∨ Level.leq v s = true) := by
  show ∃ t v, semInfer V env₀ M₀ s env d e = .ok t ∧ _
  unfold semInfer
  split
  · rename_i q; exact ⟨_, _, rfl, rfl, fun _ => q.choose_spec.1, fun _ => .inl q.choose_spec.1⟩
  rename_i n0
  split
  · rename_i q
    exact ⟨_, _, rfl, rfl, fun z => absurd ⟨u, z, h⟩ n0, fun _ => .inr q.choose_spec.1⟩
  rename_i n1
  rw [dite_eq_left ⟨u, h⟩]
  exact ⟨_, _, rfl, rfl, fun z => absurd ⟨u, z, h⟩ n0, fun z => absurd ⟨u, z, h⟩ n1⟩

open Classical in
theorem semDefEq {env : Env} {d : Nat} {a b : Expr} :
    (semOps V env₀ M₀ s).isDefEq env d a b = .ok true ↔
      AtExt V env₀ M₀ env fun M φ => DefEqSem M φ d a b := by
  show Except.ok (decide _) = Except.ok true ↔ _
  exact ⟨fun h => of_decide_eq_true (Except.ok.inj h), fun h => congrArg _ (decide_eq_true h)⟩

open Classical in
theorem semHas {env : Env} {d : Nat} {a ty : Expr} :
    (semOps V env₀ M₀ s).hasType env d a ty = .ok true ↔
      Res env a ∧ AtExt V env₀ M₀ env fun M φ => HasTySem M φ d a ty := by
  show Except.ok (decide _) = Except.ok true ↔ _
  exact ⟨fun h => of_decide_eq_true (Except.ok.inj h), fun h => congrArg _ (decide_eq_true h)⟩

open Classical in
theorem semEqTy {env : Env} {d : Nat} {a b : Expr} :
    (semOps V env₀ M₀ s).eqTyped env d a b = .ok true ↔
      AtExt V env₀ M₀ env fun M φ => EqTySem M φ d a b := by
  show Except.ok (decide _) = Except.ok true ↔ _
  exact ⟨fun h => of_decide_eq_true (Except.ok.inj h), fun h => congrArg _ (decide_eq_true h)⟩

noncomputable instance : OpsW (semOps V env₀ M₀ s) where
  ex := rfl
  res h _ := (semInfer_row h).1.1
  resT h _ := (semHas.mp h).1

noncomputable instance : OpsSoundAt V (semOps V env₀ M₀ s) env₀ M₀ where
  infer h m ha ho φ := (semInfer_row h).2 _ (.inl rfl) m ha ho φ
  defeq h m ha ho φ := semDefEq.mp h _ (.inl rfl) m ha ho φ
  ensureSort {env d t u} h m _ _ φ := by
    have h : (match t with
      | .sort u => (.ok u : CheckM Level)
      | _ => .error (.internal "no sort")) = .ok u := h
    split at h
    · obtain rfl := Except.ok.inj h; exact Rules.Red.refl_sound
    · exact nomatch h
  hasType h m ha ho φ := (semHas.mp h).2 _ (.inl rfl) m ha ho φ
  eqTyped h m ha ho φ := semEqTy.mp h _ (.inl rfl) m ha ho φ
  inferBv h := (semInfer_row h).1.2
  spineExt {env₁ env d ds T} he _ _ h m ha ho φ :=
    checkSpineAt_rows (fun h' => (semHas.mp h').2 _ (.inr he) m ha ho φ) h
end

#print axioms NM.Blk.semSort_ok
end NM.Blk
