import ConLeche.Verify.Knot
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.Subst

/-!
# NM/Blk/WhnfQ: head reduction by steps

**`WhR env k e₀ e`**: con-leche's reduction loop answers at `e₀` what it answers at `e`, `k` unfoldings later.
**`WhR.zeta`, `WhR.beta`, `WhR.delta`**: the steps of the program; **`WhR.done`**: at a stuck head the answer is the term.
-/

namespace NM.Blk
open ConLeche

/-- The checker's record of functions. -/
abbrev rV (env : Env) : CoreFns := pureFns .verified false env

/-- Same answer, `k` unfoldings later. -/
def WhR (env : Env) (k : Nat) (e₀ e : Expr) : Prop := ∀ d n, whnfLoop (rV env) env d (n + k + 1) e₀ = whnfLoop (rV env) env d (n + 1) e

/-- The constants whose applications to literals are computed. -/
def NatOp (c : Name) : Prop := c = natSuccName ∨ c = byteArraySizeName ∨ c = byteArrayGetAsNatName ∨
  (c = natAddName ∨ c = natSubName ∨ c = natMulName ∨ c = natPowName ∨ c = natBeqName ∨ c = natBleName ∨ c = natDivName ∨ c = natModName ∨ c = natGcdName ∨
    c = natLandName ∨ c = natLorName ∨ c = natXorName ∨ c = natShiftLeftName ∨ c = natShiftRightName)

/-- A head that no rule but unfolding moves. -/
def StkH (env : Env) : Expr → Prop
  | .sort _ | .fvar _ _ | .forallE _ _ | .lit _ => True
  | .const c _ => ¬ NatOp c ∧ ∀ cv mI rP isK rules, env.find? c ≠ some (.recInfo cv mI rP isK rules)
  | _ => False

variable {env : Env} {e e₀ : Expr} {k : Nat}

theorem core_eq (d : Nat) (e : Expr) : whnfCore .verified false env d e = whnfCoreBody .verified (rV env) env false d e := whnfCore_unfold env d e

theorem core_app {x y : Expr} (d : Nat) (h : whnfCore .verified false env d x = whnfCore .verified false env d y) (a : Expr) : whnfCore .verified false env d (.app x a) = whnfCore .verified false env d (.app y a) := by
  rw [core_eq, core_eq]
  simp only [whnfCoreBody, whnfCore_def, h]

theorem core_apps {x y : Expr} (d : Nat) (h : whnfCore .verified false env d x = whnfCore .verified false env d y) : ∀ as : List Expr, whnfCore .verified false env d (Expr.mkAppN x as) = whnfCore .verified false env d (Expr.mkAppN y as) := by
  intro as
  induction as generalizing x y with
  | nil => exact h
  | cons a as ih => exact ih (core_app d h a)

theorem core_let (d : Nat) (t v b : Expr) : whnfCore .verified false env d (.letE t v b) = whnfCore .verified false env d (b.instantiate1 v) := by
  rw [core_eq]; rfl

theorem core_beta (d : Nat) (t b a : Expr) : whnfCore .verified false env d (.app (.lam t b) a) = whnfCore .verified false env d (b.instantiate1 a) := by
  have h : whnfCore .verified false env d (.lam t b) = .ok (.lam t b) := by rw [core_eq]; rfl
  rw [core_eq]
  simp only [whnfCoreBody, whnfCore_def, h, bind, Except.bind]

/-- A term with a stuck head is no λ. -/
theorem stk_lam : ∀ {e : Expr}, StkH env e.getAppFn → ∀ t b, e ≠ .lam t b := by
  intro e h t b he; subst he; exact h

theorem iota_none (d : Nat) (h : StkH env e.getAppFn) : iotaRec .verified (rV env) env d e = .ok none := by
  unfold iotaRec
  cases hf : e.getAppFn <;> rw [hf] at h <;> first | exact h.elim | rfl | skip
  rename_i c us
  dsimp only
  cases hc : env.find? c with
  | none => rfl
  | some ci => cases ci <;> first | rfl | exact absurd hc (h.2 _ _ _ _ _)

theorem core_stk (d : Nat) : ∀ {e : Expr}, StkH env e.getAppFn → whnfCore .verified false env d e = .ok e := by
  intro e
  induction e with
  | app f a ih _ =>
    intro h
    have hf := ih h
    have hi : iotaRec .verified (rV env) env d (.app f a) = .ok none := iota_none d h
    rw [core_eq]
    simp only [whnfCoreBody, whnfCore_def, hf, bind, Except.bind]
    split
    · rename_i t b; exact absurd rfl (stk_lam (env := env) (e := .lam t b) h t b)
    · rw [hi]; rfl
  | _ => intro h; first | exact h.elim | (rw [core_eq]; rfl)

theorem nat_none (d : Nat) (h : StkH env e.getAppFn) : reduceNat (rV env) env d e = .ok none := by
  unfold reduceNat
  split
  · rename_i c a
    have h : ¬ NatOp c := h.1
    unfold NatOp at h
    simp only [not_or] at h
    simp only [h.1, h.2.1, false_and, ite_false]; rfl
  · rename_i c a b
    have h : ¬ NatOp c := h.1
    unfold NatOp at h
    simp only [not_or] at h
    simp only [h, or_self, ite_false]; rfl
  · rfl

theorem loop_congr {x y : Expr} (d n : Nat) (h : whnfCore .verified false env d x = whnfCore .verified false env d y) : whnfLoop (rV env) env d (n + 1) x = whnfLoop (rV env) env d (n + 1) y := by
  simp only [whnfLoop, whnfStep, whnfCore_def, h]

theorem WhR.refl (env : Env) (e : Expr) : WhR env 0 e e := fun _ _ => rfl

theorem WhR.zeta {t v b : Expr} {as : List Expr} (h : WhR env k e₀ (Expr.mkAppN (.letE t v b) as)) : WhR env k e₀ (Expr.mkAppN (b.instantiate1 v) as) :=
  fun d n => (h d n).trans (loop_congr d n (core_apps d (core_let d t v b) as))

theorem WhR.beta {t b a : Expr} {as : List Expr} (h : WhR env k e₀ (Expr.mkAppN (.lam t b) (a :: as))) : WhR env k e₀ (Expr.mkAppN (b.instantiate1 a) as) :=
  fun d n => (h d n).trans (loop_congr d n (core_apps d (core_beta d t b a) as))

theorem WhR.delta {c : Name} {us : List Level} {as : List Expr} {cv : ConstantVal} {v : Expr} {r : ReducibilityHint} (h : WhR env k e₀ (Expr.mkAppN (.const c us) as)) (hc : env.find? c = some (.defnInfo cv v r)) (hn : ¬ NatOp c) (hl : us.length = cv.levelParams.length) :
    WhR env (k + 1) e₀ (Expr.mkAppN (v.instantiateLevelParams cv.levelParams us) as) := fun d n => by
  have h0 : StkH env (Expr.mkAppN (.const c us) as).getAppFn := by
    rw [Expr.getAppFn_mkAppN]; exact ⟨hn, fun _ _ _ _ _ q => by rw [hc] at q; exact nomatch q⟩
  have hu : unfoldDefinition env (Expr.mkAppN (.const c us) as) = some (Expr.mkAppN (v.instantiateLevelParams cv.levelParams us) as) := by
    unfold unfoldDefinition
    rw [Expr.getAppFn_mkAppN, Expr.getAppArgs_mkAppN]
    simp only [Expr.getAppFn, hc, hl, ite_true, Expr.getAppArgs, List.nil_append]
  rw [show n + (k + 1) + 1 = (n + 1) + k + 1 by omega, h d (n + 1)]
  show whnfStep _ _ _ _ _ = _
  simp only [whnfStep, whnfCore_def, core_stk d h0, nat_none d h0, hu, bind, Except.bind]

/-- No unfolding at the head. -/
def NoDl (env : Env) : Expr → Prop
  | .const c _ => ∀ cv v r, env.find? c ≠ some (.defnInfo cv v r)
  | _ => True

theorem WhR.fin (h : WhR env k e₀ e) (hk : k < 2 ^ 62) (he : ∀ d n, whnfLoop (rV env) env d (n + 1) e = .ok e) (d : Nat) : whnf .verified false env d e₀ = .ok e := by
  rw [whnf_unfold]
  show whnfLoop (rV env) env d whnfLoopFuel e₀ = _
  have hf : whnfLoopFuel = (2 ^ 62 - 1 - k) + k + 1 := by
    have : whnfLoopFuel = 2 ^ 62 := by unfold whnfLoopFuel; rfl
    omega
  rw [hf, h d _]; exact he d _

theorem WhR.done (h : WhR env k e₀ e) (hk : k < 2 ^ 62) (hs : StkH env e.getAppFn) (hd : NoDl env e.getAppFn) (d : Nat) : whnf .verified false env d e₀ = .ok e := by
  refine h.fin hk (fun d n => ?_) d
  have hu : unfoldDefinition env e = none := by
    unfold unfoldDefinition
    cases hf : e.getAppFn <;> try rfl
    rename_i c us
    rw [hf] at hd
    dsimp only
    cases hc : env.find? c with
    | none => rfl
    | some ci => cases ci <;> first | rfl | exact absurd hc (hd _ _ _)
  show whnfStep _ _ _ _ _ = _
  simp only [whnfStep, whnfCore_def, core_stk d hs, nat_none d hs, hu, bind, Except.bind]; rfl

theorem WhR.lam {t b : Expr} (h : WhR env k e₀ (.lam t b)) (hk : k < 2 ^ 62) (d : Nat) : whnf .verified false env d e₀ = .ok (.lam t b) := by
  refine h.fin hk (fun d n => ?_) d
  have hc : whnfCore .verified false env d (.lam t b) = .ok (.lam t b) := by rw [core_eq]; rfl
  show whnfStep _ _ _ _ _ = _
  simp only [whnfStep, whnfCore_def, hc, bind, Except.bind]; rfl

/-! ### More constants -/

/-- **`env'` has the constants of `env`, and otherwise only families and constructors**: head reduction is the same. -/
def EnvX (env env' : Env) : Prop := (∀ n ci, env.find? n = some ci → env'.find? n = some ci) ∧
  ∀ n, env.find? n = none → ∀ ci, env'.find? n = some ci → (∃ cv caps, ci = .indInfo cv caps) ∨ ∃ cv np nf T, ci = .ctorInfo cv np nf T

theorem EnvX.refl (env : Env) : EnvX env env := ⟨fun _ _ h => h, fun n h ci h' => by rw [h] at h'; exact nomatch h'⟩

theorem EnvX.trans {env env' env'' : Env} (h : EnvX env env') (h' : EnvX env' env'') : EnvX env env'' := by
  refine ⟨fun n ci q => h'.1 n ci (h.1 n ci q), fun n q ci q' => ?_⟩
  cases hc : env'.find? n with
  | none => exact h'.2 n hc ci q'
  | some c =>
    have := h'.1 n c hc
    rw [q'] at this
    obtain rfl := Option.some.inj this
    exact h.2 n q ci hc

theorem EnvX.stk {env' : Env} (h : EnvX env env') {f : Expr} (hs : StkH env f) : StkH env' f := by
  cases f with
  | const c us =>
    refine ⟨hs.1, fun cv mI rP isK rules q => ?_⟩
    cases hc : env.find? c with
    | none => rcases h.2 c hc _ q with ⟨_, _, e⟩ | ⟨_, _, _, _, e⟩ <;> exact nomatch e
    | some ci =>
      have := h.1 c ci hc
      rw [q] at this
      obtain rfl := Option.some.inj this
      exact hs.2 _ _ _ _ _ hc
  | _ => exact hs

theorem EnvX.nodl {env' : Env} (h : EnvX env env') {f : Expr} (hs : NoDl env f) : NoDl env' f := by
  cases f with
  | const c us =>
    intro cv v r q
    cases hc : env.find? c with
    | none => rcases h.2 c hc _ q with ⟨_, _, e⟩ | ⟨_, _, _, _, e⟩ <;> exact nomatch e
    | some ci =>
      have := h.1 c ci hc
      rw [q] at this
      obtain rfl := Option.some.inj this
      exact hs _ _ _ hc
  | _ => trivial

/-- Instantiation at a closed value needs no lifting. -/
theorem instLift_one {a : Expr} (ha : a.looseBVarsBounded 0 = true) : ∀ (e : Expr) (d : Nat), e.instantiateLift [a] d = e.instantiate1 a d := by
  intro e
  induction e with
  | bvar i =>
    intro d
    rw [Expr.instantiateLift, Expr.instantiate1]
    by_cases h1 : i < d
    · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : i = d
      · subst h2
        rw [dite_eq_left (by simp), ite_eq_left rfl]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        exact Expr.liftLooseBVars_eq_self ha
      · rw [dite_eq_right (by simp only [List.length_singleton]; omega), ite_eq_right h2, ite_eq_left (by omega)]; rfl
  | fvar | sort | const | lit => intro _; rfl
  | app f a h1 h2 | lam f a h1 h2 | forallE f a h1 h2 => intro d; rw [Expr.instantiateLift, h1, h2, Expr.instantiate1]
  | letE T v b h1 h2 h3 => intro d; rw [Expr.instantiateLift, h1, h2, h3, Expr.instantiate1]
  | proj s i e h1 => intro d; rw [Expr.instantiateLift, h1, Expr.instantiate1]
end NM.Blk
#print axioms NM.Blk.instLift_one
#print axioms NM.Blk.WhR.done
#print axioms NM.Blk.WhR.lam
#print axioms NM.Blk.WhR.delta
