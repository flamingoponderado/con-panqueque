import ConLeche.Verify.LooseBVar
import ConLeche.Verify.InstList
import ConLeche.Verify.Shift
import ConLeche.Verify.IotaReduct

/-!
# NM/Subst: the substitution algebra of closures

Syntactic facts about `Expr.instantiateList` that the environment machine's readback rests on,
stated on the exact loose-index predicate `Expr.hasLooseBVar` (so that they apply to TRIMMED
environments: slots a term does not use may hold anything, or be missing at the top).

* `instantiateList_congr`: two environments agreeing (with closed entries) at the loose indices
  of a term instantiate it alike — frame trimming.
* `instantiateList_closed`: the instance of a covered term is closed.
* `instantiateList_append`: instantiating at `vs ++ ws` is instantiating at `ws` past `vs`, then
  at `vs` — opening binders of a closure (β, multi-binder β, ζ).
* `stripLams_instantiateList`, `hasLooseBVar_of_stripLams`: λ-telescopes under instantiation.
-/

namespace NM
open ConLeche

/-- A term with no loose index at or above `k` is bounded by `k`. -/
theorem bounded_of_noLoose : ∀ (e : Expr) (k : Nat),
    (∀ i, k ≤ i → e.hasLooseBVar i = false) → e.looseBVarsBounded k = true := by
  intro e
  induction e with
  | bvar j =>
    intro k h
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq]
    refine Nat.lt_of_not_le fun hk => ?_
    have := h j hk
    simp [Expr.hasLooseBVar] at this
  | fvar _ _ => intro k _; rfl
  | sort _ => intro k _; rfl
  | const _ _ => intro k _; rfl
  | lit _ => intro k _; rfl
  | app f a ihf iha =>
    intro k h
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨ihf k fun i hi => by have := h i hi; simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at this; exact this.1,
      iha k fun i hi => by have := h i hi; simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at this; exact this.2⟩
  | lam ty b iht ihb =>
    intro k h
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true]
    refine ⟨iht k fun i hi => by have := h i hi; simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at this; exact this.1,
      ihb (k + 1) fun i hi => ?_⟩
    obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have := h i (by omega)
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at this; exact this.2
  | forallE ty b iht ihb =>
    intro k h
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true]
    refine ⟨iht k fun i hi => by have := h i hi; simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at this; exact this.1,
      ihb (k + 1) fun i hi => ?_⟩
    obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have := h i (by omega)
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at this; exact this.2
  | letE ty v b iht ihv ihb =>
    intro k h
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true]
    refine ⟨⟨iht k fun i hi => by have := h i hi; simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at this; exact this.1.1,
      ihv k fun i hi => by have := h i hi; simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at this; exact this.1.2⟩,
      ihb (k + 1) fun i hi => ?_⟩
    obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have := h i (by omega)
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at this; exact this.2
  | proj _ _ e ih =>
    intro k h
    simp only [Expr.looseBVarsBounded]
    exact ih k fun i hi => by have := h i hi; simpa only [Expr.hasLooseBVar] using this

/-- The environment `vs` binds, by a closed term, every loose index of `e` at or above the
cursor `d`. -/
def CoversE (e : Expr) (d : Nat) (vs : List Expr) : Prop :=
  ∀ i, e.hasLooseBVar (d + i) = true → ∃ x, vs[i]? = some x ∧ x.looseBVarsBounded 0 = true

theorem CoversE.app {f a : Expr} {d : Nat} {vs : List Expr} (h : CoversE (.app f a) d vs) :
    CoversE f d vs ∧ CoversE a d vs :=
  ⟨fun i hi => h i (by simp [Expr.hasLooseBVar, hi]), fun i hi => h i (by simp [Expr.hasLooseBVar, hi])⟩

theorem CoversE.lam {ty b : Expr} {d : Nat} {vs : List Expr} (h : CoversE (.lam ty b) d vs) :
    CoversE ty d vs ∧ CoversE b (d + 1) vs :=
  ⟨fun i hi => h i (by simp [Expr.hasLooseBVar, hi]),
    fun i hi => h i (by simp only [Expr.hasLooseBVar, Bool.or_eq_true]; right; rw [← hi]; congr 1; omega)⟩

theorem CoversE.forallE {ty b : Expr} {d : Nat} {vs : List Expr} (h : CoversE (.forallE ty b) d vs) :
    CoversE ty d vs ∧ CoversE b (d + 1) vs :=
  ⟨fun i hi => h i (by simp [Expr.hasLooseBVar, hi]),
    fun i hi => h i (by simp only [Expr.hasLooseBVar, Bool.or_eq_true]; right; rw [← hi]; congr 1; omega)⟩

theorem CoversE.letE {ty v b : Expr} {d : Nat} {vs : List Expr} (h : CoversE (.letE ty v b) d vs) :
    CoversE ty d vs ∧ CoversE v d vs ∧ CoversE b (d + 1) vs :=
  ⟨fun i hi => h i (by simp [Expr.hasLooseBVar, hi]), fun i hi => h i (by simp [Expr.hasLooseBVar, hi]),
    fun i hi => h i (by simp only [Expr.hasLooseBVar, Bool.or_eq_true]; right; rw [← hi]; congr 1; omega)⟩

theorem CoversE.proj {s : Name} {j : Nat} {e : Expr} {d : Nat} {vs : List Expr}
    (h : CoversE (.proj s j e) d vs) : CoversE e d vs :=
  fun i hi => h i (by simpa [Expr.hasLooseBVar] using hi)

/-- The instance of a `bvar` the environment binds by a closed term is that term. -/
theorem instantiateList_bvar_of_get {vs : List Expr} {j d : Nat} {x : Expr} (hjd : d ≤ j)
    (hx : vs[j - d]? = some x) (hc : x.looseBVarsBounded 0 = true) :
    (Expr.bvar j).instantiateList vs d = x := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  rw [Expr.instantiateList]
  simp only [show ¬ j < d by omega, ↓reduceIte, hlt, ↓reduceDIte]
  exact Expr.instantiateList_eq_self (Expr.looseBVarsBounded_mono (Nat.zero_le d) hc)

/-- **Frame trimming, syntactically**: environments that agree at the loose indices of a term
instantiate it alike. -/
theorem instantiateList_congr : ∀ (e : Expr) (d : Nat) (vs ws : List Expr),
    (∀ i, e.hasLooseBVar (d + i) = true →
      ∃ x, vs[i]? = some x ∧ ws[i]? = some x ∧ x.looseBVarsBounded 0 = true) →
    e.instantiateList vs d = e.instantiateList ws d := by
  intro e
  induction e with
  | bvar j =>
    intro d vs ws h
    by_cases hjd : j < d
    · simp [Expr.instantiateList, hjd]
    · obtain ⟨x, h1, h2, hc⟩ := h (j - d) (by simp [Expr.hasLooseBVar]; omega)
      rw [instantiateList_bvar_of_get (by omega) h1 hc, instantiateList_bvar_of_get (by omega) h2 hc]
  | fvar _ _ => intro d vs ws _; simp [Expr.instantiateList]
  | sort _ => intro d vs ws _; simp [Expr.instantiateList]
  | const _ _ => intro d vs ws _; simp [Expr.instantiateList]
  | lit _ => intro d vs ws _; simp [Expr.instantiateList]
  | app f a ihf iha =>
    intro d vs ws h
    simp only [Expr.instantiateList]
    rw [ihf d vs ws fun i hi => h i (by simp [Expr.hasLooseBVar, hi]),
      iha d vs ws fun i hi => h i (by simp [Expr.hasLooseBVar, hi])]
  | lam ty b iht ihb =>
    intro d vs ws h
    simp only [Expr.instantiateList]
    rw [iht d vs ws fun i hi => h i (by simp [Expr.hasLooseBVar, hi]),
      ihb (d + 1) vs ws fun i hi => h i (by
        simp only [Expr.hasLooseBVar, Bool.or_eq_true]; right; rw [← hi]; congr 1; omega)]
  | forallE ty b iht ihb =>
    intro d vs ws h
    simp only [Expr.instantiateList]
    rw [iht d vs ws fun i hi => h i (by simp [Expr.hasLooseBVar, hi]),
      ihb (d + 1) vs ws fun i hi => h i (by
        simp only [Expr.hasLooseBVar, Bool.or_eq_true]; right; rw [← hi]; congr 1; omega)]
  | letE ty v b iht ihv ihb =>
    intro d vs ws h
    simp only [Expr.instantiateList]
    rw [iht d vs ws fun i hi => h i (by simp [Expr.hasLooseBVar, hi]),
      ihv d vs ws fun i hi => h i (by simp [Expr.hasLooseBVar, hi]),
      ihb (d + 1) vs ws fun i hi => h i (by
        simp only [Expr.hasLooseBVar, Bool.or_eq_true]; right; rw [← hi]; congr 1; omega)]
  | proj _ _ e ih =>
    intro d vs ws h
    simp only [Expr.instantiateList]
    rw [ih d vs ws fun i hi => h i (by simpa [Expr.hasLooseBVar] using hi)]

/-- **The instance of a covered term is closed** (bounded by the cursor). -/
theorem instantiateList_closed : ∀ (e : Expr) (d : Nat) (vs : List Expr), CoversE e d vs →
    (e.instantiateList vs d).looseBVarsBounded d = true := by
  intro e
  induction e with
  | bvar j =>
    intro d vs h
    by_cases hjd : j < d
    · simp [Expr.instantiateList, hjd, Expr.looseBVarsBounded]
    · obtain ⟨x, h1, hc⟩ := h (j - d) (by simp [Expr.hasLooseBVar]; omega)
      rw [instantiateList_bvar_of_get (by omega) h1 hc]
      exact Expr.looseBVarsBounded_mono (Nat.zero_le d) hc
  | fvar _ _ => intro d vs _; simp [Expr.instantiateList, Expr.looseBVarsBounded]
  | sort _ => intro d vs _; simp [Expr.instantiateList, Expr.looseBVarsBounded]
  | const _ _ => intro d vs _; simp [Expr.instantiateList, Expr.looseBVarsBounded]
  | lit _ => intro d vs _; simp [Expr.instantiateList, Expr.looseBVarsBounded]
  | app f a ihf iha =>
    intro d vs h
    simp only [Expr.instantiateList, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨ihf d vs h.app.1, iha d vs h.app.2⟩
  | lam ty b iht ihb =>
    intro d vs h
    simp only [Expr.instantiateList, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨iht d vs h.lam.1, ihb (d + 1) vs h.lam.2⟩
  | forallE ty b iht ihb =>
    intro d vs h
    simp only [Expr.instantiateList, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨iht d vs h.forallE.1, ihb (d + 1) vs h.forallE.2⟩
  | letE ty v b iht ihv ihb =>
    intro d vs h
    simp only [Expr.instantiateList, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨⟨iht d vs h.letE.1, ihv d vs h.letE.2.1⟩, ihb (d + 1) vs h.letE.2.2⟩
  | proj _ _ e ih =>
    intro d vs h
    simp only [Expr.instantiateList, Expr.looseBVarsBounded]
    exact ih d vs h.proj

/-- **Opening binders of a closure**: instantiating at `vs ++ ws` is instantiating at the outer
environment `ws` past `vs.length` binders, then at `vs`. -/
theorem instantiateList_append : ∀ (vs ws : List Expr) (e : Expr) (d : Nat),
    e.instantiateList (vs ++ ws) d = (e.instantiateList ws (d + vs.length)).instantiateList vs d
  | [], ws, e, d => by simp [Expr.instantiateList_nil]
  | v :: vs, ws, e, d => by
    rw [List.cons_append, Expr.instantiateList_cons, instantiateList_append vs ws e (d + 1),
      Expr.instantiateList_cons]
    congr 3
    simp only [List.length_cons]; omega

/-- A λ-telescope survives instantiation; its body is instantiated past it. -/
theorem stripLams_instantiateList (vs : List Expr) :
    ∀ (k : Nat) (e : Expr) (d : Nat) {bs : List Expr} {b : Expr}, e.stripLams k = some (bs, b) →
      ∃ bs', (e.instantiateList vs d).stripLams k = some (bs', b.instantiateList vs (d + k))
  | 0, e, d, bs, b, h => by
    simp only [Expr.stripLams, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨[], rfl⟩
  | k + 1, .lam ty body, d, bs, b, h => by
    simp only [Expr.stripLams, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs₀, b₀⟩, h0, h1⟩ := h
    simp only [Prod.mk.injEq] at h1
    obtain ⟨-, rfl⟩ := h1
    obtain ⟨bs', hb⟩ := stripLams_instantiateList vs k body (d + 1) h0
    refine ⟨ty.instantiateList vs d :: bs', ?_⟩
    simp only [Expr.instantiateList, Expr.stripLams, hb, Option.map_some]
    congr 3; omega
  | _ + 1, .bvar _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, h | _ + 1, .sort _, _, _, _, h
  | _ + 1, .const _ _, _, _, _, h | _ + 1, .app _ _, _, _, _, h | _ + 1, .forallE _ _, _, _, _, h
  | _ + 1, .letE _ _ _, _, _, _, h | _ + 1, .lit _, _, _, _, h | _ + 1, .proj _ _ _, _, _, _, h => by
    simp [Expr.stripLams] at h

/-- A loose index of the body of a λ-telescope, past the telescope, is one of the whole. -/
theorem hasLooseBVar_of_stripLams :
    ∀ (k : Nat) (e : Expr) {bs : List Expr} {b : Expr} (i : Nat), e.stripLams k = some (bs, b) →
      b.hasLooseBVar (i + k) = true → e.hasLooseBVar i = true
  | 0, e, bs, b, i, h, hi => by
    simp only [Expr.stripLams, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact hi
  | k + 1, .lam ty body, bs, b, i, h, hi => by
    simp only [Expr.stripLams, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs₀, b₀⟩, h0, h1⟩ := h
    simp only [Prod.mk.injEq] at h1
    obtain ⟨-, rfl⟩ := h1
    have := hasLooseBVar_of_stripLams k body (i + 1) h0 (by rw [← hi]; congr 1; omega)
    simp [Expr.hasLooseBVar, this]
  | _ + 1, .bvar _, _, _, _, h, _ | _ + 1, .fvar _ _, _, _, _, h, _ | _ + 1, .sort _, _, _, _, h, _
  | _ + 1, .const _ _, _, _, _, h, _ | _ + 1, .app _ _, _, _, _, h, _
  | _ + 1, .forallE _ _, _, _, _, h, _ | _ + 1, .letE _ _ _, _, _, _, h, _
  | _ + 1, .lit _, _, _, _, h, _ | _ + 1, .proj _ _ _, _, _, _, h, _ => by
    simp [Expr.stripLams] at h

end NM
