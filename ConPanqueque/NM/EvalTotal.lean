import ConPanqueque.NM.Orgs

/-!
# NM/EvalTotal: `eval` of a covered node without free variables returns

`eval` fails only at a loose bound variable and at an `fvar` node.  So a node whose loose
indices the frame binds, without `fvar`, evaluates (`eval_total`); in particular the stored
value of a definition under the root frame of its instance (`deltaBody_isSome`), and therefore
`deltaStep` is `some` exactly at a spine of a definition with the right number of levels
(`deltaStep_isSome_iff`).  This is the fact the flat layer needs to decide unfoldability by
the constant table alone (`unfoldable` of `12_red.pk`), where L1 evaluates.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules

theorem Frame.lookup_of_covers {e : Expr} {fr : Frame} {i : Nat} (h : Covers e fr.slots)
    (hi : e.hasLooseBVar i = true) : ∃ v, fr.lookup i = some v := by
  obtain ⟨v, hv, hd⟩ := h i hi
  exact ⟨v, by simp [Frame.lookup, hv, hd]⟩

/-- **`eval` and `evalSp` return** on a covered node without free variables (`evalSp` at a
strict head). -/
theorem eval_evalSp_total : ∀ (e : Expr) (fr : Frame), Covers e fr.slots → e.hasFvar = false →
    (eval e fr).isSome = true ∧
      (strictHead e.getAppFn fr = true → (evalSp e fr).isSome = true) := by
  intro e
  induction e with
  | bvar i =>
    intro fr hc _
    obtain ⟨v, hv⟩ := Frame.lookup_of_covers (i := i) hc (by simp [Expr.hasLooseBVar])
    exact ⟨by rw [eval, hv]; rfl, fun _ => by rw [evalSp, hv]; rfl⟩
  | fvar _ _ => intro fr _ hF; exact nomatch hF
  | sort u => intro fr _ _; exact ⟨by rw [eval]; rfl, fun h => nomatch h⟩
  | const c us => intro fr _ _; exact ⟨by rw [eval]; rfl, fun _ => by rw [evalSp]; rfl⟩
  | lit l => intro fr _ _; exact ⟨by rw [eval]; rfl, fun h => nomatch h⟩
  | lam ty b _ _ => intro fr _ _; exact ⟨by rw [eval]; rfl, fun h => nomatch h⟩
  | forallE ty b _ _ => intro fr _ _; exact ⟨by rw [eval]; rfl, fun h => nomatch h⟩
  | letE ty v b _ _ _ => intro fr _ _; exact ⟨by rw [eval]; rfl, fun h => nomatch h⟩
  | proj s i e ih =>
    intro fr hc hF
    have h1 := (ih fr hc.proj (by simpa [Expr.hasFvar] using hF)).1
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h1
    exact ⟨by rw [eval, hv]; rfl, fun _ => by rw [evalSp, hv]; rfl⟩
  | app f a ihf iha =>
    intro fr hc hF
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hF
    refine ⟨?_, fun hs => ?_⟩
    · rw [eval]
      dsimp only
      have hc' := trimFor_covers hc
      split
      · rename_i hs
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ((ihf _ hc'.app.1 hF.1).2 hs)
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (iha _ hc'.app.2 hF.2).1
        rw [hp, hv]
        rfl
      · rfl
    · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ((ihf fr hc.app.1 hF.1).2 hs)
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (iha fr hc.app.2 hF.2).1
      rw [evalSp, hp, hv]
      rfl

theorem eval_total {e : Expr} {fr : Frame} (hc : Covers e fr.slots) (hF : e.hasFvar = false) :
    ∃ v, eval e fr = some v :=
  Option.isSome_iff_exists.mp (eval_evalSp_total e fr hc hF).1

/-- The stored value of a definition is closed. -/
theorem defn_value_closed {env : Env} (hwf : EnvWF env) {c : Name} {cv : ConstantVal}
    {value : Expr} {hint : ReducibilityHint}
    (hfind : env.find? c = some (.defnInfo cv value hint)) :
    value.looseBVarsBounded 0 = true := by
  have hcl := (unfoldDefinition_value_wf hwf hfind []).2
  rwa [Expr.looseBVarsBounded_instantiateLevelParams] at hcl

/-- **The stored value of a definition evaluates** under the root frame of every instance. -/
theorem deltaBody_isSome {env : Env} (hwf : EnvWF env) {c : Name} {cv : ConstantVal}
    {value : Expr} {hint : ReducibilityHint} (hfind : env.find? c = some (.defnInfo cv value hint))
    {us : List Level} (hlen : us.length = cv.levelParams.length) :
    ∃ b, deltaBody env c us = some b := by
  have hcl := (unfoldDefinition_value_wf hwf hfind us).2
  rw [Expr.looseBVarsBounded_instantiateLevelParams] at hcl
  obtain ⟨-, -, -, -, hval, -⟩ := hwf.consts _ (Env.find?_mem hfind)
  have h := hval cv value hint rfl
  unfold deltaBody
  simp only [hfind, hlen, ↓reduceIte]
  exact eval_total (Covers.of_closed hcl _) h.1

/-- **`deltaStep` is `some` exactly at a spine of a stored definition with as many levels as
the definition has parameters.** -/
theorem deltaStep_isSome_iff {env : Env} (hwf : EnvWF env) (v : Val) :
    (deltaStep env v).isSome = true ↔ ∃ c us args, v.headArgs = (.const c us, args) ∧
      ∃ cv value hint, env.find? c = some (.defnInfo cv value hint) ∧
        us.length = cv.levelParams.length := by
  constructor
  · intro h
    unfold deltaStep at h
    split at h
    · rename_i c us args hh
      refine ⟨c, us, args, hh, ?_⟩
      rw [Option.isSome_map] at h
      unfold deltaBody at h
      split at h
      · rename_i cv value hint hf
        split at h
        · exact ⟨cv, value, hint, hf, by assumption⟩
        · exact nomatch h
      · exact nomatch h
    · exact nomatch h
  · rintro ⟨c, us, args, hh, cv, value, hint, hf, hl⟩
    obtain ⟨b, hb⟩ := deltaBody_isSome hwf hf hl
    unfold deltaStep
    rw [hh]
    simp [hb]

end NM

#print axioms NM.deltaStep_isSome_iff
