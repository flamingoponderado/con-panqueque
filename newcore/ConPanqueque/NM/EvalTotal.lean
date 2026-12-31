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

/-! ## Coverage from a value (the converse of `eval_total`)

A recorded origin is a node, a frame and the value of the node under it (`St.orgOf`); the flat
layer (`L2/AppV`) needs that the frame covers the node, and has only that the value is well
formed. -/

namespace NM
open ConLeche

/-- A value slot of a trimmed environment is the slot of the environment. -/
theorem trimGo_get_inv {m : Mask} : ∀ {env : List Val} {k i : Nat} {v : Val},
    (trimGo m k env)[i]? = some v → v.isDummy = false → env[i]? = some v
  | [], _, _, _, h, _ => by simp [trimGo] at h
  | x :: xs, k, i, v, h, hd => by
    by_cases hc : ((trimGo m (k + 1) xs).isEmpty && (if m.keep k then x else Val.dummy).isDummy)
        = true
    · simp only [trimGo, hc, ↓reduceIte] at h
      exact nomatch h
    · simp only [trimGo, hc, Bool.false_eq_true, ↓reduceIte] at h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h ⊢
        by_cases hk : m.keep k = true
        · simpa [hk] using h
        · rw [ite_eq_right hk] at h
          subst h
          exact nomatch hd
      | succ i =>
        simp only [List.getElem?_cons_succ] at h ⊢
        exact trimGo_get_inv h hd

theorem covers_of_trim {e : Expr} {fr : Frame} (h : Covers e (trimFor e fr).slots) :
    Covers e fr.slots := fun i hi =>
  let ⟨v, hv, hd⟩ := h i hi
  ⟨v, trimGo_get_inv hv hd, hd⟩

theorem mkApp_wf_inv {h : Val} {more : List Val} (hm : more ≠ []) (hw : (mkApp h more).WF) :
    h.WF ∧ WFs more := by
  cases more with
  | nil => exact absurd rfl hm
  | cons x l =>
    cases h with
    | app h' args' =>
      simp only [mkApp] at hw
      rw [Val.WF] at hw ⊢
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw
      rw [WFs_iff] at h2
      exact ⟨⟨⟨h1, WFs_iff.mpr fun y hy => h2 y (List.mem_append_left _ hy)⟩, h3,
        fun y hy => h4 y (List.mem_append_left _ hy)⟩,
        WFs_iff.mpr fun y hy => h2 y (List.mem_append_right _ hy)⟩
    | _ =>
      simp only [mkApp] at hw
      rw [Val.WF] at hw
      exact ⟨hw.1.1, hw.1.2⟩

/-- **A node whose value under a frame is well formed is covered by the frame.** -/
theorem eval_evalSp_covers : ∀ (e : Expr) (fr : Frame),
    (∀ v, eval e fr = some v → v.WF → Covers e fr.slots) ∧
      (∀ h args, evalSp e fr = some (h, args) → h.WF → WFs args → Covers e fr.slots) := by
  intro e
  induction e with
  | bvar i =>
    intro fr
    have key : ∀ v, fr.lookup i = some v → Covers (.bvar i) fr.slots := fun v hv j hj => by
      obtain ⟨h1, h2⟩ := Frame.lookup_some hv
      obtain rfl : j = i := by simpa [Expr.hasLooseBVar] using hj
      exact ⟨v, h1, h2⟩
    refine ⟨fun v hv _ => ?_, fun h args hs _ _ => ?_⟩
    · rw [eval] at hv; exact key v hv
    · rw [evalSp] at hs
      obtain ⟨v, hv, -⟩ := Option.map_eq_some_iff.mp hs
      exact key v hv
  | fvar _ _ _ =>
    intro fr
    refine ⟨fun v hv _ => ?_, fun h args hs _ _ => ?_⟩
    · rw [eval] at hv; exact nomatch hv
    · rw [evalSp] at hs; exact nomatch hs
  | sort u =>
    intro fr
    exact ⟨fun _ _ _ j hj => by simp [Expr.hasLooseBVar] at hj,
      fun _ _ _ _ _ j hj => by simp [Expr.hasLooseBVar] at hj⟩
  | const c us =>
    intro fr
    exact ⟨fun _ _ _ j hj => by simp [Expr.hasLooseBVar] at hj,
      fun _ _ _ _ _ j hj => by simp [Expr.hasLooseBVar] at hj⟩
  | lit l =>
    intro fr
    exact ⟨fun _ _ _ j hj => by simp [Expr.hasLooseBVar] at hj,
      fun _ _ _ _ _ j hj => by simp [Expr.hasLooseBVar] at hj⟩
  | lam ty b _ _ =>
    intro fr
    refine ⟨fun v hv hw => ?_, fun h args hs _ _ => by rw [evalSp] at hs; exact nomatch hs⟩
    rw [eval] at hv
    obtain rfl := Option.some.inj hv
    rw [Val.WF] at hw
    exact covers_of_trim hw.1
  | forallE ty b _ _ =>
    intro fr
    refine ⟨fun v hv hw => ?_, fun h args hs _ _ => by rw [evalSp] at hs; exact nomatch hs⟩
    rw [eval] at hv
    obtain rfl := Option.some.inj hv
    rw [Val.WF] at hw
    exact covers_of_trim hw.1
  | letE ty v b _ _ _ =>
    intro fr
    refine ⟨fun v hv hw => ?_, fun h args hs _ _ => by rw [evalSp] at hs; exact nomatch hs⟩
    rw [eval] at hv
    obtain rfl := Option.some.inj hv
    rw [Val.WF] at hw
    exact covers_of_trim hw.1
  | proj s i e ih =>
    intro fr
    have key : ∀ v', eval e fr = some v' → v'.WF → Covers (.proj s i e) fr.slots :=
      fun v' hv' hw' j hj => (ih fr).1 v' hv' hw' j (by simpa [Expr.hasLooseBVar] using hj)
    refine ⟨fun v hv hw => ?_, fun h args hs hh _ => ?_⟩
    · rw [eval] at hv
      obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.mp hv
      rw [Val.WF] at hw
      exact key v' hv' hw.1
    · rw [evalSp] at hs
      obtain ⟨v', hv', he⟩ := Option.map_eq_some_iff.mp hs
      obtain ⟨rfl, -⟩ := Prod.mk.inj he
      rw [Val.WF] at hh
      exact key v' hv' hh.1
  | app f a ihf iha =>
    intro fr
    have key : ∀ (fr' : Frame) h args v', evalSp f fr' = some (h, args) → eval a fr' = some v' →
        h.WF → WFs (args ++ [v']) → Covers (.app f a) fr'.slots := by
      intro fr' h args v' hs hv' hh hws j hj
      rw [WFs_iff] at hws
      have h1 := (ihf fr').2 h args hs hh
        (WFs_iff.mpr fun y hy => hws y (List.mem_append_left _ hy))
      have h2 := (iha fr').1 v' hv' (hws v' (by simp))
      simp only [Expr.hasLooseBVar, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact h1 j hj
      · exact h2 j hj
    refine ⟨fun v hv hw => ?_, fun h args hs hh hws => ?_⟩
    · rw [eval] at hv
      dsimp only at hv
      split at hv
      · split at hv
        · rename_i h args v' hs hv'
          obtain rfl := Option.some.inj hv
          obtain ⟨hh, hws⟩ := mkApp_wf_inv (by simp) hw
          exact covers_of_trim (key _ h args v' hs hv' hh hws)
        · exact nomatch hv
      · obtain rfl := Option.some.inj hv
        rw [Val.WF] at hw
        exact covers_of_trim hw.1
    · rw [evalSp] at hs
      split at hs
      · rename_i h' args' v' hs' hv'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
        exact key fr h' args' v' hs' hv' hh hws
      · exact nomatch hs

theorem eval_covers {e : Expr} {fr : Frame} {v : Val} (h : eval e fr = some v) (hw : v.WF) :
    Covers e fr.slots := (eval_evalSp_covers e fr).1 v h hw

end NM
