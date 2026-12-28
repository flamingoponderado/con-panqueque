import ConLeche.Model.IndTier

/-!
# NM/Blk/PinWF: storing a pinned block keeps the environment well formed
-/

namespace NM.Blk
open ConLeche
open ConLeche.Semantics (BasisInstallRun)

variable {env env₂ : Env} {block : List ConstantInfo}

theorem lps1 {ci pin : ConstantInfo} (h : pinCopyOk ci pin = true) :
    ci.toConstantVal.levelParams.length = pin.toConstantVal.levelParams.length := by
  simp only [pinCopyOk, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.2

theorem len1 {α : Type _} : ∀ {l : List α}, l.length = 1 → ∃ a, l = [a]
  | [a], _ => ⟨a, rfl⟩
theorem len2 {α : Type _} : ∀ {l : List α}, l.length = 2 → ∃ a b, l = [a, b]
  | [a, b], _ => ⟨a, b, rfl⟩

theorem nat_at (h : listBeqBy pinCopyOk block BasisKind.natK.decls = true) :
    ∃ q, BasisKind.natK.storedAt block = [natI.atLps [], natZeroA.atLps [], natSuccA.atLps [], natRecA.atLps [q]] := by
  rcases block with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, rest⟩⟩⟩⟩⟩ <;>
    simp only [BasisKind.decls, natBasis, listBeqBy, Bool.and_eq_true, Bool.false_eq_true, and_false] at h
  obtain ⟨h0, h1, h2, h3, -⟩ := h
  have l0 := List.eq_nil_of_length_eq_zero (lps1 h0)
  have l1 := List.eq_nil_of_length_eq_zero (lps1 h1)
  have l2 := List.eq_nil_of_length_eq_zero (lps1 h2)
  obtain ⟨q, l3⟩ := len1 (lps1 h3)
  refine ⟨q, ?_⟩
  show [natI.atLps b0.toConstantVal.levelParams, natZeroA.atLps b1.toConstantVal.levelParams,
    natSuccA.atLps b2.toConstantVal.levelParams, natRecA.atLps b3.toConstantVal.levelParams] = _
  rw [l0, l1, l2, l3]

theorem two_at {kind : BasisKind} {I Rc : ConstantInfo} (hd : kind.decls.map (·.toConstantVal.levelParams.length) = [0, 1])
    (hi : kind.installed = [I, Rc]) (h : listBeqBy pinCopyOk block kind.decls = true) :
    ∃ q, kind.storedAt block = [I.atLps [], Rc.atLps [q]] := by
  rw [BasisKind.storedAt, hi]
  generalize kind.decls = ds at hd h
  rcases ds with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, ds⟩⟩⟩ <;> simp at hd
  rcases block with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, rest⟩⟩⟩ <;>
    simp only [listBeqBy, Bool.and_eq_true, Bool.false_eq_true, and_false] at h
  have l0 := List.eq_nil_of_length_eq_zero ((lps1 h.1).trans (by rw [hd.1]; rfl))
  obtain ⟨q, l1⟩ := len1 ((lps1 h.2.1).trans hd.2)
  refine ⟨q, ?_⟩
  show [I.atLps b0.toConstantVal.levelParams, Rc.atLps b1.toConstantVal.levelParams] = _
  rw [l0, l1]

theorem eq_at (h : listBeqBy pinCopyOk block BasisKind.eqK.decls = true) :
    ∃ p0 p1 q r, BasisKind.eqK.storedAt block = [eqI.atLps [p0], eqReflA.atLps [p1], eqRecA.atLps [q, r]] := by
  rcases block with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;>
    simp only [BasisKind.decls, eqBasis, listBeqBy, Bool.and_eq_true, Bool.false_eq_true, and_false] at h
  obtain ⟨h0, h1, h2, -⟩ := h
  obtain ⟨p0, l0⟩ := len1 (lps1 h0)
  obtain ⟨p1, l1⟩ := len1 (lps1 h1)
  obtain ⟨q, r, l2⟩ := len2 (lps1 h2)
  refine ⟨p0, p1, q, r, ?_⟩
  show [eqI.atLps b0.toConstantVal.levelParams, eqReflA.atLps b1.toConstantVal.levelParams, eqRecA.atLps b2.toConstantVal.levelParams] = _
  rw [l0, l1, l2]

/-- One constant without a value or a nested rule, checked by computation. -/
theorem wf_cons {c : ConstantInfo} (h : EnvWF env) (h0 : litShapeOk c = true)
    (h1 : c.toConstantVal.type.hasFvar = false) (h2 : c.toConstantVal.type.allLevelParamsDefined c.toConstantVal.levelParams = true)
    (h3 : c.toConstantVal.type.constsResolve ⟨c :: env.consts, env.tables⟩ = true) (h4 : c.toConstantVal.type.looseBVarsBounded 0 = true)
    (h5 : ∀ cv value hint, c ≠ .defnInfo cv value hint)
    (h6 : ∀ cv mI rP isK rules, c = .recInfo cv mI rP isK rules → ∀ r ∈ rules, r.rhs.hasFvar = false ∧
      r.rhs.allLevelParamsDefined cv.levelParams = true ∧ r.rhs.constsResolve ⟨c :: env.consts, env.tables⟩ = true ∧
      r.rhs.looseBVarsBounded 0 = true ∧ ∀ l p, r.fire ≠ .nested l p)
    (hi : IndWF c) (hk : CtorWF c) (hr : RuleWF c) : EnvWF ⟨c :: env.consts, env.tables⟩ :=
  EnvWF.cons h0 h ⟨h1, h2, h3, h4, fun cv v hh e => absurd e (h5 cv v hh), fun cv mI rP isK rules e r hm => by
    obtain ⟨a, b, c', d, e'⟩ := h6 cv mI rP isK rules e r hm
    exact ⟨a, b, c', d, fun l p x => absurd x (e' l p)⟩⟩ hi hk hr

/-- Opens a pinned constant and computes. -/
macro "pcalc" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp [$ls,*, ConstantInfo.atLps, ConstantVal.atLps, ConstantInfo.toConstantVal, ConstantInfo.name, Expr.instantiateLevelParams,
    BasisDSL.pi, BasisDSL.piI, BasisDSL.lm, BasisDSL.lmI, BasisDSL.cnst, BasisDSL.prop, BasisDSL.type1, BasisDSL.srt, BasisDSL.bv, BasisDSL.u, BasisDSL.u1,
    BasisDSL.ap2, BasisDSL.ap3, BasisDSL.ap4, BasisDSL.rule, Level.subst, Level.subst.go, Expr.allLevelParamsDefined, Level.allParamsDefined,
    Expr.constsResolve, Env.find?])

/-- A term that resolves in the constants `L` alone resolves over any environment. -/
theorem res_app {L : List ConstantInfo} {e : Expr} (h : e.constsResolve ⟨L, []⟩ = true) :
    e.constsResolve ⟨L ++ env.consts, env.tables⟩ = true :=
  Expr.constsResolve_of_find (fun n hn => by
    have hn : (L.find? (·.name == n)).isSome = true := hn
    show ((L ++ env.consts).find? (·.name == n)).isSome = true
    rw [List.find?_append]
    cases q : L.find? (·.name == n) with
    | none => rw [q] at hn; exact nomatch hn
    | some x => rfl) h

/-- A family without parameters or with, at its pin. -/
theorem noInd {c : ConstantInfo} (h : (match c with | .indInfo cv caps => !caps.neverZero || (formerZ cv).isNever | _ => true) = true) : IndWF c := by
  intro cv caps e hz
  subst e
  simp only [Bool.or_eq_true, Bool.not_eq_true', hz, Bool.true_eq_false, false_or] at h
  exact h

section
theorem empty_wf (h : EnvWF env) (hok : listBeqBy pinCopyOk block BasisKind.emptyK.decls = true)
    (hi : BasisInstallRun env (BasisKind.emptyK.storedAt block) env₂) : EnvWF env₂ := by
  obtain ⟨q, e⟩ := two_at (kind := .emptyK) (I := emptyI) (Rc := emptyRecA) rfl rfl hok
  rw [e] at hi
  obtain ⟨-, -, rfl⟩ := hi
  have h1 : EnvWF ⟨emptyI.atLps [] :: env.consts, env.tables⟩ :=
    wf_cons h (by decide) (by decide) (by decide) (by rfl) (by decide) (fun _ _ _ e => nomatch e) (fun _ _ _ _ _ e => nomatch e) (noInd (by decide))
      (CtorWF.of_not_ctor fun _ _ _ _ e => nomatch e) (RuleWF.of_not_rec fun _ _ _ _ _ e => nomatch e)
  refine wf_cons h1 (by rfl) (by rfl) (by pcalc [emptyRecA]) (res_app (L := [emptyRecA.atLps [q], emptyI.atLps []]) (by rfl)) (by rfl) (fun _ _ _ e => nomatch e) (fun cv mI rP isK rules e r hr => ?_)
    (IndWF.of_not_ind fun _ _ e => nomatch e) (CtorWF.of_not_ctor fun _ _ _ _ e => nomatch e) (ruleWF_of_recRulesBindB (by rfl))
  cases e; exact nomatch hr

theorem false_wf (h : EnvWF env) (hok : listBeqBy pinCopyOk block BasisKind.falseK.decls = true)
    (hi : BasisInstallRun env (BasisKind.falseK.storedAt block) env₂) : EnvWF env₂ := by
  obtain ⟨q, e⟩ := two_at (kind := .falseK) (I := falseI) (Rc := falseRecA) rfl rfl hok
  rw [e] at hi
  obtain ⟨-, -, rfl⟩ := hi
  have h1 : EnvWF ⟨falseI.atLps [] :: env.consts, env.tables⟩ :=
    wf_cons h (by decide) (by decide) (by decide) (by rfl) (by decide) (fun _ _ _ e => nomatch e) (fun _ _ _ _ _ e => nomatch e) (noInd (by decide))
      (CtorWF.of_not_ctor fun _ _ _ _ e => nomatch e) (RuleWF.of_not_rec fun _ _ _ _ _ e => nomatch e)
  refine wf_cons h1 (by rfl) (by rfl) (by pcalc [falseRecA]) (res_app (L := [falseRecA.atLps [q], falseI.atLps []]) (by rfl)) (by rfl) (fun _ _ _ e => nomatch e) (fun cv mI rP isK rules e r hr => ?_)
    (IndWF.of_not_ind fun _ _ e => nomatch e) (CtorWF.of_not_ctor fun _ _ _ _ e => nomatch e) (ruleWF_of_recRulesBindB (by rfl))
  cases e; exact nomatch hr

theorem nat_wf (h : EnvWF env) (hok : listBeqBy pinCopyOk block BasisKind.natK.decls = true)
    (hi : BasisInstallRun env (BasisKind.natK.storedAt block) env₂) : EnvWF env₂ := by
  obtain ⟨q, e⟩ := nat_at hok
  rw [e] at hi
  obtain ⟨-, -, -, -, rfl⟩ := hi
  have h1 : EnvWF ⟨natI.atLps [] :: env.consts, env.tables⟩ :=
    wf_cons h (by decide) (by decide) (by decide) (by rfl) (by decide) (fun _ _ _ e => nomatch e) (fun _ _ _ _ _ e => nomatch e) (noInd (by decide))
      (CtorWF.of_not_ctor fun _ _ _ _ e => nomatch e) (RuleWF.of_not_rec fun _ _ _ _ _ e => nomatch e)
  have h2 : EnvWF ⟨natZeroA.atLps [] :: natI.atLps [] :: env.consts, env.tables⟩ :=
    wf_cons h1 (by decide) (by decide) (by decide) (res_app (L := [natZeroA.atLps [], natI.atLps []]) (by rfl)) (by decide) (fun _ _ _ e => nomatch e) (fun _ _ _ _ _ e => nomatch e)
      (IndWF.of_not_ind fun _ _ e => nomatch e) (CtorWF.of_head (us := []) (by rfl)) (RuleWF.of_not_rec fun _ _ _ _ _ e => nomatch e)
  have h3 : EnvWF ⟨natSuccA.atLps [] :: natZeroA.atLps [] :: natI.atLps [] :: env.consts, env.tables⟩ :=
    wf_cons h2 (by decide) (by decide) (by decide) (res_app (L := [natSuccA.atLps [], natZeroA.atLps [], natI.atLps []]) (by rfl)) (by decide) (fun _ _ _ e => nomatch e) (fun _ _ _ _ _ e => nomatch e)
      (IndWF.of_not_ind fun _ _ e => nomatch e) (CtorWF.of_head (us := []) (by rfl)) (RuleWF.of_not_rec fun _ _ _ _ _ e => nomatch e)
  refine wf_cons h3 (by rfl) (by rfl) (by pcalc [natRecA, natRecMotive, natRecSucc, natT]) (res_app (L := [natRecA.atLps [q], natSuccA.atLps [], natZeroA.atLps [], natI.atLps []]) (by rfl)) (by rfl)
    (fun _ _ _ e => nomatch e) (fun cv mI rP isK rules e r hr => ?_)
    (IndWF.of_not_ind fun _ _ e => nomatch e) (CtorWF.of_not_ctor fun _ _ _ _ e => nomatch e) (ruleWF_of_recRulesBindB (by rfl))
  cases e
  rcases List.mem_cons.mp hr with rfl | hr
  · exact ⟨by rfl, by pcalc [natRecA, natRecMotive, natRecSucc, natT], res_app (L := [natRecA.atLps [q], natSuccA.atLps [], natZeroA.atLps [], natI.atLps []]) (by rfl), by rfl, fun _ _ e => nomatch e⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · exact ⟨by rfl, by pcalc [natRecA, natRecMotive, natRecSucc, natT], res_app (L := [natRecA.atLps [q], natSuccA.atLps [], natZeroA.atLps [], natI.atLps []]) (by rfl), by rfl, fun _ _ e => nomatch e⟩
  exact nomatch hr

theorem eq_wf (h : EnvWF env) (hok : listBeqBy pinCopyOk block BasisKind.eqK.decls = true)
    (hi : BasisInstallRun env (BasisKind.eqK.storedAt block) env₂) : EnvWF env₂ := by
  obtain ⟨p0, p1, q, r, e⟩ := eq_at hok
  rw [e] at hi
  obtain ⟨-, -, -, rfl⟩ := hi
  have h1 : EnvWF ⟨eqI.atLps [p0] :: env.consts, env.tables⟩ :=
    wf_cons h (by rfl) (by rfl) (by pcalc [eqI, eqA]) (by rfl) (by rfl) (fun _ _ _ e => nomatch e) (fun _ _ _ _ _ e => nomatch e) (noInd (by rfl))
      (CtorWF.of_not_ctor fun _ _ _ _ e => nomatch e) (RuleWF.of_not_rec fun _ _ _ _ _ e => nomatch e)
  have h2 : EnvWF ⟨eqReflA.atLps [p1] :: eqI.atLps [p0] :: env.consts, env.tables⟩ :=
    wf_cons h1 (by rfl) (by rfl) (by pcalc [eqReflA]) (res_app (L := [eqReflA.atLps [p1], eqI.atLps [p0]]) (by rfl)) (by rfl) (fun _ _ _ e => nomatch e) (fun _ _ _ _ _ e => nomatch e)
      (IndWF.of_not_ind fun _ _ e => nomatch e) (CtorWF.of_head (us := [Level.param p1]) (by pcalc [eqReflA, Expr.piResult, Expr.getAppFn])) (RuleWF.of_not_rec fun _ _ _ _ _ e => nomatch e)
  refine wf_cons h2 (by rfl) (by rfl) (by pcalc [eqRecA, eqRecMotive]; split <;> simp [Level.allParamsDefined]) (res_app (L := [eqRecA.atLps [q, r], eqReflA.atLps [p1], eqI.atLps [p0]]) (by rfl)) (by rfl)
    (fun _ _ _ e => nomatch e) (fun cv mI rP isK rules e r hr => ?_)
    (IndWF.of_not_ind fun _ _ e => nomatch e) (CtorWF.of_not_ctor fun _ _ _ _ e => nomatch e) (ruleWF_of_recRulesBindB (by rfl))
  cases e
  rcases List.mem_cons.mp hr with rfl | hr
  · exact ⟨by rfl, by pcalc [eqRecA, eqRecMotive]; split <;> simp [Level.allParamsDefined], res_app (L := [eqRecA.atLps [q, r], eqReflA.atLps [p1], eqI.atLps [p0]]) (by rfl), by rfl, fun _ _ e => nomatch e⟩
  exact nomatch hr
end

/-- **Storing a pinned block keeps the environment well formed.** -/
theorem pin_wf {kind : BasisKind} (h : EnvWF env) (hq : kind ≠ .quotK) (hok : pinListOk block kind.decls = true)
    (hi : BasisInstallRun env (kind.storedAt block) env₂) : EnvWF env₂ := by
  simp only [pinListOk, Bool.and_eq_true] at hok
  cases kind with
  | quotK => exact absurd rfl hq
  | natK => exact nat_wf h hok.1 hi
  | emptyK => exact empty_wf h hok.1 hi
  | falseK => exact false_wf h hok.1 hi
  | eqK => exact eq_wf h hok.1 hi

#print axioms NM.Blk.pin_wf
end NM.Blk
