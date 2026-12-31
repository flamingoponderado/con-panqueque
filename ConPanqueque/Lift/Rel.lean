import ConPanqueque.Lift.Sem

/-!
# Lift kit, part 4: the judgement and the facts about states it needs

`Rel C ns len r o`: the result `r` of the Pancake evaluator (result option and final state) is
what the outcome `o` of a lifted statement denotes.  It is a function of `o`: a normal outcome
fixes the Pancake result and the whole final state (locals `ns ↦ vs'`, with `vs'` of the same
length); `return`, exception, time-out and final FFI event fix everything but the locals (the
semantics leaves an unspecified remainder there, and every consumer overwrites it); `fault`
says the Pancake result is `error`.  Read from the other side: if the lifted outcome is not
`fault` the Pancake result is not `error`, and if the Pancake result is `error` the lifted
outcome is `fault`.

`RelF` is the same for a function body seen from its caller.
-/

namespace ConPanqueque.Lift
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact

variable {σ : Type}

abbrev PState (σ : Type) := PanSemStateFiniteExact 64 σ

def Rel (C : Ctx) (ns : List MlS) (len : Nat)
    (r : Option (PanSemResultExact 64) × PState σ) : Out σ SR → Prop
  | .ret (.norm vs) s => r = (none, mk C (envOf ns vs) s) ∧ vs.length = len
  | .ret (.brk vs) s => r = (some .break, mk C (envOf ns vs) s) ∧ vs.length = len
  | .ret (.cont vs) s => r = (some .continue, mk C (envOf ns vs) s) ∧ vs.length = len
  | .ret (.retv w) s => ∃ l, r = (some (.returned (wv w)), mk C l s)
  | .exn id w s => ∃ l, r = (some (.exception id (wv w)), mk C l s)
  | .timeout s => ∃ l, r = (some .timeOut, mk C l s)
  | .final ev s => ∃ l, r = (some (.finalFfi ev), mk C l s)
  | .fault => r.1 = some .error

/-- A function body seen from the call: anything but a returned word, an exception, a time-out
or a final event is turned into `error` by the call. -/
def RelF (C : Ctx) (r : Option (PanSemResultExact 64) × PState σ) : Out σ W → Prop
  | .ret w s => ∃ l, r = (some (.returned (wv w)), mk C l s)
  | .exn id w s => ∃ l, r = (some (.exception id (wv w)), mk C l s)
  | .timeout s => ∃ l, r = (some .timeOut, mk C l s)
  | .final ev s => ∃ l, r = (some (.finalFfi ev), mk C l s)
  | .fault => r.1 = some .error ∨ r.1 = none ∨ r.1 = some .break ∨ r.1 = some .continue

/-! ## States of the form `mk` -/

theorem mk_inj {C : Ctx} {l l' : HolFiniteMapExact MlS (ValueHOL 64)} {s s' : St σ}
    (h : mk C l s = mk C l' s') : s = s' := by
  have h1 : (mk C l s).memory = (mk C l' s').memory := by rw [h]
  have h2 : (mk C l s).clock = (mk C l' s').clock := by rw [h]
  have h3 : (mk C l s).ffi = (mk C l' s').ffi := by rw [h]
  cases s; cases s'
  simp only [mk] at h1 h2 h3
  have h1' := congrArg unwM h1
  simp only [unwM_wrapM] at h1'
  subst h1' h2 h3; rfl

theorem mk_clock_le {C : Ctx} {l l' : HolFiniteMapExact MlS (ValueHOL 64)} {s s' : St σ}
    {p : ProgHOL 64} {r : Option (PanSemResultExact 64)}
    (h : evaluateHOLFiniteState (mk C l s) p = (r, mk C l' s')) : s'.clock ≤ s.clock :=
  evaluateHOLFiniteState_clock_le_result _ _ _ _ h

/-! ## Locals -/

theorem idx_inj {ns : List MlS} {x y : MlS} {i : Nat} (hx : idx ns x = some i)
    (hy : idx ns y = some i) : x = y := by
  induction ns generalizing i with
  | nil => simp [idx] at hx
  | cons z ns ih =>
    simp only [idx] at hx hy
    by_cases h1 : x = z <;> by_cases h2 : y = z
    · rw [h1, h2]
    · simp only [h1, h2, ite_true, ite_false, Option.some.injEq] at hx hy
      subst hx; cases h : idx ns y <;> simp [h] at hy
    · simp only [h1, h2, ite_true, ite_false, Option.some.injEq] at hx hy
      subst hy; cases h : idx ns x <;> simp [h] at hx
    · simp only [h1, h2, ite_false] at hx hy
      cases h3 : idx ns x with
      | none => simp [h3] at hx
      | some a =>
        cases h4 : idx ns y with
        | none => simp [h4] at hy
        | some b =>
          simp only [h3, h4, Option.map_some, Option.some.injEq] at hx hy
          exact ih h3 (by rw [h4]; congr 1; omega)

theorem getD_set_self (vs : List W) (i : Nat) (w : W) (h : i < vs.length) :
    (vs.set i w).getD i 0 = w := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_set_ne (vs : List W) (i j : Nat) (w : W) (h : i ≠ j) :
    (vs.set i w).getD j 0 = vs.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, h]

/-- Assignment: the Pancake update of a declared local is `set` at its position. -/
theorem envOf_set {ns : List MlS} {vs : List W} {x : MlS} {i : Nat} (w : W)
    (hi : idx ns x = some i) (hl : ns.length = vs.length) :
    (envOf ns vs).update (x, wv w) = envOf ns (vs.set i w) := by
  apply HolFiniteMapExact.ext
  funext y
  simp only [HolFiniteMapExact.lookup_update, FUPDATE, envOf_lookup, look]
  by_cases hxy : x = y
  · subst hxy
    have := idx_lt hi
    simp only [hi, Option.map_some, getD_set_self vs i w (by omega), beq_self_eq_true, ite_true]
  · have hb : (x == y) = false := by simpa using hxy
    simp only [hb]
    cases hy : idx ns y with
    | none => simp
    | some j =>
      have hij : i ≠ j := fun h => hxy (idx_inj hi (h ▸ hy))
      simp only [Option.map_some, getD_set_ne vs i j w hij]; simp

/-- Declaration: the new variable goes on top. -/
theorem envOf_push (ns : List MlS) (vs : List W) (x : MlS) (v : W) :
    (envOf ns vs).update (x, wv v) = envOf (x :: ns) (v :: vs) := by
  apply HolFiniteMapExact.ext
  funext y
  simp only [HolFiniteMapExact.lookup_update, FUPDATE, envOf_lookup, look, idx]
  by_cases hxy : y = x
  · subst hxy; simp
  · have hb : (x == y) = false := by simpa using fun h => hxy h.symm
    simp only [hb, hxy, ite_false]
    cases idx ns y <;> simp

/-- End of a scope: what the semantics restores is `unpush`. -/
theorem envOf_pop {ns : List MlS} {vs vs' : List W} (x : MlS)
    (hl : ns.length = vs.length) (hl' : vs'.length = vs.length + 1) :
    HolFiniteMapExact.resVarEq (envOf (x :: ns) vs') (x, (envOf ns vs).lookup x) =
      envOf ns (unpush ns x vs vs') := by
  obtain ⟨v', vt, rfl⟩ : ∃ v' vt, vs' = v' :: vt := by
    cases vs' with
    | nil => simp at hl'
    | cons a b => exact ⟨a, b, rfl⟩
  have hlt : ns.length = vt.length := by simp at hl'; omega
  have hne : ∀ y, y ≠ x → (look (x :: ns) (v' :: vt) y) = look ns vt y := by
    intro y hy
    simp only [look, idx, hy, ite_false]
    cases idx ns y <;> simp
  simp only [unpush, envOf_lookup, look]
  cases hi : idx ns x with
  | none =>
    apply HolFiniteMapExact.ext
    funext y
    simp only [Option.map_none, List.tail_cons, HolFiniteMapExact.lookup_resVarEq_none,
      FDOMSUB_HOL, envOf_lookup]
    by_cases hy : y = x
    · subst hy; simp [look, hi]
    · simp [hy, hne y hy]
  | some i =>
    simp only [Option.map_some, List.tail_cons]
    rw [← envOf_set _ hi hlt]
    apply HolFiniteMapExact.ext
    funext y
    simp only [HolFiniteMapExact.lookup_resVarEq_some,
      FUPDATE_HOL, HolFiniteMapExact.lookup_update, FUPDATE, envOf_lookup]
    by_cases hy : y = x
    · subst hy; simp
    · have hb : (x == y) = false := by simpa using fun h => hy h.symm
      simp [hy, hb, hne y hy]

@[simp] theorem shapeOf_wv (w : W) : shapeOfHOLExact (wv w) = .one := by
  simp [shapeOfHOLExact]

@[simp] theorem shapeEq_one : shapeEqHOL .one .one = true := by simp [shapeEqHOL]

/-- A word may be assigned to a local exactly when the local is declared. -/
theorem isValid_mk (C : Ctx) (ns : List MlS) (vs : List W) (s : St σ) (x : MlS) (w : W) :
    isValidValueHOLExact (mk C (envOf ns vs) s).toExact .local x (wv w) = (idx ns x).isSome := by
  simp only [isValidValueHOLExact, lookupKvarHOLExact, mk, envOf_lookup, look]
  cases idx ns x <;> simp

theorem setVar_mk (C : Ctx) (l : HolFiniteMapExact MlS (ValueHOL 64)) (s : St σ) (x : MlS)
    (v : ValueHOL 64) : setVarHOLFinite x v (mk C l s) = mk C (l.update (x, v)) s := rfl

end ConPanqueque.Lift
