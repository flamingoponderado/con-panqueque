import ConPanqueque.Lift.Sound

/-!
# Lift kit, part 8: programs

`CtxOK C P exns`: the Pancake context `C` runs the program `P`.  Under it:

* `F_lifts`: every function of `P`, at every argument list of the right length and from every
  state, is related (`RelF`) to its lifted meaning `F C P f ws`: equal results, exceptions,
  time-outs, final events and final states, and the Pancake semantics errs exactly where the
  lift faults.  There is no proof per function.
* `F_unfold`: `F C P f ws = retS (den C (F C P) params body ws)`, the equation that gives a
  function its readable form: `den` of a concrete body normalises by rewriting, and the calls in
  it are again `F C P g ws'`.
-/

namespace ConPanqueque.Lift
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact

variable {σ : Type}

structure CtxOK (C : Ctx) (P : Prog) (exns : List MlS) : Prop where
  code : ∀ f, C.code.lookup f =
    (P.lookup f).map fun pb => (pb.1.map (·, ShapeHOL.one), pb.2, ShapeHOL.one)
  exnsOK : ExnsOK C exns
  wf : ∀ f ps b, P.lookup f = some (ps, b) → WfP exns b = true

/-! ## The code lookup -/

theorem idx_none {ns : List MlS} {x : MlS} (h : x ∉ ns) : idx ns x = none := by
  induction ns with
  | nil => rfl
  | cons y ns ih =>
    have h1 : x ≠ y := fun e => h (by simp [e])
    have h2 : x ∉ ns := fun e => h (List.mem_cons_of_mem _ e)
    simp [idx, h1, ih h2]

/-- The callee locals the semantics builds are `envOf params args`. -/
theorem callee_locals : ∀ (ps : List MlS) (ws : List W)
    (acc : MlS → Option (ValueHOL 64)), ps.Nodup → ps.length = ws.length → ∀ y,
    List.foldl (fun (map : MlS → Option (ValueHOL 64)) (entry : MlS × ValueHOL 64) =>
        fun current => if current = entry.1 then some entry.2 else map current)
      acc (ps.zip (ws.map wv)) y =
      match look ps ws y with
      | some w => some (wv w)
      | none => acc y
  | [], ws, acc, _, _, y => by simp [look, idx]
  | p :: ps, [], acc, _, hl, y => by simp at hl
  | p :: ps, w :: ws, acc, hn, hl, y => by
    have hn' : p ∉ ps ∧ ps.Nodup := by simpa using hn
    simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
    rw [callee_locals ps ws _ hn'.2 (by simpa using hl) y]
    by_cases hy : y = p
    · subst hy
      simp [look, idx, idx_none hn'.1]
    · simp only [look, idx, hy, ite_false]
      cases idx ps y <;> simp

theorem zip_shapes (ps : List MlS) (ws : List W) :
    ((ps.map (·, ShapeHOL.one)).zip (ws.map wv)).all
      (fun pair => shapeEqHOL pair.1.2 (shapeOfHOLExact pair.2)) = true := by
  induction ps generalizing ws with
  | nil => simp
  | cons p ps ih => cases ws with
    | nil => simp
    | cons w ws => simp [ih ws]

theorem lookupCode_arity {C : Ctx} {P : Prog} {exns : List MlS} (h : CtxOK C P exns)
    (f : MlS) (ws : List W) :
    match arity P f ws with
    | none => lookupCodeHOLFinite C.code.lookup f (ws.map wv) = none
    | some pb => lookupCodeHOLFinite C.code.lookup f (ws.map wv) = some (pb.2, envOf pb.1 ws, .one) := by
  have hx : lookupCodeHOLExact C.code.lookup f (ws.map wv) =
      (arity P f ws).map fun pb => (pb.2, (envOf pb.1 ws).lookup, ShapeHOL.one) := by
    simp only [lookupCodeHOLExact, h.code f, arity]
    cases P.lookup f with
    | none => rfl
    | some pb =>
      obtain ⟨ps, b⟩ := pb
      simp only [Option.map_some, List.map_map, List.length_map, zip_shapes, and_true]
      have hm : (List.map (Prod.fst ∘ fun x => (x, ShapeHOL.one)) ps) = ps := by
        simp [Function.comp_def]
      rw [hm]
      by_cases hc : ps.Nodup ∧ ps.length = ws.length
      · rw [ite_eq_left hc, ite_eq_left hc]
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and, and_true]
        funext y
        rw [callee_locals ps ws _ hc.1 hc.2 y]
        simp only [envOf_lookup]
        cases look ps ws y <;> rfl
      · rw [ite_eq_right hc, ite_eq_right hc]; rfl
  cases ha : arity P f ws with
  | none =>
    rw [ha] at hx
    exact (lookupCodeHOLFinite_eq_none_iff _ _ _).2 hx
  | some pb =>
    rw [ha] at hx
    simp only [Option.map_some] at hx
    cases hF : lookupCodeHOLFinite C.code.lookup f (ws.map wv) with
    | none =>
      rw [(lookupCodeHOLFinite_eq_none_iff _ _ _).1 hF] at hx
      simp at hx
    | some r =>
      obtain ⟨body, callee, rsh⟩ := r
      have := lookupCodeHOLFinite_eq_some _ _ _ _ _ _ hF
      rw [hx] at this
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      obtain ⟨h1, h2, h3⟩ := this
      simp only [Option.some.injEq, Prod.mk.injEq]
      exact ⟨h1.symm, (HolFiniteMapExact.ext h2).symm, h3.symm⟩

/-! ## From statements to functions -/

theorem relF_retS {C : Ctx} {ns : List MlS} {len : Nat}
    {r : Option (PanSemResultExact 64) × PState σ} {m : PM σ SR} {s : St σ}
    (h : Rel C ns len r (m s)) : RelF C r (PM.retS m s) := by
  simp only [PM.retS]
  rcases hm : m s with ⟨(vs' | vs' | vs' | w), s'⟩ | ⟨id, w, s'⟩ | s' | ⟨ev, s'⟩ | _
  all_goals (rw [hm] at h; simp only [Rel] at h; simp only [RelF])
  · rw [h.1]; exact Or.inr (Or.inl rfl)
  · rw [h.1]; exact Or.inr (Or.inr (Or.inl rfl))
  · rw [h.1]; exact Or.inr (Or.inr (Or.inr rfl))
  · exact h
  · exact h
  · exact h
  · exact h
  · exact Or.inl h

/-- A Pancake result is related to at most one outcome. -/
theorem relF_fun {C : Ctx} {r : Option (PanSemResultExact 64) × PState σ} {o1 o2 : Out σ W}
    (h1 : RelF C r o1) (h2 : RelF C r o2) : o1 = o2 := by
  obtain ⟨r1, t⟩ := r
  cases o1 <;> cases o2 <;> simp only [RelF, Prod.mk.injEq] at h1 h2
  all_goals first
    | rfl
    | (obtain ⟨l1, e1, e1'⟩ := h1; obtain ⟨l2, e2, e2'⟩ := h2
       subst e1; subst e1'
       simp only [Option.some.injEq, PanSemResultExact.returned.injEq,
         PanSemResultExact.exception.injEq, PanSemResultExact.finalFfi.injEq,
         ValueHOL.val.injEq, HolWordLab.word.injEq, reduceCtorEq] at e2
       first
         | exact e2.elim
         | (obtain ⟨rfl, rfl⟩ := e2; rw [mk_inj e2'])
         | (obtain rfl := e2; rw [mk_inj e2'])
         | rw [mk_inj e2'])
    | (obtain ⟨l1, e1, e1'⟩ := h1; subst e1; simp at h2)
    | (obtain ⟨l2, e2, e2'⟩ := h2; subst e2; simp at h1)

theorem arity_facts {P : Prog} {f : MlS} {ws : List W} {pb : List MlS × ProgHOL 64}
    (ha : arity P f ws = some pb) : P.lookup f = some pb ∧ pb.1.length = ws.length := by
  simp only [arity] at ha
  split at ha
  · rename_i ps b hp
    split at ha
    · rename_i hc; cases ha; exact ⟨hp, hc.2⟩
    · cases ha
  · cases ha

/-! ## The function meanings are right -/

theorem fn_sound {C : Ctx} {P : Prog} {exns : List MlS} (h : CtxOK C P exns) :
    ∀ n, SoundΦ (σ := σ) C n (fn C P n) := by
  intro n
  induction n with
  | zero =>
    intro g ws
    have hl := lookupCode_arity h g ws
    simp only [fn]
    cases ha : arity P g ws with
    | none => rw [ha] at hl; exact hl
    | some pb => rw [ha] at hl; exact ⟨pb.1, pb.2, hl, fun s hs => absurd hs (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro g ws
    have hl := lookupCode_arity h g ws
    simp only [fn]
    cases ha : arity P g ws with
    | none => rw [ha] at hl; exact hl
    | some pb =>
      rw [ha] at hl
      obtain ⟨hp, hlen⟩ := arity_facts ha
      exact ⟨pb.1, pb.2, hl, fun s hs => relF_retS
        (den_sound C exns h.exnsOK _ n ih pb.2 pb.1 ws s (h.wf g pb.1 pb.2 hp) hlen (by omega))⟩

theorem F_sound {C : Ctx} {P : Prog} {exns : List MlS} (h : CtxOK C P exns) (K : Nat) :
    SoundΦ (σ := σ) C K (F C P) := by
  intro g ws
  have hl := lookupCode_arity h g ws
  simp only [F]
  cases ha : arity P g ws with
  | none => rw [ha] at hl; exact hl
  | some pb =>
    rw [ha] at hl
    obtain ⟨hp, hlen⟩ := arity_facts ha
    exact ⟨pb.1, pb.2, hl, fun s _ => relF_retS
      (den_sound C exns h.exnsOK _ s.clock (fn_sound h s.clock) pb.2 pb.1 ws s
        (h.wf g pb.1 pb.2 hp) hlen (Nat.le_refl _))⟩

/-- **The lifting theorem for a program.**  For a function `f` of `P` with parameters `ps` and
body `b`, arguments `ws` of the right length and any state: running the body in the Pancake
semantics and running the lifted function give the same outcome. -/
theorem F_lifts {C : Ctx} {P : Prog} {exns : List MlS} (h : CtxOK C P exns) (f : MlS)
    (ws : List W) (ps : List MlS) (b : ProgHOL 64) (m : PM σ W)
    (ha : arity P f ws = some (ps, b)) (hm : F C P f ws = some m) (s : St σ) :
    RelF C (evaluateHOLFiniteState (mk C (envOf ps ws) s) b) (m s) := by
  obtain ⟨hp, hlen⟩ := arity_facts ha
  simp only [F, ha, Option.map_some, Option.some.injEq] at hm
  subst hm
  exact relF_retS (den_sound C exns h.exnsOK _ s.clock (fn_sound h s.clock) b ps ws s
    (h.wf f ps b hp) hlen (Nat.le_refl _))

/-- The unfolding equation of the level-free meaning. -/
theorem F_unfold {C : Ctx} {P : Prog} {exns : List MlS} (h : CtxOK C P exns) (f : MlS)
    (ws : List W) :
    F (σ := σ) C P f ws = (arity P f ws).map fun pb => PM.retS (den C (F C P) pb.1 pb.2 ws) := by
  simp only [F]
  cases ha : arity P f ws with
  | none => rfl
  | some pb =>
    obtain ⟨hp, hlen⟩ := arity_facts ha
    simp only [Option.map_some, Option.some.injEq]
    funext s
    have h1 := relF_retS (den_sound C exns h.exnsOK _ s.clock (fn_sound h s.clock) pb.2 pb.1 ws s
      (h.wf f pb.1 pb.2 hp) hlen (Nat.le_refl _))
    have h2 := relF_retS (den_sound C exns h.exnsOK _ s.clock (F_sound h s.clock) pb.2 pb.1 ws s
      (h.wf f pb.1 pb.2 hp) hlen (Nat.le_refl _))
    exact relF_fun h1 h2

end ConPanqueque.Lift
