import ConPanqueque.Lift.Rel

/-!
# Lift kit, part 5: one lemma per construct

Each lemma says: if the parts of a statement are related (`Rel`) to some `PM` computations, the
statement is related to the combinator of `Sem.lean` applied to them.  The parts are arbitrary
`PM` terms, so the lemmas serve a hand proof about a hand-written lift as well as the generic
theorem `den_sound` (`Sound.lean`), which is their assembly by recursion on the syntax.

Order of use on a statement: (1) rewrite the evaluator by its clause; (2) replace the
expression evaluations by `evalE` (`evalE_sound`); (3) split on their results; (4) split on the
outcome of each part and rewrite with its `Rel`; (5) close by `rfl` on states of the form `mk`.
-/

namespace ConPanqueque.Lift
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact

variable {σ : Type}

/-! ## State bookkeeping -/

@[simp] theorem decClock_mk (C : Ctx) (l : HolFiniteMapExact MlS (ValueHOL 64)) (s : St σ) :
    decClockHOLFinite (mk C l s) = mk C l s.dec := rfl

theorem unpush_length {ns : List MlS} {x : MlS} {vs vs' : List W}
    (h : vs'.length = vs.length + 1) : (unpush ns x vs vs').length = vs.length := by
  unfold unpush; cases idx ns x <;> simp [h]

/-- `evalE_sound` in the three spellings the clauses of the evaluator use. -/
theorem ev1 (C : Ctx) (ns : List MlS) (vs : List W) (s : St σ) (e : ExpHOL 64) (h : WfE e = true) :
    @evalHOLExact 64 σ _ (mk C (envOf ns vs) s).toExact
      (fun a => Classical.propDecidable ((mk C (envOf ns vs) s).memaddrs a)) e =
      (evalE C ns vs s e).map wv := evalE_sound C ns vs s e h

theorem ev2 (C : Ctx) (ns : List MlS) (vs : List W) (s : St σ) (e : ExpHOL 64) (h : WfE e = true) :
    @evalHOLFinite 64 σ _ (mk C (envOf ns vs) s)
      (fun a => Classical.propDecidable ((mk C (envOf ns vs) s).memaddrs a)) e =
      (evalE C ns vs s e).map wv := evalE_sound C ns vs s e h

theorem evs (C : Ctx) (ns : List MlS) (vs : List W) (s : St σ) (es : List (ExpHOL 64))
    (h : WfEs es = true) :
    @evalListHOLFinite 64 σ _ (mk C (envOf ns vs) s)
      (fun a => Classical.propDecidable ((mk C (envOf ns vs) s).memaddrs a)) es =
      (evalEs C ns vs s es).map (·.map wv) := evalEs_sound C ns vs s es h

/-! ## Straight-line statements -/

theorem lifts_skip (C : Ctx) (ns : List MlS) (vs : List W) (s : St σ) :
    Rel C ns vs.length (evaluateHOLFiniteState (mk C (envOf ns vs) s) .skip)
      (PM.pure (.norm vs) s) := by
  rw [evaluateHOLFiniteState_eq_evaluate_def]; exact ⟨rfl, rfl⟩

theorem lifts_annot (C : Ctx) (ns : List MlS) (vs : List W) (s : St σ) (a b : MlS) :
    Rel C ns vs.length (evaluateHOLFiniteState (mk C (envOf ns vs) s) (.annot a b))
      (PM.pure (.norm vs) s) := by
  rw [evaluateHOLFiniteState_eq_evaluate_def]; exact ⟨rfl, rfl⟩

theorem lifts_break (C : Ctx) (ns : List MlS) (vs : List W) (s : St σ) :
    Rel C ns vs.length (evaluateHOLFiniteState (mk C (envOf ns vs) s) .break)
      (PM.pure (.brk vs) s) := by
  rw [evaluateHOLFiniteState_eq_evaluate_def]; exact ⟨rfl, rfl⟩

theorem lifts_continue (C : Ctx) (ns : List MlS) (vs : List W) (s : St σ) :
    Rel C ns vs.length (evaluateHOLFiniteState (mk C (envOf ns vs) s) .continue)
      (PM.pure (.cont vs) s) := by
  rw [evaluateHOLFiniteState_eq_evaluate_def]; exact ⟨rfl, rfl⟩

theorem lifts_tick (C : Ctx) (ns : List MlS) (vs : List W) (s : St σ) :
    Rel C ns vs.length (evaluateHOLFiniteState (mk C (envOf ns vs) s) .tick)
      (PM.tick (PM.pure (.norm vs)) s) := by
  rw [evaluateHOLFiniteState_eq_evaluate_def]
  by_cases h : s.clock = 0
  · have h' : (mk C (envOf ns vs) s).clock = 0 := h
    simp only [PM.tick, h, h', ite_true]; exact ⟨_, rfl⟩
  · have h' : ¬ (mk C (envOf ns vs) s).clock = 0 := h
    simp only [PM.tick, h, h', ite_false, decClock_mk]; exact ⟨rfl, rfl⟩

theorem lifts_return (C : Ctx) (ns : List MlS) (vs : List W) (s : St σ) (e : ExpHOL 64)
    (hw : WfE e = true) :
    Rel C ns vs.length (evaluateHOLFiniteState (mk C (envOf ns vs) s) (.return e))
      (PM.ev (evalE C ns vs · e) (fun w => PM.pure (.retv w)) s) := by
  rw [evaluateHOLFiniteState_eq_evaluate_def]
  simp only [ev1 C ns vs s e hw, PM.ev]
  cases evalE C ns vs s e with
  | none => rfl
  | some w =>
    simp only [Option.map_some, shapeOf_wv, sizeOfShapeWithContextHOL]
    exact ⟨_, rfl⟩

theorem lifts_raise (C : Ctx) (ns : List MlS) (vs : List W) (s : St σ) (id : MlS) (e : ExpHOL 64)
    (hw : WfE e = true) (hid : C.eshapes.lookup id = some .one) :
    Rel C ns vs.length (evaluateHOLFiniteState (mk C (envOf ns vs) s) (.raise id e))
      (PM.ev (evalE C ns vs · e) (fun w => PM.throw id w) s) := by
  rw [evaluateHOLFiniteState_eq_evaluate_def]
  simp only [ev1 C ns vs s e hw, PM.ev]
  have h1 : (mk C (envOf ns vs) s).eshapes.lookup id = some .one := hid
  rw [h1]
  cases evalE C ns vs s e with
  | none => rfl
  | some w =>
    simp only [Option.map_some, shapeOf_wv, sizeOfShapeWithContextHOL]
    rw [if_pos ⟨trivial, by decide⟩]
    exact ⟨_, rfl⟩

theorem lifts_assign (C : Ctx) (ns : List MlS) (vs : List W) (s : St σ) (x : MlS) (e : ExpHOL 64)
    (hw : WfE e = true) (hl : ns.length = vs.length) :
    Rel C ns vs.length (evaluateHOLFiniteState (mk C (envOf ns vs) s) (.assign .local x e))
      (PM.ev (evalE C ns vs · e) (fun v => setL ns x vs v fun vs' => PM.pure (.norm vs')) s) := by
  rw [evaluateHOLFiniteState_eq_evaluate_def]
  simp only [ev1 C ns vs s e hw, PM.ev, setL]
  cases evalE C ns vs s e with
  | none => rfl
  | some w =>
    simp only [Option.map_some, isValidValueHOLFinite_eq, isValid_mk]
    cases hi : idx ns x with
    | none => rfl
    | some i =>
      simp only [Option.isSome_some, ite_true, setKvarHOLFinite, setVar_mk, envOf_set w hi hl]
      exact ⟨rfl, by simp⟩

theorem lifts_store (C : Ctx) (ns : List MlS) (vs : List W) (s : St σ) (a e : ExpHOL 64)
    (hwa : WfE a = true) (hwe : WfE e = true) :
    Rel C ns vs.length (evaluateHOLFiniteState (mk C (envOf ns vs) s) (.store a e))
      (PM.ev (evalE C ns vs · a) (fun x => PM.ev (evalE C ns vs · e) fun v =>
        PM.upd (st64 C · x v) (PM.pure (.norm vs))) s) := by
  rw [evaluateHOLFiniteState_eq_evaluate_def]
  simp only [ev1 C ns vs s a hwa, ev1 C ns vs s e hwe, PM.ev, PM.upd]
  cases evalE C ns vs s a with
  | none => rfl
  | some x =>
    cases evalE C ns vs s e with
    | none => rfl
    | some v =>
      simp only [Option.map_some, flattenHOL, panMemStoresHOL, panMemStoreHOL, st64, mk]
      by_cases hd : C.dom x = true
      · simp only [hd, ite_true]
        refine ⟨?_, rfl⟩
        simp only [PM.pure, mk, Prod.mk.injEq, true_and]
        congr 1
        funext c; simp only [wrapM]; split <;> rfl
      · simp only [hd]; rfl

theorem lifts_store32 (C : Ctx) (ns : List MlS) (vs : List W) (s : St σ) (a e : ExpHOL 64)
    (hwa : WfE a = true) (hwe : WfE e = true) :
    Rel C ns vs.length (evaluateHOLFiniteState (mk C (envOf ns vs) s) (.store32 a e))
      (PM.ev (evalE C ns vs · a) (fun x => PM.ev (evalE C ns vs · e) fun v =>
        PM.upd (st32 C · x v) (PM.pure (.norm vs))) s) := by
  rw [evaluateHOLFiniteState_eq_evaluate_def]
  simp only [ev1 C ns vs s a hwa, ev1 C ns vs s e hwe, PM.ev, PM.upd]
  cases evalE C ns vs s a with
  | none => rfl
  | some x =>
    cases evalE C ns vs s e with
    | none => rfl
    | some v =>
      simp only [Option.map_some, st32_def]
      have hm : (mk C (envOf ns vs) s).memory = wrapM s.mem := rfl
      cases hst : @panMemStore32HOL 64 _ (wrapM s.mem) (Dom C)
          (fun _ => Classical.propDecidable _) false x (BitVec.ofNat 32 v.toNat) with
      | none =>
        have : @panMemStore32HOL 64 _ (mk C (envOf ns vs) s).memory (mk C (envOf ns vs) s).memaddrs
          (fun a => Classical.propDecidable _) (mk C (envOf ns vs) s).be x
          (BitVec.ofNat 32 v.toNat) = none := hst
        rw [this]; rfl
      | some m' =>
        have : @panMemStore32HOL 64 _ (mk C (envOf ns vs) s).memory (mk C (envOf ns vs) s).memaddrs
          (fun a => Classical.propDecidable _) (mk C (envOf ns vs) s).be x
          (BitVec.ofNat 32 v.toNat) = some m' := hst
        rw [this]
        refine ⟨?_, rfl⟩
        simp only [Option.map_some, PM.pure, mk, wrapM_unwM]

theorem lifts_storeByte (C : Ctx) (ns : List MlS) (vs : List W) (s : St σ) (a e : ExpHOL 64)
    (hwa : WfE a = true) (hwe : WfE e = true) :
    Rel C ns vs.length (evaluateHOLFiniteState (mk C (envOf ns vs) s) (.storeByte a e))
      (PM.ev (evalE C ns vs · a) (fun x => PM.ev (evalE C ns vs · e) fun v =>
        PM.upd (st8 C · x v) (PM.pure (.norm vs))) s) := by
  rw [evaluateHOLFiniteState_eq_evaluate_def]
  simp only [ev1 C ns vs s a hwa, ev1 C ns vs s e hwe, PM.ev, PM.upd]
  cases evalE C ns vs s a with
  | none => rfl
  | some x =>
    cases evalE C ns vs s e with
    | none => rfl
    | some v =>
      simp only [Option.map_some, st8_def]
      cases hst : @panMemStoreByteWord8HOL 64 _ (wrapM s.mem) (Dom C)
          (fun _ => Classical.propDecidable _) false x (BitVec.ofNat 8 v.toNat) with
      | none =>
        have : @panMemStoreByteWord8HOL 64 _ (mk C (envOf ns vs) s).memory
          (mk C (envOf ns vs) s).memaddrs (fun a => Classical.propDecidable _)
          (mk C (envOf ns vs) s).be x (BitVec.ofNat 8 v.toNat) = none := hst
        rw [this]; rfl
      | some m' =>
        have : @panMemStoreByteWord8HOL 64 _ (mk C (envOf ns vs) s).memory
          (mk C (envOf ns vs) s).memaddrs (fun a => Classical.propDecidable _)
          (mk C (envOf ns vs) s).be x (BitVec.ofNat 8 v.toNat) = some m' := hst
        rw [this]
        refine ⟨?_, rfl⟩
        simp only [Option.map_some, PM.pure, mk, wrapM_unwM]

/-! ## Control -/

theorem lifts_seq (C : Ctx) (ns : List MlS) (len : Nat) (t : PState σ) (s : St σ)
    (p q : ProgHOL 64) (m : PM σ SR) (k : List W → PM σ SR)
    (h1 : Rel C ns len (evaluateHOLFiniteState t p) (m s))
    (h2 : ∀ vs' s', m s = .ret (.norm vs') s' → vs'.length = len →
      evaluateHOLFiniteState t p = (none, mk C (envOf ns vs') s') →
      Rel C ns len (evaluateHOLFiniteState (mk C (envOf ns vs') s') q) (k vs' s')) :
    Rel C ns len (evaluateHOLFiniteState t (.seq p q)) (PM.seqS m k s) := by
  rw [evaluateHOLFiniteState_eq_evaluate_def]
  simp only [PM.seqS]
  rcases hm : m s with ⟨(vs' | vs' | vs' | w), s'⟩ | ⟨id, w, s'⟩ | s' | ⟨ev, s'⟩ | _
  all_goals (rw [hm] at h1; simp only [Rel] at h1 ⊢)
  · obtain ⟨he, hlen⟩ := h1; rw [he]; exact h2 vs' s' hm hlen he
  · obtain ⟨he, hlen⟩ := h1; rw [he]; exact ⟨rfl, hlen⟩
  · obtain ⟨he, hlen⟩ := h1; rw [he]; exact ⟨rfl, hlen⟩
  · obtain ⟨l, he⟩ := h1; rw [he]; exact ⟨l, rfl⟩
  · obtain ⟨l, he⟩ := h1; rw [he]; exact ⟨l, rfl⟩
  · obtain ⟨l, he⟩ := h1; rw [he]; exact ⟨l, rfl⟩
  · obtain ⟨l, he⟩ := h1; rw [he]; exact ⟨l, rfl⟩
  · cases hr : evaluateHOLFiniteState t p with
    | mk r t' => rw [hr] at h1; simp only at h1; subst h1; rfl

theorem lifts_ite (C : Ctx) (ns : List MlS) (vs : List W) (len : Nat) (s : St σ)
    (c : ExpHOL 64) (p q : ProgHOL 64) (m1 m2 : PM σ SR) (hw : WfE c = true)
    (h1 : Rel C ns len (evaluateHOLFiniteState (mk C (envOf ns vs) s) p) (m1 s))
    (h2 : Rel C ns len (evaluateHOLFiniteState (mk C (envOf ns vs) s) q) (m2 s)) :
    Rel C ns len (evaluateHOLFiniteState (mk C (envOf ns vs) s) (.ite c p q))
      (PM.ev (evalE C ns vs · c) (fun w => if w = 0 then m2 else m1) s) := by
  rw [evaluateHOLFiniteState_eq_evaluate_def]
  simp only [ev1 C ns vs s c hw, PM.ev]
  cases evalE C ns vs s c with
  | none => rfl
  | some w =>
    simp only [Option.map_some]
    by_cases h : w = 0
    · simp only [h, ite_true]; exact h2
    · simp only [h, ite_false]; exact h1

theorem lifts_dec (C : Ctx) (ns : List MlS) (vs : List W) (s : St σ) (x : MlS)
    (e : ExpHOL 64) (b : ProgHOL 64) (body : W → PM σ SR)
    (hw : WfE e = true) (hl : ns.length = vs.length)
    (h : ∀ v, evalE C ns vs s e = some v →
      Rel C (x :: ns) (vs.length + 1)
        (evaluateHOLFiniteState (mk C (envOf (x :: ns) (v :: vs)) s) b) (body v s)) :
    Rel C ns vs.length (evaluateHOLFiniteState (mk C (envOf ns vs) s) (.dec x .one e b))
      (PM.ev (evalE C ns vs · e) (fun v => PM.popS (unpush ns x vs) (body v)) s) := by
  rw [evaluateHOLFiniteState_eq_evaluate_def]
  simp only [ev1 C ns vs s e hw, PM.ev]
  cases hE : evalE C ns vs s e with
  | none => rfl
  | some v =>
    simp only [Option.map_some, shapeOf_wv, shapeEq_one, ite_true, setVar_mk, envOf_push,
      PM.popS]
    have hb := h v hE
    have hlk : (mk C (envOf ns vs) s).locals.lookup x = (envOf ns vs).lookup x := rfl
    rcases hm : body v s with ⟨(vs' | vs' | vs' | w), s'⟩ | ⟨id, w, s'⟩ | s' | ⟨ev, s'⟩ | _
    all_goals (rw [hm] at hb; simp only [Rel] at hb ⊢)
    · obtain ⟨he, hlen⟩ := hb; rw [he]
      exact ⟨by rw [← envOf_pop x hl hlen]; rfl, unpush_length hlen⟩
    · obtain ⟨he, hlen⟩ := hb; rw [he]
      exact ⟨by rw [← envOf_pop x hl hlen]; rfl, unpush_length hlen⟩
    · obtain ⟨he, hlen⟩ := hb; rw [he]
      exact ⟨by rw [← envOf_pop x hl hlen]; rfl, unpush_length hlen⟩
    · obtain ⟨l, he⟩ := hb; rw [he]; exact ⟨_, rfl⟩
    · obtain ⟨l, he⟩ := hb; rw [he]; exact ⟨_, rfl⟩
    · obtain ⟨l, he⟩ := hb; rw [he]; exact ⟨_, rfl⟩
    · obtain ⟨l, he⟩ := hb; rw [he]; exact ⟨_, rfl⟩
    · exact hb

/-- The loop, for any fuel `n` not below the clock.  The body is related at every state whose
clock is at most `K`; the iteration count is bounded by the clock, which each iteration lowers. -/
theorem lifts_while (C : Ctx) (ns : List MlS) (len K : Nat) (c : ExpHOL 64) (b : ProgHOL 64)
    (body : List W → PM σ SR) (hw : WfE c = true)
    (hb : ∀ vs (s : St σ), s.clock ≤ K → vs.length = len →
      Rel C ns len (evaluateHOLFiniteState (mk C (envOf ns vs) s) b) (body vs s)) :
    ∀ (n : Nat) (vs : List W) (s : St σ), s.clock ≤ n → s.clock ≤ K → vs.length = len →
      Rel C ns len (evaluateHOLFiniteState (mk C (envOf ns vs) s) (.while c b))
        (PM.whileN (evalE C ns · · c) body n vs s) := by
  intro n
  induction n with
  | zero =>
    intro vs s hn _ hl
    rw [evaluateHOLFiniteState_eq_evaluate_def]
    unfold PM.whileN
    simp only [ev2 C ns vs s c hw]
    cases evalE C ns vs s c with
    | none => rfl
    | some w =>
      simp only [Option.map_some]
      by_cases h : w = 0
      · simp only [h, ne_eq, not_true_eq_false, ite_false, ite_true]; exact ⟨rfl, hl⟩
      · have hc : s.clock = 0 := by omega
        have hc' : (mk C (envOf ns vs) s).clock = 0 := hc
        simp only [h, ne_eq, not_false_eq_true, ite_true, ite_false, hc, hc']; exact ⟨_, rfl⟩
  | succ n ih =>
    intro vs s hn hK hl
    rw [evaluateHOLFiniteState_eq_evaluate_def]
    unfold PM.whileN
    simp only [ev2 C ns vs s c hw]
    cases evalE C ns vs s c with
    | none => rfl
    | some w =>
      simp only [Option.map_some]
      by_cases h : w = 0
      · simp only [h, ne_eq, not_true_eq_false, ite_false, ite_true]; exact ⟨rfl, hl⟩
      · by_cases hc : s.clock = 0
        · have hc' : (mk C (envOf ns vs) s).clock = 0 := hc
          simp only [h, ne_eq, not_false_eq_true, ite_true, ite_false, hc, hc']; exact ⟨_, rfl⟩
        · have hc' : ¬ (mk C (envOf ns vs) s).clock = 0 := hc
          simp only [h, ne_eq, not_false_eq_true, ite_true, ite_false, hc, hc', decClock_mk]
          have hbody := hb vs s.dec (by simp; omega) hl
          rcases hm : body vs s.dec with
            ⟨(vs' | vs' | vs' | w), s'⟩ | ⟨id, w, s'⟩ | s' | ⟨ev, s'⟩ | _
          all_goals (rw [hm] at hbody; simp only [Rel] at hbody ⊢)
          · obtain ⟨he, hlen⟩ := hbody; rw [he]
            have := mk_clock_le he
            simp only [St.dec_clock] at this
            exact ih vs' s' (by omega) (by omega) hlen
          · obtain ⟨he, hlen⟩ := hbody; rw [he]; exact ⟨rfl, hlen⟩
          · obtain ⟨he, hlen⟩ := hbody; rw [he]
            have := mk_clock_le he
            simp only [St.dec_clock] at this
            exact ih vs' s' (by omega) (by omega) hlen
          · obtain ⟨l, he⟩ := hbody; rw [he]; exact ⟨l, rfl⟩
          · obtain ⟨l, he⟩ := hbody; rw [he]; exact ⟨l, rfl⟩
          · obtain ⟨l, he⟩ := hbody; rw [he]; exact ⟨l, rfl⟩
          · obtain ⟨l, he⟩ := hbody; rw [he]; exact ⟨l, rfl⟩
          · cases hr : evaluateHOLFiniteState (mk C (envOf ns vs) s.dec) b with
            | mk r t' => rw [hr] at hbody; simp only at hbody; subst hbody; rfl

end ConPanqueque.Lift
