import ConPanqueque.Lift.Constr

/-!
# Lift kit, part 6: calls

`SoundΦ C K Φ`: the function environment `Φ` is right for callee states of clock below `K`:
where `Φ g ws` is `none` the code lookup of the semantics fails, and where it is `some m` the
lookup gives a body and parameters, and the body run from `ws` is related (`RelF`) to `m`.

The four call lemmas (tail call, call with a target, call with a handler, declaring call) need
`s.clock ≤ K` only: a call first spends one clock unit.
-/

namespace ConPanqueque.Lift
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact

variable {σ : Type}

def SoundΦ (C : Ctx) (K : Nat) (Φ : MlS → List W → Option (PM σ W)) : Prop :=
  ∀ g ws, match Φ g ws with
    | none => lookupCodeHOLFinite C.code.lookup g (ws.map wv) = none
    | some m => ∃ ps body,
        lookupCodeHOLFinite C.code.lookup g (ws.map wv) = some (body, envOf ps ws, .one) ∧
        ∀ s : St σ, s.clock < K →
          RelF C (evaluateHOLFiniteState (mk C (envOf ps ws) s) body) (m s)

/-- The declared exceptions carry one word. -/
def ExnsOK (C : Ctx) (exns : List MlS) : Prop :=
  ∀ id, exns.contains id = true → C.eshapes.lookup id = some .one

@[simp] theorem callEntry_mk (C : Ctx) (l l' : HolFiniteMapExact MlS (ValueHOL 64)) (s : St σ) :
    callEntryStateHOLFinite (mk C l s) l' = mk C l' s.dec := rfl

/-- The common part of every call: arguments, lookup, clock, and the callee's outcome. -/
theorem call_pre (C : Ctx) (K : Nat) (Φ : MlS → List W → Option (PM σ W)) (hΦ : SoundΦ C K Φ)
    (s : St σ) (hk : s.clock ≤ K) (hc : s.clock ≠ 0) (f : MlS) (ws : List W) (m : PM σ W)
    (hm : Φ f ws = some m) :
    ∃ ps body, lookupCodeHOLFinite C.code.lookup f (ws.map wv) = some (body, envOf ps ws, .one) ∧
      RelF C (evaluateHOLFiniteState (mk C (envOf ps ws) s.dec) body) (m s.dec) := by
  have h := hΦ f ws
  rw [hm] at h
  obtain ⟨ps, body, h1, h2⟩ := h
  exact ⟨ps, body, h1, h2 s.dec (by simp only [St.dec_clock]; omega)⟩

theorem lifts_call (C : Ctx) (K : Nat) (Φ : MlS → List W → Option (PM σ W)) (hΦ : SoundΦ C K Φ)
    (exns : List MlS) (hex : ExnsOK C exns)
    (ns : List MlS) (vs : List W) (s : St σ) (hl : ns.length = vs.length) (hk : s.clock ≤ K)
    (info : Option (Option (VarKind × MlS) × Option (MlS × MlS × ProgHOL 64)))
    (f : MlS) (args : List (ExpHOL 64)) (hw : WfEs args = true)
    (ht : ∀ k x h, info = some (some (k, x), h) → k = .local)
    (H : List W → PM σ SR)
    (hh : ∀ tgt hid hvar hp, info = some (tgt, some (hid, hvar, hp)) → exns.contains hid = true ∧
      ∀ vs' (s' : St σ), s'.clock ≤ K → vs'.length = vs.length →
        Rel C ns vs.length (evaluateHOLFiniteState (mk C (envOf ns vs') s') hp) (H vs' s')) :
    Rel C ns vs.length (evaluateHOLFiniteState (mk C (envOf ns vs) s) (.call info f args))
      (PM.ev (evalEs C ns vs · args) (fun ws =>
        match Φ f ws with
        | none => PM.fault
        | some m => PM.call m (onRet ns vs (info.map Prod.fst)) (fun id w =>
            match info with
            | some (_, some (hid, hvar, _)) =>
                if id = hid then setL ns hvar vs w H else PM.throw id w
            | _ => PM.throw id w)) s) := by
  rw [evaluateHOLFiniteState_call]
  simp only [evs C ns vs s args hw, PM.ev]
  cases evalEs C ns vs s args with
  | none => rfl
  | some ws =>
    simp only [Option.map_some]
    have hcode : (mk C (envOf ns vs) s).code.lookup = C.code.lookup := rfl
    rw [hcode]
    cases hm : Φ f ws with
    | none =>
      have h := hΦ f ws
      rw [hm] at h
      simp only at h
      rw [h]; rfl
    | some m =>
      by_cases hc : s.clock = 0
      · have h := hΦ f ws
        rw [hm] at h
        obtain ⟨ps, body, h1, -⟩ := h
        have hc' : (mk C (envOf ns vs) s).clock = 0 := hc
        rw [h1]
        simp only [hc', ite_true, PM.call, hc]
        exact ⟨_, rfl⟩
      · obtain ⟨ps, body, h1, hr⟩ := call_pre C K Φ hΦ s hk hc f ws m hm
        have hc' : ¬ (mk C (envOf ns vs) s).clock = 0 := hc
        rw [h1]
        simp only [hc', ite_false, PM.call, hc, callEntry_mk]
        rcases ho : m s.dec with ⟨w, s'⟩ | ⟨id, w, s'⟩ | s' | ⟨ev, s'⟩ | _
        all_goals (rw [ho] at hr; simp only [RelF] at hr)
        · obtain ⟨l, he⟩ := hr
          rw [he]
          simp only [shapeOf_wv, shapeEq_one, ite_true]
          cases info with
          | none => exact ⟨_, rfl⟩
          | some th =>
            obtain ⟨tgt, h⟩ := th
            cases tgt with
            | none => exact ⟨rfl, rfl⟩
            | some kx =>
              obtain ⟨k, x⟩ := kx
              obtain rfl := ht k x h rfl
              simp only [isValid_mk, Option.map_some, onRet, setL]
              cases hi : idx ns x with
              | none => rfl
              | some i =>
                simp only [Option.isSome_some, ite_true]
                refine ⟨?_, by simp⟩
                rw [← envOf_set w hi hl]; rfl
        · obtain ⟨l, he⟩ := hr
          have hcl := mk_clock_le he
          simp only [St.dec_clock] at hcl
          rw [he]
          simp only
          cases info with
          | none => exact ⟨_, rfl⟩
          | some th =>
            obtain ⟨tgt, h⟩ := th
            cases h with
            | none => exact ⟨_, rfl⟩
            | some hd =>
              obtain ⟨hid, hvar, hp⟩ := hd
              obtain ⟨hin, hH⟩ := hh tgt hid hvar hp rfl
              simp only
              by_cases hid' : id = hid
              · subst hid'
                have hes : (mk C (envOf ns vs) s).eshapes.lookup id = some .one := hex id hin
                simp only [ite_true, hes, shapeOf_wv, shapeEq_one, Bool.true_and, isValid_mk,
                  setL]
                cases hi : idx ns hvar with
                | none => rfl
                | some i =>
                  simp only [Option.isSome_some, ite_true]
                  have := hH (vs.set i w) s' (by omega) (by simp)
                  rw [← envOf_set w hi hl] at this
                  exact this
              · simp only [hid', ite_false]; exact ⟨_, rfl⟩
        · obtain ⟨l, he⟩ := hr; rw [he]; exact ⟨_, rfl⟩
        · obtain ⟨l, he⟩ := hr; rw [he]; exact ⟨_, rfl⟩
        · cases hpair : evaluateHOLFiniteState (mk C (envOf ps ws) s.dec) body with
          | mk r t' =>
            rw [hpair] at hr
            simp only at hr
            rcases hr with rfl | rfl | rfl | rfl <;> rfl

theorem lifts_decCall (C : Ctx) (K : Nat) (Φ : MlS → List W → Option (PM σ W)) (hΦ : SoundΦ C K Φ)
    (ns : List MlS) (vs : List W) (s : St σ) (hl : ns.length = vs.length) (hk : s.clock ≤ K)
    (x f : MlS) (args : List (ExpHOL 64)) (b : ProgHOL 64) (hw : WfEs args = true)
    (body : W → PM σ SR)
    (hb : ∀ v (s' : St σ), s'.clock ≤ K →
      Rel C (x :: ns) (vs.length + 1)
        (evaluateHOLFiniteState (mk C (envOf (x :: ns) (v :: vs)) s') b) (body v s')) :
    Rel C ns vs.length (evaluateHOLFiniteState (mk C (envOf ns vs) s) (.decCall x .one f args b))
      (PM.ev (evalEs C ns vs · args) (fun ws =>
        match Φ f ws with
        | none => PM.fault
        | some m => PM.call m (fun w => PM.popS (unpush ns x vs) (body w)) PM.throw) s) := by
  rw [evaluateHOLFiniteState_eq_evaluate_def]
  simp only [evs C ns vs s args hw, PM.ev]
  cases evalEs C ns vs s args with
  | none => rfl
  | some ws =>
    simp only [Option.map_some]
    have hcode : (mk C (envOf ns vs) s).code.lookup = C.code.lookup := rfl
    rw [hcode]
    cases hm : Φ f ws with
    | none =>
      have h := hΦ f ws
      rw [hm] at h
      simp only at h
      rw [h]; rfl
    | some m =>
      by_cases hc : s.clock = 0
      · have h := hΦ f ws
        rw [hm] at h
        obtain ⟨ps, body', h1, -⟩ := h
        have hc' : (mk C (envOf ns vs) s).clock = 0 := hc
        rw [h1]
        simp only [hc', ite_true, PM.call, hc]
        exact ⟨_, rfl⟩
      · obtain ⟨ps, body', h1, hr⟩ := call_pre C K Φ hΦ s hk hc f ws m hm
        have hc' : ¬ (mk C (envOf ns vs) s).clock = 0 := hc
        rw [h1]
        simp only [hc', ite_false, PM.call, hc, callEntry_mk]
        rcases ho : m s.dec with ⟨w, s'⟩ | ⟨id, w, s'⟩ | s' | ⟨ev, s'⟩ | _
        all_goals (rw [ho] at hr; simp only [RelF] at hr)
        · obtain ⟨l, he⟩ := hr
          have hcl := mk_clock_le he
          simp only [St.dec_clock] at hcl
          rw [he]
          simp only [shapeOf_wv, shapeEq_one, Bool.and_self, ite_true, PM.popS]
          have hst : setVarHOLFinite x (wv w)
              { (mk C l s') with locals := (mk C (envOf ns vs) s).locals } =
              mk C (envOf (x :: ns) (w :: vs)) s' := by
            rw [← envOf_push]; rfl
          rw [hst]
          have hb' := hb w s' (by omega)
          rcases hm' : body w s' with
            ⟨(vs' | vs' | vs' | w'), s''⟩ | ⟨id, w', s''⟩ | s'' | ⟨ev, s''⟩ | _
          all_goals (rw [hm'] at hb'; simp only [Rel] at hb' ⊢)
          · obtain ⟨he', hlen⟩ := hb'; rw [he']
            exact ⟨by rw [← envOf_pop x hl hlen]; rfl, unpush_length hlen⟩
          · obtain ⟨he', hlen⟩ := hb'; rw [he']
            exact ⟨by rw [← envOf_pop x hl hlen]; rfl, unpush_length hlen⟩
          · obtain ⟨he', hlen⟩ := hb'; rw [he']
            exact ⟨by rw [← envOf_pop x hl hlen]; rfl, unpush_length hlen⟩
          · obtain ⟨l', he'⟩ := hb'; rw [he']; exact ⟨_, rfl⟩
          · obtain ⟨l', he'⟩ := hb'; rw [he']; exact ⟨_, rfl⟩
          · obtain ⟨l', he'⟩ := hb'; rw [he']; exact ⟨_, rfl⟩
          · obtain ⟨l', he'⟩ := hb'; rw [he']; exact ⟨_, rfl⟩
          · exact hb'
        · obtain ⟨l, he⟩ := hr; rw [he]; exact ⟨_, rfl⟩
        · obtain ⟨l, he⟩ := hr; rw [he]; exact ⟨_, rfl⟩
        · obtain ⟨l, he⟩ := hr; rw [he]; exact ⟨_, rfl⟩
        · cases hpair : evaluateHOLFiniteState (mk C (envOf ps ws) s.dec) body' with
          | mk r t' =>
            rw [hpair] at hr
            simp only at hr
            rcases hr with rfl | rfl | rfl | rfl <;> rfl

end ConPanqueque.Lift
