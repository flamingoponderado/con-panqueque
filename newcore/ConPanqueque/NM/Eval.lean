import ConPanqueque.NM.Mask
import ConPanqueque.NM.Sem

/-!
# NM/Eval: `eval` (node + frame ↦ value) and its soundness

`eval` performs NO reduction (PROTOTYPE-SPEC Part C §3.3): leaves become values, binders become
closures over the frame trimmed for them, a `let` and an application whose head may still fire
β become thunks, and an application whose head is a constant, a projection or a variable bound
to a value that is neither a λ-closure nor a thunk becomes ONE neutral spine.

Soundness is syntactic: the result reads back as the node's readback under the frame
(`eval_rb`), hence the directed row `RedRow` holds by reflexivity (`eval_sound`) and the
result denotes the node at the shifted level valuation and the environment's values
(`eval_den`, con-leche's `eval_instantiateList` and `eval_instLevels`).

The tables `lc`, `cval`, `ev`, `ft`, `frc`, `vt` of the prototype memoise or intern this pure,
total function and its results; they have no counterpart in L1.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules

/-- `fr_lookup`: the binding of index `i`, if the frame holds one. -/
def Frame.lookup (fr : Frame) (i : Nat) : Option Val :=
  match fr.slots[i]? with
  | some v => if v.isDummy then none else some v
  | none => none

/-- `mk_app`: the neutral application of `f` to `more`; a spine is extended, never nested. -/
def mkApp (f : Val) (more : List Val) : Val :=
  match more with
  | [] => f
  | _ :: _ =>
    match f with
    | .app h args => .app h (args ++ more)
    | _ => .app f more

/-- The strict-application test on the head node of a spine, under the (trimmed) frame: a
constant, a projection, or a variable bound to a value that is neither a λ-closure nor a
thunk. -/
def strictHead (h : Expr) (fr : Frame) : Bool :=
  match h with
  | .const _ _ | .proj _ _ _ => true
  | .bvar i =>
    match fr.lookup i with
    | some v => !v.isLamOrThunk
    | none => false
  | _ => false

mutual
/-- **`eval`.**  `none` is the prototype's `ERR` (a loose bound variable; an `fvar` node, which
the front end rejects). -/
def eval : Expr → Frame → Option Val
  | .bvar i, fr => fr.lookup i
  | .fvar _ _, _ => none
  | .sort u, fr => some (.sort (u.subst fr.inst.ps fr.inst.us))
  | .const c us, fr => some (.const c (us.map (Level.subst fr.inst.ps fr.inst.us)))
  | .lit l, _ => some (.lit l)
  | .proj s i e, fr => (eval e fr).map (.proj s i)
  | .lam ty b, fr =>
    let f := trimFor (.lam ty b) fr
    some (.lam ty b f.inst f.slots)
  | .forallE ty b, fr =>
    let f := trimFor (.forallE ty b) fr
    some (.pi ty b f.inst f.slots)
  | .letE ty v b, fr =>
    let f := trimFor (.letE ty v b) fr
    some (.thunk (.letE ty v b) f.inst f.slots)
  | .app f a, fr =>
    let fr' := trimFor (.app f a) fr
    if strictHead f.getAppFn fr' then
      match evalSp f fr', eval a fr' with
      | some (h, args), some v => some (mkApp h (args ++ [v]))
      | _, _ => none
    else some (.thunk (.app f a) fr'.inst fr'.slots)
/-- The head value and the argument values of a strict spine. -/
def evalSp : Expr → Frame → Option (Val × List Val)
  | .app f a, fr =>
    match evalSp f fr, eval a fr with
    | some (h, args), some v => some (h, args ++ [v])
    | _, _ => none
  | .bvar i, fr => (fr.lookup i).map (·, [])
  | .const c us, fr => some (.const c (us.map (Level.subst fr.inst.ps fr.inst.us)), [])
  | .proj s i e, fr => (eval e fr).map fun v => (.proj s i v, [])
  | .fvar _ _, _ => none
  | .sort _, _ => none
  | .lit _, _ => none
  | .lam _ _, _ => none
  | .forallE _ _, _ => none
  | .letE _ _ _, _ => none
end

/-! ## Readback of the constructions -/

theorem Frame.lookup_some {fr : Frame} {i : Nat} {v : Val} (h : fr.lookup i = some v) :
    fr.slots[i]? = some v ∧ v.isDummy = false := by
  unfold Frame.lookup at h
  split at h
  · rename_i w hw
    split at h
    · exact nomatch h
    · rename_i hd
      obtain rfl := Option.some.inj h
      exact ⟨hw, by simpa using hd⟩
  · exact nomatch h

theorem mkAppN_append_one (f : Expr) (as : List Expr) (a : Expr) :
    Expr.mkAppN f (as ++ [a]) = .app (Expr.mkAppN f as) a := by
  induction as generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (.app f x)

theorem mkAppN_append (f : Expr) (as bs : List Expr) :
    Expr.mkAppN f (as ++ bs) = Expr.mkAppN (Expr.mkAppN f as) bs := by
  induction as generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (.app f x)

/-- **N-ary spines**: `mkApp` reads back as the application spine. -/
theorem rb_mkApp (f : Val) (more : List Val) :
    (mkApp f more).rb = Expr.mkAppN f.rb (rbs more) := by
  cases more with
  | nil => rfl
  | cons x xs =>
    cases f <;> simp only [mkApp, Val.rb, rbs_append, mkAppN_append]

theorem WF_mkApp {f : Val} {more : List Val} (hf : f.WF) (hfd : f.isDummy = false)
    (hm : WFs more) (hmd : ∀ x ∈ more, x.isDummy = false) : (mkApp f more).WF := by
  cases more with
  | nil => exact hf
  | cons x xs =>
    cases f with
    | dummy => exact nomatch hfd
    | app h args =>
      rw [Val.WF] at hf
      show (Val.app h (args ++ x :: xs)).WF
      rw [Val.WF]
      refine ⟨⟨hf.1.1, hf.1.2.append hm⟩, hf.2.1, fun y hy => ?_⟩
      rcases List.mem_append.mp hy with hy | hy
      · exact hf.2.2 y hy
      · exact hmd y hy
    | _ =>
      show (Val.app _ (x :: xs)).WF
      rw [Val.WF]
      exact ⟨⟨hf, hm⟩, hfd, hmd⟩

theorem isDummy_mkApp {f : Val} {more : List Val} (hf : f.isDummy = false) :
    (mkApp f more).isDummy = false := by
  cases more with
  | nil => exact hf
  | cons x xs => cases f <;> first | rfl | exact nomatch hf

theorem clos_app (f a : Expr) (i : Inst) (vs : List Expr) :
    clos (.app f a) i vs = .app (clos f i vs) (clos a i vs) := by
  simp [clos, Expr.instantiateLevelParams, Expr.instantiateList]

theorem clos_proj (s : Name) (j : Nat) (e : Expr) (i : Inst) (vs : List Expr) :
    clos (.proj s j e) i vs = .proj s j (clos e i vs) := by
  simp [clos, Expr.instantiateLevelParams, Expr.instantiateList]

/-- The readback of a bound variable the frame binds. -/
theorem Frame.rb_bvar {fr : Frame} (hwf : WFs fr.slots) {i : Nat} {v : Val}
    (h : fr.slots[i]? = some v) : fr.rb (.bvar i) = v.rb := by
  have hg : (rbs fr.slots)[i - 0]? = some v.rb := by rw [Nat.sub_zero, rbs_getElem?, h]; rfl
  exact instantiateList_bvar_of_get (Nat.zero_le i) hg
    (rbs_closed _ hwf _ (List.mem_of_getElem? hg))

/-! ## Soundness of `eval` -/

/-- What a successful `eval` and a successful `evalSp` return. -/
theorem eval_evalSp_rb : ∀ (e : Expr) (fr : Frame), fr.WF e →
    (∀ v, eval e fr = some v → v.rb = fr.rb e ∧ v.WF ∧ v.isDummy = false) ∧
    (∀ h args, evalSp e fr = some (h, args) →
      Expr.mkAppN h.rb (rbs args) = fr.rb e ∧ h.WF ∧ WFs args ∧ h.isDummy = false ∧
        ∀ x ∈ args, x.isDummy = false) := by
  intro e
  induction e with
  | bvar i =>
    intro fr hwf
    refine ⟨fun v h => ?_, fun h args hs => ?_⟩
    · rw [eval] at h
      obtain ⟨hg, hd⟩ := Frame.lookup_some h
      exact ⟨(Frame.rb_bvar hwf.slots hg).symm, WFs_iff.mp hwf.slots v (List.mem_of_getElem? hg), hd⟩
    · rw [evalSp, Option.map_eq_some_iff] at hs
      obtain ⟨v, h, he⟩ := hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨hg, hd⟩ := Frame.lookup_some h
      exact ⟨(Frame.rb_bvar hwf.slots hg).symm, WFs_iff.mp hwf.slots v (List.mem_of_getElem? hg),
        trivial, hd, fun _ hx => nomatch hx⟩
  | fvar _ _ =>
    intro fr _
    refine ⟨fun v h => ?_, fun h args hs => ?_⟩
    · rw [eval] at h; exact nomatch h
    · rw [evalSp] at hs; exact nomatch hs
  | sort u =>
    intro fr _
    refine ⟨fun v h => ?_, fun h args hs => by rw [evalSp] at hs; exact nomatch hs⟩
    rw [eval] at h
    obtain rfl := Option.some.inj h
    exact ⟨by simp [Val.rb, Frame.rb, clos, Expr.instantiateLevelParams, Expr.instantiateList],
      trivial, rfl⟩
  | const c us =>
    intro fr _
    refine ⟨fun v h => ?_, fun h args hs => ?_⟩
    · rw [eval] at h
      obtain rfl := Option.some.inj h
      exact ⟨by simp [Val.rb, Frame.rb, clos, Expr.instantiateLevelParams, Expr.instantiateList],
        trivial, rfl⟩
    · rw [evalSp] at hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
      exact ⟨by simp [Val.rb, rbs, Expr.mkAppN, Frame.rb, clos, Expr.instantiateLevelParams,
        Expr.instantiateList], trivial, trivial, rfl, fun _ hx => nomatch hx⟩
  | lit l =>
    intro fr _
    refine ⟨fun v h => ?_, fun h args hs => by rw [evalSp] at hs; exact nomatch hs⟩
    rw [eval] at h
    obtain rfl := Option.some.inj h
    exact ⟨by simp [Val.rb, Frame.rb, clos, Expr.instantiateLevelParams, Expr.instantiateList],
      trivial, rfl⟩
  | proj s j e ih =>
    intro fr hwf
    have hwe : fr.WF e := ⟨hwf.slots, hwf.covers.proj⟩
    refine ⟨fun v h => ?_, fun h args hs => ?_⟩
    · rw [eval, Option.map_eq_some_iff] at h
      obtain ⟨w, hw, rfl⟩ := h
      obtain ⟨h1, h2, h3⟩ := (ih fr hwe).1 w hw
      exact ⟨by rw [Val.rb, h1]; exact (clos_proj ..).symm, by rw [Val.WF]; exact ⟨h2, h3⟩, rfl⟩
    · rw [evalSp, Option.map_eq_some_iff] at hs
      obtain ⟨w, hw, he⟩ := hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨h1, h2, h3⟩ := (ih fr hwe).1 w hw
      exact ⟨by rw [rbs, Expr.mkAppN, Val.rb, h1]; exact (clos_proj ..).symm,
        by rw [Val.WF]; exact ⟨h2, h3⟩, trivial, rfl, fun _ hx => nomatch hx⟩
  | lam ty b _ _ =>
    intro fr hwf
    refine ⟨fun v h => ?_, fun h args hs => by rw [evalSp] at hs; exact nomatch hs⟩
    rw [eval] at h
    obtain rfl := Option.some.inj h
    have ht := trimFor_WF hwf
    exact ⟨by rw [Val.rb]; exact trimFor_rb hwf, by rw [Val.WF]; exact ⟨ht.covers, ht.slots⟩, rfl⟩
  | forallE ty b _ _ =>
    intro fr hwf
    refine ⟨fun v h => ?_, fun h args hs => by rw [evalSp] at hs; exact nomatch hs⟩
    rw [eval] at h
    obtain rfl := Option.some.inj h
    have ht := trimFor_WF hwf
    exact ⟨by rw [Val.rb]; exact trimFor_rb hwf, by rw [Val.WF]; exact ⟨ht.covers, ht.slots⟩, rfl⟩
  | letE ty x b _ _ _ =>
    intro fr hwf
    refine ⟨fun v h => ?_, fun h args hs => by rw [evalSp] at hs; exact nomatch hs⟩
    rw [eval] at h
    obtain rfl := Option.some.inj h
    have ht := trimFor_WF hwf
    exact ⟨by rw [Val.rb]; exact trimFor_rb hwf, by rw [Val.WF]; exact ⟨ht.covers, ht.slots⟩, rfl⟩
  | app f a ihf iha =>
    intro fr hwf
    have spine : ∀ (fr : Frame), fr.WF (.app f a) → ∀ h args v,
        evalSp f fr = some (h, args) → eval a fr = some v →
        Expr.mkAppN h.rb (rbs (args ++ [v])) = fr.rb (.app f a) ∧ h.WF ∧ WFs (args ++ [v]) ∧
          h.isDummy = false ∧ ∀ x ∈ args ++ [v], x.isDummy = false := by
      intro fr hwf h args v hs hv
      obtain ⟨h1, h2, h3, h4, h7⟩ := (ihf fr ⟨hwf.slots, hwf.covers.app.1⟩).2 h args hs
      obtain ⟨h5, h6, h8⟩ := (iha fr ⟨hwf.slots, hwf.covers.app.2⟩).1 v hv
      refine ⟨?_, h2, h3.append (by rw [WFs]; exact ⟨h6, trivial⟩), h4, fun x hx => ?_⟩
      · rw [rbs_append, show rbs [v] = [v.rb] from rfl, mkAppN_append_one, h1, h5]
        exact (clos_app ..).symm
      · rcases List.mem_append.mp hx with hx | hx
        · exact h7 x hx
        · rw [List.mem_singleton.mp hx]; exact h8
    refine ⟨fun v h => ?_, fun h args hs => ?_⟩
    · rw [eval] at h
      have ht := trimFor_WF hwf
      dsimp only at h
      split at h
      · split at h
        · rename_i hd args w hs hw
          obtain rfl := Option.some.inj h
          obtain ⟨h1, h2, h3, h4, h5⟩ := spine _ ht hd args w hs hw
          exact ⟨by rw [rb_mkApp, h1]; exact trimFor_rb hwf, WF_mkApp h2 h4 h3 h5, isDummy_mkApp h4⟩
        · exact nomatch h
      · obtain rfl := Option.some.inj h
        exact ⟨by rw [Val.rb]; exact trimFor_rb hwf, by rw [Val.WF]; exact ⟨ht.covers, ht.slots⟩, rfl⟩
    · rw [evalSp] at hs
      split at hs
      · rename_i hd as w hs' hw
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
        exact spine fr hwf _ as w hs' hw
      · exact nomatch hs

/-- **`eval` is sound, syntactically**: the value reads back as the node under the frame; it
is well formed and is not `dummy`. -/
theorem eval_rb {e : Expr} {fr : Frame} {v : Val} (hwf : fr.WF e) (h : eval e fr = some v) :
    v.rb = fr.rb e ∧ v.WF ∧ v.isDummy = false :=
  (eval_evalSp_rb e fr hwf).1 v h

/-- **`eval` in the form `MachineSound.eval` asks for**: the directed row from the closure's
readback to the value's. -/
theorem eval_sound {V : Type _} [SetTheory V] (M : Name → List Nat → V) {e : Expr} {fr : Frame}
    {v : Val} (hwf : fr.WF e) (h : eval e fr = some v) : RedRow M (fr.rb e) v.rb := by
  rw [(eval_rb hwf h).1]
  exact fun _ _ => Red.refl_sound

/-- **The denotation of an evaluated node**: the node read at the level valuation shifted by
the frame's instance and at the values of the frame's slots. -/
theorem eval_den {V : Type _} [SetTheory V] (M : Name → List Nat → V) (φ : Name → Nat)
    (σ : Nat → V) {e : Expr} {fr : Frame} {v : Val} (hwf : fr.WF e) (h : eval e fr = some v) :
    Sem.eval M φ σ ρ₀ v.rb =
      Sem.eval M (Level.substFn φ fr.inst.ps fr.inst.us) σ
        (instEList 0 ((rbs fr.slots).map (Sem.eval M φ σ ρ₀)) ρ₀) e := by
  rw [(eval_rb hwf h).1]
  exact den_closure e _ _ _ (rbs_closed _ hwf.slots)

end NM
