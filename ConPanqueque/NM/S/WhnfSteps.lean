import ConPanqueque.NM.S.Rescue
import ConPanqueque.NM.S.Iota

/-!
# NM/S/WhnfSteps: the steps of weak-head reduction of the stateful machine

`prepareMajor`, `appStep`, `coreStep` of `NM/Whnf.lean` with their function parameters and the
oracle stateful.  Same control flow, same order of calls.  The fuel knot is elsewhere.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V] {σ : Type} {d : Nat}


/-! ## The major's preparation -/

/-- **`prepare_major`** (`prepareMajor`), stateful.  The literal is expanded only under the
flag (`lit_to_ctor`, `12_red.pk:532`: `G_NATLIT`). -/
def prepareMajorS (O : OracleS σ) (env : Env) (wc wh : Val → M σ Val) (c : Name) (major : Val) :
    M σ Val := do
  let me ← majorToCtorS O env wc wh c major
  if recIsK env c then pure me
  else if me.isCtorApp env && !me.isNatSucc then pure me
  else do
    let p ← O.majorIsProof c me
    match p with
    | true => pure me
    | false => do
      let m0 ← wh me
      majorToCtorS O env wc wh c (if natLitStored env then litToCtor m0 else m0)

theorem prepareMajorS_sound {O : OracleS σ} {env : Env} (m : EnvModel V env) {I : σ → Prop}
    (hO : O.Sound m d I) {wc wh : Val → M σ Val} (hwc : RedFnS m d I wc)
    (hwh : RedFnS m d I wh) (c : Name) : RedFnS m d I (prepareMajorS O env wc wh c) := by
  intro v hv
  unfold prepareMajorS
  refine Triple.bind (majorToCtorS_sound m hO hv hwc hwh) fun me ⟨h1, h2⟩ => ?_
  split
  · exact Triple.pure ⟨h1, h2⟩
  split
  · exact Triple.pure ⟨h1, h2⟩
  refine Triple.bind (hO.majorIsProof h2) fun p _ => ?_
  split
  · exact Triple.pure ⟨h1, h2⟩
  refine Triple.bind (hwh me h2) fun m0 ⟨h3, h4⟩ => ?_
  obtain ⟨h5, h6⟩ := litToCtor_sound m.M h4
  split
  · exact Triple.mono (majorToCtorS_sound m hO h6 hwc hwh) fun r ⟨h7, h8⟩ =>
      ⟨((h1.trans h3).trans h5).trans h7, h8⟩
  · exact Triple.mono (majorToCtorS_sound m hO h4 hwc hwh) fun r ⟨h7, h8⟩ =>
      ⟨(h1.trans h3).trans h7, h8⟩

/-! ## One step of `whnf_core` -/

/-- The step of an application value, by its head (`appStep`), stateful. -/
def appStepS (O : OracleS σ) (env : Env) (tk : M σ Unit) (rc : Expr → Frame → M σ Unit)
    (ap : Val → List Val → M σ Val)
    (wc wh : Val → M σ Val) (h : Val) (args : List Val) : M σ (Option Val) :=
  match h with
  | .lam ty b inst slots => do
    let r ← ap (.lam ty b inst slots) args
    pure (some r)
  | .thunk e inst slots => do
    let r ← ap (.thunk e inst slots) args
    pure (some r)
  | .const c us => do
    let o ← iotaFireS O env tk rc wc (prepareMajorS O env wc wh c) c us args
    match o with
    | none => pure none
    | some (r, rest) => do
      let r' ← ap r rest
      pure (some r')
  | .proj s i subj => do
    let hp ← wc (.proj s i subj)
    if hp = .proj s i subj then pure none
    else do
      let r ← ap hp args
      pure (some r)
  | _ => pure none

/-- **`core_step`** (`coreStep`), stateful: `none` is "stuck". -/
def coreStepS (O : OracleS σ) (env : Env) (tk : M σ Unit) (rc : Expr → Frame → M σ Unit)
    (ap : Val → List Val → M σ Val)
    (wc wh : Val → M σ Val) (v : Val) : M σ (Option Val) :=
  match v with
  | .thunk (.letE _ x b) inst slots =>
    match zetaStep x b ⟨inst, slots⟩ with
    | none => M.fail
    | some z => pure (some z)
  | .thunk e inst slots =>
    match evalHeadArgs e ⟨inst, slots⟩ with
    | some (h, args) => do
      let r ← ap h args
      pure (some r)
    | none => M.fail
  | .proj s i subj => do
    let c ← wc subj
    pure (projRed env s i c)
  | .app h args => appStepS O env tk rc ap wc wh h args
  | _ => pure none

theorem appStepS_sound {O : OracleS σ} {env : Env} (m : EnvModel V env) {I : σ → Prop}
    (hO : O.Sound m d I) {tk : M σ Unit} (htk : Triple I tk fun _ => True)
    {rc : Expr → Frame → M σ Unit} (hrc : RecFnS env I rc)
    {ap : Val → List Val → M σ Val} {wc wh : Val → M σ Val}
    (hap : AppFnS m d I ap) (hwc : RedFnS m d I wc) (hwh : RedFnS m d I wh) {h : Val}
    {args : List Val} (hh : h.GoodAt env d) (hargs : Goods env d args) :
    Triple I (appStepS O env tk rc ap wc wh h args) fun o => ∀ nx, o = some nx →
      RedAt m.M d (Expr.mkAppN h.rb (rbs args)) nx.rb ∧ nx.GoodAt env d := by
  have viaAp : ∀ (f : Val) (as : List Val) (e : Expr), f.GoodAt env d → Goods env d as →
      RedAt m.M d e (Expr.mkAppN f.rb (rbs as)) →
      Triple I (do let r ← ap f as; pure (some r) : M σ (Option Val)) fun o => ∀ nx, o = some nx →
        RedAt m.M d e nx.rb ∧ nx.GoodAt env d := by
    intro f as e hf has he
    refine Triple.bind (hap f as hf has) fun r ⟨h1, h2⟩ => ?_
    refine Triple.pure fun nx hnx => ?_
    obtain rfl := Option.some.inj hnx
    exact ⟨he.trans h1, h2⟩
  unfold appStepS
  split
  · exact viaAp _ _ _ hh hargs fun _ => Red.refl_sound
  · exact viaAp _ _ _ hh hargs fun _ => Red.refl_sound
  · rename_i c us
    refine Triple.bind (iotaFireS_sound m hO htk hrc hargs hwc (prepareMajorS_sound m hO hwc hwh c))
      fun o ho => ?_
    split
    · exact Triple.pure fun _ h => nomatch h
    · rename_i r rest
      obtain ⟨h1, h2, h3⟩ := ho r rest rfl
      exact viaAp r rest _ h2 h3 h1
  · rename_i s i subj
    refine Triple.bind (hwc _ hh) fun hp ⟨h1, h2⟩ => ?_
    split
    · exact Triple.pure fun _ h => nomatch h
    · exact viaAp hp args _ h2 hargs (h1.spine _)
  · exact Triple.pure fun _ h => nomatch h

theorem coreStepS_sound {O : OracleS σ} {env : Env} (m : EnvModel V env)
    (hin : ∀ φ, RulesInputs m φ) {I : σ → Prop} (hO : O.Sound m d I)
    {tk : M σ Unit} (htk : Triple I tk fun _ => True)
    {rc : Expr → Frame → M σ Unit} (hrc : RecFnS env I rc)
    {ap : Val → List Val → M σ Val} {wc wh : Val → M σ Val} (hap : AppFnS m d I ap)
    (hwc : RedFnS m d I wc) (hwh : RedFnS m d I wh) {v : Val} (hv : v.GoodAt env d) :
    Triple I (coreStepS O env tk rc ap wc wh v) fun o => ∀ nx, o = some nx →
      RedAt m.M d v.rb nx.rb ∧ nx.GoodAt env d := by
  unfold coreStepS
  split
  · -- ζ
    rename_i ty x b inst slots
    split
    · exact Triple.fail
    rename_i z hz
    refine Triple.pure fun nx hnx => ?_
    obtain rfl := Option.some.inj hnx
    have hwf := hv.wf
    have hres := hv.res
    rw [Val.WF] at hwf
    rw [Val.Res] at hres
    have hbl := hv.below
    rw [Val.Below] at hbl
    obtain ⟨h1, h2, h3⟩ := zetaStep_sound m.M (ty := ty) ⟨hwf.2, hwf.1⟩ hz
    exact ⟨by rw [Val.rb]; exact h1.cond.at d,
      ⟨h2, h3, zetaStep_res (ty := ty) hres.1 hres.2 hz⟩, zetaStep_below (fr := ⟨inst, slots⟩)
        (by have := hbl.1; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at this; exact this.1.2)
        (by have := hbl.1; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at this; exact this.2)
        hbl.2 hz⟩
  · -- a thunk over an application
    rename_i e inst slots _
    have hwf := hv.wf
    have hres := hv.res
    rw [Val.WF] at hwf
    rw [Val.Res] at hres
    split
    · rename_i hd args hha
      obtain ⟨h1, h2, h3⟩ := evalHeadArgs_rb e ⟨inst, slots⟩ hd args ⟨hwf.2, hwf.1⟩ hha
      obtain ⟨h4, h5⟩ := evalHeadArgs_res e ⟨inst, slots⟩ hd args hres.1 hres.2 hha
      have hbl := hv.below
      rw [Val.Below] at hbl
      obtain ⟨h8, h9⟩ := evalHeadArgs_below e ⟨inst, slots⟩ hd args hbl.1 hbl.2 hha
      have hargs : Goods env d args := Goods.of h3.1 h3.2 h5 h9
      refine Triple.bind (hap hd args ⟨⟨h2.1, h2.2, h4⟩, h8⟩ hargs) fun r ⟨h6, h7⟩ => ?_
      refine Triple.pure fun nx hnx => ?_
      obtain rfl := Option.some.inj hnx
      refine ⟨?_, h7⟩
      rw [Val.rb, show clos e inst (rbs slots) = (Frame.mk inst slots).rb e from rfl, ← h1]
      exact h6
    · exact Triple.fail
  · -- a projection
    rename_i s i subj
    refine Triple.bind (hwc subj (proj_good_inv hv)) fun c ⟨h1, h2⟩ => ?_
    refine Triple.pure fun nx hnx => ?_
    obtain ⟨h3, h4⟩ := projRed_sound m hin h2 hnx
    exact ⟨RedAt.trans (by rw [Val.rb]; exact h1.proj s i) h3, h4⟩
  · rename_i h args
    obtain ⟨hh, hargs⟩ := app_good_inv hv
    rw [Val.rb]
    exact appStepS_sound m hO htk hrc hap hwc hwh hh hargs
  · exact Triple.pure fun _ h => nomatch h

end NM

#print axioms NM.prepareMajorS_sound
#print axioms NM.coreStepS_sound
