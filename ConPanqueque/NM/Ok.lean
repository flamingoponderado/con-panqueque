import ConPanqueque.NM.Res
import ConPanqueque.NM.Canon
import ConLeche.Model.Copies

/-!
# NM/Ok: the side conditions of a value, and `MachineSound`'s `eval` fields for the machine

`Val.Good env v` is the `Machine.Ok` of the concrete machine: well formed, not `dummy`,
resolving in `env`.  `evalRel_sound` and `evalTop_sound` are the fields `MachineSound.eval` and
`MachineSound.evalTop` of `NM/Sem.lean` for `eval`.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules

universe w
variable {V : Type w} [SetTheory V]

/-- **The side conditions of a value.** -/
structure Val.Good (env : Env) (v : Val) : Prop where
  wf : v.WF
  nd : v.isDummy = false
  res : v.Res env

theorem Val.Good.supp {env : Env} {v : Val} (h : v.Good env) : Supp env v.rb := h.res.supp

/-- The relation `Machine.Eval` of the concrete machine: the node resolves and is covered by
the environment, and `eval` returned the value. -/
def EvalRel (env : Env) (e : Expr) (ps : List Name) (us : List Level) (vs : List Val) (v : Val) :
    Prop :=
  Covers e vs ∧ e.constsResolve env = true ∧ eval e ⟨⟨ps, us⟩, vs⟩ = some v

/-- **`MachineSound.eval`.** -/
theorem evalRel_sound {env : Env} (M : Name → List Nat → V) {e : Expr} {ps : List Name}
    {us : List Level} {vs : List Val} {v : Val} (hvs : ∀ x ∈ vs, x.Good env)
    (h : EvalRel env e ps us vs v) :
    RedRow M ((e.instantiateLevelParams ps us).instantiateList (vs.map Val.rb) 0) v.rb ∧
      v.Good env := by
  obtain ⟨hc, hr, he⟩ := h
  have hwf : (Frame.mk ⟨ps, us⟩ vs).WF e := ⟨WFs_iff.mpr fun x hx => (hvs x hx).wf, hc⟩
  obtain ⟨h1, h2, h3⟩ := eval_rb hwf he
  refine ⟨?_, h2, h3, eval_res hr (Ress_iff.mpr fun x hx => (hvs x hx).res) he⟩
  rw [← rbs_eq_map]
  exact eval_sound M hwf he

/-- **`MachineSound.evalTop`**: a closed, resolving declaration term under the root frame of
the identity instance. -/
theorem evalTop_sound {env : Env} (M : Name → List Nat → V) {e : Expr} {v : Val}
    (hcl : e.looseBVarsBounded 0 = true) (hr : e.constsResolve env = true)
    (h : eval e (Frame.root Inst.id) = some v) : RedRow M e v.rb ∧ v.Good env := by
  have hwf : (Frame.root Inst.id).WF e := ⟨trivial, Covers.of_closed hcl _⟩
  obtain ⟨h1, h2, h3⟩ := eval_rb hwf h
  refine ⟨?_, h2, h3, eval_res (fr := Frame.root Inst.id) hr trivial h⟩
  have hrb : (Frame.root Inst.id).rb e = e := by
    show clos e Inst.id (rbs []) = e
    rw [clos, rbs, Expr.instantiateList_nil]
    exact Expr.instantiateLevelParams_nil e
  have := eval_sound M hwf h
  rwa [hrb] at this

end NM

#print axioms NM.evalRel_sound
#print axioms NM.evalTop_sound
