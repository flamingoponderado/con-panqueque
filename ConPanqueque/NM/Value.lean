import ConPanqueque.NM.Subst
import ConLeche.Verify.InferLemmas

/-!
# NM/Value: the values of the environment machine (layer L1) and their ghost readback

Terms ("nodes") are con-leche's own `Expr`, free of `fvar`s; a node's derived data (free-index
mask, range, level-parameter flag) are functions of the term (`NM/Mask.lean`).  Values are an
inductive type; hash-consing, ids, the argument pool and every table keyed by an id belong to
the flat layer L2, where an id denotes a value of this type INJECTIVELY (identity of ids is
structural equality here).

The readback `Val.rb` is ghost: the machine never computes it.  A value's denotation in
con-leche's model is `eval M φ σ ρ₀ v.rb`.
-/

namespace NM
open ConLeche

/-- A universe instance: the level parameters `ps` read at `us`.  The identity instance is
`⟨[], []⟩`. -/
structure Inst where
  ps : List Name
  us : List Level
  deriving DecidableEq

/-- The identity instance. -/
def Inst.id : Inst := ⟨[], []⟩

/-- The instance of a definition's parameters at a constant's levels (`inst_mk`): the identity
when there is no parameter. -/
def Inst.mk' (ps : List Name) (us : List Level) : Inst :=
  match ps with
  | [] => Inst.id
  | _ :: _ => ⟨ps, us⟩

/-- **Values.**  An environment is a list of values by de Bruijn index (`env[0]` is the
innermost binding); a slot the closure's node does not use holds `dummy` (the prototype's value
id `0`), and trailing `dummy` slots are dropped, so an environment is canonical for its node.

* `var l T`: the variable NAMED by its level `l` and its type value `T`.
* `lam`/`pi`: the closure of the node `.lam ty body` / `.forallE ty body`.
* `app h args`: an N-ary neutral application; `args` is not empty and `h` is not an `app`, a
  `lam` or a `thunk` (`Val.Canon`).
* `thunk e`: the unevaluated node `e`, an application or a `let`. -/
inductive Val where
  | dummy
  | sort (u : Level)
  | lit (l : Literal)
  | const (c : Name) (us : List Level)
  | var (lvl : Nat) (ty : Val)
  | lam (ty body : Expr) (inst : Inst) (env : List Val)
  | pi (ty body : Expr) (inst : Inst) (env : List Val)
  | app (head : Val) (args : List Val)
  | proj (s : Name) (i : Nat) (subj : Val)
  | thunk (e : Expr) (inst : Inst) (env : List Val)

instance : Inhabited Val := ⟨.dummy⟩

/-- A frame: a universe instance and an environment. -/
structure Frame where
  inst : Inst
  slots : List Val

/-- The root frame of an instance. -/
def Frame.root (i : Inst) : Frame := ⟨i, []⟩

namespace Val

def isDummy : Val → Bool
  | .dummy => true
  | _ => false

/-- A closure whose application fires β, or an unevaluated node. -/
def isLamOrThunk : Val → Bool
  | .lam .. | .thunk .. => true
  | _ => false

theorem ne_dummy_of_isDummy {v : Val} (h : v.isDummy = false) : v ≠ .dummy := by
  rintro rfl; exact nomatch h

end Val

/-- **The readback of a closure**: node `e`, universe instance `i`, environment readbacks
`vs`.  (`Machine.rbClosure` of `NM/Sem.lean`.) -/
def clos (e : Expr) (i : Inst) (vs : List Expr) : Expr :=
  (e.instantiateLevelParams i.ps i.us).instantiateList vs 0

mutual
/-- **The ghost readback.** -/
def Val.rb : Val → Expr
  | .dummy => .sort .zero
  | .sort u => .sort u
  | .lit l => .lit l
  | .const c us => .const c us
  | .var l ty => .fvar l ty.rb
  | .lam ty body i env => clos (.lam ty body) i (rbs env)
  | .pi ty body i env => clos (.forallE ty body) i (rbs env)
  | .app h args => Expr.mkAppN h.rb (rbs args)
  | .proj s i v => .proj s i v.rb
  | .thunk e i env => clos e i (rbs env)
/-- The readbacks of a list of values. -/
def rbs : List Val → List Expr
  | [] => []
  | v :: vs => v.rb :: rbs vs
end

theorem rbs_eq_map : ∀ vs : List Val, rbs vs = vs.map Val.rb
  | [] => rfl
  | v :: vs => by rw [rbs, rbs_eq_map vs]; rfl

@[simp] theorem rbs_length (vs : List Val) : (rbs vs).length = vs.length := by
  rw [rbs_eq_map, List.length_map]

theorem rbs_append (vs ws : List Val) : rbs (vs ++ ws) = rbs vs ++ rbs ws := by
  simp only [rbs_eq_map, List.map_append]

theorem rbs_reverse (vs : List Val) : rbs vs.reverse = (rbs vs).reverse := by
  simp only [rbs_eq_map, List.map_reverse]

theorem rbs_getElem? (vs : List Val) (i : Nat) : (rbs vs)[i]? = vs[i]?.map Val.rb := by
  rw [rbs_eq_map, List.getElem?_map]

/-- The frame's readback of a node. -/
def Frame.rb (fr : Frame) (e : Expr) : Expr := clos e fr.inst (rbs fr.slots)

/-- **The environment covers the node**: every loose index of `e` has a slot holding a value
(not `dummy`). -/
def Covers (e : Expr) (env : List Val) : Prop :=
  ∀ i, e.hasLooseBVar i = true → ∃ v, env[i]? = some v ∧ v.isDummy = false

mutual
/-- **Well-formed values**: every closure's environment covers its node, and `dummy` occurs
only as an environment slot, hereditarily. -/
def Val.WF : Val → Prop
  | .dummy => True
  | .sort _ => True
  | .lit _ => True
  | .const _ _ => True
  | .var _ ty => ty.WF ∧ ty.isDummy = false
  | .lam ty body _ env => Covers (.lam ty body) env ∧ WFs env
  | .pi ty body _ env => Covers (.forallE ty body) env ∧ WFs env
  | .app h args => (h.WF ∧ WFs args) ∧ h.isDummy = false ∧ ∀ x ∈ args, x.isDummy = false
  | .proj _ _ v => v.WF ∧ v.isDummy = false
  | .thunk e _ env => Covers e env ∧ WFs env
/-- All of a list are well formed. -/
def WFs : List Val → Prop
  | [] => True
  | v :: vs => v.WF ∧ WFs vs
end

theorem WFs_iff : ∀ {vs : List Val}, WFs vs ↔ ∀ v ∈ vs, v.WF
  | [] => by simp [WFs]
  | v :: vs => by simp [WFs, WFs_iff (vs := vs)]

theorem WFs.append {vs ws : List Val} (h1 : WFs vs) (h2 : WFs ws) : WFs (vs ++ ws) := by
  rw [WFs_iff] at *
  intro v hv
  rcases List.mem_append.mp hv with h | h
  · exact h1 v h
  · exact h2 v h

/-- A well-formed frame for a node. -/
structure Frame.WF (fr : Frame) (e : Expr) : Prop where
  slots : WFs fr.slots
  covers : Covers e fr.slots

theorem Covers.mono {e e' : Expr} {env : List Val}
    (hsub : ∀ i, e'.hasLooseBVar i = true → e.hasLooseBVar i = true) (h : Covers e env) :
    Covers e' env := fun i hi => h i (hsub i hi)

theorem Covers.app {f a : Expr} {env : List Val} (h : Covers (.app f a) env) :
    Covers f env ∧ Covers a env :=
  ⟨h.mono fun i hi => by simp [Expr.hasLooseBVar, hi], h.mono fun i hi => by simp [Expr.hasLooseBVar, hi]⟩

theorem Covers.proj {s : Name} {j : Nat} {e : Expr} {env : List Val} (h : Covers (.proj s j e) env) :
    Covers e env := h.mono fun i hi => by simpa [Expr.hasLooseBVar] using hi

theorem Covers.letVal {ty v b : Expr} {env : List Val} (h : Covers (.letE ty v b) env) :
    Covers v env := h.mono fun i hi => by simp [Expr.hasLooseBVar, hi]

theorem Covers.of_closed {e : Expr} (h : e.looseBVarsBounded 0 = true) (env : List Val) :
    Covers e env := fun i hi => by
  rw [Expr.hasLooseBVar_eq_false_of_bounded e h (Nat.zero_le i)] at hi; exact nomatch hi

/-- Under a binder: the environment extended by a value covers the body. -/
theorem Covers.cons {e b : Expr} {env : List Val} {v : Val}
    (hsub : ∀ i, b.hasLooseBVar (i + 1) = true → e.hasLooseBVar i = true)
    (h : Covers e env) (hv : v.isDummy = false) : Covers b (v :: env) := by
  intro i hi
  cases i with
  | zero => exact ⟨v, rfl, hv⟩
  | succ i => simpa using h i (hsub i hi)

theorem Covers.letBody {ty v b : Expr} {env : List Val} {x : Val} (h : Covers (.letE ty v b) env)
    (hx : x.isDummy = false) : Covers b (x :: env) :=
  Covers.cons (fun i hi => by simp [Expr.hasLooseBVar, hi]) h hx

/-- Under `k` binders of a λ-telescope: the environment extended by `k` values (innermost
first) covers the body. -/
theorem Covers.stripLams {e b : Expr} {bs : List Expr} {env xs : List Val}
    (hs : e.stripLams xs.length = some (bs, b)) (h : Covers e env)
    (hxs : ∀ x ∈ xs, x.isDummy = false) : Covers b (xs ++ env) := by
  intro i hi
  by_cases hik : i < xs.length
  · refine ⟨xs[i], by rw [List.getElem?_append_left hik, List.getElem?_eq_getElem hik], hxs _ (List.getElem_mem hik)⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + xs.length := ⟨i - xs.length, by omega⟩
    obtain ⟨v, hv, hd⟩ := h j (hasLooseBVar_of_stripLams _ e j hs hi)
    exact ⟨v, by rw [List.getElem?_append_right (by omega)]; simpa using hv, hd⟩

/-- The loose indices of a node are those of its level instance. -/
theorem coversE_of_covers {e : Expr} {env : List Val} (i : Inst) (h : Covers e env)
    (hc : ∀ x ∈ rbs env, x.looseBVarsBounded 0 = true) :
    CoversE (e.instantiateLevelParams i.ps i.us) 0 (rbs env) := by
  intro j hj
  rw [Nat.zero_add, Expr.hasLooseBVar_instantiateLevelParams] at hj
  obtain ⟨v, hv, -⟩ := h j hj
  have hg : (rbs env)[j]? = some v.rb := by rw [rbs_getElem?, hv]; rfl
  exact ⟨v.rb, hg, hc _ (List.mem_of_getElem? hg)⟩

theorem clos_closed {e : Expr} {env : List Val} {i : Inst} (h : Covers e env)
    (hc : ∀ x ∈ rbs env, x.looseBVarsBounded 0 = true) :
    (clos e i (rbs env)).looseBVarsBounded 0 = true :=
  instantiateList_closed _ 0 _ (coversE_of_covers i h hc)

theorem mkAppN_closed : ∀ {args : List Expr} {f : Expr}, f.looseBVarsBounded 0 = true →
    (∀ x ∈ args, x.looseBVarsBounded 0 = true) → (Expr.mkAppN f args).looseBVarsBounded 0 = true
  | [], _, hf, _ => hf
  | a :: as, f, hf, ha => by
    rw [Expr.mkAppN]
    refine mkAppN_closed ?_ fun x hx => ha x (List.mem_cons_of_mem _ hx)
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨hf, ha a List.mem_cons_self⟩

mutual
/-- **A well-formed value reads back as a closed term.** -/
theorem Val.rb_closed : ∀ (v : Val), v.WF → v.rb.looseBVarsBounded 0 = true
  | .dummy, _ => rfl
  | .sort _, _ => rfl
  | .lit _, _ => rfl
  | .const _ _, _ => rfl
  | .var _ _, _ => rfl
  | .lam ty body i env, h => by
    rw [Val.WF] at h
    rw [Val.rb]
    exact clos_closed h.1 (rbs_closed env h.2)
  | .pi ty body i env, h => by
    rw [Val.WF] at h
    rw [Val.rb]
    exact clos_closed h.1 (rbs_closed env h.2)
  | .app hd args, h => by
    rw [Val.WF] at h
    rw [Val.rb]
    exact mkAppN_closed (Val.rb_closed hd h.1.1) (rbs_closed args h.1.2)
  | .proj _ _ v, h => by
    rw [Val.WF] at h
    rw [Val.rb, Expr.looseBVarsBounded]
    exact Val.rb_closed v h.1
  | .thunk e i env, h => by
    rw [Val.WF] at h
    rw [Val.rb]
    exact clos_closed h.1 (rbs_closed env h.2)
theorem rbs_closed : ∀ (vs : List Val), WFs vs → ∀ x ∈ rbs vs, x.looseBVarsBounded 0 = true
  | [], _ => fun _ hx => nomatch hx
  | v :: vs, h => by
    rw [WFs] at h
    intro x hx
    rw [rbs] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Val.rb_closed v h.1
    · exact rbs_closed vs h.2 x hx
end

end NM
