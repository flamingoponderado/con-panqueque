import ConPanqueque.NM.InferKit
import ConPanqueque.NM.Rescue
import ConLeche.Semantics.EvalClose
import ConLeche.Verify.Abstract
import ConLeche.Verify.Leaves

/-!
# NM/SubstV: substitution of a value for a variable in a value (PROOF-ARCH §8.1 variant A, §17)

`substV l a v` replaces every occurrence of the variable of LEVEL `l` in `v` by the value
`a`: in spine heads and arguments, projection subjects and the slots of every closure and
thunk.  It is PURE: no forcing, no β, no weak-head reduction.  An application whose
substituted head is a λ-closure or a thunk is built unreduced (`mkApp`; a "raw spine"), and is
reduced only when it is at a head (`coreStep`'s `app` case).  The annotation of a variable of
another level is not entered (in a value in scope at `l + 1` it is in scope below `l`).

* `Val.subst_good`: `(substV l a v).rb = substF l a.rb v.rb`, SYNTACTICALLY, where
  `substF l a T = (T.abstract1 l).instantiate1 a` (con-leche's close-then-instantiate), and
  the side conditions move from depth `l + 1` to the depth of `a`.
* `Infer.app_lam_subst`, `SameSem.app_lam_subst`: the typing rule the machine runs at an
  applied λ.  The body of the λ is typed ONCE, under the variable of level `l`; the type of
  the application to a checked argument `a` is the body's type with `a` substituted.  On the
  model side this is `eval_abstract1F`/`WD_abstract1F` (closing a binder at any annotations),
  `eval_inst0` and `FvarsOk.open` at the argument's value.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules

/-! ## Terms -/

/-- Every leaf `fvar l _` replaced by `a` (annotations are not entered). -/
def replF (l : Nat) (a : Expr) : Expr → Expr
  | .bvar i => .bvar i
  | .fvar idx ty => if idx = l then a else .fvar idx ty
  | .sort u => .sort u
  | .const n us => .const n us
  | .app f x => .app (replF l a f) (replF l a x)
  | .lam ty b => .lam (replF l a ty) (replF l a b)
  | .forallE ty b => .forallE (replF l a ty) (replF l a b)
  | .letE ty v b => .letE (replF l a ty) (replF l a v) (replF l a b)
  | .lit x => .lit x
  | .proj s i e => .proj s i (replF l a e)

/-- **`T[l := a]`** in con-leche's terms: close the variable of level `l`, instantiate. -/
def substF (l : Nat) (a T : Expr) : Expr := (T.abstract1 l).instantiate1 a

theorem replF_eq (l : Nat) (a : Expr) : ∀ (e : Expr) (k : Nat), e.looseBVarsBounded k = true →
    replF l a e = (e.abstract1 l k).instantiate1 a k := by
  intro e
  induction e with
  | bvar i =>
    intro k hb
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hb
    simp [replF, Expr.abstract1, show ¬ i = k by omega, show ¬ i > k by omega]
  | fvar idx ty =>
    intro k _
    by_cases h : idx = l <;> simp [replF, Expr.abstract1, h]
  | sort _ => intro k _; simp [replF, Expr.abstract1]
  | const _ _ => intro k _; simp [replF, Expr.abstract1, Expr.instantiate1]
  | lit _ => intro k _; simp [replF, Expr.abstract1, Expr.instantiate1]
  | app f x ihf ihx =>
    intro k hb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp [replF, Expr.abstract1, Expr.instantiate1, ← ihf k hb.1, ← ihx k hb.2]
  | lam ty b iht ihb =>
    intro k hb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp [replF, Expr.abstract1, Expr.instantiate1, ← iht k hb.1, ← ihb (k + 1) hb.2]
  | forallE ty b iht ihb =>
    intro k hb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp [replF, Expr.abstract1, Expr.instantiate1, ← iht k hb.1, ← ihb (k + 1) hb.2]
  | letE ty v b iht ihv ihb =>
    intro k hb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp [replF, Expr.abstract1, Expr.instantiate1, ← iht k hb.1.1, ← ihv k hb.1.2,
      ← ihb (k + 1) hb.2]
  | proj _ _ e ih =>
    intro k hb
    simp only [Expr.looseBVarsBounded] at hb
    simp [replF, Expr.abstract1, Expr.instantiate1, ← ih k hb]

theorem replF_substF {l : Nat} {a e : Expr} (h : e.looseBVarsBounded 0 = true) :
    replF l a e = substF l a e := replF_eq l a e 0 h

theorem replF_bounded {l : Nat} {a : Expr} (ha : a.looseBVarsBounded 0 = true) :
    ∀ (e : Expr) (k : Nat), e.looseBVarsBounded k = true →
      (replF l a e).looseBVarsBounded k = true := by
  intro e
  induction e with
  | fvar idx ty =>
    intro k _
    by_cases h : idx = l
    · simp only [replF, h, ↓reduceIte]
      exact Expr.looseBVarsBounded_mono (Nat.zero_le k) ha
    · simp [replF, h, Expr.looseBVarsBounded]
  | bvar _ => intro k hb; simpa [replF] using hb
  | sort _ => intro k _; simp [replF, Expr.looseBVarsBounded]
  | const _ _ => intro k _; simp [replF, Expr.looseBVarsBounded]
  | lit _ => intro k _; simp [replF, Expr.looseBVarsBounded]
  | app f x ihf ihx =>
    intro k hb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true, replF] at hb ⊢
    exact ⟨ihf k hb.1, ihx k hb.2⟩
  | lam ty b iht ihb =>
    intro k hb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true, replF] at hb ⊢
    exact ⟨iht k hb.1, ihb (k + 1) hb.2⟩
  | forallE ty b iht ihb =>
    intro k hb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true, replF] at hb ⊢
    exact ⟨iht k hb.1, ihb (k + 1) hb.2⟩
  | letE ty v b iht ihv ihb =>
    intro k hb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true, replF] at hb ⊢
    exact ⟨⟨iht k hb.1.1, ihv k hb.1.2⟩, ihb (k + 1) hb.2⟩
  | proj _ _ e ih =>
    intro k hb
    simp only [Expr.looseBVarsBounded, replF] at hb ⊢
    exact ih k hb

theorem replF_mkAppN (l : Nat) (a : Expr) : ∀ (xs : List Expr) (f : Expr),
    replF l a (Expr.mkAppN f xs) = Expr.mkAppN (replF l a f) (xs.map (replF l a))
  | [], _ => rfl
  | x :: xs, f => by
    rw [Expr.mkAppN, replF_mkAppN l a xs, List.map_cons, Expr.mkAppN]; rfl

/-- **Substitution commutes with the instantiation of a node without free variables**: it
goes into the environment. -/
theorem replF_instantiateList {l : Nat} {a : Expr} (ha : a.looseBVarsBounded 0 = true)
    {vs : List Expr} (hvs : ∀ x ∈ vs, x.looseBVarsBounded 0 = true) :
    ∀ (e : Expr) (k : Nat), e.hasFvar = false →
      replF l a (e.instantiateList vs k) = e.instantiateList (vs.map (replF l a)) k := by
  intro e
  induction e with
  | bvar j =>
    intro k _
    by_cases hjk : j < k
    · simp [Expr.instantiateList, hjk, replF]
    · by_cases hlt : j - k < vs.length
      · have h1 : vs[j - k]? = some vs[j - k] := List.getElem?_eq_getElem hlt
        have h2 : (vs.map (replF l a))[j - k]? = some (replF l a vs[j - k]) := by
          rw [List.getElem?_map, h1]; rfl
        have hc := hvs _ (List.getElem_mem hlt)
        rw [instantiateList_bvar_of_get (by omega) h1 hc,
          instantiateList_bvar_of_get (by omega) h2 (replF_bounded ha _ 0 hc)]
      · rw [Expr.instantiateList, Expr.instantiateList]
        simp [hjk, hlt, replF]
  | fvar _ _ => intro k h; simp [Expr.hasFvar] at h
  | sort _ => intro k _; simp [Expr.instantiateList, replF]
  | const _ _ => intro k _; simp [Expr.instantiateList, replF]
  | lit _ => intro k _; simp [Expr.instantiateList, replF]
  | app f x ihf ihx =>
    intro k h
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiateList, replF, ihf k h.1, ihx k h.2]
  | lam ty b iht ihb =>
    intro k h
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiateList, replF, iht k h.1, ihb (k + 1) h.2]
  | forallE ty b iht ihb =>
    intro k h
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiateList, replF, iht k h.1, ihb (k + 1) h.2]
  | letE ty v b iht ihv ihb =>
    intro k h
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiateList, replF, iht k h.1.1, ihv k h.1.2, ihb (k + 1) h.2]
  | proj _ _ e ih =>
    intro k h
    simp only [Expr.hasFvar] at h
    simp only [Expr.instantiateList, replF, ih k h]

/-- The readback of a closure under substitution: the node is untouched. -/
theorem replF_clos {l : Nat} {a : Expr} (ha : a.looseBVarsBounded 0 = true) {e : Expr}
    (i : Inst) {vs : List Expr} (hF : e.hasFvar = false)
    (hvs : ∀ x ∈ vs, x.looseBVarsBounded 0 = true) :
    replF l a (clos e i vs) = clos e i (vs.map (replF l a)) := by
  rw [clos, clos]
  exact replF_instantiateList ha hvs _ 0 (by rw [Expr.hasFvar_instantiateLevelParams]; exact hF)

/-! ## Values -/

mutual
/-- **`subst`**: the variable of level `l` replaced by `a`, everywhere, without reduction. -/
def substV (l : Nat) (a : Val) : Val → Val
  | .dummy => .dummy
  | .sort u => .sort u
  | .lit x => .lit x
  | .const c us => .const c us
  | .var l' ty => if l' = l then a else .var l' ty
  | .lam ty b i env => .lam ty b i (substs l a env)
  | .pi ty b i env => .pi ty b i (substs l a env)
  | .app h args => mkApp (substV l a h) (substs l a args)
  | .proj s i v => .proj s i (substV l a v)
  | .thunk e i env => .thunk e i (substs l a env)
/-- `subst` on a list. -/
def substs (l : Nat) (a : Val) : List Val → List Val
  | [] => []
  | v :: vs => substV l a v :: substs l a vs
end

theorem substs_eq_map (l : Nat) (a : Val) : ∀ vs : List Val, substs l a vs = vs.map (substV l a)
  | [] => rfl
  | v :: vs => by rw [substs, substs_eq_map l a vs]; rfl

/-- What substitution keeps, of a value in scope at `l + 1` and an argument at `d ≥ l`. -/
structure SubstOk (env : Env) (l d : Nat) (a v : Val) : Prop where
  rb : (substV l a v).rb = replF l a.rb v.rb
  wf : (substV l a v).WF
  nd : v.isDummy = false → (substV l a v).isDummy = false
  res : (substV l a v).Res env
  below : (substV l a v).Below d

/-- The same for a list. -/
structure SubstOks (env : Env) (l d : Nat) (a : Val) (vs : List Val) : Prop where
  rb : rbs (substs l a vs) = (rbs vs).map (replF l a.rb)
  wf : WFs (substs l a vs)
  nd : ∀ x ∈ vs, x.isDummy = false → (substV l a x).isDummy = false
  res : Ress env (substs l a vs)
  below : Belows d (substs l a vs)

theorem SubstOk.of_eq {env : Env} {l d : Nat} {a v r : Val} (e : substV l a v = r)
    (rb : r.rb = replF l a.rb v.rb) (wf : r.WF) (nd : v.isDummy = false → r.isDummy = false)
    (res : r.Res env) (below : r.Below d) : SubstOk env l d a v := by
  subst e; exact ⟨rb, wf, nd, res, below⟩

theorem Covers.substs {l : Nat} {a : Val} {e : Expr} {vs : List Val} (h : Covers e vs)
    (hnd : ∀ x ∈ vs, x.isDummy = false → (substV l a x).isDummy = false) :
    Covers e (substs l a vs) := by
  intro i hi
  obtain ⟨v, hv, hd⟩ := h i hi
  exact ⟨substV l a v, by rw [substs_eq_map, List.getElem?_map, hv]; rfl,
    hnd v (List.mem_of_getElem? hv) hd⟩

section
variable {env : Env} {l d : Nat} {a : Val}

mutual
theorem Val.substOk (hld : l ≤ d) (ha : a.GoodAt env d) : ∀ (v : Val), v.WF → v.Res env →
    v.Below (l + 1) → SubstOk env l d a v
  | .dummy, _, _, _ =>
    SubstOk.of_eq (r := .dummy) (by rw [substV]) rfl trivial (fun h => h) trivial trivial
  | .sort u, _, _, _ =>
    SubstOk.of_eq (r := .sort u) (by rw [substV]) rfl trivial (fun h => h) trivial trivial
  | .lit x, _, hr, _ =>
    SubstOk.of_eq (r := .lit x) (by rw [substV]) rfl trivial (fun h => h) hr trivial
  | .const c us, _, hr, _ =>
    SubstOk.of_eq (r := .const c us) (by rw [substV]) rfl trivial (fun h => h) hr trivial
  | .var l' ty, hw, hr, hb => by
    by_cases h : l' = l
    · have e : substV l a (Val.var l' ty) = a := by simp [substV, h]
      exact SubstOk.of_eq e (by simp [Val.rb, replF, h]) ha.wf (fun _ => ha.nd) ha.res ha.below
    · have e : substV l a (Val.var l' ty) = .var l' ty := by simp [substV, h]
      rw [Val.Below] at hb
      refine SubstOk.of_eq e (by simp [Val.rb, replF, h]) hw (fun h => h) hr ?_
      rw [Val.Below]
      exact ⟨by omega, hb.2⟩
  | .lam ty b i slots, hw, hr, hb => by
    rw [Val.WF] at hw
    rw [Val.Res] at hr
    rw [Val.Below] at hb
    have ih := substsOk hld ha slots hw.2 hr.2 hb.2
    refine SubstOk.of_eq (by rw [substV]) ?_ ?_ (fun _ => rfl) ?_ ?_
    · rw [Val.rb, Val.rb, ih.rb]
      exact (replF_clos (Val.rb_closed a ha.wf) i hb.1 (rbs_closed slots hw.2)).symm
    · rw [Val.WF]; exact ⟨hw.1.substs ih.nd, ih.wf⟩
    · rw [Val.Res]; exact ⟨hr.1, ih.res⟩
    · rw [Val.Below]; exact ⟨hb.1, ih.below⟩
  | .pi ty b i slots, hw, hr, hb => by
    rw [Val.WF] at hw
    rw [Val.Res] at hr
    rw [Val.Below] at hb
    have ih := substsOk hld ha slots hw.2 hr.2 hb.2
    refine SubstOk.of_eq (by rw [substV]) ?_ ?_ (fun _ => rfl) ?_ ?_
    · rw [Val.rb, Val.rb, ih.rb]
      exact (replF_clos (Val.rb_closed a ha.wf) i hb.1 (rbs_closed slots hw.2)).symm
    · rw [Val.WF]; exact ⟨hw.1.substs ih.nd, ih.wf⟩
    · rw [Val.Res]; exact ⟨hr.1, ih.res⟩
    · rw [Val.Below]; exact ⟨hb.1, ih.below⟩
  | .thunk e i slots, hw, hr, hb => by
    rw [Val.WF] at hw
    rw [Val.Res] at hr
    rw [Val.Below] at hb
    have ih := substsOk hld ha slots hw.2 hr.2 hb.2
    refine SubstOk.of_eq (by rw [substV]) ?_ ?_ (fun _ => rfl) ?_ ?_
    · rw [Val.rb, Val.rb, ih.rb]
      exact (replF_clos (Val.rb_closed a ha.wf) i hb.1 (rbs_closed slots hw.2)).symm
    · rw [Val.WF]; exact ⟨hw.1.substs ih.nd, ih.wf⟩
    · rw [Val.Res]; exact ⟨hr.1, ih.res⟩
    · rw [Val.Below]; exact ⟨hb.1, ih.below⟩
  | .app h args, hw, hr, hb => by
    rw [Val.WF] at hw
    rw [Val.Res] at hr
    rw [Val.Below] at hb
    have ihh := Val.substOk hld ha h hw.1.1 hr.1 hb.1
    have ih := substsOk hld ha args hw.1.2 hr.2 hb.2
    have hnd : ∀ x ∈ substs l a args, x.isDummy = false := by
      intro x hx
      rw [substs_eq_map, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact ih.nd y hy (hw.2.2 y hy)
    refine SubstOk.of_eq (by rw [substV]) ?_ (WF_mkApp ihh.wf (ihh.nd hw.2.1) ih.wf hnd)
      (fun _ => isDummy_mkApp (ihh.nd hw.2.1)) (Res_mkApp ihh.res ih.res)
      (Below_mkApp ihh.below ih.below)
    rw [rb_mkApp, ihh.rb, ih.rb, Val.rb, replF_mkAppN]
  | .proj s j v, hw, hr, hb => by
    rw [Val.WF] at hw
    rw [Val.Res] at hr
    rw [Val.Below] at hb
    have ih := Val.substOk hld ha v hw.1 hr.2 hb
    refine SubstOk.of_eq (by rw [substV]) (by rw [Val.rb, Val.rb, ih.rb, replF]) ?_
      (fun _ => rfl) ?_ ?_
    · rw [Val.WF]; exact ⟨ih.wf, ih.nd hw.2⟩
    · rw [Val.Res]; exact ⟨hr.1, ih.res⟩
    · rw [Val.Below]; exact ih.below
theorem substsOk (hld : l ≤ d) (ha : a.GoodAt env d) : ∀ (vs : List Val), WFs vs → Ress env vs →
    Belows (l + 1) vs → SubstOks env l d a vs
  | [], _, _, _ => ⟨rfl, trivial, fun _ hx => (nomatch hx), trivial, trivial⟩
  | v :: vs, hw, hr, hb => by
    rw [WFs] at hw
    rw [Ress] at hr
    rw [Belows] at hb
    have ihv := Val.substOk hld ha v hw.1 hr.1 hb.1
    have ih := substsOk hld ha vs hw.2 hr.2 hb.2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [substs, rbs, rbs, ihv.rb, ih.rb, List.map_cons]
    · rw [substs, WFs]; exact ⟨ihv.wf, ih.wf⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ihv.nd
      · exact ih.nd x hx
    · rw [substs, Ress]; exact ⟨ihv.res, ih.res⟩
    · rw [substs, Belows]; exact ⟨ihv.below, ih.below⟩
end

/-- **The readback of `subst` is the substitution of the readbacks, syntactically**, and the
side conditions hold at the argument's depth. -/
theorem Val.subst_good {v : Val} (hld : l ≤ d) (ha : a.GoodAt env d)
    (hv : v.GoodAt env (l + 1)) :
    (substV l a v).rb = substF l a.rb v.rb ∧ (substV l a v).GoodAt env d := by
  have h := Val.substOk hld ha v hv.wf hv.res hv.below
  exact ⟨by rw [h.rb, replF_substF (Val.rb_closed v hv.wf)], ⟨h.wf, h.nd hv.nd, h.res⟩, h.below⟩

end

/-! ## The model side -/

universe w
variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {φ : Name → Nat} {d l : Nat}

/-- The frame of a substituted term, and its leaves: the term's below `l`, and the
argument's. -/
theorem frame_substF {T a : Expr} (hld : l ≤ d) (hT : Sem.Frame (l + 1) T)
    (ha : Sem.Frame d a) :
    Sem.Frame d (substF l a T) ∧
      ∀ x ∈ (substF l a T).fvarLeaves, (x ∈ T.fvarLeaves ∧ x.1 < l) ∨ x ∈ a.fvarLeaves := by
  obtain ⟨hw, hb, hL⟩ := hT
  have hw' : Expr.WScoped d (T.abstract1 l) := (ConLeche.WScoped.abstract1 0 hw).mono hld
  have hb' := ConLeche.looseBVarsBounded_abstract1 (d := l) T 0 hb
  have hL' : Expr.LeavesBounded (T.abstract1 l) :=
    fun x hx => hL x (Expr.fvarLeaves_abstract1_sub T 0 hx)
  obtain ⟨h1, h2⟩ := ConLeche.Model.Rules.Frame.inst hw' hb' hL' ha
  exact ⟨h1, fun x hx => (h2 x hx).imp (fun h => Expr.fvarLeaves_abstract1_lt T 0 hw x h) id⟩

/-- **Substitution is an update of the valuation at the variable's level.** -/
theorem eval_substF {σ : Nat → V} {T a : Expr} (hT : Expr.fvarsBelow (l + 1) T)
    (hb : T.looseBVarsBounded 0 = true) (ha : a.looseBVarsBounded 0 = true) :
    Sem.eval M φ σ ρ₀ (substF l a T) =
      Sem.eval M φ (setF σ l (Sem.eval M φ σ ρ₀ a)) ρ₀ T := by
  rw [substF, eval_inst0 ha, ← instE_zero, eval_abstract1F _ hb hT]

/-- The same for the grading. -/
theorem WD_substF {σ : Nat → V} {T a : Expr} (hT : Expr.fvarsBelow (l + 1) T)
    (hb : T.looseBVarsBounded 0 = true) (ha : a.looseBVarsBounded 0 = true)
    (hwa : WellDenoted M φ σ ρ₀ a) :
    WellDenoted M φ σ ρ₀ (substF l a T) ↔
      WellDenoted M φ (setF σ l (Sem.eval M φ σ ρ₀ a)) ρ₀ T := by
  rw [substF, WD_inst0 ha _ hwa, ← instE_zero, WD_abstract1F _ hb hT]

/-- What the two rules share: the head equals a λ in scope at `l`, the argument checks against
its domain; then the application is graded, it has the value of the body at the valuation
that sets level `l` to the argument's value, and the opened body's leaves are placed there. -/
theorem app_lam_open {f a ty b : Expr} (hld : l ≤ d) (h : SameSem M φ d f (.lam ty b))
    (hwl : Expr.WScoped l (.lam ty b)) (hc : ChkSem M φ d a ty) (hfr : Sem.Frame d (.app f a)) :
    Sem.Frame d a ∧ Sem.Frame (l + 1) (b.instantiate1 (.fvar l ty)) ∧
      (∀ x ∈ (b.instantiate1 (.fvar l ty)).fvarLeaves, x.1 < l → x ∈ (Expr.app f a).fvarLeaves) ∧
      ∀ σ : Nat → V, FvarsOk M φ σ (.app f a) →
        WellDenoted M φ σ ρ₀ (.app f a) ∧ WellDenoted M φ σ ρ₀ a ∧
        FvarsOk M φ (setF σ l (Sem.eval M φ σ ρ₀ a)) (b.instantiate1 (.fvar l ty)) ∧
        Sem.eval M φ σ ρ₀ (.app f a) =
          Sem.eval M φ (setF σ l (Sem.eval M φ σ ρ₀ a)) ρ₀ (b.instantiate1 (.fvar l ty)) := by
  obtain ⟨hff, hfa⟩ := Frame.app hfr
  obtain ⟨hfl, hsubl, hX⟩ := h hff
  obtain ⟨hfty, hwb, hbb, hLb, hsty, hsb⟩ := Frame.binder (Or.inl rfl) (frame_lower hfl hwl)
  refine ⟨hfa, Frame.open hfty hwb hbb hLb, fun x hx hlt => ?_, fun σ hσ => ?_⟩
  · rcases Expr.fvarLeaves_instantiate1 b 0 hx with h2 | h2
    · exact LeavesSub.app_fn x (hsubl x (hsb x h2))
    · rw [Expr.fvarLeaves] at h2
      rcases List.mem_cons.mp h2 with rfl | h3
      · exact absurd hlt (Nat.lt_irrefl _)
      · exact LeavesSub.app_fn x (hsubl x (hsty x h3))
  · have hσf := hσ.of_subset LeavesSub.app_fn
    obtain ⟨hwe, hwlam, heq⟩ := hX σ hσf
    rw [WD_lam] at hwlam
    obtain ⟨hwty, hTty, hwbody⟩ := hwlam
    have hσl : FvarsOk M φ σ (.lam ty b) := hσf.of_subset hsubl
    obtain ⟨hwa, hma⟩ := hc hfa (frame_raise hfty hld) σ (hσ.of_subset LeavesSub.app_arg)
      (hσl.of_subset hsty) ⟨hwty, hTty⟩
    refine ⟨?_, hwa, FvarsOk.open (hσl.of_subset hsty) (hσl.of_subset hsb) hfty.1 hwb hma
      ⟨hwty, hTty⟩, ?_⟩
    · rw [WD_app]; exact ⟨hwe, hwa, by rw [heq, eval_lam]; exact appliesTo_lamV hTty hma⟩
    · rw [eval_app, heq, eval_lam, app_lamV hma, eval_open hwb.fvarsBelow]

/-- **The type of an applied λ by substitution.**  The head equals a λ in scope at `l`; its
body, opened at the variable of level `l`, has the type `T` at depth `l + 1`; the argument
checks against the domain at depth `d ≥ l`.  Then the application has the type `T[l := a]`. -/
theorem Infer.app_lam_subst {f a ty b T : Expr} (hld : l ≤ d)
    (h : SameSem M φ d f (.lam ty b)) (hwl : Expr.WScoped l (.lam ty b))
    (hc : ChkSem M φ d a ty)
    (hb : InferSemFull M φ (l + 1) (b.instantiate1 (.fvar l ty)) T) :
    InferSemFull M φ d (.app f a) (substF l a T) := by
  intro hfr
  obtain ⟨hfa, hop, hlv, hsem⟩ := app_lam_open hld h hwl hc hfr
  obtain ⟨hFT, hsubT, hrow⟩ := hb hop
  obtain ⟨hres, hleaves⟩ := frame_substF hld hFT hfa
  refine ⟨hres, fun x hx => (hleaves x hx).elim (fun h => hlv x (hsubT x h.1) h.2)
    (LeavesSub.app_arg x), fun σ hσ => ?_⟩
  obtain ⟨hwapp, hwa, hσ', heq⟩ := hsem σ hσ
  obtain ⟨-, r2, r3⟩ := hrow _ hσ'
  have hTb := hFT.1.fvarsBelow
  refine ⟨hwapp, ⟨(WD_substF hTb hFT.2.1 hfa.2.1 hwa).mpr r2.1, ?_⟩, ?_⟩
  · rw [eval_substF hTb hFT.2.1 hfa.2.1]; exact r2.2
  · rw [heq, eval_substF hTb hFT.2.1 hfa.2.1]; exact r3

/-- The same where the body's type is that of a λ-closure: the application equals the closure
with the argument substituted. -/
theorem SameSem.app_lam_subst {f a ty b L : Expr} (hld : l ≤ d)
    (h : SameSem M φ d f (.lam ty b)) (hwl : Expr.WScoped l (.lam ty b))
    (hc : ChkSem M φ d a ty)
    (hb : SameSem M φ (l + 1) (b.instantiate1 (.fvar l ty)) L) :
    SameSem M φ d (.app f a) (substF l a L) := by
  intro hfr
  obtain ⟨hfa, hop, hlv, hsem⟩ := app_lam_open hld h hwl hc hfr
  obtain ⟨hFL, hsubL, hrow⟩ := hb hop
  obtain ⟨hres, hleaves⟩ := frame_substF hld hFL hfa
  refine ⟨hres, fun x hx => (hleaves x hx).elim (fun h => hlv x (hsubL x h.1) h.2)
    (LeavesSub.app_arg x), fun σ hσ => ?_⟩
  obtain ⟨hwapp, hwa, hσ', heq⟩ := hsem σ hσ
  obtain ⟨-, r2, r3⟩ := hrow _ hσ'
  have hLb := hFL.1.fvarsBelow
  refine ⟨hwapp, (WD_substF hLb hFL.2.1 hfa.2.1 hwa).mpr r2, ?_⟩
  rw [heq, eval_substF hLb hFL.2.1 hfa.2.1]; exact r3

end NM

#print axioms NM.Val.subst_good
#print axioms NM.Infer.app_lam_subst
#print axioms NM.SameSem.app_lam_subst
