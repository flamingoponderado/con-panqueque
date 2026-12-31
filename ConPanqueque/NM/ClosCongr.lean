import ConPanqueque.NM.ConvRules

/-!
# NM/ClosCongr: closure congruence (`same_closure`; PROOF-ARCH §17.2)

Two closures (λ, `∀`, thunk) over the SAME node and instance whose frames differ in some
entries are equal if every pair of differing entries is equal.  The claim proved is
UNCONDITIONAL (`EqUAt`: no premise on the grading of the two closures, the point included),
because the rule asks more of a pair of entries `(p, q)` than a conversion verdict:

* both are fully inferred (`inf p`, `inf q` succeed: both are graded wherever placed), and
* the unconditional comparison succeeds (`cu p q`: `EqUAt`), or both are proofs
  (`isp p`, `isp q`: each is the point where graded; no comparison of their types is needed,
  a proof of anything is the point).

A conversion verdict alone (`ConvAt p q`) is not enough: it speaks only where `p` and `q` are
graded and not the point, and the grading of a closure does not give that of its entries.

Model side: `eval_instantiateList_congr` (environments with equal values at the loose indices
of a node instantiate it to equal values; from con-leche's `eval_closed` and the equations of
`eval`) and `fvarLeaves_instantiateList_of_loose` (an entry at a loose index of the node
contributes its leaves to the instance, so the placement of the closure's leaves places the
entry's).  An entry at an index the node does not use is irrelevant: no premise on it.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V] {d : Nat}

/-! ## The model side -/

section Model
variable {M : Name → List Nat → V} {φ : Name → Nat}

/-- **`eval` is a congruence in the environment**: two environments whose (closed) entries at
the loose indices of a node have equal values instantiate it to equal values. -/
theorem eval_instantiateList_congr {σ : Nat → V} : ∀ (e : Expr) (k : Nat) (ρ : BVarIdx → V)
    (vs ws : List Expr),
    (∀ j, e.hasLooseBVar (k + j) = true → ∃ x y, vs[j]? = some x ∧ ws[j]? = some y ∧
      x.looseBVarsBounded 0 = true ∧ y.looseBVarsBounded 0 = true ∧
      Sem.eval M φ σ ρ₀ x = Sem.eval M φ σ ρ₀ y) →
    Sem.eval M φ σ ρ (e.instantiateList vs k) = Sem.eval M φ σ ρ (e.instantiateList ws k) := by
  intro e
  induction e with
  | bvar i =>
    intro k ρ vs ws h
    by_cases hik : i < k
    · simp [Expr.instantiateList, hik]
    · obtain ⟨x, y, h1, h2, c1, c2, heq⟩ := h (i - k) (by simp [Expr.hasLooseBVar]; omega)
      rw [instantiateList_bvar_of_get (by omega) h1 c1,
        instantiateList_bvar_of_get (by omega) h2 c2, eval_closed c1 ρ ρ₀, eval_closed c2 ρ ρ₀]
      exact heq
  | fvar _ _ => intro k ρ vs ws _; simp [Expr.instantiateList]
  | sort _ => intro k ρ vs ws _; simp [Expr.instantiateList]
  | const _ _ => intro k ρ vs ws _; simp [Expr.instantiateList]
  | lit _ => intro k ρ vs ws _; simp [Expr.instantiateList]
  | app f a ihf iha =>
    intro k ρ vs ws h
    simp only [Expr.instantiateList, eval_app]
    rw [ihf k ρ vs ws fun j hj => h j (by simp [Expr.hasLooseBVar, hj]),
      iha k ρ vs ws fun j hj => h j (by simp [Expr.hasLooseBVar, hj])]
  | lam ty b iht ihb =>
    intro k ρ vs ws h
    simp only [Expr.instantiateList, eval_lam]
    rw [iht k ρ vs ws fun j hj => h j (by simp [Expr.hasLooseBVar, hj])]
    congr 1; funext x
    exact ihb (k + 1) (push x ρ) vs ws fun j hj => h j (by
      simp only [Expr.hasLooseBVar, Bool.or_eq_true]; right; rw [← hj]; congr 1; omega)
  | forallE ty b iht ihb =>
    intro k ρ vs ws h
    simp only [Expr.instantiateList, eval_forallE]
    rw [iht k ρ vs ws fun j hj => h j (by simp [Expr.hasLooseBVar, hj])]
    congr 1; funext x
    exact ihb (k + 1) (push x ρ) vs ws fun j hj => h j (by
      simp only [Expr.hasLooseBVar, Bool.or_eq_true]; right; rw [← hj]; congr 1; omega)
  | letE ty v b _ ihv ihb =>
    intro k ρ vs ws h
    simp only [Expr.instantiateList, eval_letE]
    rw [ihv k ρ vs ws fun j hj => h j (by simp [Expr.hasLooseBVar, hj])]
    exact ihb (k + 1) _ vs ws fun j hj => h j (by
      simp only [Expr.hasLooseBVar, Bool.or_eq_true]; right; rw [← hj]; congr 1; omega)
  | proj _ _ e ih =>
    intro k ρ vs ws h
    simp only [Expr.instantiateList, eval_proj]
    rw [ih k ρ vs ws fun j hj => h j (by simpa [Expr.hasLooseBVar] using hj)]

/-- **An entry at a loose index of the node contributes its leaves to the instance.** -/
theorem fvarLeaves_instantiateList_of_loose : ∀ (e : Expr) (k : Nat) (vs : List Expr) (j : Nat)
    (x : Expr), e.hasLooseBVar (k + j) = true → vs[j]? = some x →
    x.looseBVarsBounded 0 = true → ∀ l ∈ x.fvarLeaves, l ∈ (e.instantiateList vs k).fvarLeaves := by
  intro e
  induction e with
  | bvar i =>
    intro k vs j x h hx hc l hl
    have hi : k + j = i := by simpa [Expr.hasLooseBVar] using h
    subst hi
    rw [instantiateList_bvar_of_get (Nat.le_add_right k j) (by rw [Nat.add_sub_cancel_left]; exact hx)
      hc]
    exact hl
  | fvar _ _ => intro k vs j x h; simp [Expr.hasLooseBVar] at h
  | sort _ => intro k vs j x h; simp [Expr.hasLooseBVar] at h
  | const _ _ => intro k vs j x h; simp [Expr.hasLooseBVar] at h
  | lit _ => intro k vs j x h; simp [Expr.hasLooseBVar] at h
  | app f a ihf iha =>
    intro k vs j x h hx hc l hl
    simp only [Expr.hasLooseBVar, Bool.or_eq_true] at h
    simp only [Expr.instantiateList, Expr.fvarLeaves, List.mem_append]
    exact h.imp (fun h => ihf k vs j x h hx hc l hl) (fun h => iha k vs j x h hx hc l hl)
  | lam ty b iht ihb =>
    intro k vs j x h hx hc l hl
    simp only [Expr.hasLooseBVar, Bool.or_eq_true] at h
    simp only [Expr.instantiateList, Expr.fvarLeaves, List.mem_append]
    exact h.imp (fun h => iht k vs j x h hx hc l hl)
      (fun h => ihb (k + 1) vs j x (by rw [← h]; congr 1; omega) hx hc l hl)
  | forallE ty b iht ihb =>
    intro k vs j x h hx hc l hl
    simp only [Expr.hasLooseBVar, Bool.or_eq_true] at h
    simp only [Expr.instantiateList, Expr.fvarLeaves, List.mem_append]
    exact h.imp (fun h => iht k vs j x h hx hc l hl)
      (fun h => ihb (k + 1) vs j x (by rw [← h]; congr 1; omega) hx hc l hl)
  | letE ty v b iht ihv ihb =>
    intro k vs j x h hx hc l hl
    simp only [Expr.hasLooseBVar, Bool.or_eq_true] at h
    simp only [Expr.instantiateList, Expr.fvarLeaves, List.mem_append]
    rcases h with (h | h) | h
    · exact .inl (.inl (iht k vs j x h hx hc l hl))
    · exact .inl (.inr (ihv k vs j x h hx hc l hl))
    · exact .inr (ihb (k + 1) vs j x (by rw [← h]; congr 1; omega) hx hc l hl)
  | proj _ _ e ih =>
    intro k vs j x h hx hc l hl
    simp only [Expr.hasLooseBVar] at h
    simp only [Expr.instantiateList, Expr.fvarLeaves]
    exact ih k vs j x h hx hc l hl

/-- **Equal values wherever both are placed**: no premise on the grading (it has been
established for each side separately). -/
def ValEqSem (M : Name → List Nat → V) (φ : Name → Nat) (d : Nat) (x y : Expr) : Prop :=
  Sem.Frame d x → Sem.Frame d y → ∀ σ : Nat → V, FvarsOk M φ σ x → FvarsOk M φ σ y →
    Sem.eval M φ σ ρ₀ x = Sem.eval M φ σ ρ₀ y

theorem ValEqSem.refl (x : Expr) : ValEqSem M φ d x x := fun _ _ _ _ _ => rfl

/-- Both graded, and unconditionally equal. -/
theorem ValEqSem.of_eqU {x y : Expr} (hx : GradedSem M φ d x) (hy : GradedSem M φ d y)
    (h : DefEqSemU M φ d x y) : ValEqSem M φ d x y :=
  fun hfx hfy σ hσx hσy => h hfx hfy σ hσx hσy (hx hfx σ hσx) (hy hfy σ hσy)

/-- Both graded, and both proofs: both are the point. -/
theorem ValEqSem.of_pt {x y : Expr} (hx : GradedSem M φ d x) (hy : GradedSem M φ d y)
    (px : Sem.Frame d x → ∀ σ : Nat → V, FvarsOk M φ σ x → WellDenoted M φ σ ρ₀ x →
      Sem.eval M φ σ ρ₀ x = pt)
    (py : Sem.Frame d y → ∀ σ : Nat → V, FvarsOk M φ σ y → WellDenoted M φ σ ρ₀ y →
      Sem.eval M φ σ ρ₀ y = pt) : ValEqSem M φ d x y :=
  fun hfx hfy σ hσx hσy =>
    (px hfx σ hσx (hx hfx σ hσx)).trans (py hfy σ hσy (hy hfy σ hσy)).symm

/-- **Closure congruence in the model**: the same node and instance over two environments
whose entries at the node's loose indices have equal values wherever placed.  Unconditional:
the grading of the two closures is not a premise. -/
theorem DefEqSemU.closCongr {e : Expr} (i : Inst) {vs ws : List Expr}
    (h : ∀ j, e.hasLooseBVar j = true → ∃ x y, vs[j]? = some x ∧ ws[j]? = some y ∧
      x.looseBVarsBounded 0 = true ∧ y.looseBVarsBounded 0 = true ∧
      Expr.WScoped d x ∧ Expr.WScoped d y ∧ ValEqSem M φ d x y) :
    DefEqSemU M φ d (clos e i vs) (clos e i ws) := by
  intro hfa hfb σ hσa hσb _ _
  show Sem.eval M φ σ ρ₀ ((e.instantiateLevelParams i.ps i.us).instantiateList vs 0) =
    Sem.eval M φ σ ρ₀ ((e.instantiateLevelParams i.ps i.us).instantiateList ws 0)
  refine eval_instantiateList_congr _ 0 ρ₀ vs ws fun j hj => ?_
  have hj' := hj
  rw [Nat.zero_add, Expr.hasLooseBVar_instantiateLevelParams] at hj'
  obtain ⟨x, y, hx, hy, cx, cy, wx, wy, hv⟩ := h j hj'
  have lx : LeavesSub x (clos e i vs) :=
    fvarLeaves_instantiateList_of_loose _ 0 vs j x hj hx cx
  have ly : LeavesSub y (clos e i ws) :=
    fvarLeaves_instantiateList_of_loose _ 0 ws j y hj hy cy
  exact ⟨x, y, hx, hy, cx, cy, hv ⟨wx, cx, fun l hl => hfa.2.2 l (lx l hl)⟩
    ⟨wy, cy, fun l hl => hfb.2.2 l (ly l hl)⟩ σ (hσa.of_subset lx) (hσb.of_subset ly)⟩

end Model

/-! ## Values -/

/-- The node, instance and slots of a closure or thunk. -/
def Val.closParts : Val → Option (Expr × Inst × List Val)
  | .lam ty b i s => some (.lam ty b, i, s)
  | .pi ty b i s => some (.forallE ty b, i, s)
  | .thunk e i s => some (e, i, s)
  | _ => none

theorem Val.closParts_spec {env : Env} {v : Val} {e : Expr} {i : Inst} {s : List Val}
    (h : v.closParts = some (e, i, s)) :
    v.rb = clos e i (rbs s) ∧ (v.WF → Covers e s ∧ WFs s) ∧ (v.Res env → Ress env s) ∧
      (v.Below d → Belows d s) := by
  cases v <;> simp only [Val.closParts, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨by rw [Val.rb], fun hw => ?_, fun hr => ?_, fun hb => ?_⟩
    · rw [Val.WF] at hw; exact hw
    · rw [Val.Res] at hr; exact hr.2
    · rw [Val.Below] at hb; exact hb.2

/-- **The two closures read back as unconditionally equal terms**, from the pairwise equality
of the entries. -/
theorem clos_entries_sound {env : Env} (m : EnvModel V env) {e : Expr} (i : Inst)
    {s s' : List Val} (hc : Covers e s) (hc' : Covers e s') (hw : WFs s) (hw' : WFs s')
    (hb : Belows d s) (hb' : Belows d s')
    (hpair : ∀ (j : Nat) (p q : Val), s[j]? = some p → s'[j]? = some q → ∀ φ, ValEqSem m.M φ d p.rb q.rb) :
    EqUAt m.M d (clos e i (rbs s)) (clos e i (rbs s')) := by
  intro φ
  refine DefEqSemU.closCongr i fun j hj => ?_
  obtain ⟨p, hp, -⟩ := hc j hj
  obtain ⟨q, hq, -⟩ := hc' j hj
  have mp := List.mem_of_getElem? hp
  have mq := List.mem_of_getElem? hq
  exact ⟨p.rb, q.rb, by rw [rbs_getElem?, hp]; rfl, by rw [rbs_getElem?, hq]; rfl,
    Val.rb_closed p (WFs_iff.mp hw p mp), Val.rb_closed q (WFs_iff.mp hw' q mq),
    (Belows_iff.mp hb p mp).wscoped _, (Belows_iff.mp hb' q mq).wscoped _, hpair j p q hp hq φ⟩

/-- The claim of a proof test at a depth. -/
def PrfFn {env : Env} (m : EnvModel V env) (d : Nat) (isp : Val → Option Bool) : Prop :=
  ∀ v, v.GoodAt env d → isp v = some true → PtAt m.M d v.rb

/-- **One pair of entries**: identical; or both inferred at the full grade and then both
proofs, or unconditionally equal. -/
def pairEq (inf : Val → Option TVal) (isp : Val → Option Bool) (cu : Val → Val → Option Bool)
    (p q : Val) : Option Bool :=
  if p = q then some true
  else if p.isDummy || q.isDummy then some false
  else
    match inf p, inf q with
    | some _, some _ =>
      match isp p with
      | none => none
      | some true =>
        match isp q with
        | none => none
        | some true => some true
        | some false => cu p q
      | some false => cu p q
    | _, _ => none

/-- The entries of two frames, pairwise. -/
def entriesEq (inf : Val → Option TVal) (isp : Val → Option Bool)
    (cu : Val → Val → Option Bool) : List Val → List Val → Option Bool
  | [], [] => some true
  | p :: ps, q :: qs => andThen (pairEq inf isp cu p q) (entriesEq inf isp cu ps qs)
  | _, _ => some false

/-- **`same_closure`**: the same node and instance, and the frames equal entry by entry. -/
def sameClos (inf : Val → Option TVal) (isp : Val → Option Bool) (cu : Val → Val → Option Bool)
    (a b : Val) : Option Bool :=
  match a.closParts, b.closParts with
  | some (e, i, s), some (e', i', s') =>
    if e = e' ∧ i = i' then entriesEq inf isp cu s s' else some false
  | _, _ => some false

theorem pairEq_sound {env : Env} (m : EnvModel V env) {inf : Val → Option TVal}
    {isp : Val → Option Bool} {cu : Val → Val → Option Bool} (hinf : InfFn m d inf)
    (hisp : PrfFn m d isp) (hcu : UFn m d cu) {p q : Val}
    (hp : p.WF ∧ p.Res env ∧ p.Below d) (hq : q.WF ∧ q.Res env ∧ q.Below d)
    (h : pairEq inf isp cu p q = some true) (φ : Name → Nat) : ValEqSem m.M φ d p.rb q.rb := by
  unfold pairEq at h
  split at h
  · rename_i he; subst he; exact ValEqSem.refl _
  split at h
  · exact nomatch h
  rename_i hnd
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hnd
  have hpG : p.GoodAt env d := ⟨⟨hp.1, hnd.1, hp.2.1⟩, hp.2.2⟩
  have hqG : q.GoodAt env d := ⟨⟨hq.1, hnd.2, hq.2.1⟩, hq.2.2⟩
  split at h
  · rename_i Tp Tq hip hiq
    have gp := (hinf p Tp hpG hip).1.graded φ
    have gq := (hinf q Tq hqG hiq).1.graded φ
    have viaCu : cu p q = some true → ValEqSem m.M φ d p.rb q.rb :=
      fun hc => ValEqSem.of_eqU gp gq (hcu p q hpG hqG hc φ)
    split at h
    · exact nomatch h
    · rename_i hpp
      split at h
      · exact nomatch h
      · rename_i hpq
        exact ValEqSem.of_pt gp gq (hisp p hpG hpp φ) (hisp q hqG hpq φ)
      · exact viaCu h
    · exact viaCu h
  · exact nomatch h

theorem entriesEq_sound {env : Env} (m : EnvModel V env) {inf : Val → Option TVal}
    {isp : Val → Option Bool} {cu : Val → Val → Option Bool} (hinf : InfFn m d inf)
    (hisp : PrfFn m d isp) (hcu : UFn m d cu) : ∀ (s s' : List Val),
    WFs s → Ress env s → Belows d s → WFs s' → Ress env s' → Belows d s' →
    entriesEq inf isp cu s s' = some true →
    ∀ (j : Nat) (p q : Val), s[j]? = some p → s'[j]? = some q → ∀ φ, ValEqSem m.M φ d p.rb q.rb
  | [], [], _, _, _, _, _, _, _ => fun j p q hp => by simp at hp
  | [], _ :: _, _, _, _, _, _, _, h => by simp [entriesEq] at h
  | _ :: _, [], _, _, _, _, _, _, h => by simp [entriesEq] at h
  | x :: xs, y :: ys, hw, hr, hb, hw', hr', hb', h => by
    rw [WFs] at hw hw'
    rw [Ress] at hr hr'
    rw [Belows] at hb hb'
    rw [entriesEq] at h
    obtain ⟨h1, h2⟩ := andThen_true h
    intro j p q hp hq
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hq
      subst hp; subst hq
      exact pairEq_sound m hinf hisp hcu ⟨hw.1, hr.1, hb.1⟩ ⟨hw'.1, hr'.1, hb'.1⟩ h1
    | succ j =>
      simp only [List.getElem?_cons_succ] at hp hq
      exact entriesEq_sound m hinf hisp hcu xs ys hw.2 hr.2 hb.2 hw'.2 hr'.2 hb'.2 h2 j p q hp hq

/-- **Closure congruence is sound**, unconditionally. -/
theorem sameClos_sound {env : Env} (m : EnvModel V env) {inf : Val → Option TVal}
    {isp : Val → Option Bool} {cu : Val → Val → Option Bool} (hinf : InfFn m d inf)
    (hisp : PrfFn m d isp) (hcu : UFn m d cu) {a b : Val} (ha : a.GoodAt env d)
    (hb : b.GoodAt env d) (h : sameClos inf isp cu a b = some true) :
    EqUAt m.M d a.rb b.rb := by
  unfold sameClos at h
  split at h
  · rename_i e i s e' i' s' hpa hpb
    split at h
    · rename_i hei
      obtain ⟨rfl, rfl⟩ := hei
      obtain ⟨ra, wa, sa, ba⟩ := Val.closParts_spec (env := env) (d := d) hpa
      obtain ⟨rb', wb, sb, bb⟩ := Val.closParts_spec (env := env) (d := d) hpb
      rw [ra, rb']
      exact clos_entries_sound m i (wa ha.wf).1 (wb hb.wf).1 (wa ha.wf).2 (wb hb.wf).2
        (ba ha.below) (bb hb.below)
        (entriesEq_sound m hinf hisp hcu s s' (wa ha.wf).2 (sa ha.res) (ba ha.below)
          (wb hb.wf).2 (sb hb.res) (bb hb.below) h)
    · exact nomatch h
  · exact nomatch h

end NM

#print axioms NM.sameClos_sound
