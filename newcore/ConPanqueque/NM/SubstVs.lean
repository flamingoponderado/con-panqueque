import ConPanqueque.NM.SubstV

/-!
# NM/SubstVs: simultaneous substitution of values for variables (PROOF-ARCH §19.1, `NM_LSUB`)

`substVs σ v` replaces, in the value `v`, every variable whose LEVEL has an entry in the
association list `σ` (the first entry of a level wins) by that entry's value, SIMULTANEOUSLY:
the values substituted are not entered.  Like `substV` it is pure (no forcing, no β).

* `replFs σ e`: the same on terms; `Val.substs_good`: the readback of `substVs` is `replFs` of
  the readback, syntactically, and the side conditions move to the depth of the entries.
* `eval_replFs`, `WD_replFs`: in the model, simultaneous substitution is the update of the
  valuation at every level of `σ` at once (`updS`), by the entries' values at the OLD valuation.
* `PSem`: what the walk knows of a λ-type with pending arguments (a ROOT closure, typed at
  its canonical variables, and the arguments `σ` already supplied): the root's leaves are
  placed at the updated valuation.
* `Infer.app_lam_substs`, `SameSem.app_lam_substs`: the typing rule at the next argument.  The
  body of the ROOT is typed once, under the root's canonical variable; the type of the
  application is that type with all pending arguments and the new one substituted at once.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules

/-! ## Association lists by level -/

/-- The first entry of a level. -/
def look {α : Type} : List (Nat × α) → Nat → Option α
  | [], _ => none
  | (k, a) :: r, l => if l = k then some a else look r l

theorem look_mem {α : Type} : ∀ {σ : List (Nat × α)} {l : Nat} {a : α}, look σ l = some a →
    (l, a) ∈ σ
  | (k, b) :: r, l, a, h => by
    rw [look] at h
    split at h
    · rename_i hk
      obtain rfl := Option.some.inj h
      subst hk
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (look_mem h)

theorem look_map {α β : Type} (g : α → β) : ∀ (σ : List (Nat × α)) (l : Nat),
    look (σ.map fun p => (p.1, g p.2)) l = (look σ l).map g
  | [], _ => rfl
  | (k, a) :: r, l => by
    simp only [List.map_cons, look]
    split
    · rfl
    · exact look_map g r l

/-- **The unsubstituted levels below `D` are closed downwards.** -/
def KOk {α : Type} (σ : List (Nat × α)) (D : Nat) : Prop :=
  ∀ lv, lv < D → look σ lv = none → ∀ lv', lv' ≤ lv → look σ lv' = none

theorem KOk.nil {α : Type} (D : Nat) : KOk ([] : List (Nat × α)) D := fun _ _ _ _ _ => rfl

theorem KOk.cons {α : Type} {σ : List (Nat × α)} {l D : Nat} (h : KOk σ l) (hD : D ≤ l + 1)
    (a : α) : KOk ((l, a) :: σ) D := by
  intro lv hlv hn lv' hle
  rw [look] at hn ⊢
  split at hn
  · exact nomatch hn
  rename_i hne
  have h1 := h lv (by omega) hn lv' hle
  simpa [show ¬ lv' = l by omega] using h1

/-- Every level below `D` is below `d` or substituted. -/
def Cov {α : Type} (σ : List (Nat × α)) (D d : Nat) : Prop :=
  ∀ lv, lv < D → lv < d ∨ ∃ a, look σ lv = some a

theorem Cov.cons {α : Type} {σ : List (Nat × α)} {l D d : Nat} (h : Cov σ l d) (hD : D ≤ l + 1)
    (a : α) : Cov ((l, a) :: σ) D d := by
  intro lv hlv
  by_cases e : lv = l
  · exact Or.inr ⟨a, by simp [look, e]⟩
  · rcases h lv (by omega) with h1 | ⟨b, h1⟩
    · exact Or.inl h1
    · exact Or.inr ⟨b, by simp [look, e, h1]⟩

/-! ## Terms -/

/-- Every leaf `fvar l _` with an entry in `σ` replaced by it (annotations are not entered). -/
def replFs (σ : List (Nat × Expr)) : Expr → Expr
  | .bvar i => .bvar i
  | .fvar idx ty => (look σ idx).getD (.fvar idx ty)
  | .sort u => .sort u
  | .const n us => .const n us
  | .app f x => .app (replFs σ f) (replFs σ x)
  | .lam ty b => .lam (replFs σ ty) (replFs σ b)
  | .forallE ty b => .forallE (replFs σ ty) (replFs σ b)
  | .letE ty v b => .letE (replFs σ ty) (replFs σ v) (replFs σ b)
  | .lit x => .lit x
  | .proj s i e => .proj s i (replFs σ e)

theorem replFs_nil : ∀ e : Expr, replFs [] e = e := by
  intro e
  induction e <;> simp_all [replFs, look]

theorem replFs_bounded {σ : List (Nat × Expr)} (hσ : ∀ p ∈ σ, p.2.looseBVarsBounded 0 = true) :
    ∀ (e : Expr) (k : Nat), e.looseBVarsBounded k = true →
      (replFs σ e).looseBVarsBounded k = true := by
  intro e
  induction e with
  | fvar idx ty =>
    intro k _
    cases h : look σ idx with
    | some a =>
      simp only [replFs, h, Option.getD_some]
      exact Expr.looseBVarsBounded_mono (Nat.zero_le k) (hσ _ (look_mem h))
    | none => simp [replFs, h, Expr.looseBVarsBounded]
  | bvar _ => intro k hb; simpa [replFs] using hb
  | sort _ => intro k _; simp [replFs, Expr.looseBVarsBounded]
  | const _ _ => intro k _; simp [replFs, Expr.looseBVarsBounded]
  | lit _ => intro k _; simp [replFs, Expr.looseBVarsBounded]
  | app f x ihf ihx =>
    intro k hb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true, replFs] at hb ⊢
    exact ⟨ihf k hb.1, ihx k hb.2⟩
  | lam ty b iht ihb =>
    intro k hb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true, replFs] at hb ⊢
    exact ⟨iht k hb.1, ihb (k + 1) hb.2⟩
  | forallE ty b iht ihb =>
    intro k hb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true, replFs] at hb ⊢
    exact ⟨iht k hb.1, ihb (k + 1) hb.2⟩
  | letE ty v b iht ihv ihb =>
    intro k hb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true, replFs] at hb ⊢
    exact ⟨⟨iht k hb.1.1, ihv k hb.1.2⟩, ihb (k + 1) hb.2⟩
  | proj _ _ e ih =>
    intro k hb
    simp only [Expr.looseBVarsBounded, replFs] at hb ⊢
    exact ih k hb

theorem replFs_mkAppN (σ : List (Nat × Expr)) : ∀ (xs : List Expr) (f : Expr),
    replFs σ (Expr.mkAppN f xs) = Expr.mkAppN (replFs σ f) (xs.map (replFs σ))
  | [], _ => rfl
  | x :: xs, f => by
    rw [Expr.mkAppN, replFs_mkAppN σ xs, List.map_cons, Expr.mkAppN]; rfl

/-- Substitution commutes with the instantiation of a node without free variables. -/
theorem replFs_instantiateList {σ : List (Nat × Expr)}
    (hσ : ∀ p ∈ σ, p.2.looseBVarsBounded 0 = true)
    {vs : List Expr} (hvs : ∀ x ∈ vs, x.looseBVarsBounded 0 = true) :
    ∀ (e : Expr) (k : Nat), e.hasFvar = false →
      replFs σ (e.instantiateList vs k) = e.instantiateList (vs.map (replFs σ)) k := by
  intro e
  induction e with
  | bvar j =>
    intro k _
    by_cases hjk : j < k
    · simp [Expr.instantiateList, hjk, replFs]
    · by_cases hlt : j - k < vs.length
      · have h1 : vs[j - k]? = some vs[j - k] := List.getElem?_eq_getElem hlt
        have h2 : (vs.map (replFs σ))[j - k]? = some (replFs σ vs[j - k]) := by
          rw [List.getElem?_map, h1]; rfl
        have hc := hvs _ (List.getElem_mem hlt)
        rw [instantiateList_bvar_of_get (by omega) h1 hc,
          instantiateList_bvar_of_get (by omega) h2 (replFs_bounded hσ _ 0 hc)]
      · rw [Expr.instantiateList, Expr.instantiateList]
        simp [hjk, hlt, replFs]
  | fvar _ _ => intro k h; simp [Expr.hasFvar] at h
  | sort _ => intro k _; simp [Expr.instantiateList, replFs]
  | const _ _ => intro k _; simp [Expr.instantiateList, replFs]
  | lit _ => intro k _; simp [Expr.instantiateList, replFs]
  | app f x ihf ihx =>
    intro k h
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiateList, replFs, ihf k h.1, ihx k h.2]
  | lam ty b iht ihb =>
    intro k h
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiateList, replFs, iht k h.1, ihb (k + 1) h.2]
  | forallE ty b iht ihb =>
    intro k h
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiateList, replFs, iht k h.1, ihb (k + 1) h.2]
  | letE ty v b iht ihv ihb =>
    intro k h
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiateList, replFs, iht k h.1.1, ihv k h.1.2, ihb (k + 1) h.2]
  | proj _ _ e ih =>
    intro k h
    simp only [Expr.hasFvar] at h
    simp only [Expr.instantiateList, replFs, ih k h]

theorem replFs_clos {σ : List (Nat × Expr)} (hσ : ∀ p ∈ σ, p.2.looseBVarsBounded 0 = true)
    {e : Expr} (i : Inst) {vs : List Expr} (hF : e.hasFvar = false)
    (hvs : ∀ x ∈ vs, x.looseBVarsBounded 0 = true) :
    replFs σ (clos e i vs) = clos e i (vs.map (replFs σ)) := by
  rw [clos, clos]
  exact replFs_instantiateList hσ hvs _ 0 (by rw [Expr.hasFvar_instantiateLevelParams]; exact hF)

/-- **The leaves of a substituted term**: a leaf of the term at an unsubstituted level, or a
leaf of an entry. -/
theorem fvarLeaves_replFs {σ : List (Nat × Expr)} {D : Nat} (hk : KOk σ D) :
    ∀ (e : Expr), Expr.WScoped D e → ∀ x ∈ (replFs σ e).fvarLeaves,
      (x ∈ e.fvarLeaves ∧ look σ x.1 = none) ∨ ∃ p ∈ σ, x ∈ p.2.fvarLeaves := by
  intro e
  induction e with
  | fvar idx ty =>
    intro hw x hx
    simp only [Expr.WScoped] at hw
    cases h : look σ idx with
    | some a =>
      simp only [replFs, h, Option.getD_some] at hx
      exact Or.inr ⟨_, look_mem h, hx⟩
    | none =>
      simp only [replFs, h, Option.getD_none] at hx
      refine Or.inl ⟨hx, ?_⟩
      simp only [Expr.fvarLeaves, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact h
      · exact hk idx hw.1 h _ (Nat.le_of_lt (Expr.WScoped_leaves ty hw.2 x hx).1)
  | bvar _ => intro _ x hx; simp [replFs, Expr.fvarLeaves] at hx
  | sort _ => intro _ x hx; simp [replFs, Expr.fvarLeaves] at hx
  | const _ _ => intro _ x hx; simp [replFs, Expr.fvarLeaves] at hx
  | lit _ => intro _ x hx; simp [replFs, Expr.fvarLeaves] at hx
  | app f a ihf iha =>
    intro hw x hx
    simp only [Expr.WScoped] at hw
    simp only [replFs, Expr.fvarLeaves, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact (ihf hw.1 x hx).imp (fun h => ⟨Or.inl h.1, h.2⟩) id
    · exact (iha hw.2 x hx).imp (fun h => ⟨Or.inr h.1, h.2⟩) id
  | lam ty b iht ihb =>
    intro hw x hx
    simp only [Expr.WScoped] at hw
    simp only [replFs, Expr.fvarLeaves, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact (iht hw.1 x hx).imp (fun h => ⟨Or.inl h.1, h.2⟩) id
    · exact (ihb hw.2 x hx).imp (fun h => ⟨Or.inr h.1, h.2⟩) id
  | forallE ty b iht ihb =>
    intro hw x hx
    simp only [Expr.WScoped] at hw
    simp only [replFs, Expr.fvarLeaves, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact (iht hw.1 x hx).imp (fun h => ⟨Or.inl h.1, h.2⟩) id
    · exact (ihb hw.2 x hx).imp (fun h => ⟨Or.inr h.1, h.2⟩) id
  | letE ty v b iht ihv ihb =>
    intro hw x hx
    simp only [Expr.WScoped] at hw
    simp only [replFs, Expr.fvarLeaves, List.mem_append] at hx ⊢
    rcases hx with (hx | hx) | hx
    · exact (iht hw.1 x hx).imp (fun h => ⟨Or.inl (Or.inl h.1), h.2⟩) id
    · exact (ihv hw.2.1 x hx).imp (fun h => ⟨Or.inl (Or.inr h.1), h.2⟩) id
    · exact (ihb hw.2.2 x hx).imp (fun h => ⟨Or.inr h.1, h.2⟩) id
  | proj _ _ e ih =>
    intro hw x hx
    simp only [Expr.WScoped] at hw
    simp only [replFs, Expr.fvarLeaves] at hx ⊢
    exact ih hw x hx

/-! ## Values -/

mutual
/-- **Simultaneous `subst`**: every variable with an entry in `σ` replaced by it, without
reduction. -/
def substVs (σ : List (Nat × Val)) : Val → Val
  | .dummy => .dummy
  | .sort u => .sort u
  | .lit x => .lit x
  | .const c us => .const c us
  | .var l' ty => (look σ l').getD (.var l' ty)
  | .lam ty b i env => .lam ty b i (substVss σ env)
  | .pi ty b i env => .pi ty b i (substVss σ env)
  | .app h args => mkApp (substVs σ h) (substVss σ args)
  | .proj s i v => .proj s i (substVs σ v)
  | .thunk e i env => .thunk e i (substVss σ env)
/-- Simultaneous `subst` on a list. -/
def substVss (σ : List (Nat × Val)) : List Val → List Val
  | [] => []
  | v :: vs => substVs σ v :: substVss σ vs
end

theorem substVss_eq_map (σ : List (Nat × Val)) : ∀ vs : List Val,
    substVss σ vs = vs.map (substVs σ)
  | [] => rfl
  | v :: vs => by rw [substVss, substVss_eq_map σ vs]; rfl

/-- The readbacks of the entries. -/
def rbσ (σ : List (Nat × Val)) : List (Nat × Expr) := σ.map fun p => (p.1, p.2.rb)

theorem rbσ_cons (l : Nat) (a : Val) (σ : List (Nat × Val)) :
    rbσ ((l, a) :: σ) = (l, a.rb) :: rbσ σ := rfl

theorem rbσ_closed {σ : List (Nat × Val)} (h : ∀ p ∈ σ, p.2.WF) :
    ∀ p ∈ rbσ σ, p.2.looseBVarsBounded 0 = true := by
  intro p hp
  rw [rbσ, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact Val.rb_closed q.2 (h q hq)

/-- What simultaneous substitution keeps. -/
structure SubstsOk (env : Env) (d : Nat) (σ : List (Nat × Val)) (v : Val) : Prop where
  rb : (substVs σ v).rb = replFs (rbσ σ) v.rb
  wf : (substVs σ v).WF
  nd : v.isDummy = false → (substVs σ v).isDummy = false
  res : (substVs σ v).Res env
  below : (substVs σ v).Below d

/-- The same for a list. -/
structure SubstsOks (env : Env) (d : Nat) (σ : List (Nat × Val)) (vs : List Val) : Prop where
  rb : rbs (substVss σ vs) = (rbs vs).map (replFs (rbσ σ))
  wf : WFs (substVss σ vs)
  nd : ∀ x ∈ vs, x.isDummy = false → (substVs σ x).isDummy = false
  res : Ress env (substVss σ vs)
  below : Belows d (substVss σ vs)

theorem SubstsOk.of_eq {env : Env} {d : Nat} {σ : List (Nat × Val)} {v r : Val}
    (e : substVs σ v = r) (rb : r.rb = replFs (rbσ σ) v.rb) (wf : r.WF)
    (nd : v.isDummy = false → r.isDummy = false) (res : r.Res env) (below : r.Below d) :
    SubstsOk env d σ v := by
  subst e; exact ⟨rb, wf, nd, res, below⟩

theorem Covers.substVss {σ : List (Nat × Val)} {e : Expr} {vs : List Val} (h : Covers e vs)
    (hnd : ∀ x ∈ vs, x.isDummy = false → (substVs σ x).isDummy = false) :
    Covers e (NM.substVss σ vs) := by
  intro i hi
  obtain ⟨v, hv, hd⟩ := h i hi
  exact ⟨substVs σ v, by rw [substVss_eq_map, List.getElem?_map, hv]; rfl,
    hnd v (List.mem_of_getElem? hv) hd⟩

section
variable {env : Env} {D d : Nat} {σ : List (Nat × Val)}

mutual
theorem Val.substsOk (hσ : ∀ p ∈ σ, p.2.GoodAt env d) (hc : Cov σ D d) :
    ∀ (v : Val), v.WF → v.Res env → v.Below D → SubstsOk env d σ v
  | .dummy, _, _, _ =>
    SubstsOk.of_eq (r := .dummy) (by rw [substVs]) rfl trivial (fun h => h) trivial trivial
  | .sort u, _, _, _ =>
    SubstsOk.of_eq (r := .sort u) (by rw [substVs]) rfl trivial (fun h => h) trivial trivial
  | .lit x, _, hr, _ =>
    SubstsOk.of_eq (r := .lit x) (by rw [substVs]) rfl trivial (fun h => h) hr trivial
  | .const c us, _, hr, _ =>
    SubstsOk.of_eq (r := .const c us) (by rw [substVs]) rfl trivial (fun h => h) hr trivial
  | .var l' ty, hw, hr, hb => by
    rw [Val.Below] at hb
    cases h : look σ l' with
    | some a =>
      have ha := hσ _ (look_mem h)
      have e : substVs σ (Val.var l' ty) = a := by simp [substVs, h]
      have e2 : look (rbσ σ) l' = some a.rb := by rw [rbσ, look_map, h]; rfl
      exact SubstsOk.of_eq e (by simp [Val.rb, replFs, e2]) ha.wf (fun _ => ha.nd) ha.res ha.below
    | none =>
      have e : substVs σ (Val.var l' ty) = .var l' ty := by simp [substVs, h]
      have e2 : look (rbσ σ) l' = none := by rw [rbσ, look_map, h]; rfl
      refine SubstsOk.of_eq e (by simp [Val.rb, replFs, e2]) hw (fun h => h) hr ?_
      rw [Val.Below]
      rcases hc l' hb.1 with h1 | ⟨a, h1⟩
      · exact ⟨h1, hb.2⟩
      · rw [h] at h1; exact nomatch h1
  | .lam ty b i slots, hw, hr, hb => by
    rw [Val.WF] at hw
    rw [Val.Res] at hr
    rw [Val.Below] at hb
    have ih := substssOk hσ hc slots hw.2 hr.2 hb.2
    refine SubstsOk.of_eq (by rw [substVs]) ?_ ?_ (fun _ => rfl) ?_ ?_
    · rw [Val.rb, Val.rb, ih.rb]
      exact (replFs_clos (rbσ_closed fun p hp => (hσ p hp).wf) i hb.1
        (rbs_closed slots hw.2)).symm
    · rw [Val.WF]; exact ⟨hw.1.substVss ih.nd, ih.wf⟩
    · rw [Val.Res]; exact ⟨hr.1, ih.res⟩
    · rw [Val.Below]; exact ⟨hb.1, ih.below⟩
  | .pi ty b i slots, hw, hr, hb => by
    rw [Val.WF] at hw
    rw [Val.Res] at hr
    rw [Val.Below] at hb
    have ih := substssOk hσ hc slots hw.2 hr.2 hb.2
    refine SubstsOk.of_eq (by rw [substVs]) ?_ ?_ (fun _ => rfl) ?_ ?_
    · rw [Val.rb, Val.rb, ih.rb]
      exact (replFs_clos (rbσ_closed fun p hp => (hσ p hp).wf) i hb.1
        (rbs_closed slots hw.2)).symm
    · rw [Val.WF]; exact ⟨hw.1.substVss ih.nd, ih.wf⟩
    · rw [Val.Res]; exact ⟨hr.1, ih.res⟩
    · rw [Val.Below]; exact ⟨hb.1, ih.below⟩
  | .thunk e i slots, hw, hr, hb => by
    rw [Val.WF] at hw
    rw [Val.Res] at hr
    rw [Val.Below] at hb
    have ih := substssOk hσ hc slots hw.2 hr.2 hb.2
    refine SubstsOk.of_eq (by rw [substVs]) ?_ ?_ (fun _ => rfl) ?_ ?_
    · rw [Val.rb, Val.rb, ih.rb]
      exact (replFs_clos (rbσ_closed fun p hp => (hσ p hp).wf) i hb.1
        (rbs_closed slots hw.2)).symm
    · rw [Val.WF]; exact ⟨hw.1.substVss ih.nd, ih.wf⟩
    · rw [Val.Res]; exact ⟨hr.1, ih.res⟩
    · rw [Val.Below]; exact ⟨hb.1, ih.below⟩
  | .app h args, hw, hr, hb => by
    rw [Val.WF] at hw
    rw [Val.Res] at hr
    rw [Val.Below] at hb
    have ihh := Val.substsOk hσ hc h hw.1.1 hr.1 hb.1
    have ih := substssOk hσ hc args hw.1.2 hr.2 hb.2
    have hnd : ∀ x ∈ substVss σ args, x.isDummy = false := by
      intro x hx
      rw [substVss_eq_map, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact ih.nd y hy (hw.2.2 y hy)
    refine SubstsOk.of_eq (by rw [substVs]) ?_ (WF_mkApp ihh.wf (ihh.nd hw.2.1) ih.wf hnd)
      (fun _ => isDummy_mkApp (ihh.nd hw.2.1)) (Res_mkApp ihh.res ih.res)
      (Below_mkApp ihh.below ih.below)
    rw [rb_mkApp, ihh.rb, ih.rb, Val.rb, replFs_mkAppN]
  | .proj s j v, hw, hr, hb => by
    rw [Val.WF] at hw
    rw [Val.Res] at hr
    rw [Val.Below] at hb
    have ih := Val.substsOk hσ hc v hw.1 hr.2 hb
    refine SubstsOk.of_eq (by rw [substVs]) (by rw [Val.rb, Val.rb, ih.rb, replFs]) ?_
      (fun _ => rfl) ?_ ?_
    · rw [Val.WF]; exact ⟨ih.wf, ih.nd hw.2⟩
    · rw [Val.Res]; exact ⟨hr.1, ih.res⟩
    · rw [Val.Below]; exact ih.below
theorem substssOk (hσ : ∀ p ∈ σ, p.2.GoodAt env d) (hc : Cov σ D d) :
    ∀ (vs : List Val), WFs vs → Ress env vs → Belows D vs → SubstsOks env d σ vs
  | [], _, _, _ => ⟨rfl, trivial, fun _ hx => (nomatch hx), trivial, trivial⟩
  | v :: vs, hw, hr, hb => by
    rw [WFs] at hw
    rw [Ress] at hr
    rw [Belows] at hb
    have ihv := Val.substsOk hσ hc v hw.1 hr.1 hb.1
    have ih := substssOk hσ hc vs hw.2 hr.2 hb.2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [substVss, rbs, rbs, ihv.rb, ih.rb, List.map_cons]
    · rw [substVss, WFs]; exact ⟨ihv.wf, ih.wf⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ihv.nd
      · exact ih.nd x hx
    · rw [substVss, Ress]; exact ⟨ihv.res, ih.res⟩
    · rw [substVss, Belows]; exact ⟨ihv.below, ih.below⟩
end

/-- **The readback of simultaneous `subst` is the simultaneous substitution of the readbacks,
syntactically**, and the side conditions hold at the entries' depth. -/
theorem Val.substs_good {v : Val} (hσ : ∀ p ∈ σ, p.2.GoodAt env d) (hc : Cov σ D d)
    (hv : v.GoodAt env D) :
    (substVs σ v).rb = replFs (rbσ σ) v.rb ∧ (substVs σ v).GoodAt env d := by
  have h := Val.substsOk hσ hc v hv.wf hv.res hv.below
  exact ⟨h.rb, ⟨h.wf, h.nd hv.nd, h.res⟩, h.below⟩

end

/-! ## The model side -/

universe w
variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {φ : Name → Nat} {d l : Nat}

/-- **The valuation updated at every level of `σ` at once**, by the entries' values at the
old valuation. -/
noncomputable def updS (M : Name → List Nat → V) (φ : Name → Nat) (σv : Nat → V) (σ : List (Nat × Expr)) :
    Nat → V :=
  fun lv => match look σ lv with
    | some a => Sem.eval M φ σv ρ₀ a
    | none => σv lv

theorem updS_nil (σv : Nat → V) : updS M φ σv [] = σv := rfl

theorem updS_cons (σv : Nat → V) (l : Nat) (a : Expr) (σ : List (Nat × Expr)) :
    updS M φ σv ((l, a) :: σ) = setF (updS M φ σv σ) l (Sem.eval M φ σv ρ₀ a) := by
  funext lv
  by_cases h : lv = l <;> simp [updS, look, setF, h]

/-- **Simultaneous substitution is an update of the valuation.** -/
theorem eval_replFs {σ : List (Nat × Expr)} (hσ : ∀ p ∈ σ, p.2.looseBVarsBounded 0 = true)
    (σv : Nat → V) : ∀ (e : Expr) (ρ : BVarIdx → V),
      Sem.eval M φ σv ρ (replFs σ e) = Sem.eval M φ (updS M φ σv σ) ρ e := by
  intro e
  induction e with
  | bvar i => intro ρ; rfl
  | fvar idx ty =>
    intro ρ
    cases h : look σ idx with
    | none => simp [replFs, updS, h]
    | some a =>
      simp only [replFs, h, Option.getD_some, eval_fvar, updS]
      exact eval_closed (hσ _ (look_mem h)) ρ ρ₀
  | sort | const => intro _; rfl
  | lit x => intro _; cases x <;> rfl
  | app f a ihf iha => intro ρ; simp only [replFs, eval_app, ihf, iha]
  | lam ty b iht ihb =>
    intro ρ; simp only [replFs, eval_lam, iht]; congr 1; funext y; exact ihb _
  | forallE ty b iht ihb =>
    intro ρ; simp only [replFs, eval_forallE, iht]; congr 1; funext y; exact ihb _
  | letE ty v b _ ihv ihb =>
    intro ρ; simp only [replFs, eval_letE, ihv]; exact ihb _
  | proj s i e ih => intro ρ; simp only [replFs, eval_proj, ih]

/-- The same for the grading. -/
theorem WD_replFs {σ : List (Nat × Expr)} (hσ : ∀ p ∈ σ, p.2.looseBVarsBounded 0 = true)
    (σv : Nat → V) (hw : ∀ p ∈ σ, WellDenoted M φ σv ρ₀ p.2) : ∀ (e : Expr) (ρ : BVarIdx → V),
      (WellDenoted M φ σv ρ (replFs σ e) ↔ WellDenoted M φ (updS M φ σv σ) ρ e) := by
  intro e
  induction e with
  | bvar i => intro _; simp [replFs]
  | fvar idx ty =>
    intro ρ
    cases h : look σ idx with
    | none => simp [replFs, h]
    | some a =>
      simp only [replFs, h, Option.getD_some, WD_fvar, iff_true]
      exact (WD_closed (hσ _ (look_mem h)) ρ ρ₀).mpr (hw _ (look_mem h))
  | sort | const => intro _; simp [replFs]
  | lit x => intro _; cases x <;> simp [replFs]
  | app f a ihf iha =>
    intro ρ
    simp only [replFs, WD_app, ihf, iha, eval_replFs hσ]
  | lam ty b iht ihb =>
    intro ρ
    simp only [replFs, WD_lam, iht, eval_replFs hσ]
    exact and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun y => imp_congr Iff.rfl (ihb _)))
  | forallE ty b iht ihb =>
    intro ρ
    simp only [replFs, WD_forallE, iht, eval_replFs hσ]
    exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr
      (forall_congr' fun y => imp_congr Iff.rfl (ihb _)) Iff.rfl))
  | letE ty v b _ ihv ihb =>
    intro ρ
    simp only [replFs, WD_letE, ihv, eval_replFs hσ]
    exact and_congr Iff.rfl (ihb _)
  | proj s i e ih =>
    intro ρ
    simp only [replFs, WD_proj, ih, eval_replFs hσ]

/-! ## The typing rule at a λ-type with pending arguments -/

theorem replFs_lam (σ : List (Nat × Expr)) (ty b : Expr) :
    replFs σ (.lam ty b) = .lam (replFs σ ty) (replFs σ b) := by rw [replFs]

/-- **What the walk knows of a λ-type with pending arguments.**  `L` is the ROOT (a λ typed at
its canonical variables), `σ` the arguments already supplied, by level; the subject `e` equals
`replFs σ L` (a separate `SameSem`).  The root's leaves are placed at the valuation updated by
the arguments' values; the arguments are graded; their leaves, and the root's unsubstituted
ones, are the subject's. -/
def PSem (M : Name → List Nat → V) (φ : Name → Nat) (d : Nat) (e L : Expr)
    (σ : List (Nat × Expr)) : Prop :=
  Sem.Frame d e →
    L.looseBVarsBounded 0 = true ∧ Expr.LeavesBounded L ∧
    (∀ p ∈ σ, Sem.Frame d p.2 ∧ LeavesSub p.2 e) ∧
    (∀ x ∈ L.fvarLeaves, look σ x.1 = none → x ∈ e.fvarLeaves) ∧
    ∀ σv : Nat → V, FvarsOk M φ σv e →
      FvarsOk M φ (updS M φ σv σ) L ∧ ∀ p ∈ σ, WellDenoted M φ σv ρ₀ p.2

/-- No pending argument: the claim of a λ-type. -/
theorem PSem.of_same {e L : Expr} (h : SameSem M φ d e L) : PSem M φ d e L [] := by
  intro hfr
  obtain ⟨hfl, hsub, -⟩ := h hfr
  refine ⟨hfl.2.1, hfl.2.2, ?_, fun x hx _ => hsub x hx, fun σv hσ => ⟨?_, ?_⟩⟩
  · intro p hp; cases hp
  · rw [updS_nil]; exact hσ.of_subset hsub
  · intro p hp; cases hp

/-- What the two rules share. -/
theorem app_lam_opens {f a ty b : Expr} {σ : List (Nat × Expr)}
    (h : SameSem M φ d f (replFs σ (.lam ty b))) (hP : PSem M φ d f (.lam ty b) σ)
    (hwl : Expr.WScoped l (.lam ty b)) (hc : ChkSem M φ d a (replFs σ ty))
    (hfr : Sem.Frame d (.app f a)) :
    Sem.Frame (l + 1) (b.instantiate1 (.fvar l ty)) ∧
      (∀ p ∈ (l, a) :: σ, Sem.Frame d p.2 ∧ LeavesSub p.2 (.app f a)) ∧
      (∀ x ∈ (b.instantiate1 (.fvar l ty)).fvarLeaves, look ((l, a) :: σ) x.1 = none →
        x ∈ (Expr.app f a).fvarLeaves) ∧
      ∀ σv : Nat → V, FvarsOk M φ σv (.app f a) →
        WellDenoted M φ σv ρ₀ (.app f a) ∧
        (∀ p ∈ (l, a) :: σ, WellDenoted M φ σv ρ₀ p.2) ∧
        FvarsOk M φ (updS M φ σv ((l, a) :: σ)) (b.instantiate1 (.fvar l ty)) ∧
        Sem.eval M φ σv ρ₀ (.app f a) =
          Sem.eval M φ (updS M φ σv ((l, a) :: σ)) ρ₀ (b.instantiate1 (.fvar l ty)) := by
  obtain ⟨hff, hfa⟩ := Frame.app hfr
  obtain ⟨hfl, hsubl, hX⟩ := h hff
  obtain ⟨hLb, hLL, hσF, hLs, hPv⟩ := hP hff
  have hcl : ∀ p ∈ σ, p.2.looseBVarsBounded 0 = true := fun p hp => (hσF p hp).1.2.1
  have hfl' := hfl
  have hsubl' := hsubl
  rw [replFs_lam] at hfl' hsubl'
  obtain ⟨hfty', -, -, -, hsty', -⟩ := Frame.binder (Or.inl rfl) hfl'
  obtain ⟨hfty, hwb, hbb, hLbb, hsty, hsb⟩ :=
    Frame.binder (Or.inl rfl) (⟨hwl, hLb, hLL⟩ : Sem.Frame l (.lam ty b))
  refine ⟨Frame.open hfty hwb hbb hLbb, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨hfa, LeavesSub.app_arg⟩
    · exact ⟨(hσF p hp).1, fun x hx => LeavesSub.app_fn x ((hσF p hp).2 x hx)⟩
  · intro x hx hlook
    rw [look] at hlook
    split at hlook
    · exact nomatch hlook
    rename_i hne
    rcases Expr.fvarLeaves_instantiate1 b 0 hx with h2 | h2
    · exact LeavesSub.app_fn x (hLs x (hsb x h2) hlook)
    · rw [Expr.fvarLeaves] at h2
      rcases List.mem_cons.mp h2 with rfl | h3
      · exact absurd rfl hne
      · exact LeavesSub.app_fn x (hLs x (hsty x h3) hlook)
  · intro σv hσ
    have hσf := hσ.of_subset LeavesSub.app_fn
    obtain ⟨hwe, hwlam', heq⟩ := hX σv hσf
    obtain ⟨hokL, hwdσ⟩ := hPv σv hσf
    have hwlam := (WD_replFs hcl σv hwdσ (.lam ty b) ρ₀).mp hwlam'
    rw [WD_lam] at hwlam
    obtain ⟨hwty, hTty, -⟩ := hwlam
    have hwlam2 := hwlam'
    rw [replFs_lam, WD_lam] at hwlam2
    have hety : Sem.eval M φ σv ρ₀ (replFs σ ty) = Sem.eval M φ (updS M φ σv σ) ρ₀ ty :=
      eval_replFs hcl σv ty ρ₀
    obtain ⟨hwa, hma⟩ := hc hfa hfty' σv (hσ.of_subset LeavesSub.app_arg)
      ((hσf.of_subset hsubl').of_subset hsty') ⟨hwlam2.1, hwlam2.2.1⟩
    rw [hety] at hma
    have hwd' : ∀ p ∈ (l, a) :: σ, WellDenoted M φ σv ρ₀ p.2 := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hwa
      · exact hwdσ p hp
    refine ⟨?_, hwd', ?_, ?_⟩
    · rw [WD_app]; refine ⟨hwe, hwa, ?_⟩
      rw [heq, eval_replFs hcl σv, eval_lam]; exact appliesTo_lamV hTty hma
    · rw [updS_cons]
      exact FvarsOk.open (hokL.of_subset hsty) (hokL.of_subset hsb) hfty.1 hwb hma ⟨hwty, hTty⟩
    · rw [eval_app, heq, eval_replFs hcl σv, eval_lam, app_lamV hma, updS_cons,
        eval_open hwb.fvarsBelow]

/-- **The type of a λ with pending arguments, applied: one simultaneous substitution.**  The
subject `f` equals the root `λ ty. b` under the pending arguments `σ`; the root is in scope at
`l`; its body, opened at the variable of level `l`, has the type `T` at depth `l + 1`; the
argument checks against the domain under the pending arguments.  Then `f a` has the type `T`
with `σ` and `l := a` substituted at once. -/
theorem Infer.app_lam_substs {f a ty b T : Expr} {σ : List (Nat × Expr)}
    (h : SameSem M φ d f (replFs σ (.lam ty b))) (hP : PSem M φ d f (.lam ty b) σ)
    (hwl : Expr.WScoped l (.lam ty b)) (hc : ChkSem M φ d a (replFs σ ty))
    (hb : InferSemFull M φ (l + 1) (b.instantiate1 (.fvar l ty)) T)
    (hk : KOk ((l, a) :: σ) (l + 1)) (hws : Expr.WScoped d (replFs ((l, a) :: σ) T)) :
    InferSemFull M φ d (.app f a) (replFs ((l, a) :: σ) T) := by
  intro hfr
  obtain ⟨hop, hσF, hlv, hsem⟩ := app_lam_opens h hP hwl hc hfr
  obtain ⟨hFT, hsubT, hrow⟩ := hb hop
  have hcl : ∀ p ∈ (l, a) :: σ, p.2.looseBVarsBounded 0 = true := fun p hp => (hσF p hp).1.2.1
  have hleaves := fvarLeaves_replFs hk T hFT.1
  refine ⟨⟨hws, replFs_bounded hcl T 0 hFT.2.1, fun x hx => ?_⟩, fun x hx => ?_, fun σv hσ => ?_⟩
  · rcases hleaves x hx with h1 | ⟨p, hp, h1⟩
    · exact hFT.2.2 x h1.1
    · exact (hσF p hp).1.2.2 x h1
  · rcases hleaves x hx with h1 | ⟨p, hp, h1⟩
    · exact hlv x (hsubT x h1.1) h1.2
    · exact (hσF p hp).2 x h1
  · obtain ⟨hwapp, hwd, hσ', heq⟩ := hsem σv hσ
    obtain ⟨-, r2, r3⟩ := hrow _ hσ'
    refine ⟨hwapp, ⟨(WD_replFs hcl σv hwd T ρ₀).mpr r2.1, ?_⟩, ?_⟩
    · rw [eval_replFs hcl σv]; exact r2.2
    · rw [heq, eval_replFs hcl σv]; exact r3

/-- The same where the root body's type is that of a λ-closure: the application equals that
closure under the pending arguments, and it is the new root. -/
theorem SameSem.app_lam_substs {f a ty b L : Expr} {σ : List (Nat × Expr)}
    (h : SameSem M φ d f (replFs σ (.lam ty b))) (hP : PSem M φ d f (.lam ty b) σ)
    (hwl : Expr.WScoped l (.lam ty b)) (hc : ChkSem M φ d a (replFs σ ty))
    (hb : SameSem M φ (l + 1) (b.instantiate1 (.fvar l ty)) L)
    (hk : KOk ((l, a) :: σ) (l + 1)) (hws : Expr.WScoped d (replFs ((l, a) :: σ) L)) :
    SameSem M φ d (.app f a) (replFs ((l, a) :: σ) L) ∧
      PSem M φ d (.app f a) L ((l, a) :: σ) := by
  refine ⟨fun hfr => ?_, fun hfr => ?_⟩
  · obtain ⟨hop, hσF, hlv, hsem⟩ := app_lam_opens h hP hwl hc hfr
    obtain ⟨hFL, hsubL, hrow⟩ := hb hop
    have hcl : ∀ p ∈ (l, a) :: σ, p.2.looseBVarsBounded 0 = true :=
      fun p hp => (hσF p hp).1.2.1
    have hleaves := fvarLeaves_replFs hk L hFL.1
    refine ⟨⟨hws, replFs_bounded hcl L 0 hFL.2.1, fun x hx => ?_⟩, fun x hx => ?_,
      fun σv hσ => ?_⟩
    · rcases hleaves x hx with h1 | ⟨p, hp, h1⟩
      · exact hFL.2.2 x h1.1
      · exact (hσF p hp).1.2.2 x h1
    · rcases hleaves x hx with h1 | ⟨p, hp, h1⟩
      · exact hlv x (hsubL x h1.1) h1.2
      · exact (hσF p hp).2 x h1
    · obtain ⟨hwapp, hwd, hσ', heq⟩ := hsem σv hσ
      obtain ⟨-, r2, r3⟩ := hrow _ hσ'
      refine ⟨hwapp, (WD_replFs hcl σv hwd L ρ₀).mpr r2, ?_⟩
      rw [heq, eval_replFs hcl σv]; exact r3
  · obtain ⟨hop, hσF, hlv, hsem⟩ := app_lam_opens h hP hwl hc hfr
    obtain ⟨hFL, hsubL, -⟩ := hb hop
    refine ⟨hFL.2.1, hFL.2.2, hσF, fun x hx hl => hlv x (hsubL x hx) hl, fun σv hσ => ?_⟩
    obtain ⟨-, hwd, hσ', -⟩ := hsem σv hσ
    exact ⟨hσ'.of_subset hsubL, hwd⟩

end NM

#print axioms NM.Val.substs_good
#print axioms NM.Infer.app_lam_substs
#print axioms NM.SameSem.app_lam_substs
