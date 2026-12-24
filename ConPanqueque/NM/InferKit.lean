import ConPanqueque.NM.Depth
import ConLeche.Model.Rules.InferSoundG

/-!
# NM/InferKit: the model side of the machine's typing rules

con-leche's `Infer.*_sound` lemmas give every rule the machine runs a membership row with an
`Expr` for the type.  Two of the machine's steps have no such type at hand:

* the type of a λ-closure is the "type value" `lamTy` (PROTOTYPE-SPEC's `V_LAMTY`), whose
  codomain the machine does not build;
* an application whose head is a λ (a β-redex in a term) is typed by typing the body with the
  argument bound, not by substituting into a codomain.

So next to membership (`InferSemFull`) the proof carries three claims, all about `eval` and
`WellDenoted` only:

* `GradedSem d e` — `e` is graded wherever its leaves are placed;
* `SameSem d e e'` — `e` and `e'` are graded and have the same value, UNCONDITIONALLY (the
  point included; this is what β and ζ give once the argument is known to lie in the domain,
  where `Red.beta_sound` must exclude the point);
* `ChkSem d e A` — `e` CHECKS against `A`: wherever `A` is a graded type, `e` is graded and
  lies in it (the bidirectional reading of the application rule's premise; a λ checks against
  a `∀` without a `∀` being built for it, `ChkSem.lam`).

Every lemma is at one `(φ, d)`, as con-leche's are.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules

universe w
variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {φ : Name → Nat} {d : Nat}

/-- The subject is graded wherever its leaves are placed. -/
def GradedSem (M : Name → List Nat → V) (φ : Name → Nat) (d : Nat) (e : Expr) : Prop :=
  Sem.Frame d e → ∀ σ : Nat → V, FvarsOk M φ σ e → WellDenoted M φ σ ρ₀ e

/-- Both graded, and the same value, the point included. -/
def SameSem (M : Name → List Nat → V) (φ : Name → Nat) (d : Nat) (e e' : Expr) : Prop :=
  Sem.Frame d e → Sem.Frame d e' ∧ LeavesSub e' e ∧
    ∀ σ : Nat → V, FvarsOk M φ σ e →
      WellDenoted M φ σ ρ₀ e ∧ WellDenoted M φ σ ρ₀ e' ∧ Sem.eval M φ σ ρ₀ e = Sem.eval M φ σ ρ₀ e'

/-- **Checking**: wherever the type is a graded type, the subject is graded and lies in it. -/
def ChkSem (M : Name → List Nat → V) (φ : Name → Nat) (d : Nat) (e A : Expr) : Prop :=
  Sem.Frame d e → Sem.Frame d A → ∀ σ : Nat → V, FvarsOk M φ σ e → FvarsOk M φ σ A →
    WellDenotedTy M φ σ ρ₀ A →
    WellDenoted M φ σ ρ₀ e ∧ Sem.eval M φ σ ρ₀ e ∈ˢ Sem.eval M φ σ ρ₀ A

theorem InferSemFull.graded {e t : Expr} (h : InferSemFull M φ d e t) : GradedSem M φ d e :=
  fun hf σ hσ => ((h hf).2.2 σ hσ).1

theorem SameSem.graded {e e' : Expr} (h : SameSem M φ d e e') : GradedSem M φ d e :=
  fun hf σ hσ => ((h hf).2.2 σ hσ).1

theorem GradedSem.same {e : Expr} (h : GradedSem M φ d e) : SameSem M φ d e e :=
  fun hf => ⟨hf, fun _ hl => hl, fun σ hσ => ⟨h hf σ hσ, h hf σ hσ, rfl⟩⟩

theorem SameSem.trans {a b c : Expr} (h1 : SameSem M φ d a b) (h2 : SameSem M φ d b c) :
    SameSem M φ d a c := by
  intro hf
  obtain ⟨hfb, hsub, hX⟩ := h1 hf
  obtain ⟨hfc, hsub2, hY⟩ := h2 hfb
  refine ⟨hfc, LeavesSub.trans hsub2 hsub, fun σ hσ => ?_⟩
  obtain ⟨x1, -, x3⟩ := hX σ hσ
  obtain ⟨-, y2, y3⟩ := hY σ (hσ.of_subset hsub)
  exact ⟨x1, y2, x3.trans y3⟩

/-- Membership moves back along an unconditional equality of subjects. -/
theorem SameSem.infer {e e' t : Expr} (h : SameSem M φ d e e') (h2 : InferSemFull M φ d e' t) :
    InferSemFull M φ d e t := by
  intro hf
  obtain ⟨hf', hsub, hX⟩ := h hf
  obtain ⟨hft, hsub2, hY⟩ := h2 hf'
  refine ⟨hft, LeavesSub.trans hsub2 hsub, fun σ hσ => ?_⟩
  obtain ⟨x1, -, x3⟩ := hX σ hσ
  obtain ⟨-, y2, y3⟩ := hY σ (hσ.of_subset hsub)
  exact ⟨x1, y2, by rw [x3]; exact y3⟩

theorem SameSem.chk {e e' A : Expr} (h : SameSem M φ d e e') (h2 : ChkSem M φ d e' A) :
    ChkSem M φ d e A := by
  intro hf hfA σ hσ hσA hA
  obtain ⟨hf', hsub, hX⟩ := h hf
  obtain ⟨x1, -, x3⟩ := hX σ hσ
  obtain ⟨-, y2⟩ := h2 hf' hfA σ (hσ.of_subset hsub) hσA hA
  exact ⟨x1, by rw [x3]; exact y2⟩

/-- Inference then conversion is a check. -/
theorem ChkSem.of_infer {e t A : Expr} (h : InferSemFull M φ d e t) (hd : DefEqSem M φ d t A) :
    ChkSem M φ d e A := by
  intro hf hfA σ hσ hσA hA
  obtain ⟨hft, hsub, hX⟩ := h hf
  obtain ⟨x1, x2, x3⟩ := hX σ hσ
  have heq := hd hft hfA σ (hσ.of_subset hsub) hσA x2.1 hA.1 x2.2.ne_pt hA.2.ne_pt
  exact ⟨x1, by rw [← heq]; exact x3⟩

/-- A check against the reduct of the type is a check against the type. -/
theorem ChkSem.red {e A A' : Expr} (hr : RedSem M φ d A A') (h : ChkSem M φ d e A') :
    ChkSem M φ d e A := by
  intro hf hfA σ hσ hσA hA
  obtain ⟨hfA', hsub, hX⟩ := hr hfA
  obtain ⟨hw', heq⟩ := hX σ hσA hA.1 hA.2.ne_pt
  obtain ⟨x1, x2⟩ := h hf hfA' σ hσ (hσA.of_subset hsub) ⟨hw', heq ▸ hA.2⟩
  exact ⟨x1, by rw [heq]; exact x2⟩

/-- **The application rule with a checked argument** (`Infer.app_sound`, its two premises on
the argument replaced by the check). -/
theorem Infer.app_chk {f a tf ty body : Expr}
    (htf : InferSemFull M φ d f tf) (hw : RedSem M φ d tf (.forallE ty body))
    (hc : ChkSem M φ d a ty) :
    InferSemFull M φ d (.app f a) (body.instantiate1 a) := by
  intro hfr
  obtain ⟨hff, hfa⟩ := Frame.app hfr
  obtain ⟨htff, htfsub, hrowF⟩ := htf hff
  obtain ⟨hpif, hpisub, hredf⟩ := hw htff
  obtain ⟨hfty, hwb, hbb, hLb, hsty, hsb⟩ := Frame.binder (Or.inr rfl) hpif
  obtain ⟨hres, hsubr⟩ := ConLeche.Model.Rules.Frame.inst hwb hbb hLb hfa
  have hpiF : LeavesSub (.forallE ty body) (.app f a) :=
    LeavesSub.trans hpisub (LeavesSub.trans htfsub LeavesSub.app_fn)
  refine ⟨hres, fun l hl => (hsubr l hl).elim (fun h => hpiF l (hsb l h))
    (LeavesSub.app_arg l), fun σ hσ => ?_⟩
  obtain ⟨hgf, hgtf, hmf⟩ := hrowF σ (hσ.of_subset LeavesSub.app_fn)
  obtain ⟨hgpi, heqpi⟩ := hredf σ (hσ.of_subset (LeavesSub.trans htfsub LeavesSub.app_fn))
    hgtf.1 hgtf.2.ne_pt
  obtain ⟨hgty, hTty, hgbody, hTbody⟩ := (WD_forallE M φ σ ρ₀ ty body) ▸ hgpi
  obtain ⟨hga, hma⟩ := hc hfa hfty σ (hσ.of_subset LeavesSub.app_arg)
    (hσ.of_subset (LeavesSub.trans hsty hpiF)) ⟨hgty, hTty⟩
  rw [heqpi, eval_forallE] at hmf
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · rw [WD_app]; exact ⟨hgf, hga, appliesTo_of_mem_piV hmf hTty hma⟩
  · rw [WD_inst0 hfa.2.1 body hga]; exact hgbody _ hma
  · rw [eval_inst0 hfa.2.1]; exact hTbody _ hma
  · rw [eval_app, eval_inst0 hfa.2.1]; exact app_mem_piV hmf hma

/-- **β, unconditionally, for a checked argument**: the head equals a graded λ, the argument
checks against its domain. -/
theorem SameSem.beta {e a ty b : Expr} (h : SameSem M φ d e (.lam ty b))
    (hc : ChkSem M φ d a ty) : SameSem M φ d (.app e a) (b.instantiate1 a) := by
  intro hfr
  obtain ⟨hfe, hfa⟩ := Frame.app hfr
  obtain ⟨hfl, hsubl, hX⟩ := h hfe
  obtain ⟨hfty, hwb, hbb, hLb, hsty, hsb⟩ := Frame.binder (Or.inl rfl) hfl
  obtain ⟨hres, hsubr⟩ := ConLeche.Model.Rules.Frame.inst hwb hbb hLb hfa
  refine ⟨hres, fun l hl => (hsubr l hl).elim
    (fun h => LeavesSub.app_fn l (hsubl l (hsb l h))) (LeavesSub.app_arg l), fun σ hσ => ?_⟩
  obtain ⟨hwe, hwl, heq⟩ := hX σ (hσ.of_subset LeavesSub.app_fn)
  rw [WD_lam] at hwl
  obtain ⟨hwty, hTty, hwbody⟩ := hwl
  obtain ⟨hwa, hma⟩ := hc hfa hfty σ (hσ.of_subset LeavesSub.app_arg)
    ((hσ.of_subset LeavesSub.app_fn).of_subset (LeavesSub.trans hsty hsubl)) ⟨hwty, hTty⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [WD_app]; exact ⟨hwe, hwa, by rw [heq, eval_lam]; exact appliesTo_lamV hTty hma⟩
  · rw [WD_inst0 hfa.2.1 b hwa]; exact hwbody _ hma
  · rw [eval_app, heq, eval_lam, app_lamV hma, eval_inst0 hfa.2.1]

/-- **ζ, unconditionally**: a graded value and a graded body at it. -/
theorem SameSem.zeta {ty v body : Expr} (hv : GradedSem M φ d v)
    (hb : GradedSem M φ d (body.instantiate1 v)) :
    SameSem M φ d (.letE ty v body) (body.instantiate1 v) := by
  intro hfr
  obtain ⟨hfv, hsv, hfr', hsub⟩ := Frame.zeta hfr
  refine ⟨hfr', hsub, fun σ hσ => ?_⟩
  have h1 := hv hfv σ (hσ.of_subset hsv)
  have h2 := hb hfr' σ (hσ.of_subset hsub)
  exact ⟨(WD_zeta hfv.2.1).mpr ⟨h1, h2⟩, h2, eval_zeta hfv.2.1 ρ₀⟩

/-- **A λ is graded**: its domain is a sort's member, its body is graded under a fresh
variable (the first half of `Infer.lam_sound`; no type is formed). -/
theorem GradedSem.lam {ty body s : Expr} {u : Level}
    (hs : InferSemFull M φ d ty s) (hu : RedSem M φ d s (.sort u))
    (hb : GradedSem M φ (d + 1) (body.instantiate1 (.fvar d ty))) :
    GradedSem M φ d (.lam ty body) := by
  intro hfr σ hσ
  obtain ⟨hfty, hwb, hbb, hLb, hsty, hsb⟩ := Frame.binder (Or.inl rfl) hfr
  have hdom := sortSem_of hs hu hfty σ (hσ.of_subset hsty)
  have hT : WellDenotedTy M φ σ ρ₀ ty := ⟨hdom.1, IsTy_of_mem_univ hdom.2⟩
  rw [WD_lam]
  refine ⟨hT.1, hT.2, fun x hx => ?_⟩
  have h1 := hb (Frame.open hfty hwb hbb hLb) (setF σ d x)
    (FvarsOk.open (hσ.of_subset hsty) (hσ.of_subset hsb) hfty.1 hwb hx hT)
  rwa [WD_open hwb.fvarsBelow] at h1

/-- **A λ checks against a `∀`**: the domains convert and the body, opened at the λ's
domain, checks against the codomain opened at the same variable. -/
theorem ChkSem.lam {e ty b ty' b' : Expr} (h : SameSem M φ d e (.lam ty b))
    (hd : DefEqSem M φ d ty ty')
    (hc : ChkSem M φ (d + 1) (b.instantiate1 (.fvar d ty)) (b'.instantiate1 (.fvar d ty))) :
    ChkSem M φ d e (.forallE ty' b') := by
  intro hfe hfP σ hσ hσP hP
  obtain ⟨hfl, hsubl, hX⟩ := h hfe
  obtain ⟨hwe, hwl, heq⟩ := hX σ hσ
  obtain ⟨hfty, hwb, hbb, hLb, hsty, hsb⟩ := Frame.binder (Or.inl rfl) hfl
  obtain ⟨hfty', hwb', hbb', hLb', hsty', hsb'⟩ := Frame.binder (Or.inr rfl) hfP
  rw [WD_lam] at hwl
  obtain ⟨hwty, hTty, hwbody⟩ := hwl
  have hP' := hP.1
  rw [WD_forallE] at hP'
  obtain ⟨hwty', hTty', hwb'x, hTb'x⟩ := hP'
  have hσl : FvarsOk M φ σ (.lam ty b) := hσ.of_subset hsubl
  have hdom : Sem.eval M φ σ ρ₀ ty = Sem.eval M φ σ ρ₀ ty' :=
    hd hfty hfty' σ (hσl.of_subset hsty) (hσP.of_subset hsty') hwty hwty' hTty.ne_pt hTty'.ne_pt
  have hT : WellDenotedTy M φ σ ρ₀ ty := ⟨hwty, hTty⟩
  have key : ∀ x, x ∈ˢ Sem.eval M φ σ ρ₀ ty →
      Sem.eval M φ σ (push x ρ₀) b ∈ˢ Sem.eval M φ σ (push x ρ₀) b' := by
    intro x hx
    have hx' : x ∈ˢ Sem.eval M φ σ ρ₀ ty' := hdom ▸ hx
    have hσb := FvarsOk.open (hσl.of_subset hsty) (hσl.of_subset hsb) hfty.1 hwb hx hT
    have hσb' := FvarsOk.open (hσl.of_subset hsty) (hσP.of_subset hsb') hfty.1 hwb' hx hT
    have h1 := hc (Frame.open hfty hwb hbb hLb) (Frame.open hfty hwb' hbb' hLb') (setF σ d x)
      hσb hσb' ⟨(WD_open hwb'.fvarsBelow x ρ₀).mpr (hwb'x x hx'),
        by rw [eval_open hwb'.fvarsBelow]; exact hTb'x x hx'⟩
    rw [eval_open hwb.fvarsBelow, eval_open hwb'.fvarsBelow] at h1
    exact h1.2
  refine ⟨hwe, ?_⟩
  rw [heq, eval_lam, eval_forallE, ← hdom]
  exact lamV_mem key (fun x hx => hTb'x x (hdom ▸ hx))

/-! ## The claims at a depth, for every level valuation -/

/-- `GradedSem` at every level valuation. -/
def GradedAt (M : Name → List Nat → V) (d : Nat) (e : Expr) : Prop := ∀ φ, GradedSem M φ d e
/-- `SameSem` at every level valuation. -/
def SameAt (M : Name → List Nat → V) (d : Nat) (e e' : Expr) : Prop := ∀ φ, SameSem M φ d e e'
/-- `ChkSem` at every level valuation. -/
def ChkAt (M : Name → List Nat → V) (d : Nat) (e A : Expr) : Prop := ∀ φ, ChkSem M φ d e A

variable {l : Nat}

theorem GradedAt.mono {e : Expr} (h : GradedAt M l e) (hw : Expr.WScoped l e) (_hld : l ≤ d) :
    GradedAt M d e := fun φ hf => h φ (frame_lower hf hw)

theorem SameAt.mono {e e' : Expr} (h : SameAt M l e e') (hw : Expr.WScoped l e) (hld : l ≤ d) :
    SameAt M d e e' := fun φ hf =>
  let ⟨a, b, c⟩ := h φ (frame_lower hf hw)
  ⟨frame_raise a hld, b, c⟩

/-- An equality at a depth, at a lower depth at which its right-hand side is scoped. -/
theorem SameAt.lower {e e' : Expr} (h : SameAt M d e e') (hw' : Expr.WScoped l e') (hld : l ≤ d) :
    SameAt M l e e' := fun φ hf =>
  let ⟨a, b, c⟩ := h φ (frame_raise hf hld)
  ⟨frame_lower a hw', b, c⟩

theorem ChkAt.mono {e A : Expr} (h : ChkAt M l e A) (hw : Expr.WScoped l e)
    (hwA : Expr.WScoped l A) (_hld : l ≤ d) : ChkAt M d e A := fun φ hf hfA =>
  h φ (frame_lower hf hw) (frame_lower hfA hwA)

end NM

#print axioms NM.ChkSem.lam
#print axioms NM.SameSem.beta
