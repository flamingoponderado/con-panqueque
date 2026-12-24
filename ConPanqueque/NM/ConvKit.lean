import ConPanqueque.NM.Knot
import ConLeche.Model.Rules.UnitSound

/-!
# NM/ConvKit: the model side of conversion

The claim of a conversion verdict is `TcSem M φ d a b A`, by the optional TYPE the comparison
was made at:

* `A = none` — con-leche's conditional motive `DefEqSem`: both sides placed, graded and not the
  point ⇒ equal;
* `A = some T` — con-leche's `DefEqExpandSem`: wherever `T` is a graded type holding both
  graded sides, they are equal (the point included: the members of one type are all the point
  or none is, `IsTy.eq_of_ne_pt`).

An untyped verdict is a typed one at any type (`TcSem.of_conv`); reduction of either side and
of the type keeps both claims (`TcSem.redL`, `DefEqExpand.redTy`); at a `∀` the typed claim is
extensionality (`DefEqExpand.step_sound` of con-leche: compare the two sides APPLIED to one
fresh variable of the domain, at the codomain).  That one rule is λ-congruence and λ-η: no
domain is compared and no body is typed.

Where the type comes from: `SpSem`, the invariant of a same-head spine walked left to right.
Where both spines are graded and not the point, the two prefixes are equal and lie in the type
`T`; so when `T` reduces to a `∀`, both next arguments lie in its domain (`AppliesTo.mem`), and
the typed comparison of that pair at the domain makes the next prefixes equal.

`DefEqSemU.of_typed`: for an untyped comparison that meets a λ, a type is found by inference of
one side and a check of the other.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules

universe w
variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {φ : Name → Nat} {d : Nat}

/-- **The claim of a conversion verdict**, untyped or at a type. -/
def TcSem (M : Name → List Nat → V) (φ : Name → Nat) (d : Nat) (a b : Expr) :
    Option Expr → Prop
  | none => DefEqSem M φ d a b
  | some T => DefEqExpandSem M φ d a b T

theorem TcSem.of_conv {a b : Expr} (h : DefEqSem M φ d a b) : ∀ A, TcSem M φ d a b A
  | none => h
  | some _ => DefEqExpand.done_sound h

theorem DefEqExpand.symm {a b T : Expr} (h : DefEqExpandSem M φ d a b T) :
    DefEqExpandSem M φ d b a T :=
  fun hfb hfa hfT σ hσb hσa hσT hwb hwa hT hmb hma =>
    (h hfa hfb hfT σ hσa hσb hσT hwa hwb hT hma hmb).symm

theorem TcSem.symm {a b : Expr} : ∀ {A : Option Expr}, TcSem M φ d a b A → TcSem M φ d b a A
  | none, h => DefEq.symm_sound h
  | some _, h => DefEqExpand.symm h

/-- Reduction of the left side keeps a typed claim: where the side is the point so is the
other (one type), elsewhere the reduct is graded and equal. -/
theorem DefEqExpand.redL {a a' b T : Expr} (hr : RedSem M φ d a a')
    (h : DefEqExpandSem M φ d a' b T) : DefEqExpandSem M φ d a b T := by
  intro hfa hfb hfT σ hσa hσb hσT hwa hwb hT hma hmb
  obtain ⟨hfa', hsub, hs⟩ := hr hfa
  refine IsTy.eq_of_ne_pt hT.2 hma hmb fun hna _ => ?_
  obtain ⟨hwa', heq⟩ := hs σ hσa hwa hna
  have hma' : Sem.eval M φ σ ρ₀ a' ∈ˢ Sem.eval M φ σ ρ₀ T := by rw [← heq]; exact hma
  rw [heq]
  exact h hfa' hfb hfT σ (hσa.of_subset hsub) hσb hσT hwa' hwb hT hma' hmb

theorem TcSem.redL {a a' b : Expr} (hr : RedSem M φ d a a') :
    ∀ {A : Option Expr}, TcSem M φ d a' b A → TcSem M φ d a b A
  | none, h => DefEq.redL_sound hr h
  | some _, h => DefEqExpand.redL hr h

theorem TcSem.redR {a b b' : Expr} (hr : RedSem M φ d b b') {A : Option Expr}
    (h : TcSem M φ d a b' A) : TcSem M φ d a b A :=
  (TcSem.redL hr h.symm).symm

/-- A typed claim at the reduct of the type is one at the type. -/
theorem DefEqExpand.redTy {a b T T' : Expr} (hr : RedSem M φ d T T')
    (h : DefEqExpandSem M φ d a b T') : DefEqExpandSem M φ d a b T := by
  intro hfa hfb hfT σ hσa hσb hσT hwa hwb hT hma hmb
  obtain ⟨hfT', hsub, hs⟩ := hr hfT
  obtain ⟨hwT', heq⟩ := hs σ hσT hT.1 hT.2.ne_pt
  have hT' : WellDenotedTy M φ σ ρ₀ T' := ⟨hwT', by rw [← heq]; exact hT.2⟩
  exact h hfa hfb hfT' σ hσa hσb (hσT.of_subset hsub) hwa hwb hT'
    (by rw [← heq]; exact hma) (by rw [← heq]; exact hmb)

/-- **One-sided proof irrelevance**: a side that is the point wherever it is placed and graded
makes every claim. -/
theorem TcSem.of_pt {a b : Expr}
    (hpt : Sem.Frame d a → ∀ σ : Nat → V, FvarsOk M φ σ a → WellDenoted M φ σ ρ₀ a →
      Sem.eval M φ σ ρ₀ a = pt) : ∀ A, TcSem M φ d a b A
  | none => fun hfa _ σ hσa _ hwa _ hna _ => absurd (hpt hfa σ hσa hwa) hna
  | some _ => fun hfa _ _ σ hσa _ _ hwa _ hT hma hmb =>
    IsTy.eq_of_ne_pt hT.2 hma hmb fun hna _ => absurd (hpt hfa σ hσa hwa) hna

/-! ## An untyped comparison that meets a λ: find a type -/

/-- One side typed, the other checked against that type, compared at it: equal, the point
included. -/
theorem DefEqSemU.of_typed {a b t : Expr} (ha : InferSemFull M φ d a t)
    (hb : ChkSem M φ d b t) (h : DefEqExpandSem M φ d a b t) : DefEqSemU M φ d a b := by
  intro hfa hfb σ hσa hσb _ _
  obtain ⟨hft, hsub, hX⟩ := ha hfa
  obtain ⟨hwa, hT, hma⟩ := hX σ hσa
  obtain ⟨hwb, hmb⟩ := hb hfb hft σ hσb (hσa.of_subset hsub) hT
  exact h hfa hfb hft σ hσa hσb (hσa.of_subset hsub) hwa hwb hT hma hmb

theorem DefEqSemU.symm {a b : Expr} (h : DefEqSemU M φ d a b) : DefEqSemU M φ d b a :=
  fun hfb hfa σ hσb hσa hwb hwa => (h hfa hfb σ hσa hσb hwa hwb).symm

/-- Unconditional equality moves along unconditional equalities of both sides. -/
theorem DefEqSemU.same {a a' b b' : Expr} (ha : SameSem M φ d a a') (hb : SameSem M φ d b b')
    (h : DefEqSemU M φ d a' b') : DefEqSemU M φ d a b := by
  intro hfa hfb σ hσa hσb _ _
  obtain ⟨hfa', hsa, hX⟩ := ha hfa
  obtain ⟨hfb', hsb, hY⟩ := hb hfb
  obtain ⟨-, x2, x3⟩ := hX σ hσa
  obtain ⟨-, y2, y3⟩ := hY σ hσb
  rw [x3, y3]
  exact h hfa' hfb' σ (hσa.of_subset hsa) (hσb.of_subset hsb) x2 y2

/-! ## The invariant of a same-head spine -/

/-- **Two spine prefixes and the type of the first**: where both are graded and not the point
they are equal, and they lie in the graded type `T`. -/
def SpSem (M : Name → List Nat → V) (φ : Name → Nat) (d : Nat) (f₁ f₂ T : Expr) : Prop :=
  Sem.Frame d f₁ → Sem.Frame d f₂ →
  Sem.Frame d T ∧ LeavesSub T f₁ ∧
    ∀ σ : Nat → V, FvarsOk M φ σ f₁ → FvarsOk M φ σ f₂ →
      WellDenoted M φ σ ρ₀ f₁ → WellDenoted M φ σ ρ₀ f₂ →
      Sem.eval M φ σ ρ₀ f₁ ≠ pt → Sem.eval M φ σ ρ₀ f₂ ≠ pt →
      Sem.eval M φ σ ρ₀ f₁ = Sem.eval M φ σ ρ₀ f₂ ∧ WellDenotedTy M φ σ ρ₀ T ∧
        Sem.eval M φ σ ρ₀ f₁ ∈ˢ Sem.eval M φ σ ρ₀ T

/-- The heads: convertible, the first typed. -/
theorem SpSem.base {f₁ f₂ T : Expr} (ht : InferSemFull M φ d f₁ T) (hc : DefEqSem M φ d f₁ f₂) :
    SpSem M φ d f₁ f₂ T := by
  intro hf₁ hf₂
  obtain ⟨hfT, hsub, hX⟩ := ht hf₁
  refine ⟨hfT, hsub, fun σ hσ₁ hσ₂ hw₁ hw₂ hn₁ hn₂ => ?_⟩
  obtain ⟨-, hT, hm⟩ := hX σ hσ₁
  exact ⟨hc hf₁ hf₂ σ hσ₁ hσ₂ hw₁ hw₂ hn₁ hn₂, hT, hm⟩

/-- **The heads, the first typed at the cheap grade** (`IO_VAL` at the head of the spine walk;
PROOF-ARCH §20.4): at an io-neutral head the cheap claim is "the point, or a member of the
graded type", and the invariant is void where the head is the point. -/
theorem SpSem.baseIO {f₁ f₂ T : Expr} (ht : InferSemIO M φ d f₁ T) (hn : f₁.ioNeutral = true)
    (hc : DefEqSem M φ d f₁ f₂) : SpSem M φ d f₁ f₂ T := by
  intro hf₁ hf₂
  obtain ⟨hfT, hsub, hX⟩ := ht hf₁
  refine ⟨hfT, hsub, fun σ hσ₁ hσ₂ hw₁ hw₂ hn₁ hn₂ => ?_⟩
  rcases (hX σ hσ₁ hw₁).2 hn with h | h
  · exact absurd h hn₁
  · exact ⟨hc hf₁ hf₂ σ hσ₁ hσ₂ hw₁ hw₂ hn₁ hn₂, h.1, h.2⟩

theorem SpSem.conv {f₁ f₂ T : Expr} (h : SpSem M φ d f₁ f₂ T) : DefEqSem M φ d f₁ f₂ :=
  fun hf₁ hf₂ σ hσ₁ hσ₂ hw₁ hw₂ hn₁ hn₂ => ((h hf₁ hf₂).2.2 σ hσ₁ hσ₂ hw₁ hw₂ hn₁ hn₂).1

/-- **One more argument pair**, compared at the domain of the prefix's type. -/
theorem SpSem.step {f₁ f₂ T ty body a b : Expr} (h : SpSem M φ d f₁ f₂ T)
    (hr : RedSem M φ d T (.forallE ty body)) (hab : DefEqExpandSem M φ d a b ty) :
    SpSem M φ d (.app f₁ a) (.app f₂ b) (body.instantiate1 a) := by
  intro hfr₁ hfr₂
  obtain ⟨hf₁, hfa⟩ := Frame.app hfr₁
  obtain ⟨hf₂, hfb⟩ := Frame.app hfr₂
  obtain ⟨hfT, hsubT, hrow⟩ := h hf₁ hf₂
  obtain ⟨hfpi, hsubpi, hred⟩ := hr hfT
  obtain ⟨hfty, hwb, hbb, hLb, hsty, hsb⟩ := Frame.binder (Or.inr rfl) hfpi
  obtain ⟨hres, hsubr⟩ := ConLeche.Model.Rules.Frame.inst hwb hbb hLb hfa
  have hpiF : LeavesSub (.forallE ty body) (.app f₁ a) :=
    LeavesSub.trans hsubpi (LeavesSub.trans hsubT LeavesSub.app_fn)
  refine ⟨hres, fun l hl => (hsubr l hl).elim (fun h => hpiF l (hsb l h))
    (LeavesSub.app_arg l), fun σ hσ₁ hσ₂ hw₁ hw₂ hn₁ hn₂ => ?_⟩
  rw [WD_app] at hw₁ hw₂
  obtain ⟨hwf₁, hwa, hap₁⟩ := hw₁
  obtain ⟨hwf₂, hwb', hap₂⟩ := hw₂
  simp only [eval_app] at hn₁ hn₂ ⊢
  have hnf₁ : Sem.eval M φ σ ρ₀ f₁ ≠ pt := fun h => hn₁ (by rw [h, app_pt])
  have hnf₂ : Sem.eval M φ σ ρ₀ f₂ ≠ pt := fun h => hn₂ (by rw [h, app_pt])
  obtain ⟨heqf, hTT, hmf⟩ := hrow σ (hσ₁.of_subset LeavesSub.app_fn)
    (hσ₂.of_subset LeavesSub.app_fn) hwf₁ hwf₂ hnf₁ hnf₂
  obtain ⟨hgpi, heqpi⟩ := hred σ (hσ₁.of_subset (LeavesSub.trans hsubT LeavesSub.app_fn))
    hTT.1 hTT.2.ne_pt
  obtain ⟨hgty, hTty, hgbody, hTbody⟩ := (WD_forallE M φ σ ρ₀ ty body) ▸ hgpi
  rw [heqpi, eval_forallE] at hmf
  have hma : Sem.eval M φ σ ρ₀ a ∈ˢ Sem.eval M φ σ ρ₀ ty :=
    hap₁.mem (mem_piSet_of_mem_piV hmf hnf₁)
  have hmb : Sem.eval M φ σ ρ₀ b ∈ˢ Sem.eval M φ σ ρ₀ ty := by
    rw [← heqf] at hap₂
    exact hap₂.mem (mem_piSet_of_mem_piV hmf hnf₁)
  have heqa := hab hfa hfb hfty σ (hσ₁.of_subset LeavesSub.app_arg)
    (hσ₂.of_subset LeavesSub.app_arg) (hσ₁.of_subset (LeavesSub.trans hsty hpiF)) hwa hwb'
    ⟨hgty, hTty⟩ hma hmb
  refine ⟨by rw [heqf, heqa], ⟨?_, ?_⟩, ?_⟩
  · rw [WD_inst0 hfa.2.1 body hwa]; exact hgbody _ hma
  · rw [eval_inst0 hfa.2.1]; exact hTbody _ hma
  · rw [eval_inst0 hfa.2.1]; exact app_mem_piV hmf hma

/-! ## The claims at a depth -/

/-- `TcSem` at every level valuation. -/
def TcAt (M : Name → List Nat → V) (d : Nat) (a b : Expr) (A : Option Expr) : Prop :=
  ∀ φ, TcSem M φ d a b A

/-- Unconditional equality at every level valuation. -/
def EqUAt (M : Name → List Nat → V) (d : Nat) (a b : Expr) : Prop := ∀ φ, DefEqSemU M φ d a b

variable {l : Nat}

theorem TcAt.mono {a b : Expr} {A : Option Expr} (h : TcAt M l a b A) (hwa : Expr.WScoped l a)
    (hwb : Expr.WScoped l b) (hwA : ∀ T, A = some T → Expr.WScoped l T) (_hld : l ≤ d) :
    TcAt M d a b A := by
  intro φ
  cases A with
  | none =>
    have h' : DefEqSem M φ l a b := h φ
    exact fun hfa hfb => h' (frame_lower hfa hwa) (frame_lower hfb hwb)
  | some T =>
    have h' : DefEqExpandSem M φ l a b T := h φ
    exact fun hfa hfb hfT =>
      h' (frame_lower hfa hwa) (frame_lower hfb hwb) (frame_lower hfT (hwA T rfl))

theorem EqUAt.mono {a b : Expr} (h : EqUAt M l a b) (hwa : Expr.WScoped l a)
    (hwb : Expr.WScoped l b) (_hld : l ≤ d) : EqUAt M d a b :=
  fun φ hfa hfb => h φ (frame_lower hfa hwa) (frame_lower hfb hwb)

theorem TcAt.conv {a b : Expr} (h : TcAt M d a b none) : ConvAt M d a b := h

theorem ConvAt.tc {a b : Expr} (h : ConvAt M d a b) (A : Option Expr) : TcAt M d a b A :=
  fun φ => TcSem.of_conv (h φ) A

theorem EqUAt.tc {a b : Expr} (h : EqUAt M d a b) (A : Option Expr) : TcAt M d a b A :=
  fun φ => TcSem.of_conv (h φ).cond A

theorem PtAt.tc {a : Expr} (h : PtAt M d a) (b : Expr) (A : Option Expr) : TcAt M d a b A :=
  fun φ => TcSem.of_pt (fun hf σ hσ hw => h φ hf σ hσ hw) A

end NM

#print axioms NM.SpSem.step
#print axioms NM.DefEqExpand.redL
