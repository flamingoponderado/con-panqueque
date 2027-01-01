import ConPanqueque.NM.Sh.Transfer
import ConLeche.Model.Rules.InferSoundG
import ConLeche.Model.Rules.DefEqSound

/-!
# NM/Sh/Rules: what the core on shared terms keeps of a term, and the rules for it

Every claim is one about all depths and all valuations of the free variables, so it does not matter where the
term is met again.  A binder is opened at any variable that is fresh (`Opens`).  The rules themselves are
con-leche's (`ConLeche/Model/Rules`).
-/

namespace NM.Sh
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory ConLeche.Model.Rules

universe w
variable {V : Type w} [SetTheory V] (M : Name → List Nat → V) (φ : Name → Nat)

/-- converted: equal where neither side is the point -/
def Cv (a b : Expr) : Prop := ∀ d, DefEqSem M φ d a b
/-- converted without the condition (λ-telescopes) -/
def CvU (a b : Expr) : Prop := ∀ d, DefEqSemU M φ d a b
/-- a type found with checks -/
def Full (e t : Expr) : Prop := ∀ d, InferSemFull M φ d e t
/-- a type found without checks -/
def Io (e t : Expr) : Prop := ∀ d, InferSemIO M φ d e t
/-- the type holds the point only -/
def Pp (t : Expr) : Prop := ∀ d, PropPt M φ d t

/-- a sort or a function type -/
def Rig : Expr → Prop
  | .sort _ | .forallE _ _ => True
  | _ => False

/-- reduced: the value is kept, and a sort or a function type reduces to itself only -/
structure Rd (e e' : Expr) : Prop where
  sem : ∀ d, RedSem M φ d e e'
  rig : Rig e → e' = e

/-- what is kept with the type of a term, found with checks or not: besides the claim on the value, that the term holds
the point only if it is a proposition -/
structure Ty (e t : Expr) : Prop where
  io : Io M φ e t
  pp : ∀ w : Level, Rd M φ t (.sort w) → w.eval φ = 0 → Pp M φ e

/-- the type at the grade the program asks for -/
structure TyG (full : Bool) (e t : Expr) : Prop where
  ty : Ty M φ e t
  full : full = true → Full M φ e t

variable {M φ}

/-! ## Reduction -/

theorem Rd.refl {e : Expr} : Rd M φ e e := ⟨fun _ => Red.refl_sound, fun _ => rfl⟩

theorem Rd.trans {a b c : Expr} (h₁ : Rd M φ a b) (h₂ : Rd M φ b c) : Rd M φ a c :=
  ⟨fun d => Red.trans_sound (h₁.sem d) (h₂.sem d), fun h => by
    have e := h₁.rig h; subst e; exact h₂.rig h⟩

/-- a step at a term that is neither a sort nor a function type -/
theorem Rd.of {a b : Expr} (h : ∀ d, RedSem M φ d a b) (hr : ¬ Rig a) : Rd M φ a b := ⟨h, fun h' => absurd h' hr⟩

theorem Rd.leaves {a b : Expr} (h : Rd M φ a b) {d : Nat} (hf : Frame d a) : Frame d b ∧ LeavesSub b a :=
  ⟨(h.sem d hf).1, (h.sem d hf).2.1⟩

/-! ## Conversion -/

theorem Cv.refl {a : Expr} : Cv M φ a a := fun _ => DefEq.refl_sound
theorem CvU.refl {a : Expr} : CvU M φ a a := fun _ => DefEq.refl_soundU
theorem Cv.symm {a b : Expr} (h : Cv M φ a b) : Cv M φ b a := fun d => DefEq.symm_sound (h d)
theorem CvU.symm {a b : Expr} (h : CvU M φ a b) : CvU M φ b a := fun d hb ha σ hσb hσa hwb hwa => (h d ha hb σ hσa hσb hwa hwb).symm
theorem CvU.cond {a b : Expr} (h : CvU M φ a b) : Cv M φ a b := fun d => (h d).cond
theorem Cv.redL {a a' b : Expr} (h : Rd M φ a a') (h' : Cv M φ a' b) : Cv M φ a b := fun d => DefEq.redL_sound (h.sem d) (h' d)
theorem Cv.redR {a b b' : Expr} (h : Rd M φ b b') (h' : Cv M φ a b') : Cv M φ a b := (Cv.redL h h'.symm).symm
theorem Cv.app {f g a b : Expr} (h : Cv M φ f g) (h' : Cv M φ a b) : Cv M φ (.app f a) (.app g b) := fun d => DefEq.app_sound (h d) (h' d)
theorem Cv.proj {s : Name} {i : Nat} {a b : Expr} (h : Cv M φ a b) : Cv M φ (.proj s i a) (.proj s i b) := fun d => DefEq.proj_sound (h d)
theorem Cv.succ {k : Nat} {x : Expr} (h : Cv M φ (.lit (.natVal k)) x) :
    Cv M φ (.lit (.natVal (k + 1))) (.app (.const ConLeche.natSuccName []) x) := fun d => DefEq.natSucc_sound (h d)

/-- Function types: the domains, and the bodies opened at a fresh variable of the first domain. -/
theorem Cv.pi {i : Nat} {A A' b b' : Expr} (o : Opens i A b) (o' : Opens i A b') (hA : Cv M φ A A')
    (hb : Cv M φ (b.instantiate1 (.fvar i A)) (b'.instantiate1 (.fvar i A))) :
    Cv M φ (.forallE A b) (.forallE A' b') := by
  refine Cv.symm fun d hf' hf => ?_
  have B := Frame_body (.inr rfl) hf
  have B' := Frame_body (.inr rfl) hf'
  exact DefEq.forallE_sound (hA.symm d) (defEq_tr ⟨B.dom, B'.ws, B'.lb, B'.lv⟩ B o' o hb.symm) hf' hf

/-- An outer λ of a telescope. -/
theorem CvU.lam {i : Nat} {A A' b b' : Expr} (o : Opens i A b) (o' : Opens i A b') (hA : Cv M φ A A')
    (hb : CvU M φ (b.instantiate1 (.fvar i A)) (b'.instantiate1 (.fvar i A))) :
    CvU M φ (.lam A b) (.lam A' b') := by
  refine CvU.symm fun d hf' hf => ?_
  have B := Frame_body (.inl rfl) hf
  have B' := Frame_body (.inl rfl) hf'
  exact DefEqLams.outer_sound (hA.symm d) (defEqU_tr ⟨B.dom, B'.ws, B'.lb, B'.lv⟩ B o' o hb.symm) hf' hf

/-- Two terms with checked types that are converted: equal without the condition. -/
theorem CvU.of_types {a b s t : Expr} (ha : Full M φ a s) (hb : Full M φ b t) (hst : Cv M φ s t) (h : Cv M φ a b) : CvU M φ a b := by
  intro d hfa hfb σ hσa hσb hwa hwb
  obtain ⟨hfs, hsub₁, hrow₁⟩ := ha d hfa
  obtain ⟨hft, hsub₂, hrow₂⟩ := hb d hfb
  obtain ⟨-, hT₁, hm₁⟩ := hrow₁ σ hσa
  obtain ⟨-, hT₂, hm₂⟩ := hrow₂ σ hσb
  have heT := hst d hfs hft σ (hσa.of_subset hsub₁) (hσb.of_subset hsub₂) hT₁.1 hT₂.1 hT₁.2.ne_pt hT₂.2.ne_pt
  rw [heT] at hm₁
  exact IsTy.eq_of_ne_pt hT₂.2 hm₁ hm₂ fun h₁ h₂ => h d hfa hfb σ hσa hσb hwa hwb h₁ h₂

/-! ## Types -/

theorem Full.toIo {e t : Expr} (h : Full M φ e t) : Io M φ e t := fun d => InferSemFull.toIO (h d)

/-- The type may be replaced by its head normal form. -/
theorem Full.red {e t t' : Expr} (h : Full M φ e t) (hr : Rd M φ t t') : Full M φ e t' := by
  intro d hf
  obtain ⟨hft, hs, hrow⟩ := h d hf
  obtain ⟨hft', hs', hred⟩ := hr.sem d hft
  refine ⟨hft', LeavesSub.trans hs' hs, fun σ hσ => ?_⟩
  obtain ⟨hw, hT, hm⟩ := hrow σ hσ
  obtain ⟨hw', he⟩ := hred σ (hσ.of_subset hs) hT.1 hT.2.ne_pt
  exact ⟨hw, ⟨hw', he ▸ hT.2⟩, he ▸ hm⟩

theorem IOMem_red {d : Nat} {σ : Nat → V} {t t' : Expr} {v : V} (hr : RedSem M φ d t t') (hf : Frame d t) (hσ : FvarsOk M φ σ t)
    (h : IOMem M φ σ ρ₀ t v) : IOMem M φ σ ρ₀ t' v := by
  obtain ⟨hT, hm⟩ := h
  obtain ⟨hw', he⟩ := (hr hf).2.2 σ hσ hT.1 hT.2.ne_pt
  exact ⟨⟨hw', he ▸ hT.2⟩, he ▸ hm⟩

theorem Io.red {e t t' : Expr} (h : Io M φ e t) (hr : Rd M φ t t') : Io M φ e t' := by
  intro d hf
  obtain ⟨hft, hs, hrow⟩ := h d hf
  obtain ⟨hft', hs', hred⟩ := hr.sem d hft
  refine ⟨hft', LeavesSub.trans hs' hs, fun σ hσ hw => ?_⟩
  obtain ⟨h1, h2⟩ := hrow σ hσ hw
  have mem := fun hm => IOMem_red (hr.sem d) hft (hσ.of_subset hs) (v := eval M φ σ ρ₀ e) hm
  refine ⟨?_, fun hn => (h2 hn).imp id mem⟩
  rcases h1 with h1 | h1 | h1
  · exact .inl h1
  · exact .inr (.inl (mem h1))
  · obtain ⟨A, B, rfl⟩ := h1.forallE
    rw [hr.rig trivial]; exact .inr (.inr h1)

theorem Ty.red {e t t' : Expr} (h : Ty M φ e t) (hr : Rd M φ t t') : Ty M φ e t' :=
  ⟨h.io.red hr, fun w hw h0 => h.pp w (hr.trans hw) h0⟩

theorem TyG.red {f : Bool} {e t t' : Expr} (h : TyG M φ f e t) (hr : Rd M φ t t') : TyG M φ f e t' :=
  ⟨h.ty.red hr, fun hf => (h.full hf).red hr⟩

theorem TyG.leaves {f : Bool} {e t : Expr} (h : TyG M φ f e t) {d : Nat} (hf : Frame d e) : Frame d t ∧ LeavesSub t e :=
  ⟨(h.ty.io d hf).1, (h.ty.io d hf).2.1⟩

theorem TyG.io {f : Bool} {e t : Expr} (h : TyG M φ f e t) : TyG M φ false e t := ⟨h.ty, fun h => nomatch h⟩

theorem io_sort_pp {e : Expr} {w : Level} (h : Io M φ e (.sort w)) (h0 : w.eval φ = 0) (hn : ∀ A B, e ≠ .forallE A B) : Pp M φ e := fun d =>
  propPt_of_not_forallE (env := ⟨[], []⟩) (h d) Red.refl_sound .refl h0 hn

/-- Only at a function type is the second part of `Ty` more than the first. -/
theorem Ty.of {e t : Expr} (h : Io M φ e t) (hn : ∀ A B, e ≠ .forallE A B) : Ty M φ e t :=
  ⟨h, fun _ hw h0 => io_sort_pp (h.red hw) h0 hn⟩

theorem TyG.ofFull {f : Bool} {e t : Expr} (h : Full M φ e t) (hn : ∀ A B, e ≠ .forallE A B) : TyG M φ f e t :=
  ⟨Ty.of h.toIo hn, fun _ => h⟩

theorem TyG.of {f : Bool} {e t : Expr} (h : ∀ d, InferSem M φ (if f then .full else .io) d e t) (hn : ∀ A B, e ≠ .forallE A B) :
    TyG M φ f e t := by
  cases f
  · exact ⟨Ty.of h hn, fun h => nomatch h⟩
  · exact TyG.ofFull h hn

/-- A proof of a proposition is the point. -/
theorem Cv.irrel {a t : Expr} {w : Level} {s : Expr} (ha : Ty M φ a t) (ht : Ty M φ t s) (hs : Rd M φ s (.sort w)) (h0 : w.eval φ = 0) (b : Expr) :
    Cv M φ a b := fun d => DefEq.proofIrrel_sound (ha.io d) (ht.pp w hs h0 d)

theorem ne_forallE_sort {u : Level} : ∀ A B, Expr.sort u ≠ .forallE A B := fun _ _ h => nomatch h

/-- The sort of a type and that of its body give the sort of the function type; its level may be any with the same value. -/
theorem TyG.pi {f : Bool} {i : Nat} {A b : Expr} {u v l : Level} (o : Opens i A b) (hA : TyG M φ f A (.sort u))
    (hb : TyG M φ f (b.instantiate1 (.fvar i A)) (.sort v)) (hl : l.eval φ = (Level.imax u v).eval φ) :
    TyG M φ f (.forallE A b) (.sort l) := by
  have hio : Io M φ (.forallE A b) (.sort (.imax u v)) := fun d hf => by
    have B := Frame_body (.inr rfl) hf
    exact Infer.forallE_soundG (env := ⟨[], []⟩) (g := .io) (hA.ty.io d) Red.refl_sound (fun _ => .refl)
      (by simpa [Expr.abstract1, Expr.instantiate1, InferSem] using io_tr B o hb.ty.io) Red.refl_sound (fun _ => .refl) hf
  have cast : ∀ {σ : Nat → V} {ρ : BVarIdx → V}, eval M φ σ ρ (.sort (.imax u v)) = eval M φ σ ρ (.sort l) := fun {σ ρ} => by
    rw [eval_sort, eval_sort, hl]
  have hsl : ∀ {d : Nat} (x : Expr), Frame d (.sort l) ∧ LeavesSub (.sort l) x := fun x =>
    let ⟨h1, h2⟩ := frame_atom (e := .sort l) (by simp [Expr.fvarLeaves]) (by simp [Expr.WScoped]) (by simp [Expr.looseBVarsBounded])
    ⟨h1, h2 x⟩
  refine ⟨⟨fun d hf => ?_, fun w hw h0 => ?_⟩, fun hf' d hf => ?_⟩
  · refine ⟨(hsl (d := d) (.forallE A b)).1, (hsl (d := d) _).2, fun σ hσ hw => ?_⟩
    obtain ⟨h1, h2⟩ := (hio d hf).2.2 σ hσ hw
    have mem : IOMem M φ σ ρ₀ (.sort (.imax u v)) (eval M φ σ ρ₀ (.forallE A b)) → IOMem M φ σ ρ₀ (.sort l) (eval M φ σ ρ₀ (.forallE A b)) := by
      rintro ⟨⟨-, h4⟩, h5⟩; exact ⟨⟨by simp, cast (σ := σ) ▸ h4⟩, cast (σ := σ) ▸ h5⟩
    refine ⟨?_, fun hn => (h2 hn).imp id mem⟩
    rcases h1 with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl (mem h1))
    · obtain ⟨_, _, h⟩ := h1.forallE; exact nomatch h
  · have hv : v.eval φ = 0 := by
      have h := hw.rig trivial
      injection h with h
      subst h
      rw [hl] at h0
      revert h0
      simp only [Level.eval]
      split
      · next h => exact fun _ => h
      · next h => exact fun h' => absurd (Nat.max_eq_zero_iff.mp h').2 h
    intro d hf
    have B := Frame_body (.inr rfl) hf
    exact propPt_forallE (env := ⟨[], []⟩) (hio d) Red.refl_sound .refl (by rw [← hl]; have h := hw.rig trivial; injection h with h; rw [← h]; exact h0)
      (propPt_tr B o (hb.ty.pp v .refl hv)) hf
  · have B := Frame_body (.inr rfl) hf
    obtain ⟨h1, h2, h3⟩ := Infer.forallE_sound (hA.full hf' d) Red.refl_sound
      (by simpa [Expr.abstract1, Expr.instantiate1] using full_tr B o (hb.full hf')) Red.refl_sound hf
    refine ⟨(hsl (d := d) (.forallE A b)).1, (hsl (d := d) _).2, fun σ hσ => ?_⟩
    obtain ⟨h4, ⟨-, h5⟩, h6⟩ := h3 σ hσ
    exact ⟨h4, ⟨by simp, cast (σ := σ) ▸ h5⟩, cast (σ := σ) ▸ h6⟩

/-- A λ, with the type of its body opened at a fresh variable.  Without checks nothing is asked of the domain. -/
theorem TyG.lam {f : Bool} {i : Nat} {A b t : Expr} {u : Level} (o : Opens i A b) (hA : f = true → Full M φ A (.sort u))
    (hb : TyG M φ f (b.instantiate1 (.fvar i A)) t) : TyG M φ f (.lam A b) (.forallE A (t.abstract1 i)) := by
  have hround : ∀ {d}, Frame d (.lam A b) → ((t.abstract1 i).instantiate1 (.fvar d A)).abstract1 d = t.abstract1 i := fun {d} hf => by
    have B := Frame_body (.inl rfl) hf
    obtain ⟨h1, h2⟩ := hb.leaves (B.openF o)
    obtain ⟨B', o', -, -⟩ := abs_result B o h1.2.1 h2
    exact instantiate1_abstract1 _ _ B'.ws.fvarsBelow B'.lb
  refine TyG.of (fun d => ?_) (fun _ _ h => nomatch h)
  cases f with
  | false =>
    intro hf
    have h := Infer.lam_soundIO (io_tr (Frame_body (.inl rfl) hf) o hb.ty.io) hf
    rwa [hround hf] at h
  | true =>
    intro hf
    have h := Infer.lam_sound (hA rfl d) Red.refl_sound (full_tr (Frame_body (.inl rfl) hf) o (hb.full rfl)) hf
    rwa [hround hf] at h

/-- An application whose function has a function type. -/
theorem TyG.app {f : Bool} {g a A b ta : Expr} (hg : TyG M φ f g (.forallE A b)) (ha : f = true → Full M φ a ta)
    (hd : f = true → Cv M φ ta A) : TyG M φ f (.app g a) (b.instantiate1 a) := by
  refine TyG.of (fun d => ?_) (fun _ _ h => nomatch h)
  refine Infer.app_soundG (env := ⟨[], []⟩) (ta := ta) (tf := .forallE A b) (ty := A) ?_ Red.refl_sound (fun _ => .refl) ?_ ?_
  · cases f
    · exact hg.ty.io d
    · exact hg.full rfl d
  · intro h; cases f
    · exact nomatch h
    · exact ha rfl d
  · intro h; cases f
    · exact nomatch h
    · exact hd rfl d

/-- A λ against a term that is not one. -/
theorem Cv.eta {i : Nat} {A b g A₂ B t : Expr} (o : Opens i A b) (oB : Opens i A B) (og : Fresh i g) (hneu : g.ioNeutral = true)
    (hg : Io M φ g (.forallE A₂ B)) (hA : Cv M φ A A₂)
    (hb : Cv M φ (b.instantiate1 (.fvar i A)) (.app g (.fvar i A)))
    (ht : Full M φ (b.instantiate1 (.fvar i A)) t) (hB : Cv M φ t (B.instantiate1 (.fvar i A))) :
    Cv M φ (.lam A b) g := by
  intro d hf hfg
  have Bo := Frame_body (.inl rfl) hf
  have hBf := Frame_body (.inr rfl) (hg d hfg).1
  obtain ⟨h1, h2, -⟩ := ht _ (Bo.openF o)
  obtain ⟨B', o', hr, -⟩ := abs_result Bo o h1.2.1 h2
  have hg0 : ∀ x, g.instantiate1 x = g := fun x => Expr.instantiate1_eq_self hfg.2.1
  have hbody := defEq_tr (b₂ := .app g (.bvar 0)) Bo
    ⟨Bo.dom, by simp only [Expr.WScoped]; exact ⟨hfg.1, trivial⟩, by simp only [Expr.looseBVarsBounded, Bool.and_eq_true]; exact ⟨Expr.looseBVarsBounded_mono (Nat.zero_le 1) hfg.2.1, by simp⟩,
      fun l hl => hfg.2.2 l (by simpa [Expr.fvarLeaves] using hl)⟩ o
    ⟨o.ws, fun l hl => og l (by simpa [Expr.fvarLeaves] using hl)⟩ (by simpa [Expr.instantiate1, hg0, Cv] using hb)
  have hTB := defEq_tr (d := d) (b₁ := t.abstract1 i) (b₂ := B) B' ⟨Bo.dom, hBf.ws, hBf.lb, hBf.lv⟩ o' oB (by rw [hr]; exact hB)
  exact DefEq.eta_sound hneu (hg d) Red.refl_sound (hA.symm d) (by simpa [Expr.instantiate1, hg0] using hbody)
    (full_tr Bo o ht) hTB hf hfg

end NM.Sh
