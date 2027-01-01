import ConPanqueque.NM.Sh.Rules
import ConLeche.Model.Rules.InferSoundG
import ConLeche.Model.Rules.CertsSound
import ConLeche.Model.Rules.OpenKit
import ConLeche.Verify.TeleOpen

/-!
# NM/Sh/Chk: terms checked against a type, constructor telescopes, and the domains of a telescope

`Chk e A`: `e` is a member of `A` wherever `A` is a type.  This is what the program finds when it walks a λ together with
a function type; nothing is said of the leaves of `A`.
-/

namespace NM.Sh
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory ConLeche.Model.Rules
open ConLeche.SetTheory.Tower (TeleS FitsS)

universe w
variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {φ : Name → Nat}

variable (M φ) in
/-- checked against a type -/
def Chk (e A : Expr) : Prop := ∀ d, Frame d e → Frame d A → ∀ σ : Nat → V, FvarsOk M φ σ e → FvarsOk M φ σ A →
  WellDenotedTy M φ σ ρ₀ A → WellDenoted M φ σ ρ₀ e ∧ eval M φ σ ρ₀ e ∈ˢ eval M φ σ ρ₀ A

theorem Chk.of {e t A : Expr} (h : Full M φ e t) (hA : Cv M φ t A) : Chk M φ e A := by
  intro d hf hfA σ hσ hσA hT
  obtain ⟨hft, hs, hrow⟩ := h d hf
  obtain ⟨hw, hTt, hm⟩ := hrow σ hσ
  have he := hA d hft hfA σ (hσ.of_subset hs) hσA hTt.1 hT.1 hTt.2.ne_pt hT.2.ne_pt
  exact ⟨hw, he ▸ hm⟩

theorem Chk.redTy {e A A' : Expr} (hr : Rd M φ A A') (h : Chk M φ e A') : Chk M φ e A := by
  intro d hf hfA σ hσ hσA hT
  obtain ⟨hfA', hs, hred⟩ := hr.sem d hfA
  obtain ⟨hw', he⟩ := hred σ hσA hT.1 hT.2.ne_pt
  rw [he]
  exact h d hf hfA' σ hσ (hσA.of_subset hs) ⟨hw', he ▸ hT.2⟩

/-- A term with a sort is a type. -/
theorem Full.isTy {A : Expr} {u : Level} (h : Full M φ A (.sort u)) {d : Nat} (hf : Frame d A) {σ : Nat → V} (hσ : FvarsOk M φ σ A) :
    WellDenotedTy M φ σ ρ₀ A := by
  obtain ⟨hw, -, hm⟩ := (h d hf).2.2 σ hσ
  rw [eval_sort] at hm
  exact ⟨hw, IsTy_of_mem_univ hm⟩

/-- A λ against a function type, opened at a variable of the function type's domain. -/
theorem Chk.lam {i : Nat} {D D' b B : Expr} (o : Opens i D' b) (oB : Opens i D' B)
    (hD : D = D' ∨ ∃ u, Full M φ D (.sort u) ∧ Cv M φ D D')
    (h : Chk M φ (b.instantiate1 (.fvar i D')) (B.instantiate1 (.fvar i D'))) : Chk M φ (.lam D b) (.forallE D' B) := by
  intro d hf hfA σ hσ hσA hT
  have Be := Frame_body (.inl rfl) hf
  have BA := Frame_body (.inr rfl) hfA
  obtain ⟨-, -, -, -, sD, sb⟩ := Frame.binder (.inl rfl) hf
  obtain ⟨-, -, -, -, sD', sB⟩ := Frame.binder (.inr rfl) hfA
  obtain ⟨hTD', hTB⟩ := WD_forallE_hoist hT.1
  have hdom : WellDenotedTy M φ σ ρ₀ D ∧ eval M φ σ ρ₀ D = eval M φ σ ρ₀ D' := by
    rcases hD with rfl | ⟨u, h1, h2⟩
    · exact ⟨hTD', rfl⟩
    · have hTD := h1.isTy Be.dom (hσ.of_subset sD)
      exact ⟨hTD, h2 d Be.dom BA.dom σ (hσ.of_subset sD) (hσA.of_subset sD') hTD.1 hTD'.1 hTD.2.ne_pt hTD'.2.ne_pt⟩
  have key : ∀ x, x ∈ˢ eval M φ σ ρ₀ D' → WellDenoted M φ σ (push x ρ₀) b ∧ eval M φ σ (push x ρ₀) b ∈ˢ eval M φ σ (push x ρ₀) B := by
    intro x hx
    have h1 := h (max d (i + 1)) ((Body.mk BA.dom Be.ws Be.lb Be.lv).openF o) (BA.openF oB) (setF σ i x)
      (FvarsOk_openF (hσA.of_subset sD') (hσ.of_subset sb) o.dom o.fresh hx hTD')
      (FvarsOk_openF (hσA.of_subset sD') (hσA.of_subset sB) oB.dom oB.fresh hx hTD')
      ⟨(WD_openF oB.fresh x ρ₀).mpr (hTB x hx).1, by rw [eval_openF oB.fresh]; exact (hTB x hx).2⟩
    rw [WD_openF o.fresh, eval_openF o.fresh, eval_openF oB.fresh] at h1
    exact h1
  refine ⟨?_, ?_⟩
  · rw [WD_lam]
    exact ⟨hdom.1.1, hdom.1.2, fun x hx => (key x (hdom.2 ▸ hx)).1⟩
  · rw [eval_lam, eval_forallE, hdom.2]
    exact lamV_mem (fun x hx => (key x hx).2) fun x hx => (hTB x hx).2

/-- A `let`, its value checked. -/
theorem Chk.letE {T v b A : Expr} {u : Level} (hT : Full M φ T (.sort u)) (hv : Chk M φ v T) (h : Chk M φ (b.instantiate1 v) A) :
    Chk M φ (.letE T v b) A := by
  intro d hf hfA σ hσ hσA hTA
  obtain ⟨hfv, hsv, hf', hsub⟩ := Frame.zeta hf
  have hfT : Frame d T ∧ LeavesSub T (.letE T v b) := by
    obtain ⟨h1, h2, h3⟩ := hf
    simp only [Expr.WScoped] at h1
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h2
    have hs : LeavesSub T (.letE T v b) := fun l hl => by simp [Expr.fvarLeaves, hl]
    exact ⟨⟨h1.1, h2.1.1, fun l hl => h3 l (hs l hl)⟩, hs⟩
  obtain ⟨hwv, -⟩ := hv d hfv hfT.1 σ (hσ.of_subset hsv) (hσ.of_subset hfT.2) (hT.isTy hfT.1 (hσ.of_subset hfT.2))
  obtain ⟨h1, h2⟩ := h d hf' hfA σ (hσ.of_subset hsub) hσA hTA
  exact ⟨(WD_zeta hfv.2.1).mpr ⟨hwv, h1⟩, by rw [eval_zeta hfv.2.1]; exact h2⟩

theorem TyG.letE {f : Bool} {T v b t : Expr} {u : Level} (hT : f = true → Full M φ T (.sort u)) (hv : f = true → Chk M φ v T)
    (h : TyG M φ f (b.instantiate1 v) t) : TyG M φ f (.letE T v b) t := by
  refine TyG.of (fun d => ?_) (fun _ _ h => nomatch h)
  cases f with
  | false => exact Infer.letE_soundG (g := .io) (tv := .bvar 0) (fun h => nomatch h) (h.ty.io d)
  | true =>
    intro hf
    obtain ⟨hfv, hsv, hf', hsub⟩ := Frame.zeta hf
    obtain ⟨hft, hts, hrow⟩ := h.full rfl d hf'
    have hfT : Frame d T ∧ LeavesSub T (.letE T v b) := by
      obtain ⟨h1, h2, h3⟩ := hf
      simp only [Expr.WScoped] at h1
      simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h2
      have hs : LeavesSub T (.letE T v b) := fun l hl => by simp [Expr.fvarLeaves, hl]
      exact ⟨⟨h1.1, h2.1.1, fun l hl => h3 l (hs l hl)⟩, hs⟩
    refine ⟨hft, LeavesSub.trans hts hsub, fun σ hσ => ?_⟩
    obtain ⟨hwv, -⟩ := hv rfl d hfv hfT.1 σ (hσ.of_subset hsv) (hσ.of_subset hfT.2) ((hT rfl).isTy hfT.1 (hσ.of_subset hfT.2))
    obtain ⟨h1, h2, h3⟩ := hrow σ (hσ.of_subset hsub)
    exact ⟨(WD_zeta hfv.2.1).mpr ⟨hwv, h1⟩, h2, by rw [eval_zeta hfv.2.1]; exact h3⟩

/-- An application, its argument checked against the domain. -/
theorem TyG.appC {f : Bool} {g a A b : Expr} (hg : TyG M φ f g (.forallE A b)) (ha : f = true → Chk M φ a A) :
    TyG M φ f (.app g a) (b.instantiate1 a) := by
  cases f with
  | false => exact TyG.app (ta := A) hg (fun h => nomatch h) (fun h => nomatch h)
  | true =>
    refine TyG.ofFull (fun d hfr => ?_) (fun _ _ h => nomatch h)
    obtain ⟨hff, hfa⟩ := Frame.app hfr
    obtain ⟨hpif, htfsub, hrowF⟩ := hg.full rfl d hff
    obtain ⟨hfty, hwb, hbb, hLb, hsty, hsb⟩ := Frame.binder (Or.inr rfl) hpif
    obtain ⟨hres, hsubr⟩ := Frame.inst hwb hbb hLb hfa
    have hpiF : LeavesSub (.forallE A b) (.app g a) := LeavesSub.trans htfsub LeavesSub.app_fn
    refine ⟨hres, fun l hl => (hsubr l hl).elim (fun h => hpiF l (hsb l h)) (LeavesSub.app_arg l), fun σ hσ => ?_⟩
    obtain ⟨hgf, hgtf, hmf⟩ := hrowF σ (hσ.of_subset LeavesSub.app_fn)
    obtain ⟨hgty, hTty, hgbody, hTbody⟩ := (WD_forallE M φ σ ρ₀ A b) ▸ hgtf.1
    obtain ⟨hga, hma⟩ := ha rfl d hfa hfty σ (hσ.of_subset LeavesSub.app_arg) (hσ.of_subset (LeavesSub.trans hsty hpiF)) ⟨hgty, hTty⟩
    rw [eval_forallE] at hmf
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · rw [WD_app]; exact ⟨hgf, hga, appliesTo_of_mem_piV hmf hTty hma⟩
    · rw [WD_inst0 hfa.2.1 b hga]; exact hgbody _ hma
    · rw [eval_inst0 hfa.2.1]; exact hTbody _ hma
    · rw [eval_app, eval_inst0 hfa.2.1]; exact app_mem_piV hmf hma

/-- A term checked against a closed type has that type. -/
theorem TyG.ofChk {f : Bool} {e A : Expr} {u : Level} (hn : ∀ x y, e ≠ .forallE x y) (hc : A.hasFvar = false) (hb : A.looseBVarsBounded 0 = true)
    (hA : Full M φ A (.sort u)) (h : Chk M φ e A) : TyG M φ f e A := by
  refine TyG.ofFull (fun d hf => ?_) hn
  obtain ⟨h1, h2, h3⟩ := frame_closed (M := M) (φ := φ) (d := d) (σ := σ₀) hc hb
  refine ⟨h1, h2 _, fun σ hσ => ?_⟩
  have hσA : FvarsOk M φ σ A := hσ.of_subset (h2 _)
  have hT := hA.isTy h1 hσA
  obtain ⟨h4, h5⟩ := h d hf h1 σ hσ hσA hT
  exact ⟨h4, hT, h5⟩

/-! ## The arguments of a constructor -/

theorem Certs.cons {a A B : Expr} {as : List Expr} (ha : Chk M φ a A) (h : ∀ d, CertsFSem M φ d (B.instantiate1 a) as) (d : Nat) :
    CertsFSem M φ d (.forallE A B) (a :: as) := by
  intro hfT hargs σ hσT hσa hwT
  have hfarg := hargs a List.mem_cons_self
  have hσarg := hσa a List.mem_cons_self
  obtain ⟨hfty, hwb, hbb, hLb, hsty, hsb⟩ := Frame.binder (Or.inr rfl) hfT
  obtain ⟨hfbi, hsubbi⟩ := Frame.inst hwb hbb hLb hfarg
  have hσbi : FvarsOk M φ σ (B.instantiate1 a) := fun l hl => (hsubbi l hl).elim (fun h => hσT l (hsb l h)) (hσarg l)
  rw [WD_forallE] at hwT
  obtain ⟨hwty, hIty, hwbody, -⟩ := hwT
  obtain ⟨hokA, hmemA⟩ := ha d hfarg hfty σ hσarg (hσT.of_subset hsty) ⟨hwty, hIty⟩
  obtain ⟨hgrest, hfit⟩ := h d hfbi (fun x hx => hargs x (List.mem_cons_of_mem a hx)) σ hσbi
    (fun x hx => hσa x (List.mem_cons_of_mem a hx)) ((WD_inst0 hfarg.2.1 B hokA).mpr (hwbody _ hmemA))
  refine ⟨fun x hx => ?_, hmemA, hfit⟩
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact hokA
  · exact hgrest x hx'

/-! ## The domains of a telescope that are propositions -/

variable (M φ) in
/-- `C` has the binders, and the domains marked in `ns` are propositions. -/
def Rows (ns : List Bool) (C : Expr) : Prop :=
  (C.stripPis ns.length).isSome = true ∧ ∀ d, Frame d C → ∀ σ : Nat → V, FvarsOk M φ σ C → WellDenoted M φ σ ρ₀ C →
    ∀ j, ns[j]? = some true → ∀ zs : List V, FitsS (evalTele M φ σ j ρ₀ C) zs → eval M φ σ (pushList zs ρ₀) (piDom j C) ∈ˢ (univ 0 : V)

/-- A telescope under an opened variable. -/
theorem tele_openK {σ : Nat → V} {i : Nat} {A : Expr} (x : V) : ∀ (j k : Nat) (ρ : BVarIdx → V) (C : Expr), Fresh i C → (C.stripPis (j + 1)).isSome = true →
    ∀ zs : List V, (FitsS (evalTele M φ (setF σ i x) j ρ (C.instantiate1 (.fvar i A) k)) zs ↔ FitsS (evalTele M φ σ j (instE k x ρ) C) zs) ∧
      (FitsS (evalTele M φ σ j (instE k x ρ) C) zs →
        eval M φ (setF σ i x) (pushList zs ρ) (piDom j (C.instantiate1 (.fvar i A) k)) = eval M φ σ (pushList zs (instE k x ρ)) (piDom j C))
  | 0, k, ρ, .forallE D B, hF, _, zs => by
    have hD : Fresh i D := fun l hl => hF l (by simp [Expr.fvarLeaves, hl])
    refine ⟨by simp [evalTele], fun h => ?_⟩
    cases zs with
    | nil => simpa [Expr.instantiate1, piDom, piBody, pushList] using eval_openK hD x k ρ
    | cons z zs => exact absurd h (by simp [evalTele, FitsS])
  | j + 1, k, ρ, .forallE D B, hF, hs, zs => by
    have hD : Fresh i D := fun l hl => hF l (by simp [Expr.fvarLeaves, hl])
    have hB : Fresh i B := fun l hl => hF l (by simp [Expr.fvarLeaves, hl])
    have hs' : (B.stripPis (j + 1)).isSome = true := by simpa [Expr.stripPis] using hs
    cases zs with
    | nil => exact ⟨by simp [Expr.instantiate1, evalTele, FitsS], fun h => absurd h (by simp [evalTele, FitsS])⟩
    | cons z zs =>
      have ih := tele_openK (σ := σ) (i := i) (A := A) x j (k + 1) (push z ρ) B hB hs' zs
      rw [← push_instE] at ih
      refine ⟨?_, fun h => ?_⟩
      · simp only [Expr.instantiate1, evalTele, FitsS, eval_openK hD x k ρ, ih.1]
      · simp only [evalTele, FitsS] at h
        simpa [Expr.instantiate1, piDom, piBody, pushList] using ih.2 h.2

theorem Rows.nil {C : Expr} : Rows M φ [] C := ⟨by simp [Expr.stripPis], fun _ _ _ _ _ j h => by simp at h⟩

theorem Rows.cons {i : Nat} {A B : Expr} {n : Bool} {ns : List Bool} (o : Opens i A B)
    (hA : n = true → ∃ w, Io M φ A (.sort w) ∧ w.eval φ = 0) (h : Rows M φ ns (B.instantiate1 (.fvar i A))) : Rows M φ (n :: ns) (.forallE A B) := by
  have hsB : (B.stripPis ns.length).isSome = true := by
    exact ConLeche.Verify.stripPis_instantiate1_fvar_isSome_rev _ _ h.1
  refine ⟨by simpa [Expr.stripPis] using hsB, fun d hf σ hσ hw j hj zs hfit => ?_⟩
  have Bo := Frame_body (.inr rfl) hf
  obtain ⟨-, -, -, -, sA, sB⟩ := Frame.binder (.inr rfl) hf
  obtain ⟨hTA, hTB⟩ := WD_forallE_hoist hw
  cases j with
  | zero =>
    obtain ⟨w, h1, h2⟩ := hA (by simpa using hj)
    cases zs with
    | cons z zs => exact absurd hfit (by simp [evalTele, FitsS])
    | nil =>
      have hm := IORel.mem_of_red (env := ⟨[], []⟩) (d := d) ((h1 d Bo.dom).2.2 σ (hσ.of_subset sA) hTA.1).1 hTA.2.ne_pt .refl (fun _ _ h => nomatch h)
      have := hm.2
      rw [eval_sort, h2] at this
      simpa [piDom, piBody, pushList] using this
  | succ j =>
    cases zs with
    | nil => exact absurd hfit (by simp [evalTele, FitsS])
    | cons z zs =>
      simp only [evalTele, FitsS] at hfit
      have hj' : ns[j]? = some true := by simpa using hj
      have hlt : j < ns.length := (List.getElem?_eq_some_iff.mp hj').1
      have hs' : (B.stripPis (j + 1)).isSome = true := stripPis_mono hsB (by omega)
      have tl := tele_openK (M := M) (φ := φ) (σ := σ) (i := i) (A := A) z j 0 ρ₀ B o.fresh hs' zs
      rw [instE_zero] at tl
      have := h.2 (max d (i + 1)) (Bo.openF o) (setF σ i z) (FvarsOk_openF (hσ.of_subset sA) (hσ.of_subset sB) o.dom o.fresh hfit.1 hTA)
        ((WD_openF o.fresh z ρ₀).mpr (hTB z hfit.1).1) j hj' zs (tl.1.mpr hfit.2)
      rw [tl.2 hfit.2] at this
      simpa [piDom, piBody, pushList] using this

end NM.Sh
