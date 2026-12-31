import ConPanqueque.NM.Gate
import ConLeche.Semantics.EvalClose
import ConLeche.Model.OfListCert

/-!
# NM/Closed: what a checked closed statement says

The gates of the program ask the engine for closed statements only: a certificate's conclusion closed over its variables, and an equation `a ≡ b : T` as Leibniz' statement
`∀ xs (P : T → Prop), P a → P b`.  `Thm`: the statement is a type and has an inhabitant.  **`thm_at`**: the conclusion is inhabited at every valuation of the variables that fits; **`leib`**: the two sides
have the same value there.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory

universe w
variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {φ : Name → Nat}

/-- A closed statement that was checked. -/
def Thm (M : Name → List Nat → V) (e : Expr) : Prop := ∀ φ : Name → Nat, WellDenotedTy M φ σ₀ ρ₀ e ∧ ∃ w, w ∈ˢ eval M φ σ₀ ρ₀ e

theorem Thm.of_rows {cv : ConstantVal} {value : Expr} (h : ValueRows M cv value) : Thm M cv.type := fun φ => ⟨(h φ).1, _, (h φ).2.2⟩

/-- No loose bound variable, and free variables below `d` only. -/
def Sco (d : Nat) (e : Expr) : Prop := e.fvarsBelow d ∧ e.looseBVarsBounded 0 = true

/-- Every type of a telescope from `i` on is over the variables before it. -/
def ScT : Nat → List Expr → Prop
  | _, [] => True
  | i, b :: bs => Sco i b ∧ ScT (i + 1) bs

theorem ScT.append : ∀ {bs cs : List Expr} {i : Nat}, ScT i bs → ScT (i + bs.length) cs → ScT i (bs ++ cs)
  | [], _, _, _, h => h
  | b :: bs, cs, i, h, h' => ⟨h.1, h.2.append (by rw [show i + 1 + bs.length = i + (b :: bs).length by simp; omega]; exact h')⟩

theorem ScT.get : ∀ {bs : List Expr} {i k : Nat} (_ : ScT i bs) (hk : k < bs.length), Sco (i + k) bs[k]
  | b :: bs, i, 0, h, _ => h.1
  | b :: bs, i, k + 1, h, hk => by
    have := h.2.get (k := k) (by simpa using hk)
    rwa [show i + 1 + k = i + (k + 1) by omega] at this

theorem abs1_below {i : Nat} : ∀ {e : Expr} {k : Nat}, e.fvarsBelow (i + 1) → (e.abstract1 i k).fvarsBelow i := by
  intro e
  induction e <;> intro k h <;> simp_all [Expr.fvarsBelow, Expr.abstract1]
  split
  · trivial
  · simp only [Expr.fvarsBelow]; omega

theorem abs1_loose {i : Nat} : ∀ {e : Expr} {k : Nat}, e.looseBVarsBounded k = true → (e.abstract1 i k).looseBVarsBounded (k + 1) = true := by
  intro e
  induction e <;> intro k h <;> simp_all [Expr.looseBVarsBounded, Expr.abstract1]
  · omega
  · split <;> simp [Expr.looseBVarsBounded]

/-- **A closed telescope is over the variables before it.** -/
theorem close_sco {body : Expr} : ∀ {bs : List Expr} {i : Nat}, ScT i bs → Sco (i + bs.length) body → Sco i (closeTelescope bs i body)
  | [], _, _, h => h
  | b :: bs, i, h, hb => by
    have ih := close_sco (body := body) h.2 (by rw [show i + 1 + bs.length = i + (b :: bs).length by simp; omega]; exact hb)
    refine ⟨⟨h.1.1, abs1_below ih.1⟩, ?_⟩
    simp only [closeTelescope, Expr.looseBVarsBounded, h.1.2, Bool.true_and]
    exact abs1_loose ih.2

theorem closeOk_of {body : Expr} : ∀ {bs : List Expr} {i : Nat}, ScT i bs → Sco (i + bs.length) body → CloseOk closeTelescope i bs body
  | [], _, _, _ => trivial
  | b :: bs, i, h, hb => by
    have hb' : Sco (i + 1 + bs.length) body := by rw [show i + 1 + bs.length = i + (b :: bs).length by simp; omega]; exact hb
    have ih := close_sco (body := body) h.2 hb'
    exact ⟨ih.2, ih.1, closeOk_of h.2 hb'⟩

omit [SetTheory V] in
/-- A valuation that already holds the value. -/
theorem setF_id (σ : Nat → V) (i : Nat) : setF σ i (σ i) = σ := by
  funext l
  unfold setF
  split
  · rename_i h; rw [h]
  · rfl

/-- **An inhabited closed telescope, read at a valuation that fits.** -/
theorem tele_at {body : Expr} {σ : Nat → V} : ∀ {bs : List Expr} {i : Nat} {w : V}, CloseOk closeTelescope i bs body → WellDenotedTy M φ σ ρ₀ (closeTelescope bs i body) → w ∈ˢ eval M φ σ ρ₀ (closeTelescope bs i body) →
    (∀ k (h : k < bs.length), σ (i + k) ∈ˢ eval M φ σ ρ₀ bs[k]) → WellDenotedTy M φ σ ρ₀ body ∧ ∃ w, w ∈ˢ eval M φ σ ρ₀ body
  | [], _, w, _, h1, h2, _ => ⟨h1, w, h2⟩
  | b :: bs, i, w, ⟨hb, hw, hok⟩, h1, h2, h3 => by
    have h0 : σ i ∈ˢ eval M φ σ ρ₀ b := h3 0 (by simp)
    have e1 := eval_abstract1F (M := M) (φ := φ) (d := i) (σ i) (k := 0) (σ := σ) (ρ := ρ₀) hb hw
    have e2 := WD_abstract1F (M := M) (φ := φ) (d := i) (σ i) (k := 0) (σ := σ) (ρ := ρ₀) hb hw
    rw [setF_id, instE_zero] at e1 e2
    have h1' := h1.1
    simp only [closeTelescope, WD_forallE] at h1'
    simp only [closeTelescope, eval_forallE] at h2
    refine tele_at (w := SetTheory.app w (σ i)) hok ⟨e2.1 (h1'.2.2.1 _ h0), by rw [← e1]; exact h1'.2.2.2 _ h0⟩ (by rw [← e1]; exact app_mem_piV h2 h0) fun k hk => ?_
    have := h3 (k + 1) (by simpa using hk)
    rwa [show i + (k + 1) = i + 1 + k by omega] at this

/-- A closed statement at any valuation. -/
theorem Thm.any {e : Expr} (h : Thm M e) (hc : e.fvarsBelow 0) (φ : Name → Nat) (σ : Nat → V) : WellDenotedTy M φ σ ρ₀ e ∧ ∃ w, w ∈ˢ eval M φ σ ρ₀ e := by
  have e1 := eval_congr_σ (M := M) (φ := φ) (d := 0) (σ := σ₀) (σ' := σ) (fun l h => absurd h (Nat.not_lt_zero l)) ρ₀ hc
  have e2 := WD_congr_σ (M := M) (φ := φ) (d := 0) (σ := σ₀) (σ' := σ) (fun l h => absurd h (Nat.not_lt_zero l)) ρ₀ hc
  obtain ⟨⟨a, b⟩, c⟩ := h φ
  exact ⟨⟨e2.1 a, by rw [← e1]; exact b⟩, by rw [← e1]; exact c⟩

/-- **A certificate's closed statement**: its conclusion is inhabited at every valuation that fits. -/
theorem thm_at {tys : List Expr} {i : Nat} {concl : Expr} (h : Thm M (closeTelescope tys i concl)) (hc : (closeTelescope tys i concl).fvarsBelow 0) (ht : ScT i tys) (hs : Sco (i + tys.length) concl) (φ : Name → Nat) {σ : Nat → V}
    (hf : ∀ k (h : k < tys.length), σ (i + k) ∈ˢ eval M φ σ ρ₀ tys[k]) : WellDenotedTy M φ σ ρ₀ concl ∧ ∃ w, w ∈ˢ eval M φ σ ρ₀ concl := by
  obtain ⟨a, w, b⟩ := h.any hc φ σ
  exact tele_at (closeOk_of ht hs) a b hf

/-! ### Leibniz' statement -/

/-- `P a → P b` for the variable `P` at the level `d`. -/
def leibBody (d : Nat) (T a b : Expr) : Expr := .forallE (.app (.fvar d (.forallE T (.sort .zero))) a) (.app (.fvar d (.forallE T (.sort .zero))) b)

/-- `∀ xs (P : T → Prop), P a → P b`. -/
def leibStmt (i : Nat) (tys : List Expr) (T a b : Expr) : Expr := closeTelescope (tys ++ [.forallE T (.sort .zero)]) i (leibBody (i + tys.length) T a b)

theorem Sco.mono {d d' : Nat} {e : Expr} (h : Sco d e) (hd : d ≤ d') : Sco d' e := ⟨Expr.fvarsBelow_mono hd h.1, h.2⟩

/-- Being the value `a`, as a truth value over the type `A`. -/
noncomputable def isV (A a : V) : V := lamV A fun x => truthVal (x = a)

theorem isV_of {A a x : V} (h : x ∈ˢ A) : SetTheory.app (isV A a) x = truthVal (x = a) := app_lamV h

theorem isV_mem {A a : V} : isV A a ∈ˢ piV A fun _ => (univ 0 : V) := lamV_mem (fun _ _ => by rw [univ_zero]; exact truthVal_mem_univZero _) fun _ _ => IsTy_univ 0

/-- Where the predicate applies to `x` with a type as the answer, `x` is in its domain. -/
theorem isV_dom {A a x : V} (h : AppliesTo (isV A a) x) (ht : IsTy (SetTheory.app (isV A a) x)) : x ∈ˢ A := by
  have hne : isV A a ≠ pt := fun e => by rw [e, app_pt] at ht; exact ht.ne_pt rfl
  unfold isV at h hne
  rw [lamV_eq_graph hne] at h
  exact (appliesTo_graph.1 h).2

/-- **Leibniz' statement gives the equality of the values.** -/
theorem leib {i : Nat} {tys : List Expr} {T a b : Expr} (h : Thm M (leibStmt i tys T a b)) (hc : (leibStmt i tys T a b).fvarsBelow 0) (ht : ScT i tys) (hT : Sco (i + tys.length) T) (ha : Sco (i + tys.length) a) (hb : Sco (i + tys.length) b)
    (φ : Name → Nat) {σ : Nat → V} (hf : ∀ k (h : k < tys.length), σ (i + k) ∈ˢ eval M φ σ ρ₀ tys[k]) : eval M φ σ ρ₀ a = eval M φ σ ρ₀ b := by
  let d := i + tys.length
  let P : V := isV (eval M φ σ ρ₀ T) (eval M φ σ ρ₀ a)
  have same : ∀ {e : Expr}, e.fvarsBelow d → eval M φ (setF σ d P) ρ₀ e = eval M φ σ ρ₀ e := fun he => (eval_congr_σ (fun l hl => (setF_lt P hl).symm) ρ₀ he).symm
  have hPT : Sco d (.forallE T (.sort .zero)) := ⟨⟨hT.1, trivial⟩, by simp only [Expr.looseBVarsBounded, hT.2]; rfl⟩
  have hts : ScT i (tys ++ [.forallE T (.sort .zero)]) := ht.append ⟨hPT, trivial⟩
  have hbd : Sco (i + (tys ++ [Expr.forallE T (.sort .zero)]).length) (leibBody d T a b) := by
    rw [show i + (tys ++ [Expr.forallE T (.sort .zero)]).length = d + 1 by rw [List.length_append]; rfl]
    refine ⟨⟨⟨Nat.lt_succ_self _, Expr.fvarsBelow_mono (Nat.le_succ _) ha.1⟩, ⟨Nat.lt_succ_self _, Expr.fvarsBelow_mono (Nat.le_succ _) hb.1⟩⟩, ?_⟩
    simp only [leibBody, Expr.looseBVarsBounded, ha.2, Bool.true_and]
    exact Expr.looseBVarsBounded_mono (Nat.zero_le _) hb.2
  obtain ⟨⟨h1, -⟩, w, h2⟩ := thm_at h hc hts hbd φ (σ := setF σ d P) fun k hk => by
    rw [List.length_append] at hk
    by_cases hk' : k < tys.length
    · rw [List.getElem_append_left hk', setF_lt _ (show i + k < d by omega), same (Expr.fvarsBelow_mono (show i + k ≤ d by omega) (ht.get hk').1)]
      exact hf k hk'
    · obtain rfl : k = tys.length := by simp at hk; omega
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      show setF σ d P d ∈ˢ _
      rw [setF_same, same hPT.1]
      exact isV_mem
  simp only [leibBody, WD_forallE, WD_app, eval_app, eval_fvar] at h1
  simp only [leibBody, eval_forallE, eval_app, eval_fvar] at h2
  obtain ⟨⟨-, -, a1⟩, a2, a3, a4⟩ := h1
  have eP : setF σ (i + tys.length) P (i + tys.length) = P := setF_same _ _ _
  rw [eP, same ha.1] at a1 a2 h2
  have ha' := isV_dom a1 a2
  have h0 : (pt : V) ∈ˢ SetTheory.app P (eval M φ σ ρ₀ a) := by
    show _ ∈ˢ SetTheory.app (isV _ _) _
    rw [isV_of ha']; exact pt_mem_truthVal rfl
  have eb : ∀ x : V, eval M φ (setF σ d P) (push x ρ₀) b = eval M φ σ ρ₀ b := fun x => by
    rw [← same hb.1]
    exact eval_congr_ρ (k := 0) hb.2 fun _ h => absurd h (Nat.not_lt_zero _)
  have a5 := a3 _ (by rw [eP, same ha.1]; exact h0)
  have a6 := a4 _ (by rw [eP, same ha.1]; exact h0)
  rw [eP, eb] at a5 a6
  have hb' := isV_dom a5.2.2 a6
  have h3 := app_mem_piV h2 h0
  rw [eb] at h3
  have h3 : _ ∈ˢ SetTheory.app (isV (eval M φ σ ρ₀ T) (eval M φ σ ρ₀ a)) (eval M φ σ ρ₀ b) := h3
  rw [isV_of hb'] at h3
  exact (of_mem_truthVal h3).symm

/-- **The equation holds**: at every valuation that fits the variables `i ..` of the types `tys`. -/
def EqT (M : Name → List Nat → V) (i : Nat) (tys : List Expr) (a b : Expr) : Prop :=
  ∀ (φ : Name → Nat) (σ : Nat → V), (∀ k (h : k < tys.length), σ (i + k) ∈ˢ eval M φ σ ρ₀ tys[k]) → eval M φ σ ρ₀ a = eval M φ σ ρ₀ b
end NM
#print axioms NM.thm_at
#print axioms NM.leib
