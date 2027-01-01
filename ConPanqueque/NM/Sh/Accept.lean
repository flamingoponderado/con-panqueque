import ConPanqueque.NM.Sh.Der
import ConPanqueque.NM.Sem

/-!
# NM/Sh/Accept: what the core on shared terms says of a record

`Settled env cv v thm`: the statement has a sort and the value is checked against it, by the rules (`Der`).  In every model of the
environment that gives the obligations of a record (`ValueRows`, `PropRows`).
-/

namespace NM.Sh
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory ConLeche.Model.Rules

universe w
variable {V : Type w} [SetTheory V] {env : Env}

/-- A record that the core has settled. -/
def Settled (env : Env) (ty v : Expr) (thm : Bool) : Prop :=
  ∃ u, Der env (.ty true ty (.sort u)) ∧ Der env (.chk v ty) ∧ (thm = true → LZero u)

theorem Settled.rows {cv : ConstantVal} {v : Expr} {thm : Bool} (h : Settled env cv.type v thm) (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    (hc : cv.type.hasFvar = false) (hb : cv.type.looseBVarsBounded 0 = true) (hcv : v.hasFvar = false) (hbv : v.looseBVarsBounded 0 = true) :
    ValueRows m.M cv v ∧ (thm = true → PropRows m.M cv) := by
  obtain ⟨u, h1, h2, h3⟩ := h
  have key : ∀ φ : Name → Nat, WellDenotedTy m.M φ σ₀ ρ₀ cv.type ∧ Sem.eval m.M φ σ₀ ρ₀ cv.type ∈ˢ (univ (u.eval φ) : V) := fun φ => by
    obtain ⟨hf, -, hσ⟩ := frame_closed (d := 0) (M := m.M) (φ := φ) (σ := σ₀) hc hb
    have hs := (h1.sound m (hin φ)).full rfl
    refine ⟨hs.isTy hf hσ, ?_⟩
    have := ((hs 0 hf).2.2 σ₀ hσ).2.2
    rwa [eval_sort] at this
  refine ⟨fun φ => ?_, fun ht φ => ?_⟩
  · obtain ⟨hf, -, hσ⟩ := frame_closed (d := 0) (M := m.M) (φ := φ) (σ := σ₀) hc hb
    obtain ⟨hfv, -, hσv⟩ := frame_closed (d := 0) (M := m.M) (φ := φ) (σ := σ₀) hcv hbv
    exact ⟨(key φ).1, h2.sound m (hin φ) 0 hfv hf σ₀ hσv hσ (key φ).1⟩
  · have := (key φ).2
    rw [h3 ht φ] at this
    rwa [univ_zero] at this

end NM.Sh

#print axioms NM.Sh.Settled.rows
