import ConPanqueque.NM.Whnf
import ConLeche.Model.Rules.DefEqSound

/-!
# NM/OracleKit: ready-made discharges of `Oracle.Sound`'s fields

What units 3 and 4 need to turn their own rows into the oracle's (PROOF-ARCH §10):

* `InferAt.toIO` — a full-grade row is an io row (`Oracle.Sound.inferIO` from full inference);
* `PtAt.of_full` — `is_proof` from FULL rows: the subject's type has a type that reduces to a
  sort that is zero at every valuation.  (The io-grade route, con-leche's `prop_pt_io`, recurses
  over a `Rules.Infer` DERIVATION of the type and takes `Rules.Red` derivations; the machine has
  neither, so `is_proof` should be justified at the full grade, or at the io grade only where
  the type is visibly no ∀: `PtAt.of_io`.)
* `case3Static` — the part of `iota_case3` that walks nothing, with `case3Static_sound`.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V]

variable {d : Nat}

theorem InferAt.toIO {M : Name → List Nat → V} {e t : Expr} (h : InferAt M d e t) :
    InferIOAt M d e t := by
  intro φ hf
  obtain ⟨hft, hsub, hX⟩ := h φ hf
  exact ⟨hft, hsub, fun σ hσ _ => IORelN.of_mem (hX σ hσ).2.1 (hX σ hσ).2.2⟩

/-- **A proof, from full rows**: `e : t`, `t : tt`, `tt` reduces to a sort that is zero at
every level valuation. -/
theorem PtAt.of_full {M : Name → List Nat → V} {e t tt : Expr} {w : Level}
    (h1 : InferAt M d e t) (h2 : InferAt M d t tt) (h3 : RedAt M d tt (.sort w))
    (hw : ∀ φ : Name → Nat, w.eval φ = 0) : PtAt M d e := by
  intro φ hf σ hσ _
  obtain ⟨hft, hsub, hX⟩ := h1 φ hf
  obtain ⟨-, -, hmem⟩ := hX σ hσ
  obtain ⟨hftt, hsub2, hY⟩ := h2 φ hft
  obtain ⟨-, hwtt, hmem2⟩ := hY σ (hσ.of_subset hsub)
  obtain ⟨-, -, hZ⟩ := h3 φ hftt
  obtain ⟨-, heq⟩ := hZ σ ((hσ.of_subset hsub).of_subset hsub2) hwtt.1 hwtt.2.ne_pt
  rw [heq, eval_sort, hw φ] at hmem2
  exact mem_univ_zero hmem2 hmem

/-- **A proof, from an io row** whose type is the point's own (`PropPt`). -/
theorem PtAt.of_io {M : Name → List Nat → V} {e tp : Expr} (hio : InferIOAt M d e tp)
    (hpt : ∀ φ, PropPt M φ d tp) : PtAt M d e := by
  intro φ hf σ hσ hg
  obtain ⟨hftp, hsubtp, hX⟩ := hio φ hf
  exact hpt φ hftp σ _ (hσ.of_subset hsubtp) (hX σ hσ hg).1

/-- **The static part of `iota_case3`**: `false` (no certificate) at a K recursor, at a family
recorded as never zero at this number of levels, and at a family whose type ends in a sort
that is never zero at these levels.  The walk of a definition-headed former is not attempted
(`true`: the certificates run). -/
def case3Static (env : Env) (isK : Bool) (T : Name) (us : List Level) : Bool :=
  !(iotaNoCert env.find? isK T us.length ||
    match ctorFamily env.find? T with
    | some (cvT, _) => decide (cvT.levelParams.length = us.length) && formerNeverZero cvT us
    | none => false)

theorem case3Static_sound {env : Env} (m : EnvModel V env) {isK : Bool} {cj T : Name}
    {us : List Level} {cvj : ConstantVal} {cnP cnF : Nat}
    (hctor : env.find? cj = some (.ctorInfo cvj cnP cnF T))
    (h : case3Static env isK T us = false) (φ : Name → Nat) :
    IotaCaseSem env m.M φ isK cvj us false := by
  obtain ⟨us₀, hh⟩ := m.wf.ctorHead hctor
  unfold case3Static at h
  simp only [Bool.not_eq_eq_eq_not, Bool.not_false, Bool.or_eq_true] at h
  rcases h with h | h
  · exact iotaNoCert_sem m hh h
  · split at h
    · rename_i cvT caps hfam
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      cases isK with
      | true => exact IotaCase.k_sound
      | false => exact IotaCase.never_sound (by rw [ctorTypeFamilyS_eq hh]; exact hfam) h.1 h.2
    · exact nomatch h

end NM

#print axioms NM.PtAt.of_full
#print axioms NM.case3Static_sound
