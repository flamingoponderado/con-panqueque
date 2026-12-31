import ConPanqueque.Lift.Wp
import ConPanqueque.Lift.Probe

/-!
# Lift kit: the probe loop of an open-addressing table, in the `wp` calculus

`wp_probe`: one obligation, for the loop body at slot `i` holding `o`.  If the body goes on, it
moves to the next slot and `o` is an entry of another key; if it does not, it may use that `o` is
what the table has for the key (`OA.get`).
-/

namespace ConPanqueque.Lift
open Flapjack Flapjack.Pancake.PanLang ConPanqueque.Lift.Model

variable {σ : Type}

/-- The rule for a loop with a condition.  A stop at slot `i` holding `o` may use that the probe
ends there. -/
theorem wp_probeC {ι κ : Type} [DecidableEq κ] {key : ι → κ} {home : κ → Nat}
    {slots : List (Option ι)} (hI : OA.Inv key home slots) (k : κ)
    {cond : List W → St σ → Option W} {body : List W → PM σ SR}
    (loc : Nat → List W) (P : St σ → Prop)
    {Q : SR → St σ → Prop} {X : MlS → W → St σ → Prop}
    (step : ∀ (i : Nat) (o : Option ι) (s : St σ), P s → slots[i]? = some o →
      ((∀ x, o = some x → key x = k) →
        OA.probe key slots (home k) k slots.length 0 = some (i, o)) →
      ∃ w, cond (loc i) s = some w ∧ (w = 0 → Q (.norm (loc i)) s) ∧ (w ≠ 0 →
        wp (body (loc i)) (loopQ (fun vs s' =>
          vs = loc (if i + 1 = slots.length then 0 else i + 1) ∧
          P s' ∧ ∃ x, o = some x ∧ key x ≠ k) Q) X s.dec))
    {s : St σ} (hP : P s) : wp (PM.while cond body (loc (home k))) Q X s := by
  have hpos := hI.pos
  obtain ⟨j, r, hp⟩ := probe_ends hI k
  refine wp_while (fun vs s' => P s' ∧ ∃ e, vs = loc (OA.at_ slots.length (home k) e) ∧
      OA.probe key slots (home k) k (slots.length - e) e = some (j, r)) ?_ ⟨hP, 0, ?_, hp⟩
  · rintro vs s' ⟨hP', e, rfl, hpe⟩
    obtain ⟨f, hf⟩ : ∃ f, slots.length - e = f + 1 := by
      cases h : slots.length - e with
      | zero => rw [h, OA.probe] at hpe; cases hpe
      | succ f => exact ⟨f, rfl⟩
    have hf' : slots.length - (e + 1) = f := by omega
    obtain ⟨o, ho⟩ := OA.get_in (slots := slots) (OA.at_lt (home k) e hpos)
    rw [hf, OA.probe, ho] at hpe
    obtain ⟨w, hw, h0, h1⟩ := step _ o s' hP' ho (fun hk => by
      rw [hp]
      cases o with
      | none => exact hpe.symm
      | some x => simp only [hk x rfl, ite_true] at hpe; exact hpe.symm)
    refine ⟨w, hw, h0, fun hn => (h1 hn).imp (fun a s2 ha => ?_) (fun _ _ _ x => x)⟩
    have go : ∀ vs', (vs' = loc (if OA.at_ slots.length (home k) e + 1 = slots.length then 0
        else OA.at_ slots.length (home k) e + 1) ∧ P s2 ∧ ∃ x, o = some x ∧ key x ≠ k) →
        P s2 ∧ ∃ e, vs' = loc (OA.at_ slots.length (home k) e) ∧
          OA.probe key slots (home k) k (slots.length - e) e = some (j, r) := by
      rintro vs' ⟨rfl, h2, x, rfl, hx⟩
      simp only [hx, ite_false] at hpe
      exact ⟨h2, e + 1, by rw [at_succ _ _ _ hpos], by rw [hf']; exact hpe⟩
    cases a with
    | norm vs' => exact go vs' ha
    | cont vs' => exact go vs' ha
    | brk vs' => exact ha
    | retv w => exact ha
  · unfold OA.at_; rw [Nat.add_zero, Nat.mod_eq_of_lt (hI.home_lt k)]

/-- The rule for `while 1`, with the table's answer instead of the slot. -/
theorem wp_probe {ι κ : Type} [DecidableEq κ] {key : ι → κ} {home : κ → Nat}
    {slots : List (Option ι)} (hI : OA.Inv key home slots) (k : κ) {body : List W → PM σ SR}
    (loc : Nat → List W) (P : St σ → Prop) (dec : ∀ s, P s → P s.dec)
    {Q : SR → St σ → Prop} {X : MlS → W → St σ → Prop}
    (step : ∀ (i : Nat) (o : Option ι) (s : St σ), P s → slots[i]? = some o →
      ((∀ x, o = some x → key x = k) → OA.get key home slots k = o) →
      wp (body (loc i)) (loopQ (fun vs s' => vs = loc (if i + 1 = slots.length then 0 else i + 1) ∧
        P s' ∧ ∃ x, o = some x ∧ key x ≠ k) Q) X s)
    {s : St σ} (hP : P s) : wp (PM.while (fun _ _ => some 1) body (loc (home k))) Q X s :=
  wp_probeC hI k loc P (fun i o s hs ho hg => ⟨1, rfl, fun h => absurd h (by decide), fun _ =>
    step i o s.dec (dec s hs) ho (fun hk => by rw [OA.get, hg hk])⟩) hP

end ConPanqueque.Lift
