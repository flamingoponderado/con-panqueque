import ConPanqueque.Lift.Trial.PqCv
import ConPanqueque.NM.L2.InstallG

/-!
# Trial: what a quotient record stores

**`q_hit`**: a record at one of the two forms of its pin is a hit of `quotPinHit`, and the form is the one that con-leche finds.  **`q_ci`**: the constants, spelled out.
-/

namespace ConPanqueque.Lift.Front
open ConLeche

/-- The kinds of the records, as the program counts them. -/
def qkd : Nat → QuotKind
  | 0 => .type | 1 => .ctor | 2 => .lift | 3 => .ind | _ => .sound

theorem q_hit {k : Nat} (hk : k ≤ 4) {l : Bool} (hl : l = true → k = 0 ∨ k = 4) {cv : ConstantVal} (hn : cv.levelParams.Nodup) (h : AtPin (quotPinOf l (qkd k)).toConstantVal cv) :
    quotLifted (qkd k) cv = l ∧ quotPinHit (qkd k) cv = true ∧ quotAt (qkd k) cv = (quotPinOf l (qkd k)).atLps cv.levelParams := by
  have e : quotLifted (qkd k) cv = l := by
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    cases l with
    | true => rcases hl rfl with rfl | rfl <;> exact hitAt_of hn h
    | false =>
      rcases hk with rfl | rfl | rfl | rfl | rfl
      · exact Bool.eq_false_iff.2 fun c => quot_one ((atPin_of (pin := quotAOf true) c).2.2.symm.trans h.2.2)
      · rfl
      · rfl
      · rfl
      · exact Bool.eq_false_iff.2 fun c => sound_one ((atPin_of (pin := quotSoundAOf true) c).2.2.symm.trans h.2.2)
  refine ⟨e, ?_, ?_⟩
  · unfold quotPinHit; rw [e]; exact hitAt_of hn h
  · unfold quotAt; rw [e]

/-- **The constants of the quotient.** -/
theorem q_ci {k : Nat} (hk : k ≤ 4) {l : Bool} (hl : l = true → k = 0 ∨ k = 4) {cv : ConstantVal} (h : AtPin (quotPinOf l (qkd k)).toConstantVal cv) :
    ((quotPinOf l (qkd k)).atLps cv.levelParams).toConstantVal = cv ∧ cv.name ∉ NM.L2.litNeeds ∧ cv.levelParams ≠ [] ∧
    ((k = 0 ∧ (quotPinOf l (qkd k)).atLps cv.levelParams = .indInfo cv {}) ∨ (k = 1 ∧ (quotPinOf l (qkd k)).atLps cv.levelParams = .ctorInfo cv 2 1 quotName) ∨
     ((k = 2 ∨ k = 3) ∧ ∃ rhs, (quotPinOf l (qkd k)).atLps cv.levelParams = .recInfo cv (7 - k) (7 - k) false [⟨quotMkName, 1, .levels [.param (cv.levelParams.headD .anonymous)], rhs⟩] ∧
        rhs.lamBody (7 - k + 1) = .app (.bvar (4 - k)) (.bvar 0)) ∨
     (k = 4 ∧ (quotPinOf l (qkd k)).atLps cv.levelParams = .axiomInfo cv)) := by
  have he := h.eq
  have hc : ((quotPinOf l (qkd k)).atLps cv.levelParams).toConstantVal = (quotPinOf l (qkd k)).toConstantVal.atLps cv.levelParams := by
    cases quotPinOf l (qkd k) <;> rfl
  have h1 : cv.levelParams.length = _ := h.1
  have h2 : cv.name = _ := h.2.1
  refine ⟨hc.trans he.symm, ?_, ?_, ?_⟩
  · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rw [h2]
    cases l <;> rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro c
    rw [c] at h1
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    cases l <;> rcases this with rfl | rfl | rfl | rfl | rfl <;> exact absurd h1 (by decide)
  · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · refine .inl ⟨rfl, ?_⟩
      cases l <;> exact congrArg (ConstantInfo.indInfo · {}) he.symm
    · refine .inr (.inl ⟨rfl, ?_⟩)
      cases l <;> exact congrArg (ConstantInfo.ctorInfo · 2 1 quotName) he.symm
    · refine .inr (.inr (.inl ⟨.inl rfl, ?_⟩))
      obtain rfl : l = false := by cases l with | false => rfl | true => exact absurd (hl rfl) (by decide)
      obtain ⟨n, ls, ty⟩ := cv
      match ls, h1 with
      | [a, b], _ => exact ⟨_, congrArg (ConstantInfo.recInfo · 5 5 false _) he.symm, rfl⟩
    · refine .inr (.inr (.inl ⟨.inr rfl, ?_⟩))
      obtain rfl : l = false := by cases l with | false => rfl | true => exact absurd (hl rfl) (by decide)
      obtain ⟨n, ls, ty⟩ := cv
      match ls, h1 with
      | [a], _ => exact ⟨_, congrArg (ConstantInfo.recInfo · 4 4 false _) he.symm, rfl⟩
    · refine .inr (.inr (.inr ⟨rfl, ?_⟩))
      cases l <;> exact congrArg ConstantInfo.axiomInfo he.symm

/-- **The record of the quotient**, from what the program tests. -/
theorem q_run {env : Env} {k : Nat} (hk : k ≤ 4) {l : Bool} (hl : l = true → k = 0 ∨ k = 4) {cv : ConstantVal} (hn : cv.levelParams.Nodup) (h : AtPin (quotPinOf l (qkd k)).toConstantVal cv)
    (hp : quotPredsOk env.find? (qkd k) = true) (hf : k = 4 → quotStoredLifted env.find? = l) (hfr : env.find? cv.name = none) :
    Semantics.DeclQuotRun env (qkd k) cv (env.consC ((quotPinOf l (qkd k)).atLps cv.levelParams)) := by
  obtain ⟨a1, a2, a3⟩ := q_hit hk hl hn h
  refine ⟨a2, hp, ?_, ?_, by rw [a3]⟩
  · by_cases e : k = 4
    · subst e; show (_ == _) = true; rw [hf rfl, show quotLifted .sound cv = l from a1]; exact beq_self_eq_true _
    · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> rfl
  · rw [a3, show ((quotPinOf l (qkd k)).atLps cv.levelParams).name = cv.name from congrArg ConstantVal.name (q_ci hk hl h).1, hfr]; rfl
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.q_run
#print axioms ConPanqueque.Lift.Front.q_ci
