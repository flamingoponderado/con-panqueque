import ConPanqueque.Lift.Sem

/-!
# Lift kit: the loop rule

A lifted loop is `PM.while cond body vs`: `whileN` with the clock as fuel.  `while_rule` is the
one way to prove something about it: an invariant `I` on the loop-carried locals and the state,
and a postcondition `Q` on the outcome of the whole loop.  One obligation, the step: from a
state in `I` the condition evaluates; if it is zero `Q` holds of falling through; otherwise the
clock is not zero, and the outcome of the body is in `LoopStep`: a normal end or a `continue`
gives `I` again at a smaller clock, a `break` or any other outcome (return, exception, time-out,
final event, fault) gives `Q`.

Termination needs no separate variant: the clock is the variant.  A proof that wants "the loop
ends within `n` iterations" puts `n - (iterations so far) ≤ clock` into `I` and gets
`clock ≠ 0` from it; a proof that allows time-outs puts them into `Q`.
-/

namespace ConPanqueque.Lift

variable {σ : Type}

/-- What one iteration must establish (`c` is the clock before the iteration). -/
def LoopStep (I : List W → St σ → Prop) (Q : Out σ SR → Prop) (c : Nat) : Out σ SR → Prop
  | .ret (.norm vs') s' => s'.clock < c ∧ I vs' s'
  | .ret (.cont vs') s' => s'.clock < c ∧ I vs' s'
  | .ret (.brk vs') s' => Q (.ret (.norm vs') s')
  | o => Q o

theorem whileN_rule {cond : List W → St σ → Option W} {body : List W → PM σ SR}
    (I : List W → St σ → Prop) (Q : Out σ SR → Prop)
    (step : ∀ vs s, I vs s → ∃ w, cond vs s = some w ∧
      (w = 0 → Q (.ret (.norm vs) s)) ∧
      (w ≠ 0 → s.clock ≠ 0 ∧ LoopStep I Q s.clock (body vs s.dec))) :
    ∀ (n : Nat) (vs : List W) (s : St σ), s.clock ≤ n → I vs s →
      Q (PM.whileN cond body n vs s) := by
  intro n
  induction n with
  | zero =>
    intro vs s hn hI
    obtain ⟨w, hw, h0, h1⟩ := step vs s hI
    unfold PM.whileN
    simp only [hw]
    by_cases hz : w = 0
    · simp only [hz, ite_true]; exact h0 hz
    · exact absurd (Nat.le_zero.mp hn) (h1 hz).1
  | succ n ih =>
    intro vs s hn hI
    obtain ⟨w, hw, h0, h1⟩ := step vs s hI
    unfold PM.whileN
    simp only [hw]
    by_cases hz : w = 0
    · simp only [hz, ite_true]; exact h0 hz
    · obtain ⟨hc, hb⟩ := h1 hz
      simp only [hz, hc, ite_false]
      rcases hm : body vs s.dec with ⟨(vs' | vs' | vs' | r), s'⟩ | ⟨id, r, s'⟩ | s' | ⟨ev, s'⟩ | _
      all_goals (rw [hm] at hb; simp only [LoopStep] at hb)
      · exact ih vs' s' (by omega) hb.2
      · exact hb
      · exact ih vs' s' (by omega) hb.2
      · exact hb
      · exact hb
      · exact hb
      · exact hb
      · exact hb

/-- **The loop rule.** -/
theorem while_rule {cond : List W → St σ → Option W} {body : List W → PM σ SR}
    (I : List W → St σ → Prop) (Q : Out σ SR → Prop)
    (step : ∀ vs s, I vs s → ∃ w, cond vs s = some w ∧
      (w = 0 → Q (.ret (.norm vs) s)) ∧
      (w ≠ 0 → s.clock ≠ 0 ∧ LoopStep I Q s.clock (body vs s.dec)))
    (vs : List W) (s : St σ) (hI : I vs s) : Q (PM.while cond body vs s) :=
  whileN_rule I Q step s.clock vs s (Nat.le_refl _) hI

end ConPanqueque.Lift
