import ConPanqueque.Lift.Loop

/-!
# Lift kit: a weakest-precondition calculus for lifted functions

`wp m Q X s`: from `s` the lifted `m` does not fault; a normal result satisfies `Q`, an exception
`X`; **a time-out or a final FFI event is allowed**; and the clock does not grow.

Soundness needs no more: the compiler theorem asks that the Pancake semantics is never `error`,
and a verdict exists only on runs that end.  So a proof does not count clock units and does not
prove termination: a loop needs an invariant and nothing else (`wp_while`), because "the clock
does not grow" is part of `wp`, and a call needs the callee's `wp` and nothing else (`wp_call`).

All rules are backward: the goal is `wp` of a combinator, the premises are about its parts.
-/

namespace ConPanqueque.Lift
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact

variable {σ α β : Type}

/-- The outcome satisfies the postconditions and leaves at most `c` clock units. -/
def Sat (Q : α → St σ → Prop) (X : MlS → W → St σ → Prop) (c : Nat) : Out σ α → Prop
  | .ret a s => Q a s ∧ s.clock ≤ c
  | .exn id w s => X id w s ∧ s.clock ≤ c
  | .timeout _ => True
  | .final _ _ => True
  | .fault => False

def wp (m : PM σ α) (Q : α → St σ → Prop) (X : MlS → W → St σ → Prop) (s : St σ) : Prop :=
  Sat Q X s.clock (m s)

theorem Sat.mono {Q Q' : α → St σ → Prop} {X X' : MlS → W → St σ → Prop} {c c' : Nat}
    {o : Out σ α} (h : Sat Q X c o) (hc : c ≤ c') (hQ : ∀ a s, s.clock ≤ c → Q a s → Q' a s)
    (hX : ∀ i w s, s.clock ≤ c → X i w s → X' i w s) : Sat Q' X' c' o := by
  cases o with
  | ret a s => exact ⟨hQ _ _ h.2 h.1, Nat.le_trans h.2 hc⟩
  | exn i w s => exact ⟨hX _ _ _ h.2 h.1, Nat.le_trans h.2 hc⟩
  | timeout s => trivial
  | final e s => trivial
  | fault => exact h.elim

/-- **Consequence**: how a proved specification is used. -/
theorem wp.imp {m : PM σ α} {Q Q' : α → St σ → Prop} {X X' : MlS → W → St σ → Prop} {s : St σ}
    (h : wp m Q X s) (hQ : ∀ a s', Q a s' → Q' a s') (hX : ∀ i w s', X i w s' → X' i w s') :
    wp m Q' X' s :=
  Sat.mono h (Nat.le_refl _) (fun a s' _ => hQ a s') (fun i w s' _ => hX i w s')

theorem wp_pure {a : α} {Q : α → St σ → Prop} {X : MlS → W → St σ → Prop} {s : St σ}
    (h : Q a s) : wp (PM.pure a) Q X s := ⟨h, Nat.le_refl _⟩

theorem wp_throw {i : MlS} {w : W} {Q : α → St σ → Prop} {X : MlS → W → St σ → Prop} {s : St σ}
    (h : X i w s) : wp (PM.throw i w) Q X s := ⟨h, Nat.le_refl _⟩

theorem wp_ev {f : St σ → Option α} {k : α → PM σ β} {Q : β → St σ → Prop}
    {X : MlS → W → St σ → Prop} {s : St σ} {a : α} (hf : f s = some a) (h : wp (k a) Q X s) :
    wp (PM.ev f k) Q X s := by
  simp only [wp, PM.ev, hf]; exact h

theorem wp_upd {f : (W → W) → Option (W → W)} {k : PM σ α} {Q : α → St σ → Prop}
    {X : MlS → W → St σ → Prop} {s : St σ} {m : W → W} (hf : f s.mem = some m)
    (h : wp k Q X { s with mem := m }) : wp (PM.upd f k) Q X s := by
  simp only [wp, PM.upd, hf]; exact h

theorem wp_ite {p : Prop} [Decidable p] {m n : PM σ α} {Q : α → St σ → Prop}
    {X : MlS → W → St σ → Prop} {s : St σ} (h1 : p → wp m Q X s) (h2 : ¬p → wp n Q X s) :
    wp (if p then m else n) Q X s := by
  by_cases h : p
  · rw [ite_eq_left h]; exact h1 h
  · rw [ite_eq_right h]; exact h2 h

/-- The postcondition of the first part of `m ; k`. -/
def seqQ (k : List W → PM σ SR) (Q : SR → St σ → Prop) (X : MlS → W → St σ → Prop) :
    SR → St σ → Prop
  | .norm vs, s => wp (k vs) Q X s
  | r, s => Q r s

theorem wp_seqS {m : PM σ SR} {k : List W → PM σ SR} {Q : SR → St σ → Prop}
    {X : MlS → W → St σ → Prop} {s : St σ} (h : wp m (seqQ k Q X) X s) :
    wp (PM.seqS m k) Q X s := by
  unfold wp at h ⊢
  simp only [PM.seqS]
  rcases hm : m s with ⟨(vs | vs | vs | r), s'⟩ | ⟨i, r, s'⟩ | s' | ⟨e, s'⟩ | _ <;> rw [hm] at h
  · exact Sat.mono h.1 h.2 (fun _ _ _ x => x) (fun _ _ _ _ x => x)
  all_goals exact h

/-- Falling through with `M`, and nothing else. -/
def normQ (M : List W → St σ → Prop) : SR → St σ → Prop
  | .norm vs, s => M vs s
  | _, _ => False

/-- `m ; k` through an assertion between them, where `m` can only fall through (or throw): the
continuation is then proved once for all branches of `m`. -/
theorem wp_seqM (M : List W → St σ → Prop) {m : PM σ SR} {k : List W → PM σ SR}
    {Q : SR → St σ → Prop} {X : MlS → W → St σ → Prop} {s : St σ} (h : wp m (normQ M) X s)
    (hk : ∀ vs s', M vs s' → wp (k vs) Q X s') : wp (PM.seqS m k) Q X s :=
  wp_seqS (h.imp (fun r s' hr => match r, hr with | .norm vs, hr => hk vs s' hr) (fun _ _ _ x => x))

/-- Falling through with `M`; any other end as `Q` says. -/
def midQ (M : List W → St σ → Prop) (Q : SR → St σ → Prop) : SR → St σ → Prop
  | .norm vs, s => M vs s
  | r, s => Q r s

/-- `wp_seqM` where `m` may also return, break or continue. -/
theorem wp_seqI (M : List W → St σ → Prop) {m : PM σ SR} {k : List W → PM σ SR}
    {Q : SR → St σ → Prop} {X : MlS → W → St σ → Prop} {s : St σ} (h : wp m (midQ M Q) X s)
    (hk : ∀ vs s', M vs s' → wp (k vs) Q X s') : wp (PM.seqS m k) Q X s :=
  wp_seqS (h.imp (fun r s' hr => match r, hr with
    | .norm vs, hr => hk vs s' hr
    | .brk _, hr => hr
    | .cont _, hr => hr
    | .retv _, hr => hr) (fun _ _ _ x => x))

def popQ (f : List W → List W) (Q : SR → St σ → Prop) : SR → St σ → Prop
  | .norm vs, s => Q (.norm (f vs)) s
  | .brk vs, s => Q (.brk (f vs)) s
  | .cont vs, s => Q (.cont (f vs)) s
  | .retv w, s => Q (.retv w) s

theorem wp_popS {f : List W → List W} {m : PM σ SR} {Q : SR → St σ → Prop}
    {X : MlS → W → St σ → Prop} {s : St σ} (h : wp m (popQ f Q) X s) :
    wp (PM.popS f m) Q X s := by
  unfold wp at h ⊢
  simp only [PM.popS]
  rcases hm : m s with ⟨(vs | vs | vs | r), s'⟩ | ⟨i, r, s'⟩ | s' | ⟨e, s'⟩ | _ <;> rw [hm] at h <;>
    exact h

/-- The body of a function must `return`. -/
def retQ (Q : W → St σ → Prop) : SR → St σ → Prop
  | .retv w, s => Q w s
  | _, _ => False

theorem wp_retS {m : PM σ SR} {Q : W → St σ → Prop} {X : MlS → W → St σ → Prop} {s : St σ}
    (h : wp m (retQ Q) X s) : wp (PM.retS m) Q X s := by
  unfold wp at h ⊢
  simp only [PM.retS]
  rcases hm : m s with ⟨(vs | vs | vs | r), s'⟩ | ⟨i, r, s'⟩ | s' | ⟨e, s'⟩ | _ <;> rw [hm] at h
  · exact h.1.elim
  · exact h.1.elim
  · exact h.1.elim
  all_goals exact h

theorem wp_tick {k : PM σ SR} {Q : SR → St σ → Prop} {X : MlS → W → St σ → Prop} {s : St σ}
    (h : wp k Q X s.dec) : wp (PM.tick k) Q X s := by
  unfold wp at h ⊢
  simp only [PM.tick]
  by_cases hc : s.clock = 0
  · rw [ite_eq_left hc]; trivial
  · rw [ite_eq_right hc]
    exact Sat.mono h (Nat.sub_le _ _) (fun _ _ _ x => x) (fun _ _ _ _ x => x)

/-- **A call**: the callee's specification, then the continuations. -/
theorem wp_call {m : PM σ W} {onRet : W → PM σ α} {onExn : MlS → W → PM σ α}
    {Q : α → St σ → Prop} {X : MlS → W → St σ → Prop} {s : St σ}
    (h : wp m (fun w => wp (onRet w) Q X) (fun i w => wp (onExn i w) Q X) s.dec) :
    wp (PM.call m onRet onExn) Q X s := by
  unfold wp at h ⊢
  simp only [PM.call]
  by_cases hc : s.clock = 0
  · rw [ite_eq_left hc]; trivial
  · rw [ite_eq_right hc]
    have hd : s.dec.clock ≤ s.clock := Nat.sub_le _ _
    rcases hm : m s.dec with ⟨w, s'⟩ | ⟨i, r, s'⟩ | s' | ⟨e, s'⟩ | _ <;> rw [hm] at h
    · exact Sat.mono h.1 (Nat.le_trans h.2 hd) (fun _ _ _ x => x) (fun _ _ _ _ x => x)
    · exact Sat.mono h.1 (Nat.le_trans h.2 hd) (fun _ _ _ x => x) (fun _ _ _ _ x => x)
    · trivial
    · trivial
    · exact h

/-- The postcondition of a loop body for the invariant `I`. -/
def loopQ (I : List W → St σ → Prop) (Q : SR → St σ → Prop) : SR → St σ → Prop
  | .norm vs, s => I vs s
  | .cont vs, s => I vs s
  | .brk vs, s => Q (.norm vs) s
  | .retv w, s => Q (.retv w) s

/-- **A loop**: an invariant, nothing else. -/
theorem wp_while {cond : List W → St σ → Option W} {body : List W → PM σ SR}
    {Q : SR → St σ → Prop} {X : MlS → W → St σ → Prop} (I : List W → St σ → Prop)
    (step : ∀ vs s, I vs s → ∃ w, cond vs s = some w ∧ (w = 0 → Q (.norm vs) s) ∧
      (w ≠ 0 → wp (body vs) (loopQ I Q) X s.dec))
    {vs : List W} {s : St σ} (hI : I vs s) : wp (PM.while cond body vs) Q X s := by
  suffices H : ∀ (n : Nat) (vs : List W) (s : St σ), s.clock ≤ n → I vs s →
      Sat Q X s.clock (PM.whileN cond body n vs s) from H s.clock vs s (Nat.le_refl _) hI
  intro n
  induction n with
  | zero =>
    intro vs s hn hI
    obtain ⟨w, hw, h0, -⟩ := step vs s hI
    unfold PM.whileN; simp only [hw]
    by_cases hz : w = 0
    · rw [ite_eq_left hz]; exact ⟨h0 hz, Nat.le_refl _⟩
    · rw [ite_eq_right hz, ite_eq_left (Nat.le_zero.mp hn)]; trivial
  | succ n ih =>
    intro vs s hn hI
    obtain ⟨w, hw, h0, h1⟩ := step vs s hI
    unfold PM.whileN; simp only [hw]
    by_cases hz : w = 0
    · rw [ite_eq_left hz]; exact ⟨h0 hz, Nat.le_refl _⟩
    · rw [ite_eq_right hz]
      by_cases hc : s.clock = 0
      · rw [ite_eq_left hc]; trivial
      · rw [ite_eq_right hc]
        have hb := h1 hz
        have hd : s.dec.clock = s.clock - 1 := rfl
        unfold wp at hb
        rcases hm : body vs s.dec with ⟨(vs' | vs' | vs' | r), s'⟩ | ⟨i, r, s'⟩ | s' | ⟨e, s'⟩ | _ <;>
          rw [hm] at hb
        · exact Sat.mono (ih vs' s' (by have := hb.2; omega) hb.1) (by have := hb.2; omega)
            (fun _ _ _ x => x) (fun _ _ _ _ x => x)
        · exact ⟨hb.1, by have := hb.2; show s'.clock ≤ _; omega⟩
        · exact Sat.mono (ih vs' s' (by have := hb.2; omega) hb.1) (by have := hb.2; omega)
            (fun _ _ _ x => x) (fun _ _ _ _ x => x)
        · exact ⟨hb.1, by have := hb.2; show s'.clock ≤ _; omega⟩
        · exact ⟨hb.1, by have := hb.2; show s'.clock ≤ _; omega⟩
        · trivial
        · trivial
        · exact hb

/-! ### Memory -/

theorem wp_ld64 {C : Ctx} {a : W} {k : W → PM σ α} {Q : α → St σ → Prop}
    {X : MlS → W → St σ → Prop} {s : St σ} (hd : C.dom a = true) (h : wp (k (s.mem a)) Q X s) :
    wp (PM.ev (fun s => ld64 C s.mem a) k) Q X s :=
  wp_ev (by simp only [ld64, hd, ite_true]) h

/-- One backward step through a combinator; stops at memory accesses, calls, loops and leaves. -/
macro "wp_step" : tactic => `(tactic| first
  | apply wp_retS | apply wp_seqS | apply wp_popS | apply wp_pure | apply wp_throw
  | (apply wp_ite <;> intro _))

end ConPanqueque.Lift
