/-!
# NM/S/Monad: the state monad of the stateful machine, and its Hoare rule

`M σ α := σ → Out σ α`: a computation over a state `σ` (the memo tables, the union-find, the
probe budget; PROOF-ARCH §15) with three outcomes:

* `ok a st` — a result and the state after;
* `out st` — the probe budget ran out (PROOF-ARCH §15.6): no result, the state after (every
  write made before is kept); caught only by `M.probe`;
* `err` — an error or the termination fuel ran out; never caught.

`Triple I c Q`: from a state satisfying the invariant `I`, an `ok` outcome satisfies `Q` and its
state satisfies `I`; an `out` outcome's state satisfies `I`; `err` claims nothing.  The step
functions of the stateful machine (`NM/S/*.lean`) are generic in `σ` and `I` and are proved by
these rules only; the tables enter at the fuel knots.
-/

namespace NM

/-- The outcome of a stateful computation. -/
inductive Out (σ : Type) (α : Type) where
  | ok (a : α) (st : σ)
  | out (st : σ)
  | err

/-- **The machine's monad**: state, the probe's "out of budget", errors. -/
def M (σ : Type) (α : Type) : Type := σ → Out σ α

namespace M
variable {σ α β : Type}

@[inline] protected def pure (a : α) : M σ α := fun st => .ok a st

@[inline] protected def bind (x : M σ α) (f : α → M σ β) : M σ β := fun st =>
  match x st with
  | .ok a st' => f a st'
  | .out st' => .out st'
  | .err => .err

instance : Monad (M σ) where
  pure := M.pure
  bind := M.bind

/-- An error (`ERR`, or the termination fuel ran out). -/
def fail : M σ α := fun _ => .err

/-- A pure partial step: `none` is an error. -/
def lift : Option α → M σ α
  | some a => pure a
  | none => fail

/-- The probe budget ran out. -/
def outOfBudget : M σ α := fun st => .out st

/-- **Run as a probe**: "out of budget" becomes the answer `none`, with the state the probe
left; errors propagate. -/
def probe (c : M σ α) : M σ (Option α) := fun st =>
  match c st with
  | .ok a st' => .ok (some a) st'
  | .out st' => .ok none st'
  | .err => .err

def get : M σ σ := fun st => .ok st st
def set (st : σ) : M σ Unit := fun _ => .ok () st
def modify (f : σ → σ) : M σ Unit := fun st => .ok () (f st)

end M

variable {σ α β : Type}

/-- What an outcome must satisfy. -/
def Post (I : σ → Prop) (Q : α → Prop) : Out σ α → Prop
  | .ok a st => Q a ∧ I st
  | .out st => I st
  | .err => True

/-- **The Hoare triple of the stateful machine**: the invariant is kept, a result satisfies
`Q`. -/
def Triple (I : σ → Prop) (c : M σ α) (Q : α → Prop) : Prop := ∀ st, I st → Post I Q (c st)

namespace Triple
variable {I : σ → Prop}

theorem pure {Q : α → Prop} {a : α} (h : Q a) : Triple I (Pure.pure a : M σ α) Q :=
  fun _ hI => ⟨h, hI⟩

theorem fail {Q : α → Prop} : Triple I (M.fail : M σ α) Q := fun _ _ => trivial

theorem outOfBudget {Q : α → Prop} : Triple I (M.outOfBudget : M σ α) Q := fun _ hI => hI

theorem bind {x : M σ α} {f : α → M σ β} {P : α → Prop} {Q : β → Prop} (hx : Triple I x P)
    (hf : ∀ a, P a → Triple I (f a) Q) : Triple I (x >>= f) Q := by
  intro st hI
  have h1 := hx st hI
  show Post I Q (M.bind x f st)
  unfold M.bind
  split
  · rename_i a st' hxs
    rw [hxs] at h1
    exact hf a h1.1 st' h1.2
  · rename_i st' hxs
    rw [hxs] at h1
    exact h1
  · trivial

theorem mono {c : M σ α} {P Q : α → Prop} (h : Triple I c P) (hPQ : ∀ a, P a → Q a) :
    Triple I c Q := by
  intro st hI
  have h1 := h st hI
  cases hc : c st with
  | ok a st' => rw [hc] at h1; exact ⟨hPQ a h1.1, h1.2⟩
  | out st' => rw [hc] at h1; exact h1
  | err => trivial

theorem lift {Q : α → Prop} {o : Option α} (h : ∀ a, o = some a → Q a) :
    Triple I (M.lift o : M σ α) Q := by
  cases o with
  | none => exact Triple.fail
  | some a => exact Triple.pure (h a rfl)

theorem probe {c : M σ α} {Q : α → Prop} (h : Triple I c Q) :
    Triple I (M.probe c) fun o => ∀ a, o = some a → Q a := by
  intro st hI
  have h1 := h st hI
  unfold M.probe
  cases hc : c st with
  | ok a st' =>
    rw [hc] at h1
    exact ⟨fun b hb => (by cases hb; exact h1.1), h1.2⟩
  | out st' => rw [hc] at h1; exact ⟨fun _ hb => (nomatch hb), h1⟩
  | err => trivial

/-- A triple whose postcondition is proved from a hypothesis the computation's shape gives:
the conjunction rule. -/
theorem and {c : M σ α} {P Q : α → Prop} (h1 : Triple I c P) (h2 : Triple I c Q) :
    Triple I c fun a => P a ∧ Q a := by
  intro st hI
  have a1 := h1 st hI
  have a2 := h2 st hI
  cases hc : c st with
  | ok a st' => rw [hc] at a1 a2; exact ⟨⟨a1.1, a2.1⟩, a1.2⟩
  | out st' => rw [hc] at a1; exact a1
  | err => trivial

/-- Reading the state: the result satisfies the invariant. -/
theorem get : Triple I (M.get : M σ σ) I := fun _ hI => ⟨hI, hI⟩

/-- Writing a state that satisfies the invariant. -/
theorem set {st : σ} (h : I st) : Triple I (M.set st) fun _ => True := fun _ _ => ⟨trivial, h⟩

theorem modify {f : σ → σ} (h : ∀ st, I st → I (f st)) : Triple I (M.modify f) fun _ => True :=
  fun st hI => ⟨trivial, h st hI⟩

/-- A successful run, read back: for the top-level theorems. -/
theorem ok {c : M σ α} {Q : α → Prop} (h : Triple I c Q) {st st' : σ} {a : α} (hI : I st)
    (hc : c st = .ok a st') : Q a ∧ I st' := by
  have := h st hI
  rw [hc] at this
  exact this

end Triple

end NM
