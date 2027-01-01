import ConPanqueque.NM.Sh.Transfer
import ConPanqueque.NM.Mask

/-!
# NM/Sh/Ins: several variables at once

The program puts the terms for the variables of several binders in at once (`sc_inst`, `sc_il`), and takes several
variables out at once (`sc_abs`).  Here both are defined on terms (`ins`, `absF`) and related to con-leche's operations on one
variable, in which the rules (`NM/Sh/Der.lean`) are stated.
-/

namespace NM.Sh
open ConLeche ConLeche.Sem

/-- **The `n` terms `v 0 .. v (n - 1)` for the loose variables from `k` on**, `v 0` for the innermost. -/
def ins (v : Nat → Expr) (n : Nat) : Expr → Nat → Expr
  | .bvar i, k => if i < k then .bvar i else if i - k < n then v (i - k) else .bvar (i - n)
  | .fvar i t, _ => .fvar i t
  | .sort u, _ => .sort u
  | .const c us, _ => .const c us
  | .app f a, k => .app (ins v n f k) (ins v n a k)
  | .lam t b, k => .lam (ins v n t k) (ins v n b (k + 1))
  | .forallE t b, k => .forallE (ins v n t k) (ins v n b (k + 1))
  | .letE t x b, k => .letE (ins v n t k) (ins v n x k) (ins v n b (k + 1))
  | .lit l, _ => .lit l
  | .proj s i e, k => .proj s i (ins v n e k)

/-- One more, the innermost. -/
def cons (x : Expr) (v : Nat → Expr) : Nat → Expr
  | 0 => x
  | j + 1 => v j

/-- The terms have no loose variables. -/
def Cl (v : Nat → Expr) (n : Nat) : Prop := ∀ j, j < n → (v j).looseBVarsBounded 0 = true

theorem Cl.cons {v : Nat → Expr} {n : Nat} {x : Expr} (h : Cl v n) (hx : x.looseBVarsBounded 0 = true) : Cl (cons x v) (n + 1) := fun j hj => by
  cases j with
  | zero => exact hx
  | succ j => exact h j (by omega)

theorem bd0 {e : Expr} (h : e.looseBVarsBounded 0 = true) (k : Nat) : e.looseBVarsBounded k = true := Expr.looseBVarsBounded_mono (Nat.zero_le k) h

/-- What has no loose variable from `k` on stays. -/
theorem ins_self {v : Nat → Expr} {n : Nat} : ∀ {e : Expr} {k : Nat}, e.looseBVarsBounded k = true → ins v n e k = e := by
  intro e
  induction e with
  | bvar i => intro k h; simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h; simp [ins, h]
  | fvar | sort | const | lit => intro k _; rfl
  | app f a i1 i2 => intro k h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h; rw [ins, i1 h.1, i2 h.2]
  | lam f a i1 i2 | forallE f a i1 i2 => intro k h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h; rw [ins, i1 h.1, i2 h.2]
  | letE t x b i1 i2 i3 => intro k h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h; rw [ins, i1 h.1.1, i2 h.1.2, i3 h.2]
  | proj s i e i1 => intro k h; simp only [Expr.looseBVarsBounded] at h; rw [ins, i1 h]

theorem ins_zero {v : Nat → Expr} : ∀ (e : Expr) (k : Nat), ins v 0 e k = e := by
  intro e
  induction e with
  | bvar i => intro k; simp [ins]
  | fvar | sort | const | lit => intro k; rfl
  | app f a i1 i2 | lam f a i1 i2 | forallE f a i1 i2 => intro k; rw [ins, i1, i2]
  | letE t x b i1 i2 i3 => intro k; rw [ins, i1, i2, i3]
  | proj s i e i1 => intro k; rw [ins, i1]

/-- Only the variables that occur count. -/
theorem ins_congr {v w : Nat → Expr} {n m : Nat} (hn : n ≤ m) (h : ∀ j, j < n → v j = w j) : ∀ {e : Expr} {k : Nat}, e.looseBVarsBounded (k + n) = true → ins v n e k = ins w m e k := by
  intro e
  induction e with
  | bvar i =>
    intro k hb; simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hb
    simp only [ins]
    by_cases h1 : i < k
    · rw [if_pos h1, if_pos h1]
    · rw [if_neg h1, if_neg h1, if_pos (by omega : i - k < n), if_pos (by omega : i - k < m), h _ (by omega)]
  | fvar | sort | const | lit => intro k _; rfl
  | app f a i1 i2 => intro k h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h; rw [ins, ins, i1 h.1, i2 h.2]
  | lam f a i1 i2 | forallE f a i1 i2 =>
    intro k h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h; rw [ins, ins, i1 h.1, i2 (k := k + 1) (by rw [show k + 1 + n = k + n + 1 by omega]; exact h.2)]
  | letE t x b i1 i2 i3 =>
    intro k h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    rw [ins, ins, i1 h.1.1, i2 h.1.2, i3 (k := k + 1) (by rw [show k + 1 + n = k + n + 1 by omega]; exact h.2)]
  | proj s i e i1 => intro k h; simp only [Expr.looseBVarsBounded] at h; rw [ins, ins, i1 h]

/-- What is put in is closed, so the result has the loose variables below `k` only. -/
theorem ins_bounded {v : Nat → Expr} {n : Nat} (hv : Cl v n) : ∀ {e : Expr} {k : Nat}, e.looseBVarsBounded (k + n) = true → (ins v n e k).looseBVarsBounded k = true := by
  intro e
  induction e with
  | bvar i =>
    intro k hb; simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hb
    simp only [ins]
    split
    · next h => simpa [Expr.looseBVarsBounded] using h
    · rw [if_pos (by omega : i - k < n)]; exact bd0 (hv _ (by omega)) k
  | fvar | sort | const | lit => intro k _; rfl
  | app f a i1 i2 => intro k h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h; simp only [ins, Expr.looseBVarsBounded, i1 h.1, i2 h.2, Bool.and_self]
  | lam f a i1 i2 | forallE f a i1 i2 =>
    intro k h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [ins, Expr.looseBVarsBounded, i1 h.1, i2 (k := k + 1) (by rw [show k + 1 + n = k + n + 1 by omega]; exact h.2), Bool.and_self]
  | letE t x b i1 i2 i3 =>
    intro k h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [ins, Expr.looseBVarsBounded, i1 h.1.1, i2 h.1.2, i3 (k := k + 1) (by rw [show k + 1 + n = k + n + 1 by omega]; exact h.2), Bool.and_self]
  | proj s i e i1 => intro k h; simp only [Expr.looseBVarsBounded] at h; simp only [ins, Expr.looseBVarsBounded, i1 h]

/-- **Under a binder that is then opened**: the same with one term more. -/
theorem ins_cons {v : Nat → Expr} {n : Nat} {x : Expr} (hv : Cl v n) : ∀ (e : Expr) (k : Nat), (ins v n e (k + 1)).instantiate1 x k = ins (cons x v) (n + 1) e k := by
  intro e
  induction e with
  | bvar i =>
    intro k; simp only [ins]
    by_cases h1 : i < k
    · rw [if_pos (by omega : i < k + 1), if_pos h1]; simp [Expr.instantiate1, Nat.ne_of_lt h1, Nat.not_lt.2 (Nat.le_of_lt h1)]
    · rw [if_neg h1]
      by_cases h2 : i = k
      · subst h2; simp [Expr.instantiate1, cons]
      · rw [if_neg (by omega : ¬ i < k + 1)]
        obtain ⟨j, rfl⟩ : ∃ j, i = k + 1 + j := ⟨i - (k + 1), by omega⟩
        rw [show k + 1 + j - (k + 1) = j by omega, show k + 1 + j - k = j + 1 by omega]
        by_cases h3 : j < n
        · rw [if_pos h3, if_pos (by omega : j + 1 < n + 1)]; exact Expr.instantiate1_eq_self (bd0 (hv j h3) k)
        · rw [if_neg h3, if_neg (by omega : ¬ j + 1 < n + 1)]
          simp only [Expr.instantiate1]
          rw [if_neg (by omega : ¬ k + 1 + j - n = k), if_pos (by omega : k + 1 + j - n > k)]; congr 1
  | fvar | sort | const | lit => intro k; rfl
  | app f a i1 i2 => intro k; simp only [ins, Expr.instantiate1, i1, i2]
  | lam f a i1 i2 | forallE f a i1 i2 => intro k; simp only [ins, Expr.instantiate1, i1, i2]
  | letE t x b i1 i2 i3 => intro k; simp only [ins, Expr.instantiate1, i1, i2, i3]
  | proj s i e i1 => intro k; simp only [ins, Expr.instantiate1, i1]

theorem inst_ins {v : Nat → Expr} {x : Expr} (e : Expr) (k : Nat) : e.instantiate1 x k = ins (cons x v) 1 e k := by
  have := ins_cons (v := v) (n := 0) (x := x) (fun j hj => absurd hj (by omega)) e k
  rwa [ins_zero] at this

/-- The leaves of the result. -/
theorem leaves_ins {v : Nat → Expr} {n : Nat} : ∀ (e : Expr) (k : Nat) {l}, l ∈ (ins v n e k).fvarLeaves → l ∈ e.fvarLeaves ∨ ∃ j, j < n ∧ l ∈ (v j).fvarLeaves := by
  intro e
  induction e with
  | bvar i =>
    intro k l h; simp only [ins] at h
    split at h
    · simp [Expr.fvarLeaves] at h
    · split at h
      · next h1 => exact .inr ⟨_, h1, h⟩
      · simp [Expr.fvarLeaves] at h
  | fvar | sort | const | lit => intro k l h; exact .inl h
  | app f a i1 i2 | lam f a i1 i2 | forallE f a i1 i2 =>
    intro k l h; rw [ins, Expr.fvarLeaves, List.mem_append] at h; rw [Expr.fvarLeaves, List.mem_append]
    rcases h with h | h
    · exact (i1 _ h).imp .inl id
    · exact (i2 _ h).imp .inr id
  | letE t x b i1 i2 i3 =>
    intro k l h; rw [ins, Expr.fvarLeaves, List.mem_append, List.mem_append] at h; rw [Expr.fvarLeaves, List.mem_append, List.mem_append]
    rcases h with (h | h) | h
    · exact (i1 _ h).imp (fun h => .inl (.inl h)) id
    · exact (i2 _ h).imp (fun h => .inl (.inr h)) id
    · exact (i3 _ h).imp .inr id
  | proj s i e i1 => intro k l h; rw [ins, Expr.fvarLeaves] at h; rw [Expr.fvarLeaves]; exact i1 _ h

/-! ## Variables out -/

/-- **The variables with a place `f i = some j` become the loose variables `k + j`.** -/
def absF (f : Nat → Option Nat) : Expr → Nat → Expr
  | .bvar i, _ => .bvar i
  | .fvar i t, k => match f i with
    | some j => .bvar (k + j)
    | none => .fvar i t
  | .sort u, _ => .sort u
  | .const c us, _ => .const c us
  | .app g a, k => .app (absF f g k) (absF f a k)
  | .lam t b, k => .lam (absF f t k) (absF f b (k + 1))
  | .forallE t b, k => .forallE (absF f t k) (absF f b (k + 1))
  | .letE t x b, k => .letE (absF f t k) (absF f x k) (absF f b (k + 1))
  | .lit l, _ => .lit l
  | .proj s i e, k => .proj s i (absF f e k)

/-- The variables that stand in the term itself, not in the types of others. -/
def Top (P : Nat → Expr → Prop) : Expr → Prop
  | .fvar i t => P i t
  | .app f a | .lam f a | .forallE f a => Top P f ∧ Top P a
  | .letE t x b => Top P t ∧ Top P x ∧ Top P b
  | .proj _ _ e => Top P e
  | _ => True

theorem Top.of_leaves {P : Nat → Expr → Prop} : ∀ {e : Expr}, (∀ l ∈ e.fvarLeaves, P l.1 l.2) → Top P e := by
  intro e
  induction e with
  | fvar i t => intro h; exact h (i, t) (by rw [Expr.fvarLeaves]; exact List.mem_cons_self ..)
  | bvar | sort | const | lit => intro _; trivial
  | app f a i1 i2 | lam f a i1 i2 | forallE f a i1 i2 =>
    intro h; exact ⟨i1 fun l hl => h l (by rw [Expr.fvarLeaves]; exact List.mem_append_left _ hl), i2 fun l hl => h l (by rw [Expr.fvarLeaves]; exact List.mem_append_right _ hl)⟩
  | letE t x b i1 i2 i3 =>
    intro h
    exact ⟨i1 fun l hl => h l (by rw [Expr.fvarLeaves]; exact List.mem_append_left _ (List.mem_append_left _ hl)),
      i2 fun l hl => h l (by rw [Expr.fvarLeaves]; exact List.mem_append_left _ (List.mem_append_right _ hl)),
      i3 fun l hl => h l (by rw [Expr.fvarLeaves]; exact List.mem_append_right _ hl)⟩
  | proj s i e i1 => intro h; exact i1 fun l hl => h l (by rw [Expr.fvarLeaves]; exact hl)

theorem Top.mono {P Q : Nat → Expr → Prop} (h : ∀ i t, P i t → Q i t) : ∀ {e : Expr}, Top P e → Top Q e := by
  intro e
  induction e with
  | fvar i t => exact h i t
  | bvar | sort | const | lit => intro _; trivial
  | app f a i1 i2 | lam f a i1 i2 | forallE f a i1 i2 => exact fun h => ⟨i1 h.1, i2 h.2⟩
  | letE t x b i1 i2 i3 => exact fun h => ⟨i1 h.1, i2 h.2.1, i3 h.2.2⟩
  | proj s i e i1 => exact i1

/-- **The variables out and in again.** -/
theorem ins_absF {f : Nat → Option Nat} {v : Nat → Expr} {n : Nat} : ∀ {e : Expr} {k : Nat}, e.looseBVarsBounded k = true →
    Top (fun i t => ∀ j, f i = some j → j < n ∧ v j = .fvar i t) e → ins v n (absF f e k) k = e := by
  intro e
  induction e with
  | bvar i => intro k hb _; exact ins_self hb
  | fvar i t =>
    intro k _ h; simp only [absF]
    cases hf : f i with
    | none => rfl
    | some j => obtain ⟨h1, h2⟩ := h j hf; simp only [ins]; rw [if_neg (by omega), Nat.add_sub_cancel_left, if_pos h1, h2]
  | sort | const | lit => intro k _ _; rfl
  | app f a i1 i2 => intro k hb h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb; rw [absF, ins, i1 hb.1 h.1, i2 hb.2 h.2]
  | lam f a i1 i2 | forallE f a i1 i2 => intro k hb h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb; rw [absF, ins, i1 hb.1 h.1, i2 hb.2 h.2]
  | letE t x b i1 i2 i3 =>
    intro k hb h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb; rw [absF, ins, i1 hb.1.1 h.1, i2 hb.1.2 h.2.1, i3 hb.2 h.2.2]
  | proj s i e i1 => intro k hb h; simp only [Expr.looseBVarsBounded] at hb; rw [absF, ins, i1 hb h]

/-- One variable out that stands in no other place than the innermost term. -/
theorem abs_ins {v : Nat → Expr} {n i : Nat} {A : Expr} (hv : ∀ j, j < n → Top (fun l _ => l ≠ i) (v j)) : ∀ {e : Expr} {k : Nat}, Top (fun l _ => l ≠ i) e →
    e.looseBVarsBounded (k + (n + 1)) = true → (ins (cons (.fvar i A) v) (n + 1) e k).abstract1 i k = ins v n e (k + 1) := by
  have self : ∀ {e : Expr} {k : Nat}, Top (fun l _ => l ≠ i) e → e.abstract1 i k = e := by
    intro e
    induction e with
    | fvar l t => intro k h; simp only [Expr.abstract1]; rw [if_neg h]
    | bvar | sort | const | lit => intro k _; rfl
    | app f a i1 i2 | lam f a i1 i2 | forallE f a i1 i2 => intro k h; simp only [Expr.abstract1, i1 h.1, i2 h.2]
    | letE t x b i1 i2 i3 => intro k h; simp only [Expr.abstract1, i1 h.1, i2 h.2.1, i3 h.2.2]
    | proj s i e i1 => intro k h; simp only [Expr.abstract1, i1 h]
  intro e
  induction e with
  | bvar l =>
    intro k _ hb; simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hb
    simp only [ins]
    by_cases h1 : l < k
    · rw [if_pos h1, if_pos (by omega : l < k + 1)]; rfl
    · rw [if_neg h1, if_pos (by omega : l - k < n + 1)]
      by_cases h2 : l = k
      · subst h2; simp [cons, Expr.abstract1]
      · obtain ⟨j, rfl⟩ : ∃ j, l = k + 1 + j := ⟨l - (k + 1), by omega⟩
        rw [if_neg (by omega), show k + 1 + j - k = j + 1 by omega, show k + 1 + j - (k + 1) = j by omega, if_pos (by omega : j < n)]
        exact self (hv j (by omega))
  | fvar l t => intro k h _; simp only [ins, Expr.abstract1]; rw [if_neg h]
  | sort | const | lit => intro k _ _; rfl
  | app f a i1 i2 => intro k h hb; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb; simp only [ins, Expr.abstract1, i1 h.1 hb.1, i2 h.2 hb.2]
  | lam f a i1 i2 | forallE f a i1 i2 =>
    intro k h hb; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [ins, Expr.abstract1, i1 h.1 hb.1, i2 (k := k + 1) h.2 (by rw [show k + 1 + (n + 1) = k + (n + 1) + 1 by omega]; exact hb.2)]
  | letE t x b i1 i2 i3 =>
    intro k h hb; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [ins, Expr.abstract1, i1 h.1 hb.1.1, i2 h.2.1 hb.1.2, i3 (k := k + 1) h.2.2 (by rw [show k + 1 + (n + 1) = k + (n + 1) + 1 by omega]; exact hb.2)]
  | proj s l e i1 => intro k h hb; simp only [Expr.looseBVarsBounded] at hb; simp only [ins, Expr.abstract1, i1 h hb]

theorem absF_bounded {f : Nat → Option Nat} {n : Nat} (hf : ∀ i j, f i = some j → j < n) : ∀ {e : Expr} {k : Nat}, e.looseBVarsBounded k = true → (absF f e k).looseBVarsBounded (k + n) = true := by
  intro e
  induction e with
  | bvar i => intro k h; exact Expr.looseBVarsBounded_mono (Nat.le_add_right k n) h
  | fvar i t =>
    intro k _; simp only [absF]
    cases h : f i with
    | none => rfl
    | some j => have := hf i j h; simp [Expr.looseBVarsBounded]; omega
  | sort | const | lit => intro k _; rfl
  | app f a i1 i2 => intro k h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h; simp only [absF, Expr.looseBVarsBounded, i1 h.1, i2 h.2, Bool.and_self]
  | lam f a i1 i2 | forallE f a i1 i2 =>
    intro k h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h; have := i2 h.2; rw [show k + 1 + n = k + n + 1 by omega] at this
    simp only [absF, Expr.looseBVarsBounded, i1 h.1, this, Bool.and_self]
  | letE t x b i1 i2 i3 =>
    intro k h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h; have := i3 h.2; rw [show k + 1 + n = k + n + 1 by omega] at this
    simp only [absF, Expr.looseBVarsBounded, i1 h.1.1, i2 h.1.2, this, Bool.and_self]
  | proj s i e i1 => intro k h; simp only [Expr.looseBVarsBounded] at h; simp only [absF, Expr.looseBVarsBounded, i1 h]

theorem absF_top {f : Nat → Option Nat} {P : Nat → Expr → Prop} : ∀ {e : Expr} {k : Nat}, Top (fun i t => f i = none → P i t) e → Top P (absF f e k) := by
  intro e
  induction e with
  | fvar i t =>
    intro k h; simp only [absF]
    cases hf : f i with
    | none => exact h hf
    | some j => trivial
  | bvar | sort | const | lit => intro k _; trivial
  | app f a i1 i2 | lam f a i1 i2 | forallE f a i1 i2 => exact fun h => ⟨i1 h.1, i2 h.2⟩
  | letE t x b i1 i2 i3 => exact fun h => ⟨i1 h.1, i2 h.2.1, i3 h.2.2⟩
  | proj s i e i1 => exact fun h => i1 h

theorem leaves_absF {f : Nat → Option Nat} : ∀ (e : Expr) (k : Nat) {l}, l ∈ (absF f e k).fvarLeaves → l ∈ e.fvarLeaves := by
  intro e
  induction e with
  | fvar i t =>
    intro k l h; simp only [absF] at h
    split at h
    · simp [Expr.fvarLeaves] at h
    · exact h
  | bvar | sort | const | lit => intro k l h; exact h
  | app f a i1 i2 | lam f a i1 i2 | forallE f a i1 i2 =>
    intro k l h; rw [absF, Expr.fvarLeaves, List.mem_append] at h; rw [Expr.fvarLeaves, List.mem_append]; exact h.imp (i1 _) (i2 _)
  | letE t x b i1 i2 i3 =>
    intro k l h; rw [absF, Expr.fvarLeaves, List.mem_append, List.mem_append] at h; rw [Expr.fvarLeaves, List.mem_append, List.mem_append]
    exact h.imp (Or.imp (i1 _) (i2 _)) (i3 _)
  | proj s i e i1 => intro k l h; rw [absF, Expr.fvarLeaves] at h; rw [Expr.fvarLeaves]; exact i1 _ h

theorem absF_self {f : Nat → Option Nat} : ∀ {e : Expr} {k : Nat}, Top (fun i _ => f i = none) e → absF f e k = e := by
  intro e
  induction e with
  | fvar i t => intro k h; simp only [absF]; rw [show f i = none from h]
  | bvar | sort | const | lit => intro k _; rfl
  | app f a i1 i2 | lam f a i1 i2 | forallE f a i1 i2 => intro k h; rw [absF, i1 h.1, i2 h.2]
  | letE t x b i1 i2 i3 => intro k h; rw [absF, i1 h.1, i2 h.2.1, i3 h.2.2]
  | proj s i e i1 => intro k h; rw [absF, i1 h]

/-! ## The range kept at a term -/

theorem bounded_of_rng' : ∀ {e : Expr} {k : Nat}, rng e < 65535 → rng e ≤ k → e.looseBVarsBounded k = true := by
  intro e
  induction e with
  | bvar i => intro k hk h; simp only [rng] at h hk; simp only [Expr.looseBVarsBounded, decide_eq_true_eq]; omega
  | fvar | sort | const | lit => intro k _ _; rfl
  | app f a i1 i2 => intro k hk h; simp only [rng] at h hk; simp only [Expr.looseBVarsBounded, Bool.and_eq_true]; exact ⟨i1 (by omega) (by omega), i2 (by omega) (by omega)⟩
  | lam t b i1 i2 | forallE t b i1 i2 =>
    intro k hk h; simp only [rng] at h hk; simp only [Expr.looseBVarsBounded, Bool.and_eq_true]
    have hb := rng_le b
    have h1 : rng b ≤ k + 1 ∧ rng b < 65535 := by
      by_cases c : rng b = 65535
      · rw [c] at hk; omega
      · rw [Nat.div_eq_of_lt (by omega : rng b < 65535)] at h; omega
    exact ⟨i1 (by omega) (by omega), i2 h1.2 h1.1⟩
  | letE t x b i1 i2 i3 =>
    intro k hk h; simp only [rng] at h hk; simp only [Expr.looseBVarsBounded, Bool.and_eq_true]
    have hb := rng_le b
    have h1 : rng b ≤ k + 1 ∧ rng b < 65535 := by
      by_cases c : rng b = 65535
      · rw [c] at hk; omega
      · rw [Nat.div_eq_of_lt (by omega : rng b < 65535)] at h; omega
    exact ⟨⟨i1 (by omega) (by omega), i2 (by omega) (by omega)⟩, i3 h1.2 h1.1⟩
  | proj s i e i1 => intro k hk h; simp only [rng] at h hk; simp only [Expr.looseBVarsBounded]; exact i1 hk h

/-- **The range of a term with terms put in** that have none themselves. -/
theorem rng_ins {v : Nat → Expr} {n : Nat} (hv : ∀ j, j < n → rng (v j) = 0) : ∀ {e : Expr} {k : Nat}, rng e < 65535 → rng e ≤ k + n → rng (ins v n e k) < 65535 ∧ rng (ins v n e k) ≤ k := by
  intro e
  induction e with
  | bvar i =>
    intro k h1 h2; simp only [rng] at h1 h2; rw [ins]
    by_cases c : i < k
    · rw [if_pos c]; simp only [rng]; omega
    · rw [if_neg c, if_pos (by omega), hv _ (by omega)]; omega
  | app f a ihf iha => intro k h1 h2; simp only [rng] at h1 h2; have := ihf (k := k) (by omega) (by omega); have := iha (k := k) (by omega) (by omega); simp only [ins, rng]; omega
  | lam t b iht ihb | forallE t b iht ihb =>
    intro k h1 h2; simp only [rng] at h1 h2; have := rng_le b; have := iht (k := k) (by omega) (by omega); have := ihb (k := k + 1) (by omega) (by omega); simp only [ins, rng]; omega
  | letE t x b iht ihv ihb =>
    intro k h1 h2; simp only [rng] at h1 h2; have := rng_le b; have := iht (k := k) (by omega) (by omega); have := ihv (k := k) (by omega) (by omega); have := ihb (k := k + 1) (by omega) (by omega)
    simp only [ins, rng]; omega
  | proj s i e ih => intro k h1 h2; simp only [rng] at h1 h2; simp only [ins, rng]; exact ih h1 h2
  | _ => intro k _ _; simp [ins, rng]

theorem bounded_of_rng {e : Expr} {k : Nat} (hk : k < 65535) (h : rng e ≤ k) : e.looseBVarsBounded k = true := bounded_of_rng' (by omega) h

end NM.Sh

#print axioms NM.Sh.ins_cons
#print axioms NM.Sh.abs_ins
#print axioms NM.Sh.ins_absF
#print axioms NM.Sh.bounded_of_rng
