import ConPanqueque.Lift.Checker.NmName

/-!
# the names of the stream are con-leche's

`IdN t N ix f`: the table `t` has the value `f (ix i)` at every number `i < N` that has an id (`ix i ≠ 0`), and nothing else.  The numbers of a stream need not be given in order: a number that was passed over has the id 0.
-/

namespace ConPanqueque.Lift.Txt
open Flapjack ConPanqueque.Lift
open ConLeche ConLeche.Frontend

/-- The table holds `f (ix i)` for the numbers `i < N` with an id. -/
def IdN {α : Type} (t : IdTable α) (N : Nat) (ix : Nat → Nat) (f : Nat → α) : Prop := ∀ i, t.get? i = if i < N ∧ ix i ≠ 0 then some (f (ix i)) else none

variable {α : Type} {t : IdTable α} {N n j : Nat} {ix : Nat → Nat} {f : Nat → α}

theorem IdN.get? (h : IdN t N ix f) {i : Nat} (hi : i < N) (h0 : ix i ≠ 0) : t.get? i = some (f (ix i)) := (h i).trans (ite_eq_left ⟨hi, h0⟩)

theorem IdN.lt (h : IdN t N ix f) {i : Nat} {x : α} (hx : t.get? i = some x) : i < N ∧ ix i ≠ 0 ∧ f (ix i) = x := by
  rw [h i] at hx
  split at hx
  · next c => exact ⟨c.1, c.2, Option.some.inj hx⟩
  · cases hx

/-- A number that is not taken. -/
theorem fresh_of {i : Nat} (h : t.get? i = none) : t.bound i = false := by rw [IdTable.bound_eq, h]; rfl

theorem IdN.free (h : IdN t N ix f) (hn : n < N → ix n = 0) : t.get? n = none := (h n).trans (ite_eq_right fun c => c.2 (hn c.1))

theorem IdN.ins (h : IdN t N ix f) (hj : j ≠ 0) {x : α} (hx : f j = x) : IdN (t.insert n x) (nxN N n) (nxI N ix n j) f := fun i => by
  rw [IdTable.get?_insert]
  unfold nxI nxN
  by_cases c : i = n
  · subst c
    rw [ite_eq_left rfl, ite_eq_left ⟨by split <;> omega, by rw [ite_eq_left rfl]; exact hj⟩, ite_eq_left rfl, hx]
  · rw [ite_eq_right c, h i]
    by_cases g : N ≤ i ∧ i < n
    · rw [ite_eq_right (by omega), ite_eq_right fun x => x.2 (by rw [ite_eq_right c, ite_eq_left g])]
    · simp only [ite_eq_right c, ite_eq_right g]
      by_cases d : i < N
      · have : i < if n < N then N else n + 1 := by split <;> omega
        simp only [d, this]
      · have : ¬ i < if n < N then N else n + 1 := by split <;> omega
        simp only [d, this]

/-- A table with a new entry has the old ones. -/
theorem ins_le {x : α} (h : t.get? n = none) : ∀ i y, t.get? i = some y → (t.insert n x).get? i = some y := fun i y hy => by
  rw [IdTable.get?_insert, ite_eq_right fun c => by rw [c, h] at hy; cases hy]; exact hy

/-- **A name line on con-leche's side**, for every meaning of the ids. -/
theorem name_apply {st : StateD} {nn' q : Nat} {K' : Nat → Nat × Cmpt} {f : Nat → Name} {c : Cmpt} {r : NameRec} (hD : NmD K' nn' f) (h : IdN st.names N ix f) (hr : NmR N ix q c r) (q0 : q ≠ 0)
    (free : n < N → ix n = 0) (new : 1 ≤ j ∧ K' j = (q, c)) (lt : j < nn') {lineNo : Nat} (hl : lineNo ≠ 0) :
    ∃ st', applyOk st (.name n r) lineNo = some st' ∧ IdN st'.names (nxN N n) (nxI N ix n j) f ∧ (∀ i x, st.names.get? i = some x → st'.names.get? i = some x) ∧ st'.levels = st.levels ∧ st'.exprs = st.exprs ∧ st'.decls = st.decls := by
  obtain ⟨d1, d2⟩ := hD.st j (by
    refine Nat.lt_of_le_of_ne new.1 fun c1 => ?_
    have k := hD.k1 (by omega)
    rw [c1, new.2] at k
    have k : c = .str [255] := k
    cases r with
    | num a v => obtain ⟨-, -, rfl⟩ := hr; exact nomatch k
    | str a y => obtain ⟨-, -, rfl⟩ := hr; exact sby_ne y (Cmpt.str.inj k).symm) lt
  rw [new.2] at d2
  have e0 : (lineNo == 0) = false := beq_eq_false_iff_ne.2 hl
  have hno := h.free free
  have hgo : ∀ v : Name, nameOf st.lk r = .ok v → v = f j → ∃ st', applyOk st (.name n r) lineNo = some st' ∧ IdN st'.names (nxN N n) (nxI N ix n j) f ∧ (∀ i x, st.names.get? i = some x → st'.names.get? i = some x) ∧ st'.levels = st.levels ∧ st'.exprs = st.exprs ∧ st'.decls = st.decls := by
    intro v h1 h2
    refine ⟨{ st with names := st.names.insert n v }, ?_, h.ins (Nat.ne_of_gt new.1) h2.symm, ins_le hno, rfl, rfl, rfl⟩
    simp only [applyOk, applyLine, LineRec.placed, e0, Bool.not_false, ite_true, applyRecord, parseNameEntryD, h1, StateD.freshName, fresh_of hno]
    rfl
  cases r with
  | num a v =>
    obtain ⟨ha, rfl, rfl⟩ := hr
    refine hgo (.num (f (ix a)) v) ?_ (show f j = _ from d2).symm
    simp only [nameOf, nameOfF, StateD.lk, StateD.name, h.get? ha q0]; rfl
  | str a y =>
    obtain ⟨ha, rfl, rfl⟩ := hr
    obtain ⟨y', e1, e2⟩ := d2
    refine hgo (.str (f (ix a)) y) ?_ (by rw [e2, sby_inj e1])
    simp only [nameOf, nameOfF, StateD.lk, StateD.name, h.get? ha q0]; rfl

end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.name_apply
