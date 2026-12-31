import ConPanqueque.Lift.Trial.NmName

/-!
# Trial: the names of the stream are con-leche's

`IdR t N g`: the table `t` has the values `g i` for `i < N`, and nothing else.
-/

namespace ConPanqueque.Lift.Txt
open Flapjack ConPanqueque.Lift
open ConLeche ConLeche.Frontend

/-- The table holds `g 0, …, g (N - 1)`. -/
structure IdR {α : Type} (t : IdTable α) (N : Nat) (g : Nat → α) : Prop where
  size : t.dense.size = N
  sp : t.sparse.isEmpty = true
  get : ∀ i, (h : i < t.dense.size) → t.dense[i] = g i

variable {α : Type} {t : IdTable α} {N : Nat} {g g' : Nat → α}

theorem IdR.get? (h : IdR t N g) {i : Nat} (hi : i < N) : t.get? i = some (g i) := by
  have hs := h.size
  have h' : i < t.dense.size := by omega
  unfold IdTable.get?; rw [dite_eq_left h', h.get i h']

theorem IdR.fresh (h : IdR t N g) : t.bound N = false := by
  unfold IdTable.bound; rw [h.size, h.sp]; simp

theorem IdR.ins (h : IdR t N g) (x : α) (he : ∀ i, i < N → g' i = g i) (hx : g' N = x) : IdR (t.insert N x) (N + 1) g' := by
  have hs := h.size
  unfold IdTable.insert
  rw [ite_eq_left (by rw [hs]; exact beq_self_eq_true N)]
  refine ⟨by rw [Array.size_push, hs], h.sp, fun i hi => ?_⟩
  rw [Array.size_push] at hi
  show (t.dense.push x)[i] = _
  rw [Array.getElem_push]
  split
  · next c => rw [h.get i c, he i (by omega)]
  · next c => rw [show i = N by omega, hx]

theorem IdR.congr (h : IdR t N g) (he : ∀ i, i < N → g' i = g i) : IdR t N g' := ⟨h.size, h.sp, fun i hi => by rw [h.get i hi, he i (by have := h.size; omega)]⟩

theorem IdR.one (x : α) (hx : g 0 = x) : IdR (IdTable.singleton x) 1 g := by
  refine ⟨rfl, rfl, fun i hi => ?_⟩
  have h0 : i = 0 := Nat.lt_one_iff.mp hi
  subst h0; exact hx.symm

theorem IdR.none : IdR ({} : IdTable α) 0 g := ⟨rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩

/-- **A name line on con-leche's side**, for every meaning of the ids. -/
theorem name_apply {st : StateD} {nn' N q : Nat} {K' : Nat → Nat × Cmpt} {f : Nat → Name} {ix ix' : Nat → Nat} {c : Cmpt} {r : NameRec} (hD : NmD K' nn' f) (h : IdR st.names N fun i => f (ix i)) (hr : NmR N ix q c r)
    (old : ∀ i, i < N → ix' i = ix i) (new : 1 ≤ ix' N ∧ K' (ix' N) = (q, c)) (lt : ix' N < nn') {lineNo : Nat} (hl : lineNo ≠ 0) :
    ∃ st', applyOk st (.name N r) lineNo = some st' ∧ IdR st'.names (N + 1) (fun i => f (ix' i)) ∧ st'.levels = st.levels ∧ st'.exprs = st.exprs ∧ st'.decls = st.decls := by
  obtain ⟨d1, d2⟩ := hD.st (ix' N) (by
    refine Nat.lt_of_le_of_ne new.1 fun c1 => ?_
    have k := hD.k1 (by omega)
    rw [c1, new.2] at k
    have k : c = .str [255] := k
    cases r with
    | num a v => obtain ⟨-, -, rfl⟩ := hr; exact nomatch k
    | str a y => obtain ⟨-, -, rfl⟩ := hr; exact sby_ne y (Cmpt.str.inj k).symm) lt
  rw [new.2] at d2
  have e0 : (lineNo == 0) = false := beq_eq_false_iff_ne.2 hl
  have hgo : ∀ v : Name, nameOf st.lk r = .ok v → v = f (ix' N) → ∃ st', applyOk st (.name N r) lineNo = some st' ∧ IdR st'.names (N + 1) (fun i => f (ix' i)) ∧ st'.levels = st.levels ∧ st'.exprs = st.exprs ∧ st'.decls = st.decls := by
    intro v h1 h2
    refine ⟨{ st with names := st.names.insert N v }, ?_, h.ins v (fun i hi => by rw [old i hi]) h2.symm, rfl, rfl, rfl⟩
    simp only [applyOk, applyLine, LineRec.placed, e0, Bool.not_false, ite_true, applyRecord, parseNameEntryD, h1, StateD.freshName, h.fresh]
    rfl
  cases r with
  | num a v =>
    obtain ⟨ha, rfl, rfl⟩ := hr
    refine hgo (.num (f (ix a)) v) ?_ (show f (ix' N) = _ from d2).symm
    simp only [nameOf, nameOfF, StateD.lk, StateD.name, h.get? ha]; rfl
  | str a y =>
    obtain ⟨ha, rfl, rfl⟩ := hr
    obtain ⟨y', e1, e2⟩ := d2
    refine hgo (.str (f (ix a)) y) ?_ (by rw [e2, sby_inj e1])
    simp only [nameOf, nameOfF, StateD.lk, StateD.name, h.get? ha]; rfl

end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.name_apply
