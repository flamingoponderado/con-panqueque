import ConPanqueque.Lift.Trial.CvShell
import ConPanqueque.NM.L2.Same

/-!
# Trial: two frames of the same shape

The program compares the instance word, the mask word, the far word and the count of two frames, and collects the entries that differ.

* **`shape_words`**: the words agree exactly when `slotsShape2` holds.
* **`dfs_ents`**: the differing slots are the differing entries.
* **`entries_dfs`**: the model's loop over all slots is the loop over the differing ones.
-/

namespace ConPanqueque.Lift.Stores
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model
open NM.L2 (FCell FRec State K FW FRep FarOK fPack farL maskLow NoTrail slotsShape2 pairEq2 entriesEq2 andThen2 T2)

/-- Which slots are empty. -/
abbrev pat (l : List Nat) : List Bool := l.map (· == 0)

theorem maskLow_congr {l l' : List Nat} (h : pat l = pat l') : maskLow l = maskLow l' := by
  induction l generalizing l' with
  | nil => cases l' with
    | nil => rfl
    | cons _ _ => exact nomatch h
  | cons x l ih =>
    cases l' with
    | nil => exact nomatch h
    | cons y l' =>
      have h1 : (x == 0) = (y == 0) := (List.cons.inj h).1
      rw [maskLow, maskLow, ih (List.cons.inj h).2]
      by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp_all

theorem pat_of_len {l l' : List Nat} (hl : l.length = l'.length) (h : maskLow l = maskLow l') : pat l = pat l' := by
  induction l generalizing l' with
  | nil => cases l' with
    | nil => rfl
    | cons _ _ => exact nomatch hl
  | cons x l ih =>
    cases l' with
    | nil => exact nomatch hl
    | cons y l' =>
      rw [maskLow, maskLow] at h
      have hh : (x = 0 ↔ y = 0) ∧ maskLow l = maskLow l' := by
        by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp only [hx, hy, ite_true, ite_false] at h ⊢ <;> constructor <;> first | trivial | omega | (exfalso; omega)
      show (x == 0) :: pat l = (y == 0) :: pat l'
      rw [ih (by simpa using hl) hh.2]
      congr 1
      by_cases hx : x = 0
      · rw [hx, hh.1.mp hx]
      · rw [beq_false_of_ne hx, beq_false_of_ne fun e => hx (hh.1.mpr e)]

theorem maskLow_nt {l : List Nat} (h : NoTrail l) (h0 : maskLow l = 0) : l = [] := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [maskLow] at h0
    have h1 : maskLow l = 0 := by omega
    have hx : x = 0 := Decidable.byContradiction fun q => by rw [ite_eq_right q] at h0; omega
    have := ih h.tail h1
    subst this; subst hx
    exact absurd rfl h

theorem pat_of_nt {l l' : List Nat} (hn : NoTrail l) (hn' : NoTrail l') (h : maskLow l = maskLow l') : pat l = pat l' := by
  induction l generalizing l' with
  | nil => rw [maskLow_nt hn' h.symm]
  | cons x l ih =>
    cases l' with
    | nil => rw [maskLow_nt hn h]
    | cons y l' =>
      rw [maskLow, maskLow] at h
      have hh : (x = 0 ↔ y = 0) ∧ maskLow l = maskLow l' := by
        by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp only [hx, hy, ite_true, ite_false] at h ⊢ <;> constructor <;> first | trivial | omega | (exfalso; omega)
      show (x == 0) :: pat l = (y == 0) :: pat l'
      rw [ih hn.tail hn'.tail hh.2]
      congr 1
      by_cases hx : x = 0
      · rw [hx, hh.1.mp hx]
      · rw [beq_false_of_ne hx, beq_false_of_ne fun e => hx (hh.1.mpr e)]

theorem pat_split {l l' : List Nat} (hn : NoTrail l) (hn' : NoTrail l') (h : maskLow (l.take 63) = maskLow (l'.take 63)) (hd : l.drop 63 = l'.drop 63) : pat l = pat l' := by
  have key : pat (l.take 63) = pat (l'.take 63) := by
    by_cases q : l.length ≤ 63
    · have q' : l'.length ≤ 63 := by
        have := congrArg List.length hd; rw [List.length_drop, List.length_drop] at this; omega
      rw [List.take_of_length_le q, List.take_of_length_le q'] at h ⊢
      exact pat_of_nt hn hn' h
    · have q' : 63 < l'.length := by
        have := congrArg List.length hd; rw [List.length_drop, List.length_drop] at this; omega
      exact pat_of_len (by rw [List.length_take, List.length_take]; omega) h
  rw [← List.take_append_drop 63 l, ← List.take_append_drop 63 l']
  show List.map _ _ = List.map _ _
  rw [List.map_append, List.map_append, hd]
  exact congrArg (· ++ _) key

theorem filter_len {l l' : List Nat} (h : pat l = pat l') : (l.filter (· ≠ 0)).length = (l'.filter (· ≠ 0)).length := by
  induction l generalizing l' with
  | nil => cases l' with
    | nil => rfl
    | cons _ _ => exact nomatch h
  | cons x l ih =>
    cases l' with
    | nil => exact nomatch h
    | cons y l' =>
      have h1 : (x == 0) = (y == 0) := (List.cons.inj h).1
      have h2 := ih (List.cons.inj h).2
      by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp_all

/-- **The words agree exactly when the shapes do.** -/
theorem shape_words {cells : Array FCell} (hc : FarOK cells) {w w' : FW} {x y : FRec} (hx : FRep cells w x) (hy : FRep cells w' y) (hn : NoTrail x.slots) (hn' : NoTrail y.slots) :
    (w.inst = w'.inst ∧ w.mask = w'.mask ∧ w.far = w'.far ∧ w.ents.length = w'.ents.length) ↔ (x.inst = y.inst ∧ slotsShape2 x.slots y.slots = true) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hx
  obtain ⟨b1, b2, b3, b4, b5⟩ := hy
  unfold slotsShape2
  rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
  constructor
  · rintro ⟨h1, h2, h3, -⟩
    have hd : x.slots.drop 63 = y.slots.drop 63 := a5.symm.trans ((congrArg (farL cells) h3).trans b5)
    have hm := (NM.L2.word_inj (NM.L2.fPack_low_lt _) (NM.L2.fPack_low_lt _) (a2.symm.trans (h2.trans b2))).1
    exact ⟨a1.symm.trans (h1.trans b1), pat_split hn hn' hm hd, hd⟩
  · rintro ⟨h1, h2, h3⟩
    have ht : pat (x.slots.take 63) = pat (y.slots.take 63) := by
      show List.map _ _ = List.map _ _
      rw [List.map_take, List.map_take]; exact congrArg _ h2
    refine ⟨a1.trans (h1.trans b1.symm), ?_, NM.L2.farL_inj hc _ _ a4 b4 (a5.trans (h3.trans b5.symm)), ?_⟩
    · rw [a2, b2]; unfold NM.L2.FPk.word fPack; dsimp only; rw [maskLow_congr ht, h3]
    · rw [a3, b3]; exact filter_len ht

/-! ### The pairs that differ -/

/-- The pairs of slots that differ. -/
def dfs (l l' : List Nat) : List (Nat × Nat) := (l.zip l').filter fun p => decide (p.1 ≠ p.2)

theorem dfs_cons (x y : Nat) (l l' : List Nat) : dfs (x :: l) (y :: l') = if x = y then dfs l l' else (x, y) :: dfs l l' := by
  unfold dfs; rw [List.zip_cons_cons, List.filter_cons]
  by_cases h : x = y <;> simp [h]

theorem dfs_self (l : List Nat) : dfs l l = [] := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [dfs_cons, ite_eq_left rfl, ih]

theorem dfs_nil {l l' : List Nat} (hl : l.length = l'.length) (h : dfs l l' = []) : l = l' := by
  induction l generalizing l' with
  | nil => cases l' with
    | nil => rfl
    | cons _ _ => exact nomatch hl
  | cons x l ih =>
    cases l' with
    | nil => exact nomatch hl
    | cons y l' =>
      rw [dfs_cons] at h
      by_cases e : x = y
      · rw [ite_eq_left e] at h; rw [e, ih (by simpa using hl) h]
      · rw [ite_eq_right e] at h; exact nomatch h

theorem dfs_app {a a' b b' : List Nat} (hl : a.length = a'.length) : dfs (a ++ b) (a' ++ b') = dfs a a' ++ dfs b b' := by
  unfold dfs; rw [List.zip_append hl, List.filter_append]

theorem dfs_filter {l l' : List Nat} (h : pat l = pat l') : dfs l l' = dfs (l.filter (· ≠ 0)) (l'.filter (· ≠ 0)) := by
  induction l generalizing l' with
  | nil => cases l' with
    | nil => rfl
    | cons _ _ => exact nomatch h
  | cons x l ih =>
    cases l' with
    | nil => exact nomatch h
    | cons y l' =>
      have h1 : (x == 0) = (y == 0) := (List.cons.inj h).1
      have h2 := ih (List.cons.inj h).2
      rw [dfs_cons, List.filter_cons, List.filter_cons]
      by_cases hx : x = 0
      · have hy : y = 0 := by subst hx; simpa using h1
        subst hx; subst hy; simpa using h2
      · have hy : y ≠ 0 := fun e => hx (by subst e; simpa using h1)
        simp only [hx, hy, ne_eq, not_false_eq_true, decide_true, ite_true]
        rw [dfs_cons, h2]

/-- **The differing slots are the differing entries.** -/
theorem dfs_ents {l l' : List Nat} (h : slotsShape2 l l' = true) : dfs l l' = dfs (fPack l).entries (fPack l').entries := by
  unfold slotsShape2 at h
  rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at h
  obtain ⟨h2, h3⟩ := h
  have ht : pat (l.take 63) = pat (l'.take 63) := by
    show List.map _ _ = List.map _ _
    rw [List.map_take, List.map_take]; exact congrArg _ h2
  have hl : (l.take 63).length = (l'.take 63).length := by have := congrArg List.length ht; simpa using this
  conv => lhs; rw [← List.take_append_drop 63 l, ← List.take_append_drop 63 l', dfs_app hl, h3, dfs_self, List.append_nil]
  exact dfs_filter ht

theorem shape_len {l l' : List Nat} (h : slotsShape2 l l' = true) : l.length = l'.length := by
  unfold slotsShape2 at h
  rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at h
  have := congrArg List.length h.1; simpa using this

/-! ### The loop of the model -/

section
variable (inf2 : Nat → K T2) (isp2 : Nat → K Bool) (cu2 : Nat → Nat → K Bool)

/-- The loop over the pairs that differ. -/
def loopD : List (Nat × Nat) → K Bool
  | [] => pure true
  | (p, q) :: r => andThen2 (pairEq2 inf2 isp2 cu2 p q) (loopD r)

theorem and_true (m : K Bool) (s : State) : andThen2 (pure true) m s = m s := by
  unfold andThen2; exact pure_bind' _ _ _

theorem and_cong (x : K Bool) {m m' : K Bool} (h : ∀ s, m s = m' s) (s : State) : andThen2 x m s = andThen2 x m' s := by
  have : m = m' := funext h
  rw [this]

theorem entries_dfs {l l' : List Nat} (hl : l.length = l'.length) (s : State) : entriesEq2 inf2 isp2 cu2 l l' s = loopD inf2 isp2 cu2 (dfs l l') s := by
  induction l generalizing l' s with
  | nil => cases l' with
    | nil => rfl
    | cons _ _ => exact nomatch hl
  | cons x l ih =>
    cases l' with
    | nil => exact nomatch hl
    | cons y l' =>
      have hl' : l.length = l'.length := by simpa using hl
      rw [entriesEq2, dfs_cons]
      by_cases e : x = y
      · rw [ite_eq_left e, ← ih hl' s]
        have : pairEq2 inf2 isp2 cu2 x y = pure true := by unfold pairEq2; exact ite_eq_left e
        rw [this]; exact and_true _ _
      · rw [ite_eq_right e, loopD]; exact and_cong _ (fun s => ih hl' s) s
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.shape_words
#print axioms ConPanqueque.Lift.Stores.dfs_ents
#print axioms ConPanqueque.Lift.Stores.entries_dfs
