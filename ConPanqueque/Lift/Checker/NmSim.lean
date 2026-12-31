import ConPanqueque.Lift.Checker.NmInv

/-!
# the ids of a stream's names, read off its text

`Sm.step`: what a line does to the table of the names.  **`Good f S l`**: `f` gives the ids the names that every beginning of the text `l` gives them.  The meaning of the ids is
fixed before the stream is read, and a line does not change it (`Good.step`).
-/

namespace ConPanqueque.Lift.Txt
open Flapjack ConPanqueque.Lift
open ConLeche ConLeche.Frontend

/-- The table of the names and the names of the stream. -/
structure Sm where
  K : Nat → Nat × Cmpt
  nn : Nat
  ix : Nat → Nat
  N : Nat

open Classical in
/-- The id of a key: the one there is, or the next. -/
noncomputable def Sm.idOf (S : Sm) (k : Nat × Cmpt) : Nat := if h : ∃ j, 1 ≤ j ∧ j < S.nn ∧ S.K j = k then h.choose else S.nn

open Classical in
/-- One more name of the stream, with the number `n`.  The numbers that it passes over have no name (the id 0); `N` is above every number that has been given. -/
noncomputable def Sm.add (S : Sm) (n : Nat) (k : Nat × Cmpt) : Sm where
  K := if ∃ j, 1 ≤ j ∧ j < S.nn ∧ S.K j = k then S.K else fun i => if i = S.nn then k else S.K i
  nn := if ∃ j, 1 ≤ j ∧ j < S.nn ∧ S.K j = k then S.nn else S.nn + 1
  ix := fun i => if i = n then S.idOf k else if S.N ≤ i ∧ i < n then 0 else S.ix i
  N := if n < S.N then S.N else n + 1

/-- The key of a name line. -/
def Sm.key (S : Sm) : NameRec → Nat × Cmpt
  | .num a v => (S.ix a, .num v)
  | .str a y => (S.ix a, .str (sby y))

/-- A line. -/
noncomputable def Sm.step (S : Sm) : LineRec → Sm
  | .name n r => S.add n (S.key r)
  | _ => S

/-- The lines `rs` are a beginning of the text. -/
inductive Pre : List LineRec → List UInt8 → Prop
  | nil (l) : Pre [] l
  | cons {r : LineRec} {rs : List LineRec} {ln l : List UInt8} (h : lineRecord ln = some r) (hn : (10 : UInt8) ∉ ln) (hs : Pre rs l) : Pre (r :: rs) (ln ++ 10 :: l)

/-- `f` is what the ids mean, for every beginning of the text. -/
def Good (f : Nat → Name) (S : Sm) (l : List UInt8) : Prop := ∀ rs, Pre rs l → NmD (rs.foldl Sm.step S).K (rs.foldl Sm.step S).nn f

variable {f : Nat → Name} {S : Sm} {l ln : List UInt8} {r : LineRec}

theorem Good.now (h : Good f S l) : NmD S.K S.nn f := h [] (.nil l)

theorem Good.step (h : Good f S (ln ++ 10 :: l)) (hr : lineRecord ln = some r) (hn : (10 : UInt8) ∉ ln) : Good f (S.step r) l := fun rs hs => h (r :: rs) (.cons hr hn hs)

/-- The table only grows. -/
theorem Sm.add_le (S : Sm) (n : Nat) (k : Nat × Cmpt) : S.nn ≤ (S.add n k).nn ∧ ∀ i, i < S.nn → (S.add n k).K i = S.K i := by
  unfold Sm.add
  by_cases h : ∃ j, 1 ≤ j ∧ j < S.nn ∧ S.K j = k
  · refine ⟨by simp only [ite_eq_left h]; exact Nat.le_refl _, fun i _ => by simp only [ite_eq_left h]⟩
  · refine ⟨by simp only [ite_eq_right h]; exact Nat.le_succ _, fun i hi => by simp only [ite_eq_right h]; exact ite_eq_right (by omega)⟩

theorem Sm.step_le (S : Sm) (r : LineRec) : S.nn ≤ (S.step r).nn ∧ ∀ i, i < S.nn → (S.step r).K i = S.K i := by
  cases r <;> first | exact S.add_le _ _ | exact ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Sm.run_le : ∀ (rs : List LineRec) (S : Sm), S.nn ≤ (rs.foldl Sm.step S).nn ∧ ∀ i, i < S.nn → (rs.foldl Sm.step S).K i = S.K i
  | [], S => ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | r :: rs, S => by
    obtain ⟨a1, a2⟩ := S.step_le r
    obtain ⟨b1, b2⟩ := Sm.run_le rs (S.step r)
    exact ⟨Nat.le_trans a1 b1, fun i hi => (b2 i (Nat.lt_of_lt_of_le hi a1)).trans (a2 i hi)⟩

/-- The beginnings of a text are in a chain. -/
theorem Pre.chain {rs rs' : List LineRec} {l : List UInt8} (h : Pre rs l) (h' : Pre rs' l) (hl : rs.length ≤ rs'.length) : ∃ t, rs' = rs ++ t := by
  induction h generalizing rs' with
  | nil => exact ⟨rs', rfl⟩
  | @cons r rs ln l hr hn hs ih =>
    generalize e : ln ++ 10 :: l = x at h'
    cases h' with
    | nil => exact absurd hl (by simp)
    | @cons r' rs2 ln' l' hr' hn' hs' =>
      have e1 : ln = ln' := by
        have h1 : (ln ++ 10 :: l).takeWhile (· != 10) = ln := by
          rw [List.takeWhile_append_of_pos fun a ha => bne_iff_ne.2 fun c => hn (by rw [← c]; exact ha)]; simp
        have h2 : (ln' ++ 10 :: l').takeWhile (· != 10) = ln' := by
          rw [List.takeWhile_append_of_pos fun a ha => bne_iff_ne.2 fun c => hn' (by rw [← c]; exact ha)]; simp
        rw [← h1, e, h2]
      subst e1
      obtain rfl : l = l' := (List.cons.inj (List.append_cancel_left e)).2
      obtain rfl : r = r' := Option.some.inj (hr.symm.trans hr')
      obtain ⟨t, rfl⟩ := ih hs' (by simpa using hl)
      exact ⟨t, rfl⟩

theorem Pre.len {rs : List LineRec} {l : List UInt8} (h : Pre rs l) : rs.length ≤ l.length := by
  induction h with
  | nil => exact Nat.zero_le _
  | cons _ _ _ ih => simp only [List.length_cons, List.length_append]; omega

/-- There is a longest beginning, and it settles what the ids mean. -/
theorem Pre.max (l : List UInt8) : ∃ rs, Pre rs l ∧ ∀ rs', Pre rs' l → rs'.length ≤ rs.length := by
  have : ∀ k, (∃ rs, Pre rs l ∧ l.length ≤ rs.length + k) → ∃ rs, Pre rs l ∧ ∀ rs', Pre rs' l → rs'.length ≤ rs.length := by
    intro k
    induction k with
    | zero => rintro ⟨rs, h, hk⟩; exact ⟨rs, h, fun rs' h' => Nat.le_trans h'.len hk⟩
    | succ k ih =>
      rintro ⟨rs, h, hk⟩
      by_cases c : ∃ rs', Pre rs' l ∧ rs.length < rs'.length
      · obtain ⟨rs', h', c⟩ := c; exact ih ⟨rs', h', by omega⟩
      · exact ⟨rs, h, fun rs' h' => Nat.not_lt.mp fun x => c ⟨rs', h', x⟩⟩
  exact this l.length ⟨[], .nil l, by simp⟩

theorem Good.of {rs : List LineRec} (h : Pre rs l) (hm : ∀ rs', Pre rs' l → rs'.length ≤ rs.length) (hf : NmD (rs.foldl Sm.step S).K (rs.foldl Sm.step S).nn f) : Good f S l := fun rs' h' => by
  obtain ⟨t, rfl⟩ := h'.chain h (hm rs' h')
  rw [List.foldl_append] at hf
  obtain ⟨a1, a2⟩ := Sm.run_le t (rs'.foldl Sm.step S)
  exact hf.less a1 a2

end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.Good.step
#print axioms ConPanqueque.Lift.Txt.Pre.max
#print axioms ConPanqueque.Lift.Txt.Good.of
