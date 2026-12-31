import ConPanqueque.Lift.Trial.NmSim

/-!
# Trial: the meaning of the ids of the names

The program numbers the names of several texts in one table.  The texts settle the table (`endS`), and the table settles what the ids mean: **`SmOk.ex`** gives a function `f` that is right for every id of the table, takes no value twice, and leaves names over.  It is `Good` for every beginning of every text.
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang ConPanqueque.Lift
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Front ConPanqueque.Lift.Nd
open ConLeche ConLeche.Frontend

/-- A table that has meaning. -/
structure SmOk (S : Sm) : Prop where
  pos : 2 ≤ S.nn
  z : S.ix 0 = 1
  k1 : (S.K 1).2 = .str [255]
  lt : ∀ i, S.ix i < S.nn
  pr : ∀ i, 2 ≤ i → i < S.nn → (S.K i).1 < i ∧ ∀ l, (S.K i).2 = .str l → ∃ y, l = sby y
  df : ∀ i j, 1 ≤ i → i < S.nn → 1 ≤ j → j < S.nn → S.K i = S.K j → i = j

theorem SmOk.add {S : Sm} (h : SmOk S) {k : Nat × Cmpt} (h1 : k.1 < S.nn) (h2 : ∀ l, k.2 = .str l → ∃ y, l = sby y) (hN : S.N ≠ 0) : SmOk (S.add k) := by
  by_cases c : ∃ j, 1 ≤ j ∧ j < S.nn ∧ S.K j = k
  · have e : S.idOf k < S.nn := by unfold Sm.idOf; rw [dite_eq_left c]; exact c.choose_spec.2.1
    unfold Sm.add
    simp only [ite_eq_left c]
    refine ⟨h.pos, ?_, h.k1, fun i => ?_, h.pr, h.df⟩
    · show (if 0 = S.N then _ else S.ix 0) = 1
      rw [ite_eq_right (Ne.symm hN)]; exact h.z
    · show (if i = S.N then S.idOf k else S.ix i) < S.nn
      split
      · exact e
      · exact h.lt i
  · have e : S.idOf k = S.nn := by unfold Sm.idOf; rw [dite_eq_right c]
    unfold Sm.add
    simp only [ite_eq_right c]
    refine ⟨Nat.le_succ_of_le h.pos, ?_, ?_, fun i => ?_, fun i i1 i2 => ?_, fun i j i1 i2 j1 j2 q => ?_⟩
    · show (if 0 = S.N then _ else S.ix 0) = 1
      rw [ite_eq_right (Ne.symm hN)]; exact h.z
    · show (if 1 = S.nn then k else S.K 1).2 = _
      rw [ite_eq_right (by have := h.pos; omega)]; exact h.k1
    · show (if i = S.N then S.idOf k else S.ix i) < S.nn + 1
      split
      · rw [e]; exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (h.lt i)
    · show ((if i = S.nn then k else S.K i).1 < i) ∧ ∀ l, (if i = S.nn then k else S.K i).2 = .str l → _
      split
      · next c => subst c; exact ⟨h1, h2⟩
      · exact h.pr i i1 (by have i2 : i < S.nn + 1 := i2; omega)
    · have i2 : i < S.nn + 1 := i2
      have j2 : j < S.nn + 1 := j2
      have q : (if i = S.nn then k else S.K i) = if j = S.nn then k else S.K j := q
      by_cases ci : i = S.nn
      · by_cases cj : j = S.nn
        · omega
        · rw [ite_eq_left ci, ite_eq_right cj] at q
          exact absurd ⟨j, j1, by omega, q.symm⟩ c
      · by_cases cj : j = S.nn
        · rw [ite_eq_right ci, ite_eq_left cj] at q
          exact absurd ⟨i, i1, by omega, q⟩ c
        · rw [ite_eq_right ci, ite_eq_right cj] at q
          exact h.df i j i1 (by omega) j1 (by omega) q

theorem Sm.step_N (S : Sm) (r : LineRec) : S.N ≤ (S.step r).N := by
  cases r <;> first | exact Nat.le_succ _ | exact Nat.le_refl _

theorem SmOk.step {S : Sm} (h : SmOk S) (hN : S.N ≠ 0) (r : LineRec) : SmOk (S.step r) := by
  cases r with
  | name i r =>
    refine h.add ?_ ?_ hN
    · cases r <;> exact h.lt _
    · cases r with
      | num a v => exact fun l e => nomatch e
      | str a y => exact fun l e => ⟨y, (Cmpt.str.inj e).symm⟩
  | _ => exact h

theorem SmOk.run : ∀ (rs : List LineRec) {S : Sm}, SmOk S → S.N ≠ 0 → SmOk (rs.foldl Sm.step S)
  | [], _, h, _ => h
  | r :: rs, S, h, hN => SmOk.run rs (h.step hN r) (by have := S.step_N r; omega)

/-- The names of a table, from the first on, whatever name the id 0 has. -/
theorem SmOk.nms {S : Sm} (h : SmOk S) (J : Name) : ∀ n, n ≤ S.nn → 2 ≤ n → ∃ f : Nat → Name, f 0 = J ∧ f 1 = .anonymous ∧ ∀ i, 2 ≤ i → i < n → (S.K i).1 < i ∧ CmpD (f (S.K i).1) (S.K i).2 (f i)
  | 0, _, h1 => absurd h1 (by decide)
  | 1, _, h1 => absurd h1 (by decide)
  | 2, _, _ => ⟨fun i => if i = 0 then J else .anonymous, rfl, rfl, fun i i1 i2 => absurd i2 (by omega)⟩
  | n + 3, hn, _ => by
    obtain ⟨f, f0, f00, f1⟩ := SmOk.nms h J (n + 2) (by omega) (by omega)
    obtain ⟨p1, p2⟩ := h.pr (n + 2) (by omega) (by omega)
    have hv : ∃ x, CmpD (f (S.K (n + 2)).1) (S.K (n + 2)).2 x := by
      cases e : (S.K (n + 2)).2 with
      | num v => exact ⟨_, rfl⟩
      | str l => obtain ⟨y, rfl⟩ := p2 l e; exact ⟨_, y, rfl, rfl⟩
    obtain ⟨x, hx⟩ := hv
    refine ⟨fun i => if i = n + 2 then x else f i, ?_, ?_, fun i i1 i2 => ?_⟩
    · show (if 0 = n + 2 then x else f 0) = _
      rw [ite_eq_right (by omega)]; exact f0
    · show (if 1 = n + 2 then x else f 1) = _
      rw [ite_eq_right (by omega)]; exact f00
    · show _ ∧ CmpD (if (S.K i).1 = n + 2 then x else f (S.K i).1) (S.K i).2 (if i = n + 2 then x else f i)
      by_cases c : i = n + 2
      · subst c
        rw [ite_eq_right (by omega), ite_eq_left rfl]; exact ⟨p1, hx⟩
      · obtain ⟨a1, a2⟩ := f1 i i1 (by omega)
        rw [ite_eq_right (by omega), ite_eq_right c]; exact ⟨a1, a2⟩

/-- A number above all the numbers among the components. -/
theorem num_bd (K : Nat → Nat × Cmpt) : ∀ n, ∃ M, ∀ i, i < n → ∀ v, (K i).2 = .num v → v < M
  | 0 => ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨M, hM⟩ := num_bd K n
    cases e : (K n).2 with
    | str l =>
      refine ⟨M, fun i hi v hv => ?_⟩
      by_cases c : i = n
      · subst c; rw [e] at hv; exact nomatch hv
      · exact hM i (by omega) v hv
    | num u =>
      refine ⟨M + u + 1, fun i hi v hv => ?_⟩
      by_cases c : i = n
      · subst c; rw [e] at hv; have := Cmpt.num.inj hv; omega
      · have := hM i (by omega) v hv; omega

/-- **The ids below `nn` mean something**, and nothing twice. -/
theorem SmOk.nmd {S : Sm} (h : SmOk S) : ∃ f : Nat → Name, NmD S.K S.nn f := by
  obtain ⟨M, hM⟩ := num_bd S.K S.nn
  obtain ⟨f, f0, f1, f2⟩ := h.nms (.num .anonymous M) S.nn (Nat.le_refl _) h.pos
  refine ⟨f, f1, fun _ => h.k1, ⟨M, f0⟩, fun i i1 i2 e => ?_, f2⟩
  rw [f0] at e
  by_cases c : i = 1
  · subst c; rw [f1] at e; exact nomatch e
  · obtain ⟨-, a2⟩ := f2 i (by omega) i2
    cases q : (S.K i).2 with
    | str l => rw [q] at a2; obtain ⟨y, -, a3⟩ := a2; rw [a3] at e; exact nomatch e
    | num v => rw [q] at a2; have a2 : f i = _ := a2; rw [a2] at e; have := hM i i2 v q; have := (Name.num.inj e).2; omega

/-- The number of a name that is only a number. -/
def numOf : Name → Nat
  | .num .anonymous v => v + 1
  | _ => 0

/-- **What the ids mean**: right in the table, no value twice, and names are left over. -/
theorem SmOk.ex {S : Sm} (h : SmOk S) : ∃ f : Nat → Name, NmD S.K S.nn f ∧ (∀ i j, f i = f j → i = j) ∧ ∀ L : List Name, ∃ p, p ∉ L ∧ ∀ i, f i ≠ p := by
  obtain ⟨f, hf⟩ := h.nmd
  have pos := h.pos
  have hi := hf.inj h.df
  have bd : ∀ n, ∃ M, ∀ i, i < n → numOf (f i) ≤ M := fun n => by
    induction n with
    | zero => exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨M, hM⟩ := ih
      refine ⟨M + numOf (f n), fun i hi => ?_⟩
      by_cases c : i = n
      · subst c; omega
      · have := hM i (by omega); omega
  obtain ⟨M, hM⟩ := bd S.nn
  have ne : ∀ i, i < S.nn → ∀ v, M ≤ v → f i ≠ .num .anonymous v := fun i hi v hv e => by
    have := hM i hi; rw [e] at this
    have : v + 1 ≤ M := this
    omega
  refine ⟨fun i => if i < S.nn then f i else .num .anonymous (M + 2 * i), ⟨?_, hf.k1, ?_, fun i i1 i2 => ?_, fun i i1 i2 => ?_⟩, fun i j e => ?_, fun L => ?_⟩
  · show (if 1 < S.nn then f 1 else _) = _
    rw [ite_eq_left (by omega)]; exact hf.z
  · obtain ⟨v, hv⟩ := hf.z0
    exact ⟨v, (ite_eq_left (by omega)).trans hv⟩
  · show (if i < S.nn then f i else _) ≠ if 0 < S.nn then f 0 else _
    rw [ite_eq_left i2, ite_eq_left (by omega)]; exact hf.ne0 i i1 i2
  · obtain ⟨a1, a2⟩ := hf.st i i1 i2
    show _ ∧ CmpD (if (S.K i).1 < S.nn then _ else _) (S.K i).2 (if i < S.nn then _ else _)
    rw [ite_eq_left (Nat.lt_trans a1 i2), ite_eq_left i2]; exact ⟨a1, a2⟩
  · have e : (if i < S.nn then f i else .num .anonymous (M + 2 * i)) = if j < S.nn then f j else .num .anonymous (M + 2 * j) := e
    by_cases ci : i < S.nn
    · by_cases cj : j < S.nn
      · rw [ite_eq_left ci, ite_eq_left cj] at e; exact hi i j ci cj e
      · rw [ite_eq_left ci, ite_eq_right cj] at e; exact absurd e (ne i ci _ (by omega))
    · by_cases cj : j < S.nn
      · rw [ite_eq_right ci, ite_eq_left cj] at e; exact absurd e.symm (ne j cj _ (by omega))
      · rw [ite_eq_right ci, ite_eq_right cj] at e
        have := (Name.num.inj e).2; omega
  · have bL : ∀ L : List Name, ∃ K, ∀ p ∈ L, numOf p ≤ K := fun L => by
      induction L with
      | nil => exact ⟨0, nofun⟩
      | cons a L ih =>
        obtain ⟨K, hK⟩ := ih
        refine ⟨K + numOf a, fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · omega
        · have := hK p hp; omega
    obtain ⟨K, hK⟩ := bL L
    refine ⟨.num .anonymous (M + 2 * K + 1), fun hp => ?_, fun i e => ?_⟩
    · have : M + 2 * K + 1 + 1 ≤ K := hK _ hp
      omega
    · have e : (if i < S.nn then f i else .num .anonymous (M + 2 * i)) = _ := e
      by_cases ci : i < S.nn
      · rw [ite_eq_left ci] at e; exact ne i ci _ (by omega) e
      · rw [ite_eq_right ci] at e
        have := (Name.num.inj e).2; omega

/-- `rs` are the lines of `l0` before `l`. -/
inductive LnCut : List LineRec → List UInt8 → List UInt8 → Prop
  | nil (l) : LnCut [] l l
  | cons {r : LineRec} {rs : List LineRec} {ln l1 l : List UInt8} (h : lineRecord ln = some r) (hn : (10 : UInt8) ∉ ln) (hs : LnCut rs l1 l) : LnCut (r :: rs) (ln ++ 10 :: l1) l

theorem LnCut.snoc {rs : List LineRec} {l0 x l ln : List UInt8} {r : LineRec} (h : LnCut rs l0 x) (e : x = ln ++ 10 :: l) (hr : lineRecord ln = some r) (hn : (10 : UInt8) ∉ ln) : LnCut (rs ++ [r]) l0 l := by
  induction h with
  | nil => subst e; exact .cons hr hn (.nil l)
  | cons a b _ ih => exact .cons a b (ih e)

theorem LnCut.pre {rs : List LineRec} {l0 l : List UInt8} (h : LnCut rs l0 l) : Pre rs l0 := by
  induction h with
  | nil l => exact .nil l
  | cons a b _ ih => exact .cons a b ih

/-- All the lines: there are no more. -/
theorem LnCut.all {rs : List LineRec} {l0 : List UInt8} (h : LnCut rs l0 []) : ∀ rs', Pre rs' l0 → rs'.length ≤ rs.length := by
  generalize e : ([] : List UInt8) = x at h
  induction h with
  | nil =>
    subst e; intro rs' h'
    generalize e : ([] : List UInt8) = y at h'
    cases h' with
    | nil => exact Nat.le_refl _
    | cons _ _ _ => exact absurd e (by simp)
  | @cons r rs ln l1 l hr hn hs ih =>
    intro rs' h'
    cases h2 : rs' with
    | nil => exact Nat.zero_le _
    | cons r' t =>
      subst h2
      generalize e2 : ln ++ 10 :: l1 = y at h'
      cases h' with
      | @cons _ _ ln' l' hr' hn' hs' =>
        have h1 : (ln ++ 10 :: l1).takeWhile (· != 10) = ln := by
          rw [List.takeWhile_append_of_pos fun a ha => bne_iff_ne.2 fun c => hn (by rw [← c]; exact ha)]; simp
        have h2 : (ln' ++ 10 :: l').takeWhile (· != 10) = ln' := by
          rw [List.takeWhile_append_of_pos fun a ha => bne_iff_ne.2 fun c => hn' (by rw [← c]; exact ha)]; simp
        obtain rfl : ln = ln' := by rw [← h1, e2, h2]
        obtain rfl : l1 = l' := (List.cons.inj (List.append_cancel_left e2)).2
        have := ih e t hs'
        simp only [List.length_cons]; omega

/-- The table after the text `l`: its lines, as far as they are lines. -/
noncomputable def endS (S : Sm) (l : List UInt8) : Sm := (Pre.max l).choose.foldl Sm.step S

/-- The loop's own account of the table (`RdC.Gd`), for the text `l0` begun with `S0`. -/
def Trc (S0 : Sm) (l0 : List UInt8) (S : Sm) (l : List UInt8) : Prop := ∃ rs, LnCut rs l0 l ∧ S = rs.foldl Sm.step S0

/-- `ln` is a line of the text `l0`. -/
def LineOf (l0 ln : List UInt8) : Prop := ∃ rs l, LnCut rs l0 (ln ++ 10 :: l) ∧ (10 : UInt8) ∉ ln

theorem Trc.line {S0 : Sm} {l0 : List UInt8} : ∀ (S : Sm) (ln l : List UInt8), Trc S0 l0 S (ln ++ 10 :: l) → (10 : UInt8) ∉ ln → LineOf l0 ln := fun _ _ l ⟨rs, h, _⟩ hn => ⟨rs, l, h, hn⟩

theorem Trc.step {S0 : Sm} {l0 : List UInt8} : ∀ (S : Sm) (ln l : List UInt8) (r : LineRec), Trc S0 l0 S (ln ++ 10 :: l) → lineRecord ln = some r → (10 : UInt8) ∉ ln → Trc S0 l0 (S.step r) l := by
  rintro S ln l r ⟨rs, h, rfl⟩ hr hn
  exact ⟨rs ++ [r], h.snoc rfl hr hn, by rw [List.foldl_append]; rfl⟩

/-- At the end of the text the table is the text's. -/
theorem Trc.end {S0 S : Sm} {l0 : List UInt8} (h : Trc S0 l0 S []) : S = endS S0 l0 := by
  obtain ⟨rs, h, rfl⟩ := h
  obtain ⟨a1, a2⟩ := (Pre.max l0).choose_spec
  obtain ⟨t, e⟩ := h.pre.chain a1 (a2 _ h.pre)
  have := h.all _ a1
  rw [e, List.length_append] at this
  obtain rfl : t = [] := List.length_eq_zero_iff.mp (by omega)
  unfold endS; rw [e, List.append_nil]

/-- What means the table after the text means every table on the way. -/
theorem Good.endS {S : Sm} {l : List UInt8} {f : Nat → Name} (h : NmD (endS S l).K (endS S l).nn f) : Good f S l :=
  Good.of (Pre.max l).choose_spec.1 (Pre.max l).choose_spec.2 h

theorem endS_le (S : Sm) (l : List UInt8) : S.nn ≤ (endS S l).nn ∧ ∀ i, i < S.nn → (endS S l).K i = S.K i := Sm.run_le _ S

theorem SmOk.endS {S : Sm} (h : SmOk S) (hN : S.N ≠ 0) (l : List UInt8) : SmOk (endS S l) := h.run _ hN

/-- The numbers that the text does not reach keep their ids. -/
theorem Sm.run_ix : ∀ (rs : List LineRec) (S : Sm) (i : Nat), (rs.foldl Sm.step S).N ≤ i → (rs.foldl Sm.step S).ix i = S.ix i
  | [], _, _, _ => rfl
  | r :: rs, S, i, h => by
    have h1 := Sm.run_ix rs (S.step r) i h
    have mono : ∀ (rs : List LineRec) (S : Sm), S.N ≤ (rs.foldl Sm.step S).N := fun rs => by
      induction rs with
      | nil => exact fun _ => Nat.le_refl _
      | cons r rs ih => exact fun S => Nat.le_trans (S.step_N r) (ih _)
    refine h1.trans ?_
    have h2 : (S.step r).N ≤ i := Nat.le_trans (mono rs _) h
    cases r with
    | name j r =>
      show (if i = S.N then _ else S.ix i) = _
      have h2 : S.N + 1 ≤ i := h2
      exact ite_eq_right (by omega)
    | _ => rfl

theorem Trc.ix {S0 S : Sm} {l0 l : List UInt8} (h : Trc S0 l0 S l) {i : Nat} (hi : S.N ≤ i) : S.ix i = S0.ix i := by
  obtain ⟨rs, -, rfl⟩ := h; exact Sm.run_ix rs S0 i hi

theorem Trc.nn {S0 S : Sm} {l0 l : List UInt8} (h : Trc S0 l0 S l) : S0.nn ≤ S.nn := by
  obtain ⟨rs, -, rfl⟩ := h; exact (Sm.run_le rs S0).1

end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.SmOk.ex
#print axioms ConPanqueque.Lift.Txt.SmOk.endS
#print axioms ConPanqueque.Lift.Txt.Trc.end
#print axioms ConPanqueque.Lift.Txt.Trc.ix
#print axioms ConPanqueque.Lift.Txt.Good.endS
