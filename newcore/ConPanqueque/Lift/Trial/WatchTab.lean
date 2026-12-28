import ConPanqueque.Lift.Trial.NmF
import ConPanqueque.Lift.Trial.BasVal

/-!
# Trial: the watched names

`WL`: the rows that `fe_winit` writes, and the characters of each.  **`wl_known`**: every name that con-leche's checker treats specially is among them.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Txt
open ConLeche

/-- A row: the prefix's row, the length and the bytes of the component, the cell, a mark; and its characters. -/
structure WE where
  pw : Nat
  len : Nat
  w0 : W
  w1 : W
  cell : W
  sp : W
  cs : List Char

def WL : List WE := [
  ⟨0, 3, 7627086, 0, 68719477248, 0, ['N', 'a', 't']⟩,
  ⟨1, 4, 1869768058, 0, 68719477256, 0, ['z', 'e', 'r', 'o']⟩,
  ⟨1, 4, 1667462515, 0, 68719477264, 0, ['s', 'u', 'c', 'c']⟩,
  ⟨1, 3, 6579297, 0, 68719477272, 1, ['a', 'd', 'd']⟩,
  ⟨1, 3, 6452595, 0, 68719477280, 1, ['s', 'u', 'b']⟩,
  ⟨1, 3, 7107949, 0, 68719477288, 1, ['m', 'u', 'l']⟩,
  ⟨1, 3, 7827312, 0, 68719477296, 1, ['p', 'o', 'w']⟩,
  ⟨1, 3, 7431522, 0, 68719477304, 1, ['b', 'e', 'q']⟩,
  ⟨1, 3, 6646882, 0, 68719477312, 1, ['b', 'l', 'e']⟩,
  ⟨1, 3, 7760228, 0, 68719477320, 1, ['d', 'i', 'v']⟩,
  ⟨1, 3, 6582125, 0, 68719477328, 1, ['m', 'o', 'd']⟩,
  ⟨1, 3, 6579047, 0, 68719477336, 1, ['g', 'c', 'd']⟩,
  ⟨1, 4, 1684955500, 0, 68719477344, 1, ['l', 'a', 'n', 'd']⟩,
  ⟨1, 3, 7499628, 0, 68719477352, 1, ['l', 'o', 'r']⟩,
  ⟨1, 3, 7499640, 0, 68719477360, 1, ['x', 'o', 'r']⟩,
  ⟨1, 9, 7378387627334527091, 116, 68719477368, 1, ['s', 'h', 'i', 'f', 't', 'L', 'e', 'f', 't']⟩,
  ⟨1, 10, 7451577718349064307, 29800, 68719477376, 1, ['s', 'h', 'i', 'f', 't', 'R', 'i', 'g', 'h', 't']⟩,
  ⟨1, 4, 1684370032, 0, 300647710720, 1, ['p', 'r', 'e', 'd']⟩,
  ⟨1, 3, 6514034, 0, 300647710728, 0, ['r', 'e', 'c']⟩,
  ⟨0, 4, 1819242306, 0, 68719478016, 0, ['B', 'o', 'o', 'l']⟩,
  ⟨20, 4, 1702195828, 0, 68719477384, 0, ['t', 'r', 'u', 'e']⟩,
  ⟨20, 5, 435728179558, 0, 68719477392, 0, ['f', 'a', 'l', 's', 'e']⟩,
  ⟨0, 2, 28997, 0, 68719477992, 0, ['E', 'q']⟩,
  ⟨23, 4, 1818649970, 0, 300647710736, 0, ['r', 'e', 'f', 'l']⟩,
  ⟨23, 3, 6514034, 0, 300647710744, 0, ['r', 'e', 'c']⟩,
  ⟨0, 5, 521644567877, 0, 68719478000, 0, ['E', 'm', 'p', 't', 'y']⟩,
  ⟨26, 3, 6514034, 0, 300647710752, 0, ['r', 'e', 'c']⟩,
  ⟨0, 5, 435728179526, 0, 68719478008, 0, ['F', 'a', 'l', 's', 'e']⟩,
  ⟨28, 3, 6514034, 0, 300647710760, 0, ['r', 'e', 'c']⟩,
  ⟨0, 6, 113723913172051, 0, 68719477400, 0, ['S', 't', 'r', 'i', 'n', 'g']⟩,
  ⟨30, 11, 8232973144734983791, 7954802, 68719477408, 0, ['o', 'f', 'B', 'y', 't', 'e', 'A', 'r', 'r', 'a', 'y']⟩,
  ⟨30, 6, 128039036675695, 0, 68719477416, 1, ['o', 'f', 'L', 'i', 's', 't']⟩,
  ⟨0, 9, 7021800394224597314, 121, 68719477424, 0, ['B', 'y', 't', 'e', 'A', 'r', 'r', 'a', 'y']⟩,
  ⟨33, 2, 27501, 0, 68719477432, 0, ['m', 'k']⟩,
  ⟨33, 4, 1702521203, 0, 68719477512, 1, ['s', 'i', 'z', 'e']⟩,
  ⟨33, 9, 8386070238066926951, 33, 68719477520, 1, ['g', 'e', 't', 'A', 's', 'N', 'a', 't', '!']⟩,
  ⟨33, 11, 6153158905105380169, 3688020, 300647710784, 0, ['I', 's', 'V', 'a', 'l', 'i', 'd', 'U', 'T', 'F', '8']⟩,
  ⟨0, 5, 521325933121, 0, 68719477440, 0, ['A', 'r', 'r', 'a', 'y']⟩,
  ⟨38, 2, 27501, 0, 68719477448, 0, ['m', 'k']⟩,
  ⟨0, 5, 242471553365, 0, 68719477456, 0, ['U', 'I', 'n', 't', '8']⟩,
  ⟨40, 5, 499848734319, 0, 68719477464, 1, ['o', 'f', 'N', 'a', 't']⟩,
  ⟨0, 4, 1953720652, 0, 68719477472, 0, ['L', 'i', 's', 't']⟩,
  ⟨42, 3, 7104878, 0, 68719477480, 0, ['n', 'i', 'l']⟩,
  ⟨42, 4, 1936617315, 0, 68719477488, 0, ['c', 'o', 'n', 's']⟩,
  ⟨42, 10, 8026380204482393205, 25956, 300647710776, 1, ['u', 't', 'f', '8', 'E', 'n', 'c', 'o', 'd', 'e']⟩,
  ⟨0, 4, 1918986307, 0, 68719477496, 0, ['C', 'h', 'a', 'r']⟩,
  ⟨46, 5, 499848734319, 0, 68719477504, 1, ['o', 'f', 'N', 'a', 't']⟩,
  ⟨0, 6, 109286893316418, 0, 300647710792, 0, ['B', 'i', 't', 'V', 'e', 'c']⟩,
  ⟨0, 3, 7235910, 0, 300647710800, 0, ['F', 'i', 'n']⟩,
  ⟨0, 6, 55196578105685, 0, 300647710808, 0, ['U', 'I', 'n', 't', '3', '2']⟩,
  ⟨0, 11, 7234279027721593189, 6644597, 68719477528, 1, ['e', 'a', 'g', 'e', 'r', 'R', 'e', 'd', 'u', 'c', 'e']⟩,
  ⟨0, 7, 33848987072229235, 0, 68719477536, 0, ['s', 'o', 'r', 'r', 'y', 'A', 'x']⟩,
  ⟨0, 4, 1953461585, 0, 68719483624, 0, ['Q', 'u', 'o', 't']⟩,
  ⟨53, 2, 27501, 0, 68719483632, 0, ['m', 'k']⟩,
  ⟨53, 4, 1952868716, 0, 68719483640, 0, ['l', 'i', 'f', 't']⟩,
  ⟨53, 3, 6581865, 0, 68719483648, 0, ['i', 'n', 'd']⟩,
  ⟨53, 5, 431349919603, 0, 300647710768, 0, ['s', 'o', 'u', 'n', 'd']⟩,
  ⟨0, 7, 32783474371818096, 0, 300647710816, 0, ['p', 'r', 'o', 'p', 'e', 'x', 't']⟩,
  ⟨0, 9, 7017568588951284803, 108, 300647710824, 0, ['C', 'l', 'a', 's', 's', 'i', 'c', 'a', 'l']⟩,
  ⟨59, 6, 111477645076579, 0, 300647710832, 0, ['c', 'h', 'o', 'i', 'c', 'e']⟩,
  ⟨0, 3, 6710857, 0, 300647710840, 0, ['I', 'f', 'f']⟩,
  ⟨61, 5, 478661602921, 0, 300647710848, 0, ['i', 'n', 't', 'r', 'o']⟩,
  ⟨61, 3, 6514034, 0, 300647710856, 0, ['r', 'e', 'c']⟩,
  ⟨0, 8, 8751743591043198798, 0, 300647710864, 0, ['N', 'o', 'n', 'e', 'm', 'p', 't', 'y']⟩,
  ⟨64, 5, 478661602921, 0, 300647710872, 0, ['i', 'n', 't', 'r', 'o']⟩,
  ⟨64, 3, 6514034, 0, 300647710880, 0, ['r', 'e', 'c']⟩,
  ⟨0, 4, 1702195796, 0, 300647710888, 0, ['T', 'r', 'u', 'e']⟩,
  ⟨67, 5, 478661602921, 0, 300647710896, 0, ['i', 'n', 't', 'r', 'o']⟩,
  ⟨0, 4, 1851876684, 0, 300647710904, 0, ['L', 'e', 'a', 'n']⟩,
  ⟨69, 13, 7885595639981372020, 491327875440, 300647710912, 0, ['t', 'r', 'u', 's', 't', 'C', 'o', 'm', 'p', 'i', 'l', 'e', 'r']⟩,
  ⟨69, 9, 7011653147708122482, 116, 300647710920, 0, ['r', 'e', 'd', 'u', 'c', 'e', 'N', 'a', 't']⟩,
  ⟨69, 10, 8017081764518585714, 27759, 300647710928, 0, ['r', 'e', 'd', 'u', 'c', 'e', 'B', 'o', 'o', 'l']⟩,
  ⟨69, 11, 7305812094582154863, 7627086, 300647710936, 0, ['o', 'f', 'R', 'e', 'd', 'u', 'c', 'e', 'N', 'a', 't']⟩,
  ⟨69, 12, 7305812094582154863, 1819242306, 300647710944, 0, ['o', 'f', 'R', 'e', 'd', 'u', 'c', 'e', 'B', 'o', 'o', 'l']⟩,
  ⟨0, 2, 25460, 0, 300647710952, 0, ['t', 'c']⟩,
  ⟨0, 3, 7235952, 0, 300647710960, 0, ['p', 'i', 'n']⟩,
  ⟨0, 5, 439956238960, 0, 300647710968, 0, ['p', 'r', 'o', 'o', 'f']⟩,
  ⟨0, 4, 1852403828, 0, 300647710976, 0, ['t', 'p', 'i', 'n']⟩]

/-- The bytes of the component. -/
def WE.by (r : WE) : List UInt8 := (List.range r.len).map fun k => UInt8.ofNat (if k < 8 then r.w0.toNat / 256 ^ k % 256 else r.w1.toNat / 256 ^ (k - 8) % 256)

/-- The names of the rows; the first is the anonymous one. -/
def WNm : List Name := WL.foldl (fun acc r => acc ++ [.str (acc.getD r.pw .anonymous) (String.ofList r.cs)]) [.anonymous]

/-- The key of row `i`. -/
def Kw (i : Nat) : Nat × Cmpt := match WL[i - 1]? with
  | some r => (r.pw, .str r.by)
  | none => (0, .num 0)

/-- Checks of one row. -/
def wOk (i : Nat) : Bool := match WL[i]? with
  | some r => decide (r.pw ≤ i) && decide (r.len ≤ 16) && decide (r.len < 8 → r.w0.toNat < 256 ^ r.len) && decide (r.len ≤ 8 → r.w1 = 0) && decide (r.len < 16 → 8 < r.len → r.w1.toNat < 256 ^ (r.len - 8)) && decide (0 < r.len) &&
      decide (r.cs.flatMap String.utf8EncodeChar = r.by) && eqN (WNm.getD (i + 1) .anonymous) (.str (WNm.getD r.pw .anonymous) (String.ofList r.cs))
  | none => false

theorem wl_len : WL.length = 78 := rfl

theorem wOk_all : ((List.range 78).all wOk) = true := by decide +kernel

/-- No two rows with the same key, no two with the same cell. -/
theorem wl_dis : (List.range 78).all (fun i => (List.range 78).all fun j => match WL[i]?, WL[j]? with
    | some r, some r' => decide (i = j) || (decide (r.cell ≠ r'.cell) && decide (¬ (r.pw = r'.pw ∧ r.len = r'.len ∧ r.w0 = r'.w0 ∧ r.w1 = r'.w1)))
    | _, _ => false) = true := by decide +kernel

/-- The cells. -/
def CellW (q : W) : Prop := (68719477248 ≤ q.toNat ∧ q.toNat < 68719477544) ∨ (68719477992 ≤ q.toNat ∧ q.toNat < 68719478024) ∨ (68719483624 ≤ q.toNat ∧ q.toNat < 68719483656) ∨ (300647710720 ≤ q.toNat ∧ q.toNat < 300647710984)

theorem wl_cell : ∀ r ∈ WL, CellW r.cell ∧ r.cell.toNat % 8 = 0 := by unfold CellW; decide +kernel

/-- **What the rows are.** -/
theorem wl_at {i : Nat} (hi : i < 78) : ∃ r, WL[i]? = some r ∧ r.pw ≤ i ∧ r.len ≤ 16 ∧ 0 < r.len ∧ (r.len < 8 → r.w0.toNat < 256 ^ r.len) ∧ (r.len ≤ 8 → r.w1 = 0) ∧ (r.len < 16 → 8 < r.len → r.w1.toNat < 256 ^ (r.len - 8)) ∧
    r.by = sby (String.ofList r.cs) ∧ WNm.getD (i + 1) .anonymous = .str (WNm.getD r.pw .anonymous) (String.ofList r.cs) := by
  have h := List.all_eq_true.1 wOk_all i (List.mem_range.2 hi)
  unfold wOk at h
  cases e : WL[i]? with
  | none => rw [e] at h; exact nomatch h
  | some r =>
    rw [e] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    exact ⟨r, rfl, h1, h2, h6, h3, h4, h5, by unfold sby; rw [String.toList_ofList]; exact h7.symm, eqN_ok h8⟩

theorem wl_ne {i j : Nat} (hi : i < 78) (hj : j < 78) (hne : i ≠ j) {r r' : WE} (h : WL[i]? = some r) (h' : WL[j]? = some r') : r.cell ≠ r'.cell ∧ ¬ (r.pw = r'.pw ∧ r.len = r'.len ∧ r.w0 = r'.w0 ∧ r.w1 = r'.w1) := by
  have q := List.all_eq_true.1 (List.all_eq_true.1 wl_dis i (List.mem_range.2 hi)) j (List.mem_range.2 hj)
  rw [h, h'] at q
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at q
  exact q.resolve_left hne

/-- The special names. -/
def spL : List Name := reservedBasisNames ++ (natOpNames ++ natDivModNames ++ byteOpNames ++ ofListGateNames) ++ [natName, natZeroName, natSuccName, stringName, stringOfByteArrayName, listName, listNilName, listConsName, byteArrayName, byteArrayMkName, arrayName, arrayMkName,
  uint8Name, uint8OfNatName, charName] ++ watchedNames

theorem spL_in : spL.all (fun n => (List.range 79).any fun i => decide (0 < i) && eqN (WNm.getD i .anonymous) n) = true := by decide +kernel

theorem spL_all {n : Name} (h : NM.L2.special n = true ∨ n ∈ watchedNames) : n ∈ spL := by
  unfold spL
  rcases h with h | h
  · simp only [NM.L2.special, natOpName, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    grind
  · exact List.mem_append_right _ h

/-- **Every special name has a row.** -/
theorem wl_known {n : Name} (h : NM.L2.special n = true ∨ n ∈ watchedNames) : ∃ i, 0 < i ∧ i < 79 ∧ WNm.getD i .anonymous = n := by
  have q := List.all_eq_true.1 spL_in n (spL_all h)
  obtain ⟨i, i1, i2⟩ := List.any_eq_true.1 q
  obtain ⟨i3, i4⟩ := Bool.and_eq_true_iff.1 i2
  exact ⟨i, of_decide_eq_true i3, List.mem_range.1 i1, eqN_ok i4⟩

theorem anon_plain : ¬ (NM.L2.special .anonymous = true ∨ (.anonymous : Name) ∈ watchedNames) := by
  intro h
  obtain ⟨i, i1, i2, i3⟩ := wl_known h
  obtain ⟨r, -, -, -, -, -, -, -, -, e⟩ := wl_at (i := i - 1) (by omega)
  rw [show i - 1 + 1 = i by omega, i3] at e
  exact nomatch e

/-- **What the ids mean**: a function that is right for the rows' keys gives the rows' names. -/
theorem wl_name {K : Nat → Nat × Cmpt} {nn : Nat} {f : Nat → Name} (h : NmD K nn f) (hn : 79 ≤ nn) (hK : ∀ i, 0 < i → i < 79 → K i = Kw i) : ∀ i, i < 79 → f i = WNm.getD i .anonymous := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases i0 : i = 0
    · subst i0; exact h.z
    · obtain ⟨r, r1, r2, -, -, -, -, -, r8, r9⟩ := wl_at (i := i - 1) (by omega)
      obtain ⟨-, a2⟩ := h.st i (by omega) (by omega)
      rw [hK i (by omega) hi] at a2
      unfold Kw at a2
      rw [r1] at a2
      obtain ⟨y, y1, y2⟩ := a2
      rw [show i - 1 + 1 = i by omega] at r9
      rw [y2, r9, ih r.pw (by omega) (by omega), sby_inj (y1.symm.trans r8)]

/-- The pinned cells are among them. -/
theorem pin_wl : ∀ a n, (a, n) ∈ pinCells → ∃ i r, i < 78 ∧ WL[i]? = some r ∧ r.cell = a ∧ WNm.getD (i + 1) .anonymous = n := by
  have h : pinCells.all (fun x => (List.range 78).any fun i => match WL[i]? with | some r => decide (r.cell = x.1) && eqN (WNm.getD (i + 1) .anonymous) x.2 | none => false) = true := by decide +kernel
  intro a n hx
  obtain ⟨i, i1, i2⟩ := List.any_eq_true.1 (List.all_eq_true.1 h _ hx)
  cases e : WL[i]? with
  | none => rw [e] at i2; exact nomatch i2
  | some r =>
    rw [e] at i2
    obtain ⟨i3, i4⟩ := Bool.and_eq_true_iff.1 i2
    exact ⟨i, r, List.mem_range.1 i1, e, of_decide_eq_true i3, eqN_ok i4⟩

end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.wl_known
#print axioms ConPanqueque.Lift.Front.wl_name
#print axioms ConPanqueque.Lift.Front.pin_wl
