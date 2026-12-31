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
  ⟨0, 1, 255, 0, 300647710984, 0, ['?']⟩,
  ⟨1, 3, 7627086, 0, 68719477248, 0, ['N', 'a', 't']⟩,
  ⟨2, 4, 1869768058, 0, 68719477256, 0, ['z', 'e', 'r', 'o']⟩,
  ⟨2, 4, 1667462515, 0, 68719477264, 0, ['s', 'u', 'c', 'c']⟩,
  ⟨2, 3, 6579297, 0, 68719477272, 1, ['a', 'd', 'd']⟩,
  ⟨2, 3, 6452595, 0, 68719477280, 1, ['s', 'u', 'b']⟩,
  ⟨2, 3, 7107949, 0, 68719477288, 1, ['m', 'u', 'l']⟩,
  ⟨2, 3, 7827312, 0, 68719477296, 1, ['p', 'o', 'w']⟩,
  ⟨2, 3, 7431522, 0, 68719477304, 1, ['b', 'e', 'q']⟩,
  ⟨2, 3, 6646882, 0, 68719477312, 1, ['b', 'l', 'e']⟩,
  ⟨2, 3, 7760228, 0, 68719477320, 1, ['d', 'i', 'v']⟩,
  ⟨2, 3, 6582125, 0, 68719477328, 1, ['m', 'o', 'd']⟩,
  ⟨2, 3, 6579047, 0, 68719477336, 1, ['g', 'c', 'd']⟩,
  ⟨2, 4, 1684955500, 0, 68719477344, 1, ['l', 'a', 'n', 'd']⟩,
  ⟨2, 3, 7499628, 0, 68719477352, 1, ['l', 'o', 'r']⟩,
  ⟨2, 3, 7499640, 0, 68719477360, 1, ['x', 'o', 'r']⟩,
  ⟨2, 9, 7378387627334527091, 116, 68719477368, 1, ['s', 'h', 'i', 'f', 't', 'L', 'e', 'f', 't']⟩,
  ⟨2, 10, 7451577718349064307, 29800, 68719477376, 1, ['s', 'h', 'i', 'f', 't', 'R', 'i', 'g', 'h', 't']⟩,
  ⟨2, 4, 1684370032, 0, 300647710720, 1, ['p', 'r', 'e', 'd']⟩,
  ⟨2, 3, 6514034, 0, 300647710728, 0, ['r', 'e', 'c']⟩,
  ⟨1, 4, 1819242306, 0, 68719478016, 0, ['B', 'o', 'o', 'l']⟩,
  ⟨21, 4, 1702195828, 0, 68719477384, 0, ['t', 'r', 'u', 'e']⟩,
  ⟨21, 5, 435728179558, 0, 68719477392, 0, ['f', 'a', 'l', 's', 'e']⟩,
  ⟨1, 2, 28997, 0, 68719477992, 0, ['E', 'q']⟩,
  ⟨24, 4, 1818649970, 0, 300647710736, 0, ['r', 'e', 'f', 'l']⟩,
  ⟨24, 3, 6514034, 0, 300647710744, 0, ['r', 'e', 'c']⟩,
  ⟨1, 5, 521644567877, 0, 68719478000, 0, ['E', 'm', 'p', 't', 'y']⟩,
  ⟨27, 3, 6514034, 0, 300647710752, 0, ['r', 'e', 'c']⟩,
  ⟨1, 5, 435728179526, 0, 68719478008, 0, ['F', 'a', 'l', 's', 'e']⟩,
  ⟨29, 3, 6514034, 0, 300647710760, 0, ['r', 'e', 'c']⟩,
  ⟨1, 6, 113723913172051, 0, 68719477400, 0, ['S', 't', 'r', 'i', 'n', 'g']⟩,
  ⟨31, 11, 8232973144734983791, 7954802, 68719477408, 0, ['o', 'f', 'B', 'y', 't', 'e', 'A', 'r', 'r', 'a', 'y']⟩,
  ⟨31, 6, 128039036675695, 0, 68719477416, 1, ['o', 'f', 'L', 'i', 's', 't']⟩,
  ⟨1, 9, 7021800394224597314, 121, 68719477424, 0, ['B', 'y', 't', 'e', 'A', 'r', 'r', 'a', 'y']⟩,
  ⟨34, 2, 27501, 0, 68719477432, 0, ['m', 'k']⟩,
  ⟨34, 4, 1702521203, 0, 68719477512, 1, ['s', 'i', 'z', 'e']⟩,
  ⟨34, 9, 8386070238066926951, 33, 68719477520, 1, ['g', 'e', 't', 'A', 's', 'N', 'a', 't', '!']⟩,
  ⟨34, 11, 6153158905105380169, 3688020, 300647710784, 0, ['I', 's', 'V', 'a', 'l', 'i', 'd', 'U', 'T', 'F', '8']⟩,
  ⟨1, 5, 521325933121, 0, 68719477440, 0, ['A', 'r', 'r', 'a', 'y']⟩,
  ⟨39, 2, 27501, 0, 68719477448, 0, ['m', 'k']⟩,
  ⟨1, 5, 242471553365, 0, 68719477456, 0, ['U', 'I', 'n', 't', '8']⟩,
  ⟨41, 5, 499848734319, 0, 68719477464, 1, ['o', 'f', 'N', 'a', 't']⟩,
  ⟨1, 4, 1953720652, 0, 68719477472, 0, ['L', 'i', 's', 't']⟩,
  ⟨43, 3, 7104878, 0, 68719477480, 0, ['n', 'i', 'l']⟩,
  ⟨43, 4, 1936617315, 0, 68719477488, 0, ['c', 'o', 'n', 's']⟩,
  ⟨43, 10, 8026380204482393205, 25956, 300647710776, 1, ['u', 't', 'f', '8', 'E', 'n', 'c', 'o', 'd', 'e']⟩,
  ⟨1, 4, 1918986307, 0, 68719477496, 0, ['C', 'h', 'a', 'r']⟩,
  ⟨47, 5, 499848734319, 0, 68719477504, 1, ['o', 'f', 'N', 'a', 't']⟩,
  ⟨1, 6, 109286893316418, 0, 300647710792, 0, ['B', 'i', 't', 'V', 'e', 'c']⟩,
  ⟨1, 3, 7235910, 0, 300647710800, 0, ['F', 'i', 'n']⟩,
  ⟨1, 6, 55196578105685, 0, 300647710808, 0, ['U', 'I', 'n', 't', '3', '2']⟩,
  ⟨1, 11, 7234279027721593189, 6644597, 68719477528, 1, ['e', 'a', 'g', 'e', 'r', 'R', 'e', 'd', 'u', 'c', 'e']⟩,
  ⟨1, 7, 33848987072229235, 0, 68719477536, 0, ['s', 'o', 'r', 'r', 'y', 'A', 'x']⟩,
  ⟨1, 4, 1953461585, 0, 68719483624, 0, ['Q', 'u', 'o', 't']⟩,
  ⟨54, 2, 27501, 0, 68719483632, 0, ['m', 'k']⟩,
  ⟨54, 4, 1952868716, 0, 68719483640, 0, ['l', 'i', 'f', 't']⟩,
  ⟨54, 3, 6581865, 0, 68719483648, 0, ['i', 'n', 'd']⟩,
  ⟨54, 5, 431349919603, 0, 300647710768, 0, ['s', 'o', 'u', 'n', 'd']⟩,
  ⟨1, 7, 32783474371818096, 0, 300647710816, 0, ['p', 'r', 'o', 'p', 'e', 'x', 't']⟩,
  ⟨1, 9, 7017568588951284803, 108, 300647710824, 0, ['C', 'l', 'a', 's', 's', 'i', 'c', 'a', 'l']⟩,
  ⟨60, 6, 111477645076579, 0, 300647710832, 0, ['c', 'h', 'o', 'i', 'c', 'e']⟩,
  ⟨1, 3, 6710857, 0, 300647710840, 0, ['I', 'f', 'f']⟩,
  ⟨62, 5, 478661602921, 0, 300647710848, 0, ['i', 'n', 't', 'r', 'o']⟩,
  ⟨62, 3, 6514034, 0, 300647710856, 0, ['r', 'e', 'c']⟩,
  ⟨1, 8, 8751743591043198798, 0, 300647710864, 0, ['N', 'o', 'n', 'e', 'm', 'p', 't', 'y']⟩,
  ⟨65, 5, 478661602921, 0, 300647710872, 0, ['i', 'n', 't', 'r', 'o']⟩,
  ⟨65, 3, 6514034, 0, 300647710880, 0, ['r', 'e', 'c']⟩,
  ⟨1, 4, 1702195796, 0, 300647710888, 0, ['T', 'r', 'u', 'e']⟩,
  ⟨68, 5, 478661602921, 0, 300647710896, 0, ['i', 'n', 't', 'r', 'o']⟩,
  ⟨1, 4, 1851876684, 0, 300647710904, 0, ['L', 'e', 'a', 'n']⟩,
  ⟨70, 13, 7885595639981372020, 491327875440, 300647710912, 0, ['t', 'r', 'u', 's', 't', 'C', 'o', 'm', 'p', 'i', 'l', 'e', 'r']⟩,
  ⟨70, 9, 7011653147708122482, 116, 300647710920, 0, ['r', 'e', 'd', 'u', 'c', 'e', 'N', 'a', 't']⟩,
  ⟨70, 10, 8017081764518585714, 27759, 300647710928, 0, ['r', 'e', 'd', 'u', 'c', 'e', 'B', 'o', 'o', 'l']⟩,
  ⟨70, 11, 7305812094582154863, 7627086, 300647710936, 0, ['o', 'f', 'R', 'e', 'd', 'u', 'c', 'e', 'N', 'a', 't']⟩,
  ⟨70, 12, 7305812094582154863, 1819242306, 300647710944, 0, ['o', 'f', 'R', 'e', 'd', 'u', 'c', 'e', 'B', 'o', 'o', 'l']⟩,
  ⟨1, 2, 25460, 0, 300647710952, 0, ['t', 'c']⟩,
  ⟨1, 3, 7235952, 0, 300647710960, 0, ['p', 'i', 'n']⟩,
  ⟨1, 5, 439956238960, 0, 300647710968, 0, ['p', 'r', 'o', 'o', 'f']⟩,
  ⟨1, 4, 1852403828, 0, 300647710976, 0, ['t', 'p', 'i', 'n']⟩,
  ⟨1, 8, 7881706585162281071, 0, 300647710992, 0, ['o', 'p', 't', 'P', 'a', 'r', 'a', 'm']⟩,
  ⟨1, 9, 7021781767119205729, 109, 300647711000, 0, ['a', 'u', 't', 'o', 'P', 'a', 'r', 'a', 'm']⟩,
  ⟨1, 8, 7881706585162282351, 0, 300647711008, 0, ['o', 'u', 't', 'P', 'a', 'r', 'a', 'm']⟩,
  ⟨1, 12, 5797387604264314227, 1835102817, 300647711016, 0, ['s', 'e', 'm', 'i', 'O', 'u', 't', 'P', 'a', 'r', 'a', 'm']⟩,
  ⟨70, 6, 132359960557907, 0, 300647711024, 0, ['S', 'y', 'n', 't', 'a', 'x']⟩,
  ⟨84, 7, 29113321788762477, 0, 300647711032, 0, ['m', 'i', 's', 's', 'i', 'n', 'g']⟩]

/-- The bytes of the component. -/
def WE.by (r : WE) : List UInt8 := (List.range r.len).map fun k => UInt8.ofNat (if k < 8 then r.w0.toNat / 256 ^ k % 256 else r.w1.toNat / 256 ^ (k - 8) % 256)

/-- The names of the rows, by number: 0 is none, 1 the anonymous one. -/
def WNm : List Name := (WL.drop 1).foldl (fun acc r => acc ++ [.str (acc.getD r.pw .anonymous) (String.ofList r.cs)]) [.num .anonymous 0, .anonymous]

/-- The key of row `i`. -/
def Kw (i : Nat) : Nat × Cmpt := match WL[i - 1]? with
  | some r => (r.pw, .str r.by)
  | none => (0, .num 0)

/-- Checks of one row. -/
def wOk (i : Nat) : Bool := match WL[i]? with
  | some r => decide (r.pw ≤ i) && decide (r.len ≤ 16) && decide (r.len < 8 → r.w0.toNat < 256 ^ r.len) && decide (r.len ≤ 8 → r.w1 = 0) && decide (r.len < 16 → 8 < r.len → r.w1.toNat < 256 ^ (r.len - 8)) && decide (0 < r.len) &&
      (decide (i = 0) || (decide (0 < r.pw) && decide (r.cs.flatMap String.utf8EncodeChar = r.by) && eqN (WNm.getD (i + 1) .anonymous) (.str (WNm.getD r.pw .anonymous) (String.ofList r.cs))))
  | none => false

theorem wl_len : WL.length = 85 := rfl

theorem wOk_all : ((List.range 85).all wOk) = true := by decide +kernel

/-- No two rows with the same key, no two with the same cell. -/
theorem wl_dis : (List.range 85).all (fun i => (List.range 85).all fun j => match WL[i]?, WL[j]? with
    | some r, some r' => decide (i = j) || (decide (r.cell ≠ r'.cell) && decide (¬ (r.pw = r'.pw ∧ r.len = r'.len ∧ r.w0 = r'.w0 ∧ r.w1 = r'.w1)))
    | _, _ => false) = true := by decide +kernel

/-- The cells. -/
def CellW (q : W) : Prop := (68719477248 ≤ q.toNat ∧ q.toNat < 68719477544) ∨ (68719477992 ≤ q.toNat ∧ q.toNat < 68719478024) ∨ (68719483624 ≤ q.toNat ∧ q.toNat < 68719483656) ∨ (300647710720 ≤ q.toNat ∧ q.toNat < 300647711040)

theorem wl_cell : ∀ r ∈ WL, CellW r.cell ∧ r.cell.toNat % 8 = 0 := by unfold CellW; decide +kernel

/-- **What the rows are.** -/
theorem wl_at {i : Nat} (hi : i < 85) : ∃ r, WL[i]? = some r ∧ r.pw ≤ i ∧ r.len ≤ 16 ∧ 0 < r.len ∧ (r.len < 8 → r.w0.toNat < 256 ^ r.len) ∧ (r.len ≤ 8 → r.w1 = 0) ∧ (r.len < 16 → 8 < r.len → r.w1.toNat < 256 ^ (r.len - 8)) ∧
    (0 < i → 0 < r.pw ∧ r.by = sby (String.ofList r.cs) ∧ WNm.getD (i + 1) .anonymous = .str (WNm.getD r.pw .anonymous) (String.ofList r.cs)) := by
  have h := List.all_eq_true.1 wOk_all i (List.mem_range.2 hi)
  unfold wOk at h
  cases e : WL[i]? with
  | none => rw [e] at h; exact nomatch h
  | some r =>
    rw [e] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    refine ⟨r, rfl, h1, h2, h6, h3, h4, h5, fun i0 => ?_⟩
    obtain ⟨⟨h0, h7⟩, h8⟩ := h7.resolve_left (by omega)
    exact ⟨h0, by unfold sby; rw [String.toList_ofList]; exact h7.symm, eqN_ok h8⟩

theorem wl_ne {i j : Nat} (hi : i < 85) (hj : j < 85) (hne : i ≠ j) {r r' : WE} (h : WL[i]? = some r) (h' : WL[j]? = some r') : r.cell ≠ r'.cell ∧ ¬ (r.pw = r'.pw ∧ r.len = r'.len ∧ r.w0 = r'.w0 ∧ r.w1 = r'.w1) := by
  have q := List.all_eq_true.1 (List.all_eq_true.1 wl_dis i (List.mem_range.2 hi)) j (List.mem_range.2 hj)
  rw [h, h'] at q
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at q
  exact q.resolve_left hne

/-- The special names. -/
def spL : List Name := reservedBasisNames ++ (natOpNames ++ natDivModNames ++ byteOpNames ++ ofListGateNames) ++ [natName, natZeroName, natSuccName, stringName, stringOfByteArrayName, listName, listNilName, listConsName, byteArrayName, byteArrayMkName, arrayName, arrayMkName,
  uint8Name, uint8OfNatName, charName] ++ watchedNames

theorem spL_in : spL.all (fun n => (List.range 86).any fun i => decide (1 < i) && eqN (WNm.getD i .anonymous) n) = true := by decide +kernel

theorem spL_all {n : Name} (h : NM.L2.special n = true ∨ n ∈ watchedNames) : n ∈ spL := by
  unfold spL
  rcases h with h | h
  · simp only [NM.L2.special, natOpName, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    grind
  · exact List.mem_append_right _ h

/-- **Every special name has a row.** -/
theorem wl_known {n : Name} (h : NM.L2.special n = true ∨ n ∈ watchedNames) : ∃ i, 1 < i ∧ i < 86 ∧ WNm.getD i .anonymous = n := by
  have q := List.all_eq_true.1 spL_in n (spL_all h)
  obtain ⟨i, i1, i2⟩ := List.any_eq_true.1 q
  obtain ⟨i3, i4⟩ := Bool.and_eq_true_iff.1 i2
  exact ⟨i, of_decide_eq_true i3, List.mem_range.1 i1, eqN_ok i4⟩

/-- The name of the number 0 is not special. -/
theorem num_plain (v : Nat) : ¬ (NM.L2.special (.num .anonymous v) = true ∨ (.num .anonymous v : Name) ∈ watchedNames) := by
  intro h
  obtain ⟨i, i1, i2, i3⟩ := wl_known h
  obtain ⟨r, -, -, -, -, -, -, -, e⟩ := wl_at (i := i - 1) (by omega)
  obtain ⟨-, -, e⟩ := e (by omega)
  rw [show i - 1 + 1 = i by omega, i3] at e
  exact nomatch e

/-- **What the ids mean**: a function that is right for the rows' keys gives the rows' names. -/
theorem wl_name {K : Nat → Nat × Cmpt} {nn : Nat} {f : Nat → Name} (h : NmD K nn f) (hn : 86 ≤ nn) (hK : ∀ i, 0 < i → i < 86 → K i = Kw i) : ∀ i, 0 < i → i < 86 → f i = WNm.getD i .anonymous := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro i00 hi
    by_cases i0 : i = 1
    · subst i0; exact h.z
    · obtain ⟨r, r1, r2, -, -, -, -, -, r9⟩ := wl_at (i := i - 1) (by omega)
      obtain ⟨r0, r8, r9⟩ := r9 (by omega)
      obtain ⟨-, a2⟩ := h.st i (by omega) (by omega)
      rw [hK i (by omega) hi] at a2
      unfold Kw at a2
      rw [r1] at a2
      obtain ⟨y, y1, y2⟩ := a2
      rw [show i - 1 + 1 = i by omega] at r9
      rw [y2, r9, ih r.pw (by omega) r0 (by omega), sby_inj (y1.symm.trans r8)]

/-- The pinned cells are among them. -/
theorem pin_wl : ∀ a n, (a, n) ∈ pinCells → ∃ i r, i < 85 ∧ WL[i]? = some r ∧ r.cell = a ∧ WNm.getD (i + 1) .anonymous = n := by
  have h : pinCells.all (fun x => (List.range 85).any fun i => match WL[i]? with | some r => decide (r.cell = x.1) && eqN (WNm.getD (i + 1) .anonymous) x.2 | none => false) = true := by decide +kernel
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
