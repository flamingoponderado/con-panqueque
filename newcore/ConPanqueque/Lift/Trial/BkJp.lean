import ConPanqueque.Lift.Trial.BkJa

/-!
# Trial: the recursors' names, the pure side

**`pins_of`**: what the program looks at (each own recursor is `T.rec` for one member `T`, each member once; each other one is `T₀.rec_j` for one `j` up to their number, each `j` once; the constructors stand in the order of their groups) is `targetRecPins`.
**`dig_repr`**: the bytes of a decimal numeral, from the end.
-/

namespace ConPanqueque.Lift.Front
open ConLeche

/-! ### Decimal numerals -/

/-- The digits of `x`, the last one first. -/
def digR (x : Nat) : List Nat := if h : x < 10 then [x] else x % 10 :: digR (x / 10)
termination_by x
decreasing_by omega

theorem digR_lt {x : Nat} (h : x < 10) : digR x = [x] := by rw [digR]; exact dite_eq_left h
theorem digR_ge {x : Nat} (h : ¬ x < 10) : digR x = x % 10 :: digR (x / 10) := by rw [digR]; exact dite_eq_right h

theorem digR_repr : ∀ x : Nat, (Nat.repr x).toList = ((digR x).map Nat.digitChar).reverse := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x < 10
    · rw [digR_lt h]
      have : ∀ y : Fin 10, (Nat.repr y.1).toList = (([y.1].map Nat.digitChar).reverse) := by decide
      exact this ⟨x, h⟩
    · rw [digR_ge h, List.map_cons, List.reverse_cons, ← ih (x / 10) (by omega)]
      rw [Nat.toList_repr, Nat.toList_repr, Nat.toDigits_of_base_le (by decide) (by omega)]

theorem digR_dig {x : Nat} : ∀ d ∈ digR x, d < 10 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro d hd
    by_cases h : x < 10
    · rw [digR_lt h] at hd; rw [List.mem_singleton.1 hd]; exact h
    · rw [digR_ge h] at hd
      rcases List.mem_cons.1 hd with rfl | hd
      · exact Nat.mod_lt _ (by decide)
      · exact ih (x / 10) (by omega) d hd

/-- The bytes of `rec_x`. -/
theorem recN_bytes (x : Nat) : (s!"rec_{x}").toUTF8.data.toList = [114, 101, 99, 95] ++ ((digR x).map fun d => UInt8.ofNat (48 + d)).reverse := by
  have e : s!"rec_{x}" = "rec_" ++ Nat.repr x := rfl
  have k : ∀ (l : List Nat), (∀ d ∈ l, d < 10) → (l.map Nat.digitChar).flatMap String.utf8EncodeChar = l.map fun d => UInt8.ofNat (48 + d) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a l ih =>
      intro h
      rw [List.map_cons, List.flatMap_cons, ih fun d hd => h d (.tail _ hd), List.map_cons]
      have : ∀ y : Fin 10, String.utf8EncodeChar (Nat.digitChar y.1) = [UInt8.ofNat (48 + y.1)] := by decide
      rw [this ⟨a, h a (.head _)⟩]; rfl
  have b : (Nat.repr x).toUTF8.data.toList = ((digR x).map fun d => UInt8.ofNat (48 + d)).reverse := by
    rw [← List.map_reverse, ← k _ fun d hd => digR_dig d (List.mem_reverse.1 hd), List.map_reverse, ← digR_repr]
    simp only [String.toUTF8, ← String.utf8Encode_toList]
    rfl
  rw [e, ← b]
  simp only [String.toUTF8, String.toByteArray_append]
  rfl

/-! ### Names that cover a list -/

theorem covers_of {α : Type} [BEq α] [LawfulBEq α] {L M : List α} (hL : L.Nodup) (hs : L ⊆ M) (hl : M.length ≤ L.length) : M ⊆ L := by
  intro x hx
  refine Classical.byContradiction fun h => ?_
  have h2 : (x :: L).Nodup := List.nodup_cons.2 ⟨h, hL⟩
  have := List.Nodup.length_le_of_subset h2 (fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ hx) fun h => hs h)
  rw [List.length_cons] at this; omega

theorem setEq_of {L M : List Name} (hL : L.Nodup) (hs : L ⊆ M) (hl : L.length = M.length) : (L.length == M.length && M.all (L.contains ·) && L.all (M.contains ·)) = true := by
  have h2 := covers_of hL hs (Nat.le_of_eq hl.symm)
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem]
  exact ⟨⟨hl, fun x hx => h2 hx⟩, fun x hx => hs hx⟩

theorem reserved_str {q : Name} {x : String} (h : ∀ n ∈ litGuardNames ++ natOpNames ++ natDivModNames ++ byteOpNames ++ ofListGateNames ++ [boolName, boolTrueName, boolFalseName], ∀ q', n ≠ .str q' x) : reservedRecName (.str q x) = false := by
  rw [← Bool.not_eq_true]
  unfold reservedRecName
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, not_or]
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact fun a => h _ (.inl (.inl (.inl (.inl (.inl a))))) q rfl
  · exact fun a => h _ (.inl (.inl (.inl (.inl (.inr a))))) q rfl
  · exact fun a => h _ (.inl (.inl (.inl (.inr a)))) q rfl
  · exact fun a => h _ (.inl (.inl (.inr a))) q rfl
  · exact fun a => h _ (.inl (.inr a)) q rfl
  · exact fun a => h _ (.inr (.inl a)) q rfl
  · exact fun a => h _ (.inr (.inr (.inl a))) q rfl
  · exact fun a => h _ (.inr (.inr (.inr a))) q rfl

/-- The last component of a name. -/
def lastS : Name → Option String
  | .str _ x => some x
  | _ => none

theorem guard_last : ∀ n ∈ litGuardNames ++ natOpNames ++ natDivModNames ++ byteOpNames ++ ofListGateNames ++ [boolName, boolTrueName, boolFalseName], (match lastS n with | some x => decide (x.toUTF8.data.toList.take 3 ≠ [114, 101, 99]) | none => true) = true := by decide +kernel

theorem reserved_rec {q : Name} {x : String} (h : x.toUTF8.data.toList.take 3 = [114, 101, 99]) : reservedRecName (.str q x) = false := by
  refine reserved_str fun n hn q' e => ?_
  have := guard_last n hn
  subst e
  simp only [lastS, h] at this
  exact absurd this (by decide +kernel)

/-! ### The pins -/

theorem pins_of {p : BlockShape} {block : List ConstantInfo} (h1 : blockRecLpsOk p = true) (_hn : p.memberNames.Nodup)
    (own : ∀ rc ∈ p.recs, rc.tgt < p.k → ∃ T ∈ p.memberNames, rc.cvR.name = T.str "rec")
    (ownN : (p.recs.filter fun rc => rc.tgt < p.k).length = p.memberNames.length)
    (aux : ∀ rc ∈ p.recs, ¬ rc.tgt < p.k → ∃ j, j < (recAuxGot p).length ∧ rc.cvR.name = ((p.memberNames.head?).getD .anonymous).str s!"rec_{j + 1}")
    (nd : (p.recs.map (·.cvR.name)).Nodup)
    {cvTs : List ConstantVal} {cs : List (ConstantVal × Nat × Nat)} {rs : List (ConstantVal × Nat × Nat × Bool × List RecRule)} (hb : blockSplit block = some (cvTs, cs, rs)) (b1 : cvTs.length = p.k) (b2 : rs.length = p.recs.length) (b3 : p.allCtors.map (·.1.name) = cs.map (·.1.name)) :
    targetRecPins (m := CheckM) p block = .ok () := by
  have sb : ∀ f : RecShape → Bool, ((p.recs.filter f).map (·.cvR.name)).Nodup := fun f => nd.sublist (List.filter_sublist.map _)
  have u : blockRecNamesUnreserved p = true := by
    unfold blockRecNamesUnreserved
    refine List.all_eq_true.2 fun rc hrc => ?_
    by_cases c : rc.tgt < p.k
    · obtain ⟨T, -, e⟩ := own rc hrc c
      rw [e, reserved_rec (by decide +kernel)]; rfl
    · obtain ⟨j, -, e⟩ := aux rc hrc c
      rw [e, reserved_rec]
      · rfl
      · rw [recN_bytes]; rfl
  have o : blockRecNameSetOk { p with recs := p.recs.filter fun rc => rc.tgt < p.k } = true := by
    unfold blockRecNameSetOk
    have em : (p.members.map fun ms => ms.cvT.name.str "rec") = p.memberNames.map fun T => T.str "rec" := by unfold BlockShape.memberNames; rw [List.map_map]; rfl
    show ((((p.recs.filter fun rc => rc.tgt < p.k).map (·.cvR.name)).length == (p.members.map fun ms => ms.cvT.name.str "rec").length) && _ && _) = true
    rw [em]
    refine setEq_of (sb _) (fun x hx => ?_) (by rw [List.length_map, List.length_map, ownN])
    obtain ⟨rc, h, rfl⟩ := List.mem_map.1 hx
    obtain ⟨h, h'⟩ := List.mem_filter.1 h
    obtain ⟨T, hT, e⟩ := own rc h (by simpa using h')
    rw [e]; exact List.mem_map.2 ⟨T, hT, rfl⟩
  have a : ((recAuxGot p).length == (recAuxWant p).length && (recAuxWant p).all ((recAuxGot p).contains ·) && (recAuxGot p).all ((recAuxWant p).contains ·)) = true := by
    refine setEq_of (sb _) (fun x hx => ?_) (by unfold recAuxGot recAuxWant; rw [List.length_map, List.length_map, List.length_range])
    obtain ⟨rc, h, rfl⟩ := List.mem_map.1 hx
    obtain ⟨h, h'⟩ := List.mem_filter.1 h
    obtain ⟨j, hj, e⟩ := aux rc h (by simpa using h')
    rw [e]
    unfold recAuxGot at hj
    rw [List.length_map] at hj
    exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩
  unfold recAuxGot recAuxWant at a
  unfold targetRecPins
  dsimp only
  rw [ite_eq_left h1, ite_eq_left u, ite_eq_left o, ite_eq_left a, ite_eq_left nd, hb]
  dsimp only
  rw [ite_eq_left (by simp [b1, b2, b3])]
  rfl

end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.pins_of
#print axioms ConPanqueque.Lift.Front.recN_bytes
