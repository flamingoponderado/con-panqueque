import ConPanqueque.Lift.Trial.PinAx

/-!
# Trial: what a name asks for

**`pk_names_wp`**: `pk_names` returns 0 only for a name that con-leche's checker does not treat specially; otherwise the number of a gate, for a name of its class.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche
open NM.L2 (State Atoms)

variable {σ : Type}

/-- The operations by their numbers. -/
def opNm : List Name := [natAddName, natSubName, natMulName, natPowName, natBeqName, natBleName, natDivName, natModName, natGcdName, natLandName, natLorName, natXorName, natShiftLeftName, natShiftRightName, natPredName]

theorem opNm_cell : ∀ i (h : i < 14), ((68719477272 + nw (8 * i) : W), opNm[i]'(Nat.lt_of_lt_of_le h (by decide))) ∈ pinCells := by
  intro i h
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pinCells, opNm, nw]

/-- The cells against one name. -/
def CellK (C : Ctx) (m : W → W) (A : Atoms) (c : Nat) : Prop := ∀ a n, (a, n) ∈ pinCells → ∃ v, ld64 C m a = some v ∧ (nw c = v ↔ A.name c = n)

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {A : Atoms} {s : St σ} {c nnm : Nat}

theorem PinC.cellK {ns} {I : IdMap} {nn} {nl} (h : PinC C s.mem A ns I nn nnm nl) (hN : NamC C s.mem A nnm) (hc : c < nnm) : CellK C s.mem A c := fun a n ha => by
  obtain ⟨i, i1, i2, i3⟩ := h.cell a n ha
  have := hN.bd
  exact ⟨nw i, i2, fun e => by rw [nw_inj (by omega) (by omega) e, i3], fun e => by rw [hN.inj c i hc i1 (e.trans i3.symm)]⟩

/-- The number of an operation. -/
def OpI (n : Name) (w : W) : Prop := ∃ i, i ≤ 15 ∧ w = nw i ∧ (∀ h : i < 15, n = opNm[i]) ∧ (i = 15 → n ∉ opNm)

set_option maxRecDepth 8000 in
theorem opindex_nm (_hA : DomAll C) (h : CellK C s.mem A c) : wp (Nm.l_pn_op_index C (nw c)) (fun w s' => Still s s' ∧ OpI (A.name c) w) X s := by
  dsimp only [Nm.l_pn_op_index, Nm.s_pn_op_index]
  obtain ⟨v, v1, v2⟩ := h 300647710720 natPredName (by simp [pinCells])
  refine wp_ev v1 (wp_ite (fun q => wp_pure ⟨⟨rfl, rfl⟩, 14, by decide, rfl, fun _ => v2.1 q, fun e => absurd e (by decide)⟩) fun q0 => wp_retS (wp_seqS ?_))
  refine wp_while (fun vs s' => Still s s' ∧ ∃ i, i ≤ 14 ∧ vs = [nw i, 68719477272 + nw (8 * i), nw c] ∧ ∀ j (hj : j < i) (h14 : j < 15), A.name c ≠ opNm[j]) ?_ ⟨⟨rfl, rfl⟩, 0, by decide, rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  rintro vs s1 ⟨h1, i, hi, rfl, no⟩
  refine ⟨_, rfl, fun z => ?_, fun z => ?_⟩
  · nrm at z
    have hge : ¬ i < 14 := fun h => by
      rw [ite_eq_left (by rw [BitVec.lt_def, nw_toNat (by omega)]; exact h)] at z; exact absurd z (by decide)
    refine wp_pure ⟨h1, 15, by decide, rfl, fun h => absurd h (by decide), fun _ hm => ?_⟩
    obtain ⟨j, j1, j2⟩ := List.getElem_of_mem hm
    have j1' : j < 15 := j1
    by_cases e : j = 14
    · subst e; exact q0 (v2.2 j2.symm)
    · exact no j (by omega) j1' j2.symm
  · nrm at z
    have hlt : i < 14 := Classical.byContradiction fun h => z (ite_eq_right fun h' => h (by rw [BitVec.lt_def, nw_toNat (by omega)] at h'; exact h'))
    nrm
    obtain ⟨u, u1, u2⟩ := h _ _ (opNm_cell i hlt)
    refine wp_ev (a := u) (by show ld64 C s1.mem _ = _; rw [h1.1]; exact u1) (wp_ite (fun q => wp_pure ⟨h1, i, by omega, rfl, fun _ => u2.1 q.symm, fun e => by omega⟩) fun q => wp_pure ⟨h1, i + 1, by omega, ?_, fun j hj hj' => ?_⟩)
    · rw [show nw i + 1 = nw (i + 1) by unfold nw; bv_omega, show (68719477272 + nw (8 * i) + 8 : W) = 68719477272 + nw (8 * (i + 1)) by unfold nw; bv_omega]
    · by_cases e : j = i
      · subst e; exact fun x => q (u2.2 x).symm
      · exact no j (by omega) hj'

theorem opNm_nat : ∀ i (h : i < 15), i < 6 ∨ i = 14 → natOpNames.contains (opNm[i]'h) = true := by decide
theorem opNm_div : ∀ i (h : i < 15), 6 ≤ i → i < 14 → natDivModNames.contains (opNm[i]'h) = true := by decide

/-- The class of a gated name. -/
def ClsN (n : Name) (w : W) : Prop :=
  (w = 0 ∧ natOpName n = false) ∨ (w = 1 ∧ natOpNames.contains n = true) ∨ (w = 2 ∧ natDivModNames.contains n = true) ∨ (w = 3 ∧ byteOpNames.contains n = true) ∨ (w = 4 ∧ ofListGateNames.contains n = true)

set_option maxRecDepth 8000 in
theorem class_nm (hA : DomAll C) (h : CellK C s.mem A c) {pw : W} (hw : ld64 C s.mem (115964116992 + nw c <<< (4 : Nat) + 8) = some pw) (hw0 : pw >>> (48 : Nat) ≠ 0) :
    wp (Nm.l_pn_class C (nw c)) (fun w s' => Still s s' ∧ ClsN (A.name c) w) X s := by
  dsimp only [Nm.l_pn_class, Nm.s_pn_class]
  refine wp_ev hw (wp_ite (fun q => absurd q hw0) fun _ => wp_retS (wp_call ((opindex_nm (s := s.dec) hA h).imp (fun w s1 h1 => ?_) fun _ _ _ x => wp_throw x)))
  obtain ⟨h1, i, i1, rfl, i2, i3⟩ := h1
  have h1 : Still s s1 := h1
  have hi : (nw i).toNat = i := nw_toNat (by omega)
  refine wp_ite (fun q => wp_pure ⟨h1, .inr (.inl ⟨rfl, ?_⟩)⟩) fun q1 => wp_ite (fun q => wp_pure ⟨h1, .inr (.inl ⟨rfl, ?_⟩)⟩) fun q2 => wp_ite (fun q => wp_pure ⟨h1, .inr (.inr (.inl ⟨rfl, ?_⟩))⟩) fun q3 => ?_
  · rw [BitVec.lt_def, hi] at q
    have q : i < 6 := q
    rw [i2 (by omega)]; exact opNm_nat i (by omega) (.inl q)
  · have q : i = 14 := nw_inj (by omega) (by decide) q
    rw [i2 (by omega)]; exact opNm_nat i (by omega) (.inr q)
  · rw [BitVec.lt_def, hi] at q q1
    have q : i < 14 := q
    have q1 : ¬ i < 6 := q1
    rw [i2 (by omega)]; exact opNm_div i (by omega) (by omega) q
  have i15 : i = 15 := by
    rw [BitVec.lt_def, hi] at q3
    have q3 : ¬ i < 14 := q3
    have q2 : i ≠ 14 := fun e => q2 (by rw [e]; rfl)
    omega
  have no := i3 i15
  have h : CellK C s1.mem A c := by rw [h1.1]; exact h
  obtain ⟨v0, u0, n0⟩ := h 68719477512 byteArraySizeName (by simp [pinCells])
  refine wp_ev u0 (wp_ite (fun q => wp_pure ⟨h1, .inr (.inr (.inr (.inl ⟨rfl, ?_⟩)))⟩) fun g0 => ?_)
  · rw [n0.1 q]; decide
  obtain ⟨v1, u1, n1⟩ := h 68719477520 byteArrayGetAsNatName (by simp [pinCells])
  refine wp_ev u1 (wp_ite (fun q => wp_pure ⟨h1, .inr (.inr (.inr (.inl ⟨rfl, ?_⟩)))⟩) fun g1 => ?_)
  · rw [n1.1 q]; decide
  obtain ⟨v2, u2, n2⟩ := h 68719477464 uint8OfNatName (by simp [pinCells])
  refine wp_ev u2 (wp_ite (fun q => wp_pure ⟨h1, .inr (.inr (.inr (.inl ⟨rfl, ?_⟩)))⟩) fun g2 => ?_)
  · rw [n2.1 q]; decide
  obtain ⟨v3, u3, n3⟩ := h 68719477416 stringOfListName (by simp [pinCells])
  refine wp_ev u3 (wp_ite (fun q => wp_pure ⟨h1, .inr (.inr (.inr (.inr ⟨rfl, ?_⟩)))⟩) fun g3 => ?_)
  · rw [n3.1 q]; decide
  obtain ⟨v4, u4, n4⟩ := h 68719477504 charOfNatName (by simp [pinCells])
  refine wp_ev u4 (wp_ite (fun q => wp_pure ⟨h1, .inr (.inr (.inr (.inr ⟨rfl, ?_⟩)))⟩) fun g4 => ?_)
  · rw [n4.1 q]; decide
  refine wp_pure ⟨h1, .inl ⟨rfl, ?_⟩⟩
  simp only [opNm, List.mem_cons, List.not_mem_nil, or_false, not_or] at no
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14⟩ := no
  refine Bool.eq_false_iff.2 fun e => ?_
  simp only [natOpName, natOpNames, natDivModNames, byteOpNames, ofListGateNames, Bool.or_eq_true, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at e
  grind

set_option maxRecDepth 8000 in
theorem isreduce_nm (_hA : DomAll C) (h : CellK C s.mem A c) : wp (Nm.l_pn_is_reduce C (nw c)) (fun w s' => s' = s ∧ (w = 0 ↔ A.name c ∉ reduceOpNames)) X s := by
  dsimp only [Nm.l_pn_is_reduce, Nm.s_pn_is_reduce]
  obtain ⟨v0, u0, n0⟩ := h 300647710920 reduceNatName (by simp [pinCells])
  obtain ⟨v1, u1, n1⟩ := h 300647710928 reduceBoolName (by simp [pinCells])
  refine wp_ev u0 (wp_ite (fun q => wp_pure ⟨rfl, fun e => absurd e (by decide), fun e => absurd (n0.1 q) fun e' => e (by rw [e']; decide)⟩) fun g0 => wp_ev u1 (wp_pure ⟨rfl, ?_⟩))
  simp only [reduceOpNames, List.mem_cons, List.not_mem_nil, or_false, not_or]
  by_cases q : nw c = v1
  · rw [ite_eq_left q]; exact ⟨fun e => absurd e (by decide), fun e => absurd (n1.1 q) e.2⟩
  · rw [ite_eq_right q]; exact ⟨fun _ => ⟨fun e => g0 (n0.2 e), fun e => q (n1.2 e)⟩, fun _ => rfl⟩

set_option maxRecDepth 8000 in
theorem reserved_nm (_hA : DomAll C) (h : CellK C s.mem A c) {pw : W} (hw : ld64 C s.mem (115964116992 + nw c <<< (4 : Nat) + 8) = some pw) (hw0 : pw >>> (48 : Nat) ≠ 0) :
    wp (Nm.l_pn_reserved C (nw c)) (fun w s' => s' = s ∧ (w = 0 → reservedBasisNames.contains (A.name c) = false)) X s := by
  dsimp only [Nm.l_pn_reserved, Nm.s_pn_reserved]
  refine wp_ev hw (wp_ite (fun q => absurd q hw0) fun _ => ?_)
  obtain ⟨v0, u0, n0⟩ := h 68719477992 eqName (by simp [pinCells])
  refine wp_ev u0 (wp_ite (fun _ => wp_pure ⟨rfl, fun e => absurd e (by decide)⟩) fun g0 => ?_)
  obtain ⟨v1, u1, n1⟩ := h 300647710736 eqReflName (by simp [pinCells])
  refine wp_ev u1 (wp_ite (fun _ => wp_pure ⟨rfl, fun e => absurd e (by decide)⟩) fun g1 => ?_)
  obtain ⟨v2, u2, n2⟩ := h 300647710744 (eqName.str "rec") (by simp [pinCells])
  refine wp_ev u2 (wp_ite (fun _ => wp_pure ⟨rfl, fun e => absurd e (by decide)⟩) fun g2 => ?_)
  obtain ⟨v3, u3, n3⟩ := h 68719477248 natName (by simp [pinCells])
  refine wp_ev u3 (wp_ite (fun _ => wp_pure ⟨rfl, fun e => absurd e (by decide)⟩) fun g3 => ?_)
  obtain ⟨v4, u4, n4⟩ := h 68719477256 natZeroName (by simp [pinCells])
  refine wp_ev u4 (wp_ite (fun _ => wp_pure ⟨rfl, fun e => absurd e (by decide)⟩) fun g4 => ?_)
  obtain ⟨v5, u5, n5⟩ := h 68719477264 natSuccName (by simp [pinCells])
  refine wp_ev u5 (wp_ite (fun _ => wp_pure ⟨rfl, fun e => absurd e (by decide)⟩) fun g5 => ?_)
  obtain ⟨v6, u6, n6⟩ := h 300647710728 (natName.str "rec") (by simp [pinCells])
  refine wp_ev u6 (wp_ite (fun _ => wp_pure ⟨rfl, fun e => absurd e (by decide)⟩) fun g6 => ?_)
  obtain ⟨v7, u7, n7⟩ := h 68719478000 emptyName (by simp [pinCells])
  refine wp_ev u7 (wp_ite (fun _ => wp_pure ⟨rfl, fun e => absurd e (by decide)⟩) fun g7 => ?_)
  obtain ⟨v8, u8, n8⟩ := h 300647710752 (emptyName.str "rec") (by simp [pinCells])
  refine wp_ev u8 (wp_ite (fun _ => wp_pure ⟨rfl, fun e => absurd e (by decide)⟩) fun g8 => ?_)
  obtain ⟨v9, u9, n9⟩ := h 68719478008 falseName (by simp [pinCells])
  refine wp_ev u9 (wp_ite (fun _ => wp_pure ⟨rfl, fun e => absurd e (by decide)⟩) fun g9 => ?_)
  obtain ⟨v10, u10, n10⟩ := h 300647710760 (falseName.str "rec") (by simp [pinCells])
  refine wp_ev u10 (wp_ite (fun _ => wp_pure ⟨rfl, fun e => absurd e (by decide)⟩) fun g10 => ?_)
  obtain ⟨v11, u11, n11⟩ := h 68719483624 quotName (by simp [pinCells])
  refine wp_ev u11 (wp_ite (fun _ => wp_pure ⟨rfl, fun e => absurd e (by decide)⟩) fun g11 => ?_)
  obtain ⟨v12, u12, n12⟩ := h 68719483632 quotMkName (by simp [pinCells])
  refine wp_ev u12 (wp_ite (fun _ => wp_pure ⟨rfl, fun e => absurd e (by decide)⟩) fun g12 => ?_)
  obtain ⟨v13, u13, n13⟩ := h 68719483640 quotLiftName (by simp [pinCells])
  refine wp_ev u13 (wp_ite (fun _ => wp_pure ⟨rfl, fun e => absurd e (by decide)⟩) fun g13 => ?_)
  obtain ⟨v14, u14, n14⟩ := h 68719483648 quotIndName (by simp [pinCells])
  refine wp_ev u14 (wp_ite (fun _ => wp_pure ⟨rfl, fun e => absurd e (by decide)⟩) fun g14 => ?_)
  obtain ⟨v15, u15, n15⟩ := h 300647710768 quotSoundName (by simp [pinCells])
  refine wp_ev u15 (wp_ite (fun _ => wp_pure ⟨rfl, fun e => absurd e (by decide)⟩) fun g15 => ?_)
  refine wp_pure ⟨rfl, fun _ => ?_⟩
  refine Bool.eq_false_iff.2 fun e => ?_
  simp only [reservedBasisNames, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at e
  grind

/-- The literals' names. -/
def litNm : List Name := [natName, natZeroName, natSuccName, stringName, stringOfByteArrayName, listName, listNilName, listConsName, byteArrayName, byteArrayMkName, arrayName, arrayMkName, uint8Name, uint8OfNatName]

set_option maxRecDepth 8000 in
theorem litcode_nm (_hA : DomAll C) (h : CellK C s.mem A c) : wp (Nm.l_pn_lit_code C (nw c)) (fun w s' => s' = s ∧ (w = 0 → A.name c ∉ litNm)) X s := by
  dsimp only [Nm.l_pn_lit_code, Nm.s_pn_lit_code]
  obtain ⟨v0, u0, n0⟩ := h 68719477248 natName (by simp [pinCells])
  refine wp_ev u0 (wp_retS ?_)
  refine wp_seqI (fun vs s' => (∃ z, vs = [z, nw c] ∧ (z = 0 → A.name c ≠ natName)) ∧ s' = s) (wp_ite (fun _ => wp_pure ⟨⟨_, rfl, fun e => absurd e (by decide)⟩, rfl⟩) fun q => wp_pure ⟨⟨_, rfl, fun e => fun x => q (n0.2 x)⟩, rfl⟩) ?_
  rintro vs s ⟨⟨z, rfl, z0⟩, rfl⟩
  obtain ⟨v1, u1, n1⟩ := h 68719477256 natZeroName (by simp [pinCells])
  refine wp_ev u1 ?_
  refine wp_seqI (fun vs s' => (∃ z, vs = [z, nw c] ∧ (z = 0 → A.name c ≠ natName ∧ A.name c ≠ natZeroName)) ∧ s' = s) (wp_ite (fun _ => wp_pure ⟨⟨_, rfl, fun e => absurd e (by decide)⟩, rfl⟩) fun q => wp_pure ⟨⟨_, rfl, fun e => ⟨(z0 e), fun x => q (n1.2 x)⟩⟩, rfl⟩) ?_
  clear z z0
  rintro vs s ⟨⟨z, rfl, z0⟩, rfl⟩
  obtain ⟨v2, u2, n2⟩ := h 68719477264 natSuccName (by simp [pinCells])
  refine wp_ev u2 ?_
  refine wp_seqI (fun vs s' => (∃ z, vs = [z, nw c] ∧ (z = 0 → A.name c ≠ natName ∧ A.name c ≠ natZeroName ∧ A.name c ≠ natSuccName)) ∧ s' = s) (wp_ite (fun _ => wp_pure ⟨⟨_, rfl, fun e => absurd e (by decide)⟩, rfl⟩) fun q => wp_pure ⟨⟨_, rfl, fun e => ⟨(z0 e).1, (z0 e).2, fun x => q (n2.2 x)⟩⟩, rfl⟩) ?_
  clear z z0
  rintro vs s ⟨⟨z, rfl, z0⟩, rfl⟩
  obtain ⟨v3, u3, n3⟩ := h 68719477400 stringName (by simp [pinCells])
  refine wp_ev u3 ?_
  refine wp_seqI (fun vs s' => (∃ z, vs = [z, nw c] ∧ (z = 0 → A.name c ≠ natName ∧ A.name c ≠ natZeroName ∧ A.name c ≠ natSuccName ∧ A.name c ≠ stringName)) ∧ s' = s) (wp_ite (fun _ => wp_pure ⟨⟨_, rfl, fun e => absurd e (by decide)⟩, rfl⟩) fun q => wp_pure ⟨⟨_, rfl, fun e => ⟨(z0 e).1, (z0 e).2.1, (z0 e).2.2, fun x => q (n3.2 x)⟩⟩, rfl⟩) ?_
  clear z z0
  rintro vs s ⟨⟨z, rfl, z0⟩, rfl⟩
  obtain ⟨v4, u4, n4⟩ := h 68719477408 stringOfByteArrayName (by simp [pinCells])
  refine wp_ev u4 ?_
  refine wp_seqI (fun vs s' => (∃ z, vs = [z, nw c] ∧ (z = 0 → A.name c ≠ natName ∧ A.name c ≠ natZeroName ∧ A.name c ≠ natSuccName ∧ A.name c ≠ stringName ∧ A.name c ≠ stringOfByteArrayName)) ∧ s' = s) (wp_ite (fun _ => wp_pure ⟨⟨_, rfl, fun e => absurd e (by decide)⟩, rfl⟩) fun q => wp_pure ⟨⟨_, rfl, fun e => ⟨(z0 e).1, (z0 e).2.1, (z0 e).2.2.1, (z0 e).2.2.2, fun x => q (n4.2 x)⟩⟩, rfl⟩) ?_
  clear z z0
  rintro vs s ⟨⟨z, rfl, z0⟩, rfl⟩
  obtain ⟨v5, u5, n5⟩ := h 68719477472 listName (by simp [pinCells])
  refine wp_ev u5 ?_
  refine wp_seqI (fun vs s' => (∃ z, vs = [z, nw c] ∧ (z = 0 → A.name c ≠ natName ∧ A.name c ≠ natZeroName ∧ A.name c ≠ natSuccName ∧ A.name c ≠ stringName ∧ A.name c ≠ stringOfByteArrayName ∧ A.name c ≠ listName)) ∧ s' = s) (wp_ite (fun _ => wp_pure ⟨⟨_, rfl, fun e => absurd e (by decide)⟩, rfl⟩) fun q => wp_pure ⟨⟨_, rfl, fun e => ⟨(z0 e).1, (z0 e).2.1, (z0 e).2.2.1, (z0 e).2.2.2.1, (z0 e).2.2.2.2, fun x => q (n5.2 x)⟩⟩, rfl⟩) ?_
  clear z z0
  rintro vs s ⟨⟨z, rfl, z0⟩, rfl⟩
  obtain ⟨v6, u6, n6⟩ := h 68719477480 listNilName (by simp [pinCells])
  refine wp_ev u6 ?_
  refine wp_seqI (fun vs s' => (∃ z, vs = [z, nw c] ∧ (z = 0 → A.name c ≠ natName ∧ A.name c ≠ natZeroName ∧ A.name c ≠ natSuccName ∧ A.name c ≠ stringName ∧ A.name c ≠ stringOfByteArrayName ∧ A.name c ≠ listName ∧ A.name c ≠ listNilName)) ∧ s' = s) (wp_ite (fun _ => wp_pure ⟨⟨_, rfl, fun e => absurd e (by decide)⟩, rfl⟩) fun q => wp_pure ⟨⟨_, rfl, fun e => ⟨(z0 e).1, (z0 e).2.1, (z0 e).2.2.1, (z0 e).2.2.2.1, (z0 e).2.2.2.2.1, (z0 e).2.2.2.2.2, fun x => q (n6.2 x)⟩⟩, rfl⟩) ?_
  clear z z0
  rintro vs s ⟨⟨z, rfl, z0⟩, rfl⟩
  obtain ⟨v7, u7, n7⟩ := h 68719477488 listConsName (by simp [pinCells])
  refine wp_ev u7 ?_
  refine wp_seqI (fun vs s' => (∃ z, vs = [z, nw c] ∧ (z = 0 → A.name c ≠ natName ∧ A.name c ≠ natZeroName ∧ A.name c ≠ natSuccName ∧ A.name c ≠ stringName ∧ A.name c ≠ stringOfByteArrayName ∧ A.name c ≠ listName ∧ A.name c ≠ listNilName ∧ A.name c ≠ listConsName)) ∧ s' = s) (wp_ite (fun _ => wp_pure ⟨⟨_, rfl, fun e => absurd e (by decide)⟩, rfl⟩) fun q => wp_pure ⟨⟨_, rfl, fun e => ⟨(z0 e).1, (z0 e).2.1, (z0 e).2.2.1, (z0 e).2.2.2.1, (z0 e).2.2.2.2.1, (z0 e).2.2.2.2.2.1, (z0 e).2.2.2.2.2.2, fun x => q (n7.2 x)⟩⟩, rfl⟩) ?_
  clear z z0
  rintro vs s ⟨⟨z, rfl, z0⟩, rfl⟩
  obtain ⟨v8, u8, n8⟩ := h 68719477424 byteArrayName (by simp [pinCells])
  refine wp_ev u8 ?_
  refine wp_seqI (fun vs s' => (∃ z, vs = [z, nw c] ∧ (z = 0 → A.name c ≠ natName ∧ A.name c ≠ natZeroName ∧ A.name c ≠ natSuccName ∧ A.name c ≠ stringName ∧ A.name c ≠ stringOfByteArrayName ∧ A.name c ≠ listName ∧ A.name c ≠ listNilName ∧ A.name c ≠ listConsName ∧ A.name c ≠ byteArrayName)) ∧ s' = s) (wp_ite (fun _ => wp_pure ⟨⟨_, rfl, fun e => absurd e (by decide)⟩, rfl⟩) fun q => wp_pure ⟨⟨_, rfl, fun e => ⟨(z0 e).1, (z0 e).2.1, (z0 e).2.2.1, (z0 e).2.2.2.1, (z0 e).2.2.2.2.1, (z0 e).2.2.2.2.2.1, (z0 e).2.2.2.2.2.2.1, (z0 e).2.2.2.2.2.2.2, fun x => q (n8.2 x)⟩⟩, rfl⟩) ?_
  clear z z0
  rintro vs s ⟨⟨z, rfl, z0⟩, rfl⟩
  obtain ⟨v9, u9, n9⟩ := h 68719477432 byteArrayMkName (by simp [pinCells])
  refine wp_ev u9 ?_
  refine wp_seqI (fun vs s' => (∃ z, vs = [z, nw c] ∧ (z = 0 → A.name c ≠ natName ∧ A.name c ≠ natZeroName ∧ A.name c ≠ natSuccName ∧ A.name c ≠ stringName ∧ A.name c ≠ stringOfByteArrayName ∧ A.name c ≠ listName ∧ A.name c ≠ listNilName ∧ A.name c ≠ listConsName ∧ A.name c ≠ byteArrayName ∧ A.name c ≠ byteArrayMkName)) ∧ s' = s) (wp_ite (fun _ => wp_pure ⟨⟨_, rfl, fun e => absurd e (by decide)⟩, rfl⟩) fun q => wp_pure ⟨⟨_, rfl, fun e => ⟨(z0 e).1, (z0 e).2.1, (z0 e).2.2.1, (z0 e).2.2.2.1, (z0 e).2.2.2.2.1, (z0 e).2.2.2.2.2.1, (z0 e).2.2.2.2.2.2.1, (z0 e).2.2.2.2.2.2.2.1, (z0 e).2.2.2.2.2.2.2.2, fun x => q (n9.2 x)⟩⟩, rfl⟩) ?_
  clear z z0
  rintro vs s ⟨⟨z, rfl, z0⟩, rfl⟩
  obtain ⟨v10, u10, n10⟩ := h 68719477440 arrayName (by simp [pinCells])
  refine wp_ev u10 ?_
  refine wp_seqI (fun vs s' => (∃ z, vs = [z, nw c] ∧ (z = 0 → A.name c ≠ natName ∧ A.name c ≠ natZeroName ∧ A.name c ≠ natSuccName ∧ A.name c ≠ stringName ∧ A.name c ≠ stringOfByteArrayName ∧ A.name c ≠ listName ∧ A.name c ≠ listNilName ∧ A.name c ≠ listConsName ∧ A.name c ≠ byteArrayName ∧ A.name c ≠ byteArrayMkName ∧ A.name c ≠ arrayName)) ∧ s' = s) (wp_ite (fun _ => wp_pure ⟨⟨_, rfl, fun e => absurd e (by decide)⟩, rfl⟩) fun q => wp_pure ⟨⟨_, rfl, fun e => ⟨(z0 e).1, (z0 e).2.1, (z0 e).2.2.1, (z0 e).2.2.2.1, (z0 e).2.2.2.2.1, (z0 e).2.2.2.2.2.1, (z0 e).2.2.2.2.2.2.1, (z0 e).2.2.2.2.2.2.2.1, (z0 e).2.2.2.2.2.2.2.2.1, (z0 e).2.2.2.2.2.2.2.2.2, fun x => q (n10.2 x)⟩⟩, rfl⟩) ?_
  clear z z0
  rintro vs s ⟨⟨z, rfl, z0⟩, rfl⟩
  obtain ⟨v11, u11, n11⟩ := h 68719477448 arrayMkName (by simp [pinCells])
  refine wp_ev u11 ?_
  refine wp_seqI (fun vs s' => (∃ z, vs = [z, nw c] ∧ (z = 0 → A.name c ≠ natName ∧ A.name c ≠ natZeroName ∧ A.name c ≠ natSuccName ∧ A.name c ≠ stringName ∧ A.name c ≠ stringOfByteArrayName ∧ A.name c ≠ listName ∧ A.name c ≠ listNilName ∧ A.name c ≠ listConsName ∧ A.name c ≠ byteArrayName ∧ A.name c ≠ byteArrayMkName ∧ A.name c ≠ arrayName ∧ A.name c ≠ arrayMkName)) ∧ s' = s) (wp_ite (fun _ => wp_pure ⟨⟨_, rfl, fun e => absurd e (by decide)⟩, rfl⟩) fun q => wp_pure ⟨⟨_, rfl, fun e => ⟨(z0 e).1, (z0 e).2.1, (z0 e).2.2.1, (z0 e).2.2.2.1, (z0 e).2.2.2.2.1, (z0 e).2.2.2.2.2.1, (z0 e).2.2.2.2.2.2.1, (z0 e).2.2.2.2.2.2.2.1, (z0 e).2.2.2.2.2.2.2.2.1, (z0 e).2.2.2.2.2.2.2.2.2.1, (z0 e).2.2.2.2.2.2.2.2.2.2, fun x => q (n11.2 x)⟩⟩, rfl⟩) ?_
  clear z z0
  rintro vs s ⟨⟨z, rfl, z0⟩, rfl⟩
  obtain ⟨v12, u12, n12⟩ := h 68719477456 uint8Name (by simp [pinCells])
  refine wp_ev u12 ?_
  refine wp_seqI (fun vs s' => (∃ z, vs = [z, nw c] ∧ (z = 0 → A.name c ≠ natName ∧ A.name c ≠ natZeroName ∧ A.name c ≠ natSuccName ∧ A.name c ≠ stringName ∧ A.name c ≠ stringOfByteArrayName ∧ A.name c ≠ listName ∧ A.name c ≠ listNilName ∧ A.name c ≠ listConsName ∧ A.name c ≠ byteArrayName ∧ A.name c ≠ byteArrayMkName ∧ A.name c ≠ arrayName ∧ A.name c ≠ arrayMkName ∧ A.name c ≠ uint8Name)) ∧ s' = s) (wp_ite (fun _ => wp_pure ⟨⟨_, rfl, fun e => absurd e (by decide)⟩, rfl⟩) fun q => wp_pure ⟨⟨_, rfl, fun e => ⟨(z0 e).1, (z0 e).2.1, (z0 e).2.2.1, (z0 e).2.2.2.1, (z0 e).2.2.2.2.1, (z0 e).2.2.2.2.2.1, (z0 e).2.2.2.2.2.2.1, (z0 e).2.2.2.2.2.2.2.1, (z0 e).2.2.2.2.2.2.2.2.1, (z0 e).2.2.2.2.2.2.2.2.2.1, (z0 e).2.2.2.2.2.2.2.2.2.2.1, (z0 e).2.2.2.2.2.2.2.2.2.2.2, fun x => q (n12.2 x)⟩⟩, rfl⟩) ?_
  clear z z0
  rintro vs s ⟨⟨z, rfl, z0⟩, rfl⟩
  obtain ⟨v13, u13, n13⟩ := h 68719477464 uint8OfNatName (by simp [pinCells])
  refine wp_ev u13 ?_
  refine wp_seqI (fun vs s' => (∃ z, vs = [z, nw c] ∧ (z = 0 → A.name c ≠ natName ∧ A.name c ≠ natZeroName ∧ A.name c ≠ natSuccName ∧ A.name c ≠ stringName ∧ A.name c ≠ stringOfByteArrayName ∧ A.name c ≠ listName ∧ A.name c ≠ listNilName ∧ A.name c ≠ listConsName ∧ A.name c ≠ byteArrayName ∧ A.name c ≠ byteArrayMkName ∧ A.name c ≠ arrayName ∧ A.name c ≠ arrayMkName ∧ A.name c ≠ uint8Name ∧ A.name c ≠ uint8OfNatName)) ∧ s' = s) (wp_ite (fun _ => wp_pure ⟨⟨_, rfl, fun e => absurd e (by decide)⟩, rfl⟩) fun q => wp_pure ⟨⟨_, rfl, fun e => ⟨(z0 e).1, (z0 e).2.1, (z0 e).2.2.1, (z0 e).2.2.2.1, (z0 e).2.2.2.2.1, (z0 e).2.2.2.2.2.1, (z0 e).2.2.2.2.2.2.1, (z0 e).2.2.2.2.2.2.2.1, (z0 e).2.2.2.2.2.2.2.2.1, (z0 e).2.2.2.2.2.2.2.2.2.1, (z0 e).2.2.2.2.2.2.2.2.2.2.1, (z0 e).2.2.2.2.2.2.2.2.2.2.2.1, (z0 e).2.2.2.2.2.2.2.2.2.2.2.2, fun x => q (n13.2 x)⟩⟩, rfl⟩) ?_
  clear z z0
  rintro vs s ⟨⟨z, rfl, z0⟩, rfl⟩
  refine wp_pure ⟨rfl, fun e hm => ?_⟩
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13⟩ := z0 e
  simp only [litNm, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with x | x | x | x | x | x | x | x | x | x | x | x | x | x
  · exact q0 x
  · exact q1 x
  · exact q2 x
  · exact q3 x
  · exact q4 x
  · exact q5 x
  · exact q6 x
  · exact q7 x
  · exact q8 x
  · exact q9 x
  · exact q10 x
  · exact q11 x
  · exact q12 x
  · exact q13 x

/-- What `pk_names` answers for the kind `kd`: 0 at a name without a special meaning, or a gate. -/
def NamesR (n : Name) (kd w : W) : Prop :=
  (w = 0 ∧ NM.L2.special n = false ∧ n ≠ sorryAxName ∧ n ∉ reduceOpNames) ∨ (w ≠ 0 ∧ ((w = 5 ∧ kd = 7 ∧ n ∈ reduceOpNames) ∨ (kd = 2 ∧ ClsN n w)))

theorem special_of {n : Name} (h1 : reservedBasisNames.contains n = false) (h2 : natOpName n = false) (h3 : n ∉ litNm) (h4 : n ≠ charName) : NM.L2.special n = false := by
  simp only [litNm, List.mem_cons, List.not_mem_nil, or_false, not_or] at h3
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13⟩ := h3
  simp only [NM.L2.special, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  simp only [h1, h2, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, h4, not_false_eq_true, and_self]

set_option maxRecDepth 8000 in
/-- **`pk_names`.** -/
theorem pk_names_wp (_hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hE : ∀ v s, X (nm [69, 114, 114]) v s) (h : CellK C s.mem A c) (hN : NamC C s.mem A nnm) (hc : c < nnm) {kd : W} :
    wp (Nm.l_pk_names C (nw c) kd) (fun w s' => Still s s' ∧ NamesR (A.name c) kd w) X s := by
  obtain ⟨pw, hw, hs⟩ := hN.watch c hc
  dsimp only [Nm.l_pk_names, Nm.s_pk_names]
  refine wp_ev hw (wp_ite (fun q => wp_pure ⟨⟨rfl, rfl⟩, .inl ⟨rfl, (hs q).1, fun e => (hs q).2 (by rw [e]; decide), fun e => (hs q).2 ?_⟩⟩) fun hw0 => wp_retS ?_)
  · simp only [reduceOpNames, List.mem_cons, List.not_mem_nil, or_false] at e
    rcases e with e | e <;> rw [e] <;> decide
  refine wp_call ((reserved_nm (s := s.dec) hA h hw hw0).imp (fun r s1 h1 => ?_) fun _ _ _ x => wp_throw x)
  obtain ⟨rfl, hr⟩ := h1
  refine wp_ite (fun q1 => ?_) fun _ => wp_throw (hE _ _)
  have hr := hr q1
  refine wp_popS (wp_call ((class_nm (s := s.dec.dec) hA h hw hw0).imp (fun k s2 h2 => ?_) fun _ _ _ x => wp_throw x))
  obtain ⟨h2, hk⟩ := h2
  have h2 : Still s s2 := h2
  refine wp_ite (fun q2 => ?_) fun q2 => wp_ite (fun _ => wp_throw (hE _ _)) fun q3 => wp_pure ⟨h2, .inr ⟨q2, .inr ⟨Classical.byContradiction q3, hk⟩⟩⟩
  have k0 : natOpName (A.name c) = false := by
    subst q2
    rcases hk with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    all_goals exact absurd h (by decide)
  have h' : CellK C s2.mem A c := by rw [h2.1]; exact h
  refine wp_popS (wp_seqS (wp_call ((isreduce_nm (s := s2.dec) hA h').imp (fun k1 s3 h3 => ?_) fun _ _ _ x => wp_throw x)))
  obtain ⟨rfl, hd⟩ := h3
  refine wp_pure ?_
  refine wp_ite (fun q4 => ?_) fun q4 => wp_ite (fun _ => wp_throw (hE _ _)) fun q5 => wp_pure ⟨h2, .inr ⟨by decide, .inl ⟨rfl, Classical.byContradiction q5, Classical.byContradiction fun e => q4 (hd.2 e)⟩⟩⟩
  have hd := hd.1 q4
  obtain ⟨v, u, n⟩ := h' 68719477536 sorryAxName (by simp [pinCells])
  refine wp_ev (a := v) (by exact u) (wp_ite (fun _ => wp_throw (hE _ _)) fun q6 => ?_)
  refine wp_seqS (wp_call ((litcode_nm (s := s2.dec.dec) hA h').imp (fun k2 s4 h4 => ?_) fun _ _ _ x => wp_throw x))
  obtain ⟨rfl, hl⟩ := h4
  refine wp_pure (wp_ite (fun q7 => ?_) fun _ => wp_throw (hE _ _))
  obtain ⟨v8, u8, n8⟩ := h' 68719477496 charName (by simp [pinCells])
  exact wp_ev (a := v8) (by exact u8) (wp_ite (fun _ => wp_throw (hE _ _)) fun q8 => wp_pure ⟨h2, .inl ⟨rfl, special_of hr k0 (hl q7) fun e => q8 (n8.2 e), fun e => q6 (n.2 e), hd⟩⟩)
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.class_nm
#print axioms ConPanqueque.Lift.Front.reserved_nm
#print axioms ConPanqueque.Lift.Front.litcode_nm
#print axioms ConPanqueque.Lift.Front.pk_names_wp
