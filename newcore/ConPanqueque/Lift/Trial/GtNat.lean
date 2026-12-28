import ConPanqueque.Lift.Trial.GtSt

/-!
# Trial: the guard of a `Nat` operation

The operations by their index, `pg_natop_guard` (**`natop_guard_wp`**) and `pg_natop_stored` (**`natop_stored_wp`**), against `natOpGuard` and `natOpStoredOk`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open ConLeche.Model (defnC)
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK NR absN Bnd recStart RuleEnt Rec2G Thm2 QP2 ClB kindOf)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- **The operations by their index.** -/
def opN : Nat → Name
  | 0 => natAddName | 1 => natSubName | 2 => natMulName | 3 => natPowName | 4 => natBeqName | 5 => natBleName | 6 => natDivName | 7 => natModName
  | 8 => natGcdName | 9 => natLandName | 10 => natLorName | 11 => natXorName | 12 => natShiftLeftName | 13 => natShiftRightName | _ => natPredName

/-- The sets of `pg_deps`. -/
def dmW : Nat → W
  | 0 => 1 | 1 => 16386 | 2 => 5 | 3 => 13 | 4 => 16 | 5 => 32 | 6 => 16482 | 7 => 16546 | 8 => 416 | 9 => 741 | 10 => 1255 | 11 => 2277 | 12 => 4134 | 13 => 8290 | 14 => 16384 | _ => 0

/-- Every name that an operation depends on is in its set. -/
theorem deps_in : ∀ i, i < 15 → ∀ n ∈ natOpDeps (opN i), ∃ k : Nat, k < 15 ∧ (dmW i >>> k) &&& 1 ≠ 0 ∧ opN k = n := by
  have h : ∀ i : Fin 15, ∀ n ∈ natOpDeps (opN i.1), ∃ k : Fin 15, (dmW i.1 >>> k.1) &&& 1 ≠ 0 ∧ opN k.1 = n := by decide +kernel
  exact fun i hi n hn => let ⟨k, x⟩ := h ⟨i, hi⟩ n hn; ⟨k.1, k.2, x⟩

theorem opN_cell : ∀ i, i < 14 → ((68719477272 + nw i <<< (3 : Nat) : W), opN i) ∈ pinCells := by
  have h : ∀ i : Fin 14, ((68719477272 + nw i.1 <<< (3 : Nat) : W), opN i.1) ∈ pinCells := by decide +kernel
  exact fun i hi => h ⟨i, hi⟩

/-- An operation is none of the support constants. -/
theorem opN_ne : ∀ i, i < 15 → opN i ≠ natName ∧ opN i ≠ natZeroName ∧ opN i ≠ natSuccName ∧ opN i ≠ boolTrueName ∧ opN i ≠ boolFalseName ∧ opN i ≠ boolName := by
  have h : ∀ i : Fin 15, opN i.1 ≠ natName ∧ opN i.1 ≠ natZeroName ∧ opN i.1 ≠ natSuccName ∧ opN i.1 ≠ boolTrueName ∧ opN i.1 ≠ boolFalseName ∧ opN i.1 ≠ boolName := by decide +kernel
  exact fun i hi => h ⟨i, hi⟩

theorem opN_cls : ∀ i, i < 15 → (opN i = natBeqName ∨ opN i = natBleName ∨ natDivModNames.contains (opN i) = true ↔ 4 ≤ i ∧ i ≤ 13) ∧ (opN i = natPredName ↔ i = 14) ∧ ((opN i = natBeqName ∨ opN i = natBleName) ↔ i = 4 ∨ i = 5) := by
  have h : ∀ i : Fin 15, (opN i.1 = natBeqName ∨ opN i.1 = natBleName ∨ natDivModNames.contains (opN i.1) = true ↔ 4 ≤ i.1 ∧ i.1 ≤ 13) ∧ (opN i.1 = natPredName ↔ i.1 = 14) ∧ ((opN i.1 = natBeqName ∨ opN i.1 = natBleName) ↔ i.1 = 4 ∨ i.1 = 5) := by
    decide +kernel
  exact fun i hi => h ⟨i, hi⟩

/-- What the guard finds in the environment before the operation is stored. -/
structure NatG (env : Env) (i : Nat) : Prop where
  sup : natLitSupported env = true
  deps : ∀ n ∈ natOpDeps (opN i), n = opN i ∨ (env.find? n).isSome = true
  bool : 4 ≤ i → i ≤ 13 → StOk env 14 0 boolTrueName ∧ StOk env 14 0 boolFalseName

theorem find_consC {env : Env} {c : ConstantInfo} {n : Name} (h : c.name ≠ n) : (env.consC c).find? n = env.find? n := by
  show Env.find? ⟨_ :: _, _⟩ n = _
  rw [Env.find?_cons, ite_eq_right h]
theorem find_consC_self {env : Env} {c : ConstantInfo} : (env.consC c).find? c.name = some c := Env.find?_cons_self c env

theorem StOk.boolT {env : Env} {n : Name} (h : StOk env 14 0 n) : (match env.find? n with
    | some ci => ci.toConstantVal.levelParams.isEmpty && ci.toConstantVal.type == .const boolName []
    | none => false) = true := by
  obtain ⟨ci, h1, -, h2⟩ := h
  have h3 : ci.toConstantVal.type = .const boolName [] := h2.2
  rw [h1]; simp only [h2.nil rfl, h3, List.isEmpty_nil, beq_self_eq_true, Bool.and_self]

theorem natSup_cons {env : Env} {c : ConstantInfo} (h1 : c.name ≠ natName) (h2 : c.name ≠ natZeroName) (h3 : c.name ≠ natSuccName) : natLitSupported (env.consC c) = natLitSupported env := by
  unfold natLitSupported; rw [find_consC h1, find_consC h2, find_consC h3]

/-- **`natOpGuard`**, read after the operation is stored. -/
theorem NatG.guard {env : Env} {i : Nat} (hi : i < 15) (h : NatG env i) {c : ConstantInfo} (hc : c.name = opN i) : natOpGuard (env.consC c) (opN i) = true := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := opN_ne i hi
  rw [← hc] at n1 n2 n3 n4 n5
  unfold natOpGuard
  rw [natSup_cons n1 n2 n3, h.sup, Bool.true_and, Bool.and_eq_true]
  refine ⟨List.all_eq_true.2 fun n hn => ?_, ?_⟩
  · by_cases e : c.name = n
    · rw [← e, find_consC_self]; rfl
    · rw [find_consC e]
      exact (h.deps n hn).resolve_left fun x => e (hc.trans x.symm)
  · split
    · rename_i hb
      obtain ⟨b1, b2⟩ := (opN_cls i hi).1.1 (by simpa [or_assoc] using hb)
      obtain ⟨t, f⟩ := h.bool b1 b2
      rw [find_consC n4, find_consC n5, Bool.and_eq_true]
      exact ⟨t.boolT, f.boolT⟩
    · rfl

/-- The code of an operation's type. -/
def opC (i : Nat) : Nat := if i = 14 then 3 else if i = 4 ∨ i = 5 then 16 else 15

/-- **`natOpStoredOk`**, read after the operation is stored. -/
theorem natSto_of {env : Env} {i : Nat} (hi : i < 15) {cv : ConstantVal} {value : Expr} {hint : ReducibilityHint} (hc : cv.name = opN i) (h0 : cv.levelParams = []) (hT : cv.type = shE .anonymous (opC i)) (hb : i = 4 ∨ i = 5 → StOk env 1 0 boolName) :
    natOpStoredOk (env.consC (defnC cv value hint)) (opN i) = true := by
  obtain ⟨-, -, -, -, -, n6⟩ := opN_ne i hi
  obtain ⟨-, c2, c3⟩ := opN_cls i hi
  have hf : (env.consC (defnC cv value hint)).find? (opN i) = some (.defnInfo cv value hint) := by
    have := find_consC_self (env := env) (c := defnC cv value hint)
    rwa [show (defnC cv value hint).name = opN i from hc] at this
  have hbf : (env.consC (defnC cv value hint)).find? boolName = env.find? boolName := find_consC fun x => n6 (hc.symm.trans x)
  unfold natOpStoredOk
  rw [hf]
  simp only [h0, List.isEmpty_nil, Bool.true_and]
  unfold natOpTyPinned natOpCod
  rw [hT, hbf]
  unfold opC
  by_cases e : i = 14
  · subst e; rfl
  · rw [ite_eq_right fun x => e (c2.1 x), ite_eq_right e]
    by_cases e' : i = 4 ∨ i = 5
    · rw [ite_eq_left e']
      obtain ⟨ci, h1, -, h2⟩ := hb e'
      have h3 : ci.toConstantVal.type = .sort (.succ .zero) := h2.2
      simp only [shE]
      rw [ite_eq_left (show (_ || _) = true by simpa using c3.2 e')]
      simp only [h1, h2.nil rfl, h3, List.isEmpty_nil, beq_self_eq_true, Bool.and_self]
    · rw [ite_eq_right e']
      simp only [shE]
      rw [ite_eq_right fun x => e' (c3.1 (by simpa using x))]
      simp only [beq_self_eq_true, Bool.true_and]

universe w
section
variable {G : Gx σ C X} {g : State} {s s' : St σ} {V : Type w} [ConLeche.SetTheory V] {Z : W → Prop} {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} {Q0 : Bst G g s} {P : ConLeche.Model.EnvModel V G.env → Prop}
  {L : List (W × Expr)} {a b c d l : W} {F T E Y : Expr} {u : Level}

/-- `pn_op_name`. -/
theorem op_name_wp [Kept NoW R] [Has R CelR] (h : Blt V Z R Q0 P L s') {i : Nat} (hi : i < 15) :
    wp (Nm.l_pn_op_name C (nw i)) (fun w s2 => (∃ j, w = nw j ∧ j < 2 ^ 27 ∧ Q0.fs.atoms.name j = opN i) ∧ Blt V Z R Q0 P L s2) X s' := by
  dsimp only [Nm.l_pn_op_name]
  refine wp_ite (fun e => ?_) fun e => ?_
  · obtain rfl : i = 14 := nw_inj (by omega) (by decide) e
    obtain ⟨j, j1, j2, j3⟩ := h.cell (a := 300647710720) (n := natPredName) (by decide)
    exact wp_ev j2 (wp_pure ⟨⟨j, rfl, j1, j3⟩, h⟩)
  · have : i ≠ 14 := fun x => e (by rw [x]; rfl)
    obtain ⟨j, j1, j2, j3⟩ := h.cell (opN_cell i (by omega))
    exact wp_ev j2 (wp_pure ⟨⟨j, rfl, j1, j3⟩, h⟩)

theorem deps_wp {i : Nat} (hi : i < 15) : wp (Nm.l_pg_deps C (nw i)) (fun w s2 => w = dmW i ∧ s2 = s') X s' := by
  dsimp only [Nm.l_pg_deps]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact wp_pure ⟨rfl, rfl⟩

set_option maxRecDepth 8000 in
/-- **`pg_natop_guard`.** -/
theorem natop_guard_wp [hB : Kept BuW R] [hC : Has R CelR] (hz : ∀ q, BuW q → Z q) (h : Blt V Z R Q0 P L s') {i : Nat} (hi : i < 15) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 110, 97, 116, 111, 112, 95, 103, 117, 97, 114, 100]) [nw i]) (fun r s2 => (r ≠ 0 → NatG G.env i) ∧ Blt V Z R Q0 P L s2) X s' := by
  unfold Fd; rw [Nm.F_pg_natop_guard G.hctx]
  show wp (Nm.l_pg_natop_guard C _) _ _ _
  dsimp only [Nm.l_pg_natop_guard, Nm.s_pg_natop_guard]
  refine wp_retS (callT (pn_nat_sup_wp hz h.dec) fun r1 s1 ⟨a1, h⟩ => wp_ite (fun _ => wp_pure ⟨fun x => absurd rfl x, h⟩) fun r0 => wp_popS ?_)
  have a1 := a1 r0
  refine callT (deps_wp hi) fun w s2 ⟨e1, e2⟩ => ?_
  subst e1; subst e2
  refine wp_popS (wp_seqI (fun vs s2 => (∃ x, vs = [nw 15, dmW i, x, nw i]) ∧ (∀ k : Nat, k < 15 → (dmW i >>> k) &&& 1 ≠ 0 → k ≠ i → (G.env.find? (opN k)).isSome = true) ∧ Blt V Z R Q0 P L s2)
    (Txt.wp_for (fun j vs s2 => vs = [nw j, dmW i, r1, nw i] ∧ (∀ k : Nat, k < j → (dmW i >>> k) &&& 1 ≠ 0 → k ≠ i → (G.env.find? (opN k)).isSome = true) ∧ Blt V Z R Q0 P L s2) 15 (by decide) ?_ ?_ ?_ ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero k), h.dec⟩) ?_)
  · rintro j _ s2 ⟨rfl, -, -⟩; rfl
  · rintro j _ s2 hj ⟨rfl, hk, h⟩
    have ej : (nw j).toNat = j := nw_toNat (by omega)
    nrm
    rw [ej, ite_eq_left (show j < 64 by omega)]
    have nx : nw j + 1 = nw (j + 1) := nw_add j 1
    refine wp_seqI (fun vs s3 => vs = [nw j, dmW i, r1, nw i] ∧ ((dmW i >>> j) &&& 1 ≠ 0 → j ≠ i → (G.env.find? (opN j)).isSome = true) ∧ Blt V Z R Q0 P L s3) ?_ ?_
    · refine wp_ite (fun _ => wp_ite (fun _ => ?_) fun e => wp_pure ⟨rfl, fun _ x => ?_, h.dec⟩) fun e => wp_pure ⟨rfl, fun x => absurd x e, h.dec⟩
      · refine callT (op_name_wp h.dec.dec (by omega)) fun w s3 ⟨⟨c, c1, c2, c3⟩, h⟩ => ?_
        subst c1
        obtain ⟨w, w1, w2, -⟩ := h.row c2
        refine wp_ev w1 (wp_ev w2 (wp_ite (fun _ => wp_pure ⟨fun x => absurd rfl x, h⟩) fun e => wp_pure ⟨rfl, fun _ _ => ?_, h⟩))
        rw [c3] at e
        cases e' : G.env.find? (opN j) with
        | none => rw [e'] at e; exact absurd rfl e
        | some _ => rfl
      · exact absurd (nw_inj (by omega) (by omega) (Classical.byContradiction e)) x
    rintro _ s3 ⟨rfl, hj2, h⟩
    refine wp_pure ⟨by show [nw j + 1, _, _, _] = _; rw [nx], fun k k1 => ?_, h⟩
    by_cases e : k = j
    · subst e; exact hj2
    · exact hk k (by omega)
  · rintro _ s2 ⟨rfl, hk, h⟩; exact ⟨⟨_, rfl⟩, hk, h⟩
  rintro _ s2 ⟨⟨x, rfl⟩, hk, h⟩
  have hdeps : ∀ n ∈ natOpDeps (opN i), n = opN i ∨ (G.env.find? n).isSome = true := fun n hn => by
    obtain ⟨k, k1, k2, rfl⟩ := deps_in i hi n hn
    by_cases e : k = i
    · exact .inl (by rw [e])
    · exact .inr (hk k k1 k2 e)
  have le1 : (4 : W) ≤ nw i ↔ 4 ≤ i := by rw [BitVec.le_def, nw_toNat (by omega)]; rfl
  have le2 : nw i ≤ (13 : W) ↔ i ≤ 13 := by rw [BitVec.le_def, nw_toNat (by omega)]; rfl
  nrm
  refine wp_seqI (fun _ s3 => (4 ≤ i → i ≤ 13 → StOk G.env 14 0 boolTrueName ∧ StOk G.env 14 0 boolFalseName) ∧ Blt V Z R Q0 P L s3) (wp_ite (fun e => wp_pure ⟨fun x1 x2 => ?_, h⟩) fun _ => ?_) fun vs s3 ⟨hb, h⟩ => wp_pure ⟨fun _ => ⟨a1, hdeps, hb⟩, h⟩
  · rw [ite_eq_left (le1.2 x1), ite_eq_left (le2.2 x2)] at e; exact absurd e (by decide)
  obtain ⟨c, i1, i2, e⟩ := h.cell (a := 68719477384) (n := boolTrueName) (by decide)
  refine wp_ev i2 (wp_seqS ?_)
  have q := pn_stored_wp (X := X) (k := 14) (kd := 0) hz h.dec (by decide) (by decide) i1 (by decide)
  rw [e] at q
  refine callT q fun r2 s3 ⟨b1, h⟩ => wp_pure ?_
  show wp _ _ _ _
  nrm
  refine wp_ite (fun _ => wp_pure ⟨fun x => absurd rfl x, h⟩) fun r2 => ?_
  obtain ⟨c, i1, i2, e⟩ := h.cell (a := 68719477392) (n := boolFalseName) (by decide)
  refine wp_ev i2 (wp_seqS ?_)
  have q := pn_stored_wp (X := X) (k := 14) (kd := 0) hz h.dec (by decide) (by decide) i1 (by decide)
  rw [e] at q
  refine callT q fun r3 s4 ⟨b2, h⟩ => wp_pure ?_
  show wp _ _ _ _
  nrm
  exact wp_ite (fun _ => wp_pure ⟨fun x => absurd rfl x, h⟩) fun r3 => wp_pure ⟨fun _ _ => ⟨b1 r2, b2 r3⟩, h⟩

set_option maxRecDepth 8000 in
/-- **`pg_natop_stored`.** -/
theorem natop_stored_wp [hB : Kept BuW R] [hC : Has R CelR] (hz : ∀ q, BuW q → Z q) (h : Blt V Z R Q0 P L s') {i n : Nat} (hi : i < 15) (hn : n < 2 ^ 32) (hT : (a, T) ∈ L) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 110, 97, 116, 111, 112, 95, 115, 116, 111, 114, 101, 100]) [nw i, nw n, a]) (fun r s2 => (r ≠ 0 → n = 0 ∧ T = shE .anonymous (opC i) ∧ (i = 4 ∨ i = 5 → StOk G.env 1 0 boolName)) ∧ Blt V Z R Q0 P L s2) X s' := by
  unfold Fd; rw [Nm.F_pg_natop_stored G.hctx]
  show wp (Nm.l_pg_natop_stored C _ _ _) _ _ _
  dsimp only [Nm.l_pg_natop_stored, Nm.s_pg_natop_stored]
  refine wp_ite (fun e0 => wp_retS ?_) fun _ => wp_pure ⟨fun x => absurd rfl x, h⟩
  have n0 : n = 0 := nw_inj hn (by decide) e0
  have e14 : nw i = 14 ↔ i = 14 := ⟨fun x => nw_inj (by omega) (by decide) x, fun x => by rw [x]; rfl⟩
  have e4 : nw i = 4 ↔ i = 4 := ⟨fun x => nw_inj (by omega) (by decide) x, fun x => by rw [x]; rfl⟩
  have e5 : nw i = 5 ↔ i = 5 := ⟨fun x => nw_inj (by omega) (by decide) x, fun x => by rw [x]; rfl⟩
  refine wp_seqI (fun vs s2 => vs = [if i = 14 then 3 else 15, nw i, nw n, a] ∧ Blt V Z R Q0 P L s2) (wp_ite (fun e => wp_pure ⟨by rw [ite_eq_left (e14.1 e)], h⟩) fun e => wp_pure ⟨by rw [ite_eq_right fun x => e (e14.2 x)], h⟩) ?_
  rintro _ s2 ⟨rfl, h⟩
  nrm
  refine wp_seqI (fun vs s2 => vs = [nw (opC i), nw i, nw n, a] ∧ (i = 4 ∨ i = 5 → StOk G.env 1 0 boolName) ∧ Blt V Z R Q0 P L s2) (wp_ite (fun e => wp_pure ?_) fun e => ?_) ?_
  · have q : ¬ (i = 4 ∨ i = 5) := fun x => by
      rcases x with rfl | rfl <;> exact absurd e (by decide)
    refine ⟨?_, fun x => absurd x q, h⟩
    unfold opC; rw [ite_eq_right q]
    by_cases c : i = 14
    · rw [ite_eq_left c, ite_eq_left c]; rfl
    · rw [ite_eq_right c, ite_eq_right c]; rfl
  · have q : i = 4 ∨ i = 5 := Classical.byContradiction fun x => e (by rw [ite_eq_right fun y => x (.inl (e4.1 y)), ite_eq_right fun y => x (.inr (e5.1 y))]; rfl)
    obtain ⟨c, i1, i2, e⟩ := h.cell (a := 68719478016) (n := boolName) (by decide)
    refine wp_ev i2 ?_
    have p := pn_stored_wp (X := X) (k := 1) (kd := 0) hz h.dec (by decide) (by decide) i1 (by decide)
    rw [e] at p
    refine callT p fun r2 s3 ⟨b1, h⟩ => wp_ite (fun _ => wp_pure ⟨fun x => absurd rfl x, h⟩) fun r2 => wp_pure ⟨?_, fun _ => b1 r2, h⟩
    unfold opC; rw [ite_eq_right (show ¬ i = 14 by omega), ite_eq_left q]; rfl
  rintro _ s2 ⟨rfl, hb, h⟩
  nrm
  have ho : 1 ≤ opC i ∧ opC i ≤ 18 := by unfold opC; split <;> (try split) <;> decide
  subst n0
  have p := pn_shape_wp (X := X) (k := opC i) (p := 0) (n := 0) hz h.dec ho.1 ho.2 (by decide) (by decide) hT
  refine callT p fun r s3 ⟨b1, h⟩ => wp_pure ⟨fun x => ⟨rfl, ?_, hb⟩, h⟩
  rw [(b1 x).2]
  exact shE_p (b1 x).1.symm ho.1 ho.2 _ _
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.natop_guard_wp
#print axioms ConPanqueque.Lift.Front.natop_stored_wp
