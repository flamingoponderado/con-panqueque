import ConPanqueque.Lift.Trial.GtRe
import ConPanqueque.Lift.Trial.GtBr
import ConPanqueque.Lift.Trial.PkNames

/-!
# Trial: the gates of a definition

`pg_defn_gates` (**`defn_gates_wp`**): the record of a definition at a certified name has the rows of its gate (`GateSem`).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State CtOK' kindOf)

universe w
variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-! ### From the tests to `GateSem` -/

section
variable {V : Type w} [ConLeche.SetTheory V] {M : Name → List Nat → V} {env : Env} {cv : ConstantVal} {v : Expr} {hint : ReducibilityHint} {i n : Nat}

theorem opN_only : ∀ i, i < 15 → opN i ∉ byteOpNames ∧ opN i ≠ stringOfListName ∧ opN i ≠ charOfNatName ∧ opN i ≠ eqName ∧ (i ≤ 5 ∨ i = 14 → opN i ∉ natDivModNames) ∧ (6 ≤ i → i ≤ 13 → opN i ∉ natOpNames) := by
  have h : ∀ i : Fin 15, opN i.1 ∉ byteOpNames ∧ opN i.1 ≠ stringOfListName ∧ opN i.1 ≠ charOfNatName ∧ opN i.1 ≠ eqName ∧ (i.1 ≤ 5 ∨ i.1 = 14 → opN i.1 ∉ natDivModNames) ∧ (6 ≤ i.1 → i.1 ≤ 13 → opN i.1 ∉ natOpNames) := by
    decide +kernel
  exact fun i hi => h ⟨i, hi⟩
theorem byN_only : ∀ i, i < 3 → byN i ∉ natOpNames ∧ byN i ∉ natDivModNames ∧ byN i ≠ stringOfListName ∧ byN i ≠ charOfNatName := by
  have h : ∀ i : Fin 3, byN i.1 ∉ natOpNames ∧ byN i.1 ∉ natDivModNames ∧ byN i.1 ≠ stringOfListName ∧ byN i.1 ≠ charOfNatName := by decide +kernel
  exact fun i hi => h ⟨i, hi⟩

theorem natLit_nat (h : natLitSupported env = true) : (env.find? natName).isSome = true := by
  cases e : env.find? natName with
  | none => unfold natLitSupported at h; rw [e] at h; exact absurd h (by simp [natIndOk])
  | some _ => rfl

theorem gs_nat (hi : i ≤ 5 ∨ i = 14) (hc : cv.name = opN i) (hn : cv.levelParams.length = n) (g : NoG env i n cv.type) (e : EqLs M (eqR v i)) : GateSem M env cv v hint := by
  obtain ⟨n1, n2, n3, -, n4, -⟩ := opN_only i (by omega)
  refine ⟨fun _ => ?_, fun x => absurd (hc ▸ x) n1, fun x => absurd (hc ▸ x) (n4 hi), fun x => absurd (hc.symm.trans x) n2, fun x => absurd (hc.symm.trans x) n3⟩
  rw [hc]
  exact ⟨g.g.guard (by omega) hc, natSto_of (by omega) hc (List.eq_nil_of_length_eq_zero (hn.trans g.nl)) g.ty g.bool, eqR_sem hi e⟩

theorem gs_byte (hi : i < 3) (hc : cv.name = byN i) (hn : cv.levelParams.length = n) (g : ByG env i n cv.type) (e : EqLs M (byR v i)) : GateSem M env cv v hint := by
  obtain ⟨n1, n2, n3, n4⟩ := byN_only i hi
  refine ⟨fun x => absurd (hc ▸ x) n1, fun _ => ?_, fun x => absurd (hc ▸ x) n2, fun x => absurd (hc.symm.trans x) n3, fun x => absurd (hc.symm.trans x) n4⟩
  rw [hc]
  obtain ⟨g1, g2, g3⟩ := g.all (value := v) (hint := hint) hi hc hn
  exact ⟨g1, g2, g3, byR_sem hi e⟩

theorem gs_dm (h6 : 6 ≤ i) (h13 : i ≤ 13) (hv : ∀ d, NM.Sco d v) (hf : v.hasFvar = false) (hc : cv.name = opN i) (hn : cv.levelParams.length = n) (g : NoG env i n cv.type) (he : (env.find? eqName).isSome = true)
    (e : ∀ q ∈ dmR v i, Crt env M q.1 q.2) : GateSem M env cv v hint := by
  obtain ⟨n1, n2, n3, ne, -, n4⟩ := opN_only i (by omega)
  refine ⟨fun x => absurd (hc ▸ x) (n4 h6 h13), fun x => absurd (hc ▸ x) n1, fun _ => ?_, fun x => absurd (hc.symm.trans x) n2, fun x => absurd (hc.symm.trans x) n3⟩
  rw [hc]
  refine ⟨?_, dm_runs hv hf h6 h13 (natLit_nat g.g.sup) e _⟩
  obtain ⟨-, -, -, nt, nf, -⟩ := opN_ne i (by omega)
  have hc' : (defnC cv v hint).name = opN i := hc
  obtain ⟨⟨c1, a1, -, a2⟩, ⟨c2, b1, -, b2⟩⟩ := g.g.bool (by omega) h13
  have a2 := a2.2; have b2 := b2.2
  simp only [shE] at a2 b2
  unfold divModEnvGuard
  rw [g.g.guard (by omega) hc', natSto_of (by omega) hc (List.eq_nil_of_length_eq_zero (hn.trans g.nl)) g.ty g.bool, find_consC (by rw [hc']; exact ne), find_consC (by rw [hc']; exact nt), find_consC (by rw [hc']; exact nf), he, a1, b1]
  simp only [a2, b2, beq_self_eq_true, Bool.and_self]

theorem gs_sl (hv : ∀ d, NM.Sco d v) (hf : v.hasFvar = false) (hc : cv.name = stringOfListName) (hn : cv.levelParams.length = n) (g : OfG env n cv.type) (e : ∀ q ∈ ofR v, Crt env M q.1 q.2) : GateSem M env cv v hint := by
  obtain ⟨⟨g1, g2⟩, ⟨g3, g4⟩, g5, g6⟩ := g
  refine ⟨fun x => absurd (hc ▸ x) (by decide +kernel), fun x => absurd (hc ▸ x) (by decide +kernel), fun x => absurd (hc ▸ x) (by decide +kernel), fun _ => ?_, fun x => absurd (hc.symm.trans x) (by decide +kernel)⟩
  have hf' : (env.consC (defnC cv v hint)).find? stringOfListName = some (.defnInfo cv v hint) := by
    have := find_consC_self (env := env) (c := defnC cv v hint)
    rwa [show (defnC cv v hint).name = stringOfListName from hc] at this
  have hN : (env.find? natName).isSome = true := by
    unfold strCertEnvGuard byteLitSupported at g6
    simp only [Bool.and_eq_true] at g6
    exact natLit_nat (by simp only [g6])
  refine ⟨?_, of_runs hv hf hN e _⟩
  unfold ofListEnvOk
  rw [g1, g2, ite_eq_left rfl, hf', g5, g6]
  simp only [stringOfListOk, g4, List.eq_nil_of_length_eq_zero (hn.trans g3), List.isEmpty_nil, beq_self_eq_true, Bool.and_self]

theorem gs_cn (hv : ∀ d, NM.Sco d v) (hf : v.hasFvar = false) (hc : cv.name = charOfNatName) (hn : cv.levelParams.length = n) (g : CnG env n cv.type) (e : ∀ q ∈ cnR v, Crt env M q.1 q.2) : GateSem M env cv v hint := by
  obtain ⟨⟨g1, g2⟩, ⟨g3, g4⟩, g5⟩ := g
  refine ⟨fun x => absurd (hc ▸ x) (by decide +kernel), fun x => absurd (hc ▸ x) (by decide +kernel), fun x => absurd (hc ▸ x) (by decide +kernel), fun x => absurd (hc.symm.trans x) (by decide +kernel), fun _ => ?_⟩
  have hf' : (env.consC (defnC cv v hint)).find? charOfNatName = some (.defnInfo cv v hint) := by
    have := find_consC_self (env := env) (c := defnC cv v hint)
    rwa [show (defnC cv v hint).name = charOfNatName from hc] at this
  have hN : (env.find? natName).isSome = true := by
    unfold charOfNatEnvGuard at g5
    exact natLit_nat (Bool.and_eq_true_iff.1 g5).1
  refine ⟨?_, cn_runs hv hf hN e _⟩
  unfold ofListEnvOk
  rw [g1, g2, ite_eq_right (by decide), hf', g5]
  simp only [charOfNatOk, g4, List.eq_nil_of_length_eq_zero (hn.trans g3), List.isEmpty_nil, beq_self_eq_true, Bool.and_self]

theorem opNm_eq : ∀ i (h : i < 15), opNm[i]'h = opN i := by
  intro i h
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
end

/-! ### The dispatch -/

/-- **What the tests of the gates say of the environment**, at the names that the literals read. -/
structure DgP (env : Env) (n : Nat) (cv : ConstantVal) : Prop where
  sl : cv.name = stringOfListName → OfG env n cv.type
  cn : cv.name = charOfNatName → CnG env n cv.type
  u8 : cv.name = uint8OfNatName → ByG env 2 n cv.type

theorem DgP.none {env : Env} {n : Nat} {cv : ConstantVal} {i : Nat} (hi : i < 15) (h : cv.name = opN i) : DgP env n cv := by
  obtain ⟨n1, n2, n3, -⟩ := opN_only i hi
  exact ⟨fun x => absurd (h.symm.trans x) n2, fun x => absurd (h.symm.trans x) n3, fun x => absurd (by rw [← h, x]; decide +kernel) n1⟩

/-- The words of the gates of a definition. -/
def DgW (q : W) : Prop := PlW q ∨ VtW q ∨ CuW q

section
variable {G : Gx σ C X} {g : State} {s s' : St σ} {V : Type w} [ConLeche.SetTheory V] {Z : W → Prop} {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} {Q0 : Bst G g s} {P : ConLeche.Model.EnvModel V G.env → Prop}
  {L : List (W × Expr)} {a b c d r : W} {F T E Y : Expr}

theorem Blt.cellK [kN : Kept NoW R] [hC : Has R CelR] (h : Blt V Z R Q0 P L s') {c : Nat} (hc : c < 2 ^ 27) : CellK C s'.mem Q0.fs.atoms c := fun a n ha => by
  obtain ⟨i, i1, i2, i3⟩ := h.cell ha
  exact ⟨nw i, i2, fun e => by rw [nw_inj (by omega) (by omega) e, i3], fun e => by rw [Q0.inv.inj.name _ _ (e.trans i3.symm)]⟩

/-- The number of an operation of the list. -/
theorem opI_of {n : Name} {w : W} (h : OpI n w) (hn : n ∈ opNm) : ∃ i, i < 15 ∧ w = nw i ∧ n = opN i := by
  obtain ⟨i, i1, i2, i3, i4⟩ := h
  have : i < 15 := by
    rcases Nat.lt_or_ge i 15 with x | x
    · exact x
    · exact absurd hn (i4 (by omega))
  exact ⟨i, this, i2, (i3 this).trans (opNm_eq i this)⟩

theorem VtW.cu {q : W} (h : VtW q) : ¬ CuW q := fun x => by
  have e : q.toNat = 68719478872 ∨ q.toNat = 68719478880 := by rcases x with rfl | rfl <;> decide
  unfold VtW at h; omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- **`pg_defn_gates`.** -/
theorem defn_gates_wp (Y : Gy G) {cv : ConstantVal} {c n : Nat} {k : W} {v : Expr} (hint : ReducibilityHint) [hK : Kept DgW R] [hP : Has R PaR] [hC : Has R CelR] (hz : ∀ q, DgW q → Z q) (hv : ∀ d, NM.Sco d v) (hf : v.hasFvar = false)
    (hc : c < 2 ^ 27) (hcn : Q0.fs.atoms.name c = cv.name) (hk0 : k ≠ 0) (hk : ClsN cv.name k) (hn : n < 2 ^ 32) (hl : cv.levelParams.length = n) (h : Blt V Z (And2 R XoT) Q0 P L s') (hb : (b, v) ∈ L) (hT : (d, cv.type) ∈ L) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 100, 101, 102, 110, 95, 103, 97, 116, 101, 115]) [k, nw c, d, b, nw n]) (fun _ s2 => DgP G.env n cv ∧ Blt V Z (And2 R XoT) Q0 (fun m => P m ∧ GateSem m.M G.env cv v hint) L s2) X s' := by
  have kU : Kept CuW R := hK.sub fun _ x => .inr (.inr x)
  have kP : Kept PlW R := hK.sub fun _ x => .inl x
  have kV : Kept VtW R := hK.sub fun _ x => .inr (.inl x)
  have kX : Kept CuW (XoT (G := G)) := XoT.kept fun q x y => by have := ownXO y; rcases x with rfl | rfl <;> revert this <;> decide
  have kC : Kept (fun q => PlW q ∨ VtW q) (CurR (G := G) cv.name v) := CurR.kept (fun h => h.elim (fun h => h.cu (.inl rfl)) fun h => h.cu (.inl rfl)) (fun h => h.elim (fun h => h.cu (.inr rfl)) fun h => h.cu (.inr rfl))
  have kA : Kept (fun q => PlW q ∨ VtW q) R := hK.sub fun _ x => x.elim .inl fun x => .inr (.inl x)
  have jA : Kept (fun q => PlW q ∨ VtW q) (And2 R (CurR (G := G) cv.name v)) := ⟨fun Q Q' l r => ⟨kA.keep Q Q' l r.1, kC.keep Q Q' l r.2⟩⟩
  have jP : Kept PlW (And2 R (CurR (G := G) cv.name v)) := jA.sub fun _ x => .inl x
  have jG : Kept GaW (And2 R (CurR (G := G) cv.name v)) := jA.sub fun _ x => x.elim (fun x => .inl (.inl x)) .inr
  have jB : Kept BuW (And2 R (CurR (G := G) cv.name v)) := jP.sub fun _ x => .inr (.inr (.inr x))
  have kN : Kept NoW (And2 R (CurR (G := G) cv.name v)) := jP.no
  have hC' : Has (And2 R (CurR (G := G) cv.name v)) CelR := ⟨fun Q x => hC.has Q x.1⟩
  have hP' : Has (And2 R (CurR (G := G) cv.name v)) PaR := ⟨fun Q x => hP.has Q x.1⟩
  have zP : ∀ q, PlW q → Z q := fun q x => hz q (.inl x)
  have zG : ∀ q, GaW q → Z q := fun q x => x.elim (fun x => zP q (.inl x)) fun x => hz q (.inr (.inl x))
  have zB : ∀ q, BuW q → Z q := fun q x => zP q (.inr (.inr (.inr x)))
  unfold Fd; rw [Nm.F_pg_defn_gates G.hctx]
  show wp (Nm.l_pg_defn_gates C _ _ _ _ _) _ _ _
  dsimp only [Nm.l_pg_defn_gates, Nm.s_pg_defn_gates]
  obtain ⟨m1, m2, e1, e2, h, c1, c2⟩ := h.cur (fun q x => hz q (.inr (.inr x))) (nw c) b
  refine wp_upd e1 (wp_upd e2 ?_)
  have h : Blt V Z (And2 (And2 R (CurR cv.name v)) XoT) Q0 P L { s' with mem := m2 } := by
    obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h
    exact ⟨g1, sg, Q, hq, h1, ⟨⟨hr.1, c, b, c1, hc, by rw [h1.name]; exact hcn, c2, h2 _ hb⟩, hr.2⟩, h2⟩
  let I (A : Prop) : List W → St σ → Prop := fun vs s2 => vs = [k, nw c, d, b, nw n] ∧ (A → DgP G.env n cv) ∧ Blt V Z (And2 (And2 R (CurR cv.name v)) XoT) Q0 (fun m => P m ∧ (A → GateSem m.M G.env cv v hint)) L s2
  have k5 : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
    rcases hk with ⟨x, -⟩ | ⟨x, -⟩ | ⟨x, -⟩ | ⟨x, -⟩ | ⟨x, -⟩
    · exact absurd x hk0
    · exact .inl x
    · exact .inr (.inl x)
    · exact .inr (.inr (.inl x))
    · exact .inr (.inr (.inr x))
  -- the class of the name
  have cls : ∀ {j : W} {l : List Name}, k = j → (j = 1 ∧ l = natOpNames) ∨ (j = 2 ∧ l = natDivModNames) ∨ (j = 3 ∧ l = byteOpNames) ∨ (j = 4 ∧ l = ofListGateNames) → cv.name ∈ l := fun {j l} e hj => by
    subst e
    rcases hk with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ <;> subst x <;> rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> first | exact absurd h1 (by decide) | (subst h2; exact List.contains_iff_mem.1 y)
  refine wp_retS (wp_seqI (I (k = 1)) (wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, fun y => absurd y q, h.monoP fun _ x => ⟨x, fun y => absurd y q⟩⟩) ?_)
  · have hm := cls q (.inl ⟨rfl, rfl⟩)
    refine callT (opindex_nm G.hA (h.dec.cellK hc)) fun w s2 ⟨st, oi⟩ => wp_popS ?_
    have h := h.dec.still st.1 st.2
    rw [hcn] at oi
    obtain ⟨i, i15, rfl, hi⟩ := opI_of oi (by simp only [natOpNames, opNm, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; rcases hm with x | x | x | x | x | x | x <;> simp [x])
    have hi' : i ≤ 5 ∨ i = 14 := by
      have := (opN_only i i15).2.2.2.2.2
      by_cases x : i ≤ 5 ∨ i = 14
      · exact x
      · exact absurd (hi ▸ hm) (this (by omega) (by omega))
    have hU : Has (And2 R (CurR (G := G) cv.name v)) (CurR (opN i) v) := ⟨fun Q x => hi ▸ x.2⟩
    exact callT (natop_wp Y hi' (fun q x => x.elim (zG q) (zB q)) hv hn h.dec hb hT) fun _ s3 ⟨a1, h⟩ => wp_pure ⟨rfl, fun _ => .none i15 hi, h.monoP fun _ x => ⟨x.1, fun _ => gs_nat hi' hi hl a1 x.2⟩⟩
  rintro _ s2 ⟨rfl, p, h⟩
  nrm
  refine wp_seqI (I (k = 1 ∨ k = 3)) (wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, fun y => p (y.resolve_right q), h.monoP fun _ x => ⟨x.1, fun y => x.2 (y.resolve_right q)⟩⟩) ?_
  · have hm := cls q (.inr (.inr (.inl ⟨rfl, rfl⟩)))
    obtain ⟨v1, v2, v3⟩ := h.cellK hc 68719477512 byteArraySizeName (by decide)
    obtain ⟨w1, w2, w3⟩ := h.cellK hc 68719477520 byteArrayGetAsNatName (by decide)
    rw [hcn] at v3 w3
    simp only [byteOpNames, List.mem_cons, List.not_mem_nil, or_false] at hm
    refine wp_ev v2 (wp_popS (wp_seqI (fun vs s3 => s3 = s2 ∧ ∃ z : W, vs = [z, k, nw c, d, b, nw n] ∧ ((z = 0 ∧ cv.name = byteArraySizeName) ∨ (z = 2 ∧ cv.name ≠ byteArraySizeName)))
      (wp_ite (fun e => wp_pure ⟨rfl, _, rfl, .inl ⟨rfl, v3.1 e⟩⟩) fun e => wp_pure ⟨rfl, _, rfl, .inr ⟨rfl, fun x => e (v3.2 x)⟩⟩) ?_))
    rintro _ s3 ⟨e3, z, rfl, hz1⟩
    subst e3
    nrm
    refine wp_ev w2 (wp_seqI (fun vs s4 => s4 = s3 ∧ ∃ i, i < 3 ∧ vs = [nw i, k, nw c, d, b, nw n] ∧ cv.name = byN i) (wp_ite (fun e => wp_pure ⟨rfl, 1, by decide, rfl, w3.1 e⟩) fun e => wp_pure ⟨rfl, ?_⟩) ?_)
    · rcases hz1 with ⟨rfl, x⟩ | ⟨rfl, x⟩
      · exact ⟨0, by decide, rfl, x⟩
      · exact ⟨2, by decide, rfl, (hm.resolve_left x).resolve_left fun y => e (w3.2 y)⟩
    rintro _ s4 ⟨e4, i, i3, rfl, hi⟩
    subst e4
    nrm
    have hU : Has (And2 R (CurR (G := G) cv.name v)) (CurR (byN i) v) := ⟨fun Q x => hi ▸ x.2⟩
    exact callT (byteop_wp Y i3 (fun q x => x.elim (zG q) (zB q)) hv hn h.dec hb hT) fun _ s3 ⟨a1, h⟩ => wp_pure ⟨rfl, fun _ => ⟨fun x => absurd (hi.symm.trans x) (byN_only i i3).2.2.1, fun x => absurd (hi.symm.trans x) (byN_only i i3).2.2.2, fun x => by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exact absurd (hi.symm.trans x) (by decide +kernel)
      · exact absurd (hi.symm.trans x) (by decide +kernel)
      · exact a1⟩, h.monoP fun _ x => ⟨x.1.1, fun _ => gs_byte i3 hi hl a1 x.2⟩⟩
  rintro _ s3 ⟨rfl, p, h⟩
  nrm
  refine wp_seqI (I ((k = 1 ∨ k = 3) ∨ k = 2)) (wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, fun y => p (y.resolve_right q), h.monoP fun _ x => ⟨x.1, fun y => x.2 (y.resolve_right q)⟩⟩) ?_
  · have hm := cls q (.inr (.inl ⟨rfl, rfl⟩))
    refine callT (opindex_nm G.hA (h.dec.cellK hc)) fun w s2 ⟨st, oi⟩ => wp_popS ?_
    have h := h.dec.still st.1 st.2
    rw [hcn] at oi
    obtain ⟨i, i15, rfl, hi⟩ := opI_of oi (by simp only [natDivModNames, opNm, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; rcases hm with x | x | x | x | x | x | x | x <;> simp [x])
    have hi' : ¬ (i ≤ 5 ∨ i = 14) := fun x => (opN_only i i15).2.2.2.2.1 x (hi ▸ hm)
    have hU : Has (And2 R (CurR (G := G) cv.name v)) (CurR (opN i) v) := ⟨fun Q x => hi ▸ x.2⟩
    exact callT (divmod_wp Y (i := i) (v := v) (by omega) (by omega) zP hn h.dec hT) fun _ s3 ⟨a1, h⟩ => wp_pure ⟨rfl, fun _ => .none i15 hi, h.monoP fun _ x => ⟨x.1.1, fun _ => gs_dm (by omega) (by omega) hv hf hi hl a1.1 a1.2 x.2⟩⟩
  rintro _ s4 ⟨rfl, p, h⟩
  nrm
  refine wp_seqI (I (((k = 1 ∨ k = 3) ∨ k = 2) ∨ k = 4)) (wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, fun y => p (y.resolve_right q), h.monoP fun _ x => ⟨x.1, fun y => x.2 (y.resolve_right q)⟩⟩) ?_
  · have hm := cls q (.inr (.inr (.inr ⟨rfl, rfl⟩)))
    obtain ⟨v1, v2, v3⟩ := h.cellK hc 68719477416 stringOfListName (by decide)
    rw [hcn] at v3
    simp only [ofListGateNames, List.mem_cons, List.not_mem_nil, or_false] at hm
    refine wp_ev v2 ?_
    by_cases e : cv.name = stringOfListName
    · rw [ite_eq_left (v3.2 e)]
      have hU : Has (And2 R (CurR (G := G) cv.name v)) (CurR (if (1 : W) = 1 then stringOfListName else charOfNatName) v) := ⟨fun Q x => by rw [ite_eq_left rfl, ← e]; exact x.2⟩
      refine callT (oflist_wp Y (z := 1) (v := v) (.inr rfl) zP hn h.dec hb hT) fun _ s3 ⟨a1, h⟩ => wp_pure ⟨rfl, fun _ => ⟨fun _ => by rw [ite_eq_left rfl] at a1; exact a1, fun x => absurd (e.symm.trans x) (by decide +kernel), fun x => absurd (e.symm.trans x) (by decide +kernel)⟩, h.monoP fun _ x => ⟨x.1.1, fun _ => ?_⟩⟩
      exact gs_sl hv hf e hl (by rw [ite_eq_left rfl] at a1; exact a1) (by have := x.2; rw [ite_eq_left rfl] at this; exact this)
    · rw [ite_eq_right fun x => e (v3.1 x)]
      have e := hm.resolve_left e
      have hU : Has (And2 R (CurR (G := G) cv.name v)) (CurR (if (0 : W) = 1 then stringOfListName else charOfNatName) v) := ⟨fun Q x => by rw [ite_eq_right (by decide), ← e]; exact x.2⟩
      refine callT (oflist_wp Y (z := 0) (v := v) (.inl rfl) zP hn h.dec hb hT) fun _ s3 ⟨a1, h⟩ => wp_pure ⟨rfl, fun _ => ⟨fun x => absurd (e.symm.trans x) (by decide +kernel), fun _ => by rw [ite_eq_right (by decide)] at a1; exact a1, fun x => absurd (e.symm.trans x) (by decide +kernel)⟩, h.monoP fun _ x => ⟨x.1.1, fun _ => ?_⟩⟩
      exact gs_cn hv hf e hl (by rw [ite_eq_right (by decide)] at a1; exact a1) (by have := x.2; rw [ite_eq_right (by decide)] at this; exact this)
  rintro _ s5 ⟨rfl, p, h⟩
  exact wp_pure ⟨p (by rcases k5 with x | x | x | x <;> simp [x]), (h.re fun _ _ q => ⟨q.1.1, q.2⟩).monoP fun _ x => ⟨x.1, x.2 (by rcases k5 with x | x | x | x <;> simp [x])⟩⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.gs_nat
#print axioms ConPanqueque.Lift.Front.gs_byte
#print axioms ConPanqueque.Lift.Front.gs_dm
#print axioms ConPanqueque.Lift.Front.gs_sl
#print axioms ConPanqueque.Lift.Front.gs_cn
#print axioms ConPanqueque.Lift.Front.defn_gates_wp
