import ConPanqueque.Lift.Trial.GtNq

/-!
# Trial: the conditions of the byte operations

`pn_ba_sup` against `byteArraySupported`, `pg_field_ok` against `byteFieldOk`, the towers of projections.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms CtOK' kindOf)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-! ### The stored shapes, as con-leche's tests -/

theorem StOk.sort1 {env : Env} {n : Name} (h : StOk env 1 0 n) : ∃ ci, env.find? n = some ci ∧ ci.toConstantVal.levelParams = [] ∧ ci.toConstantVal.type = .sort (.succ .zero) :=
  let ⟨ci, h1, _, h2⟩ := h; ⟨ci, h1, h2.nil rfl, h2.2⟩

theorem StOk.uint8 {env : Env} (h : StOk env 1 0 uint8Name) : uint8TyOk (env.find? uint8Name) = true := by
  obtain ⟨ci, h1, h2, h3⟩ := h.sort1
  rw [h1]; simp only [uint8TyOk, h2, h3, List.isEmpty_nil, beq_self_eq_true, Bool.and_self]

/-- `byteArraySupported`, from the nine tests. -/
theorem baSup_of {env : Env} (h0 : natLitSupported env = true) (h1 : StOk env 1 0 byteArrayName) (h2 : StOk env 8 0 byteArrayMkName) (h3 : StOk env 5 0 arrayName) (h4 : StOk env 9 0 arrayMkName)
    (h5 : StOk env 1 0 uint8Name) (h6 : StOk env 5 0 listName) (h7 : StOk env 6 0 listNilName) (h8 : StOk env 7 0 listConsName) : byteArraySupported env = true := by
  unfold byteArraySupported
  rw [h0, h5.uint8]
  obtain ⟨c1, a1, a2, a3⟩ := h1.sort1
  obtain ⟨c2, b1, -, b2⟩ := h2
  have b3 := b2.nil rfl; have b4 := b2.2
  obtain ⟨c3, d1, -, d2⟩ := h3; obtain ⟨p3, d3, d4⟩ := d2.one rfl
  obtain ⟨c4, e1, -, e2⟩ := h4; obtain ⟨p4, e3, e4⟩ := e2.one rfl
  obtain ⟨c6, f1, -, f2⟩ := h6; obtain ⟨p6, f3, f4⟩ := f2.one rfl
  obtain ⟨c7, g1, -, g2⟩ := h7; obtain ⟨p7, g3, g4⟩ := g2.one rfl
  obtain ⟨c8, i1, -, i2⟩ := h8; obtain ⟨p8, i3, i4⟩ := i2.one rfl
  rw [a1, b1, d1, e1, f1, g1, i1]
  simp only [shE] at b4 d4 e4 f4 g4 i4
  simp only [byteArrayTyOk, byteArrayMkTyOk, arrayTyOk, arrayMkTyOk, listTyOk, listNilTyOk, listConsTyOk, a2, a3, b3, b4, d3, d4, e3, e4, f3, f4, g3, g4, i3, i4, List.isEmpty_nil, beq_self_eq_true, Bool.and_self, Bool.true_and]

universe w
section
variable {G : Gx σ C X} {g : State} {s s' : St σ} {V : Type w} [ConLeche.SetTheory V] {Z : W → Prop} {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} {Q0 : Bst G g s} {P : ConLeche.Model.EnvModel V G.env → Prop}
  {L : List (W × Expr)} {a b c d l r : W} {F T E Y : Expr} {u : Level}

set_option maxRecDepth 8000 in
/-- One more stored constant of a guard: the result so far is in the list `vs`, `f` puts the new one. -/
theorem sup_step [hB : Kept BuW R] [hC : Has R CelR] (hz : ∀ q, BuW q → Z q) (h : Blt V Z R Q0 P L s') {A : Prop} {n : Name} {k : Nat} (hx : (a, n) ∈ pinCells) (h1 : 1 ≤ k) (h2 : k ≤ 18) (ha : r ≠ 0 → A) {f : W → List W} {vs : List W} (hv : vs = f r)
    {K : List W → PM σ SR} {Q : SR → St σ → Prop} (hK : ∀ r' s2, (r' ≠ 0 → A ∧ StOk G.env k 0 n) → Blt V Z R Q0 P L s2 → wp (K (f r')) Q X s2) :
    wp ((if r = 0 then PM.pure (SR.norm vs) else PM.ev (fun s => ld64 C s.mem a) fun y => (Fd C Nm.prog (nm [112, 110, 95, 115, 116, 111, 114, 101, 100]) [nw k, y, 0]).call (fun w => PM.pure (SR.norm (f w))) PM.throw).seqS K) Q X s' := by
  subst hv
  refine wp_seqS (wp_ite (fun e => wp_pure (hK _ _ (fun x => absurd e x) h)) fun r0 => ?_)
  obtain ⟨c, i1, i2, e⟩ := h.cell hx
  refine wp_ev i2 ?_
  have q := pn_stored_wp (X := X) (k := k) (kd := 0) hz h.dec h1 h2 i1 (by decide)
  rw [e] at q
  exact callT q fun r2 s2 ⟨a2, h⟩ => wp_pure (hK _ _ (fun x => ⟨ha r0, a2 x⟩) h)

set_option maxRecDepth 8000 in
/-- **`pn_ba_sup`** is `byteArraySupported`. -/
theorem pn_ba_sup_wp [hB : Kept BuW R] [hC : Has R CelR] (hz : ∀ q, BuW q → Z q) (h : Blt V Z R Q0 P L s') :
    wp (Fd C Nm.prog (nm [112, 110, 95, 98, 97, 95, 115, 117, 112]) []) (fun r s2 => (r ≠ 0 → byteArraySupported G.env = true) ∧ Blt V Z R Q0 P L s2) X s' := by
  unfold Fd; rw [Nm.F_pn_ba_sup G.hctx]
  show wp (Nm.l_pn_ba_sup C) _ _ _
  dsimp only [Nm.l_pn_ba_sup, Nm.s_pn_ba_sup]
  refine wp_retS (callT (pn_nat_sup_wp hz h.dec) fun r s1 ⟨a0, h⟩ => wp_popS ?_)
  refine sup_step hz h (n := byteArrayName) (k := 1) (by decide) (by decide) (by decide) a0 (f := fun w => [w]) rfl fun r s1 a1 h => ?_
  refine sup_step hz h (n := byteArrayMkName) (k := 8) (by decide) (by decide) (by decide) a1 (f := fun w => [w]) rfl fun r s1 a2 h => ?_
  refine sup_step hz h (n := arrayName) (k := 5) (by decide) (by decide) (by decide) a2 (f := fun w => [w]) rfl fun r s1 a3 h => ?_
  refine sup_step hz h (n := arrayMkName) (k := 9) (by decide) (by decide) (by decide) a3 (f := fun w => [w]) rfl fun r s1 a4 h => ?_
  refine sup_step hz h (n := uint8Name) (k := 1) (by decide) (by decide) (by decide) a4 (f := fun w => [w]) rfl fun r s1 a5 h => ?_
  refine sup_step hz h (n := listName) (k := 5) (by decide) (by decide) (by decide) a5 (f := fun w => [w]) rfl fun r s1 a6 h => ?_
  refine sup_step hz h (n := listNilName) (k := 6) (by decide) (by decide) (by decide) a6 (f := fun w => [w]) rfl fun r s1 a7 h => ?_
  refine sup_step hz h (n := listConsName) (k := 7) (by decide) (by decide) (by decide) a7 (f := fun w => [w]) rfl fun r s1 a8 h => ?_
  refine wp_pure ⟨fun x => ?_, h⟩
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨x0, x1⟩, x2⟩, x3⟩, x4⟩, x5⟩, x6⟩, x7⟩, x8⟩ := a8 x
  exact baSup_of x0 x1 x2 x3 x4 x5 x6 x7 x8

/-! ### The tables of projections -/

/-- **The row of a name with a table of projections.** -/
theorem Blt.tabl (h : Blt V Z R Q0 P L s') {c : Nat} (hc : c < 2 ^ 27) : ∃ w, ld32 C s'.mem (98784247808 + nw c <<< (2 : Nat)) = some w ∧ (∃ k, ld8 C s'.mem (94489280512 + w <<< (7 : Nat)) = some k) ∧
    ∃ fl, ld8 C s'.mem (94489280512 + w <<< (7 : Nat) + 1) = some fl ∧ (fl &&& 16 ≠ 0 → ∃ t, G.env.findTable? (Q0.fs.atoms.name c) = some t ∧
      t.numParams < 2 ^ 32 ∧ ld32 C s'.mem (94489280512 + w <<< (7 : Nat) + 84) = some (nw t.numParams) ∧ t.numFields < 2 ^ 32 ∧ ld32 C s'.mem (94489280512 + w <<< (7 : Nat) + 88) = some (nw t.numFields) ∧
      (∃ q len, ld32 C s'.mem (94489280512 + w <<< (7 : Nat) + 92) = some q ∧ ld32 C s'.mem (91268055040 + q <<< (4 : Nat) + 4) = some len ∧ (len = 0 → t.levelParams = [])) ∧
      ∃ nb off, ld32 C s'.mem (94489280512 + w <<< (7 : Nat) + 96) = some nb ∧ ld32 C s'.mem (94489280512 + w <<< (7 : Nat) + 100) = some off ∧
        (nb ≠ 0 → ∃ bw, ld32 C s'.mem (103079215104 + off <<< (2 : Nat)) = some bw ∧ Blt V Z R Q0 P ((bw, t.bodies.getD 0 default) :: L) s')) := by
  obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h
  obtain ⟨cells, hp0, -⟩ := Q.inv.pre.far
  have hR : RepsN C Q.S s'.mem Q.fs.atoms := hp0.evm.lvl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hct⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := Q.inv.pre.tab
  have ok : CtOK' G.env Q.fs.ct Q.fs.cfg Q.fs.atoms Q.fs.nodes := Q.inv.ct
  obtain ⟨w, w1, q⟩ := hct c hc
  obtain ⟨fl, f1, f2, -⟩ := q.flags
  refine ⟨w, w1, ⟨_, q.kind.1⟩, fl, f1, fun f0 => ?_⟩
  have hn : (Q.fs.ct c).tbl ≠ none := fun x => f0 (f2.2 x)
  have ht := ok.tbl c
  rw [h1.name] at ht
  cases e : (Q.fs.ct c).tbl with
  | none => exact absurd e hn
  | some x =>
  obtain ⟨tc, np, nf, nl⟩ := x
  cases e' : G.env.findTable? (Q0.fs.atoms.name c) with
  | none => rw [e, e'] at ht; exact ht.elim
  | some t =>
  rw [e, e'] at ht
  obtain ⟨-, rfl, rfl, -⟩ := ht
  obtain ⟨-, b1, b2, -, b4, b5, p, p1, p2, -, -⟩ := q.tbl _ _ _ _ e
  have hl := ok.tlps c t (by rw [h1.name]; exact e')
  rw [hl] at p2
  refine ⟨t, rfl, b1, b4, b2, b5, ?_, ?_⟩
  · have hN := hR.2.1 _ _ p2
    have h26 := (Reps_ls0 hR.1).1
    obtain ⟨p3, ⟨-, z⟩ | ⟨-, k, k1, k2, -, -, k5⟩⟩ := hN
    · have e4 : (91268055040 + nw p <<< (4 : Nat) + 4 : W).toNat = 91268055040 + 16 * p + 4 := by
        have : nw p <<< (4 : Nat) = nw (16 * p) := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, nw_toNat (by omega), nw_toNat (by omega), Nat.shiftLeft_eq]; omega
        rw [this, BitVec.toNat_add, BitVec.toNat_add, nw_toNat (by omega)]
        show ((91268055040 + 16 * p) % 2 ^ 64 + 4) % 2 ^ 64 = _
        omega
      have a8 := align8_toNat (91268055040 + nw p <<< (4 : Nat) + 4 : W)
      obtain ⟨v, hv⟩ : ∃ v, ld32 C s'.mem (91268055040 + nw p <<< (4 : Nat) + 4) = some v := ⟨_, by rw [ld32_eq C s'.mem (by omega), ite_eq_left (G.hA _ (by omega) (by omega) (by omega))]⟩
      exact ⟨_, v, p1, hv, fun _ => z⟩
    · refine ⟨_, _, p1, k1.w4, fun x => ?_⟩
      have := nw_inj (b := 0) (by omega) (by decide) x
      rw [k5, List.eq_nil_of_length_eq_zero this]; rfl
  · obtain ⟨off, o1, o2, o3, o4⟩ := q.bod hn
    refine ⟨_, _, o1, o2, fun nb => ?_⟩
    obtain ⟨x, xs, hx⟩ : ∃ x xs, (Q.fs.ct c).bodies = x :: xs := by
      cases e : (Q.fs.ct c).bodies with
      | nil => rw [e] at nb; exact absurd rfl nb
      | cons x xs => exact ⟨x, xs, rfl⟩
    obtain ⟨y1, y3⟩ := o4 0 x (by rw [hx]; rfl)
    obtain ⟨-, z3⟩ := (ok.bodies c t (by rw [h1.name]; exact e')).2 0 x (by rw [hx]; rfl)
    exact ⟨_, y1, g1, sg, Q, hq, h1, hr, mem1 (P := fun p : W × Expr => Q.D p.1 p.2) (z3 ▸ Q.dn y3) h2⟩

/-- **`pg_type_valued`** is `structTypeValued`. -/
theorem type_valued_wp (h : Blt V Z R Q0 P L s') {c : Nat} (hc : c < 2 ^ 27) :
    wp (Nm.l_pg_type_valued C (nw c)) (fun r s2 => (r ≠ 0 → structTypeValued G.env (Q0.fs.atoms.name c) = true) ∧ s2 = s') X s' := by
  obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h
  obtain ⟨cells, hp0, -⟩ := Q.inv.pre.far
  have hR : RepsN C Q.S s'.mem Q.fs.atoms := hp0.evm.lvl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hct⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := Q.inv.pre.tab
  have ok : CtOK' G.env Q.fs.ct Q.fs.cfg Q.fs.atoms Q.fs.nodes := Q.inv.ct
  obtain ⟨w, w1, q⟩ := hct c hc
  have hk := ok.kind c
  dsimp only [Nm.l_pg_type_valued]
  refine wp_ev w1 (wp_ev q.kind.1 (wp_ite (fun _ => wp_pure ⟨fun x => absurd rfl x, rfl⟩) fun k4 => wp_ev w1 ?_))
  have k4 : (Q.fs.ct c).kind = 4 := nw_inj (by have := q.kind.2; omega) (by decide) (Classical.byContradiction k4)
  obtain ⟨-, r1, r2, -⟩ := q.ind k4
  obtain ⟨cv, caps, hf⟩ : ∃ cv caps, G.env.find? (Q.fs.atoms.name c) = some (.indInfo cv caps) := by
    rw [k4] at hk
    cases e : G.env.find? (Q.fs.atoms.name c) with
    | none => rw [e] at hk; exact absurd hk (by decide)
    | some ci => rw [e] at hk; cases ci <;> first | exact ⟨_, _, rfl⟩ | exact absurd hk (by simp only [kindOf]; decide)
  obtain ⟨-, -, -, -, -, g6⟩ := ok.gen c _ hf
  rw [← h1.name]
  cases e : (Q.fs.ct c).res with
  | none => exact wp_ev (r1 e) (wp_ite (fun _ => wp_pure ⟨fun x => absurd rfl x, rfl⟩) fun x => absurd rfl x)
  | some rs =>
  obtain ⟨r3, r4, r5⟩ := r2 rs e
  rw [e] at g6
  refine wp_ev r3 (wp_ite (fun _ => wp_pure ⟨fun x => absurd rfl x, rfl⟩) fun _ => ?_)
  obtain ⟨fl, f1, -, -, f3⟩ := hR.1.lv.flags r5
  refine wp_ev f1 (wp_ite (fun _ => wp_pure ⟨fun x => absurd rfl x, rfl⟩) fun f0 => wp_pure ⟨fun _ => ?_, rfl⟩)
  have f0 : fl &&& 2 = 0 := Classical.byContradiction f0
  rw [f0] at f3
  have nz : ¬ Level.isEquiv (Q.fs.atoms.lvl rs) .zero = true := fun x => by
    unfold bitZ at f3; rw [ite_eq_left x] at f3; exact absurd f3 (by decide)
  unfold structTypeValued
  rw [hf]
  simp only [ConstantInfo.toConstantVal] at g6
  simp only [g6.2]
  cases e' : (Q.fs.atoms.lvl rs).isAlwaysZero with
  | false => rfl
  | true => exact absurd (Level.isEquiv_iff.2 fun φ => Level.isAlwaysZero_iff.1 e' φ) nz

/-- A node read as a constant or as an application. -/
theorem Blt.rdc {N : W} {t : Expr} (h : Blt V Z R Q0 P L s') (hN : (N, t) ∈ L) : ∃ k, ld8 C s'.mem (N <<< (4 : Nat) + 12) = some (nw k) ∧ k ≤ 13 ∧
    (k = 3 → ∃ j l, ld32 C s'.mem (N <<< (4 : Nat)) = some (nw j) ∧ j < 2 ^ 27 ∧ ld32 C s'.mem (N <<< (4 : Nat) + 4) = some l ∧ (l = 0 → t = .const (Q0.fs.atoms.name j) [])) ∧
    (k = 4 → ∃ a F E, t = .app F E ∧ ld32 C s'.mem (N <<< (4 : Nat)) = some a ∧ Blt V Z R Q0 P ((a, F) :: L) s') := by
  obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h
  obtain ⟨cells, hp0, -⟩ := Q.inv.pre.far
  have hR : RepsN C Q.S s'.mem Q.fs.atoms := hp0.evm.lvl
  have h0 := (Reps_ls0 hR.1).2
  obtain ⟨k, a, b, c, r, hk, v⟩ := (h2 _ hN).view
  refine ⟨k, r.tg, hk, fun e => ?_, fun e => ?_⟩
  · cases v with
    | const v1 v2 v3 v4 v5 =>
      subst v1; subst v2
      refine ⟨_, _, r.a, v3, r.b, fun x => ?_⟩
      rw [nw_inj (b := 0) (by omega) (by decide) x, h0, h1.name]
    | lit v1 => omega
    | _ => exact absurd e (by decide)
  · cases v with
    | app v1 v2 v3 v4 => exact ⟨_, _, _, rfl, r.a, g1, sg, Q, hq, h1, hr, mem1 (P := fun p : W × Expr => Q.D p.1 p.2) v3 h2⟩
    | lit v1 => omega
    | _ => exact absurd e (by decide)

/-- What `pg_field_ok` tests a field for: mode 0, a constant; mode 1, a constant applied. -/
def fdP (m : Nat) (n : Name) : Expr → Bool := if m = 0 then (· == .const n []) else appOfConst n

set_option maxRecDepth 8000 in
/-- **`pg_field_ok`** is `byteFieldOk`. -/
theorem field_ok_wp [Kept NoW R] (h : Blt V Z R Q0 P L s') {c np m j : Nat} (hc : c < 2 ^ 27) (hn : np < 2 ^ 32) (hm : m = 0 ∨ m = 1) (hj : j < 2 ^ 27) :
    wp (Nm.l_pg_field_ok C (nw c) (nw np) (nw m) (nw j)) (fun r s2 => (r ≠ 0 → byteFieldOk G.env (Q0.fs.atoms.name c) np (fdP m (Q0.fs.atoms.name j)) = true) ∧ Blt V Z R Q0 P L s2) X s' := by
  have no : ∀ {A : Prop}, ((0 : W) ≠ 0 → A) ∧ Blt V Z R Q0 P L s' := ⟨fun x => absurd rfl x, h⟩
  dsimp only [Nm.l_pg_field_ok, Nm.s_pg_field_ok]
  obtain ⟨w, w1, ⟨k, w2⟩, fl, w3, w4⟩ := h.tabl hc
  refine wp_ev w1 (wp_ev w2 (wp_ite (fun _ => wp_pure no) fun _ => wp_ev w1 (wp_ev w3 (wp_ite (fun _ => wp_pure no) fun f0 => wp_ev w1 ?_))))
  obtain ⟨t, t0, t1, t2, t3, t4, ⟨q, len, q1, q2, q3⟩, nb, off, n1, n2, n3⟩ := w4 f0
  refine wp_ev t4 (wp_ite (fun _ => wp_pure no) fun nf => wp_ev w1 (wp_ev t2 (wp_ite (fun _ => wp_pure no) fun ep => wp_ev w1 (wp_ev q1 (wp_ev q2 (wp_ite (fun l0 => ?_) fun _ => wp_pure no))))))
  refine wp_ev w1 (wp_ev n1 (wp_ite (fun _ => wp_pure no) fun nb0 => ?_))
  obtain ⟨bw, b1, hb⟩ := n3 nb0
  refine wp_ev w1 (wp_ev n2 (wp_ev b1 (wp_retS ?_)))
  have ep : t.numParams = np := nw_inj t1 hn (Classical.byContradiction ep)
  have nf : 0 < t.numFields := Nat.pos_of_ne_zero fun x => nf (by rw [x]; rfl)
  have fin : ∀ {B : Expr → Bool}, B (t.bodies.getD 0 default) = true → structTypeValued G.env (Q0.fs.atoms.name c) = true → byteFieldOk G.env (Q0.fs.atoms.name c) np B = true := fun {B} hB hs => by
    unfold byteFieldOk Env.findProj?
    rw [t0, hs]
    simp only [ite_eq_left nf, ProjTable.entry, ep, q3 l0, hB, List.isEmpty_nil, beq_self_eq_true, Bool.and_self]
  -- the constant under the application
  refine wp_seqI (fun vs s2 => s2 = s' ∧ ∃ x H, vs = [x, nw c, nw np, nw m, nw j] ∧ Blt V Z R Q0 P ((x, H) :: L) s' ∧ (H = .const (Q0.fs.atoms.name j) [] → fdP m (Q0.fs.atoms.name j) (t.bodies.getD 0 default) = true)) (wp_ite (fun e => ?_) fun e => ?_) ?_
  · obtain rfl : m = 0 := nw_inj (by omega) (by decide) e
    exact wp_pure ⟨rfl, bw, _, rfl, hb, fun x => by rw [x]; show (_ == _) = true; exact beq_self_eq_true _⟩
  · obtain rfl : m = 1 := hm.resolve_left fun x => e (by rw [x]; rfl)
    obtain ⟨k, k1, k2, -, k4⟩ := hb.rdc (.head _)
    refine wp_ev k1 (wp_ite (fun _ => wp_pure no) fun e4 => ?_)
    obtain ⟨x, F, E, e1, e2, e3⟩ := k4 (nw_inj (by omega) (by decide) (Classical.byContradiction e4))
    exact wp_ev e2 (wp_pure ⟨rfl, x, F, rfl, e3.sub (mem1 (.head _) fun _ hp => .tail _ (.tail _ hp)), fun y => by rw [e1, y]; show (_ == _) = true; exact beq_self_eq_true _⟩)
  rintro _ s2 ⟨rfl, x, H, rfl, hx, hH⟩
  nrm
  obtain ⟨k, k1, k2, k3, -⟩ := hx.rdc (.head _)
  refine wp_ev k1 (wp_ite (fun _ => wp_pure no) fun e3 => ?_)
  obtain ⟨i, l, i1, i2, i3, i4⟩ := k3 (nw_inj (by omega) (by decide) (Classical.byContradiction e3))
  refine wp_ev i1 (wp_ite (fun _ => wp_pure no) fun e5 => wp_ev i3 (wp_ite (fun l0' => ?_) fun _ => wp_pure no))
  have e5 : i = j := nw_inj (by omega) (by omega) (Classical.byContradiction e5)
  exact callT (type_valued_wp h.dec hc) fun r s3 ⟨r1, r2⟩ => wp_pure ⟨fun r0 => fin (hH (by rw [i4 l0', e5])) (r1 r0), r2 ▸ h.dec⟩

/-- One step of a tower: the structure and the constant come from two cells. -/
theorem tow_step [Kept NoW R] [Has R CelR] (h : Blt V Z R Q0 P L s') {A : Prop} {n n' : Name} {np m : Nat} (hx : (a, n) ∈ pinCells) (hy : (b, n') ∈ pinCells) (hn : np < 2 ^ 32) (hm : m = 0 ∨ m = 1) (ha : r ≠ 0 → A) {f : W → List W} {vs : List W} (hv : vs = f r)
    {K : List W → PM σ SR} {Q : SR → St σ → Prop} (hK : ∀ r' s2, (r' ≠ 0 → A ∧ byteFieldOk G.env n np (fdP m n') = true) → Blt V Z R Q0 P L s2 → wp (K (f r')) Q X s2) :
    wp ((if r = 0 then PM.pure (SR.norm vs) else PM.ev (fun s => ld64 C s.mem a) fun y => PM.ev (fun s => ld64 C s.mem b) fun z => (Nm.l_pg_field_ok C y (nw np) (nw m) z).call (fun w => PM.pure (SR.norm (f w))) PM.throw).seqS K) Q X s' := by
  subst hv
  refine wp_seqS (wp_ite (fun e => wp_pure (hK _ _ (fun x => absurd e x) h)) fun r0 => ?_)
  obtain ⟨c, i1, i2, e⟩ := h.cell hx
  obtain ⟨d, j1, j2, e'⟩ := h.cell hy
  refine wp_ev i2 (wp_ev j2 (callT (field_ok_wp h.dec i1 hn hm j1) fun r2 s2 ⟨a2, h⟩ => wp_pure (hK _ _ (fun x => ⟨ha r0, by rw [← e, ← e']; exact a2 x⟩) h)))

/-- **`pg_byte_tower`** is `byteTowerOk`. -/
theorem byte_tower_wp [Kept NoW R] [Has R CelR] (h : Blt V Z R Q0 P L s') : wp (Nm.l_pg_byte_tower C) (fun r s2 => (r ≠ 0 → byteTowerOk G.env = true) ∧ Blt V Z R Q0 P L s2) X s' := by
  dsimp only [Nm.l_pg_byte_tower, Nm.s_pg_byte_tower]
  obtain ⟨c, i1, i2, e⟩ := h.cell (a := 68719477456) (n := uint8Name) (by decide)
  obtain ⟨d, j1, j2, e'⟩ := h.cell (a := 300647710792) (n := bitVecName) (by decide)
  refine wp_ev i2 (wp_ev j2 (wp_retS (callT (field_ok_wp (np := 0) (m := 1) h.dec i1 (by decide) (.inr rfl) j1) fun r s1 ⟨a0, h⟩ => wp_popS ?_)))
  rw [e, e'] at a0
  refine tow_step h (n := bitVecName) (n' := finName) (np := 1) (m := 1) (by decide) (by decide) (by decide) (.inr rfl) a0 (f := fun w => [w]) rfl fun r s1 a1 h => ?_
  refine tow_step h (n := finName) (n' := natName) (np := 1) (m := 0) (by decide) (by decide) (by decide) (.inl rfl) a1 (f := fun w => [w]) rfl fun r s1 a2 h => ?_
  refine wp_pure ⟨fun x => ?_, h⟩
  obtain ⟨⟨x0, x1⟩, x2⟩ := a2 x
  unfold byteTowerOk
  have x0 : byteFieldOk G.env uint8Name 0 (appOfConst bitVecName) = true := x0
  have x1 : byteFieldOk G.env bitVecName 1 (appOfConst finName) = true := x1
  have x2 : byteFieldOk G.env finName 1 (· == .const natName []) = true := x2
  rw [x0, x1, x2]; rfl

/-- **`pg_char_tower`** is `charTowerOk`. -/
theorem char_tower_wp [Kept NoW R] [Has R CelR] (h : Blt V Z R Q0 P L s') : wp (Nm.l_pg_char_tower C) (fun r s2 => (r ≠ 0 → charTowerOk G.env = true) ∧ Blt V Z R Q0 P L s2) X s' := by
  dsimp only [Nm.l_pg_char_tower, Nm.s_pg_char_tower]
  obtain ⟨c, i1, i2, e⟩ := h.cell (a := 68719477496) (n := charName) (by decide)
  obtain ⟨d, j1, j2, e'⟩ := h.cell (a := 300647710808) (n := uint32Name) (by decide)
  refine wp_ev i2 (wp_ev j2 (wp_retS (callT (field_ok_wp (np := 0) (m := 0) h.dec i1 (by decide) (.inl rfl) j1) fun r s1 ⟨a0, h⟩ => wp_popS ?_)))
  rw [e, e'] at a0
  refine tow_step h (n := uint32Name) (n' := bitVecName) (np := 0) (m := 1) (by decide) (by decide) (by decide) (.inr rfl) a0 (f := fun w => [w]) rfl fun r s1 a1 h => ?_
  refine tow_step h (n := bitVecName) (n' := finName) (np := 1) (m := 1) (by decide) (by decide) (by decide) (.inr rfl) a1 (f := fun w => [w]) rfl fun r s1 a2 h => ?_
  refine tow_step h (n := finName) (n' := natName) (np := 1) (m := 0) (by decide) (by decide) (by decide) (.inl rfl) a2 (f := fun w => [w]) rfl fun r s1 a3 h => ?_
  refine wp_pure ⟨fun x => ?_, h⟩
  obtain ⟨⟨⟨x0, x1⟩, x2⟩, x3⟩ := a3 x
  unfold charTowerOk
  have x0 : byteFieldOk G.env charName 0 (· == .const uint32Name []) = true := x0
  have x1 : byteFieldOk G.env uint32Name 0 (appOfConst bitVecName) = true := x1
  have x2 : byteFieldOk G.env bitVecName 1 (appOfConst finName) = true := x2
  have x3 : byteFieldOk G.env finName 1 (· == .const natName []) = true := x3
  rw [x0, x1, x2, x3]; rfl
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.pn_ba_sup_wp
#print axioms ConPanqueque.Lift.Front.char_tower_wp
