import ConPanqueque.Lift.Trial.GtSh
import ConPanqueque.Lift.Trial.PkAx

/-!
# Trial: stored constants against the pinned shapes

**`Blt.row`**: the row of a constant.  `pn_shape`, `pn_stored`, `pn_has`, and the guard `natLitSupported`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK NR absN Bnd recStart RuleEnt Rec2G Thm2 QP2 ClB kindOf)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-! ### The shapes in the model -/

/-- The number of level parameters of a shape. -/
def shN (k : Nat) : Nat := if k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 9 then 1 else 0

/-- **A constant has the shape.** -/
def ShOk (k : Nat) (cv : ConstantVal) : Prop := cv.levelParams.length = shN k ∧ cv.type = shE (cv.levelParams.headD .anonymous) k

/-- **A stored constant has the shape**; `kd`: its kind, 0 for any. -/
def StOk (env : Env) (k kd : Nat) (n : Name) : Prop := ∃ ci, env.find? n = some ci ∧ (kd ≠ 0 → kindOf (some ci) = kd) ∧ ShOk k ci.toConstantVal

theorem shE_p {k : Nat} (h : shN k = 0) (h1 : 1 ≤ k) (h2 : k ≤ 18) (p q : Name) : shE p k = shE q k := by
  have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd h (by decide)

theorem ShOk.nil {k : Nat} {cv : ConstantVal} (h : ShOk k cv) (h0 : shN k = 0) : cv.levelParams = [] := List.eq_nil_of_length_eq_zero (h.1.trans h0)
theorem ShOk.one {k : Nat} {cv : ConstantVal} (h : ShOk k cv) (h0 : shN k = 1) : ∃ p, cv.levelParams = [p] ∧ cv.type = shE p k := by
  obtain ⟨p, hp⟩ := List.length_eq_one_iff.1 (h.1.trans h0)
  exact ⟨p, hp, by rw [h.2, hp]; rfl⟩

/-- `natLitSupported`, from the three tests. -/
theorem natSup_of {env : Env} (h1 : StOk env 1 4 natName) (h2 : StOk env 2 5 natZeroName) (h3 : StOk env 3 5 natSuccName) : natLitSupported env = true := by
  obtain ⟨c1, a1, a2, a3⟩ := h1; obtain ⟨c2, b1, b2, b3⟩ := h2; obtain ⟨c3, d1, d2, d3⟩ := h3
  have a2 := a2 (by decide); have b2 := b2 (by decide); have d2 := d2 (by decide)
  cases c1 <;> simp only [kindOf] at a2 <;> first | exact absurd a2 (by decide) | skip
  cases c2 <;> simp only [kindOf] at b2 <;> first | exact absurd b2 (by decide) | skip
  cases c3 <;> simp only [kindOf] at d2 <;> first | exact absurd d2 (by decide) | skip
  have a4 := a3.nil rfl; have b4 := b3.nil rfl; have d4 := d3.nil rfl
  have a5 := a3.2; have b5 := b3.2; have d5 := d3.2
  simp only [ConstantInfo.toConstantVal, shE] at a4 b4 d4 a5 b5 d5
  simp only [natLitSupported, natIndOk, natZeroOk, natSuccOk, a1, b1, d1, a4, b4, d4, a5, b5, d5, List.isEmpty_nil, beq_self_eq_true, Bool.and_self]

universe w
section
variable {G : Gx σ C X} {g : State} {s s' : St σ} {V : Type w} [ConLeche.SetTheory V] {Z : W → Prop} {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} {Q0 : Bst G g s} {P : ConLeche.Model.EnvModel V G.env → Prop}
  {L : List (W × Expr)} {a b c d l : W} {F T E Y : Expr} {u : Level}

/-- A model node. -/
theorem Bst.dn (Q : Bst G g s) {n : Nat} (hn : n < Q.nn) : Q.D (Q.I.N n) (absN Q.fs.atoms Q.fs.nodes n) := by
  obtain ⟨cells, hp0, -⟩ := Q.inv.pre.far
  have hB := Q.inv.bB
  exact den_of_rep G.hA hp0.evm.nod Q.inv.pre.wf.nodes (fun n q => ⟨by have := Q.inv.hi n q; omega, Q.inv.hi n q⟩) Q.inv.mono n hn

/-- The table of constants. -/
theorem Bst.view (Q : Bst G g s) : CtView C s.mem Q.fs.atoms Q.fs.nodes Q.I Q.nn G.env Q.S.nm ∧ ∀ q ps, Q.S.nm q ps → NmL C s.mem Q.fs.atoms q ps := by
  obtain ⟨cells, hp0, -⟩ := Q.inv.pre.far
  have hR : RepsN C Q.S s.mem Q.fs.atoms := hp0.evm.lvl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hct⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := Q.inv.pre.tab
  exact ⟨ctView_of hct Q.inv.ct fun p ps q => by have := (hR.2.1 p ps q).1; have := hR.1.n26; omega, hR.2.1⟩

/-- The row index of a name, and the row. -/
def cxW (c : Nat) : W := 98784247808 + nw c <<< (2 : Nat)

/-- **The row of a name.** -/
theorem Blt.row (h : Blt V Z R Q0 P L s') {c : Nat} (hc : c < 2 ^ 27) : ∃ w, ld32 C s'.mem (98784247808 + nw c <<< (2 : Nat)) = some w ∧ ld8 C s'.mem (94489280512 + w <<< (7 : Nat)) = some (nw (kindOf (G.env.find? (Q0.fs.atoms.name c)))) ∧
    ∀ ci, G.env.find? (Q0.fs.atoms.name c) = some ci → ∃ t q, ld32 C s'.mem (94489280512 + w <<< (7 : Nat) + 4) = some t ∧ Blt V Z R Q0 P ((t, ci.toConstantVal.type) :: L) s' ∧
      ld32 C s'.mem (94489280512 + w <<< (7 : Nat) + 16) = some (nw ci.toConstantVal.levelParams.length) ∧ ci.toConstantVal.levelParams.length < 2 ^ 32 ∧ ld32 C s'.mem (94489280512 + w <<< (7 : Nat) + 12) = some q ∧
      (ci.toConstantVal.levelParams ≠ [] → ∃ off p, ld32 C s'.mem (91268055040 + q <<< (4 : Nat)) = some off ∧ ld32 C s'.mem (92341796864 + (off + 0) <<< (2 : Nat)) = some (nw p) ∧ p < 2 ^ 28 ∧
        Q0.fs.atoms.name p = ci.toConstantVal.levelParams.headD .anonymous) := by
  obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h
  obtain ⟨v1, v2⟩ := Q.view
  obtain ⟨w, w1, w2, w3⟩ := v1 c hc
  rw [h1.name] at w2 w3
  refine ⟨w, w1, w2, fun ci hci => ?_⟩
  have r := w3 ci hci
  obtain ⟨q, q1, q2, q3⟩ := r.lps
  obtain ⟨t, t1, t2, t3⟩ := r.ty
  refine ⟨_, _, t2, ⟨g1, sg, Q, hq, h1, hr, mem1 (P := fun p : W × Expr => Q.D p.1 p.2) (t3 ▸ Q.dn t1) h2⟩, r.nlps.1, r.nlps.2, q1, fun hne => ?_⟩
  obtain ⟨-, ⟨-, e⟩ | ⟨-, k, k1, k2, -, k4, k5⟩⟩ := v2 q _ q3
  · exact absurd e hne
  · obtain ⟨x, xs, hx⟩ : ∃ x xs, k.l = x :: xs := by
      cases e : k.l with
      | nil => rw [e] at k5; exact absurd k5 hne
      | cons x xs => exact ⟨x, xs, rfl⟩
    refine ⟨_, x, k1.w0, ?_, k4 x (by rw [hx]; exact .head _), ?_⟩
    · have := (k1.el 0 x (by rw [hx]; rfl)).1
      rw [show nw k.off + 0 = nw (k.off + 0) from (show ∀ x : W, x + 0 = x from fun x => BitVec.add_zero x) _]; exact this
    · rw [k5, hx, ← h1.name]; rfl

theorem kind0 (o : Option ConstantInfo) : nw (kindOf o) = 0 ↔ o = none := by
  cases o with
  | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some c => cases c <;> exact ⟨fun h => absurd h (by simp only [kindOf]; decide), fun h => nomatch h⟩

set_option maxRecDepth 8000 in
/-- `pn_has`. -/
theorem pn_has_wp [hK : Kept NoW R] [Has R CelR] {n : Name} (hx : (a, n) ∈ pinCells) (h : Blt V Z R Q0 P L s') : wp (Fd C Nm.prog (nm [112, 110, 95, 104, 97, 115]) [a]) (fun r s2 => (r ≠ 0 → (G.env.find? n).isSome = true) ∧ Blt V Z R Q0 P L s2) X s' := by
  unfold Fd; rw [Nm.F_pn_has G.hctx]
  show wp (Nm.l_pn_has C a) _ _ _
  dsimp only [Nm.l_pn_has, Nm.s_pn_has]
  obtain ⟨i, i1, i2, rfl⟩ := h.cell hx
  obtain ⟨w, w1, w2, -⟩ := h.row i1
  refine wp_ev i2 (wp_ev w1 (wp_ev w2 (wp_pure ⟨fun q => ?_, h⟩)))
  cases e : G.env.find? (Q0.fs.atoms.name i) with
  | none => rw [e] at q; exact absurd (ite_eq_right fun y => y ((kind0 none).2 rfl)) q
  | some _ => rfl

set_option maxRecDepth 100000 in
/-- `pn_expect`, at every shape. -/
theorem pn_expect_wp [hB : Kept BuW R] [hC : Has R CelR] (hz : ∀ q, BuW q → Z q) (h : Blt V Z R Q0 P L s') {k p : Nat} (h1 : 1 ≤ k) (h2 : k ≤ 18) (hp : p < 2 ^ 28) : ShP (X := X) V Z R Q0 P L s' (nw k) k p := by
  have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact shp1 hz h p
  · exact shp2 hz h p
  · exact shp3 hz h p
  · exact shp4 hz h p
  · exact shp5 hz h p hp
  · exact shp6 hz h p hp
  · exact shp7 hz h p hp
  · exact shp8 hz h p
  · exact shp9 hz h p hp
  · exact shp10 hz h p
  · exact shp11 hz h p
  · exact shp12 hz h p
  · exact shp13 hz h p
  · exact shp14 hz h p
  · exact shp15 hz h p
  · exact shp16 hz h p
  · exact shp17 hz h p
  · exact shp18 hz h p

theorem sh_nlp_wp {k : Nat} (h2 : k ≤ 18) : wp (Nm.l_pn_sh_nlp C (nw k)) (fun w s2 => w = nw (shN k) ∧ s2 = s') X s' := by
  dsimp only [Nm.l_pn_sh_nlp]
  have e : ∀ j, j ≤ 18 → (nw k = nw j ↔ k = j) := fun j hj => ⟨fun x => nw_inj (by omega) (by omega) x, fun x => by rw [x]⟩
  have e5 := e 5 (by decide); have e6 := e 6 (by decide); have e7 := e 7 (by decide); have e9 := e 9 (by decide)
  unfold shN
  refine wp_ite (fun q => ?_) fun q1 => wp_ite (fun q => ?_) fun q2 => wp_ite (fun q => ?_) fun q3 => wp_ite (fun q => ?_) fun q4 => ?_
  · have := e5.1 q; exact wp_pure ⟨by simp [this]; rfl, rfl⟩
  · have := e6.1 q; exact wp_pure ⟨by simp [this]; rfl, rfl⟩
  · have := e7.1 q; exact wp_pure ⟨by simp [this]; rfl, rfl⟩
  · have := e9.1 q; exact wp_pure ⟨by simp [this]; rfl, rfl⟩
  · have q1 := fun x => q1 (e5.2 x); have q2 := fun x => q2 (e6.2 x); have q3 := fun x => q3 (e7.2 x); have q4 := fun x => q4 (e9.2 x)
    exact wp_pure ⟨by rw [ite_eq_right fun x => x.elim q1 fun x => x.elim q2 fun x => x.elim q3 q4]; rfl, rfl⟩

set_option maxRecDepth 8000 in
/-- **`pn_shape`.** -/
theorem pn_shape_wp [hB : Kept BuW R] [hC : Has R CelR] (hz : ∀ q, BuW q → Z q) (h : Blt V Z R Q0 P L s') {k p n : Nat} (h1 : 1 ≤ k) (h2 : k ≤ 18) (hp : p < 2 ^ 28) (hn : n < 2 ^ 32) (hT : (a, T) ∈ L) :
    wp (Fd C Nm.prog (nm [112, 110, 95, 115, 104, 97, 112, 101]) [nw k, nw n, nw p, a]) (fun r s2 => (r ≠ 0 → n = shN k ∧ T = shE (Q0.fs.atoms.name p) k) ∧ Blt V Z R Q0 P L s2) X s' := by
  unfold Fd; rw [Nm.F_pn_shape G.hctx]
  show wp (Nm.l_pn_shape C _ _ _ _) _ _ _
  dsimp only [Nm.l_pn_shape, Nm.s_pn_shape]
  refine wp_retS (callT (sh_nlp_wp h2) fun w s2 ⟨e, e2⟩ => ?_)
  subst e; subst e2
  refine wp_ite (fun _ => wp_pure ⟨fun x => absurd rfl x, h.dec⟩) fun e => wp_popS ?_
  have e : n = shN k := nw_inj hn (by unfold shN; split <;> decide) (Classical.byContradiction e)
  refine callT (pn_expect_wp (X := X) hz h.dec.dec h1 h2 hp) fun w s3 h3 => wp_pure ⟨fun r => ⟨e, ?_⟩, h3.sub fun _ hp => .tail _ hp⟩
  have ew : w = a := Classical.byContradiction fun x => r (ite_eq_right x)
  subst ew
  obtain ⟨_, _, Q, -, -, -, q⟩ := h3
  exact Bst.D.uniq (q (w, _) (.head _)) (q (w, T) (.tail _ hT))

set_option maxRecDepth 8000 in
/-- **`pn_stored`.** -/
theorem pn_stored_wp [hB : Kept BuW R] [hC : Has R CelR] (hz : ∀ q, BuW q → Z q) (h : Blt V Z R Q0 P L s') {k c kd : Nat} (h1 : 1 ≤ k) (h2 : k ≤ 18) (hc : c < 2 ^ 27) (hkd : kd < 8) :
    wp (Fd C Nm.prog (nm [112, 110, 95, 115, 116, 111, 114, 101, 100]) [nw k, nw c, nw kd]) (fun r s2 => (r ≠ 0 → StOk G.env k kd (Q0.fs.atoms.name c)) ∧ Blt V Z R Q0 P L s2) X s' := by
  unfold Fd; rw [Nm.F_pn_stored G.hctx]
  show wp (Nm.l_pn_stored C _ _ _) _ _ _
  dsimp only [Nm.l_pn_stored, Nm.s_pn_stored]
  obtain ⟨w, w1, w2, w3⟩ := h.row hc
  refine wp_ev w1 (wp_ev w2 (wp_ite (fun _ => wp_pure ⟨fun x => absurd rfl x, h⟩) fun e0 => wp_retS ?_))
  obtain ⟨ci, hci⟩ : ∃ ci, G.env.find? (Q0.fs.atoms.name c) = some ci := by
    cases e : G.env.find? (Q0.fs.atoms.name c) with
    | none => rw [e] at e0; exact absurd rfl e0
    | some ci => exact ⟨ci, rfl⟩
  obtain ⟨t, q, t1, t2, t3, t4, t5, t6⟩ := w3 ci hci
  rw [hci] at w2 e0 ⊢
  generalize hK : kindOf (some ci) = K at *
  have hK8 : K < 8 := hK ▸ kindOf_lt _
  refine wp_seqI (fun vs s2 => vs = [nw K, nw k, nw c, nw kd] ∧ s2 = s' ∧ (kd ≠ 0 → K = kd)) ?_ ?_
  · refine wp_ite (fun e => wp_pure ⟨rfl, rfl, fun x => absurd (nw_inj (b := 0) (by omega) (by decide) e) x⟩) fun _ => wp_ite (fun _ => wp_pure ⟨fun x => absurd rfl x, h⟩) fun e => wp_pure ⟨rfl, rfl, fun _ => ?_⟩
    exact nw_inj (by omega) (by omega) (Classical.byContradiction e)
  rintro _ s2 ⟨rfl, rfl, hkk⟩
  refine wp_ev w1 (wp_ev t3 (wp_popS ?_))
  refine wp_seqI (fun vs s3 => s3 = s2 ∧ ∃ p, p < 2 ^ 28 ∧ vs = [nw p, nw K, nw k, nw c, nw kd] ∧ (ci.toConstantVal.levelParams ≠ [] → Q0.fs.atoms.name p = ci.toConstantVal.levelParams.headD .anonymous)) ?_ ?_
  · refine wp_ite (fun e => wp_pure ⟨rfl, 0, by decide, rfl, fun x => ?_⟩) fun e => ?_
    · exact absurd (List.eq_nil_of_length_eq_zero (nw_inj (b := 0) t4 (by decide) e)) x
    · have ne : ci.toConstantVal.levelParams ≠ [] := fun x => e (by rw [x]; rfl)
      obtain ⟨off, p, p1, p2, p3, p4⟩ := t6 ne
      exact wp_ev w1 (wp_ev t5 (wp_ev p1 (wp_ev p2 (wp_pure ⟨rfl, p, p3, rfl, fun _ => p4⟩))))
  rintro _ s3 ⟨rfl, p, p1, rfl, p2⟩
  refine wp_ev w1 (wp_ev t3 (wp_ev w1 (wp_ev t1 ?_)))
  refine callT (pn_shape_wp hz t2.dec h1 h2 p1 t4 (.head _)) fun r s4 ⟨r1, r2⟩ => wp_pure ⟨fun r0 => ?_, r2.sub fun _ hp => .tail _ hp⟩
  obtain ⟨g1, g2⟩ := r1 r0
  refine ⟨ci, hci, fun x => hK.trans (hkk x), g1, ?_⟩
  rw [g2]
  by_cases ne : ci.toConstantVal.levelParams = []
  · exact shE_p (by rw [← g1, ne]; rfl) h1 h2 _ _
  · rw [p2 ne]

set_option maxRecDepth 8000 in
/-- **`pn_nat_sup`** is `natLitSupported`. -/
theorem pn_nat_sup_wp [hB : Kept BuW R] [hC : Has R CelR] (hz : ∀ q, BuW q → Z q) (h : Blt V Z R Q0 P L s') :
    wp (Fd C Nm.prog (nm [112, 110, 95, 110, 97, 116, 95, 115, 117, 112]) []) (fun r s2 => (r ≠ 0 → natLitSupported G.env = true) ∧ Blt V Z R Q0 P L s2) X s' := by
  unfold Fd; rw [Nm.F_pn_nat_sup G.hctx]
  show wp (Nm.l_pn_nat_sup C) _ _ _
  dsimp only [Nm.l_pn_nat_sup, Nm.s_pn_nat_sup]
  obtain ⟨i, i1, i2, e⟩ := h.cell (a := 68719477248) (n := natName) (by decide)
  refine wp_ev i2 (wp_retS ?_)
  have q := pn_stored_wp (X := X) (k := 1) (kd := 4) hz h.dec (by decide) (by decide) i1 (by decide)
  rw [e] at q
  refine callT q fun r1 s1 ⟨a1, h⟩ => wp_popS ?_
  refine wp_seqI (fun vs s2 => ∃ r, vs = [r] ∧ (r ≠ 0 → StOk G.env 1 4 natName ∧ StOk G.env 2 5 natZeroName) ∧ Blt V Z R Q0 P L s2) (wp_ite (fun e => wp_pure ⟨_, rfl, fun x => absurd e x, h⟩) fun r0 => ?_) ?_
  · obtain ⟨i, i1, i2, e⟩ := h.cell (a := 68719477256) (n := natZeroName) (by decide)
    refine wp_ev i2 ?_
    have q := pn_stored_wp (X := X) (k := 2) (kd := 5) hz h.dec (by decide) (by decide) i1 (by decide)
    rw [e] at q
    exact callT q fun r2 s2 ⟨a2, h⟩ => wp_pure ⟨_, rfl, fun x => ⟨a1 r0, a2 x⟩, h⟩
  rintro _ s2 ⟨r2, rfl, a2, h⟩
  refine wp_seqI (fun vs s2 => ∃ r, vs = [r] ∧ (r ≠ 0 → natLitSupported G.env = true) ∧ Blt V Z R Q0 P L s2) (wp_ite (fun e => wp_pure ⟨_, rfl, fun x => absurd e x, h⟩) fun r0 => ?_) ?_
  · obtain ⟨i, i1, i2, e⟩ := h.cell (a := 68719477264) (n := natSuccName) (by decide)
    refine wp_ev i2 ?_
    have q := pn_stored_wp (X := X) (k := 3) (kd := 5) hz h.dec (by decide) (by decide) i1 (by decide)
    rw [e] at q
    exact callT q fun r3 s2 ⟨a3, h⟩ => wp_pure ⟨_, rfl, fun x => natSup_of (a2 r0).1 (a2 r0).2 (a3 x), h⟩
  rintro _ s3 ⟨r3, rfl, a3, h⟩
  exact wp_pure ⟨a3, h⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.pn_nat_sup_wp
