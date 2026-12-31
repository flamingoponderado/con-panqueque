import ConPanqueque.Lift.Trial.GtSg
import ConPanqueque.Lift.Trial.ProjLitWp

/-!
# Trial: the gates of the strings

`pg_string` (**`string_wp`**), the check after `String`, and `pg_oflist` (**`oflist_wp`**), the gate of `String.ofList` and of `Char.ofNat`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State CtOK' kindOf)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-! ### The guards, in the model -/

theorem byteLit_of {env : Env} (h : byteArraySupported env = true) (h' : StOk env 10 0 uint8OfNatName) : byteLitSupported env = true := by
  obtain ⟨ci, a1, -, a2⟩ := h'
  have a3 := a2.nil rfl; have a4 := a2.2
  simp only [shE] at a4
  unfold byteArraySupported at h
  unfold byteLitSupported
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, ?_⟩, h7⟩, h8⟩, h9⟩
  rw [a1]; simp only [uint8OfNatTyOk, a3, a4, List.isEmpty_nil, beq_self_eq_true, Bool.and_self]

theorem charTy_of {env : Env} (h : StOk env 1 0 charName) : charTyOk (env.find? charName) = true := by
  obtain ⟨ci, h1, h2, h3⟩ := h.sort1
  rw [h1]; simp only [charTyOk, h2, h3, List.isEmpty_nil, beq_self_eq_true, Bool.and_self]

theorem utf8Ty_of {env : Env} (h : StOk env 11 0 byteArrayIsValidUTF8Name) : isValidUTF8TyOk (env.find? byteArrayIsValidUTF8Name) = true := by
  obtain ⟨ci, a1, -, a2⟩ := h
  have a3 := a2.nil rfl; have a4 := a2.2
  simp only [shE] at a4
  rw [a1]; simp only [isValidUTF8TyOk, a3, a4, List.isEmpty_nil, beq_self_eq_true, Bool.and_self]

/-- What the gate of `String.ofList` has tested. -/
def OfG (env : Env) (n : Nat) (T : Expr) : Prop := (charTyOk (env.find? charName) = true ∧ charTowerOk env = true) ∧ (n = 0 ∧ T = .forallE listCharTy (.const stringName [])) ∧ strTableOk env = true ∧ strCertEnvGuard env = true
/-- What the gate of `Char.ofNat` has tested. -/
def CnG (env : Env) (n : Nat) (T : Expr) : Prop := (charTyOk (env.find? charName) = true ∧ charTowerOk env = true) ∧ (n = 0 ∧ T = .forallE (.const natName []) (.const charName [])) ∧ charOfNatEnvGuard env = true

universe w
section
variable {G : Gx σ C X} {g : State} {s s' : St σ} {V : Type w} [ConLeche.SetTheory V] {Z : W → Prop} {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} {Q0 : Bst G g s} {P : ConLeche.Model.EnvModel V G.env → Prop}
  {L : List (W × Expr)} {a b c d r : W} {F T E Y : Expr}

set_option maxRecDepth 8000 in
/-- **`pn_bytelit_sup`** is `byteLitSupported`. -/
theorem pn_bytelit_sup_wp [hB : Kept BuW R] [hC : Has R CelR] (hz : ∀ q, BuW q → Z q) (h : Blt V Z R Q0 P L s') :
    wp (Fd C Nm.prog (nm [112, 110, 95, 98, 121, 116, 101, 108, 105, 116, 95, 115, 117, 112]) []) (fun r s2 => (r ≠ 0 → byteLitSupported G.env = true) ∧ Blt V Z R Q0 P L s2) X s' := by
  unfold Fd; rw [Nm.F_pn_bytelit_sup G.hctx]
  show wp (Nm.l_pn_bytelit_sup C) _ _ _
  dsimp only [Nm.l_pn_bytelit_sup, Nm.s_pn_bytelit_sup]
  refine wp_retS (callT (pn_ba_sup_wp hz h.dec) fun r s1 ⟨a0, h⟩ => wp_popS ?_)
  refine sup_step hz h (n := uint8OfNatName) (k := 10) (by decide) (by decide) (by decide) a0 (f := fun w => [w]) rfl fun r s1 a1 h => ?_
  exact wp_pure ⟨fun x => byteLit_of (a1 x).1 (a1 x).2, h⟩

/-- **`pn_str_table`** is `strTableOk`, and changes nothing. -/
theorem str_table_st [hN : Kept NoW R] [hC : Has R CelR] (h : Blt V Z R Q0 P L s') : wp (Nm.l_pn_str_table C) (fun r s2 => (r ≠ 0 → strTableOk G.env = true) ∧ s2.mem = s'.mem ∧ s2.ffi = s'.ffi) X s' := by
  obtain ⟨c, i1, i2, e⟩ := h.cell (a := 68719477400) (n := stringName) (by decide)
  obtain ⟨d, j1, j2, e'⟩ := h.cell (a := 68719477408) (n := stringOfByteArrayName) (by decide)
  obtain ⟨w, w1, w2, -⟩ := h.row i1
  dsimp only [Nm.l_pn_str_table, Nm.s_pn_str_table]
  refine wp_ev i2 (wp_ev w1 (wp_ev w2 (wp_ite (fun _ => wp_pure ⟨fun x => absurd rfl x, rfl, rfl⟩) fun k0 => wp_retS ?_)))
  have key : ∃ e : NM.L2.CEnt, CtRow C s'.mem c e ∧ (tblIs e d 2 = true → strTableOk G.env = true) := by
    obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h
    obtain ⟨cells, hp0, -⟩ := Q.inv.pre.far
    have hR : RepsN C Q.S s'.mem Q.fs.atoms := hp0.evm.lvl
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hct⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := Q.inv.pre.tab
    have row : CtRow C s'.mem c (Q.fs.ct c) := by
      obtain ⟨w, w1, q⟩ := hct c i1
      obtain ⟨fl, f1, f2, -⟩ := q.flags
      refine ⟨w, w1, q.kind.1, q.kind.2, q.arity.1, q.arity.2, ⟨fl, f1, f2⟩, fun tc np nf nl e => ?_⟩
      obtain ⟨t1, t2, t3, t4, t5, t6, p, t7, t8, rfl, -⟩ := q.tbl tc np nf nl e
      obtain ⟨_, -, l2, l3, -⟩ := NmL.len (hR.2.1 p _ t8) hR.1
      exact ⟨t1, t2, t3, by omega, t4, t5, t6, nw p, t7, l2⟩
    have ok : CtOK' G.env Q.fs.ct Q.fs.cfg Q.fs.atoms Q.fs.nodes := Q.inv.ct
    refine ⟨_, row, fun x => ?_⟩
    have x := of_decide_eq_true x
    have ht := ok.tbl c
    rw [x, h1.name, e] at ht
    cases e4 : G.env.findTable? stringName with
    | none => rw [e4] at ht; exact ht.elim
    | some t =>
      rw [e4] at ht
      obtain ⟨t1, t2, t3, t4⟩ := ht
      rw [e'] at t1
      unfold strTableOk Env.findProj?
      rw [e4]
      simp only [← t3]
      rw [ite_eq_left (by decide)]
      simp only [ProjTable.entry, ← t1, ← t2, ← t3, List.eq_nil_of_length_eq_zero t4.symm, List.isEmpty_nil, beq_self_eq_true, Bool.and_self]
  obtain ⟨en, r1, r2⟩ := key
  rw [str_tblB]
  refine wp_call ((tblB_wp (n := 2) (X := X) (s := s'.dec) (c := c) (t := d) (e := en) ⟨i2, i1⟩ ⟨j2, j1⟩ r1 (by decide)).imp ?_ fun _ _ _ x => wp_throw x)
  rintro x _ ⟨rfl, y⟩
  exact wp_pure ⟨fun x0 => r2 ((Bool.not_eq_false _).mp fun q => x0 (y.2 q)), rfl, rfl⟩

/-- **`pn_str_table`**, in a gate. -/
theorem str_table_wp [hN : Kept NoW R] [hC : Has R CelR] (h : Blt V Z R Q0 P L s') : wp (Nm.l_pn_str_table C) (fun r s2 => (r ≠ 0 → strTableOk G.env = true) ∧ Blt V Z R Q0 P L s2) X s' :=
  (str_table_st h).imp (fun _ _ q => ⟨q.1, h.still q.2.1 q.2.2⟩) fun _ _ _ q => q

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- **`pg_str_env`** is `strCertEnvGuard`. -/
theorem str_env_wp [hB : Kept BuW R] [hC : Has R CelR] (hz : ∀ q, BuW q → Z q) (h : Blt V Z R Q0 P L s') :
    wp (Fd C Nm.prog (nm [112, 103, 95, 115, 116, 114, 95, 101, 110, 118]) []) (fun r s2 => (r ≠ 0 → strCertEnvGuard G.env = true) ∧ Blt V Z R Q0 P L s2) X s' := by
  have kN : Kept NoW R := hB.no
  unfold Fd; rw [Nm.F_pg_str_env G.hctx]
  show wp (Nm.l_pg_str_env C) _ _ _
  dsimp only [Nm.l_pg_str_env, Nm.s_pg_str_env]
  refine wp_retS (callT (pn_bytelit_sup_wp hz h.dec) fun r s1 ⟨a0, h⟩ => wp_popS ?_)
  refine wp_seqS (has_step h (n := natAddName) (by decide) a0 (f := fun w => [w]) rfl fun r s1 a1 h => ?_)
  refine wp_seqS (has_step h (n := natDivName) (by decide) a1 (f := fun w => [w]) rfl fun r s1 a2 h => ?_)
  refine wp_seqS (has_step h (n := natModName) (by decide) a2 (f := fun w => [w]) rfl fun r s1 a3 h => ?_)
  refine wp_seqS (has_step h (n := natBleName) (by decide) a3 (f := fun w => [w]) rfl fun r s1 a4 h => ?_)
  refine wp_seqS (has_step h (n := eqName) (by decide) a4 (f := fun w => [w]) rfl fun r s1 a5 h => ?_)
  refine wp_seqS (has_step h (n := boolName) (by decide) a5 (f := fun w => [w]) rfl fun r s1 a6 h => ?_)
  refine wp_seqS (has_step h (n := boolTrueName) (by decide) a6 (f := fun w => [w]) rfl fun r s1 a7 h => ?_)
  show wp _ _ _ _
  nrm
  refine wp_ite (fun _ => wp_pure ⟨fun x => absurd rfl x, h⟩) fun r0 => ?_
  obtain ⟨⟨⟨⟨⟨⟨⟨b0, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩, b7⟩ := a7 r0
  obtain ⟨c, i1, i2, e⟩ := h.cell (a := 300647710776) (n := listUtf8EncodeName) (by decide)
  obtain ⟨w, w1, w2, w3⟩ := h.row i1
  rw [e] at w2 w3
  refine wp_ev i2 (wp_ev w1 (wp_ev w2 (wp_ite (fun _ => wp_pure ⟨fun x => absurd rfl x, h⟩) fun k2 => ?_)))
  have k2 : nw (kindOf (G.env.find? listUtf8EncodeName)) = 2 := Classical.byContradiction k2
  obtain ⟨cv, v, hi, hf⟩ : ∃ cv v hi, G.env.find? listUtf8EncodeName = some (.defnInfo cv v hi) := by
    cases e : G.env.find? listUtf8EncodeName with
    | none => rw [e] at k2; exact absurd k2 (by decide)
    | some ci => rw [e] at k2; cases ci <;> first | exact ⟨_, _, _, rfl⟩ | exact absurd k2 (by simp only [kindOf]; decide)
  obtain ⟨t, q, -, -, w5, w6, -, -⟩ := w3 _ hf
  refine wp_ev w1 (wp_ev w5 (wp_ite (fun l0 => ?_) fun _ => wp_pure ⟨fun x => absurd rfl x, h⟩))
  have l0 := List.eq_nil_of_length_eq_zero (nw_inj w6 (by decide) l0)
  simp only [ConstantInfo.toConstantVal] at l0
  obtain ⟨c, i1, i2, e⟩ := h.cell (a := 300647710784) (n := byteArrayIsValidUTF8Name) (by decide)
  refine wp_ev i2 (wp_popS ?_)
  have q := pn_stored_wp (X := X) (k := 11) (kd := 0) hz h.dec (by decide) (by decide) i1 (by decide)
  rw [e] at q
  refine callT q fun r2 s2 ⟨a8, h⟩ => wp_pure ⟨fun x => ?_, h⟩
  unfold strCertEnvGuard
  rw [b0, hf, utf8Ty_of (a8 x)]
  simp only [List.all_cons, List.all_nil, b1, b2, b3, b4, b5, b6, b7, l0, List.isEmpty_nil, Bool.and_self]

/-! ### The operation at hand -/

/-- The words of the operation at hand. -/
def CuW (q : W) : Prop := q = 68719478872 ∨ q = 68719478880

theorem CuW.gt {q : W} (h : CuW q) : GtW q := by
  refine .inl ?_
  unfold RkW
  have : q.toNat = 68719478872 ∨ q.toNat = 68719478880 := by rcases h with rfl | rfl <;> decide
  omega

/-- The two cells, written. -/
theorem Blt.cur [hK : Kept CuW R] (hz : ∀ q, CuW q → Z q) (h : Blt V Z R Q0 P L s') (c x : W) :
    ∃ m1 m2, st64 C s'.mem 68719478872 c = some m1 ∧ st64 C m1 68719478880 x = some m2 ∧ Blt V Z R Q0 P L { s' with mem := m2 } ∧ ld64 C m2 68719478872 = some c ∧ ld64 C m2 68719478880 = some x := by
  have d1 : C.dom 68719478872 = true := G.hA _ (by decide) (by decide) (by decide)
  have d2 : C.dom 68719478880 = true := G.hA _ (by decide) (by decide) (by decide)
  refine ⟨_, _, st64_dom d1, st64_dom d2, h.scr hz (.refl _) (fun q hq => ?_) fun _ => CuW.gt, ?_, ?_⟩
  · exact (upd1_ne _ _ fun x => hq (.inr x)).trans (upd1_ne _ _ fun x => hq (.inl x))
  · rw [ld64_dom d1, upd1_ne _ _ (by decide), upd1_self]
  · rw [ld64_dom d2, upd1_self]

/-! ### The gates -/

theorem PlW.cu {q : W} (h : PlW q) : ¬ CuW q := fun x => by
  have e : q.toNat = 68719478872 ∨ q.toNat = 68719478880 := by rcases x with rfl | rfl <;> decide
  rcases h with (h | h | h) | h | h | h
  · have h1 : q.toNat = 68719478888 ∨ q.toNat < 68719476736 ∨ (68719483072 ≤ q.toNat ∧ q.toNat < 68719483136) ∨ (179048546304 ≤ q.toNat ∧ q.toNat < 181196029952) ∨ (68719483712 ≤ q.toNat ∧ q.toNat < 68719483776) ∨ (226427404288 ≤ q.toNat ∧ q.toNat < 226561622016) ∨
      q.toNat = 68719483224 ∨ q.toNat = 68719476792 ∨ q.toNat = 68719476800 ∨ q.toNat = 68719476808 ∨ q.toNat = 68719478160 ∨ (120259084288 ≤ q.toNat ∧ q.toNat < 120393302016) := by
      rcases h with (h | (h | h) | h) | h
      · have := h.num; omega
      · have := rwOwn_num h; omega
      · have := pnOwn_num h; omega
      · omega
      · subst h; exact .inl rfl
    omega
  · rcases h with h | h | h
    · subst h; revert e; decide
    · subst h; revert e; decide
    · have := ownXO h; omega
  · unfold DmW at h; omega
  · unfold StaW at h; omega
  · unfold GtPW at h; omega
  · unfold BuW at h; omega
theorem NcR.kP : Kept PlW (NcR (G := G)) := NcR.kept fun h => h.cu (.inl rfl)
theorem CurR.kP {n : Name} {v : Expr} : Kept PlW (CurR (G := G) n v) := CurR.kept (fun h => h.cu (.inl rfl)) fun h => h.cu (.inr rfl)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- **`pg_string`**. -/
theorem string_wp (Y : Gy G) [hK : Kept PlW R] [hP : Has R PaR] [Has R CelR] [hU : Kept CuW R] (hz : ∀ q, PlW q ∨ CuW q → Z q) (h : Blt V Z (And2 R XoT) Q0 P L s') :
    wp (Fd C Nm.prog (nm [112, 103, 95, 115, 116, 114, 105, 110, 103]) []) (fun _ s2 => strCertEnvGuard G.env = true ∧ Blt V Z (And2 R XoT) Q0 (fun m => P m ∧ ∀ q ∈ stR, Crt G.env m.M q.1 q.2) L s2) X s' := by
  have hB : Kept BuW R := hK.sub fun _ x => .inr (.inr (.inr x))
  have hS : Kept StaW R := hK.sub fun _ x => .inr (.inl x)
  have zP : ∀ q, PlW q → Z q := fun q x => hz q (.inl x)
  have zB : ∀ q, BuW q → Z q := fun q x => zP q (.inr (.inr (.inr x)))
  have zS : ∀ q, StaW q → Z q := fun q x => zP q (.inr (.inl x))
  have kX : Kept CuW (XoT (G := G)) := XoT.kept fun q x y => by have := ownXO y; rcases x with rfl | rfl <;> revert this <;> decide
  have kC : Kept PlW (NcR (G := G)) := NcR.kP
  have kB : Kept BuW (NcR (G := G)) := kC.sub fun _ x => .inr (.inr (.inr x))
  have kS : Kept StaW (NcR (G := G)) := kC.sub fun _ x => .inr (.inl x)
  unfold Fd; rw [Nm.F_pg_string G.hctx]
  show wp (Nm.l_pg_string C) _ _ _
  dsimp only [Nm.l_pg_string, Nm.s_pg_string]
  refine wp_retS (callT (str_env_wp zB h.dec) fun r s1 ⟨a0, h⟩ => wp_ite (fun _ => wp_throw (G.hE _ _)) fun r0 => ?_)
  obtain ⟨m1, m2, e1, e2, h, c1, -⟩ := h.cur (fun q x => hz q (.inr x)) 4294967295 0
  refine wp_upd e1 (wp_upd e2 (wp_popS ?_))
  have h : Blt V Z (And2 (And2 R NcR) XoT) Q0 P L _ := h.re fun _ _ q => ⟨⟨q.1, _, c1, fun j hj _ => fun e => by
    have := nw_inj (b := 4294967295) (by omega) (by decide) e; omega⟩, q.2⟩
  refine wp_seqS (callT (str_stmts_wp zS zB h.dec) fun _ s3 ⟨l, L', hL, hD, h⟩ => wp_pure ?_)
  show wp _ _ _ _
  refine callT (loop_wp Y (k := 8) (md := 1) (v := 0) (by decide) (fun x => absurd rfl x) zP h.dec hD) fun r s4 h => wp_ite (fun _ => wp_throw (G.hE _ _)) fun r1 => wp_pure ⟨a0 r0, ?_⟩
  exact ((h.sub hL).re fun _ _ q => ⟨q.1.1.1, q.2⟩).monoP fun _ x => ⟨x.1, x.2 r1⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- **`pg_oflist`**: `z = 1` for `String.ofList`, 0 for `Char.ofNat`. -/
theorem oflist_wp (Y : Gy G) {z : W} {n : Nat} {v : Expr} (nz : z = 0 ∨ z = 1) [hK : Kept PlW R] [hP : Has R PaR] [Has R CelR] [hU : Has R (CurR (if z = 1 then stringOfListName else charOfNatName) v)] (hz : ∀ q, PlW q → Z q) (hn : n < 2 ^ 32)
    (h : Blt V Z (And2 R XoT) Q0 P L s') (hb : (b, v) ∈ L) (hT : (d, T) ∈ L) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 111, 102, 108, 105, 115, 116]) [z, b, nw n, d]) (fun _ s2 => (if z = 1 then OfG G.env n T else CnG G.env n T) ∧
      Blt V Z (And2 R XoT) Q0 (fun m => P m ∧ ∀ q ∈ (if z = 1 then ofR v else cnR v), Crt G.env m.M q.1 q.2) L s2) X s' := by
  have hB : Kept BuW R := hK.sub fun _ x => .inr (.inr (.inr x))
  have hS : Kept StaW R := hK.sub fun _ x => .inr (.inl x)
  have zB : ∀ q, BuW q → Z q := fun q x => hz q (.inr (.inr (.inr x)))
  have zS : ∀ q, StaW q → Z q := fun q x => hz q (.inr (.inl x))
  have kN : Kept NoW R := hB.no
  have hC : Has R NcR := ⟨fun Q x => CurR.nc (by rcases nz with rfl | rfl <;> (unfold StrOp; decide)) Q (hU.has Q x)⟩
  unfold Fd; rw [Nm.F_pg_oflist G.hctx]
  show wp (Nm.l_pg_oflist C _ _ _ _) _ _ _
  dsimp only [Nm.l_pg_oflist, Nm.s_pg_oflist]
  obtain ⟨c, i1, i2, e⟩ := h.cell (a := 68719477496) (n := charName) (by decide)
  refine wp_ev i2 (wp_retS ?_)
  have q := pn_stored_wp (X := X) (k := 1) (kd := 0) zB h.dec (by decide) (by decide) i1 (by decide)
  rw [e] at q
  refine callT q fun r s1 ⟨a0, h⟩ => wp_popS ?_
  refine wp_seqI (fun vs s2 => ∃ r, vs = [r, z, b, nw n, d] ∧ (r ≠ 0 → charTyOk (G.env.find? charName) = true ∧ charTowerOk G.env = true) ∧ Blt V Z (And2 R XoT) Q0 P L s2) (wp_ite (fun e => wp_pure ⟨_, rfl, fun x => absurd e x, h⟩) fun r0 => ?_) ?_
  · exact callT (char_tower_wp h.dec) fun r2 s2 ⟨a1, h⟩ => wp_pure ⟨_, rfl, fun x => ⟨charTy_of (a0 r0), a1 x⟩, h⟩
  rintro _ s2 ⟨r, rfl, a1, h⟩
  nrm
  have shape : ∀ {k : Nat} {r : W} {A : Prop} {s1 : St σ} {K : SR → St σ → Prop}, 1 ≤ k → k ≤ 18 → (r ≠ 0 → A) → Blt V Z (And2 R XoT) Q0 P L s1 → (∀ r2 s2, (r2 ≠ 0 → A ∧ n = shN k ∧ T = shE (Q0.fs.atoms.name 0) k) → Blt V Z (And2 R XoT) Q0 P L s2 → K (SR.norm [r2, z, b, nw n, d]) s2) →
      wp (if r = 0 then PM.pure (SR.norm [r, z, b, nw n, d]) else (Fd C Nm.prog (nm [112, 110, 95, 115, 104, 97, 112, 101]) [nw k, nw n, 0, d]).call (fun w => PM.pure (SR.norm [w, z, b, nw n, d])) PM.throw) K X s1 := fun h1 h2 ha h hK =>
    wp_ite (fun e => wp_pure (hK _ _ (fun x => absurd e x) h)) fun r0 => callT (pn_shape_wp (p := 0) zB h.dec h1 h2 (by decide) hn hT) fun r2 s2 ⟨a2, h⟩ => wp_pure (hK _ _ (fun x => ⟨ha r0, a2 x⟩) h)
  refine wp_seqI (fun vs s2 => ∃ r, vs = [r, z, b, nw n, d] ∧ (r ≠ 0 → if z = 1 then OfG G.env n T else CnG G.env n T) ∧ Blt V Z (And2 R XoT) Q0 P L s2) (wp_ite (fun z0 => ?_) fun z0 => ?_) ?_
  · subst z0
    refine wp_seqS (shape (k := 12) (by decide) (by decide) a1 h fun r s1 a2 h => ?_)
    show wp _ _ _ _
    nrm
    refine wp_seqI (fun vs s2 => ∃ r, vs = [r, 0, b, nw n, d] ∧ (r ≠ 0 → ((charTyOk (G.env.find? charName) = true ∧ charTowerOk G.env = true) ∧ n = shN 12 ∧ T = shE (Q0.fs.atoms.name 0) 12) ∧ natLitSupported G.env = true) ∧ Blt V Z (And2 R XoT) Q0 P L s2) (wp_ite (fun e => wp_pure ⟨_, rfl, fun x => absurd e x, h⟩) fun r0 => ?_) ?_
    · exact callT (pn_nat_sup_wp zB h.dec) fun r2 s2 ⟨a3, h⟩ => wp_pure ⟨_, rfl, fun x => ⟨a2 r0, a3 x⟩, h⟩
    rintro _ s2 ⟨r, rfl, a3, h⟩
    nrm
    refine wp_seqS (has_step h (n := natBleName) (by decide) a3 (f := fun w => [w, 0, b, nw n, d]) rfl fun r s1 a4 h => ?_)
    refine wp_seqS (has_step h (n := eqName) (by decide) a4 (f := fun w => [w, 0, b, nw n, d]) rfl fun r s1 a5 h => ?_)
    refine wp_seqS (has_step h (n := boolName) (by decide) a5 (f := fun w => [w, 0, b, nw n, d]) rfl fun r s1 a6 h => ?_)
    refine has_step h (n := boolTrueName) (by decide) a6 (f := fun w => [w, 0, b, nw n, d]) rfl fun r s1 a7 h => ⟨_, rfl, fun x => ?_, h⟩
    obtain ⟨⟨⟨⟨⟨⟨b0, b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩, b7⟩ := a7 x
    refine ⟨b0, ⟨b1, b2⟩, ?_⟩
    unfold charOfNatEnvGuard
    simp only [b3, b4, b5, b6, b7, List.all_cons, List.all_nil, Bool.and_self]
  · obtain rfl : z = 1 := nz.resolve_left z0
    refine wp_seqS (shape (k := 13) (by decide) (by decide) a1 h fun r s1 a2 h => ?_)
    show wp _ _ _ _
    nrm
    refine wp_seqI (fun vs s2 => ∃ r, vs = [r, 1, b, nw n, d] ∧ (r ≠ 0 → ((charTyOk (G.env.find? charName) = true ∧ charTowerOk G.env = true) ∧ n = shN 13 ∧ T = shE (Q0.fs.atoms.name 0) 13) ∧ strTableOk G.env = true) ∧ Blt V Z (And2 R XoT) Q0 P L s2) (wp_ite (fun e => wp_pure ⟨_, rfl, fun x => absurd e x, h⟩) fun r0 => ?_) ?_
    · exact callT (str_table_wp h.dec) fun r2 s2 ⟨a3, h⟩ => wp_pure ⟨_, rfl, fun x => ⟨a2 r0, a3 x⟩, h⟩
    rintro _ s2 ⟨r, rfl, a3, h⟩
    nrm
    refine wp_ite (fun e => wp_pure ⟨_, rfl, fun x => absurd e x, h⟩) fun r0 => ?_
    refine callT (str_env_wp zB h.dec) fun r2 s2 ⟨a4, h⟩ => wp_pure ⟨_, rfl, fun x => ?_, h⟩
    obtain ⟨⟨b0, b1, b2⟩, b3⟩ := a3 r0
    exact ⟨b0, ⟨b1, b2⟩, b3, a4 x⟩
  rintro _ s2 ⟨r, rfl, a2, h⟩
  nrm
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun r0 => ?_
  have a2 := a2 r0
  rcases nz with rfl | rfl
  · nrm
    refine wp_seqS (wp_pure ?_)
    show wp _ _ _ _
    nrm
    refine wp_seqS ?_
    refine callT (cn_stmts_wp zS zB h.dec hb) fun _ s3 ⟨l, L', hL, hD, h⟩ => wp_pure ?_
    show wp _ _ _ _
    nrm
    refine callT (loop_wp Y (k := 10) (md := 3) (by decide) (fun _ => ⟨_, _, hU⟩) hz h.dec hD) fun r s4 h => wp_ite (fun _ => wp_throw (G.hE _ _)) fun r1 => wp_pure ⟨a2, ?_⟩
    exact ((h.sub hL).re fun _ _ q => ⟨q.1.1, q.2⟩).monoP fun _ x => ⟨x.1, x.2 r1⟩
  · nrm
    refine wp_seqS (wp_seqS ?_)
    refine callT (of_stmts_wp zS zB h.dec hb) fun _ s3 ⟨l, L', hL, hD, h⟩ => wp_pure ?_
    show wp _ _ _ _
    nrm
    refine callT (loop_wp Y (k := 9) (md := 2) (by decide) (fun _ => ⟨_, _, hU⟩) hz h.dec hD) fun r s4 h => wp_ite (fun _ => wp_throw (G.hE _ _)) fun r1 => wp_pure ⟨a2, ?_⟩
    exact ((h.sub hL).re fun _ _ q => ⟨q.1.1, q.2⟩).monoP fun _ x => ⟨x.1, x.2 r1⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.string_wp
#print axioms ConPanqueque.Lift.Front.oflist_wp
