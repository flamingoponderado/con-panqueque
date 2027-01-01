import ConPanqueque.Lift.Checker.ShLvl

/-!
# the cells of the head machine

A run keeps its arguments and its environments in cells of eight bytes in the scratch stack.  A cell holds the number of a term, or a term with an environment
that has not been put in yet.  **`Den`** gives each cell in use the term it stands for; **`CEnv`** says that the words are that.  Building a cell
changes its word, never what it stands for: **`Stn`** is the step that may do so.  **`sc_en_wp`**: an entry is made.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

/-- What the cells stand for; the environments begin at `lo`, and the room behind them at `hi`. -/
structure Den where
  c : Nat → Option Expr
  lo : Nat
  hi : Nat

/-- The word of a term `x` whose environment ends at `t`; `l` is 1 if levels wait behind it. -/
def clo (x t l : Nat) : W := nw (x + 2 ^ 32 * ((t - 143881404416) / 8) + 2 ^ 63 * l)

/-- **An environment**: its `n` values end at `t`. -/
structure Frm (d : Den) (t n : Nat) (v : Nat → Expr) : Prop where
  al : t % 8 = 0
  lo : 143881404416 < d.lo ∧ d.lo + 8 * n ≤ t
  hi : t < 148176371712 ∧ n ≤ 8192
  at_ : ∀ j, j < n → d.c (t - 8 * (j + 1)) = some (v j)

/-- The levels of an environment: none, or those of the instance behind its last value. -/
def Lvc (m : W → W) (A : Atoms) (d : Den) (t x l : Nat) (I : NM.Inst) : Prop :=
  (l = 0 ∧ I = NM.Inst.id) ∨ (l = 1 ∧ x < N1 ∧ ∃ i, i ≠ 0 ∧ i < A.nin ∧ m (nw t) = nw i ∧ (d.c t = none ∧ t < d.hi ∧ t < ssp m) ∧ I = A.inst i)

/-- **What a word stands for.** -/
def Ent (m : W → W) (D : Nat → Option Expr) (A : Atoms) (d : Den) (w : W) (E : Expr) : Prop :=
  (∃ n, w = nw n ∧ D n = some E) ∨
  ∃ x t l n v I Y, w = clo x t l ∧ D x = some Y ∧ Frm d t n v ∧ Lvc m A d t x l I ∧ NM.rng Y ≤ n ∧ (l = 0 → NM.rng Y ≠ 0) ∧ E = inl I v n Y 0

/-- **The cells in use are what they stand for.** -/
def CEnv (m : W → W) (D : Nat → Option Expr) (A : Atoms) (d : Den) : Prop :=
  ∀ c E, d.c c = some E → c % 8 = 0 ∧ 143881404416 ≤ c ∧ (c + 8 ≤ 148176371712 ∧ c < ssp m) ∧ NM.rng E = 0 ∧ Ent m D A d (m (nw c)) E

/-- **A step that may build cells**; the parameters are anything. -/
structure Stm (d : Den) (m m' : W → W) (g g' : Gs) : Prop where
  D : Le g.D g'.D
  A : g.A.Ext g'.A
  gn : g.gn ≤ g'.gn
  wk : ∀ x, x ≤ g.gn → g'.wk x = g.wk x
  op : g'.op = g.op
  pl : ∀ n T, g.D n = some (.fvar n T) → rd m' (col n + 4) = rd m (col n + 4)
  top : m' (nw 68719477760) = m (nw 68719477760)
  cel : ∀ k, 143881404416 ≤ k → k < 148176371712 → k < ssp m → d.c k = none → m' (nw k) = m (nw k)
  env : CEnv m g.D g.A d → CEnv m' g'.D g'.A d

/-- The parameters as they were. -/
structure Stn (d : Den) (m m' : W → W) (g g' : Gs) : Prop extends Stm d m m' g g' where
  par : ∀ k, Par k → m' (nw k) = m (nw k)

section
variable {m m' m'' : W → W} {g g' g'' : Gs} {d : Den}

theorem Lvc.mono {A A' : Atoms} (hA : A.Ext A') (ht : m' (nw 68719477760) = m (nw 68719477760)) (e : ∀ k, 143881404416 ≤ k → k < 148176371712 → k < ssp m → d.c k = none → m' (nw k) = m (nw k)) {t x l : Nat} {I : NM.Inst} (h7 : 143881404416 ≤ t ∧ t < 148176371712) (h : Lvc m A d t x l I) : Lvc m' A' d t x l I :=
  h.imp id fun ⟨h1, h2, i, h0, h3, h4, h5, h6⟩ => ⟨h1, h2, i, h0, Nat.lt_of_lt_of_le h3 hA.nin, by rw [e t h7.1 h7.2 h5.2.2 h5.1]; exact h4, ⟨h5.1, h5.2.1, by unfold ssp; rw [ht]; exact h5.2.2⟩, by rw [hA.inst i h3]; exact h6⟩

theorem Ent.mono {D D' : Nat → Option Expr} {A A' : Atoms} (hD : Le D D') (hA : A.Ext A') (ht : m' (nw 68719477760) = m (nw 68719477760)) (e : ∀ k, 143881404416 ≤ k → k < 148176371712 → k < ssp m → d.c k = none → m' (nw k) = m (nw k)) {w : W} {E : Expr} (h : Ent m D A d w E) : Ent m' D' A' d w E := by
  rcases h with ⟨n, h1, h2⟩ | ⟨x, t, l, n, v, I, Y, h1, h2, h3, h4, h5⟩
  · exact .inl ⟨n, h1, hD _ _ h2⟩
  · exact .inr ⟨x, t, l, n, v, I, Y, h1, hD _ _ h2, h3, h4.mono hA ht e ⟨by have := h3.lo; omega, h3.hi.1⟩, h5⟩

theorem CEnv.mono {D D' : Nat → Option Expr} {A A' : Atoms} (hD : Le D D') (hA : A.Ext A') (ht : m' (nw 68719477760) = m (nw 68719477760)) (e : ∀ k, 143881404416 ≤ k → k < 148176371712 → k < ssp m → m' (nw k) = m (nw k)) (h : CEnv m D A d) : CEnv m' D' A' d := fun c E hc => by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h c E hc
  exact ⟨h1, h2, ⟨h3.1, by unfold ssp; rw [ht]; exact h3.2⟩, h4, by rw [e c h2 (by omega) h3.2]; exact h5.mono hD hA ht fun k a b c _ => e k a b c⟩

theorem Stm.ent (h : Stm d m m' g g') {w : W} {E : Expr} (he : Ent m g.D g.A d w E) : Ent m' g'.D g'.A d w E := he.mono h.D h.A h.top h.cel

theorem Stp.stm (h : Stp m m' g g') : Stm d m m' g g' := ⟨h.D, h.A, h.gn, h.wk, h.op, h.pl, h.top, fun k h1 h2 h3 _ => h.ss k h1 h3 h2, fun he => he.mono h.D h.A h.top fun k h1 h2 h3 => h.ss k h1 h3 h2⟩
theorem Sta.stm (h : Sta m m' g g') : Stm d m m' g g' := h.toStp.stm
theorem Stu.stn (h : Stu m m' g g') : Stn d m m' g g' := ⟨h.toStp.stm, h.par⟩
theorem Stw.stn (h : Stw m m' g g') : Stn d m m' g g' := ⟨h.toSta.stm, h.par⟩

theorem Stm.trans (h : Stm d m m' g g') (h' : Stm d m' m'' g' g'') : Stm d m m'' g g'' :=
  ⟨h.D.trans h'.D, h.A.trans h'.A, Nat.le_trans h.gn h'.gn, fun x hx => (h'.wk x (Nat.le_trans hx h.gn)).trans (h.wk x hx), h'.op.trans h.op,
    fun n T hn => (h'.pl n T (h.D _ _ hn)).trans (h.pl n T hn), h'.top.trans h.top, fun k h1 h2 h3 h4 => (h'.cel k h1 h2 (by unfold ssp at h3 ⊢; rw [h.top]; exact h3) h4).trans (h.cel k h1 h2 h3 h4), fun he => h'.env (h.env he)⟩
theorem Stn.trans (h : Stn d m m' g g') (h' : Stn d m' m'' g' g'') : Stn d m m'' g g'' := ⟨h.toStm.trans h'.toStm, fun k hk => (h'.par k hk).trans (h.par k hk)⟩
theorem Stn.refl (m : W → W) (g : Gs) : Stn d m m g g := (Stw.refl m g).stn
theorem Stm.up (h : Stm d m m' g g') : Up g g' := ⟨h.D, h.A⟩
end

/-- `R` is closed under building cells. -/
structure ClE (d : Den) (R : (W → W) → Gs → Prop) : Prop where
  cl : ∀ m m' g g', R m g → Stn d m m' g g' → R m' g'
  tp : ∀ m g, R m g → Tp m
instance {d : Den} {R : (W → W) → Gs → Prop} : CoeFun (ClE d R) (fun _ => ∀ m m' g g', R m g → Stn d m m' g g' → R m' g') := ⟨ClE.cl⟩
theorem ClE.clw {d : Den} {R : (W → W) → Gs → Prop} (h : ClE d R) : Clw R := fun m m' g g' h1 h2 => h m m' g g' h1 h2.stn
theorem ClE.clu {d : Den} {R : (W → W) → Gs → Prop} (h : ClE d R) : Clu R := ⟨fun m m' g g' h1 h2 => h m m' g g' h1 h2.stn, h.tp⟩
theorem ClE.and {d : Den} {R : (W → W) → Gs → Prop} (h : ClE d R) (m0 : W → W) (g0 : Gs) : ClE d fun m g => R m g ∧ Stn d m0 m g0 g := ⟨fun _ _ _ _ h1 h2 => ⟨h _ _ _ _ h1.1 h2, h1.2.trans h2⟩, fun m g h1 => h.tp m g h1.1⟩

/-! ## Words -/

section
variable {x t l : Nat}

theorem clo_hi (hx : x < 2 ^ 32) (ht : t < 148176371712) (hl : l < 2) : clo x t l >>> (32 : Nat) = nw ((t - 143881404416) / 8 + 2 ^ 31 * l) := by
  unfold clo; rw [nw_shr (by omega)]; exact congrArg nw (by omega)
theorem clo_ne (hx : x < 2 ^ 32) (ht : t < 148176371712) (hl : l < 2) (h8 : t % 8 = 0) (h0 : 143881404416 < t) : clo x t l >>> (32 : Nat) ≠ 0 := by
  rw [clo_hi hx ht hl]; exact nw_ne (b := 0) (by omega) (by decide) (by omega)
theorem clo_lo (hx : x < 2 ^ 32) (ht : t < 148176371712) (hl : l < 2) : clo x t l &&& 4294967295 = nw x := by
  unfold clo; rw [show (4294967295 : W) = nw (2 ^ 32 - 1) from rfl, nw_and (by omega)]; exact congrArg nw (by omega)
theorem clo_lv (hx : x < 2 ^ 32) (ht : t < 148176371712) (hl : l < 2) : clo x t l >>> (63 : Nat) = nw l := by
  unfold clo; rw [nw_shr (by omega)]; exact congrArg nw (by omega)
theorem clo_top (hx : x < 2 ^ 32) (ht : t < 148176371712) (hl : l < 2) (h8 : t % 8 = 0) (h0 : 143881404416 < t) : 143881404416 + (clo x t l >>> (32 : Nat) &&& 2147483647) <<< (3 : Nat) = nw t := by
  rw [clo_hi hx ht hl, show (2147483647 : W) = nw (2 ^ 31 - 1) from rfl, nw_and (by omega), nw_shl (by omega), show (143881404416 : W) = nw 143881404416 from rfl, nw_add]; exact congrArg nw (by omega)
theorem clo_or (hx : x < 2 ^ 32) (ht : t < 148176371712) (hl : l < 2) (h8 : t % 8 = 0) (h0 : 143881404416 < t) : nw x ||| (nw t - 143881404416) >>> (3 : Nat) <<< (32 : Nat) ||| nw l <<< (63 : Nat) = clo x t l := by
  rw [show (143881404416 : W) = nw 143881404416 from rfl, nw_sub (by omega) (by omega), nw_shr (by omega), pair_or hx (by omega), nw_shl (by omega), nw_or (by omega) (by omega)]; exact congrArg nw (by omega)
theorem node_hi (hx : x < 2 ^ 32) : nw x >>> (32 : Nat) = 0 := by rw [nw_shr (by omega), Nat.div_eq_of_lt hx]; rfl
end

/-! ## `sc_en` -/

theorem bv_lt {i n : Nat} (h : NM.rng (.bvar i) ≤ n) (hn : n ≤ 8192) : i < n := by simp only [NM.rng] at h; omega

theorem lf_id (e : Expr) : lf NM.Inst.id e = e := by show e.instantiateLevelParams [] [] = e; exact Expr.instantiateLevelParams_nil ..
theorem inl_id (v : Nat → Expr) (n : Nat) (e : Expr) (k : Nat) : inl NM.Inst.id v n e k = ins v n e k := by unfold inl; rw [lf_id]

section
variable {σ : Type} {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop} {d : Den}

/-- **An entry with this meaning.** -/
def Ens (p : Pm) (R : (W → W) → Gs → Prop) (φ : HolFfiState σ) (N : Nat) (d : Den) (g : Gs) (E : Expr) (w : W) (s' : St σ) : Prop := ∃ g', At p R φ N s' g' ∧ Up g g' ∧ Ent s'.mem g'.D g'.A d w E

/-- The value of a variable. -/
theorem CEnv.look (hC : Dm p.C) {m : W → W} {D : Nat → Option Expr} {A : Atoms} (h : CEnv m D A d) {t n : Nat} {v : Nat → Expr} (hF : Frm d t n v) {i : Nat} (hi : i < n) :
    nw t - (nw i + 1) <<< (3 : Nat) = nw (t - 8 * (i + 1)) ∧ ld64 p.C m (nw (t - 8 * (i + 1))) = some (m (nw (t - 8 * (i + 1)))) ∧ NM.rng (v i) = 0 ∧ Ent m D A d (m (nw (t - 8 * (i + 1)))) (v i) := by
  have h1 := hF.lo; have h2 := hF.hi
  obtain ⟨a1, a2, a3, a4, a5⟩ := h _ _ (hF.at_ i hi)
  refine ⟨?_, ld64_nw hC a1 (by omega) (by omega), a4, a5⟩
  rw [show (1 : W) = nw 1 from rfl, nw_add, nw_shl (by omega), nw_sub (by omega) (by omega)]

/-- A word without an environment is a number. -/
theorem Ent.node {m : W → W} {D : Nat → Option Expr} {A : Atoms} (hlt : ∀ {n e}, D n = some e → n < 2 ^ 32) {w : W} {E : Expr} (h : Ent m D A d w E) (c : w >>> (32 : Nat) = 0) : ∃ n, w = nw n ∧ D n = some E := by
  rcases h with h | ⟨x, t, l, n, v, I, Y, rfl, h2, h3, h4, -⟩
  · exact h
  · have := h3.lo; have := h3.al
    exact absurd c (clo_ne (hlt h2) h3.hi.1 (by rcases h4 with h | h <;> omega) h3.al (by omega))

theorem sc_en_wp (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hS : Svc σ p) (hR : Clu R) (hφ : DropOk φ relName) (hE : ∀ m g, R m g → CEnv m g.D g.A d) {s : St σ} {g : Gs} (hA : At p R φ N s g) {x t l n : Nat} {v : Nat → Expr} {I : NM.Inst} {Y : Expr} (hx : g.D x = some Y)
    (hF : Frm d t n v) (hL : Lvc s.mem g.A d t x l I) (hr : NM.rng Y ≤ n) {lw : W} (hl : (l = 0 ∧ lw = 0) ∨ (l = 1 ∧ lw = s.mem (nw t))) : wp (Nm.l_sc_en p.C (nw x) (nw t) lw) (Ens p R φ N d g (inl I v n Y 0)) X s := by
  have hC := hY.dm
  have x32 := hA.inv.rows.lt32 hx
  have f1 := hF.lo; have f2 := hF.hi
  have l2 : l < 2 := by rcases hL with h | h <;> omega
  obtain ⟨h, w1, w2⟩ := hA.inv.hw hC hx
  obtain ⟨fl, b1, b2, b3, -⟩ := hA.inv.rdFl hC hx
  obtain ⟨ty, t3, t1, k3, -⟩ := hA.inv.rdTg hC hx
  obtain ⟨ok, -, -, c3⟩ := hS.ok _ _ hA.inv
  have node : lf I Y = Y → NM.rng Y = 0 → Ens p R φ N d g (inl I v n Y 0) (nw x) s := fun h h0 => ⟨g, hA, Up.refl _, .inl ⟨x, rfl, by rw [inl_out (bounded_of_rng (by decide) (by omega)), h]; exact hx⟩⟩
  have lw0 : lw = 0 ↔ l = 0 := by
    rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2]
    · rcases hL with ⟨h3, -⟩ | ⟨-, -, i, i0, i1, i2, -⟩
      · omega
      · rw [h2, i2]; exact ⟨fun c => absurd c (nw_ne0 (by omega) i0), fun c => by omega⟩
  have e0 : (if lw ≠ 0 then 1 else 0 : W) = nw l := by
    by_cases c : l = 0
    · rw [ite_eq_right (not_not_intro (lw0.2 c)), c]; rfl
    · rw [ite_eq_left (mt lw0.1 c), show l = 1 by omega]; rfl
  have fin : (l = 0 → NM.rng Y ≠ 0) → Ens p R φ N d g (inl I v n Y 0) (nw x ||| (nw t - 143881404416) >>> (3 : Nat) <<< (32 : Nat) ||| (if lw ≠ 0 then 1 else 0 : W) <<< (63 : Nat)) s := fun h0 => by
    rw [e0, clo_or x32 f2.1 l2 hF.al (by omega)]
    exact ⟨g, hA, Up.refl _, .inr ⟨x, t, l, n, v, I, Y, rfl, hx, hF, hL, hr, h0, rfl⟩⟩
  show wp (PM.ev (fun s => ld32 p.C s.mem (nw x <<< (4 : Nat) + 12)) _) _ _ _
  simp only [Fd_sc_lv1 hctx]
  refine wp_ev w1 (wp_retS (wp_seqS (wp_ite (fun c => ?_) fun c => ?_)))
  · have r0 : NM.rng Y = 0 := by rw [w2.r] at c; exact (nw_iff (b := 0) (by have := NM.rng_le Y; omega) (by decide)).1 c
    refine wp_ite (fun c1 => wp_pure (node ?_ r0)) fun c1 => ?_
    · rcases hL with ⟨-, h⟩ | ⟨h, -⟩
      · rw [h]; exact lf_id _
      · have := lw0.1 c1; omega
    refine wp_ev b2 (wp_ite (fun c2 => wp_pure (node ?_ r0)) fun c2 => ?_)
    · rcases hL with ⟨-, h⟩ | ⟨-, h, -⟩
      · rw [h]; exact lf_id _
      · exact lf_none ((b3 h).1 ((nw_bit0 b1).1 c2))
    refine wp_ev t1 (wp_ite (fun c3 => ?_) fun c3 => ?_)
    · rcases hL with ⟨h, -⟩ | ⟨h0, h1, i, i0, i1, i2, -, rfl⟩
      · exact absurd (lw0.2 h) c1
      obtain rfl : lw = s.mem (nw t) := by rcases hl with h | h; · omega
                                           · exact h.2
      rw [i2]
      refine wp_callN hA.clk (fun _ => sc_lv1_wp hctx hY hS hR hφ hA.dec hx h1 i1) ?_
      rintro _ s1 - ⟨g1, r, rfl, h2, h3, h4⟩
      exact wp_pure ⟨g1, h3, h4, .inl ⟨r, rfl, by rw [inl_out (bounded_of_rng (by decide) (by omega))]; exact h2⟩⟩
    · exact wp_pure (wp_pure (fin fun h => absurd (lw0.2 h) c1))
  · have r0 : NM.rng Y ≠ 0 := fun h => c (by rw [w2.r, h]; rfl)
    obtain ⟨t', _, _, h1, _, t1', _, _, k1⟩ := hA.inv.hd hC hx
    refine wp_ev t1' (wp_ite (fun c1 => ?_) fun _ => wp_pure (wp_pure (fin fun _ => r0)))
    obtain ⟨i, rfl⟩ := k1.1 ((nw_iff (b := 1) (by omega) (by decide)).1 c1)
    obtain ⟨-, -, q1⟩ := hA.inv.rdBvar hC hx
    have hin : i < n := bv_lt hr f2.2
    obtain ⟨q2, q3, q4, q5⟩ := (hE _ _ hA.r).look hC hF hin
    refine wp_ev q1 (wp_ev (by rw [q2]; exact q3) (wp_ite (fun c2 => wp_pure ?_) fun _ => wp_pure (wp_pure (fin fun _ => r0))))
    obtain ⟨r, e1, e2⟩ := q5.node (fun h => hA.inv.rows.lt32 h) c2
    exact ⟨g, hA, Up.refl _, .inl ⟨r, e1, by show g.D r = some (ins v n (.bvar i) 0); rw [ins_bvar (Nat.zero_le _) (by omega)]; exact e2⟩⟩
end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.sc_en_wp
