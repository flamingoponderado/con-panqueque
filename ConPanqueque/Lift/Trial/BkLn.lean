import ConPanqueque.Lift.Trial.BkId

/-!
# Trial: small functions of the positivity walk

**`Kx.fvge`**: `xo_fvge` is the test of `fvarRange`.  **`Kx.Phw.nOcc`**: `nest_occ`.  **`Kx.dsClosed`**: `nest_ds_closed`.
**`Kx.lnode`**: `ix_list_node` makes one node for a list of terms.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- **The range of the variables, by occurrences.** -/
theorem fvarRange_occ {M : Nat} (lim : Nat) : ∀ {t : Expr}, t.fvarRange ≤ M → (t.nestOcc [] lim M = false ↔ t.fvarRange ≤ lim) := by
  intro t
  induction t with
  | fvar i T =>
    intro h
    simp only [Expr.fvarRange] at h ⊢
    simp only [Expr.nestOcc, decide_eq_false_iff_not]; omega
  | bvar | sort | lit | const => intro _; simp [Expr.nestOcc, Expr.fvarRange]
  | app f a h1 h2 | lam f a h1 h2 | forallE f a h1 h2 =>
    intro h
    simp only [Expr.fvarRange] at h ⊢
    simp only [Expr.nestOcc, Bool.or_eq_false_iff, h1 (by omega), h2 (by omega)]; omega
  | letE f a b h1 h2 h3 =>
    intro h
    simp only [Expr.fvarRange] at h ⊢
    simp only [Expr.nestOcc, Bool.or_eq_false_iff, h1 (by omega), h2 (by omega), h3 (by omega)]; omega
  | proj S i e h1 =>
    intro h
    simp only [Expr.fvarRange] at h ⊢
    simp only [Expr.nestOcc, h1 h]

/-- **A list of terms as one term.** -/
def lsE (ds : List Expr) : Expr := Expr.mkAppN (.sort .zero) ds

theorem lsE_inj {ds ds' : List Expr} (h : lsE ds = lsE ds') : ds = ds' := by
  have := congrArg Expr.getAppArgs h
  rwa [lsE, lsE, Expr.getAppArgs_mkAppN, Expr.getAppArgs_mkAppN] at this

theorem Fd_xo_fvge (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [120, 111, 95, 102, 118, 103, 101]) [a, b] = Nm.l_xo_fvge C a b := by unfold Fd; rw [Nm.F_xo_fvge hctx]; rfl
theorem Fd_nest_occ (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [110, 101, 115, 116, 95, 111, 99, 99]) [a, b] = Nm.l_nest_occ C a b := by unfold Fd; rw [Nm.F_nest_occ hctx]; rfl
theorem Fd_ix_list_node (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [105, 120, 95, 108, 105, 115, 116, 95, 110, 111, 100, 101]) [a, b] = Nm.l_ix_list_node C a b := by unfold Fd; rw [Nm.F_ix_list_node hctx]; rfl
theorem Fd_nest_ds_closed (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [110, 101, 115, 116, 95, 100, 115, 95, 99, 108, 111, 115, 101, 100]) [a, b] = Nm.l_nest_ds_closed C a b := by unfold Fd; rw [Nm.F_nest_ds_closed hctx]; rfl
theorem Fd_ind_family_tele (hctx : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 102, 97, 109, 105, 108, 121, 95, 116, 101, 108, 101]) [a] = Nm.l_ind_family_tele C a := by unfold Fd; rw [Nm.F_ind_family_tele hctx]; rfl
theorem Fd_ind_spine (hctx : CtxOK C Nm.prog Nm.exns) (a b c : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 115, 112, 105, 110, 101]) [a, b, c] = Nm.l_ind_spine C a b c := by unfold Fd; rw [Nm.F_ind_spine hctx]; rfl
theorem Fd_nest_inst_type (hctx : CtxOK C Nm.prog Nm.exns) (a b c d e : W) : Fd (σ := σ) C Nm.prog (nm [110, 101, 115, 116, 95, 105, 110, 115, 116, 95, 116, 121, 112, 101]) [a, b, c, d, e] = Nm.l_nest_inst_type C a b c d e := by unfold Fd; rw [Nm.F_nest_inst_type hctx]; rfl
theorem Fd_ind_family_key_check (hctx : CtxOK C Nm.prog Nm.exns) (a b c d : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 102, 97, 109, 105, 108, 121, 95, 107, 101, 121, 95, 99, 104, 101, 99, 107]) [a, b, c, d] = Nm.l_ind_family_key_check C a b c d := by unfold Fd; rw [Nm.F_ind_family_key_check hctx]; rfl
theorem Fd_nest_phs (hctx : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [110, 101, 115, 116, 95, 112, 104, 115]) [a] = Nm.l_nest_phs C a := by unfold Fd; rw [Nm.F_nest_phs hctx]; rfl
theorem Fd_nest_ctors (hctx : CtxOK C Nm.prog Nm.exns) (a b c d e f g h i j k l m : W) : Fd (σ := σ) C Nm.prog (nm [110, 101, 115, 116, 95, 99, 116, 111, 114, 115]) [a, b, c, d, e, f, g, h, i, j, k, l, m] = Nm.l_nest_ctors C a b c d e f g h i j k l m := by unfold Fd; rw [Nm.F_nest_ctors hctx]; rfl
theorem Fd_nest_out_sorts (hctx : CtxOK C Nm.prog Nm.exns) (a b c d : W) : Fd (σ := σ) C Nm.prog (nm [110, 101, 115, 116, 95, 111, 117, 116, 95, 115, 111, 114, 116, 115]) [a, b, c, d] = Nm.l_nest_out_sorts C a b c d := by unfold Fd; rw [Nm.F_nest_out_sorts hctx]; rfl
theorem Fd_nest_frame (hctx : CtxOK C Nm.prog Nm.exns) (a b c d e f g h i j k : W) : Fd (σ := σ) C Nm.prog (nm [110, 101, 115, 116, 95, 102, 114, 97, 109, 101]) [a, b, c, d, e, f, g, h, i, j, k] = Nm.l_nest_frame C a b c d e f g h i j k := by unfold Fd; rw [Nm.F_nest_frame hctx]; rfl
theorem Fd_nest_cont_new (hctx : CtxOK C Nm.prog Nm.exns) (a b c d e f g h i j k l : W) : Fd (σ := σ) C Nm.prog (nm [110, 101, 115, 116, 95, 99, 111, 110, 116, 95, 110, 101, 119]) [a, b, c, d, e, f, g, h, i, j, k, l] = Nm.l_nest_cont_new C a b c d e f g h i j k l := by unfold Fd; rw [Nm.F_nest_cont_new hctx]; rfl
theorem Fd_nest_cont_key (hctx : CtxOK C Nm.prog Nm.exns) (a b c d e f g h i j : W) : Fd (σ := σ) C Nm.prog (nm [110, 101, 115, 116, 95, 99, 111, 110, 116, 95, 107, 101, 121]) [a, b, c, d, e, f, g, h, i, j] = Nm.l_nest_cont_key C a b c d e f g h i j := by unfold Fd; rw [Nm.F_nest_cont_key hctx]; rfl
theorem Fd_nest_cont (hctx : CtxOK C Nm.prog Nm.exns) (a b c d e f g h : W) : Fd (σ := σ) C Nm.prog (nm [110, 101, 115, 116, 95, 99, 111, 110, 116]) [a, b, c, d, e, f, g, h] = Nm.l_nest_cont C a b c d e f g h := by unfold Fd; rw [Nm.F_nest_cont hctx]; rfl
theorem Fd_nest_pos (hctx : CtxOK C Nm.prog Nm.exns) (a b c d e f : W) : Fd (σ := σ) C Nm.prog (nm [110, 101, 115, 116, 95, 112, 111, 115]) [a, b, c, d, e, f] = Nm.l_nest_pos C a b c d e f := by unfold Fd; rw [Nm.F_nest_pos hctx]; rfl
theorem Fd_xo_bvb (hctx : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [120, 111, 95, 98, 118, 98]) [a] = Nm.l_xo_bvb C a := by unfold Fd; rw [Nm.F_xo_bvb hctx]; rfl
theorem Fd_xo_abs1 (hctx : CtxOK C Nm.prog Nm.exns) (a b c : W) : Fd (σ := σ) C Nm.prog (nm [120, 111, 95, 97, 98, 115, 49]) [a, b, c] = Nm.l_xo_abs1 C a b c := by unfold Fd; rw [Nm.F_xo_abs1 hctx]; rfl
theorem Fd_ind_nest_seed (hctx : CtxOK C Nm.prog Nm.exns) (a b c d e : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 110, 101, 115, 116, 95, 115, 101, 101, 100]) [a, b, c, d, e] = Nm.l_ind_nest_seed C a b c d e := by unfold Fd; rw [Nm.F_ind_nest_seed hctx]; rfl
theorem Fd_nest_ctor_descs (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [110, 101, 115, 116, 95, 99, 116, 111, 114, 95, 100, 101, 115, 99, 115]) [a, b] = Nm.l_nest_ctor_descs C a b := by unfold Fd; rw [Nm.F_nest_ctor_descs hctx]; rfl
theorem Fd_nest_img (hctx : CtxOK C Nm.prog Nm.exns) (a b c : W) : Fd (σ := σ) C Nm.prog (nm [110, 101, 115, 116, 95, 105, 109, 103]) [a, b, c] = Nm.l_nest_img C a b c := by unfold Fd; rw [Nm.F_nest_img hctx]; rfl
theorem Fd_ind_own_descs (hctx : CtxOK C Nm.prog Nm.exns) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 111, 119, 110, 95, 100, 101, 115, 99, 115]) [] = Nm.l_ind_own_descs C  := by unfold Fd; rw [Nm.F_ind_own_descs hctx]; rfl
theorem Fd_ix_rapp (hctx : CtxOK C Nm.prog Nm.exns) (a b c d e : W) : Fd (σ := σ) C Nm.prog (nm [105, 120, 95, 114, 97, 112, 112]) [a, b, c, d, e] = Nm.l_ix_rapp C a b c d e := by unfold Fd; rw [Nm.F_ix_rapp hctx]; rfl
theorem Fd_ix_refv (hctx : CtxOK C Nm.prog Nm.exns) (a b c d : W) : Fd (σ := σ) C Nm.prog (nm [105, 120, 95, 114, 101, 102, 118]) [a, b, c, d] = Nm.l_ix_refv C a b c d := by unfold Fd; rw [Nm.F_ix_refv hctx]; rfl
theorem Fd_ix_depth (hctx : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [105, 120, 95, 100, 101, 112, 116, 104]) [a] = Nm.l_ix_depth C a := by unfold Fd; rw [Nm.F_ix_depth hctx]; rfl
theorem Fd_xo_nest_occ (hctx : CtxOK C Nm.prog Nm.exns) (a b c d e : W) : Fd (σ := σ) C Nm.prog (nm [120, 111, 95, 110, 101, 115, 116, 95, 111, 99, 99]) [a, b, c, d, e] = Nm.l_xo_nest_occ C a b c d e := by unfold Fd; rw [Nm.F_xo_nest_occ hctx]; rfl

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- The variables of a node are 32 bit numbers. -/
theorem Kx.fvb (x : Kx V G g0 s) : ∀ (n : Nat) {N : W} {t : Expr}, N.toNat = n → x.D N t → t.fvarRange ≤ 2 ^ 32 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro N t hn hd
    obtain ⟨tg, a, b, c, r, -, v⟩ := Den.view hd
    subst hn
    cases v with
    | bvar | sort | const | lit => simp [Expr.fvarRange]
    | app o1 o2 h1 h2 | lam o1 o2 h1 h2 | pi o1 o2 h1 h2 =>
      have := ih _ o1 rfl h1; have := ih _ o2 rfl h2
      simp only [Expr.fvarRange]; omega
    | letE o1 o2 o3 h1 h2 h3 =>
      have := ih _ o1 rfl h1; have := ih _ o2 rfl h2; have := ih _ o3 rfl h3
      simp only [Expr.fvarRange]; omega
    | proj e1 e2 o1 o2 o3 h1 => simp only [Expr.fvarRange]; exact ih _ o3 rfl h1
    | fvar e1 o1 o2 h1 => simp only [Expr.fvarRange]; omega

set_option maxRecDepth 20000 in
/-- **`xo_fvge`**: has the term a variable from `lim` on? -/
theorem Kx.fvge (x : Kx V G g0 s) {N : W} {t : Expr} (hd : x.D N t) {lim : Nat} (hl : lim < 2 ^ 32) :
    wp (Nm.l_xo_fvge C N (nw lim)) (fun w s' => w = obw (!decide (t.fvarRange ≤ lim)) ∧ ∃ y : Kx V G g0 s', (∀ k, x.Le k NoW y) ∧ y.top = x.top) X s := by
  dsimp only [Nm.l_xo_fvge, Nm.s_xo_fvge]
  obtain ⟨v, rg, v1, -, -, v2, -⟩ := (x.via (Z := NoW) (one_mem hd)).inf (.head _)
  refine wp_ev v1 (wp_ite (fun q => wp_pure ⟨?_, x, fun _ => .refl _, rfl⟩) fun q => wp_ite (fun q2 => wp_pure ⟨?_, x, fun _ => .refl _, rfl⟩) fun q2 => ?_)
  · have : t.fvarRange = 0 := Expr.hasFvar_eq_false_iff.1 (v2.1 q)
    rw [this, decide_eq_true (Nat.zero_le _)]; rfl
  · have q2 : lim = 0 := nw_inj hl (by decide) q2
    have : t.fvarRange ≠ 0 := fun e => q (v2.2 (Expr.hasFvar_eq_false_iff.2 e))
    rw [decide_eq_false (by omega)]; rfl
  · have q2 : lim ≠ 0 := fun e => q2 (by rw [e]; rfl)
    have hr := x.fvb _ rfl hd
    refine wp_retS ?_
    show wp (PM.call (Fd C Nm.prog _ [N, 0, nw ([] : List Name).length, nw lim, nw (2 ^ 32)]) _ _) _ _ _
    rw [Fd_xo_nest_occ G.hctx]
    refine wp_call ((x.dec.nestOccW (names := []) hl (by omega) (by omega) ((x.le_dec (k := 0) (Z := NoW)).den hd) (.inl rfl)).imp (fun w s2 ⟨e, y, y1, y2⟩ => wp_pure ⟨?_, y, fun k => x.le_dec.trans (y1 k) (Nat.le_refl _), y2⟩) fun _ _ _ q => wp_throw q)
    rw [e]; congr 1
    have := fvarRange_occ lim hr
    cases h : t.nestOcc [] lim (2 ^ 32) with
    | false => rw [decide_eq_true (this.1 h)]; rfl
    | true => rw [decide_eq_false fun q => by rw [this.2 q] at h; exact nomatch h]; rfl

/-! ### The names of the block -/

/-- **The counts and the names of the members.** -/
structure Kx.Nn (x : Kx V G g0 s) (names : List Name) (np : Nat) : Prop where
  cp : s.mem 292057776168 = nw np
  ct : s.mem 292057776128 = nw names.length
  mn : ∃ a : W, s.mem 292057776272 = a ∧ x.Nma a names
  lt : np + names.length < 2 ^ 31

theorem Kx.Nn.le {x : Kx V G g0 s} {y : Kx V G g0 s'} {names : List Name} {np : Nat} (h : x.Nn names np) {k : Nat} {Z : W → Prop} (hl : x.Le k Z y) (hk : x.top ≤ k) (hZ : ∀ q, Z q → q ≠ 292057776168 ∧ q ≠ 292057776128 ∧ q ≠ 292057776272) : y.Nn names np := by
  have c := fun q h1 h2 => hl.ps q h1 h2
  exact ⟨(c _ (by unfold Pst; decide) fun z => (hZ _ z).1 rfl).trans h.cp, (c _ (by unfold Pst; decide) fun z => (hZ _ z).2.1 rfl).trans h.ct,
    h.mn.imp fun a q => ⟨(c _ (by unfold Pst; decide) fun z => (hZ _ z).2.2 rfl).trans q.1, hl.nma q.2 hk⟩, h.lt⟩

theorem Kx.dmC (_ : Kx V G g0 s) (m : W → W) (a : W) (ha : 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0) : ld64 C m a = some (m a) := ld64_dom (G.hA _ (by omega) (by omega) (by omega))

/-- **`nest_occ`.** -/
theorem Kx.nOcc (x : Kx V G g0 s) {names : List Name} {np : Nat} (h : x.Nn names np) {N : W} {t : Expr} (hd : x.D N t) {hi : Nat} (h1 : np ≤ hi) (h2 : hi < 2 ^ 32) :
    wp (Nm.l_nest_occ C N (nw hi)) (fun w s' => w = obw (t.nestOcc names np hi) ∧ ∃ y : Kx V G g0 s', (∀ k, x.Le k NoW y) ∧ y.top = x.top) X s := by
  obtain ⟨a, a1, a2⟩ := h.mn
  have := h.lt
  dsimp only [Nm.l_nest_occ, Nm.s_nest_occ]
  refine wp_ev ((x.dmC _ _ (by decide)).trans (congrArg some a1)) (wp_ev ((x.dmC _ _ (by decide)).trans (congrArg some h.ct)) (wp_ev ((x.dmC _ _ (by decide)).trans (congrArg some h.cp)) (wp_retS ?_)))
  rw [Fd_xo_nest_occ G.hctx]
  have xd : x.Le x.top NoW x.dec := x.le_dec
  exact wp_call ((x.dec.nestOccW (by omega) h1 (by omega) (xd.den hd) (.inr (xd.nma a2 (Nat.le_refl _)))).imp (fun w s2 ⟨e, y, y1, y2⟩ => wp_pure ⟨e, y, fun k => x.le_dec.trans (y1 k) (Nat.le_refl _), y2⟩) fun _ _ _ q => wp_throw q)

set_option maxRecDepth 20000 in
/-- **`nest_ds_closed`**: no variable from the first frame's hole on. -/
theorem Kx.dsClosed (x : Kx V G g0 s) {names : List Name} {np : Nat} (h : x.Nn names np) {p : W} {ds : List Expr} (hp : x.Ts p ds) (hl : ds.length < 2 ^ 32) :
    wp (Nm.l_nest_ds_closed C p (nw ds.length)) (fun w s' => w = obw (ds.all fun t => t.fvarRange ≤ np + names.length) ∧ ∃ y : Kx V G g0 s', x.Le x.top NoW y ∧ y.top = x.top) X s := by
  have hlt := h.lt
  dsimp only [Nm.l_nest_ds_closed, Nm.s_nest_ds_closed]
  refine wp_ev ((x.dmC _ _ (by decide)).trans (congrArg some h.cp)) (wp_ev ((x.dmC _ _ (by decide)).trans (congrArg some h.ct)) ?_)
  rw [nwA]
  refine wp_retS (wp_seqS (wp_while (fun vs s2 => ∃ (y : Kx V G g0 s2) (i : Nat), vs = [nw i, nw (np + names.length), p, nw ds.length] ∧ i ≤ ds.length ∧ x.Le x.top NoW y ∧ y.top = x.top ∧ (ds.take i).all (fun t => t.fvarRange ≤ np + names.length) = true) ?_
    ⟨x, 0, rfl, Nat.zero_le _, .refl _, rfl, rfl⟩))
  rintro vs s2 ⟨y, i, rfl, hi, y1, y2, y3⟩
  refine ⟨_, rfl, fun z => ?_, fun z => ?_⟩
  · have hge : ¬ i < ds.length := fun h => if1.1 z ((nw_ltI (by omega) hl).2 h)
    rw [List.take_of_length_le (Nat.le_of_not_lt hge)] at y3
    exact wp_pure ⟨by rw [y3]; rfl, y, y1, y2⟩
  · have hlt : i < ds.length := Classical.byContradiction fun h => z (if1.2 fun h' => h ((nw_ltI (by omega) hl).1 h'))
    obtain ⟨u, u1, u2⟩ := (y1.ts hp (Nat.le_refl _)).ld hlt
    refine wp_ev (a := u) u1 ?_
    have yd : y.Le y.top NoW y.dec.dec := y.le_dec.trans y.dec.le_dec (Nat.le_refl _)
    show wp (PM.call (Fd C Nm.prog _ [u, nw (np + names.length)]) _ _) _ _ _
    rw [Fd_xo_fvge G.hctx]
    refine wp_call ((y.dec.dec.fvge (yd.den u2) (lim := np + names.length) (by omega)).imp (fun w s3 ⟨e, z, z1, z2⟩ => ?_) fun _ _ _ q => wp_throw q)
    have xz : x.Le x.top NoW z := y1.trans (yd.trans (z1 _) (Nat.le_refl _)) y1.top
    refine wp_ite (fun q => wp_pure ?_) fun q => wp_pure ?_
    · rw [e] at q
      have c : ds[i].fvarRange ≤ np + names.length := Classical.byContradiction fun c => by rw [decide_eq_false c] at q; exact absurd q (by decide)
      refine ⟨z, i + 1, by show [nw i + nw 1, _, _, _] = _; rw [nwA], hlt, xz, z2.trans y2, ?_⟩
      rw [List.take_succ_eq_append_getElem hlt, List.all_append, y3]; simp [c]
    · rw [e] at q
      have q : ¬ ds[i].fvarRange ≤ np + names.length := fun c => q (by rw [decide_eq_true c]; rfl)
      refine ⟨?_, z, xz, z2.trans y2⟩
      rw [show ds.all (fun t => t.fvarRange ≤ np + names.length) = false from List.all_eq_false.2 ⟨ds[i], List.getElem_mem hlt, by simp [q]⟩]; rfl

/-! ### Lists of terms as nodes -/

/-- **`ix_list_node`.** -/
theorem Kx.lnode (x : Kx V G g0 s) (h0 : x.S0) {p : W} {ts : List Expr} (hp : x.Ts p ts) (hl : ts.length < 2 ^ 32) : wp (Nm.l_ix_list_node C p (nw ts.length)) (x.Ret NoW (IsN (lsE ts))) X s := by
  dsimp only [Nm.l_ix_list_node, Nm.s_ix_list_node]
  refine wp_ev (ld64_dom (G.hA _ (by decide) (by decide) (by decide))) (wp_retS (wp_seqS (wp_while (fun vs s2 => ∃ (y : Kx V G g0 s2) (i : Nat) (f' : W) (F' : Expr), vs = [nw i, f', p, nw ts.length] ∧ i ≤ ts.length ∧ x.Le x.top NoW y ∧ y.D f' F' ∧ lsE ts = F'.mkAppN (ts.drop i)) ?_
    ⟨x, 0, _, _, rfl, Nat.zero_le _, .refl _, h0, rfl⟩)))
  rintro vs s2 ⟨y, i, f', F', rfl, hi, y1, y2, y3⟩
  refine ⟨_, rfl, fun z => ?_, fun z => ?_⟩
  · have hge : ¬ i < ts.length := fun h => if1.1 z ((nw_ltI (by omega) hl).2 h)
    refine wp_pure ⟨y, y1, ?_⟩
    show y.D f' _
    rw [y3, List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)]; exact y2
  · have hlt : i < ts.length := Classical.byContradiction fun h => z (if1.2 fun h' => h ((nw_ltI (by omega) hl).1 h'))
    obtain ⟨u, u1, u2⟩ := (y1.ts hp (Nat.le_refl _)).ld hlt
    refine wp_ev (a := u) u1 (wp_seqS ?_)
    show wp (PM.call (Fd C Nm.prog (nm [110, 100, 95, 109, 107]) [4, f', u, 0]) _ _) _ _ _
    rw [Fd_ndmk G.hctx]
    refine y.dec.call ((y.dec.dec).app ((y.le_dec.trans y.dec.le_dec (Nat.le_refl 0) : y.Le 0 NoW _).den y2) ((y.le_dec.trans y.dec.le_dec (Nat.le_refl 0) : y.Le 0 NoW _).den u2)) fun w s3 z z1 z2 => wp_pure (wp_pure ⟨z, i + 1, w, _, ?_, hlt, y1.trans (y.le_dec.trans z1 (Nat.le_refl y.top)) y1.top, z2, ?_⟩)
    · show [nw i + nw 1, _, _, _] = _
      rw [nwA]
    · rw [y3, List.drop_eq_getElem_cons hlt]; rfl

/-! ### Arrays of keys -/

/-- The address of a key. -/
def kyA (b : W) (i : Nat) : W := b + nw i <<< (4 : Nat)

theorem kyA_nat {b : W} {i : Nat} (hi : i < 2 ^ 28) (hb : b.toNat < 2 ^ 40) : (kyA b i).toNat = b.toNat + 16 * i := by
  unfold kyA; rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega

/-- **A key at `p`**: the container, the levels, the parameters as one node. -/
def Kx.KeyAt (x : Kx V G g0 s) (p : W) (k : NestKey) : Prop :=
  ∃ c u d : W, ld32 C s.mem p = some c ∧ x.Nm c k.cname ∧ ld32 C s.mem (p + 4) = some u ∧ x.Lz u k.lvls ∧ ld32 C s.mem (p + 8) = some d ∧ x.D d (lsE k.ds)

/-- **The keys of the array at `b`.** -/
def Kx.Keys (x : Kx V G g0 s) (b : W) (l : List NestKey) : Prop := ∀ i (h : i < l.length), x.KeyAt (kyA b i) l[i]

theorem Kx.KeyAt.iff {x : Kx V G g0 s} {p : W} {k : NestKey} (h : x.KeyAt p k) {c u d : W} {n : Name} {us : List Level} {ds : List Expr} (hc : x.Nm c n) (hu : x.Lz u us) (hd : x.D d (lsE ds)) :
    ∃ c' u' d' : W, ld32 C s.mem p = some c' ∧ ld32 C s.mem (p + 4) = some u' ∧ ld32 C s.mem (p + 8) = some d' ∧ (c' = c ∧ u' = u ∧ d' = d ↔ k = ⟨n, us, ds⟩) := by
  obtain ⟨c', u', d', a1, a2, a3, a4, a5, a6⟩ := h
  refine ⟨c', u', d', a1, a3, a5, ?_⟩
  rw [x.nm_iff a2 hc, Kx.Lz.iff x a4 hu]
  constructor
  · rintro ⟨rfl, rfl, rfl⟩
    have := lsE_inj (Bst.D.uniq a6 hd); cases k; subst this; rfl
  · rintro rfl; exact ⟨rfl, rfl, a6.same hd⟩

set_option maxRecDepth 20000 in
/-- **`nest_key_in`.** -/
theorem Kx.keyIn (x : Kx V G g0 s) {b : W} {l : List NestKey} (h : x.Keys b l) (hl : l.length < 2 ^ 28) (hb : b.toNat < 2 ^ 39) {c u d : W} {n : Name} {us : List Level} {ds : List Expr} (hc : x.Nm c n) (hu : x.Lz u us) (hd : x.D d (lsE ds)) :
    wp (Nm.l_nest_key_in C b (nw l.length) c u d) (x.Rd fun w => w = obw (decide (⟨n, us, ds⟩ ∈ l))) X s := by
  dsimp only [Nm.l_nest_key_in, Nm.s_nest_key_in]
  refine wp_retS (wp_seqS (wp_while (fun vs s1 => (s1.mem = s.mem ∧ s1.ffi = s.ffi) ∧ ∃ i, i ≤ l.length ∧ vs = [kyA b l.length, kyA b i, b, nw l.length, c, u, d] ∧ ∀ j (hj : j < l.length), j < i → l[j] ≠ ⟨n, us, ds⟩) ?_
    ⟨⟨rfl, rfl⟩, 0, Nat.zero_le _, by unfold kyA; rw [show b + nw 0 <<< (4 : Nat) = b from BitVec.add_zero b], fun _ _ q => absurd q (Nat.not_lt_zero _)⟩))
  rintro vs s1 ⟨⟨m1, m2⟩, i, hi, rfl, hp⟩
  have a1 := kyA_nat (b := b) (i := i) (by omega) (by omega)
  have a2 := kyA_nat (b := b) hl (by omega)
  have hiff : kyA b i < kyA b l.length ↔ i < l.length := by rw [BitVec.lt_def, a1, a2]; omega
  refine ⟨_, rfl, fun z => ?_, fun z => ?_⟩
  · have hge : ¬ i < l.length := fun h => if1.1 z (hiff.2 h)
    refine wp_pure ⟨?_, m1, m2⟩
    rw [decide_eq_false fun hm => by
      obtain ⟨j, hj, e⟩ := List.getElem_of_mem hm
      exact hp j hj (by omega) e]; rfl
  · have hlt : i < l.length := hiff.1 (Classical.not_not.1 fun q => z (if1.2 q))
    obtain ⟨c', u', d', e1, e2, e3, e4⟩ := (h i hlt).iff hc hu hd
    rw [← m1] at e1 e2 e3
    have next : ¬ (c' = c ∧ u' = u ∧ d' = d) → wp (PM.pure (SR.norm [kyA b l.length, kyA b i, b, nw l.length, c, u, d])) (seqQ (fun x => PM.pure (SR.norm (x.set 1 (x.getD 1 0 + 16)))) (loopQ (fun vs s1 => (s1.mem = s.mem ∧ s1.ffi = s.ffi) ∧ ∃ i, i ≤ l.length ∧ vs = [kyA b l.length, kyA b i, b, nw l.length, c, u, d] ∧ ∀ j (hj : j < l.length), j < i → l[j] ≠ ⟨n, us, ds⟩)
        (seqQ (fun _ => PM.pure (SR.retv 0)) (retQ (x.Rd fun w => w = obw (decide (⟨n, us, ds⟩ ∈ l)))) X)) X) X s1.dec := fun q => by
      refine wp_pure (wp_pure ⟨⟨m1, m2⟩, i + 1, hlt, ?_, fun j hj hji => ?_⟩)
      · show [_, kyA b i + 16, _, _, _, _, _] = _
        rw [show kyA b i + 16 = kyA b (i + 1) from BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, a1, kyA_nat (by omega) (by omega), show (16 : W).toNat = 16 from rfl]; omega)]
      · by_cases c' : j = i
        · subst c'; exact fun e => q (e4.2 e)
        · exact hp j hj (by omega)
    refine wp_ev (a := c') e1 (wp_seqS (wp_ite (fun q1 => wp_ev (a := u') e2 (wp_ite (fun q2 => wp_ev (a := d') e3 (wp_ite (fun q3 => ?_) fun q3 => next fun q => q3 q.2.2)) fun q2 => next fun q => q2 q.2.1)) fun q1 => next fun q => q1 q.1))
    refine wp_pure ⟨?_, m1, m2⟩
    rw [decide_eq_true (e4.1 ⟨q1, q2, q3⟩ ▸ List.getElem_mem hlt)]; rfl
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.fvge
#print axioms ConPanqueque.Lift.Front.Kx.dsClosed
#print axioms ConPanqueque.Lift.Front.Kx.lnode
#print axioms ConPanqueque.Lift.Front.Kx.keyIn
