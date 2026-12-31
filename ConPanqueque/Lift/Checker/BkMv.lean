import ConPanqueque.Lift.Checker.BkMu
import ConPanqueque.Lift.Checker.CkFin
import ConPanqueque.Lift.Checker.Rk3All
import ConPanqueque.Lift.Checker.QrQuot

/-!
# the check of a block, from the gates to the installation

**`Kx.indCheck`**: when `ind_check` ends normally, the block is a step of the fold and the driver's invariant holds at the new environment.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms absN QP2 LvlCmp)
open NM NM.Blk
open ConPanqueque.Lift.Txt (wp_for)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem Fd_pk_basis_names (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [112, 107, 95, 98, 97, 115, 105, 115, 95, 110, 97, 109, 101, 115]) [a, b] = Nm.l_pk_basis_names C a b := by unfold Fd; rw [Nm.F_pk_basis_names hctx]; rfl
theorem Fd_ind_store (hctx : CtxOK C Nm.prog Nm.exns) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 115, 116, 111, 114, 101]) [] = Nm.l_ind_store C := by unfold Fd; rw [Nm.F_ind_store hctx]; rfl
theorem Fd_ind_read_block (hctx : CtxOK C Nm.prog Nm.exns) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 114, 101, 97, 100, 95, 98, 108, 111, 99, 107]) [] = Nm.l_ind_read_block C := by unfold Fd; rw [Nm.F_ind_read_block hctx]; rfl

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {R : Tb3 σ C X} {env : Env} {g0 g : State} {s s' : St σ}

/-- **The table of the pins, for the gates.** -/
theorem Kx.Of.par {x : Kx V (R.gx env) g0 s} (h : x.Of) : PaR x.g s x.Q := h.pin.tbl.keep (fun _ _ ⟨n, n1, n2, n3⟩ => by rw [n2, ← n3]; exact x.Q.dn n1) fun _ _ => rfl

/-- **The pinned blocks.** -/
theorem Kx.Of.pbs {x : Kx V (R.gx env) g0 s} (h : x.Of) : ∀ j (hj : j < kinds.length), x.PbK (pbP j) kinds[j].decls := fun j hj => by
  have k4 : kinds.length = 4 := rfl
  exact (h.pin.blk j hj).keep (by unfold pbP; omega) (by unfold pbP; omega) (fun _ _ q => q) (fun _ _ ⟨n, n1, n2, n3⟩ => by rw [n2, ← n3]; exact x.Q.dn n1) fun _ _ _ => rfl

/-- The words of the driver stay. -/
theorem Kx.Le.kp {x : Kx V (R.gx env) g0 s} {y : Kx V (R.gx env) g0 s'} {k : Nat} {Z : W → Prop} (h : x.Le k Z y) : ∀ q, Kp3 q → s'.mem q = s.mem q := fun q hq => h.q.mem q (kp3_q hq).1 (fun h1 => by
    unfold Kp3 at hq
    rcases h1 with h1 | (h1 | h1) | h1 | h1
    · unfold BvW at h1; omega
    · rcases h1 with h1 | (h1 | h1) | h1
      · have := h1.num; omega
      · have := rwOwn_num h1; omega
      · have := pnOwn_num h1; omega
      · omega
    · subst h1; revert hq; decide
    · unfold BuW at h1; omega
    · unfold StX at h1; omega) (by unfold Kp3 at hq; unfold AreaG; omega)

/-- The places in the rows that `ind_init` fills in. -/
def NoCol (a : Nat) : Prop := (292066164736 ≤ a → a < 292070359040 → (a - 292066164736) % 64 ≠ 44) ∧ (292059873280 ≤ a → a < 292060921856 → (a - 292059873280) % 64 ≠ 60)

/-- **The rows of the block's constants**, as the reader left them, seen from another state. -/
theorem SrcBlk.keep4 {f : Nat → Name} {nnm : Nat} {m m' : W → W} {A A' : Atoms} {b b' : Nat} {ts cs rs : List ConstantInfo} {N : Nat} (h : SrcBlk C f nnm m A b ts cs rs N) (hd : ∀ w e, Den C m A b w e → Den C m' A' b' w e)
    (o8 : ∀ q : W, 292057776128 ≤ q.toNat → q.toNat < 292057776160 → m' q = m q)
    (o4 : ∀ q : W, q.toNat % 4 = 0 → 292058824704 ≤ q.toNat → q.toNat < 292863082496 → NoCol q.toNat → ld32 C m' q = ld32 C m q) : SrcBlk C f nnm m' A' b' ts cs rs N := by
  have ntl := h.ntl; have ncl := h.ncl; have nrl := h.nrl; have rll := h.rll
  have rd : ∀ {a : Nat}, a % 4 = 0 → 292058824704 ≤ a → a < 292863082496 → NoCol a → ld32 C m' (nw a) = ld32 C m (nw a) := fun {a} a4 h1 h2 h3 => by
    have e : (nw a).toNat = a := nw64' (by omega)
    exact o4 _ (by omega) (by omega) (by omega) (by rw [e]; exact h3)
  have cvK : ∀ {ci o : Nat} {w : W} {cv : ConstantVal}, SrcCv C f nnm m A b ci o w cv → SrcCv C f nnm m' A' b' ci o w cv := fun {ci o w cv} h => by
    obtain ⟨is, i1, i2, i3⟩ := h.ids
    have fit := h.fit
    have il : is.length = cv.levelParams.length := by rw [← i3, List.length_map]
    have po : (Txt.plA o).toNat = 292326211584 + 4 * o := Txt.plA_nat (k := o) (by omega)
    refine ⟨h.lt, h.name, ⟨is, i1.congr fun q q1 q2 q3 => ?_, i2, i3⟩, fit, hd _ _ h.type⟩
    rw [List.length_map] at q3
    exact o4 q q1 (by omega) (by omega) (by unfold NoCol; omega)
  have atK : ∀ {a lo : Nat} {cv : ConstantVal}, SrcAt C f nnm m A b a lo cv → a % 4 = 0 → lo % 4 = 0 → 292058824704 ≤ a → a + lo + 64 ≤ 292326211584 → NoCol a ∧ NoCol (a + 4) ∧ NoCol (a + lo) ∧ NoCol (a + (lo + 4)) → SrcAt C f nnm m' A' b' a lo cv := fun {a lo cv} h a4 l4 h1 h2 ⟨n1, n2, n3, n4⟩ => by
    obtain ⟨c, o, w, x, x1, x2, x3, x4⟩ := h
    exact ⟨c, o, w, cvK x, (rd (by omega) (by omega) (by omega) n1).trans x1, (rd (by omega) (by omega) (by omega) n3).trans x2, (rd (by omega) (by omega) (by omega) n4).trans x3, (rd (by omega) (by omega) (by omega) n2).trans x4⟩
  have idK : ∀ {a : Nat} {n : Name}, IdAt C f nnm m a n → a % 4 = 0 → 292058824704 ≤ a → a < 292863082496 → NoCol a → IdAt C f nnm m' a n := fun ⟨i, i1, i2, i3⟩ a4 h1 h2 h3 => ⟨i, i1, i2, (rd a4 h1 h2 h3).trans i3⟩
  refine ⟨(o8 _ (by decide) (by decide)).trans h.nt, (o8 _ (by decide) (by decide)).trans h.nc, (o8 _ (by decide) (by decide)).trans h.nr, (o8 _ (by decide) (by decide)).trans h.rl, ntl, ncl, nrl, rll, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨cv, caps, e, h1⟩ := h.ty i hi
    exact ⟨cv, caps, e, atK h1 (by omega) rfl (by omega) (by omega) (by unfold NoCol; omega)⟩
  · obtain ⟨cv, nP, nF, T, e, h1, h2, h3, h4, h5, h6⟩ := h.ct i hi
    exact ⟨cv, nP, nF, T, e, atK h1 (by omega) rfl (by omega) (by omega) (by unfold NoCol; omega), (rd (by omega) (by omega) (by omega) (by unfold NoCol; omega)).trans h2, h3, (rd (by omega) (by omega) (by omega) (by unfold NoCol; omega)).trans h4, h5, idK h6 (by omega) (by omega) (by omega) (by unfold NoCol; omega)⟩
  · obtain ⟨cv, nP, nM, nN, nI, isK, rules, r0, e, h1, a1, a2, a3, a4, b1, b2, b3, b4, c1, c2, c3, c4, h2⟩ := h.rc i hi
    have r4 : ∀ {o : Nat} {v : W}, o % 4 = 0 → o < 60 → ld32 C m (nw (292059873280 + 64 * i + o)) = some v → ld32 C m' (nw (292059873280 + 64 * i + o)) = some v := fun h1 h2 h3 => (rd (by omega) (by omega) (by omega) (by unfold NoCol; omega)).trans h3
    refine ⟨cv, nP, nM, nN, nI, isK, rules, r0, e, atK h1 (by omega) rfl (by omega) (by omega) (by unfold NoCol; omega), r4 rfl (by decide) a1, r4 rfl (by decide) a2, r4 rfl (by decide) a3, r4 rfl (by decide) a4, b1, b2, b3, b4, r4 rfl (by decide) c1, r4 rfl (by decide) c2, r4 rfl (by decide) c3, c4, fun x hx => ?_⟩
    have r := h2 x hx
    exact ⟨idK r.ctor (by omega) (by omega) (by omega) (by unfold NoCol; omega), (rd (by omega) (by omega) (by omega) (by unfold NoCol; omega)).trans r.nf, r.nfl, r.rhs.imp fun w ⟨w1, w2⟩ => ⟨(rd (by omega) (by omega) (by omega) (by unfold NoCol; omega)).trans w1, hd _ _ w2⟩, r.plain⟩

theorem SrcBlk.keep {f : Nat → Name} {nnm : Nat} {m m' : W → W} {A A' : Atoms} {b b' : Nat} {ts cs rs : List ConstantInfo} {N : Nat} (h : SrcBlk C f nnm m A b ts cs rs N) (hd : ∀ w e, Den C m A b w e → Den C m' A' b' w e)
    (o : ∀ q : W, 292057776128 ≤ q.toNat → q.toNat < 292863082496 → m' q = m q) : SrcBlk C f nnm m' A' b' ts cs rs N :=
  h.keep4 hd (fun q h1 h2 => o q h1 (by omega)) fun q h4 h1 h2 _ => Memo.ld32_congr h4 (o _ (by have := align8_toNat q; omega) (by have := align8_toNat q; omega))

theorem BlE.lps_nil {B : BlE} (h : B.tys.length = 0) : B.lps = [] := by
  have : B.tys = [] := List.eq_nil_of_length_eq_zero h
  unfold BlE.lps BlE.tv; rw [this]; rfl

/-- The names of the rows stay, without a type too. -/
theorem NmB.lt' {G : Gx σ C X} {x : Kx V G g0 s} {pl : Nat} {B : BlE} (h : NmB C s.mem G.nnm B) (ht : x.Tab pl B) {k : Nat} {Z S : W → Prop} {y : Kx V G g0 s'} (hl : x.Lt k Z S y) (hS : ∀ b, S b → ¬ StA pl b) : NmB C s'.mem G.nnm B := by
  by_cases h0 : 0 < B.tys.length
  · exact h.lt ht h0 hl hS
  have hnc := ht.ncl
  refine ⟨fun i hi => absurd (Nat.lt_of_le_of_lt (Nat.zero_le _) hi) h0, fun i hi w hw => h.ct i hi w (.trans ?_ hw), fun o ho j hj => ?_⟩
  · have hb : StA pl (rwC i + 0) := .inr (.inr (.inl ⟨i, 0, by omega, .inl ⟨by omega, rfl⟩, (row_num (T := 292066164736) (i := i) (o := 0) (.inr (.inr rfl)) (by omega) (fun q => absurd rfl q) (by decide)).1⟩))
    exact (hl.hw _ hb.num.1 hb.num.2.1 fun q => hS _ q hb).symm
  · rw [BlE.lps_nil (by omega)] at hj; exact absurd hj (Nat.not_lt_zero _)

/-- **What `ind_check` starts from**: the arrays hold the block and the tables of the driver are there. -/
structure Kx.Ci (x : Kx V (R.gx env) g0 s) (pl : Nat) (B : BlE) (iw : W) : Prop where
  of : x.Of
  tab : x.Tab pl B
  im : x.Im fun _ _ => 0
  pl : s.mem 292057776160 = nw pl
  ctl : x.CtL B
  s0 : x.S0
  nmb : NmB C s.mem R.nnm B
  xt : x.Xt B iw
  nme : NmE C s.mem R.f R.nnm (B.block.map (·.name))
  len : B.block.length ≤ 2 ^ 20
  src : ∃ ts cs rs N, B.block = ts ++ cs ++ rs ∧ SrcBlk C R.f R.nnm s.mem x.Q.fs.atoms x.Q.B ts cs rs N

/-- It stays, up to the end of the check for the pinned blocks. -/
theorem Kx.Ci.move {x : Kx V (R.gx env) g0 s} {pl : Nat} {B : BlE} {iw : W} (h : x.Ci pl B iw) {y : Kx V (R.gx env) g0 s'} {k : Nat} {Z : W → Prop} (l : x.Le k Z y) (hZ : ∀ q, Z q → ScZ q) : y.Ci pl B iw := by
  have zt : ∀ q, Z q → ¬ TbA q := fun q hq c => by have := hZ q hq; unfold ScZ at this; unfold TbA at c; omega
  have lt : x.Lt k Z (fun _ => False) y := l.lt zt
  have ps : ∀ q : W, 292057776128 ≤ q.toNat → q.toNat < 294075236352 → (q.toNat < 292057776696 ∨ 292058824704 ≤ q.toNat) → s'.mem q = s.mem q := fun q h1 h2 h3 => l.ps q (by unfold Pst; omega) fun hq => by have := hZ q hq; unfold ScZ at this; omega
  refine ⟨h.of.move l, l.tab h.tab fun q hq => ⟨zt q hq, fun c => ?_⟩, l.im h.im fun q hq c => ?_, (ps _ (by decide) (by decide) (by decide)).trans h.pl, h.ctl.move' lt h.tab.ncl, l.s0 (fun q => absurd (hZ _ q) (by unfold ScZ; decide)) h.s0,
    h.nmb.lt' h.tab lt fun _ q => q.elim, h.xt.le h.tab l fun q hq => ⟨fun c => ?_, fun c => ?_, zt q hq⟩, h.nme.keep (by rw [List.length_map]; exact h.len) fun q h1 h2 => ps q (by omega) h2 (by omega), h.len, ?_⟩
  · have hq := hZ q hq; rcases c with rfl | rfl | rfl | rfl | rfl <;> (revert hq; unfold ScZ; decide)
  · have hq := hZ q hq; have := ownIm c; unfold ScZ at hq; omega
  · have hq := hZ q hq; unfold ScZ at hq
    rcases c with c | rfl | c
    · have := ownIa c; omega
    · revert hq; decide
    · omega
  · have hq := hZ q hq; subst c; revert hq; unfold ScZ; decide
  · obtain ⟨ts, cs, rs, N, e, h1⟩ := h.src
    exact ⟨ts, cs, rs, N, e, h1.keep4 (fun _ _ => l.den) (fun q h1 h2 => ps q h1 (by omega) (by omega)) fun q h4 h1 h2 _ => Memo.ld32_congr h4 (ps _ (by have := align8_toNat q; omega) (by have := align8_toNat q; omega) (by have := align8_toNat q; omega))⟩

/-- At the declared types the shape with telescopes is the block's shape. -/
theorem BlE.shc_decl (B : BlE) (ns : List Nat) : B.shc ns (B.tys.map (·.ty)) = B.shp ns := by
  have e : (List.range B.tys.length).map (fun i => B.mbr ns i (cvZ (B.tys.map (·.ty)) i)) = (B.shp ns).members := List.map_congr_left fun i hi => by
    have hi := List.mem_range.1 hi
    have e : cvZ (B.tys.map (·.ty)) i = (B.tv i).type := by
      unfold cvZ; rw [B.tv_at hi, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
    unfold BlE.mbr; rw [e]
  unfold BlE.shc; rw [e]

/-- **A step of the fold**: the block is checked, or, when another process checks it (`rk`), only stored. -/
def BkO (V : Type w) [ConLeche.SetTheory V] (rk : W) (env : Env) (g : State) (D : Declaration) (env' : Env) (g' : State) : Prop :=
  (∃ L, NM.L2.Oth2 V env g D env' g' L) ∨ (rk ≠ 0 ∧ StoD V env g D env' g')

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **`ind_store`**: the constants and the tables of a block that another process checks. -/
theorem Kx.indStore (x : Kx V (R.gx env) g0 s) {pl : Nat} {B : BlE} {iw : W} (h : x.Ci pl B iw) (hof : OfI env) (hinj : ∀ i j, R.f i = R.f j → i = j) (hS : StoOk env (.indDecl B.block B.np)) :
    wp (Nm.l_ind_store C) (fun _ s' => ∃ env' g', StoD V env g0 (.indDecl B.block B.np) env' g' ∧ Iv3 R env' g' s' ∧ SameF s.ffi s'.ffi ∧ ∀ q, Kp3 q → s'.mem q = s.mem q) X s := by
  obtain ⟨-, syn, wf⟩ := hS
  dsimp only [Nm.l_ind_store, Nm.s_ind_store]
  refine wp_retS (wp_seqS (wp_call ?_))
  -- the block is read
  have hd := h.move (x.le_dec (k := 0) (Z := NoW)) fun _ q => q.elim
  rw [Fd_ind_read_block R.hctx]
  refine (x.dec.rdBlk hd.tab hd.im hd.pl hd.ctl hd.s0 hd.of.wc hd.nmb hd.xt).imp ?_ fun _ _ _ q => wp_throw q
  rintro _ s1 ⟨x1, ns, l1, rd⟩
  refine wp_pure ?_
  have hnt := rd.ph.tab.ntl
  have nIm : ∀ {a : W}, a = 292057776232 ∨ a = 292057776248 → ¬ ImW a := fun {a} ha k => by have := ownIm k; rcases ha with rfl | rfl <;> (revert this; decide)
  have nIa : ∀ {a : W}, a = 292057776232 ∨ a = 292057776248 → ¬ IaW a := fun {a} ha k => by
    rcases ha with rfl | rfl <;>
    · rcases k with k | k | k
      · have := ownIa k; revert this; decide
      · revert k; decide
      · revert k; decide
  have nPh : ∀ {a : W}, a = 292057776232 ∨ a = 292057776248 → ¬ PhK a ∧ ¬ TbA a := fun {a} ha => by rcases ha with rfl | rfl <;> (unfold PhK TbC LpZ ElZ TbA; decide)
  -- the block's sort is not asked for
  obtain ⟨e2, x2, l2, t2⟩ := x1.wcel (a := 292057776232) 0 (by decide) (by decide)
  refine wp_upd e2 (wp_seqS (wp_call ?_))
  have l2' : x1.Le x1.top (fun q => q = 292057776232 ∨ q = 292057776248) x2 := (l2 x1.top).mono (Nat.le_refl _) fun _ => .inl
  have p2 : x2.Phb pl B ns := rd.ph.le l2' fun q hq => nPh hq
  have d2 := x2.le_dec (k := x2.top) (Z := NoW)
  have mn2 : x2.Nma ((upd1 s1.mem 292057776232 0) 292057776272) B.names := by rw [upd1_ne _ _ (by decide)]; exact l2'.nma rd.mn (Nat.le_refl _)
  rw [Fd_ind_block_is_rec R.hctx]
  refine ((p2.no d2).isRec (cv := B.tys.map (·.ty)) (d2.nma mn2 (Nat.le_refl _))).imp ?_ fun _ _ _ q => wp_throw q
  rintro w s3 ⟨rfl, x3, l3, t3⟩
  obtain ⟨e4, x4, l4, t4⟩ := x3.wcel (a := 292057776248) (obw (blockIsRec (B.shc ns (B.tys.map (·.ty))))) (by decide) (by decide)
  refine wp_upd e4 (wp_pure (wp_seqS (wp_call ?_)))
  have l23 : x2.Le x2.top NoW x3 := d2.trans (l3 x2.top) (Nat.le_refl _)
  have l34 : x3.Le x3.top (fun q => q = 292057776232 ∨ q = 292057776248) x4 := (l4 x3.top).mono (Nat.le_refl _) fun _ => .inr
  have l14 : x1.Le x1.top (fun q => q = 292057776232 ∨ q = 292057776248) x4 := (l2'.trans l23.no l2'.top).trans l34 (Nat.le_trans l2'.top l23.top)
  have d4 := x4.le_dec (k := x4.top) (Z := NoW)
  have p4 : x4.dec.Phb pl B ns := (rd.ph.le l14 fun q hq => nPh hq).no d4
  -- the preparation
  rw [Fd_ind_prep R.hctx]
  have c4 : (upd1 s3.mem 292057776248 (obw (blockIsRec (B.shc ns (B.tys.map (·.ty)))))) 292057776232 = 0 := by
    rw [upd1_ne _ _ (by decide), l23.ps _ (by unfold Pst; decide) fun q => q.elim]; exact upd1_self s1.mem 292057776232 0
  refine (p4.prep (cv := B.tys.map (·.ty)) (s0 := .succ .zero) (ir := blockIsRec (B.shc ns (B.tys.map (·.ty)))) c4 (by exact upd1_self s3.mem 292057776248 (obw (blockIsRec (B.shc ns (B.tys.map (·.ty))))))).imp ?_ fun _ _ _ q => wp_throw q
  rintro _ s5 ⟨x5, l5, prs⟩
  refine wp_pure (wp_seqS (wp_call ?_))
  have l15 : x1.Le x1.top (fun q => (q = 292057776232 ∨ q = 292057776248) ∨ PrA q) x5.dec := ((l14.mono (Nat.le_refl _) fun _ => .inl).trans ((d4.no.trans l5 (Nat.le_refl _)).mono (Nat.le_refl _) fun _ => .inr) l14.top).trans x5.le_dec (Nat.le_trans l14.top (Nat.le_trans d4.top l5.top))
  have nIm' : ∀ q, (q = 292057776232 ∨ q = 292057776248) ∨ PrA q → ¬ ImW q := fun q hq => hq.elim nIm fun q1 k => by have := ownIm k; unfold PrA at q1; omega
  have nIa' : ∀ q, (q = 292057776232 ∨ q = 292057776248) ∨ PrA q → ¬ IaW q := fun q hq => hq.elim nIa fun q1 k => by
    unfold PrA at q1
    rcases k with k | rfl | k
    · have := ownIa k; omega
    · revert q1; decide
    · omega
  have d5 := x5.le_dec (k := x5.top) (Z := NoW)
  have p5 : x5.dec.Phb pl B ns := rd.ph.le l15 fun q hq => hq.elim nPh fun q1 => ⟨q1.phk, q1.tb⟩
  have lx : x.Le 0 (fun q => CkZ q ∨ ((q = 292057776232 ∨ q = 292057776248) ∨ PrA q)) x5.dec := (((x.le_dec (k := 0)).trans l1 (Nat.le_refl _)).mono (Nat.le_refl _) fun _ => .inl).trans (l15.mono (Nat.zero_le _) fun _ => .inr) (Nat.le_refl _)
  -- the constants and the tables are those of the declaration
  have es := B.shc_decl ns
  have dc : declConstants (.indDecl B.block B.np) = blockConstants ((B.shc ns (B.tys.map (·.ty))).withSort (.succ .zero)) := by
    rw [consts_withSort, es]; simp only [declConstants, rd.rd]
  obtain ⟨T, hT⟩ : ∃ T, blockTables ((B.shc ns (B.tys.map (·.ty))).withSort (.succ .zero)) ((B.shc ns (B.tys.map (·.ty))).withSort (.succ .zero)).projMembers = some T :=
    tabs_some _ ((B.shc ns (B.tys.map (·.ty))).withSort (.succ .zero)).members 0 fun j ms h1 h2 c hc => by
      have hj : j < B.tys.length := by have := (List.getElem?_eq_some_iff.1 h1).1; simpa [BlE.shc, BlockShape.withSort] using this
      rw [mbr_get hj] at h1
      obtain rfl := Option.some.inj h1
      rw [Nat.zero_add] at h2
      rcases (prs.mb j hj).tbs with h3 | h3
      · rw [h3] at h2; exact nomatch h2
      · exact h3 c hc
  have dt : declTables (.indDecl B.block B.np) = T := by
    simp only [declTables, rd.rd]; rw [← es, ← tables_withSort _ (.succ .zero), hT]; rfl
  have tn : ∀ t ∈ declTables (.indDecl B.block B.np), t.structName ∈ (declConstants (.indDecl B.block B.np)).map (·.name) := fun t h => (ConLeche.Cached.declTables_sublist (.indDecl B.block B.np)).subset (List.mem_map_of_mem h)
  have ofi : OfI (env.pushDelta (declConstants (.indDecl B.block B.np)) (declTables (.indDecl B.block B.np))) := hof.push (by rw [dc]; exact blockConstants_noDefn _) syn.fresh tn
  -- they are stored
  have prs' : x5.dec.PrS B ns (B.tys.map (·.ty)) ((B.shc ns (B.tys.map (·.ty))).withSort (.succ .zero)) (blockIsRec ((B.shc ns (B.tys.map (·.ty))).withSort (.succ .zero))) :=
    ⟨fun i hi => (prs.mb i hi).move (by omega) d5 (Nat.le_refl _) fun _ q => q.elim, prs.rc⟩
  have fr := syn.fresh; have nd := syn.nodup
  rw [dc] at fr nd
  rw [dc, dt] at wf ofi
  have al5 : AlsR C s5.dec.mem x5.dec.Q.fs.atoms.name env := by rw [l15.q.name]; exact rd.xt.al.move R.hA fun q hq => l15.ps q hq.pst.1 fun k => nIa' q k hq
  refine (Kx.install (G := R.gx env) p5 rfl prs' hT nd fr wf ofi al5).imp ?_ fun _ _ _ q => wp_throw q
  intro _ s6 hd6
  have oy : x5.dec.Of := h.of.move lx
  have iv := oy.iv3 ⟨_, l15.im rd.im nIm'⟩ (l15.nt rd.xt.nt) hinj ofi hd6
  have num : ∀ q, InA q → q.toNat = 68719476848 ∨ q.toNat = 68719477984 ∨ (68719476752 ≤ q.toNat ∧ q.toNat < 68719476832) ∨ (68719480832 ≤ q.toNat ∧ q.toNat < 68719481152) ∨ (86973087744 ≤ q.toNat ∧ q.toNat < 105226698752) ∨
      (153545080832 ≤ q.toNat ∧ q.toNat < 171798691840) ∨ (68719482688 ≤ q.toNat ∧ q.toNat < 68719482752) ∨ (227769581568 ≤ q.toNat ∧ q.toNat < 227903799296) ∨ q.toNat = 68719478624 ∨ (293399953408 ≤ q.toNat ∧ q.toNat < 293668388864) := fun q hq => by
    rcases hq with c | c | c
    · unfold InsV at c; omega
    · have := llnm c; omega
    · rcases c with c | rfl | c
      · have := ownIa c; omega
      · decide
      · omega
  refine wp_pure (wp_pure (X := X) ⟨_, x5.dec.g, ⟨⟨_, _, x5.dec.qp⟩, ?_⟩, iv, lx.q.ffi.trans hd6.1, fun q hq => (hd6.2.1 q fun c => by have := num q c; unfold Kp3 at hq; omega).trans (lx.kp q hq)⟩)
  have := syn; rw [dc, dt] at this; exact this

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **`ind_check`.** -/
theorem Kx.indCheck (x : Kx V (R.gx env) g0 s) {pl : Nat} {B : BlE} {iw : W} (h : x.Ci pl B iw) (hh : MdAt V env g0) (hof : OfI env) (hinj : ∀ i j, R.f i = R.f j → i = j)
    (hfv : ∀ r ∈ B.rcs, r.ty.hasFvar = false)
    (hS : s.mem 68719484768 ≠ 0 → StoOk env (.indDecl B.block B.np)) :
    wp (Nm.l_ind_check C nmsP (nw B.block.length)) (fun _ s' => ∃ env' g', BkO V (s.mem 68719484768) env g0 (.indDecl B.block B.np) env' g' ∧ Iv3 R env' g' s' ∧ SameF s.ffi s'.ffi ∧ ∀ q, Kp3 q → s'.mem q = s.mem q) X s := by
  have hl : (B.block.map (·.name)).length ≤ 2 ^ 20 := by rw [List.length_map]; exact h.len
  have ntl := h.tab.ntl; have ncl := h.tab.ncl
  dsimp only [Nm.l_ind_check, Nm.s_ind_check]
  -- another process checks the block
  refine wp_ev (a := s.mem 68719484768) (glb R.hA _ _ (by decide) (by decide) (by decide)) (wp_retS ?_)
  refine wp_seqS (wp_ite (fun c => wp_seqS (wp_call ?_)) fun _ => wp_pure ?_)
  · rw [Fd_ind_store R.hctx]
    refine (x.dec.indStore (h.move (x.le_dec (k := 0) (Z := NoW)) fun _ q => q.elim) hof hinj (hS c)).imp ?_ fun _ _ _ q => wp_throw q
    rintro _ s1 ⟨env', g', a1, a2, a3, a4⟩
    exact wp_pure (wp_pure (X := X) ⟨env', g', .inr ⟨c, a1⟩, a2, a3, a4⟩)
  refine show wp _ _ _ _ from wp_seqS ?_
  have hd := h.move (x.le_dec (k := 0) (Z := NoW)) fun _ q => q.elim
  have key := x.dec.declBegin (R.gy env) hd.of.par hd.of.wc (ns := B.block.map (·.name)) (by rw [show x.dec.Q.fs.atoms.name = R.f from h.of.nam]; exact h.nme) hl
  rw [List.length_map] at key
  refine wp_call (key.imp ?_ fun _ _ _ q => wp_throw q)
  rintro _ s1 ⟨x1, l1, t1, str⟩
  have l1 : ∀ k, x.Le k NoW x1 := fun k => x.le_dec.trans (l1 k) (Nat.le_refl _)
  have h1 := h.move (l1 0) fun _ q => q.elim
  refine wp_pure ?_
  refine wp_ev (a := nw B.tys.length) ((glb R.hA _ _ (by decide) (by decide) (by decide)).trans (congrArg some h1.tab.nt)) (wp_ev (a := nw B.cts.length) ((glb R.hA _ _ (by decide) (by decide) (by decide)).trans (congrArg some h1.tab.nc)) ?_)
  refine wp_ev (a := s1.mem 292057776168) (glb R.hA _ _ (by decide) (by decide) (by decide)) (wp_popS ?_)
  generalize s1.mem 292057776168 = np0
  refine wp_seqI (fun vs s2 => (∃ b, vs = [b, nw B.cts.length, nw B.tys.length, nmsP, nw B.block.length]) ∧ s2.mem = s1.mem ∧ s2.ffi = s1.ffi) ?_ ?_
  · refine wp_popS (wp_seqI (fun vs s2 => (∃ a b, vs = [a, b, nw B.cts.length, nw B.tys.length, nmsP, nw B.block.length]) ∧ s2.mem = s1.mem ∧ s2.ffi = s1.ffi) ?_ ?_)
    · refine wp_for (fun i vs s2 => (∃ b, vs = [nw i, b, nw B.cts.length, nw B.tys.length, nmsP, nw B.block.length]) ∧ s2.mem = s1.mem ∧ s2.ffi = s1.ffi) B.tys.length (by omega) ?_ ?_ ?_ ⟨⟨_, rfl⟩, rfl, rfl⟩
      · rintro i vs s2 ⟨⟨b, rfl⟩, -⟩; rfl
      · rintro i vs s2 hi ⟨⟨b, rfl⟩, m2, f2⟩
        obtain ⟨w, w1, w2⟩ := (h1.tab.ty i hi).ty
        refine wp_ev (a := w) ((congrArg (fun m => ld32 C m (rwT i + 4)) m2).trans w1) ?_
        refine wp_call (((x1.still m2 f2).dec.dec.piSort (N := w) (t := B.tys[i].ty) ((x1.le_still (k := 0) (Z := NoW) m2 f2).den w2)).imp (fun v s3 ⟨_, m3, f3⟩ => ?_) fun _ _ _ q => wp_throw q)
        refine wp_popS (wp_seqI (fun vs s4 => vs = [v, nw i, b, nw B.cts.length, nw B.tys.length, nmsP, nw B.block.length] ∧ s4 = s3) ?_ ?_)
        · exact wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun _ => wp_ite (fun _ => wp_throw (R.hE _ _)) fun _ => wp_pure ⟨rfl, rfl⟩
        · rintro _ s4 ⟨rfl, rfl⟩
          exact wp_pure (X := X) ⟨⟨b, by show [nw i + 1, _, _, _, _, _] = _; rw [nwPl1]⟩, m3.trans m2, f3.trans f2⟩
      · rintro vs s2 ⟨⟨b, rfl⟩, m2, f2⟩; exact ⟨⟨_, _, rfl⟩, m2, f2⟩
    · rintro _ s2 ⟨⟨a, b, rfl⟩, m2, f2⟩
      refine wp_for (fun i vs s2 => (∃ b, vs = [nw i, b, nw B.cts.length, nw B.tys.length, nmsP, nw B.block.length]) ∧ s2.mem = s1.mem ∧ s2.ffi = s1.ffi) B.cts.length (by omega) ?_ ?_ ?_ ⟨⟨_, rfl⟩, m2, f2⟩
      · rintro i vs s2 ⟨⟨b, rfl⟩, -⟩; rfl
      · rintro i vs s2 hi ⟨⟨b, rfl⟩, m2, f2⟩
        obtain ⟨w1, w2⟩ := (h1.tab.ct i hi).np
        refine wp_ev (a := nw B.cts[i].np) ((congrArg (fun m => ld32 C m (rwC i + 12)) m2).trans w1) (wp_ite (fun _ => wp_throw (R.hE _ _)) fun _ => ?_)
        exact wp_pure ⟨⟨b, by show [nw i + 1, _, _, _, _, _] = _; rw [nwPl1]⟩, m2, f2⟩
      · rintro vs s2 ⟨⟨b, rfl⟩, m2, f2⟩; exact ⟨⟨_, rfl⟩, m2, f2⟩
  rintro _ s2 ⟨⟨b, rfl⟩, m2, f2⟩
  let x2 := (x1.still m2 f2).dec
  have l2 : ∀ k, x1.Le k NoW x2 := fun k => (x1.le_still m2 f2).trans (Kx.le_dec _) (Nat.le_refl _)
  have h2 : x2.Ci pl B iw := h1.move (l2 0) fun _ q => q.elim
  -- the pinned blocks
  obtain ⟨ts, cs, rs, N, e, src⟩ := h2.src
  have key2 := x2.basisNames h2.of.wc h2.of.pin.nblk h2.of.pbs (ts := ts) (cs := cs) (rs := rs) (N := N) (ns := B.block.map (·.name)) (by rw [show x2.Q.fs.atoms.name = R.f from h2.of.nam]; exact src)
    (by rw [show x2.Q.fs.atoms.name = R.f from h2.of.nam]; exact h2.nme) (by rw [e])
  rw [List.length_map, ← e] at key2
  refine wp_seqS (wp_call ?_)
  rw [show Fd (σ := σ) C Nm.prog (nm [112, 107, 95, 98, 97, 115, 105, 115, 95, 110, 97, 109, 101, 115]) _ = _ from Fd_pk_basis_names R.hctx _ _]
  refine key2.imp ?_ fun _ _ _ q => wp_throw q
  rintro _ s3 ⟨x3, l3, hb⟩
  refine wp_pure (wp_seqS (wp_call ?_))
  have h3 : x3.dec.Ci pl B iw := h2.move (l3.trans x3.le_dec l3.top) fun _ q => q
  -- the block is read
  rw [Fd_ind_read_block R.hctx]
  refine (x3.dec.rdBlk h3.tab h3.im h3.pl h3.ctl h3.s0 h3.of.wc h3.nmb h3.xt).imp ?_ fun _ _ _ q => wp_throw q
  rintro _ s4 ⟨x4, ns, l4, rd⟩
  refine wp_pure (wp_seqS (wp_call ?_))
  rw [Fd_ind_check_block R.hctx]
  have l24 : x2.Le 0 (fun q => ScZ q ∨ CkZ q) x4 := ((l3.trans x3.le_dec l3.top).mono (Nat.zero_le _) fun _ => .inl).trans (l4.mono (Nat.le_refl _) fun _ => .inr) (Nat.le_refl _)
  have d4 : x4.Le x4.top NoW x4.dec := x4.le_dec
  have pst : ∀ q : W, 294071042048 ≤ q.toNat → q.toNat < 294075236352 → Pst q ∧ ¬ (ScZ q ∨ CkZ q) := fun q h1 h2 => ⟨by unfold Pst; omega, fun c => by
    rcases c with c | c | c
    · unfold ScZ at c; omega
    · have := ownIm c; omega
    · omega⟩
  have key4 : wp (Nm.l_ind_check_block C) (fun _ s5 => ∃ env' g' L P, Iv3 R env' g' s5 ∧ QP2 V env g0 g' L P ∧ ((stringName ∈ B.block.map (·.name) → strGateOk env' = true) → SemStep V env (.indDecl B.block B.np) env' P) ∧
      SameF s.ffi s5.ffi ∧ (∀ q, Kp3 q → s5.mem q = s.mem q) ∧ NmE C s5.mem R.f R.nnm (B.block.map (·.name))) X s4.dec := by
    refine x4.dec.checkBlk (rd.ph.no d4) (d4.nma rd.mn (Nat.le_refl _)) (d4.im rd.im fun _ q => q.elim) (rd.xt.le rd.ph.tab d4 fun _ q => q.elim) (R.gy env) hfv rd.nr0 ?_
    intro s5 y cv tv s0 sl0 sl cls Ms st0 st fl n Er Rl l5 hcv S hrr hP him hnt
    obtain ⟨m, hoff, hcov, hN, hm⟩ := hh _ _ _ y.qp
    obtain ⟨T, hT, wf, ofi, fin⟩ := blkOut S hcv hrr rd.rd hb hof m hoff hcov hN (hP m hm).2
    refine ⟨T, hT, wf, ofi, fun s6 hd => ?_⟩
    have l25 : x2.Le 0 (fun q => ScZ q ∨ CkZ q) y := (l24.trans (x4.le_dec (k := 0)) (Nat.le_refl _)).trans (l5.mono (Nat.le_refl _) fun _ => .inr) (Nat.le_refl _)
    have lx : x.Le 0 (fun q => ScZ q ∨ CkZ q) y := ((l1 0).trans (l2 0) (Nat.le_refl _)).no.trans l25 (Nat.le_refl _)
    have oy : y.Of := h2.of.move l25
    have num : ∀ q, InA q → q.toNat = 68719476848 ∨ q.toNat = 68719477984 ∨ (68719476752 ≤ q.toNat ∧ q.toNat < 68719476832) ∨ (68719480832 ≤ q.toNat ∧ q.toNat < 68719481152) ∨ (86973087744 ≤ q.toNat ∧ q.toNat < 105226698752) ∨
        (153545080832 ≤ q.toNat ∧ q.toNat < 171798691840) ∨ (68719482688 ≤ q.toNat ∧ q.toNat < 68719482752) ∨ (227769581568 ≤ q.toNat ∧ q.toNat < 227903799296) ∨ q.toNat = 68719478624 ∨ (293399953408 ≤ q.toNat ∧ q.toNat < 293668388864) := fun q hq => by
      rcases hq with c | c | c
      · unfold InsV at c; omega
      · have := llnm c; omega
      · rcases c with c | rfl | c
        · have := ownIa c; omega
        · decide
        · omega
    refine ⟨_, y.g, y.sg, y.P, oy.iv3 him hnt hinj ofi hd, y.qp, fin y.P fun m hm => ⟨(hP m hm).2, fun q => str m ((l2 0).p m (l24.p m (hP m hm).1)) q⟩, lx.q.ffi.trans hd.1,
      fun q hq => (hd.2.1 q fun c => by have := num q c; unfold Kp3 at hq; omega).trans (lx.kp q hq), ?_⟩
    exact h2.nme.keep hl fun q q1 q2 => (hd.2.1 q fun c => by have := num q c; omega).trans (l25.ps q (pst q q1 q2).1 (pst q q1 q2).2)
  refine key4.imp ?_ fun _ _ _ q => wp_throw q
  rintro _ s5 ⟨env', g', L, P, iv, qp, st, f5, k5, nm5⟩
  refine wp_pure (wp_seqS (wp_call ?_))
  have iv' : Iv3 R env' g' s5.dec := iv.same rfl rfl
  have nm6 : NmE C s5.dec.mem R.f R.nnm (B.block.map fun c => c.name) := nm5
  have key5 := Iv3.declEnd V iv' (ns := B.block.map fun c => c.name) (Q := fun _ s6 => ∃ env' g', BkO V (s.mem 68719484768) env g0 (.indDecl B.block B.np) env' g' ∧ Iv3 R env' g' s6 ∧ SameF s.ffi s6.ffi ∧ ∀ q, Kp3 q → s6.mem q = s.mem q) nm6 hl
    fun s6 i6 f6 m6 g6 => ⟨env', g', .inl ⟨L, P, qp, st g6⟩, i6, by rw [f6]; exact f5, fun q hq => (m6 q fun c => by revert hq; rcases c with rfl | rfl | rfl <;> (unfold Kp3; decide)).trans (k5 q hq)⟩
  rw [List.length_map] at key5
  refine key5.imp ?_ fun _ _ _ q => wp_throw q
  rintro _ s6 h6
  exact wp_pure (wp_pure (X := X) h6)
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.Of.pbs
#print axioms ConPanqueque.Lift.Front.Kx.Of.par
#print axioms ConPanqueque.Lift.Front.Kx.Le.kp
#print axioms ConPanqueque.Lift.Front.SrcBlk.keep
#print axioms ConPanqueque.Lift.Front.Kx.Ci.move
#print axioms ConPanqueque.Lift.Front.Kx.indStore
#print axioms ConPanqueque.Lift.Front.Kx.indCheck
