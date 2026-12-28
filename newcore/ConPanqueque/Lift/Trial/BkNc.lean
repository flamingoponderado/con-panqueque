import ConPanqueque.Lift.Trial.BkFl

/-!
# Trial: the context of the positivity walk

**`Kx.Phw.nestCtx`**: `ind_nest_ctx` leaves the parameters, the holes of the members and their images (`Kx.Nc`), and
whether the frames of containers are bounded.  **`BlE.nestCtxRun`**: that is `blockNestCtx`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The type of the hole of the member `i`. -/
def hlT (tv cv : List Expr) (i : Nat) : Expr := (instPisWith tv (cvZ cv i)).getD (.sort .zero)

/-- The hole of the member `i`. -/
def hlF (np : Nat) (tv cv : List Expr) (i : Nat) : Expr := .fvar (np + i) (hlT tv cv i)

/-- What it stands for. -/
def BlE.imF (B : BlE) (tv : List Expr) (i : Nat) : Expr := Expr.mkAppN (.const (B.tv i).name (B.lps.map .param)) tv

def BlE.hls (B : BlE) (tv cv : List Expr) : List Expr := (List.range B.tys.length).map (hlF B.np tv cv)
def BlE.ims (B : BlE) (tv : List Expr) : List Expr := (List.range B.tys.length).map (B.imF tv)

theorem BlE.hls_len (B : BlE) (tv cv : List Expr) : (B.hls tv cv).length = B.tys.length := by simp [BlE.hls]
theorem BlE.ims_len (B : BlE) (tv : List Expr) : (B.ims tv).length = B.tys.length := by simp [BlE.ims]

/-- **The context of the walk.** -/
def BlE.nctx (B : BlE) (ns : List Nat) (cv tv : List Expr) (s0 : Level) (f : Name → Option ConstantInfo) : NestCtx := ((B.shc ns cv).withSort s0).nestCtx tv f

theorem mapM_opt {α β : Type} {f : α → Option β} {g : α → β} : ∀ {l : List α}, (∀ a ∈ l, f a = some (g a)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by rw [List.mapM_cons, h a List.mem_cons_self, mapM_opt fun a' ha => h a' (List.mem_cons_of_mem _ ha)]; rfl

/-- **The run of `blockNestCtx`.** -/
theorem BlE.nestCtxRun {B : BlE} {ns : List Nat} {cv tv : List Expr} {s0 : Level} (f : Name → Option ConstantInfo) (h0 : 0 < B.tys.length) {R : Expr} (ho : openPisAtFvars B.np (cvZ cv 0) 0 = some (tv, R)) (hi : ∀ i, i < B.tys.length → (instPisWith tv (cvZ cv i)).isSome = true) :
    blockNestCtx (m := CheckM) ((B.shc ns cv).withSort s0) f = .ok (B.nctx ns cv tv s0 f, B.hls tv cv) := by
  have e1 : ((B.shc ns cv).withSort s0).formers = (List.range B.tys.length).map fun i => { B.tv i with type := cvZ cv i } := by
    show List.map _ (List.map _ _) = _
    rw [List.map_map]; rfl
  have e2 : ((B.shc ns cv).withSort s0).formers.head? = some { B.tv 0 with type := cvZ cv 0 } := by
    rw [e1, List.head?_map, show (List.range B.tys.length).head? = some 0 by obtain ⟨n, e⟩ : ∃ n, B.tys.length = n + 1 := ⟨B.tys.length - 1, by omega⟩; rw [e, List.range_succ_eq_map]; rfl]; rfl
  have e3 : nestHoles (B.nctx ns cv tv s0 f) = some (B.hls tv cv) := by
    unfold nestHoles
    have en : (B.nctx ns cv tv s0 f).names.length = B.tys.length := by
      show (List.map _ (List.map _ _)).length = _; simp
    rw [en]
    refine mapM_opt fun i hi' => ?_
    have hi' := List.mem_range.1 hi'
    have ef : (B.nctx ns cv tv s0 f).formers[i]? = some { B.tv i with type := cvZ cv i } := by
      show ((B.shc ns cv).withSort s0).formers[i]? = _
      rw [e1, List.getElem?_map, List.getElem?_range hi']; rfl
    rw [ef]
    show (instPisWith tv (cvZ cv i)).map _ = some (Expr.fvar _ ((instPisWith tv (cvZ cv i)).getD _))
    obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 (hi i hi')
    rw [hT]; rfl
  have e4 : openPisAtFvars ((B.shc ns cv).withSort s0).nP (cvZ cv 0) 0 = some (tv, R) := ho
  have e5 : nestHoles (((B.shc ns cv).withSort s0).nestCtx tv f) = some (B.hls tv cv) := e3
  unfold blockNestCtx
  rw [e2]
  simp only [unwrapOr, e4, e5, bind, Except.bind, pure, Except.pure]
  rfl

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat} {F : Name → Nat → W} {cv : List Expr} {p : W} {cap : Nat} {es : List QE} {b : Nat}

/-- Going on from a state of which only `P` is kept. -/
theorem Kx.wp_gen {α : Type} {P : (s : St σ) → Kx V G g0 s → Prop} (c : Kx V G g0 s) (hP : P s c) {pm : PM σ α} {Q : α → St σ → Prop} (H : ∀ (s : St σ) (c : Kx V G g0 s), P s c → wp pm Q X s) : wp pm Q X s := H s c hP

/-- The cells of the context. -/
def NcZ (q : W) : Prop := q = 292057776280 ∨ q = 292057776288 ∨ q = 292057776296 ∨ q = 292057776304

theorem NcZ.phw {q : W} (h : NcZ q) : ¬ PhC q ∧ ¬ ImW q ∧ ¬ TbA q ∧ ¬ MpC q := by
  unfold NcZ at h
  refine ⟨?_, fun a => ?_, ?_, ?_⟩
  · rcases h with rfl | rfl | rfl | rfl <;> (unfold PhC TbC LpZ ElZ TlC; decide)
  · have := ownIm a; rcases h with rfl | rfl | rfl | rfl <;> revert this <;> decide
  · rcases h with rfl | rfl | rfl | rfl <;> (unfold TbA; decide)
  · rcases h with rfl | rfl | rfl | rfl <;> (unfold MpC MpA; decide)

/-- **The arrays of the context.** -/
structure Kx.Nc (x : Kx V G g0 s) (B : BlE) (ns : List Nat) (cv tv : List Expr) (s0 : Level) (b : Nat) : Prop where
  op : ∃ R, openPisAtFvars B.np (cvZ cv 0) 0 = some (tv, R)
  ins : ∀ i, i < B.tys.length → (instPisWith tv (cvZ cv i)).isSome = true
  pr : ∃ a : W, s.mem 292057776280 = a ∧ b ≤ a.toNat ∧ x.Ts a tv
  ho : ∃ a : W, s.mem 292057776288 = a ∧ b ≤ a.toNat ∧ x.Ts a (B.hls tv cv)
  im : ∃ a : W, s.mem 292057776296 = a ∧ b ≤ a.toNat ∧ x.Ts a (B.ims tv)
  bd : s.mem 292057776304 = if ((B.shc ns cv).withSort s0).boundedProp = true then 1 else 0
  np : B.np < 65536
  pb : x.Buf (s.mem 292057776280) tv.length

theorem Kx.Nc.move {x : Kx V G g0 s} {y : Kx V G g0 s'} {tv : List Expr} {s0 : Level} (h : x.Nc B ns cv tv s0 b) (b8 : b % 8 = 0) {Z S : W → Prop} (hl : x.Lw b Z S y) (hZ : ∀ q, Z q → ¬ NcZ q) : y.Nc B ns cv tv s0 b := by
  have c : ∀ q, Pst q → ¬ TbA q → NcZ q → s'.mem q = s.mem q := fun q q1 q2 q3 => hl.lt.cel q1 q2 fun z => hZ q z q3
  have c1 := c 292057776280 (by unfold Pst; decide) (by unfold TbA; decide) (.inl rfl)
  have c2 := c 292057776288 (by unfold Pst; decide) (by unfold TbA; decide) (.inr (.inl rfl))
  have c3 := c 292057776296 (by unfold Pst; decide) (by unfold TbA; decide) (.inr (.inr (.inl rfl)))
  have c4 := c 292057776304 (by unfold Pst; decide) (by unfold TbA; decide) (.inr (.inr (.inr rfl)))
  exact ⟨h.op, h.ins, h.pr.imp fun a q => ⟨c1.trans q.1, q.2.1, hl.ts b8 q.2.2 q.2.1⟩, h.ho.imp fun a q => ⟨c2.trans q.1, q.2.1, hl.ts b8 q.2.2 q.2.1⟩, h.im.imp fun a q => ⟨c3.trans q.1, q.2.1, hl.ts b8 q.2.2 q.2.1⟩, c4.trans h.bd, h.np, by rw [c1]; exact ⟨h.pb.1, h.pb.2.1, Nat.le_trans h.pb.2.2 hl.lt.top⟩⟩

/-- `xo_fvar`, with the bound that it checks. -/
theorem Kx.xfvarB (x : Kx V G g0 s) {i : Nat} (hi : i < 2 ^ 40) {b : W} {T : Expr} (h : x.D b T) : wp (Nm.l_xo_fvar C (nw i) b) (fun w s' => i < 65536 ∧ x.Ret NoW (IsN (.fvar i T)) w s') X s := by
  dsimp only [Nm.l_xo_fvar, Nm.s_xo_fvar]
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun h1 => wp_retS ?_
  have h1 : i < 65536 := by
    refine Nat.lt_of_not_le fun q => h1 (BitVec.le_def.2 ?_)
    unfold nw; rw [BitVec.toNat_ofNat, show (65536 : W).toNat = 65536 from rfl]; omega
  rw [Fd_ndmk G.hctx]
  exact x.call (x.dec.fvar (by omega) ((x.le_dec (k := 0) (Z := NoW)).den h)) fun w s2 y y1 y2 => wp_pure ⟨h1, y, y1, y2⟩

theorem and1_lsb (w : W) : w &&& 1 = 0 ↔ w.getLsbD 0 = false := by
  constructor
  · intro h
    have := congrArg (fun v : W => v.getLsbD 0) h
    simpa using this
  · intro h
    refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    by_cases q : i = 0
    · subst q; rw [BitVec.getLsbD_and, h]; rfl
    · simp [q]

/-- The variables of a telescope. -/
theorem opn_vars {np : Nat} {T R : Expr} {tv : List Expr} (h : openPisAtFvars np T 0 = some (tv, R)) : tv.length = np ∧ ∀ t ∈ tv, t.looseBVarsBounded 0 = true := by
  refine ⟨ConLeche.Verify.openPisAtFvars_length _ h, fun t ht => ?_⟩
  obtain ⟨j, hj⟩ := List.getElem?_of_mem ht
  obtain ⟨T, q⟩ := (ConLeche.Model.openPisAtFvars_vars _ h).2 j t hj
  rw [q]; rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **`ind_nest_ctx`.** -/
theorem Kx.Phw.nestCtx {x : Kx V G g0 s} (h : x.Phw pl B ns F cv p cap es b) {s0 : Level} (hp : s.mem 292057776232 = if Level.isEquiv s0 .zero = true then 1 else 0) :
    wp (Nm.l_ind_nest_ctx C) (fun _ s' => ∃ (y : Kx V G g0 s') (tv : List Expr), x.Lw b NcZ NoW y ∧ y.Phw pl B ns F cv p cap es b ∧ (QlK s.mem → QlK s'.mem) ∧ y.Nc B ns cv tv s0 b) X s := by
  have hnt := h.ph.tab.ntl
  have hnt0 := h.ph.nt0
  have hnp := h.ph.tab.npl
  have hcl := h.ph.cvl
  have b8 := h.mp.b8
  have dm : ∀ (m : W → W) (a : W), 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0 → ld64 C m a = some (m a) := fun m a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  have cvE : ∀ {i} (hi : i < B.tys.length), cv[i]'(hcl ▸ hi) = cvZ cv i := fun {i} hi => getDE _
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  dsimp only [Nm.l_ind_nest_ctx, Nm.s_ind_nest_ctx]
  refine wp_ev ((dm _ _ (by decide)).trans (congrArg some h.ph.tab.nt)) (wp_ev ((dm _ _ (by decide)).trans (congrArg some h.ph.tab.np)) (wp_retS ?_))
  show wp (PM.call (Fd C Nm.prog _ [nw 0]) _ _) _ _ _
  rw [Fd_memPar G.hctx]
  have xd : x.Le x.top NoW x.dec := x.le_dec
  refine wp_call (((h.no xd).par (i := 0) hnt0).imp (fun pv s1 ⟨a, a1, a2, a3, a4⟩ => wp_ite (fun _ => wp_throw (G.hE _ _)) fun pv0 => ?_) fun _ _ _ q => wp_throw q)
  obtain ⟨-, hbp, hp40, tv, R, o1, o2, o5⟩ := a4.resolve_left fun q => pv0 q.1
  rw [cvE hnt0] at o1
  obtain ⟨hlv, tcl⟩ := opn_vars o1
  have xa : x.Lw b NoW NoW a := ((xd.ltN).lw (Nat.le_refl _)).trans a1
  have a3 : QlK s.mem → QlK s1.mem := a3
  obtain ⟨q1, c, c1, c2⟩ := a.wcel (a := 292057776280) pv (by decide) (by decide)
  have ac : a.Le a.top NcZ c := (c1 _).mono (Nat.le_refl _) fun _ => .inl
  have hc := a2.le ac fun _ hq => hq.phw
  have nql : ∀ q, NcZ q → q ≠ 292057776672 ∧ q ≠ 292057776680 ∧ ¬ LpZ q := fun q hq => ⟨fun e => hq.phw.2.2.2 (.inr (.inl e)), fun e => hq.phw.2.2.2 (.inr (.inr e)), fun e => hq.phw.1 (.inr (.inl e))⟩
  have c3 : QlK s.mem → QlK (upd1 s1.mem 292057776280 pv) := fun q => QlK.no (s' := (⟨upd1 s1.mem 292057776280 pv, s1.clock, s1.ffi⟩ : St σ)) (x := a) (y := c) (a3 q) ac nql
  have c4 := ac.ts o2 (Nat.le_refl _)
  have c5 := upd1_self s1.mem 292057776280 pv
  refine wp_upd q1 (wp_popS (Kx.wp_gen (P := fun s2 c => a.Le a.top NcZ c ∧ c.Phw pl B ns F cv p cap es b ∧ (QlK s.mem → QlK s2.mem) ∧ c.Ts pv tv ∧ s2.mem 292057776280 = pv) c ⟨ac, hc, c3, c4, c5⟩ ?_))
  clear c1 c2 ac hc c3 c4 c5 c q1
  rintro s2 c ⟨ac, hc, c3, c4, c5⟩
  show wp (PM.call (Nm.l_xalloc C ((nw B.tys.length + 1) <<< (2 : Nat))) _ _) _ _ _
  rw [e1]
  refine wp_call ((c.dec.room (n := B.tys.length + 1) (by omega)).imp (fun hw s3 ⟨d, d1, d2, d3⟩ => wp_popS ?_) fun _ _ _ q => wp_throw q)
  refine wp_call ((d.dec.room (n := B.tys.length + 1) (by omega)).imp (fun iw s4 ⟨e, f1, f2, f3⟩ => wp_popS (wp_seqS ?_)) fun _ _ _ q => wp_throw q)
  have d2 : hw.toNat = c.top := d2
  have f2 : iw.toNat = d.top := f2
  have cd : c.Le c.top NoW d := c.le_dec.trans d1 (Nat.le_refl _)
  have de : d.Le d.top NoW e := d.le_dec.trans f1 (Nat.le_refl _)
  have ce : c.Le c.top NoW e := cd.trans de cd.top
  have hd3 := d3.2.2
  have hcb : b ≤ c.top := hc.mp.bt
  have hct := cd.top
  have hc8 := c.t8; have hd8 := d.t8
  have heh := e.th
  have hd3 : hw.toNat + 4 * (B.tys.length + 1) ≤ d.top := hd3
  have hf3 : iw.toNat + 4 * (B.tys.length + 1) ≤ e.top := f3.2.2
  have hcl0 := c.tl
  refine wp_count (a := 0) (b := 5) (n := B.tys.length) (by omega) (fun i vs s5 => i ≤ B.tys.length ∧ ∃ z : Kx V G g0 s5, vs = [nw i, iw, hw, pv, nw B.np, nw B.tys.length] ∧ c.Le c.top NoW z ∧ e.top ≤ z.top ∧
      z.Fil hw (B.tys.length + 1) (fun j => j < i) (hlF B.np tv cv) ∧ z.Fil iw (B.tys.length + 1) (fun j => j < i) (B.imF tv) ∧ (∀ j, j < i → (instPisWith tv (cvZ cv j)).isSome = true) ∧ (0 < i → B.np < 65536))
    (fun i vs s2 ⟨h1, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0)
    ⟨Nat.zero_le _, e, rfl, ce, Nat.le_refl _, .start (de.buf d3) fun j _ q => absurd q (Nat.not_lt_zero _), .start f3 fun j _ q => absurd q (Nat.not_lt_zero _), fun _ q => absurd q (Nat.not_lt_zero _), fun q => absurd q (Nat.lt_irrefl 0)⟩
  · rintro i vs s5 hi ⟨-, z, rfl, z1, z2, z3, z4, z5, -⟩
    have zd : z.Le z.top NoW z.dec.dec := z.le_dec.trans z.dec.le_dec (Nat.le_refl _)
    have cz := z1.trans zd z1.top
    have hz := hc.no cz
    obtain ⟨ty, t1, t2⟩ := hz.ph.cv i (hcl ▸ hi)
    rw [cvE hi] at t2
    refine wp_ev t1 ?_
    show wp (PM.call (Fd C Nm.prog _ [nw B.np, ty, pv, 0]) _ _) _ _ _
    rw [Fd_ix_inst_pis G.hctx]
    have hip := z.dec.dec.instPis (as := tv) (by omega) tcl (N := ty) (args := pv) (out := 0) t2 (cz.ts c4 (Nat.le_refl _)) (.inl rfl) (fun q => absurd rfl q) (k := z.top) (.inl rfl) (Nat.le_refl _)
    rw [hlv] at hip
    refine wp_call (hip.imp (fun r s6 ⟨u, u1, u2⟩ => wp_ite (fun _ => wp_throw (G.hE _ _)) fun r0 => wp_popS ?_) fun _ _ _ q => wp_throw q)
    obtain ⟨-, ds, T, g1, -, g2, -⟩ := u2.resolve_left fun q => r0 q.1
    have hT : instPisWith tv (cvZ cv i) = some T := by rw [NM.Blk.instMax_with, g1]; rfl
    have hhT : hlT tv cv i = T := by unfold hlT; rw [hT]; rfl
    have zu : z.Le z.top NoW u := zd.trans u1 (Nat.le_refl _)
    show wp (PM.call (Fd C Nm.prog _ [nw B.np + nw i, r]) _ _) _ _ _
    rw [nwA, Fd_xo_fvar G.hctx]
    refine wp_call ((u.dec.xfvarB (i := B.np + i) (by omega) ((u.le_dec (k := 0) (Z := NoW)).den g2)).imp (fun hn s7 ⟨np6, v, v1, v2⟩ => ?_) fun _ _ _ q => wp_throw q)
    have uv : u.Le u.top NoW v := u.le_dec.trans v1 (Nat.le_refl _)
    have zv := zu.trans uv zu.top
    have v2 : v.D hn (hlF B.np tv cv i) := by unfold hlF; rw [hhT]; exact v2
    obtain ⟨m1, k1, k2, a5, k3, k4, k5⟩ := (z3.move zv (Nat.le_refl _)).put (j := i) (by omega) v2 (Z := NoW)
    refine wp_upd k1 ?_
    have va : v.Le c.top NoW a5 := k3.mono (by omega) fun _ q => q
    have ca : c.Le c.top NoW a5 := (z1.trans zv z1.top).trans va (Nat.le_refl _)
    have ha := hc.no ca
    have im1 : a5.Fil iw (B.tys.length + 1) (fun j => j < i) (B.imF tv) := (z4.move zv (Nat.le_refl _)).keep va fun j hj => k2 _ (by have := ad4_toNat (p := iw) (i := j) (by omega); omega) fun q => by
      have := congrArg BitVec.toNat q
      rw [ad4_toNat (by omega), ad4_toNat (by omega)] at this; omega
    obtain ⟨nw1, n1, n2, -⟩ := (ha.ph.tab.ty i hi).nm
    refine wp_ev n1 (wp_ev (dm _ _ (by decide)) (wp_popS ?_))
    show wp (PM.call (Fd C Nm.prog _ [3, nw1, _, 0]) _ _) _ _ _
    rw [Fd_ndmk G.hctx]
    refine wp_call ((a5.dec.const ((a5.le_dec (k := 0) (Z := NoW)).nm n2) ((a5.le_dec (k := 0) (Z := NoW)).lvs ha.ph.lps.lsv)).imp (fun hd s8 ⟨a6, l1, l2⟩ => wp_popS ?_) fun _ _ _ q => wp_throw q)
    have a56 : a5.Le a5.top NoW a6 := a5.le_dec.trans l1 (Nat.le_refl _)
    have c6 := ca.trans a56 ca.top
    show wp (PM.call (Fd C Nm.prog _ [hd, pv, nw B.np]) _ _) _ _ _
    rw [Fd_xo_apps' G.hctx, ← hlv]
    refine wp_call ((a6.dec.apps ((a6.le_dec (k := 0) (Z := NoW)).den l2) ((c6.trans a6.le_dec c6.top).ts c4 (Nat.le_refl _)) (by omega)).imp (fun im s9 ⟨a7, o3, o4⟩ => ?_) fun _ _ _ q => wp_throw q)
    have a67 : a6.Le a6.top NoW a7 := a6.le_dec.trans o3 (Nat.le_refl _)
    have a57 := a56.trans a67 a56.top
    have o4 : a7.D im (B.imF tv i) := by
      show a7.D im (Expr.mkAppN (.const (B.tv i).name _) tv)
      rw [BlE.tv_at hi]; exact o4
    obtain ⟨m2, k6, k7, a8, k8, k9, k10⟩ := (im1.move a57 (Nat.le_refl _)).put (j := i) (by omega) o4 (Z := NoW)
    refine wp_upd k6 (wp_pure ?_)
    have a78 : a7.Le c.top NoW a8 := k8.mono (by omega) fun _ q => q
    have c7 := ca.trans a57 ca.top
    have tz : z.top ≤ a8.top := by
      have t1 : z.top ≤ v.top := zv.top
      have t2 : a5.top ≤ a7.top := a57.top
      omega
    refine ⟨hi, a8, by show [nw i + 1, _, _, _, _, _] = _; rw [e1], c7.trans a78 (Nat.le_refl _), by omega, ?_, ?_, fun j hj => ?_, fun _ => by omega⟩
    · refine (((k5.move a57 (Nat.le_refl _)).keep a78 fun j hj => k7 _ (by have := ad4_toNat (p := hw) (i := j) (by omega); omega) fun q => ?_)).re fun j _ hj => ⟨?_, by rw [hlv]⟩
      · have := congrArg BitVec.toNat q
        rw [ad4_toNat (by omega), ad4_toNat (by omega)] at this; omega
      · show j < i ∨ j = i
        omega
    · refine k10.re fun j _ hj => ⟨?_, rfl⟩
      show j < i ∨ j = i
      omega
    · by_cases q : j = i
      · subst q; rw [hT]; rfl
      · exact z5 j (by omega)
  rintro vs s5 ⟨-, z, rfl, z1, z2, z3, z4, z5, z0⟩
  show wp _ _ _ _
  have hz := hc.no z1
  have lh : z.Ts hw (B.hls tv cv) := z3.ts (by rw [BlE.hls_len]; omega) (fun j hj => by rwa [BlE.hls_len] at hj) fun j hj => by simp [BlE.hls]
  have li : z.Ts iw (B.ims tv) := z4.ts (by rw [BlE.ims_len]; omega) (fun j hj => by rwa [BlE.ims_len] at hj) fun j hj => by simp [BlE.ims]
  obtain ⟨q2, z6, r1, r2⟩ := z.wcel (a := 292057776288) hw (by decide) (by decide)
  refine wp_upd q2 ?_
  obtain ⟨q3, z7, r3, r4⟩ := z6.wcel (a := 292057776296) iw (by decide) (by decide)
  refine wp_upd q3 ?_
  obtain ⟨q4, z8, r5, r6⟩ := z7.wcel (a := 292057776304) 0 (by decide) (by decide)
  refine wp_upd q4 ?_
  have zz : z.Le z.top NcZ z8 := (((r1 _).mono (Nat.le_refl _) fun _ q => .inr (.inl q)).trans ((r3 z.top).mono (Nat.le_refl _) fun _ q => .inr (.inr (.inl q))) (Nat.le_refl _)).trans ((r5 z.top).mono (Nat.le_refl _) fun _ q => .inr (.inr (.inr q))) (Nat.le_refl _)
  have h8 := hz.le zz fun _ hq => hq.phw
  have g1 : (upd1 (upd1 (upd1 s5.mem 292057776288 hw) 292057776296 iw) 292057776304 0 : W → W) 292057776280 = pv := by
    rw [upd1_ne _ _ (by decide), upd1_ne _ _ (by decide), upd1_ne _ _ (by decide), z1.ps _ (by unfold Pst; decide) id]; exact c5
  have g2 : (upd1 (upd1 (upd1 s5.mem 292057776288 hw) 292057776296 iw) 292057776304 0 : W → W) 292057776288 = hw := by
    rw [upd1_ne _ _ (by decide), upd1_ne _ _ (by decide), upd1_self]
  have g3 : (upd1 (upd1 (upd1 s5.mem 292057776288 hw) 292057776296 iw) 292057776304 0 : W → W) 292057776296 = iw := by
    rw [upd1_ne _ _ (by decide), upd1_self]
  have g4 := upd1_self (upd1 (upd1 s5.mem 292057776288 hw) 292057776296 iw) 292057776304 0
  have ql : QlK s.mem → QlK (upd1 (upd1 (upd1 s5.mem 292057776288 hw) 292057776296 iw) 292057776304 0) := fun q =>
    QlK.no (s' := (⟨upd1 (upd1 (upd1 s5.mem 292057776288 hw) 292057776296 iw) 292057776304 0, s5.clock, s5.ffi⟩ : St σ)) (x := z) (y := z8) ((c3 q).no z1 fun _ q => q.elim) zz nql
  have cz8 : c.Le c.top NcZ z8 := z1.no.trans zz z1.top
  have xz : x.Lw b NcZ NoW z8 := ((xa.mono (fun _ q => q.elim) fun _ q => q).trans ((ac.lt fun q hq => hq.phw.2.2.1).lw (Nat.le_refl _))).trans ((cz8.lt fun q hq => hq.phw.2.2.1).lw (Nat.le_refl _))
  have hp8 : (upd1 (upd1 (upd1 s5.mem 292057776288 hw) 292057776296 iw) 292057776304 0 : W → W) 292057776232 = if Level.isEquiv s0 .zero = true then 1 else 0 := by
    rw [← hp]; exact xz.lt.cel (q := 292057776232) (by unfold Pst; decide) (by unfold TbA; decide) (by unfold NcZ; decide)
  have hT := zz.ts li (Nat.le_refl _)
  have hH := zz.ts lh (Nat.le_refl _)
  have hP := cz8.ts c4 (Nat.le_refl _)
  refine Kx.wp_gen (P := fun s6 z8 => x.Lw b NcZ NoW z8 ∧ z8.Phw pl B ns F cv p cap es b ∧ (QlK s.mem → QlK s6.mem) ∧ s6.mem 292057776232 = (if Level.isEquiv s0 .zero = true then 1 else 0) ∧ z8.Ts iw (B.ims tv) ∧ z8.Ts hw (B.hls tv cv) ∧ z8.Ts pv tv ∧
    s6.mem 292057776280 = pv ∧ s6.mem 292057776288 = hw ∧ s6.mem 292057776296 = iw ∧ s6.mem 292057776304 = 0 ∧ a.top ≤ z8.top) z8 ⟨xz, h8, ql, hp8, hT, hH, hP, g1, g2, g3, g4, Nat.le_trans ac.top cz8.top⟩ ?_
  clear xz h8 ql hp8 hT hH hP g1 g2 g3 g4 zz cz8 r1 r2 r3 r4 r5 r6 z8 q4 z7 q3 z6 q2
  rintro s6 z8 ⟨xz, h8, ql, hp8, hT, hH, hP, g1, g2, g3, g4, g5⟩
  have tail : ∀ {s7 : St σ} (y : Kx V G g0 s7), z8.Le z8.top NcZ y → (∀ q, q ≠ 292057776304 → NcZ q → s7.mem q = s6.mem q) → s7.mem 292057776304 = (if ((B.shc ns cv).withSort s0).boundedProp = true then 1 else 0) →
      ∃ (y : Kx V G g0 s7) (tv : List Expr), x.Lw b NcZ NoW y ∧ y.Phw pl B ns F cv p cap es b ∧ (QlK s.mem → QlK s7.mem) ∧ y.Nc B ns cv tv s0 b := fun {s7} y y1 y2 y3 =>
    ⟨y, tv, xz.trans ((y1.lt fun q hq => hq.phw.2.2.1).lw (Nat.le_refl _)), h8.le y1 fun _ hq => hq.phw, fun q => (ql q).no y1 nql, ⟨R, o1⟩, z5,
      ⟨pv, (y2 _ (by decide) (.inl rfl)).trans g1, hbp, y1.ts hP (Nat.le_refl _)⟩, ⟨hw, (y2 _ (by decide) (.inr (.inl rfl))).trans g2, by omega, y1.ts hH (Nat.le_refl _)⟩,
      ⟨iw, (y2 _ (by decide) (.inr (.inr (.inl rfl)))).trans g3, by omega, y1.ts hT (Nat.le_refl _)⟩, y3, z0 hnt0,
      by rw [(y2 _ (by decide) (.inl rfl)).trans g1]; exact ⟨o5.1, o5.2.1, Nat.le_trans o5.2.2 (Nat.le_trans g5 y1.top)⟩⟩
  have bp : ((B.shc ns cv).withSort s0).boundedProp = (Level.isEquiv s0 .zero && !B.elim.isSome && !(((B.shc ns cv).withSort s0).flagsAt 0).isImpredicative) := rfl
  refine wp_ev ((dm _ _ (by decide)).trans (congrArg some hp8)) (wp_seqS ?_)
  by_cases c1' : Level.isEquiv s0 .zero = true
  · rw [ite_eq_left c1']
    refine wp_ite (fun q => absurd q (by decide)) fun _ => wp_ev ((dm _ _ (by decide)).trans (congrArg some h8.ph.elm.lg)) ?_
    cases hl : B.elim.isSome with
    | true =>
      refine wp_ite (fun q => absurd q (by decide)) fun _ => wp_pure (wp_pure (tail z8 (.refl _) (fun _ _ _ => rfl) ?_))
      rw [bp, hl, Bool.not_true, Bool.and_false, Bool.false_and]; exact g4
    | false =>
      refine wp_ite (fun _ => ?_) fun q => absurd rfl q
      show wp (PM.call (Nm.l_ind_flags_at C (nw 0)) _ _) _ _ _
      refine z8.callR ((h8.no (z8.le_dec)).ph.phb.flagsAt (cv := cv) hnt0 (s0 := s0) hp8) fun f s7 z9 w1 w2 _ hf => ?_
      have em7 : ∀ q, NcZ q → s7.mem q = s6.mem q := fun q hq => (w1 0 NoW).ps q (by unfold NcZ at hq; rcases hq with rfl | rfl | rfl | rfl <;> (unfold Pst; decide)) id
      refine wp_ite (fun q => ?_) fun q => ?_
      · obtain ⟨q5, y, y1, y2⟩ := z9.wcel (a := 292057776304) 1 (by decide) (by decide)
        refine wp_upd q5 (wp_pure (wp_pure (tail y ((w1 _ NoW).no.trans ((y1 _).mono (Nat.le_refl _) fun _ q => .inr (.inr (.inr q))) (Nat.le_refl _)) (fun q q1 q2 => (upd1_ne (a := 292057776304) s7.mem 1 q1).trans (em7 q q2)) ?_)))
        rw [bp, hl, c1', ← hf.1.1, (and1_lsb f).1 q]
        exact upd1_self s7.mem 292057776304 1
      · refine wp_pure (wp_pure (tail z9 (w1 _ _) (fun q _ q2 => em7 q q2) ?_))
        have : f.getLsbD 0 = true := by
          cases e : f.getLsbD 0 with
          | true => rfl
          | false => exact absurd ((and1_lsb f).2 e) q
        rw [bp, hl, c1', ← hf.1.1, this]
        exact (em7 _ (.inr (.inr (.inr rfl)))).trans g4
  · rw [ite_eq_right c1']
    refine wp_ite (fun _ => wp_pure (wp_pure (tail z8 (.refl _) (fun _ _ _ => rfl) ?_))) fun q => absurd rfl q
    rw [bp, show Level.isEquiv s0 .zero = false by simpa using c1', Bool.false_and, Bool.false_and]; exact g4
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.Phw.nestCtx
#print axioms ConPanqueque.Lift.Front.BlE.nestCtxRun
