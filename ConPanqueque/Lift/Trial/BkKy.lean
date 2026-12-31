import ConPanqueque.Lift.Trial.BkKx

/-!
# Trial: `ind_gen_rec_check`

**`Kx.GnT`**: the tables of the generator, while the last loops write theirs.  **`Kx.genRecChk`**: `ind_gen_rec_check` is `genRecCheck` over the questions; its results stand in the two tables, and the recursors have joined the block's constants.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

/-- What the last loops write. -/
def TzZ (q : W) : Prop := PuZ q ∨ GnZ q

theorem TzZ.num {q : W} (h : TzZ q) : (68719482560 ≤ q.toNat ∧ q.toNat < 68719482624) ∨ (227098492928 ≤ q.toNat ∧ q.toNat < 227232710656) ∨ q.toNat = 292057776520 ∨ (292057776656 ≤ q.toNat ∧ q.toNat < 292057776696) ∨ (293802606592 ≤ q.toNat ∧ q.toNat < 293936824320) := by
  rcases h with (h | h) | h
  · unfold TlC at h; rcases h with rfl | rfl <;> decide
  · have := ownIm h; omega
  · have := h.far; omega

theorem GnZ.gz {q : W} (h : GnZ q) : GzZ q ∧ ¬ ImW q ∧ ¬ TlC q := by
  have n := h.far
  refine ⟨.inl (.inl ?_), fun k => by have := ownIm k; omega, fun k => ?_⟩
  · rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inl (by subst h; decide))
    · exact .inr (.inr (.inr (by omega)))
  · rcases k with k | k <;> (subst k; revert n; decide)

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat} {F F' : Name → Nat → W} {cv tv : List Expr} {p p' : W} {cap cap' : Nat} {es es' : List QE} {s0 : Level}
variable {b : Nat} {sl0 sl : List ClassSlot} {cls : List Nat} {Ms : List TargetMajor} {nb : Bool} {H : Nat → Prop} {st : NestState} {l : List NestKey} {t : Nat}
variable {ty : Nat → Expr} {el : Level} {PB PV : List Expr} {names : List Name} {tbl : List NestCtorNf} {Y : Nat → ClassCtor} {Ni : Nat → Nat × List (Nat × Nat)}

/-- Those cells are not in the block's table, nor the level parameters of the queries. -/
theorem TzZ.clp {q : W} (h : TzZ q) : ¬ TbA q ∧ q ≠ 292057776672 ∧ q ≠ 292057776680 := by
  refine ⟨fun k => ?_, ?_, ?_⟩
  · have := h.num; unfold TbA at k; omega
  · rintro rfl
    rcases h with (h | h) | h
    · unfold TlC at h; revert h; decide
    · have := ownIm h; revert this; decide
    · have := h.far; revert this; decide
  · rintro rfl
    rcases h with (h | h) | h
    · unfold TlC at h; revert h; decide
    · have := ownIm h; revert this; decide
    · have := h.far; revert this; decide

/-- **The tables of the generator.** -/
structure Kx.GnT (x : Kx V G g0 s) (Ms : List TargetMajor) (sl : List ClassSlot) (ty : Nat → Expr) (el : Level) (PB : List Expr) (cls : List Nat) (PV : List Expr) (names : List Name) (tv : List Expr) (tbl : List NestCtorNf) (Y : Nat → ClassCtor) (Ni : Nat → Nat × List (Nat × Nat)) : Prop where
  na : x.GnA Ms sl ty tv.length el PB cls
  pv : x.Ts (s.mem 292057776552) PV
  cg : x.CtG names tv tbl Ms sl (cB Ms Ms.length) Y Ni
  cl : cB Ms Ms.length < 2 ^ 20
  c16 : ∀ c, c < Ms.length → ld32 C s.mem (cxN c + 16) = some (nw (cB Ms c))

theorem Kx.GnT.mv {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.GnT Ms sl ty el PB cls PV names tv tbl Y Ni) {Z : W → Prop} (hl : x.Le x.top Z y) (hZ : ∀ q, Z q → TzZ q) : y.GnT Ms sl ty el PB cls PV names tv tbl Y Ni := by
  have c : ∀ q : W, 292057776128 ≤ q.toNat ∧ q.toNat < 292057776520 ∨ q.toNat = 292057776552 → s'.mem q = s.mem q := fun q hq => hl.ps _ (by unfold Pst; omega) fun z => by have := (hZ q z).num; omega
  obtain ⟨⟨⟨a1, a2, ⟨hi, n, a6⟩, a7, a8, a9, a10, a11⟩, ⟨b1, b2, b3⟩, ⟨lo, c1⟩, d1⟩, e1, e2, e3, e4⟩ := h
  refine ⟨⟨⟨hl.s0 (fun q => by have := (hZ _ q).num; revert this; decide) a1, by rw [c _ (.inl (by decide))]; exact hl.lv a2, ⟨hi, n, by rw [c _ (.inl (by decide))]; exact hl.msT (Nat.le_refl _) a6⟩, (c _ (.inl (by decide))).trans a7, a8, a9, a10, fun c' hc => ?_⟩,
    ⟨(c _ (.inl (by decide))).trans b1, b2, by rw [c _ (.inl (by decide))]; exact hl.ts b3 (Nat.le_refl _)⟩, ⟨lo, by rw [c _ (.inl (by decide))]; exact hl.slT (Nat.le_refl _) c1⟩, by rw [c _ (.inl (by decide))]; exact hl.wa d1 (Nat.le_refl _)⟩,
    by rw [c _ (.inr (by decide))]; exact hl.ts e1 (Nat.le_refl _), e2.keep (by omega) hl (Nat.le_refl _) fun q q1 q2 z => by have := (hZ q z).num; omega, e3, fun c' hc => (hl.cx16 (by omega) fun q hq z => by have := (hZ q z).num; omega).trans (e4 c' hc)⟩
  obtain ⟨w, w1, w2⟩ := a11 c' hc
  have e : (cxN c' + 24).toNat = 293668388864 + 32 * c' + 24 := cxN_nat (by omega) (by decide)
  exact ⟨w, (hl.half (by omega) (by omega) fun q z => by have := (hZ q z).num; omega).trans w1, hl.den w2⟩

/-- The names of the recursors, for the calls. -/
theorem Kx.GnB.rnm {x : Kx V G g0 s} (h : x.GnB pl B ns F cv p cap es tv s0 b sl0 sl cls Ms nb H st l t) : ∃ N : Nat → W, ∀ r, r < B.rcs.length → ld32 C s.mem (rwR r + 0) = some (N r) ∧ x.Nm (N r) (B.rcD r).nm ∧ (N r).toNat < 2 ^ 31 := by
  have ch : ∀ r, ∃ w, r < B.rcs.length → ld32 C s.mem (rwR r + 0) = some w ∧ x.Nm w (B.rcD r).nm ∧ w.toNat < 2 ^ 31 := fun r => by
    by_cases hr : r < B.rcs.length
    · obtain ⟨w, w1, w2, -⟩ := (h.ph.tab.rc r hr).nm
      rw [← BlE.rcD_eq hr] at w2
      refine ⟨w, fun _ => ⟨w1, w2, ?_⟩⟩
      obtain ⟨j, rfl, hj, -⟩ := w2
      rw [nw_toNat (by omega)]; omega
    · exact ⟨0, fun q => absurd q hr⟩
  exact ⟨fun r => Classical.choose (ch r), fun r hr => Classical.choose_spec (ch r) hr⟩

/-- **The results**: the generated types and rules in their tables. -/
structure Kx.GnO (x : Kx V G g0 s) (B : BlE) (Ms : List TargetMajor) (cls : List Nat) (Er : Nat → Expr) (Rl : Nat → Nat → Expr) : Prop where
  ty : ∀ r, r < B.rcs.length → ∃ w, ld32 C s.mem (rxN r) = some w ∧ x.D w (Er r)
  ru : ∀ r, r < B.rcs.length → ld32 C s.mem (rxN r + 8) = some (nw (oB Ms cls r)) ∧ oB Ms cls (r + 1) < 2 ^ 24 ∧ ∀ j, j < (Ms.getD (cls.getD r 0) default).ctors.length → ∃ w, ld32 C s.mem (glN (oB Ms cls r + j)) = some w ∧ x.D w (Rl r j)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
/-- **`ind_gen_rec_check` is `genRecCheck`.** -/
theorem Kx.genRecChk {x : Kx V G g0 s} (h : x.GnB pl B ns F cv p cap es tv s0 b sl0 sl cls Ms nb H st l t) (Yg : Gy G) (hN : x.Nt) (hC : x.NmC 292059873280 60 B.rcs.length fun r => (B.rcD r).lps) (h6 : ∀ n, F n 6 = 0) (h7 : ∀ n, F n 7 = 0) (h0 : ∀ n c, F n (16 + c) = 0)
    (hnd : B.names.Nodup) {tds : List (Nat × Expr)} (htd : tv = fvL tds) (hnl : tv.length < 65536) (hr0 : 0 < B.rcs.length) (hes : es.length < 2 ^ 27) :
    wp (Nm.l_ind_gen_rec_check C) (fun _ s' => ∃ (y : Kx V G g0 s') (F' : Name → Nat → W) (p' : W) (cap' : Nat) (Er : Nat → Expr) (Rl : Nat → Nat → Expr) (ty : Nat → Expr) (el : Level) (PB PV : List Expr) (Y : Nat → ClassCtor) (Ni : Nat → Nat × List (Nat × Nat)), x.Le x.top GzZ y ∧
      y.GnB pl B ns F' cv p' cap' (es ++ rcE B Er B.rcs.length) tv s0 b sl0 sl cls Ms nb H st l t ∧ y.GnT Ms sl ty el PB cls PV B.names tv st.ctorNfs.toList Y Ni ∧ y.GnO B Ms cls Er Rl ∧ CLp C s'.mem (B.rcs.length - 1) ∧ PB.length = tv.length + sl.length ∧
      (∀ r, r < B.rcs.length → ∀ e ∈ es, e.nm ≠ (B.rcD r).nm) ∧ ((List.range B.rcs.length).map fun r => (B.rcD r).nm).Nodup ∧ (allcN B.gm B.cts.length B.tys.length = List.range B.cts.length ∧ targetRecPins (m := CheckM) ((B.shc ns cv).withSort s0) B.block = .ok ()) ∧ (∀ r, r < B.rcs.length → CvS G.env (B.rcD r).nm (B.rcD r).lps (B.rcD r).ty) ∧
      (∀ r, r < B.rcs.length → RcC (B.rcD r).lps (Er r) ∧ (B.rcD r).rp = PB.length ∧ ∀ a ∈ B.lps, a ∈ (B.rcD r).lps) ∧ ∀ m, y.P m → x.P m ∧ (∀ r, r < B.rcs.length → CvQ G.env m.M (qC es) (qT es) (B.rcD r).lps (B.rcD r).ty) ∧ ∀ env', Stg (qC es) (qT es) G.env env' B.lps → EnvX G.env env' → (∀ r, r < B.rcs.length → env'.find? (B.rcD r).nm = none) → (∀ M ∈ Ms, M.pfvs = tv) →
        (∀ (i c : Nat) K ihs, sl[i]? = some (.minor c K ihs) → LnEnv env' K (Ms.getD c default).ctors) →
        genRecCheck (semOps V G.env m.M s0) (mkFEnv env') ((B.shc ns cv).withSort s0) nb tv st.ctorNfs.toList ⟨sl0, cls⟩ Ms B.block = .ok (outL B tv st.ctorNfs.toList Ms cls Er Rl) ∧ ∀ r, r < B.rcs.length → TyLane (semOps V G.env m.M s0) env' tv.length PB.length (Er r)) X s := by
  have hT := h.ph.tab
  have hnr := hT.nrl
  have hnp : B.np = tv.length := nwInj (by have := hT.npl; omega) (by omega) (hT.np.symm.trans h.rs.np)
  have xd := x.le_dec (k := x.top) (Z := NoW)
  have hk0 := h.ph.nt0
  have hcls : ∀ r, r < B.rcs.length → cls.getD r 0 < Ms.length := fun r hr => by
    have hr' : r < cls.length := by rw [h.ncl]; exact hr
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr']; exact h.cl.clb _ (List.getElem_mem hr')
  have pw : ∀ {q : W}, PuZ q → GzZ q := fun {q} z => z.elim (fun z => .inr (.inr z)) fun z => .inl (.inr z)
  have ntl : ∀ {q : W}, ImW q → ¬ TlC q := fun {q} z k => by have := ownIm z; rcases k with rfl | rfl <;> (revert this; decide)
  dsimp only [Nm.l_ind_gen_rec_check, Nm.s_ind_gen_rec_check]
  refine wp_ev (a := nw B.rcs.length) ((x.dm _ _ (by decide)).trans (congrArg some hT.nr)) (wp_retS (wp_seqS ?_))
  -- the names of the recursors
  have hd := h.no xd
  refine wp_call ((x.dec.recPins hd.ph (xd.nt hN) hd.rn.nm (hC.move (xd.lt (S := NoW) fun _ q => q.elim) (.inr (.inl rfl)) (by omega) (fun _ => hnr) ⟨by decide, by decide⟩ fun _ _ q => q) h7 hnd).imp (fun _ s1 ⟨a, F1, a1, a2, a3, a4, a5, a6, a7⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have xa : x.Le x.top ImW a := xd.no.trans a1 (Nat.le_refl _)
  have ha := h.mv (F' := F1) (p' := p) (cap' := cap) (es' := es) xa (fun q z => .inl (.inr z)) a2 (fun n => a3 n 1 (by decide)) (fun n => (a3 n 8 (by decide)).trans (h.ph.f8 n)) (h.ph.tl.move xa h.ph.tl.pl.2.2 fun q z => ntl z)
  -- the recursors of the stream
  refine wp_seqS (wp_popS ?_)
  refine Kx.strRecs ha.ph ha.rn Yg fun s2 e e1 e2 e3 e4 e5 => ?_
  have he := ha.lz e1 fun q z => z.gz
  have xe : x.Le x.top GzZ e := (xa.mono (Nat.le_refl _) fun q z => .inl (.inr z)).trans (e1.mono (Nat.le_refl _) fun q z => z.gz.1) xa.top
  have ce : CLp C s2.mem (B.rcs.length - 1) := e4 _ (by omega)
  have hlast : B.rcs.length - 1 < B.rcs.length := by omega
  have crs : ∀ q, RsI q → ¬ TbA q ∧ q ≠ 292057776672 ∧ q ≠ 292057776680 := fun q z => ⟨z.sep.1.2.1, z.sep.2.2.2.2⟩
  -- the guard, the entries, the constructors, the prefix
  refine show wp _ _ _ _ from wp_seqS ?_
  rw [Fd_ind_elim_guard G.hctx]
  refine he.guard fun _ s3 c c1 c2 => wp_pure (wp_seqS ?_)
  rw [Fd_ind_classes_nfs G.hctx]
  have hc := he.no c1
  refine hc.nfs (fun n => (a3 n 6 (by decide)).trans (h6 n)) fun _ s4 d d1 d2 d3 d4 => wp_pure (wp_seqS ?_)
  rw [Fd_ind_classes_ctors G.hctx]
  refine d2.ctors (fun n k => (mk6s_ne (by omega) n _).trans ((a3 n _ (by omega)).trans (h0 n k))) hnl d3 d4 fun _ s5 f F3 Y Ni f1 f2 f3 f4 f5 f6 => wp_pure (wp_seqS ?_)
  rw [Fd_ind_gen_prefix G.hctx]
  refine f2.pre hnl d3 f3 f4 f5 f6 htd rfl fun _ s6 g ty fts bs g1 g2 g3 g4 g5 g6 g7 => wp_pure (wp_seqS ?_)
  rw [Fd_ind_gen_pvars G.hctx]
  have hPl : (tv.map Expr.fvarTypeD ++ bs).length = tv.length + sl.length := by rw [List.length_append, List.length_map, g3.bl]
  refine g2.pva g4 g5 hPl fun _ s7 i i1 i2 i3 => wp_pure ?_
  have xi : x.Le x.top GzZ i := ((((xe.trans (c1.no) xe.top).trans (d1.mono (Nat.le_refl _) fun q z => .inl z) (Nat.le_trans xe.top c1.top)).trans (f1.mono (Nat.le_refl _) fun q z => .inl z) (Nat.le_trans (Nat.le_trans xe.top c1.top) d1.top)).trans (g1.mono (Nat.le_refl _) fun q z => z.gz.1)
    (Nat.le_trans (Nat.le_trans (Nat.le_trans xe.top c1.top) d1.top) f1.top)).trans (i1.mono (Nat.le_refl _) fun q z => .inl (.inl (.inr (.inr (.inl z))))) (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans xe.top c1.top) d1.top) f1.top) g1.top)
  have pi : ∀ m, i.P m → e.P m := fun m hm => c1.p m (d1.p m (f1.p m (g1.p m (i1.p m hm))))
  have ci : CLp C s7.mem (B.rcs.length - 1) := ((((ce.le (by omega) c1 fun q z => z.elim).le (by omega) d1 crs).le (by omega) f1 crs).le (by omega) g1 fun q z => crs q z.rs).le (by omega) i1 fun q z => crs q (.inl (.inr (.inr (.inl z))))
  generalize hel : structElimLevel ((B.shc ns cv).withSort s0).elim ((B.shc ns cv).withSort s0).large = el at *
  generalize hPB : tv.map Expr.fvarTypeD ++ bs = PB at *
  generalize hPV : tv ++ (List.range sl.length).map (slV tv.length) = PV at *
  have cc : ∀ q : W, Pst q → q ≠ 292057776552 → s7.mem q = s6.mem q := fun q q1 q2 => i1.ps q q1 q2
  have ti : i.GnT Ms sl ty el PB cls PV B.names tv st.ctorNfs.toList Y Ni := by
    obtain ⟨lo, -, j2⟩ := i2.cl.cr.slp
    obtain ⟨f', -, j3, j4⟩ := i2.cl.cr.rc
    refine ⟨⟨g4.mv i1 fun q z => ?_, ⟨(cc _ (by unfold Pst; decide) (by decide)).trans g5.rp, g5.lt, by rw [cc _ (by unfold Pst; decide) (by decide)]; exact i1.ts g5.cp (Nat.le_refl _)⟩, ⟨lo, j2⟩, j3.congr j4⟩, i3, g7.keep (by omega) i1 (Nat.le_refl _) fun q q1 q2 z => ?_, f4,
      fun c' hc' => (i1.cx16 (by omega) fun q hq z => ?_).trans (g6 c' hc')⟩
    · obtain rfl : q = _ := z; decide
    · obtain rfl : q = _ := z; revert q1; decide
    · obtain rfl : q = _ := z
      have : (292057776552 : W).toNat = 292057776552 := rfl
      omega
  have hF : GnF Ms sl ty tv.length el Y PB := by rw [← hPB]; exact g3.gnF h.cl.ihb h.cl.ok
  obtain ⟨lpp, nlp, Lp, q1, q2⟩ := i2.qb hlast ci
  have hnt := hT.ntl
  -- the generated types
  refine wp_seqS (wp_popS ?_)
  refine i.recLoop Yg q2 q1 ti.na hF i2.ph.tab i2.ph.tg (fun M hM t ht => by have := (h.cl.ok M hM).1 t ht; omega) h.ncl hcls fun s8 j Er j1 j2 j3 => ?_
  have hj := i2.lz j1 fun q z => z.gz
  have tj := ti.mv j1 fun q z => .inr z
  -- more room for the constants
  refine show wp _ _ _ _ from wp_seqS ?_
  have jd := j.le_dec (k := j.top) (Z := NoW)
  refine wp_call ((j.dec.qMore (hj.no jd).ph.tl (n := B.rcs.length) (by omega)).imp (fun _ s9 ⟨k, p2, k1, k2, k3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have k3 : p2.toNat = j.top := k3
  have jk : j.Le j.top TlC k := jd.no.trans k1 (Nat.le_refl _)
  have nTI : ∀ q, TlC q → ¬ ImW q := fun q z k => ntl k z
  have hk := hj.mv jk (fun q z => .inr (.inr z)) (jk.im hj.ph.im nTI) (fun _ => rfl) hj.ph.f8 k2
  have rxe : ∀ {s' : St σ} {y : Kx V G g0 s'}, j.Le j.top PuZ y → ∀ r, r < 16384 → ld32 C s'.mem (rxN r) = ld32 C s8.mem (rxN r) := fun {s' y} hl r hr => by
    have := rxN_nat (r := r) (by omega)
    exact hl.half (by omega) (by omega) fun q z hq => by have := z.far.2.2.2.1; omega
  -- the recursors join
  refine wp_seqS (wp_popS ?_)
  refine k.pushRecs k2 (Nat.le_refl _) hk.ph.im hk.ph.f8 hk.ph.tab (Er := Er) (fun r hr => ?_) fun s10 u F4 u1 u2 u3 u4 u5 u6 => ?_
  · obtain ⟨⟨w, w1, w2⟩, -⟩ := j2 r hr
    exact ⟨w, (rxe (jk.mono (Nat.le_refl _) fun _ => .inl) r (by omega)).trans w1, jk.den w2⟩
  have ju : j.Le j.top PuZ u := (jk.mono (Nat.le_refl _) fun _ => .inl).trans u1 (by omega)
  have hu := hj.mv ju (fun q z => pw z) u3 (fun n => u4 n 1 (by decide)) u5 u2
  have tu := tj.mv ju fun q z => .inl z
  -- the recursor of a class
  have ud := u.le_dec (k := u.top) (Z := NoW)
  have hud := hu.no ud
  have tud := tu.mv ud fun _ q => q.elim
  obtain ⟨N, n1⟩ := hud.rnm
  have hnc : Ms.length < 2 ^ 20 := d3
  refine wp_call ((u.dec.recOf (cls := cls) tud.na.rc (ncls := Ms.length) (by omega) hud.cl.nc (hud.ph.tab.nr.trans (by rw [h.ncl])) (by rw [h.ncl]; exact hnr) (fun r hr => hcls r (h.ncl ▸ hr)) (N := N) (fun r hr => ⟨(n1 r (h.ncl ▸ hr)).1, (n1 r (h.ncl ▸ hr)).2.2⟩)).imp
    (fun recof s11 ⟨v, v1, _, v3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have uv : u.Le u.top NoW v := ud.trans v1 (Nat.le_refl _)
  obtain ⟨o1, w, w1, _, _⟩ := v.st64 (Z := fun q => q = 292057776520) (k := v.top) (a := 292057776520) (v := 0) (by decide) (by unfold Pln Cel BvW; decide) (by unfold Arn; decide) fun _ => rfl
  refine wp_upd o1 (wp_popS (wp_seqS (wp_popS ?_)))
  have uw : u.Le u.top GnZ w := uv.no.trans (w1.mono (Nat.le_refl _) fun q z => .inr (.inl z)) uv.top
  have hw := hu.lz uw fun q z => z.gz
  have tw := tu.mv uw fun q z => .inr z
  have hff : ∀ t r, rfA cls cls.length 0 t = some r → r < B.rcs.length := fun t r e => by
    unfold rfA at e
    have := List.mem_range.1 (List.mem_of_mem_drop (List.mem_of_find?_eq_some e))
    rw [← h.ncl]; exact this
  have hR : w.RhS B PB Ms.length N (rfA cls cls.length 0) recof PV := by
    refine ⟨w1.wa v3 (Nat.le_refl _), fun t r _ e => ?_, tw.pv, ?_⟩
    · obtain ⟨-, m2, m3⟩ := n1 r (hff t r e)
      exact ⟨w1.nm (v1.nm m2), m3⟩
    · rw [← hPV, hPl, List.length_append, List.length_map, List.length_range]
  have hsl := h.cl.slb
  refine w.ruleLoop tw.na hw.ph.tab tw.cg f4 tw.c16 (by omega) hR (upd1_self s11.mem 292057776520 0) h.ncl hcls fun s13 z z1 z2 z3 => ?_
  refine show wp (PM.pure (SR.retv 0)) _ X _ from wp_pure (X := X) ?_
  -- the results
  have uz : u.Le u.top GnZ z := uw.trans z1 uw.top
  have jz : j.Le j.top (fun q => PuZ q ∨ GnZ q) z := (ju.mono (Nat.le_refl _) fun _ => .inl).trans (uz.mono (Nat.le_refl _) fun _ => .inr) ju.top
  have xj : x.Le x.top GzZ j := xi.trans (j1.mono (Nat.le_refl _) fun q z => z.gz.1) xi.top
  have xz : x.Le x.top GzZ z := xj.trans (jz.mono (Nat.le_refl _) fun q z => z.elim pw fun z => z.gz.1) xj.top
  have ch : ∀ r j', ∃ E, r < B.rcs.length → j' < (Ms.getD (cls.getD r 0) default).ctors.length → ∃ w', ld32 C s13.mem (glN (oB Ms cls r + j')) = some w' ∧ z.D w' E ∧
      RlC PB Ms tv.length (Ni (cB Ms (cls.getD r 0) + j')).1 (rhE (fun r => (B.rcD r).nm) (rfA cls cls.length 0) ((B.rcD r).lps.map .param) PV) (B.rcD r).lps (Y (cB Ms (cls.getD r 0) + j')) E := fun r j' => by
    by_cases c : r < B.rcs.length ∧ j' < (Ms.getD (cls.getD r 0) default).ctors.length
    · obtain ⟨w', E, a1, a2, a3⟩ := (z3 r c.1).2.2 j' c.2
      exact ⟨E, fun _ _ => ⟨w', a1, a2, a3⟩⟩
    · exact ⟨.sort .zero, fun a b => absurd ⟨a, b⟩ c⟩
  let Rl : Nat → Nat → Expr := fun r j' => Classical.choose (ch r j')
  have hRl : ∀ r j', r < B.rcs.length → j' < (Ms.getD (cls.getD r 0) default).ctors.length → ∃ w', ld32 C s13.mem (glN (oB Ms cls r + j')) = some w' ∧ z.D w' (Rl r j') ∧
      RlC PB Ms tv.length (Ni (cB Ms (cls.getD r 0) + j')).1 (rhE (fun r => (B.rcD r).nm) (rfA cls cls.length 0) ((B.rcD r).lps.map .param) PV) (B.rcD r).lps (Y (cB Ms (cls.getD r 0) + j')) (Rl r j') := fun r j' => Classical.choose_spec (ch r j')
  clear_value Rl
  have cz : CLp C s13.mem (B.rcs.length - 1) := (ci.le (by omega) j1 fun q z => TzZ.clp (.inr z)).le (by omega) jz fun q z => TzZ.clp z
  have pin := a7 s0
  obtain ⟨l1, -, -⟩ := pins_inv pin
  have elp : ∀ r, r < B.rcs.length → (B.rcD r).lps = if B.elim.isSome then B.elim.getD .anonymous :: B.lps else B.lps := fun r hr => by
    have hrs : ((B.shc ns cv).withSort s0).recs = B.rcs.map fun r => ⟨⟨r.nm, r.lps, r.ty⟩, r.rp, r.mi, B.tgt r, r.rules, r.k⟩ := rfl
    have h1 := List.all_eq_true.1 l1 _ (by rw [hrs]; exact List.mem_map.2 ⟨B.rcs[r], List.getElem_mem hr, rfl⟩)
    rw [BlE.rcD_eq hr]
    dsimp only at h1
    have e1 : ((B.shc ns cv).withSort s0).large = B.elim.isSome := rfl
    have e2 : ((B.shc ns cv).withSort s0).elim = B.elim.getD .anonymous := rfl
    have e3 : ((B.shc ns cv).withSort s0).lps = B.lps := BlE.lps0 hk0 ns cv s0
    rw [e1, e2, e3] at h1
    split at h1
    · rw [ite_eq_left (by assumption)]; exact beq_iff_eq.1 h1
    · rw [ite_eq_right (by assumption)]; exact beq_iff_eq.1 h1
  refine ⟨z, F4, p2, _, Er, Rl, ty, el, PB, PV, Y, Ni, xz, hu.lz uz fun q z => z.gz, tu.mv uz fun q z => .inr z, ⟨fun r hr => ?_, fun r hr => ⟨(z3 r hr).1, (z3 r hr).2.1, fun j' hj' => (hRl r j' hr hj').imp fun w' h => ⟨h.1, h.2.1⟩⟩⟩, cz, hPl, u6, a5, ⟨a6, pin⟩, e3, fun r hr => ⟨(j2 r hr).2.cl, (j2 r hr).2.rp, fun a ha => ?_⟩, fun m hm => ?_⟩
  · obtain ⟨⟨w', b1, b2⟩, -⟩ := j2 r hr
    have hr' : r < 16384 := by omega
    have hrn := rxN_nat (r := r) (by omega)
    refine ⟨w', (z2 r hr').trans ((w1.half (by omega) (by omega) fun q z hq => ?_).trans ((uv.half (by omega) (by omega) fun _ q => q.elim).trans ((rxe ju r hr').trans b1))), jz.den b2⟩
    subst z
    have : (292057776520 : W).toNat = 292057776520 := rfl
    omega
  · rw [elp r hr]
    split
    · exact List.mem_cons_of_mem _ ha
    · exact ha
  -- the reference
  have hjm : j.P m := jz.p m hm
  obtain ⟨p1, p2'⟩ := j3 m hjm
  obtain ⟨-, p4⟩ := e5 m (pi m p1)
  refine ⟨xz.p m hm, p4, fun env' r1 r2 r4 r5 r6 => ?_⟩
  exact genRec_of (Y := Y) (Ni := Ni) (el := el) (bs := bs) r1 r2 r4 hk0 pin e3 p4 c2 r5 hnp (fun v hv => by rw [htd] at hv; obtain ⟨a, -, rfl⟩ := List.mem_map.1 hv; exact ⟨_, _, rfl⟩) h.ncl hcls h.cl.srs f3 h.cl.len.symm h.cl.ihb
    (f6.ref (BlE.shc_names ns cv) hnp (by show ((List.range B.tys.length).map _).length = _; rw [List.length_map, List.length_range]; exact (List.length_map _).symm) r5 h.cl.srs)
    (fun c' hc' j' hj' => by
      have hb : cB Ms c' + j' < cB Ms Ms.length := by have := cB_le (Ms := Ms) (c := c' + 1) (d := Ms.length) hc' (Nat.le_refl _); rw [cB_succ hc'] at this; omega
      have := (f6 c' hc' j' hj' hb).2.2.1
      exact ⟨this.1, this.2.1⟩) g3.ft g3.bl g3.se hel hPB.symm (fun r hr => (j2 r hr).2) (fun r hr => by rw [elp r hr, ← elp _ hlast]; exact p2' r hr) r6 fun r hr j' hj' => by
      obtain ⟨-, -, -, h3⟩ := hRl r j' hr hj'
      rw [hPV]; exact h3

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.GnT.mv
#print axioms ConPanqueque.Lift.Front.Kx.genRecChk
