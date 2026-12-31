import ConPanqueque.Lift.Trial.BkFs

/-!
# Trial: a constructor of the block

**`Kx.Phw.ctor`**: `ind_sum_ctor` = `checkSumCtor` over the true answers (**`CtOk`**).
**`Kx.Phw.ctors`**: `ind_block_ctors` = `checkBlockCtors`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms)
open NM.Blk (QCtx CvS CvQ Asked Stg QHasT semOps)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat} {F : Name → Nat → W} {cv : List Expr} {p : W} {cap : Nat} {es : List QE} {b : Nat}

/-- **The constructor `j` of the member `i` passes**, in every environment that has the constants of the telescope. -/
def CtOk (env : Env) (M : Name → List Nat → V) (es : List QE) (B : BlE) (ns : List Nat) (cv : List Expr) (isp : Bool) (s0 : Level) (i j : Nat) : Prop :=
  ∀ env', Stg (qC es) (qT es) env env' B.lps → env'.find? (B.ctv j).1.name = none → (cvZ cv i).constsResolve env' = true →
    checkSumCtor (semOps V env M s0) env' env' (B.tv i).name B.lps B.np (ns.getD i 0) s0 isp B.elim.isSome (B.ctv j).1 (B.ctv j).2 { B.tv i with type := cvZ cv i } = .ok ()

theorem Kx.Ls.fun {x : Kx V G g0 s} {w : W} {u v : List Level} (h : x.Ls w u) (h' : ∃ j, w = nw j ∧ j < 2 ^ 32 ∧ j < x.Q.fs.atoms.nls ∧ x.Q.fs.atoms.lvls j = v) : u = v := by
  obtain ⟨i, e, h1, h2, -⟩ := h
  obtain ⟨j, e', h3, h4, h5⟩ := h'
  have hc := nls_lt x.Q
  obtain rfl : i = j := nw_inj (a := i) (b := j) (by omega) (by omega) (e.symm.trans e')
  exact h2.symm.trans h5

/-- The index of a bound variable. -/
theorem Kx.vBvar (x : Kx V G g0 s) {N : W} {t : Expr} (h : x.D N t) : ∃ tg a, ld8 C s.mem (N <<< (4 : Nat) + 12) = some tg ∧ ld32 C s.mem (N <<< (4 : Nat)) = some a ∧ (tg = 1 → ∃ i, t = .bvar i ∧ a = nw i ∧ i < 2 ^ 32) := by
  obtain ⟨k, a, b, c, r, hk, v⟩ := Den.view h
  refine ⟨_, a, r.tg, r.a, fun e => ?_⟩
  have e : k = 1 := nw_inj (a := k) (b := 1) (by omega) (by decide) e
  subst e
  cases v with
  | bvar e1 e2 => exact ⟨_, rfl, e1, e2⟩
  | lit e1 e2 j1 j2 => omega

theorem Kx.Ts.drop {x : Kx V G g0 s} {q : W} {ts : List Expr} (h : x.Ts q ts) {n : Nat} (h2 : n ≤ ts.length) : x.Ts (q + nw n <<< (2 : Nat)) (ts.drop n) := by
  obtain ⟨ws, h1, h3, h4⟩ := h
  have hl : (ws.drop n).length = ws.length - n := List.length_drop
  refine ⟨ws.drop n, fun j hj => ?_, by rw [List.length_drop, List.length_drop, h3], fun j hj hj' => ?_⟩
  · obtain ⟨⟨a1, a2, a3⟩, a4⟩ := h1 (n + j) (by omega)
    have hx := x.th
    have e1 : (q + nw n <<< (2 : Nat)).toNat = q.toNat + 4 * n := ad4_toNat (by omega)
    refine ⟨⟨by omega, by omega, by omega⟩, ?_⟩
    rw [List.getElem_drop, show ad4 (q + nw n <<< (2 : Nat)) j = ad4 q (n + j) from ad4_ad4 q (by omega) (by omega) (by omega)]
    exact a4
  · rw [List.getElem_drop, List.getElem_drop]; exact h4 _ _ _

/-- **The comparisons as `checkStructDomsAt`.** -/
theorem CmpD.runS {env env' : Env} {M : Name → List Nat → V} {ds tv : List Expr} {n : Nat} (h : CmpD env M es ds tv 0) (hq : QHasT (qC es) (qT es) env') (h1 : ds.length = n) (h2 : tv.length = n) (u : Level) :
    checkStructDomsAt (semOps V env M u) env' 0 ds (tv.map Expr.fvarTypeD) n = .ok () := by
  refine NM.Blk.sdomsAt_ok fun j hj => ⟨ds[j], tv[j].fvarTypeD, List.getElem?_eq_getElem _, ?_, NM.Blk.eqOk (h j (by omega) (by omega) (Nat.zero_le _)) hq u _⟩
  rw [List.getElem?_map, List.getElem?_eq_getElem (by omega)]; rfl

theorem CsZ.of {q : W} (h : QsW q) : CsZ q := .inr (.inr h)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **`ind_sum_ctor`.** -/
theorem Kx.Phw.ctor {x : Kx V G g0 s} (h : x.Phw pl B ns F cv p cap es b) (Y : Gy G) {i j : Nat} (hi : i < B.tys.length) (hj : j < B.cts.length) {iw lw : W} {isp : Bool} (hisp : iw = 0 ↔ isp = false) (hlw : lw = 0 ↔ B.elim.isSome = false)
    {s0 : Level} (hs : x.Lv (s.mem 292057776224) s0) :
    wp (Nm.l_ind_sum_ctor C (nw i) (nw j) iw lw) (fun _ s' => ∃ y : Kx V G g0 s', x.Lw b CsZ NoW y ∧ y.Phw pl B ns F cv p cap es b ∧ QlK s'.mem ∧ CvS G.env (B.ctv j).1.name B.lps (B.ctv j).1.type ∧ ∀ m, y.P m → x.P m ∧ CtOk G.env m.M es B ns cv isp s0 i j) X s := by
  have hnt := h.ph.tab.ntl
  have hnc := h.ph.tab.ncl
  have hnp := h.ph.tab.npl
  have hcl := h.ph.cvl
  have b8 := h.mp.b8
  have hil := h.ph.il i hi
  have dm : ∀ (m : W → W) (a : W), 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0 → ld64 C m a = some (m a) := fun m a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  have cvE : ∀ {i} (hi : i < B.tys.length), cv[i]'(hcl ▸ hi) = cvZ cv i := fun {i} hi => getDE _
  have ectv : B.ctv j = B.cts[j].cv := by unfold BlE.ctv; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  have ec1 : (B.ctv j).1 = ⟨B.cts[j].nm, B.lps, B.cts[j].ty⟩ := by rw [ectv]; show (⟨_, B.cts[j].lps, _⟩ : ConstantVal) = _; rw [h.ph.eC _ (List.getElem_mem hj)]
  have ec2 : (B.ctv j).2 = B.cts[j].nf := by rw [ectv]; rfl
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  have hC := h.ph.tab.ct j hj
  obtain ⟨tyw, t1, t2⟩ := hC.ty
  obtain ⟨nf1, nf2⟩ := hC.nf
  obtain ⟨cw, c1, c2, -⟩ := hC.nm
  have hcn := h.ph.nb.ct j hj cw c1
  generalize hct : B.cts[j] = ct at *
  dsimp only [Nm.l_ind_sum_ctor, Nm.s_ind_sum_ctor]
  refine wp_ev ((dm _ _ (by decide)).trans (congrArg some h.ph.tab.np)) (wp_ev (h.ph.ix i hi) (wp_ev t1 (wp_ev nf1 (wp_ev c1 (wp_ev (dm _ _ (by decide)) (wp_ev (dm _ _ (by decide)) (wp_retS (wp_seqS ?_))))))))
  have x1 : x.Le x.top NoW x.dec := x.le_dec
  have h1 := h.no x1
  refine wp_call ((h1.const Y (x1.nm c2) hcn (x1.den t2)).imp (fun _ s1 ⟨a, a1, a2, a3, a4, a5⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have xa : x.Le x.top CsZ a := x1.no.trans a1 (Nat.le_refl _)
  show wp _ _ _ _
  show wp (PM.call (Nm.l_xo_strip C 6 (nw B.np + nw ct.nf) tyw 0) _ _) _ _ _
  rw [nwA]
  have da : a.D tyw ct.ty := xa.den t2
  -- the result of the constructor
  refine wp_call ((a.dec.strip bdrPi (n := B.np + ct.nf) (by omega) ((a.le_dec (k := 0) (Z := NoW)).den da) (.inl rfl) (k := a.top) (.inl rfl)).imp (fun c s2 ⟨d, d1, d2, d3⟩ => wp_ite (fun _ => wp_throw (G.hE _ _)) fun r0 => wp_popS (wp_seqS ?_)) fun _ _ _ q => wp_throw q)
  obtain ⟨-, bs, cb, f1, f0, f2, -⟩ := d3.resolve_left fun q => r0 q.1
  have ad : a.Le a.top NoW d := a.le_dec.trans d1 (Nat.le_refl _)
  have hd := a2.no ad
  have hdq : QlK s2.mem := a3.no ad fun _ q => q.elim
  have hnp' : cb.getAppArgs.length < 2 ^ 32 := by have := (d.args_lt _ f2).1; have := (d.args_lt _ f2).2; omega
  have etv : (B.tv i).name = (B.tys[i]).nm := by rw [BlE.tv_at hi]; rfl
  refine wp.imp (Q := fun r s4 => r = .norm [c, nw ct.nf, tyw, nw (ns.getD i 0), nw B.np, nw i, nw j, iw, lw] ∧ ∃ e : Kx V G g0 s4, d.Le d.top NoW e ∧ structCtorResidOk (B.tv i).name B.lps B.np ct.nf (ns.getD i 0) cb = true) ?_ ?_ fun _ _ _ q => q
  · refine d.callR (d.dec.fn ((d.le_dec (k := 0) (Z := NoW)).den f2)) fun hw s3 e y1 _ _ hh => wp_popS ?_
    have hh : e.D hw cb.getAppFn := (y1 0 NoW).den hh
    refine e.callR (e.dec.nargs ((e.le_dec (k := 0) (Z := NoW)).den ((y1 0 NoW).den f2))) fun na s4 u u1 _ _ hna => ?_
    subst hna
    have du : d.Le d.top NoW u := (y1 _ NoW).trans (u1 _ NoW) (y1 0 NoW).top
    have hu := hd.no du
    have hh : u.D hw cb.getAppFn := (u1 0 NoW).den hh
    obtain ⟨tg, l0, l1, k1, k2, k3, hv⟩ := u.vConst hh
    refine wp_ev k1 (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q => ?_)
    obtain ⟨-, n, us, w1, w2, w3⟩ := hv.resolve_right fun q' => q q'.1
    obtain ⟨tn, n1, n2, -⟩ := (hu.ph.tab.ty i hi).nm
    refine wp_ev k2 (wp_ev n1 (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q1 => wp_ev k3 (wp_ev (dm _ _ (by decide)) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q2 => ?_))))
    have en : n = (B.tys[i]).nm := (u.nm_iff w2 n2).1 (Classical.not_not.1 q1)
    have eu : B.lps.map .param = us := hu.ph.lps.lsv.fun (by rw [← Classical.not_not.1 q2]; exact w3)
    show wp (ite (nw cb.getAppArgs.length ≠ nw B.np + nw (ns.getD i 0)) _ _) _ _ _
    rw [nwA]
    refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun q3 => wp_popS ?_
    have ena : cb.getAppArgs.length = B.np + ns.getD i 0 := nw_inj (a := cb.getAppArgs.length) (b := B.np + ns.getD i 0) (by omega) (by omega) (Classical.not_not.1 q3)
    generalize hN : cb.getAppArgs.length = N at *
    refine wp_while (fun vs s5 => ∃ (v : Kx V G g0 s5) (k : Nat) (w : W) (T : Expr), vs = [nw k, w, nw N, hw, c, nw ct.nf, tyw, nw (ns.getD i 0), nw B.np, nw i, nw j, iw, lw] ∧ d.Le d.top NoW v ∧ k ≤ N ∧ v.D w T ∧ T.getAppArgs = cb.getAppArgs.take k ∧
      ∀ r, k ≤ r → r < B.np → cb.getAppArgs[r]? = some (.bvar (ct.nf + B.np - 1 - r))) ?_
      ⟨u, N, c, cb, rfl, du, Nat.le_refl _, du.den f2, by rw [← hN, List.take_length], fun r r1 r2 => by omega⟩
    rintro vs s5 ⟨v, k, w, T, rfl, v1, v2, v3, v4, v5⟩
    refine ⟨_, rfl, fun z => ?_, fun z => ?_⟩
    · obtain rfl : k = 0 := (nwZ (by omega)).1 z
      refine ⟨rfl, v, v1, ?_⟩
      refine NM.Blk.resid_ok (by rw [w1, ← eu, en, etv]) (by rw [hN, ena]) fun r hr => v5 r (Nat.zero_le _) hr
    have hk0 : k ≠ 0 := fun q => z (by rw [q]; rfl)
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have e0 : nw (k + 1) - 1 = nw k := nw_subI (i := k + 1) (j := 1) (by omega) (by omega)
    have vd : v.Le v.top NoW v.dec := v.le_dec
    have hkN : k < cb.getAppArgs.length := by omega
    -- the node is an application
    obtain ⟨tg', a', b', m1, m2, m3, hv'⟩ := v.vApp v3
    obtain ⟨-, fT, yT, rfl, o1, o2, -⟩ := hv'.resolve_right fun ⟨_, q'⟩ => by
      have := congrArg List.length v4
      rw [(fn_not q').2, List.length_take] at this
      simp only [List.length_nil] at this; omega
    rw [Expr.getAppArgs, List.take_succ_eq_append_getElem hkN] at v4
    obtain ⟨v6, v7⟩ := List.append_inj' v4 rfl
    have v7 : yT = cb.getAppArgs[k] := (List.cons.inj v7).1
    refine wp_seqS (wp.imp (Q := fun r s6 => s6.mem = s5.mem ∧ s6.ffi = s5.ffi ∧ r = .norm [nw k, w, nw N, hw, c, nw ct.nf, tyw, nw (ns.getD i 0), nw B.np, nw i, nw j, iw, lw] ∧ (k < B.np → yT = .bvar (ct.nf + B.np - 1 - k))) ?_ ?_ fun _ _ _ q => q)
    · show wp (ite (nw (k + 1) - 1 < nw B.np) _ _) _ _ _
      rw [e0]
      refine wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, rfl, ?_, fun q' => absurd ((nw_ltI (by omega) (by omega)).2 q') q⟩
      · have hkp : k < B.np := (nw_ltI (by omega) (by omega)).1 q
        obtain ⟨tg2, a2', p1, p2, p3⟩ := v.vBvar o2
        refine wp_ev m3 (wp_ev p1 (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q4 => wp_ev p2 ?_))
        obtain ⟨ix, i1, rfl, i3⟩ := p3 (Classical.not_not.1 q4)
        show wp (ite (nw ix ≠ nw ct.nf + nw B.np - 1 - (nw (k + 1) - 1)) _ (PM.pure (SR.norm [nw (k + 1) - 1, w, nw N, hw, c, nw ct.nf, tyw, nw (ns.getD i 0), nw B.np, nw i, nw j, iw, lw]))) _ _ _
        rw [e0, nwA, show nw (ct.nf + B.np) - 1 = nw (ct.nf + B.np - 1) from nw_subI (i := ct.nf + B.np) (j := 1) (by omega) (by omega), show nw (ct.nf + B.np - 1) - nw k = nw (ct.nf + B.np - 1 - k) from nw_subI (by omega) (by omega)]
        refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun q5 => wp_pure ⟨rfl, rfl, rfl, fun _ => ?_⟩
        rw [i1, nw_inj (a := ix) (b := ct.nf + B.np - 1 - k) (by omega) (by omega) (Classical.not_not.1 q5)]
      · show SR.norm [nw (k + 1) - 1, _, _, _, _, _, _, _, _, _, _, _, _] = _; rw [e0]
    · rintro r s6 ⟨g1, g2, rfl, g3⟩
      show wp _ _ _ _
      refine wp_ev (a := a') (by show ld32 C s6.mem _ = _; rw [g1]; exact m2) (wp_pure ⟨v.dec.still g1 g2, k, a', fT, rfl, ?_, by omega, ?_, v6, fun r r1 r2 => ?_⟩)
      · exact (v1.trans vd v1.top).trans (v.dec.le_still g1 g2) v1.top
      · exact (v.dec.le_still (k := 0) (Z := NoW) g1 g2).den (vd.den o1)
      · by_cases q : r = k
        · subst q; rw [List.getElem?_eq_getElem hkN, ← v7, g3 r2]
        · exact v5 r (by omega) r2
  rintro r s4 ⟨rfl, e, y1, hres⟩
  have he := hd.no y1
  have heq : QlK s4.mem := hdq.no y1 fun _ q => q.elim
  have ae : a.Le a.top NoW e := ad.trans y1 ad.top
  -- the parameters of the member
  show wp (PM.call (Fd C Nm.prog _ [nw i]) _ _) _ _ _
  rw [Fd_memPar G.hctx]
  have ed : e.Le e.top NoW e.dec := e.le_dec
  refine wp_call (((he.no ed).par hi).imp (fun pv s5 ⟨u, u1, u2, u3, u4⟩ => wp_ite (fun _ => wp_throw (G.hE _ _)) fun p00 => wp_popS ?_) fun _ _ _ q => wp_throw q)
  obtain ⟨-, hbp, hp40, tv, R, o1, o2, -⟩ := u4.resolve_left fun q => p00 q.1
  rw [cvE hi] at o1
  have u3 : QlK s5.mem := u3 heq
  have hlv : tv.length = B.np := ConLeche.Verify.openPisAtFvars_length _ o1
  have tvv : ∀ (k : Nat) (t : Expr), tv[k]? = some t → ∃ T, t = Expr.fvar k T := fun k t q => by
    obtain ⟨T, q⟩ := (ConLeche.Model.openPisAtFvars_vars _ o1).2 k t q
    exact ⟨T, by rw [q, Nat.zero_add]⟩
  have hvs : ∀ t ∈ tv, ∃ i T, t = .fvar i T := fun t ht => by
    obtain ⟨k, hk⟩ := List.getElem?_of_mem ht
    exact ⟨k, tvv k t hk⟩
  have tcl : ∀ t ∈ tv, t.looseBVarsBounded 0 = true := fun t ht => by obtain ⟨_, _, rfl⟩ := hvs t ht; rfl
  have eu : e.Lw b NoW NoW u := (ed.ltN.lw (Nat.le_refl _)).trans u1
  have ut : u.D tyw ct.ty := eu.lt.le.den (ae.den da)
  -- the constructor's telescope at them
  show wp (PM.call (Nm.l_xalloc C ((nw B.np + 1) <<< (2 : Nat))) _ _) _ _ _
  rw [e1]
  refine wp_call ((u.dec.room (n := B.np + 1) (by omega)).imp (fun doms s7 ⟨g, g1, g2, g3⟩ => wp_popS ?_) fun _ _ _ q => wp_throw q)
  have g2 : doms.toNat = u.top := g2
  have ug : u.Le u.top NoW g := u.le_dec.trans g1 (Nat.le_refl _)
  have ut8 := u.t8; have utl := u.tl; have uth := u.th
  have o2g := ug.ts o2 (Nat.le_refl _)
  have gd : g.Le g.top NoW g.dec := g.le_dec
  show wp (PM.call (Fd C Nm.prog _ [nw B.np, tyw, pv, doms]) _ _) _ _ _
  rw [Fd_ix_inst_pis G.hctx]
  have hip := g.dec.instPis (as := tv) (by omega) tcl (N := tyw) (args := pv) (out := doms) (gd.den (ug.den ut)) (gd.ts o2g (Nat.le_refl _))
    (.inr ⟨g3.1, g3.2.1, by have := g3.2.2; rw [hlv]; show _ ≤ g.top; omega⟩) (fun _ i' j' hi' hj' q => by
      obtain ⟨ws, w1, w2, -⟩ := o2
      obtain ⟨⟨-, -, b3⟩, -⟩ := w1 i' (by omega)
      have q := congrArg BitVec.toNat q
      rw [ad4_toNat (by omega), ad4_toNat (by omega)] at q
      omega) (k := u.top) (.inr (by omega)) (by exact ug.top)
  rw [hlv] at hip
  refine wp_call (hip.imp (fun bd s8 ⟨v, v1, v2⟩ => wp_popS (wp_seqS ?_)) fun _ _ _ q => wp_throw q)
  obtain ⟨ds, crest, hin⟩ := NM.Blk.instPis_ex (as := tv) (k := ct.nf) (e := ct.ty) (by rw [hlv]; exact (congrArg Option.isSome f1).trans rfl)
  obtain ⟨-, ds', crest', c3, c4, c5, c6⟩ := v2.resolve_left fun q => by have := q.2; rw [NM.Blk.instMax_at, hin] at this; exact nomatch this
  rw [NM.Blk.instMax_at, hin] at c3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj c3)
  have d0 : doms ≠ 0 := fun q => by rw [q, show (0 : W).toNat = 0 from rfl] at g2; omega
  have uv : u.Le u.top NoW v := (ug.trans gd ug.top).trans v1 (Nat.le_refl _)
  have hv := u2.no uv
  refine wp_popS ((hv.cmpDn (u3.no uv fun _ q => q.elim) Y (L := [bd, doms, pv, c, nw ct.nf, tyw, nw (ns.getD i 0), nw B.np, nw i, nw j, iw, lw]) (i := 2) (k := 3) (n := B.np) (doms := doms) (p0 := pv) (fun _ => rfl) (fun _ => rfl) (by omega) (c6 d0) (c4.trans hlv) (uv.ts o2 (Nat.le_refl _)) hlv hvs).imp
    (fun r s9 ⟨q, z, z1, z2, z3, z4⟩ => ?_) fun _ _ _ q => q)
  subst q
  -- the fields
  show wp (PM.call (Nm.l_xalloc C ((nw ct.nf + 1) <<< (2 : Nat))) _ _) _ _ _
  rw [e1]
  refine wp_call ((z.dec.room (n := ct.nf + 1) (by omega)).imp (fun fv s10 ⟨k, k1, k2, k3⟩ => wp_popS ?_) fun _ _ _ q => wp_throw q)
  have k2 : fv.toNat = z.top := k2
  have zk : z.Le z.top NoW k := z.le_dec.trans k1 (Nat.le_refl _)
  have zt8 := z.t8; have ztl := z.tl; have zth := z.th
  show wp (PM.call (Fd C Nm.prog _ [nw ct.nf, bd, nw B.np, fv]) _ _) _ _ _
  rw [Fd_ix_open_pis G.hctx]
  obtain ⟨m1, m2, m3⟩ := k3
  refine wp_call ((k.dec.openPis (n := ct.nf) (i := B.np) (by omega) (by omega) ((k.le_dec (k := 0) (Z := NoW)).den (zk.den (z1.den c5))) (out := fv) ⟨m1, m2, by show _ ≤ k.top; omega⟩ (k := z.top) (by omega)).imp (fun cur s11 ⟨l, l1, l2⟩ => wp_ite (fun _ => wp_throw (G.hE _ _)) fun cur0 => wp_popS ?_) fun _ _ _ q => wp_throw q)
  obtain ⟨xv, xr, l3, l4, l5, l6⟩ := (l2.resolve_left fun q => cur0 q.1).2
  have zl : z.Le z.top NoW l := (zk.trans k.le_dec (Nat.le_refl _)).trans l1 (Nat.le_refl _)
  obtain ⟨-, r2, r3⟩ := NM.Blk.resid_open (by rw [f1]) hres o1 hin l3
  -- its result's arguments
  show wp (PM.call (Nm.l_xalloc C ((nw B.np + nw (ns.getD i 0) + 1) <<< (2 : Nat))) _ _) _ _ _
  rw [nwA, e1]
  refine wp_call ((l.dec.room (n := B.np + ns.getD i 0 + 1) (by omega)).imp (fun ar s12 ⟨n, n1, n2, n3⟩ => wp_popS (wp_seqS ?_)) fun _ _ _ q => wp_throw q)
  have n2 : ar.toNat = l.top := n2
  have ln : l.Le l.top NoW n := l.le_dec.trans n1 (Nat.le_refl _)
  have lt8 := l.t8; have ltl := l.tl; have lth := l.th
  refine wp_call ((n.dec.args (k := l.top) ((n.le_dec (k := 0) (Z := NoW)).den (ln.den l5)) (p := ar) ⟨n3.1, n3.2.1, by have := n3.2.2; rw [r3]; show _ ≤ n.top; omega⟩ (by omega)).imp (fun na s13 ⟨q1, o, o3, _, o5⟩ => ?_) fun _ _ _ q => wp_throw q)
  subst q1
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun _ => wp_pure ?_
  have lo : l.Le l.top NoW o := (ln.trans n.le_dec (Nat.le_refl _)).trans o3 (Nat.le_refl _)
  have zo : z.Le z.top NoW o := zl.trans lo zl.top
  have ho := z2.no zo
  have hoq : QlK s13.mem := z3.no zo fun _ q => q.elim
  have uo : u.Le u.top QsW o := (uv.no.trans z1 uv.top).trans zo.no (Nat.le_trans uv.top z1.top)
  have xo : x.Lw b CsZ NoW o := by
    have a1' : x.Lw b CsZ NoW e := ((xa.trans ae.no xa.top).lt fun q hq => hq.ph.2.2).lw (S := NoW) (Nat.le_refl _)
    have a2' : e.Lw b CsZ NoW u := eu.mono (fun _ q => q.elim) fun _ q => q
    have a3' : u.Lw b CsZ NoW o := ((uo.mono (Nat.le_refl _) fun _ => CsZ.of).lt fun q hq => hq.ph.2.2).lw (S := NoW) (Nat.le_refl _)
    exact (a1'.trans a2').trans a3'
  show wp _ _ _ _
  refine wp_ev (dm _ _ (by decide)) (wp_seqS ?_)
  have hs0 : o.Lv (s13.mem 292057776224) s0 := by
    rw [xo.lt.cel (by unfold Pst; decide) (by unfold TbA; decide) (fun q => by revert q; unfold CsZ QsW; decide)]; exact xo.lt.le.lv hs
  obtain ⟨Lp, hB⟩ := (ho.no o.le_dec).ph.qb (hoq.no (o.le_dec (k := 0) (Z := NoW)) fun _ q => q.elim)
  have hxl : (xr.getAppArgs.drop B.np).length = ns.getD i 0 := by rw [List.length_drop, r3]; omega
  have hxv : ∀ (k : Nat) (t : Expr), xv[k]? = some t → ∃ T, t = Expr.fvar (B.np + k) T := (ConLeche.Model.openPisAtFvars_vars _ l3).2
  have od : o.Le o.top NoW o.dec := o.le_dec
  show wp (PM.call (Fd C Nm.prog _ [iw, lw, s13.mem 292057776224, fv, nw ct.nf, ar + nw B.np <<< (2 : Nat), nw (ns.getD i 0)]) _ _) _ _ _
  rw [Fd_fieldSorts G.hctx, ← l4, ← hxl]
  refine wp_call ((o.dec.fieldSorts Y hB (isp := isp) (lg := B.elim.isSome) hisp hlw (od.lv hs0) (od.ts (lo.ts l6 (Nat.le_refl _)) (Nat.le_refl _)) (by omega) (fun t ht => ?_) (od.ts (o5.drop (by omega)) (Nat.le_refl _)) (by omega)).imp
    (fun _ s14 ⟨f, f3, f4⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  · obtain ⟨k, hk⟩ := List.getElem?_of_mem ht
    exact ⟨_, hxv k t hk⟩
  show wp _ _ _ _
  have of' : o.Le o.top QsW f := od.no.trans f3 od.top
  have hfq : QlK s14.mem := hoq.no of' fun q hq => ⟨fun e => by subst e; revert hq; unfold QsW; decide, fun e => by subst e; revert hq; unfold QsW; decide, fun e => hq.phw.1 (.inr (.inl e))⟩
  refine wp_pure ⟨f, xo.trans (((of'.mono (Nat.le_refl _) fun _ => CsZ.of).lt fun q hq => hq.ph.2.2).lw (S := NoW) (Nat.le_refl _)), ho.le of' fun q z => z.phw, hfq, by rw [ec1]; exact a4, fun m hm => ?_⟩
  -- the reference
  obtain ⟨b1, b2⟩ := f4 m hm
  obtain ⟨b3, b4⟩ := z4 m (zo.p m b1)
  obtain ⟨b5, b6⟩ := a5 m (ae.p m (eu.lt.p m (uv.p m b3)))
  refine ⟨x1.p m b5, fun env' hE hfr hT => ?_⟩
  rw [ec1] at hfr ⊢
  rw [ec2]
  have hrC : ct.ty.constsResolve env' = true := b6.res hE
  have t1 := (NM.Blk.openPis_res o1 hT).1
  have t2 := (NM.Blk.instPis_res hin (fun a ha => (t1 a ha).1) hrC).2
  have t3 := (NM.Blk.openPis_res l3 t2).1
  have t4 := (ConLeche.Verify.instPisAt_bounded _ hin a4.cl tcl).2
  have t5 := (ConLeche.Verify.openPisAtFvars_bounded _ l3 t4).2
  refine NM.Blk.sumCtor_ok (cvC := ⟨ct.nm, B.lps, ct.ty⟩) (b6.check a4 hfr hE s0).1 f1 hres o1 hin (b4.runS hE.has (c4.trans hlv) hlv s0) l3 hrC hT ?_
  rw [← l4]
  exact b2.run hE.has (fun j hj => hxv j _ (List.getElem?_eq_getElem hj)) (fun t ht => (t3 t ht).2) t5
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.Phw.ctor
