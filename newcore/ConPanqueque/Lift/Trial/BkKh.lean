import ConPanqueque.Lift.Trial.BkKg

/-!
# Trial: the generated minor premises

**`Kx.genConcl`** (`ind_gen_concl`), **`Kx.genMinor`** (`ind_gen_minor_ty`).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

/-- The conclusion of a minor premise: the motive of the slot `j` at the indices of `R` and the constructor `nm` at the fields. -/
def cncE (nP j : Nat) (M : TargetMajor) (nm : Name) (fvs : List Expr) (R : Expr) : Expr :=
  .app ((slV nP j).mkAppN (R.getAppArgs.drop M.nPc)) (((Expr.const nm M.lvls).mkAppN M.ds).mkAppN fvs)

/-- **`E` is the minor premise of the constructor `Y` of the class `M`** (whose motive has the slot `j`). -/
def MinT (Ms : List TargetMajor) (js : List Nat) (nP j : Nat) (M : TargetMajor) (Y : ClassCtor) (d : Nat) (E : Expr) : Prop :=
  ∃ fvs R ws ihs, openPisAtFvars Y.nF Y.tyD d = some (fvs, R) ∧ targetPiDomsWith fvs Y.tyN = some ws ∧ IhL false Ms (fun t => some (slV nP (js.getD t 0))) ws fvs (d + Y.nF) (recL Y.kinds Y.nF) ihs ∧
    E = closeB .forallE d (fvs.map Expr.fvarTypeD ++ ihs) 0 (cncE nP j M Y.cv.name fvs R)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem Fd_ind_gen_concl (hctx : CtxOK C Nm.prog Nm.exns) (a b c d : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 103, 101, 110, 95, 99, 111, 110, 99, 108]) [a, b, c, d] = Nm.l_ind_gen_concl C a b c d := by unfold Fd; rw [Nm.F_ind_gen_concl hctx]; rfl
theorem Fd_ind_gen_minor_ty (hctx : CtxOK C Nm.prog Nm.exns) (a b c : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 103, 101, 110, 95, 109, 105, 110, 111, 114, 95, 116, 121]) [a, b, c] = Nm.l_ind_gen_minor_ty C a b c := by unfold Fd; rw [Nm.F_ind_gen_minor_ty hctx]; rfl

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' s0 : St σ}
variable {Ms : List TargetMajor} {js : List Nat} {ty : Nat → Expr} {nP : Nat} {el : Level}

theorem Kx.CcR.no {x : Kx V G g0 s} {y : Kx V G g0 s'} {i : Nat} (hi : i < 2 ^ 20) {Y : ClassCtor} {n : Nat} (h : x.CcR (ccN i) Y n) (hl : x.Le x.top NoW y) : y.CcR (ccN i) Y n := h.keep hi hl (Nat.le_refl _) fun _ _ _ q => q

set_option maxHeartbeats 8000000 in
/-- **`ind_gen_concl`.** -/
theorem Kx.genConcl (x : Kx V G g0 s) (h : x.GnS Ms js ty nP el) {c : Nat} (hc : c < Ms.length) {i0 : Nat} (hi0 : i0 < 2 ^ 20) {Y : ClassCtor} {n : Nat} (hY : x.CcR (ccN i0) Y n) {rs fv : W} {R : Expr} {fvs : List Expr} (h1 : x.D rs R) (h2 : x.Ts fv fvs) (hfl : fvs.length = Y.nF) :
    wp (Nm.l_ind_gen_concl C (nw c) (ccN i0) rs fv) (x.Ret NoW (IsN (cncE nP (js.getD c 0) Ms[c] Y.cv.name fvs R))) X s := by
  have hnF := hY.nF.2
  dsimp only [Nm.l_ind_gen_concl, Nm.s_ind_gen_concl]
  refine wp_ev (x.dm _ _ (by decide)) (wp_retS ?_)
  refine x.callR (x.dec.nargs ((x.le_dec (k := 0) (Z := NoW)).den h1)) fun na s1 u u1 ut um hna => wp_popS ?_
  subst hna
  have hal : R.getAppArgs.length < 2 ^ 32 := by have := x.args_lt _ h1; omega
  refine wp_call ((u.dec.room1 (n := R.getAppArgs.length) (by omega)).imp (fun a s2 ⟨v, v1', a1, a2⟩ => wp_popS (wp_seqS ?_)) fun _ _ _ q => wp_throw q)
  have v1 : u.Le u.top NoW v := u.le_dec.trans v1' (Nat.le_refl _)
  have a1 : a.toNat = u.top := a1
  clear v1'
  have u8 := u.t8
  have xv := (u1 x.top NoW).trans v1 (Nat.le_of_eq ut.symm)
  refine wp_call ((v.dec.args ((v.le_dec (k := 0) (Z := NoW)).den (xv.den h1)) (p := a) ⟨a2.1, a2.2.1, by have := a2.2.2; show _ ≤ v.top; omega⟩ (k := u.top) (by omega)).imp (fun _ s3 ⟨_, b, b1', _, b3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have xb : x.Le x.top NoW b := (xv.trans (v.le_dec (k := x.top)) (Nat.le_refl _)).trans (b1'.mono (Nat.le_of_eq ut.symm) fun _ q => q) (Nat.le_refl _)
  clear b1'
  have hb := h.no xb
  have e472 : s3.mem 292057776472 = s.mem 292057776472 := xb.ps _ (by unfold Pst; decide) id
  obtain ⟨H, r, r8, -⟩ := hb.row hc
  rw [e472] at r r8
  show wp _ _ _ _
  refine wp_ev (a := nw Ms[c].nPc) (by exact r.np.1) (wp_popS (wp_seqS ?_))
  refine wp.imp (Q := fun r s4 => s3 = s4 ∧ ∃ k, k ≤ R.getAppArgs.length ∧ R.getAppArgs.drop k = R.getAppArgs.drop Ms[c].nPc ∧ r = SR.norm [nw k, a, nw R.getAppArgs.length, msA (s.mem 292057776472) c, nw c, ccN i0, rs, fv]) ?_ ?_ fun _ _ _ q => q
  · refine wp_ite (fun q => wp_pure ⟨rfl, _, Nat.le_refl _, ?_, rfl⟩) fun q => wp_pure ⟨rfl, _, ?_, rfl, rfl⟩
    · have q := (nw_ltI hal r.np.2).1 q
      rw [List.drop_length, List.drop_eq_nil_of_le (Nat.le_of_lt q)]
    · exact Nat.le_of_not_lt fun h => q ((nw_ltI hal r.np.2).2 h)
  rintro _ _ ⟨rfl, k, hk, hdr, rfl⟩
  have hYb := hY.no hi0 xb
  obtain ⟨cn, cn1, cn2⟩ := hYb.nm
  obtain ⟨lv, lv1, lv2⟩ := r.lv
  refine wp_ev (a := cn) (by exact cn1) (wp_ev (a := lv) (by exact lv1) ?_)
  show wp (PM.call (Fd C Nm.prog _ [3, cn, lv, 0]) _ _) _ _ _
  rw [Fd_ndmk G.hctx]
  refine b.call (b.dec.const ((b.le_dec (k := 0) (Z := NoW)).nm cn2) ((b.le_dec (k := 0) (Z := NoW)).lvs lv2)) fun hd s4 z z1 z2 => ?_
  have xz := xb.then z1
  have hz := h.no xz
  have e472' : s4.mem 292057776472 = s.mem 292057776472 := xz.ps _ (by unfold Pst; decide) id
  obtain ⟨H', r', r8', -⟩ := hz.row hc
  rw [e472'] at r' r8'
  refine wp_ev (by exact r8') (wp_ev (a := nw Ms[c].ds.length) (by exact r'.nd.1) (wp_ev (a := nw Y.nF) (by exact (hY.no hi0 xz).nF.1) (wp_popS ?_)))
  show wp (PM.call (Fd C Nm.prog _ [hd, _, nw Ms[c].ds.length, fv, nw Y.nF]) _ _) _ _ _
  rw [Fd_ix_apps2 G.hctx, ← hfl]
  have zd := z.le_dec (k := z.top) (Z := NoW)
  refine z.call (z.dec.apps2 (zd.den z2) (zd.ts r'.ds.2 (Nat.le_refl _)) (zd.ts (xz.ts h2 (Nat.le_refl _)) (Nat.le_refl _)) (by have := r'.nd.2; omega) (by omega)) fun cp s5 e e1 e2 => ?_
  have xe := xz.then e1
  have he := h.no xe
  obtain ⟨H'', r'', -, -⟩ := he.row hc
  rw [show s5.mem 292057776472 = s.mem 292057776472 from xe.ps _ (by unfold Pst; decide) id] at r''
  refine wp_ev (a := nw (js.getD c 0)) (by exact r''.sl) (wp_popS ?_)
  rw [Fd_ind_slot_var G.hctx]
  refine e.call (e.dec.slotVar (he.no e.le_dec) (h.jl c)) fun mv s6 f f1 f2 => wp_popS ?_
  show wp (PM.call (Fd C Nm.prog _ [mv, a + nw k <<< (2 : Nat), nw R.getAppArgs.length - nw k]) _ _) _ _ _
  rw [Fd_xo_apps' G.hctx, nwS hk, ← List.length_drop]
  have bf := (z1.then e1).then f1
  refine f.call (f.dec.apps ((f.le_dec (k := 0) (Z := NoW)).den f2) ((f.le_dec (k := f.top) (Z := NoW)).ts (bf.ts (b3.drop hk) (Nat.le_refl _)) (Nat.le_refl _)) (by rw [List.length_drop]; omega)) fun cc s7 g g1 g2 => wp_popS ?_
  rw [Fd_ndmk G.hctx]
  refine g.call (g.dec.app ((g.le_dec (k := 0) (Z := NoW)).den g2) ((g.le_dec (k := 0) (Z := NoW)).den (g1.den (f1.den e2)))) fun w s8 o o1 o2 => ?_
  refine wp_pure ⟨o, ((xe.then f1).then g1).then o1, ?_⟩
  unfold cncE; rw [← hdr]; exact o2

theorem nw_dbl {n : Nat} (h : n < 2 ^ 31) : (nw n <<< (1 : Nat) : W) = nw (2 * n) := by
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_shiftLeft, nw_toNat (by omega), nw_toNat (by omega), Nat.shiftLeft_eq]; omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **`ind_gen_minor_ty`.** -/
theorem Kx.genMinor (x : Kx V G g0 s) (h : x.GnS Ms js ty nP el) {c : Nat} (hc : c < Ms.length) {i0 : Nat} (hi0 : i0 < 2 ^ 20) {Y : ClassCtor} {n : Nat} (hY : x.CcR (ccN i0) Y n) (hkt : ∀ i (h : i < Y.kinds.length) t n, Y.kinds[i] = .recursive t n → t < Ms.length) {d : Nat} (hd : d < 2 ^ 28) :
    wp (Nm.l_ind_gen_minor_ty C (nw c) (ccN i0) (nw d)) (x.Ret NoW fun w _ y => ∃ E, y.D w E ∧ MinT Ms js nP (js.getD c 0) Ms[c] Y d E) X s := by
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  have hnF := hY.nF.2
  have x8 := x.t8
  dsimp only [Nm.l_ind_gen_minor_ty, Nm.s_ind_gen_minor_ty]
  refine wp_ev (by exact hY.nF.1) (wp_retS (wp_call ((x.dec.room1 (n := Y.nF) (by omega)).imp (fun fv s1 ⟨y, y1', p1, p2⟩ => ?_) fun _ _ _ q => wp_throw q)))
  have y1 : x.Le x.top NoW y := x.le_dec.trans y1' (Nat.le_refl _)
  have p1 : fv.toNat = x.top := p1
  clear y1'
  obtain ⟨tD, tD1, tD2⟩ := (hY.no hi0 y1).tD
  refine wp_ev (by exact tD1) (wp_popS ?_)
  rw [Fd_ix_open_pis G.hctx]
  refine wp_call ((y.dec.openPisB (n := Y.nF) (by omega) (i := d) (by omega) ((y.le_dec (k := 0) (Z := NoW)).den tD2) (out := fv) ⟨p2.1, p2.2.1, by have := p2.2.2; show _ ≤ y.top; omega⟩ (k := x.top) (by omega)).imp (fun rs s2 ⟨u, u1', u2⟩ => ?_) fun _ _ _ q => wp_throw q)
  have u1 : x.Le x.top NoW u := (y1.trans (y.le_dec (k := x.top)) (Nat.le_refl _)).trans u1' (Nat.le_refl _)
  clear u1'
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun w0 => wp_popS ?_
  obtain ⟨-, fvs, R, o1, -, o3, o4, o5⟩ := u2.resolve_left fun h => w0 h.1
  obtain ⟨ds, rfl, hdl⟩ := fvL_of o1
  have hu := h.no u1
  have hYu := hY.no hi0 u1
  have u8 := u.t8
  rw [nw_dbl hnF]
  refine wp_call ((u.dec.room1 (n := 2 * Y.nF) (by omega)).imp (fun dp s3 ⟨z, z1', q1, q2⟩ => ?_) fun _ _ _ q => wp_throw q)
  have z1 : u.Le u.top NoW z := u.le_dec.trans z1' (Nat.le_refl _)
  have q1 : dp.toNat = u.top := q1
  clear z1'
  have hmd : (ds.map (·.2)).length = Y.nF := by rw [List.length_map, hdl]
  refine wp_popS (wp_seqS ?_)
  refine wp_count (a := 0) (b := 4) (n := Y.nF) (by omega) (fun i vs s5 => i ≤ Y.nF ∧ vs = [nw i, dp, rs, fv, nw Y.nF, nw c, ccN i0, nw d] ∧ ∃ z : Kx V G g0 s5, u.Le u.top NoW z ∧ z.Buf dp (2 * Y.nF + 1) ∧ z.Ts dp ((ds.map (·.2)).take i))
    (fun i vs s2 ⟨h, e, _⟩ => by subst e; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, z, z1, q2, .nil⟩
  · rintro i vs s5 hi ⟨-, rfl, v, v1, v2, v3⟩
    have vd := v1.trans (v.le_dec (k := u.top) (Z := NoW)) (Nat.le_refl _)
    obtain ⟨fw, fw1, fw2⟩ := (vd.ts o4 (Nat.le_refl _)).ld (j := i) (by rw [fvL_len, hdl]; exact hi)
    rw [fvL_get (by omega)] at fw2
    obtain ⟨b, b1, -, b2⟩ := fw2.fv
    have hti : ((ds.map (·.2)).take i).length = i := by rw [List.length_take, hmd]; omega
    obtain ⟨m', k1, w', w1, w2, w3⟩ := ((v.le_dec (k := v.top) (Z := NoW)).ts v3 (Nat.le_refl _)).push (n := 2 * Y.nF + 1) v2 (by omega) b2
    rw [hti] at k1
    refine wp_ev (a := fw) (by exact fw1) (wp_ev (a := b) (by exact b1) (wp_upd (m := m') (by exact k1) (wp_pure (X := X) ⟨hi, ?_, w', vd.trans ((w1 NoW).mono (by omega) fun _ q => q) (Nat.le_refl _), ⟨v2.1, v2.2.1, by rw [w2]; exact v2.2.2⟩, ?_⟩)))
    · show [nw i + 1, _, _, _, _, _, _, _] = _
      rw [e1]
    · rw [List.take_add_one, List.getElem?_eq_getElem (by omega), List.getElem_map]; exact w3
  rintro vs s5 ⟨-, rfl, v, v1, v2, v3⟩
  rw [List.take_of_length_le (by omega)] at v3
  show wp (PM.call (Fd C Nm.prog _ [ccN i0, fv, nw d + nw Y.nF, 0, 0, ad4 dp Y.nF]) _ _) _ _ _
  rw [Fd_ind_gen_ihs G.hctx, nwA]
  have hvt := v.th; have hv3 := v2.2.2
  have eo : (ad4 dp Y.nF).toNat = dp.toNat + 4 * Y.nF := ad4_toNat (by omega)
  have o5' : d + Y.nF ≤ 65536 ∨ Y.nF = 0 := o5.symm
  refine wp_call ((v.dec.genIhs (x0 := u) hu (v1.trans v.le_dec (Nat.le_refl _)) hi0 hYu hkt o4 hdl (lam := false) (hd := fun t => some (slV nP (js.getD t 0))) ⟨rfl, fun _ _ => rfl⟩ (dn := d + Y.nF) (by omega) (out := ad4 dp Y.nF) ⟨by have := v2.1; omega, by have := v2.2.1; omega, by show _ ≤ v.top; omega⟩ (by omega)).imp (fun lw s6 ⟨a, a1', a2, ws, Rs, a3, a4, a5, a6⟩ => ?_) fun _ _ _ q => wp_throw q)
  subst a4
  have a1 : v.Le u.top NoW a := v.le_dec.trans a1' (Nat.le_refl _)
  clear a1'
  have ua := v1.trans a1 (Nat.le_refl _)
  have hRl : Rs.length ≤ Y.nF := by rw [a6.1]; exact recL_le _ _
  have tA : a.Ts dp (ds.map (·.2) ++ Rs) := by
    refine Kx.Ts.append (v3.keepR a1 fun j hj => ?_) (by rw [hmd]; exact a5) ⟨v2.1, v2.2.1, by have := a1.top; rw [hmd]; omega⟩ (by omega)
    have e : (ad4 dp j).toNat = dp.toNat + 4 * j := ad4_toNat (by omega)
    exact a2 _ (by have := v2.1; omega) (by have := v2.2.1; omega) (by omega)
  refine wp_popS ?_
  show wp (PM.call (Fd C Nm.prog _ [nw c, ccN i0, rs, fv]) _ _) _ _ _
  rw [Fd_ind_gen_concl G.hctx]
  have uad := ua.trans (a.le_dec (k := u.top) (Z := NoW)) (Nat.le_refl _)
  refine a.call (a.dec.genConcl (hu.no uad) hc hi0 (hYu.no hi0 uad) (uad.den o3) (uad.ts o4 (Nat.le_refl _)) (by rw [fvL_len, hdl])) fun cw s7 b b1 b2 => wp_popS ?_
  show wp (PM.call (Fd C Nm.prog _ [6, dp, nw Y.nF + nw Rs.length, nw d, cw]) _ _) _ _ _
  rw [Fd_xo_close G.hctx, nwA, show Y.nF + Rs.length = (ds.map (·.2) ++ Rs).length by rw [List.length_append, hmd]]
  have hdl' : d + (ds.map (·.2) ++ Rs).length ≤ 2 ^ 30 := by rw [List.length_append, hmd]; omega
  have q := b.dec.xclose false (i := d) (ds := ds.map (·.2) ++ Rs) hdl' ((b.le_dec (k := 0) (Z := NoW)).den b2) ((b.le_dec (k := b.top) (Z := NoW)).ts (b1.ts tA (Nat.le_refl _)) (Nat.le_refl _))
  refine b.call (Z := NoW) (Φ := IsN (closeB (mkB false) d (ds.map (·.2) ++ Rs) 0 (cncE nP (js.getD c 0) Ms[c] Y.cv.name (fvL ds) R))) q fun w s8 e e2 e3 => ?_
  have xa := u1.trans (ua.mono u1.top fun _ q => q) (Nat.le_refl _)
  exact wp_pure ⟨e, (xa.then b1).then e2, _, e3, fvL ds, R, ws, Rs, o1, a3, a6, by rw [fvL_dom]; rfl⟩

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.genConcl
#print axioms ConPanqueque.Lift.Front.Kx.genMinor
