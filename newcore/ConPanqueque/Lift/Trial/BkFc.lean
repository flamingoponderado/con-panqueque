import ConPanqueque.Lift.Trial.BkFb

/-!
# Trial: the hole records of `nest_frame`

`Kx.frRecs`: a record and a hole for every member of the group.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open ConLeche.Verify (StoredFacts)
open NM.L2 (State Atoms)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s0 : St σ}

/-- The records stay when the arena changes above the images of the members. -/
theorem Kx.Frm.low {x : Kx V G g0 s} {y : Kx V G g0 s0} {ctx : NestCtx} {pp : W} {prog : List NestHole} {t : Nat} (h : x.Frm ctx pp prog t) {k : Nat} (hl : x.Le k NoW y) (hr : (s.mem 292057776296).toNat + 4 * ctx.names.length ≤ k) : y.Frm ctx pp prog t := by
  obtain ⟨f1, f2, f3, f4, f5, c1, c2, lt, ⟨root, c3, ⟨r1, r2, r3⟩, r4⟩, ⟨p1, p2, p3⟩, p4, no⟩ := h
  have ps : ∀ q : W, Pst q → s0.mem q = s.mem q := fun q hq => hl.ps q hq id
  rw [c3] at hr
  have hx := x.th
  refine ⟨f1, f2, f3, f4, fun i hi => ?_, (ps _ (by unfold Pst; decide)).trans c1, (ps _ (by unfold Pst; decide)).trans c2, lt, ⟨root, (ps _ (by unfold Pst; decide)).trans c3, ⟨r1, r2, Nat.le_trans r3 hl.top⟩, fun j hj => ?_⟩, ⟨p1, p2, p3⟩, fun j hj => ?_, no⟩
  · obtain ⟨b1, b2⟩ := f5 i hi
    rw [List.length_reverse] at hi
    have en := recA_nat (pp := pp) (o := 20) (i := i) (by omega) (by omega) (by decide)
    rw [show (20 : W).toNat = 20 from rfl] at en
    exact ⟨(hl.half (by omega) (by omega) fun q hq => hq.elim).trans b1, b2⟩
  · obtain ⟨w, t', w1, w2, w3⟩ := r4 j hj
    have ea := ad4_toNat (p := root) (i := j) (by omega)
    have := align8_toNat (ad4 root j)
    exact ⟨w, t', (ld32_congr (by omega) (hl.ar _ (by unfold Arn; omega) (by omega))).trans w1, w2, hl.den w3⟩
  · obtain ⟨w, t', w1, w2, w3⟩ := p4 j hj
    have en := imA_nat (p := pp) (j := j) (by omega)
    exact ⟨w, t', (hl.half (by omega) (by omega) fun q hq => hq.elim).trans w1, w2, hl.den w3⟩

/-- The records from `t` on. -/
def FrZ (t : Nat) (q : W) : Prop := t ≤ q.toNat ∧ q.toNat < 293332844544

theorem frVars_len {hi : Nat} {g : List (Name × Expr)} : (frVars hi g).length = g.length := by unfold frVars; rw [List.length_mapIdx]

theorem frVars_get {hi : Nat} {g : List (Name × Expr)} {i : Nat} (h : i < g.length) : (frVars hi g).getD i (.sort .zero) = .fvar (hi + i) g[i].2 := by
  rw [← getDE (by rw [frVars_len]; exact h)]
  unfold frVars; rw [List.getElem_mapIdx]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **The hole records and the holes.** -/
theorem Kx.frRecs {x : Kx V G g0 s0} {z : Kx V G g0 s} (xz : x.Le x.top NoW z) {ctx : NestCtx} {pp uw dw gn gt ho di : W} {prog : List NestHole} {t : Nat} (hF : x.Frm ctx pp prog t) {us : List Level} {ds : List Expr} {g : List (Name × Expr)}
    (hu : x.Ls uw us) (hg : x.Nma gn (g.map (·.1))) (ht : x.Ts gt (g.map (·.2))) (hr : t + 32 * g.length < 293332844544) (hdf : ∀ a ∈ ds, a.fvarRange ≤ ctx.hiAt prog.length) (hl : ds.length < 2 ^ 32) (hnp : ctx.nP + ctx.names.length < 2 ^ 31)
    (hb : z.Buf ho (g.length + 1)) (hm : x.top ≤ ho.toNat) (hdi : ho.toNat + 4 * (g.length + 1) ≤ di.toNat) (hd : z.Ts di (ds.map (·.replaceFVars (nestHoleImg ctx prog))))
    {top ff npc : W} {r : List W} {Q : SR → St σ → Prop}
    (hQ : ∀ s' (y : Kx V G g0 s'), x.Le x.top (FrZ t) y → z.top ≤ y.top → y.Frm ctx pp (frHoles (ctx.hiAt prog.length) us ds g prog) (t + 32 * g.length) → y.Ts ho (frVars (ctx.hiAt prog.length) g) →
      Q (SR.norm (nw g.length :: di :: ho :: top :: ff :: pp :: nw prog.length :: nw (ctx.hiAt prog.length) :: uw :: dw :: nw ds.length :: npc :: gn :: gt :: nw g.length :: r)) s') :
    wp (PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 14 0 then 1 else 0)) (fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 12 0 + x.getD 0 0 <<< (2 : Nat))) fun v => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 13 0 + x.getD 0 0 <<< (2 : Nat))) fun v_1 => PM.popS (fun vs => vs.tail.tail.tail) ((Fd C Nm.prog (nm [110, 100, 95, 109, 107]) [3, v, x.getD 8 0, 0]).call (fun w => PM.popS List.tail ((Fd C Nm.prog (nm [120, 111, 95, 97, 112, 112, 115]) [w, x.getD 1 0, x.getD 10 0]).call (fun w_2 => PM.popS List.tail ((Nm.l_ix_pi_count C v_1).call (fun w_3 => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 5 0 + (x.getD 6 0 + x.getD 0 0) <<< (5 : Nat)) v) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 5 0 + (x.getD 6 0 + x.getD 0 0) <<< (5 : Nat) + 4) (x.getD 8 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st64 C x_1 (x.getD 5 0 + (x.getD 6 0 + x.getD 0 0) <<< (5 : Nat) + 8) (x.getD 9 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 5 0 + (x.getD 6 0 + x.getD 0 0) <<< (5 : Nat) + 16) (x.getD 10 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 5 0 + (x.getD 6 0 + x.getD 0 0) <<< (5 : Nat) + 20) w_3) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 5 0 + (x.getD 6 0 + x.getD 0 0) <<< (5 : Nat) + 24) w_2) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 5 0 + (x.getD 6 0 + x.getD 0 0) <<< (5 : Nat) + 28) 0) (PM.popS List.tail ((Fd C Nm.prog (nm [120, 111, 95, 102, 118, 97, 114]) [x.getD 7 0 + x.getD 0 0, v_1]).call (fun w_4 => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 2 0 + x.getD 0 0 <<< (2 : Nat)) w_4) (PM.pure (SR.norm (w_3 :: w_2 :: w :: (x.getD 5 0 + (x.getD 6 0 + x.getD 0 0) <<< (5 : Nat)) :: v_1 :: v :: x.set 0 (x.getD 0 0 + 1))))) PM.throw))))))))) PM.throw)) PM.throw)) PM.throw))
      (0 :: di :: ho :: top :: ff :: pp :: nw prog.length :: nw (ctx.hiAt prog.length) :: uw :: dw :: nw ds.length :: npc :: gn :: gt :: nw g.length :: r)) Q X s := by
  have f1 := hF.lo; have f2 := hF.tp; have f3 := hF.t8
  have hpl : prog.length + g.length < 2 ^ 21 := by omega
  have hzh := z.th; have x8 := x.t8
  obtain ⟨hb1, hb2, hb3⟩ := hb
  have hroot : (s0.mem 292057776296).toNat + 4 * ctx.names.length ≤ x.top := by
    obtain ⟨-, -, -, ⟨root, c3, ⟨-, -, r3⟩, -⟩, -⟩ := hF.im
    rw [c3]; exact r3
  obtain ⟨hi, hhi⟩ : ∃ hi, hi = ctx.hiAt prog.length := ⟨_, rfl⟩
  have hhn : hi = ctx.nP + ctx.names.length + prog.length := hhi
  rw [← hhi] at hQ ⊢
  refine wp_count (a := 0) (b := 14) (n := g.length) (by omega) (fun i vs s5 => i ≤ g.length ∧ ∃ y : Kx V G g0 s5, vs = nw i :: di :: ho :: top :: ff :: pp :: nw prog.length :: nw hi :: uw :: dw :: nw ds.length :: npc :: gn :: gt :: nw g.length :: r ∧
      x.Le x.top (FrZ t) y ∧ z.top ≤ y.top ∧ y.Frm ctx pp (frHoles hi us ds (g.take i) prog) (t + 32 * i) ∧ y.Ts di (ds.map (·.replaceFVars (nestHoleImg ctx prog))) ∧ y.Fil ho (g.length + 1) (fun j => j < i) (fun j => (frVars hi g).getD j (.sort .zero)))
    (fun i vs s2 ⟨h1, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0)
    ⟨Nat.zero_le _, z, rfl, xz.no, Nat.le_refl _, hF.no xz (Nat.le_refl _), hd, .start ⟨hb1, hb2, hb3⟩ fun j _ => Nat.not_lt_zero j⟩
  · rintro i vs s5 hi' ⟨-, y, rfl, y1, y2, y3, y4, y5⟩
    obtain ⟨v, v1, v2⟩ := (y1.nma hg (Nat.le_refl _)).ld (j := i) (by rw [List.length_map]; exact hi')
    obtain ⟨u, u1, u2⟩ := (y1.ts ht (Nat.le_refl _)).ld (j := i) (by rw [List.length_map]; exact hi')
    rw [List.getElem_map] at v2 u2
    refine wp_ev v1 (wp_ev u1 (wp_popS ?_))
    show wp (PM.call (Fd C Nm.prog _ [3, v, uw, 0]) _ _) _ _ _
    rw [Fd_ndmk G.hctx]
    have yd : y.Le y.top NoW y.dec.dec := y.le_dec.trans y.dec.le_dec (Nat.le_refl _)
    refine wp_call ((y.dec.dec.const (yd.nm v2) ((y1.trans yd.no y1.top).lvs hu)).imp (fun hd1 s6 ⟨a, a1, a2⟩ => ?_) fun _ _ _ q => wp_throw q)
    have a2 : a.D hd1 (.const g[i].1 us) := a2
    have ya : y.Le y.top NoW a := yd.trans a1 (Nat.le_refl _)
    refine wp_popS ?_
    show wp (PM.call (Fd C Nm.prog _ [hd1, di, nw ds.length]) _ _) _ _ _
    rw [Fd_xo_apps' G.hctx]
    have il : (ds.map (·.replaceFVars (nestHoleImg ctx prog))).length = ds.length := List.length_map _
    rw [← il]
    have ad := a.le_dec (k := a.top) (Z := NoW)
    refine wp_call ((a.dec.apps (ad.den a2) ((ya.trans ad ya.top).ts y4 (Nat.le_refl _)) (by rw [il]; exact hl)).imp (fun im s7 ⟨b, b1, b2⟩ => ?_) fun _ _ _ q => wp_throw q)
    rw [il]
    have b2 : b.D im _ := b2
    have yb : y.Le y.top NoW b := (ya.trans ad ya.top).trans b1 (Nat.le_trans ya.top ad.top)
    refine wp_popS ?_
    show wp (PM.call (Nm.l_ix_pi_count C u) _ _) _ _ _
    refine b.callR (b.dec.piCount ((yb.trans b.le_dec yb.top).den u2)) fun n s8 c c1 c1t _ hn => ?_
    subst hn
    have yc : y.Le y.top NoW c := yb.trans (c1 b.top NoW) yb.top
    have hn32 : g[i].2.piBinders.1.length < 2 ^ 32 := by have := y.pis_lt _ u2; omega
    -- the record
    have hs : frHoles hi us ds (g.take (i + 1)) prog = { key := ⟨g[i].1, us, ds⟩, base := hi, nIdx := g[i].2.piBinders.1.length } :: frHoles hi us ds (g.take i) prog := by
      rw [List.take_succ_eq_append_getElem hi']; exact frHoles_snoc
    have hpr : (frHoles hi us ds (g.take i) prog).length = i + prog.length := by rw [frHoles_len, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi')]
    have him : nestHoleImg ctx (frHoles hi us ds (g.take (i + 1)) prog) (ctx.hiAt (frHoles hi us ds (g.take i) prog).length) = some (Expr.mkAppN (.const g[i].1 us) (ds.map (·.replaceFVars (nestHoleImg ctx prog)))) := by
      rw [List.take_succ_eq_append_getElem hi', frHoles_len]
      exact holeImg_fr hdf
    rw [hs] at him
    obtain ⟨m1, p1, m2, p2, m3, p3, m4, p4, m5, p5, m6, p6, m7, p7, d, d1, d2, d3⟩ := c.frPut (y3.no yc (Nat.le_refl _)) (by omega) (h0 := { key := ⟨g[i].1, us, ds⟩, base := hi, nIdx := g[i].2.piBinders.1.length }) hn32 ((c1 0 NoW).den b2) him (by rw [hpr]; omega) v uw dw (nw ds.length)
      (e := pp + (nw prog.length + nw i) <<< (5 : Nat)) (by rw [hpr, nwA, Nat.add_comm])
    refine wp_upd p1 (wp_upd p2 (wp_upd p3 (wp_upd p4 (wp_upd p5 (wp_upd p6 (wp_upd p7 (wp_popS ?_)))))))
    show wp (PM.call (Fd C Nm.prog _ [nw hi + nw i, u]) _ _) _ _ _
    rw [nwA, Fd_xo_fvar G.hctx]
    have cd : c.Le c.top (FrZ t) d.dec := (d1.mono (Nat.le_refl _) fun q hq => by unfold FrZ; omega).trans d.le_dec.no (Nat.le_of_eq d2.symm)
    have yd2 : y.Le y.top (FrZ t) d.dec := yc.no.trans cd yc.top
    refine wp_call ((d.dec.xfvar (i := hi + i) (by omega) (yd2.den u2)).imp (fun h s9 ⟨e, e1, e2⟩ => ?_) fun _ _ _ q => wp_throw q)
    have e2 : e.D h (.fvar (hi + i) g[i].2) := e2
    have de : d.Le d.top NoW e := d.le_dec.trans e1 (Nat.le_refl _)
    have ye : y.Le y.top (FrZ t) e := yd2.trans e1.no (Nat.le_trans yd2.top (Nat.le_refl _))
    obtain ⟨m8, k1, k2, a8, k3, k4, k5⟩ := (y5.move ye (Nat.le_refl _)).put (j := i) (by omega) (show e.D h ((frVars hi g).getD i (.sort .zero)) by rw [frVars_get hi']; exact e2) (Z := NoW)
    have hoi := ad4_toNat (p := ho) (i := i) (by omega)
    have xe : x.Le x.top (FrZ t) e := y1.trans ye y1.top
    have yet := ye.top
    refine wp_upd k1 (wp_pure ⟨hi', a8, ?_, ?_, by omega, ?_, ?_, ?_⟩)
    · show (nw i + 1) :: _ = _; rw [nw_add1]
    · exact xe.trans (k3.mono (by omega) fun _ q => q.elim) (Nat.le_refl _)
    · rw [hs, show t + 32 * (i + 1) = t + 32 * i + 32 by omega]
      refine (d3.no de (Nat.le_refl _)).low (k := ho.toNat / 8 * 8) k3 ?_
      rw [xe.ps _ (by unfold Pst; decide) (by unfold FrZ; rw [show (292057776296 : W).toNat = 292057776296 from rfl]; omega)]; omega
    · refine Kx.Frd.ts (H := fun a => a < di.toNat) (fun q q1 q2 q3 q4 => k2 q q1 fun e => q4 ?_) k3 (ye.ts y4 (Nat.le_refl _)) fun a a1 a2 a3 => by omega
      rw [e, hoi]; omega
    · refine k5.re fun j _ hj => ⟨?_, rfl⟩
      show j < i ∨ j = i
      omega
  rintro vs s5 ⟨-, y, rfl, y1, y2, y3, y4, y5⟩
  rw [List.take_length] at y3
  exact hQ _ y y1 y2 y3 (y5.ts (by rw [frVars_len]; omega) (fun j hj => by rwa [frVars_len] at hj) fun j hj => getDE hj)
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.Frm.low
#print axioms ConPanqueque.Lift.Front.Kx.frRecs
