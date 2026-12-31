import ConPanqueque.Lift.Trial.BkHa
import ConPanqueque.Lift.Trial.BkBc

/-!
# Trial: the positivity stage, first part

**`Kx.Nc.wx`**: the state of the block phase gives the static context of the walk.
**`Kx.uniRun`**: the loop of `ind_block_positivity` that is `nestUniform`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Verify
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The check of one constructor, from its parts. -/
theorem uniOk_of {ctx : NestCtx} {cv : ConstantVal} {e : Expr} (hl : cv.levelParams = ctx.lps) (h1 : cv.type.piDomsOcc ctx.names ctx.nP (ctx.hiAt 0) ctx.nP = false) (h2 : instPisWith (nestPhs ctx.nP) cv.type = some e)
    (h3 : (e.replaceApps (nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP).nestOcc ctx.names 0 0 = false) : nestUniformOk ctx cv = true := by
  unfold nestUniformOk nestRootCanon nestCanonCrest
  rw [h1, hl, Expr.instantiateLevelParams_self, h2]
  simp only [Option.map_some, h3]; rfl

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat} {F : Name → Nat → W} {cv tv : List Expr} {p : W} {cap : Nat} {es : List QE} {b : Nat}

theorem BlE.nctx_names (B : BlE) (ns : List Nat) (cv tv : List Expr) (s0 : Level) (f : Name → Option ConstantInfo) : (B.nctx ns cv tv s0 f).names = B.names := BlE.shc_names ns cv

/-- **The static context of the walk.** -/
theorem Kx.Nc.wx {x : Kx V G g0 s} {s0 : Level} (hn : x.Nc B ns cv tv s0 b) (h : x.Phw pl B ns F cv p cap es b) (hq : QlK s.mem) (hs : x.Lv (s.mem 292057776224) s0) (ha : x.Als) (f : Name → Option ConstantInfo) :
    x.Wx (B.nctx ns cv tv s0 f) (qC es) (qT es) := by
  have hN := B.nctx_names ns cv tv s0 f
  have hL : (B.nctx ns cv tv s0 f).lps = B.lps := BlE.lps0 h.ph.nt0 ns cv s0
  have hnl : B.names.length = B.tys.length := List.length_map ..
  have hnt := h.ph.tab.ntl
  have hnp := hn.np
  obtain ⟨Lp, l1, l2, l3, l4⟩ := h.ph.lpb
  have st : ∀ i, i < Lp.length → x.Sty (align8 (ad4 (s.mem 292057776192) i)) := fun i hi => .inr (.inr (l4 i hi))
  refine ⟨h.ph.s0, h.ph.wc, ⟨h.ph.tab.np, by rw [hN, hnl]; exact h.ph.tab.nt, ?_, ?_⟩, ?_, hnp, hs, ⟨p, Lp, h.ph.tl.toQB h.ph.im h.ph.f8 h.ph.s0 ⟨hq.1, hq.2, l2, fun i hi => (st i hi).kpa⟩ st, l1.trans hL.symm⟩, ?_, ?_, ?_, hn.bd, ha⟩
  · obtain ⟨a, a1, a2, -⟩ := h.mp.mn
    exact ⟨a, a1, by rw [hN]; exact a2⟩
  · rw [hN, hnl]; show B.np + _ < _; omega
  · rw [hN, hnl]; exact hnt
  · intro p' p1 p2 p3
    rw [hN, hnl]
    refine ⟨h.ph.tab.np, h.ph.tab.nt, by show B.np + _ + _ < _; omega, ?_, ⟨p1, p2, by omega⟩, fun j hj => absurd hj (Nat.not_lt_zero _), fun i hi => ?_⟩
    · obtain ⟨a, a1, -, a3⟩ := hn.im
      have hil := B.ims_len tv
      have hb : a.toNat % 4 = 0 ∧ 283467841536 ≤ a.toNat ∧ a.toNat + 4 * B.tys.length ≤ x.top := by
        obtain ⟨ws, w1, w2, -⟩ := a3
        rw [hil] at w2
        have h0 := h.ph.nt0
        have := (w1 0 (by omega)).1
        rwa [w2] at this
      refine ⟨a, a1, hb, fun j hj => ?_⟩
      obtain ⟨w, w1, w2⟩ := a3.ld (j := j) (by omega)
      refine ⟨w, _, w1, ?_, w2⟩
      show (if B.np ≤ B.np + j ∧ B.np + j < B.np + (B.nctx ns cv tv s0 f).names.length + 0 then _ else none) = _
      rw [ite_eq_left ⟨by omega, by rw [hN]; omega⟩]
      have e1 : (B.ims tv)[j]'(by omega) = B.imF tv j := by unfold BlE.ims; simp
      rw [e1]
      show some (Expr.mkAppN (.const ((B.nctx ns cv tv s0 f).names.getD (B.np + j - B.np) .anonymous) ((B.nctx ns cv tv s0 f).lps.map .param)) tv) = _
      rw [hN, hL, Nat.add_sub_cancel_left]
      unfold BlE.imF
      congr 4
      show (B.tys.map (·.nm)).getD j _ = (B.tys.getD j default).nm
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
    · show (if B.np ≤ i ∧ i < B.np + (B.nctx ns cv tv s0 f).names.length + 0 then _ else none) = _
      refine ite_eq_right fun q => ?_
      rw [hN] at q
      have hi : i < B.np ∨ B.np + B.tys.length + 0 ≤ i := hi
      omega
  · intro i hi
    rw [hN, hnl] at hi
    have e : (B.nctx ns cv tv s0 f).nIdxs.getD i 0 = ns.getD i 0 := by
      show (List.map _ (List.map _ _)).getD i 0 = _
      rw [List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl
    rw [e]
    exact ⟨h.ph.ix i hi, by have := h.ph.il i hi; omega⟩
  · rw [hN]
    exact h.ph.im.mem h.ph.f1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **The uniform occurrences**: every constructor passes `nestUniformOk`. -/
theorem Kx.uniRun (x : Kx V G g0 s) {ctx : NestCtx} {q : QCtx} {T : Nat → Expr} (hW : x.Wx ctx q T) {l : List (ConstantVal × Nat)} {cd us phs nt np n : W} (hnt : nt = nw ctx.names.length) (hnp : np = nw ctx.nP) (hnn : n = nw l.length)
    (hD : x.Dsc cd l) (c8 : cd.toNat % 8 = 0) (c1 : 283467841536 ≤ cd.toNat) (c2 : cd.toNat + 16 * l.length ≤ x.top) (hp : x.Ts phs (nestPhs ctx.nP)) (hu : x.Lz us (ctx.lps.map .param)) (hl : ∀ c ∈ l, c.1.levelParams = ctx.lps) {Q : SR → St σ → Prop}
    (hQ : ∀ s' (y : Kx V G g0 s'), x.Le x.top NoW y → (∀ c ∈ l, nestUniformOk ctx c.1 = true) → Q (.norm [n, phs, us, cd, n, np, nt]) s') :
    wp (PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 4 0 then 1 else 0)) (fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 3 0 + x.getD 0 0 <<< (4 : Nat) + 4)) fun v => PM.popS (fun vs => vs.tail.tail.tail) ((PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 8 0 then 1 else 0)) (fun x => PM.ev (fun s => ld8 C s.mem (x.getD 1 0 <<< (4 : Nat) + 12)) fun v => (if v ≠ 6 then PM.pure (SR.brk x) else PM.pure (SR.norm x)).seqS fun x => PM.ev (fun s => ld32 C s.mem (x.getD 1 0 <<< (4 : Nat))) fun y => (Fd C Nm.prog (nm [110, 101, 115, 116, 95, 111, 99, 99]) [y, x.getD 8 0 + x.getD 9 0]).call (fun w => if w = 0 then PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 1 0 <<< (4 : Nat) + 4)) fun v => PM.pure (SR.norm ((x.set 1 v).set 0 (x.getD 0 0 + 1))) else PM.throw (nm [69, 114, 114]) 18) PM.throw) (0 :: v :: v :: x)).seqS fun x => (Fd C Nm.prog (nm [105, 120, 95, 105, 110, 115, 116, 95, 112, 105, 115]) [x.getD 8 0, x.getD 2 0, x.getD 4 0, 0]).call (fun w => if w = 0 then PM.throw (nm [69, 114, 114]) 18 else PM.popS List.tail (((Fd C Nm.prog (nm [105, 120, 95, 114, 97, 112, 112]) [w, x.getD 5 0, x.getD 8 0, 0, x.getD 9 0]).call (fun w => PM.pure (SR.norm (w :: x))) PM.throw).seqS fun x => PM.ev (fun s => ld64 C s.mem 292057776272) fun y => (Fd C Nm.prog (nm [120, 111, 95, 110, 101, 115, 116, 95, 111, 99, 99]) [x.getD 0 0, y, x.getD 10 0, 0, 0]).call (fun w => if w = 0 then PM.pure (SR.norm (x.set 4 (x.getD 4 0 + 1))) else PM.throw (nm [69, 114, 114]) 18) PM.throw)) PM.throw)) [0, phs, us, cd, n, np, nt]) Q X s := by
  subst hnt hnp hnn
  have hlt := hW.lt; have hnP := hW.np
  have hxh := x.th
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  obtain ⟨hi, hhi⟩ : ∃ hi, hi = ctx.nP + ctx.names.length := ⟨_, rfl⟩
  have hh0 : ctx.hiAt 0 = hi := hhi.symm
  refine wp_count (a := 0) (b := 4) (n := l.length) (by omega) (fun k vs s2 => k ≤ l.length ∧ vs = [nw k, phs, us, cd, nw l.length, nw ctx.nP, nw ctx.names.length] ∧ ∃ y : Kx V G g0 s2, x.Le x.top NoW y ∧ ∀ c ∈ l.take k, nestUniformOk ctx c.1 = true)
    (fun i vs s2 ⟨h1, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, x, .refl _, fun _ q => nomatch q⟩
  · rintro k vs s2 hk ⟨-, rfl, y, y1, y2⟩
    have hkl : l[k]? = some l[k] := List.getElem?_eq_getElem hk
    have hcm := List.getElem_mem hk
    have htk := List.take_succ_eq_append_getElem hk
    generalize l[k] = c at hkl hcm htk
    have yd := y1.trans (y.le_dec (k := y.top)) y1.top
    obtain ⟨_, t, _, -, -, t1, t2, -⟩ := yd.dsc (Nat.le_refl _) hD c8 c1 c2 k c hkl
    refine wp_ev t1 (wp_popS (wp_seqS ?_))
    refine wp.imp (Q := fun r s3 => ∃ (z : Kx V G g0 s3) (a N : W), r = .norm [a, N, t, nw k, phs, us, cd, nw l.length, nw ctx.nP, nw ctx.names.length] ∧ x.Le x.top NoW z ∧ z.D t c.1.type ∧ c.1.type.piDomsOcc ctx.names ctx.nP hi ctx.nP = false) ?_ (fun r s3 h => ?_) fun _ _ _ q => q
    · refine wp_count (a := 0) (b := 8) (n := ctx.nP) (by omega) (fun a vs s3 => a ≤ ctx.nP ∧ ∃ (z : Kx V G g0 s3) (N : W) (e : Expr), vs = [nw a, N, t, nw k, phs, us, cd, nw l.length, nw ctx.nP, nw ctx.names.length] ∧ x.Le x.top NoW z ∧ z.D t c.1.type ∧ z.D N e ∧
          c.1.type.piDomsOcc ctx.names ctx.nP hi ctx.nP = e.piDomsOcc ctx.names ctx.nP hi (ctx.nP - a))
        (fun i vs s2 ⟨h1, _, _, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, y.dec, t, _, rfl, yd, t2, t2, rfl⟩
      · rintro a vs s3 ha ⟨-, z, N, e, rfl, z1, zt, z2, z3⟩
        obtain ⟨tg, g1, g2⟩ := z2.tag6
        refine wp_ev (a := nw tg) g1 (wp_seqS ?_)
        refine wp_ite (fun q => wp_pure ?_) fun q => wp_pure ?_
        · have hf : e.piDomsOcc ctx.names ctx.nP hi (ctx.nP - a) = false := by
            obtain ⟨m, hm⟩ : ∃ m, ctx.nP - a = m + 1 := ⟨ctx.nP - a - 1, by omega⟩
            rw [hm]
            cases e with
            | forallE f a => exact absurd (g2.2 ⟨f, a, rfl⟩) q
            | _ => rfl
          exact ⟨z.dec, nw a, N, rfl, z1.trans z.le_dec z1.top, (z.le_dec (k := 0) (Z := NoW)).den zt, z3.trans hf⟩
        obtain ⟨f, d, rfl⟩ := g2.1 (Classical.not_not.1 q)
        obtain ⟨u, v, u1, u2, -, -, u3, u4⟩ := z2.two (.inr (.inr rfl))
        have zd : z.Le z.top NoW z.dec.dec := z.le_dec.trans z.dec.le_dec (Nat.le_refl _)
        have xz := z1.trans zd z1.top
        show wp (PM.ev _ _) _ _ _
        refine wp_ev u1 ?_
        show wp (PM.call (Fd C Nm.prog _ [u, nw ctx.nP + nw ctx.names.length]) _ _) _ _ _
        rw [Fd_nest_occ G.hctx, nwA, ← hhi]
        refine wp_call ((z.dec.dec.nOcc (X := X) (hW.nn.le xz (Nat.le_refl _) fun _ q => q.elim) (zd.den u3) (hi := hi) (by omega) (by omega)).imp (fun w s4 ⟨o1, o, o2, _⟩ => ?_) fun _ _ _ q => wp_throw q)
        refine wp_ite (fun w0 => ?_) fun _ => wp_throw (G.hE _ _)
        have zo := zd.trans (o2 _) (Nat.le_refl _)
        obtain ⟨u', v', -, v2, -, -, -, v4⟩ := (zo.den z2).two (.inr (.inr rfl))
        refine wp_ev v2 (wp_pure ⟨ha, o, v', d, ?_, z1.trans zo z1.top, zo.den zt, v4, ?_⟩)
        · show [nw a + 1, v', _, _, _, _, _, _, _, _] = _; rw [e1]
        · obtain ⟨m, hm⟩ : ∃ m, ctx.nP - a = m + 1 := ⟨ctx.nP - a - 1, by omega⟩
          rw [z3, hm, show ctx.nP - (a + 1) = m by omega]
          show (f.nestOcc _ _ _ || _) = _
          rw [obw0.1 (o1.symm.trans w0), Bool.false_or]
      · rintro vs s3 ⟨-, z, N, e, rfl, z1, zt, z2, z3⟩
        rw [Nat.sub_self] at z3
        exact ⟨z, _, N, rfl, z1, zt, z3.trans rfl⟩
    obtain ⟨z, a, N, rfl, z1, zt, hocc⟩ := h
    -- the parameters put in
    show wp (PM.call (Fd C Nm.prog _ [nw ctx.nP, t, phs, 0]) _ _) _ _ _
    rw [Fd_ix_inst_pis G.hctx]
    have xd := z1.trans (z.le_dec (k := z.top)) z1.top
    have hip := z.dec.instPis (as := nestPhs ctx.nP) (out := 0) (by rw [nestPhs_len]; omega) (fun a ha => by
      simp only [nestPhs, List.mem_map] at ha
      obtain ⟨i, -, rfl⟩ := ha
      rfl) ((z.le_dec (k := 0) (Z := NoW)).den zt) (xd.ts hp (Nat.le_refl _)) (.inl rfl) (fun q => absurd rfl q) (k := z.top) (.inl rfl) (Nat.le_refl _)
    rw [nestPhs_len] at hip
    refine wp_call (hip.imp (fun w s4 ⟨c, c1, c3⟩ => ?_) fun _ _ _ q => wp_throw q)
    refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun w0 => ?_
    obtain ⟨B1, B2, m1, -, m2, -⟩ := (c3.resolve_left fun q => w0 q.1).2
    have xc := xd.trans c1 xd.top
    refine wp_popS (wp_seqS ?_)
    show wp (PM.call (Fd C Nm.prog _ [w, us, nw ctx.nP, 0, nw ctx.names.length]) _ _) _ _ _
    rw [Fd_ix_rapp G.hctx]
    have xcd := xc.trans (c.le_dec (k := c.top)) xc.top
    refine wp_call ((c.dec.rapp (n := ctx.nP) ((c.le_dec (k := 0) (Z := NoW)).den m2) (xcd.lz hu) (.inl ⟨rfl, xcd.mem hW.mb fun _ q => q.elim⟩) (xcd.s0 (fun q => q) hW.z0) (by omega)).imp (fun w2 s5 ⟨d, f1, f2⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
    have xe := xcd.trans f1 xcd.top
    have nn := hW.nn.le xe (Nat.le_refl _) fun _ q => q.elim
    obtain ⟨mn, a1, a2⟩ := nn.mn
    show wp (PM.ev _ _) _ _ _
    refine wp_ev ((d.dmC _ _ (by decide)).trans (congrArg some a1)) ?_
    show wp (PM.call (Fd C Nm.prog _ [w2, mn, nw ctx.names.length, 0, 0]) _ _) _ _ _
    rw [Fd_xo_nest_occ G.hctx]
    refine wp_call ((d.dec.nestOccW (lo := 0) (hi := 0) (by decide) (Nat.le_refl _) (by decide) ((d.le_dec (k := 0) (Z := NoW)).den f2) (.inr ((d.le_dec (k := d.top) (Z := NoW)).nma a2 (Nat.le_refl _)))).imp (fun w3 s6 ⟨o1, e, e3, _⟩ => ?_) fun _ _ _ q => wp_throw q)
    refine wp_ite (fun w30 => wp_pure ⟨hk, ?_, e, xe.trans (d.le_dec.trans (e3 _) (Nat.le_refl _)) xe.top, fun c' hc' => ?_⟩) fun _ => wp_throw (G.hE _ _)
    · show [nw k + 1, _, _, _, _, _, _] = _; rw [e1]
    · rw [htk] at hc'
      rcases List.mem_append.1 hc' with q | q
      · exact y2 c' q
      · obtain rfl := List.mem_singleton.1 q
        exact uniOk_of (hl _ hcm) (by rw [hh0]; exact hocc) (by rw [instMax_with, m1]; rfl) (obw0.1 (o1.symm.trans w30))
  · rintro vs s2 ⟨-, rfl, y, y1, y2⟩
    rw [List.take_length] at y2
    exact hQ _ y y1 y2
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.Nc.wx
#print axioms ConPanqueque.Lift.Front.Kx.uniRun
