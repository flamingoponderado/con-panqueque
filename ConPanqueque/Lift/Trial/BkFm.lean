import ConPanqueque.Lift.Trial.BkWh
import ConPanqueque.Lift.Trial.BkOq

/-!
# Trial: the type of a former at its telescope

**`Kx.xclose`**: `xo_close` is `closeTelescope` (`closeLams`).  **`Kx.redFormer`**: `ind_reduced_former` is con-leche's
`reducedFormer`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms absN kindOf)
open NM.Blk (closeB closeB' closeB_eq closeB'_snoc close_range)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- **One more cell of an array of terms.** -/
theorem Kx.Ts.push {x : Kx V G g0 s} {p : W} {ts : List Expr} {n : Nat} (h : x.Ts p ts) (hb : x.Buf p n) (hl : ts.length < n) {w : W} {t : Expr} (hw : x.D w t) :
    ∃ m', ConPanqueque.Lift.st32 C s.mem (ad4 p ts.length) w = some m' ∧ ∃ y : Kx V G g0 (⟨m', s.clock, s.ffi⟩ : St σ), (∀ Z, x.Le (p.toNat / 8 * 8) Z y) ∧ y.top = x.top ∧ y.Ts p (ts ++ [t]) := by
  obtain ⟨m', e1, e2, e3, y, y1, y2⟩ := x.wst hb hl (x.args_lt _ hw).2
  have hx := x.th
  have at' : ∀ {i : Nat}, i < n → (ad4 p i).toNat = p.toNat + 4 * i := fun hi => ad4_toNat (by have := hb.2.2; omega)
  refine ⟨m', e1, y, y1, y2, ?_⟩
  obtain ⟨ws, h1, h2, h3⟩ := h
  refine ⟨ws ++ [w], fun j hj => ?_, by rw [List.length_append, List.length_append, h2]; rfl, fun j hj hj' => ?_⟩
  · rw [List.length_append, List.length_singleton] at hj ⊢
    refine ⟨⟨hb.1, hb.2.1, by rw [y2]; have := hb.2.2; omega⟩, ?_⟩
    by_cases c : j < ws.length
    · rw [List.getElem_append_left c]
      exact (e3 _ (by rw [at' (by omega)]; have := hb.1; omega) fun q => by have := congrArg BitVec.toNat q; rw [at' (by omega), at' (by omega)] at this; omega).trans (h1 j c).2
    · obtain rfl : j = ws.length := by omega
      rw [List.getElem_concat_length rfl, h2]; exact e2
  · rw [List.length_append, List.length_singleton] at hj
    by_cases c : j < ws.length
    · rw [List.getElem_append_left c, List.getElem_append_left (by omega)]
      exact (y1 NoW).den (h3 j c (by omega))
    · obtain rfl : j = ws.length := by omega
      rw [List.getElem_concat_length rfl, List.getElem_append_right (by omega)]
      simp only [h2, Nat.sub_self, List.getElem_cons_zero]
      exact (y1 NoW).den hw

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- **`xo_close`.** -/
theorem Kx.xclose (x : Kx V G g0 s) (lam : Bool) {ds : List Expr} {i : Nat} (hl : i + ds.length ≤ 2 ^ 30) {dp N : W} {body : Expr} (hN : x.D N body) (h2 : x.Ts dp ds) :
    wp (Nm.l_xo_close C (if lam then 5 else 6) dp (nw ds.length) (nw i) N) (x.Ret NoW (IsN (closeB (mkB lam) i ds 0 body))) X s := by
  dsimp only [Nm.l_xo_close, Nm.s_xo_close]
  rw [Fd_xo_absr' G.hctx]
  refine wp_retS (x.call (x.dec.absr (d := i) (c := nw 0) (by omega) ((x.le_dec (k := 0) (Z := NoW)).den hN)) fun r s1 y y1 y2 => ?_)
  refine wp_popS (wp_seqS (wp_while (fun vs s2 => ∃ (z : Kx V G g0 s2) (j : Nat) (r : W) (E : Expr), vs = [nw j, r, (if lam then 5 else 6), dp, nw ds.length, nw i, N] ∧ x.Le x.top NoW z ∧ j ≤ ds.length ∧ z.D r E ∧ closeB (mkB lam) i ds 0 body = closeB' (mkB lam) i (ds.take j) 0 E) ?_
      ⟨y, ds.length, r, _, rfl, y1, Nat.le_refl _, y2, by rw [List.take_length, closeB_eq, Nat.zero_add]; rfl⟩))
  rintro vs s2 ⟨z, j, r, E, rfl, z1, z2, z3, z4⟩
  refine ⟨_, rfl, fun e => ?_, fun e => ?_⟩
  · obtain rfl : j = 0 := (nwZ (by omega)).1 e
    refine wp_pure ⟨z, z1, ?_⟩
    show z.D r _
    rw [z4, List.take_zero]; exact z3
  · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have : j ≠ 0 := fun q => e (by show nw j = 0; rw [q]; rfl)
                                                   omega⟩
    have ej : nw (j + 1) - 1 = nw j := nwS (a := j + 1) (b := 1) (by omega)
    show wp _ _ _ _
    nrm
    obtain ⟨d, k1, k2⟩ := ((z1.trans z.le_dec z1.top).ts h2 (Nat.le_refl _)).ld (j := j) (by omega)
    rw [ej]
    refine wp_ev (a := d) k1 ?_
    rw [Fd_xo_absr' G.hctx]
    refine z.dec.call (z.dec.dec.absr (d := i) (c := nw 0) (by omega) ((z.dec.le_dec (k := 0) (Z := NoW)).den k2)) fun w s3 u u1 u2 => ?_
    have zu : z.Le z.top NoW u := z.le_dec.trans u1 (Nat.le_refl _)
    rw [Fd_ndmk G.hctx]
    refine wp_popS (u.call (u.dec.bnd lam ((u.le_dec (k := 0) (Z := NoW)).den u2) ((u.le_dec (k := 0) (Z := NoW)).den (zu.den z3))) fun r' s4 v v1 v2 => wp_pure ⟨v, j, r', _, rfl, z1.trans (zu.trans v1 zu.top) z1.top, by omega, v2, ?_⟩)
    rw [z4, take_snoc (by omega), closeB'_snoc, List.length_take, Nat.min_eq_left (by omega), Nat.zero_add]
    rfl

theorem Fd_xo_close (hctx : CtxOK C Nm.prog Nm.exns) (a b c d e : W) : Fd (σ := σ) C Nm.prog (nm [120, 111, 95, 99, 108, 111, 115, 101]) [a, b, c, d, e] = Nm.l_xo_close C a b c d e := by unfold Fd; rw [Nm.F_xo_close hctx]; rfl

theorem whnfTele_step {ops : CheckerOps CheckM} {env : Env} {i m : Nat} {e dom body : Expr} {r : List Expr × Level} (h : ops.whnf env i e = .ok (.forallE dom body)) (h' : whnfTelescope ops env (i + 1) m (body.instantiate1 (.fvar i dom)) = .ok r) :
    whnfTelescope ops env i (m + 1) e = .ok (dom :: r.1, r.2) := by
  rw [whnfTelescope]; simp only [h, bind, Except.bind, h']; rfl

theorem whnfTele_end {ops : CheckerOps CheckM} {env : Env} {i : Nat} {e : Expr} {u : Level} (h : ops.whnf env i e = .ok (.sort u)) : whnfTelescope ops env i 0 e = .ok ([], u) := by
  rw [whnfTelescope]; simp only [h, bind, Except.bind]; rfl

/-- `w` is the type `t` at its reduced telescope of `n` binders. -/
def Kx.RedOf (y : Kx V G g0 s) (t : Expr) (n : Nat) (w : W) : Prop := ∃ t', y.D w t' ∧ ∀ (ops : CheckerOps CheckM) (cv : ConstantVal) (env' : Env), NM.Blk.EnvX G.env env' → ops.whnf = ConLeche.whnf .verified false → cv.type = t → reducedFormer ops env' cv n = .ok { cv with type := t' }

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`ind_reduced_former`.** -/
theorem Kx.redFormer (x : Kx V G g0 s) (hw : x.Wc) {ty : W} {t : Expr} {n : Nat} (hn : n < 2 ^ 40) (hd : x.D ty t) (hcl : t.looseBVarsBounded 0 = true) : wp (Nm.l_ind_reduced_former C ty (nw n)) (x.Ret NoW (fun w _ y => y.RedOf t n w)) X s := by
  dsimp only [Nm.l_ind_reduced_former, Nm.s_ind_reduced_former]
  have n64 : (nw n).toNat = n := by unfold nw; rw [BitVec.toNat_ofNat]; omega
  -- the room for the domains
  refine wp_retS (wp_seqS (wp.imp (Q := fun r s1 => s1.mem = s.mem ∧ s1.ffi = s.ffi ∧ ∃ kp : W, r = .norm [kp, ty, nw n] ∧ (kp ≠ 0 → n < 2 ^ 24)) ?_ (fun r s1 h => ?_) fun _ _ _ q => q))
  · refine wp_ite (fun _ => wp_pure ⟨rfl, rfl, 0, rfl, fun h => absurd rfl h⟩) fun h => wp_pure ⟨rfl, rfl, 1, rfl, fun _ => ?_⟩
    refine Nat.lt_of_not_le fun q => h (BitVec.le_def.2 ?_)
    rw [n64]; exact q
  obtain ⟨m1, f1, kp, rfl, hk⟩ := h
  obtain ⟨y, xy⟩ : ∃ y : Kx V G g0 s1, ∀ k, x.Le k NoW y := ⟨x.still m1 f1, fun k => x.le_still m1 f1⟩
  show wp _ _ _ _
  refine wp_popS (wp_seqS (wp.imp (Q := fun r s2 => ∃ (z : Kx V G g0 s2) (p : W), r = .norm [p, kp, ty, nw n] ∧ x.Le x.top NoW z ∧ (kp ≠ 0 → z.Buf p (n + 1) ∧ x.top ≤ p.toNat / 8 * 8)) ?_ (fun r s2 h => ?_) fun _ _ _ q => q))
  · refine wp_ite (fun h => wp_pure ⟨y, 0, rfl, xy _, fun q => absurd h q⟩) fun h => ?_
    have hk := hk h
    show wp (PM.call (Nm.l_xalloc C ((nw n + 1) <<< (2 : Nat))) _ _) _ _ _
    rw [show nw n + 1 = nw (n + 1) by rw [← nwA]; rfl]
    refine wp_call ((y.dec.room (n := n + 1) (by omega)).imp (fun p s3 ⟨z, z1, z2, z3⟩ => wp_pure ⟨z, p, rfl, ((xy _).trans y.le_dec (Nat.le_refl _)).trans z1 (xy 0).top, fun _ => ⟨z3, ?_⟩⟩) fun _ _ _ q => wp_throw q)
    have z2 : p.toNat = y.top := z2
    have := y.t8; have := (xy 0).top; omega
  obtain ⟨z, p, rfl, xz, hb⟩ := h
  show wp _ _ _ _
  refine wp_popS (wp_seqS (wp_while (fun vs s3 => ∃ (u : Kx V G g0 s3) (ds : List Expr) (e : W) (E : Expr), vs = [e, nw ds.length, p, kp, ty, nw n] ∧ ds.length ≤ n ∧ x.Le x.top NoW u ∧ u.D e E ∧ E.looseBVarsBounded 0 = true ∧
      (kp ≠ 0 → u.Buf p (n + 1) ∧ u.Ts p ds) ∧ ∀ (ops : CheckerOps CheckM) (env' : Env), NM.Blk.EnvX G.env env' → ops.whnf = ConLeche.whnf .verified false → ∀ r, whnfTelescope ops env' ds.length (n - ds.length) E = .ok r → whnfTelescope ops env' 0 n t = .ok (ds ++ r.1, r.2)) ?_
    ⟨z, [], ty, t, rfl, Nat.zero_le _, xz, xz.den hd, hcl, fun h => ⟨(hb h).1, .nil⟩, fun _ _ _ _ r h => h⟩))
  rintro vs s3 ⟨u, ds, e, E, rfl, hi, xu, u1, u2, u3, u4⟩
  have hi64 : (nw ds.length).toNat = ds.length := by unfold nw; rw [BitVec.toNat_ofNat]; omega
  have lti : nw ds.length < nw n ↔ ds.length < n := by rw [BitVec.lt_def, hi64, n64]
  refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
  · have hge : ds.length = n := by have : ¬ ds.length < n := fun h => if1.1 q (lti.2 h); omega
    show wp (PM.call (Fd C Nm.prog _ [e]) _ _) _ _ _
    rw [Fd_nw_whnf G.hctx]
    refine u.call (u.dec.whnf (((xu.trans u.le_dec xu.top)).wc hw) ((u.le_dec (k := 0) (Z := NoW)).den u1) u2) fun w s4 v v1 ⟨E', v2, v3, v4⟩ => ?_
    obtain ⟨tg, a, b, c, r, -, vw⟩ := Den.view v2
    refine wp_ev r.tg (wp_ite (fun _ => wp_throw (G.hE _ _)) fun h2 => ?_)
    refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun hkp => wp_popS ?_
    have h2 : nw tg = 2 := Classical.byContradiction h2
    obtain ⟨b1, b2⟩ := u3 hkp
    have xv := xu.trans v1 xu.top
    show wp (PM.call (Fd C Nm.prog _ [6, p, nw n, 0, w]) _ _) _ _ _
    rw [Fd_xo_close G.hctx, ← hge]
    refine v.call (v.dec.xclose false (i := 0) (by have := hk hkp; omega) ((v.le_dec (k := 0) (Z := NoW)).den v2) ((v1.trans v.le_dec v1.top).ts b2 (Nat.le_refl _))) fun w' s5 v' g1 g2 => wp_pure ⟨v', xv.trans g1 xv.top, _, g2, fun ops cv env' he ho ht => ?_⟩
    obtain ⟨l, rfl⟩ : ∃ l, E' = .sort l := by
      cases vw <;> first | exact ⟨_, rfl⟩ | exact absurd h2 (by decide) | (have := nw_inj (b := 2) (by omega) (by decide) h2; omega)
    have := u4 ops env' he ho _ (by rw [hge, Nat.sub_self]; exact whnfTele_end (by rw [ho]; exact v4 env' he _))
    rw [← hge, List.append_nil] at this
    simp only [reducedFormer, ht, this, bind, Except.bind, pure, Except.pure]
    rw [close_range]; rfl
  · have hlt : ds.length < n := Classical.byContradiction fun h => q (if1.2 fun h' => h (lti.1 h'))
    show wp (PM.call (Fd C Nm.prog _ [e]) _ _) _ _ _
    rw [Fd_nw_whnf G.hctx]
    refine u.dec.call (u.dec.dec.whnf ((((xu.trans u.le_dec xu.top)).trans u.dec.le_dec xu.top).wc hw) ((u.dec.le_dec (k := 0) (Z := NoW)).den ((u.le_dec (k := 0) (Z := NoW)).den u1)) u2) fun w s4 v v1 ⟨E', v2, v3, v4⟩ => ?_
    obtain ⟨tg, a, b, c, r, -, vw⟩ := Den.view v2
    refine wp_ev r.tg (wp_ite (fun _ => wp_throw (G.hE _ _)) fun h6 => ?_)
    have h6 : nw tg = 6 := Classical.byContradiction h6
    have uv : u.Le u.top NoW v := u.le_dec.trans v1 (Nat.le_refl _)
    have xv := xu.trans uv xu.top
    obtain ⟨F, B, rfl⟩ : ∃ F B, E' = .forallE F B := by
      cases vw <;> first | exact ⟨_, _, rfl⟩ | exact absurd h6 (by decide) | (have := nw_inj (b := 6) (by omega) (by decide) h6; omega)
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at v3
    -- the domain is kept
    refine wp_popS (wp_seqS (wp.imp (Q := fun r s5 => ∃ (v' : Kx V G g0 s5), r = .norm [w, e, nw ds.length, p, kp, ty, nw n] ∧ x.Le x.top NoW v' ∧ v'.D w (.forallE F B) ∧ (kp ≠ 0 → v'.Buf p (n + 1) ∧ v'.Ts p (ds ++ [F]))) ?_ (fun r s5 h => ?_) fun _ _ _ q => q))
    · refine wp_ite (fun h => wp_pure ⟨v, rfl, xv, v2, fun q => absurd h q⟩) fun h => ?_
      obtain ⟨b1, b2⟩ := u3 h
      obtain ⟨a', b', l1, -, -, -, d1, -⟩ := v2.two (.inr (.inr rfl))
      obtain ⟨m', e1, v', g1, g2, g3⟩ := (uv.ts b2 (Nat.le_refl _)).push (uv.buf' b1) (by omega) d1
      exact wp_ev l1 (wp_upd e1 (wp_pure ⟨v', rfl, xv.trans (g1 _) (hb h).2, (g1 NoW).den v2, fun _ => ⟨⟨b1.1, b1.2.1, by rw [g2]; exact (uv.buf' b1).2.2⟩, g3⟩⟩))
    obtain ⟨v', rfl, xv', d0, hT⟩ := h
    show wp _ _ _ _
    obtain ⟨a', b', l1, l2, -, -, d1, d2⟩ := d0.two (.inr (.inr rfl))
    refine wp_ev l1 ?_
    show wp (PM.call (Fd C Nm.prog _ [nw ds.length, a']) _ _) _ _ _
    rw [Fd_xo_fvar G.hctx]
    refine v'.call (v'.dec.xfvar (by omega) ((v'.le_dec (k := 0) (Z := NoW)).den d1)) fun fv s6 z6 g1 g2 => ?_
    obtain ⟨a'', b'', -, l2, -, -, -, d2⟩ := (g1.den d0).two (.inr (.inr rfl))
    refine wp_ev l2 (wp_popS (wp_seqS ?_))
    show wp (PM.call (Fd C Nm.prog _ [b'', fv]) _ _) _ _ _
    rw [Fd_xo_inst1 G.hctx]
    refine z6.call (z6.dec.inst1 ((z6.le_dec (k := 0) (Z := NoW)).den d2) ((z6.le_dec (k := 0) (Z := NoW)).den g2)) fun e2 s7 z7 j1 j2 => wp_pure (wp_pure ?_)
    have vz := g1.trans j1 g1.top
    have cf : (Expr.fvar ds.length F).looseBVarsBounded 0 = true := rfl
    have j2 : z7.D e2 (B.instantiateLift [.fvar ds.length F]) := j2
    rw [NM.Blk.instLift_one cf] at j2
    have hlen : (ds ++ [F]).length = ds.length + 1 := by simp
    refine ⟨z7, ds ++ [F], e2, _, ?_, by omega, xv'.trans vz xv'.top, j2, Expr.looseBVarsBounded_instantiate1_gen cf v3.2, fun h => ⟨vz.buf' (hT h).1, vz.ts (hT h).2 (Nat.le_refl _)⟩, fun ops env' he ho r hr => ?_⟩
    · show [e2, nw ds.length + 1, p, kp, ty, nw n] = _
      rw [hlen, ← nwA]; rfl
    · rw [hlen] at hr
      have := u4 ops env' he ho _ (by rw [show n - ds.length = (n - (ds.length + 1)) + 1 by omega]; exact whnfTele_step (by rw [ho]; exact v4 env' he _) hr)
      rw [this, List.append_assoc]; rfl

theorem Fd_redFormer (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 114, 101, 100, 117, 99, 101, 100, 95, 102, 111, 114, 109, 101, 114]) [a, b] = Nm.l_ind_reduced_former C a b := by unfold Fd; rw [Nm.F_ind_reduced_former hctx]; rfl
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.redFormer
