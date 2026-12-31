import ConPanqueque.Lift.Checker.BkMc
import ConPanqueque.Lift.Checker.BkMp
import ConPanqueque.Lift.Checker.BkKp
import ConPanqueque.Lift.Checker.BkJs

/-!
# `ind_rec_ty_check`

**`Kx.recTyChk`**: an accepting run compares the stored type of a recursor with the generated one, binder by binder (`RtyR`).
**`tyChk_of`**: then `recTyCheck` passes.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem Fd_ind_rec_ty_check (hctx : CtxOK C Nm.prog Nm.exns) (a b c : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 114, 101, 99, 95, 116, 121, 95, 99, 104, 101, 99, 107]) [a, b, c] = Nm.l_ind_rec_ty_check C a b c := by unfold Fd; rw [Nm.F_ind_rec_ty_check hctx]; rfl

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {q : QCtx} {T : Nat → Expr} {p lpp nlp : W} {Lp : List W}

/-- Equal, or found equal by a query. -/
def EqR (env : Env) (M : Name → List Nat → V) (q : QCtx) (T : Nat → Expr) (a b : Expr) : Prop := a = b ∨ ∃ cx d us, Asked env M q T cx d 1 us a b

/-- **The stored type `A` against the generated one `E`**, at `n` binders. -/
def RtyR (env : Env) (M : Name → List Nat → V) (q : QCtx) (T : Nat → Expr) (n : Nat) (A E : Expr) : Prop :=
  ∃ sf sr gd gr, openPisAtFvars n A 0 = some (sf, sr) ∧ instMax sf E = some (gd, gr) ∧ sf.length = n ∧ gd.length = n ∧ (∀ j (h : j < sf.length) (h' : j < gd.length), EqR env M q T sf[j].fvarTypeD gd[j]) ∧ EqR env M q T sr gr

/-- **`recTyCheck` passes.** -/
theorem tyChk_of {env env' : Env} {M : Name → List Nat → V} {q q' : QCtx} {T T' : Nat → Expr} {ps : List Name} {A E : Expr} {n : Nat} (h : CvQ env M q T ps A) (hI : QIn q env env' (some ps)) (hQ : QHasT q T env') (hc : A.looseBVarsBounded 0 = true) (hf : A.hasFvar = false) (hf' : E.hasFvar = false)
    (hr : RtyR env M q' T' n A E) (hQ' : QHasT q' T' env') (rec : Name) (u : Level) : recTyCheck (semOps V env M u) (mkFEnv env') rec ps n A E = .ok () := by
  obtain ⟨cx, d, us, h1, h2⟩ := h
  obtain ⟨r1, r2⟩ := h1.says hI
  obtain ⟨t', v, e1, e2, -⟩ := semSort_ok (s := u) (h2.row hQ r1 0)
  obtain ⟨sf, sr, gd, gr, o1, o2, l1, l2, d1, d2⟩ := hr
  have k1 : recDomsAt (semOps V env M u) env' rec sf gd 0 n = .ok () := doms_of (by omega) (by omega) fun i h h' _ _ => eqOk (d1 i h h') hQ' u i
  have k2 := eqOk d2 hQ' u n
  have r1 : A.constsResolveF (mkFEnv env') = true := by rw [constsResolveF_eq]; exact r1
  have k3 : recTyOpened (semOps V env M u) env' rec n (some (sf, sr)) (some (gd, gr)) = .ok () := by
    unfold recTyOpened
    simp only [k1, k2, bind, Except.bind, pure, Except.pure, ite_true]
  unfold recTyCheck
  simp only [hc, hf, hf', r1, r2, mkFEnv_env, e1, e2, o1, Option.bind_some, instMax_at, o2, k3, Bool.not_false, Bool.and_true, Bool.and_self, bind, Except.bind, pure, Except.pure, ite_true]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- **`ind_rec_ty_check`.** -/
theorem Kx.recTyChk (x : Kx V G g0 s) (Y : Gy G) (h : QB x q T p lpp nlp Lp) {a b : W} {A E : Expr} (ha : x.D a A) (hb : x.D b E) {n : Nat} (hn : n + 1 < 2 ^ 32) :
    wp (Nm.l_ind_rec_ty_check C a b (nw n)) (fun _ s' => ∃ y : Kx V G g0 s', x.Le x.top QsW y ∧ ∀ m, y.P m → x.P m ∧ RtyR G.env m.M q T n A E) X s := by
  dsimp only [Nm.l_ind_rec_ty_check, Nm.s_ind_rec_ty_check]
  refine wp_retS ?_
  show wp (PM.call (Nm.l_xalloc C ((nw n + 1) <<< (2 : Nat))) _ _) _ _ _
  rw [nw_succ]
  refine wp_call ((x.dec.room (n := n + 1) hn).imp (fun o1 s1 ⟨y, y1, y2, y3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have xy : x.Le x.top NoW y := x.le_dec.trans y1 (Nat.le_refl _)
  have y2 : o1.toNat = x.top := y2
  have h8 := x.t8
  have b1 : y.Buf o1 n := ⟨y3.1, y3.2.1, by have := y3.2.2; omega⟩
  refine wp_popS ?_
  show wp (PM.call (Fd C Nm.prog _ [nw n, a, nw 0, o1]) _ _) _ _ _
  rw [Fd_ix_open_pis G.hctx]
  refine wp_call ((y.dec.openPis (n := n) (i := 0) (by omega) (by decide) ((y.le_dec (k := 0) (Z := NoW)).den (xy.den ha)) (by exact b1) (k := x.top) (by omega)).imp (fun w1 s2 ⟨z, z1, z2⟩ => ?_) fun _ _ _ q => wp_throw q)
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun w0 => ?_
  obtain ⟨-, sf, sr, o2, hl, hsr, hsf⟩ := z2.resolve_left fun q => w0 q.1
  have yz : y.Le x.top NoW z := (y.le_dec (k := x.top)).trans z1 (Nat.le_refl _)
  have xz : x.Le x.top NoW z := xy.trans yz (Nat.le_refl _)
  refine wp_popS ?_
  show wp (PM.call (Nm.l_xalloc C (nw (n + 1) <<< (2 : Nat))) _ _) _ _ _
  refine wp_call ((z.dec.room (n := n + 1) hn).imp (fun o3 s3 ⟨u, u1, u2, u3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have zu : z.Le z.top NoW u := z.le_dec.trans u1 (Nat.le_refl _)
  have u2 : o3.toNat = z.top := u2
  have b2 : u.Buf o3 n := ⟨u3.1, u3.2.1, by have := u3.2.2; omega⟩
  have hz8 := z.t8
  have hzt : o1.toNat + 4 * n ≤ z.top := Nat.le_trans b1.2.2 yz.top
  have hut := u.th
  have hub := u3.2.2
  refine wp_popS ?_
  show wp (PM.call (Fd C Nm.prog _ [nw n, b, o1, o3]) _ _) _ _ _
  rw [Fd_ix_inst_pis G.hctx, ← hl]
  have ud := u.le_dec (k := z.top) (Z := NoW)
  have zud : z.Le z.top NoW u.dec := zu.trans ud (Nat.le_refl _)
  refine wp_call ((u.dec.instPis (as := sf) (args := o1) (out := o3) (T := E) (k := z.top) (by omega) (opn_vars o2).2 (zud.den (xz.den hb)) (zud.ts hsf (Nat.le_refl _)) (.inr (by rw [hl]; exact b2)) (fun _ i j hi hj e => by
    have := congrArg BitVec.toNat e
    rw [ad4_toNat (by omega), ad4_toNat (by omega)] at this; omega) (.inr (by omega)) (by exact zud.top)).imp (fun w2 s4 ⟨v, v1, v2⟩ => ?_) fun _ _ _ q => wp_throw q)
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun w3 => ?_
  obtain ⟨-, gd, gr, i1, i2, hgr, hgd⟩ := v2.resolve_left fun q => w3 q.1
  rw [hl] at i2
  have hgd := hgd fun q => by have := u3.2.1; rw [q] at this; exact absurd this (by decide)
  have zv : z.Le z.top NoW v := zud.trans v1 (Nat.le_refl _)
  have xv : x.Le x.top NoW v := xz.trans zv xz.top
  have hsf := zv.ts hsf (Nat.le_refl _)
  have hsr := zv.den hsr
  have qv := h.no xv (Nat.le_refl _)
  refine wp_popS (wp_seqS ?_)
  refine wp_count (a := 0) (b := 7) (n := n) (by omega) (fun i vs s5 => i ≤ n ∧ vs = [nw i, w2, o3, w1, o1, a, b, nw n] ∧ ∃ f : Kx V G g0 s5, v.Le v.top QsW f ∧ ∀ m, f.P m → v.P m ∧ ∀ j (h : j < sf.length) (h' : j < gd.length), j < i → EqR G.env m.M q T sf[j].fvarTypeD gd[j])
    (fun i vs s2 ⟨h, q, _⟩ => by subst q; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, congrArg (fun k => [0, w2, o3, w1, o1, a, b, nw k]) hl, v, .refl _, fun m hm => ⟨hm, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩⟩
  · rintro i vs s5 hi ⟨-, rfl, f, f1, f2⟩
    have fd : v.Le v.top QsW f.dec := f1.trans (f.le_dec (k := v.top)) (Nat.le_refl _)
    have fd2 : v.Le v.top QsW f.dec.dec := fd.trans (f.dec.le_dec (k := v.top)) (Nat.le_refl _)
    obtain ⟨wa, j1, j2⟩ := (fd.ts hsf (Nat.le_refl _)).ld (j := i) (by omega)
    obtain ⟨k, U, ek⟩ := opn_fv o2 _ (List.getElem_mem (show i < sf.length by omega))
    rw [ek] at j2
    obtain ⟨wb, j3, -, j4⟩ := j2.fv
    obtain ⟨wc, j5, j6⟩ := (fd.ts hgd (Nat.le_refl _)).ld (j := i) (by omega)
    refine wp_ev (a := wa) (by exact j1) (wp_ev (a := wb) (by exact j3) (wp_ev (a := wc) (by exact j5) ?_))
    show wp (PM.call (Fd C Nm.prog _ [wb, wc]) _ _) _ _ _
    rw [Fd_q_eq G.hctx]
    have dd := f.dec.le_dec (k := 0) (Z := NoW)
    refine wp_call ((f.dec.dec.qEq Y (qv.qs fd2) (dd.den j4) (dd.den j6)).imp (fun e s6 ⟨g, g1, _, g3⟩ => wp_ite (fun _ => wp_throw (G.hE _ _)) fun e0 => wp_pure ?_) fun _ _ _ q => wp_throw q)
    refine ⟨hi, ?_, g, fd2.trans g1 fd2.top, fun m hm => ?_⟩
    · show [nw i + 1, _, _, _, _, _, _, _] = _; rw [nw_succ]
    obtain ⟨p1, p2⟩ := g3 m hm
    obtain ⟨p3, p4⟩ := f2 m ((f.le_dec (k := 0) (Z := NoW)).p m (dd.p m p1))
    refine ⟨p3, fun j h h' hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
    · exact p4 j h h' c
    · rw [ek]; exact p2 e0
  · rintro vs s5 ⟨-, rfl, f, f1, f2⟩
    show wp (PM.call (Fd C Nm.prog _ [w1, w2]) _ _) _ _ _
    rw [Fd_q_eq G.hctx]
    have fd : v.Le v.top QsW f.dec := f1.trans (f.le_dec (k := v.top)) (Nat.le_refl _)
    refine wp_call ((f.dec.qEq Y (qv.qs fd) (fd.den hsr) (fd.den hgr)).imp (fun e s6 ⟨g, g1, _, g3⟩ => wp_ite (fun _ => wp_throw (G.hE _ _)) fun e0 => wp_pure (X := X) ?_) fun _ _ _ q => wp_throw q)
    refine ⟨g, xv.no.trans (fd.trans g1 fd.top) xv.top, fun m hm => ?_⟩
    obtain ⟨p1, p2⟩ := g3 m hm
    obtain ⟨p3, p4⟩ := f2 m ((f.le_dec (k := 0) (Z := NoW)).p m p1)
    exact ⟨xv.p m p3, sf, sr, gd, gr, by rw [hl]; exact o2, i1, rfl, by rw [hl]; exact i2, fun j h h' => p4 j h h' (by omega), p2 e0⟩

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.tyChk_of
#print axioms ConPanqueque.Lift.Front.Kx.recTyChk
