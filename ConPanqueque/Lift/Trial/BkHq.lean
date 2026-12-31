import ConPanqueque.Lift.Trial.BkHp

/-!
# Trial: a stored family at a class's parameters

**`Kx.outInst`**: `ind_outside_inst` is `targetOutsideInst`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Verify
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The family `I` at `us`, `ds` has `n` index binders and ends in the sort `s`. -/
def OutTy (env : Env) (I : Name) (us : List Level) (ds : List Expr) (n : Nat) (s : Level) : Prop :=
  (∀ (ops : CheckerOps CheckM) (fe : FEnv), EnvX env fe.env → FndX env fe.find? → ops.whnf = ConLeche.whnf .verified false → targetOutsideInst ops fe I us ds = .ok (n, s)) ∧
    ∀ cv caps, env.find? I = some (.indInfo cv caps) → us.length = cv.levelParams.length

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **`ind_outside_inst`.** -/
theorem Kx.outInst (x : Kx V G g0 s) (hw : x.Wc)
    {c u a : W} {I : Name} {us : List Level} {ds : List Expr} (hc : x.Nm c I) (hu : x.Lz u us) (ha : x.Ts a ds) (hl : ds.length < 2 ^ 32) (hcl : ∀ a ∈ ds, a.looseBVarsBounded 0 = true) :
    wp (Nm.l_ind_outside_inst C c u a (nw ds.length)) (fun w s' => ∃ (y : Kx V G g0 s') (n : Nat) (sl : Level), x.Le x.top NoW y ∧ y.Lv w sl ∧ s'.mem 68719478576 = nw n ∧ n < 2 ^ 32 ∧ OutTy G.env I us ds n sl) X s := by
  obtain ⟨j, rfl, hj2, hjn⟩ := hc
  obtain ⟨w, w1, w2, -, -, -⟩ := x.rowK hj2
  have hc : x.Nm (nw j) I := ⟨j, rfl, hj2, hjn⟩
  rw [hjn] at w2
  dsimp only [Nm.l_ind_outside_inst, Nm.s_ind_outside_inst]
  refine wp_ev w1 (wp_ev w2 (wp_ite (fun _ => wp_throw (G.hE _ _)) fun k4 => ?_))
  obtain ⟨cv, caps, hI⟩ := kindOf_ind (Classical.not_not.1 k4)
  obtain ⟨w', t, r, e1, -, -, -, -, -, e5, e6⟩ := x.indRow hc hI
  obtain rfl : w = w' := Option.some.inj (w1.symm.trans e1)
  obtain ⟨l1, l2⟩ := x.lsLen hu
  refine wp_ev l1 (wp_ev w1 (wp_ev e5 (wp_ite (fun _ => wp_throw (G.hE _ _)) fun hlen => wp_retS ?_)))
  have hlen : us.length = cv.levelParams.length := nw_inj l2 e6 (Classical.not_not.1 hlen)
  rw [Fd_ind_family_tele G.hctx]
  have xd : x.Le x.top NoW x.dec := x.le_dec
  refine x.call (x.dec.famTele (xd.wc hw) (xd.nm hc) hI) fun t1 s1 z y1 ⟨t', y2, y3⟩ => ?_
  obtain ⟨w', _, r, e1, -, -, -, e3, e4, -⟩ := z.indRow (y1.nm hc) hI
  refine wp_ev e1 (wp_ev e3 (wp_popS ?_))
  show wp (PM.call (Fd C Nm.prog _ [t1, r, u]) _ _) _ _ _
  rw [Fd_xo_instlv G.hctx]
  have zd : z.Le z.top NoW z.dec := z.le_dec
  refine z.call (z.dec.instlvZ (zd.den y2) (zd.nms e4) (zd.lz (y1.lz hu)) hlen) fun t2 s3 v v1 v2 => wp_popS ?_
  show wp (PM.call (Fd C Nm.prog _ [nw ds.length, t2, a, 0]) _ _) _ _ _
  rw [Fd_ix_inst_pis G.hctx]
  have xv : x.Le x.top NoW v := y1.trans v1 y1.top
  have vd : v.Le v.top NoW v.dec := v.le_dec
  have xvd : x.Le x.top NoW v.dec := xv.trans vd xv.top
  refine wp_call ((v.dec.instPis hl hcl (out := 0) (vd.den v2) (xvd.ts ha (Nat.le_refl _)) (.inl rfl) (fun q => absurd rfl q) (k := v.top) (.inl rfl) (Nat.le_refl _)).imp (fun nt s4 ⟨u1, u2, u3⟩ => wp_ite (fun _ => wp_throw (G.hE _ _)) fun hr => wp_popS ?_) fun _ _ _ q => wp_throw q)
  obtain ⟨-, d1, ty, hI1, -, hty, -⟩ := u3.resolve_left fun q => hr q.1
  have hI2 : instPisWith ds (t'.instantiateLevelParams cv.levelParams us) = some ty := by rw [instMax_with, hI1]; rfl
  have xu : x.Le x.top NoW u1 := xv.trans (vd.trans u2 (Nat.le_refl _)) xv.top
  clear hI1 u2 xvd vd xv v1 v2 zd e1 e3 e4 y1 y2
  refine u1.callR (u1.dec.piCount ((u1.le_dec (k := 0) (Z := NoW)).den hty)) fun wn s5 b b1 b1t _ hwn => wp_popS ?_
  subst hwn
  have hb := (b1 0 NoW).den hty
  have hn32 := b.pis_lt _ hb
  have hn32 : ty.piBinders.1.length < 2 ^ 32 := by omega
  refine wp_call ((b.dec.strip (k := b.top) bdrPi (n := ty.piBinders.1.length) hn32 ((b.le_dec (k := 0) (Z := NoW)).den hb) (.inl rfl) (.inl rfl)).imp (fun cn s7 ⟨e, e1', e2, e3⟩ => ?_) fun _ _ _ q => wp_throw q)
  obtain ⟨ds0, hst⟩ := strip_all ty
  rcases e3 with ⟨-, q⟩ | ⟨-, ds1, r1, q, -, e4, -⟩
  · exact nomatch hst.symm.trans q
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hst.symm.trans q))
  have xe : x.Le x.top NoW e := (xu.trans (b1 u1.top NoW) xu.top).trans (b.le_dec.trans e1' (Nat.le_refl _)) (by have := xu.top; omega)
  obtain ⟨tg, av, k1, k2, k3⟩ := e.vSort e4
  refine wp_ev k1 (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q2 => ?_)
  obtain ⟨-, lv, hs, hlv⟩ := k3.resolve_right fun h => q2 h.1
  obtain ⟨m1, f, f1, f2⟩ := e.rcel (a := 68719478576) (nw ty.piBinders.1.length) (by decide) (by decide)
  obtain ⟨m2, g, g1, g2⟩ := f.rcel (a := 68719478584) nt (by decide) (by decide)
  have eg : ∀ k, e.Le k NoW g := fun k => (f1 k).trans (g1 k) (Nat.le_refl _)
  refine wp_upd m1 (wp_upd m2 ?_)
  obtain ⟨tg', av', k1', k2', k3'⟩ := g.vSort ((eg 0).den e4)
  obtain ⟨-, lv', hs', hlv'⟩ := k3'.resolve_right fun h => h.2 _ hs
  obtain rfl : lv = lv' := by rw [hs] at hs'; exact Expr.sort.inj hs'
  refine wp_ev k2' (wp_pure ⟨g, _, lv, xe.trans (eg _) (Nat.le_refl _), hlv', ?_, hn32, fun ops fe h3 h4 h5 => ?_, fun cv' caps' h => ?_⟩)
  · show upd1 (upd1 s7.mem 68719478576 (nw ty.piBinders.1.length)) 68719478584 nt 68719478576 = _
    simp [upd1]
  · have hpb : ty.piBinders.2 = .sort lv := (pi_snd ty).trans hs
    unfold targetOutsideInst
    rw [h4.1 _ _ hI]
    simp only [bind, Except.bind, y3 ops fe.env h3 h5, hI2]
    rw [show ty.piBinders = (ty.piBinders.1, ty.piBinders.2) from rfl, hpb]
    rfl
  · obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj (hI.symm.trans h)); exact hlen
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.outInst
