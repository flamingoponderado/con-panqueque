import ConPanqueque.Lift.Trial.BkCd
import ConPanqueque.NM.Blk.FamRes

/-!
# Trial: a family at a key

**`Kx.keyCheck`**: `ind_family_key_check` is `familyKeyCheck`, at every model.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open ConLeche.Verify (StoredFacts)
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- **A family at a key**, typed at every model. -/
def KcR (env : Env) (M : Name → List Nat → V) (q : QCtx) (T : Nat → Expr) (f : Name → Option ConstantInfo) (I : Name) (us : List Level) (ds : List Expr) : Prop :=
  ∀ env' ps s0 d, Stg q T env env' ps → EnvX env env' → StoredFacts env' → familyKeyCheck (semOps V env M s0) env' f d I us ds = .ok ()

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`ind_family_key_check`.** -/
theorem Kx.keyCheck (x : Kx V G g0 s) (Y : Gy G) (hw : x.Wc) {q : QCtx} {T : Nat → Expr} {p lpp nlp : W} {Lp : List W} (qb : QB x q T p lpp nlp Lp) {f : Name → Option ConstantInfo} (hf : FndX G.env f)
    {c u a : W} {I : Name} {us : List Level} {ds : List Expr} (hc : x.Nm c I) (hu : x.Lz u us) (ha : x.Ts a ds) (hl : ds.length < 2 ^ 32) (hcl : ∀ a ∈ ds, a.looseBVarsBounded 0 = true) :
    wp (Nm.l_ind_family_key_check C c u a (nw ds.length)) (fun _ s' => ∃ y : Kx V G g0 s', x.Le x.top QsW y ∧ (∃ cv caps, G.env.find? I = some (.indInfo cv caps)) ∧ ∀ m, y.P m → x.P m ∧ KcR G.env m.M q T f I us ds) X s := by
  obtain ⟨j, hj⟩ := hc
  obtain ⟨w, w1, w2, -, -, -⟩ := x.rowK hj.2.1
  obtain ⟨rfl, hj2, hjn⟩ := hj
  have hc : x.Nm (nw j) I := ⟨j, rfl, hj2, hjn⟩
  rw [hjn] at w2
  dsimp only [Nm.l_ind_family_key_check, Nm.s_ind_family_key_check]
  refine wp_ev w1 (wp_ev w2 (wp_ite (fun _ => wp_throw (G.hE _ _)) fun k4 => ?_))
  obtain ⟨cv, caps, hI⟩ := kindOf_ind (Classical.not_not.1 k4)
  obtain ⟨w', t, r, e1, -, -, -, -, -, e5, e6⟩ := x.indRow hc hI
  obtain rfl : w = w' := Option.some.inj (w1.symm.trans e1)
  obtain ⟨l1, l2⟩ := x.lsLen hu
  refine wp_ev l1 (wp_ev w1 (wp_ev e5 (wp_ite (fun _ => wp_throw (G.hE _ _)) fun hlen => wp_retS ?_)))
  have hlen : us.length = cv.levelParams.length := nw_inj l2 e6 (Classical.not_not.1 hlen)
  rw [Fd_ind_family_tele G.hctx]
  have xd : x.Le x.top NoW x.dec := x.le_dec
  refine x.call (x.dec.famTele (xd.wc hw) (xd.nm hc) hI) fun t1 s1 y y1 ⟨t', y2, y3⟩ => ?_
  obtain ⟨w', _, r, e1, -, -, -, e3, e4, -⟩ := y.indRow (y1.nm hc) hI
  refine wp_ev e1 (wp_ev e3 (wp_popS ?_))
  show wp (PM.call (Fd C Nm.prog _ [t1, r, u]) _ _) _ _ _
  rw [Fd_xo_instlv G.hctx]
  have yd : y.Le y.top NoW y.dec := y.le_dec
  refine y.call (y.dec.instlvZ (yd.den y2) (yd.nms e4) (yd.lz (y1.lz hu)) hlen) fun t2 s2 z z1 z2 => wp_popS ?_
  show wp (PM.call (Fd C Nm.prog _ [t2, a, nw ds.length]) _ _) _ _ _
  rw [Fd_ind_spine G.hctx]
  have xz : x.Le x.top NoW z := y1.trans z1 y1.top
  have xzd : x.Le x.top NoW z.dec := xz.trans z.le_dec xz.top
  refine wp_call ((z.dec.spine Y (qb.move xzd (Nat.le_refl _) fun _ q => q.elim) ((z.le_dec (k := 0) (Z := NoW)).den z2) (xzd.ts ha (Nat.le_refl _)) hl hcl).imp (fun _ s3 ⟨v, v1, v2⟩ => wp_pure ⟨v, xzd.no.trans v1 xzd.top, ⟨cv, caps, hI⟩, fun m hm => ?_⟩) fun _ _ _ q => wp_throw q)
  obtain ⟨m1, m2⟩ := v2 m hm
  refine ⟨xzd.p m m1, fun env' ps s0 d h1 h2 h3 => ?_⟩
  have ht := y3 (semOps V G.env m.M s0) env' h2 rfl
  have hr := familyTelescope_res rfl h3 (h2.1 _ _ hI) ht
  rw [familyKeyCheck, hf.1 _ _ hI]
  simp only [hlen, ht, bind, Except.bind, ite_true, pure, Except.pure]
  exact m2 env' ps s0 d h1 (ConLeche.Verify.res_inst _ _ hr)
/-! ### The type of a container at a key -/

/-- **`nestInstType` answers `ty`**, whose index binders are its Π binders. -/
def InTy (env : Env) (ctx : NestCtx) (hi : Nat) (I : Name) (us : List Level) (ds : List Expr) (ty : Expr) : Prop :=
  ∀ (ops : CheckerOps CheckM) (env' : Env), EnvX env env' → ops.whnf = ConLeche.whnf .verified false → nestInstType ctx ops env' hi ⟨I, us, ds⟩ = .ok (ty.piBinders.1.length, ty)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **`nest_inst_type`.** -/
theorem Kx.instType (x : Kx V G g0 s) (hw : x.Wc) {ctx : NestCtx} (hf : FndX G.env ctx.find?) (hN : x.Nn ctx.names ctx.nP) (hS : x.Lv (s.mem 292057776224) ctx.sort) {hi : Nat} (h1 : ctx.nP ≤ hi) (h2 : hi < 2 ^ 32)
    {c u a : W} {I : Name} {us : List Level} {ds : List Expr} (hc : x.Nm c I) (hu : x.Lz u us) (ha : x.Ts a ds) (hl : ds.length < 2 ^ 32) (hcl : ∀ a ∈ ds, a.looseBVarsBounded 0 = true) :
    wp (Nm.l_nest_inst_type C (nw hi) c u a (nw ds.length)) (fun w s' => ∃ (y : Kx V G g0 s') (ty : Expr), x.Le x.top NoW y ∧ y.D w ty ∧ s'.mem 68719478576 = nw ty.piBinders.1.length ∧ ty.piBinders.1.length < 2 ^ 32 ∧ InTy G.env ctx hi I us ds ty) X s := by
  obtain ⟨j, rfl, hj2, hjn⟩ := hc
  obtain ⟨w, w1, w2, -, -, -⟩ := x.rowK hj2
  have hc : x.Nm (nw j) I := ⟨j, rfl, hj2, hjn⟩
  rw [hjn] at w2
  dsimp only [Nm.l_nest_inst_type, Nm.s_nest_inst_type]
  refine wp_ev w1 (wp_ev w2 (wp_ite (fun _ => wp_throw (G.hE _ _)) fun k4 => ?_))
  obtain ⟨cv, caps, hI⟩ := kindOf_ind (Classical.not_not.1 k4)
  obtain ⟨w', t, r, e1, -, -, -, -, -, e5, e6⟩ := x.indRow hc hI
  obtain rfl : w = w' := Option.some.inj (w1.symm.trans e1)
  obtain ⟨l1, l2⟩ := x.lsLen hu
  refine wp_ev l1 (wp_ev w1 (wp_ev e5 (wp_ite (fun _ => wp_throw (G.hE _ _)) fun hlen => wp_retS ?_)))
  have hlen : us.length = cv.levelParams.length := nw_inj l2 e6 (Classical.not_not.1 hlen)
  rw [Fd_ind_family_tele G.hctx]
  have xd : x.Le x.top NoW x.dec := x.le_dec
  refine x.call (x.dec.famTele (xd.wc hw) (xd.nm hc) hI) fun t1 s1 y y1 ⟨t', y2, y3⟩ => wp_popS (wp_seqS ?_)
  have yd : y.Le y.top NoW y.dec := y.le_dec
  -- the parameters are binders of the telescope
  refine wp_call ((y.dec.strip bdrPi hl (p := 0) (yd.den y2) (.inl rfl) (k := y.top) (.inl rfl)).imp (fun r1 s2 ⟨z, z1, _, z3⟩ => wp_ite (fun _ => wp_throw (G.hE _ _)) fun hr => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have hst : (t'.stripPis ds.length).isSome = true := by
    rcases z3 with ⟨q, _⟩ | ⟨_, d1, b1, q, _⟩
    · exact absurd q hr
    · rw [q]; rfl
  clear z3
  have yz : y.Le y.top NoW z := yd.trans z1 (Nat.le_refl _)
  have xz : x.Le x.top NoW z := y1.trans yz y1.top
  obtain ⟨w', _, r, e1, -, -, -, e3, e4, -⟩ := z.indRow (xz.nm hc) hI
  refine wp_ev e1 (wp_ev e3 ?_)
  show wp (PM.call (Fd C Nm.prog _ [t1, r, u]) _ _) _ _ _
  rw [Fd_xo_instlv G.hctx]
  have zd : z.Le z.top NoW z.dec := z.le_dec
  refine z.call (z.dec.instlvZ (zd.den (yz.den y2)) (zd.nms e4) (zd.lz (xz.lz hu)) hlen) fun t2 s3 v v1 v2 => wp_popS ?_
  show wp (PM.call (Fd C Nm.prog _ [nw ds.length, t2, a, 0]) _ _) _ _ _
  rw [Fd_ix_inst_pis G.hctx]
  have xv : x.Le x.top NoW v := xz.trans v1 xz.top
  have vd : v.Le v.top NoW v.dec := v.le_dec
  have xvd : x.Le x.top NoW v.dec := xv.trans vd xv.top
  refine wp_call ((v.dec.instPis hl hcl (out := 0) (vd.den v2) (xvd.ts ha (Nat.le_refl _)) (.inl rfl) (fun q => absurd rfl q) (k := v.top) (.inl rfl) (Nat.le_refl _)).imp (fun nt s4 ⟨u1, u2, u3⟩ => wp_ite (fun _ => wp_throw (G.hE _ _)) fun hr => wp_popS ?_) fun _ _ _ q => wp_throw q)
  obtain ⟨-, d1, ty, hI1, -, hty, -⟩ := u3.resolve_left fun q => hr q.1
  have hI2 : instPisWith ds (t'.instantiateLevelParams cv.levelParams us) = some ty := by rw [instMax_with, hI1]; rfl
  have xu : x.Le x.top NoW u1 := xv.trans (vd.trans u2 (Nat.le_refl _)) xv.top
  clear hI1 u2 xvd vd xv v1 v2 zd e1 e3 e4 xz yz z1 yd y1 y2
  -- the index binders
  refine wp_seqS (wp_while (fun vs s5 => ∃ (y : Kx V G g0 s5) (b cu : W) (pre : List Expr) (cur : Expr), vs = [b, cu, nw pre.length, nt, t2, t1, nw hi, nw j, u, a, nw ds.length] ∧ x.Le x.top NoW y ∧ y.D nt ty ∧ y.D cu cur ∧
    ty.piBinders = (pre ++ cur.piBinders.1, cur.piBinders.2) ∧ (b = 0 → ∀ e ∈ pre, e.nestOcc ctx.names ctx.nP hi = false)) ?_ ⟨u1, 0, nt, [], ty, rfl, xu, hty, hty, rfl, fun _ e q => nomatch q⟩)
  clear xu hty u3 u1
  rintro vs s5 ⟨y, b, cu, pre, cur, rfl, xy, hty, hcu, hp, ho⟩
  obtain ⟨tg, g1, g2⟩ := hcu.tag6
  refine ⟨if nw tg = 6 then 1 else 0, congrArg (fun o : Option W => o.bind fun x => some (if x = 6 then 1 else 0)) g1, fun q => ?_, fun q => ?_⟩
  · have hn : ∀ f a, cur ≠ .forallE f a := fun f a e => absurd (if1.1 q) (fun h => h (g2.2 ⟨f, a, e⟩))
    obtain ⟨p1, -⟩ := pi_not hn
    rw [p1] at hp
    obtain ⟨tg', av, k1, k2, k3⟩ := y.vSort hcu
    refine wp_ev k1 (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q2 => ?_)
    obtain ⟨-, lv, rfl, hlv⟩ := k3.resolve_right fun h => q2 h.1
    refine wp_ite (fun hb => ?_) fun _ => wp_throw (G.hE _ _)
    have ces : s5.mem 292057776224 = s.mem 292057776224 := xy.ps _ (by unfold Pst; decide) fun z => z.elim
    refine wp_ev k2 (wp_ev ((y.dmC _ _ (by decide)).trans (congrArg some ces)) (wp_seqS ?_))
    have yd : y.Le y.top NoW y.dec := y.le_dec
    refine wp_call ((y.dec.lvEq (yd.lv hlv) (yd.lv (xy.lv hS))).imp (fun e s6 ⟨z, z1, z2, z3⟩ => wp_ite (fun _ => wp_throw (G.hE _ _)) fun hr => wp_pure ?_) fun _ _ _ q => wp_throw q)
    have heq : Level.isEquiv lv ctx.sort = true := Classical.byContradiction fun h => hr (by rw [z3, ite_eq_right h])
    have xz : x.Le x.top NoW z := xy.trans (yd.trans (z1 _) (Nat.le_refl _)) xy.top
    have hzt : z.D nt ty := (z1 0).den (yd.den hty)
    obtain ⟨m1, v, v1, v2⟩ := z.rcel (a := 68719478576) (nw pre.length) (by decide) (by decide)
    have hl1 : ty.piBinders.1.length = pre.length := by rw [hp]; simp
    refine wp_upd m1 (wp_pure ⟨v, ty, xz.trans (v1 _) (Nat.le_refl _), (v1 0).den hzt, ?_, ?_, fun ops env' h3 h4 => ?_⟩)
    · rw [hl1]; exact upd1_self s6.mem 68719478576 (nw pre.length)
    · have := z.pis_lt _ hzt; omega
    · refine instType_ok (hf.1 _ _ hI) hlen (y3 ops env' h3 h4) hst hI2 (s := lv) (by rw [hp]) (fun e q => ho hb e ?_) heq
      rw [hp] at q; simpa using q
  · have h6 : nw tg = 6 := Classical.not_not.1 fun h => q (if1.2 h)
    obtain ⟨A, B, rfl⟩ := g2.1 h6
    obtain ⟨nA, nB, a1, a2, -, -, a3, a4⟩ := hcu.two (.inr (.inr rfl))
    have hp' : ty.piBinders = ((pre ++ [A]) ++ B.piBinders.1, B.piBinders.2) := by rw [hp]; simp [Expr.piBinders]
    refine wp_seqS (wp.imp (Q := fun r s6 => ∃ (z : Kx V G g0 s6) (b' : W), r = SR.norm [b', cu, nw pre.length, nt, t2, t1, nw hi, nw j, u, a, nw ds.length] ∧ x.Le x.top NoW z ∧ y.Le 0 NoW z ∧ (b' = 0 → ∀ e ∈ pre ++ [A], e.nestOcc ctx.names ctx.nP hi = false)) ?_ (fun r s6 h => ?_) fun _ _ _ q => q)
    · have yd : y.Le y.top NoW y.dec := y.le_dec
      refine wp_ite (fun hb => ?_) fun hb => wp_pure ⟨y.dec, b, rfl, xy.trans yd xy.top, y.le_dec, fun h => absurd h hb⟩
      refine wp_ev (a := nA) a1 ?_
      show wp (PM.call (Fd C Nm.prog _ [nA, nw hi]) _ _) _ _ _
      rw [Fd_nest_occ G.hctx]
      have ydd : y.Le y.top NoW y.dec.dec := yd.trans y.dec.le_dec (Nat.le_refl _)
      refine wp_call ((y.dec.dec.nOcc ((hN.le xy (Nat.le_refl _) fun _ q => q.elim).le ydd (Nat.le_refl _) fun _ q => q.elim) (ydd.den a3) h1 h2).imp (fun w' s6 ⟨e, z, z1, z2⟩ => wp_pure ⟨z, w', rfl, xy.trans (ydd.trans (z1 _) (Nat.le_refl _)) xy.top, (ydd.trans (z1 _) (Nat.le_refl _)).mono (Nat.zero_le _) fun _ q => q, fun h e' q => ?_⟩) fun _ _ _ q => wp_throw q)
      rcases List.mem_append.1 q with q | q
      · exact ho hb _ q
      · rw [List.mem_singleton.1 q]
        cases hc : A.nestOcc ctx.names ctx.nP hi with
        | false => rfl
        | true => rw [hc] at e; rw [h] at e; exact absurd e (by decide)
    · obtain ⟨z, b', rfl, xz, yz, hb'⟩ := h
      obtain ⟨-, nB', -, b2, -, -, -, b4⟩ := (yz.den hcu).two (.inr (.inr rfl))
      refine wp_ev (a := nB') b2 (wp_pure ⟨z, b', nB', pre ++ [A], B, ?_, xz, yz.den hty, b4, hp', hb'⟩)
      show [b', nB', nw pre.length + nw 1, _, _, _, _, _, _, _, _] = _
      rw [nwA, List.length_append]; rfl
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.keyCheck
#print axioms ConPanqueque.Lift.Front.Kx.instType
