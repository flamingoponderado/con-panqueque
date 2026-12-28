import ConPanqueque.Lift.Trial.BkMd
import ConPanqueque.Lift.Trial.BkKy

/-!
# Trial: `ind_gen_rule_ty`, `ind_rule_agree`

**`Kx.genRuleTy`**: `ind_gen_rule_ty` returns a term.  **`ruleAgr_of`**: what the queries of `ind_rule_agree` say is `ruleAgree`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk
open ConLeche.Model.Rules (frame_closed DefEqSem)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem Fd_ind_gen_rule_ty (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 103, 101, 110, 95, 114, 117, 108, 101, 95, 116, 121]) [a, b] = Nm.l_ind_gen_rule_ty C a b := by unfold Fd; rw [Nm.F_ind_gen_rule_ty hctx]; rfl
theorem Fd_ind_rule_agree (hctx : CtxOK C Nm.prog Nm.exns) (a b c d e : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 114, 117, 108, 101, 95, 97, 103, 114, 101, 101]) [a, b, c, d, e] = Nm.l_ind_rule_agree C a b c d e := by unfold Fd; rw [Nm.F_ind_rule_agree hctx]; rfl

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {q : QCtx} {T : Nat → Expr} {p lpp nlp : W} {Lp : List W}
variable {Ms : List TargetMajor} {js : List Nat} {ty : Nat → Expr} {nP : Nat} {el : Level} {PB : List Expr}

/-- **What `ind_rule_agree` finds**: the stored body `S` and the generated one `E` have the type `t`, and are equal. -/
structure RagR (env : Env) (M : Name → List Nat → V) (q : QCtx) (T : Nat → Expr) (S E t : Expr) : Prop where
  nf : t.hasFvar = false
  ty : ∃ cx d us, TypedQ env M q T cx d us t
  hs : ∃ cx d us, Asked env M q T cx d 2 us S t
  he : ∃ cx d us, Asked env M q T cx d 2 us E t
  eq : EqR env M q T S E

/-- **`ruleAgree` passes.** -/
theorem ruleAgr_of {env env' : Env} {M : Name → List Nat → V} {lps : List Name} {S E t : Expr} (h : RagR env M q T S E t) (hI : QIn q env env' none) (hQ : QHasT q T env') (h1 : S.looseBVarsBounded 0 = true) (h2 : S.hasFvar = false) (h3 : E.hasFvar = false) (h4 : S.allLevelParamsDefined lps = true)
    (rec ctor : Name) (u : Level) : ruleAgree (semOps V env M u) (mkFEnv env') rec ctor lps S E = .ok () := by
  obtain ⟨nf, ⟨cx, d, us, ht⟩, ⟨cx1, d1, us1, hs⟩, ⟨cx2, d2, us2, he⟩, hq⟩ := h
  have r1 : S.constsResolveF (mkFEnv env') = true := by rw [constsResolveF_eq]; exact (hs.sco hI).2.1
  have tb : t.looseBVarsBounded 0 = true := by obtain ⟨_, _, -, -, -, h4, -⟩ := ht; exact h4
  have k : (semOps V env M u).eqTyped env' 0 S E = .ok true := by
    refine semEqTy.2 fun env'' hx m hM _ φ => ?_
    have fr := fun σ' => frame_closed (V := V) (M := m.M) (φ := φ) (d := 0) (σ := σ') nf tb
    have hde : DefEqSem m.M φ 0 S E := by
      rcases hq with rfl | ⟨cx3, d3, us3, hq⟩
      · exact fun _ _ _ _ _ _ _ _ _ => rfl
      · exact (hq.says m hM (hQ.ext hx) φ).eq rfl 0
    refine eqTy_of (fr fun _ => SetTheory.pt).1 (Expr.fvarLeaves_eq_nil_of_not_hasFvar nf) (fun σ' => ?_) ((hs.says m hM (hQ.ext hx) φ).mem (by decide) (by decide) 0) ((he.says m hM (hQ.ext hx) φ).mem (by decide) (by decide) 0) hde
    obtain ⟨-, -, k⟩ := (ht.says m hM (hQ.ext hx) φ).2 0 (fr σ').1
    obtain ⟨k1, -, k3⟩ := k σ' (fr σ').2.2
    exact ⟨k1, SetTheory.IsTy_of_mem_univ (by simpa only [Sem.eval] using k3)⟩
  unfold ruleAgree
  simp only [h1, h2, h3, h4, r1, mkFEnv_env, k, Bool.not_false, Bool.and_true, Bool.and_self, bind, Except.bind, pure, Except.pure, if_true, ite_true]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **`ind_gen_rule_ty`** returns a term. -/
theorem Kx.genRuleTy (x : Kx V G g0 s) (h : x.GnS Ms js ty nP el) (hP : x.CpS PB) {c : Nat} (hc : c < Ms.length) {i0 : Nat} (hi0 : i0 < 2 ^ 20) {Y : ClassCtor} {n : Nat} (hY : x.CcR (ccN i0) Y n) :
    wp (Nm.l_ind_gen_rule_ty C (nw c) (ccN i0)) (x.Ret NoW fun w _ y => ∃ t, y.D w t) X s := by
  have hPl := hP.lt
  obtain ⟨e16, hnF⟩ := hY.nF
  obtain ⟨tw, t1, t2⟩ := hY.tD
  have h8 := x.t8
  dsimp only [Nm.l_ind_gen_rule_ty, Nm.s_ind_gen_rule_ty]
  refine wp_ev (a := nw PB.length) ((x.dm _ _ (by decide)).trans (congrArg some hP.rp)) (wp_ev (a := nw Y.nF) (by exact e16) (wp_retS ?_))
  show wp (PM.call (Nm.l_xalloc C ((nw Y.nF + 1) <<< (2 : Nat))) _ _) _ _ _
  rw [nw_succ]
  refine wp_call ((x.dec.room (n := Y.nF + 1) (by omega)).imp (fun o1 s1 ⟨y, y1, y2, y3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have xy : x.Le x.top NoW y := x.le_dec.trans y1 (Nat.le_refl _)
  have y2 : o1.toNat = x.top := y2
  have b1 : y.Buf o1 Y.nF := ⟨y3.1, y3.2.1, by have := y3.2.2; omega⟩
  obtain ⟨tw, t1, t2⟩ := (hY.no hi0 xy).tD
  refine wp_ev (a := tw) (by exact t1) (wp_popS ?_)
  show wp (PM.call (Fd C Nm.prog _ [nw Y.nF, tw, nw PB.length, o1]) _ _) _ _ _
  rw [Fd_ix_open_pis G.hctx]
  refine wp_call ((y.dec.openPisB (n := Y.nF) (i := PB.length) (by omega) (by omega) ((y.le_dec (k := 0) (Z := NoW)).den t2) (by exact b1) (k := x.top) (by omega)).imp (fun w1 s2 ⟨z, z1, z2⟩ => ?_) fun _ _ _ q => wp_throw q)
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun w0 => wp_popS ?_
  obtain ⟨-, fvs, R, o2, hl, hR, hfv, hbd⟩ := z2.resolve_left fun q => w0 q.1
  obtain ⟨ds, rfl, hdl⟩ := fvL_of o2
  have xz : x.Le x.top NoW z := (xy.trans (y.le_dec (k := x.top)) (Nat.le_refl _)).trans z1 (Nat.le_refl _)
  show wp (PM.call (Fd C Nm.prog _ [nw c, ccN i0, w1, o1]) _ _) _ _ _
  rw [Fd_ind_gen_concl G.hctx]
  have xzd := xz.trans (z.le_dec (k := x.top)) (Nat.le_refl _)
  have zd := z.le_dec (k := z.top) (Z := NoW)
  refine z.call (z.dec.genConcl (h.no xzd) hc hi0 (hY.no hi0 xzd) (zd.den hR) (zd.ts hfv (Nat.le_refl _)) hl) fun cw s3 u u1 u2 => wp_popS ?_
  have xu : x.Le x.top NoW u := xz.trans u1 xz.top
  show wp (PM.call (Nm.l_ix_fv_types C o1 (nw Y.nF)) _ _) _ _ _
  rw [← hdl]
  refine u.call (u.dec.fvTypes (ds := ds) ((u1.trans (u.le_dec (k := z.top)) (Nat.le_refl _)).ts (by exact hfv) (Nat.le_refl _)) (by omega)) fun tp s4 v v1 v2 => ?_
  have xv : x.Le x.top NoW v := xu.trans v1 xu.top
  have hPv := hP.no xv
  refine wp_ev (a := s4.mem 292057776504) (v.dm _ _ (by decide)) (wp_popS ?_)
  show wp (PM.call (Fd C Nm.prog _ [6, s4.mem 292057776504, nw PB.length, tp, nw ds.length, cw]) _ _) _ _ _
  rw [Fd_ix_close G.hctx, show ds.length = (ds.map (·.2)).length from (List.length_map ..).symm]
  have vd := v.le_dec (k := v.top) (Z := NoW)
  have k := v.dec.close false (ps := PB) (ds := ds.map (·.2)) (by rw [List.length_map, hdl]; omega) (vd.den (v1.den u2)) (vd.ts hPv.cp (Nat.le_refl _)) rfl (vd.ts v2 (Nat.le_refl _))
  refine v.call (Z := NoW) (Φ := IsN (closeB (mkB false) 0 (PB ++ ds.map (·.2)) 0 (cncE nP (js.getD c 0) Ms[c] Y.cv.name (fvL ds) R))) k fun w s5 e e1 e2 => ?_
  exact wp_pure (X := X) ⟨e, xv.trans e1 xv.top, _, e2⟩

variable {pl : Nat} {B : BlE}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`ind_rule_agree`.** -/
theorem Kx.ruleAgr (x : Kx V G g0 s) (Yg : Gy G) (qb : QB x q T p lpp nlp Lp) (hT : x.Tab pl B) {r : Nat} (hr : r < B.rcs.length) (h : x.GnS Ms js ty nP el) (hP : x.CpS PB) {c : Nat} (hc : c < Ms.length) {i0 : Nat} (hi0 : i0 < 2 ^ 20) {Y : ClassCtor} {n : Nat} (hY : x.CcR (ccN i0) Y n)
    {sw gw : W} {S E : Expr} (hs : x.D sw S) (hg : x.D gw E) :
    wp (Nm.l_ind_rule_agree C (nw r) sw gw (nw c) (ccN i0)) (fun _ s' => ∃ y : Kx V G g0 s', x.Le x.top QsW y ∧ (S.looseBVarsBounded 0 = true ∧ S.hasFvar = false ∧ E.hasFvar = false ∧ S.allLevelParamsDefined B.rcs[r].lps = true) ∧ ∀ m, y.P m → x.P m ∧ ∃ t, RagR G.env m.M q T S E t) X s := by
  dsimp only [Nm.l_ind_rule_agree, Nm.s_ind_rule_agree]
  refine wp_retS ?_
  refine wp_call ((x.dec.loose (a := sw) ((x.le_dec (k := 0) (Z := NoW)).den hs)).imp (fun rr s1 ⟨v, v1, v2, v3⟩ => wp_ite (fun r0 => ?_) fun _ => wp_throw (G.hE _ _)) fun _ _ _ q => wp_throw q)
  have hcl := v3 r0
  have xv : ∀ k, x.Le k NoW v := fun k => x.le_dec.trans (v1 k) (Nat.le_refl _)
  have hsv := (xv 0).den hs
  have hgv := (xv 0).den hg
  obtain ⟨fl, f1, f2⟩ := (v.via (Z := NoW) (one_mem hsv)).flag (.head _)
  refine wp_ev (a := fl) (by exact f1) (wp_ite (fun q0 => ?_) fun _ => wp_throw (G.hE _ _))
  have hnf := f2.1 q0
  obtain ⟨fl', f1', f2'⟩ := (v.via (Z := NoW) (one_mem hgv)).flag (.head _)
  refine wp_ev (a := fl') (by exact f1') (wp_ite (fun q0' => ?_) fun _ => wp_throw (G.hE _ _))
  have hnf' := f2'.1 q0'
  obtain ⟨o, k, l1, l2, l3⟩ := ((((xv x.top).no (Z := NoW)).tab hT fun _ q => q.elim).rc r hr).lp
  refine wp_ev (a := o) (by exact l1) (wp_ev (a := k) (by exact l2) (wp_popS (wp_seqS ?_)))
  have l3' : v.dec.Np pl o k B.rcs[r].lps := by
    obtain ⟨k, k1, k2, k3, k4⟩ := l3
    exact ⟨k, k1, k2, k3, k4⟩
  refine v.callR (v.dec.withinN l3' hT.pll ((v.le_dec (k := 0) (Z := NoW)).den hsv)) fun w2 s2 z z1 zt zm hz => wp_pure ?_
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun h2 => ?_
  have hlv := hz h2
  have xz : x.Le x.top NoW z := (xv x.top).trans (z1 _ _) (xv x.top).top
  -- the type
  show wp (PM.call (Fd C Nm.prog _ [nw c, ccN i0]) _ _) _ _ _
  rw [Fd_ind_gen_rule_ty G.hctx]
  have xzd : x.Le x.top NoW z.dec := xz.trans (z.le_dec (k := x.top)) (Nat.le_refl _)
  refine z.call (z.dec.genRuleTy (h.no xzd) (hP.no xzd) hc hi0 (hY.no hi0 xzd)) fun tw s3 u u1 ⟨t, u2⟩ => ?_
  have xu : x.Le x.top NoW u := xz.trans u1 xz.top
  obtain ⟨fl, f1, f2⟩ := (u.via (Z := NoW) (one_mem u2)).flag (.head _)
  refine wp_ev (a := fl) (by exact f1) (wp_ite (fun q0 => ?_) fun _ => wp_throw (G.hE _ _))
  have hnt := f2.1 q0
  have qu := qb.no xu (Nat.le_refl _)
  refine wp_popS (wp_seqS ?_)
  show wp (PM.call (Fd C Nm.prog _ [tw]) _ _) _ _ _
  rw [Fd_q_type G.hctx]
  have ud := u.le_dec (k := u.top) (Z := QsW)
  refine wp_call ((u.dec.qType Yg (qu.qs ud) (ud.den u2)).imp (fun _ s4 ⟨a, cx, d, us, a1, _, _, _, a5⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have ua : u.Le u.top QsW a := ud.trans a1 (Nat.le_refl _)
  -- the stored body has it
  refine show wp _ _ _ _ from wp_seqS ?_
  show wp (PM.call (Fd C Nm.prog _ [sw, tw]) _ _) _ _ _
  rw [Fd_q_has G.hctx]
  have ad := ua.trans (a.le_dec (k := u.top) (Z := QsW)) (Nat.le_refl _)
  refine wp_call ((a.dec.qHas Yg (qu.qs ad) (ad.den (xu.den hs)) (ad.den u2)).imp (fun e1 s5 ⟨b, b1, _, b3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have ub : u.Le u.top QsW b := ad.trans b1 ad.top
  refine show wp _ _ _ _ from wp_ite (fun _ => wp_throw (G.hE _ _)) fun h3 => wp_seqS ?_
  -- the generated body has it
  show wp (PM.call (Fd C Nm.prog _ [gw, tw]) _ _) _ _ _
  rw [Fd_q_has G.hctx]
  have bd := ub.trans (b.le_dec (k := u.top) (Z := QsW)) (Nat.le_refl _)
  refine wp_call ((b.dec.qHas Yg (qu.qs bd) (bd.den (xu.den hg)) (bd.den u2)).imp (fun e2 s6 ⟨f, g1, _, g3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have uf : u.Le u.top QsW f := bd.trans g1 bd.top
  refine show wp _ _ _ _ from wp_ite (fun _ => wp_throw (G.hE _ _)) fun h4 => wp_seqS ?_
  -- they are equal
  show wp (PM.call (Fd C Nm.prog _ [sw, gw]) _ _) _ _ _
  rw [Fd_q_eq G.hctx]
  have fd := uf.trans (f.le_dec (k := u.top) (Z := QsW)) (Nat.le_refl _)
  refine wp_call ((f.dec.qEq Yg (qu.qs fd) (fd.den (xu.den hs)) (fd.den (xu.den hg))).imp (fun e3 s7 ⟨i, i1, _, i3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  refine show wp _ _ _ _ from wp_ite (fun _ => wp_throw (G.hE _ _)) fun h5 => wp_pure (X := X) ⟨i, xu.no.trans (fd.trans i1 fd.top) xu.top, ⟨hcl, hnf, hnf', hlv⟩, fun m hm => ?_⟩
  obtain ⟨p1, p2⟩ := i3 m hm
  obtain ⟨p3, p4⟩ := g3 m ((f.le_dec (k := 0) (Z := NoW)).p m p1)
  obtain ⟨p5, p6⟩ := b3 m ((b.le_dec (k := 0) (Z := NoW)).p m p3)
  obtain ⟨p7, p8⟩ := a5 m ((a.le_dec (k := 0) (Z := NoW)).p m p5)
  exact ⟨xu.p m ((u.le_dec (k := 0) (Z := NoW)).p m p7), t, hnt, ⟨cx, d, us, p8⟩, p6 h3, p4 h4, p2 h5⟩

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.ruleAgr_of
#print axioms ConPanqueque.Lift.Front.Kx.genRuleTy
#print axioms ConPanqueque.Lift.Front.Kx.ruleAgr
