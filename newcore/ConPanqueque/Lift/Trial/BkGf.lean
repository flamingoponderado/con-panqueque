import ConPanqueque.Lift.Trial.BkGe
import ConPanqueque.Lift.Trial.BkHe

/-!
# Trial: the walk of a field

`Kx.nestPosS`: `nest_pos` at one more unit of fuel.  `Kx.nestPos`: `nest_pos`, con-leche's `nestPos`, at every fuel.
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
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s0 s' : St σ}

theorem Kx.D.tag3 {x : Kx V G g0 s} {N : W} {t : Expr} (h : x.D N t) : ∃ tg : Nat, ld8 C s.mem (N <<< (4 : Nat) + 12) = some (nw tg) ∧ (nw tg = 3 → ∃ n us, t = .const n us) := by
  obtain ⟨tg, a, b, c, r, hk, v⟩ := Den.view h
  refine ⟨tg, r.tg, fun q => ?_⟩
  have e : tg = 3 := nw_inj (a := tg) (b := 3) (by omega) (by decide) q
  cases v <;> first | exact ⟨_, _, rfl⟩ | exact absurd e (by decide) | omega

/-- The word of a member or of a frame's hole is short. -/
theorem kdW_lt {k : NestFieldKind} (h : ∀ j, k = .recursive j ∨ k = .reflexive j → j < 2 ^ 20) : (kdW k).toNat < 2 ^ 32 := by
  have a : ∀ (v : W) (j : Nat), v.toNat < 2 ^ 32 → j < 2 ^ 20 → (v ||| nw j <<< (8 : Nat)).toNat < 2 ^ 32 := fun v j hv hj => by
    rw [BitVec.toNat_or]
    refine Nat.or_lt_two_pow hv ?_
    rw [BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
  cases k with
  | ordinary => decide
  | recursive j => exact a 1 j (by decide) (h j (.inl rfl))
  | reflexive j => exact a 2 j (by decide) (h j (.inr rfl))
  | inProgress => decide
  | nested r => cases r <;> decide

/-- What `nest_pos` leaves. -/
def Kx.PosQ (x : Kx V G g0 s) (ctx : NestCtx) (q : QCtx) (T : Nat → Expr) (f : Nat) (H : Nat → Prop) (l : List NestKey) (t : Nat) (prog : List NestHole) (dep kb : Nat) (E : Expr) (st : NestState) (w : W) (s' : St σ) : Prop :=
  ∃ (y : Kx V G g0 s') (k : NestFieldKind) (nd : Expr) (st' : NestState), x.Le x.top (WkZ t) y ∧ y.Wks H st' l t ∧ y.D w nd ∧ nd.looseBVarsBounded 0 = true ∧
      s'.mem 68719478576 = kdW k ∧ (kdW k).toNat < 2 ^ 32 ∧ ∀ m, y.P m → x.P m ∧ PosR G.env m.M q T ctx f prog dep kb E st k nd st'

/-- **The end of the walk**: the kind goes to its cell. -/
theorem Kx.posEnd {x : Kx V G g0 s} {y : Kx V G g0 s'} {ctx : NestCtx} {q : QCtx} {T : Nat → Expr} {f : Nat} {H : Nat → Prop} {l : List NestKey} {t : Nat} {prog : List NestHole} {dep kb : Nat} {E nd : Expr} {st st' : NestState} {w v : W} {k : NestFieldKind} (xy : x.Le x.top (WkZ t) y) (hK : y.Wks H st' l t) (hd : y.D w nd)
    (hc : nd.looseBVarsBounded 0 = true) (hv : v = kdW k) (hk : (kdW k).toNat < 2 ^ 32) (run : ∀ m, y.P m → x.P m ∧ PosR G.env m.M q T ctx f prog dep kb E st k nd st') {Q : SR → St σ → Prop} (hQ : ∀ s', x.PosQ ctx q T f H l t prog dep kb E st w s' → Q (SR.retv w) s') :
    wp (PM.upd (fun x => ConPanqueque.Lift.st64 C x 68719478576 v) (PM.pure (SR.retv w))) Q X s' := by
  subst hv
  obtain ⟨p, z, z1, z2⟩ := y.rcel (a := 68719478576) (kdW k) (by decide) (by decide)
  exact wp_upd p (wp_pure (hQ _ ⟨z, k, nd, st', xy.trans (z1 _).no xy.top, hK.no (z1 y.top) (Nat.le_refl _), (z1 0).den hd, hc, upd1_self s'.mem 68719478576 _, hk, fun m hm => run m ((z1 0).p m hm)⟩))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **`nest_pos`**, one more unit of fuel. -/
theorem Kx.nestPosS (Y : Gy G) {ctx : NestCtx} {q : QCtx} {T : Nat → Expr} {f : Nat} (hf : FndX G.env ctx.find?) (P : PosK V G g0 (C := C) (X := X) ctx q T f) : PosK V G g0 (C := C) (X := X) ctx q T (f + 1) := by
  intro s x H st l t pp e prog dep kb E hW hK hH hF hd hcl hkd hdep
  show wp _ (x.PosQ ctx q T (f + 1) H l t prog dep kb E st) X s
  have hnn := hW.lt; have hnP := hW.np
  have f1 := hF.lo; have f2 := hF.tp; have f3 := hF.t8; have f4 := hF.hi
  obtain ⟨hi, hhi⟩ : ∃ hi, hi = ctx.hiAt prog.length := ⟨_, rfl⟩
  have hhn : hi = ctx.nP + ctx.names.length + prog.length := hhi
  have hi1 : nw ctx.nP + nw ctx.names.length + nw prog.length = nw hi := by rw [hhn, nwA, nwA]
  have fu : nw (f + 1) - 1 = nw f := by rw [← nw_add1]; exact BitVec.add_sub_cancel _ _
  dsimp only [Nm.l_nest_pos, Nm.s_nest_pos]
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun _ => ?_
  refine wp_ev ((x.dmC _ _ (by decide)).trans (congrArg some hW.nn.cp)) (wp_ev ((x.dmC _ _ (by decide)).trans (congrArg some hW.nn.ct)) (wp_retS ?_))
  rw [hi1, Fd_nest_occ G.hctx]
  have occ := fun {s'' : St σ} (y : Kx V G g0 s'') (h : x.Le x.top NoW y) {v : W} {t : Expr} (hv : y.D v t) => y.dec.nOcc (X := X) (hW.nn.le (h.trans (y.le_dec (k := y.top)) h.top) (Nat.le_refl _) fun _ q => q.elim) ((y.le_dec (k := y.top) (Z := NoW)).den hv) (hi := hi) (by omega) (by omega)
  refine wp_call ((occ x (.refl _) hd).imp (fun w s1 ⟨o1, a, a1, _⟩ => ?_) fun _ _ _ q => wp_throw q)
  have xa : x.Le x.top NoW a := x.le_dec.trans (a1 _) (Nat.le_refl _)
  refine wp_ite (fun w0 => ?_) fun w0 => wp_popS ?_
  · exact Kx.posEnd xa.no (hK.no xa (Nat.le_refl _)) (xa.den hd) hcl (k := .ordinary) rfl (by decide) (fun m hm => ⟨xa.p m hm, fun env' ps _ _ _ => pos_ord (by rw [← hhi]; exact obw0.1 (o1.symm.trans w0))⟩) fun _ h => h
  have oc1 : E.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true := by
    rw [← hhi]
    cases h : E.nestOcc ctx.names ctx.nP hi with
    | true => rfl
    | false => rw [h] at o1; exact absurd o1 w0
  -- the head normal form
  rw [Fd_nw_whnf G.hctx]
  have ad : a.Le a.top NoW a.dec := a.le_dec
  have xad := xa.trans ad xa.top
  refine a.call (a.dec.whnf (xad.wc hW.wc) (xad.den hd) hcl) fun w1 s2 b b1 b2 => wp_popS ?_
  obtain ⟨W1, b3, b4, b5⟩ := b2
  have xb := xa.trans b1 xa.top
  have hwh : ∀ (M : Name → List Nat → V) env', EnvX G.env env' → (semOps V G.env M ctx.sort).whnf env' dep E = .ok W1 := fun M env' h => b5 env' h dep
  rw [Fd_nest_occ G.hctx]
  refine wp_call ((occ b xb b3).imp (fun w2 s3 ⟨o2, c, c1, _⟩ => ?_) fun _ _ _ q => wp_throw q)
  have bc : b.Le b.top NoW c := b.le_dec.trans (c1 _) (Nat.le_refl _)
  have xc := xb.trans bc xb.top
  have c3 : c.D w1 W1 := bc.den b3
  have cK := hK.no xc (Nat.le_refl _)
  refine wp_ite (fun w0 => ?_) fun w02 => ?_
  · exact Kx.posEnd xc.no cK c3 b4 (k := .ordinary) rfl (by decide) (fun m hm => ⟨xc.p m hm, fun env' ps _ h _ => pos_whnf oc1 (hwh _ env' h) (by rw [← hhi]; exact obw0.1 (o2.symm.trans w0))⟩) fun _ h => h
  have oc2 : W1.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true := by
    rw [← hhi]
    cases h : W1.nestOcc ctx.names ctx.nP hi with
    | true => rfl
    | false => rw [h] at o2; exact absurd o2 w02
  obtain ⟨tg, tg1, tg2⟩ := c3.tag6
  refine wp_ev tg1 (wp_popS (wp_seqS (wp_ite (fun q6 => ?_) fun q6 => wp_pure ?_)))
  · -- a function type
    obtain ⟨A, B, rfl⟩ := tg2.1 q6
    obtain ⟨va, vb, va1, -, -, -, va3, -⟩ := c3.two (.inr (.inr rfl))
    refine wp_ev va1 (wp_popS (wp_seqS ?_))
    rw [Fd_nest_occ G.hctx]
    refine wp_call ((occ c xc va3).imp (fun w3 s4 ⟨o3, d, d1, _⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
    have cd : c.Le c.top NoW d := c.le_dec.trans (d1 _) (Nat.le_refl _)
    have xd := xc.trans cd xc.top
    show wp _ _ _ _
    refine wp_ite (fun w0 => ?_) fun _ => wp_throw (G.hE _ _)
    have w0 : w3 = 0 := w0
    have oc3 : A.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false := by rw [← hhi]; exact obw0.1 (o3.symm.trans w0)
    have hAB : A.looseBVarsBounded 0 = true ∧ B.looseBVarsBounded 1 = true := by simpa only [Expr.looseBVarsBounded, Bool.and_eq_true] using b4
    show wp (PM.call (Fd C Nm.prog _ [nw dep, va]) _ _) _ _ _
    rw [Fd_xo_fvar G.hctx]
    refine wp_call ((d.dec.xfvarB (i := dep) (by omega) ((cd.trans d.le_dec cd.top).den va3)).imp (fun v1 s5 ⟨hd6, u, u1, u2⟩ => ?_) fun _ _ _ q => wp_throw q)
    have u2 : u.D v1 (.fvar dep A) := u2
    have du : d.Le d.top NoW u := d.le_dec.trans u1 (Nat.le_refl _)
    have cu := cd.trans du cd.top
    have xu := xc.trans cu xc.top
    obtain ⟨-, vb, -, vb1, -, -, -, vb3⟩ := (cu.den c3).two (.inr (.inr rfl))
    refine wp_ev vb1 (wp_popS ?_)
    rw [Fd_xo_inst1 G.hctx]
    have ud : u.Le u.top NoW u.dec := u.le_dec
    refine u.call (u.dec.inst1 (ud.den vb3) (ud.den u2)) fun v2 s6 g g1 g2 => wp_popS ?_
    have g2 : g.D v2 (B.instantiateLift [.fvar dep A]) := g2
    rw [instLift_one (show (Expr.fvar dep A).looseBVarsBounded 0 = true from rfl)] at g2
    have xg := xu.trans g1 xu.top
    have gd : g.Le g.top NoW g.dec := g.le_dec
    have xgd := xg.trans gd xg.top
    -- the codomain
    show wp (PM.call (Fd C Nm.prog _ [nw (f + 1) - 1, pp, nw prog.length, nw dep + 1, nw kb + 1, v2]) _ _) _ _ _
    rw [Fd_nest_pos G.hctx, fu, nw_add1, nw_add1]
    refine wp_call ((P g.dec (hW.move (t := 0) xgd.no (Nat.le_refl _)) (hK.no xgd (Nat.le_refl _)) (fun a ha => Nat.lt_of_lt_of_le (hH a ha) xgd.top) (hF.no xgd (Nat.le_refl _)) (gd.den g2) (looseBVarsBounded_instantiate1 _ 0 hAB.2) (by omega) (by omega)).imp
      (fun v3 s7 ⟨h, k, nb, st', h1, h2, h3, h4, h5, h6, h7⟩ => ?_) fun _ _ _ q => wp_throw q)
    refine wp_ev ((ld64_dom (G.hA _ (by decide) (by decide) (by decide))).trans (congrArg some h5)) (wp_popS ?_)
    show wp (PM.call (Fd C Nm.prog _ [v3, nw dep, 0]) _ _) _ _ _
    rw [Fd_xo_abs1 G.hctx]
    have hhd : h.Le h.top NoW h.dec := h.le_dec
    refine h.call (h.dec.abs1 (d := dep) (by omega) (hhd.den h3)) fun v4 s8 i i1 i2 => wp_popS ?_
    have i2 : i.D v4 (nb.abstract1 dep) := i2
    show wp (PM.call (Fd C Nm.prog _ [6, va, v4, 0]) _ _) _ _ _
    rw [Fd_ndmk G.hctx]
    have id' : i.Le i.top NoW i.dec := i.le_dec
    have xh : x.Le x.top (WkZ t) h := xgd.no.trans h1 xgd.top
    have xi : x.Le x.top (WkZ t) i := xh.trans i1.no xh.top
    have va4 : i.D va A := by
      have e1 : g.D va A := ((du.trans g1 du.top).den (cd.den va3))
      exact i1.den (h1.den (gd.den e1))
    refine i.call (i.dec.pi (id'.den va4) (id'.den i2)) fun v5 s9 j j1 j2 => ?_
    have j2 : j.D v5 (.forallE A (nb.abstract1 dep)) := j2
    refine Kx.posEnd (xi.trans j1.no xi.top) ((h2.no i1 (Nat.le_refl _)).no j1 (Nat.le_refl _)) j2 (by simp only [Expr.looseBVarsBounded, Bool.and_eq_true]; exact ⟨hAB.1, looseBVarsBounded_abstract1 _ 0 h4⟩) (k := k) rfl h6 (fun m hm => ?_) fun _ h => h
    obtain ⟨n1, n2⟩ := h7 m (i1.p m (j1.p m hm))
    exact ⟨xgd.p m n1, fun env' ps k1 k2 k3 => pos_pi oc1 (hwh _ env' k2) oc2 oc3 (n2 env' ps k1 k2 k3)⟩
  -- a head and its arguments
  have hnp : ∀ a b, W1 ≠ .forallE a b := fun a b h => q6 (tg2.2 ⟨a, b, h⟩)
  show wp (PM.call (Nm.l_xo_fn C w1) _ _) _ _ _
  refine c.callR (c.dec.fn ((c.le_dec (k := c.top) (Z := NoW)).den c3)) fun hw s4 d d1 d1t _ d2 => wp_popS ?_
  have d2 : d.D hw W1.getAppFn := (d1 0 NoW).den d2
  show wp (PM.call (Nm.l_xo_nargs C w1) _ _) _ _ _
  refine d.callR (d.dec.nargs ((d.le_dec (k := d.top) (Z := NoW)).den ((d1 0 NoW).den c3))) fun nn s5 u u1 u1t _ u2 => ?_
  subst u2
  have cu : c.Le c.top NoW u := (d1 _ _).trans (u1 _ _) (Nat.le_refl _)
  have xu := xc.trans cu xc.top
  have u3 : u.D w1 W1 := cu.den c3
  have u4 : u.D hw W1.getAppFn := (u1 0 NoW).den d2
  have uK := hK.no xu (Nat.le_refl _)
  have hNl : W1.getAppArgs.length < 2 ^ 32 - 1 := by
    obtain ⟨_, _, _, _, r, -⟩ := Den.view u3
    have := u.args_lt _ u3; have := r.bd; have := u.Q.inv.bB; omega
  obtain ⟨tk, bT, tk1, -, tk2⟩ := u4.var
  refine wp_ev tk1 (wp_popS (wp_seqS (wp_ite (fun q13 => ?_) fun q13 => wp_pure ?_)))
  · -- a hole
    obtain ⟨i, U, hfn, -⟩ := tk2 q13
    rw [hfn] at u4
    obtain ⟨i1, i2⟩ := u4.fvi
    refine wp_ev i1 ?_
    refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun n1 => wp_popS (wp_seqS ?_)
    have hni : ctx.nP ≤ i := Nat.le_of_not_lt fun h => n1 ((nw_ltI i2 (by omega)).2 h)
    obtain ⟨j, hj⟩ : ∃ j, j = i - ctx.nP := ⟨_, rfl⟩
    have hij : i = ctx.nP + j := by omega
    have hsb : nw i - nw ctx.nP = nw j := by rw [hj]; exact nw_subI hni (by omega)
    nrm
    rw [hsb]
    refine wp.imp (Q := fun r s6 => s6 = s5 ∧ ∃ hh, r = SR.norm [nw hh.nIdx, nw j, nw i, nw W1.getAppArgs.length, hw, w2, w1, w, nw hi, nw ctx.names.length, nw ctx.nP, nw (f + 1), pp, nw prog.length, nw dep, nw kb, e] ∧ nestHoleAt ctx prog i = some hh ∧ hh.nIdx < 2 ^ 32) ?_ (fun r s6 h => ?_) fun _ _ _ q => q
    · refine wp_ite (fun n2 => ?_) fun n2 => ?_
      · have hjn : j < ctx.names.length := (nw_ltI (by omega) (by omega)).1 n2
        obtain ⟨e1, e2⟩ := (hW.move (t := 0) xu.no (Nat.le_refl _)).ni j hjn
        obtain ⟨hh, h1, h2⟩ := holeAt_root (ctx := ctx) (prog := prog) hjn
        rw [← h2] at e1 e2
        exact wp_ev e1 (wp_pure ⟨rfl, hh, rfl, by rw [hij]; exact h1, e2⟩)
      · have hjn : ctx.names.length ≤ j := Nat.le_of_not_lt fun h => n2 ((nw_ltI (by omega) (by omega)).2 h)
        obtain ⟨j', hj'⟩ : ∃ j', j' = j - ctx.names.length := ⟨_, rfl⟩
        rw [show nw j - nw ctx.names.length = nw j' by rw [hj']; exact nw_subI hjn (by omega)]
        refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun n3 => ?_
        have hjp : j' < prog.reverse.length := by
          rw [List.length_reverse]
          exact Nat.lt_of_not_le fun h => n3 ((nw_leI (by omega) (by omega)).2 h)
        obtain ⟨e1, e2⟩ := (hF.no xu (Nat.le_refl _)).ni j' hjp
        have h1 := holeAt_fr (ctx := ctx) (prog := prog) hjp
        exact wp_ev e1 (wp_pure ⟨rfl, prog.reverse[j'], rfl, by rw [hij, show j = ctx.names.length + j' by omega, ← Nat.add_assoc]; exact h1, e2⟩)
    obtain ⟨rfl, hh, rfl, k1, k2⟩ := h
    refine wp_seqS (wp_popS ?_)
    refine u.argsOcc (m := 8) (hi := hi) (hW.nn.le xu (Nat.le_refl _) fun _ q => q.elim) (by omega) (by omega) rfl u3 fun N' s6 g g1 g2 g3 => ?_
    dsimp only [popQ, seqQ, List.tail]
    have xg : x.Le x.top NoW g := xu.trans (g1 _) (Nat.le_refl _)
    refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun n4 => ?_
    have hnn' : W1.getAppArgs.length = hh.nIdx := nwInj (by omega) (by omega) (Classical.byContradiction n4)
    have hi0 : i < ctx.hiAt 0 ↔ j < ctx.names.length := by
      have : ctx.hiAt 0 = ctx.nP + ctx.names.length + 0 := rfl
      omega
    obtain ⟨K, hK'⟩ : ∃ K, K = (if i < ctx.hiAt 0 then (if kb = 0 then .recursive (i - ctx.nP) else .reflexive (i - ctx.nP)) else .inProgress : NestFieldKind) := ⟨_, rfl⟩
    refine wp_popS (wp_seqS ?_)
    refine wp.imp (Q := fun r s7 => s7 = s6 ∧ (kdW K).toNat < 2 ^ 32 ∧ r = SR.norm [kdW K, nw hh.nIdx, nw j, nw i, nw W1.getAppArgs.length, hw, w2, w1, w, nw hi, nw ctx.names.length, nw ctx.nP, nw (f + 1), pp, nw prog.length, nw dep, nw kb, e]) ?_ (fun r s7 h => ?_) fun _ _ _ q => q
    · refine wp_ite (fun n5 => ?_) fun n5 => ?_
      · have hjn : j < ctx.names.length := (nw_ltI (by omega) (by omega)).1 n5
        rw [ite_eq_left (hi0.2 hjn), ← hj] at hK'
        refine wp_ite (fun n6 => ?_) fun n6 => ?_
        · have : kb = 0 := nwInj (by omega) (by omega) n6
          rw [ite_eq_left this] at hK'
          subst hK'
          exact wp_pure ⟨rfl, kdW_lt fun j' h => by rcases h with h | h <;> cases h; omega, rfl⟩
        · have : ¬ kb = 0 := fun h => n6 (by subst h; rfl)
          rw [ite_eq_right this] at hK'
          subst hK'
          exact wp_pure ⟨rfl, kdW_lt fun j' h => by rcases h with h | h <;> cases h; omega, rfl⟩
      · have hjn : ¬ j < ctx.names.length := fun h => n5 ((nw_ltI (by omega) (by omega)).2 h)
        rw [ite_eq_right fun h => hjn (hi0.1 h)] at hK'
        subst hK'
        exact wp_pure ⟨rfl, by decide, rfl⟩
    obtain ⟨rfl, k3, rfl⟩ := h
    show wp _ _ _ _
    refine Kx.posEnd xg.no (hK.no xg (Nat.le_refl _)) (xg.den hd |> fun _ => (g1 0).den u3) b4 (k := K) rfl k3 (fun m hm => ⟨xg.p m hm, fun env' ps _ h _ => ?_⟩) fun _ h => h
    rw [hK']
    exact pos_hole oc1 (hwh _ env' h) oc2 hnp hfn k1 (by rw [← hhi]; exact g3) hnn'
  -- a container
  show wp _ _ _ _
  obtain ⟨tc, tc1, tc2⟩ := u4.tag3
  refine wp_ev tc1 (wp_seqS (wp_ite (fun q3 => ?_) fun _ => wp_pure (wp_throw (G.hE _ _))))
  obtain ⟨n, us, hfn⟩ := tc2 q3
  rw [hfn] at u4
  obtain ⟨c0, ub, c1', -, c3', c4', -⟩ := u4.cst
  refine wp_ev c1' ?_
  have uud : u.Le u.top NoW u.dec := u.le_dec
  have xud := xu.trans uud xu.top
  have hmb := (hW.move (t := 0) xud.no (Nat.le_refl _)).mb
  have hcn : u.dec.Q.fs.atoms.name c0 = n := by rw [uud.q.name]; exact c4'
  refine u.callR (Φ := fun w => w = posW (ctx.names.findIdx? (· == n))) ((hmb.get c3').imp (fun w s6 ⟨e1, e2, e3⟩ => ⟨by rw [e1, hcn], e2, e3⟩) fun _ _ _ q => q) fun wm s6 g g1 g1t _ hwm => ?_
  refine wp_ite (fun m0 => ?_) fun _ => wp_throw (G.hE _ _)
  have hnm : n ∉ ctx.names := fun hm => by
    have := posW_none (fun j hj => by have := (List.findIdx?_eq_some_iff_getElem.1 hj).1; omega) (hwm.symm.trans m0)
    rw [List.findIdx?_eq_none_iff] at this
    have := this n hm
    simp at this
  have ug : u.Le u.top NoW g := g1 _ _
  have xg := xu.trans ug xu.top
  obtain ⟨c0, ub, v1, v2, v3, v4, v5⟩ := (ug.den u4).cst
  refine wp_ev v1 (wp_ev v2 (wp_popS ?_))
  show wp (PM.call (Fd C Nm.prog _ [nw (f + 1) - 1, pp, nw prog.length, nw kb, nw c0, ub, w1, nw W1.getAppArgs.length]) _ _) _ _ _
  rw [Fd_nest_cont G.hctx, fu]
  have gd : g.Le g.top NoW g.dec := g.le_dec
  have xgd := xg.trans gd xg.top
  refine wp_call ((g.dec.cont Y P hf (hW.move (t := 0) xgd.no (Nat.le_refl _)) (hK.no xgd (Nat.le_refl _)) (fun a ha => Nat.lt_of_lt_of_le (hH a ha) xgd.top) (hF.no xgd (Nat.le_refl _)) (gd.nm ⟨c0, rfl, v3, v4⟩) (gd.lz v5) (gd.den (ug.den u3)) (kb := kb) (by omega) rfl hNl).imp
    (fun wk s7 ⟨e1, h, st', h1, h2, h3⟩ => ?_) fun _ _ _ q => wp_throw q)
  refine Kx.posEnd (xgd.no.trans h1 xgd.top) h2 (h1.den (gd.den (ug.den u3))) b4 (k := .nested (kb != 0)) e1 (kdW_lt fun j h => by rcases h with h | h <;> cases h) (fun m hm => ?_) fun _ h => h
  obtain ⟨n1, n2⟩ := h3 m hm
  exact ⟨xgd.p m n1, fun env' ps k1 k2 k3 => pos_cont oc1 (hwh _ env' k2) oc2 hnp hfn hnm (n2 env' ps k1 k2 k3)⟩

/-- **`nest_pos`**, at every fuel. -/
theorem Kx.nestPos (Y : Gy G) {ctx : NestCtx} {q : QCtx} {T : Nat → Expr} (hf : FndX G.env ctx.find?) (f : Nat) : PosK V G g0 (C := C) (X := X) ctx q T f := by
  induction f with
  | zero =>
    intro s x H st l t pp e prog dep kb E _ _ _ _ _ _ _ _
    dsimp only [Nm.l_nest_pos, Nm.s_nest_pos]
    exact wp_ite (fun _ => wp_throw (G.hE _ _)) fun h => absurd rfl h
  | succ f ih => exact Kx.nestPosS Y hf ih

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.kdW_lt
#print axioms ConPanqueque.Lift.Front.Kx.posEnd
#print axioms ConPanqueque.Lift.Front.Kx.nestPosS
#print axioms ConPanqueque.Lift.Front.Kx.nestPos
