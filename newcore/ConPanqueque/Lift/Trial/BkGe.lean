import ConPanqueque.Lift.Trial.BkGd

/-!
# Trial: an applied container

`Kx.cont`: `nest_cont`, con-leche's `nestCont`.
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

/-- An applied container, run on the reference. -/
def CoR (env : Env) (M : Name → List Nat → V) (q : QCtx) (T : Nat → Expr) (ctx : NestCtx) (f : Nat) (prog : List NestHole) (kb : Nat) (n : Name) (us : List Level) (args : List Expr) (st st' : NestState) : Prop :=
  ∀ env' ps, Stg q T env env' ps → EnvX env env' → StoredFacts env' → nestCont ctx (semOps V env M ctx.sort) env' (nestPos (semOps V env M ctx.sort) env' ctx f) prog kb n us args st = .ok (.nested (kb != 0), st')

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **`nest_cont`**. -/
theorem Kx.cont (x : Kx V G g0 s) (Y : Gy G) {ctx : NestCtx} {q : QCtx} {T : Nat → Expr} {f : Nat} (P : PosK V G g0 (C := C) (X := X) ctx q T f) (hf : FndX G.env ctx.find?) {H : Nat → Prop} {st : NestState} {l : List NestKey} {t : Nat} {prog : List NestHole} {us : List Level}
    {pp c uw e : W} {n : Name} {E : Expr} {kb : Nat} (hW : x.Wx ctx q T) (hK : x.Wks H st l t) (hH : ∀ a, H a → a < x.top) (hF : x.Frm ctx pp prog t) (hc : x.Nm c n) (hu : x.Lz uw us) (hd : x.D e E) (hkb : kb < 2 ^ 32) {N : Nat} (hN : N = E.getAppArgs.length) (hNl : N < 2 ^ 32 - 1) :
    wp (Nm.l_nest_cont C (nw f) pp (nw prog.length) (nw kb) c uw e (nw N)) (fun w s' => w = kdW (.nested (kb != 0)) ∧ ∃ (y : Kx V G g0 s') (st' : NestState), x.Le x.top (WkZ t) y ∧ y.Wks H st' l t ∧
      ∀ m, y.P m → x.P m ∧ CoR G.env m.M q T ctx f prog kb n us E.getAppArgs st st') X s := by
  have hnn := hW.lt; have hnP := hW.np
  have f1 := hF.lo; have f2 := hF.tp; have f3 := hF.t8; have f4 := hF.hi
  dsimp only [Nm.l_nest_cont, Nm.s_nest_cont]
  refine wp_retS ?_
  refine wp_call ((x.dec.container hf ((x.le_dec (k := 0) (Z := NoW)).nm hc)).imp (fun w s1 ⟨a, a1, a2, a3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have xa : x.Le x.top NoW a := x.le_dec.trans (a1 _) (Nat.le_refl _)
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun w0 => ?_
  obtain ⟨rfl, np, cs, b1, b2, -, b3, -, ⟨cv, caps, hI⟩, -⟩ := a3.resolve_left w0
  have wa := hW.move (t := 0) xa.no (Nat.le_refl _)
  refine wp_ev ((ld64_dom (G.hA _ (by decide) (by decide) (by decide))).trans (congrArg some b3)) (wp_ev ((a.dmC _ _ (by decide)).trans (congrArg some wa.nn.cp)) (wp_ev ((a.dmC _ _ (by decide)).trans (congrArg some wa.nn.ct)) ?_))
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun k1 => wp_popS ?_
  have hnp : np ≤ N := Nat.le_of_not_lt fun h => k1 ((nw_ltI (by omega) b2).2 h)
  obtain ⟨hi, hhi⟩ : ∃ hi, hi = ctx.hiAt prog.length := ⟨_, rfl⟩
  have hhn : hi = ctx.nP + ctx.names.length + prog.length := hhi
  rw [show (nw ctx.nP + nw ctx.names.length + nw prog.length : W) = nw hi by rw [hhn, nwA, nwA], show (nw N + 1 : W) = nw (N + 1) from nwA _ _]
  -- the arguments
  refine wp_call ((a.dec.room (n := N + 1) (by omega)).imp (fun p s2 ⟨b, c1, c2, c3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have c2 : p.toNat = a.top := c2
  have ab : a.Le a.top NoW b := a.le_dec.trans c1 (Nat.le_refl _)
  have xb : x.Le x.top NoW b := xa.trans ab xa.top
  have hNl' : N < 2 ^ 30 := by
    have h1 : p.toNat + 4 * (N + 1) ≤ b.top := c3.2.2
    have h2 : 283467841536 ≤ p.toNat := c3.2.1
    have h3 := b.th
    omega
  refine wp_popS (wp_seqS ?_)
  have b0 : b.dec.Buf p E.getAppArgs.length := ⟨c3.1, c3.2.1, by have := c3.2.2; rw [← hN]; show _ ≤ b.top; omega⟩
  refine wp_call ((b.dec.args (k := a.top) ((xb.trans b.le_dec xb.top).den hd) b0 (by have := a.t8; omega)).imp (fun _ s3 ⟨_, d, d1, d2, d3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have ad : a.Le a.top NoW d := ab.trans (b.le_dec.trans d1 (Nat.le_refl _)) (Nat.le_refl _)
  have xd : x.Le x.top NoW d := xa.trans ad xa.top
  obtain ⟨ts, hts⟩ : ∃ ts, ts = E.getAppArgs := ⟨_, rfl⟩
  rw [← hts] at d3 hN ⊢
  subst hN
  -- the indices
  refine wp_seqS (wp_popS ?_)
  have wd := hW.move (t := 0) xd.no (Nat.le_refl _)
  refine d.idxRun wd.nn d3 (by omega) (hi := hi) (by omega) (by omega) (q := np) hnp (r := []) fun s4 g g1 g2 => ?_
  dsimp only [popQ, seqQ, List.tail]
  have xg : x.Le x.top NoW g := xd.trans g1 xd.top
  have wg := hW.move (t := 0) xg.no (Nat.le_refl _)
  -- not `Quot`
  obtain ⟨i, i1, i2, i3⟩ := wg.wc 68719483624 quotName (by decide)
  have hbd := g.Q.inv.nam.bd
  have hqn : g.Nm (nw i) quotName := ⟨i, rfl, by omega, i3⟩
  refine wp_ev i2 (wp_ite (fun _ => wp_throw (G.hE _ _)) fun k2 => ?_)
  have hnq : n ≠ quotName := fun e => k2 ((g.nm_iff (xg.nm hc) hqn).2 e)
  -- the parameters
  refine wp_seqS (wp_popS ?_)
  refine g.parRun (g1.ts d3 (Nat.le_refl _)) (hi := hi) (by omega) (q := np) hnp b2 (r := [1, nw f, pp, nw prog.length, nw kb, c, uw, e, nw ts.length]) fun s5 u u1 u2 => ?_
  dsimp only [popQ, seqQ, List.tail]
  have xu : x.Le x.top NoW u := xg.trans u1 xg.top
  have htl : (ts.take np).length = np := by rw [List.length_take]; omega
  have hts' : u.Ts p (ts.take np) := (u1.ts (g1.ts d3 (Nat.le_refl _)) (Nat.le_refl _)).front (by omega) fun j hj => by rw [List.getElem_take]
  -- the type of the instance
  show wp (PM.call (Fd C Nm.prog _ [nw hi, c, uw, p, nw np]) _ _) _ _ _
  rw [Fd_nest_inst_type G.hctx]
  have ud : u.Le u.top NoW u.dec := u.le_dec
  have xud := xu.trans ud xu.top
  have wu := hW.move (t := 0) xud.no (Nat.le_refl _)
  have hit := u.dec.instType (X := X) wu.wc hf wu.nn wu.st (hi := hi) (by omega) (by omega) (xud.nm hc) (xud.lz hu) (ud.ts hts' (Nat.le_refl _)) (by omega) fun a ha => (u2 a ha).1
  rw [htl] at hit
  refine wp_call (hit.imp (fun w s6 ⟨v, ty, v1, v2, v3, v4, v5⟩ => ?_) fun _ _ _ q => wp_throw q)
  refine wp_ev ((ld64_dom (G.hA _ (by decide) (by decide) (by decide))).trans (congrArg some v3)) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun k3 => wp_popS ?_)
  have hfull : ts.length = np + ty.piBinders.1.length := by
    have k3 : nw ts.length = nw np + nw ty.piBinders.1.length := Classical.byContradiction k3
    rw [nwA] at k3
    exact nwInj (by omega) (by omega) k3
  have uv : u.Le u.top NoW v.dec := (ud.trans v1 (Nat.le_refl _)).trans v.le_dec (Nat.le_trans ud.top v1.top)
  have xv : x.Le x.top NoW v.dec := xu.trans uv xu.top
  show wp (PM.call (Fd C Nm.prog _ [nw f, pp, nw prog.length, nw kb, c, uw, p, nw np, nw np, w]) _ _) _ _ _
  rw [Fd_nest_cont_key G.hctx]
  have hck := v.dec.contKey Y P hf (hW.move (t := 0) xv.no (Nat.le_refl _)) (hK.no xv (Nat.le_refl _)) (fun a ha => Nat.lt_of_lt_of_le (hH a ha) xv.top) (hF.no xv (Nat.le_refl _)) (xv.nm hc) hI (xv.lz hu) (uv.ts hts' (Nat.le_refl _))
    (fun a ha => (u2 a ha).1) (fun a ha => by rw [← hhi]; exact (u2 a ha).2) (by omega) (npc := np) b2 ((v.le_dec (k := v.top) (Z := NoW)).den v2) (kb := kb) hkb
  rw [htl] at hck
  refine wp_call (hck.imp (fun w s7 ⟨w1, z, st', z1, z2, z3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  refine ⟨w1, z, st', xv.no.trans z1 xv.top, z2, fun m hm => ⟨xv.p m (z3 m hm).1, fun env' ps h1 h2 h3 => ?_⟩⟩
  refine cont_ok b1 hnp (by rw [← hhi]; exact g2) hnq (fun a ha => ?_) (by rw [← hhi]; exact v5 _ env' h2 rfl) hfull ((z3 m hm).2 env' ps h1 h2 h3)
  obtain ⟨h4, h5⟩ := u2 a ha
  exact ⟨by rw [Expr.bvarB_eq]; exact Nat.le_zero.1 (Expr.looseBVarsBounded_iff.1 h4), by rw [Expr.fvarB_eq, ← hhi]; exact h5⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.cont
