import ConPanqueque.Lift.Trial.BkHg

/-!
# Trial: one step of `nestSeeds`

**`Kx.Pvs.seed`**: `ind_nest_seed`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Verify
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat} {F : Name → Nat → W} {cv tv : List Expr} {p : W} {cap : Nat} {es : List QE} {b : Nat} {s0 : Level}

/-- **One seed walked**, for every model of the state left. -/
def SdK (env : Env) (M : Name → List Nat → V) (es : List QE) (ctx : NestCtx) (holes : List Expr) (n : Name) (us : List Level) (ds : List Expr) (npc : Nat) (st st' : NestState) : Prop :=
  ∀ env' ps, Stg (qC es) (qT es) env env' ps → EnvX env env' → StoredFacts env' →
    ∀ ks, nestSeeds (semOps V env M ctx.sort) env' ctx (nestSeedOf ctx holes n us ds npc :: ks) st = nestSeeds (semOps V env M ctx.sort) env' ctx ks st'

/-- The images of the variables of a class. -/
theorem seed_vars {ctx : NestCtx} {np : Nat} {T R : Expr} {tv cv : List Expr} (hop : openPisAtFvars np T 0 = some (tv, R)) {i : Nat} {r : Expr} (h : nestKeyMap tv (B.hls tv cv) i = some r) (hB : B.np = np) (hN : ctx.nP + ctx.names.length = np + B.tys.length) :
    r.looseBVarsBounded 0 = true ∧ r.fvarRange ≤ ctx.hiAt 0 := by
  have hh : ctx.hiAt 0 = np + B.tys.length := hN
  rw [hh]
  have hl := (opn_vars hop).1
  unfold nestKeyMap at h
  split at h
  · refine ⟨(opn_vars hop).2 _ (List.mem_of_getElem? h), ?_⟩
    obtain ⟨U, rfl⟩ := (ConLeche.Model.openPisAtFvars_vars _ hop).2 i r h
    show 0 + i + 1 ≤ _; omega
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? h)
    have hj := List.mem_range.1 hj
    exact ⟨rfl, by show B.np + j + 1 ≤ _; omega⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **`ind_nest_seed`.** -/
theorem Kx.Pvs.seed {x : Kx V G g0 s} (h : x.Pvs pl B ns F cv tv p cap es b s0) (Y : Gy G) {f : Name → Option ConstantInfo} (hf : FndX G.env f) {st : NestState} {H : Nat → Prop} (hH : ∀ a, H a → a < x.top) (hK : x.Wks H st [] psB) {cw uw dw : W} {n : Name} {us : List Level} {ds : List Expr} {npc : Nat}
    (hc : x.Nm cw n) {cvI : ConstantVal} {caps : IndCaps} (hI : G.env.find? n = some (.indInfo cvI caps)) (hu : x.Lz uw us) (hd : x.Ts dw ds) (hdc : ∀ a ∈ ds, a.looseBVarsBounded 0 = true) (hdf : ∀ a ∈ ds, a.fvarRange ≤ B.np) (hl : ds.length < 2 ^ 30) (hnp : npc < 2 ^ 32) :
    wp (Nm.l_ind_nest_seed C cw uw dw (nw ds.length) (nw npc)) (fun _ s' => ∃ (y : Kx V G g0 s') (st' : NestState), x.Le x.top (WkZ psB) y ∧ y.Wks H st' [] psB ∧
      ∀ m, y.P m → x.P m ∧ SdK G.env m.M es (B.nctx ns cv tv s0 f) (B.hls tv cv) n us ds npc st st') X s := by
  have hnt := h.ph.ph.tab.ntl
  have hnP := h.nc.np
  have hN := B.nctx_names ns cv tv s0 f
  have hnl : B.names.length = B.tys.length := List.length_map ..
  obtain ⟨R, hop⟩ := h.nc.op
  obtain ⟨htl, htc⟩ := opn_vars hop
  have hhl := B.hls_len tv cv
  have x8 := x.t8; have xl := x.tl
  have dm : ∀ (m : W → W) (a : W), 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0 → ld64 C m a = some (m a) := fun m a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  dsimp only [Nm.l_ind_nest_seed, Nm.s_ind_nest_seed]
  refine wp_ev ((dm _ _ (by decide)).trans (congrArg some h.ph.ph.tab.np)) (wp_ev ((dm _ _ (by decide)).trans (congrArg some h.ph.ph.tab.nt)) (wp_retS ?_))
  refine wp_call ((x.dec.room1 (n := ds.length) (by omega)).imp (fun kd s1 ⟨a, a1, a2, a3⟩ => wp_popS ?_) fun _ _ _ q => wp_throw q)
  have a2 : kd.toNat = x.top := a2
  have xa : x.Le x.top NoW a := x.le_dec.trans a1 (Nat.le_refl _)
  show wp (PM.call (Nm.l_xalloc C ((nw B.np + nw B.tys.length + 1) <<< (2 : Nat))) _ _) _ _ _
  rw [nwA]
  refine wp_call ((a.dec.room1 (n := B.np + B.tys.length) (by omega)).imp (fun mp s2 ⟨c, c1, c2, c3⟩ => wp_popS (wp_seqS ?_)) fun _ _ _ q => wp_throw q)
  have c2 : mp.toNat = a.top := c2
  have ac : a.Le a.top NoW c := a.le_dec.trans c1 (Nat.le_refl _)
  have xc := xa.trans ac xa.top
  have a32 := a3.2.2
  have cat := ac.top
  obtain ⟨d1, i1, -, i3⟩ := h.nc.pr
  obtain ⟨d2, j1, -, j3⟩ := h.nc.ho
  have sm := fun Q => Kx.seedMap (X := X) (Q := Q) (kd := kd) (a := cw) (b' := uw) (c := dw) (d := nw ds.length) (e := nw npc) (z := c) xc i1 j1 i3 j3 (mp := mp) (by rw [htl, hhl]; exact c3) (by omega)
  simp only [htl, hhl] at sm
  refine sm _ fun s3 y y1 y2 y3 => ?_
  show wp _ _ _ _
  refine wp_popS (wp_seqS (wp_popS (h.seedRun f hd hl y1 y3 ⟨a3.1, a3.2.1, by omega⟩ (by omega) (by omega) fun s4 u u1 u2 => ?_)))
  show wp _ _ _ _
  -- the class
  obtain ⟨ctx, hctx⟩ : ∃ ctx, ctx = B.nctx ns cv tv s0 f := ⟨_, rfl⟩
  obtain ⟨ds', hds⟩ : ∃ l, l = ds.map (sdF (B.nctx ns cv tv s0 f) (B.hls tv cv)) := ⟨_, rfl⟩
  have hNN : (B.nctx ns cv tv s0 f).nP + (B.nctx ns cv tv s0 f).names.length = B.np + B.tys.length := by rw [hN, hnl]; rfl
  have hlen : ds'.length = ds.length := by rw [hds]; exact List.length_map ..
  have hcl' : ∀ a ∈ ds', a.looseBVarsBounded 0 = true := fun a ha => by
    rw [hds] at ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
    refine looseBVarsBounded_replaceFVars (fun i r hr => (seed_vars (B := B) hop hr rfl hNN).1) _ 0 (Expr.looseBVarsBounded_replaceApps (fun c us' r hr => ?_) _ 0 (hdc t ht))
    obtain ⟨m, -, -, -, rfl⟩ := nestCanonSub_some hr
    rfl
  have hrg' : ∀ a ∈ ds', a.fvarRange ≤ (B.nctx ns cv tv s0 f).hiAt 0 := fun a ha => by
    rw [hds] at ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
    refine range_replaceFVars (fun i r hr => (seed_vars (B := B) hop hr rfl hNN).2) _ (range_replaceApps (fun c us' r hr => ?_) _ ?_)
    · obtain ⟨m, hm, -, -, rfl⟩ := nestCanonSub_some hr
      show (B.nctx ns cv tv s0 f).nP + m + 1 ≤ (B.nctx ns cv tv s0 f).nP + (B.nctx ns cv tv s0 f).names.length + 0; omega
    · refine Nat.le_trans (hdf t ht) ?_
      show B.np ≤ B.np + (B.nctx ns cv tv s0 f).names.length + 0; omega
  rw [← hds] at u2 ⊢
  have ud := u.le_dec (k := u.top) (Z := NoW)
  have xd := u1.trans ud u1.top
  have hW := (h.no xd).nc.wx (h.no xd).ph (h.no xd).ql (h.no xd).st (h.no xd).al f
  show wp (PM.call (Fd C Nm.prog _ [nw B.np + nw B.tys.length, cw, uw, kd, nw ds.length]) _ _) _ _ _
  rw [Fd_nest_inst_type G.hctx, nwA, ← hNN, ← hlen]
  refine wp_call ((u.dec.instType hW.wc (ctx := B.nctx ns cv tv s0 f) hf hW.nn hW.st (hi := (B.nctx ns cv tv s0 f).nP + (B.nctx ns cv tv s0 f).names.length) (Nat.le_add_right _ _) (by omega) (xd.nm hc) (xd.lz hu) (ud.ts u2 (Nat.le_refl _)) (by omega) hcl').imp
    (fun ty s5 ⟨v, cty, v1, v2, _, _, v5⟩ => wp_popS (wp_seqS ?_)) fun _ _ _ q => wp_throw q)
  have xv := xd.trans v1 xd.top
  have vd := v.le_dec (k := v.top) (Z := NoW)
  have xvd := xv.trans vd xv.top
  have hvd := h.no xvd
  have hWv := hvd.nc.wx hvd.ph hvd.ql hvd.st hvd.al f
  show wp (PM.call (Fd C Nm.prog _ [nw (sdU ds'), 293265735680, 0, 0, cw, uw, kd, nw ds'.length, nw npc, ty]) _ _) _ _ _
  rw [Fd_nest_cont_key G.hctx]
  have hFm : v.dec.Frm (B.nctx ns cv tv s0 f) 293265735680 [] psB := ⟨by decide, rfl, by decide, by decide, fun i hi => absurd hi (Nat.not_lt_zero _), hWv.ri _ (by decide) (by decide) (by decide)⟩
  have uvd := (ud.trans v1 ud.top).trans vd (Nat.le_trans ud.top v1.top)
  refine wp_call ((v.dec.contKey Y (ctx := B.nctx ns cv tv s0 f) (prog := []) (kb := 0) (f := sdU ds') (Kx.nestPos Y (ctx := B.nctx ns cv tv s0 f) hf _) hf hWv (hK.no xvd (Nat.le_refl _)) (fun q hq => Nat.lt_of_lt_of_le (hH q hq) xvd.top) hFm (xvd.nm hc) hI (xvd.lz hu) (uvd.ts u2 (Nat.le_refl _)) hcl' hrg' (by omega) hnp (vd.den v2) (by decide)).imp
    (fun _ s6 ⟨_, z, st', z1, z2, z3⟩ => wp_pure (wp_pure ?_)) fun _ _ _ q => wp_throw q)
  refine ⟨z, st', (xvd.mono (Nat.le_refl _) fun _ q => q.elim).trans z1 xvd.top, z2, fun m hm => ?_⟩
  obtain ⟨k1, k2⟩ := z3 m hm
  refine ⟨xvd.p m k1, fun env' ps g1 g2 g3 ks => ?_⟩
  have r1 := v5 (semOps V G.env m.M (B.nctx ns cv tv s0 f).sort) env' g2 rfl
  have r2 := k2 env' ps g1 g2 g3
  have e : nestSeedOf (B.nctx ns cv tv s0 f) (B.hls tv cv) n us ds npc = (⟨n, us, ds'⟩, npc) := by rw [hds]; rfl
  rw [e]
  conv => lhs; unfold nestSeeds
  have r1 : nestInstType (B.nctx ns cv tv s0 f) (semOps V G.env m.M (B.nctx ns cv tv s0 f).sort) env' ((B.nctx ns cv tv s0 f).hiAt 0) ⟨n, us, ds'⟩ = .ok (cty.piBinders.1.length, cty) := r1
  have r2 : nestContKey (B.nctx ns cv tv s0 f) (semOps V G.env m.M (B.nctx ns cv tv s0 f).sort) env' (ConLeche.nestPos (semOps V G.env m.M (B.nctx ns cv tv s0 f).sort) env' (B.nctx ns cv tv s0 f) (ds'.foldl (fun a d => max a (whnfWalkFuel d)) fuelSlack)) [] 0 n us ds' npc cty st = .ok (.nested (0 != 0), st') := r2
  simp only [r1, r2, bind, Except.bind]
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.Pvs.seed
