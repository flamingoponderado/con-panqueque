import ConPanqueque.Lift.Trial.BkHf

/-!
# Trial: a class of the recursors, walked

**`Kx.Pvs.seed`**: `ind_nest_seed` is one step of `nestSeeds`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Verify
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-! ### Which variables -/

theorem range_replaceFVars {f : Nat → Option Expr} {N : Nat} (hf : ∀ i r, f i = some r → r.fvarRange ≤ N) : ∀ (e : Expr), e.fvarRange ≤ N → (e.replaceFVars f).fvarRange ≤ N
  | .bvar _, h | .sort _, h | .const _ _, h | .lit _, h => h
  | .fvar i ty, h => by
    unfold Expr.replaceFVars
    cases hc : f i with
    | none => exact h
    | some r => exact hf i r hc
  | .app a b, h => by
    simp only [Expr.fvarRange, Nat.max_le] at h
    simp only [Expr.replaceFVars, Expr.fvarRange, Nat.max_le]
    exact ⟨range_replaceFVars hf a h.1, range_replaceFVars hf b h.2⟩
  | .lam a b, h | .forallE a b, h => by
    simp only [Expr.fvarRange, Nat.max_le] at h
    simp only [Expr.replaceFVars, Expr.fvarRange, Nat.max_le]
    exact ⟨range_replaceFVars hf a h.1, range_replaceFVars hf b h.2⟩
  | .letE a b c, h => by
    simp only [Expr.fvarRange, Nat.max_le] at h
    simp only [Expr.replaceFVars, Expr.fvarRange, Nat.max_le]
    exact ⟨⟨range_replaceFVars hf a h.1.1, range_replaceFVars hf b h.1.2⟩, range_replaceFVars hf c h.2⟩
  | .proj _ _ e, h => by
    simp only [Expr.fvarRange] at h
    simp only [Expr.replaceFVars, Expr.fvarRange]
    exact range_replaceFVars hf e h

theorem range_replaceApps {f : Name → List Level → Option Expr} {b n N : Nat} (hf : ∀ c us r, f c us = some r → r.fvarRange ≤ N) : ∀ (e : Expr), e.fvarRange ≤ N → (e.replaceApps f b n).fvarRange ≤ N := by
  have hh : ∀ {e r : Expr}, e.appHole? f b n = some r → r.fvarRange ≤ N := fun h => by
    unfold Expr.appHole? at h
    obtain ⟨p, -, h⟩ := Option.bind_eq_some_iff.1 h
    exact hf _ _ _ h
  intro e
  induction e with
  | bvar _ | sort _ | lit _ | fvar _ _ _ => intro h; rw [Expr.replaceApps]; exact h
  | const c us =>
    intro h
    rw [Expr.replaceApps]
    cases hc : (Expr.const c us).appHole? f b n with
    | none => exact h
    | some r => exact hh hc
  | app a x iha ihx =>
    intro h
    rw [Expr.replaceApps]
    cases hc : (Expr.app a x).appHole? f b n with
    | some r => exact hh hc
    | none =>
      simp only [Expr.fvarRange, Nat.max_le] at h
      simp only [Option.getD_none, Expr.fvarRange, Nat.max_le]
      exact ⟨iha h.1, ihx h.2⟩
  | lam a b iha ihb | forallE a b iha ihb =>
    intro h
    simp only [Expr.fvarRange, Nat.max_le] at h
    simp only [Expr.replaceApps, Expr.fvarRange, Nat.max_le]
    exact ⟨iha h.1, ihb h.2⟩
  | letE a b c iha ihb ihc =>
    intro h
    simp only [Expr.fvarRange, Nat.max_le] at h
    simp only [Expr.replaceApps, Expr.fvarRange, Nat.max_le]
    exact ⟨⟨iha h.1.1, ihb h.1.2⟩, ihc h.2⟩
  | proj _ _ e ihe =>
    intro h
    simp only [Expr.fvarRange] at h
    simp only [Expr.replaceApps, Expr.fvarRange]
    exact ihe h

/-- A parameter of a class, in the walk's variables. -/
def sdF (ctx : NestCtx) (holes : List Expr) (x : Expr) : Expr := (x.replaceApps (nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP).replaceFVars (nestKeyMap ctx.params holes)

theorem nwL {n : Nat} (h : n < 2 ^ 64) : (nw n).toNat = n := by unfold nw; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

/-- The fuel of a class. -/
def sdU (ds : List Expr) : Nat := ds.foldl (fun a d => max a (whnfWalkFuel d)) fuelSlack

theorem sdU_snoc (ds : List Expr) (d : Expr) : sdU (ds ++ [d]) = max (sdU ds) (d.depth + 1024) := by unfold sdU; rw [List.foldl_append]; rfl

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat} {F : Name → Nat → W} {cv tv : List Expr} {p : W} {cap : Nat} {es : List QE} {b : Nat} {s0 : Level}

/-- The map stays where its half words do. -/
theorem Kx.Map.keep {x : Kx V G g0 s} {y : Kx V G g0 s'} {k : Nat} {Z : W → Prop} (hl : x.Le k Z y) {p : W} {n lo : Nat} {f : Nat → Option Expr} (hd : x.Map p n lo f) (e : ∀ j, j < n → ld32 C s'.mem (ad4 p j) = ld32 C s.mem (ad4 p j)) : y.Map p n lo f := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := hd
  refine ⟨⟨h1, h2, Nat.le_trans h3 hl.top⟩, h4, fun j hj => ?_, h6⟩
  obtain ⟨w, w1, w2, w3⟩ := h5 j hj
  exact ⟨w, (e j hj).trans w1, w2, fun q => (w3 q).imp fun _ r => ⟨r.1, hl.den r.2⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **The map of the block**: parameters, then holes. -/
theorem Kx.seedMap {s1 : St σ} {x : Kx V G g0 s1} {z : Kx V G g0 s} (xz : x.Le x.top NoW z) {mp kd a b' c d e d1 d2 : W} {ds hs : List Expr} (e1' : s1.mem 292057776280 = d1) (e2' : s1.mem 292057776288 = d2) (hd : x.Ts d1 ds) (hh : x.Ts d2 hs) (hb : z.Buf mp (ds.length + hs.length + 1)) (hm : x.top ≤ mp.toNat)
    {Q : SR → St σ → Prop} (hQ : ∀ s' (y : Kx V G g0 s'), x.Le x.top NoW y → z.top ≤ y.top → y.Map mp (ds.length + hs.length) 0 (nestKeyMap ds hs) → Q (SR.norm [mp, kd, nw hs.length, nw ds.length, a, b', c, d, e]) s') :
    wp (PM.popS List.tail ((PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 4 0 then 1 else 0)) (fun x => PM.ev (fun s => ld64 C s.mem 292057776280) fun v => PM.ev (fun s => ld32 C s.mem (v + x.getD 0 0 <<< (2 : Nat))) fun v => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 1 0 + x.getD 0 0 <<< (2 : Nat)) v) (PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1))))) [0, mp, kd, nw hs.length, nw ds.length, a, b', c, d, e]).seqS fun x => PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 3 0 then 1 else 0)) (fun x => PM.ev (fun s => ld64 C s.mem 292057776288) fun v => PM.ev (fun s => ld32 C s.mem (v + x.getD 0 0 <<< (2 : Nat))) fun v => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 1 0 + (x.getD 4 0 + x.getD 0 0) <<< (2 : Nat)) v) (PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1))))) (x.set 0 0))) Q X s := by
  have hb3 := hb.2.2
  have hzh := z.th
  have hzl := z.tl
  have x8 := x.t8
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  have dl : ds.length < 2 ^ 31 := by have := hb.2.1; omega
  have hl : hs.length < 2 ^ 31 := by have := hb.2.1; omega
  have dm : ∀ (m : W → W) (a : W), 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0 → ld64 C m a = some (m a) := fun m a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  -- the state between two copies
  let J : Nat → ∀ {s5 : St σ}, Kx V G g0 s5 → Prop := fun i _ y => x.Le x.top NoW y ∧ z.top ≤ y.top ∧ y.Fil mp (ds.length + hs.length + 1) (fun j => j < i) (fun j => (ds ++ hs).getD j (.sort .zero))
  have put : ∀ {s5 : St σ} (y : Kx V G g0 s5) (i : Nat) (v : W) (hi : i < ds.length + hs.length), J i y → y.D v ((ds ++ hs).getD i (.sort .zero)) → ∃ m', ConPanqueque.Lift.st32 C s5.mem (ad4 mp i) v = some m' ∧ ∃ u : Kx V G g0 (⟨m', s5.clock, s5.ffi⟩ : St σ), J (i + 1) u := fun {s5} y i v hi ⟨j1, j2, j3⟩ hv => by
    obtain ⟨m1, k1, -, u, k3, k4, k5⟩ := j3.put (j := i) (by omega) hv (Z := NoW)
    refine ⟨m1, k1, u, j1.trans (k3.mono (by omega) fun _ q => q) (Nat.le_refl _), by omega, k5.re fun j _ hj => ⟨?_, rfl⟩⟩
    show j < i ∨ j = i
    omega
  have c1 : ∀ {s5 : St σ} (y : Kx V G g0 s5), x.Le x.top NoW y → s5.dec.mem 292057776280 = d1 ∧ s5.dec.mem 292057776288 = d2 := fun y h => ⟨(h.ps _ (by unfold Pst; decide) fun q => q).trans e1', (h.ps _ (by unfold Pst; decide) fun q => q).trans e2'⟩
  refine wp_popS (wp_seqS (wp_count (a := 0) (b := 4) (n := ds.length) (by omega) (fun i vs s5 => i ≤ ds.length ∧ ∃ y : Kx V G g0 s5, vs = [nw i, mp, kd, nw hs.length, nw ds.length, a, b', c, d, e] ∧ J i y)
    (fun i vs s2 ⟨h1, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, z, rfl, xz, Nat.le_refl _, .start hb fun j _ => Nat.not_lt_zero j⟩))
  · rintro i vs s5 hi' ⟨-, y, rfl, j⟩
    obtain ⟨v, v1, v2⟩ := (j.1.ts hd (Nat.le_refl _)).ld hi'
    obtain ⟨m1, k1, u, k2⟩ := put y i v (by omega) j (by rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi', List.getElem?_eq_getElem hi']; exact v2)
    refine wp_ev ((dm _ _ (by decide)).trans (congrArg some (c1 y j.1).1)) (wp_ev v1 (wp_upd k1 (wp_pure ⟨hi', u.dec, by show [nw i + 1, _, _, _, _, _, _, _, _, _] = _; rw [e1], k2.1.trans u.le_dec k2.1.top, k2.2.1, k2.2.2.move (k := u.top) (Z := NoW) u.le_dec (Nat.le_refl _)⟩)))
  rintro vs s5 ⟨-, y, rfl, j⟩
  show wp _ _ _ _
  refine wp_count (a := 0) (b := 3) (n := hs.length) (by omega) (fun i vs s5 => i ≤ hs.length ∧ ∃ y : Kx V G g0 s5, vs = [nw i, mp, kd, nw hs.length, nw ds.length, a, b', c, d, e] ∧ J (ds.length + i) y)
    (fun i vs s2 ⟨h1, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, y, rfl, j⟩
  · rintro i vs s5 hi' ⟨-, y, rfl, j⟩
    obtain ⟨v, v1, v2⟩ := (j.1.ts hh (Nat.le_refl _)).ld hi'
    obtain ⟨m1, k1, u, k2⟩ := put y (ds.length + i) v (by omega) j (by rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi']; exact v2)
    refine wp_ev ((dm _ _ (by decide)).trans (congrArg some (c1 y j.1).2)) (wp_ev v1 (wp_upd (by show ConPanqueque.Lift.st32 C _ (mp + (nw ds.length + nw i) <<< (2 : Nat)) v = _; rw [nwA]; exact k1) (wp_pure ⟨hi', u.dec, by show [nw i + 1, _, _, _, _, _, _, _, _, _] = _; rw [e1], k2.1.trans u.le_dec k2.1.top, k2.2.1, k2.2.2.move (k := u.top) (Z := NoW) u.le_dec (Nat.le_refl _)⟩)))
  rintro vs s6 ⟨-, y, rfl, j1, j2, ⟨b1, b2, b3⟩, j4⟩
  refine hQ _ y j1 j2 ⟨⟨b1, b2, by omega⟩, by omega, fun j hj => ?_, fun i hi => ?_⟩
  · obtain ⟨w, w1, -, w3⟩ := j4 j (by omega) hj
    have e : (ds ++ hs)[j]? = some ((ds ++ hs).getD j (.sort .zero)) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_append]; exact hj)]; rfl
    refine ⟨w, w1, fun w0 => absurd w0 (y.ne0 w3), fun _ => ⟨_, by rw [Nat.zero_add, nestKeyMap_get]; exact e, w3⟩⟩
  · rw [nestKeyMap_get]
    exact List.getElem?_eq_none (by rw [List.length_append]; omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **The parameters of the class**, and the fuel. -/
theorem Kx.Pvs.seedRun {x : Kx V G g0 s} (h : x.Pvs pl B ns F cv tv p cap es b s0) (f : Name → Option ConstantInfo) {kd mp cw uw dw e : W} {ds : List Expr} (hd : x.Ts dw ds) (hl : ds.length < 2 ^ 30) {z : Kx V G g0 s'} (xz : x.Le x.top NoW z)
    (hM : z.Map mp (B.np + B.tys.length) 0 (nestKeyMap (B.nctx ns cv tv s0 f).params (B.hls tv cv))) (hK : z.Buf kd (ds.length + 1)) (hkd : x.top ≤ kd.toNat) (hkm : kd.toNat + 4 * (ds.length + 1) ≤ mp.toNat) {Q : SR → St σ → Prop}
    (hQ : ∀ s2 (y : Kx V G g0 s2), x.Le x.top NoW y → y.Ts kd (ds.map (sdF (B.nctx ns cv tv s0 f) (B.hls tv cv))) →
      Q (.norm [nw ds.length, nw (sdU (ds.map (sdF (B.nctx ns cv tv s0 f) (B.hls tv cv)))), mp, kd, nw B.tys.length, nw B.np, cw, uw, dw, nw ds.length, e]) s2) :
    wp (PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 9 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 8 0 + x.getD 0 0 <<< (2 : Nat))) fun y => PM.ev (fun s => ld64 C s.mem 292057776184) fun y_1 => (Fd C Nm.prog (nm [105, 120, 95, 114, 97, 112, 112]) [y, y_1, x.getD 5 0, 0, x.getD 4 0]).call (fun w => PM.popS List.tail (((Fd C Nm.prog (nm [105, 120, 95, 114, 101, 102, 118]) [w, x.getD 2 0, x.getD 5 0 + x.getD 4 0, 0]).call (fun w => PM.pure (SR.norm (w :: x))) PM.throw).seqS fun x => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 4 0 + x.getD 1 0 <<< (2 : Nat)) (x.getD 0 0)) ((Fd C Nm.prog (nm [105, 120, 95, 100, 101, 112, 116, 104]) [x.getD 0 0]).call (fun w => PM.popS List.tail ((if x.getD 2 0 < w + 1024 then PM.pure (SR.norm (w :: x.set 2 (w + 1024))) else PM.pure (SR.norm (w :: x))).seqS fun x => PM.pure (SR.norm (x.set 2 (x.getD 2 0 + 1))))) PM.throw))) PM.throw) [0, 1024, mp, kd, nw B.tys.length, nw B.np, cw, uw, dw, nw ds.length, e]) Q X s' := by
  have hnt := h.ph.ph.tab.ntl
  have hnp := h.nc.np
  have hN := B.nctx_names ns cv tv s0 f
  have hL : (B.nctx ns cv tv s0 f).lps = B.lps := BlE.lps0 h.ph.ph.nt0 ns cv s0
  have hnl : B.names.length = B.tys.length := List.length_map ..
  have x8 := x.t8; have hzh := z.th
  have hk3 := hK.2.2; have hk1 := hK.1; have hk2 := hK.2.1
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  have dm : ∀ (m : W → W) (a : W), 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0 → ld64 C m a = some (m a) := fun m a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  obtain ⟨g, hg⟩ : ∃ g, g = sdF (B.nctx ns cv tv s0 f) (B.hls tv cv) := ⟨_, rfl⟩
  rw [← hg] at hQ
  have hml : (ds.map g).length = ds.length := List.length_map ..
  refine wp_count (a := 0) (b := 9) (n := ds.length) (by omega) (fun i vs s5 => i ≤ ds.length ∧ ∃ y : Kx V G g0 s5, vs = [nw i, nw (sdU ((ds.map g).take i)), mp, kd, nw B.tys.length, nw B.np, cw, uw, dw, nw ds.length, e] ∧ sdU ((ds.map g).take i) < 2 ^ 33 ∧ x.Le x.top NoW y ∧ z.top ≤ y.top ∧
      y.Map mp (B.np + B.tys.length) 0 (nestKeyMap (B.nctx ns cv tv s0 f).params (B.hls tv cv)) ∧ y.Fil kd (ds.length + 1) (fun j => j < i) (fun j => (ds.map g).getD j (.sort .zero)))
    (fun i vs s2 ⟨h1, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, z, rfl, show sdU [] < 2 ^ 33 by decide, xz, Nat.le_refl _, hM, .start hK fun j _ => Nat.not_lt_zero j⟩
  · rintro i vs s5 hi ⟨-, y, rfl, y0, y1, yt, y2, y3⟩
    have xd := y1.trans (y.le_dec (k := y.top)) y1.top
    obtain ⟨v, v1, v2⟩ := (xd.ts hd (Nat.le_refl _)).ld hi
    have hyd := h.no xd
    have hgi : (ds.map g).getD i (.sort .zero) = g ds[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
    have htk : (ds.map g).take (i + 1) = (ds.map g).take i ++ [g ds[i]] := by
      rw [List.take_succ_eq_append_getElem (by rw [hml]; exact hi), List.getElem_map]
    generalize ds[i] = d at v2 hgi htk
    obtain ⟨uu, huu⟩ : ∃ w, w = s5.dec.mem 292057776184 := ⟨_, rfl⟩
    refine wp_ev v1 (wp_ev ((dm _ _ (by decide)).trans (congrArg some huu.symm)) ?_)
    show wp (PM.call (Fd C Nm.prog _ [v, uu, nw B.np, 0, nw B.tys.length]) _ _) _ _ _
    rw [Fd_ix_rapp G.hctx, show nw B.tys.length = nw (B.nctx ns cv tv s0 f).names.length by rw [hN, hnl]]
    have ydd := y.dec.le_dec (k := y.dec.top) (Z := NoW)
    have hdd := hyd.no ydd
    refine wp_call ((y.dec.dec.rapp (n := B.np) (names := (B.nctx ns cv tv s0 f).names) (us := (B.nctx ns cv tv s0 f).lps.map .param) (ydd.den v2) (by rw [hL]; exact (huu ▸ hdd.ph.ph.lps.lsv).ldR)
      (.inl ⟨rfl, by rw [hN]; exact hdd.ph.ph.im.mem hdd.ph.ph.f1⟩) hdd.ph.ph.s0 (by rw [hN, hnl]; omega)).imp (fun w1 s6 ⟨a, a1, a2⟩ => ?_) fun _ _ _ q => wp_throw q)
    rw [show nw (B.nctx ns cv tv s0 f).names.length = nw B.tys.length by rw [hN, hnl]]
    refine wp_popS (wp_seqS ?_)
    show wp (PM.call (Fd C Nm.prog _ [w1, mp, nw B.np + nw B.tys.length, 0]) _ _) _ _ _
    rw [Fd_ix_refv G.hctx, nwA]
    have ya : y.Le y.top NoW a := (y.le_dec.trans ydd (Nat.le_refl _)).trans a1 (Nat.le_refl _)
    have ad := a.le_dec (k := a.top) (Z := NoW)
    have yad := ya.trans ad ya.top
    refine wp_call ((a.dec.refv (n := B.np + B.tys.length) (lo := 0) (ad.den a2) (yad.map y2 (Nat.le_refl _))).imp (fun w2 s7 ⟨c, c1, c2⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
    have yc := yad.trans c1 yad.top
    have c2 : c.D w2 (g d) := by rw [hg]; exact c2
    have hyc := yc.top
    obtain ⟨m1, k1, kk, u, k3, k4, k5⟩ := (y3.move yc (Nat.le_refl _)).put (j := i) (by omega) (by rw [hgi]; exact c2) (Z := NoW)
    refine wp_upd k1 ?_
    have xu := (y1.trans yc y1.top).trans (k3.mono (k' := x.top) (by omega) fun _ q => q) (Nat.le_refl _)
    have hth := c.th
    have hMu : u.Map mp (B.np + B.tys.length) 0 (nestKeyMap (B.nctx ns cv tv s0 f).params (B.hls tv cv)) := by
      have hMc := yc.map y2 (Nat.le_refl _)
      have m1 := hMc.1
      refine hMc.keep k3 fun j hj => kk _ ?_ fun e => ?_
      · rw [ad4_toNat (by omega)]; omega
      · have := congrArg BitVec.toNat e
        rw [ad4_toNat (by omega), ad4_toNat (by omega)] at this; omega
    show wp (PM.call (Fd C Nm.prog _ [w2]) _ _) _ _ _
    rw [Fd_ix_depth G.hctx]
    have ud := u.le_dec (k := u.top) (Z := NoW)
    refine wp_call ((u.dec.depth (ud.den (k3.den c2))).imp (fun w3 s8 ⟨o1, o2, o, o3, _⟩ => wp_popS (wp_seqS ?_)) fun _ _ _ q => wp_throw q)
    have uo := ud.trans (o3 _) (Nat.le_refl _)
    have hS := sdU_snoc ((ds.map g).take i) (g d)
    rw [← htk] at hS
    have hfin : ∀ r, r = nw (sdU ((ds.map g).take (i + 1))) → loopQ (fun vs s5 => i + 1 ≤ ds.length ∧ ∃ y : Kx V G g0 s5, vs = [nw (i + 1), nw (sdU ((ds.map g).take (i + 1))), mp, kd, nw B.tys.length, nw B.np, cw, uw, dw, nw ds.length, e] ∧ sdU ((ds.map g).take (i + 1)) < 2 ^ 33 ∧ x.Le x.top NoW y ∧ z.top ≤ y.top ∧
        y.Map mp (B.np + B.tys.length) 0 (nestKeyMap (B.nctx ns cv tv s0 f).params (B.hls tv cv)) ∧ y.Fil kd (ds.length + 1) (fun j => j < i + 1) (fun j => (ds.map g).getD j (.sort .zero))) Q (.norm [nw i + 1, r, mp, kd, nw B.tys.length, nw B.np, cw, uw, dw, nw ds.length, e]) s8 := fun r hr => by
      subst hr
      refine ⟨hi, o, by rw [e1], by rw [hS]; omega, xu.trans uo xu.top, by have := uo.top; omega, uo.map hMu (Nat.le_refl _), (k5.move uo (Nat.le_refl _)).re fun j _ hj => ⟨?_, rfl⟩⟩
      show j < i ∨ j = i
      omega
    have ew : w3 + 1024 = nw ((g d).depth + 1024) := by rw [o1, ← nwA]; rfl
    show wp (if nw (sdU ((ds.map g).take i)) < w3 + 1024 then _ else _) _ _ _
    rw [ew]
    refine wp_ite (fun q => wp_pure (wp_pure (hfin _ ?_))) fun q => wp_pure (wp_pure (hfin _ ?_))
    · have := BitVec.lt_def.1 q
      rw [nwL (by omega), nwL (by omega)] at this
      rw [hS, Nat.max_eq_right (by omega)]
    · have : ¬ sdU ((ds.map g).take i) < (g d).depth + 1024 := fun h => q (BitVec.lt_def.2 (by rw [nwL (by omega), nwL (by omega)]; exact h))
      rw [hS, Nat.max_eq_left (by omega)]
  · rintro vs s5 ⟨-, y, rfl, -, y1, -, -, y3⟩
    rw [List.take_of_length_le (by omega)]
    exact hQ _ y y1 (y3.ts (by omega) (fun j hj => by omega) fun j hj => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl)
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.range_replaceApps
#print axioms ConPanqueque.Lift.Front.Kx.seedMap
#print axioms ConPanqueque.Lift.Front.Kx.Pvs.seedRun
