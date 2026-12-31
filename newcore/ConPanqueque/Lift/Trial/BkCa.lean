import ConPanqueque.Lift.Trial.BkPk

/-!
# Trial: the loops of `nest_ctors` that make no walk

**`Kx.keyMap`**: the map of `nestKeyMap`.  **`Kx.argsOcc`**: no argument mentions the block.  **`Kx.usedRun`**: no field reads
a field that is not ordinary.  **`Kx.dsRun`**: the parameters read back.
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

/-! ### Reference side -/

theorem nestKeyMap_get (ds hs : List Expr) (i : Nat) : nestKeyMap ds hs i = (ds ++ hs)[i]? := by
  unfold nestKeyMap
  by_cases h : i < ds.length
  · rw [ite_eq_left h, List.getElem?_append_left h]
  · rw [ite_eq_right h, List.getElem?_append_right (by omega)]

/-- A closed telescope without its first binders. -/
theorem closeB_strip (i : Nat) (body : Expr) : ∀ (ds : List Expr) (m j : Nat), j ≤ ds.length → ∃ bs, (closeB .forallE i ds m body).stripPis j = some (bs, closeB .forallE i (ds.drop j) (m + j) body)
  | _, _, 0, _ => ⟨[], rfl⟩
  | d :: ds, m, j + 1, h => by
    obtain ⟨bs, e⟩ := closeB_strip i body ds (m + 1) j (Nat.le_of_succ_le_succ h)
    refine ⟨d.abstractRange i m :: bs, ?_⟩
    rw [closeB, Expr.stripPis, e, List.drop_succ_cons, show m + 1 + j = m + (j + 1) by omega]; rfl
  | [], _, _ + 1, h => absurd h (Nat.not_succ_le_zero _)

theorem used_close {nds : List Expr} {hi i : Nat} {cur : Expr} (hi' : i < nds.length) : structUsedLater (closeTelescope nds hi cur) 0 i = (closeB .forallE hi (nds.drop (i + 1)) (i + 1) cur).hasLooseBVarB 0 := by
  obtain ⟨bs, e⟩ := closeB_strip hi cur nds 0 (i + 1) hi'
  rw [close_range]; unfold structUsedLater
  rw [show 0 + i + 1 = i + 1 by omega, e, Nat.zero_add]

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s0 : St σ}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **The map of a key.** -/
theorem Kx.keyMap {x : Kx V G g0 s0} {z : Kx V G g0 s} (xz : x.Le x.top NoW z) {d h mp o1 r ff pp pn hi us gn cd nct : W} {ds hs : List Expr} (hd : x.Ts d ds) (hh : x.Ts h hs) (hb : z.Buf mp (ds.length + hs.length + 1)) (hm : x.top ≤ mp.toNat)
    {Q : SR → St σ → Prop} (hQ : ∀ s' (y : Kx V G g0 s'), x.Le x.top NoW y → z.top ≤ y.top → y.Map mp (ds.length + hs.length) 0 (nestKeyMap ds hs) → Q (SR.norm [mp, o1, r, ff, pp, pn, hi, us, d, nw ds.length, gn, nw hs.length, h, cd, nct]) s') :
    wp (PM.popS List.tail ((PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 10 0 then 1 else 0)) (fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 9 0 + x.getD 0 0 <<< (2 : Nat))) fun v =>
        PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 1 0 + x.getD 0 0 <<< (2 : Nat)) v) (PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1))))) [0, mp, o1, r, ff, pp, pn, hi, us, d, nw ds.length, gn, nw hs.length, h, cd, nct]).seqS fun x =>
      PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 12 0 then 1 else 0)) (fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 13 0 + x.getD 0 0 <<< (2 : Nat))) fun v =>
        PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 1 0 + (x.getD 10 0 + x.getD 0 0) <<< (2 : Nat)) v) (PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1))))) (x.set 0 0))) Q X s := by
  have hb3 := hb.2.2
  have hzh := z.th
  have hzl := z.tl
  have x8 := x.t8
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  have dl : ds.length < 2 ^ 31 := by have := hb.2.1; omega
  have hl : hs.length < 2 ^ 31 := by have := hb.2.1; omega
  -- the state between two copies
  let J : Nat → ∀ {s5 : St σ}, Kx V G g0 s5 → Prop := fun i _ y => x.Le x.top NoW y ∧ z.top ≤ y.top ∧ y.Fil mp (ds.length + hs.length + 1) (fun j => j < i) (fun j => (ds ++ hs).getD j (.sort .zero))
  have put : ∀ {s5 : St σ} (y : Kx V G g0 s5) (i : Nat) (v : W) (hi : i < ds.length + hs.length), J i y → y.D v ((ds ++ hs).getD i (.sort .zero)) → ∃ m', ConPanqueque.Lift.st32 C s5.mem (ad4 mp i) v = some m' ∧ ∃ u : Kx V G g0 (⟨m', s5.clock, s5.ffi⟩ : St σ), J (i + 1) u := fun {s5} y i v hi ⟨j1, j2, j3⟩ hv => by
    obtain ⟨m1, k1, -, u, k3, k4, k5⟩ := j3.put (j := i) (by omega) hv (Z := NoW)
    refine ⟨m1, k1, u, j1.trans (k3.mono (by omega) fun _ q => q) (Nat.le_refl _), by omega, k5.re fun j _ hj => ⟨?_, rfl⟩⟩
    show j < i ∨ j = i
    omega
  refine wp_popS (wp_seqS (wp_count (a := 0) (b := 10) (n := ds.length) (by omega) (fun i vs s5 => i ≤ ds.length ∧ ∃ y : Kx V G g0 s5, vs = [nw i, mp, o1, r, ff, pp, pn, hi, us, d, nw ds.length, gn, nw hs.length, h, cd, nct] ∧ J i y)
    (fun i vs s2 ⟨h1, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, z, rfl, xz, Nat.le_refl _, .start hb fun j _ => Nat.not_lt_zero j⟩))
  · rintro i vs s5 hi' ⟨-, y, rfl, j⟩
    obtain ⟨v, v1, v2⟩ := (j.1.ts hd (Nat.le_refl _)).ld hi'
    obtain ⟨m1, k1, u, k2⟩ := put y i v (by omega) j (by rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi', List.getElem?_eq_getElem hi']; exact v2)
    refine wp_ev v1 (wp_upd k1 (wp_pure ⟨hi', u.dec, by show [nw i + 1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] = _; rw [e1], k2.1.trans u.le_dec k2.1.top, k2.2.1, k2.2.2.move (k := u.top) (Z := NoW) u.le_dec (Nat.le_refl _)⟩))
  rintro vs s5 ⟨-, y, rfl, j⟩
  show wp _ _ _ _
  refine wp_count (a := 0) (b := 12) (n := hs.length) (by omega) (fun i vs s5 => i ≤ hs.length ∧ ∃ y : Kx V G g0 s5, vs = [nw i, mp, o1, r, ff, pp, pn, hi, us, d, nw ds.length, gn, nw hs.length, h, cd, nct] ∧ J (ds.length + i) y)
    (fun i vs s2 ⟨h1, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, y, rfl, j⟩
  · rintro i vs s5 hi' ⟨-, y, rfl, j⟩
    obtain ⟨v, v1, v2⟩ := (j.1.ts hh (Nat.le_refl _)).ld hi'
    obtain ⟨m1, k1, u, k2⟩ := put y (ds.length + i) v (by omega) j (by rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi']; exact v2)
    refine wp_ev v1 (wp_upd (by show ConPanqueque.Lift.st32 C _ (mp + (nw ds.length + nw i) <<< (2 : Nat)) v = _; rw [nwA]; exact k1) (wp_pure ⟨hi', u.dec, by show [nw i + 1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] = _; rw [e1], k2.1.trans u.le_dec k2.1.top, k2.2.1, k2.2.2.move (k := u.top) (Z := NoW) u.le_dec (Nat.le_refl _)⟩))
  rintro vs s6 ⟨-, y, rfl, j1, j2, ⟨b1, b2, b3⟩, j4⟩
  refine hQ _ y j1 j2 ⟨⟨b1, b2, by omega⟩, by omega, fun j hj => ?_, fun i hi => ?_⟩
  · obtain ⟨w, w1, -, w3⟩ := j4 j (by omega) hj
    have e : (ds ++ hs)[j]? = some ((ds ++ hs).getD j (.sort .zero)) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_append]; exact hj)]; rfl
    refine ⟨w, w1, fun w0 => absurd w0 (y.ne0 w3), fun _ => ⟨_, by rw [Nat.zero_add, nestKeyMap_get]; exact e, w3⟩⟩
  · rw [nestKeyMap_get]
    exact List.getElem?_eq_none (by rw [List.length_append]; omega)

set_option maxHeartbeats 1000000 in
/-- **No argument mentions the block.** -/
theorem Kx.argsOcc (x : Kx V G g0 s) {names : List Name} {np hi m : Nat} (hN : x.Nn names np) (h1 : np ≤ hi) (h2 : hi < 2 ^ 32) {r : List W} (hr : r.getD m 0 = nw hi) {N : W} {t : Expr} (hd : x.D N t)
    {Q : SR → St σ → Prop} (hQ : ∀ N' s' (y : Kx V G g0 s'), (∀ k, x.Le k NoW y) → y.top = x.top → (∀ a ∈ t.getAppArgs, a.nestOcc names np hi = false) → Q (SR.norm (N' :: r)) s') :
    wp (PM.while (fun x1 x2 => (ld8 C x2.mem (x1.getD 0 0 <<< (4 : Nat) + 12)).bind fun x => some (if x = 4 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 0 0 <<< (4 : Nat) + 4)) fun y =>
      (Fd C Nm.prog (nm [110, 101, 115, 116, 95, 111, 99, 99]) [y, x.getD (m + 1) 0]).call (fun w => if w = 0 then PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 0 0 <<< (4 : Nat))) fun v => PM.pure (SR.norm (x.set 0 v)) else PM.throw (nm [69, 114, 114]) 18) PM.throw) (N :: r)) Q X s := by
  refine wp_while (fun vs s2 => ∃ (y : Kx V G g0 s2) (N' : W) (t' : Expr), vs = N' :: r ∧ (∀ k, x.Le k NoW y) ∧ y.top = x.top ∧ y.D N' t' ∧ ((∀ a ∈ t'.getAppArgs, a.nestOcc names np hi = false) → ∀ a ∈ t.getAppArgs, a.nestOcc names np hi = false)) ?_
    ⟨x, N, t, rfl, fun _ => .refl _, rfl, hd, id⟩
  rintro vs s2 ⟨y, N', t', rfl, y1, y2, y3, y4⟩
  obtain ⟨tg, t1, t2⟩ := y3.tag4
  refine ⟨_, congrArg (fun o : Option W => o.bind fun x => some (if x = 4 then 1 else 0)) t1, fun q => ?_, fun q => ?_⟩
  · have q := if1.1 q
    exact hQ _ _ y y1 y2 (y4 fun a ha => by rw [(fn_not fun f e h => q (t2.2 ⟨f, e, h⟩)).2] at ha; exact nomatch ha)
  · obtain ⟨F, E, rfl⟩ := t2.1 (Classical.byContradiction fun h => q (if1.2 h))
    obtain ⟨a, b, b1, b2, -, -, b3, b4⟩ := y3.two (.inl rfl)
    refine wp_ev b2 ?_
    show wp (PM.call (Fd C Nm.prog _ [b, r.getD m 0]) _ _) _ _ _
    rw [Fd_nest_occ G.hctx, hr]
    have yd : ∀ k, y.Le k NoW y.dec.dec := fun k => y.le_dec.trans y.dec.le_dec (Nat.le_refl _)
    refine wp_call ((y.dec.dec.nOcc ((hN.le (y1 _) (Nat.le_refl _) fun _ z => z.elim).le (yd y.top) (Nat.le_refl _) fun _ z => z.elim) ((yd 0).den b4) h1 h2).imp (fun w s3 ⟨hw, u, u1, u2⟩ => ?_) fun _ _ _ q => wp_throw q)
    refine wp_ite (fun w0 => ?_) fun _ => wp_throw (G.hE _ _)
    have yu : ∀ k, y.Le k NoW u := fun k => (yd k).trans (u1 k) (Nat.le_refl _)
    have oc : E.nestOcc names np hi = false := by
      cases e : E.nestOcc names np hi with
      | false => rfl
      | true => rw [e, w0] at hw; exact absurd hw (by decide)
    obtain ⟨a', _, c1, -, -, -, c3, -⟩ := ((yu 0).den y3).two (.inl rfl)
    refine wp_ev c1 (wp_pure ⟨u, a', F, rfl, fun k => (y1 k).trans (yu k) (Nat.le_refl _), u2.trans y2, c3, fun hF => y4 fun c hc => ?_⟩)
    rw [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact hF c hc
    · exact oc

set_option maxHeartbeats 1000000 in
/-- **No later field and not the result reads a field that is not ordinary.** -/
theorem Kx.usedRun (x : Kx V G g0 s) {c nd kp o cu fv fu cr ct lp : W} {r : List W} {kinds : List NestFieldKind} {nds : List Expr} {hi : Nat} {cur : Expr} (hk : x.KsA kp kinds) (hl : kinds.length = nds.length) (hd : x.D c (closeTelescope nds hi cur))
    {Q : SR → St σ → Prop} (hQ : ∀ t s' (y : Kx V G g0 s'), (∀ k Z, x.Le k Z y) → y.top = x.top → (∀ i, i < nds.length → kinds.getD i .ordinary ≠ .ordinary → structUsedLater (closeTelescope nds hi cur) 0 i = false) →
      Q (SR.norm (t :: c :: nw nds.length :: nd :: kp :: o :: cu :: fv :: fu :: cr :: ct :: lp :: nw nds.length :: r)) s') :
    wp (PM.while (fun x1 _ => some (if x1.getD 2 0 < x1.getD 12 0 then 1 else 0)) (fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 0 0 <<< (4 : Nat) + 4)) fun v => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 4 0 + x.getD 2 0 <<< (2 : Nat))) fun v_4 =>
      (if v_4 = 0 then PM.pure (SR.norm (x.set 0 v)) else PM.ev (fun s => ld32 C s.mem ((x.set 0 v).getD 0 0 <<< (2 : Nat))) fun y => if y &&& 1 = 0 then PM.pure (SR.norm (x.set 0 v)) else PM.throw (nm [69, 114, 114]) 18).seqS fun x =>
      PM.pure (SR.norm (x.set 2 (x.getD 2 0 + 1)))) (c :: c :: 0 :: nd :: kp :: o :: cu :: fv :: fu :: cr :: ct :: lp :: nw nds.length :: r)) Q X s := by
  have hkb := hk.1.2.2
  have hkl := hk.1.2.1
  have hxh := x.th
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  refine wp_count (a := 2) (b := 12) (n := nds.length) (by omega) (fun i vs s5 => i ≤ nds.length ∧ ∃ (y : Kx V G g0 s5) (t : W), vs = t :: c :: nw i :: nd :: kp :: o :: cu :: fv :: fu :: cr :: ct :: lp :: nw nds.length :: r ∧ s5.mem = s.mem ∧ (∀ k Z, x.Le k Z y) ∧ y.top = x.top ∧
      y.D t (closeB .forallE hi (nds.drop i) i cur) ∧ ∀ j, j < i → kinds.getD j .ordinary ≠ .ordinary → (closeB .forallE hi (nds.drop (j + 1)) (j + 1) cur).hasLooseBVarB 0 = false)
    (fun i vs s2 ⟨h1, _, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, x, c, rfl, rfl, fun _ _ => .refl _, rfl, by rw [close_range] at hd; exact hd, fun _ q => absurd q (Nat.not_lt_zero _)⟩
  · rintro i vs s5 hi' ⟨-, y, t, rfl, m5, y1, y2, y3, y4⟩
    rw [List.drop_eq_getElem_cons hi', closeB] at y3
    obtain ⟨_, b, -, b2, -, -, -, b4⟩ := y3.two (.inr (.inr rfl))
    obtain ⟨k1, k2⟩ := hk.2 i (by omega)
    refine wp_ev b2 (wp_ev (by show ld32 C s5.mem (ad4 kp i) = _; rw [m5]; exact k1) ?_)
    have fin : (kinds.getD i .ordinary ≠ .ordinary → (closeB .forallE hi (nds.drop (i + 1)) (i + 1) cur).hasLooseBVarB 0 = false) → loopQ (fun vs s5 => i + 1 ≤ nds.length ∧ ∃ (y : Kx V G g0 s5) (t : W), vs = t :: c :: nw (i + 1) :: nd :: kp :: o :: cu :: fv :: fu :: cr :: ct :: lp :: nw nds.length :: r ∧ s5.mem = s.mem ∧ (∀ k Z, x.Le k Z y) ∧ y.top = x.top ∧
        y.D t (closeB .forallE hi (nds.drop (i + 1)) (i + 1) cur) ∧ ∀ j, j < i + 1 → kinds.getD j .ordinary ≠ .ordinary → (closeB .forallE hi (nds.drop (j + 1)) (j + 1) cur).hasLooseBVarB 0 = false) Q (SR.norm (b :: c :: (nw i + 1) :: nd :: kp :: o :: cu :: fv :: fu :: cr :: ct :: lp :: nw nds.length :: r)) s5.dec := fun h => by
      refine ⟨hi', y.dec, b, by rw [e1], m5, fun k Z => (y1 k Z).trans y.le_dec (Nat.le_refl _), y2, (y.le_dec (k := 0) (Z := NoW)).den b4, fun j hj => ?_⟩
      by_cases q : j = i
      · subst q; exact h
      · exact y4 j (by omega)
    have gk : kinds.getD i .ordinary = kinds[i]'(by omega) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    refine wp_seqS (wp_ite (fun q => wp_pure (wp_pure (fin fun h => absurd (by rw [gk]; exact kdW_zero.1 q) h))) fun _ => ?_)
    obtain ⟨w, w1, w2⟩ := y.nm1 b4
    exact wp_ev w1 (wp_ite (fun q => wp_pure (wp_pure (fin fun _ => w2 q))) fun _ => wp_throw (G.hE _ _))
  rintro vs s5 ⟨-, y, t, rfl, -, y1, y2, -, y4⟩
  exact hQ t _ y y1 y2 fun i hi' h => by rw [used_close hi']; exact y4 i hi' h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- **The parameters read back**, in an array above the top of `x`. -/
theorem Kx.dsRun {x : Kx V G g0 s0} {z : Kx V G g0 s} (xz : x.Le x.top NoW z) {names : List Name} {np : Nat} {f : Nat → Option Expr} {pp d ar : W} {pn : Nat} {ds : List Expr} (hM : x.Him np names.length pp pn f) (hd : x.Ts d ds) (hb : z.Buf ar (ds.length + 1)) (hm : x.top ≤ ar.toNat)
    {n c j nd kp o cu fv fu cr ct lp nf dd i dn ph mp ou ro ff hi us : W} {r : List W}
    {Q : SR → St σ → Prop} (hQ : ∀ s' (y : Kx V G g0 s'), x.Le x.top NoW y → z.top ≤ y.top → y.Ts ar (ds.map (·.replaceFVars f)) →
      Q (SR.norm (nw ds.length :: n :: c :: j :: nd :: kp :: o :: cu :: fv :: fu :: cr :: ct :: lp :: nf :: dd :: i :: dn :: ar :: ph :: mp :: ou :: ro :: ff :: pp :: nw pn :: hi :: us :: d :: nw ds.length :: r)) s') :
    wp (PM.while (fun x1 _ => some (if x1.getD 0 0 < x1.getD 28 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 27 0 + x.getD 0 0 <<< (2 : Nat))) fun y =>
      (Fd C Nm.prog (nm [110, 101, 115, 116, 95, 105, 109, 103]) [y, x.getD 23 0, x.getD 24 0]).call (fun w => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 17 0 + x.getD 0 0 <<< (2 : Nat)) w) (PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1))))) PM.throw)
      (0 :: n :: c :: j :: nd :: kp :: o :: cu :: fv :: fu :: cr :: ct :: lp :: nf :: dd :: i :: dn :: ar :: ph :: mp :: ou :: ro :: ff :: pp :: nw pn :: hi :: us :: d :: nw ds.length :: r)) Q X s := by
  have hb3 := hb.2.2
  have hb2 := hb.2.1
  have hzh := z.th
  have x8 := x.t8
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  refine wp_count (a := 0) (b := 28) (n := ds.length) (by omega) (fun k vs s5 => k ≤ ds.length ∧ ∃ y : Kx V G g0 s5, vs = nw k :: n :: c :: j :: nd :: kp :: o :: cu :: fv :: fu :: cr :: ct :: lp :: nf :: dd :: i :: dn :: ar :: ph :: mp :: ou :: ro :: ff :: pp :: nw pn :: hi :: us :: d :: nw ds.length :: r ∧
      x.Le x.top NoW y ∧ z.top ≤ y.top ∧ y.Fil ar (ds.length + 1) (fun j => j < k) (fun j => (ds.getD j (.sort .zero)).replaceFVars f))
    (fun i vs s2 ⟨h1, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, z, rfl, xz, Nat.le_refl _, .start hb fun j _ => Nat.not_lt_zero j⟩
  · rintro k vs s5 hk ⟨-, y, rfl, y1, y2, y3⟩
    obtain ⟨v, v1, v2⟩ := (y1.ts hd (Nat.le_refl _)).ld hk
    refine wp_ev v1 ?_
    show wp (PM.call (Fd C Nm.prog _ [v, pp, nw pn]) _ _) _ _ _
    rw [Fd_nest_img G.hctx]
    have yd : y.Le y.top NoW y.dec.dec := y.le_dec.trans y.dec.le_dec (Nat.le_refl _)
    refine wp_call ((y.dec.dec.himg (yd.den v2) ((y1.trans yd y1.top).him (fun _ q => q.elim) hM (Nat.le_refl _))).imp (fun w s6 ⟨u, u1, u2⟩ => ?_) fun _ _ _ q => wp_throw q)
    have yu : y.Le y.top NoW u := yd.trans u1 (Nat.le_refl _)
    have g : ds[k] = ds.getD k (.sort .zero) := getDE hk
    obtain ⟨m1, k1, -, a, k3, k4, k5⟩ := (y3.move yu (Nat.le_refl _)).put (j := k) (by omega) (show u.D w ((ds.getD k (.sort .zero)).replaceFVars f) by rw [← g]; exact u2) (Z := NoW)
    refine wp_upd k1 (wp_pure ⟨hk, a, by show (nw k + 1) :: _ = _; rw [e1], (y1.trans yu y1.top).trans (k3.mono (by omega) fun _ q => q) (Nat.le_refl _), by have := yu.top; omega, k5.re fun j _ hj => ⟨?_, rfl⟩⟩)
    show j < k ∨ j = k
    omega
  rintro vs s5 ⟨-, y, rfl, y1, y2, y3⟩
  exact hQ _ y y1 y2 (y3.ts (by rw [List.length_map]; omega) (fun j hj => by rwa [List.length_map] at hj) fun j hj => by
    rw [List.length_map] at hj
    rw [List.getElem_map, getDE (d := .sort .zero) hj])

/-! ### The fields -/

/-- **The fields walked**, for every model of the state left. -/
def FldK (env : Env) (M : Name → List Nat → V) (q : QCtx) (T : Nat → Expr) (ctx : NestCtx) (f : Nat) (prog : List NestHole) (hi : Nat) (vs : List Expr) (st : NestState) (ks : List NestFieldKind) (nds : List Expr) (st' : NestState) : Prop :=
  ∀ env' ps, Stg q T env env' ps → EnvX env env' → StoredFacts env' → FldR (nestPos (semOps V env M ctx.sort) env' ctx f) prog hi vs 0 st ks nds st'

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **The loop over the fields.** -/
theorem Kx.fieldsRun {x0 : Kx V G g0 s0} {x : Kx V G g0 s} (x0x : x0.Le x0.top NoW x) {ctx : NestCtx} {q : QCtx} {T : Nat → Expr} {f : Nat} (P : PosK V G g0 (C := C) (X := X) ctx q T f) {H : Nat → Prop} {st : NestState} {l : List NestKey} {t hi : Nat} {prog : List NestHole} {pp nd kp cu fv cr ct lp nf dd i dn ds' ph mp ou ro ff : W} {vs : List Expr} {r : List W}
    (hW : x0.Wx ctx q T) (hK : x.Wks H st l t) (hH : ∀ a, H a → a < x.top) (hF : x0.Frm ctx pp prog t) (hv : x0.Ts fv vs) (hvb : ∀ v ∈ vs, ∃ i T, v = .fvar i T ∧ T.looseBVarsBounded 0 = true) (hbk : x.Buf kp (vs.length + 1)) (hbn : x.Buf nd (vs.length + 1))
    (hkn : kp.toNat + 4 * (vs.length + 1) ≤ nd.toNat) (hfk : kp.toNat = x0.top) (hHk : ∀ a, kp.toNat ≤ a → a < x.top → H a) (hhi : hi + vs.length ≤ 2 ^ 30) (hhx : vs.length < 2 ^ 32)
    {Q : SR → St σ → Prop} (hQ : ∀ s' (y : Kx V G g0 s') ks nds st', x0.Le x0.top (WkZ t) y → y.Wks H st' l t → y.KsA kp ks → ks.length = vs.length → y.Ts nd nds → nds.length = vs.length → (∀ m, y.P m → x.P m ∧ FldK G.env m.M q T ctx f prog hi vs st ks nds st') →
      Q (SR.norm (nw vs.length :: nd :: kp :: nw vs.length :: cu :: fv :: nw f :: cr :: ct :: lp :: nf :: dd :: i :: dn :: ds' :: ph :: mp :: ou :: ro :: ff :: pp :: nw prog.length :: nw hi :: r)) s') :
    wp (PM.while (fun x1 _ => some (if x1.getD 0 0 < x1.getD 3 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 5 0 + x.getD 0 0 <<< (2 : Nat))) fun y => PM.ev (fun s => ld32 C s.mem (y <<< (4 : Nat) + 4)) fun y =>
      (Fd C Nm.prog (nm [110, 101, 115, 116, 95, 112, 111, 115]) [x.getD 6 0, x.getD 20 0, x.getD 21 0, x.getD 22 0 + x.getD 0 0, 0, y]).call (fun w => PM.ev (fun x => ld64 C x.mem 68719478576) fun v =>
        PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 2 0 + x.getD 0 0 <<< (2 : Nat)) v) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 1 0 + x.getD 0 0 <<< (2 : Nat)) w) (PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1)))))) PM.throw)
      (0 :: nd :: kp :: nw vs.length :: cu :: fv :: nw f :: cr :: ct :: lp :: nf :: dd :: i :: dn :: ds' :: ph :: mp :: ou :: ro :: ff :: pp :: nw prog.length :: nw hi :: r)) Q X s := by
  have hxh := x.th
  have x8 := x0.t8
  obtain ⟨bk1, bk2, bk3⟩ := hbk
  obtain ⟨bn1, bn2, bn3⟩ := hbn
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  have hKt : x0.top ≤ x.top := by omega
  have xt : x0.Le x0.top (WkZ t) x := x0x.mono (Nat.le_refl _) fun _ q => q.elim
  refine wp_count (a := 0) (b := 3) (n := vs.length) hhx (fun j ws s5 => j ≤ vs.length ∧ ∃ (y : Kx V G g0 s5) (ks : List NestFieldKind) (nds : List Expr) (st' : NestState),
      ws = nw j :: nd :: kp :: nw vs.length :: cu :: fv :: nw f :: cr :: ct :: lp :: nf :: dd :: i :: dn :: ds' :: ph :: mp :: ou :: ro :: ff :: pp :: nw prog.length :: nw hi :: r ∧ x0.Le x0.top (WkZ t) y ∧ x.top ≤ y.top ∧ y.Wks H st' l t ∧
      y.KsA kp ks ∧ ks.length = j ∧ y.Fil nd (vs.length + 1) (fun i => i < j) (fun i => nds.getD i (.sort .zero)) ∧ nds.length = j ∧ ∀ m, y.P m → x.P m ∧ FldK G.env m.M q T ctx f prog hi (vs.take j) st ks nds st')
    (fun i vs s2 ⟨h1, _, _, _, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0)
    ⟨Nat.zero_le _, x, [], [], st, rfl, xt, Nat.le_refl _, hK, ⟨⟨bk1, bk2, by show kp.toNat + 4 * 0 ≤ _; omega⟩, fun _ q => absurd q (Nat.not_lt_zero _)⟩, rfl, .start ⟨bn1, bn2, bn3⟩ fun j _ => Nat.not_lt_zero j, rfl, fun m hm => ⟨hm, fun _ _ _ _ _ => ⟨rfl, rfl, rfl⟩⟩⟩
  · rintro j ws s5 hj ⟨-, y, ks, nds, st1, rfl, y1, hty, y4, y5, y6, y7, y8, y10⟩
    have hyh := y.th
    obtain ⟨w, w1, w2⟩ := (y1.ts hv (Nat.le_refl _)).ld hj
    obtain ⟨fi, U, hU, hUb⟩ := hvb _ (List.getElem_mem hj)
    rw [hU] at w2
    obtain ⟨b, b1, -, b2⟩ := w2.fv
    refine wp_ev w1 (wp_ev b1 ?_)
    show wp (PM.call (Fd C Nm.prog _ [nw f, pp, nw prog.length, nw hi + nw j, nw 0, b]) _ _) _ _ _
    rw [nwA, Fd_nest_pos G.hctx]
    have yd : y.Le y.top NoW y.dec.dec := y.le_dec.trans y.dec.le_dec (Nat.le_refl _)
    have ydt : y.Le y.top (WkZ t) y.dec.dec := yd.mono (Nat.le_refl _) fun _ q => q.elim
    have y1d : x0.Le x0.top (WkZ t) y.dec.dec := y1.trans ydt y1.top
    refine wp_call ((P y.dec.dec (hW.move y1d (Nat.le_refl _)) (y4.no yd (Nat.le_refl _)) (fun a ha => Nat.lt_of_lt_of_le (hH a ha) hty) (hF.le y1d (Nat.le_refl _)) (yd.den b2) hUb (Nat.zero_le _) (by omega)).imp
      (fun w s6 ⟨u, k, nd1, st2, u1, u2, u3, _, u5, u6, u7⟩ => ?_) fun _ _ _ q => wp_throw q)
    have yu : y.Le y.top (WkZ t) u := ydt.trans u1 (Nat.le_refl _)
    have hut := yu.top
    have huh := u.th
    refine wp_ev ((ld64_dom (G.hA _ (by decide) (by decide) (by decide))).trans (congrArg some u5)) ?_
    have c5 : u.KsA kp ks := (yu.frd (H := fun _ => False) (Nat.le_refl _)).ksA yu y5 fun _ _ _ q => q
    have c7 := y7.move yu (Nat.le_refl _)
    -- the kind
    obtain ⟨m1, k1, k2, a, k3, k4, k5⟩ := c5.snoc (n := vs.length + 1) ⟨bk1, bk2, by omega⟩ (by omega) (k := k) u6 (Z := NoW)
    rw [y6] at k1 k2
    refine wp_upd k1 ?_
    have da : ∀ i, i < vs.length + 1 → (ad4 nd i).toNat = nd.toNat + 4 * i := fun i hi => ad4_toNat (by omega)
    have dk : (ad4 kp j).toNat = kp.toNat + 4 * j := ad4_toNat (by omega)
    have c7' : a.Fil nd (vs.length + 1) (fun i => i < j) (fun i => (nds ++ [nd1]).getD i (.sort .zero)) := (c7.keep k3 fun i hi => k2 _ (by have := da i hi; omega) fun q => by have := congrArg BitVec.toNat q; have := da i hi; omega).re fun i _ hi => ⟨hi, by
      show (nds ++ [nd1]).getD i _ = nds.getD i _
      rw [getD_snoc, ite_eq_left (by omega)]⟩
    -- the normal form
    obtain ⟨m2, k6, k7, a2, k8, k9, k10⟩ := c7'.put (j := j) (by omega) (show a.D w ((nds ++ [nd1]).getD j (.sort .zero)) by rw [getD_snoc, y8, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]; exact k3.den u3) (Z := NoW)
    refine wp_upd k6 (wp_pure ?_)
    have da2 : a.Frd (fun q => nd.toNat ≤ q) (⟨m2, s6.clock, s6.ffi⟩ : St σ) := fun q q1 q2 q3 q4 => k7 q q1 fun e => q4 (by rw [e, da j (by omega)]; omega)
    have ua2 : u.Le x0.top NoW a2 := (k3.mono (by omega) fun _ q => q).trans (k8.mono (by omega) fun _ q => q) (Nat.le_refl _)
    have uF : u.Frd H (⟨m2, s6.clock, s6.ffi⟩ : St σ) := fun q q1 q2 q3 q4 => by
      have hq : ¬ (kp.toNat ≤ q.toNat ∧ q.toNat < x.top) := fun h => q4 (hHk _ h.1 h.2)
      have hjj := da j (by omega)
      exact (k7 q q1 fun e => by rw [e] at hq; omega).trans (k2 q q1 fun e => by rw [e] at hq; omega)
    have hv1 : (vs.take (j + 1)) = vs.take j ++ [vs[j]] := List.take_succ_eq_append_getElem hj
    refine ⟨hj, a2, ks ++ [k], nds ++ [nd1], st2, by show (nw j + 1) :: _ = _; rw [e1], (y1.trans yu y1.top).trans (ua2.mono (Nat.le_refl _) fun _ q => q.elim) (Nat.le_refl _), by omega, u2.moveA ua2 uF, da2.ksA k8 k5 fun q q1 q2 q3 => ?_,
      by rw [List.length_append, y6]; rfl, k10.re fun i _ hi => ⟨?_, rfl⟩, by rw [List.length_append, y8]; rfl, fun m hm => ?_⟩
    · rw [List.length_append, List.length_singleton] at q2; omega
    · show i < j ∨ i = j
      omega
    · obtain ⟨n1, n2⟩ := u7 m (ua2.p m hm)
      obtain ⟨n3, n4⟩ := y10 m n1
      refine ⟨n3, fun env' ps h1 h2 h3 => ?_⟩
      rw [hv1]
      refine (n4 env' ps h1 h2 h3).snoc ?_
      rw [hU, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj), Nat.zero_add]
      exact n2 env' ps h1 h2 h3
  rintro ws s5 ⟨-, y, ks, nds, st1, rfl, y1, hty, y4, y5, y6, y7, y8, y10⟩
  refine hQ _ y ks nds st1 y1 y4 y5 y6 (y7.ts (by omega) (fun j hj => by omega) fun j hj => getDE hj) y8 fun m hm => ?_
  have := y10 m hm
  rwa [List.take_length] at this
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.keyMap
#print axioms ConPanqueque.Lift.Front.Kx.argsOcc
#print axioms ConPanqueque.Lift.Front.Kx.usedRun
#print axioms ConPanqueque.Lift.Front.Kx.dsRun
#print axioms ConPanqueque.Lift.Front.Kx.fieldsRun
