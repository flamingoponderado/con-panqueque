import ConPanqueque.Lift.Trial.BkGc

/-!
# Trial: the container case of the walk

`Kx.contKey`: `nest_cont_key`, con-leche's `nestContKey`.  `Kx.cont`: `nest_cont`, con-leche's `nestCont`.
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

/-- An instantiation met, run on the reference. -/
def CkR (env : Env) (M : Name → List Nat → V) (q : QCtx) (T : Nat → Expr) (ctx : NestCtx) (f : Nat) (prog : List NestHole) (kb : Nat) (n : Name) (us : List Level) (ds : List Expr) (npc : Nat) (cty : Expr) (st st' : NestState) : Prop :=
  ∀ env' ps, Stg q T env env' ps → EnvX env env' → StoredFacts env' → nestContKey ctx (semOps V env M ctx.sort) env' (nestPos (semOps V env M ctx.sort) env' ctx f) prog kb n us ds npc cty st = .ok (.nested (kb != 0), st')

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **`nest_cont_key`**. -/
theorem Kx.contKey (x : Kx V G g0 s) (Y : Gy G) {ctx : NestCtx} {q : QCtx} {T : Nat → Expr} {f : Nat} (P : PosK V G g0 (C := C) (X := X) ctx q T f) (hf : FndX G.env ctx.find?) {H : Nat → Prop} {st : NestState} {l : List NestKey} {t : Nat} {prog : List NestHole} {us : List Level}
    {ds : List Expr} {pp c uw dw ty : W} {n : Name} {cty : Expr} {npc kb : Nat} (hW : x.Wx ctx q T) (hK : x.Wks H st l t) (hH : ∀ a, H a → a < x.top) (hF : x.Frm ctx pp prog t) (hc : x.Nm c n) {cv : ConstantVal} {caps : IndCaps} (hI : G.env.find? n = some (.indInfo cv caps))
    (hu : x.Lz uw us) (hd : x.Ts dw ds) (hdc : ∀ a ∈ ds, a.looseBVarsBounded 0 = true) (hdf : ∀ a ∈ ds, a.fvarRange ≤ ctx.hiAt prog.length) (hl : ds.length < 2 ^ 30) (hnp : npc < 2 ^ 32) (hty : x.D ty cty) (hkb : kb < 2 ^ 32) :
    wp (Nm.l_nest_cont_key C (nw f) pp (nw prog.length) (nw kb) c uw dw (nw ds.length) (nw npc) ty) (fun w s' => w = kdW (.nested (kb != 0)) ∧ ∃ (y : Kx V G g0 s') (st' : NestState), x.Le x.top (WkZ t) y ∧ y.Wks H st' l t ∧
      ∀ m, y.P m → x.P m ∧ CkR G.env m.M q T ctx f prog kb n us ds npc cty st st') X s := by
  dsimp only [Nm.l_nest_cont_key, Nm.s_nest_cont_key]
  refine wp_retS ?_
  rw [Fd_ix_list_node G.hctx]
  have wd := hW.move (t := 0) (x.le_dec (k := x.top)).no (Nat.le_refl _)
  refine x.call (x.dec.lnode wd.z0 ((x.le_dec (k := x.top) (Z := NoW)).ts hd (Nat.le_refl _)) (by omega)) fun dn s1 a xa a1 => ?_
  have a1 : a.D dn (lsE ds) := a1
  have aK := hK.no xa (Nat.le_refl _)
  refine wp_ev ((ld64_dom (G.hA _ (by decide) (by decide) (by decide))).trans (congrArg some aK.ac)) (wp_popS ?_)
  have ad : a.Le a.top NoW a.dec := a.le_dec
  have xad : x.Le x.top NoW a.dec := xa.trans ad xa.top
  have aKd := aK.no ad (Nat.le_refl _)
  have hal := aK.al
  refine a.callR (a.dec.keyIn (b := 293165072384) aKd.ak (by omega) (by decide) (xad.nm hc) (xad.lz hu) (ad.den a1)) fun w s2 b b1 b1t _ hw => ?_
  subst hw
  have ab : a.Le a.top NoW b := b1 _ _
  have xb : x.Le x.top NoW b := xa.trans ab xa.top
  have bK := aK.no ab (Nat.le_refl _)
  refine wp_ite (fun w0 => wp_popS ?_) fun _ => wp_throw (G.hE _ _)
  have hact : (⟨n, us, ds⟩ : NestKey) ∉ st.active := fun h => of_decide_eq_false (obw0.1 w0) ((hK.am _).1 h)
  -- the closed instantiation
  rw [Fd_nest_ds_closed G.hctx]
  have bd : b.Le b.top NoW b.dec := b.le_dec
  have xbd := xb.trans bd xb.top
  refine wp_call ((b.dec.dsClosed (hW.move (t := 0) xbd.no (Nat.le_refl _)).nn (xbd.ts hd (Nat.le_refl _)) (by omega)).imp (fun w s3 ⟨e, d, d1, d2⟩ => ?_) fun _ _ _ q => wp_throw q)
  subst e
  have bd' : b.Le b.top NoW d := bd.trans d1 (Nat.le_refl _)
  have xd : x.Le x.top NoW d := xb.trans bd' xb.top
  have dK := bK.no bd' (Nat.le_refl _)
  have dn' : d.D dn (lsE ds) := bd'.den (ab.den a1)
  have hcl : ds.all (fun x => decide (x.fvarB ≤ ctx.hiAt 0)) = ds.all fun t => decide (t.fvarRange ≤ ctx.nP + ctx.names.length) := by
    congr 1; funext e; rw [Expr.fvarB_eq]; rfl
  obtain ⟨cl, hcl'⟩ : ∃ cl, cl = ds.all fun t => decide (t.fvarRange ≤ ctx.nP + ctx.names.length) := ⟨_, rfl⟩
  rw [← hcl'] at hcl ⊢
  refine wp_popS (wp_seqS ?_)
  refine wp.imp (Q := fun r s4 => (∃ y : Kx V G g0 s4, x.Le x.top NoW y ∧ y.Wks H st l t) ∧ ((r = SR.norm [obw cl, obw (decide ((⟨n, us, ds⟩ : NestKey) ∈ l)), dn, nw f, pp, nw prog.length, nw kb, c, uw, dw, nw ds.length, nw npc, ty] ∧ (cl = true → (⟨n, us, ds⟩ : NestKey) ∉ st.keys.toList) ∧ ∃ y : Kx V G g0 s4, x.Le x.top NoW y ∧ y.Wks H st l t ∧ y.D dn (lsE ds)) ∨
    (r = SR.retv (kdW (.nested (kb != 0))) ∧ cl = true ∧ (⟨n, us, ds⟩ : NestKey) ∈ st.keys.toList))) ?_ (fun r s4 h => ?_) fun _ _ _ q => q
  · refine wp_ite (fun e => wp_pure ⟨⟨d, xd, dK⟩, .inl ⟨rfl, fun h => ?_, d, xd, dK, dn'⟩⟩) fun e => ?_
    · rw [obw0.1 e] at h; cases h
    · have e : cl = true := by cases cl with
        | true => rfl
        | false => exact absurd rfl e
      refine wp_ev ((ld64_dom (G.hA _ (by decide) (by decide) (by decide))).trans (congrArg some dK.kc)) ?_
      have dd : d.Le d.top NoW d.dec := d.le_dec
      have xdd := xd.trans dd xd.top
      have dKd := dK.no dd (Nat.le_refl _)
      have hkl := dK.kl
      have hq := d.dec.keyIn (X := X) (b := 293131517952) (l := st.keys.toList) dKd.ky (by rw [Array.length_toList]; omega) (by decide) (xdd.nm hc) (xdd.lz hu) (dd.den dn')
      rw [Array.length_toList] at hq
      refine d.callR hq fun w s5 u u1 u1t _ hw => ?_
      subst hw
      have xu := xd.trans (u1 d.top NoW) xd.top
      have uK := dK.no (u1 d.top NoW) (Nat.le_refl _)
      refine wp_ite (fun w1 => wp_pure ⟨⟨u, xu, uK⟩, .inl ⟨rfl, fun _ => of_decide_eq_false (obw0.1 w1), u, xu, uK, (u1 d.top NoW).den dn'⟩⟩) fun w1 => ?_
      refine wp_pure ⟨⟨u, xu, uK⟩, .inr ⟨by rw [← kdW_nest hkb], e, Classical.byContradiction fun h => w1 (obw0.2 (decide_eq_false h))⟩⟩
  obtain ⟨⟨y0, y01, y02⟩, ⟨rfl, k1, y, y1, y2, y3⟩ | ⟨rfl, e, k1⟩⟩ := h
  · show wp (PM.call (Fd C Nm.prog _ [nw f, pp, nw prog.length, nw kb, c, uw, dw, nw ds.length, nw npc, ty, dn, obw cl]) _ _) _ _ _
    rw [Fd_nest_cont_new G.hctx]
    have yd : y.Le y.top NoW y.dec := y.le_dec
    have x2 := y1.trans yd y1.top
    refine wp_call ((y.dec.contNew Y P hf (hW.move (t := 0) x2.no (Nat.le_refl _)) (y2.no yd (Nat.le_refl _)) (fun a ha => Nat.lt_of_lt_of_le (hH a ha) x2.top) (hF.no x2 (Nat.le_refl _)) (x2.nm hc) hI (x2.lz hu) (x2.ts hd (Nat.le_refl _)) hdc hdf hl hnp (x2.den hty) (yd.den y3) hkb hcl).imp (fun w s6 ⟨w1, z, st', z1, z2, z3⟩ => ?_) fun _ _ _ q => wp_throw q)
    refine wp_pure ⟨w1, z, st', x2.no.trans z1 x2.top, z2, fun m hm => ⟨x2.p m (z3 m hm).1, fun env' ps h1 h2 h3 => ?_⟩⟩
    rw [contKey_new hact fun h => k1 (hcl.symm.trans h)]
    exact (z3 m hm).2 env' ps h1 h2 h3
  · exact ⟨rfl, y0, st, y01.no, y02, fun m hm => ⟨y01.p m hm, fun env' ps h1 h2 h3 => contKey_hit hact (hcl.trans e) k1⟩⟩

/-- **`xo_bvb`**. -/
theorem Kx.bvb (x : Kx V G g0 s) {a : W} {t : Expr} (hd : x.D a t) : wp (Nm.l_xo_bvb C a) (fun r s' => ∃ y : Kx V G g0 s', x.Le x.top NoW y ∧ (r = 0 → t.looseBVarsBounded 0 = true)) X s := by
  dsimp only [Nm.l_xo_bvb, Nm.s_xo_bvb]
  refine wp_retS (wp_call ((x.dec.loose ((x.le_dec (k := x.top) (Z := NoW)).den hd)).imp (fun r s1 ⟨y, y1, _, y3⟩ => wp_pure ⟨y, x.le_dec.trans (y1 _) (Nat.le_refl _), y3⟩) fun _ _ _ q => wp_throw q))

/-- **`xo_abs1`**. -/
theorem Kx.abs1 (x : Kx V G g0 s) {N c : W} {t : Expr} {d : Nat} (hd' : d < 2 ^ 30) (hd : x.D N t) : wp (Nm.l_xo_abs1 C N (nw d) c) (x.Ret NoW (IsN (t.abstract1 d c.toNat))) X s := by
  dsimp only [Nm.l_xo_abs1, Nm.s_xo_abs1]
  rw [Fd_xo_absr G.hctx]
  refine wp_retS (x.call (x.dec.absr (d := d) (k := 1) (by omega) ((x.le_dec (k := x.top) (Z := NoW)).den hd)) fun w s1 y y1 y2 => wp_pure ⟨y, y1, ?_⟩)
  have y2 : y.D w (t.abstractRange d 1 c.toNat) := y2
  rw [range_one] at y2; exact y2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **The index arguments mention no hole.** -/
theorem Kx.idxRun (x : Kx V G g0 s) {names : List Name} {np : Nat} (h : x.Nn names np) {p : W} {ts : List Expr} (hp : x.Ts p ts) (hl : ts.length < 2 ^ 32) {hi : Nat} (h1 : np ≤ hi) (h2 : hi < 2 ^ 32) {q : Nat} (hq : q ≤ ts.length)
    {k0 ff pp pn kb c us e : W} {r : List W} {Q : SR → St σ → Prop}
    (hQ : ∀ s' (y : Kx V G g0 s'), x.Le x.top NoW y → (∀ a ∈ ts.drop q, a.nestOcc names np hi = false) → Q (SR.norm (nw ts.length :: p :: nw hi :: nw q :: k0 :: ff :: pp :: pn :: kb :: c :: us :: e :: nw ts.length :: r)) s') :
    wp (PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 12 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 1 0 + x.getD 0 0 <<< (2 : Nat))) fun y => (Fd C Nm.prog (nm [110, 101, 115, 116, 95, 111, 99, 99]) [y, x.getD 2 0]).call (fun w => if w = 0 then PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1))) else PM.throw (nm [69, 114, 114]) 18) PM.throw)
      (nw q :: p :: nw hi :: nw q :: k0 :: ff :: pp :: pn :: kb :: c :: us :: e :: nw ts.length :: r)) Q X s := by
  refine wp_count (a := 0) (b := 12) (n := ts.length) hl (fun i vs s5 => i ≤ ts.length ∧ q ≤ i ∧ ∃ y : Kx V G g0 s5, vs = nw i :: p :: nw hi :: nw q :: k0 :: ff :: pp :: pn :: kb :: c :: us :: e :: nw ts.length :: r ∧ x.Le x.top NoW y ∧ ∀ j a, q ≤ j → j < i → ts[j]? = some a → a.nestOcc names np hi = false)
    (fun i vs s2 ⟨h1, _, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := q) ⟨hq, Nat.le_refl _, x, rfl, .refl _, fun j a a1 a2 => by omega⟩
  · rintro i vs s5 hi' ⟨-, qi, y, rfl, y1, y2⟩
    obtain ⟨v, v1, v2⟩ := (y1.ts hp (Nat.le_refl _)).ld hi'
    refine wp_ev v1 ?_
    show wp (PM.call (Fd C Nm.prog _ [v, nw hi]) _ _) _ _ _
    rw [Fd_nest_occ G.hctx]
    have yd : y.Le y.top NoW y.dec.dec := y.le_dec.trans y.dec.le_dec (Nat.le_refl _)
    have x2 := y1.trans yd y1.top
    refine wp_call ((y.dec.dec.nOcc (h.le x2 (Nat.le_refl _) fun _ q => q.elim) (yd.den v2) h1 h2).imp (fun w s6 ⟨w1, z, z1, _⟩ => ?_) fun _ _ _ q => wp_throw q)
    refine wp_ite (fun w0 => wp_pure ⟨hi', by omega, z, by show (nw i + 1) :: _ = _; rw [nw_add1], x2.trans (z1 _) x2.top, fun j a a1 a2 a3 => ?_⟩) fun _ => wp_throw (G.hE _ _)
    by_cases e : j < i
    · exact y2 j a a1 e a3
    · obtain rfl : j = i := by omega
      rw [List.getElem?_eq_getElem hi'] at a3
      obtain rfl := Option.some.inj a3
      exact obw0.1 (w1.symm.trans w0)
  rintro vs s5 ⟨-, -, y, rfl, y1, y2⟩
  refine hQ _ y y1 fun a ha => ?_
  obtain ⟨j, hj, hja⟩ := List.getElem_of_mem ha
  rw [List.length_drop] at hj
  rw [List.getElem_drop] at hja
  exact y2 (q + j) a (by omega) (by omega) (by rw [List.getElem?_eq_getElem (by omega), hja])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **The parameters are closed terms over the holes.** -/
theorem Kx.parRun (x : Kx V G g0 s) {p : W} {ts : List Expr} (hp : x.Ts p ts) {hi : Nat} (h2 : hi < 2 ^ 32) {q : Nat} (hq : q ≤ ts.length) (hq' : q < 2 ^ 32) {r : List W} {Q : SR → St σ → Prop}
    (hQ : ∀ s' (y : Kx V G g0 s'), x.Le x.top NoW y → (∀ a ∈ ts.take q, a.looseBVarsBounded 0 = true ∧ a.fvarRange ≤ hi) → Q (SR.norm (nw q :: p :: nw hi :: nw q :: r)) s') :
    wp (PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 3 0 then 1 else 0)) (fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 1 0 + x.getD 0 0 <<< (2 : Nat))) fun v => PM.popS List.tail ((Fd C Nm.prog (nm [120, 111, 95, 98, 118, 98]) [v]).call (fun w => if w = 0 then PM.popS List.tail (((Fd C Nm.prog (nm [120, 111, 95, 102, 118, 103, 101]) [v, x.getD 2 0]).call (fun w => PM.pure (SR.norm (w :: v :: x))) PM.throw).seqS fun x => if x.getD 0 0 = 0 then PM.pure (SR.norm (x.set 2 (x.getD 2 0 + 1))) else PM.throw (nm [69, 114, 114]) 18) else PM.throw (nm [69, 114, 114]) 18) PM.throw))
      (0 :: p :: nw hi :: nw q :: r)) Q X s := by
  refine wp_count (a := 0) (b := 3) (n := q) hq' (fun i vs s5 => i ≤ q ∧ ∃ y : Kx V G g0 s5, vs = nw i :: p :: nw hi :: nw q :: r ∧ x.Le x.top NoW y ∧ ∀ j a, j < i → ts[j]? = some a → a.looseBVarsBounded 0 = true ∧ a.fvarRange ≤ hi)
    (fun i vs s2 ⟨h1, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, x, rfl, .refl _, fun j a a1 => absurd a1 (Nat.not_lt_zero _)⟩
  · rintro i vs s5 hi' ⟨-, y, rfl, y1, y2⟩
    have hit : i < ts.length := by omega
    obtain ⟨v, v1, v2⟩ := (y1.ts hp (Nat.le_refl _)).ld hit
    refine wp_ev v1 (wp_popS ?_)
    rw [Fd_xo_bvb G.hctx]
    have yd : y.Le y.top NoW y.dec.dec := y.le_dec.trans y.dec.le_dec (Nat.le_refl _)
    refine wp_call (wp.imp (y.dec.dec.bvb (yd.den v2)) (fun w s6 h => ?_) fun _ _ _ q => wp_throw q)
    obtain ⟨z, z1, w1⟩ := h
    refine wp_ite (fun w0 => wp_popS (wp_seqS ?_)) fun _ => wp_throw (G.hE _ _)
    show wp (PM.call (Fd C Nm.prog _ [v, nw hi]) _ _) _ _ _
    rw [Fd_xo_fvge G.hctx]
    have yz : y.Le y.top NoW z.dec := (yd.trans z1 (Nat.le_refl _)).trans z.le_dec (Nat.le_trans yd.top z1.top)
    refine wp_call ((z.dec.fvge (yz.den v2) h2).imp (fun w' s7 ⟨w2, u, u1, _⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
    show wp _ _ _ _
    refine wp_ite (fun w3 => wp_pure ⟨hi', u, by show (nw i + 1) :: _ = _; rw [nw_add1], y1.trans (yz.trans (u1 _) yz.top) y1.top, fun j a a1 a3 => ?_⟩) fun _ => wp_throw (G.hE _ _)
    by_cases e : j < i
    · exact y2 j a e a3
    · obtain rfl : j = i := by omega
      rw [List.getElem?_eq_getElem hit] at a3
      obtain rfl := Option.some.inj a3
      have w3 : w' = 0 := w3
      have := obw0.1 (w2.symm.trans w3)
      exact ⟨w1 w0, of_decide_eq_true (by simpa using this)⟩
  rintro vs s5 ⟨-, y, rfl, y1, y2⟩
  refine hQ _ y y1 fun a ha => ?_
  obtain ⟨j, hj, hja⟩ := List.getElem_of_mem ha
  rw [List.length_take] at hj
  rw [List.getElem_take] at hja
  exact y2 j a (by omega) (by rw [List.getElem?_eq_getElem (by omega), hja])
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.contKey
#print axioms ConPanqueque.Lift.Front.Kx.bvb
#print axioms ConPanqueque.Lift.Front.Kx.abs1
#print axioms ConPanqueque.Lift.Front.Kx.idxRun
#print axioms ConPanqueque.Lift.Front.Kx.parRun
