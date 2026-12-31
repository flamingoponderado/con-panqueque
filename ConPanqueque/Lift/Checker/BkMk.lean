import ConPanqueque.Lift.Checker.BkMj
/-! # Inductive blocks: how the rules of a nested recursor fire -/
namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk
open ConLeche.Model.Rules (frame_closed DefEqSem)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem Fd_ix_dropv (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [105, 120, 95, 100, 114, 111, 112, 95, 118, 97, 114, 115]) [a, b] = Nm.l_ix_drop_vars C a b := by unfold Fd; rw [Nm.F_ix_drop_vars hctx]; rfl
theorem Fd_ind_prep_fire (hctx : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 112, 114, 101, 112, 95, 102, 105, 114, 101]) [a] = Nm.l_ind_prep_fire C a := by unfold Fd; rw [Nm.F_ind_prep_fire hctx]; rfl

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat} {cv : List Expr}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **`ind_prep_fire`** is `recFire`. -/
theorem Kx.Phb.prepFire {x : Kx V G g0 s} (h : x.Phb pl B ns) {r : Nat} (hr : r < B.rcs.length) {P : BlockShape} (hP : P.k = B.tys.length) {rc : RecShape} (e1 : rc.cvR.type = B.rcs[r].ty) (e2 : rc.mI = B.rcs[r].mi) (e3 : rc.rP = B.rcs[r].rp) (e4 : rc.tgt = B.tgt B.rcs[r])
    (htg : B.tgt B.rcs[r] < 2 ^ 32) : wp (Nm.l_ind_prep_fire C (nw r)) (fun _ s' => ∃ y : Kx V G g0 s', x.Le x.top (PrR r) y ∧ y.FiR r (recFire P rc)) X s := by
  have hT := h.tab
  have hnr := hT.nrl
  have hnt := hT.ntl
  have R := hT.rc r hr
  have b1 := R.np.2; have b2 := R.mo.2; have b3 := R.mi.2; have b4 := R.ni.2
  have htW : ld32 C s.mem (rwR r + 52) = some (nw (B.tgt B.rcs[r])) := by
    have := h.tg r hr
    unfold BlE.tgW at this
    rwa [show B.rcs.getD r BlE.tgW.default = B.rcs[r] from BlE.rcD_eq hr] at this
  generalize hrc : B.rcs[r] = R0 at *
  have hmi : R0.mi = R0.rp + R0.ni := rfl
  have hrp : R0.rp < 3 * 1073741824 := by unfold RcE.rp; omega
  have at' : ∀ o : W, o.toNat < 64 → (prR r + o).toNat = 293936824320 + 64 * r + o.toNat := fun o ho => prR_at (by omega) ho
  have a8 := at' 8 (by decide); have a16 := at' 16 (by decide); have a24 := at' 24 (by decide); have a32 := at' 32 (by decide)
  rw [show (8 : W).toNat = 8 from rfl] at a8
  rw [show (16 : W).toNat = 16 from rfl] at a16
  rw [show (24 : W).toNat = 24 from rfl] at a24
  rw [show (32 : W).toNat = 32 from rfl] at a32
  have ne : ∀ {a b : W}, a.toNat ≠ b.toNat → a ≠ b := fun q e => q (congrArg BitVec.toNat e)
  dsimp only [Nm.l_ind_prep_fire, Nm.s_ind_prep_fire]
  obtain ⟨p1, y1, u1, -⟩ := x.prc (a := prR r + 8) 0 (Z := PrR r) (by unfold PrR; omega) (by omega) (by omega)
  refine wp_upd p1 ?_
  obtain ⟨p2, y2, u2, -⟩ := y1.prc (a := prR r + 24) 0 (Z := PrR r) (by unfold PrR; omega) (by omega) (by omega)
  refine wp_upd p2 ?_
  obtain ⟨p3, y3, u3, -⟩ := y2.prc (a := prR r + 32) 0 (Z := PrR r) (by unfold PrR; omega) (by omega) (by omega)
  refine wp_upd p3 ?_
  have xy : x.Le x.top (PrR r) y3 := ((u1 _).trans (u2 _) (Nat.le_refl _)).trans (u3 _) (Nat.le_refl _)
  have c8 : upd1 (upd1 (upd1 s.mem (prR r + 8) 0) (prR r + 24) 0) (prR r + 32) 0 (prR r + 8) = 0 := by
    rw [upd1_ne _ _ (ne (by omega)), upd1_ne _ _ (ne (by omega)), upd1_self]
  have o3 : ∀ q : W, ¬ PrR r q → upd1 (upd1 (upd1 s.mem (prR r + 8) 0) (prR r + 24) 0) (prR r + 32) 0 q = s.mem q := fun q hq => by
    unfold PrR at hq
    rw [upd1_ne _ _ (ne (by omega)), upd1_ne _ _ (ne (by omega)), upd1_ne _ _ (ne (by omega))]
  generalize upd1 (upd1 (upd1 s.mem (prR r + 8) 0) (prR r + 24) 0) (prR r + 32) 0 = m3 at *
  have zT : ∀ q, PrR r q → ¬ TbA q ∧ ¬ TbC q := fun q hq => by
    unfold PrR at hq
    refine ⟨by unfold TbA; omega, ?_⟩
    have hq : 293936824320 ≤ q.toNat := by omega
    rintro (rfl | rfl | rfl | rfl | rfl) <;> exact absurd hq (by decide)
  have hT3 := xy.tab hT zT
  have R := hT3.rc r hr
  rw [hrc] at R
  have hS3 : y3.S0 := xy.s0 (fun (q : PrR r 68719478616) => absurd (show 293936824320 ≤ (68719478616 : W).toNat by unfold PrR at q; omega) (by decide)) h.s0
  have htW3 : ld32 C m3 (rwR r + 52) = some (nw (B.tgt R0)) := by
    have e : (rwR r + 52).toNat = 292059873280 + 64 * r + 52 := rw_at (T := 292059873280) (i := r) (by decide) (by omega) (o := 52) (by decide)
    have ea := align8_toNat (rwR r + 52)
    exact (ld32_congr (by omega) (o3 _ (by unfold PrR; omega))).trans htW
  have ent : m3 292057776128 = nw B.tys.length := hT3.nt
  refine wp_ev htW3 (wp_ev ((ld64_dom (G.hA _ (by decide) (by decide) (by decide))).trans (congrArg some ent)) ?_)
  have plain : recFire P rc = .plain → ∀ (s5 : St σ) (z : Kx V G g0 s5), y3.Le y3.top NoW z → ∃ y : Kx V G g0 s5, x.Le x.top (PrR r) y ∧ y.FiR r (recFire P rc) := fun e s5 z hz =>
    ⟨z, xy.trans hz.no xy.top, .inl ⟨(hz.ps _ (prR_ps (by omega) (by decide)) fun q => q).trans c8, e⟩⟩
  refine wp_ite (fun q => wp_pure (plain ?_ _ y3 (.refl _))) fun q => ?_
  · have : B.tgt R0 < B.tys.length := (nw_ltI htg (by omega)).1 q
    unfold recFire; rw [e4, hP, ite_eq_left this]
  have hge : ¬ B.tgt R0 < B.tys.length := fun h => q ((nw_ltI htg (by omega)).2 h)
  obtain ⟨wt, wt1, wt2⟩ := R.ty
  refine wp_ev R.np.1 (wp_ev R.mo.1 (wp_ev R.mi.1 (wp_ev R.ni.1 (wp_ev R.np.1 (wp_ev R.mo.1 (wp_ev R.mi.1 (wp_ev wt1 (wp_retS ?_))))))))
  rw [nwA, nwA, nwA, show R0.np + R0.nmo + R0.nmi + R0.ni = R0.mi from rfl, show R0.np + R0.nmo + R0.nmi = R0.rp from rfl]
  have rf : recFire P rc = match R0.ty.stripPis R0.mi with
      | some (_, .forallE dom _) => match dom.getAppFn with
        | .const _ us => .nested us ((dom.getAppArgs.take (dom.getAppArgs.length - R0.ni)).map (Expr.dropVars R0.ni))
        | _ => .plain
      | _ => .plain := by
    unfold recFire; rw [e4, hP, ite_eq_right hge, e1, e2, e3, show R0.mi - R0.rp = R0.ni by omega]
    cases R0.ty.stripPis R0.mi with
    | none => rfl
    | some v =>
      obtain ⟨_, b⟩ := v
      cases b with
      | forallE dom _ => dsimp only; cases dom.getAppFn <;> rfl
      | _ => rfl
  refine wp_call ((y3.dec.strip bdrPi (n := R0.mi) (by omega) (p := 0) (k := y3.top) ((y3.le_dec (k := 0) (Z := NoW)).den wt2) (.inl rfl) (.inl rfl)).imp (fun w s4 ⟨z, z1, z2, z3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have yz : y3.Le y3.top NoW z := y3.le_dec.trans z1 (Nat.le_refl _)
  refine wp_ite (fun w0 => wp_pure (plain ?_ _ z yz)) fun w0 => ?_
  · rcases z3 with ⟨-, h1⟩ | ⟨q, -⟩
    · rw [rf, h1]
    · exact absurd w0 q
  obtain ⟨-, ds, b, h1, -, h3, -⟩ := z3.resolve_left fun q => w0 q.1
  rw [h1] at rf
  obtain ⟨tg, a, b', l1, l2, l3, hv⟩ := z.vPi h3
  refine wp_ev l1 (wp_ite (fun q => wp_pure (plain ?_ _ z yz)) fun q => ?_)
  · rcases hv with ⟨q', -⟩ | ⟨-, hv⟩
    · exact absurd q' q
    · rw [rf]
      cases b with
      | forallE d y => exact absurd rfl (hv d y)
      | _ => rfl
  obtain ⟨dom, bd, rfl, d1⟩ : ∃ dom bd, b = .forallE dom bd ∧ z.D a dom := by
    rcases hv with ⟨-, dom, bd, h1, d1, -, -⟩ | ⟨q', -⟩
    · exact ⟨dom, bd, h1, d1⟩
    · exact absurd q' q
  refine wp_ev l2 (wp_popS ?_)
  have rf : recFire P rc = match dom.getAppFn with
      | .const _ us => .nested us ((dom.getAppArgs.take (dom.getAppArgs.length - R0.ni)).map (Expr.dropVars R0.ni))
      | _ => .plain := rf
  refine z.callR (z.dec.fn ((z.le_dec (k := 0) (Z := NoW)).den d1)) fun w1 s5 z5 k5 t5 _ d5 => ?_
  have d5 : z5.D w1 dom.getAppFn := (k5 0 NoW).den d5
  obtain ⟨tg, ka, lb, l1, l2, l3, hv⟩ := z5.vConst d5
  have y5 : y3.Le y3.top NoW z5 := yz.trans (k5 z.top NoW) yz.top
  refine wp_ev l1 (wp_ite (fun q => wp_pure (plain ?_ _ z5 y5)) fun q => ?_)
  · rcases hv with ⟨q', -⟩ | ⟨-, hv⟩
    · exact absurd q' q
    · rw [rf]
      cases hf : dom.getAppFn with
      | const n us => exact absurd hf (hv n us)
      | _ => rfl
  obtain ⟨n, us, hf, j, hlb, hj, hj1, hj2⟩ : ∃ n us, dom.getAppFn = .const n us ∧ ∃ j, lb = nw j ∧ j < 2 ^ 32 ∧ j < z5.Q.fs.atoms.nls ∧ z5.Q.fs.atoms.lvls j = us := by
    rcases hv with ⟨-, n, us, h1, -, h2⟩ | ⟨q', -⟩
    · exact ⟨n, us, h1, h2⟩
    · exact absurd q' q
  have hLz : z5.Lz lb us := ⟨j, hlb, hj1, hj2⟩
  rw [hf] at rf
  have dd : z5.D a dom := (k5 0 NoW).den d1
  have hS5 : z5.S0 := y5.s0 (fun q => q) hS3
  refine wp_popS (z5.getArgs dd fun s7 z7 p n k7 hn hn32 hts _ => ?_)
  subst hn
  have y7 : y3.Le y3.top NoW z7 := y5.trans k7 y5.top
  generalize hL : dom.getAppArgs = L at *
  have hni : nw R0.mi - nw R0.rp = nw R0.ni := by rw [nw_subI (by omega) (by omega), show R0.mi - R0.rp = R0.ni by omega]
  rw [hni]
  refine wp_popS (wp_seqS ?_)
  refine (?_ : wp _ (fun q s8 => q = .norm [nw (L.length - R0.ni), p, nw L.length, w1, a, w, nw R0.ni, nw R0.mi, nw r] ∧ s8 = s7) X s7).imp ?_ fun _ _ _ q => q
  · refine wp_ite (fun q => wp_pure ⟨?_, rfl⟩) fun q => wp_pure ⟨?_, rfl⟩
    · have : R0.ni < L.length := (nw_ltI (by omega) (by omega)).1 q
      rw [← show nw L.length - nw R0.ni = nw (L.length - R0.ni) from nw_subI (by omega) (by omega)]
      rfl
    · have : ¬ R0.ni < L.length := fun h => q ((nw_ltI (by omega) (by omega)).2 h)
      rw [show L.length - R0.ni = 0 by omega]; rfl
  rintro _ s8 ⟨rfl, rfl⟩
  generalize hld : L.length - R0.ni = ld at *
  show wp (PM.call (Nm.l_xalloc C ((nw ld + 1) <<< (2 : Nat))) _ _) _ _ _
  rw [nw_succ]
  refine wp_call ((z7.dec.room (n := ld + 1) (by omega)).imp (fun ps s9 ⟨z9, k9, t9, f9⟩ => ?_) fun _ _ _ q => wp_throw q)
  have t9 : ps.toNat = z7.top := t9
  have z79 : z7.Le z7.top NoW z9 := z7.le_dec.trans k9 (Nat.le_refl _)
  have h78 := z7.t8
  let f : Nat → Expr := fun j => (L.getD j (.sort .zero)).dropVars R0.ni
  refine wp_popS (wp_seqS (wp_while (fun vs s2 => ∃ (z : Kx V G g0 s2) (i : Nat), vs = [nw i, ps, nw ld, p, nw L.length, w1, a, w, nw R0.ni, nw R0.mi, nw r] ∧ i ≤ ld ∧ z7.Le z7.top NoW z ∧ z.Fil ps (ld + 1) (fun j => j < i) f) ?_
    ⟨z9, 0, rfl, Nat.zero_le _, z79, .start f9 fun j _ => Nat.not_lt_zero j⟩))
  rintro vs s2 ⟨z, i, rfl, hi, o1, o2⟩
  refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
  · have hge : ¬ i < ld := fun h => if1.1 q ((nw_ltI (by omega) (by omega)).2 h)
    have hlen : ((L.take ld).map (Expr.dropVars R0.ni)).length = ld := by rw [List.length_map, List.length_take]; omega
    have ha : z.Ts ps ((L.take ld).map (Expr.dropVars R0.ni)) := o2.ts (by omega) (fun j hj => by omega) fun j hj => by
      rw [List.getElem_map, List.getElem_take, getDE (d := .sort .zero)]
    have y10 : y3.Le y3.top NoW z := y7.trans o1 y7.top
    generalize hpv : (L.take ld).map (Expr.dropVars R0.ni) = pv at *
    obtain ⟨e1, z11, w1', w2'⟩ := z.prc (a := prR r + 8) 1 (Z := PrR r) (by unfold PrR; omega) (by omega) (by omega)
    show wp (PM.upd _ _) _ _ _
    refine wp_upd e1 ?_
    obtain ⟨e2, z12, x1', x2'⟩ := z11.prc (a := prR r + 16) ps (Z := PrR r) (by unfold PrR; omega) (by omega) (by omega)
    refine wp_upd e2 ?_
    obtain ⟨e3, z13, v1', v2'⟩ := z12.prc (a := prR r + 24) (nw ld) (Z := PrR r) (by unfold PrR; omega) (by omega) (by omega)
    refine wp_upd e3 ?_
    have k13 : z.Le z.top (PrR r) z13 := ((w1' _).trans (x1' _) (Nat.le_refl _)).trans (v1' _) (Nat.le_refl _)
    have d13 : z13.D w1 (.const n us) := by rw [← hf]; exact k13.den (o1.den (k7.den d5))
    obtain ⟨tg, ka', lb', -, -, q3, hv'⟩ := z13.vConst d13
    refine wp_ev q3 ?_
    obtain ⟨e4, z14, u1', u2'⟩ := z13.prc (a := prR r + 32) lb' (Z := PrR r) (by unfold PrR; omega) (by omega) (by omega)
    refine wp_upd e4 (wp_pure ⟨z14, (xy.trans y10.no xy.top).trans (k13.trans (u1' _) (Nat.le_refl _)) (Nat.le_trans xy.top y10.top), .inr ⟨?_, us, pv, rf, ?_, ?_, by omega, ?_⟩⟩)
    · show upd1 (upd1 (upd1 (upd1 _ _ _) _ _) _ _) _ _ _ = _
      rw [upd1_ne _ _ (ne (by omega)), upd1_ne _ _ (ne (by omega)), upd1_ne _ _ (ne (by omega)), upd1_self]
    · show z14.Ts (upd1 (upd1 (upd1 (upd1 _ _ _) _ _) _ _) _ _ _) _
      rw [upd1_ne _ _ (ne (by omega)), upd1_ne _ _ (ne (by omega)), upd1_self]
      exact (k13.trans (u1' _) (Nat.le_refl _)).ts ha (Nat.le_refl _)
    · show upd1 (upd1 (upd1 (upd1 _ _ _) _ _) _ _) _ _ _ = _
      rw [upd1_ne _ _ (ne (by omega)), upd1_self, hlen]
    · show z14.Lz (upd1 (upd1 (upd1 (upd1 _ _ _) _ _) _ _) _ _ _) _
      rw [upd1_self]
      refine (u1' z13.top).lz ?_
      rcases hv' with ⟨-, _, _, h1, -, i, g1, -, g3, g4⟩ | ⟨-, h1⟩
      · injection h1 with _ h1; subst h1; exact ⟨i, g1, g3, g4⟩
      · exact absurd rfl (h1 _ _)
  · have hlt : i < ld := Classical.byContradiction fun h => q (if1.2 fun h' => h ((nw_ltI (by omega) (by omega)).1 h'))
    have zd : z.Le z.top NoW z.dec := z.le_dec
    have o3 := o1.trans zd o1.top
    obtain ⟨wa, a1, a2⟩ := (o3.ts hts (Nat.le_refl _)).ld (j := i) (by omega)
    refine wp_ev (a := wa) (by exact a1) ?_
    show wp (PM.call (Fd C Nm.prog _ [wa, nw R0.ni]) _ _) _ _ _
    rw [Fd_ix_dropv G.hctx]
    refine z.dec.call (z.dec.dec.dropVars (n := R0.ni) ((o3.trans (z.dec.le_dec (k := z.top)) o1.top).s0 (fun q => q) (k7.s0 (fun q => q) hS5)) (by omega) ((z.dec.le_dec (k := 0) (Z := NoW)).den a2)) fun wb s3 v v1 v2 => ?_
    have z3 : v.Fil ps (ld + 1) (fun j => j < i) f := o2.move (zd.trans v1 (Nat.le_refl _)) (Nat.le_refl _)
    have hb : v.D wb (f i) := by
      show v.D wb ((L.getD i _).dropVars _)
      rw [← getDE (by omega)]; exact v2
    obtain ⟨m1, p1, -, c1, c2, c3, c4⟩ := z3.put (Nat.lt_succ_of_lt hlt) hb (Z := NoW)
    refine wp_upd (m := m1) p1 (wp_pure ⟨c1, i + 1, ?_, hlt, (o3.trans v1 o3.top).trans (c2.mono (by omega) fun _ h => h) (Nat.le_refl _), c4.re fun m _ hm => ⟨by omega, rfl⟩⟩)
    show [nw i + 1, _, _, _, _, _, _, _, _, _, _] = _
    rw [nw_succ]
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.Phb.prepFire
