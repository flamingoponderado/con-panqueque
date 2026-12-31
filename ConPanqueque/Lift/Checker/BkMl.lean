import ConPanqueque.Lift.Checker.BkMk
/-! # Inductive blocks: the projection bodies of a structure -/
namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk
open ConLeche.Model.Rules (frame_closed DefEqSem)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem Fd_ind_proj_bodies (hctx : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 112, 114, 111, 106, 95, 98, 111, 100, 105, 101, 115]) [a] = Nm.l_ind_proj_bodies C a := by unfold Fd; rw [Nm.F_ind_proj_bodies hctx]; rfl

/-- **The values of the binders before field `k`**, innermost first. -/
def prjV (T : Name) (np k : Nat) : List Expr := (List.range k).reverse.map (structProjArgP T) ++ (List.range np).map fun i => .bvar (i + 1)

theorem prjV_len (T : Name) (np k : Nat) : (prjV T np k).length = k + np := by unfold prjV; simp

theorem prjV_zero (T : Name) (np : Nat) : (structProjPs np).reverse = prjV T np 0 := by
  show _ = (List.range np).map fun i => Expr.bvar (i + 1)
  unfold structProjPs
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.length_map, List.length_range] at h2
  simp only [List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
  congr 1; omega

theorem prjV_succ (T : Name) (np k : Nat) : prjV T np (k + 1) = structProjArgP T k :: prjV T np k := by
  unfold prjV; rw [List.range_succ, List.reverse_append]; rfl

theorem prjV_drop (T : Name) (np : Nat) : ∀ (d k : Nat), (prjV T np (k + d)).drop d = prjV T np k
  | 0, _ => rfl
  | d + 1, k => by rw [show k + (d + 1) = (k + d) + 1 by omega, prjV_succ, List.drop_succ_cons, prjV_drop T np d k]

theorem prjV_lo {T : Name} {np nf k : Nat} (h : k < nf) : (prjV T np nf).getD (nf - 1 - k) (.sort .zero) = structProjArgP T k := by
  unfold prjV
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega), List.getElem?_map, List.getElem?_reverse (by simp; omega), List.length_range, show nf - 1 - (nf - 1 - k) = k by omega, List.getElem?_range h]; rfl

theorem prjV_hi {T : Name} {np nf k : Nat} (h : k < np) : (prjV T np nf).getD (nf + k) (.sort .zero) = .bvar (k + 1) := by
  unfold prjV
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), List.length_map, List.length_reverse, List.length_range, show nf + k - nf = k by omega, List.getElem?_map, List.getElem?_range h]; rfl

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat} {cv : List Expr}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **`ind_proj_bodies`** is `structProjBodies`. -/
theorem Kx.Phb.projBodies {x : Kx V G g0 s} (h : x.Phb pl B ns) {i j : Nat} (hi : i < B.tys.length) (hj : j < B.cts.length) (hg : gpu B.gm B.cts.length i = [j]) :
    wp (Nm.l_ind_proj_bodies C (nw i)) (fun p s' => ∃ y : Kx V G g0 s', x.Le x.top NoW y ∧ p ≠ 0 ∧ ∃ bs : List Expr, structProjBodies B.tys[i].nm B.np B.cts[j].nf B.cts[j].ty = some bs.toArray ∧ bs.length = B.cts[j].nf ∧ y.Ts p bs) X s := by
  have hT := h.tab
  have hnt := hT.ntl
  have hnc := hT.ncl
  have hnp := hT.npl
  have hbd := h.bd
  obtain ⟨tw, t1, t2, -⟩ := (hT.ty i hi).nm
  have R := hT.ct j hj
  obtain ⟨cw, w1, w2⟩ := R.ty
  have hnf := R.nf.2
  have hpg := h.pg i hi 0 (by rw [hg]; exact Nat.zero_lt_one)
  rw [Nat.add_zero] at hpg
  have hpg : ld32 C s.mem (plP (pl + gpo B.gm B.cts.length i)) = some (nw j) := by
    rw [hpg]; simp only [hg, List.getElem_cons_zero]
  generalize hc : B.cts[j] = c at *
  generalize ht : B.tys[i].nm = T at *
  dsimp only [Nm.l_ind_proj_bodies, Nm.s_ind_proj_bodies]
  refine wp_ev t1 (wp_ev (h.of i hi) (wp_ev hpg (wp_ev ((ld64_dom (G.hA _ (by decide) (by decide) (by decide))).trans (congrArg some hT.np)) (wp_ev R.nf.1 (wp_ev w1 (wp_retS ?_))))))
  refine wp_call ((x.dec.strip bdrPi (n := B.np) (by omega) (p := 0) (k := x.top) ((x.le_dec (k := 0) (Z := NoW)).den w2) (.inl rfl) (.inl rfl)).imp (fun hw s1 ⟨y, y1, y2, y3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have xy : x.Le x.top NoW y := x.le_dec.trans y1 (Nat.le_refl _)
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun h0 => ?_
  obtain ⟨-, ds, r, e1, -, dr, -⟩ := y3.resolve_left fun q => h0 q.1
  have hsb : structProjBodies T B.np c.nf c.ty = (structProjBodiesGo T (prjV T B.np 0) c.nf 0 r).map List.toArray := by
    unfold structProjBodies; rw [e1, ← prjV_zero T]
  refine wp_popS ?_
  rw [nwA, nw_succ]
  refine wp_call ((y.dec.room (n := c.nf + B.np + 1) (by omega)).imp (fun p s2 ⟨z, z1, z2, z3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have z2 : p.toNat = y.top := z2
  have yz : y.Le y.top NoW z := y.le_dec.trans z1 (Nat.le_refl _)
  have xz := xy.trans yz xy.top
  have hy8 := y.t8
  refine wp_popS ?_
  rw [Fd_ndmk G.hctx]
  refine z.call (z.dec.bvar (i := 0) (by decide)) fun bw s3 u u1 (u2 : u.D bw _) => ?_
  have yu := yz.trans u1 yz.top
  generalize hVL : prjV T B.np c.nf = VL at *
  have hVl : VL.length = c.nf + B.np := by rw [← hVL]; exact prjV_len ..
  refine wp_popS (wp_seqS (wp_popS (wp_seqS ?_)))
  refine wp_while (fun vs s4 => ∃ (v : Kx V G g0 s4) (k : Nat), vs = [nw k, bw, p, hw, nw c.nf, nw B.np, nw j, tw, nw i] ∧ k ≤ c.nf ∧ y.Le y.top NoW v ∧ v.D bw (.bvar 0) ∧ v.Fil p (c.nf + B.np + 1) (fun m => c.nf - k ≤ m ∧ m < c.nf) (fun m => VL.getD m (.sort .zero))) ?_
    ⟨u, 0, rfl, Nat.zero_le _, yu, u2, .start (u1.buf z3) fun m _ q => by omega⟩
  rintro vs s4 ⟨v, k, rfl, hk, v1, v2, v3⟩
  refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
  · have hge : ¬ k < c.nf := fun h => if1.1 q ((nw_ltI (by omega) (by omega)).2 h)
    obtain rfl : k = c.nf := by omega
    show wp _ _ _ _
    refine wp_while (fun vs s4 => ∃ (v : Kx V G g0 s4) (k : Nat), vs = [nw k, bw, p, hw, nw c.nf, nw B.np, nw j, tw, nw i] ∧ k ≤ B.np ∧ y.Le y.top NoW v ∧ v.Fil p (c.nf + B.np + 1) (fun m => m < c.nf + k) (fun m => VL.getD m (.sort .zero))) ?_
      ⟨v, 0, rfl, Nat.zero_le _, v1, v3.re fun m _ q => ⟨by omega, rfl⟩⟩
    rintro vs s5 ⟨o, k, rfl, hk, o1, o2⟩
    refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
    · have hge : ¬ k < B.np := fun h => if1.1 q ((nw_ltI (by omega) (by omega)).2 h)
      obtain rfl : k = B.np := by omega
      have hts : o.Ts p VL := o2.ts (by omega) (fun j hj => by omega) fun j hj => getDE hj
      show wp (PM.call (Nm.l_xalloc C ((nw c.nf + 1) <<< (2 : Nat))) _ _) _ _ _
      rw [nw_succ]
      refine wp_call ((o.dec.room (n := c.nf + 1) (by omega)).imp (fun ps s6 ⟨a, a1, a2, a3⟩ => ?_) fun _ _ _ q => wp_throw q)
      have a2 : ps.toNat = o.top := a2
      have oa : o.Le o.top NoW a := o.le_dec.trans a1 (Nat.le_refl _)
      have ho8 := o.t8
      refine wp_popS (wp_seqS (wp_while (fun vs s7 => ∃ (b : Kx V G g0 s7) (k : Nat) (hr : W) (H : Expr) (bs : List Expr), vs = [nw k, ps, bw, p, hr, nw c.nf, nw B.np, nw j, tw, nw i] ∧ k ≤ c.nf ∧ o.Le o.top NoW b ∧ b.D hr H ∧ bs.length = k ∧ (b.Ts ps bs ∧ b.Buf ps (c.nf + 1)) ∧
          structProjBodiesGo T (prjV T B.np 0) c.nf 0 r = (structProjBodiesGo T (prjV T B.np k) (c.nf - k) k H).map (bs ++ ·)) ?_
        ⟨a, 0, hw, r, [], rfl, Nat.zero_le _, oa, (o1.trans oa o1.top).den dr, rfl, ⟨⟨[], fun j hj => absurd hj (Nat.not_lt_zero _), rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩, a3⟩,
          by rw [Nat.sub_zero]; cases structProjBodiesGo T (prjV T B.np 0) c.nf 0 r <;> rfl⟩))
      rintro vs s7 ⟨b, k, hr, H, bs, rfl, hk, b1, b2, b3, ⟨b4, b4'⟩, b5⟩
      refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
      · have hge : ¬ k < c.nf := fun h => if1.1 q ((nw_ltI (by omega) (by omega)).2 h)
        obtain rfl : k = c.nf := by omega
        refine show wp (PM.pure (SR.retv ps)) _ _ _ from wp_pure (X := X) ⟨b, xy.trans (o1.trans b1 o1.top) xy.top, ?_, bs, ?_, b3, b4⟩
        · intro e; have := o.tl; rw [e] at a2; have a2 : 0 = o.top := a2; omega
        · rw [hsb, b5, Nat.sub_self, structProjBodiesGo]; simp
      · have hlt : k < c.nf := Classical.byContradiction fun h => q (if1.2 fun h' => h ((nw_ltI (by omega) (by omega)).1 h'))
        have bd : b.Le b.top NoW b.dec := b.le_dec
        have ob := b1.trans bd b1.top
        obtain ⟨tg, da, db, l1, l2, l3, hv⟩ := b.dec.vPi ((b.le_dec (k := 0) (Z := NoW)).den b2)
        refine wp_ev l1 (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q6 => ?_)
        obtain ⟨dom, H', rfl, d1, d2⟩ : ∃ dom bd, H = .forallE dom bd ∧ b.dec.D da dom ∧ b.dec.D db bd := by
          rcases hv with ⟨-, dom, bd, h1, d1, d2, -⟩ | ⟨q', -⟩
          · exact ⟨dom, bd, h1, d1, d2⟩
          · exact absurd q' q6
        have hdr : (VL.drop (c.nf - k)) = prjV T B.np k := by rw [← hVL]; have := prjV_drop T B.np (c.nf - k) k; rwa [show k + (c.nf - k) = c.nf by omega] at this
        have hln : (prjV T B.np k).length = k + B.np := prjV_len ..
        refine wp_ev l2 ?_
        show wp (PM.call (Fd C Nm.prog _ [da, p + (nw c.nf - nw k) <<< (2 : Nat), nw k + nw B.np]) _ _) _ _ _
        rw [Fd_xo_instl G.hctx, nw_subI (by omega) (by omega), nwA, ← hln]
        have hvs : b.dec.dec.Ts (p + nw (c.nf - k) <<< (2 : Nat)) (prjV T B.np k) := by
          rw [← hdr]; exact ((ob.trans (b.dec.le_dec (k := b.top)) ob.top).ts hts (Nat.le_refl _)).drop (by omega)
        refine b.dec.call (b.dec.dec.instl ((b.dec.le_dec (k := 0) (Z := NoW)).den d1) hvs (by omega)) fun w' s8 u u1 (u2 : u.D w' _) => ?_
        have ou := ob.trans u1 ob.top
        have hbf : u.Buf ps (c.nf + 1) := (bd.trans u1 (Nat.le_refl _)).buf b4'
        obtain ⟨m1, p1, e, f1, f2, f3⟩ := (u1.ts (bd.ts b4 (Nat.le_refl _)) (Nat.le_refl _)).push hbf (by omega) u2
        refine wp_upd (m := m1) (by rw [← b3]; exact p1) ?_
        obtain ⟨tg', da', db', -, -, k3, hv'⟩ := e.vPi ((f1 NoW).den (u1.den (bd.den b2)))
        have d2' : e.D db' H' := by
          rcases hv' with ⟨-, _, _, hh, -, d2', -⟩ | ⟨-, hh⟩
          · injection hh with _ hh; subst hh; exact d2'
          · exact absurd rfl (hh _ _)
        refine wp_ev k3 (wp_pure ⟨e, k + 1, db', H', _, ?_, hlt, ou.trans ((f1 NoW).mono (by omega) fun _ h => h) (Nat.le_refl _), d2', by rw [List.length_append, b3]; rfl, ⟨f3, (f1 NoW).buf hbf⟩, ?_⟩)
        · show [nw k + 1, _, _, _, _, _, _, _, _, _] = _
          rw [nw_succ]
        · rw [b5, show c.nf - k = (c.nf - (k + 1)) + 1 by omega, structProjBodiesGo, prjV_succ]
          cases structProjBodiesGo T (structProjArgP T k :: prjV T B.np k) (c.nf - (k + 1)) (k + 1) H' with
          | none => rfl
          | some l => simp
    · have hlt : k < B.np := Classical.byContradiction fun h => q (if1.2 fun h' => h ((nw_ltI (by omega) (by omega)).1 h'))
      have vd : o.Le o.top NoW o.dec := o.le_dec
      show wp (PM.call (Fd C Nm.prog _ [1, nw k + 1, 0, 0]) _ _) _ _ _
      rw [Fd_ndmk G.hctx, nw_succ]
      refine o.dec.call (o.dec.dec.bvar (i := k + 1) (by omega)) fun nw' s6 u u1 (u2 : u.D nw' _) => ?_
      have vo : o.Le o.top NoW u := vd.trans u1 (Nat.le_refl _)
      obtain ⟨m1, p1, -, c1, c2, c3, c4⟩ := (o2.move vo (Nat.le_refl _)).put (j := c.nf + k) (by omega) (w := nw') (by rw [← hVL, prjV_hi hlt]; exact u2) (Z := NoW)
      refine wp_upd (m := m1) ?_ (wp_pure ⟨c1, k + 1, ?_, hlt, (o1.trans vo o1.top).trans (c2.mono (by omega) fun _ h => h) (Nat.le_refl _), c4.re fun m _ hm => ⟨by omega, rfl⟩⟩)
      · show ConPanqueque.Lift.st32 C _ (p + (nw c.nf + nw k) <<< (2 : Nat)) _ = _
        rw [nwA]; exact p1
      · show [nw k + 1, _, _, _, _, _, _, _, _] = _
        rw [nw_succ]
  · have hlt : k < c.nf := Classical.byContradiction fun h => q (if1.2 fun h' => h ((nw_ltI (by omega) (by omega)).1 h'))
    have vd : v.Le v.top NoW v.dec := v.le_dec
    show wp (PM.call (Fd C Nm.prog _ [12, tw, bw, nw k]) _ _) _ _ _
    rw [Fd_ndmk G.hctx]
    refine v.dec.call (v.dec.dec.proj (n := T) ((xy.trans (v1.trans (vd.trans v.dec.le_dec (Nat.le_refl _)) v1.top) xy.top).nm t2) (by omega) ((vd.trans (v.dec.le_dec (k := v.top)) (Nat.le_refl _)).den v2)) fun nw' s5 o o1 (o2 : o.D nw' _) => ?_
    have vo : v.Le v.top NoW o := vd.trans o1 (Nat.le_refl _)
    obtain ⟨m1, p1, -, c1, c2, c3, c4⟩ := (v3.move vo (Nat.le_refl _)).put (j := c.nf - 1 - k) (by omega) (w := nw') (by rw [← hVL, prjV_lo hlt]; exact o2) (Z := NoW)
    refine wp_upd (m := m1) ?_ (wp_pure ⟨c1, k + 1, ?_, hlt, (v1.trans vo v1.top).trans (c2.mono (by omega) fun _ h => h) (Nat.le_refl _), c2.den (vo.den v2), c4.re fun m _ hm => ⟨by omega, rfl⟩⟩)
    · show ConPanqueque.Lift.st32 C _ (p + (nw c.nf - nw 1 - nw k) <<< (2 : Nat)) _ = _
      rw [nw_subI (by omega) (by omega), nw_subI (by omega) (by omega)]; exact p1
    · show [nw k + 1, _, _, _, _, _, _, _, _] = _
      rw [nw_succ]

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.Phb.projBodies
