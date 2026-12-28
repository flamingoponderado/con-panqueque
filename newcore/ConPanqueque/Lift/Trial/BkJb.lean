import ConPanqueque.Lift.Trial.BkJa

/-!
# Trial: a class matched against an instantiation

**`Kx.lvsEq`** (`lvs_eq` in the block checker's state), **`Kx.parEq`** (`ind_params_defeq` is `parB`), **`Kx.clsMatch`** (`ind_class_match` is `clB`).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- **`lvs_eq`** is `Level.isEquivList`. -/
theorem Kx.lvsEq (x : Kx V G g0 s) {a b : W} {us vs : List Level} (ha : x.Lz a us) (hb : x.Lz b vs) :
    wp (Nm.l_lvs_eq C a b) (fun w s' => ∃ y : Kx V G g0 s', (∀ k, x.Le k NoW y) ∧ y.top = x.top ∧ (w = 0 ↔ Level.isEquivList us vs = false)) X s := by
  obtain ⟨i, rfl, i1, rfl⟩ := ha
  obtain ⟨j, rfl, j1, rfl⟩ := hb
  refine (Nf.lvs_eq_wp G.hctx G.hA.domL (G.hE 11) (G.hE 1) x.Q.inv.pre.rep.1.lv x.Q.inv.pre.rep.1.ls (x.Q.leqIn.get x.Q.inv.pre.tab) i1 j1 x.Q.inv.drop).imp (fun w s2 ⟨e1, e2⟩ => ?_) fun _ _ _ h => h
  obtain ⟨Q', q1, -⟩ := x.Q.leq e1
  obtain ⟨y, h1, -, -, h4⟩ := x.back (Z := NoW) (R := And2 NoR XoT) (P := fun _ => True) (L := []) ⟨x.g, [], Q', .nil fun _ => trivial, q1, Kept.keep _ _ q1 ⟨trivial, x.tab _ (.head _)⟩, fun _ h => nomatch h⟩ (fun _ h => h.elim) fun _ _ _ h => h.2
  exact ⟨y, h1, h4, e2⟩

/-- The parameters as the map of the canonical move. -/
theorem Kx.Ts.canon {x : Kx V G g0 s} {p : W} {tv : List Expr} (h : x.Ts p tv) (hb : x.Buf p tv.length) (hl : tv.length < 2 ^ 32) : x.Map p tv.length 0 fun i => tv[i]? := by
  refine ⟨hb, by omega, fun j hj => ?_, fun i hi => List.getElem?_eq_none (by omega)⟩
  obtain ⟨w, w1, w2⟩ := h.ld hj
  refine ⟨w, w1, fun e => absurd e (x.ne0 w2), fun _ => ⟨_, by rw [Nat.zero_add]; exact List.getElem?_eq_getElem hj, w2⟩⟩

theorem Fd_ix_refv' (hctx : CtxOK C Nm.prog Nm.exns) (a b c d : W) : Fd (σ := σ) C Nm.prog (nm [105, 120, 95, 114, 101, 102, 118]) [a, b, c, d] = Nm.l_ix_refv C a b c d := by unfold Fd; rw [Nm.F_ix_refv hctx]; rfl
theorem Fd_lvs_eq' (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [108, 118, 115, 95, 101, 113]) [a, b] = Nm.l_lvs_eq C a b := by unfold Fd; rw [Nm.F_lvs_eq hctx]; rfl
theorem Fd_ind_params_defeq (hctx : CtxOK C Nm.prog Nm.exns) (a b c d : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 112, 97, 114, 97, 109, 115, 95, 100, 101, 102, 101, 113]) [a, b, c, d] = Nm.l_ind_params_defeq C a b c d := by unfold Fd; rw [Nm.F_ind_params_defeq hctx]; rfl

theorem parB_drop {tv as bs : List Expr} {i : Nat} (h1 : i < as.length) (h2 : i < bs.length) (c1 : as[i].looseBVarsBounded 0 = true) (c2 : bs[i].looseBVarsBounded 0 = true) (r1 : as[i].fvarRange ≤ tv.length) (r2 : bs[i].fvarRange ≤ tv.length) :
    parB tv (as.drop i) (bs.drop i) = ((targetCanonParams tv as[i] == targetCanonParams tv bs[i]) && parB tv (as.drop (i + 1)) (bs.drop (i + 1))) := by
  rw [List.drop_eq_getElem_cons h1, List.drop_eq_getElem_cons h2, parB]
  have e1 := Expr.looseBVarsBounded_iff.1 c1
  have e2 := Expr.looseBVarsBounded_iff.1 c2
  rw [Expr.bvarB_eq, Expr.bvarB_eq, Expr.fvarB_eq, Expr.fvarB_eq, Nat.le_zero.1 e1, Nat.le_zero.1 e2, decide_eq_true r1, decide_eq_true r2]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **`ind_params_defeq`** is `targetParamsDefEq`. -/
theorem Kx.parEq (x : Kx V G g0 s) {a b : W} {as bs tv : List Expr} (ha : x.Ts a as) (hb : x.Ts b bs) (la : as.length < 2 ^ 32) (lb : bs.length < 2 ^ 32) (hT : x.Ts (s.mem 292057776280) tv) (hB : x.Buf (s.mem 292057776280) tv.length) (hn : s.mem 292057776168 = nw tv.length) (hl : tv.length < 2 ^ 32) :
    wp (Nm.l_ind_params_defeq C a (nw as.length) b (nw bs.length)) (fun w s' => ∃ y : Kx V G g0 s', x.Le x.top NoW y ∧ (w = 0 ↔ parB tv as bs = false)) X s := by
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  dsimp only [Nm.l_ind_params_defeq, Nm.s_ind_params_defeq]
  refine wp_ev ((ld64_dom (G.hA _ (by decide) (by decide) (by decide))).trans (congrArg some hn)) (wp_retS (wp_seqS ?_))
  refine wp_while (fun vs s5 => ∃ i, i ≤ as.length ∧ i ≤ bs.length ∧ vs = [nw i, nw tv.length, a, nw as.length, b, nw bs.length] ∧ parB tv as bs = parB tv (as.drop i) (bs.drop i) ∧ ∃ y : Kx V G g0 s5, x.Le x.top NoW y) ?_
    ⟨0, Nat.zero_le _, Nat.zero_le _, rfl, rfl, x, .refl _⟩
  rintro vs s5 ⟨i, i1, i2, rfl, hp, y, y1⟩
  refine ⟨_, rfl, fun z => ?_, fun z => ?_⟩
  · have hge : ¬ i < as.length := fun h => if1.1 z ((nw_ltI (by omega) la).2 h)
    obtain rfl : i = as.length := by omega
    show wp (if nw as.length ≠ nw bs.length then _ else _) _ _ _
    refine wp_ite (fun c => wp_pure ⟨y, y1, iff_of_true rfl ?_⟩) fun c => wp_pure ⟨y, y1, iff_of_false (by decide) ?_⟩
    · exact parB_len fun e => c (by rw [e])
    · have e := nw_inj la lb (Classical.not_not.1 c)
      rw [hp, List.drop_length, e, List.drop_length]; exact fun q => nomatch q
  have hi : i < as.length := Classical.byContradiction fun h => z (if1.2 fun h' => h ((nw_ltI (by omega) la).1 h'))
  show wp (if nw bs.length ≤ nw i then _ else _) _ _ _
  refine wp_ite (fun c => wp_pure ⟨y.dec, y1.trans y.le_dec y1.top, iff_of_true rfl (parB_len ?_)⟩) fun c => ?_
  · have := (nw_leI lb (by omega)).1 c; omega
  have hj : i < bs.length := Nat.lt_of_not_le fun h => c ((nw_leI lb (by omega)).2 h)
  have xd := y1.trans (y.le_dec (k := y.top) (Z := NoW)) y1.top
  obtain ⟨v, v1, v2⟩ := (xd.ts ha (Nat.le_refl _)).ld hi
  obtain ⟨u, u1, u2⟩ := (xd.ts hb (Nat.le_refl _)).ld hj
  refine wp_ev (a := v) (by exact v1) (wp_ev (a := u) (by exact u1) (wp_popS (wp_seqS ?_)))
  rw [Fd_xo_bvb G.hctx]
  refine wp_call ((y.dec.dec.bvb ((y.dec.le_dec (k := 0) (Z := NoW)).den v2)).imp (fun r s6 ⟨z1, a1, a2⟩ => ?_) fun _ _ _ q => wp_throw q)
  have x1 := xd.trans (y.dec.le_dec.trans a1 (Nat.le_refl _)) xd.top
  have d1 := (y.dec.le_dec (k := 0) (Z := NoW)).trans a1 (Nat.zero_le _)
  refine wp_ite (fun q1 => wp_popS (wp_seqS ?_)) fun _ => wp_throw (G.hE _ _)
  rw [Fd_xo_bvb G.hctx]
  refine wp_call ((z1.dec.bvb ((z1.le_dec (k := 0) (Z := NoW)).den (d1.den u2))).imp (fun r2 s7 ⟨z2, b1, b2⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have t2 : z1.Le z1.top NoW z2 := z1.le_dec.trans b1 (Nat.le_refl _)
  have x2 := x1.trans t2 x1.top
  have d2 := d1.trans (t2.mono (Nat.zero_le _) fun _ q => q) (Nat.le_refl _)
  show wp (if r2 = 0 then _ else _) _ _ _
  refine wp_ite (fun q2 => wp_seqS ?_) fun _ => wp_throw (G.hE _ _)
  show wp (PM.call (Fd C Nm.prog _ [v, nw tv.length]) _ _) _ _ _
  rw [Fd_xo_fvge G.hctx]
  refine wp_call ((z2.dec.fvge ((z2.le_dec (k := 0) (Z := NoW)).den (d2.den v2)) hl).imp (fun r3 s8 ⟨w3, z3, c1, c2⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have t3 : z2.Le z2.top NoW z3 := z2.le_dec.trans (c1 z2.top) (Nat.le_refl _)
  have x3 := x2.trans t3 x2.top
  have d3 := d2.trans (t3.mono (Nat.zero_le _) fun _ q => q) (Nat.le_refl _)
  show wp (if r3 = 0 then _ else _) _ _ _
  refine wp_ite (fun q3 => wp_seqS ?_) fun _ => wp_throw (G.hE _ _)
  show wp (PM.call (Fd C Nm.prog _ [u, nw tv.length]) _ _) _ _ _
  rw [Fd_xo_fvge G.hctx]
  refine wp_call ((z3.dec.fvge ((z3.le_dec (k := 0) (Z := NoW)).den (d3.den u2)) hl).imp (fun r4 s9 ⟨w4, z4, e1', e2'⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have t4 : z3.Le z3.top NoW z4 := z3.le_dec.trans (e1' z3.top) (Nat.le_refl _)
  have x4 := x3.trans t4 x3.top
  have d4 := d3.trans (t4.mono (Nat.zero_le _) fun _ q => q) (Nat.le_refl _)
  show wp (if r4 = 0 then _ else _) _ _ _
  refine wp_ite (fun q4 => wp_pure ?_) fun _ => wp_throw (G.hE _ _)
  rw [w3] at q3; rw [w4] at q4
  have hstep := parB_drop hi hj (a2 q1) (b2 q2) (by simpa using obw0.1 q3) (by simpa using obw0.1 q4)
  refine wp_seqS (show wp (if v ≠ u then _ else _) _ _ _ from ?_)
  have next : ∀ {s' : St σ} (z : Kx V G g0 s'), x.Le x.top NoW z → targetCanonParams tv as[i] = targetCanonParams tv bs[i] → ∃ j, j ≤ as.length ∧ j ≤ bs.length ∧ [nw (i + 1), nw tv.length, a, nw as.length, b, nw bs.length] = [nw j, nw tv.length, a, nw as.length, b, nw bs.length] ∧
      parB tv as bs = parB tv (as.drop j) (bs.drop j) ∧ ∃ y : Kx V G g0 s', x.Le x.top NoW y := fun z hz e =>
    ⟨i + 1, hi, hj, rfl, by rw [hp, hstep, beq_iff_eq.2 e, Bool.true_and], z, hz⟩
  refine wp_ite (fun ne => ?_) fun ne => ?_
  · have cT : ∀ {s' : St σ} (z : Kx V G g0 s'), x.Le x.top NoW z → s'.mem 292057776280 = s.mem 292057776280 := fun z hz => hz.ps _ (by unfold Pst; decide) id
    have mp : ∀ {s' : St σ} (z : Kx V G g0 s'), x.Le x.top NoW z → z.dec.Map (s.mem 292057776280) tv.length 0 fun i => tv[i]? := fun z hz => ((hz.trans z.le_dec hz.top).ts hT (Nat.le_refl _)).canon ⟨hB.1, hB.2.1, Nat.le_trans hB.2.2 (hz.trans z.le_dec hz.top).top⟩ hl
    refine wp_ev ((ld64_dom (G.hA _ (by decide) (by decide) (by decide))).trans (congrArg some (cT z4 x4))) (wp_seqS ?_)
    show wp (PM.call (Fd C Nm.prog _ [v, s.mem 292057776280, nw tv.length, nw 0]) _ _) _ _ _
    rw [Fd_ix_refv' G.hctx]
    refine z4.call (z4.dec.refv ((z4.le_dec (k := 0) (Z := NoW)).den (d4.den v2)) (mp z4 x4)) fun v' s10 z5 f1 f2 => wp_pure ?_
    have x5 := x4.trans f1 x4.top
    have d5 := d4.trans (f1.mono (Nat.zero_le _) fun _ q => q) (Nat.le_refl _)
    refine wp_ev ((ld64_dom (G.hA _ (by decide) (by decide) (by decide))).trans (congrArg some (cT z5 x5))) (wp_seqS ?_)
    show wp (PM.call (Fd C Nm.prog _ [u, s.mem 292057776280, nw tv.length, nw 0]) _ _) _ _ _
    rw [Fd_ix_refv' G.hctx]
    refine z5.call (z5.dec.refv ((z5.le_dec (k := 0) (Z := NoW)).den (d5.den u2)) (mp z5 x5)) fun u' s11 z6 g1 g2 => wp_pure ?_
    have x6 := x5.trans g1 x5.top
    have f3 : z6.D v' (targetCanonParams tv as[i]) := g1.den f2
    have g3 : z6.D u' (targetCanonParams tv bs[i]) := g2
    show wp (if v' ≠ u' then _ else _) _ _ _
    refine wp_ite (fun ne' => wp_pure ⟨z6, x6, iff_of_true rfl ?_⟩) fun ne' => wp_pure ?_
    · rw [hp, hstep]
      cases hh : targetCanonParams tv as[i] == targetCanonParams tv bs[i] with
      | false => rfl
      | true => exact absurd (f3.same (by rw [beq_iff_eq.1 hh]; exact g3)) ne'
    · show wp _ _ _ _
      refine wp_pure ?_
      rw [← e1] at next
      refine next z6 x6 ?_
      obtain rfl := Classical.not_not.1 ne'
      exact Bst.D.uniq g3 f3
  · refine wp_pure ?_
    show wp _ _ _ _
    refine wp_pure ?_
    rw [← e1] at next
    refine next z4 x4 ?_
    obtain rfl := Classical.not_not.1 ne
    rw [Bst.D.uniq (d4.den v2) (d4.den u2)]

set_option maxHeartbeats 4000000 in
/-- **`ind_class_match`** is `targetClassMatch`. -/
theorem Kx.clsMatch (x : Kx V G g0 s) {us lv a b : W} {ul vl : List Level} {as bs tv : List Expr} (h1 : x.Lz us ul) (h2 : x.Lz lv vl) (ha : x.Ts a as) (hb : x.Ts b bs) (la : as.length < 2 ^ 32) (lb : bs.length < 2 ^ 32)
    (hT : x.Ts (s.mem 292057776280) tv) (hB : x.Buf (s.mem 292057776280) tv.length) (hn : s.mem 292057776168 = nw tv.length) (hl : tv.length < 2 ^ 32) :
    wp (Nm.l_ind_class_match C us a (nw as.length) lv b (nw bs.length)) (fun w s' => ∃ y : Kx V G g0 s', x.Le x.top NoW y ∧ (w = 0 ↔ clB tv ul as vl bs = false)) X s := by
  dsimp only [Nm.l_ind_class_match, Nm.s_ind_class_match]
  rw [Fd_lvs_eq' G.hctx]
  refine wp_retS (wp_call ((x.dec.lvsEq ((x.le_dec (k := 0) (Z := NoW)).lz h1) ((x.le_dec (k := 0) (Z := NoW)).lz h2)).imp (fun w s1 ⟨y, y1, y2, y3⟩ => ?_) fun _ _ _ q => wp_throw q))
  have xy : x.Le x.top NoW y := x.le_dec.trans (y1 x.top) (Nat.le_refl _)
  refine wp_ite (fun c => wp_pure ⟨y, xy, iff_of_true rfl ?_⟩) fun c => wp_popS ?_
  · unfold clB; rw [y3.1 c]; rfl
  rw [Fd_ind_params_defeq G.hctx]
  have xd := xy.trans (y.le_dec (k := y.top) (Z := NoW)) xy.top
  have m : ∀ q : W, Pst q → s1.dec.mem q = s.mem q := fun q hq => xd.ps _ hq id
  refine wp_call ((y.dec.parEq (tv := tv) (xd.ts ha (Nat.le_refl _)) (xd.ts hb (Nat.le_refl _)) la lb (by rw [m _ (by unfold Pst; decide)]; exact xd.ts hT (Nat.le_refl _)) (by rw [m _ (by unfold Pst; decide)]; exact ⟨hB.1, hB.2.1, Nat.le_trans hB.2.2 xd.top⟩) ((m _ (by unfold Pst; decide)).trans hn) hl).imp (fun r s2 ⟨z, z1, z2⟩ => wp_pure ⟨z, xd.trans z1 xd.top, ?_⟩) fun _ _ _ q => wp_throw q)
  unfold clB
  rw [show Level.isEquivList ul vl = true from (Bool.not_eq_false _).mp fun h => c (y3.2 h), Bool.true_and]
  exact z2

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.clsMatch
