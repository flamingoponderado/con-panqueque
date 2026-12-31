import ConPanqueque.Lift.Trial.BkAp

/-!
# Trial: the readings of a recursor

**`Kx.Phb.recReads`**: `ind_rec_reads` passes only a recursor whose rules read (con-leche's `ruleReadsB`).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Verify
open NM.L2 (State Atoms kindOf)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The last of the binders. -/
theorem stripPis_last : ∀ (n : Nat) {e b : Expr} {ds : List Expr}, e.stripPis (n + 1) = some (ds, b) → ∃ ds', e.stripPis n = some (ds', .forallE (ds.getD n default) b)
  | 0, e, b, ds, h => by
    match e, h with
    | .forallE d bo, h =>
      simp only [Expr.stripPis, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rfl⟩
  | n + 1, e, b, ds, h => by
    match e, h with
    | .forallE d bo, h =>
      rw [Expr.stripPis] at h
      cases hb : bo.stripPis (n + 1) with
      | none => rw [hb] at h; exact absurd h (by simp)
      | some r =>
        obtain ⟨ds1, b1⟩ := r
        rw [hb] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨ds', e'⟩ := stripPis_last n hb
        refine ⟨d :: ds', ?_⟩
        rw [Expr.stripPis, e']; rfl

/-- The filter of a range at a place that passes. -/
theorem range_filter_at {p : Nat → Bool} {n q : Nat} (hq : q < n) (hp : p q = true) : ((List.range n).filter p)[((List.range q).filter p).length]? = some q := by
  obtain ⟨m, rfl⟩ : ∃ m, n = q + (m + 1) := ⟨n - q - 1, by omega⟩
  rw [List.range_add, List.filter_append, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.range_succ_eq_map, List.map_cons, List.filter_cons]
  simp [hp]

theorem range_filter_succ {p : Nat → Bool} (q : Nat) : ((List.range (q + 1)).filter p).length = ((List.range q).filter p).length + if p q = true then 1 else 0 := by
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : p q = true <;> simp [h]

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat}

/-- The rules of a recursor as con-leche installs them. -/
def RrR (f : Name → Option ConstantInfo) (P : BlockShape) (B : BlE) (rc : RcE) : Prop := ∀ i rl, rc.rules[i]? = some rl → ruleReadsB f (B.rsh rc).cvR rc.mi rc.rp i { rl with fire := recFire P (B.rsh rc) } = true

set_option maxHeartbeats 8000000 in
/-- **`ind_rec_reads`.** -/
theorem Kx.Phb.recReads {x : Kx V G g0 s} (h : x.Phb pl B ns) {F : Name → Nat → W} (hF : x.Im F) {f : Name → Option ConstantInfo} (hG : FndG G.env f) (hO : CtIn B f) {r : Nat} (hr : r < B.rcs.length) {P : BlockShape} (hPk : P.k = B.tys.length) :
    wp (Nm.l_ind_rec_reads C (nw r)) (x.Ret NoW fun _ _ _ => RrR f P B B.rcs[r]) X s := by
  have hR := h.tab.rc r hr
  obtain ⟨q1, q2, q3, q4, q5⟩ := hR.rpW
  have hni : B.rcs[r].ni < 2 ^ 30 := hR.ni.2
  have t8 := x.t8
  obtain ⟨r0, d1, d2, d3, d4⟩ := hR.ru
  have hrl : B.rcs[r].rules.length < 2 ^ 32 := by omega
  dsimp only [Nm.l_ind_rec_reads, Nm.s_ind_rec_reads]
  refine wp_ev d2 (wp_ite (fun k0 => wp_pure ⟨x, .refl _, fun i rl e => ?_⟩) fun _ => ?_)
  · have := (nwZ hrl).1 k0
    rw [List.length_eq_zero_iff.1 this] at e; exact absurd e (by simp)
  refine wp_ev hR.np.1 (wp_ev hR.mo.1 (wp_ev hR.mi.1 (wp_ev hR.np.1 (wp_ev hR.mo.1 (wp_ev hR.mi.1 (wp_ev hR.ni.1 ?_))))))
  rw [q1, show nw B.rcs[r].rp + nw B.rcs[r].ni - nw B.rcs[r].rp = nw B.rcs[r].ni by rw [← q1]; exact q2]
  -- the frame
  refine wp_retS (wp_call ((x.dec.room1 q3).imp (fun pre s1 ⟨x1, a1, a2, a3⟩ => ?_) fun _ _ _ q => wp_throw q))
  have a2 : pre.toNat = x.top := a2
  have l1 : x.Le x.top NoW x1 := x.le_dec.trans a1 (Nat.le_refl _)
  have a3 : x1.Buf pre B.rcs[r].rp := ⟨a3.1, a3.2.1, by have := a3.2.2; omega⟩
  obtain ⟨t, t1, t2⟩ := ((h.no l1).tab.rc r hr).ty
  refine wp_ev t1 (wp_popS (wp_call ((x1.dec.strip bdrPi (k := x.top) q3 ((x1.le_dec (k := 0) (Z := NoW)).den t2) (.inr ((x1.le_dec (k := 0) (Z := NoW)).buf a3)) (.inr (by omega))).imp (fun b s2 ⟨x2, b1, b2, b3⟩ => ?_) fun _ _ _ q => wp_throw q)))
  have l2 : x.Le x.top NoW x2 := (l1.trans x1.le_dec l1.top).trans b1 (Nat.le_refl _)
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun k1 => ?_
  obtain ⟨-, preL, rest, c1, c2, c3, c4⟩ := b3.resolve_left fun q => k1 q.1
  have c4 := c4 fun e => by have := a3.2.1; rw [e] at this; exact absurd this (by decide)
  have t82 := x2.t8
  refine wp_popS ?_
  rw [show nw B.rcs[r].ni + 2 = nw (B.rcs[r].ni + 2) from nwA _ 2, show nw B.rcs[r].ni + 1 = nw (B.rcs[r].ni + 1) from nwA _ 1]
  refine wp_call ((x2.dec.room (n := B.rcs[r].ni + 2) (by omega)).imp (fun dms s3 ⟨x3, e1, e2, e3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have e2 : dms.toNat = x2.top := e2
  have l23 : x2.Le x2.top NoW x3 := x2.le_dec.trans e1 (Nat.le_refl _)
  have e3 : x3.Buf dms (B.rcs[r].ni + 1) := ⟨e3.1, e3.2.1, by have := e3.2.2; omega⟩
  refine wp_popS (wp_seqS (wp_call ((x3.dec.strip bdrPi (k := x2.top) (n := B.rcs[r].ni + 1) (by omega) ((x3.le_dec (k := 0) (Z := NoW)).den (l23.den c3)) (.inr ((x3.le_dec (k := 0) (Z := NoW)).buf e3)) (.inr (by omega))).imp (fun b' s4 ⟨x4, f1, f2, f3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)))
  have l24 : x2.Le x2.top NoW x4 := (l23.trans x3.le_dec l23.top).trans f1 (Nat.le_refl _)
  have l4 := l2.trans l24 l2.top
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun k2 => ?_
  obtain ⟨-, doms, body, g1, g2, g3, g4⟩ := f3.resolve_left fun q => k2 q.1
  have g4 := g4 fun e => by have := e3.2.1; rw [e] at this; exact absurd this (by decide)
  -- the motive
  refine wp_seqS (x4.callR (x4.dec.fn ((x4.le_dec (k := 0) (Z := NoW)).den g3)) fun hb s5 x5 m5 tp5 _ d5 => wp_pure ?_)
  have d5 : x5.D hb _ := (m5 0 NoW).den d5
  have l5 := l4.trans (m5 x4.top NoW) l4.top
  obtain ⟨tg, bi, n1, n2, n3⟩ := x5.vBvar d5
  refine wp_ev n1 (wp_ite (fun _ => wp_throw (G.hE _ _)) fun k3 => ?_)
  obtain ⟨m, i1, rfl, i3⟩ := n3 (Classical.not_not.1 k3)
  refine wp_ev n2 ?_
  show wp (if nw B.rcs[r].rp + nw B.rcs[r].ni < nw m then _ else _) _ _ _
  have hmi : B.rcs[r].rp + B.rcs[r].ni < 2 ^ 32 := q4
  rw [nwA]
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun k4 => ?_
  have k4 : m ≤ B.rcs[r].rp + B.rcs[r].ni := Nat.le_of_not_lt fun q => k4 ((nw_ltI hmi i3).2 q)
  refine wp_ev n2 ?_
  have T5 : x5.Ts dms doms := (m5 x4.top NoW).ts g4 (Nat.le_refl _)
  obtain ⟨mj, j1, j2⟩ := T5.ld (j := B.rcs[r].ni) (by omega)
  rw [getDE (d := default)] at j2
  refine wp_ev j1 (wp_popS ?_)
  show wp (PM.call (Nm.l_xo_fn C mj) _ _) _ _ _
  obtain ⟨mot, hmot⟩ : ∃ mot, mot = B.rcs[r].rp + B.rcs[r].ni - m := ⟨_, rfl⟩
  have em : nw B.rcs[r].rp + nw B.rcs[r].ni - nw m = nw mot := by rw [nwA, nw_subI k4 hmi, hmot]
  -- the major premise
  refine x5.callR (x5.dec.fn ((x5.le_dec (k := 0) (Z := NoW)).den j2)) fun hd s6 x6 m6 tp6 _ d6 => ?_
  have d6 : x6.D hd _ := (m6 0 NoW).den d6
  obtain ⟨tg, _, us', o1, _, o3, o4⟩ := x6.vConst d6
  refine wp_ev o1 (wp_ite (fun _ => wp_throw (G.hE _ _)) fun k5 => ?_)
  obtain ⟨-, nc, us, u1, -, u2⟩ := o4.resolve_right fun q => q.1 (Classical.not_not.1 k5)
  have u2 : x6.Lz us' us := by obtain ⟨j, v1, -, v2, v3⟩ := u2; exact ⟨j, v1, v2, v3⟩
  have j26 := (m6 0 NoW).den j2
  refine wp_popS (x6.callR (x6.dec.nargs ((x6.le_dec (k := 0) (Z := NoW)).den j26)) fun na s7 x7 m7 tp7 _ e7 => ?_)
  subst e7
  have j27 := (m7 0 NoW).den j26
  have hal := x7.args_lt _ j27
  have hal' : ((doms.getD B.rcs[r].ni default).getAppArgs).length < 2 ^ 32 := by omega
  have l57 : x5.Le x5.top NoW x7 := (m6 _ _).trans (m7 x5.top _) (Nat.le_refl _)
  have l7 := l5.trans l57 l5.top
  have t87 := x7.t8
  generalize hAr : (doms.getD B.rcs[r].ni default).getAppArgs = Ar at hal hal'
  refine wp_popS (wp_call ((x7.dec.room1 hal').imp (fun p s8 ⟨x8, r1, r2, r3⟩ => ?_) fun _ _ _ q => wp_throw q))
  have r2 : p.toNat = x7.top := r2
  have l78 : x7.Le x7.top NoW x8 := x7.le_dec.trans r1 (Nat.le_refl _)
  have r3 : x8.Buf p Ar.length := ⟨r3.1, r3.2.1, by have := r3.2.2; omega⟩
  refine wp_popS (wp_seqS (wp_call ((x8.dec.args (k := x7.top) ((x8.le_dec (k := 0) (Z := NoW)).den (l78.den j27)) (by rw [hAr]; exact (x8.le_dec (k := 0) (Z := NoW)).buf r3) (by omega)).imp (fun _ s9 ⟨_, x9, v1, v2, v3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)))
  rw [hAr] at v3
  have l79 : x7.Le x7.top NoW x9 := (l78.trans x8.le_dec l78.top).trans v1 (Nat.le_refl _)
  have b9 : x9.Buf p Ar.length := v1.buf ((x8.le_dec (k := 0) (Z := NoW)).buf r3)
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun k6 => ?_
  have k6 : B.rcs[r].ni ≤ Ar.length := Nat.le_of_not_lt fun q => k6 ((nw_ltI hal' (by omega)).2 q)
  -- the parameters, moved out of the indices
  generalize hnp : Ar.length - B.rcs[r].ni = np
  have hS9 : x9.S0 := (l7.trans l79 l7.top).s0 (fun q => q) h.s0
  refine wp_seqI (fun vs s10 => ∃ y : Kx V G g0 s10, x7.Le x7.top NoW y ∧ vs = [p, nw np, hd, mj, nw mot, dms, hb, pre, nw B.rcs[r].ni, nw B.rcs[r].rp, nw B.rcs[r].rules.length, nw r] ∧ y.Ts p ((Ar.take np).map (Expr.dropVars B.rcs[r].ni))) ?_ ?_
  · refine wp_popS (wp_while (fun vs s10 => ∃ (y : Kx V G g0 s10) (j : Nat), vs = [nw j, p, nw np, hd, mj, nw mot, dms, hb, pre, nw B.rcs[r].ni, nw B.rcs[r].rp, nw B.rcs[r].rules.length, nw r] ∧ j ≤ np ∧ x7.Le x7.top NoW y ∧
      y.Fil p Ar.length (fun _ => True) (fun i => if i < j then (Ar.getD i (.sort .zero)).dropVars B.rcs[r].ni else Ar.getD i (.sort .zero))) ?_ ⟨x9, 0, ?_, Nat.zero_le _, l79, b9, fun j hj _ => ?_⟩)
    · rintro vs s10 ⟨y, j, rfl, hj, xy, hF'⟩
      refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
      · have hge : ¬ j < np := fun h => if1.1 q ((nw_ltI (by omega) (by omega)).2 h)
        refine ⟨y, xy, rfl, hF'.ts (by simp; omega) (fun _ _ => trivial) fun i hi => ?_⟩
        have hi' : i < np ∧ i < Ar.length := by simp at hi; omega
        rw [List.getElem_map, List.getElem_take, ite_eq_left (by omega), ← getDE hi'.2]
      · have hlt : j < np := Classical.byContradiction fun h => q (if1.2 fun h' => h ((nw_ltI (by omega) (by omega)).1 h'))
        have hF1 := hF'.move (y.le_dec (Z := NoW)) (Nat.le_refl _)
        obtain ⟨w, w1, -, w3⟩ := hF1.2 j (by omega) trivial
        refine wp_ev w1 (wp_popS ?_)
        show wp (PM.call (Fd C Nm.prog (nm [105, 120, 95, 100, 114, 111, 112, 95, 118, 97, 114, 115]) [w, nw B.rcs[r].ni]) _ _) _ _ _
        rw [Fd_ix_dropv2 G.hctx]
        have y0 : y.dec.S0 := ((l7.trans xy l7.top).trans (y.le_dec (Z := NoW)) (Nat.le_trans l7.top xy.top)).s0 (fun q => q) h.s0
        refine y.dec.call (y.dec.dec.dropVars ((y.dec.le_dec (k := 0) (Z := NoW)).s0 (fun q => q) y0) (by omega) ((y.dec.le_dec (k := 0) (Z := NoW)).den w3)) fun w2 s11 z yz d2 => ?_
        have d2 : z.D w2 _ := d2
        simp only [Nat.lt_irrefl, ite_false] at d2
        have hF3 : z.Fil p Ar.length (fun i => i ≠ j) (fun i => if i < j + 1 then (Ar.getD i (.sort .zero)).dropVars B.rcs[r].ni else Ar.getD i (.sort .zero)) := (hF1.move yz (Nat.le_refl _)).re fun i _ hi => ⟨trivial, by
          by_cases c : i < j
          · rw [ite_eq_left c, ite_eq_left (by omega)]
          · rw [ite_eq_right c, ite_eq_right (by omega)]⟩
        obtain ⟨m', m1, -, u, u1, u2, u3⟩ := hF3.put (j := j) (by omega) (w := w2) (by show z.D w2 (if j < j + 1 then _ else _); rw [ite_eq_left (Nat.lt_succ_self _)]; exact d2) (Z := NoW)
        refine wp_upd (m := m') m1 (wp_pure ⟨u, j + 1, ?_, hlt, ((xy.trans y.le_dec xy.top).trans yz xy.top).trans (u1.mono (by omega) fun _ h => h) (Nat.le_refl _), u3.re fun i _ _ => ⟨by omega, rfl⟩⟩)
        show (nw j + nw 1) :: _ = _
        rw [nwA]
    · show 0 :: List.set [p, nw Ar.length, hd, mj, nw B.rcs[r].rp + nw B.rcs[r].ni - nw m, dms, hb, pre, nw B.rcs[r].ni, nw B.rcs[r].rp, nw B.rcs[r].rules.length, nw r] 1 (nw Ar.length - nw B.rcs[r].ni) = _
      rw [em, nw_subI k6 hal', hnp]; rfl
    · obtain ⟨w, w1, w2⟩ := v3.ld hj
      exact ⟨w, w1, (x9.args_lt _ w2).2, by simp only [Nat.not_lt_zero, ite_false]; rw [← getDE hj]; exact w2⟩
  rintro vs s10 ⟨x10, l710, rfl, T10⟩
  have hps : ((Ar.take np).map (Expr.dropVars B.rcs[r].ni)).length = np := by simp; omega
  have l10 := l7.trans l710 l7.top
  have l210 : x2.Le x2.top NoW x10 := ((l24.trans (m5 x4.top NoW) l24.top).trans l57 ((l24.trans (m5 x4.top NoW) l24.top).top)).trans l710 (((l24.trans (m5 x4.top NoW) l24.top).trans l57 ((l24.trans (m5 x4.top NoW) l24.top).top)).top)
  have P10 : x10.Ts pre preL := l210.ts c4 (Nat.le_refl _)
  have U10 : x10.Lz us' us := l710.lz ((m7 0 NoW).lz u2)
  have D10 : x10.D hd (.const nc us) := l710.den ((m7 0 NoW).den (u1 ▸ d6))
  -- the minor premises
  have hpl : preL.length = B.rcs[r].rp := c2
  have hmots : mot < 2 ^ 32 := by omega
  let Good (i : Nat) : Prop := ∀ (hi : i < B.rcs[r].rules.length), ∃ q, (minorsOf preL mot)[i]? = some q ∧ RlR f (B.tgt B.rcs[r] < B.tys.length) B.rcs[r].ty B.rcs[r].rp B.rcs[r].ni B.rcs[r].rules[i].ctor B.rcs[r].rules[i].nfields (preL.getD q default) (B.rcs[r].rp - q) us ((Ar.take np).map (Expr.dropVars B.rcs[r].ni))
  refine wp_popS (wp_seqI (fun vs s11 => ∃ (y : Kx V G g0 s11) (i q : Nat), x.Le x.top NoW y ∧ vs = [nw i, nw q, p, nw np, hd, mj, nw mot, dms, hb, pre, nw B.rcs[r].ni, nw B.rcs[r].rp, nw B.rcs[r].rules.length, nw r] ∧ i ≤ B.rcs[r].rules.length ∧ ∀ i', i' < i → Good i') ?_ ?_)
  · refine wp_while (fun vs s11 => ∃ (y : Kx V G g0 s11) (i q : Nat), vs = [nw i, nw q, p, nw np, hd, mj, nw mot, dms, hb, pre, nw B.rcs[r].ni, nw B.rcs[r].rp, nw B.rcs[r].rules.length, nw r] ∧ x10.Le x10.top NoW y ∧ q ≤ B.rcs[r].rp ∧ i ≤ B.rcs[r].rules.length ∧
      (i < B.rcs[r].rules.length → i = ((List.range q).filter fun q => isMin (preL.getD q default) q mot).length) ∧ ∀ i', i' < i → Good i') ?_ ⟨x10, 0, 0, rfl, .refl _, Nat.zero_le _, Nat.zero_le _, fun _ => rfl, fun _ q => absurd q (Nat.not_lt_zero _)⟩
    rintro vs s11 ⟨y, i, q, rfl, xy, hq, hi, hI, hJ⟩
    refine ⟨_, rfl, fun z => ⟨y, i, q, l10.trans xy l10.top, rfl, hi, hJ⟩, fun z => ?_⟩
    have hlt : q < B.rcs[r].rp := Classical.byContradiction fun h => z (if1.2 fun h' => h ((nw_ltI (by omega) q3).1 h'))
    have xy1 : x10.Le x10.top NoW y.dec := xy.trans y.le_dec xy.top
    obtain ⟨d, w1, w2⟩ := (xy1.ts P10 (Nat.le_refl _)).ld (j := q) (by omega)
    rw [getDE (d := default)] at w2
    refine wp_ev w1 (wp_popS (y.dec.callR (y.dec.dec.isMinor ((y.dec.le_dec (k := 0) (Z := NoW)).den w2) (q := q) (mot := mot) (by omega) hmots) fun w s12 y1 m1 _ _ e1 => ?_))
    have xy2 : x10.Le x10.top NoW y1 := xy1.trans (m1 _ _) xy1.top
    have w2 := (m1 0 NoW).den w2
    have go : ∀ {s13 : St σ} (u : Kx V G g0 s13) (i' : Nat), x10.Le x10.top NoW u → i' ≤ B.rcs[r].rules.length → (i' < B.rcs[r].rules.length → i' = ((List.range (q + 1)).filter fun q => isMin (preL.getD q default) q mot).length) → (∀ j, j < i' → Good j) →
        ∃ (y : Kx V G g0 s13) (i q' : Nat), [nw i', nw q + 1, p, nw np, hd, mj, nw mot, dms, hb, pre, nw B.rcs[r].ni, nw B.rcs[r].rp, nw B.rcs[r].rules.length, nw r] = [nw i, nw q', p, nw np, hd, mj, nw mot, dms, hb, pre, nw B.rcs[r].ni, nw B.rcs[r].rp, nw B.rcs[r].rules.length, nw r] ∧ x10.Le x10.top NoW y ∧
          q' ≤ B.rcs[r].rp ∧ i ≤ B.rcs[r].rules.length ∧ (i < B.rcs[r].rules.length → i = ((List.range q').filter fun q => isMin (preL.getD q default) q mot).length) ∧ ∀ i', i' < i → Good i' :=
      fun u i' a b c d => ⟨u, i', q + 1, by rw [show nw q + 1 = nw (q + 1) from nwA q 1], a, hlt, b, c, d⟩
    refine wp_popS (wp_seqS (wp_ite (fun j1 => wp_pure (wp_pure ?_)) fun j1 => wp_ite (fun j2 => ?_) fun j2 => wp_pure (wp_pure ?_)))
    · have hf : ¬ isMin (preL.getD q default) q mot = true := fun q => (e1.2 q) j1
      exact go y1 i xy2 hi (fun q => by rw [range_filter_succ, ite_eq_right hf]; exact hI q) hJ
    · have hm := e1.1 j1
      have hi1 : i < B.rcs[r].rules.length := (nw_ltI (by omega) hrl).1 j2
      have lx := l10.trans xy2 l10.top
      have h1 := h.no lx
      obtain ⟨r1, z1, -, z3, z4⟩ := (h1.tab.rc r hr).ru
      obtain ⟨tg', _, b', _, _, o5, o6⟩ := y1.vConst (xy2.den D10)
      have hb' : y1.Lz b' us := by
        rcases o6 with ⟨-, n', us1, e3, -, j', v1, -, v2, v3⟩ | ⟨-, o6⟩
        · injection e3 with _ e3; exact ⟨j', v1, v2, v3.trans e3.symm⟩
        · exact absurd rfl (o6 nc us)
      refine wp_ev z1 (wp_ev o5 ?_)
      show wp (PM.call (Fd C Nm.prog (nm [105, 110, 100, 95, 114, 117, 108, 101, 95, 114, 101, 97, 100, 115]) [nw r, 292074553344 + (nw r1 + nw i) <<< (4 : Nat), d, nw B.rcs[r].rp - nw q, b', p, nw np]) _ _) _ _ _
      rw [Fd_ind_rule_reads G.hctx, nwA, nw_subI (Nat.le_of_lt hlt) q3]
      have key := (h1.no (y1.le_dec (k := 0) (Z := NoW))).ruleReads ((y1.le_dec (k := 0) (Z := NoW)).im (lx.im hF fun _ q => q.elim) fun _ q => q.elim) hG hO hr (k := r1 + i) (by omega) ((z4 i hi1).no (by omega) (y1.le_dec (k := 0) (Z := NoW)))
        ((y1.le_dec (k := 0) (Z := NoW)).den w2) (lift := B.rcs[r].rp - q) (by omega) ((y1.le_dec (k := 0) (Z := NoW)).lz hb') ((y1.le_dec (Z := NoW)).ts (xy2.ts T10 (Nat.le_refl _)) (Nat.le_refl _)) (by rw [hps]; omega) (by rw [hps]; omega)
      rw [hps] at key
      refine y1.call key fun w5 s13 y2 m2 hw => wp_ite (fun _ => wp_throw (G.hE _ _)) fun j3 => wp_pure (wp_pure ?_)
      have xy3 := xy2.trans m2 xy2.top
      have hg := go y2 (i + 1) xy3 hi1 (fun _ => by rw [range_filter_succ, ite_eq_left hm, ← hI hi1]) fun j hj => by
        by_cases c : j < i
        · exact hJ j c
        · obtain rfl : j = i := by omega
          intro _
          refine ⟨q, ?_, hw j3⟩
          rw [minorsOf_eq, hI hi1, hpl]
          exact range_filter_at (p := fun q => isMin (preL.getD q default) q mot) hlt hm
      rw [← nwA] at hg
      exact hg
    · exact go y1 i xy2 hi (fun q => absurd ((nw_ltI (by omega) hrl).2 q) j2) hJ
  · rintro vs s11 ⟨y, i, q, hy, rfl, hi, hJ⟩
    refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun j => wp_pure ⟨y, hy, fun i' rl e => ?_⟩
    have hge : ¬ i < B.rcs[r].rules.length := fun q => j ((nw_ltI (by omega) hrl).2 q)
    obtain ⟨hi', e⟩ := List.getElem?_eq_some_iff.1 e
    subst e
    obtain ⟨q', a1, a2⟩ := hJ i' (by omega) hi'
    have eps : (Ar.take np).map (Expr.dropVars B.rcs[r].ni) = ((doms.getD (B.rcs[r].mi - B.rcs[r].rp) default).getAppArgs.take ((doms.getD (B.rcs[r].mi - B.rcs[r].rp) default).getAppArgs.length - (B.rcs[r].mi - B.rcs[r].rp))).map (Expr.dropVars (B.rcs[r].mi - B.rcs[r].rp)) := by
      rw [q5, hAr, hnp]
    refine RlR.reads (cv := (B.rsh B.rcs[r]).cvR) (rl := { B.rcs[r].rules[i'] with fire := recFire P (B.rsh B.rcs[r]) }) (plain := B.tgt B.rcs[r] < B.tys.length) (pre := preL) (doms := doms) (body := body) (nc := nc) (us := us) (q := q') (k := m) (by rw [q5]; exact a2) ?_ i1 ?_ ?_ (Nat.le_add_right _ _) eps ?_
    · unfold iotaFrame
      show (B.rcs[r].ty.stripPis B.rcs[r].rp).bind _ = _
      rw [c1, Option.bind_some, q5]; dsimp only; rw [g1]; rfl
    · rw [q5, ← hmot]; exact a1
    · rw [q5]; exact u1
    · by_cases hp : B.tgt B.rcs[r] < B.tys.length
      · exact .inl ⟨hp, by show recFire P (B.rsh B.rcs[r]) = _; unfold recFire; exact ite_eq_left (by rw [hPk]; exact hp)⟩
      · refine .inr ⟨hp, ?_⟩
        show recFire P (B.rsh B.rcs[r]) = _
        obtain ⟨ds', e'⟩ := stripPis_last _ g1
        have e2 := stripPis_append _ c1 e'
        unfold recFire
        rw [ite_eq_right (by rw [hPk]; exact hp)]
        show (match B.rcs[r].ty.stripPis B.rcs[r].mi with | some (_, .forallE dom _) => _ | _ => _) = _
        rw [show B.rcs[r].mi = B.rcs[r].rp + B.rcs[r].ni from rfl, e2]
        dsimp only
        rw [u1]
        show RecRuleFire.nested us (((doms.getD B.rcs[r].ni default).getAppArgs.take ((doms.getD B.rcs[r].ni default).getAppArgs.length - (B.rcs[r].mi - B.rcs[r].rp))).map (Expr.dropVars (B.rcs[r].mi - B.rcs[r].rp))) = _
        rw [q5, hAr, hnp]
end
end ConPanqueque.Lift.Front
