import ConPanqueque.Lift.Checker.BkJd

/-!
# a recursive field at a recorded node

**`Kx.erEv`** (`ind_erased_eq`: two lists of terms are the same up to the annotations of the variables), **`Kx.k53`** (`ind_k53` accepts only if `targetK53` does).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem Fd_ind_erased_eq (hctx : CtxOK C Nm.prog Nm.exns) (a b c : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 101, 114, 97, 115, 101, 100, 95, 101, 113]) [a, b, c] = Nm.l_ind_erased_eq C a b c := by unfold Fd; rw [Nm.F_ind_erased_eq hctx]; rfl
theorem Fd_ind_k53 (hctx : CtxOK C Nm.prog Nm.exns) (a b c d e : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 107, 53, 51]) [a, b, c, d, e] = Nm.l_ind_k53 C a b c d e := by unfold Fd; rw [Nm.F_ind_k53 hctx]; rfl
theorem Fd_ix_erase' (hctx : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [105, 120, 95, 101, 114, 97, 115, 101]) [a] = Nm.l_ix_erase C a := by unfold Fd; rw [Nm.F_ix_erase hctx]; rfl

theorem erTy (t : Expr) : t.eraseFVarTys = t.replaceFVars eraF := rfl

/-- Some of the first `i` terms has a name of `names`. -/
def anyNO (names : List Name) (as : List Expr) (i : Nat) : Bool := (as.take i).any (·.nestOcc names 0 0)

theorem anyNO_succ {names : List Name} {as : List Expr} {i : Nat} (hi : i < as.length) : anyNO names as (i + 1) = (anyNO names as i || as[i].nestOcc names 0 0) := by
  unfold anyNO
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.any_append]
  simp

theorem occ_app {names : List Name} {lo hi : Nat} : ∀ (as : List Expr) (f : Expr), (f.mkAppN as).nestOcc names lo hi = (f.nestOcc names lo hi || as.any (·.nestOcc names lo hi))
  | [], f => (Bool.or_false _).symm
  | a :: as, f => by
    show ((Expr.app f a).mkAppN as).nestOcc names lo hi = _
    rw [occ_app as, List.any_cons, ← Bool.or_assoc]; rfl

theorem contains_posW {names : List Name} {n : Name} (h : posW (names.findIdx? (· == n)) ≠ 0) : names.contains n = true := by
  obtain ⟨j, hj, -⟩ := posW_some h
  obtain ⟨h1, h2, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hj
  exact List.contains_iff_mem.2 (beq_iff_eq.1 h2 ▸ List.getElem_mem h1)

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

theorem Kx.Ts.take {x : Kx V G g0 s} {q : W} {ts : List Expr} (h : x.Ts q ts) (n : Nat) : x.Ts q (ts.take n) := by
  obtain ⟨ws, h1, h3, h4⟩ := h
  have hl : (ws.take n).length = min n ws.length := List.length_take
  refine ⟨ws.take n, fun j hj => ?_, by rw [List.length_take, List.length_take, h3], fun j hj hj' => ?_⟩
  · obtain ⟨⟨a1, a2, a3⟩, a4⟩ := h1 j (by omega)
    exact ⟨⟨a1, a2, by omega⟩, by rw [List.getElem_take]; exact a4⟩
  · rw [List.getElem_take, List.getElem_take]; exact h4 _ _ _

/-- An array below the bound of a step stays. -/
theorem Kx.Le.tsB {k : Nat} {Z : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Le k Z y) {p : W} {ts : List Expr} (hd : x.Ts p ts) (hb : p.toNat + 4 * ts.length ≤ k) : y.Ts p ts := by
  obtain ⟨ws, h1, h2⟩ := hd
  refine ⟨ws, fun j hj => ?_, h.dens h2⟩
  obtain ⟨⟨a1, a2, a3⟩, a4⟩ := h1 j hj
  have hx := x.th
  have e := ad4_toNat (p := p) (i := j) (by omega)
  have l := h2.1
  have e8 := align8_toNat (ad4 p j)
  exact ⟨⟨a1, a2, Nat.le_trans a3 h.top⟩, (ld32_congr (by omega) (h.ar _ (by unfold Arn; omega) (by omega))).trans a4⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **`ind_erased_eq`.** -/
theorem Kx.erEv (x : Kx V G g0 s) (hS : x.S0) {a b : W} {as bs : List Expr} (ha : x.Ts a as) (hb : x.Ts b bs) (hl : as.length = bs.length) (hn : as.length < 2 ^ 32) :
    wp (Nm.l_ind_erased_eq C a b (nw as.length)) (fun w s' => ∃ y : Kx V G g0 s', x.Le x.top NoW y ∧ (w ≠ 0 → as.map Expr.eraseFVarTys = bs.map Expr.eraseFVarTys)) X s := by
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  dsimp only [Nm.l_ind_erased_eq, Nm.s_ind_erased_eq]
  refine wp_retS (wp_seqS ?_)
  refine wp_count (a := 0) (b := 3) (n := as.length) hn (fun i vs s5 => i ≤ as.length ∧ vs = [nw i, a, b, nw as.length] ∧ (∃ y : Kx V G g0 s5, x.Le x.top NoW y) ∧ (as.take i).map Expr.eraseFVarTys = (bs.take i).map Expr.eraseFVarTys)
    (fun i vs s2 ⟨h, e, _⟩ => by subst e; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, ⟨x, .refl _⟩, by rw [List.take_zero, List.take_zero]⟩
  rotate_left
  · rintro vs s5 ⟨-, rfl, ⟨y, y1⟩, y2⟩
    rw [List.take_length, hl, List.take_length] at y2
    exact wp_pure ⟨y, y1, fun _ => y2⟩
  rintro i vs s5 hi ⟨-, rfl, ⟨y, y1⟩, y2⟩
  have xd := y1.trans (y.le_dec (k := y.top) (Z := NoW)) y1.top
  have hi' : i < bs.length := hl ▸ hi
  obtain ⟨v, v1, v2⟩ := (xd.ts ha (Nat.le_refl _)).ld hi
  obtain ⟨u, u1, u2⟩ := (xd.ts hb (Nat.le_refl _)).ld hi'
  have hk : as[i].eraseFVarTys = bs[i].eraseFVarTys → (as.take (i + 1)).map Expr.eraseFVarTys = (bs.take (i + 1)).map Expr.eraseFVarTys := fun e => by
    rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', List.map_append, List.map_append, y2]
    exact congrArg (_ ++ [·]) e
  refine wp_ev v1 (wp_ev u1 (wp_popS (wp_seqS (wp_ite (fun hne => ?_) fun heq => wp_pure ?_))))
  rotate_left
  · obtain rfl := Classical.not_not.1 heq
    show wp _ _ _ _
    exact wp_pure ⟨hi, by rw [← e1]; rfl, ⟨y.dec, xd⟩, hk (congrArg _ (Bst.D.uniq u2 v2))⟩
  rw [Fd_ix_erase' G.hctx]
  refine wp_seqS (y.dec.call (Z := NoW) (Φ := IsN as[i].eraseFVarTys) (y.dec.dec.erase ((y.dec.le_dec (k := 0) (Z := NoW)).den v2) (((y1.trans (y.le_dec (k := y.top) (Z := NoW)) y1.top).trans (y.dec.le_dec (k := y.dec.top) (Z := NoW)) xd.top).s0 (fun h => h) hS)) fun w1 s6 z z1 hw1 => wp_pure ?_)
  show wp _ _ _ _
  dsimp only [popQ, seqQ, List.tail]
  rw [Fd_ix_erase' G.hctx]
  have xz := xd.trans z1 xd.top
  refine wp_seqS (z.call (Z := NoW) (Φ := IsN bs[i].eraseFVarTys) (z.dec.erase ((z.le_dec (k := 0) (Z := NoW)).den (z1.den u2)) ((xz.trans (z.le_dec (k := z.top) (Z := NoW)) xz.top).s0 (fun h => h) hS)) fun w2 s7 o o1 hw2 => wp_pure ?_)
  show wp _ _ _ _
  refine wp_ite (fun _ => wp_pure ⟨o, xz.trans o1 xz.top, fun h => absurd rfl h⟩) fun heq => wp_pure ?_
  have heq : w1 = w2 := Classical.not_not.1 heq
  subst heq
  show wp _ _ _ _
  exact wp_pure ⟨hi, by rw [← e1]; rfl, ⟨o, xz.trans o1 xz.top⟩, hk (Bst.D.uniq (show o.D w1 _ from hw2) (o1.den (show z.D w1 _ from hw1)))⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **The occurrence** in the arguments before `m`. -/
theorem Kx.occLoop (x : Kx V G g0 s) {names : List Name} {p q w0 : W} {as : List Expr} {m : Nat} (hm : m ≤ as.length) (hm2 : m < 2 ^ 32) (hT : x.Ts q as) (hp : s.mem 292057776272 = p) (hp2 : x.Nm0 p names) (hk : s.mem 292057776128 = nw names.length) {l : List W} {Q : SR → St σ → Prop}
    (hQ : ∀ s2 (y : Kx V G g0 s2) w, x.Le x.top NoW y → (w ≠ 0 → w0 ≠ 0 ∨ anyNO names as m = true) → Q (.norm (nw m :: w :: nw m :: l)) s2) (h1 : l.getD 1 0 = q) :
    wp (PM.while (fun x1 x2 => some (if x1.getD 0 0 < x1.getD 2 0 then 1 else 0)) (fun x => (if x.getD 1 0 = 0 then PM.ev (fun s => ld32 C s.mem (x.getD 4 0 + x.getD 0 0 <<< (2 : Nat))) fun y => PM.ev (fun s => ld64 C s.mem 292057776272) fun y_1 => PM.ev (fun s => ld64 C s.mem 292057776128) fun y_2 =>
      (Fd C Nm.prog (nm [120, 111, 95, 110, 101, 115, 116, 95, 111, 99, 99]) [y, y_1, y_2, 0, 0]).call (fun w => PM.pure (SR.norm (x.set 1 w))) PM.throw else PM.pure (SR.norm x)).seqS fun x => PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1)))) (0 :: w0 :: nw m :: l)) Q X s := by
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  have aux : ∀ i w, ((nw i :: w :: nw m :: l) : List W).getD 4 0 = q := fun i w => h1
  refine wp_count (a := 0) (b := 2) (n := m) hm2 (fun i vs s5 => i ≤ m ∧ ∃ w, vs = nw i :: w :: nw m :: l ∧ (∃ y : Kx V G g0 s5, x.Le x.top NoW y) ∧ (w ≠ 0 → w0 ≠ 0 ∨ anyNO names as i = true))
    (fun i vs s2 ⟨h, w, e, _⟩ => by subst e; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, w0, rfl, ⟨x, .refl _⟩, .inl⟩
  rotate_left
  · rintro vs s5 ⟨-, w, rfl, ⟨y, y1⟩, y2⟩
    exact hQ _ y w y1 y2
  rintro i vs s5 hi ⟨-, w, rfl, ⟨y, y1⟩, y2⟩
  have hia : i < as.length := by omega
  have xd := y1.trans (y.le_dec (k := y.top) (Z := NoW)) y1.top
  refine wp_seqS (wp_ite (fun hw => ?_) fun hw => wp_pure ?_)
  rotate_left
  · show wp _ _ _ _
    refine wp_pure ⟨hi, w, by rw [← e1]; rfl, ⟨y.dec, xd⟩, fun h => ?_⟩
    rw [anyNO_succ hia, Bool.or_eq_true]
    exact (y2 h).imp_right .inl
  obtain ⟨v, v1, v2⟩ := (xd.ts hT (Nat.le_refl _)).ld hia
  refine wp_ev (a := v) (by rw [aux]; exact v1) ?_
  refine wp_ev (a := p) ((y.dec.dm _ _ (by decide)).trans (congrArg some ((xd.ps _ (by unfold Pst; decide) id).trans hp))) ?_
  refine wp_ev (a := nw names.length) ((y.dec.dm _ _ (by decide)).trans (congrArg some ((xd.ps _ (by unfold Pst; decide) id).trans hk))) ?_
  rw [Fd_xo_nest_occ G.hctx]
  have xdd := xd.trans (y.dec.le_dec (k := y.dec.top) (Z := NoW)) xd.top
  refine wp_call ((y.dec.dec.nestOccW (names := names) (lo := 0) (hi := 0) (by decide) (Nat.le_refl _) (by decide) ((y.dec.le_dec (k := 0) (Z := NoW)).den v2) (xdd.nm0 hp2 (Nat.le_refl _))).imp (fun w' s6 ⟨hw', z, z1, _⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  show wp _ _ _ _
  refine wp_pure ⟨hi, w', by rw [← e1]; rfl, ⟨z, xdd.trans (z1 _) xdd.top⟩, fun h => .inr ?_⟩
  rw [anyNO_succ hia, Bool.or_eq_true]
  rw [hw'] at h
  exact .inr ((Bool.not_eq_false _).mp fun q => h (obw0.2 q))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
/-- **`ind_k53`.** -/
theorem Kx.k53 (x : Kx V G g0 s) (hS : x.S0) {names : List Name} (him : x.Mem names) {pn : W} (hp : s.mem 292057776272 = pn) (hp2 : x.Nm0 pn names) (hk : s.mem 292057776128 = nw names.length)
    {hi n : Nat} {Ms : List TargetMajor} {js : List Nat} (hM : x.MsT (s.mem 292057776472) hi n Ms js) {c : Nat} (hc : c < Ms.length)
    {tv : List Expr} (hT : x.Ts (s.mem 292057776280) tv) (hB : x.Buf (s.mem 292057776280) tv.length) (hn : s.mem 292057776168 = nw tv.length) (hv : tv.length < 2 ^ 32)
    {a b e : W} {tele : List Expr} {maj f : Expr} (h1 : x.Ts a tele) (hl : tele.length < 2 ^ 32) (h2 : x.D b maj) (h3 : x.D e f) :
    wp (Nm.l_ind_k53 C (nw c) a (nw tele.length) b e) (fun w s' => ∃ y : Kx V G g0 s', x.Le x.top NoW y ∧ (w ≠ 0 → ∀ (ops : CheckerOps CheckM) (env : Env) (p : BlockShape) (fts : List Expr) (Mc : TargetMajor), p.memberNames = names → Mc.pfvs = tv → Mc.nPc = Ms[c].nPc → Mc.lvls = Ms[c].lvls → Mc.ds = Ms[c].ds →
      targetK53 ops env p fts Mc tele maj f = .ok true)) X s := by
  dsimp only [Nm.l_ind_k53, Nm.s_ind_k53]
  have hx := x.th
  have x8 := x.t8
  have hMl : Ms.length < 2 ^ 32 := by have := hM.2.2.1; have := hM.2.2.2.1; omega
  -- a state later than `x` at which only the arena grew
  refine wp_retS (wp_call ((x.dec.room1 (n := tele.length) hl).imp (fun q s1 ⟨y1, a1, a2, a3⟩ => wp_popS ?_) fun _ _ _ q => wp_throw q))
  have l1 : x.Le x.top NoW y1 := x.le_dec.trans a1 (Nat.le_refl _)
  have a2 : q.toNat = x.top := a2
  refine wp_call ((y1.dec.strip bdrPi hl ((y1.le_dec (k := 0) (Z := NoW)).den (l1.den h3)) (.inr ⟨a3.1, a3.2.1, by have := a3.2.2; show _ ≤ y1.top; omega⟩) (k := x.top) (.inr (by omega))).imp (fun w s2 ⟨y2, b1, b2, b3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have l2 : x.Le x.top NoW y2 := (l1.trans ((y1.le_dec (k := x.top) (Z := NoW)).trans b1 (Nat.le_refl _)) (Nat.le_refl _))
  have b2 : y2.top = y1.top := b2
  refine wp_ite (fun w0 => wp_pure ⟨y2, l2, fun h => absurd rfl h⟩) fun w0 => wp_popS ?_
  obtain ⟨-, teleW, leafW, r1, r2, r3, r4⟩ := b3.resolve_left fun h => w0 h.1
  have r4 := r4 fun h => by have := congrArg BitVec.toNat h; rw [a2] at this; have : (0 : W).toNat = 0 := rfl; have := a3.2.1; omega
  rw [Fd_ind_erased_eq G.hctx]
  have l2d := l2.trans (y2.le_dec (k := x.top) (Z := NoW)) (Nat.le_refl _)
  refine wp_call ((r2 ▸ y2.dec.erEv (l2d.s0 (fun h => h) hS) ((y2.le_dec (k := y2.top) (Z := NoW)).ts r4 (Nat.le_refl _)) (l2d.ts h1 (Nat.le_refl _)) r2 (by omega)).imp (fun w1 s3 ⟨y3, c1, c2⟩ => ?_) fun _ _ _ q => wp_throw q)
  have l3 : x.Le x.top NoW y3 := l2d.trans (c1.mono l2d.top fun _ h => h) (Nat.le_refl _)
  refine wp_ite (fun w0 => wp_pure ⟨y3, l3, fun h => absurd rfl h⟩) fun w0 => wp_popS ?_
  have c2 := c2 w0
  have d1 : y3.D w leafW := c1.den ((y2.le_dec (k := 0) (Z := NoW)).den r3)
  refine y3.callR (y3.dec.fn ((y3.le_dec (k := 0) (Z := NoW)).den d1)) fun f1 s4 y4 e1 e2 e3 d2 => wp_popS ?_
  have d2 : y3.D f1 leafW.getAppFn := d2
  have l4 := l3.trans (e1 x.top NoW) (Nat.le_refl _)
  refine y4.callR (y4.dec.fn ((y4.le_dec (k := 0) (Z := NoW)).den (l4.den h2))) fun f2 s5 y5 f1' f2' f3' d3 => ?_
  have d3 : y4.D f2 maj.getAppFn := d3
  have l5 := l4.trans (f1' x.top NoW) (Nat.le_refl _)
  have d1 := (f1' 0 NoW).den ((e1 0 NoW).den d1)
  have d2 := (f1' 0 NoW).den ((e1 0 NoW).den d2)
  obtain ⟨tg, w0a, w0b, g1, g2, g3, g4⟩ := y5.vConst d2
  obtain ⟨tg', w0a', w0b', g1', g2', g3', g4'⟩ := y5.vConst ((f1' 0 NoW).den d3)
  refine wp_ev (by exact g1) (wp_ite (fun _ => wp_pure ⟨y5, l5, fun h => absurd rfl h⟩) fun ht => wp_ev (by exact g1') (wp_ite (fun _ => wp_pure ⟨y5, l5, fun h => absurd rfl h⟩) fun ht' => ?_))
  obtain ⟨-, I, us', i1, i2, j, i3, i4, i5, i6⟩ := g4.resolve_right fun h => h.1 (Classical.not_not.1 ht)
  obtain ⟨-, I2, us2, i1', i2', -⟩ := g4'.resolve_right fun h => h.1 (Classical.not_not.1 ht')
  refine wp_ev (by exact g2) (wp_ev (by exact g2') (wp_ite (fun _ => wp_pure ⟨y5, l5, fun h => absurd rfl h⟩) fun hne => wp_popS ?_))
  obtain rfl : I = I2 := (y5.nm_iff i2 i2').1 (Classical.not_not.1 hne)
  refine y5.callR (y5.dec.nargs ((y5.le_dec (k := 0) (Z := NoW)).den d1)) fun n1 s6 y6 k1 k2 k3 k4 => wp_popS ?_
  subst k4
  have l6 := l5.trans (k1 x.top NoW) (Nat.le_refl _)
  have d1 := (k1 0 NoW).den d1
  have d2 := (k1 0 NoW).den d2
  refine y6.callR (y6.dec.nargs ((y6.le_dec (k := 0) (Z := NoW)).den (l6.den h2))) fun n2 s7 y7 m1 m2 m3 m4 => ?_
  subst m4
  have l7 := l6.trans (m1 x.top NoW) (Nat.le_refl _)
  have d1 := (m1 0 NoW).den d1
  have d2 := (m1 0 NoW).den d2
  have hc1 : leafW.getAppArgs.length < 2 ^ 32 := by have := y7.args_lt _ d1; omega
  have hc2 : maj.getAppArgs.length < 2 ^ 32 := by have := y7.args_lt _ (l7.den h2); omega
  refine wp_ite (fun _ => wp_pure ⟨y7, l7, fun h => absurd rfl h⟩) fun hne => ?_
  have hlen : leafW.getAppArgs.length = maj.getAppArgs.length := nw_inj hc1 hc2 (Classical.not_not.1 hne)
  clear hne g1 g2 g1' g2' g3 g3' g4' e1 e2 e3 f1' f2' f3' k1 k2 k3 m1 m2 m3 b1 b2 b3 r4 c1 a1 a2 a3
  obtain ⟨t1, -⟩ := hM.wd l7 (Nat.le_refl _) hc
  obtain ⟨-, ⟨lw, u1, u2⟩, ⟨-, u3⟩, ⟨u4, u5⟩, ⟨u6, u7⟩, -⟩ := hM.2.2.2.2.2 c hc
  generalize hL : leafW.getAppArgs = L at *
  generalize hA : maj.getAppArgs = A at *
  generalize hnp : Ms[c].nPc = np at *
  have own : ∀ {s2 : St σ} {y : Kx V G g0 s2}, x.Le x.top NoW y → ∀ q : W, 292057776128 ≤ q.toNat ∧ q.toNat < 292057776696 ∧ q.toNat % 8 = 0 → ld64 C s2.mem q = some (s.mem q) := fun l q h => (Kx.dm ‹_› _ _ ⟨h.1, by omega, h.2.2⟩).trans (congrArg some (l.ps _ (by unfold Pst; omega) id))
  refine wp_ev (own l7 292057776472 (by decide)) (wp_ev ((t1 20 (by decide) (by decide)).trans u6) (wp_popS ?_))
  have t8 := y7.t8
  refine wp_call ((y7.dec.room1 (n := L.length) hc1).imp (fun q7 s8 ⟨y8, a1, a2, a3⟩ => wp_popS ?_) fun _ _ _ q => wp_throw q)
  have a2 : q7.toNat = y7.top := a2
  have l78 : y7.Le y7.top NoW y8 := y7.le_dec.trans a1 (Nat.le_refl _)
  have t8' := y8.t8
  refine wp_call ((y8.dec.room1 (n := L.length) hc1).imp (fun q8 s9 ⟨y9, b1, b2, b3⟩ => wp_popS (wp_seqS ?_)) fun _ _ _ q => wp_throw q)
  have b2 : q8.toNat = y8.top := b2
  have l89 : y8.Le y8.top NoW y9 := y8.le_dec.trans b1 (Nat.le_refl _)
  have l79 := l78.trans l89 l78.top
  have a4 := a3.2.2; have b4 := b3.2.2; have t9 := l89.top; have t9' := y9.th
  refine wp_call ((y9.dec.args (k := y7.top) ((y9.le_dec (k := 0) (Z := NoW)).den (l79.den d1)) (p := q7) (by rw [hL]; exact ⟨a3.1, a3.2.1, by show _ ≤ y9.top; omega⟩) (by omega)).imp (fun _ s10 ⟨_, y10, c1', c2', c3'⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  rw [hL] at c3'
  have c2' : y10.top = y9.top := c2'
  have l70 : y7.Le y7.top NoW y10 := l79.trans (y9.le_dec.trans c1' (Nat.le_refl _)) (Nat.le_refl _)
  have l10 := l7.trans l70 l7.top
  show wp _ _ _ _
  dsimp only [popQ, seqQ, List.tail]
  refine wp_seqS (wp_call ((y10.dec.args (k := y8.top) ((y10.le_dec (k := 0) (Z := NoW)).den (l10.den h2)) (p := q8) (by rw [hA, ← hlen]; exact ⟨b3.1, b3.2.1, by show _ ≤ y10.top; omega⟩) (by omega)).imp (fun _ s11 ⟨_, y11, d1', d2', d3'⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q))
  rw [hA] at d3'
  have l01 : y10.Le y8.top NoW y11 := (y10.le_dec (k := y8.top) (Z := NoW)).trans d1' (Nat.le_refl _)
  have e3' : y11.Ts q7 L := l01.tsB c3' (by omega)
  have l71 : y7.Le y7.top NoW y11 := l70.trans l01 l78.top
  have l11 := l7.trans l71 l7.top
  clear c1' c2' c3' d1' d2' a1 b1 a3 b3
  show wp _ _ _ _
  refine wp_popS (wp_seqS (wp.imp (Q := fun r s3 => s11 = s3 ∧ r = SR.norm [nw (min np L.length), q8, q7, nw np, nw A.length, nw L.length, f2, f1, w1, w, q, nw c, a, nw tele.length, b, e]) ?_ ?_ fun _ _ _ q => q))
  · refine wp_ite (fun h => ?_) fun h => ?_
    · have h : nw L.length < nw np := h
      rw [nw_ltI hc1 u7] at h
      exact wp_pure ⟨rfl, by rw [Nat.min_eq_right (by omega)]; rfl⟩
    · have h : ¬ nw L.length < nw np := h
      rw [nw_ltI hc1 u7] at h
      exact wp_pure ⟨rfl, by rw [Nat.min_eq_left (by omega)]; rfl⟩
  rintro _ _ ⟨rfl, rfl⟩
  have hm : min np L.length ≤ L.length := Nat.min_le_right _ _
  have k1 : L.take (min np L.length) = L.take np := by rw [← List.take_take, List.take_length]
  have k2 : L.drop (min np L.length) = L.drop np := by
    rcases Nat.le_total np L.length with h | h
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right h, List.drop_length, List.drop_eq_nil_of_le h]
  have k3 : A.drop (min np L.length) = A.drop np := by
    rcases Nat.le_total np L.length with h | h
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right h, hlen, List.drop_length, List.drop_eq_nil_of_le (hlen ▸ h)]
  generalize min np L.length = m at *
  show wp _ _ _ _
  refine wp_seqS ?_
  show wp (PM.call (Fd C Nm.prog _ [q7 + nw m <<< (2 : Nat), q8 + nw m <<< (2 : Nat), nw L.length - nw m]) _ _) _ _ _
  have ly := y11.le_dec (k := y11.top) (Z := NoW)
  rw [Fd_ind_erased_eq G.hctx, nwS hm, show L.length - m = (L.drop m).length from List.length_drop.symm]
  refine wp_call ((y11.dec.erEv ((l11.trans ly l11.top).s0 (fun h => h) hS) (ly.ts (e3'.drop hm) (Nat.le_refl _)) (ly.ts (d3'.drop (hlen ▸ hm)) (Nat.le_refl _)) (by rw [List.length_drop, List.length_drop, hlen]) (by rw [List.length_drop]; omega)).imp (fun w9 s12 ⟨y12, j1, j2⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have l12' : y11.Le y11.top NoW y12 := y11.le_dec.trans j1 (Nat.le_refl _)
  have l12 := l11.trans l12' l11.top
  show wp _ _ _ _
  refine wp_ite (fun _ => wp_pure ⟨y12, l12, fun h => absurd rfl h⟩) fun w9' => ?_
  have j2 := j2 w9'
  have e4' := l12'.ts e3' (Nat.le_refl _)
  have l72 := l71.trans l12' l71.top
  have ef : leafW.getAppFn = .const I us' := i1
  obtain ⟨_, v0, v1, -, q2, q3, q4⟩ := y12.vConst (l72.den d2)
  obtain ⟨-, I3, us3, z1, z2, z3⟩ := q4.resolve_right fun h => h.2 _ _ ef
  obtain ⟨rfl, rfl⟩ := Expr.const.inj (ef.symm.trans z1)
  refine wp_ev (by exact q2) (wp_seqS (y12.callR (y12.dec.mem ((l12.trans (y12.le_dec (k := y12.top) (Z := NoW)) l12.top).mem him noImW) ((y12.le_dec (k := 0) (Z := NoW)).nm z2)) fun wm s13 y13 n1 n2 n3 n4 => wp_popS (wp_seqS ?_)))
  have l3' := l12.trans (n1 y12.top NoW) l12.top
  refine y13.occLoop (names := names) (p := pn) (q := q7) (as := L) hm (by omega) ((n1 y12.top NoW).ts e4' (Nat.le_refl _)) ((l3'.ps _ (by unfold Pst; decide) id).trans hp) (l3'.nm0 hp2 (Nat.le_refl _)) ((l3'.ps _ (by unfold Pst; decide) id).trans hk) (l := [q8, q7, nw np, nw A.length, nw L.length, f2, f1, w9, w, q, nw c, a, nw tele.length, b, e]) (fun s14 y14 wo o1 o2 => ?_) rfl
  have l14 := l3'.trans o1 l3'.top
  show wp _ _ _ _
  refine wp_ite (fun _ => wp_pure ⟨y14, l14, fun h => absurd rfl h⟩) fun w0' => wp_pure ?_
  have o2 := o2 w0'
  show wp _ _ _ _
  dsimp only [popQ, seqQ, List.tail]
  obtain ⟨p1, p2⟩ := hM.wd l14 (Nat.le_refl _) hc
  have l24 : y12.Le y12.top NoW y14 := (n1 y12.top NoW).trans o1 (n1 0 NoW).top
  obtain ⟨_, v0', v1', -, -, q3', q4'⟩ := y14.vConst (l24.den (l72.den d2))
  obtain ⟨-, I4, us4, z1', -, z3'⟩ := q4'.resolve_right fun h => h.2 _ _ ef
  obtain ⟨-, rfl⟩ := Expr.const.inj (ef.symm.trans z1')
  refine wp_ev (own l14 292057776472 (by decide)) (wp_ev ((p1 4 (by decide) (by decide)).trans u1) (wp_ev (own l14 292057776472 (by decide)) (wp_ev (p2 8 (by decide) (by decide)).2 (wp_ev (own l14 292057776472 (by decide)) (wp_ev ((p1 16 (by decide) (by decide)).trans u4) (wp_ev (by exact q3') ?_))))))
  have ly := y14.le_dec (k := y14.top) (Z := NoW)
  have l15 := l14.trans ly l14.top
  have m280 : s14.dec.mem 292057776280 = s.mem 292057776280 := l15.ps _ (by unfold Pst; decide) id
  have hlt : (L.take m).length = m := by rw [List.length_take]; omega
  show wp (PM.call (Fd C Nm.prog _ [_, _, _, _, q7, nw m]) _ _) _ _ _
  rw [Fd_ind_class_match G.hctx, ← hlt]
  refine wp_call ((y14.dec.clsMatch (tv := tv) (l15.lvs u2).lz (ly.lz (z3'.imp fun _ ⟨a, _, b, c⟩ => ⟨a, b, c⟩)) (l15.ts u3 (Nat.le_refl _)) ((ly.ts (l24.ts e4' (Nat.le_refl _)) (Nat.le_refl _)).take m) (by omega) (by omega) (by rw [m280]; exact l15.ts hT (Nat.le_refl _)) (by rw [m280]; exact ⟨hB.1, hB.2.1, Nat.le_trans hB.2.2 l15.top⟩)
    ((l15.ps _ (by unfold Pst; decide) id).trans hn) hv).imp (fun wz s15 ⟨y15, a1, a2⟩ => wp_pure ⟨y15, l15.trans a1 l15.top, fun hz ops env p fts Mc h1 h2 h3 h4 h5 => ?_⟩) fun _ _ _ q => wp_throw q)
  refine k53_of (r2 ▸ r1) c2 ef i1' (by rw [hL, hA]; exact hlen) (by rw [hL, hA, h3, ← k2, ← k3]; exact j2) ?_ ?_
  · rw [h1, h3, hL, ← k1, occ_app, Bool.or_eq_true]
    rcases o2 with h | h
    · exact .inl (contains_posW (n4 ▸ h))
    · exact .inr h
  · rw [h2, h3, h4, h5, hL, ← k1]
    exact (Bool.not_eq_false _).mp fun h => hz (a2.2 h)

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.erEv
#print axioms ConPanqueque.Lift.Front.Kx.k53
