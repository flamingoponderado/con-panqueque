import ConPanqueque.Lift.Trial.BkAn
import ConPanqueque.Lift.Trial.BkMm

/-!
# Trial: the helpers of the readings of a rule

**`Kx.ownParams`**, **`Kx.sameIdx`**, **`Kx.liftDoms`**, **`Kx.ctorParts`**, **`Kx.isMinor`**, **`Kx.Phb.ctorOf`**: the functions of `72_ind6.pk` that `ind_rule_reads` calls.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Verify
open NM.L2 (State Atoms kindOf)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-! ### con-leche's telescopes -/

theorem piTele_eq : ∀ t : Expr, t.piTele = (t.piBinders.1.length, t.piResult)
  | .forallE _ b => by rw [Expr.piTele, piTele_eq b]; rfl
  | .bvar _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ | .letE _ _ _ | .lit _ | .proj _ _ _ | .fvar _ _ => rfl

/-- **The binder `q` of the prefix, of the type `d`, is a minor premise of the motive at `mot`.** -/
def isMin (d : Expr) (q mot : Nat) : Bool := match d.piTele.2.getAppFn with
  | .bvar m => decide (mot < q) && m == d.piTele.1 + (q - 1 - mot)
  | _ => false

theorem minorsOf_eq (pre : List Expr) (mot : Nat) : minorsOf pre mot = (List.range pre.length).filter fun q => isMin (pre.getD q default) q mot := rfl

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

theorem Fd_ind_ann_params (hctx : CtxOK C Nm.prog Nm.exns) (a b c : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 97, 110, 110, 95, 112, 97, 114, 97, 109, 115]) [a, b, c] = Nm.l_ind_ann_params C a b c := by unfold Fd; rw [Nm.F_ind_ann_params hctx]; rfl
theorem Fd_ind_lvleq_all (hctx : CtxOK C Nm.prog Nm.exns) (a b c : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 108, 118, 108, 101, 113, 95, 97, 108, 108]) [a, b, c] = Nm.l_ind_lvleq_all C a b c := by unfold Fd; rw [Nm.F_ind_lvleq_all hctx]; rfl
theorem Fd_ind_same_idx (hctx : CtxOK C Nm.prog Nm.exns) (a b c d e f g : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 115, 97, 109, 101, 95, 105, 100, 120]) [a, b, c, d, e, f, g] = Nm.l_ind_same_idx C a b c d e f g := by unfold Fd; rw [Nm.F_ind_same_idx hctx]; rfl
theorem Fd_ind_lift_doms (hctx : CtxOK C Nm.prog Nm.exns) (a b c : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 108, 105, 102, 116, 95, 100, 111, 109, 115]) [a, b, c] = Nm.l_ind_lift_doms C a b c := by unfold Fd; rw [Nm.F_ind_lift_doms hctx]; rfl
theorem Fd_ind_ctor_parts (hctx : CtxOK C Nm.prog Nm.exns) (a b c d e : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 99, 116, 111, 114, 95, 112, 97, 114, 116, 115]) [a, b, c, d, e] = Nm.l_ind_ctor_parts C a b c d e := by unfold Fd; rw [Nm.F_ind_ctor_parts hctx]; rfl
theorem Fd_ind_rule_reads (hctx : CtxOK C Nm.prog Nm.exns) (a b c d e f g : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 114, 117, 108, 101, 95, 114, 101, 97, 100, 115]) [a, b, c, d, e, f, g] = Nm.l_ind_rule_reads C a b c d e f g := by unfold Fd; rw [Nm.F_ind_rule_reads hctx]; rfl
theorem Fd_ix_dropv2 (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [105, 120, 95, 100, 114, 111, 112, 95, 118, 97, 114, 115]) [a, b] = Nm.l_ix_drop_vars C a b := by unfold Fd; rw [Nm.F_ix_drop_vars hctx]; rfl
theorem Fd_xo_lift2 (hctx : CtxOK C Nm.prog Nm.exns) (a b c : W) : Fd (σ := σ) C Nm.prog (nm [120, 111, 95, 108, 105, 102, 116]) [a, b, c] = Nm.l_xo_lift C a b c := by unfold Fd; rw [Nm.F_xo_lift hctx]; rfl

/-- **`ind_own_params`**: the first variables of a prefix. -/
theorem Kx.ownParams (x : Kx V G g0 s) {p : W} {ps : List Expr} (hp : x.Ts p ps) {rp : Nat} (hrp : rp < 2 ^ 32) (hl : ps.length < 2 ^ 32) :
    wp (Nm.l_ind_own_params C p (nw ps.length) (nw rp)) (x.Rd fun w => w ≠ 0 → ps.length ≤ rp ∧ ps = (List.range ps.length).map fun i => .bvar (rp - 1 - i)) X s := by
  dsimp only [Nm.l_ind_own_params, Nm.s_ind_own_params]
  refine wp_ite (fun _ => wp_pure ⟨fun h => absurd rfl h, rfl, rfl⟩) fun k => ?_
  have hle : ps.length ≤ rp := Nat.le_of_not_lt fun h => k ((nw_ltI hrp hl).2 h)
  refine wp_retS (wp_seqS (wp_while (fun vs s1 => (s1.mem = s.mem ∧ s1.ffi = s.ffi) ∧ ∃ j, vs = [nw j, p, nw ps.length, nw rp] ∧ j ≤ ps.length ∧ ∀ i (h : i < ps.length), i < j → ps[i] = .bvar (rp - 1 - i)) ?_ ⟨⟨rfl, rfl⟩, 0, rfl, Nat.zero_le _, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩))
  rintro vs s1 ⟨h1, j, rfl, hj, hI⟩
  refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
  · have hge : ¬ j < ps.length := fun h => if1.1 q ((nw_ltI (by omega) hl).2 h)
    refine wp_pure ⟨fun _ => ⟨hle, List.ext_getElem (by simp) fun i h h' => ?_⟩, h1⟩
    rw [hI i h (by omega), List.getElem_map, List.getElem_range]
  · have hlt : j < ps.length := Classical.byContradiction fun h => q (if1.2 fun h' => h ((nw_ltI (by omega) hl).1 h'))
    let y := x.still (s' := s1.dec) h1.1 h1.2
    have xy : x.Le x.top NoW y := x.le_still (s' := s1.dec) h1.1 h1.2
    obtain ⟨a, a1, a2⟩ := (xy.ts hp (Nat.le_refl _)).ld hlt
    obtain ⟨tg, i, m1, m2, m3⟩ := y.vBvar a2
    refine wp_ev a1 (wp_ev m1 (wp_ite (fun _ => wp_pure ⟨fun h => absurd rfl h, h1⟩) fun k1 => wp_ev m2 (wp_ite (fun _ => wp_pure ⟨fun h => absurd rfl h, h1⟩) fun k2 => wp_pure ⟨h1, j + 1, ?_, hlt, fun i' h hi => ?_⟩)))
    · show [nw j + nw 1, _, _, _] = _
      rw [nwA]
    · by_cases e : i' = j
      · subst e
        obtain ⟨n, e1, rfl, hn⟩ := m3 (Classical.not_not.1 k1)
        have k2 := Classical.not_not.1 k2
        change nw n = nw rp - nw 1 - nw i' at k2
        rw [nw_subI (by omega) (by omega), nw_subI (by omega) (by omega)] at k2
        rw [e1, nw_inj hn (by omega) k2]
      · exact hI i' h (by omega)

set_option maxHeartbeats 1000000 in
/-- **`ind_same_idx`**. -/
theorem Kx.sameIdx (x : Kx V G g0 s) (hS : x.S0) {a b : W} {A B : Expr} (ha : x.D a A) (hb : x.D b B) {n np m lift nf : Nat} (h1 : np + n < 2 ^ 32) (h2 : m < 2 ^ 32) (h3 : lift < 2 ^ 32) (h4 : nf < 2 ^ 32) :
    wp (Nm.l_ind_same_idx C a b (nw n) (nw np) (nw m) (nw lift) (nw nf)) (x.Ret NoW fun w _ _ => w ≠ 0 → B.getAppArgs.length = np + n ∧ n ≤ A.getAppArgs.length ∧
      (A.getAppArgs.take n).map (fun a => (a.dropVars m).liftLooseBVars lift nf) = B.getAppArgs.drop np) X s := by
  have lA := x.args_lt _ ha; have lB := x.args_lt _ hb
  dsimp only [Nm.l_ind_same_idx, Nm.s_ind_same_idx]
  refine wp_retS (x.callR (x.dec.nargs ((x.le_dec (k := 0) (Z := NoW)).den ha)) fun w1 s1 x1 l1 _ _ e1 => ?_)
  subst e1
  refine wp_popS (x1.callR (x1.dec.nargs ((x1.le_dec (k := 0) (Z := NoW)).den ((l1 0 NoW).den hb))) fun w2 s2 x2 l2 _ _ e2 => ?_)
  subst e2
  have xx : x.Le x.top NoW x2 := (l1 _ _).trans (l2 x.top _) (Nat.le_refl _)
  rw [nwA]
  refine wp_ite (fun _ => wp_pure ⟨x2, xx, fun h => absurd rfl h⟩) fun k1 => wp_ite (fun _ => wp_pure ⟨x2, xx, fun h => absurd rfl h⟩) fun k2 => wp_popS (wp_seqS ?_)
  have eB : B.getAppArgs.length = np + n := nw_inj (by omega) h1 (Classical.not_not.1 k1)
  have eA : n ≤ A.getAppArgs.length := Nat.le_of_not_lt fun h => k2 ((nw_ltI (by omega) (by omega)).2 h)
  refine wp_while (fun vs s3 => ∃ (y : Kx V G g0 s3) (j : Nat), vs = [nw j, nw B.getAppArgs.length, nw A.getAppArgs.length, a, b, nw n, nw np, nw m, nw lift, nw nf] ∧ j ≤ n ∧ x.Le x.top NoW y ∧
    ∀ i (h : i < n), i < j → (A.getAppArgs[i].dropVars m).liftLooseBVars lift nf = B.getAppArgs[np + i]) ?_ ⟨x2, 0, rfl, Nat.zero_le _, xx, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  rintro vs s3 ⟨y, j, rfl, hj, xy, hI⟩
  refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
  · have hge : ¬ j < n := fun h => if1.1 q ((nw_ltI (by omega) (by omega)).2 h)
    refine wp_pure ⟨y, xy, fun _ => ⟨eB, eA, List.ext_getElem (by simp; omega) fun i h h' => ?_⟩⟩
    have hi : i < n := by simp at h; omega
    rw [List.getElem_map, List.getElem_take, List.getElem_drop]
    exact hI i hi (by omega)
  · have hlt : j < n := Classical.byContradiction fun h => q (if1.2 fun h' => h ((nw_ltI (by omega) (by omega)).1 h'))
    have xy' : x.Le x.top NoW y.dec.dec := (xy.trans y.le_dec xy.top).trans y.dec.le_dec xy.top
    refine y.dec.callR (y.dec.dec.arg (xy'.den ha) (i := j) (by omega)) fun w3 s4 z1 m1 t1 _ d1 => ?_
    have x1 : x.Le x.top NoW z1 := (xy.trans y.le_dec xy.top).trans (m1 _ _) xy.top
    have d1 : z1.D w3 _ := (m1 0 NoW).den d1
    refine wp_popS (wp_seqS ?_)
    show wp (PM.call (Fd C Nm.prog (nm [105, 120, 95, 100, 114, 111, 112, 95, 118, 97, 114, 115]) [w3, nw m]) _ _) _ _ _
    rw [Fd_ix_dropv2 G.hctx]
    refine z1.call (z1.dec.dropVars ((z1.le_dec (k := 0) (Z := NoW)).s0 (fun q => q) (x1.s0 (fun q => q) hS)) h2 ((z1.le_dec (k := 0) (Z := NoW)).den d1)) fun w4 s5 z2 m2 d2 => wp_pure (wp_seqS ?_)
    show wp (PM.call (Fd C Nm.prog (nm [120, 111, 95, 108, 105, 102, 116]) [w4, nw lift, nw nf]) _ _) _ _ _
    rw [Fd_xo_lift2 G.hctx]
    have x2 := x1.trans m2 x1.top
    refine z2.call (z2.dec.xlift ((z2.le_dec (k := 0) (Z := NoW)).den d2)) fun w5 s6 z3 m3 d3 => wp_pure ?_
    have x3 := x2.trans m3 x2.top
    have d3 : z3.D w5 _ := d3
    rw [nw_toNat h3, nw_toNat h4] at d3
    show wp (PM.call (Nm.l_ix_arg C b (nw B.getAppArgs.length) (nw np + nw j)) _ _) _ _ _
    rw [nwA]
    refine z3.callR (z3.dec.arg ((x3.trans z3.le_dec x3.top).den hb) (i := np + j) (by omega)) fun w6 s7 z4 m4 _ _ d4 => ?_
    have x4 := x3.trans (m4 z3.top NoW) x3.top
    have d4 : z4.D w6 _ := (m4 0 NoW).den d4
    refine wp_ite (fun _ => wp_pure ⟨z4, x4, fun h => absurd rfl h⟩) fun k3 => wp_pure ⟨z4, j + 1, ?_, hlt, x4, fun i h hi => ?_⟩
    · show [nw j + nw 1, _, _, _, _, _, _, _, _, _] = _
      rw [nwA]
    · by_cases e : i = j
      · subst e
        obtain rfl := Classical.not_not.1 k3
        exact ((m4 0 NoW).den d3).uniq d4
      · exact hI i h (by omega)

set_option maxHeartbeats 1000000 in
/-- **`ind_lift_doms`**: the array is changed in place. -/
theorem Kx.liftDoms (x : Kx V G g0 s) {p : W} {ts : List Expr} (hp : x.Ts p ts) (hb : x.Buf p ts.length) {k : Nat} (hk : k ≤ p.toNat / 8 * 8) (hkt : k ≤ x.top) {lift : Nat} (h1 : ts.length < 2 ^ 32) (h2 : lift < 2 ^ 32) :
    wp (Nm.l_ind_lift_doms C p (nw ts.length) (nw lift)) (fun _ s' => ∃ y : Kx V G g0 s', x.Le k NoW y ∧ y.Ts p (ts.mapIdx fun j d => d.liftLooseBVars lift j)) X s := by
  dsimp only [Nm.l_ind_lift_doms, Nm.s_ind_lift_doms]
  have h0 : x.Fil p ts.length (fun _ => True) (fun i => ts.getD i (.sort .zero)) := ⟨hb, fun j hj _ => by
    obtain ⟨w, w1, w2⟩ := hp.ld hj
    exact ⟨w, w1, (x.args_lt _ w2).2, by show x.D w (ts.getD j _); rw [← getDE hj]; exact w2⟩⟩
  refine wp_retS (wp_seqS (wp_while (fun vs s1 => ∃ (y : Kx V G g0 s1) (j : Nat), vs = [nw j, p, nw ts.length, nw lift] ∧ j ≤ ts.length ∧ x.Le k NoW y ∧
    y.Fil p ts.length (fun _ => True) (fun i => if i < j then (ts.getD i (.sort .zero)).liftLooseBVars lift i else ts.getD i (.sort .zero))) ?_
    ⟨x, 0, rfl, Nat.zero_le _, .refl _, h0.re fun j _ _ => ⟨trivial, by rw [ite_eq_right (Nat.not_lt_zero _)]⟩⟩))
  rintro vs s1 ⟨y, j, rfl, hj, xy, hF⟩
  refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
  · have hge : ¬ j < ts.length := fun h => if1.1 q ((nw_ltI (by omega) h1).2 h)
    refine wp_pure ⟨y, xy, hF.ts (by simp) (fun _ _ => trivial) fun i hi => ?_⟩
    have hi' : i < ts.length := by simpa using hi
    rw [List.getElem_mapIdx, ite_eq_left (by omega), ← getDE hi']
  · have hlt : j < ts.length := Classical.byContradiction fun h => q (if1.2 fun h' => h ((nw_ltI (by omega) h1).1 h'))
    have hF1 := hF.move (y.le_dec (Z := NoW)) (Nat.le_refl _)
    obtain ⟨w, w1, -, w3⟩ := hF1.2 j hlt trivial
    refine wp_ev w1 (wp_popS ?_)
    show wp (PM.call (Fd C Nm.prog (nm [120, 111, 95, 108, 105, 102, 116]) [w, nw lift, nw j]) _ _) _ _ _
    rw [Fd_xo_lift2 G.hctx]
    refine y.dec.call (y.dec.dec.xlift ((y.dec.le_dec (k := 0) (Z := NoW)).den w3)) fun w2 s2 z yz d2 => ?_
    have d2 : z.D w2 _ := d2
    rw [nw_toNat h2, nw_toNat (by omega)] at d2
    simp only [Nat.lt_irrefl, ite_false] at d2
    have hF2 := hF1.move yz (Nat.le_refl _)
    have hF3 : z.Fil p ts.length (fun i => i ≠ j) (fun i => if i < j + 1 then (ts.getD i (.sort .zero)).liftLooseBVars lift i else ts.getD i (.sort .zero)) := hF2.re fun i _ hi => ⟨trivial, by
      by_cases c : i < j
      · rw [ite_eq_left c, ite_eq_left (by omega)]
      · rw [ite_eq_right c, ite_eq_right (by omega)]⟩
    obtain ⟨m', m1, -, u, u1, u2, u3⟩ := hF3.put hlt (w := w2) (by show z.D w2 (if j < j + 1 then _ else _); rw [ite_eq_left (Nat.lt_succ_self _)]; exact d2) (Z := NoW)
    refine wp_upd (m := m') m1 (wp_pure ⟨u, j + 1, ?_, hlt, ((xy.trans y.le_dec (Nat.le_refl _)).trans yz (Nat.le_trans hkt xy.top)).trans (u1.mono hk fun _ h => h) (Nat.le_refl _), u3.re fun i _ _ => ⟨by omega, rfl⟩⟩)
    show [nw j + nw 1, _, _, _] = _
    rw [nwA]

set_option maxHeartbeats 2000000 in
/-- **`ind_ctor_parts`**: the fields and the conclusion of a constructor's type at given parameters. -/
theorem Kx.ctorParts (x : Kx V G g0 s) {a p o : W} {T : Expr} {ps : List Expr} (ha : x.D a T) (hp : x.Ts p ps) {nf : Nat} (hb : x.Buf o nf) {k : Nat} (hk : k ≤ o.toNat / 8 * 8) (hkt : k ≤ x.top) (h1 : ps.length < 2 ^ 32) (h2 : nf < 2 ^ 32) :
    wp (Nm.l_ind_ctor_parts C a (nw ps.length) p (nw nf) o) (fun w s' => ∃ y : Kx V G g0 s', x.Le k NoW y ∧ (w ≠ 0 → ∃ bs bd fd cn, T.stripPis ps.length = some (bs, bd) ∧ (bd.instantiateLift ps.reverse).stripPis nf = some (fd, cn) ∧ fd.length = nf ∧
      y.D w cn ∧ y.Ts o fd)) X s := by
  have o0 : o ≠ 0 := fun e => by have := hb.2.1; rw [e] at this; exact absurd this (by decide)
  dsimp only [Nm.l_ind_ctor_parts, Nm.s_ind_ctor_parts]
  refine wp_retS (wp_call ((x.dec.strip bdrPi (k := x.top) h1 ((x.le_dec (k := 0) (Z := NoW)).den ha) (.inl rfl) (.inl rfl)).imp (fun w s1 ⟨y, y1, y2, y3⟩ => ?_) fun _ _ _ q => wp_throw q))
  have xy : x.Le x.top NoW y := x.le_dec.trans y1 (Nat.le_refl _)
  refine wp_ite (fun _ => wp_pure ⟨y, xy.mono hkt fun _ q => q, fun h => absurd rfl h⟩) fun k1 => ?_
  obtain ⟨-, bs, bd, e1, -, d1, -⟩ := y3.resolve_left fun q => k1 q.1
  refine wp_popS (wp_call ((y.dec.room1 h1).imp (fun r s2 ⟨z, z1, z2, z3⟩ => ?_) fun _ _ _ q => wp_throw q))
  have z2 : r.toNat = y.top := z2
  have t8 := y.t8
  have yz : y.Le y.top NoW z := y.le_dec.trans z1 (Nat.le_refl _)
  have xz : x.Le x.top NoW z := xy.trans yz xy.top
  have zb : z.Buf r ps.length := ⟨z3.1, z3.2.1, by have := z3.2.2; omega⟩
  refine wp_popS (wp_seqS (wp_while (fun vs s3 => ∃ (u : Kx V G g0 s3) (j : Nat), vs = [nw j, r, w, a, nw ps.length, p, nw nf, o] ∧ j ≤ ps.length ∧ y.Le y.top NoW u ∧ u.Fil r ps.length (fun i => i < j) (fun i => ps.reverse.getD i (.sort .zero))) ?_
    ⟨z, 0, rfl, Nat.zero_le _, yz, .start zb fun _ _ => Nat.not_lt_zero _⟩))
  rintro vs s3 ⟨u, j, rfl, hj, yu, hF⟩
  have xu : x.Le x.top NoW u := xy.trans yu xy.top
  refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
  · have hge : ¬ j < ps.length := fun h => if1.1 q ((nw_ltI (by omega) h1).2 h)
    have hr : u.Ts r ps.reverse := hF.ts (by simp) (fun i hi => by simp at hi; omega) fun i hi => getDE hi
    refine wp_seqS ?_
    show wp (PM.call (Fd C Nm.prog (nm [120, 111, 95, 105, 110, 115, 116, 108]) [w, r, nw ps.length]) _ _) _ _ _
    rw [Fd_xo_instl G.hctx]
    have key := u.dec.instl ((yu.trans u.le_dec yu.top).den d1) ((u.le_dec (Z := NoW)).ts hr (Nat.le_refl _)) (by rw [List.length_reverse]; exact h1)
    rw [List.length_reverse] at key
    refine u.call key fun w2 s4 v uv d2 => wp_pure ?_
    have xv := xu.trans uv xu.top
    refine wp_call ((v.dec.strip bdrPi (k := k) h2 ((v.le_dec (k := 0) (Z := NoW)).den d2) (.inr ((xv.trans v.le_dec xv.top).buf hb)) (.inr hk)).imp (fun w3 s5 ⟨t, t1, t2, t3⟩ => wp_pure ⟨t, ((xv.mono hkt fun _ q => q).trans v.le_dec (Nat.le_trans hkt xv.top)).trans t1 (Nat.le_refl _), fun h => ?_⟩) fun _ _ _ q => wp_throw q)
    obtain ⟨-, fd, cn, e2, l2, d3, h3⟩ := t3.resolve_left fun q => h q.1
    exact ⟨bs, bd, fd, cn, e1, e2, l2, d3, h3 o0⟩
  · have hlt : j < ps.length := Classical.byContradiction fun h => q (if1.2 fun h' => h ((nw_ltI (by omega) h1).1 h'))
    have hF1 := hF.move (u.le_dec (Z := NoW)) (Nat.le_refl _)
    obtain ⟨b, b1, b2⟩ := ((xu.trans u.le_dec xu.top).ts hp (Nat.le_refl _)).ld (j := ps.length - 1 - j) (by omega)
    have ei : nw ps.length - 1 - nw j = nw (ps.length - 1 - j) := by
      rw [show (1 : W) = nw 1 from rfl, nw_subI (by omega) (by omega), nw_subI (by omega) (by omega)]
    refine wp_ev (a := b) ?_ ?_
    · show ld32 C s3.mem (p + (nw ps.length - 1 - nw j) <<< (2 : Nat)) = _
      rw [ei]; exact b1
    · have hj' : j < ps.reverse.length := by rw [List.length_reverse]; exact hlt
      have ej : ps.reverse.getD j (.sort .zero) = ps[ps.length - 1 - j]'(by omega) := by rw [← getDE hj', List.getElem_reverse]
      obtain ⟨m', m1, -, v, v1, v2, v3⟩ := hF1.put hlt (w := b) (by rw [ej]; exact b2) (Z := NoW)
      refine wp_upd (m := m') m1 (wp_pure ⟨v, j + 1, ?_, hlt, (yu.trans u.le_dec yu.top).trans (v1.mono (by omega) fun _ h => h) (Nat.le_refl _), v3.re fun i _ _ => ⟨by omega, rfl⟩⟩)
      show [nw j + nw 1, _, _, _, _, _, _, _] = _
      rw [nwA]

/-- The call of a function that only reads, with the world. -/
theorem Kx.callF (x : Kx V G g0 s) {Φ : W → Prop} {α : Type} {f : PM σ W} {κ : W → PM σ α} {Q : α → St σ → Prop} (h : wp f (x.dec.Rd Φ) X s.dec)
    (hk : ∀ w s' (y : Kx V G g0 s'), (∀ k Z, x.Le k Z y) → s'.mem = s.mem → s'.ffi = s.ffi → Φ w → wp (κ w) Q X s') : wp (PM.call f κ PM.throw) Q X s :=
  wp_call (h.imp (fun w s' ⟨h1, h2, h3⟩ => hk w s' (x.still h2 h3) (fun _ _ => x.le_still h2 h3) h2 h3 h1) fun _ _ _ q => wp_throw q)

/-- **`ind_is_minor`**. -/
theorem Kx.isMinor (x : Kx V G g0 s) {d : W} {T : Expr} (hd : x.D d T) {q mot : Nat} (hq : q < 2 ^ 32) (hm : mot < 2 ^ 32) : wp (Nm.l_ind_is_minor C d (nw q) (nw mot)) (x.Rd fun w => w ≠ 0 ↔ isMin T q mot = true) X s := by
  have hlt := x.pis_lt _ hd
  have e0 : isMin T q mot = match T.piResult.getAppFn with
    | .bvar m => decide (mot < q) && m == T.piBinders.1.length + (q - 1 - mot)
    | _ => false := by unfold isMin; rw [piTele_eq]
  rw [e0]
  dsimp only [Nm.l_ind_is_minor, Nm.s_ind_is_minor]
  refine wp_ite (fun k => ?_) fun k => ?_
  · have : ¬ mot < q := fun h => by
      have := BitVec.le_def.1 k; rw [nw_toNat hq, nw_toNat hm] at this; omega
    refine wp_pure ⟨⟨fun h => absurd rfl h, fun h => ?_⟩, rfl, rfl⟩
    split at h
    · simp [this] at h
    · exact absurd h (by simp)
  have hmq : mot < q := Nat.lt_of_not_le fun h => k (BitVec.le_def.2 (by rw [nw_toNat hq, nw_toNat hm]; exact h))
  refine wp_retS (x.callF (x.dec.piCount ((x.le_dec (k := 0) (Z := NoW)).den hd)) fun w1 s1 x1 l1 m1 f1 e1 => ?_)
  subst e1
  refine wp_popS (x1.callF (x1.dec.piResult ((x1.le_dec (k := 0) (Z := NoW)).den ((l1 0 NoW).den hd))) fun w2 s2 x2 l2 m2 f2 d2 => ?_)
  have d2 : x2.D w2 _ := (l2 0 NoW).den d2
  refine wp_popS (wp_seqS (x2.callF (x2.dec.fn ((x2.le_dec (k := 0) (Z := NoW)).den d2)) fun w3 s3 x3 l3 m3 f3 d3 => wp_pure ?_))
  have d3 : x3.D w3 _ := (l3 0 NoW).den d3
  have h3 : s3.mem = s.mem ∧ s3.ffi = s.ffi := ⟨m3.trans (m2.trans m1), f3.trans (f2.trans f1)⟩
  obtain ⟨tg, i, n1, n2, n3, n4⟩ := x3.vBvar' d3
  refine wp_ev n1 (wp_ite (fun k1 => wp_pure ⟨⟨fun h => absurd rfl h, fun h => ?_⟩, h3⟩) fun k1 => wp_ev n2 (wp_pure ⟨?_, h3⟩))
  · split at h
    · rename_i m e; exact absurd e (n4 k1 m)
    · exact absurd h (by simp)
  · obtain ⟨m, e, rfl, hm'⟩ := n3 (Classical.not_not.1 k1)
    rw [e]
    dsimp only
    have ea : nw T.piBinders.1.length + (nw q - 1 - nw mot) = nw (T.piBinders.1.length + (q - 1 - mot)) := by
      rw [show (1 : W) = nw 1 from rfl, nw_subI (by omega) hq, nw_subI (by omega) (by omega), nwA]
    show (if nw m = nw T.piBinders.1.length + (nw q - 1 - nw mot) then (1 : W) else 0) ≠ 0 ↔ _
    rw [ea]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨fun h => ⟨hmq, nwInj (by omega) (by omega) (ite1 h)⟩, fun ⟨_, h⟩ => ?_⟩
    rw [ite_eq_left (by rw [h])]; decide
end

/-! ### The constructor of a rule -/

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat}

/-- **The constructors of the block's groups are in the table `f`.** -/
def CtIn (B : BlE) (f : Name → Option ConstantInfo) : Prop := ∀ j i, j < B.cts.length → B.gm j = some i → ∃ T, f (B.ctv j).1.name = some (.ctorInfo (B.ctv j).1 B.np (B.ctv j).2 T)

/-- The cells of the results. -/
theorem Kx.rcel3 (x : Kx V G g0 s) {a : W} (v : W) (h8 : a.toNat % 8 = 0) (ha : 68719478576 ≤ a.toNat ∧ a.toNat < 68719478600) : ConPanqueque.Lift.st64 C s.mem a v = some (upd1 s.mem a v) ∧
    ∃ y : Kx V G g0 (⟨upd1 s.mem a v, s.clock, s.ffi⟩ : St σ), (∀ k, x.Le k NoW y) ∧ y.top = x.top := by
  have hp : ¬ Pst a := by unfold Pst; omega
  have hq := fun k => x.st64 (Z := NoW) (k := k) (v := v) h8 (by unfold Pln Cel BvW; omega) (by unfold Arn; omega) fun x => absurd x hp
  obtain ⟨e, z, z1, z2, -⟩ := hq x.top
  exact ⟨e, z, fun k => { z1 with ar := fun q q1 _ => upd1_ne _ _ fun e => by subst e; unfold Arn at q1; omega }, z2⟩

theorem rs1 (m : W → W) (a b c : W) : upd1 (upd1 (upd1 m 68719478576 a) 68719478584 b) 68719478592 c 68719478576 = a := by
  rw [upd1_ne _ _ (by decide), upd1_ne _ _ (by decide), upd1_self]
theorem rs2 (m : W → W) (a b c : W) : upd1 (upd1 (upd1 m 68719478576 a) 68719478584 b) 68719478592 c 68719478584 = b := by
  rw [upd1_ne _ _ (by decide), upd1_self]
theorem rs3 (m : W → W) (a b c : W) : upd1 (upd1 (upd1 m 68719478576 a) 68719478584 b) 68719478592 c 68719478592 = c := upd1_self _ _ _

/-- What the three cells say of a constructor. -/
def Kx.CoR (y : Kx V G g0 s) (B : BlE) (f : Name → Option ConstantInfo) (n : Name) (w : W) : Prop :=
  ∃ cvj np nF T, f n = some (.ctorInfo cvj np nF T) ∧ np < 2 ^ 32 ∧ y.D w cvj.type ∧ y.Nms (s.mem 68719478576) cvj.levelParams ∧ s.mem 68719478584 = nw np ∧ (s.mem 68719478592 ≠ 0 → cvj.levelParams = B.lps)

set_option maxHeartbeats 2000000 in
/-- **`ind_ctor_of`**: the block's constructor of the name, or a stored one. -/
theorem Kx.Phb.ctorOf {x : Kx V G g0 s} (h : x.Phb pl B ns) {F : Name → Nat → W} (hF : x.Im F) {f : Name → Option ConstantInfo} (hG : FndG G.env f) (hO : CtIn B f) {c : W} {n : Name} (hc : x.Nm c n) :
    wp (Nm.l_ind_ctor_of C c) (x.Ret NoW fun w _ y => w ≠ 0 → y.CoR B f n w) X s := by
  have hT := h.tab
  have hnc := hT.ncl
  dsimp only [Nm.l_ind_ctor_of, Nm.s_ind_ctor_of]
  have dm : ∀ (m : W → W) (a : W), (292057776128 ≤ a.toNat ∧ a.toNat < 292058824704) ∧ a.toNat % 8 = 0 → ld64 C m a = some (m a) := fun m a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  refine wp_retS (x.callR (x.dec.tget ((x.le_dec (k := 0) (Z := NoW)).im hF fun _ q => q.elim) ((x.le_dec (k := 0) (Z := NoW)).nm hc) (by decide) (by decide)) fun w s1 y l1 _ _ _ => ?_)
  have xy : x.Le x.top NoW y := l1 _ _
  have hy := h.no xy
  have hc1 := xy.nm hc
  refine wp_ev ((dm _ _ (by decide)).trans (congrArg some hy.tab.nc)) (wp_popS (wp_seqI (fun vs s' => vs = [w - 1, c] ∧ s' = s1) ?_ ?_))
  · refine wp_ite (fun k1 => ?_) fun _ => wp_pure ⟨rfl, rfl⟩
    have ej : w - 1 = nw (w - 1).toNat := (BitVec.setWidth_eq _).symm.trans (BitVec.ofNat_toNat _ _).symm
    have hj : (w - 1).toNat < B.cts.length := by have h1 := BitVec.lt_def.1 k1; rwa [nw_toNat (by omega)] at h1
    generalize (w - 1).toNat = j at ej hj
    rw [ej]
    have nl : ∀ {s2 : St σ}, wp (PM.pure (SR.norm [nw j, c])) (midQ (fun vs s' => vs = [nw j, c] ∧ s' = s2) (popQ List.tail (retQ (x.Ret NoW fun w _ y => w ≠ 0 → y.CoR B f n w)))) X s2 := wp_pure ⟨rfl, rfl⟩
    obtain ⟨a, a1, a2, -⟩ := (hy.tab.ct j hj).nm
    refine wp_ev a1 (wp_ite (fun k2 => ?_) fun _ => nl)
    subst k2
    have en : B.cts[j].nm = n := (y.nm_iff a2 hc1).1 rfl
    refine wp_ev (hy.mb j hj) (wp_ite (fun _ => nl) fun k3 => ?_)
    have k3 : ¬ posW (B.gm j) = 0 := k3
    obtain ⟨i, hi⟩ : ∃ i, B.gm j = some i := by
      cases e : B.gm j with
      | none => rw [e] at k3; exact absurd rfl k3
      | some i => exact ⟨i, rfl⟩
    obtain ⟨T, hf⟩ := hO j i hj hi
    rw [show B.ctv j = B.cts[j].cv by unfold BlE.ctv; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl] at hf
    obtain ⟨e1, y1, l1, -⟩ := y.rcel3 (a := 68719478576) (s1.mem 292057776176) (by decide) (by decide)
    have h1 := hy.no (l1 0)
    refine wp_ev (dm _ _ (by decide)) (wp_upd e1 (wp_ev ((dm _ _ (by decide)).trans (congrArg some h1.tab.np)) ?_))
    obtain ⟨e2, y2, l2, -⟩ := y1.rcel3 (a := 68719478584) (nw B.np) (by decide) (by decide)
    obtain ⟨e3, y3, l3, -⟩ := y2.rcel3 (a := 68719478592) 1 (by decide) (by decide)
    have l23 := (l2 y1.top).trans (l3 _) (Nat.le_refl _)
    have l13 := (l1 y.top).trans l23 (l1 0).top
    have h3 := hy.no l13
    obtain ⟨t, t1, t2⟩ := (h3.tab.ct j hj).ty
    refine wp_upd e2 (wp_upd e3 (wp_ev t1 (wp_pure ⟨y3, xy.trans l13 xy.top, fun _ => ⟨B.cts[j].cv.1, B.np, B.cts[j].nf, T, by rw [← en]; exact hf, by have := hT.npl; omega, t2, ?_, ?_, fun _ => hy.eC _ (List.getElem_mem hj)⟩⟩)))
    · have q := l13.nms hy.lps.nms
      rw [← hy.eC _ (List.getElem_mem hj)] at q
      exact (congrArg (fun w => y3.Nms w B.cts[j].lps) (rs1 s1.mem (s1.mem 292057776176) (nw B.np) 1)).mpr q
    · exact rs2 s1.mem (s1.mem 292057776176) (nw B.np) 1
  · rintro vs s' ⟨rfl, rfl⟩
    show wp (PM.ev (fun s => ld32 C s.mem (98784247808 + c <<< (2 : Nat))) _) _ _ _
    obtain ⟨w0, w1, w2, -, -⟩ := y.conRow hc1
    refine wp_ev w1 (wp_ev w2 (wp_ite (fun _ => wp_pure ⟨y, xy, fun h => absurd rfl h⟩) fun k1 => ?_))
    obtain ⟨cv, np, nf, T, hf⟩ := kindOf_ctor (Classical.not_not.1 k1)
    obtain ⟨_, _, _, q, r1, -, -, -, -, -, -, -, r2, r3⟩ := y.ctRow hc1 hf
    obtain ⟨e1, y1, l1, -⟩ := y.rcel3 (a := 68719478576) q (by decide) (by decide)
    refine wp_ev r1 (wp_ev r2 (wp_upd e1 ?_))
    obtain ⟨_, _, _, _, r1, -, -, -, ⟨r4, r5⟩, -⟩ := y1.ctRow ((l1 0).nm hc1) hf
    obtain ⟨e2, y2, l2, -⟩ := y1.rcel3 (a := 68719478584) (nw np) (by decide) (by decide)
    obtain ⟨e3, y3, l3, -⟩ := y2.rcel3 (a := 68719478592) 0 (by decide) (by decide)
    have l23 := (l2 y1.top).trans (l3 _) (Nat.le_refl _)
    have l13 := (l1 y.top).trans l23 (l1 0).top
    obtain ⟨_, _, _, _, r6, -, -, -, -, -, r7, r8, -⟩ := y3.ctRow (l13.nm hc1) hf
    refine wp_ev r1 (wp_ev r4 (wp_upd e2 (wp_upd e3 (wp_ev r6 (wp_ev r7 (wp_pure ⟨y3, xy.trans l13 xy.top, fun _ => ⟨cv, np, nf, T, hG _ _ hf, r5, r8, ?_, ?_, fun q9 => absurd ?_ q9⟩⟩))))))
    · exact (congrArg (fun w => y3.Nms w cv.levelParams) (rs1 s'.mem q (nw np) 0)).mpr (l13.nms r3)
    · exact rs2 s'.mem q (nw np) 0
    · exact rs3 s'.mem q (nw np) 0
end
end ConPanqueque.Lift.Front
