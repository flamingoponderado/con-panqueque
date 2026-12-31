import ConPanqueque.Lift.Trial.BkHq

/-!
# Trial: the loops of the class check

The small loops of `ind_block_classes`, each at any place of the list of locals: the guard on a key's parameters (`Kx.guardL`), the search for a member's name
(`Kx.anyOcc`), the parameters typed (`Kx.ixeL`), two arrays of terms compared (`Kx.eqWs`), the counts (`Kx.zeroL`, `Kx.onesL`), a row cleared (`Kx.rowZ`).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Verify
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem Fd_ixe_check (hctx : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [105, 120, 101, 95, 99, 104, 101, 99, 107]) [a] = Nm.l_ixe_check C a := by unfold Fd; rw [Nm.F_ixe_check hctx]; rfl
theorem Fd_q_infer (hctx : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [113, 95, 105, 110, 102, 101, 114]) [a] = Nm.l_q_infer C a := by unfold Fd; rw [Nm.F_q_infer hctx]; rfl

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

set_option maxHeartbeats 4000000 in
/-- **The parameters of a key** mention the block's parameters only. -/
theorem Kx.guardL (x : Kx V G g0 s) {l : List W} (kn kd kp : Nat) {a : W} {ds : List Expr} {np : Nat} (ha : x.Ts a ds) (hl : ds.length < 2 ^ 32) (hnp : np < 2 ^ 32) (h1 : l.getD kn 0 = nw ds.length) (h2 : l.getD kd 0 = a) (h3 : l.getD kp 0 = nw np) {Q : SR → St σ → Prop}
    (hQ : ∀ s2 (y : Kx V G g0 s2), x.Le x.top NoW y → (∀ a ∈ ds, a.looseBVarsBounded 0 = true ∧ a.fvarRange ≤ np) → Q (.norm (nw ds.length :: l)) s2) :
    wp (PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD (kn + 1) 0 then 1 else 0)) (fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD (kd + 1) 0 + x.getD 0 0 <<< (2 : Nat))) fun v => PM.popS List.tail ((Fd C Nm.prog (nm [120, 111, 95, 98, 118, 98]) [v]).call (fun w => if w = 0 then PM.popS List.tail (((Fd C Nm.prog (nm [120, 111, 95, 102, 118, 103, 101]) [v, x.getD (kp + 1) 0]).call (fun w => PM.pure (SR.norm (w :: v :: x))) PM.throw).seqS fun x => if x.getD 0 0 = 0 then PM.pure (SR.norm (x.set 2 (x.getD 2 0 + 1))) else PM.throw (nm [69, 114, 114]) 18) else PM.throw (nm [69, 114, 114]) 18) PM.throw)) (0 :: l)) Q X s := by
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  refine wp_count (a := 0) (b := kn + 1) (n := ds.length) hl (fun i vs s5 => i ≤ ds.length ∧ vs = nw i :: l ∧ ∃ y : Kx V G g0 s5, x.Le x.top NoW y ∧ ∀ a ∈ ds.take i, a.looseBVarsBounded 0 = true ∧ a.fvarRange ≤ np)
    (fun i vs s2 ⟨h, e, _⟩ => by subst e; exact ⟨h, rfl, h1⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, x, .refl _, fun _ h => (nomatch h)⟩
  rotate_left
  · rintro vs s5 ⟨-, rfl, y, y1, y2⟩
    exact hQ _ y y1 fun a ha => y2 a (by rwa [List.take_length])
  rintro i vs s5 hi ⟨-, rfl, y, y1, y2⟩
  have xd := y1.trans (y.le_dec (k := y.top) (Z := NoW)) y1.top
  obtain ⟨v, v1, v2⟩ := (xd.ts ha (Nat.le_refl _)).ld hi
  refine wp_ev (a := v) (by show ld32 C _ (l.getD kd 0 + nw i <<< (2 : Nat)) = _; rw [h2]; exact v1) (wp_popS ?_)
  rw [Fd_xo_bvb G.hctx]
  refine wp_call ((y.dec.dec.bvb ((y.dec.le_dec (k := 0) (Z := NoW)).den v2)).imp (fun r s6 ⟨z, z1, z2⟩ => ?_) fun _ _ _ q => wp_throw q)
  have xz := xd.trans (y.dec.le_dec.trans z1 (Nat.le_refl _)) xd.top
  have yz := (y.dec.le_dec (k := 0) (Z := NoW)).trans z1 (Nat.zero_le _)
  refine wp_ite (fun q => ?_) fun _ => wp_throw (G.hE _ _)
  refine wp_popS (wp_seqS ?_)
  show wp (PM.call (Fd C Nm.prog _ [v, l.getD kp 0]) _ _) _ _ _
  rw [h3, Fd_xo_fvge G.hctx]
  refine wp_call ((z.dec.fvge ((z.le_dec (k := 0) (Z := NoW)).den (yz.den v2)) hnp).imp (fun r2 s7 ⟨u0, u, u1, u2⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  show wp (if r2 = 0 then _ else _) _ _ _
  refine wp_ite (fun q2 => ?_) fun _ => wp_throw (G.hE _ _)
  rw [u0] at q2
  have q3 := obw0.1 q2
  refine wp_pure ⟨hi, by rw [← e1]; rfl, u, xz.trans (z.le_dec.trans (u1 z.top) (Nat.le_refl _)) xz.top, fun a ha => ?_⟩
  rw [List.take_add_one, List.getElem?_eq_getElem hi] at ha
  rcases List.mem_append.1 ha with h | h
  · exact y2 a h
  · obtain rfl := List.mem_singleton.1 h
    exact ⟨z2 q, by simpa using q3⟩

set_option maxHeartbeats 4000000 in
/-- **A member's name occurs** in some parameter. -/
theorem Kx.anyOcc (x : Kx V G g0 s) {l : List W} (kn kd kt : Nat) {a : W} {ds : List Expr} {names : List Name} (hN : ∃ p, s.mem 292057776272 = p ∧ x.Nma p names) (ha : x.Ts a ds) (hl : ds.length < 2 ^ 32) (h1 : l.getD kn 0 = nw ds.length) (h2 : l.getD kd 0 = a) (h3 : l.getD kt 0 = nw names.length)
    {Q : SR → St σ → Prop} (hQ : ∀ s2 (y : Kx V G g0 s2) (b : W), x.Le x.top NoW y → (b ≠ 0 → ds.any (fun x => x.nestOcc names 0 0) = true) → Q (.norm (b :: nw ds.length :: l)) s2) :
    wp (PM.while (fun x1 _x2 => some (if x1.getD 1 0 < x1.getD (kn + 2) 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD (kd + 2) 0 + x.getD 1 0 <<< (2 : Nat))) fun y => PM.ev (fun s => ld64 C s.mem 292057776272) fun y_1 => (Fd C Nm.prog (nm [120, 111, 95, 110, 101, 115, 116, 95, 111, 99, 99]) [y, y_1, x.getD (kt + 2) 0, 0, 0]).call (fun w => PM.popS List.tail ((if w = 0 then PM.pure (SR.norm (w :: x)) else PM.pure (SR.norm (w :: x.set 0 1))).seqS fun x => PM.pure (SR.norm (x.set 2 (x.getD 2 0 + 1))))) PM.throw) (0 :: 0 :: l)) Q X s := by
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  obtain ⟨p, p1, p2⟩ := hN
  refine wp_count (a := 1) (b := kn + 2) (n := ds.length) hl (fun i vs s5 => i ≤ ds.length ∧ ∃ b : W, vs = b :: nw i :: l ∧ (b ≠ 0 → ds.any (fun x => x.nestOcc names 0 0) = true) ∧ ∃ y : Kx V G g0 s5, x.Le x.top NoW y)
    (fun i vs s2 ⟨h, b, e, _⟩ => by subst e; exact ⟨h, rfl, h1⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, 0, rfl, fun h => absurd rfl h, x, .refl _⟩
  rotate_left
  · rintro vs s5 ⟨-, b, rfl, hb, y, y1⟩
    exact hQ _ y b y1 hb
  rintro i vs s5 hi ⟨-, b, rfl, hb, y, y1⟩
  have xd := y1.trans (y.le_dec (k := y.top) (Z := NoW)) y1.top
  obtain ⟨v, v1, v2⟩ := (xd.ts ha (Nat.le_refl _)).ld hi
  refine wp_ev (a := v) (by show ld32 C _ (l.getD kd 0 + nw i <<< (2 : Nat)) = _; rw [h2]; exact v1) ?_
  have cm : s5.dec.mem 292057776272 = p := (xd.ps _ (by unfold Pst; decide) fun q => q).trans p1
  refine wp_ev ((ld64_dom (G.hA _ (by decide) (by decide) (by decide))).trans (congrArg some cm)) ?_
  show wp (PM.call (Fd C Nm.prog _ [v, p, l.getD kt 0, 0, 0]) _ _) _ _ _
  rw [h3, Fd_xo_nest_occ G.hctx]
  have dd := y.dec.le_dec (k := y.top) (Z := NoW)
  refine wp_call ((y.dec.dec.nestOccW (lo := 0) (hi := 0) (by decide) (Nat.le_refl _) (by decide) (dd.den v2) (.inr (dd.nma (xd.nma p2 (Nat.le_refl _)) (Nat.le_refl _)))).imp (fun r s6 ⟨r0, z, z1, z2⟩ => wp_popS (wp_seqS ?_)) fun _ _ _ q => wp_throw q)
  have xz := xd.trans (dd.trans (z1 y.top) (Nat.le_refl _)) xd.top
  refine wp_ite (fun q => ?_) fun q => ?_
  · refine wp_pure ?_
    show wp _ _ _ _
    exact wp_pure ⟨hi, b, by rw [← e1]; rfl, hb, z, xz⟩
  · refine wp_pure ?_
    show wp _ _ _ _
    refine wp_pure ⟨hi, 1, by rw [← e1]; rfl, fun _ => List.any_eq_true.2 ⟨ds[i], List.getElem_mem hi, ?_⟩, z, xz⟩
    rw [r0] at q
    exact (Bool.not_eq_false _).mp fun h => q (obw0.2 h)

set_option maxHeartbeats 4000000 in
/-- **Every parameter is typed.**  The key's check reads more; here only the state counts. -/
theorem Kx.ixeL (x : Kx V G g0 s) (Y : Gy G) {q : QCtx} {T : Nat → Expr} {p lpp nlp : W} {Lp : List W} (qb : QB x q T p lpp nlp Lp) {l : List W} (kn kd : Nat) {a : W} {ds : List Expr} (ha : x.Ts a ds) (hl : ds.length < 2 ^ 32) (h1 : l.getD kn 0 = nw ds.length) (h2 : l.getD kd 0 = a)
    {Q : SR → St σ → Prop} (hQ : ∀ s2 (y : Kx V G g0 s2), x.Le x.top QsW y → (∀ m, y.P m → x.P m) → Q (.norm (nw ds.length :: l)) s2) :
    wp (PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD (kn + 1) 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD (kd + 1) 0 + x.getD 0 0 <<< (2 : Nat))) fun v => ((Fd C Nm.prog (nm [105, 120, 101, 95, 99, 104, 101, 99, 107]) [v]).call (fun _x_1 => PM.pure (SR.norm x)) PM.throw).seqS fun x => PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1)))) (0 :: l)) Q X s := by
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  refine wp_count (a := 0) (b := kn + 1) (n := ds.length) hl (fun i vs s5 => i ≤ ds.length ∧ vs = nw i :: l ∧ ∃ y : Kx V G g0 s5, x.Le x.top QsW y ∧ ∀ m, y.P m → x.P m)
    (fun i vs s2 ⟨h, e, _⟩ => by subst e; exact ⟨h, rfl, h1⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, x, .refl _, fun _ h => h⟩
  rotate_left
  · rintro vs s5 ⟨-, rfl, y, y1, y2⟩
    exact hQ _ y y1 y2
  rintro i vs s5 hi ⟨-, rfl, y, y1, y2⟩
  have xd := y1.trans (y.le_dec (k := y.top) (Z := QsW)) y1.top
  obtain ⟨v, v1, v2⟩ := (xd.ts ha (Nat.le_refl _)).ld hi
  refine wp_ev (a := v) (by show ld32 C _ (l.getD kd 0 + nw i <<< (2 : Nat)) = _; rw [h2]; exact v1) (wp_seqS ?_)
  rw [Fd_ixe_check G.hctx]
  dsimp only [Nm.l_ixe_check, Nm.s_ixe_check]
  refine wp_call (wp_retS (wp_seqS ?_))
  rw [Fd_q_infer G.hctx]
  have xdd := xd.trans (y.dec.le_dec.trans (y.dec.dec.le_dec (k := y.top) (Z := QsW)) (Nat.le_refl _)) xd.top
  refine wp_call ((y.dec.dec.dec.qInfer Y (qb.qs xdd) (((y.dec.le_dec (k := 0) (Z := NoW)).trans y.dec.dec.le_dec (Nat.le_refl _)).den v2)).imp (fun r s6 h => ?_) fun _ _ _ q => wp_throw (wp_throw q))
  obtain ⟨z, cx, d, us, z1, -, -, -, z5⟩ := h
  refine wp_pure ?_
  show wp _ _ _ _
  refine wp_pure ?_
  show wp _ _ _ _
  refine wp_pure ?_
  show wp _ _ _ _
  exact wp_pure ⟨hi, by rw [← e1]; rfl, z, xdd.trans z1 xdd.top, fun m hm => y2 m (z5 m hm).1⟩

set_option maxHeartbeats 2000000 in
/-- **Two arrays of terms, word by word.** -/
theorem Kx.eqWs (x : Kx V G g0 s) {l : List W} (kn ka kb : Nat) {a b : W} {ds ts : List Expr} (ha : x.Ts a ds) (hb : x.Ts b ts) (he : ds.length = ts.length) (hl : ts.length < 2 ^ 32) (h1 : l.getD kn 0 = nw ts.length) (h2 : l.getD ka 0 = a) (h3 : l.getD kb 0 = b)
    {Q : SR → St σ → Prop} (hQ : ∀ s2 (y : Kx V G g0 s2), (∀ k, x.Le k NoW y) → y.top = x.top → ds = ts → Q (.norm (nw ts.length :: l)) s2) :
    wp (PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD (kn + 1) 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD (ka + 1) 0 + x.getD 0 0 <<< (2 : Nat))) fun v => PM.ev (fun s => ld32 C s.mem (x.getD (kb + 1) 0 + x.getD 0 0 <<< (2 : Nat))) fun v_12 => if v ≠ v_12 then PM.throw (nm [69, 114, 114]) 18 else PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1)))) (0 :: l)) Q X s := by
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  refine wp_count (a := 0) (b := kn + 1) (n := ts.length) hl (fun i vs s5 => i ≤ ts.length ∧ vs = nw i :: l ∧ ds.take i = ts.take i ∧ ∃ y : Kx V G g0 s5, (∀ k, x.Le k NoW y) ∧ y.top = x.top)
    (fun i vs s2 ⟨h, e, _⟩ => by subst e; exact ⟨h, rfl, h1⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, rfl, x, fun _ => .refl _, rfl⟩
  rotate_left
  · rintro vs s5 ⟨-, rfl, y0, y, y1, y2⟩
    refine hQ _ y y1 y2 ?_
    rwa [List.take_of_length_le (Nat.le_of_eq he), List.take_length] at y0
  rintro i vs s5 hi ⟨-, rfl, y0, y, y1, y2⟩
  have xd := fun k => (y1 k).trans (y.le_dec (k := k) (Z := NoW)) (Nat.le_refl _)
  obtain ⟨v, v1, v2⟩ := ((xd _).ts ha (Nat.le_refl _)).ld (j := i) (by omega)
  obtain ⟨u, u1, u2⟩ := ((xd _).ts hb (Nat.le_refl _)).ld hi
  refine wp_ev (a := v) (by show ld32 C _ (l.getD ka 0 + nw i <<< (2 : Nat)) = _; rw [h2]; exact v1) ?_
  refine wp_ev (a := u) (by show ld32 C _ (l.getD kb 0 + nw i <<< (2 : Nat)) = _; rw [h3]; exact u1) ?_
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun q => ?_
  obtain rfl := Classical.not_not.1 q
  refine wp_pure ⟨hi, by rw [← e1]; rfl, ?_, y.dec, xd, y2⟩
  rw [List.take_add_one, List.take_add_one, y0, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega), Bst.D.uniq v2 u2]

set_option maxHeartbeats 2000000 in
/-- **The counts start at zero.** -/
theorem Kx.zeroL (x : Kx V G g0 s) {l : List W} (kn kp : Nat) {p : W} {n : Nat} (hb : x.Buf p (n + 1)) (h8 : p.toNat % 8 = 0) (hn : n < 2 ^ 32) (h1 : l.getD kn 0 = nw n) (h2 : l.getD kp 0 = p)
    {Q : SR → St σ → Prop} (hQ : ∀ s2 (y : Kx V G g0 s2) f, x.Le p.toNat NoW y → y.top = x.top → y.Wa p (n + 1) f → (∀ i, i < n → f i = 0) → Q (.norm (nw n :: l)) s2) :
    wp (PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD (kn + 1) 0 then 1 else 0)) (fun x => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD (kp + 1) 0 + x.getD 0 0 <<< (2 : Nat)) 0) (PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1))))) (0 :: l)) Q X s := by
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  obtain ⟨f0, hf0⟩ := Kx.Wa.none hb
  refine wp_count (a := 0) (b := kn + 1) (n := n) hn (fun i vs s5 => i ≤ n ∧ vs = nw i :: l ∧ ∃ (y : Kx V G g0 s5) (f : Nat → W), x.Le p.toNat NoW y ∧ y.top = x.top ∧ y.Wa p (n + 1) f ∧ ∀ j, j < i → f j = 0)
    (fun i vs s2 ⟨h, e, _⟩ => by subst e; exact ⟨h, rfl, h1⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, x, f0, .refl _, rfl, hf0, fun j h => absurd h (Nat.not_lt_zero _)⟩
  rotate_left
  · rintro vs s5 ⟨-, rfl, y, f, y1, y2, y3, y4⟩
    exact hQ _ y f y1 y2 y3 y4
  rintro i vs s5 hi ⟨-, rfl, y, f, y1, y2, y3, y4⟩
  obtain ⟨m', p1, -, v, v1, v2, v3⟩ := Kx.Wa.put ((y.le_dec (k := y.top) (Z := NoW)).wa y3 (Nat.le_refl _)) (j := i) (by omega) (v := 0) (by decide)
  refine wp_upd (by show ConPanqueque.Lift.st32 C _ (l.getD kp 0 + nw i <<< (2 : Nat)) 0 = _; rw [h2]; exact p1) (wp_pure ?_)
  refine ⟨hi, by rw [← e1]; rfl, v, _, (y1.trans y.le_dec (Nat.le_refl _)).trans (v1 NoW) (by omega), v2.trans y2, v3, fun j hj => ?_⟩
  by_cases q : j = i
  · simp only [ite_eq_left q]
  · simp only [ite_eq_right q]; exact y4 j (by omega)

set_option maxHeartbeats 2000000 in
/-- **Every count is one.** -/
theorem Kx.onesL (x : Kx V G g0 s) {l : List W} (kn kp : Nat) {p : W} {n : Nat} {f : Nat → W} (hw : x.Wa p (n + 1) f) (hn : n < 2 ^ 32) (h1 : l.getD kn 0 = nw n) (h2 : l.getD kp 0 = p)
    {Q : SR → St σ → Prop} (hQ : ∀ s2 (y : Kx V G g0 s2), (∀ k, x.Le k NoW y) → y.top = x.top → (∀ i, i < n → f i = 1) → Q (.norm (nw n :: l)) s2) :
    wp (PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD (kn + 1) 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD (kp + 1) 0 + x.getD 0 0 <<< (2 : Nat))) fun v => if v ≠ 1 then PM.throw (nm [69, 114, 114]) 18 else PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1)))) (0 :: l)) Q X s := by
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  refine wp_count (a := 0) (b := kn + 1) (n := n) hn (fun i vs s5 => i ≤ n ∧ vs = nw i :: l ∧ (∃ y : Kx V G g0 s5, (∀ k, x.Le k NoW y) ∧ y.top = x.top) ∧ ∀ j, j < i → f j = 1)
    (fun i vs s2 ⟨h, e, _⟩ => by subst e; exact ⟨h, rfl, h1⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, ⟨x, fun _ => .refl _, rfl⟩, fun j h => absurd h (Nat.not_lt_zero _)⟩
  rotate_left
  · rintro vs s5 ⟨-, rfl, ⟨y, y1, y2⟩, y4⟩
    exact hQ _ y y1 y2 y4
  rintro i vs s5 hi ⟨-, rfl, ⟨y, y1, y2⟩, y4⟩
  have xd := fun k => (y1 k).trans (y.le_dec (k := k) (Z := NoW)) (Nat.le_refl _)
  refine wp_ev (a := f i) (by show ld32 C _ (l.getD kp 0 + nw i <<< (2 : Nat)) = _; rw [h2]; exact ((xd _).wa hw (Nat.le_refl _)).rd i (by omega)) ?_
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun q => wp_pure ⟨hi, by rw [← e1]; rfl, ⟨y.dec, xd, y2⟩, fun j hj => ?_⟩
  by_cases e : j = i
  · subst e; exact Classical.not_not.1 q
  · exact y4 j (by omega)

set_option maxHeartbeats 2000000 in
/-- **A row of 128 bytes, cleared.** -/
theorem Kx.rowZ (x : Kx V G g0 s) {l : List W} (ka : Nat) {a : W} (h8 : a.toNat % 8 = 0) (hlo : 283467841536 ≤ a.toNat) (hhi : a.toNat + 128 ≤ x.top) (h2 : l.getD ka 0 = a)
    {Q : SR → St σ → Prop} (hQ : ∀ s2 (y : Kx V G g0 s2), x.Le a.toNat NoW y → y.top = x.top → (∀ q : W, q.toNat < a.toNat ∨ a.toNat + 128 ≤ q.toNat → s2.mem q = s.mem q) → Q (.norm (128 :: l)) s2) :
    wp (PM.while (fun x1 _x2 => some (if x1.getD 0 0 < 128 then 1 else 0)) (fun x => PM.upd (fun x_1 => ConPanqueque.Lift.st64 C x_1 (x.getD (ka + 1) 0 + x.getD 0 0) 0) (PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 8))))) (0 :: l)) Q X s := by
  have hx := x.th
  refine wp_while (fun vs s5 => ∃ i, i ≤ 16 ∧ vs = nw (8 * i) :: l ∧ (∀ q : W, q.toNat < a.toNat ∨ a.toNat + 128 ≤ q.toNat → s5.mem q = s.mem q) ∧ ∃ y : Kx V G g0 s5, x.Le a.toNat NoW y ∧ y.top = x.top) ?_ ⟨0, by omega, rfl, fun _ _ => rfl, x, .refl _, rfl⟩
  rintro vs s5 ⟨i, hi, rfl, hm, y, y1, y2⟩
  have hlt : (nw (8 * i) < (128 : W)) ↔ 8 * i < 128 := nw_ltI (j := 128) (by omega) (by decide)
  refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
  · have : ¬ 8 * i < 128 := fun h => if1.1 q (hlt.2 h)
    obtain rfl : i = 16 := by omega
    exact hQ _ y y1 y2 hm
  · have hlt : 8 * i < 128 := Classical.byContradiction fun h => q (if1.2 fun h' => h (hlt.1 h'))
    have ea : (a + nw (8 * i)).toNat = a.toNat + 8 * i := by rw [BitVec.toNat_add, nw_toNat (by omega)]; omega
    obtain ⟨p1, z, z1, z2⟩ := y.dec.sta64 (a := a + nw (8 * i)) 0 (by omega) (by omega) (by omega)
    refine wp_upd (by show ConPanqueque.Lift.st64 C _ (l.getD ka 0 + nw (8 * i)) 0 = _; rw [h2]; exact p1) (wp_pure ⟨i + 1, by omega, ?_, fun r hr => ?_, z, (y1.trans y.le_dec (Nat.le_refl _)).trans z1 (by omega), z2.trans y2⟩)
    · show (nw (8 * i) + nw 8) :: l = _; rw [nwA]; rfl
    · exact (upd1_ne _ _ fun e => by subst e; omega).trans (hm r hr)
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.guardL
#print axioms ConPanqueque.Lift.Front.Kx.anyOcc
#print axioms ConPanqueque.Lift.Front.Kx.ixeL
#print axioms ConPanqueque.Lift.Front.Kx.eqWs
#print axioms ConPanqueque.Lift.Front.Kx.zeroL
#print axioms ConPanqueque.Lift.Front.Kx.onesL
#print axioms ConPanqueque.Lift.Front.Kx.rowZ
