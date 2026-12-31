import ConPanqueque.Lift.Trial.BkInds
import ConPanqueque.NM.Blk.Ctors

/-!
# Trial: the sorts of fields

**`Kx.lvLeq`**: `lv_leq` = `Level.leq`.  **`Kx.fieldSorts`**: `ind_field_sorts`: the universes of the types of an array
of free variables.  **`FsR.run`**: = `checkStructFieldSortsI` over the true answers.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms)
open NM.Blk (QCtx Asked CovX QHasT semOps)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- `max u v = v` says `u ≤ v`. -/
theorem leq_max (u v : Level) : Level.isEquiv (.max u v) v = Level.leq u v := by
  refine Bool.eq_iff_iff.2 ?_
  rw [Level.isEquiv_iff, Level.leq_iff]
  refine forall_congr' fun φ => ?_
  show Nat.max _ _ = _ ↔ _
  exact ⟨fun h => h ▸ Nat.le_max_left _ _, Nat.max_eq_right⟩

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

theorem Kx.Lv.fun {x : Kx V G g0 s} {w : W} {u v : Level} (h : x.Lv w u) (h' : x.Lv w v) : u = v := by
  obtain ⟨i, e, h1, h2⟩ := h
  obtain ⟨j, e', h3, h4⟩ := h'
  have hc := nl_lt x.Q
  obtain rfl : i = j := nw_inj (a := i) (b := j) (by omega) (by omega) (e.symm.trans e')
  exact h2.symm.trans h4

/-- **The maximum of two levels.** -/
theorem Kx.lvMax (x : Kx V G g0 s) {a b : W} {u v : Level} (ha : x.Lv a u) (hb : x.Lv b v) : wp (Nm.l_lv_mk C 2 a b) (x.Ret NoW fun w _ y => y.Lv w (.max u v)) X s := by
  obtain ⟨i, rfl, i1, rfl⟩ := ha
  obtain ⟨j, rfl, j1, rfl⟩ := hb
  have hb : Blt V NoW (And2 (And2 (LvR (nw i) (x.Q.fs.atoms.lvl i)) (LvR (nw j) (x.Q.fs.atoms.lvl j))) (And2 NoR XoT)) x.Q (fun _ => True) [] s :=
    ⟨x.g, [], x.Q, .nil fun _ => trivial, .refl _, ⟨⟨⟨i, rfl, i1, rfl⟩, ⟨j, rfl, j1, rfl⟩⟩, trivial, x.tab _ (.head _)⟩, fun _ h => nomatch h⟩
  have hc := nl_lt x.Q
  refine (hb.lvmk (t := 2) (x := i) (y := j) (u := .max (x.Q.fs.atoms.lvl i) (x.Q.fs.atoms.lvl j)) fun Q hr _ => ?_).imp (fun w s2 q => ?_) fun _ _ _ h => h
  · obtain ⟨⟨⟨i', e1, e2, e3⟩, ⟨j', f1, f2, f3⟩⟩, -⟩ := hr
    have hc' := nl_lt Q
    obtain rfl : i = i' := nw_inj (a := i) (b := i') (by omega) (by omega) e1
    obtain rfl : j = j' := nw_inj (a := j) (b := j') (by omega) (by omega) f1
    exact ⟨.inr (.inl ⟨rfl, e2, f2, by rw [e3, f3]⟩), ⟨i, e2, e3⟩, ⟨j, f2, f3⟩⟩
  · obtain ⟨y, h1, -, -, -, h5⟩ := x.backQ q (fun _ h => h.elim) fun _ _ _ h => h.1.2.2
    exact ⟨y, h1 _, h5.2⟩

/-- **`lv_leq`.** -/
theorem Kx.lvLeq (x : Kx V G g0 s) {a b : W} {u v : Level} (ha : x.Lv a u) (hb : x.Lv b v) :
    wp (Nm.l_lv_leq C a b) (fun w s' => ∃ y : Kx V G g0 s', x.Le x.top NoW y ∧ w = if Level.leq u v = true then 1 else 0) X s := by
  dsimp only [Nm.l_lv_leq, Nm.s_lv_leq]
  refine wp_ite (fun e => wp_pure ⟨x, .refl _, ?_⟩) fun _ => ?_
  · subst e
    obtain rfl := ha.fun hb
    rw [ite_eq_left (Level.leq_iff.2 fun _ => Nat.le_refl _)]
  refine wp_retS (x.call (x.dec.lvMax ((x.le_dec (k := 0) (Z := NoW)).lv ha) ((x.le_dec (k := 0) (Z := NoW)).lv hb)) fun m s1 y y1 y2 => wp_popS (wp_call ((y.dec.lvEq ((y.le_dec (k := 0) (Z := NoW)).lv y2) ((y.le_dec (k := 0) (Z := NoW)).lv (y1.lv hb))).imp (fun r s2 ⟨z, z1, z2, z3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)))
  exact ⟨z, (y1.trans y.le_dec y1.top).trans (z1 _) y1.top, by rw [z3, leq_max]⟩

/-! ### The sorts of fields -/

/-- **What the test of the fields `ts` says.** -/
def FsR (env : Env) (M : Name → List Nat → V) (q : QCtx) (T : Nat → Expr) (isp lg : Bool) (s0 : Level) (ts is : List Expr) : Prop :=
  ts ≠ [] → ∃ cx d us, Asked env M q T cx d 0 us (.sort .zero) (.sort .zero) ∧ (∀ i, d ≤ i → cx i = none) ∧ (∀ t ∈ ts, CovX cx t) ∧
    ∀ j (hj : j < ts.length) i U, ts[j] = .fvar i U → (isp = false → Level.leq (us.getD (q.nq + i) .zero) s0 = true) ∧ (isp = true → lg = true → Level.isEquiv (us.getD (q.nq + i) .zero) .zero = true ∨ ts[j] ∈ is)

/-- **The test as `checkStructFieldSortsI`.** -/
theorem FsR.run {env env' : Env} {M : Name → List Nat → V} {q : QCtx} {T : Nat → Expr} {isp lg : Bool} {s0 : Level} {ts is : List Expr} (h : FsR env M q T isp lg s0 ts is) (hq : QHasT q T env') {nP : Nat}
    (hv : ∀ j (hj : j < ts.length), ∃ U, ts[j] = .fvar (nP + j) U) (hr : ∀ t ∈ ts, t.fvarTypeD.constsResolve env' = true) (hb : ∀ t ∈ ts, t.fvarTypeD.looseBVarsBounded 0 = true) :
    checkStructFieldSortsI (semOps V env M s0) env' isp lg s0 nP ts is ts.length = .ok () := by
  by_cases h0 : ts = []
  · subst h0; rfl
  obtain ⟨cx, d, us, h1, h2, h3, h4⟩ := h h0
  refine NM.Blk.fieldSorts_ok fun j hj => ?_
  obtain ⟨U, e⟩ := hv j hj
  have hm := List.getElem_mem hj
  have hc : cx (nP + j) = some U := h3 _ hm (nP + j, U) (by rw [e, Expr.fvarLeaves]; exact List.mem_cons_self)
  have hi := h1.dom hq h2 hc (by have := hr _ hm; rw [e] at this; exact this) (by have := hb _ hm; rw [e] at this; exact this) (nP + j)
  obtain ⟨t1, t2⟩ := h4 j hj _ _ e
  obtain ⟨ty, v, a1, a2, a3, a4⟩ := NM.Blk.sortTest (s := s0) (fv := ts[j]) (idx := is) hi t1 fun a b => (t2 a b).imp id fun q => List.contains_iff_mem.2 q
  exact ⟨ts[j], ty, v, List.getElem?_eq_getElem hj, by rw [e]; exact a1, a2, a3, a4⟩

theorem Kx.D.fvi {x : Kx V G g0 s} {N : W} {i : Nat} {T : Expr} (h : x.D N (.fvar i T)) : ld32 C s.mem (N <<< (4 : Nat)) = some (nw i) ∧ i < 2 ^ 32 := by
  obtain ⟨_, a, b, c, r, -, v⟩ := Den.view h
  cases v with
  | fvar e g1 o1 h1 => exact ⟨e ▸ r.a, g1⟩

theorem Fd_lv_leq (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [108, 118, 95, 108, 101, 113]) [a, b] = Nm.l_lv_leq C a b := by unfold Fd; rw [Nm.F_lv_leq hctx]; rfl
theorem Fd_q_sorts (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [113, 95, 115, 111, 114, 116, 115]) [a, b] = Nm.l_q_sorts C a b := by unfold Fd; rw [Nm.F_q_sorts hctx]; rfl
theorem Fd_fieldSorts (hctx : CtxOK C Nm.prog Nm.exns) (a b c d e f g : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 102, 105, 101, 108, 100, 95, 115, 111, 114, 116, 115]) [a, b, c, d, e, f, g] = Nm.l_ind_field_sorts C a b c d e f g := by unfold Fd; rw [Nm.F_ind_field_sorts hctx]; rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`ind_field_sorts`.** -/
theorem Kx.fieldSorts (x : Kx V G g0 s) (Y : Gy G) {q : QCtx} {T : Nat → Expr} {p lpp nlp : W} {Lp : List W} (h : QB x q T p lpp nlp Lp) {iw lw sw fvs idx : W} {isp lg : Bool} (hisp : iw = 0 ↔ isp = false) (hlw : lw = 0 ↔ lg = false)
    {s0 : Level} (hs : x.Lv sw s0) {ts is : List Expr} (hf : x.Ts fvs ts) (hn : ts.length < 2 ^ 32) (hv : ∀ t ∈ ts, ∃ i T, t = .fvar i T) (hi : x.Ts idx is) (hin : is.length < 2 ^ 32) :
    wp (Nm.l_ind_field_sorts C iw lw sw fvs (nw ts.length) idx (nw is.length)) (fun _ s' => ∃ y : Kx V G g0 s', x.Le x.top QsW y ∧ ∀ m, y.P m → x.P m ∧ FsR G.env m.M q T isp lg s0 ts is) X s := by
  dsimp only [Nm.l_ind_field_sorts, Nm.s_ind_field_sorts]
  refine wp_ite (fun e => wp_pure ⟨x, .refl _, fun m hm => ⟨hm, fun h0 => absurd (List.length_eq_zero_iff.1 ((nwZ (by omega)).1 e)) h0⟩⟩) fun e0 => wp_retS ?_
  rw [Fd_q_sorts G.hctx]
  have xd : x.Le x.top NoW x.dec := x.le_dec
  refine wp_call ((x.dec.qSorts Y (h.no xd (Nat.le_refl _)) (xd.ts hf (Nat.le_refl _)) hn).imp (fun r s1 ⟨z, cx, d, us, z1, z2, z3, z4, z5, z6⟩ => wp_popS (wp_seqS ?_)) fun _ _ _ q => wp_throw q)
  have xz : x.Le x.top QsW z := xd.no.trans z1 (Nat.le_refl _)
  have hdt : ∀ j (hj : j < ts.length) i U, ts[j] = .fvar i U → i < d := fun j hj i U e => by
    have hc : cx i = some U := z5 _ (List.getElem_mem hj) (i, U) (by rw [e, Expr.fvarLeaves]; exact List.mem_cons_self)
    exact Nat.lt_of_not_le fun q => by rw [z3 i q] at hc; exact nomatch hc
  let P : Nat → Prop := fun j => ∀ i U, ts[j]? = some (.fvar i U) → (isp = false → Level.leq (us.getD (q.nq + i) .zero) s0 = true) ∧ (isp = true → lg = true → Level.isEquiv (us.getD (q.nq + i) .zero) .zero = true ∨ .fvar i U ∈ is)
  refine wp_while (fun vs s2 => ∃ (y : Kx V G g0 s2) (j : Nat), vs = [r, nw j, iw, lw, sw, fvs, nw ts.length, idx, nw is.length] ∧ j ≤ ts.length ∧ z.Le z.top NoW y ∧ ∀ t, j ≤ t → t < ts.length → P t) ?_
    ⟨z, ts.length, rfl, Nat.le_refl _, .refl _, fun t t1 t2 => by omega⟩
  rintro vs s2 ⟨y, j, rfl, hj, y1, y2⟩
  refine ⟨_, rfl, fun c => ?_, fun c => ?_⟩
  · obtain rfl : j = 0 := (nwZ (by omega)).1 c
    show wp _ _ _ _
    refine wp_pure ⟨y, xz.trans y1.no xz.top, fun m hm => ⟨(z6 m (y1.p m hm)).1, fun _ => ⟨cx, d, us, (z6 m (y1.p m hm)).2, z3, z5, fun t ht i U e => ?_⟩⟩⟩
    have := y2 t (Nat.zero_le _) ht i U (by rw [List.getElem?_eq_getElem ht, e])
    rw [e]; exact this
  have hj0 : j ≠ 0 := fun q => c (by rw [q]; rfl)
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hjt : j < ts.length := by omega
  have e1 : nw (j + 1) - 1 = nw j := nw_subI (i := j + 1) (j := 1) (by omega) (by omega)
  have yd : y.Le y.top NoW y.dec := y.le_dec
  have xy : x.Le x.top QsW y := xz.trans y1.no xz.top
  have zd : z.Le z.top NoW y.dec := y1.trans yd y1.top
  obtain ⟨w1, a1, a2⟩ := ((xy.trans yd.no xy.top).ts hf (Nat.le_refl _)).ld hjt
  obtain ⟨i, U, e⟩ := hv _ (List.getElem_mem hjt)
  have hid := hdt j hjt i U e
  have a3 := a2
  rw [e] at a3
  obtain ⟨b1, b2⟩ := a3.fvi
  obtain ⟨w2, c1, c2⟩ := (z4.mv zd (Nat.le_refl _)).at (j := i) (by omega)
  show wp (PM.ev (fun x_1 => ld32 C x_1.mem (fvs + (nw (j + 1) - 1) <<< (2 : Nat))) _) _ _ _
  rw [e1]
  -- the invariant after the field
  have next : ∀ {s3 : St σ} (v : Kx V G g0 s3), y.Le y.top NoW v → P j → ∃ (y' : Kx V G g0 s3) (j' : Nat), [r, nw (j + 1) - 1, iw, lw, sw, fvs, nw ts.length, idx, nw is.length] = [r, nw j', iw, lw, sw, fvs, nw ts.length, idx, nw is.length] ∧ j' ≤ ts.length ∧ z.Le z.top NoW y' ∧ ∀ t, j' ≤ t → t < ts.length → P t :=
    fun v v1 hP => ⟨v, j, by rw [e1], by omega, y1.trans v1 y1.top, fun t t1 t2 => by
      by_cases q : t = j
      · exact q ▸ hP
      · exact y2 t (by omega) t2⟩
  have hPj : ((isp = false → Level.leq (us.getD (q.nq + i) .zero) s0 = true) ∧ (isp = true → lg = true → Level.isEquiv (us.getD (q.nq + i) .zero) .zero = true ∨ ts[j] ∈ is)) → P j := fun hp i' U' q => by
    rw [List.getElem?_eq_getElem hjt, e] at q
    obtain ⟨rfl, rfl⟩ := Expr.fvar.inj (Option.some.inj q)
    rw [e] at hp; exact hp
  refine wp_ev a1 (wp_ev b1 (wp_ev c1 (wp_ite (fun g => wp_popS ?_) fun g => wp_ite (fun g2 => wp_pure ?_) fun g2 => wp_popS ?_)))
  · -- outside `Prop`
    show wp (PM.call (Fd C Nm.prog _ [w2, sw]) _ _) _ _ _
    rw [Fd_lv_leq G.hctx]
    refine wp_call ((y.dec.dec.lvLeq ((y.dec.le_dec (k := 0) (Z := NoW)).lv c2) ((y.dec.le_dec (k := 0) (Z := NoW)).lv (yd.lv (xy.lv hs)))).imp (fun o s3 ⟨v, v1, v3⟩ => wp_ite (fun _ => wp_throw (G.hE _ _)) fun o0 => wp_pure ?_) fun _ _ _ q => wp_throw q)
    have ip := hisp.1 g
    exact next v ((yd.trans y.dec.le_dec yd.top).trans v1 (Nat.le_refl _)) (hPj ⟨fun _ => Classical.byContradiction fun q => o0 (by rw [v3]; exact if1.2 q), fun q => by rw [ip] at q; exact nomatch q⟩)
  · have il : isp ≠ false := fun q => g (hisp.2 q)
    have lf := hlw.1 g2
    exact next y.dec yd (hPj ⟨fun q => absurd q il, fun _ q => by rw [lf] at q; exact nomatch q⟩)
  · have il : isp ≠ false := fun q => g (hisp.2 q)
    show wp (PM.call (Fd C Nm.prog _ [w2, 0]) _ _) _ _ _
    refine wp_call ((y.dec.dec.lvEq ((y.dec.le_dec (k := 0) (Z := NoW)).lv c2) y.dec.dec.lv0).imp (fun o s3 ⟨v, v1, v2, v3⟩ => ?_) fun _ _ _ q => wp_throw q)
    have yv : y.Le y.top NoW v := (yd.trans y.dec.le_dec yd.top).trans (v1 _) (Nat.le_refl _)
    refine wp_ite (fun o0 => wp_popS (wp_seqS ?_)) fun o0 => wp_pure (next v yv (hPj ⟨fun q => absurd q il, fun _ _ => .inl (Classical.byContradiction fun q => o0 (by rw [v3]; exact if1.2 q))⟩))
    -- is the field an index?
    have xv : x.Le x.top QsW v := xy.trans yv.no xy.top
    refine wp_while (fun vs s4 => ∃ (k : Nat) (fd : W), vs = [fd, nw k, o, w2, w1, r, nw (j + 1) - 1, iw, lw, sw, fvs, nw ts.length, idx, nw is.length] ∧ k ≤ is.length ∧ (s4.mem = s3.mem ∧ s4.ffi = s3.ffi) ∧ (fd ≠ 0 → ts[j] ∈ is)) ?_
      ⟨0, 0, rfl, Nat.zero_le _, ⟨rfl, rfl⟩, fun q => absurd rfl q⟩
    rintro vs s4 ⟨k, fd, rfl, hk, ⟨m1, m2⟩, hfd⟩
    refine ⟨_, rfl, fun c => ?_, fun c => ?_⟩
    · show wp (ite (fd = 0) _ _) _ _ _
      refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun q => wp_pure ?_
      exact next (v.still m1 m2) (yv.trans (v.le_still m1 m2) yv.top) (hPj ⟨fun q => absurd q il, fun _ _ => .inr (hfd q)⟩)
    · have hkl : k < is.length := (nw_ltI (by omega) (by omega)).1 (Classical.not_not.1 fun q => c (if1.2 q))
      obtain ⟨w3, d1, d2⟩ := (xv.ts hi (Nat.le_refl _)).ld hkl
      show wp (PM.ev (fun s => ld32 C s.mem (idx + nw k <<< (2 : Nat))) _) _ _ _
      refine wp_ev (a := w3) (by show ld32 C s4.mem _ = _; rw [m1]; exact d1) ?_
      have ek : nw k + 1 = nw (k + 1) := by rw [← nwA]; rfl
      refine wp_seqS (wp_ite (fun q => wp_pure (wp_pure ⟨k + 1, 1, ?_, hkl, ⟨m1, m2⟩, fun _ => ?_⟩)) fun q => wp_pure (wp_pure ⟨k + 1, fd, ?_, hkl, ⟨m1, m2⟩, hfd⟩))
      · show [1, nw k + 1, _, _, _, _, _, _, _, _, _, _, _, _] = _; rw [ek]
      · have q : w3 = w1 := q
        subst q
        rw [Den.uniq (yv.den (show y.D w3 ts[j] from a2)) d2]
        exact List.getElem_mem hkl
      · show [fd, nw k + 1, _, _, _, _, _, _, _, _, _, _, _, _] = _; rw [ek]
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.lvLeq
#print axioms ConPanqueque.Lift.Front.FsR.run
#print axioms ConPanqueque.Lift.Front.Kx.fieldSorts
