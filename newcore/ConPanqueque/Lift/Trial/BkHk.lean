import ConPanqueque.Lift.Trial.BkHj

/-!
# Trial: a motive read

**`Kx.slotMot`**: a binder whose type ends in a sort names a class by its last binder.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Verify
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The parameter count of an inductive as the reading takes it. -/
def npcOf (env : Env) (names : List Name) (np : Nat) (I : Name) : Nat := if I ∈ names then np else match env.find? I with
  | some (.indInfo _ caps) => caps.nparams
  | _ => 0

/-- The last binder of a telescope, stripped to. -/
theorem strip_last : ∀ (e : Expr), 0 < e.piBinders.1.length → ∃ ds a c, e.stripPis (e.piBinders.1.length - 1) = some (ds, .forallE a c) ∧ e.piBinders.1.getLast? = some a
  | .forallE t b, _ => by
    show ∃ ds a c, (Expr.forallE t b).stripPis (b.piBinders.1.length + 1 - 1) = some (ds, .forallE a c) ∧ (t :: b.piBinders.1).getLast? = some a
    rw [Nat.add_sub_cancel]
    cases hb : b.piBinders.1 with
    | nil => exact ⟨[], t, b, rfl, rfl⟩
    | cons u us =>
      obtain ⟨ds, a, c, h1, h2⟩ := strip_last b (by rw [hb]; exact Nat.succ_pos _)
      rw [hb] at h1 h2
      refine ⟨t :: ds, a, c, ?_, by rw [List.getLast?_cons_cons]; exact h2⟩
      show (Expr.forallE t b).stripPis (us.length + 1) = _
      unfold Expr.stripPis
      rw [show us.length = (u :: us).length - 1 from rfl, h1]; rfl
  | .bvar _, h | .fvar .., h | .sort _, h | .const .., h | .lit _, h | .app .., h | .lam .., h | .letE .., h | .proj .., h => absurd h (Nat.lt_irrefl 0)

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **A motive.** -/
theorem Kx.slotMot (x : Kx V G g0 s) {names : List Name} (hM : x.Mem names) {np : Nat} {lo cap : Nat} {p : W} {sl : List ClassSlot} (hT : x.SlT lo p sl) (hn : sl.length < cap) (hc : p.toNat + 32 * cap ≤ lo)
    {dm rs : W} {D : Expr} (hD : x.D dm D) {u : Level} (hu : D.piResult = .sort u) (hnp : np < 2 ^ 32) (hnm : names.length < 2 ^ 31) {n : Nat} (hN : n = D.piBinders.1.length) (h32 : n < 2 ^ 32) {ncl nmi sv bd nsw rp nr : W} (hk : ncl = nw (motPos sl).length) {mp : List Nat} {d : Nat}
    {Q : SR → St σ → Prop} (hQ0 : ∀ s2, Q (.retv 0) s2)
    (hQ : ∀ s2 (y : Kx V G g0 s2) c, x.Le p.toNat NoW y → isMot c = true → slotRead (npcOf G.env names np) np mp d D = some c → y.SlT lo p (sl ++ [c]) →
      Q (.norm [rs, nw n, p + nw sl.length <<< (5 : Nat), dm, nw np + nw sl.length, nw sl.length, nmi, ncl + 1, p, sv, bd, nsw, rp, nr, nw np]) s2) :
    wp (if nw n = 0 then PM.pure (SR.retv 0) else (Nm.l_xo_strip C 6 (nw n - 1) dm 0).call (fun w_2 => PM.ev (fun x => ld32 C x.mem (w_2 <<< (4 : Nat))) fun v_6 => PM.popS List.tail ((Nm.l_xo_fn C v_6).call (fun w_3 => PM.ev (fun s => ld8 C s.mem (w_3 <<< (4 : Nat) + 12)) fun v_7 => if v_7 ≠ 3 then PM.pure (SR.retv 0) else PM.ev (fun x => ld32 C x.mem (w_3 <<< (4 : Nat))) fun v_8 => PM.ev (fun x => ld32 C x.mem (w_3 <<< (4 : Nat) + 4)) fun v_9 => PM.ev (fun x => ld8 C x.mem (91268055040 + v_9 <<< (4 : Nat) + 9)) fun v_10 => if v_10 = 0 then PM.popS (fun vs => vs.tail.tail.tail.tail) (((Nm.l_ind_member C v_8).call (fun w_4 => if w_4 = 0 then PM.ev (fun s => ld32 C s.mem (98784247808 + v_8 <<< (2 : Nat))) fun v_11 => PM.ev (fun s => ld8 C s.mem (94489280512 + v_11 <<< (7 : Nat))) fun v_12 => if v_12 = 4 then PM.ev (fun s => ld32 C s.mem (98784247808 + v_8 <<< (2 : Nat))) fun v_13 => PM.ev (fun s => ld32 C s.mem (94489280512 + v_13 <<< (7 : Nat) + 28)) fun v_14 => PM.pure (SR.norm (v_14 :: v_9 :: v_8 :: w_3 :: v_6 :: rs :: nw n :: (p + (nw sl.length) <<< (5 : Nat)) :: dm :: ((nw np) + (nw sl.length)) :: [nw sl.length, nmi, ncl, p, sv, bd, nsw, rp, nr, nw np])) else PM.pure (SR.norm (0 :: v_9 :: v_8 :: w_3 :: v_6 :: rs :: nw n :: (p + (nw sl.length) <<< (5 : Nat)) :: dm :: ((nw np) + (nw sl.length)) :: [nw sl.length, nmi, ncl, p, sv, bd, nsw, rp, nr, nw np])) else PM.pure (SR.norm ((nw np) :: v_9 :: v_8 :: w_3 :: v_6 :: rs :: nw n :: (p + (nw sl.length) <<< (5 : Nat)) :: dm :: ((nw np) + (nw sl.length)) :: [nw sl.length, nmi, ncl, p, sv, bd, nsw, rp, nr, nw np]))) PM.throw).seqS fun x => (Nm.l_xo_nargs C (x.getD 4 0)).call (fun w => PM.popS List.tail ((if w < x.getD 0 0 then PM.pure (SR.norm (w :: x.set 0 w)) else PM.pure (SR.norm (w :: x))).seqS fun x => (Nm.l_xalloc C ((x.getD 0 0 + 1) <<< (2 : Nat))).call (fun w => PM.popS List.tail (((Nm.l_xo_args C (x.getD 5 0) w).call (fun _x_1 => PM.pure (SR.norm (w :: x))) PM.throw).seqS fun x => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 9 0) 0) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 9 0 + 4) (x.getD 4 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 9 0 + 8) (x.getD 3 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 9 0 + 12) (x.getD 14 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st64 C x_1 (x.getD 9 0 + 16) (x.getD 0 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 9 0 + 24) (x.getD 2 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 9 0 + 28) 0) (PM.pure (SR.norm (x.set 14 (x.getD 14 0 + 1)))))))))))) PM.throw)) PM.throw) else PM.pure (SR.retv 0)) PM.throw)) PM.throw) Q X s := by
  have x8 := x.t8; have ht := x.th; have xl := x.tl
  obtain ⟨t1, t2, t3, t4, -⟩ := id hT
  refine wp_ite (fun _ => wp_pure (hQ0 _)) fun q0 => ?_
  have n0 : 0 < n := Nat.pos_of_ne_zero fun e => q0 (by rw [e]; rfl)
  obtain ⟨ds0, a, c0, a1, a2⟩ := strip_last D (hN ▸ n0)
  rw [← hN] at a1
  rw [show nw n - 1 = nw (n - 1) from nw_subI (j := 1) n0 h32]
  refine wp_call ((x.dec.strip (k := x.top) bdrPi (n := n - 1) (by omega) ((x.le_dec (k := 0) (Z := NoW)).den hD) (.inl rfl) (.inl rfl)).imp (fun w2 s2 ⟨y, y1, y2, y3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have xy : x.Le x.top NoW y := x.le_dec.trans y1 (Nat.le_refl _)
  rcases y3 with ⟨-, y3⟩ | ⟨-, ds1, b1, y3, -, y4, -⟩
  · exact nomatch a1.symm.trans y3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (a1.symm.trans y3))
  obtain ⟨tg, md, bb, -, l2, -, ⟨-, d', y', e1, m1, -⟩ | ⟨-, no⟩⟩ := y.vPi y4
  rotate_left
  · exact absurd rfl (no _ _)
  cases e1
  refine wp_ev l2 (wp_popS ?_)
  refine y.callR (y.dec.fn ((y.le_dec (k := 0) (Z := NoW)).den m1)) fun h s3 z z1 z2 _ z3 => ?_
  have xz := xy.trans (z1 y.top NoW) xy.top
  have z3 : z.D h a.getAppFn := (z1 0 NoW).den z3
  obtain ⟨tg, i, us, k1, k2, k3, k4⟩ := z.vConst z3
  refine wp_ev k1 (wp_ite (fun _ => wp_pure (hQ0 _)) fun q3 => ?_)
  rcases k4 with ⟨-, I, U, hI, ⟨j, rfl, j27, jI⟩, ju, rfl, -, ju2, jU⟩ | ⟨q4, -⟩
  rotate_left
  · exact absurd (Classical.not_not.1 q3) q4
  obtain ⟨fl, f1, f2⟩ := Kx.Lz.toLs (x := z) ⟨ju, rfl, ju2, jU⟩
  refine wp_ev k2 (wp_ev k3 (wp_ev f1 (wp_ite (fun q5 => ?_) fun _ => wp_pure (hQ0 _))))
  have hU := f2 q5
  have hMz : z.Mem names := xz.mem hM fun _ q => q.elim
  -- the number of parameters
  refine wp_popS (wp_seqS (wp.imp (Q := fun r s4 => (∃ z' : Kx V G g0 s4, z.Le z.top NoW z') ∧ npcOf G.env names np I < 2 ^ 32 ∧ r = SR.norm [nw (npcOf G.env names np I), nw ju, nw j, h, md, rs, nw n, p + nw sl.length <<< (5 : Nat), dm, nw np + nw sl.length, nw sl.length, nmi, ncl, p, sv, bd, nsw, rp, nr, nw np]) ?_ ?_ fun _ _ _ q => q))
  · refine z.callR (MemR.get (Q := z.dec.Q) (names := names) ((z.le_dec (k := 0) (Z := NoW)).mem hMz fun _ q => q.elim) j27) fun w s4 z' z1' _ hm w4 => ?_
    have w4 : w = posW (names.findIdx? (· == I)) := by rw [← jI]; exact w4
    have hz' := z1' z.top NoW
    refine wp_ite (fun q => ?_) fun q => wp_pure ⟨⟨z', hz'⟩, ?_, ?_⟩
    · have hni : I ∉ names := fun hi => by
        have := posW_none (fun j hj => by
          obtain ⟨hj, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hj
          omega) (w4.symm.trans q)
        rw [List.findIdx?_eq_none_iff] at this
        exact absurd (beq_self_eq_true I) (Bool.eq_false_iff.1 (this I hi))
      obtain ⟨r, r1, r2, r3, -, r4⟩ := z'.rowK (c := j) j27
      have jI' : z'.Q.fs.atoms.name j = I := (congrFun hz'.q.name j).trans jI
      rw [jI'] at r2 r3 r4
      refine wp_ev r1 (wp_ev r2 (wp_ite (fun q4 => ?_) fun q4 => wp_pure ⟨⟨z', hz'⟩, ?_, ?_⟩))
      · obtain ⟨cv, caps, hc⟩ := kindOf_ind q4
        obtain ⟨_, _, r5, -, r6, -⟩ := r4 cv caps hc
        have e : npcOf G.env names np I = caps.nparams := by unfold npcOf; rw [ite_eq_right hni, hc]
        exact wp_ev r1 (wp_ev r5 (wp_pure ⟨⟨z', hz'⟩, by omega, by rw [e]⟩))
      all_goals
        have e : npcOf G.env names np I = 0 := by
          unfold npcOf; rw [ite_eq_right hni]
          cases hc : G.env.find? I with
          | none => rfl
          | some ci => cases ci <;> first | rfl | exact absurd (by rw [hc]; rfl) q4
        rw [e]
      · decide
      · rfl
    all_goals
      have e : npcOf G.env names np I = np := by
        unfold npcOf
        refine ite_eq_left (Classical.not_not.1 fun hni => q ?_)
        rw [w4, List.findIdx?_eq_none_iff.2 fun y hy => Bool.eq_false_iff.2 fun e => hni (by have e := eq_of_beq (α := Name) e; rw [← e]; exact hy)]; rfl
      rw [e]
    exact hnp
  rintro r s4 ⟨⟨za, a0⟩, hnpq, rfl⟩
  show wp _ _ _ _
  have xa := xz.trans a0 xz.top
  have hmd : za.D md a := a0.den ((z1 0 NoW).den m1)
  obtain ⟨as, has⟩ : ∃ as, as = a.getAppArgs := ⟨_, rfl⟩
  have hal := za.args_lt _ hmd
  refine za.callR (za.dec.nargs ((za.le_dec (k := 0) (Z := NoW)).den hmd)) fun na s5 c c1 c2 _ hna => ?_
  subst hna
  have xc := xa.trans (c1 za.top NoW) xa.top
  obtain ⟨q, hq⟩ : ∃ q, q = npcOf G.env names np I := ⟨_, rfl⟩
  have hds : (as.take q).length = min q as.length := List.length_take ..
  rw [← hq] at hnpq ⊢
  rw [← has] at hal ⊢
  refine wp_popS (wp_seqS (wp.imp (Q := fun r s6 => s6 = s5 ∧ r = SR.norm [nw as.length, nw (as.take q).length, nw ju, nw j, h, md, rs, nw n, p + nw sl.length <<< (5 : Nat), dm, nw np + nw sl.length, nw sl.length, nmi, ncl, p, sv, bd, nsw, rp, nr, nw np]) ?_ ?_ fun _ _ _ q => q))
  · show wp (if nw as.length < nw q then _ else _) _ _ _
    refine wp_ite (fun q1 => wp_pure ⟨rfl, ?_⟩) fun q1 => wp_pure ⟨rfl, ?_⟩
    · have := (nw_ltI (by omega) hnpq).1 q1
      rw [hds, Nat.min_eq_right (by omega)]; rfl
    · have : ¬ as.length < q := fun q2 => q1 ((nw_ltI (by omega) hnpq).2 q2)
      rw [hds, Nat.min_eq_left (by omega)]
  rintro r _ ⟨rfl, rfl⟩
  show wp (PM.call (Nm.l_xalloc C ((nw as.length + 1) <<< (2 : Nat))) _ _) _ _ _
  refine wp_call ((c.dec.room1 (n := as.length) (by omega)).imp (fun dp s6 ⟨e, e1, e2, e3⟩ => wp_popS (wp_seqS ?_)) fun _ _ _ q => wp_throw q)
  have e2 : dp.toNat = c.top := e2
  have xe := xc.trans (c.le_dec.trans e1 (Nat.le_refl _)) xc.top
  have hce : c.Le c.top NoW e := c.le_dec.trans e1 (Nat.le_refl _)
  have hme : e.D md a := hce.den ((c1 0 NoW).den hmd)
  have hxc := xc.top
  have e8 := e3.1
  show wp (PM.call (Nm.l_xo_args C md dp) _ _) _ _ _
  refine wp_call ((e.dec.args (k := x.top) ((e.le_dec (k := 0) (Z := NoW)).den hme) ⟨e3.1, e3.2.1, by rw [← has]; have := e3.2.2; show _ ≤ e.top; omega⟩ (by omega)).imp (fun _ s7 ⟨_, f, f1, f2, f3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  rw [← has] at f3
  have ef : e.Le x.top NoW f := e.le_dec.trans f1 (Nat.le_refl _)
  have xf := xe.trans ef (Nat.le_refl _)
  have zf := ((a0.trans (c1 za.top NoW) a0.top).trans hce (Nat.le_trans a0.top (c1 za.top NoW).top))
  have hTf : f.SlT lo p sl := xf.slT (Nat.le_refl _) hT
  have hcF : c.Le x.top NoW f := (hce.mono (by omega) fun _ q => q).trans ef (Nat.le_refl _)
  have zF : z.Le x.top NoW f := ((a0.trans (c1 za.top NoW) a0.top).mono xz.top fun _ q => q).trans hcF (Nat.le_refl _)
  -- the row
  have eA := soA_nat (p := p) (i := sl.length) (by omega) (by omega)
  have hft := f.th; have hfl := f.top
  have hnls := nls_lt f.Q
  have hju : (nw ju).toNat < 2 ^ 32 := by
    have := nls_lt z.Q
    rw [nw_toNat (by omega)]; omega
  obtain ⟨m1, p1, m2, p2, m3, p3, m4, p4, m5, p5, m6, p6, m7, p7, -, F, r0, r4, r8, r12, r16, r24⟩ := row32 (C := C) s7.mem (a := soA p sl.length) (by omega) (fun q _ q1 q2 => G.hA _ (by omega) (by omega) (by omega)) (by omega) 0 (nw j) (nw ju) ncl dp (nw (as.take q).length) 0
  refine wp_upd p1 (wp_upd p2 (wp_upd p3 (wp_upd p4 (wp_upd p5 (wp_upd p6 (wp_upd p7 (wp_pure ?_)))))))
  obtain ⟨y9, L, L2, LF, L3⟩ := f.slSnoc hTf hn hc F
  have hmc : (motPos sl).length < 2 ^ 32 := Nat.lt_of_le_of_lt (by unfold motPos; exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_range)) (show sl.length < 2 ^ 32 by omega)
  have hq32 : (as.take q).length < 2 ^ 32 := by omega
  refine hQ _ y9 (.motive ⟨I, U, as.take q⟩) ((xf.mono (by omega) fun _ q => q).trans L (Nat.le_refl _)) rfl ?_ (L3 _ ⟨?_, ⟨nw j, ?_, ?_⟩, ⟨nw ju, ?_, ?_⟩, ?_, ⟨dp, r16, ?_, by omega⟩, ?_, hq32⟩)
  · unfold slotRead
    rw [hu, a2, has, hq]
    show (match a.getAppFn with | .const I us => _ | _ => _) = _
    rw [hI]
  · exact r0
  · rw [r4, lo32_small (by rw [nw_toNat (by omega)]; omega)]
  · exact L.nm (zF.nm ⟨j, rfl, j27, jI⟩)
  · rw [r8, lo32_small hju]
  · exact L.lvs (zF.lvs hU)
  · rw [r12, hk, lo32_small (by rw [nw_toNat hmc]; exact hmc)]
  · refine LF.ts L (Kx.Ts.front f3 (by show (as.take q).length ≤ as.length; omega) fun j hj => List.getElem_take ..) fun a a1 _ => by omega
  · exact r24.trans (congrArg some (lo32_small (by rw [nw_toNat hq32]; exact hq32)))
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.slotMot
