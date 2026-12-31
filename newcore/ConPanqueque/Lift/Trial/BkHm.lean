import ConPanqueque.Lift.Trial.BkHl

/-!
# Trial: a minor premise read

**`Kx.slotMin`**.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Verify
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- A minor premise, put together. -/
theorem classReadMinor_of {np : Nat} {mp : List Nat} {d n : Nat} {D r a : Expr} {fvs : List Expr} {p' c : Nat} {U : Expr} {K : Name} {us : List Level} (h1 : openPisAtFvars D.piBinders.1.length D d = some (fvs, r)) (h2 : r.getAppFn = .fvar p' U)
    (h3 : classOfMotiveVar np mp p' = some c) (h4 : r.getAppArgs.getLast? = some a) (h5 : a.getAppFn = .const K us) (hn : fvs.length = n) : classReadMinor np mp d D = some (.minor c K (ihsF np mp d fvs n)) := by
  subst hn
  unfold classReadMinor
  simp only [bind, h1, Option.bind_some]
  rw [h2]
  simp only [h3, h4, Option.bind_some]
  rw [h5]
  rfl

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

theorem Kx.room8 (x : Kx V G g0 s) {n : Nat} (hn : n < 2 ^ 32) : wp (Nm.l_xalloc C ((nw n + 1) <<< (3 : Nat))) (fun p s' => ∃ y : Kx V G g0 s', x.Le x.top NoW y ∧ p.toNat = x.top ∧ y.Buf p (2 * (n + 1))) X s := by
  have e : (nw n + 1) <<< (3 : Nat) = nw (4 * (2 * (n + 1))) := by
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show nw n + 1 = nw (n + 1) from (BitVec.ofNat_add ..).symm]
    unfold nw; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [e]
  have := x.t8; have := x.tl
  exact (xalloc_wp x (n := 4 * (2 * (n + 1))) (by omega)).imp (fun p s2 ⟨y, y1, y2, y3, _⟩ => ⟨y, y1, y2, by have y2 : p.toNat = x.top := y2; omega, by have y2 : p.toNat = x.top := y2; omega, by have y2 : p.toNat = x.top := y2; have y3 : x.top + 4 * (2 * (n + 1)) ≤ y.top := y3; omega⟩) fun _ _ _ q => q

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **A minor premise.** -/
theorem Kx.slotMin (x : Kx V G g0 s) {np : Nat} (hnp : s.mem 292057776168 = nw np) (hnp2 : np < 2 ^ 31) {p : W} (hp : s.mem 292057776448 = p) {lo cap : Nat} {sl : List ClassSlot} (hT : x.SlT lo p sl) (hn : sl.length < cap) (hc : p.toNat + 32 * cap ≤ lo)
    {dm rs : W} {D : Expr} (hD : x.D dm D) (hu : ∀ u, D.piResult ≠ .sort u) {n : Nat} (hN : n = D.piBinders.1.length) (h32 : n < 2 ^ 32) {ncl nmi sv bd nsw rp nr : W} {nPc : Name → Nat}
    {Q : SR → St σ → Prop} (hQ0 : ∀ s2, Q (.retv 0) s2)
    (hQ : ∀ s2 (y : Kx V G g0 s2) c, x.Le p.toNat NoW y → isMot c = false → slotRead nPc np (motPos sl) (np + sl.length) D = some c → y.SlT lo p (sl ++ [c]) →
      Q (.norm [rs, nw n, p + nw sl.length <<< (5 : Nat), dm, nw np + nw sl.length, nw sl.length, nmi + 1, ncl, p, sv, bd, nsw, rp, nr, nw np]) s2) :
    wp ((Nm.l_xalloc C ((nw n + 1) <<< (2 : Nat))).call (fun w_2 => PM.popS List.tail ((Fd C Nm.prog (nm [105, 120, 95, 111, 112, 101, 110, 95, 112, 105, 115]) [nw n, dm, (nw np) + (nw sl.length), w_2]).call (fun w_3 => if w_3 = 0 then PM.pure (SR.retv 0) else PM.popS List.tail ((Nm.l_xo_fn C w_3).call (fun w_4 => PM.ev (fun s => ld8 C s.mem (w_4 <<< (4 : Nat) + 12)) fun v_6 => if v_6 ≠ 13 then PM.pure (SR.retv 0) else PM.ev (fun s => ld32 C s.mem (w_4 <<< (4 : Nat))) fun v_7 => PM.popS List.tail ((Nm.l_ind_class_of_var C v_7 ((nw sl.length))).call (fun w_5 => if w_5 = 0 then PM.pure (SR.retv 0) else PM.ev (fun s => ld8 C s.mem (w_3 <<< (4 : Nat) + 12)) fun v_8 => if v_8 ≠ 4 then PM.pure (SR.retv 0) else PM.ev (fun s => ld32 C s.mem (w_3 <<< (4 : Nat) + 4)) fun v_9 => PM.popS List.tail ((Nm.l_xo_fn C v_9).call (fun w_6 => PM.ev (fun s => ld8 C s.mem (w_6 <<< (4 : Nat) + 12)) fun v_10 => if v_10 ≠ 3 then PM.pure (SR.retv 0) else PM.popS List.tail ((Nm.l_xalloc C ((nw n + 1) <<< (3 : Nat))).call (fun w_7 => PM.popS (fun vs => vs.tail.tail.tail) ((PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 9 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 7 0 + x.getD 0 0 <<< (2 : Nat))) fun y => PM.ev (fun s => ld32 C s.mem (y <<< (4 : Nat) + 4)) fun y => (Nm.l_ix_pi_result C y).call (fun w => PM.popS List.tail ((Nm.l_xo_fn C w).call (fun w_8 => PM.ev (fun s => ld8 C s.mem (w_8 <<< (4 : Nat) + 12)) fun v => PM.popS List.tail ((if v = 13 then PM.ev (fun s => ld32 C s.mem (w_8 <<< (4 : Nat))) fun y => (Nm.l_ind_class_of_var C y (x.getD 13 0)).call (fun w_9 => if w_9 = 0 then PM.pure (SR.norm (w_8 :: w :: x)) else PM.ev (fun s => ld8 C s.mem (w <<< (4 : Nat) + 12)) fun v => if v = 4 then PM.ev (fun s => ld32 C s.mem (w <<< (4 : Nat) + 4)) fun v => PM.popS List.tail ((Nm.l_xo_fn C v).call (fun w_10 => PM.ev (fun s => ld8 C s.mem (w_10 <<< (4 : Nat) + 12)) fun v => if v = 13 then PM.ev (fun s => ld32 C s.mem (w_10 <<< (4 : Nat))) fun v => if x.getD 12 0 ≤ v then PM.ev (fun s => ld32 C s.mem (w_10 <<< (4 : Nat))) fun v => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 2 0 + x.getD 1 0 <<< (3 : Nat)) (v - x.getD 12 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 2 0 + x.getD 1 0 <<< (3 : Nat) + 4) (w_9 - 1)) (PM.pure (SR.norm (w_9 :: w_8 :: w :: x.set 1 (x.getD 1 0 + 1))))) else PM.pure (SR.norm (w_9 :: w_8 :: w :: x)) else PM.pure (SR.norm (w_9 :: w_8 :: w :: x))) PM.throw) else PM.pure (SR.norm (w_8 :: w :: x))) PM.throw else PM.pure (SR.norm (w_8 :: w :: x))).seqS fun x => PM.pure (SR.norm (x.set 2 (x.getD 2 0 + 1))))) PM.throw)) PM.throw) (0 :: 0 :: w_7 :: w_6 :: w_5 :: w_4 :: w_3 :: w_2 :: rs :: nw n :: (p + (nw sl.length) <<< (5 : Nat)) :: dm :: ((nw np) + (nw sl.length)) :: [nw sl.length, nmi, ncl, p, sv, bd, nsw, rp, nr, nw np])).seqS fun x => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 10 0) 1) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 10 0 + 4) (x.getD 4 0 - 1)) (PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 3 0 <<< (4 : Nat))) fun v => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 10 0 + 8) v) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 10 0 + 12) 0) (PM.upd (fun x_1 => ConPanqueque.Lift.st64 C x_1 (x.getD 10 0 + 16) (x.getD 2 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 10 0 + 24) (x.getD 1 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 10 0 + 28) 0) (PM.pure (SR.norm (x.set 14 (x.getD 14 0 + 1)))))))))))) PM.throw)) PM.throw)) PM.throw)) PM.throw)) PM.throw)) PM.throw) Q X s := by
  have x8 := x.t8; have ht := x.th; have xl := x.tl
  obtain ⟨t1, t2, t3, t4, -⟩ := id hT
  have hsl : sl.length < 2 ^ 28 := by omega
  refine wp_call ((x.dec.room1 (n := n) h32).imp (fun fv s1 ⟨a, a1, a2, a3⟩ => wp_popS ?_) fun _ _ _ q => wp_throw q)
  have a2 : fv.toNat = x.top := a2
  have xa : x.Le x.top NoW a := x.le_dec.trans a1 (Nat.le_refl _)
  rw [Fd_ix_open_pis G.hctx, nwA]
  simp only [nwA] at hQ
  refine wp_call ((a.dec.openPis (k := x.top) h32 (i := np + sl.length) (by omega) ((a.le_dec (k := 0) (Z := NoW)).den (xa.den hD)) ⟨a3.1, a3.2.1, by have := a3.2.2; show _ ≤ a.top; omega⟩ (by omega)).imp (fun cn s2 ⟨y, y1, y2⟩ => ?_) fun _ _ _ q => wp_throw q)
  have xy := xa.trans (a.le_dec.trans y1 (Nat.le_refl _)) (Nat.le_refl _)
  refine wp_ite (fun _ => wp_pure (hQ0 _)) fun q0 => ?_
  rcases y2 with ⟨q, -⟩ | ⟨-, fvs, r, o1, o2, o3, o4⟩
  · exact absurd q q0
  refine wp_popS (y.callR (y.dec.fn ((y.le_dec (k := 0) (Z := NoW)).den o3)) fun hw s3 b b1 b1t _ hh => ?_)
  have hh : b.D hw r.getAppFn := (b1 0 NoW).den hh
  have xb := xy.trans (b1 y.top NoW) xy.top
  obtain ⟨tg, g1, g2⟩ := hh.tagV
  refine wp_ev g1 (wp_ite (fun _ => wp_pure (hQ0 _)) fun q13 => ?_)
  obtain ⟨p', U, hr⟩ := g2.1 (Classical.not_not.1 q13)
  rw [hr] at hh
  obtain ⟨g3, hp32⟩ := hh.fvi
  have pos : ∀ {s6 : St σ} (u : Kx V G g0 s6), x.Le x.top NoW u → s6.mem 292057776168 = nw np ∧ s6.mem 292057776448 = p := fun u h => ⟨(h.ps _ (by unfold Pst; decide) fun q => q).trans hnp, (h.ps _ (by unfold Pst; decide) fun q => q).trans hp⟩
  have xbd := xb.trans (b.le_dec (k := b.top) (Z := NoW)) xb.top
  obtain ⟨c1, c2⟩ := pos b.dec xbd
  refine wp_ev g3 (wp_popS (b.callR (b.dec.classVar c1 (by omega) c2 (xbd.slT (Nat.le_refl _) hT) hp32) fun cw s4 e e1 e1t _ hw => ?_))
  refine wp_ite (fun _ => wp_pure (hQ0 _)) fun qc => ?_
  have xe := xb.trans (e1 b.top NoW) xb.top
  obtain ⟨c, hcl⟩ : ∃ c, classOfMotiveVar np (motPos sl) p' = some c := by
    cases hcl : classOfMotiveVar np (motPos sl) p' with
    | none => rw [hcl] at hw; exact absurd hw qc
    | some c => exact ⟨c, rfl⟩
  rw [hcl] at hw
  have hcs : c < sl.length := by
    rw [classOf_eq] at hcl
    split at hcl
    · exact slCls_lt hcl
    · exact nomatch hcl
  have yb := (b1 y.top NoW).trans (e1 b.top NoW) (b1 y.top NoW).top
  obtain ⟨tg, _, ab, k1, -, k2, k3⟩ := e.vApp (yb.den o3)
  refine wp_ev k1 (wp_ite (fun _ => wp_pure (hQ0 _)) fun q4 => ?_)
  rcases k3 with ⟨-, f, la, hra, -, k4, -⟩ | ⟨q, -⟩
  rotate_left
  · exact absurd (Classical.not_not.1 q4) q
  have hlast : r.getAppArgs.getLast? = some la := by rw [hra]; exact List.getLast?_concat
  refine wp_ev k2 (wp_popS (e.callR (e.dec.fn ((e.le_dec (k := 0) (Z := NoW)).den k4)) fun lw s5 u u1 u1t _ hl => ?_))
  have hl : u.D lw la.getAppFn := (u1 0 NoW).den hl
  have xu := xe.trans (u1 e.top NoW) xe.top
  have yu := yb.trans (u1 e.top NoW) yb.top
  obtain ⟨tg, g4, g5⟩ := hl.tag3
  refine wp_ev g4 (wp_ite (fun _ => wp_pure (hQ0 _)) fun q3 => ?_)
  obtain ⟨K, us, hk⟩ := g5 (Classical.not_not.1 q3)
  rw [hk] at hl
  refine wp_popS (wp_call ((u.dec.room8 (n := n) h32).imp (fun ip s6 ⟨v, v1, v2, v3⟩ => wp_popS (wp_seqS ?_)) fun _ _ _ q => wp_throw q))
  have v2 : ip.toNat = u.top := v2
  have uv : u.Le u.top NoW v := u.le_dec.trans v1 (Nat.le_refl _)
  have huT : u.SlT lo p sl := xu.slT (Nat.le_refl _) hT
  obtain ⟨c3, c4⟩ := pos u xu
  subst o2
  refine Kx.ihRun (x := u) c3 (by omega) c4 huT (yu.ts o4 (Nat.le_refl _)) (fun i a ha => ?_) h32 (d := np + sl.length) (by omega) uv (by rw [v2]; exact u.t8) (by omega) (by have := v3.2.2; omega) fun s7 z z1 z2 => ?_
  · obtain ⟨U, rfl⟩ := (ConLeche.Model.openPisAtFvars_vars _ o1).2 i a ha
    exact ⟨_, _, rfl⟩
  show wp _ _ _ _
  obtain ⟨ihs, hih⟩ : ∃ l, l = ihsF np (motPos sl) (np + sl.length) fvs fvs.length := ⟨_, rfl⟩
  have hil : ihs.length ≤ fvs.length := hih ▸ ihsF_len ..
  rw [← hih] at z2 ⊢
  have xz := xu.trans z1 xu.top
  have hTz : z.SlT lo p sl := xz.slT (Nat.le_refl _) hT
  have hlz := z1.den hl
  obtain ⟨kj, _, n1, -, n3, n4, -⟩ := hlz.cst
  have hlt := hlz.lt32
  have eA := soA_nat (p := p) (i := sl.length) (by omega) (by omega)
  have hzt := z.th; have hzl := xz.top
  have hut := xu.top
  obtain ⟨m1, p1, m2, p2, m3, p3, m4, p4, m5, p5, m6, p6, m7, p7, F2, F7, r0, r4, r8, r12, r16, r24⟩ := row32 (C := C) s7.mem (a := soA p sl.length) (by omega) (fun q _ q1 q2 => G.hA _ (by omega) (by omega) (by omega)) (by omega) 1 (nw c) (nw kj) 0 ip (nw ihs.length) 0
  have ecw : cw - 1 = nw c := by rw [hw]; exact nw_subI (i := c + 1) (j := 1) (by omega) (by omega)
  have n1' : ld32 C m2 (lw <<< (4 : Nat)) = some (nw kj) := by
    have e : (lw <<< (4 : Nat)).toNat = lw.toNat * 16 := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have := align8_toNat (lw <<< (4 : Nat))
    rw [ld32_congr (by omega) (F2 _ (by omega))]; exact n1
  refine wp_upd p1 (wp_upd (by show ConPanqueque.Lift.st32 C m1 (soA p sl.length + 4) (cw - 1) = _; rw [ecw]; exact p2) (wp_ev n1' (wp_upd p3 (wp_upd p4 (wp_upd p5 (wp_upd p6 (wp_upd p7 (wp_pure ?_))))))))
  obtain ⟨y9, L, L2, LF, L3⟩ := z.slSnoc hTz hn hc F7
  have hi32 : ihs.length < 2 ^ 32 := by omega
  refine hQ _ y9 (.minor c K ihs) ((xz.mono (by omega) fun _ q => q).trans L (Nat.le_refl _)) rfl ?_ (L3 _ ⟨r0, ?_, ⟨nw kj, ?_, L.nm ⟨kj, rfl, n3, n4⟩⟩, ⟨ip, r16, Kx.Frd.ihR L LF (fun a a1 a2 => by omega) z2, by omega⟩, ?_, hi32⟩)
  · have := classReadMinor_of (hN ▸ o1) hr hcl hlast hk rfl
    rw [← hih] at this
    unfold slotRead
    split
    · rename_i u0 hu0; exact absurd hu0 (hu u0)
    · exact this
  · rw [r4, lo32_small (by rw [nw_toNat (by omega)]; omega)]
  · rw [r8, lo32_small (by rw [nw_toNat (by omega)]; omega)]
  · exact r24.trans (congrArg some (lo32_small (by rw [nw_toNat hi32]; exact hi32)))
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.slotMin
