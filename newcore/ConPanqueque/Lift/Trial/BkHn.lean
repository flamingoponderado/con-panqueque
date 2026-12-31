import ConPanqueque.Lift.Trial.BkHm

/-!
# Trial: the slots of the first recursor

**`Kx.slotRun`**: the loop of `ind_class_read` over the binders after the parameters.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Verify
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- All binders stripped. -/
theorem strip_all : ∀ (e : Expr), ∃ ds, e.stripPis e.piBinders.1.length = some (ds, e.piResult)
  | .forallE t b => by
    obtain ⟨ds, h⟩ := strip_all b
    refine ⟨t :: ds, ?_⟩
    show (Expr.forallE t b).stripPis (b.piBinders.1.length + 1) = _
    unfold Expr.stripPis
    rw [h]; rfl
  | .bvar _ | .fvar .. | .sort _ | .const .. | .lit _ | .app .. | .lam .. | .letE .. | .proj .. => ⟨[], rfl⟩

/-- The number of minor premises. -/
def minN (sl : List ClassSlot) : Nat := (sl.filter ClassSlot.isMinor).length

theorem minN_snoc (sl : List ClassSlot) (c : ClassSlot) : minN (sl ++ [c]) = minN sl + if isMot c then 0 else 1 := by
  unfold minN
  rw [List.filter_append, List.length_append]
  cases c <;> rfl

theorem motN_snoc (sl : List ClassSlot) (c : ClassSlot) : (motPos (sl ++ [c])).length = (motPos sl).length + if isMot c then 1 else 0 := by
  rw [motPos_snoc, List.length_append]
  cases c <;> rfl

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **The loop over the slots.** -/
theorem Kx.slotRun {x : Kx V G g0 s} {names : List Name} {np : Nat} (hnp2 : np < 2 ^ 31) (hnm : names.length < 2 ^ 31) {fvs : List Expr} {sv : W} (hsv : x.Ts sv fvs) (hvs : ∀ (i : Nat) (a : Expr), fvs[i]? = some a → ∃ j T, a = .fvar j T)
    {Z : W → Prop} {z : Kx V G g0 s'} (xz : x.Le x.top Z z) (hM : z.Mem names) (hnp : s'.mem 292057776168 = nw np) {p : W} (hp : s'.mem 292057776448 = p) (hxp : x.top ≤ p.toNat) (h8 : p.toNat % 8 = 0) {lo : Nat} (hc : p.toNat + 32 * (fvs.length + 1) ≤ lo) (hlo : lo ≤ z.top)
    {bd rp nr : W} {Q : SR → St σ → Prop} (hQ0 : ∀ s2, Q (.retv 0) s2)
    (hQ : ∀ s2 (y : Kx V G g0 s2) sl, z.Le p.toNat NoW y → y.SlT lo p sl → sl.length = fvs.length → (∀ i (h : i < sl.length), slotRead (npcOf G.env names np) np (motPos (sl.take i)) (np + i) (fvs.getD i default).fvarTypeD = some sl[i]) →
      Q (.norm [nw fvs.length, nw (minN sl), nw (motPos sl).length, p, sv, bd, nw fvs.length, rp, nr, nw np]) s2) :
    wp (PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 6 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 4 0 + x.getD 0 0 <<< (2 : Nat))) fun v => PM.ev (fun s => ld32 C s.mem (v <<< (4 : Nat) + 4)) fun v => PM.popS (fun vs => vs.tail.tail.tail) ((Nm.l_ix_pi_count C v).call (fun w => PM.popS List.tail ((Nm.l_xo_strip C 6 w v 0).call (fun w_1 => PM.ev (fun s => ld8 C s.mem (w_1 <<< (4 : Nat) + 12)) fun v_5 => PM.popS List.tail ((if v_5 = 2 then if w = 0 then PM.pure (SR.retv 0) else (Nm.l_xo_strip C 6 (w - 1) v 0).call (fun w_2 => PM.ev (fun x => ld32 C x.mem (w_2 <<< (4 : Nat))) fun v_6 => PM.popS List.tail ((Nm.l_xo_fn C v_6).call (fun w_3 => PM.ev (fun s => ld8 C s.mem (w_3 <<< (4 : Nat) + 12)) fun v_7 => if v_7 ≠ 3 then PM.pure (SR.retv 0) else PM.ev (fun x => ld32 C x.mem (w_3 <<< (4 : Nat))) fun v_8 => PM.ev (fun x => ld32 C x.mem (w_3 <<< (4 : Nat) + 4)) fun v_9 => PM.ev (fun x => ld8 C x.mem (91268055040 + v_9 <<< (4 : Nat) + 9)) fun v_10 => if v_10 = 0 then PM.popS (fun vs => vs.tail.tail.tail.tail) (((Nm.l_ind_member C v_8).call (fun w_4 => if w_4 = 0 then PM.ev (fun s => ld32 C s.mem (98784247808 + v_8 <<< (2 : Nat))) fun v_11 => PM.ev (fun s => ld8 C s.mem (94489280512 + v_11 <<< (7 : Nat))) fun v_12 => if v_12 = 4 then PM.ev (fun s => ld32 C s.mem (98784247808 + v_8 <<< (2 : Nat))) fun v_13 => PM.ev (fun s => ld32 C s.mem (94489280512 + v_13 <<< (7 : Nat) + 28)) fun v_14 => PM.pure (SR.norm (v_14 :: v_9 :: v_8 :: w_3 :: v_6 :: w_1 :: w :: (x.getD 3 0 + x.getD 0 0 <<< (5 : Nat)) :: v :: (x.getD 9 0 + x.getD 0 0) :: x)) else PM.pure (SR.norm (0 :: v_9 :: v_8 :: w_3 :: v_6 :: w_1 :: w :: (x.getD 3 0 + x.getD 0 0 <<< (5 : Nat)) :: v :: (x.getD 9 0 + x.getD 0 0) :: x)) else PM.pure (SR.norm (x.getD 9 0 :: v_9 :: v_8 :: w_3 :: v_6 :: w_1 :: w :: (x.getD 3 0 + x.getD 0 0 <<< (5 : Nat)) :: v :: (x.getD 9 0 + x.getD 0 0) :: x))) PM.throw).seqS fun x => (Nm.l_xo_nargs C (x.getD 4 0)).call (fun w => PM.popS List.tail ((if w < x.getD 0 0 then PM.pure (SR.norm (w :: x.set 0 w)) else PM.pure (SR.norm (w :: x))).seqS fun x => (Nm.l_xalloc C ((x.getD 0 0 + 1) <<< (2 : Nat))).call (fun w => PM.popS List.tail (((Nm.l_xo_args C (x.getD 5 0) w).call (fun _x_1 => PM.pure (SR.norm (w :: x))) PM.throw).seqS fun x => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 9 0) 0) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 9 0 + 4) (x.getD 4 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 9 0 + 8) (x.getD 3 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 9 0 + 12) (x.getD 14 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st64 C x_1 (x.getD 9 0 + 16) (x.getD 0 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 9 0 + 24) (x.getD 2 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 9 0 + 28) 0) (PM.pure (SR.norm (x.set 14 (x.getD 14 0 + 1)))))))))))) PM.throw)) PM.throw) else PM.pure (SR.retv 0)) PM.throw)) PM.throw else (Nm.l_xalloc C ((w + 1) <<< (2 : Nat))).call (fun w_2 => PM.popS List.tail ((Fd C Nm.prog (nm [105, 120, 95, 111, 112, 101, 110, 95, 112, 105, 115]) [w, v, x.getD 9 0 + x.getD 0 0, w_2]).call (fun w_3 => if w_3 = 0 then PM.pure (SR.retv 0) else PM.popS List.tail ((Nm.l_xo_fn C w_3).call (fun w_4 => PM.ev (fun s => ld8 C s.mem (w_4 <<< (4 : Nat) + 12)) fun v_6 => if v_6 ≠ 13 then PM.pure (SR.retv 0) else PM.ev (fun s => ld32 C s.mem (w_4 <<< (4 : Nat))) fun v_7 => PM.popS List.tail ((Nm.l_ind_class_of_var C v_7 (x.getD 0 0)).call (fun w_5 => if w_5 = 0 then PM.pure (SR.retv 0) else PM.ev (fun s => ld8 C s.mem (w_3 <<< (4 : Nat) + 12)) fun v_8 => if v_8 ≠ 4 then PM.pure (SR.retv 0) else PM.ev (fun s => ld32 C s.mem (w_3 <<< (4 : Nat) + 4)) fun v_9 => PM.popS List.tail ((Nm.l_xo_fn C v_9).call (fun w_6 => PM.ev (fun s => ld8 C s.mem (w_6 <<< (4 : Nat) + 12)) fun v_10 => if v_10 ≠ 3 then PM.pure (SR.retv 0) else PM.popS List.tail ((Nm.l_xalloc C ((w + 1) <<< (3 : Nat))).call (fun w_7 => PM.popS (fun vs => vs.tail.tail.tail) ((PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 9 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 7 0 + x.getD 0 0 <<< (2 : Nat))) fun y => PM.ev (fun s => ld32 C s.mem (y <<< (4 : Nat) + 4)) fun y => (Nm.l_ix_pi_result C y).call (fun w => PM.popS List.tail ((Nm.l_xo_fn C w).call (fun w_8 => PM.ev (fun s => ld8 C s.mem (w_8 <<< (4 : Nat) + 12)) fun v => PM.popS List.tail ((if v = 13 then PM.ev (fun s => ld32 C s.mem (w_8 <<< (4 : Nat))) fun y => (Nm.l_ind_class_of_var C y (x.getD 13 0)).call (fun w_9 => if w_9 = 0 then PM.pure (SR.norm (w_8 :: w :: x)) else PM.ev (fun s => ld8 C s.mem (w <<< (4 : Nat) + 12)) fun v => if v = 4 then PM.ev (fun s => ld32 C s.mem (w <<< (4 : Nat) + 4)) fun v => PM.popS List.tail ((Nm.l_xo_fn C v).call (fun w_10 => PM.ev (fun s => ld8 C s.mem (w_10 <<< (4 : Nat) + 12)) fun v => if v = 13 then PM.ev (fun s => ld32 C s.mem (w_10 <<< (4 : Nat))) fun v => if x.getD 12 0 ≤ v then PM.ev (fun s => ld32 C s.mem (w_10 <<< (4 : Nat))) fun v => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 2 0 + x.getD 1 0 <<< (3 : Nat)) (v - x.getD 12 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 2 0 + x.getD 1 0 <<< (3 : Nat) + 4) (w_9 - 1)) (PM.pure (SR.norm (w_9 :: w_8 :: w :: x.set 1 (x.getD 1 0 + 1))))) else PM.pure (SR.norm (w_9 :: w_8 :: w :: x)) else PM.pure (SR.norm (w_9 :: w_8 :: w :: x))) PM.throw) else PM.pure (SR.norm (w_8 :: w :: x))) PM.throw else PM.pure (SR.norm (w_8 :: w :: x))).seqS fun x => PM.pure (SR.norm (x.set 2 (x.getD 2 0 + 1))))) PM.throw)) PM.throw) (0 :: 0 :: w_7 :: w_6 :: w_5 :: w_4 :: w_3 :: w_2 :: w_1 :: w :: (x.getD 3 0 + x.getD 0 0 <<< (5 : Nat)) :: v :: (x.getD 9 0 + x.getD 0 0) :: x)).seqS fun x => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 10 0) 1) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 10 0 + 4) (x.getD 4 0 - 1)) (PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 3 0 <<< (4 : Nat))) fun v => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 10 0 + 8) v) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 10 0 + 12) 0) (PM.upd (fun x_1 => ConPanqueque.Lift.st64 C x_1 (x.getD 10 0 + 16) (x.getD 2 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 10 0 + 24) (x.getD 1 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 10 0 + 28) 0) (PM.pure (SR.norm (x.set 14 (x.getD 14 0 + 1)))))))))))) PM.throw)) PM.throw)) PM.throw)) PM.throw)) PM.throw)) PM.throw).seqS fun x => PM.pure (SR.norm (x.set 5 (x.getD 5 0 + 1))))) PM.throw)) PM.throw)) [0, 0, 0, p, sv, bd, nw fvs.length, rp, nr, nw np]) Q X s' := by
  have hx1 := x.tl; have x8 := x.t8; have hzt := z.th
  have hfl : fvs.length < 2 ^ 28 := by omega
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  refine wp_count (a := 0) (b := 6) (n := fvs.length) (by omega) (fun i vs s5 => i ≤ fvs.length ∧ ∃ (y : Kx V G g0 s5) (sl : List ClassSlot), sl.length = i ∧ vs = [nw i, nw (minN sl), nw (motPos sl).length, p, sv, bd, nw fvs.length, rp, nr, nw np] ∧
      z.Le p.toNat NoW y ∧ y.SlT lo p sl ∧ ∀ i (h : i < sl.length), slotRead (npcOf G.env names np) np (motPos (sl.take i)) (np + i) (fvs.getD i default).fvarTypeD = some sl[i])
    (fun i vs s2 ⟨h1, _, _, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, z, [], rfl, rfl, .refl _, ⟨h8, by omega, by show _ + 32 * 0 ≤ _; omega, hlo, fun i h => absurd h (Nat.not_lt_zero _)⟩, fun i h => absurd h (Nat.not_lt_zero _)⟩
  rotate_left
  · rintro vs s5 ⟨-, y, sl, l1, rfl, y1, y2, y3⟩
    exact hQ _ y sl y1 y2 l1 y3
  rintro i vs s5 hi ⟨-, y0, sl, rfl, rfl, y1, y2, y3⟩
  have xy : x.Le x.top Z y0 := xz.trans (y1.no) hxp
  have xd := xy.trans (y0.le_dec (k := y0.top)) xy.top
  have zd : z.Le p.toNat NoW y0.dec := y1.trans (y0.le_dec (k := y0.top)) (by have := y2.2.2.1; have := y2.2.2.2.1; omega)
  obtain ⟨v, v1, v2⟩ := (xd.ts hsv (Nat.le_refl _)).ld hi
  obtain ⟨j, T, hvT⟩ := hvs sl.length fvs[sl.length] (List.getElem?_eq_getElem hi)
  have hgT : (fvs.getD sl.length default).fvarTypeD = T := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; show (fvs[sl.length]).fvarTypeD = T; rw [hvT]; rfl
  rw [hvT] at v2
  obtain ⟨dm, b1, -, b2⟩ := v2.fv
  have next : ∀ {s6 : St σ} (y : Kx V G g0 s6) (c : ClassSlot), z.Le p.toNat NoW y → slotRead (npcOf G.env names np) np (motPos sl) (np + sl.length) T = some c → y.SlT lo p (sl ++ [c]) → ∀ {a b : W}, a = nw (minN sl + if isMot c then 0 else 1) → b = nw ((motPos sl).length + if isMot c then 1 else 0) →
      loopQ (fun vs s5 => sl.length + 1 ≤ fvs.length ∧ ∃ (y : Kx V G g0 s5) (sl' : List ClassSlot), sl'.length = sl.length + 1 ∧ vs = [nw (sl.length + 1), nw (minN sl'), nw (motPos sl').length, p, sv, bd, nw fvs.length, rp, nr, nw np] ∧
        z.Le p.toNat NoW y ∧ y.SlT lo p sl' ∧ ∀ i (h : i < sl'.length), slotRead (npcOf G.env names np) np (motPos (sl'.take i)) (np + i) (fvs.getD i default).fvarTypeD = some sl'[i]) Q
        (.norm [nw sl.length + 1, a, b, p, sv, bd, nw fvs.length, rp, nr, nw np]) s6 := fun {s6} y c k1 k2 k3 {a b} ha hb => by
    subst ha hb
    refine ⟨hi, y, sl ++ [c], by rw [List.length_append]; rfl, by rw [minN_snoc, motN_snoc, e1], k1, k3, fun i hi' => ?_⟩
    rw [List.length_append, List.length_singleton] at hi'
    by_cases q : i < sl.length
    · rw [List.getElem_append_left q, List.take_append_of_le_length (Nat.le_of_lt q)]; exact y3 i q
    · obtain rfl : i = sl.length := by omega
      rw [List.getElem_concat_length rfl, List.take_left, hgT]; exact k2
  refine wp_ev v1 (wp_ev b1 (wp_popS (y0.dec.callR (y0.dec.dec.piCount ((y0.dec.le_dec (k := 0) (Z := NoW)).den b2)) fun wn s6 u u1 u1t _ hwn => wp_popS ?_)))
  subst hwn
  have hud := (u1 0 NoW).den b2
  have hn32 : T.piBinders.1.length < 2 ^ 32 := by have := u.pis_lt _ hud; omega
  have zu := zd.trans (u1 y0.dec.top NoW) (by have := y2.2.2.1; have := y2.2.2.2.1; show _ ≤ y0.top; omega)
  have yu : y0.Le y0.top NoW u := y0.le_dec.trans (u1 y0.top NoW) (Nat.le_refl _)
  refine wp_call ((u.dec.strip (k := u.top) bdrPi (n := T.piBinders.1.length) hn32 ((u.le_dec (k := 0) (Z := NoW)).den hud) (.inl rfl) (.inl rfl)).imp (fun rs s7 ⟨e, e1', e2, e3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have ue : u.Le u.top NoW e := u.le_dec.trans e1' (Nat.le_refl _)
  obtain ⟨ds, hst⟩ := strip_all T
  rcases e3 with ⟨-, q⟩ | ⟨-, ds1, r1, q, -, e4, -⟩
  · exact nomatch hst.symm.trans q
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hst.symm.trans q))
  have ye := yu.trans ue yu.top
  have hpt : p.toNat ≤ y0.top := by have := y2.2.2.1; have := y2.2.2.2.1; omega
  have ze := zu.trans ue (by have := yu.top; omega)
  have hTe := ye.slT (Nat.le_refl _) y2
  have hDe := ue.den hud
  have cel : ∀ q, Pst q → s7.mem q = s'.mem q := fun q h => ze.ps q h fun q => q
  obtain ⟨tg, g1, g2⟩ := e4.tag2
  refine wp_ev g1 (wp_popS (wp_seqS (wp_ite (fun q2 => ?_) fun q2 => ?_)))
  · obtain ⟨u0, hu0⟩ := g2.1 q2
    refine e.slotMot (names := names) (ze.mem hM fun _ q => q.elim) hTe (cap := fvs.length + 1) (by omega) hc hDe hu0 (by omega) hnm rfl hn32 rfl (mp := motPos sl) (d := np + sl.length) (fun s2 => hQ0 s2) fun s8 y c k1 k2 k3 k4 => wp_pure (next y c (ze.trans k1 (Nat.le_refl _)) k3 k4 (by rw [k2]; rfl) (by rw [k2]; exact e1 _))
  · refine e.slotMin (np := np) ((cel _ (by unfold Pst; decide)).trans hnp) hnp2 ((cel _ (by unfold Pst; decide)).trans hp) hTe (cap := fvs.length + 1) (by omega) hc hDe (fun u0 hu0 => q2 (g2.2 ⟨u0, hu0⟩)) rfl hn32 (nPc := npcOf G.env names np) (fun s2 => hQ0 s2) fun s8 y c k1 k2 k3 k4 => wp_pure (next y c (ze.trans k1 (Nat.le_refl _)) k3 k4 (by rw [k2]; exact e1 _) (by rw [k2]; rfl))
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.slotRun
