import ConPanqueque.Lift.Trial.BkHo

/-!
# Trial: the recursor family read into classes

**`Kx.classRd`**: `ind_class_read` is `classRead`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Verify
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The cells of the reading. -/
def ClsZ (q : W) : Prop := q = 292057776448 ∨ q = 292057776456 ∨ q = 292057776464 ∨ q = 292057776480 ∨ q = 292057776536

theorem ClsZ.sep {q : W} (h : ClsZ q) : ¬ TbA q ∧ ¬ TbC q ∧ ¬ ImW q ∧ q ≠ 292057776168 := by
  have h0 : ¬ TbA q ∧ ¬ TbC q ∧ ¬ (68719482560 ≤ q.toNat ∧ q.toNat < 68719482624) ∧ ¬ (227098492928 ≤ q.toNat ∧ q.toNat < 227232710656) ∧ q ≠ 292057776168 := by
    rcases h with rfl | rfl | rfl | rfl | rfl <;> (unfold TbA TbC; decide)
  exact ⟨h0.1, h0.2.1, fun a => by have := ownIm a; omega, h0.2.2.2.2⟩

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- **The reading, in memory**: the slots `sl` and the recursors' classes `cls`; the arrays lie from `b` on. -/
structure Kx.CrT (x : Kx V G g0 s) (b : Nat) (sl : List ClassSlot) (cls : List Nat) : Prop where
  slp : ∃ lo, b ≤ (s.mem 292057776448).toNat ∧ x.SlT lo (s.mem 292057776448) sl
  ns : s.mem 292057776456 = nw sl.length
  nc : s.mem 292057776464 = nw (motPos sl).length
  nm : s.mem 292057776536 = nw (minN sl)
  rc : ∃ f, b ≤ (s.mem 292057776480).toNat ∧ x.Wa (s.mem 292057776480) cls.length f ∧ ∀ i, i < cls.length → f i = nw (cls.getD i 0)
  lt : ∀ c ∈ cls, c < sl.length

theorem Kx.room32 (x : Kx V G g0 s) {n : Nat} (hn : n < 2 ^ 32) : wp (Nm.l_xalloc C ((nw n + 1) <<< (5 : Nat))) (fun p s' => ∃ y : Kx V G g0 s', x.Le x.top NoW y ∧ p.toNat = x.top ∧ x.top + 32 * (n + 1) ≤ y.top) X s := by
  have e : (nw n + 1) <<< (5 : Nat) = nw (32 * (n + 1)) := by
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show nw n + 1 = nw (n + 1) from (BitVec.ofNat_add ..).symm]
    unfold nw; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [e]
  exact (xalloc_wp x (n := 32 * (n + 1)) (by omega)).imp (fun p s2 ⟨y, y1, y2, y3, _⟩ => ⟨y, y1, y2, y3⟩) fun _ _ _ q => q

/-- `mapM` read off its values. -/
theorem mapM_get {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, r.length = l.length → (∀ i (h : i < l.length) (h' : i < r.length), f l[i] = some r[i]) → l.mapM f = some r
  | [], [], _, _ => rfl
  | a :: l, b :: r, hl, h => by
    rw [List.mapM_cons, show f a = some b from h 0 (Nat.succ_pos _) (Nat.succ_pos _), mapM_get (Nat.succ.inj hl) fun i h1 h2 => h (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)]; rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **`ind_class_read`.** -/
theorem Kx.classRd {x : Kx V G g0 s} {pl : Nat} {B : BlE} (hB : x.Tab pl B) (hr0 : 0 < B.rcs.length) (hf : ∀ r ∈ B.rcs, r.ty.hasFvar = false) (hM : x.Mem B.names) {tv : List Expr} {T R : Expr} (hop : openPisAtFvars B.np T 0 = some (tv, R))
    (htv : x.Ts (s.mem 292057776280) tv) (ns : List Nat) :
    wp (Nm.l_ind_class_read C) (fun w s' => w = 0 ∨ w = 1 ∧ ∃ y : Kx V G g0 s', x.Le x.top ClsZ y ∧ ∃ sl cls sl0, y.CrT x.top sl cls ∧ cls.length = B.rcs.length ∧ classRead B.np (npcOf G.env B.names B.np) (B.shp ns).recs = some ⟨sl0, cls⟩ ∧ SlRs (fun i => tv[i]?) sl0 sl) X s := by
  have x8 := x.t8; have hx1 := x.tl
  have hnr := hB.nrl; have hnpl := hB.npl
  obtain ⟨htl, htc⟩ := opn_vars hop
  have dm : ∀ (m : W → W) (a : W), 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0 → ld64 C m a = some (m a) := fun m a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  obtain ⟨r, hr⟩ : ∃ r, r = B.rcs[0] := ⟨_, rfl⟩
  have hR := hB.rc 0 hr0
  rw [← hr] at hR
  obtain ⟨-, ⟨w4, r4, d4⟩, ⟨r8, l8⟩, ⟨r12, l12⟩, ⟨r16, l16⟩, -⟩ := hR
  have hrp : nw r.np + nw r.nmo + nw r.nmi = nw r.rp := by rw [nwA, nwA]; rfl
  have hr32 : r.rp < 2 ^ 32 := by show r.np + r.nmo + r.nmi < _; omega
  obtain ⟨n, hn⟩ : ∃ n, n = r.rp - B.np := ⟨_, rfl⟩
  dsimp only [Nm.l_ind_class_read, Nm.s_ind_class_read]
  refine wp_ev ((dm _ _ (by decide)).trans (congrArg some hB.np)) (wp_ev ((dm _ _ (by decide)).trans (congrArg some hB.nr)) (wp_ev r8 (wp_ev r12 (wp_ev r16 (wp_retS ?_)))))
  rw [hrp]
  refine wp_seqS (wp.imp (Q := fun q s2 => s = s2 ∧ q = SR.norm [nw n, nw r.rp, nw B.rcs.length, nw B.np]) ?_ ?_ fun _ _ _ q => q)
  · refine wp_ite (fun q => wp_pure ⟨rfl, ?_⟩) fun q => wp_pure ⟨rfl, ?_⟩
    · have := (nw_ltI (by omega) hr32).1 q
      rw [nw_subI (by omega) hr32, ← hn]
    · have : ¬ B.np < r.rp := fun q2 => q ((nw_ltI (by omega) hr32).2 q2)
      rw [show n = 0 by omega]; rfl
  rintro _ _ ⟨rfl, rfl⟩
  refine wp_ev r4 (wp_ev (dm _ _ (by decide)) ?_)
  show wp (PM.call (Fd C Nm.prog _ [nw B.np, w4, s.mem 292057776280, 0]) _ _) _ _ _
  rw [Fd_ix_inst_pis G.hctx, ← htl]
  have xd := x.le_dec (k := x.top) (Z := NoW)
  refine wp_call ((x.dec.instPis (k := x.top) (by omega) htc (xd.den d4) (xd.ts htv (Nat.le_refl _)) (.inl rfl) (fun q => absurd rfl q) (.inl rfl) (Nat.le_refl _)).imp (fun bw s1 ⟨a, a1, a2⟩ => ?_) fun _ _ _ q => wp_throw q)
  have xa := xd.trans a1 (Nat.le_refl _)
  refine wp_ite (fun _ => wp_pure (.inl rfl)) fun q0 => ?_
  rcases a2 with ⟨q, -⟩ | ⟨-, ds, Bd, i1, -, i3, -⟩
  · exact absurd q q0
  have hinst : instPisWith tv r.ty = some Bd := by rw [instMax_with, i1]; rfl
  rw [htl]
  refine wp_popS (wp_seqS (a.callR (a.dec.piCount ((a.le_dec (k := 0) (Z := NoW)).den i3)) fun wn s2 c c1 c1t _ hwn => ?_))
  subst hwn
  have xc := xa.trans (c1 a.top NoW) xa.top
  have hcD := (c1 0 NoW).den i3
  have hbl := c.pis_lt _ hcD
  show wp (if nw Bd.piBinders.1.length < nw n then _ else _) _ _ _
  refine wp_ite (fun _ => wp_pure (.inl rfl)) fun q1 => wp_pure ?_
  have hn32 : n < 2 ^ 32 := by omega
  refine wp_call ((c.dec.room1 (n := n) hn32).imp (fun sv s3 ⟨d, d1, d2, d3⟩ => wp_popS (wp_seqS ?_)) fun _ _ _ q => wp_throw q)
  have d2 : sv.toNat = c.top := d2
  have cd : c.Le c.top NoW d := c.le_dec.trans d1 (Nat.le_refl _)
  have xd' := xc.trans cd xc.top
  show wp (PM.call (Fd C Nm.prog _ [nw n, bw, nw B.np, sv]) _ _) _ _ _
  rw [Fd_ix_open_max G.hctx]
  have hxc := xc.top
  refine wp_call ((d.dec.opMax (k := x.top) hn32 (i := B.np) (by omega) ((d.le_dec (k := 0) (Z := NoW)).den (cd.den hcD)) ⟨d3.1, d3.2.1, by have := d3.2.2; show _ ≤ d.top; omega⟩ (by omega)).imp (fun _ s4 ⟨e, e1, _, e3, e4⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have de : d.Le x.top NoW e := d.le_dec.trans e1 (Nat.le_refl _)
  have xe := xd'.trans de (Nat.le_refl _)
  have hol := openMax_len n Bd B.np
  refine wp_ev ((ld64_dom (G.hA _ (by decide) (by decide) (by decide))).trans (congrArg some e3)) ?_
  show wp (if nw (openMax n Bd B.np).1.length ≠ nw n then _ else _) _ _ _
  refine wp_ite (fun _ => wp_pure (.inl rfl)) fun q2 => ?_
  have hln : (openMax n Bd B.np).1.length = n := nw_inj32 (by omega) hn32 (Classical.not_not.1 q2)
  obtain ⟨⟨fvs, Rm⟩, hfr⟩ : ∃ q, q = openMax n Bd B.np := ⟨_, rfl⟩
  rw [← hfr] at e4 hln
  have hln : fvs.length = n := hln
  have e4 : e.Ts sv fvs := e4
  have ho : openPisAtFvars n Bd B.np = some (fvs, Rm) := by rw [openMax_open, ← hfr]; exact ite_eq_left hln
  -- the table of the slots
  refine wp_call ((e.dec.room32 (n := n) hn32).imp (fun p s5 ⟨u, u1, u2, u3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have u2 : p.toNat = e.top := u2
  have u3 : e.top + 32 * (n + 1) ≤ u.top := u3
  have eu : e.Le e.top NoW u := e.le_dec.trans u1 (Nat.le_refl _)
  obtain ⟨p1, v, v1, v2⟩ := u.wcel (a := 292057776448) p (by decide) (by decide)
  obtain ⟨p2, v', v3, v4⟩ := v.wcel (a := 292057776456) (nw n) (by decide) (by decide)
  refine wp_upd p1 (wp_upd p2 (wp_popS (wp_seqS ?_)))
  have hZ1 : ∀ q : W, q = 292057776448 → ClsZ q := fun q h => .inl h
  have hZ2 : ∀ q : W, q = 292057776456 → ClsZ q := fun q h => .inr (.inl h)
  have uv : u.Le u.top ClsZ v' := ((v1 _).mono (Nat.le_refl _) hZ1).trans ((v3 _).mono (Nat.le_refl _) hZ2) (Nat.le_refl _)
  have ev : e.Le e.top ClsZ v' := eu.no.trans uv eu.top
  have xv : x.Le x.top ClsZ v' := xe.no.trans ev xe.top
  have np0 : ∀ {s6 : St σ} (y : Kx V G g0 s6), x.Le x.top ClsZ y → s6.mem 292057776168 = nw B.np := fun y h => (h.ps _ (by unfold Pst; decide) fun q => q.sep.2.2.2 rfl).trans hB.np
  have hnm : B.names.length < 2 ^ 31 := by have := hB.ntl; rw [show B.names.length = B.tys.length from List.length_map ..]; omega
  have hxe := xe.top
  subst hln
  refine Kx.slotRun (x := e) (names := B.names) (by omega) hnm e4 (fun i a ha => by
    obtain ⟨U, rfl⟩ := (ConLeche.Model.openPisAtFvars_vars _ ho).2 i a ha
    exact ⟨_, _, rfl⟩) ev (xv.mem hM fun q h => h.sep.2.2.1) (np0 v' xv) (p := p) ?_ (by omega) (by rw [u2]; exact e.t8) (lo := u.top) (by omega) (by omega) (fun s6 => .inl rfl) fun s6 y sl y1 y2 y3 y4 => ?_
  · show upd1 (upd1 s5.mem 292057776448 p) 292057776456 (nw fvs.length) 292057776448 = p
    simp [upd1]
  have hpb : x.top ≤ p.toNat := by omega
  have xy : x.Le x.top ClsZ y := xv.trans y1.no hpb
  obtain ⟨p3, a1, l1, t1⟩ := y.wcel (a := 292057776464) (nw (motPos sl).length) (by decide) (by decide)
  obtain ⟨p4, a2, l2, t2⟩ := a1.wcel (a := 292057776536) (nw (minN sl)) (by decide) (by decide)
  have ya : y.Le y.top ClsZ a2 := ((l1 _).mono (Nat.le_refl _) fun q h => .inr (.inr (.inl h))).trans ((l2 _).mono (Nat.le_refl _) fun q h => .inr (.inr (.inr (.inr h)))) (Nat.le_refl _)
  have xa2 := xy.trans ya xy.top
  refine wp_upd p3 (wp_upd p4 (wp_call ((a2.dec.room1 (n := B.rcs.length) (by omega)).imp (fun rc s7 ⟨b, b1, b2, b3⟩ => ?_) fun _ _ _ q => wp_throw q)))
  have b2 : rc.toNat = a2.top := b2
  have ab : a2.Le a2.top NoW b := a2.le_dec.trans b1 (Nat.le_refl _)
  obtain ⟨p5, c', c1', c2'⟩ := b.wcel (a := 292057776480) rc (by decide) (by decide)
  have ac : a2.Le a2.top RcZ c' := ab.no.trans (c1' _) ab.top
  have xa2B := xa2.tab hB fun q h => ⟨h.sep.1, h.sep.2.1⟩
  have c448 : s6.mem 292057776448 = p := (y1.ps _ (by unfold Pst; decide) fun q => q).trans (by show upd1 (upd1 s5.mem 292057776448 p) 292057776456 (nw fvs.length) 292057776448 = p; simp [upd1])
  have c456 : s6.mem 292057776456 = nw fvs.length := (y1.ps _ (by unfold Pst; decide) fun q => q).trans (by show upd1 (upd1 s5.mem 292057776448 p) 292057776456 (nw fvs.length) 292057776456 = _; simp [upd1])
  have hT2 : a2.SlT u.top p sl := ya.slT (Nat.le_refl _) y2
  have hy : x.top ≤ a2.top := xa2.top
  have hbuf : c'.Buf rc (B.rcs.length + 1) := ⟨b3.1, b3.2.1, by rw [c2']; exact b3.2.2⟩
  refine wp_upd p5 (wp_popS (wp_seqS ?_))
  rw [← y3]
  refine Kx.recRun (x := a2) xa2B ns (p := p) ?_ hT2 ac (Nat.le_of_eq b2.symm) (by rw [b2]; exact a2.t8) hbuf (fun s8 => .inl rfl) fun s8 y' cls k1 k2 k3 k4 k5 k6 => ?_
  · show upd1 (upd1 s6.mem 292057776464 (nw (motPos sl).length)) 292057776536 (nw (minN sl)) 292057776448 = p
    exact (upd1_ne _ _ (by decide)).trans ((upd1_ne _ _ (by decide)).trans c448)
  have cel : ∀ q, Pst q → q ≠ 292057776480 → s8.mem q = upd1 (upd1 s6.mem 292057776464 (nw (motPos sl).length)) 292057776536 (nw (minN sl)) q := fun q h h2 => k1.ps q h fun h3 => h2 h3
  have d448 : s8.mem 292057776448 = p := (cel _ (by unfold Pst; decide) (by decide)).trans ((upd1_ne _ _ (by decide)).trans ((upd1_ne _ _ (by decide)).trans c448))
  have d480 : s8.mem 292057776480 = rc := (k2.ps _ (by unfold Pst; decide) fun q => q).trans (by show upd1 s7.mem 292057776480 rc 292057776480 = rc; simp [upd1])
  have hrow : ∀ i (h : i < B.rcs.length), i < (B.shp ns).recs.length := fun i h => by show i < (B.rcs.map _).length; rw [List.length_map]; exact h
  obtain ⟨rc0, rcs, hrs⟩ : ∃ rc0 rcs, (B.shp ns).recs = rc0 :: rcs := by
    cases h : (B.shp ns).recs with
    | nil => have := hrow 0 hr0; rw [h] at this; exact absurd this (Nat.not_lt_zero _)
    | cons a l => exact ⟨a, l, rfl⟩
  have hrc0 : rc0 = ⟨⟨r.nm, r.lps, r.ty⟩, r.rp, r.mi, B.tgt r, r.rules, r.k⟩ := by
    have h1 : (B.shp ns).recs[0]? = some rc0 := by rw [hrs]; rfl
    have h2 : (B.shp ns).recs[0]? = (B.rcs[0]?).map _ := List.getElem?_map ..
    rw [h2, List.getElem?_eq_getElem hr0, ← hr] at h1
    exact (Option.some.inj h1).symm
  have hslots : classReadSlots (npcOf G.env B.names B.np) B.np (rc0.rP - B.np) [] B.np Bd = some sl := by
    rw [hrc0]; show classReadSlots _ _ (r.rp - B.np) _ _ _ = _
    rw [← hn]
    exact slots_of fvs.length [] ho sl y3 y4
  have hmp : (rc0 :: rcs).mapM (recCl B.np (motPos sl)) = some cls := by
    rw [← hrs]
    refine mapM_get (k3.trans (List.length_map ..).symm) fun i h h' => k4 i (by rw [← k3]; exact h') h'
  obtain ⟨sl0, w1, w2⟩ := classRead_of (nPc := npcOf G.env B.names B.np) htl (fun i a ha => by
    obtain ⟨U, e⟩ := (ConLeche.Model.openPisAtFvars_vars _ hop).2 i a ha
    exact ⟨U, by rw [e, Nat.zero_add]⟩) (rc0 := rc0) (rcs := rcs) (by rw [hrc0]; exact hf r (by rw [hr]; exact List.getElem_mem hr0)) (by rw [hrc0]; exact hinst) hslots hmp
  have hbf : y'.Buf rc cls.length := ⟨b3.1, b3.2.1, by have := k2.top; have := b3.2.2; have := c2'; omega⟩
  refine wp_pure (.inr ⟨rfl, y', xa2.trans (k1.mono (Nat.le_refl _) fun q h => .inr (.inr (.inr (.inl h)))) xa2.top, sl, cls, sl0, ⟨⟨u.top, by rw [d448]; exact hpb, by rw [d448]; exact k1.slT (Nat.le_refl _) hT2⟩, ?_, ?_, ?_, ⟨fun i => nw (cls.getD i 0), by rw [d480]; omega, by rw [d480]; exact ⟨hbf, fun i hi => k6 i (by omega)⟩, fun _ _ => rfl⟩, k5⟩, k3, by rw [hrs]; exact w1, w2⟩)
  · exact (cel _ (by unfold Pst; decide) (by decide)).trans ((upd1_ne _ _ (by decide)).trans ((upd1_ne _ _ (by decide)).trans (c456.trans (by rw [y3]))))
  · exact (cel _ (by unfold Pst; decide) (by decide)).trans (by simp [upd1])
  · exact (cel _ (by unfold Pst; decide) (by decide)).trans (by simp [upd1])
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.classRd
