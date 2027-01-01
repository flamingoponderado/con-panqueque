import ConPanqueque.Lift.Checker.ShFd

/-!
# the group: normal forms

`sc_core`, `sc_core1`, `sc_whnf`, `sc_dstep`, `sc_big`, `sc_blk`, `sc_uc`, `sc_dproj`, `sc_sort`, `sc_isprop`, each from the group with less clock.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

/-- What every step is proved under. -/
structure Kx {σ : Type} (p : Pm) (φ : HolFfiState σ) (X : MlS → W → St σ → Prop) : Prop where
  ctx : CtxOK p.C Nm.prog Nm.exns
  hY : Hyp p X
  hS : Svc σ p
  hT : Cts σ p
  hφ : DropOk φ relName

section
variable {σ α : Type} {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop} {op : List Nat} {t : Nat}
variable {s : St σ} {g : Gs} {m : PM σ W} {k : W → PM σ α} {Q : α → St σ → Prop}

/-! ## Calls -/

theorem cFc (hA : At p R φ N s g) {e : Expr} {j : Expr → J} (h : s.dec.clock < N → wp m (Fc p R φ s.dec.clock g e j) X s.dec)
    (hk : ∀ s' g' r C, At p R φ N s' g' → Up g g' → g'.D r = some C → Der p.env (j C) → LeavesSub C e → NM.rng C = 0 → wp (k (nw r)) Q X s') : wp (PM.call m k PM.throw) Q X s :=
  wp_callN hA.clk (fun hc => h hc) fun _ s' _ ⟨g', r, e1, ⟨C, c1, c2, c3, c4⟩, h1, h2⟩ => by rw [e1]; exact hk s' g' r C (h1.le hA.dec.clk) h2 c1 c2 c3 c4

theorem cO (hA : At p R φ N s g) {e : Expr} {j : Expr → J} (h : s.dec.clock < N → wp m (FcO p R φ s.dec.clock g e j) X s.dec) (h0 : ∀ s' g', At p R φ N s' g' → Up g g' → wp (k 0) Q X s')
    (hk : ∀ s' g' r C, At p R φ N s' g' → Up g g' → g'.D r = some C → Der p.env (j C) → LeavesSub C e → NM.rng C = 0 → nw r ≠ 0 → wp (k (nw r)) Q X s') : wp (PM.call m k PM.throw) Q X s :=
  wp_callN hA.clk (fun hc => h hc) fun w s' _ ⟨g', h1, h2, h3⟩ => by
    by_cases c : w = 0
    · rw [c]; exact h0 s' g' (h1.le hA.dec.clk) h2
    · obtain ⟨r, e1, ⟨C, c1, c2, c3, c4⟩⟩ := h3.resolve_left c
      rw [e1] at c ⊢; exact hk s' g' r C (h1.le hA.dec.clk) h2 c1 c2 c3 c4 c

theorem cBo (hA : At p R φ N s g) {P : Prop} (h : s.dec.clock < N → wp m (Bo p R φ s.dec.clock g P) X s.dec) (hk : ∀ w s' g', At p R φ N s' g' → Up g g' → (w ≠ 0 → P) → wp (k w) Q X s') : wp (PM.call m k PM.throw) Q X s :=
  wp_callN hA.clk (fun hc => h hc) fun w s' _ ⟨g', h1, h2, h3⟩ => hk w s' g' (h1.le hA.dec.clk) h2 h3

theorem cAn (hA : At p R φ N s g) (h : s.dec.clock < N → wp m (An p R φ s.dec.clock g) X s.dec) (hk : ∀ w s' g', At p R φ N s' g' → Up g g' → wp (k w) Q X s') : wp (PM.call m k PM.throw) Q X s :=
  wp_callN hA.clk (fun hc => h hc) fun w s' _ ⟨g', h1, h2⟩ => hk w s' g' (h1.le hA.dec.clk) h2

theorem cSrt (hA : At p R φ N s g) {P : Level → Prop} (h : s.dec.clock < N → wp m (Srt p R φ s.dec.clock g P) X s.dec) (hk : ∀ l s' g', At p R φ N s' g' → Up g g' → l < g'.A.nl → P (g'.A.lvl l) → wp (k (nw l)) Q X s') : wp (PM.call m k PM.throw) Q X s :=
  wp_callN hA.clk (fun hc => h hc) fun w s' _ ⟨g', l, h1, h2, h3, h4, h5⟩ => by rw [h1]; exact hk l s' g' (h4.le hA.dec.clk) h5 h2 h3

/-- The same with the whole clock, for a function that is not of the group. -/
theorem cA (hA : At p R φ N s g) {e : Expr} (h : wp m (Ans p R φ N g e) X s.dec) (hk : ∀ s' g' r, At p R φ N s' g' → Up g g' → g'.D r = some e → wp (k (nw r)) Q X s') : wp (PM.call m k PM.throw) Q X s :=
  wp_callN hA.clk (fun _ => h) fun _ s' _ ⟨g', r, e1, h1, h2, h3⟩ => by rw [e1]; exact hk s' g' r h2 h3 h1

/-- The answer is the term itself. -/
theorem Fc.rfl' (hA : At p R φ N s g) {e : Nat} {E : Expr} (he : g.D e = some E) (h0 : NM.rng E = 0) : Fc p R φ N g E (.rd E ·) (nw e) s := ⟨g, e, rfl, ⟨E, he, .rdRefl, LeavesSub.rfl', h0⟩, hA, Up.refl _⟩

/-! ## Cells -/

theorem Inv.cw {C : Ctx} (hC : Dm C) {p : Pm} {m : W → W} {g : Gs} (hi : Inv p m g) {e : Nat} {E : Expr} (he : g.D e = some E) {m' : W → W} :
    (ld32 C m' (214748366848 + nw e <<< (4 : Nat)) = some (nw (rd m' (col e))) ∧ ld32 C m' (214748366848 + nw e <<< (4 : Nat) + 4) = some (nw (rd m' (col e + 4)))) ∧
      ld32 C m' (214748366848 + nw e <<< (4 : Nat) + 8) = some (nw (rd m' (col e + 8))) ∧ ld32 C m' (214748366848 + nw e <<< (4 : Nat) + 12) = some (nw (rd m' (col e + 12))) := by
  have cn : ∀ j, col j = 214748366848 + 16 * j := fun _ => rfl
  have hr := (hi.rows.Rng he).ad; have hr' := hi.rows.Rng he; unfold Rng at hr'
  have h0 : (214748366848 : W) + nw e <<< (4 : Nat) = nw (col e) := by rw [nw_shl (by omega), show (214748366848 : W) = nw 214748366848 from rfl, nw_add, cn]
  have f : ∀ o, o % 4 = 0 → o < 16 → ld32 C m' (nw (col e + o)) = some (nw (rd m' (col e + o))) := fun o h1 h2 => ld32_rd hC (by rw [cn]; omega) (by rw [cn]; omega) (by rw [cn]; omega)
  rw [h0, show (4 : W) = nw 4 from rfl, show (8 : W) = nw 8 from rfl, show (12 : W) = nw 12 from rfl, nw_add, nw_add, nw_add]
  exact ⟨⟨f 0 (by decide) (by decide), f 4 (by decide) (by decide)⟩, f 8 (by decide) (by decide), f 12 (by decide) (by decide)⟩

/-- **A normal form is kept** at the term `e`. -/
theorem keep_wp (K : Kx p φ X) (hR : Clo R) (hA : At p R φ N s g) {e r : Nat} {E : Expr} (he : g.D e = some E) {o : Nat} {ad : W} (ho : o = 4 ∧ ad = 4 ∨ o = 8 ∧ ad = 8 ∨ o = 12 ∧ ad = 12) (hv : isVar E = false) (hr : Fct p.env g.D E (.rd E ·) r)
    (hk : ∀ w s', At p R φ N s' g → wp (k w) Q X s') : wp (PM.call (Nm.l_sc_keep p.C (214748366848 + nw e <<< (4 : Nat) + ad) (nw e) (nw r) (nw r)) k PM.throw) Q X s := by
  have cn : ∀ j, col j = 214748366848 + 16 * j := fun _ => rfl
  have hr' := (hA.inv.rows.Rng he).ad
  have r32 : r < 2 ^ 32 := by obtain ⟨C, c, -⟩ := hr; exact hA.inv.rows.lt32 c
  have ha : (214748366848 : W) + nw e <<< (4 : Nat) + ad = nw (col e + o) := by
    rw [nw_shl (by omega), show (214748366848 : W) = nw 214748366848 from rfl, nw_add]
    rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [show (4 : W) = nw 4 from rfl, nw_add, cn]
    · rw [show (8 : W) = nw 8 from rfl, nw_add, cn]
    · rw [show (12 : W) = nw 12 from rfl, nw_add, cn]
  rw [ha]
  refine wp_callN hA.clk (fun _ => sc_keep_wp (o := o) K.hY hA.dec.inv (K.hφ.same hA.dec.ffi) he ⟨by omega, r32, fun c => by omega, fun c => by omega, fun _ _ _ _ => hr, fun _ _ _ => hr⟩ (fun _ => hv) r32 fun q => q.elim id fun q => by omega) ?_
  rintro w s' hc ⟨h1, h2, h3⟩
  exact hk w s' ⟨h1, hR _ _ _ _ hA.r h2, by rw [h3]; exact hA.ffi, hc⟩

end

section
variable {σ : Type} {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop} {op : List Nat} {t : Nat}

/-! ## The steps -/

theorem step_core (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (hG : Cg R op t) (s : St σ) (g : Gs) (e : Nat) (E : Expr) (hA : At p R φ N s g) (he : g.D e = some E) (hE : Sb op E) : wp (Nm.l_sc_core p.C (nw e)) (Fc p R φ N g E (.rd E ·)) X s := by
  have hC := K.hY.dm
  have hc := hG.cl.cla.clo
  show wp (PM.ev _ _) _ _ _
  fds K.ctx
  obtain ⟨tg, a, b, c, r, t1, a1, b1, -, r1, r2, r3, -⟩ := hA.inv.dec hC he
  refine wp_ev r1 (wp_ite (fun _ => wp_pure (Fc.rfl' hA he hE.1)) fun q => wp_retS (wp_seqS ?_))
  have same : wp (PM.pure (SR.retv (nw e))) (seqQ (fun x : List W => (PM.ev (fun x_1 => ld32 p.C x_1.mem (214748366848 + x.getD 1 0 <<< (4 : Nat) + 8)) fun v =>
      if v = 0 then PM.popS List.tail ((Nm.l_sc_core1 p.C (x.getD 1 0)).call (fun w => PM.popS List.tail (((Nm.l_sc_keep p.C (214748366848 + x.getD 1 0 <<< (4 : Nat) + 8) (x.getD 1 0) w w).call (fun x_1 => PM.pure (SR.norm (w :: v :: x))) PM.throw).seqS fun x => PM.pure (SR.retv (x.getD 0 0)))) PM.throw)
      else PM.pure (SR.retv v))) (retQ (Fc p R φ N g E (.rd E ·))) X) X s := wp_pure (Fc.rfl' hA he hE.1)
  have go : isVar E = false → ∀ v, wp (PM.pure (SR.norm [v, nw e])) (seqQ (fun x : List W => (PM.ev (fun x_1 => ld32 p.C x_1.mem (214748366848 + x.getD 1 0 <<< (4 : Nat) + 8)) fun v =>
      if v = 0 then PM.popS List.tail ((Nm.l_sc_core1 p.C (x.getD 1 0)).call (fun w => PM.popS List.tail (((Nm.l_sc_keep p.C (214748366848 + x.getD 1 0 <<< (4 : Nat) + 8) (x.getD 1 0) w w).call (fun x_1 => PM.pure (SR.norm (w :: v :: x))) PM.throw).seqS fun x => PM.pure (SR.retv (x.getD 0 0)))) PM.throw)
      else PM.pure (SR.retv v))) (retQ (Fc p R φ N g E (.rd E ·))) X) X s := fun hv v => by
    refine wp_pure (wp_ev (hA.inv.cw hC he).2.1 (wp_ite (fun _ => wp_popS ?_) fun q => wp_pure ?_))
    · refine cFc hA (fun hc => (ih _ hc).core1 R op t hG s.dec g e E hA.dc he hE) fun s1 g1 r C h1 u1 c1 c2 c3 c4 => wp_popS (wp_seqS ?_)
      exact keep_wp K hc h1 (u1.D _ _ he) (.inr (.inl ⟨rfl, rfl⟩)) hv ⟨C, c1, c2, c3, c4⟩ fun w s2 h2 => wp_pure (wp_pure ⟨g1, r, rfl, ⟨C, c1, c2, c3, c4⟩, h2, u1⟩)
    · exact ⟨g, _, rfl, (hA.inv.cells.at_ _ _ he).co hv fun c => q (by rw [c]; rfl), hA, Up.refl _⟩
  have q : ¬ tg < 4 := mt (nw_lt (b := 4) (by omega) (by decide)).2 q
  refine wp_ite (fun _ => wp_ite (fun _ => wp_ite (fun _ => same) fun q => ?_) fun q => ?_) fun q2 => ?_
  · obtain rfl := (tgt t1 (by decide)).1 (Classical.not_not.1 q); cases r; exact go rfl _
  · obtain rfl := (tgt t1 (by decide)).1 (Classical.not_not.1 q); cases r; exact go rfl _
  · have q2 := mt (nw_lt (a := 4) (by decide) (by omega)).2 q2
    obtain rfl : tg = 4 := by omega
    cases r; exact go rfl _

/-- The head of an application, as the program reads it. -/
theorem Inv.hdC (hC : Dm p.C) {m : W → W} {g : Gs} (h : Inv p m g) {e : Nat} {F Y : Expr} (he : g.D e = some (.app F Y)) : ∃ c, ld32 p.C m (nw e <<< (4 : Nat) + 8) = some (nw c) ∧ g.D c = some F.getAppFn := by
  obtain ⟨-, a, b, c, -, -, r3, -, -, d3, -⟩ := h.rdApp hC he; exact ⟨c, r3, d3⟩

theorem step_core1 (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (hG : Cg R op t) (s : St σ) (g : Gs) (e : Nat) (E : Expr) (hA : At p R φ N s g) (he : g.D e = some E) (hE : Sb op E) : wp (Nm.l_sc_core1 p.C (nw e)) (Fc p R φ N g E (.rd E ·)) X s := by
  have hC := K.hY.dm
  show wp (PM.ev _ _) _ _ _
  fds K.ctx
  obtain ⟨tg, a, b, c, r, t1, a1, b1, -, r1, r2, r3, -⟩ := hA.inv.dec hC he
  have go : wp (PM.pure (SR.norm [nw e])) (seqQ (fun x : List W => (Nm.l_sc_run p.C (x.getD 0 0) 0 0).call (fun w => PM.pure (SR.retv w)) PM.throw) (retQ (Fc p R φ N g E (.rd E ·))) X) X s :=
    wp_pure (wp_callN hA.clk (fun hc => (ih _ hc).run R op t hG s.dec g e E 0 hA.dc he hE) fun w s1 _ q => wp_pure (q.le hA.dec.clk))
  have same : ∀ {K' : List W → PM σ SR}, wp (PM.pure (SR.retv (nw e))) (seqQ K' (retQ (Fc p R φ N g E (.rd E ·))) X) X s := wp_pure (Fc.rfl' hA he hE.1)
  refine wp_ev r1 (wp_retS (wp_seqS (wp_ite (fun q => ?_) fun _ => go)))
  obtain rfl := (tgt t1 (by decide)).1 q
  obtain ⟨F, Y, rfl⟩ : ∃ F Y, E = .app F Y := by cases r; exact ⟨_, _, rfl⟩
  obtain ⟨h, h1, h2⟩ := hA.inv.hdC hC he
  obtain ⟨th, ah, bh, ch, rh, u1, u2, -, -, s1, s2, -, -⟩ := hA.inv.dec hC h2
  refine wp_ev h1 (wp_ev s1 (wp_ite (fun _ => same) fun _ => wp_ite (fun q => ?_) fun _ => go))
  obtain rfl := (tgt u1 (by decide)).1 q
  generalize hf : F.getAppFn = H at h2 rh
  cases rh with | const k1 l1 =>
  obtain ⟨Rl, row⟩ := K.hT.row
  obtain ⟨w, hw⟩ := row _ _ hA.inv ah k1
  exact wp_ev s2 (wp_ev hw.ix (wp_ev hw.kd (wp_ite (fun _ => same) fun _ => go)))

theorem step_whnf (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (hG : Cg R op t) (s : St σ) (g : Gs) (e : Nat) (E : Expr) (hA : At p R φ N s g) (he : g.D e = some E) (hE : Sb op E) : wp (Nm.l_sc_whnf p.C (nw e)) (Fc p R φ N g E (.rd E ·)) X s := by
  have hC := K.hY.dm
  have hc := hG.cl.cla.clo
  show wp (PM.ev _ _) _ _ _
  fds K.ctx
  obtain ⟨tg, a, b, c, r, t1, a1, b1, -, r1, r2, r3, -⟩ := hA.inv.dec hC he
  refine wp_ev r1 (wp_ite (fun _ => wp_pure (Fc.rfl' hA he hE.1)) fun q => wp_retS (wp_seqS ?_))
  have same : ∀ {K' : List W → PM σ SR}, wp (PM.pure (SR.retv (nw e))) (seqQ K' (retQ (Fc p R φ N g E (.rd E ·))) X) X s := wp_pure (Fc.rfl' hA he hE.1)
  have go : isVar E = false → ∀ v, wp (PM.pure (SR.norm [v, nw e])) (seqQ (fun x : List W => (PM.ev (fun x_1 => ld32 p.C x_1.mem (214748366848 + x.getD 1 0 <<< (4 : Nat) + 12)) fun v =>
      if v = 0 then PM.popS List.tail ((Nm.l_sc_run p.C (x.getD 1 0) 1 0).call (fun w => PM.popS List.tail (((Nm.l_sc_nat p.C w).call (fun w_1 => if w_1 = 0 then PM.pure (SR.norm (w :: v :: x)) else PM.pure (SR.norm (w_1 :: v :: x))) PM.throw).seqS fun x =>
          ((Nm.l_sc_keep p.C (214748366848 + x.getD 3 0 <<< (4 : Nat) + 12) (x.getD 3 0) (x.getD 0 0) (x.getD 0 0)).call (fun x_1 => PM.pure (SR.norm x)) PM.throw).seqS fun x => PM.pure (SR.retv (x.getD 0 0)))) PM.throw)
      else PM.pure (SR.retv v))) (retQ (Fc p R φ N g E (.rd E ·))) X) X s := fun hv v => by
    refine wp_pure (wp_ev (hA.inv.cw hC he).2.2 (wp_ite (fun _ => wp_popS ?_) fun q => wp_pure ?_))
    · have fin : ∀ {s1 : St σ} {g1 : Gs} {r : Nat} (v : List W), v.getD 0 0 = nw r → At p R φ N s1 g1 → Up g g1 → Fct p.env g1.D E (.rd E ·) r → wp (((Nm.l_sc_keep p.C (214748366848 + nw e <<< (4 : Nat) + 12) (nw e) (nw r) (nw r)).call (fun x_1 => PM.pure (SR.norm v)) PM.throw).seqS fun x => PM.pure (SR.retv (x.getD 0 0))) (popQ List.tail (popQ List.tail (retQ (Fc p R φ N g E (.rd E ·))))) X s1 := fun {s1 g1 r} v q h1 u1 f1 =>
        wp_seqS (keep_wp K hc h1 (u1.D _ _ he) (.inr (.inr ⟨rfl, rfl⟩)) hv f1 fun w s2 h2 => wp_pure (wp_pure ⟨g1, r, q, f1, h2, u1⟩))
      refine cFc hA (fun hc => (ih _ hc).run R op t hG s.dec g e E 1 hA.dc he hE) fun s1 g1 r C h1 u1 c1 c2 c3 c4 => wp_popS (wp_seqS ?_)
      refine cO h1 (fun hc => (ih _ hc).nat R op t hG s1.dec g1 r C h1.dc c1 (hE.sub c4 c3)) (fun s2 g2 h2 u2 => wp_pos rfl (wp_pure ?_)) fun s2 g2 r2 C2 h2 u2 d1 d2 d3 d4 d0 => wp_neg d0 (wp_pure ?_)
      · exact fin [nw r, nw (rd s.mem (col e + 12)), v, nw e] rfl h2 (u1.trans u2) ⟨C, u2.D _ _ c1, c2, c3, c4⟩
      · exact fin [nw r2, nw (rd s.mem (col e + 12)), v, nw e] rfl h2 (u1.trans u2) ⟨C2, d1, .rdTrans c2 d2, LeavesSub.trans' d3 c3, d4⟩
    · exact ⟨g, _, rfl, (hA.inv.cells.at_ _ _ he).wh hv fun c => q (by rw [c]; rfl), hA, Up.refl _⟩
  have q : ¬ tg < 3 := mt (nw_lt (b := 3) (by omega) (by decide)).2 q
  refine wp_ite (fun _ => wp_ite (fun _ => wp_ite (fun _ => same) fun q => ?_) fun q => ?_) fun q2 => ?_
  · obtain rfl := (tgt t1 (by decide)).1 (Classical.not_not.1 q); cases r; exact go rfl _
  · obtain rfl := (tgt t1 (by decide)).1 (Classical.not_not.1 q); cases r; exact go rfl _
  · have q2 := mt (nw_lt (a := 4) (by decide) (by omega)).2 q2
    obtain rfl | rfl : tg = 3 ∨ tg = 4 := by omega
    all_goals cases r; exact go rfl _

theorem step_dstep (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (hG : Cg R op t) (s : St σ) (g : Gs) (e : Nat) (E : Expr) (hA : At p R φ N s g) (he : g.D e = some E) (hE : Sb op E)
    (hd : ∃ k us cv v h, E.getAppFn = .const k us ∧ p.env.find? k = some (.defnInfo cv v h) ∧ us.length = cv.levelParams.length) : wp (Nm.l_sc_dstep p.C (nw e)) (Fc p R φ N g E (.rd E ·)) X s := by
  have hC := K.hY.dm
  have hc := hG.cl.cla.clo
  show wp (PM.ev _ _) _ _ _
  fds K.ctx
  obtain ⟨tg, t1, r1, r2, -⟩ := hA.inv.tag hC he
  refine wp_ev r1 (wp_retS (wp_seqS (wp_ite (fun q => ?_) fun q => wp_pure ?_)))
  · obtain ⟨k, us, cv, v, h, f1, f2, f3⟩ := hd
    rw [(args_none fun c => q (by rw [r2.2 c]; rfl)).2] at f1
    subst f1
    refine cFc hA (e := .const k us) (j := (.rd (.const k us) ·)) (fun _ => sc_cval_wp K.ctx K.hY K.hS K.hT hG.cl hG.tp K.hφ hA.dc he f2 f3) fun s1 g1 r C h1 u1 c1 c2 c3 c4 => wp_popS ?_
    exact cFc h1 (fun hc => (ih _ hc).core R op t hG s1.dec g1 r C h1.dc c1 (hE.sub c4 c3)) fun s2 g2 r2 C2 h2 u2 d1 d2 d3 d4 => wp_pure ⟨g2, r2, rfl, ⟨C2, d1, .rdTrans c2 d2, LeavesSub.trans' d3 c3, d4⟩, h2, u1.trans u2⟩
  · obtain ⟨F, Y, rfl⟩ := r2.1 ((tgt t1 (by decide)).1 (Classical.not_not.1 q))
    refine wp_ev (hA.inv.cw hC he).1.2 (wp_ite (fun _ => wp_popS ?_) fun q => wp_pure ?_)
    · refine wp_seqS (cFc hA (fun hc => (ih _ hc).run R op t hG s.dec g e _ 2 hA.dc he hE) fun s1 g1 r C h1 u1 c1 c2 c3 c4 => wp_pure (wp_seqS ?_))
      exact keep_wp K hc h1 (u1.D _ _ he) (.inl ⟨rfl, rfl⟩) rfl ⟨C, c1, c2, c3, c4⟩ fun w s2 h2 => wp_pure (wp_pure ⟨g1, r, rfl, ⟨C, c1, c2, c3, c4⟩, h2, u1⟩)
    · exact ⟨g, _, rfl, (hA.inv.cells.at_ _ _ he).un rfl hE.1 fun c => q (by rw [c]; rfl), hA, Up.refl _⟩

theorem step_big (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (hG : Cg R op t) (s : St σ) (g : Gs) (e : Nat) (E : Expr) (hA : At p R φ N s g) (he : g.D e = some E) (hE : Sb op E) : wp (Nm.l_sc_big p.C (nw e)) (An p R φ N g) X s := by
  have hC := K.hY.dm
  show wp (if (2290089984 : W) ≤ nw e then PM.pure 0 else PM.retS _) _ _ _
  fds K.ctx
  refine wp_ite (fun _ => wp_pure ⟨g, hA, Up.refl _⟩) fun _ => wp_retS ?_
  refine cFc hA (fun hc => (ih _ hc).whnf R op t hG s.dec g e E hA.dc he hE) fun s1 g1 r C h1 u1 c1 c2 c3 c4 => wp_popS ?_
  refine wp_callN h1.clk (fun _ => sc_num_wp K.hY K.hT K.hS h1.dec.inv c1) ?_
  rintro w _ c ⟨rfl, -⟩
  obtain ⟨tg, t1, r1, -⟩ := h1.dec.inv.tag hC c1
  exact wp_ev r1 (wp_ite (fun _ => wp_pure ⟨g1, h1.dec, u1⟩) fun _ => wp_ite (fun _ => wp_pure ⟨g1, h1.dec, u1⟩) fun _ => wp_pure ⟨g1, h1.dec, u1⟩)

theorem step_blk (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (hG : Cg R op t) (s : St σ) (g : Gs) (a b : Nat) (A B : Expr) (hA : At p R φ N s g) (ha : g.D a = some A) (hb : g.D b = some B) (sa : Sb op A) (sb : Sb op B) : wp (Nm.l_sc_blk p.C (nw a) (nw b)) (An p R φ N g) X s := by
  show wp (if _ = 0 then PM.retS _ else PM.pure 0) _ _ _
  fds K.ctx
  refine wp_ite (fun _ => wp_retS (wp_seqS ?_)) fun _ => wp_pure ⟨g, hA, Up.refl _⟩
  refine cAn hA (fun hc => (ih _ hc).big R op t hG s.dec g b B hA.dc hb sb) fun w s1 g1 h1 u1 => wp_ite (fun _ => wp_pure ?_) fun _ => wp_pure ⟨g1, h1, u1⟩
  exact cAn h1 (fun hc => (ih _ hc).big R op t hG s1.dec g1 a A h1.dc (u1.D _ _ ha) sa) fun w s2 g2 h2 u2 => wp_pure ⟨g2, h2, u1.trans u2⟩

theorem step_isprop (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (hG : Cg R op t) (s : St σ) (g : Gs) (e : Nat) (E : Expr) (hA : At p R φ N s g) (he : g.D e = some E) (hE : Sb op E) : wp (Nm.l_sc_isprop p.C (nw e)) (Bo p R φ N g (Irr p.env E)) X s := by
  have hC := K.hY.dm
  show wp (PM.retS _) _ _ _
  fds K.ctx
  refine wp_retS (cFc hA (fun hc => (ih _ hc).inf R op t hG s.dec g e E false hA.dc he hE) fun s1 g1 r C h1 u1 c1 c2 c3 c4 => wp_popS (wp_seqS ?_))
  refine cFc h1 (fun hc => (ih _ hc).whnf R op t hG s1.dec g1 r C h1.dc c1 (hE.sub c4 c3)) fun s2 g2 r2 C2 h2 u2 d1 d2 d3 d4 => wp_pure ?_
  obtain ⟨tg, a, b, c, rr, t1, a1, b1, -, r1, rA, r3, -⟩ := h2.inv.dec hC d1
  refine wp_ev r1 (wp_ite (fun _ => wp_pure (Bo.no h2 (u1.trans u2))) fun q => ?_)
  obtain rfl := (tgt t1 (by decide)).1 (Classical.not_not.1 q)
  cases rr with | sort l1 =>
  refine wp_ev rA (wp_callN h2.clk (fun _ => sc_lz_wp K.ctx K.hS s2.dec.clock s2.dec a h2.inv (Nat.le_refl _) l1) ?_)
  rintro w s3 hc ⟨e1, e2, e3⟩
  exact wp_pure ⟨g2, ⟨by rw [e1]; exact h2.inv, by rw [e1]; exact h2.r, by rw [e2]; exact h2.ffi, hc⟩, u1.trans u2, fun q => ⟨C, _, c2, d2, e3.1 q⟩⟩

theorem step_sort (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (hG : Cg R op t) (s : St σ) (g : Gs) (e : Nat) (E : Expr) (f : Bool) (hA : At p R φ N s g) (he : g.D e = some E) (hE : Sb op E) :
    wp (Nm.l_sc_sort p.C (nw e) (fw f)) (Srt p R φ N g fun l => Der p.env (.ty f E (.sort l))) X s := by
  have hC := K.hY.dm
  show wp (PM.retS _) _ _ _
  fds K.ctx
  have fin : ∀ {s1 : St σ} {g1 : Gs} {r : Nat} {C : Expr}, At p R φ N s1 g1 → Up g g1 → g1.D r = some C → Der p.env (.ty f E C) → (∃ u, C = .sort u) → wp (PM.ev (fun x_1 => ld32 p.C x_1.mem (nw r <<< (4 : Nat))) fun w => PM.pure (SR.retv w)) (popQ List.tail (retQ (Srt p R φ N g fun l => Der p.env (.ty f E (.sort l))))) X s1 := fun h1 u1 c1 c2 ⟨u, hu⟩ => by
    subst hu
    obtain ⟨-, l, r1, l1, -, rfl⟩ := h1.inv.rdSort hC c1
    exact wp_ev r1 (wp_pure ⟨_, l, rfl, l1, c2, h1, u1⟩)
  have srt : ∀ {s1 : St σ} {g1 : Gs} {r : Nat} {C : Expr}, At p R φ N s1 g1 → g1.D r = some C → ∃ v, ld8 p.C s1.mem (nw r <<< (4 : Nat) + 12) = some v ∧ (v = 2 → ∃ u, C = .sort u) := fun h1 c1 => by
    obtain ⟨tg, a, b, c, rr, t1, a1, b1, -, r1, rA, r3, -⟩ := h1.inv.dec hC c1
    refine ⟨_, r1, fun q => ?_⟩
    obtain rfl := (tgt t1 (by decide)).1 q
    cases rr; exact ⟨_, rfl⟩
  refine wp_retS (cFc hA (fun hc => (ih _ hc).inf R op t hG s.dec g e E f hA.dc he hE) fun s1 g1 r C h1 u1 c1 c2 c3 c4 => ?_)
  obtain ⟨v, v1, v2⟩ := srt h1 c1
  refine wp_ev v1 (wp_popS (wp_seqS (wp_ite (fun _ => wp_seqS ?_) fun q => wp_pure (fin h1 u1 c1 c2 (v2 (Classical.not_not.1 q))))))
  refine cFc h1 (fun hc => (ih _ hc).whnf R op t hG s1.dec g1 r C h1.dc c1 (hE.sub c4 c3)) fun s2 g2 r2 C2 h2 u2 d1 d2 d3 d4 => wp_pure ?_
  obtain ⟨v, v1, v2⟩ := srt h2 d1
  exact wp_ev v1 (wp_ite (fun _ => wp_throw (K.hY.ex _ _ _ h2.inv (K.hφ.same h2.ffi))) fun q => wp_pure (fin h2 (u1.trans u2) d1 (.tyRed c2 d2) (v2 (Classical.not_not.1 q))))

end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.step_core
#print axioms ConPanqueque.Lift.Sh.step_core1
#print axioms ConPanqueque.Lift.Sh.step_whnf
#print axioms ConPanqueque.Lift.Sh.step_dstep
#print axioms ConPanqueque.Lift.Sh.step_big
#print axioms ConPanqueque.Lift.Sh.step_blk
#print axioms ConPanqueque.Lift.Sh.step_isprop
#print axioms ConPanqueque.Lift.Sh.step_sort
