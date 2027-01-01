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

end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.step_core
