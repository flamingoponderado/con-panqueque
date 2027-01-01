import ConPanqueque.Lift.Checker.ShIg

/-!
# `sc_inst`

**`sc_inst_wp`**: `sc_inst(e, p, n)` is the term `e` with the `n` terms at `p` for its loose variables.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

section
variable {σ : Type} {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop}

/-- `R` is closed under steps that leave the stack. -/
def Cla (R : (W → W) → Gs → Prop) : Prop := ∀ m m' g g', R m g → Sta m m' g g' → R m' g'

theorem Cla.clo (h : Cla R) : Clo R := fun m m' g g' h1 h2 => h m m' g g' h1 h2.sta

theorem Clp.cla {R : (W → W) → Gs → Prop} (h : Clp R) : Cla R := fun m m' g g' h1 h2 => h m m' g g' h1 h2.toStp

theorem Cla.of (m : W → W) (g : Gs) : Cla fun m' g' => Sta m m' g g' := fun _ _ _ _ h1 h2 => h1.trans h2

/-- **The `n` terms at `b`**, the outermost variable's first. -/
def Arb (m : W → W) (D : Nat → Option Expr) (b n : Nat) (v : Nat → Expr) : Prop :=
  b % 4 = 0 ∧ 143881404416 ≤ b ∧ b + 4 * n ≤ 148176371712 ∧ ∀ j, j < n → D (rd m (b + 4 * (n - 1 - j))) = some (v j)

theorem Arb.arr {m : W → W} {D : Nat → Option Expr} {b n : Nat} {v : Nat → Expr} (h : Arb m D b n v) (hn : 0 < n) : Arr m D (b + 4 * (n - 1)) n v := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨by omega, by omega, by omega, fun j hj => by rw [show b + 4 * (n - 1) - 4 * j = b + 4 * (n - 1 - j) by omega]; exact h4 j hj⟩

theorem Arb.mono {m m' : W → W} {D D' : Nat → Option Expr} {b n : Nat} {v : Nat → Expr} (h : Arb m D b n v) (hD : Le D D') (e : ∀ k, 143881404416 ≤ k → k < 148176371712 → m' (nw k) = m (nw k)) : Arb m' D' b n v := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, h3, fun j hj => by rw [rd_congr (by omega) (e _ (by omega) (by omega))]; exact hD _ _ (h4 j hj)⟩

/-- **A walk that puts terms in is begun and done**: the parameters are set. -/
theorem walk_ig (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hS : Svc σ p) (hR : Cla R) (hφ : DropOk φ relName) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e n q0 : Nat} {E : Expr} {v : Nat → Expr} (he : g.D e = some E) (hv : Arr s.mem g.D q0 n v) (hn : n < 2 ^ 32)
    (hr : 1 ≤ NM.rng E) (hb : E.looseBVarsBounded n = true) {Q : SR → St σ → Prop} (hQ : ∀ w s', Ans p R φ N g (ins v n E 0) w s' → Q (.retv w) s') (x : List W) {K : List W → PM σ SR}
    (hK : K x = (Nm.l_sc_ig p.C (nw e) 0).call (fun w => PM.pure (SR.retv w)) PM.throw) :
    wp (PM.upd (fun m => st64 p.C m 68720001032 (nw q0)) (PM.upd (fun m => st64 p.C m 68720001040 (nw n)) (((Nm.l_sc_walk p.C).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS K))) Q X s := by
  have hC := hY.dm
  refine wp_upd (st64_nw hC (k := 68720001032) _ (by decide) (by decide) (by decide)) (wp_upd (st64_nw hC (k := 68720001040) _ (by decide) (by decide) (by decide)) (wp_seqS ?_))
  generalize hm : upd1 (upd1 s.mem (nw 68720001032) (nw q0)) (nw 68720001040) (nw n) = m1
  have ev : ∀ k, k < 2 ^ 64 → m1 (nw k) = if k = 68720001040 then nw n else if k = 68720001032 then nw q0 else s.mem (nw k) := fun k hk => by rw [← hm, upd_nw _ _ (by omega) hk, upd_nw _ _ (by omega) hk]
  obtain ⟨i1, a1⟩ := hA.inv.par (m' := m1) hY.fr hC fun k hk hn => by rw [ev k hk, ite_eq_right fun c => hn (by unfold Par; omega), ite_eq_right fun c => hn (by unfold Par; omega)]
  refine wp_callN (s := { s with mem := m1 }) (Q' := fun _ s' => Inv p s'.mem (g.walk (mng (ins v n))) ∧ Sta m1 s'.mem g (g.walk (mng (ins v n))) ∧ s'.ffi = s.ffi ∧ s'.mem (nw 68720001024) = nw (g.gn + 1) ∧
    ∀ k, k < 2 ^ 64 → k ≠ 68720001024 → k ≠ 68720001104 → s'.mem (nw k) = m1 (nw k)) hA.clk (fun _ => sc_walk_wp (s := St.dec { s with mem := m1 }) hY i1 (hφ.same hA.ffi) (mng (ins v n))) fun _ s2 hc2 ⟨i2, a2, f2, e2, o2⟩ => wp_pure ?_
  show wp (K x) Q X s2
  rw [hK]
  have hA2 : At p (fun m g' => Stq s2.mem m (g.walk (mng (ins v n))) g') φ N s2 (g.walk (mng (ins v n))) := ⟨i2, Stq.refl _ _, by rw [f2]; exact hA.ffi, hc2⟩
  have hR2 : Clo (fun m g' => Stq s2.mem m (g.walk (mng (ins v n))) g') := fun _ _ _ _ h1 h2 => h1.trans h2
  have hP : Put (fun m g' => Stq s2.mem m (g.walk (mng (ins v n))) g') q0 n v := by
    refine ⟨fun m g' h => hv.mono h.D fun k h1 h2 => ?_, fun m g' h => ?_, fun m g' h => ?_⟩
    · rw [h.all k h1 h2, a2.all k h1 h2]; exact a1.all k h1 h2
    · rw [h.par _ (.inr (.inl rfl)), o2 _ (by decide) (by decide) (by decide)]; show m1 _ = _; rw [ev _ (by decide)]; rfl
    · rw [h.par _ (.inr (.inr (.inl rfl))), o2 _ (by decide) (by decide) (by decide)]; show m1 _ = _; rw [ev _ (by decide)]; rfl
  have hW : Wkg (fun m g' => Stq s2.mem m (g.walk (mng (ins v n))) g') (g.gn + 1) (ins v n) := fun m g' h =>
    ⟨by rw [h.par _ (.inl rfl)]; exact e2, by rw [h.wk']; exact if_pos rfl⟩
  refine wp_callN hA2.clk (fun _ => ((sc_ig_wp2 hctx hY hS hR2 hφ hP hW N s2.dec _ 0 e E hA2.dec he (by omega) hr (by rw [Nat.zero_add]; exact hb)).1)) fun w s3 _ h => wp_pure (hQ w s3 ?_)
  obtain ⟨g3, r, rfl, h1, h2, h3⟩ := h
  exact ⟨g3, r, rfl, h1, ⟨h2.inv, hR _ _ _ _ hA.r ((a1.trans a2).trans h2.r.sta), h2.ffi, h2.clk⟩, ⟨h3.D, h3.A⟩⟩

set_option maxHeartbeats 1000000 in
/-- **`sc_inst`.** -/
theorem sc_inst_wp (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hS : Svc σ p) (hR : Cla R) (hφ : DropOk φ relName) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e n b : Nat} {E : Expr} {v : Nat → Expr} (he : g.D e = some E) (hv : Arb s.mem g.D b n v)
    (h1 : NM.rng E < 65535) (h2 : NM.rng E ≤ n) : wp (Nm.l_sc_inst p.C (nw e) (nw b) (nw n)) (Ans p R φ N g (ins v n E 0)) X s := by
  have hC := hY.dm
  have q := hA.inv.rows.Rng he; have q' := q.ad; unfold Rng at q
  have hv' := hv
  obtain ⟨v1, v2, v3, v4⟩ := hv
  have bd : E.looseBVarsBounded n = true := Expr.looseBVarsBounded_mono h2 (bounded_of_rng (by omega) (Nat.le_refl _))
  have same : ins v n E 0 = E → wp (PM.pure (nw e)) (Ans p R φ N g (ins v n E 0)) X s := fun c => wp_pure ⟨g, e, rfl, by rw [c]; exact he, hA, Up.refl _⟩
  show wp (if nw n = 0 then PM.pure (nw e) else _) _ _ _
  simp only [Fd_sc_ig hctx, Fd_sc_ip hctx, Fd_sc_sz hctx]
  refine wp_ite (fun c => same ?_) fun c => ?_
  · obtain rfl : n = 0 := (nw_iff (b := 0) (by omega) (by omega)).1 c
    exact ins_zero _ _
  have hn : 0 < n := Nat.pos_of_ne_zero fun c' => c (by rw [c']; rfl)
  obtain ⟨h, w1, w2⟩ := hA.inv.hw hC he
  have w3 := w2.r
  refine wp_ev w1 (wp_ite (fun c => same (ins_self (bounded_of_rng (by omega) ?_))) fun c => ?_)
  · rw [w3] at c; have := (nw_iff (b := 0) (by omega) (by omega)).1 c; omega
  have r1 : 1 ≤ NM.rng E := Nat.pos_of_ne_zero fun c' => c (by rw [w3, c']; rfl)
  have eq0 : nw b + (nw n - 1) <<< (2 : Nat) = nw (b + 4 * (n - 1)) := by
    rw [show (1 : W) = nw 1 from rfl, nw_sub (by omega) (by omega), nw_shl (by omega), nw_add]
  refine wp_ev w1 (wp_retS (wp_seqS ?_))
  rw [eq0, w3]
  refine wp_pos ((nw_le (by omega) (by omega)).2 h2) ?_
  rw [nw_shl (by omega), show (214748366848 : W) = nw 214748366848 from rfl, show (4 : W) = nw 4 from rfl, nw_add, nw_add]
  refine wp_ev (ld32_rd hC (by omega) (by omega) (by omega)) (wp_popS (wp_seqS ?_))
  have go : ∀ (u : W) (s1 : St σ), At p (fun m g' => R m g' ∧ Sta s.mem m g g') φ N s1 g → wp (if [u, nw (b + 4 * (n - 1)), nw e, nw b, nw n].getD 0 0 < 256 then
        (Nm.l_sc_ip p.C (nw e) (nw (b + 4 * (n - 1))) 65536).call (fun w => PM.pure (SR.retv w)) PM.throw else PM.pure (SR.norm [u, nw (b + 4 * (n - 1)), nw e, nw b, nw n]))
      (popQ List.tail (seqQ (fun x => PM.upd (fun m => st64 p.C m 68720001032 (x.getD 0 0)) (PM.upd (fun m => st64 p.C m 68720001040 (x.getD 3 0)) (((Nm.l_sc_walk p.C).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun x =>
        (Nm.l_sc_ig p.C (x.getD 1 0) 0).call (fun w => PM.pure (SR.retv w)) PM.throw))) (retQ (Ans p R φ N g (ins v n E 0))) X)) X s1 := fun u s1 hA1 => by
    have hv1 : Arr s1.mem g.D (b + 4 * (n - 1)) n v := (hv'.arr hn).mono (Le.refl _) hA1.r.2.all
    have hR1 : Cla fun m g' => R m g' ∧ Sta s.mem m g g' := fun _ _ _ _ h1 h2 => ⟨hR _ _ _ _ h1.1 h2, h1.2.trans h2⟩
    have hs : ∀ w s', Ans p (fun m g' => R m g' ∧ Sta s.mem m g g') φ N g (ins v n E 0) w s' → Ans p R φ N g (ins v n E 0) w s' := fun w s' ⟨g2, r, h1, h2, h3, h4⟩ => ⟨g2, r, h1, h2, ⟨h3.inv, h3.r.1, h3.ffi, h3.clk⟩, h4⟩
    refine wp_ite (fun _ => wp_callN hA1.clk (fun _ => ?_) fun w s' _ h => wp_pure (hs w s' h)) fun _ => wp_pure ?_
    · have := sc_ip_wp hctx hY hS hR1.clo hφ (q0 := b + 4 * (n - 1)) (n := n) (v := v) (fun m g' h => (hv'.arr hn).mono h.2.D h.2.all) N s1.dec g 0 e E hA1.dec he (by omega) r1 (by rw [Nat.zero_add]; exact bd)
      rwa [show qq (b + 4 * (n - 1)) 0 = nw (b + 4 * (n - 1)) from rfl, show kk 0 = 65536 by unfold kk; rfl] at this
    · exact walk_ig hctx hY hS hR1 hφ hA1 he hv1 (by omega) r1 bd hs _ rfl
  have hA0 : At p (fun m g' => R m g' ∧ Sta s.mem m g g') φ N s g := ⟨hA.inv, ⟨hA.r, Sta.refl _ _⟩, hA.ffi, hA.clk⟩
  refine wp_ite (fun _ => ?_) fun _ => wp_pure (go _ _ hA0)
  refine wp_callN (Q' := SzQ p (fun m g' => R m g' ∧ Sta s.mem m g g') φ N g) hA.clk (fun _ => ?_) fun w s' _ ⟨_, _, _, h⟩ => wp_pure (go _ _ h)
  exact sc_sz_wp hctx hY (fun _ _ _ _ h1 h2 => ⟨hR _ _ _ _ h1.1 h2.sta, h1.2.trans h2.sta⟩) N s.dec g e E hA0.dec he r1
end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.sc_inst_wp
