import ConPanqueque.Lift.Trial.BkWs

/-!
# Trial: the placeholders of the parameters

**`Kx.phs`**: `nest_phs n` gives the array of `nestPhs n`; it is made once and grown when more are asked for.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}


theorem nestPhs_get {n j : Nat} (h : j < (nestPhs n).length) : (nestPhs n)[j] = .fvar j (.sort .zero) := by simp [nestPhs]

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- A front part of an array. -/
theorem Kx.Ts.front {x : Kx V G g0 s} {p : W} {ts us : List Expr} (h : x.Ts p ts) (hl : us.length ≤ ts.length) (he : ∀ j (h : j < us.length), us[j] = ts[j]'(by omega)) : x.Ts p us := by
  obtain ⟨ws, h1, h2, h3⟩ := h
  refine ⟨ws.take us.length, fun j hj => ?_, by rw [List.length_take]; omega, fun j hj hj' => ?_⟩
  · have hj' := hj
    rw [List.length_take] at hj'
    obtain ⟨⟨a1, a2, a3⟩, a4⟩ := h1 j (by omega)
    rw [List.getElem_take]; exact ⟨⟨a1, a2, by rw [List.length_take]; omega⟩, a4⟩
  · rw [List.length_take] at hj
    rw [List.getElem_take, he j hj']; exact h3 j (by omega) (by omega)

set_option maxHeartbeats 1000000 in
/-- **`nest_phs`**. -/
theorem Kx.phl0 (x : Kx V G g0 s) {H : Nat → Prop} {n : Nat} (hw : x.Phl H) (hs : x.S0) (hb : ∀ a, H a → a < x.top) (hn : n < 2 ^ 31) :
    wp (Nm.l_nest_phs C (nw n)) (fun p s' => ∃ y : Kx V G g0 s', x.Le x.top PhZ y ∧ y.Phl H ∧ y.Ts p (nestPhs n) ∧ Avd H p.toNat n) X s := by
  obtain ⟨p, m, p1, p2, p3, p4, p5⟩ := hw
  have dm : ∀ (m : W → W) (a : W), 68719478608 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0 ∧ (a.toNat < 68719478656 ∨ 292057776128 ≤ a.toNat) → ld64 C m a = some (m a) := fun m a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  dsimp only [Nm.l_nest_phs, Nm.s_nest_phs]
  refine wp_ev ((dm _ _ (by decide)).trans (congrArg some p2)) (wp_ite (fun q => wp_ev ((dm _ _ (by decide)).trans (congrArg some p1)) (wp_pure ⟨x, .refl _, ⟨p, m, p1, p2, p3, p4, p5⟩, ?_⟩)) fun q => wp_retS ?_)
  · have q : n ≤ m := by
      have := BitVec.le_def.1 q
      rwa [nw_toNat (by omega), nw_toNat (by omega)] at this
    exact ⟨p4.front (by rw [nestPhs_len, nestPhs_len]; exact q) fun j hj => by rw [nestPhs_get, nestPhs_get], fun a a1 a2 => p5 a a1 (by omega)⟩
  have hn0 : m < n := Nat.lt_of_not_le fun h => q (BitVec.le_def.2 (by rw [nw_toNat (by omega), nw_toNat (by omega)]; exact h))
  rw [e1]
  refine wp_call ((x.dec.room (n := n + 1) (by omega)).imp (fun a s2 ⟨d, d1, d2, d3⟩ => wp_popS (wp_seqS ?_)) fun _ _ _ q => wp_throw q)
  have d2 : a.toNat = x.top := d2
  have xd : x.Le x.top NoW d := x.le_dec.trans d1 (Nat.le_refl _)
  have d32 : a.toNat + 4 * (n + 1) ≤ d.top := d3.2.2
  have hdh := d.th
  have x8 := x.t8
  refine wp_count (a := 0) (b := 2) (n := n) (by omega) (fun i vs s5 => i ≤ n ∧ ∃ z : Kx V G g0 s5, vs = [nw i, a, nw n] ∧ x.Le x.top NoW z ∧ d.top ≤ z.top ∧ z.Fil a (n + 1) (fun j => j < i) (fun j => .fvar j (.sort .zero)))
    (fun i vs s2 ⟨h1, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, d, rfl, xd, Nat.le_refl _, .start d3 fun j _ q => absurd q (Nat.not_lt_zero _)⟩
  · rintro i vs s5 hi ⟨-, z, rfl, z1, z2, z3⟩
    have zs : z.S0 := z1.s0 (fun q => q.elim) hs
    refine wp_ev (dm _ _ (by decide)) ?_
    show wp (PM.call (Fd C Nm.prog _ [13, nw i, s5.mem 68719478616, 0]) _ _) _ _ _
    rw [Fd_ndmk G.hctx]
    have zd : z.Le z.top NoW z.dec.dec := z.le_dec.trans z.dec.le_dec (Nat.le_refl _)
    refine wp_call ((z.dec.dec.fvar (i := i) (by omega) (zd.den (show z.D (s5.mem 68719478616) (.sort .zero) from zs))).imp (fun h s6 ⟨u, u1, u2⟩ => ?_) fun _ _ _ q => wp_throw q)
    have zu : z.Le z.top NoW u := zd.trans u1 (Nat.le_refl _)
    obtain ⟨m1, k1, -, v, k3, k4, k5⟩ := (z3.move zu (Nat.le_refl _)).put (j := i) (by omega) u2 (Z := NoW)
    refine wp_upd k1 (wp_pure ?_)
    have uv : u.Le x.top NoW v := k3.mono (by omega) fun _ q => q
    have zt := zu.top
    refine ⟨hi, v, by show [nw i + 1, _, _] = _; rw [e1], (z1.trans zu z1.top).trans uv (Nat.le_refl _), by omega, k5.re fun j _ hj => ⟨?_, rfl⟩⟩
    show j < i ∨ j = i
    omega
  rintro vs s5 ⟨-, z, rfl, z1, z2, z3⟩
  show wp _ _ _ _
  have ht : z.Ts a (nestPhs n) := z3.ts (by rw [nestPhs_len]; omega) (fun j hj => by rwa [nestPhs_len] at hj) fun j hj => nestPhs_get hj
  obtain ⟨q2, z6, r1, r2⟩ := z.wcel (a := 292057776432) a (by decide) (by decide)
  refine wp_upd q2 ?_
  obtain ⟨q3, z7, r3, r4⟩ := z6.wcel (a := 292057776440) (nw n) (by decide) (by decide)
  refine wp_upd q3 (wp_pure ?_)
  have zz : z.Le z.top PhZ z7 := ((r1 _).mono (Nat.le_refl _) fun _ q => .inl q).trans ((r3 z.top).mono (Nat.le_refl _) fun _ q => .inr q) (Nat.le_refl _)
  have ht7 := zz.ts ht (Nat.le_refl _)
  refine ⟨z7, z1.no.trans zz z1.top, ⟨a, n, ?_, ?_, hn, ht7, fun q q1 _ q3 => by have := hb q q3; omega⟩, ht7, fun q (q1 : a.toNat ≤ q) _ q3 => by have := hb q q3; omega⟩
  rotate_left
  · show upd1 (upd1 s5.mem 292057776432 a) 292057776440 (nw n) 292057776440 = nw n
    exact upd1_self (upd1 s5.mem 292057776432 a) 292057776440 (nw n)
  show upd1 (upd1 s5.mem 292057776432 a) 292057776440 (nw n) 292057776432 = a
  rw [upd1_ne _ _ (by decide)]; exact upd1_self s5.mem 292057776432 a

theorem Kx.phs (x : Kx V G g0 s) {H : Nat → Prop} {st : NestState} {l : List NestKey} {t n : Nat} (hw : x.Wks H st l t) (hs : x.S0) (hb : ∀ a, H a → a < x.top) (hn : n < 2 ^ 31) :
    wp (Nm.l_nest_phs C (nw n)) (fun p s' => ∃ y : Kx V G g0 s', x.Le x.top PhZ y ∧ y.Wks H st l t ∧ y.Ts p (nestPhs n) ∧ Avd H p.toNat n) X s :=
  (x.phl0 hw.ph hs hb hn).imp (fun _ _ ⟨y, y1, y2, y3, y4⟩ => ⟨y, y1, hw.phl y1 (Nat.le_refl _) (fun _ q => q) y2, y3, y4⟩) fun _ _ _ q => q
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.phl0
#print axioms ConPanqueque.Lift.Front.Kx.phs
