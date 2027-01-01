import ConPanqueque.Lift.Checker.ShNum

/-!
# the other tables of facts, used

Equal terms (`scp`), fields of structures (`scf`), terms with a type that was given (`sckT`), fields that may be projected (`sckG`).
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

section
variable {σ : Type} {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop} {α : Type}

theorem scp_get_wp (hY : Hyp p X) {s : St σ} {g : Gs} (hA : At p R φ N s g) {a b : Nat} {A B : Expr} (ha : a < 2 ^ 32 ∧ 0 < a) (hb : b < 2 ^ 32) (da : g.D a = some A) (db : g.D b = some B) {k : W → PM σ α} {Q : α → St σ → Prop}
    (hk : ∀ w s', At p R φ N s' g → (w ≠ 0 → w ≠ 1 → Der p.env (.cv A B)) → wp (k w) Q X s') : wp (PM.call (Nm.l_tab_get p.C 68720001344 (nw (b + 2 ^ 32 * a))) k PM.throw) Q X s := by
  obtain ⟨⟨f1, a1, b1⟩, ⟨f2, a2, b2⟩, ⟨f3, a3⟩, ⟨f4, a4, b4⟩, ⟨f5, a5, b5, c5⟩⟩ := hA.inv.facts
  obtain ⟨l1, l2, l3, l4, l5⟩ := lays hY.dm
  refine wp_callN hA.clk (fun _ => T64.tab_get_wp (s := s.dec) l2 a2 (nw_ne0 (by omega) (by omega))) ?_
  rintro w s' hc ⟨rfl, e1, e2⟩
  refine hk _ s' ⟨by rw [e1]; exact hA.inv, by rw [e1]; exact hA.r, by rw [e2]; exact hA.ffi, hc⟩ ?_
  intro h h'
  obtain ⟨E, F, x1, x2, x3⟩ := b2 a b ha.1 hb h h'
  rw [da] at x1; rw [db] at x2; cases x1; cases x2; exact x3

theorem scp_put_wp (hY : Hyp p X) (hR : Clo R) (hφ : DropOk φ relName) {s : St σ} {g : Gs} (hA : At p R φ N s g) {a b : Nat} {A B : Expr} (ha : a < 2 ^ 32 ∧ 0 < a) (hb : b < 2 ^ 32) (da : g.D a = some A) (db : g.D b = some B) {r : W} (hr : r ≠ 0 → Der p.env (.cv A B)) {k : W → PM σ α} {Q : α → St σ → Prop}
    (hk : ∀ w s', At p R φ N s' g → wp (k w) Q X s') : wp (PM.call (Nm.l_tab_put p.C 68720001344 (nw (b + 2 ^ 32 * a)) (r + 1)) k PM.throw) Q X s := by
  obtain ⟨⟨f1, a1, b1⟩, ⟨f2, a2, b2⟩, ⟨f3, a3⟩, ⟨f4, a4, b4⟩, ⟨f5, a5, b5, c5⟩⟩ := hA.inv.facts
  obtain ⟨l1, l2, l3, l4, l5⟩ := lays hY.dm
  refine wp_callN hA.clk (fun _ => T64.tab_put_wp (s := s.dec) (v := r + 1) (fun s => hY.cap 11 s (by decide)) l2 a2 (nw_ne0 (by omega) (by omega)) (hφ.same hA.dec.ffi)) ?_
  rintro w s' hc ⟨q1, q2, q3⟩
  have hF : Facts p.C p.env s'.mem g.D g.A := by
    refine ⟨⟨f1, tb_old (d := 68720001280) (q := 227903799296) (d' := 68720001344) (q' := 228977541120) (c' := 26) l1 a1 q3 (by decide) (by decide) (by decide) (by decide) (by decide), b1⟩,
      ⟨_, q2, ?_⟩,
      ⟨f3, tb_old (d := 68720001408) (q := 231125024768) (d' := 68720001344) (q' := 228977541120) (c' := 26) l3 a3 q3 (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
      ⟨f4, tb_old (d := 68720001472) (q := 233272508416) (d' := 68720001344) (q' := 228977541120) (c' := 26) l4 a4 q3 (by decide) (by decide) (by decide) (by decide) (by decide), b4⟩,
      ⟨f5, tb_old (d := 68720001536) (q := 235419992064) (d' := 68720001344) (q' := 228977541120) (c' := 26) l5 a5 q3 (by decide) (by decide) (by decide) (by decide) (by decide), b5, c5⟩⟩
    intro a' b' h3 h4 h5 h6
    unfold T64.fset at h5 h6
    by_cases c : nw (b' + 2 ^ 32 * a') = nw (b + 2 ^ 32 * a)
    · rw [ite_eq_left c] at h6
      obtain ⟨rfl, rfl⟩ := pair_inj hb ha.1 h4 h3 c.symm
      exact ⟨A, B, da, db, hr fun c => h6 (by rw [c]; decide)⟩
    · rw [ite_eq_right c] at h5 h6; exact b2 a' b' h3 h4 h5 h6
  obtain ⟨i1, i2⟩ := hA.inv.ft hY.fr hF (tb_out (d' := 68720001344) (q' := 228977541120) (c' := 26) q3 (by decide) (by decide) (by decide))
  exact hk w s' ⟨i1, hR _ _ _ _ hA.r i2, hA.ffi.trans q1, hc⟩

theorem scf_get_wp (hY : Hyp p X) {s : St σ} {g : Gs} (hA : At p R φ N s g) {i sn u : Nat} {U : Expr} (hi : i < 32) (hs : sn < 2 ^ 27) (hu : u < 2 ^ 32 ∧ 0 < u) (du : g.D u = some U) {k : W → PM σ α} {Q : α → St σ → Prop}
    (hk : ∀ w s', At p R φ N s' g → (w = 0 ∨ ∃ r, w = nw r ∧ Fct p.env g.D U (.rd (.proj (g.A.name sn) i U) ·) r) → wp (k w) Q X s') : wp (PM.call (Nm.l_tab_get p.C 68720001472 (nw (u + 2 ^ 32 * (sn + 2 ^ 27 * i)))) k PM.throw) Q X s := by
  obtain ⟨⟨f1, a1, b1⟩, ⟨f2, a2, b2⟩, ⟨f3, a3⟩, ⟨f4, a4, b4⟩, ⟨f5, a5, b5, c5⟩⟩ := hA.inv.facts
  obtain ⟨l1, l2, l3, l4, l5⟩ := lays hY.dm
  refine wp_callN hA.clk (fun _ => T64.tab_get_wp (s := s.dec) l4 a4 (nw_ne0 (by omega) (by omega))) ?_
  rintro w s' hc ⟨rfl, e1, e2⟩
  refine hk _ s' ⟨by rw [e1]; exact hA.inv, by rw [e1]; exact hA.r, by rw [e2]; exact hA.ffi, hc⟩ ?_
  by_cases c : f4 (nw (u + 2 ^ 32 * (sn + 2 ^ 27 * i))) = 0
  · exact .inl c
  · obtain ⟨U', r, x1, x2, -, x3⟩ := b4 i sn u hi hs hu.1 c
    rw [du] at x1; cases x1; exact .inr ⟨r, x2, x3⟩

theorem scf_put_wp (hY : Hyp p X) (hR : Clo R) (hφ : DropOk φ relName) {s : St σ} {g : Gs} (hA : At p R φ N s g) {i sn u : Nat} {U : Expr} (hi : i < 32) (hs : sn < 2 ^ 27) (hu : u < 2 ^ 32 ∧ 0 < u) (du : g.D u = some U) {r : Nat} (hr : Fct p.env g.D U (.rd (.proj (g.A.name sn) i U) ·) r) {k : W → PM σ α} {Q : α → St σ → Prop}
    (hk : ∀ w s', At p R φ N s' g → wp (k w) Q X s') : wp (PM.call (Nm.l_tab_put p.C 68720001472 (nw (u + 2 ^ 32 * (sn + 2 ^ 27 * i))) (nw r)) k PM.throw) Q X s := by
  obtain ⟨⟨f1, a1, b1⟩, ⟨f2, a2, b2⟩, ⟨f3, a3⟩, ⟨f4, a4, b4⟩, ⟨f5, a5, b5, c5⟩⟩ := hA.inv.facts
  obtain ⟨l1, l2, l3, l4, l5⟩ := lays hY.dm
  refine wp_callN hA.clk (fun _ => T64.tab_put_wp (s := s.dec) (v := nw r) (fun s => hY.cap 11 s (by decide)) l4 a4 (nw_ne0 (by omega) (by omega)) (hφ.same hA.dec.ffi)) ?_
  rintro w s' hc ⟨q1, q2, q3⟩
  have r32 : r < 2 ^ 32 := by obtain ⟨E, x, -⟩ := hr; exact hA.inv.rows.lt32 x
  rw [lo32_nw r32] at q2
  have hF : Facts p.C p.env s'.mem g.D g.A := by
    refine ⟨⟨f1, tb_old (d := 68720001280) (q := 227903799296) (d' := 68720001472) (q' := 233272508416) (c' := 26) l1 a1 q3 (by decide) (by decide) (by decide) (by decide) (by decide), b1⟩,
      ⟨f2, tb_old (d := 68720001344) (q := 228977541120) (d' := 68720001472) (q' := 233272508416) (c' := 26) l2 a2 q3 (by decide) (by decide) (by decide) (by decide) (by decide), b2⟩,
      ⟨f3, tb_old (d := 68720001408) (q := 231125024768) (d' := 68720001472) (q' := 233272508416) (c' := 26) l3 a3 q3 (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
      ⟨_, q2, ?_⟩,
      ⟨f5, tb_old (d := 68720001536) (q := 235419992064) (d' := 68720001472) (q' := 233272508416) (c' := 26) l5 a5 q3 (by decide) (by decide) (by decide) (by decide) (by decide), b5, c5⟩⟩
    intro i' s' u' h1 h2 h3 h5
    unfold T64.fset at h5 ⊢
    by_cases c : nw (u' + 2 ^ 32 * (s' + 2 ^ 27 * i')) = nw (u + 2 ^ 32 * (sn + 2 ^ 27 * i))
    · rw [ite_eq_left c] at h5 ⊢
      obtain ⟨rfl, x⟩ := pair_inj hu.1 (by omega) h3 (by omega) c.symm
      obtain ⟨rfl, rfl⟩ : sn = s' ∧ i = i' := by omega
      exact ⟨U, r, du, rfl, r32, hr⟩
    · rw [ite_eq_right c] at h5 ⊢; exact b4 i' s' u' h1 h2 h3 h5
  obtain ⟨i1, i2⟩ := hA.inv.ft hY.fr hF (tb_out (d' := 68720001472) (q' := 233272508416) (c' := 26) q3 (by decide) (by decide) (by decide))
  exact hk w s' ⟨i1, hR _ _ _ _ hA.r i2, hA.ffi.trans q1, hc⟩

theorem sckT_get_wp (hY : Hyp p X) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e t : Nat} {E T : Expr} (ha : e < 2 ^ 32 ∧ 0 < e) (ht : N0 ≤ t ∧ t < 2 ^ 32) (de : g.D e = some E) (dt : g.D t = some T) {k : W → PM σ α} {Q : α → St σ → Prop}
    (hk : ∀ w s', At p R φ N s' g → (w ≠ 0 → Der p.env (.chk E T)) → wp (k w) Q X s') : wp (PM.call (Nm.l_tab_get p.C 68720001536 (nw (t + 2 ^ 32 * e))) k PM.throw) Q X s := by
  obtain ⟨⟨f1, a1, b1⟩, ⟨f2, a2, b2⟩, ⟨f3, a3⟩, ⟨f4, a4, b4⟩, ⟨f5, a5, b5, c5⟩⟩ := hA.inv.facts
  obtain ⟨l1, l2, l3, l4, l5⟩ := lays hY.dm
  refine wp_callN hA.clk (fun _ => T64.tab_get_wp (s := s.dec) l5 a5 (nw_ne0 (by omega) (by omega))) ?_
  rintro w s' hc ⟨rfl, e1, e2⟩
  refine hk _ s' ⟨by rw [e1]; exact hA.inv, by rw [e1]; exact hA.r, by rw [e2]; exact hA.ffi, hc⟩ ?_
  intro h
  obtain ⟨E', T', x1, x2, x3⟩ := b5 e t ha.1 ht.1 ht.2 h
  rw [de] at x1; rw [dt] at x2; cases x1; cases x2; exact x3

theorem sckT_put_wp (hY : Hyp p X) (hR : Clo R) (hφ : DropOk φ relName) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e t : Nat} {E T : Expr} (ha : e < 2 ^ 32 ∧ 0 < e) (ht : N0 ≤ t ∧ t < 2 ^ 32) (de : g.D e = some E) (dt : g.D t = some T) (hr : Der p.env (.chk E T)) {k : W → PM σ α} {Q : α → St σ → Prop}
    (hk : ∀ w s', At p R φ N s' g → wp (k w) Q X s') : wp (PM.call (Nm.l_tab_put p.C 68720001536 (nw (t + 2 ^ 32 * e)) (1)) k PM.throw) Q X s := by
  obtain ⟨⟨f1, a1, b1⟩, ⟨f2, a2, b2⟩, ⟨f3, a3⟩, ⟨f4, a4, b4⟩, ⟨f5, a5, b5, c5⟩⟩ := hA.inv.facts
  obtain ⟨l1, l2, l3, l4, l5⟩ := lays hY.dm
  refine wp_callN hA.clk (fun _ => T64.tab_put_wp (s := s.dec) (v := 1) (fun s => hY.cap 11 s (by decide)) l5 a5 (nw_ne0 (by omega) (by omega)) (hφ.same hA.dec.ffi)) ?_
  rintro w s' hc ⟨q1, q2, q3⟩
  have hF : Facts p.C p.env s'.mem g.D g.A := by
    refine ⟨⟨f1, tb_old (d := 68720001280) (q := 227903799296) (d' := 68720001536) (q' := 235419992064) (c' := 26) l1 a1 q3 (by decide) (by decide) (by decide) (by decide) (by decide), b1⟩,
      ⟨f2, tb_old (d := 68720001344) (q := 228977541120) (d' := 68720001536) (q' := 235419992064) (c' := 26) l2 a2 q3 (by decide) (by decide) (by decide) (by decide) (by decide), b2⟩,
      ⟨f3, tb_old (d := 68720001408) (q := 231125024768) (d' := 68720001536) (q' := 235419992064) (c' := 26) l3 a3 q3 (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
      ⟨f4, tb_old (d := 68720001472) (q := 233272508416) (d' := 68720001536) (q' := 235419992064) (c' := 26) l4 a4 q3 (by decide) (by decide) (by decide) (by decide) (by decide), b4⟩,
      ⟨_, q2, ?_⟩⟩
    refine ⟨fun e' t' h1 h2 h3 h5 => ?_, fun c' i' h1 h2 h5 => ?_⟩
    · unfold T64.fset at h5
      by_cases c : nw (t' + 2 ^ 32 * e') = nw (t + 2 ^ 32 * e)
      · obtain ⟨rfl, rfl⟩ := pair_inj ht.2 ha.1 h3 h1 c.symm
        exact ⟨E, T, de, dt, hr⟩
      · rw [ite_eq_right c] at h5; exact b5 e' t' h1 h2 h3 h5
    · unfold T64.fset at h5
      have n0 : N0 = 2147483648 := rfl
      by_cases c : nw (i' + 2 ^ 32 * c') = nw (t + 2 ^ 32 * e)
      · obtain ⟨rfl, rfl⟩ := pair_inj ht.2 ha.1 (by omega) h1 c.symm; omega
      · rw [ite_eq_right c] at h5; exact c5 c' i' h1 h2 h5
  obtain ⟨i1, i2⟩ := hA.inv.ft hY.fr hF (tb_out (d' := 68720001536) (q' := 235419992064) (c' := 26) q3 (by decide) (by decide) (by decide))
  exact hk w s' ⟨i1, hR _ _ _ _ hA.r i2, hA.ffi.trans q1, hc⟩

theorem sckG_get_wp (hY : Hyp p X) {s : St σ} {g : Gs} (hA : At p R φ N s g) {c i : Nat} {sn : Name} {us : List Level} (ha : c < 2 ^ 32 ∧ 0 < c) (hi : i < N0) (dc : g.D c = some (.const sn us)) {k : W → PM σ α} {Q : α → St σ → Prop}
    (hk : ∀ w s', At p R φ N s' g → (w ≠ 0 → ∃ entry, p.env.findProj? sn i = some entry ∧ Der p.env (.guard entry us)) → wp (k w) Q X s') : wp (PM.call (Nm.l_tab_get p.C 68720001536 (nw (i + 2 ^ 32 * c))) k PM.throw) Q X s := by
  have n0 : N0 = 2147483648 := rfl
  obtain ⟨⟨f1, a1, b1⟩, ⟨f2, a2, b2⟩, ⟨f3, a3⟩, ⟨f4, a4, b4⟩, ⟨f5, a5, b5, c5⟩⟩ := hA.inv.facts
  obtain ⟨l1, l2, l3, l4, l5⟩ := lays hY.dm
  refine wp_callN hA.clk (fun _ => T64.tab_get_wp (s := s.dec) l5 a5 (nw_ne0 (by omega) (by omega))) ?_
  rintro w s' hc ⟨rfl, e1, e2⟩
  refine hk _ s' ⟨by rw [e1]; exact hA.inv, by rw [e1]; exact hA.r, by rw [e2]; exact hA.ffi, hc⟩ ?_
  intro h
  obtain ⟨s', us', entry, x1, x2, x3⟩ := c5 c i ha.1 hi h
  rw [dc] at x1; cases x1; exact ⟨entry, x2, x3⟩

theorem sckG_put_wp (hY : Hyp p X) (hR : Clo R) (hφ : DropOk φ relName) {s : St σ} {g : Gs} (hA : At p R φ N s g) {c i : Nat} {sn : Name} {us : List Level} (ha : c < 2 ^ 32 ∧ 0 < c) (hi : i < N0) (dc : g.D c = some (.const sn us)) {entry : ProjEntry} (hp : p.env.findProj? sn i = some entry) (hr : Der p.env (.guard entry us)) {k : W → PM σ α} {Q : α → St σ → Prop}
    (hk : ∀ w s', At p R φ N s' g → wp (k w) Q X s') : wp (PM.call (Nm.l_tab_put p.C 68720001536 (nw (i + 2 ^ 32 * c)) (1)) k PM.throw) Q X s := by
  have n0 : N0 = 2147483648 := rfl
  obtain ⟨⟨f1, a1, b1⟩, ⟨f2, a2, b2⟩, ⟨f3, a3⟩, ⟨f4, a4, b4⟩, ⟨f5, a5, b5, c5⟩⟩ := hA.inv.facts
  obtain ⟨l1, l2, l3, l4, l5⟩ := lays hY.dm
  refine wp_callN hA.clk (fun _ => T64.tab_put_wp (s := s.dec) (v := 1) (fun s => hY.cap 11 s (by decide)) l5 a5 (nw_ne0 (by omega) (by omega)) (hφ.same hA.dec.ffi)) ?_
  rintro w s' hc ⟨q1, q2, q3⟩
  have hF : Facts p.C p.env s'.mem g.D g.A := by
    refine ⟨⟨f1, tb_old (d := 68720001280) (q := 227903799296) (d' := 68720001536) (q' := 235419992064) (c' := 26) l1 a1 q3 (by decide) (by decide) (by decide) (by decide) (by decide), b1⟩,
      ⟨f2, tb_old (d := 68720001344) (q := 228977541120) (d' := 68720001536) (q' := 235419992064) (c' := 26) l2 a2 q3 (by decide) (by decide) (by decide) (by decide) (by decide), b2⟩,
      ⟨f3, tb_old (d := 68720001408) (q := 231125024768) (d' := 68720001536) (q' := 235419992064) (c' := 26) l3 a3 q3 (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
      ⟨f4, tb_old (d := 68720001472) (q := 233272508416) (d' := 68720001536) (q' := 235419992064) (c' := 26) l4 a4 q3 (by decide) (by decide) (by decide) (by decide) (by decide), b4⟩,
      ⟨_, q2, ?_⟩⟩
    refine ⟨fun e' t' h1 h2 h3 h5 => ?_, fun c' i' h1 h2 h5 => ?_⟩
    · unfold T64.fset at h5
      by_cases q : nw (t' + 2 ^ 32 * e') = nw (i + 2 ^ 32 * c)
      · obtain ⟨rfl, rfl⟩ := pair_inj (by omega) ha.1 h3 h1 q.symm; omega
      · rw [ite_eq_right q] at h5; exact b5 e' t' h1 h2 h3 h5
    · unfold T64.fset at h5
      by_cases q : nw (i' + 2 ^ 32 * c') = nw (i + 2 ^ 32 * c)
      · obtain ⟨rfl, rfl⟩ := pair_inj (by omega) ha.1 (by omega) h1 q.symm
        exact ⟨sn, us, entry, dc, hp, hr⟩
      · rw [ite_eq_right q] at h5; exact c5 c' i' h1 h2 h5
  obtain ⟨i1, i2⟩ := hA.inv.ft hY.fr hF (tb_out (d' := 68720001536) (q' := 235419992064) (c' := 26) q3 (by decide) (by decide) (by decide))
  exact hk w s' ⟨i1, hR _ _ _ _ hA.r i2, hA.ffi.trans q1, hc⟩

end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.scp_put_wp
#print axioms ConPanqueque.Lift.Sh.scf_put_wp
#print axioms ConPanqueque.Lift.Sh.sckT_put_wp
#print axioms ConPanqueque.Lift.Sh.sckG_put_wp
