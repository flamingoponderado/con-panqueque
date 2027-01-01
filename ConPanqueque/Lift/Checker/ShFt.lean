import ConPanqueque.Lift.Checker.ShLs

/-!
# the tables of facts, used

**`Inv.ft`**: the tables may change as long as they say facts.  **`scl_get_wp`**, **`scl_put_wp`**: the table of terms at other levels.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

/-- The level substitution `I`. -/
def lf (I : NM.Inst) (e : Expr) : Expr := e.instantiateLevelParams I.ps I.us

section
variable {p : Pm} {m m' : W → W} {g : Gs}

theorem Inv.ft (hP : Fr p.P) (h : Inv p m g) (hf : Facts p.C p.env m' g.D g.A) (o : ∀ k, k < 2 ^ 64 → ¬ TbW k → m' (nw k) = m (nw k)) : Inv p m' g ∧ Stq m m' g g := by
  have cn : ∀ j, col j = 246960621568 + j := fun _ => rfl
  have o : ∀ k, k < 2 ^ 64 → ¬ (68720001280 ≤ k ∧ k < 68720001600) → ¬ (227903799296 ≤ k ∧ k < 237567475712) → m' (nw k) = m (nw k) := fun k h1 h2 h3 => o k h1 (by unfold TbW; omega)
  have hc : ∀ j, col N0 ≤ j → j < col NE → m' (nw j) = m (nw j) := fun j h1 h2 => by rw [cn] at h1 h2; exact o j (by omega) (by omega) (by omega)
  have hL : ∀ j, j = 68720001136 ∨ (246960619520 ≤ j ∧ j < 247497490432) → m' (nw j) = m (nw j) := fun j hj => o j (by omega) (by omega) (by omega)
  exact ⟨⟨hP _ _ _ h.old fun k hk hn' => o k hk (fun c => hn' (by unfold OwnK; omega)) fun c => hn' (by unfold OwnK; omega), h.perm, h.rows.frame (Atoms.Ext.refl _) fun k h1 h2 => o k (by omega) (by omega) (by omega),
      by rw [o _ (by decide) (by omega) (by omega)]; exact h.nk, by rw [o _ (by decide) (by omega) (by omega)]; exact h.nn, h.cells.congr h.rows h.log hL hc,
      h.hk.congr (Nat.le_refl _) (by decide) (o _ (by decide) (by omega) (by omega)) fun j h1 h2 => o j (by omega) (by omega) (by omega),
      h.hn.congr (Nat.le_refl _) (by decide) (o _ (by decide) (by omega) (by omega)) fun j h1 h2 => o j (by omega) (by omega) (by omega),
      h.walks.congr (o _ (by decide) (by omega) (by omega)) fun j h1 h2 => o j (by omega) (by omega) (by omega), hf,
      h.opn.congr h.rows (o _ (by decide) (by omega) (by omega)) (fun j h1 h2 => o j (by omega) (by omega) (by omega)) hc,
      h.log.congr hL, h.gch.congr fun k h1 h2 => o k (by omega) (by omega) (by omega), h.lch.congr fun k h1 h2 => o k (by omega) (by omega) (by omega), h.rwm.congr h.rows hc, h.sld.congr fun k h1 h2 => o k (by omega) (by omega) (by omega)⟩,
    Stq.of_eq h fun j h1 h2 => by rw [cn, cn] at h2; unfold Par at h2; exact o j h1 (by omega) (by omega)⟩

/-- A table that was not written. -/
theorem tb_old {C : Ctx} {d q c d' q' c' : Nat} {f : W → W} (hL : T64.Lay C (nw d) (nw q) c) (h : T64.Map64 C m (nw d) (nw q) c f) (o : ∀ a, ¬ T64.Own (nw d') (nw q') c' a → m' a = m a)
    (b : d + 64 < 2 ^ 64 ∧ q + 32 * 2 ^ c < 2 ^ 64 ∧ d' + 64 < 2 ^ 64 ∧ q' + 32 * 2 ^ c' < 2 ^ 64) (ds : d + 64 ≤ d' ∨ d' + 64 ≤ d) (dq : d + 64 ≤ q') (qd : d' + 64 ≤ q) (qs : q + 32 * 2 ^ c ≤ q' ∨ q' + 32 * 2 ^ c' ≤ q) : T64.Map64 C m' (nw d) (nw q) c f :=
  T64.Map64.frame hL h fun a ha => o a fun hb => by
    have h1 := own_tb b.1 b.2.1 ha; have h2 := own_tb b.2.2.1 b.2.2.2 hb; omega

/-- Outside of a written table nothing changed. -/
theorem tb_out {d' q' c' : Nat} (o : ∀ a, ¬ T64.Own (nw d') (nw q') c' a → m' a = m a) (b : d' + 64 < 2 ^ 64 ∧ q' + 32 * 2 ^ c' < 2 ^ 64) (hd : 68720001280 ≤ d' ∧ d' + 64 ≤ 68720001600) (hq : 227903799296 ≤ q' ∧ q' + 32 * 2 ^ c' ≤ 237567475712) :
    ∀ k, k < 2 ^ 64 → ¬ TbW k → m' (nw k) = m (nw k) := fun k hk hn => o _ fun h => by
  have := own_tb b.1 b.2 h; rw [nw64 hk] at this; exact hn (by unfold TbW; omega)

theorem lo32_nw {r : Nat} (h : r < 2 ^ 32) : lo32 (nw r) = nw r := nw_eq (by rw [lo_nat, nw64 (by omega), Nat.mod_eq_of_lt h])
theorem nw_ne0 {r : Nat} (h : r < 2 ^ 64) (h0 : r ≠ 0) : nw r ≠ 0 := fun c => h0 ((nw_iff (b := 0) h (by decide)).1 c)
end

section
variable {σ : Type} {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop} {α : Type}

theorem scl_get_wp (hY : Hyp p X) (hR : Clo R) {s : St σ} {g : Gs} (hA : At p R φ N s g) {i e : Nat} {E : Expr} (hi : i < 2 ^ 32) (he : g.D e = some E) {k : W → PM σ α} {Q : α → St σ → Prop}
    (hk : ∀ w s', At p R φ N s' g → (w = 0 ∨ ∃ r, w = nw r ∧ r < N3 ∧ i < g.A.nin ∧ g.D r = some (lf (g.A.inst i) E)) → wp (k w) Q X s') : wp (PM.call (Nm.l_tab_get p.C 68720001280 (nw (e + 2 ^ 32 * i))) k PM.throw) Q X s := by
  have he32 := hA.inv.rows.lt32 he; have hr := (hA.inv.rows.Rng he); unfold Rng at hr
  obtain ⟨f, h1, h2⟩ := hA.inv.facts.scl
  refine wp_callN hA.clk (fun _ => T64.tab_get_wp (s := s.dec) (lays hY.dm).1 h1 (nw_ne0 (by omega) (by omega))) ?_
  rintro w s' hc ⟨rfl, e1, e2⟩
  refine hk _ s' ⟨by rw [e1]; exact hA.inv, by rw [e1]; exact hA.r, by rw [e2]; exact hA.ffi, hc⟩ ?_
  by_cases c : f (nw (e + 2 ^ 32 * i)) = 0
  · exact .inl c
  · obtain ⟨q1, E', r, q2, q3, q4, q5, q6⟩ := h2 i e hi he32 c
    rw [he] at q3; cases q3
    exact .inr ⟨r, q4, q5, q1, q6⟩

theorem scl_put_wp (hY : Hyp p X) (hR : Clo R) (hφ : DropOk φ relName) {s : St σ} {g : Gs} (hA : At p R φ N s g) {i e r : Nat} {E : Expr} (hi : i < 2 ^ 32 ∧ i < g.A.nin) (he : g.D e = some E) (e1 : e < N1) (hr : g.D r = some (lf (g.A.inst i) E)) (r3 : r < N3) {k : W → PM σ α} {Q : α → St σ → Prop}
    (hk : ∀ w s', At p R φ N s' g → wp (k w) Q X s') : wp (PM.call (Nm.l_tab_put p.C 68720001280 (nw (e + 2 ^ 32 * i)) (nw r)) k PM.throw) Q X s := by
  have he32 := hA.inv.rows.lt32 he; have hrr := (hA.inv.rows.Rng he); unfold Rng at hrr
  obtain ⟨⟨f, h1, h2⟩, ⟨f2, a2, b2⟩, ⟨f3, a3⟩, ⟨f4, a4, b4⟩, ⟨f5, a5, b5⟩⟩ := hA.inv.facts
  obtain ⟨l1, l2, l3, l4, l5⟩ := lays hY.dm
  refine wp_callN hA.clk (fun _ => T64.tab_put_wp (s := s.dec) (v := nw r) (fun s => hY.cap 11 s (by decide)) l1 h1 (nw_ne0 (by omega) (by omega)) (hφ.same hA.dec.ffi)) ?_
  rintro w s' hc ⟨q1, q2, q3⟩
  rw [lo32_nw (by omega)] at q2
  have hF : Facts p.C p.env s'.mem g.D g.A := by
    refine ⟨⟨_, q2, fun i' e' h3 h4 h5 => ?_⟩, ⟨f2, tb_old (d := 68720001344) (q := 228977541120) (d' := 68720001280) (q' := 227903799296) (c' := 25) l2 a2 q3 (by decide) (by decide) (by decide) (by decide) (by decide), b2⟩,
      ⟨f3, tb_old (d := 68720001408) (q := 231125024768) (d' := 68720001280) (q' := 227903799296) (c' := 25) l3 a3 q3 (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
      ⟨f4, tb_old (d := 68720001472) (q := 233272508416) (d' := 68720001280) (q' := 227903799296) (c' := 25) l4 a4 q3 (by decide) (by decide) (by decide) (by decide) (by decide), b4⟩,
      ⟨f5, tb_old (d := 68720001536) (q := 235419992064) (d' := 68720001280) (q' := 227903799296) (c' := 25) l5 a5 q3 (by decide) (by decide) (by decide) (by decide) (by decide), b5⟩⟩
    unfold T64.fset at h5 ⊢
    by_cases c : nw (e' + 2 ^ 32 * i') = nw (e + 2 ^ 32 * i)
    · rw [ite_eq_left c] at h5 ⊢
      obtain ⟨rfl, rfl⟩ := pair_inj he32 hi.1 h4 h3 c.symm
      exact ⟨hi.2, E, r, e1, he, rfl, r3, hr⟩
    · rw [ite_eq_right c] at h5 ⊢; exact h2 i' e' h3 h4 h5
  obtain ⟨i1, i2⟩ := hA.inv.ft hY.fr hF (tb_out (d' := 68720001280) (q' := 227903799296) (c' := 25) q3 (by decide) (by decide) (by decide))
  exact hk w s' ⟨i1, hR _ _ _ _ hA.r i2, hA.ffi.trans q1, hc⟩
end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.scl_get_wp
#print axioms ConPanqueque.Lift.Sh.scl_put_wp
