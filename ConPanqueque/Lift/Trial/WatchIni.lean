import ConPanqueque.Lift.Trial.WatchRun

/-!
# Trial: the rows of the watched names are written (`fe_winit_wp`)
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Txt
open ConLeche

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- What the writing of the rows writes. -/
def WtW (q : W) : Prop := q.toNat = 68719483488 ∨ (136367308800 ≤ q.toNat ∧ q.toNat < 136367312928)

/-- `n` rows are written. -/
structure WtP (m0 : W → W) (φ : HolFfiState σ) (n : Nat) (s : St σ) : Prop where
  cnt : s.mem 68719483488 = nw n
  rows : ∀ i, i < n → ∀ r, WL[i]? = some r → s.mem (wtA (i + 1)) = nw r.pw ∧ s.mem (wtA (i + 1) + 8) = nw r.len ∧ s.mem (wtA (i + 1) + 16) = r.w0 ∧ s.mem (wtA (i + 1) + 24) = r.w1 ∧ s.mem (wtA (i + 1) + 32) = r.cell
  same : ∀ q, ¬ WtW q → s.mem q = m0 q
  ffi : s.ffi = φ

theorem wadd_call (hA : DomAll C) {α : Type} {m0 : W → W} {φ : HolFfiState σ} {s : St σ} {n : Nat} (h : WtP m0 φ n s) {r : WE} (hr : WL[n]? = some r) {a b c d e f : W} (ha : a = nw r.pw) (hb : b = nw r.len) (hc : c = r.w0) (hd : d = r.w1) (he : e = r.cell)
    {k : W → PM σ α} {Q : α → St σ → Prop} (hK : ∀ s', WtP m0 φ (n + 1) s' → wp (k (nw (n + 1))) Q X s') : wp ((Nm.l_fe_wadd C a b c d e f).call k PM.throw) Q X s := by
  have hn : n < 85 := (List.getElem?_eq_some_iff.mp hr).1
  subst ha hb hc hd he
  refine wp_call ?_
  dsimp only [Nm.l_fe_wadd, Nm.s_fe_wadd]
  obtain ⟨m, c0, φ'⟩ := s
  obtain ⟨h1, h2, h3, h4⟩ := h
  dsimp only at h1 h2 h3 h4
  subst h4
  refine wp_ev (a := nw n) (by show ld64 C m 68719483488 = _; rw [ld64, ite_eq_left (hA _ (by decide) (by decide) (by decide)), h1]) ?_
  rw [show nw n + 1 = nw (n + 1) from (BitVec.ofNat_add n 1).symm]
  have b0 := wtA_nat (k := n + 1) (by omega)
  have b1 := wtA_off (k := n + 1) (c := 8) (o := 8) (by omega) rfl (by omega)
  have b2 := wtA_off (k := n + 1) (c := 16) (o := 16) (by omega) rfl (by omega)
  have b3 := wtA_off (k := n + 1) (c := 24) (o := 24) (by omega) rfl (by omega)
  have b4 := wtA_off (k := n + 1) (c := 32) (o := 32) (by omega) rfl (by omega)
  have b5 := wtA_off (k := n + 1) (c := 40) (o := 40) (by omega) rfl (by omega)
  have kw : (68719483488 : W).toNat = 68719483488 := rfl
  refine wp_st64 (hA (wtA (n + 1)) (by omega) (by omega) (by omega)) ?_
  refine wp_st64 (hA (wtA (n + 1) + 8) (by omega) (by omega) (by omega)) ?_
  refine wp_st64 (hA (wtA (n + 1) + 16) (by omega) (by omega) (by omega)) ?_
  refine wp_st64 (hA (wtA (n + 1) + 24) (by omega) (by omega) (by omega)) ?_
  refine wp_st64 (hA (wtA (n + 1) + 32) (by omega) (by omega) (by omega)) ?_
  refine wp_st64 (hA (wtA (n + 1) + 40) (by omega) (by omega) (by omega)) ?_
  refine wp_st64 (hA 68719483488 (by decide) (by decide) (by decide)) ?_
  refine wp_pure (hK _ ?_)
  show WtP m0 φ' (n + 1) (⟨upd1 (upd1 (upd1 (upd1 (upd1 (upd1 (upd1 m (wtA (n + 1)) (nw r.pw)) (wtA (n + 1) + 8) (nw r.len)) (wtA (n + 1) + 16) r.w0) (wtA (n + 1) + 24) r.w1) (wtA (n + 1) + 32) r.cell) (wtA (n + 1) + 40) f) 68719483488 (nw (n + 1)), _, φ'⟩ : St σ)
  have old : ∀ q : W, q.toNat ≠ 68719483488 → (q.toNat < 136367308800 + 48 * (n + 1) ∨ 136367308800 + 48 * (n + 1) + 48 ≤ q.toNat) →
      upd1 (upd1 (upd1 (upd1 (upd1 (upd1 (upd1 m (wtA (n + 1)) (nw r.pw)) (wtA (n + 1) + 8) (nw r.len)) (wtA (n + 1) + 16) r.w0) (wtA (n + 1) + 24) r.w1) (wtA (n + 1) + 32) r.cell) (wtA (n + 1) + 40) f) 68719483488 (nw (n + 1)) q = m q := fun q h1 h2 => by
    rw [upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega))]
  refine ⟨by dsimp only; exact upd1_self _ _ _, fun i hi q hq => ?_, fun q hq => ?_, rfl⟩
  · by_cases c : i = n
    · subst c
      obtain rfl : r = q := Option.some.inj (hr.symm.trans hq)
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_self]
      · rw [upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_self]
      · rw [upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_self]
      · rw [upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_self]
      · rw [upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_self]
    · obtain ⟨a1, a2, a3, a4, a5⟩ := h2 i (by omega) q hq
      have d0 := wtA_nat (k := i + 1) (by omega)
      have d1 := wtA_off (k := i + 1) (c := 8) (o := 8) (by omega) rfl (by omega)
      have d2 := wtA_off (k := i + 1) (c := 16) (o := 16) (by omega) rfl (by omega)
      have d3 := wtA_off (k := i + 1) (c := 24) (o := 24) (by omega) rfl (by omega)
      have d4 := wtA_off (k := i + 1) (c := 32) (o := 32) (by omega) rfl (by omega)
      dsimp only
      exact ⟨(old _ (by omega) (by omega)).trans a1, (old _ (by omega) (by omega)).trans a2, (old _ (by omega) (by omega)).trans a3, (old _ (by omega) (by omega)).trans a4, (old _ (by omega) (by omega)).trans a5⟩
  · unfold WtW at hq
    exact (old q (by omega) (by omega)).trans (h3 q (by unfold WtW; omega))

theorem WtP.wt {m0 : W → W} {φ : HolFfiState σ} {s : St σ} (h : WtP m0 φ 85 s) : WtT s.mem := fun i r hr => h.rows i (List.getElem?_eq_some_iff.mp hr).1 r hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
/-- **All rows are written.** -/
theorem fe_winit_wp (hA : DomAll C) {s : St σ} (h0 : s.mem 68719483488 = 0) {Q : W → St σ → Prop} (hK : ∀ s', WtP s.mem s.ffi 85 s' → Q 0 s') : wp (Nm.l_fe_winit C) Q X s := by
  have h : WtP s.mem s.ffi 0 s := ⟨h0, fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ => rfl, rfl⟩
  dsimp only [Nm.l_fe_winit, Nm.s_fe_winit]
  refine wp_retS (wp_seqS (wadd_call hA (n := 0) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_))
  refine wadd_call hA (n := 1) h rfl rfl rfl rfl rfl rfl fun s h => wp_popS ?_
  refine wp_seqS (wadd_call hA (n := 2) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 3) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 4) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 5) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 6) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 7) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 8) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 9) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 10) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 11) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 12) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 13) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 14) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 15) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 16) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 17) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 18) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 19) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 20) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 21) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 22) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 23) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 24) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 25) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 26) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 27) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 28) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 29) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 30) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 31) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 32) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 33) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 34) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 35) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 36) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 37) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 38) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 39) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 40) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 41) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 42) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 43) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 44) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 45) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 46) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 47) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 48) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 49) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 50) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 51) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 52) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 53) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 54) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 55) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 56) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 57) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 58) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 59) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 60) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 61) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 62) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 63) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 64) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 65) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 66) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 67) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 68) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 69) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure (wp_popS ?_))
  refine wp_seqS (wadd_call hA (n := 70) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 71) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 72) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 73) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 74) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 75) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 76) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 77) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 78) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 79) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 80) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 81) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 82) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 83) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  refine wp_seqS (wadd_call hA (n := 84) h rfl rfl rfl rfl rfl rfl fun s h => wp_pure ?_)
  exact wp_pure (hK s h)

end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.fe_winit_wp
