import ConPanqueque.Lift.Trial.LnMid

/-!
# Trial: the writes of an inline constructor, and wide masks

**`mid_writes`**: the writes of the slot, the counters, the reader's entry and the row give `Mid`.  **`app_wide_wp`**: the mask of an application when that of a part is wide.
-/

namespace NM
open ConLeche

theorem Mask.fit_low {m : Mask} {r : Nat} (h : m.clip r = m) (hr : r ≤ 63) : m.low < 2 ^ r ∧ m.ovf = false := by
  unfold Mask.clip at h
  rw [if_pos hr] at h
  have h1 := congrArg Mask.low h; have h2 := congrArg Mask.ovf h
  refine ⟨?_, h2.symm⟩
  have h1 : m.low &&& (2 ^ r - 1) = m.low := h1
  rw [Nat.and_two_pow_sub_one_eq_mod] at h1
  rw [← h1]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem Mask.fit_of {m : Mask} {r : Nat} (h : r ≤ 63 → m.low < 2 ^ r ∧ m.ovf = false) : m.clip r = m := by
  unfold Mask.clip
  by_cases hr : r ≤ 63
  · obtain ⟨h1, h2⟩ := h hr
    rw [if_pos hr, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h1, ← h2]
  · rw [if_neg hr]

/-- Two masks that fit. -/
theorem Mask.fit_or {m1 m2 : Mask} {r1 r2 : Nat} (h1 : m1.clip r1 = m1) (h2 : m2.clip r2 = m2) : (m1.or m2).clip (max r1 r2) = m1.or m2 := by
  refine Mask.fit_of fun hr => ?_
  obtain ⟨a1, a2⟩ := Mask.fit_low h1 (by omega); obtain ⟨b1, b2⟩ := Mask.fit_low h2 (by omega)
  refine ⟨Nat.or_lt_two_pow (Nat.lt_of_lt_of_le a1 (Nat.pow_le_pow_right (by decide) (by omega))) (Nat.lt_of_lt_of_le b1 (Nat.pow_le_pow_right (by decide) (by omega))), ?_⟩
  show (m1.ovf || m2.ovf) = false
  rw [a2, b2]; rfl
end NM

namespace ConPanqueque.Lift.Nd
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Front ConPanqueque.Lift.Lvl
open ConLeche
open NM.L2 (Atoms)

variable {σ : Type}
section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {A : Atoms} {env : Env} {cnt : Nat} {ps ps' : Nat → List W} {n P n' P' : Nat} {sl : Nat → W} {hn : Nat}

/-- **What an inline constructor reads of a part.** -/
structure Part (C : Ctx) (m : W → W) (A : Atoms) (env : Env) (ps : Nat → List W) (n : Nat) (N : W) (t : Expr) (kt : Nat) (fl M : W) (i : Nat) (c : W) : Prop where
  lo : 2 ^ 31 ≤ N.toNat
  k13 : kt ≤ 13
  wd : ld64 C m (N <<< (4 : Nat) + 8) = some (m (w1A N))
  wo : WdOf (m (w1A N)) kt (NM.rng t) fl c
  c32 : c.toNat < 2 ^ 32
  tg : ld8 C m (N <<< (4 : Nat) + 12) = some (nw kt)
  hd : ld32 C m (N <<< (4 : Nat) + 8) = some c
  msk : MW C m N M
  il : i < n
  id : ld32 C m (110595407872 + N <<< (2 : Nat)) = some (nw i)
  val : NVal A env (ps i) t fl (NM.rng t) M

theorem NdE.part (hA : DomAll C) {m : W → W} {B : Nat} (h : NdE C m A env B ps n P) {N : W} {t : Expr} (hd : Den C m A B N t) : ∃ kt fl M i c, Part C m A env ps n N t kt fl M i c := by
  obtain ⟨⟨fl, f1, f2⟩, ⟨w, w1, w2⟩, ⟨M, m1, m2⟩, ⟨i, i1, i2, i3⟩⟩ := h.all N t hd
  obtain ⟨k, _, _, c, r, hk, -⟩ := hd.view
  obtain ⟨g1, g2⟩ := wd_of hA r f1 w1 w2
  have := (node_ad (N := N) r.hi).2 8 (by decide)
  rw [show (8 : W).toNat = 8 from rfl] at this
  exact ⟨k, fl, M, i, c, r.lo, hk, g1, g2, ld32_lt (by omega) r.c, r.tg, r.c, m1, i1, i2, ⟨f2, rfl, m2, i3⟩⟩

/-- The slot is not that of a counter. -/
theorem mid_writes (hA : DomAll C) {m : W → W} (h : NdS C m sl cnt hn) (c27 : cnt < 2 ^ 27) {i ix : Nat} (hi : i < 2 ^ 30) {ky : W × W} (hj : path ky hn ix < 2 ^ 29) (a b : W) :
    ∃ m1 m3 mA, st32 C m (slA (path ky hn ix)) (enc cnt ky) = some m1 ∧ st32 C (upd1 m1 68719476744 (nw (2 ^ 31 + cnt + 1))) (xiA i) (nw (2 ^ 31 + cnt)) = some m3 ∧
      mA = upd1 (upd1 m3 68719483136 (nw (i + 1))) (nw (2 ^ 31 + cnt) <<< (4 : Nat)) (a ||| b <<< (32 : Nat)) ∧
      (∀ q, ¬ InT q → q.toNat ≠ 68719476744 → ¬ Prs q → ¬ (16 * (2 ^ 31 + cnt) ≤ q.toNat ∧ q.toNat < 16 * (2 ^ 31 + cnt) + 16) → mA q = m q) ∧
      ∀ (k : Nat) (c' fl : W) (r : Nat), Mid C m (upd1 mA (w1A (nw (2 ^ 31 + cnt))) (c' ||| nw k <<< (32 : Nat) ||| fl <<< (40 : Nat) ||| nw r <<< (48 : Nat))) sl cnt hn ky ix i k a b c' fl r := by
  have hNB : (nw (2 ^ 31 + cnt)).toNat = 2 ^ 31 + cnt := nw_toNat (by omega)
  generalize hN : nw (2 ^ 31 + cnt) = N at *
  have aN := (node_ad (N := N) (by omega)).1; have aw := w1A_toNat (N := N) (by omega)
  have e44 : (68719476744 : W).toNat = 68719476744 := rfl
  have e36 : (68719483136 : W).toNat = 68719483136 := rfl
  obtain ⟨m1, u1, u2, u3⟩ := slot_st (C := C) hA h.rd hj (enc_lt c27 ky)
  have xn := xiA_nat hi; have xa := align8_toNat (xiA i)
  obtain ⟨m3, v1, v2, v3, v4⟩ := st32_frame (C := C) (m := upd1 m1 68719476744 (nw (2 ^ 31 + cnt + 1))) (a := xiA i) N (by omega) (hA _ (by omega) (by omega) (by omega))
  refine ⟨m1, m3, _, u1, v1, rfl, ?_, fun k c' fl r => ?_⟩
  · intro q q1 q2 q3 q4
    unfold Prs at q3
    rw [upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), v4 _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), u3 _ q1]
  · have g : ∀ q : W, q ≠ w1A N → q ≠ N <<< (4 : Nat) → q ≠ 68719483136 → q ≠ align8 (xiA i) → q ≠ 68719476744 → ¬ InT q →
        upd1 (upd1 (upd1 m3 68719483136 (nw (i + 1))) (N <<< (4 : Nat)) (a ||| b <<< (32 : Nat))) (w1A N) (c' ||| nw k <<< (32 : Nat) ||| fl <<< (40 : Nat) ||| nw r <<< (48 : Nat)) q = m q := fun q q1 q2 q3 q4 q5 q6 => by
      rw [upd1_ne _ _ q1, upd1_ne _ _ q2, upd1_ne _ _ q3, v4 _ q4, upd1_ne _ _ q5, u3 _ q6]
    have g3 : ∀ q : W, q ≠ w1A N → q ≠ N <<< (4 : Nat) → q ≠ 68719483136 →
        upd1 (upd1 (upd1 m3 68719483136 (nw (i + 1))) (N <<< (4 : Nat)) (a ||| b <<< (32 : Nat))) (w1A N) (c' ||| nw k <<< (32 : Nat) ||| fl <<< (40 : Nat) ||| nw r <<< (48 : Nat)) q = m3 q := fun q q1 q2 q3 => by
      rw [upd1_ne _ _ q1, upd1_ne _ _ q2, upd1_ne _ _ q3]
    refine ⟨fun q q1 q2 q3 q4 => ?_, fun j hj' => ?_, ?_, ?_, ?_, ⟨fun j hj' => ?_, ?_, fun q q1 q2 q3 q4 q5 => ?_⟩⟩
    · unfold Prs at q3
      exact g q (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) q1
    · obtain ⟨-, u⟩ := dom_sl (C := C) hA hj'
      unfold InT at u
      rw [← u2 j hj']
      refine ld32_congr (sl_mod j hj') ?_
      rw [g3 _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)), v4 _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega))]
    · rw [g3 _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (by decide), v4 _ (ne_of_toNat (by omega)), upd1_self]
    · rw [hN, upd1_ne _ _ (ne_of_toNat (by omega)), upd1_self]
    · rw [hN, upd1_self]
    · have a5 := xiA_nat hj'; have a6 := align8_toNat (xiA j)
      rw [hN]
      refine (ld32_congr (by omega) (g3 _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)))).trans ?_
      by_cases c : j = i
      · subst c; rw [ite_eq_left rfl, v2, lo32_of (by omega)]
      · rw [ite_eq_right c, v3 _ (by omega) (ne_of_toNat (by omega))]
        refine ld32_congr (by omega) ?_
        rw [upd1_ne _ _ (ne_of_toNat (by omega)), u3 _ (by unfold InT; omega)]
    · rw [upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_self]
    · unfold Prs at q1
      exact g q (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) q3 (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (by unfold InT; omega)

/-- The word of a mask: narrow, or with a number. -/
theorem MW.two (hA : DomAll C) {m : W → W} {N M : W} (h : MW C m N M) (hw : WmN m) : ∃ w, ld32 C m (N <<< (2 : Nat)) = some w ∧
    ((M.toNat < 2 ^ 31 ∧ w = M) ∨ (2 ^ 31 ≤ w.toNat ∧ w.toNat < 2 ^ 32 ∧ 2147483647 < w ∧ ld64 C m (140660178944 + (w >>> (1 : Nat) &&& 536870911) <<< (3 : Nat)) = some M ∧
      2 ^ 31 ≤ M.toNat ∧ ∃ k, k < (m 68719476840).toNat ∧ w = wide k M ∧ m (wA k) = M)) := by
  obtain ⟨w, h1, h2⟩ := h
  refine ⟨w, h1, h2.imp id fun ⟨a, k, k1, k2, k3⟩ => ?_⟩
  unfold WmN at hw
  obtain ⟨r1, r2, r3, -, -⟩ := wide_rd (k := k) (by omega) M
  have a1 := wA_nat (k := k) (by omega)
  have r1' := r1; rw [BitVec.lt_def, show (2147483647 : W).toNat = 2 ^ 31 - 1 from rfl] at r1'
  rw [k2]
  refine ⟨by omega, r2, r1, ?_, a, k, k1, rfl, k3⟩
  rw [r3]
  show ld64 C m (wA k) = _
  rw [ld64_dom (hA _ (by omega) (by omega) (by omega)), k3]

set_option maxHeartbeats 1600000 in
/-- **`fe_app_wide`.** -/
theorem app_wide_wp (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} {N f a Mf Ma : W} (h1 : 2 ^ 31 ≤ N.toNat) (h2 : N.toNat < 2 ^ 32) (hw : WmN s.mem) (hf : MW C s.mem f Mf) (ha : MW C s.mem a Ma) :
    wp (Nm.l_fe_app_wide C N f a) (fun _ s' => MRes C N (Mf ||| Ma) s s') X s := by
  obtain ⟨wf, f1, f2⟩ := hf.two hA hw
  obtain ⟨wa, a1, a2⟩ := ha.two hA hw
  dsimp only [Nm.l_fe_app_wide, Nm.s_fe_app_wide]
  refine wp_ev (a := wf) (by exact f1) (wp_ev (a := wa) (by exact a1) (wp_retS ?_))
  refine wp_seqI (fun vs s1 => vs = [wa, Mf, wa, wf, N, f, a] ∧ Still s s1) ?_ ?_
  · refine wp_ite (fun g => ?_) fun g => wp_pure ⟨?_, rfl, rfl⟩
    · rcases f2 with ⟨q1, rfl⟩ | ⟨-, -, -, q3, -⟩
      · rw [BitVec.lt_def, show (2147483647 : W).toNat = 2 ^ 31 - 1 from rfl] at g; omega
      · exact wp_ev (a := Mf) (by exact q3) (wp_pure ⟨rfl, rfl, rfl⟩)
    · rcases f2 with ⟨q1, rfl⟩ | ⟨-, -, q2, -, -⟩
      · rfl
      · exact absurd q2 g
  rintro vs s1 ⟨rfl, m1, g1⟩
  nrm
  refine wp_seqI (fun vs s1 => vs = [Ma, Mf, wa, wf, N, f, a] ∧ Still s s1) ?_ ?_
  · refine wp_ite (fun g => ?_) fun g => wp_pure ⟨?_, m1, g1⟩
    · rcases a2 with ⟨q1, rfl⟩ | ⟨-, -, -, q3, -⟩
      · rw [BitVec.lt_def, show (2147483647 : W).toNat = 2 ^ 31 - 1 from rfl] at g; omega
      · exact wp_ev (a := Ma) (by show ld64 C s1.mem _ = _; rw [m1]; exact q3) (wp_pure ⟨rfl, m1, g1⟩)
    · rcases a2 with ⟨q1, rfl⟩ | ⟨-, -, q2, -, -⟩
      · rfl
      · exact absurd q2 g
  rintro vs s2 ⟨rfl, m2, g2⟩
  clear m1 g1
  nrm
  refine wp_popS ?_
  -- the mask of a part is that of both
  have reuse : ∀ (s3 : St σ) (w M : W) (R : List W), Still s s3 → Mf ||| Ma = M → 2147483647 < w →
      ((M.toNat < 2 ^ 31 ∧ w = M) ∨ (2 ^ 31 ≤ w.toNat ∧ w.toNat < 2 ^ 32 ∧ 2147483647 < w ∧ ld64 C s.mem (140660178944 + (w >>> (1 : Nat) &&& 536870911) <<< (3 : Nat)) = some M ∧
        2 ^ 31 ≤ M.toNat ∧ ∃ k, k < (s.mem 68719476840).toNat ∧ w = wide k M ∧ s.mem (wA k) = M)) →
      ∀ Q : SR → St σ → Prop, (∀ s', MRes C N (Mf ||| Ma) s s' → Q (.retv 0) s') → wp (PM.upd (fun x_1 => st32 C x_1 (N <<< (2 : Nat)) w) (PM.pure (SR.retv 0))) Q X s3 := by
    intro s3 w M R ⟨m3, g3⟩ e gw hh Q hQ
    rcases hh with ⟨q1, rfl⟩ | ⟨-, q1, -, -, q2, k, k1, k2, k3⟩
    · rw [BitVec.lt_def, show (2147483647 : W).toNat = 2 ^ 31 - 1 from rfl] at gw; omega
    · obtain ⟨m', e1, e2⟩ := mst (C := C) (w := w) (M := M) hA h1 h2 q1 hw (.inr ⟨q2, k, k1, k2, k3⟩)
      refine wp_upd (m := m') (by show st32 C s3.mem _ _ = _; rw [m3]; exact e1) (wp_pure (hQ _ ?_))
      rw [e, show (⟨m', s3.clock, s3.ffi⟩ : St σ) = ⟨m', s3.clock, s.ffi⟩ by rw [g3]]
      exact e2 _
  refine wp_seqI (fun vs s3 => vs = [Mf ||| Ma, Ma, Mf, wa, wf, N, f, a] ∧ Still s s3) ?_ ?_
  · refine wp_ite (fun g => wp_ite (fun g2 => ?_) fun g2 => wp_pure ⟨rfl, m2, by assumption⟩) fun g => wp_pure ⟨rfl, m2, by assumption⟩
    exact reuse s2 wf Mf [] ⟨m2, by assumption⟩ g g2 f2 _ fun s' q => q
  rintro vs s3 ⟨rfl, m3, g3⟩
  nrm
  refine wp_seqI (fun vs s3 => vs = [Mf ||| Ma, Ma, Mf, wa, wf, N, f, a] ∧ Still s s3) ?_ ?_
  · refine wp_ite (fun g => wp_ite (fun g2 => ?_) fun g2 => wp_pure ⟨rfl, m3, g3⟩) fun g => wp_pure ⟨rfl, m3, g3⟩
    exact reuse s3 wa Ma [] ⟨m3, g3⟩ g g2 a2 _ fun s' q => q
  rintro vs s4 ⟨rfl, m4, g4⟩
  nrm
  refine wp_call ((nd_setmask_wp (s := s4.dec) hA hX h1 h2 (by show WmN s4.mem; rw [m4]; exact hw) (.inl rfl) (.inl rfl) (.inl rfl)).imp ?_ fun _ _ _ x => wp_throw x)
  intro _ s5 r
  refine wp_pure ?_
  show MRes C N _ s s5
  have m4' : s4.dec.mem = s.mem := m4
  have g4' : s4.dec.ffi = s.ffi := g4
  exact ⟨r.ffi.trans g4', r.mw, fun N' M' n1 n2 n3 hh => r.old N' M' n1 n2 n3 (by rw [m4']; exact hh), by have := r.fr; rw [m4'] at this; exact this, r.n⟩
end
end ConPanqueque.Lift.Nd
#print axioms ConPanqueque.Lift.Nd.mid_writes
#print axioms ConPanqueque.Lift.Nd.app_wide_wp
