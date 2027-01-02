import ConPanqueque.Lift.Checker.LnMid

/-!
# the writes of an inline constructor, and wide masks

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
structure Part (C : Ctx) (m : W → W) (A : Atoms) (env : Env) (ps : Nat → List W) (n : Nat) (N : W) (t : Expr) (kt : Nat) (fl M Fr : W) (i : Nat) (c : W) : Prop where
  lo : 2 ^ 31 ≤ N.toNat
  al : N.toNat % 16 = 0
  k13 : kt ≤ 13
  wd : ld64 C m (N + 8) = some (m (w1A N))
  wo : WdOf (m (w1A N)) kt (NM.rng t) fl c
  c32 : c.toNat < 2 ^ 32
  tg : ld8 C m (N + 12) = some (nw kt)
  hd : ld32 C m (N + 8) = some c
  msk : MW C m N M Fr
  il : i < n
  id : ld32 C m (118648471552 + N >>> (2 : Nat)) = some (nw i)
  val : NVal A env (ps i) t fl (NM.rng t) M Fr

theorem NdE.part (hA : DomAll C) {m : W → W} {B : Nat} (h : NdE C m A env B ps n P) {N : W} {t : Expr} (hd : Den C m A B N t) : ∃ kt fl M Fr i c, Part C m A env ps n N t kt fl M Fr i c := by
  obtain ⟨⟨fl, f1, f2⟩, ⟨w, w1, w2⟩, ⟨M, Fr, m1, m2⟩, ⟨i, i1, i2, i3⟩⟩ := h.all N t hd
  obtain ⟨k, _, _, c, r, hk, -⟩ := hd.view
  obtain ⟨g1, g2⟩ := wd_of hA r f1 w1 w2
  have := r.al; have := (node_ad (N := N) r.hi) 8 (by decide)
  rw [show (8 : W).toNat = 8 from rfl] at this
  exact ⟨k, fl, M, Fr, i, c, r.lo, r.al, hk, g1, g2, ld32_lt (by omega) r.c, r.tg, r.c, m1, i1, i2, ⟨f2, rfl, m2, i3⟩⟩

/-- **The writes after that of the slot**, if there is one. -/
theorem mid_rest (hA : DomAll C) {m m1 : W → W} {sl' : Nat → W} (c27 : cnt < 2 ^ 27) {i : Nat} (hi : i < 2 ^ 30) (a b : W) (u2 : ∀ j, j < 2 ^ 29 → ld32 C m1 (slA j) = some (sl' j)) (u3 : ∀ q, ¬ InT q → m1 q = m q) :
    ∃ m3, st32 C (upd1 m1 68719476744 (nw (2 ^ 31 + 16 * cnt + 16))) (xiA i) (nw (2 ^ 31 + 16 * cnt)) = some m3 ∧
      ∀ m5, Xn m3 m5 i → ∃ mA, mA = upd1 m5 (nw (2 ^ 31 + 16 * cnt)) (a ||| b <<< (32 : Nat)) ∧
      (∀ q, ¬ InT q → q.toNat ≠ 68719476744 → ¬ Prs q → ¬ (2 ^ 31 + 16 * cnt ≤ q.toNat ∧ q.toNat < 2 ^ 31 + 16 * cnt + 16) → mA q = m q) ∧
      ∀ (k : Nat) (c' fl : W) (r : Nat), Mid C m (upd1 mA (w1A (nw (2 ^ 31 + 16 * cnt))) (c' ||| nw k <<< (32 : Nat) ||| fl <<< (40 : Nat) ||| nw r <<< (48 : Nat))) sl' cnt i k a b c' fl r := by
  have hNB : (nw (2 ^ 31 + 16 * cnt)).toNat = 2 ^ 31 + 16 * cnt := nw_toNat (by omega)
  generalize hN : nw (2 ^ 31 + 16 * cnt) = N at *
  have aw := w1A_toNat (N := N) (by omega)
  have e44 : (68719476744 : W).toNat = 68719476744 := rfl
  have e36 : (68719483136 : W).toNat = 68719483136 := rfl
  have e84 : (68719483184 : W).toNat = 68719483184 := rfl
  have xn := xiA_nat hi; have xa := align8_toNat (xiA i)
  obtain ⟨m3, v1, v2, v3, v4⟩ := st32_frame (C := C) (m := upd1 m1 68719476744 (nw (2 ^ 31 + 16 * cnt + 16))) (a := xiA i) N (by omega) (hA _ (by omega) (by omega) (by omega))
  refine ⟨m3, v1, fun m5 hm => ⟨_, rfl, ?_, fun k c' fl r => ?_⟩⟩
  · intro q q1 q2 q3 q4
    unfold Prs at q3
    rw [upd1_ne _ _ (ne_of_toNat (by omega)), hm.out _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)), v4 _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), u3 _ q1]
  · have g3 : ∀ q : W, q ≠ w1A N → q ≠ N → q ≠ 68719483136 → q ≠ 68719483184 →
        upd1 (upd1 m5 N (a ||| b <<< (32 : Nat))) (w1A N) (c' ||| nw k <<< (32 : Nat) ||| fl <<< (40 : Nat) ||| nw r <<< (48 : Nat)) q = m3 q := fun q q1 q2 q3 q4 => by
      rw [upd1_ne _ _ q1, upd1_ne _ _ q2, hm.out _ q3 q4]
    have g : ∀ q : W, q ≠ w1A N → q ≠ N → q ≠ 68719483136 → q ≠ 68719483184 → q ≠ align8 (xiA i) → q ≠ 68719476744 → ¬ InT q →
        upd1 (upd1 m5 N (a ||| b <<< (32 : Nat))) (w1A N) (c' ||| nw k <<< (32 : Nat) ||| fl <<< (40 : Nat) ||| nw r <<< (48 : Nat)) q = m q := fun q q1 q2 q3 q3' q4 q5 q6 => by
      rw [g3 q q1 q2 q3 q3', v4 _ q4, upd1_ne _ _ q5, u3 _ q6]
    refine ⟨fun q q1 q2 q3 q4 => ?_, fun j hj' => ?_, ?_, ?_, ?_, ⟨fun j hj' => ?_, fun M hM hM2 => ?_, fun q q1 q2 q3 q3' q4 q5 => ?_⟩⟩
    · unfold Prs at q3
      exact g q (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) q1
    · obtain ⟨-, u⟩ := dom_sl (C := C) hA hj'
      unfold InT at u
      rw [← u2 j hj']
      refine ld32_congr (sl_mod j hj') ?_
      rw [g3 _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)), v4 _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega))]
    · rw [g3 _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (by decide) (by decide), v4 _ (ne_of_toNat (by omega)), upd1_self]
    · rw [hN, upd1_ne _ _ (ne_of_toNat (by omega)), upd1_self]
    · rw [hN, upd1_self]
    · have a5 := xiA_nat hj'; have a6 := align8_toNat (xiA j)
      rw [hN]
      refine (ld32_congr (by omega) (g3 _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)))).trans ?_
      by_cases c : j = i
      · subst c; rw [ite_eq_left rfl, v2, lo32_of (by omega)]
      · rw [ite_eq_right c, v3 _ (by omega) (ne_of_toNat (by omega))]
        refine ld32_congr (by omega) ?_
        rw [upd1_ne _ _ (ne_of_toNat (by omega)), u3 _ (by unfold InT; omega)]
    · rw [upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega))]
      refine hm.cnt M hM ?_
      rw [v4 _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), u3 _ (by unfold InT; omega)]; exact hM2
    · unfold Prs at q1
      exact g q (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) q3 q3' (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (by unfold InT; omega)

/-- The slot is not that of a counter. -/
theorem mid_writes (hA : DomAll C) {m : W → W} (h : NdS C m sl cnt hn) (c27 : cnt < 2 ^ 27) {i ix : Nat} (hi : i < 2 ^ 30) {ky : W × W} (hj : path ky hn ix < 2 ^ 29) (a b : W) :
    ∃ m1 m3, st32 C m (slA (path ky hn ix)) (enc cnt ky) = some m1 ∧ st32 C (upd1 m1 68719476744 (nw (2 ^ 31 + 16 * cnt + 16))) (xiA i) (nw (2 ^ 31 + 16 * cnt)) = some m3 ∧
      ∀ m5, Xn m3 m5 i → ∃ mA, mA = upd1 m5 (nw (2 ^ 31 + 16 * cnt)) (a ||| b <<< (32 : Nat)) ∧
      (∀ q, ¬ InT q → q.toNat ≠ 68719476744 → ¬ Prs q → ¬ (2 ^ 31 + 16 * cnt ≤ q.toNat ∧ q.toNat < 2 ^ 31 + 16 * cnt + 16) → mA q = m q) ∧
      ∀ (k : Nat) (c' fl : W) (r : Nat), Mid C m (upd1 mA (w1A (nw (2 ^ 31 + 16 * cnt))) (c' ||| nw k <<< (32 : Nat) ||| fl <<< (40 : Nat) ||| nw r <<< (48 : Nat))) (fun j => if j = path ky hn ix then enc cnt ky else sl j) cnt i k a b c' fl r := by
  obtain ⟨m1, u1, u2, u3⟩ := slot_st (C := C) hA h.rd hj (enc_lt c27 ky)
  obtain ⟨m3, v⟩ := mid_rest hA c27 hi a b u2 u3
  exact ⟨m1, m3, u1, v⟩

/-- **The counter after the number `i`.** -/
theorem xnext_in (hA : DomAll C) {i : Nat} (hi : i < 2 ^ 30) {vs : List W} {k : List W → PM σ SR} {Q : SR → St σ → Prop} {X : MlS → W → St σ → Prop} {s : St σ} (h : ∀ m', Xn s.mem m' i → wp (k vs) Q X { s with mem := m' }) :
    wp (PM.seqS (if nw i = s.mem 68719483136 then PM.upd (fun x => st64 C x 68719483136 (nw i + 1)) (PM.pure (SR.norm vs)) else
      if s.mem 68719483136 < nw i then PM.ev (fun s => ld64 C s.mem 68719483184) fun v_1 => PM.upd (fun x => st64 C x 68719483184 (v_1 + s.mem 68719483136 - nw i)) (PM.upd (fun x => st64 C x 68719483136 (nw i + 1)) (PM.pure (SR.norm vs)))
      else PM.ev (fun s => ld64 C s.mem 68719483184) fun v => PM.upd (fun x => st64 C x 68719483184 (v + 1)) (PM.pure (SR.norm vs))) k) Q X s := by
  refine wp_seqI (fun vs' s' => vs' = vs ∧ ∃ m', Xn s.mem m' i ∧ s' = { s with mem := m' }) ?_ fun _ _ ⟨e1, m', x, e2⟩ => by subst e1; subst e2; exact h m' x
  have ni := nw_toNat (n := i) (by omega)
  have e1 : nw i + 1 = nw (i + 1) := Lvl.nw_succ (n := i) (by omega)
  refine wp_ite (fun g => ?_) fun g => wp_ite (fun g2 => ?_) fun g2 => ?_
  · refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure ⟨rfl, _, ⟨fun N hN e => ?_, fun q q1 _ => upd1_ne _ _ q1⟩, rfl⟩)
    obtain rfl : i = N := by rw [e] at g; have := congrArg BitVec.toNat g; rwa [ni, nw_toNat (by omega)] at this
    rw [upd1_self, e1]; unfold nxN; rw [ite_eq_right (Nat.lt_irrefl _)]
  · refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure ⟨rfl, _, ⟨fun N hN e => ?_, fun q q1 q2 => (upd1_ne _ _ q1).trans (upd1_ne _ _ q2)⟩, rfl⟩)))
    rw [e, BitVec.lt_def, ni, nw_toNat (by omega)] at g2
    rw [upd1_self, e1]; unfold nxN; rw [ite_eq_right (by omega)]
  · refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure ⟨rfl, _, ⟨fun N hN e => ?_, fun q _ q2 => upd1_ne _ _ q2⟩, rfl⟩))
    rw [e, BitVec.lt_def, ni, nw_toNat (by omega)] at g2
    have : i ≠ N := fun c => g (by rw [e, c])
    rw [upd1_ne _ _ (by decide), e]; unfold nxN; rw [ite_eq_left (by omega)]

theorem xnext_wp (hA : DomAll C) {i : Nat} (hi : i < 2 ^ 30) {vs : List W} {k : List W → PM σ SR} {Q : SR → St σ → Prop} {X : MlS → W → St σ → Prop} {s : St σ} (h : ∀ m', Xn s.mem m' i → wp (k vs) Q X { s with mem := m' }) :
    wp (PM.ev (fun x => ld64 C x.mem 68719483136) fun v => PM.seqS (if nw i = v then PM.upd (fun x => st64 C x 68719483136 (nw i + 1)) (PM.pure (SR.norm vs)) else
      if v < nw i then PM.ev (fun s => ld64 C s.mem 68719483184) fun v_1 => PM.upd (fun x => st64 C x 68719483184 (v_1 + v - nw i)) (PM.upd (fun x => st64 C x 68719483136 (nw i + 1)) (PM.pure (SR.norm vs)))
      else PM.ev (fun s => ld64 C s.mem 68719483184) fun v => PM.upd (fun x => st64 C x 68719483184 (v + 1)) (PM.pure (SR.norm vs))) k) Q X s :=
  wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (xnext_in hA hi h)

/-- The same, where a variable ends after it. -/
theorem xnext_pop (hA : DomAll C) {i : Nat} (hi : i < 2 ^ 30) {vs : List W} {f : List W → List W} {k : List W → PM σ SR} {Q : SR → St σ → Prop} {X : MlS → W → St σ → Prop} {s : St σ} (h : ∀ m', Xn s.mem m' i → wp (k vs) (popQ f Q) X { s with mem := m' }) :
    wp (PM.ev (fun x => ld64 C x.mem 68719483136) fun v => PM.popS f (PM.seqS (if nw i = v then PM.upd (fun x => st64 C x 68719483136 (nw i + 1)) (PM.pure (SR.norm vs)) else
      if v < nw i then PM.ev (fun s => ld64 C s.mem 68719483184) fun v_1 => PM.upd (fun x => st64 C x 68719483184 (v_1 + v - nw i)) (PM.upd (fun x => st64 C x 68719483136 (nw i + 1)) (PM.pure (SR.norm vs)))
      else PM.ev (fun s => ld64 C s.mem 68719483184) fun v => PM.upd (fun x => st64 C x 68719483184 (v + 1)) (PM.pure (SR.norm vs))) k)) Q X s :=
  wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_popS (xnext_in hA hi h))

/-- The word of a mask: narrow, or with a number. -/
theorem MW.two (hA : DomAll C) {m : W → W} {N M F : W} (h : MW C m N M F) (hw : WmN m) : ∃ w, ld32 C m (N >>> (2 : Nat) + 536870912) = some w ∧
    ((M.toNat < 2 ^ 31 ∧ w = M) ∨ (2 ^ 31 ≤ w.toNat ∧ w.toNat < 2 ^ 32 ∧ 2147483647 < w ∧ ld64 C m (140660178944 + (w >>> (1 : Nat) &&& 536870911) <<< (3 : Nat)) = some M ∧
      2 ^ 31 ≤ M.toNat ∧ ∃ k, k < (m 68719476840).toNat ∧ w = wide k M ∧ m (wA k) = M)) := by
  obtain ⟨-, -, w, h1, h2⟩ := h
  refine ⟨w, h1, h2.imp id fun ⟨a, k, k1, k2, k3, _⟩ => ?_⟩
  unfold WmN at hw
  obtain ⟨r1, r2, r3, -, -⟩ := wide_rd (k := k) (by omega) M
  have a1 := wA_nat (k := k) (by omega)
  have r1' := r1; rw [BitVec.lt_def, show (2147483647 : W).toNat = 2 ^ 31 - 1 from rfl] at r1'
  rw [k2]
  refine ⟨by omega, r2, r1, ?_, a, k, k1, rfl, k3⟩
  rw [r3]
  show ld64 C m (wA k) = _
  rw [ld64_dom (hA _ (by omega) (by omega) (by omega)), k3]

/-- The smaller of two bounds goes with both masks. -/
theorem fcut_min {M1 M2 F1 F2 F : W} (h1 : M1.toNat < 2 ^ 63 → F1 = 4294967295) (h2 : M2.toNat < 2 ^ 63 → F2 = 4294967295) (e : F.toNat = min F1.toNat F2.toNat) : Fcut (M1 ||| M2) F (min F1.toNat F2.toNat) := by
  refine ⟨fun _ => e, fun q => ?_⟩
  have o1 := Nat.left_le_or (n := M1.toNat) (m := M2.toNat); have o2 := Nat.right_le_or (n := M1.toNat) (m := M2.toNat)
  rw [BitVec.toNat_or] at q
  rw [h1 (by omega), h2 (by omega)] at e
  exact BitVec.eq_of_toNat_eq (by rw [e]; rfl)

set_option maxHeartbeats 1600000 in
/-- **`fe_app_wide`.** -/
theorem app_wide_wp (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} {N f a Mf Ma Ff Fa : W} (h1 : 2 ^ 31 ≤ N.toNat) (h2 : N.toNat < 2 ^ 32) (h16 : N.toNat % 16 = 0) (hw : WmN s.mem) (hf : MW C s.mem f Mf Ff) (ha : MW C s.mem a Ma Fa) :
    wp (Nm.l_fe_app_wide C N f a) (fun _ s' => ∃ Fr, Fcut (Mf ||| Ma) Fr (min Ff.toNat Fa.toNat) ∧ MRes C N (Mf ||| Ma) Fr s s') X s := by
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
  refine wp_popS (wp_call ((nd_far_wp (s := s2.dec) (M := Mf) (F := Ff) (by show WmN s2.mem; rw [m2]; exact hw) (by show MW C s2.mem _ _ _; rw [m2]; exact hf)).imp ?_ fun _ _ _ x => wp_throw x))
  rintro _ s3 ⟨q3, m3, g3⟩
  have q3 := q3.symm; subst q3
  have m3 : s3.mem = s.mem := m3.trans m2
  have g3 : s3.ffi = s.ffi := g3.trans g2
  refine wp_popS (wp_call ((nd_far_wp (s := s3.dec) (M := Ma) (F := Fa) (by show WmN s3.mem; rw [m3]; exact hw) (by show MW C s3.mem _ _ _; rw [m3]; exact ha)).imp ?_ fun _ _ _ x => wp_throw x))
  rintro _ s4 ⟨q4, m4, g4⟩
  have q4 := q4.symm; subst q4
  have m4 : s4.mem = s.mem := m4.trans m3
  have g4 : s4.ffi = s.ffi := g4.trans g3
  refine wp_popS (wp_seqI (fun vs s5 => ∃ x Fr, vs = [x, Fr, Mf ||| Ma, Ma, Mf, wa, wf, N, f, a] ∧ Fr.toNat = min Ff.toNat Fa.toNat ∧ Still s s5) ?_ ?_)
  · refine wp_ite (fun g => wp_pure ⟨_, _, rfl, ?_, m4, g4⟩) fun g => wp_pure ⟨_, _, rfl, ?_, m4, g4⟩ <;> (rw [BitVec.lt_def] at g; omega)
  rintro vs s5 ⟨x, Fr, rfl, eF, m5, g5⟩
  nrm
  have cF := fcut_min hf.1 ha.1 eF
  refine wp_call ((nd_setmask_wp (s := s5.dec) hA hX ⟨cF.2, by have := hf.2.1; omega⟩ h1 h2 h16 (by show WmN s5.mem; rw [m5]; exact hw) (.inr ⟨Mf, Ff, by show MW C s5.mem _ _ _; rw [m5]; exact hf⟩) (.inr ⟨Ma, Fa, by show MW C s5.mem _ _ _; rw [m5]; exact ha⟩) (.inl rfl)).imp ?_ fun _ _ _ x => wp_throw x)
  intro _ s6 r
  refine wp_pure ?_
  show ∃ Fr, _ ∧ MRes C N _ Fr s s6
  have m4' : s5.dec.mem = s.mem := m5
  have g4' : s5.dec.ffi = s.ffi := g5
  exact ⟨Fr, cF, r.ffi.trans g4', r.mw, fun N' M' F' n1 n2 na n3 hh => r.old N' M' F' n1 n2 na n3 (by rw [m4']; exact hh), by have := r.fr; rw [m4'] at this; exact this, r.n⟩
end
end ConPanqueque.Lift.Nd
#print axioms ConPanqueque.Lift.Nd.mid_writes
#print axioms ConPanqueque.Lift.Nd.app_wide_wp
