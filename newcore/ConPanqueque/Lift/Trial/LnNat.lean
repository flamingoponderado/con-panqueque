import ConPanqueque.Lift.Trial.LnBv

/-!
# Trial: the line readers of the number literals

GENERATED steps (the forms of the templates).
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front
open ConLeche.Json

variable {σ : Type}

/-! ### A run of digits -/

theorem dvf_succ (F : Nat → Nat) : ∀ n d z, dvf F d (n + 1) z = 10 * dvf F d n z + F (d + n)
  | 0, _, _ => rfl
  | n + 1, d, z => by
    have h := dvf_succ F n (d + 1) (10 * z + F d)
    show dvf F (d + 1) (n + 1) (10 * z + F d) = _
    rw [h, show d + 1 + n = d + (n + 1) by omega]; rfl

theorem dvf_lt {F : Nat → Nat} {d : Nat} : ∀ n, (∀ k, k < n → F (d + k) ≤ 9) → dvf F d n 0 < 10 ^ n
  | 0, _ => Nat.one_pos
  | n + 1, h => by
    have h1 := dvf_lt n fun k hk => h k (by omega)
    have h2 := h n (Nat.lt_succ_self n)
    rw [dvf_succ, Nat.pow_succ]; omega

/-- **The loop over a run of digits.** -/
theorem run_wp {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} {p : W} {n z : Nat} (hr : RdOk C p n) (hz : Bt s.mem p z = 0) (hzn : z < n) {d : Nat} (hd : d ≤ z) {q : W} (hq : q = p + nw d) (u w : W) (R : List W) (j : Nat) (hj : j < R.length) {Q : SR → St σ → Prop}
    (hK : ∀ s' k, s'.mem = s.mem → s'.ffi = s.ffi → (∀ i, i < k → dg (Bt s.mem p) (d + i) ≤ 9) → d + k ≤ z → Q (.norm (u :: w :: R.set j (p + nw (d + k)))) s') :
    wp (PM.while (skC C j) (fun x => PM.pure (SR.norm (x.set (j + 2) (x.getD (j + 2) 0 + 1)))) (u :: w :: R.set j q)) Q X s := by
  subst hq
  have hB := Bt_lt s.mem p
  refine wp_while (fun vs s' => ∃ k, s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ vs = u :: w :: R.set j (p + nw (d + k)) ∧ ∀ i, i < k → dg (Bt s.mem p) (d + i) ≤ 9) ?_ ⟨0, rfl, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  rintro vs s1 ⟨k, m1, f1, rfl, hk⟩
  have hdz : d + k ≤ z := by
    refine Nat.not_lt.mp fun c => ?_
    have := hk (z - d) (by omega)
    rw [show d + (z - d) = z by omega] at this
    unfold dg at this; rw [hz] at this; exact absurd this (by decide)
  have e : (u :: w :: R.set j (p + nw (d + k))).getD (j + 2) 0 = p + nw (d + k) := getD_set hj _
  have hl : ld8 C s1.mem (p + nw (d + k)) = some (nw (Bt s.mem p (d + k))) := by rw [m1]; exact hr.b rfl (by omega)
  obtain ⟨g1, -, -⟩ := dg9' _ (hB (d + k))
  have hc : skC C j (u :: w :: R.set j (p + nw (d + k))) s1 = some (if nw (Bt s.mem p (d + k)) - 48 < 10 then 1 else 0) := by
    unfold skC; rw [e, hl]; rfl
  refine ⟨_, hc, fun _ => hK s1 k m1 f1 hk hdz, fun c => ?_⟩
  have c : nw (Bt s.mem p (d + k)) - 48 < 10 := Decidable.not_not.mp fun h => c (ite_eq_right h)
  refine wp_pure ⟨k + 1, m1, f1, ?_, fun i hi => ?_⟩
  · rw [e]
    show _ :: _ :: (R.set j _).set j _ = _
    rw [List.set_set, show p + nw (d + k) + 1 = p + nw (d + k + 1) from nw_add p _ 1]; rfl
  · by_cases h : i = k
    · subst h; exact g1.1 c
    · exact hk i (by omega)

theorem nw64 {k : Nat} (h : k < 2 ^ 64) : (nw k).toNat = k := by unfold nw; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

/-- One more digit. -/
theorem dig_step {v b : Nat} (hv : v < 1000000000) (hb : b < 256) (h : (b ^^^ 48) ≤ 9) : nw v <<< (3 : Nat) + nw v <<< (1 : Nat) + (nw b - 48) = nw (10 * v + (b ^^^ 48)) := by
  obtain ⟨g1, -, -⟩ := dg9' _ hb
  obtain ⟨-, g2⟩ := dg9 _ hb (g1.2 h)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, shl_nat, shl_nat, g2, nw64 (by omega), nw64 (by omega)]; omega

theorem nw_sub {p : W} {d k : Nat} : p + nw (d + k) - (p + nw d) = nw k := by
  rw [← nw_add, BitVec.add_comm, BitVec.add_sub_cancel]

theorem fe_nat_wp {C : Ctx} (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) {X : MlS → W → St σ → Prop} (hP : ∀ s, X (nm [69, 114, 114]) 15 s) {p : W} {n : Nat} (hr : RdOk C p n) (hn : 512 ≤ n) {z : Nat} (hzn : z + 64 ≤ n) {Q : W → St σ → Prop} {s : St σ} (hz : Bt s.mem p z = 0) {d0 i : Nat} {Yi : List UInt8} (Ii : IntText Yi i) (_vi : i < 1000000000) (hd0 : d0 ≤ 20) (T0 : At (Bt s.mem p) ([123, 34, 105, 101, 34, 58] ++ Yi) d0) (_hie : s.mem 68719483136 = nw i)
    (hsmall : ∀ s' : St σ, s'.mem = s.mem → s'.ffi = s.ffi → ∀ (l : List UInt8) (v : Nat), LnAt s.mem p l (.expr i (.natVal v)) → v < 1000000000 → wp (Nm.l_fe_misc C (p + nw (l.length + 1)) (nw i) 8 (nw v) 0 0) Q X s')
    (hbig : ∀ s' : St σ, s'.mem = s.mem → s'.ffi = s.ffi → ∀ (l : List UInt8) (d k : Nat), LnAt s.mem p l (.expr i (.natVal (dvf (dg (Bt s.mem p)) d k 0))) → 10 ≤ k → d + k ≤ z → (∀ i, i < k → dg (Bt s.mem p) (d + i) ≤ 9) →
      wp (Nm.l_bg_parse C (p + nw d) (nw k)) (fun w s2 => (w < 4294967296 → wp (Nm.l_fe_misc C (p + nw (l.length + 1)) (nw i) 8 w 0 0) Q X s2.dec) ∧ (¬ w < 4294967296 → wp (Nm.l_fe_misc C (p + nw (l.length + 1)) (nw i) 9 (w &&& 4294967295) 0 0) Q X s2.dec)) X s') :
    wp (Nm.l_fe_nat C p (p + nw d0) (nw i)) Q X s := by
  have hB := Bt_lt s.mem p
  have hq0 : p + nw d0 = p + nw d0 := rfl
  dsimp only [Nm.l_fe_nat, Nm.s_fe_nat]
  lds hq0
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c1 => ?_
  have T1 : At (Bt s.mem p) _ (d0 + 8) := T0.lit (lit8 hB (hr.win (m := s.mem) (d := d0) hq0 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c1)) [44, 34, 110, 97, 116, 86, 97, 108] (by decide) (by omega)
  lds hq0
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c2 => ?_
  have T2 : At (Bt s.mem p) _ (d0 + 11) := T1.lit (litk hB (hr.win (m := s.mem) (d := d0) hq0 8 16 rfl rfl (by omega)) 3 (by decide) (by decide) (Decidable.not_not.mp c2)) [34, 58, 34] (by decide) (by omega)
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq3 := adq hq0 11 11 rfl
  opn
  have bz := T2.le_z hz
  refine run_wp hr hz (by omega) bz hq3 _ p [0, nw i] 0 (Nat.zero_lt_succ _) fun s1 k m1 f1 hk bk => ?_
  obtain ⟨_, clk, _⟩ := s1
  dsimp only at m1 f1
  subst m1 f1
  show wp _ _ _ _
  nrm
  rw [hq3, nw_sub]
  have hk2 : k < 2 ^ 64 := by have := hr.lt; omega
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c0 => ?_
  have k0 : k ≠ 0 := fun h => c0 (by rw [h]; rfl)
  have hq0 : p + nw (d0 + 11 + k) = p + nw (d0 + 11 + k) := rfl
  have dl0 := dl_dig hB k (d0 + 11) hk
  have T9 := T2.bytes (dl_ats hB k (d0 + 11)) (fun c hc => dig_ok (dl0 c hc)) rfl (dl_len _ _ _)
  refine wp_ev (hr.b hq0 (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c51 => ?_)
  have t51 := lit1 (c := 34) 34 rfl (Decidable.not_not.mp c51)
  have T51 : At (Bt s.mem p) _ (d0 + 11 + k + 1) := T9.bytes t51 (by decide) (by omega) rfl
  refine wp_ev (hr.b (adq hq0 1 1 rfl) (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c52 => ?_)
  have t52 := lit1 (c := 125) 125 rfl (Decidable.not_not.mp c52)
  have T52 : At (Bt s.mem p) _ (d0 + 11 + k + 1 + 1) := T51.bytes t52 (by decide) (by omega) rfl
  refine wp_ev (hr.b (adq hq0 2 2 rfl) (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c53 => ?_)
  have t53 := lit1 (c := 10) 10 rfl (Decidable.not_not.mp c53)
  have hq54 := adq hq0 3 3 rfl
  have hv := dl_val hB k (d0 + 11) 0 hk
  have ln : LnAt s.mem p _ _ := T52.line t53 (by omega) (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using rec_nat (D := dl (Bt s.mem p) (d0 + 11) k) (fun h => k0 (by rw [← dl_len (Bt s.mem p) k (d0 + 11), h]; rfl)) dl0 Ii)
  rw [show digitsValue (dl (Bt s.mem p) (d0 + 11) k) = dvf (dg (Bt s.mem p)) (d0 + 11) k 0 from hv] at ln
  opn
  refine wp_ite (fun c1 => ?_) fun c1 => ?_
  · have k9 : k ≤ 9 := by rw [BitVec.lt_def, nw64 hk2, show (10 : W).toNat = 10 from rfl] at c1; omega
    opn
    have rl := hr.lt
    refine wp_while (fun vs s' => ∃ j, j ≤ k ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ vs = [nw (dvf (dg (Bt s.mem p)) (d0 + 11) j 0), nw k, p + nw (d0 + 11 + j), p, p + nw (d0 + 11 + k) + 3, nw i]) ?_ ⟨0, Nat.zero_le _, rfl, rfl, rfl⟩
    rintro _ s1 ⟨j, hj, m1, f1, rfl⟩
    obtain ⟨_, clk1, _⟩ := s1
    dsimp only at m1 f1
    subst m1 f1
    have cc : (p + nw (d0 + 11 + j) < p + nw (d0 + 11 + k) + 3 - 3) ↔ j < k := by
      rw [BitVec.add_sub_cancel, BitVec.lt_def, off_nat (k := d0 + 11 + j) (by omega), off_nat (k := d0 + 11 + k) (by omega)]; omega
    refine ⟨if j < k then 1 else 0, by nrm; simp only [cc], fun c => ?_, fun c => ?_⟩
    · have jk : j = k := by
        by_cases h : j < k
        · rw [ite_eq_left h] at c; exact absurd c (by decide)
        · omega
      subst jk
      show wp _ _ _ _
      nrm
      have h9 := dvf_lt j hk
      have p9 : 10 ^ j ≤ 10 ^ 9 := Nat.pow_le_pow_right (by decide) k9
      have h := hsmall (St.dec ⟨s.mem, clk1, s.ffi⟩) rfl rfl _ _ ln (Nat.lt_of_lt_of_le h9 p9)
      rw [T52.len] at h
      rw [Fd_misc hctx, show p + nw (d0 + 11 + j) + 3 = p + nw (d0 + 11 + j + 1 + 1 + 1) from nw_add p _ 3]
      exact wp_call (h.imp (fun _ _ h => wp_pure h) fun _ _ _ x => wp_throw x)
    · have jk : j < k := Decidable.not_not.mp fun h => c (ite_eq_right h)
      show wp _ _ _ _
      nrm
      refine wp_ev (hr.b (m := s.mem) rfl (by omega)) (wp_pure ⟨j + 1, jk, rfl, rfl, ?_⟩)
      have h8 := dvf_lt j fun i hi => hk i (by omega)
      have p8 : 10 ^ j ≤ 10 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
      rw [dig_step (by omega) (hB _) (hk j jk), show p + nw (d0 + 11 + j) + 1 = p + nw (d0 + 11 + (j + 1)) from nw_add p _ 1, dvf_succ]; rfl
  · refine wp_pure ?_
    show wp _ _ _ _
    nrm
    have k10 : 10 ≤ k := by rw [BitVec.lt_def, nw64 hk2, show (10 : W).toNat = 10 from rfl] at c1; omega
    have h := hbig (St.dec ⟨s.mem, clk, s.ffi⟩) rfl rfl _ _ _ ln k10 (by omega) hk
    rw [T52.len] at h
    refine wp_call (h.imp (fun w s2 ⟨h1, h2⟩ => ?_) fun _ _ _ x => wp_throw x)
    rw [Fd_misc hctx, Fd_misc hctx, show p + nw (d0 + 11 + k) + 3 = p + nw (d0 + 11 + k + 1 + 1 + 1) from nw_add p _ 3]
    refine wp_ite (fun c => ?_) fun c => ?_
    · exact wp_popS (wp_call ((h1 c).imp (fun _ _ h => wp_pure h) fun _ _ _ x => wp_throw x))
    · exact wp_popS (wp_call ((h2 c).imp (fun _ _ h => wp_pure h) fun _ _ _ x => wp_throw x))

end ConPanqueque.Lift.Txt
#print axioms ConPanqueque.Lift.Txt.run_wp
#print axioms ConPanqueque.Lift.Txt.fe_nat_wp
