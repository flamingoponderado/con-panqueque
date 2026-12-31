import ConPanqueque.Lift.Trial.RcP2

/-!
# Trial: the end of a record's line

`rk_add` looks for the end of the line eight bytes at a time.  **`zb8`**: the test for a zero byte.  **`lnend_wp`**: a newline is found, before the end of the text (which one does not matter: the reader must stop there).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt

variable {σ : Type}

theorem msk80 : ∀ i, i < 64 → (9259542123273814144 : W).getLsbD i = decide (i % 8 = 7) := by decide +kernel

/-- **A zero byte**: if the test is not zero there is one. -/
theorem zb8 {z : W} (h : (z - 72340172838076673 &&& (z ^^^ 18446744073709551615) &&& 9259542123273814144) ≠ 0) : ∃ j, j < 8 ∧ z.toNat / 256 ^ j % 256 = 0 := by
  refine Classical.byContradiction fun c => h ?_
  have nz : ∀ j, j < 8 → z.toNat / 256 ^ j % 256 ≠ 0 := fun j hj e => c ⟨j, hj, e⟩
  have hz := z.isLt
  obtain ⟨n, hn⟩ : ∃ n, n = z.toNat := ⟨_, rfl⟩
  rw [← hn] at nz hz
  have b0 := nz 0 (by decide); have b1 := nz 1 (by decide); have b2 := nz 2 (by decide); have b3 := nz 3 (by decide)
  have b4 := nz 4 (by decide); have b5 := nz 5 (by decide); have b6 := nz 6 (by decide); have b7 := nz 7 (by decide)
  simp only [Nat.reducePow, Nat.div_one] at b0 b1 b2 b3 b4 b5 b6 b7
  have sub : (z - 72340172838076673).toNat = n - 72340172838076673 := by
    rw [BitVec.toNat_sub, ← hn, show (72340172838076673 : W).toNat = 72340172838076673 from rfl]; omega
  have key : ∀ i, i < 64 → i % 8 = 7 → (n - 72340172838076673).testBit i = true → n.testBit i = true := by
    intro i hi h7
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff, decide_eq_true_iff]
    have : i = 7 ∨ i = 15 ∨ i = 23 ∨ i = 31 ∨ i = 39 ∨ i = 47 ∨ i = 55 ∨ i = 63 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow] <;> omega
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and, msk80 i hi, show (0 : W).getLsbD i = false from BitVec.getLsbD_zero]
  by_cases h7 : i % 8 = 7
  · rw [decide_eq_true h7, Bool.and_true, BitVec.getLsbD_xor, ← BitVec.testBit_toNat, ← BitVec.testBit_toNat, sub, ← hn]
    have ones : (18446744073709551615 : W).getLsbD i = true := by
      rw [show (18446744073709551615 : W) = BitVec.allOnes 64 from rfl, BitVec.getLsbD_allOnes]; exact decide_eq_true hi
    rw [ones]
    cases e : (n - 72340172838076673).testBit i with
    | false => rfl
    | true => rw [key i hi h7 e]; rfl
  · rw [decide_eq_false h7, Bool.and_false]

theorem nat_xz {a b : Nat} (h : a ^^^ b = 0) : a = b := by
  have : (a ^^^ b) ^^^ b = 0 ^^^ b := by rw [h]
  rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at this

/-- What the test finds: a newline, not before the start. -/
theorem nl8 {y : W} {r : Nat} (hr : r < 8) (h : ((y ^^^ 723401728380766730 ||| nw (2 ^ (8 * r) - 1)) - 72340172838076673 &&& ((y ^^^ 723401728380766730 ||| nw (2 ^ (8 * r) - 1)) ^^^ 18446744073709551615) &&& 9259542123273814144) ≠ 0) :
    ∃ j, r ≤ j ∧ j < 8 ∧ y.toNat / 256 ^ j % 256 = 10 := by
  obtain ⟨j, hj, e⟩ := zb8 h
  have p2 : (256 : Nat) ^ j = 2 ^ (8 * j) := by rw [Nat.pow_mul]
  have bl : 2 ^ (8 * r) - 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (by omega))
  rw [BitVec.toNat_or, BitVec.toNat_xor, nw64 bl, p2, show (256 : Nat) = 2 ^ 8 from rfl, Nat.or_div_two_pow, Nat.or_mod_two_pow, Nat.or_eq_zero_iff, Nat.xor_div_two_pow, Nat.xor_mod_two_pow] at e
  obtain ⟨e1, e2⟩ := e
  have e1 := nat_xz e1
  refine ⟨j, Nat.not_lt.mp fun c => ?_, hj, ?_⟩
  · have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    have : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
    rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | (revert e2; decide)
  · rw [p2, show (256 : Nat) = 2 ^ 8 from rfl, e1]
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The search, as it stands in `rk_add`. -/
noncomputable def scanP (C : Ctx) (a b v : W) : PM σ SR :=
  PM.popS (fun vs => vs.tail.tail)
    ((PM.while (fun _x1 _x2 => some 1)
        (fun x =>
          PM.ev (fun s => ld64 C s.mem (x.getD 2 0)) fun y =>
            PM.popS List.tail
              ((if (y ^^^ 723401728380766730 ||| x.getD 0 0) - 72340172838076673 &&& ((y ^^^ 723401728380766730 ||| x.getD 0 0) ^^^ 18446744073709551615) &&& 9259542123273814144 ≠ 0 then
                  PM.pure (SR.brk ((y ^^^ 723401728380766730 ||| x.getD 0 0) :: x.set 0 0))
                else PM.pure (SR.norm ((y ^^^ 723401728380766730 ||| x.getD 0 0) :: x.set 0 0))).seqS
                fun x =>
                if x.getD 2 0 ≤ (x.set 3 (x.getD 3 0 + 8)).getD 3 0 then
                  (Nm.l_fe_bad C (x.getD 4 0)).call (fun w => PM.pure (SR.retv w)) PM.throw
                else PM.pure (SR.norm (x.set 3 (x.getD 3 0 + 8)))))
        [1 <<< ((a &&& 7) <<< (3 : Nat)).toNat - 1, v, a &&& 18446744073709551608, a, b]).seqS
      fun x =>
      (if x.getD 2 0 < x.getD 3 0 then PM.pure (SR.norm (x.set 2 (x.getD 3 0))) else PM.pure (SR.norm x)).seqS
        fun x =>
        (PM.while (fun x1 x2 => (ld8 C x2.mem (x1.getD 2 0)).bind fun x => some (if x ≠ 10 then 1 else 0))
            (fun x => PM.pure (SR.norm (x.set 2 (x.getD 2 0 + 1)))) x).seqS
          fun x =>
          if x.getD 1 0 ≤ x.getD 2 0 then (Nm.l_fe_bad C (x.getD 3 0)).call (fun w => PM.pure (SR.retv w)) PM.throw
          else PM.pure (SR.norm x))

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {p kd : W} {s : St σ} {Q : SR → St σ → Prop} {n : Nat}

/-- **The line's end**: some newline of the text. -/
theorem lnend_wp (hA : DomAll C) (hP : ∀ s, X (nm [69, 114, 114]) 15 s) (h1 : 69793218560 ≤ p.toNat) (h2 : p.toNat + n + 1024 ≤ 86973087744) (hn : n ≠ 0)
    (hK : ∀ s' k, s'.mem = s.mem → s'.ffi = s.ffi → k < n → Q (.norm [p + nw k, p, kd]) s') : wp (scanP C p kd (p + nw n)) Q X s := by
  have e0 := off_nat (p := p) (k := n) (by omega)
  have a0 := align8_toNat p
  have al : p &&& 18446744073709551608 = align8 p := al_eq p
  have hr : p.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
  have b0 : (1 <<< ((p &&& 7) <<< (3 : Nat)).toNat - 1 : W) = nw (2 ^ (8 * (p.toNat % 8)) - 1) := by
    rw [sh_nat]
    have : p.toNat % 8 = 0 ∨ p.toNat % 8 = 1 ∨ p.toNat % 8 = 2 ∨ p.toNat % 8 = 3 ∨ p.toNat % 8 = 4 ∨ p.toNat % 8 = 5 ∨ p.toNat % 8 = 6 ∨ p.toNat % 8 = 7 := by omega
    rcases this with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  unfold scanP
  have go : ∀ i, (align8 p).toNat + 8 * i < p.toNat + n → (align8 p + nw (8 * i)).toNat = (align8 p).toNat + 8 * i := fun i hi => off_nat (by omega)
  refine wp_popS (wp_seqI (fun vs s1 => ∃ i j, vs = [0, p + nw n, align8 p + nw (8 * i), p, kd] ∧ j < 8 ∧ p.toNat ≤ (align8 p).toNat + 8 * i + j ∧ (align8 p).toNat + 8 * i < p.toNat + n ∧ Bt s.mem p ((align8 p).toNat + 8 * i + j - p.toNat) = 10 ∧ s1.mem = s.mem ∧ s1.ffi = s.ffi) ?_ ?_)
  · rw [b0, al]
    refine wp_while (fun vs s1 => ∃ i r, vs = [nw (2 ^ (8 * r) - 1), p + nw n, align8 p + nw (8 * i), p, kd] ∧ r < 8 ∧ (i = 0 → r = p.toNat % 8) ∧ (align8 p).toNat + 8 * i < p.toNat + n ∧ s1.mem = s.mem ∧ s1.ffi = s.ffi) ?_
      ⟨0, _, by rw [show (align8 p + nw (8 * 0) : W) = align8 p from BitVec.add_zero _], hr, fun _ => rfl, by omega, rfl, rfl⟩
    rintro _ s1 ⟨i, r, rfl, r8, r0, hi, hm, hf⟩
    refine ⟨1, rfl, fun c => absurd c (by decide), fun _ => ?_⟩
    have g := go i hi
    nrm
    refine wp_ev (a := s.mem (align8 p + nw (8 * i))) ?_ ?_
    · show ld64 C s1.mem _ = _
      rw [ld64, ite_eq_left (hA _ (by rw [g]; omega) (by rw [g]; omega) (by rw [g]; omega)), hm]
    refine wp_popS (wp_seqS (wp_ite (fun c => wp_pure ?_) fun _ => wp_pure ?_))
    · obtain ⟨j, j1, j2, j3⟩ := nl8 r8 c
      refine ⟨i, j, rfl, j2, ?_, hi, ?_, hm, hf⟩
      · by_cases c0 : i = 0
        · have := r0 c0; omega
        · omega
      · have pk : p.toNat ≤ (align8 p).toNat + 8 * i + j := by
          by_cases c0 : i = 0
          · have := r0 c0; omega
          · omega
        have e1 := off_nat (p := p) (k := (align8 p).toNat + 8 * i + j - p.toNat) (by omega)
        have e2 := align8_toNat (p + nw ((align8 p).toNat + 8 * i + j - p.toNat))
        have e3 : align8 (p + nw ((align8 p).toNat + 8 * i + j - p.toNat)) = align8 p + nw (8 * i) := BitVec.eq_of_toNat_eq (by rw [g, e2, e1]; omega)
        have e4 : (p + nw ((align8 p).toNat + 8 * i + j - p.toNat)).toNat % 8 = j := by rw [e1]; omega
        unfold Bt byt; rw [e3, e4]; exact j3
    · show wp _ _ _ _
      nrm
      refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c => wp_pure ⟨i + 1, 0, ?_, by decide, fun c => absurd c (Nat.succ_ne_zero _), ?_, hm, hf⟩
      · rw [show nw (2 ^ (8 * 0) - 1) = 0 from rfl, show align8 p + nw (8 * i) + 8 = align8 p + nw (8 * (i + 1)) from nw_add _ _ 8]; rfl
      · have g' : (align8 p + nw (8 * i) + 8).toNat = (align8 p).toNat + 8 * i + 8 := by rw [BitVec.toNat_add, g, show (8 : W).toNat = 8 from rfl]; omega
        rw [BitVec.le_def, g', e0] at c; omega
  · rintro _ s1 ⟨i, j, rfl, j8, pj, hi, hj, hm, hf⟩
    have g := go i hi
    refine wp_seqM (fun vs s2 => ∃ k, vs = [0, p + nw n, p + nw k, p, kd] ∧ k ≤ (align8 p).toNat + 8 * i + j - p.toNat ∧ s2.mem = s.mem ∧ s2.ffi = s.ffi) (wp_ite (fun c => wp_pure ?_) fun c => wp_pure ?_) ?_
    · exact ⟨0, by rw [show (p + nw 0 : W) = p from BitVec.add_zero _]; rfl, Nat.zero_le _, hm, hf⟩
    · have c : ¬ (align8 p + nw (8 * i) : W) < p := c
      rw [BitVec.lt_def, g] at c
      refine ⟨(align8 p).toNat + 8 * i - p.toNat, ?_, by omega, hm, hf⟩
      rw [show p + nw ((align8 p).toNat + 8 * i - p.toNat) = align8 p + nw (8 * i) from BitVec.eq_of_toNat_eq (by rw [g, off_nat (by omega)]; omega)]
    · rintro _ s2 ⟨k, rfl, hk, hm2, hf2⟩
      refine wp_seqM (fun vs s2 => ∃ k, vs = [0, p + nw n, p + nw k, p, kd] ∧ k ≤ (align8 p).toNat + 8 * i + j - p.toNat ∧ s2.mem = s.mem ∧ s2.ffi = s.ffi) ?_ ?_
      · refine wp_while (fun vs s2 => ∃ k, vs = [0, p + nw n, p + nw k, p, kd] ∧ k ≤ (align8 p).toNat + 8 * i + j - p.toNat ∧ s2.mem = s.mem ∧ s2.ffi = s.ffi) ?_ ⟨k, rfl, hk, hm2, hf2⟩
        rintro _ s3 ⟨k, rfl, hk, hm, hf⟩
        have e1 := off_nat (p := p) (k := k) (by omega)
        have rd : ld8 C s3.mem (p + nw k) = some (nw (Bt s.mem p k)) := by
          rw [ld8_bt s3.mem (hA _ (by rw [align8_toNat]; omega) (by rw [align8_toNat]; omega) (by rw [align8_toNat]; omega)), hm]
        refine ⟨if nw (Bt s.mem p k) ≠ 10 then 1 else 0, ?_, fun _ => ⟨k, rfl, hk, hm, hf⟩, fun c => wp_pure ⟨k + 1, ?_, ?_, hm, hf⟩⟩
        · show (ld8 C s3.mem (p + nw k)).bind _ = _
          rw [rd]; rfl
        · show [0, p + nw n, p + nw k + 1, p, kd] = _
          rw [show p + nw k + 1 = p + nw (k + 1) from nw_add _ _ 1]
        · refine Nat.lt_of_le_of_ne hk fun e => c ?_
          rw [e, hj]; rfl
      · rintro _ s3 ⟨k, rfl, hk, hm, hf⟩
        nrm
        refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c => wp_pure (hK _ k hm hf ?_)
        rw [BitVec.le_def, e0, off_nat (by omega)] at c; omega
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.nl8
#print axioms ConPanqueque.Lift.Front.lnend_wp
