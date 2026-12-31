import ConPanqueque.Lift.Trial.RkScan

/-!
# Trial: the saved copy of a line

**`copy_wp`**: the bytes of the line are copied to the pool, whatever the alignment, and a zero follows.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt

variable {σ : Type}

theorem W8_byte {B : Nat → Nat} (hB : ∀ k, B k < 256) (d : Nat) {j : Nat} (hj : j < 8) : W8 B d / 256 ^ j % 256 = B (d + j) := by
  have h0 := hB d; have h1 := hB (d + 1); have h2 := hB (d + 2); have h3 := hB (d + 3)
  have h4 := hB (d + 4); have h5 := hB (d + 5); have h6 := hB (d + 6); have h7 := hB (d + 7)
  unfold W8
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow, Nat.add_zero] <;> omega

/-- The bytes of a word that was written whole. -/
theorem Bt_word {m : W → W} {a : W} {B : Nat → Nat} (hB : ∀ k, B k < 256) (a8 : a.toNat % 8 = 0) {k : Nat} (hk : a.toNat + k < 2 ^ 64) (h : (m (a + nw (8 * (k / 8)))).toNat = W8 B (8 * (k / 8))) : Bt m a k = B k := by
  have e := off_nat (p := a) (k := k) hk
  have e1 := off_nat (p := a) (k := 8 * (k / 8)) (by omega)
  have e2 := align8_toNat (a + nw k)
  have e3 : align8 (a + nw k) = a + nw (8 * (k / 8)) := BitVec.eq_of_toNat_eq (by rw [e1, e2, e]; omega)
  have e4 : (a + nw k).toNat % 8 = k % 8 := by rw [e]; omega
  unfold Bt byt
  rw [e3, e4, h, W8_byte hB _ (Nat.mod_lt _ (by decide))]
  congr 1; omega

/-- A byte store, seen from another byte. -/
theorem Bt_st8 {C : Ctx} (hA : DomAll C) {m m' : W → W} {a b : W} (h1 : 2 ^ 30 + 8 ≤ b.toNat) (h2 : b.toNat < 335007449088) (h : ∀ b, b ≠ a → ld8 C m' b = ld8 C m b) {k : Nat} (hb : b.toNat + k < 335007449088) (hne : b.toNat + k ≠ a.toNat) : Bt m' b k = Bt m b k := by
  have e := off_nat (p := b) (k := k) (by omega)
  have e2 := align8_toNat (b + nw k)
  have hd : C.dom (align8 (b + nw k)) = true := hA _ (by omega) (by omega) (by omega)
  have q := h (b + nw k) (fun c => hne (by rw [← c, e]))
  rw [ld8_bt m' hd, ld8_bt m hd] at q
  have l1 := Bt_lt m' b k; have l2 := Bt_lt m b k
  exact nw_inj' (by omega) (by omega) (Option.some.inj q)

/-- The copy, as it stands in `rk_add`. -/
noncomputable def copyP (C : Ctx) (p len lf x0 : W) (T : List W) (k : List W → PM σ SR) : PM σ SR :=
  PM.popS (fun vs => vs.tail.tail)
    ((PM.popS (fun vs => vs.tail.tail.tail.tail.tail.tail)
        (PM.while (fun x1 _x2 => some (if x1.getD 4 0 < x1.getD 3 0 then 1 else 0))
          (fun x =>
            PM.ev (fun x_1 => ld64 C x_1.mem ((x.set 5 (x.getD 5 0 + 8)).getD 5 0)) fun v =>
              if BitVec.toNat (x.getD 1 0) < 64 then
                if BitVec.toNat (x.getD 0 0) < 64 then
                  PM.upd (fun x_1 => st64 C x_1 (x.getD 4 0) (x.getD 2 0 >>> BitVec.toNat (x.getD 1 0) ||| v <<< (1 : Nat) <<< BitVec.toNat (x.getD 0 0)))
                    (PM.pure (SR.norm (((x.set 5 (x.getD 5 0 + 8)).set 2 v).set 4 (x.getD 4 0 + 8))))
                else PM.fault
              else PM.fault)
          ((63 ^^^ (p &&& 7) <<< (3 : Nat)) :: (p &&& 7) <<< (3 : Nat) :: x0 :: (lf + len) :: lf :: (p &&& 18446744073709551608) :: len :: lf :: T))).seqS
      fun x =>
      PM.upd (fun x_1 => st8 C x_1 (x.getD 1 0 + x.getD 0 0) 0)
        ((PM.popS List.tail
          ((PM.while (fun x1 _x2 => some (x1.getD 0 0 &&& 7)) (fun x => PM.upd (fun x_1 => st8 C x_1 (x.getD 0 0) 0) (PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1)))))
              ((x.getD 1 0 + x.getD 0 0 + 1) :: x)).seqS
            fun x =>
            PM.upd (fun x_1 => st64 C x_1 (x.getD 0 0) 0)
              (PM.upd (fun x_1 => st64 C x_1 (x.getD 0 0 + 8) 0) (PM.upd (fun x_1 => st64 C x_1 68719478408 (x.getD 0 0 + 16)) (PM.pure (SR.norm x)))))).seqS k))

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {p : W} {s : St σ} {Q : SR → St σ → Prop} {n len lf : Nat} {T : List W} {k : List W → PM σ SR}

/-- **The copy**, and what comes after it (`k`). -/
theorem copy_wp (hA : DomAll C) (hr : RdOk C p n) (hp : p.toNat + n ≤ 86973087744) (p9 : 69793218560 ≤ p.toNat) (hl : len + 16 < n) (l8 : lf % 8 = 0) (l1 : 314606354432 ≤ lf) (l2 : lf + len + 32 < 317827579904)
    (hK : ∀ s' lf', s'.ffi = s.ffi → (∀ q : W, ¬ (lf ≤ q.toNat ∧ q.toNat < lf + len + 32) → q ≠ 68719478408 → s'.mem q = s.mem q) → (∀ k, k < len → Bt s'.mem (nw lf) k = Bt s.mem p k) → Bt s'.mem (nw lf) len = 0 →
      s'.mem 68719478408 = nw lf' → lf' % 8 = 0 → lf + len + 9 ≤ lf' → lf' ≤ lf + len + 32 → wp (k (nw len :: nw lf :: T)) (popQ (fun vs => vs.tail.tail) Q) X s') : wp (copyP C p (nw len) (nw lf) (s.mem (align8 p)) T k) Q X s := by
  have aB := Bt_lt s.mem p
  have nlf : (nw lf).toNat = lf := nw64 (by omega)
  have p0 : p = p + nw 0 := (BitVec.add_zero p).symm
  have hlt := hr.lt
  have at_ : ∀ i, i < 2 ^ 34 → (nw lf + nw i).toNat = lf + i := fun i hi => by rw [off_nat (by omega), nlf]
  have eend : (nw lf + nw len).toNat = lf + len := at_ _ (by omega)
  unfold copyP
  refine wp_popS (wp_seqM (fun vs s1 => vs = nw len :: nw lf :: T ∧ s1.ffi = s.ffi ∧ (∀ k, k < len → Bt s1.mem (nw lf) k = Bt s.mem p k) ∧ ∀ q : W, ¬ (lf ≤ q.toNat ∧ q.toNat < lf + len + 7) → s1.mem q = s.mem q) (wp_popS ?_) ?_)
  · rw [al_eq p]
    refine wp_while (fun vs s1 => ∃ i, vs = (63 ^^^ (p &&& 7) <<< (3 : Nat)) :: (p &&& 7) <<< (3 : Nat) :: s.mem (align8 p + nw (8 * i)) :: (nw lf + nw len) :: (nw lf + nw (8 * i)) :: (align8 p + nw (8 * i)) :: nw len :: nw lf :: T ∧ 8 * i < len + 8 ∧ s1.ffi = s.ffi ∧
        (∀ i', i' < i → (s1.mem (nw lf + nw (8 * i'))).toNat = W8 (Bt s.mem p) (8 * i')) ∧ ∀ q : W, ¬ (lf ≤ q.toNat ∧ q.toNat < lf + 8 * i) → s1.mem q = s.mem q) ?_
      ⟨0, by rw [show (align8 p + nw (8 * 0) : W) = align8 p from BitVec.add_zero _, show (nw lf + nw (8 * 0) : W) = nw lf from BitVec.add_zero _], by omega, rfl, fun _ c => absurd c (Nat.not_lt_zero _), fun _ _ => rfl⟩
    rintro _ s1 ⟨i, rfl, hi, hf, h1, h2⟩
    have ei := at_ (8 * i) (by omega)
    refine ⟨_, rfl, fun c => ?_, fun c => ?_⟩
    · have ge : len ≤ 8 * i := by
        refine Nat.not_lt.mp fun c' => ?_
        have : (nw lf + nw (8 * i) : W) < nw lf + nw len := by rw [BitVec.lt_def, ei, eend]; omega
        simp only [List.getD_cons_succ, List.getD_cons_zero, this, ite_true] at c
        exact absurd c (by decide)
      exact ⟨rfl, hf, fun k hk => Bt_word aB (by rw [nlf]; exact l8) (by omega) (h1 _ (by omega)), fun q hq => h2 q (by omega)⟩
    · have lt : 8 * i < len := by
        refine Nat.not_le.mp fun c' => c ?_
        have : ¬ (nw lf + nw (8 * i) : W) < nw lf + nw len := by rw [BitVec.lt_def, ei, eend]; omega
        simp only [List.getD_cons_succ, List.getD_cons_zero, this, ite_false]
      nrm
      have a0 := align8_toNat p
      have pl := hr.dom 0 (by omega)
      have e8 : align8 p + nw (8 * i) + 8 = align8 p + nw (8 * (i + 1)) := nw_add _ _ 8
      have g : (align8 p + nw (8 * (i + 1))).toNat = (align8 p).toNat + 8 * (i + 1) := off_nat (by omega)
      rw [e8]
      refine wp_ev (a := s.mem (align8 p + nw (8 * (i + 1)))) ?_ ?_
      · show ld64 C s1.mem _ = _
        rw [ld64, ite_eq_left (hA _ (by rw [g]; omega) (by rw [g]; omega) (by rw [g]; omega)), h2 _ (by rw [g]; omega)]
      refine wp_ite (fun _ => wp_ite (fun _ => ?_) fun c => absurd (sg2 p) c) fun c => absurd (sg1 p) c
      refine wp_st64 (hA _ (by rw [ei]; omega) (by rw [ei]; omega) (by rw [ei]; omega)) (wp_pure ⟨i + 1, ?_, by omega, hf, fun i' hi' => ?_, fun q hq => ?_⟩)
      · show _ :: _ :: _ :: _ :: (nw lf + nw (8 * i) + 8) :: _ = _
        rw [show nw lf + nw (8 * i) + 8 = nw lf + nw (8 * (i + 1)) from nw_add _ _ 8]
      · by_cases c1 : i' = i
        · subst c1
          show (upd1 s1.mem _ _ _).toNat = _
          rw [upd1_self]
          have w := hr.win (m := s.mem) p0 (8 * i') (8 * (i' + 1)) (by omega) (by omega) (by omega)
          rw [Nat.zero_add] at w
          unfold wd at w
          rw [show (p + nw 0 : W) = p from BitVec.add_zero _] at w
          exact w
        · show (upd1 s1.mem _ _ _).toNat = _
          have := at_ (8 * i') (by omega)
          rw [upd1_ne _ _ (ne_of_toNat (by omega))]; exact h1 i' (by omega)
      · exact (upd1_ne _ _ fun c => hq (by rw [c, ei]; omega)).trans (h2 q (by omega))
  · rintro _ s1 ⟨rfl, hf, h1, h2⟩
    nrm
    have hd : C.dom (align8 (nw lf + nw len)) = true := by have := align8_toNat (nw lf + nw len); exact hA _ (by omega) (by omega) (by omega)
    obtain ⟨m1, a1, a2, a3, a4, -⟩ := st8_frame (C := C) (m := s1.mem) (a := nw lf + nw len) 0 hd
    refine wp_upd a1 (wp_seqS (wp_popS ?_))
    have z0 : Bt m1 (nw lf) len = 0 := by
      rw [ld8_bt m1 hd] at a2
      have := Bt_lt m1 (nw lf) len
      exact nw_inj' (by omega) (by decide) (Option.some.inj a2)
    have b1 : ∀ k, k < len → Bt m1 (nw lf) k = Bt s.mem p k := fun k hk => (Bt_st8 hA (by omega) (by omega) a4 (by omega) (by omega)).trans (h1 k hk)
    have o1 : ∀ q : W, ¬ (lf ≤ q.toNat ∧ q.toNat < lf + len + 32) → m1 q = s.mem q := fun q hq => (a3 q fun c => hq (by have := align8_toNat (nw lf + nw len); rw [c]; omega)).trans (h2 q (by omega))
    rw [show (nw lf + nw len + 1 : W) = nw lf + nw (len + 1) from nw_add _ _ 1]
    refine wp_seqM (fun vs s2 => ∃ d, vs = (nw lf + nw d) :: nw len :: nw lf :: T ∧ len + 1 ≤ d ∧ d < len + 9 ∧ d % 8 = 0 ∧ s2.ffi = s.ffi ∧ (∀ k, k < len → Bt s2.mem (nw lf) k = Bt s.mem p k) ∧ Bt s2.mem (nw lf) len = 0 ∧ ∀ q : W, ¬ (lf ≤ q.toNat ∧ q.toNat < lf + len + 32) → s2.mem q = s.mem q)
      (wp_while (fun vs s2 => ∃ d, vs = (nw lf + nw d) :: nw len :: nw lf :: T ∧ len + 1 ≤ d ∧ d ≤ 8 * ((len + 8) / 8) ∧ s2.ffi = s.ffi ∧ (∀ k, k < len → Bt s2.mem (nw lf) k = Bt s.mem p k) ∧ Bt s2.mem (nw lf) len = 0 ∧ ∀ q : W, ¬ (lf ≤ q.toNat ∧ q.toNat < lf + len + 32) → s2.mem q = s.mem q) ?_
        ⟨len + 1, rfl, Nat.le_refl _, by omega, hf, b1, z0, o1⟩) ?_
    · rintro _ s2 ⟨d, rfl, d1, d2, f2, b2, z2, o2⟩
      have ed := at_ d (by omega)
      have em : ((nw lf + nw d) &&& 7 : W).toNat = d % 8 := by
        rw [BitVec.toNat_and, show (7 : W).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, ed]; omega
      refine ⟨_, rfl, fun c => ⟨d, rfl, d1, by omega, ?_, f2, b2, z2, o2⟩, fun c => ?_⟩
      · have c : (nw lf + nw d) &&& 7 = 0 := c
        rw [c] at em; exact em.symm
      · nrm
        have c : (nw lf + nw d) &&& 7 ≠ 0 := c
        have dn : d % 8 ≠ 0 := fun e => c (BitVec.eq_of_toNat_eq (by rw [em, e]; rfl))
        obtain ⟨m2, g1, g2, g3, g4, -⟩ := st8_frame (C := C) (m := s2.mem) (a := nw lf + nw d) 0 (by have := align8_toNat (nw lf + nw d); exact hA _ (by omega) (by omega) (by omega))
        refine wp_upd g1 (wp_pure ⟨d + 1, by rw [show nw lf + nw (d + 1) = nw lf + nw d + 1 from (nw_add _ _ 1).symm], by omega, by omega, f2, fun k hk => (Bt_st8 hA (by omega) (by omega) g4 (by omega) (by omega)).trans (b2 k hk), (Bt_st8 hA (by omega) (by omega) g4 (by omega) (by omega)).trans z2, fun q hq => ?_⟩)
        exact (g3 q fun c => hq (by have := align8_toNat (nw lf + nw d); rw [c]; omega)).trans (o2 q hq)
    · rintro _ s2 ⟨d, rfl, d1, d2, d3, f2, b2, z2, o2⟩
      nrm
      have ed := at_ d (by omega)
      have e8 : nw lf + nw d + 8 = nw lf + nw (d + 8) := nw_add _ _ 8
      have ed8 := at_ (d + 8) (by omega)
      have e16 : nw lf + nw d + 16 = nw (lf + d + 16) := BitVec.eq_of_toNat_eq (by rw [nw64 (by omega), BitVec.toNat_add, ed, show (16 : W).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)])
      rw [e8, e16]
      refine wp_st64 (hA _ (by omega) (by omega) (by omega)) (wp_st64 (hA _ (by omega) (by omega) (by omega)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure ?_)))
      have k0 : (68719478408 : W).toNat = 68719478408 := rfl
      have o3 : ∀ q : W, q ≠ 68719478408 → q ≠ nw lf + nw d → q ≠ nw lf + nw (d + 8) → upd1 (upd1 (upd1 s2.mem (nw lf + nw d) 0) (nw lf + nw (d + 8)) 0) 68719478408 (nw (lf + d + 16)) q = s2.mem q := fun q q1 q2 q3 => by rw [upd1_ne _ _ q1, upd1_ne _ _ q3, upd1_ne _ _ q2]
      have b3 : ∀ k, k ≤ len → Bt (upd1 (upd1 (upd1 s2.mem (nw lf + nw d) 0) (nw lf + nw (d + 8)) 0) 68719478408 (nw (lf + d + 16))) (nw lf) k = Bt s2.mem (nw lf) k := fun k hk => by
        have ek := at_ k (by omega); have ak := align8_toNat (nw lf + nw k)
        unfold Bt byt; rw [o3 _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega))]
      refine hK _ (lf + d + 16) f2 (fun q hq q1 => ?_) (fun k hk => (b3 k (by omega)).trans (b2 k hk)) ((b3 _ (Nat.le_refl _)).trans z2) (upd1_self (upd1 (upd1 s2.mem (nw lf + nw d) 0) (nw lf + nw (d + 8)) 0) 68719478408 (nw (lf + d + 16))) (by omega) (by omega) (by omega)
      exact (o3 q q1 (fun c => hq (by rw [c, ed]; omega)) (fun c => hq (by rw [c, ed8]; omega))).trans (o2 q hq)
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.copy_wp
