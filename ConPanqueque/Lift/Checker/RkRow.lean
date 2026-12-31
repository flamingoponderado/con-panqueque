import ConPanqueque.Lift.Checker.RkCopy

/-!
# the row of a saved record

**`rowP`**: the end of `rk_add`, as it stands there.  **`row_wp`**: the row is written, the notes are taken over (`RwP`); the input that has been read may be released, and the process may be told to stop reading (`RK_STOP`, 68719484776).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt

variable {σ : Type}

/-- The end of `rk_add`. -/
noncomputable def rowP (C : Ctx) (x : List W) : PM σ SR :=
    PM.ev (fun x => ld64 C x.mem 68719478368) fun v => if 33554431 ≤ v then PM.throw (nm [69, 114, 114]) 11 else
    PM.ev (fun x => ld64 C x.mem 68719478376) fun v_2 =>
    PM.ev (fun x => ld64 C x.mem 68719478392) fun v_3 =>
    PM.ev (fun x => ld64 C x.mem 68719478384) fun v_4 =>
    PM.ev (fun x => ld64 C x.mem 68719478400) fun v_5 =>
    PM.popS (fun vs => vs.tail.tail.tail.tail.tail.tail.tail) ((if x.getD 5 0 = 2 then if v_2 < v_3 then
    PM.ev (fun s => ld32 C s.mem (310311387136 + v_2 <<< (2 : Nat))) fun y => (Nm.l_rk_op C y).call (fun w => if w < 15 then PM.pure (SR.norm ((x.getD 5 0 ||| 512) :: v_5 :: v_4 :: v_3 :: v_2 :: (309237645312 + v <<< (5 : Nat)) :: v :: x)) else PM.pure (SR.norm (x.getD 5 0 :: v_5 :: v_4 :: v_3 :: v_2 :: (309237645312 + v <<< (5 : Nat)) :: v :: x))) PM.throw else PM.pure (SR.norm (x.getD 5 0 :: v_5 :: v_4 :: v_3 :: v_2 :: (309237645312 + v <<< (5 : Nat)) :: v :: x)) else PM.pure (SR.norm (x.getD 5 0 :: v_5 :: v_4 :: v_3 :: v_2 :: (309237645312 + v <<< (5 : Nat)) :: v :: x))).seqS fun x => (Nm.l_fe_lineno C).call (fun w =>
    PM.upd (fun x_1 => st64 C x_1 (x.getD 5 0) (x.getD 8 0)) (PM.upd (fun x_1 => st32 C x_1 (x.getD 5 0 + 8) (x.getD 4 0)) (PM.upd (fun x_1 => st32 C x_1 (x.getD 5 0 + 12) (x.getD 3 0 - x.getD 4 0)) (PM.upd (fun x_1 => st32 C x_1 (x.getD 5 0 + 16) (x.getD 2 0)) (PM.upd (fun x_1 => st32 C x_1 (x.getD 5 0 + 20) (x.getD 1 0 - x.getD 2 0)) (PM.upd (fun x_1 => st32 C x_1 (x.getD 5 0 + 24) w) (PM.upd (fun x_1 => st32 C x_1 (x.getD 5 0 + 28) (x.getD 0 0)) (PM.ev (fun x => ld64 C x.mem 68719479176) fun v =>
    PM.upd (fun x_1 => st32 C x_1 (313398394880 + x.getD 6 0 <<< (2 : Nat)) v) (PM.ev (fun x => ld64 C x.mem 68719479184) fun v =>
    PM.upd (fun x => st64 C x 68719479176 v) (PM.ev (fun x => ld64 C x.mem 68719479176) fun v =>
    PM.upd (fun x_1 => st32 C x_1 (313398394880 + (x.getD 6 0 + 1) <<< (2 : Nat)) v) (PM.upd (fun x_1 => st64 C x_1 68719478376 (x.getD 3 0)) (PM.upd (fun x_1 => st64 C x_1 68719478384 (x.getD 1 0)) (PM.upd (fun x_1 => st64 C x_1 68719478368 (x.getD 6 0 + 1)) (
    PM.ev (fun s => ld64 C s.mem 68719483160) fun v =>
    PM.upd (fun x => st64 C x 68719483160 (v + 1)) (
    PM.ev (fun x => ld64 C x.mem 68719483616) fun v => PM.popS List.tail ((if 16777216 < x.getD 11 0 - v then
    PM.popS List.tail ((PM.ffi C (nm [102, 101, 114, 101, 108]) 0 0 v (x.getD 11 0 - v) (PM.pure (SR.norm (v :: w :: x)))).seqS fun x =>
    PM.upd (fun x_1 => st64 C x_1 68719483616 (x.getD 13 0)) (PM.upd (fun x_1 => st64 C x_1 68719484752 (x.getD 13 0 - 69793218560)) (PM.upd (fun x_1 => st64 C x_1 (68719484752 + 8) (x.getD 8 0 + 1)) ((PM.ffi C (nm [101, 97, 114, 108, 121]) 0 0 68719484752 16 (PM.pure (SR.norm x))).seqS fun x =>
    PM.ev (fun s => ld64 C s.mem 68719484752) fun y => if y = 1 then
    PM.upd (fun x => st64 C x 68719484776 1) (PM.pure (SR.norm x)) else PM.pure (SR.norm x))))) else PM.pure (SR.norm (w :: x))).seqS fun x => PM.pure (SR.retv (x.getD 11 0)))))))))))))))))) PM.throw)

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {s s1 s2 s' : St σ} {Q : W → St σ → Prop} {L r x x' : Nat} {a p : W}

/-- `rk_op` reads its table. -/
theorem rkop_wp (hA : DomAll C) (c : W) (hK : ∀ w s', s'.mem = s.mem → s'.ffi = s.ffi → Q w s') : wp (Nm.l_rk_op C c) Q X s := by
  dsimp only [Nm.l_rk_op, Nm.s_rk_op]
  refine wp_retS (wp_seqI (fun _ s1 => s1.mem = s.mem ∧ s1.ffi = s.ffi) ?_ fun vs s1 h => wp_pure (hK _ _ h.1 h.2))
  refine wp_while (fun vs s1 => ∃ k, k ≤ 15 ∧ vs = [nw k, c] ∧ s1.mem = s.mem ∧ s1.ffi = s.ffi) ?_ ⟨0, by decide, rfl, rfl, rfl⟩
  rintro _ s1 ⟨k, hk, rfl, h1, h2⟩
  refine ⟨_, rfl, fun _ => ⟨h1, h2⟩, fun h => ?_⟩
  have k15 : k < 15 := by
    refine Nat.lt_of_le_of_ne hk fun e => h ?_
    subst e; rfl
  nrm
  have ea : (68719479040 + nw k <<< (3 : Nat) : W).toNat = 68719479040 + 8 * k := by
    rw [BitVec.toNat_add, shl_nat, nw64 (by omega), show (68719479040 : W).toNat = 68719479040 from rfl]; omega
  refine wp_ev (glb hA _ _ (by omega) (by omega) (by omega)) (wp_ite (fun _ => wp_pure (hK _ _ h1 h2)) fun _ => wp_pure ⟨k + 1, k15, ?_, h1, h2⟩)
  show [nw k + 1, c] = _; rw [show nw k + 1 = nw (k + 1) from by rw [Txt.nw_succ k]]

/-- `fe_lineno` reads cells. -/
theorem lineno_wp (hA : DomAll C) (hK : ∀ w, Q w s) : wp (Nm.l_fe_lineno C) Q X s := by
  dsimp only [Nm.l_fe_lineno, Nm.s_fe_lineno]
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_ev rfl (wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_retS (wp_seqS (wp_ite (fun _ => wp_pure (wp_pure (hK _))) fun _ => wp_pure (wp_pure (hK _))))))))))))

/-- The words written after the row. -/
def ClF (L : Nat) (p t : W) : Prop := t.toNat = 68719483160 ∨ t.toNat = 68719483616 ∨ t.toNat = 68719484752 ∨ t.toNat = 68719484760 ∨ t.toNat = 68719484776 ∨ (L ≤ t.toNat ∧ t.toNat < p.toNat)

/-- The words that `rowP` writes. -/
def RwF (L r : Nat) (p t : W) : Prop := ClF L p t ∨ t.toNat = 68719478368 ∨ t.toNat = 68719478376 ∨ t.toNat = 68719478384 ∨ t.toNat = 68719479176 ∨ (309237645312 + 32 * r ≤ t.toNat ∧ t.toNat < 309237645312 + 32 * r + 32) ∨
  t.toNat = (313398394880 + 4 * r) / 8 * 8 ∨ t.toNat = (313398394880 + 4 * (r + 1)) / 8 * 8

/-- **The row is written**, and the notes are taken over. -/
structure RwP (C : Ctx) (L r x x' : Nat) (a p : W) (s s' : St σ) : Prop where
  lo : 69793218560 ≤ L ∧ L % 8 = 0
  ffi : SameF s.ffi s'.ffi
  n : s'.mem 68719478368 = nw (r + 1)
  nn : s'.mem 68719478376 = s.mem 68719478392
  xn : s'.mem 68719479176 = nw x'
  row : s'.mem (rkrA r) = a
  fl : ∃ fl, ld32 C s'.mem (rkrA r + 28) = some fl ∧ fl &&& 256 = 0
  xo : ld32 C s'.mem (rkxoA r) = some (nw x)
  xos : ∀ i, i < r → ld32 C s'.mem (rkxoA i) = ld32 C s.mem (rkxoA i)
  xo1 : ld32 C s'.mem (rkxoA (r + 1)) = some (nw x')
  rel : L ≤ (s'.mem 68719483616).toNat ∧ (s'.mem 68719483616).toNat ≤ p.toNat
  out : ∀ t, ¬ RwF L r p t → s'.mem t = s.mem t

theorem RwP.cl (h : RwP C L r x x' a p s s1) (hr : r < 33554432) (hp : p.toNat < 86973087744) (hf : SameF s1.ffi s2.ffi) (o : ∀ t, ¬ ClF L p t → s2.mem t = s1.mem t) (hrel : L ≤ (s2.mem 68719483616).toNat ∧ (s2.mem 68719483616).toNat ≤ p.toNat) : RwP C L r x x' a p s s2 := by
  have g : ∀ t : W, (68719478368 ≤ t.toNat ∧ t.toNat < 68719479248) ∨ 309237645312 ≤ t.toNat → s2.mem t = s1.mem t := fun t ht => o t fun c => by have := h.lo; unfold ClF at c; omega
  have r1 := rkrA_nat (r := r) (by omega)
  have r4 : (rkrA r + 28).toNat = 309237645312 + 32 * r + 28 := by rw [BitVec.toNat_add, r1, show (28 : W).toNat = 28 from rfl]; omega
  have r5 := align8_toNat (rkrA r + 28)
  have xo : ∀ i, i ≤ r + 1 → ld32 C s2.mem (rkxoA i) = ld32 C s1.mem (rkxoA i) := fun i hi => by
    have e := rkxoA_nat (r := i) (by omega); have e' := align8_toNat (rkxoA i)
    exact ld32_congr (by omega) (g _ (.inr (by omega)))
  exact ⟨h.lo, h.ffi.trans hf, (g _ (.inl (by decide))).trans h.n, (g _ (.inl (by decide))).trans h.nn, (g _ (.inl (by decide))).trans h.xn, (g _ (.inr (by omega))).trans h.row, by rw [ld32_congr (by omega) (g _ (.inr (by omega)))]; exact h.fl,
    (xo r (Nat.le_succ _)).trans h.xo, fun i hi => (xo i (by omega)).trans (h.xos i hi), (xo _ (Nat.le_refl _)).trans h.xo1, hrel, fun t ht => (o t fun c => ht (.inl c)).trans (h.out t ht)⟩

theorem wp_gen {α : Type} {k : PM σ α} {Q : α → St σ → Prop} {P : St σ → Prop} (h0 : P s) (h : ∀ s, P s → wp k Q X s) : wp k Q X s := h s h0

theorem flag_ok {kd : W} (hk : kd = 1 ∨ kd = 2 ∨ kd = 3 ∨ kd = 4 ∨ kd = 5 ∨ kd = 6) : (kd.toNat < 2 ^ 32 ∧ kd &&& 256 = 0) ∧ (kd ||| 512).toNat < 2 ^ 32 ∧ (kd ||| 512) &&& 256 = 0 := by
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **The end of `rk_add`.** -/
theorem row_wp (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {kd q len : W} (hk : kd = 1 ∨ kd = 2 ∨ kd = 3 ∨ kd = 4 ∨ kd = 5 ∨ kd = 6) (hr : r ≤ 33554432) (e0 : s.mem 68719478368 = nw r) (n0 : (s.mem 68719478376).toNat ≤ 134217728)
    (ex : s.mem 68719479176 = nw x) (ex' : s.mem 68719479184 = nw x') (x1 : x ≤ 33554416) (x2 : x' ≤ 33554416) (hp : p.toNat < 86973087744) (hL : 69793218560 ≤ L ∧ L % 8 = 0) (rel : L ≤ (s.mem 68719483616).toNat ∧ (s.mem 68719483616).toNat ≤ p.toNat) (hf : KpF s.ffi)
    (hK : ∀ s', r < 33554431 → RwP C L r x x' a p s s' → Q q s') : wp (rowP C [len, a, 1, q, p, kd]) (popQ (fun vs => vs.tail.tail) (retQ Q)) X s := by
  unfold rowP
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) ?_
  rw [e0]
  refine wp_ite (fun _ => wp_throw (hX _)) fun c => ?_
  have r24 : r < 33554431 := by rw [BitVec.le_def, nw64 (by omega), show (33554431 : W).toNat = 33554431 from rfl] at c; omega
  have r25 : r < 33554432 := by omega
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) ?_)))
  have r1 := rkrA_nat (r := r) (by omega)
  have x3 := rkxoA_nat (r := r) (by omega)
  have x4 := rkxoA_nat (r := r + 1) (by omega)
  have rr : ∀ d : Nat, d < 32 → (rkrA r + nw d).toNat = 309237645312 + 32 * r + d := fun d hd => by rw [off_nat (by omega), r1]
  have dr : ∀ d : Nat, d < 32 → C.dom (align8 (rkrA r + nw d)) = true := fun d hd => by have := align8_toNat (rkrA r + nw d); have := rr d hd; exact hA _ (by omega) (by omega) (by omega)
  refine wp_popS (wp_seqM (fun vs s1 => ∃ fl : W, vs = [fl, s.mem 68719478400, s.mem 68719478384, s.mem 68719478392, s.mem 68719478376, rkrA r, nw r, len, a, 1, q, p, kd] ∧ fl.toNat < 2 ^ 32 ∧ fl &&& 256 = 0 ∧ s1.mem = s.mem ∧ s1.ffi = s.ffi) ?_ ?_)
  · refine wp_ite (fun _ => wp_ite (fun c => ?_) fun _ => wp_pure ⟨kd, rfl, (flag_ok hk).1.1, (flag_ok hk).1.2, rfl, rfl⟩) fun _ => wp_pure ⟨kd, rfl, (flag_ok hk).1.1, (flag_ok hk).1.2, rfl, rfl⟩
    have ea : (310311387136 + s.mem 68719478376 <<< (2 : Nat) : W).toNat = 310311387136 + 4 * (s.mem 68719478376).toNat := by
      rw [BitVec.toNat_add, shl_nat, show (310311387136 : W).toNat = 310311387136 from rfl]; omega
    obtain ⟨w, hw⟩ := ld32_ex hA s.mem (a := 310311387136 + s.mem 68719478376 <<< (2 : Nat)) (by omega) (by omega) (by omega)
    refine wp_ev hw (wp_call ((rkop_wp (s := s.dec) hA w fun w s' h1 h2 => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x))
    exact wp_ite (fun _ => wp_pure ⟨kd ||| 512, rfl, (flag_ok hk).2.1, (flag_ok hk).2.2, h1, h2⟩) fun _ => wp_pure ⟨kd, rfl, (flag_ok hk).1.1, (flag_ok hk).1.2, h1, h2⟩
  rintro _ s1 ⟨fl, rfl, f1, f2, hm, hfi⟩
  refine wp_call ((lineno_wp (s := s1.dec) hA fun ln => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  nrm
  obtain ⟨m1, u1⟩ : ∃ m1, m1 = upd1 s.mem (rkrA r) a := ⟨_, rfl⟩
  refine wp_upd (m := m1) (by rw [show s1.dec.mem = s.mem from hm, u1, st64_upd1, ite_eq_left (hA _ (by omega) (by omega) (by omega))]) ?_
  obtain ⟨m2, a2, b2, c2, d2⟩ := st32_frame (C := C) (m := m1) (a := rkrA r + nw 8) (s.mem 68719478376) (by rw [rr 8 (by decide)]; omega) (dr 8 (by decide))
  refine wp_upd a2 ?_
  obtain ⟨m3, a3, b3, c3, d3⟩ := st32_frame (C := C) (m := m2) (a := rkrA r + nw 12) (s.mem 68719478392 - s.mem 68719478376) (by rw [rr 12 (by decide)]; omega) (dr 12 (by decide))
  refine wp_upd a3 ?_
  obtain ⟨m4, a4, b4, c4, d4⟩ := st32_frame (C := C) (m := m3) (a := rkrA r + nw 16) (s.mem 68719478384) (by rw [rr 16 (by decide)]; omega) (dr 16 (by decide))
  refine wp_upd a4 ?_
  obtain ⟨m5, a5, b5, c5, d5⟩ := st32_frame (C := C) (m := m4) (a := rkrA r + nw 20) (s.mem 68719478400 - s.mem 68719478384) (by rw [rr 20 (by decide)]; omega) (dr 20 (by decide))
  refine wp_upd a5 ?_
  obtain ⟨m6, a6, b6, c6, d6⟩ := st32_frame (C := C) (m := m5) (a := rkrA r + nw 24) ln (by rw [rr 24 (by decide)]; omega) (dr 24 (by decide))
  refine wp_upd a6 ?_
  obtain ⟨m7, a7, b7, c7, d7⟩ := st32_frame (C := C) (m := m6) (a := rkrA r + nw 28) fl (by rw [rr 28 (by decide)]; omega) (dr 28 (by decide))
  refine wp_upd a7 ?_
  have z7 : ∀ t : W, ¬ (309237645312 + 32 * r ≤ t.toNat ∧ t.toNat < 309237645312 + 32 * r + 32) → m7 t = s.mem t := fun t ht => by
    have g : ∀ d : Nat, d < 32 → t ≠ align8 (rkrA r + nw d) := fun d hd c => ht (by have := align8_toNat (rkrA r + nw d); have := rr d hd; rw [c]; omega)
    rw [d7 _ (g 28 (by decide)), d6 _ (g 24 (by decide)), d5 _ (g 20 (by decide)), d4 _ (g 16 (by decide)), d3 _ (g 12 (by decide)), d2 _ (g 8 (by decide)), u1, upd1_ne _ _ fun c => ht (by rw [c, r1]; omega)]
  have y7 : m7 (rkrA r) = a := by
    have g : ∀ d : Nat, d < 32 → 8 ≤ d → rkrA r ≠ align8 (rkrA r + nw d) := fun d hd h8 => ne_of_toNat (by have := align8_toNat (rkrA r + nw d); have := rr d hd; omega)
    rw [d7 _ (g 28 (by decide) (by decide)), d6 _ (g 24 (by decide) (by decide)), d5 _ (g 20 (by decide) (by decide)), d4 _ (g 16 (by decide) (by decide)), d3 _ (g 12 (by decide) (by decide)), d2 _ (g 8 (by decide) (by decide)), u1, upd1_self]
  have G7 : ∀ t : W, t.toNat < 309237645312 → m7 t = s.mem t := fun t ht => z7 t (by omega)
  have w7 : ld32 C m7 (rkrA r + nw 28) = some fl := b7.trans (by rw [Nd.lo32_of f1])
  refine wp_ev (a := nw x) ((glb hA m7 _ (by decide) (by decide) (by decide)).trans (by rw [G7 _ (by decide), ex])) ?_
  have ax := align8_toNat (rkxoA r)
  have ax' := align8_toNat (rkxoA (r + 1))
  obtain ⟨m8, a8, b8, c8, d8⟩ := st32_frame (C := C) (m := m7) (a := rkxoA r) (nw x) (by omega) (hA _ (by omega) (by omega) (by omega))
  refine wp_upd a8 ?_
  have G8 : ∀ t : W, t.toNat < 309237645312 → m8 t = s.mem t := fun t ht => (d8 t (ne_of_toNat (by omega))).trans (G7 t ht)
  refine wp_ev (a := nw x') ((glb hA m8 _ (by decide) (by decide) (by decide)).trans (by rw [G8 _ (by decide), ex'])) ?_
  refine wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_
  refine wp_ev (a := nw x') ((glb hA _ _ (by decide) (by decide) (by decide)).trans (congrArg some (upd1_self m8 68719479176 (nw x')))) ?_
  have e1 : (313398394880 + (nw r + 1) <<< (2 : Nat) : W) = rkxoA (r + 1) := by unfold rkxoA; rw [Txt.nw_succ]
  obtain ⟨m9, u9⟩ : ∃ m9, m9 = upd1 m8 68719479176 (nw x') := ⟨_, rfl⟩
  obtain ⟨mA, aA, bA, cA, dA⟩ := st32_frame (C := C) (m := m9) (a := rkxoA (r + 1)) (nw x') (by omega) (hA _ (by omega) (by omega) (by omega))
  refine wp_upd (m := mA) (by show st32 C (upd1 m8 68719479176 (nw x')) (313398394880 + (nw r + 1) <<< (2 : Nat)) (nw x') = _; rw [e1, ← u9]; exact aA) ?_
  refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_))
  obtain ⟨mB, uB⟩ : ∃ mB, mB = upd1 (upd1 (upd1 mA 68719478376 (s.mem 68719478392)) 68719478384 (s.mem 68719478400)) 68719478368 (nw r + 1) := ⟨_, rfl⟩
  have GB : ∀ t : W, t ≠ 68719478376 → t ≠ 68719478384 → t ≠ 68719478368 → mB t = mA t := fun t t1 t2 t3 => by rw [uB, upd1_ne _ _ t3, upd1_ne _ _ t2, upd1_ne _ _ t1]
  have GA : ∀ t : W, t.toNat < 309237645312 → t ≠ 68719479176 → mA t = s.mem t := fun t ht t1 => by rw [dA t (ne_of_toNat (by omega)), u9, upd1_ne _ _ t1]; exact G8 t ht
  have k1 : (68719478376 : W).toNat = 68719478376 := rfl
  have k2 : (68719478384 : W).toNat = 68719478384 := rfl
  have k3 : (68719478368 : W).toNat = 68719478368 := rfl
  have k4 : (68719479176 : W).toNat = 68719479176 := rfl
  have HB : ∀ t : W, 309237645312 ≤ t.toNat → t ≠ align8 (rkxoA (r + 1)) → mB t = m8 t := fun t ht t1 => by rw [GB t (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)), dA t t1, u9, upd1_ne _ _ (ne_of_toNat (by omega))]
  have r4 : (rkrA r + nw 28).toNat = 309237645312 + 32 * r + 28 := rr 28 (by decide)
  have r5 := align8_toNat (rkrA r + nw 28)
  have xoB : ∀ i, i ≤ r → ld32 C mB (rkxoA i) = ld32 C m8 (rkxoA i) := fun i hi => by
    have e := rkxoA_nat (r := i) (by omega); have e' := align8_toNat (rkxoA i)
    refine (ld32_congr (by omega) (GB _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)))).trans ((cA (rkxoA i) (by omega) (ne_of_toNat (by omega))).trans (ld32_congr (by omega) ?_))
    rw [u9]; exact upd1_ne _ _ (ne_of_toNat (by omega))
  have H0 : ∀ s3 : St σ, s3.mem = mB ∧ s3.ffi = s.ffi → RwP C L r x x' a p s s3 := by
    rintro ⟨mB', ck, f'⟩ ⟨h3, h3'⟩
    have h3 : mB = mB' := h3.symm
    have h3' : s.ffi = f' := h3'.symm
    subst h3; subst h3'
    refine ⟨hL, .refl _, ?_, ?_, ?_, ?_, ⟨fl, ?_, f2⟩, ?_, fun i hi => ?_, ?_, ?_, fun t ht => ?_⟩
    · show mB _ = _; rw [uB, upd1_self, ← Txt.nw_succ]
    · show mB _ = _; rw [uB, upd1_ne _ _ (by decide), upd1_ne _ _ (by decide), upd1_self]
    · show mB _ = _; rw [GB _ (by decide) (by decide) (by decide), dA _ (ne_of_toNat (by omega)), u9, upd1_self]
    · show mB _ = _; rw [HB _ (by omega) (ne_of_toNat (by omega)), d8 _ (ne_of_toNat (by omega))]; exact y7
    · refine Eq.trans (b := ld32 C m7 (rkrA r + nw 28)) (?_ : ld32 C mB (rkrA r + nw 28) = _) w7
      exact ld32_congr (by omega) (by rw [HB _ (by omega) (ne_of_toNat (by omega)), d8 _ (ne_of_toNat (by omega))])
    · refine (xoB r (Nat.le_refl _)).trans (b8.trans ?_)
      rw [Nd.lo32_of (by rw [nw64 (by omega)]; omega)]
    · have e := rkxoA_nat (r := i) (by omega); have e' := align8_toNat (rkxoA i)
      exact (xoB i (by omega)).trans ((c8 (rkxoA i) (by omega) (ne_of_toNat (by omega))).trans (ld32_congr (by omega) (z7 _ (by omega))))
    · refine (ld32_congr (by omega) (GB _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)))).trans (bA.trans ?_)
      rw [Nd.lo32_of (by rw [nw64 (by omega)]; omega)]
    · show _ ≤ (mB _).toNat ∧ (mB _).toNat ≤ _
      rw [GB _ (by decide) (by decide) (by decide), GA _ (by decide) (by decide)]; exact rel
    · show mB t = _
      unfold RwF at ht
      rw [GB t (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)), dA t (ne_of_toNat (by omega)), u9, upd1_ne _ _ (ne_of_toNat (by omega)), d8 t (ne_of_toNat (by omega))]
      exact z7 t (by omega)
  refine wp_gen (P := fun s3 => s3.mem = mB ∧ s3.ffi = s.ffi) ⟨uB.symm, hfi⟩ fun s3 h3 => ?_
  have H3 := H0 s3 h3
  clear h3 H0 xoB HB GA GB uB
  have pn : p.toNat < 86973087744 := hp
  have cell : ∀ {s4 s5 : St σ} (c v : W), RwP C L r x x' a p s s4 → s5.mem = upd1 s4.mem c v → s5.ffi = s4.ffi → ClF L p c → (c = 68719483616 → v = p) → RwP C L r x x' a p s s5 := fun {s4 s5} c v h h1 h2 hc hv =>
    h.cl r25 pn (by rw [h2]; exact .refl _) (fun t ht => by rw [h1]; exact upd1_ne _ _ fun e => ht (e ▸ hc)) (by
      rw [h1]
      by_cases e : c = 68719483616
      · rw [e, upd1_self, hv e]; exact ⟨by have := rel; omega, Nat.le_refl _⟩
      · rw [upd1_ne _ _ (Ne.symm e)]; exact h.rel)
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_)
  refine wp_gen (P := fun s4 => RwP C L r x x' a p s s4) (cell 68719483160 _ H3 rfl rfl (.inl rfl) (fun c => absurd c (by decide))) fun s4 h4 => ?_
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_popS ?_)
  refine wp_seqM (fun vs s4 => vs.getD 11 0 = q ∧ RwP C L r x x' a p s s4) ?_ fun vs s4 h => wp_pure (by show Q _ _; rw [h.1]; exact hK s4 r24 h.2)
  refine wp_ite (fun c => ?_) fun _ => wp_pure ⟨rfl, h4⟩
  have rl := h4.rel
  have lsub : (p - s4.mem 68719483616).toNat = p.toNat - (s4.mem 68719483616).toNat := BitVec.toNat_sub_of_le (BitVec.le_def.2 rl.2)
  have fF : KpF s4.ffi := hf.same h4.ffi
  refine wp_popS (wp_seqS (wp_call_any (fF.free _ (by simp [freeNames])) (MapB.zero C 0) ⟨by show _ + (p - s4.mem 68719483616).toNat < _; omega, fun t t1 t2 => ?_⟩ fun m' f' q1 q2 => wp_pure ?_))
  · have t2 : t.toNat < (s4.mem 68719483616).toNat + (p - s4.mem 68719483616).toNat := t2
    have := align8_toNat t; exact hA _ (by omega) (by omega) (by omega)
  have h5 : RwP C L r x x' a p s { s4 with mem := m', ffi := f' } := by
    have hL8 := hL.2
    have o5 : ∀ t, ¬ ClF L p t → m' t = s4.mem t := fun t ht => q2 t fun y y1 y2 e => ht (by
      have y2 : y.toNat < (s4.mem 68719483616).toNat + (p - s4.mem 68719483616).toNat := y2
      have := align8_toNat y; unfold ClF; rw [← e]; omega)
    have e5 : m' 68719483616 = s4.mem 68719483616 := q2 _ fun y y1 y2 e => by
      have y2 : y.toNat < (s4.mem 68719483616).toNat + (p - s4.mem 68719483616).toNat := y2
      have := align8_toNat y; rw [e, show (68719483616 : W).toNat = 68719483616 from rfl] at this; omega
    exact h4.cl r25 pn q1 o5 (by show _ ≤ (m' _).toNat ∧ (m' _).toNat ≤ _; rw [e5]; exact rl)
  refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_gen (P := fun s5 => RwP C L r x x' a p s s5) (cell 68719483616 _ h5 rfl rfl (.inr (.inl rfl)) fun _ => rfl) fun s5 h6 => ?_)
  refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_gen (P := fun s5 => RwP C L r x x' a p s s5) (cell 68719484752 _ h6 rfl rfl (.inr (.inr (.inl rfl))) (fun c => absurd c (by decide))) fun s6 h7 => ?_)
  refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_gen (P := fun s5 => RwP C L r x x' a p s s5) (cell 68719484760 _ h7 rfl rfl (.inr (.inr (.inr (.inl rfl)))) (fun c => absurd c (by decide))) fun s7 h8 => ?_)
  have k5 : (68719484752 : W).toNat = 68719484752 := rfl
  refine wp_seqS (wp_call_any ((hf.same h8.ffi).free _ (by simp [freeNames])) (MapB.zero C 0) ⟨by decide, fun t t1 t2 => ?_⟩ fun m2 f2 q3 q4 => wp_pure ?_)
  · have t2 : t.toNat < (68719484752 : W).toNat + 16 := t2
    have := align8_toNat t; exact hA _ (by omega) (by omega) (by omega)
  have h9 : RwP C L r x x' a p s { s7 with mem := m2, ffi := f2 } := by
    have o5 : ∀ t : W, t.toNat ≠ 68719484752 → t.toNat ≠ 68719484760 → m2 t = s7.mem t := fun t w1 w2 => q4 t fun y y1 y2 e => by
      have y2 : y.toNat < (68719484752 : W).toNat + 16 := y2
      have := align8_toNat y; rw [e] at this; omega
    exact h8.cl r25 pn q3 (fun t ht => o5 t (fun e => ht (.inr (.inr (.inl e)))) fun e => ht (.inr (.inr (.inr (.inl e))))) (by show _ ≤ (m2 _).toNat ∧ (m2 _).toNat ≤ _; rw [o5 _ (by decide) (by decide)]; exact h8.rel)
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_ite (fun _ => ?_) fun _ => wp_pure ⟨rfl, h9⟩)
  exact wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure ⟨rfl, cell 68719484776 _ h9 rfl rfl (.inr (.inr (.inr (.inr (.inl rfl))))) (fun c => absurd c (by decide))⟩)
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.rkop_wp
#print axioms ConPanqueque.Lift.Front.lineno_wp
#print axioms ConPanqueque.Lift.Front.RwP.cl
#print axioms ConPanqueque.Lift.Front.row_wp
