import ConPanqueque.Lift.Trial.StoreInit

/-!
# Trial: `tab_reset`

A table with 4-byte slots is emptied: its live area is cleared, and the area in use shrinks to
what the last region needed (never below the first size).  The words given back are zero, so the
hint to the runtime is allowed.
-/

namespace ConPanqueque.Lift.Memo
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Model

variable {σ : Type}

theorem slot4_succ16 {b : W} {i n : Nat} (hf : b.toNat + 4 * (16 * n) < 2 ^ 64) (hi : i < n) :
    slot4 b (16 * i) + 64 = slot4 b (16 * (i + 1)) := by
  have q := slot4_toNat (b := b) (j := 16 * i) (n := 16 * n) hf (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [slot4_toNat (b := b) (j := 16 * (i + 1)) (n := 16 * n) hf (by omega)]
  exact (addK _ 64 (by omega)).trans (by omega)

/-- **Clearing an area of `16 * N` slots, 64 bytes at a time.** -/
theorem wp_clear {C : Ctx} {s : St σ} {b : W} {N : Nat} {rest : List W}
    {X : MlS → W → St σ → Prop} {Q : SR → St σ → Prop}
    (hfit : b.toNat + 4 * (16 * N) < 2 ^ 64) (hal : b.toNat % 8 = 0)
    (hdom : ∀ a : W, a.toNat % 8 = 0 → b.toNat ≤ a.toNat → a.toNat < b.toNat + 64 * N →
      C.dom a = true)
    (hQ : ∀ (m : W → W) c, (∀ a : W, a.toNat % 8 = 0 → b.toNat ≤ a.toNat →
        a.toNat < b.toNat + 64 * N → m a = 0) →
      (∀ a : W, (a.toNat < b.toNat ∨ b.toNat + 64 * N ≤ a.toNat) → m a = s.mem a) →
      Q (SR.norm (slot4 b (16 * N) :: slot4 b (16 * N) :: rest)) ⟨m, c, s.ffi⟩) :
    wp (PM.while (fun x1 _ => some (if List.getD x1 0 0 < List.getD x1 1 0 then 1 else 0))
      (fun x =>
        PM.upd (fun x_1 => st64 C x_1 (List.getD x 0 0) 0)
          (PM.upd (fun x_1 => st64 C x_1 (List.getD x 0 0 + 8) 0)
            (PM.upd (fun x_1 => st64 C x_1 (List.getD x 0 0 + 16) 0)
              (PM.upd (fun x_1 => st64 C x_1 (List.getD x 0 0 + 24) 0)
                (PM.upd (fun x_1 => st64 C x_1 (List.getD x 0 0 + 32) 0)
                  (PM.upd (fun x_1 => st64 C x_1 (List.getD x 0 0 + 40) 0)
                    (PM.upd (fun x_1 => st64 C x_1 (List.getD x 0 0 + 48) 0)
                      (PM.upd (fun x_1 => st64 C x_1 (List.getD x 0 0 + 56) 0)
                        (PM.pure (SR.norm (List.set x 0 (List.getD x 0 0 + 64))))))))))))
      (b :: slot4 b (16 * N) :: rest)) Q X s := by
  have sl : ∀ i, i ≤ N → (slot4 b (16 * i)).toNat = b.toNat + 64 * i := fun i hi => by
    rw [slot4_toNat hfit (by omega)]; omega
  refine wp_while (fun vs s' => ∃ i, i ≤ N ∧ vs = slot4 b (16 * i) :: slot4 b (16 * N) :: rest ∧
    s'.ffi = s.ffi ∧ (∀ a : W, a.toNat % 8 = 0 → b.toNat ≤ a.toNat →
      a.toNat < b.toNat + 64 * i → s'.mem a = 0) ∧
    ∀ a : W, (a.toNat < b.toNat ∨ b.toNat + 64 * N ≤ a.toNat) → s'.mem a = s.mem a) ?_
    ⟨0, Nat.zero_le _, by simp [slot4], rfl, fun a _ _ _ => by omega, fun _ _ => rfl⟩
  rintro vs s' ⟨i, hi, rfl, hfi, hz, ho⟩
  have si := sl i hi; have sN := sl N (Nat.le_refl _)
  refine ⟨_, rfl, fun h0 => ?_, fun h1 => ?_⟩
  · have : ¬ slot4 b (16 * i) < slot4 b (16 * N) := b2w.mp h0
    rw [BitVec.lt_def, si, sN] at this
    obtain rfl : i = N := by omega
    have := hQ s'.mem s'.clock hz ho
    rw [← hfi] at this; exact this
  · have : slot4 b (16 * i) < slot4 b (16 * N) :=
      Decidable.byContradiction fun hn => h1 (b2w.mpr hn)
    rw [BitVec.lt_def, si, sN] at this
    refine wp_clear8 (p := slot4 b (16 * i)) (by omega) (by omega)
      (fun a a1 a2 a3 => hdom a a1 (by omega) (by omega)) fun m' z1 z2 => wp_pure ?_
    refine ⟨i + 1, by omega, ?_, hfi, fun a a1 a2 a3 => ?_, fun a ha => ?_⟩
    · exact congrArg (fun z => z :: slot4 b (16 * N) :: rest) (slot4_succ16 hfit (by omega))
    · show m' a = 0
      by_cases hb : a.toNat < (slot4 b (16 * i)).toNat
      · rw [z2 a (.inl hb)]; exact hz a a1 a2 (by omega)
      · exact z1 a a1 (by omega) (by omega)
    · show m' a = s.mem a
      rw [z2 a (by omega)]; exact ho a ha

/-- **The size the emptied table keeps**: the search ends at or below the present size. -/
theorem wp_size {s : St σ} {n : W} {bits : Nat} {r0 r1 : W} {rest : List W} (h16 : 16 ≤ bits)
    (h28 : bits ≤ 28) (hn : n.toNat < 2 ^ (bits - 1)) {X : MlS → W → St σ → Prop}
    {Q : SR → St σ → Prop}
    (hQ : ∀ k c, 16 ≤ k → k ≤ bits →
      Q (SR.norm (BitVec.ofNat 64 k :: r0 :: r1 :: n :: rest)) ⟨s.mem, c, s.ffi⟩) :
    wp (PM.while (fun x1 _ => Option.bind
        (if BitVec.toNat (List.getD x1 0 0 - 1) < 64 then
          some ((1 : W) <<< BitVec.toNat (List.getD x1 0 0 - 1)) else none)
        fun y => some (if y ≤ List.getD x1 3 0 then 1 else 0))
      (fun x => PM.pure (SR.norm (List.set x 0 (List.getD x 0 0 + 1))))
      (16 :: r0 :: r1 :: n :: rest)) Q X s := by
  refine wp_while (fun vs s' => ∃ k, 16 ≤ k ∧ k ≤ bits ∧
    vs = BitVec.ofNat 64 k :: r0 :: r1 :: n :: rest ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_
    ⟨16, Nat.le_refl _, h16, rfl, rfl, rfl⟩
  rintro vs ⟨m', c', f'⟩ ⟨k, k1, k2, rfl, rfl, rfl⟩
  have e1 : (BitVec.ofNat 64 k - 1).toNat = k - 1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, show (1 : W).toNat = 1 from rfl]; omega
  have hp : 2 ^ (k - 1) ≤ 2 ^ 27 := Nat.pow_le_pow_right (by decide) (by omega)
  have e2 : ((1 : W) <<< (k - 1)).toNat = 2 ^ (k - 1) := by
    rw [BitVec.toNat_shiftLeft, show (1 : W).toNat = 1 from rfl, Nat.one_shiftLeft]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hp (by decide))
  refine ⟨if (1 : W) <<< (k - 1) ≤ n then 1 else 0, ?_, fun _ => hQ k c' k1 k2, fun h1 => ?_⟩
  · simp only [List.getD_cons_zero, List.getD_cons_succ, e1]
    rw [ite_eq_left (by omega : k - 1 < 64)]; rfl
  · have hle : (1 : W) <<< (k - 1) ≤ n := Decidable.byContradiction fun hc => h1 (b2w.mpr hc)
    rw [BitVec.le_def, e2] at hle
    have hlt : k < bits := Decidable.byContradiction fun hc => by
      have : 2 ^ (bits - 1) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    refine wp_pure ⟨k + 1, by omega, hlt, ?_, rfl, rfl⟩
    refine congrArg (· :: r0 :: r1 :: n :: rest) (BitVec.eq_of_toNat_eq ?_)
    show (BitVec.ofNat 64 k + 1).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (1 : W).toNat = 1 from rfl]
    omega

/-- **`tab_reset` empties a table** and changes nothing outside the table. -/
theorem tab_reset_wp {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} {d b nb : W} {bits cap n : Nat}
    (h : Two C s.mem d b nb bits cap) (hn : s.mem (d + 24) = BitVec.ofNat 64 n)
    (hlt : n < 2 ^ (bits - 1)) (hz0 : n = 0 → ZeroFrom s.mem b 0 cap) (hf : HintOk s.ffi relName) :
    wp (Nm.l_tab_reset C d 2) (fun _ s' => SameF s.ffi s'.ffi ∧ ∃ bits',
      Two C s'.mem d b nb bits' cap ∧ ZeroFrom s'.mem b 0 cap ∧ s'.mem (d + 24) = 0 ∧
      ∀ a : W, (a.toNat < d.toNat ∨ d.toNat + 64 ≤ a.toNat) →
        (a.toNat < b.toNat ∨ b.toNat + 4 * 2 ^ cap ≤ a.toNat) → s'.mem a = s.mem a) X s := by
  have h4 := h.lo; have hc := h.le; have h28 := h.cap_le
  have hda := h.d_al; have hdf := h.d_fits
  have hbf := h.b1.fits; have hba := h.b1.al
  have hdb := h.db; have hdn := h.dn; have hap := h.ap
  simp only [Apart] at hdb hdn hap
  have d8 : (d + 8).toNat = d.toNat + 8 := addK d 8 (by omega)
  have d16 : (d + 16).toNat = d.toNat + 16 := addK d 16 (by omega)
  have d24 : (d + 24).toNat = d.toNat + 24 := addK d 24 (by omega)
  have d32 : (d + 32).toNat = d.toNat + 32 := addK d 32 (by omega)
  have d40 : (d + 40).toNat = d.toNat + 40 := addK d 40 (by omega)
  have d48 : (d + 48).toNat = d.toNat + 48 := addK d 48 (by omega)
  have d56 : (d + 56).toNat = d.toNat + 56 := addK d 56 (by omega)
  have rd : ∀ (m : W → W) (a : W), a.toNat % 8 = 0 → d.toNat ≤ a.toNat → a.toNat < d.toNat + 64 →
      ld64 C m a = some (m a) := fun m a h1 h2 h3 => by rw [ld64, ite_eq_left (h.d_dom a h1 h2 h3)]
  have D := fun a h1 h2 h3 => h.d_dom a h1 h2 h3
  have hp27 : 2 ^ (bits - 1) ≤ 2 ^ 27 := Nat.pow_le_pow_right (by decide) (by omega)
  have hnn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
  have hpc : 2 ^ bits ≤ 2 ^ cap := Nat.pow_le_pow_right (by decide) hc
  show wp (Nm.s_tab_reset C d 2).1 _ _ _
  dsimp only [Nm.s_tab_reset]
  refine wp_ev (rd _ _ (by omega) (by omega) (by omega)) ?_
  rw [hn]
  refine wp_ite (fun h0 => ?_) fun h0 => ?_
  · have hn0 : n = 0 := by rw [← hnn, h0]; rfl
    exact wp_pure ⟨SameF.refl _, bits, h, hz0 hn0, hn.trans h0, fun _ _ _ => rfl⟩
  refine wp_ev (rd _ _ (by omega) (by omega) (by omega)) (wp_ev (rd _ _ (by omega) (by omega) (by omega)) ?_)
  rw [h.p0, h.p2]
  obtain ⟨N, hN⟩ : ∃ N, 2 ^ bits = 16 * N := ⟨2 ^ (bits - 4), by
    rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add]; congr 1; omega⟩
  rw [hN, ite_eq_right (show ¬ (2 : W) = 4 by decide)]
  refine wp_retS (wp_seqM (fun vs s' => vs = [slot4 b (16 * N), b, BitVec.ofNat 64 n, d, 2] ∧
      s'.ffi = s.ffi ∧ ZeroFrom s'.mem b 0 cap ∧
      ∀ a : W, (a.toNat < b.toNat ∨ b.toNat + 4 * 2 ^ cap ≤ a.toNat) → s'.mem a = s.mem a) ?_ ?_)
  · refine wp_popS (wp_clear (by omega) hba (fun a a1 a2 a3 => h.b1.dom a a1 a2 (by omega))
      fun m c z o => ⟨rfl, rfl, fun a a1 a2 a3 => ?_, fun a ha => o a (by omega)⟩)
    by_cases hb : a.toNat < b.toNat + 64 * N
    · exact z a a1 (by omega) hb
    · exact (o a (by omega)).trans (h.z1 a a1 (by omega) a3)
  · rintro _ ⟨m1, c1, f1⟩ ⟨rfl, hf1, hz, ho⟩
    obtain rfl : f1 = s.ffi := hf1
    have hz : ZeroFrom m1 b 0 cap := hz
    have ho : ∀ a : W, (a.toNat < b.toNat ∨ b.toNat + 4 * 2 ^ cap ≤ a.toNat) → m1 a = s.mem a := ho
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    refine wp_st64 (D (d + 24) (by omega) (by omega) (by omega)) ?_
    refine wp_ev (rd _ _ (by omega) (by omega) (by omega)) ?_
    have e48 : upd1 m1 (d + 24) 0 (d + 48) &&& 255 = 16 := by
      rw [upd1_ne _ _ (ne_of_toNat (by omega)), ho _ (by omega), h.p6]
      have k : ∀ c, c < 29 → ((16 : W) ||| BitVec.ofNat 64 c <<< (8 : Nat)) &&& 255 = 16 := by decide
      exact k cap (by omega)
    dsimp only
    rw [e48]
    refine wp_popS (wp_seqS ?_)
    refine wp_size (n := BitVec.ofNat 64 n) h4 (by omega) (by rw [hnn]; exact hlt) fun k c k1 k2 => ?_
    dsimp only [seqQ]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    refine wp_ev (rd _ _ (by omega) (by omega) (by omega)) ?_
    -- the descriptor before the size is written
    have o1 : ∀ a : W, d.toNat ≤ a.toNat → a.toNat < d.toNat + 64 → a.toNat ≠ d.toNat + 24 →
        upd1 m1 (d + 24) 0 a = s.mem a := fun a a1 a2 a3 => by
      rw [upd1_ne _ _ (ne_of_toNat (by omega)), ho a (by omega)]
    have o2 : ∀ a : W, (a.toNat < d.toNat ∨ d.toNat + 64 ≤ a.toNat) →
        upd1 m1 (d + 24) 0 a = m1 a := fun a a1 => by
      rw [upd1_ne _ _ (ne_of_toNat (by omega))]
    have o3 : upd1 m1 (d + 24) 0 (d + 24) = 0 := upd1_self _ _ _
    generalize upd1 m1 (d + 24) 0 = m2 at *
    have hz2 : ZeroFrom m2 b 0 cap := fun a a1 a2 a3 => by rw [o2 a (by omega)]; exact hz a a1 a2 a3
    have hnz : ZeroFrom m2 nb 0 cap := fun a a1 a2 a3 => by
      rw [o2 a (by omega), ho a (by omega)]; exact h.z2 a a1 a2 a3
    have e56 : m2 (d + 56) = BitVec.ofNat 64 bits := (o1 _ (by omega) (by omega) (by omega)).trans h.p7
    have hkk : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
    refine wp_seqS (wp_ite (fun hk => ?_) fun hk => wp_pure (wp_pure ?_))
    · -- a smaller area
      have hkb : k < bits := by
        have := hk
        dsimp only at this
        rw [e56, BitVec.lt_def, hkk, BitVec.toNat_ofNat] at this; omega
      have hk2 : (BitVec.ofNat 64 k + 2).toNat = k + 2 := by
        rw [BitVec.toNat_add, hkk, show (2 : W).toNat = 2 from rfl]; omega
      have hk1 : (BitVec.ofNat 64 k - 1).toNat = k - 1 := by
        rw [BitVec.toNat_sub, hkk, show (1 : W).toNat = 1 from rfl]; omega
      have hkc : 2 ^ k ≤ 2 ^ bits := Nat.pow_le_pow_right (by decide) (by omega)
      have k8 : 64 - BitVec.ofNat 64 k = BitVec.ofNat 64 (64 - k) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, hkk, show (64 : W).toNat = 64 from rfl, BitVec.toNat_ofNat]; omega
      have k16 : b + (1 : W) <<< (k + 2) = slot4 b (2 ^ k) := by
        have hp3 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_add, Nat.mul_comm]
        apply BitVec.eq_of_toNat_eq
        rw [slot4, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft,
          show (1 : W).toNat = 1 from rfl, Nat.one_shiftLeft, hp3, BitVec.toNat_ofNat]
      have k32 : (1 : W) <<< (k - 1) = BitVec.ofNat 64 (2 ^ (k - 1)) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, show (1 : W).toNat = 1 from rfl, Nat.one_shiftLeft,
          BitVec.toNat_ofNat]
      rw [ite_eq_left (show (BitVec.ofNat 64 k + 2).toNat < 64 by omega),
        ite_eq_left (show (BitVec.ofNat 64 k - 1).toNat < 64 by omega), hk2, hk1, k8, k16, k32]
      refine wp_st64 (D (d + 8) (by omega) (by omega) (by omega)) ?_
      refine wp_st64 (D (d + 16) (by omega) (by omega) (by omega)) ?_
      refine wp_st64 (D (d + 32) (by omega) (by omega) (by omega)) ?_
      refine wp_st64 (D (d + 56) (by omega) (by omega) (by omega)) ?_
      dsimp only
      generalize hm3 : upd1 _ (d + 56) _ = m3
      have up : ∀ (m : W → W) (a w c : W), upd1 m a w c = if c.toNat = a.toNat then w else m c :=
        fun m a w c => by simp only [upd1, BitVec.toNat_inj]
      have q : m3 d = b ∧ m3 (d + 8) = BitVec.ofNat 64 (64 - k) ∧ m3 (d + 16) = slot4 b (2 ^ k) ∧
          m3 (d + 24) = 0 ∧ m3 (d + 32) = BitVec.ofNat 64 (2 ^ (k - 1)) ∧ m3 (d + 40) = nb ∧
          m3 (d + 48) = 16 ||| BitVec.ofNat 64 cap <<< (8 : Nat) ∧
          m3 (d + 56) = BitVec.ofNat 64 k := by
        have r0 := (o1 d (by omega) (by omega) (by omega)).trans h.p0
        have r5 := (o1 (d + 40) (by omega) (by omega) (by omega)).trans h.p5
        have r6 := (o1 (d + 48) (by omega) (by omega) (by omega)).trans h.p6
        subst hm3
        simp only [up, d8, d16, d24, d32, d40, d48, d56]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;>
          first | exact r0 | exact o3 | exact r5 | exact r6
      have qo : ∀ a : W, (a.toNat < d.toNat ∨ d.toNat + 64 ≤ a.toNat) → m3 a = m2 a := fun a ha => by
        subst hm3
        iterate 4 rw [upd1_ne _ _ (ne_of_toNat (by omega))]
      clear hm3
      obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7⟩ := q
      have hz3 : ZeroFrom m3 b 0 cap := fun a a1 a2 a3 => by
        rw [qo a (by omega)]; exact hz2 a a1 a2 a3
      have fin : ∀ f', SameF s.ffi f' → SameF s.ffi f' ∧ ∃ bits', Two C m3 d b nb bits' cap ∧
          ZeroFrom m3 b 0 cap ∧ m3 (d + 24) = 0 ∧
          ∀ a : W, (a.toNat < d.toNat ∨ d.toNat + 64 ≤ a.toNat) →
            (a.toNat < b.toNat ∨ b.toNat + 4 * 2 ^ cap ≤ a.toNat) → m3 a = s.mem a := fun f' hf' =>
        ⟨hf', k, { h with
          lo := k1
          le := by omega
          p0 := q0
          p1 := q1
          p2 := q2
          p4 := q4
          p5 := q5
          p6 := q6
          p7 := q7
          z1 := fun a a1 a2 a3 => hz3 a a1 (by omega) a3
          z2 := fun a a1 a2 a3 => by rw [qo a (by omega)]; exact hnz a a1 a2 a3 }, hz3, q3,
          fun a a1 a2 => by rw [qo a a1, o2 a a1, ho a a2]⟩
      refine wp_ite (fun _ => ?_) fun _ => wp_pure (wp_pure (fin _ (SameF.refl _)))
      have s1 := slot4_toNat (b := b) (j := 2 ^ k) (n := 2 ^ cap) hbf (by omega)
      have s2 := slot4_toNat (b := b) (j := 16 * N) (n := 2 ^ cap) hbf (by omega)
      have hlen : (slot4 b (16 * N) - slot4 b (2 ^ k)).toNat = 4 * (16 * N) - 4 * 2 ^ k := by
        rw [BitVec.toNat_sub, s1, s2]; omega
      have hpk : 2 ^ k % 2 = 0 := by
        rw [show k = (k - 1) + 1 by omega, Nat.pow_succ]; omega
      refine wp_popS (wp_hint hf ?_ fun f' hf' => wp_pure (wp_pure (X := X) (fin f' hf')))
      show ZeroB C m3 (slot4 b (2 ^ k)) (slot4 b (16 * N) - slot4 b (2 ^ k)).toNat
      rw [hlen]
      refine ⟨by omega, fun x x1 x2 => ?_⟩
      have := align8_toNat x
      exact ⟨h.b1.dom _ (by omega) (by omega) (by omega), hz3 _ (by omega) (by omega) (by omega)⟩
    · -- the same area
      have hkb : k = bits := by
        have := hk
        dsimp only at this
        rw [e56, BitVec.lt_def, hkk, BitVec.toNat_ofNat] at this; omega
      exact ⟨SameF.refl _, bits, { h with
        p0 := (o1 _ (by omega) (by omega) (by omega)).trans h.p0
        p1 := (o1 _ (by omega) (by omega) (by omega)).trans h.p1
        p2 := (o1 _ (by omega) (by omega) (by omega)).trans h.p2
        p4 := (o1 _ (by omega) (by omega) (by omega)).trans h.p4
        p5 := (o1 _ (by omega) (by omega) (by omega)).trans h.p5
        p6 := (o1 _ (by omega) (by omega) (by omega)).trans h.p6
        p7 := e56
        z1 := fun a a1 a2 a3 => hz2 a a1 (by omega) a3
        z2 := hnz }, hz2, o3, fun a a1 a2 => (o2 a a1).trans (ho a a2)⟩

end ConPanqueque.Lift.Memo

#print axioms ConPanqueque.Lift.Memo.tab_reset_wp
