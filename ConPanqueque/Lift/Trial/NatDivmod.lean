import ConPanqueque.Lift.Trial.LitCtor
import ConPanqueque.Lift.Trial.BigDivmod

/-!
# Trial: quotient and remainder of small numbers

**`nat_divmod_wp`**: the quotient bit by bit from the highest bit of the dividend, or at once when the divisor is larger or a power of two; the remainder goes to a cell of the scratch area.
-/

namespace ConPanqueque.Lift.Lit
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName ne_of_toNat align8_toNat)
open ConPanqueque.Lift.Blob (nwT64)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ}

theorem divmod_step {X y b : Nat} (hy : 0 < y) (hb : b < 2) :
    (2 * X + b) / y = 2 * (X / y) + (if y ≤ 2 * (X % y) + b then 1 else 0) ∧ (2 * X + b) % y = 2 * (X % y) + b - (if y ≤ 2 * (X % y) + b then y else 0) := by
  have h1 := Nat.div_add_mod X y
  have h2 := Nat.mod_lt X hy
  generalize X / y = q at *
  generalize X % y = r at *
  have e : 2 * X + b = y * (2 * q) + (2 * r + b) := by rw [← h1, Nat.mul_add, Nat.mul_left_comm]; omega
  rw [e]
  split
  · rename_i c
    have e2 : y * (2 * q) + (2 * r + b) = (2 * r + b - y) + y * (2 * q + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [e2, Nat.add_mul_div_left _ _ hy, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ hy, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem shl1_or {r b : Nat} (hr : r < 2 ^ 62) (hb : b < 2) : (nw r <<< (1 : Nat) ||| nw b : W) = nw (2 * r + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, nw, nw, nw, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), Nat.mod_eq_of_lt (by omega), ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]; omega

theorem bit_at {x i : Nat} (hx : x < 2 ^ 32) : (nw x >>> i &&& 1 : W) = nw (x / 2 ^ i % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, nw, nw, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x < 2 ^ 64), Nat.shiftRight_eq_div_pow, show (1 : W).toNat = 2 ^ 1 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]; omega

set_option maxHeartbeats 1000000 in
/-- **`nat_divmod`**. -/
theorem nat_divmod_wp (hC : Region.Dom C) {x y : Nat} (hx : x < 2 ^ 32) (hy : 0 < y) (hy2 : y < 2 ^ 32) :
    wp (Nm.l_nat_divmod C (nw x) (nw y)) (fun z s' => z = nw (x / y) ∧ s'.ffi = s.ffi ∧ s'.mem 149253259296 = nw (x % y) ∧ C.dom 149253259296 = true ∧ ∀ q, q ≠ 149253259296 → s'.mem q = s.mem q) X s := by
  have hd : C.dom 149253259296 = true := hC.misc _ (by decide) (by decide) (by decide)
  dsimp only [Nm.l_nat_divmod, Nm.s_nat_divmod]
  have lty : nw x < nw y ↔ x < y := by rw [BitVec.lt_def, nw_toNat hx, nw_toNat hy2]
  refine wp_retS (wp_call ((Big.bg_len32_wp (s := s.dec) hx).imp ?_ fun _ _ _ q => wp_throw q))
  rintro w s0 ⟨rfl, l, rfl, hl, hb⟩
  refine wp_popS (wp_seqI (fun vs s' => ∃ k, k ≤ 32 ∧ vs = [nw k, nw (x / 2 ^ k % y), nw (x / 2 ^ k / y), nw x, nw y] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_ ?_)
  · refine wp_ite (fun c => wp_pure ⟨0, by decide, ?_, rfl, rfl⟩) fun _ => wp_pure ⟨l, hl, ?_, rfl, rfl⟩
    · have c := lty.mp c
      rw [Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt c, Nat.div_eq_of_lt c]; rfl
    · rw [Nat.div_eq_of_lt hb.1, Nat.zero_mod, Nat.zero_div]; rfl
  rintro _ s1 ⟨k, hk, rfl, e1, e2⟩
  refine wp_seqI (fun vs s' => ∃ k, k ≤ 32 ∧ vs = [nw k, nw (x / 2 ^ k % y), nw (x / 2 ^ k / y), nw x, nw y] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_ ?_
  · refine wp_ite (fun c => wp_ite (fun _ => wp_pure ⟨k, hk, rfl, e1, e2⟩) fun _ => ?_) fun _ => wp_pure ⟨k, hk, rfl, e1, e2⟩
    refine wp_call ((Big.bg_len32_wp (s := s1.dec) hy2).imp ?_ fun _ _ _ q => wp_throw q)
    rintro w s2 ⟨rfl, j, rfl, hj, hb'⟩
    have c : nw y &&& (nw y - 1) = 0 := c
    have y1 : nw y - 1 = nw (y - 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, nw_toNat hy2, nw_toNat (by omega), show (1 : W).toNat = 1 from rfl]; omega
    have c2 : y &&& (y - 1) = 0 := by
      have := congrArg BitVec.toNat c
      rwa [y1, BitVec.toNat_and, nw_toNat hy2, nw_toNat (by omega)] at this
    obtain ⟨j1, ey⟩ := Big.pow_of_and hy c2 hb'
    have ej : (nw j - 1).toNat = j - 1 := by
      rw [BitVec.toNat_sub, nw_toNat (by omega), show (1 : W).toNat = 1 from rfl]; omega
    show wp (if (nw j - 1).toNat < 64 then PM.pure (SR.norm [0, nw x &&& (nw y - 1), nw x >>> (nw j - 1).toNat, nw x, nw y]) else PM.fault) _ _ _
    rw [ej]
    refine wp_ite (fun _ => wp_pure ⟨0, by decide, ?_, e1, e2⟩) fun c => absurd (show j - 1 < 64 by omega) c
    have a1 : nw x &&& (nw y - 1) = nw (x % y) := by
      apply BitVec.eq_of_toNat_eq
      rw [y1, BitVec.toNat_and, nw_toNat hx, nw_toNat (by omega), nw_toNat (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx), ey, Nat.and_two_pow_sub_one_eq_mod]
    have a2 : nw x >>> (j - 1) = nw (x / y) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, nw_toNat hx, nw_toNat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx), Nat.shiftRight_eq_div_pow, ← ey]
    rw [a1, a2, Nat.pow_zero, Nat.div_one]; rfl
  rintro _ s1 ⟨k, hk, rfl, e1, e2⟩
  refine wp_seqI (fun vs s' => ∃ i, vs = [i, nw (x % y), nw (x / y), nw x, nw y] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_ ?_
  case refine_2 =>
    rintro _ s' ⟨i, rfl, e1, e2⟩
    refine wp_upd (m := upd1 s'.mem 149253259296 (nw (x % y))) (by show st64 C _ 149253259296 _ = _; rw [st64_upd1, ite_eq_left hd]; rfl) (wp_pure ⟨rfl, e2, by dsimp only; exact upd1_self _ _ _, hd, fun q hq => ?_⟩)
    show upd1 _ _ _ q = _
    rw [upd1_ne _ _ hq, e1]
  refine wp_while (fun vs s' => ∃ k, k ≤ 32 ∧ vs = [nw k, nw (x / 2 ^ k % y), nw (x / 2 ^ k / y), nw x, nw y] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_
    ⟨k, hk, rfl, e1, e2⟩
  clear hk e1 e2 k s1 hb hl l
  rintro _ s' ⟨k, hk, rfl, e1, e2⟩
  refine ⟨nw k, rfl, fun q => ?_, fun q => ?_⟩
  · obtain rfl : k = 0 := nw_inj (by omega) (by decide) q
    exact ⟨_, by rw [Nat.pow_zero, Nat.div_one], e1, e2⟩
  · have k0 : k ≠ 0 := fun e => q (by rw [e]; rfl)
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have ej : nw (j + 1) - 1 = nw j := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, nw_toNat (by omega), nw_toNat (by omega), show (1 : W).toNat = 1 from rfl]; omega
    have jj : (nw j).toNat = j := nw_toNat (by omega)
    have hX : x / 2 ^ (j + 1) = x / 2 ^ j / 2 := by rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
    have hX2 : x / 2 ^ j = 2 * (x / 2 ^ (j + 1)) + x / 2 ^ j % 2 := by rw [hX]; omega
    obtain ⟨s1, s2⟩ := divmod_step (X := x / 2 ^ (j + 1)) (b := x / 2 ^ j % 2) hy (Nat.mod_lt _ (by decide))
    rw [← hX2] at s1 s2
    have hr := Nat.mod_lt (x / 2 ^ (j + 1)) hy
    have hq : x / 2 ^ (j + 1) / y < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _)) hx
    have hb : x / 2 ^ j % 2 < 2 := Nat.mod_lt _ (by decide)
    generalize x / 2 ^ (j + 1) % y = r at *
    generalize x / 2 ^ (j + 1) / y = q' at *
    generalize hbb : x / 2 ^ j % 2 = b at *
    show wp (if (nw (j + 1) - 1).toNat < 64 then
        (if nw y ≤ (nw r <<< (1 : Nat) ||| nw x >>> (nw (j + 1) - 1).toNat &&& 1) then
          PM.pure (SR.norm [nw (j + 1) - 1, (nw r <<< (1 : Nat) ||| nw x >>> (nw (j + 1) - 1).toNat &&& 1) - nw y, nw q' <<< (1 : Nat) ||| 1, nw x, nw y])
        else PM.pure (SR.norm [nw (j + 1) - 1, nw r <<< (1 : Nat) ||| nw x >>> (nw (j + 1) - 1).toNat &&& 1, nw q' <<< (1 : Nat), nw x, nw y])) else PM.fault) _ _ _
    rw [ej, jj, bit_at hx, hbb, shl1_or (by omega) hb]
    have le : nw y ≤ nw (2 * r + b) ↔ y ≤ 2 * r + b := by rw [BitVec.le_def, nw_toNat hy2, nwT64 (by omega)]
    refine wp_ite (fun _ => wp_ite (fun c => wp_pure ⟨j, by omega, ?_, e1, e2⟩) fun c => wp_pure ⟨j, by omega, ?_, e1, e2⟩) fun c => absurd (show j < 64 by omega) c
    · rw [ite_eq_left (le.mp c)] at s1 s2
      rw [s1, s2]
      congr 2
      · apply BitVec.eq_of_toNat_eq
        have := le.mp c
        rw [BitVec.toNat_sub, nw_toNat hy2, nwT64 (by omega), nwT64 (by omega)]; omega
      · exact congrArg (· :: _) (shl1_or (b := 1) (by omega) (by decide))
    · rw [ite_eq_right fun d => c (le.mpr d)] at s1 s2
      rw [s1, s2]
      congr 3
      have := shl1_or (r := q') (b := 0) (by omega) (by decide)
      rw [show (nw q' <<< (1 : Nat) ||| nw 0 : W) = nw q' <<< (1 : Nat) from BitVec.or_zero] at this
      exact this
end ConPanqueque.Lift.Lit
#print axioms ConPanqueque.Lift.Lit.nat_divmod_wp
