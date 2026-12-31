import ConPanqueque.T.Big.ShiftMath
import ConPanqueque.T.Big.SubMath

/-!
# The arithmetic of binary long division

The remainder `r < b` lives in `w` raw limbs. One step doubles it and brings in the next bit of the dividend
(`shc` is the carry of the in-place shift), subtracts `b` when it fits, and appends the verdict to the quotient
word. `ld_step` is the step on numbers: with `P e = a / 2^e`, the pair `(P e % b, P e / b)` follows from
`(P (e+1) % b, P (e+1) / b)` and bit `e` of `a`.
-/

namespace ConPanqueque.T.Big

/-- The carry into limb `k` of `2 r + c0`. -/
def shc (r c0 k : Nat) : Nat := (2 * (r % B ^ k) + c0) / B ^ k

theorem shc_le (r c0 k : Nat) (hc : c0 ≤ 1) : shc r c0 k ≤ 1 := by
  unfold shc
  have h := Nat.mod_lt r (pow_pos' k)
  have : 2 * (r % B ^ k) + c0 < B ^ k * 2 := by omega
  have := Nat.div_lt_of_lt_mul this
  omega

theorem shc_zero (r c0 : Nat) : shc r c0 0 = c0 := by simp [shc, Nat.mod_one]

theorem shl1_div (r c0 k : Nat) : (2 * r + c0) / B ^ k = 2 * (r / B ^ k) + shc r c0 k := by
  unfold shc
  have e := Nat.div_add_mod r (B ^ k)
  have : 2 * r + c0 = (2 * (r % B ^ k) + c0) + B ^ k * (2 * (r / B ^ k)) := by
    rw [Nat.mul_left_comm]
    generalize B ^ k * (r / B ^ k) = p at e ⊢
    omega
  rw [this, add_div_pow]; omega

theorem shl1_digit (r c0 k : Nat) : dg (2 * r + c0) k = (2 * dg r k + shc r c0 k) % B := by
  unfold dg
  rw [shl1_div]
  have := Nat.div_add_mod (r / B ^ k) B
  generalize r / B ^ k = R at this ⊢
  generalize shc r c0 k = c
  generalize R / B = q at this
  have hB : B = 18446744073709551616 := rfl
  rw [hB] at this ⊢
  omega

theorem shc_succ (r c0 k : Nat) (hc : c0 ≤ 1) : shc r c0 (k + 1) = dg r k / 2 ^ 63 := by
  have h1 : shc r c0 (k + 1) = (2 * r + c0) / B ^ (k + 1) - 2 * (r / B ^ (k + 1)) := by
    rw [shl1_div]; omega
  have h2 := shl1_div r c0 k
  rw [h1, Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h2]
  have hl := shc_le r c0 k hc
  unfold dg
  have := Nat.div_add_mod (r / B ^ k) B
  generalize r / B ^ k = R at this ⊢
  generalize shc r c0 k = c at hl ⊢
  generalize R / B = q at this
  generalize hd : R % B = d at this
  have hd' : d < B := by rw [← hd]; exact Nat.mod_lt _ Bpos
  have hB : B = 18446744073709551616 := rfl
  rw [hB] at this hd' ⊢
  subst this
  omega

/-- The word code of one shift limb: `(u << 1) + c` and `u >> 63`. -/
theorem shl1_words (d c : Nat) (hd : d < B) (hc : c ≤ 1) :
    BitVec.ofNat 64 d <<< 1 + BitVec.ofNat 64 c = BitVec.ofNat 64 ((2 * d + c) % B) ∧
    BitVec.ofNat 64 d >>> 63 = BitVec.ofNat 64 (d / 2 ^ 63) := by
  have hB : B = 2 ^ 64 := rfl
  rw [hB] at hd ⊢
  constructor
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega)]
    rw [Nat.mod_mod, Nat.pow_one, Nat.mul_comm d 2, Nat.mod_add_mod]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (show d / 2 ^ 63 < 2 ^ 64 by omega)]

/-- The top bit of a doubled number: when `t = 2 r + c0 < B^w`, the carry out of limb `w - 1` is `0`. -/
theorem shl1_lt (r b c0 w : Nat) (hr : r < b) (hb : b < B ^ (w - 1) * 1) (hw : 1 ≤ w) (hc : c0 ≤ 1) :
    2 * r + c0 < B ^ w := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  rw [Nat.pow_succ]
  simp only [Nat.add_sub_cancel, Nat.mul_one] at hb
  have : B ^ v * 2 ≤ B ^ v * B := Nat.mul_le_mul_left _ (by decide)
  omega

/-! ## The long-division step -/

theorem ld_step (a b e : Nat) (hb : 0 < b) :
    a / 2 ^ e % b = (if b ≤ 2 * (a / 2 ^ (e + 1) % b) + a / 2 ^ e % 2
        then 2 * (a / 2 ^ (e + 1) % b) + a / 2 ^ e % 2 - b else 2 * (a / 2 ^ (e + 1) % b) + a / 2 ^ e % 2) ∧
    a / 2 ^ e / b = 2 * (a / 2 ^ (e + 1) / b) +
      (if b ≤ 2 * (a / 2 ^ (e + 1) % b) + a / 2 ^ e % 2 then 1 else 0) := by
  have e1 : a / 2 ^ (e + 1) = a / 2 ^ e / 2 := by rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  rw [e1]
  have hx := Nat.div_add_mod (a / 2 ^ e) 2
  have hp := Nat.div_add_mod (a / 2 ^ e / 2) b
  have hr := Nat.mod_lt (a / 2 ^ e / 2) hb
  generalize a / 2 ^ e = X at hx hp hr ⊢
  generalize X / 2 = p at hx hp hr ⊢
  generalize hq : p / b = q at hp
  generalize p % b = r at hp hr ⊢
  have hbit := Nat.mod_lt X (show 0 < 2 by decide)
  generalize X % 2 = c at hx hbit ⊢
  -- X = 2 p + c = b (2 q) + (2 r + c)
  have hX : X = (2 * r + c) + b * (2 * q) := by
    rw [← hx, ← hp, Nat.mul_add, Nat.mul_left_comm]; omega
  subst hX
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hb]
  by_cases h : b ≤ 2 * r + c
  · rw [ite_eq_left h, ite_eq_left h]
    have e2 : 2 * r + c = (2 * r + c - b) + b * 1 := by omega
    have hlt : 2 * r + c - b < b := by omega
    rw [e2, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hb, Nat.mod_eq_of_lt hlt,
      Nat.div_eq_of_lt hlt]
    omega
  · rw [ite_eq_right h, ite_eq_right h]
    have hlt : 2 * r + c < b := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt]
    omega

/-- Bit `s` of limb `k` is bit `64 k + s` of the number. -/
theorem bit_limb (a k s : Nat) (hs : s < 64) : dg a k / 2 ^ s % 2 = a / 2 ^ (64 * k + s) % 2 := by
  unfold dg
  have e1 : a / 2 ^ (64 * k + s) = a / B ^ k / 2 ^ s := by
    rw [Nat.div_div_eq_div_mul, Nat.pow_add, Nat.pow_mul]
  rw [e1]
  generalize a / B ^ k = A
  have hB : B = 2 ^ s * 2 ^ (64 - s) := by
    show 2 ^ 64 = _; rw [← Nat.pow_add]; congr 1; omega
  rw [hB, Nat.mod_mul_right_div_self]
  have h2 : 2 ^ (64 - s) = 2 * 2 ^ (63 - s) := by
    rw [← Nat.pow_succ']; congr 1; omega
  rw [h2, Nat.mod_mul_right_mod]

/-- The bit extraction on words. -/
theorem bit_word' (d s : Nat) (hd : d < B) (_hs : s < 64) :
    (BitVec.ofNat 64 d >>> s) &&& 1#64 = BitVec.ofNat 64 (d / 2 ^ s % 2) := by
  have hB : B = 2 ^ 64 := rfl
  rw [hB] at hd
  apply BitVec.eq_of_toNat_eq
  have e1 : (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 := rfl
  simp only [BitVec.toNat_and, e1, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hd, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (show d / 2 ^ s % 2 < 2 ^ 64 by omega)]

/-- The quotient word: shifting in one more verdict bit. -/
theorem qw_step (X g m : Nat) (hg : g ≤ 1) : (2 * X + g) % 2 ^ (m + 1) = 2 * (X % 2 ^ m) + g := by
  have e := Nat.div_add_mod X (2 ^ m)
  have hl := Nat.mod_lt X (Nat.pow_pos (show 0 < 2 by decide) : 0 < 2 ^ m)
  have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  generalize X % 2 ^ m = l at e hl ⊢
  generalize X / 2 ^ m = h at e
  have : 2 * X + g = (2 * l + g) + 2 ^ (m + 1) * h := by
    rw [hp, ← e, Nat.mul_add, Nat.mul_assoc]; omega
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem qw_word (q g : Nat) (_h : 2 * q + g < 2 ^ 64) :
    BitVec.ofNat 64 q + BitVec.ofNat 64 q + BitVec.ofNat 64 g = BitVec.ofNat 64 (2 * q + g) := by
  rw [BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat]; congr 1; omega

/-- Digits below `w` of `t + B^w` are those of `t`. -/
theorem dg_add_top (t w k : Nat) (hk : k < w) : dg (t + B ^ w) k = dg t k := by
  unfold dg
  obtain ⟨d, rfl⟩ : ∃ d, w = k + d + 1 := ⟨w - k - 1, by omega⟩
  have : t + B ^ (k + d + 1) = t + (B ^ d * B) * B ^ k := by
    rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]; ring
  rw [this, Nat.add_mul_div_right _ _ (pow_pos' _), Nat.add_mul_mod_self_right]

/-- The final borrow of `(t + B^w) - b` over `w` limbs is the comparison `t < b`. -/
theorem bor_top (t b w : Nat) (ht : t < B ^ w) (hb : b < B ^ w) :
    bor (t + B ^ w) b w = if t < b then 1 else 0 := by
  unfold bor
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hb]

theorem dg_sub_top (t b w k : Nat) (hbt : b ≤ t) (hk : k < w) : dg (t + B ^ w - b) k = dg (t - b) k := by
  rw [show t + B ^ w - b = (t - b) + B ^ w by omega, dg_add_top _ _ _ hk]

/-- The quotient's digit `k` from the dividend's top part. -/
theorem div_digit (a b k : Nat) : dg (a / b) k = a / 2 ^ (64 * k) / b % B := by
  unfold dg
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm b, Nat.pow_mul]

end ConPanqueque.T.Big
