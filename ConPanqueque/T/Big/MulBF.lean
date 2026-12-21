import ConPanqueque.T.Big.MulMath

/-!
# The multiply-accumulate without carry compares

`mulaccP` once took the carries of `a * b + r + c` with `x <+ y` compares, which the compiler turns into branches;
on random limbs they mispredict about once per limb product. Here the 32-bit split is regrouped so the low and
high words of `a * b` need no carry at all (`mid = p10 + p00 / 2^32` and `m1 = mid % 2^32 + p01` cannot wrap), and
the two carries of adding `r` and `c` come from the top bits: `carryW x y (x + y)` is the carry out of `x + y`.
-/

namespace ConPanqueque.T.Big.MulBF

open ConPanqueque.T.Big

/-- The carry out of `x + y` from the top bits of `x`, `y` and the sum `s`. -/
def carryW (x y s : BitVec 64) : BitVec 64 :=
  ((x &&& y) ||| ((x ||| y) &&& (s ^^^ 18446744073709551615#64))) >>> 63

theorem shr63 (x : BitVec 64) : (x >>> 63).toNat = if x.msb then 1 else 0 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.msb_eq_decide]
  have := x.isLt
  by_cases h : 9223372036854775808 ≤ x.toNat
  · simp [h]; omega
  · simp [h]; omega

theorem carryW_toNat (x y : BitVec 64) : (carryW x y (x + y)).toNat = (x.toNat + y.toNat) / 2 ^ 64 := by
  unfold carryW
  rw [shr63]
  simp only [BitVec.msb_or, BitVec.msb_and, BitVec.msb_xor]
  have hk : (18446744073709551615#64).msb = true := by decide
  rw [hk]
  simp only [BitVec.msb_eq_decide, BitVec.toNat_add]
  have hx := x.isLt
  have hy := y.isLt
  clear hk
  simp only [show 2 ^ (64 - 1) = 9223372036854775808 from rfl, show 2 ^ 64 = 18446744073709551616 from rfl] at *
  by_cases h1 : 9223372036854775808 ≤ x.toNat <;> by_cases h2 : 9223372036854775808 ≤ y.toNat <;>
    by_cases h3 : 9223372036854775808 ≤ (x.toNat + y.toNat) % 18446744073709551616 <;>
    simp [h1, h2, h3] <;> omega

theorem half_mul_le (x y : Nat) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : x * y ≤ 18446744065119617025 :=
  Nat.le_trans (Nat.mul_le_mul (Nat.le_pred_of_lt hx) (Nat.le_pred_of_lt hy)) (by decide)

/-- The multiply-accumulate words, branch-free. -/
theorem mulwB (a b r c : Nat) (ha : a < B) (hb : b < B) (hr : r < B) (hc : c < B) :
    let A := BitVec.ofNat 64 a
    let Bb := BitVec.ofNat 64 b
    let a0 := A &&& 0xffffffff
    let a1 := A >>> 32
    let b0 := Bb &&& 0xffffffff
    let b1 := Bb >>> 32
    let p00 := a0 * b0
    let p01 := a0 * b1
    let p10 := a1 * b0
    let p11 := a1 * b1
    let mid := p10 + (p00 >>> 32)
    let m1 := (mid &&& 0xffffffff) + p01
    let lo1 := (m1 <<< 32) + (p00 &&& 0xffffffff)
    let hi1 := p11 + (mid >>> 32) + (m1 >>> 32)
    let lo2 := lo1 + BitVec.ofNat 64 r
    let c2 := carryW lo1 (BitVec.ofNat 64 r) lo2
    let lo3 := lo2 + BitVec.ofNat 64 c
    let c3 := carryW lo2 (BitVec.ofNat 64 c) lo3
    let hi3 := hi1 + c2 + c3
    lo3 = BitVec.ofNat 64 ((a * b + r + c) % B) ∧ hi3 = BitVec.ofNat 64 ((a * b + r + c) / B) := by
  intro A Bb a0 a1 b0 b1 p00 p01 p10 p11 mid m1 lo1 hi1 lo2 c2 lo3 c3 hi3
  have hB : B = 2 ^ 64 := rfl
  rw [hB] at ha hb hr hc ⊢
  have ea0 : a0.toNat = a % 2 ^ 32 := toNat_lo32 a ha
  have ea1 : a1.toNat = a / 2 ^ 32 := toNat_hi32 a ha
  have eb0 : b0.toNat = b % 2 ^ 32 := toNat_lo32 b hb
  have eb1 : b1.toNat = b / 2 ^ 32 := toNat_hi32 b hb
  have la0 : a % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have lb0 : b % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have la1 : a / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (by omega)
  have lb1 : b / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (by omega)
  have e00 : p00.toNat = a % 2 ^ 32 * (b % 2 ^ 32) := by
    simp only [p00, BitVec.toNat_mul, ea0, eb0]; exact Nat.mod_eq_of_lt (half_mul_lt _ _ la0 lb0)
  have e01 : p01.toNat = a % 2 ^ 32 * (b / 2 ^ 32) := by
    simp only [p01, BitVec.toNat_mul, ea0, eb1]; exact Nat.mod_eq_of_lt (half_mul_lt _ _ la0 lb1)
  have e10 : p10.toNat = a / 2 ^ 32 * (b % 2 ^ 32) := by
    simp only [p10, BitVec.toNat_mul, ea1, eb0]; exact Nat.mod_eq_of_lt (half_mul_lt _ _ la1 lb0)
  have e11 : p11.toNat = a / 2 ^ 32 * (b / 2 ^ 32) := by
    simp only [p11, BitVec.toNat_mul, ea1, eb1]; exact Nat.mod_eq_of_lt (half_mul_lt _ _ la1 lb1)
  have hab := mul_halves a b
  have l00 := half_mul_le _ _ la0 lb0
  have l01 := half_mul_le _ _ la0 lb1
  have l10 := half_mul_le _ _ la1 lb0
  have l11 := half_mul_le _ _ la1 lb1
  generalize hABd : a * b = AB at hab
  generalize a % 2 ^ 32 * (b % 2 ^ 32) = P00 at *
  generalize a % 2 ^ 32 * (b / 2 ^ 32) = P01 at *
  generalize a / 2 ^ 32 * (b % 2 ^ 32) = P10 at *
  generalize a / 2 ^ 32 * (b / 2 ^ 32) = P11 at *
  have esr : ∀ x : BitVec 64, (x >>> 32).toNat = x.toNat / 2 ^ 32 := fun x => by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have eand : ∀ x : BitVec 64, (x &&& 0xffffffff).toNat = x.toNat % 2 ^ 32 := fun x => by
    rw [BitVec.toNat_and]
    have : (0xffffffff : BitVec 64).toNat = 2 ^ 32 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
  have esl : ∀ x : BitVec 64, (x <<< 32).toNat = x.toNat * 2 ^ 32 % 2 ^ 64 := fun x => by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have emid : mid.toNat = P10 + P00 / 2 ^ 32 := by
    simp only [mid, BitVec.toNat_add, e10, esr, e00]; omega
  have em1 : m1.toNat = (P10 + P00 / 2 ^ 32) % 2 ^ 32 + P01 := by
    simp only [m1, BitVec.toNat_add, eand, emid, e01]; omega
  have elo1 : lo1.toNat = ((P10 + P00 / 2 ^ 32) % 2 ^ 32 + P01) * 2 ^ 32 % 2 ^ 64 + P00 % 2 ^ 32 := by
    simp only [lo1, BitVec.toNat_add, esl, em1, eand, e00]; omega
  have ehi1 : hi1.toNat = P11 + (P10 + P00 / 2 ^ 32) / 2 ^ 32 + ((P10 + P00 / 2 ^ 32) % 2 ^ 32 + P01) / 2 ^ 32 := by
    simp only [hi1, BitVec.toNat_add, e11, esr, emid, em1]; omega
  have hAB : AB = 2 ^ 64 * hi1.toNat + lo1.toNat := by rw [ehi1, elo1]; omega
  have hlo1 := lo1.isLt
  have el2 : lo2.toNat = (lo1.toNat + r) % 2 ^ 64 := by
    simp only [lo2, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr]
  have el3 : lo3.toNat = (lo2.toNat + c) % 2 ^ 64 := by
    simp only [lo3, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  have ec2 : c2.toNat = (lo1.toNat + r) / 2 ^ 64 := by
    simp only [c2, lo2, carryW_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr]
  have ec3 : c3.toNat = (lo2.toNat + c) / 2 ^ 64 := by
    simp only [c3, lo3, carryW_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  have hab2 : AB ≤ 340282366920938463426481119284349108225 := by
    rw [← hABd]; exact Nat.le_trans (Nat.mul_le_mul (Nat.le_pred_of_lt ha) (Nat.le_pred_of_lt hb)) (by decide)
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [el3, el2, BitVec.toNat_ofNat]; omega
  · apply BitVec.eq_of_toNat_eq
    simp only [hi3, BitVec.toNat_add, ec2, ec3, el2, BitVec.toNat_ofNat]
    omega
end ConPanqueque.T.Big.MulBF
