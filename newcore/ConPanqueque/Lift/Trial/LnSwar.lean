import ConPanqueque.Lift.Trial.LnTxt
import ConPanqueque.Lift.Trial.NodeOk

/-!
# Trial: reading the text eight bytes at a time

* `byt`, `Bt`: the bytes of the memory; `W8`: eight bytes as a number; **`wnd`**: two aligned words shifted together are the eight bytes at any address;
* **`mk_bytes`**: the mask that finds the first byte that is no digit; **`val2`**, **`val3`**: the value of up to eight digits by three multiplications.
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front
open ConLeche.Json

variable {σ : Type}

/-! ### Bytes -/

/-- The byte at an address. -/
def byt (m : W → W) (q : W) : Nat := (m (align8 q)).toNat / 256 ^ (q.toNat % 8) % 256

/-- The bytes from `p`. -/
def Bt (m : W → W) (p : W) (k : Nat) : Nat := byt m (p + nw k)

theorem Bt_lt (m : W → W) (p : W) (k : Nat) : Bt m p k < 256 := Nat.mod_lt _ (by decide)

/-- Eight bytes, the first the lowest. -/
def W8 (B : Nat → Nat) (d : Nat) : Nat := B d + 256 * B (d + 1) + 65536 * B (d + 2) + 16777216 * B (d + 3) + 4294967296 * B (d + 4) + 1099511627776 * B (d + 5) + 281474976710656 * B (d + 6) + 72057594037927936 * B (d + 7)

theorem off_nat {p : W} {k : Nat} (h : p.toNat + k < 2 ^ 64) : (p + nw k).toNat = p.toNat + k := by
  unfold nw; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem ld8_bt {C : Ctx} (m : W → W) {p : W} {k : Nat} (hd : C.dom (align8 (p + nw k)) = true) : ld8 C m (p + nw k) = some (nw (Bt m p k)) := by
  rw [ld8_eq, ite_eq_left hd]; rfl

/-- The aligned address below, in the program's terms. -/
theorem al_eq (q : W) : q &&& 18446744073709551608 = align8 q := by
  apply BitVec.eq_of_toNat_eq
  rw [align8_toNat, BitVec.toNat_and, show (18446744073709551608 : W).toNat = (2 ^ 61 - 1) * 2 ^ 3 from rfl]
  have h2 : q.toNat &&& ((2 ^ 61 - 1) * 2 ^ 3) = (q.toNat / 2 ^ 3 % 2 ^ 61) * 2 ^ 3 := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases h : 3 ≤ i
    · simp only [h, decide_true, Bool.true_and]
      rw [show i - 3 + 3 = i by omega]
      exact Bool.and_comm ..
    · simp only [h, decide_false, Bool.false_and, Bool.and_false]
  rw [h2]
  have := q.isLt
  omega

theorem sh_nat (q : W) : ((q &&& 7) <<< (3 : Nat)).toNat = 8 * (q.toNat % 8) := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, show (7 : W).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]; omega

theorem sh_nat' (q : W) : (63 ^^^ (q &&& 7) <<< (3 : Nat)).toNat = 63 - 8 * (q.toNat % 8) := by
  rw [BitVec.toNat_xor, sh_nat, show (63 : W).toNat = 63 from rfl]
  have : q.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize q.toNat % 8 = r at *
  revert r; decide

/-- Two parts of a word. -/
theorem or_parts {x y : Nat} (k : Nat) (h : x < 2 ^ k) : x ||| y * 2 ^ k = x + y * 2 ^ k := by
  rw [Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt h, Nat.add_comm]

/-- **The window**: the eight bytes at `p + d + o`, from the two aligned words around them. -/
theorem wnd {m : W → W} {p : W} {d o : Nat} (h : p.toNat + d + o + 16 < 2 ^ 64) (ho : o % 8 = 0) {x y : W} (hx : x = m (align8 (p + nw d) + nw o)) (hy : y = m (align8 (p + nw d) + nw (o + 8))) :
    (x >>> ((p + nw d &&& 7) <<< (3 : Nat)).toNat ||| y <<< (1 : Nat) <<< (63 ^^^ (p + nw d &&& 7) <<< (3 : Nat)).toNat).toNat = W8 (Bt m p) (d + o) := by
  have hq := off_nat (p := p) (k := d) (by omega)
  have ha := align8_toNat (p + nw d)
  rw [sh_nat, sh_nat']
  have b : ∀ k, k < 8 → Bt m p (d + o + k) = (if (p + nw d).toNat % 8 + k < 8 then x.toNat / 256 ^ ((p + nw d).toNat % 8 + k) % 256 else y.toNat / 256 ^ ((p + nw d).toNat % 8 + k - 8) % 256) := fun k hk => by
    have hk' := off_nat (p := p) (k := d + o + k) (by omega)
    have ha' := align8_toNat (p + nw (d + o + k))
    unfold Bt byt
    split
    · have e : align8 (p + nw (d + o + k)) = align8 (p + nw d) + nw o := BitVec.eq_of_toNat_eq (by rw [off_nat (by omega)]; omega)
      rw [e, ← hx, show (p + nw (d + o + k)).toNat % 8 = (p + nw d).toNat % 8 + k by omega]
    · have e : align8 (p + nw (d + o + k)) = align8 (p + nw d) + nw (o + 8) := BitVec.eq_of_toNat_eq (by rw [off_nat (by omega)]; omega)
      rw [e, ← hy, show (p + nw (d + o + k)).toNat % 8 = (p + nw d).toNat % 8 + k - 8 by omega]
  have b0 := b 0 (by decide); have b1 := b 1 (by decide); have b2 := b 2 (by decide); have b3 := b 3 (by decide)
  have b4 := b 4 (by decide); have b5 := b 5 (by decide); have b6 := b 6 (by decide); have b7 := b 7 (by decide)
  clear b
  rw [Nat.add_zero] at b0
  unfold W8
  rw [b0, b1, b2, b3, b4, b5, b6, b7]
  clear b0 b1 b2 b3 b4 b5 b6 b7 hx hy hq ha
  have hr : (p + nw d).toNat % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize (p + nw d).toNat % 8 = r at *
  have hx := x.isLt; have hy := y.isLt
  rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  generalize x.toNat = u at *
  generalize y.toNat = v at *
  have key : ∀ (r : Nat), r < 8 → u / 2 ^ (8 * r) ||| v * 2 ^ 1 % 2 ^ 64 * 2 ^ (63 - 8 * r) % 2 ^ 64 = u / 2 ^ (8 * r) + v * 2 ^ 1 % 2 ^ 64 * 2 ^ (63 - 8 * r) % 2 ^ 64 := fun r hr => by
    have h1 : u / 2 ^ (8 * r) < 2 ^ (64 - 8 * r) := Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, show 8 * r + (64 - 8 * r) = 64 by omega]; exact hx)
    have h2 : v * 2 ^ 1 % 2 ^ 64 * 2 ^ (63 - 8 * r) % 2 ^ 64 = v % 2 ^ (8 * r) * 2 ^ (64 - 8 * r) := by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reduceMul, Nat.reduceSub, Nat.reducePow] <;> omega
    rw [h2, or_parts _ h1]
  rw [key r hr]
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reduceMul, Nat.reduceSub, Nat.reducePow, Nat.reduceAdd, Nat.reduceLT, ite_true, ite_false] <;> omega

/-! ### Fixed texts -/

/-- The bytes at `d` are `l`. -/
def Ats (B : Nat → Nat) (d : Nat) (l : List UInt8) : Prop := ∀ i (h : i < l.length), B (d + i) = l[i].toNat

theorem Ats.nil (B : Nat → Nat) (d : Nat) : Ats B d [] := fun i h => absurd h (Nat.not_lt_zero i)

theorem Ats.app {B : Nat → Nat} {d : Nat} {l l' : List UInt8} (h : Ats B d l) (h' : Ats B (d + l.length) l') : Ats B d (l ++ l') := fun i hi => by
  rw [List.getElem_append]
  split
  · next q => exact h i q
  · next q =>
    have := h' (i - l.length) (by rw [List.length_append] at hi; omega)
    rw [← this]; exact congrArg B (by omega)

theorem Ats.one {B : Nat → Nat} {d : Nat} {c : UInt8} (h : B d = c.toNat) : Ats B d [c] := fun i hi => by
  obtain rfl : i = 0 := by simpa using hi
  exact h

/-- The low bytes under a mask. -/
theorem msk_nat (x : W) (i w : Nat) {c : W} (hc : c.toNat = (2 ^ w - 1) * 2 ^ i) : (x &&& c).toNat = x.toNat / 2 ^ i % 2 ^ w * 2 ^ i := by
  rw [BitVec.toNat_and, hc]
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h : i ≤ j
  · simp only [h, decide_true, Bool.true_and]
    rw [show j - i + i = j by omega]
    exact Bool.and_comm ..
  · simp only [h, decide_false, Bool.false_and, Bool.and_false]

/-- A word split at a byte: the end of one window and the beginning of the next. -/
theorem join {x y : W} {B : Nat → Nat} (hB : ∀ k, B k < 256) {d : Nat} (hx : x.toNat = W8 B d) (hy : y.toNat = W8 B (d + 8)) {i j k : Nat} (hk : 0 < k ∧ k < 8) (hi : i = 8 * k) (hj : j = 64 - 8 * k) :
    (x >>> i ||| y <<< j).toNat = W8 B (d + k) := by
  subst hi hj
  rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hx' := x.isLt; have hy' := y.isLt
  have h1 : x.toNat / 2 ^ (8 * k) < 2 ^ (64 - 8 * k) := Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, show 8 * k + (64 - 8 * k) = 64 by omega]; exact hx')
  have h2 : y.toNat * 2 ^ (64 - 8 * k) % 2 ^ 64 = y.toNat % 2 ^ (8 * k) * 2 ^ (64 - 8 * k) := by
    have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reduceMul, Nat.reduceSub, Nat.reducePow] <;> omega
  rw [h2, or_parts _ h1, hx, hy]
  have a0 := hB d; have a1 := hB (d + 1); have a2 := hB (d + 2); have a3 := hB (d + 3); have a4 := hB (d + 4); have a5 := hB (d + 5); have a6 := hB (d + 6); have a7 := hB (d + 7)
  have c0 := hB (d + 8); have c1 := hB (d + 9); have c2 := hB (d + 10); have c3 := hB (d + 11); have c4 := hB (d + 12); have c5 := hB (d + 13); have c6 := hB (d + 14); have c7 := hB (d + 15)
  unfold W8
  have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reduceMul, Nat.reduceSub, Nat.reducePow, Nat.add_assoc, Nat.reduceAdd] at * <;> omega

/-! ### Digits -/

/-- One byte of a bitwise operation. -/
theorem xor_step {b r s c : Nat} (hb : b < 256) (hc : c < 256) : (b + 256 * r) ^^^ (c + 256 * s) = (b ^^^ c) + 256 * (r ^^^ s) := by
  have h1 := Nat.mod_add_div ((b + 256 * r) ^^^ (c + 256 * s)) (2 ^ 8)
  rw [Nat.xor_mod_two_pow, Nat.xor_div_two_pow] at h1
  rw [← h1, show (b + 256 * r) % 2 ^ 8 = b by omega, show (c + 256 * s) % 2 ^ 8 = c by omega, show (b + 256 * r) / 2 ^ 8 = r by omega, show (c + 256 * s) / 2 ^ 8 = s by omega]

theorem and_step {b r s c : Nat} (hb : b < 256) (hc : c < 256) : (b + 256 * r) &&& (c + 256 * s) = (b &&& c) + 256 * (r &&& s) := by
  have h1 := Nat.mod_add_div ((b + 256 * r) &&& (c + 256 * s)) (2 ^ 8)
  rw [Nat.and_mod_two_pow, Nat.and_div_two_pow] at h1
  rw [← h1, show (b + 256 * r) % 2 ^ 8 = b by omega, show (c + 256 * s) % 2 ^ 8 = c by omega, show (b + 256 * r) / 2 ^ 8 = r by omega, show (c + 256 * s) / 2 ^ 8 = s by omega]

theorem or_step {b r s c : Nat} (hb : b < 256) (hc : c < 256) : (b + 256 * r) ||| (c + 256 * s) = (b ||| c) + 256 * (r ||| s) := by
  have h1 := Nat.mod_add_div ((b + 256 * r) ||| (c + 256 * s)) (2 ^ 8)
  rw [Nat.or_mod_two_pow, Nat.or_div_two_pow] at h1
  rw [← h1, show (b + 256 * r) % 2 ^ 8 = b by omega, show (c + 256 * s) % 2 ^ 8 = c by omega, show (b + 256 * r) / 2 ^ 8 = r by omega, show (c + 256 * s) / 2 ^ 8 = s by omega]

/-- The bytes of a window with `'0'` taken off. -/
def dg (B : Nat → Nat) (k : Nat) : Nat := B k ^^^ 48

theorem dg_lt {B : Nat → Nat} (hB : ∀ k, B k < 256) (k : Nat) : dg B k < 256 := Nat.xor_lt_two_pow (n := 8) (hB k) (by decide)

set_option maxRecDepth 8000 in
theorem dg_dig : ∀ b, b < 256 → ((b ^^^ 48) ≤ 9 → 48 ≤ b ∧ b ≤ 57 ∧ b ^^^ 48 = b - 48) := by decide

theorem xor_win {x : W} {B : Nat → Nat} (hB : ∀ k, B k < 256) {d : Nat} (hx : x.toNat = W8 B d) : (x ^^^ 3472328296227680304).toNat = W8 (dg B) d := by
  rw [BitVec.toNat_xor, hx, show (3472328296227680304 : W).toNat = 48 + 256 * (48 + 256 * (48 + 256 * (48 + 256 * (48 + 256 * (48 + 256 * (48 + 256 * (48 + 256 * 0))))))) from rfl]
  have e : ∀ F : Nat → Nat, W8 F d = F d + 256 * (F (d + 1) + 256 * (F (d + 2) + 256 * (F (d + 3) + 256 * (F (d + 4) + 256 * (F (d + 5) + 256 * (F (d + 6) + 256 * (F (d + 7) + 256 * 0))))))) := fun F => by unfold W8; omega
  rw [e, e]
  have h48 : (48 : Nat) < 256 := by decide
  rw [xor_step (hB _) h48, xor_step (hB _) h48, xor_step (hB _) h48, xor_step (hB _) h48, xor_step (hB _) h48, xor_step (hB _) h48, xor_step (hB _) h48, xor_step (hB _) h48]
  rfl

/-- The mask on a part of the word: `c` holds the sixes, `f` the high halves. -/
def mkn (N r c f : Nat) : Nat := ((r + c) % N ||| r) &&& f

theorem mkn_le (N r c f : Nat) : mkn N r c f ≤ f := Nat.and_le_right

set_option maxRecDepth 8000 in
theorem mk_byte0 : ∀ v, v < 256 → ((((v + 6) % 256) ||| v) &&& 240 = 0 ↔ v ≤ 9) := by decide

/-- One byte of the mask. -/
theorem mk_step {N v r c f : Nat} (_hN : 0 < N) (hv : v < 256) : ∃ μ r', mkn (256 * N) (v + 256 * r) (6 + 256 * c) (240 + 256 * f) = μ + 256 * r' ∧ μ < 256 ∧ (μ = 0 ↔ v ≤ 9) ∧ (v ≤ 9 → r' = mkn N r c f) := by
  have e : (v + 256 * r + (6 + 256 * c)) % (256 * N) = (v + 6) % 256 + 256 * ((r + c + (v + 6) / 256) % N) := by
    rw [Nat.mod_mul]
    rw [show (v + 256 * r + (6 + 256 * c)) % 256 = (v + 6) % 256 by omega, show (v + 256 * r + (6 + 256 * c)) / 256 = r + c + (v + 6) / 256 by omega]
  unfold mkn
  rw [e, or_step (Nat.mod_lt _ (by decide)) hv, and_step (Nat.or_lt_two_pow (n := 8) (Nat.mod_lt _ (by decide)) hv) (by decide)]
  refine ⟨_, _, rfl, Nat.lt_of_le_of_lt Nat.and_le_right (by decide), mk_byte0 v hv, fun h => ?_⟩
  rw [show (v + 6) / 256 = 0 by omega, Nat.add_zero]

/-- **The mask**, byte by byte, up to the first byte that is no digit. -/
theorem mk_bytes {a : W} {F : Nat → Nat} (hF : ∀ k, F k < 256) {d : Nat} (ha : a.toNat = W8 F d) :
    ∃ u0 u1 u2 u3 u4 u5 u6 u7 r0 r1 r2 r3 r4 r5 r6, ((a + 434041037028460038 ||| a) &&& 17361641481138401520).toNat = u0 + 256 * r0 ∧ u0 < 256 ∧ (u0 = 0 ↔ F d ≤ 9) ∧
      (F d ≤ 9 → r0 = u1 + 256 * r1 ∧ u1 < 256 ∧ (u1 = 0 ↔ F (d + 1) ≤ 9) ∧
      (F (d + 1) ≤ 9 → r1 = u2 + 256 * r2 ∧ u2 < 256 ∧ (u2 = 0 ↔ F (d + 2) ≤ 9) ∧
      (F (d + 2) ≤ 9 → r2 = u3 + 256 * r3 ∧ u3 < 256 ∧ (u3 = 0 ↔ F (d + 3) ≤ 9) ∧
      (F (d + 3) ≤ 9 → r3 = u4 + 256 * r4 ∧ u4 < 256 ∧ (u4 = 0 ↔ F (d + 4) ≤ 9) ∧
      (F (d + 4) ≤ 9 → r4 = u5 + 256 * r5 ∧ u5 < 256 ∧ (u5 = 0 ↔ F (d + 5) ≤ 9) ∧
      (F (d + 5) ≤ 9 → r5 = u6 + 256 * r6 ∧ u6 < 256 ∧ (u6 = 0 ↔ F (d + 6) ≤ 9) ∧
      (F (d + 6) ≤ 9 → r6 = u7 ∧ u7 < 256 ∧ (u7 = 0 ↔ F (d + 7) ≤ 9)))))))) := by
  have e : ((a + 434041037028460038 ||| a) &&& 17361641481138401520).toNat = mkn (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * 1)))))))) (F d + 256 * (F (d + 1) + 256 * (F (d + 2) + 256 * (F (d + 3) + 256 * (F (d + 4) + 256 * (F (d + 5) + 256 * (F (d + 6) + 256 * (F (d + 7) + 256 * 0)))))))) (6 + 256 * (6 + 256 * (6 + 256 * (6 + 256 * (6 + 256 * (6 + 256 * (6 + 256 * (6 + 256 * 0)))))))) (240 + 256 * (240 + 256 * (240 + 256 * (240 + 256 * (240 + 256 * (240 + 256 * (240 + 256 * (240 + 256 * 0)))))))) := by
    rw [BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_add, ha]
    have : W8 F d = (F d + 256 * (F (d + 1) + 256 * (F (d + 2) + 256 * (F (d + 3) + 256 * (F (d + 4) + 256 * (F (d + 5) + 256 * (F (d + 6) + 256 * (F (d + 7) + 256 * 0)))))))) := by unfold W8; omega
    rw [this]; rfl
  rw [e]; clear e
  obtain ⟨m0, r0, e0, l0, i0, n0⟩ := mk_step (N := (256 * (256 * (256 * (256 * (256 * (256 * (256 * 1)))))))) (v := F d) (r := (F (d + 1) + 256 * (F (d + 2) + 256 * (F (d + 3) + 256 * (F (d + 4) + 256 * (F (d + 5) + 256 * (F (d + 6) + 256 * (F (d + 7) + 256 * 0)))))))) (c := (6 + 256 * (6 + 256 * (6 + 256 * (6 + 256 * (6 + 256 * (6 + 256 * (6 + 256 * 0)))))))) (f := (240 + 256 * (240 + 256 * (240 + 256 * (240 + 256 * (240 + 256 * (240 + 256 * (240 + 256 * 0)))))))) (by decide) (hF _)
  obtain ⟨m1, r1, e1, l1, i1, n1⟩ := mk_step (N := (256 * (256 * (256 * (256 * (256 * (256 * 1))))))) (v := F (d + 1)) (r := (F (d + 2) + 256 * (F (d + 3) + 256 * (F (d + 4) + 256 * (F (d + 5) + 256 * (F (d + 6) + 256 * (F (d + 7) + 256 * 0))))))) (c := (6 + 256 * (6 + 256 * (6 + 256 * (6 + 256 * (6 + 256 * (6 + 256 * 0))))))) (f := (240 + 256 * (240 + 256 * (240 + 256 * (240 + 256 * (240 + 256 * (240 + 256 * 0))))))) (by decide) (hF _)
  obtain ⟨m2, r2, e2, l2, i2, n2⟩ := mk_step (N := (256 * (256 * (256 * (256 * (256 * 1)))))) (v := F (d + 2)) (r := (F (d + 3) + 256 * (F (d + 4) + 256 * (F (d + 5) + 256 * (F (d + 6) + 256 * (F (d + 7) + 256 * 0)))))) (c := (6 + 256 * (6 + 256 * (6 + 256 * (6 + 256 * (6 + 256 * 0)))))) (f := (240 + 256 * (240 + 256 * (240 + 256 * (240 + 256 * (240 + 256 * 0)))))) (by decide) (hF _)
  obtain ⟨m3, r3, e3, l3, i3, n3⟩ := mk_step (N := (256 * (256 * (256 * (256 * 1))))) (v := F (d + 3)) (r := (F (d + 4) + 256 * (F (d + 5) + 256 * (F (d + 6) + 256 * (F (d + 7) + 256 * 0))))) (c := (6 + 256 * (6 + 256 * (6 + 256 * (6 + 256 * 0))))) (f := (240 + 256 * (240 + 256 * (240 + 256 * (240 + 256 * 0))))) (by decide) (hF _)
  obtain ⟨m4, r4, e4, l4, i4, n4⟩ := mk_step (N := (256 * (256 * (256 * 1)))) (v := F (d + 4)) (r := (F (d + 5) + 256 * (F (d + 6) + 256 * (F (d + 7) + 256 * 0)))) (c := (6 + 256 * (6 + 256 * (6 + 256 * 0)))) (f := (240 + 256 * (240 + 256 * (240 + 256 * 0)))) (by decide) (hF _)
  obtain ⟨m5, r5, e5, l5, i5, n5⟩ := mk_step (N := (256 * (256 * 1))) (v := F (d + 5)) (r := (F (d + 6) + 256 * (F (d + 7) + 256 * 0))) (c := (6 + 256 * (6 + 256 * 0))) (f := (240 + 256 * (240 + 256 * 0))) (by decide) (hF _)
  obtain ⟨m6, r6, e6, l6, i6, n6⟩ := mk_step (N := (256 * 1)) (v := F (d + 6)) (r := (F (d + 7) + 256 * 0)) (c := (6 + 256 * 0)) (f := (240 + 256 * 0)) (by decide) (hF _)
  obtain ⟨m7, r7, e7, l7, i7, n7⟩ := mk_step (N := 1) (v := F (d + 7)) (r := 0) (c := 0) (f := 0) (by decide) (hF _)
  have z : r7 = 0 := by
    have h1 := mkn_le (256 * 1) (F (d + 7) + 256 * 0) (6 + 256 * 0) (240 + 256 * 0)
    rw [e7] at h1; omega
  exact ⟨m0, m1, m2, m3, m4, m5, m6, m7, r0, r1, r2, r3, r4, r5, r6, ⟨e0, l0, i0, fun h0 => ⟨(n0 h0).trans e1, l1, i1, fun h1 => ⟨(n1 h1).trans e2, l2, i2, fun h2 => ⟨(n2 h2).trans e3, l3, i3, fun h3 => ⟨(n3 h3).trans e4, l4, i4, fun h4 => ⟨(n4 h4).trans e5, l5, i5, fun h5 => ⟨(n5 h5).trans e6, l6, i6, fun h6 => ⟨((n6 h6).trans e7).trans (by rw [z, Nat.mul_zero, Nat.add_zero]), l7, i7⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-! ### The value -/

theorem and_stepK (k : Nat) {b r s c : Nat} (hb : b < 2 ^ k) (hc : c < 2 ^ k) : (b + 2 ^ k * r) &&& (c + 2 ^ k * s) = (b &&& c) + 2 ^ k * (r &&& s) := by
  have h1 := Nat.mod_add_div ((b + 2 ^ k * r) &&& (c + 2 ^ k * s)) (2 ^ k)
  have p : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [Nat.and_mod_two_pow, Nat.and_div_two_pow, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc, Nat.add_mul_div_left _ _ p, Nat.add_mul_div_left _ _ p,
    Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hc, Nat.zero_add, Nat.zero_add] at h1
  exact h1.symm

theorem and00FF {y : W} {p0 q0 p1 q1 p2 q2 p3 q3 : Nat} (hy : y.toNat = p0 + 256 * (q0 + 256 * (p1 + 256 * (q1 + 256 * (p2 + 256 * (q2 + 256 * (p3 + 256 * (q3 + 256 * 0))))))))
    (h : p0 < 256 ∧ q0 < 256 ∧ p1 < 256 ∧ q1 < 256 ∧ p2 < 256 ∧ q2 < 256 ∧ p3 < 256 ∧ q3 < 256) : (y &&& 71777214294589695).toNat = p0 + 65536 * p1 + 4294967296 * p2 + 281474976710656 * p3 := by
  have f : ∀ z, z < 256 → z &&& 255 = z := fun z hz => by rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_eq_of_lt hz
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  rw [BitVec.toNat_and, hy, show (71777214294589695 : W).toNat = 255 + 256 * (0 + 256 * (255 + 256 * (0 + 256 * (255 + 256 * (0 + 256 * (255 + 256 * (0 + 256 * 0))))))) from rfl]
  have z2 : (255 : Nat) < 256 := by decide
  have z0 : (0 : Nat) < 256 := by decide
  rw [and_step h0 z2, and_step h1 z0, and_step h2 z2, and_step h3 z0, and_step h4 z2, and_step h5 z0, and_step h6 z2, and_step h7 z0, f _ h0, f _ h2, f _ h4, f _ h6]
  simp only [Nat.and_zero]; omega

theorem and0000FFFF {y : W} {p0 q0 p1 q1 : Nat} (hy : y.toNat = p0 + 2 ^ 16 * (q0 + 2 ^ 16 * (p1 + 2 ^ 16 * (q1 + 2 ^ 16 * 0)))) (h : p0 < 2 ^ 16 ∧ q0 < 2 ^ 16 ∧ p1 < 2 ^ 16 ∧ q1 < 2 ^ 16) :
    (y &&& 281470681808895).toNat = p0 + 4294967296 * p1 := by
  have f : ∀ z, z < 2 ^ 16 → z &&& 65535 = z := fun z hz => by rw [show (65535 : Nat) = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_eq_of_lt hz
  obtain ⟨h0, h1, h2, h3⟩ := h
  rw [BitVec.toNat_and, hy, show (281470681808895 : W).toNat = 65535 + 2 ^ 16 * (0 + 2 ^ 16 * (65535 + 2 ^ 16 * (0 + 2 ^ 16 * 0))) from rfl]
  rw [and_stepK 16 h0 (by decide), and_stepK 16 h1 (by decide), and_stepK 16 h2 (by decide), and_stepK 16 h3 (by decide), f _ h0, f _ h2]
  simp only [Nat.and_zero]; omega

theorem shr_nat (y : W) (k : Nat) : (y >>> k).toNat = y.toNat / 2 ^ k := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
theorem shl_nat (y : W) (k : Nat) : (y <<< k).toNat = y.toNat * 2 ^ k % 2 ^ 64 := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

/-- A product of words whose value is known up to a multiple of `2 ^ 64`. -/
theorem mul_low {x c : W} {l h : Nat} (e : x.toNat * c.toNat = l + 2 ^ 64 * h) (hl : l < 2 ^ 64) : (x * c).toNat = l := by
  rw [BitVec.toNat_mul, e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]

theorem shr_low {y : W} {k l h : Nat} (e : y.toNat = l + 2 ^ k * h) (hl : l < 2 ^ k) : (y >>> k).toNat = h := by
  rw [shr_nat, e, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hl, Nat.zero_add]

/-- The products as numbers, in the pairs and in the fours. -/
theorem prod_pairs {p0 p1 p2 p3 : Nat} : (p0 + 65536 * p1 + 4294967296 * p2 + 281474976710656 * p3) * 6553601 =
    (p0 + 65536 * (100 * p0 + p1) + 4294967296 * (100 * p1 + p2) + 281474976710656 * (100 * p2 + p3)) + 2 ^ 64 * (100 * p3) := by omega

theorem prod_fours {q0 q1 : Nat} : (q0 + 4294967296 * q1) * 42949672960001 = (q0 + 2 ^ 32 * (10000 * q0 + q1)) + 2 ^ 64 * (10000 * q1) := by omega

/-- After the first two multiplications: pairs of digits, then fours. -/
theorem val_pairs {x : W} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat} (hx : x.toNat = d0 + 256 * d1 + 65536 * d2 + 16777216 * d3 + 4294967296 * d4 + 1099511627776 * d5 + 281474976710656 * d6 + 72057594037927936 * d7)
    (h : d0 ≤ 9 ∧ d1 ≤ 9 ∧ d2 ≤ 9 ∧ d3 ≤ 9 ∧ d4 ≤ 9 ∧ d5 ≤ 9 ∧ d6 ≤ 9 ∧ d7 ≤ 9) :
    (((x * 2561) >>> (8 : Nat) &&& 71777214294589695) * 6553601).toNat =
      (10 * d0 + d1) + 65536 * (100 * (10 * d0 + d1) + (10 * d2 + d3)) + 4294967296 * (100 * (10 * d2 + d3) + (10 * d4 + d5)) + 281474976710656 * (100 * (10 * d4 + d5) + (10 * d6 + d7)) := by
  have a1 : (d0 + 256 * d1 + 65536 * d2 + 16777216 * d3 + 4294967296 * d4 + 1099511627776 * d5 + 281474976710656 * d6 + 72057594037927936 * d7) * 2561 = (d0 + 2 ^ 8 * ((10 * d0 + d1) + 256 * ((10 * d1 + d2) + 256 * ((10 * d2 + d3) + 256 * ((10 * d3 + d4) + 256 * ((10 * d4 + d5) + 256 * ((10 * d5 + d6) + 256 * ((10 * d6 + d7) + 256 * (0 + 256 * 0))))))))) + 2 ^ 64 * (10 * d7) := by omega
  have a2 : d0 + 2 ^ 8 * ((10 * d0 + d1) + 256 * ((10 * d1 + d2) + 256 * ((10 * d2 + d3) + 256 * ((10 * d3 + d4) + 256 * ((10 * d4 + d5) + 256 * ((10 * d5 + d6) + 256 * ((10 * d6 + d7) + 256 * (0 + 256 * 0)))))))) < 2 ^ 64 := by omega
  have a3 : d0 < 2 ^ 8 := by omega
  have a4 : (10 * d0 + d1) < 256 ∧ (10 * d1 + d2) < 256 ∧ (10 * d2 + d3) < 256 ∧ (10 * d3 + d4) < 256 ∧ (10 * d4 + d5) < 256 ∧ (10 * d5 + d6) < 256 ∧ (10 * d6 + d7) < 256 ∧ 0 < 256 := ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by decide⟩
  have a5 : ((10 * d0 + d1) + 65536 * (10 * d2 + d3) + 4294967296 * (10 * d4 + d5) + 281474976710656 * (10 * d6 + d7)) * 6553601 = ((10 * d0 + d1) + 65536 * (100 * (10 * d0 + d1) + (10 * d2 + d3)) + 4294967296 * (100 * (10 * d2 + d3) + (10 * d4 + d5)) + 281474976710656 * (100 * (10 * d4 + d5) + (10 * d6 + d7))) + 2 ^ 64 * (100 * (10 * d6 + d7)) := prod_pairs
  have a6 : (10 * d0 + d1) + 65536 * (100 * (10 * d0 + d1) + (10 * d2 + d3)) + 4294967296 * (100 * (10 * d2 + d3) + (10 * d4 + d5)) + 281474976710656 * (100 * (10 * d4 + d5) + (10 * d6 + d7)) < 2 ^ 64 := by omega
  have h1 := mul_low (c := 2561) (h := 10 * d7) (by rw [hx, show (2561 : W).toNat = 2561 from rfl]; exact a1) a2
  have h2 := shr_low (k := 8) h1 a3
  have h3 := and00FF h2 a4
  exact mul_low (h := 100 * (10 * d6 + d7)) (by rw [h3, show (6553601 : W).toNat = 6553601 from rfl]; exact a5) a6

/-- **The value of four digits.** -/
theorem val2 {x : W} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat} (hx : x.toNat = d0 + 256 * d1 + 65536 * d2 + 16777216 * d3 + 4294967296 * d4 + 1099511627776 * d5 + 281474976710656 * d6 + 72057594037927936 * d7)
    (h : d0 ≤ 9 ∧ d1 ≤ 9 ∧ d2 ≤ 9 ∧ d3 ≤ 9 ∧ d4 ≤ 9 ∧ d5 ≤ 9 ∧ d6 ≤ 9 ∧ d7 ≤ 9) :
    ((((x * 2561) >>> (8 : Nat) &&& 71777214294589695) * 6553601) >>> (48 : Nat)).toNat = 1000 * d4 + 100 * d5 + 10 * d6 + d7 := by
  have a1 : (10 * d0 + d1) + 65536 * (100 * (10 * d0 + d1) + (10 * d2 + d3)) + 4294967296 * (100 * (10 * d2 + d3) + (10 * d4 + d5)) + 281474976710656 * (100 * (10 * d4 + d5) + (10 * d6 + d7)) = ((10 * d0 + d1) + 65536 * (100 * (10 * d0 + d1) + (10 * d2 + d3)) + 4294967296 * (100 * (10 * d2 + d3) + (10 * d4 + d5))) + 2 ^ 48 * (1000 * d4 + 100 * d5 + 10 * d6 + d7) := by omega
  have a2 : (10 * d0 + d1) + 65536 * (100 * (10 * d0 + d1) + (10 * d2 + d3)) + 4294967296 * (100 * (10 * d2 + d3) + (10 * d4 + d5)) < 2 ^ 48 := by omega
  exact shr_low ((val_pairs hx h).trans a1) a2

/-- The third multiplication: two fours. -/
theorem val_fours {y : W} {p0 p1 p2 p3 : Nat} (hy : y.toNat = p0 + 65536 * (100 * p0 + p1) + 4294967296 * (100 * p1 + p2) + 281474976710656 * (100 * p2 + p3)) (h : p0 ≤ 99 ∧ p1 ≤ 99 ∧ p2 ≤ 99 ∧ p3 ≤ 99) :
    (((y >>> (16 : Nat) &&& 281470681808895) * 42949672960001) >>> (32 : Nat)).toNat = 10000 * (100 * p0 + p1) + (100 * p2 + p3) := by
  have a1 : p0 + 65536 * (100 * p0 + p1) + 4294967296 * (100 * p1 + p2) + 281474976710656 * (100 * p2 + p3) =
    p0 + 2 ^ 16 * ((100 * p0 + p1) + 2 ^ 16 * ((100 * p1 + p2) + 2 ^ 16 * ((100 * p2 + p3) + 2 ^ 16 * (0 + 2 ^ 16 * 0)))) := by clear hy; omega
  have a2 : p0 < 2 ^ 16 := by clear hy a1; omega
  have a3 : 100 * p0 + p1 < 2 ^ 16 ∧ 100 * p1 + p2 < 2 ^ 16 ∧ 100 * p2 + p3 < 2 ^ 16 := by clear hy a1 a2; omega
  have a5 : (100 * p0 + p1) + 2 ^ 32 * (10000 * (100 * p0 + p1) + (100 * p2 + p3)) < 2 ^ 64 := by clear hy a1 a2 a3; omega
  have a6 : 100 * p0 + p1 < 2 ^ 32 := by clear hy a1 a2 a3 a5; omega
  have h1 := shr_low (k := 16) (hy.trans a1) a2
  have h3 := and0000FFFF h1 ⟨a3.1, a3.2.1, a3.2.2, by decide⟩
  have h4 := mul_low (c := 42949672960001) (h := 10000 * (100 * p2 + p3)) (by rw [h3, show (42949672960001 : W).toNat = 42949672960001 from rfl]; exact prod_fours) a5
  exact shr_low (k := 32) h4 a6

/-- **The value of eight digits.** -/
theorem val3 {x : W} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat} (hx : x.toNat = d0 + 256 * d1 + 65536 * d2 + 16777216 * d3 + 4294967296 * d4 + 1099511627776 * d5 + 281474976710656 * d6 + 72057594037927936 * d7)
    (h : d0 ≤ 9 ∧ d1 ≤ 9 ∧ d2 ≤ 9 ∧ d3 ≤ 9 ∧ d4 ≤ 9 ∧ d5 ≤ 9 ∧ d6 ≤ 9 ∧ d7 ≤ 9) :
    ((((((x * 2561) >>> (8 : Nat) &&& 71777214294589695) * 6553601) >>> (16 : Nat) &&& 281470681808895) * 42949672960001) >>> (32 : Nat)).toNat =
      10000000 * d0 + 1000000 * d1 + 100000 * d2 + 10000 * d3 + 1000 * d4 + 100 * d5 + 10 * d6 + d7 := by
  have a1 : 10 * d0 + d1 ≤ 99 ∧ 10 * d2 + d3 ≤ 99 ∧ 10 * d4 + d5 ≤ 99 ∧ 10 * d6 + d7 ≤ 99 := by clear hx; omega
  rw [val_fours (val_pairs hx h) a1]
  clear hx a1 h; omega

end ConPanqueque.Lift.Txt
#print axioms ConPanqueque.Lift.Txt.wnd
#print axioms ConPanqueque.Lift.Txt.join
#print axioms ConPanqueque.Lift.Txt.xor_win
#print axioms ConPanqueque.Lift.Txt.mk_bytes
#print axioms ConPanqueque.Lift.Txt.val2
#print axioms ConPanqueque.Lift.Txt.val3
