import ConPanqueque.Lift.Mem

/-!
# Lift kit: 32-bit loads and stores at a word-aligned address

A load reads the low half of the word (`lo32`), a store replaces it (`setLo`).
-/

namespace ConPanqueque.Lift
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact

theorem align8_of_aligned (a : W) (h : a.toNat % 8 = 0) : align8 a = a := by
  apply BitVec.eq_of_toNat_eq
  simp only [align8, BitVec.toNat_ofNat]
  have := a.isLt
  omega

/-- The low half of a word, as a word. -/
def lo32 (v : W) : W := BitVec.ofNat 64 (v.toNat % 4294967296)

theorem ld32_lo (C : Ctx) (m : W → W) (a : W) (h : a.toNat % 8 = 0) :
    ld32 C m a = if C.dom a then some (lo32 (m a)) else none := by
  have h4 : a.toNat % 4 = 0 := by omega
  have hl := a.isLt
  have e1 : (a.toNat + 1) % 8 = 1 := by omega
  have e2 : (a.toNat + 2) % 8 = 2 := by omega
  have e3 : (a.toNat + 3) % 8 = 3 := by omega
  simp only [ld32_def, panMemLoad32HOL, h4, ite_true, panByteAlign_eq, align8_of_aligned a h, wrapM]
  by_cases hd : C.dom a = true
  · simp only [Dom, hd, ite_true, Option.map_some, Option.some.injEq, lo32]
    apply BitVec.eq_of_toNat_eq
    have hv := (m a).isLt
    simp [RiscV.panRiscVWordOfBytes, panGetByteHOL, h, e1, e2, e3]
    omega
  · simp [Dom, hd]
/-- Memory with one word replaced. -/
def upd1 (m : W → W) (a w : W) : W → W := fun c => if c = a then w else m c

@[simp] theorem upd1_self (m : W → W) (a w : W) : upd1 m a w a = w := by simp [upd1]
theorem upd1_ne (m : W → W) {a c : W} (w : W) (h : c ≠ a) : upd1 m a w c = m c := by
  simp [upd1, h]

theorem st64_upd1 (C : Ctx) (m : W → W) (a w : W) :
    st64 C m a w = if C.dom a then some (upd1 m a w) else none := rfl

/-- The word `o` with its low half replaced by that of `v`. -/
def setLo (o v : W) : W :=
  BitVec.ofNat 64 (o.toNat / 4294967296 * 4294967296 + v.toNat % 4294967296)

theorem lo32_setLo (o v : W) : lo32 (setLo o v) = lo32 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [lo32, setLo, BitVec.toNat_ofNat]
  have := o.isLt
  omega

theorem setByte_toNat (a b c : W) (i : Nat) (hi : a.toNat % 8 = i) :
    (panSetByteHOL a b c false).toNat =
      (c.toNat % 256 ^ i + b.toNat % 256 * 256 ^ i +
        c.toNat / (256 ^ i * 256) * (256 ^ i * 256)) % 2 ^ 64 := by
  simp [panSetByteHOL, hi]

/-! One byte written: the bytes below `off` are already those of `w`. -/

theorem byte0 (c w p r : Nat) (hc : c < 18446744073709551616)
    (hp : p = c / 1 * 1 + w % 1)
    (hr : r = (p % 1 + w / 1 % 256 * 1 + p / 256 * 256) % 18446744073709551616) :
    r = c / 256 * 256 + w % 256 := by
  have a1 : p % 1 = w % 1 := by omega
  have a2 : p / 256 = c / 256 := by omega
  rw [a1, a2] at hr
  clear a1 a2 hp
  omega

theorem byte1 (c w p r : Nat) (hc : c < 18446744073709551616)
    (hp : p = c / 256 * 256 + w % 256)
    (hr : r = (p % 256 + w / 256 % 256 * 256 + p / 65536 * 65536) % 18446744073709551616) :
    r = c / 65536 * 65536 + w % 65536 := by
  have a1 : p % 256 = w % 256 := by omega
  have a2 : p / 65536 = c / 65536 := by omega
  rw [a1, a2] at hr
  clear a1 a2 hp
  omega

theorem byte2 (c w p r : Nat) (hc : c < 18446744073709551616)
    (hp : p = c / 65536 * 65536 + w % 65536)
    (hr : r = (p % 65536 + w / 65536 % 256 * 65536 + p / 16777216 * 16777216) % 18446744073709551616) :
    r = c / 16777216 * 16777216 + w % 16777216 := by
  have a1 : p % 65536 = w % 65536 := by omega
  have a2 : p / 16777216 = c / 16777216 := by omega
  rw [a1, a2] at hr
  clear a1 a2 hp
  omega

theorem byte3 (c w p r : Nat) (hc : c < 18446744073709551616)
    (hp : p = c / 16777216 * 16777216 + w % 16777216)
    (hr : r = (p % 16777216 + w / 16777216 % 256 * 16777216 + p / 4294967296 * 4294967296) % 18446744073709551616) :
    r = c / 4294967296 * 4294967296 + w % 4294967296 := by
  have a1 : p % 16777216 = w % 16777216 := by omega
  have a2 : p / 4294967296 = c / 4294967296 := by omega
  rw [a1, a2] at hr
  clear a1 a2 hp
  omega

/-- Byte `i` of the 32-bit value a store writes, as the word `set_byte` takes. -/
abbrev byteW (w : W) (i : Nat) : W :=
  BitVec.ofNat 64 (panGetByteHOL (width := 32) (BitVec.ofNat 32 i) (BitVec.ofNat 32 w.toNat) false).toNat

theorem byteW0 (w : W) : (byteW w 0).toNat % 256 = w.toNat / 1 % 256 := by
  simp [byteW, panGetByteHOL]

theorem byteW1 (w : W) : (byteW w 1).toNat % 256 = w.toNat / 256 % 256 := by
  simp [byteW, panGetByteHOL]; omega

theorem byteW2 (w : W) : (byteW w 2).toNat % 256 = w.toNat / 65536 % 256 := by
  simp [byteW, panGetByteHOL]; omega

theorem byteW3 (w : W) : (byteW w 3).toNat % 256 = w.toNat / 16777216 % 256 := by
  simp [byteW, panGetByteHOL]; omega

theorem setB0 {a w p : W} {c : Nat} (hc : c < 18446744073709551616) (e : a.toNat % 8 = 0)
    (hp : p.toNat = c / 1 * 1 + w.toNat % 1) :
    (panSetByteHOL a (byteW w 0) p false).toNat = c / 256 * 256 + w.toNat % 256 := by
  refine byte0 c w.toNat p.toNat _ hc hp ?_
  rw [setByte_toNat _ _ _ 0 e, byteW0]

theorem setB1 {a w p : W} {c : Nat} (hc : c < 18446744073709551616) (e : a.toNat % 8 = 1)
    (hp : p.toNat = c / 256 * 256 + w.toNat % 256) :
    (panSetByteHOL a (byteW w 1) p false).toNat = c / 65536 * 65536 + w.toNat % 65536 := by
  refine byte1 c w.toNat p.toNat _ hc hp ?_
  rw [setByte_toNat _ _ _ 1 e, byteW1]

theorem setB2 {a w p : W} {c : Nat} (hc : c < 18446744073709551616) (e : a.toNat % 8 = 2)
    (hp : p.toNat = c / 65536 * 65536 + w.toNat % 65536) :
    (panSetByteHOL a (byteW w 2) p false).toNat = c / 16777216 * 16777216 + w.toNat % 16777216 := by
  refine byte2 c w.toNat p.toNat _ hc hp ?_
  rw [setByte_toNat _ _ _ 2 e, byteW2]

theorem setB3 {a w p : W} {c : Nat} (hc : c < 18446744073709551616) (e : a.toNat % 8 = 3)
    (hp : p.toNat = c / 16777216 * 16777216 + w.toNat % 16777216) :
    (panSetByteHOL a (byteW w 3) p false).toNat = c / 4294967296 * 4294967296 + w.toNat % 4294967296 := by
  refine byte3 c w.toNat p.toNat _ hc hp ?_
  rw [setByte_toNat _ _ _ 3 e, byteW3]

theorem addr_mod {a : W} (h : a.toNat % 8 = 0) (i : Nat) (hi : i < 8) :
    (a + BitVec.ofNat 64 i).toNat % 8 = i := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem store4 {a : W} (h : a.toNat % 8 = 0) (w c : W) :
    panSetByteHOL (a + BitVec.ofNat 64 3) (byteW w 3)
      (panSetByteHOL (a + BitVec.ofNat 64 2) (byteW w 2)
        (panSetByteHOL (a + BitVec.ofNat 64 1) (byteW w 1)
          (panSetByteHOL (a + BitVec.ofNat 64 0) (byteW w 0) c false) false) false) false =
      setLo c w := by
  apply BitVec.eq_of_toNat_eq
  have hc : c.toNat < 18446744073709551616 := c.isLt
  refine (setB3 hc (addr_mod h 3 (by omega)) (setB2 hc (addr_mod h 2 (by omega))
    (setB1 hc (addr_mod h 1 (by omega)) (setB0 hc (addr_mod h 0 (by omega)) (by omega))))).trans ?_
  simp only [setLo, BitVec.toNat_ofNat]
  clear h
  omega

theorem st32_lo (C : Ctx) (m : W → W) (a w : W) (h : a.toNat % 8 = 0) :
    st32 C m a w = if C.dom a then some (upd1 m a (setLo (m a) w)) else none := by
  have h4 : a.toNat % 4 = 0 := by omega
  simp only [st32_def, panMemStore32HOL, h4, ite_true, panByteAlign_eq, align8_of_aligned a h, wrapM]
  by_cases hd : C.dom a = true
  · simp only [Dom, hd, ite_true, Option.map_some, Option.some.injEq]
    funext c
    by_cases hc : c = a
    · simp only [unwM, hc, ite_true, upd1]
      exact store4 h w (m a)
    · simp only [unwM, hc, ite_false, upd1]
  · simp [Dom, hd]

end ConPanqueque.Lift
