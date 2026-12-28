import ConPanqueque.Lift.Mem32

/-!
# Lift kit: 32-bit loads and stores at both halves of a word, and the frame rules

`Mem32.lean` has the low half (address 0 mod 8); here is the high half (4 mod 8), and then the
four rules a proof uses, which do not mention halves: a 32-bit store at `a` (4-aligned) gives a
memory in which `a` reads the stored value, every other 4-aligned address reads what it read,
and every 8-aligned word not containing `a` is unchanged.
-/

namespace ConPanqueque.Lift
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact

/-- The high half of a word, as a word. -/
def hi32 (v : W) : W := BitVec.ofNat 64 (v.toNat / 4294967296)

def setHi (o v : W) : W :=
  BitVec.ofNat 64 (o.toNat % 4294967296 + v.toNat % 4294967296 * 4294967296)

theorem align8_hi {a : W} (h : a.toNat % 8 = 4) :
    (align8 a).toNat % 8 = 0 ∧ a = align8 a + 4 := by
  have hl := a.isLt
  have h4 : (4 : W).toNat = 4 := rfl
  constructor
  · simp only [align8, BitVec.toNat_ofNat]; omega
  · apply BitVec.eq_of_toNat_eq
    simp only [align8, BitVec.toNat_add, BitVec.toNat_ofNat, h4]; omega

theorem ld32_hi (C : Ctx) (m : W → W) (a : W) (h : a.toNat % 8 = 4) :
    ld32 C m a = if C.dom (align8 a) then some (hi32 (m (align8 a))) else none := by
  have h4 : a.toNat % 4 = 0 := by omega
  have hl := a.isLt
  have e1 : (a.toNat + 1) % 8 = 5 := by omega
  have e2 : (a.toNat + 2) % 8 = 6 := by omega
  have e3 : (a.toNat + 3) % 8 = 7 := by omega
  simp only [ld32_def, panMemLoad32HOL, h4, ite_true, panByteAlign_eq, wrapM]
  by_cases hd : C.dom (align8 a) = true
  · simp only [Dom, hd, ite_true, Option.map_some, Option.some.injEq, hi32]
    apply BitVec.eq_of_toNat_eq
    have hv := (m (align8 a)).isLt
    simp [RiscV.panRiscVWordOfBytes, panGetByteHOL, h, e1, e2, e3]
    omega
  · simp [Dom, hd]

theorem byte4 (c w p r : Nat) (hc : c < 18446744073709551616)
    (hp : p = c % 4294967296 + w % 1 * 4294967296 + c / 4294967296 * 4294967296)
    (hr : r = (p % 4294967296 + w / 1 % 256 * 4294967296 + p / 1099511627776 * 1099511627776) % 18446744073709551616) :
    r = c % 4294967296 + w % 256 * 4294967296 + c / 1099511627776 * 1099511627776 := by
  have a0 : w % 256 = w % 1 + w / 1 % 256 * 1 := by omega
  have a1 : p % 4294967296 = c % 4294967296 + w % 1 * 4294967296 := by omega
  have a2 : p / 1099511627776 = c / 1099511627776 := by omega
  rw [a1, a2] at hr; rw [a0]
  clear a0 a1 a2 hp
  omega

theorem byte5 (c w p r : Nat) (hc : c < 18446744073709551616)
    (hp : p = c % 4294967296 + w % 256 * 4294967296 + c / 1099511627776 * 1099511627776)
    (hr : r = (p % 1099511627776 + w / 256 % 256 * 1099511627776 + p / 281474976710656 * 281474976710656) % 18446744073709551616) :
    r = c % 4294967296 + w % 65536 * 4294967296 + c / 281474976710656 * 281474976710656 := by
  have a0 : w % 65536 = w % 256 + w / 256 % 256 * 256 := by omega
  have a1 : p % 1099511627776 = c % 4294967296 + w % 256 * 4294967296 := by omega
  have a2 : p / 281474976710656 = c / 281474976710656 := by omega
  rw [a1, a2] at hr; rw [a0]
  clear a0 a1 a2 hp
  omega

theorem byte6 (c w p r : Nat) (hc : c < 18446744073709551616)
    (hp : p = c % 4294967296 + w % 65536 * 4294967296 + c / 281474976710656 * 281474976710656)
    (hr : r = (p % 281474976710656 + w / 65536 % 256 * 281474976710656 + p / 72057594037927936 * 72057594037927936) % 18446744073709551616) :
    r = c % 4294967296 + w % 16777216 * 4294967296 + c / 72057594037927936 * 72057594037927936 := by
  have a0 : w % 16777216 = w % 65536 + w / 65536 % 256 * 65536 := by omega
  have a1 : p % 281474976710656 = c % 4294967296 + w % 65536 * 4294967296 := by omega
  have a2 : p / 72057594037927936 = c / 72057594037927936 := by omega
  rw [a1, a2] at hr; rw [a0]
  clear a0 a1 a2 hp
  omega

theorem byte7 (c w p r : Nat) (hc : c < 18446744073709551616)
    (hp : p = c % 4294967296 + w % 16777216 * 4294967296 + c / 72057594037927936 * 72057594037927936)
    (hr : r = (p % 72057594037927936 + w / 16777216 % 256 * 72057594037927936 + p / 18446744073709551616 * 18446744073709551616) % 18446744073709551616) :
    r = c % 4294967296 + w % 4294967296 * 4294967296 + 0 := by
  have a0 : w % 4294967296 = w % 16777216 + w / 16777216 % 256 * 16777216 := by omega
  have a1 : p % 72057594037927936 = c % 4294967296 + w % 16777216 * 4294967296 := by omega
  have a2 : p / 18446744073709551616 = c / 18446744073709551616 := by omega
  rw [a1, a2] at hr; rw [a0]
  clear a0 a1 a2 hp
  omega

theorem setB4 {a w p : W} {c : Nat} (hc : c < 18446744073709551616) (e : a.toNat % 8 = 4)
    (hp : p.toNat = c % 4294967296 + w.toNat % 1 * 4294967296 + c / 4294967296 * 4294967296) :
    (panSetByteHOL a (byteW w 0) p false).toNat = c % 4294967296 + w.toNat % 256 * 4294967296 + c / 1099511627776 * 1099511627776 := by
  refine byte4 c w.toNat p.toNat _ hc hp ?_
  rw [setByte_toNat _ _ _ 4 e, byteW0]

theorem setB5 {a w p : W} {c : Nat} (hc : c < 18446744073709551616) (e : a.toNat % 8 = 5)
    (hp : p.toNat = c % 4294967296 + w.toNat % 256 * 4294967296 + c / 1099511627776 * 1099511627776) :
    (panSetByteHOL a (byteW w 1) p false).toNat = c % 4294967296 + w.toNat % 65536 * 4294967296 + c / 281474976710656 * 281474976710656 := by
  refine byte5 c w.toNat p.toNat _ hc hp ?_
  rw [setByte_toNat _ _ _ 5 e, byteW1]

theorem setB6 {a w p : W} {c : Nat} (hc : c < 18446744073709551616) (e : a.toNat % 8 = 6)
    (hp : p.toNat = c % 4294967296 + w.toNat % 65536 * 4294967296 + c / 281474976710656 * 281474976710656) :
    (panSetByteHOL a (byteW w 2) p false).toNat = c % 4294967296 + w.toNat % 16777216 * 4294967296 + c / 72057594037927936 * 72057594037927936 := by
  refine byte6 c w.toNat p.toNat _ hc hp ?_
  rw [setByte_toNat _ _ _ 6 e, byteW2]

theorem setB7 {a w p : W} {c : Nat} (hc : c < 18446744073709551616) (e : a.toNat % 8 = 7)
    (hp : p.toNat = c % 4294967296 + w.toNat % 16777216 * 4294967296 + c / 72057594037927936 * 72057594037927936) :
    (panSetByteHOL a (byteW w 3) p false).toNat = c % 4294967296 + w.toNat % 4294967296 * 4294967296 + 0 := by
  refine byte7 c w.toNat p.toNat _ hc hp ?_
  rw [setByte_toNat _ _ _ 7 e, byteW3]

theorem addr_mod4 {a : W} (h : a.toNat % 8 = 4) (i : Nat) (hi : i < 4) :
    (a + BitVec.ofNat 64 i).toNat % 8 = 4 + i := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem store4_hi {a : W} (h : a.toNat % 8 = 4) (w c : W) :
    panSetByteHOL (a + BitVec.ofNat 64 3) (byteW w 3)
      (panSetByteHOL (a + BitVec.ofNat 64 2) (byteW w 2)
        (panSetByteHOL (a + BitVec.ofNat 64 1) (byteW w 1)
          (panSetByteHOL (a + BitVec.ofNat 64 0) (byteW w 0) c false) false) false) false =
      setHi c w := by
  apply BitVec.eq_of_toNat_eq
  have hc : c.toNat < 18446744073709551616 := c.isLt
  refine (setB7 hc (addr_mod4 h 3 (by omega)) (setB6 hc (addr_mod4 h 2 (by omega))
    (setB5 hc (addr_mod4 h 1 (by omega)) (setB4 hc (addr_mod4 h 0 (by omega)) (by omega))))).trans ?_
  simp only [setHi, BitVec.toNat_ofNat]
  clear h
  omega

theorem st32_hi (C : Ctx) (m : W → W) (a w : W) (h : a.toNat % 8 = 4) :
    st32 C m a w =
      if C.dom (align8 a) then some (upd1 m (align8 a) (setHi (m (align8 a)) w)) else none := by
  have h4 : a.toNat % 4 = 0 := by omega
  simp only [st32_def, panMemStore32HOL, h4, ite_true, panByteAlign_eq, wrapM]
  by_cases hd : C.dom (align8 a) = true
  · simp only [Dom, hd, ite_true, Option.map_some, Option.some.injEq]
    funext c
    by_cases hc : c = align8 a
    · simp only [unwM, hc, ite_true, upd1]
      exact store4_hi h w (m (align8 a))
    · simp only [unwM, hc, ite_false, upd1]
  · simp [Dom, hd]

/-! ### Rules that do not mention halves -/

theorem mod4 {a : W} (h : a.toNat % 4 = 0) : a.toNat % 8 = 0 ∨ a.toNat % 8 = 4 := by omega

theorem lo32_setHi (o v : W) : lo32 (setHi o v) = lo32 o := by
  apply BitVec.eq_of_toNat_eq
  simp only [lo32, setHi, BitVec.toNat_ofNat]; omega
theorem hi32_setHi (o v : W) : hi32 (setHi o v) = lo32 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [lo32, hi32, setHi, BitVec.toNat_ofNat]; omega
theorem hi32_setLo (o v : W) : hi32 (setLo o v) = hi32 o := by
  apply BitVec.eq_of_toNat_eq
  have := o.isLt
  simp only [hi32, setLo, BitVec.toNat_ofNat]; omega

theorem align8_lo {a : W} (h : a.toNat % 8 = 0) : align8 a = a := align8_of_aligned a h

/-- A 32-bit read is a half of the word that contains it. -/
theorem ld32_eq (C : Ctx) (m : W → W) {a : W} (h : a.toNat % 4 = 0) :
    ld32 C m a = if C.dom (align8 a) then
      some (if a.toNat % 8 = 0 then lo32 (m (align8 a)) else hi32 (m (align8 a))) else none := by
  rcases mod4 h with h | h
  · rw [ld32_lo C m a h, align8_lo h, ite_eq_left h]
  · simp only [ld32_hi C m a h, show ¬ a.toNat % 8 = 0 by omega, ite_false]

theorem st32_eq (C : Ctx) (m : W → W) {a : W} (w : W) (h : a.toNat % 4 = 0) :
    st32 C m a w = if C.dom (align8 a) then some (upd1 m (align8 a)
      (if a.toNat % 8 = 0 then setLo (m (align8 a)) w else setHi (m (align8 a)) w)) else none := by
  rcases mod4 h with h | h
  · rw [st32_lo C m a w h, align8_lo h, ite_eq_left h]
  · simp only [st32_hi C m a w h, show ¬ a.toNat % 8 = 0 by omega, ite_false]

/-- **What a 32-bit store does.** -/
theorem st32_frame {C : Ctx} {m : W → W} {a : W} (w : W) (h : a.toNat % 4 = 0)
    (hd : C.dom (align8 a) = true) : ∃ m', st32 C m a w = some m' ∧ ld32 C m' a = some (lo32 w) ∧
      (∀ b, b.toNat % 4 = 0 → b ≠ a → ld32 C m' b = ld32 C m b) ∧
      (∀ b, b ≠ align8 a → m' b = m b) := by
  refine ⟨_, by rw [st32_eq C m w h, ite_eq_left hd], ?_, fun b hb hne => ?_, fun b hb => upd1_ne m _ hb⟩
  · rw [ld32_eq C _ h, ite_eq_left hd, upd1_self]
    by_cases h0 : a.toNat % 8 = 0
    · simp only [h0, ite_true, lo32_setLo]
    · simp only [h0, ite_false, hi32_setHi]
  · rw [ld32_eq C _ hb, ld32_eq C _ hb]
    by_cases hw : align8 b = align8 a
    · rw [hw, upd1_self]
      -- the two addresses are the two halves of one word
      have hx : (b.toNat % 8 = 0) ≠ (a.toNat % 8 = 0) := by
        intro e; apply hne; apply BitVec.eq_of_toNat_eq
        have e1 := congrArg BitVec.toNat hw
        have h1 := a.isLt; have h2 := b.isLt
        simp only [align8, BitVec.toNat_ofNat] at e1
        have : b.toNat % 8 = 0 ↔ a.toNat % 8 = 0 := by rw [e]
        omega
      by_cases h0 : a.toNat % 8 = 0
      · have hb0 : ¬ b.toNat % 8 = 0 := fun e => hx (propext ⟨fun _ => h0, fun _ => e⟩)
        simp only [h0, hb0, ite_true, ite_false, hi32_setLo]
      · have hb0 : b.toNat % 8 = 0 := Decidable.byContradiction fun e =>
          hx (propext ⟨fun x => absurd x e, fun x => absurd x h0⟩)
        simp only [h0, hb0, ite_true, ite_false, lo32_setHi]
    · rw [upd1_ne m _ hw]

/-- What a 64-bit store does. -/
theorem st64_frame {C : Ctx} {m : W → W} {a : W} (w : W) (hd : C.dom a = true) :
    ∃ m', st64 C m a w = some m' ∧ m' a = w ∧
      (∀ b, b.toNat % 4 = 0 → align8 b ≠ a → ld32 C m' b = ld32 C m b) ∧
      (∀ b, b ≠ a → m' b = m b) := by
  refine ⟨upd1 m a w, by rw [st64_upd1, ite_eq_left hd], upd1_self m a w, fun b hb hne => ?_,
    fun b hb => upd1_ne m _ hb⟩
  rw [ld32_eq C _ hb, ld32_eq C _ hb, upd1_ne m _ hne]

end ConPanqueque.Lift
