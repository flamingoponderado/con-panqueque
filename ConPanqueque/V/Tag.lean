import ConPanqueque.V.Key

/-!
# Hash tags in slot words

A table slot naming row `i` holds `tagW (hashW key) (i + 1)`: the key hash's low 32 bits in the word's high
half, `i + 1` in its low half (an empty slot is `0`). A probe compares the tag half against the probed key's
hash before it reads the row: a different tag is a different key (`tag_pass`: equal keys always pass), so most
non-matching slots are passed over without touching the row record. `tagW_and`: the low half is the slot's
row number back.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString

namespace ConPanqueque.VTag

open ConPanqueque.V

/-- The slot word naming row `v - 1` (`v > 0`) whose key hashes to `h`. -/
def tagW (h : BitVec 64) (v : Nat) : BitVec 64 := (h <<< (32 : Nat)) ||| BitVec.ofNat 64 v

/-- Slot value `v` (`0` empty, `i + 1` naming row `i`) as the word stored: tagged with the hash of row `i`'s
key. -/
def slotW {α : Type} (kh : α → BitVec 64) (rows : List α) : Nat → BitVec 64
  | 0 => 0
  | i + 1 => match rows[i]? with
    | some r => tagW (kh r) (i + 1)
    | none => BitVec.ofNat 64 (i + 1)

/-- The default probe hash of a table: `hashW` of the key's words. -/
abbrev _root_.ConPanqueque.V.khD {α : Type} (enc : α → List (BitVec 64)) : α → BitVec 64 := fun a => hashW (enc a)

/-- The low-half mask. -/
def lowM : BitVec 64 := 0xFFFFFFFF#64

@[simp] theorem slotW_zero {α : Type} (kh : α → BitVec 64) (rows : List α) : slotW kh rows 0 = 0 := rfl

theorem slotW_some {α : Type} (kh : α → BitVec 64) (rows : List α) (i : Nat) (hi : i < rows.length) :
    slotW kh rows (i + 1) = tagW (kh rows[i]) (i + 1) := by
  simp [slotW, List.getElem?_eq_getElem hi]

theorem ofNat_and_low (v : Nat) (hv : v < 2 ^ 32) : BitVec.ofNat 64 v &&& lowM = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_getLsbD_eq; intro k kh
  simp only [BitVec.getLsbD_and, lowM, BitVec.getLsbD_ofNat]
  by_cases h : k < 32
  · have : (0xFFFFFFFF : Nat).testBit k = true := by
      rw [show (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [h]
    simp [this]; intros; omega
  · have : v.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [this]

theorem shl_and_low (h : BitVec 64) : (h <<< (32 : Nat)) &&& lowM = 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro k kh
  simp only [BitVec.getLsbD_and, lowM, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
  by_cases hk2 : k < 32
  · simp [hk2]
  · have : (0xFFFFFFFF : Nat).testBit k = false := by
      rw [show (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp; omega
    simp [this]

/-- The low half of a slot word is its row number. -/
theorem tagW_and (h : BitVec 64) (v : Nat) (hv : v < 2 ^ 32) : tagW h v &&& lowM = BitVec.ofNat 64 v := by
  unfold tagW; rw [BitVec.and_or_distrib_right, shl_and_low, ofNat_and_low v hv]; simp

theorem tagW_ne_zero (h : BitVec 64) (v : Nat) (hv : v < 2 ^ 32) (h0 : 0 < v) : tagW h v ≠ 0 := by
  intro e
  have := tagW_and h v hv
  rw [e] at this; simp at this
  have := congrArg BitVec.toNat this
  simp at this; omega

/-- The probe's tag test passes for the key's own hash. -/
theorem tag_pass (h : BitVec 64) (v : Nat) (hv : v < 2 ^ 32) :
    (tagW h v ^^^ (h <<< (32 : Nat))) >>> (32 : Nat) = 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro k kh
  simp only [tagW, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat]
  have : v.testBit (32 + k) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega)))
  simp [this]

/-- A slot whose tag test fails names a row with a different key. -/
theorem tag_fail {α : Type} (kh : α → BitVec 64) (rows : List α) (a : α) (i : Nat) (hi : i < rows.length)
    (hv : i + 1 < 2 ^ 32)
    (hf : (slotW kh rows (i + 1) ^^^ (kh a <<< (32 : Nat))) >>> (32 : Nat) ≠ 0) : rows[i] ≠ a := by
  intro e; apply hf; rw [slotW_some kh rows i hi, e]; exact tag_pass _ _ hv

theorem slotW_and {α : Type} (kh : α → BitVec 64) (rows : List α) (v : Nat) (hv : v < 2 ^ 32) :
    slotW kh rows v &&& lowM = BitVec.ofNat 64 v := by
  match v with
  | 0 => simp [slotW]
  | i + 1 =>
    simp only [slotW]
    split
    · exact tagW_and _ _ hv
    · exact ofNat_and_low _ hv

theorem slotW_eq_zero {α : Type} (kh : α → BitVec 64) (rows : List α) (v : Nat) (hv : v < 2 ^ 32) :
    slotW kh rows v = 0 ↔ v = 0 := by
  constructor
  · intro e
    have := slotW_and kh rows v hv
    rw [e] at this; simp at this
    have := congrArg BitVec.toNat this
    simp at this; omega
  · rintro rfl; rfl

/-- Appending a row keeps the words of the slots naming earlier rows. -/
theorem slotW_append {α : Type} (kh : α → BitVec 64) (rows : List α) (a : α) (v : Nat)
    (hv : v ≤ rows.length) : slotW kh (rows ++ [a]) v = slotW kh rows v := by
  match v with
  | 0 => rfl
  | i + 1 =>
    simp only [slotW]
    rw [List.getElem?_append_left (by omega)]

/-- The new row's slot word. -/
theorem slotW_last {α : Type} (kh : α → BitVec 64) (rows : List α) (a : α) :
    slotW kh (rows ++ [a]) (rows.length + 1) = tagW (kh a) (rows.length + 1) := by
  simp [slotW]

/-- A prefix of the rows keeps the words of the slots naming its rows. -/
theorem slotW_take {α : Type} (kh : α → BitVec 64) (rows : List α) (k v : Nat) (hv : v ≤ k) :
    slotW kh (rows.take k) v = slotW kh rows v := by
  match v with
  | 0 => rfl
  | i + 1 =>
    simp only [slotW]
    rw [List.getElem?_take_of_lt (by omega)]

/-! ## The Pancake expressions -/

/-- The tag test: nonzero when slot word `xV`'s tag differs from hash `xH`'s low half. -/
def tagChk (xV xH : MlS) : ExpHOL 64 :=
  .shift .lsr (.op .xor [vv xV, .shift .lsl (vv xH) (.const 32)]) (.const 32)

/-- A slot word's low half. -/
def lowE (xV : MlS) : ExpHOL 64 := .op .and [vv xV, .const lowM]

/-- The slot word for hash `xH` and slot value `e`. -/
def tagE (xH : MlS) (e : ExpHOL 64) : ExpHOL 64 :=
  .op .or [.shift .lsl (vv xH) (.const 32), e]

section
variable {σ : Type}

theorem eval_tagChk (s : PanSemStateFiniteExact 64 σ) (xV xH : MlS) (w h : BitVec 64)
    (hv : s.locals.lookup xV = some (.val (.word w))) (hh : s.locals.lookup xH = some (.val (.word h))) :
    @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) (tagChk xV xH) =
      some (.val (.word ((w ^^^ (h <<< (32 : Nat))) >>> (32 : Nat)))) := by
  simp [tagChk, evalListHOLExact, evalHOLExact, vv, hv, hh, wordOpHOL, wordOp, valueIsWord, valueWord, wordShiftHOL]

theorem eval_lowE (s : PanSemStateFiniteExact 64 σ) (xV : MlS) (w : BitVec 64)
    (hv : s.locals.lookup xV = some (.val (.word w))) :
    @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) (lowE xV) =
      some (.val (.word (w &&& lowM))) := by
  simp [lowE, evalListHOLExact, evalHOLExact, vv, hv, wordOpHOL, wordOp, valueIsWord, valueWord]
  show w &&& (lowM &&& 18446744073709551615#64) = _
  rw [show (18446744073709551615#64) = BitVec.allOnes 64 from by decide, BitVec.and_allOnes]

theorem eval_tagE (s : PanSemStateFiniteExact 64 σ) (xH : MlS) (e : ExpHOL 64)
    (h y : BitVec 64) (hh : s.locals.lookup xH = some (.val (.word h)))
    (he : @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) e = some (.val (.word y))) :
    @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) (tagE xH e) =
      some (.val (.word ((h <<< (32 : Nat)) ||| y))) := by
  simp [tagE, evalListHOLExact, evalHOLExact, vv, hh, he, wordOpHOL, wordOp, valueIsWord, valueWord, wordShiftHOL]
  show (h <<< 32) ||| (y ||| 0#64) = _
  rw [BitVec.or_zero]; rfl

end

end ConPanqueque.VTag
