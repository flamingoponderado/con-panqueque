import ConPanqueque.Scan.Utf8

/-! # String bodies with escapes: the list model

A string body is walked token by token (`Tok`): a UTF-8 character as `Scan/Utf8.lean` walks it (no
control byte, `"` or `\`), a simple escape `\" \\ \/ \b \f \n \r \t`, or a `\uXXXX` escape whose
value is not a surrogate (a surrogate costs completeness, never soundness: the Pancake scanner
rejects it).  `Walk bs a e out`: the tokens cover `[a, e)` and decode to `out`.

Against con-leche (`ConLeche/Frontend/Scan/Fast.lean`): a walked body ending at a closing quote is
accepted by `scanString`, with `out` as the string's UTF-8 bytes (`scanString_walk`); an escape-free
walk decodes to the body's own bytes (`Walk.plain`). -/

open ConLeche.Frontend

namespace ConPanqueque.Scan

/-! ## Tokens -/

/-- The value of the simple escape `\d`, `0` for none. -/
def simpN (d : Nat) : Nat :=
  if d = 34 then 34 else if d = 92 then 92 else if d = 47 then 47 else if d = 98 then 8
  else if d = 102 then 12 else if d = 110 then 10 else if d = 114 then 13 else if d = 116 then 9 else 0

/-- The value of a hexadecimal digit, `16` for none. -/
def hexN (c : Nat) : Nat :=
  if 48 ≤ c ∧ c ≤ 57 then c - 48 else if 97 ≤ c ∧ c ≤ 102 then c - 87
  else if 65 ≤ c ∧ c ≤ 70 then c - 55 else 16

/-- The UTF-8 bytes of a code point below `U+10000`. -/
def encN (v : Nat) : List UInt8 :=
  if v < 128 then [UInt8.ofNat v]
  else if v < 2048 then [UInt8.ofNat (v / 64 + 192), UInt8.ofNat (v % 64 + 128)]
  else [UInt8.ofNat (v / 4096 + 224), UInt8.ofNat (v / 64 % 64 + 128), UInt8.ofNat (v % 64 + 128)]

/-- A byte of the list as a number (`0` past the end). -/
abbrev bAtL (bs : List UInt8) (j : Nat) : Nat := (byteL bs j).toNat

/-- The value of the four hexadecimal digits at `j`. -/
def hex4N (bs : List UInt8) (j : Nat) : Nat :=
  hexN (bAtL bs j) * 4096 + hexN (bAtL bs (j + 1)) * 256 + hexN (bAtL bs (j + 2)) * 16 + hexN (bAtL bs (j + 3))

/-- The four bytes at `j` are hexadecimal digits. -/
def Hex4 (bs : List UInt8) (j : Nat) : Prop :=
  hexN (bAtL bs j) < 16 ∧ hexN (bAtL bs (j + 1)) < 16 ∧ hexN (bAtL bs (j + 2)) < 16 ∧ hexN (bAtL bs (j + 3)) < 16

/-- A token at `j`: its length and its decoded bytes. -/
inductive Tok (bs : List UInt8) (j : Nat) : Nat → List UInt8 → Prop
  | ch (k : Nat) (hk : stepL bs j = k) (h0 : k ≠ 0) : Tok bs j k ((bs.drop j).take k)
  | esc (h92 : bAtL bs j = 92) (hs : simpN (bAtL bs (j + 1)) ≠ 0) :
      Tok bs j 2 [UInt8.ofNat (simpN (bAtL bs (j + 1)))]
  | uni (h92 : bAtL bs j = 92) (hu : bAtL bs (j + 1) = 117) (hx : Hex4 bs (j + 2))
      (hs : hex4N bs (j + 2) < 55296 ∨ 57344 ≤ hex4N bs (j + 2)) : Tok bs j 6 (encN (hex4N bs (j + 2)))

/-- Tokens covering `[a, e)`, decoding to `out`. -/
inductive Walk (bs : List UInt8) : Nat → Nat → List UInt8 → Prop
  | nil (a : Nat) : Walk bs a a []
  | cons {a k e : Nat} {o out : List UInt8} : Tok bs a k o → Walk bs (a + k) e out → Walk bs a e (o ++ out)

theorem bAtL_lt {bs : List UInt8} {p : Nat} (h : bAtL bs p ≠ 0) : p < bs.length := by
  by_cases hp : p < bs.length
  · exact hp
  · simp [bAtL, byteL, List.getElem?_eq_none (by omega : bs.length ≤ p)] at h

theorem bAtL_eq {bs : List UInt8} {p : Nat} (hp : p < bs.length) : bAtL bs p = bs[p].toNat := by
  simp [bAtL, byteL, List.getElem?_eq_getElem hp]

theorem hexN_lt {c : Nat} (h : hexN c < 16) : 48 ≤ c ∧ c ≤ 102 ∧ c ≠ 92 := by
  unfold hexN at h; split at h
  · omega
  · split at h
    · omega
    · split at h <;> omega

theorem simpN_ne {d : Nat} (h : simpN d ≠ 0) : 32 ≤ d ∧ simpN d < 128 := by
  unfold simpN at *
  by_cases h1 : d = 34 <;> by_cases h2 : d = 92 <;> by_cases h3 : d = 47 <;> by_cases h4 : d = 98 <;>
    by_cases h5 : d = 102 <;> by_cases h6 : d = 110 <;> by_cases h7 : d = 114 <;> by_cases h8 : d = 116 <;>
    simp_all

theorem encN_length (v : Nat) : (encN v).length ≤ 3 := by
  unfold encN; split
  · simp
  · split <;> simp

theorem encN_valid (v : Nat) (h1 : v < 65536) (h2 : v < 55296 ∨ 57344 ≤ v) : ValidL (encN v) := by
  unfold encN
  split
  · exact enc1 _ (by simp [UInt8.toNat_ofNat']; omega)
  · split
    · exact enc2 _ _ (by simp [UInt8.toNat_ofNat']; omega) (by simp [UInt8.toNat_ofNat']; omega)
        (by simp [UInt8.toNat_ofNat']; omega) (by simp [UInt8.toNat_ofNat']; omega)
    · exact enc3 _ _ _ (by simp [UInt8.toNat_ofNat']; omega) (by simp [UInt8.toNat_ofNat']; omega)
        (by simp [UInt8.toNat_ofNat']; omega) (by simp [UInt8.toNat_ofNat']; omega)
        (by simp [UInt8.toNat_ofNat']; omega) (by simp [UInt8.toNat_ofNat']; omega)
        (by simp [UInt8.toNat_ofNat']; omega) (by simp [UInt8.toNat_ofNat']; omega)

theorem hex4N_lt {bs : List UInt8} {j : Nat} (h : Hex4 bs j) : hex4N bs j < 65536 := by
  obtain ⟨h1, h2, h3, h4⟩ := h; unfold hex4N; omega

theorem Hex4.range {bs : List UInt8} {j : Nat} (h : Hex4 bs j) :
    j + 3 < bs.length ∧ ∀ r, r < 4 → 48 ≤ bAtL bs (j + r) ∧ bAtL bs (j + r) ≤ 102 ∧ bAtL bs (j + r) ≠ 92 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e3 := hexN_lt h4
  refine ⟨bAtL_lt (by omega), fun r hr => ?_⟩
  obtain rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  · exact hexN_lt h1
  · exact hexN_lt h2
  · exact hexN_lt h3
  · exact hexN_lt h4

/-- What a token is made of. -/
theorem Tok.facts {bs : List UInt8} {j k : Nat} {o : List UInt8} (h : Tok bs j k o) :
    j + k ≤ bs.length ∧ 0 < k ∧ o.length ≤ k ∧ ValidL o ∧
      (o.length = k → o = (bs.drop j).take k ∧ SegOK bs j (j + k)) := by
  cases h with
  | ch k hk h0 =>
    obtain ⟨hl, hs⟩ := stepL_ok bs j (by omega)
    rw [hk] at hl hs
    exact ⟨hl, by omega, by simp; omega, by have := hs.1; simpa using this, fun _ => ⟨rfl, hs⟩⟩
  | esc h92 hs =>
    have := simpN_ne hs
    refine ⟨bAtL_lt (by omega), by omega, by simp, enc1 _ (by simp [UInt8.toNat_ofNat']; omega), fun h => ?_⟩
    simp at h
  | uni h92 hu hx hs =>
    have := hx.range
    have hl := encN_length (hex4N bs (j + 2))
    refine ⟨by omega, by omega, by omega, encN_valid _ (hex4N_lt hx) hs, fun h => ?_⟩
    omega

theorem Walk.le {bs : List UInt8} {a e : Nat} {out : List UInt8} (h : Walk bs a e out) : a ≤ e := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons ht _ ih => have := ht.facts; omega

theorem Walk.bound {bs : List UInt8} {a e : Nat} {out : List UInt8} (h : Walk bs a e out) (ha : a < e) :
    e ≤ bs.length := by
  induction h with
  | nil => omega
  | @cons a k e o out ht hw ih =>
    have := ht.facts
    by_cases h' : a + k < e
    · exact ih h'
    · have := hw.le; omega

theorem Walk.valid {bs : List UInt8} {a e : Nat} {out : List UInt8} (h : Walk bs a e out) : ValidL out := by
  induction h with
  | nil => exact ValidL.nil
  | cons ht _ ih => exact ht.facts.2.2.2.1.append ih

theorem Walk.length {bs : List UInt8} {a e : Nat} {out : List UInt8} (h : Walk bs a e out) :
    out.length ≤ e - a := by
  induction h with
  | nil => simp
  | cons ht hw ih => have := ht.facts; have := hw.le; simp; omega

/-- **An escape-free walk**: a walk decoding to as many bytes as it covers is the body itself. -/
theorem Walk.plain {bs : List UInt8} {a e : Nat} {out : List UInt8} (h : Walk bs a e out)
    (hl : out.length = e - a) : out = (bs.drop a).take (e - a) ∧ SegOK bs a e := by
  induction h with
  | nil => simp [segOK_refl]
  | @cons a k e o out ht hw ih =>
    have F := ht.facts
    have hle := hw.le
    have hlo := hw.length
    simp only [List.length_append] at hl
    obtain ⟨e1, s1⟩ := F.2.2.2.2 (by omega)
    obtain ⟨e2, s2⟩ := ih (by omega)
    refine ⟨?_, segOK_trans s1 s2 (by omega) hle⟩
    rw [e1, e2, show e - a = k + (e - (a + k)) by omega, List.take_add, List.drop_drop]

/-- A walk with an escape holds a backslash. -/
theorem Walk.backslash {bs : List UInt8} {a e : Nat} {out : List UInt8} (h : Walk bs a e out)
    (hl : out.length < e - a) : ∃ k, a ≤ k ∧ k < e ∧ bAtL bs k = 92 := by
  induction h with
  | nil => omega
  | @cons a k e o out ht hw ih =>
    have F := ht.facts
    have hle := hw.le
    have hlo := hw.length
    simp only [List.length_append] at hl
    by_cases h1 : o.length = k
    · obtain ⟨k', h1, h2, h3⟩ := ih (by omega)
      exact ⟨k', by omega, h2, h3⟩
    · cases ht with
      | ch k hk h0 => simp at h1; omega
      | esc h92 _ => exact ⟨a, Nat.le_refl _, by omega, h92⟩
      | uni h92 _ _ _ => exact ⟨a, Nat.le_refl _, by omega, h92⟩

/-! ## Against con-leche's `strClose`, `hasEscape` and `unescape` -/

section
variable {b : ByteArray}

theorem uN_toNat (hp : Plat b) {n : Nat} (h : n < 2 ^ 64) : (USize.ofNat n).toNat = n := by
  rw [USize.toNat_ofNat', hp.bits]; exact Nat.mod_eq_of_lt h

theorem uN_succ (n : Nat) : USize.ofNat n + 1 = USize.ofNat (n + 1) := by
  rw [USize.ofNat_add]; rfl

theorem uN_lt (hp : Plat b) {n : Nat} (h : n < b.size) : USize.ofNat n < b.usize := by
  rw [hp.lt_iff, uN_toNat hp (by have := hp.size; omega)]; exact h

theorem byteN_ne (x : UInt8) (k : Nat) (hk : k < 256) (h : x.toNat ≠ k) : (x == UInt8.ofNat k) = false := by
  rw [beq_ofNat x k hk]; simpa using h

theorem sc_step (hp : Plat b) (j : Nat) (hj : j < b.size)
    (hc : isStrN (b.data.toList[j]'(by simpa using hj)).toNat = true) :
    strClose b (USize.ofNat j) = strClose b (USize.ofNat (j + 1)) := by
  have hl : USize.ofNat j < b.usize := uN_lt hp hj
  have hjN : (USize.ofNat j).toNat = j := uN_toNat hp (by have := hp.size; omega)
  rw [strClose, dite_eq_left hl]
  simp only
  rw [uget_eq b _ (by rw [hjN]; exact hj) hl]
  simp only [hjN]
  generalize hx : b.data.toList[j] = x at hc
  simp only [isStrN, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hc
  have n34 : (x == 34) = false := byteN_ne x 34 (by decide) (by omega)
  have n92 : (x == 92) = false := byteN_ne x 92 (by decide) (by omega)
  have n32 : ¬ x < 32 := by rw [UInt8.lt_iff_toNat_lt]; simp; omega
  simp only [n34, n92, Bool.false_eq_true, ↓reduceIte, n32, uN_succ]

theorem sc_esc (hp : Plat b) (j : Nat) (hj : j + 1 < b.size)
    (h92 : (b.data.toList[j]'(by simp; omega)).toNat = 92)
    (hd : 32 ≤ (b.data.toList[j + 1]'(by simpa using hj)).toNat) :
    strClose b (USize.ofNat j) = strClose b (USize.ofNat (j + 2)) := by
  have hl : USize.ofNat j < b.usize := uN_lt hp (by omega)
  have hjN : (USize.ofNat j).toNat = j := uN_toNat hp (by have := hp.size; omega)
  rw [strClose, dite_eq_left hl]
  simp only
  rw [uget_eq b _ (by rw [hjN]; omega) hl]
  simp only [hjN]
  have e92 : b.data.toList[j]'(by simp; omega) = 92 := UInt8.toNat_inj.mp (by rw [h92]; rfl)
  rw [e92]
  simp only [show ((92 : UInt8) == 34) = false from rfl, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  simp only [uN_succ]
  have hl2 : USize.ofNat (j + 1) < b.usize := uN_lt hp hj
  rw [dite_eq_left hl2, uget_eq b _ (by rw [uN_toNat hp (by have := hp.size; omega)]; exact hj) hl2]
  simp only [uN_toNat hp (show j + 1 < 2 ^ 64 by have := hp.size; omega)]
  have n32 : ¬ b.data.toList[j + 1] < 32 := by
    intro h; rw [UInt8.lt_iff_toNat_lt] at h; have : (32 : UInt8).toNat = 32 := rfl; omega
  simp only [n32, ↓reduceIte]

theorem sc_quote (hp : Plat b) (j : Nat) (hj : j < b.size)
    (h : (b.data.toList[j]'(by simpa using hj)).toNat = 34) : strClose b (USize.ofNat j) = USize.ofNat j := by
  have hl : USize.ofNat j < b.usize := uN_lt hp hj
  have hjN : (USize.ofNat j).toNat = j := uN_toNat hp (by have := hp.size; omega)
  rw [strClose, dite_eq_left hl]
  simp only
  rw [uget_eq b _ (by rw [hjN]; exact hj) hl]
  simp only [hjN]
  have e : b.data.toList[j] = 34 := UInt8.toNat_inj.mp (by rw [h]; rfl)
  simp [e]

theorem sc_seg (hp : Plat b) (m : Nat) : ∀ (j : Nat) (hjm : j + m ≤ b.size),
    (∀ r (hr : r < m), isStrN (b.data.toList[j + r]'(by simp; omega)).toNat = true) →
    strClose b (USize.ofNat j) = strClose b (USize.ofNat (j + m)) := by
  induction m with
  | zero => intro j _ _; rfl
  | succ m ih =>
    intro j hm h
    rw [sc_step hp j (by omega) (h 0 (by omega)), ih (j + 1) (by omega)
      (fun r hr => by have := h (r + 1) (by omega); simp only [show j + (r + 1) = j + 1 + r by omega] at this; exact this)]
    rw [show j + 1 + m = j + (m + 1) by omega]

theorem getElem_of_bAtL {bs : List UInt8} {p : Nat} (hp : p < bs.length) : (bs[p]).toNat = bAtL bs p :=
  (bAtL_eq hp).symm

/-- **`strClose` after a walk**: it stops at the closing quote. -/
theorem sc_walk (hp : Plat b) {a e : Nat} {out : List UInt8} (hw : Walk b.data.toList a e out)
    (he : e < b.size) (hq : (b.data.toList[e]'(by simpa using he)).toNat = 34) :
    strClose b (USize.ofNat a) = USize.ofNat e := by
  induction hw with
  | nil => exact sc_quote hp _ he hq
  | @cons a k e o out ht hw ih =>
    rw [← ih he hq]
    have F := ht.facts
    cases ht with
    | ch k hk h0 =>
      have hs := (F.2.2.2.2 (by simp only [List.length_take, List.length_drop]; have := F.1; omega)).2
      have hl : a + k ≤ b.size := by have := F.1; simpa using this
      exact sc_seg hp k a hl (fun r hr => hs.2 (a + r) (by simp; omega) (by omega) (by omega))
    | esc h92 hs =>
      have hd := simpN_ne hs
      have h1 := bAtL_lt (show bAtL b.data.toList (a + 1) ≠ 0 by omega)
      exact sc_esc hp a (by simpa using h1) (by rw [getElem_of_bAtL]; exact h92)
        (by rw [getElem_of_bAtL]; omega)
    | uni h92 hu hx hs =>
      have R := hx.range
      rw [sc_esc hp a (by simp at R; omega) (by rw [getElem_of_bAtL]; exact h92) (by rw [getElem_of_bAtL]; omega)]
      refine sc_seg hp 4 (a + 2) (by simp at R; omega) (fun r hr => ?_)
      have := R.2 r hr
      rw [getElem_of_bAtL]
      exact isStrN_of _ (by omega) (by omega) this.2.2

/-- **`hasEscape` on a body with a backslash.** -/
theorem he_true (hp : Plat b) (k e : Nat) (hk : k < e) (he : e ≤ b.size)
    (h92 : (b.data.toList[k]'(by simp; omega)).toNat = 92) :
    ∀ d j, k - j = d → j ≤ k → hasEscape b (USize.ofNat j) (USize.ofNat e) = true := by
  have hS := hp.size
  intro d
  induction d with
  | zero =>
    intro j hd hj
    obtain rfl : j = k := by omega
    rw [hasEscape, dite_eq_left (uN_lt hp (by omega))]
    rw [if_pos (by rw [USize.lt_iff_toNat_lt, uN_toNat hp (by omega), uN_toNat hp (by omega)]; omega)]
    rw [uget_eq b _ (by rw [uN_toNat hp (by omega)]; omega) (uN_lt hp (by omega))]
    simp only [uN_toNat hp (show j < 2 ^ 64 by omega)]
    have e : b.data.toList[j]'(by simp; omega) = 92 := UInt8.toNat_inj.mp (by rw [h92]; rfl)
    simp [e]
  | succ d ih =>
    intro j hd hj
    rw [hasEscape, dite_eq_left (uN_lt hp (by omega))]
    rw [if_pos (by rw [USize.lt_iff_toNat_lt, uN_toNat hp (by omega), uN_toNat hp (by omega)]; omega)]
    split
    · rfl
    · rw [uN_succ]; exact ih (j + 1) (by omega) (by omega)

end

/-! ## `unescape` -/


theorem orsh (x y k : Nat) (hy : y < 2 ^ k) : x <<< k ||| y = x * 2 ^ k + y := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt hy, Nat.shiftLeft_eq]

theorem hex4_nat (a c d e : Nat) (hc : c < 16) (hd : d < 16) (he : e < 16) :
    a <<< 12 ||| c <<< 8 ||| d <<< 4 ||| e = a * 4096 + c * 256 + d * 16 + e := by
  have h1 : a <<< 12 ||| c <<< 8 = (a * 16 + c) <<< 8 := by
    rw [show a <<< 12 = (a <<< 4) <<< 8 by rw [← Nat.shiftLeft_add], ← Nat.shiftLeft_or_distrib, orsh a c 4 hc]
  have h2 : (a * 16 + c) <<< 8 ||| d <<< 4 = ((a * 16 + c) * 16 + d) <<< 4 := by
    rw [show (a * 16 + c) <<< 8 = ((a * 16 + c) <<< 4) <<< 4 by rw [← Nat.shiftLeft_add], ← Nat.shiftLeft_or_distrib,
      orsh _ d 4 hd]
  rw [h1, h2, orsh _ e 4 he]; omega

theorem hex4_u32 (a c d e : Nat) (ha : a < 16) (hc : c < 16) (hd : d < 16) (he : e < 16) :
    (UInt32.ofNat a <<< 12 ||| UInt32.ofNat c <<< 8 ||| UInt32.ofNat d <<< 4 ||| UInt32.ofNat e) =
      UInt32.ofNat (a * 4096 + c * 256 + d * 16 + e) := by
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show c < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show d < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show e < 2 ^ 32 by omega)]
  simp only [show (12 : UInt32).toNat % 32 = 12 from rfl, show (8 : UInt32).toNat % 32 = 8 from rfl,
    show (4 : UInt32).toNat % 32 = 4 from rfl]
  rw [Nat.mod_eq_of_lt (show a <<< 12 < 2 ^ 32 by rw [Nat.shiftLeft_eq]; omega),
    Nat.mod_eq_of_lt (show c <<< 8 < 2 ^ 32 by rw [Nat.shiftLeft_eq]; omega),
    Nat.mod_eq_of_lt (show d <<< 4 < 2 ^ 32 by rw [Nat.shiftLeft_eq]; omega), hex4_nat a c d e hc hd he]
  omega

theorem utf8Of_eq (v : Nat) (h1 : v < 65536) (h2 : v < 55296 ∨ 57344 ≤ v) :
    utf8Of (UInt32.ofNat v) = (encN v).toByteArray := by
  have hv : (UInt32.ofNat v).toNat = v := by rw [UInt32.toNat_ofNat']; omega
  simp only [utf8Of, String.toUTF8, hv, String.toByteArray_singleton, List.utf8Encode, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  congr 1
  simp only [String.utf8EncodeChar, toNat_charOfNat v (by omega), encN]
  by_cases a1 : v < 128
  · rw [if_pos (by omega), if_pos a1]
  · rw [if_neg (by omega), if_neg a1]
    by_cases a2 : v < 2048
    · rw [if_pos (by omega), if_pos a2]
      congr 2; omega
    · rw [if_neg (by omega), if_neg a2, if_pos (by omega)]
      congr 2; omega

set_option maxRecDepth 10000 in
theorem hexVal_eq' : ∀ n, n < 256 → hexN n < 16 → hexVal (UInt8.ofNat n) = some (UInt32.ofNat (hexN n)) := by
  decide

theorem hexVal_eq (c : UInt8) (h : hexN c.toNat < 16) : hexVal c = some (UInt32.ofNat (hexN c.toNat)) := by
  have := hexVal_eq' c.toNat c.toNat_lt h
  rwa [UInt8.ofNat_toNat] at this

set_option maxRecDepth 10000 in
theorem simple_eq' : ∀ n, n < 256 → simpN n ≠ 0 →
    (if (UInt8.ofNat n == 34) = true then some 34
      else if (UInt8.ofNat n == 92) = true then some 92
      else if (UInt8.ofNat n == 47) = true then some 47
      else if (UInt8.ofNat n == 98) = true then some 8
      else if (UInt8.ofNat n == 102) = true then some 12
      else if (UInt8.ofNat n == 110) = true then some 10
      else if (UInt8.ofNat n == 114) = true then some 13
      else if (UInt8.ofNat n == 116) = true then some 9 else (none : Option UInt32)) =
      some (UInt32.ofNat (simpN n)) := by
  decide

theorem simpN_117 : simpN 117 = 0 := by decide

section
variable {B : ByteArray}

theorem unesc_raw (hp : Plat B) (t : Nat) (ht : t < B.size) (E : USize) (acc : ByteArray)
    (hE : USize.ofNat t < E) (hc : (B.data.toList[t]'(by simpa using ht)) ≠ 92) :
    unescape B (USize.ofNat t) E acc =
      unescape B (USize.ofNat (t + 1)) E (acc.push (B.data.toList[t]'(by simpa using ht))) := by
  have h : USize.ofNat t < B.usize := uN_lt hp ht
  have hS := hp.size
  rw [unescape.eq_1, dite_eq_left h, if_pos hE]
  simp only [uget_eq B _ (by rw [uN_toNat hp (by omega)]; exact ht) h, uN_toNat hp (show t < 2 ^ 64 by omega)]
  have hj : USize.ofNat t < USize.ofNat (t + 1) := by
    rw [USize.lt_iff_toNat_lt, uN_toNat hp (by omega), uN_toNat hp (by omega)]; omega
  simp only [bne_iff_ne, ne_eq, hc, not_false_eq_true, ↓reduceIte, dite_eq_left hj, uN_succ]

theorem unesc_end (t : Nat) (E : USize) (acc : ByteArray) (hE : ¬ USize.ofNat t < E) :
    unescape B (USize.ofNat t) E acc = String.fromUTF8? acc := by
  rw [unescape.eq_1]; split <;> simp_all

theorem byteAt_list (hp : Plat B) (p : Nat) (hp' : p < B.size) :
    byteAt B (USize.ofNat p) = B.data.toList[p]'(by simpa using hp') := by
  rw [byteAt_eq hp, uN_toNat hp (by have := hp.size; omega), List.getElem?_eq_getElem]; rfl

theorem unesc_simple (hp : Plat B) (t : Nat) (ht : t + 1 < B.size) (E : USize) (acc : ByteArray)
    (hE : USize.ofNat t < E) (hc : (B.data.toList[t]'(by simp; omega)).toNat = 92)
    (hs : simpN (B.data.toList[t + 1]'(by simpa using ht)).toNat ≠ 0) :
    unescape B (USize.ofNat t) E acc = unescape B (USize.ofNat (t + 2)) E
      (acc ++ [UInt8.ofNat (simpN (B.data.toList[t + 1]'(by simpa using ht)).toNat)].toByteArray) := by
  have h : USize.ofNat t < B.usize := uN_lt hp (by omega)
  have hS := hp.size
  rw [unescape.eq_1, dite_eq_left h, if_pos hE]
  have e92 : B.data.toList[t]'(by simp; omega) = 92 := UInt8.toNat_inj.mp (by rw [hc]; rfl)
  simp only [uget_eq B _ (by rw [uN_toNat hp (by omega)]; omega) h, uN_toNat hp (show t < 2 ^ 64 by omega), e92,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, uN_succ, byteAt_list hp (t + 1) ht]
  have hsv := simple_eq' _ (UInt8.toNat_lt _) hs
  rw [UInt8.ofNat_toNat] at hsv
  rw [hsv]
  have hj : USize.ofNat t < USize.ofNat (t + 1 + 1) := by
    rw [USize.lt_iff_toNat_lt, uN_toNat hp (by omega), uN_toNat hp (by omega)]; omega
  simp only [dite_eq_left hj]
  have := simpN_ne hs
  rw [utf8Of_eq _ (by omega) (by omega)]
  simp only [encN, if_pos this.2]

theorem hex4_eq (hp : Plat B) (t : Nat) (ht : t + 3 < B.size)
    (h0 : hexN (B.data.toList[t]'(by simp; omega)).toNat < 16)
    (h1 : hexN (B.data.toList[t + 1]'(by simp; omega)).toNat < 16)
    (h2 : hexN (B.data.toList[t + 2]'(by simp; omega)).toNat < 16)
    (h3 : hexN (B.data.toList[t + 3]'(by simp; omega)).toNat < 16) :
    hex4 B (USize.ofNat t) = some (UInt32.ofNat (hexN (B.data.toList[t]'(by simp; omega)).toNat * 4096 +
      hexN (B.data.toList[t + 1]'(by simp; omega)).toNat * 256 +
      hexN (B.data.toList[t + 2]'(by simp; omega)).toNat * 16 + hexN (B.data.toList[t + 3]'(by simp; omega)).toNat)) := by
  rw [hex4.eq_1]
  simp only [uN_succ, byteAt_list hp t (by omega), byteAt_list hp (t + 1) (by omega),
    byteAt_list hp (t + 1 + 1) (by omega), byteAt_list hp (t + 1 + 1 + 1) (by omega)]
  simp only [hexVal_eq _ h0, hexVal_eq _ h1, hexVal_eq _ h2, hexVal_eq _ h3, Option.bind_eq_bind, Option.bind_some,
    Option.some.injEq]
  exact hex4_u32 _ _ _ _ h0 h1 h2 h3


theorem unesc_uni (hp : Plat B) (t : Nat) (ht : t + 5 < B.size) (E : USize) (acc : ByteArray)
    (hE : USize.ofNat t < E) (hc : (B.data.toList[t]'(by simp; omega)).toNat = 92)
    (hu : (B.data.toList[t + 1]'(by simp; omega)).toNat = 117)
    (h0 : hexN (B.data.toList[t + 2]'(by simp; omega)).toNat < 16)
    (h1 : hexN (B.data.toList[t + 2 + 1]'(by simp; omega)).toNat < 16)
    (h2 : hexN (B.data.toList[t + 2 + 2]'(by simp; omega)).toNat < 16)
    (h3 : hexN (B.data.toList[t + 2 + 3]'(by simp; omega)).toNat < 16) (v : Nat)
    (hv : v = hexN (B.data.toList[t + 2]'(by simp; omega)).toNat * 4096 +
      hexN (B.data.toList[t + 2 + 1]'(by simp; omega)).toNat * 256 +
      hexN (B.data.toList[t + 2 + 2]'(by simp; omega)).toNat * 16 + hexN (B.data.toList[t + 2 + 3]'(by simp; omega)).toNat)
    (hs : v < 55296 ∨ 57344 ≤ v) :
    unescape B (USize.ofNat t) E acc = unescape B (USize.ofNat (t + 6)) E (acc ++ (encN v).toByteArray) := by
  have h : USize.ofNat t < B.usize := uN_lt hp (by omega)
  have hS := hp.size
  have hvl : v < 65536 := by omega
  rw [unescape.eq_1, dite_eq_left h, if_pos hE]
  have e92 : B.data.toList[t]'(by simp; omega) = 92 := UInt8.toNat_inj.mp (by rw [hc]; rfl)
  have e117 : B.data.toList[t + 1]'(by simp; omega) = 117 := UInt8.toNat_inj.mp (by rw [hu]; rfl)
  simp only [uget_eq B _ (by rw [uN_toNat hp (by omega)]; omega) h, uN_toNat hp (show t < 2 ^ 64 by omega), e92,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, uN_succ, byteAt_list hp (t + 1) (by omega), e117]
  simp only [show ((117 : UInt8) == 34) = false from rfl, show ((117 : UInt8) == 92) = false from rfl,
    show ((117 : UInt8) == 47) = false from rfl, show ((117 : UInt8) == 98) = false from rfl,
    show ((117 : UInt8) == 102) = false from rfl, show ((117 : UInt8) == 110) = false from rfl,
    show ((117 : UInt8) == 114) = false from rfl, show ((117 : UInt8) == 116) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
  rw [hex4_eq hp (t + 1 + 1) (by omega) h0 h1 h2 h3]
  simp only [← hv]
  have hvN : (UInt32.ofNat v).toNat = v := by rw [UInt32.toNat_ofNat']; omega
  have : (decide (UInt32.ofNat v < 55296) || decide (57344 ≤ UInt32.ofNat v)) = true := by
    rcases hs with hs | hs
    · simp [UInt32.lt_iff_toNat_lt, hvN, hs]
    · simp [UInt32.le_iff_toNat_le, hvN, hs]
  have hj : USize.ofNat t < USize.ofNat (t + 1 + 1 + 1 + 1 + 1 + 1) := by
    rw [USize.lt_iff_toNat_lt, uN_toNat hp (by omega), uN_toNat hp (by omega)]; omega
  simp only [this, ↓reduceIte, dite_eq_left hj, utf8Of_eq v hvl hs]

theorem ba_nil (acc : ByteArray) : acc ++ ([] : List UInt8).toByteArray = acc := by
  apply ByteArray.ext; simp [ByteArray.data_append, List.data_toByteArray]

theorem ba_assoc (acc : ByteArray) (x y : List UInt8) :
    acc ++ x.toByteArray ++ y.toByteArray = acc ++ (x ++ y).toByteArray := by
  apply ByteArray.ext; simp [ByteArray.data_append, List.data_toByteArray]

theorem ba_push (acc : ByteArray) (c : UInt8) (y : List UInt8) :
    acc.push c ++ y.toByteArray = acc ++ (c :: y).toByteArray := by
  apply ByteArray.ext; simp [ByteArray.data_append, ByteArray.data_push, List.data_toByteArray]

theorem unesc_raws (hp : Plat B) (E : USize) (hEB : E = B.usize) (m : Nat) : ∀ (t : Nat) (acc : ByteArray)
    (ht : t + m ≤ B.size), (∀ r (hr : r < m), (B.data.toList[t + r]'(by simp; omega)) ≠ 92) →
    unescape B (USize.ofNat t) E acc =
      unescape B (USize.ofNat (t + m)) E (acc ++ ((B.data.toList.drop t).take m).toByteArray) := by
  induction m with
  | zero => intro t acc _ _; simp [ba_nil]
  | succ m ih =>
    intro t acc ht h
    have hS := hp.size
    rw [unesc_raw hp t (by omega) E acc (by rw [hEB]; exact uN_lt hp (by omega)) (h 0 (by omega)),
      ih (t + 1) _ (by omega) (fun r hr => by have := h (r + 1) (by omega); simp only [show t + (r + 1) = t + 1 + r by omega] at this; exact this),
      ba_push, show t + 1 + m = t + (m + 1) by omega]
    congr 2
    rw [List.drop_eq_getElem_cons (i := t) (by simp; omega)]
    simp

/-- **`unescape` after a walk**: the body `B` is `bs` from `a` to `e`; the walk from `a + t` decodes
to `out`. -/
theorem unesc_walk (hp : Plat B) (bs : List UInt8) (a e : Nat) (hBs : B.size = e - a)
    (hBL : ∀ t (ht : t < B.size), (B.data.toList[t]'(by simpa using ht)).toNat = bAtL bs (a + t))
    {x : Nat} {out : List UInt8} (hw : Walk bs x e out) :
    ∀ t, x = a + t → ∀ acc, unescape B (USize.ofNat t) B.usize acc = String.fromUTF8? (acc ++ out.toByteArray) := by
  have hS := hp.size
  induction hw with
  | nil =>
    intro t ht acc
    rw [unesc_end t _ acc (by rw [hp.lt_iff, uN_toNat hp (by omega)]; omega), ba_nil]
  | @cons x k e o out ht hw ih =>
    intro t hxt acc
    have F := ht.facts
    have hle := hw.le
    have hBk : t + k ≤ B.size := by omega
    have hB0 : (B.data.toList[t]'(by simp; omega)).toNat = bAtL bs x := by
      rw [hBL t (by omega), hxt]
    have hBi : ∀ r (hr : r < k), (B.data.toList[t + r]'(by simp; omega)).toNat = bAtL bs (x + r) := by
      intro r hr; rw [hBL (t + r) (by omega), hxt, Nat.add_assoc]
    cases ht with
    | ch k hk h0 =>
      have hs := (F.2.2.2.2 (by simp only [List.length_take, List.length_drop]; have := F.1; omega)).2
      have hseg : (B.data.toList.drop t).take k = (bs.drop x).take k := by
        apply List.ext_getElem
        · simp; have := F.1; omega
        · intro r h1 h2
          simp only [List.getElem_take, List.getElem_drop]
          apply UInt8.toNat_inj.mp
          simp at h1
          rw [hBi r (by omega), getElem_of_bAtL]
      rw [unesc_raws hp _ rfl k t acc hBk (fun r hr => by
          intro e; have := hs.2 (x + r) (by have := F.1; omega) (by omega) (by omega)
          rw [getElem_of_bAtL, ← hBi r hr, e] at this; simp [isStrN] at this),
        hseg, ih hBs (t + k) (by omega), ba_assoc]
    | esc h92 hs =>
      rw [unesc_simple hp t (by omega) _ acc (uN_lt hp (by omega)) (by rw [hB0]; exact h92)
          (by rw [hBi 1 (by omega)]; exact hs), ih hBs (t + 2) (by omega), ba_assoc, hBi 1 (by omega)]
    | uni h92 hu hx hs =>
      obtain ⟨x0, x1, x2, x3⟩ := hx
      have q : ∀ r (hr : r < 4), (B.data.toList[t + 2 + r]'(by have := hBk; simp; omega)).toNat = bAtL bs (x + 2 + r) := by
        intro r hr; have := hBi (2 + r) (by omega); simp only [← Nat.add_assoc] at this; exact this
      rw [unesc_uni hp t (by omega) _ acc (uN_lt hp (by omega)) (by rw [hB0]; exact h92)
          (by rw [hBi 1 (by omega)]; exact hu) (by rw [q 0 (by omega)]; exact x0) (by rw [q 1 (by omega)]; exact x1)
          (by rw [q 2 (by omega)]; exact x2) (by rw [q 3 (by omega)]; exact x3) (hex4N bs (x + 2))
          (by rw [q 0 (by omega), q 1 (by omega), q 2 (by omega), q 3 (by omega)]; rfl) hs,
        ih hBs (t + 6) (by omega), ba_assoc]

end

/-! ## One token from six bytes, as numbers -/

/-- The length of the UTF-8 encoding of `v < U+10000`. -/
def encDl (v : Nat) : Nat := if v < 128 then 1 else if v < 2048 then 2 else 3

/-- The UTF-8 encoding of `v < U+10000`, little-endian in a word. -/
def encDw (v : Nat) : Nat :=
  if v < 128 then v else if v < 2048 then (192 + v / 64) + (128 + v % 64) * 256
  else (224 + v / 4096) + (128 + v / 64 % 64) * 256 + (128 + v % 64) * 65536

/-- The token from its first six bytes: its length (`0`: none), its decoded length and its decoded
bytes, little-endian in a word. -/
def tokN (c u1 u2 u3 u4 u5 : Nat) : Nat × Nat × Nat :=
  if c = 92 then
    if simpN u1 ≠ 0 then (2, 1, simpN u1)
    else if u1 = 117 ∧ hexN u2 < 16 ∧ hexN u3 < 16 ∧ hexN u4 < 16 ∧ hexN u5 < 16 then
      if hexN u2 * 4096 + hexN u3 * 256 + hexN u4 * 16 + hexN u5 < 55296 ∨
          57344 ≤ hexN u2 * 4096 + hexN u3 * 256 + hexN u4 * 16 + hexN u5 then
        (6, encDl (hexN u2 * 4096 + hexN u3 * 256 + hexN u4 * 16 + hexN u5),
          encDw (hexN u2 * 4096 + hexN u3 * 256 + hexN u4 * 16 + hexN u5))
      else (stepN c u1 u2 u3, stepN c u1 u2 u3, c + u1 * 256 + u2 * 65536 + u3 * 16777216)
    else (stepN c u1 u2 u3, stepN c u1 u2 u3, c + u1 * 256 + u2 * 65536 + u3 * 16777216)
  else (stepN c u1 u2 u3, stepN c u1 u2 u3, c + u1 * 256 + u2 * 65536 + u3 * 16777216)

/-- `tokN` at position `j` of a list. -/
def tokL (bs : List UInt8) (j : Nat) : Nat × Nat × Nat :=
  tokN (bAtL bs j) (bAtL bs (j + 1)) (bAtL bs (j + 2)) (bAtL bs (j + 3)) (bAtL bs (j + 4)) (bAtL bs (j + 5))

theorem stepN_le4 (a b c d : Nat) : stepN a b c d ≤ 4 := by
  unfold stepN
  by_cases h1 : P1 a
  · have n2 : ¬ P2 a b := by omega
    have n3 : ¬ P3 a b c := by omega
    have n4 : ¬ P4 a b c d := by omega
    rw [if_pos h1, if_neg n2, if_neg n3, if_neg n4]; omega
  by_cases h2 : P2 a b
  · have n3 : ¬ P3 a b c := by omega
    have n4 : ¬ P4 a b c d := by omega
    rw [if_neg h1, if_pos h2, if_neg n3, if_neg n4]; omega
  by_cases h3 : P3 a b c
  · have n4 : ¬ P4 a b c d := by omega
    rw [if_neg h1, if_neg h2, if_pos h3, if_neg n4]; omega
  rw [if_neg h1, if_neg h2, if_neg h3]; split <;> omega

theorem stepN_92 (b c d : Nat) : stepN 92 b c d = 0 := by
  unfold stepN; simp

theorem bytes4 (c u1 u2 u3 m : Nat) (h0 : c < 256) (h1 : u1 < 256) (h2 : u2 < 256) (h3 : u3 < 256) (hm : m < 4) :
    (c + u1 * 256 + u2 * 65536 + u3 * 16777216) / 256 ^ m % 256 =
      if m = 0 then c else if m = 1 then u1 else if m = 2 then u2 else u3 := by
  obtain rfl | rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  all_goals simp only [show (256 : Nat) ^ 0 = 1 from rfl, show (256 : Nat) ^ 1 = 256 from rfl,
    show (256 : Nat) ^ 2 = 65536 from rfl, show (256 : Nat) ^ 3 = 16777216 from rfl] ; simp; omega

theorem encN_bytes (v : Nat) (hv : v < 65536) : (encN v).length = encDl v ∧
    ∀ m (hm : m < (encN v).length), ((encN v)[m]).toNat = encDw v / 256 ^ m % 256 := by
  have e2 : v % 64 < 64 := Nat.mod_lt _ (by decide)
  have e3 : v / 64 % 64 < 64 := Nat.mod_lt _ (by decide)
  by_cases a1 : v < 128
  · refine ⟨by simp [encN, encDl, a1], fun m hm => ?_⟩
    simp [encN, a1] at hm; subst hm; simp [encN, encDw, a1, UInt8.toNat_ofNat']
  by_cases a2 : v < 2048
  · refine ⟨by simp [encN, encDl, a1, a2], fun m hm => ?_⟩
    simp [encN, a1, a2] at hm
    rw [show encDw v = (192 + v / 64) + (128 + v % 64) * 256 + 0 * 65536 + 0 * 16777216 by simp [encDw, a1, a2],
      bytes4 _ _ _ _ m (by omega) (by omega) (by omega) (by omega) (by omega)]
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · simp [encN, a1, a2, UInt8.toNat_ofNat']; omega
    · simp [encN, a1, a2, UInt8.toNat_ofNat']; omega
  · refine ⟨by simp [encN, encDl, a1, a2], fun m hm => ?_⟩
    simp [encN, a1, a2] at hm
    rw [show encDw v = (224 + v / 4096) + (128 + v / 64 % 64) * 256 + (128 + v % 64) * 65536 + 0 * 16777216 by
        simp [encDw, a1, a2],
      bytes4 _ _ _ _ m (by omega) (by omega) (by omega) (by omega) (by omega)]
    obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    · simp [encN, a1, a2, UInt8.toNat_ofNat']; omega
    · simp [encN, a1, a2, UInt8.toNat_ofNat']; omega
    · simp [encN, a1, a2, UInt8.toNat_ofNat']; omega

theorem encDw_lt (v : Nat) (hv : v < 65536) : encDw v < 2 ^ 32 := by
  unfold encDw; split
  · omega
  · split
    · have : v / 64 < 32 := by omega
      have : v % 64 < 64 := Nat.mod_lt _ (by decide)
      omega
    · have : v / 4096 < 16 := by omega
      have : v % 64 < 64 := Nat.mod_lt _ (by decide)
      have : v / 64 % 64 < 64 := Nat.mod_lt _ (by decide)
      omega

theorem tokN_dw (c u1 u2 u3 u4 u5 : Nat) (h0 : c < 256) (h1 : u1 < 256) (h2 : u2 < 256) (h3 : u3 < 256) :
    (tokN c u1 u2 u3 u4 u5).2.2 < 2 ^ 32 := by
  have hb : c + u1 * 256 + u2 * 65536 + u3 * 16777216 < 2 ^ 32 := by omega
  unfold tokN
  by_cases c92 : c = 92
  · rw [if_pos c92]
    by_cases hs : simpN u1 ≠ 0
    · rw [if_pos hs]; have := simpN_ne hs; simp only; omega
    rw [if_neg hs]
    by_cases hu : u1 = 117 ∧ hexN u2 < 16 ∧ hexN u3 < 16 ∧ hexN u4 < 16 ∧ hexN u5 < 16
    · rw [if_pos hu]
      split
      · simp only; exact encDw_lt _ (by omega)
      · exact hb
    · rw [if_neg hu]; exact hb
  · rw [if_neg c92]; exact hb

theorem tokN_dl (c u1 u2 u3 u4 u5 : Nat) : (tokN c u1 u2 u3 u4 u5).2.1 ≤ 4 := by
  have := stepN_le4 c u1 u2 u3
  unfold tokN encDl
  by_cases c92 : c = 92
  · rw [if_pos c92]
    by_cases hs : simpN u1 ≠ 0
    · rw [if_pos hs]; simp only; omega
    rw [if_neg hs]
    by_cases hu : u1 = 117 ∧ hexN u2 < 16 ∧ hexN u3 < 16 ∧ hexN u4 < 16 ∧ hexN u5 < 16
    · rw [if_pos hu]
      split
      · simp only; split; omega; split <;> omega
      · exact this
    · rw [if_neg hu]; exact this
  · rw [if_neg c92]; exact this

theorem tokN_uk (c u1 u2 u3 u4 u5 : Nat) : (tokN c u1 u2 u3 u4 u5).1 ≤ 6 := by
  have := stepN_le4 c u1 u2 u3
  unfold tokN
  by_cases c92 : c = 92
  · rw [if_pos c92]
    by_cases hs : simpN u1 ≠ 0
    · rw [if_pos hs]; simp only; omega
    rw [if_neg hs]
    by_cases hu : u1 = 117 ∧ hexN u2 < 16 ∧ hexN u3 < 16 ∧ hexN u4 < 16 ∧ hexN u5 < 16
    · rw [if_pos hu]
      split
      · simp only; omega
      · simp only; omega
    · rw [if_neg hu]; simp only; omega
  · rw [if_neg c92]; simp only; omega

/-- **A token from its six bytes**: a nonzero length is a token, its decoding the word's first
bytes. -/
theorem tokL_ok (bs : List UInt8) (j : Nat) (h : (tokL bs j).1 ≠ 0) :
    ∃ out, Tok bs j (tokL bs j).1 out ∧ out.length = (tokL bs j).2.1 ∧
      ∀ m (hm : m < out.length), (out[m]).toNat = (tokL bs j).2.2 / 256 ^ m % 256 := by
  have h0 := UInt8.toNat_lt (byteL bs j)
  have h1 := UInt8.toNat_lt (byteL bs (j + 1))
  have h2 := UInt8.toNat_lt (byteL bs (j + 2))
  have h3 := UInt8.toNat_lt (byteL bs (j + 3))
  -- the character case
  have hch : stepL bs j ≠ 0 → ∃ out, Tok bs j (stepL bs j) out ∧ out.length = stepL bs j ∧
      ∀ m (hm : m < out.length), (out[m]).toNat = (bAtL bs j + bAtL bs (j + 1) * 256 + bAtL bs (j + 2) * 65536 +
        bAtL bs (j + 3) * 16777216) / 256 ^ m % 256 := by
    intro hs
    obtain ⟨hl, -⟩ := stepL_ok bs j hs
    have h4 : stepL bs j ≤ 4 := stepN_le4 _ _ _ _
    refine ⟨_, Tok.ch _ rfl hs, by simp only [List.length_take, List.length_drop]; omega, fun m hm => ?_⟩
    simp only [List.length_take, List.length_drop] at hm
    rw [bytes4 _ _ _ _ m h0 h1 h2 h3 (by omega)]
    simp only [List.getElem_take, List.getElem_drop]
    rw [getElem_of_bAtL]
    obtain rfl | rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    all_goals simp
  unfold tokL at h ⊢
  unfold tokN at h ⊢
  by_cases c92 : bAtL bs j = 92
  · rw [if_pos c92] at h ⊢
    by_cases hs : simpN (bAtL bs (j + 1)) ≠ 0
    · rw [if_pos hs]
      have := simpN_ne hs
      refine ⟨_, Tok.esc c92 hs, rfl, fun m hm => ?_⟩
      simp at hm; subst hm; simp [UInt8.toNat_ofNat']; try omega
    rw [if_neg hs] at h ⊢
    by_cases hu : bAtL bs (j + 1) = 117 ∧ hexN (bAtL bs (j + 2)) < 16 ∧ hexN (bAtL bs (j + 3)) < 16 ∧
        hexN (bAtL bs (j + 4)) < 16 ∧ hexN (bAtL bs (j + 5)) < 16
    · rw [if_pos hu] at h ⊢
      have hx : Hex4 bs (j + 2) := ⟨hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2⟩
      have hv : hex4N bs (j + 2) = hexN (bAtL bs (j + 2)) * 4096 + hexN (bAtL bs (j + 3)) * 256 +
          hexN (bAtL bs (j + 4)) * 16 + hexN (bAtL bs (j + 5)) := rfl
      by_cases hn : hexN (bAtL bs (j + 2)) * 4096 + hexN (bAtL bs (j + 3)) * 256 + hexN (bAtL bs (j + 4)) * 16 +
          hexN (bAtL bs (j + 5)) < 55296 ∨ 57344 ≤ hexN (bAtL bs (j + 2)) * 4096 + hexN (bAtL bs (j + 3)) * 256 +
          hexN (bAtL bs (j + 4)) * 16 + hexN (bAtL bs (j + 5))
      · rw [if_pos hn]
        have hl := hex4N_lt hx
        rw [← hv] at hn ⊢
        obtain ⟨E1, E2⟩ := encN_bytes _ hl
        exact ⟨_, Tok.uni c92 hu.1 hx hn, E1, E2⟩
      · rw [if_neg hn] at h ⊢; exact hch h
    · rw [if_neg hu] at h ⊢; exact hch h
  · rw [if_neg c92] at h ⊢; exact hch h

end ConPanqueque.Scan
