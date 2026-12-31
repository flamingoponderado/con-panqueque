import ConPanqueque.Scan.Utf8

/-! # String bodies with escapes: the list model

A string body is walked token by token (`Tok`): a UTF-8 character as `Scan/Utf8.lean` walks it (no
control byte, `"` or `\`), a simple escape `\" \\ \/ \b \f \n \r \t`, a `\uXXXX` escape whose value is
not a surrogate, or a surrogate pair `\uD8xx\uDCxx` (high then low), which is one character above
`U+FFFF` (`Pair`).  con-leche rejects every other surrogate, and so does the Pancake scanner.
`Walk bs a e out`: the tokens cover `[a, e)` and decode to `out`.

Against con-leche (`ConLeche.Frontend.Scan.Scanner.lean`): a walked body ending at a closing quote is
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

instance (bs : List UInt8) (j : Nat) : Decidable (Hex4 bs j) := by unfold Hex4; infer_instance

/-- The UTF-8 bytes of a code point from `U+10000` on. -/
def enc4N (v : Nat) : List UInt8 :=
  [UInt8.ofNat (v / 262144 + 240), UInt8.ofNat (v / 4096 % 64 + 128), UInt8.ofNat (v / 64 % 64 + 128),
    UInt8.ofNat (v % 64 + 128)]

/-- A surrogate pair escape at `j`: `\uXXXX\uYYYY`, a high surrogate and a low one. -/
def Pair (bs : List UInt8) (j : Nat) : Prop :=
  (bAtL bs j = 92 ∧ bAtL bs (j + 1) = 117 ∧ Hex4 bs (j + 2)) ∧
  (55296 ≤ hex4N bs (j + 2) ∧ hex4N bs (j + 2) < 56320) ∧
  (bAtL bs (j + 6) = 92 ∧ bAtL bs (j + 7) = 117 ∧ Hex4 bs (j + 8)) ∧
  (56320 ≤ hex4N bs (j + 8) ∧ hex4N bs (j + 8) < 57344)

instance (bs : List UInt8) (j : Nat) : Decidable (Pair bs j) := by unfold Pair; infer_instance

/-- The code point of the surrogate pair `u`, `u2`. -/
def pairV (u u2 : Nat) : Nat := 65536 + (u - 55296) * 1024 + (u2 - 56320)

/-- The code point of the surrogate pair escape at `j`. -/
def pairL (bs : List UInt8) (j : Nat) : Nat := pairV (hex4N bs (j + 2)) (hex4N bs (j + 8))

/-- A token at `j`: its length and its decoded bytes. -/
inductive Tok (bs : List UInt8) (j : Nat) : Nat → List UInt8 → Prop
  | ch (k : Nat) (hk : stepL bs j = k) (h0 : k ≠ 0) : Tok bs j k ((bs.drop j).take k)
  | esc (h92 : bAtL bs j = 92) (hs : simpN (bAtL bs (j + 1)) ≠ 0) :
      Tok bs j 2 [UInt8.ofNat (simpN (bAtL bs (j + 1)))]
  | uni (h92 : bAtL bs j = 92) (hu : bAtL bs (j + 1) = 117) (hx : Hex4 bs (j + 2))
      (hs : hex4N bs (j + 2) < 55296 ∨ 57344 ≤ hex4N bs (j + 2)) : Tok bs j 6 (encN (hex4N bs (j + 2)))
  | pair (hp : Pair bs j) : Tok bs j 12 (enc4N (pairL bs j))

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

theorem enc4N_valid (v : Nat) (h1 : 65536 ≤ v) (h2 : v < 1114112) : ValidL (enc4N v) := by
  unfold enc4N
  exact enc4 _ _ _ _ (by simp [UInt8.toNat_ofNat']; omega) (by simp [UInt8.toNat_ofNat']; omega)
    (by simp [UInt8.toNat_ofNat']; omega) (by simp [UInt8.toNat_ofNat']; omega)
    (by simp [UInt8.toNat_ofNat']; omega) (by simp [UInt8.toNat_ofNat']; omega)
    (by simp [UInt8.toNat_ofNat']; omega) (by simp [UInt8.toNat_ofNat']; omega)
    (by simp [UInt8.toNat_ofNat']; omega) (by simp [UInt8.toNat_ofNat']; omega)

theorem Pair.range {bs : List UInt8} {j : Nat} (h : Pair bs j) : 65536 ≤ pairL bs j ∧ pairL bs j < 1114112 := by
  obtain ⟨-, h1, -, h2⟩ := h; unfold pairL pairV; omega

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
  | pair hp =>
    have := hp.2.2.1.2.2.range
    exact ⟨by omega, by omega, by simp [enc4N], enc4N_valid _ hp.range.1 hp.range.2, fun h => by simp [enc4N] at h⟩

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
      | pair hp => exact ⟨a, Nat.le_refl _, by omega, hp.1.1⟩

/-! ## Against con-leche's `strClose`, `hasEscape` and `unescapeGo` -/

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

/-- `strClose` passes a `\uXXXX` escape. -/
theorem sc_uni (hp : Plat b) (a : Nat) (h92 : bAtL b.data.toList a = 92) (hu : bAtL b.data.toList (a + 1) = 117)
    (hx : Hex4 b.data.toList (a + 2)) : strClose b (USize.ofNat a) = strClose b (USize.ofNat (a + 6)) := by
  have R := hx.range
  rw [sc_esc hp a (by simp at R; omega) (by rw [getElem_of_bAtL]; exact h92) (by rw [getElem_of_bAtL]; omega)]
  refine sc_seg hp 4 (a + 2) (by simp at R; omega) (fun r hr => ?_)
  have := R.2 r hr
  rw [getElem_of_bAtL]
  exact isStrN_of _ (by omega) (by omega) this.2.2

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
    | uni h92 hu hx hs => exact sc_uni hp a h92 hu hx
    | pair h => rw [sc_uni hp a h.1.1 h.1.2.1 h.1.2.2]; exact sc_uni hp (a + 6) h.2.2.1.1 h.2.2.1.2.1 h.2.2.1.2.2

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
    rw [ite_eq_left (by rw [USize.lt_iff_toNat_lt, uN_toNat hp (by omega), uN_toNat hp (by omega)]; omega)]
    rw [uget_eq b _ (by rw [uN_toNat hp (by omega)]; omega) (uN_lt hp (by omega))]
    simp only [uN_toNat hp (show j < 2 ^ 64 by omega)]
    have e : b.data.toList[j]'(by simp; omega) = 92 := UInt8.toNat_inj.mp (by rw [h92]; rfl)
    simp [e]
  | succ d ih =>
    intro j hd hj
    rw [hasEscape, dite_eq_left (uN_lt hp (by omega))]
    rw [ite_eq_left (by rw [USize.lt_iff_toNat_lt, uN_toNat hp (by omega), uN_toNat hp (by omega)]; omega)]
    split
    · rfl
    · rw [uN_succ]; exact ih (j + 1) (by omega) (by omega)

end

/-! ## `unescapeGo` -/

/-- `encN` is the UTF-8 encoding of the character with that code. -/
theorem encN_char (v : Nat) (h1 : v < 65536) (h2 : v < 55296 ∨ 57344 ≤ v) :
    String.utf8EncodeChar (Char.ofNat v) = encN v := by
  simp only [String.utf8EncodeChar, toNat_charOfNat v (by omega), encN]
  by_cases a1 : v < 128
  · rw [ite_eq_left (by omega), ite_eq_left a1]
  · rw [ite_eq_right (by omega), ite_eq_right a1]
    by_cases a2 : v < 2048
    · rw [ite_eq_left (by omega), ite_eq_left a2]
      congr 2; omega
    · rw [ite_eq_right (by omega), ite_eq_right a2, ite_eq_left (by omega)]
      congr 2; omega

/-- The bytes of a string with one more character. -/
theorem push_bytes (acc : String) (v : Nat) (h1 : v < 65536) (h2 : v < 55296 ∨ 57344 ≤ v) :
    (acc.push (Char.ofNat v)).toUTF8.data.toList = acc.toUTF8.data.toList ++ encN v := by
  simp only [String.toUTF8, String.toByteArray_push, List.utf8Encode, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, encN_char v h1 h2]
  simp [ByteArray.data_append]

theorem enc4N_char (v : Nat) (h1 : 65536 ≤ v) (h2 : v < 1114112) :
    String.utf8EncodeChar (Char.ofNat v) = enc4N v := by
  simp only [String.utf8EncodeChar, toNat_charOfNat v (by omega), enc4N]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 2; omega

theorem push_bytes4 (acc : String) (v : Nat) (h1 : 65536 ≤ v) (h2 : v < 1114112) :
    (acc.push (Char.ofNat v)).toUTF8.data.toList = acc.toUTF8.data.toList ++ enc4N v := by
  simp only [String.toUTF8, String.toByteArray_push, List.utf8Encode, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, enc4N_char v h1 h2]
  simp [ByteArray.data_append]

set_option maxRecDepth 10000 in
theorem hexVal_eq' : ∀ n, n < 256 → hexN n < 16 → hexVal (UInt8.ofNat n) = some (hexN n) := by
  decide

theorem hexVal_eq (c : UInt8) (h : hexN c.toNat < 16) : hexVal c = some (hexN c.toNat) := by
  have := hexVal_eq' c.toNat c.toNat_lt h
  rwa [UInt8.ofNat_toNat] at this

set_option maxRecDepth 10000 in
theorem escChar_eq' : ∀ n, n < 256 → simpN n ≠ 0 → escChar (UInt8.ofNat n) = some (simpN n) := by
  decide

theorem escChar_eq (c : UInt8) (h : simpN c.toNat ≠ 0) : escChar c = some (simpN c.toNat) := by
  have := escChar_eq' c.toNat c.toNat_lt h
  rwa [UInt8.ofNat_toNat] at this

theorem simpN_117 : simpN 117 = 0 := by decide

/-- A walk starts with a run without a backslash, up to a backslash or the walk's end. -/
theorem Walk.split {bs : List UInt8} {a e : Nat} {out : List UInt8} (h : Walk bs a e out) :
    ∃ m out2, a ≤ m ∧ m ≤ e ∧ SegOK bs a m ∧ Walk bs m e out2 ∧ out = (bs.drop a).take (m - a) ++ out2 ∧
      (m = e ∨ bAtL bs m = 92) ∧ (a < e → bAtL bs a ≠ 92 → a < m) := by
  induction h with
  | nil a =>
    exact ⟨a, [], Nat.le_refl _, Nat.le_refl _, segOK_refl .., .nil a, by simp, Or.inl rfl, fun h => absurd h (Nat.lt_irrefl _)⟩
  | @cons a k e o out ht hw ih =>
    have F := ht.facts
    have W : Walk bs a e (o ++ out) := .cons ht hw
    have stop : bAtL bs a = 92 → _ := fun h92 =>
      (⟨a, o ++ out, Nat.le_refl _, W.le, segOK_refl .., W, by simp, Or.inr h92, fun _ h => absurd h92 h⟩ :
        ∃ m out2, a ≤ m ∧ m ≤ e ∧ SegOK bs a m ∧ Walk bs m e out2 ∧ o ++ out = (bs.drop a).take (m - a) ++ out2 ∧
          (m = e ∨ bAtL bs m = 92) ∧ (a < e → bAtL bs a ≠ 92 → a < m))
    cases ht with
    | ch k hk h0 =>
      obtain ⟨m, out2, h1, h2, h3, h4, h5, h6, -⟩ := ih
      have hs := (F.2.2.2.2 (by simp only [List.length_take, List.length_drop]; have := F.1; omega)).2
      refine ⟨m, out2, by omega, h2, segOK_trans hs h3 (by omega) h1, h4, ?_, h6, fun _ _ => by omega⟩
      rw [h5, show m - a = k + (m - (a + k)) by omega, List.take_add, List.drop_drop, List.append_assoc]
    | esc h92 hs => exact stop h92
    | uni h92 hu hx hs => exact stop h92
    | pair hp => exact stop hp.1.1

section
variable {B : ByteArray}

theorem runEnd_run (hp : Plat B) (m : Nat) : ∀ (t : Nat) (ht : t + m ≤ B.size),
    (∀ r (hr : r < m), (B.data.toList[t + r]'(by simp; omega)).toNat ≠ 92) →
    (t + m = B.size ∨ bAtL B.data.toList (t + m) = 92) → runEnd B (USize.ofNat t) = USize.ofNat (t + m) := by
  have hS := hp.size
  induction m with
  | zero =>
    intro t ht _ he
    rw [runEnd]
    split
    · rename_i h
      have hl : t < B.size := by rw [hp.lt_iff, uN_toNat hp (by omega)] at h; exact h
      rcases he with he | he
      · omega
      · rw [uget_eq B _ (by rw [uN_toNat hp (by omega)]; exact hl) h]
        simp only [uN_toNat hp (show t < 2 ^ 64 by omega)]
        have e92 : B.data.toList[t]'(by simpa using hl) = 92 := UInt8.toNat_inj.mp (by
          rw [getElem_of_bAtL]; exact he)
        simp [e92]
    · rfl
  | succ m ih =>
    intro t ht h he
    have h1 : USize.ofNat t < B.usize := uN_lt hp (by omega)
    rw [runEnd, dite_eq_left h1, uget_eq B _ (by rw [uN_toNat hp (by omega)]; omega) h1]
    simp only [uN_toNat hp (show t < 2 ^ 64 by omega)]
    have n92 : (B.data.toList[t]'(by simp; omega) == 92) = false := byteN_ne _ 92 (by decide) (h 0 (by omega))
    simp only [n92, Bool.false_eq_true, ↓reduceIte, uN_succ]
    rw [ih (t + 1) (by omega)
      (fun r hr => by have := h (r + 1) (by omega); simp only [show t + (r + 1) = t + 1 + r by omega] at this; exact this)
      (by rw [show t + 1 + m = t + (m + 1) by omega]; exact he), show t + 1 + m = t + (m + 1) by omega]

theorem unesc_end (hp : Plat B) (t : Nat) (acc : String) (ht : B.size ≤ t) (htl : t < 2 ^ 64) :
    unescapeGo B (USize.ofNat t) acc = .ok acc := by
  rw [unescapeGo.eq_1, dite_eq_right (by rw [hp.lt_iff, uN_toNat hp htl]; omega)]

theorem byteAt_list (hp : Plat B) (p : Nat) (hp' : p < B.size) :
    byteAt B (USize.ofNat p) = B.data.toList[p]'(by simpa using hp') := by
  rw [byteAt_eq hp, uN_toNat hp (by have := hp.size; omega), List.getElem?_eq_getElem]; rfl

theorem uN_ltN (hp : Plat B) {x y : Nat} (h : x < y) (hy : y < 2 ^ 64) : USize.ofNat x < USize.ofNat y := by
  rw [USize.lt_iff_toNat_lt, uN_toNat hp (by omega), uN_toNat hp hy]; exact h

/-- A raw run. -/
theorem unesc_raw (hp : Plat B) (t m : Nat) (hm : 0 < m) (ht : t + m ≤ B.size) (acc : String)
    (hc : ∀ r (hr : r < m), (B.data.toList[t + r]'(by simp; omega)).toNat ≠ 92)
    (he : t + m = B.size ∨ bAtL B.data.toList (t + m) = 92)
    (hv : ValidL ((B.data.toList.drop t).take m)) :
    ∃ s : String, unescapeGo B (USize.ofNat t) acc = unescapeGo B (USize.ofNat (t + m)) (acc ++ s) ∧
      s.toUTF8.data.toList = (B.data.toList.drop t).take m := by
  have hS := hp.size
  have h : USize.ofNat t < B.usize := uN_lt hp (by omega)
  have hx : (B.extract t (t + m)).data.toList = (B.data.toList.drop t).take m := by
    rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, Nat.add_sub_cancel_left]
  have hval : ByteArray.IsValidUTF8 (B.extract t (t + m)) := ValidL.isValid _ (by rw [hx]; exact hv)
  refine ⟨String.fromUTF8 _ hval, ?_, hx⟩
  have hr : runEnd B (USize.ofNat (t + 1)) = USize.ofNat (t + m) := by
    have := runEnd_run hp (m - 1) (t + 1) (by omega)
      (fun r hr => by have := hc (r + 1) (by omega); simp only [show t + (r + 1) = t + 1 + r by omega] at this; exact this)
      (by rw [show t + 1 + (m - 1) = t + m by omega]; exact he)
    rwa [show t + 1 + (m - 1) = t + m by omega] at this
  rw [unescapeGo.eq_1, dite_eq_left h]
  simp only [uget_eq B _ (by rw [uN_toNat hp (by omega)]; omega) h, uN_toNat hp (show t < 2 ^ 64 by omega)]
  have n92 : (B.data.toList[t]'(by simp; omega) == 92) = false := byteN_ne _ 92 (by decide) (hc 0 hm)
  simp only [n92, Bool.false_eq_true, ↓reduceIte, uN_succ, hr, uN_toNat hp (show t + m < 2 ^ 64 by omega),
    String.fromUTF8?, dite_eq_left hval, dite_eq_left (uN_ltN hp (show t < t + m by omega) (by omega))]

theorem unesc_simple (hp : Plat B) (t : Nat) (ht : t + 1 < B.size) (acc : String)
    (hc : (B.data.toList[t]'(by simp; omega)).toNat = 92)
    (hs : simpN (B.data.toList[t + 1]'(by simpa using ht)).toNat ≠ 0) :
    unescapeGo B (USize.ofNat t) acc = unescapeGo B (USize.ofNat (t + 2))
      (acc.push (Char.ofNat (simpN (B.data.toList[t + 1]'(by simpa using ht)).toNat))) := by
  have h : USize.ofNat t < B.usize := uN_lt hp (by omega)
  have hS := hp.size
  rw [unescapeGo.eq_1, dite_eq_left h]
  have e92 : B.data.toList[t]'(by simp; omega) = 92 := UInt8.toNat_inj.mp (by rw [hc]; rfl)
  have n117 : (B.data.toList[t + 1]'(by simpa using ht) == 117) = false :=
    byteN_ne _ 117 (by decide) (fun h => hs (by rw [h]; decide))
  simp only [uget_eq B _ (by rw [uN_toNat hp (by omega)]; omega) h, uN_toNat hp (show t < 2 ^ 64 by omega), e92,
    beq_self_eq_true, ↓reduceIte, uN_succ, byteAt_list hp (t + 1) ht, n117, Bool.false_eq_true, escChar_eq _ hs,
    dite_eq_left (uN_ltN hp (show t < t + 1 + 1 by omega) (by omega))]

theorem hex4_eq (hp : Plat B) (t : Nat) (ht : t + 3 < B.size)
    (h0 : hexN (B.data.toList[t]'(by simp; omega)).toNat < 16)
    (h1 : hexN (B.data.toList[t + 1]'(by simp; omega)).toNat < 16)
    (h2 : hexN (B.data.toList[t + 2]'(by simp; omega)).toNat < 16)
    (h3 : hexN (B.data.toList[t + 3]'(by simp; omega)).toNat < 16) :
    hex4 B (USize.ofNat t) = some (hexN (B.data.toList[t]'(by simp; omega)).toNat * 4096 +
      hexN (B.data.toList[t + 1]'(by simp; omega)).toNat * 256 +
      hexN (B.data.toList[t + 2]'(by simp; omega)).toNat * 16 + hexN (B.data.toList[t + 3]'(by simp; omega)).toNat) := by
  rw [hex4.eq_1]
  simp only [uN_succ, byteAt_list hp t (by omega), byteAt_list hp (t + 1) (by omega),
    byteAt_list hp (t + 1 + 1) (by omega), byteAt_list hp (t + 1 + 1 + 1) (by omega)]
  simp only [hexVal_eq _ h0, hexVal_eq _ h1, hexVal_eq _ h2, hexVal_eq _ h3, Option.bind_eq_bind, Option.bind_some,
    Option.some.injEq]
  omega

theorem unesc_uni (hp : Plat B) (t : Nat) (ht : t + 5 < B.size) (acc : String)
    (hc : (B.data.toList[t]'(by simp; omega)).toNat = 92)
    (hu : (B.data.toList[t + 1]'(by simp; omega)).toNat = 117)
    (h0 : hexN (B.data.toList[t + 2]'(by simp; omega)).toNat < 16)
    (h1 : hexN (B.data.toList[t + 2 + 1]'(by simp; omega)).toNat < 16)
    (h2 : hexN (B.data.toList[t + 2 + 2]'(by simp; omega)).toNat < 16)
    (h3 : hexN (B.data.toList[t + 2 + 3]'(by simp; omega)).toNat < 16) (v : Nat)
    (hv : v = hexN (B.data.toList[t + 2]'(by simp; omega)).toNat * 4096 +
      hexN (B.data.toList[t + 2 + 1]'(by simp; omega)).toNat * 256 +
      hexN (B.data.toList[t + 2 + 2]'(by simp; omega)).toNat * 16 + hexN (B.data.toList[t + 2 + 3]'(by simp; omega)).toNat)
    (hs : v < 55296 ∨ 57344 ≤ v) :
    unescapeGo B (USize.ofNat t) acc = unescapeGo B (USize.ofNat (t + 6)) (acc.push (Char.ofNat v)) := by
  have h : USize.ofNat t < B.usize := uN_lt hp (by omega)
  have hS := hp.size
  rw [unescapeGo.eq_1, dite_eq_left h]
  have e92 : B.data.toList[t]'(by simp; omega) = 92 := UInt8.toNat_inj.mp (by rw [hc]; rfl)
  have e117 : B.data.toList[t + 1]'(by simp; omega) = 117 := UInt8.toNat_inj.mp (by rw [hu]; rfl)
  simp only [uget_eq B _ (by rw [uN_toNat hp (by omega)]; omega) h, uN_toNat hp (show t < 2 ^ 64 by omega), e92,
    beq_self_eq_true, ↓reduceIte, uN_succ, byteAt_list hp (t + 1) (by omega), e117]
  rw [hex4_eq hp (t + 1 + 1) (by omega) h0 h1 h2 h3]
  simp only [← hv]
  have : (decide (v < 0xD800) || decide (0xE000 ≤ v)) = true := by
    rcases hs with hs | hs <;> simp <;> omega
  simp only [this, ↓reduceIte, dite_eq_left (uN_ltN hp (show t < t + 1 + 1 + 1 + 1 + 1 + 1 by omega) (by omega))]

/-- `hex4`, with the digits given by a list of numbers. -/
theorem hex4_val (hp : Plat B) (t : Nat) (ht : t + 3 < B.size) (bs : List UInt8) (x : Nat) (hx : Hex4 bs x)
    (hq : ∀ r (hr : r < 4), (B.data.toList[t + r]'(by simp; omega)).toNat = bAtL bs (x + r)) :
    hex4 B (USize.ofNat t) = some (hex4N bs x) := by
  obtain ⟨x0, x1, x2, x3⟩ := hx
  have q0 := hq 0 (by omega); have q1 := hq 1 (by omega); have q2 := hq 2 (by omega); have q3 := hq 3 (by omega)
  simp only [Nat.add_zero] at q0
  rw [hex4_eq hp t ht (by rw [q0]; exact x0) (by rw [q1]; exact x1) (by rw [q2]; exact x2) (by rw [q3]; exact x3),
    q0, q1, q2, q3]; rfl

/-- A surrogate pair. -/
theorem unesc_pair (hp : Plat B) (t : Nat) (ht : t + 11 < B.size) (acc : String) (bs : List UInt8) (x : Nat)
    (hq : ∀ r (hr : r < 12), (B.data.toList[t + r]'(by simp; omega)).toNat = bAtL bs (x + r)) (hP : Pair bs x) :
    unescapeGo B (USize.ofNat t) acc = unescapeGo B (USize.ofNat (t + 12)) (acc.push (Char.ofNat (pairL bs x))) := by
  obtain ⟨⟨h0, h1, hx⟩, hu, ⟨h6, h7, hx'⟩, hu'⟩ := hP
  have h : USize.ofNat t < B.usize := uN_lt hp (by omega)
  have hS := hp.size
  have g : ∀ r (hr : r < 12) (k : Nat), k < 256 → bAtL bs (x + r) = k →
      B.data.toList[t + r]'(by simp; omega) = UInt8.ofNat k := fun r hr k hk e =>
    UInt8.toNat_inj.mp (by rw [hq r hr, e, UInt8.toNat_ofNat']; omega)
  have e0 : B.data.toList[t]'(by simp; omega) = 92 := g 0 (by omega) 92 (by decide) h0
  have e1 : B.data.toList[t + 1]'(by simp; omega) = 117 := g 1 (by omega) 117 (by decide) h1
  have e6 : B.data.toList[t + 1 + 1 + 1 + 1 + 1 + 1]'(by simp; omega) = 92 := g 6 (by omega) 92 (by decide) h6
  have e7 : B.data.toList[t + 1 + 1 + 1 + 1 + 1 + 1 + 1]'(by simp; omega) = 117 := g 7 (by omega) 117 (by decide) h7
  have H1 := hex4_val hp (t + 1 + 1) (by omega) bs (x + 2) hx (fun r hr => by
    have := hq (2 + r) (by omega); simp only [← Nat.add_assoc] at this; exact this)
  have H2 := hex4_val hp (t + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (by omega) bs (x + 8) hx' (fun r hr => by
    have := hq (8 + r) (by omega); simp only [← Nat.add_assoc] at this; exact this)
  rw [unescapeGo.eq_1, dite_eq_left h]
  simp only [uget_eq B _ (by rw [uN_toNat hp (by omega)]; omega) h, uN_toNat hp (show t < 2 ^ 64 by omega), e0,
    beq_self_eq_true, ↓reduceIte, uN_succ, byteAt_list hp (t + 1) (by omega), e1, H1]
  have n1 : (decide (hex4N bs (x + 2) < 0xD800) || decide (0xE000 ≤ hex4N bs (x + 2))) = false := by
    simp; omega
  have n2 : ¬ 0xDC00 ≤ hex4N bs (x + 2) := by omega
  have n3 : (decide (0xDC00 ≤ hex4N bs (x + 8)) && decide (hex4N bs (x + 8) < 0xE000)) = true := by
    simp; omega
  simp only [n1, Bool.false_eq_true, ↓reduceIte, n2, byteAt_list hp (t + 1 + 1 + 1 + 1 + 1 + 1) (by omega), e6,
    byteAt_list hp (t + 1 + 1 + 1 + 1 + 1 + 1 + 1) (by omega), e7, beq_self_eq_true, Bool.and_self, H2, n3,
    dite_eq_left (uN_ltN hp (show t < t + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega) (by omega))]
  rfl

/-- **`unescapeGo` after a walk**: the body `B` is `bs` from `a` to `e`; the walk from `a + t` decodes
to `out`. -/
theorem unesc_walk (hp : Plat B) (bs : List UInt8) (a e : Nat) (hBs : B.size = e - a)
    (hBL : ∀ t (ht : t < B.size), (B.data.toList[t]'(by simpa using ht)).toNat = bAtL bs (a + t)) :
    ∀ n x (out : List UInt8), e - x = n → Walk bs x e out → ∀ t, x = a + t → ∀ acc : String,
      ∃ s : String, unescapeGo B (USize.ofNat t) acc = .ok s ∧
        s.toUTF8.data.toList = acc.toUTF8.data.toList ++ out := by
  have hS := hp.size
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro x out hn hw t hxt acc
    cases hw with
    | nil => exact ⟨acc, unesc_end hp t acc (by omega) (by omega), by simp⟩
    | @cons _ k _ o out ht hw =>
    have F := ht.facts
    have hle := hw.le
    have hBk : t + k ≤ B.size := by omega
    have hB0 : (B.data.toList[t]'(by simp; omega)).toNat = bAtL bs x := by
      rw [hBL t (by omega), hxt]
    have hBi : ∀ r (hr : r < k), (B.data.toList[t + r]'(by simp; omega)).toNat = bAtL bs (x + r) := by
      intro r hr; rw [hBL (t + r) (by omega), hxt, Nat.add_assoc]
    cases ht with
    | ch k hk h0 =>
      have hW : Walk bs x e ((bs.drop x).take k ++ out) := .cons (.ch k hk h0) hw
      have hx92 : bAtL bs x ≠ 92 := by
        have hs := (F.2.2.2.2 (by simp only [List.length_take, List.length_drop]; have := F.1; omega)).2
        have := hs.2 x (by have := F.1; omega) (by omega) (by omega)
        rw [getElem_of_bAtL] at this
        intro h; rw [h] at this; simp [isStrN] at this
      obtain ⟨m, out2, h1, h2, h3, h4, h5, h6, h7⟩ := hW.split
      have hxm := h7 (by omega) hx92
      have hbl : e ≤ bs.length := hW.bound (by omega)
      have hseg : (B.data.toList.drop t).take (m - x) = (bs.drop x).take (m - x) := by
        apply List.ext_getElem
        · simp; omega
        · intro r r1 r2
          simp only [List.getElem_take, List.getElem_drop]
          apply UInt8.toNat_inj.mp
          simp at r1
          rw [hBL (t + r) (by omega), getElem_of_bAtL, hxt, Nat.add_assoc]
      obtain ⟨s, e1, e2⟩ := unesc_raw hp t (m - x) (by omega) (by omega) acc
        (fun r hr h => by
          have := h3.2 (x + r) (by omega) (by omega) (by omega)
          rw [hBL (t + r) (by omega), ← Nat.add_assoc, ← hxt] at h
          rw [getElem_of_bAtL, h] at this; simp [isStrN] at this)
        (by
          rcases h6 with h6 | h6
          · left; omega
          · by_cases hme : m = e
            · left; omega
            · right
              rw [bAtL_eq (by simp; omega), hBL _ (by omega), show a + (t + (m - x)) = m by omega]; exact h6)
        (by rw [hseg]; exact h3.1)
      obtain ⟨s', e3, e4⟩ := ih (e - m) (by omega) m out2 rfl h4 (t + (m - x)) (by omega) (acc ++ s)
      refine ⟨s', e1.trans e3, ?_⟩
      rw [e4, h5, ← hseg, ← e2, ← List.append_assoc]
      simp [String.toUTF8, String.toByteArray_append, ByteArray.data_append]
    | esc h92 hs =>
      have hs' := simpN_ne hs
      obtain ⟨s, e1, e2⟩ := ih (e - (x + 2)) (by omega) (x + 2) out rfl hw (t + 2) (by omega)
        (acc.push (Char.ofNat (simpN (bAtL bs (x + 1)))))
      refine ⟨s, ?_, ?_⟩
      · rw [unesc_simple hp t (by omega) acc (by rw [hB0]; exact h92) (by rw [hBi 1 (by omega)]; exact hs),
          hBi 1 (by omega)]; exact e1
      · rw [e2, push_bytes _ _ (by omega) (by omega)]; simp [encN, hs'.2]
    | uni h92 hu hx hs =>
      have hl := hex4N_lt hx
      obtain ⟨x0, x1, x2, x3⟩ := hx
      have q : ∀ r (hr : r < 4), (B.data.toList[t + 2 + r]'(by have := hBk; simp; omega)).toNat = bAtL bs (x + 2 + r) := by
        intro r hr; have := hBi (2 + r) (by omega); simp only [← Nat.add_assoc] at this; exact this
      obtain ⟨s, e1, e2⟩ := ih (e - (x + 6)) (by omega) (x + 6) out rfl hw (t + 6) (by omega)
        (acc.push (Char.ofNat (hex4N bs (x + 2))))
      refine ⟨s, ?_, by rw [e2, push_bytes _ _ hl hs]; simp⟩
      rw [unesc_uni hp t (by omega) acc (by rw [hB0]; exact h92)
          (by rw [hBi 1 (by omega)]; exact hu) (by rw [q 0 (by omega)]; exact x0) (by rw [q 1 (by omega)]; exact x1)
          (by rw [q 2 (by omega)]; exact x2) (by rw [q 3 (by omega)]; exact x3) (hex4N bs (x + 2))
          (by rw [q 0 (by omega), q 1 (by omega), q 2 (by omega), q 3 (by omega)]; rfl) hs]
      exact e1
    | pair hP =>
      obtain ⟨s, e1, e2⟩ := ih (e - (x + 12)) (by omega) (x + 12) out rfl hw (t + 12) (by omega)
        (acc.push (Char.ofNat (pairL bs x)))
      refine ⟨s, ?_, by rw [e2, push_bytes4 _ _ hP.range.1 hP.range.2]; simp⟩
      rw [unesc_pair hp t (by omega) acc bs x hBi hP]; exact e1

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

/-- The UTF-8 encoding of `v ≥ U+10000`, little-endian in a word. -/
def enc4Dw (v : Nat) : Nat :=
  (240 + v / 262144) + (128 + v / 4096 % 64) * 256 + (128 + v / 64 % 64) * 65536 + (128 + v % 64) * 16777216

/-- The token at position `j` of a list: a surrogate pair, or `tokN` of the six bytes there. -/
def tokL (bs : List UInt8) (j : Nat) : Nat × Nat × Nat :=
  if Pair bs j then (12, 4, enc4Dw (pairL bs j)) else
  tokN (bAtL bs j) (bAtL bs (j + 1)) (bAtL bs (j + 2)) (bAtL bs (j + 3)) (bAtL bs (j + 4)) (bAtL bs (j + 5))

theorem stepN_le4 (a b c d : Nat) : stepN a b c d ≤ 4 := by
  unfold stepN
  by_cases h1 : P1 a
  · have n2 : ¬ P2 a b := by omega
    have n3 : ¬ P3 a b c := by omega
    have n4 : ¬ P4 a b c d := by omega
    rw [ite_eq_left h1, ite_eq_right n2, ite_eq_right n3, ite_eq_right n4]; omega
  by_cases h2 : P2 a b
  · have n3 : ¬ P3 a b c := by omega
    have n4 : ¬ P4 a b c d := by omega
    rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right n3, ite_eq_right n4]; omega
  by_cases h3 : P3 a b c
  · have n4 : ¬ P4 a b c d := by omega
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, ite_eq_right n4]; omega
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]; split <;> omega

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
  · rw [ite_eq_left c92]
    by_cases hs : simpN u1 ≠ 0
    · rw [ite_eq_left hs]; have := simpN_ne hs; simp only; omega
    rw [ite_eq_right hs]
    by_cases hu : u1 = 117 ∧ hexN u2 < 16 ∧ hexN u3 < 16 ∧ hexN u4 < 16 ∧ hexN u5 < 16
    · rw [ite_eq_left hu]
      split
      · simp only; exact encDw_lt _ (by omega)
      · exact hb
    · rw [ite_eq_right hu]; exact hb
  · rw [ite_eq_right c92]; exact hb

theorem tokN_dl (c u1 u2 u3 u4 u5 : Nat) : (tokN c u1 u2 u3 u4 u5).2.1 ≤ 4 := by
  have := stepN_le4 c u1 u2 u3
  unfold tokN encDl
  by_cases c92 : c = 92
  · rw [ite_eq_left c92]
    by_cases hs : simpN u1 ≠ 0
    · rw [ite_eq_left hs]; simp only; omega
    rw [ite_eq_right hs]
    by_cases hu : u1 = 117 ∧ hexN u2 < 16 ∧ hexN u3 < 16 ∧ hexN u4 < 16 ∧ hexN u5 < 16
    · rw [ite_eq_left hu]
      split
      · simp only; split; omega; split <;> omega
      · exact this
    · rw [ite_eq_right hu]; exact this
  · rw [ite_eq_right c92]; exact this

theorem tokN_uk (c u1 u2 u3 u4 u5 : Nat) : (tokN c u1 u2 u3 u4 u5).1 ≤ 6 := by
  have := stepN_le4 c u1 u2 u3
  unfold tokN
  by_cases c92 : c = 92
  · rw [ite_eq_left c92]
    by_cases hs : simpN u1 ≠ 0
    · rw [ite_eq_left hs]; simp only; omega
    rw [ite_eq_right hs]
    by_cases hu : u1 = 117 ∧ hexN u2 < 16 ∧ hexN u3 < 16 ∧ hexN u4 < 16 ∧ hexN u5 < 16
    · rw [ite_eq_left hu]
      split
      · simp only; omega
      · simp only; omega
    · rw [ite_eq_right hu]; simp only; omega
  · rw [ite_eq_right c92]; simp only; omega

theorem tokL_pair {bs : List UInt8} {j : Nat} (h : Pair bs j) : tokL bs j = (12, 4, enc4Dw (pairL bs j)) := by
  unfold tokL; rw [ite_eq_left h]

theorem tokL_six {bs : List UInt8} {j : Nat} (h : ¬ Pair bs j) : tokL bs j =
    tokN (bAtL bs j) (bAtL bs (j + 1)) (bAtL bs (j + 2)) (bAtL bs (j + 3)) (bAtL bs (j + 4)) (bAtL bs (j + 5)) := by
  unfold tokL; rw [ite_eq_right h]

theorem enc4Dw_lt {v : Nat} (hv : v < 1114112) : enc4Dw v < 2 ^ 32 := by unfold enc4Dw; omega

theorem tokL_uk (bs : List UInt8) (j : Nat) : (tokL bs j).1 ≤ 12 := by
  by_cases h : Pair bs j
  · rw [tokL_pair h]; exact Nat.le_refl _
  · rw [tokL_six h]; exact Nat.le_trans (tokN_uk ..) (by decide)

theorem tokL_dl (bs : List UInt8) (j : Nat) : (tokL bs j).2.1 ≤ 4 := by
  by_cases h : Pair bs j
  · rw [tokL_pair h]; exact Nat.le_refl _
  · rw [tokL_six h]; exact tokN_dl ..

theorem tokL_dw (bs : List UInt8) (j : Nat) : (tokL bs j).2.2 < 2 ^ 32 := by
  by_cases h : Pair bs j
  · rw [tokL_pair h]; exact enc4Dw_lt h.range.2
  · rw [tokL_six h]
    exact tokN_dw _ _ _ _ _ _ (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _)

theorem enc4N_bytes (v : Nat) (hv : v < 1114112) :
    ∀ m (hm : m < (enc4N v).length), ((enc4N v)[m]).toNat = enc4Dw v / 256 ^ m % 256 := by
  intro m hm
  simp only [enc4N, List.length_cons, List.length_nil] at hm
  unfold enc4Dw
  rw [bytes4 _ _ _ _ m (by omega) (by omega) (by omega) (by omega) (by omega)]
  obtain rfl | rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  all_goals simp [enc4N, UInt8.toNat_ofNat']; omega

/-- **A token from its bytes**: a nonzero length is a token, its decoding the word's first
bytes. -/
theorem tokL_ok (bs : List UInt8) (j : Nat) (h : (tokL bs j).1 ≠ 0) :
    ∃ out, Tok bs j (tokL bs j).1 out ∧ out.length = (tokL bs j).2.1 ∧
      ∀ m (hm : m < out.length), (out[m]).toNat = (tokL bs j).2.2 / 256 ^ m % 256 := by
  by_cases hP : Pair bs j
  · rw [tokL_pair hP]; exact ⟨_, Tok.pair hP, rfl, enc4N_bytes _ hP.range.2⟩
  rw [tokL_six hP] at h ⊢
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
  unfold tokN at h ⊢
  by_cases c92 : bAtL bs j = 92
  · rw [ite_eq_left c92] at h ⊢
    by_cases hs : simpN (bAtL bs (j + 1)) ≠ 0
    · rw [ite_eq_left hs]
      have := simpN_ne hs
      refine ⟨_, Tok.esc c92 hs, rfl, fun m hm => ?_⟩
      simp at hm; subst hm; simp [UInt8.toNat_ofNat']; try omega
    rw [ite_eq_right hs] at h ⊢
    by_cases hu : bAtL bs (j + 1) = 117 ∧ hexN (bAtL bs (j + 2)) < 16 ∧ hexN (bAtL bs (j + 3)) < 16 ∧
        hexN (bAtL bs (j + 4)) < 16 ∧ hexN (bAtL bs (j + 5)) < 16
    · rw [ite_eq_left hu] at h ⊢
      have hx : Hex4 bs (j + 2) := ⟨hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2⟩
      have hv : hex4N bs (j + 2) = hexN (bAtL bs (j + 2)) * 4096 + hexN (bAtL bs (j + 3)) * 256 +
          hexN (bAtL bs (j + 4)) * 16 + hexN (bAtL bs (j + 5)) := rfl
      by_cases hn : hexN (bAtL bs (j + 2)) * 4096 + hexN (bAtL bs (j + 3)) * 256 + hexN (bAtL bs (j + 4)) * 16 +
          hexN (bAtL bs (j + 5)) < 55296 ∨ 57344 ≤ hexN (bAtL bs (j + 2)) * 4096 + hexN (bAtL bs (j + 3)) * 256 +
          hexN (bAtL bs (j + 4)) * 16 + hexN (bAtL bs (j + 5))
      · rw [ite_eq_left hn]
        have hl := hex4N_lt hx
        rw [← hv] at hn ⊢
        obtain ⟨E1, E2⟩ := encN_bytes _ hl
        exact ⟨_, Tok.uni c92 hu.1 hx hn, E1, E2⟩
      · rw [ite_eq_right hn] at h ⊢; exact hch h
    · rw [ite_eq_right hu] at h ⊢; exact hch h
  · rw [ite_eq_right c92] at h ⊢; exact hch h

end ConPanqueque.Scan
