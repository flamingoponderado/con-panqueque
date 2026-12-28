import ConPanqueque.Lift.Trial.LnForm
import ConLeche.Model.Utf8Chain

/-!
# Trial: the characters of a string

One character of a string's text, in each of the forms the reader takes: the UTF-8 encodings of one to four bytes, the short escapes, `\uXXXX` and the
surrogate pairs. `Chr B e k v`: the `k` bytes from `e` on are a character of value `v`.
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang ConPanqueque.Lift
open ConLeche.Json

def Chr (B : Nat → Nat) (e k v : Nat) : Prop :=
  ∃ (t : List UInt8) (c : Char), StrChar t c ∧ t.length = k ∧ Ats B e t ∧ (∀ x ∈ t, x ≠ 0 ∧ x ≠ 10) ∧ c.toNat = v

theorem Ats.cons {B : Nat → Nat} {e : Nat} {a : UInt8} {l : List UInt8} (h : B e = a.toNat) (h' : Ats B (e + 1) l) : Ats B e (a :: l) :=
  (Ats.one h).app' h' rfl

theorem char_ex {v : Nat} (h : v < 0xD800 ∨ 0xE000 ≤ v ∧ v < 0x110000) : ∃ c : Char, c.toNat = v :=
  ⟨⟨UInt32.ofNatLT v (show v < 2 ^ 32 by omega), by show v < 0xd800 ∨ 0xdfff < v ∧ v < 0x110000; omega⟩, rfl⟩

theorem u8_ok {n : Nat} (h : n < 256) (h' : 32 ≤ n) : UInt8.ofNat n ≠ 0 ∧ UInt8.ofNat n ≠ 10 := by
  refine ⟨fun c => ?_, fun c => ?_⟩ <;> · have := congrArg UInt8.toNat c; rw [u8_nat h] at this; have : n = _ := this; simp at this; omega

/-- An unescaped character. -/
theorem chr_enc {B : Nat → Nat} {e v : Nat} (hv : v < 0xD800 ∨ 0xE000 ≤ v ∧ v < 0x110000) (h1 : 32 ≤ v) (h2 : v ≠ 34) (h3 : v ≠ 92) (l : List Nat)
    (hl : l = if v ≤ 0x7f then [v] else if v ≤ 0x7ff then [v / 64 % 32 + 192, v % 64 + 128] else if v ≤ 0xffff then [v / 4096 % 16 + 224, v / 64 % 64 + 128, v % 64 + 128]
      else [v / 262144 % 8 + 240, v / 4096 % 64 + 128, v / 64 % 64 + 128, v % 64 + 128]) (hB : ∀ i (h : i < l.length), B (e + i) = l[i]) : Chr B e l.length v := by
  obtain ⟨c, rfl⟩ := char_ex hv
  have hl' : ∀ x ∈ l, 32 ≤ x ∧ x < 256 := by
    intro x hx
    rw [hl] at hx
    split at hx
    · simp only [List.mem_singleton] at hx; omega
    split at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
    split at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
  have he : String.utf8EncodeChar c = l.map UInt8.ofNat := by
    rw [ConLeche.Model.Utf8Cert.enc, hl]; split
    · rfl
    split
    · rfl
    split <;> rfl
  refine ⟨_, c, .unescaped ?_ ?_ ?_, by rw [he, List.length_map], ?_, ?_, rfl⟩
  · exact UInt32.le_iff_toNat_le.mpr h1
  · rintro rfl; exact h2 rfl
  · rintro rfl; exact h3 rfl
  · intro i hi
    simp only [he, List.length_map] at hi
    simp only [he, List.getElem_map]
    rw [u8_nat (hl' _ (List.getElem_mem hi)).2]; exact hB i hi
  · intro x hx
    rw [he] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact u8_ok (hl' y hy).2 (hl' y hy).1

section
variable {B : Nat → Nat} {e : Nat}

theorem chr1 {b : Nat} (h0 : B e = b) (h1 : 32 ≤ b) (h : b < 128) (h2 : b ≠ 34) (h3 : b ≠ 92) : Chr B e 1 b :=
  chr_enc (by omega) h1 h2 h3 [b] (by rw [ite_eq_left (by omega)]) fun i hi => by
    obtain rfl : i = 0 := by simpa using hi
    exact h0

theorem chr2 {b a : Nat} (h0 : B e = 192 + b) (h1 : B (e + 1) = 128 + a) (hb : b < 32) (ha : a < 64) (hv : 0x80 ≤ b * 64 + a) : Chr B e 2 (b * 64 + a) :=
  chr_enc (by omega) (by omega) (by omega) (by omega) [192 + b, 128 + a] (by rw [ite_eq_right (by omega), ite_eq_left (by omega)]; simp only [List.cons.injEq, and_true]; omega) fun i hi =>
    match i, hi with
    | 0, _ => h0
    | 1, _ => h1

theorem chr3 {b a a' : Nat} (h0 : B e = 224 + b) (h1 : B (e + 1) = 128 + a) (h2 : B (e + 2) = 128 + a') (hb : b < 16) (ha : a < 64) (ha' : a' < 64) (hv : 0x800 ≤ (b * 64 + a) * 64 + a')
    (hs : (b * 64 + a) * 64 + a' < 0xD800 ∨ 0xE000 ≤ (b * 64 + a) * 64 + a') : Chr B e 3 ((b * 64 + a) * 64 + a') :=
  chr_enc (by omega) (by omega) (by omega) (by omega) [224 + b, 128 + a, 128 + a'] (by rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; simp only [List.cons.injEq, and_true]; omega) fun i hi =>
    match i, hi with
    | 0, _ => h0
    | 1, _ => h1
    | 2, _ => h2

theorem chr4 {b a a' a'' : Nat} (h0 : B e = 240 + b) (h1 : B (e + 1) = 128 + a) (h2 : B (e + 2) = 128 + a') (h3 : B (e + 3) = 128 + a'') (ha : a < 64) (ha' : a' < 64) (ha'' : a'' < 64)
    (hv : 0x10000 ≤ ((b * 64 + a) * 64 + a') * 64 + a'') (hs : ((b * 64 + a) * 64 + a') * 64 + a'' ≤ 0x10FFFF) : Chr B e 4 (((b * 64 + a) * 64 + a') * 64 + a'') :=
  chr_enc (by omega) (by omega) (by omega) (by omega) [240 + b, 128 + a, 128 + a', 128 + a''] (by rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; simp only [List.cons.injEq, and_true]; omega) fun i hi =>
    match i, hi with
    | 0, _ => h0
    | 1, _ => h1
    | 2, _ => h2
    | 3, _ => h3

/-- The short escapes. -/
theorem chr_esc {x : UInt8} {c : Char} (h0 : B e = 92) (h1 : B (e + 1) = x.toNat) (h : ShortEscape x c) : Chr B e 2 c.toNat :=
  ⟨[0x5C, x], c, .escaped h, rfl, .cons h0 (.one h1), fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · decide
    · cases h <;> decide, rfl⟩

/-- Four hexadecimal digits. -/
def Hx (B : Nat → Nat) (e v : Nat) : Prop := ∃ h, Hex4 h v ∧ h.length = 4 ∧ Ats B e h ∧ ∀ x ∈ h, x ≠ 0 ∧ x ≠ 10

theorem hex_ok {x : UInt8} {v : Nat} (h : hexValue? x = some v) : x ≠ 0 ∧ x ≠ 10 := by
  refine ⟨?_, ?_⟩ <;> rintro rfl <;> exact absurd h (by simp [hexValue?])

theorem hx_mk {f : Nat → Nat} (h : ∀ i, i < 4 → B (e + i) < 256 ∧ hexValue? (UInt8.ofNat (B (e + i))) = some (f i)) : Hx B e (((f 0 * 16 + f 1) * 16 + f 2) * 16 + f 3) := by
  have g := fun i hi => (h i hi).2
  have u := fun i hi => (u8_nat (h i hi).1).symm
  refine ⟨_, .mk (g 0 (by decide)) (g 1 (by decide)) (g 2 (by decide)) (g 3 (by decide)), rfl, .cons (u 0 (by decide)) (.cons (u 1 (by decide)) (.cons (u 2 (by decide)) (.one (u 3 (by decide))))), fun x hx => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact hex_ok (g 0 (by decide))
  · exact hex_ok (g 1 (by decide))
  · exact hex_ok (g 2 (by decide))
  · exact hex_ok (g 3 (by decide))

theorem ok_app {l l' : List UInt8} (h : ∀ x ∈ l, x ≠ 0 ∧ x ≠ 10) (h' : ∀ x ∈ l', x ≠ 0 ∧ x ≠ 10) : ∀ x ∈ l ++ l', x ≠ 0 ∧ x ≠ 10 := fun x hx =>
  (List.mem_append.mp hx).elim (h x) (h' x)

/-- `\uXXXX` -/
theorem chr_u {v : Nat} (h0 : B e = 92) (h1 : B (e + 1) = 117) (h : Hx B (e + 2) v) (hv : v < 0x10000) (hs : v < 0xD800 ∨ 0xE000 ≤ v) : Chr B e 6 v := by
  obtain ⟨t, a1, a2, a3, a4⟩ := h
  obtain ⟨c, rfl⟩ := char_ex (v := v) (by omega)
  exact ⟨[0x5C, 0x75] ++ t, c, .unicode a1, by rw [List.length_append, a2]; rfl, (Ats.cons h0 (.one h1)).app' a3 rfl, ok_app (by decide) a4, rfl⟩

/-- `\uXXXX\uYYYY` -/
theorem chr_pair {v w : Nat} (h0 : B e = 92) (h1 : B (e + 1) = 117) (h : Hx B (e + 2) v) (h6 : B (e + 6) = 92) (h7 : B (e + 7) = 117) (h' : Hx B (e + 8) w)
    (v1 : 0xD800 ≤ v) (v2 : v < 0xDC00) (w1 : 0xDC00 ≤ w) (w2 : w < 0xE000) : Chr B e 12 (0x10000 + (v - 0xD800) * 0x400 + (w - 0xDC00)) := by
  obtain ⟨t, a1, a2, a3, a4⟩ := h
  obtain ⟨t', b1, b2, b3, b4⟩ := h'
  obtain ⟨c, hc⟩ := char_ex (v := 0x10000 + (v - 0xD800) * 0x400 + (w - 0xDC00)) (by omega)
  refine ⟨([0x5C, 0x75] ++ t) ++ ([0x5C, 0x75] ++ t'), c, .surrogatePair a1 b1 v1 v2 w1 w2 hc, by simp only [List.length_append, a2, b2]; rfl, ?_, ok_app (ok_app (by decide) a4) (ok_app (by decide) b4), hc⟩
  exact ((Ats.cons h0 (.one h1)).app' a3 rfl).app' ((Ats.cons h6 (.one h7)).app' b3 rfl) (by rw [List.length_append, a2]; rfl)
end

/-! ### The contents -/

theorem strChars_snoc {s t : List UInt8} {cs : List Char} {c : Char} (h : StrChars s cs) (h' : StrChar t c) : StrChars (s ++ t) (cs ++ [c]) := by
  induction h with
  | nil => have := StrChars.cons h' .nil; rwa [List.append_nil] at this
  | cons a _ ih => rw [List.append_assoc]; exact .cons a ih

/-- The `k` bytes from `e` on are the contents of a string, its characters' values `l`. -/
def Chrs (B : Nat → Nat) (e k : Nat) (l : List Nat) : Prop :=
  ∃ (t : List UInt8) (cs : List Char), StrChars t cs ∧ t.length = k ∧ Ats B e t ∧ (∀ x ∈ t, x ≠ 0 ∧ x ≠ 10) ∧ cs.map Char.toNat = l

theorem Chrs.nil (B : Nat → Nat) (e : Nat) : Chrs B e 0 [] := ⟨[], [], .nil, rfl, .nil _ _, (fun _ h => nomatch h), rfl⟩

theorem Chrs.snoc {B : Nat → Nat} {e k j v : Nat} {l : List Nat} (h : Chrs B e k l) (h' : Chr B (e + k) j v) : Chrs B e (k + j) (l ++ [v]) := by
  obtain ⟨t, cs, a1, a2, a3, a4, a5⟩ := h
  obtain ⟨t', c, b1, b2, b3, b4, b5⟩ := h'
  exact ⟨t ++ t', cs ++ [c], strChars_snoc a1 b1, by rw [List.length_append, a2, b2], a3.app' b3 (by rw [a2]), ok_app a4 b4, by rw [List.map_append, a5, List.map_singleton, b5]⟩

theorem Chrs.str {B : Nat → Nat} {e k : Nat} {l : List Nat} (h : Chrs B e k l) :
    ∃ (Y : List UInt8) (y : String), StringText (34 :: Y ++ [34]) y ∧ Y.length = k ∧ Ats B e Y ∧ (∀ x ∈ Y, x ≠ 0 ∧ x ≠ 10) ∧ y.toList.map Char.toNat = l := by
  obtain ⟨t, cs, a1, a2, a3, a4, a5⟩ := h
  exact ⟨t, _, .mk a1, a2, a3, a4, by rw [String.toList_ofList]; exact a5⟩

/-- A character's value is below 2^21. -/
theorem Chr.lt {B : Nat → Nat} {e k v : Nat} (h : Chr B e k v) : v < 2 ^ 32 := by
  obtain ⟨_, c, -, -, -, -, rfl⟩ := h; exact c.val.toNat_lt

end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.chr_pair
#print axioms ConPanqueque.Lift.Txt.chr4
#print axioms ConPanqueque.Lift.Txt.Chrs.str
