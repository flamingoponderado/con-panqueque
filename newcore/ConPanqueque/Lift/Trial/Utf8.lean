import ConPanqueque.Lift.Trial.LitRed

/-!
# Trial: the bytes of a string

**`utf8_eq`**: the UTF-8 bytes of a string, code point by code point; **`utf_loop`**: the loop of `str_to_bytes`.
-/

namespace ConPanqueque.Lift.Lit
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName ne_of_toNat align8_toNat slot4 slot4_shift slot4_toNat addK lo32_small)
open ConPanqueque.Lift.Big ConPanqueque.Lift.Blob
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl

variable {σ : Type}

/-- The bytes of a code point. -/
def encN (v : Nat) : List Nat :=
  if v < 128 then [v] else if v < 2048 then [192 + v / 64, 128 + v % 64]
  else if v < 65536 then [224 + v / 4096, 128 + v / 64 % 64, 128 + v % 64]
  else [240 + v / 262144, 128 + v / 4096 % 64, 128 + v / 64 % 64, 128 + v % 64]

theorem char_lt (c : Char) : c.val.toNat < 1114112 := by
  have := c.valid
  rcases this with h | h <;> omega

theorem enc_char (c : Char) : (String.utf8EncodeChar c).map UInt8.toNat = encN c.toNat := by
  have hv := char_lt c
  show _ = encN c.val.toNat
  unfold String.utf8EncodeChar encN
  dsimp only
  have u : ∀ n, n < 256 → (UInt8.ofNat n).toNat = n := fun n h => by rw [UInt8.toNat_ofNat']; omega
  generalize c.val.toNat = v at hv
  by_cases h1 : v < 128
  · rw [ite_eq_left (by omega), ite_eq_left h1]
    simp only [List.map_cons, List.map_nil]; rw [u _ (by omega)]
  rw [ite_eq_right (by omega), ite_eq_right h1]
  by_cases h2 : v < 2048
  · rw [ite_eq_left (by omega), ite_eq_left h2]
    simp only [List.map_cons, List.map_nil]
    rw [u _ (by omega), u _ (by omega)]
    congr 1
    · omega
    · congr 1; omega
  rw [ite_eq_right (by omega), ite_eq_right h2]
  by_cases h3 : v < 65536
  · rw [ite_eq_left (by omega), ite_eq_left h3]
    simp only [List.map_cons, List.map_nil]
    rw [u _ (by omega), u _ (by omega), u _ (by omega)]
    congr 1
    · omega
    · congr 1
      · omega
      · congr 1; omega
  rw [ite_eq_right (by omega), ite_eq_right h3]
  simp only [List.map_cons, List.map_nil]
  rw [u _ (by omega), u _ (by omega), u _ (by omega), u _ (by omega)]
  congr 1
  · omega
  · congr 1
    · omega
    · congr 1
      · omega
      · congr 1; omega

theorem utf8_eq (s : String) : s.toUTF8.data.toList.map UInt8.toNat = (s.toList.map Char.toNat).flatMap encN := by
  have h : s.toUTF8 = s.toList.utf8Encode := by
    rw [String.toUTF8_eq_toByteArray]
    conv => lhs; rw [← String.ofList_toList (s := s)]
    exact String.toByteArray_ofList
  rw [h]
  show ((s.toList.flatMap String.utf8EncodeChar).toArray.toList).map UInt8.toNat = _
  rw [List.toList_toArray, List.map_flatMap, List.flatMap_map]
  congr 1
  funext c
  exact enc_char c

theorem enc_len (v : Nat) : 1 ≤ (encN v).length ∧ (encN v).length ≤ 4 := by
  unfold encN; split
  · simp
  · split
    · simp
    · split <;> simp

theorem enc_lt {v : Nat} (h : v < 1114112) : ∀ x ∈ encN v, x < 256 := by
  unfold encN
  intro x hx
  split at hx
  · simp only [List.mem_singleton] at hx; omega
  · split at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
    · split at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;> omega

theorem flat_len : ∀ l : List Nat, (l.flatMap encN).length ≤ 4 * l.length
  | [] => Nat.le_refl _
  | a :: l => by
    have := flat_len l; have := (enc_len a).2
    rw [List.flatMap_cons, List.length_append, List.length_cons]; omega

/-! ### The words -/

/-- The bits below `k` of `a` are zero: `or` is a sum. -/
theorem or_add {a x k : Nat} (ha : a < 2 ^ 32) (h : a % 2 ^ k = 0) (hx : x < 2 ^ k) (hx2 : x < 2 ^ 32) : (nw a ||| nw x : W) = nw (a + x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, nw_toNat ha, nw_toNat hx2, nwT64 (by omega)]
  have e : a = (a / 2 ^ k) <<< k := by rw [Nat.shiftLeft_eq]; have := Nat.div_add_mod a (2 ^ k); rw [h, Nat.mul_comm] at this; omega
  rw [e]; exact (Nat.shiftLeft_add_eq_or_of_lt hx _).symm

theorem shr_nw {v : Nat} (k : Nat) (h : v < 2 ^ 32) : (nw v >>> k : W) = nw (v / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, nw_toNat h, Nat.shiftRight_eq_div_pow, nw_toNat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h)]

theorem and63 {v : Nat} (h : v < 2 ^ 32) : (nw v &&& 63 : W) = nw (v % 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, nw_toNat h, show (63 : W).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, nw_toNat (by omega)]

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {Q : SR → St σ → Prop}

/-- One word is appended to a list in memory. -/
theorem wp_put {b x o : W} {l : List Nat} {v : Nat} {k : PM σ SR} {s : St σ} (hl : ArgsAt C s.mem b (l.map nw)) (hv : v < 2 ^ 32) (hx : x = nw v) (ho : o = slot4 b l.length)
    (hb : b.toNat + 4 * l.length + 8 < 2 ^ 64) (hd : ∀ a : W, a.toNat % 8 = 0 → b.toNat ≤ a.toNat + 7 → a.toNat < b.toNat + 4 * l.length + 4 → C.dom a = true) (hb8 : b.toNat % 8 = 0)
    (hk : ∀ m', ArgsAt C m' b ((l ++ [v]).map nw) → (∀ q : W, q.toNat < b.toNat ∨ b.toNat + 4 * l.length + 4 ≤ q.toNat → m' q = s.mem q) → wp k Q X { s with mem := m' }) :
    wp (PM.upd (fun m => st32 C m o x) k) Q X s := by
  subst hx ho
  have en := slot4_toNat (b := b) (j := l.length) (n := l.length) (by omega) (Nat.le_refl _)
  have ea := align8_toNat (slot4 b l.length)
  obtain ⟨m1, w1, w2, w3, w4⟩ := st32_frame (C := C) (m := s.mem) (a := slot4 b l.length) (nw v) (by omega) (hd _ (by omega) (by omega) (by omega))
  refine wp_upd (m := m1) (by exact w1) (hk m1 ?_ fun q hq => w4 q fun e => by rw [e] at hq; omega)
  rw [List.map_append]
  have h1 : ArgsAt C m1 b (l.map nw) := hl.congr fun a a1 a2 a3 => w3 a a1 fun e => by rw [e] at a3; rw [List.length_map] at a3; omega
  refine ⟨hl.al, by rw [List.length_append, List.length_map]; show _ + 4 * (_ + 1) < _; omega, fun j x hx => ?_⟩
  by_cases hj : j < l.length
  · exact h1.rd j x (by rw [List.getElem?_append_left (by rw [List.length_map]; exact hj)] at hx; exact hx)
  · rw [List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map] at hx
    have hj0 : j - l.length = 0 := by
      have := (List.getElem?_eq_some_iff.mp hx).1
      have : j - l.length < 1 := this
      omega
    rw [hj0] at hx
    obtain rfl : nw v = x := Option.some.inj hx
    rw [show j = l.length by omega, w2, lo32_small (by rw [nw_toNat hv]; exact hv)]

/-- The bytes of one character are appended. -/
noncomputable def encB (C : Ctx) (v : W) (x : List W) : PM σ SR :=
  if v < 128 then PM.upd (fun x_1 => st32 C x_1 (x.getD 0 0) v) (PM.pure (SR.norm (v :: x.set 0 (x.getD 0 0 + 4))))
  else if v < 2048 then PM.upd (fun x_1 => st32 C x_1 (x.getD 0 0) (192 ||| v >>> (6 : Nat))) (PM.upd (fun x_1 => st32 C x_1 (x.getD 0 0 + 4) (128 ||| v &&& 63))
    (PM.pure (SR.norm (v :: x.set 0 (x.getD 0 0 + 8)))))
  else if v < 65536 then PM.upd (fun x_1 => st32 C x_1 (x.getD 0 0) (224 ||| v >>> (12 : Nat))) (PM.upd (fun x_1 => st32 C x_1 (x.getD 0 0 + 4) (128 ||| v >>> (6 : Nat) &&& 63))
    (PM.upd (fun x_1 => st32 C x_1 (x.getD 0 0 + 8) (128 ||| v &&& 63)) (PM.pure (SR.norm (v :: x.set 0 (x.getD 0 0 + 12))))))
  else PM.upd (fun x_1 => st32 C x_1 (x.getD 0 0) (240 ||| v >>> (18 : Nat))) (PM.upd (fun x_1 => st32 C x_1 (x.getD 0 0 + 4) (128 ||| v >>> (12 : Nat) &&& 63))
    (PM.upd (fun x_1 => st32 C x_1 (x.getD 0 0 + 8) (128 ||| v >>> (6 : Nat) &&& 63)) (PM.upd (fun x_1 => st32 C x_1 (x.getD 0 0 + 12) (128 ||| v &&& 63))
      (PM.pure (SR.norm (v :: x.set 0 (x.getD 0 0 + 16)))))))

def UB : W := 149254307840
theorem UB_nat : UB.toNat = 149254307840 := rfl

/-- What the loop has written. -/
def UtfM (C : Ctx) (m0 m : W → W) (out : List Nat) : Prop := ArgsAt C m UB (out.map nw) ∧ ∀ q : W, q.toNat < 149254307840 ∨ 149258502144 ≤ q.toNat → m q = m0 q

theorem utf_put (hC : Region.Dom C) {m0 : W → W} {x o : W} {l : List Nat} {v : Nat} {k : PM σ SR} {s : St σ} (hl : UtfM C m0 s.mem l) (hv : v < 2 ^ 32) (hx : x = nw v)
    (ho : o = slot4 UB l.length) (hb : l.length < 2 ^ 20) (hk : ∀ m', UtfM C m0 m' (l ++ [v]) → wp k Q X { s with mem := m' }) :
    wp (PM.upd (fun m => st32 C m o x) k) Q X s := by
  have e := UB_nat
  exact wp_put hl.1 hv hx ho (by omega) (fun a a1 a2 a3 => hC.misc a a1 (by omega) (by omega)) (by omega)
    fun m' h1 h2 => hk m' ⟨h1, fun q hq => (h2 q (by omega)).trans (hl.2 q hq)⟩

theorem slot_add (l : List Nat) (k : Nat) {c : W} (hc : c = nw (4 * k)) : slot4 UB l.length + c = slot4 UB (l.length + k) := by
  subst hc
  apply BitVec.eq_of_toNat_eq
  simp only [slot4, nw, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem enc_wp (hC : Region.Dom C) {m0 : W → W} {l : List Nat} {v : Nat} {s : St σ} {R : List W} (hl : UtfM C m0 s.mem l) (hv : v < 1114112) (hb : l.length + 4 ≤ 2 ^ 20)
    (hk : ∀ m', UtfM C m0 m' (l ++ encN v) → Q (.norm (nw v :: slot4 UB (l ++ encN v).length :: R)) { s with mem := m' }) :
    wp (encB C (nw v) (slot4 UB l.length :: R)) Q X s := by
  have hn : (nw v).toNat = v := nw_toNat (by omega)
  have lt : ∀ {c : W}, nw v < c ↔ v < c.toNat := fun {c} => by rw [BitVec.lt_def, hn]
  have a63 : ∀ {u : Nat}, u < 2 ^ 32 → (128 ||| nw u &&& 63 : W) = nw (128 + u % 64) := fun {u} hu => by
    rw [and63 hu]; exact or_add (a := 128) (k := 6) (by decide) (by decide) (by omega) (by omega)
  unfold encB
  unfold encN at hk
  refine wp_ite (fun q => ?_) fun q => ?_
  · have q : v < 128 := lt.mp q
    rw [ite_eq_left q] at hk
    refine utf_put hC hl (v := v) (by omega) rfl rfl (by omega) fun m1 h1 => wp_pure ?_
    have := hk m1 h1
    rw [List.length_append, show [v].length = 1 from rfl, ← slot_add l 1 (c := 4) rfl] at this
    exact this
  have q1 : ¬ v < 128 := fun c => q (lt.mpr c)
  rw [ite_eq_right q1] at hk
  refine wp_ite (fun q => ?_) fun q => ?_
  · have q : v < 2048 := lt.mp q
    rw [ite_eq_left q] at hk
    refine utf_put hC hl (v := 192 + v / 64) (by omega) ?_ rfl (by omega) fun m1 h1 => ?_
    · rw [shr_nw 6 (by omega)]; exact or_add (a := 192) (k := 6) (by decide) (by decide) (by omega) (by omega)
    refine utf_put hC h1 (v := 128 + v % 64) (by omega) (a63 (by omega)) (by rw [List.length_append]; exact slot_add l 1 rfl) (by rw [List.length_append]; simp; omega) fun m2 h2 => wp_pure ?_
    rw [List.append_assoc] at h2
    have := hk m2 h2
    rw [List.length_append, show [192 + v / 64, 128 + v % 64].length = 2 from rfl, ← slot_add l 2 (c := 8) rfl] at this
    exact this
  have q2 : ¬ v < 2048 := fun c => q (lt.mpr c)
  rw [ite_eq_right q2] at hk
  refine wp_ite (fun q => ?_) fun q => ?_
  · have q : v < 65536 := lt.mp q
    rw [ite_eq_left q] at hk
    refine utf_put hC hl (v := 224 + v / 4096) (by omega) ?_ rfl (by omega) fun m1 h1 => ?_
    · rw [shr_nw 12 (by omega)]; exact or_add (a := 224) (k := 5) (by decide) (by decide) (by omega) (by omega)
    refine utf_put hC h1 (v := 128 + v / 64 % 64) (by omega) (by rw [shr_nw 6 (by omega)]; exact a63 (by omega)) (by rw [List.length_append]; exact slot_add l 1 rfl)
      (by rw [List.length_append]; simp; omega) fun m2 h2 => ?_
    refine utf_put hC h2 (v := 128 + v % 64) (by omega) (a63 (by omega)) (by rw [List.length_append, List.length_append]; exact slot_add l 2 rfl)
      (by rw [List.length_append, List.length_append]; simp; omega) fun m3 h3 => wp_pure ?_
    rw [List.append_assoc, List.append_assoc] at h3
    have := hk m3 h3
    rw [List.length_append, show [224 + v / 4096, 128 + v / 64 % 64, 128 + v % 64].length = 3 from rfl, ← slot_add l 3 (c := 12) rfl] at this
    exact this
  have q3 : ¬ v < 65536 := fun c => q (lt.mpr c)
  rw [ite_eq_right q3] at hk
  refine utf_put hC hl (v := 240 + v / 262144) (by omega) ?_ rfl (by omega) fun m1 h1 => ?_
  · rw [shr_nw 18 (by omega)]; exact or_add (a := 240) (k := 4) (by decide) (by decide) (by omega) (by omega)
  refine utf_put hC h1 (v := 128 + v / 4096 % 64) (by omega) (by rw [shr_nw 12 (by omega)]; exact a63 (by omega)) (by rw [List.length_append]; exact slot_add l 1 rfl)
    (by rw [List.length_append]; simp; omega) fun m2 h2 => ?_
  refine utf_put hC h2 (v := 128 + v / 64 % 64) (by omega) (by rw [shr_nw 6 (by omega)]; exact a63 (by omega)) (by rw [List.length_append, List.length_append]; exact slot_add l 2 rfl)
    (by rw [List.length_append, List.length_append]; simp; omega) fun m3 h3 => ?_
  refine utf_put hC h3 (v := 128 + v % 64) (by omega) (a63 (by omega)) (by rw [List.length_append, List.length_append, List.length_append]; exact slot_add l 3 rfl)
    (by rw [List.length_append, List.length_append, List.length_append]; simp; omega) fun m4 h4 => wp_pure ?_
  rw [List.append_assoc, List.append_assoc, List.append_assoc] at h4
  have := hk m4 h4
  rw [List.length_append, show [240 + v / 262144, 128 + v / 4096 % 64, 128 + v / 64 % 64, 128 + v % 64].length = 4 from rfl, ← slot_add l 4 (c := 16) rfl] at this
  exact this
end
end ConPanqueque.Lift.Lit
#print axioms ConPanqueque.Lift.Lit.utf8_eq
#print axioms ConPanqueque.Lift.Lit.enc_wp
