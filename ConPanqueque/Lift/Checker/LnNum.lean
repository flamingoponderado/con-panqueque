import ConPanqueque.Lift.Checker.LnSwar

/-!
# the block that reads a number

**`digT_wp`**: the program's block that reads a decimal number of at most nine digits from the eight bytes at hand (and one or two more) gives the number that the text denotes, and the place after it.
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front
open ConLeche.Json

variable {σ : Type}

/-! ### Digits as a text -/

/-- The `n` bytes from `d`. -/
def dl (B : Nat → Nat) : Nat → Nat → List UInt8
  | _, 0 => []
  | d, n + 1 => UInt8.ofNat (B d) :: dl B (d + 1) n

theorem dl_len (B : Nat → Nat) : ∀ n d, (dl B d n).length = n
  | 0, _ => rfl
  | n + 1, d => congrArg (· + 1) (dl_len B n (d + 1))

theorem u8_nat {b : Nat} (h : b < 256) : (UInt8.ofNat b).toNat = b := by rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt h

theorem dl_ats {B : Nat → Nat} (hB : ∀ k, B k < 256) : ∀ n d, Ats B d (dl B d n)
  | 0, _ => .nil _ _
  | n + 1, d => .app (l := [UInt8.ofNat (B d)]) (.one (u8_nat (hB d)).symm) (dl_ats hB n (d + 1))

/-- The value of digits, from the left. -/
def dvf (F : Nat → Nat) : Nat → Nat → Nat → Nat
  | _, 0, z => z
  | d, n + 1, z => dvf F (d + 1) n (10 * z + F d)

theorem dl_val {B : Nat → Nat} (hB : ∀ k, B k < 256) : ∀ n d z, (∀ k, k < n → dg B (d + k) ≤ 9) → (dl B d n).foldl (fun n c => 10 * n + (c.toNat - 0x30)) z = dvf (dg B) d n z
  | 0, _, _, _ => rfl
  | n + 1, d, z, h => by
    have h0 := dg_dig _ (hB d) (h 0 (Nat.succ_pos n))
    show (dl B (d + 1) n).foldl _ (10 * z + ((UInt8.ofNat (B d)).toNat - 48)) = dvf (dg B) (d + 1) n (10 * z + dg B d)
    rw [u8_nat (hB d), show dg B d = B d - 48 from h0.2.2]
    exact dl_val hB n (d + 1) _ fun k hk => by rw [show d + 1 + k = d + (k + 1) by omega]; exact h (k + 1) (by omega)

theorem dl_dig {B : Nat → Nat} (hB : ∀ k, B k < 256) : ∀ n d, (∀ k, k < n → dg B (d + k) ≤ 9) → ∀ c ∈ dl B d n, IsDigit c
  | 0, _, _, _, hc => nomatch hc
  | n + 1, d, h, c, hc => by
    rcases List.mem_cons.mp hc with rfl | hc
    · have h0 := dg_dig _ (hB d) (h 0 (Nat.succ_pos n))
      exact ⟨UInt8.le_iff_toNat_le.mpr (by rw [u8_nat (hB d)]; exact h0.1), UInt8.le_iff_toNat_le.mpr (by rw [u8_nat (hB d)]; exact h0.2.1)⟩
    · exact dl_dig hB n (d + 1) (fun k hk => by rw [show d + 1 + k = d + (k + 1) by omega]; exact h (k + 1) (by omega)) c hc

/-- **The text of a number** that does not begin with `0`. -/
theorem dl_int {B : Nat → Nat} (hB : ∀ k, B k < 256) {n d : Nat} (h : ∀ k, k < n + 1 → dg B (d + k) ≤ 9) (h0 : dg B d ≠ 0) : IntText (dl B d (n + 1)) (dvf (dg B) d (n + 1) 0) := by
  have h1 := dg_dig _ (hB d) (h 0 (Nat.succ_pos n))
  have h2 : dg B d = B d - 48 := h1.2.2
  rw [← dl_val hB (n + 1) d 0 h]
  exact .digits (UInt8.le_iff_toNat_le.mpr (by rw [u8_nat (hB d)]; show 49 ≤ _; omega)) (UInt8.le_iff_toNat_le.mpr (by rw [u8_nat (hB d)]; exact h1.2.1))
    (dl_dig hB n (d + 1) fun k hk => by rw [show d + 1 + k = d + (k + 1) by omega]; exact h (k + 1) (by omega))

/-- **A number of at most nine digits stands at `d`**, `n` bytes long. -/
structure NumAt (B : Nat → Nat) (d n v : Nat) : Prop where
  txt : ∃ ds, ds.length = n ∧ IntText ds v ∧ Ats B d ds
  n1 : 0 < n
  n9 : n ≤ 9
  lt : v < 1000000000

theorem num_at {B : Nat → Nat} (hB : ∀ k, B k < 256) {n d : Nat} (h : ∀ k, k < n + 1 → dg B (d + k) ≤ 9) (h0 : dg B d ≠ 0) (hn : n + 1 ≤ 9) (hv : dvf (dg B) d (n + 1) 0 < 1000000000) : NumAt B d (n + 1) (dvf (dg B) d (n + 1) 0) :=
  ⟨⟨_, dl_len B _ _, dl_int hB h h0, dl_ats hB _ _⟩, Nat.succ_pos n, hn, hv⟩

/-! ### The conditions -/

theorem msk0 (x : W) (i w : Nat) {c : W} (hc : c.toNat = (2 ^ w - 1) * 2 ^ i) : x &&& c = 0 ↔ x.toNat / 2 ^ i % 2 ^ w = 0 := by
  have h := msk_nat x i w hc
  constructor
  · intro e; rw [e] at h
    exact (Nat.mul_eq_zero.mp h.symm).resolve_right (Nat.ne_of_gt (Nat.two_pow_pos i))
  · intro e; rw [e, Nat.zero_mul] at h
    exact BitVec.eq_of_toNat_eq h

/-- The mask of the bytes that are no digits. -/
abbrev mk8 (a : W) : W := (a + 434041037028460038 ||| a) &&& 17361641481138401520

/-- **Where the mask is 0 there are digits.** -/
theorem mk_dig {a : W} {F : Nat → Nat} (hF : ∀ k, F k < 256) {d : Nat} (ha : a.toNat = W8 F d) :
    ((mk8 a).toNat % 256 = 0 → F d ≤ 9) ∧ ((mk8 a).toNat % 65536 = 0 → F d ≤ 9 ∧ F (d + 1) ≤ 9) ∧ ((mk8 a).toNat % 16777216 = 0 → F d ≤ 9 ∧ F (d + 1) ≤ 9 ∧ F (d + 2) ≤ 9) ∧
    ((mk8 a).toNat % 4294967296 = 0 → F d ≤ 9 ∧ F (d + 1) ≤ 9 ∧ F (d + 2) ≤ 9 ∧ F (d + 3) ≤ 9 ∧
      ((mk8 a).toNat % 1099511627776 = 0 → F (d + 4) ≤ 9) ∧ ((mk8 a).toNat % 281474976710656 = 0 → F (d + 4) ≤ 9 ∧ F (d + 5) ≤ 9) ∧
      ((mk8 a).toNat % 72057594037927936 = 0 → F (d + 4) ≤ 9 ∧ F (d + 5) ≤ 9 ∧ F (d + 6) ≤ 9) ∧
      ((mk8 a).toNat = 0 → F (d + 4) ≤ 9 ∧ F (d + 5) ≤ 9 ∧ F (d + 6) ≤ 9 ∧ F (d + 7) ≤ 9)) := by
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, r0, r1, r2, r3, r4, r5, r6, e0, l0, i0, n0⟩ := mk_bytes hF ha
  have k0 : (mk8 a).toNat % 256 = 0 → F d ≤ 9 := fun h => i0.1 (by show u0 = 0; have : (mk8 a).toNat = _ := e0; omega)
  have E0 : (mk8 a).toNat = u0 + 256 * r0 := e0
  clear e0 ha
  generalize (mk8 a).toNat = M at *
  have k1 : M % 65536 = 0 → F d ≤ 9 ∧ F (d + 1) ≤ 9 := fun h => by
    have a0 := k0 (by omega); obtain ⟨e1, l1, i1, -⟩ := n0 a0
    exact ⟨a0, i1.1 (by have := i0.2 a0; omega)⟩
  have k2 : M % 16777216 = 0 → F d ≤ 9 ∧ F (d + 1) ≤ 9 ∧ F (d + 2) ≤ 9 := fun h => by
    obtain ⟨a0, a1⟩ := k1 (by omega); obtain ⟨e1, l1, i1, n1⟩ := n0 a0; obtain ⟨e2, l2, i2, -⟩ := n1 a1
    exact ⟨a0, a1, i2.1 (by have := i0.2 a0; have := i1.2 a1; omega)⟩
  refine ⟨k0, k1, k2, fun h => ?_⟩
  obtain ⟨a0, a1, a2⟩ := k2 (by omega); obtain ⟨e1, l1, i1, n1⟩ := n0 a0; obtain ⟨e2, l2, i2, n2⟩ := n1 a1; obtain ⟨e3, l3, i3, n3⟩ := n2 a2
  have z0 := i0.2 a0; have z1 := i1.2 a1; have z2 := i2.2 a2
  have a3 : F (d + 3) ≤ 9 := i3.1 (by omega)
  have z3 := i3.2 a3
  obtain ⟨e4, l4, i4, n4⟩ := n3 a3
  have M3 : M = 4294967296 * r3 := by omega
  clear E0 e1 e2 e3 l0 l1 l2 l3 i0 i1 i2 i3 n0 n1 n2 n3 k0 k1 k2 z0 z1 z2 z3
  have k4 : M % 1099511627776 = 0 → F (d + 4) ≤ 9 := fun h => i4.1 (by omega)
  have k5 : M % 281474976710656 = 0 → F (d + 4) ≤ 9 ∧ F (d + 5) ≤ 9 := fun h => by
    have a4 := k4 (by omega); obtain ⟨e5, l5, i5, -⟩ := n4 a4
    exact ⟨a4, i5.1 (by have := i4.2 a4; omega)⟩
  have k6 : M % 72057594037927936 = 0 → F (d + 4) ≤ 9 ∧ F (d + 5) ≤ 9 ∧ F (d + 6) ≤ 9 := fun h => by
    obtain ⟨a4, a5⟩ := k5 (by omega); obtain ⟨e5, l5, i5, n5⟩ := n4 a4; obtain ⟨e6, l6, i6, -⟩ := n5 a5
    exact ⟨a4, a5, i6.1 (by have := i4.2 a4; have := i5.2 a5; omega)⟩
  refine ⟨a0, a1, a2, a3, k4, k5, k6, fun h => ?_⟩
  obtain ⟨a4, a5, a6⟩ := k6 (by omega); obtain ⟨e5, l5, i5, n5⟩ := n4 a4; obtain ⟨e6, l6, i6, n6⟩ := n5 a5; obtain ⟨e7, l7, i7⟩ := n6 a6
  exact ⟨a4, a5, a6, i7.1 (by have := i4.2 a4; have := i5.2 a5; have := i6.2 a6; omega)⟩

set_option maxHeartbeats 1600000 in
/-- **Where there are digits the mask is 0.** -/
theorem mk_end {a : W} {F : Nat → Nat} (hF : ∀ k, F k < 256) {d : Nat} (ha : a.toNat = W8 F d) :
    (F d ≤ 9 → F (d + 1) ≤ 9 → (mk8 a).toNat % 65536 = 0 ∧ (F (d + 2) ≤ 9 → (mk8 a).toNat % 16777216 = 0 ∧ (F (d + 3) ≤ 9 → (mk8 a).toNat % 4294967296 = 0 ∧ (F (d + 4) ≤ 9 → (mk8 a).toNat % 1099511627776 = 0 ∧
      (F (d + 5) ≤ 9 → (mk8 a).toNat % 281474976710656 = 0 ∧ (F (d + 6) ≤ 9 → (mk8 a).toNat % 72057594037927936 = 0 ∧ (F (d + 7) ≤ 9 → (mk8 a).toNat = 0))))))) := by
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, r0, r1, r2, r3, r4, r5, r6, e0, l0, i0, n0⟩ := mk_bytes hF ha
  have E0 : (mk8 a).toNat = u0 + 256 * r0 := e0
  clear e0 ha
  generalize (mk8 a).toNat = M at *
  intro a0 a1
  obtain ⟨e1, l1, i1, n1⟩ := n0 a0
  have z0 := i0.2 a0; have z1 := i1.2 a1
  have M1 : M = 65536 * r1 := by omega
  refine ⟨by omega, fun a2 => ?_⟩
  obtain ⟨e2, l2, i2, n2⟩ := n1 a1
  have z2 := i2.2 a2
  have M2 : M = 16777216 * r2 := by omega
  refine ⟨by omega, fun a3 => ?_⟩
  obtain ⟨e3, l3, i3, n3⟩ := n2 a2
  have z3 := i3.2 a3
  have M3 : M = 4294967296 * r3 := by omega
  clear E0 e1 e2 e3 l0 l1 l2 l3 i0 i1 i2 i3 n0 n1 n2 z0 z1 z2 z3 M1 M2
  refine ⟨by omega, fun a4 => ?_⟩
  obtain ⟨e4, l4, i4, n4⟩ := n3 a3
  have z4 := i4.2 a4
  have M4 : M = 1099511627776 * r4 := by omega
  refine ⟨by omega, fun a5 => ?_⟩
  obtain ⟨e5, l5, i5, n5⟩ := n4 a4
  have z5 := i5.2 a5
  have M5 : M = 281474976710656 * r5 := by omega
  refine ⟨by omega, fun a6 => ?_⟩
  obtain ⟨e6, l6, i6, n6⟩ := n5 a5
  have z6 := i6.2 a6
  have M6 : M = 72057594037927936 * r6 := by omega
  refine ⟨by omega, fun a7 => ?_⟩
  obtain ⟨e7, l7, i7⟩ := n6 a6
  have z7 := i7.2 a7
  omega

/-! ### The block -/

/-- Four digits of the word. -/
abbrev v2T (x : W) : W := (((x * 2561) >>> (8 : Nat) &&& 71777214294589695) * 6553601) >>> (48 : Nat)
/-- Eight digits of the word. -/
abbrev v3T (x : W) : W := (((((x * 2561) >>> (8 : Nat) &&& 71777214294589695) * 6553601) >>> (16 : Nat) &&& 281470681808895) * 42949672960001) >>> (32 : Nat)

/-- The text of the block, with what it does on a failure and the variables it leaves. -/
noncomputable def digT (C : Ctx) (a q : W) (bad : PM σ SR) (L : W → W → List W) : PM σ SR :=
  if a &&& 255 = 0 then
    if mk8 a &&& 65280 = 0 then bad else PM.pure (SR.norm (L 0 (q + 1)))
  else if mk8 a &&& 4294967295 ≠ 0 then
    if mk8 a &&& 65535 ≠ 0 then
      if mk8 a &&& 255 ≠ 0 then bad else PM.pure (SR.norm (L (a &&& 255) (q + 1)))
    else if mk8 a &&& 16711680 ≠ 0 then PM.pure (SR.norm (L (v2T (a <<< (48 : Nat))) (q + 2)))
      else PM.pure (SR.norm (L (v2T (a <<< (40 : Nat))) (q + 3)))
  else if mk8 a = 0 then
    PM.ev (fun s => ld8 C s.mem (q + 8)) fun v => if v - 48 < 10 then
        PM.ev (fun s => ld8 C s.mem (q + 8 + 1)) fun v' => if v' - 48 < 10 then bad
          else PM.pure (SR.norm (L (((v3T a) <<< (3 : Nat)) + ((v3T a) <<< (1 : Nat)) + (v - 48)) (q + 8 + 1)))
      else PM.pure (SR.norm (L (v3T a) (q + 8)))
  else if mk8 a &&& 281470681743360 ≠ 0 then
    if mk8 a &&& 1095216660480 ≠ 0 then PM.pure (SR.norm (L (v2T (a <<< (32 : Nat))) (q + 4)))
      else PM.pure (SR.norm (L (v3T (a <<< (24 : Nat))) (q + 5)))
  else if mk8 a &&& 71776119061217280 ≠ 0 then PM.pure (SR.norm (L (v3T (a <<< (16 : Nat))) (q + 6)))
    else PM.pure (SR.norm (L (v3T (a <<< (8 : Nat))) (q + 7)))

theorem nw_add (p : W) (d k : Nat) : p + nw d + nw k = p + nw (d + k) := by unfold nw; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem dg9 : ∀ b, b < 256 → (nw b - 48 < 10 → (b ^^^ 48) ≤ 9 ∧ (nw b - 48).toNat = (b ^^^ 48)) := by
  have h : ∀ b : Fin 256, (nw b.val - 48 < 10 → (b.val ^^^ 48) ≤ 9 ∧ (nw b.val - 48).toNat = (b.val ^^^ 48)) := by decide +kernel
  exact fun b hb => h ⟨b, hb⟩

theorem dg9n : ∀ b, b < 256 → ¬ (nw b - 48 < 10) → 9 < (b ^^^ 48) := by
  have h : ∀ b : Fin 256, ¬ (nw b.val - 48 < 10) → 9 < (b.val ^^^ 48) := by decide +kernel
  exact fun b hb => h ⟨b, hb⟩

/-- A word whose bytes were moved up: the low ones are 0. -/
theorem shl_low {a : W} {k l h : Nat} (e : a.toNat * 2 ^ k = l + 2 ^ 64 * h) (hl : l < 2 ^ 64) : (a <<< k).toNat = l := by
  rw [shl_nat, e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]

section
variable {B : Nat → Nat} {a : W} {d : Nat}

theorem nv2 (hB : ∀ k, dg B k < 256) (ha : a.toNat = W8 (dg B) d) (h : dg B d ≤ 9 ∧ dg B (d + 1) ≤ 9) : (v2T (a <<< (48 : Nat))).toNat = dvf (dg B) d 2 0 ∧ dvf (dg B) d 2 0 < 100 := by
  obtain ⟨h0, h1⟩ := h
  have e : dvf (dg B) d 2 0 = 10 * dg B d + dg B (d + 1) := by show 10 * (10 * 0 + dg B d) + dg B (d + 1) = _; omega
  have b2 := hB (d + 2)
  have b3 := hB (d + 3)
  have b4 := hB (d + 4)
  have b5 := hB (d + 5)
  have b6 := hB (d + 6)
  have b7 := hB (d + 7)
  have e1 : W8 (dg B) d * 2 ^ 48 = (281474976710656 * dg B d + 72057594037927936 * dg B (d + 1)) + 2 ^ 64 * (1 * dg B (d + 2) + 256 * dg B (d + 3) + 65536 * dg B (d + 4) + 16777216 * dg B (d + 5) + 4294967296 * dg B (d + 6) + 1099511627776 * dg B (d + 7)) := by unfold W8; omega
  have e2 : 281474976710656 * dg B d + 72057594037927936 * dg B (d + 1) < 2 ^ 64 := by omega
  have e3 := shl_low (k := 48) ((congrArg (· * 2 ^ 48) ha).trans e1) e2
  have e4 : 281474976710656 * dg B d + 72057594037927936 * dg B (d + 1) = 0 + 256 * 0 + 65536 * 0 + 16777216 * 0 + 4294967296 * 0 + 1099511627776 * 0 + 281474976710656 * (dg B d) + 72057594037927936 * (dg B (d + 1)) := by omega
  have e5 := val2 (e3.trans e4) ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, h0, h1⟩
  rw [e]
  clear ha e e3 e4 e1 e2
  exact ⟨e5.trans (by clear e5; omega), by clear e5; omega⟩

theorem nv3 (hB : ∀ k, dg B k < 256) (ha : a.toNat = W8 (dg B) d) (h : dg B d ≤ 9 ∧ dg B (d + 1) ≤ 9 ∧ dg B (d + 2) ≤ 9) : (v2T (a <<< (40 : Nat))).toNat = dvf (dg B) d 3 0 ∧ dvf (dg B) d 3 0 < 1000 := by
  obtain ⟨h0, h1, h2⟩ := h
  have e : dvf (dg B) d 3 0 = 100 * dg B d + 10 * dg B (d + 1) + dg B (d + 2) := by show 10 * (10 * (10 * 0 + dg B d) + dg B (d + 1)) + dg B (d + 2) = _; omega
  have b3 := hB (d + 3)
  have b4 := hB (d + 4)
  have b5 := hB (d + 5)
  have b6 := hB (d + 6)
  have b7 := hB (d + 7)
  have e1 : W8 (dg B) d * 2 ^ 40 = (1099511627776 * dg B d + 281474976710656 * dg B (d + 1) + 72057594037927936 * dg B (d + 2)) + 2 ^ 64 * (1 * dg B (d + 3) + 256 * dg B (d + 4) + 65536 * dg B (d + 5) + 16777216 * dg B (d + 6) + 4294967296 * dg B (d + 7)) := by unfold W8; omega
  have e2 : 1099511627776 * dg B d + 281474976710656 * dg B (d + 1) + 72057594037927936 * dg B (d + 2) < 2 ^ 64 := by omega
  have e3 := shl_low (k := 40) ((congrArg (· * 2 ^ 40) ha).trans e1) e2
  have e4 : 1099511627776 * dg B d + 281474976710656 * dg B (d + 1) + 72057594037927936 * dg B (d + 2) = 0 + 256 * 0 + 65536 * 0 + 16777216 * 0 + 4294967296 * 0 + 1099511627776 * (dg B d) + 281474976710656 * (dg B (d + 1)) + 72057594037927936 * (dg B (d + 2)) := by omega
  have e5 := val2 (e3.trans e4) ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, h0, h1, h2⟩
  rw [e]
  clear ha e e3 e4 e1 e2
  exact ⟨e5.trans (by clear e5; omega), by clear e5; omega⟩

theorem nv4 (hB : ∀ k, dg B k < 256) (ha : a.toNat = W8 (dg B) d) (h : dg B d ≤ 9 ∧ dg B (d + 1) ≤ 9 ∧ dg B (d + 2) ≤ 9 ∧ dg B (d + 3) ≤ 9) : (v2T (a <<< (32 : Nat))).toNat = dvf (dg B) d 4 0 ∧ dvf (dg B) d 4 0 < 10000 := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have e : dvf (dg B) d 4 0 = 1000 * dg B d + 100 * dg B (d + 1) + 10 * dg B (d + 2) + dg B (d + 3) := by show 10 * (10 * (10 * (10 * 0 + dg B d) + dg B (d + 1)) + dg B (d + 2)) + dg B (d + 3) = _; omega
  have b4 := hB (d + 4)
  have b5 := hB (d + 5)
  have b6 := hB (d + 6)
  have b7 := hB (d + 7)
  have e1 : W8 (dg B) d * 2 ^ 32 = (4294967296 * dg B d + 1099511627776 * dg B (d + 1) + 281474976710656 * dg B (d + 2) + 72057594037927936 * dg B (d + 3)) + 2 ^ 64 * (1 * dg B (d + 4) + 256 * dg B (d + 5) + 65536 * dg B (d + 6) + 16777216 * dg B (d + 7)) := by unfold W8; omega
  have e2 : 4294967296 * dg B d + 1099511627776 * dg B (d + 1) + 281474976710656 * dg B (d + 2) + 72057594037927936 * dg B (d + 3) < 2 ^ 64 := by omega
  have e3 := shl_low (k := 32) ((congrArg (· * 2 ^ 32) ha).trans e1) e2
  have e4 : 4294967296 * dg B d + 1099511627776 * dg B (d + 1) + 281474976710656 * dg B (d + 2) + 72057594037927936 * dg B (d + 3) = 0 + 256 * 0 + 65536 * 0 + 16777216 * 0 + 4294967296 * (dg B d) + 1099511627776 * (dg B (d + 1)) + 281474976710656 * (dg B (d + 2)) + 72057594037927936 * (dg B (d + 3)) := by omega
  have e5 := val2 (e3.trans e4) ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, h0, h1, h2, h3⟩
  rw [e]
  clear ha e e3 e4 e1 e2
  exact ⟨e5.trans (by clear e5; omega), by clear e5; omega⟩

theorem nv5 (hB : ∀ k, dg B k < 256) (ha : a.toNat = W8 (dg B) d) (h : dg B d ≤ 9 ∧ dg B (d + 1) ≤ 9 ∧ dg B (d + 2) ≤ 9 ∧ dg B (d + 3) ≤ 9 ∧ dg B (d + 4) ≤ 9) : (v3T (a <<< (24 : Nat))).toNat = dvf (dg B) d 5 0 ∧ dvf (dg B) d 5 0 < 100000 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  have e : dvf (dg B) d 5 0 = 10000 * dg B d + 1000 * dg B (d + 1) + 100 * dg B (d + 2) + 10 * dg B (d + 3) + dg B (d + 4) := by show 10 * (10 * (10 * (10 * (10 * 0 + dg B d) + dg B (d + 1)) + dg B (d + 2)) + dg B (d + 3)) + dg B (d + 4) = _; omega
  have b5 := hB (d + 5)
  have b6 := hB (d + 6)
  have b7 := hB (d + 7)
  have e1 : W8 (dg B) d * 2 ^ 24 = (16777216 * dg B d + 4294967296 * dg B (d + 1) + 1099511627776 * dg B (d + 2) + 281474976710656 * dg B (d + 3) + 72057594037927936 * dg B (d + 4)) + 2 ^ 64 * (1 * dg B (d + 5) + 256 * dg B (d + 6) + 65536 * dg B (d + 7)) := by unfold W8; omega
  have e2 : 16777216 * dg B d + 4294967296 * dg B (d + 1) + 1099511627776 * dg B (d + 2) + 281474976710656 * dg B (d + 3) + 72057594037927936 * dg B (d + 4) < 2 ^ 64 := by omega
  have e3 := shl_low (k := 24) ((congrArg (· * 2 ^ 24) ha).trans e1) e2
  have e4 : 16777216 * dg B d + 4294967296 * dg B (d + 1) + 1099511627776 * dg B (d + 2) + 281474976710656 * dg B (d + 3) + 72057594037927936 * dg B (d + 4) = 0 + 256 * 0 + 65536 * 0 + 16777216 * (dg B d) + 4294967296 * (dg B (d + 1)) + 1099511627776 * (dg B (d + 2)) + 281474976710656 * (dg B (d + 3)) + 72057594037927936 * (dg B (d + 4)) := by omega
  have e5 := val3 (e3.trans e4) ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, h0, h1, h2, h3, h4⟩
  rw [e]
  clear ha e e3 e4 e1 e2
  exact ⟨e5.trans (by clear e5; omega), by clear e5; omega⟩

theorem nv6 (hB : ∀ k, dg B k < 256) (ha : a.toNat = W8 (dg B) d) (h : dg B d ≤ 9 ∧ dg B (d + 1) ≤ 9 ∧ dg B (d + 2) ≤ 9 ∧ dg B (d + 3) ≤ 9 ∧ dg B (d + 4) ≤ 9 ∧ dg B (d + 5) ≤ 9) : (v3T (a <<< (16 : Nat))).toNat = dvf (dg B) d 6 0 ∧ dvf (dg B) d 6 0 < 1000000 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  have e : dvf (dg B) d 6 0 = 100000 * dg B d + 10000 * dg B (d + 1) + 1000 * dg B (d + 2) + 100 * dg B (d + 3) + 10 * dg B (d + 4) + dg B (d + 5) := by show 10 * (10 * (10 * (10 * (10 * (10 * 0 + dg B d) + dg B (d + 1)) + dg B (d + 2)) + dg B (d + 3)) + dg B (d + 4)) + dg B (d + 5) = _; omega
  have b6 := hB (d + 6)
  have b7 := hB (d + 7)
  have e1 : W8 (dg B) d * 2 ^ 16 = (65536 * dg B d + 16777216 * dg B (d + 1) + 4294967296 * dg B (d + 2) + 1099511627776 * dg B (d + 3) + 281474976710656 * dg B (d + 4) + 72057594037927936 * dg B (d + 5)) + 2 ^ 64 * (1 * dg B (d + 6) + 256 * dg B (d + 7)) := by unfold W8; omega
  have e2 : 65536 * dg B d + 16777216 * dg B (d + 1) + 4294967296 * dg B (d + 2) + 1099511627776 * dg B (d + 3) + 281474976710656 * dg B (d + 4) + 72057594037927936 * dg B (d + 5) < 2 ^ 64 := by omega
  have e3 := shl_low (k := 16) ((congrArg (· * 2 ^ 16) ha).trans e1) e2
  have e4 : 65536 * dg B d + 16777216 * dg B (d + 1) + 4294967296 * dg B (d + 2) + 1099511627776 * dg B (d + 3) + 281474976710656 * dg B (d + 4) + 72057594037927936 * dg B (d + 5) = 0 + 256 * 0 + 65536 * (dg B d) + 16777216 * (dg B (d + 1)) + 4294967296 * (dg B (d + 2)) + 1099511627776 * (dg B (d + 3)) + 281474976710656 * (dg B (d + 4)) + 72057594037927936 * (dg B (d + 5)) := by omega
  have e5 := val3 (e3.trans e4) ⟨Nat.zero_le _, Nat.zero_le _, h0, h1, h2, h3, h4, h5⟩
  rw [e]
  clear ha e e3 e4 e1 e2
  exact ⟨e5.trans (by clear e5; omega), by clear e5; omega⟩

theorem nv7 (hB : ∀ k, dg B k < 256) (ha : a.toNat = W8 (dg B) d) (h : dg B d ≤ 9 ∧ dg B (d + 1) ≤ 9 ∧ dg B (d + 2) ≤ 9 ∧ dg B (d + 3) ≤ 9 ∧ dg B (d + 4) ≤ 9 ∧ dg B (d + 5) ≤ 9 ∧ dg B (d + 6) ≤ 9) : (v3T (a <<< (8 : Nat))).toNat = dvf (dg B) d 7 0 ∧ dvf (dg B) d 7 0 < 10000000 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  have e : dvf (dg B) d 7 0 = 1000000 * dg B d + 100000 * dg B (d + 1) + 10000 * dg B (d + 2) + 1000 * dg B (d + 3) + 100 * dg B (d + 4) + 10 * dg B (d + 5) + dg B (d + 6) := by show 10 * (10 * (10 * (10 * (10 * (10 * (10 * 0 + dg B d) + dg B (d + 1)) + dg B (d + 2)) + dg B (d + 3)) + dg B (d + 4)) + dg B (d + 5)) + dg B (d + 6) = _; omega
  have b7 := hB (d + 7)
  have e1 : W8 (dg B) d * 2 ^ 8 = (256 * dg B d + 65536 * dg B (d + 1) + 16777216 * dg B (d + 2) + 4294967296 * dg B (d + 3) + 1099511627776 * dg B (d + 4) + 281474976710656 * dg B (d + 5) + 72057594037927936 * dg B (d + 6)) + 2 ^ 64 * (1 * dg B (d + 7)) := by unfold W8; omega
  have e2 : 256 * dg B d + 65536 * dg B (d + 1) + 16777216 * dg B (d + 2) + 4294967296 * dg B (d + 3) + 1099511627776 * dg B (d + 4) + 281474976710656 * dg B (d + 5) + 72057594037927936 * dg B (d + 6) < 2 ^ 64 := by omega
  have e3 := shl_low (k := 8) ((congrArg (· * 2 ^ 8) ha).trans e1) e2
  have e4 : 256 * dg B d + 65536 * dg B (d + 1) + 16777216 * dg B (d + 2) + 4294967296 * dg B (d + 3) + 1099511627776 * dg B (d + 4) + 281474976710656 * dg B (d + 5) + 72057594037927936 * dg B (d + 6) = 0 + 256 * (dg B d) + 65536 * (dg B (d + 1)) + 16777216 * (dg B (d + 2)) + 4294967296 * (dg B (d + 3)) + 1099511627776 * (dg B (d + 4)) + 281474976710656 * (dg B (d + 5)) + 72057594037927936 * (dg B (d + 6)) := by omega
  have e5 := val3 (e3.trans e4) ⟨Nat.zero_le _, h0, h1, h2, h3, h4, h5, h6⟩
  rw [e]
  clear ha e e3 e4 e1 e2
  exact ⟨e5.trans (by clear e5; omega), by clear e5; omega⟩

theorem nv8 (hB : ∀ k, dg B k < 256) (ha : a.toNat = W8 (dg B) d) (h : dg B d ≤ 9 ∧ dg B (d + 1) ≤ 9 ∧ dg B (d + 2) ≤ 9 ∧ dg B (d + 3) ≤ 9 ∧ dg B (d + 4) ≤ 9 ∧ dg B (d + 5) ≤ 9 ∧ dg B (d + 6) ≤ 9 ∧ dg B (d + 7) ≤ 9) : (v3T a).toNat = dvf (dg B) d 8 0 ∧ dvf (dg B) d 8 0 < 100000000 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have e : dvf (dg B) d 8 0 = 10000000 * dg B d + 1000000 * dg B (d + 1) + 100000 * dg B (d + 2) + 10000 * dg B (d + 3) + 1000 * dg B (d + 4) + 100 * dg B (d + 5) + 10 * dg B (d + 6) + dg B (d + 7) := by show 10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * 0 + dg B d) + dg B (d + 1)) + dg B (d + 2)) + dg B (d + 3)) + dg B (d + 4)) + dg B (d + 5)) + dg B (d + 6)) + dg B (d + 7) = _; omega
  have e3 : a.toNat = 1 * dg B d + 256 * dg B (d + 1) + 65536 * dg B (d + 2) + 16777216 * dg B (d + 3) + 4294967296 * dg B (d + 4) + 1099511627776 * dg B (d + 5) + 281474976710656 * dg B (d + 6) + 72057594037927936 * dg B (d + 7) := ha.trans (by unfold W8; omega)
  have e4 : 1 * dg B d + 256 * dg B (d + 1) + 65536 * dg B (d + 2) + 16777216 * dg B (d + 3) + 4294967296 * dg B (d + 4) + 1099511627776 * dg B (d + 5) + 281474976710656 * dg B (d + 6) + 72057594037927936 * dg B (d + 7) = (dg B d) + 256 * (dg B (d + 1)) + 65536 * (dg B (d + 2)) + 16777216 * (dg B (d + 3)) + 4294967296 * (dg B (d + 4)) + 1099511627776 * (dg B (d + 5)) + 281474976710656 * (dg B (d + 6)) + 72057594037927936 * (dg B (d + 7)) := by omega
  have e5 := val3 (e3.trans e4) ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  rw [e]
  clear ha e e3 e4
  exact ⟨e5.trans (by clear e5; omega), by clear e5; omega⟩

end

set_option maxHeartbeats 1600000 in
/-- **The block reads a number, all of its digits**, or fails. -/
theorem digT_end {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} {p a q : W} {d : Nat} {bad : PM σ SR} {L : W → W → List W} {Q : SR → St σ → Prop} (hq : q = p + nw d)
    (hdom : ∀ k, k < 10 → C.dom (align8 (p + nw (d + k))) = true) (ha : a.toNat = W8 (dg (Bt s.mem p)) d) (hbad : wp bad Q X s)
    (hL : ∀ n v, NumAt (Bt s.mem p) d n v → 9 < dg (Bt s.mem p) (d + n) → Q (.norm (L (nw v) (p + nw (d + n)))) s) : wp (digT C a q bad L) Q X s := by
  subst hq
  have hB := Bt_lt s.mem p
  have hF := dg_lt hB
  generalize hBB : Bt s.mem p = B at *
  obtain ⟨k1, k2, k3, k4⟩ := mk_dig hF ha
  have ke := mk_end hF ha
  have mz : mk8 a = 0 ↔ (mk8 a).toNat = 0 := ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  have m1 : mk8 a &&& 65280 = 0 ↔ (mk8 a).toNat / 2 ^ 8 % 2 ^ 8 = 0 := msk0 _ 8 8 (by decide)
  have m8 : mk8 a &&& 255 = 0 ↔ (mk8 a).toNat / 2 ^ 0 % 2 ^ 8 = 0 := msk0 _ 0 8 (by decide)
  have m16 : mk8 a &&& 65535 = 0 ↔ (mk8 a).toNat / 2 ^ 0 % 2 ^ 16 = 0 := msk0 _ 0 16 (by decide)
  have m32 : mk8 a &&& 4294967295 = 0 ↔ (mk8 a).toNat / 2 ^ 0 % 2 ^ 32 = 0 := msk0 _ 0 32 (by decide)
  have m2 : mk8 a &&& 16711680 = 0 ↔ (mk8 a).toNat / 2 ^ 16 % 2 ^ 8 = 0 := msk0 _ 16 8 (by decide)
  have m45 : mk8 a &&& 281470681743360 = 0 ↔ (mk8 a).toNat / 2 ^ 32 % 2 ^ 16 = 0 := msk0 _ 32 16 (by decide)
  have m4 : mk8 a &&& 1095216660480 = 0 ↔ (mk8 a).toNat / 2 ^ 32 % 2 ^ 8 = 0 := msk0 _ 32 8 (by decide)
  have m6 : mk8 a &&& 71776119061217280 = 0 ↔ (mk8 a).toNat / 2 ^ 48 % 2 ^ 8 = 0 := msk0 _ 48 8 (by decide)
  have a0 : (a &&& 255).toNat = dg B d := by
    rw [msk_nat a 0 8 (by decide), ha]; have := hF d; unfold W8; omega
  have a00 : a &&& 255 = 0 ↔ dg B d = 0 := ⟨fun h => by rw [← a0, h]; rfl, fun h => BitVec.eq_of_toNat_eq (a0.trans h)⟩
  -- a number of n digits
  have out : ∀ (n : Nat) (w q' : W), n + 1 ≤ 9 → q' = p + nw (d + (n + 1)) → (∀ k, k < n + 1 → dg B (d + k) ≤ 9) → dg B d ≠ 0 → w.toNat = dvf (dg B) d (n + 1) 0 → dvf (dg B) d (n + 1) 0 < 1000000000 → 9 < dg B (d + (n + 1)) →
      wp (PM.pure (SR.norm (L w q')) : PM σ SR) Q X s := fun n w q' h9 hq h h0 hw hv hd => by
    refine wp_pure ?_
    rw [hq, show w = nw (dvf (dg B) d (n + 1) 0) from BitVec.eq_of_toNat_eq (by rw [hw, nw_toNat (by omega)])]
    exact hL _ _ (num_at hB h h0 h9 hv) hd
  have st : ∀ (k : Nat) (c : W), c = nw k → p + nw d + c = p + nw (d + k) := fun k c e => by rw [e, nw_add]
  unfold digT
  refine wp_ite (fun c0 => ?_) fun c0 => ?_
  · refine wp_ite (fun _ => hbad) fun cz => wp_pure ?_
    rw [st 1 1 rfl]
    have z := a00.1 c0
    have zb : B d = 48 := by have := dg_dig _ (hB d) (by show dg B d ≤ 9; omega); have h2 : dg B d = B d - 48 := this.2.2; omega
    exact hL 1 0 ⟨⟨[48], rfl, .zero, .one zb⟩, by decide, by decide, by decide⟩ (Nat.not_le.mp fun g => cz (m1.2 (by have := (ke (by omega) g).1; omega)))
  have c0' : dg B d ≠ 0 := fun h => c0 (a00.2 h)
  refine wp_ite (fun c1 => ?_) fun c1 => ?_
  · refine wp_ite (fun c2 => ?_) fun c2 => ?_
    · refine wp_ite (fun _ => hbad) fun c3 => ?_
      have h0 := k1 (by have := m8.1 (Decidable.not_not.mp c3); omega)
      exact out 0 _ _ (by decide) (st 1 1 rfl) (fun k hk => by obtain rfl : k = 0 := by omega
                                                               exact h0) c0' (a0.trans (by show _ = 10 * 0 + dg B d; omega)) (by show 10 * 0 + dg B d < _; omega) (Nat.not_le.mp fun g => c2 (m16.2 (by have := (ke h0 g).1; omega)))
    · have c2 := m16.1 (Decidable.not_not.mp c2)
      refine wp_ite (fun c3 => ?_) fun c3 => ?_
      · have h := k2 (by omega)
        obtain ⟨v1, v2⟩ := nv2 hF ha h
        exact out 1 _ _ (by decide) (st 2 2 rfl) (fun k hk => by have : k = 0 ∨ k = 1 := by omega
                                                                 rcases this with rfl | rfl; exact h.1; exact h.2) c0' v1 (Nat.lt_of_lt_of_le v2 (by decide)) (Nat.not_le.mp fun g => c3 (m2.2 (by have := ((ke h.1 h.2).2 g).1; omega)))
      · have c3 := m2.1 (Decidable.not_not.mp c3)
        have h := k3 (by omega)
        obtain ⟨v1, v2⟩ := nv3 hF ha h
        exact out 2 _ _ (by decide) (st 3 3 rfl) (fun k hk => by have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
                                                                 rcases this with rfl | rfl | rfl; exact h.1; exact h.2.1; exact h.2.2) c0' v1 (Nat.lt_of_lt_of_le v2 (by decide)) (Nat.not_le.mp fun g => c1 (m32.2 (by have := (((ke h.1 h.2.1).2 h.2.2).2 g).1; omega)))
  have c1 := m32.1 (Decidable.not_not.mp c1)
  obtain ⟨h0, h1, h2, h3, j4, j5, j6, j7⟩ := k4 (by omega)
  refine wp_ite (fun c2 => ?_) fun c2 => ?_
  · obtain ⟨h4, h5, h6, h7⟩ := j7 (by rw [c2]; rfl)
    obtain ⟨v1, v2⟩ := nv8 hF ha ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    have h8 : ∀ k, k < 8 → dg B (d + k) ≤ 9 := fun k hk => by
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    rw [st 8 8 rfl, show p + nw (d + 8) + 1 = p + nw (d + 9) from nw_add p (d + 8) 1]
    refine wp_ev (by rw [ld8_bt s.mem (hdom 8 (by decide)), hBB]) (wp_ite (fun c3 => ?_) fun c8 => out 7 _ _ (by decide) rfl h8 c0' v1 (Nat.lt_of_lt_of_le v2 (by decide)) (dg9n _ (hB (d + 8)) c8))
    refine wp_ev (by rw [ld8_bt s.mem (hdom 9 (by decide)), hBB]) (wp_ite (fun _ => hbad) fun cn => ?_)
    obtain ⟨g1, g2⟩ := dg9 _ (hB (d + 8)) c3
    have e9 : dvf (dg B) d 9 0 = 10 * dvf (dg B) d 8 0 + dg B (d + 8) := rfl
    have g1 : dg B (d + 8) ≤ 9 := g1
    have l9 : dvf (dg B) d 9 0 < 1000000000 := by rw [e9]; omega
    refine out 8 _ _ (by decide) rfl (fun k hk => ?_) c0' ?_ l9 (dg9n _ (hB (d + 9)) cn)
    · by_cases e : k = 8
      · subst e; exact g1
      · exact h8 k (by omega)
    · refine Eq.trans ?_ e9.symm
      rw [BitVec.toNat_add, BitVec.toNat_add, shl_nat, shl_nat, v1, g2, show B (d + 8) ^^^ 48 = dg B (d + 8) from rfl]; omega
  refine wp_ite (fun c3 => ?_) fun c3 => ?_
  · refine wp_ite (fun c4 => ?_) fun c4 => ?_
    · obtain ⟨v1, v2⟩ := nv4 hF ha ⟨h0, h1, h2, h3⟩
      exact out 3 _ _ (by decide) (st 4 4 rfl) (fun k hk => by have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
                                                               rcases this with rfl | rfl | rfl | rfl <;> assumption) c0' v1 (Nat.lt_of_lt_of_le v2 (by decide)) (Nat.not_le.mp fun g => c4 (m4.2 (by have := ((((ke h0 h1).2 h2).2 h3).2 g).1; omega)))
    · have c4 := m4.1 (Decidable.not_not.mp c4)
      have h4 := j4 (by omega)
      obtain ⟨v1, v2⟩ := nv5 hF ha ⟨h0, h1, h2, h3, h4⟩
      exact out 4 _ _ (by decide) (st 5 5 rfl) (fun k hk => by have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
                                                               rcases this with rfl | rfl | rfl | rfl | rfl <;> assumption) c0' v1 (Nat.lt_of_lt_of_le v2 (by decide)) (Nat.not_le.mp fun g => c3 (m45.2 (by have := (((((ke h0 h1).2 h2).2 h3).2 h4).2 g).1; omega)))
  have c3 := m45.1 (Decidable.not_not.mp c3)
  refine wp_ite (fun c4 => ?_) fun c4 => ?_
  · obtain ⟨h4, h5⟩ := j5 (by omega)
    obtain ⟨v1, v2⟩ := nv6 hF ha ⟨h0, h1, h2, h3, h4, h5⟩
    exact out 5 _ _ (by decide) (st 6 6 rfl) (fun k hk => by have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
                                                             rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) c0' v1 (Nat.lt_of_lt_of_le v2 (by decide)) (Nat.not_le.mp fun g => c4 (m6.2 (by have := ((((((ke h0 h1).2 h2).2 h3).2 h4).2 h5).2 g).1; omega)))
  · have c4 := m6.1 (Decidable.not_not.mp c4)
    obtain ⟨h4, h5, h6⟩ := j6 (by omega)
    obtain ⟨v1, v2⟩ := nv7 hF ha ⟨h0, h1, h2, h3, h4, h5, h6⟩
    exact out 6 _ _ (by decide) (st 7 7 rfl) (fun k hk => by have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
                                                             rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) c0' v1 (Nat.lt_of_lt_of_le v2 (by decide)) (Nat.not_le.mp fun g => c2 (mz.2 (((((((ke h0 h1).2 h2).2 h3).2 h4).2 h5).2 h6).2 g)))

/-- **The block reads a number**, or fails. -/
theorem digT_wp {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} {p a q : W} {d : Nat} {bad : PM σ SR} {L : W → W → List W} {Q : SR → St σ → Prop} (hq : q = p + nw d)
    (hdom : ∀ k, k < 10 → C.dom (align8 (p + nw (d + k))) = true) (ha : a.toNat = W8 (dg (Bt s.mem p)) d) (hbad : wp bad Q X s)
    (hL : ∀ n v, NumAt (Bt s.mem p) d n v → Q (.norm (L (nw v) (p + nw (d + n)))) s) : wp (digT C a q bad L) Q X s :=
  digT_end hq hdom ha hbad fun n v h _ => hL n v h

end ConPanqueque.Lift.Txt
#print axioms ConPanqueque.Lift.Txt.num_at
#print axioms ConPanqueque.Lift.Txt.mk_dig
#print axioms ConPanqueque.Lift.Txt.msk0
#print axioms ConPanqueque.Lift.Txt.nv2
#print axioms ConPanqueque.Lift.Txt.nv3
#print axioms ConPanqueque.Lift.Txt.nv4
#print axioms ConPanqueque.Lift.Txt.nv5
#print axioms ConPanqueque.Lift.Txt.nv6
#print axioms ConPanqueque.Lift.Txt.nv7
#print axioms ConPanqueque.Lift.Txt.nv8
#print axioms ConPanqueque.Lift.Txt.digT_wp
