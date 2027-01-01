import ConPanqueque.Lift.Checker.Tab64Put
import ConPanqueque.NM.L2.Store
import ConPanqueque.NM.Sh.Ins
import ConPanqueque.NM.Sh.Der

/-!
# the terms of the core on shared terms (`61_sc.pk`) in memory

A term is a number.  The proof keeps, beside the memory, the function `D` from numbers to terms: **`Rows`** says that the row of
every number with a term holds that term, its parts by their numbers.  `D` only grows while a declaration is checked (`Le`), so a fact
`D n = some e` stays true whatever the program writes: no proof has to follow the memory of the rows.

Three ranges: the permanent terms (below `N1`, made by the reader), the closed ones made on the way (from `N1`), and those with a
free variable (from `N3`).  A free variable is the term `fvar n T`, where `n` is its own number and `T` its type, so that distinct
variables are distinct numbers, and a variable's type has only older ones.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche NM.L2 NM.Sh

/-! ## Words -/

/-- Every word of the program's memory is mapped. -/
def Dm (C : Ctx) : Prop := ∀ k : Nat, k % 8 = 0 → 2 ^ 30 ≤ k → k < 335007449088 → C.dom (nw k) = true

theorem nw64 {n : Nat} (h : n < 2 ^ 64) : (nw n).toNat = n := by rw [nw, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem nw_add (a b : Nat) : nw a + nw b = nw (a + b) := by simp [nw, BitVec.ofNat_add]

theorem nw_eq {w : W} {n : Nat} (h : w.toNat = n) : w = nw n := by
  apply BitVec.eq_of_toNat_eq; rw [nw64 (by have := w.isLt; omega), h]

theorem nw_self (w : W) : nw w.toNat = w := by simp [nw]

theorem nw_shl {n k : Nat} (h : n * 2 ^ k < 2 ^ 64) : nw n <<< k = nw (2 ^ k * n) := by
  have hn : n < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right n (Nat.two_pow_pos k)) h
  apply nw_eq; rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, nw64 hn, Nat.mod_eq_of_lt h, Nat.mul_comm]

theorem nw_shr {n k : Nat} (h : n < 2 ^ 64) : nw n >>> k = nw (n / 2 ^ k) := by
  apply nw_eq; rw [BitVec.toNat_ushiftRight, nw64 h, Nat.shiftRight_eq_div_pow]

theorem nw_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : nw a ≠ nw b := fun e => h (by rw [← nw64 ha, e, nw64 hb])

theorem nw_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : nw a = nw b ↔ a = b := ⟨fun e => by rw [← nw64 ha, e, nw64 hb], fun e => e ▸ rfl⟩

theorem nw_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : nw a < nw b ↔ a < b := by rw [BitVec.lt_def, nw64 ha, nw64 hb]
theorem nw_le {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : nw a ≤ nw b ↔ a ≤ b := by rw [BitVec.le_def, nw64 ha, nw64 hb]

/-- Two halves that do not meet. -/
theorem nw_or {a b k : Nat} (ha : a < 2 ^ k) (hb : b * 2 ^ k < 2 ^ 64) : nw a ||| nw (2 ^ k * b) = nw (a + 2 ^ k * b) := by
  rw [Nat.mul_comm] at hb
  have hp := Nat.two_pow_pos k
  have h1 : a < 2 ^ 64 ∨ b = 0 := by
    rcases Nat.eq_zero_or_pos b with h | h
    · exact .inr h
    · exact .inl (by have := Nat.le_mul_of_pos_right (2 ^ k) h; omega)
  rcases h1 with h1 | rfl
  · by_cases h2 : a + 2 ^ k * b < 2 ^ 64
    · apply nw_eq
      rw [BitVec.toNat_or, nw64 h1, nw64 hb, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt ha, Nat.add_comm]
    · exfalso
      have : 2 ^ k * b + 2 ^ k ≤ 2 ^ 64 := by
        rcases Nat.lt_or_ge k 64 with hk | hk
        · have e : (2 : Nat) ^ 64 = 2 ^ k * 2 ^ (64 - k) := by rw [← Nat.pow_add]; congr 1; omega
          rw [e] at hb ⊢
          have := Nat.lt_of_mul_lt_mul_left hb
          calc 2 ^ k * b + 2 ^ k = 2 ^ k * (b + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ ≤ _ := Nat.mul_le_mul_left _ this
        · rcases Nat.eq_zero_or_pos b with h | h
          · subst h; omega
          · have := Nat.le_mul_of_pos_right (2 ^ k) h; have := Nat.pow_le_pow_right (n := 2) (by decide) hk; omega
      omega
  · simp [nw]

theorem nw_and {n k : Nat} (h : n < 2 ^ 64) : nw n &&& nw (2 ^ k - 1) = nw (n % 2 ^ k) := by
  by_cases hk : k ≤ 64
  · apply nw_eq
    have : 2 ^ k - 1 < 2 ^ 64 := by have := Nat.pow_le_pow_right (n := 2) (by decide) hk; have := Nat.two_pow_pos k; omega
    rw [BitVec.toNat_and, nw64 h, nw64 this, Nat.and_two_pow_sub_one_eq_mod]
  · have h1 : 2 ^ 64 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.mod_eq_of_lt (by omega)]
    apply nw_eq
    have e : (nw (2 ^ k - 1)).toNat = 2 ^ 64 - 1 := by
      rw [nw, BitVec.toNat_ofNat]
      have e2 : 2 ^ k = 2 ^ 64 * 2 ^ (k - 64) := by rw [← Nat.pow_add]; congr 1; omega
      have hp := Nat.two_pow_pos (k - 64)
      rw [e2, show 2 ^ 64 * 2 ^ (k - 64) - 1 = (2 ^ 64 - 1) + 2 ^ 64 * (2 ^ (k - 64) - 1) by rw [Nat.mul_sub]; omega, Nat.add_mul_mod_self_left]
    rw [BitVec.toNat_and, nw64 h, e, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

section
variable {C : Ctx} {m m' : W → W}

theorem al_nw {k : Nat} (h : k < 2 ^ 64) : align8 (nw k) = nw (k - k % 8) := by
  apply nw_eq; rw [align8_toNat, nw64 h]; omega

theorem ld64_nw (hD : Dm C) {k : Nat} (h8 : k % 8 = 0) (h1 : 2 ^ 30 ≤ k) (h2 : k < 335007449088) : ld64 C m (nw k) = some (m (nw k)) := by
  rw [ld64, ite_eq_left (hD k h8 h1 h2)]

theorem ld32_nw (hD : Dm C) {k : Nat} (h4 : k % 4 = 0) (h1 : 2 ^ 30 ≤ k) (h2 : k < 335007449088) :
    ld32 C m (nw k) = some (if k % 8 = 0 then lo32 (m (nw k)) else hi32 (m (nw (k - 4)))) := by
  have e : (nw k).toNat = k := nw64 (by omega)
  rw [ld32_eq C m (by rw [e]; exact h4), al_nw (by omega), ite_eq_left (hD _ (by omega) (by omega) (by omega)), e]
  by_cases h : k % 8 = 0
  · rw [ite_eq_left h, ite_eq_left h, h, Nat.sub_zero]
  · rw [ite_eq_right h, ite_eq_right h, show k % 8 = 4 by omega]

theorem ld8_nw (hD : Dm C) {k : Nat} (h1 : 2 ^ 30 ≤ k) (h2 : k < 335007449088) :
    ld8 C m (nw k) = some (nw ((m (nw (k - k % 8))).toNat / 256 ^ (k % 8) % 256)) := by
  rw [ld8_eq, al_nw (by omega), ite_eq_left (hD _ (by omega) (by omega) (by omega)), nw64 (by omega)]; rfl

theorem st64_nw (hD : Dm C) {k : Nat} (w : W) (h8 : k % 8 = 0) (h1 : 2 ^ 30 ≤ k) (h2 : k < 335007449088) : st64 C m (nw k) w = some (upd1 m (nw k) w) := by
  rw [st64_upd1, ite_eq_left (hD k h8 h1 h2)]

theorem st32_nw (hD : Dm C) {k : Nat} (w : W) (h4 : k % 4 = 0) (h1 : 2 ^ 30 ≤ k) (h2 : k < 335007449088) :
    st32 C m (nw k) w = some (upd1 m (nw (k - k % 8)) (if k % 8 = 0 then setLo (m (nw k)) w else setHi (m (nw (k - 4))) w)) := by
  have e : (nw k).toNat = k := nw64 (by omega)
  rw [st32_eq C m w (by rw [e]; exact h4), al_nw (by omega), ite_eq_left (hD _ (by omega) (by omega) (by omega)), e]
  by_cases h : k % 8 = 0
  · rw [ite_eq_left h, ite_eq_left h, h, Nat.sub_zero]
  · rw [ite_eq_right h, ite_eq_right h, show k % 8 = 4 by omega]

theorem lo_nat (v : W) : (lo32 v).toNat = v.toNat % 2 ^ 32 := by simp only [lo32, BitVec.toNat_ofNat]; omega
theorem hi_nat (v : W) : (hi32 v).toNat = v.toNat / 2 ^ 32 := by have := v.isLt; simp only [hi32, BitVec.toNat_ofNat]; omega
theorem setLo_nat (o v : W) : (setLo o v).toNat = o.toNat / 2 ^ 32 * 2 ^ 32 + v.toNat % 2 ^ 32 := by
  have := o.isLt; simp only [setLo, BitVec.toNat_ofNat]; omega
theorem setHi_nat (o v : W) : (setHi o v).toNat = o.toNat % 2 ^ 32 + v.toNat % 2 ^ 32 * 2 ^ 32 := by
  have := o.isLt; simp only [setHi, BitVec.toNat_ofNat]; omega
end

/-! ## Rows -/

scoped notation "N0" => (2147483648 : Nat)
scoped notation "N1" => (2281701376 : Nat)
scoped notation "N3" => (2290089984 : Nat)
/-- No number is as large. -/
scoped notation "NE" => (2298478592 : Nat)

/-- **The row of the number `n`**: 16 bytes at `16 n`. -/
structure Rw (m : W → W) (n a b c t fl rg : Nat) : Prop where
  w1 : (m (nw (16 * n))).toNat = a + 2 ^ 32 * b
  w2 : (m (nw (16 * n + 8))).toNat = c + 2 ^ 32 * t + 2 ^ 40 * fl + 2 ^ 48 * rg
  a : a < 2 ^ 32
  b : b < 2 ^ 32
  c : c < 2 ^ 32
  t : t < 2 ^ 8
  fl : fl < 2 ^ 8
  rg : rg < 2 ^ 16

section
variable {C : Ctx} {m m' : W → W} {n a b c t fl rg : Nat}

theorem sh4 (hn : n < 2 ^ 32) : nw n <<< (4 : Nat) = nw (16 * n) := nw_shl (by omega)
theorem sh4' (hn : n < 2 ^ 32) (k : Nat) : nw n <<< (4 : Nat) + nw k = nw (16 * n + k) := by rw [sh4 hn, nw_add]

theorem Rw.congr (h : Rw m n a b c t fl rg) (e1 : m' (nw (16 * n)) = m (nw (16 * n))) (e2 : m' (nw (16 * n + 8)) = m (nw (16 * n + 8))) : Rw m' n a b c t fl rg :=
  ⟨by rw [e1]; exact h.w1, by rw [e2]; exact h.w2, h.a, h.b, h.c, h.t, h.fl, h.rg⟩

/-- A number in one of the ranges. -/
def Rng (n : Nat) : Prop := N0 ≤ n ∧ n < NE

theorem Rng.ad {n : Nat} (h : Rng n) : n < 2 ^ 32 ∧ 2 ^ 30 ≤ 16 * n ∧ 16 * n + 16 < 335007449088 := by
  obtain ⟨h1, h2⟩ := h; omega

theorem Rw.rd1 (h : Rw m n a b c t fl rg) (hD : Dm C) (hn : Rng n) : ld64 C m (nw n <<< (4 : Nat)) = some (nw (a + 2 ^ 32 * b)) := by
  have q := hn.ad; rw [sh4 q.1, ld64_nw hD (by omega) q.2.1 (by omega)]; exact congrArg some (nw_eq h.w1)
theorem Rw.rd2 (h : Rw m n a b c t fl rg) (hD : Dm C) (hn : Rng n) : ld64 C m (nw n <<< (4 : Nat) + 8) = some (nw (c + 2 ^ 32 * t + 2 ^ 40 * fl + 2 ^ 48 * rg)) := by
  have q := hn.ad; rw [show (8 : W) = nw 8 from rfl, sh4' q.1, ld64_nw hD (by omega) (by omega) (by omega)]; exact congrArg some (nw_eq h.w2)
theorem Rw.rdA (h : Rw m n a b c t fl rg) (hD : Dm C) (hn : Rng n) : ld32 C m (nw n <<< (4 : Nat)) = some (nw a) := by
  have q := hn.ad; have := h.a
  rw [sh4 q.1, ld32_nw hD (by omega) q.2.1 (by omega), ite_eq_left (by omega)]; exact congrArg some (nw_eq (by rw [lo_nat, h.w1]; omega))
theorem Rw.rdB (h : Rw m n a b c t fl rg) (hD : Dm C) (hn : Rng n) : ld32 C m (nw n <<< (4 : Nat) + 4) = some (nw b) := by
  have q := hn.ad; have := h.a
  rw [show (4 : W) = nw 4 from rfl, sh4' q.1, ld32_nw hD (by omega) (by omega) (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]; exact congrArg some (nw_eq (by rw [hi_nat, h.w1]; omega))
theorem Rw.rdC (h : Rw m n a b c t fl rg) (hD : Dm C) (hn : Rng n) : ld32 C m (nw n <<< (4 : Nat) + 8) = some (nw c) := by
  have q := hn.ad; have := h.c
  rw [show (8 : W) = nw 8 from rfl, sh4' q.1, ld32_nw hD (by omega) (by omega) (by omega), ite_eq_left (by omega)]; exact congrArg some (nw_eq (by rw [lo_nat, h.w2]; omega))
theorem Rw.rdT (h : Rw m n a b c t fl rg) (hD : Dm C) (hn : Rng n) : ld8 C m (nw n <<< (4 : Nat) + 12) = some (nw t) := by
  have q := hn.ad; have := h.c; have := h.t
  rw [show (12 : W) = nw 12 from rfl, sh4' q.1, ld8_nw hD (by omega) (by omega), show (16 * n + 12) % 8 = 4 by omega, show 16 * n + 12 - 4 = 16 * n + 8 by omega, h.w2]
  refine congrArg (fun x => some (nw x)) ?_; omega
theorem Rw.rdF (h : Rw m n a b c t fl rg) (hD : Dm C) (hn : Rng n) : ld8 C m (nw n <<< (4 : Nat) + 13) = some (nw fl) := by
  have q := hn.ad; have := h.c; have := h.t; have := h.fl
  rw [show (13 : W) = nw 13 from rfl, sh4' q.1, ld8_nw hD (by omega) (by omega), show (16 * n + 13) % 8 = 5 by omega, show 16 * n + 13 - 5 = 16 * n + 8 by omega, h.w2]
  refine congrArg (fun x => some (nw x)) ?_; omega
theorem Rw.rdG (h : Rw m n a b c t fl rg) (hD : Dm C) (hn : Rng n) : ∃ v, ld32 C m (nw n <<< (4 : Nat) + 12) = some v ∧ v >>> (16 : Nat) = nw rg := by
  have q := hn.ad; have := h.c; have := h.t; have := h.fl; have := h.rg
  refine ⟨_, by rw [show (12 : W) = nw 12 from rfl, sh4' q.1, ld32_nw hD (by omega) (by omega) (by omega), ite_eq_right (by omega)], ?_⟩
  refine nw_eq ?_
  rw [show 16 * n + 12 - 4 = 16 * n + 8 by omega, BitVec.toNat_ushiftRight, hi_nat, h.w2, Nat.shiftRight_eq_div_pow]; omega
end

/-! ## What a row says -/

/-- **The term of a row**, given the terms of its parts.  (The fields that a tag does not use are left open.) -/
inductive Rd (D : Nat → Option Expr) (A : Atoms) (n : Nat) : Nat → Nat → Nat → Nat → Expr → Prop
  | bvar {i b c} : Rd D A n 1 i b c (.bvar i)
  | sort {l b c} : l < A.nl → Rd D A n 2 l b c (.sort (A.lvl l))
  | const {k ls c} : k < 2 ^ 27 → ls < A.nls → Rd D A n 3 k ls c (.const (A.name k) (A.lvls ls))
  | app {f x h F X} : D f = some F → D x = some X → D h = some F.getAppFn → f < n → x < n → h < n → Rd D A n 4 f x h (.app F X)
  | lam {t b c T E} : D t = some T → D b = some E → t < n → b < n → Rd D A n 5 t b c (.lam T E)
  | pi {t b c T E} : D t = some T → D b = some E → t < n → b < n → Rd D A n 6 t b c (.forallE T E)
  | letE {t v b T V E} : D t = some T → D v = some V → D b = some E → t < n → v < n → b < n → Rd D A n 7 t v b (.letE T V E)
  | nat {x b c} : Rd D A n 8 x b c (.lit (.natVal x))
  | big {x b c y} : Rd D A n 9 x b c (.lit (.natVal y))
  | str {x b c y} : Rd D A n 10 x b c (.lit (.strVal y))
  | bytes {x b c y} : Rd D A n 11 x b c (.lit (.byteArrayVal y))
  | proj {s e i E} : s < 2 ^ 27 → D e = some E → e < n → Rd D A n 12 s e i (.proj (A.name s) i E)
  | fvar {k d c T} : D d = some T → d < n → Rd D A n 14 k d c (.fvar n T)

/-- The map grows. -/
def Le (D D' : Nat → Option Expr) : Prop := ∀ n e, D n = some e → D' n = some e

theorem Le.refl (D : Nat → Option Expr) : Le D D := fun _ _ h => h
theorem Le.trans {D D' D'' : Nat → Option Expr} (h : Le D D') (h' : Le D' D'') : Le D D'' := fun n e q => h' n e (h n e q)

/-- One term more. -/
def put (D : Nat → Option Expr) (n : Nat) (e : Expr) : Nat → Option Expr := fun i => if i = n then some e else D i

theorem put_self (D : Nat → Option Expr) (n : Nat) (e : Expr) : put D n e n = some e := if_pos rfl
theorem put_ne {D : Nat → Option Expr} {n i : Nat} {e : Expr} (h : i ≠ n) : put D n e i = D i := if_neg h
theorem Le.put {D : Nat → Option Expr} {n : Nat} {e : Expr} (h : D n = none) : Le D (put D n e) := fun i x q => by
  rw [put_ne fun c => by rw [c, h] at q; exact nomatch q]; exact q

theorem Rd.mono {D D' : Nat → Option Expr} {A A' : Atoms} {n t a b c : Nat} {e : Expr} (hA : A.Ext A') (h : Le D D') (r : Rd D A n t a b c e) : Rd D' A' n t a b c e := by
  cases r with
  | bvar => exact .bvar
  | sort h1 => rw [← hA.lvl _ h1]; exact .sort (Nat.lt_of_lt_of_le h1 hA.nl)
  | const h1 h2 => rw [← hA.lvls _ h2, ← hA.name]; exact .const h1 (Nat.lt_of_lt_of_le h2 hA.nls)
  | app h1 h2 h3 h4 h5 h6 => exact .app (h _ _ h1) (h _ _ h2) (h _ _ h3) h4 h5 h6
  | lam h1 h2 h3 h4 => exact .lam (h _ _ h1) (h _ _ h2) h3 h4
  | pi h1 h2 h3 h4 => exact .pi (h _ _ h1) (h _ _ h2) h3 h4
  | letE h1 h2 h3 h4 h5 h6 => exact .letE (h _ _ h1) (h _ _ h2) (h _ _ h3) h4 h5 h6
  | nat => exact .nat
  | big => exact .big
  | str => exact .str
  | bytes => exact .bytes
  | proj h1 h2 h3 => rw [← hA.name]; exact .proj h1 (h _ _ h2) h3
  | fvar h1 h2 => exact .fvar (h _ _ h1) h2

/-- **Equal rows are equal terms**, the large literals aside (the program makes none).  A variable is its own number. -/
theorem Rd.uniq {D : Nat → Option Expr} {A : Atoms} {n n' t a b c : Nat} {e e' : Expr} (h : Rd D A n t a b c e) (h' : Rd D A n' t a b c e') (ht : t < 9 ∨ t = 12) : e = e' := by
  cases h <;> cases h' <;> first | rfl | omega | (simp_all)

theorem Rd.uniqA {D : Nat → Option Expr} {A : Atoms} {n n' a b c c' : Nat} {e e' : Expr} (h : Rd D A n 4 a b c e) (h' : Rd D A n' 4 a b c' e') : e = e' := by
  cases h; cases h'; simp_all

/-! ## All rows -/

/-- **A row that the core does not read**: a variable of the front end's, or a part of it is not read. -/
def Nrd (D : Nat → Option Expr) (t a b c : Nat) : Prop :=
  t = 13 ∨ (4 ≤ t ∧ t ≤ 7 ∧ (a < N1 ∧ D a = none ∨ b < N1 ∧ D b = none)) ∨ (t = 7 ∧ c < N1 ∧ D c = none) ∨ (t = 12 ∧ b < N1 ∧ D b = none)

theorem Nrd.mono {D D' : Nat → Option Expr} {t a b c : Nat} (h : Nrd D t a b c) (e : ∀ n, n < N1 → D n = none → D' n = none) : Nrd D' t a b c :=
  h.imp id <| Or.imp (fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.imp (fun ⟨x, y⟩ => ⟨x, e _ x y⟩) fun ⟨x, y⟩ => ⟨x, e _ x y⟩⟩) <| Or.imp (fun ⟨h1, x, y⟩ => ⟨h1, x, e _ x y⟩) fun ⟨h1, x, y⟩ => ⟨h1, x, e _ x y⟩

theorem Rd.nnrd {D : Nat → Option Expr} {A : Atoms} {n t a b c : Nat} {e : Expr} (h : Rd D A n t a b c e) : ¬ Nrd D t a b c := by
  unfold Nrd
  cases h <;> simp_all

/-- **The terms in memory.**  `B`: the next permanent number; `sk`, `sn`: the next ones of the other ranges. -/
structure Rows (m : W → W) (D : Nat → Option Expr) (A : Atoms) (B sk sn : Nat) : Prop where
  rng : ∀ n e, D n = some e → (N0 < n ∧ n < B) ∨ (N1 < n ∧ n < sk) ∨ (N3 < n ∧ n < sn)
  /-- a permanent row is a term, or it is not read -/
  all1 : ∀ n, N0 < n → n < B → D n ≠ none ∨ ∃ a b c t fl rg, Rw m n a b c t fl rg ∧ Nrd D t a b c
  all2 : ∀ n, N1 < n → n < sk → D n ≠ none
  all3 : ∀ n, N3 < n → n < sn → D n ≠ none
  hB : N0 < B ∧ B ≤ N1
  hk : N1 < sk ∧ sk ≤ N3
  hn : N3 < sn ∧ sn ≤ NE
  row : ∀ n e, D n = some e → ∃ a b c t fl rg, Rw m n a b c t fl rg ∧ Rd D A n t a b c e ∧ rg = NM.rng e ∧ (n < N1 → (fl % 2 = 0 ↔ e.hasLevelParam = false)) ∧ (N1 ≤ n → fl = 0)
  /-- a term of the last range has a free variable, one of the others has none -/
  fv : ∀ n e, D n = some e → (N3 < n ↔ e.hasFvar = true)

namespace Rows
variable {m m' : W → W} {D D' : Nat → Option Expr} {A A' : Atoms} {B sk sn : Nat}

theorem Rng (h : Rows m D A B sk sn) {n : Nat} {e : Expr} (hn : D n = some e) : Sh.Rng n := by
  have h1 := h.hB; have h2 := h.hk; have h3 := h.hn; unfold Sh.Rng
  rcases h.rng n e hn with q | q | q <;> omega

theorem lt32 (h : Rows m D A B sk sn) {n : Nat} {e : Expr} (hn : D n = some e) : n < 2 ^ 32 := (h.Rng hn).ad.1

theorem ne0 (h : Rows m D A B sk sn) {n : Nat} {e : Expr} (hn : D n = some e) : N0 < n := by
  have h1 := h.hB; have h2 := h.hk; have h3 := h.hn
  rcases h.rng n e hn with q | q | q <;> omega

/-- The rows do not see other memory. -/
theorem frame (h : Rows m D A B sk sn) (hA : A.Ext A') (e : ∀ k, 16 * N0 ≤ k → k < 16 * NE → m' (nw k) = m (nw k)) : Rows m' D A' B sk sn :=
  ⟨h.rng, fun n h1 h2 => (h.all1 n h1 h2).imp id fun ⟨a, b, c, t, fl, rg, w, q⟩ => ⟨a, b, c, t, fl, rg, w.congr (e _ (by omega) (by have := h.hB; omega)) (e _ (by omega) (by have := h.hB; omega)), q⟩, h.all2, h.all3, h.hB, h.hk, h.hn, fun n x hn => by
      obtain ⟨a, b, c, t, fl, rg, h1, h2, h3⟩ := h.row n x hn
      have r := h.Rng hn; unfold Sh.Rng at r
      exact ⟨a, b, c, t, fl, rg, h1.congr (e _ (by omega) (by omega)) (e _ (by omega) (by omega)), h2.mono hA (Le.refl D), h3⟩, h.fv⟩

/-- **The variables of a term**: each is a number with itself as its term, not above the term's own. -/
theorem leaf (h : Rows m D A B sk sn) : ∀ (n : Nat) (e : Expr), D n = some e → ∀ l ∈ e.fvarLeaves, l.1 ≤ n ∧ D l.1 = some (.fvar l.1 l.2) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro e hn l hl
    obtain ⟨a, b, c, t, fl, rg, -, r, -⟩ := h.row n e hn
    have up : ∀ {k x}, k < n → D k = some x → l ∈ x.fvarLeaves → l.1 ≤ n ∧ D l.1 = some (.fvar l.1 l.2) := fun hk hx hl => by
      have := ih _ hk _ hx l hl; exact ⟨by omega, this.2⟩
    cases r with
    | app h1 h2 _ h4 h5 _ =>
      rw [Expr.fvarLeaves, List.mem_append] at hl
      exact hl.elim (up h4 h1) (up h5 h2)
    | lam h1 h2 h3 h4 | pi h1 h2 h3 h4 =>
      rw [Expr.fvarLeaves, List.mem_append] at hl
      exact hl.elim (up h3 h1) (up h4 h2)
    | letE h1 h2 h3 h4 h5 h6 =>
      rw [Expr.fvarLeaves, List.mem_append, List.mem_append] at hl
      exact hl.elim (fun hl => hl.elim (up h4 h1) (up h5 h2)) (up h6 h3)
    | proj _ h1 h2 => rw [Expr.fvarLeaves] at hl; exact up h2 h1 hl
    | fvar h1 h2 =>
      rw [Expr.fvarLeaves, List.mem_cons] at hl
      rcases hl with rfl | hl
      · exact ⟨Nat.le_refl _, hn⟩
      · exact up h2 h1 hl
    | _ => simp [Expr.fvarLeaves] at hl

theorem wscoped (h : Rows m D A B sk sn) : ∀ (n : Nat) (e : Expr), D n = some e → Expr.WScoped (n + 1) e := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro e hn
    obtain ⟨a, b, c, t, fl, rg, -, r, -⟩ := h.row n e hn
    have up : ∀ {k x}, k < n → D k = some x → Expr.WScoped (n + 1) x := fun hk hx => (ih _ hk _ hx).mono (by omega)
    cases r with
    | app h1 h2 _ h4 h5 _ => rw [Expr.WScoped]; exact ⟨up h4 h1, up h5 h2⟩
    | lam h1 h2 h3 h4 | pi h1 h2 h3 h4 => rw [Expr.WScoped]; exact ⟨up h3 h1, up h4 h2⟩
    | letE h1 h2 h3 h4 h5 h6 => rw [Expr.WScoped]; exact ⟨up h4 h1, up h5 h2, up h6 h3⟩
    | proj _ h1 h2 => rw [Expr.WScoped]; exact up h2 h1
    | fvar h1 h2 => rw [Expr.WScoped]; exact ⟨Nat.lt_succ_self _, (ih _ h2 _ h1).mono (by omega)⟩
    | _ => simp [Expr.WScoped]

/-- The type of a variable is scoped below it. -/
theorem var_ws (h : Rows m D A B sk sn) {n i : Nat} {T : Expr} (hn : D n = some (.fvar i T)) : i = n ∧ Expr.WScoped n T := by
  obtain ⟨a, b, c, t, fl, rg, -, r, -⟩ := h.row n _ hn
  cases r with
  | fvar h1 h2 => exact ⟨rfl, (h.wscoped _ _ h1).mono (by omega)⟩
end Rows

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.nw_or
#print axioms ConPanqueque.Lift.Sh.Rows.leaf
#print axioms ConPanqueque.Lift.Sh.Rows.wscoped
