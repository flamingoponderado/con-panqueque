import ConPanqueque.T.Big.MulRow

/-!
# Squaring in closed form

`bigSqr` computes `x * x` as `2 * Lq + Dq`: the lower triangle `Lq = Σ_i x_i * (x % B^i) * B^i` (one row per limb,
the rows of `bigMul` with the multiplicand `x % B^i` at column `i`), doubled, plus the diagonal
`Dq = Σ_i x_i^2 * B^(2i)`.

The result cells are always "digits of `A` below `m`, digits of `W` from `m` on" (`Sp`): during a row `A` is the
row's running sum (`Tg`) and `W` the sum before the row; during the doubling `A = 2W`; during the diagonal
`A = W + Dq`.
-/

namespace ConPanqueque.T.Big.SqrM

open ConPanqueque.T.Big ConPanqueque.V.Enc

/-- The cells: digits of `A` below `m`, digits of `W` from `m` on. -/
def Sp (A W m N : Nat) : List (BitVec 64) :=
  (List.range N).map fun k => BitVec.ofNat 64 (if k < m then dg A k else dg W k)

theorem Sp_length (A W m N : Nat) : (Sp A W m N).length = N := by simp [Sp]

theorem Sp_get (A W m N k : Nat) (hk : k < N) :
    (Sp A W m N)[k]'(by rw [Sp_length]; exact hk) = BitVec.ofNat 64 (if k < m then dg A k else dg W k) := by
  simp [Sp]

theorem Sp_read (A W m N k : Nat) (hk : k < N) (hm : m ≤ k) :
    (Sp A W m N)[k]? = some (BitVec.ofNat 64 (dg W k)) := by
  rw [List.getElem?_eq_getElem (by rw [Sp_length]; exact hk), Sp_get _ _ _ _ _ hk, ite_eq_right (by omega)]

theorem Sp_readLo (A W m N k : Nat) (hk : k < N) (hm : k < m) :
    (Sp A W m N)[k]? = some (BitVec.ofNat 64 (dg A k)) := by
  rw [List.getElem?_eq_getElem (by rw [Sp_length]; exact hk), Sp_get _ _ _ _ _ hk, ite_eq_left hm]

/-- Writing digit `m` of an `A'` that agrees with `A` below `m`. -/
theorem Sp_set (A A' W m N : Nat) (hlo : ∀ k, k < m → dg A' k = dg A k) :
    (Sp A W m N).set m (BitVec.ofNat 64 (dg A' m)) = Sp A' W (m + 1) N := by
  apply List.ext_getElem
  · simp [Sp_length]
  · intro k h1 h2
    have hk : k < N := by simpa [Sp_length] using h2
    rw [List.getElem_set, Sp_get _ _ _ _ _ hk]
    split
    · rename_i e; subst e; rw [Sp_get _ _ _ _ _ hk, ite_eq_left (by omega)]
    · rename_i e
      rw [Sp_get _ _ _ _ _ hk]
      by_cases hl : k < m
      · rw [ite_eq_left hl, ite_eq_left (by omega), hlo k hl]
      · rw [ite_eq_right hl, ite_eq_right (by omega)]

theorem Sp_congr (A A' W W' m N : Nat) (hA : ∀ k, k < m → k < N → dg A k = dg A' k)
    (hW : ∀ k, m ≤ k → k < N → dg W k = dg W' k) : Sp A W m N = Sp A' W' m N := by
  apply List.ext_getElem
  · simp [Sp_length]
  · intro k h1 h2
    have hk : k < N := by simpa [Sp_length] using h1
    rw [Sp_get _ _ _ _ _ hk, Sp_get _ _ _ _ _ hk]
    by_cases hl : k < m
    · rw [ite_eq_left hl, ite_eq_left hl, hA k hl hk]
    · rw [ite_eq_right hl, ite_eq_right hl, hW k (by omega) hk]

/-- All cells from one number. -/
theorem Sp_self (V m m' N : Nat) : Sp V V m N = Sp V V m' N := by
  apply List.ext_getElem
  · simp [Sp_length]
  · intro k h1 h2
    have hk : k < N := by simpa [Sp_length] using h1
    rw [Sp_get _ _ _ _ _ hk, Sp_get _ _ _ _ _ hk]
    split <;> split <;> rfl

theorem Sp_zero (N : Nat) : Sp 0 0 0 N = List.replicate N 0 := by
  apply List.ext_getElem
  · simp [Sp_length]
  · intro k h1 h2
    have hk : k < N := by simpa [Sp_length] using h1
    rw [Sp_get _ _ _ _ _ hk]
    simp [dg]

theorem dg_mod (x i j : Nat) (hj : j < i) : dg (x % B ^ i) j = dg x j := by
  have e : x = x % B ^ i + x / B ^ i * B ^ i := by rw [Nat.mul_comm]; exact (Nat.mod_add_div x _).symm
  conv => rhs; rw [e]
  exact (digit_low _ _ _ _ hj).symm

theorem dg_lt (n k : Nat) : dg n k < B := Nat.mod_lt _ Bpos

/-! ## One row: `P + u * y * B^o`, the carry `crg` -/

def Tg (P u y o j : Nat) : Nat := P + u * (y % B ^ j) * B ^ o
def crg (P u y o j : Nat) : Nat := Tg P u y o j / B ^ (o + j) - P / B ^ (o + j)

theorem Tg_zero (P u y o : Nat) : Tg P u y o 0 = P := by simp [Tg, Nat.mod_one]

theorem Tg_succ (P u y o j : Nat) :
    Tg P u y o (j + 1) = Tg P u y o j + u * (y / B ^ j % B) * B ^ (o + j) := by
  unfold Tg
  rw [@Nat.mod_pow_succ y B j, Nat.pow_add]
  ring

theorem P_le_Tg (P u y o j : Nat) : P ≤ Tg P u y o j := by unfold Tg; omega

theorem crg_zero (P u y o : Nat) : crg P u y o 0 = 0 := by simp [crg, Tg_zero]

theorem digit_stepG (P u y o j : Nat) :
    dg (Tg P u y o (j + 1)) (o + j) = (u * (y / B ^ j % B) + dg P (o + j) + crg P u y o j) % B ∧
    crg P u y o (j + 1) = (u * (y / B ^ j % B) + dg P (o + j) + crg P u y o j) / B := by
  have hU : (Tg P u y o (j + 1)) / B ^ (o + j) = Tg P u y o j / B ^ (o + j) + u * (y / B ^ j % B) := by
    rw [Tg_succ, Nat.add_mul_div_right _ _ (pow_pos' _)]
  have hge : P / B ^ (o + j) ≤ Tg P u y o j / B ^ (o + j) := Nat.div_le_div_right (P_le_Tg P u y o j)
  have hQ := div_step P (o + j)
  have hQ2 := div_step (Tg P u y o (j + 1)) (o + j)
  unfold dg crg
  rw [show o + (j + 1) = o + j + 1 by omega]
  rw [hU] at hQ2 ⊢
  generalize Tg P u y o j / B ^ (o + j) = U at *
  generalize u * (y / B ^ j % B) = m at *
  generalize P / B ^ (o + j) = Q at *
  generalize P / B ^ (o + j + 1) = Q' at *
  generalize Tg P u y o (j + 1) / B ^ (o + j + 1) = V at *
  have hB : B = 18446744073709551616 := rfl
  rw [hB] at hQ hQ2 ⊢
  constructor <;> omega

theorem crg_lt (P u y o j : Nat) (hu : u < B) : crg P u y o j < B := by
  induction j with
  | zero => rw [crg_zero]; exact Bpos
  | succ j ih =>
    rw [(digit_stepG P u y o j).2]
    have h2 := Nat.mod_lt (y / B ^ j) Bpos
    have h3 := Nat.mod_lt (P / B ^ (o + j)) Bpos
    have h4 : u * (y / B ^ j % B) ≤ 340282366920938463426481119284349108225 := by
      have := Nat.mul_le_mul (show u ≤ B - 1 by omega) (show y / B ^ j % B ≤ B - 1 by omega)
      have e : (B - 1) * (B - 1) = 340282366920938463426481119284349108225 := by decide
      omega
    unfold dg
    obtain ⟨m, hm⟩ : ∃ m, m = u * (y / B ^ j % B) := ⟨_, rfl⟩
    obtain ⟨d, hd⟩ : ∃ d, d = P / B ^ (o + j) % B := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, c = crg P u y o j := ⟨_, rfl⟩
    rw [← hm, ← hd, ← hc]
    rw [← hm] at h4; rw [← hd] at h3; rw [← hc] at ih
    have hB : B = 18446744073709551616 := rfl
    rw [hB] at h3 ih ⊢
    omega

theorem Tg_full (P u y o ly : Nat) (hy : y < B ^ ly) : Tg P u y o ly = P + u * y * B ^ o := by
  unfold Tg; rw [Nat.mod_eq_of_lt hy]

theorem row_lt (P u y o ly : Nat) (hP : P < B ^ (o + ly)) (hy : y < B ^ ly) (hu : u < B) :
    P + u * y * B ^ o < B ^ (o + ly + 1) := by
  have h1 : u * y * B ^ o ≤ u * B ^ ly * B ^ o :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_of_lt hy))
  have e : u * B ^ ly * B ^ o = u * B ^ (o + ly) := by rw [Nat.pow_add]; ring
  have h3 : u * B ^ (o + ly) ≤ (B - 1) * B ^ (o + ly) := Nat.mul_le_mul_right _ (by omega)
  have e2 : (B - 1) * B ^ (o + ly) + B ^ (o + ly) = B * B ^ (o + ly) := by
    have : (B - 1) * B ^ (o + ly) + B ^ (o + ly) = (B - 1 + 1) * B ^ (o + ly) := by rw [Nat.add_mul, Nat.one_mul]
    rw [this, Nat.sub_add_cancel (Nat.succ_le_of_lt Bpos)]
  have e3 : B ^ (o + ly + 1) = B * B ^ (o + ly) := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [e3]
  generalize u * y * B ^ o = Y at *
  generalize u * B ^ ly * B ^ o = Z at *
  generalize u * B ^ (o + ly) = Z2 at *
  generalize (B - 1) * B ^ (o + ly) = Z3 at *
  generalize B * B ^ (o + ly) = Z4 at *
  omega

/-- The row's carry is the top digit of the finished row. -/
theorem crg_row (P u y o ly : Nat) (hP : P < B ^ (o + ly)) (hy : y < B ^ ly) (hu : u < B) :
    crg P u y o ly = dg (P + u * y * B ^ o) (o + ly) := by
  have hT := row_lt P u y o ly hP hy hu
  unfold crg dg
  rw [Tg_full P u y o ly hy, Nat.div_eq_of_lt hP, Nat.sub_zero, Nat.mod_eq_of_lt]
  have e : B ^ (o + ly) * B = B ^ (o + ly + 1) := (Nat.pow_succ _ _).symm
  exact Nat.div_lt_of_lt_mul (by rw [e]; exact hT)

/-- The cells during a row at column `j`. -/
abbrev Rg (P u y o N j : Nat) : List (BitVec 64) := Sp (Tg P u y o j) P (o + j) N

theorem Rg_start (P u y o N : Nat) : Rg P u y o N 0 = Sp P P 0 N := by
  rw [Rg, Tg_zero]; exact Sp_self _ _ _ _

theorem Rg_step (P u y o N j : Nat) :
    (Rg P u y o N j).set (o + j) (BitVec.ofNat 64 (dg (Tg P u y o (j + 1)) (o + j))) = Rg P u y o N (j + 1) := by
  unfold Rg
  rw [Sp_set _ _ _ _ _ (fun k hk => by rw [Tg_succ]; exact digit_low _ _ _ _ hk)]
  rfl

theorem Rg_read (P u y o N j : Nat) (h : o + j < N) :
    (Rg P u y o N j)[o + j]? = some (BitVec.ofNat 64 (dg P (o + j))) := Sp_read _ _ _ _ _ h (Nat.le_refl _)

theorem Rg_row (P u y o N ly : Nat) (hP : P < B ^ (o + ly)) (hy : y < B ^ ly) (hu : u < B) :
    (Rg P u y o N ly).set (o + ly) (BitVec.ofNat 64 (crg P u y o ly)) =
      Sp (P + u * y * B ^ o) (P + u * y * B ^ o) 0 N := by
  unfold Rg
  rw [crg_row P u y o ly hP hy hu, Tg_full P u y o ly hy, Sp_set _ _ _ _ _ (fun k _ => rfl),
    Sp_self (P + u * y * B ^ o) 0 (o + ly + 1)]
  refine Sp_congr _ _ _ _ _ _ (fun _ _ _ => rfl) (fun k hk _ => ?_)
  have hT := row_lt P u y o ly hP hy hu
  rw [dg_big _ _ (Nat.lt_of_lt_of_le hP (Nat.pow_le_pow_right Bpos (by omega))),
    dg_big _ _ (Nat.lt_of_lt_of_le hT (Nat.pow_le_pow_right Bpos (by omega)))]

/-! ## The lower triangle and the diagonal -/

def Lq (x : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => Lq x i + dg x i * (x % B ^ i) * B ^ i

def Dq (x : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => Dq x i + dg x i * dg x i * B ^ (i + i)

theorem mod_succ' (x i : Nat) : x % B ^ (i + 1) = x % B ^ i + dg x i * B ^ i := by
  rw [Nat.mod_pow_succ]; unfold dg; ring

theorem sq_split (x i : Nat) : (x % B ^ i) * (x % B ^ i) = 2 * Lq x i + Dq x i := by
  induction i with
  | zero => simp [Lq, Dq, Nat.mod_one]
  | succ i ih =>
    rw [mod_succ', Lq, Dq, Nat.pow_add]
    have e : (x % B ^ i + dg x i * B ^ i) * (x % B ^ i + dg x i * B ^ i) =
        x % B ^ i * (x % B ^ i) + 2 * (dg x i * (x % B ^ i) * B ^ i) + dg x i * dg x i * (B ^ i * B ^ i) := by ring
    rw [e, ih]; ring

theorem sq_lt (x i : Nat) : (x % B ^ i) * (x % B ^ i) < B ^ (i + i) :=
  prod_lt _ _ _ _ (Nat.mod_lt _ (pow_pos' i)) (Nat.mod_lt _ (pow_pos' i))

theorem Lq_lt (x i : Nat) : Lq x i < B ^ (i + i) := by
  have h1 := sq_split x i; have h2 := sq_lt x i
  have := pow_pos' (i + i)
  omega

theorem Dq_lt (x i : Nat) : Dq x i < B ^ (i + i) := by
  have h1 := sq_split x i; have h2 := sq_lt x i
  omega

/-- Row `i` of the triangle. -/
theorem Lq_succ (x i : Nat) : Lq x (i + 1) = Lq x i + dg x i * (x % B ^ i) * B ^ i := rfl

theorem Lq_zero_row (x i : Nat) (h0 : dg x i = 0) : Lq x (i + 1) = Lq x i := by
  rw [Lq_succ, h0]; simp

theorem sq_full (x : Nat) : x * x = 2 * Lq x (limbs x).length + Dq x (limbs x).length := by
  have := sq_split x (limbs x).length
  rwa [Nat.mod_eq_of_lt ((limbs_length_lt_iff x _).mp (Nat.le_refl _))] at this

/-! ## The doubling: bit `Db V k` carried into cell `k` -/

def Db (V k : Nat) : Nat := 2 * (V % B ^ k) / B ^ k

theorem Db_zero (V : Nat) : Db V 0 = 0 := by simp [Db, Nat.mod_one]

theorem Db_lt (V k : Nat) : Db V k < 2 := by
  unfold Db
  have h := Nat.mod_lt V (pow_pos' k)
  exact Nat.div_lt_of_lt_mul (by omega)

theorem dbl_step (V k : Nat) :
    dg (2 * V) k = (2 * dg V k + Db V k) % B ∧ Db V (k + 1) = (2 * dg V k + Db V k) / B := by
  have hpk := pow_pos' k
  have hr := Nat.mod_lt V hpk
  have hdiv : 2 * V / B ^ k = 2 * (V / B ^ k) + Db V k := by
    unfold Db
    have e : 2 * V = 2 * (V % B ^ k) + 2 * (V / B ^ k) * B ^ k := by
      have := Nat.mod_add_div V (B ^ k); rw [Nat.mul_comm (B ^ k)] at this; rw [Nat.mul_assoc]; omega
    rw [e, Nat.add_mul_div_right _ _ hpk]; omega
  have hq := div_step V k
  constructor
  · unfold dg; rw [hdiv]
    generalize V / B ^ k = q at *
    generalize V / B ^ (k + 1) = q' at *
    have hdb := Db_lt V k
    have hB : B = 18446744073709551616 := rfl
    rw [hB] at hq ⊢
    omega
  · unfold Db
    rw [mod_succ', Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    have e : 2 * (V % B ^ k + dg V k * B ^ k) = 2 * (V % B ^ k) + 2 * dg V k * B ^ k := by ring
    rw [e, Nat.add_mul_div_right _ _ hpk, Nat.add_comm]

/-- The doubled cells, from the bit-carry form. -/
theorem dbl_word (d b : Nat) (_hd : d < B) (hb : b < 2) :
    (2 * d + b) / B = d / 2 ^ 63 := by
  have hB : B = 18446744073709551616 := rfl
  rw [hB]
  omega

/-! ## The diagonal: carry `Cq` into cell `2i` -/

def Cq (W x i : Nat) : Nat := (W % B ^ (i + i) + Dq x i) / B ^ (i + i)

theorem Cq_lt (W x i : Nat) : Cq W x i < 2 := by
  unfold Cq
  have h1 := Nat.mod_lt W (pow_pos' (i + i))
  have h2 := Dq_lt x i
  exact Nat.div_lt_of_lt_mul (by omega)

theorem dg_low_mod (W D m k : Nat) (hk : k < m) : dg (W + D) k = dg (W % B ^ m + D) k := by
  have e : W + D = (W % B ^ m + D) + W / B ^ m * B ^ m := by
    have := Nat.mod_add_div W (B ^ m); rw [Nat.mul_comm (B ^ m)] at this; omega
  rw [e]; exact digit_low _ _ _ _ hk

theorem diag_step (W x i d t : Nat) (hd : d = dg x i) (ht : t = d * d + dg W (i + i) + Cq W x i) :
    dg (W + Dq x (i + 1)) (i + i) = t % B ∧
    dg (W + Dq x (i + 1)) (i + i + 1) = (dg W (i + i + 1) + t / B) % B ∧
    Cq W x (i + 1) = (dg W (i + i + 1) + t / B) / B := by
  have hp := pow_pos' (i + i)
  -- `A' = W % B^(2i+2) + Dq (i+1) = a + (t + B * r1) * B^(2i)`
  have hW2 : W % B ^ (i + 1 + (i + 1)) = W % B ^ (i + i) + (dg W (i + i) + B * dg W (i + i + 1)) * B ^ (i + i) := by
    rw [show i + 1 + (i + 1) = i + i + 1 + 1 by omega, mod_succ', mod_succ', Nat.pow_succ]; ring
  have hD : Dq x (i + 1) = Dq x i + d * d * B ^ (i + i) := by rw [hd]; rfl
  have hA : W % B ^ (i + i) + Dq x i = Cq W x i * B ^ (i + i) + (W % B ^ (i + i) + Dq x i) % B ^ (i + i) := by
    unfold Cq; have := Nat.mod_add_div (W % B ^ (i + i) + Dq x i) (B ^ (i + i))
    rw [Nat.mul_comm] at this; omega
  generalize ha : (W % B ^ (i + i) + Dq x i) % B ^ (i + i) = a at hA
  have hal : a < B ^ (i + i) := by rw [← ha]; exact Nat.mod_lt _ hp
  have hA' : W % B ^ (i + 1 + (i + 1)) + Dq x (i + 1) = a + (t + B * dg W (i + i + 1)) * B ^ (i + i) := by
    rw [hW2, hD]
    have : W % B ^ (i + i) + (dg W (i + i) + B * dg W (i + i + 1)) * B ^ (i + i) + (Dq x i + d * d * B ^ (i + i)) =
        (W % B ^ (i + i) + Dq x i) + (dg W (i + i) + B * dg W (i + i + 1) + d * d) * B ^ (i + i) := by ring
    rw [this, hA, ht]
    ring
  have hq : (W % B ^ (i + 1 + (i + 1)) + Dq x (i + 1)) / B ^ (i + i) = t + B * dg W (i + i + 1) := by
    rw [hA', Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hal, Nat.zero_add]
  have hr1 := dg_lt W (i + i + 1)
  refine ⟨?_, ?_, ?_⟩
  · rw [dg_low_mod W _ (i + 1 + (i + 1)) _ (by omega)]
    unfold dg; rw [hq]; exact Nat.add_mul_mod_self_left _ _ _
  · rw [dg_low_mod W _ (i + 1 + (i + 1)) _ (by omega)]
    generalize dg W (i + i + 1) = r at hr1 hq ⊢
    unfold dg
    generalize W % B ^ (i + 1 + (i + 1)) + Dq x (i + 1) = AA at hq ⊢
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hq]
    have hB : B = 18446744073709551616 := rfl
    rw [hB] at hr1 ⊢
    omega
  · unfold Cq
    generalize W % B ^ (i + 1 + (i + 1)) + Dq x (i + 1) = AA at hq ⊢
    rw [show i + 1 + (i + 1) = i + i + 1 + 1 by omega, Nat.pow_succ, Nat.pow_succ, ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul, hq]
    clear hq hA' hW2 hA ha hal hD ht
    generalize dg W (i + i + 1) = r at *
    have hB : B = 18446744073709551616 := rfl
    rw [hB] at hr1 ⊢
    omega

theorem diag_low (W x i k : Nat) (hk : k < i + i) : dg (W + Dq x (i + 1)) k = dg (W + Dq x i) k := by
  have e : W + Dq x (i + 1) = (W + Dq x i) + dg x i * dg x i * B ^ (i + i) := by
    show W + (Dq x i + dg x i * dg x i * B ^ (i + i)) = _; ring
  rw [e]; exact digit_low _ _ _ _ hk

end ConPanqueque.T.Big.SqrM
