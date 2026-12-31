import ConPanqueque.Scan.Esc

/-! # Walking a string body with escapes, in Pancake

`dLoop` walks a string body token by token (`Scan/Esc.lean`): each iteration reads the six bytes at
the position, computes the token's length `uk`, its decoded length `dl` and its decoded bytes `dw`
(`tokL`; a high surrogate escape reads the next six bytes too, `pairP`), and advances; it also counts the decoded bytes in `oc` and keeps in `rb` the decoded byte
number `kk` once it has passed.  The string scanner (`Scan/Str.lean`) runs it to find the closing
quote, the decoder to read one decoded byte or the decoded length.

Expressions are evaluated to numbers below `2^64` (`EVN`), so their values are computed in `Nat`. -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V

namespace ConPanqueque.Scan

def sU4 := ofString "u4"
def sU5 := ofString "u5"
def sDl := ofString "dl"
def sDw := ofString "dw"
def sXv := ofString "xv"
def sOc := ofString "oc"
def sRb := ofString "rb"
def sKk := ofString "kk"

/-! ## Expressions as numbers -/

section
variable {σ : Type} (s : PanSemStateFiniteExact 64 σ)

theorem bvAdd (a k : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 k = BitVec.ofNat 64 (a + k) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]

theorem bvSub (a k : Nat) (ha : a < 2 ^ 64) (h : k ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 k = BitVec.ofNat 64 (a - k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a - k < 2 ^ 64)]
  omega

/-- `e` evaluates to the word of `n < 2^64`. -/
def EVN (e : ExpHOL 64) (n : Nat) : Prop :=
  @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) e =
    some (.val (.word (BitVec.ofNat 64 n))) ∧ n < 2 ^ 64

theorem evn_var (x : MlS) (n : Nat) (hn : n < 2 ^ 64) (h : s.locals.lookup x = some (.val (.word (BitVec.ofNat 64 n)))) :
    EVN s (vv x) n := ⟨eval_vv s x _ h, hn⟩

theorem evn_const (n : Nat) (hn : n < 2 ^ 64) : EVN s (.const (BitVec.ofNat 64 n)) n := ⟨by simp [evalHOLExact], hn⟩

theorem evn_add {e1 e2 : ExpHOL 64} {n1 n2 : Nat} (h1 : EVN s e1 n1) (h2 : EVN s e2 n2) (h : n1 + n2 < 2 ^ 64) :
    EVN s (.op .add [e1, e2]) (n1 + n2) := by
  refine ⟨?_, h⟩
  rw [ev_add s h1.1 h2.1, bvAdd]

theorem evn_sub {e1 e2 : ExpHOL 64} {n1 n2 : Nat} (h1 : EVN s e1 n1) (h2 : EVN s e2 n2) (h : n2 ≤ n1) :
    EVN s (.op .sub [e1, e2]) (n1 - n2) := by
  refine ⟨?_, by have := h1.2; omega⟩
  rw [eval_sub2 s _ _ _ _ h1.1 h2.1, bvSub _ _ h1.2 h]

theorem evn_shl {e : ExpHOL 64} {n : Nat} (k : Nat) (hk : k < 64) (h1 : EVN s e n) (h : 2 ^ k * n < 2 ^ 64) :
    EVN s (.shift .lsl e (.const (BitVec.ofNat 64 k))) (2 ^ k * n) := by
  refine ⟨?_, h⟩
  rw [eval_shl s _ _ _ h1.1 (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hk),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), shl_ofNat n k h]

theorem evn_shlV {e f : ExpHOL 64} {n k : Nat} (hk : k < 64) (h1 : EVN s e n) (hf : EVN s f k) (h : 2 ^ k * n < 2 ^ 64) :
    EVN s (.shift .lsl e f) (2 ^ k * n) := by
  refine ⟨?_, h⟩
  rw [eval_shlV s _ _ _ _ h1.1 hf.1 (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hk),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), shl_ofNat n k h]

theorem shr_ofNat (c k : Nat) (hc : c < 2 ^ 64) : BitVec.ofNat 64 c >>> k = BitVec.ofNat 64 (c / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hc)]

theorem evn_shr {e : ExpHOL 64} {n : Nat} (k : Nat) (hk : k < 64) (h1 : EVN s e n) :
    EVN s (.shift .lsr e (.const (BitVec.ofNat 64 k))) (n / 2 ^ k) := by
  refine ⟨?_, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h1.2⟩
  rw [eval_shr s _ _ _ h1.1 (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hk),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), shr_ofNat n k h1.2]

theorem evn_shrV {e f : ExpHOL 64} {n k : Nat} (hk : k < 64) (h1 : EVN s e n) (hf : EVN s f k) :
    EVN s (.shift .lsr e f) (n / 2 ^ k) := by
  refine ⟨?_, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h1.2⟩
  rw [eval_shrV s _ _ _ _ h1.1 hf.1 (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hk),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), shr_ofNat n k h1.2]

theorem and_ofNat (c m : Nat) (hc : c < 2 ^ 64) (hm : m ≤ 64) :
    BitVec.ofNat 64 c &&& BitVec.ofNat 64 (2 ^ m - 1) = BitVec.ofNat 64 (c % 2 ^ m) := by
  apply BitVec.eq_of_toNat_eq
  have h2 : 2 ^ m ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hm
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (by omega : 2 ^ m - 1 < 2 ^ 64), Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos m)) h2)]

theorem evn_and {e : ExpHOL 64} {n : Nat} (m : Nat) (hm : m ≤ 64) (h1 : EVN s e n) :
    EVN s (.op .and [e, .const (BitVec.ofNat 64 (2 ^ m - 1))]) (n % 2 ^ m) := by
  refine ⟨?_, Nat.lt_of_le_of_lt (Nat.mod_le _ _) h1.2⟩
  have hc : @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a))
      (.const (BitVec.ofNat 64 (2 ^ m - 1))) = some (.val (.word (BitVec.ofNat 64 (2 ^ m - 1)))) := by
    simp [evalHOLExact]
  rw [← and_ofNat n m h1.2 hm, evalHOLExact]
  simp [evalListHOLExact, h1.1, hc, wordOpHOL, wordOp, valueIsWord, valueWord]
  show BitVec.ofNat 64 n &&& (BitVec.ofNat 64 (2 ^ m - 1) &&& 18446744073709551615#64) = _
  rw [show (18446744073709551615#64) = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]

theorem evn_bw {e : ExpHOL 64} {p : Prop} [Decidable p] (h : @evalHOLExact 64 σ _ s.toExact
    (fun a => Classical.propDecidable (s.memaddrs a)) e = some (.val (.word (bw p)))) :
    EVN s e (if p then 1 else 0) := by
  refine ⟨?_, by split <;> decide⟩
  rw [h]; by_cases hp : p <;> simp [bw, hp]

theorem evn_word {e : ExpHOL 64} {n : Nat} (h : EVN s e n) :
    @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) e =
      some (.val (.word (BitVec.ofNat 64 n))) := h.1

/-- `x = k`, for a local. -/
def cEq (x : MlS) (k : Nat) : ExpHOL 64 := .cmp .equal (vv x) (.const (BitVec.ofNat 64 k))

theorem ev_eq (x : MlS) (v k : Nat) (hv : v < 2 ^ 64) (hk : k < 2 ^ 64)
    (h : s.locals.lookup x = some (.val (.word (BitVec.ofNat 64 v)))) :
    @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) (cEq x k) =
      some (.val (.word (bw (v = k)))) := by
  unfold cEq
  rw [ConsLoop.eval_cmp_of s _ _ _ (BitVec.ofNat 64 v) (BitVec.ofNat 64 k) (eval_vv s x _ h) (by simp [evalHOLExact])]
  have := ofNat_inj v k hv hk
  by_cases hh : v = k <;> simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, bw, hh, this]

theorem ev_geE (l r : ExpHOL 64) (x y : Nat) (hl : EVN s l x) (hr : EVN s r y) :
    @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) (.cmp .notLower l r) =
      some (.val (.word (bw (y ≤ x)))) := by
  rw [ConsLoop.eval_cmp_of s _ _ _ (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) hl.1 hr.1]
  have hiff := ofNat_lt_iff x y hl.2 hr.2
  by_cases hh : x < y
  · have h2 : ¬ y ≤ x := by omega
    simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, bw, hiff, hh, h2]
  · have h2 : y ≤ x := by omega
    simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, bw, hiff, hh, h2]

theorem ev_ltE (l r : ExpHOL 64) (x y : Nat) (hl : EVN s l x) (hr : EVN s r y) :
    @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) (.cmp .lower l r) =
      some (.val (.word (bw (x < y)))) := eval_lower s l r x y hl.2 hr.2 hl.1 hr.1

theorem ev_eqE (l r : ExpHOL 64) (x y : Nat) (hl : EVN s l x) (hr : EVN s r y) :
    @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) (.cmp .equal l r) =
      some (.val (.word (bw (x = y)))) := by
  rw [ConsLoop.eval_cmp_of s _ _ _ (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) hl.1 hr.1]
  have := ofNat_inj x y hl.2 hr.2
  by_cases hh : x = y <;> simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, bw, hh, this]

end

/-! ## The token's expressions -/

def kc (n : Nat) : ExpHOL 64 := .const (BitVec.ofNat 64 n)
def mask (m : Nat) : ExpHOL 64 := .const (BitVec.ofNat 64 (2 ^ m - 1))
def shlC (e : ExpHOL 64) (k : Nat) : ExpHOL 64 := .shift .lsl e (kc k)
def shrC (e : ExpHOL 64) (k : Nat) : ExpHOL 64 := .shift .lsr e (kc k)
def addE (a b : ExpHOL 64) : ExpHOL 64 := .op .add [a, b]
def andM (e : ExpHOL 64) (m : Nat) : ExpHOL 64 := .op .and [e, mask m]

/-- `v` if `u1 = d`, else `0`. -/
def simpTerm (d v : Nat) : ExpHOL 64 := .op .and [.op .sub [kc 0, cEq sU1 d], kc v]

/-- The simple escape's value from `u1` (`simpN`). -/
def simpE : ExpHOL 64 :=
  addE (simpTerm 34 34) (addE (simpTerm 92 92) (addE (simpTerm 47 47) (addE (simpTerm 98 8)
    (addE (simpTerm 102 12) (addE (simpTerm 110 10) (addE (simpTerm 114 13) (simpTerm 116 9)))))))

/-- `x` holds a hexadecimal digit. -/
def hexOk (x : MlS) : ExpHOL 64 :=
  eOr (eAnd (cGe x 48) (cLt x 58)) (eOr (eAnd (cGe x 97) (cLt x 103)) (eAnd (cGe x 65) (cLt x 71)))

/-- The value of the hexadecimal digit in `x`. -/
def hexD (x : MlS) : ExpHOL 64 := addE (andM (vv x) 4) (addE (shlC (cGe x 65) 3) (cGe x 65))

/-- `\uXXXX` with the digits in `u2 … u5`. -/
def uniOkE : ExpHOL 64 := eAnd (cEq sU1 117) (eAnd (hexOk sU2) (eAnd (hexOk sU3) (eAnd (hexOk sU4) (hexOk sU5))))

def hexvE : ExpHOL 64 := addE (shlC (hexD sU2) 12) (addE (shlC (hexD sU3) 8) (addE (shlC (hexD sU4) 4) (hexD sU5)))

def nonsurE : ExpHOL 64 := eOr (cLt sXv 55296) (cGe sXv 57344)

def enc2E : ExpHOL 64 := addE (addE (kc 192) (shrC (vv sXv) 6)) (shlC (addE (kc 128) (andM (vv sXv) 6)) 8)

def enc3E : ExpHOL 64 :=
  addE (addE (kc 224) (shrC (vv sXv) 12))
    (addE (shlC (addE (kc 128) (andM (shrC (vv sXv) 6) 6)) 8) (shlC (addE (kc 128) (andM (vv sXv) 6)) 16))

/-- The four bytes at the position, little-endian. -/
def dwE : ExpHOL 64 := addE (vv sC) (addE (shlC (vv sU1) 8) (addE (shlC (vv sU2) 16) (shlC (vv sU3) 24)))

/-- `oc ≤ kk < oc + dl`. -/
def inRangeE : ExpHOL 64 := eAnd (.cmp .notLower (vv sKk) (vv sOc)) (.cmp .lower (vv sKk) (addE (vv sOc) (vv sDl)))

/-- The decoded byte number `kk - oc` of the token. -/
def rbE : ExpHOL 64 := andM (.shift .lsr (vv sDw) (.shift .lsl (.op .sub [vv sKk, vv sOc]) (kc 3))) 8

section
variable {σ : Type} (s : PanSemStateFiniteExact 64 σ)

theorem bw_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : bw p = bw q := by
  by_cases hp : p
  · simp [bw, hp, h.mp hp]
  · simp [bw, hp, (not_congr h).mp hp]

theorem allOnes_and' (v : Nat) : (0 - 1 : BitVec 64) &&& BitVec.ofNat 64 v = BitVec.ofNat 64 v := by
  rw [show (0 - 1 : BitVec 64) = BitVec.allOnes 64 by decide, BitVec.allOnes_and]

theorem simpN_lt (d : Nat) : simpN d < 2 ^ 64 := by
  by_cases h : simpN d = 0
  · omega
  · have := (simpN_ne h).2; omega

theorem evn_simpTerm (u1 d v : Nat) (h1 : u1 < 256) (hd : d < 256) (hv : v < 256)
    (l1 : s.locals.lookup sU1 = some (.val (.word (BitVec.ofNat 64 u1)))) :
    EVN s (simpTerm d v) (if u1 = d then v else 0) := by
  have he := ev_eq s sU1 u1 d (by omega) (by omega) l1
  have h0 : @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) (kc 0) =
      some (.val (.word (BitVec.ofNat 64 0))) := by simp [kc, evalHOLExact]
  have hs := eval_sub2 s _ _ _ _ h0 he
  have hc : @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) (kc v) =
      some (.val (.word (BitVec.ofNat 64 v))) := by simp [kc, evalHOLExact]
  refine ⟨?_, by split <;> omega⟩
  unfold simpTerm
  rw [evalHOLExact]
  simp [evalListHOLExact, hs, hc, wordOpHOL, wordOp, valueIsWord, valueWord]
  show (BitVec.ofNat 64 0 - bw (u1 = d)) &&& (BitVec.ofNat 64 v &&& 18446744073709551615#64) = _
  rw [show (18446744073709551615#64) = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
  by_cases e : u1 = d
  · simp only [bw, e, ↓reduceIte]; exact allOnes_and' v
  · simp [bw, e]

theorem simpN_sum (u1 : Nat) :
    (if u1 = 34 then 34 else 0) + ((if u1 = 92 then 92 else 0) + ((if u1 = 47 then 47 else 0) +
      ((if u1 = 98 then 8 else 0) + ((if u1 = 102 then 12 else 0) + ((if u1 = 110 then 10 else 0) +
        ((if u1 = 114 then 13 else 0) + (if u1 = 116 then 9 else 0))))))) = simpN u1 := by
  unfold simpN
  by_cases h1 : u1 = 34 <;> by_cases h2 : u1 = 92 <;> by_cases h3 : u1 = 47 <;> by_cases h4 : u1 = 98 <;>
    by_cases h5 : u1 = 102 <;> by_cases h6 : u1 = 110 <;> by_cases h7 : u1 = 114 <;> by_cases h8 : u1 = 116 <;>
    simp_all

theorem evn_simpE (u1 : Nat) (h1 : u1 < 256) (l1 : s.locals.lookup sU1 = some (.val (.word (BitVec.ofNat 64 u1)))) :
    EVN s simpE (simpN u1) := by
  have T := fun d v (hd : d < 256) (hv : v < 256) => evn_simpTerm s u1 d v h1 hd hv l1
  rw [← simpN_sum]
  unfold simpE addE
  refine evn_add s (T 34 34 (by decide) (by decide)) (evn_add s (T 92 92 (by decide) (by decide))
    (evn_add s (T 47 47 (by decide) (by decide)) (evn_add s (T 98 8 (by decide) (by decide))
    (evn_add s (T 102 12 (by decide) (by decide)) (evn_add s (T 110 10 (by decide) (by decide))
    (evn_add s (T 114 13 (by decide) (by decide)) (T 116 9 (by decide) (by decide)) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  all_goals (repeat' split) <;> omega

set_option maxRecDepth 10000 in
theorem hexD_nat' : ∀ v, v < 256 → hexN v < 16 →
    v % 2 ^ 4 + (2 ^ 3 * (if 65 ≤ v then 1 else 0) + (if 65 ≤ v then 1 else 0)) = hexN v := by
  decide

theorem hexD_nat (v : Nat) (hv : v < 256) (hx : hexN v < 16) :
    v % 2 ^ 4 + (2 ^ 3 * (if 65 ≤ v then 1 else 0) + (if 65 ≤ v then 1 else 0)) = hexN v := hexD_nat' v hv hx

set_option maxRecDepth 10000 in
theorem hexOk_iff' : ∀ v, v < 256 →
    (((48 ≤ v ∧ v < 58) ∨ ((97 ≤ v ∧ v < 103) ∨ (65 ≤ v ∧ v < 71))) ↔ hexN v < 16) := by
  decide

theorem ev_hexOk (x : MlS) (v : Nat) (hv : v < 256) (l : s.locals.lookup x = some (.val (.word (BitVec.ofNat 64 v)))) :
    @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) (hexOk x) =
      some (.val (.word (bw (hexN v < 16)))) := by
  have g := fun k (hk : k < 256) => ev_ge s x v k (by omega) (by omega) l
  have t := fun k (hk : k < 256) => ev_lt s x v k (by omega) (by omega) l
  unfold hexOk
  rw [ev_or s (ev_and s (g 48 (by decide)) (t 58 (by decide))) (ev_or s (ev_and s (g 97 (by decide)) (t 103 (by decide)))
    (ev_and s (g 65 (by decide)) (t 71 (by decide))))]
  congr 3
  exact bw_congr (hexOk_iff' v hv)

theorem evn_hexD (x : MlS) (v : Nat) (hv : v < 256) (hx : hexN v < 16)
    (l : s.locals.lookup x = some (.val (.word (BitVec.ofNat 64 v)))) : EVN s (hexD x) (hexN v) := by
  have g := evn_bw s (ev_ge s x v 65 (by omega) (by omega) l)
  have h := evn_add s (evn_and s 4 (by decide) (evn_var s x v (by omega) l))
    (evn_add s (evn_shl s 3 (by decide) g (by split <;> decide)) g (by split <;> decide)) (by split <;> omega)
  unfold hexD addE andM shlC kc
  have e := hexD_nat v hv hx
  rw [e] at h; exact h

theorem ev_uniOk (u1 u2 u3 u4 u5 : Nat) (h1 : u1 < 256) (h2 : u2 < 256) (h3 : u3 < 256) (h4 : u4 < 256) (h5 : u5 < 256)
    (l1 : s.locals.lookup sU1 = some (.val (.word (BitVec.ofNat 64 u1))))
    (l2 : s.locals.lookup sU2 = some (.val (.word (BitVec.ofNat 64 u2))))
    (l3 : s.locals.lookup sU3 = some (.val (.word (BitVec.ofNat 64 u3))))
    (l4 : s.locals.lookup sU4 = some (.val (.word (BitVec.ofNat 64 u4))))
    (l5 : s.locals.lookup sU5 = some (.val (.word (BitVec.ofNat 64 u5)))) :
    @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) uniOkE =
      some (.val (.word (bw (u1 = 117 ∧ hexN u2 < 16 ∧ hexN u3 < 16 ∧ hexN u4 < 16 ∧ hexN u5 < 16)))) :=
  ev_and s (ev_eq s sU1 u1 117 (by omega) (by omega) l1) (ev_and s (ev_hexOk s sU2 u2 h2 l2)
    (ev_and s (ev_hexOk s sU3 u3 h3 l3) (ev_and s (ev_hexOk s sU4 u4 h4 l4) (ev_hexOk s sU5 u5 h5 l5))))

theorem evn_hexv (u2 u3 u4 u5 : Nat) (h2 : u2 < 256) (h3 : u3 < 256) (h4 : u4 < 256) (h5 : u5 < 256)
    (x2 : hexN u2 < 16) (x3 : hexN u3 < 16) (x4 : hexN u4 < 16) (x5 : hexN u5 < 16)
    (l2 : s.locals.lookup sU2 = some (.val (.word (BitVec.ofNat 64 u2))))
    (l3 : s.locals.lookup sU3 = some (.val (.word (BitVec.ofNat 64 u3))))
    (l4 : s.locals.lookup sU4 = some (.val (.word (BitVec.ofNat 64 u4))))
    (l5 : s.locals.lookup sU5 = some (.val (.word (BitVec.ofNat 64 u5)))) :
    EVN s hexvE (hexN u2 * 4096 + hexN u3 * 256 + hexN u4 * 16 + hexN u5) := by
  have h := evn_add s (evn_shl s 12 (by decide) (evn_hexD s sU2 u2 h2 x2 l2) (by omega))
    (evn_add s (evn_shl s 8 (by decide) (evn_hexD s sU3 u3 h3 x3 l3) (by omega))
      (evn_add s (evn_shl s 4 (by decide) (evn_hexD s sU4 u4 h4 x4 l4) (by omega)) (evn_hexD s sU5 u5 h5 x5 l5)
        (by omega)) (by omega)) (by omega)
  rw [show 2 ^ 12 * hexN u2 + (2 ^ 8 * hexN u3 + (2 ^ 4 * hexN u4 + hexN u5)) =
    hexN u2 * 4096 + hexN u3 * 256 + hexN u4 * 16 + hexN u5 by omega] at h
  exact h

theorem evn_enc (v : Nat) (hv : v < 65536) (l : s.locals.lookup sXv = some (.val (.word (BitVec.ofNat 64 v)))) :
    (128 ≤ v → v < 2048 → EVN s enc2E (encDw v)) ∧ (2048 ≤ v → EVN s enc3E (encDw v)) := by
  have X := evn_var s sXv v (by omega) l
  have m1 : v % 2 ^ 6 < 64 := Nat.mod_lt _ (by decide)
  constructor
  · intro a1 a2
    have h := evn_add s (evn_add s (evn_const s 192 (by decide)) (evn_shr s 6 (by decide) X) (by omega))
      (evn_shl s 8 (by decide) (evn_add s (evn_const s 128 (by decide)) (evn_and s 6 (by decide) X) (by omega)) (by omega))
      (by omega)
    unfold encDw
    rw [ite_eq_right (by omega), ite_eq_left a2]
    unfold enc2E addE shrC shlC andM kc mask
    rw [show 192 + v / 2 ^ 6 + 2 ^ 8 * (128 + v % 2 ^ 6) = 192 + v / 64 + (128 + v % 64) * 256 by omega] at h
    exact h
  · intro a2
    have m2 : v / 2 ^ 6 % 2 ^ 6 < 64 := Nat.mod_lt _ (by decide)
    have h := evn_add s (evn_add s (evn_const s 224 (by decide)) (evn_shr s 12 (by decide) X) (by omega))
      (evn_add s (evn_shl s 8 (by decide) (evn_add s (evn_const s 128 (by decide))
          (evn_and s 6 (by decide) (evn_shr s 6 (by decide) X)) (by omega)) (by omega))
        (evn_shl s 16 (by decide) (evn_add s (evn_const s 128 (by decide)) (evn_and s 6 (by decide) X) (by omega))
          (by omega)) (by omega)) (by omega)
    unfold encDw
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    unfold enc3E addE shrC shlC andM kc mask
    rw [show 224 + v / 2 ^ 12 + (2 ^ 8 * (128 + v / 2 ^ 6 % 2 ^ 6) + 2 ^ 16 * (128 + v % 2 ^ 6)) =
      224 + v / 4096 + (128 + v / 64 % 64) * 256 + (128 + v % 64) * 65536 by omega] at h
    exact h

theorem evn_dw (c u1 u2 u3 : Nat) (h0 : c < 256) (h1 : u1 < 256) (h2 : u2 < 256) (h3 : u3 < 256)
    (l0 : s.locals.lookup sC = some (.val (.word (BitVec.ofNat 64 c))))
    (l1 : s.locals.lookup sU1 = some (.val (.word (BitVec.ofNat 64 u1))))
    (l2 : s.locals.lookup sU2 = some (.val (.word (BitVec.ofNat 64 u2))))
    (l3 : s.locals.lookup sU3 = some (.val (.word (BitVec.ofNat 64 u3)))) :
    EVN s dwE (c + u1 * 256 + u2 * 65536 + u3 * 16777216) := by
  have h := evn_add s (evn_var s sC c (by omega) l0) (evn_add s (evn_shl s 8 (by decide) (evn_var s sU1 u1 (by omega) l1)
    (by omega)) (evn_add s (evn_shl s 16 (by decide) (evn_var s sU2 u2 (by omega) l2) (by omega))
      (evn_shl s 24 (by decide) (evn_var s sU3 u3 (by omega) l3) (by omega)) (by omega)) (by omega)) (by omega)
  rw [show c + (2 ^ 8 * u1 + (2 ^ 16 * u2 + 2 ^ 24 * u3)) = c + u1 * 256 + u2 * 65536 + u3 * 16777216 by omega] at h
  exact h

end

/-! ## Local-only straight-line code -/

section
variable {σ : Type}

/-- `p` from `u` ends normally in a state with the same memory, code, globals and byte order, the
locals outside `xs` unchanged, and `Q`. -/
def LO (u : PanSemStateFiniteExact 64 σ) (p : ProgHOL 64) (xs : List MlS)
    (Q : PanSemStateFiniteExact 64 σ → Prop) : Prop :=
  ∃ u', evaluateHOLFiniteState u p = (none, u') ∧ u'.memory = u.memory ∧ u'.memaddrs = u.memaddrs ∧
    u'.code = u.code ∧ u'.globals = u.globals ∧ u'.be = u.be ∧
    (∀ y, y ∉ xs → u'.locals.lookup y = u.locals.lookup y) ∧
    (∀ y, (∃ w, u.locals.lookup y = some (.val (.word w))) → ∃ w, u'.locals.lookup y = some (.val (.word w))) ∧ Q u'

theorem lo_set {u : PanSemStateFiniteExact 64 σ} {p : ProgHOL 64} {xs : List MlS} {Q : PanSemStateFiniteExact 64 σ → Prop}
    (x : MlS) (v : BitVec 64) (h : evaluateHOLFiniteState u p = (none, setVarHOLFinite x (.val (.word v)) u))
    (hx : x ∈ xs) (hQ : Q (setVarHOLFinite x (.val (.word v)) u)) : LO u p xs Q :=
  ⟨_, h, rfl, rfl, rfl, rfl, rfl, fun y hy => lookup_setVar_other _ _ (fun e => hy (e ▸ hx)), fun y hy => by
    by_cases e : y = x
    · subst e; exact ⟨v, lookup_setVar_same _ _ _⟩
    · rw [lookup_setVar_other _ _ e]; exact hy, hQ⟩

theorem lo_assign {u : PanSemStateFiniteExact 64 σ} {xs : List MlS} {Q : PanSemStateFiniteExact 64 σ → Prop}
    (x : MlS) (e : ExpHOL 64) (n : Nat) (he : EVN u e n) (hx : x ∈ xs)
    (h0 : ∃ w0, u.locals.lookup x = some (.val (.word w0)))
    (hQ : Q (setVarHOLFinite x (.val (.word (BitVec.ofNat 64 n))) u)) : LO u (.assign .local x e) xs Q := by
  obtain ⟨w0, h0⟩ := h0
  exact lo_set x _ (ConsLoop.assign_local u x e _ w0 he.1 h0) hx hQ

theorem lo_seq {u : PanSemStateFiniteExact 64 σ} {p q : ProgHOL 64} {xs : List MlS} {Q : PanSemStateFiniteExact 64 σ → Prop}
    (h : LO u p xs (fun u1 => LO u1 q xs Q)) : LO u (.seq p q) xs Q := by
  obtain ⟨u1, e1, m1, d1, c1, g1, b1, l1, w1, u2, e2, m2, d2, c2, g2, b2, l2, w2, hq⟩ := h
  refine ⟨u2, by rw [seq_normal _ e1, e2], m2.trans m1, d2.trans d1, c2.trans c1, g2.trans g1, b2.trans b1,
    fun y hy => (l2 y hy).trans (l1 y hy), fun y hy => w2 y (w1 y hy), hq⟩

theorem lo_skip {u : PanSemStateFiniteExact 64 σ} {xs : List MlS} {Q : PanSemStateFiniteExact 64 σ → Prop}
    (h : Q u) : LO u .skip xs Q :=
  ⟨u, skip_eval u, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ h => h, h⟩

theorem lo_iteB {u : PanSemStateFiniteExact 64 σ} {c : ExpHOL 64} {p q : ProgHOL 64} {xs : List MlS}
    {Q : PanSemStateFiniteExact 64 σ → Prop} {P : Prop} [Decidable P]
    (he : @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a)) c = some (.val (.word (bw P))))
    (hp : P → LO u p xs Q) (hq : ¬ P → LO u q xs Q) : LO u (.ite c p q) xs Q := by
  unfold LO at *
  rw [ite_word u _ _ _ _ he]
  by_cases h : P
  · simp only [bw, h, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]; exact hp h
  · simp only [bw, h, ↓reduceIte, ne_eq, not_true_eq_false]; exact hq h

theorem lo_iteN {u : PanSemStateFiniteExact 64 σ} {c : ExpHOL 64} {p q : ProgHOL 64} {xs : List MlS}
    {Q : PanSemStateFiniteExact 64 σ → Prop} {n : Nat} (he : EVN u c n)
    (hp : n ≠ 0 → LO u p xs Q) (hq : n = 0 → LO u q xs Q) : LO u (.ite c p q) xs Q := by
  unfold LO at *
  rw [ite_word u _ _ _ _ he.1]
  by_cases h : n = 0
  · subst h; simp only [show BitVec.ofNat 64 0 = 0 from rfl, ne_eq, not_true_eq_false, ↓reduceIte]; exact hq rfl
  · have : BitVec.ofNat 64 n ≠ 0 := fun e => h ((ofNat_inj n 0 he.2 (by decide)).mp e)
    simp only [this, ne_eq, not_false_eq_true, ↓reduceIte]; exact hp h

theorem lo_mono {u : PanSemStateFiniteExact 64 σ} {p : ProgHOL 64} {xs : List MlS} {Q Q' : PanSemStateFiniteExact 64 σ → Prop}
    (h : LO u p xs Q) (hq : ∀ u', Q u' → Q' u') : LO u p xs Q' := by
  obtain ⟨u', e, m, d, c, g, b, l, w, q⟩ := h
  exact ⟨u', e, m, d, c, g, b, l, w, hq _ q⟩

theorem lo_frame {u : PanSemStateFiniteExact 64 σ} {p : ProgHOL 64} {xs : List MlS} {Q : PanSemStateFiniteExact 64 σ → Prop}
    (h : LO u p xs Q) : LO u p xs (fun u' => Q u' ∧ ∀ y, y ∉ xs → u'.locals.lookup y = u.locals.lookup y) := by
  obtain ⟨u', e, m, d, c, g, b, l, w, q⟩ := h
  exact ⟨u', e, m, d, c, g, b, l, w, q, l⟩

theorem lo_widen {u : PanSemStateFiniteExact 64 σ} {p : ProgHOL 64} {xs xs' : List MlS} {Q : PanSemStateFiniteExact 64 σ → Prop}
    (h : LO u p xs Q) (hx : ∀ y, y ∈ xs → y ∈ xs') : LO u p xs' Q := by
  obtain ⟨u', e, m, d, c, g, b, l, w, q⟩ := h
  exact ⟨u', e, m, d, c, g, b, fun y hy => l y (fun h => hy (hx y h)), w, q⟩

end

/-! ## The token program -/

def encP : ProgHOL 64 :=
  .ite (cLt sXv 128) (.seq (.assign .local sDl (kc 1)) (.assign .local sDw (vv sXv)))
    (.ite (cLt sXv 2048) (.seq (.assign .local sDl (kc 2)) (.assign .local sDw enc2E))
      (.seq (.assign .local sDl (kc 3)) (.assign .local sDw enc3E)))

/-- `e` reads a number in `[56320, 57344)`: a low surrogate. -/
def lowE (e : ExpHOL 64) : ExpHOL 64 := eAnd (.cmp .notLower e (kc 56320)) (.cmp .lower e (kc 57344))

/-- The pair's code point, from the high surrogate in `xv` and the low one in `u2 … u5`. -/
def pairE : ExpHOL 64 :=
  addE (addE (kc 65536) (shlC (.op .sub [vv sXv, kc 55296]) 10)) (.op .sub [hexvE, kc 56320])

def enc4E : ExpHOL 64 :=
  addE (addE (addE (addE (kc 240) (shrC (vv sXv) 18)) (shlC (addE (kc 128) (andM (shrC (vv sXv) 12) 6)) 8))
    (shlC (addE (kc 128) (andM (shrC (vv sXv) 6) 6)) 16)) (shlC (addE (kc 128) (andM (vv sXv) 6)) 24)

/-- A `\uXXXX` escape whose value `xv` is a surrogate: a high one followed by the escape of a low one
is one character (`Pair`); every other is no token. -/
def pairP : ProgHOL 64 :=
  .ite (cLt sXv 56320)
    (.seq (bAt sC (addC sE2 6)) (.seq (bAt sU1 (addC sE2 7)) (.seq (bAt sU2 (addC sE2 8)) (.seq (bAt sU3 (addC sE2 9))
    (.seq (bAt sU4 (addC sE2 10)) (.seq (bAt sU5 (addC sE2 11))
    (.ite (eAnd (cEq sC 92) uniOkE)
      (.ite (lowE hexvE) (.seq (.assign .local sXv pairE) (.seq (.assign .local sUK (kc 12))
        (.seq (.assign .local sDl (kc 4)) (.assign .local sDw enc4E)))) .skip)
      .skip)))))))
    .skip

def escP : ProgHOL 64 :=
  .seq (.assign .local sXv simpE)
    (.ite (vv sXv) (.seq (.assign .local sUK (kc 2)) (.seq (.assign .local sDl (kc 1)) (.assign .local sDw (vv sXv))))
      (.ite uniOkE (.seq (.assign .local sXv hexvE) (.ite nonsurE (.seq (.assign .local sUK (kc 6)) encP) pairP))
        .skip))

/-- The token at `e`: `uk`, `dl`, `dw` (`tokL`). -/
def tokP : ProgHOL 64 :=
  .seq (bAt sC (vv sE2)) (.seq (bAt sU1 (addC sE2 1)) (.seq (bAt sU2 (addC sE2 2)) (.seq (bAt sU3 (addC sE2 3))
  (.seq (bAt sU4 (addC sE2 4)) (.seq (bAt sU5 (addC sE2 5))
  (.seq (.assign .local sUK stepE) (.seq (.assign .local sDl (vv sUK)) (.seq (.assign .local sDw dwE)
    (.ite (cEq sC 92) escP .skip)))))))))

/-- The locals `tokP` writes. -/
def tokXs : List MlS := [sC, sU1, sU2, sU3, sU4, sU5, sUK, sDl, sDw, sXv]

section
variable {σ : Type}

/-- What `tokP` leaves: the token's numbers. -/
def TokOut (bs : List UInt8) (j : Nat) (u : PanSemStateFiniteExact 64 σ) : Prop :=
  u.locals.lookup sUK = some (.val (.word (BitVec.ofNat 64 (tokL bs j).1))) ∧
  u.locals.lookup sDl = some (.val (.word (BitVec.ofNat 64 (tokL bs j).2.1))) ∧
  u.locals.lookup sDw = some (.val (.word (BitVec.ofNat 64 (tokL bs j).2.2)))

theorem encP_spec (u : PanSemStateFiniteExact 64 σ) (v : Nat) (hv : v < 65536)
    (l : u.locals.lookup sXv = some (.val (.word (BitVec.ofNat 64 v))))
    (wl : ∃ w, u.locals.lookup sDl = some (.val (.word w))) (ww : ∃ w, u.locals.lookup sDw = some (.val (.word w))) :
    LO u encP [sDl, sDw] (fun u' => u'.locals.lookup sDl = some (.val (.word (BitVec.ofNat 64 (encDl v)))) ∧
      u'.locals.lookup sDw = some (.val (.word (BitVec.ofNat 64 (encDw v))))) := by
  unfold encP
  refine lo_iteB (ev_lt u sXv v 128 (by omega) (by decide) l) (fun a1 => ?_) (fun a1 => ?_)
  · refine lo_seq (lo_assign sDl _ 1 (evn_const u 1 (by decide)) (by decide) wl ?_)
    refine lo_assign sDw _ v (evn_var _ sXv v (by omega) (by lk; exact l)) (by decide) ⟨_, by lk; exact ww.choose_spec⟩ ?_
    exact ⟨by lk; simp [encDl, a1], by lk; simp [encDw, a1]⟩
  refine lo_iteB (ev_lt u sXv v 2048 (by omega) (by decide) l) (fun a2 => ?_) (fun a2 => ?_)
  · refine lo_seq (lo_assign sDl _ 2 (evn_const u 2 (by decide)) (by decide) wl ?_)
    refine lo_assign sDw _ (encDw v) ((evn_enc _ v hv (by lk; exact l)).1 (by omega) a2) (by decide)
      ⟨_, by lk; exact ww.choose_spec⟩ ?_
    exact ⟨by lk; simp [encDl, a1, a2], by lk⟩
  · refine lo_seq (lo_assign sDl _ 3 (evn_const u 3 (by decide)) (by decide) wl ?_)
    refine lo_assign sDw _ (encDw v) ((evn_enc _ v hv (by lk; exact l)).2 (by omega)) (by decide)
      ⟨_, by lk; exact ww.choose_spec⟩ ?_
    exact ⟨by lk; simp [encDl, a1, a2], by lk⟩

theorem evn_enc4 (u : PanSemStateFiniteExact 64 σ) (v : Nat) (hv : v < 1114112)
    (l : u.locals.lookup sXv = some (.val (.word (BitVec.ofNat 64 v)))) : EVN u enc4E (enc4Dw v) := by
  have X := evn_var u sXv v (by omega) l
  have K := evn_const u 128 (by decide)
  have h := evn_add u (evn_add u (evn_add u (evn_add u (evn_const u 240 (by decide)) (evn_shr u 18 (by decide) X)
      (by omega)) (evn_shl u 8 (by decide) (evn_add u K (evn_and u 6 (by decide) (evn_shr u 12 (by decide) X)) (by omega))
      (by omega)) (by omega))
    (evn_shl u 16 (by decide) (evn_add u K (evn_and u 6 (by decide) (evn_shr u 6 (by decide) X)) (by omega)) (by omega))
      (by omega))
    (evn_shl u 24 (by decide) (evn_add u K (evn_and u 6 (by decide) X) (by omega)) (by omega)) (by omega)
  rw [show 240 + v / 2 ^ 18 + 2 ^ 8 * (128 + v / 2 ^ 12 % 2 ^ 6) + 2 ^ 16 * (128 + v / 2 ^ 6 % 2 ^ 6) +
    2 ^ 24 * (128 + v % 2 ^ 6) = enc4Dw v by unfold enc4Dw; omega] at h
  exact h

theorem pairP_spec (u : PanSemStateFiniteExact 64 σ) (A : BitVec 64) (bs : List UInt8) (j : Nat)
    (hb : BytesAt u A bs) (hroom : bs.length + 8 < 2 ^ 64)
    (lb : u.locals.lookup sB = some (.val (.word A)))
    (ln : u.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 bs.length))))
    (le : u.locals.lookup sE2 = some (.val (.word (BitVec.ofNat 64 j))))
    (hw : ∀ x ∈ tokXs, ∃ w, u.locals.lookup x = some (.val (.word w)))
    (h1 : bAtL bs j = 92 ∧ bAtL bs (j + 1) = 117 ∧ Hex4 bs (j + 2)) (hs : 55296 ≤ hex4N bs (j + 2))
    (lx : u.locals.lookup sXv = some (.val (.word (BitVec.ofNat 64 (hex4N bs (j + 2))))))
    (h0 : ¬ Pair bs j → TokOut bs j u) : LO u pairP tokXs (TokOut bs j) := by
  have hr := h1.2.2.range.1
  have hV := hex4N_lt h1.2.2
  unfold pairP
  refine lo_iteB (ev_lt u sXv _ 56320 (by omega) (by decide) lx) (fun hs2 => ?_)
    (fun hs2 => lo_skip (h0 fun h => hs2 h.2.1.2))
  obtain ⟨w0, l0⟩ := hw sC (by decide)
  obtain ⟨w1, l1⟩ := hw sU1 (by decide)
  obtain ⟨w2, l2⟩ := hw sU2 (by decide)
  obtain ⟨w3, l3⟩ := hw sU3 (by decide)
  obtain ⟨w4, l4⟩ := hw sU4 (by decide)
  obtain ⟨w5, l5⟩ := hw sU5 (by decide)
  obtain ⟨wk, lK⟩ := hw sUK (by decide)
  obtain ⟨wl, lL⟩ := hw sDl (by decide)
  obtain ⟨ww, lW⟩ := hw sDw (by decide)
  refine lo_seq (lo_set sC _ (bAt_spec u A bs sC (addC sE2 6) (j + 6) hb (by omega) w0 l0 lb ln
    (ev_addC u sE2 j 6 (by omega) le)) (by decide) ?_)
  let v1 := setVarHOLFinite sC (.val (.word (BitVec.ofNat 64 (byteL bs (j + 6)).toNat))) u
  refine lo_seq (lo_set sU1 _ (bAt_spec v1 A bs sU1 (addC sE2 7) (j + 7) hb (by omega) w1 (by lk [v1]; exact l1)
    (by lk [v1]; exact lb) (by lk [v1]; exact ln) (ev_addC v1 sE2 j 7 (by omega) (by lk [v1]; exact le))) (by decide) ?_)
  let v2 := setVarHOLFinite sU1 (.val (.word (BitVec.ofNat 64 (byteL bs (j + 7)).toNat))) v1
  refine lo_seq (lo_set sU2 _ (bAt_spec v2 A bs sU2 (addC sE2 8) (j + 8) hb (by omega) w2 (by lk [v2, v1]; exact l2)
    (by lk [v2, v1]; exact lb) (by lk [v2, v1]; exact ln) (ev_addC v2 sE2 j 8 (by omega) (by lk [v2, v1]; exact le)))
    (by decide) ?_)
  let v3 := setVarHOLFinite sU2 (.val (.word (BitVec.ofNat 64 (byteL bs (j + 8)).toNat))) v2
  refine lo_seq (lo_set sU3 _ (bAt_spec v3 A bs sU3 (addC sE2 9) (j + 9) hb (by omega) w3
    (by lk [v3, v2, v1]; exact l3) (by lk [v3, v2, v1]; exact lb) (by lk [v3, v2, v1]; exact ln)
    (ev_addC v3 sE2 j 9 (by omega) (by lk [v3, v2, v1]; exact le))) (by decide) ?_)
  let v4 := setVarHOLFinite sU3 (.val (.word (BitVec.ofNat 64 (byteL bs (j + 9)).toNat))) v3
  refine lo_seq (lo_set sU4 _ (bAt_spec v4 A bs sU4 (addC sE2 10) (j + 10) hb (by omega) w4
    (by lk [v4, v3, v2, v1]; exact l4) (by lk [v4, v3, v2, v1]; exact lb) (by lk [v4, v3, v2, v1]; exact ln)
    (ev_addC v4 sE2 j 10 (by omega) (by lk [v4, v3, v2, v1]; exact le))) (by decide) ?_)
  let v5 := setVarHOLFinite sU4 (.val (.word (BitVec.ofNat 64 (byteL bs (j + 10)).toNat))) v4
  refine lo_seq (lo_set sU5 _ (bAt_spec v5 A bs sU5 (addC sE2 11) (j + 11) hb (by omega) w5
    (by lk [v5, v4, v3, v2, v1]; exact l5) (by lk [v5, v4, v3, v2, v1]; exact lb)
    (by lk [v5, v4, v3, v2, v1]; exact ln)
    (ev_addC v5 sE2 j 11 (by omega) (by lk [v5, v4, v3, v2, v1]; exact le))) (by decide) ?_)
  let v6 := setVarHOLFinite sU5 (.val (.word (BitVec.ofNat 64 (byteL bs (j + 11)).toNat))) v5
  have L0 : v6.locals.lookup sC = some (.val (.word (BitVec.ofNat 64 (bAtL bs (j + 6))))) := by
    lk [v6, v5, v4, v3, v2, v1]
  have L1 : v6.locals.lookup sU1 = some (.val (.word (BitVec.ofNat 64 (bAtL bs (j + 7))))) := by lk [v6, v5, v4, v3, v2]
  have L2 : v6.locals.lookup sU2 = some (.val (.word (BitVec.ofNat 64 (bAtL bs (j + 8))))) := by lk [v6, v5, v4, v3]
  have L3 : v6.locals.lookup sU3 = some (.val (.word (BitVec.ofNat 64 (bAtL bs (j + 9))))) := by lk [v6, v5, v4]
  have L4 : v6.locals.lookup sU4 = some (.val (.word (BitVec.ofNat 64 (bAtL bs (j + 10))))) := by lk [v6, v5]
  have L5 : v6.locals.lookup sU5 = some (.val (.word (BitVec.ofNat 64 (bAtL bs (j + 11))))) := by lk [v6]
  have LX : v6.locals.lookup sXv = some (.val (.word (BitVec.ofNat 64 (hex4N bs (j + 2))))) := by
    lk [v6, v5, v4, v3, v2, v1]; exact lx
  have no : ¬ Pair bs j → TokOut bs j v6 := fun h => by
    obtain ⟨a1, a2, a3⟩ := h0 h
    exact ⟨by lk [v6, v5, v4, v3, v2, v1]; exact a1, by lk [v6, v5, v4, v3, v2, v1]; exact a2,
      by lk [v6, v5, v4, v3, v2, v1]; exact a3⟩
  have b (k : Nat) : bAtL bs k < 256 := UInt8.toNat_lt _
  refine lo_iteB (ev_and v6 (ev_eq v6 sC _ 92 (by have := b (j + 6); omega) (by decide) L0)
    (ev_uniOk v6 _ _ _ _ _ (b _) (b _) (b _) (b _) (b _) L1 L2 L3 L4 L5)) (fun h2 => ?_)
    (fun h2 => lo_skip (no fun h => h2 h.2.2.1))
  obtain ⟨h92, h117, x2, x3, x4, x5⟩ := h2
  have hx : Hex4 bs (j + 8) := ⟨x2, x3, x4, x5⟩
  have hU := hex4N_lt hx
  have HX : EVN v6 hexvE (hex4N bs (j + 8)) := evn_hexv v6 _ _ _ _ (b _) (b _) (b _) (b _) x2 x3 x4 x5 L2 L3 L4 L5
  refine lo_iteB (ev_and v6 (ev_geE v6 _ _ _ 56320 HX (evn_const v6 56320 (by decide)))
    (ev_ltE v6 _ _ _ 57344 HX (evn_const v6 57344 (by decide)))) (fun h3 => ?_)
    (fun h3 => lo_skip (no fun h => h3 h.2.2.2))
  have hP : Pair bs j := ⟨h1, ⟨hs, hs2⟩, ⟨h92, h117, hx⟩, h3⟩
  have hR := hP.range
  have HP : EVN v6 pairE (pairL bs j) := by
    have h := evn_add v6 (evn_add v6 (evn_const v6 65536 (by decide)) (evn_shl v6 10 (by decide)
      (evn_sub v6 (evn_var v6 sXv _ (by omega) LX) (evn_const v6 55296 (by decide)) hs) (by omega)) (by omega))
      (evn_sub v6 HX (evn_const v6 56320 (by decide)) h3.1) (by omega)
    rw [show 65536 + 2 ^ 10 * (hex4N bs (j + 2) - 55296) + (hex4N bs (j + 8) - 56320) = pairL bs j by
      unfold pairL pairV; omega] at h
    exact h
  refine lo_seq (lo_assign sXv _ _ HP (by decide) ⟨_, LX⟩ ?_)
  let v7 := setVarHOLFinite sXv (.val (.word (BitVec.ofNat 64 (pairL bs j)))) v6
  refine lo_seq (lo_assign sUK _ 12 (evn_const _ 12 (by decide)) (by decide)
    ⟨wk, by lk [v6, v5, v4, v3, v2, v1]; exact lK⟩ ?_)
  let v8 := setVarHOLFinite sUK (.val (.word (BitVec.ofNat 64 12))) v7
  refine lo_seq (lo_assign sDl _ 4 (evn_const _ 4 (by decide)) (by decide)
    ⟨wl, by lk [v6, v5, v4, v3, v2, v1]; exact lL⟩ ?_)
  let v9 := setVarHOLFinite sDl (.val (.word (BitVec.ofNat 64 4))) v8
  refine lo_assign sDw _ _ (evn_enc4 v9 _ hR.2 (by lk [v9, v8, v7])) (by decide)
    ⟨ww, by lk [v6, v5, v4, v3, v2, v1]; exact lW⟩ ?_
  have ht := tokL_pair hP
  exact ⟨by rw [ht]; lk, by rw [ht]; lk, by rw [ht]; lk⟩

theorem tokP_spec (u : PanSemStateFiniteExact 64 σ) (A : BitVec 64) (bs : List UInt8) (j : Nat)
    (hb : BytesAt u A bs) (hroom : bs.length + 8 < 2 ^ 64) (hj : j ≤ bs.length)
    (lb : u.locals.lookup sB = some (.val (.word A)))
    (ln : u.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 bs.length))))
    (le : u.locals.lookup sE2 = some (.val (.word (BitVec.ofNat 64 j))))
    (hw : ∀ x ∈ tokXs, ∃ w, u.locals.lookup x = some (.val (.word w))) :
    LO u tokP tokXs (TokOut bs j) := by
  obtain ⟨w0, l0⟩ := hw sC (by decide)
  obtain ⟨w1, l1⟩ := hw sU1 (by decide)
  obtain ⟨w2, l2⟩ := hw sU2 (by decide)
  obtain ⟨w3, l3⟩ := hw sU3 (by decide)
  obtain ⟨w4, l4⟩ := hw sU4 (by decide)
  obtain ⟨w5, l5⟩ := hw sU5 (by decide)
  obtain ⟨wk, lK⟩ := hw sUK (by decide)
  obtain ⟨wl, lL⟩ := hw sDl (by decide)
  obtain ⟨ww, lW⟩ := hw sDw (by decide)
  obtain ⟨wx, lX⟩ := hw sXv (by decide)
  have b0 : bAtL bs j < 256 := UInt8.toNat_lt _
  have b1 : bAtL bs (j + 1) < 256 := UInt8.toNat_lt _
  have b2 : bAtL bs (j + 2) < 256 := UInt8.toNat_lt _
  have b3 : bAtL bs (j + 3) < 256 := UInt8.toNat_lt _
  have b4 : bAtL bs (j + 4) < 256 := UInt8.toNat_lt _
  have b5 : bAtL bs (j + 5) < 256 := UInt8.toNat_lt _
  unfold tokP
  refine lo_seq (lo_set sC _ (bAt_spec u A bs sC (vv sE2) j hb (by omega) w0 l0 lb ln (eval_vv u sE2 _ le))
    (by decide) ?_)
  let v1 := setVarHOLFinite sC (.val (.word (BitVec.ofNat 64 (byteL bs j).toNat))) u
  refine lo_seq (lo_set sU1 _ (bAt_spec v1 A bs sU1 (addC sE2 1) (j + 1) hb (by omega) w1 (by lk [v1]; exact l1)
    (by lk [v1]; exact lb) (by lk [v1]; exact ln) (ev_addC v1 sE2 j 1 (by omega) (by lk [v1]; exact le))) (by decide) ?_)
  let v2 := setVarHOLFinite sU1 (.val (.word (BitVec.ofNat 64 (byteL bs (j + 1)).toNat))) v1
  refine lo_seq (lo_set sU2 _ (bAt_spec v2 A bs sU2 (addC sE2 2) (j + 2) hb (by omega) w2 (by lk [v2, v1]; exact l2)
    (by lk [v2, v1]; exact lb) (by lk [v2, v1]; exact ln) (ev_addC v2 sE2 j 2 (by omega) (by lk [v2, v1]; exact le)))
    (by decide) ?_)
  let v3 := setVarHOLFinite sU2 (.val (.word (BitVec.ofNat 64 (byteL bs (j + 2)).toNat))) v2
  refine lo_seq (lo_set sU3 _ (bAt_spec v3 A bs sU3 (addC sE2 3) (j + 3) hb (by omega) w3
    (by lk [v3, v2, v1]; exact l3) (by lk [v3, v2, v1]; exact lb) (by lk [v3, v2, v1]; exact ln)
    (ev_addC v3 sE2 j 3 (by omega) (by lk [v3, v2, v1]; exact le))) (by decide) ?_)
  let v4 := setVarHOLFinite sU3 (.val (.word (BitVec.ofNat 64 (byteL bs (j + 3)).toNat))) v3
  refine lo_seq (lo_set sU4 _ (bAt_spec v4 A bs sU4 (addC sE2 4) (j + 4) hb (by omega) w4
    (by lk [v4, v3, v2, v1]; exact l4) (by lk [v4, v3, v2, v1]; exact lb) (by lk [v4, v3, v2, v1]; exact ln)
    (ev_addC v4 sE2 j 4 (by omega) (by lk [v4, v3, v2, v1]; exact le))) (by decide) ?_)
  let v5 := setVarHOLFinite sU4 (.val (.word (BitVec.ofNat 64 (byteL bs (j + 4)).toNat))) v4
  refine lo_seq (lo_set sU5 _ (bAt_spec v5 A bs sU5 (addC sE2 5) (j + 5) hb (by omega) w5
    (by lk [v5, v4, v3, v2, v1]; exact l5) (by lk [v5, v4, v3, v2, v1]; exact lb)
    (by lk [v5, v4, v3, v2, v1]; exact ln)
    (ev_addC v5 sE2 j 5 (by omega) (by lk [v5, v4, v3, v2, v1]; exact le))) (by decide) ?_)
  let v6 := setVarHOLFinite sU5 (.val (.word (BitVec.ofNat 64 (byteL bs (j + 5)).toNat))) v5
  have L0 : v6.locals.lookup sC = some (.val (.word (BitVec.ofNat 64 (bAtL bs j)))) := by lk [v6, v5, v4, v3, v2, v1]
  have L1 : v6.locals.lookup sU1 = some (.val (.word (BitVec.ofNat 64 (bAtL bs (j + 1))))) := by lk [v6, v5, v4, v3, v2]
  have L2 : v6.locals.lookup sU2 = some (.val (.word (BitVec.ofNat 64 (bAtL bs (j + 2))))) := by lk [v6, v5, v4, v3]
  have L3 : v6.locals.lookup sU3 = some (.val (.word (BitVec.ofNat 64 (bAtL bs (j + 3))))) := by lk [v6, v5, v4]
  have L4 : v6.locals.lookup sU4 = some (.val (.word (BitVec.ofNat 64 (bAtL bs (j + 4))))) := by lk [v6, v5]
  have L5 : v6.locals.lookup sU5 = some (.val (.word (BitVec.ofNat 64 (bAtL bs (j + 5))))) := by lk [v6]
  have LO6 : ∀ y, y ∉ tokXs → v6.locals.lookup y = u.locals.lookup y := by
    intro y hy
    simp only [tokXs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hy
    lk [v6, v5, v4, v3, v2, v1]
  have hs4 := stepN_le4 (bAtL bs j) (bAtL bs (j + 1)) (bAtL bs (j + 2)) (bAtL bs (j + 3))
  have hst : EVN v6 stepE (stepN (bAtL bs j) (bAtL bs (j + 1)) (bAtL bs (j + 2)) (bAtL bs (j + 3))) :=
    ⟨ev_stepE v6 _ _ _ _ b0 b1 b2 b3 L0 L1 L2 L3, by omega⟩
  refine lo_seq (lo_assign sUK _ _ hst (by decide) ⟨wk, by lk [v6, v5, v4, v3, v2, v1]; exact lK⟩ ?_)
  let v7 := setVarHOLFinite sUK (.val (.word (BitVec.ofNat 64
    (stepN (bAtL bs j) (bAtL bs (j + 1)) (bAtL bs (j + 2)) (bAtL bs (j + 3)))))) v6
  refine lo_seq (lo_assign sDl _ _ (evn_var v7 sUK _ (by omega) (lookup_setVar_same _ _ _)) (by decide)
    ⟨wl, by lk [v7, v6, v5, v4, v3, v2, v1]; exact lL⟩ ?_)
  let v8 := setVarHOLFinite sDl (.val (.word (BitVec.ofNat 64
    (stepN (bAtL bs j) (bAtL bs (j + 1)) (bAtL bs (j + 2)) (bAtL bs (j + 3)))))) v7
  refine lo_seq (lo_assign sDw _ _ (evn_dw v8 _ _ _ _ b0 b1 b2 b3 (by lk [v8, v7]; exact L0) (by lk [v8, v7]; exact L1)
    (by lk [v8, v7]; exact L2) (by lk [v8, v7]; exact L3)) (by decide)
    ⟨ww, by lk [v8, v7, v6, v5, v4, v3, v2, v1]; exact lW⟩ ?_)
  let v9 := setVarHOLFinite sDw (.val (.word (BitVec.ofNat 64
    (bAtL bs j + bAtL bs (j + 1) * 256 + bAtL bs (j + 2) * 65536 + bAtL bs (j + 3) * 16777216)))) v8
  have base : tokL bs j = (stepN (bAtL bs j) (bAtL bs (j + 1)) (bAtL bs (j + 2)) (bAtL bs (j + 3)),
      stepN (bAtL bs j) (bAtL bs (j + 1)) (bAtL bs (j + 2)) (bAtL bs (j + 3)),
      bAtL bs j + bAtL bs (j + 1) * 256 + bAtL bs (j + 2) * 65536 + bAtL bs (j + 3) * 16777216) →
      TokOut bs j v9 := fun ht => ⟨by rw [ht]; lk [v9, v8, v7], by rw [ht]; lk [v9, v8], by rw [ht]; lk [v9]⟩
  have M0 : v9.locals.lookup sC = some (.val (.word (BitVec.ofNat 64 (bAtL bs j)))) := by lk [v9, v8, v7]; exact L0
  have M1 : v9.locals.lookup sU1 = some (.val (.word (BitVec.ofNat 64 (bAtL bs (j + 1))))) := by lk [v9, v8, v7]; exact L1
  have M2 : v9.locals.lookup sU2 = some (.val (.word (BitVec.ofNat 64 (bAtL bs (j + 2))))) := by lk [v9, v8, v7]; exact L2
  have M3 : v9.locals.lookup sU3 = some (.val (.word (BitVec.ofNat 64 (bAtL bs (j + 3))))) := by lk [v9, v8, v7]; exact L3
  have M4 : v9.locals.lookup sU4 = some (.val (.word (BitVec.ofNat 64 (bAtL bs (j + 4))))) := by lk [v9, v8, v7]; exact L4
  have M5 : v9.locals.lookup sU5 = some (.val (.word (BitVec.ofNat 64 (bAtL bs (j + 5))))) := by lk [v9, v8, v7]; exact L5
  have MX : v9.locals.lookup sXv = some (.val (.word wx)) := by lk [v9, v8, v7, v6, v5, v4, v3, v2, v1]; exact lX
  have hbv : BytesAt v9 A bs := hb
  have lbv : v9.locals.lookup sB = some (.val (.word A)) := by lk [v9, v8, v7, v6, v5, v4, v3, v2, v1]; exact lb
  have lnv : v9.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 bs.length))) := by
    lk [v9, v8, v7, v6, v5, v4, v3, v2, v1]; exact ln
  have lev : v9.locals.lookup sE2 = some (.val (.word (BitVec.ofNat 64 j))) := by
    lk [v9, v8, v7, v6, v5, v4, v3, v2, v1]; exact le
  have hw9 : ∀ x ∈ tokXs, ∃ w, v9.locals.lookup x = some (.val (.word w)) := by
    intro x hx
    simp only [tokXs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, M0⟩
    · exact ⟨_, M1⟩
    · exact ⟨_, M2⟩
    · exact ⟨_, M3⟩
    · exact ⟨_, M4⟩
    · exact ⟨_, M5⟩
    · exact ⟨_, by lk [v9, v8, v7] <;> rfl⟩
    · exact ⟨_, by lk [v9, v8] <;> rfl⟩
    · exact ⟨_, by lk [v9] <;> rfl⟩
    · exact ⟨_, MX⟩
  refine lo_iteB (ev_eq v9 sC _ 92 (by omega) (by decide) M0) (fun c92 => ?_)
    (fun c92 => lo_skip (base (by rw [tokL_six (fun h => c92 h.1.1)]; unfold tokN; rw [ite_eq_right c92])))
  unfold escP
  refine lo_seq (lo_assign sXv simpE _ (evn_simpE v9 _ b1 M1) (by decide) ⟨wx, MX⟩ ?_)
  let v10 := setVarHOLFinite sXv (.val (.word (BitVec.ofNat 64 (simpN (bAtL bs (j + 1)))))) v9
  have hsn := simpN_ne (d := bAtL bs (j + 1))
  refine lo_iteN (evn_var v10 sXv (simpN (bAtL bs (j + 1))) (simpN_lt _) (by lk [v10]))
    (fun hs => ?_) (fun hs => ?_)
  · have := hsn hs
    refine lo_seq (lo_assign sUK _ 2 (evn_const _ 2 (by decide)) (by decide) ⟨_, by lk [v10, v9] <;> rfl⟩ ?_)
    refine lo_seq (lo_assign sDl _ 1 (evn_const _ 1 (by decide)) (by decide) ⟨_, by lk [v10, v9, v8] <;> rfl⟩ ?_)
    refine lo_assign sDw _ (simpN (bAtL bs (j + 1))) (evn_var _ sXv _ (by omega) (by lk [v10])) (by decide)
      ⟨_, by lk [v10, v9] <;> rfl⟩ ?_
    have ht : tokL bs j = (2, 1, simpN (bAtL bs (j + 1))) := by
      rw [tokL_six (fun h => hs (by rw [h.1.2.1]; decide))]; unfold tokN; rw [ite_eq_left c92, ite_eq_left hs]
    exact ⟨by rw [ht]; lk, by rw [ht]; lk, by rw [ht]; lk⟩
  have hs' : ¬ simpN (bAtL bs (j + 1)) ≠ 0 := fun h => h hs
  have N1 := fun x (hx : x ≠ sXv) (h : v9.locals.lookup x = some (.val (.word (BitVec.ofNat 64 (bAtL bs (j + 1)))))) =>
    (show v10.locals.lookup x = _ by lk [v10]; exact h)
  refine lo_iteB (ev_uniOk v10 _ _ _ _ _ b1 b2 b3 b4 b5 (by lk [v10]; exact M1) (by lk [v10]; exact M2)
    (by lk [v10]; exact M3) (by lk [v10]; exact M4) (by lk [v10]; exact M5)) (fun hu => ?_)
    (fun hu => lo_skip (by
      have ht := base (by
        rw [tokL_six (fun h => hu h.1.2)]; unfold tokN; rw [ite_eq_left c92, ite_eq_right hs', ite_eq_right hu])
      exact ⟨by lk [v10]; exact ht.1, by lk [v10]; exact ht.2.1, by lk [v10]; exact ht.2.2⟩))
  obtain ⟨h117, x2, x3, x4, x5⟩ := hu
  refine lo_seq (lo_assign sXv hexvE _ (evn_hexv v10 _ _ _ _ b2 b3 b4 b5 x2 x3 x4 x5 (by lk [v10]; exact M2)
    (by lk [v10]; exact M3) (by lk [v10]; exact M4) (by lk [v10]; exact M5)) (by decide) ⟨_, by lk [v10] <;> rfl⟩ ?_)
  let V := hexN (bAtL bs (j + 2)) * 4096 + hexN (bAtL bs (j + 3)) * 256 + hexN (bAtL bs (j + 4)) * 16 +
    hexN (bAtL bs (j + 5))
  have hV : V < 65536 := by simp only [V]; omega
  let v11 := setVarHOLFinite sXv (.val (.word (BitVec.ofNat 64 V))) v10
  refine lo_iteB (ev_or v11 (ev_lt v11 sXv V 55296 (by omega) (by decide) (by lk [v11]))
    (ev_ge v11 sXv V 57344 (by omega) (by decide) (by lk [v11]))) (fun hn => ?_)
    (fun hn => ?_)
  rotate_left
  · have n1 : 55296 ≤ V := by omega
    refine pairP_spec v11 A bs j hbv hroom (by lk [v11, v10]; exact lbv) (by lk [v11, v10]; exact lnv)
      (by lk [v11, v10]; exact lev) (fun x hx => ?_) ⟨c92, h117, x2, x3, x4, x5⟩ n1
      (by lk [v11]; rfl) (fun hP => ?_)
    · by_cases e : x = sXv
      · subst e; exact ⟨_, by lk [v11] <;> rfl⟩
      · obtain ⟨w, h⟩ := hw9 x hx
        exact ⟨w, by lk [v11, v10]; exact h⟩
    · have ht := base (by
        rw [tokL_six hP]; unfold tokN; rw [ite_eq_left c92, ite_eq_right hs', ite_eq_left ⟨h117, x2, x3, x4, x5⟩, ite_eq_right hn])
      exact ⟨by lk [v11, v10]; exact ht.1, by lk [v11, v10]; exact ht.2.1, by lk [v11, v10]; exact ht.2.2⟩
  refine lo_seq (lo_assign sUK _ 6 (evn_const _ 6 (by decide)) (by decide) ⟨_, by lk [v11, v10, v9] <;> rfl⟩ ?_)
  let v12 := setVarHOLFinite sUK (.val (.word (BitVec.ofNat 64 6))) v11
  refine lo_mono (lo_widen (lo_frame (encP_spec v12 V hV (by lk [v12, v11]) ⟨_, by lk [v12, v11, v10, v9] <;> rfl⟩
    ⟨_, by lk [v12, v11, v10, v9] <;> rfl⟩)) (by decide)) (fun u' ⟨⟨h1, h2⟩, hf⟩ => ?_)
  have ht : tokL bs j = (6, encDl V, encDw V) := by
    rw [tokL_six (fun h => by
      have h2 : 55296 ≤ V ∧ V < 56320 := h.2.1
      omega)]
    unfold tokN; rw [ite_eq_left c92, ite_eq_right hs', ite_eq_left ⟨h117, x2, x3, x4, x5⟩, ite_eq_left hn]
  exact ⟨by rw [ht, hf sUK (by decide)]; lk [v12], by rw [ht]; exact h1, by rw [ht]; exact h2⟩

end

/-! ## The walk -/

theorem Walk.snoc {bs : List UInt8} {a j k : Nat} {out o : List UInt8} (hw : Walk bs a j out) (ht : Tok bs j k o) :
    Walk bs a (j + k) (out ++ o) := by
  induction hw with
  | nil a => simpa using Walk.cons ht (Walk.nil _)
  | cons ht' _ ih => rw [List.append_assoc]; exact Walk.cons ht' (ih ht)

def updP : ProgHOL 64 :=
  .seq (.ite inRangeE (.assign .local sRb rbE) .skip)
    (.seq (.assign .local sOc (addE (vv sOc) (vv sDl))) (.assign .local sE2 (addE (vv sE2) (vv sUK))))

/-- A plain ASCII byte `c` (`P1`) is a one-byte token decoding to itself: record it if it is byte
number `kk`, then advance by one. -/
def fastP : ProgHOL 64 :=
  .seq (.ite (.cmp .equal (vv sOc) (vv sKk)) (.assign .local sRb (vv sC)) .skip)
    (.seq (.assign .local sOc (addE (vv sOc) (kc 1))) (.assign .local sE2 (addE (vv sE2) (kc 1))))

/-- One token: a plain byte takes the short path (`fastP`); a closing quote stops at once (it is no
token); otherwise its numbers, then advance (or stop). -/
def dBody : ProgHOL 64 :=
  .seq (bAt sC (vv sE2)) (.ite p1E fastP (.ite (cEq sC 34) (.assign .local sG (kc 0))
    (.seq tokP (.ite (vv sUK) updP (.assign .local sG (kc 0))))))

def dLoop : ProgHOL 64 := .while (vv sG) dBody

/-- The locals the walk writes. -/
def dXs : List MlS := [sC, sU1, sU2, sU3, sU4, sU5, sUK, sDl, sDw, sXv, sRb, sOc, sE2, sG]

section
variable {σ : Type}

/-- Where the walk stands: a walk from `i0` to `j` decoding to `out`; `oc` its length; `rb` the
decoded byte number `kk` once passed. -/
def DPos (bs : List UInt8) (i0 kk : Nat) (u : PanSemStateFiniteExact 64 σ) : Prop :=
  ∃ j out r, Walk bs i0 j out ∧ j ≤ bs.length ∧
    u.locals.lookup sE2 = some (.val (.word (BitVec.ofNat 64 j))) ∧
    u.locals.lookup sOc = some (.val (.word (BitVec.ofNat 64 out.length))) ∧
    u.locals.lookup sRb = some (.val (.word (BitVec.ofNat 64 r))) ∧ r < 256 ∧
    (∀ (h : kk < out.length), r = (out[kk]'h).toNat)

/-- The walk's invariant. -/
def DI (t : PanSemStateFiniteExact 64 σ) (A : BitVec 64) (bs : List UInt8) (i0 kk : Nat)
    (u : PanSemStateFiniteExact 64 σ) : Prop :=
  u.memory = t.memory ∧ u.memaddrs = t.memaddrs ∧ u.code = t.code ∧ u.globals = t.globals ∧ u.be = t.be ∧
  u.locals.lookup sB = some (.val (.word A)) ∧
  u.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 bs.length))) ∧
  u.locals.lookup sKk = some (.val (.word (BitVec.ofNat 64 kk))) ∧ kk < 2 ^ 64 ∧
  (∀ x ∈ tokXs, ∃ w, u.locals.lookup x = some (.val (.word w))) ∧
  (∃ w, u.locals.lookup sG = some (.val (.word w))) ∧ (∃ w, u.locals.lookup sY = some (.val (.word w))) ∧
  DPos bs i0 kk u

theorem pow8 (m : Nat) : 2 ^ (2 ^ 3 * m) = 256 ^ m := by
  rw [Nat.pow_mul]

theorem updP_spec (u : PanSemStateFiniteExact 64 σ) (bs : List UInt8) (i0 kk j : Nat) (out : List UInt8) (r : Nat)
    (hk : kk < 2 ^ 64) (hroom : bs.length + 8 < 2 ^ 64)
    (hw : Walk bs i0 j out) (hj : j ≤ bs.length) (hr : r < 256) (hrk : ∀ (h : kk < out.length), r = (out[kk]'h).toNat)
    (lK : u.locals.lookup sKk = some (.val (.word (BitVec.ofNat 64 kk))))
    (le : u.locals.lookup sE2 = some (.val (.word (BitVec.ofNat 64 j))))
    (lo : u.locals.lookup sOc = some (.val (.word (BitVec.ofNat 64 out.length))))
    (lr : u.locals.lookup sRb = some (.val (.word (BitVec.ofNat 64 r))))
    (ht : TokOut bs j u) (h0 : (tokL bs j).1 ≠ 0) :
    LO u updP [sRb, sOc, sE2] (DPos bs i0 kk) := by
  obtain ⟨o, hT, hlen, hby⟩ := tokL_ok bs j h0
  obtain ⟨tk, tl, tw⟩ := ht
  have F := hT.facts
  have hol := hw.length
  have hdl := tokL_dl bs j
  have hdw := tokL_dw bs j
  have hwle := hw.le
  generalize hU : (tokL bs j).1 = uk at h0 hT tk F
  generalize hD : (tokL bs j).2.1 = dl at hlen tl hdl
  generalize hW : (tokL bs j).2.2 = dw at hby tw hdw
  have KO := evn_var u sKk kk hk lK
  have OO := evn_var u sOc out.length (by omega) lo
  have DL := evn_var u sDl dl (by omega) tl
  unfold updP
  refine lo_seq (lo_iteB (ev_and u (ev_geE u _ _ kk out.length KO OO) (ev_ltE u _ _ kk (out.length + dl) KO
    (evn_add u OO DL (by omega)))) (fun hin => ?_) (fun hin => lo_skip ?_))
  · have hm : kk - out.length < dl := by omega
    have hsh := evn_shl u 3 (by decide) (evn_sub u KO OO hin.1) (by omega)
    have hb := evn_and u 8 (by decide) (evn_shrV u (by omega) (evn_var u sDw dw (by omega) tw) hsh)
    refine lo_assign sRb _ _ hb (by decide) ⟨_, lr⟩ ?_
    let u1 := setVarHOLFinite sRb (.val (.word (BitVec.ofNat 64 (dw / 2 ^ (2 ^ 3 * (kk - out.length)) % 2 ^ 8)))) u
    refine lo_seq (lo_assign sOc _ (out.length + dl) (evn_add u1 (evn_var u1 sOc _ (by omega) (by lk [u1]; exact lo))
      (evn_var u1 sDl _ (by omega) (by lk [u1]; exact tl)) (by omega)) (by decide) ⟨_, by lk [u1]; exact lo⟩ ?_)
    let u2 := setVarHOLFinite sOc (.val (.word (BitVec.ofNat 64 (out.length + dl)))) u1
    refine lo_assign sE2 _ (j + uk) (evn_add u2 (evn_var u2 sE2 _ (by omega) (by lk [u2, u1]; exact le))
      (evn_var u2 sUK _ (by omega) (by lk [u2, u1]; exact tk)) (by omega)) (by decide) ⟨_, by lk [u2, u1]; exact le⟩ ?_
    refine ⟨j + uk, out ++ o, _, hw.snoc hT, by omega, by lk, by lk; simp [hlen], by lk [u2]; rfl,
      Nat.mod_lt _ (by decide), fun h => ?_⟩
    rw [List.getElem_append_right (by omega), hby _ (by omega), pow8]
  · refine lo_seq (lo_assign sOc _ (out.length + dl) (evn_add u OO DL (by omega)) (by decide) ⟨_, lo⟩ ?_)
    let u2 := setVarHOLFinite sOc (.val (.word (BitVec.ofNat 64 (out.length + dl)))) u
    refine lo_assign sE2 _ (j + uk) (evn_add u2 (evn_var u2 sE2 _ (by omega) (by lk [u2]; exact le))
      (evn_var u2 sUK _ (by omega) (by lk [u2]; exact tk)) (by omega)) (by decide) ⟨_, by lk [u2]; exact le⟩ ?_
    refine ⟨j + uk, out ++ o, r, hw.snoc hT, by omega, by lk, by lk; simp [hlen], by lk [u2]; exact lr, hr,
      fun h => ?_⟩
    have : kk < out.length := by
      simp only [List.length_append] at h
      by_cases hc : out.length ≤ kk
      · exact absurd ⟨hc, by omega⟩ hin
      · omega
    rw [List.getElem_append_left this]; exact hrk this

/-- The short path: a plain ASCII byte is the token `Tok.ch 1`, decoding to itself. -/
theorem fastP_spec (u : PanSemStateFiniteExact 64 σ) (bs : List UInt8) (i0 kk j : Nat) (out : List UInt8) (r : Nat)
    (hk : kk < 2 ^ 64) (hroom : bs.length + 8 < 2 ^ 64)
    (hw : Walk bs i0 j out) (_hj : j ≤ bs.length) (hr : r < 256) (hrk : ∀ (h : kk < out.length), r = (out[kk]'h).toNat)
    (lK : u.locals.lookup sKk = some (.val (.word (BitVec.ofNat 64 kk))))
    (le : u.locals.lookup sE2 = some (.val (.word (BitVec.ofNat 64 j))))
    (lo : u.locals.lookup sOc = some (.val (.word (BitVec.ofNat 64 out.length))))
    (lr : u.locals.lookup sRb = some (.val (.word (BitVec.ofNat 64 r))))
    (lc : u.locals.lookup sC = some (.val (.word (BitVec.ofNat 64 (bAtL bs j)))))
    (hp : 32 ≤ bAtL bs j ∧ bAtL bs j < 128 ∧ bAtL bs j ≠ 34 ∧ bAtL bs j ≠ 92) :
    LO u fastP [sRb, sOc, sE2] (DPos bs i0 kk) := by
  have hjl : j < bs.length := bAtL_lt (by omega)
  have hstep : stepL bs j = 1 := by
    unfold stepL stepN
    have h1 : P1 (byteL bs j).toNat := hp
    have n2 : ¬ P2 (byteL bs j).toNat (byteL bs (j + 1)).toNat := by simp only [P2]; omega
    have n3 : ¬ P3 (byteL bs j).toNat (byteL bs (j + 1)).toNat (byteL bs (j + 2)).toNat := by simp only [P3]; omega
    have n4 : ¬ P4 (byteL bs j).toNat (byteL bs (j + 1)).toNat (byteL bs (j + 2)).toNat (byteL bs (j + 3)).toNat := by
      simp only [P4]; omega
    rw [ite_eq_left h1, ite_eq_right n2, ite_eq_right n3, ite_eq_right n4]
  have ho : (bs.drop j).take 1 = [bs[j]] := by rw [List.drop_eq_getElem_cons hjl]; rfl
  have ht : Tok bs j 1 [bs[j]] := ho ▸ Tok.ch 1 hstep (by decide)
  have hcj : (bs[j]).toNat = bAtL bs j := by simp [bAtL, byteL, List.getElem?_eq_getElem hjl]
  have hol := hw.length
  have rest : ∀ (u2 : PanSemStateFiniteExact 64 σ) (r' : Nat),
      u2.locals.lookup sOc = some (.val (.word (BitVec.ofNat 64 out.length))) →
      u2.locals.lookup sE2 = some (.val (.word (BitVec.ofNat 64 j))) →
      u2.locals.lookup sRb = some (.val (.word (BitVec.ofNat 64 r'))) → r' < 256 →
      (∀ (h : kk < (out ++ [bs[j]]).length), r' = ((out ++ [bs[j]])[kk]'h).toNat) →
      LO u2 (.seq (.assign .local sOc (addE (vv sOc) (kc 1))) (.assign .local sE2 (addE (vv sE2) (kc 1))))
        [sRb, sOc, sE2] (DPos bs i0 kk) := by
    intro u2 r' l2o l2e l2r hr' hrk'
    refine lo_seq (lo_assign sOc _ (out.length + 1) (evn_add u2 (evn_var u2 sOc _ (by omega) l2o)
      (evn_const u2 1 (by decide)) (by omega)) (by decide) ⟨_, l2o⟩ ?_)
    let u3 := setVarHOLFinite sOc (.val (.word (BitVec.ofNat 64 (out.length + 1)))) u2
    refine lo_assign sE2 _ (j + 1) (evn_add u3 (evn_var u3 sE2 _ (by omega) (by lk [u3]; exact l2e))
      (evn_const u3 1 (by decide)) (by omega)) (by decide) ⟨_, by lk [u3]; exact l2e⟩ ?_
    exact ⟨j + 1, out ++ [bs[j]], r', hw.snoc ht, by omega, by lk, by lk; simp, by lk [u3]; exact l2r, hr', hrk'⟩
  unfold fastP
  have KO := evn_var u sKk kk hk lK
  have OO := evn_var u sOc out.length (by omega) lo
  refine lo_seq (lo_iteB (ev_eqE u _ _ out.length kk OO KO) (fun he => ?_) (fun he => lo_skip ?_))
  · refine lo_assign sRb (vv sC) (bAtL bs j) (evn_var u sC _ (by omega) lc) (by decide) ⟨_, lr⟩ ?_
    let u2 := setVarHOLFinite sRb (.val (.word (BitVec.ofNat 64 (bAtL bs j)))) u
    refine rest u2 (bAtL bs j) (by lk [u2]; exact lo) (by lk [u2]; exact le) (by lk [u2]) (UInt8.toNat_lt _)
      (fun h => ?_)
    rw [List.getElem_append_right (by omega)]
    simp [← he, hcj]
  · refine rest u r lo le lr hr (fun h => ?_)
    have : kk < out.length := by simp at h; omega
    rw [List.getElem_append_left this]; exact hrk this

theorem d_step (t : PanSemStateFiniteExact 64 σ) (A : BitVec 64) (bs : List UInt8) (i0 kk : Nat)
    (hroom : bs.length + 8 < 2 ^ 64) (hb : BytesAt t A bs) (u : PanSemStateFiniteExact 64 σ)
    (hu : DI t A bs i0 kk u) :
    ∃ u', evaluateHOLFiniteState (decClockHOLFinite u) dBody = (none, u') ∧ DI t A bs i0 kk u' := by
  obtain ⟨m0, d0, c0, g0, b0, lb, ln, lK, hk, hwd, hG, hY, j, out, r, hw, hj, le, lo, lr, hr, hrk⟩ := hu
  let v := decClockHOLFinite u
  have hbv : BytesAt v A bs := bytesAt_congr hb m0 d0 b0
  have L : LO v dBody dXs (fun u' => DPos bs i0 kk u' ∧
      ∀ y, y ∉ dXs → u'.locals.lookup y = v.locals.lookup y) := by
    refine lo_frame ?_
    unfold dBody
    obtain ⟨w0, l0⟩ := hwd sC (by decide)
    refine lo_seq (lo_set sC _ (bAt_spec v A bs sC (vv sE2) j hbv (by omega) w0 l0 lb ln (eval_vv v sE2 _ le))
      (by decide) ?_)
    let v1 := setVarHOLFinite sC (.val (.word (BitVec.ofNat 64 (byteL bs j).toNat))) v
    have b0 : bAtL bs j < 256 := UInt8.toNat_lt _
    have lc1 : v1.locals.lookup sC = some (.val (.word (BitVec.ofNat 64 (bAtL bs j)))) := by lk [v1]
    have lb1 : v1.locals.lookup sB = some (.val (.word A)) := by lk [v1]; exact lb
    have ln1 : v1.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 bs.length))) := by lk [v1]; exact ln
    have le1 : v1.locals.lookup sE2 = some (.val (.word (BitVec.ofNat 64 j))) := by lk [v1]; exact le
    have lK1 : v1.locals.lookup sKk = some (.val (.word (BitVec.ofNat 64 kk))) := by lk [v1]; exact lK
    have lo1 : v1.locals.lookup sOc = some (.val (.word (BitVec.ofNat 64 out.length))) := by lk [v1]; exact lo
    have lr1 : v1.locals.lookup sRb = some (.val (.word (BitVec.ofNat 64 r))) := by lk [v1]; exact lr
    have hG1 : ∃ w, v1.locals.lookup sG = some (.val (.word w)) := by lk [v1]; exact hG
    have hwd1 : ∀ x ∈ tokXs, ∃ w, v1.locals.lookup x = some (.val (.word w)) := by
      intro x hx
      by_cases e : x = sC
      · subst e; exact ⟨_, lc1⟩
      · rw [show v1.locals.lookup x = v.locals.lookup x from lookup_setVar_other _ _ e]; exact hwd x hx
    refine lo_iteB (ev_and v1 (ev_ge v1 sC _ 32 (by omega) (by decide) lc1) (ev_and v1
      (ev_lt v1 sC _ 128 (by omega) (by decide) lc1) (ev_and v1 (ev_ne v1 sC _ 34 (by omega) (by decide) lc1)
        (ev_ne v1 sC _ 92 (by omega) (by decide) lc1)))) (fun hp => ?_) (fun _ => ?_)
    · exact lo_mono (lo_widen (fastP_spec v1 bs i0 kk j out r hk hroom hw hj hr hrk lK1 le1 lo1 lr1 lc1 hp)
        (by decide)) (fun _ h => h)
    refine lo_iteB (ev_eq v1 sC _ 34 (by omega) (by decide) lc1) (fun _ => ?_) (fun _ => ?_)
    · refine lo_assign sG _ 0 (evn_const _ 0 (by decide)) (by decide) hG1 ?_
      exact ⟨j, out, r, hw, hj, by lk; exact le1, by lk; exact lo1, by lk; exact lr1, hr, hrk⟩
    refine lo_seq (lo_mono (lo_widen (lo_frame (tokP_spec v1 A bs j hbv hroom hj lb1 ln1 le1 hwd1)) (by decide))
      (fun u1 ⟨ht, hf⟩ => ?_))
    have hk6 := tokL_uk bs j
    refine lo_iteN (evn_var u1 sUK _ (by omega) ht.1) (fun h0 => ?_) (fun h0 => ?_)
    · refine lo_mono (lo_widen (updP_spec u1 bs i0 kk j out r hk hroom hw hj hr hrk
        (by rw [hf _ (by decide)]; exact lK1) (by rw [hf _ (by decide)]; exact le1)
        (by rw [hf _ (by decide)]; exact lo1) (by rw [hf _ (by decide)]; exact lr1) ht h0) (by decide)) (fun _ h => h)
    · refine lo_assign sG _ 0 (evn_const _ 0 (by decide)) (by decide) (by rw [hf _ (by decide)]; exact hG1) ?_
      exact ⟨j, out, r, hw, hj, by lk; rw [hf _ (by decide)]; exact le1, by lk; rw [hf _ (by decide)]; exact lo1,
        by lk; rw [hf _ (by decide)]; exact lr1, hr, hrk⟩
  obtain ⟨u', e, m, d, c, g, b, l, wd, hd, -⟩ := L
  refine ⟨u', e, m.trans m0, d.trans d0, c.trans c0, g.trans g0, b.trans b0,
    by rw [l _ (by decide)]; exact lb, by rw [l _ (by decide)]; exact ln, by rw [l _ (by decide)]; exact lK, hk,
    fun x hx => wd x (hwd x hx), wd _ hG, by rw [l _ (by decide)]; exact hY, hd⟩

theorem dLoop_spec (t : PanSemStateFiniteExact 64 σ) (A : BitVec 64) (bs : List UInt8) (i0 kk : Nat)
    (hroom : bs.length + 8 < 2 ^ 64) (hb : BytesAt t A bs) (u : PanSemStateFiniteExact 64 σ)
    (hu : DI t A bs i0 kk u) :
    Stop (evaluateHOLFiniteState u dLoop).1 ∨ ((evaluateHOLFiniteState u dLoop).1 = none ∧
      DI t A bs i0 kk (evaluateHOLFiniteState u dLoop).2) := by
  refine while_stop (vv sG) dBody (DI t A bs i0 kk) (DI t A bs i0 kk) (fun u hu => ?_) u hu
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨wg, lg⟩, -⟩ := id hu
  refine ⟨wg, by simp [evalHOLFinite, vv, evalHOLExact, lg], fun _ => hu, fun _ _ => ?_⟩
  obtain ⟨u', e, hu'⟩ := d_step t A bs i0 kk hroom hb u hu
  rw [e]; exact Or.inr ⟨rfl, hu'⟩

end

end ConPanqueque.Scan
