import ConPanqueque.T.Big.Mul
import ConPanqueque.T.Big.SqrMath
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# Squaring in `bigMul`

`bigMul(x, x)` (both operands the same block, as in `bigPow`) runs `sqrCore`: the lower triangle (rows of
`mulInner` with the multiplicand `x % B^i` at column `i`), the doubling, the diagonal, then the canonical length
(`TrimDown`). The arithmetic is in `T/Big/SqrMath.lean`.
-/

namespace ConPanqueque.T.Big.SqrM

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Big
open ConPanqueque.V.Enc

section
variable {σ : Type}

/-- A row's environment at column `j`: base `P`, digit `u`, multiplicand `y` at column `o`. -/
def sqGin (Γr : Env) (C : Ctx) (od ob P u y o j : Nat) : Env :=
  (mJ, BitVec.ofNat 64 j) :: (mQr, cellA C (od + 1 + o + j)) :: (mQb, cellA C (ob + 1 + j)) ::
    (mC, BitVec.ofNat 64 (crg P u y o j)) :: Γr

theorem step_rowInner {C : Ctx} (hok : CtxOK C) {s : AState} {Γr : Env} {D : List MlS} (P u y o ly N : Nat)
    (B0 : List (BitVec 64)) (od ob : Nat) (hu : u < B)
    (hdig : ∀ j, j < ly → B0[ob + 1 + j]? = some (BitVec.ofNat 64 (dg y j)))
    (hlb : ob + 1 + ly ≤ od + 1)
    (hN : o + ly < N) (hdst : od + 1 + N ≤ B0.length) (h61 : ly < 2 ^ 61)
    (hD : ∀ z ∈ mulTemps, z ∈ D) (hD2 : mV ∈ D ∧ mR ∈ D ∧ mC ∈ D ∧ mQb ∈ D ∧ mQr ∈ D ∧ mJ ∈ D)
    (hLb : Γr.get mLb = some (BitVec.ofNat 64 ly))
    (hU : Γr.get mU = some (BitVec.ofNat 64 u))
    (hn : ∀ z ∈ mulTemps, Γr.get z = none) (hnV : Γr.get mV = none) (hnR : Γr.get mR = none) :
    Step (Inv (σ := σ) (ctxH C (setR B0 (od + 1) (Rg P u y o N 0))) s (sqGin Γr C od ob P u y o 0) [] D) mulInner
      (Inv (ctxH C (setR B0 (od + 1) (Rg P u y o N ly))) s (sqGin Γr C od ob P u y o ly) [] D) := by
  obtain ⟨dv, dr, dc, dqb, dqr, dj⟩ := hD2
  refine step_forI (σ := σ) (D := D) (M := []) _ _ ly
    (fun j => ctxH C (setR B0 (od + 1) (Rg P u y o N j))) (sqGin Γr C od ob P u y o)
    (fun j hj => ⟨if Flapjack.Compiler.Encoders.Asm.wordCmpHOL .lower (BitVec.ofNat 64 j)
      (BitVec.ofNat 64 ly) then 1 else 0, by simp [sev, sqGin, Env.get, hLb], ?_⟩) (fun j hj => ?_)
  · have e := word_lt_iff j ly (by unfold B; omega) (by unfold B; omega)
    by_cases h' : j < ly
    · simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, e.mpr h', h']
    · have : ¬ BitVec.ofNat 64 j < BitVec.ofNat 64 ly := fun x => h' (e.mp x)
      simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, this, h']
  have hRl : (Rg P u y o N j).length = N := Sp_length _ _ _ _
  have hlen : od + 1 + (Rg P u y o N j).length ≤ B0.length := by rw [hRl]; omega
  -- y's digit, below the result
  have hyj : (setR B0 (od + 1) (Rg P u y o N j))[ob + 1 + j]? = some (BitVec.ofNat 64 (y / B ^ j % B)) := by
    rw [setR_get_lo _ _ _ _ (by omega) (by omega), hdig j hj]; rfl
  refine step_seq (step_heapLoadI' (C := ctxH C _) mV (vv mQb) (ob + 1 + j) _ hyj dv (by simp [sqGin]; rfl)) ?_
  have hrd : (setR B0 (od + 1) (Rg P u y o N j))[od + 1 + o + j]? = some (BitVec.ofNat 64 (dg P (o + j))) := by
    rw [show od + 1 + o + j = od + 1 + (o + j) by omega, setR_get_in _ _ _ _ hlen (by rw [hRl]; omega)]
    have := Rg_read P u y o N j (by omega)
    rw [List.getElem?_eq_getElem (by rw [hRl]; omega)] at this
    exact this
  refine step_seq (step_heapLoadI' (C := ctxH C _) mR (vv mQr) (od + 1 + o + j) _ hrd dr (by simp [sqGin]; rfl)) ?_
  have hdy := Nat.mod_lt (y / B ^ j) Bpos
  have hdr := Nat.mod_lt (P / B ^ (o + j)) Bpos
  have hcr := crg_lt P u y o j hu
  refine step_seq (step_mulacc u (y / B ^ j % B) (dg P (o + j)) (crg P u y o j) hu hdy hdr hcr
    (by simp [sqGin, hU]) (by simp) (by simp) (by simp [sqGin]) hD
    (fun z hz => by
      have h1 := hn z hz
      simp only [mulTemps, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simpa [sqGin] using h1)) ?_
  obtain ⟨ds, dc2⟩ := digit_stepG P u y o j
  rw [← ds, ← dc2]
  have hj1 : od + 1 + o + j < (ctxH C (setR B0 (od + 1) (Rg P u y o N j))).H.length := by
    show _ < (setR B0 (od + 1) (Rg P u y o N j)).length; rw [setR_length _ _ _ hlen]; omega
  refine step_seq (step_heapStoreI (ctxOK_H hok _) (vv mQr) (vv mLo3) _ hj1 (BitVec.ofNat 64 (dg (Tg P u y o (j + 1)) (o + j)))
    (by simp [sqGin]; rfl) (by simp)) ?_
  change Step (Inv (ctxH C ((setR B0 (od + 1) (Rg P u y o N j)).set (od + 1 + o + j) _)) s _ [] D) _ _
  rw [show od + 1 + o + j = od + 1 + (o + j) by omega, setR_set _ _ _ _ _ hlen (by rw [hRl]; omega),
    Rg_step P u y o N j]
  refine step_seq (step_assignI mC (vv mHi3) (BitVec.ofNat 64 (crg P u y o (j + 1))) dc (by simp)) ?_
  refine step_seq (step_assignI mQb _ (cellA C (ob + 1 + j + 1)) dqb (by simp [sev, sqGin]; exact cellA_add8 C _)) ?_
  refine step_seq (step_assignI mQr _ (cellA C (od + 1 + (o + j) + 1)) dqr
    (by simp [sev, sqGin]; rw [show od + 1 + o + j = od + 1 + (o + j) by omega]; exact cellA_add8 C _)) ?_
  refine step_mono (step_assignI mJ _ (BitVec.ofNat 64 (j + 1)) dj (by simp [sev, sqGin]; exact word_add1_eq j))
    (fun _ h => h) (fun t ht => inv_envMono ht (fun z v hz => ?_))
  simp only [sqGin, Env.get_cons] at hz ⊢
  by_cases e1 : z = mJ
  · subst e1; simp_all
  by_cases e2 : z = mQr
  · subst e2; simp_all [Nat.add_assoc]
  by_cases e3 : z = mQb
  · subst e3; simp_all [Nat.add_assoc]
  by_cases e4 : z = mC
  · subst e4; simp_all
  simp only [e1, e2, e3, e4, ite_false] at hz
  have f : ∀ w, Γr.get w = none → z ≠ w := fun w hw e => by subst e; rw [hw] at hz; simp at hz
  have hn' : ∀ w ∈ mulTemps, z ≠ w := fun w hw => f w (hn w hw)
  simp only [mulTemps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hn'
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g13, g14, g15, g16, g17, g18⟩ := hn'
  simp [e1, e2, e3, e4, f _ hnV, f _ hnR, g16, g18, hz]

/-- The cells holding all digits of `V`. -/
abbrev Dl (V N : Nat) : List (BitVec 64) := Sp V V 0 N

theorem sqr_outer {α : Type} {C : Ctx} (hok : CtxOK C) {s : AState} {Γ0 : Env} {D : List MlS} {rest : ProgHOL 64}
    {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (x N : Nat) (B0 : List (BitVec 64)) (od oa : Nat)
    (hba : BlkAt B0 oa (limbs x)) (hla : oa + 1 + (limbs x).length ≤ od + 1)
    (hN : N = (limbs x).length + (limbs x).length) (hdst : od + 1 + N ≤ B0.length) (h61 : N < 2 ^ 61)
    (hD : ∀ z ∈ mulTemps, z ∈ D)
    (hD2 : mU ∈ D ∧ mV ∈ D ∧ mR ∈ D ∧ mC ∈ D ∧ mQa ∈ D ∧ mQb ∈ D ∧ mQr ∈ D ∧ mQr0 ∈ D ∧ mJ ∈ D ∧ mI ∈ D ∧ mLb ∈ D)
    (hLa : Γ0.get mLa = some (BitVec.ofNat 64 (limbs x).length)) (hX : Γ0.get mX = some (cellA C oa))
    (hn : ∀ z ∈ mulTemps, Γ0.get z = none)
    (hn2 : Γ0.get mU = none ∧ Γ0.get mV = none ∧ Γ0.get mR = none ∧ Γ0.get mC = none ∧ Γ0.get mQb = none ∧
      Γ0.get mQr = none ∧ Γ0.get mJ = none ∧ Γ0.get mLb = none)
    (hr : SpecR (Inv (ctxH C (setR B0 (od + 1) (Dl (Lq x (limbs x).length) N))) s
      (mulGout Γ0 C od oa (limbs x).length) [] D) rest s m R) :
    SpecR (Inv (ctxH C (setR B0 (od + 1) (Dl (Lq x 0) N))) s (mulGout Γ0 C od oa 0) [] D) (.seq sqrOuter rest) s m R := by
  obtain ⟨du, dv, dr, dc, dqa, dqb, dqr, dqr0, dj, di, dlb⟩ := hD2
  obtain ⟨nu, nv, nr, nc, nqb, nqr, nj, nlb⟩ := hn2
  refine specR_forI (σ := σ) (D := D) (M := []) _ _ rest (limbs x).length
    (fun i => ctxH C (setR B0 (od + 1) (Dl (Lq x i) N))) (mulGout Γ0 C od oa)
    (fun i hi => ⟨if Flapjack.Compiler.Encoders.Asm.wordCmpHOL .lower (BitVec.ofNat 64 i)
      (BitVec.ofNat 64 (limbs x).length) then 1 else 0, by simp [sev, mulGout, Env.get, hLa], ?_⟩) (fun i hi => ?_) hr
  · have e := word_lt_iff i (limbs x).length (by unfold B; omega) (by unfold B; omega)
    by_cases h' : i < (limbs x).length
    · simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, e.mpr h', h']
    · have : ¬ BitVec.ofNat 64 i < BitVec.ofNat 64 (limbs x).length := fun x => h' (e.mp x)
      simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, this, h']
  have hlen0 : od + 1 + (Dl (Lq x i) N).length ≤ B0.length := by rw [Sp_length]; omega
  have hxi : (setR B0 (od + 1) (Dl (Lq x i) N))[oa + 1 + i]? = some (BitVec.ofNat 64 (dg x i)) := by
    rw [setR_get_lo _ _ _ _ (by omega) (by omega), hba.2 i (by simpa using hi)]
    simp [limbs_getElem x i hi]; rfl
  refine step_seq (step_heapLoadI' (C := ctxH C _) mU (vv mQa) (oa + 1 + i) _ hxi du (by simp [mulGout]; rfl)) ?_
  let Γr : Env := (mU, BitVec.ofNat 64 (dg x i)) :: mulGout Γ0 C od oa i
  have hdx := dg_lt x i
  have hyB : x % B ^ i < B ^ i := Nat.mod_lt _ (pow_pos' i)
  -- the row, or nothing for a zero limb: either way the cells are `Dl (Lq x (i + 1)) N`
  refine step_seq (Q := Inv (ctxH C (setR B0 (od + 1) (Dl (Lq x (i + 1)) N))) s Γr [] D)
    (step_ifM (vv mU) (BitVec.ofNat 64 (dg x i)) (by simp) (fun hw => ?_) (fun hw => ?_)) ?_
  · unfold sqrRowP
    let Γr2 : Env := (mLb, BitVec.ofNat 64 i) :: Γr
    refine step_seq (step_assignI mC (.const 0) (BitVec.ofNat 64 0) dc rfl) ?_
    refine step_seq (step_assignI mQb _ (cellA C (oa + 1 + 0)) dqb (by simp [sev, mulGout, hX]; exact cellA_add8 C _)) ?_
    refine step_seq (step_assignI mQr (vv mQr0) (cellA C (od + 1 + i + 0)) dqr (by simp [mulGout])) ?_
    refine step_seq (step_assignI mJ (.const 0) (BitVec.ofNat 64 0) dj rfl) ?_
    refine step_seq (step_assignI mLb (vv mI) (BitVec.ofNat 64 i) dlb (by simp [sev, mulGout])) ?_
    rw [show Dl (Lq x i) N = Rg (Lq x i) (dg x i) (x % B ^ i) i N 0 from (Rg_start _ _ _ _ _).symm]
    refine step_seq (step_mono (step_rowInner (C := C) (Γr := Γr2) hok (Lq x i) (dg x i) (x % B ^ i) i i N B0 od oa hdx
      (fun j hj => by
        rw [hba.2 j (by omega), dg_mod x i j hj]; simp [limbs_getElem x j (by omega)]; rfl)
      (by omega) (by omega) (by omega) (by omega) hD ⟨dv, dr, dc, dqb, dqr, dj⟩ (by simp [Γr2]) (by simp [Γr2, Γr])
      (fun z hz => by
        have h1 := hn z hz
        simp only [mulTemps, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simpa [Γr2, Γr, mulGout] using h1)
      (by simp [Γr2, Γr, mulGout, nv]) (by simp [Γr2, Γr, mulGout, nr]))
      (fun t ht => inv_envMono ht (fun z v hz => ?_)) (fun _ h => h)) ?_
    · simp only [sqGin, Γr2, Γr, mulGout, Env.get_cons, crg_zero] at hz ⊢
      by_cases e1 : z = mJ
      · subst e1; simpa using hz
      by_cases e2 : z = mQr
      · subst e2; simpa using hz
      by_cases e3 : z = mQb
      · subst e3; simpa using hz
      by_cases e4 : z = mC
      · subst e4; simpa using hz
      simp [e1, e2, e3, e4] at hz ⊢; exact hz
    have hlenL : od + 1 + (Rg (Lq x i) (dg x i) (x % B ^ i) i N i).length ≤ B0.length := by rw [Sp_length]; omega
    have hj1 : od + 1 + i + i < (ctxH C (setR B0 (od + 1) (Rg (Lq x i) (dg x i) (x % B ^ i) i N i))).H.length := by
      show _ < (setR B0 (od + 1) _).length; rw [setR_length _ _ _ hlenL]; omega
    refine step_mono (step_heapStoreI (ctxOK_H hok _) (vv mQr) (vv mC) _ hj1
      (BitVec.ofNat 64 (crg (Lq x i) (dg x i) (x % B ^ i) i i)) (by simp [sqGin]; rfl) (by simp [sqGin]))
      (fun _ h => h) (fun t ht => ?_)
    change Inv (ctxH C ((setR B0 (od + 1) (Rg (Lq x i) (dg x i) (x % B ^ i) i N i)).set (od + 1 + i + i) _))
      s _ [] D t at ht
    rw [show od + 1 + i + i = od + 1 + (i + i) by omega,
      setR_set _ _ _ _ _ hlenL (by rw [Sp_length]; omega),
      Rg_row (Lq x i) (dg x i) (x % B ^ i) i N i (Lq_lt x i) hyB hdx] at ht
    rw [Lq_succ, show dg x i * (x % B ^ i) * B ^ i = dg x i * (x % B ^ i) * B ^ i from rfl]
    refine inv_envMono ht (fun z v hz => ?_)
    simp only [sqGin, Γr2, Env.get_cons]
    by_cases e1 : z = mJ
    · subst e1; simp [Γr, mulGout, nj] at hz
    by_cases e2 : z = mQr
    · subst e2; simp [Γr, mulGout, nqr] at hz
    by_cases e3 : z = mQb
    · subst e3; simp [Γr, mulGout, nqb] at hz
    by_cases e4 : z = mC
    · subst e4; simp [Γr, mulGout, nc] at hz
    by_cases e5 : z = mLb
    · subst e5; simp [Γr, mulGout, nlb] at hz
    simp [e1, e2, e3, e4, e5]; exact hz
  · have h0 : dg x i = 0 := by
      have := congrArg BitVec.toNat hw
      simp only [BitVec.toNat_ofNat] at this
      rwa [Nat.mod_eq_of_lt hdx] at this
    refine step_skipM (fun t ht => ?_)
    rw [Lq_zero_row x i h0]; exact ht
  refine step_seq (step_assignI mQa _ (cellA C (oa + 1 + i + 1)) dqa (by simp [sev, Γr, mulGout]; exact cellA_add8 C _)) ?_
  refine step_seq (step_assignI mQr0 _ (cellA C (od + 1 + i + 1)) dqr0
    (by simp [sev, Γr, mulGout]; exact cellA_add8 C _)) ?_
  refine step_mono (step_assignI mI _ (BitVec.ofNat 64 (i + 1)) di (by simp [sev, Γr, mulGout]; exact word_add1_eq i))
    (fun _ h => h) (fun t ht => inv_envMono ht (fun z v hz => ?_))
  simp only [mulGout, Env.get_cons] at hz ⊢
  by_cases e1 : z = mI
  · subst e1; simp_all
  by_cases e2 : z = mQr0
  · subst e2; simp_all [Nat.add_assoc]
  by_cases e3 : z = mQa
  · subst e3; simp_all [Nat.add_assoc]
  simp only [e1, e2, e3, ite_false] at hz
  have f : ∀ w, Γ0.get w = none → z ≠ w := fun w hw e => by subst e; rw [hw] at hz; simp at hz
  simp [Γr, mulGout, e1, e2, e3, f _ nu, hz]

theorem cellA_add16 (C : Ctx) (k : Nat) : cellA C k + 16 = cellA C (k + 2) := by
  unfold cellA; rw [BitVec.add_assoc, show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl, BitVec.ofNat_add_ofNat]
  congr 2

theorem dbl_bv (d b : Nat) (hd : d < B) (hb : b < 2) :
    BitVec.ofNat 64 d + BitVec.ofNat 64 d + BitVec.ofNat 64 b = BitVec.ofNat 64 ((2 * d + b) % B) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hB : B = 18446744073709551616 := rfl
  rw [hB] at hd ⊢
  omega

theorem shr63_bv (d : Nat) (hd : d < B) :
    BitVec.ofNat 64 d >>> (63#64 : BitVec 64).toNat = BitVec.ofNat 64 (d / 2 ^ 63) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, show (63#64 : BitVec 64).toNat = 63 from rfl, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hB : B = 18446744073709551616 := rfl
  rw [hB] at hd
  rw [Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt (by omega)]

/-- The doubling's environment at cell `k`. -/
def dblG (Γ1 : Env) (C : Ctx) (od V k : Nat) : Env :=
  (mZi, BitVec.ofNat 64 k) :: (mQz, cellA C (od + 1 + k)) :: (mC, BitVec.ofNat 64 (Db V k)) :: Γ1

theorem sqr_dbl {α : Type} {C : Ctx} (hok : CtxOK C) {s : AState} {Γ1 : Env} {D : List MlS} {rest : ProgHOL 64}
    {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (V N : Nat) (B0 : List (BitVec 64)) (od : Nat)
    (hdst : od + 1 + N ≤ B0.length) (h61 : N < 2 ^ 61) (hD : mV ∈ D ∧ mC ∈ D ∧ mQz ∈ D ∧ mZi ∈ D)
    (hN : Γ1.get mN = some (BitVec.ofNat 64 N)) (hnV : Γ1.get mV = none)
    (hr : SpecR (Inv (ctxH C (setR B0 (od + 1) (Dl (2 * V) N))) s (dblG Γ1 C od V N) [] D) rest s m R) :
    SpecR (Inv (ctxH C (setR B0 (od + 1) (Dl V N))) s (dblG Γ1 C od V 0) [] D) (.seq sqrDbl rest) s m R := by
  obtain ⟨dv, dc, dq, di⟩ := hD
  have e0 : Dl V N = Sp (2 * V) V 0 N := Sp_congr _ _ _ _ _ _ (fun _ h _ => absurd h (Nat.not_lt_zero _)) (fun _ _ _ => rfl)
  have eN : Dl (2 * V) N = Sp (2 * V) V N N := by
    show Sp (2 * V) (2 * V) 0 N = _
    rw [Sp_self (2 * V) 0 N]
    exact Sp_congr _ _ _ _ _ _ (fun _ _ _ => rfl) (fun k h1 h2 => absurd h2 (by omega))
  rw [e0]; rw [eN] at hr
  refine specR_forI (σ := σ) (D := D) (M := []) _ _ rest N
    (fun k => ctxH C (setR B0 (od + 1) (Sp (2 * V) V k N))) (dblG Γ1 C od V)
    (fun k hk => ⟨if Flapjack.Compiler.Encoders.Asm.wordCmpHOL .lower (BitVec.ofNat 64 k) (BitVec.ofNat 64 N)
      then 1 else 0, by simp [sev, dblG, Env.get, hN], ?_⟩) (fun k hk => ?_) hr
  · have e := word_lt_iff k N (by unfold B; omega) (by unfold B; omega)
    by_cases h' : k < N
    · simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, e.mpr h', h']
    · have : ¬ BitVec.ofNat 64 k < BitVec.ofNat 64 N := fun x => h' (e.mp x)
      simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, this, h']
  have hRl : (Sp (2 * V) V k N).length = N := Sp_length _ _ _ _
  have hlen : od + 1 + (Sp (2 * V) V k N).length ≤ B0.length := by rw [hRl]; omega
  have hrd : (setR B0 (od + 1) (Sp (2 * V) V k N))[od + 1 + k]? = some (BitVec.ofNat 64 (dg V k)) := by
    rw [setR_get_in _ _ _ _ hlen (by rw [hRl]; omega)]
    have := Sp_read (2 * V) V k N k hk (Nat.le_refl _)
    rw [List.getElem?_eq_getElem (by rw [hRl]; omega)] at this
    exact this
  refine step_seq (step_heapLoadI' (C := ctxH C _) mV (vv mQz) (od + 1 + k) _ hrd dv (by simp [dblG]; rfl)) ?_
  have hdv := dg_lt V k
  have hdb := Db_lt V k
  obtain ⟨ds, dc2⟩ := dbl_step V k
  have hj1 : od + 1 + k < (ctxH C (setR B0 (od + 1) (Sp (2 * V) V k N))).H.length := by
    show _ < (setR B0 (od + 1) _).length; rw [setR_length _ _ _ hlen]; omega
  refine step_seq (step_heapStoreI (ctxOK_H hok _) (vv mQz) _ _ hj1 (BitVec.ofNat 64 (dg (2 * V) k))
    (by simp [dblG]; rfl) (by simp [sev, dblG]; rw [ds]; exact dbl_bv _ _ hdv hdb)) ?_
  change Step (Inv (ctxH C ((setR B0 (od + 1) (Sp (2 * V) V k N)).set (od + 1 + k) _)) s _ [] D) _ _
  rw [setR_set _ _ _ _ _ hlen (by rw [hRl]; omega), Sp_set _ _ _ _ _ (fun _ _ => rfl)]
  refine step_seq (step_assignI mC _ (BitVec.ofNat 64 (Db V (k + 1))) dc
    (by simp [sev]; rw [dc2, dbl_word _ _ hdv hdb]; exact shr63_bv _ hdv)) ?_
  refine step_seq (step_assignI mQz _ (cellA C (od + 1 + k + 1)) dq (by simp [sev, dblG]; exact cellA_add8 C _)) ?_
  refine step_mono (step_assignI mZi _ (BitVec.ofNat 64 (k + 1)) di (by simp [sev, dblG]; exact word_add1_eq k))
    (fun _ h => h) (fun t ht => inv_envMono ht (fun z v hz => ?_))
  simp only [dblG, Env.get_cons] at hz ⊢
  by_cases e1 : z = mZi
  · subst e1; simp_all
  by_cases e2 : z = mQz
  · subst e2; simp_all [Nat.add_assoc]
  by_cases e3 : z = mC
  · subst e3; simp_all
  by_cases e4 : z = mV
  · subst e4; simp [e1, e2, e3, hnV] at hz
  simp [e1, e2, e3, e4] at hz ⊢; exact hz

theorem sev_carryE (Γ : Env) (x y z : MlS) (a b c : BitVec 64) (hx : Γ.get x = some a) (hy : Γ.get y = some b)
    (hz : Γ.get z = some c) : sev Γ (carryE x y z) = some (MulBF.carryW a b c) := by
  simp [sev, carryE, hx, hy, hz]; rfl

/-- The diagonal's environment at limb `i`. -/
def diagG (Γ2 : Env) (C : Ctx) (od oa W x i : Nat) : Env :=
  (mI, BitVec.ofNat 64 i) :: (mQr, cellA C (od + 1 + (i + i))) :: (mQa, cellA C (oa + 1 + i)) ::
    (mC, BitVec.ofNat 64 (Cq W x i)) :: Γ2

theorem sqr_diag {α : Type} {C : Ctx} (hok : CtxOK C) {s : AState} {Γ2 : Env} {D : List MlS} {rest : ProgHOL 64}
    {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (W x N : Nat) (B0 : List (BitVec 64)) (od oa : Nat)
    (hba : BlkAt B0 oa (limbs x)) (hla : oa + 1 + (limbs x).length ≤ od + 1)
    (hN : N = (limbs x).length + (limbs x).length) (hdst : od + 1 + N ≤ B0.length) (h61 : N < 2 ^ 61)
    (hD : ∀ z ∈ mulTemps, z ∈ D) (hD2 : mU ∈ D ∧ mV ∈ D ∧ mR ∈ D ∧ mC ∈ D ∧ mQa ∈ D ∧ mQr ∈ D ∧ mI ∈ D)
    (hLa : Γ2.get mLa = some (BitVec.ofNat 64 (limbs x).length)) (hn : ∀ z ∈ mulTemps, Γ2.get z = none)
    (hn2 : Γ2.get mU = none ∧ Γ2.get mV = none ∧ Γ2.get mR = none)
    (hr : SpecR (Inv (ctxH C (setR B0 (od + 1) (Dl (W + Dq x (limbs x).length) N))) s
      (diagG Γ2 C od oa W x (limbs x).length) [] D) rest s m R) :
    SpecR (Inv (ctxH C (setR B0 (od + 1) (Dl W N))) s (diagG Γ2 C od oa W x 0) [] D) (.seq sqrDiag rest) s m R := by
  obtain ⟨du, dv, dr, dc, dqa, dqr, di⟩ := hD2
  obtain ⟨nu, nv, nr⟩ := hn2
  have e0 : Dl W N = Sp (W + Dq x 0) W (0 + 0) N := rfl
  have eN : Dl (W + Dq x (limbs x).length) N = Sp (W + Dq x (limbs x).length) W ((limbs x).length + (limbs x).length) N := by
    show Sp _ _ 0 N = _
    rw [Sp_self _ 0 ((limbs x).length + (limbs x).length)]
    exact Sp_congr _ _ _ _ _ _ (fun _ _ _ => rfl) (fun k h1 h2 => absurd h2 (by omega))
  rw [e0]; rw [eN] at hr
  refine specR_forI (σ := σ) (D := D) (M := []) _ _ rest (limbs x).length
    (fun i => ctxH C (setR B0 (od + 1) (Sp (W + Dq x i) W (i + i) N))) (diagG Γ2 C od oa W x)
    (fun i hi => ⟨if Flapjack.Compiler.Encoders.Asm.wordCmpHOL .lower (BitVec.ofNat 64 i)
      (BitVec.ofNat 64 (limbs x).length) then 1 else 0, by simp [sev, diagG, Env.get, hLa], ?_⟩) (fun i hi => ?_) hr
  · have e := word_lt_iff i (limbs x).length (by unfold B; omega) (by unfold B; omega)
    by_cases h' : i < (limbs x).length
    · simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, e.mpr h', h']
    · have : ¬ BitVec.ofNat 64 i < BitVec.ofNat 64 (limbs x).length := fun x => h' (e.mp x)
      simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, this, h']
  have hRl : ∀ A m, (Sp A W m N).length = N := fun _ _ => Sp_length _ _ _ _
  have hlen : ∀ A m, od + 1 + (Sp A W m N).length ≤ B0.length := fun A m => by rw [hRl]; omega
  have hxi : (setR B0 (od + 1) (Sp (W + Dq x i) W (i + i) N))[oa + 1 + i]? = some (BitVec.ofNat 64 (dg x i)) := by
    rw [setR_get_lo _ _ _ _ (by omega) (by omega), hba.2 i (by simpa using hi)]
    simp [limbs_getElem x i hi]; rfl
  refine step_seq (step_heapLoadI' (C := ctxH C _) mU (vv mQa) (oa + 1 + i) _ hxi du (by simp [diagG]; rfl)) ?_
  refine step_seq (step_assignI mV (vv mU) (BitVec.ofNat 64 (dg x i)) dv (by simp [sev])) ?_
  have hr0 : (setR B0 (od + 1) (Sp (W + Dq x i) W (i + i) N))[od + 1 + (i + i)]? = some (BitVec.ofNat 64 (dg W (i + i))) := by
    rw [setR_get_in _ _ _ _ (hlen _ _) (by rw [hRl]; omega)]
    have := Sp_read (W + Dq x i) W (i + i) N (i + i) (by omega) (Nat.le_refl _)
    rw [List.getElem?_eq_getElem (by rw [hRl]; omega)] at this
    exact this
  refine step_seq (step_heapLoadI' (C := ctxH C _) mR (vv mQr) (od + 1 + (i + i)) _ hr0 dr (by simp [diagG]; rfl)) ?_
  have hdx := dg_lt x i
  have hdw := dg_lt W (i + i)
  have hcq := Cq_lt W x i
  refine step_seq (step_mulacc (dg x i) (dg x i) (dg W (i + i)) (Cq W x i) hdx hdx hdw
    (by have : (2 : Nat) ≤ B := by decide
        omega)
    (by simp) (by simp) (by simp) (by simp [diagG]) hD
    (fun z hz => by
      have h1 := hn z hz
      simp only [mulTemps, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simpa [diagG] using h1)) ?_
  generalize ht : dg x i * dg x i + dg W (i + i) + Cq W x i = t
  obtain ⟨d1, d2, d3⟩ := diag_step W x i (dg x i) t rfl ht.symm
  have htB : t / B < B := by
    have := Nat.mul_le_mul (show dg x i ≤ B - 1 by omega) (show dg x i ≤ B - 1 by omega)
    have hB : B = 18446744073709551616 := rfl
    rw [hB] at this hdw ⊢
    rw [← ht]; omega
  -- `r[2i] := lo`
  have hj1 : od + 1 + (i + i) < (ctxH C (setR B0 (od + 1) (Sp (W + Dq x i) W (i + i) N))).H.length := by
    show _ < (setR B0 (od + 1) _).length; rw [setR_length _ _ _ (hlen _ _)]; omega
  refine step_seq (step_heapStoreI (ctxOK_H hok _) (vv mQr) (vv mLo3) _ hj1 (BitVec.ofNat 64 (dg (W + Dq x (i + 1)) (i + i)))
    (by simp [diagG]; rfl) (by simp; rw [d1])) ?_
  change Step (Inv (ctxH C ((setR B0 (od + 1) (Sp (W + Dq x i) W (i + i) N)).set (od + 1 + (i + i)) _)) s _ [] D) _ _
  rw [setR_set _ _ _ _ _ (hlen _ _) (by rw [hRl]; omega), Sp_set _ _ _ _ _ (fun k hk => diag_low W x i k hk)]
  -- `r[2i + 1] += hi` with the carry out
  have hr1 : (setR B0 (od + 1) (Sp (W + Dq x (i + 1)) W (i + i + 1) N))[od + 1 + (i + i + 1)]? =
      some (BitVec.ofNat 64 (dg W (i + i + 1))) := by
    rw [setR_get_in _ _ _ _ (hlen _ _) (by rw [hRl]; omega)]
    have := Sp_read (W + Dq x (i + 1)) W (i + i + 1) N (i + i + 1) (by omega) (Nat.le_refl _)
    rw [List.getElem?_eq_getElem (by rw [hRl]; omega)] at this
    exact this
  have hqr8 : ∀ Γ : Env, Γ.get mQr = some (cellA C (od + 1 + (i + i))) →
      sev Γ (.op .add [vv mQr, .const 8]) = some (cellA C (od + 1 + (i + i + 1))) := fun Γ h => by
    simp [sev, h]; exact cellA_add8 C _
  refine step_seq (step_heapLoadI' (C := ctxH C _) mR _ (od + 1 + (i + i + 1)) _ hr1 dr (hqr8 _ (by simp [diagG]))) ?_
  have hr1l := dg_lt W (i + i + 1)
  refine step_seq (step_assignI mV (.op .add [vv mR, vv mHi3])
    (BitVec.ofNat 64 (dg W (i + i + 1)) + BitVec.ofNat 64 (t / B)) dv (by simp [sev])) ?_
  have hcw : MulBF.carryW (BitVec.ofNat 64 (dg W (i + i + 1))) (BitVec.ofNat 64 (t / B))
      (BitVec.ofNat 64 (dg W (i + i + 1)) + BitVec.ofNat 64 (t / B)) = BitVec.ofNat 64 (Cq W x (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [MulBF.carryW_toNat, d3, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (2 : Nat) ^ 64 = 18446744073709551616 from rfl]
    have hB : B = 18446744073709551616 := rfl
    rw [hB] at hr1l htB ⊢
    rw [Nat.mod_eq_of_lt hr1l, Nat.mod_eq_of_lt htB]
    have : (dg W (i + i + 1) + t / 18446744073709551616) / 18446744073709551616 < 2 := by omega
    rw [Nat.mod_eq_of_lt (by omega)]
  refine step_seq (step_assignI mC _ (BitVec.ofNat 64 (Cq W x (i + 1))) dc
    (by rw [sev_carryE _ mR mHi3 mV (BitVec.ofNat 64 (dg W (i + i + 1))) (BitVec.ofNat 64 (t / B))
      (BitVec.ofNat 64 (dg W (i + i + 1)) + BitVec.ofNat 64 (t / B)) (by simp) (by simp) (by simp), hcw])) ?_
  have hj2 : od + 1 + (i + i + 1) < (ctxH C (setR B0 (od + 1) (Sp (W + Dq x (i + 1)) W (i + i + 1) N))).H.length := by
    show _ < (setR B0 (od + 1) _).length; rw [setR_length _ _ _ (hlen _ _)]; omega
  have hsum : BitVec.ofNat 64 (dg W (i + i + 1)) + BitVec.ofNat 64 (t / B) =
      BitVec.ofNat 64 (dg (W + Dq x (i + 1)) (i + i + 1)) := by
    rw [d2, BitVec.ofNat_add_ofNat]; apply BitVec.eq_of_toNat_eq; simp
  refine step_seq (step_heapStoreI (ctxOK_H hok _) _ (vv mV) _ hj2 (BitVec.ofNat 64 (dg (W + Dq x (i + 1)) (i + i + 1)))
    (hqr8 _ (by simp [diagG])) (by simp; exact hsum)) ?_
  change Step (Inv (ctxH C ((setR B0 (od + 1) (Sp (W + Dq x (i + 1)) W (i + i + 1) N)).set (od + 1 + (i + i + 1)) _))
    s _ [] D) _ _
  rw [setR_set _ _ _ _ _ (hlen _ _) (by rw [hRl]; omega), Sp_set _ _ _ _ _ (fun _ _ => rfl),
    show i + i + 1 + 1 = (i + 1) + (i + 1) by omega]
  refine step_seq (step_assignI mQa _ (cellA C (oa + 1 + i + 1)) dqa (by simp [sev, diagG]; exact cellA_add8 C _)) ?_
  refine step_seq (step_assignI mQr _ (cellA C (od + 1 + ((i + 1) + (i + 1)))) dqr
    (by simp [sev, diagG]; rw [show od + 1 + (i + 1 + (i + 1)) = od + 1 + (i + i) + 2 by omega]
        exact cellA_add16 C _)) ?_
  refine step_mono (step_assignI mI _ (BitVec.ofNat 64 (i + 1)) di (by simp [sev, diagG]; exact word_add1_eq i))
    (fun _ h => h) (fun t ht => inv_envMono ht (fun z v hz => ?_))
  simp only [diagG, Env.get_cons] at hz ⊢
  by_cases e1 : z = mI
  · subst e1; simp_all
  by_cases e2 : z = mQr
  · subst e2; simp_all
  by_cases e3 : z = mQa
  · subst e3; simp_all [Nat.add_assoc]
  by_cases e4 : z = mC
  · subst e4; simp_all
  simp only [e1, e2, e3, e4, ite_false] at hz
  have f : ∀ w, Γ2.get w = none → z ≠ w := fun w hw e => by subst e; rw [hw] at hz; simp at hz
  have hn' : ∀ w ∈ mulTemps, z ≠ w := fun w hw => f w (hn w hw)
  simp only [mulTemps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hn'
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g13, g14, g15, g16, g17, g18⟩ := hn'
  simp [e1, e2, e3, e4, f _ nu, f _ nv, f _ nr, g16, g18, hz]

theorem Cq_zero (W x : Nat) : Cq W x 0 = 0 := by simp [Cq, Dq, Nat.mod_one]

theorem sqrCore_spec (C : Ctx) (hok : CtxOK C) (s : AState) (x : Nat) (oa : Nat)
    (hba : BlkAt C.H oa (limbs x)) (h59 : (limbs x).length + (limbs x).length < 2 ^ 59) :
    SpecR (σ := σ) (Inv C s (ctxEnv C ++ mulParams.zip [cellA C oa, cellA C oa]) [] (ctxLocals ++ mulLocals))
      (sqrCore C) s (pure (x * x) : AM Nat) (PostH C s) := by
  unfold sqrCore
  have hla0 : C.H[oa]? = some (BitVec.ofNat 64 (limbs x).length) := by simpa using hba.1
  refine UD.specR_heapLoadI' mLa (vv mX) oa _ hla0 (by decide) (by simp +decide [Env.get, mulParams, ctxEnv]) ?_
  generalize hN : (limbs x).length + (limbs x).length = N at h59
  refine specR_assignI mN _ (BitVec.ofNat 64 N) (by decide) (by simp [sev]; rw [BitVec.ofNat_add_ofNat, hN]) ?_
  refine specR_allocI mO (.panop .mul [.op .add [vv mN, .const 2], .const 8]) (N + 2) (by omega)
    (by decide) (fun v => by
      simp [sev, Env.get]
      rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, BitVec.ofNat_add_ofNat]; exact CV.mul8_eq _)
    (fun H' wsN hpre hwl hcap => ?_)
  have hbl := blkAt_len hba
  have hpl := hpre.length_le
  let B0 := H' ++ wsN
  have hB0 : B0.length = H'.length + (N + 2) := by simp [B0, hwl]
  have hba' : BlkAt B0 oa (limbs x) := blkAt_mono hba (hpre.trans (List.prefix_append _ _))
  refine specR_assignI mQz _ (cellA C (H'.length + 1 + 0)) (by decide) (by simp [sev]; exact cellA_add8 C _) ?_
  refine specR_assignI mZi (.const 0) (BitVec.ofNat 64 0) (by decide) rfl ?_
  let Γ0 : Env := [(mN, BitVec.ofNat 64 N), (mO, cellA C H'.length), (mLa, BitVec.ofNat 64 (limbs x).length),
    (mX, cellA C oa), (mY, cellA C oa)]
  refine specR_envWeak (Γb := mulGz Γ0 C H'.length 0) (fun z v hz => ?_) ?_
  · simp only [mulGz, Γ0, Env.get_cons] at hz ⊢
    by_cases e1 : z = mZi
    · subst e1; simpa using hz
    by_cases e2 : z = mQz
    · subst e2; simpa using hz
    by_cases e3 : z = mN
    · subst e3; simpa using hz
    by_cases e4 : z = mO
    · subst e4; simpa using hz
    by_cases e5 : z = mLa
    · subst e5; simpa using hz
    by_cases e7 : z = mX
    · subst e7; simp at hz; subst hz; simp +decide [Env.get, mulParams, ctxEnv]
    by_cases e8 : z = mY
    · subst e8; simp at hz; subst hz; simp +decide [Env.get, mulParams, ctxEnv]
    simp [e1, e2, e3, e4, e5, e7, e8, Env.get] at hz
  refine mul_zero hok N B0 H'.length (by rw [hB0]; omega) (by omega) (by decide) (by simp [mulGz, Γ0]) ?_
  have ez := fillI_eq_setR B0 (List.replicate N (0 : BitVec 64)) (H'.length + 1) (by simp; rw [hB0]; omega)
  rw [List.length_replicate] at ez
  rw [ez, ← Sp_zero N, show Sp 0 0 0 N = Dl (Lq x 0) N from rfl]
  refine specR_assignI mQa _ (cellA C (oa + 1 + 0)) (by decide) (by simp [sev, mulGz, Γ0]; exact cellA_add8 C _) ?_
  refine specR_assignI mQr0 _ (cellA C (H'.length + 1 + 0)) (by decide) (by simp [sev, mulGz, Γ0]; exact cellA_add8 C _) ?_
  refine specR_assignI mI (.const 0) (BitVec.ofNat 64 0) (by decide) rfl ?_
  refine specR_envWeak (Γb := mulGout Γ0 C H'.length oa 0) (fun z v hz => ?_) ?_
  · simp only [mulGout, mulGz, Env.get_cons] at hz ⊢
    by_cases e1 : z = mI
    · subst e1; simpa using hz
    by_cases e2 : z = mQr0
    · subst e2; simpa using hz
    by_cases e3 : z = mQa
    · subst e3; simpa using hz
    have f1 : z ≠ mZi := by intro e; subst e; simp [Γ0, Env.get] at hz
    have f2 : z ≠ mQz := by intro e; subst e; simp [Γ0, Env.get] at hz
    simp [e1, e2, e3, f1, f2] at hz ⊢; exact hz
  refine sqr_outer hok x N B0 H'.length oa hba' (by omega) hN.symm (by rw [hB0]; omega) (by omega)
    (by decide) (by decide) (by simp [Γ0]) (by simp [Γ0])
    (fun z hz => by
      simp only [mulTemps, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Γ0, Env.get])
    (by simp [Γ0, Env.get]) ?_
  -- the doubling
  generalize hV : Lq x (limbs x).length = V
  refine specR_assignI mQz _ (cellA C (H'.length + 1 + 0)) (by decide)
    (by simp [sev, mulGout, Γ0]; exact cellA_add8 C _) ?_
  refine specR_assignI mZi (.const 0) (BitVec.ofNat 64 0) (by decide) rfl ?_
  refine specR_assignI mC (.const 0) (BitVec.ofNat 64 0) (by decide) rfl ?_
  refine specR_envWeak (Γb := dblG Γ0 C H'.length V 0) (fun z v hz => ?_) ?_
  · simp only [dblG, mulGout, Env.get_cons, Db_zero] at hz ⊢
    by_cases e1 : z = mZi
    · subst e1; simpa using hz
    by_cases e2 : z = mQz
    · subst e2; simpa using hz
    by_cases e3 : z = mC
    · subst e3; simpa using hz
    have f1 : z ≠ mI := by intro e; subst e; simp [Γ0, Env.get] at hz
    have f2 : z ≠ mQr0 := by intro e; subst e; simp [Γ0, Env.get] at hz
    have f3 : z ≠ mQa := by intro e; subst e; simp [Γ0, Env.get] at hz
    simp [e1, e2, e3, f1, f2, f3] at hz ⊢; exact hz
  refine sqr_dbl hok V N B0 H'.length (by rw [hB0]; omega) (by omega) (by decide) (by simp [Γ0]) (by simp [Γ0, Env.get]) ?_
  -- the diagonal
  refine specR_assignI mQa _ (cellA C (oa + 1 + 0)) (by decide) (by simp [sev, dblG, Γ0]; exact cellA_add8 C _) ?_
  refine specR_assignI mQr _ (cellA C (H'.length + 1 + (0 + 0))) (by decide)
    (by simp [sev, dblG, Γ0]; exact cellA_add8 C _) ?_
  refine specR_assignI mI (.const 0) (BitVec.ofNat 64 0) (by decide) rfl ?_
  refine specR_assignI mC (.const 0) (BitVec.ofNat 64 0) (by decide) rfl ?_
  refine specR_envWeak (Γb := diagG Γ0 C H'.length oa (2 * V) x 0) (fun z v hz => ?_) ?_
  · simp only [diagG, dblG, Env.get_cons, Cq_zero] at hz ⊢
    by_cases e1 : z = mI
    · subst e1; simpa using hz
    by_cases e2 : z = mQr
    · subst e2; simpa using hz
    by_cases e3 : z = mQa
    · subst e3; simpa using hz
    by_cases e4 : z = mC
    · subst e4; simpa using hz
    have f1 : z ≠ mZi := by intro e; subst e; simp [Γ0, Env.get] at hz
    have f2 : z ≠ mQz := by intro e; subst e; simp [Γ0, Env.get] at hz
    simp [e1, e2, e3, e4, f1, f2] at hz ⊢; exact hz
  refine sqr_diag hok (2 * V) x N B0 H'.length oa hba' (by omega) hN.symm (by rw [hB0]; omega) (by omega)
    (by decide) (by decide) (by simp [Γ0])
    (fun z hz => by
      simp only [mulTemps, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Γ0, Env.get])
    (by simp [Γ0, Env.get]) ?_
  rw [← hV, ← sq_full x]
  let Bf := setR B0 (H'.length + 1) (Dl (x * x) N)
  have hlenR : H'.length + 1 + (Dl (x * x) N).length ≤ B0.length := by rw [Sp_length, hB0]; omega
  have hWf : ∀ k, k < N → Bf[H'.length + 1 + k]? = some (BitVec.ofNat 64 (x * x / B ^ k % B)) := by
    intro k hk
    rw [setR_get_in _ _ _ _ hlenR (by rw [Sp_length]; exact hk)]
    have := Sp_read (x * x) (x * x) 0 N k hk (Nat.zero_le _)
    rw [List.getElem?_eq_getElem (by rw [Sp_length]; exact hk)] at this
    exact this
  have hxB : x < B ^ (limbs x).length := (limbs_length_lt_iff x _).mp (Nat.le_refl _)
  have hxy : x * x < B ^ N := hN ▸ prod_lt x x _ _ hxB hxB
  have hlf : Bf.length = B0.length := setR_length _ _ _ hlenR
  exact TrimDown.trim_ret hok mL mK mR mO (vv mN) Bf (x * x) N H'.length
    (setR_prefix (hpre.trans (List.prefix_append _ _)) (by omega)) hpl (by rw [hlf, hB0]; omega) hWf hxy (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [diagG, Γ0]) (by simp [diagG, Γ0, sev])

theorem blk_same {H : List (BitVec 64)} {o : Nat} {xs ys : List (BitVec 64)} (hx : BlkAt H o xs) (hy : BlkAt H o ys)
    (hxl : xs.length < 2 ^ 64) (hyl : ys.length < 2 ^ 64) : xs = ys := by
  have hl : xs.length = ys.length := by
    have := hx.1.symm.trans hy.1
    simp only [Option.some.injEq] at this
    have := congrArg BitVec.toNat this
    simp only [BitVec.toNat_ofNat] at this
    rwa [Nat.mod_eq_of_lt hxl, Nat.mod_eq_of_lt hyl] at this
  apply List.ext_getElem hl
  intro i h1 h2
  have := (hx.2 i h1).symm.trans (hy.2 i h2)
  simpa using this

theorem cellA_injS (C : Ctx) (hok : CtxOK C) {o1 o2 : Nat} (h1 : o1 < C.HN) (h2 : o2 < C.HN)
    (e : cellA C o1 = cellA C o2) : o1 = o2 := by
  have hlay := hok.heapLay
  have hhi := hok.heapHigh
  have := congrArg BitVec.toNat e; simp [cellA, BitVec.toNat_add] at this; omega

end

end ConPanqueque.T.Big.SqrM

namespace ConPanqueque.T.Big

open ConPanqueque.T ConPanqueque.T.Ex
open ConPanqueque.V.Enc

section
variable {σ : Type}

theorem mul_spec (C : Ctx) (hok : CtxOK C) (s : AState) (x y : Nat) (oa ob : Nat)
    (hba : BlkAt C.H oa (limbs x)) (hbb : BlkAt C.H ob (limbs y))
    (h59 : (limbs x).length + (limbs y).length < 2 ^ 59) :
    SpecR (σ := σ) (Pre C s (mulParams.zip [cellA C oa, cellA C ob])) (mulBody C) s (pure (x * y) : AM Nat)
      (PostH C s) := by
  refine specR_prologue (postH_locals C s) (mul_none C _) ?_
  refine specR_atEntry fun t ht => ?_
  obtain ⟨H', hp, ha⟩ := ht.sr.heap
  have hla := blkAt_len hba
  have hlb := blkAt_len hbb
  have hHN := ha.len
  have hpl := hp.length_le
  by_cases he : oa = ob
  · subst he
    have hxy : x = y := limbs_inj (SqrM.blk_same hba hbb (by omega) (by omega))
    subst hxy
    refine specR_ifI _ 1 (by simp [sev, Env.get, mulParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => SqrM.sqrCore_spec C hok s x oa hba h59) (fun h => absurd h (by decide))
  · have hne : cellA C oa ≠ cellA C ob := fun e => he (SqrM.cellA_injS C hok (by omega) (by omega) e)
    refine specR_ifI _ 0 (by simp [sev, Env.get, mulParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hne])
      (fun h => absurd rfl h) (fun _ => mulCore_spec C hok s x y oa ob hba hbb h59)

end

end ConPanqueque.T.Big
