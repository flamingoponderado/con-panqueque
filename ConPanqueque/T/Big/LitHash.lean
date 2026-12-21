import ConPanqueque.T.Big.Pow
import ConPanqueque.T.Big.CopyHash
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V ConPanqueque.Hash
open ConRon.Arena

/-!
# A literal's limbs copied and hashed by a function of their own

`litHash(x)`: `x` holds the block `[|limbs n|, limbs n…]`. A fresh block gets `[nh, fwh, 0, limbs n…]`: the
key `0 :: limbs n` from cell 2 on, its limbs copied by `copyHashLoop`, which folds them into the literal's hash
`nh` and the key hash's fold `fwh` on the way. The loop's few words stay in registers in this small function;
inside `litBlk` (the probe and the insert are inlined there) they lived on the stack.
-/

namespace ConPanqueque.T.Big.LitHash

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Big
open ConPanqueque.V.Enc

def fLitHash := ofString "litHash"
def lhX := ofString "lhx"
/-- `litBlk`'s local for the block `litHash` answers. -/
def lhR := ofString "lhr"

def lhLocals : List MlS := [lNn, lEn, lSrc, lDst, lCi, lCz, lCn, lFw, lNh, MixK.lCzm]
def lhParams : List MlS := [lhX]

def lhCore (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local lNn (.load .one (vv lhX)))
  (.seq (.assign .local lEn (.op .add [vv lNn, .const 3]))
  (allocP C lKb (.panop .mul [vv lEn, .const 8])
  (.seq (.store (.op .add [vv lKb, .const 16]) (.const 0))
  (.seq (.assign .local lSrc (.op .add [vv lhX, .const 8]))
  (.seq (.assign .local lDst (.op .add [vv lKb, .const 24]))
  (.seq (.assign .local lCi (.const 0))
  (.seq (.assign .local lCn (vv lNn))
  (.seq (.assign .local lFw (.const 0))
  (.seq (.assign .local lNh (.const 0))
  (.seq copyHashLoop
  (.seq (.store (vv lKb) (vv lNh))
  (.seq (.store (.op .add [vv lKb, .const 8]) (vv lFw))
  (.return (vv lKb))))))))))))))

def lhBody (C : Ctx) : ProgHOL 64 := prologue lhLocals (lhCore C)

theorem lhBody_H (C : Ctx) (H : List (BitVec 64)) : lhBody (ctxH C H) = lhBody C := rfl

/-- The block `litHash` builds: the two hashes, then the key. -/
def lhBlk (n : Nat) : List (BitVec 64) := (foldW (natWords n)).toBitVec :: hashF (limbs n) :: 0 :: limbs n

section
variable {σ : Type}

/-- `litHash`'s answer: a fresh block `lhBlk n` above the caller's heap `H1`. -/
def PostLH (C : Ctx) (s : AState) (n : Nat) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H1 H2, C.H <+: H1 ∧ H1 <+: H2 ∧ w = cellA C H1.length ∧
    (∀ k, k < (limbs n).length + 3 → H2[H1.length + k]? = (lhBlk n)[k]?) ∧ s' = s ∧ SR (ctxH C H2) s st

theorem postLH_locals (C : Ctx) (s : AState) : ∀ (a : Nat) w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostLH C s a w s' st → PostLH C s a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H1, H2, h1, h2, h3, h4, h5, h6⟩ => ⟨H1, H2, h1, h2, h3, h4, h5, sr_of_eq h6 rfl rfl rfl rfl⟩

theorem cellA_addK (C : Ctx) (o k : Nat) : cellA C o + BitVec.ofNat 64 (8 * k) = cellA C (o + k) := by
  unfold cellA; rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega

theorem lh_spec (C : Ctx) (hok : CtxOK C) (s : AState) (n o : Nat) (hb : BlkAt C.H o (limbs n)) :
    SpecR (Pre (σ := σ) C s [(lhX, cellA C o)]) (lhBody C) s (pure n : AM Nat) (PostLH C s) := by
  refine specR_prologue (postLH_locals C s) (fun x hx => ?_) ?_
  · simp only [lhLocals, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have hbl := blkAt_len hb
  have hl0 : C.H[o]? = some (BitVec.ofNat 64 (limbs n).length) := by simpa using hb.1
  refine UD.specR_heapLoadI' lNn (vv lhX) o _ hl0 (by decide) (by simp +decide [Env.get, ctxEnv]) ?_
  refine specR_assignI lEn _ (BitVec.ofNat 64 ((limbs n).length + 3)) (by decide)
    (by simp [sev]; rw [show (3#64) = BitVec.ofNat 64 3 from rfl, BitVec.ofNat_add_ofNat]) ?_
  refine specR_atEntry fun t0 ht0 => ?_
  have hsm := blk_small hok ht0.sr hb
  generalize hL : (limbs n).length = len at hbl hl0 hsm
  refine specR_allocI lKb (.panop .mul [vv lEn, .const 8]) (len + 3) (by omega) (by decide)
    (fun v => by simp +decide [sev, Env.get]; exact CV.mul8_eq _) (fun H' ws hpre hwl hcap => ?_)
  have hpl := hpre.length_le
  have hj : H'.length + 2 < (ctxH C (H' ++ ws)).H.length := by show _ < (H' ++ ws).length; simp; omega
  refine specR_heapStoreI (ctxOK_H hok _) (.op .add [vv lKb, .const 16]) (.const 0) _ hj 0
    (by simp [sev]; exact cellA_addK C _ 2) rfl ?_
  let B0 := (H' ++ ws).set (H'.length + 2) 0
  have hB0 : B0.length = H'.length + (len + 3) := by simp [B0, hwl]
  refine specR_assignI lSrc _ (cellA C (o + 1 + 0)) (by decide)
    (by simp +decide [sev, Env.get, ctxEnv]; exact cellA_add8 C _) ?_
  refine specR_assignI lDst _ (cellA C (H'.length + 3 + 0)) (by decide)
    (by simp [sev]; exact cellA_addK C _ 3) ?_
  refine specR_assignI lCi (.const 0) (BitVec.ofNat 64 0) (by decide) rfl ?_
  refine specR_assignI lCn (vv lNn) (BitVec.ofNat 64 len) (by decide) (by simp +decide [sev, Env.get]) ?_
  refine specR_assignI lFw (.const 0) (0 : BitVec 64) (by decide) rfl ?_
  refine specR_assignI lNh (.const 0) (0 : BitVec 64) (by decide) rfl ?_
  let Γc : Env := [(lCn, BitVec.ofNat 64 len), (lKb, cellA C H'.length)]
  refine specR_envWeak (Γb := (lCi, BitVec.ofNat 64 0) :: (lDst, cellA C (H'.length + 3 + 0)) ::
    (lSrc, cellA C (o + 1 + 0)) :: (lFw, 0) :: (lNh, 0) :: Γc) (fun z v hz => ?_) ?_
  · simp only [Γc, Env.get_cons] at hz ⊢
    by_cases e10 : z = lFw
    · subst e10; simpa +decide using hz
    by_cases e11 : z = lNh
    · subst e11; simpa +decide using hz
    by_cases e1 : z = lCi
    · subst e1; simpa +decide using hz
    by_cases e2 : z = lDst
    · subst e2; simpa +decide using hz
    by_cases e3 : z = lSrc
    · subst e3; simpa +decide using hz
    by_cases e4 : z = lCn
    · subst e4; simpa +decide using hz
    by_cases e5 : z = lKb
    · subst e5; simpa +decide using hz
    simp +decide [e1, e2, e3, e4, e5, e10, e11, Env.get] at hz
  have hlw : (natWords n).map UInt64.toBitVec = limbs n := natWords_limbs n
  have hln : (natWords n).length = (limbs n).length := by rw [← hlw, List.length_map]
  have hsrc : ∀ j (hj : j < (natWords n).length), B0[o + 1 + j]? = some (natWords n)[j].toBitVec := by
    intro j hj
    have hj' : j < (limbs n).length := by rw [← hln]; exact hj
    have e1 : B0[o + 1 + j]? = (H' ++ ws)[o + 1 + j]? := List.getElem?_set_ne (by omega)
    rw [e1, List.getElem?_append_left (by omega)]
    obtain ⟨r, hr⟩ := hpre
    rw [← hr, List.getElem?_append_left (by omega), hb.2 j hj']
    have e2 : (limbs n)[j]? = some (natWords n)[j].toBitVec := by
      rw [← hlw, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
    rw [List.getElem?_eq_getElem hj'] at e2; exact e2
  refine specR_copyHashI (ctxOK_H hok _) B0 (natWords n) (o + 1) (H'.length + 3) (by decide) (by decide) hsrc
    (by omega) (by rw [hB0]; omega) (by omega) (by simp [Γc, Env.get, hln, hL]) (by simp +decide [Γc, Env.get])
    (by simp +decide [Γc, Env.get]) ?_
  rw [hlw, hln]
  let Bf := fillI B0 (limbs n) (H'.length + 3) (limbs n).length
  have hBf : Bf.length = B0.length := fillI_length _ _ _ _
  have hj0 : H'.length < (ctxH C Bf).H.length := by show _ < Bf.length; rw [hBf, hB0]; omega
  refine specR_heapStoreI (ctxOK_H hok _) (vv lKb) (vv lNh) _ hj0 (foldW (natWords n)).toBitVec
    (by simp +decide [sev, Env.get, Γc]; rfl) (by simp +decide [sev, Env.get]) ?_
  let B1 := Bf.set H'.length (foldW (natWords n)).toBitVec
  have hj1 : H'.length + 1 < (ctxH C B1).H.length := by show _ < B1.length; simp [B1, hBf, hB0]
  refine specR_heapStoreI (ctxOK_H hok _) (.op .add [vv lKb, .const 8]) (vv lFw) _ hj1 (hashF (limbs n))
    (by simp +decide [sev, Env.get, Γc]; exact cellA_add8 C _) (by simp +decide [sev, Env.get]) ?_
  let B2 := B1.set (H'.length + 1) (hashF (limbs n))
  refine specR_returnI _ (cellA C H'.length) (by simp +decide [sev, Env.get, Γc]) (fun t ht => ?_)
  have hp0 : H' <+: B0 := prefix_set_ge (List.prefix_append H' ws) _ (by omega) _
  have hp1 : H' <+: Bf := CV.prefix_fillI _ _ _ _ (by omega) hp0 _
  have hp2 : H' <+: B2 := prefix_set_ge (prefix_set_ge hp1 _ (Nat.le_refl _) _) _ (by omega) _
  refine ⟨H', B2, hpre, hp2, rfl, fun k hk => ?_, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩
  rw [hL] at hk
  have hB2 : ∀ j, B2[j]? = if j = H'.length + 1 then some (hashF (limbs n)) else
      if j = H'.length then some (foldW (natWords n)).toBitVec else Bf[j]? := by
    intro j
    simp only [B2, B1]
    by_cases e1 : j = H'.length + 1
    · subst e1; rw [List.getElem?_set_self (by simp [hBf, hB0])]; simp
    by_cases e2 : j = H'.length
    · subst e2; rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by rw [hBf, hB0]; omega)]; simp
    rw [List.getElem?_set_ne (Ne.symm e1), List.getElem?_set_ne (Ne.symm e2)]; simp [e1, e2]
  rw [hB2]
  rcases k with _ | _ | _ | k
  · simp [lhBlk]
  · simp [lhBlk]
  · simp only [show ¬ (H'.length + 2 = H'.length + 1) by omega, show ¬ (H'.length + 2 = H'.length) by omega, ite_false]
    rw [fillI_get?, ite_eq_right (by omega)]
    simp only [B0]; rw [List.getElem?_set_self (by simp; omega)]; rfl
  · simp only [show ¬ (H'.length + (k + 3) = H'.length + 1) by omega,
      show ¬ (H'.length + (k + 3) = H'.length) by omega, ite_false]
    rw [fillI_get?, ite_eq_left ⟨by omega, by omega, by rw [hB0]; omega⟩]
    simp [lhBlk, show H'.length + (k + 3) - (H'.length + 3) = k by omega, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show k < (limbs n).length by omega)]

end

end ConPanqueque.T.Big.LitHash
