import ConPanqueque.T.Copy
import ConPanqueque.V.HashP
import ConPanqueque.V.NatHash
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V ConPanqueque.Hash
open ConRon.Arena

/-!
# Copying a literal's limbs while hashing them

`copyHashLoop` is `copyLoop` that also folds each copied word into the literal's hash `nh` (`foldW`, the
first word as is, the rest mixed in) and into the key hash's fold `fwh` (`hashF`). Both folds are serial
multiply chains; run in one loop they overlap, and the intern after it takes the key hash as given
(`hashP true`) instead of walking the key again.
-/

namespace ConPanqueque.T

variable {σ : Type}

def lFw := ofString "fwh"

def copyHashLoop : ProgHOL 64 :=
  .while (.cmp .lower (vv lCi) (vv lCn))
    (.seq (.assign .local lCz (.load .one (vv lSrc)))
    (.seq (.store (vv lDst) (vv lCz))
    (.seq (.ite (vv lCi) (.assign .local lNh (mixExp (vv lNh) (vv lCz))) (.assign .local lNh (vv lCz)))
    (.seq (.assign .local lFw (.op .add [.panop .mul [vv lFw, .const hM], vv lCz]))
    (.seq (.assign .local lSrc (.op .add [vv lSrc, .const 8]))
    (.seq (.assign .local lDst (.op .add [vv lDst, .const 8]))
      (.assign .local lCi (.op .add [vv lCi, .const 1]))))))))

theorem step_ifCH {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {c1 c2 : ProgHOL 64}
    {Q : PState σ → Prop} (e : ExpHOL 64) (w : BitVec 64) (he : sev Γ e = some w)
    (h1 : w ≠ 0 → Step (Inv C s Γ M D) c1 Q) (h2 : w = 0 → Step (Inv C s Γ M D) c2 Q) :
    Step (Inv C s Γ M D) (.ite e c1 c2) Q := by
  intro t ht
  rw [ite_word t e c1 c2 w (inv_ev ht he)]
  by_cases hw : w ≠ 0
  · rw [ite_eq_left hw]; exact h1 hw t ht
  · rw [ite_eq_right hw]; exact h2 (by simpa using hw) t ht

theorem step_mixI {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} (x a b : MlS) (u v : UInt64)
    (hx : x ∈ D) (ha : Γ.get a = some u.toBitVec) (hb : Γ.get b = some v.toBitVec) :
    Step (Inv (σ := σ) C s Γ M D) (.assign .local x (mixExp (vv a) (vv b)))
      (Inv C s ((x, (leanMixHash u v).toBitVec) :: Γ) M D) := by
  intro t ht
  obtain ⟨w0, h0⟩ := ht.decl x hx
  rw [ConsLoop.assign_local t x _ _ w0 (eval_mixExp t _ _ u v (eval_vv t a _ (ht.env a _ ha))
    (eval_vv t b _ (ht.env b _ hb))) h0]
  exact Or.inr ⟨rfl, inv_set ht x _⟩

theorem step_finI {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} (x a : MlS) (h : BitVec 64)
    (hx : x ∈ D) (ha : Γ.get a = some h) :
    Step (Inv (σ := σ) C s Γ M D) (.assign .local x (finE (vv a))) (Inv C s ((x, finW h) :: Γ) M D) := by
  intro t ht
  obtain ⟨w0, h0⟩ := ht.decl x hx
  rw [ConsLoop.assign_local t x _ _ w0 (eval_fin t a h (ht.env a _ ha)) h0]
  exact Or.inr ⟨rfl, inv_set ht x _⟩

theorem hashF_take_succ (xs : List (BitVec 64)) (i : Nat) (h : i < xs.length) :
    hashF (xs.take (i + 1)) = hashF (xs.take i) * hM + xs[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp only [hashF, Option.toList, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem hashF_cons0 (xs : List (BitVec 64)) : hashF (0 :: xs) = hashF xs := by
  simp only [hashF, List.foldl_cons]
  congr 1

theorem foldW_take_one (us : List UInt64) (h : 0 < us.length) : foldW (us.take 1) = us[0] := by
  match us, h with
  | u :: _, _ => rfl

/-- The fused copy: source words `us` (as words) at `os …`, destination cells `od …`; afterwards `nh`
holds `foldW us` and `fwh` holds `hashF` of the words. -/
theorem specR_copyHashI {α : Type} {C : Ctx} (hok : CtxOK C) {s : AState} {Γ : Env} {D : List MlS}
    {rest : ProgHOL 64} {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop}
    (B : List (BitVec 64)) (us : List UInt64) (os od : Nat)
    (hD : lSrc ∈ D ∧ lDst ∈ D ∧ lCi ∈ D ∧ lCz ∈ D ∧ lNh ∈ D ∧ lFw ∈ D)
    (hsrc : ∀ j (hj : j < us.length), B[os + j]? = some us[j].toBitVec) (hdis : os + us.length ≤ od)
    (hdst : od + us.length ≤ B.length) (hn : us.length < 2 ^ 63)
    (hCn : Γ.get lCn = some (BitVec.ofNat 64 us.length)) (hz : Γ.get lCz = none)
    (hr : SpecR (Inv (ctxH C (fillI B (us.map UInt64.toBitVec) od us.length)) s ((lCi, BitVec.ofNat 64 us.length) ::
      (lDst, cellA C (od + us.length)) :: (lSrc, cellA C (os + us.length)) ::
      (lFw, hashF (us.map UInt64.toBitVec)) :: (lNh, (foldW us).toBitVec) :: Γ) [] D) rest s m R) :
    SpecR (Inv (ctxH C B) s ((lCi, BitVec.ofNat 64 0) :: (lDst, cellA C (od + 0)) :: (lSrc, cellA C (os + 0)) ::
      (lFw, 0) :: (lNh, 0) :: Γ) [] D) (.seq copyHashLoop rest) s m R := by
  let ws := us.map UInt64.toBitVec
  have hwl : ws.length = us.length := List.length_map _
  have hl := fillI_length B ws od
  let G : Nat → Env := fun i => (lCi, BitVec.ofNat 64 i) :: (lDst, cellA C (od + i)) :: (lSrc, cellA C (os + i)) ::
    (lFw, hashF (ws.take i)) :: (lNh, (foldW (us.take i)).toBitVec) :: Γ
  have hG0 : G 0 = (lCi, BitVec.ofNat 64 0) :: (lDst, cellA C (od + 0)) :: (lSrc, cellA C (os + 0)) ::
      (lFw, 0) :: (lNh, 0) :: Γ := by
    simp only [G, List.take_zero]; rfl
  have hGn : G us.length = (lCi, BitVec.ofNat 64 us.length) :: (lDst, cellA C (od + us.length)) ::
      (lSrc, cellA C (os + us.length)) :: (lFw, hashF ws) :: (lNh, (foldW us).toBitVec) :: Γ := by
    simp only [G, ← hwl, List.take_length]; rw [hwl, List.take_length]
  rw [← hG0]
  rw [← hGn] at hr
  refine specR_forI (σ := σ) (D := D) _ _ rest us.length (fun i => ctxH C (fillI B ws od i)) G
    (fun i hi => ⟨if Flapjack.Compiler.Encoders.Asm.wordCmpHOL .lower (BitVec.ofNat 64 i) (BitVec.ofNat 64 us.length)
      then 1 else 0, by simp +decide [G, sev, vv, Env.get, hCn], ?_⟩) (fun i hi => ?_) hr
  · have e : (BitVec.ofNat 64 i < BitVec.ofNat 64 us.length) ↔ i < us.length := by
      rw [BitVec.lt_def]; simp; omega
    by_cases h : i < us.length
    · simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, e.mpr h, h]
    · have : ¬ BitVec.ofNat 64 i < BitVec.ofNat 64 us.length := fun x => h (e.mp x)
      simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, this, h]
  -- one iteration
  have hiw : i < ws.length := by rw [hwl]; exact hi
  have hwi : ws[i] = us[i].toBitVec := by simp [ws]
  have hsi : os + i < (ctxH C (fillI B ws od i)).H.length := by
    show os + i < (fillI B ws od i).length; rw [hl]; omega
  have hvi : (ctxH C (fillI B ws od i)).H[os + i]'hsi = us[i].toBitVec := by
    have := fillI_get? B ws od i (os + i)
    rw [ite_eq_right (by omega), hsrc i hi] at this
    show (fillI B ws od i)[os + i] = _
    rw [List.getElem?_eq_getElem (by rw [hl]; omega)] at this; exact Option.some.inj this
  have hdi : od + i < (ctxH C (fillI B ws od i)).H.length := by
    show od + i < (fillI B ws od i).length; rw [hl]; omega
  refine step_seq (step_heapLoadI (C := ctxH C (fillI B ws od i)) lCz (vv lSrc) (os + i) hsi hD.2.2.2.1
    (by simp +decide [G, cellA, ctxH, sev, vv, Env.get])) ?_
  rw [hvi]
  refine step_seq (step_heapStoreI (ctxOK_H hok _) (vv lDst) (vv lCz) (od + i) hdi us[i].toBitVec
    (by simp +decide [G, cellA, ctxH, sev, vv, Env.get]) (by simp [sev, vv, Env.get])) ?_
  let C1 := ctxH (ctxH C (fillI B ws od i)) ((fillI B ws od i).set (od + i) us[i].toBitVec)
  let Γ1 : Env := (lCz, us[i].toBitVec) :: G i
  have gnh : Γ1.get lNh = some (foldW (us.take i)).toBitVec := by simp +decide [Γ1, G, Env.get]
  have gcz : Γ1.get lCz = some us[i].toBitVec := by simp [Γ1, Env.get]
  have hnh : Step (Inv (σ := σ) C1 s Γ1 [] D)
      (.ite (vv lCi) (.assign .local lNh (mixExp (vv lNh) (vv lCz))) (.assign .local lNh (vv lCz)))
      (Inv C1 s ((lNh, (foldW (us.take (i + 1))).toBitVec) :: Γ1) [] D) := by
    refine step_ifCH (vv lCi) (BitVec.ofNat 64 i) (by simp +decide [Γ1, G, sev, vv, Env.get]) (fun hw => ?_) (fun hw => ?_)
    · have hi1 : 1 ≤ i := by
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · subst h0; exact absurd rfl hw
        · exact h0
      rw [foldW_take_succ us i hi1 hi]
      exact step_mixI lNh lNh lCz _ _ hD.2.2.2.2.1 gnh gcz
    · have hi0 : i = 0 := by
        have := congrArg BitVec.toNat hw; simp at this; omega
      subst hi0
      rw [foldW_take_one us hi]
      exact step_assignI lNh _ _ hD.2.2.2.2.1 (by simp [sev, vv, gcz])
  refine step_seq hnh ?_
  refine step_seq (step_assignI lFw _ (hashF (ws.take (i + 1))) hD.2.2.2.2.2
    (by rw [hashF_take_succ ws i hiw, hwi]; simp +decide [Γ1, G, sev, vv, Env.get])) ?_
  refine step_seq (step_assignI lSrc _ (cellA C (os + i + 1)) hD.1
    (by simp +decide [Γ1, G, sev, vv, Env.get]; exact cellA_add8 C _)) ?_
  refine step_seq (step_assignI lDst _ (cellA C (od + i + 1)) hD.2.1
    (by simp +decide [Γ1, G, sev, vv, Env.get]; exact cellA_add8 C _)) ?_
  refine step_mono (step_assignI lCi _ (BitVec.ofNat 64 (i + 1)) hD.2.2.1
    (by simp +decide [Γ1, G, sev, vv, Env.get]; exact word_add1_eq i)) (fun _ h => h) (fun t ht => ?_)
  have e : (fillI B ws od i).set (od + i) us[i].toBitVec = fillI B ws od (i + 1) := by
    simp [fillI, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiw, hwi]
  refine inv_envMono (by show Inv (ctxH C _) s _ [] D t; rw [← e]; exact ht) (fun x v hx => ?_)
  simp only [G, Γ1, Env.get_cons] at hx ⊢
  by_cases h1 : x = lCi
  · simp_all
  by_cases h2 : x = lDst
  · subst h2; simp_all [show lDst ≠ lCi by decide, Nat.add_assoc]
  by_cases h3 : x = lSrc
  · subst h3; simp_all [show lSrc ≠ lCi by decide, show lSrc ≠ lDst by decide, Nat.add_assoc]
  by_cases h4 : x = lFw
  · subst h4; simp_all [show lFw ≠ lCi by decide, show lFw ≠ lDst by decide, show lFw ≠ lSrc by decide]
  by_cases h5 : x = lNh
  · subst h5; simp_all [show lNh ≠ lCi by decide, show lNh ≠ lDst by decide, show lNh ≠ lSrc by decide,
      show lNh ≠ lFw by decide]
  by_cases h6 : x = lCz
  · subst h6; simp_all [show lCz ≠ lCi by decide, show lCz ≠ lDst by decide, show lCz ≠ lSrc by decide,
      show lCz ≠ lFw by decide, show lCz ≠ lNh by decide]
  simp_all

end ConPanqueque.T
