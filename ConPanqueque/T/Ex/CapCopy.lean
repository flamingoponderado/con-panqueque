import ConPanqueque.T.Ex.PushCap
import ConPanqueque.T.Ex.CapBlkF
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# Copying a block into a block with capacity

`capCopyWord(y)`: a fresh copy of the block `y` with `2k + 1` data cells, a capacity block (`CapAt`) owned past
the image, for a recursion that pushes onto a block it did not build (`whnfApp` starts from `getAppArgs`).
-/

namespace ConPanqueque.T.ExPre
open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExG

def capCopyP (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local lCn (.load .one (vv lY)))
  (.ite (.cmp .lower (vv lCn) (.const (BitVec.ofNat 64 (2 ^ 59)))) (allocP C lW (.shift .lsl (.op .add [vv lCn, .const 1]) (.const 4))
    (.seq (.store (vv lW) (vv lCn))
    (.seq (.assign .local lSrc (.op .add [vv lY, .const 8]))
    (.seq (.assign .local lDst (.op .add [vv lW, .const 8]))
    (.seq (.assign .local lCi (.const 0))
    (.seq copyLoop (.return (vv lW)))))))) hang)

section
variable {σ : Type}

theorem capCopy_spec {α : Type} (C : Ctx) (hok : CtxOK C) {H : List (BitVec 64)} {s : AState} {Γ : Env} {M : Mem}
    {D : List MlS} {a : α} {R : α → BitVec 64 → AState → PState σ → Prop}
    (L oy : Nat) (xs : List (BitVec 64))
    (hD : lCn ∈ D ∧ lW ∈ D ∧ lSrc ∈ D ∧ lDst ∈ D ∧ lCi ∈ D ∧ lCz ∈ D)
    (hy : Γ.get lY = some (cellA C oy)) (hblk : BlkAt H oy xs) (hL : L ≤ H.length) (hz : Γ.get lCz = none)
    (hR : ∀ H' o' c' (t : PState σ), H <+: H' → H.length ≤ o' → CapAt H' L o' xs c' → SR (ctxH C H') s t →
      R a (cellA C o') s t) :
    SpecR (Inv (σ := σ) (ctxH C H) s Γ M D) (capCopyP C) s (pure a) R := by
  have hlen := blkAt_len hblk
  obtain ⟨hol, hv0⟩ := blkAt_get0 hblk
  refine specR_heapLoadI (C := ctxH C H) lCn (vv lY) oy hol hD.1 (by simp [hy, cellA, ctxH]) ?_
  rw [show (ctxH C H).H[oy]'hol = BitVec.ofNat 64 xs.length from hv0]
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
  have hlay := hok.heapLay
  have hHN' : H.length ≤ C.HN := hHN
  by_cases hbig : xs.length < 2 ^ 59
  swap
  · refine specR_ifI _ 0 (by simp +decide [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; rw [Nat.mod_eq_of_lt (by omega)]; omega) (fun h => absurd rfl h) (fun _ => specR_hangI)
  refine specR_ifI _ 1 (by simp +decide [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; rw [Nat.mod_eq_of_lt (by omega)]; omega) (fun _ => ?_) (fun h => absurd h (by decide))
  refine specR_allocI (C := ctxH C H) lW _ (2 * xs.length + 2) (by omega) hD.2.1 (fun v => ?_)
    (fun H2 ws hp2 hws hroom => ?_)
  · simp +decide [sev]
    rw [shl_ofNat _ _ (by omega), show (16#64) = BitVec.ofNat 64 16 from rfl, BitVec.ofNat_add_ofNat]
    congr 1; omega
  have hp2' : H <+: H2 := hp2
  have hH12 := hp2'.length_le
  have hroom' : H2.length + (2 * xs.length + 2) ≤ C.HN := hroom
  have hq0 : H2.length < (ctxH C (H2 ++ ws)).H.length := by show H2.length < (H2 ++ ws).length; simp; omega
  refine specR_heapStoreI (ctxOK_H hok (H2 ++ ws)) (vv lW) (vv lCn) H2.length hq0
    (BitVec.ofNat 64 xs.length) (by simp +decide [cellA, ctxH]) (by simp +decide) ?_
  generalize hB : (ctxH C (H2 ++ ws)).H.set H2.length (BitVec.ofNat 64 xs.length) = B
  have hBlen : B.length = H2.length + (2 * xs.length + 2) := by
    rw [← hB]; show ((H2 ++ ws).set _ _).length = _; simp [hws]
  refine specR_assignI lSrc _ (cellA C (oy + 1)) hD.2.2.1 (by simp +decide [sev, hy]; exact cellA_add8 C oy) ?_
  refine specR_assignI lDst _ (cellA C (H2.length + 1)) hD.2.2.2.1
    (by simp +decide [sev]; exact cellA_add8 C _) ?_
  refine specR_assignI lCi (.const 0) (BitVec.ofNat 64 0) hD.2.2.2.2.1 rfl ?_
  have hsrc : ∀ j (hj : j < xs.length), B[oy + 1 + j]? = some xs[j] := by
    intro j hj
    rw [← hB]; show ((H2 ++ ws).set _ _)[oy + 1 + j]? = _
    rw [List.getElem?_set_ne (by omega), List.getElem?_append_left (by omega)]
    exact (blkAt_mono hblk hp2').2 j hj
  refine specR_copyI (C := C) hok B xs (oy + 1) (H2.length + 1) ⟨hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2⟩
    hsrc (by omega) (by omega) (by omega) (by simp +decide) (by decide) (by simp +decide [hz]) ?_
  generalize hF : fillI B xs (H2.length + 1) xs.length = F
  have hFlen : F.length = B.length := by rw [← hF, fillI_length]
  refine specR_returnI (vv lW) (cellA C H2.length) (by simp +decide <;> rfl) (fun t ht => ?_)
  have hFg : ∀ k, F[k]? = if H2.length + 1 ≤ k ∧ k < H2.length + 1 + xs.length ∧ k < B.length
      then some (xs.getD (k - (H2.length + 1)) 0) else B[k]? := by
    intro k; rw [← hF, fillI_get?]
  have hpre : H <+: F := by
    refine hp2'.trans (prefix_of_get? (by omega) (fun k hk => ?_))
    rw [hFg k, ite_eq_right (by omega), ← hB]
    show ((H2 ++ ws).set _ _)[k]? = _
    rw [List.getElem?_set_ne (by omega), List.getElem?_append_left hk]
  have hblkF : BlkAt F H2.length xs := by
    refine ⟨?_, fun i hi => ?_⟩
    · rw [hFg, ite_eq_right (by omega), ← hB]
      show ((H2 ++ ws).set _ _)[H2.length]? = _
      rw [List.getElem?_set_self (by simp; omega)]
    · rw [hFg, ite_eq_left ⟨by omega, by omega, by omega⟩]
      simp [List.getD_eq_getElem?_getD, show H2.length + 1 + i - (H2.length + 1) = i by omega, hi]
  by_cases h0 : xs.length = 0
  · exact hR F H2.length 0 _ hpre hH12 ⟨hblkF, Or.inl ⟨h0, rfl⟩, fun h => by omega⟩ (sr_of_eq ht.sr rfl rfl rfl rfl)
  obtain ⟨e, he1, he2⟩ := exists_pow2 xs.length (by omega)
  exact hR F H2.length (2 ^ e) _ hpre hH12 ⟨hblkF, Or.inr ⟨⟨e, rfl⟩, he1, he2⟩, fun _ => ⟨by omega, by omega⟩⟩
    (sr_of_eq ht.sr rfl rfl rfl rfl)

def fCapCopy := ofString "capCopyWord"
def ccParams : List MlS := [lY]
def ccBody (C : Ctx) : ProgHOL 64 := prologue appLocals (capCopyP C)

def PostCC (C : Ctx) (s : AState) (L : Nat) (ys : List (BitVec 64)) (w : BitVec 64) (s' : AState)
    (st : PState σ) : Prop :=
  s' = s ∧ ∃ H' o' c', w = cellA C o' ∧ C.H <+: H' ∧ C.H.length ≤ o' ∧ CapAt H' L o' ys c' ∧ SR (ctxH C H') s' st

theorem postCC_locals (C : Ctx) (s : AState) (L : Nat) : ∀ (a : List (BitVec 64)) w s' (st : PState σ)
    (Lc : HolFiniteMapExact MlS (ValueHOL 64)), PostCC C s L a w s' st → PostCC C s L a w s' { st with locals := Lc } :=
  fun _ _ _ _ _ ⟨h1, H', o', c', h2, h3, h4, h5, h6⟩ => ⟨h1, H', o', c', h2, h3, h4, h5, sr_of_eq h6 rfl rfl rfl rfl⟩

theorem cc_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ appLocals → (ctxEnv C ++ ccParams.zip vals).get x = none :=
  Knot.params_none C appLocals ccParams vals (by decide) (by decide)

theorem cc_spec (C : Ctx) (hok : CtxOK C) (s : AState) (L oy : Nat) (xs : List (BitVec 64))
    (hL : L ≤ C.H.length) (hblk : BlkAt C.H oy xs) :
    SpecR (σ := σ) (Pre C s (ccParams.zip [cellA C oy])) (ccBody C) s (pure xs) (PostCC C s L) := by
  refine specR_prologue (postCC_locals C s L) (cc_none C _) ?_
  exact capCopy_spec (H := C.H) C hok L oy xs (by decide) (by simp +decide [Env.get, ccParams, ctxEnv]) hblk hL
    (by simp +decide [Env.get, ccParams, ctxEnv])
    (fun H' o' c' t hp hl hc hsr => ⟨rfl, H', o', c', rfl, hp, hl, hc, hsr⟩)

/-- Calling `capCopyWord`. -/
theorem specR_callCC {β : Type} {C : Ctx} (hok : CtxOK C)
    (hcc : C.code.lookup fCapCopy = some (ccParams.map (fun p => (p, ShapeHOL.one)), ccBody C, .one))
    {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64} {m : AM β}
    {R : β → BitVec 64 → AState → PState σ → Prop} (x : MlS) (ey : ExpHOL 64) (L oy : Nat)
    (xs : List (BitVec 64)) (hx : x ∈ D) (hL : L ≤ C.H.length) (hblk : BlkAt C.H oy xs)
    (hey : sev Γ ey = some (cellA C oy))
    (hk : ∀ (H' : List (BitVec 64)) o' c', C.H <+: H' → C.H.length ≤ o' → CapAt H' L o' xs c' →
      SpecR (Inv (ctxH C H') s ((x, cellA C o') :: Γ) [] D) rest s m R) :
    SpecR (Inv C s Γ M D) (.seq (.call (some (some (.local, x), none)) fCapCopy [ey]) rest) s m R := by
  refine specR_congr (m' := (pure xs : AM (List (BitVec 64))) >>= fun _ => m) rfl ?_
  refine specR_callNIH x fCapCopy ccParams [ey] (ccBody C) [cellA C oy] (by decide) rfl hx hcc
    ⟨hey, trivial⟩
    (fun ys w s' st => (pure xs : AM (List (BitVec 64))) s = .ok (ys, s') ∧ PostCC C s L ys w s' st)
    (fun ys w s' H' => ys = xs ∧ s' = s ∧ ∃ o' c', w = cellA C o' ∧ C.H.length ≤ o' ∧ CapAt H' L o' ys c')
    (fun ys w s' st ⟨hrun, hs, H', o', c', hw, hp, hl, hc, hsr⟩ => by
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨H', hp, ⟨rfl, hs, o', c', hw, hl, hc⟩, hsr⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu ccParams _ rfl hlk)
      (cc_spec C hok s L oy xs hL hblk)))
    (fun ys w s' H' hp ⟨hys, hs, o', c', hw, hl, hc⟩ => ?_)
  subst hys hs hw
  exact hk H' o' c' hp hl hc

end

end ConPanqueque.T.ExPre
