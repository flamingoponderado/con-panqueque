import ConPanqueque.T.Ex.CapBlk
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# Prepending in place: blocks with room in front

The mirror of `pushCPx` for recursions that prepend after their recursive call (`x :: xs`, e.g. `stripLams`,
`prefixVarsGo`). A block `[k, x₀, …, xₖ₋₁]` at `o` owns `c - k` spare cells *in front* of its header
(`c` as in `CInv`). A prepend with room writes `x` over the old header (cell `o`) and the new header `k + 1`
into cell `o - 1`: the new block is at `o - 1`, same capacity. A full block (`k &&& (k - 1) = 0`) is copied into a
fresh allocation of `2k + 2` cells with the header at offset `k` (so `k` spare cells in front, `≥` the
`c' - (k + 1)` the invariant claims). `n` prepends cost `O(n)` heap words.

`CapAtF H L o xs c`: the block, `CInv`, and when not full its front room `[o - (c - k), o)` lies past `L`.
-/

namespace ConPanqueque.T.ExPre
open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.ExS ConPanqueque.T.ExI

/-- A block with room in front: when not full, its `c - |xs|` spare cells before `o` lie past `L`. -/
def CapAtF (H : List (BitVec 64)) (L o : Nat) (xs : List (BitVec 64)) (c : Nat) : Prop :=
  BlkAt H o xs ∧ CInv xs.length c ∧ (xs.length < c → L + (c - xs.length) ≤ o)

theorem capAtF_le {H : List (BitVec 64)} {L o c : Nat} {xs : List (BitVec 64)} (h : CapAtF H L o xs c) :
    xs.length ≤ c := by
  rcases h.2.1 with ⟨h1, h2⟩ | ⟨_, h1, _⟩ <;> omega

theorem capAtF_of_blk {H : List (BitVec 64)} {o : Nat} {xs : List (BitVec 64)} (h : BlkAt H o xs)
    (hk : xs.length ≤ 1) (L : Nat) : CapAtF H L o xs xs.length := by
  refine ⟨h, ?_, fun h => absurd h (Nat.lt_irrefl _)⟩
  rcases xs with _ | ⟨x, _ | ⟨y, r⟩⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨⟨0, rfl⟩, by simp, by simp⟩
  · simp at hk

theorem capAtF_L {H : List (BitVec 64)} {L L' o c : Nat} {xs : List (BitVec 64)} (h : CapAtF H L o xs c)
    (hL : L' ≤ L) : CapAtF H L' o xs c :=
  ⟨h.1, h.2.1, fun hk => by have := h.2.2 hk; omega⟩

theorem capAtF_mono {H H' : List (BitVec 64)} {L o c : Nat} {xs : List (BitVec 64)} (h : CapAtF H L o xs c)
    (hp : H <+: H') : CapAtF H' L o xs c :=
  ⟨blkAt_mono h.1 hp, h.2.1, h.2.2⟩

theorem cellA_offk (C : Ctx) (o k : Nat) (h : C.HB.toNat + 8 * (o + k) < 2 ^ 64) :
    cellA C o + (BitVec.ofNat 64 k <<< 3) = cellA C (o + k) := by
  apply BitVec.eq_of_toNat_eq
  simp [cellA, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem cellA_sub8 (C : Ctx) (o : Nat) (h : C.HB.toNat + 8 * (o + 1) < 2 ^ 64) :
    cellA C (o + 1) - 8#64 = cellA C o := by
  apply BitVec.eq_of_toNat_eq
  simp [cellA, BitVec.toNat_add, BitVec.toNat_sub]
  omega

/-- A power of two in `[k, 2k)`. -/
theorem exists_pow2 (k : Nat) (hk : 1 ≤ k) : ∃ e, k ≤ 2 ^ e ∧ 2 ^ e < 2 * k := by
  by_cases h1 : k = 1
  · exact ⟨0, by simp [h1], by simp [h1]⟩
  obtain ⟨e, he1, he2⟩ := exists_pow2 ((k + 1) / 2) (by omega)
  by_cases hc : 2 ^ (e + 1) < 2 * k
  · exact ⟨e + 1, by rw [Nat.pow_succ]; omega, hc⟩
  · exact ⟨e, by rw [Nat.pow_succ] at hc; omega, by omega⟩
termination_by k
decreasing_by omega

theorem cellA_add16 (C : Ctx) (o : Nat) (h : C.HB.toNat + 8 * (o + 2) < 2 ^ 64) :
    cellA C o + 16#64 = cellA C (o + 2) := by
  apply BitVec.eq_of_toNat_eq
  simp [cellA, BitVec.toNat_add]
  omega

/-- Prepend the word in local `x` to the block in `lY`. -/
def prependCPx (C : Ctx) (x : MlS) : ProgHOL 64 :=
  .seq (.assign .local lCn (.load .one (vv lY)))
  (.ite (.cmp .equal (.op .and [vv lCn, .op .sub [vv lCn, .const 1]]) (.const 0))
    (.ite (.cmp .lower (vv lCn) (.const (BitVec.ofNat 64 (2 ^ 59)))) (allocP C lW (.shift .lsl (.op .add [vv lCn, .const 1]) (.const 4))
    (.seq (.assign .local lW (.op .add [vv lW, .shift .lsl (vv lCn) (.const 3)]))
    (.seq (.store (vv lW) (.op .add [vv lCn, .const 1]))
    (.seq (.store (.op .add [vv lW, .const 8]) (vv x))
    (.seq (.assign .local lSrc (.op .add [vv lY, .const 8]))
    (.seq (.assign .local lDst (.op .add [vv lW, .const 16]))
    (.seq (.assign .local lCi (.const 0))
    (.seq copyLoop (.return (vv lW)))))))))) hang)
    (.seq (.store (vv lY) (vv x))
    (.seq (.store (.op .sub [vv lY, .const 8]) (.op .add [vv lCn, .const 1]))
      (.return (.op .sub [vv lY, .const 8])))))

section
variable {σ : Type}

theorem prependCx_spec {α : Type} (C : Ctx) (hok : CtxOK C) (x : MlS) {H : List (BitVec 64)} {s : AState}
    {Γ : Env} {M : Mem} {D : List MlS} {a : α} {R : α → BitVec 64 → AState → PState σ → Prop}
    (L oy c : Nat) (xs : List (BitVec 64)) (xv : BitVec 64)
    (hD : lCn ∈ D ∧ lW ∈ D ∧ lSrc ∈ D ∧ lDst ∈ D ∧ lCi ∈ D ∧ lCz ∈ D)
    (hxd : x ≠ lCn ∧ x ≠ lW ∧ x ≠ lSrc ∧ x ≠ lDst ∧ x ≠ lCi)
    (hy : Γ.get lY = some (cellA C oy)) (hx : Γ.get x = some xv) (hcap : CapAtF H L oy xs c) (hL : L ≤ H.length)
    (hz : Γ.get lCz = none)
    (hR : ∀ H' o' c' (t : PState σ), H.length ≤ H'.length →
      (∀ j, j < H.length → H'[j]? ≠ H[j]? → L ≤ j ∧ j ≤ oy) →
      CapAtF H' L o' (xv :: xs) c' → SR (ctxH C H') s t → R a (cellA C o') s t) :
    SpecR (Inv (σ := σ) (ctxH C H) s Γ M D) (prependCPx C x) s (pure a) R := by
  have hblk := hcap.1
  have hlen := blkAt_len hblk
  have hkc := capAtF_le hcap
  obtain ⟨hol, hv0⟩ := blkAt_get0 hblk
  refine specR_heapLoadI (C := ctxH C H) lCn (vv lY) oy hol hD.1 (by simp [hy, cellA, ctxH]) ?_
  rw [show (ctxH C H).H[oy]'hol = BitVec.ofNat 64 xs.length from hv0]
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
  have hlay := hok.heapLay
  have hHN' : H.length ≤ C.HN := hHN
  by_cases hX : (BitVec.ofNat 64 xs.length &&& BitVec.ofNat 64 xs.length - 1#64) = 0#64
  · -- full (or the test says so): a fresh allocation of `2k + 2` cells, the header at offset `k`
    refine specR_ifI _ 1 (by simp +decide [sev, hX, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    by_cases hbig : xs.length < 2 ^ 59
    case neg =>
      refine specR_ifI _ 0 (by simp +decide [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; rw [Nat.mod_eq_of_lt (by omega)]; omega) (fun h => absurd rfl h) (fun _ => specR_hangI)
    refine specR_ifI _ 1 (by simp +decide [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; rw [Nat.mod_eq_of_lt (by omega)]; omega) (fun _ => ?_) (fun h => absurd h (by decide))
    refine specR_allocI (C := ctxH C H) lW _ (2 * xs.length + 2) (by omega) hD.2.1 (fun v => ?_)
      (fun H2 ws hp2 hws hroom => ?_)
    · simp +decide [sev]
      rw [shl_ofNat _ _ (by omega), show (16#64) = BitVec.ofNat 64 16 from rfl, BitVec.ofNat_add_ofNat]
      congr 1; omega
    have hp2' : H <+: H2 := hp2
    have hH12 := hp2'.length_le
    have hroom' : H2.length + (2 * xs.length + 2) ≤ C.HN := hroom
    -- the header's cell
    generalize ho' : H2.length + xs.length = o'
    refine specR_assignI lW _ (cellA C o') hD.2.1
      (by simp +decide [sev]; rw [← ho']; exact cellA_offk C _ _ (by omega)) ?_
    have hq0 : o' < (ctxH C (H2 ++ ws)).H.length := by show o' < (H2 ++ ws).length; simp; omega
    refine specR_heapStoreI (ctxOK_H hok (H2 ++ ws)) (vv lW) (.op .add [vv lCn, .const 1]) o' hq0
      (BitVec.ofNat 64 (xs.length + 1)) (by simp +decide [cellA, ctxH]) (by simp +decide [sev]; exact word_add1_eq _) ?_
    generalize hB1 : (ctxH C (H2 ++ ws)).H.set o' (BitVec.ofNat 64 (xs.length + 1)) = B1
    have hB1len : B1.length = H2.length + (2 * xs.length + 2) := by
      rw [← hB1]; show ((H2 ++ ws).set _ _).length = _; simp [hws]
    have hq1 : o' + 1 < (ctxH C B1).H.length := by show _ < B1.length; omega
    refine specR_heapStoreI (ctxOK_H hok B1) (.op .add [vv lW, .const 8]) (vv x) (o' + 1) hq1 xv
      (by simp +decide [sev]; exact cellA_add8 C _)
      (by simp [sev, Env.get, hxd.1, hxd.2.1, hx]) ?_
    generalize hB : (ctxH C B1).H.set (o' + 1) xv = B
    have hBlen : B.length = H2.length + (2 * xs.length + 2) := by
      rw [← hB]; show (B1.set _ _).length = _; simp; omega
    refine specR_assignI lSrc _ (cellA C (oy + 1)) hD.2.2.1
      (by simp +decide [sev, Env.get, hy]; exact cellA_add8 C oy) ?_
    refine specR_assignI lDst _ (cellA C (o' + 2)) hD.2.2.2.1
      (by simp +decide [sev]; exact cellA_add16 C _ (by omega)) ?_
    refine specR_assignI lCi (.const 0) (BitVec.ofNat 64 0) hD.2.2.2.2.1 rfl ?_
    have hBlo : ∀ k, k < H2.length → B[k]? = (H2 ++ ws)[k]? := by
      intro k hk
      rw [← hB]; show (B1.set _ _)[k]? = _
      rw [List.getElem?_set_ne (by omega), ← hB1]; show ((H2 ++ ws).set _ _)[k]? = _
      rw [List.getElem?_set_ne (by omega)]
    have hsrc : ∀ j (hj : j < xs.length), B[oy + 1 + j]? = some xs[j] := by
      intro j hj
      rw [hBlo _ (by omega), List.getElem?_append_left (by omega)]
      exact (blkAt_mono hblk hp2').2 j hj
    refine specR_copyI (C := C) hok B xs (oy + 1) (o' + 2) ⟨hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2⟩
      hsrc (by omega) (by omega) (by omega) (by simp +decide [Env.get]) (by decide)
      (by simp +decide [Env.get, hz]) ?_
    generalize hF : fillI B xs (o' + 2) xs.length = F
    have hFlen : F.length = B.length := by rw [← hF, fillI_length]
    refine specR_returnI (vv lW) (cellA C o') (by simp +decide [Env.get]) (fun t ht => ?_)
    have hFg : ∀ k, F[k]? = if o' + 2 ≤ k ∧ k < o' + 2 + xs.length ∧ k < B.length
        then some (xs.getD (k - (o' + 2)) 0) else B[k]? := by
      intro k; rw [← hF, fillI_get?]
    have hpre : H <+: F := by
      refine hp2'.trans (prefix_of_get? (by omega) (fun k hk => ?_))
      rw [hFg k, ite_eq_right (by omega), hBlo k hk, List.getElem?_append_left hk]
    have hblkF : BlkAt F o' (xv :: xs) := by
      refine ⟨?_, fun i hi => ?_⟩
      · rw [hFg, ite_eq_right (by omega), ← hB]
        show (B1.set _ _)[o']? = _
        rw [List.getElem?_set_ne (by omega), ← hB1]
        show ((H2 ++ ws).set _ _)[o']? = _
        rw [List.getElem?_set_self (by simp; omega)]; simp
      · simp only [List.length_cons] at hi
        rcases i with _ | i
        · rw [hFg, ite_eq_right (by omega), ← hB]
          show (B1.set _ _)[o' + 1 + 0]? = _
          rw [List.getElem?_set_self (by omega)]; simp
        · rw [show o' + 1 + (i + 1) = o' + 2 + i by omega, hFg, ite_eq_left ⟨by omega, by omega, by omega⟩]
          simp [List.getD_eq_getElem?_getD, show i < xs.length by omega]
    obtain ⟨e', he1, he2⟩ := exists_pow2 (xs.length + 1) (by omega)
    have hc' : CInv (xv :: xs).length (2 ^ e') := Or.inr ⟨⟨e', rfl⟩, by simp; omega, by simp; omega⟩
    refine hR F o' (2 ^ e') _ (by omega) (fun j hj hne => absurd (prefix_get?' hpre hj) hne)
      ⟨hblkF, hc', fun _ => by simp only [List.length_cons]; omega⟩
      (sr_of_eq ht.sr rfl rfl rfl rfl)
  · -- room in front: write in place
    refine specR_ifI _ 0 (by simp +decide [sev, hX, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun h => absurd rfl h) (fun _ => ?_)
    have hkc' : xs.length < c := by
      rcases Nat.lt_or_ge xs.length c with h | h
      · exact h
      · have e : xs.length = c := by omega
        refine absurd (cinv_test xs.length ?_ (by omega)) hX
        rcases hcap.2.1 with ⟨h1, _⟩ | ⟨hp, _, _⟩
        · exact Or.inl h1
        · rw [e]; exact Or.inr hp
    have hLo := hcap.2.2 hkc'
    obtain ⟨o0, rfl⟩ : ∃ o0, oy = o0 + 1 := ⟨oy - 1, by omega⟩
    have hq : o0 + 1 < (ctxH C H).H.length := by show _ < H.length; omega
    refine specR_heapStoreI (ctxOK_H hok H) (vv lY) (vv x) (o0 + 1) hq xv
      (by simp +decide [sev, hy]; rfl) (by simp [sev, Env.get, hxd.1, hx]) ?_
    have hq1 : o0 < (ctxH C ((ctxH C H).H.set (o0 + 1) xv)).H.length := by
      show o0 < (H.set _ _).length; simp; omega
    refine specR_heapStoreI (ctxOK_H hok _) (.op .sub [vv lY, .const 8]) (.op .add [vv lCn, .const 1]) o0 hq1
      (BitVec.ofNat 64 (xs.length + 1)) (by simp +decide [sev, Env.get, hy]; exact cellA_sub8 C o0 (by omega))
      (by simp +decide [sev]; exact word_add1_eq _) ?_
    refine specR_returnI (.op .sub [vv lY, .const 8]) (cellA C o0)
      (by simp +decide [sev, Env.get, hy]; exact cellA_sub8 C o0 (by omega)) (fun t ht => ?_)
    have hGg : ∀ j, ((H.set (o0 + 1) xv).set o0 (BitVec.ofNat 64 (xs.length + 1)))[j]? =
        if j = o0 then (if j < H.length then some (BitVec.ofNat 64 (xs.length + 1)) else none)
        else if j = o0 + 1 then (if j < H.length then some xv else none) else H[j]? := by
      intro j
      simp only [List.getElem?_set, List.length_set]
      by_cases h1 : o0 = j
      · subst h1; simp; try (intro h; exfalso; omega)
      · by_cases h2 : o0 + 1 = j
        · subst h2; simp; try (intro h; exfalso; omega)
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    refine hR ((H.set (o0 + 1) xv).set o0 (BitVec.ofNat 64 (xs.length + 1))) o0 c _ (by simp)
      (fun j hj hne => ?_) ⟨⟨?_, fun i hi => ?_⟩, ?_, fun _ => ?_⟩ (sr_of_eq ht.sr rfl rfl rfl rfl)
    · rw [hGg j] at hne
      by_cases h1 : j = o0
      · omega
      · by_cases h2 : j = o0 + 1
        · omega
        · rw [ite_eq_right h1, ite_eq_right h2] at hne; exact absurd rfl hne
    · rw [hGg, ite_eq_left rfl, ite_eq_left (by omega)]; simp
    · simp only [List.length_cons] at hi
      rw [hGg, ite_eq_right (by omega)]
      rcases i with _ | i
      · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; simp
      · rw [ite_eq_right (by omega), show o0 + 1 + (i + 1) = o0 + 1 + 1 + i by omega,
          hblk.2 i (by omega)]
        simp
    · simp only [List.length_cons]
      rcases hcap.2.1 with ⟨h1, _⟩ | ⟨hp, h1, h2⟩
      · omega
      · exact Or.inr ⟨hp, by omega, by omega⟩
    · simp only [List.length_cons]; omega


/-- `PostA` with a front-capacity block owned past the entry image. -/
def PostAF (C : Ctx) (xs : List EIdx) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H' o c, C.H <+: H' ∧ w = cellA C o ∧ CapAtF H' C.H.length o (xs.map Enc.idxW) c ∧ SR (ctxH C H') s' st

theorem postAF_locals (C : Ctx) : ∀ (a : List EIdx) w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostAF C a w s' st → PostAF C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', o, c, h1, h2, h3, h4⟩ => ⟨H', o, c, h1, h2, h3, sr_of_eq h4 rfl rfl rfl rfl⟩

theorem postAF_postA (C : Ctx) : ∀ (a : List EIdx) w s' (st : PState σ), PostAF C a w s' st → PostA C a w s' st :=
  fun _ _ _ _ ⟨H', o, _, h1, h2, h3, h4⟩ => ⟨H', o, h1, h2, h3.1, h4⟩

end

end ConPanqueque.T.ExPre
