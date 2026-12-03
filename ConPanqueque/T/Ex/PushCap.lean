import ConPanqueque.T.Ex.AppendFn
import ConPanqueque.T.SubstLsTop
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# Appending in place: blocks with capacity

`appendWord` copies the whole block per push, so building an `n`-element block by appends takes `O(n²)` heap
words. `pushCapWord` keeps the block layout `[k, x₀, …, xₖ₋₁]` (every reader of a `BlkAt` block still works)
but reserves room behind it: a block of length `k` owns `c` data cells, `c` the least power of two `≥ k`
(`c = 0` when `k = 0`; `CInv`). A push with `k < c` writes `x` into cell `k` and bumps the header in place;
a push with `k = c` (the test `k &&& (k - 1) = 0`, true at every power of two and at `0`) copies the words
into a fresh block of `2k + 1` data cells. The pushes building an `n`-element block take `O(n)` words.

Writing in place is allowed only in cells nobody else holds facts about: `CapAt H L o xs c` asks the block's
spare cells to lie past `L` (a boundary chosen by the caller, the image its own callers see) whenever the block
is not full. Full blocks (`k = c`, e.g. any block of length `0` or `1`) need nothing: they are never written.
The post `PostPC` states the frame: past the old image only fresh cells, below it only the old block's cells
`[o, o + c]` changed, and only when `L ≤ o`. Callers thread `L` through a recursion as the image prefix their
post promises (`prefix_frame`), and keep other capacity blocks with disjoint footprints (`capAt_frameD`).
-/

namespace ConPanqueque.T.ExPre
open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExG

/-- The capacity `c` of a block of length `k`: `0` for the empty block, else the least power of two `≥ k`. -/
def CInv (k c : Nat) : Prop := (k = 0 ∧ c = 0) ∨ ((∃ e, c = 2 ^ e) ∧ k ≤ c ∧ c < 2 * k)

/-- A block with capacity: `xs` at `o`; when not full, its `c` data cells exist and lie past `L`. -/
def CapAt (H : List (BitVec 64)) (L o : Nat) (xs : List (BitVec 64)) (c : Nat) : Prop :=
  BlkAt H o xs ∧ CInv xs.length c ∧ (xs.length < c → L ≤ o ∧ o + c < H.length)

theorem capAt_blk {H : List (BitVec 64)} {L o c : Nat} {xs : List (BitVec 64)} (h : CapAt H L o xs c) :
    BlkAt H o xs := h.1

theorem capAt_le {H : List (BitVec 64)} {L o c : Nat} {xs : List (BitVec 64)} (h : CapAt H L o xs c) :
    xs.length ≤ c := by
  rcases h.2.1 with ⟨h1, h2⟩ | ⟨_, h1, _⟩ <;> omega

/-- The footprint `[o, o + c]` lies in the image. -/
theorem capAt_fp {H : List (BitVec 64)} {L o c : Nat} {xs : List (BitVec 64)} (h : CapAt H L o xs c) :
    o + c < H.length := by
  by_cases hk : xs.length < c
  · exact (h.2.2 hk).2
  · have := blkAt_len h.1; have := capAt_le h; omega

/-- Blocks of length `0` or `1` are full. -/
theorem capAt_of_blk {H : List (BitVec 64)} {o : Nat} {xs : List (BitVec 64)} (h : BlkAt H o xs)
    (hk : xs.length ≤ 1) (L : Nat) : CapAt H L o xs xs.length := by
  refine ⟨h, ?_, fun h => absurd h (Nat.lt_irrefl _)⟩
  rcases xs with _ | ⟨x, _ | ⟨y, r⟩⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨⟨0, rfl⟩, by simp, by simp⟩
  · simp at hk

theorem capAt_L {H : List (BitVec 64)} {L L' o c : Nat} {xs : List (BitVec 64)} (h : CapAt H L o xs c)
    (hL : L' ≤ L) : CapAt H L' o xs c :=
  ⟨h.1, h.2.1, fun hk => ⟨by have := (h.2.2 hk).1; omega, (h.2.2 hk).2⟩⟩

/-- A capacity block survives an image change that keeps its footprint. -/
theorem capAt_frame {H H' : List (BitVec 64)} {L o c : Nat} {xs : List (BitVec 64)} (h : CapAt H L o xs c)
    (hl : H.length ≤ H'.length) (hf : ∀ j, j < H.length → o ≤ j → j ≤ o + c → H'[j]? = H[j]?) :
    CapAt H' L o xs c := by
  have hfp := capAt_fp h
  have hle := capAt_le h
  refine ⟨⟨?_, fun i hi => ?_⟩, h.2.1, fun hk => ⟨(h.2.2 hk).1, by have := (h.2.2 hk).2; omega⟩⟩
  · rw [hf o (by omega) (Nat.le_refl _) (by omega)]; exact h.1.1
  · rw [hf _ (by omega) (by omega) (by omega)]; exact h.1.2 i hi

theorem capAt_mono {H H' : List (BitVec 64)} {L o c : Nat} {xs : List (BitVec 64)} (h : CapAt H L o xs c)
    (hp : H <+: H') : CapAt H' L o xs c := by
  have hfp := capAt_fp h
  exact capAt_frame h hp.length_le (fun j hj _ _ => by obtain ⟨r, rfl⟩ := hp; exact List.getElem?_append_left hj)

/-- ... and one whose changed cells lie in a disjoint footprint. -/
theorem capAt_frameD {H H' : List (BitVec 64)} {L o c o1 c1 : Nat} {xs : List (BitVec 64)} (h : CapAt H L o xs c)
    (hl : H.length ≤ H'.length) (hf : ∀ j, j < H.length → H'[j]? ≠ H[j]? → o1 ≤ j ∧ j ≤ o1 + c1)
    (hd : o + c < o1 ∨ o1 + c1 < o) : CapAt H' L o xs c :=
  capAt_frame h hl (fun j hj h1 h2 => by
    by_cases e : H'[j]? = H[j]?
    · exact e
    · have := hf j hj e; omega)

theorem blkAt_frameD {H H' : List (BitVec 64)} {o o1 c1 : Nat} {xs : List (BitVec 64)} (h : BlkAt H o xs)
    (hf : ∀ j, j < H.length → H'[j]? ≠ H[j]? → o1 ≤ j ∧ j ≤ o1 + c1)
    (hd : o + xs.length < o1 ∨ o1 + c1 < o) : BlkAt H' o xs := by
  have hlen := blkAt_len h
  have key : ∀ j, o ≤ j → j ≤ o + xs.length → H'[j]? = H[j]? := fun j h1 h2 => by
    by_cases e : H'[j]? = H[j]?
    · exact e
    · have := hf j (by omega) e; omega
  exact ⟨by rw [key o (Nat.le_refl _) (by omega)]; exact h.1,
    fun i hi => by rw [key _ (by omega) (by omega)]; exact h.2 i hi⟩

theorem prefix_get?' {H G : List (BitVec 64)} {j : Nat} (hp : H <+: G) (hj : j < H.length) : G[j]? = H[j]? := by
  obtain ⟨r, rfl⟩ := hp; exact List.getElem?_append_left hj

/-- The image prefix below the boundary is kept. -/
theorem prefix_frame {HL H H' : List (BitVec 64)} {L : Nat} (hp : HL <+: H) (hL : HL.length ≤ L)
    (hl : H.length ≤ H'.length) (hf : ∀ j, j < H.length → H'[j]? ≠ H[j]? → L ≤ j) : HL <+: H' := by
  have hpl := hp.length_le
  refine prefix_of_get? (by omega) (fun k hk => ?_)
  have e2 : H[k]? = HL[k]? := by obtain ⟨r, rfl⟩ := hp; exact List.getElem?_append_left hk
  by_cases e : H'[k]? = H[k]?
  · rw [e, e2]
  · have := hf k (by omega) e; omega

/-- The emptiness test: `c &&& (c - 1) = 0` at every capacity. -/
theorem cinv_test (c : Nat) (hc : c = 0 ∨ ∃ e, c = 2 ^ e) (hlt : c < 2 ^ 64) :
    (BitVec.ofNat 64 c &&& BitVec.ofNat 64 c - 1#64) = 0#64 := by
  rcases hc with rfl | ⟨e, rfl⟩
  · decide
  · have h1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    rw [show (1#64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]

theorem capA_inplace (C : Ctx) (o k : Nat) (h : C.HB.toNat + 8 * (o + 1 + k) < 2 ^ 64) :
    cellA C o + (BitVec.ofNat 64 k <<< 3 + 8#64) = cellA C (o + 1 + k) := by
  apply BitVec.eq_of_toNat_eq
  simp [cellA, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

def pushCP (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local lCn (.load .one (vv lY)))
  (.ite (.cmp .equal (.op .and [vv lCn, .op .sub [vv lCn, .const 1]]) (.const 0))
    (.ite (.cmp .lower (vv lCn) (.const (BitVec.ofNat 64 (2 ^ 59)))) (allocP C lW (.shift .lsl (.op .add [vv lCn, .const 1]) (.const 4))
    (.seq (.store (vv lW) (.op .add [vv lCn, .const 1]))
    (.seq (.assign .local lSrc (.op .add [vv lY, .const 8]))
    (.seq (.assign .local lDst (.op .add [vv lW, .const 8]))
    (.seq (.assign .local lCi (.const 0))
    (.seq copyLoop (.seq (.store (vv lDst) (vv aX)) (.return (vv lW))))))))) hang)
    (.seq (.store (.op .add [vv lY, .op .add [.shift .lsl (vv lCn) (.const 3), .const 8]]) (vv aX))
    (.seq (.store (vv lY) (.op .add [vv lCn, .const 1])) (.return (vv lY)))))

section
variable {σ : Type}

theorem pushC_spec {α : Type} (C : Ctx) (hok : CtxOK C) {H : List (BitVec 64)} {s : AState} {Γ : Env} {M : Mem}
    {D : List MlS} {a : α} {R : α → BitVec 64 → AState → PState σ → Prop}
    (L oy c : Nat) (xs : List (BitVec 64)) (xv : BitVec 64)
    (hD : lCn ∈ D ∧ lW ∈ D ∧ lSrc ∈ D ∧ lDst ∈ D ∧ lCi ∈ D ∧ lCz ∈ D)
    (hy : Γ.get lY = some (cellA C oy)) (hx : Γ.get aX = some xv) (hcap : CapAt H L oy xs c) (hL : L ≤ H.length)
    (hz : Γ.get lCz = none)
    (hR : ∀ H' o' c' (t : PState σ), H.length ≤ H'.length →
      (∀ j, j < H.length → H'[j]? ≠ H[j]? → L ≤ oy ∧ oy ≤ j ∧ j ≤ oy + c) →
      ((o' = oy ∧ c' = c) ∨ H.length ≤ o') → CapAt H' L o' (xs ++ [xv]) c' → SR (ctxH C H') s t →
      R a (cellA C o') s t) :
    SpecR (Inv (σ := σ) (ctxH C H) s Γ M D) (pushCP C) s (pure a) R := by
  have hblk := hcap.1
  have hlen := blkAt_len hblk
  have hkc := capAt_le hcap
  have hfp := capAt_fp hcap
  obtain ⟨hol, hv0⟩ := blkAt_get0 hblk
  refine specR_heapLoadI (C := ctxH C H) lCn (vv lY) oy hol hD.1 (by simp [hy, cellA, ctxH]) ?_
  rw [show (ctxH C H).H[oy]'hol = BitVec.ofNat 64 xs.length from hv0]
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
  have hlay := hok.heapLay
  have hHN' : H.length ≤ C.HN := hHN
  by_cases hX : (BitVec.ofNat 64 xs.length &&& BitVec.ofNat 64 xs.length - 1#64) = 0#64
  · -- full (or the test says so): a fresh block of `2k + 1` data cells
    refine specR_ifI _ 1 (by simp +decide [sev, hX, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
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
    refine specR_heapStoreI (ctxOK_H hok (H2 ++ ws)) (vv lW) (.op .add [vv lCn, .const 1]) H2.length hq0
      (BitVec.ofNat 64 (xs.length + 1)) (by simp +decide [cellA, ctxH]) (by simp +decide [sev]; exact word_add1_eq _) ?_
    generalize hB : (ctxH C (H2 ++ ws)).H.set H2.length (BitVec.ofNat 64 (xs.length + 1)) = B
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
    have hq2 : H2.length + 1 + xs.length < (ctxH C F).H.length := by show _ < F.length; omega
    refine specR_heapStoreI (ctxOK_H hok F) (vv lDst) (vv aX) (H2.length + 1 + xs.length) hq2 xv (by simp +decide; rfl)
      (by simp +decide [hx]) ?_
    generalize hG : (ctxH C F).H.set (H2.length + 1 + xs.length) xv = G
    have hGlen : G.length = H2.length + (2 * xs.length + 2) := by
      rw [← hG]; show (F.set _ _).length = _; simp; omega
    refine specR_returnI (vv lW) (cellA C H2.length) (by simp +decide <;> rfl) (fun t ht => ?_)
    have hFg : ∀ k, F[k]? = if H2.length + 1 ≤ k ∧ k < H2.length + 1 + xs.length ∧ k < B.length
        then some (xs.getD (k - (H2.length + 1)) 0) else B[k]? := by
      intro k; rw [← hF, fillI_get?]
    have hGg : ∀ k, k ≠ H2.length + 1 + xs.length → G[k]? = F[k]? := by
      intro k hk; rw [← hG]; exact List.getElem?_set_ne (Ne.symm hk)
    have hpre : H <+: G := by
      refine hp2'.trans (prefix_of_get? (by omega) (fun k hk => ?_))
      rw [hGg k (by omega), hFg k, ite_eq_right (by omega), ← hB]
      show ((H2 ++ ws).set _ _)[k]? = _
      rw [List.getElem?_set_ne (by omega), List.getElem?_append_left hk]
    have hblkG : BlkAt G H2.length (xs ++ [xv]) := by
      refine ⟨?_, fun i hi => ?_⟩
      · rw [hGg _ (by omega), hFg, ite_eq_right (by omega), ← hB]
        show ((H2 ++ ws).set _ _)[H2.length]? = _
        rw [List.getElem?_set_self (by simp; omega)]; simp
      · simp only [List.length_append, List.length_cons, List.length_nil] at hi
        by_cases hil : i < xs.length
        · rw [hGg _ (by omega), hFg, ite_eq_left ⟨by omega, by omega, by omega⟩]
          simp [List.getD_eq_getElem?_getD, show H2.length + 1 + i - (H2.length + 1) = i by omega, hil,
            List.getElem_append_left hil]
        · have : i = xs.length := by omega
          subst this
          rw [← hG]; show (F.set _ _)[_]? = _
          rw [List.getElem?_set_self (by omega)]; simp
    let c' := if xs.length = 0 then 1 else if xs.length = c then 2 * xs.length else c
    have hc' : CInv (xs ++ [xv]).length c' ∧ c' ≤ 2 * xs.length + 1 := by
      simp only [List.length_append, List.length_cons, List.length_nil, c']
      by_cases h0 : xs.length = 0
      · rw [ite_eq_left h0, h0]; exact ⟨Or.inr ⟨⟨0, rfl⟩, by omega, by omega⟩, by omega⟩
      rw [ite_eq_right h0]
      by_cases hk : xs.length = c
      · rw [ite_eq_left hk]
        rcases hcap.2.1 with ⟨h1, _⟩ | ⟨⟨e, he⟩, _, _⟩
        · omega
        · refine ⟨Or.inr ⟨⟨e + 1, by rw [Nat.pow_succ]; omega⟩, by omega, by omega⟩, by omega⟩
      · rw [ite_eq_right hk]
        rcases hcap.2.1 with ⟨h1, _⟩ | ⟨hp, h1, h2⟩
        · omega
        · exact ⟨Or.inr ⟨hp, by omega, by omega⟩, by omega⟩
    refine hR G H2.length c' _ (by omega) (fun j hj hne => absurd (prefix_get?' hpre hj) hne)
      (Or.inr hH12) ⟨hblkG, hc'.1, fun _ => ⟨by omega, by omega⟩⟩ (sr_of_eq ht.sr rfl rfl rfl rfl)
  · -- room left: write in place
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
    obtain ⟨hLo, hfp'⟩ := hcap.2.2 hkc'
    have hq : oy + 1 + xs.length < (ctxH C H).H.length := by show _ < H.length; omega
    refine specR_heapStoreI (ctxOK_H hok H) _ (vv aX) (oy + 1 + xs.length) hq xv
      (by simp +decide [sev, hy]; exact capA_inplace C oy xs.length (by omega)) (by simp +decide [hx]) ?_
    have hq1 : oy < (ctxH C ((ctxH C H).H.set (oy + 1 + xs.length) xv)).H.length := by
      show oy < (H.set _ _).length; simp; omega
    refine specR_heapStoreI (ctxOK_H hok _) (vv lY) (.op .add [vv lCn, .const 1]) oy hq1
      (BitVec.ofNat 64 (xs.length + 1)) (by simp +decide [hy]; rfl) (by simp +decide [sev]; exact word_add1_eq _) ?_
    refine specR_returnI (vv lY) (cellA C oy) (by simp +decide [hy]) (fun t ht => ?_)
    have hGg : ∀ j, ((H.set (oy + 1 + xs.length) xv).set oy (BitVec.ofNat 64 (xs.length + 1)))[j]? =
        if j = oy then (if j < H.length then some (BitVec.ofNat 64 (xs.length + 1)) else none)
        else if j = oy + 1 + xs.length then (if j < H.length then some xv else none) else H[j]? := by
      intro j
      simp only [List.getElem?_set, List.length_set]
      by_cases h1 : oy = j
      · subst h1; simp; try (intro h; exfalso; omega)
      · by_cases h2 : oy + 1 + xs.length = j
        · subst h2; simp [show oy + 1 + xs.length ≠ oy by omega]; try (intro h; exfalso; omega)
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    refine hR ((H.set (oy + 1 + xs.length) xv).set oy (BitVec.ofNat 64 (xs.length + 1))) oy c _ (by simp)
      (fun j hj hne => ?_) (Or.inl ⟨rfl, rfl⟩) ⟨⟨?_, fun i hi => ?_⟩, ?_, fun _ => ⟨hLo, by simp; omega⟩⟩
      (sr_of_eq ht.sr rfl rfl rfl rfl)
    · rw [hGg j] at hne
      refine ⟨hLo, ?_, ?_⟩
      · by_cases h1 : j = oy
        · omega
        · by_cases h2 : j = oy + 1 + xs.length
          · omega
          · rw [ite_eq_right h1, ite_eq_right h2] at hne; exact absurd rfl hne
      · by_cases h1 : j = oy
        · omega
        · by_cases h2 : j = oy + 1 + xs.length
          · omega
          · rw [ite_eq_right h1, ite_eq_right h2] at hne; exact absurd rfl hne
    · rw [hGg, ite_eq_left rfl, ite_eq_left (by omega)]; simp
    · simp only [List.length_append, List.length_cons, List.length_nil] at hi
      rw [hGg, ite_eq_right (by omega)]
      by_cases hil : i < xs.length
      · rw [ite_eq_right (by omega), hblk.2 i hil, List.getElem_append_left hil]
      · have : i = xs.length := by omega
        subst this
        rw [ite_eq_left rfl, ite_eq_left (by omega)]; simp
    · simp only [List.length_append, List.length_cons, List.length_nil]
      rcases hcap.2.1 with ⟨h1, _⟩ | ⟨hp, h1, h2⟩
      · omega
      · exact Or.inr ⟨hp, by omega, by omega⟩

def fPushC := ofString "pushCapWord"
def pcBody (C : Ctx) : ProgHOL 64 := prologue appLocals (pushCP C)

/-- The post of `pushCapWord`: the new block, the frame (`H'` keeps the old image except, when the block was
not full, the old block's own footprint), and where the new block lies (in place, or fresh). -/
def PostPC (C : Ctx) (s : AState) (L oy c : Nat) (ys : List (BitVec 64)) (w : BitVec 64) (s' : AState)
    (st : PState σ) : Prop :=
  s' = s ∧ ∃ H' o' c', w = cellA C o' ∧ C.H.length ≤ H'.length ∧
    (∀ j, j < C.H.length → H'[j]? ≠ C.H[j]? → L ≤ oy ∧ oy ≤ j ∧ j ≤ oy + c) ∧
    ((o' = oy ∧ c' = c) ∨ C.H.length ≤ o') ∧ CapAt H' L o' ys c' ∧ SR (ctxH C H') s' st

theorem postPC_locals (C : Ctx) (s : AState) (L oy c : Nat) : ∀ (a : List (BitVec 64)) w s' (st : PState σ)
    (Lc : HolFiniteMapExact MlS (ValueHOL 64)), PostPC C s L oy c a w s' st →
      PostPC C s L oy c a w s' { st with locals := Lc } :=
  fun _ _ _ _ _ ⟨h1, H', o', c', h2, h3, h4, h5, h6, h7⟩ =>
    ⟨h1, H', o', c', h2, h3, h4, h5, h6, sr_of_eq h7 rfl rfl rfl rfl⟩

theorem pc_spec (C : Ctx) (hok : CtxOK C) (s : AState) (L oy c : Nat) (xs : List (BitVec 64)) (xv : BitVec 64)
    (hL : L ≤ C.H.length) (hcap : CapAt C.H L oy xs c) :
    SpecR (σ := σ) (Pre C s (appParams.zip [cellA C oy, xv])) (pcBody C) s (pure (xs ++ [xv]))
      (PostPC C s L oy c) := by
  refine specR_prologue (postPC_locals C s L oy c) (app_none C _) ?_
  exact pushC_spec (H := C.H) C hok L oy c xs xv (by decide) (by simp +decide [Env.get, appParams, ctxEnv])
    (by simp +decide [Env.get, appParams, ctxEnv]) hcap hL (by simp +decide [Env.get, appParams, ctxEnv])
    (fun H' o' c' t hl hf hd hc hsr => ⟨rfl, H', o', c', rfl, hl, hf, hd, hc, hsr⟩)

/-- Calling `pushCapWord`. -/
theorem specR_callPC {β : Type} {C : Ctx} (hok : CtxOK C)
    (hcp : C.code.lookup fPushC = some (appParams.map (fun p => (p, ShapeHOL.one)), pcBody C, .one))
    {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64} {m : AM β}
    {R : β → BitVec 64 → AState → PState σ → Prop} (x : MlS) (ey ex : ExpHOL 64) (L oy c : Nat)
    (xs : List (BitVec 64)) (xv : BitVec 64) (hx : x ∈ D) (hL : L ≤ C.H.length) (hcap : CapAt C.H L oy xs c)
    (hey : sev Γ ey = some (cellA C oy)) (hex : sev Γ ex = some xv)
    (hk : ∀ (H' : List (BitVec 64)) o' c', C.H.length ≤ H'.length →
      (∀ j, j < C.H.length → H'[j]? ≠ C.H[j]? → L ≤ oy ∧ oy ≤ j ∧ j ≤ oy + c) →
      ((o' = oy ∧ c' = c) ∨ C.H.length ≤ o') → CapAt H' L o' (xs ++ [xv]) c' →
      SpecR (Inv (ctxH C H') s ((x, cellA C o') :: Γ) [] D) rest s m R) :
    SpecR (Inv C s Γ M D) (.seq (.call (some (some (.local, x), none)) fPushC [ey, ex]) rest) s m R := by
  refine specR_congr (m' := (pure (xs ++ [xv]) : AM (List (BitVec 64))) >>= fun _ => m) rfl ?_
  refine specR_callNIA x fPushC appParams [ey, ex] (pcBody C) [cellA C oy, xv] (by decide) rfl hx hcp
    ⟨hey, hex, trivial⟩
    (fun ys w s' st => (pure (xs ++ [xv]) : AM (List (BitVec 64))) s = .ok (ys, s') ∧ PostPC C s L oy c ys w s' st)
    (fun ys w s' H' => ys = xs ++ [xv] ∧ s' = s ∧ ∃ o' c', w = cellA C o' ∧ C.H.length ≤ H'.length ∧
      (∀ j, j < C.H.length → H'[j]? ≠ C.H[j]? → L ≤ oy ∧ oy ≤ j ∧ j ≤ oy + c) ∧
      ((o' = oy ∧ c' = c) ∨ C.H.length ≤ o') ∧ CapAt H' L o' ys c')
    (fun ys w s' st ⟨hrun, hs, H', o', c', hw, hl, hf, hd, hc, hsr⟩ => by
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨H', ⟨rfl, hs, o', c', hw, hl, hf, hd, hc⟩, hsr⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu appParams _ rfl hlk)
      (pc_spec C hok s L oy c xs xv hL hcap)))
    (fun ys w s' H' ⟨hys, hs, o', c', hw, hl, hf, hd, hc⟩ => ?_)
  subst hys hs hw
  exact hk H' o' c' hl hf hd hc

end

end ConPanqueque.T.ExPre
