import ConPanqueque.T.Ex.CapBlkF
import ConPanqueque.T.CallN
import ConPanqueque.T.Knot
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# Concatenating two blocks in one allocation

`blockCat(a, b, j)`: the block `xs ++ ys.drop j` (`xs` at `a`, `ys` at `b`, `j ≤ |ys|`) as one fresh block of
the exact size, filled by two copy loops. `appendBlock` (`T/Ind/NestGroup.lean`) used to push the words one at
a time through `appendWord`, a fresh copy per word (`O((|xs| + |ys|)²)` heap words); this is `O(|xs| + |ys|)`.
-/

namespace ConPanqueque.T.ExPre
open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.ExS ConPanqueque.T.ExI

def bcA := ofString "bc_a"
def bcB := ofString "bc_b"
def bcJ := ofString "bc_j"
def bcL := ofString "bc_l"
def bcM := ofString "bc_m"
def bcN := ofString "bc_n"
def fBlkCat := ofString "blockCat"

def bcParams : List MlS := [bcA, bcB, bcJ]
def bcLocals : List MlS := [bcL, bcM, bcN, lCn, lW, lSrc, lDst, lCi, lCz]

def bcBody (C : Ctx) : ProgHOL 64 := prologue bcLocals
  (.seq (.assign .local lCn (.load .one (vv bcA)))
  (.ite (.cmp .lower (vv lCn) (.const (BitVec.ofNat 64 (2 ^ 59))))
  (.seq (.assign .local bcL (.load .one (vv bcB)))
  (.seq (.assign .local bcM (.op .sub [vv bcL, vv bcJ]))
  (.seq (.assign .local bcN (.op .add [vv lCn, vv bcM]))
  (allocP C lW (.shift .lsl (.op .add [vv bcN, .const 1]) (.const 3))
  (.seq (.store (vv lW) (vv bcN))
  (.seq (.assign .local lSrc (.op .add [vv bcA, .const 8]))
  (.seq (.assign .local lDst (.op .add [vv lW, .const 8]))
  (.seq (.assign .local lCi (.const 0))
  (.seq copyLoop
  (.seq (.assign .local lCn (vv bcM))
  (.seq (.assign .local lSrc (.op .add [.op .add [vv bcB, .const 8], .shift .lsl (vv bcJ) (.const 3)]))
  (.seq (.assign .local lDst (vv lDst))
  (.seq (.assign .local lCi (.const 0))
  (.seq copyLoop
    (.return (vv lW)))))))))))))))) hang))

section
variable {σ : Type}

theorem bc_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ bcLocals → (ctxEnv C ++ bcParams.zip vals).get x = none :=
  Knot.params_none C bcLocals bcParams vals (by decide) (by decide)

/-- The post of `blockCat` (and `appendBlock`): the words in a block, past the image, the state kept. -/
def PostBC (C : Ctx) (s : AState) (r : List (BitVec 64)) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H' o, C.H <+: H' ∧ s' = s ∧ w = cellA C o ∧ C.H.length ≤ o ∧ BlkAt H' o r ∧ SR (ctxH C H') s' st

theorem bc_spec (C : Ctx) (hok : CtxOK C) (xs ys : List (BitVec 64)) (oa ob j : Nat) (H : List (BitVec 64))
    (s : AState) (hj : j ≤ ys.length) (hyl : ys.length < 2 ^ 58) (ha : BlkAt H oa xs) (hb : BlkAt H ob ys) :
    SpecR (σ := σ) (Pre (ctxH C H) s (bcParams.zip [cellA C oa, cellA C ob, BitVec.ofNat 64 j])) (bcBody C) s
      (pure (xs ++ ys.drop j) : AM (List (BitVec 64))) (PostBC (ctxH C H) s) := by
  refine specR_prologue (fun a w s' st L ⟨H', o, h1, h2, h3, h0, h4, hsr⟩ => ⟨H', o, h1, h2, h3, h0, h4,
    sr_of_eq hsr rfl rfl rfl rfl⟩) (bc_none _ _) ?_
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
  have hlay := hok.heapLay
  have hHN' : H.length ≤ C.HN := hHN
  have hla := blkAt_len ha
  have hlb := blkAt_len hb
  obtain ⟨hol, hv0⟩ := blkAt_get0 ha
  obtain ⟨hob, hw0⟩ := blkAt_get0 hb
  refine specR_heapLoadI (C := ctxH C H) lCn (vv bcA) oa hol (by decide)
    (by simp +decide [sev, Env.get, bcParams, ctxEnv]; rfl) ?_
  rw [show (ctxH C H).H[oa]'hol = BitVec.ofNat 64 xs.length from hv0]
  have hk64 : xs.length < 2 ^ 64 := by omega
  by_cases hbig : xs.length < 2 ^ 59
  case neg =>
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; rw [Nat.mod_eq_of_lt hk64]; omega) (fun h => absurd rfl h) (fun _ => specR_hangI)
  refine specR_ifI _ 1 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; rw [Nat.mod_eq_of_lt hk64]; omega) (fun _ => ?_) (fun h => absurd h (by decide))
  refine specR_heapLoadI (C := ctxH C H) bcL (vv bcB) ob hob (by decide)
    (by simp +decide [sev, Env.get, bcParams, ctxEnv]; rfl) ?_
  rw [show (ctxH C H).H[ob]'hob = BitVec.ofNat 64 ys.length from hw0]
  have hHl : (ctxH C H).H.length = H.length := rfl
  generalize hm : ys.length - j = m
  generalize hn : xs.length + m = n
  refine specR_assignI bcM _ (BitVec.ofNat 64 m) (by decide)
    (by simp +decide [sev, Env.get, bcParams, ctxEnv]; rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega), hm]) ?_
  refine specR_assignI bcN _ (BitVec.ofNat 64 n) (by decide)
    (by simp +decide [sev, Env.get]; rw [BitVec.ofNat_add_ofNat, hn]) ?_
  refine specR_allocI (C := ctxH C H) lW _ (n + 1) (by omega) (by decide) (fun v => ?_)
    (fun H2 ws hp2 hws hroom => ?_)
  · simp +decide [sev, Env.get]
    rw [shl_ofNat _ _ (by omega), BitVec.ofNat_add_ofNat]
    congr 1 <;> omega
  have hp2' : H <+: H2 := hp2
  have hH12 := hp2'.length_le
  have hroom' : H2.length + (n + 1) ≤ C.HN := hroom
  have hq0 : H2.length < (ctxH C (H2 ++ ws)).H.length := by show H2.length < (H2 ++ ws).length; simp; omega
  refine specR_heapStoreI (ctxOK_H hok (H2 ++ ws)) (vv lW) (vv bcN) H2.length hq0
    (BitVec.ofNat 64 n) (by simp +decide [cellA, ctxH, Env.get]) (by simp +decide [sev, Env.get]) ?_
  generalize hB : (ctxH C (H2 ++ ws)).H.set H2.length (BitVec.ofNat 64 n) = B
  have hBlen : B.length = H2.length + (n + 1) := by
    rw [← hB]; show ((H2 ++ ws).set _ _).length = _; simp [hws]
  have hBlo : ∀ k, k < H2.length → B[k]? = H2[k]? := by
    intro k hk
    rw [← hB]; show ((H2 ++ ws).set _ _)[k]? = _
    rw [List.getElem?_set_ne (by omega), List.getElem?_append_left hk]
  refine specR_assignI lSrc _ (cellA C (oa + 1)) (by decide)
    (by simp +decide [sev, Env.get, bcParams, ctxEnv]; exact cellA_add8 C oa) ?_
  refine specR_assignI lDst _ (cellA C (H2.length + 1)) (by decide)
    (by simp +decide [sev, Env.get]; exact cellA_add8 C _) ?_
  refine specR_assignI lCi (.const 0) (BitVec.ofNat 64 0) (by decide) rfl ?_
  have hsrc : ∀ i (hi : i < xs.length), B[oa + 1 + i]? = some xs[i] := by
    intro i hi
    rw [hBlo _ (by omega), prefix_get?' hp2' (by omega)]
    exact ha.2 i hi
  refine specR_copyI (C := C) hok B xs (oa + 1) (H2.length + 1) ⟨by decide, by decide, by decide, by decide⟩
    hsrc (by omega) (by omega) (by omega) (by simp +decide [Env.get]) (by decide)
    (by simp +decide [Env.get, bcParams, ctxEnv]) ?_
  generalize hF : fillI B xs (H2.length + 1) xs.length = F
  have hFlen : F.length = B.length := by rw [← hF, fillI_length]
  have hFg : ∀ k, F[k]? = if H2.length + 1 ≤ k ∧ k < H2.length + 1 + xs.length ∧ k < B.length
      then some (xs.getD (k - (H2.length + 1)) 0) else B[k]? := by
    intro k; rw [← hF, fillI_get?]
  refine specR_assignI lCn (vv bcM) (BitVec.ofNat 64 m) (by decide) (by simp +decide [sev, Env.get]) ?_
  refine specR_assignI lSrc _ (cellA C (ob + 1 + j)) (by decide)
    (by simp +decide [sev, Env.get, bcParams, ctxEnv]; rw [shl_ofNat _ _ (by omega)]; apply BitVec.eq_of_toNat_eq; simp [cellA, BitVec.toNat_add]; omega) ?_
  refine specR_assignI lDst (vv lDst) (cellA C (H2.length + 1 + xs.length)) (by decide)
    (by simp +decide [sev, Env.get]) ?_
  refine specR_assignI lCi (.const 0) (BitVec.ofNat 64 0) (by decide) rfl ?_
  have hdl : (ys.drop j).length = m := by simp; omega
  have hsrc2 : ∀ i (hi : i < (ys.drop j).length), F[ob + 1 + j + i]? = some (ys.drop j)[i] := by
    intro i hi
    rw [hdl] at hi
    rw [hFg, ite_eq_right (by omega), hBlo _ (by omega), prefix_get?' hp2' (by omega),
      show ob + 1 + j + i = ob + 1 + (j + i) by omega, hb.2 (j + i) (by omega)]
    simp
  refine specR_copyI (C := C) hok F (ys.drop j) (ob + 1 + j) (H2.length + 1 + xs.length)
    ⟨by decide, by decide, by decide, by decide⟩ hsrc2 (by omega) (by omega) (by omega)
    (by simp +decide [Env.get]; rw [hm]) (by decide) (by simp +decide [Env.get, bcParams, ctxEnv]) ?_
  generalize hG : fillI F (ys.drop j) (H2.length + 1 + xs.length) (ys.drop j).length = G
  have hGlen : G.length = F.length := by rw [← hG, fillI_length]
  have hGg : ∀ k, G[k]? = if H2.length + 1 + xs.length ≤ k ∧ k < H2.length + 1 + xs.length + (ys.drop j).length ∧
      k < F.length then some ((ys.drop j).getD (k - (H2.length + 1 + xs.length)) 0) else F[k]? := by
    intro k; rw [← hG, fillI_get?]
  refine specR_returnI (vv lW) (cellA C H2.length) (by simp +decide [Env.get]; rfl) (fun t ht => ?_)
  refine ⟨G, H2.length, ?_, rfl, rfl, hH12, ⟨?_, fun i hi => ?_⟩, sr_of_eq ht.sr rfl rfl rfl rfl⟩
  · refine hp2'.trans (prefix_of_get? (by omega) (fun k hk => ?_))
    rw [hGg, ite_eq_right (by omega), hFg, ite_eq_right (by omega), hBlo k hk]
  · rw [hGg, ite_eq_right (by omega), hFg, ite_eq_right (by omega), ← hB]
    show ((H2 ++ ws).set _ _)[H2.length]? = _
    rw [List.getElem?_set_self (by simp; omega)]; simp only [List.length_append, hdl, hn]
  · simp only [List.length_append] at hi
    by_cases hil : i < xs.length
    · rw [hGg, ite_eq_right (by omega), hFg, ite_eq_left ⟨by omega, by omega, by omega⟩]
      simp [List.getD_eq_getElem?_getD, show H2.length + 1 + i - (H2.length + 1) = i by omega, hil,
        List.getElem_append_left hil]
    · rw [hGg, ite_eq_left ⟨by omega, by omega, by omega⟩]
      have hi3 : j + (i - xs.length) < ys.length := by simp at hi; omega
      simp [List.getD_eq_getElem?_getD, show H2.length + 1 + i - (H2.length + 1 + xs.length) = i - xs.length by omega,
        List.getElem_append_right (Nat.le_of_not_lt hil), List.getElem?_eq_getElem hi3]

end

end ConPanqueque.T.ExPre
