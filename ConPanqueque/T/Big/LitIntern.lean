import ConPanqueque.T.Big.Pow
import ConPanqueque.T.Core.ConstVal
import ConPanqueque.V.LitStrong
import ConPanqueque.T.Big.LitHash
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConPanqueque.Hash (natWords leanNatHash)
open ConRon.Arena

/-!
# Interning a literal from a value-heap block

`litBlk(x)`: `x` holds the block `[|limbs n|, limbs n…]`. The key `0 :: limbs n` is built in a fresh heap
block, its limbs copied by `copyHashLoop`, which on the way folds them into the literal's hash and into the
key hash's fold (`hashF (0 :: ws) = hashF ws`). The intern then takes the key hash as given (`rRestEH true`):
a big literal's words are read once before the probe, not three times. The key block is dead once the
intern returns (a miss copies it into the table's key heap), so the heap top goes back to the block's start
before the intern (`Ght := kb`): its cells are free again and the next literal reuses them.
-/

namespace ConPanqueque.T.Big

open ConPanqueque.T ConPanqueque.T.Ex
open ConPanqueque.V.Enc

def iLx := ofString "ilx"

@[simp] theorem lb_iLx_ne_lEn : iLx ≠ lEn := by decide
@[simp] theorem lb_iLx_ne_lNa : iLx ≠ lNa := by decide
@[simp] theorem lb_iLx_ne_lNn : iLx ≠ lNn := by decide
@[simp] theorem lb_iLx_ne_lSrc : iLx ≠ lSrc := by decide
@[simp] theorem lb_iLx_ne_lDst : iLx ≠ lDst := by decide
@[simp] theorem lb_iLx_ne_lCi : iLx ≠ lCi := by decide
@[simp] theorem lb_iLx_ne_lCz : iLx ≠ lCz := by decide
@[simp] theorem lb_iLx_ne_lCn : iLx ≠ lCn := by decide
@[simp] theorem lb_iLx_ne_lKb : iLx ≠ lKb := by decide
@[simp] theorem lb_iLx_ne_lDir : iLx ≠ lDir := by decide
@[simp] theorem lb_iLx_ne_lFle : iLx ≠ lFle := by decide
@[simp] theorem lb_lEn_ne_iLx : lEn ≠ iLx := by decide
@[simp] theorem lb_lEn_ne_lNa : lEn ≠ lNa := by decide
@[simp] theorem lb_lEn_ne_lNn : lEn ≠ lNn := by decide
@[simp] theorem lb_lEn_ne_lSrc : lEn ≠ lSrc := by decide
@[simp] theorem lb_lEn_ne_lDst : lEn ≠ lDst := by decide
@[simp] theorem lb_lEn_ne_lCi : lEn ≠ lCi := by decide
@[simp] theorem lb_lEn_ne_lCz : lEn ≠ lCz := by decide
@[simp] theorem lb_lEn_ne_lCn : lEn ≠ lCn := by decide
@[simp] theorem lb_lEn_ne_lKb : lEn ≠ lKb := by decide
@[simp] theorem lb_lEn_ne_lDir : lEn ≠ lDir := by decide
@[simp] theorem lb_lEn_ne_lFle : lEn ≠ lFle := by decide
@[simp] theorem lb_lNa_ne_iLx : lNa ≠ iLx := by decide
@[simp] theorem lb_lNa_ne_lEn : lNa ≠ lEn := by decide
@[simp] theorem lb_lNa_ne_lNn : lNa ≠ lNn := by decide
@[simp] theorem lb_lNa_ne_lSrc : lNa ≠ lSrc := by decide
@[simp] theorem lb_lNa_ne_lDst : lNa ≠ lDst := by decide
@[simp] theorem lb_lNa_ne_lCi : lNa ≠ lCi := by decide
@[simp] theorem lb_lNa_ne_lCz : lNa ≠ lCz := by decide
@[simp] theorem lb_lNa_ne_lCn : lNa ≠ lCn := by decide
@[simp] theorem lb_lNa_ne_lKb : lNa ≠ lKb := by decide
@[simp] theorem lb_lNa_ne_lDir : lNa ≠ lDir := by decide
@[simp] theorem lb_lNa_ne_lFle : lNa ≠ lFle := by decide
@[simp] theorem lb_lNn_ne_iLx : lNn ≠ iLx := by decide
@[simp] theorem lb_lNn_ne_lEn : lNn ≠ lEn := by decide
@[simp] theorem lb_lNn_ne_lNa : lNn ≠ lNa := by decide
@[simp] theorem lb_lNn_ne_lSrc : lNn ≠ lSrc := by decide
@[simp] theorem lb_lNn_ne_lDst : lNn ≠ lDst := by decide
@[simp] theorem lb_lNn_ne_lCi : lNn ≠ lCi := by decide
@[simp] theorem lb_lNn_ne_lCz : lNn ≠ lCz := by decide
@[simp] theorem lb_lNn_ne_lCn : lNn ≠ lCn := by decide
@[simp] theorem lb_lNn_ne_lKb : lNn ≠ lKb := by decide
@[simp] theorem lb_lNn_ne_lDir : lNn ≠ lDir := by decide
@[simp] theorem lb_lNn_ne_lFle : lNn ≠ lFle := by decide
@[simp] theorem lb_lSrc_ne_iLx : lSrc ≠ iLx := by decide
@[simp] theorem lb_lSrc_ne_lEn : lSrc ≠ lEn := by decide
@[simp] theorem lb_lSrc_ne_lNa : lSrc ≠ lNa := by decide
@[simp] theorem lb_lSrc_ne_lNn : lSrc ≠ lNn := by decide
@[simp] theorem lb_lSrc_ne_lDst : lSrc ≠ lDst := by decide
@[simp] theorem lb_lSrc_ne_lCi : lSrc ≠ lCi := by decide
@[simp] theorem lb_lSrc_ne_lCz : lSrc ≠ lCz := by decide
@[simp] theorem lb_lSrc_ne_lCn : lSrc ≠ lCn := by decide
@[simp] theorem lb_lSrc_ne_lKb : lSrc ≠ lKb := by decide
@[simp] theorem lb_lSrc_ne_lDir : lSrc ≠ lDir := by decide
@[simp] theorem lb_lSrc_ne_lFle : lSrc ≠ lFle := by decide
@[simp] theorem lb_lDst_ne_iLx : lDst ≠ iLx := by decide
@[simp] theorem lb_lDst_ne_lEn : lDst ≠ lEn := by decide
@[simp] theorem lb_lDst_ne_lNa : lDst ≠ lNa := by decide
@[simp] theorem lb_lDst_ne_lNn : lDst ≠ lNn := by decide
@[simp] theorem lb_lDst_ne_lSrc : lDst ≠ lSrc := by decide
@[simp] theorem lb_lDst_ne_lCi : lDst ≠ lCi := by decide
@[simp] theorem lb_lDst_ne_lCz : lDst ≠ lCz := by decide
@[simp] theorem lb_lDst_ne_lCn : lDst ≠ lCn := by decide
@[simp] theorem lb_lDst_ne_lKb : lDst ≠ lKb := by decide
@[simp] theorem lb_lDst_ne_lDir : lDst ≠ lDir := by decide
@[simp] theorem lb_lDst_ne_lFle : lDst ≠ lFle := by decide
@[simp] theorem lb_lCi_ne_iLx : lCi ≠ iLx := by decide
@[simp] theorem lb_lCi_ne_lEn : lCi ≠ lEn := by decide
@[simp] theorem lb_lCi_ne_lNa : lCi ≠ lNa := by decide
@[simp] theorem lb_lCi_ne_lNn : lCi ≠ lNn := by decide
@[simp] theorem lb_lCi_ne_lSrc : lCi ≠ lSrc := by decide
@[simp] theorem lb_lCi_ne_lDst : lCi ≠ lDst := by decide
@[simp] theorem lb_lCi_ne_lCz : lCi ≠ lCz := by decide
@[simp] theorem lb_lCi_ne_lCn : lCi ≠ lCn := by decide
@[simp] theorem lb_lCi_ne_lKb : lCi ≠ lKb := by decide
@[simp] theorem lb_lCi_ne_lDir : lCi ≠ lDir := by decide
@[simp] theorem lb_lCi_ne_lFle : lCi ≠ lFle := by decide
@[simp] theorem lb_lCz_ne_iLx : lCz ≠ iLx := by decide
@[simp] theorem lb_lCz_ne_lEn : lCz ≠ lEn := by decide
@[simp] theorem lb_lCz_ne_lNa : lCz ≠ lNa := by decide
@[simp] theorem lb_lCz_ne_lNn : lCz ≠ lNn := by decide
@[simp] theorem lb_lCz_ne_lSrc : lCz ≠ lSrc := by decide
@[simp] theorem lb_lCz_ne_lDst : lCz ≠ lDst := by decide
@[simp] theorem lb_lCz_ne_lCi : lCz ≠ lCi := by decide
@[simp] theorem lb_lCz_ne_lCn : lCz ≠ lCn := by decide
@[simp] theorem lb_lCz_ne_lKb : lCz ≠ lKb := by decide
@[simp] theorem lb_lCz_ne_lDir : lCz ≠ lDir := by decide
@[simp] theorem lb_lCz_ne_lFle : lCz ≠ lFle := by decide
@[simp] theorem lb_lCn_ne_iLx : lCn ≠ iLx := by decide
@[simp] theorem lb_lCn_ne_lEn : lCn ≠ lEn := by decide
@[simp] theorem lb_lCn_ne_lNa : lCn ≠ lNa := by decide
@[simp] theorem lb_lCn_ne_lNn : lCn ≠ lNn := by decide
@[simp] theorem lb_lCn_ne_lSrc : lCn ≠ lSrc := by decide
@[simp] theorem lb_lCn_ne_lDst : lCn ≠ lDst := by decide
@[simp] theorem lb_lCn_ne_lCi : lCn ≠ lCi := by decide
@[simp] theorem lb_lCn_ne_lCz : lCn ≠ lCz := by decide
@[simp] theorem lb_lCn_ne_lKb : lCn ≠ lKb := by decide
@[simp] theorem lb_lCn_ne_lDir : lCn ≠ lDir := by decide
@[simp] theorem lb_lCn_ne_lFle : lCn ≠ lFle := by decide
@[simp] theorem lb_lKb_ne_iLx : lKb ≠ iLx := by decide
@[simp] theorem lb_lKb_ne_lEn : lKb ≠ lEn := by decide
@[simp] theorem lb_lKb_ne_lNa : lKb ≠ lNa := by decide
@[simp] theorem lb_lKb_ne_lNn : lKb ≠ lNn := by decide
@[simp] theorem lb_lKb_ne_lSrc : lKb ≠ lSrc := by decide
@[simp] theorem lb_lKb_ne_lDst : lKb ≠ lDst := by decide
@[simp] theorem lb_lKb_ne_lCi : lKb ≠ lCi := by decide
@[simp] theorem lb_lKb_ne_lCz : lKb ≠ lCz := by decide
@[simp] theorem lb_lKb_ne_lCn : lKb ≠ lCn := by decide
@[simp] theorem lb_lKb_ne_lDir : lKb ≠ lDir := by decide
@[simp] theorem lb_lKb_ne_lFle : lKb ≠ lFle := by decide
@[simp] theorem lb_lDir_ne_iLx : lDir ≠ iLx := by decide
@[simp] theorem lb_lDir_ne_lEn : lDir ≠ lEn := by decide
@[simp] theorem lb_lDir_ne_lNa : lDir ≠ lNa := by decide
@[simp] theorem lb_lDir_ne_lNn : lDir ≠ lNn := by decide
@[simp] theorem lb_lDir_ne_lSrc : lDir ≠ lSrc := by decide
@[simp] theorem lb_lDir_ne_lDst : lDir ≠ lDst := by decide
@[simp] theorem lb_lDir_ne_lCi : lDir ≠ lCi := by decide
@[simp] theorem lb_lDir_ne_lCz : lDir ≠ lCz := by decide
@[simp] theorem lb_lDir_ne_lCn : lDir ≠ lCn := by decide
@[simp] theorem lb_lDir_ne_lKb : lDir ≠ lKb := by decide
@[simp] theorem lb_lDir_ne_lFle : lDir ≠ lFle := by decide
@[simp] theorem lb_lFle_ne_iLx : lFle ≠ iLx := by decide
@[simp] theorem lb_lFle_ne_lEn : lFle ≠ lEn := by decide
@[simp] theorem lb_lFle_ne_lNa : lFle ≠ lNa := by decide
@[simp] theorem lb_lFle_ne_lNn : lFle ≠ lNn := by decide
@[simp] theorem lb_lFle_ne_lSrc : lFle ≠ lSrc := by decide
@[simp] theorem lb_lFle_ne_lDst : lFle ≠ lDst := by decide
@[simp] theorem lb_lFle_ne_lCi : lFle ≠ lCi := by decide
@[simp] theorem lb_lFle_ne_lCz : lFle ≠ lCz := by decide
@[simp] theorem lb_lFle_ne_lCn : lFle ≠ lCn := by decide
@[simp] theorem lb_lFle_ne_lKb : lFle ≠ lKb := by decide
@[simp] theorem lb_lFle_ne_lDir : lFle ≠ lDir := by decide

def litBlkLocals : List MlS := lEn :: lNn :: lFw :: lHx :: lHv :: LitHash.lhR :: bvarScratch

def litBlkBody (_C : Ctx) : ProgHOL 64 :=
  prologue litBlkLocals
   (.seq (.assign .local lNn (.load .one (vv iLx)))
   (.seq (.assign .local lEn (.op .add [vv lNn, .const 1]))
   (.seq (.call (some (some (.local, LitHash.lhR), none)) LitHash.fLitHash [vv iLx])
   (.seq (.assign .local lHv (.load .one (vv LitHash.lhR)))
   (.seq (.assign .local lFw (.load .one (.op .add [vv LitHash.lhR, .const 8])))
   (.seq (.assign .local lKb (.op .add [vv LitHash.lhR, .const 16]))
   (.seq (.assign .local lHx (finE (vv lFw)))
   (.seq (.assign .global gHt (vv LitHash.lhR))
   (eLitTail (rRestEH true 17 (vv lEn) lFle))))))))))

theorem cellA_off (C : Ctx) (o j : Nat) : cellA C o + BitVec.ofNat 64 (8 * j) = C.HB + BitVec.ofNat 64 (8 * (o + j)) := by
  unfold cellA; rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega

/-- A heap range as the key region of the literal intern. -/
theorem sepK_heap {C : Ctx} (hok : CtxOK C) (o w : Nat) (hw : o + w ≤ C.HN) :
    SepK C.L C.FLn C.FLl C.FLs C.FLe (cellA C o) w 17 :=
  ⟨hok.sepLit.pow, hok.sepLit.cap, hok.sepLit.dis, hok.sepLit.oth,
    fun k' tier m h1 h2 h3 => ⟨(hok.sepLit.dsc k' tier m h1 h2 h3).1, (hok.sepLit.dsc k' tier m h1 h2 h3).2.1,
      fun j hj => by rw [cellA_off]; exact (hok.dirHeap (o + j) k' tier m (by omega) h1 h2 h3).symm⟩,
    fun F hF => ⟨(hok.sepLit.fls F hF).1, (hok.sepLit.fls F hF).2.1,
      fun j hj => by rw [cellA_off]; exact (hok.flHeap (o + j) F (by omega) hF).symm⟩,
    fun j k' tier hj h1 h2 hin => hok.heapOut (o + j) (by omega) ⟨k', tier, h1, h2, by rw [← cellA_off]; exact hin⟩⟩

section
variable {σ : Type}

theorem litBlk_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hlh : C.code.lookup LitHash.fLitHash = some ([(LitHash.lhX, .one)], LitHash.lhBody C, .one))
    (s : AState) (n o : Nat) (hb : BlkAt C.H o (limbs n)) :
    SpecR (Pre (σ := σ) C s [(iLx, cellA C o)]) (litBlkBody C) s (internE (.lit (.natVal n))) (Knot.PostK C) := by
  refine specR_prologue (Knot.postK_locals C) (fun x hx => ?_) ?_
  · simp only [litBlkLocals, bvarScratch, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have hbl := blkAt_len hb
  have hl0 : C.H[o]? = some (BitVec.ofNat 64 (limbs n).length) := by simpa using hb.1
  refine UD.specR_heapLoadI' lNn (vv iLx) o _ hl0 (by decide) (by simp +decide [Env.get, ctxEnv]) ?_
  refine specR_assignI lEn _ (BitVec.ofNat 64 ((limbs n).length + 1)) (by decide)
    (by simp [sev]; exact word_add1_eq _) ?_
  generalize hL : (limbs n).length = len at hbl hl0
  -- the copy and the hashes, in `litHash`
  refine specR_congr (m' := (pure n : AM Nat) >>= fun _ => internE (.lit (.natVal n))) rfl ?_
  refine specR_callNIH LitHash.lhR LitHash.fLitHash [LitHash.lhX] [vv iLx] (LitHash.lhBody C) [cellA C o]
    (by decide) rfl (by decide) hlh ⟨by simp +decide [sev, Env.get, ctxEnv], trivial⟩
    (fun tt w s' st => (pure n : AM Nat) s = .ok (tt, s') ∧ LitHash.PostLH C s tt w s' st)
    (fun tt w s' H2 => tt = n ∧ s' = s ∧ ∃ H1, C.H <+: H1 ∧ H1 <+: H2 ∧ w = cellA C H1.length ∧
      ∀ k, k < (limbs n).length + 3 → H2[H1.length + k]? = (LitHash.lhBlk n)[k]?)
    (fun tt w s' st ⟨hrun, H1, H2, h1, h2, hw, hblk, hs, hsr⟩ => by
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨H2, h1.trans h2, ⟨rfl, hs, H1, h1, h2, hw, hblk⟩, hs ▸ hsr⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu [LitHash.lhX] [cellA C o] rfl hlk)
      (LitHash.lh_spec C hok s n o hb)))
    (fun tt w s' H2 _ ⟨htt, hs, H1, hpre, h12, hw, hblk⟩ => ?_)
  subst tt s' w
  rw [hL] at hblk
  have hb0 := hblk 0 (by omega)
  have hb1 := hblk 1 (by omega)
  simp only [LitHash.lhBlk, Nat.add_zero, List.getElem?_cons_zero, List.getElem?_cons_succ] at hb0 hb1
  refine UD.specR_heapLoadI' lHv (vv LitHash.lhR) H1.length _ hb0 (by decide) (by simp +decide [sev, Env.get]; rfl) ?_
  refine UD.specR_heapLoadI' lFw _ (H1.length + 1) _ hb1 (by decide)
    (by simp +decide [sev, Env.get]; exact cellA_add8 C _) ?_
  refine specR_assignI lKb _ (cellA C (H1.length + 2)) (by decide)
    (by simp +decide [sev, Env.get]; exact LitHash.cellA_addK C _ 2) ?_
  have hfin : finW (hashF (limbs n)) = hashW (Enc.encLit ⟨.natVal n⟩) := by
    show finW (hashF (limbs n)) = finW (hashF (0 :: limbs n)); rw [hashF_cons0]
  refine specR_step (step_finI lHx lFw (hashF (limbs n)) (by decide) (by simp +decide [Env.get])) ?_
  rw [hfin]
  intro t ht
  obtain ⟨Hh, hp, ha⟩ := ht.sr.heap
  have hp' : H2 <+: Hh := hp
  have hcap' := hok.heapCap
  have hHh : Hh.length ≤ C.HN := ha.len
  have hbf : ∀ k (hk : k < len + 1), H2[H1.length + 2 + k]? = some ((0 :: limbs n)[k]'(by simp; omega)) := by
    intro k hk
    rw [show H1.length + 2 + k = H1.length + (k + 2) by omega, hblk (k + 2) (by omega)]
    simp only [LitHash.lhBlk, List.getElem?_cons_succ]
    exact List.getElem?_eq_getElem _
  have hH2 : H1.length + 2 + len < H2.length := by
    have := hbf len (by omega); exact (List.getElem?_eq_some_iff.mp this).1
  have hK' : Words t (cellA C (H1.length + 2)) (0 :: limbs n) := by
    intro k hk
    simp only [List.length_cons] at hk
    rw [cellA_off]
    refine ⟨ha.dom (H1.length + 2 + k) (show H1.length + 2 + k < C.HN by have := hp'.length_le; omega), ?_⟩
    have hlk : H1.length + 2 + k < Hh.length := by have := hp'.length_le; omega
    have hv : t.memory (C.HB + BitVec.ofNat 64 (8 * (H1.length + 2 + k))) = .word (Hh[H1.length + 2 + k]'hlk) :=
      ha.val (H1.length + 2 + k) hlk
    rw [hv]
    congr 1
    have e1 : Hh[H1.length + 2 + k]? = H2[H1.length + 2 + k]? := by
      obtain ⟨r, hr⟩ := hp'; rw [← hr, List.getElem?_append_left (by omega)]
    apply Option.some_inj.mp
    rw [← List.getElem?_eq_getElem, e1, hbf k (by omega)]
  have hkey : Enc.encLit ⟨.natVal n⟩ = 0 :: limbs n := rfl
  have hK : Words t (cellA C (H1.length + 2)) (Enc.encLit ⟨.natVal n⟩) := hK'
  have hS := sepK_heap hok (H1.length + 2) (Enc.encLit ⟨.natVal n⟩).length
    (by rw [hkey]; simp only [List.length_cons]; have := hp'.length_le; omega)
  have hw : ∀ y, y ∈ bvarScratch → ∃ w, t.locals.lookup y = some (.val (.word w)) :=
    fun y hy => ht.decl y (List.mem_append_right _ (by simp only [litBlkLocals]; simp [hy]))
  have hh : (foldW (natWords n)) = ConLeche.Literal.hash (.natVal n) := by
    show _ = ConLeche.natHash n; rw [natHash_eq ra, leanNatHash_foldW]
  have hrv : t.locals.lookup LitHash.lhR = some (.val (.word (cellA C H1.length))) :=
    ht.env _ _ (by simp +decide [Env.get])
  have hpH : H1 <+: Hh := h12.trans hp'
  have htop : t.globals.lookup gHt = some (.val (.word (C.HB + BitVec.ofNat 64 (8 * Hh.length)))) := ha.top
  rw [seq_normal _ (assign_ok t .global gHt _ (.val (.word (cellA C H1.length))) (eval_vv t LitHash.lhR _ hrv)
    (by simp [isValidValueHOLFinite, lookupKvarHOLFinite, htop, shapeOfHOLExact, shapeEqHOL]))]
  let t2 := setKvarHOLFinite .global gHt (.val (.word (cellA C H1.length))) t
  have hgl : ∀ y, y ≠ gHt → t2.globals.lookup y = t.globals.lookup y := fun y hy => by
    simp [t2, setKvarHOLFinite, setGlobalHOLFinite, FUPDATE, Ne.symm hy]
  have hHA : HeapAt t2 C.HB C.HN H1 := by
    refine ⟨?_, by have := hpH.length_le; omega, ha.lay, fun i hi => ha.dom i hi, fun i hi => ?_,
      fun i hi => ha.words i hi⟩
    · show t2.globals.lookup gHt = some (.val (.word (cellA C H1.length)))
      simp [t2, setKvarHOLFinite, setGlobalHOLFinite, FUPDATE]
    · show t.memory _ = _
      exact (ha.val i (by have := hpH.length_le; omega)).trans (by rw [List.IsPrefix.getElem hpH hi])
  have hR2 : SRep t2 C.L C.FLn C.FLl C.FLs C.FLe s.store :=
    srep_frame ht.sr.rep ⟨rfl, rfl, rfl, rfl⟩ rfl (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
  rcases eLitTail_spec2H ra t2 C.L C.FLn C.FLl C.FLs C.FLe (cellA C (H1.length + 2)) s.store (.natVal n) hR2 hS hK
      (by rw [hkey]; simp; have := hp'.length_le; omega) hok.b0Lit hok.b1Lit (ht.env _ _ (by simp +decide [Env.get, ctxEnv]))
      (ht.env _ _ (by simp +decide [Env.get, ctxEnv, hkey, hL])) (by rw [← hh]; exact ht.env _ _ (by simp +decide [Env.get]))
      (ht.env _ _ (by simp +decide [Env.get, ctxEnv])) (ht.env _ _ (by simp +decide [Env.get, ctxEnv])) hw true
      (fun _ => ht.env _ _ (by simp +decide [Env.get])) with
    hs | ⟨hr, hsr, hc, hg, hd, _, hm⟩
  · exact Or.inl hs
  have hrun := internNodeE_lit s (.natVal n)
      (Nat.le_trans (tabAt_size_le hsr.e.p8) (hok.sepLit.cap 0 (by decide)))
      (Nat.le_trans (tabAt_size_le hsr.e.s8) (hok.sepLit.cap 1 (by decide)))
  right
  refine ⟨_, hr, (s.store.intern (.lit (.natVal n))).2, { s with store := (s.store.intern (.lit (.natVal n))).1 }, ?_,
    H1, ?_, rfl, ?_⟩
  · show internNodeE (.lit (.natVal n)) s = _
    exact hrun
  · exact hpre
  · exact ⟨hsr, by rw [hg, hgl _ (by decide)]; exact ht.sr.gdir, by rw [hg, hgl _ (by decide)]; exact ht.sr.gfln,
      by rw [hg, hgl _ (by decide)]; exact ht.sr.gfll,
      by rw [hg, hgl _ (by decide)]; exact ht.sr.gfls, by rw [hg, hgl _ (by decide)]; exact ht.sr.gfle,
      by rw [hg, hgl _ (by decide)]; exact ht.sr.gkb,
      by rw [hc]; exact ht.sr.code, fun j hj => by rw [hd]; exact ht.sr.kbuf j hj,
      fun mk => memoAtE_frame (ht.sr.memo mk) (fun c hc => hm c (hok.memoOut (.e mk) c hc))
        (fun k hk => hm _ (hok.mdescOut (.e mk) k hk)) hd,
      fun mk => memoAtNE_frame (ht.sr.memoN mk) (fun c hc => hm c (hok.memoOut (.n mk) c hc))
        (fun k hk => hm _ (hok.mdescOut (.n mk) k hk)) hd,
      fun mk => cacheAt_frame (ht.sr.cache mk) (fun c hc => hm c (hok.memoOut (.c mk) c hc))
        (fun k hk => hm _ (hok.mdescOut (.c mk) k hk)) hd,
      modeAt_frame ht.sr.mode (fun b mk c hc => hm c (hok.memoOut (.m b mk) c hc))
        (fun b mk k hk => hm _ (hok.mdescOut (.m b mk) k hk)) hd (by rw [hg, hgl _ (by decide)]),
      envAt_frame ht.sr.env (fun b c hc => hm c (hok.memoOut (envR b) c hc))
        (fun b k hk => hm _ (hok.mdescOut (envR b) k hk)) (fun i hi => hm _ (hok.envOut i hi)) hd
        ⟨by rw [hg, hgl _ (by decide)], by rw [hg, hgl _ (by decide)]⟩, ht.sr.pins,
      ⟨H1, List.prefix_refl _, heapAt_frame hHA (fun i hi => hm _ (hok.heapOut i hi)) hd (by rw [hg])⟩,
        (internNodeE_wf ht.sr.twf viewOK_lit hrun).1, envDen_ext ht.sr.envd (internNodeE_wf ht.sr.twf viewOK_lit hrun).2, Ext.trans ht.sr.floor (internNodeE_wf ht.sr.twf viewOK_lit hrun).2, cachesOK_ext ht.sr.cok (internNodeE_wf ht.sr.twf viewOK_lit hrun).2 rfl⟩

end

end ConPanqueque.T.Big
