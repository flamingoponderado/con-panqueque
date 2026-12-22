import ConPanqueque.Front.FastApp
import ConPanqueque.Front.Name
import ConPanqueque.Scan.FastNumL

/-! # The num name line's fast scanner and line function

`fastNum` matches the whole line `{"in":N,"num":{"i":I,"pre":P}}` and its newline (`fastNumL`): the key buffer
gets `I, P, N` and the position after the newline is returned, or `0`.  `line6f` (`numLineFP`) interns the name
from these numbers with no rescan: the prefix arrives in `fU`, the number in `kPos`. -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V

namespace ConPanqueque.Front
open ConPanqueque.Scan ConPanqueque.T ConPanqueque.Scan.FA

variable {σ : Type}

def fFastNum : MlS := ofString "fastNum"

/-- The fast `num` name line (`line6f`): the prefix in `fU`, the number in `kPos`, both below the cap. -/
def numLineFP (C : Ctx) : ProgHOL 64 := .seq (.assign .local fV2 (vv kPos)) (nmNumP C)

def fastNumBody : ProgHOL 64 :=
  .seq (.assign .local sJ (vv sI))
    (litSegG 3 110 gNH (advSeg 6 (numSeg sEf (litSeg gNM (advSeg 12 (numSeg sAf (litSeg gNP (advSeg 7 (numSeg sFf
      (litSeg gLE (finSegK 3)))))))))))

/-- `fastNum(b, n, i)`: the num name line's fast match. -/
def fastNumFun : ProgHOL 64 := decsOf fastLocals fastNumBody

theorem fastNumFun_spec (t : PanSemStateFiniteExact 64 σ) (A KB : BitVec 64) (bs : List UInt8) (i : Nat)
    (hb : BytesAt t A bs) (hi : i ≤ bs.length) (hroom : bs.length + 64 < 2 ^ 64)
    (hsd : SkipDigitsCode t) (hrn : t.code.lookup fReadNat = some ([(sB, .one), (sI, .one), (sE, .one)], rnFun, .one))
    (hKB : t.globals.lookup gKb = some (.val (.word KB))) (hdom : ∀ j, j < 3 → t.memaddrs (KB + BitVec.ofNat 64 (8 * j)))
    (lb : t.locals.lookup sB = some (.val (.word A)))
    (ln : t.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 bs.length))))
    (li : t.locals.lookup sI = some (.val (.word (BitVec.ofNat 64 i)))) :
    RetK KB t fastNumFun (FastPM fastNumL bs i) := by
  have hz : FastPM fastNumL bs i 0 0 0 0 := Or.inl rfl
  refine fast_entry t A KB bs i _ _ hKB hdom lb ln li (fun u1 hf1 => ?_)
  refine litSegG_spec t A KB bs i hb 3 110 gNH _ _ hz u1 hf1 (by simp [gNH]; omega) (by omega) (fun v1 hv1 _ hl0 => ?_)
  have e0 := lits_end gNH (by decide) (by decide) hl0
  simp only [show gNH.length = 6 from rfl] at e0
  refine advSeg_spec t A KB bs i 6 (by omega) _ _ v1 hv1 (fun v2 hv2 _ => ?_)
  refine numSeg_spec t A KB bs (i + 6) hb e0 hroom hsd hrn sEf (Or.inr (Or.inr rfl)) _ _ hz v2 hv2
    (fun v3 n p1 hN hn hv3 le3 _ => ?_)
  have ep1 := digL_le e0 hN
  refine litSeg_spec t A KB bs p1 hb gNM _ _ hz v3 hv3 (by simp [gNM]; omega) (fun v4 hv4 fr4 hl1 => ?_)
  have e1 := lits_end gNM (by decide) (by decide) hl1
  simp only [show gNM.length = 12 from rfl] at e1
  refine advSeg_spec t A KB bs p1 12 (by omega) _ _ v4 hv4 (fun v5 hv5 fr5 => ?_)
  refine numSeg_spec t A KB bs (p1 + 12) hb e1 hroom hsd hrn sAf (Or.inl rfl) _ _ hz v5 hv5
    (fun v6 x p2 hI hx hv6 la6 fr6 => ?_)
  have ep2 := digL_le e1 hI
  have le6 : v6.locals.lookup sEf = some (.val (.word (BitVec.ofNat 64 n))) := by
    rw [fr6 _ (by decide) (by decide) (by decide) (by decide), fr5 _ (by decide), fr4 _ (by decide) (by decide)]
    exact le3
  refine litSeg_spec t A KB bs p2 hb gNP _ _ hz v6 hv6 (by simp [gNP]; omega) (fun v7 hv7 fr7 hl2 => ?_)
  have e2 := lits_end gNP (by decide) (by decide) hl2
  simp only [show gNP.length = 7 from rfl] at e2
  refine advSeg_spec t A KB bs p2 7 (by omega) _ _ v7 hv7 (fun v8 hv8 fr8 => ?_)
  refine numSeg_spec t A KB bs (p2 + 7) hb e2 hroom hsd hrn sFf (Or.inr (Or.inl rfl)) _ _ hz v8 hv8
    (fun v9 pr p3 hP hpr hv9 lf9 fr9 => ?_)
  have ep3 := digL_le e2 hP
  have la9 : v9.locals.lookup sAf = some (.val (.word (BitVec.ofNat 64 x))) := by
    rw [fr9 _ (by decide) (by decide) (by decide) (by decide), fr8 _ (by decide), fr7 _ (by decide) (by decide)]
    exact la6
  have le9 : v9.locals.lookup sEf = some (.val (.word (BitVec.ofNat 64 n))) := by
    rw [fr9 _ (by decide) (by decide) (by decide) (by decide), fr8 _ (by decide), fr7 _ (by decide) (by decide)]
    exact le6
  refine litSeg_spec t A KB bs p3 hb gLE _ _ hz v9 hv9 (by simp [gLE]; omega) (fun w hw frw hl3 => ?_)
  have e3 := lits_end gLE (by decide) (by decide) hl3
  simp only [show gLE.length = 3 from rfl] at e3
  refine finSegK_spec t A KB bs p3 3 x pr n (by omega) _ ?_ w hw
    (by rw [frw _ (by decide) (by decide)]; exact la9) (by rw [frw _ (by decide) (by decide)]; exact lf9)
    (by rw [frw _ (by decide) (by decide)]; exact le9)
  refine Or.inr ⟨x, pr, n, p3 + 3, ?_, hx, hpr, hn, e3, rfl, rfl, rfl, rfl⟩
  unfold fastNumL
  simp only [hl0, ↓reduceIte, hN, hl1, hI, hl2, hP, hl3]

end ConPanqueque.Front
