import ConPanqueque.Front.FastApp
import ConPanqueque.Scan.FastStrL

/-! # The str name line's fast scanners

`fastStr` matches the line's prefix `{"in":N,"str":{"pre":P,"str":"` (`fastStrAL`): the key buffer gets
`P, P, N` and the string's opening quote is returned.  After con-leche's string scanner has found the closing
quote, `fastStrT` checks the line's tail `"}}` and a newline there (`gTl`), returning the position after the
newline (also in every key-buffer word), or `0`. -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V

namespace ConPanqueque.Front
open ConPanqueque.Scan ConPanqueque.T ConPanqueque.Scan.FA

variable {σ : Type}

def fFastStr : MlS := ofString "fastStr"
def fFastStrT : MlS := ofString "fastStrT"

/-- The prefix match: the prefix (twice) and the index to the key buffer, the opening quote returned. -/
def finSegS : ProgHOL 64 :=
  .seq (kbStore 0 (vv sFf)) (.seq (kbStore 1 (vv sFf)) (.seq (kbStore 2 (vv sEf))
    (.return (.op .add [vv sJ, .const (BitVec.ofNat 64 7)]))))

theorem finSegS_spec (t : PanSemStateFiniteExact 64 σ) (A KB : BitVec 64) (bs : List UInt8) (j y e : Nat)
    (hjk : j + 7 < 2 ^ 64) (P : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (hP : P (BitVec.ofNat 64 (j + 7)) (BitVec.ofNat 64 y) (BitVec.ofNat 64 y) (BitVec.ofNat 64 e))
    (w : PanSemStateFiniteExact 64 σ) (hw : FAI t A KB bs j w)
    (lf : w.locals.lookup sFf = some (.val (.word (BitVec.ofNat 64 y))))
    (le : w.locals.lookup sEf = some (.val (.word (BitVec.ofNat 64 e)))) :
    RetK KB w finSegS P := by
  obtain ⟨⟨-, -, -, -, -, -, -, ljw, -⟩, -, -, -, -, -, -⟩ := id hw
  have ⟨gk, dk⟩ := FAI.kb hw
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := kb3_ret w KB (vv sFf) (vv sFf) (vv sEf) (.op .add [vv sJ, .const (BitVec.ofNat 64 7)])
    _ _ _ (BitVec.ofNat 64 (j + 7)) gk dk
    (fun v hv => eval_vv v sFf _ (by rw [hv]; exact lf)) (fun v hv => eval_vv v sFf _ (by rw [hv]; exact lf))
    (fun v hv => eval_vv v sEf _ (by rw [hv]; exact le))
    (fun v hv => return_addc v sJ j 7 hjk (by rw [hv]; exact ljw))
  exact Or.inr ⟨_, _, _, _, r1, hP, r2, r3, r4, r5, r6⟩

def fastStrBody : ProgHOL 64 :=
  .seq (.assign .local sJ (vv sI))
    (litSegG 3 110 gNH (advSeg 6 (numSeg sEf (litSeg gSP (advSeg 14 (numSeg sFf (litSeg gSK finSegS)))))))

/-- `fastStr(b, n, i)`: the str name line's prefix match. -/
def fastStrFun : ProgHOL 64 := decsOf fastLocals fastStrBody

theorem fastStrFun_spec (t : PanSemStateFiniteExact 64 σ) (A KB : BitVec 64) (bs : List UInt8) (i : Nat)
    (hb : BytesAt t A bs) (hi : i ≤ bs.length) (hroom : bs.length + 64 < 2 ^ 64)
    (hsd : SkipDigitsCode t) (hrn : t.code.lookup fReadNat = some ([(sB, .one), (sI, .one), (sE, .one)], rnFun, .one))
    (hKB : t.globals.lookup gKb = some (.val (.word KB))) (hdom : ∀ j, j < 3 → t.memaddrs (KB + BitVec.ofNat 64 (8 * j)))
    (lb : t.locals.lookup sB = some (.val (.word A)))
    (ln : t.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 bs.length))))
    (li : t.locals.lookup sI = some (.val (.word (BitVec.ofNat 64 i)))) :
    RetK KB t fastStrFun (FastPM fastStrAL bs i) := by
  have hz : FastPM fastStrAL bs i 0 0 0 0 := Or.inl rfl
  refine fast_entry t A KB bs i _ _ hKB hdom lb ln li (fun u1 hf1 => ?_)
  refine litSegG_spec t A KB bs i hb 3 110 gNH _ _ hz u1 hf1 (by simp [gNH]; omega) (by omega) (fun v1 hv1 _ hl0 => ?_)
  have e0 := lits_end gNH (by decide) (by decide) hl0
  simp only [show gNH.length = 6 from rfl] at e0
  refine advSeg_spec t A KB bs i 6 (by omega) _ _ v1 hv1 (fun v2 hv2 _ => ?_)
  refine numSeg_spec t A KB bs (i + 6) hb e0 hroom hsd hrn sEf (Or.inr (Or.inr rfl)) _ _ hz v2 hv2
    (fun v3 n p1 hN hn hv3 le3 _ => ?_)
  have ep1 := digL_le e0 hN
  refine litSeg_spec t A KB bs p1 hb gSP _ _ hz v3 hv3 (by simp [gSP]; omega) (fun v4 hv4 fr4 hl1 => ?_)
  have e1 := lits_end gSP (by decide) (by decide) hl1
  simp only [show gSP.length = 14 from rfl] at e1
  refine advSeg_spec t A KB bs p1 14 (by omega) _ _ v4 hv4 (fun v5 hv5 fr5 => ?_)
  refine numSeg_spec t A KB bs (p1 + 14) hb e1 hroom hsd hrn sFf (Or.inr (Or.inl rfl)) _ _ hz v5 hv5
    (fun v6 pr p2 hP hpr hv6 lf6 fr6 => ?_)
  have ep2 := digL_le e1 hP
  have le6 : v6.locals.lookup sEf = some (.val (.word (BitVec.ofNat 64 n))) := by
    rw [fr6 _ (by decide) (by decide) (by decide) (by decide), fr5 _ (by decide), fr4 _ (by decide) (by decide)]
    exact le3
  refine litSeg_spec t A KB bs p2 hb gSK _ _ hz v6 hv6 (by simp [gSK]; omega) (fun w hw frw hl2 => ?_)
  have e2 := lits_end gSK (by decide) (by decide) hl2
  simp only [show gSK.length = 8 from rfl] at e2
  refine finSegS_spec t A KB bs p2 pr n (by omega) _ ?_ w hw
    (by rw [frw _ (by decide) (by decide)]; exact lf6) (by rw [frw _ (by decide) (by decide)]; exact le6)
  refine Or.inr ⟨pr, pr, n, p2 + 7, ?_, hpr, hpr, hn, by omega, rfl, rfl, rfl, rfl⟩
  unfold fastStrAL
  simp only [hl0, ↓reduceIte, hN, hl1, hP, hl2]

/-! ## The tail: `"}}` and a newline -/

/-- The tail match: the position after the newline to every key-buffer word, and returned. -/
def finSegT : ProgHOL 64 :=
  .seq (kbStore 0 (.op .add [vv sJ, .const (BitVec.ofNat 64 4)]))
    (.seq (kbStore 1 (.op .add [vv sJ, .const (BitVec.ofNat 64 4)]))
      (.seq (kbStore 2 (.op .add [vv sJ, .const (BitVec.ofNat 64 4)]))
        (.return (.op .add [vv sJ, .const (BitVec.ofNat 64 4)]))))

def fastStrTBody : ProgHOL 64 :=
  .seq (.assign .local sJ (vv sI)) (litSeg gTl finSegT)

/-- `fastStrT(b, n, i)`: the line's tail at the closing quote `i`. -/
def fastStrTFun : ProgHOL 64 := decsOf fastLocals fastStrTBody

/-- `fastStrT`'s answer: `0`, or the tail matched and the position after the newline. -/
def FastPT (bs : List UInt8) (i : Nat) (_w _w0 _w1 w2 : BitVec 64) : Prop :=
  w2 = 0 ∨ (litsL bs i gTl 0 = true ∧ w2 = BitVec.ofNat 64 (i + 4))

theorem fastStrTFun_spec (t : PanSemStateFiniteExact 64 σ) (A KB : BitVec 64) (bs : List UInt8) (i : Nat)
    (hb : BytesAt t A bs) (hroom : i + 64 < 2 ^ 64)
    (hKB : t.globals.lookup gKb = some (.val (.word KB))) (hdom : ∀ j, j < 3 → t.memaddrs (KB + BitVec.ofNat 64 (8 * j)))
    (lb : t.locals.lookup sB = some (.val (.word A)))
    (ln : t.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 bs.length))))
    (li : t.locals.lookup sI = some (.val (.word (BitVec.ofNat 64 i)))) :
    RetK KB t fastStrTFun (FastPT bs i) := by
  have hz : FastPT bs i 0 0 0 0 := Or.inl rfl
  refine fast_entry t A KB bs i _ _ hKB hdom lb ln li (fun u1 hf1 => ?_)
  refine litSeg_spec t A KB bs i hb gTl _ _ hz u1 hf1 (by simp [gTl]; omega) (fun w hw _ hl => ?_)
  obtain ⟨⟨-, -, -, -, -, -, -, ljw, -⟩, -, -, -, -, -, -⟩ := id hw
  have ⟨gk, dk⟩ := FAI.kb hw
  have ev : ∀ v : PanSemStateFiniteExact 64 σ, v.locals = w.locals →
      @evalHOLExact 64 σ _ v.toExact (fun a => Classical.propDecidable (v.memaddrs a))
        (.op .add [vv sJ, .const (BitVec.ofNat 64 4)]) = some (.val (.word (BitVec.ofNat 64 (i + 4)))) := by
    intro v hv
    rw [eval_add_c v sJ _ _ (by rw [hv]; exact ljw)]; congr 3; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := kb3_ret w KB (.op .add [vv sJ, .const (BitVec.ofNat 64 4)])
    (.op .add [vv sJ, .const (BitVec.ofNat 64 4)]) (.op .add [vv sJ, .const (BitVec.ofNat 64 4)])
    (.op .add [vv sJ, .const (BitVec.ofNat 64 4)]) _ _ _ (BitVec.ofNat 64 (i + 4)) gk dk ev ev ev
    (fun v hv => return_addc v sJ i 4 (by omega) (by rw [hv]; exact ljw))
  exact Or.inr ⟨_, _, _, _, r1, Or.inr ⟨hl, rfl⟩, r2, r3, r4, r5, r6⟩

end ConPanqueque.Front
