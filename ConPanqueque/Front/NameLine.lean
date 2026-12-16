import ConPanqueque.Front.ExprLine
import ConPanqueque.Front.Name
import ConPanqueque.Front.StrDec

/-! # Name lines: fields read again from the record

`num`: the prefix (guarded below the cap) and the capped number.  `str`: the prefix, and the
string's position; the string scanner is run again there and returns its closing quote, and only a
plain string (no escapes) gets through, whose bytes are the name's component. -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V ConPanqueque.ConsModel ConPanqueque.ConsTbl
open ConRon.Arena ConRon.Arena.Frontend

namespace ConPanqueque.Front

open ConPanqueque.T ConPanqueque.Scan
open ConLeche.Frontend (ScanRes NameRec scanString)

variable {σ : Type}

def numInits : List (BitVec 64) := [0, 0]
def fNumF (k : Nat) : MlS := ofString ("numf" ++ toString k)

/-- A `num` name line: prefix (slot 1) to `fU`, number (slot 0) to `fV2`. -/
def numLineP (C : Ctx) : ProgHOL 64 :=
  .seq (callTo fU (fNumF 1) [vv kBA, vv kBN, vv kPos])
    (.seq (callTo fV2 (fNumF 0) [vv kBA, vv kBN, vv kPos])
      (capG fI (capG fU (nmNumP C))))

theorem numLine_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hf : FrontOK C)
    (hcN : C.code.lookup fInternNNum = some ([(pKeyN, .one), (lEn, .one), (lEp, .one), (lNw, .one)], nameNumBody, .one))
    (hsc : ∀ t : PState σ, t.code = C.code → ScanCodes t)
    (hcT : ∀ k, k < 2 → C.code.lookup (fNumF k) =
      some ([(sB, .one), (sN, .one), (sI, .one)], recFun scanNumNameSpec numInits (vv (slotName k)), .one))
    (s : AState) (Γ : Env) (M : Mem) (D : List MlS) (hD : ∀ x ∈ [fU, fV2, fx, fy, fh, kKA0, kL1], x ∈ D)
    (st : StateD) (jN cap : Nat) (hrel : TblRel C.H jN cap st.names) (hcap : 8 * cap < 2 ^ 64)
    (bufJ : Nat) (b : ByteArray) (hbuf : BufOK C bufJ b) (pos e : USize) (hpos : pos.toNat ≤ b.size)
    (r : NameRec) (hr : ConLeche.Frontend.scanNumName b pos = .ok r e) (i : Nat)
    (hTN : Γ.get fTN = some (cellA C jN)) (hC : Γ.get fCap = some (BitVec.ofNat 64 cap))
    (hI : Γ.get fI = some (BitVec.ofNat 64 (min i natCap)))
    (hP : Γ.get kPos = some (BitVec.ofNat 64 pos.toNat))
    (hBA : Γ.get kBA = some (cellA C bufJ)) (hBN : Γ.get kBN = some (BitVec.ofNat 64 b.size)) :
    SpecR (Inv (σ := σ) C s Γ M D) (numLineP C) s (parseNameEntryD st i r) (NmPost C jN cap st i) := by
  have hS := fun k hk => slotCall (s := s) (D := D) hok hbuf hsc pos _ _ (fun u hb hc l1 l2 l3 =>
    numNameSlot_sound u (cellA C bufJ) b hbuf.plat hb hc pos hpos l1 l2 l3 k hk r e hr)
  unfold numLineP
  refine specR_fieldI fU (fNumF 1) _ bufJ b pos _ (hD _ (by simp)) (hcT 1 (by decide)) hBA hBN hP (hS 1 (by decide))
    (fun w1 ⟨s1, hK1, hr1, hs1⟩ => ?_)
  have hn1 := slotN hK1 rfl hs1
  have g1 : ∀ y, y ≠ fU → Env.get ((fU, w1) :: Γ) y = Γ.get y := fun y h => by simp only [Env.get_cons, ite_eq_right h]
  refine specR_fieldI fV2 (fNumF 0) _ bufJ b pos _ (hD _ (by simp)) (hcT 0 (by decide))
    (by rw [g1 _ (by decide)]; exact hBA) (by rw [g1 _ (by decide)]; exact hBN) (by rw [g1 _ (by decide)]; exact hP)
    (hS 0 (by decide)) (fun w2 ⟨s2, hK2, hr2, hs2⟩ => ?_)
  have hn2 := slotN hK2 rfl hs2
  have q1 := hr1.symm.trans hr2
  simp only [NameRec.num.injEq] at q1
  rw [q1.1] at hn1
  rw [hr2]
  let Γ2 : Env := (fV2, w2) :: (fU, w1) :: Γ
  have g2 : ∀ y, y ≠ fV2 → y ≠ fU → Γ2.get y = Γ.get y := fun y h h' => by
    simp only [Γ2, Env.get_cons, ite_eq_right h, ite_eq_right h']
  refine specR_capG fI i (by rw [g2 _ (by decide) (by decide)]; exact hI) (fun hiN hI' => ?_)
  refine specR_capG fU _ (by simp only [Γ2, Env.get_cons, ite_eq_right (show fU ≠ fV2 by decide), ite_eq_left]; rw [hn1])
    (fun haN hU' => ?_)
  have := natCap_lt
  exact nmNum_spec ra C hok hf hcN s Γ2 M D (fun x hx => hD x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp))
    st jN cap hrel hcap i _ _ (by omega) (by omega)
    (by rw [g2 _ (by decide) (by decide)]; exact hTN) (by rw [g2 _ (by decide) (by decide)]; exact hC) hI' hU'
    (by simp only [Γ2, Env.get_cons, ite_eq_left]; rw [hn2])

def strInits : List (BitVec 64) := [0, BitVec.ofNat 64 listSentinel]
def fStrF (k : Nat) : MlS := ofString ("strf" ++ toString k)
/-- The string's closing quote. -/
def kSE := ofString "kse"

/-- A `str` name line: prefix (slot 0) to `fU`, the string's position (slot 1) to `kQ`; the string
scanner gives its closing quote, so `kN` is the body's length, and the decoder the string's length.
Equal lengths: the body is the string, copied from the buffer (`kQ` its first byte).  Otherwise (an
escape) the decoder fills the key one byte at a time.  `strTailP` is the part after the two fields. -/
def strTailP (C : Ctx) : ProgHOL 64 :=
  .seq (callTo kSE fStr [vv kBA, vv kBN, vv kQ])
    (.seq (.assign .local kN (.op .sub [.op .sub [vv kSE, vv kQ], .const 1]))
      (.seq (callTo kSE fDec [vv kBA, vv kBN, vv kQ, .const (BitVec.ofNat 64 (2 ^ 63))])
        (.ite (.cmp .equal (vv kSE) (vv kN))
          (.seq (.assign .local kQ (.op .add [vv kQ, .const 1])) (capG fI (capG fU (nmStrP C))))
          (.seq (.assign .local kN (vv kSE)) (capG fI (capG fU (nmStrGP C dcLoop)))))))

/-- The fast `str` name line (`line5f`): the string's position arrives in `kPos`. -/
def strLineFP (C : Ctx) : ProgHOL 64 := .seq (.assign .local kQ (vv kPos)) (strTailP C)

def strLineP (C : Ctx) : ProgHOL 64 :=
  .seq (callTo fU (fStrF 0) [vv kBA, vv kBN, vv kPos])
    (.seq (callTo kQ (fStrF 1) [vv kBA, vv kBN, vv kPos])
      (.ite (.cmp .equal (vv kQ) (.const (BitVec.ofNat 64 listSentinel))) hang (strTailP C)))

theorem extract_toList (b : ByteArray) (a e : Nat) :
    (b.extract a e).data.toList = (b.data.toList.drop a).take (e - a) := by
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]

/-- The tail of a `str` name line, from the string's position in `kQ` and the prefix in `fU`: the string
scanner gives the closing quote, the decoder the string's length, and the name is interned. -/
theorem strTail_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hf : FrontOK C)
    (hcN : C.code.lookup fInternNStr = some ([(pKeyN, .one), (lEn, .one), (lEp, .one), (lHn, .one)], nameStrBody, .one))
    (hsc : ∀ t : PState σ, t.code = C.code → ScanCodes t)
    (hcS : C.code.lookup fStr = some ([(sB, .one), (sN, .one), (sI, .one)], ssFun, .one))
    (s : AState) (Γ : Env) (M : Mem) (D : List MlS)
    (hD : ∀ x ∈ [fU, kQ, kSE, kN, fx, fy, fh, kKA0, kKA, kK, kC, kS, kW, kJ, kL1], x ∈ D)
    (st : StateD) (jN cap : Nat) (hrel : TblRel C.H jN cap st.names) (hcap : 8 * cap < 2 ^ 64)
    (bufJ : Nat) (b : ByteArray) (hbuf : BufOK C bufJ b) (i pre : Nat) (str0 : String) (p e0 : USize)
    (hsc0 : ConLeche.Frontend.scanString b p = .ok str0 e0) (w1 : BitVec 64)
    (hn1 : w1 = BitVec.ofNat 64 (min pre natCap)) (hU : Γ.get fU = some w1)
    (hQ : Γ.get kQ = some (BitVec.ofNat 64 p.toNat))
    (hTN : Γ.get fTN = some (cellA C jN)) (hC : Γ.get fCap = some (BitVec.ofNat 64 cap))
    (hI : Γ.get fI = some (BitVec.ofNat 64 (min i natCap)))
    (hBA : Γ.get kBA = some (cellA C bufJ)) (hBN : Γ.get kBN = some (BitVec.ofNat 64 b.size)) :
    SpecR (Inv (σ := σ) C s Γ M D) (strTailP C) s (parseNameEntryD st i (.str pre str0)) (NmPost C jN cap st i) := by
  have hplat := hbuf.plat
  have hsmall := hbuf.small
  unfold strTailP
  have hpb : p.toNat < b.size := scanString_lt hplat hsc0
  have hp1 : (p + 1).toNat = p.toNat + 1 := ConLeche.Frontend.usizeStep b p ((hplat.lt_iff p).mpr hpb)
  refine specR_retP3 kSE fStr sB sN sI ssFun (vv kBA) (vv kBN) (vv kQ) (cellA C bufJ) (BitVec.ofNat 64 b.size)
    (BitVec.ofNat 64 p.toNat) _ (by decide) (by decide) (by decide) (hD _ (by simp)) hcS
    (by simp only [sev, vv]; exact hBA)
    (by simp only [sev, vv]; exact hBN)
    (by simp only [sev, vv, hQ])
    (fun t callee ht c1 c2 c3 => slotCall (s := s) (D := D) hok hbuf hsc p ssFun _ (fun u hb hc l1 l2 l3 =>
      ssFun_sound2 u (cellA C bufJ) b hplat hb p (Nat.le_of_lt hpb) hc.2.2.2.1 l1 l2 l3) t callee _ _ ht c1 c2 c3)
    (fun w3 ⟨ee, hw3, hee, hpe, s', hs'⟩ => ?_)
  have hstr : str0 = s' := scanString_det hsc0 hs'
  let Γ3 : Env := (kSE, w3) :: Γ
  have g3 : ∀ y, y ≠ kSE → y ≠ kQ → y ≠ fU → Γ3.get y = Γ.get y := fun y h0 h h' => by
    simp only [Γ3, Env.get_cons, ite_eq_right h0]
  -- the body's length
  refine specR_assignI kN _ (BitVec.ofNat 64 (ee.toNat - (p.toNat + 1))) (hD _ (by simp))
    (by simp only [sev, vv, Γ3, Env.get_cons, ite_eq_right (show kQ ≠ kSE by decide), ite_eq_left, hw3, hQ]
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega),
          BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]
        rw [Nat.sub_sub]) ?_
  let Γ4 : Env := (kN, BitVec.ofNat 64 (ee.toNat - (p.toNat + 1))) :: Γ3
  have g4 : ∀ y, y ≠ kN → y ≠ kSE → y ≠ kQ → y ≠ fU → Γ4.get y = Γ.get y := fun y hn h0 h h' => by
    simp only [Γ4, Env.get_cons, ite_eq_right hn]; exact g3 y h0 h h'
  have hQ4 : Γ4.get kQ = some (BitVec.ofNat 64 p.toNat) := by
    simp only [Γ4, Γ3, Env.get_cons, ite_eq_right (show kQ ≠ kN by decide), ite_eq_right (show kQ ≠ kSE by decide)]
    exact hQ
  -- the string's length
  refine specR_retP4' kSE fDec sB sN sI sKk decFun (vv kBA) (vv kBN) (vv kQ) (.const (BitVec.ofNat 64 (2 ^ 63)))
    (cellA C bufJ) (BitVec.ofNat 64 b.size) (BitVec.ofNat 64 p.toNat) (BitVec.ofNat 64 (2 ^ 63)) _ (by decide)
    (hD _ (by simp)) (fun t ht => (hsc t ht.sr.code).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (by simp only [sev, vv]; rw [g4 _ (by decide) (by decide) (by decide) (by decide)]; exact hBA)
    (by simp only [sev, vv]; rw [g4 _ (by decide) (by decide) (by decide) (by decide)]; exact hBN)
    (by simp only [sev, vv]; exact hQ4) rfl
    (fun t callee ht c1 c2 c3 c4 => decFun_sound (callEntryStateHOLFinite t callee) _ b hplat
      (bytesAt_congr (bufOK_bytes (H := C.H) (t := t) hok hbuf (by rw [ctxH_self]; exact ht) hbuf.pk (Nat.le_refl _)) rfl rfl rfl)
      p (Nat.le_of_lt hpb) (2 ^ 63) (by decide) c1 c2 c3 c4)
    (fun w4 ⟨e4, s4, hs4, he4, hpe4, hw4, hpl4, hle4⟩ => ?_)
  have hss : s' = s4 ∧ ee + 1 = e4 + 1 := by
    have := hs'.symm.trans hs4; simp only [ConLeche.Frontend.ScanRes.ok.injEq] at this; exact this
  obtain ⟨rfl, he⟩ := hss
  have hee4 : ee = e4 := by
    apply USize.toNat_inj.mp
    have h1 := ConLeche.Frontend.usizeStep b ee ((hplat.lt_iff ee).mpr hee)
    have h2 := ConLeche.Frontend.usizeStep b e4 ((hplat.lt_iff e4).mpr he4)
    have := congrArg USize.toNat he; omega
  subst hee4
  rw [← hstr] at hw4 hpl4 hle4 hs'
  generalize hS : str0 = str at hw4 hpl4 hle4 hs' ⊢
  have hsz : b.size < 2 ^ 59 := hsmall
  let len := str.toByteArray.data.toList.length
  have hlen : len ≤ ee.toNat - (p.toNat + 1) := hle4
  have hw4' : w4 = BitVec.ofNat 64 len := by
    rw [hw4]; congr 1; exact dif_neg (by omega)
  subst hw4'
  let Γ5 : Env := (kSE, BitVec.ofNat 64 len) :: Γ4
  have g5 : ∀ y, y ≠ kSE → y ≠ kN → y ≠ kQ → y ≠ fU → Γ5.get y = Γ.get y := fun y h0 hn h h' => by
    simp only [Γ5, Env.get_cons, ite_eq_right h0]; exact g4 y hn h0 h h'
  have hN5 : Γ5.get kN = some (BitVec.ofNat 64 (ee.toNat - (p.toNat + 1))) := by
    simp only [Γ5, Γ4, Env.get_cons, ite_eq_right (show kN ≠ kSE by decide), ite_eq_left]
  have hU5 : Γ5.get fU = some w1 := by
    simp only [Γ5, Γ4, Γ3, Env.get_cons, ite_eq_right (show fU ≠ kSE by decide),
      ite_eq_right (show fU ≠ kN by decide)]
    exact hU
  have hQ5 : Γ5.get kQ = some (BitVec.ofNat 64 p.toNat) := by
    rw [show Γ5.get kQ = Γ4.get kQ from by simp only [Γ5, Env.get_cons, ite_eq_right (show kQ ≠ kSE by decide)]]
    exact hQ4
  have := natCap_lt
  refine specR_ifI _ _ (sev_eq2 Γ5 kSE kN (BitVec.ofNat 64 len) _ (by simp only [Γ5, Env.get_cons, ite_eq_left]) hN5)
    (fun heq => ?_) (fun hne => ?_)
  · -- the body is the string: copied from the buffer
    have hl : len = ee.toNat - (p.toNat + 1) := by
      have : BitVec.ofNat 64 len = BitVec.ofNat 64 (ee.toNat - (p.toNat + 1)) := by
        by_cases h : BitVec.ofNat 64 len = BitVec.ofNat 64 (ee.toNat - (p.toNat + 1))
        · exact h
        · simp [bw, h] at heq
      exact (Scan.ofNat_inj _ _ (by omega) (by omega)).mp this
    have hbody := hpl4 hl
    refine specR_assignI kQ _ (BitVec.ofNat 64 (p.toNat + 1)) (hD _ (by simp))
      (by simp only [sev, vv]
          rw [hQ5]; simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
          rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ofNat_add64]) ?_
    let Γ6 : Env := (kQ, BitVec.ofNat 64 (p.toNat + 1)) :: Γ5
    have g6 : ∀ y, y ≠ kQ → y ≠ kSE → y ≠ kN → y ≠ fU → Γ6.get y = Γ.get y := fun y hq h0 hn h' => by
      simp only [Γ6, Env.get_cons, ite_eq_right hq]; exact g5 y h0 hn hq h'
    refine specR_capG fI i (by rw [g6 _ (by decide) (by decide) (by decide) (by decide)]; exact hI) (fun hiN hI' => ?_)
    refine specR_capG fU _ (by rw [show Γ6.get fU = Γ5.get fU from by simp only [Γ6, Env.get_cons, ite_eq_right (show fU ≠ kQ by decide)], hU5, hn1])
      (fun haN hU' => ?_)
    refine nmStrG_spec ra C hok hf hcN s _ M D (fun x hx => hD x (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
      st jN cap hrel hcap len (by omega) i _ str (by omega) (by omega) rfl kcLoop ?_
      (by rw [g6 _ (by decide) (by decide) (by decide) (by decide)]; exact hTN)
      (by rw [g6 _ (by decide) (by decide) (by decide) (by decide)]; exact hC) hI' hU'
      (by rw [show Γ6.get kN = Γ5.get kN from by simp only [Γ6, Env.get_cons, ite_eq_right (show kN ≠ kQ by decide)], hN5, hl])
    refine nmFill_kc C hok s _ D (fun x hx => hD x (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp))
      bufJ (p.toNat + 1) b.data.toList hbuf.pk str
      (by have h1 : str.toByteArray.data.toList.length ≤ ee.toNat - (p.toNat + 1) := hlen
          have h2 : b.data.toList.length = b.size := by simp
          omega) (by simpa using hsmall)
      (by simpa using hbuf.len)
      (by rw [show str.toByteArray.data.toList.length = ee.toNat - (p.toNat + 1) from hl]; exact hbody) (by simp only [Γ6, Env.get_cons, ite_eq_left])
      (by rw [g6 _ (by decide) (by decide) (by decide) (by decide)]; exact hBA) _ (by decide) (by decide)
  · -- an escape: the decoder fills the key
    refine specR_assignI kN _ (BitVec.ofNat 64 len) (hD _ (by simp))
      (by simp only [sev, vv, Γ5, Env.get_cons, ite_eq_left]) ?_
    let Γ6 : Env := (kN, BitVec.ofNat 64 len) :: Γ5
    have g6 : ∀ y, y ≠ kN → y ≠ kSE → y ≠ kQ → y ≠ fU → Γ6.get y = Γ.get y := fun y hn h0 hq h' => by
      simp only [Γ6, Env.get_cons, ite_eq_right hn]; exact g5 y h0 hn hq h'
    refine specR_capG fI i (by rw [g6 _ (by decide) (by decide) (by decide) (by decide)]; exact hI) (fun hiN hI' => ?_)
    refine specR_capG fU _ (by rw [show Γ6.get fU = Γ5.get fU from by simp only [Γ6, Env.get_cons, ite_eq_right (show fU ≠ kN by decide)], hU5, hn1])
      (fun haN hU' => ?_)
    refine nmStrG_spec ra C hok hf hcN s _ M D (fun x hx => hD x (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
      st jN cap hrel hcap len (by omega) i _ str (by omega) (by omega) rfl dcLoop ?_
      (by rw [g6 _ (by decide) (by decide) (by decide) (by decide)]; exact hTN)
      (by rw [g6 _ (by decide) (by decide) (by decide) (by decide)]; exact hC) hI' hU'
      (by simp only [Γ6, Env.get_cons, ite_eq_left])
    exact nmFill_dc hok (fun x hx => hD x (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp)) hsc bufJ b hbuf p (ee + 1) str hs'
      (by rw [g6 _ (by decide) (by decide) (by decide) (by decide)]; exact hBA)
      (by rw [g6 _ (by decide) (by decide) (by decide) (by decide)]; exact hBN)
      (by rw [show Γ6.get kQ = Γ5.get kQ from by simp only [Γ6, Env.get_cons, ite_eq_right (show kQ ≠ kN by decide)]]
          exact hQ5) _ (by decide) (by decide) (by decide)

theorem strLine_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hf : FrontOK C)
    (hcN : C.code.lookup fInternNStr = some ([(pKeyN, .one), (lEn, .one), (lEp, .one), (lHn, .one)], nameStrBody, .one))
    (hsc : ∀ t : PState σ, t.code = C.code → ScanCodes t)
    (hcS : C.code.lookup fStr = some ([(sB, .one), (sN, .one), (sI, .one)], ssFun, .one))
    (hcT : ∀ k, k < 2 → C.code.lookup (fStrF k) =
      some ([(sB, .one), (sN, .one), (sI, .one)], recFun scanStrNameSpec strInits (vv (slotName k)), .one))
    (s : AState) (Γ : Env) (M : Mem) (D : List MlS)
    (hD : ∀ x ∈ [fU, kQ, kSE, kN, fx, fy, fh, kKA0, kKA, kK, kC, kS, kW, kJ, kL1], x ∈ D)
    (st : StateD) (jN cap : Nat) (hrel : TblRel C.H jN cap st.names) (hcap : 8 * cap < 2 ^ 64)
    (bufJ : Nat) (b : ByteArray) (hbuf : BufOK C bufJ b) (pos e : USize) (hpos : pos.toNat ≤ b.size)
    (r : NameRec) (hr : ConLeche.Frontend.scanStrName b pos = .ok r e) (i : Nat)
    (hTN : Γ.get fTN = some (cellA C jN)) (hC : Γ.get fCap = some (BitVec.ofNat 64 cap))
    (hI : Γ.get fI = some (BitVec.ofNat 64 (min i natCap)))
    (hP : Γ.get kPos = some (BitVec.ofNat 64 pos.toNat))
    (hBA : Γ.get kBA = some (cellA C bufJ)) (hBN : Γ.get kBN = some (BitVec.ofNat 64 b.size)) :
    SpecR (Inv (σ := σ) C s Γ M D) (strLineP C) s (parseNameEntryD st i r) (NmPost C jN cap st i) := by
  have hplat := hbuf.plat
  have hsmall := hbuf.small
  have hS := fun k hk => slotCall (s := s) (D := D) hok hbuf hsc pos _ _ (fun u hb hc l1 l2 l3 =>
    strNameSlot_sound u (cellA C bufJ) b hbuf.plat hb hc pos hpos l1 l2 l3 k hk r e hr)
  unfold strLineP
  refine specR_fieldI fU (fStrF 0) _ bufJ b pos _ (hD _ (by simp)) (hcT 0 (by decide)) hBA hBN hP (hS 0 (by decide))
    (fun w1 ⟨s1, hK1, hr1, hs1⟩ => ?_)
  have hn1 := slotN hK1 rfl hs1
  have g1 : ∀ y, y ≠ fU → Env.get ((fU, w1) :: Γ) y = Γ.get y := fun y h => by simp only [Env.get_cons, ite_eq_right h]
  refine specR_fieldI kQ (fStrF 1) _ bufJ b pos _ (hD _ (by simp)) (hcT 1 (by decide))
    (by rw [g1 _ (by decide)]; exact hBA) (by rw [g1 _ (by decide)]; exact hBN) (by rw [g1 _ (by decide)]; exact hP)
    (hS 1 (by decide)) (fun w2 ⟨s2, hK2, hr2, hs2⟩ => ?_)
  have hst := slotS hK2 rfl hs2
  have q1 := hr1.symm.trans hr2
  simp only [NameRec.str.injEq] at q1
  rw [q1.1] at hn1
  rw [hr2]
  let Γ2 : Env := (kQ, w2) :: (fU, w1) :: Γ
  have g2 : ∀ y, y ≠ kQ → y ≠ fU → Γ2.get y = Γ.get y := fun y h h' => by
    simp only [Γ2, Env.get_cons, ite_eq_right h, ite_eq_right h']
  refine specR_ifI _ _ (sev_eq_c' Γ2 kQ w2 (BitVec.ofNat 64 listSentinel) (by simp only [Γ2, Env.get_cons, ite_eq_left]))
    (fun _ => specR_hangI) (fun hw => ?_)
  have hw' : w2 ≠ BitVec.ofNat 64 listSentinel := by intro h; simp [bw, h] at hw
  obtain ⟨p, e0, hwp, hsc0⟩ := hst.resolve_right (fun ⟨_, h⟩ => hw' h)
  exact strTail_spec ra C hok hf hcN hsc hcS s Γ2 M D hD st jN cap hrel hcap bufJ b hbuf i _ _ p e0 hsc0 w1 hn1
    (by simp only [Γ2, Env.get_cons, ite_eq_right (show fU ≠ kQ by decide), ite_eq_left])
    (by simp only [Γ2, Env.get_cons, ite_eq_left]; rw [hwp])
    (by rw [g2 _ (by decide) (by decide)]; exact hTN) (by rw [g2 _ (by decide) (by decide)]; exact hC)
    (by rw [g2 _ (by decide) (by decide)]; exact hI) (by rw [g2 _ (by decide) (by decide)]; exact hBA)
    (by rw [g2 _ (by decide) (by decide)]; exact hBN)

end ConPanqueque.Front
