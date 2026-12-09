import ConPanqueque.Front.Dispatch
import ConPanqueque.T.Big.NatBin

/-! # Large `natVal` literals: the arithmetic

A literal at or above `natCap` of at most 36 digits is `hi · 10^18 + lo`, both parts read by
`readNatSat` (each below the cap); the product and the sum go through the verified bignum
procedures, and `litBlk` interns the result.  Here: the digit-split lemma on con-leche's reader, and
an inline one-word block. -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V ConPanqueque.ConsModel ConPanqueque.ConsTbl
open ConRon.Arena ConRon.Arena.Frontend
open ConLeche.Frontend (IdTable)

namespace ConPanqueque.Front

open ConPanqueque.T ConPanqueque.Scan

/-- The accumulator comes out times a power of ten. -/
theorem readL_acc (bs : List UInt8) (e : Nat) (he : e ≤ bs.length) :
    ∀ n i acc, e - i = n → readL bs i e acc = acc * 10 ^ (e - i) + readL bs i e 0 := by
  intro n
  induction n with
  | zero =>
    intro i acc hn
    rw [readL_end bs i e acc (by omega), readL_end bs i e 0 (by omega), show e - i = 0 by omega]; simp
  | succ n ih =>
    intro i acc hn
    rw [readL_step bs i e acc (by omega) (by omega), readL_step bs i e 0 (by omega) (by omega),
      ih (i + 1) _ (by omega), ih (i + 1) (0 * 10 + _) (by omega), show e - i = e - (i + 1) + 1 by omega,
      Nat.pow_succ]
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    rw [Nat.mul_comm 10]

/-- Reading `[i, e)` is reading `[i, m)`, then `[m, e)` from that accumulator. -/
theorem readL_mid (bs : List UInt8) (e m : Nat) (hme : m ≤ e) (he : e ≤ bs.length) :
    ∀ n i acc, m - i = n → i ≤ m → readL bs i e acc = readL bs m e (readL bs i m acc) := by
  intro n
  induction n with
  | zero =>
    intro i acc hn him
    obtain rfl : i = m := by omega
    rw [readL_end bs i i acc (by omega)]
  | succ n ih =>
    intro i acc hn him
    rw [readL_step bs i e acc (by omega) (by omega), readL_step bs i m acc (by omega) (by omega)]
    exact ih (i + 1) _ (by omega) (by omega)

/-- **The digit split**: `[i, e)` reads as `[i, m)` shifted by `e - m` digits plus `[m, e)`. -/
theorem readL_split (bs : List UInt8) (i m e : Nat) (him : i ≤ m) (hme : m ≤ e) (he : e ≤ bs.length) :
    readL bs i e 0 = readL bs i m 0 * 10 ^ (e - m) + readL bs m e 0 := by
  rw [readL_mid bs e m hme he _ i 0 rfl him, readL_acc bs e he _ m _ rfl]

section
variable {σ : Type}

/-- An inline one-word block `[w ≠ 0, w]` (the limbs of `w`) at a fresh `x`. -/
def wblkP (C : Ctx) (x : MlS) (v : ExpHOL 64) (rest : ProgHOL 64) : ProgHOL 64 :=
  allocP C x (.const 16) (.seq (.store (vv x) (.cmp .notEqual v (.const 0)))
    (.seq (.store (.op .add [vv x, .const 8]) v) rest))

theorem specR_wblkI {α : Type} {C : Ctx} (hok : CtxOK C) {s : AState} {Γ : Env} {D : List MlS} {rest : ProgHOL 64}
    {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (x : MlS) (v : ExpHOL 64) (w : Nat)
    (hw : w < ConPanqueque.T.Big.B) (hv : ∀ a, sev ((x, a) :: Γ) v = some (BitVec.ofNat 64 w)) (hx : x ∈ D)
    (hk : ∀ H' o, C.H <+: H' → BlkAt H' o (Enc.limbs w) →
      SpecR (Inv (ctxH C H') s ((x, cellA C o) :: Γ) [] D) rest s m R) :
    SpecR (Inv C s Γ [] D) (wblkP C x v rest) s m R := by
  unfold wblkP
  refine specR_allocI x (.const 16) 2 (by decide) hx (fun v => by simp [sev]) (fun H' ws hpre hwl hcap => ?_)
  have hj : H'.length < (ctxH C (H' ++ ws)).H.length := by show _ < (H' ++ ws).length; simp; omega
  have hB : ConPanqueque.T.Big.B = 2 ^ 64 := rfl
  let hdr : BitVec 64 := BitVec.ofNat 64 (Enc.limbs w).length
  refine specR_heapStoreI (ctxOK_H hok _) (vv x) _ _ hj hdr (by simp [sev]; rfl) ?_ ?_
  · simp only [sev, hv, hdr, ConPanqueque.T.Big.limbs_word w hw]
    simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
    by_cases h0 : w = 0
    · simp [h0]
    · have : BitVec.ofNat 64 w ≠ 0 := by
        intro e; have := congrArg BitVec.toNat e; simp at this; omega
      simp [h0]; exact this
  have hj2 : H'.length + 1 < (ctxH C ((H' ++ ws).set H'.length hdr)).H.length := by
    show _ < ((H' ++ ws).set _ _).length; simp; omega
  refine specR_heapStoreI (ctxOK_H hok _) _ v _ hj2 (BitVec.ofNat 64 w)
    (by simp [sev]; exact cellA_add8 C _) (hv _) ?_
  have hp1 := prefix_set_ge (hpre.trans (List.prefix_append _ ws)) _ hpre.length_le hdr
  have hp2 := prefix_set_ge hp1 (H'.length + 1) (by have := hpre.length_le; omega) (BitVec.ofNat 64 w)
  refine hk _ H'.length hp2 ?_
  have e1 : (((H' ++ ws).set H'.length hdr).set (H'.length + 1) (BitVec.ofNat 64 w))[H'.length]? = some hdr := by
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp; omega)]
  have e2 : (((H' ++ ws).set H'.length hdr).set (H'.length + 1) (BitVec.ofNat 64 w))[H'.length + 1]? =
      some (BitVec.ofNat 64 w) := by
    rw [List.getElem?_set_self (by simp; omega)]
  refine ⟨e1, fun i hi => ?_⟩
  have hl : (Enc.limbs w).length = if w = 0 then 0 else 1 := by
    rw [ConPanqueque.T.Big.limbs_word w hw]; split <;> rfl
  by_cases h0 : w = 0
  · rw [hl, ite_eq_left h0] at hi; omega
  have hi0 : i = 0 := by rw [hl, ite_eq_right h0] at hi; omega
  subst hi0
  rw [ConPanqueque.T.Big.limbs_getElem w 0 hi]
  show (((H' ++ ws).set H'.length hdr).set (H'.length + 1) (BitVec.ofNat 64 w))[H'.length + 1 + 0]? = _
  rw [Nat.add_zero, e2, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hw]

end

def kH2 := ofString "kh2"
def kL2 := ofString "kl2"
def kM2 := ofString "km2"
def kD2 := ofString "kd2"
def kX2 := ofString "kx2"
def kT2 := ofString "kt2"
def kY2 := ofString "ky2"
def kP2 := ofString "kp2"
def kS2 := ofString "ks2"

/-- `10 ^ 18`. -/
def tenE : Nat := 1000000000000000000

theorem tenE_eq : tenE = 10 ^ 18 := by decide

theorem len_le1 {w : Nat} (h : w < ConPanqueque.T.Big.B) : (Enc.limbs w).length ≤ 1 :=
  (ConPanqueque.T.Big.limbs_length_lt_iff w 1).mpr (by simpa using h)

theorem len_ge1 {w : Nat} (h : w ≠ 0) : 1 ≤ (Enc.limbs w).length := by
  rw [ConPanqueque.T.Big.limbs_pos h]; simp

/-! ## `bigDec`: the digits `[q, e)` as a limb block

Recursive on the digit count: at most 18 digits are one `readNatSat` word (below the cap); more are
`bigDec(q, e - 18) · 10^18 + readNatSat(e - 18, e)`, the product and the sum by the verified block
procedures.  The recursion is `(e - q) / 18` deep. -/

/-- The value read is below `(acc + 1) · 10^(e - i)`. -/
theorem readL_lt (bs : List UInt8) (e : Nat) (he : e ≤ bs.length) :
    ∀ n i acc, e - i = n → DigitsIn bs i e → readL bs i e acc < (acc + 1) * 10 ^ (e - i) := by
  intro n
  induction n with
  | zero =>
    intro i acc hn _
    rw [readL_end bs i e acc (by omega), show e - i = 0 by omega]; simp
  | succ n ih =>
    intro i acc hn hd
    have hdi := hd i (by omega) (Nat.le_refl _) (by omega)
    simp only [isDigitN, Bool.and_eq_true, decide_eq_true_eq] at hdi
    rw [readL_step bs i e acc (by omega) (by omega)]
    have h1 := ih (i + 1) (acc * 10 + (bs[i].toNat - 48)) (by omega)
      (fun k hk a1 a2 => hd k hk (by omega) a2)
    have e1 : e - i = e - (i + 1) + 1 := by omega
    rw [e1, Nat.pow_succ]
    have h2 : acc * 10 + (bs[i].toNat - 48) + 1 ≤ 10 * (acc + 1) := by omega
    have h3 : (acc * 10 + (bs[i].toNat - 48) + 1) * 10 ^ (e - (i + 1)) ≤ (acc + 1) * (10 ^ (e - (i + 1)) * 10) :=
      calc (acc * 10 + (bs[i].toNat - 48) + 1) * 10 ^ (e - (i + 1))
          ≤ (10 * (acc + 1)) * 10 ^ (e - (i + 1)) := Nat.mul_le_mul_right _ h2
        _ = (acc + 1) * (10 ^ (e - (i + 1)) * 10) := by ac_rfl
    omega

theorem readL_lt18 (bs : List UInt8) (i e : Nat) (he : e ≤ bs.length) (h18 : e - i ≤ 18) (hd : DigitsIn bs i e) :
    readL bs i e 0 < tenE := by
  have h := readL_lt bs e he _ i 0 rfl hd
  have : 10 ^ (e - i) ≤ 10 ^ 18 := Nat.pow_le_pow_right (by decide) h18
  rw [tenE_eq]; omega

theorem bw_lt {a b : Nat} (h : bw (a < b) ≠ 0) : a < b := by
  by_cases e : a < b
  · exact e
  · simp [bw, e] at h

theorem tenE_lt_cap : tenE < natCap := by unfold tenE natCap; decide

theorem digitsIn_sub {bs : List UInt8} {i e i' e' : Nat} (hd : DigitsIn bs i e) (h1 : i ≤ i') (h2 : e' ≤ e) :
    DigitsIn bs i' e' := fun k hk a1 a2 => hd k hk (by omega) (by omega)

theorem bufOK_ext {C : Ctx} {bufJ : Nat} {b : ByteArray} (h : BufOK C bufJ b) {H' : List (BitVec 64)}
    (hp : C.H <+: H') : BufOK (ctxH C H') bufJ b :=
  ⟨packed_prefix h.pk hp, h.al, Nat.lt_of_lt_of_le h.len hp.length_le, h.plat, h.small⟩

section
variable {σ : Type}

/-- `readNatSat` on a digit range of the buffer, as a call's answer. -/
theorem rn_ret {C : Ctx} (hok : CtxOK C) {bufJ : Nat} {b : ByteArray} (hbuf : BufOK C bufJ b) {s : AState}
    {Δ : Env} {M' : Mem} {D' : List MlS} (q' c' : Nat) (h1 : q' ≤ c') (h2 : c' ≤ b.size)
    (hd : DigitsIn b.data.toList q' c') (t : PState σ) (callee : HolFiniteMapExact MlS (ValueHOL 64))
    (ht : Inv C s Δ M' D' t) (c1 : callee.lookup sB = some (.val (.word (cellA C bufJ))))
    (c2 : callee.lookup sI = some (.val (.word (BitVec.ofNat 64 q'))))
    (c3 : callee.lookup sE = some (.val (.word (BitVec.ofNat 64 c')))) :
    RetP (callEntryStateHOLFinite t callee) rnFun
      (fun w => w = BitVec.ofNat 64 (min (readL b.data.toList q' c' 0) natCap)) := by
  have hb := bytesAt_congr (t := t)
    (bufOK_bytes (H := C.H) hok hbuf (by rw [ctxH_self]; exact ht) hbuf.pk (Nat.le_refl _))
    (u := callEntryStateHOLFinite t callee) rfl rfl rfl
  exact retP_of_retSpec (rnFun_spec _ (cellA C bufJ) b.data.toList q' c' hb h1 (by simp; omega) hd c1 c3 c2) rfl

end

def dcB := ofString "dcb"
def dcQ := ofString "dcq"
def dcE := ofString "dce"
def dcM := ofString "dcm"
def dcH := ofString "dch"
def dcX := ofString "dcx"
def dcT := ofString "dct"
def dcP := ofString "dcp"
def dcL := ofString "dcl"
def dcY := ofString "dcy"
def dcS := ofString "dcs"
def dcU := ofString "dcu"
def dcR := ofString "dcr"
def fBigDec := ofString "bigDec"

def bdParams : List MlS := [dcB, dcQ, dcE]
def bdLocals : List MlS := [dcM, dcH, dcX, dcT, dcP, dcL, dcY, dcS, dcU, dcR]

def bdCore (C : Ctx) : ProgHOL 64 :=
  .ite (.cmp .lower (vv dcE) (.op .add [vv dcQ, .const 19]))
   (.seq (callTo dcH fReadNat [vv dcB, vv dcQ, vv dcE])
     (wblkP C dcX (vv dcH) (.return (vv dcX))))
   (.seq (.assign .local dcM (.op .sub [vv dcE, .const 18]))
   (.seq (.call (some (some (.local, dcX), none)) fBigDec [vv dcB, vv dcQ, vv dcM])
   (wblkP C dcT (.const (BitVec.ofNat 64 tenE))
   (.seq (.call (some (some (.local, dcP), none)) ConPanqueque.T.Big.fMul [vv dcX, vv dcT])
   (.seq (callTo dcL fReadNat [vv dcB, vv dcM, vv dcE])
   (wblkP C dcY (vv dcL)
   (.seq (.assign .local dcS (.load .one (vv dcP)))
   (.seq (.assign .local dcU (.load .one (vv dcY)))
   (.ite (.cmp .lower (vv dcS) (vv dcU))
     (.seq (.call (some (some (.local, dcR), none)) ConPanqueque.T.Big.fAdd [vv dcY, vv dcP]) (.return (vv dcR)))
     (.seq (.call (some (some (.local, dcR), none)) ConPanqueque.T.Big.fAdd [vv dcP, vv dcY]) (.return (vv dcR))))))))))))

def bdBody (C : Ctx) : ProgHOL 64 := prologue bdLocals (bdCore C)

section
variable {σ : Type}

theorem bd_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ bdLocals → (ctxEnv C ++ bdParams.zip vals).get x = none :=
  Knot.params_none C bdLocals bdParams vals (by decide) (by decide)

/-- **`bigDec`**: the digits `[q, c)` of the buffer as a fresh limb block. -/
theorem bigDec_spec (n : Nat) : ∀ (C : Ctx) (hok : CtxOK C) (s : AState) (bufJ : Nat) (b : ByteArray)
    (hbuf : BufOK C bufJ b) (q c : Nat), c - q = n → q ≤ c → c ≤ b.size → DigitsIn b.data.toList q c →
    C.code.lookup fReadNat = some ([(sB, .one), (sI, .one), (sE, .one)], rnFun, .one) →
    C.code.lookup ConPanqueque.T.Big.fMul = some (ConPanqueque.T.Big.mulParams.map (fun p => (p, ShapeHOL.one)),
      ConPanqueque.T.Big.mulBody C, .one) →
    C.code.lookup ConPanqueque.T.Big.fAdd = some (ConPanqueque.T.Big.addParams.map (fun p => (p, ShapeHOL.one)),
      ConPanqueque.T.Big.addBody C, .one) →
    C.code.lookup fBigDec = some (bdParams.map (fun p => (p, ShapeHOL.one)), bdBody C, .one) →
    SpecR (σ := σ) (Pre C s (bdParams.zip [cellA C bufJ, BitVec.ofNat 64 q, BitVec.ofNat 64 c])) (bdBody C) s
      (pure (readL b.data.toList q c 0) : AM Nat) (ConPanqueque.T.Big.PostH C s) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro C hok s bufJ b hbuf q c hn hqc hcb hd hcR hcM hcA hcD
  have hsmall := hbuf.small
  have hplat := hbuf.plat
  have hcap := natCap_lt
  have hB : ConPanqueque.T.Big.B = 2 ^ 64 := rfl
  refine specR_prologue (ConPanqueque.T.Big.postH_locals C s) (bd_none C _) ?_
  have gB : (ctxEnv C ++ bdParams.zip [cellA C bufJ, BitVec.ofNat 64 q, BitVec.ofNat 64 c]).get dcB =
      some (cellA C bufJ) := by simp +decide [Env.get, bdParams, ctxEnv]
  have gQ : (ctxEnv C ++ bdParams.zip [cellA C bufJ, BitVec.ofNat 64 q, BitVec.ofNat 64 c]).get dcQ =
      some (BitVec.ofNat 64 q) := by simp +decide [Env.get, bdParams, ctxEnv]
  have gE : (ctxEnv C ++ bdParams.zip [cellA C bufJ, BitVec.ofNat 64 q, BitVec.ofNat 64 c]).get dcE =
      some (BitVec.ofNat 64 c) := by simp +decide [Env.get, bdParams, ctxEnv]
  generalize ctxEnv C ++ bdParams.zip [cellA C bufJ, BitVec.ofNat 64 q, BitVec.ofNat 64 c] = Γ at gB gQ gE
  have hD : ∀ x ∈ bdLocals, x ∈ ctxLocals ++ bdLocals := fun x hx => List.mem_append_right _ hx
  unfold bdCore
  refine specR_ifI _ _ (sev_lower Γ (vv dcE) (.op .add [vv dcQ, .const 19]) c (q + 19)
    (by simp [sev, vv, gE]) (by simp only [sev, vv, gQ, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
                                rw [show (19 : BitVec 64) = BitVec.ofNat 64 19 from rfl, BitVec.ofNat_add_ofNat])
    (by omega) (by omega)) (fun hlt => ?_) (fun hge => ?_)
  · -- at most 18 digits: one word
    have h18 : c < q + 19 := bw_lt hlt
    refine specR_retP3 dcH fReadNat sB sI sE rnFun (vv dcB) (vv dcQ) (vv dcE) (cellA C bufJ)
      (BitVec.ofNat 64 q) (BitVec.ofNat 64 c) _ (by decide) (by decide) (by decide) (hD _ (by decide)) hcR
      (by simp [sev, vv, gB]) (by simp [sev, vv, gQ]) (by simp [sev, vv, gE])
      (fun t callee ht c1 c2 c3 => rn_ret hok hbuf q c hqc hcb hd t callee ht c1 c2 c3) (fun w hw => ?_)
    subst hw
    have hlt18 := readL_lt18 b.data.toList q c (by simp; omega) (by omega) hd
    have hlt' := tenE_lt_cap
    have emin : min (readL b.data.toList q c 0) natCap = readL b.data.toList q c 0 := by omega
    rw [emin]
    refine specR_wblkI hok dcX (vv dcH) (readL b.data.toList q c 0) (by unfold natCap at hlt'; rw [hB]; omega)
      (fun a => by simp (config := {decide := true}) [sev, vv, Env.get_cons]) (hD _ (by decide))
      (fun H1 o1 hp1 hb1 => ?_)
    refine specR_returnI (vv dcX) (cellA C o1) (by simp [sev, vv, Env.get_cons]) (fun t ht => ?_)
    exact ⟨H1, o1, hp1, rfl, hb1, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩
  · -- more: the head recursively, times `10^18`, plus the last 18 digits
    have h19 : q + 19 ≤ c := by
      by_cases h : c < q + 19
      · simp [bw, h] at hge
      · omega
    refine specR_assignI dcM _ (BitVec.ofNat 64 (c - 18)) (hD _ (by decide))
      (by simp only [sev, vv, gE, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
          rw [show (18 : BitVec 64) = BitVec.ofNat 64 18 from rfl, BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]) ?_
    let Γ1 : Env := (dcM, BitVec.ofNat 64 (c - 18)) :: Γ
    let hi := readL b.data.toList q (c - 18) 0
    let lo := readL b.data.toList (c - 18) c 0
    have hsplit : readL b.data.toList q c 0 = hi * tenE + lo := by
      rw [readL_split b.data.toList q (c - 18) c (by omega) (by omega) (by simp; omega),
        show c - (c - 18) = 18 by omega, tenE_eq]
    rw [hsplit]
    refine ConPanqueque.T.Big.specR_callPH (C := C) (k := fun _ => (pure (hi * tenE + lo) : AM Nat))
      dcX fBigDec bdParams [vv dcB, vv dcQ, vv dcM] (bdBody C)
      [cellA C bufJ, BitVec.ofNat 64 q, BitVec.ofNat 64 (c - 18)] hi (by decide) rfl (hD _ (by decide)) hcD
      ⟨by simp +decide [Γ1, sev, vv, Env.get_cons, gB], by simp +decide [Γ1, sev, vv, Env.get_cons, gQ],
       by simp +decide [Γ1, sev, vv, Env.get_cons], trivial⟩
      (ih (c - 18 - q) (by omega) C hok s bufJ b hbuf q (c - 18) rfl (by omega) (by omega)
        (digitsIn_sub hd (Nat.le_refl _) (by omega)) hcR hcM hcA hcD)
      (fun H1 o1 hp1 hb1 => ?_)
    refine specR_wblkI (C := ctxH C H1) (ctxOK_H hok _) dcT (.const (BitVec.ofNat 64 tenE)) tenE (by decide)
      (fun a => rfl) (hD _ (by decide)) (fun H2 o2 hp2 hb2 => ?_)
    have hp2' : H1 <+: H2 := hp2
    refine specR_atEntry fun t2 ht2 => ?_
    have hl1 := ConPanqueque.T.Big.blk_small (C := ctxH C H2) (ctxOK_H hok _) ht2.sr (blkAt_mono hb1 hp2')
    refine ConPanqueque.T.Big.specR_callPH (C := ctxH C H2) (k := fun _ => (pure (hi * tenE + lo) : AM Nat))
      dcP ConPanqueque.T.Big.fMul ConPanqueque.T.Big.mulParams [vv dcX, vv dcT] (ConPanqueque.T.Big.mulBody C)
      [cellA C o1, cellA C o2] (hi * tenE) (by decide) rfl (hD _ (by decide)) hcM
      ⟨by simp +decide [sev, vv, Env.get_cons], by simp +decide [sev, vv, Env.get_cons]; rfl, trivial⟩
      (ConPanqueque.T.Big.mul_spec (ctxH C H2) (ctxOK_H hok _) s hi tenE o1 o2 (blkAt_mono hb1 hp2') hb2
        (by have := len_le1 (w := tenE) (by decide); omega))
      (fun H4 o4 hp4 hb4 => ?_)
    have hp4' : H2 <+: H4 := hp4
    have hp14 : C.H <+: H4 := hp1.trans (hp2'.trans hp4')
    refine specR_retP3 dcL fReadNat sB sI sE rnFun (vv dcB) (vv dcM) (vv dcE) (cellA C bufJ)
      (BitVec.ofNat 64 (c - 18)) (BitVec.ofNat 64 c) _ (by decide) (by decide) (by decide) (hD _ (by decide)) hcR
      (by simp +decide [Γ1, sev, vv, Env.get_cons, gB]) (by simp +decide [Γ1, sev, vv, Env.get_cons])
      (by simp +decide [Γ1, sev, vv, Env.get_cons, gE])
      (fun t callee ht c1 c2 c3 => rn_ret (C := ctxH C H4) (ctxOK_H hok _) (bufOK_ext hbuf hp14) (c - 18) c
        (by omega) hcb (digitsIn_sub hd (by omega) (Nat.le_refl _)) t callee ht c1 c2 c3) (fun w hw => ?_)
    subst hw
    have hlo : lo < tenE := readL_lt18 b.data.toList (c - 18) c (by simp; omega) (by omega)
      (digitsIn_sub hd (by omega) (Nat.le_refl _))
    have hlt' := tenE_lt_cap
    have emin : min lo natCap = lo := by omega
    refine specR_wblkI (C := ctxH C H4) (ctxOK_H hok _) dcY (vv dcL) lo
      (by unfold natCap at hlt'; rw [hB]; omega)
      (fun a => by simp +decide [sev, vv, Env.get_cons]; exact congrArg (BitVec.ofNat 64) emin) (hD _ (by decide)) (fun H5 o5 hp5 hb5 => ?_)
    have hp5' : H4 <+: H5 := hp5
    have hb4' := blkAt_mono hb4 hp5'
    have hl0 : (ctxH C H5).H[o4]? = some (BitVec.ofNat 64 (Enc.limbs (hi * tenE)).length) := hb4'.1
    have hl5 : (ctxH C H5).H[o5]? = some (BitVec.ofNat 64 (Enc.limbs lo).length) := hb5.1
    refine UD.specR_heapLoadI' (C := ctxH C H5) dcS (vv dcP) o4 _ hl0 (hD _ (by decide))
      (by simp +decide [sev, vv, Env.get_cons]; rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H5) dcU (vv dcY) o5 _ hl5 (hD _ (by decide))
      (by simp +decide [sev, vv, Env.get_cons]; rfl) ?_
    refine specR_atEntry fun t5 ht5 => ?_
    have hsa := ConPanqueque.T.Big.blk_small (C := ctxH C H5) (ctxOK_H hok _) ht5.sr hb4'
    have hsb := ConPanqueque.T.Big.blk_small (C := ctxH C H5) (ctxOK_H hok _) ht5.sr hb5
    have hlt := ConPanqueque.T.Big.word_lt_iff (Enc.limbs (hi * tenE)).length (Enc.limbs lo).length
      (by rw [hB]; omega) (by rw [hB]; omega)
    have hlo1 := len_le1 (w := lo) (by rw [hB]; unfold tenE at hlo; omega)
    by_cases hab : (Enc.limbs (hi * tenE)).length < (Enc.limbs lo).length
    · refine specR_ifI _ 1 (by simp +decide [sev, vv, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlt.mpr hab])
        (fun _ => ?_) (fun h => absurd h (by decide))
      rw [Nat.add_comm]
      refine ConPanqueque.T.Big.specR_callPH (C := ctxH C H5) (k := fun _ => (pure (lo + hi * tenE) : AM Nat))
        dcR ConPanqueque.T.Big.fAdd ConPanqueque.T.Big.addParams [vv dcY, vv dcP] (ConPanqueque.T.Big.addBody C)
        [cellA C o5, cellA C o4] (lo + hi * tenE) (by decide) rfl (hD _ (by decide)) hcA
        ⟨by simp +decide [sev, vv, Env.get_cons]; rfl, by simp +decide [sev, vv, Env.get_cons]; rfl, trivial⟩
        (ConPanqueque.T.Big.add_spec (ctxH C H5) (ctxOK_H hok _) s lo (hi * tenE) o5 o4 hb5 hb4' (by omega) (by omega))
        (fun H6 o6 hp6 hb6 => ?_)
      refine specR_returnI (vv dcR) (cellA C o6) (by simp [sev, vv, Env.get_cons]; rfl) (fun t ht => ?_)
      exact ⟨H6, o6, hp14.trans (hp5'.trans hp6), rfl, hb6, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩
    · refine specR_ifI _ 0 (by simp +decide [sev, vv, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL,
          (not_congr hlt).mpr hab])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine ConPanqueque.T.Big.specR_callPH (C := ctxH C H5) (k := fun _ => (pure (hi * tenE + lo) : AM Nat))
        dcR ConPanqueque.T.Big.fAdd ConPanqueque.T.Big.addParams [vv dcP, vv dcY] (ConPanqueque.T.Big.addBody C)
        [cellA C o4, cellA C o5] (hi * tenE + lo) (by decide) rfl (hD _ (by decide)) hcA
        ⟨by simp +decide [sev, vv, Env.get_cons]; rfl, by simp +decide [sev, vv, Env.get_cons]; rfl, trivial⟩
        (ConPanqueque.T.Big.add_spec (ctxH C H5) (ctxOK_H hok _) s (hi * tenE) lo o4 o5 hb4' hb5 (by omega) (by omega))
        (fun H6 o6 hp6 hb6 => ?_)
      refine specR_returnI (vv dcR) (cellA C o6) (by simp [sev, vv, Env.get_cons]; rfl) (fun t ht => ?_)
      exact ⟨H6, o6, hp14.trans (hp5'.trans hp6), rfl, hb6, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩

/-- A `natVal` at or above the cap, its digits in `[kQ, kN)`: `bigDec` builds the block, `litBlk` interns it. -/
def bigNatP (C : Ctx) : ProgHOL 64 :=
  capG fI (tblFreshP fx (vv fTE) (vv fCap) (vv fI)
    (.seq (.call (some (some (.local, kS2), none)) fBigDec [vv kBA, vv kQ, vv kN])
    (.seq (.call (some (some (.local, fh), none)) ConPanqueque.T.Big.fLitB [vv kS2])
      (tblSetP (vv fTE) (vv fI) (vv fh) (.return (.const 0))))))

theorem bigNat_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hcR : C.code.lookup fReadNat = some ([(sB, .one), (sI, .one), (sE, .one)], rnFun, .one))
    (hcM : C.code.lookup ConPanqueque.T.Big.fMul = some (ConPanqueque.T.Big.mulParams.map (fun p => (p, ShapeHOL.one)),
      ConPanqueque.T.Big.mulBody C, .one))
    (hcA : C.code.lookup ConPanqueque.T.Big.fAdd = some (ConPanqueque.T.Big.addParams.map (fun p => (p, ShapeHOL.one)),
      ConPanqueque.T.Big.addBody C, .one))
    (hcB : C.code.lookup ConPanqueque.T.Big.fLitB =
      some ([(ConPanqueque.T.Big.iLx, .one)], ConPanqueque.T.Big.litBlkBody C, .one))
    (hcD : C.code.lookup fBigDec = some (bdParams.map (fun p => (p, ShapeHOL.one)), bdBody C, .one))
    (s : AState) (Γ : Env) (M : Mem) (D : List MlS)
    (hD : ∀ x ∈ [kD2, kM2, kH2, kL2, fx, fh, kX2, kT2, kY2, kP2, kS2], x ∈ D)
    (st : StateD) (jE cap : Nat) (hrel : TblRel C.H jE cap st.exprs) (hcap : 8 * cap < 2 ^ 64)
    (bufJ : Nat) (b : ByteArray) (hbuf : BufOK C bufJ b) (q c : Nat) (hqc : q ≤ c) (hcb : c ≤ b.size)
    (hd : DigitsIn b.data.toList q c) (n : Nat) (hn : n = readL b.data.toList q c 0) (i : Nat)
    (hTE : Γ.get fTE = some (cellA C jE)) (hC : Γ.get fCap = some (BitVec.ofNat 64 cap))
    (hI : Γ.get fI = some (BitVec.ofNat 64 (min i natCap)))
    (hQ : Γ.get kQ = some (BitVec.ofNat 64 q)) (hN : Γ.get kN = some (BitVec.ofNat 64 c))
    (hBA : Γ.get kBA = some (cellA C bufJ)) :
    SpecR (Inv (σ := σ) C s Γ M D) (bigNatP C) s (parseExprEntryD st i (.natVal n)) (ExPost C jE cap st i) := by
  have := natCap_lt
  unfold bigNatP
  refine specR_capG fI i hI (fun hiN hI' => ?_)
  refine specR_exFresh (hD fx (by simp)) st jE cap hrel hcap i (by omega) hTE hC hI' (fun hic hg => ?_)
  have hm : parseExprEntryD st i (.natVal n) =
      (internE (.lit (.natVal n)) >>= fun e => (pure { st with exprs := st.exprs.insert i e } : AM StateD)) := by
    simp [parseExprEntryD, StateD.freshExpr, IdTable.bound_eq, hg]
  rw [hm]
  refine specR_dropMem ?_
  refine ConPanqueque.T.Big.specR_callPH (C := C) (k := fun _ =>
      internE (.lit (.natVal n)) >>= fun e => (pure { st with exprs := st.exprs.insert i e } : AM StateD))
    kS2 fBigDec bdParams [vv kBA, vv kQ, vv kN] (bdBody C) [cellA C bufJ, BitVec.ofNat 64 q, BitVec.ofNat 64 c] n
    (by decide) rfl (hD _ (by simp)) hcD
    ⟨by simp +decide [sev, vv, Env.get_cons, hBA], by simp +decide [sev, vv, Env.get_cons, hQ],
     by simp +decide [sev, vv, Env.get_cons, hN], trivial⟩
    (by rw [hn]; exact bigDec_spec _ C hok s bufJ b hbuf q c rfl hqc hcb hd hcR hcM hcA hcD)
    (fun H5 o5 hp5 hb5 => ?_)
  have hp5' : C.H <+: H5 := hp5
  refine ConPanqueque.T.Big.specR_callKH (C := ctxH C H5) fh ConPanqueque.T.Big.fLitB [ConPanqueque.T.Big.iLx]
    [vv kS2] (ConPanqueque.T.Big.litBlkBody C) [cellA C o5] (by decide) rfl (hD fh (by simp)) hcB
    ⟨by simp +decide [sev, vv, Env.get_cons], trivial⟩
    (ConPanqueque.T.Big.litBlk_spec ra (ctxH C H5) (ctxOK_H hok _) s _ o5 hb5) (fun a s' H6 hp6 => ?_)
  have hp6' : H5 <+: H6 := hp6
  refine specR_weakenH (C := C) (H := H6) (hp5'.trans hp6') ?_
  refine specR_tblSetI hok jE cap st.exprs hrel hcap (vv fTE) (vv fI) (vv fh)
    (by simp +decide [sev, vv, Env.get_cons, hTE]) i hic a
    (by simp +decide [sev, vv, Env.get_cons, hI'])
    (by simp [sev, vv, Env.get_cons]) (fun hrel' => ?_)
  exact specR_returnI (.const 0) 0 rfl (fun t ht => ⟨_, sr_of_eq ht.sr rfl rfl rfl rfl, hrel', rfl, rfl, rfl⟩)

end

end ConPanqueque.Front
