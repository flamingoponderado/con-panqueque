import ConPanqueque.T.Str.Views
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# `byteLitData`: a byte array literal's field

`byteLitSpine(cons, ofNat, nil, block, i, len)`: the twin's `byteLitConsSpine` at the bytes from index `i` on, read
from the block `[len, b₁, …]` (one byte a word).  `byteLitData(h)`: the twin's `byteLitData b` at the handle `h` of
the literal `b`: copy its bytes to the heap, intern the pieces in the twin's order, build the spine.
-/

namespace ConPanqueque.T.Str

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big

def blC := ofString "blc"
def blO := ofString "blo"
def blN := ofString "bln"
def blB := ofString "blb"
def blI := ofString "bli"
def blL := ofString "bll"
def blX := ofString "blx"
def blR := ofString "blr"
def blT := ofString "blt"
def fBl := ofString "byteLitSpine"
def blParams : List MlS := [blC, blO, blN, blB, blI, blL]
def blLocals : List MlS := [blX, blR, blT]

def blBody : ProgHOL 64 := prologue blLocals
  (.ite (.cmp .equal (vv blI) (vv blL)) (.return (vv blN))
  (.seq (.assign .local blX (.op .add [vv blB, .shift .lsl (.op .add [vv blI, .const 1]) (.const 3)]))
  (.seq (.assign .local blX (.load .one (vv blX)))
  (.seq (.call (some (some (.local, blR), none)) fBl [vv blC, vv blO, vv blN, vv blB, .op .add [vv blI, .const 1], vv blL])
  (.seq (.call (some (some (.local, blT), none)) fLitW [vv blX])
  (cApp blT blO blT (cApp blT blC blT (cApp blT blT blR (.return (vv blT))))))))))

def bdH := ofString "bdh"
def bdB := ofString "bdb"
def bdL := ofString "bdl"
def bdU := ofString "bdu"
def bdN := ofString "bdn"
def bdC := ofString "bdc"
def bdO := ofString "bdo"
def bdS := ofString "bds"
def bdA := ofString "bda"
def fByteData := ofString "byteLitData"

def bdBody (C : Ctx) : ProgHOL 64 := prologue [bdB, bdL, bdU, bdN, bdC, bdO, bdS, bdA]
  (.seq (.call (some (some (.local, bdB), none)) fLitH [vv bdH])
  (.seq (.assign .local bdL (.load .one (vv bdB)))
  (cE C PIN_UINT8 bdU
  (cZ C PIN_LIST_NIL bdN
  (cApp bdN bdN bdU
  (cZ C PIN_LIST_CONS bdC
  (cApp bdC bdC bdU
  (cE C PIN_UINT8_OF_NAT bdO
  (.seq (.call (some (some (.local, bdS), none)) fBl [vv bdC, vv bdO, vv bdN, vv bdB, .const 0, vv bdL])
  (cZ C PIN_ARRAY_MK bdA
  (cApp bdA bdA bdU
  (cApp bdA bdA bdS
  (.return (vv bdA))))))))))))))

/-- The code `byteLitData` calls. -/
structure ByteCodes (C : Ctx) : Prop where
  p : PartCodes C
  bl : C.code.lookup fBl = some (blParams.map (fun p => (p, ShapeHOL.one)), blBody, .one)
  lw : C.code.lookup fLitW = some ([(wV, .one)], lwBody C, .one)
  lb : LitHash.LitBCode C
  lit : C.code.lookup fLitH = some ([cH].map (fun p => (p, ShapeHOL.one)), litBody C, .one)

theorem byteCodes_H {C : Ctx} (hc : ByteCodes C) (H : List (BitVec 64)) : ByteCodes (ctxH C H) :=
  ⟨partCodes_H hc.p H, hc.bl, hc.lw, (by cases hc.lb; constructor <;> assumption), hc.lit⟩

section
variable {σ : Type}

theorem specR_retE {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} (e : ExpHOL 64) (h : EIdx)
    (he : sev Γ e = some (Enc.idxW h)) : SpecR (Inv (σ := σ) C s Γ M D) (.return e) s (pure h) (PostE C) :=
  specR_returnI _ (Enc.idxW h) he (fun _t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

/-- **`byteLitSpine`**. -/
theorem bl_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : ByteCodes C)
    (bs : List UInt8) (ob : Nat) (hb : BlkAt C.H ob (bs.map fun b => BitVec.ofNat 64 b.toNat)) (hlen : bs.length < 2 ^ 58)
    (cons ofN nilE : EIdx) :
    ∀ (xs : List UInt8) (i : Nat) (s : AState), bs.drop i = xs → i ≤ bs.length →
      SpecR (σ := σ) (Pre C s (blParams.zip [Enc.idxW cons, Enc.idxW ofN, Enc.idxW nilE, cellA C ob,
        BitVec.ofNat 64 i, BitVec.ofNat 64 bs.length])) blBody s (byteLitConsSpine cons ofN nilE xs) (PostE C) := by
  intro xs
  induction xs with
  | nil =>
    intro i s hd hi
    have hi' : i = bs.length := by have := congrArg List.length hd; simp at this; omega
    subst hi'
    refine specR_prologue (postE_locals C) (Knot.params_none C _ blParams _ (by decide) (by decide)) ?_
    rw [byteLitConsSpine]
    refine specR_ifI _ (boolW true) (sev_eqB (v1 := BitVec.ofNat 64 bs.length) (v2 := BitVec.ofNat 64 bs.length)
      (by simp +decide [Env.get, blParams, ctxEnv]) (by simp +decide [Env.get, blParams, ctxEnv]) (by simp)) (fun _ => ?_)
      (fun h => absurd h (by decide))
    exact specR_retE _ nilE (by simp +decide [Env.get, blParams, ctxEnv])
  | cons x xs ih =>
    intro i s hd hi
    have hil : i < bs.length := by
      have := congrArg List.length hd; simp at this; omega
    have hget : bs[i]? = some x := by
      have := congrArg (·[0]?) hd; simpa using this
    have hcell : C.H[ob + 1 + i]? = some (BitVec.ofNat 64 x.toNat) := by
      have := hb.2 i (by simpa using hil)
      obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hget
      simpa [h2] using this
    have hd' : bs.drop (i + 1) = xs := by rw [← List.drop_drop, hd]; rfl
    refine specR_prologue (postE_locals C) (Knot.params_none C _ blParams _ (by decide) (by decide)) ?_
    rw [byteLitConsSpine]
    refine specR_ifI _ (boolW false) (sev_eqB (v1 := BitVec.ofNat 64 i) (v2 := BitVec.ofNat 64 bs.length)
      (by simp +decide [Env.get, blParams, ctxEnv]) (by simp +decide [Env.get, blParams, ctxEnv])
      (by rw [ofNat_inj (by omega) (by omega)]; simp; omega)) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_assignI blX _ (cellA C (ob + 1 + i)) (by decide)
      (by simp +decide [sev, Env.get, blParams, ctxEnv]; exact slP_eq' C ob i (by omega)) ?_
    refine UD.specR_heapLoadI' blX (vv blX) (ob + 1 + i) _ hcell (by decide) (by simp) ?_
    refine ILP.callE_spec blR fBl blParams _ blBody [Enc.idxW cons, Enc.idxW ofN, Enc.idxW nilE, cellA C ob,
      BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 bs.length] (by decide) rfl (by decide) hc.bl
      ⟨by simp +decide [Env.get, blParams, ctxEnv], by simp +decide [Env.get, blParams, ctxEnv],
        by simp +decide [Env.get, blParams, ctxEnv], by simp +decide [Env.get, blParams, ctxEnv],
        by simp +decide [sev, Env.get, blParams, ctxEnv]; exact BitVec.ofNat_add_ofNat .., by simp +decide [Env.get, blParams, ctxEnv], trivial⟩
      (ih (i + 1) s hd' hil) (fun rest s1 => ?_)
    refine callK_spec blT fLitW [wV] [vv blX] (lwBody C) [BitVec.ofNat 64 x.toNat] (by decide) rfl (by decide) hc.lw
      ⟨by simp +decide [Env.get], trivial⟩ (lw_spec ra C hok hc.lb s1 x.toNat (by have := x.toNat_lt; omega)) (fun lit s2 => ?_)
    refine specR_cAppI ra hok hc.p blT blO blT ofN lit (by decide) (by simp +decide [Env.get, blParams, ctxEnv]) (by simp)
      (fun byte s3 => ?_)
    refine specR_cAppI ra hok hc.p blT blC blT cons byte (by decide) (by simp +decide [Env.get, blParams, ctxEnv]) (by simp)
      (fun f s4 => ?_)
    refine specR_congr (m' := internE (.app f rest) >>= fun r => pure r) (by simp) ?_
    refine specR_cAppI ra hok hc.p blT blT blR f rest (by decide) (by simp) (by simp +decide [Env.get]) (fun r s5 => ?_)
    exact specR_retE _ r (by simp)

/-- **`byteLitData`**. -/
theorem bd_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : ByteCodes C)
    (s : AState) (h : EIdx) (b : ByteArray) (hv : s.store.view h = some (.lit (.byteArrayVal b))) :
    SpecR (σ := σ) (Pre C s ([bdH].zip [Enc.idxW h])) (bdBody C) s (byteLitData b) (PostE C) := by
  refine specR_prologue (postE_locals C) (Knot.params_none C _ [bdH] _ (by decide) (by decide)) ?_
  refine specR_callPG bdB fLitH [cH] [vv bdH] (litBody C) [Enc.idxW h] (Enc.bytesW b) (by decide) rfl (by decide)
    hc.lit ⟨by simp +decide [Env.get, ctxEnv], trivial⟩ (litg_spec C hok s h _ 2 (Enc.bytesW b) hv rfl)
    (fun H1 o hp1 hb => ?_)
  refine specR_mono (R := PostE (ctxH C H1)) ?_ (fun _ h => h) (fun _ _ _ _ h => ⟨h.1, sr_weakenH h.2 hp1⟩)
  have hok1 := ctxOK_H hok H1
  have hc1 := byteCodes_H hc H1
  refine UD.specR_heapLoadI' (C := ctxH C H1) bdL (vv bdB) o _ hb.1 (by decide) (by simp; rfl) ?_
  refine specR_atEntry fun t0 ht0 => ?_
  have hsl := blk_small0 (C := ctxH C H1) hok1 ht0.sr hb
  have hln : (Enc.bytesW b).length = b.data.toList.length := by simp [Enc.bytesW]
  simp only [byteLitData, pinUInt8, pinListNil, pinListCons, pinUInt8OfNat, pinArrayMk]
  refine specR_cEI ra hok1 hc1.p PIN_UINT8 (by decide) bdU (by decide) (fun uc s1 => ?_)
  refine specR_cZI ra hok1 hc1.p PIN_LIST_NIL (by decide) bdN (by decide) (fun ln s2 => ?_)
  refine specR_cAppI ra hok1 hc1.p bdN bdN bdU ln uc (by decide) (by simp) (by simp +decide [Env.get]) (fun nilE s3 => ?_)
  refine specR_cZI ra hok1 hc1.p PIN_LIST_CONS (by decide) bdC (by decide) (fun lc s4 => ?_)
  refine specR_cAppI ra hok1 hc1.p bdC bdC bdU lc uc (by decide) (by simp) (by simp +decide [Env.get]) (fun cons s5 => ?_)
  refine specR_cEI ra hok1 hc1.p PIN_UINT8_OF_NAT (by decide) bdO (by decide) (fun ofN s6 => ?_)
  refine ILP.callE_spec bdS fBl blParams _ blBody [Enc.idxW cons, Enc.idxW ofN, Enc.idxW nilE, cellA C o,
    BitVec.ofNat 64 0, BitVec.ofNat 64 b.data.toList.length] (by decide) rfl (by decide) hc1.bl
    ⟨by simp +decide [Env.get], by simp +decide [Env.get], by simp +decide [Env.get], by simp +decide [Env.get], rfl,
      by simp +decide [Env.get, hln], trivial⟩
    (bl_spec ra (ctxH C H1) hok1 hc1 b.data.toList o hb (by omega) cons ofN nilE b.data.toList 0 s6 rfl (Nat.zero_le _))
    (fun sp s7 => ?_)
  refine specR_cZI ra hok1 hc1.p PIN_ARRAY_MK (by decide) bdA (by decide) (fun am s8 => ?_)
  refine specR_cAppI ra hok1 hc1.p bdA bdA bdU am uc (by decide) (by simp) (by simp +decide [Env.get]) (fun ama s9 => ?_)
  refine specR_congr (m' := internE (.app ama sp) >>= fun r => pure r) (by simp) ?_
  refine specR_cAppI ra hok1 hc1.p bdA bdA bdS ama sp (by decide) (by simp) (by simp +decide [Env.get]) (fun r s10 => ?_)
  exact specR_retE _ r (by simp)

end

end ConPanqueque.T.Str
