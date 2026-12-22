import ConPanqueque.T.Str.Parts
import ConPanqueque.T.LInternLv
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# Shapes of the literals' constants

Each test takes a stored constant as two words `(n, ty)`: the number of its level parameters and its type.  The
twin's tests build the expected type and end in `lpFreeTyIs ci t` or `defnLpFreeTyIs ci t`; both are a function
`f` of the built type `t`, and `TyT f n ty` says the two words decide it (`n = 0 ∧ ty = t`).  So one Pancake
function serves both tests, a missing constant (`n ≠ 0`), and an entry of another kind (`n ≠ 0`).

* `arrowTyIs(n, ty, a, b)`: `a → b` (`charOfNatOk`, `uint8OfNatTyOk`, the byte operations' types);
* `utf8TyIs(n, ty)`: `ByteArray → Prop` (`isValidUTF8TyOk`);
* `strOfBytesTyIs(n, ty)`: `stringOfByteArrayTyOk`;
* `strOfListTyIs(n, ty)`: `stringOfListOk`, over `listCharTy()`;
* `byteArrMkTyIs(n, ty)`: `byteArrayMkTyOk`;
* `arrMkTyIs(n, lps, ty)`: `arrayMkTyOk` (one level parameter, read off the block at `lps`).

`byteArrayTyOk`, `uint8TyOk` and `charTyOk` are `stringTyOk`, and `arrayTyOk` is `listTyOk`, so the tests of
`T/Decl/LitShape.lean` (`litShapeSort`, `litShapeList`) serve them.
-/

namespace ConPanqueque.T.Str

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big

/-- The words `(n, ty)` decide the test `f` of a built type. -/
def TyT (f : EIdx → Bool) (n ty : BitVec 64) : Prop := ∀ t, f t = true ↔ n = 0 ∧ ty = Enc.idxW t

theorem len_zero_iff {α : Type} (l : List α) (h : l.length < 2 ^ 63) : BitVec.ofNat 64 l.length = 0 ↔ l.isEmpty = true := by
  rw [show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl, ofNat_inj (by omega) (by omega)]
  cases l <;> simp

theorem tyT_some (c : IConstantInfo) (h : c.toConstantVal.levelParams.length < 2 ^ 63) :
    TyT (lpFreeTyIs (some c)) (BitVec.ofNat 64 c.toConstantVal.levelParams.length) (Enc.idxW c.toConstantVal.type) := by
  intro t
  rw [len_zero_iff _ h, ← idx_eqB]; simp [lpFreeTyIs]

theorem tyT_none (n ty : BitVec 64) (hn : n ≠ 0) : TyT (lpFreeTyIs none) n ty := fun t => by
  simp only [lpFreeTyIs]; exact ⟨fun h => absurd h (by simp), fun h => absurd h.1 hn⟩

theorem tyT_defn (cv : IConstantVal) (v : EIdx) (hh : ConLeche.ReducibilityHint) (h : cv.levelParams.length < 2 ^ 63) :
    TyT (defnLpFreeTyIs (some (.defnInfo cv v hh))) (BitVec.ofNat 64 cv.levelParams.length) (Enc.idxW cv.type) := by
  intro t
  rw [len_zero_iff _ h, ← idx_eqB]; simp [defnLpFreeTyIs]

theorem tyT_defn_none (n ty : BitVec 64) (hn : n ≠ 0) : TyT (defnLpFreeTyIs none) n ty :=
  fun t => by
    simp only [defnLpFreeTyIs]; exact ⟨fun h => absurd h (by simp), fun h => absurd h.1 hn⟩

theorem tyT_defn_other (c : IConstantInfo) (n ty : BitVec 64) (hn : n ≠ 0) (hc : ∀ cv v h, c ≠ .defnInfo cv v h) :
    TyT (defnLpFreeTyIs (some c)) n ty := fun t => by
  cases c with
  | defnInfo cv v h => exact absurd rfl (hc cv v h)
  | _ => simp only [defnLpFreeTyIs]; exact ⟨fun h => absurd h (by simp), fun h => absurd h.1 hn⟩

/-! ## The functions -/

def tyN := ofString "tyn"
def tyT := ofString "tyt"
def tyA := ofString "tya"
def tyB := ofString "tyb"
def tyC := ofString "tyc"
def tyD := ofString "tyd"
def tyX := ofString "tyx"
def tyY := ofString "tyy"
def tyR := ofString "tyr"
def tyP := ofString "typ"
def tyK := ofString "tyk"
def tyParams : List MlS := [tyN, tyT]
def arrowParams : List MlS := [tyN, tyT, tyX, tyY]
def tyLocals : List MlS := [tyA, tyB, tyC, tyD, tyR]

/-- `return n == 0 && ty == r`. -/
def tyRet : ProgHOL 64 := .return (.op .and [.cmp .equal (vv tyN) (.const 0), .cmp .equal (vv tyT) (vv tyR)])

def fArrowTy := ofString "arrowTyIs"
def fUtf8Ty := ofString "utf8TyIs"
def fSobTy := ofString "strOfBytesTyIs"
def fListChar := ofString "listCharTy"
def fSolTy := ofString "strOfListTyIs"
def fBamTy := ofString "byteArrMkTyIs"
def fArrMkTy := ofString "arrMkTyIs"

def arrowBody : ProgHOL 64 := prologue tyLocals
  (.seq (.call (some (some (.local, tyA), none)) fConstE [vv tyX])
  (.seq (.call (some (some (.local, tyB), none)) fConstE [vv tyY])
  (cAll tyR tyA tyB tyRet)))

def utf8Body (C : Ctx) : ProgHOL 64 := prologue tyLocals
  (cE C PIN_BYTE_ARRAY tyA
  (.seq (.assign .local tyB (.load .one (.const (ecell C (C.PO + pinCount + 1)))))
  (.seq (.call (some (some (.local, tyB), none)) fInternSort [vv tyB])
  (cAll tyR tyA tyB tyRet))))

def sobBody (C : Ctx) : ProgHOL 64 := prologue tyLocals
  (cE C PIN_BYTE_ARRAY tyA
  (cE C PIN_BYTE_ARRAY_IS_VALID_UTF8 tyB
  (.seq (.call (some (some (.local, tyC), none)) fInternBVar [.const 0])
  (cApp tyC tyB tyC
  (cE C PIN_STRING tyD
  (cAll tyD tyC tyD
  (cAll tyR tyA tyD tyRet)))))))

def listCharBody (C : Ctx) : ProgHOL 64 := prologue [tyA, tyB]
  (cZ C PIN_LIST tyA (cE C PIN_CHAR tyB (cApp tyA tyA tyB (.return (vv tyA)))))

def solBody (C : Ctx) : ProgHOL 64 := prologue tyLocals
  (.seq (.call (some (some (.local, tyA), none)) fListChar [])
  (cE C PIN_STRING tyB
  (cAll tyR tyA tyB tyRet)))

def bamBody (C : Ctx) : ProgHOL 64 := prologue tyLocals
  (cZ C PIN_ARRAY tyA (cE C PIN_UINT8 tyB (cApp tyC tyA tyB
  (cE C PIN_BYTE_ARRAY tyD (cAll tyR tyC tyD tyRet)))))

def arrMkParams : List MlS := [tyN, tyP, tyT]

/-- `x := internLs [z]; rest` (the one-level list, over a fresh key cell). -/
def lsOne (C : Ctx) (x z : MlS) (rest : ProgHOL 64) : ProgHOL 64 :=
  allocP C x (.const 8) (.seq (.store (vv x) (vv z))
    (.seq (.call (some (some (.local, x), none)) fInternLs [vv x, .const 1]) rest))

/-- `x := internConst(pin i, us); rest`. -/
def cConst (C : Ctx) (i : Nat) (x us : MlS) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local x (.load .one (.const (ecell C (C.PO + i)))))
    (.seq (.call (some (some (.local, x), none)) fInternConst [vv x, vv us]) rest)

def arrMkBody (C : Ctx) : ProgHOL 64 := prologue [tyA, tyB, tyC, tyD, tyX, tyY, tyR, tyK]
  (.ite (.cmp .equal (vv tyN) (.const 1))
  (.seq (.assign .local tyA (.load .one (.op .add [vv tyP, .const 8])))
  (.seq (.call (some (some (.local, tyA), none)) fInternLParam [vv tyA])
  (.seq (.call (some (some (.local, tyB), none)) fInternLSucc [vv tyA])
  (.seq (.call (some (some (.local, tyB), none)) fInternSort [vv tyB])
  (lsOne C tyK tyA
  (cConst C PIN_LIST tyC tyK
  (cConst C PIN_ARRAY tyD tyK
  (.seq (.call (some (some (.local, tyX), none)) fInternBVar [.const 0])
  (.seq (.call (some (some (.local, tyY), none)) fInternBVar [.const 1])
  (cApp tyC tyC tyX
  (cApp tyD tyD tyY
  (cAll tyC tyC tyD
  (cAll tyR tyB tyC
  (.return (.cmp .equal (vv tyT) (vv tyR))))))))))))))))
  (.return (.const 0)))

structure ShapeCodes (C : Ctx) : Prop where
  p : PartCodes C
  bv : C.code.lookup fInternBVar = some ([(lIw, .one)], bvarBody, .one)
  so : C.code.lookup fInternSort = some ([(lEu, .one)], sortBody, .one)
  lc : C.code.lookup fListChar = some ([], listCharBody C, .one)

/-- The level interns `arrMkTyIs` also calls. -/
structure ArrMkCodes (C : Ctx) : Prop where
  s : ShapeCodes C
  lp : C.code.lookup fInternLParam = some ([(lEn, .one)], internLParamBody, .one)
  lsu : C.code.lookup fInternLSucc = some ([(lEu, .one)], internLSuccBody, .one)

section
variable {σ : Type}

theorem ty_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ tyLocals → (ctxEnv C ++ tyParams.zip vals).get x = none :=
  Knot.params_none C _ tyParams _ (by decide) (by decide)

theorem tyRet_spec {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {f : EIdx → Bool} {n ty : BitVec 64}
    (hf : TyT f n ty) (r : EIdx) (hN : Γ.get tyN = some n) (hT : Γ.get tyT = some ty)
    (hR : Γ.get tyR = some (Enc.idxW r)) :
    SpecR (Inv (σ := σ) C s Γ M D) tyRet s (pure (f r)) (PostB C) := by
  refine specR_returnI _ (boolW (f r)) ?_ (fun t ht => postB_of _ ht)
  have e : f r = (decide (n = 0) && decide (ty = Enc.idxW r)) := by
    rw [Bool.eq_iff_iff, hf r]; simp
  rw [e]
  exact sev_andB (sev_eqB (v1 := n) (v2 := 0) (by simpa using hN) rfl (by simp))
    (sev_eqB (v1 := ty) (v2 := Enc.idxW r) (by simpa using hT) (by simpa using hR) (by simp))

/-- **`arrowTyIs`**: `arrowConsts a b`, then the test. -/
theorem arrow_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : PartCodes C) (s : AState)
    (f : EIdx → Bool) (n ty : BitVec 64) (hf : TyT f n ty) (a b : NIdx) :
    SpecR (σ := σ) (Pre C s (arrowParams.zip [n, ty, Enc.idxW a, Enc.idxW b])) arrowBody s
      (arrowConsts a b >>= fun t => pure (f t)) (PostB C) := by
  refine specR_prologue (postB_locals C) (Knot.params_none C _ arrowParams _ (by decide) (by decide)) ?_
  simp only [arrowConsts, bind_assoc]
  refine ILP.callE_spec tyA fConstE [ceN] [vv tyX] (ceBody C) [Enc.idxW a] (by decide) rfl (by decide) hc.ce
    ⟨by simp +decide [Env.get, arrowParams, ctxEnv], trivial⟩ (ce_spec ra C hok hc.ic s _) (fun ac s1 => ?_)
  refine ILP.callE_spec tyB fConstE [ceN] [vv tyY] (ceBody C) [Enc.idxW b] (by decide) rfl (by decide) hc.ce
    ⟨by simp +decide [Env.get, arrowParams, ctxEnv], trivial⟩ (ce_spec ra C hok hc.ic s1 _) (fun bc s2 => ?_)
  refine specR_cAllI ra hok hc tyR tyA tyB ac bc (by decide) (by simp +decide [Env.get]) (by simp) (fun t s3 => ?_)
  exact tyRet_spec hf t (by simp +decide [Env.get, arrowParams, ctxEnv]) (by simp +decide [Env.get, arrowParams, ctxEnv])
    (by simp)

/-- **`utf8TyIs`**. -/
theorem utf8_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : ShapeCodes C) (s : AState)
    (ci : Option IConstantInfo) (n ty : BitVec 64) (hf : TyT (lpFreeTyIs ci) n ty) :
    SpecR (σ := σ) (Pre C s (tyParams.zip [n, ty])) (utf8Body C) s (isValidUTF8TyOk ci) (PostB C) := by
  refine specR_prologue (postB_locals C) (ty_none C _) ?_
  simp only [isValidUTF8TyOk, pinByteArray, zeroLevel]
  refine specR_cEI ra hok hc.p PIN_BYTE_ARRAY (by decide) tyA (by decide) (fun ba s1 => ?_)
  refine specR_pinXI hok pinZeroLevel 1 C.pins.zeroLevel _ (fun s hp => pinZeroLevel_run hok hp)
    (pin_zeroLevel_cell hok) tyB (by decide) ?_
  refine ILP.callE_spec tyB fInternSort [lEu] [vv tyB] sortBody [Enc.idxW C.pins.zeroLevel] (by decide) rfl (by decide) hc.so
    ⟨by simp, trivial⟩ (by exact sort_body_spec ra C hok s1 _) (fun p s2 => ?_)
  refine specR_cAllI ra hok hc.p tyR tyA tyB ba p (by decide) (by simp +decide [Env.get]) (by simp) (fun t s3 => ?_)
  exact tyRet_spec hf t (by simp +decide [Env.get, tyParams, ctxEnv]) (by simp +decide [Env.get, tyParams, ctxEnv]) (by simp)

/-- **`strOfBytesTyIs`**. -/
theorem sob_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : ShapeCodes C) (s : AState)
    (ci : Option IConstantInfo) (n ty : BitVec 64) (hf : TyT (lpFreeTyIs ci) n ty) :
    SpecR (σ := σ) (Pre C s (tyParams.zip [n, ty])) (sobBody C) s (stringOfByteArrayTyOk ci) (PostB C) := by
  refine specR_prologue (postB_locals C) (ty_none C _) ?_
  simp only [stringOfByteArrayTyOk, pinByteArray, pinByteArrayIsValidUtf8, pinString]
  refine specR_cEI ra hok hc.p PIN_BYTE_ARRAY (by decide) tyA (by decide) (fun ba s1 => ?_)
  refine specR_cEI ra hok hc.p PIN_BYTE_ARRAY_IS_VALID_UTF8 (by decide) tyB (by decide) (fun vc s2 => ?_)
  refine ILP.callE_spec tyC fInternBVar [lIw] [.const 0] bvarBody [BitVec.ofNat 64 0] (by decide) rfl (by decide) hc.bv
    ⟨rfl, trivial⟩ (by exact bvar_body_spec ra C hok s2 0 (by decide)) (fun b0 s3 => ?_)
  refine specR_cAppI ra hok hc.p tyC tyB tyC vc b0 (by decide) (by simp +decide [Env.get]) (by simp) (fun va s4 => ?_)
  refine specR_cEI ra hok hc.p PIN_STRING (by decide) tyD (by decide) (fun sc s5 => ?_)
  refine specR_cAllI ra hok hc.p tyD tyC tyD va sc (by decide) (by simp +decide [Env.get]) (by simp) (fun inn s6 => ?_)
  refine specR_cAllI ra hok hc.p tyR tyA tyD ba inn (by decide) (by simp +decide [Env.get]) (by simp) (fun t s7 => ?_)
  exact tyRet_spec hf t (by simp +decide [Env.get, tyParams, ctxEnv]) (by simp +decide [Env.get, tyParams, ctxEnv]) (by simp)

/-- **`listCharTy`**. -/
theorem listChar_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : PartCodes C) (s : AState) :
    SpecR (σ := σ) (Pre C s (([] : List MlS).zip [])) (listCharBody C) s listCharTy (PostE C) := by
  refine specR_prologue (postE_locals C) (Knot.params_none C _ [] _ (by decide) (by decide)) ?_
  simp only [listCharTy, pinList, pinChar]
  refine specR_cZI ra hok hc PIN_LIST (by decide) tyA (by decide) (fun lc s1 => ?_)
  refine specR_cEI ra hok hc PIN_CHAR (by decide) tyB (by decide) (fun cc s2 => ?_)
  refine specR_congr (m' := internE (.app lc cc) >>= fun r => pure r) (by simp) ?_
  refine specR_cAppI ra hok hc tyA tyA tyB lc cc (by decide) (by simp +decide [Env.get]) (by simp) (fun r s3 => ?_)
  exact specR_returnI _ (Enc.idxW r) (by simp) (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

/-- **`strOfListTyIs`**. -/
theorem sol_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : ShapeCodes C) (s : AState)
    (ci : Option IConstantInfo) (n ty : BitVec 64) (hf : TyT (defnLpFreeTyIs ci) n ty) :
    SpecR (σ := σ) (Pre C s (tyParams.zip [n, ty])) (solBody C) s (stringOfListOk ci) (PostB C) := by
  refine specR_prologue (postB_locals C) (ty_none C _) ?_
  simp only [stringOfListOk, pinString]
  refine ILP.callE_spec tyA fListChar [] [] (listCharBody C) [] (by decide) rfl (by decide) hc.lc trivial
    (listChar_spec ra C hok hc.p s) (fun lct s1 => ?_)
  refine specR_cEI ra hok hc.p PIN_STRING (by decide) tyB (by decide) (fun sc s2 => ?_)
  refine specR_cAllI ra hok hc.p tyR tyA tyB lct sc (by decide) (by simp +decide [Env.get]) (by simp) (fun t s3 => ?_)
  exact tyRet_spec hf t (by simp +decide [Env.get, tyParams, ctxEnv]) (by simp +decide [Env.get, tyParams, ctxEnv]) (by simp)

/-- **`byteArrMkTyIs`**. -/
theorem bam_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : PartCodes C) (s : AState)
    (ci : Option IConstantInfo) (n ty : BitVec 64) (hf : TyT (lpFreeTyIs ci) n ty) :
    SpecR (σ := σ) (Pre C s (tyParams.zip [n, ty])) (bamBody C) s (byteArrayMkTyOk ci) (PostB C) := by
  refine specR_prologue (postB_locals C) (ty_none C _) ?_
  simp only [byteArrayMkTyOk, pinArray, pinUInt8, pinByteArray]
  refine specR_cZI ra hok hc PIN_ARRAY (by decide) tyA (by decide) (fun ac s1 => ?_)
  refine specR_cEI ra hok hc PIN_UINT8 (by decide) tyB (by decide) (fun uc s2 => ?_)
  refine specR_cAppI ra hok hc tyC tyA tyB ac uc (by decide) (by simp +decide [Env.get]) (by simp) (fun dom s3 => ?_)
  refine specR_cEI ra hok hc PIN_BYTE_ARRAY (by decide) tyD (by decide) (fun bc s4 => ?_)
  refine specR_cAllI ra hok hc tyR tyC tyD dom bc (by decide) (by simp +decide [Env.get]) (by simp) (fun t s5 => ?_)
  exact tyRet_spec hf t (by simp +decide [Env.get, tyParams, ctxEnv]) (by simp +decide [Env.get, tyParams, ctxEnv]) (by simp)

theorem specR_lsOneI {β : Type} (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C)
    (hls : C.code.lookup fInternLs = some ([(pKey, .one), (lEc, .one)], internLsBody, .one))
    {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64} {k : LsIdx → AM β}
    {R : β → BitVec 64 → AState → PState σ → Prop} (x z : MlS) (l : LIdx) (hx : x ∈ D) (hne : z ≠ x)
    (hz : Γ.get z = some (Enc.idxW l))
    (hk : ∀ us s' p, SpecR (Inv C s' ((x, Enc.idxW us) :: (x, p) :: Γ) [] D) rest s' (k us) R) :
    SpecR (Inv C s Γ M D) (lsOne C x z rest) s (internLsNode [l] >>= k) R := by
  refine specR_allocI x (.const 8) 1 (by decide) hx (fun _ => by simp [sev]) (fun H3 ws hpre hwl hcap => ?_)
  have hj : H3.length < (ctxH C (H3 ++ ws)).H.length := by show _ < (H3 ++ ws).length; simp; omega
  refine specR_heapStoreI (ctxOK_H hok _) (vv x) (vv z) _ hj (Enc.idxW l) (by simp; rfl) (by simp [Env.get, hne, hz]) ?_
  let H4 := (H3 ++ ws).set H3.length (Enc.idxW l)
  have hp0 : C.H <+: H4 := prefix_set_ge (hpre.trans (List.prefix_append _ _)) _ hpre.length_le _
  refine specR_callNIA (C := ctxH C H4) x fInternLs [pKey, lEc] [vv x, .const 1] internLsBody
    [cellA C H3.length, BitVec.ofNat 64 1] (by decide) rfl hx hls ⟨by simp, rfl, trivial⟩
    (PostLs (ctxH (ctxH C H4) C.H)) (fun a w _ H' => H' = C.H ∧ w = Enc.idxW a)
    (fun a w s' st ⟨hw, hsr⟩ => ⟨C.H, ⟨rfl, hw⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [pKey, lEc] _ rfl hlk)
      (internLs_body_spec ra (ctxH C H4) (ctxOK_H hok H4) s [l] H3.length C.H hp0
        hpre.length_le (by show H3.length + 1 ≤ H4.length; simp [H4]; omega) (by simp)
        (fun j hj => by
          have : j = 0 := by simpa using hj
          subst this
          show ((H3 ++ ws).set H3.length _)[H3.length + 0]? = _
          rw [Nat.add_zero, List.getElem?_set_self (by simp; omega)]; simp)))
    (fun zs w s2 H' ⟨e, hw⟩ => ?_)
  subst e; subst hw
  exact hk zs s2 _

theorem specR_cConstI {β : Type} (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : PartCodes C)
    {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64} {k : EIdx → AM β}
    {R : β → BitVec 64 → AState → PState σ → Prop} (i : Nat) (hi : i < pinCount) (x us : MlS) (u : LsIdx) (hx : x ∈ D)
    (hne : us ≠ x) (hu : Γ.get us = some (Enc.idxW u))
    (hk : ∀ h s', SpecR (Inv C s' ((x, Enc.idxW h) :: (x, Enc.idxW (C.pins.names[i]'(by rw [hok.pinsRel.1]; exact hi))) :: Γ)
      [] D) rest s' (k h) R) :
    SpecR (Inv C s Γ M D) (cConst C i x us rest) s (pinAt i >>= fun n => internE (.const n u) >>= k) R := by
  refine specR_pinAtI hok i hi x hx ?_
  exact ILP.callE_spec x fInternConst [lEn, lEus] [vv x, vv us] constBody [Enc.idxW _, Enc.idxW u] (by decide) rfl hx hc.ic
    ⟨by simp, by simp [Env.get, hne, hu], trivial⟩ (const_body_spec ra C hok s _ u) hk

/-- **`arrMkTyIs`**: the twin's `arrayMkTyOk` at a stored constant with level parameters `lps` and type `t`. -/
theorem arrMk_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : ArrMkCodes C)
    (s : AState) (c : IConstantInfo) (o : Nat) (hb : BlkAt C.H o (c.toConstantVal.levelParams.map Enc.idxW))
    (hl : c.toConstantVal.levelParams.length < 2 ^ 62) :
    SpecR (σ := σ) (Pre C s (arrMkParams.zip [BitVec.ofNat 64 c.toConstantVal.levelParams.length, cellA C o,
      Enc.idxW c.toConstantVal.type])) (arrMkBody C) s (arrayMkTyOk (some c)) (PostB C) := by
  refine specR_prologue (postB_locals C) (Knot.params_none C _ arrMkParams _ (by decide) (by decide)) ?_
  simp only [arrayMkTyOk]
  generalize c.toConstantVal = cv at *
  obtain ⟨nm, lps, t⟩ := cv
  simp only at hb hl ⊢
  refine specR_ifI _ (boolW (decide (lps.length = 1)))
    (sev_eqB (v1 := BitVec.ofNat 64 lps.length) (v2 := BitVec.ofNat 64 1) (by simp +decide [Env.get, arrMkParams, ctxEnv]) rfl
      (by rw [ofNat_inj (by omega) (by decide)]; simp)) (fun h => ?_) (fun h => ?_)
  swap
  · have h1 : lps.length ≠ 1 := by intro e; simp [e, boolW] at h
    match lps, h1 with
    | [], _ => exact specR_returnI _ (boolW false) rfl (fun t' ht => postB_of false ht)
    | [_], h1 => exact absurd rfl h1
    | _ :: _ :: _, _ => exact specR_returnI _ (boolW false) rfl (fun t' ht => postB_of false ht)
  have h1 : lps.length = 1 := Classical.byContradiction fun e => by simp [e, boolW] at h
  obtain ⟨p, rfl⟩ : ∃ p, lps = [p] := by
    match lps, h1 with
    | [p], _ => exact ⟨p, rfl⟩
  dsimp only
  have hw : C.H[o + 1 + 0]? = some (Enc.idxW p) := by simpa using hb.2 0 (by simp)
  refine UD.specR_heapLoadI' (C := C) tyA _ (o + 1 + 0) _ hw (by decide)
    (by simp +decide [sev, Env.get, arrMkParams, ctxEnv]; exact cellA_add8 C o) ?_
  refine callLN tyA fInternLParam [lEn] [vv tyA] internLParamBody [Enc.idxW p] (by decide) rfl (by decide)
    hc.lp ⟨by simp, trivial⟩ (.param p) (internLParam_body_spec ra C hok s p) (fun pl s1 _ => ?_)
  refine callLN tyB fInternLSucc [lEu] [vv tyA] internLSuccBody [Enc.idxW pl] (by decide) rfl (by decide)
    hc.lsu ⟨by simp, trivial⟩ (.succ pl) (internLSucc_body_spec ra C hok s1 pl) (fun sp s2 _ => ?_)
  refine ILP.callE_spec tyB fInternSort [lEu] [vv tyB] sortBody [Enc.idxW sp] (by decide) rfl (by decide) hc.s.so
    ⟨by simp, trivial⟩ (by exact sort_body_spec ra C hok s2 sp) (fun srt s3 => ?_)
  refine specR_lsOneI ra hok hc.s.p.ls tyK tyA pl (by decide) (by decide) (by simp +decide [Env.get]) (fun ps s4 _ => ?_)
  simp only [pinList, pinArray]
  refine specR_cConstI ra hok hc.s.p PIN_LIST (by decide) tyC tyK ps (by decide) (by decide) (by simp) (fun lc s5 => ?_)
  refine specR_cConstI ra hok hc.s.p PIN_ARRAY (by decide) tyD tyK ps (by decide) (by decide) (by simp +decide [Env.get]) (fun ac s6 => ?_)
  refine ILP.callE_spec tyX fInternBVar [lIw] [.const 0] bvarBody [BitVec.ofNat 64 0] (by decide) rfl (by decide) hc.s.bv
    ⟨rfl, trivial⟩ (by exact bvar_body_spec ra C hok s6 0 (by decide)) (fun b0 s7 => ?_)
  refine ILP.callE_spec tyY fInternBVar [lIw] [.const 1] bvarBody [BitVec.ofNat 64 1] (by decide) rfl (by decide) hc.s.bv
    ⟨rfl, trivial⟩ (by exact bvar_body_spec ra C hok s7 1 (by decide)) (fun b1 s8 => ?_)
  refine specR_cAppI ra hok hc.s.p tyC tyC tyX lc b0 (by decide) (by simp +decide [Env.get]) (by simp +decide [Env.get]) (fun dom s9 => ?_)
  refine specR_cAppI ra hok hc.s.p tyD tyD tyY ac b1 (by decide) (by simp +decide [Env.get]) (by simp +decide [Env.get]) (fun cod s10 => ?_)
  refine specR_cAllI ra hok hc.s.p tyC tyC tyD dom cod (by decide) (by simp +decide [Env.get]) (by simp) (fun inn s11 => ?_)
  refine specR_cAllI ra hok hc.s.p tyR tyB tyC srt inn (by decide) (by simp +decide [Env.get]) (by simp) (fun r s12 => ?_)
  exact specR_returnI _ (boolW (t == r))
    (sev_eqB (v1 := Enc.idxW t) (v2 := Enc.idxW r) (by simp +decide [Env.get, arrMkParams, ctxEnv]) (by simp) (idx_eqB _ _))
    (fun t' ht => postB_of _ ht)

end

end ConPanqueque.T.Str
