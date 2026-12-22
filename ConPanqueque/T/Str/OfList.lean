import ConPanqueque.T.Str.Shapes
import ConPanqueque.T.Str.Proj
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# The old string-literal rule: `ofListOn` and `strOfListExpand`

* `strOfListOk()`, `charOfNatOk()`, `charOk()`: the twin's shape tests at the stored `String.ofList`, `Char.ofNat`
  and `Char`;
* `ofListOn()`: the rule's guard;
* `strOfListExpand(a, b)`: the twin's function, `0` for `none`, else the handle plus one.
-/

namespace ConPanqueque.T.Str

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big

def olN := ofString "oln"
def olQ := ofString "olq"
def olK := ofString "olk"
def olL := ofString "oll"
def olY := ofString "oly"
def olA := ofString "ola"
def olB := ofString "olb"
def olR := ofString "olr"
def olLocals : List MlS := [olN, olQ, olK, olL, olY, olA, olB, olR]

/-- Read the constant record at `olQ`: its number of level parameters to `olL`, its type to `olY`. -/
def recTy (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local olL (.load .one (.op .add [vv olQ, .const 16])))
  (.seq (.assign .local olL (.load .one (vv olL)))
  (.seq (.assign .local olY (.load .one (.op .add [vv olQ, .const 24]))) rest))

/-- Look up the constant named `olN` and go on with the two words of `TyT` for `defnLpFreeTyIs`. -/
def lkDefn (C : Ctx) (K : ExpHOL 64 → ExpHOL 64 → ProgHOL 64) : ProgHOL 64 :=
  envFindP C olQ (vv olN)
  (.ite (.cmp .equal (vv olQ) (.const 0)) (K (.const 1) (.const 0))
  (.seq (.assign .local olQ (.op .sub [vv olQ, .const 1]))
  (.seq (.assign .local olK (.load .one (vv olQ)))
  (.ite (.cmp .equal (vv olK) (.const 1)) (recTy (K (vv olL) (vv olY))) (K (.const 1) (.const 0))))))

def pinP (C : Ctx) (x : MlS) (i : Nat) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local x (.load .one (.const (ecell C (C.PO + i))))) rest

def fSolOk := ofString "strOfListOk"
def fConOk := ofString "charOfNatOk"
def fChOk := ofString "charOk"
def fOfListOn := ofString "ofListOn"

def solOkBody (C : Ctx) : ProgHOL 64 := prologue olLocals
  (pinP C olN PIN_STRING_OF_LIST
  (lkDefn C fun n t => .seq (.call (some (some (.local, olR), none)) fSolTy [n, t]) (.return (vv olR))))

def conOkBody (C : Ctx) : ProgHOL 64 := prologue olLocals
  (pinP C olN PIN_CHAR_OF_NAT (pinP C olA PIN_NAT (pinP C olB PIN_CHAR
  (lkDefn C fun n t => .seq (.call (some (some (.local, olR), none)) fArrowTy [n, t, vv olA, vv olB]) (.return (vv olR))))))

def chOkBody (C : Ctx) : ProgHOL 64 := prologue olLocals
  (pinP C olN PIN_CHAR
  (envFindP C olQ (vv olN)
  (.ite (.cmp .equal (vv olQ) (.const 0)) (.return (.const 0))
  (.seq (.assign .local olQ (.op .sub [vv olQ, .const 1]))
  (recTy
  (.seq (.assign .local olR (.load .one (.const (ecell C (C.PO + pinCount + 2)))))
  (.return (.op .and [.cmp .equal (vv olL) (.const 0), .cmp .equal (vv olY) (vv olR)]))))))))

def andThen (f : MlS) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.call (some (some (.local, olR), none)) f []) (.ite (vv olR) rest (.return (.const 0)))

def ofListOnBody : ProgHOL 64 := prologue [olR]
  (andThen fStrTbl (andThen fSolOk (andThen fConOk
    (.seq (.call (some (some (.local, olR), none)) fChOk []) (.return (vv olR))))))

/-- The code `ofListOn` calls. -/
structure OfListCodes (C : Ctx) : Prop where
  s : ShapeCodes C
  ar : C.code.lookup fArrowTy = some (arrowParams.map (fun p => (p, ShapeHOL.one)), arrowBody, .one)
  sl : C.code.lookup fSolTy = some (tyParams.map (fun p => (p, ShapeHOL.one)), solBody C, .one)
  so : C.code.lookup fSolOk = some ([], solOkBody C, .one)
  co : C.code.lookup fConOk = some ([], conOkBody C, .one)
  ch : C.code.lookup fChOk = some ([], chOkBody C, .one)

section
variable {σ : Type}

theorem specR_recTy {β : Type} {C : Ctx} (hok : CtxOK C) {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {m : AM β} {R : β → BitVec 64 → AState → PState σ → Prop} (o : Nat) (ci : IConstantInfo) (hci : CIE C.EB C.EH o ci)
    (hD : olL ∈ D ∧ olY ∈ D) (hQ : Γ.get olQ = some (ecell C o))
    (hk : ci.toConstantVal.levelParams.length < 2 ^ 63 → ∀ w,
      SpecR (Inv C s ((olY, Enc.idxW ci.toConstantVal.type) :: (olL, BitVec.ofNat 64 ci.toConstantVal.levelParams.length) ::
        (olL, w) :: Γ) M D) rest s m R) :
    SpecR (Inv C s Γ M D) (recTy rest) s m R := by
  obtain ⟨⟨_, ⟨wl, hwl, hl⟩, hty⟩, _⟩ := hci
  obtain ⟨ol, rfl, hbl⟩ := hl
  refine specR_atEntry fun t0 ht0 => ?_
  have hln : ci.toConstantVal.levelParams.length < 2 ^ 63 := by
    have h1 := blkAt_len (H := C.EH) (o := ol) hbl
    have h2 := ht0.sr.env.1.len
    have h3 := hok.envLay
    simp only [List.length_map] at h1
    omega
  have off : ∀ k : Nat, ecell C o + BitVec.ofNat 64 (8 * k) = ecell C (o + k) := ecell_add C o
  refine specR_envLoadI olL _ (o + 1 + 1) _ hD.1 (by simp [sev, hQ]; exact off 2) hwl ?_
  refine specR_envLoadI olL _ ol _ hD.1 (by simp; rfl) hbl.1 ?_
  refine specR_envLoadI olY _ (o + 1 + 2) _ hD.2 (by simp +decide [sev, Env.get, hQ]; exact off 3) hty ?_
  rw [List.length_map]
  exact hk hln _

/-- The lookup: every branch goes on with words deciding `defnLpFreeTyIs` at the stored constant. -/
theorem specR_lkDefnI {β : Type} {C : Ctx} (hok : CtxOK C) (hc : PartCodes C) {s : AState} {Γ : Env} {M : Mem}
    {D : List MlS} {K : ExpHOL 64 → ExpHOL 64 → ProgHOL 64} {m : AM β} {R : β → BitVec 64 → AState → PState σ → Prop} (n : NIdx)
    (hN : Γ.get olN = some (Enc.idxW n)) (hkb : Γ.get lKb = some C.KB)
    (hD : olQ ∈ D ∧ olK ∈ D ∧ olL ∈ D ∧ olY ∈ D)
    (hk : ∀ (Γ' : Env) (e1 e2 : ExpHOL 64) (w1 w2 : BitVec 64), (∀ y, y ∉ [olQ, olK, olL, olY] → Γ'.get y = Γ.get y) →
      sev Γ' e1 = some w1 → sev Γ' e2 = some w2 → TyT (defnLpFreeTyIs (C.fe.find? n)) w1 w2 →
      SpecR (Inv C s Γ' [] D) (K e1 e2) s m R) :
    SpecR (Inv C s Γ M D) (lkDefn C K) s m R := by
  refine specR_envFindI hok hc.mg hc.mp olQ (vv olN) n hD.1 (by simpa using hN) hkb ?_
  have hrel := find_rel hok n
  cases hf : C.fe.find? n with
  | none =>
    simp only [hf] at hrel
    rw [hrel]
    refine specR_boolI _ true (sev_eqB (v1 := 0) (v2 := 0) (by simp [optWG]) rfl (by simp)) (fun _ => ?_)
      (fun h => absurd h (by decide))
    refine hk _ _ _ 1 0 (fun y hy => ?_) rfl rfl (by rw [hf]; exact tyT_defn_none _ _ (by decide))
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp [Env.get, hy]
  | some ci =>
    simp only [hf] at hrel
    obtain ⟨o, hM, hci⟩ := hrel
    rw [hM]
    refine specR_atEntry fun t0 ht0 => ?_
    have hoE : o < C.EN := Nat.lt_of_lt_of_le (cie_lt hci) ht0.sr.env.1.len
    refine specR_boolI _ false (sev_eqB (v1 := ecell C o + 1) (v2 := 0) (by simp [optWG]) rfl
      (by simpa using ecell_succ_ne hok hoE)) (fun h => absurd h (by decide)) (fun _ => ?_)
    refine specR_assignI olQ _ (ecell C o) hD.1 (by simp [sev, optWG]; exact BitVec.add_sub_cancel _ _) ?_
    obtain ⟨w, hw, hwd⟩ : ∃ w, C.EH[o]? = some w ∧ (w = 1 ↔ ∃ cv v h, ci = .defnInfo cv v h) := by
      obtain ⟨_, h2⟩ := hci
      cases ci with
      | defnInfo cv v h => exact ⟨1, h2.1, by simp⟩
      | axiomInfo v => exact ⟨0, h2, by simp⟩
      | thmInfo v => exact ⟨2, h2, by simp⟩
      | indInfo v c => exact ⟨3, h2.1, by simp⟩
      | ctorInfo v a b c => exact ⟨4, h2.1, by simp⟩
      | recInfo v a b c d => exact ⟨5, h2.1, by simp⟩
    refine specR_envLoadI olK _ o w hD.2.1 (by simp) hw ?_
    by_cases h1 : w = 1
    · obtain ⟨cv, v, h, rfl⟩ := hwd.mp h1
      refine specR_boolI _ true (sev_eqB (v1 := w) (v2 := 1) (by simp) rfl (by simpa using h1)) (fun _ => ?_)
        (fun h => absurd h (by decide))
      refine specR_recTy hok o _ hci hD.2.2 (by simp +decide [Env.get]) (fun hln wl => ?_)
      refine specR_dropM ?_
      refine hk _ _ _ _ _ (fun y hy => ?_) (by simp +decide [Env.get]; rfl) (by simp; rfl)
        (by rw [hf]; exact tyT_defn cv v h hln)
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      simp [Env.get, hy]
    · refine specR_boolI _ false (sev_eqB (v1 := w) (v2 := 1) (by simp) rfl (by simpa using h1))
        (fun h => absurd h (by decide)) (fun _ => ?_)
      refine hk _ _ _ 1 0 (fun y hy => ?_) rfl rfl (by
        rw [hf]; exact tyT_defn_other ci _ _ (by decide) (fun cv v h e => h1 (hwd.mpr ⟨cv, v, h, e⟩)))
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      simp [Env.get, hy]

theorem ol_none (C : Ctx) : ∀ x, x ∈ olLocals → (ctxEnv C ++ (([] : List MlS).zip [])).get x = none :=
  Knot.params_none C _ [] _ (by decide) (by decide)

/-- **`strOfListOk`**. -/
theorem solOk_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : OfListCodes C) (s : AState) :
    SpecR (σ := σ) (Pre C s (([] : List MlS).zip [])) (solOkBody C) s
      (pinStringOfList >>= fun sl => stringOfListOk (C.fe.find? sl)) (PostB C) := by
  refine specR_prologue (postB_locals C) (ol_none C) ?_
  refine specR_pinAtI hok PIN_STRING_OF_LIST (by decide) olN (by decide) ?_
  generalize C.pins.names[PIN_STRING_OF_LIST]'(by rw [hok.pinsRel.1]; decide) = n
  refine specR_lkDefnI hok hc.s.p n (by simp) (by simp +decide [Env.get, ctxEnv]) (by decide) (fun Γ' e1 e2 w1 w2 _ h1 h2 hT => ?_)
  exact callB_ret olR fSolTy tyParams [e1, e2] (solBody C) [w1, w2] (by decide) rfl (by decide) hc.sl ⟨h1, h2, trivial⟩
    (sol_spec ra C hok hc.s s _ w1 w2 hT)

/-- **`charOfNatOk`**. -/
theorem conOk_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : OfListCodes C) (s : AState) :
    SpecR (σ := σ) (Pre C s (([] : List MlS).zip [])) (conOkBody C) s
      (pinCharOfNat >>= fun co => charOfNatOk (C.fe.find? co)) (PostB C) := by
  refine specR_prologue (postB_locals C) (ol_none C) ?_
  unfold charOfNatOk
  refine specR_pinAtI hok PIN_CHAR_OF_NAT (by decide) olN (by decide) ?_
  refine specR_pinAtI hok PIN_NAT (by decide) olA (by decide) ?_
  refine specR_pinAtI hok PIN_CHAR (by decide) olB (by decide) ?_
  generalize C.pins.names[PIN_CHAR_OF_NAT]'(by rw [hok.pinsRel.1]; decide) = n
  generalize C.pins.names[PIN_NAT]'(by rw [hok.pinsRel.1]; decide) = nt
  generalize C.pins.names[PIN_CHAR]'(by rw [hok.pinsRel.1]; decide) = ch
  refine specR_lkDefnI hok hc.s.p n (by simp +decide [Env.get]) (by simp +decide [Env.get, ctxEnv]) (by decide)
    (fun Γ' e1 e2 w1 w2 hΓ h1 h2 hT => ?_)
  exact callB_ret olR fArrowTy arrowParams [e1, e2, vv olA, vv olB] arrowBody [w1, w2, Enc.idxW nt, Enc.idxW ch] (by decide) rfl
    (by decide) hc.ar ⟨h1, h2, by simp only [sev_vv]; rw [hΓ _ (by decide)]; simp +decide [Env.get],
      by simp only [sev_vv]; rw [hΓ _ (by decide)]; simp, trivial⟩
    (arrow_spec ra C hok hc.s.p s _ w1 w2 hT nt ch)

/-- **`charOk`**. -/
theorem chOk_spec (C : Ctx) (hok : CtxOK C) (hc : PartCodes C) (s : AState) :
    SpecR (σ := σ) (Pre C s (([] : List MlS).zip [])) (chOkBody C) s
      (pinChar >>= fun ch => charTyOk (C.fe.find? ch)) (PostB C) := by
  refine specR_prologue (postB_locals C) (ol_none C) ?_
  refine specR_pinAtI hok PIN_CHAR (by decide) olN (by decide) ?_
  generalize C.pins.names[PIN_CHAR]'(by rw [hok.pinsRel.1]; decide) = n
  refine specR_envFindI hok hc.mg hc.mp olQ (vv olN) n (by decide) (by simp) (by simp +decide [Env.get, ctxEnv]) ?_
  have hrel := find_rel hok n
  unfold charTyOk
  cases hf : C.fe.find? n with
  | none =>
    simp only [hf] at hrel
    rw [hrel]
    refine specR_boolI _ true (sev_eqB (v1 := 0) (v2 := 0) (by simp [optWG]) rfl (by simp)) (fun _ => ?_)
      (fun h => absurd h (by decide))
    exact specR_returnI _ (boolW false) rfl (fun t ht => postB_of false ht)
  | some ci =>
    simp only [hf] at hrel
    obtain ⟨o, hM, hci⟩ := hrel
    rw [hM]
    refine specR_atEntry fun t0 ht0 => ?_
    have hoE : o < C.EN := Nat.lt_of_lt_of_le (cie_lt hci) ht0.sr.env.1.len
    refine specR_boolI _ false (sev_eqB (v1 := ecell C o + 1) (v2 := 0) (by simp [optWG]) rfl
      (by simpa using ecell_succ_ne hok hoE)) (fun h => absurd h (by decide)) (fun _ => ?_)
    refine specR_assignI olQ _ (ecell C o) (by decide) (by simp [sev, optWG]; exact BitVec.add_sub_cancel _ _) ?_
    refine specR_recTy hok o _ hci (by decide) (by simp) (fun hln wl => ?_)
    simp only [stringTyOk, sortOne]
    refine specR_pinXI hok pinSortOne 2 C.pins.sortOne _ (fun s hp => pinSortOne_run hok hp) (pin_sortOne_cell hok)
      olR (by decide) ?_
    exact specR_returnI _ (boolW (ci.toConstantVal.levelParams.isEmpty && ci.toConstantVal.type == C.pins.sortOne))
      (sev_andB (sev_eqB (v1 := BitVec.ofNat 64 ci.toConstantVal.levelParams.length) (v2 := 0) (by simp +decide [Env.get]) rfl
          (len_zero_iff _ hln).symm)
        (sev_eqB (v1 := Enc.idxW ci.toConstantVal.type) (v2 := Enc.idxW C.pins.sortOne) (by simp +decide [Env.get]) (by simp)
          (idx_eqB _ _)))
      (fun t ht => postB_of _ ht)

/-- One guarded test of the chain. -/
theorem specR_andThenI {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest B : ProgHOL 64} {m : AM Bool}
    {k : AM Bool} (f : MlS) (hR : olR ∈ D) (hC : C.code.lookup f = some ([], B, .one))
    (hB : SpecR (Pre (σ := σ) C s (([] : List MlS).zip [])) B s m (PostB C))
    (hk : ∀ s' Γ', SpecR (Inv (σ := σ) C s' Γ' [] D) rest s' k (PostB C)) :
    SpecR (Inv (σ := σ) C s Γ M D) (andThen f rest) s (m >>= fun b => if !b then pure false else k) (PostB C) := by
  refine callB_spec olR f [] [] B [] (by decide) rfl hR hC trivial hB (fun b s1 => ?_)
  refine specR_boolI _ b (by simp) (fun hb => ?_) (fun hb => ?_)
  · rw [hb]; exact hk _ _
  · rw [hb]; exact specR_returnI _ (boolW false) rfl (fun t ht => postB_of false ht)

/-- **`ofListOn`**. -/
theorem on_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : OfListCodes C) (s : AState) :
    SpecR (σ := σ) (Pre C s (([] : List MlS).zip [])) ofListOnBody s (ofListOn C.fe) (PostB C) := by
  refine specR_prologue (postB_locals C) (Knot.params_none C _ [] _ (by decide) (by decide)) ?_
  refine specR_congr (m' := strTableOk C.fe >>= fun b => if !b then pure false else
    ((pinStringOfList >>= fun sl => stringOfListOk (C.fe.find? sl)) >>= fun b => if !b then pure false else
      ((pinCharOfNat >>= fun co => charOfNatOk (C.fe.find? co)) >>= fun b => if !b then pure false else
        (pinChar >>= fun ch => charTyOk (C.fe.find? ch))))) (by simp only [ofListOn, bind_assoc]) ?_
  refine specR_andThenI fStrTbl (by decide) hc.s.p.st (st_spec C hok hc.s.p s) (fun s1 Γ1 => ?_)
  refine specR_andThenI fSolOk (by decide) hc.so (solOk_spec ra C hok hc s1) (fun s2 Γ2 => ?_)
  refine specR_andThenI fConOk (by decide) hc.co (conOk_spec ra C hok hc s2) (fun s3 Γ3 => ?_)
  exact callB_ret olR fChOk [] [] (chOkBody C) [] (by decide) rfl (by decide) hc.ch trivial (chOk_spec C hok hc.s.p s3)

end

/-! ## `strLitOfList` from a copied block -/

def sbB := ofString "sbb"
def sbL := ofString "sbl"
def sbZ := ofString "sbz"
def sbK := ofString "sbk"
def sbU := ofString "sbu"
def sbN := ofString "sbn"
def sbC := ofString "sbc"
def sbO := ofString "sbo"
def sbS := ofString "sbs"
def sbR := ofString "sbr"
def fStrList := ofString "strLitOfListB"

/-- `strLitOfListB(b)`: the twin's `strLitOfList` at the string whose bytes are the block `b`. -/
def sbBody (C : Ctx) : ProgHOL 64 := prologue [sbL, sbZ, sbK, sbU, sbN, sbC, sbO, sbS, sbR]
  (.seq (.assign .local sbL (.load .one (vv sbB)))
  (.seq (.assign .local sbZ (.load .one (.const (ecell C (C.PO + pinCount + 1)))))
  (lsOne C sbK sbZ
  (cE C PIN_CHAR sbU
  (cConst C PIN_LIST_NIL sbN sbK
  (cApp sbN sbN sbU
  (cConst C PIN_LIST_CONS sbC sbK
  (cApp sbC sbC sbU
  (cE C PIN_CHAR_OF_NAT sbO
  (.seq (.call (some (some (.local, sbS), none)) fSl [vv sbC, vv sbO, vv sbN, vv sbB, .const 0, vv sbL])
  (cE C PIN_STRING_OF_LIST sbR
  (cApp sbR sbR sbS
  (.return (vv sbR))))))))))))))

structure StrListCodes (C : Ctx) : Prop where
  p : PartCodes C
  sl : SlCodes C

theorem strListCodes_H {C : Ctx} (hc : StrListCodes C) (H : List (BitVec 64)) : StrListCodes (ctxH C H) :=
  ⟨partCodes_H hc.p H, slCodes_H hc.sl H⟩

section
variable {σ : Type}

/-- **`strLitOfListB`**. -/
theorem sb_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : StrListCodes C)
    (s : AState) (str : String) (o : Nat) (hb : BlkAt C.H o (Enc.strW str)) :
    SpecR (σ := σ) (Pre C s ([sbB].zip [cellA C o])) (sbBody C) s (strLitOfList str) (PostE C) := by
  refine specR_prologue (postE_locals C) (Knot.params_none C _ [sbB] _ (by decide) (by decide)) ?_
  simp only [strLitOfList, zeroLevel, pinChar, pinListNil, pinListCons, pinCharOfNat, pinStringOfList]
  refine UD.specR_heapLoadI' sbL (vv sbB) o _ hb.1 (by decide) (by simp +decide [Env.get, ctxEnv]) ?_
  refine specR_atEntry fun t0 ht0 => ?_
  have hsl := blk_small0 hok ht0.sr hb
  refine specR_pinXI hok pinZeroLevel 1 C.pins.zeroLevel _ (fun s hp => pinZeroLevel_run hok hp)
    (pin_zeroLevel_cell hok) sbZ (by decide) ?_
  refine specR_lsOneI ra hok hc.p.ls sbK sbZ C.pins.zeroLevel (by decide) (by decide) (by simp) (fun zs s1 _ => ?_)
  refine specR_cEI ra hok hc.p PIN_CHAR (by decide) sbU (by decide) (fun chC s2 => ?_)
  refine specR_cConstI ra hok hc.p PIN_LIST_NIL (by decide) sbN sbK zs (by decide) (by decide) (by simp +decide [Env.get]) (fun ln s3 => ?_)
  refine specR_cAppI ra hok hc.p sbN sbN sbU ln chC (by decide) (by simp) (by simp +decide [Env.get]) (fun nilE s4 => ?_)
  refine specR_cConstI ra hok hc.p PIN_LIST_CONS (by decide) sbC sbK zs (by decide) (by decide) (by simp +decide [Env.get]) (fun lc s5 => ?_)
  refine specR_cAppI ra hok hc.p sbC sbC sbU lc chC (by decide) (by simp) (by simp +decide [Env.get]) (fun cons s6 => ?_)
  refine specR_cEI ra hok hc.p PIN_CHAR_OF_NAT (by decide) sbO (by decide) (fun ofE s7 => ?_)
  have hbs : BlkAt C.H o ((str.toByteArray.data.toList.map UInt8.toNat).map (BitVec.ofNat 64)) := by
    rw [← strW_bytes]; exact hb
  have hlen : (str.toByteArray.data.toList.map UInt8.toNat).length < 2 ^ 58 := by
    have := hsl; rw [strW_bytes] at this; simpa using this
  refine callK_spec sbS fSl slParams _ slBody [Enc.idxW cons, Enc.idxW ofE, Enc.idxW nilE, cellA C o, BitVec.ofNat 64 0,
      BitVec.ofNat 64 (str.toByteArray.data.toList.map UInt8.toNat).length] (by decide) rfl (by decide) hc.sl.sl
    ⟨by simp +decide [Env.get], by simp +decide [Env.get], by simp +decide [Env.get],
      by simp +decide [Env.get, ctxEnv], rfl, by simp +decide [Env.get, strW_bytes], trivial⟩
    (sl_spec ra C hok hc.sl _ o hbs hlen cons ofE nilE str.toList 0 s7
      (by rw [List.drop_zero]; exact bytes_chars str) (Nat.zero_le _)) (fun sp s8 => ?_)
  refine specR_cEI ra hok hc.p PIN_STRING_OF_LIST (by decide) sbR (by decide) (fun slC s9 => ?_)
  refine specR_congr (m' := internE (.app slC sp) >>= fun r => pure r) (by simp) ?_
  refine specR_cAppI ra hok hc.p sbR sbR sbS slC sp (by decide) (by simp) (by simp +decide [Env.get]) (fun r s10 => ?_)
  exact specR_retE _ r (by simp)

end

/-! ## `strOfListExpand` -/

def xpA := ofString "soe_a"
def xpB := ofString "soe_b"
def xpW := ofString "xpw"
def xpK := ofString "xpk"
def xpF := ofString "xpf"
def xpC := ofString "xpc"
def xpU := ofString "xpu"
def xpE := ofString "xpe"
def xpS := ofString "xps"
def xpR := ofString "xpr"
def fExpand := ofString "strOfListExpand"
def xpParams : List MlS := [xpA, xpB]
def xpLocals : List MlS := vwLocals ++ [xpW, xpK, xpF, xpC, xpU, xpE, xpS, xpR]
def ret0 : ProgHOL 64 := .return (.const 0)

/-- `strOfListExpand(a, b)`. -/
def xpBody (C : Ctx) : ProgHOL 64 := prologue xpLocals
  (.ite (tagIsE xpA 8) (.ite (isAppE (vv xpB))
    (nodeP xpA
    (.seq (.assign .local xpW (.load .one (vv lRp)))
    (.ite (.cmp .equal (vv xpW) (.const 1))
      (nodeP xpB
      (.seq (.assign .local xpF (.load .one (vv lRp)))
      (.ite (tagIsE xpF 3)
        (nodeP xpF
        (.seq (.assign .local xpC (.load .one (vv lRp)))
        (.seq (.assign .local xpU (.load .one (.op .add [vv lRp, .const 8])))
        (.seq (.assign .local xpE (.load .one (.const (ecell C (C.PO + pinCount + 0)))))
        (.seq (.assign .local xpS (.load .one (.const (ecell C (C.PO + PIN_STRING_OF_LIST)))))
        (.ite (.op .and [.cmp .equal (vv xpU) (vv xpE), .cmp .equal (vv xpC) (vv xpS)])
          (.seq (.call (some (some (.local, xpK), none)) fLitH [vv xpA])
          (.seq (.call (some (some (.local, xpR), none)) fOfListOn [])
          (.ite (vv xpR)
            (.seq (.call (some (some (.local, xpR), none)) fStrList [vv xpK]) (.return (.op .add [vv xpR, .const 1])))
            ret0)))
          ret0))))))
        ret0)))
      ret0)))
    ret0) ret0)

structure ExpandCodes (C : Ctx) : Prop where
  o : OfListCodes C
  on : C.code.lookup fOfListOn = some ([], ofListOnBody, .one)
  l : StrListCodes C
  sb : C.code.lookup fStrList = some ([(sbB, .one)], sbBody C, .one)
  lit : C.code.lookup fLitH = some ([cH].map (fun p => (p, ShapeHOL.one)), litBody C, .one)

theorem ofListCodes_H {C : Ctx} (hc : OfListCodes C) (H : List (BitVec 64)) : OfListCodes (ctxH C H) :=
  ⟨⟨partCodes_H hc.s.p H, hc.s.bv, hc.s.so, hc.s.lc⟩, hc.ar, hc.sl, hc.so, hc.co, hc.ch⟩

section
variable {σ : Type}

/-- **`strOfListExpand`**: the twin's `strOfListExpand`. -/
theorem xp_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : ExpandCodes C) (s : AState)
    (a b : EIdx) :
    SpecR (σ := σ) (Pre C s (xpParams.zip [Enc.idxW a, Enc.idxW b])) (xpBody C) s (strOfListExpand C.fe a b)
      (UD.PostO C) := by
  refine specR_prologue (UD.postO_locals C) (Knot.params_none C _ xpParams _ (by decide) (by decide)) ?_
  unfold strOfListExpand
  refine specR_tagIteV xpA a 8 (by decide) (by decide) (by simp +decide [Env.get, xpParams, ctxEnv]) (fun ha => ?_)
    (fun ha => ?_)
  swap
  · rw [show (a.tag == ETag.lit) = false from beq_false_of_ne ha]; exact postO_none
  refine specR_appTagI xpB b (by simp +decide [Env.get, xpParams, ctxEnv]) (fun hb => ?_) (fun hb => ?_)
  swap
  · rw [show (b.tag == ETag.app) = false from beq_false_of_ne hb, Bool.and_false]; exact postO_none
  rw [show (a.tag == ETag.lit && b.tag == ETag.app) = true by rw [ha, hb]; rfl]
  simp only [ite_true]
  refine specR_litNodeI xpA a ha (by simp +decide [Env.get, xpParams, ctxEnv]) (by decide)
    (by simp +decide [Env.get, ctxEnv]) (by simp +decide [Env.get, ctxEnv]) (by decide) (fun l P hv _ => ?_)
  obtain ⟨w0, ws, hw0, hw1⟩ : ∃ w0 ws, Enc.encLit ⟨l⟩ = w0 :: ws ∧ (w0 = 1 ↔ ∃ str, l = .strVal str) := by
    cases l with
    | natVal n => exact ⟨0, _, rfl, by simp⟩
    | strVal n => exact ⟨1, _, rfl, by simp⟩
    | byteArrayVal n => exact ⟨2, _, rfl, by simp⟩
  rw [hw0]
  refine specR_loadI' xpW (vv lRp) P (P + BitVec.ofNat 64 0) w0 (by decide) (by simp [vwΓ]) (by simp)
    (wordsAt_mem0 P w0 _ _) ?_
  by_cases h1 : w0 = 1
  swap
  · refine specR_boolI _ false (sev_eqB (v1 := w0) (v2 := 1) (by simp) rfl (by simpa using h1))
      (fun h => absurd h (by decide)) (fun _ => ?_)
    cases l with
    | strVal str => exact absurd (hw1.mpr ⟨str, rfl⟩) h1
    | natVal n => exact postO_none
    | byteArrayVal n => exact postO_none
  obtain ⟨str, rfl⟩ := hw1.mp h1
  refine specR_boolI _ true (sev_eqB (v1 := w0) (v2 := 1) (by simp) rfl (by simpa using h1)) (fun _ => ?_)
    (fun h => absurd h (by decide))
  dsimp only
  have g1 : ∀ y, y ∉ vwLocals → y ≠ xpW → Env.get ((xpW, w0) :: vwΓ C a (.lit (.strVal str)) P
      (ctxEnv C ++ xpParams.zip [Enc.idxW a, Enc.idxW b])) y = (ctxEnv C ++ xpParams.zip [Enc.idxW a, Enc.idxW b]).get y :=
    fun y h1 h2 => by simp only [Env.get, h2, ite_false]; exact vwΓ_get y h1
  have hA1 := (g1 xpA (by decide) (by decide)).trans
    (show _ = some (Enc.idxW a) by simp +decide [Env.get, xpParams, ctxEnv])
  have hB1 := (g1 xpB (by decide) (by decide)).trans
    (show _ = some (Enc.idxW b) by simp +decide [Env.get, xpParams, ctxEnv])
  have hF1 := (g1 lFle (by decide) (by decide)).trans (show _ = some C.FLe by simp +decide [Env.get, ctxEnv])
  have hd1 := (g1 lDir (by decide) (by decide)).trans (show _ = some C.L.DIR by simp +decide [Env.get, ctxEnv])
  generalize ((xpW, w0) :: vwΓ C a (.lit (.strVal str)) P (ctxEnv C ++ xpParams.zip [Enc.idxW a, Enc.idxW b])) = Γ1 at *
  refine specR_appNodeI xpB b hb hB1 (by decide) hF1 hd1 (by decide) (fun f x P2 hvb => ?_)
  refine specR_loadI' xpF (vv lRp) P2 (P2 + BitVec.ofNat 64 0) (Enc.idxW f) (by decide) (by simp [vwΓ]) (by simp)
    (wordsAt_mem0 P2 _ _ _) ?_
  dsimp only
  have g2 : ∀ y, y ∉ vwLocals → y ≠ xpF → Env.get ((xpF, Enc.idxW f) :: vwΓ C b (.app f x) P2 Γ1) y = Env.get Γ1 y :=
    fun y h1 h2 => by simp only [Env.get, h2, ite_false]; exact vwΓ_get y h1
  have hA2 := (g2 xpA (by decide) (by decide)).trans hA1
  have hF2 := (g2 lFle (by decide) (by decide)).trans hF1
  have hd2 := (g2 lDir (by decide) (by decide)).trans hd1
  have hf2 : Env.get ((xpF, Enc.idxW f) :: vwΓ C b (.app f x) P2 Γ1) xpF = some (Enc.idxW f) := by simp
  generalize ((xpF, Enc.idxW f) :: vwΓ C b (.app f x) P2 Γ1) = Γ2 at *
  refine specR_tagIteV xpF f 3 (by decide) (by decide) hf2 (fun hf => ?_) (fun hf => ?_)
  swap
  · rw [show (f.tag == ETag.const) = false from beq_false_of_ne hf]; exact postO_none
  rw [show (f.tag == ETag.const) = true by rw [hf]; rfl]
  simp only [ite_true]
  refine specR_constNodeI xpF f hf hf2 (by decide) hF2 hd2 (by decide) (fun c us P3 hvf => ?_)
  refine specR_loadI' xpC (vv lRp) P3 (P3 + BitVec.ofNat 64 0) (Enc.idxW c) (by decide) (by simp [vwΓ]) (by simp)
    (wordsAt_mem0 P3 _ _ _) ?_
  refine specR_loadI' xpU _ (P3 + 8) (P3 + BitVec.ofNat 64 8) (Enc.idxW us) (by decide) (by simp +decide [sev, vwΓ, Env.get]) rfl
    (wordsAt_mem1 P3 _ _ _ _) ?_
  refine specR_dropM ?_
  dsimp only
  simp only [emptyLevels, pinStringOfList]
  refine specR_pinXI hok pinEmptyLevels 0 C.pins.emptyLevels _ (fun s hp => pinEmptyLevels_run hok hp)
    (pin_emptyLevels_cell hok) xpE (by decide) ?_
  refine specR_pinAtI hok PIN_STRING_OF_LIST (by decide) xpS (by decide) ?_
  generalize C.pins.names[PIN_STRING_OF_LIST]'(by rw [hok.pinsRel.1]; decide) = sl
  refine specR_boolI _ (us == C.pins.emptyLevels && c == sl) (sev_andB
    (sev_eqB (v1 := Enc.idxW us) (v2 := Enc.idxW C.pins.emptyLevels) (by simp +decide [Env.get]) (by simp +decide [Env.get]) (idx_eqB _ _))
    (sev_eqB (v1 := Enc.idxW c) (v2 := Enc.idxW sl) (by simp +decide [Env.get]) (by simp) (idx_eqB _ _)))
    (fun he => ?_) (fun he => ?_)
  swap
  · rw [he]; exact postO_none
  rw [he]
  simp only [ite_true]
  refine specR_litCopyI hok hc.lit xpK (vv xpA) a _ 1 (Enc.strW str) (by decide) ?_ hv rfl (fun H1 o hp1 _ hbk => ?_)
  · simp only [sev_vv]
    simp only [Env.get, show ¬ xpA = xpS by decide, show ¬ xpA = xpE by decide, show ¬ xpA = xpU by decide,
      show ¬ xpA = xpC by decide, ite_false]
    rw [vwΓ_get xpA (by decide)]; exact hA2
  refine specR_mono (R := UD.PostO (ctxH C H1)) ?_ (fun _ h => h)
    (fun _ _ _ _ ⟨H', hp, hw, hs⟩ => ⟨H', hp1.trans hp, hw, hs⟩)
  refine callB_spec (C := ctxH C H1) xpR fOfListOn [] [] ofListOnBody [] (by decide) rfl (by decide) hc.on trivial
    (on_spec ra (ctxH C H1) (ctxOK_H hok H1) (ofListCodes_H hc.o H1) s) (fun g s1 => ?_)
  refine specR_boolI _ g (by simp) (fun hg => ?_) (fun hg => ?_)
  swap
  · rw [hg]; exact postO_none
  rw [hg]
  simp only [ite_true]
  refine ILP.callE_spec (C := ctxH C H1) xpR fStrList [sbB] [vv xpK] (sbBody C) [cellA C o] (by decide) rfl (by decide) hc.sb
    ⟨by simp +decide [Env.get], trivial⟩
    (sb_spec ra (ctxH C H1) (ctxOK_H hok H1) (strListCodes_H hc.l H1) s1 str o hbk) (fun r s2 => ?_)
  exact postO_some xpR r (by simp)

theorem expandCodes_H {C : Ctx} (hc : ExpandCodes C) (H : List (BitVec 64)) : ExpandCodes (ctxH C H) :=
  ⟨ofListCodes_H hc.o H, hc.on, strListCodes_H hc.l H, hc.sb, hc.lit⟩

/-- `strOfListExpand` at every heap image, as `lazyDeltaStep` takes it. -/
theorem xp_at (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : ExpandCodes C)
    (H : List (BitVec 64)) (s : AState) (a b : EIdx) :
    SpecR (σ := σ) (Pre (ctxH C H) s (xpParams.zip [Enc.idxW a, Enc.idxW b])) (xpBody C) s (strOfListExpand C.fe a b)
      (UD.PostO (ctxH C H)) :=
  xp_spec ra (ctxH C H) (ctxOK_H hok H) (expandCodes_H hc H) s a b

end

end ConPanqueque.T.Str
