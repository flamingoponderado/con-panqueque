import ConPanqueque.T.Knot
import ConPanqueque.T.Heap
import ConPanqueque.T.CtxTr
import ConPanqueque.T.LvlMk
import ConPanqueque.T.Core.Unfold
import ConRon.Arena.DeclCheck
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# Lists of handles in the value heap

The linked lists the declaration checks pass around (handles, type pins, equations, certificate statements),
and the posts of the functions that build them.
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Knot
open ConPanqueque.V.Enc

/-- `x := f(es); k`. -/
def callX (x f : MlS) (es : List (ExpHOL 64)) (k : ProgHOL 64) : ProgHOL 64 :=
  .seq (.call (some (some (.local, x), none)) f es) k

theorem get_prefix {H H' : List (BitVec 64)} {i : Nat} {v : BitVec 64} (h : H[i]? = some v) (hp : H <+: H') :
    H'[i]? = some v := by
  obtain ⟨r, rfl⟩ := hp
  rw [List.getElem?_append_left (by
    rcases Nat.lt_or_ge i H.length with hl | hl
    · exact hl
    · rw [List.getElem?_eq_none hl] at h; simp at h)]
  exact h

/-- A handle list at word `w`: `[x, next]` cells, `0` at the end. -/
def EList (HB : BitVec 64) (H : List (BitVec 64)) : BitVec 64 → List EIdx → Prop
  | w, [] => w = 0
  | w, x :: L => ∃ o w', w = HB + BitVec.ofNat 64 (8 * o) ∧ H[o]? = some (Enc.idxW x) ∧ H[o + 1]? = some w' ∧
      EList HB H w' L

/-- A type-pin list at word `w`: `[name, type, next]` cells, `0` at the end. -/
def TPList (HB : BitVec 64) (H : List (BitVec 64)) : BitVec 64 → List (NIdx × EIdx) → Prop
  | w, [] => w = 0
  | w, (n, t) :: L => ∃ o w', w = HB + BitVec.ofNat 64 (8 * o) ∧ H[o]? = some (Enc.idxW n) ∧
      H[o + 1]? = some (Enc.idxW t) ∧ H[o + 2]? = some w' ∧ TPList HB H w' L

/-- A list of pairs at word `w`: `[a, b, next]` cells, `0` at the end. -/
def PairList (HB : BitVec 64) (H : List (BitVec 64)) : BitVec 64 → List (EIdx × EIdx) → Prop
  | w, [] => w = 0
  | w, (a, b) :: L => ∃ o w', w = HB + BitVec.ofNat 64 (8 * o) ∧ H[o]? = some (Enc.idxW a) ∧
      H[o + 1]? = some (Enc.idxW b) ∧ H[o + 2]? = some w' ∧ PairList HB H w' L

theorem pairList_mono {HB : BitVec 64} {H H' : List (BitVec 64)} (hp : H <+: H') :
    ∀ (L : List (EIdx × EIdx)) (w : BitVec 64), PairList HB H w L → PairList HB H' w L
  | [], _, h => h
  | (_, _) :: L, _, ⟨o, w', h1, h2, h3, h4, h5⟩ =>
    ⟨o, w', h1, get_prefix h2 hp, get_prefix h3 hp, get_prefix h4 hp, pairList_mono hp L w' h5⟩

theorem eList_mono {HB : BitVec 64} {H H' : List (BitVec 64)} (hp : H <+: H') :
    ∀ (L : List EIdx) (w : BitVec 64), EList HB H w L → EList HB H' w L
  | [], _, h => h
  | _ :: L, _, ⟨o, w', h1, h2, h3, h4⟩ => ⟨o, w', h1, get_prefix h2 hp, get_prefix h3 hp, eList_mono hp L w' h4⟩

theorem tpList_mono {HB : BitVec 64} {H H' : List (BitVec 64)} (hp : H <+: H') :
    ∀ (L : List (NIdx × EIdx)) (w : BitVec 64), TPList HB H w L → TPList HB H' w L
  | [], _, h => h
  | (_, _) :: L, _, ⟨o, w', h1, h2, h3, h4, h5⟩ =>
    ⟨o, w', h1, get_prefix h2 hp, get_prefix h3 hp, get_prefix h4 hp, tpList_mono hp L w' h5⟩

/-- The certificate statements at word `w`: `[hypotheses, equation, next]` cells, `0` at the end. -/
def StList (HB : BitVec 64) (H : List (BitVec 64)) : BitVec 64 → List (List EIdx × EIdx) → Prop
  | w, [] => w = 0
  | w, (hs, e) :: L => ∃ o wh w', w = HB + BitVec.ofNat 64 (8 * o) ∧ H[o]? = some wh ∧ EList HB H wh hs ∧
      H[o + 1]? = some (Enc.idxW e) ∧ H[o + 2]? = some w' ∧ StList HB H w' L

theorem stList_mono {HB : BitVec 64} {H H' : List (BitVec 64)} (hp : H <+: H') :
    ∀ (L : List (List EIdx × EIdx)) (w : BitVec 64), StList HB H w L → StList HB H' w L
  | [], _, h => h
  | (_, _) :: L, _, ⟨o, wh, w', h1, h2, h3, h4, h5, h6⟩ =>
    ⟨o, wh, w', h1, get_prefix h2 hp, eList_mono hp _ _ h3, get_prefix h4 hp, get_prefix h5 hp, stList_mono hp L w' h6⟩

/-! ## Heap shapes -/

/-- One operation's pins: the value pin, the certificate proofs, the type pins. -/
abbrev OpPins := EIdx × List EIdx × List (NIdx × EIdx)

/-- The operations of a pin set at word `w`: `[pin, proofs, typePins, next]` cells, `0` at the end. -/
def OpsRep (HB : BitVec 64) (H : List (BitVec 64)) : BitVec 64 → List OpPins → Prop
  | w, [] => w = 0
  | w, (p, prf, tp) :: L => ∃ o w1 w2 w', w = HB + BitVec.ofNat 64 (8 * o) ∧ H[o]? = some (Enc.idxW p) ∧
      H[o + 1]? = some w1 ∧ EList HB H w1 prf ∧ H[o + 2]? = some w2 ∧ TPList HB H w2 tp ∧ H[o + 3]? = some w' ∧
      OpsRep HB H w' L

/-- A pin set's operations in con-ron's field order (`natDivModNames`'), then the certificates of
the string literals, of `String.ofList` and of `Char.ofNat` (which has no pin of its own: the cell repeats
`String.ofList`'s). -/
def opsOf (ps : INatOpPinSet) : List OpPins :=
  [(ps.divPin, ps.divProofs, ps.divTypePins), (ps.modPin, ps.modProofs, ps.modTypePins),
   (ps.gcdPin, ps.gcdProofs, ps.gcdTypePins), (ps.landPin, ps.landProofs, ps.landTypePins),
   (ps.lorPin, ps.lorProofs, ps.lorTypePins), (ps.xorPin, ps.xorProofs, ps.xorTypePins),
   (ps.shiftLeftPin, ps.shiftLeftProofs, ps.shiftLeftTypePins),
   (ps.shiftRightPin, ps.shiftRightProofs, ps.shiftRightTypePins),
   (ps.stringPin, ps.stringProofs, ps.stringTypePins), (ps.ofListPin, ps.ofListProofs, ps.ofListTypePins),
   (ps.ofListPin, ps.charOfNatProofs, ps.charOfNatTypePins)]

/-- The pin sets at word `w`: `[operations, next]` cells, `0` at the end. -/
def SetsRep (HB : BitVec 64) (H : List (BitVec 64)) : BitVec 64 → List INatOpPinSet → Prop
  | w, [] => w = 0
  | w, ps :: L => ∃ o w1 w', w = HB + BitVec.ofNat 64 (8 * o) ∧ H[o]? = some w1 ∧ OpsRep HB H w1 (opsOf ps) ∧
      H[o + 1]? = some w' ∧ SetsRep HB H w' L

theorem opsRep_mono {HB : BitVec 64} {H H' : List (BitVec 64)} (hp : H <+: H') :
    ∀ (L : List OpPins) (w : BitVec 64), OpsRep HB H w L → OpsRep HB H' w L
  | [], _, h => h
  | (_, _, _) :: L, _, ⟨o, w1, w2, w', h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
    ⟨o, w1, w2, w', h1, get_prefix h2 hp, get_prefix h3 hp, eList_mono hp _ _ h4, get_prefix h5 hp,
      tpList_mono hp _ _ h6, get_prefix h7 hp, opsRep_mono hp L w' h8⟩

theorem setsRep_mono {HB : BitVec 64} {H H' : List (BitVec 64)} (hp : H <+: H') :
    ∀ (L : List INatOpPinSet) (w : BitVec 64), SetsRep HB H w L → SetsRep HB H' w L
  | [], _, h => h
  | _ :: L, _, ⟨o, w1, w', h1, h2, h3, h4, h5⟩ =>
    ⟨o, w1, w', h1, get_prefix h2 hp, opsRep_mono hp _ _ h3, get_prefix h4 hp, setsRep_mono hp L w' h5⟩

/-- One operation's cell: `[pin, proofs, typePins, next]`. -/
def OpCell (HB : BitVec 64) (H : List (BitVec 64)) (w : BitVec 64) : OpPins → Prop
  | (p, prf, tp) => ∃ o w1 w2, w = HB + BitVec.ofNat 64 (8 * o) ∧ H[o]? = some (Enc.idxW p) ∧ H[o + 1]? = some w1 ∧
      EList HB H w1 prf ∧ H[o + 2]? = some w2 ∧ TPList HB H w2 tp

theorem opCell_mono {HB : BitVec 64} {H H' : List (BitVec 64)} (hp : H <+: H') (w : BitVec 64) :
    ∀ (op : OpPins), OpCell HB H w op → OpCell HB H' w op
  | (_, _, _), ⟨o, w1, w2, h1, h2, h3, h4, h5, h6⟩ =>
    ⟨o, w1, w2, h1, get_prefix h2 hp, get_prefix h3 hp, eList_mono hp _ _ h4, get_prefix h5 hp, tpList_mono hp _ _ h6⟩

/-! ## Names of functions the checks share -/

def fGg := ofString "groundGuards"
def fTpgs := ofString "typePinsGuard"
def fCra := ofString "constsResolveAll"
def fCtp := ofString "checkTypePins"
def fSa := ofString "substConstAll"
def fCrff := ofString "constsResolveFFast"
def fNth := ofString "divModOpAt"

section
variable {σ : Type}

def PostEL (C : Ctx) (L : List EIdx) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H', C.H <+: H' ∧ EList C.HB H' w L ∧ SR (ctxH C H') s' st

theorem postEL_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostEL C a w s' st → PostEL C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', hp, hl, hsr⟩ => ⟨H', hp, hl, sr_of_eq hsr rfl rfl rfl rfl⟩

def PostPL (C : Ctx) (L : List (EIdx × EIdx)) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H', C.H <+: H' ∧ PairList C.HB H' w L ∧ SR (ctxH C H') s' st

theorem postPL_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostPL C a w s' st → PostPL C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', hp, hl, hsr⟩ => ⟨H', hp, hl, sr_of_eq hsr rfl rfl rfl rfl⟩

/-- The answer of a check with no value: the heap may have grown. -/
def PostU (C : Ctx) (_ : Unit) (_ : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H', C.H <+: H' ∧ SR (ctxH C H') s' st

theorem postU_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostU C a w s' st → PostU C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', hp, h⟩ => ⟨H', hp, sr_of_eq h rfl rfl rfl rfl⟩

/-- A `false` answer. -/
theorem specR_retF {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} (H : List (BitVec 64)) (hp : C.H <+: H) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) (.return (.const 0)) s (pure false) (PostB C) :=
  specR_returnI _ 0 rfl (fun _ ht => ⟨H, hp, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

/-- A `true` answer. -/
theorem specR_retT {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} (H : List (BitVec 64)) (hp : C.H <+: H) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) (.return (.const 1)) s (pure true) (PostB C) :=
  specR_returnI _ 1 rfl (fun _ ht => ⟨H, hp, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Decl
