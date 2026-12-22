import ConPanqueque.T.Decl.Fold
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-! # The driver's start

`checkDeclsPure` opens with `mkIFEnvLits IEnv.empty`: an index with no constants, no
tables, and the fourteen pinned literal names.  This file names that index, proves the fold's
three environment invariants hold of it, and composes the start with `fold_spec`. -/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.WC
open ConPanqueque.V.Enc

/-- The index `mkIFEnvLits IEnv.empty` builds off pin table `p`. -/
def feStart (p : Pins) : IFEnv :=
  IFEnv.ofParts IEnv.empty ∅ { lits := strPins.map (fun i => p.names[i]!) } ∅

theorem mkIFEnvLits_run {C : Ctx} (hok : CtxOK C) {s : AState} (hp : s.pins = C.pins) :
    mkIFEnvLits IEnv.empty s = .ok (feStart C.pins, s) := by
  have h := fun i (hi : i < pinCount) => pinAt_run hok hp i hi
  simp only [mkIFEnvLits, strLitNames, natLitNames, pinNat, pinNatZero, pinNatSucc, pinByteArray, pinByteArrayMk,
    pinArray, pinArrayMk, pinUInt8, pinUInt8OfNat, pinList, pinListNil, pinListCons, pinString, pinStringOfByteArray,
    bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure,
    h PIN_NAT (by decide), h PIN_NAT_ZERO (by decide), h PIN_NAT_SUCC (by decide), h PIN_BYTE_ARRAY (by decide),
    h PIN_BYTE_ARRAY_MK (by decide), h PIN_ARRAY (by decide), h PIN_ARRAY_MK (by decide), h PIN_UINT8 (by decide),
    h PIN_UINT8_OF_NAT (by decide), h PIN_LIST (by decide), h PIN_LIST_NIL (by decide), h PIN_LIST_CONS (by decide),
    h PIN_STRING (by decide), h PIN_STRING_OF_BYTE_ARRAY (by decide)]
  rfl

theorem tblGate_start (p : Pins) : TblGate (feStart p) := by
  intro n t ht
  simp [feStart, IFEnv.ofParts, IFEnv.rawTable?, IFBase.findTable?] at ht

theorem flagsOK_start (p : Pins) : FlagsOK (feStart p) := FlagsOK.ofParts _ _ _ _

theorem litsPinned_start (p : Pins) : LitsPinned (feStart p) p := by
  simp [LitsPinned, feStart, IFEnv.ofParts]

/-- The bridge's driver index is the start index. -/
theorem driverFE_feStart (p : Pins) : driverFE p = feStart p := by
  simp only [driverFE, feStart, strPins, List.map_cons, List.map_nil, getElem!_def, Array.getD_eq_getD_getElem?]
  rfl

variable {σ : Type}

/-- **The driver over a record block**: started in a context whose index is the start index and whose store
floor is the entry store, the fold body refines the bracketed twin `checkDeclsPureB` on the block's records. -/
theorem checkDeclsPure_spec (mode : ConLeche.CheckMode) (pins : List INatOpPinSet)
    (ra : ConPanqueque.Hash.RuntimeAssumptions) (rs : List (Nat × IDeclaration)) (ob : Nat)
    (hlenR : rs.length < 2 ^ 62) (C : Ctx) (s : AState) (hok : CtxOK C) (hc : FoldCodes mode C)
    (hfr : ConPanqueque.Front.FrontOK C) (hsl : ScrLay C) (hA : denoteN C.St.ns default = some .anonymous) (hs : C.side = false) (hpl : C.saved = none) (hfe : C.fe = feStart C.pins)
    (hp : s.pins = C.pins) (hSt : C.St = s.store) (hb : BlkAt C.H ob (rs.map (fun r => cellA C r.1)))
    (hrec : ∀ j (hj : j < rs.length), RecOK C rs[j].1 rs[j].2) (hmode : mode = .verified)
    (hst : StateOK s) (hpo : PinsOK s) (hpp : PersPins s) (pinsP : List ConLeche.NatOpPinSet)
    (hpins : PinsDenote s.store pins pinsP)
    (hdd : ∀ j (hj : j < rs.length), (∃ d, Frontend.denoteDecl s.store rs[j].2 = some d) ∧
      ConPanqueque.Bridge.IsChecked s.store.ns rs[j].2) (wS : BitVec 64) (hS : wS = 0 ∨ SetsRep C.HB C.H wS pins) :
    SpecR (σ := σ) (Pre C s (foParams.zip [cellA C ob, BitVec.ofNat 64 0, BitVec.ofNat 64 rs.length, wS]))
      (foldBody C) s (ConPanqueque.Bridge.checkDeclsPureB mode pins (rs.map Prod.snd)) PostFold := by
  have e : ConPanqueque.Bridge.checkDeclsPureB mode pins (rs.map Prod.snd) s =
      ConPanqueque.Bridge.checkDeclsBGo mode pins C.fe ((rs.drop 0).map Prod.snd) s := by
    simp only [ConPanqueque.Bridge.checkDeclsPureB, bind, StateT.bind, mkIFEnvLits_run hok hp, Except.bind, hfe,
      List.drop_zero]
  refine specR_congr e ?_
  have hseq : ConPanqueque.Bridge.SeqOK ConLeche.Env.empty C.fe s := by
    have h := ConPanqueque.Bridge.seqOK_start hst hpo hpp
    rwa [hp, driverFE_feStart, ← hfe] at h
  exact fold_spec mode pins ra rs ob hlenR hmode wS rs.length 0 C s hok hc hfr hsl (Or.inr hSt) hS hA hs hpl
    (hfe ▸ tblGate_start _) (hfe ▸ flagsOK_start _) (by rw [hfe]; exact litsPinned_start _) hb
    (fun j hj _ => hrec j hj) (by simp) (by simp) ⟨_, pinsP, hseq, hpins, fun j hj _ => hdd j hj⟩

end ConPanqueque.T.Decl
