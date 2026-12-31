import ConPanqueque.T.Decl.OpAt
import ConPanqueque.T.Decl.DmStmts3
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# A pin set's operation

`divModDeclPin`, `divModCertProofs` and `divModTypePins` choose the operation by the same chain of name
comparisons (`div`, `gcd`, `land`, `lor`, `xor`, `shiftLeft`, `shiftRight`, else `mod`): the port computes
that index once (`dmIdxBody`) and walks the set's operation list to it (`nthBody`).
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.WC
open ConPanqueque.V.Enc

/-- The operation's index in `opsOf`, by the selectors' comparison chain. -/
def dmIdx (C : Ctx) (c : NIdx) : Nat :=
  if c == C.pins.names[PIN_NAT_DIV]! then 0
  else if c == C.pins.names[PIN_NAT_GCD]! then 2
  else if c == C.pins.names[PIN_NAT_LAND]! then 3
  else if c == C.pins.names[PIN_NAT_LOR]! then 4
  else if c == C.pins.names[PIN_NAT_XOR]! then 5
  else if c == C.pins.names[PIN_NAT_SHIFT_LEFT]! then 6
  else if c == C.pins.names[PIN_NAT_SHIFT_RIGHT]! then 7
  else 1

theorem dmIdx_lt (C : Ctx) (c : NIdx) : dmIdx C c < 8 := by
  unfold dmIdx; repeat' split
  all_goals decide

theorem opsOf_length (ps : INatOpPinSet) : (opsOf ps).length = 11 := rfl

theorem ite_apS {α : Type} (c : Prop) [Decidable c] (f g : AM α) (s : AState) :
    (if c then f else g) s = if c then f s else g s := by split <;> rfl

theorem pin_bindS {α : Type} {C : Ctx} (hok : CtxOK C) {s : AState} (hp : s.pins = C.pins) (i : Nat)
    (hi : i < pinCount) (f : NIdx → AM α) : StateT.bind (pinAt i) f s = f C.pins.names[i]! s := by
  show (do let r ← pinAt i s; match r with | (a, s') => f a s') = _
  rw [pinAt_run hok hp i hi]; rfl

/-- The three selectors read the operation at `dmIdx`. -/
theorem sel_run {C : Ctx} (hok : CtxOK C) {s : AState} (hp : s.pins = C.pins) (ps : INatOpPinSet) (c : NIdx) :
    divModDeclPin ps c s = .ok (((opsOf ps)[dmIdx C c]!).1, s) ∧
    divModCertProofs ps c s = .ok (((opsOf ps)[dmIdx C c]!).2.1, s) ∧
    divModTypePins ps c s = .ok (((opsOf ps)[dmIdx C c]!).2.2, s) := by
  have h := fun i (hi : i < pinCount) (α : Type) (f : NIdx → AM α) => pin_bindS hok hp i hi f
  unfold divModDeclPin divModCertProofs divModTypePins dmIdx
  simp only [natDivName, natGcdName, natLandName, natLorName, natXorName, natShiftLeftName, natShiftRightName,
    pinNatDiv, pinNatGcd, pinNatLand, pinNatLor, pinNatXor, pinNatShiftLeft, pinNatShiftRight, bind]
  simp only [h _ (show PIN_NAT_DIV < pinCount by decide), h _ (show PIN_NAT_GCD < pinCount by decide),
    h _ (show PIN_NAT_LAND < pinCount by decide), h _ (show PIN_NAT_LOR < pinCount by decide),
    h _ (show PIN_NAT_XOR < pinCount by decide), h _ (show PIN_NAT_SHIFT_LEFT < pinCount by decide),
    h _ (show PIN_NAT_SHIFT_RIGHT < pinCount by decide), ite_apS]
  refine ⟨?_, ?_, ?_⟩ <;> (repeat' split) <;> rfl

def diC := ofString "di_c"
def diA := ofString "di_a"
def fDmIdx := ofString "divModOpIndex"

def dmIdxBody (C : Ctx) : ProgHOL 64 := prologue [diA] <|
  ldPin C diA PIN_NAT_DIV <| .ite (.cmp .equal (vv diC) (vv diA)) (.return (.const 0)) <|
  ldPin C diA PIN_NAT_GCD <| .ite (.cmp .equal (vv diC) (vv diA)) (.return (.const 2)) <|
  ldPin C diA PIN_NAT_LAND <| .ite (.cmp .equal (vv diC) (vv diA)) (.return (.const 3)) <|
  ldPin C diA PIN_NAT_LOR <| .ite (.cmp .equal (vv diC) (vv diA)) (.return (.const 4)) <|
  ldPin C diA PIN_NAT_XOR <| .ite (.cmp .equal (vv diC) (vv diA)) (.return (.const 5)) <|
  ldPin C diA PIN_NAT_SHIFT_LEFT <| .ite (.cmp .equal (vv diC) (vv diA)) (.return (.const 6)) <|
  ldPin C diA PIN_NAT_SHIFT_RIGHT <| .ite (.cmp .equal (vv diC) (vv diA)) (.return (.const 7)) <|
  .return (.const 1)

section
variable {σ : Type}

def PostIx (C : Ctx) (a : Nat) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  w = BitVec.ofNat 64 a ∧ SR C s' st

theorem dmIdx_spec (C : Ctx) (hok : CtxOK C) (s : AState) (c : NIdx) :
    SpecR (σ := σ) (Pre C s [(diC, Enc.idxW c)]) (dmIdxBody C) s (pure (dmIdx C c)) (PostIx C) := by
  refine specR_prologue (fun _ _ _ _ _ ⟨h1, h2⟩ => ⟨h1, sr_of_eq h2 rfl rfl rfl rfl⟩)
    (Knot.params_none C [diA] [diC] [Enc.idxW c] (by decide) (by decide)) ?_
  have hret : ∀ (Γ : Env) (M : Mem) (n : Nat), n < 8 → n = dmIdx C c →
      SpecR (σ := σ) (Inv C s Γ M (ctxLocals ++ [diA])) (.return (.const (BitVec.ofNat 64 n))) s (pure (dmIdx C c))
        (PostIx C) := fun Γ M n _ e => specR_returnI _ _ rfl (fun t ht => ⟨by rw [e], sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  refine specR_atEntry fun t0 ht0 => ?_
  have hpins := ht0.sr.pins
  unfold ldPin
  refine specR_envLoadI diA _ (C.PO + PIN_NAT_DIV) _ (by decide) rfl (pin_cell hok _ (by decide)) ?_
  refine specR_ifI _ (boolW (c == C.pins.names[PIN_NAT_DIV]!))
    (by simp +decide [sev, Env.get, ctxEnv]; exact eqIdx_w' _ _) (fun h => ?_) (fun h => ?_)
  · exact hret _ _ 0 (by decide) (by unfold dmIdx; rw [ite_eq_left (eqb_w _ _ h)])
  have e0 := eqb_w' _ _ h
  refine specR_envLoadI diA _ (C.PO + PIN_NAT_GCD) _ (by decide) rfl (pin_cell hok _ (by decide)) ?_
  refine specR_ifI _ (boolW (c == C.pins.names[PIN_NAT_GCD]!))
    (by simp +decide [sev, Env.get, ctxEnv]; exact eqIdx_w' _ _) (fun h => ?_) (fun h => ?_)
  · exact hret _ _ 2 (by decide) (by unfold dmIdx; simp [e0, eqb_w _ _ h])
  have e1 := eqb_w' _ _ h
  refine specR_envLoadI diA _ (C.PO + PIN_NAT_LAND) _ (by decide) rfl (pin_cell hok _ (by decide)) ?_
  refine specR_ifI _ (boolW (c == C.pins.names[PIN_NAT_LAND]!))
    (by simp +decide [sev, Env.get, ctxEnv]; exact eqIdx_w' _ _) (fun h => ?_) (fun h => ?_)
  · exact hret _ _ 3 (by decide) (by unfold dmIdx; simp [e0, e1, eqb_w _ _ h])
  have e2 := eqb_w' _ _ h
  refine specR_envLoadI diA _ (C.PO + PIN_NAT_LOR) _ (by decide) rfl (pin_cell hok _ (by decide)) ?_
  refine specR_ifI _ (boolW (c == C.pins.names[PIN_NAT_LOR]!))
    (by simp +decide [sev, Env.get, ctxEnv]; exact eqIdx_w' _ _) (fun h => ?_) (fun h => ?_)
  · exact hret _ _ 4 (by decide) (by unfold dmIdx; simp [e0, e1, e2, eqb_w _ _ h])
  have e3 := eqb_w' _ _ h
  refine specR_envLoadI diA _ (C.PO + PIN_NAT_XOR) _ (by decide) rfl (pin_cell hok _ (by decide)) ?_
  refine specR_ifI _ (boolW (c == C.pins.names[PIN_NAT_XOR]!))
    (by simp +decide [sev, Env.get, ctxEnv]; exact eqIdx_w' _ _) (fun h => ?_) (fun h => ?_)
  · exact hret _ _ 5 (by decide) (by unfold dmIdx; simp [e0, e1, e2, e3, eqb_w _ _ h])
  have e4 := eqb_w' _ _ h
  refine specR_envLoadI diA _ (C.PO + PIN_NAT_SHIFT_LEFT) _ (by decide) rfl (pin_cell hok _ (by decide)) ?_
  refine specR_ifI _ (boolW (c == C.pins.names[PIN_NAT_SHIFT_LEFT]!))
    (by simp +decide [sev, Env.get, ctxEnv]; exact eqIdx_w' _ _) (fun h => ?_) (fun h => ?_)
  · exact hret _ _ 6 (by decide) (by unfold dmIdx; simp [e0, e1, e2, e3, e4, eqb_w _ _ h])
  have e5 := eqb_w' _ _ h
  refine specR_envLoadI diA _ (C.PO + PIN_NAT_SHIFT_RIGHT) _ (by decide) rfl (pin_cell hok _ (by decide)) ?_
  refine specR_ifI _ (boolW (c == C.pins.names[PIN_NAT_SHIFT_RIGHT]!))
    (by simp +decide [sev, Env.get, ctxEnv]; exact eqIdx_w' _ _) (fun h => ?_) (fun h => ?_)
  · exact hret _ _ 7 (by decide) (by unfold dmIdx; simp [e0, e1, e2, e3, e4, e5, eqb_w _ _ h])
  have e6 := eqb_w' _ _ h
  exact hret _ _ 1 (by decide) (by unfold dmIdx; simp [e0, e1, e2, e3, e4, e5, e6])

end

end ConPanqueque.T.Decl
