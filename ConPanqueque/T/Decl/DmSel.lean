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

theorem opsOf_length (ps : INatOpPinSet) : (opsOf ps).length = 8 := rfl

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

/-- One operation's cell: `[pin, proofs, typePins, next]`. -/
def OpCell (HB : BitVec 64) (H : List (BitVec 64)) (w : BitVec 64) : OpPins → Prop
  | (p, prf, tp) => ∃ o w1 w2, w = HB + BitVec.ofNat 64 (8 * o) ∧ H[o]? = some (Enc.idxW p) ∧ H[o + 1]? = some w1 ∧
      EList HB H w1 prf ∧ H[o + 2]? = some w2 ∧ TPList HB H w2 tp

theorem opCell_mono {HB : BitVec 64} {H H' : List (BitVec 64)} (hp : H <+: H') (w : BitVec 64) :
    ∀ (op : OpPins), OpCell HB H w op → OpCell HB H' w op
  | (_, _, _), ⟨o, w1, w2, h1, h2, h3, h4, h5, h6⟩ =>
    ⟨o, w1, w2, h1, get_prefix h2 hp, get_prefix h3 hp, eList_mono hp _ _ h4, get_prefix h5 hp, tpList_mono hp _ _ h6⟩

def ntW := ofString "nt_w"
def ntI := ofString "nt_i"
def ntX := ofString "nt_x"
def fNth := ofString "divModOpAt"

def nthBody : ProgHOL 64 := prologue [ntX] <|
  .ite (.cmp .equal (vv ntI) (.const 0)) (.return (vv ntW)) <|
  .seq (.assign .local ntX (.load .one (.op .add [vv ntW, .const 24]))) <|
  callX ntX fNth [vv ntX, .op .sub [vv ntI, .const 1]] (.return (vv ntX))

section
variable {σ : Type}

def PostIx (C : Ctx) (a : Nat) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  w = BitVec.ofNat 64 a ∧ SR C s' st

def PostOp (C : Ctx) (a : OpPins) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  OpCell C.HB C.H w a ∧ SR C s' st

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
  · exact hret _ _ 0 (by decide) (by unfold dmIdx; rw [if_pos (eqb_w _ _ h)])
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

theorem nth_spec (C : Ctx) (hok : CtxOK C)
    (hc : C.code.lookup fNth = some ([ntW, ntI].map (fun p => (p, ShapeHOL.one)), nthBody, .one)) :
    ∀ (i : Nat) (L : List OpPins) (w : BitVec 64) (s : AState) (hi : i < L.length), i < 8 → OpsRep C.HB C.H w L →
      SpecR (σ := σ) (Pre C s ([ntW, ntI].zip [w, BitVec.ofNat 64 i])) nthBody s (pure L[i]) (PostOp C)
  | i, [], w, s, hi, _, _ => absurd hi (by simp)
  | 0, (p, prf, tp) :: L, w, s, _, _, hr => by
    obtain ⟨o, w1, w2, w', rfl, h0, h1, h2, h3, h4, h5, h6⟩ := hr
    refine specR_prologue (fun _ _ _ _ _ ⟨h1, h2⟩ => ⟨h1, sr_of_eq h2 rfl rfl rfl rfl⟩)
      (Knot.params_none C [ntX] [ntW, ntI] _ (by decide) (by decide)) ?_
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ctxEnv]) (fun _ => ?_) (fun h => absurd h (by decide))
    exact specR_returnI _ _ (by simp +decide [sev, Env.get, ctxEnv]) (fun t ht =>
      ⟨⟨o, w1, w2, rfl, h0, h1, h2, h3, h4⟩, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | i + 1, (p, prf, tp) :: L, w, s, hi, h8, hr => by
    obtain ⟨o, w1, w2, w', rfl, h0, h1, h2, h3, h4, h5, h6⟩ := hr
    refine specR_prologue (fun _ _ _ _ _ ⟨h1, h2⟩ => ⟨h1, sr_of_eq h2 rfl rfl rfl rfl⟩)
      (Knot.params_none C [ntX] [ntW, ntI] _ (by decide) (by decide)) ?_
    have hne : BitVec.ofNat 64 (i + 1) ≠ 0 := by
      intro e; have := congrArg BitVec.toNat e; simp at this; omega
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
      (fun h => absurd rfl h) (fun _ => ?_)
    refine UD.specR_heapLoadI' (C := C) ntX _ (o + 3) _ h5 (by decide)
      (by simp +decide [sev, Env.get, ctxEnv]; exact cellA_add_ofNat C o 3) ?_
    refine specR_callPure (C := C) ntX fNth [ntW, ntI] [vv ntX, .op .sub [vv ntI, .const 1]] nthBody
      [w', BitVec.ofNat 64 i] (L[i]'(by simp at hi; omega)) (by decide) rfl (by decide) hc
      ⟨by simp +decide [sev, Env.get], by simp +decide [sev, Env.get, ctxEnv]; exact Ex.ofNat_succ_sub_one i, trivial⟩
      (PostOp C) (fun a w _ H' => H' = C.H ∧ OpCell C.HB C.H w a)
      (fun a w s' st ⟨hc', hsr⟩ => ⟨C.H, List.prefix_refl _, ⟨rfl, hc'⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [ntW, ntI] _ rfl hlk)
        (nth_spec C hok hc i L w' s (by simp at hi; omega) (by omega) h6))
      (fun w H' _ ⟨eH, hw⟩ => ?_)
    subst eH
    exact specR_returnI _ w (by simp +decide [sev, Env.get]) (fun t ht => ⟨by simpa using hw, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Decl
