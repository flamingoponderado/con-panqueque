import ConPanqueque.T.Decl.DmStmts2
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# `divModCertStmts`: the context, then the dispatch
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.WC
open ConPanqueque.V.Enc

section
variable {σ : Type}

theorem cs_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ dsLocals → (ctxEnv C ++ [dsC].zip vals).get x = none :=
  Knot.params_none C dsLocals [dsC] vals (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
/-- **`divModCertStmts`**. -/
theorem cs_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : CsCodes C) (s : AState)
    (c : NIdx) :
    SpecR (σ := σ) (Pre C s [(dsC, Enc.idxW c)]) (csBody C) s (divModCertStmts c) (PostSt C) := by
  refine specR_prologue (postSt_locals C) (cs_none C [Enc.idxW c]) ?_
  unfold divModCertStmts certCtx
  simp only [pinNat, natVar, natOne, constE, emptyLevels, natBleName, pinNatBle, boolName, pinBool, boolTrueName,
    pinBoolTrue, boolFalseName, pinBoolFalse, pinNatZero, pinNatSucc, natModName, pinNatMod, natDivName, pinNatDiv,
    natAddName, pinNatAdd, natMulName, pinNatMul, natSubName, pinNatSub, natGcdName, pinNatGcd, natShiftLeftName,
    pinNatShiftLeft, natShiftRightName, pinNatShiftRight, natLandName, pinNatLand, natLorName, pinNatLor, natXorName,
    pinNatXor, bind_assoc]
  unfold ldPin ldEm
  -- `Nat`
  refine specR_pinAtI' hok PIN_NAT (by decide) dsA (by decide) ?_
  refine specR_pinXI hok pinEmptyLevels 0 C.pins.emptyLevels _ (fun s hp => pinEmptyLevels_run hok hp)
    (pin_emptyLevels_cell hok) dsM (by decide) ?_
  refine ILP.callE_spec dsNT fInternConst [lEn, lEus] [vv dsA, vv dsM] constBody [_, Enc.idxW C.pins.emptyLevels]
    (by decide) rfl (by decide) hc.ap.ic ⟨by sevt, by sevt, trivial⟩ (by exact const_body_spec ra C hok _ _ _)
    (fun natTy s1 => ?_)
  -- `x`, `y`
  refine specR_pinAtI' hok PIN_NAT (by decide) dsA (by decide) ?_
  refine specR_pinXI hok pinEmptyLevels 0 C.pins.emptyLevels _ (fun s hp => pinEmptyLevels_run hok hp)
    (pin_emptyLevels_cell hok) dsM (by decide) ?_
  refine ILP.callE_spec dsT fInternConst [lEn, lEus] [vv dsA, vv dsM] constBody [_, Enc.idxW C.pins.emptyLevels]
    (by decide) rfl (by decide) hc.ap.ic ⟨by sevt, by sevt, trivial⟩ (by exact const_body_spec ra C hok _ _ _)
    (fun t1 s2 => ?_)
  refine ILP.specR_internFVarI ra hok hc.fv dsX (vv dsT) (.const 0) _ 0 (by decide) (by decide) (by sevt) rfl
    (fun x s3 => ?_)
  refine specR_pinAtI' hok PIN_NAT (by decide) dsA (by decide) ?_
  refine specR_pinXI hok pinEmptyLevels 0 C.pins.emptyLevels _ (fun s hp => pinEmptyLevels_run hok hp)
    (pin_emptyLevels_cell hok) dsM (by decide) ?_
  refine ILP.callE_spec dsT fInternConst [lEn, lEus] [vv dsA, vv dsM] constBody [_, Enc.idxW C.pins.emptyLevels]
    (by decide) rfl (by decide) hc.ap.ic ⟨by sevt, by sevt, trivial⟩ (by exact const_body_spec ra C hok _ _ _)
    (fun t2 s4 => ?_)
  refine ILP.specR_internFVarI ra hok hc.fv dsY (vv dsT) (.const 1) _ 1 (by decide) (by decide) (by sevt) rfl
    (fun y s5 => ?_)
  -- `1`
  refine specR_pinAtI' hok PIN_NAT_SUCC (by decide) dsU (by decide) ?_
  refine specR_pinAtI' hok PIN_NAT_ZERO (by decide) dsA (by decide) ?_
  refine specR_pinXI hok pinEmptyLevels 0 C.pins.emptyLevels _ (fun s hp => pinEmptyLevels_run hok hp)
    (pin_emptyLevels_cell hok) dsM (by decide) ?_
  refine ILP.callE_spec dsT fInternConst [lEn, lEus] [vv dsA, vv dsM] constBody [_, Enc.idxW C.pins.emptyLevels]
    (by decide) rfl (by decide) hc.ap.ic ⟨by sevt, by sevt, trivial⟩ (by exact const_body_spec ra C hok _ _ _)
    (fun cz s6 => ?_)
  refine specR_ap1I ra hok hc.ap dsOne (vv dsU) (vv dsT) _ _ (by decide) (by sevt) (by sevt) (fun one s7 => ?_)
  refine specR_pinAtI' hok PIN_NAT_BLE (by decide) dsBle (by decide) ?_
  -- `Bool`, `true`, `false`, `0`
  refine specR_pinAtI' hok PIN_BOOL (by decide) dsA (by decide) ?_
  refine specR_pinXI hok pinEmptyLevels 0 C.pins.emptyLevels _ (fun s hp => pinEmptyLevels_run hok hp)
    (pin_emptyLevels_cell hok) dsM (by decide) ?_
  refine ILP.callE_spec dsBool fInternConst [lEn, lEus] [vv dsA, vv dsM] constBody [_, Enc.idxW C.pins.emptyLevels]
    (by decide) rfl (by decide) hc.ap.ic ⟨by sevt, by sevt, trivial⟩ (by exact const_body_spec ra C hok _ _ _)
    (fun boolTy s8 => ?_)
  refine specR_pinAtI' hok PIN_BOOL_TRUE (by decide) dsA (by decide) ?_
  refine specR_pinXI hok pinEmptyLevels 0 C.pins.emptyLevels _ (fun s hp => pinEmptyLevels_run hok hp)
    (pin_emptyLevels_cell hok) dsM (by decide) ?_
  refine ILP.callE_spec dsBT fInternConst [lEn, lEus] [vv dsA, vv dsM] constBody [_, Enc.idxW C.pins.emptyLevels]
    (by decide) rfl (by decide) hc.ap.ic ⟨by sevt, by sevt, trivial⟩ (by exact const_body_spec ra C hok _ _ _)
    (fun bT s9 => ?_)
  refine specR_pinAtI' hok PIN_BOOL_FALSE (by decide) dsA (by decide) ?_
  refine specR_pinXI hok pinEmptyLevels 0 C.pins.emptyLevels _ (fun s hp => pinEmptyLevels_run hok hp)
    (pin_emptyLevels_cell hok) dsM (by decide) ?_
  refine ILP.callE_spec dsBF fInternConst [lEn, lEus] [vv dsA, vv dsM] constBody [_, Enc.idxW C.pins.emptyLevels]
    (by decide) rfl (by decide) hc.ap.ic ⟨by sevt, by sevt, trivial⟩ (by exact const_body_spec ra C hok _ _ _)
    (fun bF s10 => ?_)
  refine specR_pinAtI' hok PIN_NAT_ZERO (by decide) dsA (by decide) ?_
  refine specR_pinXI hok pinEmptyLevels 0 C.pins.emptyLevels _ (fun s hp => pinEmptyLevels_run hok hp)
    (pin_emptyLevels_cell hok) dsM (by decide) ?_
  refine ILP.callE_spec dsZ fInternConst [lEn, lEus] [vv dsA, vv dsM] constBody [_, Enc.idxW C.pins.emptyLevels]
    (by decide) rfl (by decide) hc.ap.ic ⟨by sevt, by sevt, trivial⟩ (by exact const_body_spec ra C hok _ _ _)
    (fun z s11 => ?_)
  -- `2`
  refine specR_pinAtI' hok PIN_NAT_SUCC (by decide) dsU (by decide) ?_
  refine specR_ap1I ra hok hc.ap dsTwo (vv dsU) (vv dsOne) _ _ (by decide) (by sevt) (by sevt) (fun two s12 => ?_)
  -- the operation names
  refine specR_pinAtI' hok PIN_NAT_MOD (by decide) dsMod (by decide) ?_
  refine specR_pinAtI' hok PIN_NAT_DIV (by decide) dsDiv (by decide) ?_
  refine specR_pinAtI' hok PIN_NAT_ADD (by decide) dsAdd (by decide) ?_
  refine specR_pinAtI' hok PIN_NAT_MUL (by decide) dsMul (by decide) ?_
  refine specR_pinAtI' hok PIN_NAT_SUB (by decide) dsSub (by decide) ?_
  refine specR_pinAtI' hok PIN_NAT_GCD (by decide) dsGcd (by decide) ?_
  refine specR_pinAtI' hok PIN_NAT_SHIFT_LEFT (by decide) dsSl (by decide) ?_
  refine specR_pinAtI' hok PIN_NAT_SHIFT_RIGHT (by decide) dsSr (by decide) ?_
  refine specR_pinAtI' hok PIN_NAT_LAND (by decide) dsLand (by decide) ?_
  refine specR_pinAtI' hok PIN_NAT_LOR (by decide) dsLor (by decide) ?_
  refine specR_pinAtI' hok PIN_NAT_XOR (by decide) dsXor (by decide) ?_
  simp only [pure_bind]
  unfold dispP divModCertStmtsAt
  refine specR_ifI _ (boolW (c == C.pins.names[PIN_NAT_GCD]!))
    (by simp +decide [sev, Env.get_cons, Env.get, ctxEnv]; exact eqIdx_w' _ _) (fun h => ?_) (fun h => ?_)
  · rw [ite_eq_left (eqb_w _ _ h)]
    exact br_gcd ra C hok hc s12 _ _ c ⟨by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt,
      by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt⟩
  rw [ite_eq_right (by simp [eqb_w' _ _ h])]
  refine specR_ifI _ (boolW (c == C.pins.names[PIN_NAT_SHIFT_LEFT]!))
    (by simp +decide [sev, Env.get_cons, Env.get, ctxEnv]; exact eqIdx_w' _ _) (fun h => ?_) (fun h => ?_)
  · rw [ite_eq_left (eqb_w _ _ h)]
    exact br_sl ra C hok hc s12 _ _ c ⟨by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt,
      by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt⟩
  rw [ite_eq_right (by simp [eqb_w' _ _ h])]
  refine specR_ifI _ (boolW (c == C.pins.names[PIN_NAT_SHIFT_RIGHT]!))
    (by simp +decide [sev, Env.get_cons, Env.get, ctxEnv]; exact eqIdx_w' _ _) (fun h => ?_) (fun h => ?_)
  · rw [ite_eq_left (eqb_w _ _ h)]
    exact br_sr ra C hok hc s12 _ _ c ⟨by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt,
      by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt⟩
  rw [ite_eq_right (by simp [eqb_w' _ _ h])]
  refine specR_ifI _ (boolW (c == C.pins.names[PIN_NAT_LAND]!))
    (by simp +decide [sev, Env.get_cons, Env.get, ctxEnv]; exact eqIdx_w' _ _) (fun h => ?_) (fun h => ?_)
  · rw [ite_eq_left (eqb_w _ _ h)]
    exact br_land ra C hok hc s12 _ _ c ⟨by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt,
      by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt⟩
  rw [ite_eq_right (by simp [eqb_w' _ _ h])]
  refine specR_ifI _ (boolW (c == C.pins.names[PIN_NAT_LOR]!))
    (by simp +decide [sev, Env.get_cons, Env.get, ctxEnv]; exact eqIdx_w' _ _) (fun h => ?_) (fun h => ?_)
  · rw [ite_eq_left (eqb_w _ _ h)]
    exact br_lor ra C hok hc s12 _ _ c ⟨by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt,
      by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt⟩
  rw [ite_eq_right (by simp [eqb_w' _ _ h])]
  refine specR_ifI _ (boolW (c == C.pins.names[PIN_NAT_XOR]!))
    (by simp +decide [sev, Env.get_cons, Env.get, ctxEnv]; exact eqIdx_w' _ _) (fun h => ?_) (fun h => ?_)
  · rw [ite_eq_left (eqb_w _ _ h)]
    exact br_xor ra C hok hc s12 _ _ c ⟨by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt,
      by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt⟩
  rw [ite_eq_right (by simp [eqb_w' _ _ h])]
  exact br_dm ra C hok hc s12 _ _ c ⟨by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt,
    by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt⟩

end

end ConPanqueque.T.Decl
