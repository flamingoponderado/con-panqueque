import ConPanqueque.T.Core.FormerSort
import ConPanqueque.T.Str.ByteFound
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# `constsResolve`: the pinned names a literal needs

A literal's constants resolve when its pinned names are all in the environment: `Nat` and its constructors; for a
byte array literal also the byte array's nine (`Str.bytePins`); for a string literal also `String` and
`String.ofByteArray` (`strPins`, con-ron's literal names in their order). The port looks them up one by one,
answering `false` at the first missing one.
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.WC
open ConPanqueque.V.Enc

def crX := ofString "cr_x"
def crY := ofString "cr_y"

/-- Look up the pinned names `is` in turn: `0` at the first missing one, else `1`. -/
def crPins (C : Ctx) : List Nat → ProgHOL 64
  | [] => .return (.const 1)
  | i :: r => .seq (.assign .local crX (.load .one (.const (ecell C (C.PO + i)))))
      (envFindP C crY (vv crX) (.ite (.cmp .equal (vv crY) (.const 0)) (.return (.const 0)) (crPins C r)))

def crH := ofString "cr_h"
def natPins : List Nat := [PIN_NAT, PIN_NAT_ZERO, PIN_NAT_SUCC]
def strPins : List Nat := [PIN_NAT, PIN_NAT_ZERO, PIN_NAT_SUCC, PIN_BYTE_ARRAY, PIN_BYTE_ARRAY_MK, PIN_ARRAY,
  PIN_ARRAY_MK, PIN_UINT8, PIN_UINT8_OF_NAT, PIN_LIST, PIN_LIST_NIL, PIN_LIST_CONS, PIN_STRING,
  PIN_STRING_OF_BYTE_ARRAY]
def crLocals : List MlS := [crX, crY, lFl, lDh, lDt, lDg, lDi, lRp, lRn]

/-- `constsResolve` at a leaf (`bvar`, `sort`, `const`, `lit`): the constant's or the literal's pinned names. -/
def crLeafBody (C : Ctx) : ProgHOL 64 := prologue crLocals
  (.seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv crH)) (.seq eViewP
  (.ite (.cmp .equal (vv lDg) (.const 3))
    (.seq (.assign .local crX (.load .one (vv lRp)))
      (envFindP C crY (vv crX) (.ite (.cmp .equal (vv crY) (.const 0)) (.return (.const 0)) (.return (.const 1)))))
  (.ite (.cmp .equal (vv lDg) (.const 8))
    (.seq (.assign .local crX (.load .one (vv lRp)))
      (.ite (.cmp .equal (vv crX) (.const 0)) (crPins C natPins)
      (.ite (.cmp .equal (vv crX) (.const 1)) (crPins C strPins) (crPins C Str.bytePins))))
    (.return (.const 1)))))))

/-- Are the pinned names `is` all in the environment. -/
def pinsFound (C : Ctx) (is : List Nat) : Bool := is.all fun i => (C.fe.find? C.pins.names[i]!).isSome

/-- The base's literal names are the pinned literal handles. -/
def LitsPinned (fe : IFEnv) (p : Pins) : Prop := fe.base.lits = strPins.map (fun i => p.names[i]!)

/-- The byte array literal's names come first. -/
theorem LitsPinned.bytes {fe : IFEnv} {p : Pins} (hL : LitsPinned fe p) :
    ∃ r : List NIdx, fe.base.lits = Str.bytePins.map (fun i => p.names[i]!) ++ r :=
  ⟨[PIN_STRING, PIN_STRING_OF_BYTE_ARRAY].map (fun i => p.names[i]!), hL⟩

theorem natLitStoredBy_pins {fe : IFEnv} {p : Pins} (hL : LitsPinned fe p) :
    fe.natLitStoredBy = natPins.all (fun i => (fe.find? p.names[i]!).isSome) := by
  unfold IFEnv.natLitStoredBy NAT_LIT_COUNT
  rw [IFEnv.litsStored_step fe (i := 0) (by decide) (by rw [hL]; rfl), IFEnv.litsStored_step fe (i := 0 + 1) (by decide) (by rw [hL]; rfl),
    IFEnv.litsStored_step fe (i := 0 + 1 + 1) (by decide) (by rw [hL]; rfl), Str.litsStored_nil]
  simp [natPins, Bool.and_assoc]

theorem strLitStoredBy_pins {fe : IFEnv} {p : Pins} (hL : LitsPinned fe p) :
    fe.strLitStoredBy = strPins.all (fun i => (fe.find? p.names[i]!).isSome) := by
  obtain ⟨r, hr⟩ := hL.bytes
  unfold IFEnv.strLitStoredBy
  rw [Str.byteLitStoredBy_pins hr]
  unfold STR_LIT_COUNT BYTE_LIT_COUNT
  rw [IFEnv.litsStored_step fe (i := 12) (by decide) (by rw [hL]; rfl),
    IFEnv.litsStored_step fe (i := 12 + 1) (by decide) (by rw [hL]; rfl), Str.litsStored_nil]
  simp [Str.bytePins, strPins, Bool.and_assoc]

section
variable {σ : Type}

theorem specR_crPinsI {C : Ctx} (hok : CtxOK C)
    (hcodeG : C.code.lookup fMemoGet = some ([(pG, .one), (pLen, .one)], memoGetBody, .one))
    (hcodeP : C.code.lookup fMemoProbe = some ([(pG, .one), (pLen, .one)], memoProbeBody, .one))
    {s : AState} {D : List MlS} (hD : crX ∈ D ∧ crY ∈ D) :
    ∀ (is : List Nat) (Γ : Env), (∀ i ∈ is, i < pinCount) → Γ.get lKb = some C.KB →
      SpecR (σ := σ) (Inv C s Γ [] D) (crPins C is) s (pure (pinsFound C is)) (PostB C)
  | [], Γ, _, _ => specR_returnI _ 1 rfl (fun t ht => ⟨C.H, List.prefix_refl _, by simp [pinsFound, boolW],
      sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | i :: r, Γ, his, hkb => by
    have hi : i < pinCount := his i (by simp)
    have hi' : i < C.pins.names.size := by rw [hok.pinsRel.1]; exact hi
    unfold crPins
    refine specR_envLoadI crX _ (C.PO + i) _ hD.1 rfl (hok.pinsRel.2.1 i hi') ?_
    refine specR_envFindI hok hcodeG hcodeP crY (vv crX) C.pins.names[i] hD.2 (by simp [sev, vv]) (by simp [Env.get_cons, hkb]; intro h; exact absurd h (by decide)) ?_
    have hrel := find_rel hok C.pins.names[i]
    have hni : C.pins.names[i]! = C.pins.names[i] := by simp [hi']
    revert hrel
    rcases hf : C.fe.find? C.pins.names[i] with _ | ci
    · intro hrel
      simp only at hrel
      rw [hrel]
      refine specR_ifI _ 1 (by simp [sev, vv, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
        (fun h => absurd h (by decide))
      have hfalse : pinsFound C (i :: r) = false := by simp [pinsFound, hni, hf]
      rw [hfalse]
      exact specR_returnI _ 0 rfl (fun t ht => ⟨C.H, List.prefix_refl _, by simp [boolW], sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    · intro ⟨o, hm, hci⟩
      rw [hm]
      refine specR_atEntry fun t ht => ?_
      have hoE : o < C.EN := Nat.lt_of_lt_of_le (cie_lt hci) ht.sr.env.1.len
      refine specR_ifI _ 0 (by simp [sev, vv, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact ecell_succ_ne hok hoE)
        (fun h => absurd rfl h) (fun _ => ?_)
      have heq : pinsFound C (i :: r) = pinsFound C r := by simp [pinsFound, hni, hf]
      rw [heq]
      exact specR_crPinsI hok hcodeG hcodeP hD r _ (fun j hj => his j (by simp [hj]))
        (by simp [Env.get_cons, hkb]; first | rfl | (intro h; exact absurd h (by decide)) | (rw [ite_eq_right (by decide), ite_eq_right (by decide)]; exact hkb) | (rw [ite_eq_right (by decide)]; first | exact hkb | (rw [ite_eq_right (by decide)]; exact hkb)))


theorem pinAt_run {C : Ctx} (hok : CtxOK C) {s : AState} (hp : s.pins = C.pins) (i : Nat) (hi : i < pinCount) :
    pinAt i s = .ok (C.pins.names[i]!, s) := by
  have hi' : i < C.pins.names.size := by rw [hok.pinsRel.1]; exact hi
  simp [pinAt, hp, hi', get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind, pure, StateT.pure,
    Except.bind, Except.pure]


theorem natLit_run {C : Ctx} (hok : CtxOK C) {s : AState} (hp : s.pins = C.pins) :
    (do
      let nt ← pinNat
      let nz ← pinNatZero
      let ns ← pinNatSucc
      pure ((C.fe.find? nt).isSome && (C.fe.find? nz).isSome && (C.fe.find? ns).isSome) : AM Bool) s =
    (pure (pinsFound C natPins) : AM Bool) s := by
  simp only [pinNat, pinNatZero, pinNatSucc, bind, StateT.bind, Except.bind, pinAt_run hok hp PIN_NAT (by decide), pinAt_run hok hp PIN_NAT_ZERO (by decide), pinAt_run hok hp PIN_NAT_SUCC (by decide)]
  simp [pinsFound, natPins, pure, StateT.pure, Bool.and_assoc]

theorem cr_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ crLocals → (ctxEnv C ++ [crH].zip vals).get x = none :=
  Knot.params_none C crLocals [crH] vals (by decide) (by decide)

theorem crw_succ : ∃ k, coreWalkFuel = k + 1 := ⟨coreWalkFuel - 1, by unfold coreWalkFuel; omega⟩

/-- **`constsResolve` at a leaf**. -/
theorem cr_leaf_spec (C : Ctx) (hok : CtxOK C)
    (hcodeG : C.code.lookup fMemoGet = some ([(pG, .one), (pLen, .one)], memoGetBody, .one))
    (hcodeP : C.code.lookup fMemoProbe = some ([(pG, .one), (pLen, .one)], memoProbeBody, .one))
    (hL : LitsPinned C.fe C.pins) (s : AState) (h : EIdx)
    (hleaf : ∀ v, s.store.view h = some v → v.tagN = 0 ∨ v.tagN = 2 ∨ v.tagN = 3 ∨ v.tagN = 8) :
    SpecR (σ := σ) (Pre C s ([crH].zip [Enc.idxW h])) (crLeafBody C) s (constsResolve C.fe coreWalkFuel h) (PostB C) := by
  refine specR_prologue (postB_locals C) (cr_none C _) ?_
  obtain ⟨k, hk⟩ := crw_succ
  rw [hk, constsResolve]
  refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [Env.get, ctxEnv] <;> rfl) ?_
  refine specR_assignI lDh (vv crH) (Enc.idxW h) (by decide) (by simp +decide [Env.get, ctxEnv]) ?_
  refine specR_viewP h (by simp) (by simp +decide [Env.get] <;> rfl) (by simp +decide [Env.get, ctxEnv] <;> rfl)
    (by decide) (fun v P hv htn _ => ?_)
  refine specR_congr (view_bind_eq h v _ s hv) ?_
  have hl := hleaf v hv
  have hret1 : ∀ {Γ : Env} {M : Mem} {D : List MlS}, SpecR (σ := σ) (Inv C s Γ M D) (.return (.const 1)) s (pure true)
      (PostB C) := fun {Γ M D} =>
    specR_returnI _ 1 rfl (fun t ht => ⟨C.H, List.prefix_refl _, by simp [boolW], sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  rcases v with i | ⟨idx, ty⟩ | u | ⟨c, us⟩ | ⟨f, a⟩ | ⟨ty, b⟩ | ⟨ty, b⟩ | ⟨ty, v, b⟩ | l | ⟨sn, i, pe⟩
  · refine specR_ifI _ 0 (by simp [sev, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp [sev, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    exact hret1
  · simp [ENodeView.tagN] at hl
  · refine specR_ifI _ 0 (by simp [sev, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp [sev, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    exact hret1
  · refine specR_ifI _ 1 (by simp [sev, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
    refine specR_loadI' crX (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW c) (by decide) (by simp) (by simp)
      (by simpa [encEView, Enc.encConst] using wordsAt_mem0 P (Enc.idxW c) [Enc.idxW us] []) ?_
    refine specR_envFindI hok hcodeG hcodeP crY (vv crX) c (by decide) (by simp [sev, vv])
      (by simp +decide [Env.get, ctxEnv] <;> rfl) ?_
    have hrel := find_rel hok c
    revert hrel
    rcases hf : C.fe.find? c with _ | ci
    · intro hrel
      simp only at hrel
      rw [hrel]
      refine specR_ifI _ 1 (by simp [sev, vv, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
        (fun h => absurd h (by decide))
      exact specR_returnI _ 0 rfl (fun t ht => ⟨C.H, List.prefix_refl _, by simp [boolW, hf], sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    · intro ⟨o, hm, hci⟩
      rw [hm]
      refine specR_atEntry fun t ht => ?_
      have hoE : o < C.EN := Nat.lt_of_lt_of_le (cie_lt hci) ht.sr.env.1.len
      refine specR_ifI _ 0 (by simp [sev, vv, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact ecell_succ_ne hok hoE)
        (fun h => absurd rfl h) (fun _ => ?_)
      exact specR_returnI _ 1 rfl (fun t ht => ⟨C.H, List.prefix_refl _, by simp [boolW, hf], sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  · simp [ENodeView.tagN] at hl
  · simp [ENodeView.tagN] at hl
  · simp [ENodeView.tagN] at hl
  · simp [ENodeView.tagN] at hl
  · refine specR_ifI _ 0 (by simp [sev, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 1 (by simp [sev, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
    refine specR_atEntry fun t ht => ?_
    have hp := ht.sr.pins
    rcases l with n | str | bs
    · refine specR_loadI' crX (vv lRp) P (P + BitVec.ofNat 64 0) 0 (by decide) (by simp) (by simp)
        (by simpa [encEView, Enc.encLit] using wordsAt_mem0 P 0 (Enc.limbs n) []) ?_
      refine specR_ifI _ 1 (by simp [sev, vv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
      refine specR_congr (natLit_run hok hp) ?_
      refine specR_dropM ?_
      exact specR_crPinsI hok hcodeG hcodeP ⟨by decide, by decide⟩ natPins _ (by decide)
        (by simp +decide [Env.get, ctxEnv] <;> rfl)
    · refine specR_loadI' crX (vv lRp) P (P + BitVec.ofNat 64 0) 1 (by decide) (by simp) (by simp)
        (by simpa [encEView, Enc.encLit] using wordsAt_mem0 P 1 (Enc.strW str) []) ?_
      refine specR_ifI _ 0 (by simp [sev, vv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 1 (by simp [sev, vv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
      rw [strLitStoredBy_pins hL]
      refine specR_dropM ?_
      exact specR_crPinsI hok hcodeG hcodeP ⟨by decide, by decide⟩ strPins _ (by decide)
        (by simp +decide [Env.get, ctxEnv] <;> rfl)
    · refine specR_loadI' crX (vv lRp) P (P + BitVec.ofNat 64 0) 2 (by decide) (by simp) (by simp)
        (by simpa [encEView, Enc.encLit] using wordsAt_mem0 P 2 _ []) ?_
      refine specR_ifI _ 0 (by simp [sev, vv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp [sev, vv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
      obtain ⟨r, hr⟩ := hL.bytes
      rw [Str.byteLitStoredBy_pins hr]
      refine specR_dropM ?_
      exact specR_crPinsI hok hcodeG hcodeP ⟨by decide, by decide⟩ Str.bytePins _ (by decide)
        (by simp +decide [Env.get, ctxEnv] <;> rfl)
  · simp [ENodeView.tagN] at hl

end

end ConPanqueque.T.Decl
