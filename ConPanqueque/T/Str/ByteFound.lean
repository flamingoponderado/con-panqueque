import ConPanqueque.T.Str.Proj
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# `litByteFound`: are byte array literals readable

con-leche looks the byte array literal's constants up at every use (`byteLitStoredBy`), so the environment's
layout has no flag for it.  The port does the same: it looks the twelve pinned names up one by one and answers
`0` at the first missing one, as `T/Decl/ConstsResolve.lean`'s `crPins` does.
-/

namespace ConPanqueque.T.Str

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big

def bfX := ofString "bfx"
def bfY := ofString "bfy"

/-- The byte array literal's names, in the order of the environment's literal names. -/
def bytePins : List Nat := [PIN_NAT, PIN_NAT_ZERO, PIN_NAT_SUCC, PIN_BYTE_ARRAY, PIN_BYTE_ARRAY_MK, PIN_ARRAY,
  PIN_ARRAY_MK, PIN_UINT8, PIN_UINT8_OF_NAT, PIN_LIST, PIN_LIST_NIL, PIN_LIST_CONS]

def bfPins (C : Ctx) : List Nat → ProgHOL 64
  | [] => .return (.const 1)
  | i :: r => .seq (.assign .local bfX (.load .one (.const (ecell C (C.PO + i)))))
      (envFindP C bfY (vv bfX) (.ite (.cmp .equal (vv bfY) (.const 0)) (.return (.const 0)) (bfPins C r)))

/-- `litByteFound()`. -/
def bfBody (C : Ctx) : ProgHOL 64 := prologue [bfX, bfY] (bfPins C bytePins)

/-- Are the pinned names `is` all in the environment. -/
def bfFound (C : Ctx) (is : List Nat) : Bool := is.all fun i => (C.fe.find? C.pins.names[i]!).isSome

section
variable {σ : Type}

theorem specR_bfPinsI {C : Ctx} (hok : CtxOK C)
    (hcodeG : C.code.lookup fMemoGet = some ([(pG, .one), (pLen, .one)], memoGetBody, .one))
    (hcodeP : C.code.lookup fMemoProbe = some ([(pG, .one), (pLen, .one)], memoProbeBody, .one))
    {s : AState} {D : List MlS} (hX : bfX ∈ D) (hY : bfY ∈ D) :
    ∀ (is : List Nat) (Γ : Env), (∀ i ∈ is, i < pinCount) → Γ.get lKb = some C.KB →
      SpecR (σ := σ) (Inv C s Γ [] D) (bfPins C is) s (pure (bfFound C is)) (PostB C)
  | [], Γ, _, _ => specR_returnI _ 1 rfl (fun t ht => ⟨C.H, List.prefix_refl _, by simp [bfFound, boolW],
      sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | i :: r, Γ, his, hkb => by
    have hi : i < pinCount := his i (by simp)
    have hi' : i < C.pins.names.size := by rw [hok.pinsRel.1]; exact hi
    unfold bfPins
    refine specR_envLoadI bfX _ (C.PO + i) _ hX rfl (hok.pinsRel.2.1 i hi') ?_
    have hk1 : ∀ w, Env.get ((bfX, w) :: Γ) lKb = some C.KB := fun w => by
      simp only [Env.get, show ¬ lKb = bfX by decide, ite_false]; exact hkb
    refine specR_envFindI hok hcodeG hcodeP bfY (vv bfX) C.pins.names[i] hY (by simp) (hk1 _) ?_
    have hrel := find_rel hok C.pins.names[i]
    have hni : C.pins.names[i]! = C.pins.names[i] := by simp [hi']
    revert hrel
    rcases hf : C.fe.find? C.pins.names[i] with _ | ci
    · intro hrel
      simp only at hrel
      rw [hrel]
      refine specR_boolI _ true (sev_eqB (v1 := 0) (v2 := 0) (by simp [optWG]) rfl (by simp)) (fun _ => ?_)
        (fun h => absurd h (by decide))
      rw [show bfFound C (i :: r) = false by simp [bfFound, hni, hf]]
      exact specR_returnI _ 0 rfl (fun t ht => ⟨C.H, List.prefix_refl _, by simp [boolW], sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    · intro ⟨o, hm, hci⟩
      rw [hm]
      refine specR_atEntry fun t ht => ?_
      have hoE : o < C.EN := Nat.lt_of_lt_of_le (cie_lt hci) ht.sr.env.1.len
      refine specR_boolI _ false (sev_eqB (v1 := ecell C o + 1) (v2 := 0) (by simp [optWG]) rfl
        (by simpa using ecell_succ_ne hok hoE)) (fun h => absurd h (by decide)) (fun _ => ?_)
      rw [show bfFound C (i :: r) = bfFound C r by simp [bfFound, hni, hf]]
      refine specR_bfPinsI hok hcodeG hcodeP hX hY r _ (fun j hj => his j (by simp [hj])) ?_
      simp only [Env.get, show ¬ lKb = bfY by decide, show ¬ lKb = bfX by decide, ite_false]; exact hkb

theorem litsStored_nil (fe : IFEnv) (i : Nat) : fe.litsStored i i = true := by
  rw [IFEnv.litsStored.eq_1, ite_eq_left (Nat.le_refl i)]

/-- The twin's flag is the twelve lookups, when the environment's literal names start with the pinned ones. -/
theorem byteLitStoredBy_pins {fe : IFEnv} {p : Pins} {r : List NIdx}
    (hL : fe.base.lits = bytePins.map (fun i => p.names[i]!) ++ r) :
    fe.byteLitStoredBy = bytePins.all (fun i => (fe.find? p.names[i]!).isSome) := by
  unfold IFEnv.byteLitStoredBy IFEnv.natLitStoredBy NAT_LIT_COUNT BYTE_LIT_COUNT
  rw [IFEnv.litsStored_step fe (i := 0) (by decide) (by rw [hL]; rfl), IFEnv.litsStored_step fe (i := 0 + 1) (by decide) (by rw [hL]; rfl),
    IFEnv.litsStored_step fe (i := 0 + 1 + 1) (by decide) (by rw [hL]; rfl), litsStored_nil,
    IFEnv.litsStored_step fe (i := 3) (by decide) (by rw [hL]; rfl), IFEnv.litsStored_step fe (i := 3 + 1) (by decide) (by rw [hL]; rfl),
    IFEnv.litsStored_step fe (i := 3 + 1 + 1) (by decide) (by rw [hL]; rfl),
    IFEnv.litsStored_step fe (i := 3 + 1 + 1 + 1) (by decide) (by rw [hL]; rfl),
    IFEnv.litsStored_step fe (i := 3 + 1 + 1 + 1 + 1) (by decide) (by rw [hL]; rfl),
    IFEnv.litsStored_step fe (i := 3 + 1 + 1 + 1 + 1 + 1) (by decide) (by rw [hL]; rfl),
    IFEnv.litsStored_step fe (i := 3 + 1 + 1 + 1 + 1 + 1 + 1) (by decide) (by rw [hL]; rfl),
    IFEnv.litsStored_step fe (i := 3 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (by decide) (by rw [hL]; rfl),
    IFEnv.litsStored_step fe (i := 3 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (by decide) (by rw [hL]; rfl), litsStored_nil]
  simp [bytePins, Bool.and_assoc]

/-- **`litByteFound`**. -/
theorem bf_spec (C : Ctx) (hok : CtxOK C)
    (hg : C.code.lookup fMemoGet = some ([(pG, .one), (pLen, .one)], memoGetBody, .one))
    (hp : C.code.lookup fMemoProbe = some ([(pG, .one), (pLen, .one)], memoProbeBody, .one))
    {r : List NIdx} (hL : C.fe.base.lits = bytePins.map (fun i => C.pins.names[i]!) ++ r) (s : AState) :
    SpecR (σ := σ) (Pre C s []) (bfBody C) s (pure C.fe.byteLitStoredBy) (PostB C) := by
  refine specR_prologue (postB_locals C) (Knot.params_none C [bfX, bfY] [] [] (by decide) (by decide)) ?_
  rw [byteLitStoredBy_pins hL]
  exact specR_bfPinsI hok hg hp (by decide) (by decide) bytePins _ (by decide) (by simp +decide [Env.get, ctxEnv])

/-- `LitByteAt` at every heap image, as `litPjAt`, `rdBytes_of` and `inferLit` take it. -/
theorem litByteAt_of (C : Ctx) (hok : CtxOK C)
    (hbf : C.code.lookup fLitByte = some ([], bfBody C, .one))
    (hg : C.code.lookup fMemoGet = some ([(pG, .one), (pLen, .one)], memoGetBody, .one))
    (hp : C.code.lookup fMemoProbe = some ([(pG, .one), (pLen, .one)], memoProbeBody, .one))
    {r : List NIdx} (hL : C.fe.base.lits = bytePins.map (fun i => C.pins.names[i]!) ++ r) :
    LitByteAt σ C (bfBody C) :=
  ⟨hbf, fun H _ s => bf_spec (ctxH C H) (ctxOK_H hok H) hg hp hL s⟩

end

end ConPanqueque.T.Str
