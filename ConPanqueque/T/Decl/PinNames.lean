import ConPanqueque.T.Decl.AllLevelParams
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# Reserved names, and the reject

`pim` asks whether a name is among the pins `i … e-1` (the pin block in the environment heap). `natOpName` and
`reservedRecName` ask whether a name is among a fixed list of pins (`pinMemBody`), one comparison each. `rejectP` is what the port does where the
twin fails: it stops (the soundness direction).
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.WC
open ConPanqueque.V.Enc

/-- The port's reject: the twin failed, the program stops. -/
def rejectP : ProgHOL 64 := hang

section
variable {σ : Type}

theorem specR_rejectI {α : Type} {P : PState σ → Prop} {s : AState} {m : AM α}
    {R : α → BitVec 64 → AState → PState σ → Prop} : SpecR P rejectP s m R := specR_hangI

end

def pmN := ofString "pm_n"
def pmI := ofString "pm_i"
def pmE := ofString "pm_e"
def pmX := ofString "pm_x"
def pmR := ofString "pm_r"
def fPim := ofString "pinNameMem"

def pmParams : List MlS := [pmN, pmI, pmE]
def pmLocals : List MlS := [pmX, pmR]

def pimBody (C : Ctx) : ProgHOL 64 := prologue pmLocals
  (.ite (.cmp .lower (vv pmI) (vv pmE))
    (.seq (.assign .local pmX (.load .one (.op .add [.const (ecell C C.PO), .shift .lsl (vv pmI) (.const 3)])))
    (.ite (.cmp .equal (vv pmX) (vv pmN)) (.return (.const 1))
      (.seq (.call (some (some (.local, pmR), none)) fPim [vv pmN, .op .add [vv pmI, .const 1], vv pmE])
        (.return (vv pmR)))))
    (.return (.const 0)))

/-- Is `n` among pins `i … e-1`. -/
def pinIn (C : Ctx) (i e : Nat) (n : NIdx) : Bool := (List.range' i (e - i)).any fun j => n == C.pins.names[j]!

theorem pinIn_stop (C : Ctx) (i e : Nat) (n : NIdx) (h : e ≤ i) : pinIn C i e n = false := by
  simp [pinIn, show e - i = 0 by omega]

theorem pinIn_step (C : Ctx) (i e : Nat) (n : NIdx) (h : i < e) :
    pinIn C i e n = ((n == C.pins.names[i]!) || pinIn C (i + 1) e n) := by
  unfold pinIn
  rw [show e - i = (e - (i + 1)) + 1 by omega, List.range'_succ, List.any_cons]

section
variable {σ : Type}

theorem pm_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ pmLocals → (ctxEnv C ++ pmParams.zip vals).get x = none :=
  Knot.params_none C pmLocals pmParams vals (by decide) (by decide)

theorem pin_cell {C : Ctx} (hok : CtxOK C) (i : Nat) (hi : i < pinCount) :
    C.EH[C.PO + i]? = some (Enc.idxW C.pins.names[i]!) := by
  have hi' : i < C.pins.names.size := by rw [hok.pinsRel.1]; exact hi
  rw [getElem!_pos C.pins.names i hi']
  exact hok.pinsRel.2.1 i hi'

/-- **`pim`**. -/
theorem pim_spec (C : Ctx) (hok : CtxOK C)
    (hc : C.code.lookup fPim = some (pmParams.map (fun p => (p, ShapeHOL.one)), pimBody C, .one))
    (s : AState) (n : NIdx) (e : Nat) (he : e ≤ pinCount) :
    ∀ k i (H : List (BitVec 64)), C.H <+: H → e - i = k → i ≤ e →
      SpecR (σ := σ) (Pre (ctxH C H) s (pmParams.zip [Enc.idxW n, BitVec.ofNat 64 i, BitVec.ofNat 64 e]))
        (pimBody C) s (pure (pinIn C i e n)) (PostB (ctxH C H)) := by
  have hpc : pinCount = 63 := rfl
  intro k
  induction k with
  | zero =>
    intro i H hp hk hi
    have hie : i = e := by omega
    subst hie
    refine specR_prologue (postB_locals _) (pm_none _ _) ?_
    have hlw := nd_lt_iff i i (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, pmParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [pinIn_stop C i i n (le_refl _)]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H, List.prefix_refl _, by simp [boolW], sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ k ih =>
    intro i H hp hk hi
    have hil : i < e := by omega
    refine specR_prologue (postB_locals _) (pm_none _ _) ?_
    have hlw := nd_lt_iff i e (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, pmParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hil])
      (fun _ => ?_) (fun h => absurd h (by decide))
    refine specR_envLoadI (C := ctxH C H) pmX _ (C.PO + i) _ (by decide)
      (by simp +decide [sev, Env.get, pmParams, ctxEnv]; exact ecell_shl3 C C.PO i (by omega))
      (pin_cell (ctxOK_H hok H) i (by omega)) ?_
    rw [pinIn_step C i e n hil]
    by_cases heq : C.pins.names[i]! = n
    · refine specR_ifI _ 1 (by simp +decide [sev, Env.get, pmParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, heq]; exact congrArg Enc.idxW heq)
        (fun _ => ?_) (fun h => absurd h (by decide))
      exact specR_returnI _ 1 rfl (fun t ht => ⟨H, List.prefix_refl _, by simp [boolW, heq], sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    · have hne : Enc.idxW C.pins.names[i]! ≠ Enc.idxW n := fun h => heq (idxW_inj h)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, pmParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hne]; exact hne)
        (fun h => absurd rfl h) (fun _ => ?_)
      rw [beq_false_of_ne (Ne.symm heq), Bool.false_or]
      refine specR_callPure (C := ctxH C H) pmR fPim pmParams [vv pmN, .op .add [vv pmI, .const 1], vv pmE]
        (pimBody C) [Enc.idxW n, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 e] (pinIn C (i + 1) e n)
        (by decide) rfl (by decide) hc
        ⟨by simp +decide [Env.get, pmParams, ctxEnv], by simp +decide [sev, Env.get, pmParams, ctxEnv]; exact word_add1_eq i,
          by simp +decide [Env.get, pmParams, ctxEnv], trivial⟩
        (PostB (ctxH C H)) (fun b w _ _ => w = boolW b) (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu pmParams _ rfl hlk) (ih (i + 1) H hp (by omega) (by omega)))
        (fun w H2 hp2 hw => ?_)
      subst hw
      exact specR_returnI _ _ (by simp +decide [Env.get]) (fun t ht => ⟨H2, hp2, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

/-! ### A name among a fixed list of pins -/

/-- Compare `pmN` with the pins `is`, one by one. -/
def pinMemP (C : Ctx) : List Nat → ProgHOL 64
  | [] => .return (.const 0)
  | i :: is => .seq (.assign .local pmX (.load .one (.const (ecell C (C.PO + i)))))
    (.ite (.cmp .equal (vv pmX) (vv pmN)) (.return (.const 1)) (pinMemP C is))

/-- `n` is one of the pins `is`. -/
def pinMem (C : Ctx) (is : List Nat) (n : NIdx) : Bool := (is.map fun i => C.pins.names[i]!).contains n

def pinMemBody (C : Ctx) (is : List Nat) : ProgHOL 64 := prologue [pmX] (pinMemP C is)

theorem pinMem_cons (C : Ctx) (i : Nat) (is : List Nat) (n : NIdx) :
    pinMem C (i :: is) n = ((n == C.pins.names[i]!) || pinMem C is n) := by
  unfold pinMem; rw [List.map_cons, List.contains_cons]

theorem specR_pinMemI {C : Ctx} (hok : CtxOK C) {s : AState} (n : NIdx) {M : Mem} {D : List MlS} (hD : pmX ∈ D) :
    ∀ (is : List Nat) (Γ : Env), (∀ i ∈ is, i < pinCount) → Γ.get pmN = some (Enc.idxW n) →
      SpecR (σ := σ) (Inv C s Γ M D) (pinMemP C is) s (pure (pinMem C is n)) (PostB C) := by
  intro is
  induction is with
  | nil => intro Γ _ _; exact specR_returnI _ 0 rfl (fun t ht => ⟨C.H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | cons i is ih =>
    intro Γ hi hn
    refine specR_envLoadI pmX _ (C.PO + i) _ hD rfl (pin_cell hok i (hi i (by simp))) ?_
    rw [pinMem_cons]
    by_cases heq : n = C.pins.names[i]!
    · subst heq
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hn]) (fun _ => ?_)
        (fun h => absurd h (by decide))
      exact specR_returnI _ 1 rfl (fun t ht => ⟨C.H, List.prefix_refl _, by simp [boolW], sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    · have hne : Enc.idxW C.pins.names[i]! ≠ Enc.idxW n := fun h => heq (idxW_inj h).symm
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hn, hne])
        (fun h => absurd rfl h) (fun _ => ?_)
      rw [beq_false_of_ne heq, Bool.false_or]
      exact ih _ (fun j hj => hi j (by simp [hj])) (by simp +decide [Env.get, hn])

theorem pinMem_spec (C : Ctx) (hok : CtxOK C) (is : List Nat) (hi : ∀ i ∈ is, i < pinCount) (s : AState) (n : NIdx) :
    SpecR (σ := σ) (Pre C s ([pmN].zip [Enc.idxW n])) (pinMemBody C is) s (pure (pinMem C is n)) (PostB C) :=
  specR_prologue (postB_locals C) (Knot.params_none C [pmX] [pmN] _ (by decide) (by decide))
    (specR_pinMemI hok n (by decide) is _ hi (by simp +decide [Env.get, ctxEnv]))

def natStructPins : List Nat := [PIN_NAT_PRED, PIN_NAT_ADD, PIN_NAT_SUB, PIN_NAT_MUL, PIN_NAT_POW, PIN_NAT_BEQ, PIN_NAT_BLE]
def natDivModPins : List Nat := [PIN_NAT_DIV, PIN_NAT_MOD, PIN_NAT_GCD, PIN_NAT_LAND, PIN_NAT_LOR, PIN_NAT_XOR,
  PIN_NAT_SHIFT_LEFT, PIN_NAT_SHIFT_RIGHT]
def byteOpPins : List Nat := [PIN_BYTE_ARRAY_SIZE, PIN_BYTE_ARRAY_GET_AS_NAT, PIN_UINT8_OF_NAT]
def ofListPins : List Nat := [PIN_STRING_OF_LIST, PIN_CHAR_OF_NAT]

/-- The certified operations' names (`natOpName`). -/
def natOpPins : List Nat := natStructPins ++ (natDivModPins ++ (byteOpPins ++ ofListPins))

def fNon := ofString "natOpName"

theorem pinMem_append (C : Ctx) (is js : List Nat) (n : NIdx) : pinMem C (is ++ js) n = (pinMem C is n || pinMem C js n) := by
  unfold pinMem
  apply Bool.eq_iff_iff.mpr
  simp [List.contains_iff_mem, or_and_right, exists_or]

/-- One pin read, then the rest. -/
theorem pinAt_step {C : Ctx} (hok : CtxOK C) {s : AState} (hp : s.pins = C.pins) {α : Type} (i : Nat) (hi : i < pinCount)
    (k : NIdx → AM α) : (pinAt i >>= k) s = k C.pins.names[i]! s := by
  show (StateT.bind _ _) s = _
  simp only [StateT.bind, pinAt_run hok hp i hi]; rfl

theorem natOpNames_run {C : Ctx} (hok : CtxOK C) {s : AState} (hp : s.pins = C.pins) :
    natOpNames s = .ok (natStructPins.map (fun i => C.pins.names[i]!), s) := by
  unfold natOpNames
  iterate 7 refine (pinAt_step hok hp _ (by decide) _).trans ?_
  rfl

theorem natDivModNames_run {C : Ctx} (hok : CtxOK C) {s : AState} (hp : s.pins = C.pins) :
    natDivModNames s = .ok (natDivModPins.map (fun i => C.pins.names[i]!), s) := by
  unfold natDivModNames
  iterate 8 refine (pinAt_step hok hp _ (by decide) _).trans ?_
  rfl

theorem byteOpNames_run {C : Ctx} (hok : CtxOK C) {s : AState} (hp : s.pins = C.pins) :
    byteOpNames s = .ok (byteOpPins.map (fun i => C.pins.names[i]!), s) := by
  unfold byteOpNames
  iterate 3 refine (pinAt_step hok hp _ (by decide) _).trans ?_
  rfl

theorem ofListGateNames_run {C : Ctx} (hok : CtxOK C) {s : AState} (hp : s.pins = C.pins) :
    ofListGateNames s = .ok (ofListPins.map (fun i => C.pins.names[i]!), s) := by
  unfold ofListGateNames
  iterate 2 refine (pinAt_step hok hp _ (by decide) _).trans ?_
  rfl

/-- A name list off the pins, then the membership branch. -/
theorem names_step {C : Ctx} {s : AState} {m : AM (List NIdx)} {is : List Nat}
    (hm : m s = .ok (is.map (fun i => C.pins.names[i]!), s)) (n : NIdx) {k : AM Bool} {js : List Nat}
    (hk : k s = .ok (pinMem C js n, s)) :
    (m >>= fun l => if l.contains n = true then pure true else k) s = .ok (pinMem C (is ++ js) n, s) := by
  show (StateT.bind _ _) s = _
  simp only [StateT.bind, hm]
  rw [pinMem_append]
  show (if pinMem C is n = true then (pure true : AM Bool) else k) s = _
  cases h : pinMem C is n
  · rw [ite_eq_right (by decide), hk]; rfl
  · rw [ite_eq_left rfl]; rfl

theorem natOpName_run {C : Ctx} (hok : CtxOK C) {s : AState} (hp : s.pins = C.pins) (n : NIdx) :
    natOpName n s = .ok (pinMem C natOpPins n, s) := by
  refine names_step (natOpNames_run hok hp) n (names_step (natDivModNames_run hok hp) n
    (names_step (byteOpNames_run hok hp) n ?_))
  show (StateT.bind _ _) s = _
  simp only [StateT.bind, ofListGateNames_run hok hp]; rfl

/-- The names a literal guard looks up. -/
def litGuardPins : List Nat := [PIN_NAT, PIN_NAT_ZERO, PIN_NAT_SUCC, PIN_STRING, PIN_STRING_OF_BYTE_ARRAY, PIN_LIST,
  PIN_LIST_NIL, PIN_LIST_CONS, PIN_BYTE_ARRAY, PIN_BYTE_ARRAY_MK, PIN_ARRAY, PIN_ARRAY_MK, PIN_UINT8, PIN_UINT8_OF_NAT]

def boolPins : List Nat := [PIN_BOOL, PIN_BOOL_TRUE, PIN_BOOL_FALSE]

/-- The names no block recursor may take (`reservedRecName`). -/
def reservedPins : List Nat := litGuardPins ++ (natStructPins ++ (natDivModPins ++ (byteOpPins ++ (ofListPins ++ boolPins))))

def fRrn := ofString "reservedRecName"

theorem litGuardNames_run {C : Ctx} (hok : CtxOK C) {s : AState} (hp : s.pins = C.pins) :
    litGuardNames s = .ok (litGuardPins.map (fun i => C.pins.names[i]!), s) := by
  unfold litGuardNames
  iterate 14 refine (pinAt_step hok hp _ (by decide) _).trans ?_
  rfl

theorem reservedRecBool_run {C : Ctx} (hok : CtxOK C) {s : AState} (hp : s.pins = C.pins) (n : NIdx) :
    reservedRecBool n s = .ok (pinMem C boolPins n, s) := by
  unfold reservedRecBool boolPins
  simp only [pinMem_cons]
  refine (pinAt_step hok hp PIN_BOOL (by decide) _).trans ?_
  cases h : (n == C.pins.names[PIN_BOOL]!)
  · rw [ite_eq_right (by decide)]
    refine (pinAt_step hok hp PIN_BOOL_TRUE (by decide) _).trans ?_
    cases h : (n == C.pins.names[PIN_BOOL_TRUE]!)
    · rw [ite_eq_right (by decide)]
      refine (pinAt_step hok hp PIN_BOOL_FALSE (by decide) _).trans ?_
      simp [pinMem]; rfl
    · rfl
  · rfl

theorem reservedRecName_run {C : Ctx} (hok : CtxOK C) {s : AState} (hp : s.pins = C.pins) (n : NIdx) :
    reservedRecName n s = .ok (pinMem C reservedPins n, s) :=
  names_step (litGuardNames_run hok hp) n (names_step (natOpNames_run hok hp) n (names_step (natDivModNames_run hok hp) n
    (names_step (byteOpNames_run hok hp) n (names_step (ofListGateNames_run hok hp) n (reservedRecBool_run hok hp n)))))

end

end ConPanqueque.T.Decl
