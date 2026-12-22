import ConPanqueque.T.Quot.Block
import ConPanqueque.T.Quot.StdGen
import ConPanqueque.T.Quot.Install
import ConPanqueque.T.Decl.StepDefn
import ConPanqueque.T.Decl.OffCheck
import ConPanqueque.T.InstLPFast
import ConPanqueque.T.Ind.ParamLevels
import ConPanqueque.T.Core.RecFire

/-!
# `checkDecl` at a quotient record (the type former and the constructor)

`kqBody`: the record's kind (`1` the type former, `2` the constructor; the recursors hang); then the twin's
`checkQuotRecord`: the pinned block interned (scratch tier off, else a hang), the record compared with its
slot's pin at its own level-parameter names (`quotPinHit`: a mismatch hangs), the slots it needs stored
(`quotPredsOk`: a miss hangs), the block interned again and the pin at the record's names (`quotAt`), its name
fresh (else a hang), the install, the literal flags, the flush.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Quot

set_option autoImplicit false

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.Decl
open ConPanqueque.T.Lit ConPanqueque.Logic.PlainIntern
open ConPanqueque.T.ILP (fInstLPF ilpfBody ilpf_spec CodesILP ilpParams ilpBody PostILP)
open ConPanqueque.T.Ind (fParamLevels plParams plBody pl_spec PostLsH fPlFill pfParams pfBody)

def kqRL := ofString "kq_rl"
def kqLn := ofString "kq_ln"
def kqPl := ofString "kq_pl"
def kqUs := ofString "kq_us"
def kqTy := ofString "kq_ty"
def kqT2 := ofString "kq_t2"
def kqR := ofString "kq_r"
def kqF := ofString "kq_f"
def kqE := ofString "kq_e"
def kqH := ofString "kq_h"
def kqA := ofString "kq_a"
def kqB := ofString "kq_b"
def kqC := ofString "kq_c"
def kqD := ofString "kq_d"
def kqG := ofString "kq_g"
def kqLf := ofString "kq_lf"
def kqQ := ofString "kq_q"
def fKq := ofString "checkQuot"

def kqLocals : List MlS := [kdN, kdX, kdL, kdLn, lJ0, kqRL, kqLn, kqPl, kqUs, kqTy, kqT2, kqR, kqF, kqE,
  kqH, kqA, kqB, kqC, kqD, kqG, kqLf, kqQ,
  ocA, ocB, ocC, ocD, qN, qL, qT, qU, qX, qW, ConPanqueque.Start.vPn, ConPanqueque.Start.vKa] ++ genLocals

/-- Pin `i`'s constant stored, else a hang. -/
def predGuard (C : Ctx) (i : Nat) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local kqF (.load .one (.const (ecell C (C.PO + i)))))
    (envFindP C kqF (vv kqF) (.ite (.cmp .equal (vv kqF) (.const 0)) hang rest))

/-- `quotPredsOk` at slot `j`: the constants its type mentions stored, else a hang. -/
def predsP (C : Ctx) : Nat → ProgHOL 64 → ProgHOL 64
  | 0, rest => predGuard C PIN_EQ rest
  | 1, rest => predGuard C PIN_QUOT rest
  | 3, rest => predGuard C PIN_QUOT (predGuard C PIN_QUOT_MK rest)
  | _, rest => predGuard C PIN_EQ (predGuard C PIN_QUOT (predGuard C PIN_QUOT_MK rest))

/-- `IConstantVal.atLps` of the pin (`qL`, `qT`) at the record's level parameters (`kqRL`): the type in `kqTy`. -/
def atLpsP (rest : ProgHOL 64) : ProgHOL 64 :=
  callR kqUs fParamLevels [vv kqRL]
    (callR kqTy fInstLPF [.const (BitVec.ofNat 64 coreWalkFuel), vv qT, vv qL, vv kqUs] rest)

/-- `quotPinOf true`'s constant at a slot (`Quot` or `Quot.sound` in the lifted form). -/
def liftCI : Nat → ConLeche.ConstantInfo
  | 0 => ConLeche.quotAOf true
  | _ => ConLeche.quotSoundAOf true

/-- `quotPinOf f`: the slot's pin interned in form `f`, its handles kept (the scratch tier off, else a hang). -/
def slotP (C : Ctx) (j : Nat) : Bool → ProgHOL 64 → ProgHOL 64
  | true, rest => offCheckP C (genPinCI C (liftCI j) rest)
  | false, rest => offCheckP C (quotSlotP C j rest)

/-- The constant value at `x` against the pin at its own level parameters: the answer in `kqLf` (another name
hangs). -/
def atEqP (x : MlS) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local kqRL (.load .one (.op .add [vv x, .const 8])))
  (atLpsP
  (.seq (.assign .local kdN (.load .one (vv x)))
  (.ite (.cmp .notEqual (vv kdN) (vv qN)) hang
  (.seq (.assign .local kqT2 (.load .one (.op .add [vv x, .const 16])))
  (.seq (.assign .local kqLf (.cmp .equal (vv kqT2) (vv kqTy))) rest)))))

/-- `quotPinHitAt`: as many level parameters as the pin's, distinct (else a hang), then `atEqP`. -/
def hitP (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local kqRL (.load .one (.op .add [vv kdQ, .const 8])))
  (.seq (.assign .local kqLn (.load .one (vv kqRL)))
  (.seq (.assign .local kqPl (.load .one (vv qL)))
  (.ite (.cmp .notEqual (vv kqLn) (vv kqPl)) hang
  (callR kdX fNdg [vv kqRL, .const 0, vv kqLn]
  (.ite (.cmp .equal (vv kdX) (.const 0)) hang (atEqP kdQ rest))))))

/-- The record against slot `j`'s pin in form `f`: the answer in `kqLf`. -/
def pinHitP (C : Ctx) (j : Nat) (f : Bool) (rest : ProgHOL 64) : ProgHOL 64 := slotP C j f (hitP rest)

/-- The answer is `f`, else a hang. -/
def wantP (f : Bool) (rest : ProgHOL 64) : ProgHOL 64 :=
  .ite (.cmp .notEqual (vv kqLf) (.const (boolW f))) hang rest

/-- The literal flags, the flush, success. -/
def tailP (C : Ctx) : ProgHOL 64 :=
  callR kdX fFlags [] (flushCode C (flushRegions false) (.return (.const 0)))

/-- The install at slot `j`. -/
def instP (C : Ctx) : Nat → ProgHOL 64
  | 0 => envAllocP C kqE (.const 8) (.seq (.store (vv kqE) (.const 0))
      (callR kdX fInstQ [.const 3, vv kqR, .const 0, vv kqE, .const 0, .const 0, vv kqE, .const 0] (tailP C)))
  | 1 => callR kdX fInstQ [.const 4, vv kqR, .const 2, .const 1, vv qX, .const 0, .const 0, .const 0] (tailP C)
  | _ => callR kdX fInstQ [.const 0, vv kqR, .const 0, .const 0, .const 0, .const 0, .const 0, .const 0] (tailP C)

/-- The pin in form `f` at the record's names (`quotAt`) and the install, at a slot that is not a recursor. -/
def restNR (C : Ctx) (j : Nat) (f : Bool) : ProgHOL 64 :=
  slotP C j f (atLpsP
  (alloc3 C kqR (vv qN) (vv kqRL) (vv kqTy)
  (envFindP C kqF (vv qN) (.ite (.cmp .notEqual (vv kqF) (.const 0)) hang (instP C j)))))

/-- A quotient recursor's major index (also its count of parameters, motives and minors before it). -/
def recMI : Nat → Nat
  | 2 => 5
  | _ => 4

/-- `quotAt` and the install at a recursor slot: the pin at the record's names (the type, then the one rule's
right-hand side and firing levels), the rule's blocks, the record. -/
def restR (C : Ctx) (j : Nat) : ProgHOL 64 :=
  offCheckP C (quotSlotP C j (atLpsP
  (callR kqUs fParamLevels [vv kqRL]
  (callR kqH fInstLPF [.const (BitVec.ofNat 64 coreWalkFuel), vv qW, vv qL, vv kqUs]
  (envAllocP C kqB (.const 8) (.seq (.store (vv kqB) (vv qU))
  (alloc1 C kqA (.const 0)
  (callR kqA ConPanqueque.T.WC.fRg [.const 0, vv kqB, .const 1, vv qL, vv kqUs, vv kqA]
  (.seq (.assign .local kqE (.load .one (.op .add [vv kqA, .const 8])))
  (envAllocP C kqC (.const 16) (envStoresP kqC [.const 1, vv kqE] 0
  (envAllocP C kqD (.const 48) (envStoresP kqD [vv qX, .const 1, .const 2, vv kqC, .const 0, vv kqH] 0
  (envAllocP C kqG (.const 16) (envStoresP kqG [.const 1, vv kqD] 0
  (alloc3 C kqR (vv qN) (vv kqRL) (vv kqTy)
  (envFindP C kqF (vv qN) (.ite (.cmp .notEqual (vv kqF) (.const 0)) hang
  (callR kdX fInstQ [.const 5, vv kqR, .const (BitVec.ofNat 64 (recMI j)), .const (BitVec.ofNat 64 (recMI j)),
    .const 0, vv kqG, .const 0, .const 0] (tailP C))))))))))))))))))))

/-- A stored constant at pin `i`'s name of tag `tg` (its cell in `kqG`), else a hang. -/
def findTagP (C : Ctx) (i tg : Nat) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local kqF (.load .one (.const (ecell C (C.PO + i)))))
  (envFindP C kqF (vv kqF) (.ite (.cmp .equal (vv kqF) (.const 0)) hang
  (.seq (.assign .local kqG (.op .sub [vv kqF, .const 1]))
  (.seq (.assign .local kqE (.load .one (vv kqG)))
  (.ite (.cmp .notEqual (vv kqE) (.const (BitVec.ofNat 64 tg))) hang rest)))))

/-- `quotStoredLifted`: the stored `Quot`'s constant value copied to the value heap (one level parameter, else a
hang), against the lifted pin; the answer in `kqLf`. -/
def storedP (C : Ctx) (rest : ProgHOL 64) : ProgHOL 64 :=
  findTagP C PIN_QUOT 3
  (.seq (.assign .local kqA (.load .one (.op .add [vv kqG, .const 16])))
  (.seq (.assign .local kqLn (.load .one (vv kqA)))
  (.ite (.cmp .notEqual (vv kqLn) (.const (BitVec.ofNat 64 1))) hang
  (.seq (.assign .local kqB (.load .one (.op .add [vv kqA, .const 8])))
  (alloc3 C kqA (.const (BitVec.ofNat 64 1)) (vv kqB) (.const 0)
  (.seq (.assign .local kdN (.load .one (.op .add [vv kqG, .const 8])))
  (.seq (.assign .local kqT2 (.load .one (.op .add [vv kqG, .const 24])))
  (alloc3 C kqQ (vv kdN) (vv kqA) (vv kqT2)
  (slotP C 0 true (atEqP kqQ rest))))))))))

/-- `quotFormOk` at a record matched in form `f`: `Quot.sound`'s form is the stored `Quot`'s. -/
def formP (C : Ctx) (j : Nat) (f : Bool) (rest : ProgHOL 64) : ProgHOL 64 :=
  match j with
  | 4 => storedP C (wantP f (pinHitP C 4 true (wantP f rest)))
  | _ => rest

/-- `quotAt` and the install at slot `j`, at a record matched in form `f`. -/
def restP (C : Ctx) (j : Nat) (f : Bool) : ProgHOL 64 :=
  match j with
  | 2 | 3 => restR C j
  | 1 => restNR C 1 false
  | _ => pinHitP C j true (wantP f (restNR C j f))

/-- The record at slot `j`, past `quotLifted`'s answer `f`. -/
def mainP (C : Ctx) (j : Nat) (f : Bool) : ProgHOL 64 :=
  pinHitP C j f (wantP true (predsP C j (formP C j f (restP C j f))))

/-- The record at slot `j`. -/
def armP (C : Ctx) (j : Nat) : ProgHOL 64 :=
  match j with
  | 0 | 4 => pinHitP C j true (.ite (vv kqLf) (mainP C j true) (mainP C j false))
  | _ => mainP C j false

/-! ## The standard and compiler-trust axioms

`checkAxiom` hands a record named by one of the five pins here (kind words `6` … `10`), past the front door.
Each arm runs the twin's environment check (`stdAxiomOk`, `trustCompilerOk`, `ofReduceAxOk`): a stored
constant at a pinned name, of the pinned kind (and counts), equal to the pinned shape (`matchesPin`, handle
equality against the pin interned by `genSCV`, the scratch tier checked off); the record equal to its pin;
then the reserved names, the install (`axiomInfo`), the literal flags, the flush. Any mismatch hangs. -/

/-- The stored constant's word `k` is `n`, else a hang. -/
def fieldP (k n : Nat) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local kqE (.load .one (.op .add [vv kqG, .const (BitVec.ofNat 64 (8 * k))])))
  (.ite (.cmp .notEqual (vv kqE) (.const (BitVec.ofNat 64 n))) hang rest)

/-- The level-parameter block at `kqA`'s one handle is the pin's (`qX`), else a hang (none: nothing). -/
def lps1P : Nat → ProgHOL 64 → ProgHOL 64
  | 0, rest => rest
  | _, rest => .seq (.assign .local kqB (.load .one (.op .add [vv kqA, .const 8])))
      (.ite (.cmp .notEqual (vv kqB) (vv qX)) hang rest)

/-- The constant value at `e` (name, level-parameter block, type at words `0`, `1`, `2`) is the pin's
(`L` level parameters), else a hang. -/
def cmpP (e : ExpHOL 64) (L : Nat) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local kdN (.load .one e))
  (.ite (.cmp .notEqual (vv kdN) (vv qN)) hang
  (.seq (.assign .local kqA (.load .one (.op .add [e, .const 8])))
  (.seq (.assign .local kqLn (.load .one (vv kqA)))
  (.ite (.cmp .notEqual (vv kqLn) (.const (BitVec.ofNat 64 L))) hang
  (lps1P L
  (.seq (.assign .local kqT2 (.load .one (.op .add [e, .const 16])))
  (.ite (.cmp .notEqual (vv kqT2) (vv qT)) hang rest)))))))

/-- The stored constant is the pin, else a hang. -/
def cmpEP (L : Nat) (rest : ProgHOL 64) : ProgHOL 64 := cmpP (.op .add [vv kqG, .const 8]) L rest

/-- The record is the pin, else a hang. -/
def cmpRP (L : Nat) (rest : ProgHOL 64) : ProgHOL 64 := cmpP (vv kdQ) L rest

/-- A standard pin interned (the scratch tier off, else a hang). -/
def pinP (C : Ctx) (cv : ConLeche.ConstantVal) (rest : ProgHOL 64) : ProgHOL 64 :=
  offCheckP C (genSCV C cv rest)

/-- A constructor pin interned: its value, then its inductive's name (`internCI`'s order). -/
def pinCtorP (C : Ctx) (cv : ConLeche.ConstantVal) (T : ConLeche.Name) (rest : ProgHOL 64) : ProgHOL 64 :=
  offCheckP C (genSCV C cv (ConPanqueque.Start.nameP C ((ConPanqueque.Start.strComps T).getD []) rest))

/-- The reserved names (a hang if the record's is one), freshness, the install, the flags, the flush. -/
def stdInstP (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local kdN (.load .one (vv kdQ)))
  (.seq (.assign .local kdL (.load .one (.const (ecell C (C.PO + pinCount + 4)))))
  (.seq (.assign .local kdLn (.load .one (vv kdL)))
  (callR kdX fRsm [vv kdN, vv kdL, .const 0, vv kdLn]
  (.ite (.cmp .notEqual (vv kdX) (.const 0)) hang
  (envFindP C kqF (vv kdN) (.ite (.cmp .notEqual (vv kqF) (.const 0)) hang
  (callR kdX fInstQ [.const 0, vv kdQ, .const 0, .const 0, .const 0, .const 0, .const 0, .const 0] (tailP C))))))))

/-- Pins `i` and `j` name different handles, else a hang. -/
def pinNeP (C : Ctx) (i j : Nat) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local kdN (.load .one (.const (ecell C (C.PO + i)))))
  (.seq (.assign .local kdL (.load .one (.const (ecell C (C.PO + j)))))
  (.ite (.cmp .equal (vv kdN) (vv kdL)) hang rest))

/-- `ofReduceAxOk` and the install at the element inductive (pin `ie`, its pinned value `ce`), the reduce
operation (pin `ir`, `cr`), the axiom's pin `ca`. -/
def ofRedP (C : Ctx) (ie : Nat) (ce : ConLeche.ConstantVal) (ir : Nat) (cr ca : ConLeche.ConstantVal) :
    ProgHOL 64 :=
  predGuard C PIN_EQ (findTagP C ie 3 (pinP C ce (cmpEP 0
  (findTagP C ir 0 (pinP C cr (cmpEP 0
  (pinP C ca (cmpRP 0 (stdInstP C)))))))))

/-- The standard axiom arm `k`: `propext`, `Classical.choice`, `Lean.trustCompiler`, `Lean.ofReduceNat`,
`Lean.ofReduceBool`. -/
def stdP (C : Ctx) : Nat → ProgHOL 64
  | 0 => predGuard C PIN_EQ
      (findTagP C PIN_IFF 3 (pinP C ConLeche.iffA.toConstantVal (cmpEP 0
      (findTagP C PIN_IFF_INTRO 4 (fieldP 4 2 (fieldP 5 2 (pinCtorP C ConLeche.iffIntroA.toConstantVal ConLeche.iffName (cmpEP 0
      (findTagP C PIN_IFF_REC 5 (fieldP 4 4 (fieldP 5 4 (pinP C ConLeche.iffRecA.toConstantVal (cmpEP 1
      (pinP C ConLeche.propextA (cmpRP 0 (stdInstP C))))))))))))))))
  | 1 => findTagP C PIN_NONEMPTY 3 (pinP C ConLeche.nonemptyA.toConstantVal (cmpEP 1
      (findTagP C PIN_NONEMPTY_INTRO 4 (fieldP 4 1 (fieldP 5 1 (pinCtorP C ConLeche.nonemptyIntroA.toConstantVal ConLeche.nonemptyName (cmpEP 1
      (findTagP C PIN_NONEMPTY_REC 5 (fieldP 4 3 (fieldP 5 3 (pinP C ConLeche.nonemptyRecA.toConstantVal (cmpEP 1
      (pinP C ConLeche.choiceA (cmpRP 1 (stdInstP C)))))))))))))))
  | 2 => findTagP C PIN_TRUE 3 (pinP C ConLeche.trueCvA (cmpEP 0
      (findTagP C PIN_TRUE_INTRO 4 (fieldP 4 0 (fieldP 5 0 (pinP C ConLeche.trueIntroCvA (cmpEP 0
      (pinP C ConLeche.trustCompilerA (cmpRP 0 (stdInstP C))))))))))
  | 3 => ofRedP C PIN_NAT ConLeche.natA.toConstantVal PIN_REDUCE_NAT ConLeche.reduceNatCvA ConLeche.ofReduceNatA
  | _ => pinNeP C PIN_REDUCE_BOOL PIN_REDUCE_NAT
      (ofRedP C PIN_BOOL ConLeche.boolCvA PIN_REDUCE_BOOL ConLeche.reduceBoolCvA ConLeche.ofReduceBoolA)

/-- `checkDecl` at a quotient record (its constant value at `kdQ`, its kind's number in `kdV`). -/
def kqBody (C : Ctx) : ProgHOL 64 := prologue kqLocals
  (.ite (.cmp .equal (vv kdV) (.const 1)) (armP C 0)
  (.ite (.cmp .equal (vv kdV) (.const 2)) (armP C 1)
  (.ite (.cmp .equal (vv kdV) (.const 5)) (armP C 4)
  (.ite (.cmp .equal (vv kdV) (.const 3)) (armP C 2)
  (.ite (.cmp .equal (vv kdV) (.const 4)) (armP C 3)
  (.ite (.cmp .equal (vv kdV) (.const 6)) (stdP C 0)
  (.ite (.cmp .equal (vv kdV) (.const 7)) (stdP C 1)
  (.ite (.cmp .equal (vv kdV) (.const 8)) (stdP C 2)
  (.ite (.cmp .equal (vv kdV) (.const 9)) (stdP C 3)
  (.ite (.cmp .equal (vv kdV) (.const 10)) (stdP C 4) hang))))))))))

/-- A quotient kind's number. -/
def qkN : ConLeche.QuotKind → Nat
  | .type => 1 | .ctor => 2 | .lift => 3 | .ind => 4 | .sound => 5

section
variable {σ : Type}

theorem specR_okImp {α : Type} {P : PState σ → Prop} {c : ProgHOL 64} {s : AState} {m m' : AM α}
    {R : α → BitVec 64 → AState → PState σ → Prop} (e : ∀ a s', m' s = .ok (a, s') → m s = .ok (a, s'))
    (h : SpecR P c s m' R) : SpecR P c s m R := by
  intro t ht
  rcases h t ht with hs | ⟨w, hr, a, s', hm, hq⟩
  · exact Or.inl hs
  · exact Or.inr ⟨w, hr, a, s', e a s' hm, hq⟩

theorem denoteNList_of_get {ns : NStore} : ∀ (hs : List NIdx) (ks : List ConLeche.Name)
    (hkl : ks.length = hs.length), (∀ j (hj : j < hs.length), denoteN ns hs[j] = some (ks[j]'(by omega))) →
    Frontend.denoteNList ns hs = some ks
  | [], [], _, _ => rfl
  | [], _ :: _, hkl, _ => by simp at hkl
  | _ :: _, [], hkl, _ => by simp at hkl
  | h :: hs, k :: ks, hkl, hg => by
    have h0 := hg 0 (by simp)
    have ih := denoteNList_of_get hs ks (by simpa using hkl) (fun j hj => by have := hg (j + 1) (by simpa using hj); simpa only [List.getElem_cons_succ] using this)
    simp only [List.getElem_cons_zero] at h0
    simp [Frontend.denoteNList, h0, ih]

/-- `checkDecl` at a quotient record, at a state holding the pinned names: the `String` gates read one name. -/
theorem checkDecl_quot {C : Ctx} (hok : CtxOK C) (mode : ConLeche.CheckMode) (pins : List INatOpPinSet) (fe : IFEnv)
    (k : ConLeche.QuotKind) (cv : IConstantVal) (s : AState) (hp : s.pins = C.pins) :
    checkDecl mode pins fe (.quotDecl k cv) s =
      (checkQuotRecord fe k cv >>= fun fe₂ =>
        (strGateAfter fe₂ (.quotDecl k cv) >>= fun _ => flushCaches >>= fun _ => pure fe₂)) s := by
  have h0 : strGateBefore mode pins fe (.quotDecl k cv) s = .ok ((), s) := by
    have h := pinAt_run hok hp PIN_STRING (by decide)
    simp [strGateBefore, declStoresString, pinString, bind, StateT.bind, Except.bind, h, pure, StateT.pure, Except.pure]
  have e : checkDecl mode pins fe (.quotDecl k cv) = (strGateBefore mode pins fe (.quotDecl k cv) >>= fun _ =>
      checkQuotRecord fe k cv >>= fun fe₂ =>
        (strGateAfter fe₂ (.quotDecl k cv) >>= fun _ => flushCaches >>= fun _ => pure fe₂)) := by
    simp [checkDecl, checkDeclKind, basisNamesOk]
  rw [e]
  simp [bind, StateT.bind, Except.bind, h0]

theorem strAfter_quot {C : Ctx} (hok : CtxOK C) (fe : IFEnv) (k : ConLeche.QuotKind) (cv : IConstantVal) {s : AState}
    (hp : s.pins = C.pins) : strGateAfter fe (.quotDecl k cv) s = .ok ((), s) := by
  have h := pinAt_run hok hp PIN_STRING (by decide)
  simp [strGateAfter, declStoresString, pinString, bind, StateT.bind, Except.bind, h, pure, StateT.pure, Except.pure]

theorem kq_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ kqLocals → (ctxEnv C ++ kdParams.zip vals).get x = none :=
  Knot.params_none C kqLocals kdParams vals (by decide) (by decide)

end

end ConPanqueque.T.Quot
