import ConPanqueque.T.Quot.StdSpec
import ConPanqueque.T.Decl.StepKd

/-!
# An opaque record, with the reduce-operation gate

`checkDecl` at an `opaque`: the front door, the value check, then con-ron's `checkReducePin` at
`Lean.reduceNat`/`Lean.reduceBool` (pins 42, 43; every other name passes the environment through), the
install, the flags, the flush and the reserved names.

The gate (`rpmBody`, `reducePinAt`): the record is the pinned reduce constant (`reduceStoredOk` at the
environment with the opaque, which finds the record itself), then at the environment without it (`feBack`,
as the division gate): the element inductive stored at its pin (`reduceElemOk`), the pinned identity
`fun x => x` interned and its syntactic guards (`reducePinGuard`: loose bound variables, free variables,
level parameters, resolving constants), the value against the pin (`isDefEqCore` at depth 0), and the
identity certificate `value x ≡ x` with `x` the free variable `0` at the element type (depth 1).  Any failed
check hangs.  The pieces are the standard-axiom arms' (`findTagP`, `pinP`, `cmpRP`, `cmpEP`), the literal
interner `genE`, the value guards' procedures and the knot's `defeq`.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Decl

set_option autoImplicit false

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.WC
open ConPanqueque.T.Quot ConPanqueque.T.Lit ConPanqueque.Logic.PlainIntern
open ConPanqueque.V.Enc

/-! ## The code -/

/-- `reducePinGuard` and the rest of `checkReducePinPre` past the element guard: the pin `pe` interned (twice,
as the twin reads it twice), the four guards on it, the value against it, the identity certificate at the
element pin `ie`. -/
def rpTailP (C : Ctx) (ie : Nat) (pe : ConLeche.Expr) : ProgHOL 64 :=
  offCheckP C (genE C 0 pe
  (.seq (.assign .local kqR (vv (ge 0)))
  (callR kqH ExM.fLBB [.const (BitVec.ofNat 64 coreWalkFuel), .const 0, vv kqR]
  (.ite (.cmp .equal (vv kqH) (.const 0)) hang
  (callR kqH ExM.fHasFvar [.const (BitVec.ofNat 64 coreWalkFuel), vv kqR]
  (.ite (.cmp .notEqual (vv kqH) (.const 0)) hang
  (.seq (.assign .local kqA (.load .one (.op .add [vv kdQ, .const 8])))
  (callR kqH fAt [vv kqR, vv kqA, .const 0]
  (.ite (.cmp .equal (vv kqH) (.const 0)) hang
  (callR kqH fCrff [vv kqR]
  (.ite (.cmp .equal (vv kqH) (.const 0)) hang
  (offCheckP C (genE C 0 pe
  (.seq (.assign .local kqR (vv (ge 0)))
  (callR kqH fD [.const (BitVec.ofNat 64 checkFuel), .const 0, vv kdV, vv kqR]
  (.ite (.cmp .equal (vv kqH) (.const 0)) hang
  (ldPin C kqD ie
  (.seq (.assign .local kqE (.load .one (.const (ecell C (C.PO + pinCount + 0)))))
  (callR kqC fInternConst [vv kqD, vv kqE]
  (callR kqC fInternFVar [vv kqC, .const 0]
  (callR kqD fInternApp [vv kdV, vv kqC]
  (callR kqH fD [.const (BitVec.ofNat 64 checkFuel), .const 1, vv kqD, vv kqC]
  (.ite (.cmp .equal (vv kqH) (.const 0)) hang
  (.return (.const 0)))))))))))))))))))))))))

/-- One reduce operation's gate: the record is the pinned constant `cr`, the element inductive (pin `ie`) is
stored as `ce`, then the tail at the pin `pe`. -/
def rpArmP (C : Ctx) (ie : Nat) (ce cr : ConLeche.ConstantVal) (pe : ConLeche.Expr) : ProgHOL 64 :=
  pinP C cr (cmpRP 0 (findTagP C ie 3 (pinP C ce (cmpEP 0 (rpTailP C ie pe)))))

/-- **The reduce-operation gate at an opaque** (its constant value at `kdQ`, value `kdV`). -/
def rpmBody (C : Ctx) : ProgHOL 64 := prologue kqLocals
  (.seq (.assign .local kdN (.load .one (vv kdQ)))
  (callR kdX fPim [vv kdN, .const 42, .const 44]
  (.ite (.cmp .equal (vv kdX) (.const 0)) (.return (.const 0))
  (ldPin C kdL PIN_REDUCE_NAT
  (.ite (.cmp .equal (vv kdN) (vv kdL))
    (rpArmP C PIN_NAT ConLeche.natA.toConstantVal ConLeche.reduceNatCvA ConLeche.reduceNatDeclPin)
    (rpArmP C PIN_BOOL ConLeche.boolCvA ConLeche.reduceBoolCvA ConLeche.reduceBoolDeclPin))))))

/-- The gate's code. -/
structure RpCodes (mode : ConLeche.CheckMode) (C : Ctx) : Prop where
  q : QCodes mode C
  fv : C.code.lookup fInternFVar = some ([(lEty, .one), (lIw, .one)], fvarBody, .one)
  self : C.code.lookup fRpm = some (kdParams.map (fun p => (p, ShapeHOL.one)), rpmBody C, .one)

/-! ## The twin, regrouped -/

/-- `checkReducePinPre` past the element guard. -/
def rpTail (mode : ConLeche.CheckMode) (fe : IFEnv) (c : NIdx) (value : EIdx) : AM Unit := do
  if ← reducePinGuard fe c then do
    let valA := value
    let pinA ← reduceDeclPin c
    let okPin ← isDefEqCore mode fe checkFuel 0 valA pinA
    if okPin then do
      let x ← reduceCertVar c
      let ax ← internE (.app valA x)
      let ok ← isDefEqCore mode fe checkFuel 1 ax x
      if ok then pure ()
      else fail (.internal
        "pinned compiler-trust opaque is not the identity")
    else fail (.notImplemented
      "unsupported compiler-trust opaque spelling")
  else fail (.notImplemented
    "unsupported compiler-trust opaque spelling (pin ground constants absent)")

theorem checkReducePinPre_eq (mode : ConLeche.CheckMode) (fe : IFEnv) (c : NIdx) (value : EIdx) :
    checkReducePinPre mode fe c value = (do
      if ← reduceElemOk fe c then rpTail mode fe c value
      else fail (.notImplemented "unsupported compiler-trust opaque declaration")) := rfl

theorem internExpr_of_plain {e : ConLeche.Expr} {s s' : AState} {r : EIdx} (ho : InternRerun.Off s.store)
    (h : plainE e s = .ok (r, s')) : ConRon.Arena.internExpr e s = .ok (r, s') := by
  obtain ⟨m', e', -⟩ := internExprGo_plain e ∅ s r s' ho (memoOK_empty s) h
  simp [ConRon.Arena.internExpr, ConRon.Arena.Frontend.internExpr, bind, StateT.bind, Except.bind, pure,
    StateT.pure, Except.pure, e']

section
variable {σ : Type}

/-- A twin step that runs as another at this state. -/
theorem specR_runEq {α β : Type} {P : PState σ → Prop} {c : ProgHOL 64} {s : AState} {m m' : AM α}
    {k : α → AM β} {R : β → BitVec 64 → AState → PState σ → Prop} (h : m s = m' s)
    (hs : SpecR P c s (m' >>= k) R) : SpecR P c s (m >>= k) R :=
  specR_congr (by simp only [bind, StateT.bind, h]) hs

/-- **A literal interned**: at this state the step interns `pe`, which (the scratch tiers off) is the plain
walk. -/
theorem specR_litE {β : Type} {P : PState σ → Prop} {c : ProgHOL 64} {s : AState} {m : AM EIdx}
    {k : EIdx → AM β} {R : β → BitVec 64 → AState → PState σ → Prop} (pe : ConLeche.Expr)
    (h : m s = ConRon.Arena.internExpr pe s) (ho : InternRerun.Off s.store)
    (hs : SpecR P c s (plainE pe >>= k) R) : SpecR P c s (m >>= k) R := by
  refine specR_runEq h (Quot.specR_okImp (fun a s' hr => ?_) hs)
  obtain ⟨r, s1, h1, h2⟩ := AM.bind_ok hr
  exact bind_ok_of (internExpr_of_plain ho h1) h2

/-- A Boolean answer: `0` hangs. -/
theorem specR_hangF {α : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (x : MlS) (b : Bool)
    (ha : Γ.get x = some (boolW b)) (hk : b = true → SpecR (Inv C s Γ M D) rest s m R) :
    SpecR (Inv C s Γ M D) (.ite (.cmp .equal (vv x) (.const 0)) hang rest) s m R := by
  cases b
  · exact specR_ifI _ 1 (by simp [sev, sev_vv, ha, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
  · exact specR_ifI _ 0 (by simp [sev, sev_vv, ha, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun h => absurd rfl h) (fun _ => hk rfl)

/-- A Boolean answer: `1` hangs. -/
theorem specR_hangT {α : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (x : MlS) (b : Bool)
    (ha : Γ.get x = some (boolW b)) (hk : b = false → SpecR (Inv C s Γ M D) rest s m R) :
    SpecR (Inv C s Γ M D) (.ite (.cmp .notEqual (vv x) (.const 0)) hang rest) s m R := by
  cases b
  · exact specR_ifI _ 0 (by simp [sev, sev_vv, ha, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun h => absurd rfl h) (fun _ => hk rfl)
  · exact specR_ifI _ 1 (by simp [sev, sev_vv, ha, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => specR_hangI) (fun h => absurd h (by decide))

theorem kq_mem {x : MlS} (h : x ∈ kqLocals) : x ∈ ctxLocals ++ kqLocals := List.mem_append_right _ h

theorem agree0 {Γ Γ' : Env} (h : AgreeL Γ Γ' 0) {y : MlS} (hy : ∀ c j, y ≠ gv c j) (h1 : y ≠ ConPanqueque.Start.vPn)
    (h2 : y ≠ ConPanqueque.Start.vKa) : Γ'.get y = Γ.get y := h y (fun c j _ => hy c j) h1 h2

theorem ngv_kdQ : ∀ c j, kdQ ≠ gv c j := fun c j e => gv_ne_of (m := kdQ) (by simp [kdQ, ofString]) e.symm
theorem ngv_kdV : ∀ c j, kdV ≠ gv c j := fun c j e => gv_ne_of (m := kdV) (by simp [kdV, ofString]) e.symm
theorem ngv_lKb : ∀ c j, lKb ≠ gv c j := fun c j e => gv_ne_of (m := lKb) (by simp [lKb, ofString]) e.symm

/-- Into the context at the environment `fe` (it answers as `C`'s). -/
theorem specR_toFe {α : Type} {C : Ctx} {fe : IFEnv} (hf : ∀ n, fe.find? n = C.fe.find? n)
    (ht : ∀ n, fe.findTable? n = C.fe.findTable? n) (hlit : litW fe = litW C.fe) {H : List (BitVec 64)}
    {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {c : ProgHOL 64} {m : AM α}
    {R : α → BitVec 64 → AState → PState σ → Prop}
    (h : SpecR (Inv (ctxH (ctxFe C fe) H) s Γ M D) c s m R) : SpecR (Inv (ctxH C H) s Γ M D) c s m R :=
  fun t ht' => h t ⟨sr_fe ht'.sr hlit (envDen_congr hf ht ht'.sr.envd), ht'.env, ht'.mem, ht'.decl⟩

/-- Back from the context at the environment `fe`. -/
theorem specR_ofFe {α : Type} {C : Ctx} {fe : IFEnv} (hf : ∀ n, fe.find? n = C.fe.find? n)
    (ht : ∀ n, fe.findTable? n = C.fe.findTable? n) (hlit : litW fe = litW C.fe) {H : List (BitVec 64)}
    {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {c : ProgHOL 64} {m : AM α}
    {R : α → BitVec 64 → AState → PState σ → Prop}
    (h : SpecR (Inv (ctxH C H) s Γ M D) c s m R) : SpecR (Inv (ctxH (ctxFe C fe) H) s Γ M D) c s m R :=
  fun t ht' => h t ⟨sr_fe (fe := C.fe) ht'.sr hlit.symm
    (envDen_congr (fun n => (hf n).symm) (fun n => (ht n).symm) ht'.sr.envd), ht'.env, ht'.mem, ht'.decl⟩

theorem keep_q4 {Γ Γ' : Env} (ha : AgreeQ ((ocD, 0) :: (ocC, 0) :: (ocB, 0) :: (ocA, 0) :: Γ) Γ') :
    ∀ y, y = kdQ ∨ y = kdV ∨ y = lKb ∨ y = kqG → Γ'.get y = Γ.get y := by
  intro y hy
  have hg : ∀ c j, y ≠ gv c j := by
    rcases hy with rfl | rfl | rfl | rfl
    · exact fun c j e => gv_ne_of (m := kdQ) (by simp [kdQ, ofString]) e.symm
    · exact fun c j e => gv_ne_of (m := kdV) (by simp [kdV, ofString]) e.symm
    · exact fun c j e => gv_ne_of (m := lKb) (by simp [lKb, ofString]) e.symm
    · exact fun c j e => gv_ne_of (m := kqG) (by simp [kqG, ofString]) e.symm
  rw [ha y hg (by rcases hy with rfl | rfl | rfl | rfl <;> decide) (by rcases hy with rfl | rfl | rfl | rfl <;> decide)
    (by rcases hy with rfl | rfl | rfl | rfl <;> decide) (by rcases hy with rfl | rfl | rfl | rfl <;> decide)
    (by rcases hy with rfl | rfl | rfl | rfl <;> decide) (by rcases hy with rfl | rfl | rfl | rfl <;> decide)
    (by rcases hy with rfl | rfl | rfl | rfl <;> decide) (by rcases hy with rfl | rfl | rfl | rfl <;> decide)]
  rw [Env.get_cons, ite_eq_right (by rcases hy with rfl | rfl | rfl | rfl <;> decide), Env.get_cons,
    ite_eq_right (by rcases hy with rfl | rfl | rfl | rfl <;> decide), Env.get_cons,
    ite_eq_right (by rcases hy with rfl | rfl | rfl | rfl <;> decide), Env.get_cons,
    ite_eq_right (by rcases hy with rfl | rfl | rfl | rfl <;> decide)]

/-- `specR_pinI`, keeping the value local too. -/
theorem specR_pinI4 (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} {D : List MlS} (G : GenEnv C D 12)
    (hq : ∀ x ∈ [Quot.qN, Quot.qL, Quot.qT, Quot.qU, Quot.qX, Quot.qW], x ∈ D) (hoc : ocA ∈ D ∧ ocB ∈ D ∧ ocC ∈ D ∧ ocD ∈ D)
    (cv : ConLeche.ConstantVal) (hcv : CVLit 0 12 cv) (hl : cv.levelParams.length ≤ 1)
    (H0 : List (BitVec 64)) (rest : ProgHOL 64) (Γ : Env) (M : Mem) (s : AState)
    {β : Type} {k : IConstantVal → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (hk : ∀ r s' Γ' H', H0 <+: H' → (∀ y, y = kdQ ∨ y = kdV ∨ y = lKb ∨ y = kqG → Γ'.get y = Γ.get y) →
      plainCV cv s = .ok (r, s') → PinS Γ' r → r.levelParams.length = cv.levelParams.length →
      SpecR (Inv (ctxH C H') s' Γ' [] D) rest s' (k r) R) :
    SpecR (Inv (ctxH C H0) s Γ M D) (pinP C cv rest) s (ConRon.Arena.internCV cv >>= k) R := by
  unfold pinP
  refine specR_offCheckI hoc (fun ho => ?_)
  refine Quot.specR_okImp (m' := plainCV cv >>= k) (fun a s' h => ?_) ?_
  · obtain ⟨r, s1, h1, h2⟩ := AM.bind_ok h
    exact bind_ok_of (internCV_of_plain ho h1) h2
  exact genSCV_spec ra G hq cv hcv hl H0 rest _ M s (fun r s' Γ' H' hp ag hr hP hlr =>
    hk r s' Γ' H' hp (keep_q4 ag) hr hP hlr)

/-- `specR_pinCII`, keeping the value local too. -/
theorem specR_pinCII4 (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} {D : List MlS} (G : GenEnv C D 12)
    (hq : ∀ x ∈ [Quot.qN, Quot.qL, Quot.qT, Quot.qU, Quot.qX, Quot.qW], x ∈ D) (hoc : ocA ∈ D ∧ ocB ∈ D ∧ ocC ∈ D ∧ ocD ∈ D)
    (ci : ConLeche.ConstantInfo) (f : IConstantVal → IConstantInfo)
    (hf : ∀ s r s', plainCV ci.toConstantVal s = .ok (r, s') → plainCI ci s = .ok (f r, s'))
    (hcv : CVLit 0 12 ci.toConstantVal) (hl : ci.toConstantVal.levelParams.length ≤ 1)
    (H0 : List (BitVec 64)) (rest : ProgHOL 64) (Γ : Env) (M : Mem) (s : AState)
    {β : Type} {k : IConstantInfo → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (hk : ∀ r s' Γ' H', H0 <+: H' → (∀ y, y = kdQ ∨ y = kdV ∨ y = lKb ∨ y = kqG → Γ'.get y = Γ.get y) →
      plainCV ci.toConstantVal s = .ok (r, s') → PinS Γ' r →
      r.levelParams.length = ci.toConstantVal.levelParams.length →
      SpecR (Inv (ctxH C H') s' Γ' [] D) rest s' (k (f r)) R) :
    SpecR (Inv (ctxH C H0) s Γ M D) (pinP C ci.toConstantVal rest) s (ConRon.Arena.internCI ci >>= k) R := by
  unfold pinP
  refine specR_offCheckI hoc (fun ho => ?_)
  refine Quot.specR_okImp (m' := plainCV ci.toConstantVal >>= fun r => k (f r)) (fun a s' h => ?_) ?_
  · obtain ⟨r, s1, h1, h2⟩ := AM.bind_ok h
    exact bind_ok_of (internCI_of_plain ho (hf s r s1 h1)) h2
  exact genSCV_spec ra G hq _ hcv hl H0 rest _ M s (fun r s' Γ' H' hp ag hr hP hlr =>
    hk r s' Γ' H' hp (keep_q4 ag) hr hP hlr)

set_option maxHeartbeats 8000000 in
/-- **`checkReducePinPre` past the element guard**, at the environment without the opaque (`feBack`). -/
theorem rpTail_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (C : Ctx)
    (hok : CtxOK C) (hc : RpCodes mode C) (hs : C.side = false) (hf : ConPanqueque.Front.FrontOK C)
    (hA : denoteN C.St.ns default = some .anonymous)
    (ci : IConstantInfo) (c : NIdx) (v : EIdx) (q ol ie : Nat) (hie : ie < pinCount) (pe : ConLeche.Expr)
    (hpe : ExprOK pe) (hpd : edepth pe ≤ 12)
    (hdp : ∀ s : AState, s.pins = C.pins → reduceDeclPin c s = ConRon.Arena.internExpr pe s)
    (hct : ∀ s : AState, s.pins = C.pins →
      reduceCertVar c s = (pinAt ie >>= fun n => constE n >>= fun t => internE (.fvar 0 t)) s)
    (hl : C.H[q + 1]? = some (cellA C ol)) (hb : BlkAt C.H ol (([] : List NIdx).map Enc.idxW))
    (H1 : List (BitVec 64)) (hp1 : C.H <+: H1) (s : AState) (Γ : Env)
    (g1 : Γ.get kdQ = some (cellA C q)) (g2 : Γ.get kdV = some (Enc.idxW v)) (g3 : Γ.get lKb = some C.KB) :
    SpecR (σ := σ) (Inv (ctxH C H1) s Γ [] (ctxLocals ++ kqLocals)) (rpTailP C ie pe) s
      (rpTail mode (feBack C.fe ci) c v >>= fun _ => pure (feBack C.fe ci)) (PostNP C) := by
  have hF := feBack_find C.fe ci
  have hT := feBack_findTable C.fe ci
  have hlit : litW (feBack C.fe ci) = litW C.fe := rfl
  have hokB : CtxOK (ctxFe C (feBack C.fe ci)) := ctxOK_fe hok hF hT
  have hcB : RpCodes mode (ctxFe C (feBack C.fe ci)) := by rw [← fe_setBase (feBack_base C.fe ci)]; ctx_tr hc
  have G := genEnv_kq hok hf hA hc.q.e
  have SD := stdD
  unfold rpTailP rpTail reducePinGuard
  simp only [bind_assoc]
  -- the pin, interned
  refine specR_offCheckI SD.o (fun ho => ?_)
  refine specR_atEntry fun t0 ht0 => ?_
  refine specR_litE pe (hdp s ht0.sr.pins) ho ?_
  refine genE_spec ra C hok hf hA hc.q.e (ctxLocals ++ kqLocals) G.hPn G.hKa 12 G.hD pe 0 H1 _ _ [] s hpe
    (by omega) (fun p s1 Γ1 H2 hp2 ag1 hge1 hr1 => ?_)
  have hq1 : Γ1.get kdQ = some (cellA C q) := by
    rw [agree0 ag1 ngv_kdQ (by decide) (by decide)]; simp +decide [Env.get_cons, g1]
  have hv1 : Γ1.get kdV = some (Enc.idxW v) := by
    rw [agree0 ag1 ngv_kdV (by decide) (by decide)]; simp +decide [Env.get_cons, g2]
  have hk1 : Γ1.get lKb = some C.KB := by
    rw [agree0 ag1 ngv_lKb (by decide) (by decide)]; simp +decide [Env.get_cons, g3]
  have hp12 : C.H <+: H2 := hp1.trans hp2
  refine specR_assignI kqR (vv (ge 0)) (Enc.idxW p) (kq_mem (by simp [kqLocals])) (by simp [sev, vv, hge1]) ?_
  -- the loose bound variables
  refine specR_callNIH (C := ctxH C H2) kqH ExM.fLBB [pFu, ExM.pKb, pH]
    [.const (BitVec.ofNat 64 coreWalkFuel), .const 0, vv kqR] ExM.lbbBody
    [BitVec.ofNat 64 coreWalkFuel, BitVec.ofNat 64 0, Enc.idxW p] (by decide) rfl (kq_mem (by simp [kqLocals]))
    hc.q.d.lbb ⟨rfl, rfl, (by simp +decide [sev, vv, Env.get_cons]), trivial⟩ (ExM.PostB (ctxH C H2))
    (fun b w _ H' => H' = H2 ∧ w = boolW b)
    (fun b w s' st ⟨hw, hsr⟩ => ⟨H2, List.prefix_refl _, ⟨rfl, by rw [hw]; cases b <;> rfl⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [pFu, ExM.pKb, pH] _ rfl hlk)
      (ExM.lbb_spec (ctxH C H2) (ctxOK_H hok _) (by ctx_tr hc.q.d.cB) hc.q.d.bvb s1 coreWalkFuel 0 p
        CV.coreWalkFuel_lt (by decide)))
    (fun b w s3 H3 hp3 ⟨eH3, hw⟩ => ?_)
  subst hw; subst H3
  refine specR_hangF kqH b (by simp) (fun hb1 => ?_)
  subst hb1
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, bind_assoc]
  -- the free variables
  refine specR_callNIH (C := ctxH C H2) kqH ExM.fHasFvar [pFu, pH]
    [.const (BitVec.ofNat 64 coreWalkFuel), vv kqR] ExM.hasFvarBody
    [BitVec.ofNat 64 coreWalkFuel, Enc.idxW p] (by decide) rfl (kq_mem (by simp [kqLocals])) hc.q.d.hf
    ⟨rfl, (by simp +decide [sev, vv, Env.get_cons]), trivial⟩ (ExM.PostB (ctxH C H2))
    (fun b w _ H' => H' = H2 ∧ w = boolW b)
    (fun b w s' st ⟨hw, hsr⟩ => ⟨H2, List.prefix_refl _, ⟨rfl, by rw [hw]; cases b <;> rfl⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [pFu, pH] _ rfl hlk)
      (ExM.hasFvar_spec (ctxH C H2) (ctxOK_H hok _) (by ctx_tr hc.q.d.cF) hc.q.d.fvb s3 coreWalkFuel p
        CV.coreWalkFuel_lt))
    (fun b w s4 H4 hp4 ⟨eH4, hw⟩ => ?_)
  subst hw; subst H4
  refine specR_hangT kqH b (by simp) (fun hb2 => ?_)
  subst hb2
  simp only [Bool.false_eq_true, ite_false, bind_assoc]
  -- the level parameters (none: the record's own block, empty)
  refine UD.specR_heapLoadI' (C := ctxH C H2) kqA _ (q + 1) _ (get_prefix hl hp12) (kq_mem (by simp [kqLocals]))
    (by simp +decide [sev, vv, Env.get_cons, hq1]; exact cellA_add8 C q) ?_
  refine specR_atEntry fun t4 ht4 => ?_
  have hLp : LpsAt (ctxH C H2) s4 ol [] [] := ⟨blkAt_mono hb hp12, rfl, fun j hj => absurd hj (by simp), by decide⟩
  refine specR_callNIH (C := ctxH C H2) kqH fAt atParams [vv kqR, vv kqA, .const 0] atBody
    [Enc.idxW p, cellA C ol, BitVec.ofNat 64 ([] : List NIdx).length] (by decide) rfl (kq_mem (by simp [kqLocals]))
    hc.q.d.atc ⟨(by simp +decide [sev, vv, Env.get_cons]), (by simp +decide [sev, vv, Env.get_cons]), rfl, trivial⟩
    (PostB (ctxH C H2)) (fun b w _ _ => w = boolW b)
    (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu atParams _ rfl hlk)
      (at_spec (ctxH C H2) (ctxOK_H hok _) (by ctx_tr hc.q.d.al) s4 p hLp))
    (fun b w s5 H5 hp5 hw => ?_)
  subst hw
  refine specR_hangF kqH b (by simp) (fun hb3 => ?_)
  subst hb3
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  have hp25 : C.H <+: H5 := hp12.trans hp5
  -- the constants resolve, at the environment without the opaque
  refine specR_toFe hF hT hlit ?_
  refine specR_callCB (C := ctxH (ctxFe C (feBack C.fe ci)) H5) kqH fCrff [crffE] [vv kqR] crffBody [Enc.idxW p]
    (by decide) rfl (kq_mem (by simp [kqLocals])) hcB.q.d.crff ⟨(by simp +decide [sev, vv, Env.get_cons]), trivial⟩
    (fun u hu hlk => Knot.specR_of_pre u (pre_of_lookups hu [crffE] _ rfl (fun i hi => hlk i hi (by simpa using hi)))
      (crff_spec (ctxH (ctxFe C (feBack C.fe ci)) H5) (ctxOK_H hokB _) (by ctx_tr hcB.q.d.crf) s5 p))
    (fun b s6 H6 hp6 _ => ?_)
  refine specR_ofFe hF hT hlit ?_
  refine specR_hangF kqH b (by simp) (fun hb4 => ?_)
  subst hb4
  simp only [ite_true, bind_assoc]
  have hp26 : C.H <+: H6 := hp25.trans hp6
  -- the pin, interned again
  refine specR_offCheckI SD.o (fun ho2 => ?_)
  refine specR_atEntry fun t6 ht6 => ?_
  refine specR_litE pe (hdp s6 ht6.sr.pins) ho2 ?_
  refine genE_spec ra C hok hf hA hc.q.e (ctxLocals ++ kqLocals) G.hPn G.hKa 12 G.hD pe 0 H6 _ _ [] s6 hpe
    (by omega) (fun p2 s7 Γ7 H7 hp7 ag7 hge7 hr7 => ?_)
  have hv7 : Γ7.get kdV = some (Enc.idxW v) := by
    rw [agree0 ag7 ngv_kdV (by decide) (by decide)]; simp +decide [Env.get_cons, hv1]
  refine specR_assignI kqR (vv (ge 0)) (Enc.idxW p2) (kq_mem (by simp [kqLocals])) (by simp [sev, vv, hge7]) ?_
  -- the value against the pin
  refine specR_toFe hF hT hlit ?_
  have hk7 := kcodes_H hcB.q.d.k H7
  refine specR_callCB (C := ctxH (ctxFe C (feBack C.fe ci)) H7) kqH fD dParams
    [.const (BitVec.ofNat 64 checkFuel), .const 0, vv kdV, vv kqR] (dE (ctxH (ctxFe C (feBack C.fe ci)) H7))
    [BitVec.ofNat 64 checkFuel, BitVec.ofNat 64 0, Enc.idxW v, Enc.idxW p2] (by decide) rfl
    (kq_mem (by simp [kqLocals])) hk7.ed
    ⟨rfl, rfl, by simp +decide [sev, vv, Env.get_cons, hv7], by simp +decide [sev, vv, Env.get_cons], trivial⟩
    (Comp.defeqTop ra mode (ctxOK_H hokB H7) hk7 (allCodes_H hcB.q.d.ac H7) hs s7 0 (by decide) v p2)
    (fun d s8 H8 hp8 _ => ?_)
  refine specR_ofFe hF hT hlit ?_
  refine specR_hangF kqH d (by simp) (fun hd => ?_)
  subst hd
  simp only [ite_true, bind_assoc]
  -- the identity certificate's variable
  have hok8 := ctxOK_H hok H8
  refine specR_atEntry fun t8 ht8 => ?_
  refine specR_runEq (hct s8 ht8.sr.pins) ?_
  simp only [bind_assoc]
  refine specR_pinAtI' hok8 ie hie kqD (kq_mem (by simp [kqLocals])) ?_
  unfold constE emptyLevels
  simp only [bind_assoc]
  refine specR_pinXI hok8 pinEmptyLevels 0 C.pins.emptyLevels _ (fun s hp => pinEmptyLevels_run hok8 hp)
    (pin_emptyLevels_cell hok8) kqE (kq_mem (by simp [kqLocals])) ?_
  refine ILP.callE_spec kqC fInternConst [lEn, lEus] [vv kqD, vv kqE] constBody
    [Enc.idxW C.pins.names[ie]!, Enc.idxW C.pins.emptyLevels] (by decide) rfl (kq_mem (by simp [kqLocals]))
    hc.q.e.const ⟨by simp +decide [sev, vv, Env.get_cons]; rfl, by simp +decide [sev, vv, Env.get_cons]; rfl, trivial⟩
    (const_body_spec ra (ctxH C H8) hok8 s8 _ _) (fun x0 s9 => ?_)
  refine ILP.callE_spec kqC fInternFVar [lEty, lIw] [vv kqC, .const 0] fvarBody
    [Enc.idxW x0, (UInt64.ofNat 0).toBitVec] (by decide) rfl (kq_mem (by simp [kqLocals])) hc.fv
    ⟨by simp +decide [sev, vv, Env.get_cons], rfl, trivial⟩
    (fvar_body_spec ra (ctxH C H8) hok8 s9 0 x0 (by decide)) (fun x s10 => ?_)
  refine ILP.callE_spec kqD fInternApp [lEf, lEa] [vv kdV, vv kqC] internAppBody [Enc.idxW v, Enc.idxW x]
    (by decide) rfl (kq_mem (by simp [kqLocals])) hc.q.e.app
    ⟨by simp +decide [sev, vv, Env.get_cons, hv7], by simp +decide [sev, vv, Env.get_cons], trivial⟩
    (internApp_body_spec ra (ctxH C H8) hok8 s10 v x) (fun ax s11 => ?_)
  -- the identity certificate
  refine specR_toFe hF hT hlit ?_
  have hk8 := kcodes_H hcB.q.d.k H8
  refine specR_callCB (C := ctxH (ctxFe C (feBack C.fe ci)) H8) kqH fD dParams
    [.const (BitVec.ofNat 64 checkFuel), .const 1, vv kqD, vv kqC] (dE (ctxH (ctxFe C (feBack C.fe ci)) H8))
    [BitVec.ofNat 64 checkFuel, BitVec.ofNat 64 1, Enc.idxW ax, Enc.idxW x] (by decide) rfl
    (kq_mem (by simp [kqLocals])) hk8.ed
    ⟨rfl, rfl, by simp +decide [sev, vv, Env.get_cons], by simp +decide [sev, vv, Env.get_cons], trivial⟩
    (Comp.defeqTop ra mode (ctxOK_H hokB H8) hk8 (allCodes_H hcB.q.d.ac H8) hs s11 1 (by decide) ax x)
    (fun d2 s12 H12 hp12' _ => ?_)
  refine specR_hangF kqH d2 (by simp) (fun hd2 => ?_)
  subst hd2
  simp only [ite_true, pure_bind]
  exact specR_returnI _ 0 rfl (fun t ht => ⟨H12, hp26.trans (hp7.trans (hp8.trans hp12')),
    sr_of_eq ht.sr rfl rfl rfl rfl, hF, feBack_rawTable C.fe ci, rfl, rfl, feBack_base C.fe ci⟩)

theorem lit_reduceNatDeclPin : ExprOK ConLeche.reduceNatDeclPin := exprOK_of (by decide)
theorem lit_reduceBoolDeclPin : ExprOK ConLeche.reduceBoolDeclPin := exprOK_of (by decide)

set_option maxHeartbeats 8000000 in
/-- **`Lean.reduceNat`'s gate**. -/
theorem rpNat_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (C : Ctx)
    (hok : CtxOK C) (hc : RpCodes mode C) (hs : C.side = false) (hf : ConPanqueque.Front.FrontOK C)
    (hA : denoteN C.St.ns default = some .anonymous)
    (cv : IConstantVal) (v : EIdx) (q : Nat) (hrc : RecCVQ C q cv) (hcn : cv.name = C.pins.names[PIN_REDUCE_NAT]!)
    (H0 : List (BitVec 64)) (hH0 : C.H <+: H0) (s : AState) (Γ : Env)
    (g1 : Γ.get kdQ = some (cellA C q)) (g2 : Γ.get kdV = some (Enc.idxW v)) (g3 : Γ.get lKb = some C.KB) :
    SpecR (σ := σ) (Inv (ctxH C H0) s Γ [] (ctxLocals ++ kqLocals))
      (rpArmP C PIN_NAT ConLeche.natA.toConstantVal ConLeche.reduceNatCvA ConLeche.reduceNatDeclPin) s
      (checkReducePin mode C.fe (.axiomInfo cv) cv.name v) (PostNP C) := by
  obtain ⟨ol, ks, hn, hl, ht, hb, hlen, hkl, hks, htyD⟩ := id hrc
  have G := genEnv_kq hok hf hA hc.q.e
  have SD := stdD
  have hf2 : (C.fe.push (.axiomInfo cv)).find? cv.name = some (.axiomInfo cv) := by
    rw [IFEnv.find?_push]; simp [IConstantInfo.name]
  have hfeB : feBack C.fe (.axiomInfo cv) =
      ((C.fe.push (.axiomInfo cv)).popTemp cv.name C.fe.idx[cv.name]?).setFlags C.fe.natLit C.fe.strLit := rfl
  unfold checkReducePin reduceStoredOk
  simp only [hf2, ← hfeB]
  unfold reduceOpCvA reduceNatName reduceNatCvA
  simp only [bind_assoc]
  unfold rpArmP
  refine specR_atEntry fun t0 ht0 => ?_
  refine specR_runBind (pinAt_run hok ht0.sr.pins PIN_REDUCE_NAT (by decide)) ?_
  simp only [← hcn, beq_self_eq_true, ↓reduceIte]
  -- the record is the pinned constant
  refine specR_pinI4 ra G SD.q SD.o _ lit_reduceNatCvA (by decide) H0 _ Γ [] s
    (fun r1 s1 Γ1 H1 hp1 k1 hr1 hP1 hl1 => ?_)
  have hp01 : C.H <+: H1 := hH0.trans hp1
  refine specR_cmpRI (C := ctxH C H1) 0 (by decide) q ol cv r1 SD.c (by rw [k1 kdQ (by simp)]; exact g1)
    (get_prefix hn hp01) (get_prefix hl hp01) (get_prefix ht hp01) (blkAt_mono hb hp01) (by omega) hP1
    (by rw [hl1]; rfl) (fun Γ2 e k2 => ?_)
  subst e
  simp only [matchesPin_self, pure_bind, ↓reduceIte]
  have hlp : cv.levelParams = [] := List.length_eq_zero_iff.mp (by rw [hl1]; rfl)
  rw [checkReducePinPre_eq]
  unfold reduceElemOk reduceNatName
  simp only [bind_assoc]
  -- the element inductive
  refine specR_atEntry fun t1 ht1 => ?_
  refine specR_runBind (pinAt_run hok ht1.sr.pins PIN_REDUCE_NAT (by decide)) ?_
  simp only [← hcn, beq_self_eq_true, ↓reduceIte, bind_assoc, feBack_find]
  unfold pinNat
  refine specR_runBind (pinAt_run hok ht1.sr.pins PIN_NAT (by decide)) ?_
  have hB2 : Γ2.get lKb = some C.KB := by
    rw [k2 _ (by decide) (by decide) (by decide) (by decide) (by decide), k1 _ (by simp)]; exact g3
  refine specR_findTagI (C := ctxH C H1) (ctxOK_H hok H1) hc.q.d.k.g hc.q.d.k.p PIN_NAT 3 (by decide) SD.f hB2
    (fun ci o Γ3 hfind hcie htag hG3 k3 => ?_)
  obtain ⟨v1, caps1, rfl⟩ := cie_tag3 hcie htag
  have hfind' : C.fe.find? C.pins.names[PIN_NAT]! = some (.indInfo v1 caps1) := hfind
  rw [hfind']
  unfold ConRon.Arena.natA
  simp only [bind_assoc]
  refine specR_pinCII4 ra G SD.q SD.o _ _ (plainCI_ind_nil _ _ rfl rfl) lit_natA (by decide) H1 _ Γ3 [] s1
    (fun r2 s2 Γ4 H2 hp2 k4 hr2 hP2 hl2 => ?_)
  refine specR_cmpEI (C := ctxH C H2) 0 (by decide) o v1 r2 SD.c (by rw [k4 kqG (by simp)]; exact hG3) hcie.1 hP2
    (by rw [hl2]; rfl) (fun Γ5 e k5 => ?_)
  subst e
  simp only [IConstantInfo.toConstantVal, matchesPin_self, pure_bind, ↓reduceIte]
  have hp02 : C.H <+: H2 := hp01.trans hp2
  have get5 : ∀ y, y = kdQ ∨ y = kdV ∨ y = lKb → Γ5.get y = Γ.get y := by
    intro y hy
    rw [k5 _ (by rcases hy with rfl | rfl | rfl <;> decide) (by rcases hy with rfl | rfl | rfl <;> decide)
      (by rcases hy with rfl | rfl | rfl <;> decide) (by rcases hy with rfl | rfl | rfl <;> decide)
      (by rcases hy with rfl | rfl | rfl <;> decide), k4 _ (by rcases hy with rfl | rfl | rfl <;> simp),
      k3 _ (by rcases hy with rfl | rfl | rfl <;> decide) (by rcases hy with rfl | rfl | rfl <;> decide)
      (by rcases hy with rfl | rfl | rfl <;> decide),
      k2 _ (by rcases hy with rfl | rfl | rfl <;> decide) (by rcases hy with rfl | rfl | rfl <;> decide)
      (by rcases hy with rfl | rfl | rfl <;> decide) (by rcases hy with rfl | rfl | rfl <;> decide)
      (by rcases hy with rfl | rfl | rfl <;> decide), k1 _ (by rcases hy with rfl | rfl | rfl <;> simp)]
  have hdp : ∀ s : AState, s.pins = C.pins →
      reduceDeclPin cv.name s = ConRon.Arena.internExpr ConLeche.reduceNatDeclPin s := by
    intro s hp
    unfold reduceDeclPin reduceNatName pinReduceNat
    rw [Quot.bind_run_of (pinAt_run hok hp PIN_REDUCE_NAT (by decide))]
    simp [← hcn, ConRon.Arena.reduceNatDeclPin]
  have hct : ∀ s : AState, s.pins = C.pins →
      reduceCertVar cv.name s = (pinAt PIN_NAT >>= fun n => constE n >>= fun t => internE (.fvar 0 t)) s := by
    intro s hp
    unfold reduceCertVar reduceElemTy reduceElemName reduceNatName pinReduceNat
    simp only [bind_assoc]
    rw [Quot.bind_run_of (pinAt_run hok hp PIN_REDUCE_NAT (by decide))]
    simp [← hcn, pinNat]
  exact rpTail_spec ra mode C hok hc hs hf hA (.axiomInfo cv) cv.name v q ol PIN_NAT (by decide)
    ConLeche.reduceNatDeclPin lit_reduceNatDeclPin (by decide) hdp hct hl (by rw [← hlp]; exact hb) H2 hp02 s2 Γ5
    (by rw [get5 _ (by simp)]; exact g1) (by rw [get5 _ (by simp)]; exact g2) (by rw [get5 _ (by simp)]; exact g3)

set_option maxHeartbeats 8000000 in
/-- **`Lean.reduceBool`'s gate** (the name is not `Lean.reduceNat`'s pin). -/
theorem rpBool_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (C : Ctx)
    (hok : CtxOK C) (hc : RpCodes mode C) (hs : C.side = false) (hf : ConPanqueque.Front.FrontOK C)
    (hA : denoteN C.St.ns default = some .anonymous)
    (cv : IConstantVal) (v : EIdx) (q : Nat) (hrc : RecCVQ C q cv) (hcn : (cv.name == C.pins.names[PIN_REDUCE_NAT]!) = false)
    (H0 : List (BitVec 64)) (hH0 : C.H <+: H0) (s : AState) (Γ : Env)
    (g1 : Γ.get kdQ = some (cellA C q)) (g2 : Γ.get kdV = some (Enc.idxW v)) (g3 : Γ.get lKb = some C.KB) :
    SpecR (σ := σ) (Inv (ctxH C H0) s Γ [] (ctxLocals ++ kqLocals))
      (rpArmP C PIN_BOOL ConLeche.boolCvA ConLeche.reduceBoolCvA ConLeche.reduceBoolDeclPin) s
      (checkReducePin mode C.fe (.axiomInfo cv) cv.name v) (PostNP C) := by
  obtain ⟨ol, ks, hn, hl, ht, hb, hlen, hkl, hks, htyD⟩ := id hrc
  have G := genEnv_kq hok hf hA hc.q.e
  have SD := stdD
  have hf2 : (C.fe.push (.axiomInfo cv)).find? cv.name = some (.axiomInfo cv) := by
    rw [IFEnv.find?_push]; simp [IConstantInfo.name]
  have hfeB : feBack C.fe (.axiomInfo cv) =
      ((C.fe.push (.axiomInfo cv)).popTemp cv.name C.fe.idx[cv.name]?).setFlags C.fe.natLit C.fe.strLit := rfl
  unfold checkReducePin reduceStoredOk
  simp only [hf2, ← hfeB]
  unfold reduceOpCvA reduceNatName reduceBoolCvA
  simp only [bind_assoc]
  unfold rpArmP
  refine specR_atEntry fun t0 ht0 => ?_
  refine specR_runBind (pinAt_run hok ht0.sr.pins PIN_REDUCE_NAT (by decide)) ?_
  simp only [hcn, Bool.false_eq_true, ↓reduceIte]
  -- the record is the pinned constant
  refine specR_pinI4 ra G SD.q SD.o _ lit_reduceBoolCvA (by decide) H0 _ Γ [] s
    (fun r1 s1 Γ1 H1 hp1 k1 hr1 hP1 hl1 => ?_)
  have hp01 : C.H <+: H1 := hH0.trans hp1
  refine specR_cmpRI (C := ctxH C H1) 0 (by decide) q ol cv r1 SD.c (by rw [k1 kdQ (by simp)]; exact g1)
    (get_prefix hn hp01) (get_prefix hl hp01) (get_prefix ht hp01) (blkAt_mono hb hp01) (by omega) hP1
    (by rw [hl1]; rfl) (fun Γ2 e k2 => ?_)
  subst e
  simp only [matchesPin_self, pure_bind, ↓reduceIte]
  have hlp : cv.levelParams = [] := List.length_eq_zero_iff.mp (by rw [hl1]; rfl)
  rw [checkReducePinPre_eq]
  unfold reduceElemOk reduceNatName
  simp only [bind_assoc]
  -- the element inductive
  refine specR_atEntry fun t1 ht1 => ?_
  refine specR_runBind (pinAt_run hok ht1.sr.pins PIN_REDUCE_NAT (by decide)) ?_
  simp only [hcn, Bool.false_eq_true, ↓reduceIte, bind_assoc, feBack_find]
  unfold boolName pinBool
  refine specR_runBind (pinAt_run hok ht1.sr.pins PIN_BOOL (by decide)) ?_
  have hB2 : Γ2.get lKb = some C.KB := by
    rw [k2 _ (by decide) (by decide) (by decide) (by decide) (by decide), k1 _ (by simp)]; exact g3
  refine specR_findTagI (C := ctxH C H1) (ctxOK_H hok H1) hc.q.d.k.g hc.q.d.k.p PIN_BOOL 3 (by decide) SD.f hB2
    (fun ci o Γ3 hfind hcie htag hG3 k3 => ?_)
  obtain ⟨v1, caps1, rfl⟩ := cie_tag3 hcie htag
  have hfind' : C.fe.find? C.pins.names[PIN_BOOL]! = some (.indInfo v1 caps1) := hfind
  rw [hfind']
  unfold boolCvA
  simp only [bind_assoc]
  refine specR_pinI4 ra G SD.q SD.o _ lit_boolCvA (by decide) H1 _ Γ3 [] s1
    (fun r2 s2 Γ4 H2 hp2 k4 hr2 hP2 hl2 => ?_)
  refine specR_cmpEI (C := ctxH C H2) 0 (by decide) o v1 r2 SD.c (by rw [k4 kqG (by simp)]; exact hG3) hcie.1 hP2
    (by rw [hl2]; rfl) (fun Γ5 e k5 => ?_)
  subst e
  simp only [matchesPin_self, pure_bind, ↓reduceIte]
  have hp02 : C.H <+: H2 := hp01.trans hp2
  have get5 : ∀ y, y = kdQ ∨ y = kdV ∨ y = lKb → Γ5.get y = Γ.get y := by
    intro y hy
    rw [k5 _ (by rcases hy with rfl | rfl | rfl <;> decide) (by rcases hy with rfl | rfl | rfl <;> decide)
      (by rcases hy with rfl | rfl | rfl <;> decide) (by rcases hy with rfl | rfl | rfl <;> decide)
      (by rcases hy with rfl | rfl | rfl <;> decide), k4 _ (by rcases hy with rfl | rfl | rfl <;> simp),
      k3 _ (by rcases hy with rfl | rfl | rfl <;> decide) (by rcases hy with rfl | rfl | rfl <;> decide)
      (by rcases hy with rfl | rfl | rfl <;> decide),
      k2 _ (by rcases hy with rfl | rfl | rfl <;> decide) (by rcases hy with rfl | rfl | rfl <;> decide)
      (by rcases hy with rfl | rfl | rfl <;> decide) (by rcases hy with rfl | rfl | rfl <;> decide)
      (by rcases hy with rfl | rfl | rfl <;> decide), k1 _ (by rcases hy with rfl | rfl | rfl <;> simp)]
  have hdp : ∀ s : AState, s.pins = C.pins →
      reduceDeclPin cv.name s = ConRon.Arena.internExpr ConLeche.reduceBoolDeclPin s := by
    intro s hp
    unfold reduceDeclPin reduceNatName pinReduceNat
    rw [Quot.bind_run_of (pinAt_run hok hp PIN_REDUCE_NAT (by decide))]
    simp [hcn, ConRon.Arena.reduceBoolDeclPin]
  have hct : ∀ s : AState, s.pins = C.pins →
      reduceCertVar cv.name s = (pinAt PIN_BOOL >>= fun n => constE n >>= fun t => internE (.fvar 0 t)) s := by
    intro s hp
    unfold reduceCertVar reduceElemTy reduceElemName reduceNatName pinReduceNat
    simp only [bind_assoc]
    rw [Quot.bind_run_of (pinAt_run hok hp PIN_REDUCE_NAT (by decide))]
    simp [hcn, boolName, pinBool]
  exact rpTail_spec ra mode C hok hc hs hf hA (.axiomInfo cv) cv.name v q ol PIN_BOOL (by decide)
    ConLeche.reduceBoolDeclPin lit_reduceBoolDeclPin (by decide) hdp hct hl (by rw [← hlp]; exact hb) H2 hp02 s2 Γ5
    (by rw [get5 _ (by simp)]; exact g1) (by rw [get5 _ (by simp)]; exact g2) (by rw [get5 _ (by simp)]; exact g3)

theorem rp_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ kqLocals → (ctxEnv C ++ kdParams.zip vals).get x = none :=
  Knot.params_none C kqLocals kdParams vals (by decide) (by decide)

set_option maxHeartbeats 8000000 in
/-- **The reduce-operation gate at an opaque**: the two pinned names take `checkReducePin`, every other name
passes the environment through. -/
theorem rp_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (C : Ctx)
    (hok : CtxOK C) (hc : RpCodes mode C) (hs : C.side = false) (hf : ConPanqueque.Front.FrontOK C)
    (hA : denoteN C.St.ns default = some .anonymous)
    (cv : IConstantVal) (v : EIdx) (q : Nat) (hrc : RecCVQ C q cv) (s : AState) :
    SpecR (σ := σ) (Pre C s (kdParams.zip [cellA C q, Enc.idxW v, 0])) (rpmBody C) s
      (do
        let l ← reduceOpNames
        if l.contains cv.name = true then checkReducePin mode C.fe (.axiomInfo cv) cv.name v
        else pure C.fe) (PostNP C) := by
  refine specR_prologue (postNP_locals C) (rp_none C _) ?_
  obtain ⟨ol, ks, hn, hl, ht, hb, hlen, hkl, hks, htyD⟩ := id hrc
  refine UD.specR_heapLoadI' (C := C) kdN _ q _ hn (kq_mem (by simp [kqLocals]))
    (by simp +decide [Env.get, kdParams, ctxEnv]) ?_
  refine specR_atEntry fun t0 ht0 => ?_
  refine specR_runBind (reduceOpNames_run hok ht0.sr.pins) ?_
  have e42 : pinIn C PIN_REDUCE_NAT (PIN_REDUCE_BOOL + 1) cv.name = pinIn C 42 44 cv.name := rfl
  rw [reduceOps_contains, e42]
  refine specR_callPure (C := C) kdX fPim pmParams [vv kdN, .const 42, .const 44] (pimBody C)
    [Enc.idxW cv.name, BitVec.ofNat 64 42, BitVec.ofNat 64 44] (pinIn C 42 44 cv.name) (by decide) rfl
    (kq_mem (by simp [kqLocals])) hc.q.d.pim
    ⟨(by simp +decide [Env.get, ctxEnv]), rfl, rfl, trivial⟩ (PostB C) (fun b w _ _ => w = boolW b)
    (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu pmParams _ rfl hlk)
      (pim_spec C hok hc.q.d.pim s cv.name 44 (by decide) _ 42 C.H (List.prefix_refl _) rfl (by omega)))
    (fun w1 H1 hp1 hw => ?_)
  subst hw
  refine specR_ifI _ (boolW (!pinIn C 42 44 cv.name)) (by simp +decide [sev, Env.get]; exact eqz_w _)
    (fun h => ?_) (fun h => ?_)
  · have e : pinIn C 42 44 cv.name = false := by cases e : pinIn C 42 44 cv.name <;> simp_all [boolW]
    rw [e]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H1, hp1, sr_of_eq ht.sr rfl rfl rfl rfl, fun _ => rfl, fun _ => rfl,
      rfl, rfl, rfl⟩)
  have e : pinIn C 42 44 cv.name = true := by cases e : pinIn C 42 44 cv.name <;> simp_all [boolW]
  rw [e, ite_eq_left rfl]
  unfold ldPin
  have hrn : PIN_REDUCE_NAT < C.pins.names.size := by rw [hok.pinsRel.1]; decide
  refine specR_envLoadI (C := ctxH C H1) kdL _ (C.PO + PIN_REDUCE_NAT) _ (kq_mem (by simp [kqLocals])) rfl
    (hok.pinsRel.2.1 _ hrn) ?_
  have e1 : C.pins.names[PIN_REDUCE_NAT]! = C.pins.names[PIN_REDUCE_NAT] := by simp [hrn]
  have gq : ∀ (Γ : Env), Γ = (kdL, Enc.idxW C.pins.names[PIN_REDUCE_NAT]) :: (kdX, boolW true) ::
      (kdN, Enc.idxW cv.name) :: (ctxEnv C ++ kdParams.zip [cellA C q, Enc.idxW v, 0]) →
      Γ.get kdQ = some (cellA C q) ∧ Γ.get kdV = some (Enc.idxW v) ∧ Γ.get lKb = some C.KB := by
    intro Γ hΓ; subst hΓ
    exact ⟨by simp +decide [Env.get, kdParams, ctxEnv], by simp +decide [Env.get, kdParams, ctxEnv],
      by simp +decide [Env.get, kdParams, ctxEnv]⟩
  obtain ⟨g1, g2, g3⟩ := gq _ rfl
  by_cases hcn : cv.name = C.pins.names[PIN_REDUCE_NAT]
  · refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Quot.Decl.cmpEq_idxW_t' hcn])
      (fun _ => ?_) (fun h => absurd h (by decide))
    exact rpNat_spec ra mode C hok hc hs hf hA cv v q hrc (by rw [e1]; exact hcn) H1 hp1 s _ g1 g2 g3
  · refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Quot.Decl.cmpEq_idxW_f' hcn])
      (fun h => absurd rfl h) (fun _ => ?_)
    exact rpBool_spec ra mode C hok hc hs hf hA cv v q hrc (by rw [e1]; simpa using hcn) H1 hp1 s _ g1 g2 g3

theorem rp_dist {β γ : Type} (m : AM (List NIdx)) (n : NIdx) (A : AM IFEnv) (fe : IFEnv) (K : IFEnv → AM β)
    (F : β → AM γ) (s : AState) :
    (m >>= fun x => (if x.contains n = true then A >>= K else pure fe >>= K) >>= F) s =
      ((m >>= fun x => if x.contains n = true then A else pure fe) >>= fun y => K y >>= F) s := by
  simp only [bind_assoc]
  exact bind_fun_congr _ _ _ (fun x => by split <;> simp [bind_assoc]) s

set_option maxHeartbeats 16000000 in
/-- **`checkDecl` at an opaque**. -/
theorem ko_spec (mode : ConLeche.CheckMode) (pins : List INatOpPinSet) (C : Ctx) (hok : CtxOK C)
    (hc : DeclCodes mode C) (ra : ConPanqueque.Hash.RuntimeAssumptions) (hs : C.side = false)
    (hpl : C.saved = none) (hg : TblGate C.fe) (hF : FlagsOK C.fe) (hL : LitsPinned C.fe C.pins)
    (cv : IConstantVal) (v : EIdx) (q o : Nat)
    (hn : C.H[q]? = some (Enc.idxW cv.name)) (hl : C.H[q + 1]? = some (cellA C o))
    (ht : C.H[q + 2]? = some (Enc.idxW cv.type)) (hb : BlkAt C.H o (cv.levelParams.map Enc.idxW))
    (hlen : cv.levelParams.length < 2 ^ 59) (ks : List ConLeche.Name) (hkl : ks.length = cv.levelParams.length)
    (hks : ∀ j (hj : j < cv.levelParams.length), denoteN C.St.ns cv.levelParams[j] = some (ks[j]'(by omega)))
    (htyD : (denoteE C.St cv.type).isSome = true) (hrp : RpCodes mode C) (hfr : ConPanqueque.Front.FrontOK C)
    (hA : denoteN C.St.ns default = some .anonymous)
    (hns : cv.name ≠ C.pins.names[PIN_STRING]!) (s : AState) :
    SpecR (σ := σ) (Pre C s (kdParams.zip [cellA C q, Enc.idxW v, 0])) (koBody C) s
      (checkDecl mode pins C.fe (.opaqueDecl cv v)) (PostStep C) := by
  refine specR_prologue (postStep_locals C) (kd_none C _) ?_
  unfold checkDecl checkDeclKind
  dsimp only
  simp only [bind_assoc]
  refine specR_atEntry fun t0 ht0 => ?_
  refine specR_runBind (strBefore_run hok ht0.sr.pins rfl hns mode pins C.fe) ?_
  refine UD.specR_heapLoadI' (C := C) kdN _ q _ hn (by decide) (by simp +decide [Env.get, kdParams, ctxEnv]) ?_
  -- the front door
  refine specR_callNIH (C := C) kdX fCcv ccvParams [vv kdQ, .const 0, .const 1, .const 0] (ccvBody C)
    [cellA C q, boolW false, boolW true, boolW false] (by decide) rfl (by decide) hc.ccv
    ⟨(by simp +decide [Env.get, kdParams, ctxEnv]), rfl, rfl, rfl, trivial⟩
    (fun a w s' st => checkConstantVal mode C.fe cv false true false s = .ok (a, s') ∧ PostU C a w s' st)
    (fun a w s' H' => checkConstantVal mode C.fe cv false true false s = .ok (a, s'))
    (fun a w s' st ⟨hrun, H', hp', hsr⟩ => ⟨H', hp', hrun, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ccvParams _ rfl hlk)
      (specR_run (ccv_full mode C hok hc.k.g hc.k.p hc.pim hc.non ra hs hc.k hc.ac hc.lso hc.lsoc hc.ndh hc.ndg hc.lbb hc.cB
        hc.bvb hc.hf hc.cF hc.fvb hc.atc hc.al hc.crff hc.crf hc.ens C.fe rfl cv false true false q o hn hl ht hb
        (by omega) ks hkl hks s)))
    (fun _ w s1 H1 hp1 hrun1 => ?_)
  have hnew := ccv_fresh hrun1
  have hok1 := ctxOK_H hok H1
  -- the value check
  refine specR_callNIH (C := ctxH C H1) kdX fDv dvParams [vv kdQ, vv kdV] dvBody [cellA C q, Enc.idxW v]
    (by decide) rfl (by decide) hc.dv ⟨(by simp +decide [Env.get, kdParams, ctxEnv]), (by simp +decide [Env.get, kdParams, ctxEnv]), trivial⟩
    (fun a w s' st => checkOpaqueVal mode C.fe cv v s1 = .ok (a, s') ∧ PostCI (ctxH C H1) a w s' st)
    (fun a w s' H' => checkOpaqueVal mode C.fe cv v s1 = .ok (a, s'))
    (fun a w s' st ⟨hrun, H', hp', hsr⟩ => ⟨H', hp', hrun, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu dvParams _ rfl hlk)
      (specR_run (opaque_spec mode (ctxH C H1) hok1 ra hs (kcodes_H hc.k H1) (allCodes_H hc.ac H1) hc.vg cv v q
        (fun H s' hp => vg_spec (ctxH C H) (ctxOK_H hok H) hc.lbb (by ctx_tr hc.cB) hc.bvb hc.hf (by ctx_tr hc.cF) hc.fvb
          hc.atc (by ctx_tr hc.al) hc.crff (by ctx_tr hc.crf) C.fe rfl cv v q o (get_prefix hl (hp1.trans hp))
          (blkAt_mono hb (hp1.trans hp)) (by omega) ks hkl hks s')
        (get_prefix ht hp1) s1)))
    (fun ci w s2 H2 hp2 hrun2 => ?_)
  have hci := checkOpaqueVal_ci hrun2
  subst hci
  have hp12 : C.H <+: H2 := hp1.trans hp2
  have hok2 := ctxOK_H hok H2
  -- the reduce-operation gate
  refine specR_atEntry fun t2 ht2 => ?_
  refine specR_congr (rp_dist _ _ _ _ _ _ _) ?_
  refine specR_callNC (C := ctxH C H2) kdX fRpm kdParams [vv kdQ, vv kdV, .const 0]
    (rpmBody (ctxH C H2)) [cellA C q, Enc.idxW v, 0] (by decide) rfl (by decide) (by ctx_tr hrp.self)
    ⟨by simp +decide [Env.get, kdParams, ctxEnv], by simp +decide [Env.get, kdParams, ctxEnv], rfl, trivial⟩
    (PostNP (ctxH C H2)) (fun a _ _ C' => ∃ H', C' = ctxFe (ctxH C H') a ∧ H2 <+: H' ∧
      (∀ m, a.find? m = C.fe.find? m) ∧ (∀ m, a.rawTable? m = C.fe.rawTable? m) ∧ a.natLit = C.fe.natLit ∧
      a.strLit = C.fe.strLit ∧ a.base = C.fe.base)
    (fun a w s' st ⟨H', hp', hsr, h1, h2, h3, h4, h5⟩ => ⟨_, ⟨H', rfl, hp', h1, h2, h3, h4, h5⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu kdParams _ rfl hlk)
      (rp_spec ra mode (ctxH C H2) hok2 (by ctx_tr hrp) hs (by ctx_tr hfr) hA cv v q
        ⟨o, ks, get_prefix hn hp12, get_prefix hl hp12, get_prefix ht hp12, blkAt_mono hb hp12, hlen, hkl,
          hks, htyD⟩ s2))
    (fun fe1 wd s3d Cd ⟨H4, eC, hp4, hf1, hr1, hn1, hs1, hb1⟩ => ?_)
  subst eC
  have hf1' : ∀ m, fe1.find? m = C.fe.find? m := hf1
  have hr1' : ∀ m, fe1.rawTable? m = C.fe.rawTable? m := hr1
  have ht1 : ∀ n, fe1.findTable? n = C.fe.findTable? n := fun n => by
    unfold IFEnv.findTable?; rw [hf1', hr1']
  have hg1 : TblGate fe1 := fun n t h => by rw [hf1']; rw [hr1'] at h; exact hg n t h
  have hF1 : FlagsOK fe1 := FlagsOK.of_same hF (by rw [hb1]) hf1' hn1 hs1
  have hL1 : LitsPinned fe1 C.pins := by unfold LitsPinned; rw [hb1]; exact hL
  have hnew1 : fe1.find? cv.name = none := by rw [hf1']; exact hnew
  refine specR_atEntry fun t3d ht3d => ?_
  -- install
  have hp14 : C.H <+: H4 := hp12.trans hp4
  have hok4 : CtxOK (ctxFe (ctxH C H4) fe1) := ctxOK_fe (ctxOK_H hok H4) hf1' ht1
  have hden : NewDen (.axiomInfo cv) s3d.store := by
    refine ⟨fun n hn' => ?_, denoteE_isSome_ext ht3d.sr.floor htyD, by show cv.levelParams.length + 1 < 2 ^ 60; omega,
      fun cv' v' h' e => (by cases e), fun _ _ e => (by cases e)⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn'
    exact Option.isSome_iff_exists.mpr ⟨_, denoteN_ext (hks j hj) ht3d.sr.floor⟩
  refine specR_callNC (C := ctxFe (ctxH C H4) fe1) (D := ctxLocals ++ kdLocals) kdX fInst inParams
    [.const 0, vv kdQ, vv kdV, vv kdHn] (instBody C)
    [0, cellA C q, Enc.idxW v, 0] (by decide) rfl (by decide) hc.inst ?_
    (fun a w s' st => (pure (fe1.push (.axiomInfo cv)) : AM IFEnv) s3d = .ok (a, s') ∧
      PostInst (ctxFe (ctxH C H4) fe1) (.axiomInfo cv) a w s' st)
    (fun a w s' C' => s' = s3d ∧ a = fe1.push (.axiomInfo cv) ∧ ∃ EH ox, C' = ctxIns (ctxFe (ctxH C H4) fe1)
        ((fe1.push (.axiomInfo cv)).setFlags fe1.natLit fe1.strLit) EH
        (C.envM.insert cv.name (ecell C ox)) ∧ C.EH <+: EH ∧ CIE C.EB EH ox (.axiomInfo cv))
    (fun a w s' st ⟨hrun, ⟨EH, ox, hpE, hcie, hsr⟩⟩ => by
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
      exact ⟨_, ⟨hrun.2.symm, hrun.1.symm, EH, ox, rfl, hpE, hcie⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu inParams _ rfl hlk)
      (specR_run (inst_spec (ctxFe (ctxH C H4) fe1) hok4 hc.cp hc.k.s hc.k.i s3d (.axiomInfo cv) q o
        (get_prefix hn hp14) (get_prefix hl hp14) (get_prefix ht hp14) (blkAt_mono hb hp14)
        (by show cv.levelParams.length < 2 ^ 60; omega)
        0 (Enc.idxW v) 0 (fun EH ox b h => cie_axiom h) hg1 hnew1 hden
        (fun _ _ _ _ _ e => by cases e))))
    (fun a w s4 C4 ⟨hs4, ha, EH, ox, eC, hpE, hcie⟩ => ?_)
  · exact ⟨rfl, (by simp +decide [Env.get, kdParams, ctxEnv]), (by simp +decide [Env.get, kdParams, ctxEnv]), (by simp +decide [Env.get, kdParams, ctxEnv]), trivial⟩
  subst eC hs4 ha
  -- the literal flags
  set ci : IConstantInfo := .axiomInfo cv with hcidef
  set CI := ctxIns (ctxFe (ctxH C H4) fe1) ((fe1.push ci).setFlags fe1.natLit fe1.strLit) EH
    (C.envM.insert cv.name (ecell C ox)) with hCI
  have hokI : CtxOK CI := ctxOK_ins hok4 hpE hcie (pushOld_find fe1 ci) (pushOld_findTable hg1 ci hnew1)
  have hfP : ∀ n, (fe1.push ci).find? n = CI.fe.find? n := fun n => (IFEnv.setFlags_find? _ _ _ n).symm
  have htP : ∀ n, (fe1.push ci).findTable? n = CI.fe.findTable? n := fun n => by
    show _ = ((fe1.push ci).setFlags fe1.natLit fe1.strLit).findTable? n
    unfold IFEnv.findTable?; rw [IFEnv.setFlags_find?, IFEnv.setFlags_rawTable?]
  obtain ⟨hfn, hfs⟩ := push_flags_found (C := ctxFe (ctxH C H4) fe1) hF1 hL1 ci ox EH
  refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => (pure (fe1.push ci) >>= fun fe₂ => (do
      strGateAfter fe₂ (IDeclaration.opaqueDecl cv v)
      flushCaches
      let b ← basisNamesOk (IDeclaration.opaqueDecl cv v)
      if b = true then pure fe₂ else do
        let e ← basisNamesError (IDeclaration.opaqueDecl cv v)
        fail e))) rfl ?_
  refine specR_callNC (C := CI) (D := ctxLocals ++ kdLocals) kdX fFlags [] [] flBody [] (by decide) rfl (by decide)
    hc.flags trivial (fun a w s' st => PostFl CI (fe1.push ci) a w s' st ∧ s' = s4)
    (fun _ w s' C' => s' = s4 ∧ ∃ H5, C' = ctxFe (ctxH CI H5) (fe1.push ci) ∧ CI.H <+: H5)
    (fun a w s' st ⟨⟨H5, hp5, hsr⟩, hs'⟩ => ⟨_, ⟨hs', H5, rfl, hp5⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [] _ rfl hlk)
      (specR_pureState (fl_spec CI hokI hc.natF hc.strF hc.k.g hc.k.p s4 hfP htP hfn hfs)))
    (fun _ w s5 C5 ⟨hs5, H5, eC, hp5⟩ => ?_)
  subst eC hs5
  simp only [pure_bind]
  -- the flush
  have hokF : CtxOK (ctxFe (ctxH CI H5) (fe1.push ci)) :=
    ctxOK_fe (ctxOK_H hokI H5) (fun n => hfP n) (fun n => htP n)
  refine specR_atEntry fun tg htg => ?_
  refine specR_runBind (strAfter_run hokF htg.sr.pins rfl hns _) ?_
  refine specR_flushTopI hokF hpl false flushCaches rfl (by decide) ?_
  -- the reserved names
  simp only [basisNamesOk]
  refine specR_atEntry fun t4 ht4 => ?_
  refine specR_runBind (basisUnres_run hokF ht4.sr.pins cv.name) ?_
  obtain ⟨wR, hwR, oR, hwoR, hblkR⟩ := hokF.pinsRel.2.2.2.2.2.2
  have hblkR' : EBlk EH oR (C.pins.reserved.map Enc.idxW) := hblkR
  refine specR_envLoadI kdL _ (C.PO + pinCount + 4) wR (by decide) rfl hwR ?_
  have hlR : (ctxFe (ctxH CI H5) (fe1.push ci)).EH[oR]? = some (BitVec.ofNat 64 C.pins.reserved.length) := by
    have h := hblkR'.1; simp only [List.length_map] at h; exact h
  refine specR_envLoadI kdLn (vv kdL) oR _ (by decide) (by simp [Env.get, hwoR]; rfl) hlR ?_
  refine specR_atEntry fun t5 ht5 => ?_
  have hlenR : C.pins.reserved.length < 2 ^ 62 := by
    have hl2 : EH.length ≤ C.EN := ht5.sr.env.1.len
    have hlay : C.EB.toNat + 8 * C.EN + 8 < 2 ^ 64 := hokF.envLay
    rcases Nat.eq_zero_or_pos C.pins.reserved.length with h0 | hpos
    · omega
    · have h1 := hblkR'.2 (C.pins.reserved.length - 1) (by simp; omega)
      have hlt : oR + 1 + (C.pins.reserved.length - 1) < EH.length := (List.getElem?_eq_some_iff.mp h1).1
      omega
  refine specR_callPure (C := ctxFe (ctxH CI H5) (fe1.push ci)) kdX fRsm rmParams
    [vv kdN, vv kdL, .const 0, vv kdLn] rsmBody
    [Enc.idxW cv.name, ecell C oR, BitVec.ofNat 64 0, BitVec.ofNat 64 C.pins.reserved.length]
    (C.pins.reserved.contains cv.name) (by decide) rfl (by decide) hc.rsm
    ⟨by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, kdParams, ctxEnv], by simp [Env.get, hwoR]; rfl,
      rfl, by simp +decide [Env.get], trivial⟩
    (PostB (ctxFe (ctxH CI H5) (fe1.push ci))) (fun b w _ _ => w = boolW b)
    (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu rmParams _ rfl hlk)
      (rsm_spec (ctxFe (ctxH CI H5) (fe1.push ci)) hc.rsm C.pins.reserved oR hblkR' hlenR cv.name _ _ 0
        (ctxFe (ctxH CI H5) (fe1.push ci)).H (List.prefix_refl _) rfl (Nat.zero_le _)))
    (fun w H6 hp6 hw => ?_)
  subst hw
  refine specR_failIteF (c := !C.pins.reserved.contains cv.name) _ (boolW (C.pins.reserved.contains cv.name))
    (by simp +decide [sev, Env.get]; exact nez_b _)
    (fun h => by
      have e : C.pins.reserved.contains cv.name = false := by simpa using h
      rw [e]; rfl)
    (fun h => by
      have e : C.pins.reserved.contains cv.name = true := by simpa using h
      rw [e]; decide) (fun _ => ?_)
  exact specR_returnI _ 0 rfl (fun t ht => ⟨EH, C.envM.insert cv.name (ecell C ox), C.tblM, H6, hpE,
    hp14.trans (hp5.trans hp6), ctxOK_H hokF H6, sr_of_eq ht.sr rfl rfl rfl rfl, hg1.push ci, hF1.push ci,
    by unfold LitsPinned; rw [IFEnv.push_base]; exact hL1⟩)


end

end ConPanqueque.T.Decl
