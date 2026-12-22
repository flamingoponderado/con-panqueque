import ConPanqueque.T.Decl.Checks
import ConPanqueque.T.Decl.OpAt
import ConPanqueque.T.Env
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# The loops over the pin sets' certificates

The string literals (`checkStrCertLoop`), `String.ofList` and `Char.ofNat` (`checkOfListLoop`) try each pin
set in the same way: the guard, then the certificates.  `certLoop(statements, sets, i, c, v)` does all three;
`i` is the operation's place in `opsOf` (8, 9, 10).  Its twin is `loopG`.
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.Decl.Gen
open ConPanqueque.V.Enc

set_option autoImplicit false

def vrS := ofString "vr_s"
def vrP := ofString "vr_p"
def vrO := ofString "vr_o"
def vrF := ofString "vr_f"
def vrG := ofString "vr_g"
def vrR := ofString "vr_r"
def vrT := ofString "vr_t"
def vrN := ofString "vr_n"
def vrV := ofString "vr_v"
def vrW := ofString "vr_w"
def vrI := ofString "vr_i"
def vrL := ofString "vr_l"

def fUes := ofString "utf8EncodeStored"
def fPg := ofString "pinGround"
def fPd := ofString "pinDefeq"
def fSal := ofString "substConstAllList"
def fVar := ofString "certVariant"
def fCl := ofString "certLoop"

/-! ## The functions -/

/-- `utf8EncodeStored()`: the stored value of `List.utf8Encode`.  It stops where that is not a stored
definition; the guard `strCertEnvGuard` comes first and is false there. -/
def uesBody (C : Ctx) : ProgHOL 64 := prologue [vrO, vrR] <|
  ldP C vrO PIN_LIST_UTF8_ENCODE <|
  envFindP C vrO (vv vrO) <|
  .ite (.cmp .equal (vv vrO) (.const 0)) hang <|
  .seq (.assign .local vrR (.load .one (.op .sub [vv vrO, .const 1]))) <|
  .ite (.cmp .equal (vv vrR) (.const 1))
    (.seq (.assign .local vrR (.load .one (.op .add [vv vrO, .const 31]))) (.return (vv vrR))) hang

/-- `pinGround(has, pin)`, `pinDefeq(has, pin)`: a set's value pin, where the operation has one. -/
def pgParams : List MlS := [vrG, vrP]
def pgBody : ProgHOL 64 := prologue [vrR] <|
  .ite (.cmp .equal (vv vrG) (.const 0)) (.return (.const 1)) <|
  callX vrR fGg [vv vrP] (.return (vv vrR))
def pdBody : ProgHOL 64 := prologue [vrR] <|
  .ite (.cmp .equal (vv vrG) (.const 0)) (.return (.const 1)) <|
  callX vrR fUes [] <|
  callX vrR fD [.const (BitVec.ofNat 64 checkFuel), .const 0, vv vrR, vv vrP] (.return (vv vrR))

/-- `substConstAllList(c, v, proofs)`. -/
def salParams : List MlS := [vrN, vrV, vrL]
def salBody (C : Ctx) : ProgHOL 64 := prologue [vrO, vrR, vrT] <|
  .ite (.cmp .equal (vv vrL) (.const 0)) (.return (.const 0)) <|
  ldC vrO vrL 0 <|
  callX vrR fSa [.const (BitVec.ofNat 64 coreWalkFuel), vv vrO, vv vrN, vv vrV] <|
  ldC vrT vrL 1 <|
  callX vrT fSal [vv vrN, vv vrV, vv vrT] <|
  alloc2 C vrO (vv vrR) (vv vrT) (.return (vv vrO))

/-- `certVariant(statements, operation, proofs, str, has)`: one pin set. -/
def varParams : List MlS := [vrS, vrO, vrP, vrF, vrG]
def varBody : ProgHOL 64 := prologue [vrR, vrT, vrN] <|
  ldC vrT vrO 2 <| ldC vrN vrO 0 <|
  callX vrR fPgs [vv vrS, vv vrP] <| orF vrR <|
  callX vrR fTpgs [vv vrT] <| orF vrR <|
  callX vrR fPg [vv vrG, vv vrN] <| orF vrR <|
  callX vrR fCtp [vv vrT] <| orF vrR <|
  callX vrR fPd [vv vrG, vv vrN] <| orF vrR <|
  callX vrR fCks [vv vrS, vv vrP, vv vrF] (.return (vv vrR))

/-- `certLoop(statements, sets, i, c, v)`: it stops when no set is left. -/
def clParams : List MlS := [vrS, vrW, vrI, vrN, vrV]
def clRest : ProgHOL 64 :=
  callX vrR fVar [vv vrS, vv vrO, vv vrP, .cmp .equal (vv vrI) (.const 8), .cmp .notEqual (vv vrI) (.const 10)] <|
  .ite (.cmp .equal (vv vrR) (.const 0))
    (ldC vrO vrW 1 <| callX vrR fCl [vv vrS, vv vrO, vv vrI, vv vrN, vv vrV] (.return (.const 0)))
    (.return (.const 0))
def clBody : ProgHOL 64 := prologue [vrO, vrP, vrR] <|
  .ite (.cmp .equal (vv vrW) (.const 0)) hang <|
  ldC vrO vrW 0 <|
  callX vrO fNth [vv vrO, vv vrI] <|
  ldC vrP vrO 1 <|
  .ite (.cmp .equal (vv vrI) (.const 8)) clRest (callX vrP fSal [vv vrN, vv vrV, vv vrP] clRest)

/-! ## The twins -/

def pinGround (fe : IFEnv) (has : Bool) (p : EIdx) : AM Bool := if has then groundGuards fe p else pure true
def pinDefeq (mode : ConLeche.CheckMode) (fe : IFEnv) (has : Bool) (p : EIdx) : AM Bool :=
  if has then do isDefEqCore mode fe checkFuel 0 (← utf8EncodeStored fe) p else pure true

def variantG (mode : ConLeche.CheckMode) (fe : IFEnv) (str has : Bool) (L : List (List EIdx × EIdx)) (op : OpPins)
    (sps : List EIdx) : AM Bool := do
  if !(← ofListPinGuardGo fe L sps) then pure false
  else if !(← typePinsGuard fe op.2.2) then pure false
  else if !(← pinGround fe has op.1) then pure false
  else if !(← checkTypePins mode fe op.2.2) then pure false
  else if !(← pinDefeq mode fe has op.1) then pure false
  else certsG mode fe str L sps

def proofsG (i : Nat) (c : NIdx) (v : EIdx) (ps : List EIdx) : AM (List EIdx) :=
  if i == 8 then pure ps else ofListProofsAt c v ps

def loopG (mode : ConLeche.CheckMode) (fe : IFEnv) (i : Nat) (c : NIdx) (v : EIdx) (L : List (List EIdx × EIdx))
    (err : CheckError) : List INatOpPinSet → AM Unit
  | [] => fail err
  | ps :: rest => do
    let sps ← proofsG i c v ((opsOf ps)[i]!).2.1
    if ← variantG mode fe (i == 8) (i != 10) L ((opsOf ps)[i]!) sps then pure ()
    else loopG mode fe i c v L err rest

theorem bind_ite_b {α β : Type} (c : Bool) (x y : AM α) (k : α → AM β) :
    ((if c = true then x else y) >>= k) = if c = true then x >>= k else y >>= k := by cases c <;> rfl

theorem opsOf_8 (ps : INatOpPinSet) : (opsOf ps)[8]! = (ps.stringPin, ps.stringProofs, ps.stringTypePins) := rfl
theorem opsOf_9 (ps : INatOpPinSet) : (opsOf ps)[9]! = (ps.ofListPin, ps.ofListProofs, ps.ofListTypePins) := rfl
theorem opsOf_10 (ps : INatOpPinSet) : (opsOf ps)[10]! = (ps.ofListPin, ps.charOfNatProofs, ps.charOfNatTypePins) := rfl

theorem bcong {α β : Type} {m : AM α} {f g : α → AM β} (h : ∀ b, f b = g b) : (m >>= f) = (m >>= g) := by
  rw [show f = g from funext h]

macro "vsimp" : tactic => `(tactic| simp only [Bool.not_eq_true', bind_ite_b, pure_bind, bind_assoc, ite_true, ite_false,
  Bool.false_eq_true, Bool.true_eq_false, Bool.not_true, Bool.not_false, reduceIte, Nat.reduceBEq, Nat.reduceBNe,
  Nat.reduceEqDiff])
macro "variants_eq" : tactic => `(tactic| (
  try vsimp
  repeat' first | rfl | (refine bcong (fun b => ?_); first | (cases (b : Bool) <;> (try vsimp)) | (try vsimp))))

theorem checkStrCertLoop_eq (mode : ConLeche.CheckMode) (fe : IFEnv) (L : List (Nat × List EIdx × EIdx))
    (hL : ∀ st, st ∈ L → Gen.StrVars st) (c : NIdx) (v : EIdx) : ∀ (S : List INatOpPinSet),
    checkStrCertLoop mode fe L S = loopG mode fe 8 c v (L.map dropV)
      (.notImplemented "unsupported String: no pin variant's UTF-8 certificates checked") S
  | [] => rfl
  | ps :: S => by
    simp only [checkStrCertLoop, loopG, strPinGuard, checkStrCertsAt, variantG, proofsG, opsOf_8, pinGround, pinDefeq,
      strPinGuardGo_eq, checkStrCerts_eq mode fe L _ hL, checkStrCertLoop_eq mode fe L hL c v S, bind_assoc]
    variants_eq

theorem checkOfListLoop_eq (mode : ConLeche.CheckMode) (fe : IFEnv) (L : List (List EIdx × EIdx))
    (c : NIdx) (v : EIdx) (o : Bool) : ∀ (S : List INatOpPinSet),
    checkOfListLoop mode fe c v o L S = loopG mode fe (if o then 9 else 10) c v L
      (if o then .notImplemented "unsupported String.ofList: no pin variant's certificates checked"
        else .notImplemented "unsupported Char.ofNat: no pin variant's certificates checked") S
  | [] => by cases o <;> rfl
  | ps :: S => by
    cases o <;> simp only [checkOfListLoop, ite_true, ite_false, Bool.false_eq_true, loopG, ofListPinGuard, checkOfListCertsAt, ofListTypePinsOf, ofListProofsOf, variantG, proofsG, opsOf_9, opsOf_10, pinGround, pinDefeq,
      checkTeleCerts_eq, checkOfListLoop_eq mode fe L c v _ S, bind_assoc] <;> variants_eq

/-! ## The refinements -/

structure VarCodes (C : Ctx) : Prop where
  chk : ChkCodes C
  mg : C.code.lookup fMemoGet = some ([(pG, .one), (pLen, .one)], memoGetBody, .one)
  mp : C.code.lookup fMemoProbe = some ([(pG, .one), (pLen, .one)], memoProbeBody, .one)
  nth : C.code.lookup fNth = some ([ntW, ntI].map (fun p => (p, ShapeHOL.one)), nthBody, .one)
  ues : C.code.lookup fUes = some (([] : List MlS).map (fun p => (p, ShapeHOL.one)), uesBody C, .one)
  pg : C.code.lookup fPg = some (pgParams.map (fun p => (p, ShapeHOL.one)), pgBody, .one)
  pd : C.code.lookup fPd = some (pgParams.map (fun p => (p, ShapeHOL.one)), pdBody, .one)
  sal : C.code.lookup fSal = some (salParams.map (fun p => (p, ShapeHOL.one)), salBody C, .one)
  var : C.code.lookup fVar = some (varParams.map (fun p => (p, ShapeHOL.one)), varBody, .one)
  self : C.code.lookup fCl = some (clParams.map (fun p => (p, ShapeHOL.one)), clBody, .one)

macro "venv" : tactic => `(tactic| (
  simp +decide [sev, Env.get, ctxEnv, pgParams, salParams, varParams, clParams] <;> try rfl))

section
variable {σ : Type}

theorem ues_fn {C : Ctx} (hok : CtxOK C) (hc : VarCodes C) (H : List (BitVec 64)) :
    Fn (σ := σ) (ctxH C H) fUes [] (utf8EncodeStored C.fe) (PostK (ctxH C H)) := by
  refine fn_of [] _ hc.ues (by decide) rfl (fun s => ?_)
  refine specR_prologue (postK_locals _) (Knot.params_none _ [vrO, vrR] [] _ (by decide) (by decide)) ?_
  have hokH := ctxOK_H hok H
  unfold utf8EncodeStored
  refine specR_pinAtI (C := ctxH C H) hokH PIN_LIST_UTF8_ENCODE (by decide) vrO (by decide) ?_
  generalize (ctxH C H).pins.names[PIN_LIST_UTF8_ENCODE]'_ = n
  refine specR_envFindI (C := ctxH C H) hokH hc.mg hc.mp vrO _ n (by decide) (by venv) (by venv) ?_
  have hrel := find_rel hokH n
  unfold defnValue
  revert hrel
  rcases hfind : (ctxH C H).fe.find? n with _ | ci
  · intro hrel; simp only at hrel
    rw [hrel]
    refine specR_ifI _ 1 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => specR_hangI)
      (fun h => absurd h (by decide))
  intro ⟨o, hm, hci⟩
  rw [hm]
  refine specR_atEntry fun t ht => ?_
  have hoE : o < (ctxH C H).EN := Nat.lt_of_lt_of_le (cie_lt hci) ht.sr.env.1.len
  refine specR_ifI _ 0 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact ecell_succ_ne hokH hoE)
    (fun h => absurd rfl h) (fun _ => ?_)
  refine specR_envLoadI (C := ctxH C H) vrR _ o _ (by decide)
    (by simp only [sev, sev_vv, get_cons_eq, optWG]; simp; exact ecell_succ_sub _ o) (UD.cie_tag hci) ?_
  cases ci with
  | defnInfo cv v hint =>
    refine specR_ifI _ 1 (by venv) (fun _ => ?_) (fun h => absurd h (by decide))
    refine specR_envLoadI (C := ctxH C H) vrR _ (o + 4) _ (by decide) ?_ hci.2.2.1 ?_
    · simp +decide [sev, Env.get, optWG]
      exact (BitVec.add_assoc _ _ _).trans (UD.ecell_add32 _ o)
    have hf : C.fe.find? n = some (.defnInfo cv v hint) := hfind
    rw [hf]
    exact specR_returnI _ (Enc.idxW v) (by venv) (fun t ht => ⟨H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | _ => exact specR_ifI _ 0 (by venv) (fun h => absurd rfl h) (fun _ => specR_hangI)

theorem pg_fn {mode : ConLeche.CheckMode} {C : Ctx} (hf : ChkFns σ mode C) (hc : VarCodes C) {H : List (BitVec 64)}
    (hp : C.H <+: H) (has : Bool) (p : EIdx) :
    Fn (σ := σ) (ctxH C H) fPg [boolW has, Enc.idxW p] (pinGround C.fe has p) (PostB (ctxH C H)) := by
  refine fn_of pgParams _ hc.pg (by decide) rfl (fun s => ?_)
  refine specR_prologue (postB_locals _) (Knot.params_none _ [vrR] pgParams _ (by decide) (by decide)) ?_
  cases has
  · refine specR_ifZ vrG (by venv) ?_
    exact specR_retT (C := ctxH C H) H (List.prefix_refl _)
  refine specR_ifNZ vrG (w := 1) (by venv) (by decide) ?_
  exact specR_tailB (C := C) (H0 := H) (H := H) (List.prefix_refl _) (hf.gg H hp p) vrR _ (by decide) ⟨by venv, trivial⟩

theorem pd_fn {mode : ConLeche.CheckMode} {C : Ctx} (hok : CtxOK C) (hf : ChkFns σ mode C) (hc : VarCodes C)
    {H : List (BitVec 64)} (hp : C.H <+: H) (has : Bool) (p : EIdx) :
    Fn (σ := σ) (ctxH C H) fPd [boolW has, Enc.idxW p] (pinDefeq mode C.fe has p) (PostB (ctxH C H)) := by
  refine fn_of pgParams _ hc.pd (by decide) rfl (fun s => ?_)
  refine specR_prologue (postB_locals _) (Knot.params_none _ [vrR] pgParams _ (by decide) (by decide)) ?_
  cases has
  · refine specR_ifZ vrG (by venv) ?_
    exact specR_retT (C := ctxH C H) H (List.prefix_refl _)
  refine specR_ifNZ vrG (w := 1) (by venv) (by decide) ?_
  simp only [pinDefeq, ite_true]
  refine specR_fnK (ues_fn hok hc H) vrR _ (by decide) trivial (fun u s1 H1 hp1 => ?_)
  exact specR_tailB (C := C) (H0 := H) (H := H1) hp1 (hf.defeq H1 (hp.trans hp1) 0 u p (by decide)) vrR _ (by decide)
    ⟨rfl, rfl, by venv, by venv, trivial⟩

theorem sal_spec {mode : ConLeche.CheckMode} {C : Ctx} (hok : CtxOK C) (hf : ChkFns σ mode C) (hc : VarCodes C)
    (n : NIdx) (v : EIdx) : ∀ (L : List EIdx) (w : BitVec 64) (H : List (BitVec 64)) (s : AState), C.H <+: H →
      EList C.HB H w L →
      SpecR (σ := σ) (Pre (ctxH C H) s (salParams.zip [Enc.idxW n, Enc.idxW v, w])) (salBody C) s (ofListProofsAt n v L)
        (PostQ (ctxH C H) (fun L' w H' => EList C.HB H' w L')) := by
  have hloc : ∀ H, ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
      PostQ (ctxH C H) (fun L' w H' => EList C.HB H' w L') a w s' st →
      PostQ (ctxH C H) (fun L' w H' => EList C.HB H' w L') a w s' { st with locals := L } :=
    fun _ _ _ _ _ _ ⟨H', hp, hl, hsr⟩ => ⟨H', hp, hl, sr_of_eq hsr rfl rfl rfl rfl⟩
  intro L
  induction L with
  | nil =>
    intro w H s hp hl
    refine specR_prologue (hloc H) (Knot.params_none _ [vrO, vrR, vrT] salParams _ (by decide) (by decide)) ?_
    simp only [EList] at hl; subst hl
    refine specR_ifZ vrL (by venv) ?_
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | cons p L ih =>
    intro w H s hp hl
    refine specR_prologue (hloc H) (Knot.params_none _ [vrO, vrR, vrT] salParams _ (by decide) (by decide)) ?_
    obtain ⟨o, w', rfl, h0, h1, hL⟩ := hl
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    refine specR_ifNZ vrL (w := cellA C o) (by venv) (cell_ne hok hHN h0) ?_
    refine specR_ldCI (C := ctxH C H) vrO vrL o 0 _ (by decide) (by venv) h0 ?_
    unfold ofListProofsAt
    refine specR_fnK (hf.sa H hp n v p) vrR _ (by decide) ⟨rfl, by venv, by venv, by venv, trivial⟩ (fun p' s1 H1 hp1 => ?_)
    refine specR_ldCI (C := ctxH C H1) vrT vrL o 1 _ (by decide) (by venv) (get_prefix h1 hp1) ?_
    refine specR_fnQ (C := ctxH C H1) (vs := [Enc.idxW n, Enc.idxW v, w']) (Q := fun L' w H' => EList C.HB H' w L')
      (fn_of salParams _ hc.sal (by decide) rfl
        (fun s => ih w' H1 s (hp.trans hp1) (eList_mono hp1 _ _ hL))) vrT _ (by decide)
      ⟨by venv, by venv, by venv, trivial⟩ (fun L' wl s2 H2 hp2 hl2 => ?_)
    refine specR_alloc2I (ctxOK_H hok H2) vrO (vv vrR) (vv vrT) (Enc.idxW p') wl (by decide) (fun _ => by venv)
      (fun _ => by venv) (fun H3 ws hp3 hws => ?_)
    obtain ⟨g0, g1⟩ := img2_get H3 ws (Enc.idxW p') wl hws
    have h4 := img2_prefix H3 ws (Enc.idxW p') wl hws
    have hp23 : H2 <+: _ := (hp3 : H2 <+: H3).trans h4
    exact specR_returnI _ (cellA C H3.length) (by simp [Env.get_cons]; rfl) (fun t ht =>
      ⟨_, (List.IsPrefix.trans hp1 hp2).trans hp23, ⟨H3.length, wl, rfl, g0, g1, eList_mono hp23 _ _ hl2⟩,
        sr_of_eq ht.sr rfl rfl rfl rfl⟩)

theorem var_fn (ra : ConPanqueque.Hash.RuntimeAssumptions) {mode : ConLeche.CheckMode} {C : Ctx} (hok : CtxOK C)
    (hPf : PinsFull C.pins) (hf : ChkFns σ mode C) (hc : VarCodes C) {H : List (BitVec 64)} (hp : C.H <+: H)
    (str has : Bool) (L : List (List EIdx × EIdx)) (op : OpPins) (sps : List EIdx) (wL wO wP : BitVec 64)
    (hL : StList C.HB H wL L) (hO : OpCell C.HB H wO op) (hP : EList C.HB H wP sps)
    (hn : ∀ st, st ∈ L → st.1.length < 2 ^ 62) :
    Fn (σ := σ) (ctxH C H) fVar [wL, wO, wP, boolW str, boolW has] (variantG mode C.fe str has L op sps) (PostB (ctxH C H)) := by
  refine fn_of varParams _ hc.var (by decide) rfl (fun s => ?_)
  refine specR_prologue (postB_locals _) (Knot.params_none _ [vrR, vrT, vrN] varParams _ (by decide) (by decide)) ?_
  obtain ⟨pin, prf, tp⟩ := op
  obtain ⟨o, w1, w2, rfl, h0, -, -, h2, hT⟩ := hO
  refine specR_ldCI (C := ctxH C H) vrT vrO o 2 _ (by decide) (by venv) h2 ?_
  refine specR_ldCI (C := ctxH C H) vrN vrO o 0 _ (by decide) (by venv) h0 ?_
  unfold variantG
  refine specR_fnB (C := ctxH C H) (vs := [wL, wP]) (fn_of pgsParams _ hc.chk.pgs (by decide) rfl
    (fun s => pgs_spec hok hf hc.chk L sps wL wP H s hp hL hP)) vrR _ (by decide) ⟨by venv, by venv, trivial⟩
    (fun b s1 H1 hp1 => ?_)
  refine specR_guardNI (C := C) hp1 vrR get_cons_eq (fun _ => ?_)
  refine specR_fnB (C := ctxH C H1) (hf.tpgs H1 (hp.trans hp1) tp w2 (tpList_mono hp1 _ _ hT)) vrR _ (by decide)
    ⟨by venv, trivial⟩ (fun b s2 H2 hp2' => ?_)
  have hp2 : H <+: H2 := List.IsPrefix.trans hp1 hp2'
  refine specR_guardNI (C := C) hp2 vrR get_cons_eq (fun _ => ?_)
  refine specR_fnB (C := ctxH C H2) (pg_fn hf hc (hp.trans hp2) has pin) vrR _ (by decide)
    ⟨by venv, by venv, trivial⟩ (fun b s3 H3 hp3' => ?_)
  have hp3 : H <+: H3 := List.IsPrefix.trans hp2 hp3'
  refine specR_guardNI (C := C) hp3 vrR get_cons_eq (fun _ => ?_)
  refine specR_fnB (C := ctxH C H3) (hf.ctp H3 (hp.trans hp3) tp w2 (tpList_mono hp3 _ _ hT)) vrR _ (by decide)
    ⟨by venv, trivial⟩ (fun b s4 H4 hp4' => ?_)
  have hp4 : H <+: H4 := List.IsPrefix.trans hp3 hp4'
  refine specR_guardNI (C := C) hp4 vrR get_cons_eq (fun _ => ?_)
  refine specR_fnB (C := ctxH C H4) (pd_fn hok hf hc (hp.trans hp4) has pin) vrR _ (by decide)
    ⟨by venv, by venv, trivial⟩ (fun b s5 H5 hp5' => ?_)
  have hp5 : H <+: H5 := List.IsPrefix.trans hp4 hp5'
  refine specR_guardNI (C := C) hp5 vrR get_cons_eq (fun _ => ?_)
  exact specR_tailB (C := C) (H0 := H) (H := H5) hp5 (vs := [wL, wP, boolW str]) (fn_of cksParams _ hc.chk.cks (by decide) rfl
    (fun s => cks_spec ra hok hPf hf hc.chk str L sps wL wP H5 s (hp.trans hp5) (stList_mono hp5 _ _ hL)
      (eList_mono hp5 _ _ hP) hn)) vrR _ (by decide) ⟨by venv, by venv, by venv, trivial⟩

theorem eq_w {i k : Nat} (hi : i < 2 ^ 64) (hk : k < 2 ^ 64) :
    (if Flapjack.Compiler.Encoders.Asm.wordCmpHOL .equal (BitVec.ofNat 64 i) (BitVec.ofNat 64 k) then (1 : BitVec 64) else 0)
      = boolW (i == k) := by
  by_cases h : i = k
  · subst h; simp [boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
  · have : BitVec.ofNat 64 i ≠ BitVec.ofNat 64 k := fun e => h (by
      have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega)
    simp [boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, h, this]

theorem ne_w {i k : Nat} (hi : i < 2 ^ 64) (hk : k < 2 ^ 64) :
    (if Flapjack.Compiler.Encoders.Asm.wordCmpHOL .notEqual (BitVec.ofNat 64 i) (BitVec.ofNat 64 k) then (1 : BitVec 64) else 0)
      = boolW (i != k) := by
  by_cases h : i = k
  · subst h; simp [boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
  · have : BitVec.ofNat 64 i ≠ BitVec.ofNat 64 k := fun e => h (by
      have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega)
    simp [boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, h, this]

theorem cl_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) {mode : ConLeche.CheckMode} {C : Ctx} (hok : CtxOK C)
    (hPf : PinsFull C.pins) (hf : ChkFns σ mode C) (hc : VarCodes C) (i : Nat) (hi : i < 11) (c : NIdx) (v : EIdx)
    (L : List (List EIdx × EIdx)) (hn : ∀ st, st ∈ L → st.1.length < 2 ^ 62) (err : CheckError) :
    ∀ (S : List INatOpPinSet) (wL w : BitVec 64) (H : List (BitVec 64)) (s : AState), C.H <+: H →
      StList C.HB H wL L → SetsRep C.HB H w S →
      SpecR (σ := σ) (Pre (ctxH C H) s (clParams.zip [wL, w, BitVec.ofNat 64 i, Enc.idxW c, Enc.idxW v])) clBody s
        (loopG mode C.fe i c v L err S) (PostU (ctxH C H))
  | [], wL, w, H, s, hp, hL, hS => by
    refine specR_prologue (postU_locals _) (Knot.params_none _ [vrO, vrP, vrR] clParams _ (by decide) (by decide)) ?_
    simp only [SetsRep] at hS; subst hS
    exact specR_ifZ vrW (by venv) specR_hangI
  | ps :: S, wL, w, H, s, hp, hL, hS => by
    refine specR_prologue (postU_locals _) (Knot.params_none _ [vrO, vrP, vrR] clParams _ (by decide) (by decide)) ?_
    obtain ⟨o, w1, w', rfl, h0, hops, h1, hS'⟩ := hS
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    refine specR_ifNZ vrW (w := cellA C o) (by venv) (cell_ne hok hHN h0) ?_
    refine specR_ldCI (C := ctxH C H) vrO vrW o 0 _ (by decide) (by venv) h0 ?_
    have hi' : i < (opsOf ps).length := hi
    refine specR_callPv (C := ctxH C H) vrO fNth [ntW, ntI] [vv vrO, vv vrI] nthBody
      [w1, BitVec.ofNat 64 i] ((opsOf ps)[i]'hi') (by decide) rfl (by decide) hc.nth
      ⟨by venv, by venv, trivial⟩
      (PostOp (ctxH C H)) (fun a w _ H' => H' = H ∧ OpCell C.HB H w a)
      (fun a w s' st ⟨hw, hsr⟩ => ⟨H, List.prefix_refl _, ⟨rfl, hw⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [ntW, ntI] _ rfl hlk)
        (nth_spec (ctxH C H) (ctxOK_H hok H) hc.nth i (opsOf ps) w1 s hi' (by omega) hops))
      (fun wp H' _ ⟨eH, hcell⟩ => ?_)
    subst H'
    unfold loopG
    rw [show (opsOf ps)[i]! = (opsOf ps)[i]'hi' from getElem!_pos (opsOf ps) i hi']
    generalize (opsOf ps)[i]'hi' = op at hcell ⊢
    have hcell' := hcell
    obtain ⟨pin, prf, tp⟩ := op
    obtain ⟨oc, wPrf, wTp, rfl, c0, c1, cPrf, c2, cTp⟩ := hcell'
    refine specR_ldCI (C := ctxH C H) vrP vrO oc 1 _ (by decide) (by venv) c1 ?_
    -- the variant and the rest of the sets, once the proofs are at `wP`
    have hrest : ∀ (H1 : List (BitVec 64)) (s1 : AState) (Γ1 : Env) (sps : List EIdx) (wP : BitVec 64), H <+: H1 →
        EList C.HB H1 wP sps → Γ1.get vrS = some wL → Γ1.get vrW = some (cellA C o) →
        Γ1.get vrI = some (BitVec.ofNat 64 i) → Γ1.get vrN = some (Enc.idxW c) → Γ1.get vrV = some (Enc.idxW v) →
        Γ1.get vrO = some (cellA C oc) → Γ1.get vrP = some wP →
        SpecR (σ := σ) (Inv (ctxH C H1) s1 Γ1 [] (ctxLocals ++ [vrO, vrP, vrR])) clRest s1
          (variantG mode C.fe (i == 8) (i != 10) L (pin, prf, tp) sps >>= fun b =>
            if b = true then pure () else loopG mode C.fe i c v L err S) (PostU (ctxH C H)) := by
      intro H1 s1 Γ1 sps wP hp1 hsp gS gW gI gN gV gO gP
      unfold clRest
      refine specR_fnB (C := ctxH C H1) (var_fn ra hok hPf hf hc (hp.trans hp1) (i == 8) (i != 10) L (pin, prf, tp) sps wL
        (cellA C oc) wP (stList_mono hp1 _ _ hL) (opCell_mono hp1 _ _ hcell) hsp hn) vrR _ (by decide)
        ⟨(sev_vv _ _).trans gS, (sev_vv _ _).trans gO, (sev_vv _ _).trans gP,
          by simp only [sev, sev_vv, gI]; exact congrArg some (eq_w (by omega) (by decide)),
          by simp only [sev, sev_vv, gI]; exact congrArg some (ne_w (by omega) (by decide)), trivial⟩
        (fun b s2 H2 hp2' => ?_)
      have hp2 : H <+: H2 := List.IsPrefix.trans hp1 hp2'
      cases b
      · refine specR_ifZ vrR get_cons_eq ?_
        refine specR_ldCI (C := ctxH C H2) vrO vrW o 1 _ (by decide) (by rw [get_cons_ne (by decide)]; exact gW)
          (get_prefix h1 hp2) ?_
        simp only [Bool.false_eq_true, ite_false]
        refine specR_congr (m' := loopG mode C.fe i c v L err S >>= fun x => pure x) (by simp) ?_
        refine specR_fnQ (C := ctxH C H2) (vs := [wL, w', BitVec.ofNat 64 i, Enc.idxW c, Enc.idxW v])
          (Q := fun _ _ _ => True) (fn_of clParams _ hc.self (by decide) rfl
            (fun s => specR_mono (cl_spec ra hok hPf hf hc i hi c v L hn err S wL w' H2 s (hp.trans hp2)
              (stList_mono hp2 _ _ hL) (setsRep_mono hp2 _ _ hS')) (fun _ h => h)
              (fun _ _ _ _ ⟨H', hp', hsr⟩ => ⟨H', hp', trivial, hsr⟩))) vrR _ (by decide)
          ⟨by simp +decide [Env.get_cons, gS], by simp +decide [Env.get_cons], by simp +decide [Env.get_cons, gI],
            by simp +decide [Env.get_cons, gN], by simp +decide [Env.get_cons, gV], trivial⟩
          (fun _ _ s3 H3 hp3 _ => ?_)
        exact specR_returnI _ 0 rfl (fun t ht => ⟨H3, List.IsPrefix.trans hp2 hp3, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
      · refine specR_ifNZ vrR (w := 1) get_cons_eq (by decide) ?_
        exact specR_returnI _ 0 rfl (fun t ht => ⟨H2, hp2, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    refine specR_ifI _ (boolW (i == 8)) ?_ (fun h => ?_) (fun h => ?_)
    · have gI : Env.get ((vrP, wPrf) :: (vrO, C.HB + BitVec.ofNat 64 (8 * oc)) :: (vrO, w1) :: (ctxEnv (ctxH C H) ++
          clParams.zip [wL, C.HB + BitVec.ofNat 64 (8 * o), BitVec.ofNat 64 i, Enc.idxW c, Enc.idxW v])) vrI =
          some (BitVec.ofNat 64 i) := by venv
      simp only [sev, sev_vv]
      rw [gI]
      exact congrArg some (eq_w (by omega) (by decide))
    · have e : (i == 8) = true := by revert h; cases (i == 8) <;> simp [boolW]
      rw [show proofsG i c v prf = pure prf from by unfold proofsG; rw [e]; rfl, pure_bind]
      refine hrest H s _ prf wPrf (List.prefix_refl _) cPrf ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals venv
    · have e : (i == 8) = false := by revert h; cases (i == 8) <;> simp [boolW]
      rw [show proofsG i c v prf = ofListProofsAt c v prf from by unfold proofsG; rw [e]; rfl]
      refine specR_fnQ (C := ctxH C H) (vs := [Enc.idxW c, Enc.idxW v, wPrf]) (Q := fun L' w H' => EList C.HB H' w L')
        (fn_of salParams _ hc.sal (by decide) rfl
          (fun s => sal_spec hok hf hc c v prf wPrf H s hp cPrf)) vrP _ (by decide)
        ⟨by venv, by venv, by venv, trivial⟩ (fun sps wP s1 H1 hp1 hsp => ?_)
      refine hrest H1 s1 _ sps wP hp1 hsp ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals venv

end

end ConPanqueque.T.Decl
