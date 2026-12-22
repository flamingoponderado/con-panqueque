import ConPanqueque.T.Decl.Stmts
import ConPanqueque.T.Decl.Towers
import ConPanqueque.T.Decl.CertEqs
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# The string, `String.ofList` and byte operation gates

`strCertPin(w)`, `ofListEnvOk(o, ok2)`, `ofListGateAt(c, v, o, ok2, w)` and the byte
operations' `byteOpGuard(c)`, `byteOpStored(c, n, ty)`, `byteOpAt2(c, n, ty)`, `byteOpAt(c, v)`.

The functions named `…2` read the environment with the gate's own definition pushed (`fe'`): the program's
environment is the one without it, and the two agree at the pins read (`AgreeOn`).  Every other function reads
the program's environment.  They stop where con-ron rejects.
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.Decl.Gen ConPanqueque.T.Str
open ConPanqueque.V.Enc

set_option autoImplicit false

def gtC := ofString "gt_c"
def gtV := ofString "gt_v"
def gtO := ofString "gt_o"
def gtK := ofString "gt_k"
def gtN := ofString "gt_n"
def gtT := ofString "gt_t"
def fScp := ofString "strCertPin"
def fOle := ofString "ofListEnvOk"
def fOla := ofString "ofListGateAt"
def fBog := ofString "byteOpGuard"
def fBos := ofString "byteOpStored"
def fBo2 := ofString "byteOpAt2"
def fBoa := ofString "byteOpAt"
def gSubs := ofString "substConst0Pairs"

/-- Stop unless `x` holds. -/
def orStop (x : MlS) (rest : ProgHOL 64) : ProgHOL 64 := .ite (.cmp .equal (vv x) (.const 0)) hang rest

def scpBody : ProgHOL 64 := prologue [gtX] <|
  callX gtX fSce [] <| orStop gtX <| orStop gtW <|
  callX gtX fStrSt [] <| callX gtX fCl [vv gtX, vv gtW, .const 8, .const 0, .const 0] (.return (.const 0))

def oleParams : List MlS := [gtO, gtK]
def oleBody (C : Ctx) : ProgHOL 64 := prologue egL <|
  it0P C PIN_CHAR 6 shSort <| callX egR fCtw [] <| orF egR <| orF gtK <|
  .ite (.cmp .equal (vv gtO) (.const 0)) (callX egR fCne [] (.return (vv egR))) <|
  callX egR fStrTbl [] <| orF egR <| callX egR fSce [] (.return (vv egR))

def olaParams : List MlS := [gtC, gtV, gtO, gtK, gtW]
def olaBody : ProgHOL 64 := prologue [gtX, gtA, gtB] <|
  callX gtX fOle [vv gtO, vv gtK] <| orStop gtX <| orStop gtW <|
  .ite (.cmp .equal (vv gtO) (.const 0))
    (callX gtX fConSt [vv gtV] <|
     callX gtX fCl [vv gtX, vv gtW, .const 10, vv gtC, vv gtV] (.return (.const 0)))
    (callX gtX fOflBy [vv gtV] <| ldC gtA gtX 0 <| ldC gtB gtX 1 <|
     callX gtX fD [.const (BitVec.ofNat 64 checkFuel), .const 1, vv gtA, vv gtB] <| orStop gtX <|
     callX gtX fOflSt [vv gtV] <|
     callX gtX fCl [vv gtX, vv gtW, .const 9, vv gtC, vv gtV] (.return (.const 0)))

/-- The parts of the gates that are proved elsewhere. -/
structure GateFns (σ : Type) (mode : ConLeche.CheckMode) (C : Ctx) : Prop where
  chk : ChkFns σ mode C
  nat : NatShapes σ C
  byte : ByteShapes σ C
  subs : ∀ H, C.H <+: H → ∀ n r L w, PairList C.HB H w L →
    Fn (σ := σ) (ctxH C H) gSubs [Enc.idxW n, Enc.idxW r, w] (substConst0Pairs n r L) (PostPL (ctxH C H))

structure GateCodes (C : Ctx) : Prop where
  eg : EgCodes C
  tow : TowCodes C
  st : StmtCodes C
  var : VarCodes C
  ceq : C.code.lookup fCeq = some (ceqParams.map (fun p => (p, ShapeHOL.one)), ceqBody, .one)
  scp : C.code.lookup fScp = some ([(gtW, .one)], scpBody, .one)
  ole : C.code.lookup fOle = some (oleParams.map (fun p => (p, ShapeHOL.one)), oleBody C, .one)
  ola : C.code.lookup fOla = some (olaParams.map (fun p => (p, ShapeHOL.one)), olaBody, .one)

/-- The handle at word `0`: the arguments the string certificates do not read. -/
def zI {k : IdxKind} : Idx k := ⟨0⟩

macro "genv" : tactic => `(tactic| (
  simp +decide [sev, Env.get, ctxEnv, ceqParams, oleParams, olaParams] <;> try rfl))

section
variable {σ : Type}

/-- The program stops where the twin would go on with a false guard. -/
theorem specR_orStop {α : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64} {b : Bool}
    {m1 m2 : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (x : MlS) (hx : Γ.get x = some (boolW b))
    (h : b = true → SpecR (Inv C s Γ M D) rest s m2 R) :
    SpecR (Inv C s Γ M D) (orStop x rest) s (if (!b) = true then m1 else m2) R := by
  cases b
  · exact specR_ifZ x hx specR_hangI
  · exact specR_ifNZ x (w := 1) hx (by decide) (h rfl)

/-- The certificates' loop as a callee, at a word that is `0` (the program has stopped before) or the sets'. -/
theorem cl_fn (ra : ConPanqueque.Hash.RuntimeAssumptions) {mode : ConLeche.CheckMode} {C : Ctx} (hok : CtxOK C)
    (hf : ChkFns σ mode C) (hc : VarCodes C) (i : Nat) (hi : i < 11) (c : NIdx) (v : EIdx)
    (L : List (List EIdx × EIdx)) (hn : ShortSt L) (err : CheckError) (S : List INatOpPinSet) (wL w : BitVec 64)
    (H : List (BitVec 64)) (hp : C.H <+: H) (hL : StList C.HB H wL L) (hS : SetsRep C.HB H w S) :
    Fn (σ := σ) (ctxH C H) fCl [wL, w, BitVec.ofNat 64 i, Enc.idxW c, Enc.idxW v] (loopG mode C.fe i c v L err S)
      (PostU (ctxH C H)) :=
  fn_of clParams _ hc.self (by decide) rfl (fun s =>
    cl_spec ra hok hok.pinsRel.1 hf hc i hi c v L hn err S wL w H s hp hL hS)

/-- Call a check with no value, then return `0`. -/
theorem specR_endU {C : Ctx} {H0 H : List (BitVec 64)} (hp : H0 <+: H) {f : MlS} {vs : List (BitVec 64)} {m : AM Unit}
    (hf : Fn (σ := σ) (ctxH C H) f vs m (PostU (ctxH C H))) {s : AState} {Γ : Env} {M : Mem} {D : List MlS}
    (x : MlS) (es : List (ExpHOL 64)) (hx : x ∈ D) (hes : EvAll (fun e v => sev Γ e = some v) es vs) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) (callX x f es (.return (.const 0))) s m (PostU (ctxH C H0)) := by
  refine specR_congr (m' := m >>= fun b => pure b) (by simp) ?_
  obtain ⟨ps, B, h1, h2, h3, h4⟩ := hf
  exact specR_fnQ (C := ctxH C H) (Q := fun _ _ _ => True) ⟨ps, B, h1, h2, h3, fun s u hu hlk =>
    specR_mono (h4 s u hu hlk) (fun _ h => h) (fun _ _ _ _ ⟨H', h1, h2⟩ => ⟨H', h1, trivial, h2⟩)⟩ x es hx hes
    (fun _ _ s' H' hp' _ => specR_returnI _ 0 rfl (fun t ht => ⟨H', hp.trans hp', sr_of_eq ht.sr rfl rfl rfl rfl⟩))

/-- **`checkStrCertPin`** (the UTF-8 certificates, at the declaration storing the last string constant). -/
theorem scp_fn (ra : ConPanqueque.Hash.RuntimeAssumptions) {mode : ConLeche.CheckMode} {C : Ctx} (hok : CtxOK C)
    (hf : GateFns σ mode C) (hc : GateCodes C) (pins : List INatOpPinSet) (w : BitVec 64) (H : List (BitVec 64))
    (hp : C.H <+: H) (hS : w = 0 ∨ SetsRep C.HB H w pins) :
    Fn (σ := σ) (ctxH C H) fScp [w] (checkStrCertPin mode pins C.fe) (PostU (ctxH C H)) := by
  refine fn_of [gtW] _ hc.scp (by decide) rfl (fun s => ?_)
  refine specR_prologue (postU_locals _) (Knot.params_none _ _ [gtW] _ (by decide) (by decide)) ?_
  unfold checkStrCertPin
  refine specR_fnB (C := ctxH C H) (sce_fn hok hc.eg hf.nat hf.byte hp) gtX _ (by decide) trivial (fun b s1 H1 hp1 => ?_)
  refine specR_orStop gtX get_cons_eq (fun _ => ?_)
  by_cases hw : w = 0
  · subst hw; exact specR_ifZ gtW (by genv) specR_hangI
  have hS' : SetsRep C.HB H w pins := hS.resolve_left hw
  refine specR_ifNZ gtW (w := w) (by genv) hw ?_
  refine specR_fnQ (C := ctxH C H1) (strSt_fn ra hok hc.st H1) gtX _ (by decide) trivial (fun L wL s2 H2 hp2 hq => ?_)
  obtain ⟨hL, hV, hSh⟩ := hq
  have hp12 : H <+: H2 := List.IsPrefix.trans hp1 hp2
  rw [checkStrCertLoop_eq mode C.fe L hV zI zI]
  exact specR_endU (C := C) (H0 := H) (H := H2) hp12 (cl_fn ra hok hf.chk hc.var 8 (by decide) zI zI _ hSh _ pins wL w H2 (hp.trans hp12) hL
    (setsRep_mono hp12 _ _ hS')) gtX _ (by decide) ⟨by genv, by genv, rfl, rfl, rfl, trivial⟩

/-! ## The `String.ofList` gate -/

theorem specR_orF {C : Ctx} {H0 H : List (BitVec 64)} (hp : H0 <+: H) {s : AState} {Γ : Env} {M : Mem} {D : List MlS}
    {rest : ProgHOL 64} {b : Bool} {m : AM Bool} (x : MlS) (hx : Γ.get x = some (boolW b))
    (h : b = true → SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) rest s m (PostB (ctxH C H0))) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) (orF x rest) s (if (!b) = true then pure false else m) (PostB (ctxH C H0)) :=
  specR_guardNI hp x hx h

/-- **`ofListEnvOk`**, read at the environment without the definition. -/
theorem ole_fn (ra : ConPanqueque.Hash.RuntimeAssumptions) {mode : ConLeche.CheckMode} {C : Ctx} (hok : CtxOK C)
    (hf : GateFns σ mode C) (hc : GateCodes C) (o k : Bool) (H : List (BitVec 64)) (hp : C.H <+: H) :
    Fn (σ := σ) (ctxH C H) fOle [boolW o, boolW k] (ofListEnvOk C.fe o k) (PostB (ctxH C H)) := by
  refine fn_of oleParams _ hc.ole (by decide) rfl (fun s => ?_)
  refine specR_prologue (postB_locals _) (Knot.params_none _ _ oleParams _ (by decide) (by decide)) ?_
  simp only [ofListEnvOk, charTyOk, pinChar]
  refine specR_it0I hok hc.eg.it hp (List.prefix_refl _) (egD _) PIN_CHAR 6 (by decide) (by decide) hf.byte.sort rfl
    (fun H1 Γ1 s1 hp1 hG => ?_)
  have go : Γ1.get gtO = some (boolW o) := by rw [hG gtO (by decide)]; genv
  have gk : Γ1.get gtK = some (boolW k) := by rw [hG gtK (by decide)]; genv
  refine specR_fnB (C := ctxH C H1) (ctw_fn ra hok hc.tow H1) egR _ (by decide) trivial (fun b s2 H2 hp2 => ?_)
  have hp12 : H <+: H2 := List.IsPrefix.trans hp1 hp2
  refine specR_orF (C := C) hp12 egR get_cons_eq (fun _ => ?_)
  refine specR_orF (C := C) hp12 gtK (by rw [get_cons_ne (by decide)]; exact gk) (fun _ => ?_)
  cases o
  · refine specR_ifZ gtO (by rw [get_cons_ne (by decide)]; exact go) ?_
    exact specR_tailB (C := C) (H0 := H) (H := H2) hp12 (cne_fn hok hc.eg hf.nat (hp.trans hp12)) egR _ (by decide) trivial
  · refine specR_ifNZ gtO (w := 1) (by rw [get_cons_ne (by decide)]; exact go) (by decide) ?_
    simp only [ite_true]
    refine specR_fnB (C := ctxH C H2) (fn_of [] _ hc.tow.p.st (by decide) rfl
      (fun s => st_spec (ctxH C H2) (ctxOK_H hok H2) (partCodes_H hc.tow.p H2) s)) egR _ (by decide) trivial
      (fun b s3 H3 hp3 => ?_)
    have hp13 : H <+: H3 := List.IsPrefix.trans hp12 hp3
    refine specR_orF (C := C) hp13 egR get_cons_eq (fun _ => ?_)
    exact specR_tailB (C := C) (H0 := H) (H := H3) hp13 (sce_fn hok hc.eg hf.nat hf.byte (hp.trans hp13)) egR _ (by decide) trivial

/-- **`checkOfListGateAt`** at the stored value `v`. -/
theorem ola_fn (ra : ConPanqueque.Hash.RuntimeAssumptions) {mode : ConLeche.CheckMode} {C : Ctx} (hok : CtxOK C)
    (hf : GateFns σ mode C) (hc : GateCodes C) (pins : List INatOpPinSet) (c : NIdx) (v : EIdx) (o k : Bool)
    (hco : o = (c == C.pins.names[PIN_STRING_OF_LIST]!)) (w : BitVec 64) (H : List (BitVec 64)) (hp : C.H <+: H)
    (hS : w = 0 ∨ SetsRep C.HB H w pins) :
    Fn (σ := σ) (ctxH C H) fOla [Enc.idxW c, Enc.idxW v, boolW o, boolW k, w]
      (checkOfListGateAt mode pins C.fe c o k (some v)) (PostU (ctxH C H)) := by
  refine fn_of olaParams _ hc.ola (by decide) rfl (fun s => ?_)
  refine specR_prologue (postU_locals _) (Knot.params_none _ _ olaParams _ (by decide) (by decide)) ?_
  unfold checkOfListGateAt
  refine specR_fnB (C := ctxH C H) (ole_fn ra hok hf hc o k H hp) gtX _ (by decide) ⟨by genv, by genv, trivial⟩
    (fun b s1 H1 hp1 => ?_)
  refine specR_orStop gtX get_cons_eq (fun _ => ?_)
  by_cases hw : w = 0
  · subst hw; exact specR_ifZ gtW (by genv) specR_hangI
  have hS' : SetsRep C.HB H w pins := hS.resolve_left hw
  refine specR_ifNZ gtW (w := w) (by genv) hw ?_
  dsimp only
  cases o
  · refine specR_ifZ gtO (by genv) ?_
    simp only [Bool.false_eq_true, ite_false, pure_bind, Bool.not_true, ofListCertStmtsAt, pinStringOfList, bind_assoc]
    refine specR_pinRunT hok PIN_STRING_OF_LIST (by decide) ?_
    rw [← hco]
    simp only [Bool.false_eq_true, ite_false]
    refine specR_fnQ (C := ctxH C H1) (conSt_fn ra hok hc.st H1 v) gtX _ (by decide) ⟨by genv, trivial⟩
      (fun L wL s2 H2 hp2 hq => ?_)
    have hp12 : H <+: H2 := List.IsPrefix.trans hp1 hp2
    rw [checkOfListLoop_eq mode C.fe L c v false]
    exact specR_endU (C := C) (H0 := H) (H := H2) hp12 (cl_fn ra hok hf.chk hc.var 10 (by decide) c v _ hq.2 _ pins wL w H2 (hp.trans hp12) hq.1
      (setsRep_mono hp12 _ _ hS')) gtX _ (by decide) ⟨by genv, by genv, rfl, by genv, by genv, trivial⟩
  · refine specR_ifNZ gtO (w := 1) (by genv) (by decide) ?_
    simp only [ite_true]
    refine specR_fnQ (C := ctxH C H1) (oflBy_fn ra hok hc.st H1 v) gtX _ (by decide) ⟨by genv, trivial⟩
      (fun p wp s2 H2 hp2 hq => ?_)
    obtain ⟨lhs, rhs⟩ := p
    obtain ⟨q, w', rfl, h0, h1, -⟩ := hq
    have hp12 : H <+: H2 := List.IsPrefix.trans hp1 hp2
    refine specR_ldCI (C := ctxH C H2) gtA gtX q 0 _ (by decide) (by genv) h0 ?_
    refine specR_ldCI (C := ctxH C H2) gtB gtX q 1 _ (by decide) (by genv) h1 ?_
    dsimp only
    refine specR_fnB (C := ctxH C H2) (hf.chk.defeq H2 (hp.trans hp12) 1 lhs rhs (by decide)) gtX _ (by decide)
      ⟨rfl, rfl, by genv, by genv, trivial⟩ (fun r s3 H3 hp3 => ?_)
    refine specR_orStop gtX get_cons_eq (fun _ => ?_)
    have hp13 : H <+: H3 := List.IsPrefix.trans hp12 hp3
    simp only [ofListCertStmtsAt, pinStringOfList, bind_assoc]
    refine specR_pinRunT hok PIN_STRING_OF_LIST (by decide) ?_
    rw [← hco]
    simp only [ite_true]
    refine specR_fnQ (C := ctxH C H3) (oflSt_fn ra hok hc.st H3 v) gtX _ (by decide) ⟨by genv, trivial⟩
      (fun L wL s4 H4 hp4 hq => ?_)
    have hp14 : H <+: H4 := List.IsPrefix.trans hp13 hp4
    rw [checkOfListLoop_eq mode C.fe L c v true]
    exact specR_endU (C := C) (H0 := H) (H := H4) hp14 (cl_fn ra hok hf.chk hc.var 9 (by decide) c v _ hq.2 _ pins wL w H4 (hp.trans hp14) hq.1
      (setsRep_mono hp14 _ _ hS')) gtX _ (by decide) ⟨by genv, by genv, rfl, by genv, by genv, trivial⟩

end

end ConPanqueque.T.Decl
