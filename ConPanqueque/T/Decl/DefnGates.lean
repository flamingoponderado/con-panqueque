import ConPanqueque.T.Decl.GateWire
import ConPanqueque.T.Decl.StepDefn
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# The certificate gates at a definition record

`byteOpGate` and `ofListGate`: at a definition whose name is a byte array operation's, or `String.ofList` or
`Char.ofNat`, con-ron's `checkByteOp` and `checkOfListGate`; at every other name the environment passes through.
The twin pushes the definition, reads it back and pops it; the program reads the record's own words instead.
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.WC ConPanqueque.T.Decl.Gen
open ConPanqueque.V.Enc

set_option autoImplicit false

def dgN := ofString "dg_n"
def dgP := ofString "dg_p"
def dgL := ofString "dg_l"
def dgT := ofString "dg_t"
def dgK := ofString "dg_k"
def dgR := ofString "dg_r"
def dgA := ofString "dg_a"
def dgB := ofString "dg_b"
def dgLocals : List MlS := [dgN, dgP, dgL, dgT, dgK, dgR, dgA, dgB]
def fByo := ofString "byteOpGate"
def fOfg := ofString "ofListGate"
def fBon := ofString "byteOpName"
def fOgn := ofString "ofListGateName"

/-- The record's level-parameter count into `dgL` and its type into `dgT` (the constant value's cell in `npC`). -/
def cvP (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local dgP (.load .one (.op .add [vv npC, .const 8]))) <|
  .seq (.assign .local dgL (.load .one (vv dgP))) <|
  .seq (.assign .local dgT (.load .one (.op .add [vv npC, .const 16]))) rest

def byoBody (C : Ctx) : ProgHOL 64 := prologue dgLocals <|
  .seq (.assign .local dgN (.load .one (vv npC))) <|
  callX dgR fBon [vv dgN] <| orF dgR <| cvP <|
  callX dgR fBo2 [vv dgN, vv dgL, vv dgT] <| orStop dgR <|
  callX dgR fBoa [vv dgN, vv npV] (.return (.const 0))

def ofgRest : ProgHOL 64 := callX dgR fOla [vv dgN, vv npV, vv dgK, vv dgR, vv lpS] (.return (.const 0))

def ofgBody (C : Ctx) : ProgHOL 64 := prologue dgLocals <|
  .seq (.assign .local dgN (.load .one (vv npC))) <|
  callX dgR fOgn [vv dgN] <| orF dgR <| cvP <|
  ldPin C dgA PIN_STRING_OF_LIST <|
  .seq (.assign .local dgK (.cmp .equal (vv dgN) (vv dgA))) <|
  .ite (.cmp .equal (vv dgK) (.const 0))
    (ldPin C dgA PIN_NAT <| ldPin C dgB PIN_CHAR <| callX dgR Str.fArrowTy [vv dgL, vv dgT, vv dgA, vv dgB] ofgRest)
    (callX dgR Str.fSolTy [vv dgL, vv dgT] ofgRest)

/-- The gates' code. -/
structure DgCodes (mode : ConLeche.CheckMode) (C : Ctx) : Prop where
  w : GwCodes mode C
  bon : C.code.lookup fBon = some ([pmN].map (fun p => (p, ShapeHOL.one)), pinMemBody C byteOpPins, .one)
  ogn : C.code.lookup fOgn = some ([pmN].map (fun p => (p, ShapeHOL.one)), pinMemBody C ofListPins, .one)
  byo : C.code.lookup fByo = some (npParams.map (fun p => (p, ShapeHOL.one)), byoBody C, .one)
  ofg : C.code.lookup fOfg = some (dmParams.map (fun p => (p, ShapeHOL.one)), ofgBody C, .one)

section
variable {σ : Type}

theorem specR_cvPI {α : Type} {C : Ctx} {H : List (BitVec 64)} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (cv : IConstantVal) (q o : Nat)
    (hl : H[q + 1]? = some (cellA C o)) (ht : H[q + 2]? = some (Enc.idxW cv.type))
    (hb : BlkAt H o (cv.levelParams.map Enc.idxW)) (hD : dgP ∈ D ∧ dgL ∈ D ∧ dgT ∈ D)
    (hq : Γ.get npC = some (cellA C q))
    (h : SpecR (Inv (ctxH C H) s ((dgT, Enc.idxW cv.type) :: (dgL, BitVec.ofNat 64 cv.levelParams.length) ::
      (dgP, cellA C o) :: Γ) M D) rest s m R) :
    SpecR (Inv (ctxH C H) s Γ M D) (cvP rest) s m R := by
  refine UD.specR_heapLoadI' (C := ctxH C H) dgP _ (q + 1) _ hl hD.1 (by simp [sev, hq]; exact cellA_add8 C q) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H) dgL _ o _ (by have := hb.1; simp only [List.length_map] at this; exact this) hD.2.1 (by simp; rfl) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H) dgT _ (q + 2) _ ht hD.2.2
    (by simp +decide [sev, Env.get, hq]; exact cellA_add_ofNat C q 2) ?_
  exact h

/-- Go on at the environment the twin has after its temporary push and pop. -/
theorem specR_feBackI {α : Type} {C : Ctx} {H : List (BitVec 64)} (ci : IConstantInfo) {s : AState} {Γ : Env} {M : Mem}
    {D : List MlS} {c : ProgHOL 64} {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop}
    (h : SpecR (Inv (ctxH (ctxFe C (feBack C.fe ci)) H) s Γ M D) c s m R) : SpecR (Inv (ctxH C H) s Γ M D) c s m R := fun t ht =>
  h t ⟨sr_fe (C := ctxH C H) ht.sr rfl (envDen_congr (feBack_find C.fe ci) (feBack_findTable C.fe ci) ht.sr.envd), ht.env,
    ht.mem, ht.decl⟩

/-- The name test: at another name the environment is handed on. -/
theorem specR_nameTest {C : Ctx} (hok : CtxOK C) {f : MlS} {is : List Nat} (hi : ∀ i ∈ is, i < pinCount)
    (hc : C.code.lookup f = some ([pmN].map (fun p => (p, ShapeHOL.one)), pinMemBody C is, .one)) {ns : AM (List NIdx)}
    (hns : ∀ s : AState, s.pins = C.pins → ns s = .ok (is.map (fun i => C.pins.names[i]!), s)) (n : NIdx) {s : AState}
    {Γ : Env} {D : List MlS} (hD : dgR ∈ D) (hn : Γ.get dgN = some (Enc.idxW n)) {rest : ProgHOL 64} {A : AM IFEnv}
    (h : ∀ H1, C.H <+: H1 → pinMem C is n = true →
      SpecR (Inv (σ := σ) (ctxH C H1) s ((dgR, 1) :: Γ) [] D) rest s A (PostNP C)) {M : Mem} :
    SpecR (σ := σ) (Inv C s Γ M D) (callX dgR f [vv dgN] <| orF dgR rest) s
      (ns >>= fun l => if l.contains n = true then A else pure C.fe) (PostNP C) := by
  refine specR_atEntry fun t0 ht0 => ?_
  refine specR_runBind (hns s ht0.sr.pins) ?_
  show SpecR _ _ s (if pinMem C is n = true then A else pure C.fe) _
  refine specR_callPure (C := C) dgR f [pmN] [vv dgN] (pinMemBody C is) [Enc.idxW n] (pinMem C is n) (by decide) rfl hD hc
    ⟨hn, trivial⟩ (PostB C) (fun b w _ _ => w = boolW b)
    (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [pmN] _ rfl hlk) (pinMem_spec C hok is hi s n))
    (fun w H1 hp1 hw => ?_)
  subst hw
  cases e : pinMem C is n
  · refine specR_ifZ dgR (by simp [boolW]) ?_
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H1, hp1, sr_of_eq ht.sr rfl rfl rfl rfl, fun _ => rfl, fun _ => rfl, rfl,
      rfl, rfl⟩)
  · refine specR_ifNZ dgR (w := 1) (by simp [boolW]) (by decide) ?_
    exact h H1 hp1 e

/-! ### The code at the next record's context -/

/-- `ctxNewT` with the store floor replaced too. -/
def ctxNewS (C : Ctx) (St : EStore) (fe : IFEnv) (EH : List (BitVec 64)) (envM tblM : Std.HashMap NIdx (BitVec 64))
    (H : List (BitVec 64)) : Ctx := { C with fe := fe, EH := EH, envM := envM, tblM := tblM, H := H, St := St }

section
variable (C : Ctx) (St : EStore) (fe : IFEnv) (EH : List (BitVec 64)) (envM tblM : Std.HashMap NIdx (BitVec 64)) (H : List (BitVec 64))

theorem elP_new : ∀ (L : List Nat) (r : ProgHOL 64), elP (ctxNewS C St fe EH envM tblM H) L r = elP C L r
  | [], _ => rfl
  | _ :: L, _ => elP_new L _
theorem stP_new : ∀ (L : List StR) (r : ProgHOL 64), stP (ctxNewS C St fe EH envM tblM H) L r = stP C L r
  | [], _ => rfl
  | (hs, c) :: L, r => by simp only [stP]; rw [elP_new, stP_new L]; rfl
theorem prP_new : ∀ (L : List (Nat × Nat)) (r : ProgHOL 64), prP (ctxNewS C St fe EH envM tblM H) L r = prP C L r
  | [], _ => rfl
  | _ :: L, _ => prP_new L _
theorem nodeP_new (o : Op) (r : ProgHOL 64) : nodeP (ctxNewS C St fe EH envM tblM H) o r = nodeP C o r := by cases o <;> rfl
theorem opsP_new : ∀ (L : List Op) (k : Nat) (r : ProgHOL 64), opsP (ctxNewS C St fe EH envM tblM H) k L r = opsP C k L r
  | [], _, _ => rfl
  | o :: L, k, r => by simp only [opsP]; rw [nodeP_new, opsP_new L]
theorem bld_new {α : Type} (ps : List MlS) (g : G α) (out : α → ProgHOL 64) : bldBody (ctxNewS C St fe EH envM tblM H) ps g out = bldBody C ps g out := by
  unfold bldBody; dsimp only; rw [opsP_new]; rfl
theorem outS_new : outS (ctxNewS C St fe EH envM tblM H) = outS C := funext fun L => stP_new C St fe EH envM tblM H L _
theorem outP_new : outP (ctxNewS C St fe EH envM tblM H) = outP C := funext fun L => prP_new C St fe EH envM tblM H L _

end

/-- The builders' code at another record's context (their bodies are too long for `ctx_tr`). -/
theorem stmtCodes_new {C : Ctx} (h : StmtCodes C) (St : EStore) (fe : IFEnv) (EH : List (BitVec 64))
    (envM tblM : Std.HashMap NIdx (BitVec 64)) (H : List (BitVec 64)) : StmtCodes (ctxNewS C St fe EH envM tblM H) where
  gen := by ctx_tr h.gen
  str := by rw [bld_new, outS_new]; exact h.str
  ofl := by rw [bld_new, outS_new]; exact h.ofl
  con := by rw [bld_new, outS_new]; exact h.con
  oflBy := by rw [bld_new, outP_new]; exact h.oflBy
  szE := by rw [bld_new, outP_new]; exact h.szE
  gtE := by rw [bld_new, outP_new]; exact h.gtE
  onE := by rw [bld_new, outP_new]; exact h.onE
  szT := by rw [bld_new]; exact h.szT
  gtT := by rw [bld_new]; exact h.gtT
  onT := by rw [bld_new]; exact h.onT

set_option maxRecDepth 8000 in
theorem byteCodes_new {C : Ctx} (h : ByteCodes C) (St : EStore) (fe : IFEnv) (EH : List (BitVec 64))
    (envM tblM : Std.HashMap NIdx (BitVec 64)) (H : List (BitVec 64)) : ByteCodes (ctxNewS C St fe EH envM tblM H) :=
  ⟨⟨by ctx_tr h.g.eg, by ctx_tr h.g.tow, stmtCodes_new h.g.st St fe EH envM tblM H, by ctx_tr h.g.var, h.g.ceq,
    h.g.scp, h.g.ole, h.g.ola⟩, h.bog, h.bos, h.bo2, h.boa⟩

set_option maxRecDepth 8000 in
theorem gwCodes_newS {mode : ConLeche.CheckMode} {C : Ctx} (h : GwCodes mode C) {fe : IFEnv}
    (hb : fe.base.lits = C.fe.base.lits) (St : EStore) (EH : List (BitVec 64)) (envM tblM : Std.HashMap NIdx (BitVec 64))
    (H : List (BitVec 64)) : GwCodes mode (ctxNewS C St fe EH envM tblM H) where
  lp := by rw [← fe_setLits hb]; ctx_tr h.lp
  ss := by ctx_tr h.ss
  ls := by ctx_tr h.ls
  zw := h.zw
  u8 := h.u8
  sol := h.sol
  by_ := byteCodes_new h.by_ St fe EH envM tblM H

theorem gwCodes_new {mode : ConLeche.CheckMode} {C : Ctx} (h : GwCodes mode C) {fe : IFEnv}
    (hb : fe.base.lits = C.fe.base.lits) (EH : List (BitVec 64)) (envM tblM : Std.HashMap NIdx (BitVec 64))
    (H : List (BitVec 64)) : GwCodes mode (ctxNewT C fe EH envM tblM H) :=
  gwCodes_newS h hb C.St EH envM tblM H

theorem dgCodes_newS {mode : ConLeche.CheckMode} {C : Ctx} (h : DgCodes mode C) {fe : IFEnv}
    (hb : fe.base.lits = C.fe.base.lits) (St : EStore) (EH : List (BitVec 64)) (envM tblM : Std.HashMap NIdx (BitVec 64))
    (H : List (BitVec 64)) : DgCodes mode (ctxNewS C St fe EH envM tblM H) :=
  ⟨gwCodes_newS h.w hb St EH envM tblM H, h.bon, h.ogn, h.byo, h.ofg⟩

theorem dgCodes_new {mode : ConLeche.CheckMode} {C : Ctx} (h : DgCodes mode C) {fe : IFEnv}
    (hb : fe.base.lits = C.fe.base.lits) (EH : List (BitVec 64)) (envM tblM : Std.HashMap NIdx (BitVec 64))
    (H : List (BitVec 64)) : DgCodes mode (ctxNewT C fe EH envM tblM H) :=
  dgCodes_newS h hb C.St EH envM tblM H

theorem gwCodes_fe {mode : ConLeche.CheckMode} {C : Ctx} {fe : IFEnv} (hb : fe.base = C.fe.base) (h : GwCodes mode C) :
    GwCodes mode (ctxFe C fe) := gwCodes_new h (congrArg (fun b => b.lits) hb) C.EH C.envM C.tblM C.H

theorem dg_none (C : Ctx) (ps : List MlS) (vals : List (BitVec 64)) (h1 : ∀ x ∈ dgLocals, x ∉ ctxLocals)
    (h2 : ∀ x ∈ dgLocals, x ∉ ps) : ∀ x, x ∈ dgLocals → (ctxEnv C ++ ps.zip vals).get x = none :=
  Knot.params_none C dgLocals ps vals h2 h1

/-- The definition is read back from the pushed environment; the other names answer as before. -/
theorem push_defn (fe : IFEnv) (cv : IConstantVal) (v : EIdx) (hint : ConLeche.ReducibilityHint) :
    (fe.push (.defnInfo cv v hint)).find? cv.name = some (.defnInfo cv v hint) := by
  rw [IFEnv.find?_push]; simp [IConstantInfo.name, IConstantInfo.toConstantVal]

theorem push_other (fe : IFEnv) (cv : IConstantVal) (v : EIdx) (hint : ConLeche.ReducibilityHint) (n : NIdx)
    (h : n ≠ cv.name) : (fe.push (.defnInfo cv v hint)).find? n = fe.find? n := by
  rw [IFEnv.find?_push]
  exact ite_eq_right (by simpa [IConstantInfo.name, IConstantInfo.toConstantVal] using fun e => h e.symm)

/-- **The byte array operations' gate at a definition**. -/
theorem byo_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (C : Ctx) (hok : CtxOK C)
    (hc : DgCodes mode C) (hs : C.side = false) (s : AState)
    (cv : IConstantVal) (v : EIdx) (hint : ConLeche.ReducibilityHint) (q o : Nat)
    (hn : C.H[q]? = some (Enc.idxW cv.name)) (hl : C.H[q + 1]? = some (cellA C o))
    (ht : C.H[q + 2]? = some (Enc.idxW cv.type)) (hb : BlkAt C.H o (cv.levelParams.map Enc.idxW))
    (hlen : cv.levelParams.length < 2 ^ 62) :
    SpecR (σ := σ) (Pre C s (npParams.zip [cellA C q, Enc.idxW v])) (byoBody C) s
      (byteOpNames >>= fun l => if l.contains cv.name = true then checkByteOp mode C.fe (.defnInfo cv v hint) cv.name
        else pure C.fe) (PostNP C) := by
  refine specR_prologue (postNP_locals C) (dg_none C npParams _ (by decide) (by decide)) ?_
  refine UD.specR_heapLoadI' (C := C) dgN _ q _ hn (by decide) (by simp +decide [Env.get, npParams, ctxEnv]) ?_
  refine specR_nameTest hok (by decide) hc.bon (fun s hp => byteOpNames_run hok hp) cv.name (by decide) (by simp)
    (fun H1 hp1 hmem => ?_)
  have hbo : ByteOp C cv.name := by
    simpa [pinMem, byteOpPins, ByteOp] using hmem
  refine specR_cvPI cv q o (get_prefix hl hp1) (get_prefix ht hp1) (blkAt_mono hb hp1) (by decide)
    (by simp +decide [Env.get, npParams, ctxEnv]) ?_
  unfold checkByteOp
  have hG := gateFns_of (σ := σ) ra hok hc.w hs
  refine specR_fnQ (C := ctxH C H1) (bo2_fn ra hok hc.w.by_ hG.nat hG.byte hp1 cv v hint cv.name
    (fun n h => push_other C.fe cv v hint n h) (push_defn C.fe cv v hint) hlen) dgR _ (by decide)
    ⟨by simp +decide [Env.get], by simp +decide [Env.get], by simp +decide [Env.get], trivial⟩ (fun a w s1 H2 hp2 hq => ?_)
  rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact specR_ifZ dgR (by simp) specR_hangI
  refine specR_ifNZ dgR (w := 1) (by simp) (by decide) ?_
  have hp12 : C.H <+: H2 := hp1.trans hp2
  refine specR_feBackI (.defnInfo cv v hint) ?_
  have hok1 : CtxOK (ctxFe C (feBack C.fe (.defnInfo cv v hint))) := ctxOK_fe hok (feBack_find C.fe _) (feBack_findTable C.fe _)
  have hw1 := gwCodes_fe (feBack_base C.fe (.defnInfo cv v hint)) hc.w
  have hfeB : feBack C.fe (.defnInfo cv v hint) =
    ((C.fe.push (.defnInfo cv v hint)).popTemp cv.name C.fe.idx[cv.name]?).setFlags C.fe.natLit C.fe.strLit := rfl
  simp only [← hfeB]
  refine specR_congr (m' := (byteOpTowerOk (feBack C.fe (.defnInfo cv v hint)) cv.name >>= fun b => if (!b) = true then byteOpEnvFail cv.name
    else checkByteOpEqs mode (feBack C.fe (.defnInfo cv v hint)) cv.name v) >>= fun _ => pure (feBack C.fe (.defnInfo cv v hint))) ?_ ?_
  · simp only [bind_assoc]
    exact bind_fun_congr _ _ _ (fun b => by cases b <;> simp) s1
  obtain ⟨ps, B, h1, h2, h3, h4⟩ := boa_fn (σ := σ) ra hok1 (gateFns_of ra hok1 hw1 hs) hw1.by_ cv.name hbo v hp12
  exact specR_fnQ (C := ctxH (ctxFe C (feBack C.fe (.defnInfo cv v hint))) H2) (Q := fun _ _ _ => True) ⟨ps, B, h1, h2, h3, fun s u hu hlk =>
    specR_mono (h4 s u hu hlk) (fun _ h => h) (fun _ _ _ _ ⟨H', h1, h2⟩ => ⟨H', h1, trivial, h2⟩)⟩ dgR _ (by decide)
    ⟨by simp +decide [Env.get], by simp +decide [Env.get, npParams, ctxEnv], trivial⟩
    (fun _ _ s' H' hp' _ => specR_returnI _ 0 rfl (fun t ht => ⟨H', hp12.trans hp', sr_of_eq ht.sr rfl rfl rfl rfl,
      feBack_find C.fe _, feBack_rawTable C.fe _, rfl, rfl, feBack_base C.fe _⟩))

/-- **The `String.ofList` and `Char.ofNat` gate at a definition**. -/
theorem ofg_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (C : Ctx) (hok : CtxOK C)
    (hc : DgCodes mode C) (hs : C.side = false) (s : AState)
    (cv : IConstantVal) (v : EIdx) (hint : ConLeche.ReducibilityHint) (q o : Nat)
    (hn : C.H[q]? = some (Enc.idxW cv.name)) (hl : C.H[q + 1]? = some (cellA C o))
    (ht : C.H[q + 2]? = some (Enc.idxW cv.type)) (hb : BlkAt C.H o (cv.levelParams.map Enc.idxW))
    (hlen : cv.levelParams.length < 2 ^ 62) (pins : List INatOpPinSet) (w : BitVec 64)
    (hS : w = 0 ∨ SetsRep C.HB C.H w pins) :
    SpecR (σ := σ) (Pre C s (dmParams.zip [cellA C q, Enc.idxW v, w])) (ofgBody C) s
      (checkOfListGate mode pins C.fe (.defnInfo cv v hint) cv.name) (PostNP C) := by
  refine specR_prologue (postNP_locals C) (dg_none C dmParams _ (by decide) (by decide)) ?_
  refine UD.specR_heapLoadI' (C := C) dgN _ q _ hn (by decide) (by simp +decide [Env.get, dmParams, ctxEnv]) ?_
  unfold checkOfListGate
  refine specR_congr (bind_fun_congr _ _ _ (fun l => (by cases l.contains cv.name <;> rfl :
    _ = (if l.contains cv.name = true then _ else pure C.fe))) s) ?_
  refine specR_nameTest hok (by decide) hc.ogn (fun s hp => ofListGateNames_run hok hp) cv.name (by decide) (by simp)
    (fun H1 hp1 hmem => ?_)
  refine specR_cvPI cv q o (get_prefix hl hp1) (get_prefix ht hp1) (blkAt_mono hb hp1) (by decide)
    (by simp +decide [Env.get, dmParams, ctxEnv]) ?_
  simp only [pinStringOfList]
  refine specR_pinRunT hok PIN_STRING_OF_LIST (by decide) ?_
  refine specR_ldPI (C := ctxH C H1) (D := ctxLocals ++ dgLocals) dgA (by decide) PIN_STRING_OF_LIST _ (name_cell (ctxOK_H hok H1) _ (by decide)) ?_
  refine specR_assignI dgK _ (boolW (cv.name == C.pins.names[PIN_STRING_OF_LIST]!)) (by decide)
    (Str.sev_eqB (v1 := Enc.idxW cv.name) (v2 := Enc.idxW C.pins.names[PIN_STRING_OF_LIST]!) (by simp +decide [Env.get])
      (by simp +decide [Env.get]; try rfl) (Str.idx_eqB _ _)) ?_
  simp only [checkOfListGateAtFe2, defnValue, push_defn, bind_assoc, pure_bind]
  have hpt := Str.tyT_defn cv v hint (by omega : cv.levelParams.length < 2 ^ 63)
  -- the type's test done: the certificates, at the environment without the definition
  have hrest : ∀ (b k : Bool) (hk : b = (cv.name == C.pins.names[PIN_STRING_OF_LIST]!)) (s2 : AState) (H2 : List (BitVec 64)) (Γ : Env), C.H <+: H2 →
      Γ.get dgN = some (Enc.idxW cv.name) → Γ.get npV = some (Enc.idxW v) → Γ.get dgK = some (boolW b) →
      Γ.get dgR = some (boolW k) → Γ.get lpS = some w →
      SpecR (σ := σ) (Inv (ctxH C H2) s2 Γ [] (ctxLocals ++ dgLocals)) ofgRest s2
        (checkOfListGateAt mode pins (feBack C.fe (.defnInfo cv v hint)) cv.name b k (some v) >>= fun _ =>
          pure (feBack C.fe (.defnInfo cv v hint))) (PostNP C) := by
    intro b k hk s2 H2 Γ hp2 g1 g2 g3 g4 g5
    refine specR_feBackI (.defnInfo cv v hint) ?_
    have hok1 : CtxOK (ctxFe C (feBack C.fe (.defnInfo cv v hint))) := ctxOK_fe hok (feBack_find C.fe _) (feBack_findTable C.fe _)
    have hw1 := gwCodes_fe (feBack_base C.fe (.defnInfo cv v hint)) hc.w
    obtain ⟨ps, B, h1, h2, h3, h4⟩ := ola_fn (σ := σ) ra hok1 (gateFns_of ra hok1 hw1 hs) hw1.by_.g pins cv.name v b k hk w H2 hp2
      (hS.imp id (setsRep_mono hp2 pins w))
    exact specR_fnQ (C := ctxH (ctxFe C (feBack C.fe (.defnInfo cv v hint))) H2) (Q := fun _ _ _ => True) ⟨ps, B, h1, h2, h3, fun s u hu hlk =>
      specR_mono (h4 s u hu hlk) (fun _ h => h) (fun _ _ _ _ ⟨H', h1, h2⟩ => ⟨H', h1, trivial, h2⟩)⟩ dgR _ (by decide)
      ⟨g1, g2, g3, g4, g5, trivial⟩
      (fun _ _ s' H' hp' _ => specR_returnI _ 0 rfl (fun t ht => ⟨H', hp2.trans hp', sr_of_eq ht.sr rfl rfl rfl rfl,
        feBack_find C.fe _, feBack_rawTable C.fe _, rfl, rfl, feBack_base C.fe _⟩))
  generalize hbk : (cv.name == C.pins.names[PIN_STRING_OF_LIST]!) = b at *
  cases b
  · refine specR_ifZ dgK (by simp [boolW]) ?_
    refine specR_ldPI (C := ctxH C H1) (D := ctxLocals ++ dgLocals) dgA (by decide) PIN_NAT _ (name_cell (ctxOK_H hok H1) _ (by decide)) ?_
    refine specR_ldPI (C := ctxH C H1) (D := ctxLocals ++ dgLocals) dgB (by decide) PIN_CHAR _ (name_cell (ctxOK_H hok H1) _ (by decide)) ?_
    simp only [Bool.false_eq_true, ite_false, charOfNatOk, pinNat, pinChar, bind_assoc]
    refine specR_pinRunT hok PIN_NAT (by decide) (specR_pinRunT hok PIN_CHAR (by decide) ?_)
    refine specR_congr (m' := (arrowConsts C.pins.names[PIN_NAT]! C.pins.names[PIN_CHAR]! >>= fun t =>
      pure (defnLpFreeTyIs (some (.defnInfo cv v hint)) t)) >>= fun k => checkOfListGateAt mode pins (feBack C.fe (.defnInfo cv v hint))
        cv.name false k (some v) >>= fun _ => pure (feBack C.fe (.defnInfo cv v hint))) (by simp only [bind_assoc]; rfl) ?_
    refine specR_fnB (C := ctxH C H1) (fn_of (C := ctxH C H1) Str.arrowParams Str.arrowBody hc.w.ls.aw (by decide) rfl (fun s =>
      Str.arrow_spec ra (ctxH C H1) (ctxOK_H hok H1) (by ctx_tr hc.w.ls.amc.s.p) s _ _ _ hpt _ _)) dgR _ (by decide)
      ⟨by simp +decide [Env.get], by simp +decide [Env.get], by simp +decide [Env.get]; try rfl, by simp +decide [Env.get]; try rfl, trivial⟩
      (fun k s2 H2 hp2 => ?_)
    exact hrest false k rfl s2 H2 _ (hp1.trans hp2) (by simp +decide [Env.get]) (by simp +decide [Env.get, dmParams, ctxEnv])
      (by simp +decide [Env.get]) (by simp) (by simp +decide [Env.get, dmParams, ctxEnv])
  · refine specR_ifNZ dgK (w := 1) (by simp [boolW]) (by decide) ?_
    simp only [ite_true]
    refine specR_congr (m' := stringOfListOk (some (.defnInfo cv v hint)) >>= fun k => checkOfListGateAt mode pins (feBack C.fe (.defnInfo cv v hint))
        cv.name true k (some v) >>= fun _ => pure (feBack C.fe (.defnInfo cv v hint))) (by simp only [bind_assoc, pure_bind]; rfl) ?_
    refine specR_fnB (C := ctxH C H1) (fn_of (C := ctxH C H1) Str.tyParams (Str.solBody C) hc.w.sol (by decide) rfl (fun s =>
      Str.sol_spec ra (ctxH C H1) (ctxOK_H hok H1) (by ctx_tr hc.w.ls.amc.s) s _ _ _ hpt)) dgR _ (by decide)
      ⟨by simp +decide [Env.get], by simp +decide [Env.get], trivial⟩ (fun k s2 H2 hp2 => ?_)
    exact hrest true k rfl s2 H2 _ (hp1.trans hp2) (by simp +decide [Env.get]) (by simp +decide [Env.get, dmParams, ctxEnv])
      (by simp +decide [Env.get]) (by simp) (by simp +decide [Env.get, dmParams, ctxEnv])

end

end ConPanqueque.T.Decl
