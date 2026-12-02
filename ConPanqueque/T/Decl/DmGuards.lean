import ConPanqueque.T.Decl.DmEnv
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# The division family's syntactic guards

con-ron's `groundGuards`, `typePinGuard`/`typePinsGuard` (over a type-pin list in the value heap),
`substConstAll`, `substConst0List` and `constsResolveAll`.  The pin sets' heap shapes (`EList`, `TPList`,
`OpsRep`, `SetsRep`) are here too.
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.WC
open ConPanqueque.V.Enc

/-! ## Heap shapes -/

/-- A handle list at word `w`: `[x, next]` cells, `0` at the end. -/
def EList (HB : BitVec 64) (H : List (BitVec 64)) : BitVec 64 → List EIdx → Prop
  | w, [] => w = 0
  | w, x :: L => ∃ o w', w = HB + BitVec.ofNat 64 (8 * o) ∧ H[o]? = some (Enc.idxW x) ∧ H[o + 1]? = some w' ∧
      EList HB H w' L

/-- A type-pin list at word `w`: `[name, type, next]` cells, `0` at the end. -/
def TPList (HB : BitVec 64) (H : List (BitVec 64)) : BitVec 64 → List (NIdx × EIdx) → Prop
  | w, [] => w = 0
  | w, (n, t) :: L => ∃ o w', w = HB + BitVec.ofNat 64 (8 * o) ∧ H[o]? = some (Enc.idxW n) ∧
      H[o + 1]? = some (Enc.idxW t) ∧ H[o + 2]? = some w' ∧ TPList HB H w' L

/-- One operation's pins: the value pin, the certificate proofs, the type pins. -/
abbrev OpPins := EIdx × List EIdx × List (NIdx × EIdx)

/-- The operations of a pin set at word `w`: `[pin, proofs, typePins, next]` cells, `0` at the end. -/
def OpsRep (HB : BitVec 64) (H : List (BitVec 64)) : BitVec 64 → List OpPins → Prop
  | w, [] => w = 0
  | w, (p, prf, tp) :: L => ∃ o w1 w2 w', w = HB + BitVec.ofNat 64 (8 * o) ∧ H[o]? = some (Enc.idxW p) ∧
      H[o + 1]? = some w1 ∧ EList HB H w1 prf ∧ H[o + 2]? = some w2 ∧ TPList HB H w2 tp ∧ H[o + 3]? = some w' ∧
      OpsRep HB H w' L

/-- A pin set's operations in con-ron's field order (`natDivModNames`'). -/
def opsOf (ps : INatOpPinSet) : List OpPins :=
  [(ps.divPin, ps.divProofs, ps.divTypePins), (ps.modPin, ps.modProofs, ps.modTypePins),
   (ps.gcdPin, ps.gcdProofs, ps.gcdTypePins), (ps.landPin, ps.landProofs, ps.landTypePins),
   (ps.lorPin, ps.lorProofs, ps.lorTypePins), (ps.xorPin, ps.xorProofs, ps.xorTypePins),
   (ps.shiftLeftPin, ps.shiftLeftProofs, ps.shiftLeftTypePins),
   (ps.shiftRightPin, ps.shiftRightProofs, ps.shiftRightTypePins)]

/-- The pin sets at word `w`: `[operations, next]` cells, `0` at the end. -/
def SetsRep (HB : BitVec 64) (H : List (BitVec 64)) : BitVec 64 → List INatOpPinSet → Prop
  | w, [] => w = 0
  | w, ps :: L => ∃ o w1 w', w = HB + BitVec.ofNat 64 (8 * o) ∧ H[o]? = some w1 ∧ OpsRep HB H w1 (opsOf ps) ∧
      H[o + 1]? = some w' ∧ SetsRep HB H w' L

theorem eList_mono {HB : BitVec 64} {H H' : List (BitVec 64)} (hp : H <+: H') :
    ∀ (L : List EIdx) (w : BitVec 64), EList HB H w L → EList HB H' w L
  | [], _, h => h
  | _ :: L, _, ⟨o, w', h1, h2, h3, h4⟩ => ⟨o, w', h1, get_prefix h2 hp, get_prefix h3 hp, eList_mono hp L w' h4⟩

theorem tpList_mono {HB : BitVec 64} {H H' : List (BitVec 64)} (hp : H <+: H') :
    ∀ (L : List (NIdx × EIdx)) (w : BitVec 64), TPList HB H w L → TPList HB H' w L
  | [], _, h => h
  | (_, _) :: L, _, ⟨o, w', h1, h2, h3, h4, h5⟩ =>
    ⟨o, w', h1, get_prefix h2 hp, get_prefix h3 hp, get_prefix h4 hp, tpList_mono hp L w' h5⟩

theorem opsRep_mono {HB : BitVec 64} {H H' : List (BitVec 64)} (hp : H <+: H') :
    ∀ (L : List OpPins) (w : BitVec 64), OpsRep HB H w L → OpsRep HB H' w L
  | [], _, h => h
  | (_, _, _) :: L, _, ⟨o, w1, w2, w', h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
    ⟨o, w1, w2, w', h1, get_prefix h2 hp, get_prefix h3 hp, eList_mono hp _ _ h4, get_prefix h5 hp,
      tpList_mono hp _ _ h6, get_prefix h7 hp, opsRep_mono hp L w' h8⟩

theorem setsRep_mono {HB : BitVec 64} {H H' : List (BitVec 64)} (hp : H <+: H') :
    ∀ (L : List INatOpPinSet) (w : BitVec 64), SetsRep HB H w L → SetsRep HB H' w L
  | [], _, h => h
  | _ :: L, _, ⟨o, w1, w', h1, h2, h3, h4, h5⟩ =>
    ⟨o, w1, w', h1, get_prefix h2 hp, opsRep_mono hp _ _ h3, get_prefix h4 hp, setsRep_mono hp L w' h5⟩

section
variable {σ : Type}

/-- An `ExM` Boolean answer is a `PostB` one at the same heap. -/
theorem exmPostB {C : Ctx} {P : PState σ → Prop} {B : ProgHOL 64} {s : AState} {m : AM Bool}
    (h : SpecR P B s m (ExM.PostB C)) : SpecR P B s m (PostB C) :=
  specR_mono h (fun _ h => h) (fun b w s' st ⟨hw, hsr⟩ => ⟨C.H, List.prefix_refl _, by rw [hw]; cases b <;> rfl, hsr⟩)

/-- A `false` answer. -/
theorem specR_retF {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} (H : List (BitVec 64)) (hp : C.H <+: H) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) (.return (.const 0)) s (pure false) (PostB C) :=
  specR_returnI _ 0 rfl (fun t ht => ⟨H, hp, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

/-- A `true` answer. -/
theorem specR_retT {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} (H : List (BitVec 64)) (hp : C.H <+: H) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) (.return (.const 1)) s (pure true) (PostB C) :=
  specR_returnI _ 1 rfl (fun t ht => ⟨H, hp, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

/-! ## `groundGuards` -/

def fGg := ofString "groundGuards"
def ggP := ofString "gg_p"
def ggR := ofString "gg_r"
def ggZ := ofString "gg_z"
def ggLocals : List MlS := [ggR, ggZ]

def cwfE : ExpHOL 64 := .const (BitVec.ofNat 64 coreWalkFuel)

/-- The four ground guards of the term at `ggP`; the empty level-parameter block is allocated here. -/
def ggBody (C : Ctx) : ProgHOL 64 := prologue ggLocals
  (callX ggR ExM.fLBB [cwfE, .const 0, vv ggP]
  (.ite (.cmp .equal (vv ggR) (.const 0)) (.return (.const 0))
  (callX ggR ExM.fHasFvar [cwfE, vv ggP]
  (.ite (.cmp .notEqual (vv ggR) (.const 0)) (.return (.const 0))
  (alloc1 C ggZ (.const 0)
  (callX ggR fAt [vv ggP, vv ggZ, .const 0]
  (.ite (.cmp .equal (vv ggR) (.const 0)) (.return (.const 0))
  (callX ggR fCrff [vv ggP] (.return (vv ggR))))))))))

/-- The guard walks' code. -/
structure GgCodes (C : Ctx) : Prop where
  lbb : C.code.lookup ExM.fLBB = some ([pFu, ExM.pKb, pH].map (fun p => (p, ShapeHOL.one)), ExM.lbbBody, .one)
  cB : ExB.CodesB C (ExB.bodyB C)
  bvb : C.code.lookup ExB.fBvarB = some ([(pFu, .one), (pH, .one)], ExB.bvbBody C, .one)
  hf : C.code.lookup ExM.fHasFvar = some ([pFu, pH].map (fun p => (p, ShapeHOL.one)), ExM.hasFvarBody, .one)
  cF : ExF.CodesF C (ExF.bodyF C)
  fvb : C.code.lookup ExF.fFvarB = some ([(pFu, .one), (pH, .one)], ExF.fvbBody C, .one)
  atc : C.code.lookup fAt = some (atParams.map (fun p => (p, ShapeHOL.one)), atBody, .one)
  al : AlCodes C
  crff : C.code.lookup fCrff = some ([crffE].map (fun p => (p, ShapeHOL.one)), crffBody, .one)
  crf : CrfCodes C

section
variable {σ : Type}

theorem gg_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ ggLocals → (ctxEnv C ++ [ggP].zip vals).get x = none :=
  Knot.params_none C ggLocals [ggP] vals (by decide) (by decide)

/-- `x := looseBVarsBoundedFast coreWalkFuel 0 e`. -/
theorem specR_lbbI {β : Type} {C : Ctx} (hok : CtxOK C) (hc : GgCodes C) {s : AState} {Γ : Env} {M : Mem}
    {D : List MlS} {rest : ProgHOL 64} {k : Bool → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (x : MlS) (e : ExpHOL 64) (p : EIdx) (hx : x ∈ D) (he : sev Γ e = some (Enc.idxW p))
    (hk : ∀ b s' H', C.H <+: H' → SpecR (Inv (ctxH C H') s' ((x, boolW b) :: Γ) [] D) rest s' (k b) R) :
    SpecR (Inv C s Γ M D) (callX x ExM.fLBB [cwfE, .const 0, e] rest) s
      (looseBVarsBoundedFast coreWalkFuel 0 p >>= k) R :=
  specR_boolCall x ExM.fLBB [pFu, ExM.pKb, pH] [cwfE, .const 0, e] ExM.lbbBody
    [BitVec.ofNat 64 coreWalkFuel, BitVec.ofNat 64 0, Enc.idxW p] (by decide) rfl hx hc.lbb ⟨rfl, rfl, he, trivial⟩
    (exmPostB (ExM.lbb_spec C hok hc.cB hc.bvb s coreWalkFuel 0 p CV.coreWalkFuel_lt (by decide))) hk

/-- `x := hasFvarFast coreWalkFuel e`. -/
theorem specR_hfI {β : Type} {C : Ctx} (hok : CtxOK C) (hc : GgCodes C) {s : AState} {Γ : Env} {M : Mem}
    {D : List MlS} {rest : ProgHOL 64} {k : Bool → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (x : MlS) (e : ExpHOL 64) (p : EIdx) (hx : x ∈ D) (he : sev Γ e = some (Enc.idxW p))
    (hk : ∀ b s' H', C.H <+: H' → SpecR (Inv (ctxH C H') s' ((x, boolW b) :: Γ) [] D) rest s' (k b) R) :
    SpecR (Inv C s Γ M D) (callX x ExM.fHasFvar [cwfE, e] rest) s (hasFvarFast coreWalkFuel p >>= k) R :=
  specR_boolCall x ExM.fHasFvar [pFu, pH] [cwfE, e] ExM.hasFvarBody
    [BitVec.ofNat 64 coreWalkFuel, Enc.idxW p] (by decide) rfl hx hc.hf ⟨rfl, he, trivial⟩
    (exmPostB (ExM.hasFvar_spec C hok hc.cF hc.fvb s coreWalkFuel p CV.coreWalkFuel_lt)) hk

/-- `x := constsResolveFFast C.fe e`. -/
theorem specR_crffI {β : Type} {C : Ctx} (hok : CtxOK C) (hc : GgCodes C) {s : AState} {Γ : Env} {M : Mem}
    {D : List MlS} {rest : ProgHOL 64} {k : Bool → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (x : MlS) (e : ExpHOL 64) (p : EIdx) (hx : x ∈ D) (he : sev Γ e = some (Enc.idxW p))
    (hk : ∀ b s' H', C.H <+: H' → SpecR (Inv (ctxH C H') s' ((x, boolW b) :: Γ) [] D) rest s' (k b) R) :
    SpecR (Inv C s Γ M D) (callX x fCrff [e] rest) s (constsResolveFFast C.fe p >>= k) R :=
  specR_boolCall x fCrff [crffE] [e] crffBody [Enc.idxW p] (by decide) rfl hx hc.crff ⟨he, trivial⟩
    (crff_spec C hok hc.crf s p) hk

/-- **`groundGuards`**. -/
theorem gg_spec (C : Ctx) (hok : CtxOK C) (hc : GgCodes C) (s : AState) (p : EIdx) :
    SpecR (σ := σ) (Pre C s [(ggP, Enc.idxW p)]) (ggBody C) s (groundGuards C.fe p) (PostB C) := by
  refine specR_prologue (postB_locals C) (gg_none C [Enc.idxW p]) ?_
  unfold groundGuards
  refine specR_lbbI hok hc ggR (vv ggP) p (by decide) (by simp +decide [Env.get, ctxEnv]) (fun b1 s1 H1 hp1 => ?_)
  cases b1
  · refine specR_ifI _ 1 (by simp +decide [sev, Env.get, boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
    exact specR_retF H1 hp1
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get, boolW]) (fun h => absurd rfl h) (fun _ => ?_)
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  have hok1 := ctxOK_H hok H1
  refine specR_hfI hok1 (by ctx_tr hc) ggR (vv ggP) p (by decide) (by simp +decide [Env.get, ctxEnv])
    (fun b2 s2 H2 hp2 => ?_)
  cases b2
  swap
  · refine specR_ifI _ 1 (by simp +decide [sev, Env.get, boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
    exact specR_retF H2 (hp1.trans hp2)
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get, boolW]) (fun h => absurd rfl h) (fun _ => ?_)
  simp only [Bool.false_eq_true, ite_false]
  have hok2 := ctxOK_H hok H2
  refine specR_alloc1I hok2 ggZ (.const 0) 0 (by decide) (fun _ => rfl) (fun H3 ws hp3 hws => ?_)
  have g0 := img1_get H3 ws (0 : BitVec 64) hws
  have h3 := img1_prefix H3 ws (0 : BitVec 64) hws
  set H4 := (H3 ++ ws).set H3.length (0 : BitVec 64) with hH4
  have hp24 : H2 <+: H4 := (hp3 : H2 <+: H3).trans h3
  refine specR_atEntry fun t4 ht4 => ?_
  have hL : LpsAt (ctxH C H4) s2 H3.length ([] : List NIdx) [] :=
    ⟨⟨by show H4[H3.length]? = _; simpa using g0, fun i hi => absurd hi (by simp)⟩, rfl, fun j hj => absurd hj (by simp), by simp⟩
  have hok4 := ctxOK_H hok H4
  refine specR_boolCall (C := ctxH C H4) ggR fAt atParams [vv ggP, vv ggZ, .const 0] atBody
    [Enc.idxW p, cellA C H3.length, BitVec.ofNat 64 0] (by decide) rfl (by decide) hc.atc
    ⟨by simp +decide [Env.get, ctxEnv], by simp +decide [Env.get]; rfl, rfl, trivial⟩
    (at_spec (ctxH C H4) hok4 (by ctx_tr hc.al) s2 p hL) (fun b3 s3 H5 hp5 => ?_)
  cases b3
  · refine specR_ifI _ 1 (by simp +decide [sev, Env.get, boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
    exact specR_retF H5 (hp1.trans (hp2.trans (hp24.trans hp5)))
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get, boolW]) (fun h => absurd rfl h) (fun _ => ?_)
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  have hok5 := ctxOK_H hok H5
  refine specR_congr (m' := constsResolveFFast (ctxH C H5).fe p >>= fun b => pure b) (by simp; rfl) ?_
  refine specR_crffI hok5 (by ctx_tr hc) ggR (vv ggP) p (by decide) (by simp +decide [Env.get, ctxEnv])
    (fun b4 s4 H6 hp6 => ?_)
  exact specR_returnI _ (boolW b4) (by simp +decide [Env.get]) (fun t ht =>
    ⟨H6, hp1.trans (hp2.trans (hp24.trans (hp5.trans hp6))), rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

/-! ## `typePinGuard`, `typePinsGuard` -/

def fTpg := ofString "typePinGuard"
def fTpgs := ofString "typePinsGuard"
def tpN := ofString "tp_n"
def tpT := ofString "tp_t"
def tpW := ofString "tp_w"
def tpQ := ofString "tp_q"
def tpS := ofString "tp_s"
def tpR := ofString "tp_r"
def tpgParams : List MlS := [tpN, tpT]
def tpgLocals : List MlS := [tpW, tpQ, tpS, tpR]

/-- One type pin (name `tpN`, pinned type `tpT`). -/
def tpgBody (C : Ctx) : ProgHOL 64 := prologue tpgLocals
  (envFindP C tpW (vv tpN)
  (.ite (.cmp .equal (vv tpW) (.const 0)) (.return (.const 0))
  (.seq (.assign .local tpQ (.op .sub [vv tpW, .const 1]))
  (.seq (.assign .local tpS (.load .one (.op .add [vv tpQ, .const 24])))
  (callX tpR ExM.fHasFvar [cwfE, vv tpS]
  (.ite (.cmp .notEqual (vv tpR) (.const 0)) (.return (.const 0))
  (callX tpR ExM.fLBB [cwfE, .const 0, vv tpT]
  (.ite (.cmp .equal (vv tpR) (.const 0)) (.return (.const 0))
  (callX tpR ExM.fHasFvar [cwfE, vv tpT]
  (.ite (.cmp .notEqual (vv tpR) (.const 0)) (.return (.const 0))
  (callX tpR fCrff [vv tpT] (.return (vv tpR)))))))))))))

/-- The type pins at `eqW`, each by `typePinGuard`. -/
def tpgsBody : ProgHOL 64 := prologue [sbA, sbB, sbX, sbZ]
  (.ite (.cmp .equal (vv eqW) (.const 0)) (.return (.const 1))
  (.seq (.assign .local sbA (.load .one (vv eqW)))
  (.seq (.assign .local sbB (.load .one (.op .add [vv eqW, .const 8])))
  (callX sbX fTpg [vv sbA, vv sbB]
  (.ite (.cmp .equal (vv sbX) (.const 0)) (.return (.const 0))
  (.seq (.assign .local sbZ (.load .one (.op .add [vv eqW, .const 16])))
  (callX sbX fTpgs [vv sbZ] (.return (vv sbX)))))))))

structure TpgCodes (C : Ctx) : Prop where
  gg : GgCodes C
  mg : C.code.lookup fMemoGet = some ([(pG, .one), (pLen, .one)], memoGetBody, .one)
  mp : C.code.lookup fMemoProbe = some ([(pG, .one), (pLen, .one)], memoProbeBody, .one)
  tpg : C.code.lookup fTpg = some (tpgParams.map (fun p => (p, ShapeHOL.one)), tpgBody C, .one)
  tpgs : C.code.lookup fTpgs = some ([eqW].map (fun p => (p, ShapeHOL.one)), tpgsBody, .one)

section
variable {σ : Type}

theorem tpg_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ tpgLocals → (ctxEnv C ++ tpgParams.zip vals).get x = none :=
  Knot.params_none C tpgLocals tpgParams vals (by decide) (by decide)

/-- **`typePinGuard`**. -/
theorem tpg_spec (C : Ctx) (hok : CtxOK C) (hc : TpgCodes C) (s : AState) (n : NIdx) (ty : EIdx) :
    SpecR (σ := σ) (Pre C s (tpgParams.zip [Enc.idxW n, Enc.idxW ty])) (tpgBody C) s (typePinGuard C.fe n ty)
      (PostB C) := by
  refine specR_prologue (postB_locals C) (tpg_none C _) ?_
  unfold typePinGuard typePinStored
  refine specR_envFindI hok hc.mg hc.mp tpW (vv tpN) n (by decide) (by simp +decide [sev, Env.get, ctxEnv, tpgParams])
    (by simp +decide [Env.get, ctxEnv]; try rfl) ?_
  have hrel := find_rel hok n
  revert hrel
  rcases hfind : C.fe.find? n with _ | ci
  · intro hrel; simp only at hrel
    rw [hrel]
    refine specR_ifI _ 1 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
      (fun h => absurd h (by decide))
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
    exact specR_retF C.H (List.prefix_refl _)
  intro ⟨o, hm, hci⟩
  rw [hm]
  refine specR_atEntry fun t ht => ?_
  have hoE : o < C.EN := Nat.lt_of_lt_of_le (cie_lt hci) ht.sr.env.1.len
  refine specR_ifI _ 0 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact ecell_succ_ne hok hoE)
    (fun h => absurd rfl h) (fun _ => ?_)
  refine specR_assignI tpQ _ (ecell C o) (by decide) (by simp [sev, optWG]; exact ecell_succ_sub _ o) ?_
  obtain ⟨-, -, hty⟩ := hci.1
  refine specR_envLoadI tpS (.op .add [vv tpQ, .const 24]) (o + 3) _ (by decide)
    (by simp +decide [sev, vv]; exact ecell_add24 _ o) (by simpa using hty) ?_
  simp only [Option.isSome_some, ite_true, pure_bind]
  refine specR_hfI hok hc.gg tpR (vv tpS) _ (by decide) (by simp +decide [Env.get]) (fun b1 s1 H1 hp1 => ?_)
  cases b1
  swap
  · refine specR_ifI _ 1 (by simp +decide [sev, Env.get, boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
    exact specR_retF H1 hp1
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get, boolW]) (fun h => absurd rfl h) (fun _ => ?_)
  simp only [Bool.false_eq_true, ite_false]
  have hok1 := ctxOK_H hok H1
  refine specR_lbbI hok1 (by ctx_tr hc.gg) tpR (vv tpT) ty (by decide) (by simp +decide [Env.get, ctxEnv, tpgParams])
    (fun b2 s2 H2 hp2 => ?_)
  cases b2
  · refine specR_ifI _ 1 (by simp +decide [sev, Env.get, boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
    exact specR_retF H2 (hp1.trans hp2)
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get, boolW]) (fun h => absurd rfl h) (fun _ => ?_)
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  have hok2 := ctxOK_H hok H2
  refine specR_hfI hok2 (by ctx_tr hc.gg) tpR (vv tpT) ty (by decide) (by simp +decide [Env.get, ctxEnv, tpgParams])
    (fun b3 s3 H3 hp3 => ?_)
  cases b3
  swap
  · refine specR_ifI _ 1 (by simp +decide [sev, Env.get, boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
    exact specR_retF H3 (hp1.trans (hp2.trans hp3))
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get, boolW]) (fun h => absurd rfl h) (fun _ => ?_)
  simp only [Bool.false_eq_true, ite_false]
  have hok3 := ctxOK_H hok H3
  refine specR_congr (m' := constsResolveFFast (ctxH C H3).fe ty >>= fun b => pure b) (by simp; rfl) ?_
  refine specR_crffI hok3 (by ctx_tr hc.gg) tpR (vv tpT) ty (by decide) (by simp +decide [Env.get, ctxEnv, tpgParams])
    (fun b4 s4 H4 hp4 => ?_)
  exact specR_returnI _ (boolW b4) (by simp +decide [Env.get]) (fun t ht =>
    ⟨H4, hp1.trans (hp2.trans (hp3.trans hp4)), rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

theorem tpgs_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ [sbA, sbB, sbX, sbZ] → (ctxEnv C ++ [eqW].zip vals).get x = none :=
  Knot.params_none C [sbA, sbB, sbX, sbZ] [eqW] vals (by decide) (by decide)

/-- **`typePinsGuard`** over a type-pin list. -/
theorem tpgs_spec (C : Ctx) (hok : CtxOK C) (hc : TpgCodes C) :
    ∀ (L : List (NIdx × EIdx)) (w : BitVec 64) (H : List (BitVec 64)) (s : AState), C.H <+: H →
      TPList C.HB H w L →
      SpecR (σ := σ) (Pre (ctxH C H) s [(eqW, w)]) tpgsBody s (typePinsGuard C.fe L) (PostB (ctxH C H))
  | [], w, H, s, hp, hl => by
    refine specR_prologue (postB_locals _) (tpgs_none _ [w]) ?_
    simp only [TPList] at hl; subst hl
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    exact specR_returnI _ 1 rfl (fun t ht => ⟨H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | (n, t) :: L, w, H, s, hp, hl => by
    obtain ⟨o, w', rfl, h0, h1, h2, hL⟩ := hl
    refine specR_prologue (postB_locals _) (tpgs_none _ [_]) ?_
    have hokH := ctxOK_H hok H
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hol : o < H.length := (List.getElem?_eq_some_iff.mp h0).1
    have hHN' : H.length ≤ C.HN := hHN
    have hne : cellA C o ≠ 0 := ExSP.cellA_ne0 C hok o (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
      (fun h => absurd rfl h) (fun _ => ?_)
    refine UD.specR_heapLoadI' (C := ctxH C H) sbA (vv eqW) o _ h0 (by decide)
      (by simp +decide [sev, Env.get, ctxEnv]; rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) sbB _ (o + 1) _ h1 (by decide)
      (by simp +decide [sev, Env.get, ctxEnv]; exact cellA_add8 C o) ?_
    simp only [typePinsGuard]
    refine specR_boolCall (C := ctxH C H) sbX fTpg tpgParams [vv sbA, vv sbB] (tpgBody (ctxH C H))
      [Enc.idxW n, Enc.idxW t] (by decide) rfl (by decide) hc.tpg
      ⟨by simp +decide [sev, Env.get], by simp +decide [sev, Env.get], trivial⟩
      (tpg_spec (ctxH C H) hokH (by ctx_tr hc) s n t) (fun b s1 H1 hp1 => ?_)
    cases b
    · refine specR_ifI _ 1 (by simp +decide [sev, Env.get, boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
      exact specR_retF H1 hp1
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, boolW]) (fun h => absurd rfl h) (fun _ => ?_)
    simp only [ite_true]
    refine UD.specR_heapLoadI' (C := ctxH (ctxH C H) H1) sbZ _ (o + 2) _ (get_prefix h2 hp1) (by decide)
      (by simp +decide [sev, Env.get, ctxEnv]; exact cellA_add_ofNat C o 2) ?_
    refine specR_congr (m' := typePinsGuard C.fe L >>= fun x => pure x) (by simp) ?_
    refine specR_callNIH (C := ctxH C H1) sbX fTpgs [eqW] [vv sbZ] tpgsBody [w'] (by decide) rfl (by decide) hc.tpgs
      ⟨by simp +decide [sev, Env.get], trivial⟩ (PostB (ctxH C H1)) (fun b w _ _ => w = boolW b)
      (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [eqW] _ rfl hlk)
        (tpgs_spec C hok hc L w' H1 s1 (hp.trans hp1) (tpList_mono hp1 L w' hL)))
      (fun b w s2 H2 hp2 hw => ?_)
    subst hw
    exact specR_returnI _ _ (by simp +decide [sev, Env.get]) (fun t ht => ⟨H2, hp1.trans hp2, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Decl
