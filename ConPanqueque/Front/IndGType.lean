import ConPanqueque.Front.IndGRec
import ConPanqueque.T.Ind.CheckPos
import ConPanqueque.T.Core.IotaBody

/-! # The inductive line, general: the type loop

`indTypeLoop(…, I, …, fb)`: type record `I` (`fIndTypesAt`): safe, at the block's parameter count
(`ilP`); its stored constant `[3, name, lps, type, 0, ∅, 0, 0, ∅, 0, flags]` and the pointer to it in slot `I + 1`
of the pointer block at `ilOT`; its constructors' names (a block), checked to fit after the `|fb|`
constructors stored so far; its constructors (`indCtorLoopG` at offset `|fb|`, type name `ilTh`); then
itself at `I + 1` with the names appended to `fb` (`appendBlock`).  It answers the final `fb`: the
flattened constructor names of the types from `I` on, after the given ones. -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V ConPanqueque.ConsModel ConPanqueque.ConsTbl
open ConRon.Arena ConRon.Arena.Frontend

namespace ConPanqueque.Front

open ConPanqueque.T ConPanqueque.Scan
open ConLeche.Frontend (IdTable CVRec IndTypeRec IndCtorRec IndRecRec RuleRec scanIndTypes scanIndType scanIndCtors
  scanNatList)

set_option autoImplicit false

variable {σ : Type}

def fTypeLoop := ofString "indTypeLoop"
def ilEz := ofString "il_ez"
def ilFB := ofString "il_fb"
def ilNL := ofString "il_nl"
def ilF2 := ofString "il_f2"
def ilFl := ofString "il_fl"

def tyPsG : List MlS := [kBA, kBN, fTN, fTE, fCap, ilTpz, ilCp, ilI, ilNt, ilNc, ilOT, ilOB, ilEz, ilP, ilFB]
def tyModsG : List MlS := [ilQ, ilX, fU, fW3, fV2, ilR, ilTh, ilCB, ilNL, ilG, ilY, ilZ, ilF2, ilFl] ++ cvMods
def tyLG : List MlS := tyModsG

def tyArgsG (eI eF : ExpHOL 64) : List (ExpHOL 64) :=
  [vv kBA, vv kBN, vv fTN, vv fTE, vv fCap, vv ilTpz, vv ilCp, eI, vv ilNt, vv ilNc, vv ilOT, vv ilOB, vv ilEz, vv ilP, eF]

def tyTailG : ProgHOL 64 :=
  .seq (.call (some (some (.local, ilZ), none)) fTypeLoop (tyArgsG (.op .add [vv ilI, .const 1]) (vv ilF2))) (.return (vv ilZ))

/-- The constructors of the type: their names, the fit, the loop, the append. -/
def tyCtorsG (C : Ctx) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (callTo fV2 (fItF 0) [vv kBA, vv kBN, vv ilQ])
  (lstBlkP C fTN
    (.seq (.assign .local ilCB (vv kKA0))
    (.seq (.assign .local ilNL (.load .one (vv ilCB)))
    (.seq (.assign .local ilG (.load .one (vv ilFB)))
    (.seq (.assign .local ilY (.op .add [vv ilG, vv ilNL]))
    (.ite (.cmp .lower (vv ilNc) (vv ilY)) hang
    (.seq (.call (some (some (.local, ilZ), none)) fCtorLoopG (ctorArgsG (.const 0) (vv ilG) (vv ilNL)))
    (.seq (.call (some (some (.local, ilF2), none)) T.Ind.fCat [vv ilFB, vv ilCB, .const 0]) rest))))))))

def tyBodyG (C : Ctx) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (callTo ilQ fIndTypesAt [vv kBA, vv kBN, vv ilTpz, vv ilI])
  (.seq (callTo ilX (fItF 3) [vv kBA, vv kBN, vv ilQ])
  (.ite (.cmp .notEqual (vv ilX) (.const 0)) hang
  (.seq (callTo ilX (fItF 8) [vv kBA, vv kBN, vv ilQ])
  (.ite (.cmp .notEqual (vv ilX) (vv ilP)) hang
  (.seq (.call (some (some (.local, ilFl), none)) fFlagsOf [vv kBA, vv kBN, vv ilTpz, vv ilI])
  (.seq (.call (some (some (.local, ilX), none)) fFlagsOf [vv kBA, vv kBN, vv ilTpz, .const 0])
  (.ite (.cmp .notEqual (.cmp .equal (vv ilFl) (.const 0)) (.cmp .equal (vv ilX) (.const 0))) hang
  (.seq (callTo fU (fItF 5) [vv kBA, vv kBN, vv ilQ])
  (.seq (callTo fW3 (fItF 9) [vv kBA, vv kBN, vv ilQ])
  (.seq (callTo fV2 (fItF 4) [vv kBA, vv kBN, vv ilQ])
  (cvP C
    (allocWr C ilR [.const 3, vv fy, vv kKA0, vv fz, .const 0, vv ilEz, .const 0, .const 0, vv ilEz, .const 0, vv ilFl]
    (.seq (.store (slotE ilOT ilI 1) (vv ilR))
    (.seq (.assign .local ilTh (vv fy))
    (tyCtorsG C rest)))))))))))))))

def tyCoreG (C : Ctx) : ProgHOL 64 :=
  .ite (.cmp .lower (vv ilI) (vv ilNt)) (tyBodyG C tyTailG) (.return (vv ilFB))

def tyValsG (C : Ctx) (bufJ bsz jN jE cap pT pC I nT nC ob obC oe nP ofb : Nat) : List (BitVec 64) :=
  [cellA C bufJ, BitVec.ofNat 64 bsz, cellA C jN, cellA C jE, BitVec.ofNat 64 cap, BitVec.ofNat 64 pT,
    BitVec.ofNat 64 pC, BitVec.ofNat 64 I, BitVec.ofNat 64 nT, BitVec.ofNat 64 nC, cellA C ob, cellA C obC, cellA C oe,
    BitVec.ofNat 64 nP, cellA C ofb]

section
variable (C : Ctx) (bufJ bsz jN jE cap pT pC I nT nC ob obC oe nP ofb : Nat)

abbrev tyEnvG : Env := ctxEnv C ++ tyPsG.zip (tyValsG C bufJ bsz jN jE cap pT pC I nT nC ob obC oe nP ofb)

theorem tyEnvG_get :
    (tyEnvG C bufJ bsz jN jE cap pT pC I nT nC ob obC oe nP ofb).get kBA = some (cellA C bufJ) ∧
    (tyEnvG C bufJ bsz jN jE cap pT pC I nT nC ob obC oe nP ofb).get kBN = some (BitVec.ofNat 64 bsz) ∧
    (tyEnvG C bufJ bsz jN jE cap pT pC I nT nC ob obC oe nP ofb).get fTN = some (cellA C jN) ∧
    (tyEnvG C bufJ bsz jN jE cap pT pC I nT nC ob obC oe nP ofb).get fTE = some (cellA C jE) ∧
    (tyEnvG C bufJ bsz jN jE cap pT pC I nT nC ob obC oe nP ofb).get fCap = some (BitVec.ofNat 64 cap) ∧
    (tyEnvG C bufJ bsz jN jE cap pT pC I nT nC ob obC oe nP ofb).get ilTpz = some (BitVec.ofNat 64 pT) ∧
    (tyEnvG C bufJ bsz jN jE cap pT pC I nT nC ob obC oe nP ofb).get ilCp = some (BitVec.ofNat 64 pC) ∧
    (tyEnvG C bufJ bsz jN jE cap pT pC I nT nC ob obC oe nP ofb).get ilI = some (BitVec.ofNat 64 I) ∧
    (tyEnvG C bufJ bsz jN jE cap pT pC I nT nC ob obC oe nP ofb).get ilNt = some (BitVec.ofNat 64 nT) ∧
    (tyEnvG C bufJ bsz jN jE cap pT pC I nT nC ob obC oe nP ofb).get ilNc = some (BitVec.ofNat 64 nC) ∧
    (tyEnvG C bufJ bsz jN jE cap pT pC I nT nC ob obC oe nP ofb).get ilOT = some (cellA C ob) ∧
    (tyEnvG C bufJ bsz jN jE cap pT pC I nT nC ob obC oe nP ofb).get ilOB = some (cellA C obC) ∧
    (tyEnvG C bufJ bsz jN jE cap pT pC I nT nC ob obC oe nP ofb).get ilEz = some (cellA C oe) ∧
    (tyEnvG C bufJ bsz jN jE cap pT pC I nT nC ob obC oe nP ofb).get ilP = some (BitVec.ofNat 64 nP) ∧
    (tyEnvG C bufJ bsz jN jE cap pT pC I nT nC ob obC oe nP ofb).get ilFB = some (cellA C ofb) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp +decide [tyEnvG, ctxEnv, tyPsG, tyValsG, Env.get]

theorem tyLG_none : ∀ y, y ∈ tyLG → (tyEnvG C bufJ bsz jN jE cap pT pC I nT nC ob obC oe nP ofb).get y = none :=
  Knot.params_none C tyLG tyPsG _ (by decide) (by decide)

end

/-- A type's name handle, read through the table. -/
def tyName (st : StateD) (t : IndTypeRec) : NIdx := (st.names.get? t.cv.name).getD default

/-- The flattened constructor-name words of the types from `I` on. -/
def namesFrom (st : StateD) (tys : List IndTypeRec) (I : Nat) : List (BitVec 64) :=
  ((tys.drop I).map (fun t => tWords st.names t.ctors)).flatten

/-- Does the block's first type record carry the feature flags? -/
def flSome (tys : List IndTypeRec) : Bool := (tys.head?.bind indTypeRecFlags).isSome

theorem flSome_eq {tys : List IndTypeRec} (h : 0 < tys.length) : flSome tys = (indTypeRecFlags tys[0]).isSome := by
  cases tys with
  | nil => simp at h
  | cons t ts => rfl

/-- The flags word is zero exactly when there are no flags. -/
theorem flagOW_eq0 (o : Option ConLeche.IndFlags) : T.Ind.flagOW o = 0 ↔ o.isSome = false := by
  cases o with
  | none => simp [T.Ind.flagOW]
  | some f =>
    obtain ⟨a, b, c, d, e⟩ := f
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- A type record's twin facts and bounds (`fb`: do the block's records carry the feature flags?). -/
structure TyOKG (st : StateD) (fb : Bool) (nP : Nat) (t : IndTypeRec) : Prop where
  fp : indTypeRecFlagsPartial t = false
  fs : (indTypeRecFlags t).isSome = fb
  u : t.isUnsafe = false
  np : t.numParams = nP
  nm : (st.names.get? t.cv.name).isSome
  ty : (st.exprs.get? t.cv.type).isSome
  lps : ∀ x ∈ t.cv.levelParams, (st.names.get? x).isSome
  lpl : t.cv.levelParams.length < B55
  cn : ∀ j (hj : j < t.ctors.length), (st.names.get? t.ctors[j]).isSome

/-- After the loop from `I` (the constructors of the types before `I` stored): an image keeping every cell
outside the type slots `I …` and the constructor slots `tyOff tys I …`, the types `I …` and their constructors
stored with their facts, and all constructors fit. -/
def TyFactsG (C : Ctx) (s : AState) (st : StateD) (tys : List IndTypeRec) (cts : List IndCtorRec) (nP ob obC X I : Nat)
    (H' : List (BitVec 64)) : Prop :=
  C.H.length ≤ H'.length ∧
    (∀ c v, C.H[c]? = some v → (c < ob + 1 + I ∨ ob + 1 + tys.length ≤ c) →
      (c < obC + 2 + tyOff tys I ∨ obC + 2 + cts.length ≤ c) → H'[c]? = some v) ∧
    (∀ i (hI : I ≤ i) (hi : i < tys.length), ∃ o, X ≤ o ∧ H'[ob + 1 + i]? = some (cellA C o) ∧
      RCIE X C H' o (.indInfo (cvOfD st tys[i].cv) { flags := indTypeRecFlags tys[i] }) ∧ TyOKG st (flSome tys) nP tys[i]) ∧
    (∀ i (hI : I ≤ i) (hi : i < tys.length) j (hj : j < tys[i].ctors.length) (hg : tyOff tys i + j < cts.length),
      ∃ o, X ≤ o ∧ H'[obC + 2 + (tyOff tys i + j)]? = some (cellA C o) ∧
      RCIE X C H' o (.ctorInfo (cvOfD st cts[tyOff tys i + j].cv) cts[tyOff tys i + j].numParams
        cts[tyOff tys i + j].numFields (tyName st tys[i])) ∧
      CtorOK st s tys[i] (tyName st tys[i]) cts[tyOff tys i + j] j ((st.names.get? tys[i].ctors[j]).getD default)) ∧
    tyOff tys tys.length ≤ cts.length

def TyPostG (C : Ctx) (s : AState) (st : StateD) (tys : List IndTypeRec) (cts : List IndCtorRec) (nP ob obC X I : Nat)
    (fbW : List (BitVec 64)) : Unit → BitVec 64 → AState → PState σ → Prop :=
  fun _ w s' u => s' = s ∧ ∃ H', SR (ctxH C H') s u ∧ TyFactsG C s st tys cts nP ob obC X I H' ∧
    ∃ o, w = cellA C o ∧ BlkAt H' o (fbW ++ namesFrom st tys I)

theorem namesFrom_cons (st : StateD) (tys : List IndTypeRec) (I : Nat) (hI : I < tys.length) :
    namesFrom st tys I = tWords st.names tys[I].ctors ++ namesFrom st tys (I + 1) := by
  unfold namesFrom
  rw [List.drop_eq_getElem_cons hI, List.map_cons, List.flatten_cons]

theorem namesFrom_end (st : StateD) (tys : List IndTypeRec) : namesFrom st tys tys.length = [] := by
  simp [namesFrom]

/-! ## Appending with a fresh or unchanged result -/

theorem specR_appendFI {β : Type} {C : Ctx} (hok : CtxOK C)
    (hc : C.code.lookup T.ExPre.fAppend = some (T.ExPre.appParams.map (fun p => (p, ShapeHOL.one)), T.ExPre.appBody C, .one))
    {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64} {m : AM β}
    {R : β → BitVec 64 → AState → PState σ → Prop} (H : List (BitVec 64)) (x : MlS) (src e : ExpHOL 64)
    (xs : List (BitVec 64)) (v : BitVec 64) (o : Nat) (hb : BlkAt H o xs) (hx : x ∈ D)
    (gsrc : sev Γ src = some (cellA C o)) (ge : sev Γ e = some v)
    (hk : ∀ (H' : List (BitVec 64)) o', H <+: H' → H.length ≤ o' → BlkAt H' o' (xs ++ [v]) →
      SpecR (Inv (ctxH C H') s ((x, cellA C o') :: Γ) [] D) rest s m R) :
    SpecR (Inv (ctxH C H) s Γ M D) (.seq (.call (some (some (.local, x), none)) T.ExPre.fAppend [src, e]) rest) s m R := by
  refine T.Ind.specR_pureBind (xs ++ [v]) ?_
  refine specR_callNIH (C := ctxH C H) x T.ExPre.fAppend T.ExPre.appParams [src, e] (T.ExPre.appBody C) [cellA C o, v]
    (by decide) rfl hx hc ⟨gsrc, ge, trivial⟩
    (fun a w s' st => (pure (xs ++ [v]) : AM (List (BitVec 64))) s = .ok (a, s') ∧ T.ExPre.PostBW (ctxH C H) s a w s' st)
    (fun a w s' H' => (pure (xs ++ [v]) : AM (List (BitVec 64))) s = .ok (a, s') ∧
      ∃ o, H.length ≤ o ∧ w = cellA C o ∧ BlkAt H' o a)
    (fun a w s' st ⟨hrun, _, H', o, hp', h0, hw, hb, hsr⟩ => ⟨H', hp', ⟨hrun, o, h0, hw, hb⟩, hsr⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu T.ExPre.appParams _ rfl hlk)
      (T.ExPre.app_spec (ctxH C H) (ctxOK_H hok H) s o xs v hb)))
    (fun a w s2 H2 hp2 ⟨hrun, o2, h02, hw, hb2⟩ => ?_)
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨hra, hs2⟩ := hrun
  subst hw; subst hs2; subst hra
  exact hk H2 o2 hp2 h02 hb2

/-- `cat_spec`, also saying the answer is the first block or fresh. -/
theorem catF_spec (C : Ctx) (hok : CtxOK C) (hc : T.Ind.CatCodes C) (ys : List (BitVec 64)) (ob : Nat)
    (hyl : ys.length < 2 ^ 58) :
    ∀ f j (xs : List (BitVec 64)) (oa : Nat) (H : List (BitVec 64)) (s : AState), ys.length - j = f → j ≤ ys.length →
      BlkAt H oa xs → BlkAt H ob ys →
      SpecR (σ := σ) (Pre (ctxH C H) s (T.Ind.catParams.zip [cellA C oa, cellA C ob, BitVec.ofNat 64 j])) T.Ind.catBody s
        (pure (xs ++ ys.drop j) : AM (List (BitVec 64)))
        (fun r w s' st => ∃ H' o, H <+: H' ∧ s' = s ∧ w = cellA C o ∧ BlkAt H' o r ∧ (o = oa ∨ H.length ≤ o) ∧
          SR (ctxH C H') s' st) := by
  intro f
  induction f with
  | zero =>
    intro j xs oa H s hf hj ha hb
    have hjl : j = ys.length := by omega
    subst hjl
    refine specR_prologue (fun a w s' st L ⟨H', o, h1, h2, h3, h4, h5, hsr⟩ => ⟨H', o, h1, h2, h3, h4, h5,
      sr_of_eq hsr rfl rfl rfl rfl⟩) (T.Ind.cat_none _ _) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) T.Ind.catL (vv T.Ind.catB) ob _ hb.1 (by decide)
      (by simp +decide [sev, Env.get, T.Ind.catParams, ctxEnv]; rfl) ?_
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, T.Ind.catParams, ctxEnv,
        Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_length, List.append_nil]
    exact specR_returnI _ (cellA C oa) (by simp +decide [sev, Env.get_cons, Env.get, T.Ind.catParams, ctxEnv])
      (fun t ht => ⟨H, oa, List.prefix_refl _, rfl, rfl, ha, Or.inl rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f _ =>
    intro j xs oa H s hf hj ha hb
    have hjl : j < ys.length := by omega
    refine specR_prologue (fun a w s' st L ⟨H', o, h1, h2, h3, h4, h5, hsr⟩ => ⟨H', o, h1, h2, h3, h4, h5,
      sr_of_eq hsr rfl rfl rfl rfl⟩) (T.Ind.cat_none _ _) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) T.Ind.catL (vv T.Ind.catB) ob _ hb.1 (by decide)
      (by simp +decide [sev, Env.get, T.Ind.catParams, ctxEnv]; rfl) ?_
    have hlw := ConPanqueque.T.Decl.nd_lt_iff j ys.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp only [sev, sev_vv, Env.get_cons]; simp +decide [Env.get, T.Ind.catParams, ctxEnv,
        Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hjl]) (fun _ => ?_) (fun h => absurd h (by decide))
    refine specR_congr (m' := (pure (xs ++ ys.drop j) : AM (List (BitVec 64))) >>= fun r => pure r)
      (by simp only [bind_pure]) ?_
    refine specR_callNIH (C := ctxH C H) T.Ind.catR T.ExPre.fBlkCat T.ExPre.bcParams
      [vv T.Ind.catA, vv T.Ind.catB, vv T.Ind.catJ] (T.ExPre.bcBody C)
      [cellA C oa, cellA C ob, BitVec.ofNat 64 j] (by decide) rfl (by decide) hc.bc
      ⟨by simp +decide [sev, Env.get_cons, Env.get, T.Ind.catParams, ctxEnv] <;> rfl,
        by simp +decide [sev, Env.get_cons, Env.get, T.Ind.catParams, ctxEnv] <;> rfl,
        by simp +decide [sev, Env.get_cons, Env.get, T.Ind.catParams, ctxEnv], trivial⟩
      (T.ExPre.PostBC (ctxH C H) s)
      (fun r w s' H' => s' = s ∧ ∃ o, w = cellA C o ∧ H.length ≤ o ∧ BlkAt H' o r)
      (fun r w s' st ⟨H', o, hp', hs', hw, ho, hb', hsr⟩ => ⟨H', hp', ⟨hs', o, hw, ho, hb'⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu T.ExPre.bcParams _ rfl hlk)
        (T.ExPre.bc_spec C hok xs ys oa ob j H s hj hyl ha hb))
      (fun r w s1 H3 hp3 ⟨hs1, o3, hw3, ho3, hb3⟩ => ?_)
    subst hs1; subst hw3
    exact specR_returnI _ (cellA C o3) (by simp [sev, Env.get_cons])
      (fun t ht => ⟨H3, o3, hp3, rfl, rfl, hb3, Or.inr ho3, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

theorem tyCoreG_spec (C0 : Ctx) (hok : CtxOK C0) (cc : ILCodes σ C0)
    (hcL : C0.code.lookup fCtorLoopG = some (ctorPsG.map (fun p => (p, ShapeHOL.one)), prologue ctorLG (ctorCoreG C0), .one))
    (hcT : C0.code.lookup fTypeLoop = some (tyPsG.map (fun p => (p, ShapeHOL.one)), prologue tyLG (tyCoreG C0), .one))
    (hcat : T.Ind.CatCodes C0)
    (hcF : C0.code.lookup fFlagsOf = some (ffPs.map (fun p => (p, ShapeHOL.one)), prologue ffL ffCore, .one))
    (s : AState) (st : StateD) (jN jE cap bufJ : Nat) (b : ByteArray)
    (hreln : TblRel C0.H jN cap st.names) (hrele : TblRel C0.H jE cap st.exprs) (hcap : 8 * cap < 2 ^ 64)
    (hcapN : cap ≤ natCap) (hbuf : BufOK C0 bufJ b)
    (tys : List IndTypeRec) (pT eT : USize) (hpT : scanIndTypes b pT = .ok tys eT)
    (cts : List IndCtorRec) (pC eC : USize) (hpC : scanIndCtors b pC = .ok cts eC)
    (hnT : tys.length < B55) (hnC : cts.length < B55) (nP : Nat) (hnP : nP < B55)
    (ob obC oe X : Nat) (hobC : obC + 1 = ob + tys.length) (hob : C0.H.length ≤ ob) (hXH : obC + 2 + cts.length ≤ X)
    (hXe : X ≤ oe) :
    ∀ n I (H : List (BitVec 64)) (fbW : List (BitVec 64)) (ofb : Nat), tys.length - I = n → I ≤ tys.length →
      C0.H <+: H → X ≤ H.length → BlkAt H ofb fbW → X ≤ ofb → fbW.length = tyOff tys I →
      tyOff tys I ≤ cts.length → H[oe]? = some 0 →
      SpecR (Inv (σ := σ) (ctxH C0 H) s (tyEnvG (ctxH C0 H) bufJ b.size jN jE cap pT.toNat pC.toNat I tys.length
          cts.length ob obC oe nP ofb) [] (ctxLocals ++ tyLG)) (tyCoreG C0) s (pure ())
        (TyPostG (ctxH C0 H) s st tys cts nP ob obC X I fbW) := by
  have hplat := hbuf.plat
  have hsm := hbuf.small
  have hB : B55 = 2 ^ 55 := rfl
  intro n
  induction n with
  | zero =>
    intro I H fbW ofb hn hI hp hX hfb hXf hfl hOI he
    have hI' : I = tys.length := by omega
    subst hI'
    obtain ⟨-, -, -, -, -, -, -, gI, gN, -, -, -, -, -, gFB⟩ := tyEnvG_get (ctxH C0 H) bufJ b.size jN jE cap pT.toNat
      pC.toNat tys.length tys.length cts.length ob obC oe nP ofb
    unfold tyCoreG
    refine specR_ifI _ _ (sev_lower_nat _ ilI ilNt _ _ gI gN (by unfold B55 at hnT; omega) (by unfold B55 at hnT; omega))
      (fun hw => absurd (bw_ne0 hw) (Nat.lt_irrefl _)) (fun _ => ?_)
    exact specR_returnI (vv ilFB) (cellA C0 ofb) (by simp only [sev, vv]; exact gFB) (fun u hu => ⟨rfl, H,
      sr_of_eq hu.sr rfl rfl rfl rfl, ⟨Nat.le_refl _, fun c v hc _ _ => hc, fun i hi hi' => absurd hi' (by omega),
        fun i hi hi' => absurd hi' (by omega), by omega⟩, ofb, rfl, by simpa [namesFrom_end] using hfb⟩)
  | succ n ih =>
    intro I H fbW ofb hn hI hp hX hfb hXf hfl hOI he
    have hIn : I < tys.length := by omega
    let base := tyEnvG (ctxH C0 H) bufJ b.size jN jE cap pT.toNat pC.toNat I tys.length cts.length ob obC oe nP ofb
    obtain ⟨gBA, gBN, gTN, gTE, gC, gTp, gCp, gI, gN, gNc, gOT, gOB, gE, gP, gFB⟩ := tyEnvG_get (ctxH C0 H) bufJ b.size
      jN jE cap pT.toNat pC.toNat I tys.length cts.length ob obC oe nP ofb
    unfold tyCoreG
    refine specR_ifI _ _ (sev_lower_nat _ ilI ilNt _ _ gI gN (by unfold B55 at hnT; omega) (by unfold B55 at hnT; omega))
      (fun _ => ?_) (fun hw => absurd hIn (bw_eq0 hw))
    unfold tyBodyG
    have hD : ∀ x ∈ tyLG, x ∈ ctxLocals ++ tyLG := fun x hx => by simp [hx]
    have hokH := ctxOK_H hok H
    have hbufH := bufOK_prefix hbuf hp
    have g0 : ∀ y, y ∉ tyLG → base.get y = base.get y := fun _ _ => rfl
    -- the type record
    refine specR_scan4 hokH bufJ b hbufH ilQ fIndTypesAt ilTpz (vv ilI) _ pT.toNat I _ (hD ilQ (by decide))
      cc.typesAt gBA gBN gTp (by simpa [sev, vv] using gI)
      (fun u hb hu l1 l2 l3 l4 => indTypeAt_sound u _ b hplat hb (cc.sc u hu) (cc.ic u hu) pT eT tys hpT I
        (by unfold B55 at hnT; omega) l1 l2 l3 l4) (fun wq hq => ?_)
    obtain ⟨q, eq, rfl, hqb, hsq⟩ := hq hIn
    have k1 := keepL_cons g0 ilQ (BitVec.ofNat 64 q.toNat) (by decide)
    refine specR_scan3 hokH bufJ b hbufH ilX (fItF 3) ilQ _ q.toNat _ (hD ilX (by decide)) (cc.typeF 3 (by decide))
      ((k1 _ (by decide)).trans gBA) ((k1 _ (by decide)).trans gBN) (by envg)
      (fun u hb hu l1 l2 l3 => indTypeField_sound u _ b hplat hb (cc.sc u hu) q hqb l1 l2 l3 3 (by decide) _ eq hsq)
      (fun w3 hw3 => ?_)
    simp only [IndTypeField] at hw3; subst hw3
    refine specR_eqcGuardI ilX (bw (tys[I].isUnsafe = true)) 0 (by envg) (fun hu0 => ?_)
    have hu : tys[I].isUnsafe = false := by cases h : tys[I].isUnsafe <;> simp_all [bw]
    have k2 := keepL_cons k1 ilX (bw (tys[I].isUnsafe = true)) (by decide)
    have k3 := k2
    refine specR_scan3 hokH bufJ b hbufH ilX (fItF 8) ilQ _ q.toNat _ (hD ilX (by decide)) (cc.typeF 8 (by decide))
      ((k3 _ (by decide)).trans gBA) ((k3 _ (by decide)).trans gBN) (by envg)
      (fun u hb hu l1 l2 l3 => indTypeField_sound u _ b hplat hb (cc.sc u hu) q hqb l1 l2 l3 8 (by decide) _ eq hsq)
      (fun w8 hw8 => ?_)
    simp only [IndTypeField] at hw8; subst hw8
    have k4 := keepL_cons k3 ilX (Scan.natW tys[I].numParams) (by decide)
    refine specR_eqGuardI ilX ilP (Scan.natW tys[I].numParams) (BitVec.ofNat 64 nP) (by envg)
      ((k4 _ (by decide)).trans gP) (fun he8 => ?_)
    have hnp : tys[I].numParams = nP := natW_eq_small hnP he8
    -- the feature flags
    refine specR_flagsI (ctxH C0 H) hokH (cc.toH H) hcF bufJ b hbufH tys pT eT hpT I hIn hnT ilFl (hD ilFl (by decide))
      (vv ilI) ((k4 _ (by decide)).trans gBA) ((k4 _ (by decide)).trans gBN) ((k4 _ (by decide)).trans gTp)
      (by simp only [sev, vv]; exact (k4 _ (by decide)).trans gI) _ (fun hfp => ?_)
    have k4a := keepL_cons k4 ilFl (T.Ind.flagOW (indTypeRecFlags tys[I])) (by decide)
    refine specR_flagsI (ctxH C0 H) hokH (cc.toH H) hcF bufJ b hbufH tys pT eT hpT 0 (by omega) hnT ilX (hD ilX (by decide))
      (.const 0) ((k4a _ (by decide)).trans gBA) ((k4a _ (by decide)).trans gBN) ((k4a _ (by decide)).trans gTp)
      rfl _ (fun _ => ?_)
    have k4 := keepL_cons k4a ilX (T.Ind.flagOW (indTypeRecFlags tys[0])) (by decide)
    refine specR_ifI _ (bw (bw (T.Ind.flagOW (indTypeRecFlags tys[I]) = 0) ≠ bw (T.Ind.flagOW (indTypeRecFlags tys[0]) = 0)))
      (by
        show (do let x ← sev _ (.cmp .equal (vv ilFl) (.const 0))
                 let y ← sev _ (.cmp .equal (vv ilX) (.const 0))
                 pure (if Flapjack.Compiler.Encoders.Asm.wordCmpHOL .notEqual x y then (1 : BitVec 64) else 0)) = _
        rw [sev_eq_c' _ ilFl (T.Ind.flagOW (indTypeRecFlags tys[I])) 0 (by envg),
          sev_eq_c' _ ilX (T.Ind.flagOW (indTypeRecFlags tys[0])) 0 (by envg)]
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        congr 1; simp only [Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
        generalize bw (T.Ind.flagOW (indTypeRecFlags tys[I]) = 0) = p
        generalize bw (T.Ind.flagOW (indTypeRecFlags tys[0]) = 0) = q
        by_cases h : p = q <;> simp [h, bw]) (fun _ => specR_hangI) (fun hfe => ?_)
    have hfs : (indTypeRecFlags tys[I]).isSome = flSome tys := by
      rw [flSome_eq (by omega)]
      have h := Classical.byContradiction (bw_eq0 hfe)
      have h1 := flagOW_eq0 (indTypeRecFlags tys[I])
      have h2 := flagOW_eq0 (indTypeRecFlags tys[0])
      cases e1 : (indTypeRecFlags tys[I]).isSome <;> cases e2 : (indTypeRecFlags tys[0]).isSome <;>
        simp_all [bw]
    refine specR_scan3 hokH bufJ b hbufH fU (fItF 5) ilQ _ q.toNat _ (hD fU (by decide)) (cc.typeF 5 (by decide))
      ((k4 _ (by decide)).trans gBA) ((k4 _ (by decide)).trans gBN) (by envg)
      (fun u hb hu l1 l2 l3 => indTypeField_sound u _ b hplat hb (cc.sc u hu) q hqb l1 l2 l3 5 (by decide) _ eq hsq)
      (fun w5 hw5 => ?_)
    simp only [IndTypeField] at hw5; subst hw5
    have k5 := keepL_cons k4 fU (Scan.natW tys[I].cv.name) (by decide)
    refine specR_scan3 hokH bufJ b hbufH fW3 (fItF 9) ilQ _ q.toNat _ (hD fW3 (by decide)) (cc.typeF 9 (by decide))
      ((k5 _ (by decide)).trans gBA) ((k5 _ (by decide)).trans gBN) (by envg)
      (fun u hb hu l1 l2 l3 => indTypeField_sound u _ b hplat hb (cc.sc u hu) q hqb l1 l2 l3 9 (by decide) _ eq hsq)
      (fun w9 hw9 => ?_)
    simp only [IndTypeField] at hw9; subst hw9
    have k6 := keepL_cons k5 fW3 (Scan.natW tys[I].cv.type) (by decide)
    refine specR_scan3 hokH bufJ b hbufH fV2 (fItF 4) ilQ _ q.toNat _ (hD fV2 (by decide)) (cc.typeF 4 (by decide))
      ((k6 _ (by decide)).trans gBA) ((k6 _ (by decide)).trans gBN) (by envg)
      (fun u hb hu l1 l2 l3 => indTypeField_sound u _ b hplat hb (cc.sc u hu) q hqb l1 l2 l3 4 (by decide) _ eq hsq)
      (fun w4 hw4 => ?_)
    simp only [IndTypeField] at hw4
    have k7 := keepL_cons k6 fV2 w4 (by decide)
    refine cvP_spec (ctxH C0 H) hokH cc.nc cc.cN cc.cI s _ [] _ (fun x hx => hD x (by simp [tyLG, tyModsG, hx]))
      st jN jE cap bufJ b (tblRel_prefix hreln hp) (tblRel_prefix hrele hp) hcap hcapN hbufH tys[I].cv w4 hw4
      ((k7 _ (by decide)).trans gTN) ((k7 _ (by decide)).trans gTE) ((k7 _ (by decide)).trans gC) (by envg) (by envg)
      (by envg) ((k7 _ (by decide)).trans gBA) ((k7 _ (by decide)).trans gBN) _
      (fun H1 olT Γ1 T tyh nT hp1 holT hblkT hT hty hlpT hlplT hnT' hrunT hdenT h1y h1z h1T h1K h1k => ?_)
    have k8 : ∀ y, y ∉ tyLG → Γ1.get y = base.get y := fun y hy => by
      rw [h1k y (fun h => hy (by simp [tyLG, tyModsG, h]))]; exact k7 y hy
    have hp1' : H <+: H1 := hp1
    have holT' : H.length ≤ olT := holT
    -- the type former's record and its slot
    refine specR_allocWrI (ctxH C0 H1) (ctxOK_H hok H1) ilR (hD ilR (by decide))
      [.const 3, vv fy, vv kKA0, vv fz, .const 0, vv ilEz, .const 0, .const 0, vv ilEz, .const 0, vv ilFl]
      [BitVec.ofNat 64 3, Enc.idxW T, cellA C0 olT, Enc.idxW tyh, 0, cellA C0 oe, 0, 0, cellA C0 oe, 0,
        ConPanqueque.T.Ind.flagOW (indTypeRecFlags tys[I])] rfl (by simp)
      (fun v i hi => ?_) (fun H2 oT hp2 hoT _ hw2 => ?_)
    · have gE' : Env.get ((ilR, v) :: Γ1) ilEz = some (cellA C0 oe) := by
        rw [ConPanqueque.T.Env.get_cons, ite_eq_right (by decide), k8 _ (by decide)]; exact gE
      simp only [List.length_cons, List.length_nil] at hi
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.getD_cons_succ, List.getD_cons_zero, sev, vv]
      all_goals first
        | rfl
        | (rw [ConPanqueque.T.Env.get_cons, ite_eq_right (show ilFl ≠ ilR by decide), h1k _ (by decide)]; envg)
        | exact gE'
        | (rw [ConPanqueque.T.Env.get_cons, ite_eq_right (by decide)]; first | exact h1y | exact h1K | exact h1z)
    have hp2' : H1 <+: H2 := hp2
    have hoT' : H1.length ≤ oT := hoT
    have hl1 := hp1'.length_le
    have hl2 := hp2'.length_le
    have k9 := keepL_cons k8 ilR (cellA C0 oT) (by decide)
    refine specR_heapStoreI (C := ctxH (ctxH C0 H1) H2) (ctxOK_H hok H2) (slotE ilOT ilI 1) (vv ilR) (ob + 1 + I)
      (by show ob + 1 + I < H2.length; omega) (cellA C0 oT)
      (sev_slot _ (ctxH (ctxH C0 H1) H2) ilOT ilI ob I 1 ((k9 _ (by decide)).trans gOT) ((k9 _ (by decide)).trans gI)
        (by unfold B55 at hnT; omega))
      (by simp only [sev, vv, ConPanqueque.T.Env.get_cons, ite_true]; rfl) ?_
    let H2s := H2.set (ob + 1 + I) (cellA C0 oT)
    have hl2s : H2s.length = H2.length := by simp [H2s]
    have hpH2s : C0.H <+: H2s := prefix_set_ge (hp.trans (hp1'.trans hp2')) _ (by omega) _
    have hcvT := cvOfD_eq st tys[I].cv T tyh hT hty
    have he2 : H2[oe]? = some 0 := getElem?_prefix (hp1'.trans hp2') he
    have hrT : RCIE X C0 H2s oT (.indInfo (cvOfD st tys[I].cv) { flags := indTypeRecFlags tys[I] }) := by
      refine rcie_keep (rcie_ind X C0 H2 oT olT oe (cvOfD st tys[I].cv) _ (by omega) (by omega) hXe (fun i hi => ?_) ?_ he2)
        (keepsAbove_set_lt (by omega) _)
      · rw [hcvT]; have := hw2 i (by simpa using hi); simpa using this
      · rw [tWords_cvOfD]; exact blkAt_mono hblkT hp2'
    have hslotT : H2s[ob + 1 + I]? = some (cellA C0 oT) := by simp [H2s, List.getElem?_set]; omega
    refine specR_assignI ilTh (vv fy) (Enc.idxW T) (hD ilTh (by decide)) (by
      simp only [sev, vv, ConPanqueque.T.Env.get_cons, ite_eq_right (show fy ≠ ilR by decide)]; exact h1y) ?_
    have k10 := keepL_cons k9 ilTh (Enc.idxW T) (by decide)
    -- the constructor names
    unfold tyCtorsG
    have hokS := ctxOK_H hok H2s
    have hbufS := bufOK_prefix hbuf hpH2s
    refine specR_scan3 hokS bufJ b hbufS fV2 (fItF 0) ilQ _ q.toNat _ (hD fV2 (by decide)) (cc.typeF 0 (by decide))
      ((k10 _ (by decide)).trans gBA) ((k10 _ (by decide)).trans gBN)
      (by rw [ConPanqueque.T.Env.get_cons, ite_eq_right (by decide), ConPanqueque.T.Env.get_cons, ite_eq_right (by decide),
        h1k _ (by decide)]; envg)
      (fun u hb hu l1 l2 l3 => indTypeField_sound u _ b hplat hb (cc.sc u hu) q hqb l1 l2 l3 0 (by decide) _ eq hsq)
      (fun w0 hw0 => ?_)
    simp only [IndTypeField] at hw0
    have hctl : tys[I].ctors.length < 2 ^ 60 := by
      rcases hw0 with ⟨p0, e0, -, hsc0⟩ | ⟨h0, -⟩
      · have := scanNatList_len hsc0; omega
      · rw [h0]; simp
    have k11 := keepL_cons k10 fV2 w0 (by decide)
    change SpecR _ (lstBlkP (ctxH C0 H2s) fTN _) _ _ _
    refine lstBlk_spec (ctxH C0 H2s) hokS cc.nc cc.cN s _ [] _ (fun x hx => hD x (by simp [tyLG, tyModsG, cvMods, hx]))
      fTN (by decide) st.names jN cap (tblRel_prefix hreln hpH2s) hcap hcapN bufJ b hbufS tys[I].ctors hctl
      w0 hw0 ((k11 _ (by decide)).trans gTN) ((k11 _ (by decide)).trans gC) ((k11 _ (by decide)).trans gBA)
      ((k11 _ (by decide)).trans gBN) (by envg) _ (fun H3 cb Γ3 hp3 hcb3 hblkC hallC hka3 hkeep3 => ?_)
    have k12 : ∀ y, y ∉ tyLG → Γ3.get y = base.get y := fun y hy => by
      rw [hkeep3 y (fun h => hy (by simp [tyLG, tyModsG, cvMods, h]))]; exact k11 y hy
    have hp3' : H2s <+: H3 := hp3
    have hcb3' : H2s.length ≤ cb := hcb3
    have hl3 := hp3'.length_le
    have hpH3 : C0.H <+: H3 := hpH2s.trans hp3'
    refine specR_assignI ilCB (vv kKA0) (cellA C0 cb) (hD ilCB (by decide)) (by simp only [sev, vv]; exact hka3) ?_
    have k13 := keepL_cons k12 ilCB (cellA C0 cb) (by decide)
    have hlenW : (tWords st.names tys[I].ctors).length = tys[I].ctors.length := by simp [tWords]
    refine specR_heapLoadV ilNL (vv ilCB) cb (BitVec.ofNat 64 tys[I].ctors.length) (by rw [← hlenW]; exact hblkC.1)
      (hD ilNL (by decide)) (by simp only [sev, vv]; envg; rfl) ?_
    have k14 := keepL_cons k13 ilNL (BitVec.ofNat 64 tys[I].ctors.length) (by decide)
    have hfb3 : H3[ofb]? = some (BitVec.ofNat 64 fbW.length) := by
      have h0 : H[ofb]? = some (BitVec.ofNat 64 fbW.length) := hfb.1
      refine getElem?_prefix hp3' ?_
      simp only [H2s]; rw [List.getElem?_set, ite_eq_right (by omega)]; exact getElem?_prefix (hp1'.trans hp2') h0
    refine specR_heapLoadV ilG (vv ilFB) ofb (BitVec.ofNat 64 fbW.length) hfb3 (hD ilG (by decide))
      (by simp only [sev, vv]; rw [k14 _ (by decide)]; exact gFB) ?_
    have k15 := keepL_cons k14 ilG (BitVec.ofNat 64 fbW.length) (by decide)
    have hL : tys[I].ctors.length ≤ cts.length ∨ cts.length < tys[I].ctors.length := by omega
    refine specR_assignI ilY (.op .add [vv ilG, vv ilNL]) (BitVec.ofNat 64 (fbW.length + tys[I].ctors.length))
      (hD ilY (by decide)) (by
        simp only [sev, vv]; envg
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]) ?_
    have k16 := keepL_cons k15 ilY (BitVec.ofNat 64 (fbW.length + tys[I].ctors.length)) (by decide)
    refine specR_ifI _ (bw (cts.length < fbW.length + tys[I].ctors.length)) (sev_lower_nat _ ilNc ilY _ _
      ((k16 _ (by decide)).trans gNc) (by envg) (by unfold B55 at hnC; omega) (by unfold B55 at hnC; omega))
      (fun _ => specR_hangI) (fun hw => ?_)
    have hfit : fbW.length + tys[I].ctors.length ≤ cts.length := by have := bw_eq0 hw; omega
    have hO : tyOff tys (I + 1) = tyOff tys I + tys[I].ctors.length := tyOff_succ tys I hIn
    -- the constructors
    have hp03 : C0.H <+: H3 := hpH3
    have hTn : tyName st tys[I] = T := by simp [tyName, hT]
    refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => pure ()) rfl ?_
    refine specR_protoCall (C := ctxH C0 H3) ilZ fCtorLoopG ctorPsG (by decide) ctorLG (ctorCoreG C0)
      (ctorArgsG (.const 0) (vv ilG) (vv ilNL))
      (ctorValsG (ctxH C0 H3) bufJ b.size jN jE cap pC.toNat 0 (fbW.length + 0) tys[I].ctors.length cb obC T
        tys[I].numParams) rfl (hD ilZ (by decide)) hcL ?_
      (ctorLG_none (ctxH C0 H3) bufJ b.size jN jE cap pC.toNat 0 (fbW.length + 0) tys[I].ctors.length cb obC T
        tys[I].numParams)
      (CtorPostG (ctxH C0 H3) s st tys[I] cts T obC X fbW.length 0)
      (fun _ _ _ _ _ ⟨h0, H'', h1, h2⟩ => ⟨h0, H'', sr_of_eq h1 rfl rfl rfl rfl, h2⟩)
      (ctorCoreG_spec C0 hok cc hcL s st jN jE cap bufJ b hreln hrele hcap hcapN hbuf tys[I] cts T pC eC hpC hnC
        (by rw [hnp]; exact hnP) fbW.length hfit cb obC X (by omega) hXH (by omega) tys[I].ctors.length 0 H3
        (by omega) (Nat.zero_le _) hp03 hblkC (by omega))
      (fun _ _ s'' H'' => s'' = s ∧ CtorFactsG (ctxH C0 H3) s st tys[I] cts T obC X fbW.length 0 H'')
      (fun a w s'' u ⟨h0, H'', h1, h2⟩ => ⟨H'', ⟨h0, h2⟩, by rw [h0]; exact h1⟩) ?_
    · simp only [EvAll, ctorArgsG, ctorValsG, sev, vv]
      refine ⟨(k16 _ (by decide)).trans gBA, (k16 _ (by decide)).trans gBN, (k16 _ (by decide)).trans gTN,
        (k16 _ (by decide)).trans gTE, (k16 _ (by decide)).trans gC, (k16 _ (by decide)).trans gCp, rfl,
        by envg; rfl, by envg, by envg; rfl, (k16 _ (by decide)).trans gOB,
        by envg; rw [hkeep3 _ (by decide)]; envg, ?_, trivial⟩
      rw [hnp]; exact (k16 _ (by decide)).trans gP
    intro a w s'' H4 ⟨h0, hl4, hpres4, hall4⟩
    subst s''
    have hl4' : H3.length ≤ H4.length := hl4
    have hpres4' : ∀ c v, H3[c]? = some v → (c < obC + 2 + fbW.length + 0 ∨ obC + 2 + cts.length ≤ c) →
        H4[c]? = some v := hpres4
    have hp04 : C0.H <+: H4 := prefix_of_agree (by have := hp03.length_le; omega) (fun c hc => by
      obtain ⟨v, hv⟩ : ∃ v, C0.H[c]? = some v := ⟨C0.H[c], List.getElem?_eq_getElem hc⟩
      rw [hv, hpres4' c v (getElem?_prefix hp03 hv) (by omega)])
    let Γ4 : Env := (ilZ, w) :: (ilY, BitVec.ofNat 64 (fbW.length + tys[I].ctors.length)) ::
      (ilG, BitVec.ofNat 64 fbW.length) :: (ilNL, BitVec.ofNat 64 tys[I].ctors.length) :: (ilCB, cellA C0 cb) :: Γ3
    have k17 : ∀ y, y ∉ tyLG → Γ4.get y = base.get y := keepL_cons k16 ilZ w (by decide)
    -- the names appended
    have hcbB4 : BlkAt H4 cb (tWords st.names tys[I].ctors) := ⟨hpres4' _ _ hblkC.1 (Or.inr (by omega)),
      fun i hi => hpres4' _ _ (hblkC.2 i hi) (Or.inr (by omega))⟩
    have hfbB4 : BlkAt H4 ofb fbW := ⟨hpres4' _ _ hfb3 (Or.inr (by omega)), fun i hi => by
      have h0 := hfb.2 i hi
      refine hpres4' _ _ (getElem?_prefix hp3' ?_) (Or.inr (by omega))
      simp only [H2s]; rw [List.getElem?_set, ite_eq_right (by omega)]; exact getElem?_prefix (hp1'.trans hp2') h0⟩
    have hok4 := ctxOK_H hok H4
    refine ConPanqueque.T.WC.specR_callPure (C := ctxH C0 H4) ilF2 ConPanqueque.T.Ind.fCat ConPanqueque.T.Ind.catParams [vv ilFB, vv ilCB, .const 0]
      ConPanqueque.T.Ind.catBody [cellA C0 ofb, cellA C0 cb, BitVec.ofNat 64 0] (fbW ++ (tWords st.names tys[I].ctors).drop 0)
      (by decide) rfl (by decide) hcat.self
      ⟨by simp only [sev, vv]; rw [k17 _ (by decide)]; exact gFB, by simp only [sev, vv, Γ4]; envg, rfl, trivial⟩
      (fun r w s' st => ∃ H' o, H4 <+: H' ∧ s' = s ∧ w = cellA C0 o ∧ BlkAt H' o r ∧ (o = ofb ∨ H4.length ≤ o) ∧
        SR (ctxH C0 H') s' st)
      (fun r w s' H' => ∃ o, w = cellA C0 o ∧ BlkAt H' o r ∧ (o = ofb ∨ H4.length ≤ o))
      (fun r w s' st ⟨H', o, hp', hs', hw, hb', ho, hsr⟩ => ⟨H', hp', ⟨o, hw, hb', ho⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ConPanqueque.T.Ind.catParams _ rfl hlk)
        (catF_spec C0 hok hcat (tWords st.names tys[I].ctors) cb (by rw [hlenW]; unfold B55 at hnC; omega) _ 0 fbW
          ofb H4 s rfl (Nat.zero_le _) hfbB4 hcbB4))
      (fun w5 H5 hp5 ⟨ofb2, hw5, hb5, hof⟩ => ?_)
    subst hw5
    have hp5' : H4 <+: H5 := hp5
    simp only [List.drop_zero] at hb5
    have hl5 := hp5'.length_le
    have hXf2 : X ≤ ofb2 := by rcases hof with h | h <;> omega
    have k18 := keepL_cons k17 ilF2 (cellA C0 ofb2) (by decide)
    have hp05 : C0.H <+: H5 := hp04.trans hp5'
    -- the type's own facts at `H4`
    have hcvT2 := hcvT
    obtain ⟨hsl4, hrc4⟩ : H4[ob + 1 + I]? = some (cellA C0 oT) ∧ RCIE X C0 H4 oT (.indInfo (cvOfD st tys[I].cv) { flags := indTypeRecFlags tys[I] }) :=
      ⟨hpres4' _ _ (getElem?_prefix hp3' hslotT) (Or.inl (by omega)),
        rcie_keep (rcie_keep hrT (keepsAbove_prefix hp3')) (fun c hc v hv => hpres4' c v hv (Or.inr (by omega)))⟩
    have htok : TyOKG st (flSome tys) nP tys[I] := ⟨hfp, hfs, hu, hnp, by simp [hT], by simp [hty],
      fun x hx => by obtain ⟨j, hj, e⟩ := List.getElem_of_mem hx; rw [← e]; exact hlpT j hj, hlplT, hallC⟩
    -- the rest of the types
    unfold tyTailG
    refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => pure ()) rfl ?_
    refine specR_protoCall (C := ctxH C0 H5) ilZ fTypeLoop tyPsG (by decide) tyLG (tyCoreG C0)
      (tyArgsG (.op .add [vv ilI, .const 1]) (vv ilF2))
      (tyValsG (ctxH C0 H5) bufJ b.size jN jE cap pT.toNat pC.toNat (I + 1) tys.length cts.length ob obC oe nP ofb2) rfl
      (hD ilZ (by decide)) hcT ?_
      (tyLG_none (ctxH C0 H5) bufJ b.size jN jE cap pT.toNat pC.toNat (I + 1) tys.length cts.length ob obC oe nP ofb2)
      (TyPostG (ctxH C0 H5) s st tys cts nP ob obC X (I + 1) (fbW ++ tWords st.names tys[I].ctors))
      (fun _ _ _ _ _ ⟨h0, H'', h1, h2, h3⟩ => ⟨h0, H'', sr_of_eq h1 rfl rfl rfl rfl, h2, h3⟩)
      (ih (I + 1) H5 (fbW ++ tWords st.names tys[I].ctors) ofb2 (by omega) (by omega) hp05 (by omega) hb5 hXf2
        (by simp [hlenW, hfl, hO]) (by omega)
        (getElem?_prefix hp5' (hpres4' _ _ (getElem?_prefix hp3' (by
          simp only [H2s]; rw [List.getElem?_set, ite_eq_right (by omega)]; exact he2)) (Or.inr (by omega)))))
      (fun _ w s'' H'' => s'' = s ∧ TyFactsG (ctxH C0 H5) s st tys cts nP ob obC X (I + 1) H'' ∧
        ∃ o, w = cellA C0 o ∧ BlkAt H'' o ((fbW ++ tWords st.names tys[I].ctors) ++ namesFrom st tys (I + 1)))
      (fun a w s'' u ⟨h0, H'', h1, h2, h3⟩ => ⟨H'', ⟨h0, h2, h3⟩, by rw [h0]; exact h1⟩) ?_
    · simp only [EvAll, tyArgsG, tyValsG, sev, vv]
      refine ⟨(k18 _ (by decide)).trans gBA, (k18 _ (by decide)).trans gBN, (k18 _ (by decide)).trans gTN,
        (k18 _ (by decide)).trans gTE, (k18 _ (by decide)).trans gC, (k18 _ (by decide)).trans gTp,
        (k18 _ (by decide)).trans gCp, ?_, (k18 _ (by decide)).trans gN, (k18 _ (by decide)).trans gNc,
        (k18 _ (by decide)).trans gOT, (k18 _ (by decide)).trans gOB, (k18 _ (by decide)).trans gE,
        (k18 _ (by decide)).trans gP, by envg; rfl, trivial⟩
      rw [(k18 _ (by decide)).trans gI]
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    intro a w s'' H6 ⟨h0, ⟨hl6, hpres6, htys6, hcts6, hfit6⟩, o6, hw6, hb6⟩
    subst s''
    have hl6' : H5.length ≤ H6.length := hl6
    have hpres6' : ∀ c v, H5[c]? = some v → (c < ob + 1 + (I + 1) ∨ ob + 1 + tys.length ≤ c) →
        (c < obC + 2 + tyOff tys (I + 1) ∨ obC + 2 + cts.length ≤ c) → H6[c]? = some v := hpres6
    have k46 : KeepsAbove X H4 H6 := fun c hc v hv => hpres6' c v (getElem?_prefix hp5' hv) (Or.inr (by omega))
      (Or.inr (by omega))
    refine specR_returnI (vv ilZ) w (by simp [sev, vv, ConPanqueque.T.Env.get_cons]) (fun u hu => ?_)
    refine ⟨rfl, H6, sr_of_eq hu.sr rfl rfl rfl rfl, ⟨by show H.length ≤ H6.length; omega, fun c v hc h1 h2 => ?_,
      fun i hi hi' => ?_, fun i hi hi' j hj hg => ?_, hfit6⟩, o6, hw6, ?_⟩
    · -- the frame
      have hcI : c ≠ ob + 1 + I := by omega
      have v2 : H2s[c]? = some v := by
        simp only [H2s]; rw [List.getElem?_set, ite_eq_right (by omega)]
        exact getElem?_prefix (hp1'.trans hp2') hc
      exact hpres6' c v (getElem?_prefix hp5' (hpres4' c v (getElem?_prefix hp3' v2) (by omega))) (by omega)
        (by rw [hO]; omega)
    · by_cases e : i = I
      · subst e
        exact ⟨oT, by omega, hpres6' _ _ (getElem?_prefix hp5' hsl4) (Or.inl (by omega)) (Or.inl (by omega)),
          rcie_keep hrc4 k46, htok⟩
      · exact htys6 i (by omega) hi'
    · by_cases e : i = I
      · subst e
        have hg' : fbW.length + j < cts.length := by rw [hfl]; exact hg
        obtain ⟨o, hXo, hsl, hrc, hok'⟩ := hall4 j (Nat.zero_le _) hj hg'
        have e2 : fbW.length + j = tyOff tys i + j := by rw [hfl]
        simp only [e2] at hsl hrc hok'
        rw [hTn]
        refine ⟨o, hXo, hpres6' _ _ (getElem?_prefix hp5' hsl) (Or.inr (by omega)) (Or.inl (by rw [hO]; omega)),
          rcie_keep hrc k46, hok'⟩
      · exact hcts6 i (by omega) hi' j hj hg
    · rw [namesFrom_cons st tys I hIn, ← List.append_assoc]; exact hb6

end ConPanqueque.Front
