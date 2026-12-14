import ConPanqueque.T.Core.EnvSnb
import ConPanqueque.T.Ex.AppendFn
import ConPanqueque.T.Ex.InstListGo
import ConPanqueque.T.Ex.Abstract1
import ConPanqueque.T.Ex.Inst1Fast
import ConPanqueque.T.InstLP
import ConPanqueque.T.Intern
import ConPanqueque.T.Big.ReduceNat
import ConPanqueque.T.Ex.InstSpine
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# `inferEnvA`: inference under an environment

The twin (`Arena/Core.lean`, con-panqueque `DESIGN-ENVSUBST.md`) infers the type of `t` with its loose bound
variables standing for `vs`, walking `let`, `λ` and application nodes instead of substituting first. The
walk's state `IEnvCall` is three words here: the result cache, a persistent trie (`PTrie.lean`) keyed
`(handle, environment id)`; the depth memo (`EnvOd.lean`); and the next environment id. `vs` is a block
(`BlkAt`), extended by copying (`appendWord`). The answer comes back as a fresh block
`[type, cache, depth memo, next]`.

`defeqArg` lives above this file; its code and spec come in as hypotheses (`daPs`, `daB`, `hDa`).
-/

namespace ConPanqueque.T.WC

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big
open ConPanqueque.V.Enc

def fIE := ofString "inferEnvA"
def fDaE := ofString "defeqArg"
def ieaF := ofString "iea_f"
def ieT := ofString "iea_t"
def ieV := ofString "iea_v"
def ieE := ofString "iea_e"
def ieaC := ofString "iea_c"
def ieM := ofString "iea_m"
def ieN := ofString "iea_n"
def ieB := ofString "iea_b"
def ieL := ofString "iea_l"
def ieO := ofString "iea_o"
def ieK := ofString "iea_k"
def ieM1 := ofString "iea_m1"
def ieQ := ofString "iea_q"
def ieR := ofString "iea_r"
def ieX := ofString "iea_x"
def ieC1 := ofString "iea_c1"
def ieC2 := ofString "iea_c2"
def ieM2 := ofString "iea_m2"
def ieN1 := ofString "iea_n1"
def ieN2 := ofString "iea_n2"
def ieW := ofString "iea_w"
def ieA1 := ofString "iea_a1"
def ieA2 := ofString "iea_a2"
def ieA3 := ofString "iea_a3"
def ieT2 := ofString "iea_t2"
def ieTT := ofString "iea_tt"
def ieWh := ofString "iea_wh"
def ieQd := ofString "iea_qd"
def ieV2 := ofString "iea_v2"
def ieVs := ofString "iea_vs"
def ieD1 := ofString "iea_d1"
def ieFv := ofString "iea_fv"
def ieAb := ofString "iea_ab"
def ieDom := ofString "iea_dom"
def ieBd := ofString "iea_bd"
def ieAc := ofString "iea_ac"
def ieAk := ofString "iea_ak"
def ieSb := ofString "iea_sb"
def ieCt := ofString "iea_ct"

def ieaParams : List MlS := [ieaF, kFu, kD, ieT, ieV, ieE, ieaC, ieM, ieN]
def ieaLocals : List MlS := [lFl, lDh, lDt, lDg, lDi, lDo1, lDo2, lRp, lRn, ieB, ieL, ieO, ieK, ieM1, ieQ, ieR, ieX,
  ieC1, ieC2, ieM2, ieN1, ieN2, ieW, ieA1, ieA2, ieA3, ieT2, ieTT, ieWh, ieQd, ieV2, ieVs, ieD1, ieFv, ieAb, ieDom,
  ieBd, ieAc, ieAk, ieSb, ieCt]

/-- `e + 8 k`. -/
def offE (e : ExpHOL 64) (k : Nat) : ExpHOL 64 := .op .add [e, .const (BitVec.ofNat 64 (8 * k))]

/-- The answer block `[x, cache, depth memo, next]`. -/
def ieRet (C : Ctx) (ex ec em en : ExpHOL 64) : ProgHOL 64 :=
  allocP C ieW (.const 32) (.seq (.store (vv ieW) ex) (.seq (.store (offE (vv ieW) 1) ec)
    (.seq (.store (offE (vv ieW) 2) em) (.seq (.store (offE (vv ieW) 3) en) (.return (vv ieW))))))

/-- `x := vs[..] substituted into e`. -/
def irrC (x : MlS) (eT : ExpHOL 64) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.call (some (some (.local, x), none)) ExQ.fIrr
    [vv ieV, .const 0, vv ieL, .const (BitVec.ofNat 64 coreWalkFuel), eT, .const 0]) rest

/-- The recursive call, its answer block read into `ieX ieC2 ieM2 ieN2`. -/
def ieCall (eD eT eV eE eC eM eN : ExpHOL 64) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.call (some (some (.local, ieR), none)) fIE [.op .sub [vv ieaF, .const 1], vv kFu, eD, eT, eV, eE, eC, eM, eN])
  (.seq (.assign .local ieX (.load .one (vv ieR))) (.seq (.assign .local ieC2 (.load .one (offE (vv ieR) 1)))
  (.seq (.assign .local ieM2 (.load .one (offE (vv ieR) 2))) (.seq (.assign .local ieN2 (.load .one (offE (vv ieR) 3)))
    rest))))

/-- The cache insert of the step's answer `ieX ieC2 ieM2 ieN2`. -/
def ieIns (C : Ctx) : ProgHOL 64 :=
  .seq (.call (some (some (.local, ieC1), none)) fPti
    [vv ieC2, vv ieT, vv ieE, vv ieX, hashE (vv ieT) (vv ieE), .const (BitVec.ofNat 64 ptDepth)])
  (ieRet C (vv ieX) (vv ieC1) (vv ieM2) (vv ieN2))

def cutoffE : ExpHOL 64 := .op .and [.cmp .lower (vv ieB) (.const 32767), .cmp .notLower (.const 0) (vv ieB)]

/-- Is `h`'s open part empty? (`instListCutoff h 0`.) -/
def closedP (h : MlS) (c1 c2 : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv h)) (.seq (storeDerived 9 10)
  (.seq (.assign .local ieB (ExI.bvarFieldE (vv lDo1))) (.ite cutoffE c1 c2))))

def ieOther (C : Ctx) : ProgHOL 64 :=
  irrC ieCt (vv ieT) (.seq (.call (some (some (.local, ieX), none)) fI [vv kFu, vv kD, vv ieCt])
  (.seq (.assign .local ieC2 (vv ieaC)) (.seq (.assign .local ieM2 (vv ieM1)) (.seq (.assign .local ieN2 (vv ieN))
    (ieIns C)))))

/-- The type `ieT2` (a domain, opened) is a type: `ieTT := infer ieT2; ieWh := whnf ieTT`, a sort. -/
def ieDomOk (yes : ProgHOL 64) : ProgHOL 64 :=
  .seq (.call (some (some (.local, ieTT), none)) fI [vv kFu, vv kD, vv ieT2])
  (.seq (.call (some (some (.local, ieWh), none)) fW [vv kFu, vv kD, vv ieTT])
  (.ite (tagIsE ieWh 2) yes hang))

def ieLet (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local ieA1 (.load .one (vv lRp))) (.seq (.assign .local ieA2 (.load .one (offE (vv lRp) 1)))
  (.seq (.assign .local ieA3 (.load .one (offE (vv lRp) 2)))
  (irrC ieT2 (vv ieA1) (ieDomOk
  (ieCall (vv kD) (vv ieA2) (vv ieV) (vv ieE) (vv ieaC) (vv ieM1) (vv ieN)
  (.seq (.call (some (some (.local, ieQd), none)) fD [vv kFu, vv kD, vv ieX, vv ieT2])
  (.ite (.cmp .equal (vv ieQd) (.const 0)) hang
  (irrC ieV2 (vv ieA2)
  (.ite (.cmp .lower (vv ieL) (.const (BitVec.ofNat 64 (2 ^ 57))))
  (.ite (.cmp .lower (vv ieN2) (.const (BitVec.ofNat 64 (2 ^ 62))))
    (.seq (.call (some (some (.local, ieVs), none)) ExPre.fAppend [vv ieV, vv ieV2])
    (.seq (.assign .local ieN1 (.op .add [vv ieN2, .const 1]))
    (ieCall (vv kD) (vv ieA3) (vv ieVs) (vv ieN2) (vv ieC2) (vv ieM2) (vv ieN1) (ieIns C))))
    hang) hang)))))))))

def ieLam (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local ieA1 (.load .one (vv lRp))) (.seq (.assign .local ieA2 (.load .one (offE (vv lRp) 1)))
  (irrC ieT2 (vv ieA1) (ieDomOk
  (.ite (.cmp .lower (vv kD) (.const (BitVec.ofNat 64 (2 ^ 62))))
  (.ite (.cmp .lower (vv ieL) (.const (BitVec.ofNat 64 (2 ^ 57))))
  (.ite (.cmp .lower (vv ieN) (.const (BitVec.ofNat 64 (2 ^ 62))))
    (.seq (.call (some (some (.local, ieFv), none)) fInternFVar [vv ieT2, vv kD])
    (.seq (.call (some (some (.local, ieVs), none)) ExPre.fAppend [vv ieV, vv ieFv])
    (.seq (.assign .local ieD1 (.op .add [vv kD, .const 1]))
    (.seq (.assign .local ieN1 (.op .add [vv ieN, .const 1]))
    (ieCall (vv ieD1) (vv ieA2) (vv ieVs) (vv ieN) (vv ieaC) (vv ieM1) (vv ieN1)
    (.seq (.call (some (some (.local, ieAb), none)) ExA.fAbs1F
        [.const (BitVec.ofNat 64 coreWalkFuel), vv kD, .const 0, vv ieX])
    (.seq (.call (some (some (.local, ieX), none)) fInternForallE [vv ieT2, vv ieAb])
      (ieIns C))))))))
    hang) hang) hang))))

/-- After the argument check `ieAk`: `defeqArg`, then the codomain. -/
def ieAppK (C : Ctx) : ProgHOL 64 :=
  .seq (.call (some (some (.local, ieQd), none)) fDaE [vv kFu, vv kD, vv ieAk, vv ieX, vv ieDom])
  (.ite (.cmp .equal (vv ieQd) (.const 0)) hang
  (closedP ieBd (.seq (.assign .local ieX (vv ieBd)) (ieIns C))
    (irrC ieAc (vv ieA2) (.seq (.call (some (some (.local, ieX), none)) ExI.fInst1F
        [.const (BitVec.ofNat 64 coreWalkFuel), vv ieBd, vv ieAc, .const 0]) (ieIns C)))))

def ieApp (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local ieA1 (.load .one (vv lRp))) (.seq (.assign .local ieA2 (.load .one (offE (vv lRp) 1)))
  (ieCall (vv kD) (vv ieA1) (vv ieV) (vv ieE) (vv ieaC) (vv ieM1) (vv ieN)
  (.seq (.call (some (some (.local, ieWh), none)) fW [vv kFu, vv kD, vv ieX])
  (.ite (tagIsE ieWh 6)
    (.seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv ieWh)) (.seq eViewP
    (.seq (.assign .local ieDom (.load .one (vv lRp))) (.seq (.assign .local ieBd (.load .one (offE (vv lRp) 1)))
    (ieCall (vv kD) (vv ieA2) (vv ieV) (vv ieE) (vv ieC2) (vv ieM2) (vv ieN2)
    (.seq (.call (some (some (.local, ieSb), none)) fSnb [.const (BitVec.ofNat 64 coreWalkFuel), vv ieA2])
    (.ite (.cmp .notEqual (vv ieSb) (.const 0))
      (.seq (.assign .local ieAk (vv ieA2)) (ieAppK C))
      (irrC ieAk (vv ieA2) (ieAppK C))))))))))
    hang))))

def ieStep (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv ieT)) (.seq eViewP
  (.ite (.cmp .equal (vv lDg) (.const 7)) (ieLet C)
  (.ite (.cmp .equal (vv lDg) (.const 5)) (ieLam C)
  (.ite (.cmp .equal (vv lDg) (.const 4)) (ieApp C) (ieOther C))))))

def ieaCore (C : Ctx) : ProgHOL 64 :=
  .ite (.cmp .equal (vv ieaF) (.const 0)) hang
  (.seq (.assign .local ieL (.load .one (vv ieV)))
  (.ite (.cmp .equal (vv ieL) (.const 0))
    (.seq (.call (some (some (.local, ieX), none)) fI [vv kFu, vv kD, vv ieT])
      (ieRet C (vv ieX) (vv ieaC) (vv ieM) (vv ieN)))
  (closedP ieT
    (.seq (.call (some (some (.local, ieX), none)) fI [vv kFu, vv kD, vv ieT])
      (ieRet C (vv ieX) (vv ieaC) (vv ieM) (vv ieN)))
  (.seq (.call (some (some (.local, ieO), none)) fOd [.const (BitVec.ofNat 64 coreWalkFuel), vv ieT, vv ieM])
  (.seq (.assign .local ieK (.load .one (vv ieO))) (.seq (.assign .local ieM1 (.load .one (offE (vv ieO) 1)))
  (.ite (.cmp .lower (vv ieK) (.const 129))
    (irrC ieCt (vv ieT) (.seq (.call (some (some (.local, ieX), none)) fI [vv kFu, vv kD, vv ieCt])
      (ieRet C (vv ieX) (vv ieaC) (vv ieM1) (vv ieN))))
  (.seq (.call (some (some (.local, ieQ), none)) fPtl
      [vv ieaC, vv ieT, vv ieE, hashE (vv ieT) (vv ieE), .const (BitVec.ofNat 64 ptDepth)])
  (.ite (.cmp .notEqual (vv ieQ) (.const 0)) (ieRet C (.op .sub [vv ieQ, .const 1]) (vv ieaC) (vv ieM1) (vv ieN))
    (ieStep C))))))))))

def ieaBody (C : Ctx) : ProgHOL 64 := prologue ieaLocals (ieaCore C)


section
variable {σ : Type}

/-- The walk's state `c` as three words: cache trie `cp`, depth memo `mp`, and `c.next` (checked by the caller). -/
def IeRep (C : Ctx) (H : List (BitVec 64)) (cp mp : BitVec 64) (c : IEnvCall) : Prop :=
  (∃ f, PTW C H 0 ptDepth cp f ∧ ∀ (t : EIdx) (e : Nat), e < 2 ^ 62 →
     f (Enc.idxW t, BitVec.ofNat 64 e) = (c.cache[(t, e)]?).map Enc.idxW) ∧
  OdRep C H mp c.depth ∧ c.next ≤ 2 ^ 62

theorem ieRep_mono {C : Ctx} {H H' : List (BitVec 64)} (hp : H <+: H') {cp mp : BitVec 64} {c : IEnvCall}
    (h : IeRep C H cp mp c) : IeRep C H' cp mp c :=
  let ⟨⟨f, h1, h2⟩, h3, h4⟩ := h; ⟨⟨f, ptw_mono hp h1, h2⟩, odRep_mono hp h3, h4⟩

theorem ieRep_empty (C : Ctx) (H : List (BitVec 64)) : IeRep C H 0 0 ({} : IEnvCall) :=
  ⟨⟨fun _ => none, ptw_zero C H 0 ptDepth, fun _ _ _ => by simp⟩, odRep_empty C H, by decide⟩

theorem ieRep_depth {C : Ctx} {H : List (BitVec 64)} {cp mp mp' : BitVec 64} {c : IEnvCall}
    {dm : Std.HashMap EIdx Nat} (h : IeRep C H cp mp c) (hd : OdRep C H mp' dm) :
    IeRep C H cp mp' { c with depth := dm } :=
  ⟨h.1, hd, h.2.2⟩

theorem ofNat_inj62 {a b : Nat} (ha : a < 2 ^ 62) (hb : b < 2 ^ 62) (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) :
    a = b := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

theorem ieRep_insert {C : Ctx} {H : List (BitVec 64)} {cp' mp : BitVec 64} {c : IEnvCall}
    {f : BitVec 64 × BitVec 64 → Option (BitVec 64)}
    (he : ∀ (t : EIdx) (e : Nat), e < 2 ^ 62 → f (Enc.idxW t, BitVec.ofNat 64 e) = (c.cache[(t, e)]?).map Enc.idxW)
    (hd : OdRep C H mp c.depth) (hn : c.next ≤ 2 ^ 62)
    (t : EIdx) (eid : Nat) (heid : eid < 2 ^ 62) (x : EIdx)
    (hm : PTW C H 0 ptDepth cp' (hmUpdW f (Enc.idxW t, BitVec.ofNat 64 eid) (Enc.idxW x))) :
    IeRep C H cp' mp { c with cache := c.cache.insert (t, eid) x } := by
  refine ⟨⟨_, hm, fun t' e' he' => ?_⟩, hd, hn⟩
  dsimp only
  rw [Std.HashMap.getElem?_insert]
  unfold hmUpdW
  by_cases e : (t, eid) = (t', e')
  · cases e; simp
  · have : ¬ ((Enc.idxW t', BitVec.ofNat 64 e') = (Enc.idxW t, BitVec.ofNat 64 eid)) := by
      simp only [Prod.mk.injEq]
      intro ⟨e1, e2⟩
      exact e (by rw [idxW_inj e1, ofNat_inj62 he' heid e2])
    rw [ite_eq_right this]
    have h1 : ((t, eid) == (t', e')) = false := by simpa using e
    rw [h1]
    exact he t' e' he'

/-- The answer `(x, c)` in a fresh block. -/
def PostIE (C : Ctx) (H0 : List (BitVec 64)) (r : EIdx × IEnvCall) (w : BitVec 64) (s' : AState) (st : PState σ) :
    Prop :=
  ∃ H' o cp mp, H0 <+: H' ∧ w = cellA C o ∧ H'[o]? = some (Enc.idxW r.1) ∧ H'[o + 1]? = some cp ∧
    H'[o + 2]? = some mp ∧ H'[o + 3]? = some (BitVec.ofNat 64 r.2.next) ∧ IeRep C H' cp mp r.2 ∧
    SR (ctxH C H') s' st

theorem postIE_locals (C : Ctx) (H0 : List (BitVec 64)) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostIE C H0 a w s' st → PostIE C H0 a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', o, cp, mp, h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
    ⟨H', o, cp, mp, h1, h2, h3, h4, h5, h6, h7, sr_of_eq h8 rfl rfl rfl rfl⟩

theorem iea_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ ieaLocals → (ctxEnv C ++ ieaParams.zip vals).get x = none :=
  Knot.params_none C ieaLocals ieaParams vals (by decide) (by decide)

theorem sev_offE {Γ : Env} {e : ExpHOL 64} (C : Ctx) (o k : Nat) (h : sev Γ e = some (cellA C o)) :
    sev Γ (offE e k) = some (cellA C (o + k)) := by
  simp [offE, sev, h]; exact cellA_add_ofNat C o k

theorem specR_ieRetI {C : Ctx} (hok : CtxOK C) {H : List (BitVec 64)} {s : AState} {Γ : Env} {M : Mem}
    {D : List MlS} (H0 : List (BitVec 64)) (ex ec em en : ExpHOL 64) (x : EIdx) (c : IEnvCall) (cp mp : BitVec 64)
    (hD : ieW ∈ D) (hex : ∀ w, sev ((ieW, w) :: Γ) ex = some (Enc.idxW x)) (hec : ∀ w, sev ((ieW, w) :: Γ) ec = some cp)
    (hem : ∀ w, sev ((ieW, w) :: Γ) em = some mp)
    (hen : ∀ w, sev ((ieW, w) :: Γ) en = some (BitVec.ofNat 64 c.next))
    (hrep : IeRep C H cp mp c) (h0 : H0 <+: H) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) (ieRet C ex ec em en) s (pure (x, c)) (PostIE C H0) := by
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
  have hlay := hok.heapLay
  refine specR_allocI (C := ctxH C H) ieW (.const 32) 4 (by omega) hD (fun _ => rfl) (fun H1 ws hp1 hws hroom => ?_)
  have hp1' : H <+: H1 := hp1
  have hL := hp1'.length_le
  have hW : ∀ (Γ' : Env), Γ'.get ieW = some (cellA C H1.length) → ∀ k, sev Γ' (offE (vv ieW) k) = some (cellA C (H1.length + k)) :=
    fun Γ' g k => sev_offE C _ k (by simp [sev, g])
  change SpecR (Inv (ctxH C (H1 ++ ws)) s ((ieW, cellA C H1.length) :: Γ) _ _) _ _ _ _
  refine specR_heapStoreI (ctxOK_H hok _) (vv ieW) ex H1.length (by show _ < (H1 ++ ws).length; simp; omega)
    (Enc.idxW x) (by simp <;> rfl) (hex _) ?_
  refine specR_heapStoreI (ctxOK_H hok _) (offE (vv ieW) 1) ec (H1.length + 1)
    (by show _ < ((H1 ++ ws).set _ _).length; simp; omega) cp (hW _ (by simp [Env.get]) 1) (hec _) ?_
  refine specR_heapStoreI (ctxOK_H hok _) (offE (vv ieW) 2) em (H1.length + 2)
    (by show _ < (((H1 ++ ws).set _ _).set _ _).length; simp; omega) mp (hW _ (by simp [Env.get]) 2) (hem _) ?_
  refine specR_heapStoreI (ctxOK_H hok _) (offE (vv ieW) 3) en (H1.length + 3)
    (by show _ < ((((H1 ++ ws).set _ _).set _ _).set _ _).length; simp; omega) _ (hW _ (by simp [Env.get]) 3) (hen _) ?_
  have g0 : (((((H1 ++ ws).set H1.length (Enc.idxW x)).set (H1.length + 1) cp).set (H1.length + 2) mp).set (H1.length + 3) (BitVec.ofNat 64 c.next))[H1.length]? = some (Enc.idxW x) := by simp [List.getElem?_set, hws]
  have g1 : (((((H1 ++ ws).set H1.length (Enc.idxW x)).set (H1.length + 1) cp).set (H1.length + 2) mp).set (H1.length + 3) (BitVec.ofNat 64 c.next))[H1.length + 1]? = some cp := by simp [List.getElem?_set, hws]
  have g2 : (((((H1 ++ ws).set H1.length (Enc.idxW x)).set (H1.length + 1) cp).set (H1.length + 2) mp).set (H1.length + 3) (BitVec.ofNat 64 c.next))[H1.length + 2]? = some mp := by simp [List.getElem?_set, hws]
  have g3 : (((((H1 ++ ws).set H1.length (Enc.idxW x)).set (H1.length + 1) cp).set (H1.length + 2) mp).set (H1.length + 3) (BitVec.ofNat 64 c.next))[H1.length + 3]? = some (BitVec.ofNat 64 c.next) := by simp [List.getElem?_set, hws]
  have hpre : H <+: (((((H1 ++ ws).set H1.length (Enc.idxW x)).set (H1.length + 1) cp).set (H1.length + 2) mp).set (H1.length + 3) (BitVec.ofNat 64 c.next)) :=
    prefix_set_ge (prefix_set_ge (prefix_set_ge (prefix_set_ge (hp1'.trans (List.prefix_append _ _)) _
      (by omega) _) _ (by omega) _) _ (by omega) _) _ (by omega) _
  exact specR_returnI _ (cellA C H1.length) (by simp +decide [Env.get] <;> rfl)
    (fun t ht => ⟨_, H1.length, cp, mp, h0.trans hpre, rfl, g0, g1, g2, g3, ieRep_mono hpre hrep,
      sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end


structure IeCodes (C : Ctx) : Prop where
  self : C.code.lookup fIE = some (ieaParams.map (fun p => (p, ShapeHOL.one)), ieaBody C, .one)
  i : C.code.lookup fI = some (pmap kParams, inferE C fIB, .one)
  w : C.code.lookup fW = some (pmap kParams, whnfE C fWB, .one)
  d : C.code.lookup fD = some (pmap dParams, dE C, .one)
  irr : C.code.lookup ExQ.fIrr = some (ExQ.irrParams.map (fun p => (p, ShapeHOL.one)), ExQ.irrBody C, .one)
  q : ExQ.CodesQ C
  fv : C.code.lookup fInternFVar = some ([(lEty, .one), (lIw, .one)], fvarBody, .one)
  A : C.code.lookup ExA.fAbs1F = some ([pFu, ExA.pAd, ExI.pD, pH].map (fun p => (p, ShapeHOL.one)),
    ExA.fastBodyA C, .one)
  A' : ExA.CodesA C (ExA.bodyA C)
  I : C.code.lookup ExI.fInst1F = some ([pFu, pH, ExI.pV, ExI.pD].map (fun p => (p, ShapeHOL.one)),
    ExI.fastBody C, .one)
  I' : ExI.Codes C (ExI.body C)
  od : OdCodes C
  snb : C.code.lookup fSnb = some (snbParams.map (fun p => (p, ShapeHOL.one)), snbBody, .one)
  app : C.code.lookup ExPre.fAppend = some (ExPre.appParams.map (fun p => (p, ShapeHOL.one)), ExPre.appBody C, .one)

section
variable {σ : Type}

/-- The walk's spec at walk fuel `n` (knot fuel `kn`), for every argument. -/
def IeRec (mode : ConLeche.CheckMode) (kn : Nat) (C : Ctx) (n : Nat) : Prop :=
  ∀ (d : Nat) (t : EIdx) (vs : Array EIdx) (eid : Nat) (c : IEnvCall) (H : List (BitVec 64)) (s : AState)
    (ov : Nat) (cp mp : BitVec 64),
    C.H <+: H → BlkAt H ov (vs.toList.map Enc.idxW) → vs.size < 2 ^ 58 → eid < 2 ^ 62 → d < 2 ^ 63 →
    IeRep C H cp mp c →
    SpecR (σ := σ) (Pre (ctxH C H) s (ieaParams.zip [BitVec.ofNat 64 n, BitVec.ofNat 64 kn, BitVec.ofNat 64 d,
      Enc.idxW t, cellA C ov, BitVec.ofNat 64 eid, cp, mp, BitVec.ofNat 64 c.next])) (ieaBody C) s
      (inferEnvA (knot mode C kn) n d t vs eid c) (PostIE C H)

theorem specR_ieCallI {α : Type} {C : Ctx} (hc : IeCodes C) {mode : ConLeche.CheckMode} {kn n : Nat}
    (ih : IeRec (σ := σ) mode kn C n)
    {H : List (BitVec 64)} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {k : EIdx × IEnvCall → AM α} {R : α → BitVec 64 → AState → PState σ → Prop}
    (eD eT eV eE eC eM eN : ExpHOL 64) (d : Nat) (t : EIdx) (vs : Array EIdx) (eid : Nat) (c : IEnvCall)
    (ov : Nat) (cp mp : BitVec 64)
    (hD : ieR ∈ D ∧ ieX ∈ D ∧ ieC2 ∈ D ∧ ieM2 ∈ D ∧ ieN2 ∈ D) (hp : C.H <+: H)
    (hb : BlkAt H ov (vs.toList.map Enc.idxW)) (hsz : vs.size < 2 ^ 58) (heid : eid < 2 ^ 62) (hd : d < 2 ^ 63)
    (hrep : IeRep C H cp mp c)
    (hF : Γ.get ieaF = some (BitVec.ofNat 64 (n + 1))) (hK : Γ.get kFu = some (BitVec.ofNat 64 kn))
    (heD : sev Γ eD = some (BitVec.ofNat 64 d)) (heT : sev Γ eT = some (Enc.idxW t))
    (heV : sev Γ eV = some (cellA C ov)) (heE : sev Γ eE = some (BitVec.ofNat 64 eid))
    (heC : sev Γ eC = some cp) (heM : sev Γ eM = some mp) (heN : sev Γ eN = some (BitVec.ofNat 64 c.next))
    (hk : ∀ (r : EIdx × IEnvCall) s' H' cp' mp' w, H <+: H' → IeRep C H' cp' mp' r.2 →
      SpecR (Inv (ctxH C H') s' ((ieN2, BitVec.ofNat 64 r.2.next) :: (ieM2, mp') :: (ieC2, cp') ::
        (ieX, Enc.idxW r.1) :: (ieR, w) :: Γ) [] D) rest s' (k r) R) :
    SpecR (Inv (ctxH C H) s Γ M D) (ieCall eD eT eV eE eC eM eN rest) s
      (inferEnvA (knot mode C kn) n d t vs eid c >>= k) R := by
  obtain ⟨dR, dX, dC2, dM2, dN2⟩ := hD
  unfold ieCall
  refine specR_callNIA (C := ctxH C H) ieR fIE ieaParams [.op .sub [vv ieaF, .const 1], vv kFu, eD, eT, eV, eE, eC, eM, eN]
    (ieaBody C) [BitVec.ofNat 64 n, BitVec.ofNat 64 kn, BitVec.ofNat 64 d, Enc.idxW t, cellA C ov,
      BitVec.ofNat 64 eid, cp, mp, BitVec.ofNat 64 c.next] (by decide) rfl dR hc.self
    ⟨by simp [sev, hF]; exact Ex.ofNat_succ_sub_one _, by simp [sev, hK], heD, heT, heV, heE, heC, heM, heN, trivial⟩
    (PostIE C H)
    (fun r w s' H' => H <+: H' ∧ ∃ o cp' mp', w = cellA C o ∧ H'[o]? = some (Enc.idxW r.1) ∧
      H'[o + 1]? = some cp' ∧ H'[o + 2]? = some mp' ∧ H'[o + 3]? = some (BitVec.ofNat 64 r.2.next) ∧
      IeRep C H' cp' mp' r.2)
    (fun r w s' st ⟨H', o, cp', mp', hp', hw, h0, h1, h2, h3, hrep', hsr⟩ =>
      ⟨H', ⟨hp', o, cp', mp', hw, h0, h1, h2, h3, hrep'⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ieaParams _ rfl hlk)
      (ih d t vs eid c H s ov cp mp hp hb hsz heid hd hrep))
    (fun r w s' H' ⟨hp', o, cp', mp', hw, h0, h1, h2, h3, hrep'⟩ => ?_)
  subst hw
  have hR : ∀ (Γ' : Env), Γ'.get ieR = some (cellA C o) → ∀ j, sev Γ' (offE (vv ieR) j) = some (cellA C (o + j)) :=
    fun Γ' g j => sev_offE C _ j (by simp [sev, g])
  refine UD.specR_heapLoadI' (C := ctxH C H') ieX (vv ieR) o _ h0 dX (by simp [Env.get]; rfl) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H') ieC2 _ (o + 1) _ h1 dC2 (hR _ (by simp +decide [Env.get]) 1) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H') ieM2 _ (o + 2) _ h2 dM2 (hR _ (by simp +decide [Env.get]) 2) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H') ieN2 _ (o + 3) _ h3 dN2 (hR _ (by simp +decide [Env.get]) 3) ?_
  exact hk r s' H' cp' mp' (cellA C o) hp' hrep'

theorem specR_ieInsI {C : Ctx} (hok : CtxOK C) (hc : IeCodes C) {H : List (BitVec 64)} {s : AState} {Γ : Env}
    {M : Mem} {D : List MlS} (H0 : List (BitVec 64)) (t : EIdx) (eid : Nat) (heid : eid < 2 ^ 62) (x : EIdx) (c : IEnvCall)
    (cp mp : BitVec 64) (hD : ieC1 ∈ D ∧ ieW ∈ D)
    (hT : Γ.get ieT = some (Enc.idxW t)) (hE : Γ.get ieE = some (BitVec.ofNat 64 eid))
    (hX : Γ.get ieX = some (Enc.idxW x)) (hC2 : Γ.get ieC2 = some cp) (hM2 : Γ.get ieM2 = some mp)
    (hN2 : Γ.get ieN2 = some (BitVec.ofNat 64 c.next)) (hrep : IeRep C H cp mp c) (h0 : H0 <+: H) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) (ieIns C) s
      (pure (x, { c with cache := c.cache.insert (t, eid) x })) (PostIE C H0) := by
  obtain ⟨⟨f, hpt, he⟩, hd, hn⟩ := hrep
  unfold ieIns
  refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => pure (x, { c with cache := c.cache.insert (t, eid) x }))
    (by simp) ?_
  refine specR_callNIH (C := ctxH C H) ieC1 fPti ptiParams
    [vv ieC2, vv ieT, vv ieE, vv ieX, hashE (vv ieT) (vv ieE), .const (BitVec.ofNat 64 ptDepth)] (ptiBody C)
    [cp, Enc.idxW t, BitVec.ofNat 64 eid, Enc.idxW x, hmHash (Enc.idxW t) (BitVec.ofNat 64 eid) >>> (2 * 0),
      BitVec.ofNat 64 ptDepth]
    (by decide) rfl hD.1 hc.od.pti
    ⟨by simp [sev, hC2], by simp [sev, hT], by simp [sev, hE], by simp [sev, hX],
      by show sev Γ _ = _; rw [sev_hashE (a := Enc.idxW t) (b := BitVec.ofNat 64 eid) (by simp [sev, hT])
        (by simp [sev, hE])]; simp, rfl, trivial⟩
    (PostPI C H s 0 ptDepth f (Enc.idxW t, BitVec.ofNat 64 eid) (Enc.idxW x))
    (fun _ w s' H' => s' = s ∧ PTW C H' 0 ptDepth w (hmUpdW f (Enc.idxW t, BitVec.ofNat 64 eid) (Enc.idxW x)))
    (fun _ w s' st ⟨h1, H', h2, h3, h4⟩ => ⟨H', h2, ⟨h1, h3⟩, by subst h1; exact h4⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ptiParams _ rfl hlk)
      (pti_spec C hok hc.od.pti (Enc.idxW t) (BitVec.ofNat 64 eid) (Enc.idxW x) ptDepth (by decide) 0 H cp f s hpt))
    (fun _ w s' H' hp ⟨hs', hpt'⟩ => ?_)
  subst s'
  exact specR_ieRetI hok H0 (vv ieX) (vv ieC1) (vv ieM2) (vv ieN2) x _ w mp hD.2
    (fun _ => by simp +decide [sev, Env.get, hX]) (fun _ => by simp +decide [sev, Env.get])
    (fun _ => by simp +decide [sev, Env.get, hM2]) (fun _ => by simp +decide [sev, Env.get, hN2])
    (ieRep_insert he (odRep_mono hp hd) hn t eid heid x hpt') (h0.trans hp)

end


section
variable {σ : Type}

theorem specR_irrCI {β : Type} (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : IeCodes C)
    {H : List (BitVec 64)} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {k : EIdx → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (x : MlS) (eT : ExpHOL 64) (e : EIdx) (vs : Array EIdx) (ov : Nat) (hx : x ∈ D)
    (hb : BlkAt H ov (vs.toList.map Enc.idxW)) (hsz : vs.size < 2 ^ 58)
    (hV : Γ.get ieV = some (cellA C ov)) (hL : Γ.get ieL = some (BitVec.ofNat 64 vs.size))
    (heT : sev Γ eT = some (Enc.idxW e))
    (hk : ∀ h s', SpecR (Inv (ctxH C H) s' ((x, Enc.idxW h) :: Γ) [] D) rest s' (k h) R) :
    SpecR (Inv (ctxH C H) s Γ M D) (irrC x eT rest) s (instantiateListFast coreWalkFuel e vs 0 >>= k) R := by
  unfold irrC instantiateListFast
  exact ILP.callE_spec (C := ctxH C H) x ExQ.fIrr ExQ.irrParams
    [vv ieV, .const 0, vv ieL, .const (BitVec.ofNat 64 coreWalkFuel), eT, .const 0] (ExQ.irrBody C)
    [cellA C ov, BitVec.ofNat 64 0, BitVec.ofNat 64 vs.size, BitVec.ofNat 64 coreWalkFuel, Enc.idxW e,
      BitVec.ofNat 64 0] (by decide) rfl hx hc.irr
    ⟨by simp [sev, hV], rfl, by simp [sev, hL], rfl, heT, rfl, trivial⟩
    (ExQ.irr_spec ra (ctxH C H) (ctxOK_H hok H) (codesQ_H hc.q H) vs ov hb (by omega) s coreWalkFuel 0 vs.size 0 e
      CV.coreWalkFuel_lt (by decide) (by omega) (by decide)) hk

theorem specR_ieKI {β : Type} {C : Ctx} {B : ProgHOL 64} {f : MlS} {kn : Nat}
    (hcf : C.code.lookup f = some (pmap kParams, B, .one)) {g : Nat → EIdx → AM EIdx}
    (hI : ∀ (H : List (BitVec 64)) s1 d' e', C.H <+: H → d' < 2 ^ 63 → Callee (σ := σ) (ctxH C H) kParams
      [BitVec.ofNat 64 kn, BitVec.ofNat 64 d', Enc.idxW e'] B s1 (g d' e') (PostK (ctxH C H)))
    {H : List (BitVec 64)} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {k : EIdx → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (x : MlS) (eD eT : ExpHOL 64) (d : Nat) (e : EIdx) (hx : x ∈ D) (hp : C.H <+: H) (hd : d < 2 ^ 63)
    (hK : Γ.get kFu = some (BitVec.ofNat 64 kn)) (heD : sev Γ eD = some (BitVec.ofNat 64 d))
    (heT : sev Γ eT = some (Enc.idxW e))
    (hk : ∀ a s' H', H <+: H' → SpecR (Inv (ctxH C H') s' ((x, Enc.idxW a) :: Γ) [] D) rest s' (k a) R) :
    SpecR (Inv (ctxH C H) s Γ M D) (.seq (.call (some (some (.local, x), none)) f [vv kFu, eD, eT]) rest) s
      (g d e >>= k) R :=
  Big.specR_callKC (C := ctxH C H) x f kParams [vv kFu, eD, eT] B
    [BitVec.ofNat 64 kn, BitVec.ofNat 64 d, Enc.idxW e] (by decide) rfl hx hcf
    ⟨by simp [sev, hK], heD, heT, trivial⟩ (hI H s d e hp hd) (fun a s' H' hp' _ => hk a s' H' hp')

end


/-- The registers every arm reads. -/
structure IeEnv (C : Ctx) (Γ : Env) (n kn d : Nat) (t : EIdx) (vs : Array EIdx) (ov eid : Nat) (cp mp : BitVec 64)
    (nx : Nat) : Prop where
  f : Γ.get ieaF = some (BitVec.ofNat 64 (n + 1))
  k : Γ.get kFu = some (BitVec.ofNat 64 kn)
  d : Γ.get kD = some (BitVec.ofNat 64 d)
  t : Γ.get ieT = some (Enc.idxW t)
  v : Γ.get ieV = some (cellA C ov)
  e : Γ.get ieE = some (BitVec.ofNat 64 eid)
  c : Γ.get ieaC = some cp
  m : Γ.get ieM1 = some mp
  n : Γ.get ieN = some (BitVec.ofNat 64 nx)
  l : Γ.get ieL = some (BitVec.ofNat 64 vs.size)
  fle : Γ.get lFle = some C.FLe
  dir : Γ.get lDir = some C.L.DIR

def insK (t : EIdx) (eid : Nat) (r : EIdx × IEnvCall) : AM (EIdx × IEnvCall) :=
  pure (r.1, { r.2 with cache := r.2.cache.insert (t, eid) r.1 })

theorem ie_ltw (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    Flapjack.Compiler.Encoders.Asm.wordCmpHOL .lower (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  have := ExI.word_lt_iff a b ha hb
  simp only [Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
  by_cases g : a < b
  · simp only [g, decide_true]; exact decide_eq_true (this.mpr g)
  · simp only [g, decide_false]; exact decide_eq_false (fun x => g (this.mp x))

theorem ieRep_next {C : Ctx} {H : List (BitVec 64)} {cp mp : BitVec 64} {c : IEnvCall} (h : IeRep C H cp mp c)
    (hn : c.next < 2 ^ 62) : IeRep C H cp mp { c with next := c.next + 1 } :=
  ⟨h.1, h.2.1, by show c.next + 1 ≤ 2 ^ 62; omega⟩

theorem blkAt_push {H : List (BitVec 64)} {o : Nat} {vs : Array EIdx} {x : EIdx}
    (h : BlkAt H o (vs.toList.map Enc.idxW ++ [Enc.idxW x])) : BlkAt H o ((vs.push x).toList.map Enc.idxW) := by
  simpa [Array.toList_push] using h

section
variable {σ : Type}

theorem specR_ieOtherI (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : IeCodes C)
    {mode : ConLeche.CheckMode} {kn : Nat}
    (hI : ∀ (H : List (BitVec 64)) s1 d' e', C.H <+: H → d' < 2 ^ 63 → Callee (σ := σ) (ctxH C H) kParams
      [BitVec.ofNat 64 kn, BitVec.ofNat 64 d', Enc.idxW e'] (inferE C fIB) s1 ((knot mode C kn).infer d' e')
      (PostK (ctxH C H)))
    {n : Nat} {H0 H : List (BitVec 64)} {s : AState} {Γ : Env} {M : Mem}
    (d : Nat) (t : EIdx) (vs : Array EIdx) (ov eid : Nat) (cp mp : BitVec 64) (c : IEnvCall)
    (hp : C.H <+: H) (h0 : H0 <+: H) (hb : BlkAt H ov (vs.toList.map Enc.idxW)) (hsz : vs.size < 2 ^ 58)
    (heid : eid < 2 ^ 62) (hd : d < 2 ^ 63) (hrep : IeRep C H cp mp c) (hE : IeEnv C Γ n kn d t vs ov eid cp mp c.next) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M (ctxLocals ++ ieaLocals)) (ieOther C) s
      ((do let ct ← instantiateListFast coreWalkFuel t vs 0
           let res ← (knot mode C kn).infer d ct
           pure (res, c)) >>= insK t eid) (PostIE C H0) := by
  unfold ieOther
  simp only [bind_assoc]
  refine specR_irrCI ra hok hc ieCt (vv ieT) t vs ov (by decide) hb hsz hE.v hE.l (by simp [sev, hE.t])
    (fun ct s1 => ?_)
  refine specR_ieKI hc.i hI ieX (vv kD) (vv ieCt) d ct (by decide) hp hd (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir])
    (fun a s2 H2 hp2 => ?_)
  rw [pure_bind]
  unfold insK
  refine specR_assignI ieC2 (vv ieaC) cp (by decide) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) ?_
  refine specR_assignI ieM2 (vv ieM1) mp (by decide) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) ?_
  refine specR_assignI ieN2 (vv ieN) (BitVec.ofNat 64 c.next) (by decide) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) ?_
  exact specR_ieInsI hok hc H0 t eid heid a c cp mp ⟨by decide, by decide⟩ (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir])
    (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (ieRep_mono hp2 hrep) (h0.trans hp2)

end


section
variable {σ : Type}

/-- The knot entries the walk calls. -/
structure IeKnot (mode : ConLeche.CheckMode) (kn : Nat) (C : Ctx) (daPs : List MlS) (daB : ProgHOL 64) : Prop where
  i : ∀ (H : List (BitVec 64)) s1 d' e', C.H <+: H → d' < 2 ^ 63 → Callee (σ := σ) (ctxH C H) kParams
    [BitVec.ofNat 64 kn, BitVec.ofNat 64 d', Enc.idxW e'] (inferE C fIB) s1 ((knot mode C kn).infer d' e')
    (PostK (ctxH C H))
  w : ∀ (H : List (BitVec 64)) s1 d' e', C.H <+: H → d' < 2 ^ 63 → Callee (σ := σ) (ctxH C H) kParams
    [BitVec.ofNat 64 kn, BitVec.ofNat 64 d', Enc.idxW e'] (whnfE C fWB) s1 ((knot mode C kn).whnf d' e')
    (PostK (ctxH C H))
  d : ∀ (H : List (BitVec 64)) s1 d' a b, C.H <+: H → d' < 2 ^ 63 → Callee (σ := σ) (ctxH C H) dParams
    [BitVec.ofNat 64 kn, BitVec.ofNat 64 d', Enc.idxW a, Enc.idxW b] (dE C) s1 ((knot mode C kn).defeq d' a b)
    (PostB (ctxH C H))
  dan : daPs.Nodup
  dal : daPs.length = 5
  dac : C.code.lookup fDaE = some (daPs.map (fun p => (p, ShapeHOL.one)), daB, .one)
  da : ∀ (H : List (BitVec 64)) s1 d' a ta ty, C.H <+: H → d' < 2 ^ 63 → Callee (σ := σ) (ctxH C H) daPs
    [BitVec.ofNat 64 kn, BitVec.ofNat 64 d', Enc.idxW a, Enc.idxW ta, Enc.idxW ty] daB s1
    (defeqArg (knot mode C kn) d' a ta ty) (PostB (ctxH C H))

theorem specR_ieDefeqI {β : Type} {C : Ctx} (hc : IeCodes C) {mode : ConLeche.CheckMode} {kn : Nat}
    {daPs : List MlS} {daB : ProgHOL 64} (hK : IeKnot (σ := σ) mode kn C daPs daB)
    {H : List (BitVec 64)} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {k : Bool → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (x : MlS) (ea eb : ExpHOL 64) (d : Nat) (a b : EIdx) (hx : x ∈ D) (hp : C.H <+: H) (hd : d < 2 ^ 63)
    (hKf : Γ.get kFu = some (BitVec.ofNat 64 kn)) (hKd : Γ.get kD = some (BitVec.ofNat 64 d))
    (hea : sev Γ ea = some (Enc.idxW a)) (heb : sev Γ eb = some (Enc.idxW b))
    (hk : ∀ q s' H', H <+: H' → SpecR (Inv (ctxH C H') s' ((x, boolW q) :: Γ) [] D) rest s' (k q) R) :
    SpecR (Inv (ctxH C H) s Γ M D) (.seq (.call (some (some (.local, x), none)) fD [vv kFu, vv kD, ea, eb]) rest) s
      ((knot mode C kn).defeq d a b >>= k) R :=
  specR_callNIH (C := ctxH C H) x fD dParams [vv kFu, vv kD, ea, eb] (dE C)
    [BitVec.ofNat 64 kn, BitVec.ofNat 64 d, Enc.idxW a, Enc.idxW b] (by decide) rfl hx hc.d
    ⟨by simp [sev, hKf], by simp [sev, hKd], hea, heb, trivial⟩
    (PostB (ctxH C H)) (fun b w _ _ => w = boolW b) (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => hK.d H s d a b hp hd u hu (fun i hi _ => hlk i (by omega)))
    (fun q w s' H' hp' hw => by subst hw; exact hk q s' H' hp')

theorem specR_ieDomOkI {β γ : Type} {C : Ctx} (hc : IeCodes C) {mode : ConLeche.CheckMode} {kn : Nat}
    {daPs : List MlS} {daB : ProgHOL 64} (hK : IeKnot (σ := σ) mode kn C daPs daB)
    {H : List (BitVec 64)} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {yes : ProgHOL 64}
    {k : AM γ} {K : γ → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (d : Nat) (ty2 : EIdx) (hx : ieTT ∈ D ∧ ieWh ∈ D) (hp : C.H <+: H) (hd : d < 2 ^ 63)
    (hKf : Γ.get kFu = some (BitVec.ofNat 64 kn)) (hKd : Γ.get kD = some (BitVec.ofNat 64 d))
    (hT2 : Γ.get ieT2 = some (Enc.idxW ty2))
    (hk : ∀ (tty w : EIdx) s' H', H <+: H' → w.tag = UInt32.ofNat 2 →
      SpecR (Inv (ctxH C H') s' ((ieWh, Enc.idxW w) :: (ieTT, Enc.idxW tty) :: Γ) [] D) yes s' (k >>= K) R) :
    SpecR (Inv (ctxH C H) s Γ M D) (ieDomOk yes) s
      ((knot mode C kn).infer d ty2 >>= fun tty => (knot mode C kn).whnf d tty >>= fun w =>
        (if (w.tag == ETag.sort) = true then k else fail (.invalid "expected a sort")) >>= K) R := by
  unfold ieDomOk
  refine specR_ieKI hc.i hK.i ieTT (vv kD) (vv ieT2) d ty2 hx.1 hp hd hKf (by simp [sev, hKd])
    (by simp [sev, hT2]) (fun tty s1 H1 hp1 => ?_)
  refine specR_ieKI hc.w hK.w ieWh (vv kD) (vv ieTT) d tty hx.2 (hp.trans hp1) hd
    (by simp +decide [Env.get, hKf]) (by simp +decide [sev, Env.get, hKd]) (by simp +decide [sev, Env.get])
    (fun w s2 H2 hp2 => ?_)
  refine Knot.specR_tagIteV ieWh w 2 (by decide) (by decide) (by simp [Env.get]) (fun htg => ?_) (fun htg => ?_)
  · rw [if_pos (by simp [htg, ETag.sort])]
    exact hk tty w s2 H2 (hp1.trans hp2) htg
  · rw [if_neg (by simpa [ETag.sort] using htg)]
    exact specR_hangI

theorem specR_ieLetI (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : IeCodes C)
    {mode : ConLeche.CheckMode} {kn : Nat} {daPs : List MlS} {daB : ProgHOL 64}
    (hK : IeKnot (σ := σ) mode kn C daPs daB) {n : Nat} (ih : IeRec (σ := σ) mode kn C n)
    {H0 H : List (BitVec 64)} {s : AState} {Γ : Env} {M : Mem}
    (d : Nat) (t : EIdx) (vs : Array EIdx) (ov eid : Nat) (cp mp : BitVec 64) (c : IEnvCall)
    (hp : C.H <+: H) (h0 : H0 <+: H) (hb : BlkAt H ov (vs.toList.map Enc.idxW)) (hsz : vs.size < 2 ^ 58)
    (heid : eid < 2 ^ 62) (hd : d < 2 ^ 63) (hrep : IeRep C H cp mp c) (hE : IeEnv C Γ n kn d t vs ov eid cp mp c.next)
    (ty v b : EIdx) (P : BitVec 64) (hP : Γ.get lRp = some P)
    (hm0 : (P + BitVec.ofNat 64 (8 * 0), Enc.idxW ty) ∈ M) (hm1 : (P + BitVec.ofNat 64 (8 * 1), Enc.idxW v) ∈ M)
    (hm2 : (P + BitVec.ofNat 64 (8 * 2), Enc.idxW b) ∈ M) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M (ctxLocals ++ ieaLocals)) (ieLet C) s
      ((do
        let ty2 ← instantiateListFast coreWalkFuel ty vs 0
        let tty ← (knot mode C kn).infer d ty2
        let w ← (knot mode C kn).whnf d tty
        if w.tag == ETag.sort then do
          let (tv, c) ← inferEnvA (knot mode C kn) n d v vs eid c
          if !(← (knot mode C kn).defeq d tv ty2) then fail (.invalid "let value type mismatch")
          else do
            let v2 ← instantiateListFast coreWalkFuel v vs 0
            inferEnvA (knot mode C kn) n d b (vs.push v2) c.next { c with next := c.next + 1 }
        else fail (.invalid "expected a sort")) >>= insK t eid) (PostIE C H0) := by
  unfold ieLet
  refine specR_loadI' ieA1 (vv lRp) P _ (Enc.idxW ty) (by decide) (by simp [sev, hP]) (by simp) hm0 ?_
  refine specR_loadI' ieA2 _ _ _ (Enc.idxW v) (by decide) (by simp +decide [sev, offE, Env.get, hP]) rfl hm1 ?_
  refine specR_loadI' ieA3 _ _ _ (Enc.idxW b) (by decide) (by simp +decide [sev, offE, Env.get, hP]) rfl hm2 ?_
  simp only [bind_assoc]
  refine specR_irrCI ra hok hc ieT2 (vv ieA1) ty vs ov (by decide) hb hsz (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir])
    (fun ty2 s1 => ?_)
  refine specR_ieDomOkI hc hK d ty2 ⟨by decide, by decide⟩ hp hd (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir])
    (fun tty w s2 H2 hp2 htg => ?_)
  have hb2 := blkAt_mono hb hp2
  have hrep2 := ieRep_mono hp2 hrep
  simp only [bind_assoc]
  refine specR_ieCallI hc ih (vv kD) (vv ieA2) (vv ieV) (vv ieE) (vv ieaC) (vv ieM1) (vv ieN) d v vs eid c ov cp mp
    ⟨by decide, by decide, by decide, by decide, by decide⟩ (hp.trans hp2) hb2 hsz heid hd hrep2
    (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir])
    (fun r1 s3 H3 cp1 mp1 w1 hp3 hrep3 => ?_)
  obtain ⟨tv, c1⟩ := r1
  dsimp only at hrep3 ⊢
  have hp3' : H2 <+: H3 := hp3
  refine specR_ieDefeqI hc hK ieQd (vv ieX) (vv ieT2) d tv ty2 (by decide) (hp.trans (hp2.trans hp3')) hd
    (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (fun q s4 H4 hp4 => ?_)
  cases q
  · refine specR_ifI _ 1 (by simp [sev, Env.get, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
  refine specR_ifI _ 0 (by simp [sev, Env.get, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
    (fun h => absurd rfl h) (fun _ => ?_)
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc]
  have hp24 : H <+: H4 := hp2.trans (hp3'.trans hp4)
  refine specR_irrCI ra hok hc ieV2 (vv ieA2) v vs ov (by decide) (blkAt_mono hb hp24) hsz (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir])
    (fun v2 s5 => ?_)
  by_cases g1 : vs.size < 2 ^ 57
  swap
  · exact specR_ifI _ 0 (by simp +decide [sev, Env.get, hE.l]; rw [ie_ltw _ _ (by omega) (by decide)]; simpa using g1)
      (fun h => absurd rfl h) (fun _ => specR_hangI)
  refine specR_ifI _ 1 (by simp +decide [sev, Env.get, hE.l]; rw [ie_ltw _ _ (by omega) (by decide)]; simpa using g1)
    (fun _ => ?_) (fun h => absurd h (by decide))
  have hn1 : c1.next ≤ 2 ^ 62 := hrep3.2.2
  by_cases g2 : c1.next < 2 ^ 62
  swap
  · exact specR_ifI _ 0 (by simp +decide [sev, Env.get]; rw [ie_ltw _ _ (by omega) (by decide)]; simpa using g2)
      (fun h => absurd rfl h) (fun _ => specR_hangI)
  refine specR_ifI _ 1 (by simp +decide [sev, Env.get]; rw [ie_ltw _ _ (by omega) (by decide)]; simpa using g2)
    (fun _ => ?_) (fun h => absurd h (by decide))
  refine ExPre.specR_callAppF (C := ctxH C H4) (ctxOK_H hok H4) hc.app ieVs (vv ieV) (vv ieV2) ov
    (vs.toList.map Enc.idxW) (Enc.idxW v2) (by decide) (blkAt_mono hb hp24) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir] <;> rfl) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir])
    (fun H5 ov' hp5 _ hb5 => ?_)
  refine specR_assignI ieN1 (.op .add [vv ieN2, .const 1]) (BitVec.ofNat 64 (c1.next + 1)) (by decide)
    (by simp +decide [sev, Env.get]; exact word_add1_eq _) ?_
  have hp35 : H3 <+: H5 := hp4.trans hp5
  refine specR_ieCallI hc ih (vv kD) (vv ieA3) (vv ieVs) (vv ieN2) (vv ieC2) (vv ieM2) (vv ieN1) d b (vs.push v2)
    c1.next { c1 with next := c1.next + 1 } ov' cp1 mp1
    ⟨by decide, by decide, by decide, by decide, by decide⟩ ((hp.trans hp24).trans hp5) (blkAt_push hb5)
    (by simp; omega) g2 hd (ieRep_next (ieRep_mono hp35 hrep3) g2)
    (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir] <;> rfl) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir])
    (fun r2 s6 H6 cp2 mp2 w2 hp6 hrep6 => ?_)
  unfold insK
  exact specR_ieInsI hok hc H0 t eid heid r2.1 r2.2 cp2 mp2 ⟨by decide, by decide⟩ (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir])
    (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) hrep6 (((h0.trans hp2).trans (hp3'.trans hp35)).trans hp6)

end


theorem ieCodesA_H {C : Ctx} (hc : ExA.CodesA C (ExA.bodyA C)) (H : List (BitVec 64)) :
    ExA.CodesA (ctxH C H) (ExA.bodyA (ctxH C H)) :=
  ⟨hc.abs1, hc.fvarB, ⟨hc.fvr.fvr, hc.fvr.memoGet, hc.fvr.memoProbe, hc.fvr.memoSet, hc.fvr.memoIns⟩, hc.internApp,
    hc.internLam, hc.internForallE, hc.internLet, hc.internBVar, hc.internProj⟩

section
variable {σ : Type}

theorem specR_ieLamI (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : IeCodes C)
    {mode : ConLeche.CheckMode} {kn : Nat} {daPs : List MlS} {daB : ProgHOL 64}
    (hK : IeKnot (σ := σ) mode kn C daPs daB) {n : Nat} (ih : IeRec (σ := σ) mode kn C n)
    {H0 H : List (BitVec 64)} {s : AState} {Γ : Env} {M : Mem}
    (d : Nat) (t : EIdx) (vs : Array EIdx) (ov eid : Nat) (cp mp : BitVec 64) (c : IEnvCall)
    (hp : C.H <+: H) (h0 : H0 <+: H) (hb : BlkAt H ov (vs.toList.map Enc.idxW)) (hsz : vs.size < 2 ^ 58)
    (heid : eid < 2 ^ 62) (hd : d < 2 ^ 63) (hrep : IeRep C H cp mp c) (hE : IeEnv C Γ n kn d t vs ov eid cp mp c.next)
    (ty b : EIdx) (P : BitVec 64) (hP : Γ.get lRp = some P)
    (hm0 : (P + BitVec.ofNat 64 (8 * 0), Enc.idxW ty) ∈ M) (hm1 : (P + BitVec.ofNat 64 (8 * 1), Enc.idxW b) ∈ M) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M (ctxLocals ++ ieaLocals)) (ieLam C) s
      ((do
        let ty2 ← instantiateListFast coreWalkFuel ty vs 0
        let tty ← (knot mode C kn).infer d ty2
        let w ← (knot mode C kn).whnf d tty
        if w.tag == ETag.sort then do
          let fv ← internFVarE d ty2
          let (bt, c) ← inferEnvA (knot mode C kn) n (d + 1) b (vs.push fv) c.next { c with next := c.next + 1 }
          let res ← inferLamResult ty2 bt d
          pure (res, c)
        else fail (.invalid "expected a sort")) >>= insK t eid) (PostIE C H0) := by
  unfold ieLam
  refine specR_loadI' ieA1 (vv lRp) P _ (Enc.idxW ty) (by decide) (by simp [sev, hP]) (by simp) hm0 ?_
  refine specR_loadI' ieA2 _ _ _ (Enc.idxW b) (by decide) (by simp +decide [sev, offE, Env.get, hP]) rfl hm1 ?_
  simp only [bind_assoc]
  refine specR_irrCI ra hok hc ieT2 (vv ieA1) ty vs ov (by decide) hb hsz (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir])
    (fun ty2 s1 => ?_)
  refine specR_ieDomOkI hc hK d ty2 ⟨by decide, by decide⟩ hp hd (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir])
    (fun tty w s2 H2 hp2 htg => ?_)
  simp only [bind_assoc]
  by_cases g0 : d < 2 ^ 62
  swap
  · exact specR_ifI _ 0 (by simp +decide [sev, Env.get, hE.d]; rw [ie_ltw _ _ (by omega) (by decide)]; simpa using g0)
      (fun h => absurd rfl h) (fun _ => specR_hangI)
  refine specR_ifI _ 1 (by simp +decide [sev, Env.get, hE.d]; rw [ie_ltw _ _ (by omega) (by decide)]; simpa using g0)
    (fun _ => ?_) (fun h => absurd h (by decide))
  by_cases g1 : vs.size < 2 ^ 57
  swap
  · exact specR_ifI _ 0 (by simp +decide [sev, Env.get, hE.l]; rw [ie_ltw _ _ (by omega) (by decide)]; simpa using g1)
      (fun h => absurd rfl h) (fun _ => specR_hangI)
  refine specR_ifI _ 1 (by simp +decide [sev, Env.get, hE.l]; rw [ie_ltw _ _ (by omega) (by decide)]; simpa using g1)
    (fun _ => ?_) (fun h => absurd h (by decide))
  have hn0 : c.next ≤ 2 ^ 62 := hrep.2.2
  by_cases g2 : c.next < 2 ^ 62
  swap
  · exact specR_ifI _ 0 (by simp +decide [sev, Env.get, hE.n]; rw [ie_ltw _ _ (by omega) (by decide)]; simpa using g2)
      (fun h => absurd rfl h) (fun _ => specR_hangI)
  refine specR_ifI _ 1 (by simp +decide [sev, Env.get, hE.n]; rw [ie_ltw _ _ (by omega) (by decide)]; simpa using g2)
    (fun _ => ?_) (fun h => absurd h (by decide))
  refine ILP.specR_internFVarI (C := ctxH C H2) ra (ctxOK_H hok H2) hc.fv ieFv (vv ieT2) (vv kD) ty2 d (by omega)
    (by decide) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (fun fv s3 => ?_)
  have hp02 : H <+: H2 := hp2
  refine ExPre.specR_callAppF (C := ctxH C H2) (ctxOK_H hok H2) hc.app ieVs (vv ieV) (vv ieFv) ov
    (vs.toList.map Enc.idxW) (Enc.idxW fv) (by decide) (blkAt_mono hb hp02) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir] <;> rfl) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir])
    (fun H5 ov' hp5 _ hb5 => ?_)
  have hp5' : H2 <+: H5 := hp5
  refine specR_assignI ieD1 (.op .add [vv kD, .const 1]) (BitVec.ofNat 64 (d + 1)) (by decide)
    (by simp +decide [sev, Env.get, hE.d]; exact word_add1_eq _) ?_
  refine specR_assignI ieN1 (.op .add [vv ieN, .const 1]) (BitVec.ofNat 64 (c.next + 1)) (by decide)
    (by simp +decide [sev, Env.get, hE.n]; exact word_add1_eq _) ?_
  refine specR_ieCallI hc ih (vv ieD1) (vv ieA2) (vv ieVs) (vv ieN) (vv ieaC) (vv ieM1) (vv ieN1) (d + 1) b
    (vs.push fv) c.next { c with next := c.next + 1 } ov' cp mp
    ⟨by decide, by decide, by decide, by decide, by decide⟩ ((hp.trans hp02).trans hp5') (blkAt_push hb5)
    (by simp; omega) g2 (by omega) (ieRep_next (ieRep_mono (hp02.trans hp5') hrep) g2)
    (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir] <;> rfl) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir])
    (fun r2 s6 H6 cp2 mp2 w2 hp6 hrep6 => ?_)
  obtain ⟨bt, c2⟩ := r2
  dsimp only at hrep6 ⊢
  have hp6' : H5 <+: H6 := hp6
  unfold inferLamResult
  simp only [bind_assoc]
  refine ILP.callE_spec (C := ctxH C H6) ieAb ExA.fAbs1F [pFu, ExA.pAd, ExI.pD, pH]
    [.const (BitVec.ofNat 64 coreWalkFuel), vv kD, .const 0, vv ieX] (ExA.fastBodyA C)
    [BitVec.ofNat 64 coreWalkFuel, BitVec.ofNat 64 d, BitVec.ofNat 64 0, Enc.idxW bt] (by decide) rfl (by decide) hc.A
    ⟨rfl, (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]), rfl, (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]), trivial⟩
    (ExA.fastA_spec ra (ctxH C H6) (ctxOK_H hok H6) (ieCodesA_H hc.A' H6) s6 coreWalkFuel d 0 bt CV.coreWalkFuel_lt
      (by omega) (by decide)) (fun ab s7 => ?_)
  refine specR_internForallEI ra (ctxOK_H hok H6) hc.A'.internForallE ieX (vv ieT2) (vv ieAb) ty2 ab (by decide)
    (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (fun res s8 => ?_)
  rw [pure_bind]
  unfold insK
  exact specR_ieInsI hok hc H0 t eid heid res c2 cp2 mp2 ⟨by decide, by decide⟩ (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) hrep6
    ((h0.trans hp02).trans (hp5'.trans hp6'))

end


section
variable {σ : Type}

/-- `closedP x c1 c2` against `instListCutoff h 0 >>= K`. -/
theorem specR_closedPI {β : Type} {C : Ctx} {H : List (BitVec 64)} {s : AState} {Γ : Env} {M : Mem}
    {c1 c2 : ProgHOL 64} {K : Bool → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (x : MlS) (h : EIdx) (hxn : lFl ≠ x) (hx : Γ.get x = some (Enc.idxW h)) (hfle : Γ.get lFle = some C.FLe)
    (hdir : Γ.get lDir = some C.L.DIR)
    (h1 : ∀ wB wd : BitVec 64, SpecR (Inv (ctxH C H) s ((ieB, wB) :: (lDo1, wd) :: (lDo2, 0) ::
      Env.kill ((lDh, Enc.idxW h) :: (lFl, C.FLe) :: Γ) [lDt, lDg, lDi]) M (ctxLocals ++ ieaLocals)) c1 s (K true) R)
    (h2 : ∀ wB wd : BitVec 64, SpecR (Inv (ctxH C H) s ((ieB, wB) :: (lDo1, wd) :: (lDo2, 0) ::
      Env.kill ((lDh, Enc.idxW h) :: (lFl, C.FLe) :: Γ) [lDt, lDg, lDi]) M (ctxLocals ++ ieaLocals)) c2 s (K false) R) :
    SpecR (Inv (ctxH C H) s Γ M (ctxLocals ++ ieaLocals)) (closedP x c1 c2) s (instListCutoff h 0 >>= K) R := by
  unfold closedP instListCutoff
  simp only [bind_assoc, pure_bind]
  refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp [sev, hfle]) ?_
  refine specR_assignI lDh (vv x) (Enc.idxW h) (by decide) (by simp [sev, Env.get, hxn, hx, Ne.symm hxn]) ?_
  refine specR_derivedEI (C := ctxH C H) h (by simp) (by simp <;> rfl)
    (by simp +decide [Env.get, hdir] <;> rfl) (by decide) ?_
  have hb15 : (ConLeche.bvarOfData (s.store.derived h)).toNat < 2 ^ 15 := by
    simp only [ConLeche.bvarOfData, UInt64.toNat_mod]; simp; omega
  have hbt : (ConLeche.bvarOfData (s.store.derived h)).toBitVec =
      BitVec.ofNat 64 (ConLeche.bvarOfData (s.store.derived h)).toNat := by
    apply BitVec.eq_of_toNat_eq; simp
  refine specR_assignI ieB (ExI.bvarFieldE (vv lDo1)) (ConLeche.bvarOfData (s.store.derived h)).toBitVec (by decide)
    (by simp [sev, ExI.bvarFieldE]; exact ExI.bvarOfData_word _) ?_
  generalize hbdef : (ConLeche.bvarOfData (s.store.derived h)).toNat = bb at hb15 hbt
  rw [show ∀ q : Bool, K q = (if q then K true else K false) from fun q => by cases q <;> rfl]
  refine specR_iteI cutoffE
    ((if Flapjack.Compiler.Encoders.Asm.wordCmpHOL .lower (BitVec.ofNat 64 bb) 32767 then (1 : BitVec 64) else 0) &&&
      (if Flapjack.Compiler.Encoders.Asm.wordCmpHOL .notLower (BitVec.ofNat 64 0) (BitVec.ofNat 64 bb) then 1 else 0))
    ?_ (ExI.cutoff_iff bb 0 hb15 (by decide)) (fun _ => h1 _ _) (fun _ => h2 _ _)
  simp +decide [sev, cutoffE, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hbt]

end


section
variable {σ : Type}

theorem specR_ieAppI (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : IeCodes C)
    {mode : ConLeche.CheckMode} {kn : Nat} {daPs : List MlS} {daB : ProgHOL 64}
    (hK : IeKnot (σ := σ) mode kn C daPs daB) {n : Nat} (ih : IeRec (σ := σ) mode kn C n)
    {H0 H : List (BitVec 64)} {s : AState} {Γ : Env} {M : Mem}
    (d : Nat) (t : EIdx) (vs : Array EIdx) (ov eid : Nat) (cp mp : BitVec 64) (c : IEnvCall)
    (hp : C.H <+: H) (h0 : H0 <+: H) (hb : BlkAt H ov (vs.toList.map Enc.idxW)) (hsz : vs.size < 2 ^ 58)
    (heid : eid < 2 ^ 62) (hd : d < 2 ^ 63) (hrep : IeRep C H cp mp c) (hE : IeEnv C Γ n kn d t vs ov eid cp mp c.next)
    (f a : EIdx) (P : BitVec 64) (hP : Γ.get lRp = some P)
    (hm0 : (P + BitVec.ofNat 64 (8 * 0), Enc.idxW f) ∈ M) (hm1 : (P + BitVec.ofNat 64 (8 * 1), Enc.idxW a) ∈ M) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M (ctxLocals ++ ieaLocals)) (ieApp C) s
      ((do
        let (tf, c) ← inferEnvA (knot mode C kn) n d f vs eid c
        let w ← (knot mode C kn).whnf d tf
        if w.tag == ETag.forallE then
          match ← viewBind w with
          | none => failDanglingE
          | some (dom, body) => do
            let (ta, c) ← inferEnvA (knot mode C kn) n d a vs eid c
            let aChk ← envArgChk a vs
            if !(← defeqArg (knot mode C kn) d aChk ta dom) then fail (.invalid "application type mismatch")
            else if ← instListCutoff body 0 then pure (body, c)
            else do
              let ac ← instantiateListFast coreWalkFuel a vs 0
              let res ← instantiate1Fast coreWalkFuel body ac 0
              pure (res, c)
        else fail (.invalid "function expected")) >>= insK t eid) (PostIE C H0) := by
  unfold ieApp
  refine specR_loadI' ieA1 (vv lRp) P _ (Enc.idxW f) (by decide) (by simp [sev, hP]) (by simp) hm0 ?_
  refine specR_loadI' ieA2 _ _ _ (Enc.idxW a) (by decide) (by simp +decide [sev, offE, Env.get, hP]) rfl hm1 ?_
  try simp only [bind_assoc]
  refine specR_ieCallI hc ih (vv kD) (vv ieA1) (vv ieV) (vv ieE) (vv ieaC) (vv ieM1) (vv ieN) d f vs eid c ov cp mp
    ⟨by decide, by decide, by decide, by decide, by decide⟩ hp hb hsz heid hd hrep
    (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir] <;> rfl) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir])
    (fun r1 s1 H1 cp1 mp1 w1 hp1 hrep1 => ?_)
  obtain ⟨tf, c1⟩ := r1
  dsimp only at hrep1 ⊢
  try simp only [bind_assoc]
  refine specR_ieKI hc.w hK.w ieWh (vv kD) (vv ieX) d tf (by decide) (hp.trans hp1) hd (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir])
    (fun w s2 H2 hp2 => ?_)
  refine Knot.specR_tagIteV ieWh w 6 (by decide) (by decide) (by simp [Env.get]) (fun htg => ?_) (fun htg => ?_)
  swap
  · rw [if_neg (by simpa [ETag.forallE] using htg)]
    exact specR_hangI
  rw [if_pos (by simp [htg, ETag.forallE])]
  refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir] <;> rfl) ?_
  refine specR_assignI lDh (vv ieWh) (Enc.idxW w) (by decide) (by simp +decide [sev, Env.get]) ?_
  refine specR_viewP (C := ctxH C H2) w (by simp) (by simp +decide [Env.get] <;> rfl) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir] <;> rfl) (by decide)
    (fun v P2 hv htn _ => ?_)
  have h6 : v.tagN = 6 := by rw [htn, htg]; rfl
  obtain ⟨dom, bd, rfl⟩ : ∃ dom bd, v = .forallE dom bd := by cases v <;> simp [ENodeView.tagN] at h6 ⊢
  have hvb : s2.store.viewBind w = some (dom, bd) := viewBind_of_view_forallE (by rw [htg]; rfl) hv
  try simp only [bind_assoc]
  refine specR_runBind (by rw [show viewBind w s2 = .ok (s2.store.viewBind w, s2) from rfl, hvb]) ?_
  dsimp only
  refine specR_loadI' ieDom (vv lRp) P2 (P2 + BitVec.ofNat 64 0) (Enc.idxW dom) (by decide) (by simp) (by simp)
    (by simpa [encEView, Enc.encBind] using wordsAt_mem0 P2 (Enc.idxW dom) [Enc.idxW bd] []) ?_
  refine specR_loadI' ieBd (offE (vv lRp) 1) _ (P2 + BitVec.ofNat 64 (8 * 1)) (Enc.idxW bd) (by decide)
    (by simp +decide [sev, offE, Env.get]) rfl
    (by simpa [encEView, Enc.encBind] using wordsAt_mem1 P2 (Enc.idxW dom) (Enc.idxW bd) [] []) ?_
  have hp1' : H <+: H1 := hp1
  have hp2' : H1 <+: H2 := hp2
  try simp only [bind_assoc]
  refine specR_ieCallI hc ih (vv kD) (vv ieA2) (vv ieV) (vv ieE) (vv ieC2) (vv ieM2) (vv ieN2) d a vs eid c1 ov cp1 mp1
    ⟨by decide, by decide, by decide, by decide, by decide⟩ ((hp.trans hp1').trans hp2')
    (blkAt_mono hb (hp1'.trans hp2')) hsz heid hd (ieRep_mono hp2' hrep1)
    (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir] <;> rfl) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir])
    (fun r2 s3 H3 cp2 mp2 w2 hp3 hrep2 => ?_)
  obtain ⟨ta, c2⟩ := r2
  dsimp only at hrep2 ⊢
  have hp3' : H2 <+: H3 := hp3
  have hp13 : H <+: H3 := hp1'.trans (hp2'.trans hp3')
  unfold envArgChk
  try simp only [bind_assoc]
  refine specR_runBind (show (get : AM AState) s3 = .ok (s3, s3) from rfl) ?_
  refine specR_callPure (C := ctxH C H3) ieSb fSnb snbParams [.const (BitVec.ofNat 64 coreWalkFuel), vv ieA2] snbBody
    [BitVec.ofNat 64 coreWalkFuel, Enc.idxW a] (spineNoBVar s3.store coreWalkFuel a) (by decide) rfl (by decide)
    hc.snb ⟨rfl, (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]), trivial⟩ (PostSnb (ctxH C H3) s3) (fun b w s' H' => w = boolW b ∧ H' = H3)
    (fun b w s' st ⟨h1, h2, h3⟩ => ⟨H3, List.prefix_refl _, ⟨h2, rfl⟩, by subst h1; exact h3⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu snbParams _ rfl hlk)
      (snb_spec C hc.snb coreWalkFuel CV.coreWalkFuel_lt H3 a s3))
    (fun w H' _ ⟨hw, hH'⟩ => ?_)
  subst hw; subst H'
  -- after the argument check `aChk` in `ieAk`, at some state and heap
  have hKk : ∀ (aChk : EIdx) (s4 : AState) (H4 : List (BitVec 64)), H3 <+: H4 →
      SpecR (σ := σ) (Inv (ctxH C H4) s4 ((ieAk, Enc.idxW aChk) :: ((ieSb, boolW (spineNoBVar s3.store coreWalkFuel a)) ::
        (ieN2, BitVec.ofNat 64 c2.next) :: (ieM2, mp2) :: (ieC2, cp2) :: (ieX, Enc.idxW ta) :: (ieR, w2) ::
        (ieBd, Enc.idxW bd) :: (ieDom, Enc.idxW dom) ::
        (lRp, P2) :: (lRn, BitVec.ofNat 64 (encEView (.forallE dom bd)).length) ::
        (lDt, BitVec.ofNat 64 w.tier.toNat) :: (lDg, BitVec.ofNat 64 (ENodeView.forallE dom bd).tagN) ::
        (lDi, BitVec.ofNat 64 w.idxNat) :: (lDh, Enc.idxW w) :: (lFl, C.FLe) :: (ieWh, Enc.idxW w) ::
        (ieN2, BitVec.ofNat 64 c1.next) :: (ieM2, mp1) :: (ieC2, cp1) :: (ieX, Enc.idxW tf) :: (ieR, w1) ::
        (ieA2, Enc.idxW a) :: (ieA1, Enc.idxW f) :: Γ)) [] (ctxLocals ++ ieaLocals)) (ieAppK C) s4
        (defeqArg (knot mode C kn) d aChk ta dom >>= fun q =>
          (if !q then fail (.invalid "application type mismatch") else do
            if ← instListCutoff bd 0 then pure (bd, c2)
            else do
              let ac ← instantiateListFast coreWalkFuel a vs 0
              let res ← instantiate1Fast coreWalkFuel bd ac 0
              pure (res, c2)) >>= insK t eid) (PostIE C H0) := by
    intro aChk s4 H4 hp4
    unfold ieAppK
    have hp4C : C.H <+: H4 := hp.trans (hp13.trans hp4)
    refine specR_callNIH (C := ctxH C H4) ieQd fDaE daPs [vv kFu, vv kD, vv ieAk, vv ieX, vv ieDom] daB
      [BitVec.ofNat 64 kn, BitVec.ofNat 64 d, Enc.idxW aChk, Enc.idxW ta, Enc.idxW dom] hK.dan
      (by rw [hK.dal]; rfl) (by decide) hK.dac ⟨(by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]), (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]), (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]), (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]), (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]), trivial⟩
      (PostB (ctxH C H4)) (fun b w _ _ => w = boolW b) (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
      (fun u hu _ hlk => hK.da H4 s4 d aChk ta dom hp4C hd u hu (fun i hi _ => hlk i hi))
      (fun q w s5 H5 hp5 hw => ?_)
    subst hw
    have hp5' : H4 <+: H5 := hp5
    have h05 : H0 <+: H5 := h0.trans (hp13.trans (hp4.trans hp5'))
    have hrep5 := ieRep_mono (hp4.trans hp5') hrep2
    cases q
    · exact specR_ifI _ 1 (by simp [sev, Env.get, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => specR_hangI) (fun h => absurd h (by decide))
    refine specR_ifI _ 0 (by simp [sev, Env.get, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun h => absurd rfl h) (fun _ => ?_)
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc]
    refine specR_closedPI (H := H5) ieBd bd (by decide) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir] <;> rfl) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir] <;> rfl) (fun wB wd => ?_) (fun wB wd => ?_)
    · refine specR_assignI ieX (vv ieBd) (Enc.idxW bd) (by decide) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) ?_
      simp only [↓reduceIte, pure_bind]
      unfold insK
      exact specR_ieInsI hok hc H0 t eid heid bd c2 cp2 mp2 ⟨by decide, by decide⟩ (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir])
        hrep5 h05
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc]
      refine specR_irrCI ra hok hc ieAc (vv ieA2) a vs ov (by decide) (blkAt_mono hb (hp13.trans (hp4.trans hp5')))
        hsz (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (fun ac s6 => ?_)
      refine ILP.callE_spec (C := ctxH C H5) ieX ExI.fInst1F [pFu, pH, ExI.pV, ExI.pD]
        [.const (BitVec.ofNat 64 coreWalkFuel), vv ieBd, vv ieAc, .const 0] (ExI.fastBody C)
        [BitVec.ofNat 64 coreWalkFuel, Enc.idxW bd, Enc.idxW ac, BitVec.ofNat 64 0] (by decide) rfl (by decide) hc.I
        ⟨rfl, (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]), (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]), rfl, trivial⟩
        (ExI.fast_spec ra (ctxH C H5) (ctxOK_H hok H5) (ExIS.codes_H C H5 hc.I') s6 coreWalkFuel bd ac 0
          CV.coreWalkFuel_lt (by decide)) (fun res s7 => ?_)
      rw [pure_bind]
      unfold insK
      exact specR_ieInsI hok hc H0 t eid heid res c2 cp2 mp2 ⟨by decide, by decide⟩ (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir])
        hrep5 h05
  by_cases hsb : spineNoBVar s3.store coreWalkFuel a = true
  · refine specR_ifI _ 1 (by simp [sev, Env.get, hsb, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    rw [if_pos hsb, pure_bind]
    refine specR_assignI ieAk (vv ieA2) (Enc.idxW a) (by decide) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) ?_
    exact hKk a s3 H3 (List.prefix_refl _)
  · refine specR_ifI _ 0 (by simp [sev, Env.get, hsb, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [if_neg hsb]
    refine specR_irrCI ra hok hc ieAk (vv ieA2) a vs ov (by decide) (blkAt_mono hb hp13) hsz (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hE.f, hE.k, hE.d, hE.t, hE.v, hE.e, hE.c, hE.m, hE.n, hE.l, hE.fle, hE.dir])
      (fun ak s4 => ?_)
    exact hKk ak s4 H3 (List.prefix_refl _)

end


theorem odRep_H {C : Ctx} {H H' : List (BitVec 64)} {p : BitVec 64} {m : Std.HashMap EIdx Nat}
    (h : OdRep (ctxH C H') H p m) : OdRep C H p m :=
  let ⟨f, h1, h2, h3⟩ := h; ⟨f, ptw_H h1, h2, h3⟩

theorem odRep_toH {C : Ctx} {H H' : List (BitVec 64)} {p : BitVec 64} {m : Std.HashMap EIdx Nat}
    (h : OdRep C H p m) : OdRep (ctxH C H') H p m :=
  let ⟨f, h1, h2, h3⟩ := h; ⟨f, ptw_toH h1, h2, h3⟩

theorem odCodes_H {C : Ctx} (h : OdCodes C) (H : List (BitVec 64)) : OdCodes (ctxH C H) :=
  ⟨h.ml, h.ptl, h.pti, h.self⟩

section
variable {σ : Type}

theorem iea_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : IeCodes C)
    {mode : ConLeche.CheckMode} {kn : Nat} {daPs : List MlS} {daB : ProgHOL 64}
    (hK : IeKnot (σ := σ) mode kn C daPs daB) (hkn : kn < 2 ^ 64) :
    ∀ n, n < 2 ^ 64 → IeRec (σ := σ) mode kn C n := by
  intro n
  induction n with
  | zero =>
    intro _ d t vs eid c H s ov cp mp hp hb hsz heid hd hrep
    refine specR_prologue (postIE_locals _ _) (iea_none _ _) ?_
    unfold ieaCore
    exact specR_ifI _ 1 (by simp +decide [sev, Env.get, ieaParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
  | succ n ih =>
  intro hn d t vs eid c H s ov cp mp hp hb hsz heid hd hrep
  have ih' := ih (by omega)
  refine specR_prologue (postIE_locals _ _) (iea_none _ _) ?_
  unfold ieaCore
  rw [inferEnvA]
  have hne := ofNat_succ_ne n (by omega)
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ieaParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
    (fun h => absurd rfl h) (fun _ => ?_)
  refine UD.specR_heapLoadI' (C := ctxH C H) ieL (vv ieV) ov (BitVec.ofNat 64 vs.size) (by show H[ov]? = _; simpa using hb.1)
    (by decide) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv] <;> rfl) ?_
  have hsz64 : vs.size < 2 ^ 64 := by omega
  by_cases hv0 : vs.size = 0
  · refine specR_ifI _ 1 (by simp [sev, Env.get, hv0, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
      (fun h => absurd h (by decide))
    rw [if_pos (by simp [hv0])]
    refine specR_ieKI hc.i hK.i ieX (vv kD) (vv ieT) d t (by decide) hp hd (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv])
      (fun a s1 H1 hp1 => ?_)
    exact specR_ieRetI hok H (vv ieX) (vv ieaC) (vv ieM) (vv ieN) a c cp mp (by decide) (fun _ => by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv])
      (fun _ => by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv]) (fun _ => by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv]) (fun _ => by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv]) (ieRep_mono hp1 hrep) hp1
  refine specR_ifI _ 0 (by simp [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact fun h => hv0 (ofNat_inj62 (b := 0) (by omega) (by decide) h)) (fun h => absurd rfl h) (fun _ => ?_)
  rw [if_neg (by simpa using hv0)]
  refine specR_closedPI (H := H) ieT t (by decide) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv] <;> rfl) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv] <;> rfl)
    (fun wB wd => ?_) (fun wB wd => ?_)
  · simp only [↓reduceIte]
    refine specR_ieKI hc.i hK.i ieX (vv kD) (vv ieT) d t (by decide) hp hd (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv])
      (fun a s1 H1 hp1 => ?_)
    exact specR_ieRetI hok H (vv ieX) (vv ieaC) (vv ieM) (vv ieN) a c cp mp (by decide) (fun _ => by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv])
      (fun _ => by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv]) (fun _ => by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv]) (fun _ => by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv]) (ieRep_mono hp1 hrep) hp1
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine specR_callNIA (C := ctxH C H) ieO fOd odParams [.const (BitVec.ofNat 64 coreWalkFuel), vv ieT, vv ieM]
    (odBody C) [BitVec.ofNat 64 coreWalkFuel, Enc.idxW t, mp] (by decide) rfl (by decide) hc.od.self
    ⟨rfl, by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], trivial⟩
    (PostOd (ctxH C H) s)
    (fun km w s' H' => s' = s ∧ H <+: H' ∧ ∃ o pm, w = cellA C o ∧ H'[o]? = some (BitVec.ofNat 64 km.1) ∧
      H'[o + 1]? = some pm ∧ OdRep C H' pm km.2 ∧ km.1 ≤ 129)
    (fun km w s' st ⟨h1, H', o, pm', hp', hw, h0, h1', hrep', hle, hsr⟩ =>
      ⟨H', ⟨h1, hp', o, pm', hw, h0, h1', odRep_H hrep', hle⟩, by subst h1; exact hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu odParams _ rfl hlk)
      (od_spec (ctxH C H) (ctxOK_H hok H) (odCodes_H hc.od H) coreWalkFuel CV.coreWalkFuel_lt t c.depth H s mp
        (List.prefix_refl _) (odRep_toH hrep.2.1)))
    (fun km w s' H' ⟨hs', hp', o, pm', hw, h0, h1', hrep', hle⟩ => ?_)
  subst s' hw
  obtain ⟨km1, dm⟩ := km
  dsimp only at h0 h1' hrep' hle ⊢
  have hp'' : H <+: H' := hp'
  refine UD.specR_heapLoadI' (C := ctxH C H') ieK (vv ieO) o _ h0 (by decide) (by simp [Env.get]; rfl) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H') ieM1 (offE (vv ieO) 1) (o + 1) pm' h1' (by decide)
    (sev_offE C o 1 (by simp +decide [sev, Env.get])) ?_
  have hrepD : IeRep C H' cp pm' { c with depth := dm } := ieRep_depth (ieRep_mono hp'' hrep) hrep'
  have hbD := blkAt_mono hb hp''
  by_cases g : km1 ≤ ienvDepthMax
  · refine specR_ifI _ 1 (by simp +decide [sev, Env.get]; rw [ie_ltw _ _ (by omega) (by decide)]; simpa using
      (show km1 < 129 from Nat.lt_succ_of_le g)) (fun _ => ?_) (fun h => absurd h (by decide))
    rw [if_pos g]
    refine specR_irrCI ra hok hc ieCt (vv ieT) t vs ov (by decide) hbD hsz (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv] <;> rfl) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv])
      (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv]) (fun ct s1 => ?_)
    refine specR_ieKI hc.i hK.i ieX (vv kD) (vv ieCt) d ct (by decide) (hp.trans hp'') hd (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv])
      (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv]) (fun a s2 H2 hp2 => ?_)
    exact specR_ieRetI hok H (vv ieX) (vv ieaC) (vv ieM1) (vv ieN) a { c with depth := dm } cp pm' (by decide)
      (fun _ => by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv]) (fun _ => by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv]) (fun _ => by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv]) (fun _ => by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv]) (ieRep_mono hp2 hrepD) (hp''.trans hp2)
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get]; rw [ie_ltw _ _ (by omega) (by decide)]; simp; have : ¬ km1 ≤ 128 := g; omega)
    (fun h => absurd rfl h) (fun _ => ?_)
  rw [if_neg g]
  obtain ⟨⟨f, hpt, hfe⟩, _, hnx⟩ := hrepD
  refine specR_callPure (C := ctxH C H') ieQ fPtl ptlParams
    [vv ieaC, vv ieT, vv ieE, hashE (vv ieT) (vv ieE), .const (BitVec.ofNat 64 ptDepth)] ptlBody
    [cp, Enc.idxW t, BitVec.ofNat 64 eid, hmHash (Enc.idxW t) (BitVec.ofNat 64 eid) >>> (2 * 0),
      BitVec.ofNat 64 ptDepth] (f (Enc.idxW t, BitVec.ofNat 64 eid))
    (by decide) rfl (by decide) hc.od.ptl
    ⟨by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv],
      by show sev _ _ = _; rw [sev_hashE (a := Enc.idxW t) (b := BitVec.ofNat 64 eid) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv])]; simp,
      rfl, trivial⟩
    (PostWVW (ctxH C H') s) (fun o w s' H'' => w = optWG id o ∧ H'' = H')
    (fun o w s' st ⟨h1, h2, h3⟩ => ⟨H', List.prefix_refl _, ⟨h2, rfl⟩, by subst h1; exact h3⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ptlParams _ rfl hlk)
      (ptl_spec C hok hc.od.ml hc.od.ptl (Enc.idxW t) (BitVec.ofNat 64 eid) ptDepth 0 H' cp f s (by decide) hpt))
    (fun w H'' _ ⟨hw, hH''⟩ => ?_)
  subst hw; subst H''
  rw [hfe t eid heid]
  dsimp only
  cases hlk : c.cache[(t, eid)]? with
  | some x =>
    refine specR_ifI _ 1 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact idxW_add_one_ne x)
      (fun _ => ?_) (fun h => absurd h (by decide))
    exact specR_ieRetI hok H (.op .sub [vv ieQ, .const 1]) (vv ieaC) (vv ieM1) (vv ieN) x { c with depth := dm } cp pm'
      (by decide) (fun _ => by simp +decide [sev, Env.get, optWG]; exact BitVec.add_sub_cancel _ _) (fun _ => by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv])
      (fun _ => by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv]) (fun _ => by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv]) ⟨⟨f, hpt, hfe⟩, hrep', hnx⟩ hp''
  | none =>
  refine specR_ifI _ 0 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h)
    (fun _ => ?_)
  have hrepD : IeRep C H' cp pm' { c with depth := dm } := ⟨⟨f, hpt, hfe⟩, hrep', hnx⟩
  refine specR_congr (m' := inferEnvStep (knot mode C kn) (inferEnvA (knot mode C kn) n) d t vs eid
    { c with depth := dm } >>= insK t eid) rfl ?_
  unfold ieStep
  refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv] <;> rfl) ?_
  refine specR_assignI lDh (vv ieT) (Enc.idxW t) (by decide) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv]) ?_
  refine specR_viewP (C := ctxH C H') t (by simp) (by simp +decide [Env.get] <;> rfl) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv] <;> rfl) (by decide)
    (fun v P hv htn hsh => ?_)
  unfold inferEnvStep
  simp only [bind_assoc]
  refine specR_congr (view_bind_eq t v _ s hv) ?_
  rcases v with i | ⟨idx, ty⟩ | u | ⟨cn, cus⟩ | ⟨fx, ax⟩ | ⟨ty, b⟩ | ⟨ty, b⟩ | ⟨ty, vl, b⟩ | l | ⟨pn, pi, sub⟩
  · refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    try dsimp only
    exact specR_ieOtherI (n := n) ra hok hc hK.i d t vs ov eid cp pm' { c with depth := dm } (hp.trans hp'') hp'' hbD hsz heid hd hrepD ⟨by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv] <;> rfl, by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv] <;> rfl, by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv] <;> rfl⟩
  · refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    try dsimp only
    exact specR_ieOtherI (n := n) ra hok hc hK.i d t vs ov eid cp pm' { c with depth := dm } (hp.trans hp'') hp'' hbD hsz heid hd hrepD ⟨by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv] <;> rfl, by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv] <;> rfl, by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv] <;> rfl⟩
  · refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    try dsimp only
    exact specR_ieOtherI (n := n) ra hok hc hK.i d t vs ov eid cp pm' { c with depth := dm } (hp.trans hp'') hp'' hbD hsz heid hd hrepD ⟨by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv] <;> rfl, by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv] <;> rfl, by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv] <;> rfl⟩
  · refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    try dsimp only
    exact specR_ieOtherI (n := n) ra hok hc hK.i d t vs ov eid cp pm' { c with depth := dm } (hp.trans hp'') hp'' hbD hsz heid hd hrepD ⟨by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv] <;> rfl, by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv] <;> rfl, by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv] <;> rfl⟩
  · refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
    try dsimp only
    exact specR_ieAppI ra hok hc hK ih' d t vs ov eid cp pm' { c with depth := dm } (hp.trans hp'') hp'' hbD hsz heid hd hrepD ⟨by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv] <;> rfl, by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv] <;> rfl, by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv] <;> rfl⟩ fx ax P (by simp [Env.get])
      (by simpa [encEView, Enc.encApp] using wordsAt_get P [Enc.idxW fx, Enc.idxW ax] 0 (by simp) [])
      (by simpa [encEView, Enc.encApp] using wordsAt_get P [Enc.idxW fx, Enc.idxW ax] 1 (by simp) [])
  · refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
    try dsimp only
    exact specR_ieLamI ra hok hc hK ih' d t vs ov eid cp pm' { c with depth := dm } (hp.trans hp'') hp'' hbD hsz heid hd hrepD ⟨by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv] <;> rfl, by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv] <;> rfl, by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv] <;> rfl⟩ ty b P (by simp [Env.get])
      (by simpa [encEView, Enc.encBind] using wordsAt_get P [Enc.idxW ty, Enc.idxW b] 0 (by simp) [])
      (by simpa [encEView, Enc.encBind] using wordsAt_get P [Enc.idxW ty, Enc.idxW b] 1 (by simp) [])
  · refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    try dsimp only
    exact specR_ieOtherI (n := n) ra hok hc hK.i d t vs ov eid cp pm' { c with depth := dm } (hp.trans hp'') hp'' hbD hsz heid hd hrepD ⟨by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv] <;> rfl, by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv] <;> rfl, by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv] <;> rfl⟩
  · refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
    try dsimp only
    exact specR_ieLetI ra hok hc hK ih' d t vs ov eid cp pm' { c with depth := dm } (hp.trans hp'') hp'' hbD hsz heid hd hrepD ⟨by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv] <;> rfl, by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv] <;> rfl, by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv] <;> rfl⟩ ty vl b P (by simp [Env.get])
      (by simpa [encEView, Enc.encLet] using wordsAt_get P [Enc.idxW ty, Enc.idxW vl, Enc.idxW b] 0 (by simp) [])
      (by simpa [encEView, Enc.encLet] using wordsAt_get P [Enc.idxW ty, Enc.idxW vl, Enc.idxW b] 1 (by simp) [])
      (by simpa [encEView, Enc.encLet] using wordsAt_get P [Enc.idxW ty, Enc.idxW vl, Enc.idxW b] 2 (by simp) [])
  · refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    try dsimp only
    exact specR_ieOtherI (n := n) ra hok hc hK.i d t vs ov eid cp pm' { c with depth := dm } (hp.trans hp'') hp'' hbD hsz heid hd hrepD ⟨by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv] <;> rfl, by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv] <;> rfl, by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv] <;> rfl⟩
  · refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    try dsimp only
    exact specR_ieOtherI (n := n) ra hok hc hK.i d t vs ov eid cp pm' { c with depth := dm } (hp.trans hp'') hp'' hbD hsz heid hd hrepD ⟨by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv] <;> rfl, by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv] <;> rfl, by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ieaParams, ctxEnv] <;> rfl⟩

end


/-! ## Entry wrappers -/

def fIEW := ofString "inferEnvW"
def fIE1 := ofString "inferEnv1"
def iewParams : List MlS := [kFu, kD, ieT, ieV]
def iewLocals : List MlS := [ieR, ieX]

/-- `(inferEnvA r coreWalkFuel d t vs 0 {}).1`, the block `vs` given. -/
def iewBody : ProgHOL 64 := prologue iewLocals
  (.seq (.call (some (some (.local, ieR), none)) fIE [.const (BitVec.ofNat 64 coreWalkFuel), vv kFu, vv kD, vv ieT,
      vv ieV, .const 0, .const 0, .const 0, .const 1])
  (.seq (.assign .local ieX (.load .one (vv ieR))) (.return (vv ieX))))

def ie1Params : List MlS := [kFu, kD, ieT, ieA1]
def ie1Locals : List MlS := [ieW, ieR]

/-- `(inferEnvA r coreWalkFuel d t #[a] 0 {}).1`. -/
def ie1Body (C : Ctx) : ProgHOL 64 := prologue ie1Locals
  (allocP C ieW (.const 16) (.seq (.store (vv ieW) (.const 1)) (.seq (.store (offE (vv ieW) 1) (vv ieA1))
  (.seq (.call (some (some (.local, ieR), none)) fIEW [vv kFu, vv kD, vv ieT, vv ieW]) (.return (vv ieR))))))

structure IewCodes (C : Ctx) : Prop where
  ie : IeCodes C
  w : C.code.lookup fIEW = some (iewParams.map (fun p => (p, ShapeHOL.one)), iewBody, .one)
  one : C.code.lookup fIE1 = some (ie1Params.map (fun p => (p, ShapeHOL.one)), ie1Body C, .one)

section
variable {σ : Type}

/-- The pair's first component as the answer word. -/
def PostKP (C : Ctx) (r : EIdx × IEnvCall) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H', C.H <+: H' ∧ w = Enc.idxW r.1 ∧ SR (ctxH C H') s' st

theorem postKP_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostKP C a w s' st → PostKP C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', hp, hw, hsr⟩ => ⟨H', hp, hw, sr_of_eq hsr rfl rfl rfl rfl⟩

theorem iew_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ iewLocals → (ctxEnv C ++ iewParams.zip vals).get x = none :=
  Knot.params_none C iewLocals iewParams vals (by decide) (by decide)

theorem ie1_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ ie1Locals → (ctxEnv C ++ ie1Params.zip vals).get x = none :=
  Knot.params_none C ie1Locals ie1Params vals (by decide) (by decide)

theorem iew_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : IeCodes C)
    {mode : ConLeche.CheckMode} {kn : Nat} {daPs : List MlS} {daB : ProgHOL 64}
    (hK : IeKnot (σ := σ) mode kn C daPs daB) (hkn : kn < 2 ^ 64)
    (d : Nat) (t : EIdx) (vs : Array EIdx) (ov : Nat) (H : List (BitVec 64)) (s : AState) (hp : C.H <+: H)
    (hb : BlkAt H ov (vs.toList.map Enc.idxW)) (hsz : vs.size < 2 ^ 58) (hd : d < 2 ^ 63) :
    SpecR (σ := σ) (Pre (ctxH C H) s (iewParams.zip [BitVec.ofNat 64 kn, BitVec.ofNat 64 d, Enc.idxW t, cellA C ov]))
      iewBody s (inferEnvA (knot mode C kn) coreWalkFuel d t vs 0 {}) (PostKP (ctxH C H)) := by
  refine specR_prologue (postKP_locals _) (iew_none _ _) ?_
  refine specR_congr (m' := inferEnvA (knot mode C kn) coreWalkFuel d t vs 0 {} >>= fun p => pure p) (by simp) ?_
  refine specR_callNIA (C := ctxH C H) ieR fIE ieaParams [.const (BitVec.ofNat 64 coreWalkFuel), vv kFu, vv kD, vv ieT,
      vv ieV, .const 0, .const 0, .const 0, .const 1] (ieaBody C)
    [BitVec.ofNat 64 coreWalkFuel, BitVec.ofNat 64 kn, BitVec.ofNat 64 d, Enc.idxW t, cellA C ov, BitVec.ofNat 64 0,
      0, 0, BitVec.ofNat 64 ({} : IEnvCall).next] (by decide) rfl (by decide) hc.self
    ⟨rfl, by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, iewParams, ie1Params, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, iewParams, ie1Params, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, iewParams, ie1Params, ctxEnv], by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, iewParams, ie1Params, ctxEnv] <;> rfl, rfl, rfl, rfl, rfl, trivial⟩
    (PostIE C H) (fun r w s' H' => H <+: H' ∧ ∃ o, w = cellA C o ∧ H'[o]? = some (Enc.idxW r.1))
    (fun r w s' st ⟨H', o, cp', mp', hp', hw, h0, _, _, _, _, hsr⟩ => ⟨H', ⟨hp', o, hw, h0⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ieaParams _ rfl hlk)
      (iea_spec ra C hok hc hK hkn coreWalkFuel CV.coreWalkFuel_lt d t vs 0 {} H s ov 0 0 hp hb hsz (by decide) hd
        (ieRep_empty C H)))
    (fun r w s' H' ⟨hp', o, hw, h0⟩ => ?_)
  subst hw
  refine UD.specR_heapLoadI' (C := ctxH C H') ieX (vv ieR) o _ h0 (by decide) (by simp [Env.get]; rfl) ?_
  exact specR_returnI _ (Enc.idxW r.1) (by simp +decide [Env.get])
    (fun t ht => ⟨H', hp', rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

/-- `iew_spec` as a callee, its answer `r.1`. -/
theorem specR_iewI {β : Type} (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : IeCodes C)
    (hcw : C.code.lookup fIEW = some (iewParams.map (fun p => (p, ShapeHOL.one)), iewBody, .one))
    {mode : ConLeche.CheckMode} {kn : Nat} {daPs : List MlS} {daB : ProgHOL 64}
    (hK : IeKnot (σ := σ) mode kn C daPs daB) (hkn : kn < 2 ^ 64)
    {H : List (BitVec 64)} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {k : EIdx × IEnvCall → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (x : MlS) (eK eD eT eV : ExpHOL 64) (d : Nat) (t : EIdx) (vs : Array EIdx) (ov : Nat) (hx : x ∈ D)
    (hp : C.H <+: H) (hb : BlkAt H ov (vs.toList.map Enc.idxW)) (hsz : vs.size < 2 ^ 58) (hd : d < 2 ^ 63)
    (heK : sev Γ eK = some (BitVec.ofNat 64 kn)) (heD : sev Γ eD = some (BitVec.ofNat 64 d))
    (heT : sev Γ eT = some (Enc.idxW t)) (heV : sev Γ eV = some (cellA C ov))
    (hk : ∀ (r : EIdx × IEnvCall) s' H', H <+: H' →
      SpecR (Inv (ctxH C H') s' ((x, Enc.idxW r.1) :: Γ) [] D) rest s' (k r) R) :
    SpecR (Inv (ctxH C H) s Γ M D) (.seq (.call (some (some (.local, x), none)) fIEW [eK, eD, eT, eV]) rest) s
      (inferEnvA (knot mode C kn) coreWalkFuel d t vs 0 {} >>= k) R :=
  specR_callNIH (C := ctxH C H) x fIEW iewParams [eK, eD, eT, eV] iewBody
    [BitVec.ofNat 64 kn, BitVec.ofNat 64 d, Enc.idxW t, cellA C ov] (by decide) rfl hx hcw
    ⟨heK, heD, heT, heV, trivial⟩ (PostKP (ctxH C H)) (fun r w _ _ => w = Enc.idxW r.1)
    (fun r w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu iewParams _ rfl hlk)
      (iew_spec ra C hok hc hK hkn d t vs ov H s hp hb hsz hd))
    (fun r w s' H' hp' hw => by subst hw; exact hk r s' H' hp')

theorem ie1_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : IewCodes C)
    {mode : ConLeche.CheckMode} {kn : Nat} {daPs : List MlS} {daB : ProgHOL 64}
    (hK : IeKnot (σ := σ) mode kn C daPs daB) (hkn : kn < 2 ^ 64)
    (d : Nat) (t a : EIdx) (H : List (BitVec 64)) (s : AState) (hp : C.H <+: H) (hd : d < 2 ^ 63) :
    SpecR (σ := σ) (Pre (ctxH C H) s (ie1Params.zip [BitVec.ofNat 64 kn, BitVec.ofNat 64 d, Enc.idxW t, Enc.idxW a]))
      (ie1Body C) s (inferEnvA (knot mode C kn) coreWalkFuel d t #[a] 0 {} >>= fun p => pure p.1)
      (PostK (ctxH C H)) := by
  refine specR_prologue (postK_locals _) (ie1_none _ _) ?_
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
  have hlay := hok.heapLay
  refine specR_allocI (C := ctxH C H) ieW (.const 16) 2 (by omega) (by decide) (fun _ => rfl)
    (fun H1 ws hp1 hws hroom => ?_)
  have hp1' : H <+: H1 := hp1
  have hL := hp1'.length_le
  change SpecR (Inv (ctxH C (H1 ++ ws)) s ((ieW, cellA C H1.length) :: _) _ _) _ _ _ _
  refine specR_heapStoreI (ctxOK_H hok _) (vv ieW) (.const 1) H1.length (by show _ < (H1 ++ ws).length; simp; omega)
    1 (by simp <;> rfl) rfl ?_
  refine specR_heapStoreI (ctxOK_H hok _) (offE (vv ieW) 1) (vv ieA1) (H1.length + 1)
    (by show _ < ((H1 ++ ws).set _ _).length; simp; omega) (Enc.idxW a)
    (sev_offE C _ 1 (by simp [sev, Env.get])) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, iewParams, ie1Params, ctxEnv]) ?_
  have hpre : H <+: ((H1 ++ ws).set H1.length 1).set (H1.length + 1) (Enc.idxW a) :=
    prefix_set_ge (prefix_set_ge (hp1'.trans (List.prefix_append _ _)) _ (by omega) _) _ (by omega) _
  have hblk : BlkAt (((H1 ++ ws).set H1.length 1).set (H1.length + 1) (Enc.idxW a)) H1.length
      ((#[a] : Array EIdx).toList.map Enc.idxW) := by
    refine ⟨by simp [List.getElem?_set, hws], fun i hi => ?_⟩
    simp at hi; subst hi; simp [List.getElem?_set, hws]
  refine specR_iewI ra hok hc.ie hc.w hK hkn ieR (vv kFu) (vv kD) (vv ieT) (vv ieW) d t #[a] H1.length (by decide)
    (hp.trans hpre) hblk (by simp) hd (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, iewParams, ie1Params, ctxEnv]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, iewParams, ie1Params, ctxEnv]) (by simp +decide [sev, offE, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, iewParams, ie1Params, ctxEnv]) (by simp [sev, Env.get]) (fun r s' H' hp' => ?_)
  exact specR_returnI _ (Enc.idxW r.1) (by simp +decide [Env.get])
    (fun t ht => ⟨H', hpre.trans hp', rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.WC
