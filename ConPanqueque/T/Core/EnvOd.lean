import ConPanqueque.T.Core.Wscoped
import ConPanqueque.T.Core.PTrie
import ConPanqueque.T.Ex.BvarBound
import ConPanqueque.T.OCacheOps
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# `ienvOdGo`: the open part's depth, memoized on the handle

The env walk's steering function (`Arena/Core.lean`): `0` for a closed term, else one more than the deepest
child, capped at `ienvDepthMax + 1 = 129`. The memo is the state's open-depth memo `odC`, the `EIdx → Nat`
memo region `.n .od`, kept for the whole declaration (`bvarBoundGo`'s shape, `Ex/BvarBound.lean`): a hit
answers, a miss walks the children and records `min (k + 1) 129`. The answer is a word.
-/

namespace ConPanqueque.T.WC

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Big
open ConPanqueque.V.Enc
open ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExL ConPanqueque.T.ExF ConPanqueque.T.ExB

def fOd := ofString "ienvOdGo"
def odParams : List MlS := [pFu, pH]

/-- The levels of the env walk's result-cache trie (`EnvInfer.lean`). -/
def ptDepth : Nat := 10

def odCallP (x arg : MlS) : ProgHOL 64 :=
  .call (some (some (.local, x), none)) fOd [.op .sub [vv pFu, .const 1], vv arg]

/-- The cache probe: a hit (`x = value + 1`) answers, a miss runs `miss`. -/
def odProbedP (g : VGeo) (miss : ProgHOL 64) : ProgHOL 64 :=
  ocGetP g lX (vv pH) (.ite (vv lX) (.return (.op .sub [vv lX, .const 1])) miss)

/-- Record `w` under `h` in the cache and return it. -/
def odSetRetP (g : VGeo) : ProgHOL 64 :=
  ocSetP g lX (vv pH) (vv lW) (.return (vv lW))

/-- `w := min (y + 1) 129`; record it under `h` and return it. -/
def odInsP (G : VGeo) : ProgHOL 64 :=
  .seq (.assign .local lW (.op .add [vv lY, .const 1]))
    (.ite (.cmp .lower (.const 129) (vv lW)) (.seq (.assign .local lW (.const 129)) (odSetRetP G)) (odSetRetP G))

/-- `y := max y z`, then the insert. -/
def odMaxP (G : VGeo) : ProgHOL 64 :=
  .seq (.assign .local lW (vv lY)) (maxW lZ (.seq (.assign .local lY (vv lW)) (odInsP G)))

/-- Two children at `a1`, `a2`: the second is skipped once the first is past `128`. -/
def odArm2P (G : VGeo) : ProgHOL 64 :=
  .seq (odCallP lY lA1)
    (.ite (.cmp .lower (.const 128) (vv lY)) (odInsP G) (.seq (odCallP lZ lA2) (odMaxP G)))

def odArm3P (G : VGeo) : ProgHOL 64 :=
  .seq (odCallP lY lA1)
    (.ite (.cmp .lower (.const 128) (vv lY)) (odInsP G)
      (.seq (odCallP lZ lA2) (.seq (.assign .local lW (vv lY)) (maxW lZ (.seq (.assign .local lY (vv lW))
        (.ite (.cmp .lower (.const 128) (vv lY)) (odInsP G) (.seq (odCallP lZ lA3) (odMaxP G))))))))

def odLoad2 (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local lA1 (.load .one (.op .add [vv lRp, .const 0])))
    (.seq (.assign .local lA2 (.load .one (.op .add [vv lRp, .const 8]))) rest)

def odCoreP (G : VGeo) : ProgHOL 64 :=
  .ite (.cmp .equal (vv pFu) (.const 0)) (.return (.const 129))
   (.seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv pH)) (.seq (storeDerived 9 10)
   (.seq (.assign .local lB (bvarFieldE (vv lDo1)))
   (.ite (.op .and [.cmp .lower (vv lB) (.const 32767), .cmp .notLower (.const 0) (vv lB)]) (.return (.const 0))
   (odProbedP G (.seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv pH)) (.seq eViewP
     (.ite (tagEq 4) (odLoad2 (odArm2P G))
      (.ite (tagEq 5) (odLoad2 (odArm2P G))
       (.ite (tagEq 6) (odLoad2 (odArm2P G))
        (.ite (tagEq 7) (odLoad2 (.seq (.assign .local lA3 (.load .one (.op .add [vv lRp, .const 16]))) (odArm3P G)))
         (.ite (tagEq 9) (.seq (.assign .local lA1 (.load .one (.op .add [vv lRp, .const 8])))
             (.seq (odCallP lY lA1) (odInsP G)))
          (.seq (.assign .local lY (.const 0)) (odInsP G))))))))))))))))

def odBody (C : Ctx) : ProgHOL 64 := prologue inst1Locals (odCoreP (C.mg (.n .od)))

theorem odGet_run (k : EIdx) (s : AState) : odGet k s = .ok ((memoSelN .od s.memos)[k]?, s) := rfl
theorem odSet_run (k : EIdx) (r : Nat) (s : AState) :
    odSet k r s = .ok ((), { s with memos := memoUpdN .od s.memos (odCacheIns (memoSelN .od s.memos) k r) }) := rfl

structure OdCodes (C : Ctx) : Prop where
  ml : C.code.lookup fMl = some (mlParams.map (fun p => (p, ShapeHOL.one)), mlBody, .one)
  ptl : C.code.lookup fPtl = some (ptlParams.map (fun p => (p, ShapeHOL.one)), ptlBody, .one)
  pti : C.code.lookup fPti = some (ptiParams.map (fun p => (p, ShapeHOL.one)), ptiBody C, .one)
  self : C.code.lookup fOd = some (odParams.map (fun p => (p, ShapeHOL.one)), odBody C, .one)
  memoGet : C.code.lookup fMemoGet = some ([(pG, .one), (pLen, .one)], memoGetBody, .one)
  memoProbe : C.code.lookup fMemoProbe = some ([(pG, .one), (pLen, .one)], memoProbeBody, .one)
  memoSet : C.code.lookup fMemoSet = some ([(pG, .one), (pLen, .one), (pVal, .one)], memoSetBody, .one)
  memoIns : C.code.lookup fMemoIns = some ([(pG, .one), (pLen, .one), (pVal, .one)], memoInsBody, .one)

/-- The insert at the end of a miss. -/
def odFin (h : EIdx) (k : Nat) : AM Nat := do
  odSet h (min (k + 1) (ienvDepthMax + 1))
  pure (min (k + 1) (ienvDepthMax + 1))

section
variable {σ : Type}

def OdRec (C : Ctx) (n : Nat) : Prop :=
  ∀ (h : EIdx) (s : AState),
    SpecR (Pre (σ := σ) C s [(pFu, BitVec.ofNat 64 n), (pH, Enc.idxW h)]) (odBody C) s (ienvOdGo n h)
      (ExF.PostN C)

theorem odCall_spec {β : Type} (C : Ctx) (hc : OdCodes C)
    (n : Nat) (ih : OdRec (σ := σ) C n) {s : AState} {Γ : Env} {M : Mem} {rest : ProgHOL 64} {k : Nat → AM β}
    {R : β → BitVec 64 → AState → PState σ → Prop} (x arg : MlS) (h : EIdx) (hx : x ∈ DI)
    (hfu : Γ.get pFu = some (BitVec.ofNat 64 (n + 1))) (harg : Γ.get arg = some (Enc.idxW h))
    (hk : ∀ a s', a < 2 ^ 63 → SpecR (Inv C s' ((x, natW a) :: Γ) [] DI) rest s' (k a) R) :
    SpecR (Inv C s Γ M DI) (.seq (odCallP x arg) rest) s (ienvOdGo n h >>= k) R := by
  refine specR_call2IM x fOd pFu pH (by decide) _ _ (odBody C) (BitVec.ofNat 64 (n + 1) - 1) (Enc.idxW h) hx hc.self
    (by simp [sev, hfu]) (by simp [harg]) (ExF.PostN C) (fun _ _ _ _ hp => hp.2.2)
    (fun u hu _ h1 h2 w hw => by
      subst hw
      exact ih h s _ ⟨hu, fun y z hy => by
        simp only [Env.get] at hy
        split at hy
        · rename_i e; subst e; simp at hy; subst hy; rw [h1, ofNat_succ_sub_one]
        · split at hy
          · rename_i e; subst e; simp at hy; subst hy; exact h2
          · simp at hy⟩)
    (fun a w s' st hp => by obtain ⟨rfl, ha, _⟩ := hp; exact hk a s' ha)

/-- The memo probe: a hit answers, a miss runs `miss`. -/
theorem odProbe_spec {C : Ctx} (_hok : CtxOK C) (_hc : OdCodes C) {s : AState} {Γ : Env}
    {M : Mem} (h : EIdx) (miss : ProgHOL 64) (m : AM Nat)
    (hh : Γ.get pH = some (Enc.idxW h)) (_hkb : Γ.get lKb = some C.KB)
    (hmiss : SpecR (Inv (σ := σ) C s ((lX, 0) :: Γ) [] DI) miss s m (ExF.PostN C)) :
    SpecR (Inv (σ := σ) C s Γ M DI) (odProbedP (C.mg (.n .od)) miss) s
      (do match ← odGet h with | some r => pure r | none => m) (ExF.PostN C) := by
  unfold odProbedP
  refine specR_ocGetI lX pH (by decide) h (by decide) hh (fun r hr => ?_)
  cases r with
  | some w =>
    have hw := hr w rfl
    refine specR_ifI (vv lX) (natW w + 1) (by simp [optWG]) (fun _ => ?_)
      (fun e => absurd e (natW_add_one_ne w hw))
    exact specR_returnI (.op .sub [vv lX, .const 1]) (natW w) (by simp [sev, optWG, BitVec.add_sub_cancel])
      (fun t ht => ⟨rfl, hw, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | none =>
    exact specR_ifI (vv lX) 0 (by simp [optWG]) (fun hw => absurd rfl hw) (fun _ => hmiss)

theorem odSetRet_spec {C : Ctx} (hok : CtxOK C) (_hc : OdCodes C) {s : AState} {Γ : Env}
    {M : Mem} (h : EIdx) (r : Nat) (hr : r < 2 ^ 63)
    (hh : Γ.get pH = some (Enc.idxW h)) (_hkb : Γ.get lKb = some C.KB) (hw : Γ.get lW = some (natW r)) :
    SpecR (Inv (σ := σ) C s Γ M DI) (odSetRetP (C.mg (.n .od))) s (do odSet h r; pure r) (ExF.PostN C) := by
  unfold odSetRetP
  refine specR_ocSetI hok lX pH lW (by decide) (by decide) h r hr (by decide) hh hw ?_
  exact specR_returnI (vv lW) (natW r) (by simp +decide [Env.get, hw])
    (fun t ht => ⟨rfl, hr, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

theorem od_ltw128 (k : Nat) (hk : k < 2 ^ 63) :
    Flapjack.Compiler.Encoders.Asm.wordCmpHOL .lower (BitVec.ofNat 64 128) (natW k) = decide (128 < k) := by
  simp only [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, natW]
  exact decide_eq_decide.mpr (word_lt_iff 128 k (by omega) (by omega))

theorem odIns_spec {C : Ctx} (hok : CtxOK C) (hc : OdCodes C) {s : AState} {Γ : Env}
    {M : Mem} (h : EIdx) (k : Nat) (hk : k < 2 ^ 63)
    (hh : Γ.get pH = some (Enc.idxW h)) (hkb : Γ.get lKb = some C.KB) (hy : Γ.get lY = some (natW k)) :
    SpecR (Inv (σ := σ) C s Γ M DI) (odInsP (C.mg (.n .od))) s (odFin h k) (ExF.PostN C) := by
  unfold odInsP odFin
  refine specR_assignI lW _ (natW (k + 1)) (by decide) (by simp [sev, hy, natW]; rw [word_add1_eq]) ?_
  have e129 : ienvDepthMax + 1 = 129 := rfl
  rw [e129]
  have hlt : Flapjack.Compiler.Encoders.Asm.wordCmpHOL .lower (BitVec.ofNat 64 129) (natW (k + 1)) =
      decide (129 < k + 1) := by
    simp only [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, natW]
    exact decide_eq_decide.mpr (word_lt_iff 129 (k + 1) (by omega) (by omega))
  by_cases g : 129 < k + 1
  · rw [Nat.min_eq_right (by omega)]
    refine specR_ifI _ 1 (by simp [sev, Env.get, hlt, g]) (fun _ => ?_) (fun e => absurd e (by decide))
    refine specR_assignI lW (.const 129) (natW 129) (by decide) rfl ?_
    exact odSetRet_spec hok hc h 129 (by decide) (by simp +decide [Env.get, hh]) (by simp +decide [Env.get, hkb])
      (by simp [Env.get])
  · rw [Nat.min_eq_left (by omega)]
    refine specR_ifI _ 0 (by simp [sev, Env.get, hlt, g]) (fun e => absurd rfl e) (fun _ => ?_)
    exact odSetRet_spec hok hc h (k + 1) (by omega) (by simp +decide [Env.get, hh]) (by simp +decide [Env.get, hkb])
      (by simp [Env.get])

/-- `max`, then the insert. -/
theorem odMax_spec {C : Ctx} (hok : CtxOK C) (hc : OdCodes C) {s : AState} {Γ : Env}
    {M : Mem} (h : EIdx) (k1 k2 : Nat) (h1 : k1 < 2 ^ 63) (h2 : k2 < 2 ^ 63)
    (hh : Γ.get pH = some (Enc.idxW h)) (hkb : Γ.get lKb = some C.KB) (hy : Γ.get lY = some (natW k1))
    (hz : Γ.get lZ = some (natW k2)) :
    SpecR (Inv (σ := σ) C s Γ M DI) (odMaxP (C.mg (.n .od))) s (odFin h (max k1 k2)) (ExF.PostN C) := by
  unfold odMaxP
  refine specR_assignI lW (vv lY) (natW k1) (by decide) (by simp [hy]) ?_
  refine maxW_spec lZ k1 k2 h1 h2 (by simp [Env.get]) (by simp +decide [Env.get, hz]) (fun Γ' hw hfr => ?_)
  refine specR_assignI lY (vv lW) (natW (max k1 k2)) (by decide) (by simp [hw]) ?_
  exact odIns_spec hok hc h (max k1 k2) (by omega)
    (by simp +decide [Env.get]; rw [hfr _ (by decide)]; simp +decide [Env.get, hh])
    (by simp +decide [Env.get]; rw [hfr _ (by decide)]; simp +decide [Env.get, hkb]) (by simp [Env.get])

theorem odArm2_spec (C : Ctx) (hok : CtxOK C) (hc : OdCodes C) (n : Nat) (ih : OdRec (σ := σ) C n)
    {s : AState} {Γ : Env} {M : Mem} (h a b : EIdx)
    (hfu : Γ.get pFu = some (BitVec.ofNat 64 (n + 1))) (hh : Γ.get pH = some (Enc.idxW h))
    (hkb : Γ.get lKb = some C.KB) (ha : Γ.get lA1 = some (Enc.idxW a)) (hb : Γ.get lA2 = some (Enc.idxW b)) :
    SpecR (Inv (σ := σ) C s Γ M DI) (odArm2P (C.mg (.n .od))) s (ienvOdArm2 n a b >>= odFin h) (ExF.PostN C) := by
  unfold odArm2P
  rw [ienvOdArm2]
  simp only [bind_assoc]
  refine odCall_spec C hc n ih lY lA1 a (by decide) hfu ha (fun k1 s1 hk1 => ?_)
  by_cases g : k1 > ienvDepthMax
  · rw [ite_eq_left g, pure_bind]
    refine specR_ifI _ 1 (by simp [sev, Env.get, od_ltw128 k1 hk1]; unfold ienvDepthMax at g; omega) (fun _ => ?_)
      (fun e => absurd e (by decide))
    exact odIns_spec hok hc h k1 hk1 (by simp +decide [Env.get, hh]) (by simp +decide [Env.get, hkb])
      (by simp [Env.get])
  · rw [ite_eq_right g]
    refine specR_ifI _ 0 (by simp [sev, Env.get, od_ltw128 k1 hk1]; unfold ienvDepthMax at g; omega) (fun e => absurd rfl e) (fun _ => ?_)
    simp only [bind_assoc]
    refine odCall_spec C hc n ih lZ lA2 b (by decide) (by simp +decide [Env.get, hfu])
      (by simp +decide [Env.get, hb]) (fun k2 s2 hk2 => ?_)
    rw [pure_bind]
    exact odMax_spec hok hc h k1 k2 hk1 hk2 (by simp +decide [Env.get, hh]) (by simp +decide [Env.get, hkb])
      (by simp +decide [Env.get]) (by simp [Env.get])

theorem odArm3_spec (C : Ctx) (hok : CtxOK C) (hc : OdCodes C) (n : Nat) (ih : OdRec (σ := σ) C n)
    {s : AState} {Γ : Env} {M : Mem} (h a b c : EIdx)
    (hfu : Γ.get pFu = some (BitVec.ofNat 64 (n + 1))) (hh : Γ.get pH = some (Enc.idxW h))
    (hkb : Γ.get lKb = some C.KB) (ha : Γ.get lA1 = some (Enc.idxW a)) (hb : Γ.get lA2 = some (Enc.idxW b))
    (hcc : Γ.get lA3 = some (Enc.idxW c)) :
    SpecR (Inv (σ := σ) C s Γ M DI) (odArm3P (C.mg (.n .od))) s (ienvOdArm3 n a b c >>= odFin h)
      (ExF.PostN C) := by
  unfold odArm3P
  rw [ienvOdArm3]
  simp only [bind_assoc]
  refine odCall_spec C hc n ih lY lA1 a (by decide) hfu ha (fun k1 s1 hk1 => ?_)
  by_cases g : k1 > ienvDepthMax
  · rw [ite_eq_left g, pure_bind]
    refine specR_ifI _ 1 (by simp [sev, Env.get, od_ltw128 k1 hk1]; unfold ienvDepthMax at g; omega) (fun _ => ?_)
      (fun e => absurd e (by decide))
    exact odIns_spec hok hc h k1 hk1 (by simp +decide [Env.get, hh]) (by simp +decide [Env.get, hkb])
      (by simp [Env.get])
  rw [ite_eq_right g]
  refine specR_ifI _ 0 (by simp [sev, Env.get, od_ltw128 k1 hk1]; unfold ienvDepthMax at g; omega) (fun e => absurd rfl e) (fun _ => ?_)
  simp only [bind_assoc]
  refine odCall_spec C hc n ih lZ lA2 b (by decide) (by simp +decide [Env.get, hfu])
    (by simp +decide [Env.get, hb]) (fun k2 s2 hk2 => ?_)
  refine specR_assignI lW (vv lY) (natW k1) (by decide) (by simp +decide [Env.get]) ?_
  refine maxW_spec lZ k1 k2 hk1 hk2 (by simp [Env.get]) (by simp +decide [Env.get]) (fun Γ' hw hfr => ?_)
  refine specR_assignI lY (vv lW) (natW (max k1 k2)) (by decide) (by simp [hw]) ?_
  have g12 : Γ'.get pFu = some (BitVec.ofNat 64 (n + 1)) := by
    rw [hfr _ (by decide)]; simp +decide [Env.get, hfu]
  have gh : Γ'.get pH = some (Enc.idxW h) := by rw [hfr _ (by decide)]; simp +decide [Env.get, hh]
  have gk : Γ'.get lKb = some C.KB := by rw [hfr _ (by decide)]; simp +decide [Env.get, hkb]
  have gc : Γ'.get lA3 = some (Enc.idxW c) := by rw [hfr _ (by decide)]; simp +decide [Env.get, hcc]
  have hm : max k1 k2 < 2 ^ 63 := by omega
  by_cases g2 : max k1 k2 > ienvDepthMax
  · rw [ite_eq_left g2, pure_bind]
    refine specR_ifI _ 1 (by simp [sev, Env.get, od_ltw128 _ hm]; unfold ienvDepthMax at g2; omega) (fun _ => ?_)
      (fun e => absurd e (by decide))
    exact odIns_spec hok hc h _ hm (by simp +decide [Env.get, gh]) (by simp +decide [Env.get, gk])
      (by simp [Env.get])
  rw [ite_eq_right g2]
  refine specR_ifI _ 0 (by simp [sev, Env.get, od_ltw128 _ hm]; unfold ienvDepthMax at g2; omega) (fun e => absurd rfl e) (fun _ => ?_)
  simp only [bind_assoc]
  refine odCall_spec C hc n ih lZ lA3 c (by decide) (by simp +decide [Env.get, g12])
    (by simp +decide [Env.get, gc]) (fun k3 s3 hk3 => ?_)
  rw [pure_bind]
  exact odMax_spec hok hc h (max k1 k2) k3 hm hk3 (by simp +decide [Env.get, gh]) (by simp +decide [Env.get, gk])
    (by simp +decide [Env.get]) (by simp [Env.get])

theorem od_spec (C : Ctx) (hok : CtxOK C) (hc : OdCodes C) : ∀ n, n < 2 ^ 64 → OdRec (σ := σ) C n := by
  intro n
  induction n with
  | zero =>
    intro _ h s
    refine specR_prologue (ExF.postN_locals C) (params_noneB h 0 C) ?_
    unfold odCoreP
    rw [ienvOdGo_zero]
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun e => absurd e (by decide))
    exact specR_returnI (.const 129) (natW 129) rfl (fun t ht => ⟨rfl, by decide, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ n ih =>
    intro hf h s
    have ih' := ih (by omega)
    refine specR_prologue (ExF.postN_locals C) (params_noneB h (n + 1) C) ?_
    unfold odCoreP
    refine specR_ifI _ _ rfl (fun hw => ?_) (fun _ => ?_)
    · have := ofNat_ne_zero (n + 1) (by omega) hf
      simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw; exact absurd hw this
    rw [ienvOdGo_succ]
    unfold instListCutoff
    simp only [bind_assoc, pure_bind]
    refine specR_assignI lFl (vv lFle) C.FLe (by decide) rfl ?_
    refine specR_assignI lDh (vv pH) (Enc.idxW h) (by decide) rfl ?_
    refine specR_derivedEI h rfl rfl rfl (by decide) ?_
    have hbt : (ConLeche.bvarOfData (s.store.derived h)).toBitVec =
        BitVec.ofNat 64 (ConLeche.bvarOfData (s.store.derived h)).toNat := by
      apply BitVec.eq_of_toNat_eq; simp
    have hb15 : (ConLeche.bvarOfData (s.store.derived h)).toNat < 2 ^ 15 := by
      simp only [ConLeche.bvarOfData, UInt64.toNat_mod]; simp; omega
    refine specR_assignI lB (bvarFieldE (vv lDo1)) (ConLeche.bvarOfData (s.store.derived h)).toBitVec (by decide)
      (by simp [sev, bvarFieldE]; exact bvarOfData_word _) ?_
    generalize hbdef : (ConLeche.bvarOfData (s.store.derived h)).toNat = b at hb15 hbt
    refine specR_iteI (.op .and [.cmp .lower (vv lB) (.const 32767), .cmp .notLower (.const 0) (vv lB)])
      ((if Flapjack.Compiler.Encoders.Asm.wordCmpHOL .lower (BitVec.ofNat 64 b) 32767 then (1 : BitVec 64) else 0) &&&
        (if Flapjack.Compiler.Encoders.Asm.wordCmpHOL .notLower (BitVec.ofNat 64 0) (BitVec.ofNat 64 b) then 1 else 0))
      ?_ (cutoff_iff b 0 hb15 (by decide)) (fun _ => ?_) (fun _ => ?_)
    · simp +decide [sev, Env.kill, ctxEnv, hbt]
    · exact specR_returnI (.const 0) (natW 0) rfl (fun t ht => ⟨rfl, by decide, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    refine odProbe_spec hok hc h _ _ (by simp +decide [Env.kill, ctxEnv]) (by simp +decide [Env.kill, ctxEnv]) ?_
    refine specR_assignI lFl (vv lFle) C.FLe (by decide) rfl ?_
    refine specR_assignI lDh (vv pH) (Enc.idxW h) (by decide) rfl ?_
    refine specR_viewI h (by simp +decide [ctxEnv]) (by simp +decide [ctxEnv]) (by simp +decide [Env.kill, ctxEnv])
      (by decide) (fun v P htg hsh => ?_)
    cases v with
    | app a b =>
      refine specR_ifI _ _ rfl (fun _ => ?_) tagF
      refine specR_congr (m' := ienvOdArm2 n a b >>= odFin h) rfl ?_
      unfold odLoad2
      refine specR_loadI' lA1 _ (P + 0) _ (Enc.idxW a) (by decide) (by simp [sev]) rfl (wordsAt_mem0 _ _ _ _) ?_
      refine specR_loadI' lA2 _ (P + 8) _ (Enc.idxW b) (by decide) (by simp +decide [sev]) rfl
        (wordsAt_mem1 _ _ _ _ _) ?_
      refine odArm2_spec C hok hc n ih' h a b ?_ ?_ ?_ ?_ ?_ <;> simp +decide [Env.kill, ctxEnv]
    | lam ty bd =>
      refine specR_ifI _ _ rfl tagF (fun _ => ?_)
      refine specR_ifI _ _ rfl (fun _ => ?_) tagF
      refine specR_congr (m' := ienvOdArm2 n ty bd >>= odFin h) rfl ?_
      unfold odLoad2
      refine specR_loadI' lA1 _ (P + 0) _ (Enc.idxW ty) (by decide) (by simp [sev]) rfl (wordsAt_mem0 _ _ _ _) ?_
      refine specR_loadI' lA2 _ (P + 8) _ (Enc.idxW bd) (by decide) (by simp +decide [sev]) rfl
        (wordsAt_mem1 _ _ _ _ _) ?_
      refine odArm2_spec C hok hc n ih' h ty bd ?_ ?_ ?_ ?_ ?_ <;> simp +decide [Env.kill, ctxEnv]
    | forallE ty bd =>
      refine specR_ifI _ _ rfl tagF (fun _ => ?_)
      refine specR_ifI _ _ rfl tagF (fun _ => ?_)
      refine specR_ifI _ _ rfl (fun _ => ?_) tagF
      refine specR_congr (m' := ienvOdArm2 n ty bd >>= odFin h) rfl ?_
      unfold odLoad2
      refine specR_loadI' lA1 _ (P + 0) _ (Enc.idxW ty) (by decide) (by simp [sev]) rfl (wordsAt_mem0 _ _ _ _) ?_
      refine specR_loadI' lA2 _ (P + 8) _ (Enc.idxW bd) (by decide) (by simp +decide [sev]) rfl
        (wordsAt_mem1 _ _ _ _ _) ?_
      refine odArm2_spec C hok hc n ih' h ty bd ?_ ?_ ?_ ?_ ?_ <;> simp +decide [Env.kill, ctxEnv]
    | letE ty vl bd =>
      refine specR_ifI _ _ rfl tagF (fun _ => ?_)
      refine specR_ifI _ _ rfl tagF (fun _ => ?_)
      refine specR_ifI _ _ rfl tagF (fun _ => ?_)
      refine specR_ifI _ _ rfl (fun _ => ?_) tagF
      refine specR_congr (m' := ienvOdArm3 n ty vl bd >>= odFin h) rfl ?_
      unfold odLoad2
      refine specR_loadI' lA1 _ (P + 0) _ (Enc.idxW ty) (by decide) (by simp [sev]) rfl (wordsAt_mem0 _ _ _ _) ?_
      refine specR_loadI' lA2 _ (P + 8) _ (Enc.idxW vl) (by decide) (by simp +decide [sev]) rfl
        (wordsAt_mem1 _ _ _ _ _) ?_
      refine specR_loadI' lA3 _ (P + 16) _ (Enc.idxW bd) (by decide) (by simp +decide [sev]) rfl
        (wordsAt_mem2 _ _ _ _ _ _) ?_
      refine odArm3_spec C hok hc n ih' h ty vl bd ?_ ?_ ?_ ?_ ?_ ?_ <;> simp +decide [Env.kill, ctxEnv]
    | proj nm i sub =>
      refine specR_ifI _ _ rfl tagF (fun _ => ?_)
      refine specR_ifI _ _ rfl tagF (fun _ => ?_)
      refine specR_ifI _ _ rfl tagF (fun _ => ?_)
      refine specR_ifI _ _ rfl tagF (fun _ => ?_)
      refine specR_ifI _ _ rfl (fun _ => ?_) tagF
      refine specR_congr (m' := ienvOdGo n sub >>= odFin h) rfl ?_
      refine specR_loadI' lA1 _ (P + 8) _ (Enc.idxW sub) (by decide) (by simp +decide [sev]) rfl
        (wordsAt_mem1 _ _ _ _ _) ?_
      refine odCall_spec C hc n ih' lY lA1 sub (by decide) (by simp +decide [Env.kill, ctxEnv])
        (by simp +decide [Env.kill, ctxEnv]) (fun k s1 hk => ?_)
      exact odIns_spec hok hc h k hk (by simp +decide [Env.get, Env.kill, ctxEnv])
        (by simp +decide [Env.get, Env.kill, ctxEnv]) (by simp [Env.get])
    | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ =>
      refine specR_ifI _ _ rfl tagF (fun _ => ?_)
      refine specR_ifI _ _ rfl tagF (fun _ => ?_)
      refine specR_ifI _ _ rfl tagF (fun _ => ?_)
      refine specR_ifI _ _ rfl tagF (fun _ => ?_)
      refine specR_ifI _ _ rfl tagF (fun _ => ?_)
      refine specR_congr (m' := pure 0 >>= odFin h) rfl ?_
      refine specR_assignI lY (.const 0) (natW 0) (by decide) rfl ?_
      rw [pure_bind]
      exact odIns_spec hok hc h 0 (by decide) (by simp +decide [Env.get, Env.kill, ctxEnv])
        (by simp +decide [Env.get, Env.kill, ctxEnv]) (by simp [Env.get])

end

end ConPanqueque.T.WC
