import ConPanqueque.T.Core.FoldPrefixNode
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# `foldPrefixFast`: a rule body with its hypotheses' prefix folded

`foldPrefixGo` replaces every node `r.{us} #(k + rP - 1) … #k` by `bvar (k + rP)`. The walk is `liftLooseBVarsGo`'s
(the same memo table, `liftC`, probed at every compound node): the derived-word cutoff, the full view, memoized arms;
the `app` arm asks `prefixNode` first. As a Pancake function `foldPrefixGo(r, us, rP, fu, h, k)`; the entry
`foldPrefixFast(r, us, rP, e, k)` clears the table around the walk.
-/

namespace ConPanqueque.T
namespace FP
open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.ExS ConPanqueque.T.ExI
open ConPanqueque.T.ExL (pA tagEq)

def fFold := ofString "foldPrefixGo"
def goParams : List MlS := [pR, pU, pA, pFu, pH, pD]

def callF (x arg : MlS) (cE : ExpHOL 64) : ProgHOL 64 :=
  .call (some (some (.local, x), none)) fFold [vv pR, vv pU, vv pA, .op .sub [vv pFu, .const 1], vv arg, cE]

/-- An application: the memo, then the prefix test on the node itself, else the two children. -/
def appF (G : BitVec 64) : ProgHOL 64 :=
  .seq (.assign .local lA1 (.load .one (.op .add [vv lRp, .const 0])))
  (.seq (.assign .local lA2 (.load .one (.op .add [vv lRp, .const 8])))
  (probed G (.seq (.call (some (some (.local, lB), none)) fPn [vv pR, vv pU, vv pA, vv pD, vv pH])
    (.ite (vv lB)
      (.seq (.assign .local lW (.op .add [vv pD, vv pA])) (.ite (.shift .lsr (vv lW) (.const 63)) hang
        (.seq (.call (some (some (.local, lW), none)) fInternBVar [vv lW]) (memoSetP G (.return (vv lW))))))
      (.seq (callF lY lA1 (vv pD)) (.seq (callF lZ lA2 (vv pD))
        (.seq (.call (some (some (.local, lW), none)) fInternApp [vv lY, vv lZ]) (memoSetP G (.return (vv lW)))))))))) 

/-- A binder: type at `c`, body at `c + 1`. -/
def bindF (G : BitVec 64) (fn : MlS) : ProgHOL 64 :=
  .seq (.assign .local lA1 (.load .one (.op .add [vv lRp, .const 0])))
  (.seq (.assign .local lA2 (.load .one (.op .add [vv lRp, .const 8])))
  (probed G (.seq (.assign .local lD1 (.op .add [vv pD, .const 1])) (.ite (.shift .lsr (vv lD1) (.const 63)) hang
    (.seq (callF lY lA1 (vv pD)) (.seq (callF lZ lA2 (vv lD1))
      (.seq (.call (some (some (.local, lW), none)) fn [vv lY, vv lZ]) (memoSetP G (.return (vv lW))))))))))

def letF (G : BitVec 64) : ProgHOL 64 :=
  .seq (.assign .local lA1 (.load .one (.op .add [vv lRp, .const 0])))
  (.seq (.assign .local lA2 (.load .one (.op .add [vv lRp, .const 8])))
  (.seq (.assign .local lA3 (.load .one (.op .add [vv lRp, .const 16])))
  (probed G (.seq (.assign .local lD1 (.op .add [vv pD, .const 1])) (.ite (.shift .lsr (vv lD1) (.const 63)) hang
    (.seq (callF lY lA1 (vv pD)) (.seq (callF lZ lA2 (vv pD)) (.seq (callF lB lA3 (vv lD1))
      (.seq (.call (some (some (.local, lW), none)) fInternLet [vv lY, vv lZ, vv lB])
        (memoSetP G (.return (vv lW))))))))))))

/-- `proj`: the index word already in `bb` (guarded), the sub-term at `rp + 8`. -/
def projRestF (G : BitVec 64) : ProgHOL 64 :=
  .ite (.shift .lsr (vv lB) (.const 63)) hang
    (probed G (.seq (callF lY lA2 (vv pD))
      (.seq (.call (some (some (.local, lW), none)) fInternProj [vv lA1, vv lY, vv lB]) (memoSetP G (.return (vv lW))))))

def projF (G : BitVec 64) : ProgHOL 64 :=
  .seq (.assign .local lA1 (.load .one (.op .add [vv lRp, .const 0])))
  (.seq (.assign .local lA2 (.load .one (.op .add [vv lRp, .const 8])))
  (.ite (.cmp .equal (vv lRn) (.const 2)) (.seq (.assign .local lB (.const 0)) (projRestF G))
    (.ite (.cmp .equal (vv lRn) (.const 3))
      (.seq (.assign .local lB (.load .one (.op .add [vv lRp, .const 16]))) (projRestF G)) hang)))


def coreF (G : BitVec 64) : ProgHOL 64 :=
  .ite (.cmp .equal (vv pFu) (.const 0)) hang
   (.seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv pH)) (.seq (storeDerived 9 10)
   (.seq (.assign .local lB (bvarFieldE (vv lDo1)))
   (.ite (.op .and [.cmp .lower (vv lB) (.const 32767), .cmp .notLower (vv pD) (vv lB)]) (.return (vv pH))
    (.seq eViewP
     (.ite (tagEq 4) (appF G)
      (.ite (tagEq 5) (bindF G fInternLam)
       (.ite (tagEq 6) (bindF G fInternForallE)
        (.ite (tagEq 7) (letF G)
         (.ite (tagEq 9) (projF G) (.return (vv pH)))))))))))))

def bodyF (C : Ctx) : ProgHOL 64 := prologue inst1Locals (coreF (C.mG (.e .lift)))

/-- The code the fold calls; the memo and interning entries are `liftGo`'s. -/
structure CodesF (C : Ctx) (B : ProgHOL 64) : Prop where
  l : ExL.CodesL C (ExL.bodyL C)
  pn : C.code.lookup fPn = some (pnParams.map (fun p => (p, ShapeHOL.one)), pnBody, .one)
  go : C.code.lookup fFold = some (goParams.map (fun p => (p, ShapeHOL.one)), B, .one)

section
variable {σ : Type}

def RecF (C : Ctx) (B : ProgHOL 64) (n : Nat) : Prop :=
  ∀ (r : NIdx) (us : LsIdx) (am : Nat) (h : EIdx) (c : Nat) (s : AState), am < 2 ^ 62 → c < 2 ^ 63 →
    SpecR (Pre (σ := σ) C s (goParams.zip [Enc.idxW r, Enc.idxW us, BitVec.ofNat 64 am, BitVec.ofNat 64 n, Enc.idxW h,
      BitVec.ofNat 64 c])) B s (foldPrefixGo r us am n h c) (PostE C)

theorem callF_spec {β : Type} (C : Ctx) (B : ProgHOL 64)
    (hcode : C.code.lookup fFold = some (goParams.map (fun p => (p, ShapeHOL.one)), B, .one))
    (n : Nat) (ih : RecF (σ := σ) C B n) {s : AState} {Γ : Env} {M : Mem} {rest : ProgHOL 64} {k : EIdx → AM β}
    {R : β → BitVec 64 → AState → PState σ → Prop} (x arg : MlS) (cE : ExpHOL 64) (r : NIdx) (us : LsIdx) (am : Nat)
    (h : EIdx) (c : Nat) (ham : am < 2 ^ 62) (hc : c < 2 ^ 63) (hx : x ∈ DI)
    (hR : Γ.get pR = some (Enc.idxW r)) (hU : Γ.get pU = some (Enc.idxW us))
    (hA : Γ.get pA = some (BitVec.ofNat 64 am)) (hfu : Γ.get pFu = some (BitVec.ofNat 64 (n + 1)))
    (harg : Γ.get arg = some (Enc.idxW h)) (hcE : sev Γ cE = some (BitVec.ofNat 64 c))
    (hk : ∀ a s', SpecR (Inv C s' ((x, Enc.idxW a) :: Γ) [] DI) rest s' (k a) R) :
    SpecR (Inv C s Γ M DI) (.seq (callF x arg cE) rest) s (foldPrefixGo r us am n h c >>= k) R := by
  refine specR_callNIM x fFold goParams _ B [Enc.idxW r, Enc.idxW us, BitVec.ofNat 64 am, BitVec.ofNat 64 n, Enc.idxW h,
      BitVec.ofNat 64 c] (by decide) rfl hx hcode
    ⟨by simp [hR], by simp [hU], by simp [hA], by simp [sev, hfu]; exact ofNat_succ_sub_one n, by simp [harg], hcE, trivial⟩
    (PostE C) (fun _ _ _ _ hp => hp.2)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu goParams _ rfl hlk) (ih r us am h c s ham hc))
    (fun a w s' st hp => by obtain ⟨rfl, _⟩ := hp; exact hk a s')

theorem appF_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (B : ProgHOL 64)
    (hc : CodesF C B) (n : Nat) (ih : RecF (σ := σ) C B n) {s : AState} {Γ : Env} {M : Mem}
    (r : NIdx) (us : LsIdx) (am : Nat) (h : EIdx) (c : Nat) (ham : am < 2 ^ 62) (hc63 : c < 2 ^ 63) (P : BitVec 64)
    (hR : Γ.get pR = some (Enc.idxW r)) (hU : Γ.get pU = some (Enc.idxW us))
    (hA : Γ.get pA = some (BitVec.ofNat 64 am)) (hfu : Γ.get pFu = some (BitVec.ofNat 64 (n + 1)))
    (hh : Γ.get pH = some (Enc.idxW h)) (hcc : Γ.get pD = some (BitVec.ofNat 64 c))
    (hkb : Γ.get lKb = some C.KB) (hrp : Γ.get lRp = some P) (a b : EIdx)
    (hm0 : (P + BitVec.ofNat 64 0, Enc.idxW a) ∈ M) (hm1 : (P + BitVec.ofNat 64 8, Enc.idxW b) ∈ M) :
    SpecR (Inv (σ := σ) C s Γ M DI) (appF (C.mG (.e .lift))) s (foldArmApp r us am n h c a b) (PostE C) := by
  unfold appF
  refine specR_loadI' lA1 _ (P + 0) _ (Enc.idxW a) (by decide) (by simp [sev, hrp]) rfl hm0 ?_
  refine specR_loadI' lA2 _ (P + 8) _ (Enc.idxW b) (by decide) (by simp +decide [sev, hrp]) rfl hm1 ?_
  refine specR_congr (by rw [foldArmApp]) ?_
  refine ExL.probedL_spec hok _ hc.l h c hc63 _ _ (by simp +decide [hh]) (by simp +decide [hcc]) (by simp +decide [hkb]) ?_
  refine specR_callNIM lB fPn pnParams [vv pR, vv pU, vv pA, vv pD, vv pH] pnBody
    [Enc.idxW r, Enc.idxW us, BitVec.ofNat 64 am, BitVec.ofNat 64 c, Enc.idxW h] (by decide) rfl (by decide) hc.pn
    ⟨by simp +decide [hR], by simp +decide [hU], by simp +decide [hA], by simp +decide [hcc], by simp +decide [hh], trivial⟩
    (PostB0 C) (fun _ _ _ _ hp => hp.2)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu pnParams _ rfl hlk)
      (pn_spec C hc.pn r us am c h s (by omega)))
    (fun q w s1 st hp => ?_)
  obtain ⟨rfl, _⟩ := hp
  cases q
  · refine specR_ifI _ 0 (by simp [boolW]) (fun h => absurd rfl h) (fun _ => ?_)
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine callF_spec C B hc.go n ih lY lA1 (vv pD) r us am a c ham hc63 (by decide) (by simp +decide [hR])
      (by simp +decide [hU]) (by simp +decide [hA]) (by simp +decide [hfu]) (by simp +decide) (by simp +decide [hcc])
      (fun a' s1 => ?_)
    refine callF_spec C B hc.go n ih lZ lA2 (vv pD) r us am b c ham hc63 (by decide) (by simp +decide [hR])
      (by simp +decide [hU]) (by simp +decide [hA]) (by simp +decide [hfu]) (by simp +decide) (by simp +decide [hcc])
      (fun b' s2 => ?_)
    refine specR_internAppI ra hok hc.l.internApp lW (vv lY) (vv lZ) a' b' (by decide) (by simp +decide)
      (by simp +decide) (fun x s3 => ?_)
    exact ExL.setRetL_spec hok _ hc.l h c hc63 x (by simp +decide [hh]) (by simp +decide [hcc]) (by simp +decide [hkb])
      (by simp +decide)
  · refine specR_ifI _ 1 (by simp [boolW]) (fun _ => ?_) (fun h => absurd h (by decide))
    simp only [↓reduceIte]
    rw [addWord_ok (by omega), pure_bind]
    refine specR_assignI lW _ (BitVec.ofNat 64 (c + am)) (by decide)
      (by simp +decide [sev, hcc, hA]; rw [BitVec.ofNat_add_ofNat]) ?_
    refine specR_ifI (.shift .lsr (vv lW) (.const 63)) (BitVec.ofNat 64 (c + am) >>> (63 : BitVec 64).toNat)
      (by simp [sev]) (fun _ => specR_hangI) (fun hw2 => ?_)
    have hs63 := (shr63_eq_zero (c + am) (by omega)).mp hw2
    show SpecR _ _ _ (internBVarE (c + am) >>= _) _
    refine specR_internBVarI ra hok hc.l.internBVar lW (vv lW) (c + am) hs63 (by decide) (by simp) (fun x s' => ?_)
    exact ExL.setRetL_spec hok _ hc.l h c hc63 x (by simp +decide [hh]) (by simp +decide [hcc]) (by simp +decide [hkb])
      (by simp +decide)

theorem bindF_spec (_ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (B : ProgHOL 64)
    (hc : CodesF C B) (n : Nat) (ih : RecF (σ := σ) C B n) {s : AState} {Γ : Env} {M : Mem}
    (r : NIdx) (us : LsIdx) (am : Nat) (h : EIdx) (c : Nat) (ham : am < 2 ^ 62) (hc63 : c < 2 ^ 63) (P : BitVec 64)
    (hR : Γ.get pR = some (Enc.idxW r)) (hU : Γ.get pU = some (Enc.idxW us))
    (hA : Γ.get pA = some (BitVec.ofNat 64 am)) (hfu : Γ.get pFu = some (BitVec.ofNat 64 (n + 1)))
    (hh : Γ.get pH = some (Enc.idxW h)) (hcc : Γ.get pD = some (BitVec.ofNat 64 c))
    (hkb : Γ.get lKb = some C.KB) (hrp : Γ.get lRp = some P) (ty b : EIdx) (fn : MlS) (op : EIdx → EIdx → AM EIdx)
    (hop : ∀ {β : Type} {s : AState} {Γ : Env} {M : Mem} {rest : ProgHOL 64} {k : EIdx → AM β}
      {R : β → BitVec 64 → AState → PState σ → Prop} (x : MlS) (e1 e2 : ExpHOL 64) (t b : EIdx), x ∈ DI →
      sev Γ e1 = some (Enc.idxW t) → sev Γ e2 = some (Enc.idxW b) →
      (∀ h s', SpecR (Inv C s' ((x, Enc.idxW h) :: Γ) [] DI) rest s' (k h) R) →
      SpecR (Inv C s Γ M DI) (.seq (.call (some (some (.local, x), none)) fn [e1, e2]) rest) s (op t b >>= k) R)
    (hm0 : (P + BitVec.ofNat 64 0, Enc.idxW ty) ∈ M) (hm1 : (P + BitVec.ofNat 64 8, Enc.idxW b) ∈ M) :
    SpecR (Inv (σ := σ) C s Γ M DI) (bindF (C.mG (.e .lift)) fn) s
      (do match ← liftGet (h, c) with
        | some x => pure x
        | none => do
          let t ← foldPrefixGo r us am n ty c
          let b' ← foldPrefixGo r us am n b (c + 1)
          let x ← op t b'
          liftSet (h, c) x
          pure x) (PostE C) := by
  unfold bindF
  refine specR_loadI' lA1 _ (P + 0) _ (Enc.idxW ty) (by decide) (by simp [sev, hrp]) rfl hm0 ?_
  refine specR_loadI' lA2 _ (P + 8) _ (Enc.idxW b) (by decide) (by simp +decide [sev, hrp]) rfl hm1 ?_
  refine ExL.probedL_spec hok _ hc.l h c hc63 _ _ (by simp +decide [hh]) (by simp +decide [hcc]) (by simp +decide [hkb]) ?_
  refine specR_assignI lD1 _ (BitVec.ofNat 64 (c + 1)) (by decide) (by simp +decide [sev, hcc]; rw [word_add1_eq]) ?_
  refine specR_ifI (.shift .lsr (vv lD1) (.const 63)) (BitVec.ofNat 64 (c + 1) >>> (63 : BitVec 64).toNat)
    (by simp +decide [sev]) (fun _ => specR_hangI) (fun hw => ?_)
  have hlt := (shr63_eq_zero (c + 1) (by omega)).mp hw
  refine callF_spec C B hc.go n ih lY lA1 (vv pD) r us am ty c ham hc63 (by decide) (by simp +decide [hR]) (by simp +decide [hU]) (by simp +decide [hA])
    (by simp +decide [hfu]) (by simp +decide) (by simp +decide [hcc]) (fun t' s1 => ?_)
  refine callF_spec C B hc.go n ih lZ lA2 (vv lD1) r us am b (c + 1) ham hlt (by decide) (by simp +decide [hR]) (by simp +decide [hU]) (by simp +decide [hA])
    (by simp +decide [hfu]) (by simp +decide) (by simp +decide) (fun b' s2 => ?_)
  refine hop lW (vv lY) (vv lZ) t' b' (by decide) (by simp +decide) (by simp +decide) (fun x s3 => ?_)
  exact ExL.setRetL_spec hok _ hc.l h c hc63 x (by simp +decide [hh]) (by simp +decide [hcc]) (by simp +decide [hkb])
    (by simp +decide)

theorem letF_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (B : ProgHOL 64)
    (hc : CodesF C B) (n : Nat) (ih : RecF (σ := σ) C B n) {s : AState} {Γ : Env} {M : Mem}
    (r : NIdx) (us : LsIdx) (am : Nat) (h : EIdx) (c : Nat) (ham : am < 2 ^ 62) (hc63 : c < 2 ^ 63) (P : BitVec 64)
    (hR : Γ.get pR = some (Enc.idxW r)) (hU : Γ.get pU = some (Enc.idxW us))
    (hA : Γ.get pA = some (BitVec.ofNat 64 am)) (hfu : Γ.get pFu = some (BitVec.ofNat 64 (n + 1)))
    (hh : Γ.get pH = some (Enc.idxW h)) (hcc : Γ.get pD = some (BitVec.ofNat 64 c))
    (hkb : Γ.get lKb = some C.KB) (hrp : Γ.get lRp = some P) (ty v b : EIdx)
    (hm0 : (P + BitVec.ofNat 64 0, Enc.idxW ty) ∈ M) (hm1 : (P + BitVec.ofNat 64 8, Enc.idxW v) ∈ M)
    (hm2 : (P + BitVec.ofNat 64 16, Enc.idxW b) ∈ M) :
    SpecR (Inv (σ := σ) C s Γ M DI) (letF (C.mG (.e .lift))) s (foldArmLet r us am n h c ty v b) (PostE C) := by
  unfold letF
  refine specR_loadI' lA1 _ (P + 0) _ (Enc.idxW ty) (by decide) (by simp [sev, hrp]) rfl hm0 ?_
  refine specR_loadI' lA2 _ (P + 8) _ (Enc.idxW v) (by decide) (by simp +decide [sev, hrp]) rfl hm1 ?_
  refine specR_loadI' lA3 _ (P + 16) _ (Enc.idxW b) (by decide) (by simp +decide [sev, hrp]) rfl hm2 ?_
  refine specR_congr (by rw [foldArmLet]) ?_
  refine ExL.probedL_spec hok _ hc.l h c hc63 _ _ (by simp +decide [hh]) (by simp +decide [hcc]) (by simp +decide [hkb]) ?_
  refine specR_assignI lD1 _ (BitVec.ofNat 64 (c + 1)) (by decide) (by simp +decide [sev, hcc]; rw [word_add1_eq]) ?_
  refine specR_ifI (.shift .lsr (vv lD1) (.const 63)) (BitVec.ofNat 64 (c + 1) >>> (63 : BitVec 64).toNat)
    (by simp +decide [sev]) (fun _ => specR_hangI) (fun hw => ?_)
  have hlt := (shr63_eq_zero (c + 1) (by omega)).mp hw
  refine callF_spec C B hc.go n ih lY lA1 (vv pD) r us am ty c ham hc63 (by decide) (by simp +decide [hR]) (by simp +decide [hU]) (by simp +decide [hA])
    (by simp +decide [hfu]) (by simp +decide) (by simp +decide [hcc]) (fun t' s1 => ?_)
  refine callF_spec C B hc.go n ih lZ lA2 (vv pD) r us am v c ham hc63 (by decide) (by simp +decide [hR]) (by simp +decide [hU]) (by simp +decide [hA])
    (by simp +decide [hfu]) (by simp +decide) (by simp +decide [hcc]) (fun v' s2 => ?_)
  refine callF_spec C B hc.go n ih lB lA3 (vv lD1) r us am b (c + 1) ham hlt (by decide) (by simp +decide [hR]) (by simp +decide [hU]) (by simp +decide [hA])
    (by simp +decide [hfu]) (by simp +decide) (by simp +decide) (fun b' s3 => ?_)
  refine specR_internLetI ra hok hc.l.internLet lW (vv lY) (vv lZ) (vv lB) t' v' b' (by decide) (by simp +decide)
    (by simp +decide) (by simp +decide) (fun x s4 => ?_)
  exact ExL.setRetL_spec hok _ hc.l h c hc63 x (by simp +decide [hh]) (by simp +decide [hcc]) (by simp +decide [hkb])
    (by simp +decide)

end

section
variable {σ : Type}

theorem projRestF_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (B : ProgHOL 64)
    (hc : CodesF C B) (n : Nat) (ih : RecF (σ := σ) C B n) {s : AState} {Γ : Env} {M : Mem}
    (r : NIdx) (us : LsIdx) (am : Nat) (h : EIdx) (c : Nat) (ham : am < 2 ^ 62) (hc63 : c < 2 ^ 63) (nm : NIdx) (i : Nat) (sub : EIdx)
    (hi : i < 2 ^ 64)
    (hR : Γ.get pR = some (Enc.idxW r)) (hU : Γ.get pU = some (Enc.idxW us))
    (hA : Γ.get pA = some (BitVec.ofNat 64 am)) (hfu : Γ.get pFu = some (BitVec.ofNat 64 (n + 1)))
    (hh : Γ.get pH = some (Enc.idxW h)) (hcc : Γ.get pD = some (BitVec.ofNat 64 c))
    (hkb : Γ.get lKb = some C.KB) (ha1 : Γ.get lA1 = some (Enc.idxW nm)) (ha2 : Γ.get lA2 = some (Enc.idxW sub))
    (hb : Γ.get lB = some (BitVec.ofNat 64 i)) :
    SpecR (Inv (σ := σ) C s Γ M DI) (projRestF (C.mG (.e .lift))) s (foldArmProj r us am n h c nm i sub) (PostE C) := by
  unfold projRestF
  refine specR_ifI (.shift .lsr (vv lB) (.const 63)) (BitVec.ofNat 64 i >>> (63 : BitVec 64).toNat)
    (by simp [sev, hb]) (fun _ => specR_hangI) (fun hw => ?_)
  have hi63 := (shr63_eq_zero i hi).mp hw
  refine specR_congr (by rw [foldArmProj]) ?_
  refine ExL.probedL_spec hok _ hc.l h c hc63 _ _ hh hcc hkb ?_
  refine callF_spec C B hc.go n ih lY lA2 (vv pD) r us am sub c ham hc63 (by decide) (by simp +decide [hR]) (by simp +decide [hU]) (by simp +decide [hA])
    (by simp +decide [hfu]) (by simp +decide [ha2]) (by simp +decide [hcc]) (fun u s1 => ?_)
  refine specR_internProjI ra hok hc.l.internProj lW (vv lA1) (vv lY) (vv lB) nm i u hi63 (by decide)
    (by simp +decide [ha1]) (by simp +decide) (by simp +decide [hb]) (fun x s2 => ?_)
  exact ExL.setRetL_spec hok _ hc.l h c hc63 x (by simp +decide [hh]) (by simp +decide [hcc]) (by simp +decide [hkb])
    (by simp +decide)

end

section
variable {σ : Type}

theorem goF_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ inst1Locals → (ctxEnv C ++ goParams.zip vals).get x = none :=
  Knot.params_none C inst1Locals goParams vals (by decide) (by decide)

theorem goF_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : CodesF C (bodyF C)) :
    ∀ n, n < 2 ^ 64 → RecF (σ := σ) C (bodyF C) n := by
  intro n
  induction n with
  | zero =>
    intro _ r us am h c s _ _
    refine specR_prologue (postE_locals C) (goF_none C _) ?_
    refine specR_ifI _ _ rfl (fun _ => specR_hangI) (fun hw => ?_)
    simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw
  | succ n ih =>
    intro hf r us am h c s ham hc63
    have ih' := ih (by omega)
    refine specR_prologue (postE_locals C) (goF_none C _) ?_
    refine specR_ifI _ _ rfl (fun hw => ?_) (fun _ => ?_)
    · have := ofNat_ne_zero (n + 1) (by omega) hf
      simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw; exact absurd hw this
    refine specR_congr (by rw [foldPrefixGo_succ]) ?_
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
    refine specR_iteI (.op .and [.cmp .lower (vv lB) (.const 32767), .cmp .notLower (vv pD) (vv lB)])
      ((if Flapjack.Compiler.Encoders.Asm.wordCmpHOL .lower (BitVec.ofNat 64 b) 32767 then (1 : BitVec 64) else 0) &&&
        (if Flapjack.Compiler.Encoders.Asm.wordCmpHOL .notLower (BitVec.ofNat 64 c) (BitVec.ofNat 64 b) then 1 else 0))
      ?_ (cutoff_iff b c hb15 hc63) (fun _ => ?_) (fun _ => ?_)
    · simp +decide [sev, Env.kill, ctxEnv, hbt, goParams, Env.get]
    · exact specR_returnI (vv pH) (Enc.idxW h) (by simp +decide [Env.kill, ctxEnv, goParams, Env.get]) (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    refine specR_viewI h (by simp +decide [Env.kill, ctxEnv, goParams, Env.get]) (by simp +decide [Env.kill, ctxEnv, goParams, Env.get]) (by simp +decide [Env.kill, ctxEnv, goParams, Env.get]) (by decide) (fun v P htg hsh => ?_)
    cases v with
    | bvar i =>
      refine specR_ifI _ _ rfl (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw) (fun _ => ?_)
      refine specR_ifI _ _ rfl (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw) (fun _ => ?_)
      refine specR_ifI _ _ rfl (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw) (fun _ => ?_)
      refine specR_ifI _ _ rfl (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw) (fun _ => ?_)
      refine specR_ifI _ _ rfl (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw) (fun _ => ?_)
      exact specR_returnI (vv pH) (Enc.idxW h) (by simp +decide [Env.kill, ctxEnv, goParams, Env.get]) (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    | fvar idx ty =>
      refine specR_ifI _ _ rfl (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw) (fun _ => ?_)
      refine specR_ifI _ _ rfl (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw) (fun _ => ?_)
      refine specR_ifI _ _ rfl (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw) (fun _ => ?_)
      refine specR_ifI _ _ rfl (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw) (fun _ => ?_)
      refine specR_ifI _ _ rfl (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw) (fun _ => ?_)
      exact specR_returnI (vv pH) (Enc.idxW h) (by simp +decide [Env.kill, ctxEnv, goParams, Env.get]) (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    | sort u =>
      refine specR_ifI _ _ rfl (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw) (fun _ => ?_)
      refine specR_ifI _ _ rfl (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw) (fun _ => ?_)
      refine specR_ifI _ _ rfl (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw) (fun _ => ?_)
      refine specR_ifI _ _ rfl (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw) (fun _ => ?_)
      refine specR_ifI _ _ rfl (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw) (fun _ => ?_)
      exact specR_returnI (vv pH) (Enc.idxW h) (by simp +decide [Env.kill, ctxEnv, goParams, Env.get]) (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    | const nm us =>
      refine specR_ifI _ _ rfl (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw) (fun _ => ?_)
      refine specR_ifI _ _ rfl (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw) (fun _ => ?_)
      refine specR_ifI _ _ rfl (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw) (fun _ => ?_)
      refine specR_ifI _ _ rfl (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw) (fun _ => ?_)
      refine specR_ifI _ _ rfl (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw) (fun _ => ?_)
      exact specR_returnI (vv pH) (Enc.idxW h) (by simp +decide [Env.kill, ctxEnv, goParams, Env.get]) (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    | lit l =>
      refine specR_ifI _ _ rfl (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw) (fun _ => ?_)
      refine specR_ifI _ _ rfl (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw) (fun _ => ?_)
      refine specR_ifI _ _ rfl (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw) (fun _ => ?_)
      refine specR_ifI _ _ rfl (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw) (fun _ => ?_)
      refine specR_ifI _ _ rfl (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw) (fun _ => ?_)
      exact specR_returnI (vv pH) (Enc.idxW h) (by simp +decide [Env.kill, ctxEnv, goParams, Env.get]) (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    | app a b =>
      refine specR_ifI _ _ rfl (fun _ => ?_) (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw)
      refine appF_spec ra C hok (bodyF C) hc n ih' r us am h c ham hc63 P ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a b
        (wordsAt_mem0 _ _ _ _) (wordsAt_mem1 _ _ _ _ _) <;> simp +decide [Env.kill, ctxEnv, goParams, Env.get]
    | lam ty bd =>
      refine specR_ifI _ _ rfl (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw) (fun _ => ?_)
      refine specR_ifI _ _ rfl (fun _ => ?_) (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw)
      refine specR_congr (m' := foldArmLam r us am n h c ty bd) rfl ?_
      refine specR_congr (by rw [foldArmLam]) ?_
      refine bindF_spec ra C hok (bodyF C) hc n ih' r us am h c ham hc63 P ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ty bd fInternLam
        internLamE (fun x e1 e2 t b hx h1 h2 hk => specR_internLamI ra hok hc.l.internLam x e1 e2 t b hx h1 h2 hk)
        (wordsAt_mem0 _ _ _ _) (wordsAt_mem1 _ _ _ _ _) <;> simp +decide [Env.kill, ctxEnv, goParams, Env.get]
    | forallE ty bd =>
      refine specR_ifI _ _ rfl (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw) (fun _ => ?_)
      refine specR_ifI _ _ rfl (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw) (fun _ => ?_)
      refine specR_ifI _ _ rfl (fun _ => ?_) (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw)
      refine specR_congr (m' := foldArmForallE r us am n h c ty bd) rfl ?_
      refine specR_congr (by rw [foldArmForallE]) ?_
      refine bindF_spec ra C hok (bodyF C) hc n ih' r us am h c ham hc63 P ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ty bd fInternForallE
        internForallEE (fun x e1 e2 t b hx h1 h2 hk => specR_internForallEI ra hok hc.l.internForallE x e1 e2 t b hx h1 h2 hk)
        (wordsAt_mem0 _ _ _ _) (wordsAt_mem1 _ _ _ _ _) <;> simp +decide [Env.kill, ctxEnv, goParams, Env.get]
    | letE ty vl bd =>
      refine specR_ifI _ _ rfl (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw) (fun _ => ?_)
      refine specR_ifI _ _ rfl (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw) (fun _ => ?_)
      refine specR_ifI _ _ rfl (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw) (fun _ => ?_)
      refine specR_ifI _ _ rfl (fun _ => ?_) (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw)
      refine letF_spec ra C hok (bodyF C) hc n ih' r us am h c ham hc63 P ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ty vl bd
        (wordsAt_mem0 _ _ _ _) (wordsAt_mem1 _ _ _ _ _) (wordsAt_mem2 _ _ _ _ _ _) <;> simp +decide [Env.kill, ctxEnv, goParams, Env.get]
    | proj nm i sub =>
      refine specR_ifI _ _ rfl (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw) (fun _ => ?_)
      refine specR_ifI _ _ rfl (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw) (fun _ => ?_)
      refine specR_ifI _ _ rfl (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw) (fun _ => ?_)
      refine specR_ifI _ _ rfl (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw) (fun _ => ?_)
      refine specR_ifI _ _ rfl (fun _ => ?_) (fun hw => by simp [ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw)
      unfold projF
      refine specR_loadI' lA1 _ (P + 0) (P + BitVec.ofNat 64 0) (Enc.idxW nm) (by decide) (by simp +decide [sev]) rfl
        (wordsAt_mem0 _ _ _ _) ?_
      refine specR_loadI' lA2 _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW sub) (by decide) (by simp +decide [sev]) rfl
        (wordsAt_mem1 _ _ _ _ _) ?_
      have hlen : (encEView (.proj nm i sub)).length = 2 + (Enc.limbs i).length := by
        simp [encEView, Enc.encProj]; omega
      by_cases i0 : i = 0
      · subst i0
        refine specR_ifI _ 1 (by simp +decide [sev, hlen, Enc.limbs, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun _ => ?_) (fun hw => absurd hw (by decide))
        refine specR_assignI lB (.const 0) 0 (by decide) rfl ?_
        exact projRestF_spec ra C hok (bodyF C) hc n ih' r us am h c ham hc63 nm 0 sub (by decide) (by simp +decide [Env.kill, ctxEnv, goParams, Env.get]) (by simp +decide [Env.kill, ctxEnv, goParams, Env.get]) (by simp +decide [Env.kill, ctxEnv, goParams, Env.get]) (by simp +decide [Env.kill, ctxEnv, goParams, Env.get]) (by simp +decide [Env.kill, ctxEnv, goParams, Env.get]) (by simp +decide [Env.kill, ctxEnv, goParams, Env.get]) (by simp +decide [Env.kill, ctxEnv, goParams, Env.get])
          (by simp +decide) (by simp +decide) (by simp)
      · by_cases ib : i < 2 ^ 64
        · have hl : Enc.limbs i = [BitVec.ofNat 64 i] := by rw [limbs_small i ib]; simp [i0]
          refine specR_ifI _ 0 (by simp +decide [sev, hlen, hl, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
            (fun hw => absurd rfl hw) (fun _ => ?_)
          refine specR_ifI _ 1 (by simp +decide [sev, hlen, hl, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
            (fun _ => ?_) (fun hw => absurd hw (by decide))
          refine specR_loadI' lB _ (P + 16) (P + BitVec.ofNat 64 16) (BitVec.ofNat 64 i) (by decide)
            (by simp +decide [sev]) rfl
            (by have := wordsAt_mem2 P (Enc.idxW nm) (Enc.idxW sub) (BitVec.ofNat 64 i) [] (M := [])
                simpa [encEView, Enc.encProj, hl] using this) ?_
          exact projRestF_spec ra C hok (bodyF C) hc n ih' r us am h c ham hc63 nm i sub ib (by simp +decide [Env.kill, ctxEnv, goParams, Env.get]) (by simp +decide [Env.kill, ctxEnv, goParams, Env.get]) (by simp +decide [Env.kill, ctxEnv, goParams, Env.get]) (by simp +decide [Env.kill, ctxEnv, goParams, Env.get]) (by simp +decide [Env.kill, ctxEnv, goParams, Env.get]) (by simp +decide [Env.kill, ctxEnv, goParams, Env.get]) (by simp +decide [Env.kill, ctxEnv, goParams, Env.get])
            (by simp +decide) (by simp +decide) (by simp)
        · have hl := limbs_len_ge2 i (by omega)
          have hlt : 2 + (Enc.limbs i).length < 2 ^ 61 := by rw [← hlen]; exact hsh
          have hn2 : BitVec.ofNat 64 (2 + (Enc.limbs i).length) ≠ 2#64 := by
            intro e; have := congrArg BitVec.toNat e; simp at this; omega
          have hn3 : BitVec.ofNat 64 (2 + (Enc.limbs i).length) ≠ 3#64 := by
            intro e; have := congrArg BitVec.toNat e; simp at this; omega
          refine specR_ifI _ 0 (by simp +decide [sev, hlen, hn2, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
            (fun hw => absurd rfl hw) (fun _ => ?_)
          refine specR_ifI _ 0 (by simp +decide [sev, hlen, hn3, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
            (fun hw => absurd rfl hw) (fun _ => specR_hangI)

end

end FP

namespace WC
open ConPanqueque.T.Ex ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.Knot
open ConPanqueque.T.ExL (pA)

-- The callee name `fFpf` is defined in `RuleBody.lean`.
def fpfParams : List MlS := [FP.pR, FP.pU, pA, pH, pD]

def fpfBody (C : Ctx) : ProgHOL 64 :=
  prologue fastLocals (clearCode (C.mg (.e .lift))
    (.seq (.call (some (some (.local, lW), none)) FP.fFold
        [vv FP.pR, vv FP.pU, vv pA, .const (BitVec.ofNat 64 coreWalkFuel), vv pH, vv pD])
      (clearCode (C.mg (.e .lift)) (.return (vv lW)))))

section
variable {σ : Type}

theorem fpf_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : FP.CodesF C (FP.bodyF C))
    (s : AState) (r : NIdx) (us : LsIdx) (rP : Nat) (e : EIdx) (k : Nat) (hrP : rP < 2 ^ 62) (hk : k < 2 ^ 62) :
    SpecR (σ := σ) (Pre C s (fpfParams.zip [Enc.idxW r, Enc.idxW us, BitVec.ofNat 64 rP, Enc.idxW e,
      BitVec.ofNat 64 k])) (fpfBody C) s (foldPrefixFast coreWalkFuel r us rP e k) (PostK C) := by
  refine specR_mono (R := PostE C) ?_ (fun _ h => h)
    (fun a w s' t ⟨hw, hsr⟩ => ⟨C.H, List.prefix_refl _, hw, hsr⟩)
  refine specR_prologue (postE_locals C) (Knot.params_none C fastLocals fpfParams _ (by decide) (by decide)) ?_
  refine specR_memoClearI hok .lift (by decide) liftClear ExL.liftClear_run (by decide) ?_
  refine specR_callNIM lW FP.fFold FP.goParams _ (FP.bodyF C) [Enc.idxW r, Enc.idxW us, BitVec.ofNat 64 rP,
      BitVec.ofNat 64 coreWalkFuel, Enc.idxW e, BitVec.ofNat 64 k] (by decide) rfl (by decide) hc.go
    ⟨by simp +decide [Env.kill, ctxEnv, fpfParams, Env.get], by simp +decide [Env.kill, ctxEnv, fpfParams, Env.get],
      by simp +decide [Env.kill, ctxEnv, fpfParams, Env.get], rfl,
      by simp +decide [Env.kill, ctxEnv, fpfParams, Env.get], by simp +decide [Env.kill, ctxEnv, fpfParams, Env.get], trivial⟩
    (PostE C) (fun _ _ _ _ hp => hp.2)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu FP.goParams _ rfl hlk)
      (FP.goF_spec ra C hok hc coreWalkFuel (by unfold coreWalkFuel; decide) r us rP e k _ hrP (by omega)))
    (fun x w s' st hp => ?_)
  obtain ⟨rfl, _⟩ := hp
  refine specR_memoClearI hok .lift (by decide) liftClear ExL.liftClear_run (by decide) ?_
  exact specR_returnI (vv lW) (Enc.idxW x) (by simp +decide [Env.kill])
    (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end WC

end ConPanqueque.T
