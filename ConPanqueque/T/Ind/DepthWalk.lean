import ConPanqueque.T.Ind.NestOcc
import ConPanqueque.T.Core.HMemoW

/-!
# `depth`: the longest root-to-leaf path, memoised (the fuel of the positivity walk)

The twin's `HashMap` memo kept as a word-valued hashed memo (`HMemoW.lean`) keyed by `(handle, 0)`, written in
place above the walk's context image (an association list, whose lookup is linear, made the walk
quadratic: `perf/prop-struct-projections` 35.3 → 33.3 ms).  Pancake hangs once a depth reaches `2^62 - 1`
(soundness only).
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

def dptM := ofString "dpt_m"
def dptX := ofString "dpt_x"
def dptA1 := ofString "dpt_a1"
def dptA2 := ofString "dpt_a2"
def dptA3 := ofString "dpt_a3"
def dptQ := ofString "dpt_q"
def dptY := ofString "dpt_y"
def dptZ := ofString "dpt_z"
def dptV := ofString "dpt_v"
def dptM1 := ofString "dpt_m1"
def dptM2 := ofString "dpt_m2"
def dptM3 := ofString "dpt_m3"
def dptW := ofString "dpt_w"
def dptR := ofString "dpt_r"
def fDepth := ofString "depthGo"

def dptParams : List MlS := [pFu, pH, dptM]
def dptLocals : List MlS := gaaLocals ++ [dptX, dptA1, dptA2, dptA3, dptQ, dptY, dptZ, dptV, dptM1, dptM2, dptM3, dptW,
  dptR]

def dptRet (C : Ctx) (r : ExpHOL 64) (m : MlS) : ProgHOL 64 := alloc2 C dptR r (vv m) (.return (vv dptR))

def dptCall (child memo y m' : MlS) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.call (some (some (.local, dptQ), none)) fDepth [.op .sub [vv pFu, .const 1], vv child, vv memo])
  (.seq (.assign .local y (.load .one (vv dptQ)))
  (.seq (.assign .local m' (.load .one (.op .add [vv dptQ, .const 8]))) rest))

def dptSet (C : Ctx) (m : MlS) : ProgHOL 64 :=
  .seq (.call (some (some (.local, dptM3), none)) fHmi [vv m, vv pH, .const 0, vv dptW]) (dptRet C (vv dptW) dptM3)

/-- `W + 1` memoised, hanging at the bound. -/
def dptInc (C : Ctx) (m : MlS) : ProgHOL 64 :=
  .ite (.cmp .notLower (vv dptW) (.const (BitVec.ofNat 64 (2 ^ 62 - 1)))) hang
    (.seq (.assign .local dptW (.op .add [vv dptW, .const 1])) (dptSet C m))

/-- `W := max a b`, then `rest`. -/
def maxInto (a b : MlS) (rest : ProgHOL 64) : ProgHOL 64 :=
  .ite (.cmp .lower (vv a) (vv b)) (.seq (.assign .local dptW (vv b)) rest) (.seq (.assign .local dptW (vv a)) rest)

def dptBin (C : Ctx) : ProgHOL 64 :=
  dptCall dptA1 dptM dptY dptM1 (dptCall dptA2 dptM1 dptZ dptM2 (maxInto dptY dptZ (dptInc C dptM2)))

def dptLet (C : Ctx) : ProgHOL 64 :=
  dptCall dptA1 dptM dptY dptM1 (dptCall dptA2 dptM1 dptZ dptM2 (dptCall dptA3 dptM2 dptV dptM1
    (maxInto dptY dptZ (.seq (.assign .local dptY (vv dptW)) (maxInto dptY dptV (dptInc C dptM1))))))

def dptProj (C : Ctx) : ProgHOL 64 :=
  dptCall dptA2 dptM dptY dptM1 (.seq (.assign .local dptW (vv dptY)) (dptInc C dptM1))

def dptMemo (C : Ctx) (arm : ProgHOL 64) : ProgHOL 64 :=
  .seq (.call (some (some (.local, dptX), none)) fHml [vv dptM, vv pH, .const 0])
  (.ite (.cmp .equal (vv dptX) (.const 0)) arm
    (.seq (.assign .local dptX (.op .sub [vv dptX, .const 1])) (dptRet C (vv dptX) dptM)))

def dptNode (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local dptA1 (.load .one (vv lRp)))
  (.seq (.assign .local dptA2 (.load .one (.op .add [vv lRp, .const 8])))
  (.ite (.cmp .equal (vv lDg) (.const 7))
    (.seq (.assign .local dptA3 (.load .one (.op .add [vv lRp, .const 16]))) (dptMemo C (dptLet C)))
  (.ite (.cmp .equal (vv lDg) (.const 9)) (dptMemo C (dptProj C)) (dptMemo C (dptBin C)))))

def dptBody (C : Ctx) : ProgHOL 64 := prologue dptLocals
  (.ite (.cmp .equal (vv pFu) (.const 0)) hang
  (.seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv pH)) (.seq eViewP
  (.ite (.cmp .lower (vv lDg) (.const 4)) (dptRet C (.const 1) dptM)
  (.ite (.cmp .equal (vv lDg) (.const 8)) (dptRet C (.const 1) dptM) (dptNode C)))))))

/-- The code `depthGo` runs. -/
structure DPTCodes (C : Ctx) : Prop where
  self : C.code.lookup fDepth = some (dptParams.map (fun p => (p, ShapeHOL.one)), dptBody C, .one)
  ml : C.code.lookup WC.fMl = some (WC.mlParams.map (fun p => (p, ShapeHOL.one)), WC.mlBody, .one)
  hml : C.code.lookup fHml = some (hmlParams.map (fun p => (p, ShapeHOL.one)), hmlBody, .one)
  hmi : C.code.lookup fHmi = some (hmiParams.map (fun p => (p, ShapeHOL.one)), hmiBody C, .one)

/-! ## The memo as a hashed memo `EIdx → Nat`

Keyed by `(handle, 0)`, the depth as its word (every depth below `2^62`), written in place above the walk's
context image `C.H` (so the walk's post is relative to its context). -/

/-- The memo `memo` as a hashed memo at `p` above the base image `Hb`. -/
def MwnRepB (C : Ctx) (Hb H : List (BitVec 64)) (p : BitVec 64) (memo : Std.HashMap EIdx Nat) : Prop :=
  ∃ fm, HMW Hb.length C H p fm ∧ (∀ h : EIdx, fm (Enc.idxW h, 0) = (memo[h]?).map (BitVec.ofNat 64)) ∧
    ∀ (h : EIdx) (v : Nat), memo[h]? = some v → v < 2 ^ 62

/-- The memo above the context image `C.H`. -/
abbrev MwnRep (C : Ctx) (H : List (BitVec 64)) (p : BitVec 64) (memo : Std.HashMap EIdx Nat) : Prop :=
  MwnRepB C C.H H p memo

theorem mwnRepB_empty (C : Ctx) (Hb H : List (BitVec 64)) : MwnRepB C Hb H 0 ∅ :=
  ⟨fun _ => none, hm_emptyW _ C H, fun h => by simp, fun h v hv => by simp at hv⟩

theorem mwnRepB_mono {C : Ctx} {Hb H H' : List (BitVec 64)} (hp : H <+: H') {p : BitVec 64}
    {memo : Std.HashMap EIdx Nat} (h : MwnRepB C Hb H p memo) : MwnRepB C Hb H' p memo :=
  let ⟨fm, hm, he, hb⟩ := h; ⟨fm, hm_monoW hp hm, he, hb⟩

theorem mwnRep_insert {C : Ctx} {Hb H : List (BitVec 64)} {p' : BitVec 64} {memo : Std.HashMap EIdx Nat}
    {fm : BitVec 64 × BitVec 64 → Option (BitVec 64)}
    (he : ∀ h : EIdx, fm (Enc.idxW h, 0) = (memo[h]?).map (BitVec.ofNat 64))
    (hb : ∀ (h : EIdx) (v : Nat), memo[h]? = some v → v < 2 ^ 62) (h : EIdx) (r : Nat) (hr : r < 2 ^ 62)
    (hm : HMW Hb.length C H p' (hmUpdW fm (Enc.idxW h, 0) (BitVec.ofNat 64 r))) :
    MwnRepB C Hb H p' (memo.insert h r) := by
  refine ⟨_, hm, fun h' => ?_, fun h' v hv => ?_⟩
  · rw [Std.HashMap.getElem?_insert]
    unfold hmUpdW
    by_cases e : h = h'
    · subst e; simp
    · have : ¬ ((Enc.idxW h', (0 : BitVec 64)) = (Enc.idxW h, 0)) := by
        simp only [Prod.mk.injEq, and_true]
        intro e1; exact e (Enc.idxW_inj e1).symm
      rw [if_neg this, he h']
      have e2 : (h == h') = false := by simpa using e
      simp [e2]
  · rw [Std.HashMap.getElem?_insert] at hv
    by_cases e : h = h'
    · subst e; simp at hv; omega
    · have e2 : (h == h') = false := by simpa using e
      simp only [e2, Bool.false_eq_true, ite_false] at hv
      exact hb h' v hv

theorem mwnRep_val {memo : Std.HashMap EIdx Nat}
    {fm : BitVec 64 × BitVec 64 → Option (BitVec 64)}
    (he : ∀ h : EIdx, fm (Enc.idxW h, 0) = (memo[h]?).map (BitVec.ofNat 64))
    (hb : ∀ (h : EIdx) (v : Nat), memo[h]? = some v → v < 2 ^ 62) (h : EIdx) :
    ∀ v, fm (Enc.idxW h, 0) = some v → v + 1 ≠ 0 := by
  intro v hv
  rw [he h] at hv
  cases hm : memo[h]? with
  | none => rw [hm] at hv; cases hv
  | some r =>
    rw [hm] at hv; cases hv
    have hr := hb h r hm
    intro e; have := congrArg BitVec.toNat e; simp [BitVec.toNat_add] at this; omega

section
variable {σ : Type}

/-- **Memo lookup**: `x := hmemoLookup(m, h, 0)`, its answer `optWG ofNat memo[h]?`. -/
theorem specR_mwnLookI {α : Type} {C : Ctx} (hok : CtxOK C)
    (hcl : C.code.lookup WC.fMl = some (WC.mlParams.map (fun p => (p, ShapeHOL.one)), WC.mlBody, .one))
    (hc : C.code.lookup fHml = some (hmlParams.map (fun p => (p, ShapeHOL.one)), hmlBody, .one))
    {Hb H : List (BitVec 64)} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {k : Option Nat → AM α} {R : α → BitVec 64 → AState → PState σ → Prop}
    (x m hv : MlS) (h : EIdx) (mw : BitVec 64) (memo : Std.HashMap EIdx Nat) (hm : MwnRepB C Hb H mw memo) (hx : x ∈ D)
    (gM : Γ.get m = some mw) (gH : Γ.get hv = some (Enc.idxW h))
    (hk : SpecR (Inv (ctxH C H) s ((x, optWG (BitVec.ofNat 64) memo[h]?) :: Γ) [] D) rest s (k memo[h]?) R) :
    SpecR (Inv (ctxH C H) s Γ M D) (.seq (.call (some (some (.local, x), none)) fHml [vv m, vv hv, .const 0]) rest) s
      (k memo[h]?) R := by
  obtain ⟨fm, hfm, he, hb⟩ := hm
  refine specR_callPure (C := ctxH C H) x fHml hmlParams [vv m, vv hv, .const 0] hmlBody
    [mw, Enc.idxW h, 0] (fm (Enc.idxW h, 0)) (by decide) rfl hx hc
    ⟨by simp [sev, gM], by simp [sev, gH], rfl, trivial⟩
    (PostWVW (ctxH C H) s) (fun o w s' H' => w = optWG id o ∧ H' = H)
    (fun o w s' st ⟨h1, h2, h3⟩ => ⟨H, List.prefix_refl _, ⟨h2, rfl⟩, by subst h1; exact h3⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu hmlParams _ rfl hlk)
      (hml_specMW C hok hcl hc Hb.length (Enc.idxW h) 0 H mw fm s hfm (mwnRep_val he hb h)))
    (fun w H' _ ⟨hw, hH'⟩ => ?_)
  subst hw; subst H'
  have e : optWG id (fm (Enc.idxW h, 0)) = optWG (BitVec.ofNat 64) memo[h]? := by
    rw [he h]; cases memo[h]? <;> rfl
  rw [e]
  exact hk

/-- **Memo insert**: `t := hmemoInsert(m, h, 0, w)`, the memo with `h ↦ r` above `Hb`. -/
theorem specR_mwnSetI {α : Type} {C : Ctx} (hok : CtxOK C)
    (hcm : C.code.lookup fHmi = some (hmiParams.map (fun p => (p, ShapeHOL.one)), hmiBody C, .one))
    {Hb H : List (BitVec 64)} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {k : AM α} {R : α → BitVec 64 → AState → PState σ → Prop}
    (t m hv w : MlS) (h : EIdx) (r : Nat) (hr : r < 2 ^ 62) (mw : BitVec 64) (memo : Std.HashMap EIdx Nat)
    (hm : MwnRepB C Hb H mw memo) (hbH : Hb <+: H) (ht : t ∈ D)
    (gM : Γ.get m = some mw) (gH : Γ.get hv = some (Enc.idxW h)) (gW : Γ.get w = some (BitVec.ofNat 64 r))
    (hk : ∀ (H' : List (BitVec 64)) (mw' : BitVec 64), Hb <+: H' → MwnRepB C Hb H' mw' (memo.insert h r) →
      SpecR (Inv (ctxH C H') s ((t, mw') :: Γ) [] D) rest s k R) :
    SpecR (Inv (ctxH C H) s Γ M D)
      (.seq (.call (some (some (.local, t), none)) fHmi [vv m, vv hv, .const 0, vv w]) rest) s k R := by
  obtain ⟨fm, hfm, he, hb⟩ := hm
  refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => k) (by simp) ?_
  refine specR_callNIA (C := ctxH C H) t fHmi hmiParams [vv m, vv hv, .const 0, vv w] (hmiBody C)
    [mw, Enc.idxW h, 0, BitVec.ofNat 64 r] (by decide) rfl ht hcm
    ⟨by simp [sev, gM], by simp [sev, gH], rfl, by simp [sev, gW], trivial⟩
    (PostHIW C Hb.length H s fm (Enc.idxW h, 0) (BitVec.ofNat 64 r))
    (fun _ w s' H' => s' = s ∧ H.length ≤ H'.length ∧ (∀ j, j < Hb.length → H'[j]? = H[j]?) ∧
      HMW Hb.length C H' w (hmUpdW fm (Enc.idxW h, 0) (BitVec.ofNat 64 r)))
    (fun _ w s' st ⟨h1, H', h2, h3, h4, h5⟩ => ⟨H', ⟨h1, h2, h3, h4⟩, by subst h1; exact h5⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu hmiParams _ rfl hlk)
      (hmi_specW C hok Hb.length _ _ (BitVec.ofNat 64 r) H mw fm s hfm hbH.length_le))
    (fun _ w s' H' ⟨hs', _, hag, hm'⟩ => ?_)
  subst hs'
  exact hk H' w (prefix_of_agree hbH (Nat.le_refl _) hag) (mwnRep_insert he hb h r hr hm')

theorem dpt_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ dptLocals → (ctxEnv C ++ dptParams.zip vals).get x = none :=
  Knot.params_none C dptLocals dptParams vals (by decide) (by decide)

/-- The walk's answer: a pair `[depth, memo]`, the hashed memo represented above `C.H`. -/
def PostDW (C : Ctx) (r : Nat × Std.HashMap EIdx Nat) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H' op mw', C.H <+: H' ∧ w = cellA C op ∧ H'[op]? = some (BitVec.ofNat 64 r.1) ∧ r.1 < 2 ^ 62 ∧
    H'[op + 1]? = some mw' ∧ MwnRep C H' mw' r.2 ∧ SR (ctxH C H') s' st

theorem postDW_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostDW C a w s' st → PostDW C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', op, mw', hp, hw, h1, hb, h2, h3, hs⟩ =>
    ⟨H', op, mw', hp, hw, h1, hb, h2, h3, sr_of_eq hs rfl rfl rfl rfl⟩

theorem dpt_ret (C : Ctx) (hok : CtxOK C) {s : AState} {Γ : Env} {M : Mem} (H : List (BitVec 64)) (hbH : C.H <+: H)
    (r : ExpHOL 64) (d : Nat) (hd : d < 2 ^ 62) (m : MlS) (mw : BitVec 64) (memo : Std.HashMap EIdx Nat)
    (hm : MwnRep C H mw memo) (hr : ∀ v, sev ((dptR, v) :: Γ) r = some (BitVec.ofNat 64 d))
    (gM : ∀ v, sev ((dptR, v) :: Γ) (vv m) = some mw) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M (ctxLocals ++ dptLocals)) (dptRet C r m) s (pure (d, memo))
      (PostDW C) := by
  unfold dptRet
  refine specR_alloc2I (ctxOK_H hok H) dptR r (vv m) (BitVec.ofNat 64 d) mw (by decide) hr gM (fun H2 ws hp2 hws => ?_)
  obtain ⟨g0, g1⟩ := img2_get H2 ws (BitVec.ofNat 64 d) mw hws
  have h2 := img2_prefix H2 ws (BitVec.ofNat 64 d) mw hws
  exact specR_returnI (vv dptR) (cellA C H2.length) (by simp [sev, Env.get_cons]; rfl) (fun t ht =>
    ⟨_, H2.length, mw, hbH.trans ((hp2 : H <+: H2).trans h2), rfl, g0, hd, g1,
      mwnRepB_mono ((hp2 : H <+: H2).trans h2) hm, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

/-- Memoise `h ↦ d` (in `dptW`) over the memo in `m`, and return. -/
theorem dpt_set (C : Ctx) (hok : CtxOK C) (hc : DPTCodes C) {s : AState} {Γ : Env} {M : Mem} (H : List (BitVec 64))
    (h : EIdx) (d : Nat) (hd : d < 2 ^ 62) (m : MlS) (mw : BitVec 64) (memo : Std.HashMap EIdx Nat) (hbH : C.H <+: H)
    (hm : MwnRep C H mw memo) (gH : Γ.get pH = some (Enc.idxW h)) (gW : Γ.get dptW = some (BitVec.ofNat 64 d))
    (gM : Γ.get m = some mw) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M (ctxLocals ++ dptLocals)) (dptSet C m) s (pure (d, memo.insert h d))
      (PostDW C) := by
  unfold dptSet
  refine specR_mwnSetI hok hc.hmi dptM3 m pH dptW h d hd mw memo hm hbH (by decide) gM gH gW (fun H' mw' hp' hm' => ?_)
  exact dpt_ret C hok H' hp' (vv dptW) d hd dptM3 mw' (memo.insert h d) hm'
    (fun _ => by simp only [sev, sev_vv, Env.get_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact gW)
    (fun _ => by simp only [sev, sev_vv, Env.get_cons]; rw [if_neg (by decide)]; simp)

/-- `W + 1`, memoised (the bound's hang aside). -/
theorem dpt_inc (C : Ctx) (hok : CtxOK C) (hc : DPTCodes C) {s : AState} {Γ : Env} {M : Mem} (H : List (BitVec 64))
    (h : EIdx) (d : Nat) (hd : d < 2 ^ 62) (m : MlS) (mw : BitVec 64) (memo : Std.HashMap EIdx Nat) (hbH : C.H <+: H)
    (hm : MwnRep C H mw memo) (gH : Γ.get pH = some (Enc.idxW h)) (gW : Γ.get dptW = some (BitVec.ofNat 64 d))
    (gM : Γ.get m = some mw) (hmt : m ≠ dptW) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M (ctxLocals ++ dptLocals)) (dptInc C m) s
      (pure (d + 1, memo.insert h (d + 1))) (PostDW C) := by
  unfold dptInc
  have hlt := ConPanqueque.T.Decl.nd_lt_iff d (2 ^ 62 - 1) (by omega) (by omega)
  have e1 : BitVec.ofNat 64 d + 1 = BitVec.ofNat 64 (d + 1) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  by_cases hb : d < 2 ^ 62 - 1
  · refine specR_ifI _ 0 (by simp only [sev, sev_vv]; simp +decide [gW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; omega)
      (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_assignI dptW _ (BitVec.ofNat 64 (d + 1)) (by decide)
      (by simp [sev, gW]; exact e1) ?_
    exact dpt_set C hok hc H h (d + 1) (by omega) m mw memo hbH hm
      (by simp only [Env.get_cons]; rw [if_neg (by decide)]; exact gH)
      (by simp [Env.get_cons]) (by simp only [Env.get_cons]; rw [if_neg hmt]; exact gM)
  · refine specR_ifI _ 1 (by simp only [sev, sev_vv]; simp +decide [gW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; omega)
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
theorem max_into {β : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {rest : ProgHOL 64} {m : AM β}
    {R : β → BitVec 64 → AState → PState σ → Prop} (a b : MlS) (x y : Nat) (hx : x < 2 ^ 62) (hy : y < 2 ^ 62)
    (ga : Γ.get a = some (BitVec.ofNat 64 x)) (gb : Γ.get b = some (BitVec.ofNat 64 y))
    (hk : SpecR (Inv C s ((dptW, BitVec.ofNat 64 (max x y)) :: Γ) M (ctxLocals ++ dptLocals)) rest s m R) :
    SpecR (Inv C s Γ M (ctxLocals ++ dptLocals)) (maxInto a b rest) s m R := by
  unfold maxInto
  have hlt := ConPanqueque.T.Decl.nd_lt_iff x y (by omega) (by omega)
  by_cases hl : x < y
  · refine specR_ifI _ 1 (by simp only [sev, sev_vv]; simp +decide [ga, gb, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlt.mpr hl])
      (fun _ => ?_) (fun h => absurd h (by decide))
    rw [show max x y = y by omega] at hk
    exact specR_assignI dptW _ _ (by decide) (by simp [sev, gb]) hk
  · refine specR_ifI _ 0 (by simp only [sev, sev_vv]; simp +decide [ga, gb, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlt.not.mpr hl])
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [show max x y = x by omega] at hk
    exact specR_assignI dptW _ _ (by decide) (by simp [sev, ga]) hk

/-- The walk at fuel `n`, from any heap above the context image. -/
def DPRec (C : Ctx) (n : Nat) : Prop :=
  ∀ (h : EIdx) (memo : Std.HashMap EIdx Nat) (mw : BitVec 64) (H : List (BitVec 64)) (s : AState), C.H <+: H →
    MwnRep C H mw memo →
    SpecR (σ := σ) (Pre (ctxH C H) s (dptParams.zip [BitVec.ofNat 64 n, Enc.idxW h, mw])) (dptBody C) s
      (depthGo memo n h) (PostDW C)

theorem dpt_call {β : Type} (C : Ctx) (hc : DPTCodes C) (n : Nat) (ih : DPRec (σ := σ) C n)
    {s : AState} {Γ : Env} {M : Mem} {rest : ProgHOL 64} {k : Nat × Std.HashMap EIdx Nat → AM β}
    {R : β → BitVec 64 → AState → PState σ → Prop} (H : List (BitVec 64)) (hp : C.H <+: H)
    (child memo y m' : MlS)
    (hx : y ∈ ctxLocals ++ dptLocals ∧ m' ∈ ctxLocals ++ dptLocals)
    (hne : y ≠ dptQ ∧ m' ≠ dptQ ∧ m' ≠ y)
    (c : EIdx) (memo0 : Std.HashMap EIdx Nat) (mw : BitVec 64) (hm : MwnRep C H mw memo0)
    (gF : Γ.get pFu = some (BitVec.ofNat 64 (n + 1))) (gC : Γ.get child = some (Enc.idxW c))
    (gM : Γ.get memo = some mw)
    (hk : ∀ (r : Nat × Std.HashMap EIdx Nat) (H' : List (BitVec 64)) (op : Nat) (mw' : BitVec 64) (s' : AState),
      C.H <+: H' → r.1 < 2 ^ 62 → MwnRep C H' mw' r.2 →
      SpecR (Inv (ctxH C H') s' ((m', mw') :: (y, BitVec.ofNat 64 r.1) :: (dptQ, cellA C op) :: Γ) []
        (ctxLocals ++ dptLocals)) rest s' (k r) R) :
    SpecR (Inv (ctxH C H) s Γ M (ctxLocals ++ dptLocals)) (dptCall child memo y m' rest) s
      (depthGo memo0 n c >>= k) R := by
  unfold dptCall
  refine specR_callNIA (C := ctxH C H) dptQ fDepth dptParams [.op .sub [vv pFu, .const 1], vv child, vv memo]
    (dptBody C) [BitVec.ofNat 64 n, Enc.idxW c, mw] (by decide) rfl (by decide) hc.self
    ⟨by simp only [sev, sev_vv, gF]; simp; exact ofNat_succ_sub_one n, by simp [sev, gC], by simp [sev, gM], trivial⟩
    (PostDW C) (fun r w _ H' => C.H <+: H' ∧ ∃ op mw', w = cellA C op ∧ H'[op]? = some (BitVec.ofNat 64 r.1) ∧
      r.1 < 2 ^ 62 ∧ H'[op + 1]? = some mw' ∧ MwnRep C H' mw' r.2)
    (fun r w s' st ⟨H', op, mw', hp', hw, h1, hb, h2, h3, hsr⟩ => ⟨H', ⟨hp', op, mw', hw, h1, hb, h2, h3⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu dptParams _ rfl hlk) (ih c memo0 mw H s hp hm))
    (fun r w s1 H1 ⟨hp1, op, mw', hw, h1, hb, h2, h3⟩ => ?_)
  subst hw
  refine UD.specR_heapLoadI' (C := ctxH C H1) y (vv dptQ) op _ h1 hx.1 (by simp [sev, Env.get_cons]; rfl) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H1) m' _ (op + 1) _ h2 hx.2
    (by simp only [sev, sev_vv, Env.get_cons, if_neg (show dptQ ≠ y from fun e => hne.1 e.symm), if_true]; simp; exact cellA_add8 C op) ?_
  exact hk r H1 op mw' s1 hp1 hb h3

end

section
variable {σ : Type}

set_option maxHeartbeats 16000000 in
/-- **`depthGo`**. -/
theorem dpt_spec (C : Ctx) (hok : CtxOK C) (hc : DPTCodes C) : ∀ n, n < 2 ^ 64 → DPRec (σ := σ) C n := by
  intro n
  induction n with
  | zero =>
    intro _ h memo mw H s hp hm
    refine specR_prologue (postDW_locals _) (dpt_none _ _) ?_
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, dptParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
  | succ n ih =>
    intro hn h memo mw H s hp hm
    have ih' := ih (by omega)
    refine specR_prologue (postDW_locals _) (dpt_none _ _) ?_
    have hne : BitVec.ofNat 64 (n + 1) ≠ 0#64 := ofNat_ne_zero (n + 1) (by omega) hn
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, dptParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hne])
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [depthGo]
    refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [Env.get, dptParams, ctxEnv] <;> rfl) ?_
    refine specR_assignI lDh (vv pH) (Enc.idxW h) (by decide) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) ?_
    refine ConPanqueque.T.Big.specR_viewP h (by simp) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv] <;> rfl)
      (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv] <;> rfl) (by decide) (fun v P hv htn hlen => ?_)
    refine specR_runBind (show ConRon.Arena.view h s = .ok (v, s) by rw [view_run, hv]) ?_
    have hleaf : ∀ (Γ : Env) (M : Mem), Γ.get dptM = some mw →
        SpecR (σ := σ) (Inv (ctxH C H) s Γ M (ctxLocals ++ dptLocals)) (dptRet C (.const 1) dptM) s (pure (1, memo))
          (PostDW C) := fun Γ M gM =>
      dpt_ret C hok H hp (.const 1) 1 (by decide) dptM mw memo hm (fun _ => by simp [sev])
        (fun _ => by simp only [sev, sev_vv, Env.get_cons]; rw [if_neg (by decide)]; exact gM)
    have hmemo : ∀ (arm : ProgHOL 64) (mnone : AM (Nat × Std.HashMap EIdx Nat)) (Γ : Env) (M : Mem),
        Γ.get dptM = some mw → Γ.get pH = some (Enc.idxW h) →
        (memo[h]? = none → SpecR (σ := σ) (Inv (ctxH C H) s ((dptX, 0) :: Γ) [] (ctxLocals ++ dptLocals)) arm s mnone
          (PostDW C)) →
        SpecR (σ := σ) (Inv (ctxH C H) s Γ M (ctxLocals ++ dptLocals)) (dptMemo C arm) s
          (match memo[h]? with
            | some r => pure (r, memo)
            | none => mnone) (PostDW C) := by
      intro arm mnone Γ M gM gH harm
      unfold dptMemo
      refine specR_mwnLookI (k := fun o => match o with | some r => pure (r, memo) | none => mnone)
        hok hc.ml hc.hml dptX dptM pH h mw memo hm (by decide) gM gH ?_
      obtain ⟨fm, hfm, he, hbd⟩ := id hm
      rcases hfo : memo[h]? with _ | r
      · refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun _ => ?_) (fun h => absurd h (by decide))
        exact harm hfo
      have hrb : r < 2 ^ 62 := hbd h r hfo
      have hr1 : BitVec.ofNat 64 r + 1 ≠ 0#64 := by
        intro e; have := congrArg BitVec.toNat e; simp [BitVec.toNat_add] at this; omega
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hr1)
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_assignI dptX _ (BitVec.ofNat 64 r) (by decide)
        (by simp +decide [sev, Env.get_cons, optWG]; exact BitVec.add_sub_cancel _ _) ?_
      exact dpt_ret C hok H hp (vv dptX) r hrb dptM mw memo hm (fun _ => by simp +decide [sev, Env.get_cons])
        (fun _ => by simp +decide [sev, Env.get_cons, gM])
    cases v with
    | bvar i =>
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      exact hleaf _ _ (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv])
    | fvar i ty =>
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      exact hleaf _ _ (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv])
    | sort u =>
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      exact hleaf _ _ (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv])
    | const c us =>
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      exact hleaf _ _ (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv])
    | lit l =>
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      exact hleaf _ _ (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv])
    | app a b =>
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      unfold dptNode
      refine specR_loadI' dptA1 (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW a) (by decide) (by simp [sev, Env.get_cons])
        (by simp) (by simpa [encEView, Enc.encApp] using wordsAt_mem0 P (Enc.idxW a) [Enc.idxW b] []) ?_
      refine specR_loadI' dptA2 _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW b) (by decide) (by simp +decide [sev, Env.get_cons])
        rfl (by simpa [encEView, Enc.encApp] using wordsAt_mem1 P (Enc.idxW a) (Enc.idxW b) [] []) ?_
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine hmemo _ _ _ _ (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (fun _ => ?_)
      unfold dptBin
      simp only [bind_assoc]
      refine dpt_call C hc n ih' H hp dptA1 dptM dptY dptM1 (by decide) (by decide) a memo mw hm
        (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (fun r1 H1 op1 mw1 s1 hp1 hb1 hm1 => ?_)
      obtain ⟨d1, m1⟩ := r1
      have hb1' : d1 < 2 ^ 62 := hb1
      try simp only [pure_bind]
      refine dpt_call C hc n ih' H1 hp1 dptA2 dptM1 dptZ dptM2 (by decide) (by decide) b m1 mw1 hm1
        (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (fun r2 H2 op2 mw2 s2 hp2 hb2 hm2 => ?_)
      obtain ⟨d2, m2⟩ := r2
      have hb2' : d2 < 2 ^ 62 := hb2
      try simp only [pure_bind]
      refine max_into dptY dptZ d1 d2 hb1' hb2' (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) ?_
      exact dpt_inc C hok hc H2 h (max d1 d2) (by omega) dptM2 mw2 m2 hp2 hm2 (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by decide)
    | lam a b =>
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      unfold dptNode
      refine specR_loadI' dptA1 (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW a) (by decide) (by simp [sev, Env.get_cons])
        (by simp) (by simpa [encEView, Enc.encBind] using wordsAt_mem0 P (Enc.idxW a) [Enc.idxW b] []) ?_
      refine specR_loadI' dptA2 _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW b) (by decide) (by simp +decide [sev, Env.get_cons])
        rfl (by simpa [encEView, Enc.encBind] using wordsAt_mem1 P (Enc.idxW a) (Enc.idxW b) [] []) ?_
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine hmemo _ _ _ _ (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (fun _ => ?_)
      unfold dptBin
      simp only [bind_assoc]
      refine dpt_call C hc n ih' H hp dptA1 dptM dptY dptM1 (by decide) (by decide) a memo mw hm
        (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (fun r1 H1 op1 mw1 s1 hp1 hb1 hm1 => ?_)
      obtain ⟨d1, m1⟩ := r1
      have hb1' : d1 < 2 ^ 62 := hb1
      try simp only [pure_bind]
      refine dpt_call C hc n ih' H1 hp1 dptA2 dptM1 dptZ dptM2 (by decide) (by decide) b m1 mw1 hm1
        (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (fun r2 H2 op2 mw2 s2 hp2 hb2 hm2 => ?_)
      obtain ⟨d2, m2⟩ := r2
      have hb2' : d2 < 2 ^ 62 := hb2
      try simp only [pure_bind]
      refine max_into dptY dptZ d1 d2 hb1' hb2' (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) ?_
      exact dpt_inc C hok hc H2 h (max d1 d2) (by omega) dptM2 mw2 m2 hp2 hm2 (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by decide)
    | forallE a b =>
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      unfold dptNode
      refine specR_loadI' dptA1 (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW a) (by decide) (by simp [sev, Env.get_cons])
        (by simp) (by simpa [encEView, Enc.encBind] using wordsAt_mem0 P (Enc.idxW a) [Enc.idxW b] []) ?_
      refine specR_loadI' dptA2 _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW b) (by decide) (by simp +decide [sev, Env.get_cons])
        rfl (by simpa [encEView, Enc.encBind] using wordsAt_mem1 P (Enc.idxW a) (Enc.idxW b) [] []) ?_
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine hmemo _ _ _ _ (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (fun _ => ?_)
      unfold dptBin
      simp only [bind_assoc]
      refine dpt_call C hc n ih' H hp dptA1 dptM dptY dptM1 (by decide) (by decide) a memo mw hm
        (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (fun r1 H1 op1 mw1 s1 hp1 hb1 hm1 => ?_)
      obtain ⟨d1, m1⟩ := r1
      have hb1' : d1 < 2 ^ 62 := hb1
      try simp only [pure_bind]
      refine dpt_call C hc n ih' H1 hp1 dptA2 dptM1 dptZ dptM2 (by decide) (by decide) b m1 mw1 hm1
        (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (fun r2 H2 op2 mw2 s2 hp2 hb2 hm2 => ?_)
      obtain ⟨d2, m2⟩ := r2
      have hb2' : d2 < 2 ^ 62 := hb2
      try simp only [pure_bind]
      refine max_into dptY dptZ d1 d2 hb1' hb2' (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) ?_
      exact dpt_inc C hok hc H2 h (max d1 d2) (by omega) dptM2 mw2 m2 hp2 hm2 (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by decide)
    | letE ty v b =>
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      unfold dptNode
      refine specR_loadI' dptA1 (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW ty) (by decide) (by simp [sev, Env.get_cons])
        (by simp) (by simpa [encEView, Enc.encLet] using wordsAt_mem0 P (Enc.idxW ty) [Enc.idxW v, Enc.idxW b] []) ?_
      refine specR_loadI' dptA2 _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW v) (by decide) (by simp +decide [sev, Env.get_cons])
        rfl (by simpa [encEView, Enc.encLet] using wordsAt_mem1 P (Enc.idxW ty) (Enc.idxW v) [Enc.idxW b] []) ?_
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      refine specR_loadI' dptA3 _ (P + 16) (P + BitVec.ofNat 64 16) (Enc.idxW b) (by decide) (by simp +decide [sev, Env.get_cons])
        rfl (by simpa [encEView, Enc.encLet] using wordsAt_mem2 P (Enc.idxW ty) (Enc.idxW v) (Enc.idxW b) [] []) ?_
      refine hmemo _ _ _ _ (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (fun _ => ?_)
      unfold dptLet
      simp only [bind_assoc]
      refine dpt_call C hc n ih' H hp dptA1 dptM dptY dptM1 (by decide) (by decide) ty memo mw hm
        (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (fun r1 H1 op1 mw1 s1 hp1 hb1 hm1 => ?_)
      obtain ⟨d1, m1⟩ := r1
      have hb1' : d1 < 2 ^ 62 := hb1
      try simp only [pure_bind]
      refine dpt_call C hc n ih' H1 hp1 dptA2 dptM1 dptZ dptM2 (by decide) (by decide) v m1 mw1 hm1
        (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (fun r2 H2 op2 mw2 s2 hp2 hb2 hm2 => ?_)
      obtain ⟨d2, m2⟩ := r2
      have hb2' : d2 < 2 ^ 62 := hb2
      try simp only [pure_bind]
      refine dpt_call C hc n ih' H2 hp2 dptA3 dptM2 dptV dptM1 (by decide) (by decide) b m2 mw2 hm2
        (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (fun r3 H3 op3 mw3 s3 hp3 hb3 hm3 => ?_)
      obtain ⟨d3, m3⟩ := r3
      have hb3' : d3 < 2 ^ 62 := hb3
      try simp only [pure_bind]
      refine max_into dptY dptZ d1 d2 hb1' hb2' (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) ?_
      refine specR_assignI dptY (vv dptW) (BitVec.ofNat 64 (max d1 d2)) (by decide) (by simp +decide [sev, Env.get_cons]) ?_
      refine max_into dptY dptV (max d1 d2) d3 (by omega) hb3' (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) ?_
      exact dpt_inc C hok hc H3 h (max (max d1 d2) d3) (by omega) dptM1 mw3 m3 hp3 hm3 (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by decide)
    | proj nm i e =>
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      unfold dptNode
      refine specR_loadI' dptA1 (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW nm) (by decide) (by simp [sev, Env.get_cons])
        (by simp) (by simpa [encEView, Enc.encProj] using wordsAt_mem0 P (Enc.idxW nm) (Enc.idxW e :: Enc.limbs i) []) ?_
      refine specR_loadI' dptA2 _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW e) (by decide) (by simp +decide [sev, Env.get_cons])
        rfl (by simpa [encEView, Enc.encProj] using wordsAt_mem1 P (Enc.idxW nm) (Enc.idxW e) (Enc.limbs i) []) ?_
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      refine hmemo _ _ _ _ (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (fun _ => ?_)
      unfold dptProj
      refine dpt_call C hc n ih' H hp dptA2 dptM dptY dptM1 (by decide) (by decide) e memo mw hm
        (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (fun r1 H1 op1 mw1 s1 hp1 hb1 hm1 => ?_)
      obtain ⟨d1, m1⟩ := r1
      have hb1' : d1 < 2 ^ 62 := hb1
      try simp only [pure_bind]
      refine specR_assignI dptW (vv dptY) (BitVec.ofNat 64 d1) (by decide) (by simp +decide [sev, Env.get_cons]) ?_
      exact dpt_inc C hok hc H1 h (d1) (by omega) dptM1 mw1 m1 hp1 hm1 (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, dptParams, ctxEnv]) (by decide)

end

end ConPanqueque.T.Ind
