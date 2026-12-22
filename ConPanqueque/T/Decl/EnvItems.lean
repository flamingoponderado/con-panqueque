import ConPanqueque.T.Decl.Variants
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# Shape tests of stored constants

`cstWords(n, tag)` looks up the constant `n` and writes its number of level parameters, its first level
parameter and its type into a cell (`CstW`); a constant that is absent, or not of the kind `tag` (`6`: any), has
`2^63` parameters.  The guards of the byte array and string certificates are chains of such lookups, each
followed by a test of the words (`it0P`, `itAP`, `it1P`).
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.Decl.Gen
open ConPanqueque.V.Enc

set_option autoImplicit false

def egX := ofString "eg_x"
def egG := ofString "eg_g"
def egP := ofString "eg_p"
def egR := ofString "eg_r"
def egN := ofString "eg_n"
def egT := ofString "eg_t"
def egC := ofString "eg_c"
def egV := ofString "eg_v"
def egA := ofString "eg_a"
def egB := ofString "eg_b"
def fCw := ofString "cstWords"

def noneW : BitVec 64 := BitVec.ofNat 64 (2 ^ 63)

def cwParams : List MlS := [egX, egG]
def cwNone (C : Ctx) : ProgHOL 64 := alloc3 C egC (.const noneW) (.const 0) (.const 0) (.return (vv egC))
def cwRest (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local egN (.load .one (.op .add [vv egP, .const 16]))) <|
  .seq (.assign .local egT (.load .one (.op .add [vv egP, .const 24]))) <|
  .seq (.assign .local egR (.load .one (vv egN))) <|
  .ite (.cmp .equal (vv egR) (.const 0)) (alloc3 C egC (vv egR) (.const 0) (vv egT) (.return (vv egC))) <|
  .seq (.assign .local egV (.load .one (.op .add [vv egN, .const 8]))) <|
  alloc3 C egC (vv egR) (vv egV) (vv egT) (.return (vv egC))
def cwBody (C : Ctx) : ProgHOL 64 := prologue [egP, egR, egN, egT, egC, egV] <|
  envFindP C egP (vv egX) <|
  .ite (.cmp .equal (vv egP) (.const 0)) (cwNone C) <|
  .seq (.assign .local egP (.op .sub [vv egP, .const 1])) <|
  .seq (.assign .local egR (.load .one (vv egP))) <|
  .ite (.cmp .equal (vv egG) (.const 6)) (cwRest C) <|
  .ite (.cmp .equal (vv egR) (vv egG)) (cwRest C) (cwNone C)

/-- The constant, where it has the kind `tg`. -/
def onTag (tg : Nat) : Option IConstantInfo → Option IConstantInfo
  | some c => if tg = 6 ∨ UD.ciTag c = tg then some c else none
  | none => none

/-- The number of level parameters and the type, as words. -/
def W0 : Option IConstantInfo → BitVec 64 → BitVec 64 → Prop
  | none, n, _ => n = noneW
  | some c, n, ty => n = BitVec.ofNat 64 c.toConstantVal.levelParams.length ∧ c.toConstantVal.levelParams.length < 2 ^ 62 ∧
      ty = Enc.idxW c.toConstantVal.type

def CstW (HB : BitVec 64) (H : List (BitVec 64)) (w : BitVec 64) (ci : Option IConstantInfo) : Prop :=
  ∃ o n p ty, w = HB + BitVec.ofNat 64 (8 * o) ∧ H[o]? = some n ∧ H[o + 1]? = some p ∧ H[o + 2]? = some ty ∧ W0 ci n ty ∧
    ∀ c q, ci = some c → c.toConstantVal.levelParams = [q] → p = Enc.idxW q

section
variable {σ : Type}

theorem specR_cwRet {C : Ctx} (hok : CtxOK C) {H : List (BitVec 64)} {s : AState} {Γ : Env} {M : Mem} {D : List MlS}
    (hD : egC ∈ D) {ci : Option IConstantInfo} {d : Option IConstantInfo} (e1 e2 e3 : ExpHOL 64) (n p ty : BitVec 64)
    (h1 : ∀ v, sev ((egC, v) :: Γ) e1 = some n) (h2 : ∀ v, sev ((egC, v) :: Γ) e2 = some p)
    (h3 : ∀ v, sev ((egC, v) :: Γ) e3 = some ty) (hw : W0 ci n ty)
    (hq : ∀ c q, ci = some c → c.toConstantVal.levelParams = [q] → p = Enc.idxW q) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) (alloc3 C egC e1 e2 e3 (.return (vv egC))) s (pure d)
      (PostQ (ctxH C H) (fun _ w H' => CstW C.HB H' w ci)) := by
  refine specR_alloc3I (ctxOK_H hok H) egC e1 e2 e3 n p ty hD h1 h2 h3 (fun H3 ws hp3 hws => ?_)
  obtain ⟨g0, g1, g2⟩ := img3_get H3 ws n p ty hws
  have h4 := img3_prefix H3 ws n p ty hws
  exact specR_returnI _ (cellA C H3.length) (by simp; rfl) (fun t ht =>
    ⟨_, (hp3 : H <+: H3).trans h4, ⟨H3.length, n, p, ty, rfl, g0, g1, g2, hw, hq⟩, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

theorem cw_fn {C : Ctx} (hok : CtxOK C) (mg : C.code.lookup fMemoGet = some ([(pG, .one), (pLen, .one)], memoGetBody, .one))
    (mp : C.code.lookup fMemoProbe = some ([(pG, .one), (pLen, .one)], memoProbeBody, .one))
    (hc : C.code.lookup fCw = some (cwParams.map (fun p => (p, ShapeHOL.one)), cwBody C, .one)) (H : List (BitVec 64))
    (n : NIdx) (tg : Nat) (ht : tg < 2 ^ 63) :
    Fn (σ := σ) (ctxH C H) fCw [Enc.idxW n, BitVec.ofNat 64 tg] (pure (onTag tg (C.fe.find? n)))
      (PostQ (ctxH C H) (fun _ w H' => CstW C.HB H' w (onTag tg (C.fe.find? n)))) := by
  refine fn_of cwParams _ hc (by decide) rfl (fun s => ?_)
  refine specR_prologue (fun _ _ _ _ _ ⟨H', hp, hl, hsr⟩ => ⟨H', hp, hl, sr_of_eq hsr rfl rfl rfl rfl⟩)
    (Knot.params_none _ _ cwParams _ (by decide) (by decide)) ?_
  have hokH := ctxOK_H hok H
  refine specR_envFindI (C := ctxH C H) hokH mg mp egP _ n (by decide) (by simp +decide [Env.get, cwParams, ctxEnv])
    (by simp +decide [Env.get, cwParams, ctxEnv]) ?_
  have hrel := find_rel hokH n
  have hnone : ∀ (Γ : Env) (M : Mem), SpecR (σ := σ) (Inv (ctxH C H) s Γ M (ctxLocals ++ [egP, egR, egN, egT, egC, egV]))
      (cwNone C) s (pure none) (PostQ (ctxH C H) (fun _ w H' => CstW C.HB H' w none)) := fun Γ M =>
    specR_cwRet hok (by decide) _ _ _ noneW 0 0 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl (fun _ _ h => by cases h)
  revert hrel
  rcases hfind : (ctxH C H).fe.find? n with _ | ci
  · intro hrel; simp only at hrel
    have hf : C.fe.find? n = none := hfind
    rw [hrel, hf]
    refine specR_ifI _ 1 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
      (fun h => absurd h (by decide))
    exact hnone _ _
  intro ⟨o, hm, hci⟩
  have hf : C.fe.find? n = some ci := hfind
  rw [hm, hf]
  refine specR_atEntry fun t ht0 => ?_
  have hlen : ci.toConstantVal.levelParams.length < 2 ^ 62 := by
    obtain ⟨-, ⟨w, -, ol, -, hbl⟩, -⟩ := hci.1
    have h1 := blkAt_len (H := C.EH) (o := ol) hbl
    have h2 : C.EH.length ≤ C.EN := ht0.sr.env.1.len
    have h3 := hok.envLay
    simp only [List.length_map] at h1
    have h4 : (ctxH C H).EH = C.EH := rfl
    have h5 : (ctxH C H).EN = C.EN := rfl
    omega
  have hoE : o < (ctxH C H).EN := Nat.lt_of_lt_of_le (cie_lt hci) ht0.sr.env.1.len
  refine specR_ifI _ 0 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact ecell_succ_ne hokH hoE)
    (fun h => absurd rfl h) (fun _ => ?_)
  refine specR_assignI egP _ (ecell C o) (by decide) (by simp [sev, optWG]; exact ecell_succ_sub C o) ?_
  refine specR_envLoadI (C := ctxH C H) egR (vv egP) o _ (by decide) (by simp; rfl) (UD.cie_tag hci) ?_
  obtain ⟨-, ⟨wl, hwl, ol, hwo, hbl⟩, hty⟩ := hci.1
  -- the constant's words
  have hrest : ∀ (Γ : Env) (M : Mem), Γ.get egP = some (ecell C o) →
      SpecR (σ := σ) (Inv (ctxH C H) s Γ M (ctxLocals ++ [egP, egR, egN, egT, egC, egV])) (cwRest C) s (pure (some ci))
        (PostQ (ctxH C H) (fun _ w H' => CstW C.HB H' w (some ci))) := fun Γ M gP => by
    unfold cwRest
    refine specR_envLoadI (C := ctxH C H) egN _ (o + 2) _ (by decide)
      (by simp only [sev, sev_vv, gP]; exact congrArg some (ecell_add C o 2)) (by simpa [Nat.add_assoc] using hwl) ?_
    refine specR_envLoadI (C := ctxH C H) egT _ (o + 3) _ (by decide)
      (by simp +decide [sev, Env.get_cons, gP]; exact ecell_add C o 3) (by simpa [Nat.add_assoc] using hty) ?_
    refine specR_envLoadI (C := ctxH C H) egR (vv egN) ol _ (by decide) (by simp +decide [Env.get_cons]; exact hwo) hbl.1 ?_
    simp only [List.length_map]
    by_cases h0 : ci.toConstantVal.levelParams.length = 0
    · refine specR_ifZ egR (by simp [h0]) ?_
      exact specR_cwRet hok (by decide) _ _ _ _ 0 _ (fun _ => by simp +decide [Env.get_cons]) (fun _ => rfl)
        (fun _ => by simp +decide [Env.get_cons]) ⟨rfl, hlen, rfl⟩
        (fun c q hc' hq => by cases hc'; rw [hq] at h0; simp at h0)
    · refine specR_ifNZ egR (w := BitVec.ofNat 64 ci.toConstantVal.levelParams.length) (by simp) ?_ ?_
      · intro e; have := congrArg BitVec.toNat e; simp at this; omega
      refine specR_envLoadI (C := ctxH C H) egV _ (ol + 1) (Enc.idxW (ci.toConstantVal.levelParams[0]'(by omega))) (by decide)
        (by simp +decide [sev, Env.get_cons, hwo]; exact ecell_add C ol 1)
        (by have := hbl.2 0 (by simp; omega); simpa using this) ?_
      exact specR_cwRet hok (by decide) _ _ _ _ (Enc.idxW (ci.toConstantVal.levelParams[0]'(by omega))) _
        (fun _ => by simp +decide [Env.get_cons]) (fun _ => by simp +decide [Env.get_cons])
        (fun _ => by simp +decide [Env.get_cons]) ⟨rfl, hlen, rfl⟩
        (fun c q hc' hq => by cases hc'; simp [hq])
  have hct : UD.ciTag ci < 2 ^ 64 := by cases ci <;> simp [UD.ciTag]
  refine specR_ifI _ (boolW (tg == 6)) (by
      simp +decide only [sev, sev_vv, Env.get, cwParams, ctxEnv]
      exact congrArg some (eq_w (by omega) (by decide))) (fun h => ?_) (fun h => ?_)
  · have e : tg = 6 := by revert h; by_cases e : tg = 6 <;> simp [boolW, e]
    rw [show onTag tg (some ci) = some ci from by simp [onTag, e]]
    exact hrest _ _ (by simp +decide [Env.get_cons])
  have e : tg ≠ 6 := by intro e; simp [boolW, e] at h
  refine specR_ifI _ (boolW (UD.ciTag ci == tg)) (by
      simp +decide only [sev, sev_vv, Env.get, cwParams, ctxEnv]
      exact congrArg some (eq_w hct (by omega))) (fun h => ?_) (fun h => ?_)
  · have e : UD.ciTag ci = tg := by revert h; by_cases e : UD.ciTag ci = tg <;> simp [boolW, e]
    rw [show onTag tg (some ci) = some ci from by simp [onTag, e]]
    exact hrest _ _ (by simp +decide [Env.get_cons])
  · have e' : UD.ciTag ci ≠ tg := by intro e; simp [boolW, e] at h
    rw [show onTag tg (some ci) = none from by simp [onTag, e, e']]
    exact hnone _ _

end

/-! ## The items -/

def egL : List MlS := [egA, egB, egC, egN, egT, egR]

/-- The words of the constant at pin `i`, its cell in `egC`. -/
def cwP (C : Ctx) (i tg : Nat) (rest : ProgHOL 64) : ProgHOL 64 :=
  ldP C egC i <| callX egC fCw [vv egC, .const (BitVec.ofNat 64 tg)] <| ldC egN egC 0 <| ldC egT egC 2 rest

/-- The test `f(n, type)`. -/
def it0P (C : Ctx) (i tg : Nat) (f : MlS) (rest : ProgHOL 64) : ProgHOL 64 :=
  cwP C i tg <| callX egR f [vv egN, vv egT] <| orF egR rest
/-- The test `f(n, type, pin a, pin b)`. -/
def itAP (C : Ctx) (i tg : Nat) (f : MlS) (a b : Nat) (rest : ProgHOL 64) : ProgHOL 64 :=
  cwP C i tg <| ldP C egA a <| ldP C egB b <| callX egR f [vv egN, vv egT, vv egA, vv egB] <| orF egR rest
/-- The test `f(1, block, type)` of a constant with one level parameter. -/
def it1P (C : Ctx) (i : Nat) (f : MlS) (rest : ProgHOL 64) : ProgHOL 64 :=
  cwP C i 6 <| .ite (.cmp .equal (vv egN) (.const 1)) (callX egR f [vv egN, vv egC, vv egT] <| orF egR rest)
    (.return (.const 0))
/-- The constant is stored. -/
def itSP (C : Ctx) (i : Nat) (rest : ProgHOL 64) : ProgHOL 64 :=
  ldP C egC i <| envFindP C egR (vv egC) <| orF egR rest

/-- `f(n, type, ex)` is the test `t`, which looks only at constants of kind `tg`. -/
def Sh0 (σ : Type) (C : Ctx) (f : MlS) (ex : List (BitVec 64)) (t : Option IConstantInfo → AM Bool) (tg : Nat) : Prop :=
  ∀ H, C.H <+: H → ∀ ci n ty, W0 (onTag tg ci) n ty → Fn (σ := σ) (ctxH C H) f ([n, ty] ++ ex) (t ci) (PostB (ctxH C H))

/-- `f(1, block, type)` is the test `t` at a constant with one level parameter; `t` is false elsewhere. -/
structure Sh1 (σ : Type) (C : Ctx) (f : MlS) (t : Option IConstantInfo → AM Bool) : Prop where
  one : ∀ H, C.H <+: H → ∀ c q o, c.toConstantVal.levelParams = [q] → BlkAt H o [Enc.idxW q] →
    Fn (σ := σ) (ctxH C H) f [1, cellA C o, Enc.idxW c.toConstantVal.type] (t (some c)) (PostB (ctxH C H))
  no : ∀ ci, (∀ c, ci = some c → c.toConstantVal.levelParams.length ≠ 1) → t ci = pure false

structure ItCodes (C : Ctx) : Prop where
  mg : C.code.lookup fMemoGet = some ([(pG, .one), (pLen, .one)], memoGetBody, .one)
  mp : C.code.lookup fMemoProbe = some ([(pG, .one), (pLen, .one)], memoProbeBody, .one)
  cw : C.code.lookup fCw = some (cwParams.map (fun p => (p, ShapeHOL.one)), cwBody C, .one)

/-- The locals the items keep. -/
def KeepE (Γ' Γ : Env) : Prop := ∀ x, x ∉ egL → Γ'.get x = Γ.get x

theorem KeepE.refl (Γ : Env) : KeepE Γ Γ := fun _ _ => rfl
theorem KeepE.cons {Γ' Γ : Env} (h : KeepE Γ' Γ) (y : MlS) (v : BitVec 64) (hy : y ∈ egL) : KeepE ((y, v) :: Γ') Γ :=
  fun x hx => by
    have hne : y ≠ x := fun e => hx (by rw [← e]; exact hy)
    rw [get_cons_ne hne.symm]; exact h x hx

section
variable {σ : Type}

/-- The constant's words, then the rest; the twin has read the pin and looked the constant up. -/
theorem specR_cwI {α : Type} {C : Ctx} (hok : CtxOK C) (hc : ItCodes C) {H0 : List (BitVec 64)} {s : AState} {Γ : Env}
    {D : List MlS} (hD : ∀ x, x ∈ egL → x ∈ D) {M : Mem} {rest : ProgHOL 64} (i tg : Nat) (hi : i < pinCount) (ht : tg < 2 ^ 63)
    {k : NIdx → AM α} {R : α → BitVec 64 → AState → PState σ → Prop}
    (hk : ∀ H' Γ' o n p ty s', H0 <+: H' → KeepE Γ' Γ → Γ'.get egC = some (cellA C o) → Γ'.get egN = some n →
      Γ'.get egT = some ty → H'[o]? = some n → H'[o + 1]? = some p → H'[o + 2]? = some ty →
      W0 (onTag tg (C.fe.find? C.pins.names[i]!)) n ty →
      (∀ c q, onTag tg (C.fe.find? C.pins.names[i]!) = some c → c.toConstantVal.levelParams = [q] → p = Enc.idxW q) →
      SpecR (Inv (ctxH C H') s' Γ' [] D) rest s' (k C.pins.names[i]!) R) :
    SpecR (Inv (ctxH C H0) s Γ M D) (cwP C i tg rest) s (pinAt i >>= k) R := by
  unfold cwP
  have hP : PinsFull C.pins := hok.pinsRel.1
  refine specR_atEntry fun t ht0 => ?_
  refine specR_runBind (pinAt_ok hP i hi s ht0.sr.pins) ?_
  refine specR_ldPI (C := ctxH C H0) egC (hD _ (by decide)) i _ (name_cell (ctxOK_H hok H0) i hi) ?_
  refine specR_fnN (C := ctxH C H0) (cw_fn hok hc.mg hc.mp hc.cw H0 C.pins.names[i]! tg ht) egC _ (hD _ (by decide))
    ⟨by simp; rfl, rfl, trivial⟩ (fun a w s1 H1 hp1 hw => ?_)
  obtain ⟨o, n, p, ty, rfl, g0, g1, g2, hw, hq⟩ := hw
  refine specR_ldCI (C := ctxH C H1) egN egC o 0 _ (hD _ (by decide)) get_cons_eq g0 ?_
  refine specR_ldCI (C := ctxH C H1) egT egC o 2 _ (hD _ (by decide)) (by rw [get_cons_ne (by decide)]; exact get_cons_eq) g2 ?_
  exact hk H1 _ o n p ty s1 hp1
    ((((KeepE.refl Γ).cons _ _ (by decide)).cons _ _ (by decide)).cons _ _ (by decide) |>.cons _ _ (by decide))
    (by rw [get_cons_ne (by decide), get_cons_ne (by decide)]; exact get_cons_eq)
    (by rw [get_cons_ne (by decide)]; exact get_cons_eq) get_cons_eq g0 g1 g2 hw hq

/-- What an item leaves to its continuation. -/
def ItK (C : Ctx) (H Hr : List (BitVec 64)) (Γ : Env) (D : List MlS) (rest : ProgHOL 64) (k : AM Bool) : Prop :=
  ∀ H' Γ' s', H <+: H' → KeepE Γ' Γ → SpecR (σ := σ) (Inv (ctxH C H') s' Γ' [] D) rest s' k (PostB (ctxH C Hr))

theorem specR_it0I {C : Ctx} (hok : CtxOK C) (hc : ItCodes C) {Hr H : List (BitVec 64)} (h0 : C.H <+: H) (hr : Hr <+: H)
    {s : AState} {Γ : Env} {D : List MlS} (hD : ∀ x, x ∈ egL → x ∈ D) {M : Mem} {rest : ProgHOL 64} (i tg : Nat)
    (hi : i < pinCount) (ht : tg < 2 ^ 63) {f : MlS} {t : Option IConstantInfo → AM Bool} (hf : Sh0 σ C f [] t tg)
    {fe' : IFEnv} (he : fe'.find? C.pins.names[i]! = C.fe.find? C.pins.names[i]!) {k : AM Bool}
    (hk : ItK (σ := σ) C H Hr Γ D rest k) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) (it0P C i tg f rest) s
      (pinAt i >>= fun n => t (fe'.find? n) >>= fun b => if (!b) = true then pure false else k) (PostB (ctxH C Hr)) := by
  refine specR_cwI hok hc hD i tg hi ht (fun H1 Γ1 o n p ty s1 hp1 hG gC gN gT _ _ _ hw _ => ?_)
  rw [he]
  refine specR_fnB (C := ctxH C H1) (hf H1 (h0.trans hp1) _ n ty hw) egR _ (hD _ (by decide))
    ⟨(sev_vv _ _).trans gN, (sev_vv _ _).trans gT, trivial⟩ (fun b s2 H2 hp2 => ?_)
  refine specR_guardNI (C := C) (hr.trans (List.IsPrefix.trans hp1 hp2)) egR get_cons_eq (fun _ => ?_)
  exact hk H2 _ s2 (List.IsPrefix.trans hp1 hp2) (hG.cons _ _ (by decide))

theorem specR_itAI {C : Ctx} (hok : CtxOK C) (hc : ItCodes C) {Hr H : List (BitVec 64)} (h0 : C.H <+: H) (hr : Hr <+: H)
    {s : AState} {Γ : Env} {D : List MlS} (hD : ∀ x, x ∈ egL → x ∈ D) {M : Mem} {rest : ProgHOL 64} (i tg a b : Nat)
    (hi : i < pinCount) (ht : tg < 2 ^ 63) (ha : a < pinCount) (hb : b < pinCount) {f : MlS}
    {t : Option IConstantInfo → AM Bool} (hf : Sh0 σ C f [Enc.idxW C.pins.names[a]!, Enc.idxW C.pins.names[b]!] t tg)
    {fe' : IFEnv} (he : fe'.find? C.pins.names[i]! = C.fe.find? C.pins.names[i]!) {k : AM Bool}
    (hk : ItK (σ := σ) C H Hr Γ D rest k) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) (itAP C i tg f a b rest) s
      (pinAt i >>= fun n => t (fe'.find? n) >>= fun b => if (!b) = true then pure false else k) (PostB (ctxH C Hr)) := by
  refine specR_cwI hok hc hD i tg hi ht (fun H1 Γ1 o n p ty s1 hp1 hG gC gN gT _ _ _ hw _ => ?_)
  rw [he]
  refine specR_ldPI (C := ctxH C H1) egA (hD _ (by decide)) a _ (name_cell (ctxOK_H hok H1) a ha) ?_
  refine specR_ldPI (C := ctxH C H1) egB (hD _ (by decide)) b _ (name_cell (ctxOK_H hok H1) b hb) ?_
  refine specR_fnB (C := ctxH C H1) (hf H1 (h0.trans hp1) _ n ty hw) egR _ (hD _ (by decide))
    ⟨by simp +decide [Env.get_cons, gN], by simp +decide [Env.get_cons, gT], by simp +decide [Env.get_cons]; rfl,
      by simp +decide [Env.get_cons]; rfl, trivial⟩ (fun b s2 H2 hp2 => ?_)
  refine specR_guardNI (C := C) (hr.trans (List.IsPrefix.trans hp1 hp2)) egR get_cons_eq (fun _ => ?_)
  exact hk H2 _ s2 (List.IsPrefix.trans hp1 hp2)
    (((hG.cons _ _ (by decide)).cons _ _ (by decide)).cons _ _ (by decide))

theorem specR_it1I {C : Ctx} (hok : CtxOK C) (hc : ItCodes C) {Hr H : List (BitVec 64)} (h0 : C.H <+: H) (hr : Hr <+: H)
    {s : AState} {Γ : Env} {D : List MlS} (hD : ∀ x, x ∈ egL → x ∈ D) {M : Mem} {rest : ProgHOL 64} (i : Nat)
    (hi : i < pinCount) {f : MlS} {t : Option IConstantInfo → AM Bool} (hf : Sh1 σ C f t)
    {fe' : IFEnv} (he : fe'.find? C.pins.names[i]! = C.fe.find? C.pins.names[i]!) {k : AM Bool}
    (hk : ItK (σ := σ) C H Hr Γ D rest k) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) (it1P C i f rest) s
      (pinAt i >>= fun n => t (fe'.find? n) >>= fun b => if (!b) = true then pure false else k) (PostB (ctxH C Hr)) := by
  refine specR_cwI hok hc hD i 6 hi (by decide) (fun H1 Γ1 o n p ty s1 hp1 hG gC gN gT g0 g1 g2 hw hq => ?_)
  rw [he]
  have hon : ∀ x, onTag 6 x = x := fun x => by cases x <;> simp [onTag]
  rw [hon] at hw hq
  generalize C.fe.find? C.pins.names[i]! = ci at hw hq
  have hfalse : (∀ c, ci = some c → c.toConstantVal.levelParams.length ≠ 1) → n ≠ 1 →
      SpecR (σ := σ) (Inv (ctxH C H1) s1 Γ1 [] D) (.ite (.cmp .equal (vv egN) (.const 1))
        (callX egR f [vv egN, vv egC, vv egT] <| orF egR rest) (.return (.const 0))) s1
        (t ci >>= fun b => if (!b) = true then pure false else k) (PostB (ctxH C Hr)) := fun hne hn => by
    rw [hf.no ci hne]
    refine specR_ifI _ 0 (by simp [sev, gN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hn) (fun h => absurd rfl h) (fun _ => ?_)
    exact specR_retF (C := ctxH C Hr) H1 (hr.trans hp1)
  cases ci with
  | none =>
    refine hfalse (fun c h => by cases h) ?_
    rw [show n = noneW from hw]; decide
  | some c =>
    obtain ⟨hn, hlen, hty⟩ := hw
    by_cases hl : c.toConstantVal.levelParams.length = 1
    · obtain ⟨q, hq1⟩ : ∃ q, c.toConstantVal.levelParams = [q] := by
        match h : c.toConstantVal.levelParams, hl with
        | [q], _ => exact ⟨q, rfl⟩
      have hpq := hq c q rfl hq1
      subst hpq
      have hn1 : n = 1 := by rw [hn, hl]; rfl
      subst hn1
      subst hty
      refine specR_ifI _ 1 (by simp [sev, gN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
      refine specR_fnB (C := ctxH C H1) (hf.one H1 (h0.trans hp1) c q o hq1 ⟨g0, fun j hj => by
          have : j = 0 := by simpa using hj
          subst this; simpa using g1⟩) egR _ (hD _ (by decide))
        ⟨(sev_vv _ _).trans gN, (sev_vv _ _).trans gC, (sev_vv _ _).trans gT, trivial⟩ (fun b s2 H2 hp2 => ?_)
      refine specR_guardNI (C := C) (hr.trans (List.IsPrefix.trans hp1 hp2)) egR get_cons_eq (fun _ => ?_)
      exact hk H2 _ s2 (List.IsPrefix.trans hp1 hp2) (hG.cons _ _ (by decide))
    · refine hfalse (fun c' h => by cases h; exact hl) ?_
      rw [hn]; intro e; apply hl
      have := congrArg BitVec.toNat e; simp at this; omega

theorem specR_itSI {C : Ctx} (hok : CtxOK C) (hc : ItCodes C) {Hr H : List (BitVec 64)} (hr : Hr <+: H)
    {s : AState} {Γ : Env} {D : List MlS} (hD : ∀ x, x ∈ egL → x ∈ D) {M : Mem} {rest : ProgHOL 64} (i : Nat)
    (hi : i < pinCount) (hkb : Γ.get lKb = some C.KB) {k : Bool → AM Bool} (hkf : k false = pure false)
    (hk : ItK (σ := σ) C H Hr Γ D rest (k true)) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) (itSP C i rest) s (k (C.fe.find? C.pins.names[i]!).isSome) (PostB (ctxH C Hr)) := by
  have hokH := ctxOK_H hok H
  unfold itSP
  refine specR_ldPI (C := ctxH C H) egC (hD _ (by decide)) i _ (name_cell hokH i hi) ?_
  refine specR_envFindI (C := ctxH C H) hokH hc.mg hc.mp egR _ C.pins.names[i]! (hD _ (by decide)) get_cons_eq
    (by rw [get_cons_ne (by decide)]; exact hkb) ?_
  have hrel := find_rel hokH C.pins.names[i]!
  revert hrel
  rcases hfind : (ctxH C H).fe.find? C.pins.names[i]! with _ | ci
  · intro hrel; simp only at hrel
    have hf : C.fe.find? C.pins.names[i]! = none := hfind
    rw [hrel, hf, show k (none : Option IConstantInfo).isSome = pure false from hkf]
    exact specR_ifZ egR get_cons_eq (specR_retF (C := ctxH C Hr) H hr)
  intro ⟨o, hm, hci⟩
  have hf : C.fe.find? C.pins.names[i]! = some ci := hfind
  rw [hm, hf]
  refine specR_atEntry fun t ht0 => ?_
  have hoE : o < (ctxH C H).EN := Nat.lt_of_lt_of_le (cie_lt hci) ht0.sr.env.1.len
  refine specR_ifNZ egR (w := ecell C o + 1) get_cons_eq (ecell_succ_ne hokH hoE) ?_
  exact hk H _ s (List.prefix_refl _) (((KeepE.refl Γ).cons _ _ (by decide)).cons _ _ (by decide))

end

end ConPanqueque.T.Decl
