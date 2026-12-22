import ConPanqueque.T.Decl.PinDec2
import ConPanqueque.T.Decl.OpAt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# The pin sets in the value heap: the operations and the sets
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.WC
open ConPanqueque.V.Enc
open ConPanqueque.Prelude (pRole tyOf tpOf skipI skipNI rangeTy rangeTp decOpsE decSetsI strLit roleOfStr PinOpI
  PinAccI skipI_ge skipI_le skipI_role skipNI_ge skipNI_le)

def opP (o : PinOpI) : OpPins := (o.pin, o.proofs, o.typePins)

theorem decOpsE_len (st : EStore) (ds : List IDeclaration) (e : Nat) :
    ∀ n j os, decOpsE st ds e n j = some os → os.length = n := by
  intro n
  induction n with
  | zero =>
    intro j os h; simp only [decOpsE] at h
    split at h
    · cases h; rfl
    · cases h
  | succ n ih =>
    intro j os h
    simp only [decOpsE] at h
    split at h
    · split at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨os', h', rfl⟩ := h
        simp [ih _ _ h']
      · cases h
    · cases h

/-- The finished set's rows are the decoded ones, once the `Char.ofNat` row repeats `String.ofList`'s pin. -/
theorem finish_some (a : PinAccI) (h : a.ops.length = 11)
    (h9 : (a.ops.map opP)[10]!.1 = (a.ops.map opP)[9]!.1) :
    ∃ p, a.finish = some p ∧ opsOf p = a.ops.map opP := by
  unfold PinAccI.finish
  match e : a.ops, h with
  | [dv, md, gc, la, lo, xo, sl, sr, sg, ol, cn], _ =>
    rw [e] at h9
    have h9' : cn.pin = ol.pin := h9
    exact ⟨_, rfl, by simp [opsOf, opP, h9']⟩

def alloc4P (C : Ctx) (x : MlS) (e0 e1 e2 e3 : ExpHOL 64) (rest : ProgHOL 64) : ProgHOL 64 :=
  allocP C x (.const 32) (.seq (.store (vv x) e0)
    (.seq (.store (.op .add [vv x, .const 8]) e1) (.seq (.store (.op .add [vv x, .const 16]) e2)
    (.seq (.store (.op .add [vv x, .const 24]) e3) rest))))

def img4P (H2 ws : List (BitVec 64)) (w0 w1 w2 w3 : BitVec 64) : List (BitVec 64) :=
  ((((H2 ++ ws).set H2.length w0).set (H2.length + 1) w1).set (H2.length + 2) w2).set (H2.length + 3) w3

section
variable {σ : Type}

theorem specR_alloc4P {α : Type} {C : Ctx} (hok : CtxOK C) {s : AState} {Γ : Env} {M : Mem} {D : List MlS}
    {rest : ProgHOL 64} {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (x : MlS)
    (e0 e1 e2 e3 : ExpHOL 64) (w0 w1 w2 w3 : BitVec 64) (hx : x ∈ D)
    (h0 : ∀ v, sev ((x, v) :: Γ) e0 = some w0) (h1 : ∀ v, sev ((x, v) :: Γ) e1 = some w1)
    (h2 : ∀ v, sev ((x, v) :: Γ) e2 = some w2) (h3 : ∀ v, sev ((x, v) :: Γ) e3 = some w3)
    (hk : ∀ (H2 ws : List (BitVec 64)), C.H <+: H2 → ws.length = 4 →
      SpecR (Inv (ctxH C (img4P H2 ws w0 w1 w2 w3)) s ((x, cellA C H2.length) :: Γ) [] D) rest s m R) :
    SpecR (Inv C s Γ M D) (alloc4P C x e0 e1 e2 e3 rest) s m R := by
  unfold alloc4P
  refine specR_allocI x _ 4 (by decide) hx (fun _ => rfl) (fun H2 ws hp hws hroom => ?_)
  refine specR_heapStoreI (ctxOK_H hok _) (vv x) e0 H2.length (by simp [ctxH, hws]) w0 (by simp [cellA, ctxH])
    (h0 _) ?_
  refine specR_heapStoreI (ctxOK_H hok _) _ e1 (H2.length + 1) (by simp [ctxH, hws]) w1
    (by simp [sev]; exact cellA_add_ofNat C H2.length 1) (h1 _) ?_
  refine specR_heapStoreI (ctxOK_H hok _) _ e2 (H2.length + 2) (by simp [ctxH, hws]) w2
    (by simp [sev]; exact cellA_add_ofNat C H2.length 2) (h2 _) ?_
  refine specR_heapStoreI (ctxOK_H hok _) _ e3 (H2.length + 3) (by simp [ctxH, hws]) w3
    (by simp [sev]; exact cellA_add_ofNat C H2.length 3) (h3 _) ?_
  exact hk H2 ws hp hws

theorem img4P_prefix (H2 ws : List (BitVec 64)) (w0 w1 w2 w3 : BitVec 64) (h : ws.length = 4) :
    H2 <+: img4P H2 ws w0 w1 w2 w3 :=
  prefix_of_get? (by simp [img4P, h]) (fun k hk => by
    simp only [img4P]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_append_left hk])

theorem img4P_get (H2 ws : List (BitVec 64)) (w0 w1 w2 w3 : BitVec 64) (h : ws.length = 4) :
    (img4P H2 ws w0 w1 w2 w3)[H2.length]? = some w0 ∧ (img4P H2 ws w0 w1 w2 w3)[H2.length + 1]? = some w1 ∧
    (img4P H2 ws w0 w1 w2 w3)[H2.length + 2]? = some w2 ∧ (img4P H2 ws w0 w1 w2 w3)[H2.length + 3]? = some w3 := by
  have hl : (H2 ++ ws).length = H2.length + 4 := by simp [h]
  simp only [img4P]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by omega)]
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp [hl]; omega)]
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp [hl]; omega)]
  · rw [List.getElem?_set_self (by simp [hl]; omega)]

end

def fOps := ofString "pinOps"
def fSets := ofString "pinSets"
def opParams : List MlS := [pdB, pdM, pdJ, pdE, pdN]
def setParams : List MlS := [pdB, pdM, pdJ]

def opsBody (C : Ctx) : ProgHOL 64 := prologue [pdX, pdE1, pdE2, pdP, pdT, pdQ, pdY, pdZ] <|
  .ite (.cmp .equal (vv pdN) (.const 0))
    (.ite (.cmp .equal (vv pdJ) (vv pdE)) (.return (.const 0)) hang) <|
  .ite (.cmp .lower (vv pdJ) (vv pdM))
    (callX pdX fRole [vv pdB, vv pdJ] <|
     .ite (.cmp .notEqual (vv pdX) (.const (BitVec.ofNat 64 2))) hang <|
     callX pdE1 fSkip [vv pdB, vv pdM, .op .add [vv pdJ, .const 1], .const 3] <|
     callX pdE2 fSkip [vv pdB, vv pdM, vv pdE1, .const 4] <|
     callX pdP fPrfs [vv pdB, .op .add [vv pdJ, .const 1], vv pdE1] <|
     callX pdT fTps [vv pdB, vv pdE1, vv pdE2] <|
     callX pdY fOps [vv pdB, vv pdM, vv pdE2, vv pdE, .op .sub [vv pdN, .const 1]] <|
     .seq (.assign .local pdQ (.load .one (slotE pdB pdJ))) <|
     .seq (.assign .local pdX (.load .one (.op .add [vv pdQ, .const 24]))) <|
     alloc4P C pdZ (vv pdX) (vv pdP) (vv pdT) (vv pdY) <| .return (vv pdZ))
    hang

def setsBody (C : Ctx) : ProgHOL 64 :=
  prologue [lFl, lDh, lDt, lDg, lDi, lRp, lRn, pdX, pdQ, pdT, pdE, pdO, pdY, pdZ] <|
  .ite (.cmp .lower (vv pdJ) (vv pdM))
    (callX pdX fRole [vv pdB, vv pdJ] <|
     .ite (.cmp .notEqual (vv pdX) (.const (BitVec.ofNat 64 1))) hang <|
     .seq (.assign .local pdQ (.load .one (slotE pdB pdJ))) <|
     .seq (.assign .local pdT (.load .one (.op .add [vv pdQ, .const 24]))) <|
     .seq (.assign .local lFl (vv lFle)) <| .seq (.assign .local lDh (vv pdT)) <| .seq eViewP <|
     .ite (.cmp .notEqual (vv lDg) (.const 8)) hang <|
     .seq (.assign .local pdX (.load .one (vv lRp))) <|
     .ite (.cmp .notEqual (vv pdX) (.const 1)) hang <|
     callX pdE fSkipN [vv pdB, vv pdM, .op .add [vv pdJ, .const 1]] <|
     callX pdO fOps [vv pdB, vv pdM, .op .add [vv pdJ, .const 1], vv pdE, .const 11] <|
     callX pdX fNth [vv pdO, .const 9] <| .seq (.assign .local pdX (.load .one (vv pdX))) <|
     callX pdQ fNth [vv pdO, .const 10] <| .seq (.assign .local pdQ (.load .one (vv pdQ))) <|
     .ite (.cmp .notEqual (vv pdX) (vv pdQ)) hang <|
     callX pdY fSets [vv pdB, vv pdM, vv pdE] <|
     alloc2 C pdZ (vv pdO) (vv pdY) <| .return (vv pdZ))
    (.return (.const 0))

/-- The decoding's code. -/
structure DecCodes (C : Ctx) : Prop where
  sc : ScanCodes C
  prfs : C.code.lookup fPrfs = some (lsParamsP.map (fun p => (p, ShapeHOL.one)), prfsBody C, .one)
  tps : C.code.lookup fTps = some (lsParamsP.map (fun p => (p, ShapeHOL.one)), tpsBody C, .one)
  ops : C.code.lookup fOps = some (opParams.map (fun p => (p, ShapeHOL.one)), opsBody C, .one)
  nth : C.code.lookup fNth = some ([ntW, ntI].map (fun p => (p, ShapeHOL.one)), nthBody, .one)
  sets : C.code.lookup fSets = some (setParams.map (fun p => (p, ShapeHOL.one)), setsBody C, .one)

section
variable {σ : Type}

def PostOps (C : Ctx) (r : Option (List PinOpI)) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ os, r = some os ∧ ∃ H', C.H <+: H' ∧ OpsRep C.HB H' w (os.map opP) ∧ SR (ctxH C H') s' st

def PostSets (C : Ctx) (r : Option (List INatOpPinSet)) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ ps, r = some ps ∧ ∃ H', C.H <+: H' ∧ SetsRep C.HB H' w ps ∧ SR (ctxH C H') s' st

/-- `x := skip(b, m, j, r)`. -/
theorem specR_skipI {β : Type} {C : Ctx} (hok : CtxOK C) (hc : ScanCodes C) {s : AState} {Γ : Env} {M : Mem}
    {D : List MlS} {rest : ProgHOL 64} {m : AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (x : MlS) (eb em ej er : ExpHOL 64) (ob : Nat) (ds : List IDeclaration) (hr : RegRd C C.H ob ds)
    (hlen : ds.length < 2 ^ 61) (j r : Nat) (hj : j ≤ ds.length) (hr8 : r < 8) (hx : x ∈ D)
    (heb : sev Γ eb = some (cellA C ob)) (hem : sev Γ em = some (BitVec.ofNat 64 ds.length))
    (hej : sev Γ ej = some (BitVec.ofNat 64 j)) (her : sev Γ er = some (BitVec.ofNat 64 r))
    (hk : SpecR (Inv C s ((x, BitVec.ofNat 64 (skipI s.store ds r j)) :: Γ) [] D) rest s m R) :
    SpecR (Inv C s Γ M D) (callX x fSkip [eb, em, ej, er] rest) s m R :=
  specR_callPure x fSkip skParams [eb, em, ej, er] skipBody
    [cellA C ob, BitVec.ofNat 64 ds.length, BitVec.ofNat 64 j, BitVec.ofNat 64 r] (skipI s.store ds r j)
    (by decide) rfl hx hc.skip ⟨heb, hem, hej, her, trivial⟩ (PostIx C) (fun a w _ H' => H' = C.H ∧ w = BitVec.ofNat 64 a)
    (fun a w s' st ⟨hw, hsr⟩ => ⟨C.H, List.prefix_refl _, ⟨rfl, hw⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu skParams _ rfl hlk)
      (skip_spec C hok hc s ob ds hr hlen r hr8 j hj))
    (fun w H' _ ⟨eH, hw⟩ => by subst eH; subst hw; exact hk)

set_option maxHeartbeats 4000000 in
/-- **The operations** from index `j`, `n` of them, ending at `e`. -/
theorem ops_spec (C : Ctx) (hok : CtxOK C) (hc : DecCodes C) (ob : Nat) (ds : List IDeclaration)
    (hlen : ds.length < 2 ^ 61) (e : Nat) (he : e ≤ ds.length) :
    ∀ n j (H : List (BitVec 64)) (s : AState), C.H <+: H → RegRd C H ob ds → j ≤ ds.length → n < 2 ^ 60 →
      SpecR (σ := σ) (Pre (ctxH C H) s (opParams.zip [cellA C ob, BitVec.ofNat 64 ds.length, BitVec.ofNat 64 j,
        BitVec.ofNat 64 e, BitVec.ofNat 64 n])) (opsBody C) s (pure (decOpsE s.store ds e n j)) (PostOps (ctxH C H)) := by
  intro n
  induction n with
  | zero =>
    intro j H s hp hr hj _
    refine specR_prologue (fun _ _ _ _ _ ⟨os, h1, H', h2, h3, h4⟩ => ⟨os, h1, H', h2, h3, sr_of_eq h4 rfl rfl rfl rfl⟩)
      (Knot.params_none _ [pdX, pdE1, pdE2, pdP, pdT, pdQ, pdY, pdZ] opParams _ (by decide) (by decide)) ?_
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, opParams, ctxEnv] <;> rfl) (fun _ => ?_) (fun h => absurd h (by decide))
    by_cases hje : j = e
    · subst hje
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get, opParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      exact specR_returnI _ 0 rfl (fun t ht => ⟨[], by simp [decOpsE], H, List.prefix_refl _, rfl,
        sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    · refine specR_ifI _ 0 (by simp +decide [sev, Env.get, opParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, ofNat_eq_small j e (by omega) (by omega), hje])
        (fun h => absurd rfl h) (fun _ => specR_hangI)
  | succ n ih =>
    intro j H s hp hr hj hn
    refine specR_prologue (fun _ _ _ _ _ ⟨os, h1, H', h2, h3, h4⟩ => ⟨os, h1, H', h2, h3, sr_of_eq h4 rfl rfl rfl rfl⟩)
      (Knot.params_none _ [pdX, pdE1, pdE2, pdP, pdT, pdQ, pdY, pdZ] opParams _ (by decide) (by decide)) ?_
    have hn0 : BitVec.ofNat 64 (n + 1) ≠ 0 := by
      intro e; have := congrArg BitVec.toNat e; simp at this; omega
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, opParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hn0)
      (fun h => absurd rfl h) (fun _ => ?_)
    by_cases hjl : j < ds.length
    swap
    · exact specR_ifI _ 0 (by simp +decide [sev, Env.get, opParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL,
        nd_lt_iff j ds.length (by omega) (by omega)] <;> omega) (fun h => absurd rfl h) (fun _ => specR_hangI)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, opParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL,
      nd_lt_iff j ds.length (by omega) (by omega), hjl]) (fun _ => ?_) (fun h => absurd h (by decide))
    have hokH := ctxOK_H hok H
    have hcH : DecCodes (ctxH C H) := by ctx_tr hc
    refine specR_roleI hokH hcH.sc pdX (vv pdB) (vv pdJ) ob ds hr j hjl (by omega) (by decide)
      (by simp +decide [sev, Env.get, opParams, ctxEnv] <;> rfl) (by simp +decide [sev, Env.get, opParams, ctxEnv] <;> rfl) ?_
    have hrl := pRole_lt s.store ds[j]
    by_cases h2 : pRole s.store ds[j] = 2
    swap
    · exact specR_ifI _ 1 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, ofNat_eq_small (pRole s.store ds[j]) 2 (by omega) (by omega), h2])
        (fun _ => specR_hangI) (fun h => absurd h (by decide))
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, ofNat_eq_small (pRole s.store ds[j]) 2 (by omega) (by omega), h2])
      (fun h => absurd rfl h) (fun _ => ?_)
    set e1 := skipI s.store ds 3 (j + 1) with he1
    have h1le : j + 1 ≤ e1 := skipI_ge s.store ds 3 (j + 1)
    have he1l : e1 ≤ ds.length := skipI_le s.store ds 3 (j + 1) (by omega)
    set e2 := skipI s.store ds 4 e1 with he2
    have h2le : e1 ≤ e2 := skipI_ge s.store ds 4 e1
    have he2l : e2 ≤ ds.length := skipI_le s.store ds 4 e1 he1l
    refine specR_skipI hokH hcH.sc pdE1 (vv pdB) (vv pdM) (.op .add [vv pdJ, .const 1]) (.const 3) ob ds hr hlen (j + 1) 3
      (by omega) (by decide) (by decide) (by simp +decide [sev, Env.get, opParams, ctxEnv] <;> rfl)
      (by simp +decide [sev, Env.get, opParams, ctxEnv] <;> rfl) (by simp +decide [sev, Env.get, opParams, ctxEnv]; exact word_add1_eq j)
      rfl ?_
    refine specR_skipI hokH hcH.sc pdE2 (vv pdB) (vv pdM) (vv pdE1) (.const 4) ob ds hr hlen e1 4
      he1l (by decide) (by decide) (by simp +decide [sev, Env.get, opParams, ctxEnv] <;> rfl)
      (by simp +decide [sev, Env.get, opParams, ctxEnv] <;> rfl) (by simp +decide [sev, Env.get] <;> rfl) rfl ?_
    refine specR_callPure (C := ctxH C H) pdP fPrfs lsParamsP [vv pdB, .op .add [vv pdJ, .const 1], vv pdE1] (prfsBody C)
      [cellA C ob, BitVec.ofNat 64 (j + 1), BitVec.ofNat 64 e1] (rangeTy ds (j + 1) e1) (by decide) rfl (by decide)
      (by have := hc.prfs; ctx_tr this)
      ⟨by simp +decide [sev, Env.get, opParams, ctxEnv] <;> rfl, by simp +decide [sev, Env.get, opParams, ctxEnv]; exact word_add1_eq j,
        by simp +decide [sev, Env.get] <;> rfl, trivial⟩
      (PostEL (ctxH C H)) (fun L w _ H' => EList C.HB H' w L)
      (fun L w s' st ⟨H', hp', hl', hsr⟩ => ⟨H', hp', hl', hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu lsParamsP _ rfl hlk)
        (prfs_spec C hok hc.prfs ob ds hlen e1 he1l (j + 1) H s hp hr h1le (fun k hk hk1 hk2 => by
          obtain ⟨_, h⟩ := skipI_role s.store ds 3 (j + 1) k hk1 hk2; exact h)))
      (fun wP H1 hp1 hlP => ?_)
    have hr1 := regRd_mono hp1 hr
    refine specR_callPure (C := ctxH C H1) pdT fTps lsParamsP [vv pdB, vv pdE1, vv pdE2] (tpsBody C)
      [cellA C ob, BitVec.ofNat 64 e1, BitVec.ofNat 64 e2] (rangeTp ds e1 e2) (by decide) rfl (by decide)
      (by have := hc.tps; ctx_tr this)
      ⟨by simp +decide [sev, Env.get, opParams, ctxEnv] <;> rfl, by simp +decide [sev, Env.get] <;> rfl, by simp +decide [sev, Env.get] <;> rfl, trivial⟩
      (PostTP (ctxH C H1)) (fun L w _ H' => TPList C.HB H' w L)
      (fun L w s' st ⟨H', hp', hl', hsr⟩ => ⟨H', hp', hl', hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu lsParamsP _ rfl hlk)
        (tps_spec C hok hc.tps ob ds hlen e2 he2l e1 H1 s (hp.trans hp1) hr1 h2le (fun k hk hk1 hk2 => by
          obtain ⟨_, h⟩ := skipI_role s.store ds 4 e1 k hk1 hk2; exact h)))
      (fun wT H2 hp2 hlT => ?_)
    have hr2 := regRd_mono hp2 hr1
    refine specR_callPure (C := ctxH C H2) pdY fOps opParams [vv pdB, vv pdM, vv pdE2, vv pdE, .op .sub [vv pdN, .const 1]]
      (opsBody C) [cellA C ob, BitVec.ofNat 64 ds.length, BitVec.ofNat 64 e2, BitVec.ofNat 64 e, BitVec.ofNat 64 n]
      (decOpsE s.store ds e n e2) (by decide) rfl (by decide) (by have := hc.ops; ctx_tr this)
      ⟨by simp +decide [sev, Env.get, opParams, ctxEnv] <;> rfl, by simp +decide [sev, Env.get, opParams, ctxEnv] <;> rfl,
        by simp +decide [sev, Env.get] <;> rfl, by simp +decide [sev, Env.get, opParams, ctxEnv] <;> rfl,
        by simp +decide [sev, Env.get, opParams, ctxEnv]; exact Ex.ofNat_succ_sub_one n, trivial⟩
      (PostOps (ctxH C H2)) (fun r w _ H' => ∃ os, r = some os ∧ OpsRep C.HB H' w (os.map opP))
      (fun r w s' st ⟨os, hr', H', hp', hl', hsr⟩ => ⟨H', hp', ⟨os, hr', hl'⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu opParams _ rfl hlk)
        (ih e2 H2 s (hp.trans (hp1.trans hp2)) hr2 he2l (by omega)))
      (fun wY H3 hp3 ⟨os, hos, hlY⟩ => ?_)
    obtain ⟨o, hslot, hrec⟩ := hr j hjl
    obtain ⟨-, cv, v, ol, hd, -, -, g3, -, -⟩ := recRd_opq s.store hrec (by rw [h2]; decide)
    have hp03 : H <+: H3 := hp1.trans (hp2.trans hp3)
    refine UD.specR_heapLoadI' (C := ctxH C H3) pdQ _ (ob + 1 + j) _ (get_prefix hslot hp03) (by decide)
      (by simp +decide [sev, Env.get, opParams, ctxEnv, slotE]; exact cellA_idx C ob j) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H3) pdX _ (o + 3) _ (get_prefix g3 hp03) (by decide)
      (by simp +decide [sev, Env.get]; exact cellA_add_ofNat C o 3) ?_
    refine specR_alloc4P (ctxOK_H hok H3) pdZ (vv pdX) (vv pdP) (vv pdT) (vv pdY) (Enc.idxW cv.type) wP wT wY (by decide)
      (fun _ => by simp +decide [sev, Env.get]) (fun _ => by simp +decide [sev, Env.get])
      (fun _ => by simp +decide [sev, Env.get]) (fun _ => by simp +decide [sev, Env.get]) (fun H4 ws hp4 hws => ?_)
    obtain ⟨k0, k1, k2, k3⟩ := img4P_get H4 ws (Enc.idxW cv.type) wP wT wY hws
    have q4 := (hp4 : H3 <+: H4).trans (img4P_prefix H4 ws (Enc.idxW cv.type) wP wT wY hws)
    have hval : decOpsE s.store ds e (n + 1) j =
        some ({ pin := tyOf ds[j], proofs := rangeTy ds (j + 1) e1, typePins := rangeTp ds e1 e2 } :: os) := by
      simp only [decOpsE, dif_pos hjl, if_pos h2]
      rw [← he1, ← he2, hos]; rfl
    rw [hval]
    have htj : tyOf ds[j] = cv.type := by rw [hd]; rfl
    exact specR_returnI _ (cellA C H4.length) (by simp [sev, Env.get_cons]; rfl) (fun t ht =>
      ⟨_, rfl, _, hp03.trans q4, ⟨H4.length, wP, wT, wY, rfl, by rw [htj]; exact k0, k1,
        eList_mono (hp2.trans (hp3.trans q4)) _ wP hlP, k2, tpList_mono (hp3.trans q4) _ wT hlT, k3,
        opsRep_mono q4 _ wY hlY⟩, sr_of_eq ht.sr rfl rfl rfl rfl⟩)


set_option maxHeartbeats 4000000 in
/-- **The pin sets** from index `j`. -/
theorem sets_spec (C : Ctx) (hok : CtxOK C) (hc : DecCodes C) (ob : Nat) (ds : List IDeclaration)
    (hlen : ds.length < 2 ^ 61) :
    ∀ j (H : List (BitVec 64)) (s : AState), C.H <+: H → RegRd C H ob ds → j ≤ ds.length →
      SpecR (σ := σ) (Pre (ctxH C H) s (setParams.zip [cellA C ob, BitVec.ofNat 64 ds.length, BitVec.ofNat 64 j]))
        (setsBody C) s (pure (decSetsI s.store ds j)) (PostSets (ctxH C H)) := by
  intro j
  induction h : ds.length - j using Nat.strongRecOn generalizing j with
  | _ n ih =>
    intro H s hp hr hj
    refine specR_prologue (fun _ _ _ _ _ ⟨ps, h1, H', h2, h3, h4⟩ => ⟨ps, h1, H', h2, h3, sr_of_eq h4 rfl rfl rfl rfl⟩)
      (Knot.params_none _ [lFl, lDh, lDt, lDg, lDi, lRp, lRn, pdX, pdQ, pdT, pdE, pdO, pdY, pdZ] setParams _
        (by decide) (by decide)) ?_
    by_cases hjl : j < ds.length
    swap
    · refine specR_ifI _ 0 (by simp +decide [sev, Env.get, setParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL,
        nd_lt_iff j ds.length (by omega) (by omega)] <;> omega) (fun h => absurd rfl h) (fun _ => ?_)
      have e : decSetsI s.store ds j = some [] := by unfold decSetsI; rw [dif_neg hjl]
      rw [e]
      exact specR_returnI _ 0 rfl (fun t ht => ⟨[], rfl, H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, setParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL,
      nd_lt_iff j ds.length (by omega) (by omega), hjl]) (fun _ => ?_) (fun h => absurd h (by decide))
    have hokH := ctxOK_H hok H
    have hcH : DecCodes (ctxH C H) := by ctx_tr hc
    refine specR_roleI hokH hcH.sc pdX (vv pdB) (vv pdJ) ob ds hr j hjl (by omega) (by decide)
      (by simp +decide [sev, Env.get, setParams, ctxEnv] <;> rfl) (by simp +decide [sev, Env.get, setParams, ctxEnv] <;> rfl) ?_
    have hrl := pRole_lt s.store ds[j]
    by_cases h1 : pRole s.store ds[j] = 1
    swap
    · exact specR_ifI _ 1 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, ofNat_eq_small (pRole s.store ds[j]) 1 (by omega) (by omega), h1])
        (fun _ => specR_hangI) (fun h => absurd h (by decide))
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, ofNat_eq_small (pRole s.store ds[j]) 1 (by omega) (by omega), h1])
      (fun h => absurd rfl h) (fun _ => ?_)
    obtain ⟨o, hslot, hrec⟩ := hr j hjl
    obtain ⟨-, cv, v, ol, hd, -, -, g3, -, -⟩ := recRd_opq s.store hrec (by rw [h1]; decide)
    refine UD.specR_heapLoadI' (C := ctxH C H) pdQ _ (ob + 1 + j) _ hslot (by decide)
      (by simp +decide [sev, Env.get, setParams, ctxEnv, slotE]; exact cellA_idx C ob j) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) pdT _ (o + 3) _ g3 (by decide)
      (by simp +decide [sev, Env.get]; exact cellA_add_ofNat C o 3) ?_
    refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [sev, Env.get, ctxEnv] <;> rfl) ?_
    refine specR_assignI lDh (vv pdT) (Enc.idxW cv.type) (by decide) (by simp +decide [sev, Env.get] <;> rfl) ?_
    refine specR_viewP (C := ctxH C H) cv.type (by simp +decide [Env.get]) (by simp +decide [Env.get] <;> rfl)
      (by simp +decide [Env.get, ctxEnv] <;> rfl) ⟨by decide, by decide, by decide, by decide, by decide⟩
      (fun vw P hv htn _ => ?_)
    have htj : tyOf ds[j] = cv.type := by rw [hd]; rfl
    have hdec : decSetsI s.store ds j = match strLit s.store cv.type with
        | some sx =>
          (decOpsE s.store ds (skipNI s.store ds (j + 1)) 11 (j + 1)).bind fun os =>
            (PinAccI.finish { toolchain := sx, ops := os }).bind fun p =>
              (decSetsI s.store ds (skipNI s.store ds (j + 1))).map (p :: ·)
        | none => none := by
      conv_lhs => unfold decSetsI
      rw [dif_pos hjl, if_pos h1, htj]
      rfl
    rw [hdec]
    cases vw with
    | lit l =>
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      cases l with
      | natVal k =>
        refine specR_loadI' pdX (vv lRp) P (P + BitVec.ofNat 64 0) 0 (by decide) (by simp) (by simp)
          (by simpa [encEView, Enc.encLit] using wordsAt_mem0 P 0 (Enc.limbs k) []) ?_
        exact specR_ifI _ 1 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun _ => specR_hangI) (fun h => absurd h (by decide))
      | byteArrayVal bs =>
        refine specR_loadI' pdX (vv lRp) P (P + BitVec.ofNat 64 0) 2 (by decide) (by simp) (by simp)
          (by simpa [encEView, Enc.encLit] using wordsAt_mem0 P 2 (bytesW bs) []) ?_
        exact specR_ifI _ 1 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun _ => specR_hangI) (fun h => absurd h (by decide))
      | strVal sx =>
        refine specR_loadI' pdX (vv lRp) P (P + BitVec.ofNat 64 0) 1 (by decide) (by simp) (by simp)
          (by simpa [encEView, Enc.encLit] using wordsAt_mem0 P 1 (strW sx) []) ?_
        refine specR_ifI _ 0 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun h => absurd rfl h) (fun _ => ?_)
        have hsl : strLit s.store cv.type = some sx := by simp [strLit, hv]
        simp only [hsl]
        set e := skipNI s.store ds (j + 1) with he
        have hge : j + 1 ≤ e := skipNI_ge s.store ds (j + 1)
        have hel : e ≤ ds.length := skipNI_le s.store ds (j + 1) (by omega)
        refine specR_callPure (C := ctxH C H) pdE fSkipN sknParams [vv pdB, vv pdM, .op .add [vv pdJ, .const 1]]
          skipNBody [cellA C ob, BitVec.ofNat 64 ds.length, BitVec.ofNat 64 (j + 1)] e (by decide) rfl (by decide)
          hcH.sc.skipN ⟨by simp +decide [sev, Env.get, setParams, ctxEnv] <;> rfl, by simp +decide [sev, Env.get, setParams, ctxEnv] <;> rfl,
            by simp +decide [sev, Env.get, setParams, ctxEnv]; exact word_add1_eq j, trivial⟩
          (PostIx (ctxH C H)) (fun a w _ H' => H' = H ∧ w = BitVec.ofNat 64 a)
          (fun a w s' st ⟨hw, hsr⟩ => ⟨H, List.prefix_refl _, ⟨rfl, hw⟩, hsr⟩)
          (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu sknParams _ rfl hlk)
            (skipN_spec (ctxH C H) hokH hcH.sc s ob ds hr hlen (j + 1) (by omega)))
          (fun we H' _ ⟨eH, hwe⟩ => ?_)
        subst H'; subst hwe
        refine specR_callPure (C := ctxH C H) pdO fOps opParams
          [vv pdB, vv pdM, .op .add [vv pdJ, .const 1], vv pdE, .const 11] (opsBody C)
          [cellA C ob, BitVec.ofNat 64 ds.length, BitVec.ofNat 64 (j + 1), BitVec.ofNat 64 e, BitVec.ofNat 64 11]
          (decOpsE s.store ds e 11 (j + 1)) (by decide) rfl (by decide) (by have := hc.ops; ctx_tr this)
          ⟨by simp +decide [sev, Env.get, setParams, ctxEnv] <;> rfl, by simp +decide [sev, Env.get, setParams, ctxEnv] <;> rfl,
            by simp +decide [sev, Env.get, setParams, ctxEnv]; exact word_add1_eq j, by simp +decide [sev, Env.get] <;> rfl, rfl,
            trivial⟩
          (PostOps (ctxH C H)) (fun r w _ H' => ∃ os, r = some os ∧ OpsRep C.HB H' w (os.map opP))
          (fun r w s' st ⟨os, hr', H', hp', hl', hsr⟩ => ⟨H', hp', ⟨os, hr', hl'⟩, hsr⟩)
          (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu opParams _ rfl hlk)
            (ops_spec C hok hc ob ds hlen e hel 11 (j + 1) H s hp hr (by omega) (by decide)))
          (fun wO H1 hp1 ⟨os, hos, hlO⟩ => ?_)
        rw [hos]
        simp only [Option.bind_some]
        have hol : os.length = 11 := decOpsE_len _ _ _ _ _ _ hos
        have h9 : 9 < (os.map opP).length := by simp [hol]
        have h10 : 10 < (os.map opP).length := by simp [hol]
        have hnH : (ctxH C H1).code.lookup fNth = _ := hc.nth
        refine specR_callPv (C := ctxH C H1) pdX fNth [ntW, ntI] [vv pdO, .const 9] nthBody
          [wO, BitVec.ofNat 64 9] ((os.map opP)[9]) (by decide) rfl (by decide) hnH
          ⟨by simp +decide [sev, Env.get], rfl, trivial⟩
          (PostOp (ctxH C H1)) (fun a w _ H' => H' = H1 ∧ OpCell C.HB H1 w a)
          (fun a w s' st ⟨hw, hsr⟩ => ⟨H1, List.prefix_refl _, ⟨rfl, hw⟩, hsr⟩)
          (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [ntW, ntI] _ rfl hlk)
            (nth_spec (ctxH C H1) (ctxOK_H hok H1) hnH 9 (os.map opP) wO s h9 (by omega) hlO))
          (fun wx H' _ ⟨eH, hcx⟩ => ?_)
        subst H'
        obtain ⟨ox, x1, x2, rfl, cx, -⟩ := hcx
        refine UD.specR_heapLoadI' (C := ctxH C H1) pdX (vv pdX) ox _ cx (by decide)
          (by simp +decide [sev, Env.get] <;> rfl) ?_
        refine specR_callPv (C := ctxH C H1) pdQ fNth [ntW, ntI] [vv pdO, .const 10] nthBody
          [wO, BitVec.ofNat 64 10] ((os.map opP)[10]) (by decide) rfl (by decide) hnH
          ⟨by simp +decide [sev, Env.get], rfl, trivial⟩
          (PostOp (ctxH C H1)) (fun a w _ H' => H' = H1 ∧ OpCell C.HB H1 w a)
          (fun a w s' st ⟨hw, hsr⟩ => ⟨H1, List.prefix_refl _, ⟨rfl, hw⟩, hsr⟩)
          (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [ntW, ntI] _ rfl hlk)
            (nth_spec (ctxH C H1) (ctxOK_H hok H1) hnH 10 (os.map opP) wO s h10 (by omega) hlO))
          (fun wq H' _ ⟨eH, hcq⟩ => ?_)
        subst H'
        obtain ⟨oq, q1, q2, rfl, cq, -⟩ := hcq
        refine UD.specR_heapLoadI' (C := ctxH C H1) pdQ (vv pdQ) oq _ cq (by decide)
          (by simp +decide [sev, Env.get] <;> rfl) ?_
        by_cases hpq : (os.map opP)[9].1 = (os.map opP)[10].1
        swap
        · have hw : Enc.idxW (os.map opP)[9].1 ≠ Enc.idxW (os.map opP)[10].1 := fun h => hpq (Enc.idxW_inj h)
          exact specR_ifI _ 1 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hw] <;> simpa using hw)
            (fun _ => specR_hangI) (fun h => absurd h (by decide))
        refine specR_ifI _ 0 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hpq] <;> simpa using congrArg Enc.idxW hpq)
          (fun h => absurd rfl h) (fun _ => ?_)
        obtain ⟨p, hfin, hops⟩ := finish_some { toolchain := sx, ops := os } hol
          (by show (os.map opP)[10]!.1 = (os.map opP)[9]!.1
              rw [getElem!_pos _ 10 h10, getElem!_pos _ 9 h9]; exact hpq.symm)
        rw [hfin]
        simp only [Option.bind_some]
        have hr1 := regRd_mono hp1 hr
        refine specR_callPure (C := ctxH C H1) pdY fSets setParams [vv pdB, vv pdM, vv pdE] (setsBody C)
          [cellA C ob, BitVec.ofNat 64 ds.length, BitVec.ofNat 64 e] (decSetsI s.store ds e) (by decide) rfl (by decide)
          (by have := hc.sets; ctx_tr this)
          ⟨by simp +decide [sev, Env.get, setParams, ctxEnv] <;> rfl, by simp +decide [sev, Env.get, setParams, ctxEnv] <;> rfl,
            by simp +decide [sev, Env.get] <;> rfl, trivial⟩
          (PostSets (ctxH C H1)) (fun r w _ H' => ∃ ps, r = some ps ∧ SetsRep C.HB H' w ps)
          (fun r w s' st ⟨ps, hr', H', hp', hl', hsr⟩ => ⟨H', hp', ⟨ps, hr', hl'⟩, hsr⟩)
          (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu setParams _ rfl hlk)
            (ih (ds.length - e) (by omega) e rfl H1 s (hp.trans hp1) hr1 hel))
          (fun wY H2 hp2 ⟨ps, hps, hlY⟩ => ?_)
        rw [hps]
        refine specR_alloc2I (ctxOK_H hok H2) pdZ (vv pdO) (vv pdY) wO wY (by decide)
          (fun _ => by simp +decide [sev, Env.get]) (fun _ => by simp +decide [sev, Env.get]) (fun H3 ws hp3 hws => ?_)
        obtain ⟨k0, k1⟩ := img2_get H3 ws wO wY hws
        have q3 := (hp3 : H2 <+: H3).trans (img2_prefix H3 ws wO wY hws)
        exact specR_returnI _ (cellA C H3.length) (by simp [sev, Env.get_cons]; rfl) (fun t ht =>
          ⟨_, rfl, _, hp1.trans (hp2.trans q3), ⟨H3.length, wO, wY, rfl, k0,
            by rw [hops]; exact opsRep_mono (hp2.trans q3) _ wO hlO, k1, setsRep_mono q3 _ wY hlY⟩,
            sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    | _ =>
      all_goals
        exact specR_ifI _ 1 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun _ => specR_hangI) (fun h => absurd h (by decide))

end

end ConPanqueque.T.Decl
