import ConPanqueque.T.Decl.EnvGuards
import ConPanqueque.T.Decl.LvlAz
import ConPanqueque.T.Core.FormerSort
import ConPanqueque.T.Comp.TwinFacts
import ConPanqueque.T.Str.Views
import ConPanqueque.T.Str.Proj
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# The projection towers of bytes and characters

`appOfConst(n, e)`, `structTypeValued(t)`, `byteField(t, np, k, n)` and the towers `bitVecFinOk()`,
`byteTowerOk()`, `charTowerOk()`, `byteOpTowerOk(c)`.
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.Decl.Gen ConPanqueque.T.Str
open ConPanqueque.V.Enc
open ConPanqueque.T.WC (readLevelM_runC lidxW_add_one_ne fFs fsT fsBody PostOL fs_spec)

set_option autoImplicit false

def twN := ofString "tw_n"
def twE := ofString "tw_e"
def twK := ofString "tw_k"
def twP := ofString "tw_p"
def twF := ofString "tw_f"
def twQ := ofString "tw_q"
def twX := ofString "tw_x"
def twR := ofString "tw_r"
def fAoc := ofString "appOfConst"
def fStv := ofString "structTypeValued"
def fBf := ofString "byteField"
def fBvf := ofString "bitVecFinOk"
def fBtw := ofString "byteTowerOk"
def fCtw := ofString "charTowerOk"
def fOtw := ofString "byteOpTowerOk"

def ret0 : ProgHOL 64 := .return (.const 0)
def ldEmpty (x : MlS) (y : MlS) (i : Nat) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local x (.load .one (.op .add [vv y, .const (BitVec.ofNat 64 (8 * i))]))) rest

def aocBody (C : Ctx) : ProgHOL 64 := prologue (vwLocals ++ [twF, twQ, twX]) <|
  .ite (isAppE (vv twE)) (nodeP twE <| ldEmpty twF lRp 0 <|
    .ite (tagIsE twF 3) (nodeP twF <| ldEmpty twQ lRp 0 <| ldEmpty twX lRp 1 <|
      .seq (.assign .local twF (.load .one (.const (ecell C (C.PO + pinCount + 0))))) <|
      .return (.op .and [.cmp .equal (vv twX) (vv twF), .cmp .equal (vv twQ) (vv twN)])) ret0) ret0

def stvBody (C : Ctx) : ProgHOL 64 := prologue [twQ, twX, twR] <|
  envFindP C twQ (vv twN) <|
  .ite (.cmp .equal (vv twQ) (.const 0)) ret0 <|
  .seq (.assign .local twQ (.op .sub [vv twQ, .const 1])) <|
  .seq (.assign .local twX (.load .one (vv twQ))) <|
  .ite (.cmp .equal (vv twX) (.const 3)) (ldEmpty twX twQ 3 <|
    callX twR fFs [vv twX] <|
    .ite (.cmp .equal (vv twR) (.const 0)) ret0 <|
    callX twX fNaz [.op .sub [vv twR, .const 1]] (.return (vv twX))) ret0

def bfParams : List MlS := [twN, twP, twK, twE]
def bfBody (C : Ctx) : ProgHOL 64 := prologue [twQ, twX, twR] <|
  tblGet C twQ (vv twN) <|
  .ite (.cmp .equal (vv twQ) (.const 0)) ret0 <|
  .seq (.assign .local twQ (.op .sub [vv twQ, .const 1])) <|
  ldEmpty twX twQ 4 <| .ite (.cmp .equal (vv twX) (.const 0)) ret0 <|
  ldEmpty twX twQ 2 <| ldEmpty twR twQ 1 <| .seq (.assign .local twR (.load .one (vv twR))) <|
  .ite (.op .and [.cmp .equal (vv twX) (vv twP), .cmp .equal (vv twR) (.const 0)])
    (ldEmpty twX twQ 5 <| ldEmpty twX twX 1 <|
      .ite (vv twK)
        (callX twR fConstE [vv twE] <| .ite (.cmp .equal (vv twX) (vv twR)) (callX twR fStv [vv twN] (.return (vv twR))) ret0)
        (callX twR fAoc [vv twE, vv twX] <| orF twR <| callX twR fStv [vv twN] (.return (vv twR)))) ret0

/-- `byteField(pin t, np, k, pin n)`, leaving with false unless it holds. -/
def bfP (C : Ctx) (t np k n : Nat) (rest : ProgHOL 64) : ProgHOL 64 :=
  ldP C twQ t <| ldP C twX n <|
  callX twR fBf [vv twQ, .const (BitVec.ofNat 64 np), .const (BitVec.ofNat 64 k), vv twX] <| orF twR rest

def twL : List MlS := [twQ, twX, twR]
def bvfBody (C : Ctx) : ProgHOL 64 := prologue twL <|
  bfP C PIN_BIT_VEC 1 0 PIN_FIN <| bfP C PIN_FIN 1 1 PIN_NAT ret1
def btwBody (C : Ctx) : ProgHOL 64 := prologue twL <|
  bfP C PIN_UINT8 0 0 PIN_BIT_VEC <| callX twR fBvf [] (.return (vv twR))
def ctwBody (C : Ctx) : ProgHOL 64 := prologue twL <|
  bfP C PIN_CHAR 0 1 PIN_UINT32 <| bfP C PIN_UINT32 0 0 PIN_BIT_VEC <| callX twR fBvf [] (.return (vv twR))
def otwBody (C : Ctx) : ProgHOL 64 := prologue twL <|
  ldP C twQ PIN_BYTE_ARRAY_SIZE <| .ite (.cmp .equal (vv twN) (vv twQ)) ret1 <| callX twR fBtw [] (.return (vv twR))

structure TowCodes (C : Ctx) : Prop where
  p : PartCodes C
  fs : C.code.lookup fFs = some ([(fsT, ShapeHOL.one)], fsBody, .one)
  pir : C.code.lookup ExM.fPir = some ([(pFu, .one), (pH, .one)], ExM.pirBody, .one)
  naz : C.code.lookup fNaz = some ([(WC.nzU, ShapeHOL.one)], nazBody, .one)
  aoc : C.code.lookup fAoc = some ([(twN, .one), (twE, .one)], aocBody C, .one)
  stv : C.code.lookup fStv = some ([(twN, .one)], stvBody C, .one)
  bf : C.code.lookup fBf = some (bfParams.map (fun p => (p, ShapeHOL.one)), bfBody C, .one)
  bvf : C.code.lookup fBvf = some ([], bvfBody C, .one)
  btw : C.code.lookup fBtw = some ([], btwBody C, .one)
  ctw : C.code.lookup fCtw = some ([], ctwBody C, .one)
  otw : C.code.lookup fOtw = some ([(twN, .one)], otwBody C, .one)

section
variable {σ : Type}

theorem retB_C {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {e : ExpHOL 64} (b : Bool)
    (he : sev Γ e = some (boolW b)) : SpecR (σ := σ) (Inv C s Γ M D) (.return e) s (pure b) (PostB C) :=
  specR_returnI _ _ he (fun _ ht => postB_of b ht)

theorem aoc_fn {C : Ctx} (hok : CtxOK C) (hc : TowCodes C) (n : NIdx) (e : EIdx) :
    Fn (σ := σ) C fAoc [Enc.idxW n, Enc.idxW e] (appOfConst n e) (PostB C) := by
  refine fn_of [twN, twE] _ hc.aoc (by decide) rfl (fun s => ?_)
  refine specR_prologue (postB_locals _) (Knot.params_none _ _ [twN, twE] _ (by decide) (by decide)) ?_
  unfold appOfConst
  refine specR_appTagI twE e (by simp +decide [Env.get, ctxEnv]) (fun h4 => ?_) (fun h4 => ?_)
  swap
  · rw [show (e.tag == ETag.app) = false from beq_false_of_ne h4]
    exact retB_C false rfl
  rw [show (e.tag == ETag.app) = true by rw [h4]; rfl]
  simp only [ite_true]
  refine specR_appNodeI twE e h4 (by simp +decide [Env.get, ctxEnv]) (by decide) (by simp +decide [Env.get, ctxEnv])
    (by simp +decide [ctxEnv]) (by decide) (fun f a P _ => ?_)
  refine specR_loadI' twF _ P (P + BitVec.ofNat 64 0) (Enc.idxW f) (by decide) (by simp +decide [sev, vwΓ, Env.get]) (by simp)
    (wordsAt_mem0 P _ _ _) ?_
  dsimp only
  refine specR_tagIteV twF f 3 (by decide) (by decide) (by simp) (fun hf => ?_) (fun hf => ?_)
  swap
  · rw [show (f.tag == ETag.const) = false from beq_false_of_ne hf]; exact retB_C false rfl
  rw [show (f.tag == ETag.const) = true by rw [hf]; rfl]
  simp only [ite_true]
  refine specR_constNodeI twF f hf (by simp) (by decide) (by simp +decide [Env.get, vwΓ, ctxEnv])
    (by simp +decide [Env.get, vwΓ, ctxEnv]) (by decide) (fun c us P3 _ => ?_)
  refine specR_loadI' twQ _ P3 (P3 + BitVec.ofNat 64 0) (Enc.idxW c) (by decide) (by simp +decide [sev, vwΓ, Env.get]) (by simp)
    (wordsAt_mem0 P3 _ _ _) ?_
  refine specR_loadI' twX _ (P3 + 8) (P3 + BitVec.ofNat 64 8) (Enc.idxW us) (by decide) (by simp +decide [sev, vwΓ, Env.get]) rfl
    (wordsAt_mem1 P3 _ _ _ _) ?_
  dsimp only
  simp only [emptyLevels]
  refine specR_pinXI hok pinEmptyLevels 0 C.pins.emptyLevels _ (fun s hp => pinEmptyLevels_run hok hp)
    (pin_emptyLevels_cell hok) twF (by decide) ?_
  exact retB_C _ (sev_andB
    (sev_eqB (v1 := Enc.idxW us) (v2 := Enc.idxW C.pins.emptyLevels) (by simp +decide [Env.get]) (by simp +decide [Env.get]) (idx_eqB _ _))
    (sev_eqB (v1 := Enc.idxW c) (v2 := Enc.idxW n) (by simp +decide [Env.get]) (by simp +decide [Env.get, vwΓ, ctxEnv]) (idx_eqB _ _)))

theorem stv_fn {C : Ctx} (hok : CtxOK C) (hc : TowCodes C) (n : NIdx) :
    Fn (σ := σ) C fStv [Enc.idxW n] (structTypeValued C.fe n) (PostB C) := by
  refine fn_of [twN] _ hc.stv (by decide) rfl (fun s => ?_)
  refine specR_prologue (postB_locals _) (Knot.params_none _ _ [twN] _ (by decide) (by decide)) ?_
  unfold structTypeValued
  refine specR_envFindI hok hc.p.mg hc.p.mp twQ _ n (by decide) (by simp +decide [Env.get, ctxEnv])
    (by simp +decide [ctxEnv]) ?_
  have hrel := find_rel hok n
  revert hrel
  rcases hf : C.fe.find? n with _ | ci
  · intro hrel; simp only at hrel
    rw [hrel]
    exact specR_ifZ twQ (by simp [optWG]) (retB_C false rfl)
  intro ⟨o, hm, hci⟩
  rw [hm]
  refine specR_atEntry fun t0 ht0 => ?_
  have hoE : o < C.EN := Nat.lt_of_lt_of_le (cie_lt hci) ht0.sr.env.1.len
  refine specR_ifNZ twQ (w := ecell C o + 1) (by simp [optWG]) (ecell_succ_ne hok hoE) ?_
  refine specR_assignI twQ _ (ecell C o) (by decide) (by simp [sev, optWG]; exact ecell_succ_sub C o) ?_
  refine specR_envLoadI twX (vv twQ) o _ (by decide) (by simp) (UD.cie_tag hci) ?_
  obtain ⟨-, -, hty⟩ := hci.1
  cases ci with
  | indInfo cv caps =>
    simp only [UD.ciTag]
    refine specR_ifI _ 1 (by simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
    refine specR_envLoadI twX _ (o + 3) _ (by decide)
      (by simp +decide [sev, Env.get_cons]; exact ecell_add C o 3) (by simpa [Nat.add_assoc] using hty) ?_
    simp only [IConstantInfo.toConstantVal]
    have hsd : ∀ u, formerResSort cv.type s = .ok (some u, s) → ∃ l, denoteL s.store.ls u = some l :=
      fun u hrun => by
        obtain ⟨w0, hw0⟩ := Comp.formerResSort_sort _ _ _ _ hrun
        exact sr_sortDen ht0.sr w0 u hw0
    have hwf := sr_lwf ht0.sr
    have hrl := ht0.sr.cok.rl
    refine specR_callNIH twR fFs [fsT] [vv twX] fsBody [Enc.idxW cv.type] (by decide) rfl (by decide) hc.fs
      ⟨by simp, trivial⟩
      (fun a w s' st => formerResSort cv.type s = .ok (a, s') ∧ PostOL C s a w s' st)
      (fun a w s' _ => formerResSort cv.type s = .ok (a, s') ∧ s' = s ∧ w = optWG Enc.idxW a)
      (fun a w s' st ⟨hrun, h1, h2, H', hp', h3⟩ => ⟨H', hp', ⟨hrun, h1, h2⟩, by subst h1; exact h3⟩)
      (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu [fsT] _ rfl hlk)
        (fs_spec C hc.pir s cv.type)))
      (fun r w s1 H1 hp1 ⟨hrun, hs1, hw⟩ => ?_)
    subst s1 hw
    rcases r with _ | u
    · refine specR_ifZ twR (by simp [optWG]) ?_
      exact specR_returnI _ 0 rfl (fun t ht => ⟨H1, hp1, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    · obtain ⟨l, hl⟩ := hsd u hrun
      obtain ⟨X, hx, hX⟩ := readLevelM_runC u s l hrl hl
      dsimp only
      refine LLeq.specR_ofRun (R' := PostB C) (run_bind hx rfl) ?_
        (fun w st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, LLeq.sr_congrS hsr rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl
          (cachesOK_readLC hsr.cok X hX)⟩)
      rw [← naz_eq]
      refine specR_ifNZ twR (w := Enc.idxW u + 1) (by simp [optWG]) (lidxW_add_one_ne u) ?_
      refine specR_congr (m' := (pure (naz l) : AM Bool) >>= fun b => pure b) rfl ?_
      refine specR_callNIH (C := ctxH C H1) twX fNaz [WC.nzU] [.op .sub [vv twR, .const 1]] nazBody [Enc.idxW u]
        (by decide) rfl (by decide) hc.naz
        ⟨by simp +decide [sev, Env.get, optWG]; exact BitVec.add_sub_cancel _ _, trivial⟩
        (WC.PostBS (ctxH C H1) s) (fun a w s' _ => s' = s ∧ w = boolW a)
        (fun a w s' st ⟨h1, h2, h3⟩ => ⟨H1, List.prefix_refl _, ⟨h1, h2⟩, by subst h1; exact h3⟩)
        (fun u' hu _ hlk => Knot.specR_of_pre u' (pre_of_lookups hu [WC.nzU] _ rfl hlk)
          (naz_spec (ctxH C H1) hc.naz s hwf l u hl))
        (fun b w s4 H4 hp4 ⟨hs4, hw⟩ => ?_)
      subst hs4 hw
      exact specR_returnI _ (boolW b) (by simp [Env.get])
        (fun t ht => ⟨H4, List.IsPrefix.trans hp1 hp4, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | _ =>
    simp only [UD.ciTag]
    refine specR_ifI _ 0 (by simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    exact retB_C false rfl

theorem specR_ldEmptyI {β : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {m : AM β} {R : β → BitVec 64 → AState → PState σ → Prop} (x y : MlS) (o i : Nat) (w : BitVec 64) (hx : x ∈ D)
    (hy : Γ.get y = some (ecell C o)) (hw : C.EH[o + i]? = some w)
    (h : SpecR (Inv C s ((x, w) :: Γ) M D) rest s m R) : SpecR (Inv C s Γ M D) (ldEmpty x y i rest) s m R :=
  specR_envLoadI x _ (o + i) w hx (by simp only [sev, sev_vv, hy]; exact congrArg some (ecell_add C o i)) hw h

/-- What `byteField` tests of the field's type, by the word `k`. -/
def fbOf (k : Nat) (n : NIdx) : FieldBody := if k = 0 then .appOf n else .isConst n

/-- Return a Boolean at a grown heap. -/
theorem retB_H {C : Ctx} {H : List (BitVec 64)} (hp : C.H <+: H) {s : AState} {Γ : Env} {M : Mem} {D : List MlS} (x : MlS) (b : Bool)
    (hx : Γ.get x = some (boolW b)) : SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) (.return (vv x)) s (pure b) (PostB C) :=
  specR_returnI _ _ (by rw [sev_vv]; exact hx) (fun _ ht => ⟨H, hp, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

/-- A tail call at a grown heap. -/
theorem tailB_H {C : Ctx} {H : List (BitVec 64)} (hp : C.H <+: H) {f : MlS} {vs : List (BitVec 64)} {m : AM Bool}
    (hf : Fn (σ := σ) (ctxH C H) f vs m (PostB (ctxH C H))) {s : AState} {Γ : Env} {M : Mem} {D : List MlS}
    (x : MlS) (es : List (ExpHOL 64)) (hx : x ∈ D) (hes : EvAll (fun e v => sev Γ e = some v) es vs) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) (callX x f es (.return (vv x))) s m (PostB C) := by
  refine specR_congr (m' := m >>= fun b => pure b) (by simp) ?_
  exact specR_fnB (C := ctxH C H) hf x es hx hes (fun b s' H' hp' => retB_H (C := C) (hp.trans hp') x b get_cons_eq)

theorem towCodes_H {C : Ctx} (hc : TowCodes C) (H : List (BitVec 64)) : TowCodes (ctxH C H) :=
  ⟨partCodes_H hc.p H, hc.fs, hc.pir, hc.naz, hc.aoc, hc.stv, hc.bf, hc.bvf, hc.btw, hc.ctw, hc.otw⟩

theorem bf_fn (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : TowCodes C) (t : NIdx)
    (np k : Nat) (hnp : np < 2 ^ 63) (hk : k < 2) (n : NIdx) :
    Fn (σ := σ) C fBf [Enc.idxW t, BitVec.ofNat 64 np, BitVec.ofNat 64 k, Enc.idxW n]
      (byteFieldOk C.fe t np (fbOf k n)) (PostB C) := by
  refine fn_of bfParams _ hc.bf (by decide) rfl (fun s => ?_)
  refine specR_prologue (postB_locals _) (Knot.params_none _ _ bfParams _ (by decide) (by decide)) ?_
  refine specR_tblGetI hok hc.p twQ _ t (by decide) (by simp +decide [Env.get, bfParams, ctxEnv])
    (by simp +decide [Env.get, bfParams, ctxEnv]) ?_
  have hrel := tbl_at hok t
  unfold byteFieldOk IFEnv.findProj?
  cases hf : C.fe.findTable? t with
  | none =>
    simp only [hf] at hrel
    rw [hrel]
    exact specR_ifZ twQ (by simp [optWG]) (retB_C false rfl)
  | some tb =>
  simp only [hf] at hrel
  obtain ⟨o, hM, htb⟩ := hrel
  rw [hM]
  refine specR_atEntry fun t0 ht0 => ?_
  have hoE : o < C.EN := Nat.lt_of_lt_of_le (tblE_lt' htb) ht0.sr.env.1.len
  have hsz := sr_tblSize ht0.sr hf
  refine specR_ifNZ twQ (w := ecell C o + 1) (by simp [optWG]) (ecell_succ_ne hok hoE) ?_
  refine specR_assignI twQ _ (ecell C o) (by decide) (by simp [sev, optWG]; exact ecell_succ_sub C o) ?_
  obtain ⟨_, ⟨wl, hwl, hl⟩, hNp, _, hNf, wb, hwb, hb⟩ := htb
  refine specR_ldEmptyI twX twQ o 4 _ (by decide) (by simp) hNf.1 ?_
  dsimp only
  have hNf2 := hNf.2
  have hNp2 := hNp.2
  by_cases h0 : tb.numFields = 0
  · rw [show (if 0 < tb.numFields then some (tb.entry 0) else none) = none by simp [h0]]
    exact specR_ifZ twX (by simp [h0]) (retB_C false rfl)
  rw [show (if 0 < tb.numFields then some (tb.entry 0) else none) = some (tb.entry 0) by simp [Nat.pos_of_ne_zero h0]]
  refine specR_ifNZ twX (w := BitVec.ofNat 64 tb.numFields) (by simp) ?_ ?_
  · intro e; have := congrArg BitVec.toNat e; simp at this; omega
  refine specR_ldEmptyI twX twQ o 2 _ (by decide) (by simp +decide [Env.get]) hNp.1 ?_
  refine specR_ldEmptyI twR twQ o 1 _ (by decide) (by simp +decide [Env.get]) hwl ?_
  obtain ⟨ol, rfl, hbl⟩ := hl
  refine specR_envLoadI twR _ ol _ (by decide) (by simp; rfl) hbl.1 ?_
  have hln : (tb.levelParams.map Enc.idxW).length < 2 ^ 63 := by
    have h1 := blkAt_len (H := C.EH) (o := ol) hbl
    have h2 := ht0.sr.env.1.len
    have h3 := hok.envLay
    omega
  dsimp only [IProjTable.entry]
  refine specR_boolI _ (tb.numParams == np && tb.levelParams.isEmpty) (sev_andB
    (sev_eqB (v1 := BitVec.ofNat 64 tb.numParams) (v2 := BitVec.ofNat 64 np) (by simp +decide [Env.get])
      (by simp +decide [Env.get, bfParams, ctxEnv]) (by rw [ofNat_inj (by omega) (by omega)]; simp))
    (sev_eqB (v1 := BitVec.ofNat 64 (tb.levelParams.map Enc.idxW).length) (v2 := BitVec.ofNat 64 0)
      (by simp +decide [Env.get]) rfl (by rw [ofNat_inj (by omega) (by omega)]; simp))) (fun he => ?_) (fun he => ?_)
  swap
  · rw [he]; exact retB_C false rfl
  rw [he]
  simp only [ite_true]
  obtain ⟨ob, rfl, hbb⟩ := hb
  refine specR_ldEmptyI twX twQ o 5 _ (by decide) (by simp +decide [Env.get]) hwb ?_
  have hsz0 : 0 < tb.bodies.size := by omega
  refine specR_ldEmptyI twX twX ob 1 (Enc.idxW (tb.bodies.getD 0 default)) (by decide) (by simp; rfl)
    (by have := hbb.2 0 (by simpa using hsz0); simpa [Array.getD, hsz0] using this) ?_
  generalize tb.bodies.getD 0 default = b
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · refine specR_ifI _ 0 (by simp +decide [Env.get, bfParams, ctxEnv]) (fun h => absurd rfl h) (fun _ => ?_)
    simp only [fbOf, ite_true, fieldBodyOk]
    refine specR_fnB (aoc_fn hok hc n b) twR _ (by decide)
      ⟨by simp +decide [Env.get, bfParams, ctxEnv], by simp +decide [Env.get], trivial⟩ (fun r s1 H1 hp1 => ?_)
    cases r
    · exact specR_ifZ twR get_cons_eq (specR_returnI _ 0 rfl (fun _ ht => ⟨H1, hp1, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩))
    · refine specR_ifNZ twR (w := 1) get_cons_eq (by decide) ?_
      exact tailB_H hp1 (stv_fn (ctxOK_H hok H1) (towCodes_H hc H1) t) twR _ (by decide)
        ⟨by simp +decide [Env.get, bfParams, ctxEnv], trivial⟩
  · refine specR_ifI _ 1 (by simp +decide [Env.get, bfParams, ctxEnv]) (fun _ => ?_) (fun h => absurd h (by decide))
    simp only [fbOf, show ¬ (1 = 0) by decide, ite_false, fieldBodyOk, bind_assoc, pure_bind]
    refine ILP.callE_spec twR fConstE [ceN] [vv twE] (ceBody C) [Enc.idxW n] (by decide) rfl (by decide) hc.p.ce
      ⟨by simp +decide [Env.get, bfParams, ctxEnv], trivial⟩ (ce_spec ra C hok hc.p.ic s _) (fun c s1 => ?_)
    refine specR_boolI _ (b == c) (sev_eqB (v1 := Enc.idxW b) (v2 := Enc.idxW c) (by simp +decide [Env.get]) (by simp) (idx_eqB _ _))
      (fun he => ?_) (fun he => ?_)
    · rw [he]
      exact tailB_H (List.prefix_refl _) (stv_fn hok hc t) twR _ (by decide)
        ⟨by simp +decide [Env.get, bfParams, ctxEnv], trivial⟩
    · rw [he]; exact retB_C false rfl

/-- One step of a tower. -/
theorem specR_bfI (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : TowCodes C)
    {Hr H : List (BitVec 64)} (hr : Hr <+: H) {s : AState} {Γ : Env} {M : Mem} {D : List MlS} (hD : ∀ x, x ∈ twL → x ∈ D)
    {rest : ProgHOL 64} (t np k n : Nat) (ht : t < pinCount) (hn : n < pinCount) (hnp : np < 2 ^ 63) (hk2 : k < 2) {m : AM Bool}
    (hk : ∀ H' s' Γ', Hr <+: H' → SpecR (σ := σ) (Inv (ctxH C H') s' Γ' [] D) rest s' m (PostB (ctxH C Hr))) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) (bfP C t np k n rest) s
      (byteFieldOk C.fe C.pins.names[t]! np (fbOf k C.pins.names[n]!) >>= fun b => if (!b) = true then pure false else m)
      (PostB (ctxH C Hr)) := by
  refine specR_ldPI (C := ctxH C H) twQ (hD _ (by decide)) t _ (name_cell (ctxOK_H hok H) t ht) ?_
  refine specR_ldPI (C := ctxH C H) twX (hD _ (by decide)) n _ (name_cell (ctxOK_H hok H) n hn) ?_
  refine specR_fnB (C := ctxH C H) (bf_fn ra (ctxOK_H hok H) (towCodes_H hc H) C.pins.names[t]! np k hnp hk2 C.pins.names[n]!)
    twR _ (hD _ (by decide)) ⟨by simp +decide [Env.get_cons]; rfl, rfl, rfl, by simp; rfl, trivial⟩ (fun b s1 H1 hp1 => ?_)
  refine specR_guardNI (C := C) (hr.trans hp1) twR get_cons_eq (fun _ => ?_)
  exact hk H1 s1 _ (hr.trans hp1)

theorem twD (l : List MlS) : ∀ x, x ∈ twL → x ∈ l ++ twL := fun _ h => List.mem_append_right _ h

theorem specR_pinRunT {β : Type} {C : Ctx} (hok : CtxOK C) {H : List (BitVec 64)} {s : AState} {Γ : Env} {M : Mem}
    {D : List MlS} {p : ProgHOL 64} {k : NIdx → AM β} {R : β → BitVec 64 → AState → PState σ → Prop} (i : Nat) (hi : i < pinCount)
    (h : SpecR (Inv (ctxH C H) s Γ M D) p s (k C.pins.names[i]!) R) : SpecR (Inv (ctxH C H) s Γ M D) p s (pinAt i >>= k) R :=
  specR_atEntry fun _ ht0 => specR_runBind (pinAt_ok hok.pinsRel.1 i hi s ht0.sr.pins) h

theorem bvf_fn (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : TowCodes C) (H : List (BitVec 64)) :
    Fn (σ := σ) (ctxH C H) fBvf [] (bitVecFinOk C.fe) (PostB (ctxH C H)) := by
  refine fn_of [] _ hc.bvf (by decide) rfl (fun s => ?_)
  refine specR_prologue (postB_locals _) (Knot.params_none _ _ [] _ (by decide) (by decide)) ?_
  simp only [bitVecFinOk, pinBitVec, pinFin, pinNat]
  refine specR_pinRunT hok PIN_BIT_VEC (by decide) (specR_pinRunT hok PIN_FIN (by decide) ?_)
  refine specR_bfI ra hok hc (List.prefix_refl _) (twD _) PIN_BIT_VEC 1 0 PIN_FIN (by decide) (by decide) (by decide) (by decide)
    (fun H1 s1 Γ1 h1 => ?_)
  refine specR_pinRunT hok PIN_NAT (by decide) ?_
  refine specR_congr (congrFun (and_true_m _).symm _) ?_
  exact specR_bfI ra hok hc h1 (twD _) PIN_FIN 1 1 PIN_NAT (by decide) (by decide) (by decide) (by decide)
    (fun H2 s2 Γ2 h2 => specR_retT (C := ctxH C H) H2 h2)

theorem btw_fn (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : TowCodes C) (H : List (BitVec 64)) :
    Fn (σ := σ) (ctxH C H) fBtw [] (byteTowerOk C.fe) (PostB (ctxH C H)) := by
  refine fn_of [] _ hc.btw (by decide) rfl (fun s => ?_)
  refine specR_prologue (postB_locals _) (Knot.params_none _ _ [] _ (by decide) (by decide)) ?_
  simp only [byteTowerOk, pinBitVec, pinUInt8]
  refine specR_pinRunT hok PIN_UINT8 (by decide) (specR_pinRunT hok PIN_BIT_VEC (by decide) ?_)
  refine specR_bfI ra hok hc (List.prefix_refl _) (twD _) PIN_UINT8 0 0 PIN_BIT_VEC (by decide) (by decide) (by decide) (by decide)
    (fun H1 s1 Γ1 h1 => ?_)
  exact specR_tailB (C := C) (H0 := H) (H := H1) h1 (bvf_fn ra hok hc H1) twR _ (by decide) trivial

theorem ctw_fn (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : TowCodes C) (H : List (BitVec 64)) :
    Fn (σ := σ) (ctxH C H) fCtw [] (charTowerOk C.fe) (PostB (ctxH C H)) := by
  refine fn_of [] _ hc.ctw (by decide) rfl (fun s => ?_)
  refine specR_prologue (postB_locals _) (Knot.params_none _ _ [] _ (by decide) (by decide)) ?_
  simp only [charTowerOk, pinBitVec, pinChar, pinUInt32]
  refine specR_pinRunT hok PIN_CHAR (by decide) (specR_pinRunT hok PIN_UINT32 (by decide) ?_)
  refine specR_bfI ra hok hc (List.prefix_refl _) (twD _) PIN_CHAR 0 1 PIN_UINT32 (by decide) (by decide) (by decide) (by decide)
    (fun H1 s1 Γ1 h1 => ?_)
  refine specR_pinRunT hok PIN_BIT_VEC (by decide) ?_
  refine specR_bfI ra hok hc h1 (twD _) PIN_UINT32 0 0 PIN_BIT_VEC (by decide) (by decide) (by decide) (by decide)
    (fun H2 s2 Γ2 h2 => ?_)
  exact specR_tailB (C := C) (H0 := H) (H := H2) h2 (bvf_fn ra hok hc H2) twR _ (by decide) trivial

theorem otw_fn (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : TowCodes C) (H : List (BitVec 64)) (c : NIdx) :
    Fn (σ := σ) (ctxH C H) fOtw [Enc.idxW c] (byteOpTowerOk C.fe c) (PostB (ctxH C H)) := by
  refine fn_of [twN] _ hc.otw (by decide) rfl (fun s => ?_)
  refine specR_prologue (postB_locals _) (Knot.params_none _ _ [twN] _ (by decide) (by decide)) ?_
  simp only [byteOpTowerOk, pinByteArraySize]
  refine specR_pinRunT hok PIN_BYTE_ARRAY_SIZE (by decide) ?_
  refine specR_ldPI (C := ctxH C H) twQ (by decide) PIN_BYTE_ARRAY_SIZE _ (name_cell (ctxOK_H hok H) _ (by decide)) ?_
  refine specR_boolI _ (c == C.pins.names[PIN_BYTE_ARRAY_SIZE]!) (sev_eqB (v1 := Enc.idxW c)
    (v2 := Enc.idxW C.pins.names[PIN_BYTE_ARRAY_SIZE]!) (by simp +decide [Env.get, ctxEnv]) (by simp; rfl) (idx_eqB _ _))
    (fun he => ?_) (fun he => ?_)
  · rw [he]; exact specR_retT (C := ctxH C H) H (List.prefix_refl _)
  · rw [he]; exact specR_tailB (C := C) (H0 := H) (H := H) (List.prefix_refl _) (btw_fn ra hok hc H) twR _ (by decide) trivial

end

end ConPanqueque.T.Decl
