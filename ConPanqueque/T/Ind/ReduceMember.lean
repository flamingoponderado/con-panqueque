import ConPanqueque.T.Ind.NestFields
import ConPanqueque.T.Decl.PinNames
import ConPanqueque.T.EIntern2
import ConPanqueque.T.Ind.BlockTele

/-!
# A member stored at a definition: `whnfTelescope`, `reducedFormer`, `reduceMember` (GENERAL.md §17)

`whnfTel(i, n, e, out)`: the twin's `whnfTelescope mode fe i n e out` (the knot's `whnf` at depth `i`, a `∀` opened at
the free variable `i`), a fresh `[domains block, sort]`.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

def wtI := ofString "wt_i"
def wtN := ofString "wt_n"
def wtE := ofString "wt_e"
def wtO := ofString "wt_o"
def wtW := ofString "wt_w"
def wtS := ofString "wt_s"
def wtA := ofString "wt_a"
def wtB := ofString "wt_b"
def wtF := ofString "wt_f"
def wtB2 := ofString "wt_b2"
def wtO2 := ofString "wt_o2"
def wtR := ofString "wt_r"
def wtZ := ofString "wt_z"
def fWhnfTel := ofString "whnfTelescope"

def wtParams : List MlS := [wtI, wtN, wtE, wtO]
def wtLocals : List MlS := gaaLocals ++ [wtW, wtS, wtA, wtB, wtF, wtB2, wtO2, wtR, wtZ]

def wtBody (C : Ctx) : ProgHOL 64 := prologue wtLocals
  (.seq (.call (some (some (.local, wtW), none)) fW [.const (BitVec.ofNat 64 checkFuel), vv wtI, vv wtE])
  (.seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv wtW)) (.seq eViewP
  (.ite (.cmp .equal (vv lDg) (.const 2))
    (.ite (.cmp .equal (vv wtN) (.const 0))
      (.seq (.assign .local wtS (.load .one (vv lRp))) (alloc2 C wtZ (vv wtO) (vv wtS) (.return (vv wtZ))))
      hang)
    (.ite (.cmp .equal (vv lDg) (.const 6))
      (.ite (.cmp .equal (vv wtN) (.const 0)) hang
      (.seq (.assign .local wtA (.load .one (vv lRp)))
      (.seq (.assign .local wtB (.load .one (.op .add [vv lRp, .const 8])))
      (.seq (.call (some (some (.local, wtF), none)) fInternFVar [vv wtA, vv wtI])
      (.seq (.call (some (some (.local, wtB2), none)) ExI.fInst1F
          [.const (BitVec.ofNat 64 coreWalkFuel), vv wtB, vv wtF, .const 0])
      (.seq (.call (some (some (.local, wtO2), none)) ExPre.fAppend [vv wtO, vv wtA])
      (.seq (.call (some (some (.local, wtR), none)) fWhnfTel
          [.op .add [vv wtI, .const 1], .op .sub [vv wtN, .const 1], vv wtB2, vv wtO2])
        (.return (vv wtR)))))))))
      hang))))))

/-- The code `whnfTelescope` runs besides the knot's `whnf`. -/
structure WTCodes (C : Ctx) : Prop where
  self : C.code.lookup fWhnfTel = some (wtParams.map (fun p => (p, ShapeHOL.one)), wtBody C, .one)
  w : C.code.lookup fW = some (pmap kParams, whnfE C fWB, .one)
  fv : C.code.lookup fInternFVar = some ([(lEty, .one), (lIw, .one)], fvarBody, .one)
  i1 : C.code.lookup ExI.fInst1F = some ([pFu, pH, ExI.pV, ExI.pD].map (fun p => (p, ShapeHOL.one)),
    ExI.fastBody C, .one)
  i1c : ExI.Codes C (ExI.body C)
  app : C.code.lookup ExPre.fAppend = some (ExPre.appParams.map (fun p => (p, ShapeHOL.one)), ExPre.appBody C, .one)

section
variable {σ : Type}

theorem wt_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ wtLocals → (ctxEnv C ++ wtParams.zip vals).get x = none :=
  Knot.params_none C wtLocals wtParams vals (by decide) (by decide)

/-- A telescope's domains and sort: a fresh `[domains, sort]`. -/
def PostWT (C : Ctx) (k : Nat) (r : List EIdx × LIdx) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H' o ob, C.H <+: H' ∧ w = cellA C o ∧ H'[o]? = some (cellA C ob) ∧ BlkAt H' ob (r.1.map Enc.idxW) ∧
    H'[o + 1]? = some (Enc.idxW r.2) ∧ r.1.length = k ∧ SR (ctxH C H') s' st

theorem postWT_locals (C : Ctx) (k : Nat) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostWT C k a w s' st → PostWT C k a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', o, ob, hp, hw, h1, h2, h3, h4, hs⟩ => ⟨H', o, ob, hp, hw, h1, h2, h3, h4, sr_of_eq hs rfl rfl rfl rfl⟩

set_option maxHeartbeats 16000000 in
/-- **`whnfTelescope`**. -/
theorem wt_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (C : Ctx) (hok : CtxOK C)
    (hc : WTCodes C)
    (hW : ∀ (H : List (BitVec 64)) s1, C.H <+: H → ∀ d e', d < 2 ^ 63 → Callee (σ := σ) (ctxH C H) kParams
      [BitVec.ofNat 64 checkFuel, BitVec.ofNat 64 d, Enc.idxW e'] (whnfE C fWB) s1 (whnf mode C.fe checkFuel d e')
      (PostK (ctxH C H))) :
    ∀ n i (e : EIdx) (out : List EIdx) (po : Nat) (H : List (BitVec 64)) (s : AState), C.H <+: H → i + n < 2 ^ 62 →
      BlkAt H po (out.map Enc.idxW) →
      SpecR (σ := σ) (Pre (ctxH C H) s (wtParams.zip [BitVec.ofNat 64 i, BitVec.ofNat 64 n, Enc.idxW e, cellA C po]))
        (wtBody C) s (whnfTelescope mode C.fe i n e out) (PostWT (ctxH C H) (out.length + n)) := by
  intro n
  induction n with
  | zero =>
    intro i e out po H s hp hb hO
    refine specR_prologue (postWT_locals _ _) (wt_none _ _) ?_
    rw [whnfTelescope]
    refine Big.specR_callKC (C := ctxH C H) wtW fW kParams [.const (BitVec.ofNat 64 checkFuel), vv wtI, vv wtE]
      (whnfE C fWB) [BitVec.ofNat 64 checkFuel, BitVec.ofNat 64 i, Enc.idxW e] (by decide) rfl (by decide) hc.w
      ⟨rfl, (by simp +decide [sev, Env.get_cons, Env.get, wtParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, wtParams, ctxEnv]), trivial⟩
      (hW H s hp i e (by omega)) (fun w s1 H1 hp1 _ => ?_)
    have hp1' : H <+: H1 := hp1
    refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [Env.get_cons, Env.get, wtParams, ctxEnv] <;> rfl) ?_
    refine specR_assignI lDh (vv wtW) (Enc.idxW w) (by decide) (by simp +decide [sev, Env.get_cons]) ?_
    refine Big.specR_viewP (C := ctxH C H1) w (by simp) (by simp +decide [Env.get_cons, Env.get] <;> rfl)
      (by simp +decide [Env.get_cons, Env.get, wtParams, ctxEnv] <;> rfl) (by decide) (fun v P hv htn hlenv => ?_)
    refine specR_runBind (show view w s1 = .ok (v, s1) by rw [ConPanqueque.T.view_run, hv]) ?_
    have htl : v.tagN < 2 ^ 64 := by cases v <;> simp [ENodeView.tagN]
    cases v
    case sort l =>
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Env.get, wtParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      simp only [beq_self_eq_true, ite_true]
      refine specR_loadI' wtS (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW l) (by decide)
        (by simp [sev, Env.get_cons]) (by simp)
        (by simpa [encEView, Enc.encSort] using wordsAt_mem0 P (Enc.idxW l) [] []) ?_
      refine specR_dropMem ?_
      refine specR_alloc2I (ctxOK_H hok H1) wtZ (vv wtO) (vv wtS) (cellA C po) (Enc.idxW l) (by decide)
        (fun _ => by simp +decide [sev, Env.get_cons, Env.get, wtParams, ctxEnv])
        (fun _ => by simp +decide [sev, Env.get_cons]) (fun H2 ws hp2 hws => ?_)
      obtain ⟨g0, g1⟩ := img2_get H2 ws (cellA C po) (Enc.idxW l) hws
      have hp2' := (hp2 : H1 <+: H2).trans (img2_prefix H2 ws (cellA C po) (Enc.idxW l) hws)
      exact specR_returnI _ _ (by simp +decide [sev, Env.get_cons] <;> rfl) (fun t ht => ⟨_, H2.length, po,
        hp1'.trans hp2', rfl, g0, blkAt_mono hO (hp1'.trans hp2'), g1, by simp, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    case forallE dom body =>
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      exact specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Env.get, wtParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => specR_hangI) (fun h => absurd h (by decide))
    all_goals
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => specR_hangI)
  | succ n ih =>
    intro i e out po H s hp hb hO
    refine specR_prologue (postWT_locals _ _) (wt_none _ _) ?_
    rw [whnfTelescope]
    refine Big.specR_callKC (C := ctxH C H) wtW fW kParams [.const (BitVec.ofNat 64 checkFuel), vv wtI, vv wtE]
      (whnfE C fWB) [BitVec.ofNat 64 checkFuel, BitVec.ofNat 64 i, Enc.idxW e] (by decide) rfl (by decide) hc.w
      ⟨rfl, (by simp +decide [sev, Env.get_cons, Env.get, wtParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, wtParams, ctxEnv]), trivial⟩
      (hW H s hp i e (by omega)) (fun w s1 H1 hp1 _ => ?_)
    have hp1' : H <+: H1 := hp1
    refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [Env.get_cons, Env.get, wtParams, ctxEnv] <;> rfl) ?_
    refine specR_assignI lDh (vv wtW) (Enc.idxW w) (by decide) (by simp +decide [sev, Env.get_cons]) ?_
    refine Big.specR_viewP (C := ctxH C H1) w (by simp) (by simp +decide [Env.get_cons, Env.get] <;> rfl)
      (by simp +decide [Env.get_cons, Env.get, wtParams, ctxEnv] <;> rfl) (by decide) (fun v P hv htn hlenv => ?_)
    refine specR_runBind (show view w s1 = .ok (v, s1) by rw [ConPanqueque.T.view_run, hv]) ?_
    have hne : BitVec.ofNat 64 (n + 1) ≠ 0#64 := ofNat_ne_zero (n + 1) (by omega) (by omega)
    cases v
    case sort l =>
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      exact specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, wtParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
        (fun h => absurd rfl h) (fun _ => specR_hangI)
    case forallE dom body =>
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, wtParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
        (fun h => absurd rfl h) (fun _ => ?_)
      dsimp only
      refine specR_loadI' wtA (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW dom) (by decide) (by simp [sev, Env.get_cons]) (by simp)
        (by simpa [encEView, Enc.encBind] using wordsAt_mem0 P (Enc.idxW dom) [Enc.idxW body] []) ?_
      refine specR_loadI' wtB _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW body) (by decide) (by simp +decide [sev, Env.get_cons]) rfl
        (by simpa [encEView, Enc.encBind] using wordsAt_mem1 P (Enc.idxW dom) (Enc.idxW body) [] []) ?_
      refine specR_dropMem ?_
      refine ILP.specR_internFVarI ra (ctxOK_H hok H1) hc.fv wtF (vv wtA) (vv wtI) dom i (by omega) (by decide)
        (by simp +decide [sev, Env.get_cons]) (by simp +decide [sev, Env.get_cons, Env.get, wtParams, ctxEnv]) (fun fv s4 => ?_)
      refine ILP.callE_spec (C := ctxH C H1) wtB2 ExI.fInst1F [pFu, pH, ExI.pV, ExI.pD]
        [.const (BitVec.ofNat 64 coreWalkFuel), vv wtB, vv wtF, .const 0] (ExI.fastBody C)
        [BitVec.ofNat 64 coreWalkFuel, Enc.idxW body, Enc.idxW fv, BitVec.ofNat 64 0] (by decide) rfl (by decide) hc.i1
        ⟨rfl, (by simp +decide [sev, Env.get_cons]), (by simp +decide [sev, Env.get_cons]), rfl, trivial⟩
        (ExI.fast_spec ra (ctxH C H1) (ctxOK_H hok H1) (ExIS.codes_H C H1 hc.i1c) s4 coreWalkFuel body fv 0
          CV.coreWalkFuel_lt (by decide)) (fun b2 s5 => ?_)
      refine specR_appendI hok hc.app H1 wtO2 (vv wtO) (vv wtA) (out.map Enc.idxW) (Enc.idxW dom) po
        (blkAt_mono hO hp1') (by decide) (by simp +decide [sev, Env.get_cons, Env.get, wtParams, ctxEnv])
        (by simp +decide [sev, Env.get_cons]) (fun H2 po2 hp2 hb2 => ?_)
      have hb2' : BlkAt H2 po2 ((out ++ [dom]).map Enc.idxW) := by simpa using hb2
      refine specR_congr (m' := whnfTelescope mode C.fe (i + 1) n b2 (out ++ [dom]) >>= fun r => pure r) (by simp) ?_
      refine specR_callNIH (C := ctxH C H2) wtR fWhnfTel wtParams
        [.op .add [vv wtI, .const 1], .op .sub [vv wtN, .const 1], vv wtB2, vv wtO2] (wtBody C)
        [BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 n, Enc.idxW b2, cellA C po2] (by decide) rfl (by decide) hc.self
        ⟨by simp +decide [sev, Env.get_cons, Env.get, wtParams, ctxEnv]; exact e_succ i,
          by simp +decide [sev, Env.get_cons, Env.get, wtParams, ctxEnv]; exact ofNat_succ_sub_one n,
          by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], trivial⟩
        (PostWT (ctxH C H2) ((out ++ [dom]).length + n)) (fun r w _ H' => ∃ o ob, w = cellA C o ∧
          H'[o]? = some (cellA C ob) ∧ BlkAt H' ob (r.1.map Enc.idxW) ∧ H'[o + 1]? = some (Enc.idxW r.2) ∧
          r.1.length = (out ++ [dom]).length + n)
        (fun r w s' st ⟨H', o, ob, hp', hw, h1, h2, h3, h4, hsr⟩ => ⟨H', hp', ⟨o, ob, hw, h1, h2, h3, h4⟩, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu wtParams _ rfl hlk)
          (ih (i + 1) b2 (out ++ [dom]) po2 H2 s5 ((hp.trans hp1').trans hp2) (by omega) hb2'))
        (fun r w s6 H6 hp6 ⟨o6, ob6, hw6, h1, h2, h3, h4⟩ => ?_)
      subst hw6
      exact specR_returnI _ _ (by simp [sev, Env.get_cons]; rfl) (fun t ht => ⟨H6, o6, ob6,
        (hp1'.trans hp2).trans hp6, rfl, h1, h2, h3, by rw [h4]; simp; omega, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    all_goals
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => specR_hangI)

end


/-! ## `reducedFormer` -/

/-- The twin's `reducedFormer`, its type alone. -/
def reducedTy (mode : ConLeche.CheckMode) (fe : IFEnv) (T : EIdx) (n : Nat) : AM EIdx := do
  let (bs, s) ← whnfTelescope mode fe 0 n T []
  let srt ← internSortE s
  closeTelescope bs 0 srt

theorem reducedFormer_eq (mode : ConLeche.CheckMode) (fe : IFEnv) (cv : IConstantVal) (n : Nat) :
    reducedFormer mode fe cv n = (do let ty ← reducedTy mode fe cv.type n; pure { cv with type := ty }) := by
  simp only [reducedFormer, reducedTy, bind_assoc]

def rdfT := ofString "rdf_t"
def rdfN := ofString "rdf_n"
def rdfO := ofString "rdf_o"
def rdfP := ofString "rdf_p"
def rdfB := ofString "rdf_b"
def rdfS := ofString "rdf_s"
def rdfSr := ofString "rdf_sr"
def rdfR := ofString "rdf_r"
def fReducedTy := ofString "reducedFormer"

def rdfParams : List MlS := [rdfT, rdfN]
def rdfLocals : List MlS := [rdfO, rdfP, rdfB, rdfS, rdfSr, rdfR]

def rdfBody (C : Ctx) : ProgHOL 64 := prologue rdfLocals
  (alloc1 C rdfO (.const 0)
  (.seq (.call (some (some (.local, rdfP), none)) fWhnfTel [.const 0, vv rdfN, vv rdfT, vv rdfO])
  (.seq (.assign .local rdfB (.load .one (vv rdfP)))
  (.seq (.assign .local rdfS (.load .one (.op .add [vv rdfP, .const 8])))
  (.seq (.call (some (some (.local, rdfSr), none)) fInternSort [vv rdfS])
  (.seq (.call (some (some (.local, rdfR), none)) fCtg [.const 0, .const 0, vv rdfB, .const 0, vv rdfSr])
    (.return (vv rdfR))))))))

/-- The code `reducedFormer` runs besides the knot's `whnf`. -/
structure RDFCodes (C : Ctx) : Prop where
  self : C.code.lookup fReducedTy = some (rdfParams.map (fun p => (p, ShapeHOL.one)), rdfBody C, .one)
  wt : WTCodes C
  srt : C.code.lookup fInternSort = some ([(lEu, .one)], sortBody, .one)
  ctg : CTGCodes C

section
variable {σ : Type}

theorem rdf_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ rdfLocals → (ctxEnv C ++ rdfParams.zip vals).get x = none :=
  Knot.params_none C rdfLocals rdfParams vals (by decide) (by decide)

set_option maxHeartbeats 8000000 in
/-- **`reducedFormer`**, its type. -/
theorem rdf_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (C : Ctx) (hok : CtxOK C)
    (hc : RDFCodes C)
    (hW : ∀ (H : List (BitVec 64)) s1, C.H <+: H → ∀ d e', d < 2 ^ 63 → Callee (σ := σ) (ctxH C H) kParams
      [BitVec.ofNat 64 checkFuel, BitVec.ofNat 64 d, Enc.idxW e'] (whnfE C fWB) s1 (whnf mode C.fe checkFuel d e')
      (PostK (ctxH C H)))
    (T : EIdx) (n : Nat) (hn : n < 2 ^ 58) (H : List (BitVec 64)) (hp : C.H <+: H) (s : AState) :
    SpecR (σ := σ) (Pre (ctxH C H) s (rdfParams.zip [Enc.idxW T, BitVec.ofNat 64 n])) (rdfBody C) s
      (reducedTy mode C.fe T n) (PostK (ctxH C H)) := by
  refine specR_prologue (postK_locals _) (rdf_none _ _) ?_
  refine specR_alloc1I (ctxOK_H hok H) rdfO (.const 0) 0 (by decide) (fun _ => rfl) (fun H1 ws hp1 hws => ?_)
  have g := img1_get H1 ws (0 : BitVec 64) hws
  have hp1' := (hp1 : H <+: H1).trans (img1_prefix H1 ws (0 : BitVec 64) hws)
  unfold reducedTy
  refine specR_callNIH (C := ctxH C _) rdfP fWhnfTel wtParams [.const 0, vv rdfN, vv rdfT, vv rdfO] (wtBody C)
    [BitVec.ofNat 64 0, BitVec.ofNat 64 n, Enc.idxW T, cellA C H1.length] (by decide) rfl (by decide) hc.wt.self
    ⟨rfl, by simp +decide [sev, Env.get_cons, Env.get, rdfParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, rdfParams, ctxEnv],
      by simp +decide [sev, Env.get_cons]; rfl, trivial⟩
    (PostWT (ctxH C _) ([].length + n)) (fun r w _ H' => ∃ o ob, w = cellA C o ∧ H'[o]? = some (cellA C ob) ∧
      BlkAt H' ob (r.1.map Enc.idxW) ∧ H'[o + 1]? = some (Enc.idxW r.2) ∧ r.1.length = [].length + n)
    (fun r w s' st ⟨H', o, ob, hp', hw, h1, h2, h3, h4, hsr⟩ => ⟨H', hp', ⟨o, ob, hw, h1, h2, h3, h4⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu wtParams _ rfl hlk)
      (wt_spec ra mode C hok hc.wt hW n 0 T [] H1.length _ s (hp.trans hp1') (by omega)
        ⟨by simpa using g, fun i hi => absurd hi (by simp)⟩))
    (fun r w s1 H2 hp2 ⟨o2, ob2, hw2, h1, h2, h3, h4⟩ => ?_)
  subst hw2
  have hp2' : _ <+: H2 := hp2
  obtain ⟨bs, l⟩ := r
  simp only at h2 h3 h4 ⊢
  refine UD.specR_heapLoadI' (C := ctxH C H2) rdfB (vv rdfP) o2 _ h1 (by decide) (by simp [sev, Env.get_cons]; rfl) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H2) rdfS _ (o2 + 1) _ h3 (by decide)
    (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C o2) ?_
  refine ILP.callE_spec (C := ctxH C H2) rdfSr fInternSort [lEu] [vv rdfS] sortBody [Enc.idxW l] (by decide) rfl
    (by decide) hc.srt ⟨by simp +decide [sev, Env.get_cons], trivial⟩
    (sort_body_spec ra (ctxH C H2) (ctxOK_H hok H2) s1 l) (fun srt s2 => ?_)
  refine specR_congr (m' := closeTelescopeGo 0 0 (bs.drop 0) srt >>= fun r => pure r) (by simp [closeTelescope]) ?_
  refine specR_callNIH (C := ctxH C H2) rdfR fCtg ctgParams [.const 0, .const 0, vv rdfB, .const 0, vv rdfSr] ctgBody
    [BitVec.ofNat 64 0, BitVec.ofNat 64 0, cellA C ob2, BitVec.ofNat 64 0, Enc.idxW srt] (by decide) rfl (by decide)
    hc.ctg.self
    ⟨rfl, rfl, by simp +decide [sev, Env.get_cons], rfl, by simp +decide [sev, Env.get_cons], trivial⟩
    (PostK (ctxH C H2)) (fun a w _ _ => w = Enc.idxW a)
    (fun (a : EIdx) (w : BitVec 64) (s' : AState) (st : PState σ) ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ctgParams _ rfl hlk)
      (ctg_spec ra C hok hc.ctg 0 (by decide) bs ob2 (by simp at h4; omega) srt bs.length 0 0 H2 s2 (by omega)
        (by omega) (by simp at h4; omega) ((hp.trans hp1').trans hp2') h2))
    (fun a w s3 H3 hp3 hw3 => ?_)
  subst hw3
  exact specR_returnI _ _ (by simp [sev, Env.get_cons]) (fun tt htt => ⟨H3, (hp1'.trans hp2').trans hp3, rfl,
    sr_of_eq htt.sr rfl rfl rfl rfl⟩)

end


/-! ## `reduceMember` -/

/-- The twin's `reduceMember`, on the member's constant. -/
def reducedCv (mode : ConLeche.CheckMode) (fe : IFEnv) (cv : IConstantVal) (n : Nat) : AM IConstantVal := do
  if ← formerDefHeaded cv then
    if (← declinedAtDefinition).contains cv.name then
      fail (.notImplemented "this family stored at a definition")
    else do
      checkConstantVal mode fe cv false false false
      let cvR ← reducedFormer mode fe cv n
      unless ← isDefEqCore mode fe checkFuel 0 cv.type cvR.type do
        fail (.invalid "direct sum: a type former's declared type and its reduct differ")
      pure cvR
  else pure cv

theorem reduceMember_eq (mode : ConLeche.CheckMode) (fe : IFEnv) (ms : MemberShape) (nP : Nat) :
    reduceMember mode fe ms nP = (do let cv ← reducedCv mode fe ms.cvT (nP + ms.nIdx); pure { ms with cvT := cv }) := by
  unfold reduceMember reducedCv
  simp only [bind_assoc]
  congr 1; funext b
  cases b
  · simp only [Bool.false_eq_true, ite_false, pure_bind]
  · simp only [ite_true, bind_assoc]
    congr 1; funext l
    split
    · simp only [fail_bind']
    · simp only [bind_assoc, pure_bind]
      congr 1; funext u; congr 1; funext cvR; congr 1; funext d
      split <;> simp only [pure_bind, fail_bind']

theorem declinedAtDefinition_run {C : Ctx} (hok : CtxOK C) {s : AState} (hp : s.pins = C.pins) :
    declinedAtDefinition s = .ok ([C.pins.names[49]!, C.pins.names[8]!, C.pins.names[9]!, C.pins.names[28]!, C.pins.names[53]!, C.pins.names[55]!, C.pins.names[57]!], s) := by
  unfold declinedAtDefinition
  iterate 7 refine (pinAt_step hok hp _ (by decide) _).trans ?_
  rfl

theorem declined_contains (C : Ctx) (n : NIdx) :
    [C.pins.names[49]!, C.pins.names[8]!, C.pins.names[9]!, C.pins.names[28]!, C.pins.names[53]!, C.pins.names[55]!, C.pins.names[57]!].contains n =
      (pinIn C 49 50 n || pinIn C 8 10 n || pinIn C 28 29 n || pinIn C 53 54 n || pinIn C 55 56 n || pinIn C 57 58 n) := by
  rw [Bool.eq_iff_iff]; simp [pinIn, List.range', or_assoc]

def rmcQ := ofString "rmc_q"
def rmcN := ofString "rmc_n"
def rmcT := ofString "rmc_t"
def rmcR := ofString "rmc_r"
def rmcNm := ofString "rmc_nm"
def rmcH := ofString "rmc_h"
def rmcY := ofString "rmc_y"
def rmcTy := ofString "rmc_ty"
def rmcB := ofString "rmc_b"
def rmcL := ofString "rmc_l"
def rmcZ := ofString "rmc_z"
def fReduceMember := ofString "reduceMember"

def rmcParams : List MlS := [rmcQ, rmcN]
def rmcLocals : List MlS := [rmcT, rmcR, rmcNm, rmcH, rmcY, rmcTy, rmcB, rmcL, rmcZ]

def rmcPin (C : Ctx) (i e : Nat) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.call (some (some (.local, rmcH), none)) fPim [vv rmcNm, .const (BitVec.ofNat 64 i), .const (BitVec.ofNat 64 e)])
  (.ite (.cmp .notEqual (vv rmcH) (.const 0)) hang rest)

def rmcBody (C : Ctx) : ProgHOL 64 := prologue rmcLocals
  (.seq (.assign .local rmcT (.load .one (.op .add [vv rmcQ, .const 16])))
  (.seq (.call (some (some (.local, rmcR), none)) WC.fFs [vv rmcT])
  (.ite (.cmp .notEqual (vv rmcR) (.const 0)) (.return (vv rmcQ))
  (.seq (.assign .local rmcNm (.load .one (vv rmcQ)))
  (rmcPin C 49 50 (rmcPin C 8 10 (rmcPin C 28 29 (rmcPin C 53 54 (rmcPin C 55 56 (rmcPin C 57 58
  (.seq (.call (some (some (.local, rmcY), none)) fCcv [vv rmcQ, .const 0, .const 0, .const 0])
  (.seq (.call (some (some (.local, rmcTy), none)) fReducedTy [vv rmcT, vv rmcN])
  (.seq (.call (some (some (.local, rmcB), none)) fD [.const (BitVec.ofNat 64 checkFuel), .const 0, vv rmcT, vv rmcTy])
  (.ite (.cmp .equal (vv rmcB) (.const 0)) hang
  (.seq (.assign .local rmcL (.load .one (.op .add [vv rmcQ, .const 8])))
    (alloc3 C rmcZ (vv rmcNm) (vv rmcL) (vv rmcTy) (.return (vv rmcZ))))))))))))))))))

/-- The code `reduceMember` runs besides the knot. -/
structure RMCCodes (C : Ctx) : Prop where
  self : C.code.lookup fReduceMember = some (rmcParams.map (fun p => (p, ShapeHOL.one)), rmcBody C, .one)
  fs : C.code.lookup WC.fFs = some ([(WC.fsT, ShapeHOL.one)], WC.fsBody, .one)
  pir : C.code.lookup ExM.fPir = some ([(pFu, .one), (pH, .one)], ExM.pirBody, .one)
  rdf : RDFCodes C

section
variable {σ : Type}

theorem rmc_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ rmcLocals → (ctxEnv C ++ rmcParams.zip vals).get x = none :=
  Knot.params_none C rmcLocals rmcParams vals (by decide) (by decide)

/-- A pin check that only goes on when the name is not at the pins `i … e`. -/
theorem specR_pimSkip {β : Type} {C : Ctx} (hok : CtxOK C)
    (hpim : C.code.lookup fPim = some (Decl.pmParams.map (fun p => (p, ShapeHOL.one)), pimBody C, .one))
    {H : List (BitVec 64)} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64} {m : AM β}
    {R : β → BitVec 64 → AState → PState σ → Prop} (hpH : C.H <+: H) (n : NIdx) (i e : Nat) (he : e ≤ pinCount)
    (hie : i ≤ e) (hx : rmcH ∈ D) (hen : Γ.get rmcNm = some (Enc.idxW n))
    (hk : pinIn C i e n = false → ∀ H', H <+: H' →
      SpecR (Inv (ctxH C H') s ((rmcH, 0) :: Γ) [] D) rest s m R) :
    SpecR (Inv (ctxH C H) s Γ M D) (rmcPin C i e rest) s m R := by
  unfold rmcPin
  refine specR_pureBind (pinIn C i e n) ?_
  refine specR_callNIH (C := ctxH C H) rmcH fPim Decl.pmParams
    [vv rmcNm, .const (BitVec.ofNat 64 i), .const (BitVec.ofNat 64 e)] (pimBody C)
    [Enc.idxW n, BitVec.ofNat 64 i, BitVec.ofNat 64 e] (by decide) rfl hx hpim
    ⟨by simp [sev, hen], rfl, rfl, trivial⟩
    (fun r w s' st => (pure (pinIn C i e n) : AM Bool) s = .ok (r, s') ∧ PostB (ctxH C H) r w s' st)
    (fun r w s' _ => (pure (pinIn C i e n) : AM Bool) s = .ok (r, s') ∧ w = boolW r)
    (fun r w s' st ⟨hrun, H', hp', hw, hsr⟩ => ⟨H', hp', ⟨hrun, hw⟩, hsr⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu Decl.pmParams _ rfl hlk)
      (pim_spec (σ := σ) C hok hpim s n e he (e - i) i H hpH rfl hie)))
    (fun r w s1 H1 hp1 ⟨hrun, hw⟩ => ?_)
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨hr, hs1⟩ := hrun
  subst hw hr hs1
  cases hpin : pinIn C i e n
  · refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, boolW, hpin, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun h => absurd rfl h) (fun _ => ?_)
    have := hk hpin H1 hp1
    simp only [boolW, Bool.false_eq_true, ite_false]
    exact this
  · exact specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, boolW, hpin, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => specR_hangI) (fun h => absurd h (by decide))

end


section
variable {σ : Type}

/-- The member's constant after the reduction: a record, fresh when it changed. -/
def PostRMC (C : Ctx) (cv : IConstantVal) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H' o, C.H <+: H' ∧ w = cellA C o ∧ CVRep C H' o cv ∧ SR (ctxH C H') s' st

theorem postRMC_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostRMC C a w s' st → PostRMC C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', o, hp, hw, h1, hs⟩ => ⟨H', o, hp, hw, h1, sr_of_eq hs rfl rfl rfl rfl⟩

set_option maxHeartbeats 32000000 in
/-- **`reduceMember`**, on the member's constant record. -/
theorem rmc_spec (mode : ConLeche.CheckMode) (fe : IFEnv) (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx)
    (hok : CtxOK C) (hs : C.side = false) (hcc : CcvCodes mode C) (hc : RMCCodes C)
    (hW : ∀ (H : List (BitVec 64)) s1, C.H <+: H → ∀ d e', d < 2 ^ 63 → Callee (σ := σ) (ctxH C H) kParams
      [BitVec.ofNat 64 checkFuel, BitVec.ofNat 64 d, Enc.idxW e'] (whnfE C fWB) s1 (whnf mode C.fe checkFuel d e')
      (PostK (ctxH C H)))
    (hfe : fe = C.fe) (cv : IConstantVal) (q n : Nat) (hn : n < 2 ^ 58) (H : List (BitVec 64)) (hp : C.H <+: H)
    (hcv : CVRep C H q cv) (hlen : cv.levelParams.length < 2 ^ 62) (ks : List ConLeche.Name)
    (hkl : ks.length = cv.levelParams.length)
    (hks : ∀ j (hj : j < cv.levelParams.length), denoteN C.St.ns cv.levelParams[j] = some (ks[j]'(by omega)))
    (s : AState) :
    SpecR (σ := σ) (Pre (ctxH C H) s (rmcParams.zip [cellA C q, BitVec.ofNat 64 n])) (rmcBody C) s
      (reducedCv mode fe cv n) (PostRMC (ctxH C H)) := by
  subst hfe
  refine specR_prologue (postRMC_locals _) (rmc_none _ _) ?_
  have hcv0 := hcv
  obtain ⟨hn0, ⟨wl, hwl, ol, hwlo, hebl⟩, hty⟩ := hcv
  have hbl : BlkAt H ol (cv.levelParams.map Enc.idxW) := hebl
  have hokH := ctxOK_H hok H
  refine UD.specR_heapLoadI' (C := ctxH C H) rmcT _ (q + 2) _ hty (by decide)
    (by simp +decide [sev, Env.get, rmcParams, ctxEnv]; exact cellA_add_ofNat C q 2) ?_
  unfold reducedCv formerDefHeaded
  simp only [bind_assoc]
  refine specR_callNIH (C := ctxH C H) rmcR WC.fFs [WC.fsT] [vv rmcT] WC.fsBody [Enc.idxW cv.type] (by decide) rfl
    (by decide) hc.fs ⟨by simp +decide [sev, Env.get_cons], trivial⟩
    (fun a w s' st => formerResSort cv.type s = .ok (a, s') ∧ PostOL (ctxH C H) s a w s' st)
    (fun a w s' _ => formerResSort cv.type s = .ok (a, s') ∧ s' = s ∧ w = optWG Enc.idxW a)
    (fun a w s' st ⟨hrun, h1, h2, H', hp', h3⟩ => ⟨H', hp', ⟨hrun, h1, h2⟩, by subst h1; exact h3⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu [WC.fsT] _ rfl hlk)
      (WC.fs_spec (ctxH C H) hc.pir s cv.type)))
    (fun r w s1 H1 hp1 ⟨_, hs1, hw⟩ => ?_)
  subst s1 hw
  have hp1' : H <+: H1 := hp1
  rcases r with _ | u
  swap
  · have hne2 : ¬ Enc.idxW u + 1 = 0 := lidxW_add_one_ne u
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne2)
      (fun _ => ?_) (fun h => absurd h (by decide))
    simp only [pure_bind, Bool.false_eq_true, ite_false]
    exact specR_returnI _ (cellA C q) (by simp +decide [sev, Env.get, rmcParams, ctxEnv])
      (fun tt htt => ⟨H1, q, hp1', rfl, cvRep_mono hp1' hcv0, sr_of_eq htt.sr rfl rfl rfl rfl⟩)
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
    (fun h => absurd rfl h) (fun _ => ?_)
  simp only [pure_bind, ite_true]
  refine specR_atEntry fun t1 ht1 => ?_
  refine specR_runBind (declinedAtDefinition_run hok ht1.sr.pins) ?_
  rw [declined_contains]
  refine UD.specR_heapLoadI' (C := ctxH C H1) rmcNm (vv rmcQ) q _ (get_prefix hn0 hp1') (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, rmcParams, ctxEnv]; rfl) ?_
  have hpH1 : C.H <+: H1 := hp.trans hp1'
  refine specR_pimSkip hok hcc.pim hpH1 cv.name 49 50 (by decide) (by decide) (by decide)
    (by simp +decide [Env.get_cons]) (fun h1 H2 hp2 => ?_)
  refine specR_pimSkip hok hcc.pim (hpH1.trans hp2) cv.name 8 10 (by decide) (by decide) (by decide)
    (by simp +decide [Env.get_cons]) (fun h2 H3 hp3 => ?_)
  refine specR_pimSkip hok hcc.pim ((hpH1.trans hp2).trans hp3) cv.name 28 29 (by decide) (by decide) (by decide)
    (by simp +decide [Env.get_cons]) (fun h3 H4 hp4 => ?_)
  refine specR_pimSkip hok hcc.pim (((hpH1.trans hp2).trans hp3).trans hp4) cv.name 53 54 (by decide) (by decide) (by decide)
    (by simp +decide [Env.get_cons]) (fun h4 H41 hp41 => ?_)
  refine specR_pimSkip hok hcc.pim ((((hpH1.trans hp2).trans hp3).trans hp4).trans hp41) cv.name 55 56 (by decide) (by decide) (by decide)
    (by simp +decide [Env.get_cons]) (fun h5 H42 hp42 => ?_)
  refine specR_pimSkip hok hcc.pim (((((hpH1.trans hp2).trans hp3).trans hp4).trans hp41).trans hp42) cv.name 57 58 (by decide) (by decide) (by decide)
    (by simp +decide [Env.get_cons]) (fun h6 H5 hp5 => ?_)
  simp only [h1, h2, h3, h4, h5, h6, Bool.false_or, Bool.false_eq_true, ite_false]
  have hp05 : H <+: H5 := hp1'.trans (hp2.trans (hp3.trans (hp4.trans (hp41.trans (hp42.trans hp5)))))
  refine specR_callNIH (C := ctxH C H5) rmcY fCcv ccvParams [vv rmcQ, .const 0, .const 0, .const 0] (ccvBody C)
    [cellA C q, boolW false, boolW false, boolW false] (by decide) rfl (by decide) hcc.ccv
    ⟨by simp +decide [sev, Env.get_cons, Env.get, rmcParams, ctxEnv], rfl, rfl, rfl, trivial⟩
    (Decl.PostU (ctxH C H5)) (fun _ _ _ _ => True)
    (fun (a : Unit) (w : BitVec 64) (s' : AState) (st : PState σ) ⟨H', hp', hsr⟩ => ⟨H', hp', trivial, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ccvParams _ rfl hlk)
      (ccv_full mode (ctxH C H5) (ctxOK_H hok H5) hcc.g hcc.pr hcc.pim hcc.non ra hs (by ctx_tr hcc.k) (by ctx_tr hcc.ac) hcc.cl
        (by ctx_tr hcc.lso) hcc.ndh hcc.ndg hcc.lbb (by ctx_tr hcc.cB) hcc.bvb hcc.hf (by ctx_tr hcc.cF) hcc.fvb hcc.atl
        (by ctx_tr hcc.al) hcc.crff (by ctx_tr hcc.crf) hcc.ens C.fe rfl cv false false false q ol (get_prefix hn0 hp05)
        (by show H5[q + 1]? = _; rw [get_prefix hwl hp05, hwlo]; rfl) (get_prefix hty hp05) (blkAt_mono hbl hp05) hlen ks
        hkl hks s))
    (fun _ w s6 H6 hp6 _ => ?_)
  have hp6' : H5 <+: H6 := hp6
  rw [reducedFormer_eq]
  simp only [bind_assoc, pure_bind]
  refine specR_callNIH (C := ctxH C H6) rmcTy fReducedTy rdfParams [vv rmcT, vv rmcN] (rdfBody C)
    [Enc.idxW cv.type, BitVec.ofNat 64 n] (by decide) rfl (by decide) hc.rdf.self
    ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons, Env.get, rmcParams, ctxEnv], trivial⟩
    (PostK (ctxH C H6)) (fun a w _ _ => w = Enc.idxW a)
    (fun (a : EIdx) (w : BitVec 64) (s' : AState) (st : PState σ) ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu rdfParams _ rfl hlk)
      (rdf_spec ra mode C hok hc.rdf hW cv.type n hn H6 (hp.trans (hp05.trans hp6')) s6))
    (fun ty w s7 H7 hp7 hw7 => ?_)
  subst hw7
  have hp7' : H6 <+: H7 := hp7
  have hok7 := ctxOK_H hok H7
  have hk7 := kcodes_H hcc.k H7
  refine specR_callCB (C := ctxH C H7) rmcB fD dParams
    [.const (BitVec.ofNat 64 checkFuel), .const 0, vv rmcT, vv rmcTy]
    (dE (ctxH C H7)) [BitVec.ofNat 64 checkFuel, BitVec.ofNat 64 0, Enc.idxW cv.type, Enc.idxW ty] (by decide) rfl
    (by decide) hk7.ed
    ⟨rfl, rfl, by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], trivial⟩
    (Comp.defeqTop ra mode hok7 hk7 (allCodes_H hcc.ac H7) hs s7 0 (by decide) cv.type ty) (fun bq s8 H8 hp8 _ => ?_)
  have hp8' : H7 <+: H8 := hp8
  have hp08 : H <+: H8 := hp05.trans (hp6'.trans (hp7'.trans hp8'))
  cases bq
  · exact specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
    (fun h => absurd rfl h) (fun _ => ?_)
  simp only [ite_true]
  refine UD.specR_heapLoadI' (C := ctxH C H8) rmcL _ (q + 1) _ (get_prefix hwl hp08) (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, rmcParams, ctxEnv]; exact cellA_add8 C q) ?_
  refine specR_alloc3I (ctxOK_H hok H8) rmcZ (vv rmcNm) (vv rmcL) (vv rmcTy) (Enc.idxW cv.name) wl (Enc.idxW ty)
    (by decide) (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => by simp +decide [sev, Env.get_cons])
    (fun _ => by simp +decide [sev, Env.get_cons]) (fun H9 ws hp9 hws => ?_)
  obtain ⟨g0, g1, g2⟩ := img3_get H9 ws (Enc.idxW cv.name) wl (Enc.idxW ty) hws
  have hp9' := (hp9 : H8 <+: H9).trans (img3_prefix H9 ws (Enc.idxW cv.name) wl (Enc.idxW ty) hws)
  refine specR_returnI _ (cellA C H9.length) (by simp [sev, Env.get_cons]; rfl) (fun tt htt => ?_)
  exact ⟨_, H9.length, hp08.trans hp9', rfl, ⟨g0, ⟨wl, g1, ol, hwlo, eblk_mono hebl (hp08.trans hp9')⟩, g2⟩,
    sr_of_eq htt.sr rfl rfl rfl rfl⟩

end

end ConPanqueque.T.Ind
