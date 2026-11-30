import ConPanqueque.T.Ind.NestFields
import ConPanqueque.T.EIntern2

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

end ConPanqueque.T.Ind
