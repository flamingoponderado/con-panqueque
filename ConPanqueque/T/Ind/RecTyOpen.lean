import ConPanqueque.T.Ind.BlockAgree

/-!
# `openPisAtFvars` (one binder at a time), the variables as a linked list

`oaBody(n, h, i)`: the twin's `openPisAtFvars n h i` (`Arena/Core.lean`): at each `∀` the domain's free variable
`fvar i dom`, the body instantiated at it (`instantiate1Fast`), then the rest. Answers `0` for `none`, else a pair
block `[variables, residual]`, the variables a linked list (`ELink`: `0`, or a node `[h, next]`).
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.Decl ConPanqueque.T.WC

/-- A linked list of expression handles: `0`, or a node `[h, next]`. -/
def ELink (HB : BitVec 64) (H : List (BitVec 64)) : BitVec 64 → List EIdx → Prop
  | w, [] => w = 0
  | w, x :: xs => ∃ o, w = HB + BitVec.ofNat 64 (8 * o) ∧ H[o]? = some (Enc.idxW x) ∧ ∃ w', H[o + 1]? = some w' ∧
      ELink HB H w' xs

theorem eLink_mono {HB : BitVec 64} {H H' : List (BitVec 64)} (hp : H <+: H') :
    ∀ (w : BitVec 64) (xs : List EIdx), ELink HB H w xs → ELink HB H' w xs
  | _, [], h => h
  | _, _ :: xs, ⟨o, h1, h2, w', h3, h4⟩ => ⟨o, h1, get_prefix h2 hp, w', get_prefix h3 hp, eLink_mono hp w' xs h4⟩

def oaN := ofString "oa_n"
def oaH := ofString "oa_h"
def oaI := ofString "oa_i"
def oaDm := ofString "oa_dm"
def oaB := ofString "oa_b"
def oaV := ofString "oa_v"
def oaE := ofString "oa_e"
def oaR := ofString "oa_r"
def oaL := ofString "oa_l"
def oaQ := ofString "oa_q"
def oaO := ofString "oa_o"
def oaP := ofString "oa_p"
def fOa := ofString "openPisAtFvarsL"

def oaParams : List MlS := [oaN, oaH, oaI]
def oaLocals : List MlS := [lFl, lDh, lDt, lDg, lDi, lRp, lRn, oaDm, oaB, oaV, oaE, oaR, oaL, oaQ, oaO, oaP]

def oaBody (C : Ctx) : ProgHOL 64 := prologue oaLocals
  (.ite (.cmp .equal (vv oaN) (.const 0))
    (alloc2 C oaO (.const 0) (vv oaH) (.return (vv oaO)))
  (.ite (tagIsE oaH 6)
    (.seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv oaH)) (.seq eViewP
    (.seq (.assign .local oaDm (.load .one (vv lRp)))
    (.seq (.assign .local oaB (.load .one (.op .add [vv lRp, .const 8])))
    (.seq (.call (some (some (.local, oaV), none)) fInternFVar [vv oaDm, vv oaI])
    (.seq (.call (some (some (.local, oaE), none)) ExI.fInst1F
        [.const (BitVec.ofNat 64 coreWalkFuel), vv oaB, vv oaV, .const 0])
    (.seq (.call (some (some (.local, oaR), none)) fOa
        [.op .sub [vv oaN, .const 1], vv oaE, .op .add [vv oaI, .const 1]])
    (.ite (.cmp .equal (vv oaR) (.const 0)) (.return (.const 0))
    (.seq (.assign .local oaL (.load .one (vv oaR)))
    (.seq (.assign .local oaQ (.load .one (.op .add [vv oaR, .const 8])))
    (alloc2 C oaO (vv oaV) (vv oaL)
    (alloc2 C oaP (vv oaO) (vv oaQ) (.return (vv oaP)))))))))))))))
    (.return (.const 0))))

structure OACodes (C : Ctx) : Prop where
  fv : C.code.lookup fInternFVar = some ([(lEty, .one), (lIw, .one)], fvarBody, .one)
  i1 : C.code.lookup ExI.fInst1F = some ([pFu, pH, ExI.pV, ExI.pD].map (fun p => (p, ShapeHOL.one)),
    ExI.fastBody C, .one)
  i1c : ExI.Codes C (ExI.body C)
  self : C.code.lookup fOa = some (oaParams.map (fun p => (p, ShapeHOL.one)), oaBody C, .one)

section
variable {σ : Type}

/-- `0` for `none`, else the pair block `[variables (linked), residual]`. -/
def PostOA (C : Ctx) (o : Option (List EIdx × EIdx)) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H', C.H <+: H' ∧ SR (ctxH C H') s' st ∧ (o = none → w = 0) ∧
    ∀ fvs e', o = some (fvs, e') → ∃ ob wl, w = cellA C ob ∧ H'[ob]? = some wl ∧
      H'[ob + 1]? = some (Enc.idxW e') ∧ ELink C.HB H' wl fvs

theorem postOA_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostOA C a w s' st → PostOA C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', hp, hs, h1, h2⟩ => ⟨H', hp, sr_of_eq hs rfl rfl rfl rfl, h1, h2⟩

theorem oa_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ oaLocals → (ctxEnv C ++ oaParams.zip vals).get x = none :=
  Knot.params_none C oaLocals oaParams vals (by decide) (by decide)

set_option maxHeartbeats 16000000 in
/-- **`openPisAtFvars`**, the variables linked. -/
theorem oa_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : OACodes C) :
    ∀ n (h : EIdx) (i : Nat) (H : List (BitVec 64)) (s : AState), C.H <+: H → n < 2 ^ 62 → i + n < 2 ^ 63 →
      SpecR (σ := σ) (Pre (ctxH C H) s (oaParams.zip [BitVec.ofNat 64 n, Enc.idxW h, BitVec.ofNat 64 i]))
        (oaBody C) s (openPisAtFvars n h i) (PostOA (ctxH C H)) := by
  intro n
  induction n with
  | zero =>
    intro h i H s hp hn hin
    refine specR_prologue (postOA_locals _) (oa_none _ _) ?_
    rw [openPisAtFvars]
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, oaParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    refine specR_alloc2I (ctxOK_H hok H) oaO (.const 0) (vv oaH) 0 (Enc.idxW h) (by decide) (fun _ => rfl)
      (fun _ => by simp +decide [sev, Env.get, oaParams, ctxEnv]) (fun H2 ws hp2 hws => ?_)
    obtain ⟨g0, g1⟩ := img2_get H2 ws 0 (Enc.idxW h) hws
    have hpre := img2_prefix H2 ws 0 (Enc.idxW h) hws
    have hp2' : H <+: H2 := hp2
    exact specR_returnI _ (cellA C H2.length) (by simp +decide [Env.get] <;> rfl)
      (fun t ht => ⟨_, hp2'.trans hpre, sr_of_eq ht.sr rfl rfl rfl rfl, (fun h => by cases h), fun fvs e' he => by
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨H2.length, 0, rfl, g0, g1, rfl⟩⟩)
  | succ n ih =>
    intro h i H s hp hn hin
    refine specR_prologue (postOA_locals _) (oa_none _ _) ?_
    rw [openPisAtFvars]
    have hne := ofNat_succ_ne n (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, oaParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
      (fun h => absurd rfl h) (fun _ => ?_)
    refine Knot.specR_tagIteV oaH h 6 (by decide) (by decide) (by simp +decide [Env.get, oaParams, ctxEnv]) (fun htg => ?_) (fun htg => ?_)
    swap
    · rw [ite_eq_right (show ¬ (h.tag == ETag.forallE) = true by simpa [ETag.forallE] using htg)]
      exact specR_returnI _ 0 rfl (fun t ht => ⟨H, List.prefix_refl _, sr_of_eq ht.sr rfl rfl rfl rfl,
        fun _ => rfl, fun fvs e hr => by cases hr⟩)
    rw [ite_eq_left (show (h.tag == ETag.forallE) = true by simp [htg, ETag.forallE])]
    refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [Env.get, ctxEnv] <;> rfl) ?_
    refine specR_assignI lDh (vv oaH) (Enc.idxW h) (by decide) (by simp +decide [Env.get, oaParams, ctxEnv]) ?_
    refine Big.specR_viewP (C := ctxH C H) h (by simp) (by simp +decide [Env.get] <;> rfl)
      (by simp +decide [Env.get, ctxEnv] <;> rfl) (by decide) (fun v P hv htn _ => ?_)
    refine specR_congr (Big.view_bind_eq h v _ s hv) ?_
    have h6 : v.tagN = 6 := by rw [htn, htg]; rfl
    obtain ⟨dom, b, rfl⟩ : ∃ dom b, v = .forallE dom b := by cases v <;> simp [ENodeView.tagN] at h6 ⊢
    dsimp only
    refine specR_loadI' oaDm (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW dom) (by decide) (by simp) (by simp)
      (by simpa [encEView, Enc.encBind] using wordsAt_mem0 P (Enc.idxW dom) [Enc.idxW b] []) ?_
    refine specR_loadI' oaB _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW b) (by decide) (by simp +decide [sev]) rfl
      (by simpa [encEView, Enc.encBind] using wordsAt_mem1 P (Enc.idxW dom) (Enc.idxW b) [] []) ?_
    refine Big.specR_dropM ?_
    refine ILP.specR_internFVarI (C := ctxH C H) ra (ctxOK_H hok H) hc.fv oaV (vv oaDm) (vv oaI) dom i
      (by omega) (by decide) (by simp +decide) (by simp +decide [Env.get, oaParams, ctxEnv]) (fun fv s2 => ?_)
    refine ILP.callE_spec (C := ctxH C H) oaE ExI.fInst1F [pFu, pH, ExI.pV, ExI.pD]
      [.const (BitVec.ofNat 64 coreWalkFuel), vv oaB, vv oaV, .const 0] (ExI.fastBody (ctxH C H))
      [BitVec.ofNat 64 coreWalkFuel, Enc.idxW b, Enc.idxW fv, BitVec.ofNat 64 0] (by decide) rfl (by decide)
      (by ctx_tr hc.i1)
      ⟨rfl, by simp +decide, by simp +decide, rfl, trivial⟩
      (ExI.fast_spec ra (ctxH C H) (ctxOK_H hok H) (by ctx_tr hc.i1c) s2 coreWalkFuel b fv 0 CV.coreWalkFuel_lt
        (by decide)) (fun e' s3 => ?_)
    refine specR_callNIH (C := ctxH C H) oaR fOa oaParams
      [.op .sub [vv oaN, .const 1], vv oaE, .op .add [vv oaI, .const 1]] (oaBody C)
      [BitVec.ofNat 64 n, Enc.idxW e', BitVec.ofNat 64 (i + 1)] (by decide) rfl (by decide) hc.self
      ⟨by simp +decide [sev, Env.get, oaParams, ctxEnv]; exact Ex.ofNat_succ_sub_one _, by simp +decide,
        by simp +decide [sev, Env.get, oaParams, ctxEnv]; exact word_add1_eq i, trivial⟩
      (PostOA (ctxH C H))
      (fun r w _ H' => (r = none → w = 0) ∧ ∀ fvs e2, r = some (fvs, e2) → ∃ ob wl, w = cellA C ob ∧
        H'[ob]? = some wl ∧ H'[ob + 1]? = some (Enc.idxW e2) ∧ ELink C.HB H' wl fvs)
      (fun r w s' st ⟨H', hp', hsr, h1, h2⟩ => ⟨H', hp', ⟨h1, h2⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu oaParams _ rfl hlk)
        (ih e' (i + 1) H s3 hp (by omega) (by omega)))
      (fun r w s4 H2 hp2 ⟨h1, h2⟩ => ?_)
    have hp2' : H <+: H2 := hp2
    rcases r with _ | ⟨fvs, e2⟩
    · rw [h1 rfl]
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      exact specR_returnI _ 0 rfl (fun t ht => ⟨H2, hp2', sr_of_eq ht.sr rfl rfl rfl rfl,
        fun _ => rfl, fun fvs e hr => by cases hr⟩)
    obtain ⟨ob, wl, rfl, hob, hob1, hl⟩ := h2 fvs e2 rfl
    refine specR_fact (fun t ht' => inv_heapLen ht') (fun hHN2 => ?_)
    have hHN2' : H2.length ≤ C.HN := hHN2
    have hol : ob < H2.length := (List.getElem?_eq_some_iff.mp hob).1
    have hne : cellA C ob ≠ 0 := cellA_ne0 C hok ob (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
      (fun h => absurd rfl h) (fun _ => ?_)
    refine UD.specR_heapLoadI' (C := ctxH C H2) oaL (vv oaR) ob _ hob (by decide) (by simp [Env.get]; rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H2) oaQ _ (ob + 1) _ hob1 (by decide)
      (by simp +decide [sev, Env.get]; exact cellA_add8 C ob) ?_
    dsimp only
    refine specR_alloc2I (ctxOK_H hok H2) oaO (vv oaV) (vv oaL) (Enc.idxW fv) wl (by decide)
      (fun _ => by simp +decide [sev, Env.get]) (fun _ => by simp +decide [sev, Env.get]) (fun H3 ws3 hp3 hws3 => ?_)
    obtain ⟨g0, g1⟩ := img2_get H3 ws3 (Enc.idxW fv) wl hws3
    have hpre3 := img2_prefix H3 ws3 (Enc.idxW fv) wl hws3
    have hp3' : H2 <+: H3 := hp3
    refine specR_alloc2I (ctxOK_H hok _) oaP (vv oaO) (vv oaQ) (cellA C H3.length) (Enc.idxW e2) (by decide)
      (fun _ => by simp +decide [sev, Env.get]; rfl) (fun _ => by simp +decide [sev, Env.get]) (fun H4 ws4 hp4 hws4 => ?_)
    obtain ⟨g2, g3⟩ := img2_get H4 ws4 (cellA C H3.length) (Enc.idxW e2) hws4
    have hpre4 := img2_prefix H4 ws4 (cellA C H3.length) (Enc.idxW e2) hws4
    have hp4' : _ <+: H4 := hp4
    have hp34 := hpre3.trans (hp4'.trans hpre4)
    exact specR_returnI _ (cellA C H4.length) (by simp +decide [Env.get] <;> rfl)
      (fun t ht => ⟨_, hp2'.trans (hp3'.trans hp34), sr_of_eq ht.sr rfl rfl rfl rfl, (fun h => by cases h),
        fun fvs' e' he => by
          simp only [Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨H4.length, cellA C H3.length, rfl, g2, g3, H3.length, rfl, get_prefix g0 (hp4'.trans hpre4), wl,
            get_prefix g1 (hp4'.trans hpre4), eLink_mono (hp3'.trans hp34) wl fvs hl⟩⟩)

end

end ConPanqueque.T.Ind
