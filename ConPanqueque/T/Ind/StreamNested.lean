import ConPanqueque.T.Ind.GenFire
import ConPanqueque.T.Ind.IotaCtor
import ConPanqueque.T.Ind.NestGroup

/-!
# An auxiliary recursor's stored type fires where the generated one does (`streamNestedOk`, §17 step 10)

`liftPinsFill`: `liftLooseBVarsFast n 0` over a block into a fresh block.  `snd`: `streamNestedOk ty mI rP
(.nested lvls pins)` on the fire record's blocks.  `sno`: `generatedFire M rP >>= streamNestedOk ty mI rP`.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

def lpfA := ofString "lpf_a"
def lpfD := ofString "lpf_d"
def lpfK := ofString "lpf_k"
def lpfI := ofString "lpf_i"
def lpfM := ofString "lpf_m"
def lpfX := ofString "lpf_x"
def lpfY := ofString "lpf_y"
def lpfR := ofString "lpf_r"
def fLpFill := ofString "liftPinsFill"

def lpfParams : List MlS := [lpfA, lpfD, lpfK, lpfI, lpfM]
def lpfLocals : List MlS := [lpfX, lpfY, lpfR]

def lpfBody : ProgHOL 64 := prologue lpfLocals
  (.ite (.cmp .lower (vv lpfI) (vv lpfM))
    (.seq (.assign .local lpfX (.load .one (.op .add [vv lpfA, .shift .lsl (.op .add [vv lpfI, .const 1]) (.const 3)])))
    (.seq (.call (some (some (.local, lpfY), none)) ExL.fLiftF
        [.const (BitVec.ofNat 64 coreWalkFuel), vv lpfK, .const 0, vv lpfX])
    (.seq (.store (.op .add [vv lpfD, .shift .lsl (.op .add [vv lpfI, .const 1]) (.const 3)]) (vv lpfY))
    (.seq (.call (some (some (.local, lpfR), none)) fLpFill [vv lpfA, vv lpfD, vv lpfK, .op .add [vv lpfI, .const 1], vv lpfM])
      (.return (.const 0))))))
    (.return (.const 0)))

theorem codesL_H {C : Ctx} (hcl : ExL.CodesL C (ExL.bodyL C)) (H : List (BitVec 64)) :
    ExL.CodesL (ctxH C H) (ExL.bodyL (ctxH C H)) := ⟨hcl.lift, hcl.memoGet, hcl.memoProbe,
    hcl.memoSet, hcl.memoIns, hcl.internApp, hcl.internLam, hcl.internForallE, hcl.internLet, hcl.internBVar, hcl.internProj⟩

section
variable {σ : Type}

def PostLPF (C : Ctx) (Hc : List (BitVec 64)) (d i : Nat) (ps : List EIdx) (_ : BitVec 64) (s' : AState)
    (st : PState σ) : Prop :=
  ∃ H', Hc <+: H' ∧ SR (ctxH C H') s' st ∧ ∀ j (hj : j < ps.length), H'[d + 1 + i + j]? = some (Enc.idxW ps[j])

theorem postLPF_locals (C : Ctx) (Hc : List (BitVec 64)) (d i : Nat) :
    ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostLPF C Hc d i a w s' st → PostLPF C Hc d i a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', hp, hs, h⟩ => ⟨H', hp, sr_of_eq hs rfl rfl rfl rfl, h⟩

theorem lpf_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ lpfLocals → (ctxEnv C ++ lpfParams.zip vals).get x = none :=
  Knot.params_none C lpfLocals lpfParams vals (by decide) (by decide)

/-- **`apFill`**: the parameters closed over the rule prefix (`abstractPrefix rP 0`) from position `i`. -/
theorem lpf_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hcL : ExL.CodesL C (ExL.bodyL C))
    (hcA : C.code.lookup ExL.fLiftF = some ([(pFu, .one), (ExL.pA, .one), (pD, .one), (pH, .one)], ExL.fastBodyL C, .one))
    (hcode : C.code.lookup fLpFill = some (lpfParams.map (fun p => (p, ShapeHOL.one)), lpfBody, .one))
    (args : List EIdx) (oa d n m : Nat) (hn : n < 2 ^ 63) (hm : m ≤ args.length) (hdis : oa + 1 + args.length ≤ d) :
    ∀ k i (H Hc : List (BitVec 64)) (s : AState), m - i = k → i ≤ m → BlkAt H oa (args.map Enc.idxW) →
      Hc.length ≤ d + 1 + i → Hc <+: H → d + 1 + m ≤ H.length →
      SpecR (Pre (σ := σ) (ctxH C H) s (lpfParams.zip [cellA C oa, cellA C d, BitVec.ofNat 64 n, BitVec.ofNat 64 i,
        BitVec.ofNat 64 m])) lpfBody s (((args.take m).drop i).mapM (liftLooseBVarsFast coreWalkFuel n 0)) (PostLPF C Hc d i) := by
  intro k
  induction k with
  | zero =>
    intro i H Hc s hk hi hA hHc hp hl
    refine specR_prologue (postLPF_locals _ _ _ _) (lpf_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    refine specR_ifI _ 0 (by
        rw [sev_cmp2 _ _ _ _ (BitVec.ofNat 64 i) (BitVec.ofNat 64 m)
          (by simp +decide [sev, Env.get, lpfParams, ctxEnv]) (by simp +decide [sev, Env.get, lpfParams, ctxEnv]),
          wcL _ _ (by omega) (by omega)]; simp; omega) (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_of_length_le (by simp; omega)]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H, hp, sr_of_eq ht.sr rfl rfl rfl rfl, fun j hj => by simp at hj⟩)
  | succ k ih =>
    intro i H Hc s hk hi hA hHc hp hl
    refine specR_prologue (postLPF_locals _ _ _ _) (lpf_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have him : i < m := by omega
    refine specR_ifI _ 1 (by
        rw [sev_cmp2 _ _ _ _ (BitVec.ofNat 64 i) (BitVec.ofNat 64 m)
          (by simp +decide [sev, Env.get, lpfParams, ctxEnv]) (by simp +decide [sev, Env.get, lpfParams, ctxEnv]),
          wcL _ _ (by omega) (by omega)]; simp; omega) (fun _ => ?_) (fun h => absurd h (by decide))
    rw [take_drop_cons2 args m i him hm]
    have hxa : (ctxH C H).H[oa + 1 + i]? = some (Enc.idxW args[i]) := by
      have := hA.2 i (by simp; omega); show H[oa + 1 + i]? = _; simpa using this
    refine UD.specR_heapLoadI' (C := ctxH C H) lpfX _ (oa + 1 + i) _ hxa (by decide)
      (by
        simp +decide [sev, Env.get, lpfParams, ctxEnv]
        show _ = cellA C (oa + 1 + i)
        apply BitVec.eq_of_toNat_eq; simp [cellA, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega) ?_
    simp only [List.mapM_cons]
    refine ILP.callE_spec (C := ctxH C H) lpfY ExL.fLiftF [pFu, ExL.pA, pD, pH]
      [.const (BitVec.ofNat 64 coreWalkFuel), vv lpfK, .const 0, vv lpfX] (ExL.fastBodyL C)
      [BitVec.ofNat 64 coreWalkFuel, BitVec.ofNat 64 n, BitVec.ofNat 64 0, Enc.idxW args[i]]
      (by decide) rfl (by decide) hcA
      ⟨rfl, by simp +decide [sev, Env.get_cons, Env.get, lpfParams, ctxEnv], rfl, by simp [sev, Env.get_cons], trivial⟩
      (ExL.fastL_spec ra (ctxH C H) (ctxOK_H hok H) (codesL_H hcL H) s coreWalkFuel n 0 args[i]
        CV.coreWalkFuel_lt hn (by decide)) (fun y s1 => ?_)
    have hj : d + 1 + i < (ctxH C H).H.length := by show d + 1 + i < H.length; omega
    refine specR_heapStoreI (ctxOK_H hok H) _ (vv lpfY) (d + 1 + i) hj (Enc.idxW y)
      (by
        simp +decide [sev, Env.get_cons, Env.get, lpfParams, ctxEnv]
        show _ = cellA C (d + 1 + i)
        apply BitVec.eq_of_toNat_eq; simp [cellA, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
      (by simp [sev, Env.get_cons]) ?_
    change SpecR (Inv (ctxH C (H.set (d + 1 + i) (Enc.idxW y))) _ _ _ _) _ _ _ _
    generalize hB : H.set (d + 1 + i) (Enc.idxW y) = B
    have hBl : B.length = H.length := by rw [← hB]; simp
    have hBi : B[d + 1 + i]? = some (Enc.idxW y) := by rw [← hB, List.getElem?_set_self (by omega)]
    have hpB : Hc <+: B := by
      refine prefix_of_get? (by have := hp.length_le; omega) (fun j hj => ?_)
      rw [← hB, List.getElem?_set_ne (by omega), List.getElem?_eq_getElem hj]
      exact ConPanqueque.T.Decl.get_prefix (List.getElem?_eq_getElem hj) hp
    have hAB : BlkAt B oa (args.map Enc.idxW) := by
      refine ⟨by rw [← hB, List.getElem?_set_ne (by omega)]; exact hA.1, fun j hj => ?_⟩
      simp only [List.length_map] at hj
      rw [← hB, List.getElem?_set_ne (by omega)]; exact hA.2 j (by simp; omega)
    let Hc' := B.take (d + 2 + i)
    have hpc' : Hc' <+: B := List.take_prefix _ _
    have hHcc : Hc <+: Hc' := by
      refine prefix_of_get? (by simp [Hc']; have := hp.length_le; omega) (fun j hj => ?_)
      simp only [Hc']; rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hj]
      exact ConPanqueque.T.Decl.get_prefix (List.getElem?_eq_getElem hj) hpB
    refine specR_callNIG (C := ctxH C B) lpfR fLpFill lpfParams
      [vv lpfA, vv lpfD, vv lpfK, .op .add [vv lpfI, .const 1], vv lpfM] lpfBody
      [cellA C oa, cellA C d, BitVec.ofNat 64 n, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 m] (by decide) rfl
      (by decide) hcode
      ⟨by simp +decide [sev, Env.get_cons, Env.get, lpfParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, lpfParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, lpfParams, ctxEnv],
        by
          show sev _ _ = _
          rw [sev_add2 _ _ _ (BitVec.ofNat 64 i) _ (by simp +decide [sev, Env.get_cons, Env.get, lpfParams, ctxEnv]) rfl]
          exact congrArg some (word_add1_eq i),
        by simp +decide [sev, Env.get_cons, Env.get, lpfParams, ctxEnv], trivial⟩
      (PostLPF C Hc' d (i + 1))
      (fun ys w s' H' => Hc' <+: H' ∧ ∀ j (hj : j < ys.length), H'[d + 1 + (i + 1) + j]? = some (Enc.idxW ys[j]))
      (fun ys w s' st ⟨H', hp', hs', hc'⟩ => ⟨H', ⟨hp', hc'⟩, hs'⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu lpfParams _ rfl hlk)
        (ih (i + 1) B Hc' s1 (by omega) (by omega) hAB (by simp [Hc']; omega) hpc' (by omega)))
      (fun ys w s2 H' ⟨hp', hc'⟩ => ?_)
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H', hHcc.trans hp', sr_of_eq ht.sr rfl rfl rfl rfl, fun j hj => by
      rcases j with _ | j
      · have := ConPanqueque.T.Decl.get_prefix (show Hc'[d + 1 + i]? = some (Enc.idxW y) by
          simp only [Hc']; rw [List.getElem?_take_of_lt (by omega)]; exact hBi) hp'
        simpa using this
      · have := hc' j (by simp at hj; omega)
        rw [show d + 1 + (i + 1) + j = d + 1 + i + (j + 1) by omega] at this
        simpa using this⟩)



end


/-! ## `streamNestedOk` at a nested fire -/

theorem iotaBVars_range (n : Nat) : ∀ k i, n - i = k →
    ((List.range n).drop i).mapM (fun j => internBVarE (n - 1 - j)) = iotaBVars n n i := by
  intro k
  induction k with
  | zero =>
    intro i h
    rw [List.drop_of_length_le (by simp; omega), iotaBVars, if_neg (by omega)]; rfl
  | succ k ih =>
    intro i h
    have hi : i < n := by omega
    rw [List.drop_eq_getElem_cons (by simp; omega), List.mapM_cons, iotaBVars, if_pos hi, ← ih (i + 1) (by omega)]
    simp

def snkT := ofString "snk_t"
def snkMi := ofString "snk_mi"
def snkRp := ofString "snk_rp"
def snkLv := ofString "snk_lv"
def snkPs := ofString "snk_ps"
def snkS := ofString "snk_s"
def snkSc := ofString "snk_sc"
def snkB := ofString "snk_b"
def snkDom := ofString "snk_dom"
def snkHd := ofString "snk_hd"
def snkUs := ofString "snk_us"
def snkN := ofString "snk_n"
def snkLb := ofString "snk_lb"
def snkX := ofString "snk_x"
def snkLn := ofString "snk_ln"
def snkE := ofString "snk_e"
def snkA := ofString "snk_a"
def snkNn := ofString "snk_nn"
def snkPn := ofString "snk_pn"
def snkXp := ofString "snk_xp"
def snkBv := ofString "snk_bv"
def snkEx := ofString "snk_ex"
def snkAl := ofString "snk_al"
def snkEl := ofString "snk_el"
def snkR := ofString "snk_r"
def fSnd := ofString "streamNestedOkAt"

def sndParams : List MlS := [snkT, snkMi, snkRp, snkLv, snkPs]
def sndLocals : List MlS := [lFl, lDh, lDt, lDg, lDi, lRp, lRn, snkS, snkSc, snkB, snkDom, snkHd, snkUs, snkN, snkLb, snkX,
  snkLn, snkE, snkA, snkNn, snkPn, snkXp, snkBv, snkEx, snkAl, snkEl, snkR]

/-- The domain's arguments against the lifted pins and the index variables. -/
def sndArgs (C : Ctx) : ProgHOL 64 :=
  .seq (.call (some (some (.local, snkA), none)) fGaa [.const (BitVec.ofNat 64 coreWalkFuel), vv snkDom])
  (.seq (.call (some (some (.local, snkNn), none)) fTSub [vv snkMi, vv snkRp])
  (.seq (.assign .local snkPn (.load .one (vv snkPs)))
  (guardP snkPn 58
  (allocP C snkXp (.shift .lsl (.op .add [vv snkPn, .const 1]) (.const 3))
  (.seq (.store (vv snkXp) (vv snkPn))
  (.seq (.call (some (some (.local, snkX), none)) fLpFill [vv snkPs, vv snkXp, vv snkNn, .const 0, vv snkPn])
  (.seq (.call (some (some (.local, snkBv), none)) fIotaBVars [vv snkNn, vv snkNn, .const 0])
  (.seq (.call (some (some (.local, snkEx), none)) fCat [vv snkXp, vv snkBv, .const 0])
  (.seq (.assign .local snkAl (.load .one (vv snkA)))
  (.seq (.assign .local snkEl (.load .one (vv snkEx)))
  (.ite (.cmp .notEqual (vv snkAl) (vv snkEl)) (.return (.const 0))
  (.seq (.call (some (some (.local, snkR), none)) fBlkEqFrom [vv snkA, vv snkEx, .const 0, vv snkAl])
    (.return (vv snkR))))))))))))))

/-- The head's levels against the fire's, then the arguments. -/
def sndDom (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local lDh (vv snkUs)) (.seq (.assign .local lFl (vv lFls)) (.seq lsViewP
  (.seq (.assign .local snkN (vv lRn))
  (guardP snkN 58
  (allocP C snkLb (.shift .lsl (.op .add [vv snkN, .const 1]) (.const 3))
  (.seq (.store (vv snkLb) (vv snkN))
  (.seq (.call (some (some (.local, snkX), none)) fVlFill [vv snkUs, vv snkLb, .const 0])
  (.seq (.assign .local snkLn (.load .one (vv snkLv)))
  (.ite (.cmp .notEqual (vv snkLn) (vv snkN)) (.return (.const 0))
  (.seq (.call (some (some (.local, snkE), none)) fBlkEqFrom [vv snkLb, vv snkLv, .const 0, vv snkN])
  (.ite (.cmp .equal (vv snkE) (.const 0)) (.return (.const 0)) (sndArgs C))))))))))))

def sndBody (C : Ctx) : ProgHOL 64 := prologue sndLocals
  (.seq (.call (some (some (.local, snkS), none)) fStripPis [vv snkMi, vv snkT])
  (.ite (.cmp .equal (vv snkS) (.const 0)) (.return (.const 0))
  (.seq (.assign .local snkSc (.load .one (vv snkS)))
  (.seq (.assign .local snkB (.load .one (.op .add [vv snkS, .shift .lsl (vv snkSc) (.const 3)])))
  (viewOf snkB
    (.ite (veEqC lDg 6)
      (.seq (.assign .local snkDom (.load .one (.op .add [vv lRp, .const 0])))
      (.seq (.call (some (some (.local, snkHd), none)) fGetAppFn [.const (BitVec.ofNat 64 coreWalkFuel), vv snkDom])
      (viewOf snkHd
        (.ite (veEqC lDg 3)
          (.seq (.assign .local snkUs (.load .one (.op .add [vv lRp, .const 8]))) (sndDom C))
          (.return (.const 0))))))
      (.return (.const 0))))))))

structure SNDCodes (C : Ctx) : Prop where
  sp : C.code.lookup fStripPis = some ([(pFu, .one), (pH, .one)], stripBody C fStripPis 6, .one)
  ga : C.code.lookup fGetAppFn = some ([(pFu, .one), (pH, .one)], getAppFnBody, .one)
  gaa : C.code.lookup fGaa = some ([(pFu, .one), (pH, .one)], gaaBody C, .one)
  ts : C.code.lookup fTSub = some ([(tsA, .one), (tsB, .one)], tsBody, .one)
  vl : C.code.lookup fVlFill = some (vlParams.map (fun p => (p, ShapeHOL.one)), vlBody, .one)
  beq : C.code.lookup fBlkEqFrom = some (beqParams.map (fun p => (p, ShapeHOL.one)), beqBody, .one)
  lpf : C.code.lookup fLpFill = some (lpfParams.map (fun p => (p, ShapeHOL.one)), lpfBody, .one)
  cL : ExL.CodesL C (ExL.bodyL C)
  lf : C.code.lookup ExL.fLiftF = some ([(pFu, .one), (ExL.pA, .one), (pD, .one), (pH, .one)], ExL.fastBodyL C, .one)
  ib : C.code.lookup fIotaBVars = some (ibParams.map (fun p => (p, ShapeHOL.one)), ibBody C, .one)
  bv : C.code.lookup fInternBVar = some ([(lIw, .one)], bvarBody, .one)
  cat : CatCodes C
  self : C.code.lookup fSnd = some (sndParams.map (fun p => (p, ShapeHOL.one)), sndBody C, .one)

section
variable {σ : Type}

theorem snd_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ sndLocals → (ctxEnv C ++ sndParams.zip vals).get x = none :=
  Knot.params_none C sndLocals sndParams vals (by decide) (by decide)

set_option maxHeartbeats 64000000 in
/-- **`streamNestedOk ty mI rP (.nested lvls pins)`**, the fire's levels and pins as value-heap blocks. -/
theorem snd_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : SNDCodes C)
    (ty : EIdx) (mI rP : Nat) (hmI : mI < 2 ^ 62) (hrP : rP < 2 ^ 62) (lvls : List LIdx) (pins : List EIdx)
    (olv ops : Nat) (H : List (BitVec 64)) (hlv : BlkAt H olv (lvls.map Enc.idxW))
    (hps : BlkAt H ops (pins.map Enc.idxW)) (s : AState) :
    SpecR (σ := σ) (Pre (ctxH C H) s (sndParams.zip [Enc.idxW ty, BitVec.ofNat 64 mI, BitVec.ofNat 64 rP,
      cellA C olv, cellA C ops])) (sndBody C) s (streamNestedOk ty mI rP (.nested lvls pins)) (PostB (ctxH C H)) := by
  refine specR_prologue (postB_locals _) (snd_none _ _) ?_
  simp only [streamNestedOk]
  refine ro_strip C hok hc.sp mI (by omega) ty H s snkS (vv snkMi) (vv snkT) (by decide)
    (by simp +decide [sev, Env.get, sndParams, ctxEnv]) (by simp +decide [sev, Env.get, sndParams, ctxEnv])
    (fun o w s1 H1 hp1 hr1 hn1 hs1 => ?_)
  have hp1' : H <+: H1 := hp1
  rcases o with _ | ⟨tys, b⟩
  · have e0 := hn1 rfl
    subst e0
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H1, hp1', rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  obtain ⟨oa, rfl, hba⟩ := hs1 tys b rfl
  obtain ⟨ha0, haL, -⟩ := strip_last hba
  refine specR_fact (fun t ht' => inv_heapLen ht') (fun hHN => ?_)
  have hol := blkAt_lt hba
  have hHN' : H1.length ≤ C.HN := hHN
  have hne : cellA C oa ≠ 0 := cellA_ne0 C hok oa (by omega)
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
    (fun h => absurd rfl h) (fun _ => ?_)
  simp only
  refine UD.specR_heapLoadI' (C := ctxH C H1) snkSc (vv snkS) oa _ ha0 (by decide)
    (by simp [sev, Env.get_cons]; rfl) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H1) snkB _ (oa + 1 + tys.length) _ haL (by decide)
    (by
      simp only [sev, sev_vv, Env.get_cons]; simp +decide
      show cellA C oa + _ = cellA C _
      rw [cellA_shl3]; congr 1; omega) ?_
  have tagNo : ∀ (h : EIdx) (vh : ENodeView) (k : Nat) (u32 : UInt32), u32 = UInt32.ofNat k → k < 16 →
      h.tag = UInt32.ofNat vh.tagN → vh.tagN ≠ k → (h.tag == u32) = false := by
    intro h vh k u32 hu hk hat hne
    rw [hat, hu]
    have hl := ConPanqueque.T.Big.tagN_lt vh
    have : UInt32.ofNat vh.tagN ≠ UInt32.ofNat k := by
      intro e; have := congrArg UInt32.toNat e; simp at this; omega
    simpa using this
  have gTag : ∀ (Γ : Env) (vh : ENodeView) (k : Nat), k < 16 → Γ.get lDg = some (BitVec.ofNat 64 vh.tagN) →
      sev Γ (veEqC lDg k) = some (boolW (vh.tagN == k)) := by
    intro Γ vh k hk hg
    simp only [veEqC]
    rw [sev_cmp2 _ _ _ _ (BitVec.ofNat 64 vh.tagN) (BitVec.ofNat 64 k) (by simp only [sev, sev_vv]; exact hg) rfl,
      wcE' _ _ (by have := ConPanqueque.T.Big.tagN_lt vh; omega) (by omega)]
    by_cases h : vh.tagN = k <;> simp [h, boolW]
  unfold viewOf
  refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [Env.get_cons, Env.get, sndParams, ctxEnv] <;> rfl) ?_
  refine specR_assignI lDh (vv snkB) (Enc.idxW b) (by decide) (by simp +decide [sev, Env.get_cons]) ?_
  refine ConPanqueque.T.Big.specR_viewP b (by simp) (by simp +decide [Env.get_cons] <;> rfl)
    (by simp +decide [Env.get_cons, Env.get, sndParams, ctxEnv] <;> rfl) (by decide) (fun vb P hvb htnb hlenb => ?_)
  have hatb := tag_of_tagN htnb
  by_cases h6 : vb.tagN = 6
  swap
  · refine specR_ifI _ _ (gTag _ vb 6 (by decide) (by simp [Env.get_cons])) (fun h => absurd h (by simp [boolW, h6]))
      (fun _ => ?_)
    simp only [tagNo b vb 6 ETag.forallE rfl (by decide) hatb h6, Bool.false_eq_true, ite_false]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H1, hp1', rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  refine specR_ifI _ _ (gTag _ vb 6 (by decide) (by simp [Env.get_cons])) (fun _ => ?_)
    (fun h => absurd h (by simp [boolW, h6]))
  rcases vb with _ | _ | _ | _ | _ | _ | ⟨dom, bd⟩ | _ | _ | _ <;> simp [ENodeView.tagN] at h6
  have htb : b.tag = ETag.forallE := by rw [hatb]; rfl
  simp only [htb, beq_self_eq_true, ite_true]
  refine specR_runBind (show viewBind b s1 = .ok (some (dom, bd), s1) by
    rw [WC.viewBind_run, WC.viewBind_of_view_forallE htb hvb]) ?_
  refine specR_loadI' snkDom _ (P + 0) (P + BitVec.ofNat 64 0) (Enc.idxW dom) (by decide)
    (by simp +decide [sev, Env.get_cons]) rfl
    (by simpa [encEView, Enc.encBind] using wordsAt_mem0 P (Enc.idxW dom) [Enc.idxW bd] []) ?_
  simp only [streamNestedDom]
  refine specR_callNIM snkHd fGetAppFn [pFu, pH] [.const (BitVec.ofNat 64 coreWalkFuel), vv snkDom]
    getAppFnBody [BitVec.ofNat 64 coreWalkFuel, Enc.idxW dom] (by decide) rfl (by decide) hc.ga
    ⟨rfl, by simp +decide [sev, Env.get_cons], trivial⟩
    (fun a w s' st => getAppFn coreWalkFuel dom s1 = .ok (a, s') ∧ Post (ctxH C H1) s1 a w s' st)
    (fun a w s' st ⟨_, _, hs, hsr⟩ => hs ▸ hsr)
    (fun u' hu _ hlk => specR_run (fun t ht => by
      subst ht
      exact getAppFn_spec (ctxH C H1) hc.ga coreWalkFuel dom s1 CV.coreWalkFuel_lt t
        ⟨hu, hlk 0 (by decide), hlk 1 (by decide)⟩))
    (fun hd w s' st ⟨hrun, hw, hs, _⟩ => ?_)
  subst hw
  have hs' : s1 = s' := hs.symm
  subst hs'
  refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [Env.get_cons, Env.get, sndParams, ctxEnv] <;> rfl) ?_
  refine specR_assignI lDh (vv snkHd) (Enc.idxW hd) (by decide) (by simp +decide [sev, Env.get_cons]) ?_
  refine ConPanqueque.T.Big.specR_viewP hd (by simp) (by simp +decide [Env.get_cons] <;> rfl)
    (by simp +decide [Env.get_cons, Env.get, sndParams, ctxEnv] <;> rfl) (by decide) (fun vh Ph hvh htnh hlenh => ?_)
  have hath := tag_of_tagN htnh
  by_cases h3 : vh.tagN = 3
  swap
  · refine specR_ifI _ _ (gTag _ vh 3 (by decide) (by simp [Env.get_cons])) (fun h => absurd h (by simp [boolW, h3]))
      (fun _ => ?_)
    simp only [tagNo hd vh 3 ETag.const rfl (by decide) hath h3, Bool.false_eq_true, ite_false]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H1, hp1', rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  refine specR_ifI _ _ (gTag _ vh 3 (by decide) (by simp [Env.get_cons])) (fun _ => ?_)
    (fun h => absurd h (by simp [boolW, h3]))
  rcases vh with _ | _ | _ | ⟨nm, us⟩ | _ | _ | _ | _ | _ | _ <;> simp [ENodeView.tagN] at h3
  have hth : hd.tag = ETag.const := by rw [hath]; rfl
  simp only [hth, beq_self_eq_true, ite_true]
  refine specR_runBind (show viewConst hd s1 = .ok (some (nm, us), s1) by
    rw [WC.viewConst_run, WC.viewConst_of_view hth hvh]) ?_
  refine specR_loadI' snkUs _ (Ph + 8) (Ph + BitVec.ofNat 64 8) (Enc.idxW us) (by decide)
    (by simp +decide [sev, Env.get_cons]) rfl
    (by have := wordsAt_mem1 Ph (Enc.idxW nm) (Enc.idxW us) [] []; simpa [encEView, Enc.encConst] using this) ?_
  unfold sndDom
  refine specR_assignI lDh (vv snkUs) (Enc.idxW us) (by decide) (by simp +decide [sev, Env.get_cons]) ?_
  refine specR_assignI lFl (vv lFls) C.FLs (by decide) (by simp +decide [Env.get_cons, Env.get, sndParams, ctxEnv] <;> rfl) ?_
  refine specR_lsviewPI (C := ctxH C H1) us (by simp) (by simp +decide [Env.get_cons] <;> rfl)
    (by simp +decide [Env.get_cons, Env.get, sndParams, ctxEnv] <;> rfl) (by decide) (fun vl Pl hvl htl hlenl => ?_)
  simp only [List.length_map] at hlenl
  refine specR_runBind (show viewLs us s1 = .ok (vl, s1) by
    simp [viewLs, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind, pure, StateT.pure, Except.bind,
      Except.pure, hvl]) ?_
  refine specR_assignI snkN (vv lRn) (BitVec.ofNat 64 vl.length) (by decide) (by simp [sev, Env.get_cons]) ?_
  refine specR_guardI snkN vl.length 58 (by decide) (by simp [Env.get_cons]) (by omega) (fun hvl58 => ?_)
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN1 => ?_)
  have hHN1' : H1.length ≤ C.HN := hHN1
  have hlay := hok.heapLay
  refine specR_allocI (C := ctxH C H1) snkLb _ (vl.length + 1) (by omega) (by decide) (fun v => ?_)
    (fun H2 ws hp2 hws hroom => ?_)
  · simp +decide [sev, Env.get_cons]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hp2' : H1 <+: H2 := hp2
  have hq0 : H2.length < (ctxH (ctxH C H1) (H2 ++ ws)).H.length := by show H2.length < (H2 ++ ws).length; simp; omega
  refine specR_heapStoreI (ctxOK_H hok _) (vv snkLb) (vv snkN) H2.length hq0 (BitVec.ofNat 64 vl.length)
    (by simp +decide [sev, Env.get_cons] <;> rfl) (by simp +decide [sev, Env.get_cons]) ?_
  change SpecR (Inv (ctxH C ((H2 ++ ws).set H2.length (BitVec.ofNat 64 vl.length))) _ _ _ _) _ _ _ _
  generalize hB : (H2 ++ ws).set H2.length (BitVec.ofNat 64 vl.length) = B
  have hBlen : B.length = H2.length + (vl.length + 1) := by rw [← hB]; simp [hws]
  have hB0 : B[H2.length]? = some (BitVec.ofNat 64 vl.length) := by rw [← hB, List.getElem?_set_self (by simp; omega)]
  have hpB : H2 <+: B := by
    refine prefix_of_get? (by omega) (fun j hj => ?_)
    rw [← hB, List.getElem?_set_ne (by omega), List.getElem?_append_left hj]
  let Hc := B.take (H2.length + 1)
  refine specR_pureBind () ?_
  refine specR_callNIG (C := ctxH C B) snkX fVlFill vlParams [vv snkUs, vv snkLb, .const 0] vlBody
    [Enc.idxW us, cellA C H2.length, BitVec.ofNat 64 0] (by decide) rfl (by decide) hc.vl
    ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons]; rfl, rfl, trivial⟩
    (fun a w s' st => (pure () : AM Unit) s1 = .ok (a, s') ∧ PostVL C Hc H2.length vl 0 a w s' st)
    (fun a w s' H' => s' = s1 ∧ Hc <+: H' ∧ ∀ j (hj : j < vl.length), 0 ≤ j → H'[H2.length + 1 + j]? = some (Enc.idxW vl[j]))
    (fun a w s' st ⟨hr, H', hp', hs', hc'⟩ => by
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
      obtain ⟨-, rfl⟩ := hr
      exact ⟨H', ⟨rfl, hp', hc'⟩, hs'⟩)
    (fun u hu _ hlk => specR_run (fun w hw => by
      subst hw
      exact vl_spec C hok hc.vl us vl H2.length _ 0 B Hc s1 rfl (Nat.zero_le _) hvl (by simp [Hc])
        (List.take_prefix _ _) (by omega) _ (pre_of_lookups hu vlParams _ rfl hlk)))
    (fun a w s' H3 ⟨hs', hp3, hc3⟩ => ?_)
  subst s'
  have hpc : H2 <+: Hc := by
    refine prefix_of_get? (by simp [Hc]; omega) (fun j hj => ?_)
    simp only [Hc]; rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hj]
    exact ConPanqueque.T.Decl.get_prefix (List.getElem?_eq_getElem hj) hpB
  have hlvB : BlkAt H3 H2.length (vl.map Enc.idxW) := by
    refine ⟨?_, fun j hj => ?_⟩
    · have := ConPanqueque.T.Decl.get_prefix (show Hc[H2.length]? = some (BitVec.ofNat 64 vl.length) by
        simp only [Hc]; rw [List.getElem?_take_of_lt (by omega)]; exact hB0) hp3
      simpa using this
    · simp only [List.length_map] at hj
      simpa using hc3 j hj (Nat.zero_le _)
  have hp13 : H1 <+: H3 := (hp2'.trans hpc).trans hp3
  have hp03 : H <+: H3 := hp1'.trans hp13
  have hlv3 := blkAt_mono hlv hp03
  have hll0 : H3[olv]? = some (BitVec.ofNat 64 lvls.length) := by simpa using hlv3.1
  refine UD.specR_heapLoadI' (C := ctxH C H3) snkLn (vv snkLv) olv _ hll0 (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, sndParams, ctxEnv] <;> rfl) ?_
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN3 => ?_)
  have hHN3' : H3.length ≤ C.HN := hHN3
  have hlvl := blkAt_len_le hlv3
  simp only [List.length_map] at hlvl
  have hiffl := word_eq_iff lvls.length vl.length (by omega) (by omega)
  by_cases hll : lvls.length = vl.length
  case neg =>
    have hne' : (vl == lvls) = false := by
      simp only [beq_eq_false_iff_ne]; intro e; exact hll (by rw [e])
    refine specR_ifI _ 1 (by
        simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
        intro e; exact hll (hiffl.mp e)) (fun _ => ?_) (fun h => absurd h (by decide))
    simp only [hne', Bool.false_eq_true, ite_false]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H3, hp03, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hll])
    (fun h => absurd rfl h) (fun _ => ?_)
  refine specR_callPure (C := ctxH C H3) snkE fBlkEqFrom beqParams [vv snkLb, vv snkLv, .const 0, vv snkN] beqBody
    [cellA C H2.length, cellA C olv, BitVec.ofNat 64 0, BitVec.ofNat 64 vl.length]
    (decide (vl.drop 0 = lvls.drop 0)) (by decide) rfl (by decide) hc.beq
    ⟨by simp +decide [sev, Env.get_cons] <;> rfl, by simp +decide [sev, Env.get_cons, Env.get, sndParams, ctxEnv] <;> rfl,
      rfl, by simp +decide [sev, Env.get_cons], trivial⟩
    (PostB (ctxH C H3)) (fun a w _ _ => w = boolW a)
    (fun a w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu beqParams _ rfl hlk)
      (by
        have h := beq_spec (σ := σ) C hok hc.beq vl lvls hll.symm H2.length olv H3 hlvB hlv3 vl.length 0 s1
          (by omega) (by omega)
        simpa using h))
    (fun w H4 hp4 hw => ?_)
  subst hw
  have hp4' : H3 <+: H4 := hp4
  by_cases hve : vl = lvls
  case neg =>
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, boolW, hve])
      (fun _ => ?_) (fun h => absurd h (by decide))
    have hne' : (vl == lvls) = false := by simp only [beq_eq_false_iff_ne]; exact hve
    simp only [hne', Bool.false_eq_true, ite_false]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H4, hp03.trans hp4', rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, boolW, hve])
    (fun h => absurd rfl h) (fun _ => ?_)
  have heq' : (vl == lvls) = true := by simp [hve]
  simp only [heq', ite_true]
  unfold sndArgs
  refine specR_callNIH (C := ctxH C H4) snkA fGaa [pFu, pH] [.const (BitVec.ofNat 64 coreWalkFuel), vv snkDom] (gaaBody C)
    [BitVec.ofNat 64 coreWalkFuel, Enc.idxW dom] (by decide) rfl (by decide) hc.gaa
    ⟨rfl, by simp +decide [sev, Env.get_cons] <;> rfl, trivial⟩
    (PostA (ctxH C H4)) (fun args w _ H' => ∃ oA, w = cellA C oA ∧ BlkAt H' oA (args.map Enc.idxW))
    (fun args w s' st ⟨H', oA, hp', hw, hb, hsr⟩ => ⟨H', hp', ⟨oA, hw, hb⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [pFu, pH] _ rfl hlk)
      (ConPanqueque.T.ExG.gaa_spec C hok hc.gaa coreWalkFuel CV.coreWalkFuel_lt H4 dom s1))
    (fun args wA s2 H5 hp5 ⟨oA, hwA, hab⟩ => ?_)
  subst hwA
  have hp5' : H4 <+: H5 := hp5
  refine specR_pureBind (mI - rP) ?_
  refine rb_tsub (D := ctxLocals ++ sndLocals) C hc.ts mI rP (by omega) (by omega) H5 s2 snkNn (vv snkMi) (vv snkRp)
    (by decide) (by simp +decide [sev, Env.get_cons, Env.get, sndParams, ctxEnv])
    (by simp +decide [sev, Env.get_cons, Env.get, sndParams, ctxEnv]) (fun H5b hp5b => ?_)
  have hp5b' : H5 <+: H5b := hp5b
  have hp05 : H <+: H5b := (hp03.trans hp4').trans (hp5'.trans hp5b')
  have hps5 := blkAt_mono hps hp05
  have hpn0 : H5b[ops]? = some (BitVec.ofNat 64 pins.length) := by simpa using hps5.1
  refine UD.specR_heapLoadI' (C := ctxH C H5b) snkPn (vv snkPs) ops _ hpn0 (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, sndParams, ctxEnv] <;> rfl) ?_
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN5 => ?_)
  have hHN5' : H5b.length ≤ C.HN := hHN5
  have hpl5 := ConPanqueque.T.blkAt_len hps5
  simp only [List.length_map] at hpl5
  refine specR_guardI snkPn pins.length 58 (by decide) (by simp [Env.get_cons]) (by omega) (fun hpl58 => ?_)
  refine specR_allocI (C := ctxH C H5b) snkXp _ (pins.length + 1) (by omega) (by decide) (fun v => ?_)
    (fun H6 ws2 hp6 hws2 hroom2 => ?_)
  · simp +decide [sev, Env.get_cons]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hp6' : H5b <+: H6 := hp6
  have hq6 : H6.length < (ctxH (ctxH C H5b) (H6 ++ ws2)).H.length := by show H6.length < (H6 ++ ws2).length; simp; omega
  refine specR_heapStoreI (ctxOK_H hok _) (vv snkXp) (vv snkPn) H6.length hq6 (BitVec.ofNat 64 pins.length)
    (by simp +decide [sev, Env.get_cons] <;> rfl) (by simp +decide [sev, Env.get_cons]) ?_
  change SpecR (Inv (ctxH C ((H6 ++ ws2).set H6.length (BitVec.ofNat 64 pins.length))) _ _ _ _) _ _ _ _
  generalize hB2 : (H6 ++ ws2).set H6.length (BitVec.ofNat 64 pins.length) = B2
  have hB2len : B2.length = H6.length + (pins.length + 1) := by rw [← hB2]; simp [hws2]
  have hB20 : B2[H6.length]? = some (BitVec.ofNat 64 pins.length) := by
    rw [← hB2, List.getElem?_set_self (by simp; omega)]
  have hpB2 : H6 <+: B2 := by
    refine prefix_of_get? (by omega) (fun j hj => ?_)
    rw [← hB2, List.getElem?_set_ne (by omega), List.getElem?_append_left hj]
  have hpsB2 : BlkAt B2 ops (pins.map Enc.idxW) := blkAt_mono hps5 (hp6'.trans hpB2)
  let Hc2 := B2.take (H6.length + 1)
  refine specR_callNIG (C := ctxH C B2) snkX fLpFill lpfParams [vv snkPs, vv snkXp, vv snkNn, .const 0, vv snkPn] lpfBody
    [cellA C ops, cellA C H6.length, BitVec.ofNat 64 (mI - rP), BitVec.ofNat 64 0, BitVec.ofNat 64 pins.length]
    (by decide) rfl (by decide) hc.lpf
    ⟨by simp +decide [sev, Env.get_cons, Env.get, sndParams, ctxEnv] <;> rfl, by simp +decide [sev, Env.get_cons]; rfl,
      by simp +decide [sev, Env.get_cons], rfl, by simp +decide [sev, Env.get_cons], trivial⟩
    (fun ps w s' st => pins.mapM (liftLooseBVarsFast coreWalkFuel (mI - rP) 0) s2 = .ok (ps, s') ∧
      PostLPF C Hc2 H6.length 0 ps w s' st)
    (fun ps w s' H' => ps.length = pins.length ∧ Hc2 <+: H' ∧
      ∀ j (hj : j < ps.length), H'[H6.length + 1 + 0 + j]? = some (Enc.idxW ps[j]))
    (fun ps w s' st ⟨hrun, H', hp', hs', hc'⟩ => ⟨H', ⟨mapM_len _ _ _ _ _ hrun, hp', hc'⟩, hs'⟩)
    (fun u hu _ hlk => specR_run (fun w' hw' => by
      subst hw'
      have := lpf_spec (σ := σ) ra C hok hc.cL hc.lf hc.lpf pins ops H6.length (mI - rP) pins.length (by omega)
        (le_refl _) (by have := ConPanqueque.T.blkAt_len hps; simp at this; have := hp05.length_le; have := hp6'.length_le; omega)
        pins.length 0 B2 Hc2 s2 (by omega) (Nat.zero_le _) hpsB2 (by simp [Hc2]) (List.take_prefix _ _) (by omega)
      simp only [List.drop_zero, List.take_length] at this
      exact this _ (pre_of_lookups hu lpfParams _ rfl hlk)))
    (fun ps w s3 H7 ⟨hpl, hp7, hc7⟩ => ?_)
  have hpc2 : H6 <+: Hc2 := by
    refine prefix_of_get? (by simp [Hc2]; omega) (fun j hj => ?_)
    simp only [Hc2]; rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hj]
    exact ConPanqueque.T.Decl.get_prefix (List.getElem?_eq_getElem hj) hpB2
  have hpsX : BlkAt H7 H6.length (ps.map Enc.idxW) := by
    refine ⟨?_, fun j hj => ?_⟩
    · have := ConPanqueque.T.Decl.get_prefix (show Hc2[H6.length]? = some (BitVec.ofNat 64 pins.length) by
        simp only [Hc2]; rw [List.getElem?_take_of_lt (by omega)]; exact hB20) hp7
      simpa [hpl] using this
    · simp only [List.length_map] at hj
      have := hc7 j hj
      simpa using this
  have hp67 : H6 <+: H7 := hpc2.trans hp7
  rw [show (List.range (mI - rP)).mapM (fun i => internBVarE (mI - rP - 1 - i)) = iotaBVars (mI - rP) (mI - rP) 0 by
    rw [← iotaBVars_range (mI - rP) (mI - rP) 0 (by omega), List.drop_zero]]
  refine specR_callNIH (C := ctxH C H7) snkBv fIotaBVars ibParams [vv snkNn, vv snkNn, .const 0] (ibBody C)
    [BitVec.ofNat 64 (mI - rP), BitVec.ofNat 64 (mI - rP), BitVec.ofNat 64 0] (by decide) rfl (by decide) hc.ib
    ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], rfl, trivial⟩
    (PostA (ctxH C H7)) (fun bs w _ H' => ∃ ob, w = cellA C ob ∧ BlkAt H' ob (bs.map Enc.idxW))
    (fun bs w s' st ⟨H', ob, hp', hw, hb, hsr⟩ => ⟨H', hp', ⟨ob, hw, hb⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ibParams _ rfl hlk)
      (ib_spec ra C hok hc.ib hc.bv (mI - rP) (mI - rP) (le_refl _) (by omega) (mI - rP) 0 H7 s3 (by omega)
        (Nat.zero_le _)))
    (fun bs wB s4 H8 hp8 ⟨obv, hwB, hbv⟩ => ?_)
  subst hwB
  have hp8' : H7 <+: H8 := hp8
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN8 => ?_)
  have hHN8' : H8.length ≤ C.HN := hHN8
  have hbvl := ConPanqueque.T.blkAt_len hbv
  have hcap := hok.heapCap
  simp only [List.length_map] at hbvl
  refine specR_callPure (C := ctxH C H8) snkEx fCat catParams [vv snkXp, vv snkBv, .const 0] catBody
    [cellA C H6.length, cellA C obv, BitVec.ofNat 64 0] (ps.map Enc.idxW ++ (bs.map Enc.idxW).drop 0) (by decide) rfl
    (by decide) hc.cat.self
    ⟨by simp +decide [sev, Env.get_cons] <;> rfl, by simp +decide [sev, Env.get_cons] <;> rfl, rfl, trivial⟩
    (fun r w s' st => ∃ H' o, H8 <+: H' ∧ s' = s4 ∧ w = cellA C o ∧ BlkAt H' o r ∧ SR (ctxH C H') s' st)
    (fun r w s' H' => ∃ o, w = cellA C o ∧ BlkAt H' o r)
    (fun r w s' st ⟨H', o, hp', hs', hw, hb', hsr⟩ => ⟨H', hp', ⟨o, hw, hb'⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu catParams _ rfl hlk)
      (cat_spec C hok hc.cat (bs.map Enc.idxW) obv (by simp; omega) _ 0 (ps.map Enc.idxW) H6.length H8 s4 rfl
        (by omega) (blkAt_mono hpsX hp8') hbv))
    (fun w H9 hp9 ⟨oex, hwx, hbx⟩ => ?_)
  subst hwx
  simp only [List.drop_zero] at hbx
  have hp9' : H8 <+: H9 := hp9
  have hp59 : H5 <+: H9 := hp5b'.trans (hp6'.trans (hp67.trans (hp8'.trans hp9')))
  have hab9 : BlkAt H9 oA (args.map Enc.idxW) := blkAt_mono hab hp59
  have hal0 : H9[oA]? = some (BitVec.ofNat 64 args.length) := by simpa using hab9.1
  refine UD.specR_heapLoadI' (C := ctxH C H9) snkAl (vv snkA) oA _ hal0 (by decide)
    (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
  have hel0 : H9[oex]? = some (BitVec.ofNat 64 (ps.length + bs.length)) := by simpa using hbx.1
  refine UD.specR_heapLoadI' (C := ctxH C H9) snkEl (vv snkEx) oex _ hel0 (by decide)
    (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN9 => ?_)
  have hHN9' : H9.length ≤ C.HN := hHN9
  have hal9 := ConPanqueque.T.blkAt_len hab9
  have hel9 := ConPanqueque.T.blkAt_len hbx
  simp only [List.length_map, List.length_append] at hal9 hel9
  have hiffa := word_eq_iff args.length (ps.length + bs.length) (by omega) (by omega)
  have hbe : (args == ps ++ bs) = decide (args = ps ++ bs) := by
    by_cases h : args = ps ++ bs <;> simp [h]
  rw [hbe]
  by_cases hla : args.length = ps.length + bs.length
  case neg =>
    have hne' : decide (args = ps ++ bs) = false := by
      simp only [decide_eq_false_iff_not]; intro e; apply hla; rw [e, List.length_append]
    refine specR_ifI _ 1 (by
        simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
        intro e; exact hla (hiffa.mp e)) (fun _ => ?_) (fun h => absurd h (by decide))
    rw [hne']
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H9, hp05.trans (hp6'.trans (hp67.trans (hp8'.trans hp9'))), rfl,
      sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hla])
    (fun h => absurd rfl h) (fun _ => ?_)
  have hbx' : BlkAt H9 oex ((ps ++ bs).map Enc.idxW) := by rw [List.map_append]; exact hbx
  refine specR_callPure (C := ctxH C H9) snkR fBlkEqFrom beqParams [vv snkA, vv snkEx, .const 0, vv snkAl] beqBody
    [cellA C oA, cellA C oex, BitVec.ofNat 64 0, BitVec.ofNat 64 args.length]
    (decide (args.drop 0 = (ps ++ bs).drop 0)) (by decide) rfl (by decide) hc.beq
    ⟨by simp +decide [sev, Env.get_cons] <;> rfl, by simp +decide [sev, Env.get_cons] <;> rfl, rfl,
      by simp +decide [sev, Env.get_cons], trivial⟩
    (PostB (ctxH C H9)) (fun a w _ _ => w = boolW a)
    (fun a w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu beqParams _ rfl hlk)
      (by
        have h := beq_spec (σ := σ) C hok hc.beq args (ps ++ bs) (by rw [List.length_append]; exact hla) oA oex H9
          hab9 hbx' args.length 0 s4 (by omega) (by omega)
        simpa using h))
    (fun w H10 hp10 hw => ?_)
  subst hw
  have hp10' : H9 <+: H10 := hp10
  exact specR_returnI _ (boolW (decide (args.drop 0 = (ps ++ bs).drop 0))) (by simp [sev, Env.get_cons])
    (fun t ht => ⟨H10, hp05.trans (hp6'.trans (hp67.trans (hp8'.trans (hp9'.trans hp10')))),
      by simp only [List.drop_zero], sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end


/-! ## `generatedFire` then `streamNestedOk` -/

theorem arf_run_nested {M : TargetMajor} {rP : Nat} {s s' : AState} {f : IRecRuleFire}
    (h : auxRuleFire M rP s = .ok (f, s')) : ∃ lv ps, f = .nested lv ps := by
  unfold auxRuleFire at h
  obtain ⟨lv, s1, -, h⟩ := AM.bind_ok h
  obtain ⟨ps, s2, -, h⟩ := AM.bind_ok h
  obtain ⟨e, -⟩ := AM.pure_ok h
  exact ⟨lv, ps, e⟩

def snoOm := ofString "sno_om"
def snoRp := ofString "sno_rp"
def snoT := ofString "sno_t"
def snoMi := ofString "sno_mi"
def snoMw := ofString "sno_mw"
def snoOa := ofString "sno_oa"
def snoUs := ofString "sno_us"
def snoDs := ofString "sno_ds"
def snoDn := ofString "sno_dn"
def snoFi := ofString "sno_fi"
def snoLv := ofString "sno_lv"
def snoPs := ofString "sno_ps"
def snoR := ofString "sno_r"
def fSno := ofString "streamNestedOkG"

def snoParams : List MlS := [snoOm, snoRp, snoT, snoMi]
def snoLocals : List MlS := [snoMw, snoOa, snoUs, snoDs, snoDn, snoFi, snoLv, snoPs, snoR]

def snoBody : ProgHOL 64 := prologue snoLocals
  (.seq (.assign .local snoMw (.load .one (.op .add [vv snoOm, .const 16])))
  (.ite (.cmp .notEqual (vv snoMw) (.const 0)) (.return (.const 1))
  (.seq (.assign .local snoOa (.load .one (.op .add [vv snoOm, .const 24])))
  (.seq (.assign .local snoUs (.load .one (.op .add [vv snoOa, .const 8])))
  (.seq (.assign .local snoDs (.load .one (.op .add [vv snoOa, .const 16])))
  (.seq (.assign .local snoDn (.load .one (vv snoDs)))
  (.seq (.call (some (some (.local, snoFi), none)) fArf [vv snoUs, vv snoDs, vv snoDn, vv snoRp])
  (.seq (.assign .local snoLv (.load .one (.op .add [vv snoFi, .const 8])))
  (.seq (.assign .local snoPs (.load .one (.op .add [vv snoFi, .const 16])))
  (.seq (.call (some (some (.local, snoR), none)) fSnd [vv snoT, vv snoMi, vv snoRp, vv snoLv, vv snoPs])
    (.return (vv snoR))))))))))))

structure SNOCodes (C : Ctx) : Prop where
  arf : ARFCodes C
  snd : SNDCodes C
  self : C.code.lookup fSno = some (snoParams.map (fun p => (p, ShapeHOL.one)), snoBody, .one)

section
variable {σ : Type}

theorem sno_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ snoLocals → (ctxEnv C ++ snoParams.zip vals).get x = none :=
  Knot.params_none C snoLocals snoParams vals (by decide) (by decide)

set_option maxHeartbeats 16000000 in
/-- **`generatedFire M rP >>= streamNestedOk ty mI rP`**. -/
theorem sno_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : SNOCodes C)
    (M : TargetMajor) (om : Nat) (hM : TMRep C C.H om M) (rP mI : Nat) (hrP : rP < 2 ^ 62) (hmI : mI < 2 ^ 62)
    (ty : EIdx) (s : AState) :
    SpecR (σ := σ) (Pre C s (snoParams.zip [cellA C om, BitVec.ofNat 64 rP, Enc.idxW ty, BitVec.ofNat 64 mI]))
      snoBody s (generatedFire M rP >>= fun f => streamNestedOk ty mI rP f) (PostB C) := by
  refine specR_prologue (postB_locals _) (sno_none _ _) ?_
  obtain ⟨oa, hoa, hind, hlvs, ⟨od, hod, hdsb⟩, -, -, -, hmw, hmb⟩ := hM
  refine UD.specR_heapLoadI' (C := C) snoMw _ (om + 2) _ hmw (by decide)
    (by simp +decide [sev, Env.get, snoParams, ctxEnv]; exact cellA_add_ofNat C om 2) ?_
  unfold generatedFire
  generalize hmem : M.member = mb at hmw hmb
  rcases mb with _ | t
  swap
  · have htb := hmb t rfl
    refine specR_ifI _ 1 (by
        simp +decide [sev, Env.get_cons, optNatW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
        intro h; have := congrArg BitVec.toNat h; simp at this; omega)
      (fun _ => ?_) (fun h => absurd h (by decide))
    simp only [pure_bind, streamNestedOk]
    exact specR_returnI _ 1 rfl (fun tt htt => ⟨C.H, List.prefix_refl _, rfl, sr_of_eq htt.sr rfl rfl rfl rfl⟩)
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, optNatW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
    (fun h => absurd rfl h) (fun _ => ?_)
  refine UD.specR_heapLoadI' (C := C) snoOa _ (om + 3) _ hoa (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, snoParams, ctxEnv]; exact cellA_add_ofNat C om 3) ?_
  refine UD.specR_heapLoadI' (C := C) snoUs _ (oa + 1) _ hlvs (by decide)
    (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C oa) ?_
  refine UD.specR_heapLoadI' (C := C) snoDs _ (oa + 2) _ hod (by decide)
    (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C oa 2) ?_
  have hdn : C.H[od]? = some (BitVec.ofNat 64 M.ds.length) := by simpa using hdsb.1
  refine UD.specR_heapLoadI' (C := C) snoDn (vv snoDs) od _ hdn (by decide) (by simp [sev, Env.get_cons] <;> rfl) ?_
  refine specR_callNIH (C := C) snoFi fArf arfParams [vv snoUs, vv snoDs, vv snoDn, vv snoRp] (arfBody C)
    [Enc.idxW M.lvls, cellA C od, BitVec.ofNat 64 M.ds.length, BitVec.ofNat 64 rP] (by decide) rfl (by decide)
    hc.arf.self
    ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons] <;> rfl, by simp +decide [sev, Env.get_cons],
      by simp +decide [sev, Env.get_cons, Env.get, snoParams, ctxEnv], trivial⟩
    (fun f w s' st => auxRuleFire M rP s = .ok (f, s') ∧ PostFXD (ctxH C C.H) f w s' st)
    (fun f w s' H' => (∃ lv ps, f = .nested lv ps) ∧ ∃ o, w = cellA C o ∧ FireE C.HB H' o f)
    (fun f w s' st ⟨hrun, ⟨H', hp', hsr, o, hw, hf⟩, _⟩ => ⟨H', hp', ⟨arf_run_nested hrun, o, hw, hf⟩, hsr⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu arfParams _ rfl hlk)
      (arf_spec ra C hok hc.arf M.lvls M.ds od rP (by omega) C.H hdsb s)))
    (fun f w s1 H1 hp1 ⟨⟨lv, ps, hfe⟩, ofi, hw, hfi⟩ => ?_)
  subst hfe hw
  have hp1' : C.H <+: H1 := hp1
  obtain ⟨-, ⟨wl, hwl, olv, rfl, hlvb⟩, ⟨wp, hwp, ops, rfl, hpsb⟩⟩ := hfi
  refine UD.specR_heapLoadI' (C := ctxH C H1) snoLv _ (ofi + 1) _ hwl (by decide)
    (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C ofi) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H1) snoPs _ (ofi + 2) _ hwp (by decide)
    (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C ofi 2) ?_
  refine specR_congr (m' := streamNestedOk ty mI rP (.nested lv ps) >>= fun r => pure r) (by rw [bind_pure]) ?_
  refine specR_callNIH (C := ctxH C H1) snoR fSnd sndParams [vv snoT, vv snoMi, vv snoRp, vv snoLv, vv snoPs]
    (sndBody C) [Enc.idxW ty, BitVec.ofNat 64 mI, BitVec.ofNat 64 rP, cellA C olv, cellA C ops] (by decide) rfl
    (by decide) hc.snd.self
    ⟨by simp +decide [sev, Env.get_cons, Env.get, snoParams, ctxEnv],
      by simp +decide [sev, Env.get_cons, Env.get, snoParams, ctxEnv],
      by simp +decide [sev, Env.get_cons, Env.get, snoParams, ctxEnv], by simp +decide [sev, Env.get_cons] <;> rfl,
      by simp +decide [sev, Env.get_cons] <;> rfl, trivial⟩
    (PostB (ctxH C H1)) (fun r w _ _ => w = boolW r) (fun r w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu sndParams _ rfl hlk)
      (snd_spec ra C hok hc.snd ty mI rP hmI hrP lv ps olv ops H1 hlvb hpsb s1))
    (fun r w s2 H2 hp2 hw => ?_)
  subst hw
  exact specR_returnI _ _ (by simp [Env.get]) (fun t ht => ⟨H2, hp1'.trans hp2, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Ind
