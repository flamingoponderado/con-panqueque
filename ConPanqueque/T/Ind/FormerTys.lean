import ConPanqueque.T.Ind.TargetMatch
import ConPanqueque.T.Ind.KindDecode
import ConPanqueque.T.Ind.ClassFormerOut

/-!
# The classes' former types (unnested)

`cftBody`: class `i`'s member `t` (read off its record; an outside class's through `cfo`), member `t`'s former type stored at
cell `i` of a block, then the rest: the twin's `ms.mapM (classFormerTy mode fe p.formers)` at classes that sit at
members.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

def cftOms := ofString "cft_oms"
def cftI := ofString "cft_i"
def cftN := ofString "cft_n"
def cftOm := ofString "cft_om"
def cftFb := ofString "cft_fb"
def cftOp := ofString "cft_op"
def cftMw := ofString "cft_mw"
def cftK := ofString "cft_k"
def cftT := ofString "cft_t"
def cftMp := ofString "cft_mp"
def cftCv := ofString "cft_cv"
def cftTy := ofString "cft_ty"
def cftR := ofString "cft_r"
def cftOa := ofString "cft_oa"
def cftInd := ofString "cft_ind"
def cftUs := ofString "cft_us"
def fCft := ofString "classFormerTys"

def cftParams : List MlS := [cftOms, cftI, cftN, cftOm, cftFb]
def cftLocals : List MlS := [cftOp, cftMw, cftK, cftT, cftMp, cftCv, cftTy, cftR, cftOa, cftInd, cftUs]

def cftRest : ProgHOL 64 :=
  .seq (.store (.op .add [vv cftFb, .op .add [.panop .mul [vv cftI, .const 8], .const 8]]) (vv cftTy))
  (.seq (.call (some (some (.local, cftR), none)) fCft
      [vv cftOms, .op .add [vv cftI, .const 1], vv cftN, vv cftOm, vv cftFb])
    (.return (.const 0)))

def cftOut : ProgHOL 64 :=
  .seq (.assign .local cftOa (.load .one (.op .add [vv cftOp, .const 24])))
  (.seq (.assign .local cftInd (.load .one (vv cftOa)))
  (.seq (.assign .local cftUs (.load .one (.op .add [vv cftOa, .const 8])))
  (.seq (.call (some (some (.local, cftTy), none)) fCfo [vv cftInd, vv cftUs])
    cftRest)))

def cftBody : ProgHOL 64 := prologue cftLocals
  (.ite (.cmp .lower (vv cftI) (vv cftN))
    (.seq (.assign .local cftOp (.load .one (.op .add [vv cftOms, .op .add [.panop .mul [vv cftI, .const 8], .const 8]])))
    (.seq (.assign .local cftMw (.load .one (.op .add [vv cftOp, .const 16])))
    (.seq (.assign .local cftK (.load .one (vv cftOm)))
    (.ite (.cmp .equal (vv cftMw) (.const 0)) cftOut
    (.seq (.assign .local cftT (.op .sub [vv cftMw, .const 1]))
    (.ite (.cmp .lower (vv cftT) (vv cftK))
      (.seq (.assign .local cftMp (.load .one (.op .add [vv cftOm, .op .add [.panop .mul [vv cftT, .const 8], .const 8]])))
      (.seq (.assign .local cftCv (.load .one (vv cftMp)))
      (.seq (.assign .local cftTy (.load .one (.op .add [vv cftCv, .const 16])))
        cftRest)))
      hang))))))
    (.return (.const 0)))

section
variable {σ : Type}

theorem cft_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ cftLocals → (ctxEnv C ++ cftParams.zip vals).get x = none :=
  Knot.params_none C cftLocals cftParams vals (by decide) (by decide)

theorem optNatW_sub1 (t : Nat) (ht : t < 2 ^ 62) : optNatW (some t) - 1 = BitVec.ofNat 64 t := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (1 : BitVec 64).toNat = 1 := rfl
  simp only [optNatW, BitVec.toNat_sub, BitVec.toNat_ofNat, h1]
  omega

set_option maxHeartbeats 32000000 in
/-- **The classes' former types** from class `i` on, into the block at `o`. -/
theorem cft_spec (mode : ConLeche.CheckMode) (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hc : C.code.lookup fCft = some (cftParams.map (fun p => (p, ShapeHOL.one)), cftBody, .one))
    (hcfo : CFOCodes C) (mbs : List MemberShape) (ms : List TargetMajor) (oms om o : Nat) (H0 : List (BitVec 64))
    (hT : TMBlkR C H0 oms ms) (hM : PtrsRep C H0 om (MemberRep C H0) mbs) (hml : mbs.length < 2 ^ 58)
    (hmsl : ms.length < 2 ^ 58) :
    ∀ k i (H Hc : List (BitVec 64)) (s : AState), ms.length - i = k → i ≤ ms.length → H0 <+: Hc →
      Hc.length ≤ o + 1 + i → Hc <+: H → o + 1 + ms.length ≤ H.length →
      SpecR (Pre (σ := σ) (ctxH C H) s (cftParams.zip [cellA C oms, BitVec.ofNat 64 i, BitVec.ofNat 64 ms.length,
        cellA C om, cellA C o])) cftBody s
        ((ms.drop i).mapM (classFormerTy mode C.fe (mbs.map (·.cvT)))) (PostTHF C Hc o i ms.length) := by
  obtain ⟨ps, hpsl, hpsb, hpsr⟩ := hT
  intro k
  induction k with
  | zero =>
    intro i H Hc s hk hi h0 hHc hp hl
    have hin : i = ms.length := by omega
    subst hin
    refine specR_prologue (postTHF_locals _ _ _ _ _) (cft_none _ _) ?_
    have hlw := nd_lt_iff ms.length ms.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, cftParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_length, List.mapM_nil]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H, hp, sr_of_eq ht.sr rfl rfl rfl rfl, by simp, fun j hj => by simp at hj⟩)
  | succ k ih =>
    intro i H Hc s hk hi h0 hHc hp hl
    have hil : i < ms.length := by omega
    refine specR_prologue (postTHF_locals _ _ _ _ _) (cft_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hlw := nd_lt_iff i ms.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, cftParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hil])
      (fun _ => ?_) (fun h => absurd h (by decide))
    have h0H := h0.trans hp
    obtain ⟨op, hop, hrep⟩ := hpsr i hil
    have hio : i < ps.length := by omega
    have hpe := hpsb.2 i (by simp; omega)
    simp only [List.getElem_map] at hpe
    have hpi : ps[i] = op := by simpa [List.getElem?_eq_getElem hio] using hop
    rw [hpi] at hpe
    obtain ⟨oa, hoa, hind, hlvs, -, -, -, -, hmw, hmb⟩ := hrep
    refine UD.specR_heapLoadI' (C := ctxH C H) cftOp _ (oms + 1 + i) _ (get_prefix hpe h0H) (by decide)
      (by simp +decide [sev, Env.get, cftParams, ctxEnv]; exact cellA_mulIdx C oms i (by omega)) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) cftMw _ (op + 2) _ (get_prefix hmw h0H) (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C op 2) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) cftK (vv cftOm) om _ (get_prefix hM.1 h0H) (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, cftParams, ctxEnv]; rfl) ?_
    rw [List.drop_eq_getElem_cons hil, List.mapM_cons]
    generalize hmem : ms[i].member = mb at hmw hmb
    rcases mb with _ | t
    · refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, optNatW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      unfold cftOut
      refine UD.specR_heapLoadI' (C := ctxH C H) cftOa _ (op + 3) _ (get_prefix hoa h0H) (by decide)
        (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C op 3) ?_
      refine UD.specR_heapLoadI' (C := ctxH C H) cftInd (vv cftOa) oa _ (get_prefix hind h0H) (by decide)
        (by simp [sev, Env.get_cons] <;> rfl) ?_
      refine UD.specR_heapLoadI' (C := ctxH C H) cftUs _ (oa + 1) _ (get_prefix hlvs h0H) (by decide)
        (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C oa) ?_
      rw [classFormerTy_out mode C.fe _ ms[i] hmem]
      refine specR_callNIH (C := ctxH C H) cftTy fCfo cfoParams [vv cftInd, vv cftUs] (cfoBody C)
        [Enc.idxW ms[i].ind, Enc.idxW ms[i].lvls] (by decide) rfl (by decide) hcfo.self
        ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], trivial⟩
        (ILP.PostILP (ctxH C H)) (fun a w _ _ => w = Enc.idxW a)
        (fun a w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu cfoParams _ rfl hlk)
          (cfo_spec mode ra C hok hcfo ms[i].ind ms[i].lvls H s))
        (fun ty w s1 H1 hp1 hw => ?_)
      subst hw
      have hp1' : H <+: H1 := hp1
      have hpH1 : Hc <+: H1 := hp.trans hp1'
      have hl1 : o + 1 + ms.length ≤ H1.length := by have := hp1'.length_le; omega
      unfold cftRest
      have hj : o + 1 + i < (ctxH C H1).H.length := by show o + 1 + i < H1.length; omega
      refine specR_heapStoreI (ctxOK_H hok H1) _ (vv cftTy) (o + 1 + i) hj (Enc.idxW ty)
        (by simp +decide [sev, Env.get_cons, Env.get, cftParams, ctxEnv]; exact cellA_mulIdx C o i (by omega))
        (by simp [sev, Env.get_cons]) ?_
      change SpecR (Inv (ctxH C (H1.set (o + 1 + i) (Enc.idxW ty))) _ _ _ _) _ _ _ _
      generalize hB : H1.set (o + 1 + i) (Enc.idxW ty) = B
      have hBl : B.length = H1.length := by rw [← hB]; simp
      have hBi : B[o + 1 + i]? = some (Enc.idxW ty) := by rw [← hB, List.getElem?_set_self (by omega)]
      have hpB : Hc <+: B := by
        refine prefix_of_get? (by have := hpH1.length_le; omega) (fun j hj => ?_)
        rw [← hB, List.getElem?_set_ne (by omega), List.getElem?_eq_getElem hj]
        exact get_prefix (List.getElem?_eq_getElem hj) hpH1
      let Hc' := B.take (o + 2 + i)
      have hpc' : Hc' <+: B := List.take_prefix _ _
      have hHcc : Hc <+: Hc' := by
        refine prefix_of_get? (by simp [Hc']; have := hpH1.length_le; omega) (fun j hj => ?_)
        simp only [Hc']; rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hj]
        exact get_prefix (List.getElem?_eq_getElem hj) hpB
      refine specR_callNIG (C := ctxH C B) cftR fCft cftParams
        [vv cftOms, .op .add [vv cftI, .const 1], vv cftN, vv cftOm, vv cftFb] cftBody
        [cellA C oms, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 ms.length, cellA C om, cellA C o] (by decide) rfl
        (by decide) hc
        ⟨by simp +decide [sev, Env.get_cons, Env.get, cftParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, cftParams, ctxEnv]; exact word_add1_eq i,
          by simp +decide [sev, Env.get_cons, Env.get, cftParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, cftParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, cftParams, ctxEnv], trivial⟩
        (PostTHF C Hc' o (i + 1) ms.length)
        (fun r w s' H' => Hc' <+: H' ∧ r.length + (i + 1) = ms.length ∧
          ∀ j (hj : j < r.length), H'[o + 1 + (i + 1) + j]? = some (Enc.idxW r[j]))
        (fun r w s' st ⟨H', hp', hs', hl', hc'⟩ => ⟨H', ⟨hp', hl', hc'⟩, hs'⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu cftParams _ rfl hlk)
          (ih (i + 1) B Hc' s1 (by omega) (by omega) (h0.trans hHcc) (by simp [Hc']; omega) hpc' (by omega)))
        (fun r w s2 H' ⟨hp', hl', hc'⟩ => ?_)
      exact specR_returnI _ 0 rfl (fun st ht => ⟨H', hHcc.trans hp', sr_of_eq ht.sr rfl rfl rfl rfl,
        by simp only [List.length_cons]; omega, fun j hj => by
          rcases j with _ | j
          · have := get_prefix (show Hc'[o + 1 + i]? = some (Enc.idxW ty) by
              simp only [Hc']; rw [List.getElem?_take_of_lt (by omega)]; exact hBi) hp'
            simpa using this
          · have := hc' j (by simp at hj; omega)
            simp only [List.getElem_cons_succ]
            rw [show o + 1 + i + (j + 1) = o + 1 + (i + 1) + j by omega]; exact this⟩)
    have htb := hmb t rfl
    refine specR_ifI _ 0 (by
        simp +decide [sev, Env.get_cons, optNatW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
        intro h; have := congrArg BitVec.toNat h; simp at this; omega)
      (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_assignI cftT _ (BitVec.ofNat 64 t) (by decide)
      (by simp +decide [sev, Env.get_cons]; exact optNatW_sub1 t htb) ?_
    have hlt := nd_lt_iff t mbs.length (by omega) (by omega)
    by_cases htk : t < mbs.length
    swap
    · exact specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;> (try rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]) <;> omega)
        (fun h => absurd rfl h) (fun _ => specR_hangI)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;> (try rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]) <;> omega)
      (fun _ => ?_) (fun h => absurd h (by decide))
    obtain ⟨omt, homt, hmr⟩ := hM.2 t htk
    obtain ⟨oc, hoc, hcv⟩ := hmr.1
    refine UD.specR_heapLoadI' (C := ctxH C H) cftMp _ (om + 1 + t) _ (get_prefix homt h0H) (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, cftParams, ctxEnv]; exact cellA_mulIdx C om t (by omega)) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) cftCv (vv cftMp) omt _ (get_prefix hoc h0H) (by decide)
      (by simp +decide [sev, Env.get_cons]; rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) cftTy _ (oc + 2) _ (get_prefix hcv.2.2 h0H) (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C oc 2) ?_
    have hft : classFormerTy mode C.fe (mbs.map (·.cvT)) ms[i] = pure mbs[t].cvT.type := by
      simp [classFormerTy, hmem, List.getElem?_map, List.getElem?_eq_getElem htk]
    rw [hft, pure_bind]
    unfold cftRest
    have hj : o + 1 + i < (ctxH C H).H.length := by show o + 1 + i < H.length; omega
    refine specR_heapStoreI (ctxOK_H hok H) _ (vv cftTy) (o + 1 + i) hj (Enc.idxW mbs[t].cvT.type)
      (by simp +decide [sev, Env.get_cons, Env.get, cftParams, ctxEnv]; exact cellA_mulIdx C o i (by omega))
      (by simp [sev, Env.get_cons]) ?_
    change SpecR (Inv (ctxH C (H.set (o + 1 + i) (Enc.idxW mbs[t].cvT.type))) _ _ _ _) _ _ _ _
    generalize hB : H.set (o + 1 + i) (Enc.idxW mbs[t].cvT.type) = B
    have hBl : B.length = H.length := by rw [← hB]; simp
    have hBi : B[o + 1 + i]? = some (Enc.idxW mbs[t].cvT.type) := by rw [← hB, List.getElem?_set_self (by omega)]
    have hpB : Hc <+: B := by
      refine prefix_of_get? (by have := hp.length_le; omega) (fun j hj => ?_)
      rw [← hB, List.getElem?_set_ne (by omega), List.getElem?_eq_getElem hj]
      exact get_prefix (List.getElem?_eq_getElem hj) hp
    let Hc' := B.take (o + 2 + i)
    have hpc' : Hc' <+: B := List.take_prefix _ _
    have hHcc : Hc <+: Hc' := by
      refine prefix_of_get? (by simp [Hc']; have := hp.length_le; omega) (fun j hj => ?_)
      simp only [Hc']; rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hj]
      exact get_prefix (List.getElem?_eq_getElem hj) hpB
    refine specR_callNIG (C := ctxH C B) cftR fCft cftParams
      [vv cftOms, .op .add [vv cftI, .const 1], vv cftN, vv cftOm, vv cftFb] cftBody
      [cellA C oms, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 ms.length, cellA C om, cellA C o] (by decide) rfl
      (by decide) hc
      ⟨by simp +decide [sev, Env.get_cons, Env.get, cftParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, cftParams, ctxEnv]; exact word_add1_eq i,
        by simp +decide [sev, Env.get_cons, Env.get, cftParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, cftParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, cftParams, ctxEnv], trivial⟩
      (PostTHF C Hc' o (i + 1) ms.length)
      (fun r w s' H' => Hc' <+: H' ∧ r.length + (i + 1) = ms.length ∧
        ∀ j (hj : j < r.length), H'[o + 1 + (i + 1) + j]? = some (Enc.idxW r[j]))
      (fun r w s' st ⟨H', hp', hs', hl', hc'⟩ => ⟨H', ⟨hp', hl', hc'⟩, hs'⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu cftParams _ rfl hlk)
        (ih (i + 1) B Hc' s (by omega) (by omega) (h0.trans hHcc) (by simp [Hc']; omega) hpc' (by omega)))
      (fun r w s2 H' ⟨hp', hl', hc'⟩ => ?_)
    exact specR_returnI _ 0 rfl (fun st ht => ⟨H', hHcc.trans hp', sr_of_eq ht.sr rfl rfl rfl rfl,
      by simp only [List.length_cons]; omega, fun j hj => by
        rcases j with _ | j
        · have := get_prefix (show Hc'[o + 1 + i]? = some (Enc.idxW mbs[t].cvT.type) by
            simp only [Hc']; rw [List.getElem?_take_of_lt (by omega)]; exact hBi) hp'
          simpa using this
        · have := hc' j (by simp at hj; omega)
          simp only [List.getElem_cons_succ]
          rw [show o + 1 + i + (j + 1) = o + 1 + (i + 1) + j by omega]; exact this⟩)

end

end ConPanqueque.T.Ind
