import ConPanqueque.T.Ind.NestFramesSpec

/-!
# Nested positivity through container frames: the helpers' specs

`nestKeysOf` (a group's keys), `nestHolesOf` (its hole variables), `namesAsMembers` (its names, members-shaped),
`recsToCtors` (constructor records to pairs) and `nestFramesOf` (its hole records).
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

theorem elemE_addr (C : Ctx) (o i : Nat) (hi : i < 2 ^ 59) :
    cellA C o + 8 + BitVec.ofNat 64 i <<< (3 : Nat) = cellA C (o + 1 + i) := by
  rw [cellA_add8, cellA_shl C (o + 1) i (by omega)]

section
variable {σ : Type}

theorem kso_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ ksoLocals → (ctxEnv C ++ ksoParams.zip vals).get x = none :=
  Knot.params_none C ksoLocals ksoParams vals (by decide) (by decide)

set_option maxHeartbeats 8000000 in
/-- **`nestKeysOf`** from name `i`: `acc ++ names[i:].map (⟨·, us, ds⟩)`. -/
theorem kso_spec (C : Ctx) (hok : CtxOK C) (hc : NFRCodes C) (us : LsIdx) (ds : List EIdx) (names : List NIdx)
    (pn pd : Nat) (H0 : List (BitVec 64)) (hN : BlkAt H0 pn (names.map Enc.idxW)) (hD : BlkAt H0 pd (ds.map Enc.idxW)) :
    ∀ f i (H : List (BitVec 64)) (s : AState) (acc : List NestKey) (pa : Nat), names.length - i = f →
      i ≤ names.length → H0 <+: H → PRep C H pa (NKRep C) acc →
      SpecR (σ := σ) (Pre (ctxH C H) s (ksoParams.zip [cellA C pn, BitVec.ofNat 64 i, cellA C pa, Enc.idxW us,
        cellA C pd])) (ksoBody C) s (pure (acc ++ (names.drop i).map (fun c => (⟨c, us, ds⟩ : NestKey))))
        (PostNAG (ctxH C H)) := by
  intro f
  induction f with
  | zero =>
    intro i H s acc pa hf hi h0 hA
    have hin : i = names.length := by omega
    subst hin
    refine specR_prologue (postNAG_locals _) (kso_none _ _) ?_
    have hnl := blkAt_len_le (blkAt_mono hN h0)
    simp only [List.length_map] at hnl
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hcap := hok.heapCap
    refine UD.specR_heapLoadI' (C := ctxH C H) ksoL (vv ksoGn) pn _ (blkAt_mono hN h0).1 (by decide)
      (by simp +decide [sev, Env.get, ksoParams, ctxEnv]; rfl) ?_
    have hlw := nd_lt_iff names.length names.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, ksoParams, ctxEnv,
      Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw]) (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_length, List.map_nil, List.append_nil]
    exact specR_returnI _ (cellA C pa) (by simp +decide [sev, Env.get_cons, Env.get, ksoParams, ctxEnv])
      (fun t ht => ⟨H, pa, List.prefix_refl _, rfl, hA, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro i H s acc pa hf hi h0 hA
    have hin : i < names.length := by omega
    refine specR_prologue (postNAG_locals _) (kso_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hcap := hok.heapCap
    have hnl := blkAt_len_le (blkAt_mono hN h0)
    simp only [List.length_map] at hnl
    refine UD.specR_heapLoadI' (C := ctxH C H) ksoL (vv ksoGn) pn _ (blkAt_mono hN h0).1 (by decide)
      (by simp +decide [sev, Env.get, ksoParams, ctxEnv]; rfl) ?_
    have hlw := nd_lt_iff i names.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Env.get, ksoParams, ctxEnv,
      Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hin]) (fun _ => ?_) (fun h => absurd h (by decide))
    have hx := (blkAt_mono hN h0).2 i (by simp; omega)
    simp only [List.getElem_map] at hx
    refine UD.specR_heapLoadI' (C := ctxH C H) ksoC _ (pn + 1 + i) _ hx (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, ksoParams, ctxEnv, elemE]; exact elemE_addr C pn i (by omega)) ?_
    refine specR_alloc3I (ctxOK_H hok H) ksoKr (vv ksoC) (vv ksoUs) (vv ksoDs)
      (Enc.idxW names[i]) (Enc.idxW us) (cellA C pd) (by decide)
      (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => by simp +decide [sev, Env.get_cons, Env.get, ksoParams, ctxEnv])
      (fun _ => by simp +decide [sev, Env.get_cons, Env.get, ksoParams, ctxEnv]) (fun H2 ws hp2 hws => ?_)
    obtain ⟨g0, g1, g2⟩ := img3_get H2 ws (Enc.idxW names[i]) (Enc.idxW us) (cellA C pd) hws
    have hp2' := (hp2 : H <+: H2).trans (img3_prefix H2 ws (Enc.idxW names[i]) (Enc.idxW us) (cellA C pd) hws)
    have hkr : NKRep C _ H2.length ⟨names[i], us, ds⟩ := ⟨g0, g1, pd, g2, blkAt_mono hD (h0.trans hp2')⟩
    obtain ⟨os2, hl2, hb2, hr2⟩ := pRep_mono hp2' (fun _ _ h => nkRep_mono hp2' h) hA
    refine specR_appendI hok hc.app _ ksoAcc2 (vv ksoAcc) (vv ksoKr) (os2.map (cellA C)) (cellA C H2.length) pa hb2
      (by decide) (by simp +decide [sev, Env.get_cons, Env.get, ksoParams, ctxEnv]) (by simp +decide [sev, Env.get_cons]; rfl)
      (fun H3 pa2 hp3 hb3 => ?_)
    have hA3 : PRep C H3 pa2 (NKRep C) (acc ++ [⟨names[i], us, ds⟩]) :=
      pRep_snoc os2 hl2 (fun j hj ho => nkRep_mono hp3 (hr2 j hj ho)) (nkRep_mono hp3 hkr) hb3
    refine specR_congr (m' := pure ((acc ++ [⟨names[i], us, ds⟩]) ++ (names.drop (i + 1)).map
      (fun c => (⟨c, us, ds⟩ : NestKey))) >>= fun r => pure r)
      (by rw [List.drop_eq_getElem_cons hin, List.map_cons, bind_pure, List.append_assoc]; rfl) ?_
    refine specR_callNIH (C := ctxH C H3) ksoR fKso ksoParams
      [vv ksoGn, .op .add [vv ksoI, .const 1], vv ksoAcc2, vv ksoUs, vv ksoDs] (ksoBody C)
      [cellA C pn, BitVec.ofNat 64 (i + 1), cellA C pa2, Enc.idxW us, cellA C pd]
      (by decide) rfl (by decide) hc.kso
      ⟨by simp +decide [sev, Env.get_cons, Env.get, ksoParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, ksoParams, ctxEnv]; exact word_add1_eq i,
        by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons, Env.get, ksoParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, ksoParams, ctxEnv], trivial⟩
      (PostNAG (ctxH C H3)) (fun r w _ H' => ∃ o, w = cellA C o ∧ PRep C H' o (NKRep C) r)
      (fun r w s' st ⟨H', o, hp', hw, hr, hsr⟩ => ⟨H', hp', ⟨o, hw, hr⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ksoParams _ rfl hlk)
        (ih (i + 1) H3 s _ pa2 (by omega) (by omega) ((h0.trans hp2').trans hp3) hA3))
      (fun r w s4 H4 hp4 ⟨o4, hw4, hr4⟩ => ?_)
    subst hw4
    exact specR_returnI _ _ (by simp [sev, Env.get_cons]; rfl) (fun t ht => ⟨H4, o4, (hp2'.trans hp3).trans hp4, rfl,
      hr4, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Ind
