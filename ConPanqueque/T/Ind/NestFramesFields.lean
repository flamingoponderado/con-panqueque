import ConPanqueque.T.Ind.NestFramesHelp

/-!
# Nested positivity through container frames: `nestFieldsF`

From `nestPosF`'s statement at the same fuel. The accumulators `ks`, `nds` are cons lists (`ExRL.RL`, newest
first; two words a field instead of a copy of the accumulator), turned into blocks by `revBlk` at the end.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

theorem cellA_add16F (C : Ctx) (k : Nat) : cellA C k + 16#64 = cellA C (k + 2) := by
  rw [show (16#64 : BitVec 64) = 8 + 8 from rfl, ← BitVec.add_assoc, cellA_add8, cellA_add8]

theorem cellA_add24F (C : Ctx) (k : Nat) : cellA C k + 24#64 = cellA C (k + 3) := by
  rw [show (24#64 : BitVec 64) = 16#64 + 8 from rfl, ← BitVec.add_assoc, cellA_add16F, cellA_add8]

section
variable {σ : Type}

theorem nfg_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ gaaLocals ++ nfgLocals → (ctxEnv C ++ nfgParams.zip vals).get x = none :=
  Knot.params_none C (gaaLocals ++ nfgLocals) nfgParams vals (by decide) (by decide)

theorem postNFG_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostNFG C a w s' st → PostNFG C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', o, ok, on, ons, hp, hw, h1, h2, h3, h4, h5, h6, h7, hs⟩ =>
    ⟨H', o, ok, on, ons, hp, hw, h1, h2, h3, h4, h5, h6, h7, sr_of_eq hs rfl rfl rfl rfl⟩

set_option maxHeartbeats 32000000 in
/-- **`nestFieldsF`** at fuel `n`, from `nestPosF` at `n`. -/
theorem nfg_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (C : Ctx) (hok : CtxOK C)
    (hc : NFRCodes C) (om : Nat) (ctx : NestCtx) (pp : Nat) (n : Nat)
    (hnq : NQFSpec (σ := σ) mode C om ctx pp n) : NFGSpec (σ := σ) mode C om ctx pp n := by
  intro prog pg ns ons base nF
  induction nF generalizing ns ons with
  | zero =>
    intro j cur ks nds pks pnds H s hp hpg hns hks hnds hkl hnl hb hn58
    refine specR_prologue (postNFG_locals _) (nfg_none _ _) ?_
    rw [nestFields]
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, nfgParams, cxW, ctxEnv,
      Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
    refine specR_callPure (C := ctxH C H) nfgKs2 ExRL.fRvb ExRL.rvbParams [vv nfgKs] (ExRL.rvbBody C) [pks] ()
      (by decide) rfl (by decide) hc.rvb ⟨by simp +decide [sev, Env.get, nfgParams, cxW, ctxEnv], trivial⟩
      (ExRL.PostRV (ctxH C H) (ks.reverse.map kindW)) (fun _ w _ H' => ∃ o, w = cellA C o ∧ BlkAt H' o (ks.map kindW))
      (fun _ w s' st ⟨H', o, hp', hw, hb', hsr⟩ => ⟨H', hp', ⟨o, hw, by simpa [List.map_reverse] using hb'⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ExRL.rvbParams _ rfl hlk)
        (ExRL.rvb_spec C hok s H pks _ hks (by simp; omega)))
      (fun w H1 hp1 ⟨oks1, hw, hks1⟩ => ?_)
    subst hw
    have hp1' : H <+: H1 := hp1
    refine specR_callPure (C := ctxH C H1) nfgNds2 ExRL.fRvb ExRL.rvbParams [vv nfgNds] (ExRL.rvbBody C) [pnds] ()
      (by decide) rfl (by decide) hc.rvb ⟨by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv], trivial⟩
      (ExRL.PostRV (ctxH C H1) (nds.reverse.map Enc.idxW))
      (fun _ w _ H' => ∃ o, w = cellA C o ∧ BlkAt H' o (nds.map Enc.idxW))
      (fun _ w s' st ⟨H', o, hp', hw, hb', hsr⟩ => ⟨H', hp', ⟨o, hw, by simpa [List.map_reverse] using hb'⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ExRL.rvbParams _ rfl hlk)
        (ExRL.rvb_spec C hok s H1 pnds _ (ExRL.rl_mono hp1' hnds) (by simp; omega)))
      (fun w H2 hp2 ⟨onds2, hw, hnds2⟩ => ?_)
    subst hw
    have hp2' : H1 <+: H2 := hp2
    refine specR_alloc4I (ctxOK_H hok H2) nfgR (vv nfgKs2) (vv nfgNds2) (vv nfgCur) (vv nfgNs) (cellA C oks1)
      (cellA C onds2) (Enc.idxW cur) (cellA C ons) (by decide)
      (fun _ => by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv])
      (fun _ => by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv])
      (fun _ => by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv])
      (fun _ => by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv]) (fun H4 ws4 hp4 hws4 _ => ?_)
    obtain ⟨k0, k1, k2, k3⟩ := img4_get H4 ws4 _ _ _ _ hws4
    have h4 := img4_prefix H4 ws4 (cellA C oks1) (cellA C onds2) (Enc.idxW cur) (cellA C ons) hws4
    have hp4' : H2 <+: _ := (hp4 : H2 <+: H4).trans h4
    exact specR_returnI (vv nfgR) (cellA C H4.length) (by simp [sev, Env.get_cons]; rfl) (fun t ht =>
      ⟨_, H4.length, oks1, onds2, ons, (hp1'.trans hp2').trans hp4', rfl, k0, blkAt_mono hks1 (hp2'.trans hp4'), k1,
        blkAt_mono hnds2 hp4', k2, k3, nsRep_mono ((hp1'.trans hp2').trans hp4') hns, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ nF ih =>
    intro j cur ks nds pks pnds H s hp hpg hns hks hnds hkl hnl hb hn58
    refine specR_prologue (postNFG_locals _) (nfg_none _ _) ?_
    rw [nestFields]
    have hne : BitVec.ofNat 64 (nF + 1) ≠ 0#64 := ofNat_ne_zero (nF + 1) (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, nfgParams, cxW, ctxEnv,
      Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hne]) (fun h => absurd rfl h) (fun _ => ?_)
    simp only
    refine Knot.specR_tagIteV nfgCur cur 6 (by decide) (by decide) (by simp +decide [Env.get, nfgParams, cxW, ctxEnv])
      (fun htg => ?_) (fun htg => ?_)
    swap
    · rw [ite_eq_right (show ¬ (cur.tag == ETag.forallE) = true by simpa [ETag.forallE] using htg)]
      exact specR_hangI
    rw [ite_eq_left (show (cur.tag == ETag.forallE) = true by simp [htg, ETag.forallE])]
    refine specR_assignI lFl (vv lFle) C.FLe (by decide)
      (by simp +decide [Env.get_cons, Env.get, nfgParams, cxW, ctxEnv] <;> rfl) ?_
    refine specR_assignI lDh (vv nfgCur) (Enc.idxW cur) (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv]) ?_
    refine ConPanqueque.T.Big.specR_viewP (C := ctxH C H) cur (by simp) (by simp +decide [Env.get_cons, Env.get] <;> rfl)
      (by simp +decide [Env.get_cons, Env.get, nfgParams, cxW, ctxEnv] <;> rfl) (by decide) (fun v P hv htn _ => ?_)
    have h6 : v.tagN = 6 := by rw [htn, htg]; rfl
    obtain ⟨a, b, rfl⟩ : ∃ a b, v = .forallE a b := by
      cases v <;> simp [ENodeView.tagN] at h6 ⊢
    have hvb : s.store.viewBind cur = some (a, b) := WC.viewBind_of_view_forallE (by rw [htg]; rfl) hv
    refine specR_runBind (by rw [WC.viewBind_run, hvb]) ?_
    dsimp only
    refine specR_loadI' nfgA (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW a) (by decide) (by simp [sev, Env.get_cons])
      (by simp) (by simpa [encEView, Enc.encBind] using wordsAt_mem0 P (Enc.idxW a) [Enc.idxW b] []) ?_
    refine specR_loadI' nfgB _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW b) (by decide)
      (by simp +decide [sev, Env.get_cons]) rfl
      (by simpa [encEView, Enc.encBind] using wordsAt_mem1 P (Enc.idxW a) (Enc.idxW b) [] []) ?_
    refine specR_assignI nfgDj _ (BitVec.ofNat 64 (base + j)) (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv]; rw [BitVec.ofNat_add_ofNat]) ?_
    refine specR_callNIH (C := ctxH C H) nfgQ fNqf nqfParams
      ([vv nfgFu, vv nfgDj, .const 0, vv nfgA, vv nfgPg, vv nfgNs] ++ cxArgs nfgMs nfgNp nfgLv nfgPp nfgSrt nfgBd) (nqfBody C)
      ([BitVec.ofNat 64 n, BitVec.ofNat 64 (base + j), BitVec.ofNat 64 0, Enc.idxW a, cellA C pg, cellA C ons] ++
        cxW C om ctx pp) (by decide) rfl (by decide) hc.nqf
      ⟨by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv], rfl,
        by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv], (by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv]), trivial⟩
      (PostNQF (ctxH C H)) (fun r w _ H' => ∃ op on, w = cellA C op ∧ H'[op]? = some (kindW r.1) ∧
        H'[op + 1]? = some (Enc.idxW r.2.1) ∧ H'[op + 2]? = some (cellA C on) ∧ NSRep C H' on r.2.2)
      (fun r w s' st ⟨H', op, on, hp', hw, h1, h2, h3, h4, hsr⟩ => ⟨H', hp', ⟨op, on, hw, h1, h2, h3, h4⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu nqfParams _ rfl hlk)
        (hnq prog pg ns ons (base + j) 0 a H s hp hpg hns (by omega) (by omega) hn58))
      (fun r wq s1 H1 hp1 ⟨oq, on2, hwq, hq0, hq1, hq2, hns2⟩ => ?_)
    obtain ⟨k, nd, ns2⟩ := r
    simp only at hq0 hq1 hq2 hns2
    subst hwq
    have hp1' : H <+: H1 := hp1
    simp only
    refine UD.specR_heapLoadI' (C := ctxH C H1) nfgK (vv nfgQ) oq _ hq0 (by decide) (by simp [sev, Env.get_cons]; rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H1) nfgNd _ (oq + 1) _ hq1 (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C oq) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H1) nfgNs2 _ (oq + 2) _ hq2 (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add16F C oq) ?_
    refine ILP.specR_internFVarI ra (ctxOK_H hok H1) hc.fv nfgF (vv nfgA) (vv nfgDj) a (base + j) (by omega) (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv])
      (by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv]) (fun fv s2 => ?_)
    refine ILP.callE_spec (C := ctxH C H1) nfgB2 ExI.fInst1F [pFu, pH, ExI.pV, ExI.pD]
      [.const (BitVec.ofNat 64 coreWalkFuel), vv nfgB, vv nfgF, .const 0] (ExI.fastBody C)
      [BitVec.ofNat 64 coreWalkFuel, Enc.idxW b, Enc.idxW fv, BitVec.ofNat 64 0] (by decide) rfl (by decide) hc.i1
      ⟨rfl, by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv], rfl, trivial⟩
      (ExI.fast_spec ra (ctxH C H1) (ctxOK_H hok H1) (ExIS.codes_H C H1 hc.i1c) s2 coreWalkFuel b fv 0
        CV.coreWalkFuel_lt (by decide)) (fun b2 s3 => ?_)
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN1 => ?_)
    refine specR_alloc2I (ctxOK_H hok H1) nfgKs2 (vv nfgK) (vv nfgKs) (kindW k) pks (by decide)
      (fun _ => by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv])
      (fun _ => by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv]) (fun H2a ws2 hp2a hws2 => ?_)
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN2 => ?_)
    have hp2a' : H1 <+: H2a := hp2a
    have hl2 : (((H2a ++ ws2).set H2a.length (kindW k)).set (H2a.length + 1) pks).length = H2a.length + 2 := by
      simp [hws2]
    have hp2 : H1 <+: ((H2a ++ ws2).set H2a.length (kindW k)).set (H2a.length + 1) pks :=
      ConPanqueque.T.Big.prefix_set_ge (ConPanqueque.T.Big.prefix_set_ge (hp2a'.trans (List.prefix_append _ _)) _ (by have := hp2a'.length_le; omega) _) _
        (by have := hp2a'.length_le; omega) _
    have hks2 : ExRL.RL C (((H2a ++ ws2).set H2a.length (kindW k)).set (H2a.length + 1) pks) (cellA C H2a.length)
        ((ks ++ [k]).reverse.map kindW) := by
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons]
      exact ⟨H2a.length, pks, rfl, by
          have : (((H2a ++ ws2).set H2a.length (kindW k)).set (H2a.length + 1) pks).length ≤ C.HN := hHN2
          omega, by simp [List.getElem?_set, hws2], by simp [List.getElem?_set, hws2],
        ExRL.rl_mono (hp1'.trans hp2) hks⟩
    generalize ((H2a ++ ws2).set H2a.length (kindW k)).set (H2a.length + 1) pks = H2 at hl2 hp2 hks2 hHN2
    refine specR_alloc2I (ctxOK_H hok H2) nfgNds2 (vv nfgNd) (vv nfgNds) (Enc.idxW nd) pnds (by decide)
      (fun _ => by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv])
      (fun _ => by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv]) (fun H3a ws3 hp3a hws3 => ?_)
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN3 => ?_)
    have hp3a' : H2 <+: H3a := hp3a
    have hp3 : H2 <+: ((H3a ++ ws3).set H3a.length (Enc.idxW nd)).set (H3a.length + 1) pnds :=
      ConPanqueque.T.Big.prefix_set_ge (ConPanqueque.T.Big.prefix_set_ge (hp3a'.trans (List.prefix_append _ _)) _ (by have := hp3a'.length_le; omega) _) _
        (by have := hp3a'.length_le; omega) _
    have hnds2 : ExRL.RL C (((H3a ++ ws3).set H3a.length (Enc.idxW nd)).set (H3a.length + 1) pnds) (cellA C H3a.length)
        ((nds ++ [nd]).reverse.map Enc.idxW) := by
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons]
      exact ⟨H3a.length, pnds, rfl, by
          have : (((H3a ++ ws3).set H3a.length (Enc.idxW nd)).set (H3a.length + 1) pnds).length ≤ C.HN := hHN3
          simp [hws3] at this; omega, by simp [List.getElem?_set, hws3], by simp [List.getElem?_set, hws3],
        ExRL.rl_mono ((hp1'.trans hp2).trans hp3) hnds⟩
    generalize ((H3a ++ ws3).set H3a.length (Enc.idxW nd)).set (H3a.length + 1) pnds = H3 at hp3 hnds2 hHN3
    have hp13 : H1 <+: H3 := hp2.trans hp3
    refine specR_congr (m' := nestFields mode C.fe ctx n prog base nF (j + 1) b2 ns2 (ks ++ [k]) (nds ++ [nd]) >>=
      fun r => pure r) (by simp) ?_
    refine specR_callNIH (C := ctxH C H3) nfgR fNfg nfgParams
      ([vv nfgFu, vv nfgBase, .op .sub [vv nfgNF, .const 1], .op .add [vv nfgJ, .const 1], vv nfgB2, vv nfgKs2,
        vv nfgNds2, vv nfgPg, vv nfgNs2] ++ cxArgs nfgMs nfgNp nfgLv nfgPp nfgSrt nfgBd) (nfgBody C)
      ([BitVec.ofNat 64 n, BitVec.ofNat 64 base, BitVec.ofNat 64 nF, BitVec.ofNat 64 (j + 1), Enc.idxW b2,
        cellA C H2a.length, cellA C H3a.length, cellA C pg, cellA C on2] ++ cxW C om ctx pp) (by decide) rfl (by decide) hc.nfg
      ⟨by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv]; exact ofNat_succ_sub_one nF,
        by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv]; exact e_succ j,
        by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv]; rfl,
        by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv]; rfl,
        by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv], (by simp +decide [sev, Env.get_cons, Env.get, nfgParams, cxW, ctxEnv]), trivial⟩
      (PostNFG (ctxH C H3)) (fun r w _ H' => ∃ o ok on ons, w = cellA C o ∧ H'[o]? = some (cellA C ok) ∧
        BlkAt H' ok (r.1.map kindW) ∧ H'[o + 1]? = some (cellA C on) ∧ BlkAt H' on (r.2.1.map Enc.idxW) ∧
        H'[o + 2]? = some (Enc.idxW r.2.2.1) ∧ H'[o + 3]? = some (cellA C ons) ∧ NSRep C H' ons r.2.2.2)
      (fun r w s' st ⟨H', o, ok, on, ons, hp', hw, h1, h2, h3, h4, h5, h6, h7, hsr⟩ =>
        ⟨H', hp', ⟨o, ok, on, ons, hw, h1, h2, h3, h4, h5, h6, h7⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu nfgParams _ rfl hlk)
        (ih ns2 on2 (j + 1) b2 (ks ++ [k]) (nds ++ [nd]) (cellA C H2a.length) (cellA C H3a.length) H3 s3
          ((hp.trans hp1').trans hp13) (progOK_mono (hp1'.trans hp13) hpg) (nsRep_mono hp13 hns2)
          (ExRL.rl_mono hp3 hks2) hnds2 (by simp; omega) (by simp; omega) (by omega) hn58))
      (fun r w s4 H4 hp4 ⟨o, ok, on, ons4, hw, h1, h2, h3, h4, h5, h6, h7⟩ => ?_)
    subst hw
    exact specR_returnI _ (cellA C o) (by simp [sev, Env.get_cons])
      (fun t ht => ⟨H4, o, ok, on, ons4, (hp1'.trans hp13).trans hp4, rfl, h1, h2, h3, h4, h5, h6, h7,
        sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Ind
