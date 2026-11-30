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

/-- The hole variables of the types `ts` from position `k`: `fvar (hi + k + j) ts[j]`. -/
def holesFrom (hi : Nat) : Nat → List EIdx → AM (List EIdx)
  | _, [] => pure []
  | k, t :: ts => do
    let v ← internFVarE (hi + k) t
    let r ← holesFrom hi (k + 1) ts
    pure (v :: r)

theorem holesFrom_zipIdx (hi : Nat) (grp : List (NIdx × EIdx)) : ∀ k,
    (grp.zipIdx k).mapM (fun (p : (NIdx × EIdx) × Nat) => internFVarE (hi + p.2) p.1.2) =
      holesFrom hi k (grp.map (·.2)) := by
  induction grp with
  | nil => intro k; rfl
  | cons g gs ih => intro k; simp only [List.zipIdx_cons, List.mapM_cons, List.map_cons, holesFrom, ih]

section
variable {σ : Type}

theorem hlf_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ hlfLocals → (ctxEnv C ++ hlfParams.zip vals).get x = none :=
  Knot.params_none C hlfLocals hlfParams vals (by decide) (by decide)

set_option maxHeartbeats 8000000 in
/-- **`nestHolesOf`** from entry `i`: `acc ++ holesFrom hi i tys[i:]`. -/
theorem hlf_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : NFRCodes C)
    (tys : List EIdx) (pt hi : Nat) (hhi : hi < 2 ^ 62) (H0 : List (BitVec 64))
    (hT : BlkAt H0 pt (tys.map Enc.idxW)) :
    ∀ f i (H : List (BitVec 64)) (s : AState) (acc : List EIdx) (pa : Nat), tys.length - i = f →
      i ≤ tys.length → H0 <+: H → BlkAt H pa (acc.map Enc.idxW) →
      SpecR (σ := σ) (Pre (ctxH C H) s (hlfParams.zip [cellA C pt, BitVec.ofNat 64 i, cellA C pa,
        BitVec.ofNat 64 hi])) hlfBody s (holesFrom hi i (tys.drop i) >>= fun r => pure (acc ++ r))
        (PostA (ctxH C H)) := by
  intro f
  induction f with
  | zero =>
    intro i H s acc pa hf hil h0 hA
    have hin : i = tys.length := by omega
    subst hin
    refine specR_prologue (postA_locals _) (hlf_none _ _) ?_
    have hnl := blkAt_len_le (blkAt_mono hT h0)
    simp only [List.length_map] at hnl
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hcap := hok.heapCap
    refine UD.specR_heapLoadI' (C := ctxH C H) hlfL (vv hlfGt) pt _ (blkAt_mono hT h0).1 (by decide)
      (by simp +decide [sev, Env.get, hlfParams, ctxEnv]; rfl) ?_
    have hlw := nd_lt_iff tys.length tys.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, hlfParams, ctxEnv,
      Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw]) (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_length]
    simp only [holesFrom, pure_bind, List.append_nil]
    exact specR_returnI _ (cellA C pa) (by simp +decide [sev, Env.get_cons, Env.get, hlfParams, ctxEnv])
      (fun t ht => ⟨H, pa, List.prefix_refl _, rfl, hA, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro i H s acc pa hf hil h0 hA
    have hin : i < tys.length := by omega
    refine specR_prologue (postA_locals _) (hlf_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hcap := hok.heapCap
    have hnl := blkAt_len_le (blkAt_mono hT h0)
    simp only [List.length_map] at hnl
    refine UD.specR_heapLoadI' (C := ctxH C H) hlfL (vv hlfGt) pt _ (blkAt_mono hT h0).1 (by decide)
      (by simp +decide [sev, Env.get, hlfParams, ctxEnv]; rfl) ?_
    have hlw := nd_lt_iff i tys.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Env.get, hlfParams, ctxEnv,
      Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hin]) (fun _ => ?_) (fun h => absurd h (by decide))
    have hx := (blkAt_mono hT h0).2 i (by simp; omega)
    simp only [List.getElem_map] at hx
    refine UD.specR_heapLoadI' (C := ctxH C H) hlfTy _ (pt + 1 + i) _ hx (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, hlfParams, ctxEnv, elemE]; exact elemE_addr C pt i (by omega)) ?_
    rw [List.drop_eq_getElem_cons hin]
    simp only [holesFrom, bind_assoc]
    refine ILP.specR_internFVarI ra (ctxOK_H hok H) hc.fv hlfV (vv hlfTy) (.op .add [vv hlfHi, vv hlfI]) tys[i]
      (hi + i) (by omega) (by decide) (by simp +decide [sev, Env.get_cons])
      (by simp +decide [sev, Env.get_cons, Env.get, hlfParams, ctxEnv]; exact BitVec.ofNat_add_ofNat _ _) (fun v s1 => ?_)
    refine specR_appendI hok hc.app H hlfAcc2 (vv hlfAcc) (vv hlfV) (acc.map Enc.idxW) (Enc.idxW v) pa hA
      (by decide) (by simp +decide [sev, Env.get_cons, Env.get, hlfParams, ctxEnv]) (by simp +decide [sev, Env.get_cons])
      (fun H2 pa2 hp2 hb2 => ?_)
    refine specR_congr (m' := (holesFrom hi (i + 1) (tys.drop (i + 1)) >>= fun r => pure ((acc ++ [v]) ++ r)) >>=
      fun r => pure r) (by simp only [bind_assoc, pure_bind, bind_pure, List.append_assoc, List.singleton_append]) ?_
    refine specR_callNIH (C := ctxH C H2) hlfR fHlf hlfParams
      [vv hlfGt, .op .add [vv hlfI, .const 1], vv hlfAcc2, vv hlfHi] hlfBody
      [cellA C pt, BitVec.ofNat 64 (i + 1), cellA C pa2, BitVec.ofNat 64 hi]
      (by decide) rfl (by decide) hc.hlf
      ⟨by simp +decide [sev, Env.get_cons, Env.get, hlfParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, hlfParams, ctxEnv]; exact word_add1_eq i,
        by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons, Env.get, hlfParams, ctxEnv], trivial⟩
      (PostA (ctxH C H2)) (fun a w _ H' => ∃ o, w = cellA C o ∧ BlkAt H' o (a.map Enc.idxW))
      (fun a w s' st ⟨H', o, hp', hw, hb', hsr⟩ => ⟨H', hp', ⟨o, hw, hb'⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu hlfParams _ rfl hlk)
        (ih (i + 1) H2 s1 (acc ++ [v]) pa2 (by omega) (by omega) (h0.trans hp2) (by simpa using hb2)))
      (fun r w s3 H3 hp3 ⟨o3, hw3, hb3⟩ => ?_)
    subst hw3
    exact specR_returnI _ (cellA C o3) (by simp [sev, Env.get_cons])
      (fun t ht => ⟨H3, o3, hp2.trans hp3, rfl, hb3, sr_of_eq ht.sr rfl rfl rfl rfl⟩)


theorem ptrsRep_of_pRep {C : Ctx} {H : List (BitVec 64)} {o : Nat} {xs : List NIdx}
    (h : PRep C H o (fun H' o' n => NameRep C H' o' n) xs) : PtrsRep C H o (NameRep C H) xs := by
  obtain ⟨os, hl, hb, hr⟩ := h
  refine ⟨by simpa [hl] using hb.1, fun i hi => ⟨os[i]'(by omega), ?_, hr i hi (by omega)⟩⟩
  have := hb.2 i (by simp; omega)
  simpa using this

/-- A members-shaped block of names. -/
def PostNamB (C : Ctx) (xs : List NIdx) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H' o, C.H <+: H' ∧ w = cellA C o ∧ PtrsRep C H' o (NameRep C H') xs ∧ SR (ctxH C H') s' st

theorem postNamB_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostNamB C a w s' st → PostNamB C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', o, hp, hw, h1, hs⟩ => ⟨H', o, hp, hw, h1, sr_of_eq hs rfl rfl rfl rfl⟩

theorem nam_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ namLocals → (ctxEnv C ++ namParams.zip vals).get x = none :=
  Knot.params_none C namLocals namParams vals (by decide) (by decide)

set_option maxHeartbeats 8000000 in
/-- **`namesAsMembers`** from name `i`. -/
theorem nam_spec (C : Ctx) (hok : CtxOK C) (hc : NFRCodes C) (names : List NIdx) (pn : Nat) (H0 : List (BitVec 64))
    (hN : BlkAt H0 pn (names.map Enc.idxW)) :
    ∀ f i (H : List (BitVec 64)) (s : AState) (acc : List NIdx) (pa : Nat), names.length - i = f →
      i ≤ names.length → H0 <+: H → PRep C H pa (fun H' o' n => NameRep C H' o' n) acc →
      SpecR (σ := σ) (Pre (ctxH C H) s (namParams.zip [cellA C pn, BitVec.ofNat 64 i, cellA C pa])) (namBody C) s
        (pure (acc ++ names.drop i)) (PostNamB (ctxH C H)) := by
  intro f
  induction f with
  | zero =>
    intro i H s acc pa hf hil h0 hA
    have hin : i = names.length := by omega
    subst hin
    refine specR_prologue (postNamB_locals _) (nam_none _ _) ?_
    have hnl := blkAt_len_le (blkAt_mono hN h0)
    simp only [List.length_map] at hnl
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hcap := hok.heapCap
    refine UD.specR_heapLoadI' (C := ctxH C H) namL (vv namGn) pn _ (blkAt_mono hN h0).1 (by decide)
      (by simp +decide [sev, Env.get, namParams, ctxEnv]; rfl) ?_
    have hlw := nd_lt_iff names.length names.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, namParams, ctxEnv,
      Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw]) (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_length, List.append_nil]
    exact specR_returnI _ (cellA C pa) (by simp +decide [sev, Env.get_cons, Env.get, namParams, ctxEnv])
      (fun t ht => ⟨H, pa, List.prefix_refl _, rfl, ptrsRep_of_pRep hA, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro i H s acc pa hf hil h0 hA
    have hin : i < names.length := by omega
    refine specR_prologue (postNamB_locals _) (nam_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hcap := hok.heapCap
    have hnl := blkAt_len_le (blkAt_mono hN h0)
    simp only [List.length_map] at hnl
    refine UD.specR_heapLoadI' (C := ctxH C H) namL (vv namGn) pn _ (blkAt_mono hN h0).1 (by decide)
      (by simp +decide [sev, Env.get, namParams, ctxEnv]; rfl) ?_
    have hlw := nd_lt_iff i names.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Env.get, namParams, ctxEnv,
      Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hin]) (fun _ => ?_) (fun h => absurd h (by decide))
    have hx := (blkAt_mono hN h0).2 i (by simp; omega)
    simp only [List.getElem_map] at hx
    refine UD.specR_heapLoadI' (C := ctxH C H) namC _ (pn + 1 + i) _ hx (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, namParams, ctxEnv, elemE]; exact elemE_addr C pn i (by omega)) ?_
    refine specR_alloc1I (ctxOK_H hok H) namOc (vv namC) (Enc.idxW names[i]) (by decide)
      (fun _ => by simp +decide [sev, Env.get_cons]) (fun H1 ws1 hp1 hws1 => ?_)
    have g1 : ((H1 ++ ws1).set H1.length (Enc.idxW names[i]))[H1.length]? = some (Enc.idxW names[i]) := by
      simp [List.getElem?_set, hws1]
    have h1 := img1_prefix H1 ws1 (Enc.idxW names[i]) hws1
    have hp1' : H <+: _ := (hp1 : H <+: H1).trans h1
    refine specR_alloc1I (ctxOK_H hok _) namOt (vv namOc) (cellA C H1.length) (by decide)
      (fun _ => by simp +decide [sev, Env.get_cons]; rfl) (fun H2 ws2 hp2 hws2 => ?_)
    have g2 : ((H2 ++ ws2).set H2.length (cellA C H1.length))[H2.length]? = some (cellA C H1.length) := by
      simp [List.getElem?_set, hws2]
    have h2 := img1_prefix H2 ws2 (cellA C H1.length) hws2
    have hp2' : _ <+: _ := (hp2 : _ <+: H2).trans h2
    have hnr : NameRep C ((H2 ++ ws2).set H2.length (cellA C H1.length)) H2.length names[i] :=
      ⟨H1.length, g2, get_prefix g1 hp2'⟩
    obtain ⟨os2, hl2, hb2, hr2⟩ := pRep_mono (hp1'.trans hp2') (fun _ _ h => nameRep_mono (hp1'.trans hp2') h) hA
    refine specR_appendI hok hc.app _ namAcc2 (vv namAcc) (vv namOt) (os2.map (cellA C)) (cellA C H2.length) pa hb2
      (by decide) (by simp +decide [sev, Env.get_cons, Env.get, namParams, ctxEnv]) (by simp +decide [sev, Env.get_cons]; rfl)
      (fun H3 pa2 hp3 hb3 => ?_)
    have hA3 : PRep C H3 pa2 (fun H' o' n => NameRep C H' o' n) (acc ++ [names[i]]) :=
      pRep_snoc os2 hl2 (fun j hj ho => nameRep_mono hp3 (hr2 j hj ho)) (nameRep_mono hp3 hnr) hb3
    refine specR_congr (m' := pure ((acc ++ [names[i]]) ++ names.drop (i + 1)) >>= fun r => pure r)
      (by rw [List.drop_eq_getElem_cons hin, bind_pure, List.append_assoc]; rfl) ?_
    refine specR_callNIH (C := ctxH C H3) namR fNam namParams
      [vv namGn, .op .add [vv namI, .const 1], vv namAcc2] (namBody C)
      [cellA C pn, BitVec.ofNat 64 (i + 1), cellA C pa2]
      (by decide) rfl (by decide) hc.nam
      ⟨by simp +decide [sev, Env.get_cons, Env.get, namParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, namParams, ctxEnv]; exact word_add1_eq i,
        by simp +decide [sev, Env.get_cons], trivial⟩
      (PostNamB (ctxH C H3)) (fun r w _ H' => ∃ o, w = cellA C o ∧ PtrsRep C H' o (NameRep C H') r)
      (fun r w s' st ⟨H', o, hp', hw, hr, hsr⟩ => ⟨H', hp', ⟨o, hw, hr⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu namParams _ rfl hlk)
        (ih (i + 1) H3 s _ pa2 (by omega) (by omega) (((h0.trans hp1').trans hp2').trans hp3) hA3))
      (fun r w s4 H4 hp4 ⟨o4, hw4, hr4⟩ => ?_)
    subst hw4
    exact specR_returnI _ _ (by simp [sev, Env.get_cons]; rfl) (fun t ht => ⟨H4, o4,
      ((hp1'.trans hp2').trans hp3).trans hp4, rfl, hr4, sr_of_eq ht.sr rfl rfl rfl rfl⟩)


/-- A constructor pair block. -/
def PostCtors (C : Ctx) (cs : List (IConstantVal × Nat)) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H' o, C.H <+: H' ∧ w = cellA C o ∧ CtorsRep C H' o cs ∧ SR (ctxH C H') s' st

theorem postCtors_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostCtors C a w s' st → PostCtors C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', o, hp, hw, h1, hs⟩ => ⟨H', o, hp, hw, h1, sr_of_eq hs rfl rfl rfl rfl⟩

theorem rcv_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ rcvLocals → (ctxEnv C ++ rcvParams.zip vals).get x = none :=
  Knot.params_none C rcvLocals rcvParams vals (by decide) (by decide)

set_option maxHeartbeats 8000000 in
/-- **`recsToCtors`** from entry `i`: `cs[i:]` as a pair block. -/
theorem rcv_spec (C : Ctx) (hok : CtxOK C) (hc : NFRCodes C) (cs : List (IConstantVal × Nat)) (pc : Nat)
    (H0 : List (BitVec 64)) (hC : PRep C H0 pc (CtorRec C) cs) :
    ∀ f i (H : List (BitVec 64)) (s : AState), cs.length - i = f → i ≤ cs.length → H0 <+: H →
      SpecR (σ := σ) (Pre (ctxH C H) s (rcvParams.zip [cellA C pc, BitVec.ofNat 64 i])) (rcvBody C) s
        (pure (cs.drop i)) (PostCtors (ctxH C H)) := by
  obtain ⟨os, hol, hob, hor⟩ := hC
  intro f
  induction f with
  | zero =>
    intro i H s hf hil h0
    have hin : i = cs.length := by omega
    subst hin
    refine specR_prologue (postCtors_locals _) (rcv_none _ _) ?_
    have hnl := blkAt_len_le (blkAt_mono hob h0)
    simp only [List.length_map] at hnl
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hcap := hok.heapCap
    refine UD.specR_heapLoadI' (C := ctxH C H) rcvL (vv rcvCs) pc _ (blkAt_mono hob h0).1 (by decide)
      (by simp +decide [sev, Env.get, rcvParams, ctxEnv]; rfl) ?_
    have hlw := nd_lt_iff cs.length cs.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, rcvParams, ctxEnv, hol,
      Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw]) (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_length]
    refine specR_alloc1I (ctxOK_H hok H) rcvR (.const 0) 0 (by decide) (fun _ => rfl) (fun H1 ws hp1 hws => ?_)
    have g0 : ((H1 ++ ws).set H1.length 0)[H1.length]? = some 0 := by simp [List.getElem?_set, hws]
    have h1 := img1_prefix H1 ws 0 hws
    exact specR_returnI _ (cellA C H1.length) (by simp [sev, Env.get_cons]; rfl)
      (fun t ht => ⟨_, H1.length, (hp1 : H <+: H1).trans h1, rfl, ⟨by simpa using g0, fun i hi => by simp at hi⟩,
        sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro i H s hf hil h0
    have hin : i < cs.length := by omega
    refine specR_prologue (postCtors_locals _) (rcv_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hcap := hok.heapCap
    have hnl := blkAt_len_le (blkAt_mono hob h0)
    simp only [List.length_map] at hnl
    refine UD.specR_heapLoadI' (C := ctxH C H) rcvL (vv rcvCs) pc _ (blkAt_mono hob h0).1 (by decide)
      (by simp +decide [sev, Env.get, rcvParams, ctxEnv]; rfl) ?_
    have hlw := nd_lt_iff i cs.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Env.get, rcvParams, ctxEnv, hol,
      Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hin]) (fun _ => ?_) (fun h => absurd h (by decide))
    rw [List.drop_eq_getElem_cons hin]
    refine specR_congr (m' := pure (cs.drop (i + 1)) >>= fun r => pure (cs[i] :: r)) (by simp) ?_
    refine specR_callNIH (C := ctxH C H) rcvRest fRcv rcvParams [vv rcvCs, .op .add [vv rcvI, .const 1]] (rcvBody C)
      [cellA C pc, BitVec.ofNat 64 (i + 1)] (by decide) rfl (by decide) hc.rcv
      ⟨by simp +decide [sev, Env.get_cons, Env.get, rcvParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, rcvParams, ctxEnv]; exact word_add1_eq i, trivial⟩
      (PostCtors (ctxH C H)) (fun r w _ H' => ∃ o, w = cellA C o ∧ CtorsRep C H' o r)
      (fun r w s' st ⟨H', o, hp', hw, hr, hsr⟩ => ⟨H', hp', ⟨o, hw, hr⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu rcvParams _ rfl hlk)
        (ih (i + 1) H s (by omega) (by omega) h0))
      (fun r w s1 H1 hp1 ⟨o1, hw1, hr1⟩ => ?_)
    subst hw1
    have hp1' : H <+: H1 := hp1
    have hx := (blkAt_mono hob (h0.trans hp1')).2 i (by simp; omega)
    simp only [List.getElem_map] at hx
    obtain ⟨oc, hoc, hcv, hnf⟩ := hor i hin (by omega)
    have hp01 := h0.trans hp1'
    refine UD.specR_heapLoadI' (C := ctxH C H1) rcvRc _ (pc + 1 + i) _ hx (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, rcvParams, ctxEnv, elemE]; exact elemE_addr C pc i (by omega)) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H1) rcvCv (vv rcvRc) os[i] _ (get_prefix hoc hp01) (by decide)
      (by simp +decide [sev, Env.get_cons]; rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H1) rcvNf _ (os[i] + 1) _ (get_prefix hnf.1 hp01) (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C os[i]) ?_
    have hpb := ctorsRep_pairBlk hr1
    refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => pure (cs[i] :: r)) (by simp) ?_
    refine specR_callNIH (C := ctxH C H1) rcvR fPrependPair pprParams [vv rcvCv, vv rcvNf, vv rcvRest] (pprBody C)
      [cellA C oc, BitVec.ofNat 64 cs[i].2, cellA C o1] (by decide) rfl (by decide) hc.ppr
      ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], trivial⟩
      (PostPPR (ctxH C H1) r.length (cellA C oc :: BitVec.ofNat 64 cs[i].2 :: pairWords H1 o1 r.length))
      (fun _ w _ H' => ∃ o, w = cellA C o ∧ PairBlk H' o (r.length + 1)
        (cellA C oc :: BitVec.ofNat 64 cs[i].2 :: pairWords H1 o1 r.length))
      (fun _ w s' st ⟨H', o, hp', hw, hb, hsr⟩ => ⟨H', hp', ⟨o, hw, hb⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu pprParams _ rfl hlk)
        (ppr_spec C hok _ _ o1 r.length _ H1 hpb s1))
      (fun _ w s2 H2 hp2 ⟨o2, hw2, hb2⟩ => ?_)
    subst hw2
    exact specR_returnI _ _ (by simp [sev, Env.get_cons]; rfl) (fun t ht => ⟨H2, o2, hp1'.trans hp2, rfl,
      ctorsRep_cons hr1 hp2 hb2 (cvRep_mono (hp01.trans hp2) hcv) hnf.2, sr_of_eq ht.sr rfl rfl rfl rfl⟩)


theorem img5_get (H2 ws : List (BitVec 64)) (w0 w1 w2 w3 w4 : BitVec 64) (h : ws.length = 5) :
    (ExBP.img5 H2 ws w0 w1 w2 w3 w4)[H2.length]? = some w0 ∧
    (ExBP.img5 H2 ws w0 w1 w2 w3 w4)[H2.length + 1]? = some w1 ∧
    (ExBP.img5 H2 ws w0 w1 w2 w3 w4)[H2.length + 2]? = some w2 ∧
    (ExBP.img5 H2 ws w0 w1 w2 w3 w4)[H2.length + 3]? = some w3 ∧
    (ExBP.img5 H2 ws w0 w1 w2 w3 w4)[H2.length + 4]? = some w4 := by
  have hl : (H2 ++ ws).length = H2.length + 5 := by simp [h]
  simp only [ExBP.img5]
  simp only [List.set_append_right _ _ (Nat.le_refl _), List.set_append_right _ _ (Nat.le_add_right _ _)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [List.getElem?_append_right (by omega)] <;> simp [List.getElem?_set, h]

/-- The frames' hole records of `grp` at the key `(us, ds)` and base `hi`. -/
def framesOf (us : LsIdx) (ds : List EIdx) (hi : Nat) (grp : List (NIdx × EIdx)) : AM (List NestHole) :=
  grp.mapM fun (c, ty) => do
    let (bs, _) ← piBinders coreWalkFuel ty
    pure ({ key := ⟨c, us, ds⟩, base := hi, nIdx := bs.length } : NestHole)

theorem fro_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ froLocals → (ctxEnv C ++ froParams.zip vals).get x = none :=
  Knot.params_none C froLocals froParams vals (by decide) (by decide)

/-- Hole records, the heap extended. -/
def PostHoles (C : Ctx) (r : List NestHole) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H' o, C.H <+: H' ∧ w = cellA C o ∧ PRep C H' o (HoleRep C) r ∧
    (∀ k (hk : k < r.length), r[k].key.ds.length < 2 ^ 56 ∧ r[k].nIdx < 2 ^ 62) ∧ SR (ctxH C H') s' st

theorem postHoles_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostHoles C a w s' st → PostHoles C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', o, hp, hw, h1, h2, hs⟩ => ⟨H', o, hp, hw, h1, h2, sr_of_eq hs rfl rfl rfl rfl⟩

set_option maxHeartbeats 8000000 in
/-- **`nestFramesOf`** from entry `i`: `acc ++ framesOf us ds hi grp[i:]`. -/
theorem fro_spec (C : Ctx) (hok : CtxOK C) (hc : NFRCodes C) (us : LsIdx) (ds : List EIdx) (hi : Nat)
    (hhi : hi < 2 ^ 63) (grp : List (NIdx × EIdx)) (gn gt pd : Nat) (H0 : List (BitVec 64))
    (hgn : BlkAt H0 gn (grp.map (fun p => Enc.idxW p.1))) (hgt : BlkAt H0 gt (grp.map (fun p => Enc.idxW p.2)))
    (hD : BlkAt H0 pd (ds.map Enc.idxW)) (hdl : ds.length < 2 ^ 56) :
    ∀ f i (H : List (BitVec 64)) (s : AState) (acc : List NestHole) (pa : Nat), grp.length - i = f →
      i ≤ grp.length → H0 <+: H → PRep C H pa (HoleRep C) acc →
      (∀ k (hk : k < acc.length), acc[k].key.ds.length < 2 ^ 56 ∧ acc[k].nIdx < 2 ^ 62) →
      SpecR (σ := σ) (Pre (ctxH C H) s (froParams.zip [cellA C gn, cellA C gt, BitVec.ofNat 64 i, cellA C pa,
        Enc.idxW us, cellA C pd, BitVec.ofNat 64 hi])) (froBody C) s
        (framesOf us ds hi (grp.drop i) >>= fun r => pure (acc ++ r)) (PostHoles (ctxH C H)) := by
  intro f
  induction f with
  | zero =>
    intro i H s acc pa hf hil h0 hA hAb
    have hin : i = grp.length := by omega
    subst hin
    refine specR_prologue (postHoles_locals _) (fro_none _ _) ?_
    have hnl := blkAt_len_le (blkAt_mono hgn h0)
    simp only [List.length_map] at hnl
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hcap := hok.heapCap
    refine UD.specR_heapLoadI' (C := ctxH C H) froL (vv froGn) gn _ (blkAt_mono hgn h0).1 (by decide)
      (by simp +decide [sev, Env.get, froParams, ctxEnv]; rfl) ?_
    have hlw := nd_lt_iff grp.length grp.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, froParams, ctxEnv,
      Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw]) (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_length]
    simp only [framesOf, List.mapM_nil, pure_bind, List.append_nil]
    exact specR_returnI _ (cellA C pa) (by simp +decide [sev, Env.get_cons, Env.get, froParams, ctxEnv])
      (fun t ht => ⟨H, pa, List.prefix_refl _, rfl, hA, hAb, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro i H s acc pa hf hil h0 hA hAb
    have hin : i < grp.length := by omega
    refine specR_prologue (postHoles_locals _) (fro_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hcap := hok.heapCap
    have hnl := blkAt_len_le (blkAt_mono hgn h0)
    simp only [List.length_map] at hnl
    refine UD.specR_heapLoadI' (C := ctxH C H) froL (vv froGn) gn _ (blkAt_mono hgn h0).1 (by decide)
      (by simp +decide [sev, Env.get, froParams, ctxEnv]; rfl) ?_
    have hlw := nd_lt_iff i grp.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Env.get, froParams, ctxEnv,
      Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hin]) (fun _ => ?_) (fun h => absurd h (by decide))
    have hx := (blkAt_mono hgn h0).2 i (by simp; omega)
    simp only [List.getElem_map] at hx
    refine UD.specR_heapLoadI' (C := ctxH C H) froC _ (gn + 1 + i) _ hx (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, froParams, ctxEnv, elemE]; exact elemE_addr C gn i (by omega)) ?_
    have hy := (blkAt_mono hgt h0).2 i (by simp; omega)
    simp only [List.getElem_map] at hy
    have htl := blkAt_len_le (blkAt_mono hgt h0)
    simp only [List.length_map] at htl
    refine UD.specR_heapLoadI' (C := ctxH C H) froTy _ (gt + 1 + i) _ hy (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, froParams, ctxEnv, elemE]; exact elemE_addr C gt i (by omega)) ?_
    rw [List.drop_eq_getElem_cons hin]
    simp only [framesOf, List.mapM_cons, bind_assoc]
    refine specR_callNIH (C := ctxH C H) froPb fPbb [pFu, pH] [.const (BitVec.ofNat 64 coreWalkFuel), vv froTy]
      (pbbBody C) [BitVec.ofNat 64 coreWalkFuel, Enc.idxW grp[i].2] (by decide) rfl (by decide) hc.pbb
      ⟨rfl, by simp +decide [sev, Env.get_cons], trivial⟩
      (PostPBB (ctxH C H) coreWalkFuel)
      (fun a w _ H' => a.1.length < coreWalkFuel ∧ ∃ ob od, w = cellA C ob ∧ H'[ob]? = some (cellA C od) ∧
        BlkAt H' od (a.1.map Enc.idxW))
      (fun a w s' st ⟨H', hp', hsr, hl, ob, od, hw, h1, h2, _⟩ => ⟨H', hp', ⟨hl, ob, od, hw, h1, h2⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [pFu, pH] _ rfl hlk)
        (pbb_spec C hok hc.pbb hc.pp coreWalkFuel coreWalkFuel_lt63 H s grp[i].2))
      (fun a w s1 H1 hp1 ⟨hal, ob, od, hw, h1, h2⟩ => ?_)
    subst hw
    have hp1' : H <+: H1 := hp1
    obtain ⟨bs, rest⟩ := a
    simp only at hal h2 ⊢
    refine UD.specR_heapLoadI' (C := ctxH C H1) froBs (vv froPb) ob _ h1 (by decide)
      (by simp +decide [sev, Env.get_cons]; rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H1) froNb (vv froBs) od _ h2.1 (by decide)
      (by simp +decide [sev, Env.get_cons]; rfl) ?_
    have hcw : coreWalkFuel < 2 ^ 63 := coreWalkFuel_lt63
    refine ExBP.specR_alloc5I (ctxOK_H hok H1) froHr (vv froC) (vv froUs) (vv froDs) (vv froHi) (vv froNb)
      (Enc.idxW grp[i].1) (Enc.idxW us) (cellA C pd) (BitVec.ofNat 64 hi) (BitVec.ofNat 64 bs.length) (by decide)
      (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => by simp +decide [sev, Env.get_cons, Env.get, froParams, ctxEnv])
      (fun _ => by simp +decide [sev, Env.get_cons, Env.get, froParams, ctxEnv])
      (fun _ => by simp +decide [sev, Env.get_cons, Env.get, froParams, ctxEnv])
      (fun _ => by simp +decide [sev, Env.get_cons, List.length_map]) (fun H2 ws hp2 hws => ?_)
    obtain ⟨g0, g1, g2, g3, g4⟩ := img5_get H2 ws (Enc.idxW grp[i].1) (Enc.idxW us) (cellA C pd)
      (BitVec.ofNat 64 hi) (BitVec.ofNat 64 bs.length) hws
    have hp2' : H1 <+: _ := (hp2 : H1 <+: H2).trans (ExBP.img5_prefix H2 ws (Enc.idxW grp[i].1) (Enc.idxW us) (cellA C pd)
      (BitVec.ofNat 64 hi) (BitVec.ofNat 64 bs.length) hws)
    have hp02 : H <+: _ := hp1'.trans hp2'
    have hhr : HoleRep C _ H2.length ({ key := ⟨grp[i].1, us, ds⟩, base := hi, nIdx := bs.length } : NestHole) :=
      ⟨⟨g0, g1, pd, g2, blkAt_mono hD (h0.trans hp02)⟩, ⟨g3, hhi⟩, ⟨g4, Nat.lt_trans hal hcw⟩⟩
    obtain ⟨os2, hl2, hb2, hr2⟩ := pRep_mono hp02 (fun _ _ h => holeRep_mono hp02 h) hA
    refine specR_appendI hok hc.app _ froAcc2 (vv froAcc) (vv froHr) (os2.map (cellA C)) (cellA C H2.length) pa hb2
      (by decide) (by simp +decide [sev, Env.get_cons, Env.get, froParams, ctxEnv]) (by simp +decide [sev, Env.get_cons]; rfl)
      (fun H3 pa2 hp3 hb3 => ?_)
    have hA3 := pRep_snoc os2 hl2 (fun j hj ho => holeRep_mono hp3 (hr2 j hj ho)) (holeRep_mono hp3 hhr) hb3
    refine specR_congr (m' := (framesOf us ds hi (grp.drop (i + 1)) >>= fun r => pure
      ((acc ++ [({ key := ⟨grp[i].1, us, ds⟩, base := hi, nIdx := bs.length } : NestHole)]) ++ r)) >>= fun r => pure r)
      (by simp only [framesOf, bind_assoc, pure_bind, bind_pure, List.append_assoc, List.singleton_append]) ?_
    refine specR_callNIH (C := ctxH C H3) froR fFro froParams
      [vv froGn, vv froGt, .op .add [vv froI, .const 1], vv froAcc2, vv froUs, vv froDs, vv froHi] (froBody C)
      [cellA C gn, cellA C gt, BitVec.ofNat 64 (i + 1), cellA C pa2, Enc.idxW us, cellA C pd, BitVec.ofNat 64 hi]
      (by decide) rfl (by decide) hc.fro
      ⟨by simp +decide [sev, Env.get_cons, Env.get, froParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, froParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, froParams, ctxEnv]; exact word_add1_eq i,
        by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons, Env.get, froParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, froParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, froParams, ctxEnv],
        trivial⟩
      (PostHoles (ctxH C H3)) (fun r w _ H' => ∃ o, w = cellA C o ∧ PRep C H' o (HoleRep C) r ∧
        ∀ k (hk : k < r.length), r[k].key.ds.length < 2 ^ 56 ∧ r[k].nIdx < 2 ^ 62)
      (fun r w s' st ⟨H', o, hp', hw, hr, hb, hsr⟩ => ⟨H', hp', ⟨o, hw, hr, hb⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu froParams _ rfl hlk)
        (ih (i + 1) H3 s1 _ pa2 (by omega) (by omega) ((h0.trans hp02).trans hp3) hA3 (fun k hk => by
          by_cases hka : k < acc.length
          · rw [List.getElem_append_left hka]; exact hAb k hka
          · have hk1 : k = acc.length := by simp at hk; omega
            subst hk1; simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
            exact ⟨hdl, by have h4 : coreWalkFuel = 4000000000 := rfl; omega⟩)))
      (fun r w s4 H4 hp4 ⟨o4, hw4, hr4, hb4⟩ => ?_)
    subst hw4
    exact specR_returnI _ _ (by simp [sev, Env.get_cons]; rfl) (fun t ht => ⟨H4, o4, (hp02.trans hp3).trans hp4, rfl,
      hr4, hb4, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Ind
