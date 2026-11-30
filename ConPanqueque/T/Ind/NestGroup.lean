import ConPanqueque.T.Ind.NestFields
import ConPanqueque.T.Ind.NestInst

/-!
# Nested positivity: a container frame's group (GENERAL.md §17 step 5)

`nestAcceptGroup(names, i, n, us, ds, keys)`: the twin's `nestAcceptGroup us ds` over the group's names, a fresh keys
block (`PRep … NKRep`), each key `[c, us, ds]` added unless already cached.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

/-- `nestAcceptGroup` over the group's names, as lists. -/
def acceptL (us : LsIdx) (ds : List EIdx) : List NIdx → List NestKey → List NestKey
  | [], keys => keys
  | c :: cs, keys =>
    if keys.contains ⟨c, us, ds⟩ then acceptL us ds cs keys else acceptL us ds cs (keys ++ [⟨c, us, ds⟩])

theorem nestAcceptGroup_toList (us : LsIdx) (ds : List EIdx) :
    ∀ (grp : List (NIdx × EIdx)) (keys : Array NestKey),
      (nestAcceptGroup us ds grp keys).toList = acceptL us ds (grp.map (·.1)) keys.toList
  | [], keys => by simp [nestAcceptGroup, acceptL]
  | (c, _) :: grp, keys => by
    simp only [nestAcceptGroup, List.map_cons, acceptL, ← Array.contains_toList]
    split
    · exact nestAcceptGroup_toList us ds grp keys
    · rw [nestAcceptGroup_toList us ds grp (keys.push _), Array.toList_push]

def nagN := ofString "nag_n"
def nagI := ofString "nag_i"
def nagM := ofString "nag_m"
def nagUs := ofString "nag_us"
def nagD := ofString "nag_d"
def nagK := ofString "nag_k"
def nagC := ofString "nag_c"
def nagKn := ofString "nag_kn"
def nagE := ofString "nag_e"
def nagRk := ofString "nag_rk"
def nagK2 := ofString "nag_k2"
def nagR := ofString "nag_r"
def fNestAcceptGroup := ofString "nestAcceptGroup"

def nagParams : List MlS := [nagN, nagI, nagM, nagUs, nagD, nagK]
def nagLocals : List MlS := [nagC, nagKn, nagE, nagRk, nagK2, nagR]

def nagBody (C : Ctx) : ProgHOL 64 := prologue nagLocals
  (.ite (.cmp .lower (vv nagI) (vv nagM))
    (.seq (.assign .local nagC (.load .one (.op .add [vv nagN, .op .add [.panop .mul [vv nagI, .const 8], .const 8]])))
    (.seq (.assign .local nagKn (.load .one (vv nagK)))
    (.seq (.call (some (some (.local, nagE), none)) fKeyMem [vv nagK, .const 0, vv nagKn, vv nagC, vv nagUs, vv nagD])
    (.ite (.cmp .notEqual (vv nagE) (.const 0))
      (.seq (.call (some (some (.local, nagR), none)) fNestAcceptGroup
          [vv nagN, .op .add [vv nagI, .const 1], vv nagM, vv nagUs, vv nagD, vv nagK])
        (.return (vv nagR)))
      (alloc3 C nagRk (vv nagC) (vv nagUs) (vv nagD)
      (.seq (.call (some (some (.local, nagK2), none)) ExPre.fAppend [vv nagK, vv nagRk])
      (.seq (.call (some (some (.local, nagR), none)) fNestAcceptGroup
          [vv nagN, .op .add [vv nagI, .const 1], vv nagM, vv nagUs, vv nagD, vv nagK2])
        (.return (vv nagR)))))))))
    (.return (vv nagK)))

/-- The code `nestAcceptGroup` runs. -/
structure NAGCodes (C : Ctx) : Prop where
  self : C.code.lookup fNestAcceptGroup = some (nagParams.map (fun p => (p, ShapeHOL.one)), nagBody C, .one)
  km : KMCodes C
  app : C.code.lookup ExPre.fAppend = some (ExPre.appParams.map (fun p => (p, ShapeHOL.one)), ExPre.appBody C, .one)

section
variable {σ : Type}

theorem nag_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ nagLocals → (ctxEnv C ++ nagParams.zip vals).get x = none :=
  Knot.params_none C nagLocals nagParams vals (by decide) (by decide)

/-- A keys block. -/
def PostNAG (C : Ctx) (ks : List NestKey) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H' o, C.H <+: H' ∧ w = cellA C o ∧ PRep C H' o (NKRep C) ks ∧ SR (ctxH C H') s' st

theorem postNAG_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostNAG C a w s' st → PostNAG C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', o, hp, hw, h1, hs⟩ => ⟨H', o, hp, hw, h1, sr_of_eq hs rfl rfl rfl rfl⟩

set_option maxHeartbeats 8000000 in
/-- **`nestAcceptGroup`** from name `i`. -/
theorem nag_spec (C : Ctx) (hok : CtxOK C) (hc : NAGCodes C) (us : LsIdx) (ds : List EIdx) (names : List NIdx)
    (pn pd : Nat) (H0 : List (BitVec 64)) (hN : BlkAt H0 pn (names.map Enc.idxW)) (hD : BlkAt H0 pd (ds.map Enc.idxW)) :
    ∀ f i (H : List (BitVec 64)) (s : AState) (keys : List NestKey) (pk : Nat), names.length - i = f →
      i ≤ names.length → H0 <+: H → PRep C H pk (NKRep C) keys →
      SpecR (σ := σ) (Pre (ctxH C H) s (nagParams.zip [cellA C pn, BitVec.ofNat 64 i, BitVec.ofNat 64 names.length,
        Enc.idxW us, cellA C pd, cellA C pk])) (nagBody C) s (pure (acceptL us ds (names.drop i) keys))
        (PostNAG (ctxH C H)) := by
  intro f
  induction f with
  | zero =>
    intro i H s keys pk hf hi h0 hK
    have hin : i = names.length := by omega
    subst hin
    refine specR_prologue (postNAG_locals _) (nag_none _ _) ?_
    have hnl := blkAt_len_le (blkAt_mono hN h0)
    simp only [List.length_map] at hnl
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hlw := nd_lt_iff names.length names.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, nagParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_length, acceptL]
    exact specR_returnI _ (cellA C pk) (by simp +decide [sev, Env.get, nagParams, ctxEnv])
      (fun t ht => ⟨H, pk, List.prefix_refl _, rfl, hK, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro i H s keys pk hf hi h0 hK
    have hin : i < names.length := by omega
    refine specR_prologue (postNAG_locals _) (nag_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hnl := blkAt_len_le (blkAt_mono hN h0)
    simp only [List.length_map] at hnl
    have hlw := nd_lt_iff i names.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, nagParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hin])
      (fun _ => ?_) (fun h => absurd h (by decide))
    rw [List.drop_eq_getElem_cons hin, acceptL]
    have hx := (blkAt_mono hN h0).2 i (by simp; omega)
    simp only [List.getElem_map] at hx
    refine UD.specR_heapLoadI' (C := ctxH C H) nagC _ (pn + 1 + i) _ hx (by decide)
      (by simp +decide [sev, Env.get, nagParams, ctxEnv]; exact cellA_mulIdx C pn i (by omega)) ?_
    obtain ⟨os, hol, hob, hor⟩ := hK
    refine UD.specR_heapLoadI' (C := ctxH C H) nagKn (vv nagK) pk _ hob.1 (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, nagParams, ctxEnv]; rfl) ?_
    have hK' : PRep C H pk (NKRep C) keys := ⟨os, hol, hob, hor⟩
    refine specR_congr (m' := pure (keys.contains ⟨names[i], us, ds⟩) >>= fun e =>
      pure (if e then acceptL us ds (names.drop (i + 1)) keys
        else acceptL us ds (names.drop (i + 1)) (keys ++ [({ cname := names[i], lvls := us, ds := ds } : NestKey)]))) (by cases keys.contains ⟨names[i], us, ds⟩ <;> simp) ?_
    refine specR_callNIH (C := ctxH C H) nagE fKeyMem kmParams [vv nagK, .const 0, vv nagKn, vv nagC, vv nagUs, vv nagD]
      kmBody [cellA C pk, BitVec.ofNat 64 0, BitVec.ofNat 64 keys.length, Enc.idxW names[i], Enc.idxW us, cellA C pd]
      (by decide) rfl (by decide) hc.km.km
      ⟨by simp +decide [sev, Env.get_cons, Env.get, nagParams, ctxEnv], rfl,
        by simp +decide [sev, Env.get_cons, List.length_map, hol],
        by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons, Env.get, nagParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, nagParams, ctxEnv], trivial⟩
      (PostB (ctxH C H)) (fun r w _ _ => w = boolW r) (fun r w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu kmParams _ rfl hlk)
        (by
          have h := km_spec (σ := σ) C hok hc.km keys names[i] us ds pk pd H hK' (blkAt_mono hD h0) keys.length 0 H s
            (by omega) (by omega) (List.prefix_refl _)
          simp only [List.drop_zero] at h; exact h))
      (fun e w s1 H1 hp1 hw => ?_)
    subst hw
    have hp1' : H <+: H1 := hp1
    cases e
    · refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      simp only [Bool.false_eq_true, ite_false]
      refine specR_alloc3I (ctxOK_H hok H1) nagRk (vv nagC) (vv nagUs) (vv nagD)
        (Enc.idxW names[i]) (Enc.idxW us) (cellA C pd) (by decide)
        (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => by simp +decide [sev, Env.get_cons, Env.get, nagParams, ctxEnv])
        (fun _ => by simp +decide [sev, Env.get_cons, Env.get, nagParams, ctxEnv]) (fun H2 ws hp2 hws => ?_)
      obtain ⟨g0, g1, g2⟩ := img3_get H2 ws (Enc.idxW names[i]) (Enc.idxW us) (cellA C pd) hws
      have hp2' := (hp2 : H1 <+: H2).trans (img3_prefix H2 ws (Enc.idxW names[i]) (Enc.idxW us) (cellA C pd) hws)
      have hp02 : H <+: _ := hp1'.trans hp2'
      have hkr : NKRep C _ H2.length ⟨names[i], us, ds⟩ :=
        ⟨g0, g1, pd, g2, blkAt_mono hD (h0.trans hp02)⟩
      obtain ⟨os2, hl2, hb2, hr2⟩ := pRep_mono hp02 (fun _ _ h => nkRep_mono hp02 h) hK'
      refine specR_appendI hok hc.app _ nagK2 (vv nagK) (vv nagRk) (os2.map (cellA C)) (cellA C H2.length) pk hb2
        (by decide) (by simp +decide [sev, Env.get_cons, Env.get, nagParams, ctxEnv]) (by simp +decide [sev, Env.get_cons]; rfl)
        (fun H3 pk2 hp3 hb3 => ?_)
      have hK3 : PRep C H3 pk2 (NKRep C) (keys ++ [⟨names[i], us, ds⟩]) :=
        pRep_snoc os2 hl2 (fun j hj ho => nkRep_mono hp3 (hr2 j hj ho)) (nkRep_mono hp3 hkr) hb3
      refine specR_congr (m' := pure (acceptL us ds (names.drop (i + 1)) (keys ++ [({ cname := names[i], lvls := us, ds := ds } : NestKey)])) >>= fun r => pure r)
        (by simp) ?_
      refine specR_callNIH (C := ctxH C H3) nagR fNestAcceptGroup nagParams
        [vv nagN, .op .add [vv nagI, .const 1], vv nagM, vv nagUs, vv nagD, vv nagK2] (nagBody C)
        [cellA C pn, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 names.length, Enc.idxW us, cellA C pd, cellA C pk2]
        (by decide) rfl (by decide) hc.self
        ⟨by simp +decide [sev, Env.get_cons, Env.get, nagParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, nagParams, ctxEnv]; exact word_add1_eq i,
          by simp +decide [sev, Env.get_cons, Env.get, nagParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, nagParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, nagParams, ctxEnv], by simp +decide [sev, Env.get_cons], trivial⟩
        (PostNAG (ctxH C H3)) (fun r w _ H' => ∃ o, w = cellA C o ∧ PRep C H' o (NKRep C) r)
        (fun r w s' st ⟨H', o, hp', hw, hr, hsr⟩ => ⟨H', hp', ⟨o, hw, hr⟩, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu nagParams _ rfl hlk)
          (ih (i + 1) H3 s1 _ pk2 (by omega) (by omega) ((h0.trans hp02).trans hp3) hK3))
        (fun r w s4 H4 hp4 ⟨o4, hw4, hr4⟩ => ?_)
      subst hw4
      exact specR_returnI _ _ (by simp [sev, Env.get_cons]; rfl) (fun t ht => ⟨H4, o4, (hp02.trans hp3).trans hp4, rfl, hr4,
        sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    · refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      simp only [ite_true]
      refine specR_congr (m' := pure (acceptL us ds (names.drop (i + 1)) keys) >>= fun r => pure r) (by simp) ?_
      refine specR_callNIH (C := ctxH C H1) nagR fNestAcceptGroup nagParams
        [vv nagN, .op .add [vv nagI, .const 1], vv nagM, vv nagUs, vv nagD, vv nagK] (nagBody C)
        [cellA C pn, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 names.length, Enc.idxW us, cellA C pd, cellA C pk]
        (by decide) rfl (by decide) hc.self
        ⟨by simp +decide [sev, Env.get_cons, Env.get, nagParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, nagParams, ctxEnv]; exact word_add1_eq i,
          by simp +decide [sev, Env.get_cons, Env.get, nagParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, nagParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, nagParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, nagParams, ctxEnv],
          trivial⟩
        (PostNAG (ctxH C H1)) (fun r w _ H' => ∃ o, w = cellA C o ∧ PRep C H' o (NKRep C) r)
        (fun r w s' st ⟨H', o, hp', hw, hr, hsr⟩ => ⟨H', hp', ⟨o, hw, hr⟩, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu nagParams _ rfl hlk)
          (ih (i + 1) H1 s1 keys pk (by omega) (by omega) (h0.trans hp1')
            (pRep_mono hp1' (fun _ _ h => nkRep_mono hp1' h) hK')))
        (fun r w s4 H4 hp4 ⟨o4, hw4, hr4⟩ => ?_)
      subst hw4
      exact specR_returnI _ _ (by simp [sev, Env.get_cons]; rfl) (fun t ht => ⟨H4, o4, hp1'.trans hp4, rfl, hr4,
        sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Ind
