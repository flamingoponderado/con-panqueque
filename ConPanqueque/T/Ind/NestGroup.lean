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


/-! ## `nestFrameMates` -/

def nmmB := ofString "nm_b"
def nmmI := ofString "nm_i"
def nmmN := ofString "nm_n"
def nmmX := ofString "nm_x"
def nmmY := ofString "nm_y"
def nmmR := ofString "nm_r"
def fNameMem := ofString "nameMem"

def nmmParams : List MlS := [nmmB, nmmI, nmmN, nmmX]
def nmmLocals : List MlS := [nmmY, nmmR]

def nmmBody : ProgHOL 64 := prologue nmmLocals
  (.ite (.cmp .lower (vv nmmI) (vv nmmN))
    (.seq (.assign .local nmmY (.load .one (.op .add [vv nmmB, .op .add [.panop .mul [vv nmmI, .const 8], .const 8]])))
    (.ite (.cmp .equal (vv nmmY) (vv nmmX)) (.return (.const 1))
      (.seq (.call (some (some (.local, nmmR), none)) fNameMem [vv nmmB, .op .add [vv nmmI, .const 1], vv nmmN, vv nmmX])
        (.return (vv nmmR)))))
    (.return (.const 0)))

def fgS := ofString "fg_s"
def fgI := ofString "fg_i"
def fgN := ofString "fg_n"
def fgC := ofString "fg_c"
def fgO := ofString "fg_o"
def fgX := ofString "fg_x"
def fgOn := ofString "fg_on"
def fgM := ofString "fg_m"
def fgO2 := ofString "fg_o2"
def fgR := ofString "fg_r"
def fFrameMatesGo := ofString "frameMatesGo"

def fgParams : List MlS := [fgS, fgI, fgN, fgC, fgO]
def fgLocals : List MlS := [fgX, fgOn, fgM, fgO2, fgR]

def fgBody : ProgHOL 64 := prologue fgLocals
  (.ite (.cmp .lower (vv fgI) (vv fgN))
    (.seq (.assign .local fgX (.load .one (.op .add [vv fgS, .op .add [.panop .mul [vv fgI, .const 8], .const 8]])))
    (.ite (.cmp .equal (vv fgX) (vv fgC))
      (.seq (.call (some (some (.local, fgR), none)) fFrameMatesGo
          [vv fgS, .op .add [vv fgI, .const 1], vv fgN, vv fgC, vv fgO]) (.return (vv fgR)))
    (.seq (.assign .local fgOn (.load .one (vv fgO)))
    (.seq (.call (some (some (.local, fgM), none)) fNameMem [vv fgO, .const 0, vv fgOn, vv fgX])
    (.ite (.cmp .notEqual (vv fgM) (.const 0))
      (.seq (.call (some (some (.local, fgR), none)) fFrameMatesGo
          [vv fgS, .op .add [vv fgI, .const 1], vv fgN, vv fgC, vv fgO]) (.return (vv fgR)))
      (.seq (.call (some (some (.local, fgO2), none)) ExPre.fAppend [vv fgO, vv fgX])
      (.seq (.call (some (some (.local, fgR), none)) fFrameMatesGo
          [vv fgS, .op .add [vv fgI, .const 1], vv fgN, vv fgC, vv fgO2]) (.return (vv fgR)))))))))
    (.return (vv fgO)))

/-- The code the frame mates run. -/
structure FGCodes (C : Ctx) : Prop where
  nmm : C.code.lookup fNameMem = some (nmmParams.map (fun p => (p, ShapeHOL.one)), nmmBody, .one)
  fg : C.code.lookup fFrameMatesGo = some (fgParams.map (fun p => (p, ShapeHOL.one)), fgBody, .one)
  app : C.code.lookup ExPre.fAppend = some (ExPre.appParams.map (fun p => (p, ShapeHOL.one)), ExPre.appBody C, .one)

section
variable {σ : Type}

theorem nmm_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ nmmLocals → (ctxEnv C ++ nmmParams.zip vals).get x = none :=
  Knot.params_none C nmmLocals nmmParams vals (by decide) (by decide)

theorem fg_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ fgLocals → (ctxEnv C ++ fgParams.zip vals).get x = none :=
  Knot.params_none C fgLocals fgParams vals (by decide) (by decide)

/-- **`nameMem`** from position `i`. -/
theorem nmm_spec (C : Ctx) (hok : CtxOK C) (hc : FGCodes C) (xs : List NIdx) (x : NIdx) (pb : Nat)
    (H0 : List (BitVec 64)) (hB : BlkAt H0 pb (xs.map Enc.idxW)) :
    ∀ f i (H : List (BitVec 64)) (s : AState), xs.length - i = f → i ≤ xs.length → H0 <+: H →
      SpecR (σ := σ) (Pre (ctxH C H) s (nmmParams.zip [cellA C pb, BitVec.ofNat 64 i, BitVec.ofNat 64 xs.length,
        Enc.idxW x])) nmmBody s (pure ((xs.drop i).contains x)) (PostB (ctxH C H)) := by
  intro f
  induction f with
  | zero =>
    intro i H s hf hi h0
    have hin : i = xs.length := by omega
    subst hin
    refine specR_prologue (postB_locals _) (nmm_none _ _) ?_
    have hal := blkAt_len_le (blkAt_mono hB h0)
    simp only [List.length_map] at hal
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hlw := nd_lt_iff xs.length xs.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, nmmParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_length]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro i H s hf hi h0
    have hin : i < xs.length := by omega
    refine specR_prologue (postB_locals _) (nmm_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hal := blkAt_len_le (blkAt_mono hB h0)
    simp only [List.length_map] at hal
    have hlw := nd_lt_iff i xs.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, nmmParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hin])
      (fun _ => ?_) (fun h => absurd h (by decide))
    have hx := (blkAt_mono hB h0).2 i (by simp; omega)
    simp only [List.getElem_map] at hx
    refine UD.specR_heapLoadI' (C := ctxH C H) nmmY _ (pb + 1 + i) _ hx (by decide)
      (by simp +decide [sev, Env.get, nmmParams, ctxEnv]; exact cellA_mulIdx C pb i (by omega)) ?_
    rw [List.drop_eq_getElem_cons hin, List.contains_cons]
    by_cases he : xs[i] = x
    · refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Env.get, nmmParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, he])
        (fun _ => ?_) (fun h => absurd h (by decide))
      have hb : (x == xs[i]) = true := by simp [he]
      rw [hb, Bool.true_or]
      exact specR_returnI _ 1 rfl (fun t ht => ⟨H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    have hw : Enc.idxW xs[i] ≠ Enc.idxW x := fun e => he (Enc.idxW_inj e)
    refine specR_ifI _ 0 (by
        simp +decide [sev, Env.get_cons, Env.get, nmmParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
        exact hw) (fun h => absurd rfl h) (fun _ => ?_)
    have hb : (x == xs[i]) = false := by simp; exact fun e => he e.symm
    rw [hb, Bool.false_or]
    refine specR_congr (m' := pure ((xs.drop (i + 1)).contains x) >>= fun r => pure r) (by simp) ?_
    refine specR_callNIH (C := ctxH C H) nmmR fNameMem nmmParams [vv nmmB, .op .add [vv nmmI, .const 1], vv nmmN, vv nmmX]
      nmmBody [cellA C pb, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 xs.length, Enc.idxW x] (by decide) rfl (by decide) hc.nmm
      ⟨by simp +decide [sev, Env.get_cons, Env.get, nmmParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, nmmParams, ctxEnv]; exact word_add1_eq i,
        by simp +decide [sev, Env.get_cons, Env.get, nmmParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, nmmParams, ctxEnv],
        trivial⟩
      (PostB (ctxH C H)) (fun r w _ _ => w = boolW r) (fun r w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu nmmParams _ rfl hlk) (ih (i + 1) H s (by omega) (by omega) h0))
      (fun r w s3 H3 hp3 hw => ?_)
    subst hw
    exact specR_returnI _ _ (by simp [Env.get]) (fun t ht => ⟨H3, hp3, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

/-- A names block. -/
def PostNmB (C : Ctx) (ns : List NIdx) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H' o, C.H <+: H' ∧ w = cellA C o ∧ BlkAt H' o (ns.map Enc.idxW) ∧ SR (ctxH C H') s' st

theorem postNmB_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostNmB C a w s' st → PostNmB C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', o, hp, hw, h1, hs⟩ => ⟨H', o, hp, hw, h1, sr_of_eq hs rfl rfl rfl rfl⟩

set_option maxHeartbeats 8000000 in
/-- **`frameMatesGo`** from position `i`, the accumulator `out` a block. -/
theorem fg_spec (C : Ctx) (hok : CtxOK C) (hc : FGCodes C) (c : NIdx) (xs : List NIdx) (ps : Nat)
    (H0 : List (BitVec 64)) (hS : BlkAt H0 ps (xs.map Enc.idxW)) :
    ∀ f i (H : List (BitVec 64)) (s : AState) (out : List NIdx) (po : Nat), xs.length - i = f → i ≤ xs.length →
      H0 <+: H → BlkAt H po (out.map Enc.idxW) →
      SpecR (σ := σ) (Pre (ctxH C H) s (fgParams.zip [cellA C ps, BitVec.ofNat 64 i, BitVec.ofNat 64 xs.length,
        Enc.idxW c, cellA C po])) fgBody s (pure (nestFrameMates.go c (xs.drop i) out)) (PostNmB (ctxH C H)) := by
  intro f
  induction f with
  | zero =>
    intro i H s out po hf hi h0 hO
    have hin : i = xs.length := by omega
    subst hin
    refine specR_prologue (postNmB_locals _) (fg_none _ _) ?_
    have hal := blkAt_len_le (blkAt_mono hS h0)
    simp only [List.length_map] at hal
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hlw := nd_lt_iff xs.length xs.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, fgParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_length, nestFrameMates.go]
    exact specR_returnI _ (cellA C po) (by simp +decide [sev, Env.get, fgParams, ctxEnv])
      (fun t ht => ⟨H, po, List.prefix_refl _, rfl, hO, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro i H s out po hf hi h0 hO
    have hin : i < xs.length := by omega
    refine specR_prologue (postNmB_locals _) (fg_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hal := blkAt_len_le (blkAt_mono hS h0)
    have hol := blkAt_len_le hO
    simp only [List.length_map] at hal hol
    have hlw := nd_lt_iff i xs.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, fgParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hin])
      (fun _ => ?_) (fun h => absurd h (by decide))
    have hx := (blkAt_mono hS h0).2 i (by simp; omega)
    simp only [List.getElem_map] at hx
    refine UD.specR_heapLoadI' (C := ctxH C H) fgX _ (ps + 1 + i) _ hx (by decide)
      (by simp +decide [sev, Env.get, fgParams, ctxEnv]; exact cellA_mulIdx C ps i (by omega)) ?_
    rw [List.drop_eq_getElem_cons hin, nestFrameMates.go]
    by_cases hc0 : xs[i] = c
    · refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Env.get, fgParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hc0])
        (fun _ => ?_) (fun h => absurd h (by decide))
      have hb : (xs[i] == c || out.contains xs[i]) = true := by simp [hc0]
      rw [if_pos hb]
      refine specR_congr (m' := pure (nestFrameMates.go c (xs.drop (i + 1)) out) >>= fun r => pure r) (by simp) ?_
      refine specR_callNIH (C := ctxH C H) fgR fFrameMatesGo fgParams
        [vv fgS, .op .add [vv fgI, .const 1], vv fgN, vv fgC, vv fgO] fgBody
        [cellA C ps, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 xs.length, Enc.idxW c, cellA C po] (by decide) rfl (by decide) hc.fg
        ⟨by simp +decide [sev, Env.get_cons, Env.get, fgParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, fgParams, ctxEnv]; exact word_add1_eq i,
          by simp +decide [sev, Env.get_cons, Env.get, fgParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, fgParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, fgParams, ctxEnv], trivial⟩
        (PostNmB (ctxH C H)) (fun r w _ H' => ∃ o, w = cellA C o ∧ BlkAt H' o (r.map Enc.idxW))
        (fun r w s' st ⟨H', o, hp', hw, hr, hsr⟩ => ⟨H', hp', ⟨o, hw, hr⟩, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu fgParams _ rfl hlk)
          (ih (i + 1) H s out po (by omega) (by omega) h0 hO))
        (fun r w s4 H4 hp4 ⟨o4, hw4, hr4⟩ => ?_)
      subst hw4
      exact specR_returnI _ _ (by simp [sev, Env.get_cons]; rfl) (fun t ht => ⟨H4, o4, hp4, rfl, hr4,
        sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    have hw : Enc.idxW xs[i] ≠ Enc.idxW c := fun e => hc0 (Enc.idxW_inj e)
    refine specR_ifI _ 0 (by
        simp +decide [sev, Env.get_cons, Env.get, fgParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
        exact hw) (fun h => absurd rfl h) (fun _ => ?_)
    refine UD.specR_heapLoadI' (C := ctxH C H) fgOn (vv fgO) po _ hO.1 (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, fgParams, ctxEnv]; rfl) ?_
    have hcb : (xs[i] == c) = false := by simp; exact hc0
    simp only [hcb, Bool.false_or]
    refine specR_congr (m' := pure (out.contains xs[i]) >>= fun m => pure (if m = true then
        nestFrameMates.go c (xs.drop (i + 1)) out else nestFrameMates.go c (xs.drop (i + 1)) (out ++ [xs[i]])))
      (by cases out.contains xs[i] <;> simp) ?_
    refine specR_callNIH (C := ctxH C H) fgM fNameMem nmmParams [vv fgO, .const 0, vv fgOn, vv fgX] nmmBody
      [cellA C po, BitVec.ofNat 64 0, BitVec.ofNat 64 out.length, Enc.idxW xs[i]] (by decide) rfl (by decide) hc.nmm
      ⟨by simp +decide [sev, Env.get_cons, Env.get, fgParams, ctxEnv], rfl, by simp +decide [sev, Env.get_cons, List.length_map],
        by simp +decide [sev, Env.get_cons], trivial⟩
      (PostB (ctxH C H)) (fun r w _ _ => w = boolW r) (fun r w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu nmmParams _ rfl hlk)
        (by
          have h := nmm_spec (σ := σ) C hok hc out xs[i] po H hO out.length 0 H s (by omega) (by omega) (List.prefix_refl _)
          simp only [List.drop_zero] at h; exact h))
      (fun m w s1 H1 hp1 hw => ?_)
    subst hw
    have hp1' : H <+: H1 := hp1
    cases m
    · refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      simp only [Bool.false_eq_true, ite_false]
      refine specR_appendI hok hc.app H1 fgO2 (vv fgO) (vv fgX) (out.map Enc.idxW) (Enc.idxW xs[i]) po
        (blkAt_mono hO hp1') (by decide) (by simp +decide [sev, Env.get_cons, Env.get, fgParams, ctxEnv])
        (by simp +decide [sev, Env.get_cons]) (fun H2 po2 hp2 hb2 => ?_)
      have hb2' : BlkAt H2 po2 ((out ++ [xs[i]]).map Enc.idxW) := by simpa using hb2
      refine specR_congr (m' := pure (nestFrameMates.go c (xs.drop (i + 1)) (out ++ [xs[i]])) >>= fun r => pure r)
        (by simp) ?_
      refine specR_callNIH (C := ctxH C H2) fgR fFrameMatesGo fgParams
        [vv fgS, .op .add [vv fgI, .const 1], vv fgN, vv fgC, vv fgO2] fgBody
        [cellA C ps, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 xs.length, Enc.idxW c, cellA C po2] (by decide) rfl (by decide) hc.fg
        ⟨by simp +decide [sev, Env.get_cons, Env.get, fgParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, fgParams, ctxEnv]; exact word_add1_eq i,
          by simp +decide [sev, Env.get_cons, Env.get, fgParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, fgParams, ctxEnv],
          by simp +decide [sev, Env.get_cons], trivial⟩
        (PostNmB (ctxH C H2)) (fun r w _ H' => ∃ o, w = cellA C o ∧ BlkAt H' o (r.map Enc.idxW))
        (fun r w s' st ⟨H', o, hp', hw, hr, hsr⟩ => ⟨H', hp', ⟨o, hw, hr⟩, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu fgParams _ rfl hlk)
          (ih (i + 1) H2 s1 _ po2 (by omega) (by omega) ((h0.trans hp1').trans hp2) hb2'))
        (fun r w s4 H4 hp4 ⟨o4, hw4, hr4⟩ => ?_)
      subst hw4
      exact specR_returnI _ _ (by simp [sev, Env.get_cons]; rfl) (fun t ht => ⟨H4, o4, (hp1'.trans hp2).trans hp4, rfl, hr4,
        sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    · refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      simp only [ite_true]
      refine specR_congr (m' := pure (nestFrameMates.go c (xs.drop (i + 1)) out) >>= fun r => pure r) (by simp) ?_
      refine specR_callNIH (C := ctxH C H1) fgR fFrameMatesGo fgParams
        [vv fgS, .op .add [vv fgI, .const 1], vv fgN, vv fgC, vv fgO] fgBody
        [cellA C ps, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 xs.length, Enc.idxW c, cellA C po] (by decide) rfl (by decide) hc.fg
        ⟨by simp +decide [sev, Env.get_cons, Env.get, fgParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, fgParams, ctxEnv]; exact word_add1_eq i,
          by simp +decide [sev, Env.get_cons, Env.get, fgParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, fgParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, fgParams, ctxEnv], trivial⟩
        (PostNmB (ctxH C H1)) (fun r w _ H' => ∃ o, w = cellA C o ∧ BlkAt H' o (r.map Enc.idxW))
        (fun r w s' st ⟨H', o, hp', hw, hr, hsr⟩ => ⟨H', hp', ⟨o, hw, hr⟩, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu fgParams _ rfl hlk)
          (ih (i + 1) H1 s1 out po (by omega) (by omega) (h0.trans hp1') (blkAt_mono hO hp1')))
        (fun r w s4 H4 hp4 ⟨o4, hw4, hr4⟩ => ?_)
      subst hw4
      exact specR_returnI _ _ (by simp [sev, Env.get_cons]; rfl) (fun t ht => ⟨H4, o4, hp1'.trans hp4, rfl, hr4,
        sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end


def nfmC := ofString "nfm_c"
def nfmW := ofString "nfm_w"
def nfmQ := ofString "nfm_q"
def nfmT := ofString "nfm_t"
def nfmLw := ofString "nfm_lw"
def nfmLb := ofString "nfm_lb"
def nfmE := ofString "nfm_e"
def nfmR := ofString "nfm_r"
def fNestFrameMates := ofString "nestFrameMates"

def nfmParams : List MlS := [nfmC]
def nfmLocals : List MlS := [nfmW, nfmQ, nfmT, nfmLw, nfmLb, nfmE, nfmR, lCn, lSrc, lDst, lCi, lCz]

def nfmEmpty (C : Ctx) : ProgHOL 64 := alloc1 C nfmE (.const 0) (.return (vv nfmE))

def nfmBody (C : Ctx) : ProgHOL 64 := prologue nfmLocals
  (envFindP C nfmW (vv nfmC)
    (.ite (.cmp .equal (vv nfmW) (.const 0)) (nfmEmpty C)
    (.seq (.assign .local nfmQ (.op .sub [vv nfmW, .const 1]))
    (.seq (.assign .local nfmT (.load .one (vv nfmQ)))
    (.ite (.cmp .equal (vv nfmT) (.const 3))
      (.seq (.assign .local nfmLw (.load .one (.op .add [vv nfmQ, .const 40])))
      (envBlkCopyP C nfmLb nfmLw
      (alloc1 C nfmE (.const 0)
      (.seq (.call (some (some (.local, nfmR), none)) fFrameMatesGo [vv nfmLb, .const 0, vv lCn, vv nfmC, vv nfmE])
        (.return (vv nfmR))))))
      (nfmEmpty C))))))

/-- The code `nestFrameMates` runs. -/
structure NFMCodes (C : Ctx) : Prop where
  self : C.code.lookup fNestFrameMates = some (nfmParams.map (fun p => (p, ShapeHOL.one)), nfmBody C, .one)
  mg : C.code.lookup fMemoGet = some ([(pG, .one), (pLen, .one)], memoGetBody, .one)
  mp : C.code.lookup fMemoProbe = some ([(pG, .one), (pLen, .one)], memoProbeBody, .one)
  fg : FGCodes C

section
variable {σ : Type}

theorem nfm_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ nfmLocals → (ctxEnv C ++ nfmParams.zip vals).get x = none :=
  Knot.params_none C nfmLocals nfmParams vals (by decide) (by decide)

set_option maxHeartbeats 8000000 in
/-- **`nestFrameMates`** of the container `c`. -/
theorem nfm_spec (C : Ctx) (hok : CtxOK C) (hc : NFMCodes C) (c : NIdx) (H : List (BitVec 64)) (s : AState) :
    SpecR (σ := σ) (Pre (ctxH C H) s (nfmParams.zip [Enc.idxW c])) (nfmBody C) s
      (pure (nestFrameMates C.fe c)) (PostNmB (ctxH C H)) := by
  refine specR_prologue (postNmB_locals _) (nfm_none _ _) ?_
  have hokH := ctxOK_H hok H
  have empty : ∀ (Γ : Env) (H1 : List (BitVec 64)), H <+: H1 →
      SpecR (σ := σ) (Inv (ctxH C H1) s Γ [] (ctxLocals ++ nfmLocals)) (nfmEmpty C) s
        (pure ([] : List NIdx)) (PostNmB (ctxH C H)) := by
    intro Γ H1 hp1
    refine specR_alloc1I (ctxOK_H hok H1) nfmE (.const 0) 0 (by decide) (fun _ => rfl) (fun H2 ws hp2 hws => ?_)
    have g := img1_get H2 ws (0 : BitVec 64) hws
    have hp2' := (hp2 : H1 <+: H2).trans (img1_prefix H2 ws (0 : BitVec 64) hws)
    exact specR_returnI _ _ (by simp +decide [sev, Env.get_cons] <;> rfl) (fun t ht => ⟨_, H2.length, hp1.trans hp2', rfl,
      ⟨by simpa using g, fun i hi => absurd hi (by simp)⟩, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  refine specR_envFindI hokH hc.mg hc.mp nfmW (vv nfmC) c (by decide)
    (by simp +decide [sev, Env.get, nfmParams, ctxEnv]) (by simp +decide [Env.get, ctxEnv]) ?_
  have hrel := find_rel hokH c
  revert hrel
  show (match C.fe.find? c with
    | none => C.envM[c]? = none
    | some ci => ∃ o, C.envM[c]? = some (ecell C o) ∧ CIE C.EB C.EH o ci) → _
  have hnb : nestFrameMates C.fe c = nestFrameMates.go c (nestBlockOf C.fe c) [] := rfl
  rw [hnb]
  unfold nestBlockOf
  rcases hfind : C.fe.find? c with _ | ci
  · intro hrel; simp only at hrel
    rw [show (ctxH C H).envM = C.envM from rfl, hrel]
    refine specR_ifI _ 1 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    simp only [nestFrameMates.go]
    exact empty _ H (List.prefix_refl _)
  intro ⟨o, hm, hci⟩
  rw [show (ctxH C H).envM = C.envM from rfl, hm]
  refine specR_atEntry fun t ht => ?_
  have hoE : o < C.EN := Nat.lt_of_lt_of_le (cie_lt hci) ht.sr.env.1.len
  refine specR_ifI _ 0 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact ecell_succ_ne hok hoE)
    (fun h => absurd rfl h) (fun _ => ?_)
  refine specR_assignI nfmQ _ (ecell C o) (by decide) (by simp [sev, optWG]; exact ecell_succ_sub C o) ?_
  refine specR_envLoadI (C := ctxH C H) nfmT (vv nfmQ) o _ (by decide) (by simp; rfl) (UD.cie_tag hci) ?_
  cases ci
  case indInfo cv caps =>
    obtain ⟨-, -, -, ⟨w5, hw5, os, rfl, hos⟩, -⟩ := hci
    dsimp only
    refine specR_ifI _ 1 (by simp +decide [sev, UD.ciTag, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    refine specR_envLoadI (C := ctxH C H) nfmLw _ (o + 5) _ (by decide)
      (by simp +decide [sev, Env.get_cons]; exact ecell_addk C o 5) hw5 ?_
    refine specR_envBlkCopyI hokH nfmLb nfmLw os (caps.all.map Enc.idxW)
      ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩ (by simp +decide [Env.get_cons]; rfl) hos
      (by simp +decide [Env.get_cons]; exact nfm_none _ _ lCz (by decide)) (by decide) (by decide)
      (fun H4 o4 hp4 _ hb4 => ?_)
    have hp4' : H <+: H4 := hp4
    refine specR_alloc1I (ctxOK_H hok H4) nfmE (.const 0) 0 (by decide) (fun _ => rfl) (fun H5 ws hp5 hws => ?_)
    have g := img1_get H5 ws (0 : BitVec 64) hws
    have hp5' := (hp5 : H4 <+: H5).trans (img1_prefix H5 ws (0 : BitVec 64) hws)
    have hb5 := blkAt_mono hb4 hp5'
    refine specR_congr (m' := pure (nestFrameMates.go c (caps.all.drop 0) []) >>= fun r => pure r) (by simp) ?_
    refine specR_callNIH (C := ctxH C _) nfmR fFrameMatesGo fgParams [vv nfmLb, .const 0, vv lCn, vv nfmC, vv nfmE] fgBody
      [cellA C o4, BitVec.ofNat 64 0, BitVec.ofNat 64 caps.all.length, Enc.idxW c, cellA C H5.length]
      (by decide) rfl (by decide) hc.fg.fg
      ⟨by simp +decide [sev, Env.get_cons]; rfl, rfl, by simp +decide [sev, Env.get_cons, List.length_map],
        by simp +decide [sev, Env.get_cons, Env.get, nfmParams, ctxEnv], by simp +decide [sev, Env.get_cons]; rfl, trivial⟩
      (PostNmB (ctxH C _)) (fun r w _ H' => ∃ o, w = cellA C o ∧ BlkAt H' o (r.map Enc.idxW))
      (fun r w s' st ⟨H', o, hp', hw, hr, hsr⟩ => ⟨H', hp', ⟨o, hw, hr⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu fgParams _ rfl hlk)
        (fg_spec C hok hc.fg c caps.all o4 _ hb5 _ 0 _ s [] H5.length rfl (by omega) (List.prefix_refl _)
          ⟨by simpa using g, fun i hi => absurd hi (by simp)⟩))
      (fun r w s4 H6 hp6 ⟨o6, hw6, hr6⟩ => ?_)
    subst hw6
    exact specR_returnI _ _ (by simp [sev, Env.get_cons]; rfl) (fun tt htt => ⟨H6, o6, (hp4'.trans hp5').trans hp6, rfl,
      hr6, sr_of_eq htt.sr rfl rfl rfl rfl⟩)
  all_goals
    dsimp only
    refine specR_ifI _ 0 (by simp +decide [sev, UD.ciTag, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun h => absurd rfl h) (fun _ => ?_)
    simp only [nestFrameMates.go]
    exact empty _ H (List.prefix_refl _)

end


/-! ## `nestGrowGroup` -/

def nggM := ofString "ngg_m"
def nggI := ofString "ngg_i"
def nggN := ofString "ngg_n"
def nggMs := ofString "ngg_ms"
def nggNp := ofString "ngg_np"
def nggHi := ofString "ngg_hi"
def nggSrt := ofString "ngg_srt"
def nggUs := ofString "ngg_us"
def nggDs := ofString "ngg_ds"
def nggDn := ofString "ngg_dn"
def nggGn := ofString "ngg_gn"
def nggGt := ofString "ngg_gt"
def nggC := ofString "ngg_c"
def nggT := ofString "ngg_t"
def nggTy := ofString "ngg_ty"
def nggGn2 := ofString "ngg_gn2"
def nggGt2 := ofString "ngg_gt2"
def nggR := ofString "ngg_r"
def nggZ := ofString "ngg_z"
def fNestGrowGroup := ofString "nestGrowGroup"

def nggParams : List MlS := [nggM, nggI, nggN, nggMs, nggNp, nggHi, nggSrt, nggUs, nggDs, nggDn, nggGn, nggGt]
def nggLocals : List MlS := [nggC, nggT, nggTy, nggGn2, nggGt2, nggR, nggZ]

def nggBody (C : Ctx) : ProgHOL 64 := prologue nggLocals
  (.ite (.cmp .lower (vv nggI) (vv nggN))
    (.seq (.assign .local nggC (.load .one (.op .add [vv nggM, .op .add [.panop .mul [vv nggI, .const 8], .const 8]])))
    (.seq (.call (some (some (.local, nggT), none)) fNestInstType
        [vv nggC, vv nggUs, vv nggDs, vv nggDn, vv nggMs, vv nggNp, vv nggHi, vv nggSrt])
    (.seq (.assign .local nggTy (.load .one (.op .add [vv nggT, .const 8])))
    (.seq (.call (some (some (.local, nggGn2), none)) ExPre.fAppend [vv nggGn, vv nggC])
    (.seq (.call (some (some (.local, nggGt2), none)) ExPre.fAppend [vv nggGt, vv nggTy])
    (.seq (.call (some (some (.local, nggR), none)) fNestGrowGroup
        [vv nggM, .op .add [vv nggI, .const 1], vv nggN, vv nggMs, vv nggNp, vv nggHi, vv nggSrt, vv nggUs, vv nggDs,
          vv nggDn, vv nggGn2, vv nggGt2])
      (.return (vv nggR))))))))
    (alloc2 C nggZ (vv nggGn) (vv nggGt) (.return (vv nggZ))))

/-- The code `nestGrowGroup` runs. -/
structure NGGCodes (C : Ctx) : Prop where
  self : C.code.lookup fNestGrowGroup = some (nggParams.map (fun p => (p, ShapeHOL.one)), nggBody C, .one)
  nit : NITCodes C
  app : C.code.lookup ExPre.fAppend = some (ExPre.appParams.map (fun p => (p, ShapeHOL.one)), ExPre.appBody C, .one)

section
variable {σ : Type}

theorem ngg_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ nggLocals → (ctxEnv C ++ nggParams.zip vals).get x = none :=
  Knot.params_none C nggLocals nggParams vals (by decide) (by decide)

/-- A group as a pair `[names block, types block]`. -/
def PostGrp (C : Ctx) (g : List (NIdx × EIdx)) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H' o on ot, C.H <+: H' ∧ w = cellA C o ∧ H'[o]? = some (cellA C on) ∧ H'[o + 1]? = some (cellA C ot) ∧
    BlkAt H' on (g.map (fun p => Enc.idxW p.1)) ∧ BlkAt H' ot (g.map (fun p => Enc.idxW p.2)) ∧ SR (ctxH C H') s' st

theorem postGrp_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostGrp C a w s' st → PostGrp C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', o, on, ot, hp, hw, h1, h2, h3, h4, hs⟩ => ⟨H', o, on, ot, hp, hw, h1, h2, h3, h4, sr_of_eq hs rfl rfl rfl rfl⟩

set_option maxHeartbeats 16000000 in
/-- **`nestGrowGroup`** from mate `i`. -/
theorem ngg_spec (mode : ConLeche.CheckMode) (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hc : NGGCodes C)
    (heqS : ∀ (H : List (BitVec 64)) (u v : LIdx) (s : AState) (lu lv : ConLeche.Level),
      denoteL s.store.ls u = some lu → denoteL s.store.ls v = some lv → CachesOK s →
      SpecR (σ := σ) (Pre (ctxH C H) s [(LEq.pLa, Enc.idxW u), (LEq.pLb, Enc.idxW v)]) LLeq.eqvBody s (lvlEq? u v)
        (fun o w s' st => LLeq.PostOB (ctxH C H) o w s' st))
    (ctx : NestCtx) (ms : List MemberShape) (om : Nat) (hM : PtrsRep C C.H om (MemberRep C C.H) ms)
    (hml : ms.length < 2 ^ 59) (hnames : ctx.names = ms.map (·.cvT.name)) (hnp : ctx.nP < 2 ^ 63) (hi : Nat)
    (hhi : hi < 2 ^ 63) (lsrt : ConLeche.Level) (hSd : denoteL C.St.ls ctx.sort = some lsrt)
    (us : LsIdx) (ds : List EIdx) (mates : List NIdx) (pm od : Nat) (H0 : List (BitVec 64)) (hp0 : C.H <+: H0)
    (hMt : BlkAt H0 pm (mates.map Enc.idxW)) (hds : BlkAt H0 od (ds.map Enc.idxW)) :
    ∀ f i (H : List (BitVec 64)) (s : AState) (grp : List (NIdx × EIdx)) (gn gt : Nat), mates.length - i = f →
      i ≤ mates.length → H0 <+: H → BlkAt H gn (grp.map (fun p => Enc.idxW p.1)) →
      BlkAt H gt (grp.map (fun p => Enc.idxW p.2)) →
      SpecR (σ := σ) (Pre (ctxH C H) s (nggParams.zip [cellA C pm, BitVec.ofNat 64 i, BitVec.ofNat 64 mates.length,
        cellA C om, BitVec.ofNat 64 ctx.nP, BitVec.ofNat 64 hi, Enc.idxW ctx.sort, Enc.idxW us, cellA C od,
        BitVec.ofNat 64 ds.length, cellA C gn, cellA C gt])) (nggBody C) s
        (nestGrowGroup mode C.fe ctx hi us ds (mates.drop i) grp) (PostGrp (ctxH C H)) := by
  intro f
  induction f with
  | zero =>
    intro i H s grp gn gt hf hil h0 hGn hGt
    have hin : i = mates.length := by omega
    subst hin
    refine specR_prologue (postGrp_locals _) (ngg_none _ _) ?_
    have hml' := blkAt_len_le (blkAt_mono hMt h0)
    simp only [List.length_map] at hml'
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hlw := nd_lt_iff mates.length mates.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, nggParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_length, nestGrowGroup]
    refine specR_alloc2I (ctxOK_H hok H) nggZ (vv nggGn) (vv nggGt) (cellA C gn) (cellA C gt) (by decide)
      (fun _ => by simp +decide [sev, Env.get_cons, Env.get, nggParams, ctxEnv])
      (fun _ => by simp +decide [sev, Env.get_cons, Env.get, nggParams, ctxEnv]) (fun H2 ws hp2 hws => ?_)
    obtain ⟨g0, g1⟩ := img2_get H2 ws (cellA C gn) (cellA C gt) hws
    have hp2' := (hp2 : H <+: H2).trans (img2_prefix H2 ws (cellA C gn) (cellA C gt) hws)
    exact specR_returnI _ _ (by simp +decide [sev, Env.get_cons] <;> rfl) (fun t ht => ⟨_, H2.length, gn, gt, hp2', rfl,
      g0, g1, blkAt_mono hGn hp2', blkAt_mono hGt hp2', sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro i H s grp gn gt hf hil h0 hGn hGt
    have hin : i < mates.length := by omega
    refine specR_prologue (postGrp_locals _) (ngg_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hml' := blkAt_len_le (blkAt_mono hMt h0)
    simp only [List.length_map] at hml'
    have hlw := nd_lt_iff i mates.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, nggParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hin])
      (fun _ => ?_) (fun h => absurd h (by decide))
    rw [List.drop_eq_getElem_cons hin, nestGrowGroup]
    have hx := (blkAt_mono hMt h0).2 i (by simp; omega)
    simp only [List.getElem_map] at hx
    refine UD.specR_heapLoadI' (C := ctxH C H) nggC _ (pm + 1 + i) _ hx (by decide)
      (by simp +decide [sev, Env.get, nggParams, ctxEnv]; exact cellA_mulIdx C pm i (by omega)) ?_
    refine specR_callNIH (C := ctxH C H) nggT fNestInstType nitParams
      [vv nggC, vv nggUs, vv nggDs, vv nggDn, vv nggMs, vv nggNp, vv nggHi, vv nggSrt] (nitBody C)
      [Enc.idxW mates[i], Enc.idxW us, cellA C od, BitVec.ofNat 64 ds.length, cellA C om, BitVec.ofNat 64 ctx.nP,
        BitVec.ofNat 64 hi, Enc.idxW ctx.sort] (by decide) rfl (by decide) hc.nit.self
      ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons, Env.get, nggParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, nggParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, nggParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, nggParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, nggParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, nggParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, nggParams, ctxEnv],
        trivial⟩
      (PostNIT (ctxH C H)) (fun a w _ H' => ∃ o, w = cellA C o ∧ H'[o + 1]? = some (Enc.idxW a.2))
      (fun a w s' st ⟨H', o, hp', hw, _, h2, _, hsr⟩ => ⟨H', hp', ⟨o, hw, h2⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu nitParams _ rfl hlk)
        (nit_spec mode ra C hok hc.nit heqS ctx ms om hM hml hnames hnp hi hhi lsrt hSd ⟨mates[i], us, ds⟩ od H
          (hp0.trans h0) (blkAt_mono hds h0) s))
      (fun a w s1 H1 hp1 ⟨o1, hw1, ha1⟩ => ?_)
    subst hw1
    have hp1' : H <+: H1 := hp1
    obtain ⟨nI, cty⟩ := a
    simp only at ha1 ⊢
    refine UD.specR_heapLoadI' (C := ctxH C H1) nggTy _ (o1 + 1) _ ha1 (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C o1) ?_
    refine specR_appendI hok hc.app H1 nggGn2 (vv nggGn) (vv nggC) (grp.map (fun p => Enc.idxW p.1)) (Enc.idxW mates[i]) gn
      (blkAt_mono hGn hp1') (by decide) (by simp +decide [sev, Env.get_cons, Env.get, nggParams, ctxEnv])
      (by simp +decide [sev, Env.get_cons]) (fun H2 gn2 hp2 hb2 => ?_)
    refine specR_appendI hok hc.app H2 nggGt2 (vv nggGt) (vv nggTy) (grp.map (fun p => Enc.idxW p.2)) (Enc.idxW cty) gt
      (blkAt_mono hGt (hp1'.trans hp2)) (by decide) (by simp +decide [sev, Env.get_cons, Env.get, nggParams, ctxEnv])
      (by simp +decide [sev, Env.get_cons]) (fun H3 gt2 hp3 hb3 => ?_)
    have hb2' : BlkAt H3 gn2 ((grp ++ [(mates[i], cty)]).map (fun p => Enc.idxW p.1)) := by
      simpa using blkAt_mono hb2 hp3
    have hb3' : BlkAt H3 gt2 ((grp ++ [(mates[i], cty)]).map (fun p => Enc.idxW p.2)) := by simpa using hb3
    refine specR_congr (m' := nestGrowGroup mode C.fe ctx hi us ds (mates.drop (i + 1)) (grp ++ [(mates[i], cty)]) >>=
      fun r => pure r) (by simp) ?_
    refine specR_callNIH (C := ctxH C H3) nggR fNestGrowGroup nggParams
      [vv nggM, .op .add [vv nggI, .const 1], vv nggN, vv nggMs, vv nggNp, vv nggHi, vv nggSrt, vv nggUs, vv nggDs,
        vv nggDn, vv nggGn2, vv nggGt2] (nggBody C)
      [cellA C pm, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 mates.length, cellA C om, BitVec.ofNat 64 ctx.nP,
        BitVec.ofNat 64 hi, Enc.idxW ctx.sort, Enc.idxW us, cellA C od, BitVec.ofNat 64 ds.length, cellA C gn2, cellA C gt2]
      (by decide) rfl (by decide) hc.self
      ⟨by simp +decide [sev, Env.get_cons, Env.get, nggParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, nggParams, ctxEnv]; exact word_add1_eq i,
        by simp +decide [sev, Env.get_cons, Env.get, nggParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, nggParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, nggParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, nggParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, nggParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, nggParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, nggParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, nggParams, ctxEnv],
        by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], trivial⟩
      (PostGrp (ctxH C H3)) (fun g w _ H' => ∃ o on ot, w = cellA C o ∧ H'[o]? = some (cellA C on) ∧
        H'[o + 1]? = some (cellA C ot) ∧ BlkAt H' on (g.map (fun p => Enc.idxW p.1)) ∧
        BlkAt H' ot (g.map (fun p => Enc.idxW p.2)))
      (fun g w s' st ⟨H', o, on, ot, hp', hw, h1, h2, h3, h4, hsr⟩ => ⟨H', hp', ⟨o, on, ot, hw, h1, h2, h3, h4⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu nggParams _ rfl hlk)
        (ih (i + 1) H3 s1 _ gn2 gt2 (by omega) (by omega) ((h0.trans hp1').trans (hp2.trans hp3)) hb2' hb3'))
      (fun g w s4 H4 hp4 ⟨o4, on4, ot4, hw4, h1, h2, h3, h4⟩ => ?_)
    subst hw4
    exact specR_returnI _ _ (by simp [sev, Env.get_cons]; rfl) (fun t ht => ⟨H4, o4, on4, ot4,
      ((hp1'.trans hp2).trans hp3).trans hp4, rfl, h1, h2, h3, h4, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

/-! ## Appending a block's words to another (fresh blocks) -/

def catA := ofString "cat_a"
def catB := ofString "cat_b"
def catJ := ofString "cat_j"
def catL := ofString "cat_l"
def catX := ofString "cat_x"
def catA2 := ofString "cat_a2"
def catR := ofString "cat_r"
def fCat := ofString "appendBlock"

def catParams : List MlS := [catA, catB, catJ]
def catLocals : List MlS := [catL, catX, catA2, catR]

def catBody : ProgHOL 64 := prologue catLocals
  (.seq (.assign .local catL (.load .one (vv catB)))
  (.ite (.cmp .lower (vv catJ) (vv catL))
    (.seq (.assign .local catX (.load .one (.op .add [.op .add [vv catB, .const 8], .shift .lsl (vv catJ) (.const 3)])))
    (.seq (.call (some (some (.local, catA2), none)) ExPre.fAppend [vv catA, vv catX])
    (.seq (.call (some (some (.local, catR), none)) fCat [vv catA2, vv catB, .op .add [vv catJ, .const 1]])
      (.return (vv catR)))))
    (.return (vv catA))))

structure CatCodes (C : Ctx) : Prop where
  app : C.code.lookup ExPre.fAppend = some (ExPre.appParams.map (fun p => (p, ShapeHOL.one)), ExPre.appBody C, .one)
  self : C.code.lookup fCat = some (catParams.map (fun p => (p, ShapeHOL.one)), catBody, .one)

section
variable {σ : Type}

theorem cat_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ catLocals → (ctxEnv C ++ catParams.zip vals).get x = none :=
  Knot.params_none C catLocals catParams vals (by decide) (by decide)

/-- **`xs ++ ys.drop j`** as a fresh block (the state kept). -/
theorem cat_spec (C : Ctx) (hok : CtxOK C) (hc : CatCodes C) (ys : List (BitVec 64)) (ob : Nat)
    (hyl : ys.length < 2 ^ 58) :
    ∀ f j (xs : List (BitVec 64)) (oa : Nat) (H : List (BitVec 64)) (s : AState), ys.length - j = f → j ≤ ys.length →
      BlkAt H oa xs → BlkAt H ob ys →
      SpecR (σ := σ) (Pre (ctxH C H) s (catParams.zip [cellA C oa, cellA C ob, BitVec.ofNat 64 j])) catBody s
        (pure (xs ++ ys.drop j) : AM (List (BitVec 64)))
        (fun r w s' st => ∃ H' o, H <+: H' ∧ s' = s ∧ w = cellA C o ∧ BlkAt H' o r ∧ SR (ctxH C H') s' st) := by
  intro f
  induction f with
  | zero =>
    intro j xs oa H s hf hj ha hb
    have hjl : j = ys.length := by omega
    subst hjl
    refine specR_prologue (fun a w s' st L ⟨H', o, h1, h2, h3, h4, hsr⟩ => ⟨H', o, h1, h2, h3, h4,
      sr_of_eq hsr rfl rfl rfl rfl⟩) (cat_none _ _) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) catL (vv catB) ob _ hb.1 (by decide)
      (by simp +decide [sev, Env.get, catParams, ctxEnv]; rfl) ?_
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, catParams, ctxEnv,
        Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_length, List.append_nil]
    exact specR_returnI _ (cellA C oa) (by simp +decide [sev, Env.get_cons, Env.get, catParams, ctxEnv])
      (fun t ht => ⟨H, oa, List.prefix_refl _, rfl, rfl, ha, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro j xs oa H s hf hj ha hb
    have hjl : j < ys.length := by omega
    refine specR_prologue (fun a w s' st L ⟨H', o, h1, h2, h3, h4, hsr⟩ => ⟨H', o, h1, h2, h3, h4,
      sr_of_eq hsr rfl rfl rfl rfl⟩) (cat_none _ _) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) catL (vv catB) ob _ hb.1 (by decide)
      (by simp +decide [sev, Env.get, catParams, ctxEnv]; rfl) ?_
    have hlw := ConPanqueque.T.Decl.nd_lt_iff j ys.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp only [sev, sev_vv, Env.get_cons]; simp +decide [Env.get, catParams, ctxEnv,
        Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hjl]) (fun _ => ?_) (fun h => absurd h (by decide))
    refine UD.specR_heapLoadI' (C := ctxH C H) catX _ (ob + 1 + j) ys[j] (hb.2 j hjl) (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, catParams, ctxEnv]; show _ = cellA C (ob + 1 + j)
          rw [← cellA_shl C (ob + 1) j (by omega), ← cellA_add8]; rfl) ?_
    have heq : xs ++ ys.drop j = (xs ++ [ys[j]]) ++ ys.drop (j + 1) := by
      rw [List.drop_eq_getElem_cons hjl]; simp
    rw [heq]
    refine specR_appendI hok hc.app H catA2 (vv catA) (vv catX) xs ys[j] oa ha (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, catParams, ctxEnv]) (by simp [sev, Env.get_cons])
      (fun H2 oa2 hp2 ha2 => ?_)
    refine specR_congr (m' := (pure ((xs ++ [ys[j]]) ++ ys.drop (j + 1)) : AM (List (BitVec 64))) >>= fun r => pure r)
      (by simp only [bind_pure]) ?_
    refine specR_callNIH (C := ctxH C H2) catR fCat catParams [vv catA2, vv catB, .op .add [vv catJ, .const 1]] catBody
      [cellA C oa2, cellA C ob, BitVec.ofNat 64 (j + 1)] (by decide) rfl (by decide) hc.self
      ⟨by simp [sev, Env.get_cons], by simp +decide [sev, Env.get_cons, Env.get, catParams, ctxEnv] <;> rfl,
        by simp +decide [sev, Env.get_cons, Env.get, catParams, ctxEnv]; exact e_succ j, trivial⟩
      (fun r w s' st => ∃ H' o, H2 <+: H' ∧ s' = s ∧ w = cellA C o ∧ BlkAt H' o r ∧ SR (ctxH C H') s' st)
      (fun r w s' H' => s' = s ∧ ∃ o, w = cellA C o ∧ BlkAt H' o r)
      (fun r w s' st ⟨H', o, hp', hs', hw, hb', hsr⟩ => ⟨H', hp', ⟨hs', o, hw, hb'⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu catParams _ rfl hlk)
        (ih (j + 1) (xs ++ [ys[j]]) oa2 H2 s (by omega) (by omega) ha2 (blkAt_mono hb hp2)))
      (fun r w s1 H3 hp3 ⟨hs1, o3, hw3, hb3⟩ => ?_)
    subst hs1; subst hw3
    exact specR_returnI _ (cellA C o3) (by simp [sev, Env.get_cons])
      (fun t ht => ⟨H3, o3, hp2.trans hp3, rfl, rfl, hb3, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end



/-! ## `nestGroupCtors` -/

/-- A `(constant, field count)` record `[cv, nF]` at `o`. -/
def CtorRec (C : Ctx) (H : List (BitVec 64)) (o : Nat) (c : IConstantVal × Nat) : Prop :=
  ∃ oc, H[o]? = some (cellA C oc) ∧ CVRep C H oc c.1 ∧ NatE H (o + 1) c.2

theorem ctorRec_mono {C : Ctx} {H H' : List (BitVec 64)} (hp : H <+: H') {o : Nat} {c : IConstantVal × Nat}
    (h : CtorRec C H o c) : CtorRec C H' o c :=
  let ⟨oc, h1, h2, h3⟩ := h; ⟨oc, get_prefix h1 hp, cvRep_mono hp h2, natE_mono hp h3⟩

def cpuO := ofString "cpu_o"
def cpuS := ofString "cpu_s"
def cpuJ := ofString "cpu_j"
def cpuN := ofString "cpu_n"
def cpuV := ofString "cpu_v"
def cpuF := ofString "cpu_f"
def cpuR := ofString "cpu_r"
def cpuO2 := ofString "cpu_o2"
def cpuZ := ofString "cpu_z"
def fCtorsPush := ofString "ctorsPush"

def cpuParams : List MlS := [cpuO, cpuS, cpuJ, cpuN]
def cpuLocals : List MlS := [cpuV, cpuF, cpuR, cpuO2, cpuZ]

def cpuBody (C : Ctx) : ProgHOL 64 := prologue cpuLocals
  (.ite (.cmp .lower (vv cpuJ) (vv cpuN))
    (.seq (.assign .local cpuV (.load .one (.op .add [vv cpuS, .op .add [.panop .mul [vv cpuJ, .const 16], .const 8]])))
    (.seq (.assign .local cpuF (.load .one (.op .add [vv cpuS, .op .add [.panop .mul [vv cpuJ, .const 16], .const 16]])))
    (alloc2 C cpuR (vv cpuV) (vv cpuF)
    (.seq (.call (some (some (.local, cpuO2), none)) ExPre.fAppend [vv cpuO, vv cpuR])
    (.seq (.call (some (some (.local, cpuZ), none)) fCtorsPush [vv cpuO2, vv cpuS, .op .add [vv cpuJ, .const 1], vv cpuN])
      (.return (vv cpuZ)))))))
    (.return (vv cpuO)))

/-- The code `ctorsPush` runs. -/
structure CPUCodes (C : Ctx) : Prop where
  self : C.code.lookup fCtorsPush = some (cpuParams.map (fun p => (p, ShapeHOL.one)), cpuBody C, .one)
  app : C.code.lookup ExPre.fAppend = some (ExPre.appParams.map (fun p => (p, ShapeHOL.one)), ExPre.appBody C, .one)

section
variable {σ : Type}

theorem cpu_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ cpuLocals → (ctxEnv C ++ cpuParams.zip vals).get x = none :=
  Knot.params_none C cpuLocals cpuParams vals (by decide) (by decide)

/-- A constructor list as a block of records. -/
def PostCRs (C : Ctx) (cs : List (IConstantVal × Nat)) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H' o, C.H <+: H' ∧ w = cellA C o ∧ PRep C H' o (CtorRec C) cs ∧ SR (ctxH C H') s' st

theorem postCRs_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostCRs C a w s' st → PostCRs C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', o, hp, hw, h1, hs⟩ => ⟨H', o, hp, hw, h1, sr_of_eq hs rfl rfl rfl rfl⟩

theorem cellA_pair0 (C : Ctx) (o j : Nat) (hj : j < 2 ^ 60) :
    cellA C o + (BitVec.ofNat 64 j * 16#64 + 8#64) = cellA C (o + 1 + 2 * j) := by
  apply BitVec.eq_of_toNat_eq
  simp only [cellA, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

theorem cellA_pairSnd (C : Ctx) (o j : Nat) (hj : j < 2 ^ 60) :
    cellA C o + (BitVec.ofNat 64 j * 16#64 + 16#64) = cellA C (o + 2 + 2 * j) := by
  apply BitVec.eq_of_toNat_eq
  simp only [cellA, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

set_option maxHeartbeats 8000000 in
/-- **`ctorsPush`**: the pairs of a `CtorsRep` from `j`, appended as records. -/
theorem cpu_spec (C : Ctx) (hok : CtxOK C) (hc : CPUCodes C) (cs : List (IConstantVal × Nat)) (ps : Nat)
    (H0 : List (BitVec 64)) (hS : CtorsRep C H0 ps cs) (hcl : cs.length < 2 ^ 60) :
    ∀ f j (H : List (BitVec 64)) (s : AState) (out : List (IConstantVal × Nat)) (po : Nat), cs.length - j = f →
      j ≤ cs.length → H0 <+: H → PRep C H po (CtorRec C) out →
      SpecR (σ := σ) (Pre (ctxH C H) s (cpuParams.zip [cellA C po, cellA C ps, BitVec.ofNat 64 j,
        BitVec.ofNat 64 cs.length])) (cpuBody C) s (pure (out ++ cs.drop j)) (PostCRs (ctxH C H)) := by
  intro f
  induction f with
  | zero =>
    intro j H s out po hf hj h0 hO
    have hjn : j = cs.length := by omega
    subst hjn
    refine specR_prologue (postCRs_locals _) (cpu_none _ _) ?_
    have hlw := nd_lt_iff cs.length cs.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, cpuParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_length, List.append_nil]
    exact specR_returnI _ (cellA C po) (by simp +decide [sev, Env.get, cpuParams, ctxEnv])
      (fun t ht => ⟨H, po, List.prefix_refl _, rfl, hO, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro j H s out po hf hj h0 hO
    have hjn : j < cs.length := by omega
    refine specR_prologue (postCRs_locals _) (cpu_none _ _) ?_
    have hlw := nd_lt_iff j cs.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, cpuParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hjn])
      (fun _ => ?_) (fun h => absurd h (by decide))
    obtain ⟨oc, hv, hcv, hnf⟩ := (ctorsRep_mono h0 hS).2 j hjn
    refine UD.specR_heapLoadI' (C := ctxH C H) cpuV _ (ps + 1 + 2 * j) _ hv (by decide)
      (by simp +decide [sev, Env.get, cpuParams, ctxEnv]; exact cellA_pair0 C ps j (by omega)) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) cpuF _ (ps + 2 + 2 * j) _ hnf.1 (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, cpuParams, ctxEnv]; exact cellA_pairSnd C ps j (by omega)) ?_
    refine specR_alloc2I (ctxOK_H hok H) cpuR (vv cpuV) (vv cpuF) (cellA C oc) (BitVec.ofNat 64 cs[j].2) (by decide)
      (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => by simp +decide [sev, Env.get_cons])
      (fun H2 ws hp2 hws => ?_)
    obtain ⟨g0, g1⟩ := img2_get H2 ws (cellA C oc) (BitVec.ofNat 64 cs[j].2) hws
    have hp2' := (hp2 : H <+: H2).trans (img2_prefix H2 ws (cellA C oc) (BitVec.ofNat 64 cs[j].2) hws)
    have hrec : CtorRec C _ H2.length cs[j] := ⟨oc, g0, cvRep_mono hp2' hcv, g1, hnf.2⟩
    obtain ⟨os2, hl2, hb2, hr2⟩ := pRep_mono hp2' (fun _ _ h => ctorRec_mono hp2' h) hO
    refine specR_appendI hok hc.app _ cpuO2 (vv cpuO) (vv cpuR) (os2.map (cellA C)) (cellA C H2.length) po hb2
      (by decide) (by simp +decide [sev, Env.get_cons, Env.get, cpuParams, ctxEnv]) (by simp +decide [sev, Env.get_cons]; rfl)
      (fun H3 po2 hp3 hb3 => ?_)
    have hO3 : PRep C H3 po2 (CtorRec C) (out ++ [cs[j]]) :=
      pRep_snoc os2 hl2 (fun i hi ho => ctorRec_mono hp3 (hr2 i hi ho)) (ctorRec_mono hp3 hrec) hb3
    have heq : out ++ cs.drop j = (out ++ [cs[j]]) ++ cs.drop (j + 1) := by
      rw [List.drop_eq_getElem_cons hjn]; simp
    rw [heq]
    refine specR_congr (m' := pure ((out ++ [cs[j]]) ++ cs.drop (j + 1)) >>= fun r => pure r) (by simp) ?_
    refine specR_callNIH (C := ctxH C H3) cpuZ fCtorsPush cpuParams
      [vv cpuO2, vv cpuS, .op .add [vv cpuJ, .const 1], vv cpuN] (cpuBody C)
      [cellA C po2, cellA C ps, BitVec.ofNat 64 (j + 1), BitVec.ofNat 64 cs.length] (by decide) rfl (by decide) hc.self
      ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons, Env.get, cpuParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, cpuParams, ctxEnv]; exact word_add1_eq j,
        by simp +decide [sev, Env.get_cons, Env.get, cpuParams, ctxEnv], trivial⟩
      (PostCRs (ctxH C H3)) (fun r w _ H' => ∃ o, w = cellA C o ∧ PRep C H' o (CtorRec C) r)
      (fun r w s' st ⟨H', o, hp', hw, hr, hsr⟩ => ⟨H', hp', ⟨o, hw, hr⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu cpuParams _ rfl hlk)
        (ih (j + 1) H3 s _ po2 (by omega) (by omega) ((h0.trans hp2').trans hp3) hO3))
      (fun r w s4 H4 hp4 ⟨o4, hw4, hr4⟩ => ?_)
    subst hw4
    exact specR_returnI _ _ (by simp [sev, Env.get_cons]; rfl) (fun t ht => ⟨H4, o4, (hp2'.trans hp3).trans hp4, rfl, hr4,
      sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end


def ngcN := ofString "ngc_n"
def ngcI := ofString "ngc_i"
def ngcM := ofString "ngc_m"
def ngcP := ofString "ngc_p"
def ngcO := ofString "ngc_o"
def ngcC := ofString "ngc_c"
def ngcR := ofString "ngc_r"
def ngcNp := ofString "ngc_np"
def ngcCb := ofString "ngc_cb"
def ngcK := ofString "ngc_k"
def ngcO2 := ofString "ngc_o2"
def ngcZ := ofString "ngc_z"
def fNestGroupCtors := ofString "nestGroupCtors"

def ngcParams : List MlS := [ngcN, ngcI, ngcM, ngcP, ngcO]
def ngcLocals : List MlS := [ngcC, ngcR, ngcNp, ngcCb, ngcK, ngcO2, ngcZ]

def ngcTail : ProgHOL 64 :=
  .seq (.call (some (some (.local, ngcO2), none)) fCtorsPush [vv ngcO, vv ngcCb, .const 0, vv ngcK])
  (.seq (.call (some (some (.local, ngcZ), none)) fNestGroupCtors
      [vv ngcN, .op .add [vv ngcI, .const 1], vv ngcM, vv ngcP, vv ngcO2]) (.return (vv ngcZ)))

def ngcBody : ProgHOL 64 := prologue ngcLocals
  (.ite (.cmp .lower (vv ngcI) (vv ngcM))
    (.seq (.assign .local ngcC (.load .one (.op .add [vv ngcN, .op .add [.panop .mul [vv ngcI, .const 8], .const 8]])))
    (.seq (.call (some (some (.local, ngcR), none)) fNestContainer [vv ngcC])
    (.ite (.cmp .equal (vv ngcR) (.const 0)) hang
    (.seq (.assign .local ngcNp (.load .one (vv ngcR)))
    (.seq (.assign .local ngcCb (.load .one (.op .add [vv ngcR, .const 8])))
    (.seq (.assign .local ngcK (.load .one (vv ngcCb)))
    (.ite (.cmp .equal (vv ngcNp) (vv ngcP)) ngcTail
      (.ite (.cmp .equal (vv ngcK) (.const 0)) ngcTail hang))))))))
    (.return (vv ngcO)))

/-- The code `nestGroupCtors` runs. -/
structure NGCCodes (C : Ctx) : Prop where
  self : C.code.lookup fNestGroupCtors = some (ngcParams.map (fun p => (p, ShapeHOL.one)), ngcBody, .one)
  ntc : NTCCodes C
  cpu : CPUCodes C

section
variable {σ : Type}

theorem ngc_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ ngcLocals → (ctxEnv C ++ ngcParams.zip vals).get x = none :=
  Knot.params_none C ngcLocals ngcParams vals (by decide) (by decide)

set_option maxHeartbeats 16000000 in
/-- **`nestGroupCtors`** from name `i`. -/
theorem ngc_spec (C : Ctx) (hok : CtxOK C) (hc : NGCCodes C) (names : List NIdx) (pn nPc : Nat) (hnPc : nPc < 2 ^ 63)
    (H0 : List (BitVec 64)) (hN : BlkAt H0 pn (names.map Enc.idxW)) :
    ∀ f i (H : List (BitVec 64)) (s : AState) (out : List (IConstantVal × Nat)) (po : Nat), names.length - i = f →
      i ≤ names.length → H0 <+: H → PRep C H po (CtorRec C) out →
      SpecR (σ := σ) (Pre (ctxH C H) s (ngcParams.zip [cellA C pn, BitVec.ofNat 64 i, BitVec.ofNat 64 names.length,
        BitVec.ofNat 64 nPc, cellA C po])) ngcBody s (nestGroupCtors C.fe nPc (names.drop i) out)
        (PostCRs (ctxH C H)) := by
  intro f
  induction f with
  | zero =>
    intro i H s out po hf hil h0 hO
    have hin : i = names.length := by omega
    subst hin
    refine specR_prologue (postCRs_locals _) (ngc_none _ _) ?_
    have hnl := blkAt_len_le (blkAt_mono hN h0)
    simp only [List.length_map] at hnl
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hlw := nd_lt_iff names.length names.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ngcParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_length, nestGroupCtors]
    exact specR_returnI _ (cellA C po) (by simp +decide [sev, Env.get, ngcParams, ctxEnv])
      (fun t ht => ⟨H, po, List.prefix_refl _, rfl, hO, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro i H s out po hf hil h0 hO
    have hin : i < names.length := by omega
    refine specR_prologue (postCRs_locals _) (ngc_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hnl := blkAt_len_le (blkAt_mono hN h0)
    simp only [List.length_map] at hnl
    have hlw := nd_lt_iff i names.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ngcParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hin])
      (fun _ => ?_) (fun h => absurd h (by decide))
    rw [List.drop_eq_getElem_cons hin, nestGroupCtors]
    have hx := (blkAt_mono hN h0).2 i (by simp; omega)
    simp only [List.getElem_map] at hx
    refine UD.specR_heapLoadI' (C := ctxH C H) ngcC _ (pn + 1 + i) _ hx (by decide)
      (by simp +decide [sev, Env.get, ngcParams, ctxEnv]; exact cellA_mulIdx C pn i (by omega)) ?_
    refine specR_callNIH (C := ctxH C H) ngcR fNestContainer ntcParams [vv ngcC] (ntcBody C) [Enc.idxW names[i]]
      (by decide) rfl (by decide) hc.ntc.self ⟨by simp +decide [sev, Env.get_cons], trivial⟩
      (PostNC (ctxH C H)) (fun o w _ H' => (o = none → w = 0) ∧ ∀ np cs, o = some (np, cs) → ∃ r op, w = cellA C r ∧
        NatE H' r np ∧ H'[r + 1]? = some (cellA C op) ∧ CtorsRep C H' op cs)
      (fun o w s' st ⟨H', hp', hsr, h1, h2⟩ => ⟨H', hp', ⟨h1, h2⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ntcParams _ rfl hlk) (ntc_spec C hok hc.ntc names[i] H s))
      (fun oc w s1 H1 hp1 ⟨hn1, hs1⟩ => ?_)
    have hp1' : H <+: H1 := hp1
    rcases oc with _ | ⟨np2, ctors⟩
    · rw [hn1 rfl]
      exact specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => specR_hangI) (fun h => absurd h (by decide))
    obtain ⟨r, op, rfl, hnp, hr1, hcs⟩ := hs1 np2 ctors rfl
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN1 => ?_)
    have hHN1' : H1.length ≤ C.HN := hHN1
    have hrl : r < H1.length := (List.getElem?_eq_some_iff.mp hnp.1).1
    have hne : cellA C r ≠ 0 := cellA_ne0 C hok r (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
      (fun h => absurd rfl h) (fun _ => ?_)
    refine UD.specR_heapLoadI' (C := ctxH C H1) ngcNp (vv ngcR) r _ hnp.1 (by decide)
      (by simp +decide [sev, Env.get_cons]; rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H1) ngcCb _ (r + 1) _ hr1 (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C r) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H1) ngcK (vv ngcCb) op _ hcs.1 (by decide)
      (by simp +decide [sev, Env.get_cons]; rfl) ?_
    have hcl : ctors.length < 2 ^ 60 := by
      rcases Nat.eq_zero_or_pos ctors.length with h | h
      · omega
      obtain ⟨oc, hoc, -, -⟩ := hcs.2 (ctors.length - 1) (by omega)
      have := (List.getElem?_eq_some_iff.mp hoc).1
      omega
    have hnpl : np2 < 2 ^ 63 := hnp.2
    by_cases hnp2 : np2 = nPc
    · refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Env.get, ngcParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hnp2])
        (fun _ => ?_) (fun h => absurd h (by decide))
      subst np2
      simp only [beq_self_eq_true, Bool.true_or, Bool.not_true, Bool.false_eq_true, ite_false]
      unfold ngcTail
      refine specR_congr (m' := (pure (out ++ ctors.drop 0) : AM (List (IConstantVal × Nat))) >>= fun o2 =>
        nestGroupCtors C.fe nPc (names.drop (i + 1)) o2) (by simp) ?_
      refine specR_callNIH (C := ctxH C H1) ngcO2 fCtorsPush cpuParams [vv ngcO, vv ngcCb, .const 0, vv ngcK] (cpuBody C)
        [cellA C po, cellA C op, BitVec.ofNat 64 0, BitVec.ofNat 64 ctors.length] (by decide) rfl (by decide) hc.cpu.self
        ⟨by simp +decide [sev, Env.get_cons, Env.get, ngcParams, ctxEnv], by simp +decide [sev, Env.get_cons], rfl,
          by simp +decide [sev, Env.get_cons], trivial⟩
        (PostCRs (ctxH C H1)) (fun r w _ H' => ∃ o, w = cellA C o ∧ PRep C H' o (CtorRec C) r)
        (fun (r : List (IConstantVal × Nat)) (w : BitVec 64) (s' : AState) (st : PState σ) ⟨H', o, hp', hw, hr, hsr⟩ =>
          ⟨H', hp', ⟨o, hw, hr⟩, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu cpuParams _ rfl hlk)
          (cpu_spec (σ := σ) C hok hc.cpu ctors op H1 hcs hcl ctors.length 0 H1 s1 out po (by omega) (by omega)
            (List.prefix_refl _) (pRep_mono hp1' (fun _ _ h => ctorRec_mono hp1' h) hO)))
        (fun o2 w s2 H2 hp2 ⟨po2, hw2, hO2⟩ => ?_)
      subst hw2
      have hp2' : H1 <+: H2 := hp2
      refine specR_congr (m' := nestGroupCtors C.fe nPc (names.drop (i + 1)) o2 >>= fun r => pure r) (by simp) ?_
      refine specR_callNIH (C := ctxH C H2) ngcZ fNestGroupCtors ngcParams
        [vv ngcN, .op .add [vv ngcI, .const 1], vv ngcM, vv ngcP, vv ngcO2] ngcBody
        [cellA C pn, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 names.length, BitVec.ofNat 64 nPc, cellA C po2]
        (by decide) rfl (by decide) hc.self
        ⟨by simp +decide [sev, Env.get_cons, Env.get, ngcParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, ngcParams, ctxEnv]; exact word_add1_eq i,
          by simp +decide [sev, Env.get_cons, Env.get, ngcParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, ngcParams, ctxEnv],
          by simp +decide [sev, Env.get_cons], trivial⟩
        (PostCRs (ctxH C H2)) (fun r w _ H' => ∃ o, w = cellA C o ∧ PRep C H' o (CtorRec C) r)
        (fun (r : List (IConstantVal × Nat)) (w : BitVec 64) (s' : AState) (st : PState σ) ⟨H', o, hp', hw, hr, hsr⟩ =>
          ⟨H', hp', ⟨o, hw, hr⟩, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ngcParams _ rfl hlk)
          (ih (i + 1) H2 s2 o2 po2 (by omega) (by omega) ((h0.trans hp1').trans hp2') hO2))
        (fun r w s4 H4 hp4 ⟨o4, hw4, hr4⟩ => ?_)
      subst hw4
      exact specR_returnI _ _ (by simp [sev, Env.get_cons]; rfl) (fun tt htt => ⟨H4, o4, (hp1'.trans hp2').trans hp4, rfl,
        hr4, sr_of_eq htt.sr rfl rfl rfl rfl⟩)
    have hwne : BitVec.ofNat 64 np2 ≠ BitVec.ofNat 64 nPc := fun e => hnp2 ((word_eq_iff np2 nPc (by omega) (by omega)).mp e)
    refine specR_ifI _ 0 (by
        simp +decide [sev, Env.get_cons, Env.get, ngcParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
        exact hwne) (fun h => absurd rfl h) (fun _ => ?_)
    by_cases hk : ctors.length = 0
    · refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hk])
        (fun _ => ?_) (fun h => absurd h (by decide))
      have hb : (ctors.length == 0) = true := by simp [hk]
      simp only [hb, Bool.or_true, Bool.not_true, Bool.false_eq_true, ite_false]
      unfold ngcTail
      refine specR_congr (m' := (pure (out ++ ctors.drop 0) : AM (List (IConstantVal × Nat))) >>= fun o2 =>
        nestGroupCtors C.fe nPc (names.drop (i + 1)) o2) (by simp) ?_
      refine specR_callNIH (C := ctxH C H1) ngcO2 fCtorsPush cpuParams [vv ngcO, vv ngcCb, .const 0, vv ngcK] (cpuBody C)
        [cellA C po, cellA C op, BitVec.ofNat 64 0, BitVec.ofNat 64 ctors.length] (by decide) rfl (by decide) hc.cpu.self
        ⟨by simp +decide [sev, Env.get_cons, Env.get, ngcParams, ctxEnv], by simp +decide [sev, Env.get_cons], rfl,
          by simp +decide [sev, Env.get_cons], trivial⟩
        (PostCRs (ctxH C H1)) (fun r w _ H' => ∃ o, w = cellA C o ∧ PRep C H' o (CtorRec C) r)
        (fun (r : List (IConstantVal × Nat)) (w : BitVec 64) (s' : AState) (st : PState σ) ⟨H', o, hp', hw, hr, hsr⟩ =>
          ⟨H', hp', ⟨o, hw, hr⟩, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu cpuParams _ rfl hlk)
          (cpu_spec (σ := σ) C hok hc.cpu ctors op H1 hcs hcl ctors.length 0 H1 s1 out po (by omega) (by omega)
            (List.prefix_refl _) (pRep_mono hp1' (fun _ _ h => ctorRec_mono hp1' h) hO)))
        (fun o2 w s2 H2 hp2 ⟨po2, hw2, hO2⟩ => ?_)
      subst hw2
      have hp2' : H1 <+: H2 := hp2
      refine specR_congr (m' := nestGroupCtors C.fe nPc (names.drop (i + 1)) o2 >>= fun r => pure r) (by simp) ?_
      refine specR_callNIH (C := ctxH C H2) ngcZ fNestGroupCtors ngcParams
        [vv ngcN, .op .add [vv ngcI, .const 1], vv ngcM, vv ngcP, vv ngcO2] ngcBody
        [cellA C pn, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 names.length, BitVec.ofNat 64 nPc, cellA C po2]
        (by decide) rfl (by decide) hc.self
        ⟨by simp +decide [sev, Env.get_cons, Env.get, ngcParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, ngcParams, ctxEnv]; exact word_add1_eq i,
          by simp +decide [sev, Env.get_cons, Env.get, ngcParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, ngcParams, ctxEnv],
          by simp +decide [sev, Env.get_cons], trivial⟩
        (PostCRs (ctxH C H2)) (fun r w _ H' => ∃ o, w = cellA C o ∧ PRep C H' o (CtorRec C) r)
        (fun (r : List (IConstantVal × Nat)) (w : BitVec 64) (s' : AState) (st : PState σ) ⟨H', o, hp', hw, hr, hsr⟩ =>
          ⟨H', hp', ⟨o, hw, hr⟩, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ngcParams _ rfl hlk)
          (ih (i + 1) H2 s2 o2 po2 (by omega) (by omega) ((h0.trans hp1').trans hp2') hO2))
        (fun r w s4 H4 hp4 ⟨o4, hw4, hr4⟩ => ?_)
      subst hw4
      exact specR_returnI _ _ (by simp [sev, Env.get_cons]; rfl) (fun tt htt => ⟨H4, o4, (hp1'.trans hp2').trans hp4, rfl,
        hr4, sr_of_eq htt.sr rfl rfl rfl rfl⟩)
    have hkw : BitVec.ofNat 64 ctors.length ≠ 0#64 := by
      intro e; have := congrArg BitVec.toNat e; simp at this; omega
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hkw)
      (fun h => absurd rfl h) (fun _ => specR_hangI)
end


/-! ## The frame stack: `nestHoleAt` -/

/-- A hole entry `[cname, lvls, ds, base, nIdx]` at `o`. -/
def HoleRep (C : Ctx) (H : List (BitVec 64)) (o : Nat) (h : NestHole) : Prop :=
  NKRep C H o h.key ∧ NatE H (o + 3) h.base ∧ NatE H (o + 4) h.nIdx

theorem holeRep_mono {C : Ctx} {H H' : List (BitVec 64)} (hp : H <+: H') {o : Nat} {h : NestHole}
    (hh : HoleRep C H o h) : HoleRep C H' o h :=
  ⟨nkRep_mono hp hh.1, natE_mono hp hh.2.1, natE_mono hp hh.2.2⟩

def hlaI := ofString "hla_i"
def hlaNp := ofString "hla_np"
def hlaMs := ofString "hla_ms"
def hlaPg := ofString "hla_pg"
def hlaT := ofString "hla_t"
def hlaL := ofString "hla_l"
def hlaP := ofString "hla_p"
def hlaX := ofString "hla_x"
def hlaU := ofString "hla_u"
def fHoleAt := ofString "holeAt"

def hlaParams : List MlS := [hlaI, hlaNp, hlaMs, hlaPg]
def hlaLocals : List MlS := [hlaT, hlaL, hlaP, hlaX, hlaU]

def hlaBody : ProgHOL 64 := prologue hlaLocals
  (.ite (.cmp .lower (vv hlaI) (vv hlaNp)) (.return (.const 0))
  (.seq (.assign .local hlaT (.op .sub [vv hlaI, vv hlaNp]))
  (.seq (.assign .local hlaL (.load .one (vv hlaMs)))
  (.ite (.cmp .lower (vv hlaT) (vv hlaL))
    (.seq (.assign .local hlaP (.load .one (.op .add [vv hlaMs, .op .add [.panop .mul [vv hlaT, .const 8], .const 8]])))
    (.seq (.assign .local hlaX (.load .one (.op .add [vv hlaP, .const 16])))
      (.return (.op .add [vv hlaX, .const 1]))))
    (.seq (.assign .local hlaU (.op .sub [vv hlaT, vv hlaL]))
    (.seq (.assign .local hlaL (.load .one (vv hlaPg)))
    (.ite (.cmp .lower (vv hlaU) (vv hlaL))
      (.seq (.assign .local hlaP (.load .one (.op .add [vv hlaPg, .op .add [.panop .mul [vv hlaU, .const 8], .const 8]])))
      (.seq (.assign .local hlaX (.load .one (.op .add [vv hlaP, .const 32])))
        (.return (.op .add [vv hlaX, .const 1]))))
      (.return (.const 0)))))))))

section
variable {σ : Type}

theorem hla_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ hlaLocals → (ctxEnv C ++ hlaParams.zip vals).get x = none :=
  Knot.params_none C hlaLocals hlaParams vals (by decide) (by decide)

/-- An optional index count as a word. -/
def PostOW (C : Ctx) (o : Option Nat) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H', C.H <+: H' ∧ w = optNatW o ∧ SR (ctxH C H') s' st

theorem postOW_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostOW C a w s' st → PostOW C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', hp, hw, hs⟩ => ⟨H', hp, hw, sr_of_eq hs rfl rfl rfl rfl⟩

theorem nestHoleAt_nIdx (ctx : NestCtx) (prog : List NestHole) (i : Nat) (hk : ctx.nIdxs.length = ctx.names.length) :
    (nestHoleAt ctx prog i).map (·.nIdx) =
      if ctx.nP ≤ i then
        (if i - ctx.nP < ctx.names.length then ctx.nIdxs[i - ctx.nP]?
         else (prog[i - ctx.nP - ctx.names.length]?).map (·.nIdx))
      else none := by
  unfold nestHoleAt NestCtx.rootHoles
  split
  · split
    · rename_i h1 h2
      rw [List.getElem?_append_left (by simp; omega)]
      simp [List.getElem?_mapIdx, List.getD_eq_getElem?_getD, show i - ctx.nP < ctx.nIdxs.length by omega]
      exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
    · rename_i h1 h2
      rw [List.getElem?_append_right (by simp; omega)]
      simp
  · rfl

set_option maxHeartbeats 8000000 in
/-- **`holeAt`**: the hole `i`'s index count, `0` off the holes. -/
theorem hla_spec (C : Ctx) (hok : CtxOK C) (ctx : NestCtx) (ms : List MemberShape) (om : Nat) (prog : List NestHole)
    (pg : Nat) (H : List (BitVec 64)) (hM : PtrsRep C H om (MemberRep C H) ms) (hP : PRep C H pg (HoleRep C) prog)
    (hnames : ctx.names = ms.map (·.cvT.name)) (hnidx : ctx.nIdxs = ms.map (·.nIdx)) (hnp : ctx.nP < 2 ^ 63)
    (hmI : ∀ m ∈ ms, m.nIdx < 2 ^ 62) (hpI : ∀ h ∈ prog, h.nIdx < 2 ^ 62)
    (i : Nat) (hi : i < 2 ^ 63) (s : AState) :
    SpecR (σ := σ) (Pre (ctxH C H) s (hlaParams.zip [BitVec.ofNat 64 i, BitVec.ofNat 64 ctx.nP, cellA C om, cellA C pg]))
      hlaBody s (pure ((nestHoleAt ctx prog i).map (·.nIdx))) (PostOW (ctxH C H)) := by
  refine specR_prologue (postOW_locals _) (hla_none _ _) ?_
  have hk : ctx.nIdxs.length = ctx.names.length := by rw [hnidx, hnames]; simp
  rw [nestHoleAt_nIdx ctx prog i hk]
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
  have hHN' : H.length ≤ C.HN := hHN
  have hlay := hok.heapLay
  have hlw := nd_lt_iff i ctx.nP (by omega) (by omega)
  by_cases hge : ctx.nP ≤ i
  swap
  · refine specR_ifI _ 1 (by simp +decide [sev, Env.get, hlaParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL,
        hlw.mpr (by omega)]) (fun _ => ?_) (fun h => absurd h (by decide))
    simp only [hge, if_false]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get, hlaParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; omega)
    (fun h => absurd rfl h) (fun _ => ?_)
  simp only [hge, if_true]
  have hsub : BitVec.ofNat 64 i - BitVec.ofNat 64 ctx.nP = BitVec.ofNat 64 (i - ctx.nP) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  refine specR_assignI hlaT _ (BitVec.ofNat 64 (i - ctx.nP)) (by decide)
    (by simp +decide [sev, Env.get, hlaParams, ctxEnv]; exact hsub) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H) hlaL (vv hlaMs) om _ hM.1 (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, hlaParams, ctxEnv]; rfl) ?_
  have hmsl : ms.length < 2 ^ 61 := by
    rcases Nat.eq_zero_or_pos ms.length with h | h
    · omega
    obtain ⟨oi, hoi, -⟩ := hM.2 (ms.length - 1) (by omega)
    have := (List.getElem?_eq_some_iff.mp hoi).1; omega
  have hlw2 := nd_lt_iff (i - ctx.nP) ms.length (by omega) (by omega)
  have hnl : ctx.names.length = ms.length := by rw [hnames]; simp
  rw [hnl]
  by_cases hroot : i - ctx.nP < ms.length
  · refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw2.mpr hroot])
      (fun _ => ?_) (fun h => absurd h (by decide))
    simp only [hroot, if_true]
    obtain ⟨oi, hoi, hmr⟩ := hM.2 (i - ctx.nP) hroot
    refine UD.specR_heapLoadI' (C := ctxH C H) hlaP _ (om + 1 + (i - ctx.nP)) _ hoi (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, hlaParams, ctxEnv]; exact cellA_mulIdx C om _ (by omega)) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) hlaX _ (oi + 2) _ hmr.2.2.1 (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C oi 2) ?_
    have hmi := hmI _ (List.getElem_mem hroot)
    refine specR_returnI _ (optNatW (some ms[i - ctx.nP].nIdx))
      (by simp +decide [sev, Env.get_cons, optNatW]; exact word_add1_eq _) (fun t ht => ⟨H, List.prefix_refl _, ?_,
        sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    rw [hnidx]; simp [List.getElem?_map, hroot]
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; omega)
    (fun h => absurd rfl h) (fun _ => ?_)
  simp only [hroot, if_false]
  have hsub2 : BitVec.ofNat 64 (i - ctx.nP) - BitVec.ofNat 64 ms.length = BitVec.ofNat 64 (i - ctx.nP - ms.length) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  refine specR_assignI hlaU _ (BitVec.ofNat 64 (i - ctx.nP - ms.length)) (by decide)
    (by simp +decide [sev, Env.get_cons]; exact hsub2) ?_
  obtain ⟨os, hol, hob, hor⟩ := hP
  have hpl := blkAt_len_le hob
  simp only [List.length_map] at hpl
  refine UD.specR_heapLoadI' (C := ctxH C H) hlaL (vv hlaPg) pg _ hob.1 (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, hlaParams, ctxEnv]; rfl) ?_
  have hlw3 := nd_lt_iff (i - ctx.nP - ms.length) os.length (by omega) (by omega)
  by_cases hin : i - ctx.nP - ms.length < prog.length
  · refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, List.length_map, Flapjack.Compiler.Encoders.Asm.wordCmpHOL,
        hlw3.mpr (by omega)]) (fun _ => ?_) (fun h => absurd h (by decide))
    have hq := hob.2 (i - ctx.nP - ms.length) (by simp; omega)
    simp only [List.getElem_map] at hq
    refine UD.specR_heapLoadI' (C := ctxH C H) hlaP _ (pg + 1 + (i - ctx.nP - ms.length)) _ hq (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, hlaParams, ctxEnv]; exact cellA_mulIdx C pg _ (by omega)) ?_
    have hhr := hor (i - ctx.nP - ms.length) hin (by omega)
    refine UD.specR_heapLoadI' (C := ctxH C H) hlaX _ (os[i - ctx.nP - ms.length] + 4) _ hhr.2.2.1 (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C _ 4) ?_
    have hpi := hpI _ (List.getElem_mem hin)
    refine specR_returnI _ (optNatW (some prog[i - ctx.nP - ms.length].nIdx))
      (by simp +decide [sev, Env.get_cons, optNatW]; exact word_add1_eq _) (fun t ht => ⟨H, List.prefix_refl _, ?_,
        sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    simp [List.getElem?_eq_getElem hin]
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, List.length_map, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; omega)
    (fun h => absurd rfl h) (fun _ => ?_)
  have hnone : prog[i - ctx.nP - ms.length]? = none := List.getElem?_eq_none (by omega)
  exact specR_returnI _ 0 rfl (fun t ht => ⟨H, List.prefix_refl _, by rw [hnone]; rfl,
    sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Ind
