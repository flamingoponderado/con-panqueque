import ConPanqueque.T.Ind.RecPins
import ConPanqueque.T.Ind.CtorNamesAll

/-!
# `targetRecPins` at any member and recursor count (unnested)

`trkBody`: the recursor records' level parameters against the block's (`trl`, also the target below the member
count and the reserved names), the generated names `T_m.rec` interned in member order into a block (`trw`), the
records' names into a block (`trg`), both inclusions (`bai`), the records' names distinct (`ndg`).  A record whose
target is not a member (a nested block's auxiliary recursor) hangs, as does a record count other than the member
count.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC
open ConPanqueque.Start (vPn vKa strStepP strStep_spec strBytes)
open ConPanqueque.Front (FrontOK frontOK_H)

/-! ## Every handle of one block in another -/

def baiA := ofString "bai_a"
def baiI := ofString "bai_i"
def baiN := ofString "bai_n"
def baiB := ofString "bai_b"
def baiM := ofString "bai_m"
def baiY := ofString "bai_y"
def baiR := ofString "bai_r"
def fBai := ofString "blkAllIn"

def baiParams : List MlS := [baiA, baiI, baiN, baiB, baiM]
def baiLocals : List MlS := [baiY, baiR]

def baiBody : ProgHOL 64 := prologue baiLocals
  (.ite (.cmp .lower (vv baiI) (vv baiN))
    (.seq (.assign .local baiY (.load .one (.op .add [vv baiA, .op .add [.panop .mul [vv baiI, .const 8], .const 8]])))
    (.seq (.call (some (some (.local, baiR), none)) fNdh [vv baiB, .const 0, vv baiM, vv baiY])
    (.ite (.cmp .equal (vv baiR) (.const 0)) (.return (.const 0))
      (.seq (.call (some (some (.local, baiR), none)) fBai
          [vv baiA, .op .add [vv baiI, .const 1], vv baiN, vv baiB, vv baiM])
        (.return (vv baiR))))))
    (.return (.const 1)))

section
variable {σ : Type}

theorem bai_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ baiLocals → (ctxEnv C ++ baiParams.zip vals).get x = none :=
  Knot.params_none C baiLocals baiParams vals (by decide) (by decide)

theorem all_drop {xs : List NIdx} {j : Nat} (hj : j < xs.length) (f : NIdx → Bool) :
    (xs.drop j).all f = (f xs[j] && (xs.drop (j + 1)).all f) := by
  rw [List.drop_eq_getElem_cons hj, List.all_cons]

/-- **`blkAllIn`**: every handle of the block at `oa` from index `j` on is in the block at `ob`. -/
theorem bai_spec (C : Ctx) (hch : C.code.lookup fNdh = some (ndhParams.map (fun p => (p, ShapeHOL.one)), ndhBody, .one))
    (hc : C.code.lookup fBai = some (baiParams.map (fun p => (p, ShapeHOL.one)), baiBody, .one))
    (xs ys : List NIdx) (oa ob : Nat) (hxl : xs.length < 2 ^ 62) (hyl : ys.length < 2 ^ 62) :
    ∀ k j (H : List (BitVec 64)) (s : AState), C.H <+: H → BlkAt H oa (xs.map Enc.idxW) →
      BlkAt H ob (ys.map Enc.idxW) → xs.length - j = k → j ≤ xs.length →
      SpecR (σ := σ) (Pre (ctxH C H) s (baiParams.zip [cellA C oa, BitVec.ofNat 64 j, BitVec.ofNat 64 xs.length,
        cellA C ob, BitVec.ofNat 64 ys.length])) baiBody s (pure ((xs.drop j).all (ys.contains ·)))
        (PostB (ctxH C H)) := by
  intro k
  induction k with
  | zero =>
    intro j H s hp ha hb hk hj
    have hjl : j = xs.length := by omega
    subst hjl
    refine specR_prologue (postB_locals _) (bai_none _ _) ?_
    have hlw := nd_lt_iff xs.length xs.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, baiParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    simp only [List.drop_length, List.all_nil]
    exact specR_returnI _ 1 rfl (fun t ht => ⟨H, List.prefix_refl _, by simp [boolW], sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ k ih =>
    intro j H s hp ha hb hk hj
    have hjl : j < xs.length := by omega
    refine specR_prologue (postB_locals _) (bai_none _ _) ?_
    have hlw := nd_lt_iff j xs.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, baiParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hjl])
      (fun _ => ?_) (fun h => absurd h (by decide))
    have hw : (ctxH C H).H[oa + 1 + j]? = some (Enc.idxW xs[j]) := by
      show H[oa + 1 + j]? = _
      have := ha.2 j (by simp; omega); simpa using this
    refine UD.specR_heapLoadI' (C := ctxH C H) baiY _ (oa + 1 + j) _ hw (by decide)
      (by simp +decide [sev, Env.get, baiParams, ctxEnv]; exact cellA_idx C oa j) ?_
    rw [all_drop hjl]
    refine specR_congr (m' := (pure ((ys.drop 0).contains xs[j]) : AM Bool) >>= fun c =>
      bif c then ((pure ((xs.drop (j + 1)).all (ys.contains ·)) : AM Bool) >>= fun b => pure b) else pure false)
      (by simp only [List.drop_zero, pure_bind, bind_pure]; cases ys.contains xs[j] <;> rfl) ?_
    refine specR_callNIH (C := ctxH C H) baiR fNdh ndhParams [vv baiB, .const 0, vv baiM, vv baiY]
      ndhBody [cellA C ob, BitVec.ofNat 64 0, BitVec.ofNat 64 ys.length, Enc.idxW xs[j]] (by decide) rfl (by decide) hch
      ⟨by simp +decide [Env.get, baiParams, ctxEnv], rfl,
        by simp +decide [Env.get, baiParams, ctxEnv], by simp +decide [Env.get, baiParams, ctxEnv], trivial⟩
      (PostB (ctxH C H)) (fun b w _ _ => w = boolW b) (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ndhParams _ rfl hlk)
        (ndh_spec C hch ys ob xs[j] hyl (ys.length - 0) 0 H s hp hb rfl (by omega)))
      (fun c w s1 H1 hp1 hw => ?_)
    subst hw
    cases c with
    | false =>
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      exact specR_returnI _ 0 rfl (fun t ht => ⟨H1, hp1, by simp [boolW], sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    | true =>
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      have hp01 : C.H <+: H1 := hp.trans hp1
      refine specR_callNIH (C := ctxH C H1) baiR fBai baiParams
        [vv baiA, .op .add [vv baiI, .const 1], vv baiN, vv baiB, vv baiM]
        baiBody [cellA C oa, BitVec.ofNat 64 (j + 1), BitVec.ofNat 64 xs.length, cellA C ob, BitVec.ofNat 64 ys.length]
        (by decide) rfl (by decide) hc
        ⟨by simp +decide [Env.get, baiParams, ctxEnv], by simp +decide [sev, Env.get, baiParams, ctxEnv]; exact word_add1_eq j,
          by simp +decide [Env.get, baiParams, ctxEnv], by simp +decide [Env.get, baiParams, ctxEnv],
          by simp +decide [Env.get, baiParams, ctxEnv], trivial⟩
        (PostB (ctxH C H1)) (fun b w _ _ => w = boolW b) (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu baiParams _ rfl hlk)
          (ih (j + 1) H1 s1 hp01 (blkAt_mono ha hp1) (blkAt_mono hb hp1) (by omega) (by omega)))
        (fun b w s2 H2 hp2 hw => ?_)
      subst hw
      exact specR_returnI _ (boolW b) (by simp +decide [Env.get])
        (fun t ht => ⟨H2, hp1.trans hp2, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

/-! ## The recursor records' names, into one block -/

def trgOr := ofString "trg_or"
def trgO := ofString "trg_o"
def trgI := ofString "trg_i"
def trgN := ofString "trg_n"
def trgMi := ofString "trg_mi"
def trgOc := ofString "trg_oc"
def trgY := ofString "trg_y"
def trgR := ofString "trg_r"
def fTrg := ofString "recNamesFill"

def trgParams : List MlS := [trgOr, trgO, trgI, trgN]
def trgLocals : List MlS := [trgMi, trgOc, trgY, trgR]

def trgBody : ProgHOL 64 := prologue trgLocals
  (.ite (.cmp .lower (vv trgI) (vv trgN))
    (.seq (.assign .local trgMi (.load .one (.op .add [vv trgOr, .op .add [.panop .mul [vv trgI, .const 8], .const 8]])))
    (.seq (.assign .local trgOc (.load .one (vv trgMi)))
    (.seq (.assign .local trgY (.load .one (vv trgOc)))
    (.seq (.store (.op .add [vv trgO, .op .add [.panop .mul [vv trgI, .const 8], .const 8]]) (vv trgY))
    (.seq (.call (some (some (.local, trgR), none)) fTrg [vv trgOr, vv trgO, .op .add [vv trgI, .const 1], vv trgN])
      (.return (.const 0)))))))
    (.return (.const 0)))

section
variable {σ : Type}

/-- The records' names from position `i` on, past the frozen prefix `Hc`, the image at least `n` long. -/
def PostTRG (C : Ctx) (Hc : List (BitVec 64)) (o : Nat) (rs : List RecShape) (i n : Nat) (_ : Unit)
    (_ : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H', Hc <+: H' ∧ n ≤ H'.length ∧ SR (ctxH C H') s' st ∧
    ∀ j (hj : j < rs.length), i ≤ j → H'[o + 1 + j]? = some (Enc.idxW rs[j].cvR.name)

theorem postTRG_locals (C : Ctx) (Hc : List (BitVec 64)) (o : Nat) (rs : List RecShape) (i n : Nat) :
    ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostTRG C Hc o rs i n a w s' st → PostTRG C Hc o rs i n a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', hp, hl, hs, h⟩ => ⟨H', hp, hl, sr_of_eq hs rfl rfl rfl rfl, h⟩

theorem trg_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ trgLocals → (ctxEnv C ++ trgParams.zip vals).get x = none :=
  Knot.params_none C trgLocals trgParams vals (by decide) (by decide)

set_option maxHeartbeats 16000000 in
/-- **The records' names fill** from position `i`. -/
theorem trg_spec (C : Ctx) (hok : CtxOK C)
    (hcode : C.code.lookup fTrg = some (trgParams.map (fun p => (p, ShapeHOL.one)), trgBody, .one))
    (rs : List RecShape) (orr o : Nat) (hR : PtrsRep C C.H orr (RecRep C C.H) rs) (hrl : rs.length < 2 ^ 58) :
    ∀ k i (H Hc : List (BitVec 64)) (s : AState), rs.length - i = k → i ≤ rs.length → C.H <+: Hc →
      Hc.length ≤ o + 1 + i → Hc <+: H → o + 1 + rs.length ≤ H.length →
      SpecR (Pre (σ := σ) (ctxH C H) s (trgParams.zip [cellA C orr, cellA C o, BitVec.ofNat 64 i,
        BitVec.ofNat 64 rs.length])) trgBody s (pure ()) (PostTRG C Hc o rs i H.length) := by
  intro k
  induction k with
  | zero =>
    intro i H Hc s hk hi h0 hHc hp hl
    refine specR_prologue (postTRG_locals _ _ _ _ _ _) (trg_none _ _) ?_
    have hil : i = rs.length := by omega
    subst hil
    have hlw := ConPanqueque.T.Decl.nd_lt_iff rs.length rs.length (by omega) (by omega)
    refine specR_ifI _ 0 (by
        simp +decide [sev, Env.get, trgParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H, hp, le_refl _, sr_of_eq ht.sr rfl rfl rfl rfl,
      fun j hj hij => by omega⟩)
  | succ k ih =>
    intro i H Hc s hk hi h0 hHc hp hl
    have hil : i < rs.length := by omega
    refine specR_prologue (postTRG_locals _ _ _ _ _ _) (trg_none _ _) ?_
    have hlw := ConPanqueque.T.Decl.nd_lt_iff i rs.length (by omega) (by omega)
    refine specR_ifI _ 1 (by
        simp +decide [sev, Env.get, trgParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hil])
      (fun _ => ?_) (fun h => absurd h (by decide))
    have h0H := h0.trans hp
    obtain ⟨mi, hmi, hrep⟩ := hR.2 i hil
    obtain ⟨⟨oc, hoc, hcv⟩, -⟩ := hrep
    refine UD.specR_heapLoadI' (C := ctxH C H) trgMi _ (orr + 1 + i) _ (ConPanqueque.T.Decl.get_prefix hmi h0H)
      (by decide) (by simp +decide [sev, Env.get, trgParams, ctxEnv]; exact cellA_mulIdx C orr i (by omega)) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) trgOc (vv trgMi) mi _ (ConPanqueque.T.Decl.get_prefix hoc h0H)
      (by decide) (by simp +decide [sev, Env.get_cons]; rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) trgY (vv trgOc) oc _ (ConPanqueque.T.Decl.get_prefix hcv.1 h0H)
      (by decide) (by simp +decide [sev, Env.get_cons]; rfl) ?_
    have hj : o + 1 + i < (ctxH C H).H.length := by show o + 1 + i < H.length; omega
    refine specR_heapStoreI (ctxOK_H hok H) _ (vv trgY) (o + 1 + i) hj (Enc.idxW rs[i].cvR.name)
      (by simp +decide [sev, Env.get_cons, Env.get, trgParams, ctxEnv]; exact cellA_mulIdx C o i (by omega))
      (by simp [sev, Env.get_cons]) ?_
    change SpecR (Inv (ctxH C (H.set (o + 1 + i) (Enc.idxW rs[i].cvR.name))) _ _ _ _) _ _ _ _
    generalize hB : H.set (o + 1 + i) (Enc.idxW rs[i].cvR.name) = B
    have hBl : B.length = H.length := by rw [← hB]; simp
    have hBi : B[o + 1 + i]? = some (Enc.idxW rs[i].cvR.name) := by rw [← hB, List.getElem?_set_self (by omega)]
    have hpB : Hc <+: B := by
      refine prefix_of_get? (by have := hp.length_le; omega) (fun j hj => ?_)
      rw [← hB, List.getElem?_set_ne (by omega), List.getElem?_eq_getElem hj]
      exact ConPanqueque.T.Decl.get_prefix (List.getElem?_eq_getElem hj) hp
    let Hc' := B.take (o + 2 + i)
    have hpc' : Hc' <+: B := List.take_prefix _ _
    have hHcc : Hc <+: Hc' := by
      refine prefix_of_get? (by simp [Hc']; have := hp.length_le; omega) (fun j hj => ?_)
      simp only [Hc']; rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hj]
      exact ConPanqueque.T.Decl.get_prefix (List.getElem?_eq_getElem hj) hpB
    refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => pure ()) (by simp) ?_
    refine specR_callNIG (C := ctxH C B) trgR fTrg trgParams [vv trgOr, vv trgO, .op .add [vv trgI, .const 1], vv trgN]
      trgBody [cellA C orr, cellA C o, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 rs.length] (by decide) rfl (by decide)
      hcode
      ⟨by simp +decide [sev, Env.get_cons, Env.get, trgParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, trgParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, trgParams, ctxEnv]; exact word_add1_eq i,
        by simp +decide [sev, Env.get_cons, Env.get, trgParams, ctxEnv], trivial⟩
      (fun a w s' st => (pure () : AM Unit) s = .ok (a, s') ∧ PostTRG C Hc' o rs (i + 1) B.length a w s' st)
      (fun a w s' H' => s' = s ∧ Hc' <+: H' ∧ H.length ≤ H'.length ∧
        ∀ j (hj : j < rs.length), i + 1 ≤ j → H'[o + 1 + j]? = some (Enc.idxW rs[j].cvR.name))
      (fun a w s' st ⟨hr, H', hp', hl', hs', hc'⟩ => by
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
        obtain ⟨-, rfl⟩ := hr
        exact ⟨H', ⟨rfl, hp', hBl ▸ hl', hc'⟩, hs'⟩)
      (fun u hu _ hlk => specR_run (fun w hw => by
        subst hw
        exact ih (i + 1) B Hc' s (by omega) (by omega) (h0.trans hHcc) (by simp [Hc']; omega) hpc' (by omega) _
          (pre_of_lookups hu trgParams _ rfl hlk)))
      (fun a w s' H' ⟨hs', hp', hl', hc'⟩ => ?_)
    subst hs'
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H', hHcc.trans hp', hl', sr_of_eq ht.sr rfl rfl rfl rfl, fun j hj hij => by
      rcases Nat.lt_or_ge i j with h | h
      · exact hc' j hj (by omega)
      · have e : j = i := by omega
        subst e
        exact ConPanqueque.T.Decl.get_prefix (show Hc'[o + 1 + j]? = some (Enc.idxW rs[j].cvR.name) by
          simp only [Hc']; rw [List.getElem?_take_of_lt (by omega)]; exact hBi) hp'⟩)

end

/-! ## The generated names `T_m.rec`, interned in member order, into one block -/

def trwOm := ofString "trw_om"
def trwD := ofString "trw_d"
def trwI := ofString "trw_i"
def trwK := ofString "trw_k"
def trwX := ofString "trw_x"
def trwY := ofString "trw_y"
def trwR := ofString "trw_r"
def fTrw := ofString "recWantFill"

def trwParams : List MlS := [trwOm, trwD, trwI, trwK]
def trwLocals : List MlS := [trwX, trwY, trwR, vPn, vKa]

def trwBody (C : Ctx) : ProgHOL 64 := prologue trwLocals
  (.ite (.cmp .lower (vv trwI) (vv trwK))
    (.seq (.assign .local trwX (.load .one (.op .add [vv trwOm, .op .add [.panop .mul [vv trwI, .const 8], .const 8]])))
    (.seq (.assign .local trwY (.load .one (vv trwX)))
    (.seq (.assign .local vPn (.load .one (vv trwY)))
    (strStepP C "rec"
    (.seq (.store (.op .add [vv trwD, .op .add [.panop .mul [vv trwI, .const 8], .const 8]]) (vv vPn))
    (.seq (.call (some (some (.local, trwR), none)) fTrw [vv trwOm, vv trwD, .op .add [vv trwI, .const 1], vv trwK])
      (.return (.const 0))))))))
    (.return (.const 0)))

section
variable {σ : Type}

theorem trw_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ trwLocals → (ctxEnv C ++ trwParams.zip vals).get x = none :=
  Knot.params_none C trwLocals trwParams vals (by decide) (by decide)

/-- The names from member `i` on, past the frozen prefix `Hc`: `r` (the `n - i` names) at cells `o + 1 + i …`. -/
def PostTRW (C : Ctx) (Hc : List (BitVec 64)) (o i n : Nat) (r : List NIdx) (_ : BitVec 64) (s' : AState)
    (st : PState σ) : Prop :=
  ∃ H', Hc <+: H' ∧ SR (ctxH C H') s' st ∧ r.length + i = n ∧
    ∀ j (hj : j < r.length), H'[o + 1 + i + j]? = some (Enc.idxW r[j])

theorem postTRW_locals (C : Ctx) (Hc : List (BitVec 64)) (o i n : Nat) :
    ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostTRW C Hc o i n a w s' st → PostTRW C Hc o i n a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', hp, hs, hl, h⟩ => ⟨H', hp, sr_of_eq hs rfl rfl rfl rfl, hl, h⟩

set_option maxHeartbeats 16000000 in
/-- **The generated recursor names** of the members from member `i` on, into the block at `o`. -/
theorem trw_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hf : FrontOK C)
    (hcN : C.code.lookup Front.fInternNStr =
      some ([(Front.pKeyN, .one), (lEn, .one), (lEp, .one), (lHn, .one)], Front.nameStrBody, .one))
    (hc : C.code.lookup fTrw = some (trwParams.map (fun p => (p, ShapeHOL.one)), trwBody C, .one))
    (ms : List MemberShape) (om o : Nat) (H0 : List (BitVec 64)) (hms : PtrsRep C H0 om (MemberRep C H0) ms)
    (hml : ms.length < 2 ^ 58) :
    ∀ k i (H Hc : List (BitVec 64)) (s : AState), ms.length - i = k → i ≤ ms.length → H0 <+: Hc →
      Hc.length ≤ o + 1 + i → Hc <+: H → o + 1 + ms.length ≤ H.length →
      SpecR (Pre (σ := σ) (ctxH C H) s (trwParams.zip [cellA C om, cellA C o, BitVec.ofNat 64 i,
        BitVec.ofNat 64 ms.length])) (trwBody C) s
        ((ms.drop i).mapM (fun m => internNNode (.str m.cvT.name "rec"))) (PostTRW C Hc o i ms.length) := by
  intro k
  induction k with
  | zero =>
    intro i H Hc s hk hi h0 hHc hp hl
    have hin : i = ms.length := by omega
    subst hin
    refine specR_prologue (postTRW_locals _ _ _ _ _) (trw_none _ _) ?_
    have hlw := nd_lt_iff ms.length ms.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, trwParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_length, List.mapM_nil]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H, hp, sr_of_eq ht.sr rfl rfl rfl rfl, by simp, fun j hj => by simp at hj⟩)
  | succ k ih =>
    intro i H Hc s hk hi h0 hHc hp hl
    have hil : i < ms.length := by omega
    refine specR_prologue (postTRW_locals _ _ _ _ _) (trw_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hlw := nd_lt_iff i ms.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, trwParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hil])
      (fun _ => ?_) (fun h => absurd h (by decide))
    have h0H := h0.trans hp
    obtain ⟨oi, h1, hmr⟩ := hms.2 i hil
    obtain ⟨oc, hoc, hcv⟩ := hmr.1
    refine UD.specR_heapLoadI' (C := ctxH C H) trwX _ (om + 1 + i) _ (get_prefix h1 h0H) (by decide)
      (by simp +decide [sev, Env.get, trwParams, ctxEnv]; exact cellA_mulIdx C om i (by omega)) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) trwY _ oi _ (get_prefix hoc h0H) (by decide)
      (by simp +decide [sev, Env.get_cons]; rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) vPn _ oc _ (get_prefix hcv.1 h0H) (by decide)
      (by simp +decide [sev, Env.get_cons]; rfl) ?_
    rw [List.drop_eq_getElem_cons hil, List.mapM_cons]
    refine strStep_spec ra (ctxH C H) (ctxOK_H hok H) (frontOK_H hf H) hcN s _ _ (ctxLocals ++ trwLocals) (by decide)
      (by decide) ms[i].cvT.name (by simp [Env.get_cons]) "rec" (by decide) (fun v s1 ov hrun => ?_)
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN1 => ?_)
    have hj : o + 1 + i < (ctxH C H).H.length := by show o + 1 + i < H.length; omega
    refine specR_heapStoreI (ctxOK_H hok H) _ (vv vPn) (o + 1 + i) hj (Enc.idxW v)
      (by simp +decide [sev, Env.get_cons, Env.get, trwParams, ctxEnv]; exact cellA_mulIdx C o i (by omega))
      (by simp [sev, Env.get_cons]) ?_
    change SpecR (Inv (ctxH C (H.set (o + 1 + i) (Enc.idxW v))) _ _ _ _) _ _ _ _
    generalize hB : H.set (o + 1 + i) (Enc.idxW v) = B
    have hBl : B.length = H.length := by rw [← hB]; simp
    have hBi : B[o + 1 + i]? = some (Enc.idxW v) := by rw [← hB, List.getElem?_set_self (by omega)]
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
    refine specR_callNIG (C := ctxH C B) trwR fTrw trwParams
      [vv trwOm, vv trwD, .op .add [vv trwI, .const 1], vv trwK] (trwBody C)
      [cellA C om, cellA C o, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 ms.length] (by decide) rfl
      (by decide) hc
      ⟨by simp +decide [sev, Env.get_cons, Env.get, trwParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, trwParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, trwParams, ctxEnv]; exact word_add1_eq i,
        by simp +decide [sev, Env.get_cons, Env.get, trwParams, ctxEnv], trivial⟩
      (PostTRW C Hc' o (i + 1) ms.length)
      (fun r w s' H' => Hc' <+: H' ∧ r.length + (i + 1) = ms.length ∧
        ∀ j (hj : j < r.length), H'[o + 1 + (i + 1) + j]? = some (Enc.idxW r[j]))
      (fun r w s' st ⟨H', hp', hs', hl', hc'⟩ => ⟨H', ⟨hp', hl', hc'⟩, hs'⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu trwParams _ rfl hlk)
        (ih (i + 1) B Hc' s1 (by omega) (by omega) (h0.trans hHcc) (by simp [Hc']; omega) hpc' (by omega)))
      (fun r w s2 H' ⟨hp', hl', hc'⟩ => ?_)
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H', hHcc.trans hp', sr_of_eq ht.sr rfl rfl rfl rfl,
      by simp only [List.length_cons]; omega, fun j hj => by
        rcases j with _ | j
        · have := get_prefix (show Hc'[o + 1 + i]? = some (Enc.idxW v) by
            simp only [Hc']; rw [List.getElem?_take_of_lt (by omega)]; exact hBi) hp'
          simpa using this
        · have := hc' j (by simp at hj; omega)
          simp only [List.getElem_cons_succ]
          rw [show o + 1 + i + (j + 1) = o + 1 + (i + 1) + j by omega]; exact this⟩)

end


/-! ## The records' levels, targets and reserved names -/

def trlOr := ofString "trl_or"
def trlI := ofString "trl_i"
def trlN := ofString "trl_n"
def trlE := ofString "trl_e"
def trlK := ofString "trl_k"
def trlR := ofString "trl_r"
def trlCr := ofString "trl_cr"
def trlLr := ofString "trl_lr"
def trlB := ofString "trl_b"
def trlTg := ofString "trl_tg"
def trlNr := ofString "trl_nr"
def trlA := ofString "trl_a"
def trlX := ofString "trl_x"
def fTrl := ofString "recPinsLoop"

def trlParams : List MlS := [trlOr, trlI, trlN, trlE, trlK]
def trlLocals : List MlS := [trlR, trlCr, trlLr, trlB, trlTg, trlNr, trlA, trlX]

/-- `a := pinNameMem(nr, i, e)`; a hit hangs. -/
def trlPin (i e : Nat) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.call (some (some (.local, trlA), none)) fPim [vv trlNr, .const (BitVec.ofNat 64 i), .const (BitVec.ofNat 64 e)])
    (.ite (.cmp .equal (vv trlA) (.const 0)) rest hang)

def trlBody : ProgHOL 64 := prologue trlLocals
  (.ite (.cmp .lower (vv trlI) (vv trlN))
    (.seq (.assign .local trlR (.load .one (.op .add [vv trlOr, .op .add [.panop .mul [vv trlI, .const 8], .const 8]])))
    (.seq (.assign .local trlCr (.load .one (vv trlR)))
    (.seq (.assign .local trlLr (.load .one (.op .add [vv trlCr, .const 8])))
    (.seq (.call (some (some (.local, trlB), none)) fLpsEq [vv trlLr, vv trlE])
    (.ite (.cmp .equal (vv trlB) (.const 0)) hang
    (.seq (.assign .local trlTg (.load .one (.op .add [vv trlR, .const 24])))
    (.ite (.cmp .lower (vv trlTg) (vv trlK))
      (.seq (.assign .local trlNr (.load .one (vv trlCr)))
      (trlPin 1 4 (trlPin 5 11 (trlPin 12 13 (trlPin 14 32
      (.seq (.call (some (some (.local, trlX), none)) fTrl
          [vv trlOr, .op .add [vv trlI, .const 1], vv trlN, vv trlE, vv trlK])
        (.return (.const 0))))))))
      hang)))))))
    (.return (.const 0)))

structure TRLCodes (C : Ctx) : Prop where
  pim : C.code.lookup fPim = some (Decl.pmParams.map (fun p => (p, ShapeHOL.one)), pimBody C, .one)
  leg : C.code.lookup fLpsEqGo = some (legParams.map (fun p => (p, ShapeHOL.one)), legBody, .one)
  le : C.code.lookup fLpsEq = some (leParams.map (fun p => (p, ShapeHOL.one)), leBody, .one)
  self : C.code.lookup fTrl = some (trlParams.map (fun p => (p, ShapeHOL.one)), trlBody, .one)

/-- What `trl` checks of one record. -/
def RecPinOK (C : Ctx) (ys : List NIdx) (k : Nat) (rc : RecShape) : Prop :=
  rc.cvR.levelParams = ys ∧ rc.tgt < k ∧ pinIn C 1 4 rc.cvR.name = false ∧ pinIn C 5 11 rc.cvR.name = false ∧
    pinIn C 12 13 rc.cvR.name = false ∧ pinIn C 14 32 rc.cvR.name = false

section
variable {σ : Type}

def PostTRL (C : Ctx) (s : AState) (ys : List NIdx) (k : Nat) (rs : List RecShape) (_ : Unit) (_ : BitVec 64)
    (s' : AState) (st : PState σ) : Prop :=
  ∃ H', C.H <+: H' ∧ s' = s ∧ SR (ctxH C H') s' st ∧ ∀ rc ∈ rs, RecPinOK C ys k rc

theorem postTRL_locals (C : Ctx) (s : AState) (ys : List NIdx) (k : Nat) (rs : List RecShape) :
    ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostTRL C s ys k rs a w s' st → PostTRL C s ys k rs a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', hp, he, hs, h⟩ => ⟨H', hp, he, sr_of_eq hs rfl rfl rfl rfl, h⟩

theorem trl_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ trlLocals → (ctxEnv C ++ trlParams.zip vals).get x = none :=
  Knot.params_none C trlLocals trlParams vals (by decide) (by decide)

/-- One pin range: the record's name in none of pins `i … e - 1` (else hang). -/
theorem trlPin_spec {β : Type} (C : Ctx) (hok : CtxOK C) (hc : TRLCodes C) (n : NIdx) (i e : Nat) (he : e ≤ pinCount)
    (hie : i ≤ e) (H : List (BitVec 64)) (hp : C.H <+: H) (s : AState) (Γ : Env) (gN : Γ.get trlNr = some (Enc.idxW n))
    {rest : ProgHOL 64} {m : AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (hk : ∀ H', H <+: H' → pinIn C i e n = false →
      SpecR (Inv (ctxH C H') s ((trlA, 0) :: Γ) [] (ctxLocals ++ trlLocals)) rest s m R) :
    SpecR (Inv (ctxH C H) s Γ [] (ctxLocals ++ trlLocals)) (trlPin i e rest) s m R := by
  unfold trlPin
  refine specR_callPure (C := ctxH C H) trlA fPim Decl.pmParams
    [vv trlNr, .const (BitVec.ofNat 64 i), .const (BitVec.ofNat 64 e)] (pimBody C)
    [Enc.idxW n, BitVec.ofNat 64 i, BitVec.ofNat 64 e] (pinIn C i e n) (by decide) rfl
    (by decide) hc.pim ⟨by simp +decide [sev, gN], rfl, rfl, trivial⟩ (PostB (ctxH C H))
    (fun b w _ _ => w = boolW b) (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu Decl.pmParams _ rfl hlk)
      (pim_spec C hok hc.pim s n e he _ i H hp rfl hie))
    (fun w H2 hqH2 hw => ?_)
  subst hw
  cases hb : pinIn C i e n
  swap
  · exact specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, hb, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun h => absurd rfl h) (fun _ => specR_hangI)
  refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, hb, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
    (fun _ => ?_) (fun h => absurd h (by decide))
  exact hk H2 hqH2 hb

set_option maxHeartbeats 32000000 in
/-- **The records' pins loop** from record `i`: levels `ys`, target below `k`, no reserved name (else hang). -/
theorem trl_spec (C : Ctx) (hok : CtxOK C) (hc : TRLCodes C) (rs : List RecShape) (orr : Nat)
    (hR : PtrsRep C C.H orr (RecRep C C.H) rs) (hrl : rs.length < 2 ^ 58) (ys : List NIdx) (oe : Nat)
    (hbe : EBlk C.H oe (ys.map Enc.idxW)) (hly : ys.length < 2 ^ 59)
    (hlr : ∀ rc ∈ rs, rc.cvR.levelParams.length < 2 ^ 59) (k : Nat) (hk : k < 2 ^ 62) :
    ∀ f i (H : List (BitVec 64)) (s : AState), rs.length - i = f → i ≤ rs.length → C.H <+: H →
      SpecR (σ := σ) (Pre (ctxH C H) s (trlParams.zip [cellA C orr, BitVec.ofNat 64 i, BitVec.ofNat 64 rs.length,
        cellA C oe, BitVec.ofNat 64 k])) trlBody s (pure ()) (PostTRL C s ys k (rs.drop i)) := by
  intro f
  induction f with
  | zero =>
    intro i H s hf hi hp
    have hin : i = rs.length := by omega
    subst hin
    refine specR_prologue (postTRL_locals _ _ _ _ _) (trl_none _ _) ?_
    have hlw := nd_lt_iff rs.length rs.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, trlParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H, hp, rfl, sr_of_eq ht.sr rfl rfl rfl rfl, by simp⟩)
  | succ f ih =>
    intro i H s hf hi hp
    have hil : i < rs.length := by omega
    refine specR_prologue (postTRL_locals _ _ _ _ _) (trl_none _ _) ?_
    have hlw := nd_lt_iff i rs.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, trlParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hil])
      (fun _ => ?_) (fun h => absurd h (by decide))
    obtain ⟨ori, hori, hrr⟩ := hR.2 i hil
    obtain ⟨⟨ocr, hocr, hcvr⟩, -, -, htgE, -, -⟩ := hrr
    obtain ⟨hnr, ⟨wr, hwr, hlrE⟩, -⟩ := hcvr
    obtain ⟨olr, rfl, hblr⟩ := enlist_cell hlrE
    refine UD.specR_heapLoadI' (C := ctxH C H) trlR _ (orr + 1 + i) _ (get_prefix hori hp) (by decide)
      (by simp +decide [sev, Env.get, trlParams, ctxEnv]; exact cellA_mulIdx C orr i (by omega)) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) trlCr (vv trlR) ori _ (get_prefix hocr hp) (by decide)
      (by simp [sev, Env.get_cons]; rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) trlLr _ (ocr + 1) _ (get_prefix hwr hp) (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C ocr) ?_
    have hlr' := hlr rs[i] (List.getElem_mem hil)
    refine specR_congr (m' := (pure (rs[i].cvR.levelParams == ys) : AM Bool) >>= fun _ => (pure () : AM Unit))
      (by simp) ?_
    refine specR_callNIH (C := ctxH C H) trlB fLpsEq leParams [vv trlLr, vv trlE] leBody
      [cellA C olr, cellA C oe] (by decide) rfl (by decide) hc.le
      ⟨by simp [sev, Env.get_cons], by simp +decide [sev, Env.get_cons, Env.get, trlParams, ctxEnv], trivial⟩
      (fun b w s' st => (pure (rs[i].cvR.levelParams == ys) : AM Bool) s = .ok (b, s') ∧ PostB (ctxH C H) b w s' st)
      (fun b w s' _ => b = (rs[i].cvR.levelParams == ys) ∧ w = boolW b ∧ s = s')
      (fun b w s' st ⟨hr, H', hp', hw, hsr⟩ => ⟨H', hp', ⟨(AM.pure_ok hr).1, hw,
        by obtain ⟨-, h2⟩ := AM.pure_ok hr; first | exact h2 | exact h2.symm⟩, hsr⟩)
      (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu leParams _ rfl hlk)
        (le_spec C hc.leg hc.le _ _ olr oe hlr' hly H s hp (eblk_mono hblr hp) (eblk_mono hbe hp))))
      (fun b w s1 H1 hp1 ⟨hbe', hw, hs1⟩ => ?_)
    subst hw hbe' hs1
    have hp1' : H <+: H1 := hp1
    have hpC1 : C.H <+: H1 := hp.trans hp1'
    cases hb : (rs[i].cvR.levelParams == ys)
    · exact specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, hb, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => specR_hangI) (fun h => absurd h (by decide))
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, hb, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun h => absurd rfl h) (fun _ => ?_)
    refine UD.specR_heapLoadI' (C := ctxH C H1) trlTg _ (ori + 3) _ (get_prefix htgE.1 hpC1) (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C ori 3) ?_
    have htgb := htgE.2
    have hlt := nd_lt_iff rs[i].tgt k (by omega) (by omega)
    by_cases htk : rs[i].tgt < k
    swap
    · exact specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, trlParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;> (try rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]) <;> omega)
        (fun h => absurd rfl h) (fun _ => specR_hangI)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Env.get, trlParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;> (try rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]) <;> omega)
      (fun _ => ?_) (fun h => absurd h (by decide))
    refine UD.specR_heapLoadI' (C := ctxH C H1) trlNr (vv trlCr) ocr _ (get_prefix hnr hpC1) (by decide)
      (by simp [sev, Env.get_cons]; rfl) ?_
    refine trlPin_spec C hok hc rs[i].cvR.name 1 4 (by decide) (by decide) H1 hpC1 s _ ?_
      (fun H2 hp2 hb1 => ?_)
    · simp +decide [Env.get_cons]
    refine trlPin_spec C hok hc rs[i].cvR.name 5 11 (by decide) (by decide) H2 (hpC1.trans hp2) s _
      (by simp +decide [Env.get_cons]) (fun H3 hp3 hb5 => ?_)
    refine trlPin_spec C hok hc rs[i].cvR.name 12 13 (by decide) (by decide) H3 ((hpC1.trans hp2).trans hp3) s _
      (by simp +decide [Env.get_cons]) (fun H4 hp4 hb12 => ?_)
    refine trlPin_spec C hok hc rs[i].cvR.name 14 32 (by decide) (by decide) H4
      (((hpC1.trans hp2).trans hp3).trans hp4) s _ (by simp +decide [Env.get_cons]) (fun H5 hp5 hb14 => ?_)
    have hpC5 : C.H <+: H5 := (((hpC1.trans hp2).trans hp3).trans hp4).trans hp5
    rw [List.drop_eq_getElem_cons hil]
    refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => pure ()) (by simp) ?_
    refine specR_callNIG (C := ctxH C H5) trlX fTrl trlParams
      [vv trlOr, .op .add [vv trlI, .const 1], vv trlN, vv trlE, vv trlK] trlBody
      [cellA C orr, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 rs.length, cellA C oe, BitVec.ofNat 64 k]
      (by decide) rfl (by decide) hc.self
      ⟨by simp +decide [sev, Env.get_cons, Env.get, trlParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, trlParams, ctxEnv]; exact word_add1_eq i,
        by simp +decide [sev, Env.get_cons, Env.get, trlParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, trlParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, trlParams, ctxEnv], trivial⟩
      (PostTRL C s ys k (rs.drop (i + 1)))
      (fun _ _ s' H' => C.H <+: H' ∧ s' = s ∧ ∀ rc ∈ rs.drop (i + 1), RecPinOK C ys k rc)
      (fun a w s' st ⟨H', hp', he, hs', hr⟩ => ⟨H', ⟨hp', he, hr⟩, hs'⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu trlParams _ rfl hlk)
        (ih (i + 1) H5 s (by omega) (by omega) hpC5))
      (fun _ w s6 H6 ⟨hp6, he, hr⟩ => ?_)
    subst he
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H6, hp6, rfl, sr_of_eq ht.sr rfl rfl rfl rfl,
      fun rc hrc => by
        rcases List.mem_cons.mp hrc with rfl | hrc
        · exact ⟨by simpa using hb, htk, hb1, hb5, hb12, hb14⟩
        · exact hr rc hrc⟩)

end

/-! ## The assembly -/

theorem blockRecNamesUnreserved_true {C : Ctx} (hok : CtxOK C) (s : AState) (hp : s.pins = C.pins) :
    ∀ (rs : List RecShape), (∀ rc ∈ rs, pinIn C 1 4 rc.cvR.name = false ∧ pinIn C 5 11 rc.cvR.name = false ∧
      pinIn C 12 13 rc.cvR.name = false ∧ pinIn C 14 32 rc.cvR.name = false) →
      blockRecNamesUnreserved rs s = .ok (true, s)
  | [], _ => rfl
  | rc :: rs, h => by
    simp only [blockRecNamesUnreserved]
    obtain ⟨a, b, c, d⟩ := h rc List.mem_cons_self
    rw [am_bind_run (reservedRecName_false hok hp rc.cvR.name a b c d)]
    simp only [Bool.false_eq_true, ite_false]
    exact blockRecNamesUnreserved_true hok s hp rs (fun r hr => h r (List.mem_cons_of_mem _ hr))

/-- The simplified twin the port runs after the per-record checks: the generated names, both inclusions, the
records' names distinct. -/
def trkM (p : BlockShape) (X : CheckError) : AM Unit :=
  p.members.mapM (fun m => internNNode (.str m.cvT.name "rec")) >>= fun want =>
    if (((p.recs.map (·.cvR.name)).length == want.length && want.all ((p.recs.map (·.cvR.name)).contains ·) &&
        (p.recs.map (·.cvR.name)).all (want.contains ·)) && nameNodup (p.recs.map (·.cvR.name))) = true then pure ()
    else fail X

theorem trk_twin {C : Ctx} (hok : CtxOK C) (p : BlockShape) (block : List IConstantInfo) (hsp : SplitOK p block)
    (hne : p.members ≠ []) (hlps : blockRecLpsOk p = true) (htg : ∀ rc ∈ p.recs, rc.tgt < p.k)
    (hpin : ∀ rc ∈ p.recs, pinIn C 1 4 rc.cvR.name = false ∧ pinIn C 5 11 rc.cvR.name = false ∧
      pinIn C 12 13 rc.cvR.name = false ∧ pinIn C 14 32 rc.cvR.name = false) (X : CheckError) :
    ∀ a s s', s.pins = C.pins → trkM p X s = .ok (a, s') → targetRecPins p block s = .ok (a, s') := by
  intro a s s' hps h
  obtain ⟨cvTs, cs, rs, hbs, hk, hr, hcn⟩ := hsp
  obtain ⟨ms0, mrest, hm⟩ := List.exists_cons_of_ne_nil hne
  have hown : p.recs.filter (fun rc => decide (rc.tgt < p.k)) = p.recs :=
    List.filter_eq_self.mpr (fun rc hrc => by simp [htg rc hrc])
  have haux : p.recs.filter (fun rc => !decide (rc.tgt < p.k)) = [] :=
    List.filter_eq_nil_iff.mpr (fun rc hrc => by simp [htg rc hrc])
  unfold trkM at h
  obtain ⟨want, s1, hw, h2⟩ := AM.bind_ok h
  split at h2
  swap
  · exact (AM.fail_ok h2).elim
  rename_i hcond
  obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
  simp only [Bool.and_eq_true] at hcond
  obtain ⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩ := hcond
  unfold targetRecPins
  simp only [hlps, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
  rw [am_bind_run (blockRecNamesUnreserved_true hok s hps p.recs hpin)]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind, hown, haux, blockRecNameSetOk, bind_assoc]
  rw [am_bind_run hw]
  simp only [hc1, hc2, hc3, hc4, hm, hbs, hk, hr, hcn, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    pure_bind, List.length_nil, List.range_zero, List.mapM_nil, List.map_nil, List.all_nil, beq_self_eq_true,
    BlockShape.k]
  rfl

def trkSh := ofString "trk_sh"
def trkOm := ofString "trk_om"
def trkOr := ofString "trk_or"
def trkK := ofString "trk_k"
def trkNr := ofString "trk_nr"
def trkP0 := ofString "trk_p0"
def trkQ := ofString "trk_q"
def trkLq := ofString "trk_lq"
def trkLg := ofString "trk_lg"
def trkE := ofString "trk_e"
def trkEl := ofString "trk_el"
def trkB := ofString "trk_b"
def trkX := ofString "trk_x"
def trkWb := ofString "trk_wb"
def trkGb := ofString "trk_gb"
def trkA := ofString "trk_a"
def fTrk := ofString "targetRecPinsAll"

def trkParams : List MlS := [trkSh]
def trkLocals : List MlS := [trkOm, trkOr, trkK, trkNr, trkP0, trkQ, trkLq, trkLg, trkE, trkEl, trkB, trkX, trkWb,
  trkGb, trkA]

def trkRest (C : Ctx) : ProgHOL 64 :=
  .seq (.call (some (some (.local, trkX), none)) fTrl [vv trkOr, .const 0, vv trkNr, vv trkE, vv trkK])
  (allocP C trkWb (.shift .lsl (.op .add [vv trkK, .const 1]) (.const 3))
  (.seq (.store (vv trkWb) (vv trkK))
  (.seq (.call (some (some (.local, trkX), none)) fTrw [vv trkOm, vv trkWb, .const 0, vv trkK])
  (allocP C trkGb (.shift .lsl (.op .add [vv trkNr, .const 1]) (.const 3))
  (.seq (.store (vv trkGb) (vv trkNr))
  (.seq (.call (some (some (.local, trkX), none)) fTrg [vv trkOr, vv trkGb, .const 0, vv trkNr])
  (.seq (.call (some (some (.local, trkA), none)) fBai [vv trkWb, .const 0, vv trkK, vv trkGb, vv trkNr])
  (.ite (.cmp .equal (vv trkA) (.const 0)) hang
  (.seq (.call (some (some (.local, trkA), none)) fBai [vv trkGb, .const 0, vv trkNr, vv trkWb, vv trkK])
  (.ite (.cmp .equal (vv trkA) (.const 0)) hang
  (.seq (.call (some (some (.local, trkA), none)) fNdg [vv trkGb, .const 0, vv trkNr])
  (.ite (.cmp .equal (vv trkA) (.const 0)) hang (.return (.const 0))))))))))))))

def trkBody (C : Ctx) : ProgHOL 64 := prologue trkLocals
  (.seq (.assign .local trkOm (.load .one (vv trkSh)))
  (.seq (.assign .local trkOr (.load .one (.op .add [vv trkSh, .const 8])))
  (.seq (.assign .local trkK (.load .one (vv trkOm)))
  (.seq (.assign .local trkNr (.load .one (vv trkOr)))
  (.ite (.cmp .equal (vv trkNr) (vv trkK))
    (.seq (.assign .local trkP0 (.load .one (.op .add [vv trkOm, .const 8])))
    (.seq (.assign .local trkQ (.load .one (vv trkP0)))
    (.seq (.assign .local trkLq (.load .one (.op .add [vv trkQ, .const 8])))
    (.seq (.assign .local trkLg (.load .one (.op .add [vv trkSh, .const 40])))
    (.ite (.cmp .equal (vv trkLg) (.const 0))
      (.seq (.assign .local trkE (vv trkLq)) (trkRest C))
      (.seq (.assign .local trkEl (.load .one (.op .add [vv trkSh, .const 24])))
      (alloc2 C trkB (.const 1) (vv trkEl)
      (.seq (.call (some (some (.local, trkE), none)) fCat [vv trkB, vv trkLq, .const 0])
        (trkRest C)))))))))
    hang)))))

structure TRKCodes (C : Ctx) : Prop where
  trl : TRLCodes C
  cat : CatCodes C
  nstr : C.code.lookup Front.fInternNStr =
    some ([(Front.pKeyN, .one), (lEn, .one), (lEp, .one), (lHn, .one)], Front.nameStrBody, .one)
  trw : C.code.lookup fTrw = some (trwParams.map (fun p => (p, ShapeHOL.one)), trwBody C, .one)
  trg : C.code.lookup fTrg = some (trgParams.map (fun p => (p, ShapeHOL.one)), trgBody, .one)
  ndh : C.code.lookup fNdh = some (ndhParams.map (fun p => (p, ShapeHOL.one)), ndhBody, .one)
  ndg : C.code.lookup fNdg = some (ndgParams.map (fun p => (p, ShapeHOL.one)), ndgBody, .one)
  bai : C.code.lookup fBai = some (baiParams.map (fun p => (p, ShapeHOL.one)), baiBody, .one)
  self : C.code.lookup fTrk = some (trkParams.map (fun p => (p, ShapeHOL.one)), trkBody C, .one)

section
variable {σ : Type}

theorem trk_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ trkLocals → (ctxEnv C ++ trkParams.zip vals).get x = none :=
  Knot.params_none C trkLocals trkParams vals (by decide) (by decide)

/-- A fresh block of `n + 1` cells, its length word stored: the frozen prefix and the length cell. -/
theorem alloc_len_blk {H2 ws : List (BitVec 64)} {n : Nat} (hws : ws.length = n + 1) :
    let B := (H2 ++ ws).set H2.length (BitVec.ofNat 64 n)
    B.length = H2.length + (n + 1) ∧ H2 <+: B ∧ B[H2.length]? = some (BitVec.ofNat 64 n) := by
  intro B
  refine ⟨by simp [B, hws], prefix_of_get? (by simp [B, hws]) (fun j hj => ?_), ?_⟩
  · simp only [B]; rw [List.getElem?_set_ne (by omega), List.getElem?_append_left hj]
  · simp only [B]; rw [List.getElem?_set_self (by simp [hws])]

set_option maxHeartbeats 64000000 in
/-- The tail of `trk`: the per-record loop, the two name blocks, the inclusions and the distinctness. -/
theorem trkRest_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hf : FrontOK C)
    (hc : TRKCodes C) (p : BlockShape) (block : List IConstantInfo) (hsp : SplitOK p block) (hne : p.members ≠ [])
    (hml : p.members.length < 2 ^ 58) (hrc : p.recs.length = p.members.length)
    (hlr : ∀ rc ∈ p.recs, rc.cvR.levelParams.length < 2 ^ 59)
    (om orr : Nat) (hM : PtrsRep C C.H om (MemberRep C C.H) p.members) (hR : PtrsRep C C.H orr (RecRep C C.H) p.recs)
    (Hx : List (BitVec 64)) (hpx : C.H <+: Hx) (ys : List NIdx)
    (hys : ∀ rc : RecShape, (if p.large then rc.cvR.levelParams == p.elim :: p.lps else rc.cvR.levelParams == p.lps) =
      (rc.cvR.levelParams == ys))
    (oe : Nat) (hbe : EBlk Hx oe (ys.map Enc.idxW)) (hly : ys.length < 2 ^ 59) (s : AState) (hpins : s.pins = C.pins)
    (Γ : Env) (M : Mem)
    (gOr : Γ.get trkOr = some (cellA C orr)) (gNr : Γ.get trkNr = some (BitVec.ofNat 64 p.recs.length))
    (gE : Γ.get trkE = some (cellA C oe)) (gK : Γ.get trkK = some (BitVec.ofNat 64 p.members.length))
    (gOm : Γ.get trkOm = some (cellA C om)) :
    SpecR (σ := σ) (Inv (ctxH C Hx) s Γ M (ctxLocals ++ trkLocals)) (trkRest C) s (targetRecPins p block)
      (Decl.PostU C) := by
  unfold trkRest
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
  have hHN' : Hx.length ≤ C.HN := hHN
  have hlay := hok.heapLay
  refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => targetRecPins p block) (by simp) ?_
  refine specR_callNIH (C := ctxH C Hx) trkX fTrl trlParams [vv trkOr, .const 0, vv trkNr, vv trkE, vv trkK] trlBody
    [cellA C orr, BitVec.ofNat 64 0, BitVec.ofNat 64 p.recs.length, cellA C oe, BitVec.ofNat 64 p.members.length]
    (by decide) rfl (by decide) hc.trl.self
    ⟨by simp [sev, gOr], rfl, by simp [sev, gNr], by simp [sev, gE], by simp [sev, gK], trivial⟩
    (PostTRL (ctxH C Hx) s ys p.members.length (p.recs.drop 0))
    (fun _ _ s' H' => s' = s ∧ ∀ rc ∈ p.recs, RecPinOK (ctxH C Hx) ys p.members.length rc)
    (fun a w s' st ⟨H', hp', he, hs', hr⟩ => ⟨H', hp', ⟨he, by simpa using hr⟩, hs'⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu trlParams _ rfl hlk)
      (trl_spec (ctxH C Hx) (ctxOK_H hok Hx) (by ctx_tr hc.trl) p.recs orr
        (ptrsRep_mono hpx (fun _ _ => recRep_mono hpx) hR) (by omega) ys oe hbe hly hlr p.members.length (by omega)
        _ 0 Hx s rfl (Nat.zero_le _) (List.prefix_refl _)))
    (fun _ w s1 H1 hp1 ⟨he, hrok⟩ => ?_)
  subst he
  have hp1' : Hx <+: H1 := hp1
  have hpC1 : C.H <+: H1 := hpx.trans hp1'
  have hlps : blockRecLpsOk p = true := by
    unfold blockRecLpsOk
    rw [List.all_eq_true]
    intro rc hrc
    rw [hys rc]
    simp [(hrok rc hrc).1]
  refine specR_okMono (fun a s' h => trk_twin hok p block hsp hne hlps
    (fun rc hrc => (hrok rc hrc).2.1)
    (fun rc hrc => let h := hrok rc hrc; ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)
    (.internal "targetRecPins") a s1 s' hpins h) ?_
  unfold trkM
  -- the generated names' block
  refine specR_allocI (C := ctxH C H1) trkWb _ (p.members.length + 1) (by omega) (by decide) (fun v => ?_)
    (fun H2 ws hp2 hws hroom => ?_)
  · simp +decide [sev, Env.get_cons, gK]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hp2' : H1 <+: H2 := hp2
  have hq0 : H2.length < (ctxH (ctxH C H1) (H2 ++ ws)).H.length := by show H2.length < (H2 ++ ws).length; simp; omega
  refine specR_heapStoreI (ctxOK_H hok _) (vv trkWb) (vv trkK) H2.length hq0 (BitVec.ofNat 64 p.members.length)
    (by simp +decide [sev, Env.get_cons] <;> rfl) (by simp +decide [sev, Env.get_cons, gK]) ?_
  change SpecR (Inv (ctxH C ((H2 ++ ws).set H2.length (BitVec.ofNat 64 p.members.length))) _ _ _ _) _ _ _ _
  obtain ⟨hBlen, hpB, hB0⟩ := alloc_len_blk (H2 := H2) (n := p.members.length) hws
  generalize (H2 ++ ws).set H2.length (BitVec.ofNat 64 p.members.length) = B at hBlen hpB hB0 ⊢
  let Hc := B.take (H2.length + 1)
  have hpcB : Hc <+: B := List.take_prefix _ _
  have hpc : H2 <+: Hc := by
    refine prefix_of_get? (by simp [Hc]; omega) (fun j hj => ?_)
    simp only [Hc]; rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hj]
    exact get_prefix (List.getElem?_eq_getElem hj) hpB
  have hHc0 : Hc[H2.length]? = some (BitVec.ofNat 64 p.members.length) := by
    simp only [Hc]; rw [List.getElem?_take_of_lt (by omega)]; exact hB0
  have hpCc : C.H <+: Hc := hpC1.trans (hp2'.trans hpc)
  refine specR_callNIG (C := ctxH C B) trkX fTrw trwParams [vv trkOm, vv trkWb, .const 0, vv trkK] (trwBody C)
    [cellA C om, cellA C H2.length, BitVec.ofNat 64 0, BitVec.ofNat 64 p.members.length] (by decide) rfl
    (by decide) hc.trw
    ⟨by simp +decide [sev, Env.get_cons, gOm], by simp +decide [sev, Env.get_cons]; rfl, rfl,
      by simp +decide [sev, Env.get_cons, gK], trivial⟩
    (PostTRW C Hc H2.length 0 p.members.length)
    (fun r w s' H' => Hc <+: H' ∧ r.length + 0 = p.members.length ∧
      ∀ j (hj : j < r.length), H'[H2.length + 1 + 0 + j]? = some (Enc.idxW r[j]))
    (fun r w s' st ⟨H', hp', hs', hl', hc'⟩ => ⟨H', ⟨hp', hl', hc'⟩, hs'⟩)
    (fun u hu _ hlk => by
      have h := trw_spec (σ := σ) ra C hok hf hc.nstr hc.trw p.members om H2.length C.H hM hml _ 0 B Hc s1 rfl
        (Nat.zero_le _) hpCc (by simp [Hc] <;> omega) hpcB (by omega)
      rw [List.drop_zero] at h
      exact Knot.specR_of_pre u (pre_of_lookups hu trwParams _ rfl hlk) h)
    (fun want w s2 H3 ⟨hp3, hwl, hwc⟩ => ?_)
  have hwl' : want.length = p.members.length := by omega
  have hwb : BlkAt H3 H2.length (want.map Enc.idxW) := by
    refine ⟨by simpa [hwl'] using get_prefix hHc0 hp3, fun j hj => ?_⟩
    simp only [List.length_map] at hj
    simpa using hwc j hj
  have hp3' : H1 <+: H3 := hp2'.trans (hpc.trans hp3)
  -- the records' names' block
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN3 => ?_)
  have hHN3' : H3.length ≤ C.HN := hHN3
  refine specR_allocI (C := ctxH C H3) trkGb _ (p.recs.length + 1) (by omega) (by decide) (fun v => ?_)
    (fun H4 ws4 hp4 hws4 hroom4 => ?_)
  · simp +decide [sev, Env.get_cons, gNr]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hp4' : H3 <+: H4 := hp4
  have hq4 : H4.length < (ctxH (ctxH C H3) (H4 ++ ws4)).H.length := by show H4.length < (H4 ++ ws4).length; simp; omega
  refine specR_heapStoreI (ctxOK_H hok _) (vv trkGb) (vv trkNr) H4.length hq4 (BitVec.ofNat 64 p.recs.length)
    (by simp +decide [sev, Env.get_cons] <;> rfl) (by simp +decide [sev, Env.get_cons, gNr]) ?_
  change SpecR (Inv (ctxH C ((H4 ++ ws4).set H4.length (BitVec.ofNat 64 p.recs.length))) _ _ _ _) _ _ _ _
  obtain ⟨hB4len, hpB4, hB40⟩ := alloc_len_blk (H2 := H4) (n := p.recs.length) hws4
  generalize (H4 ++ ws4).set H4.length (BitVec.ofNat 64 p.recs.length) = B4 at hB4len hpB4 hB40 ⊢
  let Hc4 := B4.take (H4.length + 1)
  have hpcB4 : Hc4 <+: B4 := List.take_prefix _ _
  have hpc4 : H4 <+: Hc4 := by
    refine prefix_of_get? (by simp [Hc4]; omega) (fun j hj => ?_)
    simp only [Hc4]; rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hj]
    exact get_prefix (List.getElem?_eq_getElem hj) hpB4
  have hHc40 : Hc4[H4.length]? = some (BitVec.ofNat 64 p.recs.length) := by
    simp only [Hc4]; rw [List.getElem?_take_of_lt (by omega)]; exact hB40
  have hpCc4 : C.H <+: Hc4 := hpC1.trans (hp3'.trans (hp4'.trans hpc4))
  refine specR_pureBind () ?_
  refine specR_callNIG (C := ctxH C B4) trkX fTrg trgParams [vv trkOr, vv trkGb, .const 0, vv trkNr] trgBody
    [cellA C orr, cellA C H4.length, BitVec.ofNat 64 0, BitVec.ofNat 64 p.recs.length] (by decide) rfl (by decide) hc.trg
    ⟨by simp +decide [sev, Env.get_cons, gOr], by simp +decide [sev, Env.get_cons]; rfl, rfl,
      by simp +decide [sev, Env.get_cons, gNr], trivial⟩
    (fun a w s' st => (pure () : AM Unit) s2 = .ok (a, s') ∧ PostTRG C Hc4 H4.length p.recs 0 B4.length a w s' st)
    (fun a w s' H' => s' = s2 ∧ Hc4 <+: H' ∧
      ∀ j (hj : j < p.recs.length), H'[H4.length + 1 + j]? = some (Enc.idxW p.recs[j].cvR.name))
    (fun a w s' st ⟨hr, H', hp', hl', hs', hc'⟩ => by
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
      obtain ⟨-, rfl⟩ := hr
      exact ⟨H', ⟨rfl, hp', fun j hj => hc' j hj (Nat.zero_le _)⟩, hs'⟩)
    (fun u hu _ hlk => specR_run (fun w hw => by
      subst hw
      exact trg_spec C hok hc.trg p.recs orr H4.length hR (by omega) _ 0 B4 Hc4 s2 rfl (Nat.zero_le _) hpCc4
        (by simp [Hc4]) hpcB4 (by omega) _ (pre_of_lookups hu trgParams _ rfl hlk)))
    (fun a w s' H5 ⟨hs', hp5, hgc⟩ => ?_)
  subst s'
  have hp5' : H3 <+: H5 := hp4'.trans (hpc4.trans hp5)
  have hpC5 : C.H <+: H5 := hpC1.trans (hp3'.trans hp5')
  have hgb : BlkAt H5 H4.length ((p.recs.map (·.cvR.name)).map Enc.idxW) := by
    refine ⟨by simpa using get_prefix hHc40 hp5, fun j hj => ?_⟩
    simp only [List.length_map] at hj
    simpa using hgc j hj
  have hwb5 : BlkAt H5 H2.length (want.map Enc.idxW) := blkAt_mono hwb hp5'
  -- the twin's condition, test by test
  have hgl : (p.recs.map (·.cvR.name)).length = want.length := by simp [hwl', hrc]
  refine specR_congr (m' := (pure ((want.drop 0).all ((p.recs.map (·.cvR.name)).contains ·)) : AM Bool) >>= fun a =>
    if a = true then ((pure (((p.recs.map (·.cvR.name)).drop 0).all (want.contains ·)) : AM Bool) >>= fun b =>
      if b = true then ((pure (nameNodup ((p.recs.map (·.cvR.name)).drop 0)) : AM Bool) >>= fun c =>
        if c = true then pure () else fail (.internal "targetRecPins")) else fail (.internal "targetRecPins"))
    else fail (.internal "targetRecPins"))
    (by
      simp only [List.drop_zero, pure_bind, hgl, beq_self_eq_true, Bool.true_and]
      cases want.all ((p.recs.map (·.cvR.name)).contains ·) <;>
        cases (p.recs.map (·.cvR.name)).all (want.contains ·) <;>
        cases nameNodup (p.recs.map (·.cvR.name)) <;> rfl) ?_
  refine specR_callNIH (C := ctxH C H5) trkA fBai baiParams [vv trkWb, .const 0, vv trkK, vv trkGb, vv trkNr] baiBody
    [cellA C H2.length, BitVec.ofNat 64 0, BitVec.ofNat 64 want.length, cellA C H4.length,
      BitVec.ofNat 64 (p.recs.map (·.cvR.name)).length] (by decide) rfl (by decide) hc.bai
    ⟨by simp +decide [sev, Env.get_cons]; rfl, rfl, by simp +decide [sev, Env.get_cons, gK, hwl'],
      by simp +decide [sev, Env.get_cons]; rfl, by simp +decide [sev, Env.get_cons, gNr], trivial⟩
    (PostB (ctxH C H5)) (fun b w _ _ => w = boolW b) (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu baiParams _ rfl hlk)
      (bai_spec C hc.ndh hc.bai want (p.recs.map (·.cvR.name)) H2.length H4.length (by omega) (by simp; omega)
        _ 0 H5 s2 hpC5 hwb5 hgb rfl (Nat.zero_le _)))
    (fun b1 w s3 H6 hp6 hw => ?_)
  subst hw
  have hp6' : H5 <+: H6 := hp6
  cases b1
  · exact specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
    (fun h => absurd rfl h) (fun _ => ?_)
  simp only [↓reduceIte]
  refine specR_callNIH (C := ctxH C H6) trkA fBai baiParams [vv trkGb, .const 0, vv trkNr, vv trkWb, vv trkK] baiBody
    [cellA C H4.length, BitVec.ofNat 64 0, BitVec.ofNat 64 (p.recs.map (·.cvR.name)).length, cellA C H2.length,
      BitVec.ofNat 64 want.length] (by decide) rfl (by decide) hc.bai
    ⟨by simp +decide [sev, Env.get_cons]; rfl, rfl, by simp +decide [sev, Env.get_cons, gNr],
      by simp +decide [sev, Env.get_cons]; rfl, by simp +decide [sev, Env.get_cons, gK, hwl'], trivial⟩
    (PostB (ctxH C H6)) (fun b w _ _ => w = boolW b) (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu baiParams _ rfl hlk)
      (bai_spec C hc.ndh hc.bai (p.recs.map (·.cvR.name)) want H4.length H2.length (by simp; omega) (by omega)
        _ 0 H6 s3 (hpC5.trans hp6') (blkAt_mono hgb hp6') (blkAt_mono hwb5 hp6') rfl (Nat.zero_le _)))
    (fun b2 w s4 H7 hp7 hw => ?_)
  subst hw
  have hp7' : H6 <+: H7 := hp7
  cases b2
  · exact specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
    (fun h => absurd rfl h) (fun _ => ?_)
  simp only [↓reduceIte]
  refine specR_callNIH (C := ctxH C H7) trkA fNdg ndgParams [vv trkGb, .const 0, vv trkNr] ndgBody
    [cellA C H4.length, BitVec.ofNat 64 0, BitVec.ofNat 64 (p.recs.map (·.cvR.name)).length] (by decide) rfl
    (by decide) hc.ndg
    ⟨by simp +decide [sev, Env.get_cons]; rfl, rfl, by simp +decide [sev, Env.get_cons, gNr], trivial⟩
    (PostB (ctxH C H7)) (fun b w _ _ => w = boolW b) (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ndgParams _ rfl hlk)
      (ndg_spec C hc.ndh hc.ndg (p.recs.map (·.cvR.name)) H4.length (by simp; omega) _ 0 H7 s4
        ((hpC5.trans hp6').trans hp7') (blkAt_mono (blkAt_mono hgb hp6') hp7') rfl (Nat.zero_le _)))
    (fun b3 w s5 H8 hp8 hw => ?_)
  subst hw
  have hp8' : H7 <+: H8 := hp8
  cases b3
  · exact specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
    (fun h => absurd rfl h) (fun _ => ?_)
  simp only [↓reduceIte]
  exact specR_returnI _ 0 rfl (fun t ht => ⟨H8, ((hpC5.trans hp6').trans hp7').trans hp8',
    sr_of_eq ht.sr rfl rfl rfl rfl⟩)

set_option maxHeartbeats 64000000 in
/-- **`targetRecPins`** of an unnested block of any member count (one recursor per member, any order). -/
theorem trk_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hf : FrontOK C)
    (hc : TRKCodes C) (p : BlockShape) (block : List IConstantInfo) (hsp : SplitOK p block) (hne : p.members ≠ [])
    (hml : p.members.length < 2 ^ 58) (osh : Nat) (hsh : ShapeRep C C.H osh p)
    (hlq : p.lps.length < 2 ^ 58) (hlr : ∀ rc ∈ p.recs, rc.cvR.levelParams.length < 2 ^ 59)
    (s : AState) (hpins : s.pins = C.pins) :
    SpecR (σ := σ) (Pre C s (trkParams.zip [cellA C osh])) (trkBody C) s (targetRecPins p block) (Decl.PostU C) := by
  refine specR_prologue (Decl.postU_locals _) (trk_none _ _) ?_
  obtain ⟨⟨om, hom, hM⟩, ⟨or_, hor, hR⟩, hnPe, hel, hrs, hlg, hip⟩ := hsh
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
  have hHN' : C.H.length ≤ C.HN := hHN
  have hlay := hok.heapLay
  refine UD.specR_heapLoadI' (C := ctxH C C.H) trkOm (vv trkSh) osh _ hom (by decide)
    (by simp +decide [sev, Env.get, trkParams, ctxEnv]; rfl) ?_
  refine UD.specR_heapLoadI' (C := ctxH C C.H) trkOr _ (osh + 1) _ hor (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, trkParams, ctxEnv]; exact cellA_add8 C osh) ?_
  refine UD.specR_heapLoadI' (C := ctxH C C.H) trkK (vv trkOm) om _ hM.1 (by decide)
    (by simp [sev, Env.get_cons]; rfl) ?_
  refine UD.specR_heapLoadI' (C := ctxH C C.H) trkNr (vv trkOr) or_ _ hR.1 (by decide)
    (by simp [sev, Env.get_cons]; rfl) ?_
  have hrl : p.recs.length < 2 ^ 61 := by
    rcases Nat.eq_zero_or_pos p.recs.length with h0 | hpos
    · omega
    · obtain ⟨o', h1, -⟩ := hR.2 (p.recs.length - 1) (by omega)
      have := (List.getElem?_eq_some_iff.mp h1).1; omega
  by_cases hl1 : p.recs.length = p.members.length
  swap
  · have hne' : BitVec.ofNat 64 p.recs.length ≠ BitVec.ofNat 64 p.members.length := fun h => hl1 (by
      have := congrArg BitVec.toNat h; simp at this; omega)
    exact specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne')
      (fun h => absurd rfl h) (fun _ => specR_hangI)
  refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hl1])
    (fun _ => ?_) (fun h => absurd h (by decide))
  obtain ⟨ms0, mrest, hm⟩ := List.exists_cons_of_ne_nil hne
  have hlpsP : p.lps = ms0.cvT.levelParams := by simp [BlockShape.lps, hm]
  obtain ⟨o0, ho0, hmr⟩ := hM.2 0 (by rw [hm]; simp)
  simp only [Nat.add_zero] at ho0
  have hm0 : p.members[0]'(by rw [hm]; simp) = ms0 := by simp [hm]
  rw [hm0] at hmr
  obtain ⟨⟨oq, hoq, hcvq⟩, -, -, -⟩ := hmr
  obtain ⟨hqn, ⟨wq, hwq, hlq'⟩, -⟩ := hcvq
  obtain ⟨olq, rfl, hblq⟩ := enlist_cell hlq'
  refine UD.specR_heapLoadI' (C := ctxH C C.H) trkP0 _ (om + 1) _ ho0 (by decide)
    (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C om) ?_
  refine UD.specR_heapLoadI' (C := ctxH C C.H) trkQ (vv trkP0) o0 _ hoq (by decide)
    (by simp [sev, Env.get_cons]; rfl) ?_
  refine UD.specR_heapLoadI' (C := ctxH C C.H) trkLq _ (oq + 1) _ hwq (by decide)
    (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C oq) ?_
  refine UD.specR_heapLoadI' (C := ctxH C C.H) trkLg _ (osh + 5) _ hlg (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, trkParams, ctxEnv]; exact cellA_add_ofNat C osh 5) ?_
  rw [hlpsP] at hlq
  cases hlarge : p.large
  · refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, boolW]) (fun _ => ?_)
      (fun h => absurd h (by decide))
    refine specR_assignI trkE (vv trkLq) (cellA C olq) (by decide) (by simp +decide [sev, Env.get_cons]) ?_
    exact trkRest_spec ra C hok hf hc p block hsp hne hml hl1 hlr om or_ hM hR C.H (List.prefix_refl _)
      ms0.cvT.levelParams (fun rc => by simp [hlarge, hlpsP]) olq hblq (by omega) s hpins _ _
      (by simp +decide [Env.get_cons]) (by simp +decide [Env.get_cons]) (by simp +decide [Env.get_cons])
      (by simp +decide [Env.get_cons]) (by simp +decide [Env.get_cons])
  · refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, boolW]) (fun h => absurd rfl h) (fun _ => ?_)
    refine UD.specR_heapLoadI' (C := ctxH C C.H) trkEl _ (osh + 3) _ hel (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, trkParams, ctxEnv]; exact cellA_add_ofNat C osh 3) ?_
    refine specR_alloc2I (ctxOK_H hok C.H) trkB (.const 1) (vv trkEl) (BitVec.ofNat 64 1) (Enc.idxW p.elim)
      (by decide) (fun _ => rfl) (fun _ => by simp +decide [sev, Env.get_cons]) (fun H2 ws2 hp2 hws2 => ?_)
    obtain ⟨k0, k1⟩ := img2_get H2 ws2 (BitVec.ofNat 64 1) (Enc.idxW p.elim) hws2
    have hp2' : C.H <+: _ := (hp2 : C.H <+: H2).trans (img2_prefix H2 ws2 (BitVec.ofNat 64 1) (Enc.idxW p.elim) hws2)
    have hb2 : BlkAt (((H2 ++ ws2).set H2.length (BitVec.ofNat 64 1)).set (H2.length + 1) (Enc.idxW p.elim))
        H2.length [Enc.idxW p.elim] := ⟨by simpa using k0, fun i hi => by simp at hi; subst hi; simpa using k1⟩
    refine specR_callPure (C := ctxH C _) trkE fCat catParams [vv trkB, vv trkLq, .const 0] catBody
      [cellA C H2.length, cellA C olq, BitVec.ofNat 64 0] ([Enc.idxW p.elim] ++ (ms0.cvT.levelParams.map Enc.idxW).drop 0)
      (by decide) rfl (by decide) hc.cat.self
      ⟨by simp [sev, Env.get_cons]; rfl, by simp +decide [sev, Env.get_cons] <;> rfl, rfl, trivial⟩
      (fun r w s' st => ∃ H' o, _ <+: H' ∧ s' = s ∧ w = cellA C o ∧ BlkAt H' o r ∧ SR (ctxH C H') s' st)
      (fun r w s' H' => ∃ o, w = cellA C o ∧ BlkAt H' o r)
      (fun r w s' st ⟨H', o, hp', hs', hw, hb', hsr⟩ => ⟨H', hp', ⟨o, hw, hb'⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu catParams _ rfl hlk)
        (cat_spec C hok hc.cat (ms0.cvT.levelParams.map Enc.idxW) olq (by simp; omega) _ 0 _ H2.length _ s rfl
          (by omega) hb2 (blkAt_mono hblq hp2')))
      (fun w H3 hp3 ⟨o3, hw3, hb3⟩ => ?_)
    subst hw3
    have hp3' : _ <+: H3 := hp3
    have hb3' : EBlk H3 o3 ((p.elim :: ms0.cvT.levelParams).map Enc.idxW) := by
      have h : BlkAt H3 o3 ((p.elim :: ms0.cvT.levelParams).map Enc.idxW) := by simpa using hb3
      exact h
    have hpC3 : C.H <+: H3 := hp2'.trans hp3'
    exact trkRest_spec ra C hok hf hc p block hsp hne hml hl1 hlr om or_ hM hR H3 hpC3
      (p.elim :: ms0.cvT.levelParams) (fun rc => by simp [hlarge, hlpsP]) o3 hb3' (by simp; omega) s hpins _ _
      (by simp +decide [Env.get_cons]) (by simp +decide [Env.get_cons]) (by simp +decide [Env.get_cons])
      (by simp +decide [Env.get_cons]) (by simp +decide [Env.get_cons])

end

end ConPanqueque.T.Ind
