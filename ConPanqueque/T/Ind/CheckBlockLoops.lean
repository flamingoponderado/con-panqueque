import ConPanqueque.T.Ind.KindsFlat
import ConPanqueque.T.Ind.KindDecode
import ConPanqueque.T.Ind.IotaPartsAt

/-!
# `checkBlock`'s per-class and per-recursor reads (any member count)

`ccm`: every class of the pass sits at a member, its parameters fewer than `2^58` (else hang).
`rtk`: every recursor record's target is a member (else hang: a nested block's auxiliary recursor).
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

def cfbC := ofString "cfb_c"
def cfbJ := ofString "cfb_j"
def cfbN := ofString "cfb_n"
def cfbNf := ofString "cfb_nf"
def cfbR := ofString "cfb_r"
def fCfb := ofString "ctorFieldsBound"

def cfbParams : List MlS := [cfbC, cfbJ, cfbN]
def cfbLocals : List MlS := [cfbNf, cfbR]

/-- Every constructor's field count (pair block at `cfbC`, from `j`) below `2 ^ 56` (else hang). -/
def cfbBody : ProgHOL 64 := prologue cfbLocals
  (.ite (.cmp .lower (vv cfbJ) (vv cfbN))
    (.seq (.assign .local cfbNf (.load .one (.op .add [vv cfbC, .op .add [.panop .mul [vv cfbJ, .const 16], .const 16]])))
    (guardP cfbNf 56
    (.seq (.call (some (some (.local, cfbR), none)) fCfb [vv cfbC, .op .add [vv cfbJ, .const 1], vv cfbN])
      (.return (.const 0)))))
    (.return (.const 0)))

def ccmOms := ofString "ccm_oms"
def ccmI := ofString "ccm_i"
def ccmN := ofString "ccm_n"
def ccmOp := ofString "ccm_op"
def ccmMw := ofString "ccm_mw"
def ccmOa := ofString "ccm_oa"
def ccmOd := ofString "ccm_od"
def ccmNd := ofString "ccm_nd"
def ccmR := ofString "ccm_r"
def ccmOc := ofString "ccm_oc"
def ccmNc := ofString "ccm_nc"
def fCcm := ofString "classesAtMembers"

def ccmParams : List MlS := [ccmOms, ccmI, ccmN]
def ccmLocals : List MlS := [ccmOp, ccmMw, ccmOa, ccmOd, ccmNd, ccmR, ccmOc, ccmNc]

def ccmBody : ProgHOL 64 := prologue ccmLocals
  (.ite (.cmp .lower (vv ccmI) (vv ccmN))
    (.seq (.assign .local ccmOp (.load .one (.op .add [vv ccmOms, .op .add [.panop .mul [vv ccmI, .const 8], .const 8]])))
    (.seq (.assign .local ccmOa (.load .one (.op .add [vv ccmOp, .const 24])))
    (.seq (.assign .local ccmOd (.load .one (.op .add [vv ccmOa, .const 16])))
    (.seq (.assign .local ccmNd (.load .one (vv ccmOd)))
    (guardP ccmNd 58
    (.seq (.assign .local ccmOc (.load .one (.op .add [vv ccmOp, .const 8])))
    (.seq (.assign .local ccmNc (.load .one (vv ccmOc)))
    (.seq (.call (some (some (.local, ccmR), none)) fCfb [vv ccmOc, .const 0, vv ccmNc])
    (.seq (.call (some (some (.local, ccmR), none)) fCcm [vv ccmOms, .op .add [vv ccmI, .const 1], vv ccmN])
      (.return (.const 0)))))))))))
    (.return (.const 0)))

def rtkOr := ofString "rtk_or"
def rtkI := ofString "rtk_i"
def rtkN := ofString "rtk_n"
def rtkK := ofString "rtk_k"
def rtkRr := ofString "rtk_rr"
def rtkTg := ofString "rtk_tg"
def rtkR := ofString "rtk_r"
def fRtk := ofString "recsAtMembers"

def rtkParams : List MlS := [rtkOr, rtkI, rtkN, rtkK]
def rtkLocals : List MlS := [rtkRr, rtkTg, rtkR]

def rtkBody : ProgHOL 64 := prologue rtkLocals
  (.ite (.cmp .lower (vv rtkI) (vv rtkN))
    (.seq (.assign .local rtkRr (.load .one (.op .add [vv rtkOr, .op .add [.panop .mul [vv rtkI, .const 8], .const 8]])))
    (.seq (.assign .local rtkTg (.load .one (.op .add [vv rtkRr, .const 24])))
    (.ite (.cmp .lower (vv rtkTg) (vv rtkK))
      (.seq (.call (some (some (.local, rtkR), none)) fRtk [vv rtkOr, .op .add [vv rtkI, .const 1], vv rtkN, vv rtkK])
        (.return (vv rtkR)))
      (.return (.const 1)))))
    (.return (.const 0)))

section
variable {σ : Type}

theorem ccm_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ ccmLocals → (ctxEnv C ++ ccmParams.zip vals).get x = none :=
  Knot.params_none C ccmLocals ccmParams vals (by decide) (by decide)

theorem rtk_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ rtkLocals → (ctxEnv C ++ rtkParams.zip vals).get x = none :=
  Knot.params_none C rtkLocals rtkParams vals (by decide) (by decide)

theorem cfb_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ cfbLocals → (ctxEnv C ++ cfbParams.zip vals).get x = none :=
  Knot.params_none C cfbLocals cfbParams vals (by decide) (by decide)

set_option maxHeartbeats 8000000 in
/-- **Every constructor's field count below `2 ^ 56`** from `j` on. -/
theorem cfb_spec (C : Ctx) (hok : CtxOK C)
    (hc : C.code.lookup fCfb = some (cfbParams.map (fun p => (p, ShapeHOL.one)), cfbBody, .one))
    (cs : List (IConstantVal × Nat)) (oc : Nat) (hcr : CtorsRep C C.H oc cs) :
    ∀ f j (s : AState), cs.length - j = f → j ≤ cs.length →
      SpecR (σ := σ) (Pre C s (cfbParams.zip [cellA C oc, BitVec.ofNat 64 j, BitVec.ofNat 64 cs.length])) cfbBody s
        (pure ()) (PostKF C s (∀ c ∈ cs.drop j, c.2 < 2 ^ 56)) := by
  intro f
  induction f with
  | zero =>
    intro j s hf hj
    have hjn : j = cs.length := by omega
    subst hjn
    refine specR_prologue (postKF_locals _ _ _) (cfb_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hlay := hok.heapLay
    have hl : cs.length < 2 ^ 61 := by
      rcases Nat.eq_zero_or_pos cs.length with h0 | hpos
      · omega
      · obtain ⟨o', h1, -⟩ := hcr.2 (cs.length - 1) (by omega)
        have := (List.getElem?_eq_some_iff.mp h1).1
        have : C.H.length ≤ C.HN := hHN
        omega
    have hlw := nd_lt_iff cs.length cs.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, cfbParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    exact specR_returnI _ 0 rfl (fun t ht => ⟨rfl, by simp, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro j s hf hj
    have hjl : j < cs.length := by omega
    refine specR_prologue (postKF_locals _ _ _) (cfb_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hlay := hok.heapLay
    have hl : cs.length < 2 ^ 61 := by
      obtain ⟨o', h1, -⟩ := hcr.2 (cs.length - 1) (by omega)
      have := (List.getElem?_eq_some_iff.mp h1).1
      have : C.H.length ≤ C.HN := hHN
      omega
    have hlw := nd_lt_iff j cs.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, cfbParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hjl])
      (fun _ => ?_) (fun h => absurd h (by decide))
    obtain ⟨occ, hoc1, -, hnf⟩ := hcr.2 j hjl
    have hjb := (List.getElem?_eq_some_iff.mp hoc1).1
    have hHN' : C.H.length ≤ C.HN := hHN
    have hcap := hok.heapCap
    refine UD.specR_heapLoadI' (C := C) cfbNf _ (oc + 2 + 2 * j) _ hnf.1 (by decide)
      (by simp +decide [sev, Env.get, cfbParams, ctxEnv]; exact cellA_pair2 C oc j (by omega)) ?_
    have hnfb := hnf.2
    refine specR_guardI cfbNf cs[j].2 56 (by decide) (by simp [Env.get_cons]) (by omega) (fun h56 => ?_)
    refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => pure ()) (by simp) ?_
    refine specR_callNIH (C := C) cfbR fCfb cfbParams [vv cfbC, .op .add [vv cfbJ, .const 1], vv cfbN] cfbBody
      [cellA C oc, BitVec.ofNat 64 (j + 1), BitVec.ofNat 64 cs.length] (by decide) rfl (by decide) hc
      ⟨by simp +decide [sev, Env.get_cons, Env.get, cfbParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, cfbParams, ctxEnv]; exact word_add1_eq j,
        by simp +decide [sev, Env.get_cons, Env.get, cfbParams, ctxEnv], trivial⟩
      (PostKF C s (∀ c ∈ cs.drop (j + 1), c.2 < 2 ^ 56))
      (fun _ _ s' H' => s' = s ∧ H' = C.H ∧ ∀ c ∈ cs.drop (j + 1), c.2 < 2 ^ 56)
      (fun a w s' st ⟨h1, h2, h3⟩ => ⟨C.H, List.prefix_refl _, ⟨h1, rfl, h2⟩, h3⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu cfbParams _ rfl hlk) (ih (j + 1) s (by omega) (by omega)))
      (fun _ w s2 H2 _ ⟨e1, e2, hr⟩ => ?_)
    subst e1 e2
    exact specR_returnI _ 0 rfl (fun st ht => ⟨rfl, fun c hm => by
      rw [List.drop_eq_getElem_cons hjl] at hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact h56
      · exact hr c hm, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

set_option maxHeartbeats 16000000 in
/-- **Every class's parameters and constructor fields bounded** from class `i` on. -/
theorem ccm_spec (C : Ctx) (hok : CtxOK C)
    (hc : C.code.lookup fCcm = some (ccmParams.map (fun p => (p, ShapeHOL.one)), ccmBody, .one))
    (hcf : C.code.lookup fCfb = some (cfbParams.map (fun p => (p, ShapeHOL.one)), cfbBody, .one))
    (ms : List TargetMajor) (oms : Nat) (hT : TMBlkR C C.H oms ms) :
    ∀ f i (s : AState), ms.length - i = f → i ≤ ms.length →
      SpecR (σ := σ) (Pre C s (ccmParams.zip [cellA C oms, BitVec.ofNat 64 i, BitVec.ofNat 64 ms.length])) ccmBody s
        (pure ()) (PostKF C s (∀ m ∈ ms.drop i, m.ds.length < 2 ^ 58 ∧ ∀ c ∈ m.ctors, c.2 < 2 ^ 56)) := by
  obtain ⟨ps, hpsl, hpsb, hpsr⟩ := hT
  intro f
  induction f with
  | zero =>
    intro i s hf hi
    have hin : i = ms.length := by omega
    subst hin
    refine specR_prologue (postKF_locals _ _ _) (ccm_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hlay := hok.heapLay
    have hl := blkAt_len hok hHN hpsb
    simp only [List.length_map] at hl
    have hlw := nd_lt_iff ms.length ms.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ccmParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    exact specR_returnI _ 0 rfl (fun t ht => ⟨rfl, by simp, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro i s hf hi
    have hil : i < ms.length := by omega
    refine specR_prologue (postKF_locals _ _ _) (ccm_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hlay := hok.heapLay
    have hl := blkAt_len hok hHN hpsb
    simp only [List.length_map] at hl
    have hlw := nd_lt_iff i ms.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ccmParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hil])
      (fun _ => ?_) (fun h => absurd h (by decide))
    obtain ⟨op, hop, hrep⟩ := hpsr i hil
    have hio : i < ps.length := by omega
    have hpe := hpsb.2 i (by simp; omega)
    simp only [List.getElem_map] at hpe
    have hpi : ps[i] = op := by simpa [List.getElem?_eq_getElem hio] using hop
    rw [hpi] at hpe
    obtain ⟨oa, hoa, -, -, ⟨od, hod, hdb⟩, -, -, ⟨oc, hoc, hcr⟩, -, -⟩ := hrep
    refine UD.specR_heapLoadI' (C := C) ccmOp _ (oms + 1 + i) _ hpe (by decide)
      (by simp +decide [sev, Env.get, ccmParams, ctxEnv]; exact cellA_mulIdx C oms i (by omega)) ?_
    refine UD.specR_heapLoadI' (C := C) ccmOa _ (op + 3) _ hoa (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C op 3) ?_
    refine UD.specR_heapLoadI' (C := C) ccmOd _ (oa + 2) _ hod (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C oa 2) ?_
    have hnd : C.H[od]? = some (BitVec.ofNat 64 ms[i].ds.length) := by simpa using hdb.1
    refine UD.specR_heapLoadI' (C := C) ccmNd (vv ccmOd) od _ hnd (by decide) (by simp [sev, Env.get_cons]) ?_
    have hbd := blkAt_len hok hHN hdb
    simp only [List.length_map] at hbd
    refine specR_guardI ccmNd ms[i].ds.length 58 (by decide) (by simp [Env.get_cons]) (by omega) (fun hd58 => ?_)
    refine UD.specR_heapLoadI' (C := C) ccmOc _ (op + 1) _ hoc (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C op) ?_
    refine UD.specR_heapLoadI' (C := C) ccmNc (vv ccmOc) oc _ hcr.1 (by decide) (by simp [sev, Env.get_cons]) ?_
    refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => (pure () : AM Unit) >>= fun _ => pure ()) (by simp) ?_
    refine specR_callNIH (C := C) ccmR fCfb cfbParams [vv ccmOc, .const 0, vv ccmNc] cfbBody
      [cellA C oc, BitVec.ofNat 64 0, BitVec.ofNat 64 ms[i].ctors.length] (by decide) rfl (by decide) hcf
      ⟨by simp +decide [sev, Env.get_cons], rfl, by simp +decide [sev, Env.get_cons], trivial⟩
      (PostKF C s (∀ c ∈ ms[i].ctors.drop 0, c.2 < 2 ^ 56))
      (fun _ _ s' H' => s = s' ∧ C.H = H' ∧ ∀ c ∈ ms[i].ctors, c.2 < 2 ^ 56)
      (fun a w s' st ⟨h1, h2, h3⟩ => ⟨C.H, List.prefix_refl _, ⟨h1.symm, rfl, by simpa using h2⟩, h3⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu cfbParams _ rfl hlk)
        (cfb_spec C hok hcf ms[i].ctors oc hcr _ 0 s rfl (Nat.zero_le _)))
      (fun _ w s1 H1 _ ⟨e1, e2, hcf56⟩ => ?_)
    subst e1 e2
    refine specR_callNIH (C := C) ccmR fCcm ccmParams [vv ccmOms, .op .add [vv ccmI, .const 1], vv ccmN] ccmBody
      [cellA C oms, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 ms.length] (by decide) rfl (by decide) hc
      ⟨by simp +decide [sev, Env.get_cons, Env.get, ccmParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, ccmParams, ctxEnv]; exact word_add1_eq i,
        by simp +decide [sev, Env.get_cons, Env.get, ccmParams, ctxEnv], trivial⟩
      (PostKF C s (∀ m ∈ ms.drop (i + 1), m.ds.length < 2 ^ 58 ∧ ∀ c ∈ m.ctors, c.2 < 2 ^ 56))
      (fun _ _ s' H' => s' = s ∧ H' = C.H ∧ ∀ m ∈ ms.drop (i + 1), m.ds.length < 2 ^ 58 ∧ ∀ c ∈ m.ctors, c.2 < 2 ^ 56)
      (fun a w s' st ⟨h1, h2, h3⟩ => ⟨C.H, List.prefix_refl _, ⟨h1, rfl, h2⟩, h3⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ccmParams _ rfl hlk) (ih (i + 1) s (by omega) (by omega)))
      (fun _ w s2 H2 _ ⟨e1, e2, hr⟩ => ?_)
    subst e1 e2
    exact specR_returnI _ 0 rfl (fun st ht => ⟨rfl, fun m hm => by
      rw [List.drop_eq_getElem_cons hil] at hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨hd58, hcf56⟩
      · exact hr m hm, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

set_option maxHeartbeats 16000000 in
/-- **Every recursor's target a member** from record `i` on. -/
theorem rtk_spec (C : Ctx) (hok : CtxOK C)
    (hc : C.code.lookup fRtk = some (rtkParams.map (fun p => (p, ShapeHOL.one)), rtkBody, .one))
    (rcs : List RecShape) (orr : Nat) (hR : PtrsRep C C.H orr (RecRep C C.H) rcs) (k : Nat) (hk : k < 2 ^ 63) :
    ∀ f i (s : AState), rcs.length - i = f → i ≤ rcs.length →
      SpecR (σ := σ) (Pre C s (rtkParams.zip [cellA C orr, BitVec.ofNat 64 i, BitVec.ofNat 64 rcs.length,
        BitVec.ofNat 64 k])) rtkBody s (pure ()) (PostKB C s (∃ rc ∈ rcs.drop i, k ≤ rc.tgt)) := by
  intro f
  induction f with
  | zero =>
    intro i s hf hi
    have hin : i = rcs.length := by omega
    subst hin
    refine specR_prologue (postKB_locals _ _ _) (rtk_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hlay := hok.heapLay
    have hrl : rcs.length < 2 ^ 61 := by
      rcases Nat.eq_zero_or_pos rcs.length with h0 | hpos
      · omega
      · obtain ⟨o', h1, -⟩ := hR.2 (rcs.length - 1) (by omega)
        have := (List.getElem?_eq_some_iff.mp h1).1
        have : C.H.length ≤ C.HN := hHN
        omega
    have hlw := nd_lt_iff rcs.length rcs.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, rtkParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    exact specR_returnI _ 0 rfl (fun t ht => ⟨rfl, ⟨false, rfl, by simp⟩, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro i s hf hi
    have hil : i < rcs.length := by omega
    refine specR_prologue (postKB_locals _ _ _) (rtk_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hlay := hok.heapLay
    have hrl : rcs.length < 2 ^ 61 := by
      obtain ⟨o', h1, -⟩ := hR.2 (rcs.length - 1) (by omega)
      have := (List.getElem?_eq_some_iff.mp h1).1
      have : C.H.length ≤ C.HN := hHN
      omega
    have hlw := nd_lt_iff i rcs.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, rtkParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hil])
      (fun _ => ?_) (fun h => absurd h (by decide))
    obtain ⟨ori, hori, hrr⟩ := hR.2 i hil
    obtain ⟨-, -, -, htgE, -, -⟩ := hrr
    refine UD.specR_heapLoadI' (C := C) rtkRr _ (orr + 1 + i) _ hori (by decide)
      (by simp +decide [sev, Env.get, rtkParams, ctxEnv]; exact cellA_mulIdx C orr i (by omega)) ?_
    refine UD.specR_heapLoadI' (C := C) rtkTg _ (ori + 3) _ htgE.1 (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C ori 3) ?_
    have htgb := htgE.2
    by_cases htk : rcs[i].tgt < k
    swap
    · refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, rtkParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;> (try rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]) <;> omega)
        (fun h => absurd rfl h) (fun _ => ?_)
      exact specR_returnI _ 1 rfl (fun t ht => ⟨rfl, ⟨true, rfl, by
        simp only [true_iff]; exact ⟨rcs[i], by rw [List.drop_eq_getElem_cons hil]; exact List.mem_cons_self, by omega⟩⟩,
        sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Env.get, rtkParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;> (try rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]) <;> omega)
      (fun _ => ?_) (fun h => absurd h (by decide))
    refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => pure ()) (by simp) ?_
    refine specR_callNIH (C := C) rtkR fRtk rtkParams [vv rtkOr, .op .add [vv rtkI, .const 1], vv rtkN, vv rtkK] rtkBody
      [cellA C orr, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 rcs.length, BitVec.ofNat 64 k] (by decide) rfl (by decide) hc
      ⟨by simp +decide [sev, Env.get_cons, Env.get, rtkParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, rtkParams, ctxEnv]; exact word_add1_eq i,
        by simp +decide [sev, Env.get_cons, Env.get, rtkParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, rtkParams, ctxEnv], trivial⟩
      (PostKB C s (∃ rc ∈ rcs.drop (i + 1), k ≤ rc.tgt))
      (fun _ w s' H' => s' = s ∧ H' = C.H ∧ ∃ b : Bool, w = boolW b ∧ (b = true ↔ ∃ rc ∈ rcs.drop (i + 1), k ≤ rc.tgt))
      (fun a w s' st ⟨h1, h2, h3⟩ => ⟨C.H, List.prefix_refl _, ⟨h1, rfl, h2⟩, h3⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu rtkParams _ rfl hlk) (ih (i + 1) s (by omega) (by omega)))
      (fun _ w s2 H2 _ ⟨e1, e2, b, hwb, hb⟩ => ?_)
    subst e1 e2 hwb
    exact specR_returnI _ (boolW b) (by simp [sev, Env.get_cons]) (fun st ht => ⟨rfl, ⟨b, rfl, by
      rw [hb, List.drop_eq_getElem_cons hil]
      constructor
      · rintro ⟨rc, hm, hk'⟩; exact ⟨rc, List.mem_cons_of_mem _ hm, hk'⟩
      · rintro ⟨rc, hm, hk'⟩
        rcases List.mem_cons.mp hm with rfl | hm
        · omega
        · exact ⟨rc, hm, hk'⟩⟩, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Ind
