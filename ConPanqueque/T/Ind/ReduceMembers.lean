import ConPanqueque.T.Ind.CheckBlock
import ConPanqueque.T.Ind.ReduceMember
import ConPanqueque.T.Ind.Members
import ConPanqueque.T.Ind.ReadBlock
import ConPanqueque.T.Ind.NestCtors

/-!
# `checkBlock`'s members at their telescopes

`rmFill(ms, i, k, nP, out)`: the twin's `reduceMembers` from member `i` (a flush, then `reduceMember` = `rmc` on the
member's constant, a fresh four-word member record with the reduced constant), each new record appended to the
block at `out`; answers the final block.  `rms(sh)`: a fresh shape record whose members are `rmFill`'s block (the
other six words copied), what `checkBlockPass` reads (the twin passes `{ p₀ with members := ms }`).
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.Decl ConPanqueque.T.WC

/-! ## The twin: what `reduceMembers` keeps -/

/-- A member's fields `reduceMember` keeps: all but the former's type. -/
def memKeep (m : MemberShape) : IConstantVal × Nat × List (IConstantVal × Nat) × NIdx × List NIdx :=
  (m.declared, m.nIdx, m.ctors, m.cvT.name, m.cvT.levelParams)

theorem reducedCv_keep {mode : ConLeche.CheckMode} {fe : IFEnv} {cv cv' : IConstantVal} {n : Nat} {s s' : AState}
    (h : reducedCv mode fe cv n s = .ok (cv', s')) : cv'.name = cv.name ∧ cv'.levelParams = cv.levelParams := by
  unfold reducedCv at h
  obtain ⟨b, s1, -, h2⟩ := AM.bind_ok h
  cases b
  · simp only [Bool.false_eq_true, ite_false] at h2
    obtain ⟨rfl, -⟩ := AM.pure_ok h2
    exact ⟨rfl, rfl⟩
  · simp only [ite_true] at h2
    obtain ⟨l, s2, -, h3⟩ := AM.bind_ok h2
    split at h3
    · exact (AM.fail_ok h3).elim
    · obtain ⟨_, s3, -, h4⟩ := AM.bind_ok h3
      obtain ⟨cvR, s4, h5, h6⟩ := AM.bind_ok h4
      rw [reducedFormer_eq] at h5
      obtain ⟨ty, s5, -, h7⟩ := AM.bind_ok h5
      obtain ⟨rfl, -⟩ := AM.pure_ok h7
      obtain ⟨d, s6, -, h8⟩ := AM.bind_ok h6
      cases d
      · simp at h8
        simp only [Functor.map, StateT.map, fail, throwThe, MonadExceptOf.throw] at h8
        exact nomatch h8
      · simp at h8
        obtain ⟨rfl, -⟩ := AM.pure_ok h8
        exact ⟨rfl, rfl⟩

theorem reduceMembers_keep {mode : ConLeche.CheckMode} {fe : IFEnv} {nP : Nat} :
    ∀ (ms : List MemberShape) (s s' : AState) (r : List MemberShape),
      reduceMembers mode fe nP ms s = .ok (r, s') → r.map memKeep = ms.map memKeep
  | [], s, s', r, h => by
    simp only [reduceMembers] at h
    obtain ⟨rfl, -⟩ := AM.pure_ok h; rfl
  | m :: ms, s, s', r, h => by
    simp only [reduceMembers] at h
    obtain ⟨_, s1, -, h1⟩ := AM.bind_ok h
    obtain ⟨m', s2, h2, h3⟩ := AM.bind_ok h1
    obtain ⟨r', s3, h4, h5⟩ := AM.bind_ok h3
    obtain ⟨rfl, -⟩ := AM.pure_ok h5
    rw [reduceMember_eq] at h2
    obtain ⟨cv, s4, h6, h7⟩ := AM.bind_ok h2
    obtain ⟨rfl, -⟩ := AM.pure_ok h7
    obtain ⟨e1, e2⟩ := reducedCv_keep h6
    simp only [List.map_cons, reduceMembers_keep ms s2 s3 r' h4, memKeep, e1, e2]

theorem memKeep_len {r ms : List MemberShape} (h : r.map memKeep = ms.map memKeep) : r.length = ms.length := by
  have := congrArg List.length h; simpa using this

theorem memKeep_get {r ms : List MemberShape} (h : r.map memKeep = ms.map memKeep) (i : Nat) (hi : i < r.length) :
    memKeep r[i] = memKeep (ms[i]'(by rw [← memKeep_len h]; exact hi)) := by
  have := congrArg (fun l => l[i]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (show i < ms.length by rw [← memKeep_len h]; exact hi), Option.map_some,
    Option.some.injEq] at this
  exact this

/-- Every reduced member stands for the member at its position, all but the former's type. -/
theorem memKeep_mem {r ms : List MemberShape} (h : r.map memKeep = ms.map memKeep) :
    ∀ m ∈ r, ∃ m0 ∈ ms, m.declared = m0.declared ∧ m.nIdx = m0.nIdx ∧ m.ctors = m0.ctors ∧
      m.cvT.name = m0.cvT.name ∧ m.cvT.levelParams = m0.cvT.levelParams := by
  intro m hm
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
  have e := memKeep_get h i hi
  simp only [memKeep, Prod.mk.injEq] at e
  exact ⟨_, List.getElem_mem _, e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2⟩

theorem memKeep_ctors {r ms : List MemberShape} (h : r.map memKeep = ms.map memKeep) :
    r.map (·.ctors) = ms.map (·.ctors) := by
  have := congrArg (List.map (fun x => x.2.2.1)) h
  simpa [List.map_map, memKeep, Function.comp_def] using this

/-! ## `rmFill` -/

def rmMs := ofString "rm_ms"
def rmI := ofString "rm_i"
def rmK := ofString "rm_k"
def rmNp := ofString "rm_np"
def rmOut := ofString "rm_out"
def rmO := ofString "rm_o"
def rmCv := ofString "rm_cv"
def rmN := ofString "rm_n"
def rmC2 := ofString "rm_c2"
def rmD := ofString "rm_d"
def rmL := ofString "rm_l"
def rmM := ofString "rm_m"
def rmO2 := ofString "rm_o2"
def rmX := ofString "rm_x"
def fRmFill := ofString "reduceMembers"

def rmParams : List MlS := [rmMs, rmI, rmK, rmNp, rmOut]
def rmLocals : List MlS := [rmO, rmCv, rmN, rmC2, rmD, rmL, rmM, rmO2, rmX, lJ0]

def rmBody (C : Ctx) : ProgHOL 64 := prologue rmLocals
  (.ite (.cmp .lower (vv rmI) (vv rmK))
    (flushCode C (flushRegions false)
    (.seq (.assign .local rmO (.load .one (.op .add [vv rmMs, .op .add [.panop .mul [vv rmI, .const 8], .const 8]])))
    (.seq (.assign .local rmCv (.load .one (vv rmO)))
    (.seq (.assign .local rmN (.load .one (.op .add [vv rmO, .const 16])))
    (.seq (.call (some (some (.local, rmC2), none)) fReduceMember [vv rmCv, .op .add [vv rmNp, vv rmN]])
    (.seq (.assign .local rmD (.load .one (.op .add [vv rmO, .const 8])))
    (.seq (.assign .local rmL (.load .one (.op .add [vv rmO, .const 24])))
    (alloc4 C rmM (vv rmC2) (vv rmD) (vv rmN) (vv rmL)
    (.seq (.call (some (some (.local, rmO2), none)) ExPre.fAppend [vv rmOut, vv rmM])
    (.seq (.call (some (some (.local, rmX), none)) fRmFill
        [vv rmMs, .op .add [vv rmI, .const 1], vv rmK, vv rmNp, vv rmO2])
      (.return (vv rmX))))))))))))
    (.return (vv rmOut)))

/-- The code `rmFill` runs. -/
structure RMCodes (mode : ConLeche.CheckMode) (C : Ctx) : Prop where
  self : C.code.lookup fRmFill = some (rmParams.map (fun p => (p, ShapeHOL.one)), rmBody C, .one)
  rmc : RMCCodes C
  cc : CcvCodes mode C
  app : C.code.lookup ExPre.fAppend = some (ExPre.appParams.map (fun p => (p, ShapeHOL.one)), ExPre.appBody C, .one)

/-- A block of member pointers at `po`. -/
def MemsAt (C : Ctx) (H : List (BitVec 64)) (po : Nat) (out : List MemberShape) : Prop :=
  ∃ ws : List Nat, BlkAt H po (ws.map (cellA C)) ∧ ∃ hl : ws.length = out.length,
    ∀ j (hj : j < out.length), MemberRep C H (ws[j]'(by omega)) out[j]

theorem memsAt_ptrs {C : Ctx} {H : List (BitVec 64)} {po : Nat} {out : List MemberShape} (h : MemsAt C H po out) :
    PtrsRep C H po (MemberRep C H) out := by
  obtain ⟨ws, hb, hl, hm⟩ := h
  refine ⟨by rw [hb.1, List.length_map, hl], fun i hi => ⟨ws[i]'(by omega), ?_, hm i hi⟩⟩
  rw [hb.2 i (by simp; omega)]; simp

theorem memsAt_nil {C : Ctx} {H : List (BitVec 64)} {po : Nat} (h : H[po]? = some 0) : MemsAt C H po [] :=
  ⟨[], ⟨by simpa using h, fun i hi => by simp at hi⟩, rfl, fun j hj => by simp at hj⟩

/-- What `rmFill` needs of a member. -/
def RMMember (C : Ctx) (m : MemberShape) : Prop :=
  m.nIdx < 2 ^ 56 ∧ m.cvT.levelParams.length < 2 ^ 62 ∧
  ∃ ks : List ConLeche.Name, ∃ hkl : ks.length = m.cvT.levelParams.length,
    ∀ j (hj : j < m.cvT.levelParams.length), denoteN C.St.ns m.cvT.levelParams[j] = some (ks[j]'(by omega))

section
variable {σ : Type}

theorem rm_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ rmLocals → (ctxEnv C ++ rmParams.zip vals).get x = none :=
  Knot.params_none C rmLocals rmParams vals (by decide) (by decide)

set_option maxHeartbeats 16000000 in
/-- **`reduceMembers`** from member `i`, the reduced members appended to the block at `out`. -/
theorem rm_spec (mode : ConLeche.CheckMode) (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hs : C.side = false) (hpl : C.saved = none) (hc : RMCodes mode C) (nP : Nat) (hnP : nP < 2 ^ 56)
    (ms : List MemberShape) (om : Nat) (hms : PtrsRep C C.H om (MemberRep C C.H) ms)
    (hmf : ∀ m ∈ ms, RMMember C m) :
    ∀ k i (H : List (BitVec 64)) (s : AState) (out : List MemberShape) (po : Nat), ms.length - i = k →
      i ≤ ms.length → C.H <+: H → MemsAt C H po out →
      SpecR (Pre (σ := σ) (ctxH C H) s (rmParams.zip [cellA C om, BitVec.ofNat 64 i, BitVec.ofNat 64 ms.length,
          BitVec.ofNat 64 nP, cellA C po]))
        (rmBody C) s (reduceMembers mode C.fe nP (ms.drop i))
        (fun r w s' st => ∃ H' o, H <+: H' ∧ w = cellA C o ∧ PtrsRep C H' o (MemberRep C H') (out ++ r) ∧
          SR (ctxH C H') s' st) := by
  have hpost : ∀ (out : List MemberShape) (H : List (BitVec 64)) a w s' (st : PState σ)
      (L : HolFiniteMapExact MlS (ValueHOL 64)),
      (∃ H' o, H <+: H' ∧ w = cellA C o ∧ PtrsRep C H' o (MemberRep C H') (out ++ a) ∧ SR (ctxH C H') s' st) →
      (∃ H' o, H <+: H' ∧ w = cellA C o ∧ PtrsRep C H' o (MemberRep C H') (out ++ a) ∧
        SR (ctxH C H') s' { st with locals := L }) :=
    fun _ _ _ _ _ _ _ ⟨H', o, h1, h2, h3, h4⟩ => ⟨H', o, h1, h2, h3, sr_of_eq h4 rfl rfl rfl rfl⟩
  intro k
  induction k with
  | zero =>
    intro i H s out po hk hi hp hout
    refine specR_prologue (hpost out H) (rm_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hml : ms.length < 2 ^ 61 := by
      have h0 := (List.getElem?_eq_some_iff.mp (get_prefix hms.1 hp)).1
      rcases Nat.lt_or_ge 0 ms.length with h | h
      · obtain ⟨oc, h1, -⟩ := hms.2 (ms.length - 1) (by omega)
        have := (List.getElem?_eq_some_iff.mp (get_prefix h1 hp)).1; omega
      · omega
    refine specR_ifI _ 0 (by
        simp +decide [sev, Env.get, rmParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega) (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_of_length_le (by omega)]
    exact specR_returnI _ (cellA C po) (by simp +decide [sev, Env.get, rmParams, ctxEnv] <;> rfl)
      (fun t ht => ⟨H, po, List.prefix_refl _, rfl, by rw [List.append_nil]; exact memsAt_ptrs hout,
        sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ k ih =>
    intro i H s out po hk hi hp hout
    have hil : i < ms.length := by omega
    refine specR_prologue (hpost out H) (rm_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hml : ms.length < 2 ^ 61 := by
      obtain ⟨oc, h1, -⟩ := hms.2 (ms.length - 1) (by omega)
      have := (List.getElem?_eq_some_iff.mp (get_prefix h1 hp)).1; omega
    have hlw := ConPanqueque.T.Decl.nd_lt_iff i ms.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, rmParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hil] <;> rfl)
      (fun _ => ?_) (fun h => absurd h (by decide))
    rw [List.drop_eq_getElem_cons hil]
    simp only [reduceMembers]
    refine specR_flushTopI (ctxOK_H hok H) hpl false flushCaches rfl (by decide) ?_
    obtain ⟨oi, h1, hmr⟩ := hms.2 i hil
    obtain ⟨⟨oc, hoc, hcv⟩, ⟨od, hod, hdc⟩, hni, ⟨ol, hol, hctr⟩⟩ := hmr
    obtain ⟨hnI, hlpl, ks, hkl, hks⟩ := hmf ms[i] (List.getElem_mem hil)
    refine UD.specR_heapLoadI' (C := ctxH C H) rmO _ (om + 1 + i) _ (get_prefix h1 hp) (by decide)
      (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, rmParams, ctxEnv]
          exact cellA_mulIdx C om i (by omega)) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) rmCv _ oi _ (get_prefix hoc hp) (by decide)
      (by simp +decide [sev, Env.get_cons]; rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) rmN _ (oi + 2) _ (get_prefix hni hp) (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C oi 2) ?_
    rw [reduceMember_eq]
    simp only [bind_assoc, pure_bind]
    have hWc : ∀ (H' : List (BitVec 64)) s1, C.H <+: H' → ∀ d e', d < 2 ^ 63 → Callee (σ := σ) (ctxH C H') kParams
        [BitVec.ofNat 64 checkFuel, BitVec.ofNat 64 d, Enc.idxW e'] (whnfE C fWB) s1 (whnf mode C.fe checkFuel d e')
        (PostK (ctxH C H')) := fun H' s1 _ d e' hd =>
      whnfTop ra mode (ctxOK_H hok H') (kcodes_H hc.cc.k H') (allCodes_H hc.cc.ac H') hs s1 d hd e'
    refine specR_callNIH (C := ctxH C H) rmC2 fReduceMember rmcParams [vv rmCv, .op .add [vv rmNp, vv rmN]]
      (rmcBody C) [cellA C oc, BitVec.ofNat 64 (nP + ms[i].nIdx)] (by decide) rfl (by decide) hc.rmc.self
      ⟨by simp +decide [sev, Env.get_cons] <;> rfl,
        by simp +decide [sev, Env.get_cons, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, rmParams, ctxEnv]
           rw [BitVec.ofNat_add_ofNat], trivial⟩
      (PostRMC (ctxH C H)) (fun a w _ H' => ∃ o, w = cellA C o ∧ CVRep C H' o a)
      (fun a w s' st ⟨H', o, hp', hw, hcv', hsr⟩ => ⟨H', hp', ⟨o, hw, hcv'⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu rmcParams _ rfl hlk)
        (rmc_spec mode C.fe ra C hok hs hc.cc hc.rmc hWc rfl ms[i].cvT oc (nP + ms[i].nIdx) (by omega) H hp
          (cvRep_mono hp hcv) (by omega) ks hkl hks (flushedS false s)))
      (fun cv w s1 H1 hp1 ⟨oc2, hw, hcv2⟩ => ?_)
    subst hw
    have hp1' : H <+: H1 := hp1
    refine UD.specR_heapLoadI' (C := ctxH C H1) rmD _ (oi + 1) _ (get_prefix (get_prefix hod hp) hp1') (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C oi) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H1) rmL _ (oi + 3) _ (get_prefix (get_prefix hol hp) hp1') (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C oi 3) ?_
    refine specR_alloc4I (ctxOK_H hok H1) rmM (vv rmC2) (vv rmD) (vv rmN) (vv rmL) (cellA C oc2) (cellA C od)
      (BitVec.ofNat 64 ms[i].nIdx) (cellA C ol) (by decide) (fun _ => by simp +decide [sev, Env.get_cons] <;> rfl)
      (fun _ => by simp +decide [sev, Env.get_cons] <;> rfl) (fun _ => by simp +decide [sev, Env.get_cons] <;> rfl)
      (fun _ => by simp +decide [sev, Env.get_cons] <;> rfl) (fun H2 ws hp2 hws _ => ?_)
    obtain ⟨g0, g1, g2, g3⟩ := img4_get H2 ws (cellA C oc2) (cellA C od) (BitVec.ofNat 64 ms[i].nIdx) (cellA C ol) hws
    have hp2' : H1 <+: img4 H2 ws (cellA C oc2) (cellA C od) (BitVec.ofNat 64 ms[i].nIdx) (cellA C ol) :=
      (hp2 : H1 <+: H2).trans (img4_prefix H2 ws _ _ _ _ hws)
    generalize hH3 : img4 H2 ws (cellA C oc2) (cellA C od) (BitVec.ofNat 64 ms[i].nIdx) (cellA C ol) = H3 at g0 g1 g2 g3 hp2' ⊢
    have hp13 : H <+: H3 := hp1'.trans hp2'
    have hmnew : MemberRep C H3 H2.length { ms[i] with cvT := cv } :=
      ⟨⟨oc2, g0, cvRep_mono hp2' hcv2⟩, ⟨od, g1, cvRep_mono (hp.trans hp13) hdc⟩, g2,
        ⟨ol, g3, ctorsRep_mono (hp.trans hp13) hctr⟩⟩
    obtain ⟨wso, hbo, hlo, hmo⟩ := hout
    refine ExPre.specR_callApp (ctxOK_H hok H3) (by ctx_tr hc.app) rmO2 (vv rmOut) (vv rmM) po (wso.map (cellA C))
      (cellA C H2.length) (by decide) (blkAt_mono hbo hp13)
      (by simp +decide [sev, Env.get_cons, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, rmParams, ctxEnv] <;> rfl)
      (by simp +decide [sev, Env.get_cons] <;> rfl) (fun H4 o4 hp4 hb4 => ?_)
    have hp34 : H3 <+: H4 := hp4
    have hout4 : MemsAt C H4 o4 (out ++ [{ ms[i] with cvT := cv }]) := by
      refine ⟨wso ++ [H2.length], by simpa using hb4, by simp [hlo] <;> rfl, fun j hj => ?_⟩
      simp only [List.length_append, List.length_singleton] at hj
      rcases Nat.lt_or_ge j out.length with hj' | hj'
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hj']
        exact memberRep_mono (hp13.trans hp34) (hmo j hj')
      · have hje : j = out.length := by omega
        subst hje
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simp only [hlo, Nat.sub_self, List.getElem_cons_zero]
        exact memberRep_mono hp34 hmnew
    refine specR_callNIH (C := ctxH C H4) rmX fRmFill rmParams
      [vv rmMs, .op .add [vv rmI, .const 1], vv rmK, vv rmNp, vv rmO2]
      (rmBody C) [cellA C om, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 ms.length, BitVec.ofNat 64 nP, cellA C o4]
      (by decide) rfl (by decide) (by ctx_tr hc.self)
      ⟨by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, rmParams, ctxEnv] <;> rfl,
        by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, rmParams, ctxEnv]; exact word_add1_eq i,
        by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, rmParams, ctxEnv] <;> rfl,
        by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, rmParams, ctxEnv] <;> rfl,
        by simp +decide [sev, Env.get_cons] <;> rfl, trivial⟩
      (fun r w s' st => ∃ H' o, H4 <+: H' ∧ w = cellA C o ∧
        PtrsRep C H' o (MemberRep C H') ((out ++ [{ ms[i] with cvT := cv }]) ++ r) ∧ SR (ctxH C H') s' st)
      (fun r w _ H' => ∃ o, w = cellA C o ∧ PtrsRep C H' o (MemberRep C H') ((out ++ [{ ms[i] with cvT := cv }]) ++ r))
      (fun r w s' st ⟨H', o, hp', hw, hr, hs⟩ => ⟨H', hp', ⟨o, hw, hr⟩, hs⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu rmParams _ rfl hlk)
        (ih (i + 1) H4 s1 _ o4 (by omega) (by omega) (hp.trans (hp13.trans hp34)) hout4))
      (fun r w s2 H5 hp5 ⟨o5, hw5, hr5⟩ => ?_)
    subst hw5
    have hp5' : H4 <+: H5 := hp5
    exact specR_returnI _ (cellA C o5) (by simp +decide [sev, Env.get_cons] <;> rfl)
      (fun t ht => ⟨H5, o5, hp13.trans (hp34.trans hp5'), rfl, by simpa using hr5, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

/-! ## `rms`: the reduced members in a fresh shape -/

def rmsSh := ofString "rms_sh"
def rmsOm := ofString "rms_om"
def rmsK := ofString "rms_k"
def rmsNp := ofString "rms_np"
def rmsE := ofString "rms_e"
def rmsM := ofString "rms_m"
def rmsW1 := ofString "rms_w1"
def rmsW2 := ofString "rms_w2"
def rmsW3 := ofString "rms_w3"
def rmsW4 := ofString "rms_w4"
def rmsW5 := ofString "rms_w5"
def rmsW6 := ofString "rms_w6"
def rmsW7 := ofString "rms_w7"
def rmsW8 := ofString "rms_w8"
def rmsZ := ofString "rms_z"
def fRms := ofString "reduceMembersShape"

def rmsParams : List MlS := [rmsSh]
def rmsLocals : List MlS := [rmsOm, rmsK, rmsNp, rmsE, rmsM, rmsW1, rmsW2, rmsW3, rmsW4, rmsW5, rmsW6, rmsW7, rmsW8, rmsZ]

def rmsBody (C : Ctx) : ProgHOL 64 := prologue rmsLocals
  (.seq (.assign .local rmsOm (.load .one (vv rmsSh)))
  (.seq (.assign .local rmsK (.load .one (vv rmsOm)))
  (.seq (.assign .local rmsNp (.load .one (.op .add [vv rmsSh, .const 16])))
  (alloc1 C rmsE (.const 0)
  (.seq (.call (some (some (.local, rmsM), none)) fRmFill [vv rmsOm, .const 0, vv rmsK, vv rmsNp, vv rmsE])
  (.seq (.assign .local rmsW1 (.load .one (.op .add [vv rmsSh, .const 8])))
  (.seq (.assign .local rmsW2 (.load .one (.op .add [vv rmsSh, .const 16])))
  (.seq (.assign .local rmsW3 (.load .one (.op .add [vv rmsSh, .const 24])))
  (.seq (.assign .local rmsW4 (.load .one (.op .add [vv rmsSh, .const 32])))
  (.seq (.assign .local rmsW5 (.load .one (.op .add [vv rmsSh, .const 40])))
  (.seq (.assign .local rmsW6 (.load .one (.op .add [vv rmsSh, .const 48])))
  (.seq (.assign .local rmsW7 (.load .one (.op .add [vv rmsSh, .const 56])))
  (.seq (.assign .local rmsW8 (.load .one (.op .add [vv rmsSh, .const 64])))
  (alloc9 C rmsZ (vv rmsM) (vv rmsW1) (vv rmsW2) (vv rmsW3) (vv rmsW4) (vv rmsW5) (vv rmsW6) (vv rmsW7) (vv rmsW8)
    (.return (vv rmsZ))))))))))))))))

/-- The code `rms` runs. -/
structure RMSCodes (mode : ConLeche.CheckMode) (C : Ctx) : Prop where
  self : C.code.lookup fRms = some (rmsParams.map (fun p => (p, ShapeHOL.one)), rmsBody C, .one)
  rm : RMCodes mode C

section
variable {σ : Type}

theorem rms_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ rmsLocals → (ctxEnv C ++ rmsParams.zip vals).get x = none :=
  Knot.params_none C rmsLocals rmsParams vals (by decide) (by decide)

/-- `rms`'s answer: a fresh shape, the block's with the reduced members. -/
def PostRMS (C : Ctx) (p₀ : BlockShape) (r : List MemberShape) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H' o, C.H <+: H' ∧ w = cellA C o ∧ ShapeRep C H' o { p₀ with members := r } ∧ SR (ctxH C H') s' st

theorem postRMS_locals (C : Ctx) (p₀ : BlockShape) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostRMS C p₀ a w s' st → PostRMS C p₀ a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', o, h1, h2, h3, h4⟩ => ⟨H', o, h1, h2, h3, sr_of_eq h4 rfl rfl rfl rfl⟩

theorem reduceMembers_len (mode : ConLeche.CheckMode) (fe : IFEnv) (nP : Nat) :
    ∀ (ms : List MemberShape) (s s' : AState) (r : List MemberShape), reduceMembers mode fe nP ms s = .ok (r, s') →
      r.length = ms.length
  | [], s, s', r, h => by
    rw [reduceMembers] at h
    obtain ⟨rfl, -⟩ := AM.pure_ok h; rfl
  | m :: ms, s, s', r, h => by
    rw [reduceMembers] at h
    obtain ⟨-, s0, -, h⟩ := AM.bind_ok h
    obtain ⟨m', s1, -, h1⟩ := AM.bind_ok h
    obtain ⟨r', s2, h2, h3⟩ := AM.bind_ok h1
    obtain ⟨rfl, -⟩ := AM.pure_ok h3
    simp [reduceMembers_len mode fe nP ms s1 s2 r' h2]

set_option maxHeartbeats 16000000 in
/-- **The members at their telescopes, in a fresh shape** (`reduceMembers` at the block's members). -/
theorem rms_spec (mode : ConLeche.CheckMode) (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hs : C.side = false) (hpl : C.saved = none) (hc : RMSCodes mode C) (p₀ : BlockShape) (osh : Nat)
    (H : List (BitVec 64)) (hsh : ShapeRep C H osh p₀) (hnP : p₀.nP < 2 ^ 56)
    (hmf : ∀ m ∈ p₀.members, RMMember C m) (s : AState) :
    SpecR (σ := σ) (Pre (ctxH C H) s (rmsParams.zip [cellA C osh])) (rmsBody C) s
      (reduceMembers mode C.fe p₀.nP p₀.members) (PostRMS (ctxH C H) p₀) := by
  refine specR_prologue (postRMS_locals _ p₀) (rms_none _ _) ?_
  obtain ⟨⟨om, hom, hM⟩, ⟨orr, horr, hR⟩, hnP0, hel, hrs, hlg, hip, ⟨fw, bw, hfw, hbw, hflw⟩⟩ := hsh
  refine UD.specR_heapLoadI' (C := ctxH C H) rmsOm _ osh _ hom (by decide)
    (by simp +decide [sev, Env.get, rmsParams, ctxEnv] <;> rfl) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H) rmsK (vv rmsOm) om _ hM.1 (by decide) (by simp [sev, Env.get_cons] <;> rfl) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H) rmsNp _ (osh + 2) _ hnP0.1 (by decide)
    (by simp +decide [sev, Env.get, Env.get_cons, rmsParams, ctxEnv]; exact cellA_add_ofNat C osh 2) ?_
  refine specR_alloc1I (ctxOK_H hok H) rmsE (.const 0) 0 (by decide) (fun _ => rfl) (fun H2 ws hp2 hws => ?_)
  have hp2' : H <+: (H2 ++ ws).set H2.length 0 :=
    (hp2 : H <+: H2).trans (img_prefix H2 _ (by simp [hws] <;> rfl) (fun k hk => by
      rw [List.getElem?_set_ne (by omega), List.getElem?_append_left hk]))
  have g0 : ((H2 ++ ws).set H2.length 0)[H2.length]? = some 0 := by simp [List.getElem?_set, hws]
  generalize hH3 : (H2 ++ ws).set H2.length 0 = H3 at hp2' g0 ⊢
  have hM3 : PtrsRep (ctxH C H3) H3 om (MemberRep C H3) p₀.members :=
    ptrsRep_mono hp2' (fun _ _ h => memberRep_mono hp2' h) hM
  refine specR_congr (m' := reduceMembers mode C.fe p₀.nP p₀.members >>= fun r => pure r) (by rw [bind_pure]) ?_
  refine specR_callNIH (C := ctxH C H3) rmsM fRmFill rmParams [vv rmsOm, .const 0, vv rmsK, vv rmsNp, vv rmsE]
    (rmBody C) [cellA C om, BitVec.ofNat 64 0, BitVec.ofNat 64 p₀.members.length, BitVec.ofNat 64 p₀.nP,
      cellA C H2.length] (by decide) rfl (by decide) (by ctx_tr hc.rm.self)
    ⟨by simp +decide [sev, Env.get_cons] <;> rfl, by simp [sev] <;> rfl, by simp +decide [sev, Env.get_cons] <;> rfl,
      by simp +decide [sev, Env.get_cons] <;> rfl, by simp +decide [sev, Env.get_cons] <;> rfl, trivial⟩
    (fun r w s' st => reduceMembers mode C.fe p₀.nP p₀.members s = .ok (r, s') ∧ ∃ H' o, H3 <+: H' ∧ w = cellA C o ∧ PtrsRep (ctxH C H3) H' o (MemberRep (ctxH C H3) H') ([] ++ r) ∧
      SR (ctxH (ctxH C H3) H') s' st)
    (fun r w _ H' => r.length = p₀.members.length ∧ ∃ o, w = cellA C o ∧ PtrsRep C H' o (MemberRep C H') r)
    (fun r w s' st ⟨hrun, H', o, hp', hw, hr, hs⟩ => ⟨H', hp', ⟨reduceMembers_len _ _ _ _ _ _ _ hrun, o, hw,
      by rw [List.nil_append] at hr; exact hr⟩, hs⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu rmParams _ rfl hlk)
      (by
        have h := rm_spec (σ := σ) mode ra (ctxH C H3) (ctxOK_H hok H3) hs hpl (by ctx_tr hc.rm) p₀.nP hnP p₀.members
          om hM3 hmf _ 0 H3 s [] H2.length rfl (Nat.zero_le _) (List.prefix_refl _) (memsAt_nil g0)
        rw [List.drop_zero] at h
        exact h)))
    (fun r w s1 H4 hp4 ⟨hrl, o4, hw4, hr4⟩ => ?_)
  subst hw4
  have hp4' : H3 <+: H4 := hp4
  have hp04 : H <+: H4 := hp2'.trans hp4'
  refine UD.specR_heapLoadI' (C := ctxH C H4) rmsW1 _ (osh + 1) _ (get_prefix horr hp04) (by decide)
    (by simp +decide [sev, Env.get, Env.get_cons, rmsParams, ctxEnv]; exact cellA_add8 C osh) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H4) rmsW2 _ (osh + 2) _ (get_prefix hnP0.1 hp04) (by decide)
    (by simp +decide [sev, Env.get, Env.get_cons, rmsParams, ctxEnv]; exact cellA_add_ofNat C osh 2) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H4) rmsW3 _ (osh + 3) _ (get_prefix hel hp04) (by decide)
    (by simp +decide [sev, Env.get, Env.get_cons, rmsParams, ctxEnv]; exact cellA_add_ofNat C osh 3) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H4) rmsW4 _ (osh + 4) _ (get_prefix hrs hp04) (by decide)
    (by simp +decide [sev, Env.get, Env.get_cons, rmsParams, ctxEnv]; exact cellA_add_ofNat C osh 4) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H4) rmsW5 _ (osh + 5) _ (get_prefix hlg hp04) (by decide)
    (by simp +decide [sev, Env.get, Env.get_cons, rmsParams, ctxEnv]; exact cellA_add_ofNat C osh 5) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H4) rmsW6 _ (osh + 6) _ (get_prefix hip hp04) (by decide)
    (by simp +decide [sev, Env.get, Env.get_cons, rmsParams, ctxEnv]; exact cellA_add_ofNat C osh 6) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H4) rmsW7 _ (osh + 7) _ (get_prefix hfw hp04) (by decide)
    (by simp +decide [sev, Env.get, Env.get_cons, rmsParams, ctxEnv]; exact cellA_add_ofNat C osh 7) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H4) rmsW8 _ (osh + 8) _ (get_prefix hbw hp04) (by decide)
    (by simp +decide [sev, Env.get, Env.get_cons, rmsParams, ctxEnv]; exact cellA_add_ofNat C osh 8) ?_
  refine specR_alloc9I (ctxOK_H hok H4) rmsZ (vv rmsM) (vv rmsW1) (vv rmsW2) (vv rmsW3) (vv rmsW4) (vv rmsW5) (vv rmsW6)
    (vv rmsW7) (vv rmsW8)
    (cellA C o4) (cellA C orr) (BitVec.ofNat 64 p₀.nP) (Enc.idxW p₀.elim) (Enc.idxW p₀.resSort) (boolW p₀.large)
    (boolW p₀.isProp) fw bw (by decide)
    (fun _ => by simp +decide [sev, Env.get_cons] <;> rfl) (fun _ => by simp +decide [sev, Env.get_cons] <;> rfl)
    (fun _ => by simp +decide [sev, Env.get_cons] <;> rfl) (fun _ => by simp +decide [sev, Env.get_cons] <;> rfl)
    (fun _ => by simp +decide [sev, Env.get_cons] <;> rfl) (fun _ => by simp +decide [sev, Env.get_cons] <;> rfl)
    (fun _ => by simp +decide [sev, Env.get_cons] <;> rfl) (fun _ => by simp +decide [sev, Env.get_cons] <;> rfl)
    (fun _ => by simp +decide [sev, Env.get_cons] <;> rfl) (fun H7 o9 hp7 g => ?_)
  have hp7 : H4 <+: H7 := hp7
  have hp07 := hp04.trans hp7
  refine specR_returnI _ (cellA C o9) (by simp +decide [sev, Env.get_cons] <;> rfl) (fun t ht => ?_)
  exact ⟨_, o9, hp07, rfl, ⟨⟨o4, g 0 (by decide), ptrsRep_mono hp7
      (fun _ _ h => memberRep_mono hp7 h) hr4⟩,
    ⟨orr, g 1 (by decide), ptrsRep_mono hp07 (fun _ _ h => recRep_mono hp07 h) hR⟩,
    ⟨by simpa using g 2 (by decide), hnP0.2⟩, by simpa using g 3 (by decide), by simpa using g 4 (by decide),
    by simpa using g 5 (by decide), by simpa using g 6 (by decide),
    ⟨fw, bw, by simpa using g 7 (by decide), by simpa using g 8 (by decide),
      by show FlagsW C H7 r.length fw bw p₀.flags; rw [hrl]; exact flagsW_mono hp07 hflw⟩⟩,
    sr_of_eq ht.sr rfl rfl rfl rfl⟩

end

end ConPanqueque.T.Ind
