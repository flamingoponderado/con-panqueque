import ConPanqueque.T.Ind.SplitLemma
import ConPanqueque.T.Ind.IndParams
import ConPanqueque.T.Ind.CtorNamesAll
import ConPanqueque.T.Ind.IotaPartsAt
import ConPanqueque.T.Ind.SumCtor
import ConPanqueque.T.Ind.KindsFlat
import ConPanqueque.T.Ind.RecPins

/-!
# The constructor grouping against the block's own order (any member count)

`spk`: the members' constructors, flattened, named as the block's constructor records in order (the records
after the `k` type records), and the block exactly the types, those constructors and the recursors (else
hang).  With `blockSplit_layout` this is the last conjunct of `SplitOK`, which `targetRecPins` checks.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

theorem blockSplitCtors_layout : ∀ (xs : List IConstantInfo) (cs : List (IConstantVal × Nat × Nat))
    (rs : List (IConstantVal × Nat × Nat × Bool × List IRecRule)), blockSplitCtors xs = some (cs, rs) →
    cs.map (·.1.name) = (xs.take cs.length).map (·.name) ∧ xs.length = cs.length + rs.length
  | [], cs, rs, h => by
    simp [blockSplitCtors, blockSplitRecs] at h
    obtain ⟨rfl, rfl⟩ := h; simp
  | x :: rest, cs, rs, h => by
    cases x
    case ctorInfo cvC nP nF ind =>
      simp only [blockSplitCtors] at h
      cases h2 : blockSplitCtors rest with
      | none => simp [h2] at h
      | some q =>
        obtain ⟨cs', rs'⟩ := q
        simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨a, b⟩ := blockSplitCtors_layout rest cs' rs' h2
        refine ⟨?_, by simp [b]; omega⟩
        simp only [List.map_cons, List.length_cons, List.take_succ_cons, List.map_cons, a]
        rfl
    all_goals
      simp only [blockSplitCtors] at h
      split at h
      · rename_i rs' hrs
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨by simp, by simp [(blockSplitRecs_some _ _ hrs).1]⟩
      · simp at h

theorem blockSplit_layout : ∀ (xs : List IConstantInfo) (cvTs : List IConstantVal) (cs : List (IConstantVal × Nat × Nat))
    (rs : List (IConstantVal × Nat × Nat × Bool × List IRecRule)), blockSplit xs = some (cvTs, cs, rs) →
    cs.map (·.1.name) = ((xs.drop cvTs.length).take cs.length).map (·.name) ∧
      xs.length = cvTs.length + cs.length + rs.length
  | [], cvTs, cs, rs, h => by
    simp [blockSplit, blockSplitCtors, blockSplitRecs] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; simp
  | x :: rest, cvTs, cs, rs, h => by
    cases x
    case indInfo cvT caps =>
      simp only [blockSplit] at h
      cases h2 : blockSplit rest with
      | none => simp [h2] at h
      | some q =>
        obtain ⟨cv', cs', rs'⟩ := q
        simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨a, b⟩ := blockSplit_layout rest cv' _ _ h2
        exact ⟨by simpa using a, by simp [b]; omega⟩
    all_goals
      simp only [blockSplit] at h
      split at h
      · rename_i q hq
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨a, b⟩ := blockSplitCtors_layout _ _ _ hq
        exact ⟨by simpa using a, by simpa using b⟩
      · simp at h

theorem ci_name_eq (ci : IConstantInfo) : ci.name = ci.toConstantVal.name := by cases ci <;> rfl

theorem ctorsRep_len2 {C : Ctx} {H : List (BitVec 64)} {o : Nat} {cs : List (IConstantVal × Nat)}
    (h : CtorsRep C H o cs) : 2 * cs.length ≤ H.length := by
  rcases Nat.eq_zero_or_pos cs.length with h0 | hpos
  · omega
  · obtain ⟨oc, h1, -⟩ := h.2 (cs.length - 1) (by omega)
    have := (List.getElem?_eq_some_iff.mp h1).1; omega

/-! ## One member's constructors against the records from `pos` on -/

def spcO := ofString "spc_o"
def spcJ := ofString "spc_j"
def spcN := ofString "spc_n"
def spcB := ofString "spc_b"
def spcP := ofString "spc_p"
def spcNb := ofString "spc_nb"
def spcC := ofString "spc_c"
def spcNm := ofString "spc_nm"
def spcR := ofString "spc_r"
def spcRn := ofString "spc_rn"
def spcX := ofString "spc_x"
def fSpc := ofString "splitCtors"

def spcParams : List MlS := [spcO, spcJ, spcN, spcB, spcP, spcNb]
def spcLocals : List MlS := [spcC, spcNm, spcR, spcRn, spcX]

def spcBody : ProgHOL 64 := prologue spcLocals
  (.ite (.cmp .lower (vv spcJ) (vv spcN))
    (.ite (.cmp .lower (vv spcP) (vv spcNb))
      (.seq (.assign .local spcC (.load .one (.op .add [vv spcO, .op .add [.panop .mul [vv spcJ, .const 16], .const 8]])))
      (.seq (.assign .local spcNm (.load .one (vv spcC)))
      (.seq (.assign .local spcR (.load .one (.op .add [vv spcB, .op .add [.panop .mul [vv spcP, .const 8], .const 8]])))
      (.seq (.assign .local spcRn (.load .one (.op .add [vv spcR, .const 8])))
      (.ite (.cmp .equal (vv spcNm) (vv spcRn))
        (.seq (.call (some (some (.local, spcX), none)) fSpc
            [vv spcO, .op .add [vv spcJ, .const 1], vv spcN, vv spcB, .op .add [vv spcP, .const 1], vv spcNb])
          (.return (vv spcX)))
        hang)))))
      hang)
    (.return (vv spcP)))

section
variable {σ : Type}

theorem spc_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ spcLocals → (ctxEnv C ++ spcParams.zip vals).get x = none :=
  Knot.params_none C spcLocals spcParams vals (by decide) (by decide)

/-- The constructors from `j` on matched the records from `pos` on. -/
def PostSPC (C : Ctx) (s : AState) (cs : List (IConstantVal × Nat)) (blk : List IConstantInfo) (j pos : Nat) (_ : Unit)
    (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  s' = s ∧ SR C s' st ∧ w = BitVec.ofNat 64 (pos + (cs.length - j)) ∧ pos + (cs.length - j) ≤ blk.length ∧
    (cs.drop j).map (·.1.name) = ((blk.drop pos).take (cs.length - j)).map (·.name)

theorem postSPC_locals (C : Ctx) (s : AState) (cs : List (IConstantVal × Nat)) (blk : List IConstantInfo) (j pos : Nat) :
    ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostSPC C s cs blk j pos a w s' st → PostSPC C s cs blk j pos a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨h0, h1, h2⟩ => ⟨h0, sr_of_eq h1 rfl rfl rfl rfl, h2⟩

set_option maxHeartbeats 16000000 in
theorem spc_spec (C : Ctx) (hok : CtxOK C)
    (hc : C.code.lookup fSpc = some (spcParams.map (fun p => (p, ShapeHOL.one)), spcBody, .one))
    (cs : List (IConstantVal × Nat)) (oq : Nat) (hcr : CtorsRep C C.H oq cs) (hcl58 : cs.length < 2 ^ 58)
    (blk : List IConstantInfo) (ob : Nat) (hblk : IndBlk C C.H ob blk) :
    ∀ f j pos (s : AState), cs.length - j = f → j ≤ cs.length → pos ≤ blk.length →
      SpecR (σ := σ) (Pre C s (spcParams.zip [cellA C oq, BitVec.ofNat 64 j, BitVec.ofNat 64 cs.length, cellA C ob,
        BitVec.ofNat 64 pos, BitVec.ofNat 64 blk.length])) spcBody s (pure ()) (PostSPC C s cs blk j pos) := by
  obtain ⟨os, hosl, hosb, hosr, -⟩ := hblk
  intro f
  induction f with
  | zero =>
    intro j pos s hf hj hp
    have hjn : j = cs.length := by omega
    subst hjn
    refine specR_prologue (postSPC_locals _ _ _ _ _ _) (spc_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hlay := hok.heapLay
    have hcl := ctorsRep_len2 hcr
    have hlw := nd_lt_iff cs.length cs.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, spcParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    exact specR_returnI _ (BitVec.ofNat 64 pos) (by simp +decide [sev, Env.get, spcParams, ctxEnv])
      (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl, by simp, by simp; omega, by simp⟩)
  | succ f ih =>
    intro j pos s hf hj hp
    have hjl : j < cs.length := by omega
    refine specR_prologue (postSPC_locals _ _ _ _ _ _) (spc_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : C.H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hcl := ctorsRep_len2 hcr
    have hbl : blk.length < 2 ^ 61 := by
      have := ConPanqueque.T.blkAt_len hosb; simp only [List.length_map] at this; omega
    have hlw := nd_lt_iff j cs.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, spcParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hjl])
      (fun _ => ?_) (fun h => absurd h (by decide))
    have hlp := nd_lt_iff pos blk.length (by omega) (by omega)
    by_cases hpl : pos < blk.length
    swap
    · exact specR_ifI _ 0 (by simp +decide [sev, Env.get, spcParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;> (try rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]) <;> omega)
        (fun h => absurd rfl h) (fun _ => specR_hangI)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, spcParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;> (try rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]) <;> omega)
      (fun _ => ?_) (fun h => absurd h (by decide))
    obtain ⟨oc, hoc, hcv, -⟩ := hcr.2 j hjl
    refine UD.specR_heapLoadI' (C := C) spcC _ (oq + 1 + 2 * j) _ hoc (by decide)
      (by simp +decide [sev, Env.get, spcParams, ctxEnv]; exact cellA_pair1 C oq j (by omega)) ?_
    refine UD.specR_heapLoadI' (C := C) spcNm (vv spcC) oc _ hcv.1 (by decide) (by simp [sev, Env.get_cons]) ?_
    have hpo : pos < os.length := by omega
    have hrp : C.H[ob + 1 + pos]? = some (cellA C os[pos]) := by
      have := hosb.2 pos (by simp; omega); simpa [List.getElem_map] using this
    refine UD.specR_heapLoadI' (C := C) spcR _ (ob + 1 + pos) _ hrp (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, spcParams, ctxEnv]; exact cellA_mulIdx C ob pos (by omega)) ?_
    have hrn := (hosr pos hpl hpo).1.1
    refine UD.specR_heapLoadI' (C := C) spcRn _ (os[pos] + 1) _ hrn (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C os[pos]) ?_
    by_cases hnm : cs[j].1.name = blk[pos].toConstantVal.name
    swap
    · exact specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact fun h => hnm (Enc.idxW_inj h))
        (fun h => absurd rfl h) (fun _ => specR_hangI)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hnm])
      (fun _ => ?_) (fun h => absurd h (by decide))
    refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => pure ()) (by simp) ?_
    refine specR_callNIH (C := C) spcX fSpc spcParams
      [vv spcO, .op .add [vv spcJ, .const 1], vv spcN, vv spcB, .op .add [vv spcP, .const 1], vv spcNb] spcBody
      [cellA C oq, BitVec.ofNat 64 (j + 1), BitVec.ofNat 64 cs.length, cellA C ob, BitVec.ofNat 64 (pos + 1),
        BitVec.ofNat 64 blk.length] (by decide) rfl (by decide) hc
      ⟨by simp +decide [sev, Env.get_cons, Env.get, spcParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, spcParams, ctxEnv]; exact word_add1_eq j,
        by simp +decide [sev, Env.get_cons, Env.get, spcParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, spcParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, spcParams, ctxEnv]; exact word_add1_eq pos,
        by simp +decide [sev, Env.get_cons, Env.get, spcParams, ctxEnv], trivial⟩
      (PostSPC C s cs blk (j + 1) (pos + 1))
      (fun _ w s' H' => s' = s ∧ H' = C.H ∧ w = BitVec.ofNat 64 (pos + 1 + (cs.length - (j + 1))) ∧
        pos + 1 + (cs.length - (j + 1)) ≤ blk.length ∧
        (cs.drop (j + 1)).map (·.1.name) = ((blk.drop (pos + 1)).take (cs.length - (j + 1))).map (·.name))
      (fun a w s' st ⟨h1, h2, h3, h4, h5⟩ => ⟨C.H, List.prefix_refl _, ⟨h1, rfl, h3, h4, h5⟩, h2⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu spcParams _ rfl hlk) (ih (j + 1) (pos + 1) s (by omega) (by omega) (by omega)))
      (fun _ w s2 H2 _ ⟨e1, e2, e3, e4, e5⟩ => ?_)
    subst e1 e2 e3
    refine specR_returnI _ (BitVec.ofNat 64 (pos + 1 + (cs.length - (j + 1)))) (by simp [sev, Env.get_cons])
      (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl, ?_, by omega, ?_⟩)
    · rw [show pos + 1 + (cs.length - (j + 1)) = pos + (cs.length - j) by omega]
    · rw [List.drop_eq_getElem_cons hjl, show cs.length - j = (cs.length - (j + 1)) + 1 by omega,
        List.drop_eq_getElem_cons hpl]
      simp only [List.map_cons, List.take_succ_cons, e5, hnm, ci_name_eq]

end

/-! ## Every member's constructors -/

def spmOm := ofString "spm_om"
def spmI := ofString "spm_i"
def spmN := ofString "spm_n"
def spmB := ofString "spm_b"
def spmP := ofString "spm_p"
def spmNb := ofString "spm_nb"
def spmMi := ofString "spm_mi"
def spmOq := ofString "spm_oq"
def spmNc := ofString "spm_nc"
def spmQ := ofString "spm_q"
def spmX := ofString "spm_x"
def fSpm := ofString "splitMembers"

def spmParams : List MlS := [spmOm, spmI, spmN, spmB, spmP, spmNb]
def spmLocals : List MlS := [spmMi, spmOq, spmNc, spmQ, spmX]

def spmBody : ProgHOL 64 := prologue spmLocals
  (.ite (.cmp .lower (vv spmI) (vv spmN))
    (.seq (.assign .local spmMi (.load .one (.op .add [vv spmOm, .op .add [.panop .mul [vv spmI, .const 8], .const 8]])))
    (.seq (.assign .local spmOq (.load .one (.op .add [vv spmMi, .const 24])))
    (.seq (.assign .local spmNc (.load .one (vv spmOq)))
    (.seq (.call (some (some (.local, spmQ), none)) fSpc [vv spmOq, .const 0, vv spmNc, vv spmB, vv spmP, vv spmNb])
    (.seq (.call (some (some (.local, spmX), none)) fSpm
        [vv spmOm, .op .add [vv spmI, .const 1], vv spmN, vv spmB, vv spmQ, vv spmNb])
      (.return (vv spmX)))))))
    (.return (vv spmP)))

section
variable {σ : Type}

theorem spm_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ spmLocals → (ctxEnv C ++ spmParams.zip vals).get x = none :=
  Knot.params_none C spmLocals spmParams vals (by decide) (by decide)

def PostSPM (C : Ctx) (s : AState) (ms : List MemberShape) (blk : List IConstantInfo) (i pos : Nat) (_ : Unit)
    (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  s' = s ∧ SR C s' st ∧ w = BitVec.ofNat 64 (pos + (flatCtors (ms.drop i)).length) ∧
    pos + (flatCtors (ms.drop i)).length ≤ blk.length ∧
    (flatCtors (ms.drop i)).map (·.1.name) = ((blk.drop pos).take (flatCtors (ms.drop i)).length).map (·.name)

theorem postSPM_locals (C : Ctx) (s : AState) (ms : List MemberShape) (blk : List IConstantInfo) (i pos : Nat) :
    ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostSPM C s ms blk i pos a w s' st → PostSPM C s ms blk i pos a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨h0, h1, h2⟩ => ⟨h0, sr_of_eq h1 rfl rfl rfl rfl, h2⟩

theorem take_append_take {α : Type} (l : List α) (a b : Nat) (h : a + b ≤ l.length) :
    (l.take a ++ (l.drop a).take b) = l.take (a + b) := by
  rw [List.take_add]

set_option maxHeartbeats 16000000 in
theorem spm_spec (C : Ctx) (hok : CtxOK C)
    (hcc : C.code.lookup fSpc = some (spcParams.map (fun p => (p, ShapeHOL.one)), spcBody, .one))
    (hc : C.code.lookup fSpm = some (spmParams.map (fun p => (p, ShapeHOL.one)), spmBody, .one))
    (ms : List MemberShape) (om : Nat) (hM : PtrsRep C C.H om (MemberRep C C.H) ms)
    (hcl58 : ∀ m ∈ ms, m.ctors.length < 2 ^ 58)
    (blk : List IConstantInfo) (ob : Nat) (hblk : IndBlk C C.H ob blk) :
    ∀ f i pos (s : AState), ms.length - i = f → i ≤ ms.length → pos ≤ blk.length →
      SpecR (σ := σ) (Pre C s (spmParams.zip [cellA C om, BitVec.ofNat 64 i, BitVec.ofNat 64 ms.length, cellA C ob,
        BitVec.ofNat 64 pos, BitVec.ofNat 64 blk.length])) spmBody s (pure ()) (PostSPM C s ms blk i pos) := by
  intro f
  induction f with
  | zero =>
    intro i pos s hf hi hp
    have hin : i = ms.length := by omega
    subst hin
    refine specR_prologue (postSPM_locals _ _ _ _ _ _) (spm_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hlay := hok.heapLay
    have hml : ms.length < 2 ^ 61 := by
      rcases Nat.eq_zero_or_pos ms.length with h0 | hpos
      · omega
      · obtain ⟨o', h1, -⟩ := hM.2 (ms.length - 1) (by omega)
        have := (List.getElem?_eq_some_iff.mp h1).1
        have : C.H.length ≤ C.HN := hHN
        omega
    have hlw := nd_lt_iff ms.length ms.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, spmParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    exact specR_returnI _ (BitVec.ofNat 64 pos) (by simp +decide [sev, Env.get, spmParams, ctxEnv])
      (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl, by simp [flatCtors], by simp [flatCtors]; omega,
        by simp [flatCtors]⟩)
  | succ f ih =>
    intro i pos s hf hi hp
    have hil : i < ms.length := by omega
    refine specR_prologue (postSPM_locals _ _ _ _ _ _) (spm_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hlay := hok.heapLay
    have hml : ms.length < 2 ^ 61 := by
      obtain ⟨o', h1, -⟩ := hM.2 (ms.length - 1) (by omega)
      have := (List.getElem?_eq_some_iff.mp h1).1
      have : C.H.length ≤ C.HN := hHN
      omega
    have hlw := nd_lt_iff i ms.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, spmParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hil])
      (fun _ => ?_) (fun h => absurd h (by decide))
    obtain ⟨mi, hmi, hrep⟩ := hM.2 i hil
    obtain ⟨-, -, -, ⟨oct, hoct, hctr⟩⟩ := hrep
    refine UD.specR_heapLoadI' (C := C) spmMi _ (om + 1 + i) _ hmi (by decide)
      (by simp +decide [sev, Env.get, spmParams, ctxEnv]; exact cellA_mulIdx C om i (by omega)) ?_
    refine UD.specR_heapLoadI' (C := C) spmOq _ (mi + 3) _ hoct (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C mi 3) ?_
    refine UD.specR_heapLoadI' (C := C) spmNc (vv spmOq) oct _ hctr.1 (by decide) (by simp [sev, Env.get_cons]) ?_
    refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => (pure () : AM Unit)) (by simp) ?_
    refine specR_callNIH (C := C) spmQ fSpc spcParams [vv spmOq, .const 0, vv spmNc, vv spmB, vv spmP, vv spmNb] spcBody
      [cellA C oct, BitVec.ofNat 64 0, BitVec.ofNat 64 ms[i].ctors.length, cellA C ob, BitVec.ofNat 64 pos,
        BitVec.ofNat 64 blk.length] (by decide) rfl (by decide) hcc
      ⟨by simp +decide [sev, Env.get_cons], rfl, by simp +decide [sev, Env.get_cons],
        by simp +decide [sev, Env.get_cons, Env.get, spmParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, spmParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, spmParams, ctxEnv], trivial⟩
      (PostSPC C s ms[i].ctors blk 0 pos)
      (fun _ w s' H' => s = s' ∧ H' = C.H ∧ w = BitVec.ofNat 64 (pos + ms[i].ctors.length) ∧
        pos + ms[i].ctors.length ≤ blk.length ∧
        ms[i].ctors.map (·.1.name) = ((blk.drop pos).take ms[i].ctors.length).map (·.name))
      (fun a w s' st ⟨h1, h2, h3, h4, h5⟩ => ⟨C.H, List.prefix_refl _, ⟨h1.symm, rfl, by simpa using h3, by simpa using h4,
        by simpa using h5⟩, h2⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu spcParams _ rfl hlk)
        (spc_spec C hok hcc ms[i].ctors oct hctr (hcl58 _ (List.getElem_mem hil)) blk ob hblk _ 0 pos s rfl (Nat.zero_le _) hp))
      (fun _ w s1 H1 _ ⟨e1, e2, e3, e4, e5⟩ => ?_)
    subst e1 e2 e3
    refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => (pure () : AM Unit)) (by simp) ?_
    refine specR_callNIH (C := C) spmX fSpm spmParams
      [vv spmOm, .op .add [vv spmI, .const 1], vv spmN, vv spmB, vv spmQ, vv spmNb] spmBody
      [cellA C om, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 ms.length, cellA C ob,
        BitVec.ofNat 64 (pos + ms[i].ctors.length), BitVec.ofNat 64 blk.length] (by decide) rfl (by decide) hc
      ⟨by simp +decide [sev, Env.get_cons, Env.get, spmParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, spmParams, ctxEnv]; exact word_add1_eq i,
        by simp +decide [sev, Env.get_cons, Env.get, spmParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, spmParams, ctxEnv],
        by simp +decide [sev, Env.get_cons],
        by simp +decide [sev, Env.get_cons, Env.get, spmParams, ctxEnv], trivial⟩
      (PostSPM C s ms blk (i + 1) (pos + ms[i].ctors.length))
      (fun _ w s' H' => s' = s ∧ H' = C.H ∧ w = BitVec.ofNat 64 (pos + ms[i].ctors.length + (flatCtors (ms.drop (i + 1))).length) ∧
        pos + ms[i].ctors.length + (flatCtors (ms.drop (i + 1))).length ≤ blk.length ∧
        (flatCtors (ms.drop (i + 1))).map (·.1.name) =
          ((blk.drop (pos + ms[i].ctors.length)).take (flatCtors (ms.drop (i + 1))).length).map (·.name))
      (fun a w s' st ⟨h1, h2, h3, h4, h5⟩ => ⟨C.H, List.prefix_refl _, ⟨h1, rfl, h3, h4, h5⟩, h2⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu spmParams _ rfl hlk) (ih (i + 1) _ s (by omega) (by omega) e4))
      (fun _ w s2 H2 _ ⟨f1, f2, f3, f4, f5⟩ => ?_)
    subst f1 f2 f3
    refine specR_returnI _ (BitVec.ofNat 64 (pos + ms[i].ctors.length + (flatCtors (ms.drop (i + 1))).length))
      (by simp [sev, Env.get_cons]) (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl, ?_, ?_, ?_⟩)
    · rw [List.drop_eq_getElem_cons hil]; simp only [flatCtors_cons, List.length_append]; congr 1; omega
    · rw [List.drop_eq_getElem_cons hil]; simp only [flatCtors_cons, List.length_append]; omega
    · rw [List.drop_eq_getElem_cons hil]
      simp only [flatCtors_cons, List.length_append, List.map_append, e5, f5]
      rw [show List.drop (pos + ms[i].ctors.length) blk = List.drop ms[i].ctors.length (List.drop pos blk) by
        rw [List.drop_drop] <;> first | rfl | (congr 1; omega), ← List.map_append, ← List.take_add]

end

theorem ctors_le_sum : ∀ (l : List MemberShape) (m : MemberShape), m ∈ l →
    m.ctors.length ≤ (l.map (·.ctors.length)).sum
  | [], m, hm => by cases hm
  | a :: l, m, hm => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hm with rfl | hm
    · omega
    · have := ctors_le_sum l m hm; omega

/-! ## The check -/

/-- What `readBlock` itself shows of the split: the block splits with one type record per member and one recursor
record per recursor. -/
def SplitPre (p : BlockShape) (block : List IConstantInfo) : Prop :=
  ∃ cvTs cs rs, blockSplit block = some (cvTs, cs, rs) ∧ cvTs.length = p.k ∧ rs.length = p.recs.length

theorem splitOK_of {p : BlockShape} {block : List IConstantInfo} (h : SplitPre p block)
    (hn : (flatCtors p.members).map (·.1.name) =
      ((block.drop p.members.length).take (flatCtors p.members).length).map (·.name))
    (hl : p.members.length + (flatCtors p.members).length + p.recs.length = block.length) : SplitOK p block := by
  obtain ⟨cvTs, cs, rs, hbs, hk, hr⟩ := h
  obtain ⟨a, b⟩ := blockSplit_layout _ _ _ _ hbs
  refine ⟨cvTs, cs, rs, hbs, hk, hr, ?_⟩
  have hk' : cvTs.length = p.members.length := hk
  have hcl : (flatCtors p.members).length = cs.length := by omega
  rw [a, hk', ← hcl, ← hn]
  rfl

def spkSh := ofString "spk_sh"
def spkB := ofString "spk_b"
def spkNb := ofString "spk_nb"
def spkOm := ofString "spk_om"
def spkK := ofString "spk_k"
def spkOr := ofString "spk_or"
def spkNr := ofString "spk_nr"
def spkQ := ofString "spk_q"
def fSpk := ofString "splitCheck"

def spkParams : List MlS := [spkSh, spkB, spkNb]
def spkLocals : List MlS := [spkOm, spkK, spkOr, spkNr, spkQ]

def spkBody : ProgHOL 64 := prologue spkLocals
  (.seq (.assign .local spkOm (.load .one (vv spkSh)))
  (.seq (.assign .local spkK (.load .one (vv spkOm)))
  (.seq (.assign .local spkOr (.load .one (.op .add [vv spkSh, .const 8])))
  (.seq (.assign .local spkNr (.load .one (vv spkOr)))
  (.ite (.cmp .lower (vv spkK) (vv spkNb))
    (.seq (.call (some (some (.local, spkQ), none)) fSpm [vv spkOm, .const 0, vv spkK, vv spkB, vv spkK, vv spkNb])
    (.ite (.cmp .equal (.op .add [vv spkQ, vv spkNr]) (vv spkNb)) (.return (.const 0)) hang))
    hang)))))

structure SPKCodes (C : Ctx) : Prop where
  spc : C.code.lookup fSpc = some (spcParams.map (fun p => (p, ShapeHOL.one)), spcBody, .one)
  spm : C.code.lookup fSpm = some (spmParams.map (fun p => (p, ShapeHOL.one)), spmBody, .one)
  self : C.code.lookup fSpk = some (spkParams.map (fun p => (p, ShapeHOL.one)), spkBody, .one)

section
variable {σ : Type}

theorem spk_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ spkLocals → (ctxEnv C ++ spkParams.zip vals).get x = none :=
  Knot.params_none C spkLocals spkParams vals (by decide) (by decide)

set_option maxHeartbeats 16000000 in
/-- **The split check**: the members' constructors are the block's constructor records, in order, and the block
is the types, those and the recursors. -/
theorem spk_spec (C : Ctx) (hok : CtxOK C) (hc : SPKCodes C) (p : BlockShape) (osh : Nat)
    (hsh : ShapeRep C C.H osh p) (hsum : (p.members.map (·.ctors.length)).sum < 2 ^ 58)
    (blk : List IConstantInfo) (ob : Nat) (hblk : IndBlk C C.H ob blk) (s : AState) :
    SpecR (σ := σ) (Pre C s (spkParams.zip [cellA C osh, cellA C ob, BitVec.ofNat 64 blk.length])) spkBody s (pure ())
      (PostKF C s ((flatCtors p.members).map (·.1.name) =
        ((blk.drop p.members.length).take (flatCtors p.members).length).map (·.name) ∧
        p.members.length + (flatCtors p.members).length + p.recs.length = blk.length)) := by
  refine specR_prologue (postKF_locals _ _ _) (spk_none _ _) ?_
  obtain ⟨⟨om, hom, hM⟩, ⟨or_, hor, hR⟩, -⟩ := hsh
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
  have hHN' : C.H.length ≤ C.HN := hHN
  have hlay := hok.heapLay
  have hbl : blk.length < 2 ^ 61 := by
    obtain ⟨os, hosl, hosb, -, -⟩ := hblk
    have := ConPanqueque.T.blkAt_len hosb; simp only [List.length_map] at this; omega
  refine UD.specR_heapLoadI' (C := C) spkOm (vv spkSh) osh _ hom (by decide) (by simp +decide [sev, Env.get, spkParams, ctxEnv]) ?_
  refine UD.specR_heapLoadI' (C := C) spkK (vv spkOm) om _ hM.1 (by decide) (by simp [sev, Env.get_cons]) ?_
  refine UD.specR_heapLoadI' (C := C) spkOr _ (osh + 1) _ hor (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, spkParams, ctxEnv]; exact cellA_add8 C osh) ?_
  refine UD.specR_heapLoadI' (C := C) spkNr (vv spkOr) or_ _ hR.1 (by decide) (by simp [sev, Env.get_cons]) ?_
  have hml : p.members.length < 2 ^ 61 := by
    rcases Nat.eq_zero_or_pos p.members.length with h0 | hpos
    · omega
    · obtain ⟨o', h1, -⟩ := hM.2 (p.members.length - 1) (by omega)
      have := (List.getElem?_eq_some_iff.mp h1).1; omega
  have hrl : p.recs.length < 2 ^ 61 := by
    rcases Nat.eq_zero_or_pos p.recs.length with h0 | hpos
    · omega
    · obtain ⟨o', h1, -⟩ := hR.2 (p.recs.length - 1) (by omega)
      have := (List.getElem?_eq_some_iff.mp h1).1; omega
  by_cases hkb : p.members.length < blk.length
  swap
  · exact specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, spkParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;> (try rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]) <;> omega)
      (fun h => absurd rfl h) (fun _ => specR_hangI)
  refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Env.get, spkParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;> (try rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]) <;> omega)
    (fun _ => ?_) (fun h => absurd h (by decide))
  refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => (pure () : AM Unit)) (by simp) ?_
  refine specR_callNIH (C := C) spkQ fSpm spmParams [vv spkOm, .const 0, vv spkK, vv spkB, vv spkK, vv spkNb] spmBody
    [cellA C om, BitVec.ofNat 64 0, BitVec.ofNat 64 p.members.length, cellA C ob, BitVec.ofNat 64 p.members.length,
      BitVec.ofNat 64 blk.length] (by decide) rfl (by decide) hc.spm
    ⟨by simp +decide [sev, Env.get_cons], rfl, by simp +decide [sev, Env.get_cons],
      by simp +decide [sev, Env.get_cons, Env.get, spkParams, ctxEnv], by simp +decide [sev, Env.get_cons],
      by simp +decide [sev, Env.get_cons, Env.get, spkParams, ctxEnv], trivial⟩
    (PostSPM C s p.members blk 0 p.members.length)
    (fun _ w s' H' => s' = s ∧ H' = C.H ∧ w = BitVec.ofNat 64 (p.members.length + (flatCtors p.members).length) ∧
      p.members.length + (flatCtors p.members).length ≤ blk.length ∧
      (flatCtors p.members).map (·.1.name) =
        ((blk.drop p.members.length).take (flatCtors p.members).length).map (·.name))
    (fun a w s' st ⟨h1, h2, h3, h4, h5⟩ => ⟨C.H, List.prefix_refl _, ⟨h1, rfl, by simpa using h3, by simpa using h4,
      by simpa using h5⟩, h2⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu spmParams _ rfl hlk)
      (spm_spec C hok hc.spc hc.spm p.members om hM (fun m hm => by
        have := ctors_le_sum p.members m hm
        omega) blk ob hblk _ 0 _ s rfl (Nat.zero_le _) (by omega)))
    (fun _ w s1 H1 _ ⟨e1, e2, e3, e4, e5⟩ => ?_)
  subst e1 e2 e3
  by_cases hsum : p.members.length + (flatCtors p.members).length + p.recs.length = blk.length
  swap
  · refine specR_ifI _ 0 (by
      simp +decide [sev, Env.get_cons, Env.get, spkParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
      intro h; apply hsum
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      omega) (fun h => absurd rfl h) (fun _ => specR_hangI)
  refine specR_ifI _ 1 (by
      simp +decide [sev, Env.get_cons, Env.get, spkParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
      rw [← BitVec.ofNat_add, hsum]) (fun _ => ?_) (fun h => absurd h (by decide))
  exact specR_returnI _ 0 rfl (fun t ht => ⟨rfl, ⟨e5, hsum⟩, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Ind
