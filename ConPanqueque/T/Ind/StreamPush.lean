import ConPanqueque.T.Ind.CtxTrG
import ConPanqueque.T.Ind.StreamTail
import ConPanqueque.T.Ind.RecInstall
import ConPanqueque.T.Ind.RecPush

/-!
# The generated family pushed around the stream's recursor checks

The twin checks the stream's recursors (`streamRecsCheck`) at the environment holding the generated recursors'
types without rules (`consBlockRecsBareTemp`), then pops them.

`grqBody`: a recursor's environment record without rules. `gpsBody`: recursor `i`'s record pushed (a name already
present hangs), the rest recursively, then the push undone; past the last, the flush and `sqr`.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Decl

/-! ## The generated recursor's environment record -/

def gqCv := ofString "gq_cv"
def gqMi := ofString "gq_mi"
def gqRp := ofString "gq_rp"
def gqB := ofString "gq_b"
def gqO := ofString "gq_o"
def fGrq := ofString "genRecRecW"

def grqParams : List MlS := [gqCv, gqMi, gqRp]
def grqLocals : List MlS := [gqB, gqO]

def grqBody (C : Ctx) : ProgHOL 64 := prologue grqLocals
  (envRecP C gqB [.const 0]
  (.seq (.call (some (some (.local, gqO), none)) fConstRec
    [vv gqCv, .const 5, vv gqMi, vv gqRp, .const 0, vv gqB, .const 0, .const 0])
    (.return (vv gqO))))

section
variable {σ : Type}

theorem grq_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ grqLocals → (ctxEnv C ++ grqParams.zip vals).get x = none :=
  Knot.params_none C grqLocals grqParams vals (by decide) (by decide)

/-- **A recursor's record without rules**: `.recInfo cv mI rP false []`. -/
theorem grq_spec (C : Ctx) (hok : CtxOK C)
    (hcp : C.code.lookup fCpy = some (cpParams.map (fun p => (p, ShapeHOL.one)), cpyBody, .one))
    (hcw : C.code.lookup fConstRec = some (cwParams.map (fun p => (p, ShapeHOL.one)), cwBody C, .one))
    (cv : IConstantVal) (ocv : Nat) (hcv : CVRep C C.H ocv cv) (hlps : cv.levelParams.length < 2 ^ 60)
    (mI rP : Nat) (hmI : mI < 2 ^ 63) (hrP : rP < 2 ^ 63) (s : AState) :
    SpecR (σ := σ) (Pre C s (grqParams.zip [cellA C ocv, BitVec.ofNat 64 mI, BitVec.ofNat 64 rP])) (grqBody C) s
      (pure ()) (PostRQ C (.recInfo cv mI rP false []) s) := by
  refine specR_prologue (postRQ_locals _ _ _) (grq_none _ _) ?_
  refine specR_envRecI hok gqB [.const 0] [0] (by decide) rfl (by decide)
    (fun w j hj hj' => by rcases j with _ | j <;> first | rfl | (simp at hj; done)) (fun EH1 hp1 hl1 hv1 => ?_)
  have h0 : EH1[C.EH.length]? = some 0 := by simpa using hv1 0 (by simp)
  have hok1 : CtxOK (ctxE C EH1) := ctxOK_E hok hp1
  refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => pure ()) (by simp) ?_
  refine specR_callNC (C := ctxE C EH1) gqO fConstRec cwParams
    [vv gqCv, .const 5, vv gqMi, vv gqRp, .const 0, vv gqB, .const 0, .const 0] (cwBody C)
    [cellA C ocv, 5, BitVec.ofNat 64 mI, BitVec.ofNat 64 rP, 0, ecell C C.EH.length, 0, 0]
    (by decide) rfl (by decide) hcw
    ⟨by simp +decide [sev, Env.get, grqParams, ctxEnv], rfl, by simp +decide [sev, Env.get, grqParams, ctxEnv],
      by simp +decide [sev, Env.get, grqParams, ctxEnv], rfl, by simp +decide [sev, Env.get] <;> rfl, rfl, rfl, trivial⟩
    (fun a w s' st => (pure () : AM Unit) s = .ok (a, s') ∧
      PostCW (ctxE C EH1) cv 5 [BitVec.ofNat 64 mI, BitVec.ofNat 64 rP, 0, ecell C C.EH.length, 0, 0] s a w s' st)
    (fun a w s' C' => s' = s ∧ ∃ EH4 o, C' = ctxE C EH4 ∧ EH1 <+: EH4 ∧ EH1.length ≤ o ∧ w = ecell C o ∧
      CVE C.EB EH4 (o + 1) cv ∧ EH4[o]? = some 5 ∧
      (∀ j (hj : j < 6), EH4[o + 4 + j]? = some ([BitVec.ofNat 64 mI, BitVec.ofNat 64 rP, 0,
        ecell C C.EH.length, 0, 0] : List (BitVec 64))[j]))
    (fun a w s' st ⟨hr, h0, EH4, o, h1, h2, h3, h4, h5, h6, h7⟩ =>
      ⟨_, ⟨pure_run_unit _ _ _ hr, EH4, o, rfl, h1, h2, h3, h4, h5, fun j hj => h6 j (by simpa using hj)⟩,
        by rw [pure_run_unit _ _ _ hr]; exact h7⟩)
    (fun u hu _ hlk => specR_run (fun w' hw' => by
      subst hw'
      exact cw_spec (ctxE C EH1) hok1 hcp cv ocv hcv hlps 5 _ _ _ _ _ _ s _ (pre_of_lookups hu cwParams _ rfl hlk)))
    (fun _ w6 s3 C3 ⟨hs3, EH4, o, eC3, hpe4, hol, hw6, hcve, htg, hfs⟩ => ?_)
  subst eC3 hw6; subst s3
  have hl1 := hp1.length_le
  exact specR_returnI _ _ (by simp +decide [Env.get] <;> rfl)
    (fun t ht => ⟨rfl, C.H, EH4, o, List.prefix_refl _, hp1.trans hpe4, by omega, rfl,
      ⟨hcve, htg, ⟨by simpa using hfs 0 (by decide), hmI⟩, ⟨by simpa using hfs 1 (by decide), hrP⟩,
        by simpa [boolW] using hfs 2 (by decide),
        ⟨ecell C C.EH.length, by simpa using hfs 3 (by decide), C.EH.length, rfl, by simpa using get_prefix h0 hpe4,
          fun i hi => absurd hi (by simp)⟩⟩,
      sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

/-! ## The pushes, the checks, the pops -/

/-- The pushes from recursor `m` on do not depend on the list of undo entries. -/
theorem consBlockRecsBareTemp_fst (p : BlockShape) : ∀ (out : List (IConstantVal × TargetMajor × List EIdx)) (m : Nat)
    (fe : IFEnv) (prevs prevs' : List (NIdx × Option IConstantInfo)),
    (consBlockRecsBareTemp p m out fe prevs).1 = (consBlockRecsBareTemp p m out fe prevs').1
  | [], _, _, _, _ => rfl
  | (cv, _, _) :: rest, m, fe, prevs, prevs' => by
    simp only [consBlockRecsBareTemp]
    exact consBlockRecsBareTemp_fst p rest _ _ _ _

/-- The checks from recursor `i` on: the pushes left, the flush, the stream's recursors against `ck`. -/
def gpsM (mode : ConLeche.CheckMode) (p : BlockShape) (out ck : List (IConstantVal × TargetMajor × List EIdx))
    (i : Nat) (fe : IFEnv) : AM Unit := do
  flushCaches
  streamRecsCheck mode (consBlockRecsBareTemp p i (out.drop i) fe []).1 p.recs ck

/-- Recursor `i`'s pushed record. -/
def gpsCi (p : BlockShape) (out : List (IConstantVal × TargetMajor × List EIdx)) (i : Nat) (hi : i < out.length) :
    IConstantInfo :=
  .recInfo out[i].1 (p.majorIdxAt i) (p.rulePrefixAt i) false []

theorem gpsM_succ (mode : ConLeche.CheckMode) (p : BlockShape) (out ck : List (IConstantVal × TargetMajor × List EIdx))
    (i : Nat) (fe : IFEnv) (hi : i < out.length) :
    gpsM mode p out ck i fe = gpsM mode p out ck (i + 1) (fe.push (gpsCi p out i hi)) := by
  unfold gpsM
  rw [List.drop_eq_getElem_cons hi]
  simp only [consBlockRecsBareTemp, gpsCi]
  rw [consBlockRecsBareTemp_fst p _ _ _ _ []]

theorem gpsM_end (mode : ConLeche.CheckMode) (p : BlockShape) (out ck : List (IConstantVal × TargetMajor × List EIdx))
    (fe : IFEnv) : gpsM mode p out ck out.length fe = (do flushCaches; streamRecsCheck mode fe p.recs ck) := by
  unfold gpsM; rw [List.drop_length]; rfl

theorem enlist_eq {C : Ctx} (hok : CtxOK C) {H : List (BitVec 64)} (hH : H.length ≤ C.HN) {w : BitVec 64}
    {xs ys : List NIdx} (hx : ENList C.HB H w xs) (hy : ENList C.HB H w ys) : xs = ys := by
  obtain ⟨ox, hox, hbx⟩ := enlist_cell hx
  obtain ⟨oy, hoy, hby⟩ := enlist_cell hy
  have hlay := hok.heapLay
  have hoxl : ox < H.length := (List.getElem?_eq_some_iff.mp hbx.1).1
  have hoyl : oy < H.length := (List.getElem?_eq_some_iff.mp hby.1).1
  have e1 : ox = oy := cellA_inj' C hok (by omega) (by omega) (hox.symm.trans hoy)
  subst e1
  have hxl := blkAt_len_le (show BlkAt H ox (xs.map Enc.idxW) from hbx)
  have hyl := blkAt_len_le (show BlkAt H ox (ys.map Enc.idxW) from hby)
  simp only [List.length_map] at hxl hyl
  exact Enc.map_inj (fun a b h => Enc.idxW_inj h) _ _ (eblk_unique hbx hby (by simp; omega) (by simp; omega))

def gsOr := ofString "gs_or"
def gsOo := ofString "gs_oo"
def gsI := ofString "gs_i"
def gsN := ofString "gs_n"
def gsRr := ofString "gs_rr"
def gsT := ofString "gs_t"

def gsOcv := ofString "gs_ocv"

def gsTy := ofString "gs_ty"
def gsCr := ofString "gs_cr"
def gsLg := ofString "gs_lg"
def gsLr := ofString "gs_lr"
def gsNm := ofString "gs_nm"
def gsY := ofString "gs_y"
def gsRp := ofString "gs_rp"
def gsMi := ofString "gs_mi"

def gsX := ofString "gs_x"
def gsRi := ofString "gs_ri"
def gsFl := ofString "gs_fl"
def gsR := ofString "gs_r"
def fGps := ofString "streamRecsPushed"

def gsZ := ofString "gs_z"

/-- The last word is `1` at a block whose recursors carry no rules. -/
def gpsParams : List MlS := [gsOr, gsOo, gsI, gsN, gsZ]
def gpsLocals : List MlS := [lFl, lDh, lDt, lDg, lDi, lRp, lRn, gsRr, gsT, gsOcv, gsTy,
  gsCr, gsLg, gsLr, gsNm, gsY, gsRp, gsMi, gsX, gsRi, gsFl, gsR, lJ0]

/-- Recursor `i`'s record pushed, the rest recursively, the push undone. -/
def gpsStep (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local gsRr (.load .one (.op .add [vv gsOr, .op .add [.panop .mul [vv gsI, .const 8], .const 8]])))
  (.seq (.assign .local gsT (.load .one (.op .add [vv gsOo, .op .add [.panop .mul [vv gsI, .const 8], .const 8]])))
  (.seq (.assign .local gsOcv (.load .one (.op .add [vv gsT, .const 8])))
  (.seq (.assign .local gsTy (.load .one (.op .add [vv gsOcv, .const 16])))
  (.seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv gsTy)) (.seq eViewP
  (.seq (.assign .local gsCr (.load .one (vv gsRr)))
  (.seq (.assign .local gsLg (.load .one (.op .add [vv gsOcv, .const 8])))
  (.seq (.assign .local gsLr (.load .one (.op .add [vv gsCr, .const 8])))
  (.ite (.cmp .notEqual (vv gsLg) (vv gsLr)) hang
  (.seq (.assign .local gsNm (.load .one (vv gsOcv)))
  (envFindP C gsY (vv gsNm)
  (.ite (.cmp .notEqual (vv gsY) (.const 0)) hang
  (.seq (.assign .local gsRp (.load .one (.op .add [vv gsRr, .const 8])))
  (.seq (.assign .local gsMi (.load .one (.op .add [vv gsRr, .const 16])))
  (.seq (.call (some (some (.local, gsX), none)) fGrq [vv gsOcv, vv gsMi, vv gsRp])
  (idxInsP C (vv gsNm) (vv gsX) gsRi
  (.seq (.call (some (some (.local, gsFl), none)) fFlags [])
  (.seq (.call (some (some (.local, gsR), none)) fGps
      [vv gsOr, vv gsOo, .op .add [vv gsI, .const 1], vv gsN, vv gsZ])
  (undoCode (C.mg .env) (vv gsNm)
  (.seq (.call (some (some (.local, gsFl), none)) fFlags [])
  (.return (.const 0)))))))))))))))))))))))

def gpsBody (C : Ctx) : ProgHOL 64 := prologue gpsLocals
  (.ite (.cmp .lower (vv gsI) (vv gsN))
    (gpsStep C)
    (flushCode C (flushRegions false)
    (.seq (.call (some (some (.local, gsR), none)) fSqr [vv gsOr, vv gsOo, .const 0, vv gsN, vv gsZ])
    (.return (.const 0)))))

structure GPSCodes (mode : ConLeche.CheckMode) (C : Ctx) : Prop where
  csc : CSCCodes C
  grq : C.code.lookup fGrq = some (grqParams.map (fun p => (p, ShapeHOL.one)), grqBody C, .one)
  sqr : SQRCodes mode C
  self : C.code.lookup fGps = some (gpsParams.map (fun p => (p, ShapeHOL.one)), gpsBody C, .one)

section
variable {σ : Type}

theorem forall₂_getElem {α β : Type} {R : α → β → Prop} : ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 →
    ∀ i (h1 : i < l1.length) (h2 : i < l2.length), R l1[i] l2[i]
  | _, _, .nil, _, h1, _ => absurd h1 (by simp)
  | _, _, .cons h _, 0, _, _ => h
  | _, _, .cons _ t, i + 1, h1, h2 => forall₂_getElem t i (by simpa using h1) (by simpa using h2)

theorem gps_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ gpsLocals → (ctxEnv C ++ gpsParams.zip vals).get x = none :=
  Knot.params_none C gpsLocals gpsParams vals (by decide) (by decide)

/-- Back at the entry environment (heaps grown, the constant map answering alike). -/
def PostGS {α : Type} (C : Ctx) (_ : α) (_ : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ EH envM H, C.EH <+: EH ∧ C.H <+: H ∧ (∀ n : NIdx, envM[n]? = C.envM[n]?) ∧
    CtxOK (ctxNew C C.fe EH envM H) ∧ SR (ctxNew C C.fe EH envM H) s' st

theorem postGS_locals {α : Type} (C : Ctx) : ∀ (a : α) w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostGS C a w s' st → PostGS C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨EH, envM, H, h1, h2, h3, h4, h5⟩ => ⟨EH, envM, H, h1, h2, h3, h4, sr_of_eq h5 rfl rfl rfl rfl⟩

set_option maxHeartbeats 64000000 in
/-- **The pushes from recursor `i` on, the stream's checks, the pops** (`gpsM`), the context's environment the one
with the generated recursors `0 … i-1` pushed. -/
theorem gps_spec (mode : ConLeche.CheckMode) (ra : ConPanqueque.Hash.RuntimeAssumptions)
    (p : BlockShape) (out : List (IConstantVal × TargetMajor × List EIdx)) (orr oo : Nat)
    (hlen : p.recs.length = out.length) (z : Bool) (hout : ∀ t ∈ out, OutOK t)
    (hrl : ∀ rc ∈ p.recs, rc.rules.length < 2 ^ 58) (hlr : ∀ rc ∈ p.recs, rc.cvR.levelParams.length < 2 ^ 59) :
    ∀ f i (C : Ctx) (s : AState), out.length - i = f → i ≤ out.length → CtxOK C → C.side = false →
      C.saved = none → GPSCodes mode C → TblGate C.fe → FlagsOK C.fe → LitsPinned C.fe C.pins →
      (∀ rc ∈ p.recs, ∃ ks : List ConLeche.Name, ∃ _ : ks.length = rc.cvR.levelParams.length,
        ∀ j (hj : j < rc.cvR.levelParams.length), denoteN C.St.ns rc.cvR.levelParams[j] = some (ks[j]'(by omega))) →
      PtrsRep C C.H orr (RecRep C C.H) p.recs → PRep C C.H oo (fun H o t => RRRep C H o t) out →
      SpecR (σ := σ) (Pre C s (gpsParams.zip [cellA C orr, cellA C oo, BitVec.ofNat 64 i,
        BitVec.ofNat 64 out.length, boolW z])) (gpsBody C) s (gpsM mode p out (out.map (outR z)) i C.fe) (PostGS C) := by
  intro f
  induction f with
  | zero =>
    intro i C s hf hi hok hs hpl hc hg hF hL hks hR hO
    have hin : i = out.length := by omega
    subst hin
    refine specR_prologue (postGS_locals _) (gps_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : C.H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hol : out.length < 2 ^ 61 := by
      rw [← hlen]
      rcases Nat.eq_zero_or_pos p.recs.length with h0 | hpos
      · omega
      · obtain ⟨o', h1, -⟩ := hR.2 (p.recs.length - 1) (by omega)
        have := (List.getElem?_eq_some_iff.mp h1).1; omega
    have hlw := nd_lt_iff out.length out.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, gpsParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [gpsM_end]
    refine specR_flushTopI hok hpl false flushCaches rfl (by decide) ?_
    refine specR_congr (m' := streamRecsCheck mode C.fe p.recs (out.map (outR z)) >>= fun _ => (pure () : AM Unit)) (congrFun (bind_pure _).symm _) ?_
    refine specR_callNIH (C := C) gsR fSqr sqrParams [vv gsOr, vv gsOo, .const 0, vv gsN, vv gsZ] sqrBody
      [cellA C orr, cellA C oo, BitVec.ofNat 64 0, BitVec.ofNat 64 p.recs.length, boolW z] (by decide) rfl (by decide) hc.sqr.self
      ⟨by simp +decide [sev, Env.get_cons, Env.get, Env.kill, gpsParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, Env.kill, gpsParams, ctxEnv], rfl,
        by simp +decide [sev, Env.get_cons, Env.get, Env.kill, gpsParams, ctxEnv, hlen],
        by simp +decide [sev, Env.get_cons, Env.get, Env.kill, gpsParams, ctxEnv], trivial⟩
      (Decl.PostU C) (fun _ _ _ _ => True)
      (fun a w s' st ⟨H', hp', hsr⟩ => ⟨H', hp', trivial, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu sqrParams _ rfl hlk)
        (by
          have h := sqr_spec (σ := σ) mode ra C hok hs hc.sqr p.recs orr hR out oo hO hlen z hout hrl hlr hks _ 0 C.H
            (flushedS false s) rfl (Nat.zero_le _) (List.prefix_refl _)
          simp only [List.drop_zero] at h
          exact h))
      (fun _ w s1 H1 hp1 _ => ?_)
    exact specR_returnI _ 0 rfl (fun t ht => ⟨C.EH, C.envM, H1, List.prefix_refl _, hp1,
      fun _ => rfl, ctxOK_H hok H1, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro i C s hf hi hok hs hpl hc hg hF hL hks hR hO
    have hio : i < out.length := by omega
    have hir : i < p.recs.length := by omega
    refine specR_prologue (postGS_locals _) (gps_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : C.H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hol : out.length < 2 ^ 61 := by
      rw [← hlen]
      obtain ⟨o', h1, -⟩ := hR.2 (p.recs.length - 1) (by omega)
      have := (List.getElem?_eq_some_iff.mp h1).1; omega
    have hlw := nd_lt_iff i out.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, gpsParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hio])
      (fun _ => ?_) (fun h => absurd h (by decide))
    unfold gpsStep
    rw [gpsM_succ mode p out _ i C.fe hio]
    obtain ⟨ori, hori, hrr⟩ := hR.2 i hir
    obtain ⟨os, hosl, hosb, hosr⟩ := id hO
    have hio' : i < os.length := by omega
    have hot : C.H[oo + 1 + i]? = some (cellA C os[i]) := by
      have := hosb.2 i (by simp; omega); simpa [List.getElem_map] using this
    obtain ⟨orh, ocv, omj, horh, hrh, hocv, hcv, hom2, htm⟩ := hosr i hio hio'
    obtain ⟨⟨ocr, hocr, hcvr⟩, hrp, hmi, -, -, -⟩ := id hrr
    refine UD.specR_heapLoadI' (C := C) gsRr _ (orr + 1 + i) _ hori (by decide)
      (by simp +decide [sev, Env.get, gpsParams, ctxEnv]; exact cellA_mulIdx C orr i (by omega)) ?_
    refine UD.specR_heapLoadI' (C := C) gsT _ (oo + 1 + i) _ hot (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, gpsParams, ctxEnv]; exact cellA_mulIdx C oo i (by omega)) ?_
    refine UD.specR_heapLoadI' (C := C) gsOcv _ (os[i] + 1) _ hocv (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C os[i]) ?_
    -- the generated type denotes
    refine UD.specR_heapLoadI' (C := C) gsTy _ (ocv + 2) _ hcv.2.2 (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C ocv 2) ?_
    refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [Env.get_cons, Env.get, ctxEnv] <;> rfl) ?_
    refine specR_assignI lDh (vv gsTy) (Enc.idxW out[i].1.type) (by decide) (by simp +decide [Env.get_cons]) ?_
    refine Big.specR_viewP (C := C) out[i].1.type (by simp) (by simp +decide [Env.get] <;> rfl)
      (by simp +decide [Env.get_cons, Env.get, ctxEnv] <;> rfl) (by decide) (fun v P hv _ _ => ?_)
    refine Big.specR_dropM ?_
    refine specR_atEntry fun tv htv => ?_
    have htyD : (denoteE s.store out[i].1.type).isSome = true := denoteE_total' htv.sr.twf (by rw [hv]; rfl)
    -- the level parameters are the record's
    obtain ⟨wg, hwg, hlg⟩ := hcv.2.1
    obtain ⟨wlr, hwlr, hllr⟩ := hcvr.2.1
    refine UD.specR_heapLoadI' (C := C) gsCr (vv gsRr) ori _ hocr (by decide)
      (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
    refine UD.specR_heapLoadI' (C := C) gsLg _ (ocv + 1) _ hwg (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C ocv) ?_
    refine UD.specR_heapLoadI' (C := C) gsLr _ (ocr + 1) _ hwlr (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C ocr) ?_
    by_cases hw : wg = wlr
    swap
    · exact specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hw)
        (fun _ => specR_hangI) (fun h => absurd h (by decide))
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hw])
      (fun h => absurd rfl h) (fun _ => ?_)
    subst hw
    have hlpsE : out[i].1.levelParams = p.recs[i].cvR.levelParams := enlist_eq hok hHN' hlg hllr
    obtain ⟨ks, hkl, hksi⟩ := hks p.recs[i] (List.getElem_mem hir)
    have hlri := hlr p.recs[i] (List.getElem_mem hir)
    have hdi : CVDen out[i].1 s.store := by
      refine ⟨fun n hn => ?_, htyD, by rw [hlpsE]; omega⟩
      rw [hlpsE] at hn
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hn
      rw [denoteN_ext (hksi j hj) htv.sr.floor]; rfl
    -- the name must be new
    refine UD.specR_heapLoadI' (C := C) gsNm (vv gsOcv) ocv _ hcv.1 (by decide)
      (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
    refine specR_envFindI hok hc.csc.k.g hc.csc.k.p gsY (vv gsNm) out[i].1.name (by decide)
      (by simp +decide [sev, Env.get_cons]) (by simp +decide [Env.get_cons, Env.get, gpsParams, ctxEnv]) ?_
    have hrel := find_rel hok out[i].1.name
    revert hrel
    rcases hfn : C.fe.find? out[i].1.name with _ | ci0
    swap
    · intro ⟨o', hm, hci⟩
      rw [hm]
      refine specR_atEntry fun t ht => ?_
      have hoE : o' < C.EN := Nat.lt_of_lt_of_le (cie_lt hci) ht.sr.env.1.len
      exact specR_ifI _ 1 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact ecell_succ_ne hok hoE)
        (fun _ => specR_hangI) (fun h => absurd h (by decide))
    intro hrel
    simp only at hrel
    rw [hrel]
    refine specR_ifI _ 0 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    -- recursor `i`'s generated record
    refine UD.specR_heapLoadI' (C := C) gsRp _ (ori + 1) _ hrp.1 (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, gpsParams, ctxEnv]; exact cellA_add8 C ori) ?_
    refine UD.specR_heapLoadI' (C := C) gsMi _ (ori + 2) _ hmi.1 (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, gpsParams, ctxEnv]; exact cellA_add_ofNat C ori 2) ?_
    have hmaj : p.majorIdxAt i = p.recs[i].mI := by simp [BlockShape.majorIdxAt, List.getElem?_eq_getElem hir]
    have hrpe : p.rulePrefixAt i = p.recs[i].rP := by simp [BlockShape.rulePrefixAt, List.getElem?_eq_getElem hir]
    refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => _) (by rw [pure_bind]) ?_
    set ci : IConstantInfo := gpsCi p out i hio with hci
    have hcin : ci.name = out[i].1.name := rfl
    have hciE : (IConstantInfo.recInfo out[i].1 p.recs[i].mI p.recs[i].rP false []) = ci := by
      rw [hci, gpsCi, hmaj, hrpe]
    refine specR_callNC (C := C) (D := ctxLocals ++ gpsLocals) gsX fGrq grqParams
      [vv gsOcv, vv gsMi, vv gsRp] (grqBody C)
      [cellA C ocv, BitVec.ofNat 64 p.recs[i].mI, BitVec.ofNat 64 p.recs[i].rP]
      (by decide) rfl (by decide) hc.grq
      ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons],
        trivial⟩
      (PostRQ C ci s)
      (fun _ w s' C' => s' = s ∧ ∃ H' EH o, C' = ctxE (ctxH C H') EH ∧ C.H <+: H' ∧ C.EH <+: EH ∧ w = ecell C o ∧
        CIE C.EB EH o ci)
      (fun _ w s' st ⟨hs', H', EH, o, hpH, hpE, _, hw, hcie, hsr⟩ => by
        subst hs'; exact ⟨_, ⟨rfl, H', EH, o, rfl, hpH, hpE, hw, hcie⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu grqParams _ rfl hlk)
        (by
          have h := grq_spec (σ := σ) C hok hc.csc.cp hc.csc.cw
            out[i].1 ocv hcv (by rw [hlpsE]; omega) p.recs[i].mI p.recs[i].rP hmi.2 hrp.2 s
          rw [hciE] at h
          exact h))
      (fun _ w s3 C3 ⟨hs3, H2, EH2, ox, eC, hpH2, hpE2, hw, hcie⟩ => ?_)
    subst eC hw s3
    have hok2 := ctxOK_H hok H2
    have hdn : NewDen ci s.store := by
      refine ⟨hdi.1, hdi.2.1, hdi.2.2, fun _ _ _ h => (by simp [hci, gpsCi] at h),
        fun _ _ h => (by simp [hci, gpsCi] at h)⟩
    have hnew : (ctxH C H2).fe.find? ci.name = none := hfn
    refine specR_idxInsIF (C := ctxH C H2) hok2 hc.csc.k.s hc.csc.k.i hg ci hnew EH2 ox hpE2 hdn
      (fun _ _ _ _ _ h rl hrl => by
        simp only [hci, gpsCi, IConstantInfo.recInfo.injEq] at h
        obtain ⟨-, -, -, -, rfl⟩ := h
        exact absurd hrl List.not_mem_nil)
      (vv gsNm) (vv gsX) gsRi (by decide)
      (by simp +decide [sev, Env.get_cons]; rfl) (by simp +decide [sev, Env.get_cons]; rfl)
      (by simp +decide [Env.get_cons, Env.get, gpsParams, ctxEnv]; rfl) (fun wr2 => ?_)
    have hokI := ctxOK_ins hok2 hpE2 hcie (pushOld_find C.fe ci) (pushOld_findTable hg ci hnew)
    have hfP : ∀ n, (C.fe.push ci).find? n = (ctxIns (ctxH C H2) ((C.fe.push ci).setFlags C.fe.natLit C.fe.strLit)
        EH2 (C.envM.insert ci.name (ecell C ox))).fe.find? n := fun n => (IFEnv.setFlags_find? _ _ _ n).symm
    have htP : ∀ n, (C.fe.push ci).findTable? n = (ctxIns (ctxH C H2) ((C.fe.push ci).setFlags C.fe.natLit
        C.fe.strLit) EH2 (C.envM.insert ci.name (ecell C ox))).fe.findTable? n := fun n => by
      show _ = ((C.fe.push ci).setFlags C.fe.natLit C.fe.strLit).findTable? n
      unfold IFEnv.findTable?; rw [IFEnv.setFlags_find?, IFEnv.setFlags_rawTable?]
    obtain ⟨hfn', hfs'⟩ := push_flags_found (C := ctxH C H2) hF hL ci ox EH2
    refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => _) (by rw [pure_bind]) ?_
    refine specR_callNC (C := ctxIns (ctxH C H2) ((C.fe.push ci).setFlags C.fe.natLit C.fe.strLit) EH2
        (C.envM.insert ci.name (ecell C ox))) (D := ctxLocals ++ gpsLocals) gsFl fFlags [] [] Decl.flBody []
      (by decide) rfl (by decide) hc.csc.flags trivial
      (fun a w s1' st => PostFl (ctxIns (ctxH C H2) ((C.fe.push ci).setFlags C.fe.natLit C.fe.strLit) EH2
        (C.envM.insert ci.name (ecell C ox))) (C.fe.push ci) a w s1' st ∧ s1' = s)
      (fun _ w s1' C' => s1' = s ∧ ∃ H6, C' = ctxFe (ctxH (ctxIns (ctxH C H2) ((C.fe.push ci).setFlags C.fe.natLit
        C.fe.strLit) EH2 (C.envM.insert ci.name (ecell C ox))) H6) (C.fe.push ci) ∧ H2 <+: H6)
      (fun a w s1' st ⟨⟨H6, hp6, hsr⟩, hs'⟩ => ⟨_, ⟨hs', H6, rfl, hp6⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [] _ rfl hlk)
        (specR_pureState (fl_spec _ hokI (by ctx_trg hc.csc.natF) (by ctx_trg hc.csc.strF) (by ctx_trg hc.csc.k.g)
          (by ctx_trg hc.csc.k.p) s hfP htP hfn' hfs')))
      (fun _ w s5 C5 ⟨hs5, H6, eC, hp6⟩ => ?_)
    subst eC s5
    have hokF := ctxOK_fe (ctxOK_H hokI H6) (fe := C.fe.push ci) (fun n => hfP n) (fun n => htP n)
    have hpC6 : C.H <+: H6 := hpH2.trans hp6
    have hLp : LitsPinned (C.fe.push ci) C.pins := by unfold LitsPinned; rw [IFEnv.push_base]; exact hL
    set C' := ctxFe (ctxH (ctxIns (ctxH C H2) ((C.fe.push ci).setFlags C.fe.natLit C.fe.strLit) EH2
        (C.envM.insert ci.name (ecell C ox))) H6) (C.fe.push ci) with hC'
    -- the rest, recursively
    refine specR_congr (m' := gpsM mode p out (out.map (outR z)) (i + 1) C'.fe >>= fun _ => (pure () : AM Unit)) (congrFun (bind_pure _).symm _) ?_
    refine specR_callNC (C := C') (D := ctxLocals ++ gpsLocals) gsR fGps gpsParams
      [vv gsOr, vv gsOo, .op .add [vv gsI, .const 1], vv gsN, vv gsZ] (gpsBody C)
      [cellA C orr, cellA C oo, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 out.length, boolW z]
      (by decide) rfl (by decide) hc.self
      ⟨by simp +decide [sev, Env.get_cons, Env.get, Env.kill, gpsParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, Env.kill, gpsParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, Env.kill, gpsParams, ctxEnv]; exact word_add1_eq i,
        by simp +decide [sev, Env.get_cons, Env.get, Env.kill, gpsParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, Env.kill, gpsParams, ctxEnv], trivial⟩
      (PostGS C')
      (fun _ w s1' C'' => ∃ EH3 envM3 H3, C'' = ctxNew C' C'.fe EH3 envM3 H3 ∧ C'.EH <+: EH3 ∧ C'.H <+: H3 ∧
        (∀ n : NIdx, envM3[n]? = C'.envM[n]?) ∧ CtxOK (ctxNew C' C'.fe EH3 envM3 H3))
      (fun _ w s1' st ⟨EH3, envM3, H3, h1, h2, h3, h4, h5⟩ => ⟨_, ⟨EH3, envM3, H3, rfl, h1, h2, h3, h4⟩, h5⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu gpsParams _ rfl hlk)
        (ih (i + 1) C' s (by omega) (by omega) hokF hs hpl (by ctx_trg hc) (TblGate.push hg ci) (hF.push ci)
          (by show LitsPinned (C.fe.push ci) C.pins; unfold LitsPinned; rw [IFEnv.push_base]; exact hL) hks
          (ptrsRep_mono hpC6 (fun _ _ => recRep_mono hpC6) hR)
          (pRep_mono hpC6 (fun _ _ => rrRep_mono hpC6) hO)))
      (fun _ w s8 C8 ⟨EH3, envM3, H3, eC, hpE3, hp3, hm3, hok3⟩ => ?_)
    subst eC
    have hp3' : H6 <+: H3 := hp3
    -- the push undone
    refine specR_atEntry fun t8 ht8 => ?_
    have hden8 : EnvDen (feMid C.fe ci) C.pins s8.store := by
      refine envDen_sub (fe := C.fe.push ci) (fun n ci' h => ?_) (fun n => by rw [feMid_findTable, push_findTable hg ci hfn])
        ht8.sr.envd
      rw [feMid_find] at h
      rw [IFEnv.find?_push]
      by_cases hb : (ci.name == n) = true
      · have : out[i].1.name = n := by simpa [hcin] using hb
        subst this; rw [hfn] at h; cases h
      · rw [if_neg hb]; exact h
    refine specR_envUndoI (C := ctxNew C' C'.fe EH3 envM3 H3) hok3 out[i].1.name (feMid C.fe ci) rfl hden8 (vv gsNm)
      (by simp +decide [sev, Env.get_cons, Env.get, Env.kill, gpsParams, ctxEnv]) (by decide) ?_
    have hm : ∀ n : NIdx, (envM3.erase out[i].1.name)[n]? = C.envM[n]? := by
      intro n
      rw [Std.HashMap.getElem?_erase, hm3 n, hC']
      by_cases h : out[i].1.name = n
      · subst h; simp [hrel]
      · simp only [ctxFe, ctxH, ctxIns, Std.HashMap.getElem?_insert]
        simp [hcin, h]
    have hEH : C.EH <+: EH3 := hpE2.trans hpE3
    have hokV : CtxOK (ctxIns (ctxH C H3) (feMid C.fe ci) EH3 (envM3.erase out[i].1.name)) :=
      ctxOK_insEq (ctxOK_H hok H3) hEH (feMid_find _ _) (feMid_findTable _ _) hm
    set fe2 := (feMid C.fe ci).setFlags C.fe.natLit C.fe.strLit with hfe2
    have hfV : ∀ n, fe2.find? n = (ctxIns (ctxH C H3) (feMid C.fe ci) EH3 (envM3.erase out[i].1.name)).fe.find? n :=
      fun n => IFEnv.setFlags_find? _ _ _ n
    have htV : ∀ n, fe2.findTable? n = (ctxIns (ctxH C H3) (feMid C.fe ci) EH3 (envM3.erase out[i].1.name)).fe.findTable? n :=
      fun n => by
        show (feMid C.fe ci |>.setFlags C.fe.natLit C.fe.strLit).findTable? n = (feMid C.fe ci).findTable? n
        unfold IFEnv.findTable?; rw [IFEnv.setFlags_find?, IFEnv.setFlags_rawTable?]
    have hnV : fe2.natLit = pinsFound (ctxIns (ctxH C H3) (feMid C.fe ci) EH3 (envM3.erase out[i].1.name)) natPins := by
      show C.fe.natLit = _
      rw [hF.nat, natLitStoredBy_pins hL]
      unfold pinsFound ctxIns
      simp only [feMid_find]; rfl
    have hsV : fe2.strLit = pinsFound (ctxIns (ctxH C H3) (feMid C.fe ci) EH3 (envM3.erase out[i].1.name)) strPins := by
      show C.fe.strLit = _
      rw [hF.str, strLitStoredBy_pins hL]
      unfold pinsFound ctxIns
      simp only [feMid_find]; rfl
    refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => _) (by rw [pure_bind]) ?_
    refine specR_callNC (C := ctxIns (ctxH C H3) (feMid C.fe ci) EH3 (envM3.erase out[i].1.name))
      (D := ctxLocals ++ gpsLocals) gsFl fFlags [] [] Decl.flBody []
      (by decide) rfl (by decide) hc.csc.flags trivial
      (fun a w s1' st => PostFl (ctxIns (ctxH C H3) (feMid C.fe ci) EH3 (envM3.erase out[i].1.name)) fe2 a w s1' st ∧ s1' = s8)
      (fun _ w s1' C' => s1' = s8 ∧ ∃ H9, C' = ctxFe (ctxH (ctxIns (ctxH C H3) (feMid C.fe ci) EH3
        (envM3.erase out[i].1.name)) H9) fe2 ∧ H3 <+: H9)
      (fun a w s1' st ⟨⟨H9, hp9, hsr⟩, hs'⟩ => ⟨_, ⟨hs', H9, rfl, hp9⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [] _ rfl hlk)
        (specR_pureState (fl_spec _ hokV (by ctx_trg hc.csc.natF) (by ctx_trg hc.csc.strF) (by ctx_trg hc.csc.k.g)
          (by ctx_trg hc.csc.k.p) s8 hfV htV hnV hsV)))
      (fun _ w s9 C9 ⟨hs9, H9, eC, hp9⟩ => ?_)
    subst eC s9
    have hp9' : H3 <+: H9 := hp9
    -- back at the entry environment
    refine specR_atEntry fun t9 ht9 => ?_
    have hfE : ∀ n, C.fe.find? n = fe2.find? n := fun n => (fe2_find C.fe ci n).symm
    have htE : ∀ n, C.fe.findTable? n = fe2.findTable? n := fun n => (fe2_findTable C.fe ci n).symm
    refine specR_feI (fe := C.fe) rfl (envDen_congr hfE htE ht9.sr.envd) ?_
    exact specR_returnI _ 0 rfl (fun t ht => ⟨EH3, envM3.erase out[i].1.name, H9,
      hEH, hpC6.trans (hp3'.trans hp9'), hm,
      ctxOK_fe (ctxOK_H hokV H9) (fe := C.fe) (fun n => (feMid_find C.fe ci n).symm)
        (fun n => (feMid_findTable C.fe ci n).symm),
      sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Ind
