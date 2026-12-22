import ConPanqueque.T.Ind.NestRootF

/-!
# The seeds: outside classes as container instances (`classSeeds`, `nestSeedOf`, `nestSeeds`)

GENERAL.md step 6.  `sdm`/`sdo`: a class's key in the walk's representation (each parameter's member applications
abstracted to the canonical holes, then its free variables moved to the canonical parameters and holes).
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

def sdmA := ofString "sdm_a"
def sdmJ := ofString "sdm_j"
def sdmAcc := ofString "sdm_acc"
def sdmMs := ofString "sdm_ms"
def sdmLv := ofString "sdm_lv"
def sdmNp := ofString "sdm_np"
def sdmDh := ofString "sdm_dh"
def sdmL := ofString "sdm_l"
def sdmX := ofString "sdm_x"
def sdmY := ofString "sdm_y"
def sdmZ := ofString "sdm_z"
def sdmAcc2 := ofString "sdm_acc2"
def sdmR := ofString "sdm_r"
def fSdm := ofString "seedParamsMap"

def sdmParams : List MlS := [sdmA, sdmJ, sdmAcc, sdmMs, sdmLv, sdmNp, sdmDh]
def sdmLocals : List MlS := [sdmL, sdmX, sdmY, sdmZ, sdmAcc2, sdmR]

def sdmBody : ProgHOL 64 := prologue sdmLocals
  (.seq (.assign .local sdmL (.load .one (vv sdmA)))
  (.ite (.cmp .lower (vv sdmJ) (vv sdmL))
    (.seq (.assign .local sdmX (elemE sdmA sdmJ))
    (.seq (.call (some (some (.local, sdmY), none)) fRapTop [vv sdmX, vv sdmMs, vv sdmLv, .const 0, vv sdmNp])
    (.seq (.call (some (some (.local, sdmZ), none)) fTcp [vv sdmY, vv sdmDh])
    (.seq (.call (some (some (.local, sdmAcc2), none)) ExPre.fAppend [vv sdmAcc, vv sdmZ])
    (.seq (.call (some (some (.local, sdmR), none)) fSdm
        [vv sdmA, .op .add [vv sdmJ, .const 1], vv sdmAcc2, vv sdmMs, vv sdmLv, vv sdmNp, vv sdmDh])
      (.return (vv sdmR)))))))
    (.return (vv sdmAcc))))

def sdoI := ofString "sdo_i"
def sdoUs := ofString "sdo_us"
def sdoDs := ofString "sdo_ds"
def sdoNpc := ofString "sdo_npc"
def sdoMs := ofString "sdo_ms"
def sdoLv := ofString "sdo_lv"
def sdoNp := ofString "sdo_np"
def sdoDh := ofString "sdo_dh"
def sdoA0 := ofString "sdo_a0"
def sdoD2 := ofString "sdo_d2"
def sdoK := ofString "sdo_k"
def sdoR := ofString "sdo_r"
def fSdo := ofString "nestSeedOf"

def sdoParams : List MlS := [sdoI, sdoUs, sdoDs, sdoNpc, sdoMs, sdoLv, sdoNp, sdoDh]
def sdoLocals : List MlS := [sdoA0, sdoD2, sdoK, sdoR]

def sdoBody (C : Ctx) : ProgHOL 64 := prologue sdoLocals
  (alloc1 C sdoA0 (.const 0)
  (.seq (.call (some (some (.local, sdoD2), none)) fSdm
      [vv sdoDs, .const 0, vv sdoA0, vv sdoMs, vv sdoLv, vv sdoNp, vv sdoDh])
  (alloc3 C sdoK (vv sdoI) (vv sdoUs) (vv sdoD2)
  (alloc2 C sdoR (vv sdoK) (vv sdoNpc) (.return (vv sdoR))))))

def csfA := ofString "csf_a"
def csfJ := ofString "csf_j"
def csfAcc := ofString "csf_acc"
def csfMs := ofString "csf_ms"
def csfLv := ofString "csf_lv"
def csfNp := ofString "csf_np"
def csfDh := ofString "csf_dh"
def csfL := ofString "csf_l"
def csfOp := ofString "csf_op"
def csfMw := ofString "csf_mw"
def csfOa := ofString "csf_oa"
def csfI := ofString "csf_i"
def csfUs := ofString "csf_us"
def csfDs := ofString "csf_ds"
def csfNpc := ofString "csf_npc"
def csfSd := ofString "csf_sd"
def csfAcc2 := ofString "csf_acc2"
def csfR := ofString "csf_r"
def fCsf := ofString "classSeedsF"

def csfParams : List MlS := [csfA, csfJ, csfAcc, csfMs, csfLv, csfNp, csfDh]
def csfLocals : List MlS := [csfL, csfOp, csfMw, csfOa, csfI, csfUs, csfDs, csfNpc, csfSd, csfAcc2, csfR]

def csfNext (acc : MlS) : ProgHOL 64 :=
  .seq (.call (some (some (.local, csfR), none)) fCsf
      [vv csfA, .op .add [vv csfJ, .const 1], vv acc, vv csfMs, vv csfLv, vv csfNp, vv csfDh])
    (.return (vv csfR))

/-- **`classSeeds`** from class `j` on: every outside class (member word `0`) as a seed, appended to `acc`. -/
def csfBody : ProgHOL 64 := prologue csfLocals
  (.seq (.assign .local csfL (.load .one (vv csfA)))
  (.ite (.cmp .lower (vv csfJ) (vv csfL))
    (.seq (.assign .local csfOp (elemE csfA csfJ))
    (.seq (.assign .local csfMw (.load .one (.op .add [vv csfOp, .const 16])))
    (.ite (.cmp .equal (vv csfMw) (.const 0))
      (.seq (.assign .local csfOa (.load .one (.op .add [vv csfOp, .const 24])))
      (.seq (.assign .local csfI (.load .one (vv csfOa)))
      (.seq (.assign .local csfUs (.load .one (.op .add [vv csfOa, .const 8])))
      (.seq (.assign .local csfDs (.load .one (.op .add [vv csfOa, .const 16])))
      (.seq (.assign .local csfNpc (.load .one (.op .add [vv csfOa, .const 24])))
      (.seq (.call (some (some (.local, csfSd), none)) fSdo
          [vv csfI, vv csfUs, vv csfDs, vv csfNpc, vv csfMs, vv csfLv, vv csfNp, vv csfDh])
      (.seq (.call (some (some (.local, csfAcc2), none)) ExPre.fAppend [vv csfAcc, vv csfSd])
        (csfNext csfAcc2))))))))
      (csfNext csfAcc))))
    (.return (vv csfAcc))))

def sflD := ofString "sfl_d"
def sflI := ofString "sfl_i"
def sflN := ofString "sfl_n"
def sflAcc := ofString "sfl_acc"
def sflX := ofString "sfl_x"
def sflW := ofString "sfl_w"
def sflR := ofString "sfl_r"
def fSfl := ofString "seedFuel"

def sflParams : List MlS := [sflD, sflI, sflN, sflAcc]
def sflLocals : List MlS := [sflX, sflW, sflR]

/-- The seed's fuel: `acc` maxed with `whnfWalkFuel` of the parameters from `i` on. -/
def sflBody : ProgHOL 64 := prologue sflLocals
  (.ite (.cmp .lower (vv sflI) (vv sflN))
    (.seq (.assign .local sflX (elemE sflD sflI))
    (.seq (.call (some (some (.local, sflW), none)) fWwf [vv sflX])
    (.ite (.cmp .lower (vv sflAcc) (vv sflW))
      (.seq (.call (some (some (.local, sflR), none)) fSfl [vv sflD, .op .add [vv sflI, .const 1], vv sflN, vv sflW])
        (.return (vv sflR)))
      (.seq (.call (some (some (.local, sflR), none)) fSfl [vv sflD, .op .add [vv sflI, .const 1], vv sflN, vv sflAcc])
        (.return (vv sflR))))))
    (.return (vv sflAcc)))

def nsfA := ofString "nsf_a"
def nsfK := ofString "nsf_k"
def nsfNs := ofString "nsf_ns"
def nsfPg := ofString "nsf_pg"
def nsfMs := ofString "nsf_ms"
def nsfNp := ofString "nsf_np"
def nsfLv := ofString "nsf_lv"
def nsfPp := ofString "nsf_pp"
def nsfSrt := ofString "nsf_srt"
def nsfBd := ofString "nsf_bd"
def nsfL := ofString "nsf_l"
def nsfSp := ofString "nsf_sp"
def nsfKr := ofString "nsf_kr"
def nsfNpc := ofString "nsf_npc"
def nsfCi := ofString "nsf_ci"
def nsfUs := ofString "nsf_us"
def nsfDs := ofString "nsf_ds"
def nsfDl := ofString "nsf_dl"
def nsfF := ofString "nsf_f"
def nsfLm := ofString "nsf_lm"
def nsfHi0 := ofString "nsf_hi0"
def nsfNi := ofString "nsf_ni"
def nsfCty := ofString "nsf_cty"
def nsfQ := ofString "nsf_q"
def nsfNs2 := ofString "nsf_ns2"
def nsfR := ofString "nsf_r"
def fNsf := ofString "nestSeedsF"

def nsfParams : List MlS := [nsfA, nsfK, nsfNs, nsfPg, nsfMs, nsfNp, nsfLv, nsfPp, nsfSrt, nsfBd]
def nsfLocals : List MlS := [nsfL, nsfSp, nsfKr, nsfNpc, nsfCi, nsfUs, nsfDs, nsfDl, nsfF, nsfLm, nsfHi0, nsfNi, nsfCty,
  nsfQ, nsfNs2, nsfR, lCn, lSrc, lDst, lCi, lCz, lFl, lDh, lDt, lDg, lDi, lRp, lRn]

/-- **`nestSeeds`** from seed `k` on, threading the walk's state. -/
def nsfBody : ProgHOL 64 := prologue nsfLocals
  (.seq (.assign .local nsfL (.load .one (vv nsfA)))
  (.ite (.cmp .lower (vv nsfK) (vv nsfL))
    (.seq (.assign .local nsfSp (elemE nsfA nsfK))
    (.seq (.assign .local nsfKr (.load .one (vv nsfSp)))
    (.seq (.assign .local nsfNpc (.load .one (.op .add [vv nsfSp, .const 8])))
    (.seq (.assign .local nsfCi (.load .one (vv nsfKr)))
    (.seq (.assign .local nsfUs (.load .one (.op .add [vv nsfKr, .const 8])))
    (.seq (.assign .local nsfDs (.load .one (.op .add [vv nsfKr, .const 16])))
    (.seq (.assign .local nsfDl (.load .one (vv nsfDs)))
    (.seq (.call (some (some (.local, nsfF), none)) fSfl [vv nsfDs, .const 0, vv nsfDl, .const 1024])
    (.seq (.assign .local nsfLm (.load .one (vv nsfMs)))
    (.seq (.assign .local nsfHi0 (.op .add [vv nsfNp, vv nsfLm]))
    (.seq (.call (some (some (.local, nsfNi), none)) fNestInstType
        [vv nsfCi, vv nsfUs, vv nsfDs, vv nsfDl, vv nsfMs, vv nsfNp, vv nsfHi0, vv nsfSrt])
    (.seq (.assign .local nsfCty (.load .one (.op .add [vv nsfNi, .const 8])))
    (.seq (.assign .local lDh (vv nsfUs)) (.seq (.assign .local lFl (vv lFls)) (.seq lsViewP
    (.ite (.cmp .notLower (vv nsfF) (.const (BitVec.ofNat 64 (2 ^ 58)))) hang
    (.ite (.cmp .notLower (vv nsfNpc) (.const (BitVec.ofNat 64 (2 ^ 56)))) hang
    (.ite (.cmp .notLower (vv nsfDl) (.const (BitVec.ofNat 64 (2 ^ 56)))) hang
    (.seq (.call (some (some (.local, nsfQ), none)) fNck
        [vv nsfF, .const 0, vv nsfCi, vv nsfUs, vv nsfDs, vv nsfNpc, vv nsfCty, vv nsfPg, vv nsfNs, vv nsfMs, vv nsfNp,
          vv nsfLv, vv nsfPp, vv nsfSrt, vv nsfBd])
    (.seq (.assign .local nsfNs2 (.load .one (.op .add [vv nsfQ, .const 8])))
    (.seq (.call (some (some (.local, nsfR), none)) fNsf
        [vv nsfA, .op .add [vv nsfK, .const 1], vv nsfNs2, vv nsfPg, vv nsfMs, vv nsfNp, vv nsfLv, vv nsfPp, vv nsfSrt, vv nsfBd])
      (.return (vv nsfR)))))))))))))))))))))))
    (.return (vv nsfNs))))

structure SDCodes (C : Ctx) : Prop where
  crest : CrestCodes C
  sdm : C.code.lookup fSdm = some (sdmParams.map (fun p => (p, ShapeHOL.one)), sdmBody, .one)
  sdo : C.code.lookup fSdo = some (sdoParams.map (fun p => (p, ShapeHOL.one)), sdoBody C, .one)
  csf : C.code.lookup fCsf = some (csfParams.map (fun p => (p, ShapeHOL.one)), csfBody, .one)
  sfl : C.code.lookup fSfl = some (sflParams.map (fun p => (p, ShapeHOL.one)), sflBody, .one)
  nsf : C.code.lookup fNsf = some (nsfParams.map (fun p => (p, ShapeHOL.one)), nsfBody, .one)
  nfr : NFRCodes C

/-- A seed record at `o`: `[key, nPc]`. -/
def SeedRep (C : Ctx) (H : List (BitVec 64)) (o : Nat) (sd : NestKey × Nat) : Prop :=
  (∃ ok, H[o]? = some (cellA C ok) ∧ NKRep C H ok sd.1) ∧ NatE H (o + 1) sd.2

theorem seedRep_mono {C : Ctx} {H H' : List (BitVec 64)} (hp : H <+: H') {o : Nat} {sd : NestKey × Nat}
    (h : SeedRep C H o sd) : SeedRep C H' o sd :=
  let ⟨⟨ok, h1, h2⟩, h3⟩ := h; ⟨⟨ok, get_prefix h1 hp, nkRep_mono hp h2⟩, natE_mono hp h3⟩

/-- A parameter's image. -/
def seedParam (ctx : NestCtx) (holes : List EIdx) (x : EIdx) : AM EIdx := do
  let y ← replaceApps ctx.names ctx.lvls 0 ctx.nP x
  replaceFVars (.keyMap ctx.params holes) y

section
variable {σ : Type}

theorem sdm_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ sdmLocals → (ctxEnv C ++ sdmParams.zip vals).get x = none :=
  Knot.params_none C sdmLocals sdmParams vals (by decide) (by decide)

set_option maxHeartbeats 16000000 in
/-- **The seed's parameters** from `j` on, appended to `acc`. -/
theorem sdm_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : SDCodes C)
    (ctx : NestCtx) (holes : List EIdx) (names : List NIdx) (om : Nat) (hN : ctx.names = names)
    (hnl : names.length < 2 ^ 59) (hM : PtrsRep C C.H om (NameRep C C.H) names) (hnP : ctx.nP < 2 ^ 62)
    (pdh : Nat) (hdh : BlkAt C.H pdh ((ctx.params ++ holes).map Enc.idxW))
    (xs : List EIdx) (oa : Nat) (hxl : xs.length < 2 ^ 58) :
    ∀ f j (acc : List EIdx) (oc : Nat) (H : List (BitVec 64)) (s : AState), xs.length - j = f → j ≤ xs.length →
      C.H <+: H → BlkAt H oa (xs.map Enc.idxW) → BlkAt H oc (acc.map Enc.idxW) →
      SpecR (σ := σ) (Pre (ctxH C H) s (sdmParams.zip [cellA C oa, BitVec.ofNat 64 j, cellA C oc, cellA C om,
        Enc.idxW ctx.lvls, BitVec.ofNat 64 ctx.nP, cellA C pdh])) sdmBody s
        ((xs.drop j).mapM (seedParam ctx holes) >>= fun r => pure (acc ++ r)) (PostA (ctxH C H)) := by
  intro f
  induction f with
  | zero =>
    intro j acc oc H s hf hj hp hb hacc
    have hjl : j = xs.length := by omega
    subst hjl
    refine specR_prologue (postA_locals _) (sdm_none _ _) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) sdmL (vv sdmA) oa _ hb.1 (by decide)
      (by simp +decide [sev, Env.get, sdmParams, ctxEnv]; rfl) ?_
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, sdmParams, ctxEnv,
        Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    simp only [List.drop_length, List.mapM_nil, pure_bind, List.append_nil]
    exact specR_returnI _ (cellA C oc) (by simp +decide [sev, Env.get_cons, Env.get, sdmParams, ctxEnv])
      (fun t ht => ⟨H, oc, List.prefix_refl _, rfl, hacc, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro j acc oc H s hf hj hp hb hacc
    have hjl : j < xs.length := by omega
    refine specR_prologue (postA_locals _) (sdm_none _ _) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) sdmL (vv sdmA) oa _ hb.1 (by decide)
      (by simp +decide [sev, Env.get, sdmParams, ctxEnv]; rfl) ?_
    have hlw := ConPanqueque.T.Decl.nd_lt_iff j xs.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp only [sev, sev_vv, Env.get_cons]; simp +decide [Env.get, sdmParams, ctxEnv,
        Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hjl]) (fun _ => ?_) (fun h => absurd h (by decide))
    refine specR_congr (m' := seedParam ctx holes xs[j] >>= fun y =>
      (xs.drop (j + 1)).mapM (seedParam ctx holes) >>= fun r => pure ((acc ++ [y]) ++ r))
      (by have hd : xs.drop j = xs[j] :: xs.drop (j + 1) := List.drop_eq_getElem_cons hjl
          rw [hd, List.mapM_cons]; simp only [bind_assoc, pure_bind, List.append_assoc, List.singleton_append]) ?_
    have h1 := hb.2 j (by simpa using hjl)
    rw [List.getElem_map] at h1
    refine UD.specR_heapLoadI' (C := ctxH C H) sdmX _ (oa + 1 + j) (Enc.idxW xs[j]) h1 (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, sdmParams, ctxEnv, elemE]; exact elemE_addr C oa j (by omega)) ?_
    refine specR_congr (m' := replaceApps ctx.names ctx.lvls 0 ctx.nP xs[j] >>= fun y =>
      targetCanonParams (ctx.params ++ holes) y >>= fun z =>
      (xs.drop (j + 1)).mapM (seedParam ctx holes) >>= fun r => pure ((acc ++ [z]) ++ r))
      (by simp only [seedParam, bind_assoc, rf_keyMap]) ?_
    refine specR_callNIH (C := ctxH C H) sdmY fRapTop rptParams [vv sdmX, vv sdmMs, vv sdmLv, .const 0, vv sdmNp] rptBody
      [Enc.idxW xs[j], cellA C om, Enc.idxW ctx.lvls, BitVec.ofNat 64 0, BitVec.ofNat 64 ctx.nP] (by decide) rfl
      (by decide) hc.crest.rt
      ⟨by simp [sev, Env.get_cons], by simp +decide [sev, Env.get_cons, Env.get, sdmParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, sdmParams, ctxEnv], rfl,
        by simp +decide [sev, Env.get_cons, Env.get, sdmParams, ctxEnv], trivial⟩
      (PostK (ctxH C H)) (fun r w _ _ => w = Enc.idxW r) (fun r w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu rptParams _ rfl hlk) (by
        have h := rpt_spec (σ := σ) ra C hok hc.crest names om hnl hM ctx.lvls 0 ctx.nP (by omega) xs[j] H hp s
        rw [hN]; exact h))
      (fun y w s1 H1 hp1 hw => ?_)
    subst hw
    have hp1' : H <+: H1 := hp1
    refine specR_callNIH (C := ctxH C H1) sdmZ fTcp tcpParams [vv sdmY, vv sdmDh] tcpBody
      [Enc.idxW y, cellA C pdh] (by decide) rfl (by decide) hc.crest.tcp
      ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons, Env.get, sdmParams, ctxEnv], trivial⟩
      (PostK (ctxH C H1)) (fun r w _ _ => w = Enc.idxW r) (fun r w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu tcpParams _ rfl hlk)
        (tcp_spec ra C hok hc.crest.rfw hc.crest.tcp (ctx.params ++ holes) pdh H1 (hp.trans hp1')
          (blkAt_mono hdh (hp.trans hp1')) s1 y))
      (fun z w s2 H2 hp2 hw => ?_)
    subst hw
    have hp2' : H1 <+: H2 := hp2
    refine specR_appendI hok hc.crest.app H2 sdmAcc2 (vv sdmAcc) (vv sdmZ) (acc.map Enc.idxW) (Enc.idxW z) oc
      (blkAt_mono hacc (hp1'.trans hp2')) (by decide) (by simp +decide [sev, Env.get_cons, Env.get, sdmParams, ctxEnv])
      (by simp [sev, Env.get_cons]) (fun H3 oc2 hp3 hacc3 => ?_)
    refine specR_congr (m' := ((xs.drop (j + 1)).mapM (seedParam ctx holes) >>=
      fun r => pure ((acc ++ [z]) ++ r)) >>= fun r => pure r) (by simp only [bind_pure]) ?_
    refine specR_callNIH (C := ctxH C H3) sdmR fSdm sdmParams
      [vv sdmA, .op .add [vv sdmJ, .const 1], vv sdmAcc2, vv sdmMs, vv sdmLv, vv sdmNp, vv sdmDh] sdmBody
      [cellA C oa, BitVec.ofNat 64 (j + 1), cellA C oc2, cellA C om, Enc.idxW ctx.lvls, BitVec.ofNat 64 ctx.nP,
        cellA C pdh] (by decide) rfl (by decide) hc.sdm
      ⟨by simp +decide [sev, Env.get_cons, Env.get, sdmParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, sdmParams, ctxEnv]; exact e_succ j, by simp [sev, Env.get_cons],
        by simp +decide [sev, Env.get_cons, Env.get, sdmParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, sdmParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, sdmParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, sdmParams, ctxEnv],
        trivial⟩
      (PostA (ctxH C H3)) (fun a w _ H' => ∃ o, w = cellA C o ∧ BlkAt H' o (a.map Enc.idxW))
      (fun a w s' st ⟨H', o, hp', hw, hb', hsr⟩ => ⟨H', hp', ⟨o, hw, hb'⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu sdmParams _ rfl hlk)
        (ih (j + 1) (acc ++ [z]) oc2 H3 s2 (by omega) (by omega) (((hp.trans hp1').trans hp2').trans hp3)
          (blkAt_mono hb ((hp1'.trans hp2').trans hp3)) (by simpa using hacc3)))
      (fun r w s3 H4 hp4 ⟨o4, hw4, hb4⟩ => ?_)
    subst hw4
    exact specR_returnI _ (cellA C o4) (by simp [sev, Env.get_cons])
      (fun t ht => ⟨H4, o4, ((hp1'.trans hp2').trans hp3).trans hp4, rfl, hb4, sr_of_eq ht.sr rfl rfl rfl rfl⟩)


theorem sdo_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ sdoLocals → (ctxEnv C ++ sdoParams.zip vals).get x = none :=
  Knot.params_none C sdoLocals sdoParams vals (by decide) (by decide)

/-- A seed record. -/
def PostSeed (C : Ctx) (sd : NestKey × Nat) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H' o, C.H <+: H' ∧ w = cellA C o ∧ SeedRep C H' o sd ∧ SR (ctxH C H') s' st

theorem postSeed_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostSeed C a w s' st → PostSeed C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', o, hp, hw, h1, hs⟩ => ⟨H', o, hp, hw, h1, sr_of_eq hs rfl rfl rfl rfl⟩

set_option maxHeartbeats 16000000 in
/-- **`nestSeedOf`**: the class `I.{us} ds` as a seed. -/
theorem sdo_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : SDCodes C)
    (ctx : NestCtx) (holes : List EIdx) (names : List NIdx) (om : Nat) (hN : ctx.names = names)
    (hnl : names.length < 2 ^ 59) (hM : PtrsRep C C.H om (NameRep C C.H) names) (hnP : ctx.nP < 2 ^ 62)
    (pdh : Nat) (hdh : BlkAt C.H pdh ((ctx.params ++ holes).map Enc.idxW))
    (I : NIdx) (us : LsIdx) (ds : List EIdx) (od nPc : Nat) (hdl : ds.length < 2 ^ 58) (hnpc : nPc < 2 ^ 63)
    (H : List (BitVec 64)) (hp : C.H <+: H) (hod : BlkAt H od (ds.map Enc.idxW)) (s : AState) :
    SpecR (σ := σ) (Pre (ctxH C H) s (sdoParams.zip [Enc.idxW I, Enc.idxW us, cellA C od, BitVec.ofNat 64 nPc,
      cellA C om, Enc.idxW ctx.lvls, BitVec.ofNat 64 ctx.nP, cellA C pdh])) (sdoBody C) s
      (nestSeedOf ctx holes I us ds nPc) (PostSeed (ctxH C H)) := by
  refine specR_prologue (postSeed_locals _) (sdo_none _ _) ?_
  refine specR_alloc1I (ctxOK_H hok H) sdoA0 (.const 0) 0 (by decide) (fun _ => rfl) (fun H0 ws hp0 hws => ?_)
  have g0 : ((H0 ++ ws).set H0.length 0)[H0.length]? = some 0 := by simp [List.getElem?_set, hws]
  have hp0' : H <+: _ := (hp0 : H <+: H0).trans (img1_prefix H0 ws 0 hws)
  have hb0 : BlkAt ((H0 ++ ws).set H0.length 0) H0.length (([] : List EIdx).map Enc.idxW) :=
    ⟨by simpa using g0, fun i hi => by simp at hi⟩
  refine specR_congr (m' := ((ds.drop 0).mapM (seedParam ctx holes) >>= fun r => pure ([] ++ r)) >>= fun ds2 =>
    pure ((⟨I, us, ds2⟩ : NestKey), nPc)) (by simp only [nestSeedOf, seedParam, List.drop_zero, List.nil_append, bind_assoc, pure_bind]; rfl) ?_
  refine specR_callNIH (C := ctxH C _) sdoD2 fSdm sdmParams
    [vv sdoDs, .const 0, vv sdoA0, vv sdoMs, vv sdoLv, vv sdoNp, vv sdoDh] sdmBody
    [cellA C od, BitVec.ofNat 64 0, cellA C H0.length, cellA C om, Enc.idxW ctx.lvls, BitVec.ofNat 64 ctx.nP,
      cellA C pdh] (by decide) rfl (by decide) hc.sdm
    ⟨by simp +decide [sev, Env.get_cons, Env.get, sdoParams, ctxEnv], rfl, by simp [sev, Env.get_cons]; rfl,
      by simp +decide [sev, Env.get_cons, Env.get, sdoParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, sdoParams, ctxEnv],
      by simp +decide [sev, Env.get_cons, Env.get, sdoParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, sdoParams, ctxEnv],
      trivial⟩
    (PostA (ctxH C _)) (fun a w _ H' => ∃ o, w = cellA C o ∧ BlkAt H' o (a.map Enc.idxW))
    (fun a w s' st ⟨H', o, hp', hw, hb', hsr⟩ => ⟨H', hp', ⟨o, hw, hb'⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu sdmParams _ rfl hlk)
      (sdm_spec ra C hok hc ctx holes names om hN hnl hM hnP pdh hdh ds od hdl _ 0 [] H0.length _ s rfl (by omega)
        (hp.trans hp0') (blkAt_mono hod hp0') hb0))
    (fun ds2 w s1 H1 hp1 ⟨o1, hw1, hb1⟩ => ?_)
  subst hw1
  have hp1' : _ <+: H1 := hp1
  refine specR_alloc3I (ctxOK_H hok H1) sdoK (vv sdoI) (vv sdoUs) (vv sdoD2) (Enc.idxW I) (Enc.idxW us) (cellA C o1)
    (by decide) (fun _ => by simp +decide [sev, Env.get_cons, Env.get, sdoParams, ctxEnv])
    (fun _ => by simp +decide [sev, Env.get_cons, Env.get, sdoParams, ctxEnv])
    (fun _ => by simp +decide [sev, Env.get_cons] <;> rfl) (fun H2 ws2 hp2 hws2 => ?_)
  obtain ⟨k0, k1, k2⟩ := img3_get H2 ws2 (Enc.idxW I) (Enc.idxW us) (cellA C o1) hws2
  have hp2' : H1 <+: _ := (hp2 : H1 <+: H2).trans (img3_prefix H2 ws2 (Enc.idxW I) (Enc.idxW us) (cellA C o1) hws2)
  have hkr : NKRep C _ H2.length ⟨I, us, ds2⟩ := ⟨k0, k1, o1, k2, blkAt_mono hb1 hp2'⟩
  refine specR_alloc2I (ctxOK_H hok _) sdoR (vv sdoK) (vv sdoNpc) (cellA C H2.length) (BitVec.ofNat 64 nPc) (by decide)
    (fun _ => by simp +decide [sev, Env.get_cons] <;> rfl) (fun _ => by simp +decide [sev, Env.get_cons, Env.get, sdoParams, ctxEnv])
    (fun H3 ws3 hp3 hws3 => ?_)
  obtain ⟨r0, r1⟩ := img2_get H3 ws3 (cellA C H2.length) (BitVec.ofNat 64 nPc) hws3
  have hp3' : _ <+: _ := (hp3 : _ <+: H3).trans (img2_prefix H3 ws3 (cellA C H2.length) (BitVec.ofNat 64 nPc) hws3)
  exact specR_returnI _ _ (by simp [sev, Env.get_cons]; rfl) (fun t ht =>
    ⟨_, H3.length, ((hp0'.trans hp1').trans hp2').trans hp3', rfl, ⟨⟨H2.length, r0, nkRep_mono hp3' hkr⟩, ⟨r1, hnpc⟩⟩,
      sr_of_eq ht.sr rfl rfl rfl rfl⟩)


theorem csf_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ csfLocals → (ctxEnv C ++ csfParams.zip vals).get x = none :=
  Knot.params_none C csfLocals csfParams vals (by decide) (by decide)

/-- Seed records. -/
def PostSeeds (C : Ctx) (r : List (NestKey × Nat)) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H' o, C.H <+: H' ∧ w = cellA C o ∧ PRep C H' o (SeedRep C) r ∧ SR (ctxH C H') s' st

theorem postSeeds_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostSeeds C a w s' st → PostSeeds C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', o, hp, hw, h1, hs⟩ => ⟨H', o, hp, hw, h1, sr_of_eq hs rfl rfl rfl rfl⟩

set_option maxHeartbeats 32000000 in
/-- **`classSeeds`** from class `j` on. -/
theorem csf_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : SDCodes C)
    (ctx : NestCtx) (holes : List EIdx) (names : List NIdx) (om : Nat) (hN : ctx.names = names)
    (hnl : names.length < 2 ^ 59) (hM : PtrsRep C C.H om (NameRep C C.H) names) (hnP : ctx.nP < 2 ^ 62)
    (pdh : Nat) (hdh : BlkAt C.H pdh ((ctx.params ++ holes).map Enc.idxW))
    (pfvs : List EIdx) (cls : List TargetMajor) (oc : Nat) (hcl : TMBlk C C.H oc pfvs cls) (hcll : cls.length < 2 ^ 58) :
    ∀ f j (acc : List (NestKey × Nat)) (pa : Nat) (H : List (BitVec 64)) (s : AState), cls.length - j = f →
      j ≤ cls.length → C.H <+: H → PRep C H pa (SeedRep C) acc →
      SpecR (σ := σ) (Pre (ctxH C H) s (csfParams.zip [cellA C oc, BitVec.ofNat 64 j, cellA C pa, cellA C om,
        Enc.idxW ctx.lvls, BitVec.ofNat 64 ctx.nP, cellA C pdh])) csfBody s
        (classSeeds ctx holes (cls.drop j) >>= fun r => pure (acc ++ r)) (PostSeeds (ctxH C H)) := by
  obtain ⟨ps, hpl, hpb, hpr⟩ := hcl
  intro f
  induction f with
  | zero =>
    intro j acc pa H s hf hj hp hA
    have hjl : j = cls.length := by omega
    subst hjl
    refine specR_prologue (postSeeds_locals _) (csf_none _ _) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) csfL (vv csfA) oc _ (show H[oc]? = some (BitVec.ofNat 64 cls.length) by simpa [hpl] using get_prefix hpb.1 hp) (by decide)
      (by simp +decide [sev, Env.get, csfParams, ctxEnv]; rfl) ?_
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, csfParams, ctxEnv,
        Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_length, classSeeds]
    simp only [pure_bind, List.append_nil]
    exact specR_returnI _ (cellA C pa) (by simp +decide [sev, Env.get_cons, Env.get, csfParams, ctxEnv])
      (fun t ht => ⟨H, pa, List.prefix_refl _, rfl, hA, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro j acc pa H s hf hj hp hA
    have hjl : j < cls.length := by omega
    refine specR_prologue (postSeeds_locals _) (csf_none _ _) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) csfL (vv csfA) oc _ (show H[oc]? = some (BitVec.ofNat 64 cls.length) by simpa [hpl] using get_prefix hpb.1 hp) (by decide)
      (by simp +decide [sev, Env.get, csfParams, ctxEnv]; rfl) ?_
    have hlw := ConPanqueque.T.Decl.nd_lt_iff j cls.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp only [sev, sev_vv, Env.get_cons]; simp +decide [Env.get, csfParams, ctxEnv,
        Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hjl]) (fun _ => ?_) (fun h => absurd h (by decide))
    obtain ⟨op, hop, hrep, -, -⟩ := hpr j hjl
    have hopj : ps[j]'(by omega) = op := by simpa [List.getElem?_eq_getElem (show j < ps.length by omega)] using hop
    have hx := hpb.2 j (by simp; omega)
    simp only [List.getElem_map, hopj] at hx
    refine UD.specR_heapLoadI' (C := ctxH C H) csfOp _ (oc + 1 + j) _ (get_prefix hx hp) (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, csfParams, ctxEnv, elemE]; exact elemE_addr C oc j (by omega)) ?_
    obtain ⟨oa, hoa, hI, hU, ⟨od, hod0, hodb⟩, hnpc, -, -, hmw, hmb⟩ := tmRep_mono hp hrep
    refine UD.specR_heapLoadI' (C := ctxH C H) csfMw _ (op + 2) _ hmw (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add16F C op) ?_
    rw [List.drop_eq_getElem_cons hjl, classSeeds]
    rcases hmm : cls[j].member with _ | t
    · simp only [optNatW] at hmw ⊢
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, hmm, optNatW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      simp only [bind_assoc]
      refine UD.specR_heapLoadI' (C := ctxH C H) csfOa _ (op + 3) _ hoa (by decide)
        (by simp +decide [sev, Env.get_cons]; exact cellA_add24F C op) ?_
      refine UD.specR_heapLoadI' (C := ctxH C H) csfI (vv csfOa) oa _ hI (by decide) (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
      refine UD.specR_heapLoadI' (C := ctxH C H) csfUs _ (oa + 1) _ hU (by decide)
        (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C oa) ?_
      refine UD.specR_heapLoadI' (C := ctxH C H) csfDs _ (oa + 2) _ hod0 (by decide)
        (by simp +decide [sev, Env.get_cons]; exact cellA_add16F C oa) ?_
      refine UD.specR_heapLoadI' (C := ctxH C H) csfNpc _ (oa + 3) _ hnpc.1 (by decide)
        (by simp +decide [sev, Env.get_cons]; exact cellA_add24F C oa) ?_
      refine specR_atEntry fun t0 ht0 => ?_
      have hdl := Big.blk_small0 (ctxOK_H hok H) ht0.sr hodb
      simp only [List.length_map] at hdl
      refine specR_callNIH (C := ctxH C H) csfSd fSdo sdoParams
        [vv csfI, vv csfUs, vv csfDs, vv csfNpc, vv csfMs, vv csfLv, vv csfNp, vv csfDh] (sdoBody C)
        [Enc.idxW cls[j].ind, Enc.idxW cls[j].lvls, cellA C od, BitVec.ofNat 64 cls[j].nPc, cellA C om,
          Enc.idxW ctx.lvls, BitVec.ofNat 64 ctx.nP, cellA C pdh] (by decide) rfl (by decide) hc.sdo
        ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons] <;> rfl,
          by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons, Env.get, csfParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, csfParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, csfParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, csfParams, ctxEnv], trivial⟩
        (PostSeed (ctxH C H)) (fun r w _ H' => ∃ o, w = cellA C o ∧ SeedRep C H' o r)
        (fun r w s' st ⟨H', o, hp', hw, h1, hsr⟩ => ⟨H', hp', ⟨o, hw, h1⟩, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu sdoParams _ rfl hlk)
          (sdo_spec ra C hok hc ctx holes names om hN hnl hM hnP pdh hdh cls[j].ind cls[j].lvls cls[j].ds od cls[j].nPc
            (by omega) hnpc.2 H hp hodb s))
        (fun sd w s1 H1 hp1 ⟨osd, hw1, hsd⟩ => ?_)
      subst hw1
      have hp1' : H <+: H1 := hp1
      obtain ⟨os2, hl2, hb2, hr2⟩ := pRep_mono hp1' (fun _ _ h => seedRep_mono hp1' h) hA
      refine specR_appendI hok hc.crest.app H1 csfAcc2 (vv csfAcc) (vv csfSd) (os2.map (cellA C)) (cellA C osd) pa hb2
        (by decide) (by simp +decide [sev, Env.get_cons, Env.get, csfParams, ctxEnv]) (by simp +decide [sev, Env.get_cons] <;> rfl)
        (fun H2 pa2 hp2 hb2' => ?_)
      have hA2 := pRep_snoc os2 hl2 (fun i hi ho => seedRep_mono hp2 (hr2 i hi ho)) (seedRep_mono hp2 hsd) hb2'
      refine specR_congr (m' := (classSeeds ctx holes (cls.drop (j + 1)) >>= fun r => pure ((acc ++ [sd]) ++ r)) >>=
        fun r => pure r) (by simp only [bind_assoc, pure_bind, bind_pure, List.append_assoc, List.singleton_append]) ?_
      unfold csfNext
      refine specR_callNIH (C := ctxH C H2) csfR fCsf csfParams
        [vv csfA, .op .add [vv csfJ, .const 1], vv csfAcc2, vv csfMs, vv csfLv, vv csfNp, vv csfDh] csfBody
        [cellA C oc, BitVec.ofNat 64 (j + 1), cellA C pa2, cellA C om, Enc.idxW ctx.lvls, BitVec.ofNat 64 ctx.nP,
          cellA C pdh] (by decide) rfl (by decide) hc.csf
        ⟨by simp +decide [sev, Env.get_cons, Env.get, csfParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, csfParams, ctxEnv]; exact e_succ j, by simp [sev, Env.get_cons],
          by simp +decide [sev, Env.get_cons, Env.get, csfParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, csfParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, csfParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, csfParams, ctxEnv],
          trivial⟩
        (PostSeeds (ctxH C H2)) (fun r w _ H' => ∃ o, w = cellA C o ∧ PRep C H' o (SeedRep C) r)
        (fun r w s' st ⟨H', o, hp', hw, hr, hsr⟩ => ⟨H', hp', ⟨o, hw, hr⟩, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu csfParams _ rfl hlk)
          (ih (j + 1) (acc ++ [sd]) pa2 H2 s1 (by omega) (by omega) ((hp.trans hp1').trans hp2) hA2))
        (fun r w s3 H3 hp3 ⟨o3, hw3, hr3⟩ => ?_)
      subst hw3
      exact specR_returnI _ _ (by simp [sev, Env.get_cons]; rfl) (fun t ht => ⟨H3, o3, (hp1'.trans hp2).trans hp3, rfl,
        hr3, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    · have ht62 := hmb t hmm
      have hnz : optNatW (some t) ≠ 0 := by
        simp only [optNatW]; intro e; have := congrArg BitVec.toNat e; simp at this; omega
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, hmm, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hnz)
        (fun h => absurd rfl h) (fun _ => ?_)
      simp only
      refine specR_congr (m' := (classSeeds ctx holes (cls.drop (j + 1)) >>= fun r => pure (acc ++ r)) >>=
        fun r => pure r) (by simp only [bind_pure]) ?_
      unfold csfNext
      refine specR_callNIH (C := ctxH C H) csfR fCsf csfParams
        [vv csfA, .op .add [vv csfJ, .const 1], vv csfAcc, vv csfMs, vv csfLv, vv csfNp, vv csfDh] csfBody
        [cellA C oc, BitVec.ofNat 64 (j + 1), cellA C pa, cellA C om, Enc.idxW ctx.lvls, BitVec.ofNat 64 ctx.nP,
          cellA C pdh] (by decide) rfl (by decide) hc.csf
        ⟨by simp +decide [sev, Env.get_cons, Env.get, csfParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, csfParams, ctxEnv]; exact e_succ j,
          by simp +decide [sev, Env.get_cons, Env.get, csfParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, csfParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, csfParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, csfParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, csfParams, ctxEnv],
          trivial⟩
        (PostSeeds (ctxH C H)) (fun r w _ H' => ∃ o, w = cellA C o ∧ PRep C H' o (SeedRep C) r)
        (fun r w s' st ⟨H', o, hp', hw, hr, hsr⟩ => ⟨H', hp', ⟨o, hw, hr⟩, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu csfParams _ rfl hlk)
          (ih (j + 1) acc pa H s (by omega) (by omega) hp hA))
        (fun r w s3 H3 hp3 ⟨o3, hw3, hr3⟩ => ?_)
      subst hw3
      exact specR_returnI _ _ (by simp [sev, Env.get_cons]; rfl) (fun t ht => ⟨H3, o3, hp3, rfl,
        hr3, sr_of_eq ht.sr rfl rfl rfl rfl⟩)


theorem sfl_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ sflLocals → (ctxEnv C ++ sflParams.zip vals).get x = none :=
  Knot.params_none C sflLocals sflParams vals (by decide) (by decide)

/-- The seed fuel's fold. -/
def seedFuelF (a : Nat) (d : EIdx) : AM Nat := do
  let w ← whnfWalkFuel d
  pure (max a w)

set_option maxHeartbeats 16000000 in
/-- **The seed's fuel** from parameter `i` on. -/
theorem sfl_spec (C : Ctx) (hok : CtxOK C) (hc : SDCodes C) (ds : List EIdx) (od : Nat) (H0 : List (BitVec 64))
    (hp0 : C.H <+: H0) (hD : BlkAt H0 od (ds.map Enc.idxW)) (hdl : ds.length < 2 ^ 58) :
    ∀ f i (acc : Nat) (H : List (BitVec 64)) (s : AState), ds.length - i = f → i ≤ ds.length → H0 <+: H →
      acc < 2 ^ 63 →
      SpecR (σ := σ) (Pre (ctxH C H) s (sflParams.zip [cellA C od, BitVec.ofNat 64 i, BitVec.ofNat 64 ds.length,
        BitVec.ofNat 64 acc])) sflBody s ((ds.drop i).foldlM seedFuelF acc) (PostNB (ctxH C H)) := by
  intro f
  induction f with
  | zero =>
    intro i acc H s hf hi hp hacc
    have hil : i = ds.length := by omega
    subst hil
    refine specR_prologue (postNB_locals _) (sfl_none _ _) ?_
    have hlw := ConPanqueque.T.Decl.nd_lt_iff ds.length ds.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, sflParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_length, List.foldlM_nil]
    exact specR_returnI _ (BitVec.ofNat 64 acc) (by simp +decide [sev, Env.get, sflParams, ctxEnv])
      (fun t ht => ⟨H, List.prefix_refl _, rfl, hacc, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro i acc H s hf hi hp hacc
    have hil : i < ds.length := by omega
    refine specR_prologue (postNB_locals _) (sfl_none _ _) ?_
    have hlw := ConPanqueque.T.Decl.nd_lt_iff i ds.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, sflParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL,
      hlw.mpr hil]) (fun _ => ?_) (fun h => absurd h (by decide))
    have hx := (blkAt_mono hD hp).2 i (by simp; omega)
    simp only [List.getElem_map] at hx
    refine UD.specR_heapLoadI' (C := ctxH C H) sflX _ (od + 1 + i) _ hx (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, sflParams, ctxEnv, elemE]; exact elemE_addr C od i (by omega)) ?_
    rw [List.drop_eq_getElem_cons hil, List.foldlM_cons]
    unfold seedFuelF
    simp only [bind_assoc, pure_bind]
    refine specR_callNIH (C := ctxH C H) sflW fWwf wwParams [vv sflX] wwBody [Enc.idxW ds[i]] (by decide) rfl (by decide)
      hc.nfr.cc.ww ⟨by simp +decide [sev, Env.get_cons], trivial⟩
      (PostNB (ctxH C H)) (fun r w _ _ => w = BitVec.ofNat 64 r ∧ r < 2 ^ 63)
      (fun r w s' st ⟨H', hp', hw, hr, hsr⟩ => ⟨H', hp', ⟨hw, hr⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu wwParams _ rfl hlk)
        (ww_spec C hok hc.nfr.cc ds[i] H (hp0.trans hp) s))
      (fun w ww s1 H1 hp1 ⟨hww, hw63⟩ => ?_)
    subst hww
    have hp1' : H <+: H1 := hp1
    have hcw := ConPanqueque.T.Decl.nd_lt_iff acc w (by omega) (by omega)
    by_cases hlt : acc < w
    · refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Env.get, sflParams, ctxEnv,
        Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hcw.mpr hlt]) (fun _ => ?_) (fun h => absurd h (by decide))
      rw [show max acc w = w by omega]
      refine specR_congr (m' := (ds.drop (i + 1)).foldlM seedFuelF w >>= fun r => pure r) (by simp only [bind_pure]; rfl) ?_
      refine specR_callNIH (C := ctxH C H1) sflR fSfl sflParams [vv sflD, .op .add [vv sflI, .const 1], vv sflN, vv sflW]
        sflBody [cellA C od, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 ds.length, BitVec.ofNat 64 w] (by decide) rfl
        (by decide) hc.sfl
        ⟨by simp +decide [sev, Env.get_cons, Env.get, sflParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, sflParams, ctxEnv]; exact e_succ i,
          by simp +decide [sev, Env.get_cons, Env.get, sflParams, ctxEnv], by simp +decide [sev, Env.get_cons], trivial⟩
        (PostNB (ctxH C H1)) (fun r w _ _ => w = BitVec.ofNat 64 r ∧ r < 2 ^ 63)
        (fun r w s' st ⟨H', hp', hw, hr, hsr⟩ => ⟨H', hp', ⟨hw, hr⟩, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu sflParams _ rfl hlk)
          (ih (i + 1) w H1 s1 (by omega) (by omega) (hp.trans hp1') hw63))
        (fun r wr s2 H2 hp2 ⟨hwr, hr⟩ => ?_)
      subst hwr
      exact specR_returnI _ _ (by simp [sev, Env.get_cons]) (fun t ht => ⟨H2, hp1'.trans hp2, rfl, hr,
        sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    · refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, sflParams, ctxEnv,
        Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hcw.not.mpr hlt]) (fun h => absurd rfl h) (fun _ => ?_)
      rw [show max acc w = acc by omega]
      refine specR_congr (m' := (ds.drop (i + 1)).foldlM seedFuelF acc >>= fun r => pure r) (by simp only [bind_pure]; rfl) ?_
      refine specR_callNIH (C := ctxH C H1) sflR fSfl sflParams [vv sflD, .op .add [vv sflI, .const 1], vv sflN, vv sflAcc]
        sflBody [cellA C od, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 ds.length, BitVec.ofNat 64 acc] (by decide) rfl
        (by decide) hc.sfl
        ⟨by simp +decide [sev, Env.get_cons, Env.get, sflParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, sflParams, ctxEnv]; exact e_succ i,
          by simp +decide [sev, Env.get_cons, Env.get, sflParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, sflParams, ctxEnv], trivial⟩
        (PostNB (ctxH C H1)) (fun r w _ _ => w = BitVec.ofNat 64 r ∧ r < 2 ^ 63)
        (fun r w s' st ⟨H', hp', hw, hr, hsr⟩ => ⟨H', hp', ⟨hw, hr⟩, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu sflParams _ rfl hlk)
          (ih (i + 1) acc H1 s1 (by omega) (by omega) (hp.trans hp1') hacc))
        (fun r wr s2 H2 hp2 ⟨hwr, hr⟩ => ?_)
      subst hwr
      exact specR_returnI _ _ (by simp [sev, Env.get_cons]) (fun t ht => ⟨H2, hp1'.trans hp2, rfl, hr,
        sr_of_eq ht.sr rfl rfl rfl rfl⟩)


/-- **`nestContKeyF`** at every fuel and good context. -/
theorem nck_all (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (ms : List MemberShape)
    (om : Nat) (ctx : NestCtx) (pp : Nat) (n : Nat) (C : Ctx) (hG : NGood σ mode C ms om ctx pp) :
    NCKSpec (σ := σ) mode C om ctx pp n :=
  nck_spec ra mode C ms om ctx pp hG n (ncn_spec ra mode C ms om ctx pp hG n (nfr_spec ra mode C ms om ctx pp hG n
    (fun C2 hG2 => ncg_spec ra mode C2 hG2.hok hG2.hs hG2.hk hG2.hac hG2.hc ms om ctx pp hG2.hE n
      (nfg_all ra mode ms om ctx pp n C2 hG2))))

theorem postKNS_lower {C : Ctx} {St : EStore} (hx : Ext C.St St) :
    ∀ a w s' (st : PState σ), PostKNS (ctxSt C St) a w s' st → PostKNS C a w s' st :=
  fun _ _ _ _ ⟨H', o, on, hp, hw, h1, h2, h3, hs⟩ => ⟨H', o, on, hp, hw, h1, h2, h3, sr_lower (C := ctxH C H') hs hx⟩

theorem nsf_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ nsfLocals → (ctxEnv C ++ nsfParams.zip vals).get x = none :=
  Knot.params_none C nsfLocals nsfParams vals (by decide) (by decide)

set_option maxHeartbeats 64000000 in
/-- **`nestSeeds`** from seed `k` on. -/
theorem nsf_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (C : Ctx)
    (ms : List MemberShape) (om : Nat) (ctx : NestCtx) (pp : Nat) (hG : NGood σ mode C ms om ctx pp) (hc : SDCodes C)
    (pg : Nat) (hpg : BlkAt C.H pg ([] : List (BitVec 64))) (sds : List (NestKey × Nat)) (osd : Nat)
    (H0 : List (BitVec 64)) (hp0 : C.H <+: H0) (hS : PRep C H0 osd (SeedRep C) sds) (hsl : sds.length < 2 ^ 58) :
    ∀ f k (ns : NestState) (ons : Nat) (H : List (BitVec 64)) (s : AState), sds.length - k = f → k ≤ sds.length →
      H0 <+: H → NSRep C H ons ns →
      SpecR (σ := σ) (Pre (ctxH C H) s (nsfParams.zip [cellA C osd, BitVec.ofNat 64 k, cellA C ons, cellA C pg,
        cellA C om, BitVec.ofNat 64 ctx.nP, Enc.idxW ctx.lvls, cellA C pp, Enc.idxW ctx.sort, boolW ctx.bound])) nsfBody s
        (nestSeeds mode C.fe ctx (sds.drop k) ns) (PostNS (ctxH C H)) := by
  have hok := hG.hok
  have hE := hG.hE
  obtain ⟨os, hol, hob, hor⟩ := hS
  intro f
  induction f with
  | zero =>
    intro k ns ons H s hf hk hp hns
    have hkl : k = sds.length := by omega
    subst hkl
    refine specR_prologue (postNS_locals _) (nsf_none _ _) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) nsfL (vv nsfA) osd _
      (show H[osd]? = some (BitVec.ofNat 64 sds.length) by simpa [hol] using get_prefix hob.1 hp) (by decide) (by simp +decide [sev, Env.get_cons, Env.get, nsfParams, ctxEnv] <;> rfl) ?_
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, nsfParams, ctxEnv,
        Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_length, nestSeeds]
    exact specR_returnI _ (cellA C ons) (by simp +decide [sev, Env.get_cons, Env.get, nsfParams, ctxEnv]) (fun t ht => ⟨H, ons, List.prefix_refl _, rfl, hns,
      sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro k ns ons H s hf hk hp hns
    have hkl : k < sds.length := by omega
    have hpH : C.H <+: H := hp0.trans hp
    refine specR_prologue (postNS_locals _) (nsf_none _ _) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) nsfL (vv nsfA) osd _
      (show H[osd]? = some (BitVec.ofNat 64 sds.length) by simpa [hol] using get_prefix hob.1 hp) (by decide) (by simp +decide [sev, Env.get_cons, Env.get, nsfParams, ctxEnv] <;> rfl) ?_
    have hlw := ConPanqueque.T.Decl.nd_lt_iff k sds.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp only [sev, sev_vv, Env.get_cons]; simp +decide [Env.get, nsfParams, ctxEnv,
        Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hkl]) (fun _ => ?_) (fun h => absurd h (by decide))
    have hx := hob.2 k (by simp; omega)
    simp only [List.getElem_map] at hx
    refine UD.specR_heapLoadI' (C := ctxH C H) nsfSp _ (osd + 1 + k) _ (get_prefix hx hp) (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, nsfParams, ctxEnv, elemE]; exact elemE_addr C osd k (by omega)) ?_
    obtain ⟨⟨ok, hok0, hkr⟩, hnpc⟩ := hor k hkl (by omega)
    obtain ⟨hc0, hl0, od, hd0, hdb⟩ := nkRep_mono hp hkr
    rw [List.drop_eq_getElem_cons hkl]
    generalize hsk : sds[k] = sd at hc0 hl0 hdb hnpc
    obtain ⟨key, nPc⟩ := sd
    simp only at hc0 hl0 hdb hnpc
    rw [nestSeeds]
    refine UD.specR_heapLoadI' (C := ctxH C H) nsfKr (vv nsfSp) _ _ (get_prefix hok0 hp) (by decide)
      (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) nsfNpc _ _ _ (get_prefix hnpc.1 hp) (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C os[k]) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) nsfCi (vv nsfKr) ok _ hc0 (by decide) (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) nsfUs _ (ok + 1) _ hl0 (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C ok) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) nsfDs _ (ok + 2) _ hd0 (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add16F C ok) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) nsfDl (vv nsfDs) od _
      (show H[od]? = some (BitVec.ofNat 64 key.ds.length) by simpa using hdb.1) (by decide)
      (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
    refine specR_atEntry fun t0 ht0 => ?_
    have hdl58 := Big.blk_small0 (ctxOK_H hok H) ht0.sr hdb
    simp only [List.length_map] at hdl58
    refine specR_congr (m' := (key.ds.drop 0).foldlM seedFuelF fuelSlack >>= fun f =>
      nestInstType mode C.fe ctx (ctx.hiAt 0) key >>= fun r =>
      nestContKey mode C.fe ctx f [] 0 key.cname key.lvls key.ds nPc r.2 ns >>= fun r2 =>
      nestSeeds mode C.fe ctx (sds.drop (k + 1)) r2.2) (by simp only [List.drop_zero]; rfl) ?_
    refine specR_callNIH (C := ctxH C H) nsfF fSfl sflParams [vv nsfDs, .const 0, vv nsfDl, .const 1024] sflBody
      [cellA C od, BitVec.ofNat 64 0, BitVec.ofNat 64 key.ds.length, BitVec.ofNat 64 1024] (by decide) rfl (by decide)
      hc.sfl ⟨by simp +decide [sev, Env.get_cons] <;> rfl, rfl, by simp +decide [sev, Env.get_cons], rfl, trivial⟩
      (PostNB (ctxH C H)) (fun r w _ _ => w = BitVec.ofNat 64 r ∧ r < 2 ^ 63)
      (fun r w s' st ⟨H', hp', hw, hr, hsr⟩ => ⟨H', hp', ⟨hw, hr⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu sflParams _ rfl hlk)
        (sfl_spec C hok hc key.ds od H hpH hdb (by omega) _ 0 fuelSlack H s rfl (by omega) (List.prefix_refl _)
          (by decide)))
      (fun fu wf s1 H1 hp1 ⟨hwf, hfu⟩ => ?_)
    subst hwf
    have hp1' : H <+: H1 := hp1
    refine UD.specR_heapLoadI' (C := ctxH C H1) nsfLm (vv nsfMs) om _ (get_prefix hE.hM.1 (hpH.trans hp1')) (by decide) (by simp +decide [sev, Env.get_cons, Env.get, nsfParams, ctxEnv] <;> rfl) ?_
    refine specR_assignI nsfHi0 _ (BitVec.ofNat 64 (ctx.hiAt 0)) (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, nsfParams, ctxEnv, NestCtx.hiAt, hE.hN]; rw [BitVec.ofNat_add_ofNat]) ?_
    have hhi0 : ctx.hiAt 0 < 2 ^ 58 := by simp only [NestCtx.hiAt, hE.hN, List.length_map]; have := hE.hml; have := hE.hnP; omega
    refine specR_callNIH (C := ctxH C H1) nsfNi fNestInstType nitParams
      [vv nsfCi, vv nsfUs, vv nsfDs, vv nsfDl, vv nsfMs, vv nsfNp, vv nsfHi0, vv nsfSrt] (nitBody C)
      [Enc.idxW key.cname, Enc.idxW key.lvls, cellA C od, BitVec.ofNat 64 key.ds.length, cellA C om,
        BitVec.ofNat 64 ctx.nP, BitVec.ofNat 64 (ctx.hiAt 0), Enc.idxW ctx.sort] (by decide) rfl (by decide)
      hc.nfr.nit.self
      ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons] <;> rfl,
        by simp +decide [sev, Env.get_cons], (by simp +decide [sev, Env.get_cons, Env.get, nsfParams, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nsfParams, ctxEnv]), by simp +decide [sev, Env.get_cons], (by simp +decide [sev, Env.get_cons, Env.get, nsfParams, ctxEnv]), trivial⟩
      (PostNIT (ctxH C H1)) (fun a w _ H' => ∃ o, w = cellA C o ∧ H'[o + 1]? = some (Enc.idxW a.2))
      (fun a w s' st ⟨H', o, hp', hw, _, h2, _, hsr⟩ => ⟨H', hp', ⟨o, hw, h2⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu nitParams _ rfl hlk) (by
        obtain ⟨lsrt, hSd⟩ := hE.hSd
        exact nit_spec (σ := σ) mode ra C hok hG.hc.nit (hG.heq C rfl hok) ctx ms om hE.hM (by have := hE.hml; omega)
          hE.hN (by have := hE.hnP; omega) (ctx.hiAt 0) (by omega) lsrt hSd key od H1 (hpH.trans hp1')
          (blkAt_mono hdb hp1') s1))
      (fun nic wn s2 H2 hp2 ⟨oni, hwn, hn1⟩ => ?_)
    subst hwn
    have hp2' : H1 <+: H2 := hp2
    have hpH2 : H <+: H2 := hp1'.trans hp2'
    refine UD.specR_heapLoadI' (C := ctxH C H2) nsfCty _ (oni + 1) _ hn1 (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C oni) ?_
    refine specR_assignI lDh (vv nsfUs) (Enc.idxW key.lvls) (by decide) (by simp +decide [sev, Env.get_cons]) ?_
    refine specR_assignI lFl (vv lFls) C.FLs (by decide) (by simp +decide [Env.get_cons, Env.get, nsfParams, ctxEnv] <;> rfl) ?_
    refine specR_lsviewPI key.lvls (by simp +decide) (by simp +decide <;> rfl)
      (by simp +decide [Env.get_cons, Env.get, nsfParams, ctxEnv] <;> rfl) ⟨by decide, by decide, by decide, by decide, by decide⟩
      (fun v0 P0 hv0 _ _ => ?_)
    refine specR_atEntry fun t2 ht2 => ?_
    obtain ⟨vsU, hus⟩ := Option.isSome_iff_exists.mp (denoteLs_total' (sr_lswf ht2.sr) (by rw [hv0]; rfl))
    have hx2 : Ext C.St s2.store := ht2.sr.floor
    have hfw := ConPanqueque.T.Decl.nd_lt_iff fu (2 ^ 58) (by omega) (by omega)
    by_cases hf58 : fu < 2 ^ 58
    swap
    · exact specR_ifI _ 1 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;> (rw [Nat.mod_eq_of_lt (by omega)]; try omega)) (fun _ => specR_hangI) (fun h => absurd h (by decide))
    refine specR_ifI _ 0 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;> (rw [Nat.mod_eq_of_lt (by omega)]; try omega)) (fun h => absurd rfl h) (fun _ => ?_)
    have hnpc63 := hnpc.2
    by_cases hnp56 : nPc < 2 ^ 56
    swap
    · exact specR_ifI _ 1 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;> (rw [Nat.mod_eq_of_lt (by omega)]; try omega)) (fun _ => specR_hangI) (fun h => absurd h (by decide))
    refine specR_ifI _ 0 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;> (rw [Nat.mod_eq_of_lt (by omega)]; try omega)) (fun h => absurd rfl h) (fun _ => ?_)
    by_cases hdl56 : key.ds.length < 2 ^ 56
    swap
    · exact specR_ifI _ 1 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;> (rw [Nat.mod_eq_of_lt (by omega)]; try omega)) (fun _ => specR_hangI) (fun h => absurd h (by decide))
    refine specR_ifI _ 0 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;> (rw [Nat.mod_eq_of_lt (by omega)]; try omega)) (fun h => absurd rfl h) (fun _ => ?_)
    obtain ⟨nI, cty⟩ := nic
    simp only at hn1 ⊢
    have hG2 : NGood σ mode (ctxSt (ctxH C H2) s2.store) ms om ctx pp :=
      nGood_St (nGood_H hG H2 (hpH.trans hpH2)) s2.store hx2
    refine specR_callNIH (C := ctxH C H2) nsfQ fNck nckParams
      [vv nsfF, .const 0, vv nsfCi, vv nsfUs, vv nsfDs, vv nsfNpc, vv nsfCty, vv nsfPg, vv nsfNs, vv nsfMs, vv nsfNp,
        vv nsfLv, vv nsfPp, vv nsfSrt, vv nsfBd] (nckBody C)
      ([BitVec.ofNat 64 fu, BitVec.ofNat 64 0, Enc.idxW key.cname, Enc.idxW key.lvls, cellA C od, BitVec.ofNat 64 nPc,
        Enc.idxW cty, cellA C pg, cellA C ons] ++ cxW C om ctx pp) (by decide) rfl (by decide) hG.hc.nck
      ⟨by simp +decide [sev, Env.get_cons], rfl, by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons],
        by simp +decide [sev, Env.get_cons] <;> rfl, by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons],
        (by simp +decide [sev, Env.get_cons, Env.get, nsfParams, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nsfParams, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nsfParams, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nsfParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nsfParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nsfParams, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nsfParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nsfParams, cxW, ctxEnv]), trivial⟩
      (PostKNS (ctxH C H2)) (fun r w _ H' => ∃ o on, w = cellA C o ∧ H'[o + 1]? = some (cellA C on) ∧ NSRep C H' on r.2)
      (fun r w s' st ⟨H', o, on, hp', hw, _, h2, h3, hsr⟩ => ⟨H', hp', ⟨o, on, hw, h2, h3⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu nckParams _ rfl hlk)
        (specR_preRaise (C := ctxH C H2)
          (nck_all ra mode ms om ctx pp fu _ hG2 [] pg ns ons 0 key.cname key.lvls key.ds od nPc cty H2 s2
            (List.prefix_refl _) ⟨vsU, hus⟩
            ⟨⟨[], rfl, by simpa using blkAt_mono hpg (hpH.trans hpH2), fun i hi => by simp at hi⟩, by simp,
              fun k hk => by simp at hk⟩
            (nsRep_mono hpH2 hns) (blkAt_mono hdb hpH2) hdl56 hnp56 (by omega) hf58)
          (fun a w s' t hx h => postKNS_lower (C := ctxH C H2) hx a w s' t h)))
      (fun r wq s3 H3 hp3 ⟨oq, on3, hwq, hq1, hns3⟩ => ?_)
    subst hwq
    have hp3' : H2 <+: H3 := hp3
    refine UD.specR_heapLoadI' (C := ctxH C H3) nsfNs2 _ (oq + 1) _ hq1 (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C oq) ?_
    refine specR_congr (m' := nestSeeds mode C.fe ctx (sds.drop (k + 1)) r.2 >>= fun r => pure r)
      (by simp only [bind_pure]) ?_
    refine specR_callNIH (C := ctxH C H3) nsfR fNsf nsfParams
      [vv nsfA, .op .add [vv nsfK, .const 1], vv nsfNs2, vv nsfPg, vv nsfMs, vv nsfNp, vv nsfLv, vv nsfPp, vv nsfSrt, vv nsfBd]
      nsfBody [cellA C osd, BitVec.ofNat 64 (k + 1), cellA C on3, cellA C pg, cellA C om, BitVec.ofNat 64 ctx.nP,
        Enc.idxW ctx.lvls, cellA C pp, Enc.idxW ctx.sort, boolW ctx.bound] (by decide) rfl (by decide) hc.nsf
      ⟨(by simp +decide [sev, Env.get_cons, Env.get, nsfParams, ctxEnv]), by simp +decide [sev, Env.get_cons, Env.get, nsfParams, ctxEnv]; exact e_succ k,
        by simp +decide [sev, Env.get_cons] <;> rfl, (by simp +decide [sev, Env.get_cons, Env.get, nsfParams, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nsfParams, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nsfParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nsfParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nsfParams, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nsfParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nsfParams, ctxEnv]), trivial⟩
      (PostNS (ctxH C H3)) (fun r w _ H' => ∃ o, w = cellA C o ∧ NSRep C H' o r)
      (fun r w s' st ⟨H', o, hp', hw, hr, hsr⟩ => ⟨H', hp', ⟨o, hw, hr⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu nsfParams _ rfl hlk)
        (ih (k + 1) r.2 on3 H3 s3 (by omega) (by omega) ((hp.trans hpH2).trans hp3') hns3))
      (fun r4 w s4 H4 hp4 ⟨o4, hw4, hr4⟩ => ?_)
    subst hw4
    exact specR_returnI _ (cellA C o4) (by simp [sev, Env.get_cons])
      (fun t ht => ⟨H4, o4, (hpH2.trans hp3').trans hp4, rfl, hr4, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Ind
