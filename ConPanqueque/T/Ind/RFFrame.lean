import ConPanqueque.T.Ind.NestGroup
import ConPanqueque.T.Ind.NestCtorNf

/-!
# `replaceFVars` at a frame stack's hole image (`nestCtorNf`'s readback under container frames)

The root readback (`RFHole`) generalised to the stack prefix of length `n` (`FvMap.holeImg ctx prog n`): a member
hole `nP + m` reads back as `T_m.{lvls} params`, a frame hole `hiAt 0 + k` (`k < n`) as its container applied to
the frame's parameters, themselves read back under the prefix of length `k` (`fhi`, through `rfm`); any other variable
as itself.  The frames are a `PRep … HoleRep` block `pg`.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

def rffM := ofString "rff_m"
def rffP := ofString "rff_p"
def rffB := ofString "rff_b"
def rffK := ofString "rff_k"
def rffX := ofString "rff_x"
def rffA1 := ofString "rff_a1"
def rffA2 := ofString "rff_a2"
def rffA3 := ofString "rff_a3"
def rffQ := ofString "rff_q"
def rffY := ofString "rff_y"
def rffZ := ofString "rff_z"
def rffV := ofString "rff_v"
def rffM1 := ofString "rff_m1"
def rffM2 := ofString "rff_m2"
def rffM3 := ofString "rff_m3"
def rffW := ofString "rff_w"
def rffR := ofString "rff_r"
def fRff := ofString "replaceFVarsFrameImg"

def rffMs := ofString "rff_ms"
def rffNP := ofString "rff_np"
def rffUs := ofString "rff_us"
def rffT := ofString "rff_t"
def rffL := ofString "rff_l"
def rffPm := ofString "rff_pm"
def rffQc := ofString "rff_qc"
def rffNm := ofString "rff_nm"
def rffHd := ofString "rff_hd"
def rffL2 := ofString "rff_l2"
def rffAp := ofString "rff_ap"
def rffPg := ofString "rff_pg"
def rffN := ofString "rff_n"
def rffU := ofString "rff_u"
def fFhi := ofString "frameHoleImg"

def rffParams : List MlS := [pFu, pH, rffM, rffMs, rffNP, rffUs, rffP, rffPg, rffN]
def rffLocals : List MlS := gaaLocals ++ [rffB, rffK, rffX, rffA1, rffA2, rffA3, rffQ, rffY, rffZ, rffV, rffM1, rffM2,
  rffM3, rffW, rffR, rffT, rffL, rffPm, rffQc, rffNm, rffHd, rffL2, rffAp, rffU]

/-- Return the pair `[r, memo]`. -/
def rffRet (C : Ctx) (r m : MlS) : ProgHOL 64 := alloc2 C rffR (vv r) (vv m) (.return (vv rffR))

/-- One child walked: `Q := rfv(child, memo)`, then its result in `y` and the memo in `m'`. -/
def rffCall (x child memo y m' : MlS) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.call (some (some (.local, x), none)) fRff [.op .sub [vv pFu, .const 1], vv child, vv memo, vv rffMs, vv rffNP, vv rffUs, vv rffP,
    vv rffPg, vv rffN])
  (.seq (.assign .local y (.load .one (vv x)))
  (.seq (.assign .local m' (.load .one (.op .add [vv x, .const 8]))) rest))

/-- Memoise `h ↦ w` over the memo in `m`, and return. -/
def rffSet (C : Ctx) (m : MlS) : ProgHOL 64 :=
  alloc3 C rffM3 (vv pH) (vv rffW) (vv m) (rffRet C rffW rffM3)

def rffBin (C : Ctx) (f : MlS) : ProgHOL 64 :=
  rffCall rffQ rffA1 rffM rffY rffM1 (rffCall rffQ rffA2 rffM1 rffZ rffM2
    (.seq (.call (some (some (.local, rffW), none)) f [vv rffY, vv rffZ]) (rffSet C rffM2)))

def rffLet (C : Ctx) : ProgHOL 64 :=
  rffCall rffQ rffA1 rffM rffY rffM1 (rffCall rffQ rffA2 rffM1 rffZ rffM2 (rffCall rffQ rffA3 rffM2 rffV rffM3
    (.seq (.call (some (some (.local, rffW), none)) fInternLet [vv rffY, vv rffZ, vv rffV])
      (alloc3 C rffM2 (vv pH) (vv rffW) (vv rffM3) (rffRet C rffW rffM2)))))

def rffProj (C : Ctx) : ProgHOL 64 :=
  .ite (.cmp .notLower (vv rffB) (.const (BitVec.ofNat 64 (2 ^ 63)))) hang
  (rffCall rffQ rffA2 rffM rffY rffM1
    (.seq (.call (some (some (.local, rffW), none)) fInternProj [vv rffA1, vv rffY, vv rffB]) (rffSet C rffM1)))

/-- Past the member holes: the frame hole `hiAt 0 + u` for `u < n` reads back through `fhi`, any other variable
itself. -/
def rffFrame (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local rffU (.op .sub [vv rffT, vv rffL]))
  (.ite (.cmp .lower (vv rffU) (vv rffN))
    (.seq (.call (some (some (.local, rffAp), none)) fFhi [vv rffU, vv rffMs, vv rffNP, vv rffUs, vv rffP, vv rffPg])
      (rffRet C rffAp rffM))
    (rffRet C pH rffM))

/-- The fvar arm: a hole `nP + m` is `T_m.{lvls} params`, any other variable itself. -/
def rffFvarIdx (C : Ctx) : ProgHOL 64 :=
  .ite (.cmp .lower (vv rffB) (vv rffNP)) (rffRet C pH rffM)
  (.seq (.assign .local rffT (.op .sub [vv rffB, vv rffNP]))
  (.seq (.assign .local rffL (.load .one (vv rffMs)))
  (.ite (.cmp .lower (vv rffT) (vv rffL))
    (.seq (.assign .local rffPm (.load .one (.op .add [.op .add [vv rffMs, .const 8], .shift .lsl (vv rffT) (.const 3)])))
    (.seq (.assign .local rffQc (.load .one (vv rffPm)))
    (.seq (.assign .local rffNm (.load .one (vv rffQc)))
    (.seq (.call (some (some (.local, rffHd), none)) fInternConst [vv rffNm, vv rffUs])
    (.seq (.assign .local rffL2 (.load .one (vv rffP)))
    (.seq (.call (some (some (.local, rffAp), none)) ExK.fMka [vv rffHd, vv rffP, .const 0, vv rffL2])
      (rffRet C rffAp rffM)))))))
    (rffFrame C))))

def rffFvar (C : Ctx) : ProgHOL 64 :=
  .ite (.cmp .equal (vv lRn) (.const 1)) (.seq (.assign .local rffB (.const 0)) (rffFvarIdx C))
    (.ite (.cmp .equal (vv lRn) (.const 2))
      (.seq (.assign .local rffB (.load .one (.op .add [vv lRp, .const 8]))) (rffFvarIdx C))
      (rffRet C pH rffM))

/-- A compound node: the view's children loaded, then the memo, then the arm. -/
def rffNode (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local rffA1 (.load .one (vv lRp)))
  (.seq (.assign .local rffA2 (.load .one (.op .add [vv lRp, .const 8])))
  (.ite (.cmp .equal (vv lDg) (.const 7)) (.seq (.assign .local rffA3 (.load .one (.op .add [vv lRp, .const 16])))
      (rffMemo C (rffLet C)))
  (.ite (.cmp .equal (vv lDg) (.const 9))
    (.ite (.cmp .equal (vv lRn) (.const 2)) (.seq (.assign .local rffB (.const 0)) (rffMemo C (rffProj C)))
      (.ite (.cmp .equal (vv lRn) (.const 3))
        (.seq (.assign .local rffB (.load .one (.op .add [vv lRp, .const 16]))) (rffMemo C (rffProj C))) hang))
  (rffMemo C (.ite (.cmp .equal (vv lDg) (.const 4)) (rffBin C fInternApp)
    (.ite (.cmp .equal (vv lDg) (.const 5)) (rffBin C fInternLam) (rffBin C fInternForallE)))))))
where
  rffMemo (C : Ctx) (arm : ProgHOL 64) : ProgHOL 64 :=
    .seq (.call (some (some (.local, rffX), none)) fMemoFind [vv rffM, vv pH])
    (.ite (.cmp .equal (vv rffX) (.const 0)) arm
      (.seq (.assign .local rffX (.op .sub [vv rffX, .const 1])) (rffRet C rffX rffM)))

def rffBody (C : Ctx) : ProgHOL 64 := prologue rffLocals
  (.ite (.cmp .equal (vv pFu) (.const 0)) hang
  (.seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv pH)) (.seq eViewP
  (.ite (.cmp .equal (vv lDg) (.const 1)) (rffFvar C)
  (.ite (.cmp .lower (vv lDg) (.const 4)) (rffRet C pH rffM)
  (.ite (.cmp .equal (vv lDg) (.const 8)) (rffRet C pH rffM) (rffNode C))))))))

def rfxE := ofString "rfx_e"
def rfxMs := ofString "rfx_ms"
def rfxNP := ofString "rfx_np"
def rfxUs := ofString "rfx_us"
def rfxP := ofString "rfx_p"
def rfxQ := ofString "rfx_q"
def rfxR := ofString "rfx_r"
def fRffTop := ofString "replaceFVarsFrame"

def rfxPg := ofString "rfx_pg"
def rfxN := ofString "rfx_n"

def rfxParams : List MlS := [rfxE, rfxMs, rfxNP, rfxUs, rfxP, rfxPg, rfxN]
def rfxLocals : List MlS := [rfxQ, rfxR]

def rfxBody : ProgHOL 64 := prologue rfxLocals
  (.seq (.call (some (some (.local, rfxQ), none)) fRff
      [.const (BitVec.ofNat 64 coreWalkFuel), vv rfxE, .const 0, vv rfxMs, vv rfxNP, vv rfxUs, vv rfxP, vv rfxPg,
        vv rfxN])
  (.seq (.assign .local rfxR (.load .one (vv rfxQ))) (.return (vv rfxR))))

def rfmA := ofString "rfm_a"
def rfmJ := ofString "rfm_j"
def rfmAcc := ofString "rfm_acc"
def rfmMs := ofString "rfm_ms"
def rfmNP := ofString "rfm_np"
def rfmUs := ofString "rfm_us"
def rfmP := ofString "rfm_p"
def rfmL := ofString "rfm_l"
def rfmX := ofString "rfm_x"
def rfmY := ofString "rfm_y"
def rfmAcc2 := ofString "rfm_acc2"
def rfmR := ofString "rfm_r"
def fRffMap := ofString "replaceFVarsFrameMap"

def rfmPg := ofString "rfm_pg"
def rfmN := ofString "rfm_n"

def rfmParams : List MlS := [rfmA, rfmJ, rfmAcc, rfmMs, rfmNP, rfmUs, rfmP, rfmPg, rfmN]
def rfmLocals : List MlS := [rfmL, rfmX, rfmY, rfmAcc2, rfmR]

def rfmBody : ProgHOL 64 := prologue rfmLocals
  (.seq (.assign .local rfmL (.load .one (vv rfmA)))
  (.ite (.cmp .lower (vv rfmJ) (vv rfmL))
    (.seq (.assign .local rfmX (.load .one (.op .add [.op .add [vv rfmA, .const 8], .shift .lsl (vv rfmJ) (.const 3)])))
    (.seq (.call (some (some (.local, rfmY), none)) fRffTop [vv rfmX, vv rfmMs, vv rfmNP, vv rfmUs, vv rfmP, vv rfmPg, vv rfmN])
    (.seq (.call (some (some (.local, rfmAcc2), none)) ExPre.fAppend [vv rfmAcc, vv rfmY])
    (.seq (.call (some (some (.local, rfmR), none)) fRffMap
        [vv rfmA, .op .add [vv rfmJ, .const 1], vv rfmAcc2, vv rfmMs, vv rfmNP, vv rfmUs, vv rfmP, vv rfmPg, vv rfmN])
      (.return (vv rfmR))))))
    (.return (vv rfmAcc))))

def nnffNm := ofString "nnff_nm"
def nnffUs := ofString "nnff_us"
def nnffDs := ofString "nnff_ds"
def nnffCl := ofString "nnff_cl"
def nnffMs := ofString "nnff_ms"
def nnffNP := ofString "nnff_np"
def nnffP := ofString "nnff_p"
def nnffA0 := ofString "nnff_a0"
def nnffD2 := ofString "nnff_d2"
def nnffT := ofString "nnff_t"
def nnffR := ofString "nnff_r"
def fNnff := ofString "nestCtorNfF"

def nnffPg := ofString "nnff_pg"
def nnffN := ofString "nnff_n"

def nnffLv := ofString "nnff_lv"

def nnffParams : List MlS := [nnffNm, nnffUs, nnffDs, nnffCl, nnffMs, nnffNP, nnffP, nnffPg, nnffN, nnffLv]
def nnffLocals : List MlS := [nnffA0, nnffD2, nnffT, nnffR]

def nnffBody (C : Ctx) : ProgHOL 64 := prologue nnffLocals
  (alloc1 C nnffA0 (.const 0)
  (.seq (.call (some (some (.local, nnffD2), none)) fRffMap
      [vv nnffDs, .const 0, vv nnffA0, vv nnffMs, vv nnffNP, vv nnffLv, vv nnffP, vv nnffPg, vv nnffN])
  (.seq (.call (some (some (.local, nnffT), none)) fRffTop [vv nnffCl, vv nnffMs, vv nnffNP, vv nnffLv, vv nnffP, vv nnffPg,
      vv nnffN])
    (alloc4 C nnffR (vv nnffNm) (vv nnffUs) (vv nnffD2) (vv nnffT) (.return (vv nnffR))))))

def fimK := ofString "fim_k"
def fimMs := ofString "fim_ms"
def fimNP := ofString "fim_np"
def fimUs := ofString "fim_us"
def fimP := ofString "fim_p"
def fimPg := ofString "fim_pg"
def fimO := ofString "fim_o"
def fimCn := ofString "fim_cn"
def fimLv := ofString "fim_lv"
def fimDs := ofString "fim_ds"
def fimA0 := ofString "fim_a0"
def fimD2 := ofString "fim_d2"
def fimHd := ofString "fim_hd"
def fimLn := ofString "fim_ln"
def fimR := ofString "fim_r"

def fimParams : List MlS := [fimK, fimMs, fimNP, fimUs, fimP, fimPg]
def fimLocals : List MlS := [fimO, fimCn, fimLv, fimDs, fimA0, fimD2, fimHd, fimLn, fimR]

/-- Frame `k`'s hole read back: its container applied to its parameters, each read back under the prefix `k`. -/
def fimBody (C : Ctx) : ProgHOL 64 := prologue fimLocals
  (.seq (.assign .local fimO (.load .one (.op .add [.op .add [vv fimPg, .const 8], .shift .lsl (vv fimK) (.const 3)])))
  (.seq (.assign .local fimCn (.load .one (vv fimO)))
  (.seq (.assign .local fimLv (.load .one (.op .add [vv fimO, .const 8])))
  (.seq (.assign .local fimDs (.load .one (.op .add [vv fimO, .const 16])))
  (alloc1 C fimA0 (.const 0)
  (.seq (.call (some (some (.local, fimD2), none)) fRffMap
      [vv fimDs, .const 0, vv fimA0, vv fimMs, vv fimNP, vv fimUs, vv fimP, vv fimPg, vv fimK])
  (.seq (.call (some (some (.local, fimHd), none)) fInternConst [vv fimCn, vv fimLv])
  (.seq (.assign .local fimLn (.load .one (vv fimD2)))
  (.seq (.call (some (some (.local, fimR), none)) ExK.fMka [vv fimHd, vv fimD2, .const 0, vv fimLn])
    (.return (vv fimR)))))))))))

/-- The code `replaceFVarsCanon` runs. -/
structure RFFCodes (C : Ctx) : Prop where
  self : C.code.lookup fRff = some (rffParams.map (fun p => (p, ShapeHOL.one)), rffBody C, .one)
  mf : C.code.lookup fMemoFind = some (mmfParams.map (fun p => (p, ShapeHOL.one)), mmfBody, .one)
  app : C.code.lookup fInternApp = some ([(lEf, .one), (lEa, .one)], internAppBody, .one)
  lam : C.code.lookup fInternLam = some ([(lEf, .one), (lEa, .one)], bin2Body lamDataE 14, .one)
  fa : C.code.lookup fInternForallE = some ([(lEf, .one), (lEa, .one)], bin2Body forDataE 15, .one)
  lt : C.code.lookup fInternLet = some ([(lEty, .one), (lEvl, .one), (lEbd, .one)], letBody, .one)
  ic : C.code.lookup fInternConst = some ([(lEn, .one), (lEus, .one)], constBody, .one)
  mka : C.code.lookup ExK.fMka = some ([(ExK.pF, .one), (ExK.pP, .one), (ExK.pI, .one), (ExK.pN, .one)], ExK.mkaBody, .one)
  pj : C.code.lookup fInternProj = some ([(lEp, .one), (lEe, .one), (lIw, .one)], projBody, .one)
  rfx : C.code.lookup fRffTop = some (rfxParams.map (fun p => (p, ShapeHOL.one)), rfxBody, .one)
  apd : C.code.lookup ExPre.fAppend = some (ExPre.appParams.map (fun p => (p, ShapeHOL.one)), ExPre.appBody C, .one)
  rm : C.code.lookup fRffMap = some (rfmParams.map (fun p => (p, ShapeHOL.one)), rfmBody, .one)
  fim : C.code.lookup fFhi = some (fimParams.map (fun p => (p, ShapeHOL.one)), fimBody C, .one)

section
variable {σ : Type}

theorem rff_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ rffLocals → (ctxEnv C ++ rffParams.zip vals).get x = none :=
  Knot.params_none C rffLocals rffParams vals (by decide) (by decide)

/-- The walk's answer: a pair `[r, memo]`, the memo represented. -/
def PostRFF (C : Ctx) (r : EIdx × Std.HashMap EIdx EIdx) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H' op mw', C.H <+: H' ∧ w = cellA C op ∧ H'[op]? = some (Enc.idxW r.1) ∧ H'[op + 1]? = some mw' ∧
    MemoRep C.HB H' mw' r.2 ∧ SR (ctxH C H') s' st

theorem postRFF_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostRFF C a w s' st → PostRFF C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', op, mw', hp, hw, h1, h2, h3, hs⟩ => ⟨H', op, mw', hp, hw, h1, h2, h3, sr_of_eq hs rfl rfl rfl rfl⟩

/-- Frame `k`'s hole read back: its container applied to its parameters read back under the prefix `k`. -/
def frameImgE (ctx : NestCtx) (prog : List NestHole) (k : Nat) : AM EIdx := do
  let h := prog.getD k default
  let ds ← h.key.ds.mapM fun x => replaceFVars (FvMap.holeImg ctx prog k) x
  let hd ← internConstE h.key.cname h.key.lvls
  mkAppN hd ds

/-- The hole image under the prefix `n`: a frame hole below `hiAt n` is its frame's image, anything else the root's. -/
theorem nestHoleImg_split (ctx : NestCtx) (prog : List NestHole) : ∀ n i, nestHoleImg ctx prog n i =
    if ctx.hiAt 0 ≤ i ∧ i < ctx.hiAt n then frameImgE ctx prog (i - ctx.hiAt 0) >>= fun r => pure (some r)
    else nestHoleImg ctx prog 0 i := by
  intro n
  induction n with
  | zero => intro i; rw [if_neg (by omega)]
  | succ n ih =>
    intro i
    conv_lhs => rw [nestHoleImg]
    by_cases he : i = ctx.hiAt n
    · have hb : (i == ctx.hiAt n) = true := by simp [he]
      rw [if_pos hb, if_pos (by simp [NestCtx.hiAt] at he ⊢; omega)]
      have hk : i - ctx.hiAt 0 = n := by simp [NestCtx.hiAt] at he ⊢; omega
      rw [hk, frameImgE]
      simp only [bind_assoc]
    · have hb : (i == ctx.hiAt n) = false := by simp [he]
      rw [if_neg (by simp [hb]), ih]
      by_cases hc : ctx.hiAt 0 ≤ i ∧ i < ctx.hiAt n
      · rw [if_pos hc, if_pos (by simp [NestCtx.hiAt] at hc ⊢; omega)]
      · rw [if_neg hc, if_neg (by simp [NestCtx.hiAt] at hc he ⊢; omega)]

/-- The openers' block and the frames' block. -/
def Opn (C : Ctx) (ctx : NestCtx) (pp : Nat) (prog : List NestHole) (pg : Nat) (H : List (BitVec 64)) : Prop :=
  BlkAt H pp (ctx.params.map Enc.idxW) ∧ PRep C H pg (HoleRep C) prog

theorem opn_mono {C : Ctx} {ctx : NestCtx} {pp : Nat} {prog : List NestHole} {pg : Nat} {H H' : List (BitVec 64)}
    (h : Opn C ctx pp prog pg H) (hp : H <+: H') : Opn C ctx pp prog pg H' :=
  ⟨blkAt_mono h.1 hp, pRep_mono hp (fun _ _ => holeRep_mono hp) h.2⟩

/-- The walk under the prefix `nf` at fuel `n`, from any heap holding the openers' and the frames' blocks. -/
def RFFRec (C : Ctx) (ctx : NestCtx) (om nP pp : Nat) (prog : List NestHole) (pg nf n : Nat) : Prop :=
  ∀ (h : EIdx) (memo : Std.HashMap EIdx EIdx) (mw : BitVec 64) (H : List (BitVec 64)) (s : AState), C.H <+: H →
    Opn C ctx pp prog pg H → MemoRep C.HB H mw memo →
    SpecR (σ := σ) (Pre (ctxH C H) s (rffParams.zip [BitVec.ofNat 64 n, Enc.idxW h, mw, cellA C om, BitVec.ofNat 64 nP,
      Enc.idxW ctx.lvls, cellA C pp, cellA C pg, BitVec.ofNat 64 nf])) (rffBody C) s
      (replaceFVarsGo (.holeImg ctx prog nf) memo n h) (PostRFF (ctxH C H))

/-- One child walked (`rffCall`). -/
theorem rff_call {β : Type} (C : Ctx) (hc : RFFCodes C) (ctx : NestCtx) (om nP pp : Nat) (prog : List NestHole)
    (pg nf n : Nat) (ih : RFFRec (σ := σ) C ctx om nP pp prog pg nf n)
    {s : AState} {Γ : Env} {M : Mem} {rest : ProgHOL 64} {k : EIdx × Std.HashMap EIdx EIdx → AM β}
    {R : β → BitVec 64 → AState → PState σ → Prop} (H : List (BitVec 64)) (hp : C.H <+: H)
    (hpf : Opn C ctx pp prog pg H) (x child memo y m' : MlS)
    (hx : x ∈ ctxLocals ++ rffLocals ∧ y ∈ ctxLocals ++ rffLocals ∧ m' ∈ ctxLocals ++ rffLocals)
    (hne : y ≠ x ∧ m' ≠ x ∧ m' ≠ y)
    (c : EIdx) (memo0 : Std.HashMap EIdx EIdx) (mw : BitVec 64) (hm : MemoRep C.HB H mw memo0)
    (gF : Γ.get pFu = some (BitVec.ofNat 64 (n + 1))) (gC : Γ.get child = some (Enc.idxW c))
    (gM : Γ.get memo = some mw) (gMs : Γ.get rffMs = some (cellA C om))
    (gNP : Γ.get rffNP = some (BitVec.ofNat 64 nP)) (gUs : Γ.get rffUs = some (Enc.idxW ctx.lvls))
    (gP : Γ.get rffP = some (cellA C pp)) (gPg : Γ.get rffPg = some (cellA C pg))
    (gN : Γ.get rffN = some (BitVec.ofNat 64 nf))
    (hk : ∀ (r : EIdx × Std.HashMap EIdx EIdx) (H' : List (BitVec 64)) (op : Nat) (mw' : BitVec 64) (s' : AState),
      H <+: H' → MemoRep C.HB H' mw' r.2 →
      SpecR (Inv (ctxH C H') s' ((m', mw') :: (y, Enc.idxW r.1) :: (x, cellA C op) :: Γ) [] (ctxLocals ++ rffLocals))
        rest s' (k r) R) :
    SpecR (Inv (ctxH C H) s Γ M (ctxLocals ++ rffLocals)) (rffCall x child memo y m' rest) s
      (replaceFVarsGo (.holeImg ctx prog nf) memo0 n c >>= k) R := by
  unfold rffCall
  refine specR_callNIH (C := ctxH C H) x fRff rffParams [.op .sub [vv pFu, .const 1], vv child, vv memo, vv rffMs, vv rffNP, vv rffUs, vv rffP,
      vv rffPg, vv rffN]
    (rffBody C) [BitVec.ofNat 64 n, Enc.idxW c, mw, cellA C om, BitVec.ofNat 64 nP, Enc.idxW ctx.lvls, cellA C pp,
      cellA C pg, BitVec.ofNat 64 nf] (by decide) rfl hx.1 hc.self
    ⟨by simp only [sev, sev_vv, gF]; simp; exact ofNat_succ_sub_one n, by simp [sev, gC], by simp [sev, gM],
      by simp [sev, gMs], by simp [sev, gNP], by simp [sev, gUs], by simp [sev, gP], by simp [sev, gPg], by simp [sev, gN],
      trivial⟩
    (PostRFF (ctxH C H)) (fun r w _ H' => ∃ op mw', w = cellA C op ∧ H'[op]? = some (Enc.idxW r.1) ∧
      H'[op + 1]? = some mw' ∧ MemoRep C.HB H' mw' r.2)
    (fun r w s' st ⟨H', op, mw', hp', hw, h1, h2, h3, hsr⟩ => ⟨H', hp', ⟨op, mw', hw, h1, h2, by exact h3⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu rffParams _ rfl hlk) (ih c memo0 mw H s hp hpf hm))
    (fun r w s1 H1 hp1 ⟨op, mw', hw, h1, h2, h3⟩ => ?_)
  subst hw
  refine UD.specR_heapLoadI' (C := ctxH C H1) y (vv x) op _ h1 hx.2.1 (by simp [sev, Env.get_cons]; rfl) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H1) m' _ (op + 1) _ h2 hx.2.2
    (by simp only [sev, sev_vv, Env.get_cons, if_neg (show x ≠ y from fun e => hne.1 e.symm), if_true]; simp; exact cellA_add8 C op) ?_
  exact hk r H1 op mw' s1 hp1 h3

end

section
variable {σ : Type}

section
variable {σ : Type}

/-- Memoise `h ↦ r` over the memo in `m` (into `t`), and return `[r, memo']`. -/
theorem rff_set (C : Ctx) (hok : CtxOK C) {s : AState} {Γ : Env} {M : Mem} (H Hb : List (BitVec 64))
    (h r : EIdx) (m t : MlS) (mw : BitVec 64) (memo : Std.HashMap EIdx EIdx) (hbH : Hb <+: H)
    (hm : MemoRep C.HB H mw memo) (gH : Γ.get pH = some (Enc.idxW h)) (gW : Γ.get rffW = some (Enc.idxW r))
    (gM : Γ.get m = some mw) (ht : t ∈ ctxLocals ++ rffLocals) (htW : t ≠ rffW ∧ t ≠ rffR) (hmt : m ≠ t) (htH : t ≠ pH) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M (ctxLocals ++ rffLocals))
      (alloc3 C t (vv pH) (vv rffW) (vv m) (rffRet C rffW t)) s (pure (r, memo.insert h r)) (PostRFF (ctxH C Hb)) := by
  refine specR_alloc3I (ctxOK_H hok H) t (vv pH) (vv rffW) (vv m) (Enc.idxW h) (Enc.idxW r) mw ht
    (fun _ => by simp only [sev, sev_vv, Env.get_cons]; rw [if_neg (fun e => htH e.symm)]; exact gH)
    (fun _ => by simp only [sev, sev_vv, Env.get_cons]; rw [if_neg (fun e => htW.1 e.symm)]; exact gW)
    (fun _ => by simp only [sev, sev_vv, Env.get_cons]; rw [if_neg hmt]; exact gM) (fun H2 ws hp2 hws => ?_)
  obtain ⟨g0, g1, g2⟩ := img3_get H2 ws (Enc.idxW h) (Enc.idxW r) mw hws
  have h3 := img3_prefix H2 ws (Enc.idxW h) (Enc.idxW r) mw hws
  have hp23 : H <+: _ := (hp2 : H <+: H2).trans h3
  have hm3 := memoRep_insert h r (memoRep_mono hp23 hm) g0 g1 g2
  unfold rffRet
  refine specR_alloc2I (ctxOK_H hok _) rffR (vv rffW) (vv t) (Enc.idxW r) (cellA C H2.length) (by decide)
    (fun _ => by simp only [sev, sev_vv, Env.get_cons]; rw [if_neg (by decide), if_neg (fun e => htW.1 e.symm)]; exact gW)
    (fun _ => by simp only [sev, sev_vv, Env.get_cons]; rw [if_neg (fun e => htW.2 e)]; simp; rfl)
    (fun H4 ws4 hp4 hws4 => ?_)
  obtain ⟨k0, k1⟩ := img2_get H4 ws4 (Enc.idxW r) (cellA C H2.length) hws4
  have h4 := img2_prefix H4 ws4 (Enc.idxW r) (cellA C H2.length) hws4
  exact specR_returnI (vv rffR) (cellA C H4.length) (by simp [sev, Env.get_cons]; rfl) (fun tt htt =>
    ⟨_, H4.length, cellA C H2.length, hbH.trans (hp23.trans ((hp4 : _ <+: H4).trans h4)), rfl, k0, k1,
      memoRep_mono ((hp4 : _ <+: H4).trans h4) hm3, sr_of_eq htt.sr rfl rfl rfl rfl⟩)

end

theorem rfx_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ rfxLocals → (ctxEnv C ++ rfxParams.zip vals).get x = none :=
  Knot.params_none C rfxLocals rfxParams vals (by decide) (by decide)

theorem rfm_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ rfmLocals → (ctxEnv C ++ rfmParams.zip vals).get x = none :=
  Knot.params_none C rfmLocals rfmParams vals (by decide) (by decide)

theorem nnff_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ nnffLocals → (ctxEnv C ++ nnffParams.zip vals).get x = none :=
  Knot.params_none C nnffLocals nnffParams vals (by decide) (by decide)

/-- **`replaceFVars` at the hole image of the prefix `nf`**, from the walk at the walk fuel. -/
theorem rfx_specR (C : Ctx) (hc : RFFCodes C) (ctx : NestCtx) (om nP pp : Nat) (prog : List NestHole) (pg nf : Nat)
    (hR : RFFRec (σ := σ) C ctx om nP pp prog pg nf coreWalkFuel) (e : EIdx) (H : List (BitVec 64)) (hp : C.H <+: H)
    (hpp : Opn C ctx pp prog pg H) (s : AState) :
    SpecR (σ := σ) (Pre (ctxH C H) s (rfxParams.zip [Enc.idxW e, cellA C om, BitVec.ofNat 64 nP, Enc.idxW ctx.lvls,
      cellA C pp, cellA C pg, BitVec.ofNat 64 nf])) rfxBody s (replaceFVars (.holeImg ctx prog nf) e)
      (PostK (ctxH C H)) := by
  refine specR_prologue (postK_locals _) (rfx_none _ _) ?_
  rw [replaceFVars]
  have hm0 : MemoRep C.HB H 0 ∅ := ⟨[], rfl, fun k => by simp⟩
  refine specR_callNIH (C := ctxH C H) rfxQ fRff rffParams
    [.const (BitVec.ofNat 64 coreWalkFuel), vv rfxE, .const 0, vv rfxMs, vv rfxNP, vv rfxUs, vv rfxP, vv rfxPg, vv rfxN]
    (rffBody C)
    [BitVec.ofNat 64 coreWalkFuel, Enc.idxW e, 0, cellA C om, BitVec.ofNat 64 nP, Enc.idxW ctx.lvls, cellA C pp,
      cellA C pg, BitVec.ofNat 64 nf]
    (by decide) rfl (by decide) hc.self
    ⟨rfl, by simp +decide [sev, Env.get, rfxParams, ctxEnv], rfl, by simp +decide [sev, Env.get, rfxParams, ctxEnv],
      by simp +decide [sev, Env.get, rfxParams, ctxEnv], by simp +decide [sev, Env.get, rfxParams, ctxEnv],
      by simp +decide [sev, Env.get, rfxParams, ctxEnv], by simp +decide [sev, Env.get, rfxParams, ctxEnv],
      by simp +decide [sev, Env.get, rfxParams, ctxEnv], trivial⟩
    (PostRFF (ctxH C H)) (fun r w _ H' => ∃ op mw', w = cellA C op ∧ H'[op]? = some (Enc.idxW r.1) ∧
      H'[op + 1]? = some mw' ∧ MemoRep C.HB H' mw' r.2)
    (fun r w s' st ⟨H', op, mw', hp', hw, h1, h2, h3, hsr⟩ => ⟨H', hp', ⟨op, mw', hw, h1, h2, by exact h3⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu rffParams _ rfl hlk)
      (hR e ∅ 0 H s hp hpp hm0))
    (fun r w s1 H1 hp1 ⟨op, mw', hw, h1, _, _⟩ => ?_)
  subst hw
  refine UD.specR_heapLoadI' (C := ctxH C H1) rfxR (vv rfxQ) op _ h1 (by decide) (by simp [sev, Env.get_cons]; rfl) ?_
  exact specR_returnI _ (Enc.idxW r.1) (by simp [sev, Env.get_cons])
    (fun t ht => ⟨H1, hp1, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

/-- **`xs.mapM (replaceFVars holeImg)`** from `j` on, appended to `acc`. -/
theorem rfm_specR (C : Ctx) (hok : CtxOK C) (hc : RFFCodes C) (ctx : NestCtx) (om nP pp : Nat) (prog : List NestHole)
    (pg nf : Nat) (hR : RFFRec (σ := σ) C ctx om nP pp prog pg nf coreWalkFuel) (xs : List EIdx) (oa : Nat)
    (hxl : xs.length < 2 ^ 58) :
    ∀ f j (acc : List EIdx) (oc : Nat) (H : List (BitVec 64)) (s : AState), xs.length - j = f → j ≤ xs.length →
      C.H <+: H → BlkAt H oa (xs.map Enc.idxW) → BlkAt H oc (acc.map Enc.idxW) → Opn C ctx pp prog pg H →
      SpecR (σ := σ) (Pre (ctxH C H) s (rfmParams.zip [cellA C oa, BitVec.ofNat 64 j, cellA C oc, cellA C om,
        BitVec.ofNat 64 nP, Enc.idxW ctx.lvls, cellA C pp, cellA C pg, BitVec.ofNat 64 nf])) rfmBody s
        ((xs.drop j).mapM (fun x => replaceFVars (.holeImg ctx prog nf) x) >>= fun r => pure (acc ++ r))
        (PostA (ctxH C H)) := by
  intro f
  induction f with
  | zero =>
    intro j acc oc H s hf hj hp hb hacc hpp
    have hjl : j = xs.length := by omega
    subst hjl
    refine specR_prologue (postA_locals _) (rfm_none _ _) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) rfmL (vv rfmA) oa _ hb.1 (by decide)
      (by simp +decide [sev, Env.get, rfmParams, ctxEnv]; rfl) ?_
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, rfmParams, ctxEnv,
        Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    simp only [List.drop_length, List.mapM_nil, pure_bind, List.append_nil]
    exact specR_returnI _ (cellA C oc) (by simp +decide [sev, Env.get_cons, Env.get, rfmParams, ctxEnv])
      (fun t ht => ⟨H, oc, List.prefix_refl _, rfl, hacc, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro j acc oc H s hf hj hp hb hacc hpp
    have hjl : j < xs.length := by omega
    refine specR_prologue (postA_locals _) (rfm_none _ _) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) rfmL (vv rfmA) oa _ hb.1 (by decide)
      (by simp +decide [sev, Env.get, rfmParams, ctxEnv]; rfl) ?_
    have hlw := ConPanqueque.T.Decl.nd_lt_iff j xs.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp only [sev, sev_vv, Env.get_cons]; simp +decide [Env.get, rfmParams, ctxEnv,
        Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hjl]) (fun _ => ?_) (fun h => absurd h (by decide))
    refine specR_congr (m' := replaceFVars (.holeImg ctx prog nf) xs[j] >>= fun y =>
      (xs.drop (j + 1)).mapM (fun x => replaceFVars (.holeImg ctx prog nf) x) >>= fun r => pure ((acc ++ [y]) ++ r))
      (by have hd : xs.drop j = xs[j] :: xs.drop (j + 1) := List.drop_eq_getElem_cons hjl
          rw [hd, List.mapM_cons]; simp only [bind_assoc, pure_bind, List.append_assoc, List.singleton_append]) ?_
    have h1 := hb.2 j (by simpa using hjl)
    rw [List.getElem_map] at h1
    refine UD.specR_heapLoadI' (C := ctxH C H) rfmX _ (oa + 1 + j) (Enc.idxW xs[j]) h1 (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, rfmParams, ctxEnv]; show _ = cellA C (oa + 1 + j)
          rw [← cellA_shl C (oa + 1) j (by omega), ← cellA_add8]; rfl) ?_
    refine specR_callNIH (C := ctxH C H) rfmY fRffTop rfxParams [vv rfmX, vv rfmMs, vv rfmNP, vv rfmUs, vv rfmP, vv rfmPg, vv rfmN]
      rfxBody [Enc.idxW xs[j], cellA C om, BitVec.ofNat 64 nP, Enc.idxW ctx.lvls, cellA C pp, cellA C pg, BitVec.ofNat 64 nf] (by decide) rfl (by decide) hc.rfx
      ⟨by simp [sev, Env.get_cons], (by simp +decide [sev, Env.get_cons, Env.get, rfmParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, rfmParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, rfmParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, rfmParams, ctxEnv]),
        (by simp +decide [sev, Env.get_cons, Env.get, rfmParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, rfmParams, ctxEnv]), trivial⟩
      (PostK (ctxH C H)) (fun r w _ _ => w = Enc.idxW r) (fun r w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu rfxParams _ rfl hlk)
        (rfx_specR C hc ctx om nP pp prog pg nf hR xs[j] H hp hpp s))
      (fun y w s1 H1 hp1 hw => ?_)
    subst hw
    have hp1' : H <+: H1 := hp1
    refine specR_appendI hok hc.apd H1 rfmAcc2 (vv rfmAcc) (vv rfmY) (acc.map Enc.idxW) (Enc.idxW y) oc
      (blkAt_mono hacc hp1') (by decide) (by simp +decide [sev, Env.get_cons, Env.get, rfmParams, ctxEnv]) (by simp [sev, Env.get_cons]) (fun H2 oc2 hp2 hacc2 => ?_)
    refine specR_congr (m' := ((xs.drop (j + 1)).mapM (fun x => replaceFVars (.holeImg ctx prog nf) x) >>=
      fun r => pure ((acc ++ [y]) ++ r)) >>= fun r => pure r) (by simp only [bind_pure]) ?_
    refine specR_callNIH (C := ctxH C H2) rfmR fRffMap rfmParams
      [vv rfmA, .op .add [vv rfmJ, .const 1], vv rfmAcc2, vv rfmMs, vv rfmNP, vv rfmUs, vv rfmP, vv rfmPg, vv rfmN] rfmBody
      [cellA C oa, BitVec.ofNat 64 (j + 1), cellA C oc2, cellA C om, BitVec.ofNat 64 nP, Enc.idxW ctx.lvls, cellA C pp,
        cellA C pg, BitVec.ofNat 64 nf]
      (by decide) rfl (by decide) hc.rm
      ⟨(by simp +decide [sev, Env.get_cons, Env.get, rfmParams, ctxEnv]), by simp +decide [sev, Env.get_cons, Env.get, rfmParams, ctxEnv]; exact e_succ j,
        by simp [sev, Env.get_cons], (by simp +decide [sev, Env.get_cons, Env.get, rfmParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, rfmParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, rfmParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, rfmParams, ctxEnv]),
        (by simp +decide [sev, Env.get_cons, Env.get, rfmParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, rfmParams, ctxEnv]), trivial⟩
      (PostA (ctxH C H2)) (fun a w _ H' => ∃ o, w = cellA C o ∧ BlkAt H' o (a.map Enc.idxW))
      (fun a w s' st ⟨H', o, hp', hw, hb', hsr⟩ => ⟨H', hp', ⟨o, hw, hb'⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu rfmParams _ rfl hlk)
        (ih (j + 1) (acc ++ [y]) oc2 H2 s1 (by omega) (by omega) ((hp.trans hp1').trans hp2)
          (blkAt_mono hb (hp1'.trans hp2)) (by simpa using hacc2) (opn_mono hpp (hp1'.trans hp2))))
      (fun r w s3 H3 hp3 ⟨o3, hw3, hb3⟩ => ?_)
    subst hw3
    exact specR_returnI _ (cellA C o3) (by simp [sev, Env.get_cons])
      (fun t ht => ⟨H3, o3, (hp1'.trans hp2).trans hp3, rfl, hb3, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

theorem fim_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ fimLocals → (ctxEnv C ++ fimParams.zip vals).get x = none :=
  Knot.params_none C fimLocals fimParams vals (by decide) (by decide)

set_option maxHeartbeats 4000000 in
/-- **Frame `k`'s hole image** (`frameImgE`), from the walk under the prefix `k`. -/
theorem fim_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : RFFCodes C)
    (ctx : NestCtx) (om nP pp : Nat) (prog : List NestHole) (pg k : Nat) (hk : k < prog.length) (hkw : k < 2 ^ 59)
    (hdl : prog[k].key.ds.length < 2 ^ 58) (hR : RFFRec (σ := σ) C ctx om nP pp prog pg k coreWalkFuel)
    (H : List (BitVec 64)) (hp : C.H <+: H) (ho : Opn C ctx pp prog pg H) (s : AState) :
    SpecR (σ := σ) (Pre (ctxH C H) s (fimParams.zip [BitVec.ofNat 64 k, cellA C om, BitVec.ofNat 64 nP,
      Enc.idxW ctx.lvls, cellA C pp, cellA C pg])) (fimBody C) s (frameImgE ctx prog k) (PostK (ctxH C H)) := by
  refine specR_prologue (postK_locals _) (fim_none _ _) ?_
  obtain ⟨os, hosl, hblk, hrep⟩ := ho.2
  have hko : k < os.length := by omega
  obtain ⟨⟨hc0, hl0, od, hd0, hdb⟩, -, -⟩ := hrep k hk hko
  have h1 := hblk.2 k (by simpa using hko)
  rw [List.getElem_map] at h1
  refine UD.specR_heapLoadI' (C := ctxH C H) fimO _ (pg + 1 + k) _ h1 (by decide)
    (by simp +decide [sev, Env.get, fimParams, ctxEnv]; show _ = cellA C (pg + 1 + k)
        rw [← cellA_shl C (pg + 1) k (by omega), ← cellA_add8]; rfl) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H) fimCn (vv fimO) os[k] _ hc0 (by decide) (by simp [sev, Env.get_cons]; rfl) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H) fimLv _ (os[k] + 1) _ hl0 (by decide)
    (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C os[k]) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H) fimDs _ (os[k] + 2) _ hd0 (by decide)
    (by simp +decide [sev, Env.get_cons]
        exact (by rw [show (16#64 : BitVec 64) = 8 + 8 from rfl, ← BitVec.add_assoc, cellA_add8, cellA_add8] :
          cellA C os[k] + 16#64 = cellA C (os[k] + 2))) ?_
  have hgk : prog.getD k default = prog[k] := by simp [hk]
  rw [frameImgE, hgk]
  refine specR_alloc1I (ctxOK_H hok H) fimA0 (.const 0) 0 (by decide) (fun _ => rfl) (fun H0 ws hp0 hws => ?_)
  have g0 : ((H0 ++ ws).set H0.length 0)[H0.length]? = some 0 := by simp [List.getElem?_set, hws]
  have h0 : H0 <+: ((H0 ++ ws).set H0.length 0) := img1_prefix H0 ws 0 hws
  have hp0' : H <+: _ := (hp0 : H <+: H0).trans h0
  have hb0 : BlkAt ((H0 ++ ws).set H0.length 0) H0.length (([] : List EIdx).map Enc.idxW) :=
    ⟨by simpa using g0, fun i hi => by simp at hi⟩
  refine specR_congr (m' := ((prog[k].key.ds.drop 0).mapM (fun x => replaceFVars (.holeImg ctx prog k) x) >>=
    fun r => pure ([] ++ r)) >>= fun ds2 => internConstE prog[k].key.cname prog[k].key.lvls >>= fun hd =>
      mkAppN hd ds2) (by simp) ?_
  refine specR_callNIH (C := ctxH C _) fimD2 fRffMap rfmParams
    [vv fimDs, .const 0, vv fimA0, vv fimMs, vv fimNP, vv fimUs, vv fimP, vv fimPg, vv fimK] rfmBody
    [cellA C od, BitVec.ofNat 64 0, cellA C H0.length, cellA C om, BitVec.ofNat 64 nP, Enc.idxW ctx.lvls, cellA C pp,
      cellA C pg, BitVec.ofNat 64 k]
    (by decide) rfl (by decide) hc.rm
    ⟨by simp +decide [sev, Env.get_cons], rfl, by simp [sev, Env.get_cons]; rfl,
      by simp +decide [sev, Env.get_cons, Env.get, fimParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, fimParams, ctxEnv],
      by simp +decide [sev, Env.get_cons, Env.get, fimParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, fimParams, ctxEnv],
      by simp +decide [sev, Env.get_cons, Env.get, fimParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, fimParams, ctxEnv],
      trivial⟩
    (fun a w s' st => (((prog[k].key.ds.drop 0).mapM (fun x => replaceFVars (.holeImg ctx prog k) x) >>=
      fun r => pure ([] ++ r)) : AM (List EIdx)) s = .ok (a, s') ∧ PostA (ctxH C _) a w s' st)
    (fun a w _ H' => ∃ o, w = cellA C o ∧ BlkAt H' o (a.map Enc.idxW) ∧ a.length = prog[k].key.ds.length)
    (fun a w s' st ⟨hrun, H', o, hp', hw, hb', hsr⟩ => ⟨H', hp', ⟨o, hw, hb', by
      simp only [List.drop_zero, List.nil_append, bind_pure] at hrun; exact mapM_len _ _ _ _ _ hrun⟩, hsr⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu rfmParams _ rfl hlk)
      (rfm_specR C hok hc ctx om nP pp prog pg k hR prog[k].key.ds od hdl _ 0 [] H0.length _ s rfl
        (by omega) (hp.trans hp0') (blkAt_mono hdb hp0') hb0 (opn_mono ho hp0'))))
    (fun ds2 w s1 H1 hp1 ⟨o1, hw1, hb1, hl1⟩ => ?_)
  subst hw1
  refine ILP.callE_spec (C := ctxH C H1) fimHd fInternConst [lEn, lEus] [vv fimCn, vv fimLv] constBody
    [Enc.idxW prog[k].key.cname, Enc.idxW prog[k].key.lvls] (by decide) rfl (by decide) hc.ic
    ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], trivial⟩
    (by exact const_body_spec ra (ctxH C H1) (ctxOK_H hok H1) s1 _ _) (fun hd s2 => ?_)
  refine UD.specR_heapLoadI' (C := ctxH C H1) fimLn (vv fimD2) o1 _ hb1.1 (by decide)
    (by simp +decide [sev, Env.get_cons]; rfl) ?_
  refine specR_congr (m' := mkAppN hd ds2 >>= fun r => pure r) (by simp) ?_
  refine ILP.callE_spec (C := ctxH C H1) fimR ExK.fMka [ExK.pF, ExK.pP, ExK.pI, ExK.pN]
    [vv fimHd, vv fimD2, .const 0, vv fimLn] ExK.mkaBody
    [Enc.idxW hd, cellA C o1, BitVec.ofNat 64 0, BitVec.ofNat 64 ds2.length] (by decide) rfl (by decide) hc.mka
    ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], rfl, by simp +decide [sev, Env.get_cons], trivial⟩
    (by have := ExK.mkAppN_spec (σ := σ) ra (ctxH C H1) (ctxOK_H hok H1) hc.mka hc.app o1 ds2 hb1 (by omega) 0 (by omega) hd s2
        simp only [List.drop_zero] at this; exact this)
    (fun r s3 => ?_)
  exact specR_returnI _ (Enc.idxW r) (by simp [sev, Env.get_cons])
    (fun t ht => ⟨H1, hp0'.trans hp1, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)


set_option maxHeartbeats 16000000 in
/-- **`replaceFVarsGo` at the hole image of a frame stack's prefix**. -/
theorem rff_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : RFFCodes C)
    (ctx : NestCtx) (ms : List MemberShape) (om nP pp : Nat) (hml : ms.length < 2 ^ 59)
    (hM : PtrsRep C C.H om (MemberRep C C.H) ms) (hN : ctx.names = ms.map (·.cvT.name)) (hP : ctx.nP = nP)
    (hnP : nP < 2 ^ 62) (hpl : ctx.params.length < 2 ^ 59) (prog : List NestHole) (pg : Nat)
    (hprl : prog.length < 2 ^ 59) (hds : ∀ k (hk : k < prog.length), prog[k].key.ds.length < 2 ^ 58) :
    ∀ nf, nf ≤ prog.length → ∀ n, n < 2 ^ 64 → RFFRec (σ := σ) C ctx om nP pp prog pg nf n := by
  intro nf
  induction nf using Nat.strong_induction_on with
  | _ nf ihf =>
  intro hnf n
  induction n with
  | zero =>
    intro _ h memo mw H s hp hpf hm
    refine specR_prologue (postRFF_locals _) (rff_none _ _) ?_
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, rffParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
  | succ n ih =>
    intro hn h memo mw H s hp hpf hm
    have ih' := ih (by omega)
    refine specR_prologue (postRFF_locals _) (rff_none _ _) ?_
    have hne : BitVec.ofNat 64 (n + 1) ≠ 0#64 := ofNat_ne_zero (n + 1) (by omega) hn
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, rffParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hne])
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [replaceFVarsGo]
    refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [Env.get, rffParams, ctxEnv] <;> rfl) ?_
    refine specR_assignI lDh (vv pH) (Enc.idxW h) (by decide) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) ?_
    refine ConPanqueque.T.Big.specR_viewP h (by simp) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv] <;> rfl)
      (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv] <;> rfl) (by decide) (fun v P hv htn hlen => ?_)
    refine specR_runBind (show ConRon.Arena.view h s = .ok (v, s) by rw [view_run, hv]) ?_
    -- the leaves
    have hleaf : ∀ (Γ : Env) (M : Mem), Γ.get pH = some (Enc.idxW h) → Γ.get rffM = some mw →
        SpecR (σ := σ) (Inv (ctxH C H) s Γ M (ctxLocals ++ rffLocals)) (rffRet C pH rffM) s (pure (h, memo))
          (PostRFF (ctxH C H)) := by
      intro Γ M gH gM
      unfold rffRet
      refine specR_alloc2I (ctxOK_H hok H) rffR (vv pH) (vv rffM) (Enc.idxW h) mw (by decide)
        (fun _ => by simp +decide [sev, Env.get_cons, gH]) (fun _ => by simp +decide [sev, Env.get_cons, gM])
        (fun H2 ws hp2 hws => ?_)
      obtain ⟨g0, g1⟩ := img2_get H2 ws (Enc.idxW h) mw hws
      have h2 := img2_prefix H2 ws (Enc.idxW h) mw hws
      exact specR_returnI (vv rffR) (cellA C H2.length) (by simp [sev, Env.get_cons]; rfl) (fun t ht =>
        ⟨_, H2.length, mw, (hp2 : H <+: H2).trans h2, rfl, g0, g1, memoRep_mono ((hp2 : H <+: H2).trans h2) hm,
          sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    have hpH : ∀ (Γ0 : Env), Γ0 = ctxEnv (ctxH C H) ++ rffParams.zip [BitVec.ofNat 64 (n + 1), Enc.idxW h, mw, cellA C pp] →
        True := fun _ _ => trivial
    -- the memo step of a compound node
    have hmemo : ∀ (arm : ProgHOL 64) (mnone : AM (EIdx × Std.HashMap EIdx EIdx)) (Γ : Env) (M : Mem),
        Γ.get rffM = some mw → Γ.get pH = some (Enc.idxW h) →
        (memo[h]? = none → SpecR (σ := σ) (Inv (ctxH C H) s ((rffX, 0) :: Γ) [] (ctxLocals ++ rffLocals)) arm s mnone
          (PostRFF (ctxH C H))) →
        SpecR (σ := σ) (Inv (ctxH C H) s Γ M (ctxLocals ++ rffLocals)) (rffNode.rffMemo C arm) s
          (match memo[h]? with
            | some r => pure (r, memo)
            | none => mnone) (PostRFF (ctxH C H)) := by
      intro arm mnone Γ M gM gH harm
      obtain ⟨L, hL, hlk⟩ := id hm
      unfold rffNode.rffMemo
      rw [hlk h]
      refine specR_pureBind (L.lookup h) ?_
      refine specR_callNIM rffX fMemoFind mmfParams [vv rffM, vv pH] mmfBody [mw, Enc.idxW h] (by decide) rfl (by decide)
        hc.mf ⟨by simp [sev, gM], by simp [sev, gH], trivial⟩
        (fun a w s' st => (pure (L.lookup h) : AM (Option EIdx)) s = .ok (a, s') ∧ PostOE (ctxH C H) a w s' st)
        (fun _ _ _ _ h => h.2.2)
        (fun u hu _ hlk' => specR_run (Knot.specR_of_pre u (pre_of_lookups hu mmfParams _ rfl hlk')
          (mmf_spec C hok hc.mf H h L mw s hL)))
        (fun a w s1 st ⟨hrun, hw, _⟩ => ?_)
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨hra, hs1⟩ := hrun
      subst hw; subst hs1; subst hra
      rcases hfo : L.lookup h with _ | r
      · refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun _ => ?_) (fun h => absurd h (by decide))
        exact harm (by rw [hlk h, hfo])
      have hr1 : Enc.idxW r + 1 ≠ 0#64 := by
        intro e; have := congrArg BitVec.toNat e
        have hlt : (Enc.idxW r).toNat < 2 ^ 32 := by simp [Enc.idxW]; exact r.word.toNat_lt
        simp [BitVec.toNat_add] at this; omega
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hr1)
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_assignI rffX _ (Enc.idxW r) (by decide)
        (by simp +decide [sev, Env.get_cons, optWG]; exact BitVec.add_sub_cancel _ _) ?_
      unfold rffRet
      refine specR_alloc2I (ctxOK_H hok H) rffR (vv rffX) (vv rffM) (Enc.idxW r) mw (by decide)
        (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => by simp +decide [sev, Env.get_cons, gM])
        (fun H2 ws hp2 hws => ?_)
      obtain ⟨g0, g1⟩ := img2_get H2 ws (Enc.idxW r) mw hws
      have h2 := img2_prefix H2 ws (Enc.idxW r) mw hws
      exact specR_returnI (vv rffR) (cellA C H2.length) (by simp [sev, Env.get_cons]; rfl) (fun t ht =>
        ⟨_, H2.length, mw, (hp2 : H <+: H2).trans h2, rfl, g0, g1, memoRep_mono ((hp2 : H <+: H2).trans h2) hm,
          sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    cases v with
    | bvar i =>
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      exact hleaf _ _ (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv])
    | sort u =>
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      exact hleaf _ _ (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv])
    | const c us =>
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      exact hleaf _ _ (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv])
    | lit l =>
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      exact hleaf _ _ (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv])
    | fvar i ty =>
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      simp only
      rw [fvMapAt]
      try simp only
      unfold rffFvar
      have hlen1 : (encEView (.fvar i ty)).length = 1 + (Enc.limbs i).length := by simp [encEView, Enc.encFVar]; omega
      have hpl := blkAt_len_le hpf.1
      simp only [List.length_map] at hpl
      refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
      have hHN' : H.length ≤ C.HN := hHN
      have hlay := hok.heapLay
      have hidx : ∀ (Γ : Env) (M : Mem), i < 2 ^ 64 → Γ.get rffB = some (BitVec.ofNat 64 i) →
          Γ.get pH = some (Enc.idxW h) → Γ.get rffM = some mw → Γ.get rffMs = some (cellA C om) →
          Γ.get rffNP = some (BitVec.ofNat 64 nP) → Γ.get rffUs = some (Enc.idxW ctx.lvls) →
          Γ.get rffP = some (cellA C pp) → Γ.get rffPg = some (cellA C pg) →
          Γ.get rffN = some (BitVec.ofNat 64 nf) →
          SpecR (σ := σ) (Inv (ctxH C H) s Γ M (ctxLocals ++ rffLocals)) (rffFvarIdx C) s
            (nestHoleImg ctx prog nf i >>= fun o => match o with
              | some r => pure (r, memo)
              | none => pure (h, memo)) (PostRFF (ctxH C H)) := by
        intro Γ M hi gB gH gM gMs gNP gUs gP gPg gN
        unfold rffFvarIdx
        rw [nestHoleImg_split]
        have hM' : PtrsRep C H om (MemberRep C H) ms := ptrsRep_mono hp (fun _ _ => memberRep_mono hp) hM
        have hlo := ConPanqueque.T.Decl.nd_lt_iff i nP hi (by omega)
        by_cases hl : i < nP
        · rw [if_neg (by simp [NestCtx.hiAt, hP]; omega), nestHoleImg, if_neg (by simp [hP]; omega)]
          simp only [pure_bind]
          refine specR_ifI _ 1 (by simp only [sev, sev_vv]; simp +decide [gB, gNP, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlo.mpr hl])
            (fun _ => ?_) (fun h => absurd h (by decide))
          exact hleaf _ _ gH gM
        refine specR_ifI _ 0 (by simp only [sev, sev_vv]; simp +decide [gB, gNP, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlo.not.mpr hl])
          (fun h => absurd rfl h) (fun _ => ?_)
        refine specR_assignI rffT _ (BitVec.ofNat 64 (i - nP)) (by decide)
          (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, gB, gNP]
              apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega) ?_
        refine UD.specR_heapLoadI' (C := ctxH C H) rffL (vv rffMs) om _ hM'.1 (by decide)
          (by simp +decide [sev, Env.get_cons, gMs]; rfl) ?_
        have htw := ConPanqueque.T.Decl.nd_lt_iff (i - nP) ms.length (by omega) (by omega)
        by_cases ht : i - nP < ms.length
        swap
        · refine specR_ifI _ 0 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, htw.not.mpr ht])
            (fun h => absurd rfl h) (fun _ => ?_)
          unfold rffFrame
          refine specR_assignI rffU _ (BitVec.ofNat 64 (i - nP - ms.length)) (by decide)
            (by simp only [sev, sev_vv]; simp +decide [Env.get_cons]
                apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega) ?_
          have huw := ConPanqueque.T.Decl.nd_lt_iff (i - nP - ms.length) nf (by omega) (by omega)
          by_cases hu : i - nP - ms.length < nf
          swap
          · rw [if_neg (by simp [NestCtx.hiAt, hP, hN]; omega), nestHoleImg, if_neg (by simp [hP, NestCtx.hiAt, hN]; omega)]
            simp only [pure_bind]
            refine specR_ifI _ 0 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, gN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, huw.not.mpr hu])
              (fun h => absurd rfl h) (fun _ => ?_)
            exact hleaf _ _ (by simp +decide [Env.get_cons, gH]) (by simp +decide [Env.get_cons, gM])
          rw [if_pos (by simp [NestCtx.hiAt, hP, hN]; omega)]
          refine specR_ifI _ 1 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, gN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, huw.mpr hu])
            (fun _ => ?_) (fun h => absurd h (by decide))
          have hk' : i - ctx.hiAt 0 = i - nP - ms.length := by simp [NestCtx.hiAt, hP, hN]; omega
          rw [hk']
          simp only [bind_assoc, pure_bind]
          refine specR_callNIH (C := ctxH C H) rffAp fFhi fimParams [vv rffU, vv rffMs, vv rffNP, vv rffUs, vv rffP, vv rffPg]
            (fimBody C) [BitVec.ofNat 64 (i - nP - ms.length), cellA C om, BitVec.ofNat 64 nP, Enc.idxW ctx.lvls, cellA C pp,
              cellA C pg] (by decide) rfl (by decide) hc.fim
            ⟨by simp [sev, Env.get_cons], by simp +decide [sev, Env.get_cons, gMs], by simp +decide [sev, Env.get_cons, gNP],
              by simp +decide [sev, Env.get_cons, gUs], by simp +decide [sev, Env.get_cons, gP],
              by simp +decide [sev, Env.get_cons, gPg], trivial⟩
            (PostK (ctxH C H)) (fun r w _ _ => w = Enc.idxW r) (fun r w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
            (fun u hu' _ hlk => Knot.specR_of_pre u (pre_of_lookups hu' fimParams _ rfl hlk)
              (fim_spec ra C hok hc ctx om nP pp prog pg (i - nP - ms.length) (by omega) (by omega) (hds _ (by omega))
                (ihf _ hu (by omega) coreWalkFuel CV.coreWalkFuel_lt) H hp hpf s))
            (fun r w s1 H1 hp1 hw => ?_)
          subst hw
          have hp1' : H <+: H1 := hp1
          unfold rffRet
          refine specR_alloc2I (ctxOK_H hok H1) rffR (vv rffAp) (vv rffM) (Enc.idxW r) mw (by decide)
            (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => by simp +decide [sev, Env.get_cons, gM])
            (fun H2 ws hp2 hws => ?_)
          obtain ⟨g0, g1⟩ := img2_get H2 ws (Enc.idxW r) mw hws
          have h2 := img2_prefix H2 ws (Enc.idxW r) mw hws
          exact specR_returnI (vv rffR) (cellA C H2.length) (by simp [sev, Env.get_cons]; rfl) (fun t ht =>
            ⟨_, H2.length, mw, hp1'.trans ((hp2 : H1 <+: H2).trans h2), rfl, g0, g1,
              memoRep_mono (hp1'.trans ((hp2 : H1 <+: H2).trans h2)) hm, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
        rw [if_neg (by simp [NestCtx.hiAt, hP, hN]; omega), nestHoleImg, if_pos (by simp [hP, NestCtx.hiAt, hN]; omega)]
        refine specR_ifI _ 1 (by simp only [sev, sev_vv]; simp +decide [Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, htw.mpr ht])
          (fun _ => ?_) (fun h => absurd h (by decide))
        obtain ⟨ot, hot1, ⟨oc, hoc1, hoc2⟩, -⟩ := hM'.2 (i - nP) ht
        refine UD.specR_heapLoadI' (C := ctxH C H) rffPm _ (om + 1 + (i - nP)) _ hot1 (by decide)
          (by simp +decide [sev, Env.get_cons, gMs]; show _ = cellA C (om + 1 + (i - nP))
              rw [← cellA_shl C (om + 1) (i - nP) (by omega), ← cellA_add8]; rfl) ?_
        refine UD.specR_heapLoadI' (C := ctxH C H) rffQc (vv rffPm) ot _ hoc1 (by decide) (by simp [sev, Env.get_cons]; rfl) ?_
        refine UD.specR_heapLoadI' (C := ctxH C H) rffNm (vv rffQc) oc _ hoc2.1 (by decide) (by simp [sev, Env.get_cons]; rfl) ?_
        have hnm : ctx.names.getD (i - ctx.nP) default = ms[i - nP].cvT.name := by simp [hN, hP, ht]
        rw [hnm]
        simp only [bind_assoc]
        refine ILP.callE_spec (C := ctxH C H) rffHd fInternConst [lEn, lEus] [vv rffNm, vv rffUs] constBody
          [Enc.idxW ms[i - nP].cvT.name, Enc.idxW ctx.lvls] (by decide) rfl (by decide) hc.ic
          ⟨by simp [sev, Env.get_cons], by simp +decide [sev, Env.get_cons, gUs], trivial⟩
          (by exact const_body_spec ra (ctxH C H) (ctxOK_H hok H) s _ _) (fun hd s2 => ?_)
        refine UD.specR_heapLoadI' (C := ctxH C H) rffL2 (vv rffP) pp _ hpf.1.1 (by decide)
          (by simp +decide [sev, Env.get_cons, gP]; rfl) ?_
        refine ILP.callE_spec (C := ctxH C H) rffAp ExK.fMka [ExK.pF, ExK.pP, ExK.pI, ExK.pN]
          [vv rffHd, vv rffP, .const 0, vv rffL2] ExK.mkaBody
          [Enc.idxW hd, cellA C pp, BitVec.ofNat 64 0, BitVec.ofNat 64 ctx.params.length] (by decide) rfl (by decide) hc.mka
          ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons, gP], rfl, by simp +decide [sev, Env.get_cons], trivial⟩
          (ExK.mkAppN_spec ra (ctxH C H) (ctxOK_H hok H) hc.mka hc.app pp ctx.params hpf.1 (by omega) 0 (by omega) hd s2)
          (fun r s3 => ?_)
        simp only [pure_bind]
        unfold rffRet
        refine specR_alloc2I (ctxOK_H hok H) rffR (vv rffAp) (vv rffM) (Enc.idxW r) mw (by decide)
          (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => by simp +decide [sev, Env.get_cons, gM])
          (fun H2 ws hp2 hws => ?_)
        obtain ⟨g0, g1⟩ := img2_get H2 ws (Enc.idxW r) mw hws
        have h2 := img2_prefix H2 ws (Enc.idxW r) mw hws
        exact specR_returnI (vv rffR) (cellA C H2.length) (by simp [sev, Env.get_cons]; rfl) (fun t ht =>
          ⟨_, H2.length, mw, (hp2 : H <+: H2).trans h2, rfl, g0, g1, memoRep_mono ((hp2 : H <+: H2).trans h2) hm,
            sr_of_eq ht.sr rfl rfl rfl rfl⟩)
      by_cases i0 : i = 0
      · subst i0
        refine specR_ifI _ 1 (by simp +decide [sev, hlen1, Enc.limbs, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun _ => ?_) (fun hw => absurd hw (by decide))
        refine specR_assignI rffB (.const 0) 0 (by decide) rfl ?_
        refine hidx _ _ (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]
      by_cases ib : i < 2 ^ 64
      · have hl : Enc.limbs i = [BitVec.ofNat 64 i] := by rw [limbs_small i ib]; simp [i0]
        refine specR_ifI _ 0 (by simp +decide [sev, hlen1, hl, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun hw => absurd rfl hw) (fun _ => ?_)
        refine specR_ifI _ 1 (by simp +decide [sev, hlen1, hl, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun _ => ?_) (fun hw => absurd hw (by decide))
        refine specR_loadI' rffB _ (P + 8) (P + BitVec.ofNat 64 8) (BitVec.ofNat 64 i) (by decide)
          (by simp +decide [sev]) rfl
          (by have := wordsAt_mem1 P (Enc.idxW ty) (BitVec.ofNat 64 i) [] (M := [])
              simpa [encEView, Enc.encFVar, hl] using this) ?_
        refine hidx _ _ ib ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]
      have hge : 2 ≤ (Enc.limbs i).length := by
        have := (Big.limbs_length_lt_iff i 1).not.mpr (by simp [Big.B]; omega); omega
      have hsh' : 1 + (Enc.limbs i).length < 2 ^ 61 := by rw [← hlen1]; exact hlen
      have hn1 : BitVec.ofNat 64 (1 + (Enc.limbs i).length) ≠ 1#64 := by
        intro e; have := congrArg BitVec.toNat e; simp at this; omega
      have hn2 : BitVec.ofNat 64 (1 + (Enc.limbs i).length) ≠ 2#64 := by
        intro e; have := congrArg BitVec.toNat e; simp at this; omega
      refine specR_ifI _ 0 (by simp +decide [sev, hlen1, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hn1)
        (fun hw => absurd rfl hw) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, hlen1, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hn2)
        (fun hw => absurd rfl hw) (fun _ => ?_)
      rw [nestHoleImg_split, if_neg (by simp [NestCtx.hiAt, hP, hN]; omega), nestHoleImg,
        if_neg (by simp [hP, NestCtx.hiAt, hN]; omega)]
      simp only [pure_bind]
      exact hleaf _ _ (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv])
    | app a b =>
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      unfold rffNode
      refine specR_loadI' rffA1 (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW a) (by decide) (by simp [sev, Env.get_cons])
        (by simp) (by simpa [encEView, Enc.encApp] using wordsAt_mem0 P (Enc.idxW a) [Enc.idxW b] []) ?_
      refine specR_loadI' rffA2 _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW b) (by decide) (by simp +decide [sev, Env.get_cons])
        rfl (by simpa [encEView, Enc.encApp] using wordsAt_mem1 P (Enc.idxW a) (Enc.idxW b) [] []) ?_
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine hmemo _ _ _ _ (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (fun _ => ?_)
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      unfold rffBin
      simp only [bind_assoc]
      refine rff_call C hc ctx om nP pp prog pg nf n ih' H hp hpf rffQ rffA1 rffM rffY rffM1 (by decide) (by decide) a memo mw hm
        (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (fun r1 H1 op1 mw1 s1 hp1 hm1 => ?_)
      obtain ⟨a2, m1⟩ := r1
      simp only
      refine rff_call C hc ctx om nP pp prog pg nf n ih' H1 (hp.trans hp1) (opn_mono hpf hp1) rffQ rffA2 rffM1 rffZ rffM2 (by decide)
        (by decide) b m1 mw1 hm1 (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (fun r2 H2 op2 mw2 s2 hp2 hm2 => ?_)
      obtain ⟨b2, m2⟩ := r2
      simp only
      refine specR_internAppI ra (ctxOK_H hok H2) hc.app rffW (vv rffY) (vv rffZ) a2 b2 (by decide) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (fun w s3 => ?_)
      simp only [pure_bind]
      unfold rffSet
      exact rff_set C hok H2 H h w rffM2 rffM3 mw2 m2 (hp1.trans hp2) hm2 (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by decide) ⟨by decide, by decide⟩
        (by decide) (by decide)
    | lam a b =>
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      unfold rffNode
      refine specR_loadI' rffA1 (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW a) (by decide) (by simp [sev, Env.get_cons])
        (by simp) (by simpa [encEView, Enc.encBind] using wordsAt_mem0 P (Enc.idxW a) [Enc.idxW b] []) ?_
      refine specR_loadI' rffA2 _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW b) (by decide) (by simp +decide [sev, Env.get_cons])
        rfl (by simpa [encEView, Enc.encBind] using wordsAt_mem1 P (Enc.idxW a) (Enc.idxW b) [] []) ?_
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine hmemo _ _ _ _ (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      unfold rffBin
      simp only [bind_assoc]
      refine rff_call C hc ctx om nP pp prog pg nf n ih' H hp hpf rffQ rffA1 rffM rffY rffM1 (by decide) (by decide) a memo mw hm
        (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (fun r1 H1 op1 mw1 s1 hp1 hm1 => ?_)
      obtain ⟨a2, m1⟩ := r1
      simp only
      refine rff_call C hc ctx om nP pp prog pg nf n ih' H1 (hp.trans hp1) (opn_mono hpf hp1) rffQ rffA2 rffM1 rffZ rffM2 (by decide)
        (by decide) b m1 mw1 hm1 (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (fun r2 H2 op2 mw2 s2 hp2 hm2 => ?_)
      obtain ⟨b2, m2⟩ := r2
      simp only
      refine specR_internLamI ra (ctxOK_H hok H2) hc.lam rffW (vv rffY) (vv rffZ) a2 b2 (by decide) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (fun w s3 => ?_)
      simp only [pure_bind]
      unfold rffSet
      exact rff_set C hok H2 H h w rffM2 rffM3 mw2 m2 (hp1.trans hp2) hm2 (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by decide) ⟨by decide, by decide⟩
        (by decide) (by decide)
    | forallE a b =>
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      unfold rffNode
      refine specR_loadI' rffA1 (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW a) (by decide) (by simp [sev, Env.get_cons])
        (by simp) (by simpa [encEView, Enc.encBind] using wordsAt_mem0 P (Enc.idxW a) [Enc.idxW b] []) ?_
      refine specR_loadI' rffA2 _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW b) (by decide) (by simp +decide [sev, Env.get_cons])
        rfl (by simpa [encEView, Enc.encBind] using wordsAt_mem1 P (Enc.idxW a) (Enc.idxW b) [] []) ?_
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine hmemo _ _ _ _ (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      unfold rffBin
      simp only [bind_assoc]
      refine rff_call C hc ctx om nP pp prog pg nf n ih' H hp hpf rffQ rffA1 rffM rffY rffM1 (by decide) (by decide) a memo mw hm
        (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (fun r1 H1 op1 mw1 s1 hp1 hm1 => ?_)
      obtain ⟨a2, m1⟩ := r1
      simp only
      refine rff_call C hc ctx om nP pp prog pg nf n ih' H1 (hp.trans hp1) (opn_mono hpf hp1) rffQ rffA2 rffM1 rffZ rffM2 (by decide)
        (by decide) b m1 mw1 hm1 (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (fun r2 H2 op2 mw2 s2 hp2 hm2 => ?_)
      obtain ⟨b2, m2⟩ := r2
      simp only
      refine specR_internForallEI ra (ctxOK_H hok H2) hc.fa rffW (vv rffY) (vv rffZ) a2 b2 (by decide) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (fun w s3 => ?_)
      simp only [pure_bind]
      unfold rffSet
      exact rff_set C hok H2 H h w rffM2 rffM3 mw2 m2 (hp1.trans hp2) hm2 (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by decide) ⟨by decide, by decide⟩
        (by decide) (by decide)
    | letE ty v b =>
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      unfold rffNode
      refine specR_loadI' rffA1 (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW ty) (by decide) (by simp [sev, Env.get_cons])
        (by simp) (by simpa [encEView, Enc.encLet] using wordsAt_mem0 P (Enc.idxW ty) [Enc.idxW v, Enc.idxW b] []) ?_
      refine specR_loadI' rffA2 _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW v) (by decide) (by simp +decide [sev, Env.get_cons])
        rfl (by simpa [encEView, Enc.encLet] using wordsAt_mem1 P (Enc.idxW ty) (Enc.idxW v) [Enc.idxW b] []) ?_
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      refine specR_loadI' rffA3 _ (P + 16) (P + BitVec.ofNat 64 16) (Enc.idxW b) (by decide) (by simp +decide [sev, Env.get_cons])
        rfl (by simpa [encEView, Enc.encLet] using wordsAt_mem2 P (Enc.idxW ty) (Enc.idxW v) (Enc.idxW b) [] []) ?_
      refine hmemo _ _ _ _ (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (fun _ => ?_)
      unfold rffLet
      simp only [bind_assoc]
      refine rff_call C hc ctx om nP pp prog pg nf n ih' H hp hpf rffQ rffA1 rffM rffY rffM1 (by decide) (by decide) ty memo mw hm
        (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (fun r1 H1 op1 mw1 s1 hp1 hm1 => ?_)
      obtain ⟨t2, m1⟩ := r1
      simp only
      refine rff_call C hc ctx om nP pp prog pg nf n ih' H1 (hp.trans hp1) (opn_mono hpf hp1) rffQ rffA2 rffM1 rffZ rffM2 (by decide)
        (by decide) v m1 mw1 hm1 (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (fun r2 H2 op2 mw2 s2 hp2 hm2 => ?_)
      obtain ⟨v2, m2⟩ := r2
      simp only
      refine rff_call C hc ctx om nP pp prog pg nf n ih' H2 ((hp.trans hp1).trans hp2) (opn_mono hpf (hp1.trans hp2)) rffQ rffA3 rffM2
        rffV rffM3 (by decide) (by decide) b m2 mw2 hm2 (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (fun r3 H3 op3 mw3 s3 hp3 hm3 => ?_)
      obtain ⟨b2, m3⟩ := r3
      simp only
      refine specR_internLetI ra (ctxOK_H hok H3) hc.lt rffW (vv rffY) (vv rffZ) (vv rffV) t2 v2 b2 (by decide) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv])
        (fun w s4 => ?_)
      simp only [pure_bind]
      exact rff_set C hok H3 H h w rffM3 rffM2 mw3 m3 ((hp1.trans hp2).trans hp3) hm3 (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by decide)
        ⟨by decide, by decide⟩ (by decide) (by decide)
    | proj nm i e =>
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      unfold rffNode
      have hlenp : (encEView (.proj nm i e)).length = 2 + (Enc.limbs i).length := by simp [encEView, Enc.encProj]; omega
      refine specR_loadI' rffA1 (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW nm) (by decide) (by simp [sev, Env.get_cons])
        (by simp) (by simpa [encEView, Enc.encProj] using wordsAt_mem0 P (Enc.idxW nm) (Enc.idxW e :: Enc.limbs i) []) ?_
      refine specR_loadI' rffA2 _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW e) (by decide) (by simp +decide [sev, Env.get_cons])
        rfl (by simpa [encEView, Enc.encProj] using wordsAt_mem1 P (Enc.idxW nm) (Enc.idxW e) (Enc.limbs i) []) ?_
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      by_cases i0 : i = 0
      · subst i0
        refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, hlenp, Enc.limbs, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun _ => ?_) (fun h => absurd h (by decide))
        refine specR_assignI rffB (.const 0) 0 (by decide) rfl ?_
        refine hmemo _ _ _ _ (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (fun _ => ?_)
        unfold rffProj
        refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;> omega)
          (fun h => absurd rfl h) (fun _ => ?_)
        simp only [bind_assoc]
        refine rff_call C hc ctx om nP pp prog pg nf n ih' H hp hpf rffQ rffA2 rffM rffY rffM1 (by decide) (by decide) e memo mw hm
          (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (fun r1 H1 op1 mw1 s1 hp1 hm1 => ?_)
        obtain ⟨u2, m1⟩ := r1
        simp only
        refine specR_internProjI ra (ctxOK_H hok H1) hc.pj rffW (vv rffA1) (vv rffY) (vv rffB) nm _ u2 (by decide) (by decide)
          (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (fun w s2 => ?_)
        simp only [pure_bind]
        unfold rffSet
        exact rff_set C hok H1 H h w rffM1 rffM3 mw1 m1 hp1 hm1 (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by decide) ⟨by decide, by decide⟩
          (by decide) (by decide)

      by_cases ib : i < 2 ^ 64
      · have hl : Enc.limbs i = [BitVec.ofNat 64 i] := by rw [limbs_small i ib]; simp [i0]
        refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, hlenp, hl, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun h => absurd rfl h) (fun _ => ?_)
        refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, hlenp, hl, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun _ => ?_) (fun h => absurd h (by decide))
        refine specR_loadI' rffB _ (P + 16) (P + BitVec.ofNat 64 16) (BitVec.ofNat 64 i) (by decide)
          (by simp +decide [sev, Env.get_cons]) rfl
          (by simpa [encEView, Enc.encProj, hl] using wordsAt_mem2 P (Enc.idxW nm) (Enc.idxW e) (BitVec.ofNat 64 i) [] []) ?_
        by_cases h63 : i < 2 ^ 63
        · have hi63 : i < 2 ^ 63 := h63
          refine hmemo _ _ _ _ (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (fun _ => ?_)
          unfold rffProj
          refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;> omega)
            (fun h => absurd rfl h) (fun _ => ?_)
          simp only [bind_assoc]
          refine rff_call C hc ctx om nP pp prog pg nf n ih' H hp hpf rffQ rffA2 rffM rffY rffM1 (by decide) (by decide) e memo mw hm
            (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (fun r1 H1 op1 mw1 s1 hp1 hm1 => ?_)
          obtain ⟨u2, m1⟩ := r1
          simp only
          refine specR_internProjI ra (ctxOK_H hok H1) hc.pj rffW (vv rffA1) (vv rffY) (vv rffB) nm _ u2 (hi63) (by decide)
            (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (fun w s2 => ?_)
          simp only [pure_bind]
          unfold rffSet
          exact rff_set C hok H1 H h w rffM1 rffM3 mw1 m1 hp1 hm1 (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by decide) ⟨by decide, by decide⟩
            (by decide) (by decide)

        · refine hmemo _ _ _ _ (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, rffParams, ctxEnv]) (fun _ => ?_)
          unfold rffProj
          exact specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; omega)
            (fun _ => specR_hangI) (fun h => absurd h (by decide))
      have hge : 2 ≤ (Enc.limbs i).length := by
        have := (Big.limbs_length_lt_iff i 1).not.mpr (by simp [Big.B]; omega); omega
      have hsh' : 2 + (Enc.limbs i).length < 2 ^ 61 := by rw [← hlenp]; exact hlen
      have hn2 : BitVec.ofNat 64 (2 + (Enc.limbs i).length) ≠ 2#64 := by
        intro e'; have := congrArg BitVec.toNat e'; simp at this; omega
      have hn3 : BitVec.ofNat 64 (2 + (Enc.limbs i).length) ≠ 3#64 := by
        intro e'; have := congrArg BitVec.toNat e'; simp at this; omega
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, hlenp, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hn2)
        (fun h => absurd rfl h) (fun _ => ?_)
      exact specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, hlenp, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hn3)
        (fun h => absurd rfl h) (fun _ => specR_hangI)

end

/-! ## `targetCanonParams` -/





structure NNFFCodes (C : Ctx) : Prop where
  rff : RFFCodes C
  self : C.code.lookup fNnff = some (nnffParams.map (fun p => (p, ShapeHOL.one)), nnffBody C, .one)

section
variable {σ : Type}

end

section
variable {σ : Type}

/-- A record pointer, the heap extended. -/
def PostNNFF (C : Ctx) (nf : NestCtorNf) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H' o, C.H <+: H' ∧ w = cellA C o ∧ NfRep C H' o nf ∧ SR (ctxH C H') s' st

theorem postNNFF_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostNNFF C a w s' st → PostNNFF C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', o, hp, hw, h1, hs⟩ => ⟨H', o, hp, hw, h1, sr_of_eq hs rfl rfl rfl rfl⟩

/-- **`nestCtorNf`** at the root frame (its key the block's levels and canonical parameters). -/
theorem nnff_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : NNFFCodes C)
    (ctx : NestCtx) (ms : List MemberShape) (om nP pp : Nat) (hml : ms.length < 2 ^ 59)
    (hM : PtrsRep C C.H om (MemberRep C C.H) ms) (hN : ctx.names = ms.map (·.cvT.name)) (hP : ctx.nP = nP)
    (hnP : nP < 2 ^ 62) (hpl : ctx.params.length < 2 ^ 59) (prog : List NestHole) (pg : Nat)
    (hprl : prog.length < 2 ^ 59) (hds : ∀ k (hk : k < prog.length), prog[k].key.ds.length < 2 ^ 58)
    (us : LsIdx) (ds : List EIdx) (od : Nat) (hdl : ds.length < 2 ^ 58) (cv : IConstantVal) (closed : EIdx)
    (H : List (BitVec 64)) (hp : C.H <+: H) (ho : Opn C ctx pp prog pg H) (hdb : BlkAt H od (ds.map Enc.idxW))
    (s : AState) :
    SpecR (σ := σ) (Pre (ctxH C H) s (nnffParams.zip [Enc.idxW cv.name, Enc.idxW us, cellA C od, Enc.idxW closed,
      cellA C om, BitVec.ofNat 64 nP, cellA C pp, cellA C pg, BitVec.ofNat 64 prog.length, Enc.idxW ctx.lvls]))
      (nnffBody C) s
      (nestCtorNf ctx prog us ds cv closed) (PostNNFF (ctxH C H)) := by
  have hR := rff_spec (σ := σ) ra C hok hc.rff ctx ms om nP pp hml hM hN hP hnP hpl prog pg hprl hds prog.length
    (Nat.le_refl _) coreWalkFuel CV.coreWalkFuel_lt
  refine specR_prologue (postNNFF_locals _) (nnff_none _ _) ?_
  rw [nestCtorNf]
  refine specR_alloc1I (ctxOK_H hok H) nnffA0 (.const 0) 0 (by decide) (fun _ => rfl) (fun H0 ws hp0 hws => ?_)
  have g0 : ((H0 ++ ws).set H0.length 0)[H0.length]? = some 0 := by simp [List.getElem?_set, hws]
  have h0 : H0 <+: ((H0 ++ ws).set H0.length 0) := img1_prefix H0 ws 0 hws
  have hp0' : H <+: _ := (hp0 : H <+: H0).trans h0
  have hb0 : BlkAt ((H0 ++ ws).set H0.length 0) H0.length (([] : List EIdx).map Enc.idxW) :=
    ⟨by simpa using g0, fun i hi => by simp at hi⟩
  refine specR_congr (m' := ((ds.drop 0).mapM (fun x => replaceFVars (.holeImg ctx prog prog.length) x) >>=
    fun r => pure ([] ++ r)) >>= fun ds2 => replaceFVars (.holeImg ctx prog prog.length) closed >>= fun ty =>
      pure ({ ctor := cv.name, lvls := us, ds := ds2, ty } : NestCtorNf)) (by simp) ?_
  refine specR_callNIH (C := ctxH C _) nnffD2 fRffMap rfmParams
    [vv nnffDs, .const 0, vv nnffA0, vv nnffMs, vv nnffNP, vv nnffLv, vv nnffP, vv nnffPg, vv nnffN] rfmBody
    [cellA C od, BitVec.ofNat 64 0, cellA C H0.length, cellA C om, BitVec.ofNat 64 nP, Enc.idxW ctx.lvls, cellA C pp,
      cellA C pg, BitVec.ofNat 64 prog.length]
    (by decide) rfl (by decide) hc.rff.rm
    ⟨by simp +decide [sev, Env.get_cons, Env.get, nnffParams, ctxEnv], rfl, by simp [sev, Env.get_cons]; rfl,
      (by simp +decide [sev, Env.get_cons, Env.get, nnffParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nnffParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nnffParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nnffParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nnffParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nnffParams, ctxEnv]), trivial⟩
    (PostA (ctxH C _)) (fun a w _ H' => ∃ o, w = cellA C o ∧ BlkAt H' o (a.map Enc.idxW))
    (fun a w s' st ⟨H', o, hp', hw, hb', hsr⟩ => ⟨H', hp', ⟨o, hw, hb'⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu rfmParams _ rfl hlk)
      (rfm_specR C hok hc.rff ctx om nP pp prog pg prog.length hR ds od hdl _ 0 [] H0.length _ s rfl
        (by omega) (hp.trans hp0') (blkAt_mono hdb hp0') hb0 (opn_mono ho hp0')))
    (fun ds2 w s1 H1 hp1 ⟨o1, hw1, hb1⟩ => ?_)
  subst hw1
  have hp1' : H <+: H1 := hp0'.trans hp1
  refine specR_callNIH (C := ctxH C H1) nnffT fRffTop rfxParams
    [vv nnffCl, vv nnffMs, vv nnffNP, vv nnffLv, vv nnffP, vv nnffPg, vv nnffN] rfxBody
    [Enc.idxW closed, cellA C om, BitVec.ofNat 64 nP, Enc.idxW ctx.lvls, cellA C pp, cellA C pg, BitVec.ofNat 64 prog.length]
    (by decide) rfl (by decide) hc.rff.rfx
    ⟨(by simp +decide [sev, Env.get_cons, Env.get, nnffParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nnffParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nnffParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nnffParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nnffParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nnffParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nnffParams, ctxEnv]), trivial⟩
    (PostK (ctxH C H1)) (fun r w _ _ => w = Enc.idxW r) (fun r w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu rfxParams _ rfl hlk)
      (rfx_specR C hc.rff ctx om nP pp prog pg prog.length hR closed H1 (hp.trans hp1') (opn_mono ho hp1') s1))
    (fun ty w s2 H2 hp2 hw => ?_)
  subst hw
  have hp2' : H1 <+: H2 := hp2
  refine specR_alloc4I (ctxOK_H hok H2) nnffR (vv nnffNm) (vv nnffUs) (vv nnffD2) (vv nnffT) (Enc.idxW cv.name)
    (Enc.idxW us) (cellA C o1) (Enc.idxW ty) (by decide) (fun _ => (by simp +decide [sev, Env.get_cons, Env.get, nnffParams, ctxEnv])) (fun _ => (by simp +decide [sev, Env.get_cons, Env.get, nnffParams, ctxEnv])) (fun _ => (by simp +decide [sev, Env.get_cons, Env.get, nnffParams, ctxEnv])) (fun _ => (by simp +decide [sev, Env.get_cons, Env.get, nnffParams, ctxEnv]))
    (fun H4 ws4 hp4 hws4 _ => ?_)
  obtain ⟨k0, k1, k2, k3⟩ := img4_get H4 ws4 _ _ _ _ hws4
  have h4 := img4_prefix H4 ws4 (Enc.idxW cv.name) (Enc.idxW us) (cellA C o1) (Enc.idxW ty) hws4
  have hp4' : H2 <+: _ := (hp4 : H2 <+: H4).trans h4
  try simp only [List.nil_append]
  exact specR_returnI (vv nnffR) (cellA C H4.length) (by simp [sev, Env.get_cons]; rfl) (fun t ht =>
    ⟨_, H4.length, ((hp1'.trans hp2').trans hp4'), rfl,
      ⟨k0, k1, ⟨o1, k2, blkAt_mono (blkAt_mono hb1 hp2') hp4'⟩, k3⟩, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Ind
