import ConPanqueque.T.Decl.ByteGate
import ConPanqueque.T.Decl.DmTop
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# What the certificate gates call, from the code table

The gates (`Gates`, `ByteGate`) take their callees by their specs (`GateFns`: `ChkFns`, `NatShapes`,
`ByteShapes`).  Here those follow from the code table: the type shapes of `LitShape` and `T/Str/Shapes`, the
ground and type-pin guards and the certificate checks of the division family, the structural gate's
substitution, and the knot.
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big
open ConPanqueque.V.Enc

set_option autoImplicit false

/-- `natZeroTyIs(n, type)`: `litShapeZero`, `false` at a constant that is not a stored constructor (the twin then
does not intern `Nat`). -/
def zwBody : ProgHOL 64 := prologue [lsR] <|
  .ite (.cmp .equal (vv lsN) (.const noneW)) (.return (.const 0)) <|
  callX lsR fLsz [vv lsN, vv lsT] (.return (vv lsR))

/-- Everything the gates' callees need of the code table. -/
structure GwCodes (mode : ConLeche.CheckMode) (C : Ctx) : Prop where
  lp : DlpCodes mode C
  ss : SsCodes C
  ls : LsoCodes C
  zw : C.code.lookup shZero = some (lsParams.map (fun p => (p, ShapeHOL.one)), zwBody, .one)
  u8 : C.code.lookup Str.fUtf8Ty = some (Str.tyParams.map (fun p => (p, ShapeHOL.one)), Str.utf8Body C, .one)
  sol : C.code.lookup Str.fSolTy = some (Str.tyParams.map (fun p => (p, ShapeHOL.one)), Str.solBody C, .one)
  by_ : ByteCodes C

section
variable {σ : Type}

theorem postE_K {C : Ctx} (a : EIdx) (w : BitVec 64) (s : AState) (st : PState σ) (h : PostE C a w s st) :
    PostK C a w s st := ⟨C.H, List.prefix_refl _, h.1, h.2⟩

theorem noneW_ne : noneW ≠ 0 := by decide

/-- `litShapeSort` at no constant. -/
theorem lss_none (C : Ctx) (hok : CtxOK C) (s : AState) (ty : BitVec 64) :
    SpecR (σ := σ) (Pre C s (lsParams.zip [noneW, ty])) (lssBody C) s (pure false) (PostB C) := by
  refine specR_prologue (postB_locals C) (Knot.params_none C [lsS] lsParams _ (by decide) (by decide)) ?_
  refine specR_envLoadI lsS _ (C.PO + pinCount + 2) _ (by decide) rfl (pin_sortOne_cell hok) ?_
  refine specR_returnI _ (boolW false) ?_ (fun t ht => ⟨C.H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  exact Str.sev_andB (a := false) (b := decide (ty = Enc.idxW C.pins.sortOne))
    (Str.sev_eqB (v1 := noneW) (v2 := 0) (by simp +decide [Env.get, lsParams, ctxEnv]) rfl (by decide))
    (Str.sev_eqB (v1 := ty) (v2 := Enc.idxW C.pins.sortOne) (by simp +decide [Env.get, lsParams, ctxEnv])
      (by simp +decide [Env.get]) (by simp))

/-- `litShapeSucc` at no constant. -/
theorem lsu_none (C : Ctx) (s : AState) (ty : BitVec 64) :
    SpecR (σ := σ) (Pre C s (lsParams.zip [noneW, ty])) (lsuBody C) s (pure false) (PostB C) := by
  refine specR_prologue (postB_locals C) (Knot.params_none C [lsA, lsE, lsC, lsR] lsParams _ (by decide) (by decide)) ?_
  refine specR_ifI _ 1 (by simp +decide [sev, Env.get, lsParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
    (fun _ => ?_) (fun h => absurd h (by decide))
  exact specR_retF (C := C) C.H (List.prefix_refl _)

/-- `litShapeSort`, for a test that is `stringTyOk`'s at the constants of its kind and `false` elsewhere. -/
theorem sort_sh {C : Ctx} (hok : CtxOK C) (hc : LsoCodes C) (tg : Nat) (t : Option IConstantInfo → AM Bool)
    (h1 : ∀ ci, onTag tg ci = none → t ci = pure false)
    (h2 : ∀ ci c, onTag tg ci = some c → t ci = (do let s1 ← sortOne; pure (c.toConstantVal.levelParams.isEmpty &&
      c.toConstantVal.type == s1))) : Sh0 σ C shSort [] t tg := by
  intro H _ ci n ty hw
  refine fn_of (C := ctxH C H) lsParams (lssBody C) hc.ss (by decide) rfl (fun s => ?_)
  cases ho : onTag tg ci with
  | none =>
    rw [ho] at hw; rw [h1 ci ho, show n = noneW from hw]
    exact lss_none (ctxH C H) (ctxOK_H hok H) s ty
  | some c =>
    rw [ho] at hw; obtain ⟨rfl, hl, rfl⟩ := hw
    rw [h2 ci c ho]
    exact lss_spec (ctxH C H) (ctxOK_H hok H) s _ hl _

theorem natShapes_of (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : LsoCodes C)
    (hz : C.code.lookup shZero = some (lsParams.map (fun p => (p, ShapeHOL.one)), zwBody, .one)) : NatShapes σ C where
  ind := by
    refine sort_sh hok hc 3 _ (fun ci h => ?_) (fun ci c h => ?_)
    · rcases ci with _ | ci
      · rfl
      · cases ci <;> first | rfl | simp [onTag, UD.ciTag] at h
    · rcases ci with _ | ci
      · cases h
      · cases ci <;> simp [onTag, UD.ciTag] at h
        subst h; rfl
  zero := by
    intro H _ ci n ty hw
    refine fn_of (C := ctxH C H) lsParams zwBody hz (by decide) rfl (fun s => ?_)
    refine specR_prologue (postB_locals _) (Knot.params_none _ [lsR] lsParams _ (by decide) (by decide)) ?_
    cases ho : onTag 4 ci with
    | none =>
      rw [ho] at hw; obtain rfl : n = noneW := hw
      have e : natZeroOk ci = pure false := by
        rcases ci with _ | ci
        · rfl
        · cases ci <;> first | rfl | simp [onTag, UD.ciTag] at ho
      rw [e]
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get, lsParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      exact specR_retF (C := ctxH C H) H (List.prefix_refl _)
    | some c =>
      rw [ho] at hw; obtain ⟨rfl, hl, rfl⟩ := hw
      have hne : BitVec.ofNat 64 c.toConstantVal.levelParams.length ≠ noneW := by
        intro e; have := congrArg BitVec.toNat e; simp [noneW] at this; omega
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, lsParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
        (fun h => absurd rfl h) (fun _ => ?_)
      have e : natZeroOk ci = (do let nt ← pinNat; let nc ← constE nt; pure (c.toConstantVal.levelParams.isEmpty &&
          c.toConstantVal.type == nc)) := by
        rcases ci with _ | ci
        · cases ho
        · cases ci <;> simp [onTag, UD.ciTag] at ho
          subst ho; rfl
      rw [e]
      exact specR_tailB (C := C) (H0 := H) (H := H) (List.prefix_refl _) (fn_of (C := ctxH C H) lsParams (lszBody C) hc.sz (by decide) rfl
        (fun s => lsz_spec ra (ctxH C H) (ctxOK_H hok H) hc.lcc.ic s _ hl _)) lsR _ (by decide)
        ⟨by simp +decide [Env.get, lsParams, ctxEnv], by simp +decide [Env.get, lsParams, ctxEnv], trivial⟩
  succ := by
    intro H _ ci n ty hw
    refine fn_of (C := ctxH C H) lsParams (lsuBody C) hc.su (by decide) rfl (fun s => ?_)
    cases ho : onTag 4 ci with
    | none =>
      rw [ho] at hw; obtain rfl : n = noneW := hw
      have e : natSuccOk ci = pure false := by
        rcases ci with _ | ci
        · rfl
        · cases ci <;> first | rfl | simp [onTag, UD.ciTag] at ho
      rw [e]
      exact lsu_none (ctxH C H) s ty
    | some c =>
      rw [ho] at hw; obtain ⟨rfl, hl, rfl⟩ := hw
      have e : natSuccOk ci = (if !c.toConstantVal.levelParams.isEmpty then pure false else do
          let nt ← pinNat; let nc ← constE nt; arrT c.toConstantVal.type nc nc) := by
        rcases ci with _ | ci
        · cases ho
        · cases ci <;> simp [onTag, UD.ciTag] at ho
          subst ho; rfl
      rw [e]
      exact lsu_spec ra (ctxH C H) (ctxOK_H hok H) hc.lcc.ic hc.lcc.ll.ar s _ hl _

/-- A one-parameter shape: the function at a block of one level parameter. -/
theorem sh1_of {C : Ctx} {f : MlS} {t : Option IConstantInfo → AM Bool} (ps : List MlS) (B : ProgHOL 64)
    (hc : C.code.lookup f = some (ps.map (fun p => (p, ShapeHOL.one)), B, .one)) (hn : ps.Nodup) (hl : ps.length = 3)
    (h : ∀ H (c : IConstantInfo) o s, BlkAt H o (c.toConstantVal.levelParams.map Enc.idxW) → c.toConstantVal.levelParams.length < 2 ^ 62 →
      SpecR (σ := σ) (Pre (ctxH C H) s (ps.zip [BitVec.ofNat 64 c.toConstantVal.levelParams.length, cellA C o,
        Enc.idxW c.toConstantVal.type])) B s (t (some c)) (PostB (ctxH C H)))
    (h0 : t none = pure false)
    (h1 : ∀ c, c.toConstantVal.levelParams.length ≠ 1 → t (some c) = pure false) : Sh1 σ C f t where
  one := fun H _ c q o hq hb => fn_of (C := ctxH C H) ps B hc hn hl.symm (fun s => by
    have := h H c o s (by rw [hq]; exact hb) (by rw [hq]; simp)
    rw [hq] at this; exact this)
  no := fun ci h => by
    cases ci with
    | none => exact h0
    | some c => exact h1 c (h c rfl)

theorem w0_lp {ci : Option IConstantInfo} {n ty : BitVec 64} (h : W0 (onTag 6 ci) n ty) : Str.TyT (lpFreeTyIs ci) n ty := by
  cases ci with
  | none => rw [show n = noneW from h]; exact Str.tyT_none _ _ noneW_ne
  | some c =>
    rw [show onTag 6 (some c) = some c from by simp [onTag]] at h
    obtain ⟨rfl, hl, rfl⟩ := h
    exact Str.tyT_some c (by omega)

theorem byteShapes_of (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : LsoCodes C)
    (hu : C.code.lookup Str.fUtf8Ty = some (Str.tyParams.map (fun p => (p, ShapeHOL.one)), Str.utf8Body C, .one)) :
    ByteShapes σ C where
  sort := by
    refine sort_sh hok hc 6 _ (fun ci h => ?_) (fun ci c h => ?_)
    · cases ci with
      | none => rfl
      | some c => simp [onTag] at h
    · cases ci with
      | none => cases h
      | some c' => simp [onTag] at h; subst h; rfl
  bam := fun H _ ci n ty hw => fn_of (C := ctxH C H) Str.tyParams (Str.bamBody C) hc.bam (by decide) rfl (fun s =>
    Str.bam_spec ra (ctxH C H) (ctxOK_H hok H) (by ctx_tr hc.amc.s.p) s ci n ty (w0_lp hw))
  am := by
    refine sh1_of Str.arrMkParams (Str.arrMkBody C) hc.am (by decide) rfl (fun H c o s hb hl => ?_) rfl (fun c h => ?_)
    · exact Str.arrMk_spec ra (ctxH C H) (ctxOK_H hok H) (by ctx_tr hc.amc) s c o hb hl
    · unfold arrayMkTyOk; dsimp only; split
      · rename_i p e; rw [e] at h; exact absurd rfl h
      · rfl
  li := by
    refine sh1_of lpParams lliBody hc.li (by decide) rfl (fun H c o s hb hl => ?_) rfl (fun c h => ?_)
    · exact lli_spec ra (ctxH C H) (ctxOK_H hok H) (by ctx_tr hc.lcc.ll) s _ o hb hl _
    · unfold listTyOk; dsimp only; split
      · rename_i p e; rw [e] at h; exact absurd rfl h
      · rfl
  nil := by
    refine sh1_of lpParams (lnBody C) hc.ln (by decide) rfl (fun H c o s hb hl => ?_) rfl (fun c h => ?_)
    · exact lln_spec ra (ctxH C H) (ctxOK_H hok H) ⟨by ctx_tr hc.lcc.ll, hc.lcc.ls⟩ s _ o hb hl _
    · unfold listNilTyOk; dsimp only; split
      · rename_i p e; rw [e] at h; exact absurd rfl h
      · rfl
  cons := by
    refine sh1_of lpParams (lcBody C) hc.lc (by decide) rfl (fun H c o s hb hl => ?_) rfl (fun c h => ?_)
    · exact llc_spec ra (ctxH C H) (ctxOK_H hok H) (by ctx_tr hc.lcc) s _ o hb hl _
    · unfold listConsTyOk; dsimp only; split
      · rename_i p e; rw [e] at h; exact absurd rfl h
      · rfl
  ofNat := fun H _ ci n ty hw => fn_of (C := ctxH C H) Str.arrowParams Str.arrowBody hc.aw (by decide) rfl (fun s => by
    simp only [uint8OfNatTyOk, pinNat, pinUInt8]
    intro t ht
    have hp : s.pins = (ctxH C H).pins := ht.1.pins
    refine (specR_runBind (pinAt_run hok hp PIN_NAT (by decide))
      (specR_runBind (pinAt_run hok hp PIN_UINT8 (by decide)) ?_)) t ht
    exact Str.arrow_spec ra (ctxH C H) (ctxOK_H hok H) (by ctx_tr hc.amc.s.p) s (lpFreeTyIs ci) n ty (w0_lp hw) _ _)
  utf8 := fun H _ ci n ty hw => fn_of (C := ctxH C H) Str.tyParams (Str.utf8Body C) hu (by decide) rfl (fun s =>
    Str.utf8_spec ra (ctxH C H) (ctxOK_H hok H) (by ctx_tr hc.amc.s) s ci n ty (w0_lp hw))

theorem chkFns_of (ra : ConPanqueque.Hash.RuntimeAssumptions) {mode : ConLeche.CheckMode} {C : Ctx} (hok : CtxOK C)
    (hc : DlpCodes mode C) (hs : C.side = false) : ChkFns σ mode C where
  gg := fun H _ p => fn_of (C := ctxH C H) [ggP] (ggBody C) hc.gg (by decide) rfl (fun s =>
    gg_spec (ctxH C H) (ctxOK_H hok H) (by ctx_tr hc.tpg.gg) s p)
  cra := fun H hp hs w hl => fn_of (C := ctxH C H) [eqW] craBody hc.cc.cg.cra (by decide) rfl (fun s =>
    cra_spec C hok hc.tpg.gg hc.cc.cg.cra hs w H s hp hl)
  crff := fun H _ e => fn_of (C := ctxH C H) [crffE] crffBody hc.tpg.gg.crff (by decide) rfl (fun s =>
    crff_spec (ctxH C H) (ctxOK_H hok H) (by ctx_tr hc.tpg.gg.crf) s e)
  tpgs := fun H hp tp w hl => fn_of (C := ctxH C H) [eqW] tpgsBody hc.tpg.tpgs (by decide) rfl (fun s =>
    tpgs_spec C hok hc.tpg tp w H s hp hl)
  ctp := fun H hp tp w hl => fn_of (C := ctxH C H) [eqW] (ctpBody C) hc.ctp.self (by decide) rfl (fun s =>
    ctp_spec ra mode C hok hc.ctp hs tp w H s hp hl)
  sa := fun H _ n v e => fn_of (C := ctxH C H) sbParams (saBody C) hc.cc.cg.sa.self (by decide) rfl (fun s =>
    specR_mono (sa_spec ra (ctxH C H) (ctxOK_H hok H) (by ctx_tr hc.cc.cg.sa) n v _ CV.coreWalkFuel_lt s e)
      (fun _ h => h) (fun a w s' st h => postE_K a w s' st h))
  infer := fun H _ d e hd => ⟨kParams, inferE (ctxH C H) fIB, (kcodes_H hc.cc.k H).ei, by decide, rfl, fun s =>
    Comp.inferTop ra mode (ctxOK_H hok H) (kcodes_H hc.cc.k H) (allCodes_H hc.cc.ac H) hs s d hd e⟩
  defeq := defeqFns_of ra hok hc.cc.k hc.cc.ac hs

theorem gateFns_of (ra : ConPanqueque.Hash.RuntimeAssumptions) {mode : ConLeche.CheckMode} {C : Ctx} (hok : CtxOK C)
    (hc : GwCodes mode C) (hs : C.side = false) : GateFns σ mode C where
  chk := chkFns_of ra hok hc.lp hs
  nat := natShapes_of ra hok hc.ls hc.zw
  byte := byteShapes_of ra hok hc.ls hc.u8
  subs := fun H hp n r L w hl => fn_of (C := ctxH C H) ssParams (ssBody C) hc.ss.self (by decide) rfl (fun s =>
    ss_spec ra C hok hc.ss n r L w H s hp hl)

end

end ConPanqueque.T.Decl
