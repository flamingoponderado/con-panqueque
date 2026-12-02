import ConPanqueque.T.Decl.DmStmts
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# The certificate statements' branches
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.WC
open ConPanqueque.V.Enc

section
variable {σ : Type}

/-- `certGuard`. -/
theorem specR_guardP {β : Type} (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : CsCodes C)
    {s : AState} {Γ : Env} {M : Mem} {rest : ProgHOL 64} {K : EIdx → AM β}
    {R : β → BitVec 64 → AState → PState σ → Prop} (x a b r : MlS) (cx : CertCtxA) (ea eb er : EIdx)
    (hx : x ∈ ctxLocals ++ dsLocals) (gBle : Γ.get dsBle = some (Enc.idxW cx.bleN))
    (gBool : Γ.get dsBool = some (Enc.idxW cx.boolTy)) (ga : Γ.get a = some (Enc.idxW ea))
    (gb : Γ.get b = some (Enc.idxW eb)) (gr : Γ.get r = some (Enc.idxW er)) (hr : dsG ≠ r)
    (hk : ∀ h (g : EIdx) s' H', C.H <+: H' →
      SpecR (Inv (ctxH C H') s' ((x, Enc.idxW h) :: (dsG, Enc.idxW g) :: Γ) [] (ctxLocals ++ dsLocals)) rest s' (K h) R) :
    SpecR (Inv C s Γ M (ctxLocals ++ dsLocals)) (certGuardP x a b r rest) s (certGuard cx ea eb er >>= K) R := by
  unfold certGuardP ap2P certGuard
  try simp only [bind_assoc]
  refine specR_ap2I ra hok hc.ap dsG (vv dsBle) (vv a) (vv b) _ _ _ (by decide) (by simp [sev, gBle])
    (by simp [sev, ga]) (by simp [sev, gb]) (fun g s1 => ?_)
  exact specR_eq1I ra hok hc.e1 hc.eq1 x (vv dsBool) (vv dsG) (vv r) _ _ _ hx
    (by simp +decide [sev, Env.get_cons, gBool]) (by simp [sev, Env.get_cons]) (by simp [sev, Env.get_cons, Ne.symm hr, gr])
    (fun h s2 H2 hp2 => hk h g s2 H2 hp2)

/-- `certEq`. -/
theorem specR_certEqP {β : Type} (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : CsCodes C)
    {s : AState} {Γ : Env} {M : Mem} {rest : ProgHOL 64} {K : EIdx → AM β}
    {R : β → BitVec 64 → AState → PState σ → Prop} (x rhs : MlS) (cx : CertCtxA) (c : NIdx) (er : EIdx)
    (hx : x ∈ ctxLocals ++ dsLocals) (gC : Γ.get dsC = some (Enc.idxW c)) (gX : Γ.get dsX = some (Enc.idxW cx.x))
    (gY : Γ.get dsY = some (Enc.idxW cx.y)) (gNT : Γ.get dsNT = some (Enc.idxW cx.natTy))
    (gr : Γ.get rhs = some (Enc.idxW er)) (hr : dsG ≠ rhs)
    (hk : ∀ h (g : EIdx) s' H', C.H <+: H' →
      SpecR (Inv (ctxH C H') s' ((x, Enc.idxW h) :: (dsG, Enc.idxW g) :: Γ) [] (ctxLocals ++ dsLocals)) rest s' (K h) R) :
    SpecR (Inv C s Γ M (ctxLocals ++ dsLocals)) (certEqP x rhs rest) s (certEq cx c er >>= K) R := by
  unfold certEqP ap2P certEq
  try simp only [bind_assoc]
  refine specR_ap2I ra hok hc.ap dsG (vv dsC) (vv dsX) (vv dsY) _ _ _ (by decide) (by simp [sev, gC])
    (by simp [sev, gX]) (by simp [sev, gY]) (fun g s1 => ?_)
  exact specR_eq1I ra hok hc.e1 hc.eq1 x (vv dsNT) (vv dsG) (vv rhs) _ _ _ hx
    (by simp +decide [sev, Env.get_cons, gNT]) (by simp [sev, Env.get_cons]) (by simp [sev, Env.get_cons, Ne.symm hr, gr])
    (fun h s2 H2 hp2 => hk h g s2 H2 hp2)

theorem br_gcd (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : CsCodes C) (s : AState)
    (Γ : Env) (cx : CertCtxA) (c : NIdx) (hE : CsEnv Γ cx c) :
    SpecR (σ := σ) (Inv C s Γ [] (ctxLocals ++ dsLocals)) (gcdP C) s (certGcd cx c) (PostSt C) := by
  obtain ⟨gC, gNT, gX, gY, gOne, gBle, gBool, gBT, gBF, gZ, gTwo, gMd, gDv, gAd, gMu, gSb⟩ := hE
  unfold gcdP certGcd twoEqsP certTwoEqs
  try simp only [bind_assoc]
  refine specR_guardP ra hok hc dsH1 dsOne dsX dsBT cx _ _ _ (by decide) gBle gBool gOne gX gBT (by decide)
    (fun h1 g1 s1 H1 hp1 => ?_)
  refine specR_guardP ra (ctxOK_H hok H1) (by ctx_tr hc) dsH2 dsOne dsX dsBF cx _ _ _ (by decide) (by sevt) (by sevt)
    (by sevt) (by sevt) (by sevt) (by decide) (fun h2 g2 s2 H2 hp2 => ?_)
  have hok2 := ctxOK_H hok H2
  have hc2 : CsCodes (ctxH C H2) := by ctx_tr hc
  refine specR_ap2I ra hok2 hc2.ap dsG (vv dsMod) (vv dsY) (vv dsX) _ _ _ (by decide) (by sevt) (by sevt) (by sevt)
    (fun t s3 => ?_)
  refine specR_ap2I ra hok2 hc2.ap dsR1 (vv dsC) (vv dsG) (vv dsX) _ _ _ (by decide) (by sevt) (by sevt) (by sevt)
    (fun r1 s4 => ?_)
  refine specR_certEqP ra hok2 hc2 dsE1 dsR1 cx c r1 (by decide) (by sevt) (by sevt) (by sevt) (by sevt) (by sevt)
    (by decide) (fun e1 g3 s5 H3 hp3 => ?_)
  refine specR_certEqP ra (ctxOK_H hok H3) (by ctx_tr hc) dsE2 dsY cx c _ (by decide) (by sevt) (by sevt) (by sevt)
    (by sevt) (by sevt) (by decide) (fun e2 g4 s6 H4 hp4 => ?_)
  exact st2_spec C hok H4 (hp1.trans (hp2.trans (hp3.trans hp4))) h1 e1 h2 e2 (by sevt) (by sevt) (by sevt) (by sevt)

theorem br_sl (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : CsCodes C) (s : AState)
    (Γ : Env) (cx : CertCtxA) (c : NIdx) (hE : CsEnv Γ cx c) :
    SpecR (σ := σ) (Inv C s Γ [] (ctxLocals ++ dsLocals)) (certSlP C) s (certShiftLeft cx c) (PostSt C) := by
  obtain ⟨gC, gNT, gX, gY, gOne, gBle, gBool, gBT, gBF, gZ, gTwo, gMd, gDv, gAd, gMu, gSb⟩ := hE
  unfold certSlP certShiftLeft twoEqsP certTwoEqs
  try simp only [bind_assoc]
  refine specR_guardP ra hok hc dsH1 dsOne dsY dsBT cx _ _ _ (by decide) gBle gBool gOne gY gBT (by decide)
    (fun h1 g1 s1 H1 hp1 => ?_)
  refine specR_guardP ra (ctxOK_H hok H1) (by ctx_tr hc) dsH2 dsOne dsY dsBF cx _ _ _ (by decide) (by sevt) (by sevt)
    (by sevt) (by sevt) (by sevt) (by decide) (fun h2 g2 s2 H2 hp2 => ?_)
  have hok2 := ctxOK_H hok H2
  have hc2 : CsCodes (ctxH C H2) := by ctx_tr hc
  refine specR_ap2I ra hok2 hc2.ap dsU (vv dsMul) (vv dsTwo) (vv dsX) _ _ _ (by decide) (by sevt) (by sevt) (by sevt)
    (fun u s3 => ?_)
  refine specR_ap2I ra hok2 hc2.ap dsV (vv dsSub) (vv dsY) (vv dsOne) _ _ _ (by decide) (by sevt) (by sevt) (by sevt)
    (fun v s4 => ?_)
  refine specR_ap2I ra hok2 hc2.ap dsR1 (vv dsC) (vv dsU) (vv dsV) _ _ _ (by decide) (by sevt) (by sevt) (by sevt)
    (fun r1 s5 => ?_)
  refine specR_certEqP ra hok2 hc2 dsE1 dsR1 cx c r1 (by decide) (by sevt) (by sevt) (by sevt) (by sevt) (by sevt)
    (by decide) (fun e1 g3 s6 H3 hp3 => ?_)
  refine specR_certEqP ra (ctxOK_H hok H3) (by ctx_tr hc) dsE2 dsX cx c _ (by decide) (by sevt) (by sevt) (by sevt)
    (by sevt) (by sevt) (by decide) (fun e2 g4 s7 H4 hp4 => ?_)
  exact st2_spec C hok H4 (hp1.trans (hp2.trans (hp3.trans hp4))) h1 e1 h2 e2 (by sevt) (by sevt) (by sevt) (by sevt)

theorem br_sr (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : CsCodes C) (s : AState)
    (Γ : Env) (cx : CertCtxA) (c : NIdx) (hE : CsEnv Γ cx c) :
    SpecR (σ := σ) (Inv C s Γ [] (ctxLocals ++ dsLocals)) (srP C) s (certShiftRight cx c) (PostSt C) := by
  obtain ⟨gC, gNT, gX, gY, gOne, gBle, gBool, gBT, gBF, gZ, gTwo, gMd, gDv, gAd, gMu, gSb⟩ := hE
  unfold srP certShiftRight twoEqsP certTwoEqs
  try simp only [bind_assoc]
  refine specR_guardP ra hok hc dsH1 dsOne dsY dsBT cx _ _ _ (by decide) gBle gBool gOne gY gBT (by decide)
    (fun h1 g1 s1 H1 hp1 => ?_)
  refine specR_guardP ra (ctxOK_H hok H1) (by ctx_tr hc) dsH2 dsOne dsY dsBF cx _ _ _ (by decide) (by sevt) (by sevt)
    (by sevt) (by sevt) (by sevt) (by decide) (fun h2 g2 s2 H2 hp2 => ?_)
  have hok2 := ctxOK_H hok H2
  have hc2 : CsCodes (ctxH C H2) := by ctx_tr hc
  refine specR_ap2I ra hok2 hc2.ap dsV (vv dsSub) (vv dsY) (vv dsOne) _ _ _ (by decide) (by sevt) (by sevt) (by sevt)
    (fun v s3 => ?_)
  refine specR_ap2I ra hok2 hc2.ap dsU (vv dsC) (vv dsX) (vv dsV) _ _ _ (by decide) (by sevt) (by sevt) (by sevt)
    (fun u s4 => ?_)
  refine specR_ap2I ra hok2 hc2.ap dsR1 (vv dsDiv) (vv dsU) (vv dsTwo) _ _ _ (by decide) (by sevt) (by sevt) (by sevt)
    (fun r1 s5 => ?_)
  refine specR_certEqP ra hok2 hc2 dsE1 dsR1 cx c r1 (by decide) (by sevt) (by sevt) (by sevt) (by sevt) (by sevt)
    (by decide) (fun e1 g3 s6 H3 hp3 => ?_)
  refine specR_certEqP ra (ctxOK_H hok H3) (by ctx_tr hc) dsE2 dsX cx c _ (by decide) (by sevt) (by sevt) (by sevt)
    (by sevt) (by sevt) (by decide) (fun e2 g4 s7 H4 hp4 => ?_)
  exact st2_spec C hok H4 (hp1.trans (hp2.trans (hp3.trans hp4))) h1 e1 h2 e2 (by sevt) (by sevt) (by sevt) (by sevt)

theorem br_land (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : CsCodes C) (s : AState)
    (Γ : Env) (cx : CertCtxA) (c : NIdx) (hE : CsEnv Γ cx c) :
    SpecR (σ := σ) (Inv C s Γ [] (ctxLocals ++ dsLocals)) (landP C) s (certLand cx c) (PostSt C) := by
  obtain ⟨gC, gNT, gX, gY, gOne, gBle, gBool, gBT, gBF, gZ, gTwo, gMd, gDv, gAd, gMu, gSb⟩ := hE
  unfold landP certLand twoEqsP certTwoEqs halvesP certHalves
  try simp only [bind_assoc]
  refine specR_guardP ra hok hc dsH1 dsOne dsX dsBT cx _ _ _ (by decide) gBle gBool gOne gX gBT (by decide)
    (fun h1 g1 s1 H1 hp1 => ?_)
  refine specR_guardP ra (ctxOK_H hok H1) (by ctx_tr hc) dsH2 dsOne dsX dsBF cx _ _ _ (by decide) (by sevt) (by sevt)
    (by sevt) (by sevt) (by sevt) (by decide) (fun h2 g2 s2 H2 hp2 => ?_)
  have hok2 := ctxOK_H hok H2
  have hc2 : CsCodes (ctxH C H2) := by ctx_tr hc
  refine specR_ap2I ra hok2 hc2.ap dsU (vv dsDiv) (vv dsX) (vv dsTwo) _ _ _ (by decide) (by sevt) (by sevt) (by sevt)
    (fun hx s3 => ?_)
  refine specR_ap2I ra hok2 hc2.ap dsV (vv dsDiv) (vv dsY) (vv dsTwo) _ _ _ (by decide) (by sevt) (by sevt) (by sevt)
    (fun hy s4 => ?_)
  refine specR_ap2I ra hok2 hc2.ap dsW (vv dsC) (vv dsU) (vv dsV) _ _ _ (by decide) (by sevt) (by sevt) (by sevt)
    (fun rec1 s5 => ?_)
  refine specR_ap2I ra hok2 hc2.ap dsT (vv dsMul) (vv dsTwo) (vv dsW) _ _ _ (by decide) (by sevt) (by sevt) (by sevt)
    (fun t s6 => ?_)
  refine specR_ap2I ra hok2 hc2.ap dsU (vv dsMod) (vv dsX) (vv dsTwo) _ _ _ (by decide) (by sevt) (by sevt) (by sevt)
    (fun mx s7 => ?_)
  refine specR_ap2I ra hok2 hc2.ap dsV (vv dsMod) (vv dsY) (vv dsTwo) _ _ _ (by decide) (by sevt) (by sevt) (by sevt)
    (fun my s8 => ?_)
  refine specR_ap2I ra hok2 hc2.ap dsW (vv dsMul) (vv dsU) (vv dsV) _ _ _ (by decide) (by sevt) (by sevt) (by sevt)
    (fun p s9 => ?_)
  refine specR_ap2I ra hok2 hc2.ap dsR1 (vv dsAdd) (vv dsT) (vv dsW) _ _ _ (by decide) (by sevt) (by sevt) (by sevt)
    (fun r1 s10 => ?_)
  refine specR_certEqP ra hok2 hc2 dsE1 dsR1 cx c r1 (by decide) (by sevt) (by sevt) (by sevt) (by sevt) (by sevt)
    (by decide) (fun e1 g3 s11 H3 hp3 => ?_)
  refine specR_certEqP ra (ctxOK_H hok H3) (by ctx_tr hc) dsE2 dsZ cx c _ (by decide) (by sevt) (by sevt) (by sevt)
    (by sevt) (by sevt) (by decide) (fun e2 g4 s12 H4 hp4 => ?_)
  exact st2_spec C hok H4 (hp1.trans (hp2.trans (hp3.trans hp4))) h1 e1 h2 e2 (by sevt) (by sevt) (by sevt) (by sevt)

theorem br_lor (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : CsCodes C) (s : AState)
    (Γ : Env) (cx : CertCtxA) (c : NIdx) (hE : CsEnv Γ cx c) :
    SpecR (σ := σ) (Inv C s Γ [] (ctxLocals ++ dsLocals)) (lorP C) s (certLor cx c) (PostSt C) := by
  obtain ⟨gC, gNT, gX, gY, gOne, gBle, gBool, gBT, gBF, gZ, gTwo, gMd, gDv, gAd, gMu, gSb⟩ := hE
  unfold lorP certLor certLorRhs twoEqsP certTwoEqs halvesP certHalves
  try simp only [bind_assoc]
  refine specR_guardP ra hok hc dsH1 dsOne dsX dsBT cx _ _ _ (by decide) gBle gBool gOne gX gBT (by decide)
    (fun h1 g1 s1 H1 hp1 => ?_)
  refine specR_guardP ra (ctxOK_H hok H1) (by ctx_tr hc) dsH2 dsOne dsX dsBF cx _ _ _ (by decide) (by sevt) (by sevt)
    (by sevt) (by sevt) (by sevt) (by decide) (fun h2 g2 s2 H2 hp2 => ?_)
  have hok2 := ctxOK_H hok H2
  have hc2 : CsCodes (ctxH C H2) := by ctx_tr hc
  refine specR_ap2I ra hok2 hc2.ap dsU (vv dsDiv) (vv dsX) (vv dsTwo) _ _ _ (by decide) (by sevt) (by sevt) (by sevt)
    (fun hx s3 => ?_)
  refine specR_ap2I ra hok2 hc2.ap dsV (vv dsDiv) (vv dsY) (vv dsTwo) _ _ _ (by decide) (by sevt) (by sevt) (by sevt)
    (fun hy s4 => ?_)
  refine specR_ap2I ra hok2 hc2.ap dsW (vv dsC) (vv dsU) (vv dsV) _ _ _ (by decide) (by sevt) (by sevt) (by sevt)
    (fun rec1 s5 => ?_)
  refine specR_ap2I ra hok2 hc2.ap dsT (vv dsMul) (vv dsTwo) (vv dsW) _ _ _ (by decide) (by sevt) (by sevt) (by sevt)
    (fun t2 s6 => ?_)
  refine specR_ap2I ra hok2 hc2.ap dsU (vv dsMod) (vv dsX) (vv dsTwo) _ _ _ (by decide) (by sevt) (by sevt) (by sevt)
    (fun mx s7 => ?_)
  refine specR_ap2I ra hok2 hc2.ap dsV (vv dsMod) (vv dsY) (vv dsTwo) _ _ _ (by decide) (by sevt) (by sevt) (by sevt)
    (fun my s8 => ?_)
  refine specR_ap2I ra hok2 hc2.ap dsW (vv dsAdd) (vv dsU) (vv dsV) _ _ _ (by decide) (by sevt) (by sevt) (by sevt)
    (fun a s9 => ?_)
  refine specR_ap2I ra hok2 hc2.ap dsG (vv dsMul) (vv dsU) (vv dsV) _ _ _ (by decide) (by sevt) (by sevt) (by sevt)
    (fun m s10 => ?_)
  refine specR_ap2I ra hok2 hc2.ap dsW (vv dsSub) (vv dsW) (vv dsG) _ _ _ (by decide) (by sevt) (by sevt) (by sevt)
    (fun sb s11 => ?_)
  refine specR_ap2I ra hok2 hc2.ap dsR1 (vv dsAdd) (vv dsT) (vv dsW) _ _ _ (by decide) (by sevt) (by sevt) (by sevt)
    (fun r1 s12 => ?_)
  refine specR_certEqP ra hok2 hc2 dsE1 dsR1 cx c r1 (by decide) (by sevt) (by sevt) (by sevt) (by sevt) (by sevt)
    (by decide) (fun e1 g3 s13 H3 hp3 => ?_)
  refine specR_certEqP ra (ctxOK_H hok H3) (by ctx_tr hc) dsE2 dsY cx c _ (by decide) (by sevt) (by sevt) (by sevt)
    (by sevt) (by sevt) (by decide) (fun e2 g4 s14 H4 hp4 => ?_)
  exact st2_spec C hok H4 (hp1.trans (hp2.trans (hp3.trans hp4))) h1 e1 h2 e2 (by sevt) (by sevt) (by sevt) (by sevt)

theorem br_xor (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : CsCodes C) (s : AState)
    (Γ : Env) (cx : CertCtxA) (c : NIdx) (hE : CsEnv Γ cx c) :
    SpecR (σ := σ) (Inv C s Γ [] (ctxLocals ++ dsLocals)) (xorP C) s (certXor cx c) (PostSt C) := by
  obtain ⟨gC, gNT, gX, gY, gOne, gBle, gBool, gBT, gBF, gZ, gTwo, gMd, gDv, gAd, gMu, gSb⟩ := hE
  unfold xorP certXor certXorRhs twoEqsP certTwoEqs halvesP certHalves
  try simp only [bind_assoc]
  refine specR_guardP ra hok hc dsH1 dsOne dsX dsBT cx _ _ _ (by decide) gBle gBool gOne gX gBT (by decide)
    (fun h1 g1 s1 H1 hp1 => ?_)
  refine specR_guardP ra (ctxOK_H hok H1) (by ctx_tr hc) dsH2 dsOne dsX dsBF cx _ _ _ (by decide) (by sevt) (by sevt)
    (by sevt) (by sevt) (by sevt) (by decide) (fun h2 g2 s2 H2 hp2 => ?_)
  have hok2 := ctxOK_H hok H2
  have hc2 : CsCodes (ctxH C H2) := by ctx_tr hc
  refine specR_ap2I ra hok2 hc2.ap dsU (vv dsDiv) (vv dsX) (vv dsTwo) _ _ _ (by decide) (by sevt) (by sevt) (by sevt)
    (fun hx s3 => ?_)
  refine specR_ap2I ra hok2 hc2.ap dsV (vv dsDiv) (vv dsY) (vv dsTwo) _ _ _ (by decide) (by sevt) (by sevt) (by sevt)
    (fun hy s4 => ?_)
  refine specR_ap2I ra hok2 hc2.ap dsW (vv dsC) (vv dsU) (vv dsV) _ _ _ (by decide) (by sevt) (by sevt) (by sevt)
    (fun rec1 s5 => ?_)
  refine specR_ap2I ra hok2 hc2.ap dsT (vv dsMul) (vv dsTwo) (vv dsW) _ _ _ (by decide) (by sevt) (by sevt) (by sevt)
    (fun t2 s6 => ?_)
  refine specR_ap2I ra hok2 hc2.ap dsU (vv dsMod) (vv dsX) (vv dsTwo) _ _ _ (by decide) (by sevt) (by sevt) (by sevt)
    (fun mx s7 => ?_)
  refine specR_ap2I ra hok2 hc2.ap dsV (vv dsMod) (vv dsY) (vv dsTwo) _ _ _ (by decide) (by sevt) (by sevt) (by sevt)
    (fun my s8 => ?_)
  refine specR_ap2I ra hok2 hc2.ap dsW (vv dsAdd) (vv dsU) (vv dsV) _ _ _ (by decide) (by sevt) (by sevt) (by sevt)
    (fun a s9 => ?_)
  refine specR_ap2I ra hok2 hc2.ap dsW (vv dsMod) (vv dsW) (vv dsTwo) _ _ _ (by decide) (by sevt) (by sevt) (by sevt)
    (fun md s10 => ?_)
  refine specR_ap2I ra hok2 hc2.ap dsR1 (vv dsAdd) (vv dsT) (vv dsW) _ _ _ (by decide) (by sevt) (by sevt) (by sevt)
    (fun r1 s11 => ?_)
  refine specR_certEqP ra hok2 hc2 dsE1 dsR1 cx c r1 (by decide) (by sevt) (by sevt) (by sevt) (by sevt) (by sevt)
    (by decide) (fun e1 g3 s12 H3 hp3 => ?_)
  refine specR_certEqP ra (ctxOK_H hok H3) (by ctx_tr hc) dsE2 dsY cx c _ (by decide) (by sevt) (by sevt) (by sevt)
    (by sevt) (by sevt) (by decide) (fun e2 g4 s13 H4 hp4 => ?_)
  exact st2_spec C hok H4 (hp1.trans (hp2.trans (hp3.trans hp4))) h1 e1 h2 e2 (by sevt) (by sevt) (by sevt) (by sevt)

theorem br_dmRest (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : CsCodes C)
    (s : AState) (Γ : Env) (cx : CertCtxA) (c : NIdx) (hE : CsEnv Γ cx c) (recRhs baseRhs : EIdx)
    (g1 : Γ.get dsR1 = some (Enc.idxW recRhs)) (g2 : Γ.get dsR2 = some (Enc.idxW baseRhs)) :
    SpecR (σ := σ) (Inv C s Γ [] (ctxLocals ++ dsLocals)) (dmRestP C) s (certDivModGuards cx c recRhs baseRhs)
      (PostSt C) := by
  obtain ⟨gC, gNT, gX, gY, gOne, gBle, gBool, gBT, gBF, gZ, gTwo, gMd, gDv, gAd, gMu, gSb⟩ := hE
  unfold dmRestP certDivModGuards certDivModEqs
  try simp only [bind_assoc]
  refine specR_guardP ra hok hc dsH1 dsY dsX dsBT cx _ _ _ (by decide) gBle gBool gY gX gBT (by decide)
    (fun h1 _ s1 H1 hp1 => ?_)
  refine specR_guardP ra (ctxOK_H hok H1) (by ctx_tr hc) dsH2 dsOne dsY dsBT cx _ _ _ (by decide) (by sevt) (by sevt)
    (by sevt) (by sevt) (by sevt) (by decide) (fun h2 _ s2 H2 hp2 => ?_)
  refine specR_guardP ra (ctxOK_H hok H2) (by ctx_tr hc) dsH3 dsY dsX dsBF cx _ _ _ (by decide) (by sevt) (by sevt)
    (by sevt) (by sevt) (by sevt) (by decide) (fun h3 _ s3 H3 hp3 => ?_)
  refine specR_guardP ra (ctxOK_H hok H3) (by ctx_tr hc) dsH4 dsOne dsY dsBF cx _ _ _ (by decide) (by sevt) (by sevt)
    (by sevt) (by sevt) (by sevt) (by decide) (fun h4 _ s4 H4 hp4 => ?_)
  refine specR_certEqP ra (ctxOK_H hok H4) (by ctx_tr hc) dsE1 dsR1 cx c _ (by decide) (by sevt) (by sevt) (by sevt)
    (by sevt) (by sevt) (by decide) (fun e1 _ s5 H5 hp5 => ?_)
  refine specR_certEqP ra (ctxOK_H hok H5) (by ctx_tr hc) dsE2 dsR2 cx c _ (by decide) (by sevt) (by sevt) (by sevt)
    (by sevt) (by sevt) (by decide) (fun e2 _ s6 H6 hp6 => ?_)
  exact st3_spec C hok H6 (hp1.trans (hp2.trans (hp3.trans (hp4.trans (hp5.trans hp6))))) h1 h2 h3 h4 e1 e2
    (by sevt) (by sevt) (by sevt) (by sevt) (by sevt) (by sevt)

theorem br_dm (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : CsCodes C) (s : AState)
    (Γ : Env) (cx : CertCtxA) (c : NIdx) (hE : CsEnv Γ cx c) :
    SpecR (σ := σ) (Inv C s Γ [] (ctxLocals ++ dsLocals)) (dmP C) s (certDivMod cx c) (PostSt C) := by
  have hE' := hE
  obtain ⟨gC, gNT, gX, gY, gOne, gBle, gBool, gBT, gBF, gZ, gTwo, gMd, gDv, gAd, gMu, gSb⟩ := hE'
  unfold dmP certDivMod certRecRhs
  try simp only [bind_assoc]
  refine specR_ap2I ra hok hc.ap dsU (vv dsSub) (vv dsX) (vv dsY) _ _ _ (by decide) (by sevt) (by sevt) (by sevt)
    (fun d s1 => ?_)
  refine specR_ap2I ra hok hc.ap dsR1 (vv dsC) (vv dsU) (vv dsY) _ _ _ (by decide) (by sevt) (by sevt) (by sevt)
    (fun st s2 => ?_)
  have hE2 : CsEnv ((dsR1, Enc.idxW st) :: (dsU, Enc.idxW d) :: Γ) cx c :=
    ⟨by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt,
      by sevt, by sevt, by sevt, by sevt⟩
  refine specR_ifI _ (boolW (c == cx.divN)) (by simp +decide [sev, Env.get_cons, gC, gDv]; exact eqIdx_w' _ _)
    (fun h => ?_) (fun h => ?_)
  · have e : (c == cx.divN) = true := by cases e : (c == cx.divN) <;> simp_all [boolW]
    simp only [e, ite_true, pinNatSucc, bind_assoc]
    unfold ldPin
    refine specR_pinAtI' hok PIN_NAT_SUCC (by decide) dsA (by decide) ?_
    refine specR_ap1I ra hok hc.ap dsR1 (vv dsA) (vv dsR1) _ _ (by decide) (by sevt) (by sevt) (fun rr s3 => ?_)
    refine specR_assignI dsR2 (vv dsZ) (Enc.idxW cx.z) (by decide) (by sevt) ?_
    try simp only [pure_bind]
    exact br_dmRest ra C hok hc s3 _ cx c ⟨by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt,
      by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt⟩ rr cx.z (by sevt) (by sevt)
  · have e : (c == cx.divN) = false := by cases e : (c == cx.divN) <;> simp_all [boolW]
    simp only [e, Bool.false_eq_true, ite_false, pure_bind]
    refine specR_assignI dsR2 (vv dsX) (Enc.idxW cx.x) (by decide) (by sevt) ?_
    exact br_dmRest ra C hok hc s2 _ cx c ⟨by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt,
      by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt, by sevt⟩ st cx.x (by sevt) (by sevt)

end

end ConPanqueque.T.Decl
