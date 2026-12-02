import ConPanqueque.T.Decl.DmEq
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# The division family's pinned certificate statements (`divModCertStmts`)

The twenty-one context handles (`certCtx`), then the seven-way dispatch; every intern in the twin's order.
The statements are built in the value heap as a `StList`.
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.WC
open ConPanqueque.V.Enc

def dsC := ofString "ds_c"
def dsNT := ofString "ds_nt"
def dsX := ofString "ds_x"
def dsY := ofString "ds_y"
def dsOne := ofString "ds_one"
def dsBle := ofString "ds_ble"
def dsBool := ofString "ds_bool"
def dsBT := ofString "ds_bt"
def dsBF := ofString "ds_bf"
def dsZ := ofString "ds_z"
def dsTwo := ofString "ds_two"
def dsMod := ofString "ds_mod"
def dsDiv := ofString "ds_div"
def dsAdd := ofString "ds_add"
def dsMul := ofString "ds_mul"
def dsSub := ofString "ds_sub"
def dsGcd := ofString "ds_gcd"
def dsSl := ofString "ds_sl"
def dsSr := ofString "ds_sr"
def dsLand := ofString "ds_land"
def dsLor := ofString "ds_lor"
def dsXor := ofString "ds_xor"
def dsA := ofString "ds_a"
def dsM := ofString "ds_m"
def dsT := ofString "ds_t"
def dsG := ofString "ds_g"
def dsU := ofString "ds_u"
def dsV := ofString "ds_v"
def dsW := ofString "ds_w"
def dsH1 := ofString "ds_h1"
def dsH2 := ofString "ds_h2"
def dsH3 := ofString "ds_h3"
def dsH4 := ofString "ds_h4"
def dsR1 := ofString "ds_r1"
def dsR2 := ofString "ds_r2"
def dsE1 := ofString "ds_e1"
def dsE2 := ofString "ds_e2"
def dsP := ofString "ds_p"
def dsQ := ofString "ds_q"
def dsP2 := ofString "ds_p2"
def dsQ2 := ofString "ds_q2"
def dsP3 := ofString "ds_p3"
def dsP4 := ofString "ds_p4"
def dsQ3 := ofString "ds_q3"
def fCs := ofString "divModCertStmts"
def dsLocals : List MlS := [dsNT, dsX, dsY, dsOne, dsBle, dsBool, dsBT, dsBF, dsZ, dsTwo, dsMod, dsDiv, dsAdd, dsMul,
  dsSub, dsGcd, dsSl, dsSr, dsLand, dsLor, dsXor, dsA, dsM, dsT, dsG, dsU, dsV, dsW, dsH1, dsH2, dsH3, dsH4, dsR1,
  dsR2, dsE1, dsE2, dsP, dsQ, dsP2, dsQ2, dsP3, dsP4, dsQ3]

def ap2P (x f a b : MlS) (k : ProgHOL 64) : ProgHOL 64 := callX x fAp2 [vv f, vv a, vv b] k

/-- `x := ble a b = r`. -/
def certGuardP (x a b r : MlS) (k : ProgHOL 64) : ProgHOL 64 :=
  ap2P dsG dsBle a b <| callX x fEq1 [vv dsBool, vv dsG, vv r] k

/-- `x := c x y = rhs`. -/
def certEqP (x rhs : MlS) (k : ProgHOL 64) : ProgHOL 64 :=
  ap2P dsG dsC dsX dsY <| callX x fEq1 [vv dsNT, vv dsG, vv rhs] k

/-- `x := c (x / 2) (y / 2)`. -/
def halvesP (x : MlS) (k : ProgHOL 64) : ProgHOL 64 :=
  ap2P dsU dsDiv dsX dsTwo <| ap2P dsV dsDiv dsY dsTwo <| ap2P x dsC dsU dsV k

/-- The list `[([h1], e1), ([h2], e2)]`. -/
def st2P (C : Ctx) : ProgHOL 64 :=
  alloc2 C dsP (vv dsH2) (.const 0) <| alloc3 C dsQ (vv dsP) (vv dsE2) (.const 0) <|
  alloc2 C dsP2 (vv dsH1) (.const 0) <| alloc3 C dsQ2 (vv dsP2) (vv dsE1) (vv dsQ) <| .return (vv dsQ2)

/-- The list `[([h1, h2], e1), ([h3], e2), ([h4], e2)]`. -/
def st3P (C : Ctx) : ProgHOL 64 :=
  alloc2 C dsP (vv dsH4) (.const 0) <| alloc3 C dsQ (vv dsP) (vv dsE2) (.const 0) <|
  alloc2 C dsP2 (vv dsH3) (.const 0) <| alloc3 C dsQ2 (vv dsP2) (vv dsE2) (vv dsQ) <|
  alloc2 C dsP3 (vv dsH2) (.const 0) <| alloc2 C dsP4 (vv dsH1) (vv dsP3) <|
  alloc3 C dsQ3 (vv dsP4) (vv dsE1) (vv dsQ2) <| .return (vv dsQ3)

def twoEqsP (C : Ctx) (r1 r2 : MlS) : ProgHOL 64 := certEqP dsE1 r1 <| certEqP dsE2 r2 <| st2P C

def gcdP (C : Ctx) : ProgHOL 64 :=
  certGuardP dsH1 dsOne dsX dsBT <| certGuardP dsH2 dsOne dsX dsBF <| ap2P dsG dsMod dsY dsX <| ap2P dsR1 dsC dsG dsX <|
  twoEqsP C dsR1 dsY

def certSlP (C : Ctx) : ProgHOL 64 :=
  certGuardP dsH1 dsOne dsY dsBT <| certGuardP dsH2 dsOne dsY dsBF <| ap2P dsU dsMul dsTwo dsX <| ap2P dsV dsSub dsY dsOne <|
  ap2P dsR1 dsC dsU dsV <| twoEqsP C dsR1 dsX

def srP (C : Ctx) : ProgHOL 64 :=
  certGuardP dsH1 dsOne dsY dsBT <| certGuardP dsH2 dsOne dsY dsBF <| ap2P dsV dsSub dsY dsOne <| ap2P dsU dsC dsX dsV <|
  ap2P dsR1 dsDiv dsU dsTwo <| twoEqsP C dsR1 dsX

def landP (C : Ctx) : ProgHOL 64 :=
  certGuardP dsH1 dsOne dsX dsBT <| certGuardP dsH2 dsOne dsX dsBF <| halvesP dsW <| ap2P dsT dsMul dsTwo dsW <|
  ap2P dsU dsMod dsX dsTwo <| ap2P dsV dsMod dsY dsTwo <| ap2P dsW dsMul dsU dsV <| ap2P dsR1 dsAdd dsT dsW <|
  twoEqsP C dsR1 dsZ

def lorP (C : Ctx) : ProgHOL 64 :=
  certGuardP dsH1 dsOne dsX dsBT <| certGuardP dsH2 dsOne dsX dsBF <| halvesP dsW <| ap2P dsT dsMul dsTwo dsW <|
  ap2P dsU dsMod dsX dsTwo <| ap2P dsV dsMod dsY dsTwo <| ap2P dsW dsAdd dsU dsV <| ap2P dsG dsMul dsU dsV <|
  ap2P dsW dsSub dsW dsG <| ap2P dsR1 dsAdd dsT dsW <| twoEqsP C dsR1 dsY

def xorP (C : Ctx) : ProgHOL 64 :=
  certGuardP dsH1 dsOne dsX dsBT <| certGuardP dsH2 dsOne dsX dsBF <| halvesP dsW <| ap2P dsT dsMul dsTwo dsW <|
  ap2P dsU dsMod dsX dsTwo <| ap2P dsV dsMod dsY dsTwo <| ap2P dsW dsAdd dsU dsV <| ap2P dsW dsMod dsW dsTwo <|
  ap2P dsR1 dsAdd dsT dsW <| twoEqsP C dsR1 dsY

def dmRestP (C : Ctx) : ProgHOL 64 :=
  certGuardP dsH1 dsY dsX dsBT <| certGuardP dsH2 dsOne dsY dsBT <| certGuardP dsH3 dsY dsX dsBF <| certGuardP dsH4 dsOne dsY dsBF <|
  certEqP dsE1 dsR1 <| certEqP dsE2 dsR2 <| st3P C

def dmP (C : Ctx) : ProgHOL 64 :=
  ap2P dsU dsSub dsX dsY <| ap2P dsR1 dsC dsU dsY <|
  .ite (.cmp .equal (vv dsC) (vv dsDiv))
    (ldPin C dsA PIN_NAT_SUCC <| callX dsR1 fAp1 [vv dsA, vv dsR1] <| .seq (.assign .local dsR2 (vv dsZ)) (dmRestP C))
    (.seq (.assign .local dsR2 (vv dsX)) (dmRestP C))

def dispP (C : Ctx) : ProgHOL 64 :=
  .ite (.cmp .equal (vv dsC) (vv dsGcd)) (gcdP C) <|
  .ite (.cmp .equal (vv dsC) (vv dsSl)) (certSlP C) <|
  .ite (.cmp .equal (vv dsC) (vv dsSr)) (srP C) <|
  .ite (.cmp .equal (vv dsC) (vv dsLand)) (landP C) <|
  .ite (.cmp .equal (vv dsC) (vv dsLor)) (lorP C) <|
  .ite (.cmp .equal (vv dsC) (vv dsXor)) (xorP C) <| dmP C

def csBody (C : Ctx) : ProgHOL 64 := prologue dsLocals <|
  ldPin C dsA PIN_NAT <| ldEm C dsM <| callX dsNT fInternConst [vv dsA, vv dsM] <|
  ldPin C dsA PIN_NAT <| ldEm C dsM <| callX dsT fInternConst [vv dsA, vv dsM] <|
    callX dsX fInternFVar [vv dsT, .const 0] <|
  ldPin C dsA PIN_NAT <| ldEm C dsM <| callX dsT fInternConst [vv dsA, vv dsM] <|
    callX dsY fInternFVar [vv dsT, .const 1] <|
  ldPin C dsU PIN_NAT_SUCC <| ldPin C dsA PIN_NAT_ZERO <| ldEm C dsM <| callX dsT fInternConst [vv dsA, vv dsM] <|
    callX dsOne fAp1 [vv dsU, vv dsT] <|
  ldPin C dsBle PIN_NAT_BLE <|
  ldPin C dsA PIN_BOOL <| ldEm C dsM <| callX dsBool fInternConst [vv dsA, vv dsM] <|
  ldPin C dsA PIN_BOOL_TRUE <| ldEm C dsM <| callX dsBT fInternConst [vv dsA, vv dsM] <|
  ldPin C dsA PIN_BOOL_FALSE <| ldEm C dsM <| callX dsBF fInternConst [vv dsA, vv dsM] <|
  ldPin C dsA PIN_NAT_ZERO <| ldEm C dsM <| callX dsZ fInternConst [vv dsA, vv dsM] <|
  ldPin C dsU PIN_NAT_SUCC <| callX dsTwo fAp1 [vv dsU, vv dsOne] <|
  ldPin C dsMod PIN_NAT_MOD <| ldPin C dsDiv PIN_NAT_DIV <| ldPin C dsAdd PIN_NAT_ADD <| ldPin C dsMul PIN_NAT_MUL <|
  ldPin C dsSub PIN_NAT_SUB <| ldPin C dsGcd PIN_NAT_GCD <| ldPin C dsSl PIN_NAT_SHIFT_LEFT <|
  ldPin C dsSr PIN_NAT_SHIFT_RIGHT <| ldPin C dsLand PIN_NAT_LAND <| ldPin C dsLor PIN_NAT_LOR <|
  ldPin C dsXor PIN_NAT_XOR <| dispP C

structure CsCodes (C : Ctx) : Prop where
  ap : ApCodes C
  e1 : Eq1Codes C
  eq1 : C.code.lookup fEq1 = some (eq1Params.map (fun p => (p, ShapeHOL.one)), eq1Body C, .one)
  fv : C.code.lookup fInternFVar = some ([(lEty, .one), (lIw, .one)], fvarBody, .one)

section
variable {σ : Type}

def PostSt (C : Ctx) (L : List (List EIdx × EIdx)) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H', C.H <+: H' ∧ StList C.HB H' w L ∧ SR (ctxH C H') s' st

theorem postSt_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostSt C a w s' st → PostSt C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', hp, hl, hsr⟩ => ⟨H', hp, hl, sr_of_eq hsr rfl rfl rfl rfl⟩

/-- The context's locals. -/
structure CsEnv (Γ : Env) (cx : CertCtxA) (c : NIdx) : Prop where
  c : Γ.get dsC = some (Enc.idxW c)
  nt : Γ.get dsNT = some (Enc.idxW cx.natTy)
  x : Γ.get dsX = some (Enc.idxW cx.x)
  y : Γ.get dsY = some (Enc.idxW cx.y)
  one : Γ.get dsOne = some (Enc.idxW cx.one)
  ble : Γ.get dsBle = some (Enc.idxW cx.bleN)
  bool : Γ.get dsBool = some (Enc.idxW cx.boolTy)
  bt : Γ.get dsBT = some (Enc.idxW cx.bT)
  bf : Γ.get dsBF = some (Enc.idxW cx.bF)
  z : Γ.get dsZ = some (Enc.idxW cx.z)
  two : Γ.get dsTwo = some (Enc.idxW cx.two)
  md : Γ.get dsMod = some (Enc.idxW cx.modN)
  dv : Γ.get dsDiv = some (Enc.idxW cx.divN)
  ad : Γ.get dsAdd = some (Enc.idxW cx.addN)
  mu : Γ.get dsMul = some (Enc.idxW cx.mulN)
  sb : Γ.get dsSub = some (Enc.idxW cx.subN)

macro "sevt" : tactic => `(tactic| first | (simp +decide [sev, Env.get_cons, *]; done) | (simp +decide [sev, Env.get_cons, *]; rfl))

/-- The two-statement list. -/
theorem st2_spec (C : Ctx) (hok : CtxOK C) {s : AState} {Γ : Env} (H : List (BitVec 64)) (hp : C.H <+: H)
    (a1 b1 a2 b2 : EIdx) (g1 : Γ.get dsH1 = some (Enc.idxW a1)) (g2 : Γ.get dsE1 = some (Enc.idxW b1))
    (g3 : Γ.get dsH2 = some (Enc.idxW a2)) (g4 : Γ.get dsE2 = some (Enc.idxW b2)) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ [] (ctxLocals ++ dsLocals)) (st2P C) s (pure [([a1], b1), ([a2], b2)])
      (PostSt C) := by
  unfold st2P
  refine specR_alloc2I (ctxOK_H hok H) dsP (vv dsH2) (.const 0) (Enc.idxW a2) 0 (by decide) (fun _ => by sevt)
    (fun _ => rfl) (fun H1 ws1 hp1 hws1 => ?_)
  obtain ⟨k0, k1⟩ := img2_get H1 ws1 (Enc.idxW a2) 0 hws1
  have q1 := (hp1 : H <+: H1).trans (img2_prefix H1 ws1 (Enc.idxW a2) 0 hws1)
  refine specR_alloc3I (ctxOK_H hok _) dsQ (vv dsP) (vv dsE2) (.const 0) (cellA C H1.length) (Enc.idxW b2) 0
    (by decide) (fun _ => by sevt) (fun _ => by sevt) (fun _ => rfl) (fun H2 ws2 hp2 hws2 => ?_)
  obtain ⟨m0, m1, m2⟩ := img3_get H2 ws2 (cellA C H1.length) (Enc.idxW b2) 0 hws2
  have q2 := (hp2 : _ <+: H2).trans (img3_prefix H2 ws2 (cellA C H1.length) (Enc.idxW b2) 0 hws2)
  refine specR_alloc2I (ctxOK_H hok _) dsP2 (vv dsH1) (.const 0) (Enc.idxW a1) 0 (by decide) (fun _ => by sevt)
    (fun _ => rfl) (fun H3 ws3 hp3 hws3 => ?_)
  obtain ⟨n0, n1⟩ := img2_get H3 ws3 (Enc.idxW a1) 0 hws3
  have q3 := (hp3 : _ <+: H3).trans (img2_prefix H3 ws3 (Enc.idxW a1) 0 hws3)
  refine specR_alloc3I (ctxOK_H hok _) dsQ2 (vv dsP2) (vv dsE1) (vv dsQ) (cellA C H3.length) (Enc.idxW b1)
    (cellA C H2.length) (by decide) (fun _ => by sevt) (fun _ => by sevt) (fun _ => by sevt) (fun H4 ws4 hp4 hws4 => ?_)
  obtain ⟨p0, p1, p2⟩ := img3_get H4 ws4 (cellA C H3.length) (Enc.idxW b1) (cellA C H2.length) hws4
  have q4 := (hp4 : _ <+: H4).trans (img3_prefix H4 ws4 (cellA C H3.length) (Enc.idxW b1) (cellA C H2.length) hws4)
  have r24 := q3.trans q4
  have r14 := q2.trans r24
  refine specR_returnI _ (cellA C H4.length) (by simp [sev, Env.get_cons]; rfl) (fun t ht => ⟨_, hp.trans (q1.trans r14),
    ⟨H4.length, cellA C H3.length, cellA C H2.length, rfl, p0,
      ⟨H3.length, 0, rfl, get_prefix n0 q4, get_prefix n1 q4, rfl⟩, p1, p2,
      ⟨H2.length, cellA C H1.length, 0, rfl, get_prefix m0 r24,
        ⟨H1.length, 0, rfl, get_prefix k0 r14, get_prefix k1 r14, rfl⟩, get_prefix m1 r24, get_prefix m2 r24, rfl⟩⟩,
    sr_of_eq ht.sr rfl rfl rfl rfl⟩)

/-- The three-statement list. -/
theorem st3_spec (C : Ctx) (hok : CtxOK C) {s : AState} {Γ : Env} (H : List (BitVec 64)) (hp : C.H <+: H)
    (h1 h2 h3 h4 e1 e2 : EIdx) (g1 : Γ.get dsH1 = some (Enc.idxW h1)) (g2 : Γ.get dsH2 = some (Enc.idxW h2))
    (g3 : Γ.get dsH3 = some (Enc.idxW h3)) (g4 : Γ.get dsH4 = some (Enc.idxW h4))
    (g5 : Γ.get dsE1 = some (Enc.idxW e1)) (g6 : Γ.get dsE2 = some (Enc.idxW e2)) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ [] (ctxLocals ++ dsLocals)) (st3P C) s
      (pure [([h1, h2], e1), ([h3], e2), ([h4], e2)]) (PostSt C) := by
  unfold st3P
  refine specR_alloc2I (ctxOK_H hok H) dsP (vv dsH4) (.const 0) (Enc.idxW h4) 0 (by decide) (fun _ => by sevt)
    (fun _ => rfl) (fun H1 ws1 hp1 hws1 => ?_)
  obtain ⟨k0, k1⟩ := img2_get H1 ws1 (Enc.idxW h4) 0 hws1
  have q1 := (hp1 : H <+: H1).trans (img2_prefix H1 ws1 (Enc.idxW h4) 0 hws1)
  refine specR_alloc3I (ctxOK_H hok _) dsQ (vv dsP) (vv dsE2) (.const 0) (cellA C H1.length) (Enc.idxW e2) 0
    (by decide) (fun _ => by sevt) (fun _ => by sevt) (fun _ => rfl) (fun H2 ws2 hp2 hws2 => ?_)
  obtain ⟨m0, m1, m2⟩ := img3_get H2 ws2 (cellA C H1.length) (Enc.idxW e2) 0 hws2
  have q2 := (hp2 : _ <+: H2).trans (img3_prefix H2 ws2 (cellA C H1.length) (Enc.idxW e2) 0 hws2)
  refine specR_alloc2I (ctxOK_H hok _) dsP2 (vv dsH3) (.const 0) (Enc.idxW h3) 0 (by decide) (fun _ => by sevt)
    (fun _ => rfl) (fun H3 ws3 hp3 hws3 => ?_)
  obtain ⟨n0, n1⟩ := img2_get H3 ws3 (Enc.idxW h3) 0 hws3
  have q3 := (hp3 : _ <+: H3).trans (img2_prefix H3 ws3 (Enc.idxW h3) 0 hws3)
  refine specR_alloc3I (ctxOK_H hok _) dsQ2 (vv dsP2) (vv dsE2) (vv dsQ) (cellA C H3.length) (Enc.idxW e2)
    (cellA C H2.length) (by decide) (fun _ => by sevt) (fun _ => by sevt) (fun _ => by sevt) (fun H4 ws4 hp4 hws4 => ?_)
  obtain ⟨p0, p1, p2⟩ := img3_get H4 ws4 (cellA C H3.length) (Enc.idxW e2) (cellA C H2.length) hws4
  have q4 := (hp4 : _ <+: H4).trans (img3_prefix H4 ws4 (cellA C H3.length) (Enc.idxW e2) (cellA C H2.length) hws4)
  refine specR_alloc2I (ctxOK_H hok _) dsP3 (vv dsH2) (.const 0) (Enc.idxW h2) 0 (by decide) (fun _ => by sevt)
    (fun _ => rfl) (fun H5 ws5 hp5 hws5 => ?_)
  obtain ⟨u0, u1⟩ := img2_get H5 ws5 (Enc.idxW h2) 0 hws5
  have q5 := (hp5 : _ <+: H5).trans (img2_prefix H5 ws5 (Enc.idxW h2) 0 hws5)
  refine specR_alloc2I (ctxOK_H hok _) dsP4 (vv dsH1) (vv dsP3) (Enc.idxW h1) (cellA C H5.length) (by decide)
    (fun _ => by sevt) (fun _ => by sevt) (fun H6 ws6 hp6 hws6 => ?_)
  obtain ⟨v0, v1⟩ := img2_get H6 ws6 (Enc.idxW h1) (cellA C H5.length) hws6
  have q6 := (hp6 : _ <+: H6).trans (img2_prefix H6 ws6 (Enc.idxW h1) (cellA C H5.length) hws6)
  refine specR_alloc3I (ctxOK_H hok _) dsQ3 (vv dsP4) (vv dsE1) (vv dsQ2) (cellA C H6.length) (Enc.idxW e1)
    (cellA C H4.length) (by decide) (fun _ => by sevt) (fun _ => by sevt) (fun _ => by sevt) (fun H7 ws7 hp7 hws7 => ?_)
  obtain ⟨x0, x1, x2⟩ := img3_get H7 ws7 (cellA C H6.length) (Enc.idxW e1) (cellA C H4.length) hws7
  have q7 := (hp7 : _ <+: H7).trans (img3_prefix H7 ws7 (cellA C H6.length) (Enc.idxW e1) (cellA C H4.length) hws7)
  have r67 := q7
  have r57 := q6.trans q7
  have r47 := q5.trans r57
  have r37 := q4.trans r47
  have r27 := q3.trans r37
  have r17 := q2.trans r27
  refine specR_returnI _ (cellA C H7.length) (by simp [sev, Env.get_cons]; rfl) (fun t ht => ⟨_, hp.trans (q1.trans r17),
    ⟨H7.length, cellA C H6.length, cellA C H4.length, rfl, x0,
      ⟨H6.length, cellA C H5.length, rfl, get_prefix v0 r67, get_prefix v1 r67,
        ⟨H5.length, 0, rfl, get_prefix u0 r57, get_prefix u1 r57, rfl⟩⟩, x1, x2,
      ⟨H4.length, cellA C H3.length, cellA C H2.length, rfl, get_prefix p0 r47,
        ⟨H3.length, 0, rfl, get_prefix n0 r37, get_prefix n1 r37, rfl⟩, get_prefix p1 r47, get_prefix p2 r47,
        ⟨H2.length, cellA C H1.length, 0, rfl, get_prefix m0 r27,
          ⟨H1.length, 0, rfl, get_prefix k0 r17, get_prefix k1 r17, rfl⟩, get_prefix m1 r27, get_prefix m2 r27, rfl⟩⟩⟩,
    sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Decl
