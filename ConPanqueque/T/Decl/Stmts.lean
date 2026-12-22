import ConPanqueque.T.Decl.Variants
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# The builders of the certificates' statements

One function for each generator of `CertGen.lean`: `strCertStmts()`, `ofListStmts(v)`, `charOfNatStmts(v)`,
`ofListBytes(v)`, and the byte operations' `byteSizeEqs()`, `byteGetEqs()`, `byteOfNatEqs()` and `byteSizeTy()`,
`byteGetTy()`, `byteOfNatTy()`.
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.Decl.Gen
open ConPanqueque.V.Enc

set_option autoImplicit false

def bdV := ofString "bd_v"
def fStrSt := ofString "strCertStmts"
def fOflSt := ofString "ofListStmts"
def fConSt := ofString "charOfNatStmts"
def fOflBy := ofString "ofListBytes"
def fSzE := ofString "byteSizeEqs"
def fGtE := ofString "byteGetEqs"
def fOnE := ofString "byteOfNatEqs"
def fSzT := ofString "byteSizeTy"
def fGtT := ofString "byteGetTy"
def fOnT := ofString "byteOfNatTy"

structure StmtCodes (C : Ctx) : Prop where
  gen : GenCodes C
  str : C.code.lookup fStrSt = some ([], bldBody C [] gStrStmts (outS C), .one)
  ofl : C.code.lookup fOflSt = some ([(bdV, .one)], bldBody C [bdV] (gOflStmts 0) (outS C), .one)
  con : C.code.lookup fConSt = some ([(bdV, .one)], bldBody C [bdV] (gConStmts 0) (outS C), .one)
  oflBy : C.code.lookup fOflBy = some ([(bdV, .one)], bldBody C [bdV] (gBytesEq 0) (fun p => outP C [p]), .one)
  szE : C.code.lookup fSzE = some ([], bldBody C [] gSizeEqs (outP C), .one)
  gtE : C.code.lookup fGtE = some ([], bldBody C [] gGetEqs (outP C), .one)
  onE : C.code.lookup fOnE = some ([], bldBody C [] gOnEqs (outP C), .one)
  szT : C.code.lookup fSzT = some ([], bldBody C [] (gArrow PIN_BYTE_ARRAY PIN_NAT) outE, .one)
  gtT : C.code.lookup fGtT = some ([], bldBody C [] gGetTy outE, .one)
  onT : C.code.lookup fOnT = some ([], bldBody C [] (gArrow PIN_NAT PIN_UINT8) outE, .one)

/-- Statement lists whose hypothesis lists are short. -/
def ShortSt (L : List (List EIdx × EIdx)) : Prop := ∀ st, st ∈ L → st.1.length < 2 ^ 62

theorem ats_len {rg : List EIdx} : ∀ {xs : List Nat} {es : List EIdx}, Ats rg xs es → xs.length = es.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => congrArg (· + 1) (ats_len h)

theorem short_of {rg : List EIdx} : ∀ {L : List StR} {E : List (List EIdx × EIdx)}, Rel2 (RelS rg) L E →
    (L.all fun x => decide (x.1.length < 100)) = true → ShortSt E
  | [], [], _, _ => fun _ h => by cases h
  | _ :: _, _ :: _, ⟨h1, h2⟩, ha => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ha
    intro st hst
    rcases List.mem_cons.mp hst with rfl | h
    · rw [← ats_len h1.1]; omega
    · exact short_of h2 ha.2 st h

theorem relStr_drop {rg : List EIdx} : ∀ {L : List StR} {E : List (Nat × List EIdx × EIdx)}, Rel2 (RelStr rg) L E →
    Rel2 (RelS rg) L (E.map dropV) ∧ ∀ st, st ∈ E → StrVars st
  | [], [], _ => ⟨trivial, fun _ h => by cases h⟩
  | _ :: _, _ :: _, ⟨h1, h2⟩ => by
    obtain ⟨i1, i2⟩ := relStr_drop h2
    refine ⟨⟨h1.1, i1⟩, fun st hst => ?_⟩
    rcases List.mem_cons.mp hst with rfl | h
    · exact h1.2
    · exact i2 st h

theorem oflStmts_short : ((gOflStmts 0 1).1.all fun x => decide (x.1.length < 100)) = true := by decide +kernel
theorem conStmts_short : ((gConStmts 0 1).1.all fun x => decide (x.1.length < 100)) = true := by decide +kernel
theorem strStmts_short : ((gStrStmts 0).1.all fun x => decide (x.1.length < 100)) = true := by decide +kernel

theorem opsP_H (C : Ctx) (H : List (BitVec 64)) (r : ProgHOL 64) : ∀ (L : List Op) (n : Nat), opsP (ctxH C H) n L r = opsP C n L r
  | [], _ => rfl
  | op :: L, n => by
    simp only [opsP, opsP_H C H r L (n + 1)]
    cases op <;> rfl

theorem bldBody_H {α : Type} (C : Ctx) (H : List (BitVec 64)) (ps : List MlS) (g : G α) (out : α → ProgHOL 64) :
    bldBody (ctxH C H) ps g out = bldBody C ps g out := by
  simp only [bldBody, opsP_H]; rfl

attribute [local irreducible] gStrStmts gOflStmts gConStmts gBytesEq gSizeEqs gGetEqs gOnEqs

section
variable {σ : Type}

theorem postQ_locals {α : Type} (C : Ctx) (Q : α → BitVec 64 → List (BitVec 64) → Prop) :
    ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)), PostQ C Q a w s' st → PostQ C Q a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', hp, hl, hsr⟩ => ⟨H', hp, hl, sr_of_eq hsr rfl rfl rfl rfl⟩

theorem specR_outS {α : Type} {C : Ctx} (hok : CtxOK C) {H0 H : List (BitVec 64)} (hp : H0 <+: H) {o N : Nat} {rg : List EIdx}
    {s : AState} {Γ : Env} (hr : RegsAt H o N rg) (hb : Γ.get gB = some (cellA C o)) {L : List StR}
    {E : List (List EIdx × EIdx)} (h : Rel2 (RelS rg) L E) {b : α} {Q : α → BitVec 64 → List (BitVec 64) → Prop}
    (hQ : ∀ w H', StList C.HB H' w E → Q b w H') :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ [] (ctxLocals ++ bL)) (outS C L) s (pure b) (PostQ (ctxH C H0) Q) := by
  unfold outS
  refine specR_stPI hok (fun x hx => List.mem_append_right _ hx) L E h H Γ _ hr hb (fun H' Γ' w hp' hw hl _ => ?_)
  exact specR_returnI _ w (by rw [sev_vv]; exact hw) (fun t ht => ⟨H', hp.trans hp', hQ w H' hl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

theorem specR_outP {α : Type} {C : Ctx} (hok : CtxOK C) {H0 H : List (BitVec 64)} (hp : H0 <+: H) {o N : Nat} {rg : List EIdx}
    {s : AState} {Γ : Env} (hr : RegsAt H o N rg) (hb : Γ.get gB = some (cellA C o)) {L : List (Nat × Nat)}
    {E : List (EIdx × EIdx)} (h : Rel2 (RelP rg) L E) {b : α} {Q : α → BitVec 64 → List (BitVec 64) → Prop}
    (hQ : ∀ w H', PairList C.HB H' w E → Q b w H') :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ [] (ctxLocals ++ bL)) (outP C L) s (pure b) (PostQ (ctxH C H0) Q) := by
  unfold outP
  refine specR_prPI hok (fun x hx => List.mem_append_right _ hx) L E h H Γ _ hr hb (fun H' Γ' w hp' hw hl _ => ?_)
  exact specR_returnI _ w (by rw [sev_vv]; exact hw) (fun t ht => ⟨H', hp.trans hp', hQ w H' hl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

/-- A builder without parameters. -/
theorem bld0_fn {α β : Type} (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hg : GenCodes C)
    (H : List (BitVec 64)) {f : MlS} (g : G α) (out : α → ProgHOL 64)
    (hc : C.code.lookup f = some ([], bldBody C [] g out, .one)) {m : AM β}
    {Q : List EIdx → α → β → Prop} (hsim : Sim C.pins [] g m Q) (hops : opsOK 0 (g 0).2 = true)
    (hN : (g 0).2.length < 2 ^ 32) {R : β → BitVec 64 → AState → PState σ → Prop}
    (hR : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)), R a w s' st → R a w s' { st with locals := L })
    (hout : ∀ (H' : List (BitVec 64)) (rg' : List EIdx) (s' : AState) (Γ' : Env) (b : β) (o : Nat), H <+: H' →
      RegsAt H' o (g 0).2.length rg' → Γ'.get gB = some (cellA C o) → Q rg' (g 0).1 b →
      SpecR (Inv (ctxH C H') s' Γ' [] (ctxLocals ++ bL)) (out (g 0).1) s' (pure b) R) :
    Fn (σ := σ) (ctxH C H) f [] m R := by
  refine fn_of [] _ hc (by decide) rfl (fun s => ?_)
  rw [← bldBody_H C H]
  refine bld_spec ra (ctxH C H) (ctxOK_H hok H) (by ctx_tr hg) [] [] rfl g out _ hsim hops (by simp; omega)
    (Knot.params_none _ bL [] _ (by decide) (by decide)) (fun i h => absurd h (by simp)) (by simp) s _ hR
    (fun H' rg' s' Γ' b o hp hr hb hq => hout H' rg' s' Γ' b o hp (by simpa using hr) hb hq)

/-- A builder with one parameter. -/
theorem bld1_fn {α β : Type} (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hg : GenCodes C)
    (H : List (BitVec 64)) {f : MlS} (g : G α) (out : α → ProgHOL 64)
    (hc : C.code.lookup f = some ([(bdV, .one)], bldBody C [bdV] g out, .one)) (v : EIdx) {m : AM β}
    {Q : List EIdx → α → β → Prop} (hsim : Sim C.pins [v] g m Q) (hops : opsOK 1 (g 1).2 = true)
    (hN : (g 1).2.length < 2 ^ 32) {R : β → BitVec 64 → AState → PState σ → Prop}
    (hR : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)), R a w s' st → R a w s' { st with locals := L })
    (hout : ∀ (H' : List (BitVec 64)) (rg' : List EIdx) (s' : AState) (Γ' : Env) (b : β) (o : Nat), H <+: H' →
      RegsAt H' o (1 + (g 1).2.length) rg' → Γ'.get gB = some (cellA C o) → Q rg' (g 1).1 b →
      SpecR (Inv (ctxH C H') s' Γ' [] (ctxLocals ++ bL)) (out (g 1).1) s' (pure b) R) :
    Fn (σ := σ) (ctxH C H) f [Enc.idxW v] m R := by
  refine fn_of [bdV] _ hc (by decide) rfl (fun s => ?_)
  rw [← bldBody_H C H]
  refine bld_spec ra (ctxH C H) (ctxOK_H hok H) (by ctx_tr hg) [bdV] [v] rfl g out _ hsim hops (by simp; omega)
    (Knot.params_none _ bL [bdV] _ (by decide) (by decide)) (fun i h h' => ?_) (by decide) s _ hR hout
  have : i = 0 := by simpa using h
  subst this; simp +decide [Env.get, ctxEnv]

theorem strSt_fn (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : StmtCodes C) (H : List (BitVec 64)) :
    Fn (σ := σ) (ctxH C H) fStrSt [] strCertStmts (PostQ (ctxH C H) (fun L w H' =>
      StList C.HB H' w (L.map dropV) ∧ (∀ st, st ∈ L → StrVars st) ∧ ShortSt (L.map dropV))) :=
  bld0_fn ra hok hc.gen H gStrStmts _ hc.str (sim_strStmts hok.pinsRel.1) strStmts_ok (by decide +kernel) (postQ_locals _ _)
    (fun _ _ _ _ _ _ hp hr hb hq => specR_outS hok hp hr hb (relStr_drop hq).1
      (fun _ _ h => ⟨h, (relStr_drop hq).2, short_of (relStr_drop hq).1 strStmts_short⟩))

theorem oflSt_fn (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : StmtCodes C) (H : List (BitVec 64))
    (v : EIdx) : Fn (σ := σ) (ctxH C H) fOflSt [Enc.idxW v] (ofListCertStmts v)
      (PostQ (ctxH C H) (fun L w H' => StList C.HB H' w L ∧ ShortSt L)) :=
  bld1_fn ra hok hc.gen H (gOflStmts 0) _ hc.ofl v (sim_oflStmts hok.pinsRel.1 rfl) oflStmts_ok (by decide +kernel) (postQ_locals _ _)
    (fun _ _ _ _ _ _ hp hr hb hq => specR_outS hok hp hr hb hq (fun _ _ h => ⟨h, short_of hq oflStmts_short⟩))

theorem conSt_fn (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : StmtCodes C) (H : List (BitVec 64))
    (v : EIdx) : Fn (σ := σ) (ctxH C H) fConSt [Enc.idxW v] (charOfNatCertStmts v)
      (PostQ (ctxH C H) (fun L w H' => StList C.HB H' w L ∧ ShortSt L)) :=
  bld1_fn ra hok hc.gen H (gConStmts 0) _ hc.con v (sim_conStmts hok.pinsRel.1 rfl) conStmts_ok (by decide +kernel) (postQ_locals _ _)
    (fun _ _ _ _ _ _ hp hr hb hq => specR_outS hok hp hr hb hq (fun _ _ h => ⟨h, short_of hq conStmts_short⟩))

theorem oflBy_fn (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : StmtCodes C) (H : List (BitVec 64))
    (v : EIdx) : Fn (σ := σ) (ctxH C H) fOflBy [Enc.idxW v] (ofListBytesEq v)
      (PostQ (ctxH C H) (fun p w H' => PairList C.HB H' w [p])) :=
  bld1_fn ra hok hc.gen H (gBytesEq 0) _ hc.oflBy v (sim_bytesEq hok.pinsRel.1 rfl) bytesEq_ok (by decide +kernel) (postQ_locals _ _)
    (fun _ _ _ _ _ _ hp hr hb hq => specR_outP hok hp hr hb (L := [(gBytesEq 0 1).1]) (E := [_]) ⟨hq, trivial⟩ (fun _ _ h => h))

/-- The byte operations' equations and types, by which operation the name is. -/
theorem szE_fn (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : StmtCodes C) (H : List (BitVec 64))
    (c : NIdx) (h : c = C.pins.names[PIN_BYTE_ARRAY_SIZE]!) :
    Fn (σ := σ) (ctxH C H) fSzE [] (byteOpEquations 0 c) (PostPL (ctxH C H)) :=
  bld0_fn ra hok hc.gen H gSizeEqs _ hc.szE (sim_sizeEqs hok.pinsRel.1 c h) sizeEqs_ok (by decide +kernel) (postPL_locals _)
    (fun _ _ _ _ _ _ hp hr hb hq => specR_outP hok hp hr hb hq (Q := fun L w H' => PairList C.HB H' w L) (fun _ _ h => h))

theorem gtE_fn (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : StmtCodes C) (H : List (BitVec 64))
    (c : NIdx) (h0 : (c == C.pins.names[PIN_BYTE_ARRAY_SIZE]!) = false) (h : c = C.pins.names[PIN_BYTE_ARRAY_GET_AS_NAT]!) :
    Fn (σ := σ) (ctxH C H) fGtE [] (byteOpEquations 0 c) (PostPL (ctxH C H)) :=
  bld0_fn ra hok hc.gen H gGetEqs _ hc.gtE (sim_getEqs hok.pinsRel.1 c h0 h) getEqs_ok (by decide +kernel) (postPL_locals _)
    (fun _ _ _ _ _ _ hp hr hb hq => specR_outP hok hp hr hb hq (Q := fun L w H' => PairList C.HB H' w L) (fun _ _ h => h))

theorem onE_fn (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : StmtCodes C) (H : List (BitVec 64))
    (c : NIdx) (h0 : (c == C.pins.names[PIN_BYTE_ARRAY_SIZE]!) = false)
    (h1 : (c == C.pins.names[PIN_BYTE_ARRAY_GET_AS_NAT]!) = false) (h : c = C.pins.names[PIN_UINT8_OF_NAT]!) :
    Fn (σ := σ) (ctxH C H) fOnE [] (byteOpEquations 0 c) (PostPL (ctxH C H)) :=
  bld0_fn ra hok hc.gen H gOnEqs _ hc.onE (sim_onEqs hok.pinsRel.1 c h0 h1 h) onEqs_ok (by decide +kernel) (postPL_locals _)
    (fun _ _ _ _ _ _ hp hr hb hq => specR_outP hok hp hr hb hq (Q := fun L w H' => PairList C.HB H' w L) (fun _ _ h => h))

theorem szT_fn (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : StmtCodes C) (H : List (BitVec 64))
    (c : NIdx) (h : c = C.pins.names[PIN_BYTE_ARRAY_SIZE]!) :
    Fn (σ := σ) (ctxH C H) fSzT [] (byteOpTy c) (PostK (ctxH C H)) :=
  bld0_fn ra hok hc.gen H _ _ hc.szT (sim_sizeTy hok.pinsRel.1 c h) (by decide +kernel) (by decide +kernel) (postK_locals _)
    (fun _ _ _ _ _ _ hp hr hb hq => specR_outE hp (by decide) hr hb hq)

theorem gtT_fn (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : StmtCodes C) (H : List (BitVec 64))
    (c : NIdx) (h0 : (c == C.pins.names[PIN_BYTE_ARRAY_SIZE]!) = false) (h : c = C.pins.names[PIN_BYTE_ARRAY_GET_AS_NAT]!) :
    Fn (σ := σ) (ctxH C H) fGtT [] (byteOpTy c) (PostK (ctxH C H)) :=
  bld0_fn ra hok hc.gen H _ _ hc.gtT (sim_getTy hok.pinsRel.1 c h0 h) (by decide +kernel) (by decide +kernel) (postK_locals _)
    (fun _ _ _ _ _ _ hp hr hb hq => specR_outE hp (by decide) hr hb hq)

theorem onT_fn (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : StmtCodes C) (H : List (BitVec 64))
    (c : NIdx) (h0 : (c == C.pins.names[PIN_BYTE_ARRAY_SIZE]!) = false)
    (h1 : (c == C.pins.names[PIN_BYTE_ARRAY_GET_AS_NAT]!) = false) :
    Fn (σ := σ) (ctxH C H) fOnT [] (byteOpTy c) (PostK (ctxH C H)) :=
  bld0_fn ra hok hc.gen H _ _ hc.onT (sim_onTy hok.pinsRel.1 c h0 h1) (by decide +kernel) (by decide +kernel) (postK_locals _)
    (fun _ _ _ _ _ _ hp hr hb hq => specR_outE hp (by decide) hr hb hq)

end

end ConPanqueque.T.Decl
