import ConPanqueque.T.Decl.Gates
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# The byte array operations' gate

`byteOpAt2(c, n, ty)` reads what `checkByteOpAtFe2` reads, at the environment without the definition `c` (whose
number of level parameters is `n` and type `ty`): `byteOpGuard(c)`, then `byteOpStored(c, n, ty)`.  It stops if
`c` is one of the names it reads.  `byteOpAt(c, v)` checks the towers and the equations at the value `v`.
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.Decl.Gen ConPanqueque.T.Str
open ConPanqueque.V.Enc

set_option autoImplicit false

/-- `if c is pin i then a else b`. -/
def ifPin (C : Ctx) (i : Nat) (a b : ProgHOL 64) : ProgHOL 64 :=
  ldP C gtK i <| .ite (.cmp .equal (vv gtC) (vv gtK)) a b

def byteReadL : List Nat := bytePinL ++ [PIN_BIT_VEC, PIN_FIN, PIN_NAT_MOD]

def bogBody (C : Ctx) : ProgHOL 64 := prologue (gtK :: egL) <|
  ifPin C PIN_BYTE_ARRAY_SIZE (callX egR fBao [] (.return (vv egR))) <|
  ifPin C PIN_BYTE_ARRAY_GET_AS_NAT (callG fBao <| itSsP C [PIN_BIT_VEC, PIN_FIN] ret1) <|
  callG fNlo <| it0P C PIN_UINT8 6 shSort <| itSsP C [PIN_BIT_VEC, PIN_FIN, PIN_NAT_MOD] ret1

def bosParams : List MlS := [gtC, gtN, gtT]
def bosRet : ProgHOL 64 := .return (.op .and [.cmp .equal (vv gtN) (.const 0), .cmp .equal (vv gtT) (vv gtX)])
def bosBody (C : Ctx) : ProgHOL 64 := prologue [gtK, gtX] <|
  ifPin C PIN_BYTE_ARRAY_SIZE (callX gtX fSzT [] bosRet) <|
  ifPin C PIN_BYTE_ARRAY_GET_AS_NAT (callX gtX fGtT [] bosRet) (callX gtX fOnT [] bosRet)

/-- Stop if the name in `gtC` is one of the pins. -/
def neL (C : Ctx) (l : List Nat) (rest : ProgHOL 64) : ProgHOL 64 := l.foldr (fun i r => ifPin C i hang r) rest

def bo2Body (C : Ctx) : ProgHOL 64 := prologue [gtK, gtX] <|
  neL C byteReadL <| callX gtX fBog [vv gtC] <| orF gtX <|
  callX gtX fBos [vv gtC, vv gtN, vv gtT] (.return (vv gtX))

def boaParams : List MlS := [gtC, gtV]
def boaRest : ProgHOL 64 :=
  callX gtX gSubs [vv gtC, vv gtV, vv gtX] <| callX gtX fCeq [vv gtX, .const 3] <| orStop gtX (.return (.const 0))
def boaBody (C : Ctx) : ProgHOL 64 := prologue [gtK, gtX] <|
  callX gtX fOtw [vv gtC] <| orStop gtX <|
  ifPin C PIN_BYTE_ARRAY_SIZE (callX gtX fSzE [] boaRest) <|
  ifPin C PIN_BYTE_ARRAY_GET_AS_NAT (callX gtX fGtE [] boaRest) (callX gtX fOnE [] boaRest)

structure ByteCodes (C : Ctx) : Prop where
  g : GateCodes C
  bog : C.code.lookup fBog = some ([(gtC, .one)], bogBody C, .one)
  bos : C.code.lookup fBos = some (bosParams.map (fun p => (p, ShapeHOL.one)), bosBody C, .one)
  bo2 : C.code.lookup fBo2 = some (bosParams.map (fun p => (p, ShapeHOL.one)), bo2Body C, .one)
  boa : C.code.lookup fBoa = some (boaParams.map (fun p => (p, ShapeHOL.one)), boaBody C, .one)

/-- The name is one of the three operations. -/
def ByteOp (C : Ctx) (c : NIdx) : Prop := c = C.pins.names[PIN_BYTE_ARRAY_SIZE]! ∨
  c = C.pins.names[PIN_BYTE_ARRAY_GET_AS_NAT]! ∨ c = C.pins.names[PIN_UINT8_OF_NAT]!

macro "benv" : tactic => `(tactic| (
  simp +decide [sev, Env.get, ctxEnv, bosParams, boaParams] <;> try rfl))

section
variable {σ : Type}

theorem specR_ifPin {α : Type} {C : Ctx} (hok : CtxOK C) {H : List (BitVec 64)} {s : AState} {Γ : Env} {M : Mem}
    {D : List MlS} (hD : gtK ∈ D) (i : Nat) (hi : i < pinCount) {a b : ProgHOL 64} {m : AM α}
    {R : α → BitVec 64 → AState → PState σ → Prop} (c : NIdx) (hg : Γ.get gtC = some (Enc.idxW c))
    (h1 : (c == C.pins.names[i]!) = true → SpecR (Inv (ctxH C H) s ((gtK, Enc.idxW C.pins.names[i]!) :: Γ) M D) a s m R)
    (h2 : (c == C.pins.names[i]!) = false → SpecR (Inv (ctxH C H) s ((gtK, Enc.idxW C.pins.names[i]!) :: Γ) M D) b s m R) :
    SpecR (Inv (ctxH C H) s Γ M D) (ifPin C i a b) s m R := by
  refine specR_ldPI (C := ctxH C H) gtK hD i _ (name_cell (ctxOK_H hok H) i hi) ?_
  exact specR_boolI _ (c == C.pins.names[i]!) (sev_eqB (v1 := Enc.idxW c) (v2 := Enc.idxW C.pins.names[i]!)
    (by rw [sev_vv, get_cons_ne (by decide)]; exact hg) (by rw [sev_vv]; exact get_cons_eq) (idx_eqB _ _)) h1 h2

/-- Twin side: the first pins of a function are read. -/
theorem names_len {C : Ctx} (fe' : IFEnv) (l : List Nat) (he : AgreeOn C fe' l) :
    namesStored fe' (l.map fun i => C.pins.names[i]!) = namesStored C.fe (l.map fun i => C.pins.names[i]!) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, namesStored]
    rw [he i List.mem_cons_self, ih (he.sub fun x hx => List.mem_cons_of_mem _ hx)]

theorem stored2 (fe : IFEnv) (a b : NIdx) :
    namesStored fe [a, b] = ((fe.find? a).isSome && (fe.find? b).isSome) := by
  simp only [namesStored]; cases fe.find? a <;> cases fe.find? b <;> rfl
theorem stored3 (fe : IFEnv) (a b c : NIdx) :
    namesStored fe [a, b, c] = ((fe.find? a).isSome && (fe.find? b).isSome && (fe.find? c).isSome) := by
  simp only [namesStored]; cases fe.find? a <;> cases fe.find? b <;> cases fe.find? c <;> rfl

theorem ite_not_pure (b : Bool) : (if (!b) = true then (pure false : AM Bool) else pure true) = pure b := by cases b <;> rfl

theorem stringTyOk_run {C : Ctx} (hok : CtxOK C) {s : AState} (hp : s.pins = C.pins) (ci : Option IConstantInfo) :
    ∃ b, stringTyOk ci s = .ok (b, s) := by
  cases ci with
  | none => exact ⟨false, rfl⟩
  | some ci => exact ⟨_, by simp only [stringTyOk, sortOne]; rw [run_bind (pinSortOne_run hok hp) rfl]; rfl⟩

theorem bog_fn {C : Ctx} (hok : CtxOK C) (hc : ByteCodes C) (hs : NatShapes σ C) (hb : ByteShapes σ C) {H : List (BitVec 64)}
    (h0 : C.H <+: H) {fe' : IFEnv} (he : AgreeOn C fe' byteReadL) (c : NIdx) :
    Fn (σ := σ) (ctxH C H) fBog [Enc.idxW c] (byteOpGuard fe' c) (PostB (ctxH C H)) := by
  refine fn_of [gtC] _ hc.bog (by decide) rfl (fun s => ?_)
  refine specR_prologue (postB_locals _) (Knot.params_none _ _ [gtC] _ (by decide) (by decide)) ?_
  simp only [byteOpGuard, pinByteArraySize, pinByteArrayGetAsNat, pinBitVec, pinFin]
  refine specR_pinRunT hok PIN_BYTE_ARRAY_SIZE (by decide) (specR_pinRunT hok PIN_BYTE_ARRAY_GET_AS_NAT (by decide)
    (specR_pinRunT hok PIN_BIT_VEC (by decide) (specR_pinRunT hok PIN_FIN (by decide) ?_)))
  have hkb : (ctxEnv (ctxH C H) ++ [gtC].zip [Enc.idxW c]).get lKb = some C.KB := by simp +decide [Env.get, ctxEnv]; rfl
  have hD : ∀ x, x ∈ egL → x ∈ ctxLocals ++ gtK :: egL := fun x hx => List.mem_append_right _ (List.mem_cons_of_mem _ hx)
  refine specR_ifPin hok (by decide) PIN_BYTE_ARRAY_SIZE (by decide) c (by simp +decide [Env.get, ctxEnv]) (fun e1 => ?_) (fun e1 => ?_)
  · rw [e1]
    exact specR_tailB (C := C) (H0 := H) (H := H) (List.prefix_refl _) (bao_fn hok hc.g.eg hs hb h0 (he.sub (by decide))) egR _
      (by decide) trivial
  rw [e1]
  simp only [Bool.false_eq_true, ite_false]
  refine specR_ifPin hok (by decide) PIN_BYTE_ARRAY_GET_AS_NAT (by decide) c (by simp +decide [Env.get, ctxEnv]) (fun e2 => ?_) (fun e2 => ?_)
  · rw [e2]
    simp only [ite_true]
    refine specR_congr (m' := byteArraySupported fe' >>= fun b => if (!b) = true then pure false else
        if (!namesStored C.fe ([PIN_BIT_VEC, PIN_FIN].map fun i => C.pins.names[i]!)) = true then pure false else pure true)
      (congrFun (bind_congr fun b => ?_) _) ?_
    · rw [ite_not_pure, ← names_len fe' _ (he.sub (by decide))]
      show _ = if (!b) = true then pure false else pure (namesStored fe' [_, _])
      rw [stored2]; cases b <;> rfl
    refine specR_callGI (List.prefix_refl _) hD (bao_fn hok hc.g.eg hs hb h0 (he.sub (by decide)))
      (itK_of h0 (List.prefix_refl _) (by rw [get_cons_ne (by decide), get_cons_ne (by decide)]; exact hkb) fun H1 s1 Γ1 M1 h1 r1 k1 => ?_)
    exact specR_itSsI hok hc.g.eg.it hD (fun H' _ _ _ _ hr _ => specR_retT (C := ctxH C H) H' hr) _ (by decide) H1 s1 Γ1 _ h1 r1 k1
  rw [e2]
  simp only [Bool.false_eq_true, ite_false, pinUInt8, natModName, pinNatMod]
  refine specR_callGI (List.prefix_refl _) hD (nlo_fn hok hc.g.eg hs h0 (he.sub (by decide)))
    (itK_of h0 (List.prefix_refl _) (by rw [get_cons_ne (by decide), get_cons_ne (by decide)]; exact hkb) fun H1 s1 Γ1 M1 h1 r1 k1 => ?_)
  simp only [uint8TyOk]
  refine specR_atEntry fun t ht0 => ?_
  have hP : PinsFull C.pins := hok.pinsRel.1
  refine specR_congr (m' := pinAt PIN_UINT8 >>= fun un => stringTyOk (fe'.find? un) >>= fun u =>
      if (!u) = true then pure false else pinAt PIN_NAT_MOD >>= fun mo =>
        pure ((fe'.find? C.pins.names[PIN_BIT_VEC]!).isSome && (fe'.find? C.pins.names[PIN_FIN]!).isSome && (fe'.find? mo).isSome))
    ?_ ?_
  · have hp : s1.pins = C.pins := ht0.sr.pins
    obtain ⟨u, hu⟩ := stringTyOk_run hok hp (fe'.find? C.pins.names[PIN_UINT8]!)
    rw [run_bind (pinAt_ok hP PIN_UINT8 (by decide) s1 hp) rfl, run_bind (pinAt_ok hP PIN_UINT8 (by decide) s1 hp) rfl,
      run_bind hu rfl, run_bind hu rfl]
    cases u
    · rw [run_bind (pinAt_ok hP PIN_NAT_MOD (by decide) s1 hp) rfl]; rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, Bool.true_and]
  refine specR_it0I hok hc.g.eg.it h1 r1 hD PIN_UINT8 6 (by decide) (by decide) hb.sort (he _ (by decide))
    (itK_of h1 r1 k1 fun H2 s2 Γ2 M2 h2 r2 k2 => ?_)
  refine specR_pinRunT hok PIN_NAT_MOD (by decide) ?_
  rw [← stored3]
  refine specR_congr (m' := if (!namesStored C.fe ([PIN_BIT_VEC, PIN_FIN, PIN_NAT_MOD].map fun i => C.pins.names[i]!)) = true
      then pure false else pure true) ?_ ?_
  · rw [ite_not_pure, ← names_len fe' _ (he.sub (by decide))]; rfl
  exact specR_itSsI hok hc.g.eg.it hD (fun H' _ _ _ _ hr _ => specR_retT (C := ctxH C H) H' hr) _ (by decide) H2 s2 Γ2 _ h2 r2 k2

theorem bos_fn (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : ByteCodes C)
    (H : List (BitVec 64)) {fe' : IFEnv} (cv : IConstantVal) (v : EIdx) (hint : ConLeche.ReducibilityHint) (c : NIdx)
    (hfe : fe'.find? c = some (.defnInfo cv v hint)) (hlen : cv.levelParams.length < 2 ^ 62) :
    Fn (σ := σ) (ctxH C H) fBos [Enc.idxW c, BitVec.ofNat 64 cv.levelParams.length, Enc.idxW cv.type] (byteOpStoredOk fe' c)
      (PostB (ctxH C H)) := by
  refine fn_of bosParams _ hc.bos (by decide) rfl (fun s => ?_)
  refine specR_prologue (postB_locals _) (Knot.params_none _ _ bosParams _ (by decide) (by decide)) ?_
  simp only [byteOpStoredOk, hfe, defnLpFreeTyIs]
  have hret : ∀ (H' : List (BitVec 64)) (s' : AState) (Γ : Env) (t : EIdx), H <+: H' →
      Γ.get gtN = some (BitVec.ofNat 64 cv.levelParams.length) → Γ.get gtT = some (Enc.idxW cv.type) →
      SpecR (σ := σ) (Inv (ctxH C H') s' ((gtX, Enc.idxW t) :: Γ) [] (ctxLocals ++ [gtK, gtX])) bosRet s'
        (pure (cv.levelParams.isEmpty && cv.type == t)) (PostB (ctxH C H)) := fun H' s' Γ t hp hN hT => by
    refine specR_returnI _ (boolW (cv.levelParams.isEmpty && cv.type == t)) (sev_andB
      (sev_eqB (v1 := BitVec.ofNat 64 cv.levelParams.length) (v2 := BitVec.ofNat 64 0)
        (by rw [sev_vv, get_cons_ne (by decide)]; exact hN) rfl (by rw [ofNat_inj (by omega) (by omega)]; simp))
      (sev_eqB (v1 := Enc.idxW cv.type) (v2 := Enc.idxW t) (by rw [sev_vv, get_cons_ne (by decide)]; exact hT)
        (by rw [sev_vv]; exact get_cons_eq) (idx_eqB _ _)))
      (fun _ ht => ⟨H', hp, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  refine specR_ifPin hok (by decide) PIN_BYTE_ARRAY_SIZE (by decide) c (by benv) (fun e1 => ?_) (fun e1 => ?_)
  · refine specR_fnK (C := ctxH C H) (szT_fn ra hok hc.g.st H c (by simpa using e1)) gtX _ (by decide) trivial
      (fun t s1 H1 hp1 => hret H1 s1 _ t hp1 (by benv) (by benv))
  refine specR_ifPin hok (by decide) PIN_BYTE_ARRAY_GET_AS_NAT (by decide) c (by benv) (fun e2 => ?_) (fun e2 => ?_)
  · refine specR_fnK (C := ctxH C H) (gtT_fn ra hok hc.g.st H c e1 (by simpa using e2)) gtX _ (by decide) trivial
      (fun t s1 H1 hp1 => hret H1 s1 _ t hp1 (by benv) (by benv))
  · refine specR_fnK (C := ctxH C H) (onT_fn ra hok hc.g.st H c e1 e2) gtX _ (by decide) trivial
      (fun t s1 H1 hp1 => hret H1 s1 _ t hp1 (by benv) (by benv))

/-- Past the tests, the name is none of the pins. -/
theorem specR_neLI {α : Type} {C : Ctx} (hok : CtxOK C) {H : List (BitVec 64)} {s : AState} {D : List MlS} (hD : gtK ∈ D)
    {rest : ProgHOL 64} {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (c : NIdx) :
    ∀ (l : List Nat), (∀ i, i ∈ l → i < pinCount) → ∀ (Γ : Env) (M : Mem), Γ.get gtC = some (Enc.idxW c) →
      (∀ Γ', (∀ i, i ∈ l → c ≠ C.pins.names[i]!) → (∀ x, x ≠ gtK → Γ'.get x = Γ.get x) →
        SpecR (Inv (ctxH C H) s Γ' M D) rest s m R) →
      SpecR (Inv (ctxH C H) s Γ M D) (neL C l rest) s m R
  | [], _, Γ, M, _, h => h Γ (fun _ hi => by cases hi) (fun _ _ => rfl)
  | i :: l, hl, Γ, M, hg, h => by
    refine specR_ifPin hok hD i (hl i List.mem_cons_self) c hg (fun _ => specR_hangI) (fun e => ?_)
    refine specR_neLI hok hD c l (fun j hj => hl j (List.mem_cons_of_mem _ hj)) _ M
      (by rw [get_cons_ne (by decide)]; exact hg) (fun Γ' h1 h2 => ?_)
    refine h Γ' (fun j hj => ?_) (fun x hx => by rw [h2 x hx, get_cons_ne hx])
    rcases List.mem_cons.mp hj with rfl | hj
    · simpa using e
    · exact h1 j hj

/-- **`checkByteOpAtFe2`**: what is read with the definition `c` pushed. -/
theorem bo2_fn (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : ByteCodes C) (hs : NatShapes σ C)
    (hb : ByteShapes σ C) {H : List (BitVec 64)} (h0 : C.H <+: H) {fe' : IFEnv} (cv : IConstantVal) (v : EIdx)
    (hint : ConLeche.ReducibilityHint) (c : NIdx) (he : ∀ n, n ≠ c → fe'.find? n = C.fe.find? n)
    (hfe : fe'.find? c = some (.defnInfo cv v hint)) (hlen : cv.levelParams.length < 2 ^ 62) :
    Fn (σ := σ) (ctxH C H) fBo2 [Enc.idxW c, BitVec.ofNat 64 cv.levelParams.length, Enc.idxW cv.type] (checkByteOpAtFe2 fe' c)
      (PostQ (ctxH C H) (fun o w _ => (o = none ∧ w = 0) ∨ (o = some v ∧ w = 1))) := by
  refine fn_of bosParams _ hc.bo2 (by decide) rfl (fun s => ?_)
  refine specR_prologue (postQ_locals _ _) (Knot.params_none _ _ bosParams _ (by decide) (by decide)) ?_
  refine specR_neLI hok (by decide) c byteReadL (by decide) _ _ (by benv) (fun Γ hne hG => ?_)
  have hag : AgreeOn C fe' byteReadL := fun i hi => he _ (fun e => hne i hi e.symm)
  have gC : Γ.get gtC = some (Enc.idxW c) := by rw [hG gtC (by decide)]; benv
  have gN : Γ.get gtN = some (BitVec.ofNat 64 cv.levelParams.length) := by rw [hG gtN (by decide)]; benv
  have gT : Γ.get gtT = some (Enc.idxW cv.type) := by rw [hG gtT (by decide)]; benv
  unfold checkByteOpAtFe2
  have hno : ∀ {H1 : List (BitVec 64)} {s1 : AState} {Γ : Env} {D : List MlS}, H <+: H1 →
      SpecR (σ := σ) (Inv (ctxH C H1) s1 Γ [] D) (.return (.const 0)) s1 (pure none)
        (PostQ (ctxH C H) (fun o w _ => (o = none ∧ w = 0) ∨ (o = some v ∧ w = 1))) := fun hp =>
    specR_returnI _ 0 rfl (fun _ ht => ⟨_, hp, .inl ⟨rfl, rfl⟩, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  refine specR_fnB (C := ctxH C H) (bog_fn hok hc hs hb h0 hag c) gtX _ (by decide) ⟨(sev_vv _ _).trans gC, trivial⟩
    (fun b s1 H1 hp1 => ?_)
  cases b
  · exact specR_ifZ gtX get_cons_eq (hno hp1)
  refine specR_ifNZ gtX (w := 1) get_cons_eq (by decide) ?_
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  refine specR_fnB (C := ctxH C H1) (bos_fn ra hok hc H1 cv v hint c hfe hlen) gtX _ (by decide)
    ⟨(sev_vv _ _).trans ((get_cons_ne (by decide)).trans gC), (sev_vv _ _).trans ((get_cons_ne (by decide)).trans gN),
      (sev_vv _ _).trans ((get_cons_ne (by decide)).trans gT), trivial⟩ (fun b s2 H2 hp2 => ?_)
  have hp12 : H <+: H2 := List.IsPrefix.trans hp1 hp2
  cases b
  · exact specR_returnI _ 0 (by rw [sev_vv]; exact get_cons_eq) (fun _ ht => ⟨H2, hp12, .inl ⟨rfl, rfl⟩, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, defnValue, hfe]
    exact specR_returnI _ 1 (by rw [sev_vv]; exact get_cons_eq) (fun _ ht => ⟨H2, hp12, .inr ⟨rfl, rfl⟩, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

/-- **The rest of `checkByteOp`**: the towers and the equations at the value, read without the definition. -/
theorem boa_fn (ra : ConPanqueque.Hash.RuntimeAssumptions) {mode : ConLeche.CheckMode} {C : Ctx} (hok : CtxOK C)
    (hf : GateFns σ mode C) (hc : ByteCodes C) (c : NIdx) (hco : ByteOp C c) (v : EIdx) {H : List (BitVec 64)} (h0 : C.H <+: H) :
    Fn (σ := σ) (ctxH C H) fBoa [Enc.idxW c, Enc.idxW v]
      (byteOpTowerOk C.fe c >>= fun b => if (!b) = true then byteOpEnvFail c else checkByteOpEqs mode C.fe c v)
      (PostU (ctxH C H)) := by
  refine fn_of boaParams _ hc.boa (by decide) rfl (fun s => ?_)
  refine specR_prologue (postU_locals _) (Knot.params_none _ _ boaParams _ (by decide) (by decide)) ?_
  refine specR_fnB (C := ctxH C H) (otw_fn ra hok hc.g.tow H c) gtX _ (by decide) ⟨by benv, trivial⟩ (fun b s1 H1 hp1 => ?_)
  refine specR_orStop gtX get_cons_eq (fun _ => ?_)
  unfold checkByteOpEqs
  have hrest : ∀ (L : List (EIdx × EIdx)) (w : BitVec 64) (H2 : List (BitVec 64)) (s2 : AState) (Γ : Env), H <+: H2 →
      PairList C.HB H2 w L → Γ.get gtX = some w → Γ.get gtC = some (Enc.idxW c) → Γ.get gtV = some (Enc.idxW v) →
      ∀ (k : AM Unit), SpecR (σ := σ) (Inv (ctxH C H2) s2 Γ [] (ctxLocals ++ [gtK, gtX])) boaRest s2
        (substConst0Pairs c v L >>= fun seqs => certifyEqs mode C.fe 3 seqs >>= fun b => if b = true then pure () else k)
        (PostU (ctxH C H)) := fun L w H2 s2 Γ hp2 hL gX gC gV k => by
    refine specR_fnQ (C := ctxH C H2) (Q := fun L w H' => PairList C.HB H' w L) (hf.subs H2 (h0.trans hp2) c v L w hL) gtX _ (by decide)
      ⟨(sev_vv _ _).trans gC, (sev_vv _ _).trans gV, (sev_vv _ _).trans gX, trivial⟩ (fun L' w' s3 H3 hp3 hL' => ?_)
    have hp13 : H <+: H3 := List.IsPrefix.trans hp2 hp3
    refine specR_fnB (C := ctxH C H3) (ceq_fn hok hf.chk.defeq hc.g.ceq 3 (by decide) L' w' H3 (h0.trans hp13) hL') gtX _ (by decide)
      ⟨by benv, rfl, trivial⟩ (fun b s4 H4 hp4 => ?_)
    cases b
    · exact specR_ifZ gtX get_cons_eq specR_hangI
    · refine specR_ifNZ gtX (w := 1) get_cons_eq (by decide) ?_
      exact specR_returnI _ 0 rfl (fun t ht => ⟨H4, List.IsPrefix.trans hp13 hp4, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  refine specR_ifPin hok (by decide) PIN_BYTE_ARRAY_SIZE (by decide) c (by benv) (fun e1 => ?_) (fun e1 => ?_)
  · refine specR_fnQ (C := ctxH C H1) (Q := fun L w H' => PairList C.HB H' w L) (szE_fn ra hok hc.g.st H1 c (by simpa using e1)) gtX _
      (by decide) trivial (fun L w s2 H2 hp2 hL => ?_)
    exact hrest L w H2 s2 _ (List.IsPrefix.trans hp1 hp2) hL get_cons_eq (by benv) (by benv) _
  refine specR_ifPin hok (by decide) PIN_BYTE_ARRAY_GET_AS_NAT (by decide) c (by benv) (fun e2 => ?_) (fun e2 => ?_)
  · refine specR_fnQ (C := ctxH C H1) (Q := fun L w H' => PairList C.HB H' w L) (gtE_fn ra hok hc.g.st H1 c e1 (by simpa using e2)) gtX _
      (by decide) trivial (fun L w s2 H2 hp2 hL => ?_)
    exact hrest L w H2 s2 _ (List.IsPrefix.trans hp1 hp2) hL get_cons_eq (by benv) (by benv) _
  · have hon : c = C.pins.names[PIN_UINT8_OF_NAT]! := by
      rcases hco with h | h | h
      · simp [h] at e1
      · simp [h] at e2
      · exact h
    refine specR_fnQ (C := ctxH C H1) (Q := fun L w H' => PairList C.HB H' w L) (onE_fn ra hok hc.g.st H1 c e1 e2 hon) gtX _
      (by decide) trivial (fun L w s2 H2 hp2 hL => ?_)
    exact hrest L w H2 s2 _ (List.IsPrefix.trans hp1 hp2) hL get_cons_eq (by benv) (by benv) _

end

end ConPanqueque.T.Decl
