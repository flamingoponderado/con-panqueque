import ConPanqueque.T.Quot.Arm

/-!
# `checkDecl` at a quotient record: the proof
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Quot

set_option autoImplicit false

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.Decl
open ConPanqueque.T.Lit ConPanqueque.Logic.PlainIntern
open ConPanqueque.T.ILP (fInstLPF ilpfBody ilpf_spec CodesILP ilpParams ilpBody PostILP)
open ConPanqueque.T.Ind (fParamLevels plParams plBody pl_spec PostLsH fPlFill pfParams pfBody)

/-- The code a quotient record runs. -/
structure QCodes (mode : ConLeche.CheckMode) (C : Ctx) : Prop where
  d : DeclCodes mode C
  e : ECodes C
  pl : C.code.lookup fParamLevels = some (plParams.map (fun p => (p, ShapeHOL.one)), plBody C, .one)
  pf : C.code.lookup fPlFill = some (pfParams.map (fun p => (p, ShapeHOL.one)), pfBody, .one)
  ilp1 : C.code.lookup fInternLParam = some ([(lEn, .one)], internLParamBody, .one)
  ilpf : C.code.lookup fInstLPF = some (ilpParams.map (fun p => (p, ShapeHOL.one)), ilpfBody C, .one)
  ilp : CodesILP C (ilpBody C)
  iq : C.code.lookup fInstQ = some (iqParams.map (fun p => (p, ShapeHOL.one)), instQBody C, .one)
  rg : ConPanqueque.T.WC.RgCodes C

set_option maxRecDepth 8000 in
theorem qcodes_ctxH {mode : ConLeche.CheckMode} {C : Ctx} (h : QCodes mode C) (H : List (BitVec 64)) :
    QCodes mode (ctxH C H) := by
  obtain ⟨d, e, pl, pf, ilp1, ilpf, ilp, iq, rg⟩ := h
  exact ⟨by ctx_tr d, by ctx_tr e, pl, pf, ilp1, ilpf, by ctx_tr ilp, iq, by ctx_tr rg⟩

/-- A record's constant value in the value heap at `q` (`Decl.RecCV`'s copy). -/
def RecCVQ (C : Ctx) (q : Nat) (cv : IConstantVal) : Prop :=
  ∃ (ol : Nat) (ks : List ConLeche.Name), C.H[q]? = some (Enc.idxW cv.name) ∧ C.H[q + 1]? = some (cellA C ol) ∧
    C.H[q + 2]? = some (Enc.idxW cv.type) ∧ BlkAt C.H ol (cv.levelParams.map Enc.idxW) ∧
    cv.levelParams.length < 2 ^ 59 ∧ ∃ hkl : ks.length = cv.levelParams.length,
    (∀ j (hj : j < cv.levelParams.length), denoteN C.St.ns cv.levelParams[j] = some (ks[j]'(by omega))) ∧
    (denoteE C.St cv.type).isSome = true

/-- The two locals the arm reads throughout: the record and the key buffer. -/
def Base (C : Ctx) (q : Nat) (Γ : Env) : Prop := Γ.get kdQ = some (cellA C q) ∧ Γ.get lKb = some C.KB

theorem base_cons {C : Ctx} {q : Nat} {Γ : Env} (h : Base C q Γ) {x : MlS} (h1 : x ≠ kdQ) (h2 : x ≠ lKb)
    (w : BitVec 64) : Base C q ((x, w) :: Γ) := by
  refine ⟨?_, ?_⟩
  · rw [Env.get_cons, ite_eq_right_iff.mpr (fun e => absurd e.symm h1)]; exact h.1
  · rw [Env.get_cons, ite_eq_right_iff.mpr (fun e => absurd e.symm h2)]; exact h.2

theorem base_agreeQ {C : Ctx} {q : Nat} {Γ Γ' : Env} (h : Base C q Γ) (ha : AgreeQ Γ Γ') : Base C q Γ' := by
  have hQ : ∀ c j, kdQ ≠ gv c j := fun c j e => gv_ne_of (m := kdQ) (by simp [kdQ, ofString]) e.symm
  have hK : ∀ c j, lKb ≠ gv c j := fun c j e => gv_ne_of (m := lKb) (by simp [lKb, ofString]) e.symm
  exact ⟨by rw [ha kdQ hQ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.1,
    by rw [ha lKb hK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.2⟩

section
variable {σ : Type}

theorem bind_run_of {α β : Type} {A : AM α} {K : α → AM β} {s s' : AState} {a : α} (h : A s = .ok (a, s')) :
    (A >>= K) s = K a s' := by
  simp [bind, StateT.bind, h, Except.bind]

theorem specR_basisQuot {β : Type} {P : PState σ → Prop} {c : ProgHOL 64} {s : AState}
    {K : List IConstantInfo → AM β} {R : β → BitVec 64 → AState → PState σ → Prop} (ho : InternRerun.Off s.store)
    (h : SpecR P c s (plainCIList quotBasis >>= K) R) : SpecR P c s (ConRon.Arena.BasisKind.decls .quotK >>= K) R :=
  specR_okImp (fun a s' hr => by
    obtain ⟨b, s1, h1, h2⟩ := AM.bind_ok hr
    rw [bind_run_of (basisDecls_plain .quotK ho h1)]; exact h2) h

/-- `if x ≠ y then hang`: past it the two words agree. -/
theorem specR_guardNe {α : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (x y : MlS) (a b : BitVec 64)
    (ha : Γ.get x = some a) (hb : Γ.get y = some b) (hk : a = b → SpecR (Inv C s Γ M D) rest s m R) :
    SpecR (Inv C s Γ M D) (.ite (.cmp .notEqual (vv x) (vv y)) hang rest) s m R := by
  by_cases e : a = b
  · subst e
    exact specR_ifI _ 0 (by simp [sev, sev_vv, ha, hb, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun h => absurd rfl h) (fun _ => hk rfl)
  · exact specR_ifI _ 1 (by simp [sev, sev_vv, ha, hb, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, e])
      (fun _ => specR_hangI) (fun h => absurd h (by decide))

/-- `if x = 0 then hang`: past it the word is not `0`. -/
theorem specR_guardZ {α : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (x : MlS) (a : BitVec 64)
    (ha : Γ.get x = some a) (hk : a ≠ 0 → SpecR (Inv C s Γ M D) rest s m R) :
    SpecR (Inv C s Γ M D) (.ite (.cmp .equal (vv x) (.const 0)) hang rest) s m R := by
  by_cases e : a = 0
  · subst e
    exact specR_ifI _ 1 (by simp [sev, sev_vv, ha, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
  · exact specR_ifI _ 0 (by simp [sev, sev_vv, ha, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact e)
      (fun h => absurd rfl h) (fun _ => hk e)

/-- `if x ≠ 0 then hang`: past it the word is `0`. -/
theorem specR_guardNZ {α : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (x : MlS) (a : BitVec 64)
    (ha : Γ.get x = some a) (hk : a = 0 → SpecR (Inv C s Γ M D) rest s m R) :
    SpecR (Inv C s Γ M D) (.ite (.cmp .notEqual (vv x) (.const 0)) hang rest) s m R := by
  by_cases e : a = 0
  · subst e
    exact specR_ifI _ 0 (by simp [sev, sev_vv, ha, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun h => absurd rfl h) (fun _ => hk rfl)
  · exact specR_ifI _ 1 (by simp [sev, sev_vv, ha, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact e)
      (fun _ => specR_hangI) (fun h => absurd h (by decide))

/-- **One presence test**: pin `i`'s constant stored, else a hang. -/
theorem specR_predGuardI {α : Type} {C : Ctx} (hok : CtxOK C)
    (hcG : C.code.lookup fMemoGet = some ([(pG, .one), (pLen, .one)], memoGetBody, .one))
    (hcP : C.code.lookup fMemoProbe = some ([(pG, .one), (pLen, .one)], memoProbeBody, .one))
    {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64} {m : AM α}
    {R : α → BitVec 64 → AState → PState σ → Prop} (i : Nat) (hi : i < pinCount) (hD : kqF ∈ D)
    (hkb : Γ.get lKb = some C.KB)
    (hk : ∀ w w', (C.fe.find? C.pins.names[i]!).isSome = true →
      SpecR (Inv C s ((kqF, w) :: (kqF, w') :: Γ) [] D) rest s m R) :
    SpecR (Inv C s Γ M D) (predGuard C i rest) s m R := by
  have hi' : i < C.pins.names.size := by rw [hok.pinsRel.1]; exact hi
  unfold predGuard
  refine specR_envLoadI kqF _ (C.PO + i) _ hD rfl (hok.pinsRel.2.1 i hi') ?_
  refine specR_envFindI hok hcG hcP kqF (vv kqF) C.pins.names[i] hD (by simp [sev, Env.get_cons])
    (by rw [Env.get_cons, ite_eq_right_iff.mpr (fun e => absurd e (by decide))]; exact hkb) ?_
  have hrel := find_rel hok C.pins.names[i]
  have hb : C.pins.names[i]! = C.pins.names[i] := by simp [hi']
  revert hrel
  rcases hfn : C.fe.find? C.pins.names[i] with _ | ci0
  · intro hrel
    simp only at hrel
    rw [hrel]
    exact specR_ifI _ 1 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
  · intro ⟨o', hm, hci⟩
    rw [hm]
    refine specR_atEntry fun t ht => ?_
    have hoE : o' < C.EN := Nat.lt_of_lt_of_le (cie_lt hci) ht.sr.env.1.len
    exact specR_ifI _ 0 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact ecell_succ_ne hok hoE)
      (fun h => absurd rfl h) (fun _ => hk _ _ (by rw [hb, hfn]; rfl))

/-- `quotPredsOk`'s answer, read off the context's pins. -/
def predB (C : Ctx) : ConLeche.QuotKind → Bool
  | .type => (C.fe.find? C.pins.names[PIN_EQ]!).isSome
  | .ctor => (C.fe.find? C.pins.names[PIN_QUOT]!).isSome
  | .lift => (C.fe.find? C.pins.names[PIN_EQ]!).isSome && (C.fe.find? C.pins.names[PIN_QUOT]!).isSome &&
      (C.fe.find? C.pins.names[PIN_QUOT_MK]!).isSome
  | .ind => (C.fe.find? C.pins.names[PIN_QUOT]!).isSome && (C.fe.find? C.pins.names[PIN_QUOT_MK]!).isSome
  | .sound => (C.fe.find? C.pins.names[PIN_EQ]!).isSome && (C.fe.find? C.pins.names[PIN_QUOT]!).isSome &&
      (C.fe.find? C.pins.names[PIN_QUOT_MK]!).isSome

theorem quotPredsOk_run' {C : Ctx} (hok : CtxOK C) {s : AState} (hp : s.pins = C.pins) (k : ConLeche.QuotKind) :
    quotPredsOk C.fe k s = .ok (predB C k, s) := by
  have h := fun i (hi : i < pinCount) => pinAt_run hok hp i hi
  simp only [quotPredsOk, pinEq, pinQuot, pinQuotMk]
  simp only [bind, StateT.bind, Except.bind, h PIN_EQ (by decide), h PIN_QUOT (by decide), h PIN_QUOT_MK (by decide)]
  cases k <;> rfl

theorem gv_ne_kq (c : Char) (j : Nat) (x : MlS) (hx : x.explode.head? ≠ some (BitVec.ofNat 8 'g'.toNat)) :
    gv c j ≠ x := gv_ne_of hx

theorem quotSlot_den {s s1 : AState} {blk : List IConstantInfo} (hst : StateOK s) (ho : InternRerun.Off s.store)
    (hr : plainCIList quotBasis s = .ok (blk, s1)) (j : Nat) (hj : j < 5) :
    Frontend.IStepS s s1 ∧
      ∃ x : ConLeche.ConstantVal, Frontend.denoteCV s1.store (blk.getD j default).toConstantVal = some x := by
  have hd := basisDecls_plain .quotK ho hr
  obtain ⟨hs1, hden⟩ := ConRon.Bridge.BasisKind.decls_run hst hd
  have hlen := denoteCIList_length blk _ hden
  have hjl : j < blk.length := by rw [hlen]; simp [ConLeche.BasisKind.decls, ConLeche.quotBasis]; omega
  obtain ⟨x, -, hx⟩ := denoteCIList_get blk _ j blk[j] hden (List.getElem?_eq_getElem hjl)
  refine ⟨hs1, x.toConstantVal, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some]
  exact denoteCI_toConstantVal hx

/-- The interned `Quot` pin: an inductive type with no capabilities. -/
def capsQ : IIndCaps := ⟨false, [], 0, 0, [], false, none⟩

theorem quotBlk_slot0 {s s' : AState} {blk : List IConstantInfo} (h : plainCIList quotBasis s = .ok (blk, s')) :
    ∃ v, blk.getD 0 default = .indInfo v capsQ := by
  simp only [quotBasis, ConLeche.BasisKind.decls, ConLeche.quotBasis, plainCIList] at h
  obtain ⟨r0, s1, h0, h1⟩ := AM.bind_ok h
  obtain ⟨rs, s2, -, h3⟩ := AM.bind_ok h1
  obtain ⟨rfl, -⟩ := AM.pure_ok h3
  simp only [ConLeche.quotA, plainCI] at h0
  obtain ⟨v, s3, -, h4⟩ := AM.bind_ok h0
  obtain ⟨c, s4, h5, h6⟩ := AM.bind_ok h4
  obtain ⟨rfl, -⟩ := AM.pure_ok h6
  have hc : c = capsQ := by
    simp only [ConRon.Arena.Frontend.internCaps, ConRon.Arena.Frontend.internNameList] at h5
    obtain ⟨a, s5, h7, h8⟩ := AM.bind_ok h5
    obtain ⟨rfl, -⟩ := AM.pure_ok h7
    obtain ⟨b, s6, h9, h10⟩ := AM.bind_ok h8
    obtain ⟨rfl, -⟩ := AM.pure_ok h9
    obtain ⟨rfl, -⟩ := AM.pure_ok h10
    rfl
  exact ⟨v, by rw [hc]; rfl⟩

theorem quotBlk_slot1 {s s' : AState} {blk : List IConstantInfo} (h : plainCIList quotBasis s = .ok (blk, s')) :
    ∃ v t, blk.getD 1 default = .ctorInfo v 2 1 t := by
  simp only [quotBasis, ConLeche.BasisKind.decls, ConLeche.quotBasis, plainCIList] at h
  obtain ⟨r0, s1, -, h1⟩ := AM.bind_ok h
  obtain ⟨rs, s2, h2, h3⟩ := AM.bind_ok h1
  obtain ⟨rfl, -⟩ := AM.pure_ok h3
  obtain ⟨r1, s5, h5, h6⟩ := AM.bind_ok h2
  obtain ⟨rs', s6, -, h7⟩ := AM.bind_ok h6
  obtain ⟨rfl, -⟩ := AM.pure_ok h7
  simp only [ConLeche.quotMkA, plainCI] at h5
  obtain ⟨v, s3, -, h8⟩ := AM.bind_ok h5
  obtain ⟨t, s4, -, h9⟩ := AM.bind_ok h8
  obtain ⟨rfl, -⟩ := AM.pure_ok h9
  exact ⟨v, t, rfl⟩

theorem quotBlk_slot4 {s s' : AState} {blk : List IConstantInfo} (h : plainCIList quotBasis s = .ok (blk, s')) :
    ∃ v, blk.getD 4 default = .axiomInfo v := by
  simp only [quotBasis, ConLeche.BasisKind.decls, ConLeche.quotBasis, plainCIList] at h
  obtain ⟨_, _, -, h1⟩ := AM.bind_ok h
  obtain ⟨_, _, h2, h3⟩ := AM.bind_ok h1
  obtain ⟨rfl, -⟩ := AM.pure_ok h3
  obtain ⟨_, _, -, h4⟩ := AM.bind_ok h2
  obtain ⟨_, _, h5, h6⟩ := AM.bind_ok h4
  obtain ⟨rfl, -⟩ := AM.pure_ok h6
  obtain ⟨_, _, -, h7⟩ := AM.bind_ok h5
  obtain ⟨_, _, h8, h9⟩ := AM.bind_ok h7
  obtain ⟨rfl, -⟩ := AM.pure_ok h9
  obtain ⟨_, _, -, h10⟩ := AM.bind_ok h8
  obtain ⟨_, _, h11, h12⟩ := AM.bind_ok h10
  obtain ⟨rfl, -⟩ := AM.pure_ok h12
  obtain ⟨r4, _, h13, h14⟩ := AM.bind_ok h11
  obtain ⟨_, _, -, h15⟩ := AM.bind_ok h14
  obtain ⟨rfl, -⟩ := AM.pure_ok h15
  simp only [ConLeche.quotSoundA, plainCI] at h13
  obtain ⟨v, _, -, h16⟩ := AM.bind_ok h13
  obtain ⟨rfl, -⟩ := AM.pure_ok h16
  exact ⟨v, rfl⟩

/-- The quotient slots the arm checks: the type former, the constructor, the soundness axiom. -/
def QKJ (k : ConLeche.QuotKind) (j : Nat) : Prop := (k = .type ∧ j = 0) ∨ (k = .ctor ∧ j = 1) ∨ (k = .sound ∧ j = 4)

/-- Every quotient slot. -/
def QKJ5 (k : ConLeche.QuotKind) (j : Nat) : Prop :=
  (k = .type ∧ j = 0) ∨ (k = .ctor ∧ j = 1) ∨ (k = .sound ∧ j = 4) ∨ (k = .lift ∧ j = 2) ∨ (k = .ind ∧ j = 3)

theorem quotBlk_mk {k : ConLeche.QuotKind} {j : Nat} (hkj : QKJ k j)
    {s s' : AState} {blk : List IConstantInfo} (h : plainCIList quotBasis s = .ok (blk, s')) :
    ∃ mk : IConstantVal → IConstantInfo, (∀ v, (mk v).toConstantVal = v) ∧
      blk.getD j default = mk (blk.getD j default).toConstantVal ∧
      (∀ ps, (blk.getD j default).atLps ps = (do let v ← (blk.getD j default).toConstantVal.atLps ps; pure (mk v))) ∧
      ((k = .type ∧ j = 0 ∧ mk = fun v => .indInfo v capsQ) ∨
        (k = .ctor ∧ j = 1 ∧ ∃ t, mk = fun v => .ctorInfo v 2 1 t) ∨
        (k = .sound ∧ j = 4 ∧ mk = fun v => .axiomInfo v)) := by
  rcases hkj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨v, hv⟩ := quotBlk_slot0 h
    rw [hv]
    exact ⟨fun v => .indInfo v capsQ, fun _ => rfl, rfl, fun ps => rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · obtain ⟨v, t, hv⟩ := quotBlk_slot1 h
    rw [hv]
    exact ⟨fun v => .ctorInfo v 2 1 t, fun _ => rfl, rfl, fun ps => rfl, Or.inr (Or.inl ⟨rfl, rfl, t, rfl⟩)⟩
  · obtain ⟨v, hv⟩ := quotBlk_slot4 h
    rw [hv]
    exact ⟨fun v => .axiomInfo v, fun _ => rfl, rfl, fun ps => rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩

theorem cv_beq_iff (cv : IConstantVal) (n : NIdx) (t : EIdx) :
    (cv == ⟨n, cv.levelParams, t⟩) = (cv.name == n && cv.type == t) := by
  cases cv with
  | mk n' l t' =>
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, IConstantVal.mk.injEq, Bool.and_eq_true, true_and]

set_option maxHeartbeats 4000000 in
/-- **The install, the literal flags, the flush.** -/
theorem instQcall_spec (mode : ConLeche.CheckMode) (C : Ctx) (hok : CtxOK C) (hc : QCodes mode C)
    (hpl : C.saved = none) (hg : TblGate C.fe) (hF : FlagsOK C.fe) (hL : LitsPinned C.fe C.pins)
    (Hr E1 : List (BitVec 64)) (hpH : C.H <+: Hr) (hpE : C.EH <+: E1)
    (s : AState) (Γ : Env) (ci : IConstantInfo) (qr ol : Nat)
    (hn : Hr[qr]? = some (Enc.idxW ci.name)) (hl : Hr[qr + 1]? = some (cellA C ol))
    (ht : Hr[qr + 2]? = some (Enc.idxW ci.toConstantVal.type))
    (hb : BlkAt Hr ol (ci.toConstantVal.levelParams.map Enc.idxW)) (hlen : ci.toConstantVal.levelParams.length < 2 ^ 60)
    (es : List (ExpHOL 64)) (tW w4 w5 w6 w7 w8 w9 : BitVec 64)
    (hes : EvAll (fun e v => sev Γ e = some v) es [tW, cellA C qr, w4, w5, w6, w7, w8, w9])
    (hcie : ∀ EH ox b, E1 <+: EH → Lay10 C EH ox b [tW, Enc.idxW ci.name, ecell C b,
      Enc.idxW ci.toConstantVal.type, w4, w5, w6, w7, w8, w9] ci → CIE C.EB EH ox ci)
    (hnew : C.fe.find? ci.name = none) (hden : NewDen ci s.store)
    (hrec : RulesDen ci s.store)
    (T : IFEnv → AM IFEnv) (hT : ∀ fe s', s'.pins = C.pins → T fe s' = .ok (fe, s'))
    (Gt : IFEnv → AM Unit) (hGt : ∀ fe s', s'.pins = C.pins → Gt fe s' = .ok ((), s')) :
    SpecR (σ := σ) (Inv (ctxE (ctxH C Hr) E1) s Γ [] (ctxLocals ++ kqLocals)) (callR kdX fInstQ es (tailP C)) s
      (Gt (C.fe.push ci) >>= fun _ => flushCaches >>= fun _ => T (C.fe.push ci)) (PostStep C) := by
  have hokr := ctxOK_H hok Hr
  have hok1 : CtxOK (ctxE (ctxH C Hr) E1) := ctxOK_E hokr hpE
  refine specR_congr (m' := (pure (C.fe.push ci) : AM IFEnv) >>= fun fe₂ =>
    ((pure () : AM Unit) >>= fun _ => Gt fe₂ >>= fun _ => flushCaches >>= fun _ => T fe₂)) (by simp) ?_
  refine specR_callNC (C := ctxE (ctxH C Hr) E1) (D := ctxLocals ++ kqLocals) kdX fInstQ iqParams es (instQBody C)
    [tW, cellA C qr, w4, w5, w6, w7, w8, w9] (by decide) rfl (by simp [kqLocals]) hc.iq hes
    (fun a w s' st => (pure (C.fe.push ci) : AM IFEnv) s = .ok (a, s') ∧
      PostInst (ctxE (ctxH C Hr) E1) ci a w s' st)
    (fun a w s' C' => s' = s ∧ a = C.fe.push ci ∧ ∃ EH ox, C' = ctxIns (ctxE (ctxH C Hr) E1)
        ((C.fe.push ci).setFlags C.fe.natLit C.fe.strLit) EH (C.envM.insert ci.name (ecell C ox)) ∧
        E1 <+: EH ∧ CIE C.EB EH ox ci)
    (fun a w s' st ⟨hrun, ⟨EH, ox, hpE', hcie', hsr⟩⟩ => by
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
      exact ⟨_, ⟨hrun.2.symm, hrun.1.symm, EH, ox, rfl, hpE', hcie'⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu iqParams _ rfl hlk)
      (specR_run (instQ_spec (ctxE (ctxH C Hr) E1) hok1 hc.d.cp hc.d.k.s hc.d.k.i s ci qr ol hn hl ht hb hlen
        tW w4 w5 w6 w7 w8 w9 (fun EH ox b hp h => hcie EH ox b hp h) hg hnew hden hrec)))
    (fun a w s3 C3 ⟨hs3, ha, EH, ox, eC, hpE', hcie'⟩ => ?_)
  subst eC ha
  subst s3
  -- the literal flags
  set CI := ctxIns (ctxE (ctxH C Hr) E1) ((C.fe.push ci).setFlags C.fe.natLit C.fe.strLit) EH
    (C.envM.insert ci.name (ecell C ox)) with hCI
  have hokI : CtxOK CI := ctxOK_ins hok1 hpE' hcie' (pushOld_find C.fe ci) (pushOld_findTable hg ci hnew)
  have hfP : ∀ n, (C.fe.push ci).find? n = CI.fe.find? n := fun n => (IFEnv.setFlags_find? _ _ _ n).symm
  have htP : ∀ n, (C.fe.push ci).findTable? n = CI.fe.findTable? n := fun n => by
    show _ = ((C.fe.push ci).setFlags C.fe.natLit C.fe.strLit).findTable? n
    unfold IFEnv.findTable?; rw [IFEnv.setFlags_find?, IFEnv.setFlags_rawTable?]
  obtain ⟨hfn, hfs⟩ := push_flags_found (C := ctxE (ctxH C Hr) E1) hF hL ci ox EH
  refine specR_callNC (C := CI) (D := ctxLocals ++ kqLocals) kdX fFlags [] [] flBody [] (by decide) rfl
    (by simp [kqLocals]) hc.d.flags trivial (fun a w s' st => PostFl CI (C.fe.push ci) a w s' st ∧ s' = s)
    (fun _ w s' C' => s' = s ∧ ∃ H5, C' = ctxFe (ctxH CI H5) (C.fe.push ci) ∧ CI.H <+: H5)
    (fun a w s' st ⟨⟨H5, hp5, hsr⟩, hs'⟩ => ⟨_, ⟨hs', H5, rfl, hp5⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [] _ rfl hlk)
      (specR_pureState (fl_spec CI hokI hc.d.natF hc.d.strF hc.d.k.g hc.d.k.p s hfP htP hfn hfs)))
    (fun _ w s4 C4 ⟨hs4, H5, eC, hp5⟩ => ?_)
  subst eC
  subst s4
  -- the flush
  have hokF : CtxOK (ctxFe (ctxH CI H5) (C.fe.push ci)) :=
    ctxOK_fe (ctxOK_H hokI H5) (fun n => hfP n) (fun n => htP n)
  refine specR_atEntry fun tg htg => ?_
  refine specR_runBind (hGt _ _ htg.sr.pins) ?_
  refine specR_flushTopI hokF hpl false flushCaches rfl (by simp [kqLocals]) ?_
  refine specR_atEntry fun t9 ht9 => ?_
  refine specR_congr (m' := pure (C.fe.push ci)) (hT _ _ ht9.sr.pins) ?_
  exact specR_returnI _ 0 rfl (fun t ht => ⟨EH, C.envM.insert ci.name (ecell C ox), C.tblM, H5, hpE.trans hpE',
    hpH.trans hp5, hokF, sr_of_eq ht.sr rfl rfl rfl rfl, hg.push ci, hF.push ci,
    by unfold LitsPinned; rw [IFEnv.push_base]; exact hL⟩)

/-! ## Small steps -/

theorem get_head (Γ : Env) (x : MlS) (w : BitVec 64) : Env.get ((x, w) :: Γ) x = some w := by simp

theorem sev_ecell {Γ : Env} {e : ExpHOL 64} {C : Ctx} {o : Nat} (h : sev Γ e = some (ecell C o)) (c : BitVec 64)
    (k : Nat) (hc : c = BitVec.ofNat 64 (8 * k)) : sev Γ (.op .add [e, .const c]) = some (ecell C (o + k)) := by
  simp [sev, h, hc, ecell_addk]

theorem sev_cellA {Γ : Env} {e : ExpHOL 64} {C : Ctx} {o : Nat} (h : sev Γ e = some (cellA C o)) (c : BitVec 64)
    (k : Nat) (hc : c = BitVec.ofNat 64 (8 * k)) : sev Γ (.op .add [e, .const c]) = some (cellA C (o + k)) := by
  have : cellA C o + BitVec.ofNat 64 (8 * k) = cellA C (o + k) := by
    unfold cellA; rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega
  simp [sev, h, hc, this]

theorem sev_vvG {Γ : Env} {x : MlS} {w : BitVec 64} (h : Γ.get x = some w) : sev Γ (vv x) = some w := by
  simp [sev_vv, h]

/-- `if x ≠ n then hang` (a constant): past it the word is `n`. -/
theorem specR_guardNeC {α : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (x : MlS) (a : BitVec 64) (n : Nat)
    (ha : Γ.get x = some a) (hk : a = BitVec.ofNat 64 n → SpecR (Inv C s Γ M D) rest s m R) :
    SpecR (Inv C s Γ M D) (.ite (.cmp .notEqual (vv x) (.const (BitVec.ofNat 64 n))) hang rest) s m R := by
  by_cases e : a = BitVec.ofNat 64 n
  · subst e
    exact specR_ifI _ 0 (by simp [sev, sev_vv, ha, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun h => absurd rfl h) (fun _ => hk rfl)
  · exact specR_ifI _ 1 (by simp [sev, sev_vv, ha, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, e])
      (fun _ => specR_hangI) (fun h => absurd h (by decide))

theorem cie_tag0 {EB : BitVec 64} {H : List (BitVec 64)} {o : Nat} {ci : IConstantInfo} (h : CIE EB H o ci)
    (ht : H[o]? = some (BitVec.ofNat 64 0)) : ∃ v, ci = .axiomInfo v := by
  obtain ⟨-, h2⟩ := h
  cases ci with
  | axiomInfo v => exact ⟨v, rfl⟩
  | defnInfo => rw [h2.1] at ht; exact absurd ht (by decide)
  | thmInfo => rw [h2] at ht; exact absurd ht (by decide)
  | indInfo => rw [h2.1] at ht; exact absurd ht (by decide)
  | ctorInfo => rw [h2.1] at ht; exact absurd ht (by decide)
  | recInfo => rw [h2.1] at ht; exact absurd ht (by decide)

theorem cie_tag3 {EB : BitVec 64} {H : List (BitVec 64)} {o : Nat} {ci : IConstantInfo} (h : CIE EB H o ci)
    (ht : H[o]? = some (BitVec.ofNat 64 3)) : ∃ v caps, ci = .indInfo v caps := by
  obtain ⟨-, h2⟩ := h
  cases ci with
  | indInfo v caps => exact ⟨v, caps, rfl⟩
  | axiomInfo => rw [h2] at ht; exact absurd ht (by decide)
  | defnInfo => rw [h2.1] at ht; exact absurd ht (by decide)
  | thmInfo => rw [h2] at ht; exact absurd ht (by decide)
  | ctorInfo => rw [h2.1] at ht; exact absurd ht (by decide)
  | recInfo => rw [h2.1] at ht; exact absurd ht (by decide)

theorem cie_tag4 {EB : BitVec 64} {H : List (BitVec 64)} {o : Nat} {ci : IConstantInfo} (h : CIE EB H o ci)
    (ht : H[o]? = some (BitVec.ofNat 64 4)) : ∃ v np nf T, ci = .ctorInfo v np nf T := by
  obtain ⟨-, h2⟩ := h
  cases ci with
  | ctorInfo v np nf T => exact ⟨v, np, nf, T, rfl⟩
  | axiomInfo => rw [h2] at ht; exact absurd ht (by decide)
  | defnInfo => rw [h2.1] at ht; exact absurd ht (by decide)
  | thmInfo => rw [h2] at ht; exact absurd ht (by decide)
  | indInfo => rw [h2.1] at ht; exact absurd ht (by decide)
  | recInfo => rw [h2.1] at ht; exact absurd ht (by decide)

theorem cie_tag5 {EB : BitVec 64} {H : List (BitVec 64)} {o : Nat} {ci : IConstantInfo} (h : CIE EB H o ci)
    (ht : H[o]? = some (BitVec.ofNat 64 5)) : ∃ v mi rp k rs, ci = .recInfo v mi rp k rs := by
  obtain ⟨-, h2⟩ := h
  cases ci with
  | recInfo v mi rp k rs => exact ⟨v, mi, rp, k, rs, rfl⟩
  | axiomInfo => rw [h2] at ht; exact absurd ht (by decide)
  | defnInfo => rw [h2.1] at ht; exact absurd ht (by decide)
  | thmInfo => rw [h2] at ht; exact absurd ht (by decide)
  | indInfo => rw [h2.1] at ht; exact absurd ht (by decide)
  | ctorInfo => rw [h2.1] at ht; exact absurd ht (by decide)

/-- A small count read back. -/
theorem natE_eq {H : List (BitVec 64)} {i n k : Nat} (h : NatE H i n) (w : BitVec 64) (hw : H[i]? = some w)
    (hk : k < 2 ^ 63) (he : w = BitVec.ofNat 64 k) : n = k := by
  rw [h.1] at hw
  have : BitVec.ofNat 64 n = BitVec.ofNat 64 k := (Option.some.inj hw).trans he
  exact (UD.ofNat_eq_iff_small n k (by have := h.2; omega) (by omega)).mp this

/-- **A stored constant at pin `i`'s name of tag `tg`**, else a hang. -/
theorem specR_findTagI {α : Type} {C : Ctx} (hok : CtxOK C)
    (hcG : C.code.lookup fMemoGet = some ([(pG, .one), (pLen, .one)], memoGetBody, .one))
    (hcP : C.code.lookup fMemoProbe = some ([(pG, .one), (pLen, .one)], memoProbeBody, .one))
    {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64} {m : AM α}
    {R : α → BitVec 64 → AState → PState σ → Prop} (i tg : Nat) (hi : i < pinCount)
    (hD : kqF ∈ D ∧ kqG ∈ D ∧ kqE ∈ D) (hkb : Γ.get lKb = some C.KB)
    (hk : ∀ ci o (Γ' : Env), C.fe.find? C.pins.names[i]! = some ci → CIE C.EB C.EH o ci →
      C.EH[o]? = some (BitVec.ofNat 64 tg) → Γ'.get kqG = some (ecell C o) →
      (∀ y, y ≠ kqF → y ≠ kqG → y ≠ kqE → Γ'.get y = Γ.get y) →
      SpecR (Inv C s Γ' [] D) rest s m R) :
    SpecR (Inv C s Γ M D) (findTagP C i tg rest) s m R := by
  have hi' : i < C.pins.names.size := by rw [hok.pinsRel.1]; exact hi
  unfold findTagP
  refine specR_envLoadI kqF _ (C.PO + i) _ hD.1 rfl (hok.pinsRel.2.1 i hi') ?_
  refine specR_envFindI hok hcG hcP kqF (vv kqF) C.pins.names[i] hD.1 (by simp [sev, Env.get_cons])
    (by rw [Env.get_cons, ite_eq_right_iff.mpr (fun e => absurd e (by decide))]; exact hkb) ?_
  have hrel := find_rel hok C.pins.names[i]
  have hb : C.pins.names[i]! = C.pins.names[i] := by simp [hi']
  revert hrel
  rcases hfn : C.fe.find? C.pins.names[i] with _ | ci0
  · intro hrel
    simp only at hrel
    rw [hrel]
    exact specR_ifI _ 1 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
  · intro ⟨o', hm, hci⟩
    rw [hm]
    refine specR_atEntry fun t ht => ?_
    have hoE : o' < C.EN := Nat.lt_of_lt_of_le (cie_lt hci) ht.sr.env.1.len
    refine specR_ifI _ 0 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact ecell_succ_ne hok hoE)
      (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_assignI kqG _ (ecell C o') hD.2.1 (by simp [sev, optWG, Env.get_cons, BitVec.add_sub_cancel]) ?_
    have hlt := cie_lt hci
    refine specR_envLoadI kqE (vv kqG) o' _ hD.2.2 (by simp [sev_vv, Env.get_cons])
      (List.getElem?_eq_getElem hlt) ?_
    refine specR_guardNeC kqE _ tg (get_head _ _ _) (fun htg => ?_)
    refine hk ci0 o' _ (by rw [hb, hfn]) hci (by rw [List.getElem?_eq_getElem hlt, htg])
      (by simp +decide [Env.get_cons]) (fun y h1 h2 h3 => ?_)
    simp only [Env.get_cons, ite_eq_right_iff.mpr (fun e => absurd e h1), ite_eq_right_iff.mpr (fun e => absurd e h2),
      ite_eq_right_iff.mpr (fun e => absurd e h3)]

/-- **A stored count**: word `k` of the stored constant is `n`, else a hang. -/
theorem specR_fieldI {α : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (k n o : Nat) (w : BitVec 64) (hD : kqE ∈ D)
    (hg : Γ.get kqG = some (ecell C o)) (hw : C.EH[o + k]? = some w)
    (hk : w = BitVec.ofNat 64 n → SpecR (Inv C s ((kqE, w) :: Γ) M D) rest s m R) :
    SpecR (Inv C s Γ M D) (fieldP k n rest) s m R := by
  unfold fieldP
  refine specR_envLoadI kqE _ (o + k) w hD (by simp [sev, sev_vv, hg, ecell_addk]) hw ?_
  exact specR_guardNeC kqE w n (get_head _ _ _) hk

theorem cellA_add16 (C : Ctx) (k : Nat) : cellA C k + 16 = cellA C (k + 2) := by
  rw [show (16 : BitVec 64) = 8 + 8 from rfl, ← BitVec.add_assoc, cellA_add8, cellA_add8]

/-- Two constant values with equal handles. -/
theorem internCI_of_plain {ci : ConLeche.ConstantInfo} {s s' : AState} {r : IConstantInfo}
    (ho : InternRerun.Off s.store) (h : plainCI ci s = .ok (r, s')) : ConRon.Arena.internCI ci s = .ok (r, s') := by
  obtain ⟨-, m', e, -⟩ := internCI_plain ci ∅ s r s' ho (memoOK_empty s) h
  unfold ConRon.Arena.internCI
  simp [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, e]

end

end ConPanqueque.T.Quot
