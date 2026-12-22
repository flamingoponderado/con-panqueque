import ConPanqueque.T.Str.StrCtor
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# Small pieces of the literal rules

* `constNil(n)`, `constZero(n)`: the twin's `constE n` (`.const n []`) and `constEZero n` (`.const n [.zero]`).
* `projTblOk(t, i, ctor, np, nf)`: the twin's `projTableOk`; `strTblOk()`, `byteTblOk()`: the two tables of the
  literals' structures.
* step lemmas for these calls, for `forallE`, and for Boolean results.
-/

namespace ConPanqueque.T.Str

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big

/-! ## Boolean expressions -/

theorem sev_eqB {Γ : Env} {e1 e2 : ExpHOL 64} {v1 v2 : BitVec 64} {b : Bool} (h1 : sev Γ e1 = some v1)
    (h2 : sev Γ e2 = some v2) (hb : b = true ↔ v1 = v2) : sev Γ (.cmp .equal e1 e2) = some (boolW b) := by
  simp only [sev, h1, h2]
  by_cases h : v1 = v2
  · rw [hb.mpr h]; simp [h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, boolW]
  · have : b = false := by cases b <;> simp_all
    simp [h, this, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, boolW]

theorem sev_andB {Γ : Env} {e1 e2 : ExpHOL 64} {a b : Bool} (h1 : sev Γ e1 = some (boolW a))
    (h2 : sev Γ e2 = some (boolW b)) : sev Γ (.op .and [e1, e2]) = some (boolW (a && b)) := by
  simp only [sev, h1, h2]
  cases a <;> cases b <;> rfl

theorem sev_ltW {Γ : Env} {e1 e2 : ExpHOL 64} {x y : Nat} (b : Bool) (h1 : sev Γ e1 = some (BitVec.ofNat 64 x))
    (h2 : sev Γ e2 = some (BitVec.ofNat 64 y)) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (hb : b = true ↔ x < y) :
    sev Γ (.cmp .lower e1 e2) = some (boolW b) := by
  simp only [sev, h1, h2]
  have e : (BitVec.ofNat 64 x).toNat < (BitVec.ofNat 64 y).toNat ↔ x < y := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have e' : (Flapjack.Compiler.Encoders.Asm.wordCmpHOL .lower (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = true) ↔ x < y := by
    simp only [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, BitVec.lt_def, decide_eq_true_eq]; exact e
  show some (if _ then _ else _) = _
  by_cases h : x < y
  · rw [hb.mpr h]; simp only [e'.mpr h]; rfl
  · have hf : b = false := by
      cases b
      · rfl
      · exact absurd (hb.mp rfl) h
    have : ¬ Flapjack.Compiler.Encoders.Asm.wordCmpHOL .lower (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = true := fun q => h (e'.mp q)
    rw [hf]; simp only [this]; rfl

theorem sev_ltB {Γ : Env} {e1 e2 : ExpHOL 64} {x y : Nat} (b : Bool) (h1 : sev Γ e1 = some (BitVec.ofNat 64 x))
    (h2 : sev Γ e2 = some (BitVec.ofNat 64 y)) (hx : x < 2 ^ 63) (hy : y < 2 ^ 63) (hb : b = true ↔ x < y) :
    sev Γ (.cmp .lower e1 e2) = some (boolW b) := sev_ltW b h1 h2 (by omega) (by omega) hb

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h; have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · rintro rfl; rfl

theorem idx_eqB {k : IdxKind} (a b : Idx k) : (a == b) = true ↔ Enc.idxW a = Enc.idxW b :=
  ⟨fun h => by rw [eq_of_beq h], fun h => by rw [Enc.idxW_inj h]; exact beq_self_eq_true b⟩

/-! ## The functions -/

def ceN := ofString "cen"
def ceE := ofString "cee"
def ceR := ofString "cer"
def fConstE := ofString "constNil"

/-- `constNil(n)`: `.const n []`. -/
def ceBody (C : Ctx) : ProgHOL 64 := prologue [ceE, ceR]
  (.seq (.assign .local ceE (.load .one (.const (ecell C (C.PO + pinCount + 0)))))
  (.seq (.call (some (some (.local, ceR), none)) fInternConst [vv ceN, vv ceE])
  (.return (vv ceR))))

def czN := ofString "czn"
def czZ := ofString "czz"
def czK := ofString "czk"
def czR := ofString "czr"
def fConstZ := ofString "constZero"

/-- `constZero(n)`: `.const n [.zero]`. -/
def czBody (C : Ctx) : ProgHOL 64 := prologue [czZ, czK, czR]
  (.seq (.assign .local czZ (.load .one (.const (ecell C (C.PO + pinCount + 1)))))
  (allocP C czK (.const 8)
  (.seq (.store (vv czK) (vv czZ))
  (.seq (.call (some (some (.local, czZ), none)) fInternLs [vv czK, .const 1])
  (.seq (.call (some (some (.local, czR), none)) fInternConst [vv czN, vv czZ])
  (.return (vv czR)))))))

/-- `x := constNil(pin i); rest`. -/
def cE (C : Ctx) (i : Nat) (x : MlS) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local x (.load .one (.const (ecell C (C.PO + i)))))
    (.seq (.call (some (some (.local, x), none)) fConstE [vv x]) rest)

/-- `x := constZero(pin i); rest`. -/
def cZ (C : Ctx) (i : Nat) (x : MlS) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local x (.load .one (.const (ecell C (C.PO + i)))))
    (.seq (.call (some (some (.local, x), none)) fConstZ [vv x]) rest)

/-- `x := app(f, a); rest`, `x := forallE(d, b); rest`. -/
def cApp (x f a : MlS) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.call (some (some (.local, x), none)) fInternApp [vv f, vv a]) rest
def cAll (x d b : MlS) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.call (some (some (.local, x), none)) fInternForallE [vv d, vv b]) rest

/-- The projection-table table's read at a name (`fe.findTable?`). -/
def tblGet (C : Ctx) (x : MlS) (en : ExpHOL 64) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.store (.op .add [vv lKb, .const (BitVec.ofNat 64 (8 * 0))]) en)
    (.seq (.call (some (some (.local, x), none)) fMemoGet [.const (C.mG .tbl), .const 1]) rest)

def ptT := ofString "ptt"
def ptI := ofString "pti"
def ptC := ofString "ptc"
def ptP := ofString "ptp"
def ptF := ofString "ptf"
def ptQ := ofString "ptq"
def ptX := ofString "ptx"
def ptA := ofString "pta"
def ptB := ofString "ptb"
def ptL := ofString "ptl"
def fProjTbl := ofString "projTblOk"
def ptParams : List MlS := [ptT, ptI, ptC, ptP, ptF]

/-- `projTblOk(t, i, ctor, np, nf)`. -/
def ptBody (C : Ctx) : ProgHOL 64 := prologue [ptQ, ptX, ptA, ptB, ptL]
  (tblGet C ptQ (vv ptT)
  (.ite (.cmp .equal (vv ptQ) (.const 0)) (.return (.const 0))
  (.seq (.assign .local ptQ (.op .sub [vv ptQ, .const 1]))
  (.seq (.assign .local ptX (.load .one (.op .add [vv ptQ, .const 32])))
  (.ite (.cmp .lower (vv ptI) (vv ptX))
    (.seq (.assign .local ptA (.load .one (.op .add [vv ptQ, .const 24])))
    (.seq (.assign .local ptB (.load .one (.op .add [vv ptQ, .const 16])))
    (.seq (.assign .local ptL (.load .one (.op .add [vv ptQ, .const 8])))
    (.seq (.assign .local ptL (.load .one (vv ptL)))
    (.return (.op .and [.op .and [.op .and [.cmp .equal (vv ptA) (vv ptC), .cmp .equal (vv ptB) (vv ptP)],
      .cmp .equal (vv ptX) (vv ptF)], .cmp .equal (vv ptL) (.const 0)]))))))
    (.return (.const 0)))))))

def fStrTbl := ofString "strTblOk"
def fByteTbl := ofString "byteTblOk"

/-- `strTblOk()`, `byteTblOk()`. -/
def pairTblBody (C : Ctx) (iT iC : Nat) (i nf : BitVec 64) : ProgHOL 64 := prologue [ptT, ptC, ptQ]
  (.seq (.assign .local ptT (.load .one (.const (ecell C (C.PO + iT)))))
  (.seq (.assign .local ptC (.load .one (.const (ecell C (C.PO + iC)))))
  (.seq (.call (some (some (.local, ptQ), none)) fProjTbl [vv ptT, .const i, vv ptC, .const 0, .const nf])
  (.return (vv ptQ)))))
def strTblBody (C : Ctx) : ProgHOL 64 := pairTblBody C PIN_STRING PIN_STRING_OF_BYTE_ARRAY 1 2
def byteTblBody (C : Ctx) : ProgHOL 64 := pairTblBody C PIN_BYTE_ARRAY PIN_BYTE_ARRAY_MK 0 1

/-- The code these pieces call, and the pieces themselves. -/
structure PartCodes (C : Ctx) : Prop where
  ic : C.code.lookup fInternConst = some ([(lEn, .one), (lEus, .one)], constBody, .one)
  ls : C.code.lookup fInternLs = some ([(pKey, .one), (lEc, .one)], internLsBody, .one)
  ia : C.code.lookup fInternApp = some ([(lEf, .one), (lEa, .one)], internAppBody, .one)
  fa : C.code.lookup fInternForallE = some ([(lEf, .one), (lEa, .one)], bin2Body forDataE 15, .one)
  mg : C.code.lookup fMemoGet = some ([(pG, .one), (pLen, .one)], memoGetBody, .one)
  mp : C.code.lookup fMemoProbe = some ([(pG, .one), (pLen, .one)], memoProbeBody, .one)
  ce : C.code.lookup fConstE = some ([(ceN, .one)], ceBody C, .one)
  cz : C.code.lookup fConstZ = some ([(czN, .one)], czBody C, .one)
  pt : C.code.lookup fProjTbl = some (ptParams.map (fun p => (p, ShapeHOL.one)), ptBody C, .one)
  st : C.code.lookup fStrTbl = some ([], strTblBody C, .one)
  bt : C.code.lookup fByteTbl = some ([], byteTblBody C, .one)

theorem partCodes_H {C : Ctx} (hc : PartCodes C) (H : List (BitVec 64)) : PartCodes (ctxH C H) :=
  ⟨hc.ic, hc.ls, hc.ia, hc.fa, hc.mg, hc.mp, hc.ce, hc.cz, hc.pt, hc.st, hc.bt⟩

section
variable {σ : Type}

theorem postE_of {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {t : PState σ} {a : EIdx}
    {H : List (BitVec 64)} (hp : C.H <+: H) (ht : Inv (ctxH C H) s Γ M D t) :
    PostE C a (Enc.idxW a) s (emptyLocalsHOLFinite t) :=
  ⟨rfl, sr_weakenH (sr_of_eq (u := emptyLocalsHOLFinite t) ht.sr rfl rfl rfl rfl) hp⟩

theorem postB_of {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {t : PState σ} (b : Bool)
    (ht : Inv C s Γ M D t) : PostB C b (boolW b) s (emptyLocalsHOLFinite t) :=
  ⟨C.H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩

/-- `x := f(es); return x` against a handle-returning computation. -/
theorem callE_ret {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {m : AM EIdx}
    (x f : MlS) (ps : List MlS) (es : List (ExpHOL 64)) (B : ProgHOL 64) (vs : List (BitVec 64))
    (hnd : ps.Nodup) (hl : vs.length = ps.length)
    (hx : x ∈ D) (hC : C.code.lookup f = some (ps.map (fun p => (p, ShapeHOL.one)), B, .one))
    (hes : EvAll (fun e v => sev Γ e = some v) es vs)
    (hspec : SpecR (Pre (σ := σ) C s (ps.zip vs)) B s m (PostE C)) :
    SpecR (Inv (σ := σ) C s Γ M D) (.seq (.call (some (some (.local, x), none)) f es) (.return (vv x))) s m (PostE C) := by
  refine specR_congr (m' := m >>= fun r => pure r) (by simp) ?_
  exact ILP.callE_spec x f ps es B vs hnd hl hx hC hes hspec fun h s' =>
    specR_returnI _ (Enc.idxW h) (by simp) (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

/-- A Boolean call that may grow the heap; the continuation stays at the caller's image. -/
theorem callB_spec {β : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {m : AM Bool} {k : Bool → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (x f : MlS) (ps : List MlS) (es : List (ExpHOL 64)) (B : ProgHOL 64) (vs : List (BitVec 64))
    (hnd : ps.Nodup) (hl : vs.length = ps.length)
    (hx : x ∈ D) (hC : C.code.lookup f = some (ps.map (fun p => (p, ShapeHOL.one)), B, .one))
    (hes : EvAll (fun e v => sev Γ e = some v) es vs)
    (hspec : SpecR (Pre (σ := σ) C s (ps.zip vs)) B s m (PostB C))
    (hk : ∀ b s', SpecR (Inv C s' ((x, boolW b) :: Γ) [] D) rest s' (k b) R) :
    SpecR (Inv C s Γ M D) (.seq (.call (some (some (.local, x), none)) f es) rest) s (m >>= k) R :=
  specR_callNIM x f ps es B vs hnd hl hx hC hes (PostB C) (fun _ _ _ _ ⟨_, hp, _, h⟩ => sr_weakenH h hp)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ps vs hl hlk) hspec)
    (fun b w s' st ⟨_, _, hw, _⟩ => by subst hw; exact hk b s')

theorem callB_ret {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {m : AM Bool}
    (x f : MlS) (ps : List MlS) (es : List (ExpHOL 64)) (B : ProgHOL 64) (vs : List (BitVec 64))
    (hnd : ps.Nodup) (hl : vs.length = ps.length)
    (hx : x ∈ D) (hC : C.code.lookup f = some (ps.map (fun p => (p, ShapeHOL.one)), B, .one))
    (hes : EvAll (fun e v => sev Γ e = some v) es vs)
    (hspec : SpecR (Pre (σ := σ) C s (ps.zip vs)) B s m (PostB C)) :
    SpecR (Inv (σ := σ) C s Γ M D) (.seq (.call (some (some (.local, x), none)) f es) (.return (vv x))) s m (PostB C) := by
  refine specR_congr (m' := m >>= fun r => pure r) (by simp) ?_
  exact callB_spec x f ps es B vs hnd hl hx hC hes hspec fun b s' =>
    specR_returnI _ (boolW b) (by simp) (fun t ht => postB_of b ht)

theorem forall_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (s : AState) (f a : EIdx) :
    SpecR (Pre (σ := σ) C s ([lEf, lEa].zip [Enc.idxW f, Enc.idxW a])) (bin2Body forDataE 15) s
      (internE (.forallE f a)) (PostE C) :=
  bin2_body_spec C hok forDataE 15 internForallEE (fun st f a => st.internForallE f a)
    (fun t st f a hR kbd lkb lef lea ldir lfle hw =>
      eInternForallE_spec ra t C.L C.FLn C.FLl C.FLs C.FLe C.KB st f a hR hok.sepFor kbd (kb_ne_kb8 _) hok.b0For
        hok.b1For lkb lef lea ldir lfle hw)
    (fun s f a t hsr => internForallEE_eq s f a (Nat.le_trans (tabAt_size_le hsr.e.p6) (hok.sepFor.cap 0 (by decide)))
      (Nat.le_trans (tabAt_size_le hsr.e.s6) (hok.sepFor.cap 1 (by decide))))
    (fun s f a h s' hw h1 h2 hr => internForallEE_wf hw h1 h2 hr) s f a

/-- **`constNil`**. -/
theorem ce_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hci : C.code.lookup fInternConst = some ([(lEn, .one), (lEus, .one)], constBody, .one)) (s : AState) (n : NIdx) :
    SpecR (σ := σ) (Pre C s ([ceN].zip [Enc.idxW n])) (ceBody C) s (constE n) (PostE C) := by
  refine specR_prologue (postE_locals C) (Knot.params_none C _ [ceN] _ (by decide) (by decide)) ?_
  unfold constE emptyLevels
  refine specR_pinXI hok pinEmptyLevels 0 C.pins.emptyLevels _ (fun s hp => pinEmptyLevels_run hok hp)
    (pin_emptyLevels_cell hok) ceE (by decide) ?_
  exact callE_ret ceR fInternConst [lEn, lEus] _ constBody [Enc.idxW n, Enc.idxW C.pins.emptyLevels] (by decide) rfl
    (by decide) hci ⟨by simp +decide [Env.get, ctxEnv], by simp, trivial⟩ (const_body_spec ra C hok s n _)

/-- **`constZero`**. -/
theorem cz_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hci : C.code.lookup fInternConst = some ([(lEn, .one), (lEus, .one)], constBody, .one))
    (hls : C.code.lookup fInternLs = some ([(pKey, .one), (lEc, .one)], internLsBody, .one)) (s : AState) (n : NIdx) :
    SpecR (σ := σ) (Pre C s ([czN].zip [Enc.idxW n])) (czBody C) s (constEZero n) (PostE C) := by
  refine specR_prologue (postE_locals C) (Knot.params_none C _ [czN] _ (by decide) (by decide)) ?_
  unfold constEZero zeroLevel
  refine specR_pinXI hok pinZeroLevel 1 C.pins.zeroLevel _ (fun s hp => pinZeroLevel_run hok hp)
    (pin_zeroLevel_cell hok) czZ (by decide) ?_
  refine specR_allocI czK (.const 8) 1 (by decide) (by decide) (fun _ => by simp [sev]) (fun H3 ws hpre hwl hcap => ?_)
  have hj : H3.length < (ctxH C (H3 ++ ws)).H.length := by show _ < (H3 ++ ws).length; simp; omega
  refine specR_heapStoreI (ctxOK_H hok _) (vv czK) (vv czZ) _ hj (Enc.idxW C.pins.zeroLevel) (by simp; rfl)
    (by simp +decide [Env.get]) ?_
  let H4 := (H3 ++ ws).set H3.length (Enc.idxW C.pins.zeroLevel)
  have hp0 : C.H <+: H4 := prefix_set_ge (hpre.trans (List.prefix_append _ _)) _ hpre.length_le _
  refine specR_congr (m' := internLsNode [C.pins.zeroLevel] >>= fun zs => internE (.const n zs)) rfl ?_
  refine specR_callNIA (C := ctxH C H4) czZ fInternLs [pKey, lEc] [vv czK, .const 1] internLsBody
    [cellA C H3.length, BitVec.ofNat 64 1] (by decide) rfl (by decide) hls ⟨by simp, rfl, trivial⟩
    (PostLs (ctxH (ctxH C H4) C.H)) (fun a w _ H' => H' = C.H ∧ w = Enc.idxW a)
    (fun a w s' st ⟨hw, hsr⟩ => ⟨C.H, ⟨rfl, hw⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [pKey, lEc] _ rfl hlk)
      (internLs_body_spec ra (ctxH C H4) (ctxOK_H hok H4) s [C.pins.zeroLevel] H3.length C.H hp0
        hpre.length_le (by show H3.length + 1 ≤ H4.length; simp [H4]; omega) (by simp)
        (fun j hj => by
          have : j = 0 := by simpa using hj
          subst this
          show ((H3 ++ ws).set H3.length _)[H3.length + 0]? = _
          rw [Nat.add_zero, List.getElem?_set_self (by simp; omega)]; simp)))
    (fun zs w s2 H' ⟨e, hw⟩ => ?_)
  subst e
  subst hw
  exact callE_ret (C := C) czR fInternConst [lEn, lEus] _ constBody [Enc.idxW n, Enc.idxW zs] (by decide) rfl
    (by decide) hci ⟨by simp +decide [Env.get, ctxEnv], by simp +decide [Env.get], trivial⟩ (const_body_spec ra C hok s2 n _)

/-- `x := constNil(pin i)` against the twin's pin read and `constE`. -/
theorem specR_cEI {β : Type} (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : PartCodes C)
    {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64} {k : EIdx → AM β}
    {R : β → BitVec 64 → AState → PState σ → Prop} (i : Nat) (hi : i < pinCount) (x : MlS) (hx : x ∈ D)
    (hk : ∀ h s', SpecR (Inv C s' ((x, Enc.idxW h) :: (x, Enc.idxW (C.pins.names[i]'(by rw [hok.pinsRel.1]; exact hi))) :: Γ)
      [] D) rest s' (k h) R) :
    SpecR (Inv C s Γ M D) (cE C i x rest) s (pinAt i >>= fun n => constE n >>= k) R := by
  refine specR_pinAtI hok i hi x hx ?_
  exact ILP.callE_spec x fConstE [ceN] [vv x] (ceBody C) [Enc.idxW _] (by decide) rfl hx hc.ce
    ⟨by simp, trivial⟩ (ce_spec ra C hok hc.ic s _) hk

/-- `x := constZero(pin i)` against the twin's pin read and `constEZero`. -/
theorem specR_cZI {β : Type} (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : PartCodes C)
    {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64} {k : EIdx → AM β}
    {R : β → BitVec 64 → AState → PState σ → Prop} (i : Nat) (hi : i < pinCount) (x : MlS) (hx : x ∈ D)
    (hk : ∀ h s', SpecR (Inv C s' ((x, Enc.idxW h) :: (x, Enc.idxW (C.pins.names[i]'(by rw [hok.pinsRel.1]; exact hi))) :: Γ)
      [] D) rest s' (k h) R) :
    SpecR (Inv C s Γ M D) (cZ C i x rest) s (pinAt i >>= fun n => constEZero n >>= k) R := by
  refine specR_pinAtI hok i hi x hx ?_
  exact ILP.callE_spec x fConstZ [czN] [vv x] (czBody C) [Enc.idxW _] (by decide) rfl hx hc.cz
    ⟨by simp, trivial⟩ (cz_spec ra C hok hc.ic hc.ls s _) hk

theorem specR_cAppI {β : Type} (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : PartCodes C)
    {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64} {k : EIdx → AM β}
    {R : β → BitVec 64 → AState → PState σ → Prop} (x yf ya : MlS) (f a : EIdx) (hx : x ∈ D)
    (h1 : Γ.get yf = some (Enc.idxW f)) (h2 : Γ.get ya = some (Enc.idxW a))
    (hk : ∀ h s', SpecR (Inv C s' ((x, Enc.idxW h) :: Γ) [] D) rest s' (k h) R) :
    SpecR (Inv C s Γ M D) (cApp x yf ya rest) s (internE (.app f a) >>= k) R :=
  specR_internAppI ra hok hc.ia x (vv yf) (vv ya) f a hx (by simpa using h1) (by simpa using h2) hk

theorem specR_cAllI {β : Type} (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : PartCodes C)
    {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64} {k : EIdx → AM β}
    {R : β → BitVec 64 → AState → PState σ → Prop} (x yd yb : MlS) (d b : EIdx) (hx : x ∈ D)
    (h1 : Γ.get yd = some (Enc.idxW d)) (h2 : Γ.get yb = some (Enc.idxW b))
    (hk : ∀ h s', SpecR (Inv C s' ((x, Enc.idxW h) :: Γ) [] D) rest s' (k h) R) :
    SpecR (Inv C s Γ M D) (cAll x yd yb rest) s (internE (.forallE d b) >>= k) R :=
  ILP.callE_spec x fInternForallE [lEf, lEa] [vv yd, vv yb] _ [Enc.idxW d, Enc.idxW b] (by decide) rfl hx hc.fa
    ⟨by simpa using h1, by simpa using h2, trivial⟩ (forall_spec ra C hok s d b) hk

/-! ## The projection tables -/

theorem tbl_at {C : Ctx} (hok : CtxOK C) (n : NIdx) :
    match C.fe.findTable? n with
    | none => C.tblM[n]? = none
    | some tb => ∃ o, C.tblM[n]? = some (ecell C o) ∧ TblE C.EB C.EH o tb := hok.envRel.2 n

theorem tblE_lt' {EB : BitVec 64} {H : List (BitVec 64)} {o : Nat} {tb : IProjTable} (h : TblE EB H o tb) :
    o < H.length := (List.getElem?_eq_some_iff.mp h.1).1

theorem specR_tblGetI {β : Type} {C : Ctx} (hok : CtxOK C) (hc : PartCodes C)
    {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64} {m : AM β}
    {R : β → BitVec 64 → AState → PState σ → Prop}
    (x : MlS) (en : ExpHOL 64) (n : NIdx) (hx : x ∈ D) (hen : sev Γ en = some (Enc.idxW n))
    (hkb : Γ.get lKb = some C.KB)
    (hk : SpecR (Inv C s ((x, optWG id C.tblM[n]?) :: Γ) [] D) rest s m R) :
    SpecR (Inv C s Γ M D) (tblGet C x en rest) s m R := by
  refine specR_storeKBI hok 0 (by decide) en (Enc.idxW n) hen hkb ?_
  refine specR_congr (m' := (pure C.tblM[n]? : AM (Option (BitVec 64))) >>= fun _ => m) rfl ?_
  exact specR_memoGetGI (K := NIdx) (V := BitVec 64) encNI_inj (C.mG .tbl) (C.mg .tbl) C.tblM n _ rfl
    (fun u hu => hu.env.2.2.1) hc.mg hc.mp x (.const (C.mG .tbl)) (.const 1) hx rfl rfl (by simp [encNI])
    (fun u hM j hj => by
      have e : j = 0 := by simp [encNI] at hj; omega
      subst e; exact hM _ (Enc.idxW n) (by simp)) hk

/-- **`projTblOk`**: the twin's `projTableOk`. -/
theorem pt_spec (C : Ctx) (hok : CtxOK C) (hc : PartCodes C) (s : AState) (T : NIdx) (i : Nat) (ct : NIdx) (np nf : Nat)
    (hi : i < 2 ^ 63) (hnp : np < 2 ^ 63) (hnf : nf < 2 ^ 63) :
    SpecR (σ := σ) (Pre C s (ptParams.zip [Enc.idxW T, BitVec.ofNat 64 i, Enc.idxW ct, BitVec.ofNat 64 np,
      BitVec.ofNat 64 nf])) (ptBody C) s (pure (projTableOk C.fe T i ct np nf)) (PostB C) := by
  refine specR_prologue (postB_locals C) (Knot.params_none C _ ptParams _ (by decide) (by decide)) ?_
  refine specR_tblGetI hok hc ptQ (vv ptT) T (by decide) (by simp +decide [Env.get, ptParams, ctxEnv])
    (by simp +decide [Env.get, ptParams, ctxEnv]) ?_
  have hrel := tbl_at hok T
  cases hf : C.fe.findTable? T with
  | none =>
    simp only [hf] at hrel
    rw [hrel, show projTableOk C.fe T i ct np nf = false by unfold projTableOk IFEnv.findProj?; rw [hf]]
    refine specR_ifI _ 1 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
      (fun h => absurd h (by decide))
    exact specR_returnI _ (boolW false) rfl (fun t ht => postB_of false ht)
  | some tb =>
    simp only [hf] at hrel
    obtain ⟨o, hM, htb⟩ := hrel
    rw [hM]
    refine specR_atEntry fun t0 ht0 => ?_
    have hoE : o < C.EN := Nat.lt_of_lt_of_le (tblE_lt' htb) ht0.sr.env.1.len
    refine specR_ifI _ 0 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact ecell_succ_ne hok hoE)
      (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_assignI ptQ _ (ecell C o) (by decide) (by simp [sev, optWG]; exact BitVec.add_sub_cancel _ _) ?_
    obtain ⟨_, ⟨wl, hwl, hl⟩, hNp, hCt, hNf, _⟩ := htb
    have off : ∀ k : Nat, ecell C o + BitVec.ofNat 64 (8 * k) = ecell C (o + k) := ecell_add C o
    refine specR_envLoadI ptX _ (o + 4) _ (by decide) (by simp +decide [sev, Env.get]; exact off 4) hNf.1 ?_
    have hT : projTableOk C.fe T i ct np nf = if i < tb.numFields then
        (tb.ctor == ct && tb.numParams == np && tb.numFields == nf && tb.levelParams.isEmpty) else false := by
      unfold projTableOk IFEnv.findProj?; rw [hf]; dsimp only; by_cases h : i < tb.numFields
      · simp only [h, ite_true]; rfl
      · simp only [h, ite_false]
    rw [hT]
    by_cases hin : i < tb.numFields
    · rw [ite_eq_left hin]
      refine specR_ifI _ (boolW true) (sev_ltB (x := i) (y := tb.numFields) _ (by simp +decide [Env.get, ptParams, ctxEnv]) (by simp) (by omega) hNf.2 (by simp [hin])) (fun _ => ?_) (fun h => absurd h (by decide))
      refine specR_envLoadI ptA _ (o + 3) _ (by decide) (by simp +decide [sev, Env.get]; exact off 3) hCt ?_
      refine specR_envLoadI ptB _ (o + 2) _ (by decide) (by simp +decide [sev, Env.get]; exact off 2) hNp.1 ?_
      refine specR_envLoadI ptL _ (o + 1) _ (by decide) (by simp +decide [sev, Env.get]; exact off 1) hwl ?_
      obtain ⟨ol, rfl, hbl⟩ := hl
      refine specR_envLoadI ptL _ ol _ (by decide) (by simp; rfl) hbl.1 ?_
      refine specR_returnI _ (boolW (tb.ctor == ct && tb.numParams == np && tb.numFields == nf &&
        tb.levelParams.isEmpty)) ?_ (fun t ht => postB_of _ ht)
      refine sev_andB (sev_andB (sev_andB (sev_eqB (v1 := Enc.idxW tb.ctor) (v2 := Enc.idxW ct) (by simp +decide [Env.get])
          (by simp +decide [Env.get, ptParams, ctxEnv]) (idx_eqB _ _))
        (sev_eqB (v1 := BitVec.ofNat 64 tb.numParams) (v2 := BitVec.ofNat 64 np) (by simp +decide [Env.get])
          (by simp +decide [Env.get, ptParams, ctxEnv]) ?_))
        (sev_eqB (v1 := BitVec.ofNat 64 tb.numFields) (v2 := BitVec.ofNat 64 nf) (by simp +decide [Env.get])
          (by simp +decide [Env.get, ptParams, ctxEnv]) ?_))
        (sev_eqB (v1 := BitVec.ofNat 64 (tb.levelParams.map Enc.idxW).length) (v2 := BitVec.ofNat 64 0)
          (by simp +decide [Env.get]) rfl ?_)
      · rw [ofNat_inj (by have := hNp.2; omega) (by omega)]; simp
      · rw [ofNat_inj (by have := hNf.2; omega) (by omega)]; simp
      · have hln : (tb.levelParams.map Enc.idxW).length < 2 ^ 63 := by
          have h1 := blkAt_len (H := C.EH) (o := ol) hbl
          have h2 := ht0.sr.env.1.len
          have h3 := hok.envLay
          omega
        rw [ofNat_inj (by omega) (by omega)]; simp
    · rw [ite_eq_right hin]
      refine specR_ifI _ (boolW false) (sev_ltB (x := i) (y := tb.numFields) _ (by simp +decide [Env.get, ptParams, ctxEnv]) (by simp) (by omega) hNf.2 (by simp [hin])) (fun h => absurd h (by decide)) (fun _ => ?_)
      exact specR_returnI _ (boolW false) rfl (fun t ht => postB_of false ht)

theorem pair_spec (C : Ctx) (hok : CtxOK C) (hc : PartCodes C) (s : AState) (iT iC i nf : Nat) (hT : iT < pinCount)
    (hC : iC < pinCount) (hi : i < 2 ^ 63) (hnf : nf < 2 ^ 63) :
    SpecR (σ := σ) (Pre C s (([] : List MlS).zip [])) (pairTblBody C iT iC (BitVec.ofNat 64 i) (BitVec.ofNat 64 nf)) s
      (pinAt iT >>= fun sn => pinAt iC >>= fun ob => pure (projTableOk C.fe sn i ob 0 nf)) (PostB C) := by
  refine specR_prologue (postB_locals C) (Knot.params_none C _ [] _ (by decide) (by decide)) ?_
  refine specR_pinAtI hok iT hT ptT (by decide) ?_
  refine specR_pinAtI hok iC hC ptC (by decide) ?_
  exact callB_ret ptQ fProjTbl ptParams _ (ptBody C) [Enc.idxW _, BitVec.ofNat 64 i, Enc.idxW _, BitVec.ofNat 64 0,
    BitVec.ofNat 64 nf] (by decide) rfl (by decide) hc.pt ⟨by simp +decide [Env.get], rfl, by simp, rfl, rfl, trivial⟩
    (pt_spec C hok hc s _ i _ 0 nf hi (by decide) hnf)

/-- **`strTblOk`**. -/
theorem st_spec (C : Ctx) (hok : CtxOK C) (hc : PartCodes C) (s : AState) :
    SpecR (σ := σ) (Pre C s (([] : List MlS).zip [])) (strTblBody C) s (strTableOk C.fe) (PostB C) :=
  pair_spec C hok hc s PIN_STRING PIN_STRING_OF_BYTE_ARRAY 1 2 (by decide) (by decide) (by decide) (by decide)

/-- **`byteTblOk`**. -/
theorem bt_spec (C : Ctx) (hok : CtxOK C) (hc : PartCodes C) (s : AState) :
    SpecR (σ := σ) (Pre C s (([] : List MlS).zip [])) (byteTblBody C) s (byteTableOk C.fe) (PostB C) :=
  pair_spec C hok hc s PIN_BYTE_ARRAY PIN_BYTE_ARRAY_MK 0 1 (by decide) (by decide) (by decide) (by decide)

end

end ConPanqueque.T.Str
