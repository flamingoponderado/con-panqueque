import ConPanqueque.Front.IndGRecIdx

/-! # The inductive line, general: the feature flags and the `all` lists

* `indFlagsOf(kba, kbn, tpz, I)`: the flags word (`flagOW`) of type record `I`: `0` when none of the five
  feature-flag keys is present, `flagW` when all five are; it hangs on a record with some of them.
* `indAllEq(kba, kbn, tn, cap, v2, ot, nT)`: the list at `v2`, resolved through the name table, is the list of
  the block's type names (read from the type records behind the pointer block `ot`), else it hangs.
* `indTypesAll(kba, kbn, tn, cap, tpz, I, nT, ot)`: so for the `all` list of every type record from `I` on.

The store is only read; the heap only grows. -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V ConPanqueque.ConsModel ConPanqueque.ConsTbl
open ConRon.Arena ConRon.Arena.Frontend

namespace ConPanqueque.Front

open ConPanqueque.T ConPanqueque.Scan
open ConLeche.Frontend (IdTable CVRec IndTypeRec IndCtorRec IndRecRec RuleRec scanIndTypes scanIndType scanNatList)

set_option autoImplicit false

variable {σ : Type}

def ilTpz := ofString "il_tpz"

theorem keepL_cons {base Γ : Env} {L : List MlS} (h : ∀ y, y ∉ L → Γ.get y = base.get y) (x : MlS) (v : BitVec 64)
    (hx : x ∈ L) : ∀ y, y ∉ L → Env.get ((x, v) :: Γ) y = base.get y := fun y hy => by
  rw [ConPanqueque.T.Env.get_cons, ite_eq_right (fun e => hy (by rw [e]; exact hx))]; exact h y hy

/-! ## The flags word -/

def fFlagsOf := ofString "indFlagsOf"
def ffPs : List MlS := [kBA, kBN, ilTpz, ilI]
def ffL : List MlS := [ilQ, ilA, ilB, ilD, ilX, ilY]

/-- `a + 2 e`. -/
def hornE (a : MlS) (e : ExpHOL 64) : ExpHOL 64 := .op .add [vv a, .shift .lsl e (.const 1)]

/-- From the five key words: the flags word. -/
def ffTail : ProgHOL 64 :=
  .ite (.cmp .notEqual (vv ilA) (.const sentW))
    (.ite (.cmp .notEqual (vv ilB) (.const sentW))
    (.ite (.cmp .notEqual (vv ilD) (.const sentW))
    (.ite (.cmp .notEqual (vv ilX) (.const sentW))
    (.ite (.cmp .notEqual (vv ilY) (.const sentW))
      (.return (.op .add [.const 1, .shift .lsl (hornE ilA (hornE ilB (hornE ilD (hornE ilX (vv ilY))))) (.const 1)]))
      hang) hang) hang) hang)
    (.ite (.cmp .notEqual (vv ilB) (.const sentW)) hang
    (.ite (.cmp .notEqual (vv ilD) (.const sentW)) hang
    (.ite (.cmp .notEqual (vv ilX) (.const sentW)) hang
    (.ite (.cmp .notEqual (vv ilY) (.const sentW)) hang (.return (.const 0))))))

def ffCore : ProgHOL 64 :=
  .seq (callTo ilQ fIndTypesAt [vv kBA, vv kBN, vv ilTpz, vv ilI])
  (.seq (callTo ilA (fItF 10) [vv kBA, vv kBN, vv ilQ])
  (.seq (callTo ilB (fItF 11) [vv kBA, vv kBN, vv ilQ])
  (.seq (callTo ilD (fItF 12) [vv kBA, vv kBN, vv ilQ])
  (.seq (callTo ilX (fItF 13) [vv kBA, vv kBN, vv ilQ])
  (.seq (callTo ilY (fItF 14) [vv kBA, vv kBN, vv ilQ]) ffTail)))))

def ffVals (C : Ctx) (bufJ bsz pT I : Nat) : List (BitVec 64) :=
  [cellA C bufJ, BitVec.ofNat 64 bsz, BitVec.ofNat 64 pT, BitVec.ofNat 64 I]

theorem ffEnv_get (C : Ctx) (bufJ bsz pT I : Nat) :
    (ctxEnv C ++ ffPs.zip (ffVals C bufJ bsz pT I)).get kBA = some (cellA C bufJ) ∧
    (ctxEnv C ++ ffPs.zip (ffVals C bufJ bsz pT I)).get kBN = some (BitVec.ofNat 64 bsz) ∧
    (ctxEnv C ++ ffPs.zip (ffVals C bufJ bsz pT I)).get ilTpz = some (BitVec.ofNat 64 pT) ∧
    (ctxEnv C ++ ffPs.zip (ffVals C bufJ bsz pT I)).get ilI = some (BitVec.ofNat 64 I) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp +decide [ctxEnv, ffPs, ffVals, Env.get]

/-- The answer: the record's flags, and that it has all of the keys or none. -/
def FfPost (C : Ctx) (s : AState) (t : IndTypeRec) : Unit → BitVec 64 → AState → PState σ → Prop :=
  fun _ w s' u => s' = s ∧ SR C s u ∧ indTypeRecFlagsPartial t = false ∧ w = T.Ind.flagOW (indTypeRecFlags t)

theorem flagWord_ne (x : Bool) : flagWord (some x) ≠ sentW := by cases x <;> decide

theorem ffTail_spec (C : Ctx) (s : AState) (Γ : Env) (D : List MlS) (t : IndTypeRec)
    (hA : Γ.get ilA = some (flagWord t.isImpredicative)) (hB : Γ.get ilB = some (flagWord t.isK))
    (hD : Γ.get ilD = some (flagWord t.hasProjections)) (hX : Γ.get ilX = some (flagWord t.hasEta))
    (hY : Γ.get ilY = some (flagWord t.hasLargeElim)) :
    SpecR (Inv (σ := σ) C s Γ [] D) ffTail s (pure ()) (FfPost C s t) := by
  have nn : ∀ o : Option Bool, bw (flagWord o ≠ sentW) ≠ 0 → ∃ x, o = some x := by
    intro o h
    cases o with
    | none => exact absurd rfl (bw_ne0 h)
    | some x => exact ⟨x, rfl⟩
  have zz : ∀ o : Option Bool, bw (flagWord o ≠ sentW) = 0 → o = none := by
    intro o h
    cases o with
    | none => rfl
    | some x => exact absurd (flagWord_ne x) (bw_eq0 h)
  unfold ffTail
  refine specR_ifI _ _ (sev_ne_c _ ilA _ sentW hA) (fun h1 => ?_) (fun h1 => ?_)
  · obtain ⟨a, ha⟩ := nn _ h1
    refine specR_ifI _ _ (sev_ne_c _ ilB _ sentW hB) (fun h2 => ?_) (fun _ => specR_hangI)
    obtain ⟨b, hb⟩ := nn _ h2
    refine specR_ifI _ _ (sev_ne_c _ ilD _ sentW hD) (fun h3 => ?_) (fun _ => specR_hangI)
    obtain ⟨d, hd⟩ := nn _ h3
    refine specR_ifI _ _ (sev_ne_c _ ilX _ sentW hX) (fun h4 => ?_) (fun _ => specR_hangI)
    obtain ⟨x, hx⟩ := nn _ h4
    refine specR_ifI _ _ (sev_ne_c _ ilY _ sentW hY) (fun h5 => ?_) (fun _ => specR_hangI)
    obtain ⟨y, hy⟩ := nn _ h5
    rw [ha] at hA; rw [hb] at hB; rw [hd] at hD; rw [hx] at hX; rw [hy] at hY
    refine specR_returnI _ (T.Ind.flagW ⟨a, b, d, x, y⟩) ?_ (fun u hu => ⟨rfl, sr_of_eq hu.sr rfl rfl rfl rfl, ?_, ?_⟩)
    · simp only [sev, vv, hornE, hA, hB, hD, hX, hY]
      cases a <;> cases b <;> cases d <;> cases x <;> cases y <;> rfl
    · simp [indTypeRecFlagsPartial, indTypeRecFlags, ha, hb, hd, hx, hy]
    · simp [indTypeRecFlags, ha, hb, hd, hx, hy, T.Ind.flagOW]
  · have ha := zz _ h1
    refine specR_ifI _ _ (sev_ne_c _ ilB _ sentW hB) (fun _ => specR_hangI) (fun h2 => ?_)
    have hb := zz _ h2
    refine specR_ifI _ _ (sev_ne_c _ ilD _ sentW hD) (fun _ => specR_hangI) (fun h3 => ?_)
    have hd := zz _ h3
    refine specR_ifI _ _ (sev_ne_c _ ilX _ sentW hX) (fun _ => specR_hangI) (fun h4 => ?_)
    have hx := zz _ h4
    refine specR_ifI _ _ (sev_ne_c _ ilY _ sentW hY) (fun _ => specR_hangI) (fun h5 => ?_)
    have hy := zz _ h5
    refine specR_returnI (.const 0) 0 rfl (fun u hu => ⟨rfl, sr_of_eq hu.sr rfl rfl rfl rfl, ?_, ?_⟩)
    · simp [indTypeRecFlagsPartial, indTypeRecFlags, ha, hb, hd, hx, hy]
    · simp [indTypeRecFlags, ha, T.Ind.flagOW]

theorem ffCore_spec (C : Ctx) (hok : CtxOK C) (cc : ILCodes σ C) (s : AState) (bufJ : Nat) (b : ByteArray)
    (hbuf : BufOK C bufJ b) (tys : List IndTypeRec) (pT eT : USize) (hpT : scanIndTypes b pT = .ok tys eT)
    (I : Nat) (hI : I < tys.length) (hnT : tys.length < B55) :
    SpecR (Inv (σ := σ) C s (ctxEnv C ++ ffPs.zip (ffVals C bufJ b.size pT.toNat I)) [] (ctxLocals ++ ffL)) ffCore s
      (pure ()) (FfPost C s tys[I]) := by
  have hplat := hbuf.plat
  have hB : B55 = 2 ^ 55 := rfl
  obtain ⟨gBA, gBN, gTp, gI⟩ := ffEnv_get C bufJ b.size pT.toNat I
  have hD : ∀ x ∈ ffL, x ∈ ctxLocals ++ ffL := fun x hx => by simp [hx]
  unfold ffCore
  refine specR_scan4 hok bufJ b hbuf ilQ fIndTypesAt ilTpz (vv ilI) _ pT.toNat I _ (hD ilQ (by decide))
    cc.typesAt gBA gBN gTp (by simpa [sev, vv] using gI)
    (fun u hb hu l1 l2 l3 l4 => indTypeAt_sound u _ b hplat hb (cc.sc u hu) (cc.ic u hu) pT eT tys hpT I
      (by omega) l1 l2 l3 l4) (fun wq hq => ?_)
  obtain ⟨q, eq, rfl, hqb, hsq⟩ := hq hI
  refine specR_scan3 hok bufJ b hbuf ilA (fItF 10) ilQ _ q.toNat _ (hD ilA (by decide)) (cc.typeF 10 (by decide))
    (by envg; exact gBA) (by envg; exact gBN) (by envg)
    (fun u hb hu l1 l2 l3 => indTypeField_sound u _ b hplat hb (cc.sc u hu) q hqb l1 l2 l3 10 (by decide) _ eq hsq)
    (fun wa hwa => ?_)
  simp only [IndTypeField] at hwa; subst hwa
  refine specR_scan3 hok bufJ b hbuf ilB (fItF 11) ilQ _ q.toNat _ (hD ilB (by decide)) (cc.typeF 11 (by decide))
    (by envg; exact gBA) (by envg; exact gBN) (by envg)
    (fun u hb hu l1 l2 l3 => indTypeField_sound u _ b hplat hb (cc.sc u hu) q hqb l1 l2 l3 11 (by decide) _ eq hsq)
    (fun wb hwb => ?_)
  simp only [IndTypeField] at hwb; subst hwb
  refine specR_scan3 hok bufJ b hbuf ilD (fItF 12) ilQ _ q.toNat _ (hD ilD (by decide)) (cc.typeF 12 (by decide))
    (by envg; exact gBA) (by envg; exact gBN) (by envg)
    (fun u hb hu l1 l2 l3 => indTypeField_sound u _ b hplat hb (cc.sc u hu) q hqb l1 l2 l3 12 (by decide) _ eq hsq)
    (fun wd hwd => ?_)
  simp only [IndTypeField] at hwd; subst hwd
  refine specR_scan3 hok bufJ b hbuf ilX (fItF 13) ilQ _ q.toNat _ (hD ilX (by decide)) (cc.typeF 13 (by decide))
    (by envg; exact gBA) (by envg; exact gBN) (by envg)
    (fun u hb hu l1 l2 l3 => indTypeField_sound u _ b hplat hb (cc.sc u hu) q hqb l1 l2 l3 13 (by decide) _ eq hsq)
    (fun wx hwx => ?_)
  simp only [IndTypeField] at hwx; subst hwx
  refine specR_scan3 hok bufJ b hbuf ilY (fItF 14) ilQ _ q.toNat _ (hD ilY (by decide)) (cc.typeF 14 (by decide))
    (by envg; exact gBA) (by envg; exact gBN) (by envg)
    (fun u hb hu l1 l2 l3 => indTypeField_sound u _ b hplat hb (cc.sc u hu) q hqb l1 l2 l3 14 (by decide) _ eq hsq)
    (fun wy hwy => ?_)
  simp only [IndTypeField] at hwy; subst hwy
  exact ffTail_spec C s _ _ tys[I] (by envg) (by envg) (by envg) (by envg) (by envg)

/-- `x := indFlagsOf(…, e); rest`. -/
theorem specR_flagsI {β : Type} (C : Ctx) (hok : CtxOK C) (cc : ILCodes σ C)
    (hcF : C.code.lookup fFlagsOf = some (ffPs.map (fun p => (p, ShapeHOL.one)), prologue ffL ffCore, .one))
    {s : AState} {Γ : Env} {M : Mem} {D : List MlS} (bufJ : Nat) (b : ByteArray)
    (hbuf : BufOK C bufJ b) (tys : List IndTypeRec) (pT eT : USize) (hpT : scanIndTypes b pT = .ok tys eT)
    (I : Nat) (hI : I < tys.length) (hnT : tys.length < B55) (x : MlS) (hx : x ∈ D) (eI : ExpHOL 64)
    (hBA : Γ.get kBA = some (cellA C bufJ)) (hBN : Γ.get kBN = some (BitVec.ofNat 64 b.size))
    (hTp : Γ.get ilTpz = some (BitVec.ofNat 64 pT.toNat)) (hE : sev Γ eI = some (BitVec.ofNat 64 I))
    {m : AM β} {R : β → BitVec 64 → AState → PState σ → Prop} (rest : ProgHOL 64)
    (hk : indTypeRecFlagsPartial tys[I] = false →
      SpecR (Inv C s ((x, T.Ind.flagOW (indTypeRecFlags tys[I])) :: Γ) [] D) rest s m R) :
    SpecR (Inv C s Γ M D) (.seq (.call (some (some (.local, x), none)) fFlagsOf [vv kBA, vv kBN, vv ilTpz, eI]) rest)
      s m R := by
  refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => m) rfl ?_
  refine specR_protoCall (C := C) x fFlagsOf ffPs (by decide) ffL ffCore [vv kBA, vv kBN, vv ilTpz, eI]
    (ffVals C bufJ b.size pT.toNat I) rfl hx hcF
    ⟨by simpa [sev, vv] using hBA, by simpa [sev, vv] using hBN, by simpa [sev, vv] using hTp, hE, trivial⟩
    (Knot.params_none C ffL ffPs _ (by decide) (by decide)) (FfPost C s tys[I])
    (fun _ _ _ _ _ ⟨h0, h1, h2, h3⟩ => ⟨h0, sr_of_eq h1 rfl rfl rfl rfl, h2, h3⟩)
    (ffCore_spec C hok cc s bufJ b hbuf tys pT eT hpT I hI hnT)
    (fun _ w s'' H'' => s'' = s ∧ H'' = C.H ∧ indTypeRecFlagsPartial tys[I] = false ∧
      w = T.Ind.flagOW (indTypeRecFlags tys[I]))
    (fun a w s'' u ⟨h0, h1, h2, h3⟩ => ⟨C.H, ⟨h0, rfl, h2, h3⟩, by rw [ctxH_self, h0]; exact h1⟩) ?_
  intro a w s'' H'' ⟨h0, h1, h2, h3⟩
  subst h0; subst h1; subst h3
  rw [ctxH_self]
  exact hk h2

/-! ## A list of names against the block's types -/

def fAllCmp := ofString "indAllCmp"
def acPs : List MlS := [ilCB, ilOT, ilI, ilNt]
def acL : List MlS := [ilA, ilB, ilZ]

def acCore : ProgHOL 64 :=
  .ite (.cmp .lower (vv ilI) (vv ilNt))
    (.seq (.assign .local ilA (.load .one (slotE ilOT ilI 1)))
    (.seq (.assign .local ilA (.load .one (.op .add [vv ilA, .const 8])))
    (.seq (.assign .local ilB (.load .one (slotE ilCB ilI 1)))
    (.ite (.cmp .notEqual (vv ilB) (vv ilA)) hang
    (.seq (.call (some (some (.local, ilZ), none)) fAllCmp [vv ilCB, vv ilOT, .op .add [vv ilI, .const 1], vv ilNt])
      (.return (vv ilZ)))))))
    (.return (.const 0))

def acVals (C : Ctx) (cb ob I nT : Nat) : List (BitVec 64) :=
  [cellA C cb, cellA C ob, BitVec.ofNat 64 I, BitVec.ofNat 64 nT]

theorem acEnv_get (C : Ctx) (cb ob I nT : Nat) :
    (ctxEnv C ++ acPs.zip (acVals C cb ob I nT)).get ilCB = some (cellA C cb) ∧
    (ctxEnv C ++ acPs.zip (acVals C cb ob I nT)).get ilOT = some (cellA C ob) ∧
    (ctxEnv C ++ acPs.zip (acVals C cb ob I nT)).get ilI = some (BitVec.ofNat 64 I) ∧
    (ctxEnv C ++ acPs.zip (acVals C cb ob I nT)).get ilNt = some (BitVec.ofNat 64 nT) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp +decide [ctxEnv, acPs, acVals, Env.get]

/-- The two name lists agree from `I` on. -/
def AcPost (C : Ctx) (s : AState) (ws Tw : Nat → BitVec 64) (nT I : Nat) : Unit → BitVec 64 → AState → PState σ → Prop :=
  fun _ _ s' u => s' = s ∧ SR C s u ∧ ∀ i, I ≤ i → i < nT → ws i = Tw i

theorem acCore_spec (C : Ctx)
    (hcC : C.code.lookup fAllCmp = some (acPs.map (fun p => (p, ShapeHOL.one)), prologue acL acCore, .one))
    (s : AState) (ws Tw : Nat → BitVec 64) (cb ob nT : Nat) (hnT : nT < B55)
    (hcb : ∀ i, i < nT → C.H[cb + 1 + i]? = some (ws i))
    (hcell : ∀ i, i < nT → ∃ o, C.H[ob + 1 + i]? = some (cellA C o) ∧ C.H[o + 1]? = some (Tw i)) :
    ∀ n I, nT - I = n → I ≤ nT →
      SpecR (Inv (σ := σ) C s (ctxEnv C ++ acPs.zip (acVals C cb ob I nT)) [] (ctxLocals ++ acL)) acCore s
        (pure ()) (AcPost C s ws Tw nT I) := by
  have hB : B55 = 2 ^ 55 := rfl
  intro n
  induction n with
  | zero =>
    intro I hn hI
    have hI' : I = nT := by omega
    subst hI'
    obtain ⟨-, -, gI, gN⟩ := acEnv_get C cb ob I I
    unfold acCore
    refine specR_ifI _ _ (sev_lower_nat _ ilI ilNt _ _ gI gN (by omega) (by omega))
      (fun hw => absurd (bw_ne0 hw) (Nat.lt_irrefl _)) (fun _ => ?_)
    exact specR_returnI (.const 0) 0 rfl (fun u hu => ⟨rfl, sr_of_eq hu.sr rfl rfl rfl rfl, fun i h1 h2 => by omega⟩)
  | succ n ih =>
    intro I hn hI
    have hIn : I < nT := by omega
    obtain ⟨gC, gO, gI, gN⟩ := acEnv_get C cb ob I nT
    have hD : ∀ x ∈ acL, x ∈ ctxLocals ++ acL := fun x hx => by simp [hx]
    unfold acCore
    refine specR_ifI _ _ (sev_lower_nat _ ilI ilNt _ _ gI gN (by omega) (by omega))
      (fun _ => ?_) (fun hw => absurd hIn (bw_eq0 hw))
    obtain ⟨o, h1, h2⟩ := hcell I hIn
    refine specR_heapLoadV ilA (slotE ilOT ilI 1) (ob + 1 + I) _ h1 (hD ilA (by decide))
      (sev_slot _ _ ilOT ilI ob I 1 gO gI (by omega)) ?_
    refine specR_heapLoadV ilA (.op .add [vv ilA, .const 8]) (o + 1) _ h2 (hD ilA (by decide)) (by
      simp only [sev, vv, ConPanqueque.T.Env.get_cons, ite_true, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      rw [show (8 : BitVec 64) = 8 from rfl, cellA_add8]) ?_
    refine specR_heapLoadV ilB (slotE ilCB ilI 1) (cb + 1 + I) _ (hcb I hIn) (hD ilB (by decide))
      (sev_slot _ _ ilCB ilI cb I 1 (by envg; exact gC) (by envg; exact gI) (by omega)) ?_
    refine specR_eqGuardI ilB ilA (ws I) (Tw I) (by envg) (by envg) (fun heq => ?_)
    refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => pure ()) rfl ?_
    refine specR_protoCall (C := C) ilZ fAllCmp acPs (by decide) acL acCore
      [vv ilCB, vv ilOT, .op .add [vv ilI, .const 1], vv ilNt] (acVals C cb ob (I + 1) nT) rfl (hD ilZ (by decide)) hcC ?_
      (Knot.params_none C acL acPs _ (by decide) (by decide)) (AcPost C s ws Tw nT (I + 1))
      (fun _ _ _ _ _ ⟨h0, h1, h2⟩ => ⟨h0, sr_of_eq h1 rfl rfl rfl rfl, h2⟩)
      (ih (I + 1) (by omega) (by omega))
      (fun _ w s'' H'' => s'' = s ∧ H'' = C.H ∧ ∀ i, I + 1 ≤ i → i < nT → ws i = Tw i)
      (fun a w s'' u ⟨h0, h1, h2⟩ => ⟨C.H, ⟨h0, rfl, h2⟩, by rw [ctxH_self, h0]; exact h1⟩) ?_
    · exact ⟨by simp only [sev, vv]; envg; exact gC, by simp only [sev, vv]; envg; exact gO,
        sev_succ _ ilI I (by envg; exact gI), by simp only [sev, vv]; envg; exact gN, trivial⟩
    · intro a w s'' H'' ⟨h0, h1, h2⟩
      subst h0; subst h1
      rw [ctxH_self]
      refine specR_returnI (vv ilZ) w (by simp [sev, vv, ConPanqueque.T.Env.get_cons]) (fun u hu => ?_)
      refine ⟨rfl, sr_of_eq hu.sr rfl rfl rfl rfl, fun i h3 h4 => ?_⟩
      by_cases e : i = I
      · subst e; exact heq
      · exact h2 i (by omega) h4

def fAllEq := ofString "indAllEq"
def alPs : List MlS := [kBA, kBN, fTN, fCap, fV2, ilOT, ilNt]
def alL : List MlS := [ilCB, ilA, ilZ] ++ lbMods

def alCore (C : Ctx) : ProgHOL 64 :=
  lstBlkP C fTN
    (.seq (.assign .local ilCB (vv kKA0))
    (.seq (.assign .local ilA (.load .one (vv ilCB)))
    (.ite (.cmp .notEqual (vv ilA) (vv ilNt)) hang
    (.seq (.call (some (some (.local, ilZ), none)) fAllCmp [vv ilCB, vv ilOT, .const 0, vv ilNt])
      (.return (vv ilZ))))))

def alVals (C : Ctx) (bufJ bsz jN cap : Nat) (wp : BitVec 64) (ob nT : Nat) : List (BitVec 64) :=
  [cellA C bufJ, BitVec.ofNat 64 bsz, cellA C jN, BitVec.ofNat 64 cap, wp, cellA C ob, BitVec.ofNat 64 nT]

theorem alEnv_get (C : Ctx) (bufJ bsz jN cap : Nat) (wp : BitVec 64) (ob nT : Nat) :
    (ctxEnv C ++ alPs.zip (alVals C bufJ bsz jN cap wp ob nT)).get kBA = some (cellA C bufJ) ∧
    (ctxEnv C ++ alPs.zip (alVals C bufJ bsz jN cap wp ob nT)).get kBN = some (BitVec.ofNat 64 bsz) ∧
    (ctxEnv C ++ alPs.zip (alVals C bufJ bsz jN cap wp ob nT)).get fTN = some (cellA C jN) ∧
    (ctxEnv C ++ alPs.zip (alVals C bufJ bsz jN cap wp ob nT)).get fCap = some (BitVec.ofNat 64 cap) ∧
    (ctxEnv C ++ alPs.zip (alVals C bufJ bsz jN cap wp ob nT)).get fV2 = some wp ∧
    (ctxEnv C ++ alPs.zip (alVals C bufJ bsz jN cap wp ob nT)).get ilOT = some (cellA C ob) ∧
    (ctxEnv C ++ alPs.zip (alVals C bufJ bsz jN cap wp ob nT)).get ilNt = some (BitVec.ofNat 64 nT) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp +decide [ctxEnv, alPs, alVals, Env.get]

/-- The list `us`, resolved, is the block's type names. -/
def AllIs (st : StateD) (Ts : List NIdx) (us : List Nat) : Prop := us.map (fun x => st.names.get? x) = Ts.map some

def AlPost (C : Ctx) (s : AState) (st : StateD) (Ts : List NIdx) (us : List Nat) :
    Unit → BitVec 64 → AState → PState σ → Prop :=
  fun _ _ s' u => s' = s ∧ (∃ H', C.H <+: H' ∧ SR (ctxH C H') s u) ∧ AllIs st Ts us

/-- The code of the two list checks. -/
structure AllCodes (C : Ctx) : Prop where
  cmp : C.code.lookup fAllCmp = some (acPs.map (fun p => (p, ShapeHOL.one)), prologue acL acCore, .one)
  self : C.code.lookup fAllEq = some (alPs.map (fun p => (p, ShapeHOL.one)), prologue alL (alCore C), .one)

/-- The type names behind the pointer block at `ob`. -/
def TyNames (C : Ctx) (H : List (BitVec 64)) (ob : Nat) (Ts : List NIdx) : Prop :=
  ∀ i (hi : i < Ts.length), ∃ o, H[ob + 1 + i]? = some (cellA C o) ∧ H[o + 1]? = some (Enc.idxW Ts[i])

theorem tyNames_prefix {C : Ctx} {H H' : List (BitVec 64)} {ob : Nat} {Ts : List NIdx} (h : TyNames C H ob Ts)
    (hp : H <+: H') : TyNames C H' ob Ts := fun i hi =>
  let ⟨o, h1, h2⟩ := h i hi; ⟨o, getElem?_prefix hp h1, getElem?_prefix hp h2⟩

theorem alCore_spec (C : Ctx) (hok : CtxOK C) (cc : ILCodes σ C) (ac : AllCodes C) (s : AState) (st : StateD)
    (jN cap bufJ : Nat) (b : ByteArray) (hreln : TblRel C.H jN cap st.names) (hcap : 8 * cap < 2 ^ 64)
    (hcapN : cap ≤ natCap) (hbuf : BufOK C bufJ b) (us : List Nat) (wp : BitVec 64) (hus : ListAt b wp us)
    (Ts : List NIdx) (hnT : Ts.length < B55) (ob : Nat) (hT : TyNames C C.H ob Ts) :
    SpecR (Inv (σ := σ) C s (ctxEnv C ++ alPs.zip (alVals C bufJ b.size jN cap wp ob Ts.length)) []
      (ctxLocals ++ alL)) (alCore C) s (pure ()) (AlPost C s st Ts us) := by
  have hsm := hbuf.small
  have hB : B55 = 2 ^ 55 := rfl
  obtain ⟨gBA, gBN, gTN, gC, gV, gO, gN⟩ := alEnv_get C bufJ b.size jN cap wp ob Ts.length
  have hD : ∀ x ∈ alL, x ∈ ctxLocals ++ alL := fun x hx => List.mem_append_right _ hx
  have hul : us.length < 2 ^ 60 := by
    rcases hus with ⟨p0, e0, -, hsc0⟩ | ⟨h0, -⟩
    · have := scanNatList_len hsc0; omega
    · rw [h0]; simp
  unfold alCore
  refine lstBlk_spec C hok cc.nc cc.cN s _ [] _ (fun x hx => hD x (by simp [alL, hx])) fTN (by decide) st.names jN cap
    hreln hcap hcapN bufJ b hbuf us hul wp hus gTN gC gBA gBN gV _ (fun H1 cb Γ1 hp1 hcb hblk hall hka hkp => ?_)
  refine specR_assignI ilCB (vv kKA0) (cellA C cb) (hD ilCB (by decide)) (by simp only [sev, vv]; exact hka) ?_
  have hlenW : (tWords st.names us).length = us.length := by simp [tWords]
  refine specR_heapLoadV ilA (vv ilCB) cb (BitVec.ofNat 64 us.length) (by rw [← hlenW]; exact hblk.1)
    (hD ilA (by decide)) (by simp only [sev, vv]; envg; rfl) ?_
  refine specR_eqGuardI ilA ilNt (BitVec.ofNat 64 us.length) (BitVec.ofNat 64 Ts.length) (by envg)
    (by envg; rw [hkp _ (by decide)]; exact gN) (fun heq => ?_)
  have hlen : us.length = Ts.length := ofNat_inj64 (by omega) (by omega) heq
  let ws : Nat → BitVec 64 := fun i => (tWords st.names us).getD i 0
  let Tw : Nat → BitVec 64 := fun i => (Ts.map Enc.idxW).getD i 0
  refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => pure ()) rfl ?_
  refine specR_protoCall (C := ctxH C H1) ilZ fAllCmp acPs (by decide) acL acCore
    [vv ilCB, vv ilOT, .const 0, vv ilNt] (acVals (ctxH C H1) cb ob 0 Ts.length) rfl (hD ilZ (by decide)) ac.cmp ?_
    (Knot.params_none _ acL acPs _ (by decide) (by decide)) (AcPost (ctxH C H1) s ws Tw Ts.length 0)
    (fun _ _ _ _ _ ⟨h0, h1, h2⟩ => ⟨h0, sr_of_eq h1 rfl rfl rfl rfl, h2⟩)
    (acCore_spec (ctxH C H1) ac.cmp s ws Tw cb ob Ts.length hnT
      (fun i hi => by
        have h := hblk.2 i (by omega)
        show H1[cb + 1 + i]? = _
        simpa [ws, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < (tWords st.names us).length by omega)]
          using h)
      (fun i hi => by
        obtain ⟨o, h1, h2⟩ := tyNames_prefix hT hp1 i hi
        exact ⟨o, h1, by show H1[o + 1]? = _; simpa [Tw, List.getD_eq_getElem?_getD, hi] using h2⟩)
      Ts.length 0 (by omega) (Nat.zero_le _))
    (fun _ w s'' H'' => s'' = s ∧ H'' = H1 ∧ ∀ i, 0 ≤ i → i < Ts.length → ws i = Tw i)
    (fun a w s'' u ⟨h0, h1, h2⟩ => ⟨H1, ⟨h0, rfl, h2⟩, by rw [ctxH_ctxH, h0]; exact h1⟩) ?_
  · exact ⟨by simp only [sev, vv]; envg; rfl, by simp only [sev, vv]; envg; rw [hkp _ (by decide)]; exact gO, rfl,
      by simp only [sev, vv]; envg; rw [hkp _ (by decide)]; exact gN, trivial⟩
  · intro a w s'' H'' ⟨h0, h1, h2⟩
    subst h0; subst h1
    rw [ctxH_ctxH]
    refine specR_returnI (vv ilZ) w (by simp [sev, vv, ConPanqueque.T.Env.get_cons]) (fun u hu => ?_)
    refine ⟨rfl, ⟨H'', hp1, sr_of_eq hu.sr rfl rfl rfl rfl⟩, ?_⟩
    refine List.ext_getElem (by simp [hlen]) (fun i hi1 hi2 => ?_)
    simp only [List.length_map] at hi1 hi2
    have h := h2 i (Nat.zero_le _) hi2
    simp only [ws, Tw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < (tWords st.names us).length by omega),
      List.getElem?_eq_getElem (show i < (Ts.map Enc.idxW).length by simpa using hi2), Option.getD_some,
      List.getElem_map] at h
    rw [tWords_get _ _ i hi1] at h
    obtain ⟨T, hTi⟩ := Option.isSome_iff_exists.mp (hall i hi1)
    simp only [List.getElem_map]
    rw [hTi] at h ⊢
    rw [← Enc.idxW_inj h]; rfl

/-- `x := indAllEq(…); rest` at any image over the block's. -/
theorem specR_allEqI {β : Type} (C : Ctx) (hok : CtxOK C) (cc : ILCodes σ C) (ac : AllCodes C) {s : AState} {Γ : Env}
    {M : Mem} {D : List MlS} (st : StateD)
    (jN cap bufJ : Nat) (b : ByteArray) (hreln : TblRel C.H jN cap st.names) (hcap : 8 * cap < 2 ^ 64)
    (hcapN : cap ≤ natCap) (hbuf : BufOK C bufJ b) (us : List Nat) (wp : BitVec 64) (hus : ListAt b wp us)
    (Ts : List NIdx) (hnT : Ts.length < B55) (ob : Nat) (hT : TyNames C C.H ob Ts) (x : MlS) (hx : x ∈ D)
    (hBA : Γ.get kBA = some (cellA C bufJ)) (hBN : Γ.get kBN = some (BitVec.ofNat 64 b.size))
    (hTN : Γ.get fTN = some (cellA C jN)) (hC : Γ.get fCap = some (BitVec.ofNat 64 cap)) (hV : Γ.get fV2 = some wp)
    (hO : Γ.get ilOT = some (cellA C ob)) (hN : Γ.get ilNt = some (BitVec.ofNat 64 Ts.length))
    {m : AM β} {R : β → BitVec 64 → AState → PState σ → Prop} (rest : ProgHOL 64)
    (hk : ∀ H' w, C.H <+: H' → AllIs st Ts us → SpecR (Inv (ctxH C H') s ((x, w) :: Γ) [] D) rest s m R) :
    SpecR (Inv C s Γ M D) (.seq (.call (some (some (.local, x), none)) fAllEq
      [vv kBA, vv kBN, vv fTN, vv fCap, vv fV2, vv ilOT, vv ilNt]) rest) s m R := by
  refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => m) rfl ?_
  refine specR_protoCall (C := C) x fAllEq alPs (by decide) alL (alCore C)
    [vv kBA, vv kBN, vv fTN, vv fCap, vv fV2, vv ilOT, vv ilNt] (alVals C bufJ b.size jN cap wp ob Ts.length) rfl hx
    ac.self (by simp only [EvAll, alVals, sev, vv]; exact ⟨hBA, hBN, hTN, hC, hV, hO, hN, trivial⟩)
    (Knot.params_none C alL alPs _ (by decide) (by decide)) (AlPost C s st Ts us)
    (fun _ _ _ _ _ ⟨h0, ⟨H'', h1, h2⟩, h3⟩ => ⟨h0, ⟨H'', h1, sr_of_eq h2 rfl rfl rfl rfl⟩, h3⟩)
    (alCore_spec C hok cc ac s st jN cap bufJ b hreln hcap hcapN hbuf us wp hus Ts hnT ob hT)
    (fun _ w s'' H'' => s'' = s ∧ C.H <+: H'' ∧ AllIs st Ts us)
    (fun a w s'' u ⟨h0, ⟨H'', h1, h2⟩, h3⟩ => ⟨H'', ⟨h0, h1, h3⟩, by rw [h0]; exact h2⟩) ?_
  intro a w s'' H'' ⟨h0, h1, h2⟩
  subst h0
  exact hk H'' w h1 h2

/-! ## The type records' `all` lists -/

def fTypesAll := ofString "indTypesAll"
def taPs : List MlS := [kBA, kBN, fTN, fCap, ilTpz, ilI, ilNt, ilOT]
def taL : List MlS := [ilQ, fV2, ilZ]

def taCore : ProgHOL 64 :=
  .ite (.cmp .lower (vv ilI) (vv ilNt))
    (.seq (callTo ilQ fIndTypesAt [vv kBA, vv kBN, vv ilTpz, vv ilI])
    (.seq (callTo fV2 (fItF 2) [vv kBA, vv kBN, vv ilQ])
    (.seq (.call (some (some (.local, ilZ), none)) fAllEq [vv kBA, vv kBN, vv fTN, vv fCap, vv fV2, vv ilOT, vv ilNt])
    (.seq (.call (some (some (.local, ilZ), none)) fTypesAll
      [vv kBA, vv kBN, vv fTN, vv fCap, vv ilTpz, .op .add [vv ilI, .const 1], vv ilNt, vv ilOT])
      (.return (vv ilZ))))))
    (.return (.const 0))

def taVals (C : Ctx) (bufJ bsz jN cap pT I nT ob : Nat) : List (BitVec 64) :=
  [cellA C bufJ, BitVec.ofNat 64 bsz, cellA C jN, BitVec.ofNat 64 cap, BitVec.ofNat 64 pT, BitVec.ofNat 64 I,
    BitVec.ofNat 64 nT, cellA C ob]

theorem taEnv_get (C : Ctx) (bufJ bsz jN cap pT I nT ob : Nat) :
    (ctxEnv C ++ taPs.zip (taVals C bufJ bsz jN cap pT I nT ob)).get kBA = some (cellA C bufJ) ∧
    (ctxEnv C ++ taPs.zip (taVals C bufJ bsz jN cap pT I nT ob)).get kBN = some (BitVec.ofNat 64 bsz) ∧
    (ctxEnv C ++ taPs.zip (taVals C bufJ bsz jN cap pT I nT ob)).get fTN = some (cellA C jN) ∧
    (ctxEnv C ++ taPs.zip (taVals C bufJ bsz jN cap pT I nT ob)).get fCap = some (BitVec.ofNat 64 cap) ∧
    (ctxEnv C ++ taPs.zip (taVals C bufJ bsz jN cap pT I nT ob)).get ilTpz = some (BitVec.ofNat 64 pT) ∧
    (ctxEnv C ++ taPs.zip (taVals C bufJ bsz jN cap pT I nT ob)).get ilI = some (BitVec.ofNat 64 I) ∧
    (ctxEnv C ++ taPs.zip (taVals C bufJ bsz jN cap pT I nT ob)).get ilNt = some (BitVec.ofNat 64 nT) ∧
    (ctxEnv C ++ taPs.zip (taVals C bufJ bsz jN cap pT I nT ob)).get ilOT = some (cellA C ob) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp +decide [ctxEnv, taPs, taVals, Env.get]

def TaPost (C : Ctx) (s : AState) (st : StateD) (Ts : List NIdx) (tys : List IndTypeRec) (I : Nat) :
    Unit → BitVec 64 → AState → PState σ → Prop :=
  fun _ _ s' u => s' = s ∧ (∃ H', C.H <+: H' ∧ SR (ctxH C H') s u) ∧
    ∀ i (_ : I ≤ i) (hi : i < tys.length), AllIs st Ts tys[i].all

theorem taCore_spec (C0 : Ctx) (hok : CtxOK C0) (cc : ILCodes σ C0) (ac : AllCodes C0)
    (hcT : C0.code.lookup fTypesAll = some (taPs.map (fun p => (p, ShapeHOL.one)), prologue taL taCore, .one))
    (s : AState) (st : StateD) (jN cap bufJ : Nat) (b : ByteArray) (hreln : TblRel C0.H jN cap st.names)
    (hcap : 8 * cap < 2 ^ 64) (hcapN : cap ≤ natCap) (hbuf : BufOK C0 bufJ b)
    (tys : List IndTypeRec) (pT eT : USize) (hpT : scanIndTypes b pT = .ok tys eT) (hnT : tys.length < B55)
    (Ts : List NIdx) (hTl : Ts.length = tys.length) (ob : Nat) (hT : TyNames C0 C0.H ob Ts) :
    ∀ n I (H : List (BitVec 64)), tys.length - I = n → I ≤ tys.length → C0.H <+: H →
      SpecR (Inv (σ := σ) (ctxH C0 H) s (ctxEnv (ctxH C0 H) ++ taPs.zip (taVals (ctxH C0 H) bufJ b.size jN cap pT.toNat I
        tys.length ob)) [] (ctxLocals ++ taL)) taCore s (pure ()) (TaPost (ctxH C0 H) s st Ts tys I) := by
  have hplat := hbuf.plat
  have hB : B55 = 2 ^ 55 := rfl
  intro n
  induction n with
  | zero =>
    intro I H hn hI hp
    have hI' : I = tys.length := by omega
    subst hI'
    obtain ⟨-, -, -, -, -, gI, gN, -⟩ := taEnv_get (ctxH C0 H) bufJ b.size jN cap pT.toNat tys.length tys.length ob
    unfold taCore
    refine specR_ifI _ _ (sev_lower_nat _ ilI ilNt _ _ gI gN (by omega) (by omega))
      (fun hw => absurd (bw_ne0 hw) (Nat.lt_irrefl _)) (fun _ => ?_)
    exact specR_returnI (.const 0) 0 rfl (fun u hu => ⟨rfl, ⟨H, List.prefix_refl _, sr_of_eq hu.sr rfl rfl rfl rfl⟩,
      fun i h1 h2 => absurd h2 (by omega)⟩)
  | succ n ih =>
    intro I H hn hI hp
    have hIn : I < tys.length := by omega
    obtain ⟨gBA, gBN, gTN, gC, gTp, gI, gN, gO⟩ := taEnv_get (ctxH C0 H) bufJ b.size jN cap pT.toNat I tys.length ob
    have hD : ∀ x ∈ taL, x ∈ ctxLocals ++ taL := fun x hx => by simp [hx]
    have hokH := ctxOK_H hok H
    have hbufH := bufOK_prefix hbuf hp
    unfold taCore
    refine specR_ifI _ _ (sev_lower_nat _ ilI ilNt _ _ gI gN (by omega) (by omega))
      (fun _ => ?_) (fun hw => absurd hIn (bw_eq0 hw))
    refine specR_scan4 hokH bufJ b hbufH ilQ fIndTypesAt ilTpz (vv ilI) _ pT.toNat I _ (hD ilQ (by decide))
      cc.typesAt gBA gBN gTp (by simpa [sev, vv] using gI)
      (fun u hb hu l1 l2 l3 l4 => indTypeAt_sound u _ b hplat hb (cc.sc u hu) (cc.ic u hu) pT eT tys hpT I
        (by omega) l1 l2 l3 l4) (fun wq hq => ?_)
    obtain ⟨q, eq, rfl, hqb, hsq⟩ := hq hIn
    refine specR_scan3 hokH bufJ b hbufH fV2 (fItF 2) ilQ _ q.toNat _ (hD fV2 (by decide)) (cc.typeF 2 (by decide))
      (by envg; exact gBA) (by envg; exact gBN) (by envg)
      (fun u hb hu l1 l2 l3 => indTypeField_sound u _ b hplat hb (cc.sc u hu) q hqb l1 l2 l3 2 (by decide) _ eq hsq)
      (fun w2 hw2 => ?_)
    simp only [IndTypeField] at hw2
    refine specR_allEqI (ctxH C0 H) hokH (cc.toH H) ⟨ac.cmp, ac.self⟩ st jN cap bufJ b (tblRel_prefix hreln hp) hcap hcapN
      hbufH tys[I].all w2 hw2 Ts (by omega) ob (tyNames_prefix hT hp) ilZ (hD ilZ (by decide)) (by envg; exact gBA)
      (by envg; exact gBN) (by envg; exact gTN) (by envg; exact gC) (by envg) (by envg; exact gO)
      (by envg; rw [hTl]; exact gN) _ (fun H1 w1 hp1 hall => ?_)
    have hp1' : H <+: H1 := hp1
    refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => pure ()) rfl ?_
    refine specR_protoCall (C := ctxH C0 H1) ilZ fTypesAll taPs (by decide) taL taCore
      [vv kBA, vv kBN, vv fTN, vv fCap, vv ilTpz, .op .add [vv ilI, .const 1], vv ilNt, vv ilOT]
      (taVals (ctxH C0 H1) bufJ b.size jN cap pT.toNat (I + 1) tys.length ob) rfl (hD ilZ (by decide)) hcT ?_
      (Knot.params_none _ taL taPs _ (by decide) (by decide)) (TaPost (ctxH C0 H1) s st Ts tys (I + 1))
      (fun _ _ _ _ _ ⟨h0, ⟨H'', h1, h2⟩, h3⟩ => ⟨h0, ⟨H'', h1, sr_of_eq h2 rfl rfl rfl rfl⟩, h3⟩)
      (ih (I + 1) H1 (by omega) (by omega) (hp.trans hp1'))
      (fun _ w s'' H'' => s'' = s ∧ H1 <+: H'' ∧ ∀ i (_ : I + 1 ≤ i) (hi : i < tys.length), AllIs st Ts tys[i].all)
      (fun a w s'' u ⟨h0, ⟨H'', h1, h2⟩, h3⟩ => ⟨H'', ⟨h0, h1, h3⟩, by rw [h0]; exact h2⟩) ?_
    · exact ⟨by simp only [sev, vv]; envg; exact gBA, by simp only [sev, vv]; envg; exact gBN,
        by simp only [sev, vv]; envg; exact gTN, by simp only [sev, vv]; envg; exact gC,
        by simp only [sev, vv]; envg; exact gTp, sev_succ _ ilI I (by envg; exact gI),
        by simp only [sev, vv]; envg; exact gN, by simp only [sev, vv]; envg; exact gO, trivial⟩
    · intro a w s'' H'' ⟨h0, h1, h2⟩
      subst h0
      refine specR_returnI (vv ilZ) w (by simp [sev, vv, ConPanqueque.T.Env.get_cons]) (fun u hu => ?_)
      refine ⟨rfl, ⟨H'', hp1'.trans h1, sr_of_eq hu.sr rfl rfl rfl rfl⟩, fun i h3 h4 => ?_⟩
      by_cases e : i = I
      · subst e; exact hall
      · exact h2 i (by omega) h4

end ConPanqueque.Front
