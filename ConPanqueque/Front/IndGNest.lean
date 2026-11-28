import ConPanqueque.Front.IndGType

/-! # The inductive line, general: is the block nested?

`indNestAny(kba, kbn, tpz, I, nT)`: `1` when some type record `i ≥ I` (`fIndTypesAt`) has `numNested ≠ 0`,
else `0`.  The twin's `validateIndD` computes `tys.any (·.numNested != 0)` and skips the recursor records'
count checks at a nested block.  The store and the heap are only read. -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V ConPanqueque.ConsModel ConPanqueque.ConsTbl
open ConRon.Arena ConRon.Arena.Frontend

namespace ConPanqueque.Front

open ConPanqueque.T ConPanqueque.Scan
open ConLeche.Frontend (IdTable CVRec IndTypeRec IndCtorRec IndRecRec RuleRec scanIndTypes scanIndType)

set_option autoImplicit false

variable {σ : Type}

def fNestAny := ofString "indNestAny"

def naPs : List MlS := [kBA, kBN, ilTpz, ilI, ilNt]
def naL : List MlS := [ilQ, ilX, ilZ]

def naTail : ProgHOL 64 :=
  .seq (.call (some (some (.local, ilZ), none)) fNestAny
    [vv kBA, vv kBN, vv ilTpz, .op .add [vv ilI, .const 1], vv ilNt]) (.return (vv ilZ))

def naCore : ProgHOL 64 :=
  .ite (.cmp .lower (vv ilI) (vv ilNt))
    (.seq (callTo ilQ fIndTypesAt [vv kBA, vv kBN, vv ilTpz, vv ilI])
    (.seq (callTo ilX (fItF 7) [vv kBA, vv kBN, vv ilQ])
    (.ite (.cmp .notEqual (vv ilX) (.const 0)) (.return (.const 1)) naTail)))
    (.return (.const 0))

def naVals (C : Ctx) (bufJ bsz pT I nT : Nat) : List (BitVec 64) :=
  [cellA C bufJ, BitVec.ofNat 64 bsz, BitVec.ofNat 64 pT, BitVec.ofNat 64 I, BitVec.ofNat 64 nT]

abbrev naEnv (C : Ctx) (bufJ bsz pT I nT : Nat) : Env := ctxEnv C ++ naPs.zip (naVals C bufJ bsz pT I nT)

theorem naEnv_get (C : Ctx) (bufJ bsz pT I nT : Nat) :
    (naEnv C bufJ bsz pT I nT).get kBA = some (cellA C bufJ) ∧
    (naEnv C bufJ bsz pT I nT).get kBN = some (BitVec.ofNat 64 bsz) ∧
    (naEnv C bufJ bsz pT I nT).get ilTpz = some (BitVec.ofNat 64 pT) ∧
    (naEnv C bufJ bsz pT I nT).get ilI = some (BitVec.ofNat 64 I) ∧
    (naEnv C bufJ bsz pT I nT).get ilNt = some (BitVec.ofNat 64 nT) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp +decide [naEnv, ctxEnv, naPs, naVals, Env.get]

theorem naL_none (C : Ctx) (bufJ bsz pT I nT : Nat) : ∀ z, z ∈ naL → (naEnv C bufJ bsz pT I nT).get z = none :=
  Knot.params_none C naL naPs _ (by decide) (by decide)

/-- Is some type record from `I` on nested? -/
def nestFrom (tys : List IndTypeRec) (I : Nat) : Bool := (tys.drop I).any (·.numNested != 0)

theorem nestFrom_end (tys : List IndTypeRec) : nestFrom tys tys.length = false := by simp [nestFrom]

theorem nestFrom_cons (tys : List IndTypeRec) (I : Nat) (hI : I < tys.length) :
    nestFrom tys I = ((tys[I].numNested != 0) || nestFrom tys (I + 1)) := by
  unfold nestFrom
  rw [List.drop_eq_getElem_cons hI, List.any_cons]

theorem natW_zero_iff (x : Nat) : Scan.natW x = 0 ↔ x = 0 := by
  constructor
  · intro h; exact natW_eq_small (n := 0) (by unfold B55; decide) h
  · intro h; subst h; rfl

/-- The answer: the twin's `nested` bit over the types from `I`; the heap and the state unchanged. -/
def NaPost (C : Ctx) (s : AState) (tys : List IndTypeRec) (I : Nat) : Unit → BitVec 64 → AState → PState σ → Prop :=
  fun _ w s' u => s' = s ∧ SR C s u ∧ w = bw (nestFrom tys I = true)

theorem naCore_spec (C0 : Ctx) (hok : CtxOK C0) (cc : ILCodes σ C0)
    (hcN : C0.code.lookup fNestAny = some (naPs.map (fun p => (p, ShapeHOL.one)), prologue naL naCore, .one))
    (s : AState) (bufJ : Nat) (b : ByteArray) (hbuf : BufOK C0 bufJ b)
    (tys : List IndTypeRec) (pT eT : USize) (hpT : scanIndTypes b pT = .ok tys eT) (hnT : tys.length < B55) :
    ∀ n I, tys.length - I = n → I ≤ tys.length →
      SpecR (Inv (σ := σ) C0 s (naEnv C0 bufJ b.size pT.toNat I tys.length) [] (ctxLocals ++ naL)) naCore s
        (pure ()) (NaPost C0 s tys I) := by
  have hplat := hbuf.plat
  have hB : B55 = 2 ^ 55 := rfl
  intro n
  induction n with
  | zero =>
    intro I hn hI
    have hI' : I = tys.length := by omega
    subst hI'
    obtain ⟨-, -, -, gI, gN⟩ := naEnv_get C0 bufJ b.size pT.toNat tys.length tys.length
    unfold naCore
    refine specR_ifI _ _ (sev_lower_nat _ ilI ilNt _ _ gI gN (by omega) (by omega))
      (fun hw => absurd (bw_ne0 hw) (Nat.lt_irrefl _)) (fun _ => ?_)
    exact specR_returnI (.const 0) 0 rfl (fun u hu => ⟨rfl, sr_of_eq hu.sr rfl rfl rfl rfl, by
      rw [nestFrom_end]; rfl⟩)
  | succ n ih =>
    intro I hn hI
    have hIn : I < tys.length := by omega
    let base := naEnv C0 bufJ b.size pT.toNat I tys.length
    obtain ⟨gBA, gBN, gTp, gI, gN⟩ := naEnv_get C0 bufJ b.size pT.toNat I tys.length
    unfold naCore
    refine specR_ifI _ _ (sev_lower_nat _ ilI ilNt _ _ gI gN (by omega) (by omega))
      (fun _ => ?_) (fun hw => absurd hIn (bw_eq0 hw))
    have hD : ∀ x ∈ naL, x ∈ ctxLocals ++ naL := fun x hx => by simp [hx]
    have g0 : ∀ y, y ∉ naL → base.get y = base.get y := fun _ _ => rfl
    refine specR_scan4 hok bufJ b hbuf ilQ fIndTypesAt ilTpz (vv ilI) _ pT.toNat I _ (hD ilQ (by decide))
      cc.typesAt gBA gBN gTp (by simpa [sev, vv] using gI)
      (fun u hb hu l1 l2 l3 l4 => indTypeAt_sound u _ b hplat hb (cc.sc u hu) (cc.ic u hu) pT eT tys hpT I
        (by omega) l1 l2 l3 l4) (fun wq hq => ?_)
    obtain ⟨q, eq, rfl, hqb, hsq⟩ := hq hIn
    have k1 := keepL_cons g0 ilQ (BitVec.ofNat 64 q.toNat) (by decide)
    refine specR_scan3 hok bufJ b hbuf ilX (fItF 7) ilQ _ q.toNat _ (hD ilX (by decide)) (cc.typeF 7 (by decide))
      ((k1 _ (by decide)).trans gBA) ((k1 _ (by decide)).trans gBN) (by envg)
      (fun u hb hu l1 l2 l3 => indTypeField_sound u _ b hplat hb (cc.sc u hu) q hqb l1 l2 l3 7 (by decide) _ eq hsq)
      (fun w7 hw7 => ?_)
    simp only [IndTypeField] at hw7; subst hw7
    have k2 := keepL_cons k1 ilX (Scan.natW tys[I].numNested) (by decide)
    refine specR_ifI _ (bw (Scan.natW tys[I].numNested ≠ 0)) (sev_ne_c _ ilX _ 0 (by envg)) (fun hw => ?_) (fun hw => ?_)
    · have hne : tys[I].numNested ≠ 0 := fun e => bw_ne0 hw (by rw [e]; rfl)
      refine specR_returnI (.const 1) 1 rfl (fun u hu => ⟨rfl, sr_of_eq hu.sr rfl rfl rfl rfl, ?_⟩)
      rw [nestFrom_cons tys I hIn]
      simp [hne, bw]
    · have he : tys[I].numNested = 0 := (natW_zero_iff _).mp (by simpa using bw_eq0 hw)
      unfold naTail
      refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => pure ()) rfl ?_
      refine specR_protoCall (C := C0) ilZ fNestAny naPs (by decide) naL naCore
        [vv kBA, vv kBN, vv ilTpz, .op .add [vv ilI, .const 1], vv ilNt]
        (naVals C0 bufJ b.size pT.toNat (I + 1) tys.length) rfl (hD ilZ (by decide)) hcN ?_
        (naL_none C0 bufJ b.size pT.toNat (I + 1) tys.length)
        (NaPost C0 s tys (I + 1))
        (fun _ _ _ _ _ ⟨h0, h1, h2⟩ => ⟨h0, sr_of_eq h1 rfl rfl rfl rfl, h2⟩)
        (ih (I + 1) (by omega) (by omega))
        (fun _ w s'' H'' => s'' = s ∧ H'' = C0.H ∧ w = bw (nestFrom tys (I + 1) = true))
        (fun a w s'' u ⟨h0, h1, h2⟩ => ⟨C0.H, ⟨h0, rfl, h2⟩, by rw [ctxH_self, h0]; exact h1⟩) ?_
      · simp only [EvAll, naVals, sev, vv]
        refine ⟨(k2 _ (by decide)).trans gBA, (k2 _ (by decide)).trans gBN, (k2 _ (by decide)).trans gTp, ?_,
          (k2 _ (by decide)).trans gN, trivial⟩
        rw [(k2 _ (by decide)).trans gI]; simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
      · intro a w s'' H'' ⟨h0, h1, h2⟩
        subst h0; subst h1
        rw [ctxH_self]
        refine specR_returnI (vv ilZ) w (by simp [sev, vv, ConPanqueque.T.Env.get_cons]) (fun u hu => ?_)
        refine ⟨rfl, sr_of_eq hu.sr rfl rfl rfl rfl, ?_⟩
        rw [h2, nestFrom_cons tys I hIn]
        simp [he]

end ConPanqueque.Front
