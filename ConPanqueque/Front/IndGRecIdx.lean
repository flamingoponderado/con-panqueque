import ConPanqueque.Front.IndGCtor
import ConPanqueque.Front.IndGName
import ConPanqueque.Front.IndLineH

/-! # The inductive line, general: a recursor's index count against every type its name prefixes

`indRecIdxLoop(ob, I, nT, P, Y)`: for every type record `i ≥ I` (its stored constant through slot `i + 1`
of the pointer block at `ob`) whose name handle is `P`, its type's sort telescope (`fPiSortTele`) must
be absent or `Y - 1` long, else hang.  The twin's `checkRecIndicesD` runs this test over the types whose
name handle is the prefix of the recursor's name. -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V ConPanqueque.ConsModel ConPanqueque.ConsTbl
open ConRon.Arena ConRon.Arena.Frontend

namespace ConPanqueque.Front

open ConPanqueque.T ConPanqueque.Scan

set_option autoImplicit false

variable {σ : Type}

def fRecIdx := ofString "indRecIdxLoop"
def ilOT := ofString "il_ot"
def ilI := ofString "il_i"
def ilNt := ofString "il_nt"

def rxPs : List MlS := [ilOT, ilI, ilNt, ilX, ilY]
def rxL : List MlS := [ilA, ilB, ilD, ilZ]

def rxTail : ProgHOL 64 :=
  .seq (.call (some (some (.local, ilZ), none)) fRecIdx [vv ilOT, .op .add [vv ilI, .const 1], vv ilNt, vv ilX, vv ilY])
    (.return (vv ilZ))

def rxCore : ProgHOL 64 :=
  .ite (.cmp .lower (vv ilI) (vv ilNt))
    (.seq (.assign .local ilA (.load .one (slotE ilOT ilI 1)))
    (.seq (.assign .local ilB (.load .one (.op .add [vv ilA, .const 8])))
    (.ite (.cmp .equal (vv ilB) (vv ilX))
      (.seq (.assign .local ilB (.load .one (.op .add [vv ilA, .const 24])))
      (.seq (.call (some (some (.local, ilD), none)) T.Ind.fPiSortTele [.const b55W, vv ilB])
      (.ite (.op .and [.cmp .notEqual (vv ilD) (.const 0), .cmp .notEqual (vv ilD) (vv ilY)]) hang rxTail)))
      rxTail)))
    (.return (.const 0))

def rxVals (C : Ctx) (ob I nT : Nat) (P : NIdx) (y : Nat) : List (BitVec 64) :=
  [cellA C ob, BitVec.ofNat 64 I, BitVec.ofNat 64 nT, Enc.idxW P, BitVec.ofNat 64 y]

abbrev rxEnv (C : Ctx) (ob I nT : Nat) (P : NIdx) (y : Nat) : Env := ctxEnv C ++ rxPs.zip (rxVals C ob I nT P y)

theorem rxEnv_get (C : Ctx) (ob I nT : Nat) (P : NIdx) (y : Nat) :
    (rxEnv C ob I nT P y).get ilOT = some (cellA C ob) ∧ (rxEnv C ob I nT P y).get ilI = some (BitVec.ofNat 64 I) ∧
    (rxEnv C ob I nT P y).get ilNt = some (BitVec.ofNat 64 nT) ∧ (rxEnv C ob I nT P y).get ilX = some (Enc.idxW P) ∧
    (rxEnv C ob I nT P y).get ilY = some (BitVec.ofNat 64 y) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp +decide [rxEnv, ctxEnv, rxPs, rxVals, Env.get]

theorem rxL_none (C : Ctx) (ob I nT : Nat) (P : NIdx) (y : Nat) : ∀ z, z ∈ rxL → (rxEnv C ob I nT P y).get z = none :=
  Knot.params_none C rxL rxPs _ (by decide) (by decide)

/-- The answer: for every type `i ≥ I` named `P`, the twin's index test passes. -/
def RxPost (C : Ctx) (s : AState) (Ts : List NIdx) (tyhs : List EIdx) (P : NIdx) (nPd ni I : Nat) :
    Unit → BitVec 64 → AState → PState σ → Prop :=
  fun _ _ s' u => s' = s ∧ (∃ H', C.H <+: H' ∧ SR (ctxH C H') s u) ∧
    ∀ i (hi : I ≤ i) (hT : i < Ts.length) (hy : i < tyhs.length), Ts[i] = P →
      ∃ o, piSortTeleLen? (s.store.nodeCount + 1) tyhs[i] s = .ok (o, s) ∧ ∀ n, o = some n → nPd + ni = n

theorem rxCore_spec (C0 : Ctx) (hok : CtxOK C0)
    (hcX : C0.code.lookup fRecIdx = some (rxPs.map (fun p => (p, ShapeHOL.one)), prologue rxL rxCore, .one))
    (hcP : C0.code.lookup T.Ind.fPiSortTele = some ([(T.Ex.pFu, .one), (T.Ex.pH, .one)],
      T.Ind.pstBody T.Ind.fPiSortTele, .one))
    (s : AState) (Ts : List NIdx) (tyhs : List EIdx) (nT : Nat) (hTl : Ts.length = nT) (hyl : tyhs.length = nT)
    (hnT : nT < B55) (P : NIdx) (nPd ni : Nat) (hni : nPd + ni < 2 ^ 62) (ob : Nat)
    (hcell : ∀ i (hi : i < nT), ∃ o, C0.H[ob + 1 + i]? = some (cellA C0 o) ∧
      C0.H[o + 1]? = some (Enc.idxW (Ts[i]'(by omega))) ∧ C0.H[o + 3]? = some (Enc.idxW (tyhs[i]'(by omega)))) :
    ∀ n I (H : List (BitVec 64)), nT - I = n → I ≤ nT → C0.H <+: H →
      SpecR (Inv (σ := σ) (ctxH C0 H) s (rxEnv (ctxH C0 H) ob I nT P (nPd + ni + 1)) [] (ctxLocals ++ rxL)) rxCore s
        (pure ()) (RxPost (ctxH C0 H) s Ts tyhs P nPd ni I) := by
  intro n
  induction n with
  | zero =>
    intro I H hn hI hp
    have hI' : I = nT := by omega
    subst hI'
    obtain ⟨-, gI, gN, -, -⟩ := rxEnv_get (ctxH C0 H) ob I I P (nPd + ni + 1)
    unfold rxCore
    refine specR_ifI _ _ (sev_lower_nat _ ilI ilNt _ _ gI gN (by unfold B55 at hnT; omega) (by unfold B55 at hnT; omega))
      (fun hw => absurd (bw_ne0 hw) (Nat.lt_irrefl _)) (fun _ => ?_)
    exact specR_returnI (.const 0) 0 rfl (fun u hu => ⟨rfl, ⟨H, List.prefix_refl _, sr_of_eq hu.sr rfl rfl rfl rfl⟩,
      fun i hi hT _ _ => absurd hT (by omega)⟩)
  | succ n ih =>
    intro I H hn hI hp
    have hIn : I < nT := by omega
    obtain ⟨gO, gI, gN, gX, gY⟩ := rxEnv_get (ctxH C0 H) ob I nT P (nPd + ni + 1)
    unfold rxCore
    refine specR_ifI _ _ (sev_lower_nat _ ilI ilNt _ _ gI gN (by unfold B55 at hnT; omega) (by unfold B55 at hnT; omega))
      (fun _ => ?_) (fun hw => absurd hIn (bw_eq0 hw))
    obtain ⟨o, h1, h2, h3⟩ := hcell I hIn
    have hD : ∀ x ∈ rxL, x ∈ ctxLocals ++ rxL := fun x hx => by simp [hx]
    refine specR_heapLoadV (C := ctxH C0 H) ilA (slotE ilOT ilI 1) (ob + 1 + I) _ (getElem?_prefix hp h1)
      (hD ilA (by decide)) (sev_slot _ _ ilOT ilI ob I 1 gO gI (by unfold B55 at hnT; omega)) ?_
    have ea : sev ((ilA, cellA C0 o) :: rxEnv (ctxH C0 H) ob I nT P (nPd + ni + 1)) (.op .add [vv ilA, .const 8]) =
        some (cellA (ctxH C0 H) (o + 1)) := by
      simp only [sev, vv, ConPanqueque.T.Env.get_cons, ite_true, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      rw [show (8 : BitVec 64) = 8 from rfl, cellA_add8]; rfl
    refine specR_heapLoadV (C := ctxH C0 H) ilB (.op .add [vv ilA, .const 8]) (o + 1) _ (getElem?_prefix hp h2)
      (hD ilB (by decide)) ea ?_
    -- the tail call, from any image extending `H` whose environment keeps the parameters
    have tail : ∀ (H1 : List (BitVec 64)) (Γ1 : Env), H <+: H1 →
        Γ1.get ilOT = some (cellA C0 ob) → Γ1.get ilI = some (BitVec.ofNat 64 I) → Γ1.get ilNt = some (BitVec.ofNat 64 nT) →
        Γ1.get ilX = some (Enc.idxW P) → Γ1.get ilY = some (BitVec.ofNat 64 (nPd + ni + 1)) →
        (Ts[I]'(by omega) = P → ∃ o, piSortTeleLen? (s.store.nodeCount + 1) (tyhs[I]'(by omega)) s = .ok (o, s) ∧
          ∀ n, o = some n → nPd + ni = n) →
        SpecR (Inv (σ := σ) (ctxH C0 H1) s Γ1 [] (ctxLocals ++ rxL)) rxTail s (pure ())
          (RxPost (ctxH C0 H) s Ts tyhs P nPd ni I) := by
      intro H1 Γ1 hp1 e1 e2 e3 e4 e5 hthis
      refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => pure ()) rfl ?_
      refine specR_protoCall (C := ctxH C0 H1) ilZ fRecIdx rxPs (by decide) rxL rxCore
        [vv ilOT, .op .add [vv ilI, .const 1], vv ilNt, vv ilX, vv ilY]
        (rxVals (ctxH C0 H1) ob (I + 1) nT P (nPd + ni + 1)) rfl (hD ilZ (by decide)) hcX ?_
        (rxL_none (ctxH C0 H1) ob (I + 1) nT P (nPd + ni + 1))
        (RxPost (ctxH C0 H1) s Ts tyhs P nPd ni (I + 1))
        (fun _ _ _ _ _ ⟨h0, ⟨H'', h1, h2⟩, h3⟩ => ⟨h0, ⟨H'', h1, sr_of_eq h2 rfl rfl rfl rfl⟩, h3⟩)
        (ih (I + 1) H1 (by omega) (by omega) (hp.trans hp1))
        (fun _ _ s'' H'' => s'' = s ∧ H1 <+: H'' ∧ ∀ i (hi : I + 1 ≤ i) (hT : i < Ts.length) (hy : i < tyhs.length),
          Ts[i] = P → ∃ o, piSortTeleLen? (s.store.nodeCount + 1) tyhs[i] s = .ok (o, s) ∧ ∀ n, o = some n → nPd + ni = n)
        (fun a w s'' u ⟨h0, ⟨H'', h1, h2⟩, h3⟩ => ⟨H'', ⟨h0, h1, h3⟩, by rw [h0]; exact h2⟩) ?_
      · simp only [EvAll, rxVals, sev, vv]
        refine ⟨e1, ?_, e3, e4, e5, trivial⟩
        rw [e2]; simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
      · intro a w s'' H'' ⟨h0, hp2, hall⟩
        subst h0
        refine specR_returnI (vv ilZ) w (by simp [sev, vv, ConPanqueque.T.Env.get_cons]) (fun u hu => ?_)
        refine ⟨rfl, ⟨H'', hp1.trans hp2, sr_of_eq hu.sr rfl rfl rfl rfl⟩, fun i hi hT hy hTi => ?_⟩
        by_cases e : i = I
        · subst e; exact hthis hTi
        · exact hall i (by omega) hT hy hTi
    let Γ2 : Env := (ilB, Enc.idxW (Ts[I]'(by omega))) :: (ilA, cellA C0 o) :: rxEnv (ctxH C0 H) ob I nT P (nPd + ni + 1)
    have g2 : ∀ y, y ∉ rxL → Γ2.get y = (rxEnv (ctxH C0 H) ob I nT P (nPd + ni + 1)).get y := fun y hy => by
      simp only [rxL, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      simp only [Γ2, ConPanqueque.T.Env.get_cons, ite_eq_right hy.2.1, ite_eq_right hy.1]
    refine specR_ifI _ (bw (Enc.idxW (Ts[I]'(by omega)) = Enc.idxW P)) (by
        simp only [sev, vv]; rw [show Γ2.get ilB = some (Enc.idxW (Ts[I]'(by omega))) by simp only [Γ2]; envg,
          (g2 ilX (by decide)).trans gX]
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        congr 1; simp only [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, bw]
        by_cases h : Enc.idxW (Ts[I]'(by omega)) = Enc.idxW P <;> simp [h]) (fun hw => ?_) (fun hw => ?_)
    · have hTP : Ts[I]'(by omega) = P := Enc.idxW_inj (bw_ne0 hw)
      refine specR_heapLoadV (C := ctxH C0 H) ilB (.op .add [vv ilA, .const 24]) (o + 3) _ (getElem?_prefix hp h3)
        (hD ilB (by decide)) (by
          simp only [sev, vv]; rw [show Γ2.get ilA = some (cellA C0 o) by simp only [Γ2]; envg]
          simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
          rw [show (24 : BitVec 64) = BitVec.ofNat 64 (8 * 3) from rfl, ← cellA_add]; rfl) ?_
      refine T.Ind.specR_pstI (ctxH C0 H) hcP ilD ilB (tyhs[I]'(by omega)) B55 (by unfold B55; decide)
        (hD ilD (by decide)) (by simp [Env.get_cons]) (fun ox H3 hp3 hoK hrun3 hden3 => ?_)
      let Γ3 : Env := (ilD, T.Ind.optW ox) :: (ilB, Enc.idxW (tyhs[I]'(by omega))) :: Γ2
      have g3 : ∀ y, y ∉ rxL → Γ3.get y = (rxEnv (ctxH C0 H) ob I nT P (nPd + ni + 1)).get y := fun y hy => by
        simp only [rxL, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
        simp only [Γ3, ConPanqueque.T.Env.get_cons, ite_eq_right hy.2.2.1, ite_eq_right hy.2.1]
        exact g2 y (by simp only [rxL, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact hy)
      have hX0 : Γ3.get ilD = some (T.Ind.optW ox) := by simp only [Γ3]; envg
      have hY0 : Γ3.get ilY = some (BitVec.ofNat 64 (nPd + ni + 1)) := (g3 ilY (by decide)).trans gY
      refine specR_ifI _ (bw (T.Ind.optW ox ≠ 0 ∧ T.Ind.optW ox ≠ BitVec.ofNat 64 (nPd + ni + 1))) (by
          show (do let x ← sev _ (.cmp .notEqual (vv ilD) (.const 0))
                   let y ← sev _ (.cmp .notEqual (vv ilD) (vv ilY)); pure (x &&& y)) = _
          rw [sev_ne_c _ ilD _ 0 hX0, sev_ne_v _ ilD ilY _ _ hX0 hY0]
          simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, bw_and]) (fun _ => specR_hangI) (fun hw2 => ?_)
      have hidx := optW_cases ox B55 hoK (by unfold B55; decide) (nPd + ni) (by omega) (bw_eq0 hw2)
      exact tail H3 Γ3 hp3 ((g3 _ (by decide)).trans gO) ((g3 _ (by decide)).trans gI) ((g3 _ (by decide)).trans gN)
        ((g3 _ (by decide)).trans gX) hY0 (fun _ => ⟨ox, hrun3, fun k hk => (hidx k hk).symm⟩)
    · have hTP : Ts[I]'(by omega) ≠ P := fun e => bw_eq0 hw (by rw [e])
      exact tail H Γ2 (List.prefix_refl _) ((g2 _ (by decide)).trans gO) ((g2 _ (by decide)).trans gI)
        ((g2 _ (by decide)).trans gN) ((g2 _ (by decide)).trans gX) ((g2 _ (by decide)).trans gY)
        (fun e => absurd e hTP)

end ConPanqueque.Front
