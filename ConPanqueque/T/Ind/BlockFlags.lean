import ConPanqueque.T.Ind.Flags
import ConPanqueque.T.Ind.LargeElim
import ConPanqueque.T.Ind.BlockIsRec
import ConPanqueque.T.Ind.TargetMajor
import ConPanqueque.T.Core.ReduceProj

/-!
# The block's declared feature flags against its shape (`checkBlockFlags`)

`obrBody(cs)`: exactly one constructor, without fields.
`mfcBody`: the members' flags from member `i` (`membersFlagsCheck`), and their agreement with the first member's.
`jfcBody`: the majors outside the block from major `i` (`majorsFlagsCheck`).
`lefBody`: a declared large eliminator is allowed (`largeElimFlagOk`).
`cbfBody`: `checkBlockFlags`. A failing check hangs.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Decl ConPanqueque.T.WC

section
variable {σ : Type}

/-- A read-only check: on return the fact `F` holds. -/
def PostFact (C : Ctx) (s : AState) (F : Prop) (_ : Unit) (_ : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  s' = s ∧ F ∧ SR C s st

theorem postFact_locals (C : Ctx) (s : AState) (F : Prop) : ∀ a w s' (st : PState σ)
    (L : HolFiniteMapExact MlS (ValueHOL 64)), PostFact C s F a w s' st → PostFact C s F a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, sr_of_eq h3 rfl rfl rfl rfl⟩

/-- A call of a read-only check. -/
theorem specR_callFactI {β : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {m : AM β} {R : β → BitVec 64 → AState → PState σ → Prop} (H : List (BitVec 64)) (x f : MlS) (ps : List MlS)
    (es : List (ExpHOL 64)) (B : ProgHOL 64) (vs : List (BitVec 64)) (F : Prop)
    (hnd : ps.Nodup) (hl : vs.length = ps.length) (hx : x ∈ D)
    (hC : C.code.lookup f = some (ps.map (fun p => (p, ShapeHOL.one)), B, .one))
    (hes : EvAll (fun e v => sev Γ e = some v) es vs)
    (hB : SpecR (σ := σ) (Pre (ctxH C H) s (ps.zip vs)) B s (pure ()) (PostFact (ctxH C H) s F))
    (hk : F → ∀ v, SpecR (Inv (ctxH C H) s ((x, v) :: Γ) [] D) rest s m R) :
    SpecR (Inv (ctxH C H) s Γ M D) (.seq (.call (some (some (.local, x), none)) f es) rest) s m R := by
  refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => m) (by simp only [pure_bind]) ?_
  refine specR_callNIH (C := ctxH C H) x f ps es B vs hnd hl hx hC hes
    (PostFact (ctxH C H) s F) (fun _ _ s' H' => s' = s ∧ F ∧ H' = H)
    (fun a w s' st ⟨h1, h2, h3⟩ => ⟨H, List.prefix_refl _, ⟨h1, h2, rfl⟩, by subst h1; exact h3⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ps _ hl hlk) hB)
    (fun a w s' H' _ ⟨h1, h2, h3⟩ => ?_)
  subst h1 h3
  exact hk h2 w

end

/-! ## Exactly one constructor, without fields -/

def obrC := ofString "obr_c"
def obrN := ofString "obr_n"
def obrF := ofString "obr_f"
def fObr := ofString "oneBareCtor"

def obrParams : List MlS := [obrC]
def obrLocals : List MlS := [obrN, obrF]

def obrBody : ProgHOL 64 := prologue obrLocals
  (.seq (.assign .local obrN (.load .one (vv obrC)))
  (.ite (.cmp .equal (vv obrN) (.const 1))
    (.seq (.assign .local obrF (.load .one (.op .add [vv obrC, .const 16])))
      (.return (.cmp .equal (vv obrF) (.const 0))))
    (.return (.const 0))))

/-- Exactly one constructor, without fields. -/
def oneBare : List (IConstantVal × Nat) → Bool
  | [c] => c.2 == 0
  | _ => false

section
variable {σ : Type}

theorem obr_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ obrLocals → (ctxEnv C ++ obrParams.zip vals).get x = none :=
  Knot.params_none C obrLocals obrParams vals (by decide) (by decide)

theorem obr_spec (C : Ctx) (cs : List (IConstantVal × Nat)) (oq : Nat) (hcr : CtorsRep C C.H oq cs)
    (hcsl : cs.length < 2 ^ 63) (s : AState) :
    SpecR (σ := σ) (Pre C s (obrParams.zip [cellA C oq])) obrBody s (pure (oneBare cs)) (PostRd C s) := by
  refine specR_prologue (postRd_locals C s) (obr_none C _) ?_
  refine UD.specR_heapLoadI' (C := C) obrN _ oq _ hcr.1 (by decide) (by simp +decide [sev, Env.get, obrParams, ctxEnv]) ?_
  refine specR_ifB (sev_eqNatB (x := cs.length) (y := 1) (by omega) (by decide) (by simp +decide [sev, Env.get_cons]) rfl)
    (fun h1 => ?_) (fun h0 => ?_)
  · have h1' : cs.length = 1 := by simpa using h1
    obtain ⟨c, rfl⟩ : ∃ c, cs = [c] := by
      match cs, h1' with
      | [c], _ => exact ⟨c, rfl⟩
    obtain ⟨oc, -, -, ⟨hnf, hnfb⟩⟩ := hcr.2 0 (by simp)
    refine UD.specR_heapLoadI' (C := C) obrF _ (oq + 2 + 2 * 0) _ hnf (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, obrParams, ctxEnv]; exact cellA_add_ofNat C oq 2) ?_
    simp only [List.getElem_cons_zero] at hnfb ⊢
    refine specR_returnI _ _ (sev_eqNatB (x := c.2) (y := 0) (by omega) (by decide) (by simp +decide [sev, Env.get_cons]) rfl)
      (fun t ht => ⟨rfl, ?_, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    simp only [oneBare]
  · have hb : oneBare cs = false := by
      match cs, h0 with
      | [], _ => rfl
      | [c], h0 => exact absurd h0 (by simp)
      | _ :: _ :: _, _ => rfl
    rw [hb]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨rfl, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

/-- The call of `oneBareCtor`. -/
theorem specR_callObrI {β : Type} {C : Ctx}
    (hc : C.code.lookup fObr = some (obrParams.map (fun p => (p, ShapeHOL.one)), obrBody, .one))
    {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {m : AM β} {R : β → BitVec 64 → AState → PState σ → Prop} (H : List (BitVec 64)) (x : MlS) (e₁ : ExpHOL 64)
    (cs : List (IConstantVal × Nat)) (oq : Nat) (hcr : CtorsRep C H oq cs) (hcsl : cs.length < 2 ^ 63) (hx : x ∈ D)
    (g₁ : sev Γ e₁ = some (cellA C oq))
    (hk : SpecR (Inv (ctxH C H) s ((x, boolW (oneBare cs)) :: Γ) [] D) rest s m R) :
    SpecR (Inv (ctxH C H) s Γ M D) (.seq (.call (some (some (.local, x), none)) fObr [e₁]) rest) s m R := by
  refine specR_callRdI H x fObr obrParams [e₁] obrBody [cellA C oq] (oneBare cs) (boolW (oneBare cs)) (by decide) rfl
    hx hc ⟨g₁, trivial⟩ ?_ hk
  refine specR_mono (specR_run (obr_spec (ctxH C H) cs oq hcr hcsl s)) (fun _ h => h) ?_
  intro a w s' st ⟨hr, h1, h2, h3⟩
  obtain ⟨rfl, -⟩ := AM.pure_ok hr
  exact ⟨h1, h2, h3⟩

end

/-! ## The members' flags -/

def mfcM := ofString "mfc_m"
def mfcK := ofString "mfc_k"
def mfcI := ofString "mfc_i"
def mfcS := ofString "mfc_s"
def mfcR := ofString "mfc_r"
def mfcZ := ofString "mfc_z"
def mfcP := ofString "mfc_p"
def mfcF := ofString "mfc_f"
def mfcQ := ofString "mfc_q"
def mfcNi := ofString "mfc_ni"
def mfcC := ofString "mfc_c"
def mfcN := ofString "mfc_n"
def mfcB := ofString "mfc_b"
def mfcX := ofString "mfc_x"
def fMfc := ofString "membersFlagsCheck"

def mfcParams : List MlS := [mfcM, mfcK, mfcI, mfcS, mfcR, mfcZ, mfcP]
def mfcLocals : List MlS := [mfcF, mfcQ, mfcNi, mfcC, mfcN, mfcB, mfcX]

def mfcBody : ProgHOL 64 := prologue mfcLocals
  (.ite (.cmp .lower (vv mfcI) (vv mfcK))
    (.seq (.call (some (some (.local, mfcF), none)) fFga [vv mfcS, vv mfcI])
    (.ite (.cmp .notEqual (flagT (vv mfcF) 2) (flagT (vv mfcZ) 2)) hang
    (.ite (.cmp .notEqual (flagT (vv mfcF) 32) (flagT (vv mfcZ) 32)) hang
    (.seq (.assign .local mfcQ (.load .one (.op .add [vv mfcM, .op .add [.panop .mul [vv mfcI, .const 8], .const 8]])))
    (.seq (.assign .local mfcNi (.load .one (.op .add [vv mfcQ, .const 16])))
    (.seq (.assign .local mfcC (.load .one (.op .add [vv mfcQ, .const 24])))
    (.seq (.assign .local mfcN (.load .one (vv mfcC)))
    (.seq (.call (some (some (.local, mfcB), none)) fObr [vv mfcC])
    (.ite (.op .and [flagT (vv mfcF) 4,
        .cmp .equal (.op .and [.op .and [.cmp .equal (vv mfcK) (.const 1), vv mfcP], vv mfcB]) (.const 0)]) hang
    (.ite (.op .and [flagT (vv mfcF) 8,
        .cmp .equal (.op .and [.op .and [.cmp .equal (vv mfcN) (.const 1), .cmp .equal (vv mfcNi) (.const 0)],
          .cmp .equal (flagT (vv mfcF) 2) (.const 0)]) (.const 0)]) hang
    (.ite (.op .and [flagT (vv mfcF) 16,
        .cmp .equal (.op .and [flagT (vv mfcF) 8, .cmp .equal (vv mfcR) (.const 0)]) (.const 0)]) hang
    (.seq (.call (some (some (.local, mfcX), none)) fMfc
        [vv mfcM, vv mfcK, .op .add [vv mfcI, .const 1], vv mfcS, vv mfcR, vv mfcZ, vv mfcP])
      (.return (.const 0))))))))))))))
    (.return (.const 0)))

/-- What the loop learns of a member's flags: agreement with the first's, and the twin's check. -/
def MemFOK (p : BlockShape) (ir : Bool) (f0 : ConLeche.IndFlags) (j : Nat) : Prop :=
  ∀ ms, p.members[j]? = some ms → (p.flagsAt j).isImpredicative = f0.isImpredicative ∧
    (p.flagsAt j).hasLargeElim = f0.hasLargeElim ∧ memberFlagsCheck p ir j ms (p.flagsAt j) = pure ()

theorem memberFlagsCheck_ok (p : BlockShape) (ir : Bool) (i : Nat) (hi : i < p.members.length) (ms : MemberShape)
    (f : ConLeche.IndFlags)
    (h1 : (f.isK && !((decide (p.members.length = 1) && p.isProp) && oneBare ms.ctors)) = false)
    (h2 : (f.hasProjections && !((decide (ms.ctors.length = 1) && decide (ms.nIdx = 0)) && !f.isImpredicative)) = false)
    (h3 : (f.hasEta && !(f.hasProjections && !ir)) = false) : memberFlagsCheck p ir i ms f = pure () := by
  have e1 : (f.isK && !(match ms.ctors with
      | [c] => if (i == 0 && p.k == 1 && p.isProp) = true then c.2 == 0 else false
      | _ => false)) = false := by
    refine Eq.trans ?_ h1
    congr 2
    rcases ms.ctors with _ | ⟨c, _ | ⟨c', cs⟩⟩
    · simp [oneBare]
    · by_cases hk : p.members.length = 1
      · have : i = 0 := by omega
        subst this
        cases p.isProp <;> simp [oneBare, BlockShape.k, hk]
      · simp [oneBare, BlockShape.k, hk]
    · simp [oneBare]
  have e2 : (f.hasProjections && !(if (ms.ctors.length == 1 && ms.nIdx == 0) = true then
      (if f.isImpredicative = true then false else true) else false)) = false := by
    refine Eq.trans ?_ h2
    congr 2
    by_cases a : ms.ctors.length = 1 <;> by_cases b : ms.nIdx = 0 <;> cases f.isImpredicative <;> simp [a, b]
  have e3 : (f.hasEta && !(if f.hasProjections = true then (if ir = true then false else true) else false)) = false := by
    refine Eq.trans ?_ h3
    cases f.hasProjections <;> cases ir <;> rfl
  unfold memberFlagsCheck
  simp only [e2, e3, Bool.false_eq_true, if_false]
  exact if_neg (Bool.eq_false_iff.mp e1)

theorem membersFlagsCheck_ok (p : BlockShape) (ir : Bool) : ∀ (ms : List MemberShape) (fs : List ConLeche.IndFlags) (i : Nat),
    (∀ j m f, ms[j]? = some m → fs[j]? = some f → memberFlagsCheck p ir (i + j) m f = pure ()) →
    membersFlagsCheck p ir i ms fs = pure ()
  | [], _, _, _ => by simp [membersFlagsCheck]
  | _ :: _, [], _, _ => by simp [membersFlagsCheck]
  | m :: ms, f :: fs, i, h => by
    simp only [membersFlagsCheck]
    have h0 := h 0 m f rfl rfl
    rw [Nat.add_zero] at h0
    rw [h0, pure_bind]
    refine membersFlagsCheck_ok p ir ms fs (i + 1) (fun j m' f' h1 h2 => ?_)
    rw [show i + 1 + j = i + (j + 1) by omega]
    exact h (j + 1) m' f' h1 h2

section
variable {σ : Type}

theorem mfc_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ mfcLocals → (ctxEnv C ++ mfcParams.zip vals).get x = none :=
  Knot.params_none C mfcLocals mfcParams vals (by decide) (by decide)

structure MFCCodes (C : Ctx) : Prop where
  fga : C.code.lookup fFga = some (fgaParams.map (fun p => (p, ShapeHOL.one)), fgaBody, .one)
  obr : C.code.lookup fObr = some (obrParams.map (fun p => (p, ShapeHOL.one)), obrBody, .one)
  self : C.code.lookup fMfc = some (mfcParams.map (fun p => (p, ShapeHOL.one)), mfcBody, .one)

set_option maxHeartbeats 16000000 in
/-- **The members' flags** from member `i` on. -/
theorem mfc_spec (C : Ctx) (hok : CtxOK C) (hc : MFCCodes C) (p : BlockShape) (osh : Nat) (hsh : ShapeRep C C.H osh p)
    (om : Nat) (hM : PtrsRep C C.H om (MemberRep C C.H) p.members) (hml : p.members.length < 2 ^ 61)
    (hni : ∀ ms ∈ p.members, ms.nIdx < 2 ^ 56) (hcl : ∀ ms ∈ p.members, ms.ctors.length < 2 ^ 58)
    (ir : Bool) (f0 : ConLeche.IndFlags) (s : AState) :
    ∀ f i, p.members.length - i = f → i ≤ p.members.length →
      SpecR (σ := σ) (Pre C s (mfcParams.zip [cellA C om, BitVec.ofNat 64 p.members.length, BitVec.ofNat 64 i,
        cellA C osh, boolW ir, flagW f0, boolW p.isProp])) mfcBody s (pure ())
        (PostFact C s (∀ j, i ≤ j → MemFOK p ir f0 j)) := by
  intro f
  induction f with
  | zero =>
    intro i hf hi
    refine specR_prologue (postFact_locals _ _ _) (mfc_none _ _) ?_
    have hlw := nd_lt_iff i p.members.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, mfcParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact Nat.le_of_not_lt (fun h => by have := hlw.mp (by simpa [BitVec.lt_def] using h); omega))
      (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_returnI _ 0 rfl (fun t ht => ⟨rfl, fun j hj ms hms => ?_, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    have := (List.getElem?_eq_some_iff.mp hms).1; omega
  | succ f ih =>
    intro i hf hi
    have hil : i < p.members.length := by omega
    refine specR_prologue (postFact_locals _ _ _) (mfc_none _ _) ?_
    have hlw := nd_lt_iff i p.members.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, mfcParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hil])
      (fun _ => ?_) (fun h => absurd h (by decide))
    have hni' := hni _ (List.getElem_mem hil)
    have hcl' := hcl _ (List.getElem_mem hil)
    refine specR_callFgaI hok hc.fga C.H mfcF (vv mfcS) (vv mfcI) p osh hsh i hil
      (fun ms hm => by have := hni ms (List.mem_of_getElem? hm); omega) (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, mfcParams, ctxEnv])
      (by simp +decide [sev, Env.get_cons, Env.get, mfcParams, ctxEnv]) ?_
    generalize hfl : p.flagsAt i = fl
    have gF : ∀ {Γ : Env}, sev Γ (vv mfcF) = some (flagW fl) →
        sev Γ (flagT (vv mfcF) 2) = some (boolW fl.isImpredicative) ∧ sev Γ (flagT (vv mfcF) 4) = some (boolW fl.isK) ∧
        sev Γ (flagT (vv mfcF) 8) = some (boolW fl.hasProjections) ∧ sev Γ (flagT (vv mfcF) 16) = some (boolW fl.hasEta) ∧
        sev Γ (flagT (vv mfcF) 32) = some (boolW fl.hasLargeElim) := fun h =>
      ⟨sev_flagT h (by decide) (flagW_imp _), sev_flagT h (by decide) (flagW_isK _), sev_flagT h (by decide) (flagW_proj _),
        sev_flagT h (by decide) (flagW_eta _), sev_flagT h (by decide) (flagW_large _)⟩
    refine specR_ifB (sev_neB (gF (by simp +decide [sev, Env.get_cons])).1
      (sev_flagT (w := flagW f0) (by simp +decide [sev, Env.get_cons, Env.get, mfcParams, ctxEnv]) (by decide) (flagW_imp _)))
      (fun _ => specR_hangI) (fun a1 => ?_)
    refine specR_ifB (sev_neB (gF (by simp +decide [sev, Env.get_cons])).2.2.2.2
      (sev_flagT (w := flagW f0) (by simp +decide [sev, Env.get_cons, Env.get, mfcParams, ctxEnv]) (by decide) (flagW_large _)))
      (fun _ => specR_hangI) (fun a2 => ?_)
    obtain ⟨oi, hoi, -, -, h3, ol, h4, hcr⟩ := hM.2 i hil
    refine UD.specR_heapLoadI' (C := ctxH C C.H) mfcQ _ (om + 1 + i) _ hoi (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, mfcParams, ctxEnv]; exact cellA_mulIdx C om i (by omega)) ?_
    refine UD.specR_heapLoadI' (C := ctxH C C.H) mfcNi _ (oi + 2) _ h3 (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C oi 2) ?_
    refine UD.specR_heapLoadI' (C := ctxH C C.H) mfcC _ (oi + 3) _ h4 (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C oi 3) ?_
    refine UD.specR_heapLoadI' (C := ctxH C C.H) mfcN (vv mfcC) ol _ hcr.1 (by decide) (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
    refine specR_callObrI (C := C) hc.obr C.H mfcB (vv mfcC) p.members[i].ctors ol hcr (by omega) (by decide)
      (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
    refine specR_ifB (sev_andB (gF (by simp +decide [sev, Env.get_cons])).2.1 (sev_notB (sev_andB (sev_andB
        (sev_eqNatB (x := p.members.length) (y := 1) (by omega) (by decide)
          (by simp +decide [sev, Env.get_cons, Env.get, mfcParams, ctxEnv]) rfl)
        (y := p.isProp) (by simp +decide [sev, Env.get_cons, Env.get, mfcParams, ctxEnv]))
        (y := oneBare p.members[i].ctors) (by simp +decide [sev, Env.get_cons]))))
      (fun _ => specR_hangI) (fun b1 => ?_)
    refine specR_ifB (sev_andB (gF (by simp +decide [sev, Env.get_cons])).2.2.1 (sev_notB (sev_andB (sev_andB
        (sev_eqNatB (x := p.members[i].ctors.length) (y := 1) (by omega) (by decide)
          (by simp +decide [sev, Env.get_cons]) rfl)
        (sev_eqNatB (x := p.members[i].nIdx) (y := 0) (by omega) (by decide) (by simp +decide [sev, Env.get_cons]) rfl))
        (sev_notB (gF (by simp +decide [sev, Env.get_cons])).1))))
      (fun _ => specR_hangI) (fun b2 => ?_)
    refine specR_ifB (sev_andB (gF (by simp +decide [sev, Env.get_cons])).2.2.2.1 (sev_notB (sev_andB
        (gF (by simp +decide [sev, Env.get_cons])).2.2.1
        (sev_notB (x := ir) (by simp +decide [sev, Env.get_cons, Env.get, mfcParams, ctxEnv])))))
      (fun _ => specR_hangI) (fun b3 => ?_)
    refine specR_callFactI (C := C) C.H mfcX fMfc mfcParams
      [vv mfcM, vv mfcK, .op .add [vv mfcI, .const 1], vv mfcS, vv mfcR, vv mfcZ, vv mfcP] mfcBody
      [cellA C om, BitVec.ofNat 64 p.members.length, BitVec.ofNat 64 (i + 1), cellA C osh, boolW ir, flagW f0,
        boolW p.isProp] (∀ j, i + 1 ≤ j → MemFOK p ir f0 j) (by decide) rfl (by decide) hc.self
      ⟨by simp +decide [sev, Env.get_cons, Env.get, mfcParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, mfcParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, mfcParams, ctxEnv]; exact word_add1_eq i,
        by simp +decide [sev, Env.get_cons, Env.get, mfcParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, mfcParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, mfcParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, mfcParams, ctxEnv],
        trivial⟩ (ih (i + 1) (by omega) (by omega)) (fun hF v => ?_)
    refine specR_returnI _ 0 rfl (fun t ht => ⟨rfl, fun j hj => ?_, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    rcases Nat.lt_or_ge i j with h | h
    · exact hF j h
    · have e : j = i := by omega
      subst e
      intro ms hms
      rw [List.getElem?_eq_getElem hil] at hms
      obtain rfl := Option.some.inj hms
      rw [hfl]
      exact ⟨by simpa using a1, by simpa using a2, memberFlagsCheck_ok p ir j hil _ fl b1 b2 b3⟩

end

/-! ## The majors outside the block -/

def jfcB := ofString "jfc_b"
def jfcI := ofString "jfc_i"
def jfcN := ofString "jfc_n"
def jfcP := ofString "jfc_p"
def jfcF := ofString "jfc_f"
def jfcO := ofString "jfc_o"
def jfcM := ofString "jfc_m"
def jfcC := ofString "jfc_c"
def jfcQ := ofString "jfc_q"
def jfcA := ofString "jfc_a"
def jfcK := ofString "jfc_k"
def jfcT := ofString "jfc_t"
def jfcX := ofString "jfc_x"
def fJfc := ofString "majorsFlagsCheck"

def jfcParams : List MlS := [jfcB, jfcI, jfcN, jfcP, jfcF]
def jfcLocals : List MlS := [jfcO, jfcM, jfcC, jfcQ, jfcA, jfcK, jfcT, jfcX]

def jfcRec : ProgHOL 64 :=
  .seq (.call (some (some (.local, jfcX), none)) fJfc [vv jfcB, .op .add [vv jfcI, .const 1], vv jfcN, vv jfcP, vv jfcF])
    (.return (.const 0))

def jfcBody (C : Ctx) : ProgHOL 64 := prologue jfcLocals
  (.ite (.cmp .lower (vv jfcI) (vv jfcN))
    (.seq (.assign .local jfcO (.load .one (.op .add [vv jfcB, .op .add [.panop .mul [vv jfcI, .const 8], .const 8]])))
    (.seq (.assign .local jfcM (.load .one (.op .add [vv jfcO, .const 16])))
    (.ite (.cmp .notEqual (vv jfcM) (.const 0)) jfcRec
    (.seq (.assign .local jfcC (.load .one (.op .add [vv jfcO, .const 8])))
    (.seq (.call (some (some (.local, jfcQ), none)) fObr [vv jfcC])
    (.ite (.op .and [vv jfcP, vv jfcQ]) hang
    (.ite (flagT (vv jfcF) 2)
      (.seq (.assign .local jfcA (.load .one (.op .add [vv jfcO, .const 24])))
      (.seq (.assign .local jfcK (.load .one (vv jfcA)))
      (tblFindP C jfcT (vv jfcK)
      (.ite (.cmp .notEqual (vv jfcT) (.const 0)) hang jfcRec))))
      jfcRec)))))))
    (.return (.const 0)))

/-- One major's check passes. -/
def MajFOK (p : BlockShape) (f0 : ConLeche.IndFlags) (fe : IFEnv) (M : TargetMajor) : Prop :=
  M.member = none → (p.isProp && oneBare M.ctors) = false ∧ (f0.isImpredicative = true → fe.findTable? M.ind = none)

theorem majorsFlagsCheck_ok (p : BlockShape) (f0 : ConLeche.IndFlags) (fe : IFEnv) : ∀ (Ms : List TargetMajor),
    (∀ M ∈ Ms, MajFOK p f0 fe M) → majorsFlagsCheck p f0 fe Ms = pure ()
  | [], _ => rfl
  | M :: Ms, h => by
    have ih := majorsFlagsCheck_ok p f0 fe Ms (fun M' hm => h M' (List.mem_cons_of_mem _ hm))
    have h0 := h M List.mem_cons_self
    unfold majorsFlagsCheck
    cases hm : M.member with
    | some t => exact ih
    | none =>
      obtain ⟨h1, h2⟩ := h0 hm
      have h1' : (p.isProp && (match M.ctors with | [c] => c.2 == 0 | _ => false)) = false := h1
      refine (if_neg (Bool.eq_false_iff.mp h1')).trans ?_
      cases hi : f0.isImpredicative
      · simpa using ih
      · simp only [if_true, h2 hi]; exact ih

section
variable {σ : Type}

theorem jfc_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ jfcLocals → (ctxEnv C ++ jfcParams.zip vals).get x = none :=
  Knot.params_none C jfcLocals jfcParams vals (by decide) (by decide)

structure JFCCodes (C : Ctx) : Prop where
  obr : C.code.lookup fObr = some (obrParams.map (fun p => (p, ShapeHOL.one)), obrBody, .one)
  mg : C.code.lookup fMemoGet = some ([(pG, .one), (pLen, .one)], memoGetBody, .one)
  mp : C.code.lookup fMemoProbe = some ([(pG, .one), (pLen, .one)], memoProbeBody, .one)
  self : C.code.lookup fJfc = some (jfcParams.map (fun p => (p, ShapeHOL.one)), jfcBody C, .one)

set_option maxHeartbeats 16000000 in
/-- **The majors' flags** from major `i` on. -/
theorem jfc_spec (C : Ctx) (hok : CtxOK C) (hc : JFCCodes C) (p : BlockShape) (f0 : ConLeche.IndFlags)
    (Ms : List TargetMajor) (oms : Nat) (pfvs : List EIdx) (hT : TMBlk C C.H oms pfvs Ms) (hml : Ms.length < 2 ^ 61)
    (hcl : ∀ M ∈ Ms, M.ctors.length < 2 ^ 58) (s : AState) :
    ∀ f i, Ms.length - i = f → i ≤ Ms.length →
      SpecR (σ := σ) (Pre C s (jfcParams.zip [cellA C oms, BitVec.ofNat 64 i, BitVec.ofNat 64 Ms.length,
        boolW p.isProp, flagW f0])) (jfcBody C) s (pure ())
        (PostFact C s (∀ M ∈ Ms.drop i, MajFOK p f0 C.fe M)) := by
  obtain ⟨ps, hpl, hpb, hpr⟩ := id hT
  intro f
  induction f with
  | zero =>
    intro i hf hi
    have hin : i = Ms.length := by omega
    subst hin
    refine specR_prologue (postFact_locals _ _ _) (jfc_none _ _) ?_
    have hlw := nd_lt_iff Ms.length Ms.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, jfcParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    exact specR_returnI _ 0 rfl (fun t ht => ⟨rfl, by simp, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro i hf hi
    have hil : i < Ms.length := by omega
    refine specR_prologue (postFact_locals _ _ _) (jfc_none _ _) ?_
    have hlw := nd_lt_iff i Ms.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, jfcParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hil])
      (fun _ => ?_) (fun h => absurd h (by decide))
    have hrec : ∀ (Γ : Env) (M : Mem), MajFOK p f0 C.fe Ms[i] → Γ.get jfcB = some (cellA C oms) →
        Γ.get jfcI = some (BitVec.ofNat 64 i) → Γ.get jfcN = some (BitVec.ofNat 64 Ms.length) →
        Γ.get jfcP = some (boolW p.isProp) → Γ.get jfcF = some (flagW f0) →
        SpecR (σ := σ) (Inv C s Γ M (ctxLocals ++ jfcLocals)) jfcRec s (pure ())
          (PostFact C s (∀ M ∈ Ms.drop i, MajFOK p f0 C.fe M)) := by
      intro Γ M hi0 g1 g2 g3 g4 g5
      refine specR_callFactI (C := C) C.H jfcX fJfc jfcParams
        [vv jfcB, .op .add [vv jfcI, .const 1], vv jfcN, vv jfcP, vv jfcF] (jfcBody C)
        [cellA C oms, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 Ms.length, boolW p.isProp, flagW f0]
        (∀ M ∈ Ms.drop (i + 1), MajFOK p f0 C.fe M) (by decide) rfl (by decide) hc.self
        ⟨by simp [sev, g1], by simp [sev, g2]; exact word_add1_eq i, by simp [sev, g3], by simp [sev, g4],
          by simp [sev, g5], trivial⟩ (ih (i + 1) (by omega) (by omega)) (fun hF v => ?_)
      refine specR_returnI _ 0 rfl (fun t ht => ⟨rfl, fun M' hM' => ?_, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
      rw [List.drop_eq_getElem_cons hil] at hM'
      rcases List.mem_cons.mp hM' with rfl | h
      · exact hi0
      · exact hF M' h
    obtain ⟨op, hop, htm, -, -⟩ := hpr i hil
    have hoi : C.H[oms + 1 + i]? = some (cellA C op) := by
      have := hpb.2 i (by simp; omega)
      obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hop
      simpa [List.getElem_map, he] using this
    obtain ⟨oa, ha3, haI, -, -, -, -, ⟨oc, hoc, hcr⟩, hmw, hmb⟩ := htm
    have hcl' := hcl _ (List.getElem_mem hil)
    refine UD.specR_heapLoadI' (C := C) jfcO _ (oms + 1 + i) _ hoi (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, jfcParams, ctxEnv]; exact cellA_mulIdx C oms i (by omega)) ?_
    refine UD.specR_heapLoadI' (C := C) jfcM _ (op + 2) _ hmw (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C op 2) ?_
    cases hm : Ms[i].member with
    | some tt =>
      have htb := hmb tt hm
      refine specR_ifI _ 1 (by
          simp +decide [sev, Env.get_cons, optNatW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] <;>
          (intro h; have := congrArg BitVec.toNat h; simp at this; omega)) (fun _ => ?_) (fun h => absurd h (by decide))
      exact hrec _ _ (fun h => by rw [hm] at h; cases h) (by simp +decide [Env.get_cons, Env.get, jfcParams, ctxEnv])
        (by simp +decide [Env.get_cons, Env.get, jfcParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, jfcParams, ctxEnv])
        (by simp +decide [Env.get_cons, Env.get, jfcParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, jfcParams, ctxEnv])
    | none =>
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, optNatW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine UD.specR_heapLoadI' (C := C) jfcC _ (op + 1) _ hoc (by decide)
        (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C op) ?_
      refine specR_callObrI (C := C) hc.obr C.H jfcQ (vv jfcC) Ms[i].ctors oc hcr (by omega) (by decide)
        (by simp +decide [sev, Env.get_cons]) ?_
      refine specR_ifB (sev_andB (x := p.isProp) (y := oneBare Ms[i].ctors)
        (by simp +decide [sev, Env.get_cons, Env.get, jfcParams, ctxEnv]) (by simp +decide [sev, Env.get_cons]))
        (fun _ => specR_hangI) (fun h1 => ?_)
      refine specR_ifB (sev_flagT (w := flagW f0) (by simp +decide [sev, Env.get_cons, Env.get, jfcParams, ctxEnv]) (by decide)
        (flagW_imp _)) (fun h2 => ?_) (fun h2 => ?_)
      · refine UD.specR_heapLoadI' (C := ctxH C C.H) jfcA _ (op + 3) _ ha3 (by decide)
          (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C op 3) ?_
        refine UD.specR_heapLoadI' (C := ctxH C C.H) jfcK (vv jfcA) oa _ haI (by decide)
          (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
        refine specR_tblFindI (C := C) hok hc.mg hc.mp jfcT (vv jfcK) Ms[i].ind (by decide)
          (by simp +decide [sev, Env.get_cons]) (by simp +decide [Env.get_cons, Env.get, jfcParams, ctxEnv]) ?_
        have hrel := tbl_rel hok Ms[i].ind
        revert hrel
        rcases hft : C.fe.findTable? Ms[i].ind with _ | tbl
        swap
        · intro ⟨ot, hmt, htb⟩
          rw [hmt]
          refine specR_atEntry fun t ht => ?_
          have hoE : ot < C.EN := Nat.lt_of_lt_of_le (tblE_lt htb) ht.sr.env.1.len
          exact specR_ifI _ 1 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact ecell_succ_ne hok hoE)
            (fun _ => specR_hangI) (fun h => absurd h (by decide))
        intro hrel
        simp only at hrel
        rw [hrel]
        refine specR_ifI _ 0 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun h => absurd rfl h) (fun _ => ?_)
        exact hrec _ _ (fun _ => ⟨h1, fun _ => hft⟩) (by simp +decide [Env.get_cons, Env.get, jfcParams, ctxEnv])
          (by simp +decide [Env.get_cons, Env.get, jfcParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, jfcParams, ctxEnv])
          (by simp +decide [Env.get_cons, Env.get, jfcParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, jfcParams, ctxEnv])
      · exact hrec _ _ (fun _ => ⟨h1, fun h => by rw [h2] at h; cases h⟩) (by simp +decide [Env.get_cons, Env.get, jfcParams, ctxEnv])
          (by simp +decide [Env.get_cons, Env.get, jfcParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, jfcParams, ctxEnv])
          (by simp +decide [Env.get_cons, Env.get, jfcParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, jfcParams, ctxEnv])

end

/-! ## A declared large eliminator -/

def lefS := ofString "lef_s"
def lefN := ofString "lef_n"
def lefK := ofString "lef_k"
def lefF := ofString "lef_f"
def lefX := ofString "lef_x"
def fLef := ofString "largeElimFlagOk"

def lefParams : List MlS := [lefS, lefN, lefK, lefF]
def lefLocals : List MlS := [lefX]

def lefBody : ProgHOL 64 := prologue lefLocals
  (.ite (flagT (vv lefF) 32)
    (.ite (flagT (vv lefF) 2) hang
    (.seq (.call (some (some (.local, lefX), none)) fNz0 [vv lefS])
    (.ite (vv lefX) (.return (.const 0))
    (.ite (.cmp .equal (vv lefK) (.const 1))
      (.ite (.cmp .equal (vv lefN) (.const 0)) (.return (.const 0))
      (.ite (.op .and [.cmp .equal (vv lefN) (.const 1), .cmp .notEqual (.op .and [vv lefF, .const 20]) (.const 0)])
        (.return (.const 0)) hang))
      hang))))
    (.return (.const 0)))

theorem flagW_etaK (f : ConLeche.IndFlags) : (if flagW f &&& 20 ≠ 0 then (1 : BitVec 64) else 0) = boolW (f.hasEta || f.isK) := by
  obtain ⟨a, b, c, d, e⟩ := f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

section
variable {σ : Type}

theorem lef_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ lefLocals → (ctxEnv C ++ lefParams.zip vals).get x = none :=
  Knot.params_none C lefLocals lefParams vals (by decide) (by decide)

/-- **`largeElimFlagOk`**, a refusal a failure. -/
theorem lef_spec (C : Ctx) (hcz : C.code.lookup fNz0 = some ([(nzU, ShapeHOL.one)], nzBody, .one))
    (p : BlockShape) (hkb : p.k < 2 ^ 63) (lsr : ConLeche.Level) (hSd : denoteL C.St.ls p.resSort = some lsr)
    (hnc : p.numCtors < 2 ^ 63) (f0 : ConLeche.IndFlags) (X : CheckError) (s : AState) :
    SpecR (σ := σ) (Pre C s (lefParams.zip [Enc.idxW p.resSort, BitVec.ofNat 64 p.numCtors, BitVec.ofNat 64 p.k,
      flagW f0])) lefBody s (largeElimFlagOk p f0 >>= fun b => if b then pure () else fail X) (Decl.PostU C) := by
  refine specR_prologue (Decl.postU_locals _) (lef_none _ _) ?_
  unfold largeElimFlagOk
  have hret : ∀ (Γ : Env) (H : List (BitVec 64)) (s' : AState), C.H <+: H →
      SpecR (σ := σ) (Inv (ctxH C H) s' Γ [] (ctxLocals ++ lefLocals)) (.return (.const 0)) s' (pure ()) (Decl.PostU C) :=
    fun Γ H s' hp => specR_returnI _ 0 rfl (fun t ht => ⟨H, hp, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  refine specR_ifB (sev_flagT (w := flagW f0) (by simp +decide [sev, Env.get_cons, Env.get, lefParams, ctxEnv]) (by decide)
    (flagW_large _)) (fun hl => ?_) (fun hl => ?_)
  swap
  · simp only [hl, Bool.false_eq_true, if_false, pure_bind, if_true]
    exact hret _ C.H s (List.prefix_refl _)
  refine specR_ifB (sev_flagT (w := flagW f0) (by simp +decide [sev, Env.get_cons, Env.get, lefParams, ctxEnv]) (by decide)
    (flagW_imp _)) (fun _ => specR_hangI) (fun himp => ?_)
  simp only [hl, himp, Bool.false_eq_true, if_false, if_true]
  refine specR_atEntry fun t0 ht0 => ?_
  have hwf := sr_lwf ht0.sr
  have hrl := ht0.sr.cok.rl
  have hd : denoteL s.store.ls p.resSort = some lsr := denoteL_ext hSd ht0.sr.floor
  obtain ⟨Xc, hx, hX⟩ := readLevelM_runC p.resSort s lsr hrl hd
  simp only [bind_assoc]
  refine specR_quiet hx rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl (fun hc => cachesOK_readLC hc Xc hX) ?_
  rw [← nz_isNeverZero]
  refine specR_congr (m' := (pure (nz lsr) : AM Bool) >>= fun z =>
    (if z = true then pure true else pure (p.k == 1 && (p.numCtors == 0 || (p.numCtors == 1 && (f0.hasEta || f0.isK)))))
      >>= fun b => if b = true then pure () else fail X) (by simp only [pure_bind]) ?_
  refine specR_callNIH (C := ctxH C C.H) lefX fNz0 [nzU] [vv lefS] nzBody [Enc.idxW p.resSort]
    (by decide) rfl (by decide) hcz ⟨by simp +decide [sev, Env.get, lefParams, ctxEnv], trivial⟩
    (PostBS (ctxH C C.H) _) (fun a w s' _ => w = boolW a)
    (fun a w s' st ⟨h1, h2, h3⟩ => ⟨C.H, List.prefix_refl _, h2, by subst h1; exact h3⟩)
    (fun u' hu _ hlk => Knot.specR_of_pre u' (pre_of_lookups hu [nzU] _ rfl hlk)
      (nz0_spec (ctxH C C.H) hcz { s with caches := { s.caches with readLC := Xc } } hwf lsr p.resSort hd))
    (fun b w s4 H4 hp4 hw => ?_)
  subst hw
  have hp4' : C.H <+: H4 := hp4
  refine specR_ifB (b := b) (by simp +decide [sev, Env.get_cons]) (fun hb => ?_) (fun hb => ?_)
  · simp only [hb, if_true, pure_bind]; exact hret _ H4 s4 hp4'
  simp only [hb, Bool.false_eq_true, if_false, pure_bind]
  refine specR_ifB (sev_eqNatB (x := p.k) (y := 1) (by omega) (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, lefParams, ctxEnv]) rfl) (fun hk => ?_) (fun _ => specR_hangI)
  have hk' : p.k = 1 := by simpa using hk
  refine specR_ifB (sev_eqNatB (x := p.numCtors) (y := 0) (by omega) (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, lefParams, ctxEnv]) rfl) (fun hn => ?_) (fun _ => ?_)
  · have hn' : p.numCtors = 0 := by simpa using hn
    simp only [hk', hn', beq_self_eq_true, Bool.true_or, Bool.and_self, if_true]
    exact hret _ H4 s4 hp4'
  refine specR_ifB (sev_andB (sev_eqNatB (x := p.numCtors) (y := 1) (by omega) (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, lefParams, ctxEnv]) rfl) (y := f0.hasEta || f0.isK) (by
      rw [← flagW_etaK]
      simp +decide [sev, Env.get_cons, Env.get, lefParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]))
    (fun hn => ?_) (fun _ => specR_hangI)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
  simp only [hk', hn.1, hn.2, beq_self_eq_true, Bool.or_true, Bool.and_self, if_true]
  exact hret _ H4 s4 hp4'

end

/-! ## `checkBlockFlags` -/

def cbfS := ofString "cbf_s"
def cbfB := ofString "cbf_b"
def cbfN := ofString "cbf_n"
def cbfNc := ofString "cbf_nc"
def cbfF := ofString "cbf_f"
def cbfM := ofString "cbf_m"
def cbfK := ofString "cbf_k"
def cbfR := ofString "cbf_r"
def cbfZ := ofString "cbf_z"
def cbfP := ofString "cbf_p"
def cbfL := ofString "cbf_l"
def cbfRs := ofString "cbf_rs"
def cbfX := ofString "cbf_x"
def fCbf := ofString "checkBlockFlags"

def cbfParams : List MlS := [cbfS, cbfB, cbfN, cbfNc]
def cbfLocals : List MlS := [cbfF, cbfM, cbfK, cbfR, cbfZ, cbfP, cbfL, cbfRs, cbfX]

def cbfBody : ProgHOL 64 := prologue cbfLocals
  (.seq (.assign .local cbfF (.load .one (.op .add [vv cbfS, .const 56])))
  (.ite (vv cbfF)
    (.seq (.assign .local cbfM (.load .one (vv cbfS)))
    (.seq (.assign .local cbfK (.load .one (vv cbfM)))
    (.seq (.call (some (some (.local, cbfR), none)) fBlockIsRec [vv cbfM, vv cbfK])
    (.seq (.call (some (some (.local, cbfZ), none)) fFga [vv cbfS, .const 0])
    (.seq (.assign .local cbfP (.load .one (.op .add [vv cbfS, .const 48])))
    (.seq (.assign .local cbfL (.load .one (.op .add [vv cbfS, .const 40])))
    (.seq (.assign .local cbfRs (.load .one (.op .add [vv cbfS, .const 32])))
    (.ite (.op .and [flagT (vv cbfZ) 2, .cmp .equal (vv cbfP) (.const 0)]) hang
    (.ite (.cmp .notEqual (flagT (vv cbfZ) 32) (vv cbfL)) hang
    (.seq (.call (some (some (.local, cbfX), none)) fMfc
      [vv cbfM, vv cbfK, .const 0, vv cbfS, vv cbfR, vv cbfZ, vv cbfP])
    (.seq (.call (some (some (.local, cbfX), none)) fJfc [vv cbfB, .const 0, vv cbfN, vv cbfP, vv cbfZ])
    (.seq (.call (some (some (.local, cbfX), none)) fLef [vv cbfRs, vv cbfNc, vv cbfK, vv cbfZ])
      (.return (.const 0)))))))))))))) 
    (.return (.const 0))))

structure CBFCodes (C : Ctx) : Prop where
  bi : BICodes C
  nm : C.code.lookup fNmFill = some (nmParams.map (fun p => (p, ShapeHOL.one)), nmBody, .one)
  biS : C.code.lookup fBlockIsRec = some (biParams.map (fun p => (p, ShapeHOL.one)), biBody C, .one)
  mfc : MFCCodes C
  jfc : JFCCodes C
  nz : C.code.lookup fNz0 = some ([(nzU, ShapeHOL.one)], nzBody, .one)
  lef : C.code.lookup fLef = some (lefParams.map (fun p => (p, ShapeHOL.one)), lefBody, .one)
  self : C.code.lookup fCbf = some (cbfParams.map (fun p => (p, ShapeHOL.one)), cbfBody, .one)

/-- The flags' checks but the large eliminator's, known to pass. -/
theorem blockFlagsCheck_eq (p : BlockShape) (ir : Bool) (Ms : List TargetMajor) (fe : IFEnv)
    (fl : List ConLeche.IndFlags) (hfl : p.flags = some fl) (hll : fl.length = p.members.length)
    (hne : 0 < p.members.length) (h1 : ((p.flagsAt 0).isImpredicative && !p.isProp) = false)
    (h2 : ((p.flagsAt 0).hasLargeElim != p.large) = false) (h3 : ∀ j, 0 ≤ j → MemFOK p ir (p.flagsAt 0) j)
    (h4 : ∀ M ∈ Ms, MajFOK p (p.flagsAt 0) fe M) :
    ∃ X, blockFlagsCheck p ir Ms fe = (largeElimFlagOk p (p.flagsAt 0) >>= fun b => if b then pure () else fail X) := by
  have hat : ∀ j (hj : j < fl.length), p.flagsAt j = fl[j] := fun j hj => by
    simp only [BlockShape.flagsAt, hfl]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  have h0 : fl.headD default = p.flagsAt 0 := by
    rw [hat 0 (by omega)]
    cases fl with
    | nil => simp at hll; omega
    | cons a as => rfl
  have hall : (fl.all fun f => f.isImpredicative == (p.flagsAt 0).isImpredicative &&
      f.hasLargeElim == (p.flagsAt 0).hasLargeElim) = true := by
    rw [List.all_eq_true]
    intro f hf
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
    obtain ⟨a, b, -⟩ := h3 j (Nat.zero_le _) (p.members[j]'(by omega)) (List.getElem?_eq_getElem _)
    rw [hat j hj] at a b
    simp [a, b]
  have hms : membersFlagsCheck p ir 0 p.members fl = pure () := by
    refine membersFlagsCheck_ok p ir _ _ 0 (fun j m f hm hf => ?_)
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hf
    obtain ⟨-, -, c⟩ := h3 j (Nat.zero_le _) m hm
    rw [hat j hj] at c
    rw [Nat.zero_add]; exact c
  have hmj := majorsFlagsCheck_ok p (p.flagsAt 0) fe Ms h4
  have hk : (fl.length != p.k) = false := by simp [BlockShape.k, hll]
  refine ⟨.invalid "inductive block  is declared with a large eliminator (hasLargeElim), but \
        it may be a proposition and is not a single type with no constructor, or with one \
        constructor that has eta or K-like reduction", ?_⟩
  unfold blockFlagsCheck
  simp only [hfl, h0, hk, hall, h1, h2, hms, hmj, Bool.not_true, Bool.false_eq_true, if_false, pure_bind]
  congr 1
  funext b
  cases b
  · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false]
  · simp

section
variable {σ : Type}

theorem cbf_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ cbfLocals → (ctxEnv C ++ cbfParams.zip vals).get x = none :=
  Knot.params_none C cbfLocals cbfParams vals (by decide) (by decide)

set_option maxHeartbeats 16000000 in
/-- **`checkBlockFlags`**. -/
theorem cbf_spec (C : Ctx) (hok : CtxOK C) (hc : CBFCodes C) (q : BlockPass) (p : BlockShape) (hqp : q.p = p)
    (hq1 : q.env1 = C.fe) (osh : Nat) (hsh : ShapeRep C C.H osh p) (hne : 0 < p.members.length)
    (hml : p.members.length < 2 ^ 58) (hni : ∀ ms ∈ p.members, ms.nIdx < 2 ^ 56)
    (hcl : ∀ ms ∈ p.members, ms.ctors.length < 2 ^ 58) (lsr : ConLeche.Level)
    (hSd : denoteL C.St.ls p.resSort = some lsr) (hnc : p.numCtors < 2 ^ 63)
    (oms : Nat) (hT : TMBlk C C.H oms q.params q.cls) (hMl : q.cls.length < 2 ^ 58)
    (hMc : ∀ M ∈ q.cls, M.ctors.length < 2 ^ 58) (s : AState) :
    SpecR (σ := σ) (Pre C s (cbfParams.zip [cellA C osh, cellA C oms, BitVec.ofNat 64 q.cls.length,
      BitVec.ofNat 64 p.numCtors])) cbfBody s (checkBlockFlags q) (Decl.PostU C) := by
  refine specR_prologue (Decl.postU_locals _) (cbf_none _ _) ?_
  obtain ⟨⟨om, hom, hM⟩, -, -, -, hrs, hlg, hip, ⟨fw, bw, hfw, hbw, hfl⟩⟩ := id hsh
  refine UD.specR_heapLoadI' (C := C) cbfF _ (osh + 7) _ hfw (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, cbfParams, ctxEnv]; exact cellA_add_ofNat C osh 7) ?_
  unfold checkBlockFlags
  rw [hqp, hq1]
  cases hpf : p.flags with
  | none =>
    rw [hpf] at hfl
    obtain rfl : fw = 0 := hfl
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons]) (fun h => absurd rfl h) (fun _ => ?_)
    exact specR_returnI _ 0 rfl (fun t ht => ⟨C.H, List.prefix_refl _, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | some fl =>
    rw [hpf] at hfl
    obtain ⟨rfl, hll, -⟩ := hfl
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons]) (fun _ => ?_) (fun h => absurd h (by decide))
    refine UD.specR_heapLoadI' (C := C) cbfM _ osh _ hom (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, cbfParams, ctxEnv]) ?_
    refine UD.specR_heapLoadI' (C := C) cbfK (vv cbfM) om _ hM.1 (by decide) (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
    refine specR_callNIH (C := C) cbfR fBlockIsRec biParams [vv cbfM, vv cbfK] (biBody C)
      [cellA C om, BitVec.ofNat 64 p.members.length] (by decide) rfl (by decide) hc.biS
      ⟨by simp +decide [sev, Env.get_cons] <;> rfl, by simp +decide [sev, Env.get_cons], trivial⟩
      (PostB C) (fun b w _ _ => w = boolW b) (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu biParams _ rfl hlk)
        (bi_spec C hok hc.bi hc.nm p om hM C.H (List.prefix_refl _) s))
      (fun ir w s1 H1 hp1 hw => ?_)
    subst hw
    have hp1' : C.H <+: H1 := hp1
    have hok1 := ctxOK_H hok H1
    have hsh1 := shapeRep_mono hp1' hsh
    refine specR_callFgaI hok hc.mfc.fga H1 cbfZ (vv cbfS) (.const 0) p osh hsh1 0 hne
      (fun ms hm => by have := hni ms (List.mem_of_getElem? hm); omega) (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, cbfParams, ctxEnv]) rfl ?_
    refine UD.specR_heapLoadI' (C := ctxH C H1) cbfP _ (osh + 6) _ (get_prefix hip hp1') (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, cbfParams, ctxEnv]; exact cellA_add_ofNat C osh 6) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H1) cbfL _ (osh + 5) _ (get_prefix hlg hp1') (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, cbfParams, ctxEnv]; exact cellA_add_ofNat C osh 5) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H1) cbfRs _ (osh + 4) _ (get_prefix hrs hp1') (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, cbfParams, ctxEnv]; exact cellA_add_ofNat C osh 4) ?_
    refine specR_ifB (sev_andB (sev_flagT (w := flagW (p.flagsAt 0)) (by simp +decide [sev, Env.get_cons]) (by decide)
      (flagW_imp _)) (sev_notB (x := p.isProp) (by simp +decide [sev, Env.get_cons]))) (fun _ => specR_hangI) (fun a1 => ?_)
    refine specR_ifB (sev_neB (sev_flagT (w := flagW (p.flagsAt 0)) (by simp +decide [sev, Env.get_cons]) (by decide)
      (flagW_large _)) (y := p.large) (by simp +decide [sev, Env.get_cons])) (fun _ => specR_hangI) (fun a2 => ?_)
    refine specR_callFactI (C := C) H1 cbfX fMfc mfcParams
      [vv cbfM, vv cbfK, .const 0, vv cbfS, vv cbfR, vv cbfZ, vv cbfP] mfcBody
      [cellA C om, BitVec.ofNat 64 p.members.length, BitVec.ofNat 64 0, cellA C osh, boolW ir, flagW (p.flagsAt 0),
        boolW p.isProp] (∀ j, 0 ≤ j → MemFOK p ir (p.flagsAt 0) j) (by decide) rfl (by decide) hc.mfc.self
      ⟨by simp +decide [sev, Env.get_cons] <;> rfl, by simp +decide [sev, Env.get_cons], rfl,
        by simp +decide [sev, Env.get_cons, Env.get, cbfParams, ctxEnv], by simp +decide [sev, Env.get_cons],
        by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], trivial⟩
      (mfc_spec (ctxH C H1) hok1 ⟨hc.mfc.fga, hc.mfc.obr, hc.mfc.self⟩ p osh hsh1 om
        (ptrsRep_mono hp1' (fun _ _ h => memberRep_mono hp1' h) hM) (by omega) hni hcl ir (p.flagsAt 0) s1 _ 0 rfl
        (Nat.zero_le _)) (fun a3 v => ?_)
    refine specR_callFactI (C := C) H1 cbfX fJfc jfcParams
      [vv cbfB, .const 0, vv cbfN, vv cbfP, vv cbfZ] (jfcBody C)
      [cellA C oms, BitVec.ofNat 64 0, BitVec.ofNat 64 q.cls.length, boolW p.isProp, flagW (p.flagsAt 0)]
      (∀ M ∈ q.cls.drop 0, MajFOK p (p.flagsAt 0) C.fe M) (by decide) rfl (by decide) hc.jfc.self
      ⟨by simp +decide [sev, Env.get_cons, Env.get, cbfParams, ctxEnv], rfl,
        by simp +decide [sev, Env.get_cons, Env.get, cbfParams, ctxEnv], by simp +decide [sev, Env.get_cons],
        by simp +decide [sev, Env.get_cons], trivial⟩
      (jfc_spec (ctxH C H1) hok1 ⟨hc.jfc.obr, hc.jfc.mg, hc.jfc.mp, hc.jfc.self⟩ p (p.flagsAt 0) q.cls oms q.params
        (tmBlk_mono hp1' hT) (by omega) hMc s1 _ 0 rfl (Nat.zero_le _)) (fun a4 v' => ?_)
    rw [List.drop_zero] at a4
    obtain ⟨X, hX⟩ := blockFlagsCheck_eq p ir q.cls C.fe fl hpf hll hne a1 a2 a3 a4
    rw [hX]
    refine specR_congr (m' := (largeElimFlagOk p (p.flagsAt 0) >>= fun b => if b then pure () else fail X) >>= fun r => pure r)
      (by rw [bind_pure]) ?_
    refine specR_callNIH (C := ctxH C H1) cbfX fLef lefParams [vv cbfRs, vv cbfNc, vv cbfK, vv cbfZ] lefBody
      [Enc.idxW p.resSort, BitVec.ofNat 64 p.numCtors, BitVec.ofNat 64 p.k, flagW (p.flagsAt 0)] (by decide) rfl
      (by decide) hc.lef
      ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons, Env.get, cbfParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, BlockShape.k], by simp +decide [sev, Env.get_cons], trivial⟩
      (Decl.PostU (ctxH C H1)) (fun _ _ _ _ => True) (fun a w s' st ⟨H', hp', hsr⟩ => ⟨H', hp', trivial, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu lefParams _ rfl hlk)
        (lef_spec (ctxH C H1) hc.nz p (by show p.members.length < _; omega) lsr hSd hnc (p.flagsAt 0) X s1))
      (fun _ w s2 H2 hp2 _ => ?_)
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H2, hp1'.trans hp2, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Ind
