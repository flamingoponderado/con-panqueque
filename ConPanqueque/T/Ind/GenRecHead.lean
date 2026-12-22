import ConPanqueque.T.Ind.CtxTrG
import ConPanqueque.T.Ind.GenRecCheck
import ConPanqueque.T.Ind.ClassCtorRec
import ConPanqueque.T.Ind.LargeElim
import ConPanqueque.T.Ind.StreamRecsAll
import ConPanqueque.T.Ind.RecPinsAll
import ConPanqueque.T.Ind.FormerTys

import ConPanqueque.T.Ind.AnyOutside

/-!
# `genRecCheck`'s head (one member, one recursor, one class)

The recursor pins, the stream's recursor type checked, the elimination guard, the class's normal forms and
constructors, the minor-premise count, the elimination level; then `genRecB`.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

theorem classCtorOf_nF {mode : ConLeche.CheckMode} {fe : IFEnv} {p : BlockShape} {fts : List EIdx} {rd : ClassRead}
    {ms : List TargetMajor} {c : Nat} {ctor : IConstantVal × Nat} {s s' : AState} {x : ClassCtor}
    (h : classCtorOf mode fe p fts rd ms c ctor s = .ok (x, s')) : x.nF = ctor.2 := by
  unfold classCtorOf at h
  obtain ⟨m, s1, -, h⟩ := AM.bind_ok h
  dsimp only at h
  generalize List.filter _ m.nfs = es at h
  cases es with
  | nil => exact (AM.fail_ok h).elim
  | cons e0 es' =>
  dsimp only at h
  obtain ⟨q, s2, -, h⟩ := AM.bind_ok h
  obtain ⟨o, s3, -, h⟩ := AM.bind_ok h
  split at h
  · exact (AM.fail_ok h).elim
  obtain ⟨kinds, s4, -, h⟩ := AM.bind_ok h
  obtain ⟨_, s5, -, h⟩ := AM.bind_ok h
  obtain ⟨t0, s6, -, h⟩ := AM.bind_ok h
  obtain ⟨o2, s7, -, h⟩ := AM.bind_ok h
  split at h
  · exact (AM.fail_ok h).elim
  obtain ⟨rfl, -⟩ := AM.pure_ok h
  rfl

theorem classCtorsOf_nF {mode : ConLeche.CheckMode} {fe : IFEnv} {p : BlockShape} {fts : List EIdx} {rd : ClassRead}
    {ms : List TargetMajor} {c : Nat} : ∀ (cs : List (IConstantVal × Nat)) {s s' : AState} {xs : List ClassCtor},
    classCtorsOf mode fe p fts rd ms c cs s = .ok (xs, s') → ∀ x ∈ xs, ∃ ct ∈ cs, x.nF = ct.2
  | [], s, s', xs, h => by
    simp only [classCtorsOf] at h
    obtain ⟨rfl, -⟩ := AM.pure_ok h
    intro x hx; cases hx
  | ct :: cs, s, s', xs, h => by
    simp only [classCtorsOf] at h
    obtain ⟨x0, s1, h1, h⟩ := AM.bind_ok h
    obtain ⟨xs', s2, h2, h⟩ := AM.bind_ok h
    obtain ⟨rfl, -⟩ := AM.pure_ok h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨ct, List.mem_cons_self .., classCtorOf_nF h1⟩
    · obtain ⟨c', hc', he⟩ := classCtorsOf_nF cs h2 x hx
      exact ⟨c', List.mem_cons_of_mem _ hc', he⟩

theorem classCtorsOf_len {mode : ConLeche.CheckMode} {fe : IFEnv} {p : BlockShape} {fts : List EIdx} {rd : ClassRead}
    {ms : List TargetMajor} {c : Nat} : ∀ (cs : List (IConstantVal × Nat)) {s s' : AState} {xs : List ClassCtor},
    classCtorsOf mode fe p fts rd ms c cs s = .ok (xs, s') → xs.length = cs.length
  | [], s, s', xs, h => by
    simp only [classCtorsOf] at h
    obtain ⟨rfl, -⟩ := AM.pure_ok h
    rfl
  | ct :: cs, s, s', xs, h => by
    simp only [classCtorsOf] at h
    obtain ⟨x0, s1, h1, h⟩ := AM.bind_ok h
    obtain ⟨xs', s2, h2, h⟩ := AM.bind_ok h
    obtain ⟨rfl, -⟩ := AM.pure_ok h
    simp [classCtorsOf_len cs h2]

theorem postGR_H {m0 : TargetMajor} {C : Ctx} {H : List (BitVec 64)} (hp : C.H <+: H) :
    ∀ a w s' (st : PState σ), PostGR m0 (ctxH C H) a w s' st → PostGR m0 C a w s' st := by
  intro a w s' st ⟨EH, envM, H', o, h1, h2, h3, h4, h5⟩
  exact ⟨EH, envM, H', o, h1, hp.trans h2, h3, h4, h5⟩

/-! ## The minor premises counted -/

def cmcS := ofString "cmc_s"
def cmcI := ofString "cmc_i"
def cmcN := ofString "cmc_n"
def cmcP := ofString "cmc_p"
def cmcTg := ofString "cmc_tg"
def cmcR := ofString "cmc_r"
def fCmc := ofString "minorCount"

def cmcParams : List MlS := [cmcS, cmcI, cmcN]
def cmcLocals : List MlS := [cmcP, cmcTg, cmcR]

def cmcBody : ProgHOL 64 := prologue cmcLocals
  (.ite (.cmp .lower (vv cmcI) (vv cmcN))
    (.seq (.assign .local cmcP (.load .one (.op .add [vv cmcS, .op .add [.panop .mul [vv cmcI, .const 8], .const 8]])))
    (.seq (.assign .local cmcTg (.load .one (vv cmcP)))
    (.seq (.call (some (some (.local, cmcR), none)) fCmc [vv cmcS, .op .add [vv cmcI, .const 1], vv cmcN])
    (.ite (.cmp .equal (vv cmcTg) (.const 1)) (.return (.op .add [vv cmcR, .const 1])) (.return (vv cmcR))))))
    (.return (.const 0)))

section
variable {σ : Type}

theorem cmc_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ cmcLocals → (ctxEnv C ++ cmcParams.zip vals).get x = none :=
  Knot.params_none C cmcLocals cmcParams vals (by decide) (by decide)

def PostCMC (C : Ctx) (s : AState) (r : Nat) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  s' = s ∧ w = BitVec.ofNat 64 r ∧ SR C s' st

set_option maxHeartbeats 16000000 in
theorem cmc_spec (C : Ctx) (hc : C.code.lookup fCmc = some (cmcParams.map (fun p => (p, ShapeHOL.one)), cmcBody, .one))
    (sls : List ClassSlot) (os : Nat) (hsl : sls.length < 2 ^ 58) (H : List (BitVec 64))
    (hsb : SlotBlk C H os sls) :
    ∀ f i (s : AState), sls.length - i = f → i ≤ sls.length →
      SpecR (σ := σ) (Pre (ctxH C H) s (cmcParams.zip [cellA C os, BitVec.ofNat 64 i, BitVec.ofNat 64 sls.length]))
        cmcBody s (pure ((sls.drop i).filter ClassSlot.isMinor).length) (PostCMC (ctxH C H) s) := by
  obtain ⟨ps, hpsl, hpsb, hpsr⟩ := hsb
  have hpost : ∀ (s : AState) a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
      PostCMC (ctxH C H) s a w s' st → PostCMC (ctxH C H) s a w s' { st with locals := L } :=
    fun _ _ _ _ _ _ ⟨h0, h1, h2⟩ => ⟨h0, h1, sr_of_eq h2 rfl rfl rfl rfl⟩
  intro f
  induction f with
  | zero =>
    intro i s hf hi
    have hin : i = sls.length := by omega
    subst hin
    refine specR_prologue (hpost s) (cmc_none _ _) ?_
    have hlw := nd_lt_iff sls.length sls.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, cmcParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw]) (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_length]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨rfl, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro i s hf hi
    have hin : i < sls.length := by omega
    refine specR_prologue (hpost s) (cmc_none _ _) ?_
    have hlw := nd_lt_iff i sls.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, cmcParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hin])
      (fun _ => ?_) (fun h => absurd h (by decide))
    obtain ⟨op, hop, hsr⟩ := hpsr i hin
    have hio : i < ps.length := by omega
    have hpe := hpsb.2 i (by simp; omega)
    simp only [List.getElem_map] at hpe
    have hpi : ps[i] = op := by simpa [List.getElem?_eq_getElem hio] using hop
    rw [hpi] at hpe
    refine UD.specR_heapLoadI' (C := ctxH C H) cmcP _ (os + 1 + i) _ hpe (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, cmcParams, ctxEnv]; exact cellA_mulIdx C os i (by omega)) ?_
    rw [List.drop_eq_getElem_cons hin]
    have hcall : ∀ (Γ : Env), Γ.get cmcS = some (cellA C os) → Γ.get cmcI = some (BitVec.ofNat 64 i) →
        Γ.get cmcN = some (BitVec.ofNat 64 sls.length) → ∀ (k : Nat → Nat) (rest : ProgHOL 64),
        (∀ r, SpecR (σ := σ) (Inv (ctxH C H) s ((cmcR, BitVec.ofNat 64 r) :: Γ) [] (ctxLocals ++ cmcLocals)) rest s
          (pure (k r)) (PostCMC (ctxH C H) s)) →
        SpecR (σ := σ) (Inv (ctxH C H) s Γ [] (ctxLocals ++ cmcLocals))
          (.seq (.call (some (some (.local, cmcR), none)) fCmc [vv cmcS, .op .add [vv cmcI, .const 1], vv cmcN]) rest) s
          ((pure ((sls.drop (i + 1)).filter ClassSlot.isMinor).length : AM Nat) >>= fun r => pure (k r))
          (PostCMC (ctxH C H) s) := by
      intro Γ gS gI gN k rest hk
      exact specR_callNIH (C := ctxH C H) cmcR fCmc cmcParams [vv cmcS, .op .add [vv cmcI, .const 1], vv cmcN]
        cmcBody [cellA C os, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 sls.length] (by decide) rfl (by decide) hc
        ⟨by simp [sev, gS], by simp [sev, sev_vv, gI]; exact word_add1_eq i, by simp [sev, gN], trivial⟩
        (PostCMC (ctxH C H) s) (fun r w s' H' => H' = H ∧ s' = s ∧ w = BitVec.ofNat 64 r)
        (fun r w s' st ⟨h0, h1, h2⟩ => ⟨H, List.prefix_refl _, ⟨rfl, h0, h1⟩, h2⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu cmcParams _ rfl hlk) (ih (i + 1) s (by omega) (by omega)))
        (fun r w s3 H3 hp3 ⟨eH, es, hw⟩ => by subst eH es hw; exact hk r)
    generalize hsl' : sls[i] = sl at hsr
    cases sl with
    | motive k =>
      refine UD.specR_heapLoadI' (C := ctxH C H) cmcTg (vv cmcP) op _ hsr.1 (by decide) (by simp [sev, Env.get_cons]; rfl) ?_
      refine specR_congr (m' := (pure ((sls.drop (i + 1)).filter ClassSlot.isMinor).length : AM Nat) >>= fun r =>
        pure (id r)) (by simp [List.filter_cons, ClassSlot.isMinor]) ?_
      refine hcall _ (by simp +decide [Env.get_cons, Env.get, cmcParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, cmcParams, ctxEnv])
        (by simp +decide [Env.get_cons, Env.get, cmcParams, ctxEnv]) id _ (fun r => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
      exact specR_returnI _ (BitVec.ofNat 64 r) (by simp [sev, Env.get_cons])
        (fun t ht => ⟨rfl, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    | minor c C' ihs =>
      refine UD.specR_heapLoadI' (C := ctxH C H) cmcTg (vv cmcP) op _ hsr.1 (by decide) (by simp [sev, Env.get_cons]; rfl) ?_
      refine specR_congr (m' := (pure ((sls.drop (i + 1)).filter ClassSlot.isMinor).length : AM Nat) >>= fun r =>
        pure (r + 1)) (by simp [List.filter_cons, ClassSlot.isMinor]) ?_
      refine hcall _ (by simp +decide [Env.get_cons, Env.get, cmcParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, cmcParams, ctxEnv])
        (by simp +decide [Env.get_cons, Env.get, cmcParams, ctxEnv]) (· + 1) _ (fun r => ?_)
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
      exact specR_returnI _ (BitVec.ofNat 64 (r + 1)) (by simp [sev, Env.get_cons]; exact word_add1_eq r)
        (fun t ht => ⟨rfl, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

/-! ## The elimination guard and the elimination level -/

def lgdL := ofString "lgd_l"
def lgdR := ofString "lgd_r"
def lgdN := ofString "lgd_n"
def lgdX := ofString "lgd_x"
def lgdK := ofString "lgd_k"
def lgdNb := ofString "lgd_nb"
def fLgd := ofString "largeGuard"

def lgdParams : List MlS := [lgdL, lgdR, lgdN, lgdK, lgdNb]
def lgdLocals : List MlS := [lgdX]

def lgdBody : ProgHOL 64 := prologue lgdLocals
  (.ite (.cmp .notEqual (vv lgdL) (.const 0))
    (.seq (.call (some (some (.local, lgdX), none)) fLea [vv lgdR, vv lgdN, vv lgdK, vv lgdNb]) (.return (.const 0)))
    (.return (.const 0)))

def elvL := ofString "elv_l"
def elvE := ofString "elv_e"
def elvX := ofString "elv_x"
def fElv := ofString "elimLevel"

def elvParams : List MlS := [elvL, elvE]
def elvLocals : List MlS := [elvX]

def elvBody : ProgHOL 64 := prologue elvLocals
  (.ite (.cmp .notEqual (vv elvL) (.const 0))
    (.seq (.call (some (some (.local, elvX), none)) fInternLParam [vv elvE]) (.return (vv elvX)))
    (.seq (.call (some (some (.local, elvX), none)) fInternLZero []) (.return (vv elvX))))

section
variable {σ : Type}

theorem lgd_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ lgdLocals → (ctxEnv C ++ lgdParams.zip vals).get x = none :=
  Knot.params_none C lgdLocals lgdParams vals (by decide) (by decide)

theorem elv_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ elvLocals → (ctxEnv C ++ elvParams.zip vals).get x = none :=
  Knot.params_none C elvLocals elvParams vals (by decide) (by decide)

/-- **The elimination guard** of an unnested block of any member count. -/
theorem lgd_spec (C : Ctx) (hcz : C.code.lookup fNz0 = some ([(nzU, ShapeHOL.one)], nzBody, .one))
    (hcl : C.code.lookup fLea = some (leaParams.map (fun p => (p, ShapeHOL.one)), leaBody, .one))
    (p : BlockShape) (hkb : p.k < 2 ^ 63) (lsr : ConLeche.Level)
    (hSd : denoteL C.St.ls p.resSort = some lsr) (hnc : p.numCtors < 2 ^ 63) (X : CheckError) (nb : Bool) (s : AState) :
    SpecR (σ := σ) (Pre C s (lgdParams.zip [boolW p.large, Enc.idxW p.resSort, BitVec.ofNat 64 p.numCtors,
        BitVec.ofNat 64 p.k, boolW nb])) lgdBody s
      (if p.large then (blockLargeElimAllowed p nb >>= fun b => if b then pure () else fail X) else pure ())
      (Decl.PostU C) := by
  refine specR_prologue (Decl.postU_locals C) (lgd_none C _) ?_
  cases hl : p.large
  · refine specR_ifI _ 0 (by simp +decide [sev, Env.get, lgdParams, ctxEnv, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun h => absurd rfl h) (fun _ => ?_)
    exact specR_returnI _ 0 rfl (fun t ht => ⟨C.H, List.prefix_refl _, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  refine specR_ifI _ 1 (by simp +decide [sev, Env.get, lgdParams, ctxEnv, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
    (fun _ => ?_) (fun h => absurd h (by decide))
  simp only [ite_true]
  refine specR_congr (m' := (blockLargeElimAllowed p nb >>= fun b => if b then pure () else fail X) >>= fun r => pure r)
    (by simp only [bind_pure]) ?_
  refine specR_callNIH (C := C) lgdX fLea leaParams [vv lgdR, vv lgdN, vv lgdK, vv lgdNb] leaBody
    [Enc.idxW p.resSort, BitVec.ofNat 64 p.numCtors, BitVec.ofNat 64 p.k, boolW nb] (by decide) rfl (by decide) hcl
    ⟨by simp +decide [sev, Env.get, lgdParams, ctxEnv], by simp +decide [sev, Env.get, lgdParams, ctxEnv],
      by simp +decide [sev, Env.get, lgdParams, ctxEnv], by simp +decide [sev, Env.get, lgdParams, ctxEnv], trivial⟩
    (Decl.PostU C) (fun _ _ _ _ => True) (fun a w s' st ⟨H', hp', hsr⟩ => ⟨H', hp', trivial, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu leaParams _ rfl hlk)
      (lea_spec C hcz p hl hkb lsr hSd hnc X nb s))
    (fun _ w s1 H1 hp1 _ => ?_)
  exact specR_returnI _ 0 rfl (fun t ht => ⟨H1, hp1, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

/-- **The elimination level** (`structElimLevel`). -/
theorem elv_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hcP : C.code.lookup fInternLParam = some ([(lEn, .one)], internLParamBody, .one))
    (hcZ : C.code.lookup fInternLZero = some ([], internLZeroBody, .one))
    (el : NIdx) (lg : Bool) (s : AState) :
    SpecR (σ := σ) (Pre C s (elvParams.zip [boolW lg, Enc.idxW el])) elvBody s (structElimLevel el lg)
      (PostL C) := by
  refine specR_prologue (postL_locals C) (elv_none C _) ?_
  unfold structElimLevel
  cases lg
  · refine specR_ifI _ 0 (by simp +decide [sev, Env.get, elvParams, ctxEnv, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun h => absurd rfl h) (fun _ => ?_)
    simp only [Bool.false_eq_true, ite_false]
    refine specR_congr (m' := internLNode .zero >>= pure) (by simp) ?_
    refine callLN (C := C) elvX fInternLZero [] [] internLZeroBody [] (by decide) rfl (by decide) hcZ trivial
      .zero (internLZero_body_spec ra C hok s) (fun h s2 hr => ?_)
    exact specR_returnI _ (Enc.idxW h) (by simp [sev, Env.get_cons]) (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  · refine specR_ifI _ 1 (by simp +decide [sev, Env.get, elvParams, ctxEnv, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    simp only [ite_true]
    refine specR_congr (m' := internLNode (.param el) >>= pure) (by simp) ?_
    refine callLN (C := C) elvX fInternLParam [lEn] [vv elvE] internLParamBody [Enc.idxW el] (by decide) rfl (by decide)
      hcP ⟨by simp +decide [sev, Env.get, elvParams, ctxEnv], trivial⟩
      (.param el) (internLParam_body_spec ra C hok s el) (fun h s2 hr => ?_)
    exact specR_returnI _ (Enc.idxW h) (by simp [sev, Env.get_cons]) (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

/-! ## The head -/

def genRecA (mode : ConLeche.CheckMode) (fe : IFEnv) (p : BlockShape) (nb : Bool) (params : List EIdx)
    (tbl : List NestCtorNf) (rd : ClassRead) (cls : List TargetMajor) (block : List IConstantInfo) :
    AM (IFEnv × List (IConstantVal × TargetMajor × List EIdx)) := do
  targetRecPins p block
  let cvRis ← classStreamRecs mode fe p.recs
  (if p.large then (blockLargeElimAllowed p nb >>= fun b => if b then pure () else
    fail (.invalid "generated recursor: large eliminator on a block whose sort may be Prop (official: elim_only_at_universe_zero)"))
    else pure ())
  let ms2 ← classesNfs mode fe p (p.formers.map (·.type)) tbl cls
  let ctors ← classesCtors mode fe p (p.formers.map (·.type)) rd ms2 0 ms2
  (if ((rd.slots.filter ClassSlot.isMinor).length == (ctors.map List.length).sum) = true then pure () else
    fail (.invalid "generated recursor: the recursors' prefix has a minor premise for no constructor of a class (official: invalid recursor)"))
  let formerTysC ← ms2.mapM (classFormerTy mode fe p.formers)
  let elim ← structElimLevel p.elim p.large
  genRecB mode fe p ⟨p.nP, params, ms2, formerTysC, rd.slots, ctors, elim, []⟩ cvRis rd.recCls

/-- `genRecA` up to the generator's record (the generator and the stream's checked recursor types). -/
def gaPre (mode : ConLeche.CheckMode) (fe : IFEnv) (p : BlockShape) (params : List EIdx) (tbl : List NestCtorNf)
    (rd : ClassRead) (m : TargetMajor) (block : List IConstantInfo) : AM (ClassGen × List IConstantVal) := do
  targetRecPins p block
  let cvRis ← classStreamRecs mode fe p.recs
  (if p.large then (blockLargeElimAllowed p false >>= fun b => if b then pure () else
    fail (.invalid "generated recursor: large eliminator on a block whose sort may be Prop (official: elim_only_at_universe_zero)"))
    else pure ())
  let ms2 ← classesNfs mode fe p (p.formers.map (·.type)) tbl [m]
  let ctors ← classesCtors mode fe p (p.formers.map (·.type)) rd ms2 0 ms2
  (if ((rd.slots.filter ClassSlot.isMinor).length == (ctors.map List.length).sum) = true then pure () else
    fail (.invalid "generated recursor: the recursors' prefix has a minor premise for no constructor of a class (official: invalid recursor)"))
  let formerTysC ← ms2.mapM (classFormerTy mode fe p.formers)
  let elim ← structElimLevel p.elim p.large
  pure (⟨p.nP, params, ms2, formerTysC, rd.slots, ctors, elim, []⟩, cvRis)

/-- `genRecCheck` of a block with at least one member, the guard's nested bit `nestedBit || some class outside`. -/
theorem genRecCheck_eq (mode : ConLeche.CheckMode) (fe : IFEnv) (p : BlockShape) (nestedBit : Bool) (params : List EIdx)
    (tbl : List NestCtorNf) (rd : ClassRead) (cls : List TargetMajor) (block : List IConstantInfo)
    (hk : p.k ≠ 0) :
    genRecCheck mode fe p nestedBit params tbl rd cls block =
      genRecA mode fe p (nestedBit || cls.any (·.member.isNone)) params tbl rd cls block := by
  have hk0 : (p.k == 0) = false := by simp [hk]
  unfold genRecCheck genRecA genRecB genRules
  simp only [hk0, Bool.false_eq_true, ite_false, pure_bind]
  congr 1; funext _; congr 1; funext cvRis
  cases p.large
  · simp only [Bool.false_eq_true, ite_false, pure_bind]
    congr 1; funext ms2; congr 1; funext ctors
    split <;> rfl
  · simp only [ite_true, bind_assoc]
    congr 1; funext b
    split
    · simp only [pure_bind]
      congr 1; funext ms2; congr 1; funext ctors
      split <;> rfl
    · rfl


/-- `gaPre` over any class list. -/
def gaPreL (mode : ConLeche.CheckMode) (fe : IFEnv) (p : BlockShape) (nb : Bool) (params : List EIdx)
    (tbl : List NestCtorNf) (rd : ClassRead) (cls : List TargetMajor) (block : List IConstantInfo) :
    AM (ClassGen × List IConstantVal) := do
  targetRecPins p block
  let cvRis ← classStreamRecs mode fe p.recs
  (if p.large then (blockLargeElimAllowed p nb >>= fun b => if b then pure () else
    fail (.invalid "generated recursor: large eliminator on a block whose sort may be Prop (official: elim_only_at_universe_zero)"))
    else pure ())
  let ms2 ← classesNfs mode fe p (p.formers.map (·.type)) tbl cls
  let ctors ← classesCtors mode fe p (p.formers.map (·.type)) rd ms2 0 ms2
  (if ((rd.slots.filter ClassSlot.isMinor).length == (ctors.map List.length).sum) = true then pure () else
    fail (.invalid "generated recursor: the recursors' prefix has a minor premise for no constructor of a class (official: invalid recursor)"))
  let formerTysC ← ms2.mapM (classFormerTy mode fe p.formers)
  let elim ← structElimLevel p.elim p.large
  pure (⟨p.nP, params, ms2, formerTysC, rd.slots, ctors, elim, []⟩, cvRis)

theorem gaPre_eq (mode : ConLeche.CheckMode) (fe : IFEnv) (p : BlockShape) (params : List EIdx) (tbl : List NestCtorNf)
    (rd : ClassRead) (m : TargetMajor) (block : List IConstantInfo) :
    gaPre mode fe p params tbl rd m block = gaPreL mode fe p false params tbl rd [m] block := rfl

theorem classesCtors_props {mode : ConLeche.CheckMode} {fe : IFEnv} {p : BlockShape} {fts : List EIdx}
    {rd : ClassRead} {ms : List TargetMajor} : ∀ (l : List TargetMajor) (c : Nat) {s s' : AState}
    {xss : List (List ClassCtor)}, classesCtors mode fe p fts rd ms c l s = .ok (xss, s') →
    ∀ xs ∈ xss, ∃ m ∈ l, xs.length = m.ctors.length ∧ ∀ x ∈ xs, ∃ ct ∈ m.ctors, x.nF = ct.2
  | [], c, s, s', xss, h => by
    simp only [classesCtors] at h
    obtain ⟨rfl, -⟩ := AM.pure_ok h
    intro xs hx; cases hx
  | m :: l, c, s, s', xss, h => by
    simp only [classesCtors] at h
    obtain ⟨xs0, s1, h1, h⟩ := AM.bind_ok h
    obtain ⟨xss', s2, h2, h⟩ := AM.bind_ok h
    obtain ⟨rfl, -⟩ := AM.pure_ok h
    intro xs hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨m, List.mem_cons_self .., classCtorsOf_len _ h1, classCtorsOf_nF _ h1⟩
    · obtain ⟨m', hm', h'⟩ := classesCtors_props l (c + 1) h2 xs hx
      exact ⟨m', List.mem_cons_of_mem _ hm', h'⟩

theorem classesCtors_len_eq {mode : ConLeche.CheckMode} {fe : IFEnv} {p : BlockShape} {fts : List EIdx}
    {rd : ClassRead} {ms : List TargetMajor} : ∀ {l : List TargetMajor} {c : Nat} {s s' : AState}
    {xss : List (List ClassCtor)}, classesCtors mode fe p fts rd ms c l s = .ok (xss, s') → xss.length = l.length
  | [], c, s, s', xss, h => by
    simp only [classesCtors] at h
    obtain ⟨rfl, -⟩ := AM.pure_ok h; rfl
  | m :: l, c, s, s', xss, h => by
    simp only [classesCtors] at h
    obtain ⟨xs0, s1, h1, h⟩ := AM.bind_ok h
    obtain ⟨xss', s2, h2, h⟩ := AM.bind_ok h
    obtain ⟨rfl, -⟩ := AM.pure_ok h
    simp [classesCtors_len_eq h2]

def gaSh := ofString "ga_sh"
def gaPm := ofString "ga_pm"
def gaOt := ofString "ga_ot"
def gaNf := ofString "ga_nf"
def gaNt := ofString "ga_nt"
def gaOlp := ofString "ga_olp"
def gaPp := ofString "ga_pp"
def gaNpp := ofString "ga_npp"
def gaOsl := ofString "ga_osl"
def gaNsl := ofString "ga_nsl"
def gaOm := ofString "ga_om"
def gaNc := ofString "ga_nc"
def gaX := ofString "ga_x"
def gaLg := ofString "ga_lg"
def gaRsrt := ofString "ga_rsrt"
def gaNp := ofString "ga_np"
def gaNk := ofString "ga_nk"
def gaMc := ofString "ga_mc"
def gaEl := ofString "ga_el"
def gaEv := ofString "ga_ev"
def gaRs := ofString "ga_rs"
def gaK := ofString "ga_k"
def gaOrl := ofString "ga_orl"
def gaNrl := ofString "ga_nrl"
def gaOms := ofString "ga_oms"
def gaNcl := ofString "ga_ncl"
def gaCss := ofString "ga_css"
def gaSum := ofString "ga_sum"
def gaFts := ofString "ga_fts"
def gaNb := ofString "ga_nb"
def gaAo := ofString "ga_ao"
def gaNb2 := ofString "ga_nb2"
def gaOrc := ofString "ga_orc"
def fGa := ofString "genRecCheck"

def gaParams : List MlS := [gaSh, gaPm, gaOt, gaNt, gaOlp, gaPp, gaNpp, gaOsl, gaNsl, gaOm, gaNc, gaOms, gaNcl, gaOrc, gaNb]
def gaLocals : List MlS := [gaX, gaLg, gaRsrt, gaNp, gaNk, gaMc, gaEl, gaEv, gaRs, gaK, gaOrl, gaNrl, gaCss, gaSum,
  gaFts, gaAo, gaNb2, gaNf]

def gaBody (C : Ctx) : ProgHOL 64 := prologue gaLocals
  (.seq (.call (some (some (.local, gaX), none)) fTrk [vv gaSh])
  (.seq (.assign .local gaOrl (.load .one (.op .add [vv gaSh, .const 8])))
  (.seq (.assign .local gaNrl (.load .one (vv gaOrl)))
  (.seq (.call (some (some (.local, gaX), none)) fCsr [vv gaOrl, .const 0, vv gaNrl])
  (.seq (.assign .local gaLg (.load .one (.op .add [vv gaSh, .const 40])))
  (.seq (.assign .local gaRsrt (.load .one (.op .add [vv gaSh, .const 32])))
  (.seq (.assign .local gaK (.load .one (vv gaOm)))
  (.seq (.call (some (some (.local, gaAo), none)) fAno [vv gaOms, .const 0, vv gaNcl])
  (.seq (.assign .local gaNb2 (.op .or [vv gaNb, vv gaAo]))
  (.seq (.call (some (some (.local, gaX), none)) fLgd [vv gaLg, vv gaRsrt, vv gaNc, vv gaK, vv gaNb2])
  (.seq (.call (some (some (.local, gaNf), none)) fCns [vv gaOms, .const 0, vv gaNcl, vv gaOt, vv gaNt, vv gaOlp, vv gaOm, vv gaPp, vv gaNpp])
  (.seq (.assign .local gaNp (.load .one (.op .add [vv gaSh, .const 16])))
  (.seq (.assign .local gaNk (.op .add [vv gaNp, vv gaK]))
  (.seq (.call (some (some (.local, gaCss), none)) fCcs [vv gaOms, .const 0, vv gaNcl, vv gaNf, vv gaNcl, vv gaOsl, vv gaNsl,
      vv gaNk, vv gaOm, vv gaOlp, .const 0, vv gaPp, vv gaNpp, .const 0])
  (.seq (.call (some (some (.local, gaSum), none)) fSll [vv gaCss, .const 0, vv gaNcl, .const 0])
  (.seq (.call (some (some (.local, gaMc), none)) fCmc [vv gaOsl, .const 0, vv gaNsl])
  (.ite (.cmp .equal (vv gaMc) (vv gaSum))
  (allocP C gaFts (.shift .lsl (.op .add [vv gaNcl, .const 1]) (.const 3))
  (.seq (.store (vv gaFts) (vv gaNcl))
  (.seq (.call (some (some (.local, gaX), none)) fCft [vv gaOms, .const 0, vv gaNcl, vv gaOm, vv gaFts])
  (.seq (.assign .local gaEl (.load .one (.op .add [vv gaSh, .const 24])))
  (.seq (.call (some (some (.local, gaEv), none)) fElv [vv gaLg, vv gaEl])
  (.seq (.call (some (some (.local, gaRs), none)) fGb [vv gaPm, vv gaOsl, vv gaNsl, vv gaNp, vv gaEv, vv gaOms,
      vv gaCss, vv gaFts, vv gaOrl, vv gaOrc, vv gaK])
  (.return (vv gaRs))))))))
  hang)))))))))))))))))

structure GACodes (mode : ConLeche.CheckMode) (C : Ctx) : Prop where
  trk : TRKCodes C
  gcc : GCCCodes C
  ccv : C.code.lookup fCcv = some (ccvParams.map (fun p => (p, ShapeHOL.one)), ccvBody C, .one)
  csr : C.code.lookup fCsr = some (csrParams.map (fun p => (p, ShapeHOL.one)), csrBody C, .one)
  pim : C.code.lookup fPim = some (Decl.pmParams.map (fun p => (p, ShapeHOL.one)), pimBody C, .one)
  non : C.code.lookup Decl.fNon = some ([Decl.pmN].map (fun p => (p, ShapeHOL.one)), Decl.pinMemBody C Decl.natOpPins, .one)
  nz : C.code.lookup fNz0 = some ([(nzU, ShapeHOL.one)], nzBody, .one)
  lea : C.code.lookup fLea = some (leaParams.map (fun p => (p, ShapeHOL.one)), leaBody, .one)
  lgd : C.code.lookup fLgd = some (lgdParams.map (fun p => (p, ShapeHOL.one)), lgdBody, .one)
  cns : CNSCodes mode C
  ccs : CCSCodes mode C
  sll : C.code.lookup fSll = some (sllParams.map (fun p => (p, ShapeHOL.one)), sllBody, .one)
  cmc : C.code.lookup fCmc = some (cmcParams.map (fun p => (p, ShapeHOL.one)), cmcBody, .one)
  cft : C.code.lookup fCft = some (cftParams.map (fun p => (p, ShapeHOL.one)), cftBody, .one)
  cfo : CFOCodes C
  ano : C.code.lookup fAno = some (anoParams.map (fun p => (p, ShapeHOL.one)), anoBody, .one)
  lp : C.code.lookup fInternLParam = some ([(lEn, .one)], internLParamBody, .one)
  lz : C.code.lookup fInternLZero = some ([], internLZeroBody, .one)
  elv : C.code.lookup fElv = some (elvParams.map (fun p => (p, ShapeHOL.one)), elvBody, .one)
  gb : GBCodes mode C
  self : C.code.lookup fGa = some (gaParams.map (fun p => (p, ShapeHOL.one)), gaBody C, .one)

section
variable {σ : Type}

theorem ga_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ gaLocals → (ctxEnv C ++ gaParams.zip vals).get x = none :=
  Knot.params_none C gaLocals gaParams vals (by decide) (by decide)

theorem postGRK_H {C : Ctx} {H : List (BitVec 64)} (hp : C.H <+: H) :
    ∀ a w s' (st : PState σ), PostGRK (ctxH C H) a w s' st → PostGRK C a w s' st := by
  intro a w s' st ⟨EH, envM, H', o, h1, h2, h3, h4, h5⟩
  exact ⟨EH, envM, H', o, h1, hp.trans h2, h3, h4, h5⟩

set_option maxHeartbeats 64000000 in
/-- **`genRecCheck`** of an unnested block: any member, class and recursor count. -/
theorem ga_spec (mode : ConLeche.CheckMode) (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hs : C.side = false) (hpl : C.saved = none) (hc : GACodes mode C) (hf : ConPanqueque.Front.FrontOK C)
    (hg : TblGate C.fe) (hF : FlagsOK C.fe) (hL : LitsPinned C.fe C.pins)
    (p : BlockShape) (hne : p.members ≠ []) (hml : p.members.length < 2 ^ 58) (block : List IConstantInfo) (nb : Bool)
    (hsp : SplitOK p block) (osh : Nat) (hsh : ShapeRep C C.H osh p)
    (hlq : p.lps.length < 2 ^ 58) (hlr : ∀ rc ∈ p.recs, rc.cvR.levelParams.length < 2 ^ 59)
    (hrl58 : p.recs.length < 2 ^ 58)
    (hks : ∀ rc ∈ p.recs, ∃ ks : List ConLeche.Name, ∃ _ : ks.length = rc.cvR.levelParams.length,
      ∀ j (hj : j < rc.cvR.levelParams.length), denoteN C.St.ns rc.cvR.levelParams[j] = some (ks[j]'(by omega)))
    (lsr : ConLeche.Level) (hSd : denoteL C.St.ls p.resSort = some lsr) (hnc : p.numCtors < 2 ^ 63)
    (params : List EIdx) (opm : Nat) (hpm : BlkAt C.H opm (params.map Enc.idxW)) (hpml : params.length < 2 ^ 56)
    (tbl : List NestCtorNf) (ot : Nat) (htb : PRep C C.H ot (fun H o nf => NfRep C H o nf) tbl)
    (htl : tbl.length < 2 ^ 58) (hel : ∀ e ∈ tbl, e.ds.length < 2 ^ 61)
    (cls : List TargetMajor) (hclsl : cls.length < 2 ^ 58)
    (hmsb : ∀ m ∈ cls, m.ctors.length < 2 ^ 58 ∧ m.ds.length < 2 ^ 58) (hnfc : ∀ m ∈ cls, ∀ c ∈ m.ctors, c.2 < 2 ^ 56)
    (olp : Nat) (hlp : EBlk C.H olp (p.lps.map Enc.idxW)) (pp : Nat)
    (hpf : BlkAt C.H pp (params.map Enc.idxW)) (hppl : params.length < 2 ^ 58)
    (rd : ClassRead) (osl : Nat) (hsb : SlotBlk C C.H osl rd.slots) (hsl : rd.slots.length < 2 ^ 56)
    (hcb : ∀ sl ∈ rd.slots, ∀ c C' ihs, sl = .minor c C' ihs → c < 2 ^ 63 ∧ ihs.length < 2 ^ 63)
    (om : Nat) (hM : PtrsRep C C.H om (MemberRep C C.H) p.members) (hnk : p.nP + p.k < 2 ^ 56)
    (orc : Nat) (hRC : BlkAt C.H orc (rd.recCls.map (BitVec.ofNat 64))) (hrcb : ∀ c ∈ rd.recCls, c < 2 ^ 63)
    (oms : Nat) (hT : TMBlk C C.H oms params cls) (s : AState) (hpins : s.pins = C.pins)
    (hcvd : ∀ (g0 : ClassGen) (cvRis : List IConstantVal) (s7 : AState) (pre : List EIdx) s1 s' cvs,
      gaPreL mode C.fe p (nb || cls.any (·.member.isNone)) params tbl rd cls block s = .ok ((g0, cvRis), s7) → g0.prefixBinders s7 = .ok (some pre, s1) →
      classRecTysOk mode C.fe { g0 with pre := pre } p.k p.recs cvRis rd.recCls s1 = .ok (cvs, s') →
      ∀ cv ∈ cvs, (denoteE s'.store cv.type).isSome = true) :
    SpecR (σ := σ) (Pre C s (gaParams.zip [cellA C osh, cellA C opm, cellA C ot,
        BitVec.ofNat 64 tbl.length, cellA C olp, cellA C pp, BitVec.ofNat 64 params.length,
        cellA C osl, BitVec.ofNat 64 rd.slots.length, cellA C om, BitVec.ofNat 64 p.numCtors,
        cellA C oms, BitVec.ofNat 64 cls.length, cellA C orc, boolW nb])) (gaBody C) s
      (genRecCheck mode C.fe p nb params tbl rd cls block) (PostGRK C) := by
  refine specR_prologue (postGRK_locals C) (ga_none C _) ?_
  have hk : p.k ≠ 0 := by simp [BlockShape.k]; exact hne
  rw [genRecCheck_eq mode C.fe p nb params tbl rd cls block hk]
  unfold genRecA
  refine specR_callNIH (C := C) gaX fTrk trkParams [vv gaSh] (trkBody C) [cellA C osh] (by decide) rfl (by decide) hc.trk.self
    ⟨by simp +decide [sev, Env.get, gaParams, ctxEnv], trivial⟩
    (fun a w s' st => targetRecPins p block s = .ok (a, s') ∧ Decl.PostU C a w s' st)
    (fun a _ s' _ => targetRecPins p block s = .ok (a, s'))
    (fun a w s' st ⟨hr, H', hp', hsr⟩ => ⟨H', hp', hr, hsr⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu trkParams _ rfl hlk)
      (trk_spec ra C hok hf hc.trk p block hsp hne hml osh hsh hlq hlr s hpins)))
    (fun _ w s1 H1 hp1 htrp => ?_)
  have hp1' : C.H <+: H1 := hp1
  have hsh0 := hsh
  obtain ⟨orl, horl, hRl⟩ := hsh.2.1
  refine UD.specR_heapLoadI' (C := ctxH C H1) gaOrl _ (osh + 1) _ (get_prefix horl hp1') (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv]; exact cellA_add_ofNat C osh 1) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H1) gaNrl (vv gaOrl) orl _ (get_prefix hRl.1 hp1') (by decide)
    (by simp [sev, Env.get_cons]; rfl) ?_
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
  have hHN' : H1.length ≤ C.HN := hHN
  have hlay := hok.heapLay
  have hrlen : p.recs.length < 2 ^ 58 := hrl58
  have hcsrC : CSRCodes mode C :=
    ⟨hc.gcc, hc.pim, hc.non, hc.gb.crs.cro.k, hc.gb.crs.cro.ac, hc.ccv, hc.csr⟩
  refine specR_callNIH (C := ctxH C H1) gaX fCsr csrParams [vv gaOrl, .const 0, vv gaNrl] (csrBody C)
    [cellA C orl, BitVec.ofNat 64 0, BitVec.ofNat 64 p.recs.length] (by decide) rfl (by decide) hc.csr
    ⟨by simp +decide [sev, Env.get_cons], rfl, by simp +decide [sev, Env.get_cons], trivial⟩
    (fun a w s' st => classStreamRecs mode C.fe p.recs s1 = .ok (a, s') ∧
      PostCSR (ctxH C H1) (p.recs.map (·.cvR)) a w s' st)
    (fun a _ s' _ => classStreamRecs mode C.fe p.recs s1 = .ok (a, s') ∧ a = p.recs.map (·.cvR))
    (fun a w s' st ⟨hr, h0, H', hp', hsr⟩ => ⟨H', hp', ⟨hr, h0⟩, hsr⟩)
    (fun u hu _ hlk => specR_run <| Knot.specR_of_pre u (pre_of_lookups hu csrParams _ rfl hlk)
      (by
        have h := csr_spec (σ := σ) mode ra C hok hs hcsrC p.recs orl hRl hrlen hlr hks
          _ 0 H1 s1 rfl (Nat.zero_le _) hp1'
        rw [List.drop_zero] at h
        exact h))
    (fun cvRis w s2 H2 hp2 ⟨hccv, hcvs⟩ => ?_)
  subst hcvs
  have hp2' : H1 <+: H2 := hp2
  have hpC2 : C.H <+: H2 := hp1'.trans hp2'
  obtain ⟨-, -, ⟨hnPw, hnPb⟩, helw, hrsw, hlgw, -⟩ := hsh
  refine UD.specR_heapLoadI' (C := ctxH C H2) gaLg _ (osh + 5) _ (get_prefix hlgw hpC2) (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv]; exact cellA_add_ofNat C osh 5) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H2) gaRsrt _ (osh + 4) _ (get_prefix hrsw hpC2) (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv]; exact cellA_add_ofNat C osh 4) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H2) gaK (vv gaOm) om _ (get_prefix hM.1 hpC2) (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv]; rfl) ?_
  have hkb : p.k < 2 ^ 63 := by omega
  refine specR_callPure (C := ctxH C H2) gaAo fAno anoParams [vv gaOms, .const 0, vv gaNcl] anoBody
    [cellA C oms, BitVec.ofNat 64 0, BitVec.ofNat 64 cls.length] ((cls.drop 0).any (·.member.isNone)) (by decide) rfl
    (by decide) hc.ano
    ⟨by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv], rfl,
      by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv], trivial⟩
    (PostBH (ctxH C H2)) (fun a w _ H' => H2 = H' ∧ w = boolW a)
    (fun a w s' st ⟨hw, hsr⟩ => ⟨H2, List.prefix_refl _, ⟨rfl, hw⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu anoParams _ rfl hlk)
      (ano_spec C hok hc.ano cls oms H2 (tmBlkR_mono hpC2 (tmBlkR_of_tmBlk hT)) (by omega) cls.length 0 s2
        (by omega) (by omega)))
    (fun w H2' _ ⟨eH, hw⟩ => ?_)
  subst eH hw
  refine specR_assignI gaNb2 _ (boolW (nb || cls.any (·.member.isNone))) (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv, List.drop_zero, boolW_or]) ?_
  refine specR_callNIH (C := ctxH C H2) gaX fLgd lgdParams [vv gaLg, vv gaRsrt, vv gaNc, vv gaK, vv gaNb2] lgdBody
    [boolW p.large, Enc.idxW p.resSort, BitVec.ofNat 64 p.numCtors, BitVec.ofNat 64 p.k,
      boolW (nb || cls.any (·.member.isNone))] (by decide) rfl (by decide) hc.lgd
    ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons],
      by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv], by simp +decide [sev, Env.get_cons]; rfl,
      by simp +decide [sev, Env.get_cons], trivial⟩
    (fun a w s' st => (if p.large then (blockLargeElimAllowed p (nb || cls.any (·.member.isNone)) >>= fun b => if b then pure () else
      fail (.invalid "generated recursor: large eliminator on a block whose sort may be Prop (official: elim_only_at_universe_zero)"))
      else pure ()) s2 = .ok (a, s') ∧ Decl.PostU (ctxH C H2) a w s' st)
    (fun a _ s' _ => (if p.large then (blockLargeElimAllowed p (nb || cls.any (·.member.isNone)) >>= fun b => if b then pure () else
      fail (.invalid "generated recursor: large eliminator on a block whose sort may be Prop (official: elim_only_at_universe_zero)"))
      else pure ()) s2 = .ok (a, s'))
    (fun a w s' st ⟨hr, H', hp', hsr⟩ => ⟨H', hp', hr, hsr⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu lgdParams _ rfl hlk)
      (lgd_spec (ctxH C H2) hc.nz hc.lea p hkb lsr hSd hnc _ _ s2)))
    (fun _ w s3 H3 hp3 hlgdr => ?_)
  have hp3' : H2 <+: H3 := hp3
  have hpC3 : C.H <+: H3 := hpC2.trans hp3'
  have hcnsC : CNSCodes mode C := hc.cns
  refine specR_callNIH (C := ctxH C H3) gaNf fCns cnsParams
    [vv gaOms, .const 0, vv gaNcl, vv gaOt, vv gaNt, vv gaOlp, vv gaOm, vv gaPp, vv gaNpp]
    (cnsBody C) [cellA C oms, BitVec.ofNat 64 0, BitVec.ofNat 64 cls.length, cellA C ot, BitVec.ofNat 64 tbl.length,
      cellA C olp, cellA C om, cellA C pp, BitVec.ofNat 64 params.length] (by decide) rfl (by decide) hcnsC.self
    ⟨by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv], rfl,
      by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv],
      by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv],
      by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv],
      by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv], trivial⟩
    (fun r w s' st => classesNfs mode C.fe p (p.formers.map (·.type)) tbl cls s3 = .ok (r, s') ∧
      PostCns (ctxH C H3) cls r w s' st)
    (fun r w s' H' => classesNfs mode C.fe p (p.formers.map (·.type)) tbl cls s3 = .ok (r, s') ∧
      ∃ o, w = cellA C o ∧ r.length = cls.length ∧
        (∀ j (h1 : j < r.length) (h2 : j < cls.length), r[j] = { cls[j] with nfs := r[j].nfs }) ∧
        PRep C H' o (fun H o es => PRep C H o (fun H o nf => NfRep C H o nf) es) (r.map (·.nfs)))
    (fun r w s' st ⟨hrr, H', o, hp', hw, hl, hag, hb, hsr⟩ => ⟨H', hp', ⟨hrr, o, hw, hl, hag, by exact hb⟩, hsr⟩)
    (fun u hu _ hlk => specR_run <| Knot.specR_of_pre u (pre_of_lookups hu cnsParams _ rfl hlk) (by
      have h := cns_spec (σ := σ) mode ra C hok hs hcnsC p (p.formers.map (·.type)) rfl params cls tbl oms olp om pp ot
        (by omega) hml hppl htl hel hclsl hmsb
        C.H (List.prefix_refl _) hT hlp hM hpf htb cls.length 0 H3 s3 (by simp) (by simp) hpC3
      rw [List.drop_zero] at h
      exact h))
    (fun ms2 w s4 H4 hp4 ⟨htmnr, onf, hw, hms2l, hag, hnfb⟩ => ?_)
  subst hw
  have hT2 : TMBlkR C C.H oms ms2 := by
    obtain ⟨ps, hl, hb, hr⟩ := tmBlkR_of_tmBlk hT
    refine ⟨ps, by omega, hb, fun k hk => ?_⟩
    obtain ⟨op, h1, h2⟩ := hr k (by omega)
    refine ⟨op, h1, ?_⟩
    rw [hag k hk (by omega)]; exact h2
  have hmem2 : ∀ m ∈ ms2, True ∧ m.pfvs = params ∧ (m.ctors.length < 2 ^ 58 ∧ m.ds.length < 2 ^ 58) ∧
      (∀ c ∈ m.ctors, c.2 < 2 ^ 56) := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    have hi' : i < cls.length := by omega
    rw [hag i hi hi']
    obtain ⟨ps, hpsl, -, hpsr⟩ := hT
    obtain ⟨-, -, -, hpf0, -⟩ := hpsr i hi'
    exact ⟨trivial, hpf0, hmsb cls[i] (List.getElem_mem hi'), hnfc cls[i] (List.getElem_mem hi')⟩
  have hnfl : ∀ t ∈ ms2.map (·.nfs), t.length < 2 ^ 58 := by
    intro t ht
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ht
    have := classesNfs_len mode C.fe p (p.formers.map (·.type)) tbl cls s3 ms2 s4 htmnr m hm
    omega
  have hp4' : H3 <+: H4 := hp4
  have hpC4 : C.H <+: H4 := hpC3.trans hp4'
  refine UD.specR_heapLoadI' (C := ctxH C H4) gaNp _ (osh + 2) _ (get_prefix hnPw hpC4) (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv]; exact cellA_add_ofNat C osh 2) ?_
  refine specR_assignI gaNk _ (BitVec.ofNat 64 (p.nP + p.k)) (by decide)
    (by simp +decide [sev, Env.get_cons]; rw [BitVec.ofNat_add]; rfl) ?_
  refine specR_callNIH (C := ctxH C H4) gaCss fCcs ccsParams
    [vv gaOms, .const 0, vv gaNcl, vv gaNf, vv gaNcl, vv gaOsl, vv gaNsl, vv gaNk, vv gaOm, vv gaOlp, .const 0, vv gaPp,
      vv gaNpp, .const 0] (ccsBody C)
    [cellA C oms, BitVec.ofNat 64 0, BitVec.ofNat 64 ms2.length, cellA C onf, BitVec.ofNat 64 (ms2.map (·.nfs)).length, cellA C osl,
      BitVec.ofNat 64 rd.slots.length, BitVec.ofNat 64 (p.nP + p.k), cellA C om, cellA C olp, 0,
      cellA C pp, BitVec.ofNat 64 params.length, 0] (by decide) rfl (by decide) hc.ccs.self
    ⟨by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv], rfl, by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv, hms2l], by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv, hms2l], by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv], by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv], rfl, by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv], rfl, trivial⟩
    (fun a w s' st => classesCtors mode C.fe p (p.formers.map (·.type)) rd ms2 0 (ms2.drop 0) s4 = .ok (a, s') ∧
      PostCCss (ctxH C H4) a w s' st)
    (fun xss w s' H' => classesCtors mode C.fe p (p.formers.map (·.type)) rd ms2 0 (ms2.drop 0) s4 = .ok (xss, s') ∧
      ∃ o, w = cellA C o ∧ PRep C H' o (fun H o xs => PRep C H o (fun H o cc => CCRep C H o cc) xs) xss)
    (fun a w s' st ⟨hrun, H', o, hp', hw, hr, hsr⟩ => ⟨H', hp', ⟨hrun, o, hw, hr⟩, hsr⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu ccsParams _ rfl hlk) (by
      have h := ccs_spec (σ := σ) mode ra (ctxH C H4) (ctxOK_H hok H4) hs (by ctx_trg hc.ccs) p
        (p.formers.map (·.type)) rfl hml 0 0
        rd ms2 oms (tmBlkR_mono hpC4 hT2) params (fun m hm => (hmem2 m hm).2.1) (by omega)
        (fun m hm => (hmem2 m hm).2.2.1) (fun m hm => (hmem2 m hm).2.2.2)
        om (ptrsRep_mono hpC4 (fun _ _ h => memberRep_mono hpC4 h) hM) onf osl (ms2.map (·.nfs)) (by simp) hnfl (by exact hnfb)
        (fun j hj hj' c hc => by simp) (by omega) hcb (slotBlk_mono hpC4 hsb) hnk
        olp pp (by omega) hppl (eblk_mono hlp hpC4) (blkAt_mono hpf hpC4) ms2.length 0 H4 s4 (by simp) (by simp)
        (List.prefix_refl _)
      exact h)))
    (fun xss w s5 H5 hp5 ⟨hrunS, ocss, hw, hcss⟩ => ?_)
  subst hw
  rw [List.drop_zero] at hrunS
  have hp5' : H4 <+: H5 := hp5
  have hpC5 : C.H <+: H5 := hpC4.trans hp5'
  have hxprops := classesCtors_props _ _ hrunS
  have hxb : ∀ xs ∈ xss, xs.length < 2 ^ 58 ∧ ∀ x ∈ xs, x.nF < 2 ^ 56 := by
    intro xs hx
    obtain ⟨m, hm, hl, hn⟩ := hxprops xs hx
    refine ⟨by rw [hl]; exact (hmem2 m hm).2.2.1.1, fun x hx' => ?_⟩
    obtain ⟨ct, hct, he⟩ := hn x hx'
    rw [he]; exact (hmem2 m hm).2.2.2 ct hct
  have hxssl : xss.length = ms2.length := by
    obtain ⟨os, hosl, -, -⟩ := hcss
    have := classesCtors_len_eq hrunS
    simpa using this
  have hsumb : (xss.map List.length).sum ≤ 2 ^ 58 * xss.length := by
    have : ∀ (l : List (List ClassCtor)), (∀ xs ∈ l, xs.length < 2 ^ 58) → (l.map List.length).sum ≤ 2 ^ 58 * l.length := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := hl a List.mem_cons_self
        have h2 := ih (fun xs hx => hl xs (List.mem_cons_of_mem _ hx))
        rw [Nat.mul_succ]; omega
    exact this xss (fun xs hx => (hxb xs hx).1)
  refine specR_callPure (C := ctxH C H5) gaSum fSll sllParams [vv gaCss, .const 0, vv gaNcl, .const 0] sllBody
    [cellA C ocss, BitVec.ofNat 64 0, BitVec.ofNat 64 xss.length, BitVec.ofNat 64 0] (xss.map List.length).sum
    (by decide) rfl (by decide) hc.sll
    ⟨by simp +decide [sev, Env.get_cons], rfl, by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv, hxssl, hms2l], rfl, trivial⟩
    (PostSLL (ctxH C H5) s5) (fun r w s' H' => H' = H5 ∧ w = BitVec.ofNat 64 r ∧ r < 2 ^ 62)
    (fun r w s' st ⟨_, hw, hsr, hb⟩ => ⟨H5, List.prefix_refl _, ⟨rfl, hw, hb⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu sllParams _ rfl hlk)
      (specR_congr (m' := pure (0 + ((xss.drop 0).map List.length).sum)) (by simp)
        (sll_spec C hok hc.sll xss ocss H5 hcss (by omega) xss.length 0 0 s5 (by simp) (by simp) (by decide))))
    (fun wsum H5s _ ⟨eH, hwsum, hsumb⟩ => ?_)
  subst H5s hwsum
  refine specR_congr (m' := (pure ((rd.slots.drop 0).filter ClassSlot.isMinor).length : AM Nat) >>= fun c =>
    (if (c == (List.map List.length xss).sum) = true then pure () else
      fail (CheckError.invalid "generated recursor: the recursors' prefix has a minor premise for no constructor of a class (official: invalid recursor)")) >>= fun _ => _)
    (by rw [pure_bind, List.drop_zero]) ?_
  refine specR_callNIH (C := ctxH C H5) gaMc fCmc cmcParams [vv gaOsl, .const 0, vv gaNsl] cmcBody
    [cellA C osl, BitVec.ofNat 64 0, BitVec.ofNat 64 rd.slots.length] (by decide) rfl (by decide) hc.cmc
    ⟨by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv], rfl, by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv], trivial⟩
    (fun a w s' st => (pure ((rd.slots.drop 0).filter ClassSlot.isMinor).length : AM Nat) s5 = .ok (a, s') ∧
      PostCMC (ctxH C H5) s5 a w s' st)
    (fun r w s' H' => (pure ((rd.slots.drop 0).filter ClassSlot.isMinor).length : AM Nat) s5 = .ok (r, s') ∧
      H' = H5 ∧ s' = s5 ∧ w = BitVec.ofNat 64 r)
    (fun r w s' st ⟨hrun, h0, h1, h2⟩ => ⟨H5, List.prefix_refl _, ⟨hrun, rfl, h0, h1⟩, h2⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu cmcParams _ rfl hlk)
      (cmc_spec C hc.cmc rd.slots osl (by omega) H5 (slotBlk_mono hpC5 hsb) rd.slots.length 0 s5 (by omega) (by omega))))
    (fun cnt w s6 H6 hp6 ⟨hrun, eH, es, hw⟩ => ?_)
  subst H6 es hw
  have hcntb : cnt ≤ rd.slots.length := by
    obtain ⟨rfl, -⟩ := AM.pure_ok hrun
    have := List.length_filter_le ClassSlot.isMinor (rd.slots.drop 0); simp at this ⊢; omega
  by_cases hce : cnt = (xss.map List.length).sum
  swap
  · have hne : BitVec.ofNat 64 cnt ≠ BitVec.ofNat 64 (xss.map List.length).sum := fun e => hce (by
      have := congrArg BitVec.toNat e; simp at this; omega)
    exact specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
      (fun h => absurd rfl h) (fun _ => specR_hangI)
  refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hce])
    (fun _ => ?_) (fun h => absurd h (by decide))
  simp only [hce, beq_self_eq_true, ite_true, pure_bind]
  -- the former types' block
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN5 => ?_)
  have hHN5' : H5.length ≤ C.HN := hHN5
  refine specR_allocI (C := ctxH C H5) gaFts _ (ms2.length + 1) (by omega) (by decide) (fun v => ?_)
    (fun H7 ws hp7 hws hroom => ?_)
  · simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv, hms2l]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hp7' : H5 <+: H7 := hp7
  have hq0 : H7.length < (ctxH (ctxH C H5) (H7 ++ ws)).H.length := by show H7.length < (H7 ++ ws).length; simp; omega
  refine specR_heapStoreI (ctxOK_H hok _) (vv gaFts) (vv gaNcl) H7.length hq0 (BitVec.ofNat 64 ms2.length)
    (by simp +decide [sev, Env.get_cons] <;> rfl) (by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv, hms2l]) ?_
  change SpecR (Inv (ctxH C ((H7 ++ ws).set H7.length (BitVec.ofNat 64 ms2.length))) _ _ _ _) _ _ _ _
  obtain ⟨hBlen, hpB, hB0⟩ := alloc_len_blk (H2 := H7) (n := ms2.length) hws
  generalize (H7 ++ ws).set H7.length (BitVec.ofNat 64 ms2.length) = B at hBlen hpB hB0 ⊢
  let Hc := B.take (H7.length + 1)
  have hpcB : Hc <+: B := List.take_prefix _ _
  have hpc : H7 <+: Hc := by
    refine prefix_of_get? (by simp [Hc]; omega) (fun j hj => ?_)
    simp only [Hc]; rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hj]
    exact get_prefix (List.getElem?_eq_getElem hj) hpB
  have hHc0 : Hc[H7.length]? = some (BitVec.ofNat 64 ms2.length) := by
    simp only [Hc]; rw [List.getElem?_take_of_lt (by omega)]; exact hB0
  have hpCc : C.H <+: Hc := hpC5.trans (hp7'.trans hpc)
  refine specR_congr (m' := (ms2.drop 0).mapM (classFormerTy mode C.fe (p.members.map (·.cvT))) >>= fun f => _)
    (by rw [List.drop_zero]; rfl) ?_
  refine specR_callNIG (C := ctxH C B) gaX fCft cftParams [vv gaOms, .const 0, vv gaNcl, vv gaOm, vv gaFts] cftBody
    [cellA C oms, BitVec.ofNat 64 0, BitVec.ofNat 64 ms2.length, cellA C om, cellA C H7.length] (by decide) rfl
    (by decide) hc.cft
    ⟨by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv], rfl,
      by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv, hms2l],
      by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv], by simp +decide [sev, Env.get_cons]; rfl, trivial⟩
    (fun r w s' st => (ms2.drop 0).mapM (classFormerTy mode C.fe (p.members.map (·.cvT))) s6 = .ok (r, s') ∧
      PostTHF C Hc H7.length 0 ms2.length r w s' st)
    (fun r w s' H' => (ms2.drop 0).mapM (classFormerTy mode C.fe (p.members.map (·.cvT))) s6 = .ok (r, s') ∧
      Hc <+: H' ∧ r.length + 0 = ms2.length ∧
      ∀ j (hj : j < r.length), H'[H7.length + 1 + 0 + j]? = some (Enc.idxW r[j]))
    (fun r w s' st ⟨hr, H', hp', hs', hl', hc'⟩ => ⟨H', ⟨hr, hp', hl', hc'⟩, hs'⟩)
    (fun u hu _ hlk => by
      have h := cft_spec (σ := σ) mode ra C hok hc.cft hc.cfo p.members ms2 oms om H7.length C.H hT2 hM hml (by omega)
        _ 0 B Hc s6 rfl (Nat.zero_le _) hpCc (by simp [Hc]) hpcB (by omega)
      exact specR_run (Knot.specR_of_pre u (pre_of_lookups hu cftParams _ rfl hlk) h))
    (fun fTC w s7 H8 ⟨hftrun, hp8, hfl, hfc⟩ => ?_)
  rw [List.drop_zero] at hftrun
  have hp8' : H5 <+: H8 := hp7'.trans (hpc.trans hp8)
  have hpC8 : C.H <+: H8 := hpC5.trans hp8'
  have hftb : BlkAt H8 H7.length (fTC.map Enc.idxW) := by
    refine ⟨by simpa [show fTC.length = ms2.length by omega] using get_prefix hHc0 hp8, fun j hj => ?_⟩
    simp only [List.length_map] at hj
    simpa using hfc j hj
  refine UD.specR_heapLoadI' (C := ctxH C H8) gaEl _ (osh + 3) _ (get_prefix helw hpC8) (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv]; exact cellA_add_ofNat C osh 3) ?_
  refine specR_callNIH (C := ctxH C H8) gaEv fElv elvParams [vv gaLg, vv gaEl] elvBody [boolW p.large, Enc.idxW p.elim]
    (by decide) rfl (by decide) hc.elv ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], trivial⟩
    (fun e w s' st => structElimLevel p.elim p.large s7 = .ok (e, s') ∧ PostL (ctxH C H8) e w s' st)
    (fun e w s' _ => structElimLevel p.elim p.large s7 = .ok (e, s') ∧ w = Enc.idxW e)
    (fun e w s' st ⟨hr, hw, hsr⟩ => ⟨H8, List.prefix_refl _, ⟨hr, hw⟩, hsr⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu elvParams _ rfl hlk)
      (elv_spec ra (ctxH C H8) (ctxOK_H hok H8) hc.lp hc.lz p.elim p.large s7)))
    (fun elim w s8 H9 hp9 ⟨helvr, hw⟩ => ?_)
  subst hw
  have hp9' : H8 <+: H9 := hp9
  have hpC9 : C.H <+: H9 := hpC8.trans hp9'
  have hp59 : H5 <+: H9 := hp8'.trans hp9'
  have hgaPre : gaPreL mode C.fe p (nb || cls.any (·.member.isNone)) params tbl rd cls block s =
      .ok ((⟨p.nP, params, ms2, fTC, rd.slots, xss, elim, []⟩, p.recs.map (·.cvR)), s8) := by
    have hcnt : ((rd.slots.filter ClassSlot.isMinor).length == (xss.map List.length).sum) = true := by
      obtain ⟨e, -⟩ := AM.pure_ok hrun; rw [← hce]; simpa using e.symm
    unfold gaPreL
    rw [am_bind_run htrp, am_bind_run hccv, am_bind_run hlgdr, am_bind_run htmnr, am_bind_run hrunS]
    simp only [hcnt, ite_true, pure_bind]
    have hftrun' : ms2.mapM (classFormerTy mode C.fe p.formers) s6 = .ok (fTC, s7) := hftrun
    rw [am_bind_run hftrun', am_bind_run helvr]; rfl
  refine specR_congr (m' := _ >>= fun r => pure r) (by rw [bind_pure]) ?_
  refine specR_callNC (C := ctxH C H9) (D := ctxLocals ++ gaLocals) gaRs fGb gbParams
    [vv gaPm, vv gaOsl, vv gaNsl, vv gaNp, vv gaEv, vv gaOms, vv gaCss, vv gaFts, vv gaOrl, vv gaOrc, vv gaK] gbBody
    [cellA C opm, cellA C osl, BitVec.ofNat 64 rd.slots.length, BitVec.ofNat 64 p.nP, Enc.idxW elim, cellA C oms,
      cellA C ocss, cellA C H7.length, cellA C orl, cellA C orc, BitVec.ofNat 64 p.k] (by decide) rfl (by decide)
    hc.gb.self
    ⟨by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv],
      by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv], by simp +decide [sev, Env.get_cons],
      by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv],
      by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons]; rfl, by simp +decide [sev, Env.get_cons],
      by simp +decide [sev, Env.get_cons, Env.get, gaParams, ctxEnv], by simp +decide [sev, Env.get_cons]; rfl, trivial⟩
    (PostGRK (ctxH C H9))
    (fun r w s' C' => ∃ EH envM H o, C' = ctxNew (ctxH C H9) r.1 EH envM H ∧ C.EH <+: EH ∧ H9 <+: H ∧
      CtxOK (ctxNew (ctxH C H9) r.1 EH envM H) ∧ TblGate r.1 ∧ FlagsOK r.1 ∧ LitsPinned r.1 C.pins ∧
      (∀ n, r.1.find? n = C.fe.find? n) ∧ (∀ n, r.1.findTable? n = C.fe.findTable? n) ∧
      w = cellA C o ∧ PRep C H o (fun H o t => RRRep C H o t) r.2)
    (fun r w s' st ⟨EH, envM, H, o, h1, h2, h3, h4, h5⟩ => ⟨_, ⟨EH, envM, H, o, rfl, h1, h2, h3, h5⟩, h4⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu gbParams _ rfl hlk)
      (gb_spec mode ra (ctxH C H9) (ctxOK_H hok H9) hs hpl (by ctx_trg hc.gb) hg hF hL p (by unfold BlockShape.k; omega) hlr hks
        ⟨p.nP, params, ms2, fTC, rd.slots, xss, elim, []⟩ opm osl hpml (blkAt_mono hpm hpC9) hsl
        (slotBlk_mono hpC9 hsb) hxb (by show p.nP < _; omega)
        (fun sl h c C' ihs e => (hcb sl h c C' ihs e).1) oms (tmBlkR_mono hpC9 hT2)
        ocss H7.length (pRep_mono hp59 (fun _ _ h => pRep_mono hp59 (fun _ _ => ccRep_mono hp59) h) hcss)
        (blkAt_mono hftb hp9') orl (ptrsRep_mono hpC9 (fun _ _ => recRep_mono hpC9) hRl) rd.recCls hrcb orc
        (blkAt_mono hRC hpC9) s8
        (fun pre s1 s' cvs hpb h => hcvd _ _ s8 pre s1 s' cvs hgaPre hpb h)))
    (fun r w s9 C9 ⟨EH, envM, H, o, eC, h1, h2, h3, h4⟩ => ?_)
  subst eC
  exact specR_returnI _ _ (by simp [sev, Env.get_cons]) (fun t ht => ⟨EH, envM, H, o, h1, hpC9.trans h2, h3,
    sr_of_eq ht.sr rfl rfl rfl rfl, h4⟩)

end

end ConPanqueque.T.Ind
