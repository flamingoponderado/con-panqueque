import ConPanqueque.T.Decl.PinDec
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# The pin sets in the value heap: the lists, the operations, the sets
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.WC
open ConPanqueque.V.Enc
open ConPanqueque.Prelude (pRole tyOf tpOf skipI skipNI rangeTy rangeTp decOpsE decSetsI strLit roleOfStr PinOpI
  PinAccI)

theorem rangeTy_cons (ds : List IDeclaration) (j e : Nat) (h : j < e) (hl : j < ds.length) :
    rangeTy ds j e = tyOf ds[j] :: rangeTy ds (j + 1) e := by
  unfold rangeTy
  rw [List.drop_eq_getElem_cons hl, show e - j = (e - (j + 1)) + 1 by omega, List.take_succ_cons]; rfl

theorem rangeTp_cons (ds : List IDeclaration) (j e : Nat) (h : j < e) (hl : j < ds.length) :
    rangeTp ds j e = tpOf ds[j] :: rangeTp ds (j + 1) e := by
  unfold rangeTp
  rw [List.drop_eq_getElem_cons hl, show e - j = (e - (j + 1)) + 1 by omega, List.take_succ_cons]; rfl

theorem rangeTy_nil (ds : List IDeclaration) (j e : Nat) (h : e ≤ j) : rangeTy ds j e = [] := by
  simp [rangeTy, show e - j = 0 by omega]

theorem rangeTp_nil (ds : List IDeclaration) (j e : Nat) (h : e ≤ j) : rangeTp ds j e = [] := by
  simp [rangeTp, show e - j = 0 by omega]

theorem pRole4_lps (st : EStore) (d : IDeclaration) (h : pRole st d = 4) :
    ∃ cv v, d = .opaqueDecl cv v ∧ cv.levelParams.length = 1 := by
  cases d with
  | opaqueDecl cv v =>
    refine ⟨cv, v, rfl, ?_⟩
    simp only [pRole] at h
    split at h
    · split at h
      · rcases ConPanqueque.Prelude.roleOfStr_spec h (by decide) with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, _, e⟩
        all_goals first | exact e | exact absurd e (by decide)
      · exact absurd h (by decide)
    · exact absurd h (by decide)
  | _ => simp [pRole] at h

def fPrfs := ofString "pinProofs"
def fTps := ofString "pinTypePins"
def lsParamsP : List MlS := [pdB, pdJ, pdE]

def prfsBody (C : Ctx) : ProgHOL 64 := prologue [pdQ, pdX, pdY, pdZ] <|
  .ite (.cmp .lower (vv pdJ) (vv pdE))
    (.seq (.assign .local pdQ (.load .one (slotE pdB pdJ))) <|
     .seq (.assign .local pdX (.load .one (.op .add [vv pdQ, .const 24]))) <|
     callX pdY fPrfs [vv pdB, .op .add [vv pdJ, .const 1], vv pdE] <|
     alloc2 C pdZ (vv pdX) (vv pdY) <| .return (vv pdZ))
    (.return (.const 0))

def tpsBody (C : Ctx) : ProgHOL 64 := prologue [pdQ, pdL, pdX, pdT, pdY, pdZ] <|
  .ite (.cmp .lower (vv pdJ) (vv pdE))
    (.seq (.assign .local pdQ (.load .one (slotE pdB pdJ))) <|
     .seq (.assign .local pdL (.load .one (.op .add [vv pdQ, .const 16]))) <|
     .seq (.assign .local pdX (.load .one (.op .add [vv pdL, .const 8]))) <|
     .seq (.assign .local pdT (.load .one (.op .add [vv pdQ, .const 24]))) <|
     callX pdY fTps [vv pdB, .op .add [vv pdJ, .const 1], vv pdE] <|
     alloc3 C pdZ (vv pdX) (vv pdT) (vv pdY) <| .return (vv pdZ))
    (.return (.const 0))

section
variable {σ : Type}

def PostTP (C : Ctx) (L : List (NIdx × EIdx)) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H', C.H <+: H' ∧ TPList C.HB H' w L ∧ SR (ctxH C H') s' st

theorem postTP_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostTP C a w s' st → PostTP C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', hp, hl, hsr⟩ => ⟨H', hp, hl, sr_of_eq hsr rfl rfl rfl rfl⟩

/-- **The proof list** of records `[j, e)`. -/
theorem prfs_spec (C : Ctx) (hok : CtxOK C)
    (hc : C.code.lookup fPrfs = some (lsParamsP.map (fun p => (p, ShapeHOL.one)), prfsBody C, .one))
    (ob : Nat) (ds : List IDeclaration) (hlen : ds.length < 2 ^ 61) (e : Nat) (he : e ≤ ds.length) :
    ∀ j (H : List (BitVec 64)) (s : AState), C.H <+: H → RegRd C H ob ds → j ≤ e →
      (∀ k (hk : k < ds.length), j ≤ k → k < e → pRole s.store ds[k] = 3) →
      SpecR (σ := σ) (Pre (ctxH C H) s (lsParamsP.zip [cellA C ob, BitVec.ofNat 64 j, BitVec.ofNat 64 e]))
        (prfsBody C) s (pure (rangeTy ds j e)) (PostEL (ctxH C H)) := by
  intro j
  induction h : e - j generalizing j with
  | zero =>
    intro H s hp hr hje _
    refine specR_prologue (postEL_locals _) (Knot.params_none _ [pdQ, pdX, pdY, pdZ] lsParamsP _ (by decide) (by decide)) ?_
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, lsParamsP, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL,
      nd_lt_iff j e (by omega) (by omega)] <;> omega) (fun h => absurd rfl h) (fun _ => ?_)
    rw [rangeTy_nil ds j e (by omega)]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ n ih =>
    intro H s hp hr hje hall
    have hjl : j < ds.length := by omega
    refine specR_prologue (postEL_locals _) (Knot.params_none _ [pdQ, pdX, pdY, pdZ] lsParamsP _ (by decide) (by decide)) ?_
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, lsParamsP, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL,
      nd_lt_iff j e (by omega) (by omega)] <;> omega) (fun _ => ?_) (fun h => absurd h (by decide))
    obtain ⟨o, hslot, hrec⟩ := hr j hjl
    obtain ⟨-, cv, v, ol, hd, -, -, g3, -, -⟩ := recRd_opq s.store hrec (by rw [hall j hjl le_rfl (by omega)]; decide)
    refine UD.specR_heapLoadI' (C := ctxH C H) pdQ _ (ob + 1 + j) _ hslot (by decide)
      (by simp +decide [sev, Env.get, lsParamsP, ctxEnv, slotE]; exact cellA_idx C ob j) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) pdX _ (o + 3) _ g3 (by decide)
      (by simp +decide [sev, Env.get]; exact cellA_add_ofNat C o 3) ?_
    rw [rangeTy_cons ds j e (by omega) hjl]
    refine specR_callPure (C := ctxH C H) pdY fPrfs lsParamsP [vv pdB, .op .add [vv pdJ, .const 1], vv pdE] (prfsBody C)
      [cellA C ob, BitVec.ofNat 64 (j + 1), BitVec.ofNat 64 e] (rangeTy ds (j + 1) e) (by decide) rfl (by decide) hc
      ⟨by simp +decide [sev, Env.get, lsParamsP, ctxEnv] <;> rfl, by simp +decide [sev, Env.get, lsParamsP, ctxEnv]; exact word_add1_eq j,
        by simp +decide [sev, Env.get, lsParamsP, ctxEnv] <;> rfl, trivial⟩
      (PostEL (ctxH C H)) (fun L w _ H' => EList C.HB H' w L)
      (fun L w s' st ⟨H', hp', hl', hsr⟩ => ⟨H', hp', hl', hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu lsParamsP _ rfl hlk)
        (ih (j + 1) (by omega) H s hp hr (by omega) (fun k hk h1 h2 => hall k hk (by omega) h2)))
      (fun wL H1 hp1 hl1 => ?_)
    refine specR_alloc2I (ctxOK_H hok H1) pdZ (vv pdX) (vv pdY) (Enc.idxW cv.type) wL (by decide)
      (fun _ => by simp +decide [sev, Env.get]) (fun _ => by simp +decide [sev, Env.get]) (fun H2 ws hp2 hws => ?_)
    obtain ⟨k0, k1⟩ := img2_get H2 ws (Enc.idxW cv.type) wL hws
    have q2 := (hp2 : H1 <+: H2).trans (img2_prefix H2 ws (Enc.idxW cv.type) wL hws)
    have htj : tyOf ds[j] = cv.type := by rw [hd]; rfl
    rw [htj]
    exact specR_returnI _ (cellA C H2.length) (by simp [sev, Env.get_cons]; rfl) (fun t ht =>
      ⟨_, hp1.trans q2, ⟨H2.length, wL, rfl, k0, k1, eList_mono q2 _ wL hl1⟩, sr_of_eq ht.sr rfl rfl rfl rfl⟩)


/-- **The type-pin list** of records `[j, e)`. -/
theorem tps_spec (C : Ctx) (hok : CtxOK C)
    (hc : C.code.lookup fTps = some (lsParamsP.map (fun p => (p, ShapeHOL.one)), tpsBody C, .one))
    (ob : Nat) (ds : List IDeclaration) (hlen : ds.length < 2 ^ 61) (e : Nat) (he : e ≤ ds.length) :
    ∀ j (H : List (BitVec 64)) (s : AState), C.H <+: H → RegRd C H ob ds → j ≤ e →
      (∀ k (hk : k < ds.length), j ≤ k → k < e → pRole s.store ds[k] = 4) →
      SpecR (σ := σ) (Pre (ctxH C H) s (lsParamsP.zip [cellA C ob, BitVec.ofNat 64 j, BitVec.ofNat 64 e]))
        (tpsBody C) s (pure (rangeTp ds j e)) (PostTP (ctxH C H)) := by
  intro j
  induction h : e - j generalizing j with
  | zero =>
    intro H s hp hr hje _
    refine specR_prologue (postTP_locals _)
      (Knot.params_none _ [pdQ, pdL, pdX, pdT, pdY, pdZ] lsParamsP _ (by decide) (by decide)) ?_
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, lsParamsP, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL,
      nd_lt_iff j e (by omega) (by omega)] <;> omega) (fun h => absurd rfl h) (fun _ => ?_)
    rw [rangeTp_nil ds j e (by omega)]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ n ih =>
    intro H s hp hr hje hall
    have hjl : j < ds.length := by omega
    refine specR_prologue (postTP_locals _)
      (Knot.params_none _ [pdQ, pdL, pdX, pdT, pdY, pdZ] lsParamsP _ (by decide) (by decide)) ?_
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, lsParamsP, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL,
      nd_lt_iff j e (by omega) (by omega)] <;> omega) (fun _ => ?_) (fun h => absurd h (by decide))
    have h4 := hall j hjl le_rfl (by omega)
    obtain ⟨o, hslot, hrec⟩ := hr j hjl
    obtain ⟨-, cv, v, ol, hd, -, g2, g3, g4, -⟩ := recRd_opq s.store hrec (by rw [h4]; decide)
    obtain ⟨cv', v', hd', hl1⟩ := pRole4_lps s.store ds[j] h4
    rw [hd] at hd'; cases hd'
    obtain ⟨n0, hn0⟩ := List.length_eq_one_iff.mp hl1
    have hb1 : H[ol + 1]? = some (Enc.idxW n0) := by
      have := g4.2 0 (by simp [hn0]); simpa [hn0] using this
    refine UD.specR_heapLoadI' (C := ctxH C H) pdQ _ (ob + 1 + j) _ hslot (by decide)
      (by simp +decide [sev, Env.get, lsParamsP, ctxEnv, slotE]; exact cellA_idx C ob j) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) pdL _ (o + 2) _ g2 (by decide)
      (by simp +decide [sev, Env.get]; exact cellA_add_ofNat C o 2) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) pdX _ (ol + 1) _ hb1 (by decide)
      (by simp +decide [sev, Env.get]; exact cellA_add8 C ol) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) pdT _ (o + 3) _ g3 (by decide)
      (by simp +decide [sev, Env.get]; exact cellA_add_ofNat C o 3) ?_
    rw [rangeTp_cons ds j e (by omega) hjl]
    refine specR_callPure (C := ctxH C H) pdY fTps lsParamsP [vv pdB, .op .add [vv pdJ, .const 1], vv pdE] (tpsBody C)
      [cellA C ob, BitVec.ofNat 64 (j + 1), BitVec.ofNat 64 e] (rangeTp ds (j + 1) e) (by decide) rfl (by decide) hc
      ⟨by simp +decide [sev, Env.get, lsParamsP, ctxEnv] <;> rfl, by simp +decide [sev, Env.get, lsParamsP, ctxEnv]; exact word_add1_eq j,
        by simp +decide [sev, Env.get, lsParamsP, ctxEnv] <;> rfl, trivial⟩
      (PostTP (ctxH C H)) (fun L w _ H' => TPList C.HB H' w L)
      (fun L w s' st ⟨H', hp', hl', hsr⟩ => ⟨H', hp', hl', hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu lsParamsP _ rfl hlk)
        (ih (j + 1) (by omega) H s hp hr (by omega) (fun k hk h1 h2 => hall k hk (by omega) h2)))
      (fun wL H1 hp1 hl1' => ?_)
    refine specR_alloc3I (ctxOK_H hok H1) pdZ (vv pdX) (vv pdT) (vv pdY) (Enc.idxW n0) (Enc.idxW cv.type) wL (by decide)
      (fun _ => by simp +decide [sev, Env.get]) (fun _ => by simp +decide [sev, Env.get])
      (fun _ => by simp +decide [sev, Env.get]) (fun H2 ws hp2 hws => ?_)
    obtain ⟨k0, k1, k2⟩ := img3_get H2 ws (Enc.idxW n0) (Enc.idxW cv.type) wL hws
    have q2 := (hp2 : H1 <+: H2).trans (img3_prefix H2 ws (Enc.idxW n0) (Enc.idxW cv.type) wL hws)
    have htj : tpOf ds[j] = (n0, cv.type) := by rw [hd]; simp [tpOf, hn0]
    rw [htj]
    exact specR_returnI _ (cellA C H2.length) (by simp [sev, Env.get_cons]; rfl) (fun t ht =>
      ⟨_, hp1.trans q2, ⟨H2.length, wL, rfl, k0, k1, k2, tpList_mono q2 _ wL hl1'⟩, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Decl
