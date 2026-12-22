import ConPanqueque.T.Quot.Form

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

section
variable {σ : Type}

set_option maxHeartbeats 4000000 in
/-- **`quotAt` and the install at a slot that is not a recursor.** -/
theorem restNR_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode)
    (C : Ctx) (hok : CtxOK C) (hc : QCodes mode C)
    (hpl : C.saved = none) (hg : TblGate C.fe) (hF : FlagsOK C.fe) (hL : LitsPinned C.fe C.pins)
    (hf : ConPanqueque.Front.FrontOK C) (hA : denoteN C.St.ns default = some .anonymous)
    (k : ConLeche.QuotKind) (j : Nat) (f : Bool) (hkj : QKJ k j) (hff : f = true → QKF k j)
    (cv : IConstantVal) (q : Nat) (hrc : RecCVQ C q cv) (ol : Nat) (hb : BlkAt C.H ol (cv.levelParams.map Enc.idxW))
    (T : IFEnv → AM IFEnv) (hT : ∀ fe s', s'.pins = C.pins → T fe s' = .ok (fe, s'))
    (Gt : IFEnv → AM Unit) (hGt : ∀ fe s', s'.pins = C.pins → Gt fe s' = .ok ((), s'))
    (H4 : List (BitVec 64)) (hp04 : C.H <+: H4) (s3 : AState) (Γ' : Env) (hB' : Base C q Γ')
    (hRL : Γ'.get kqRL = some (cellA C ol)) :
    SpecR (σ := σ) (Inv (ctxH C H4) s3 Γ' [] (ctxLocals ++ kqLocals))
      (restNR C j f) s3 (do let ci ← (quotPinOf f k >>= fun p => p.atLps cv.levelParams); let fe₂ ← installBasisDecl C.fe ci; Gt fe₂; flushCaches; T fe₂)
      (PostStep C) := by
  have hj5 : j < 5 := by rcases hkj with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  have hslot : k.slot = j := by rcases hkj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  obtain ⟨-, ks, -, -, -, -, hlen, hkl, hks, htyD⟩ := hrc
  have hD : ∀ x ∈ kqLocals, x ∈ ctxLocals ++ kqLocals := fun x hx => List.mem_append_right _ hx
  have G : GenEnv C (ctxLocals ++ kqLocals) 12 :=
    ⟨hok, hf, hA, hc.e, hD _ (by simp [kqLocals]), hD _ (by simp [kqLocals]),
      fun c hc' j hj => hD _ (List.mem_append_right _ (gv_mem_genLocals hc' hj))⟩
  have hq : ∀ x ∈ [qN, qL, qT, qU, qX, qW], x ∈ ctxLocals ++ kqLocals := fun x hx => hD x (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [kqLocals])
  unfold restNR
  simp only [bind_assoc]
  have hkj5 : QKJ5 k j := by
    rcases hkj with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  refine slot_spec ra G k j f hkj5 hff H4 _ Γ' [] s3
    (fun p2 s4 Γ2 H5 hp5 ag2 hP2 hX2 hst4ok ⟨xP2, hxP2⟩ _ hmkq => ?_)
  have hB7 : Base C q Γ2 := ⟨(keep_of ag2 (by decide) (by decide)).trans hB'.1,
    (keep_of ag2 (by decide) (by decide)).trans hB'.2⟩
  have hRL7 : Γ2.get kqRL = some (cellA C ol) := (keep_of ag2 (by decide) (by decide)).trans hRL
  obtain ⟨hPN2, ⟨op2, hPL2, hPb2⟩, hPT2⟩ := hP2
  have hp45 : H4 <+: H5 := hp5
  have hp05 : C.H <+: H5 := hp04.trans hp45
  obtain ⟨-, hlpP4, htyP4⟩ := ConRon.Bridge.denoteCV_inv hxP2
  obtain ⟨mk, hmk, hp2mk, hat, hkind⟩ := hmkq hkj
  rw [hat]
  unfold IConstantVal.atLps
  simp only [bind_assoc, pure_bind]
  refine specR_fact (fun t ht => ht.sr.floor) (fun hfl4 => ?_)
  have hlpd4 : Frontend.denoteNList s4.store.ns cv.levelParams = some ks :=
    denoteNList_of_get _ _ hkl (fun j hj => denoteN_ext (hks j hj) hfl4)
  refine specR_callNIH (C := ctxH C H5) kqUs fParamLevels plParams [vv kqRL] (plBody C) [cellA C ol] (by decide) rfl
    (hD _ (by simp [kqLocals])) hc.pl ⟨by simp only [sev, sev_vv, hRL7], trivial⟩
    (fun a w s' st => paramLevels cv.levelParams s4 = .ok (a, s') ∧ PostLsH (ctxH C H5) a w s' st)
    (fun a w s' H' => paramLevels cv.levelParams s4 = .ok (a, s') ∧ w = Enc.idxW a)
    (fun a w s' st ⟨hr, H', hp', hw, hsr⟩ => ⟨H', hp', ⟨hr, hw⟩, hsr⟩)
    (fun u hu _ hlk => specR_run (fun w hw => by
      subst hw
      exact pl_spec ra C hok hc.pl hc.pf hc.ilp1 hc.e.ls cv.levelParams ol (by omega) H5 s4 (blkAt_mono hb hp05) _
        (pre_of_lookups hu plParams _ rfl hlk)))
    (fun us2 wu s5 H6 hp6 ⟨hr6, hwu⟩ => ?_)
  subst hwu
  have hp56 : H5 <+: H6 := hp6
  have hp06 : C.H <+: H6 := hp05.trans hp56
  obtain ⟨hs56, hus2⟩ := ConRon.Bridge.paramLevels_run hst4ok hlpd4 hr6
  have hlpP5 := denoteNList_ext hs56.ext.lss.ls.ns _ _ hlpP4
  have htyP5 := denote_ext htyP4 hs56.ext
  have hg6 : ∀ x, (x = qN ∨ x = qL ∨ x = qT) → Env.get ((kqUs, Enc.idxW us2) :: Γ2) x = Γ2.get x := fun x hx => by
    rw [Env.get_cons, ite_eq_right_iff.mpr (fun e => absurd e (by rcases hx with rfl | rfl | rfl <;> decide))]
  refine specR_fact (fun t ht => (⟨ht.sr.cok.rn, ht.sr.cok.rl, ht.sr.cok.rls⟩ : ConRon.Bridge.ReadOK s5))
    (fun hrd5 => ?_)
  refine specR_callNIH (C := ctxH C H6) kqTy fInstLPF ilpParams
    [.const (BitVec.ofNat 64 coreWalkFuel), vv qT, vv qL, vv kqUs] (ilpfBody C)
    [BitVec.ofNat 64 coreWalkFuel, Enc.idxW p2.toConstantVal.type, cellA C op2, Enc.idxW us2] (by decide) rfl
    (hD _ (by simp [kqLocals])) hc.ilpf
    ⟨rfl, by simp only [sev, sev_vv, hg6 qT (by simp)]; exact hPT2,
      by simp only [sev, sev_vv, hg6 qL (by simp)]; exact hPL2,
      by simp only [sev, sev_vv, Env.get_cons, ite_true], trivial⟩
    (fun a w s' st => instLPFast coreWalkFuel p2.toConstantVal.levelParams us2 p2.toConstantVal.type s5 =
      .ok (a, s') ∧ PostILP (ctxH C H6) a w s' st)
    (fun a w s' _ => instLPFast coreWalkFuel p2.toConstantVal.levelParams us2 p2.toConstantVal.type s5 =
      .ok (a, s') ∧ w = Enc.idxW a)
    (fun a w s' st ⟨hr, H'', hp, hw, hsr⟩ => ⟨H'', hp, ⟨hr, hw⟩, hsr⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu ilpParams _ rfl hlk)
      (ilpf_spec ra C hok hc.ilp coreWalkFuel CV.coreWalkFuel_lt op2 p2.toConstantVal.levelParams _ us2 _ H6 s5
        p2.toConstantVal.type hlpP5 hus2 (sr_stateOK hu) hu.cok.rn hu.cok.rl hu.cok.rls (by rw [htyP5]; rfl)
        (blkAt_mono hPb2 hp56))))
    (fun ty2 wt s6 H7 hp7 ⟨hr7, hwt⟩ => ?_)
  subst hwt
  obtain ⟨hs67, hty2⟩ := ConRon.Bridge.instLPFast_run hs56.ok hrd5 hlpP5 hus2 htyP5 hr7
  have hp67 : H6 <+: H7 := hp7
  have hp07 : C.H <+: H7 := hp06.trans hp67
  have hok7 := ctxOK_H hok H7
  have hN7 : Env.get ((kqTy, Enc.idxW ty2) :: (kqUs, Enc.idxW us2) :: Γ2) qN = some (Enc.idxW p2.toConstantVal.name) := by
    simp +decide only [Env.get_cons, ite_false]; exact hPN2
  refine specR_alloc3I (C := ctxH C H7) hok7 kqR (vv qN) (vv kqRL) (vv kqTy) (Enc.idxW p2.toConstantVal.name)
    (cellA C ol) (Enc.idxW ty2) (hD _ (by simp [kqLocals]))
    (fun v => by simp +decide only [sev, sev_vv, Env.get_cons, ite_false]; exact hPN2)
    (fun v => by simp +decide only [sev, sev_vv, Env.get_cons, ite_false]; exact hRL7)
    (fun v => by simp +decide only [sev, sev_vv, Env.get_cons, ite_false, ite_true])
    (fun H8 ws hp8 hws => ?_)
  obtain ⟨g0, g1, g2⟩ := img3_get H8 ws (Enc.idxW p2.toConstantVal.name) (cellA C ol) (Enc.idxW ty2) hws
  have hp8' : H7 <+: _ := hp8.trans (img3_prefix H8 ws (Enc.idxW p2.toConstantVal.name) (cellA C ol) (Enc.idxW ty2) hws)
  generalize hHr : (((H8 ++ ws).set H8.length (Enc.idxW p2.toConstantVal.name)).set (H8.length + 1) (cellA C ol)).set
    (H8.length + 2) (Enc.idxW ty2) = Hr at g0 g1 g2 hp8' ⊢
  have hokr := ctxOK_H hok Hr
  have hp0r : C.H <+: Hr := hp07.trans hp8'
  show SpecR (Inv (ctxH C Hr) _ _ _ _) (envFindP (ctxH C Hr) kqF (vv qN) _) _ _ _
  refine specR_envFindI hokr hc.d.k.g hc.d.k.p kqF (vv qN) p2.toConstantVal.name (hD _ (by simp [kqLocals]))
    (by simp +decide only [sev, sev_vv, Env.get_cons, ite_false]; exact hPN2)
    (by simp +decide only [Env.get_cons, ite_false]; exact hB7.2) ?_
  have hrel := find_rel hokr p2.toConstantVal.name
  revert hrel
  rcases hfn : (ctxH C Hr).fe.find? p2.toConstantVal.name with _ | ci0
  swap
  · intro ⟨o', hm, hci⟩
    rw [hm]
    refine specR_atEntry fun t ht => ?_
    have hoE : o' < C.EN := Nat.lt_of_lt_of_le (cie_lt hci) ht.sr.env.1.len
    exact specR_guardNZ kqF (optWG id (some (ecell (ctxH C Hr) o'))) (by simp only [Env.get_cons, ite_true])
      (fun h => absurd h (show ecell (ctxH C Hr) o' + 1 ≠ 0 from ecell_succ_ne hokr hoE))
  intro hrel
  simp only at hrel
  rw [hrel]
  refine specR_guardNZ kqF (optWG id none) (by simp only [Env.get_cons, ite_true]) (fun _ => ?_)
  have hname : ∀ v, (mk v).name = v.name := fun v => by
    have := hmk v
    cases hmk' : mk v <;> rw [hmk'] at this <;> simp [IConstantInfo.name, IConstantInfo.toConstantVal] at this ⊢ <;>
      rw [this]
  have hnew : C.fe.find? (mk ⟨p2.toConstantVal.name, cv.levelParams, ty2⟩).name = none := by
    rw [hname]; exact hfn
  simp only [installBasisDecl, hnew, Option.isNone_none, ↓reduceIte, pure_bind]
  refine specR_fact (fun t ht => ht.sr.floor) (fun hfl6 => ?_)
  have hden : NewDen (mk ⟨p2.toConstantVal.name, cv.levelParams, ty2⟩) s6.store := by
    refine ⟨fun n hn' => ?_, ?_, ?_, fun cv' v' h' e => ?_, fun cv' caps e => ?_⟩
    · rw [hmk] at hn'
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn'
      exact Option.isSome_iff_exists.mpr ⟨_, denoteN_ext (hks j hj) hfl6⟩
    · rw [hmk]; show (denoteE s6.store ty2).isSome = true; rw [hty2]; rfl
    · rw [hmk]; show cv.levelParams.length + 1 < 2 ^ 60; omega
    · rcases hkind with ⟨-, -, rfl⟩ | ⟨-, -, t, rfl⟩ | ⟨-, -, rfl⟩ <;> cases e
    · rcases hkind with ⟨-, -, rfl⟩ | ⟨-, -, t, rfl⟩ | ⟨-, -, rfl⟩ <;> cases e
      show 0 + 0 < 2 ^ 63; decide
  have hblk : BlkAt Hr ol (cv.levelParams.map Enc.idxW) := blkAt_mono hb hp0r
  rcases hkind with ⟨-, rfl, rfl⟩ | ⟨-, rfl, t, rfl⟩ | ⟨-, rfl, rfl⟩
  · -- the type former: an empty name block, then the record
    show SpecR _ (envAllocP (ctxH C Hr) kqE (.const 8) _) _ _ _
    refine specR_envAllocI kqE (.const 8) 1 (by decide) (hD _ (by simp [kqLocals])) (fun v => rfl)
      (fun ws1 hws1 hroom1 => ?_)
    have hj1 : C.EH.length < (C.EH ++ ws1).length := by simp; omega
    refine specR_envStoreI (C := ctxE (ctxH C Hr) (C.EH ++ ws1)) (ctxOK_E hokr (List.prefix_append _ _)) (vv kqE)
      (.const 0) C.EH.length hj1 0 (by simp only [sev, sev_vv, Env.get_cons, ite_true]; rfl) rfl ?_
    have hz : ((C.EH ++ ws1).set C.EH.length 0)[C.EH.length]? = some 0 := List.getElem?_set_self hj1
    show SpecR (Inv (ctxE (ctxH C Hr) ((C.EH ++ ws1).set C.EH.length 0)) _ _ _ _) _ _ _ _
    refine instQcall_spec mode C hok hc hpl hg hF hL Hr _ hp0r (prefix_set_ge (List.prefix_append _ _) _ (le_refl _) _)
      s6 _ (.indInfo ⟨p2.toConstantVal.name, cv.levelParams, ty2⟩ capsQ) H8.length ol g0 g1 g2 hblk
      (by show cv.levelParams.length < 2 ^ 60; omega)
      [.const 3, vv kqR, .const 0, vv kqE, .const 0, .const 0, vv kqE, .const 0] 3 0 (ecell C C.EH.length)
      0 0 (ecell C C.EH.length) 0
      ⟨rfl, by simp +decide only [sev, sev_vv, Env.get_cons, ite_true, ite_false]; rfl, rfl,
        by simp only [sev, sev_vv, Env.get_cons, ite_true]; rfl, rfl, rfl,
        by simp only [sev, sev_vv, Env.get_cons, ite_true]; rfl, rfl, trivial⟩
      (fun EH ox b hpE hlay => ?_) hnew hden (fun _ _ _ _ _ e => by cases e) T hT Gt hGt
    obtain ⟨h1, h2, h3, hw, hbl⟩ := hlay
    have hz' : EH[C.EH.length]? = some 0 := get_prefix hz hpE
    refine ⟨⟨h1, ⟨ecell C b, h2, b, rfl, hbl⟩, h3⟩, hw 0 (by simp), by simpa [boolW, capsQ] using hw 4 (by simp),
      ⟨_, hw 5 (by simp), C.EH.length, rfl, by simpa [capsQ] using hz', fun i hi => by simp [capsQ] at hi⟩,
      ⟨by simpa [capsQ] using hw 6 (by simp), by decide⟩, ⟨by simpa [capsQ] using hw 7 (by simp), by decide⟩,
      ⟨_, hw 8 (by simp), C.EH.length, rfl, by simpa [capsQ] using hz', fun i hi => by simp [capsQ] at hi⟩,
      by simpa [boolW, capsQ] using hw 9 (by simp)⟩
  · -- the constructor
    have hx2 : Γ2.get qX = some (Enc.idxW t) := hX2.1 _ 2 1 t hp2mk
    show SpecR (Inv (ctxE (ctxH C Hr) C.EH) _ _ _ _) _ _ _ _
    refine instQcall_spec mode C hok hc hpl hg hF hL Hr C.EH hp0r (List.prefix_refl _)
      s6 _ (.ctorInfo ⟨p2.toConstantVal.name, cv.levelParams, ty2⟩ 2 1 t) H8.length ol g0 g1 g2 hblk
      (by show cv.levelParams.length < 2 ^ 60; omega)
      [.const 4, vv kqR, .const 2, .const 1, vv qX, .const 0, .const 0, .const 0] 4 2 1 (Enc.idxW t) 0 0 0
      ⟨rfl, by simp +decide only [sev, sev_vv, Env.get_cons, ite_true, ite_false]; rfl, rfl, rfl,
        by simp +decide only [sev, sev_vv, Env.get_cons, ite_true, ite_false]; exact hx2, rfl, rfl, rfl, trivial⟩
      (fun EH ox b hpE hlay => ?_) hnew hden (fun _ _ _ _ _ e => by cases e) T hT Gt hGt
    obtain ⟨h1, h2, h3, hw, hbl⟩ := hlay
    exact ⟨⟨h1, ⟨ecell C b, h2, b, rfl, hbl⟩, h3⟩, hw 0 (by simp), ⟨hw 4 (by simp), by decide⟩,
      ⟨hw 5 (by simp), by decide⟩, hw 6 (by simp)⟩
  · -- the soundness axiom
    show SpecR (Inv (ctxE (ctxH C Hr) C.EH) _ _ _ _) _ _ _ _
    refine instQcall_spec mode C hok hc hpl hg hF hL Hr C.EH hp0r (List.prefix_refl _)
      s6 _ (.axiomInfo ⟨p2.toConstantVal.name, cv.levelParams, ty2⟩) H8.length ol g0 g1 g2 hblk
      (by show cv.levelParams.length < 2 ^ 60; omega)
      [.const 0, vv kqR, .const 0, .const 0, .const 0, .const 0, .const 0, .const 0] 0 0 0 0 0 0 0
      ⟨rfl, by simp +decide only [sev, sev_vv, Env.get_cons, ite_true, ite_false]; rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, trivial⟩
      (fun EH ox b hpE hlay => ?_) hnew hden (fun _ _ _ _ _ e => by cases e) T hT Gt hGt
    obtain ⟨h1, h2, h3, hw, hbl⟩ := hlay
    exact ⟨⟨h1, ⟨ecell C b, h2, b, rfl, hbl⟩, h3⟩, hw 0 (by simp)⟩

set_option maxHeartbeats 4000000 in
/-- **The slots a record needs stored** (`quotPredsOk`), else a hang. -/
theorem preds_spec {mode : ConLeche.CheckMode} {C : Ctx} (hok : CtxOK C) (hc : QCodes mode C)
    (k : ConLeche.QuotKind) (j : Nat) (hkj : QKJ5 k j) (q : Nat) (H4 : List (BitVec 64)) (rest : ProgHOL 64)
    (s3 : AState) (Γ4 : Env) (hB4 : Base C q Γ4) {β : Type} {K : Bool → AM β}
    {R : β → BitVec 64 → AState → PState σ → Prop}
    (hrest : ∀ Γ' : Env, Base C q Γ' → Γ'.get kqRL = Γ4.get kqRL → SpecR (Inv (ctxH C H4) s3 Γ' [] (ctxLocals ++ kqLocals)) rest s3 (K true) R) :
    SpecR (Inv (ctxH C H4) s3 Γ4 [] (ctxLocals ++ kqLocals)) (predsP C j rest) s3 (quotPredsOk C.fe k >>= K) R := by
  have hD : ∀ x ∈ kqLocals, x ∈ ctxLocals ++ kqLocals := memKq
  have hok4 := ctxOK_H hok H4
  refine specR_atEntry fun t5 ht5 => ?_
  refine specR_runBind (quotPredsOk_run' hok4 ht5.sr.pins k) ?_
  rcases hkj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · show SpecR _ (predGuard (ctxH C H4) PIN_EQ _) _ _ _
    refine specR_predGuardI hok4 hc.d.k.g hc.d.k.p PIN_EQ (by decide) (hD _ (by simp [kqLocals])) hB4.2
      (fun w w' hfind => ?_)
    have e : predB (ctxH C H4) .type = true := hfind
    rw [e]
    refine hrest _ (base_cons (base_cons hB4 (by decide) (by decide) _) (by decide) (by decide) _)
      (by simp +decide only [Env.get_cons, ite_true, ite_false])
  · show SpecR _ (predGuard (ctxH C H4) PIN_QUOT _) _ _ _
    refine specR_predGuardI hok4 hc.d.k.g hc.d.k.p PIN_QUOT (by decide) (hD _ (by simp [kqLocals])) hB4.2
      (fun w w' hfind => ?_)
    have e : predB (ctxH C H4) .ctor = true := hfind
    rw [e]
    refine hrest _ (base_cons (base_cons hB4 (by decide) (by decide) _) (by decide) (by decide) _)
      (by simp +decide only [Env.get_cons, ite_true, ite_false])
  · show SpecR _ (predGuard (ctxH C H4) PIN_EQ (predGuard (ctxH C H4) PIN_QUOT (predGuard (ctxH C H4) PIN_QUOT_MK _)))
      _ _ _
    refine specR_predGuardI hok4 hc.d.k.g hc.d.k.p PIN_EQ (by decide) (hD _ (by simp [kqLocals])) hB4.2
      (fun w w' h1 => ?_)
    refine specR_predGuardI hok4 hc.d.k.g hc.d.k.p PIN_QUOT (by decide) (hD _ (by simp [kqLocals]))
      (by simp +decide only [Env.get_cons, ite_false]; exact hB4.2) (fun w2 w2' h2 => ?_)
    refine specR_predGuardI hok4 hc.d.k.g hc.d.k.p PIN_QUOT_MK (by decide) (hD _ (by simp [kqLocals]))
      (by simp +decide only [Env.get_cons, ite_false]; exact hB4.2) (fun w3 w3' h3 => ?_)
    have e : predB (ctxH C H4) .sound = true := by
      show ((_ && _) && _) = true; simp only [Bool.and_eq_true]; exact ⟨⟨h1, h2⟩, h3⟩
    rw [e]
    refine hrest _ (base_cons (base_cons (base_cons (base_cons (base_cons (base_cons hB4 (by decide) (by decide) _)
      (by decide) (by decide) _) (by decide) (by decide) _) (by decide) (by decide) _) (by decide) (by decide) _)
      (by decide) (by decide) _)
      (by simp +decide only [Env.get_cons, ite_true, ite_false])
  · show SpecR _ (predGuard (ctxH C H4) PIN_EQ (predGuard (ctxH C H4) PIN_QUOT (predGuard (ctxH C H4) PIN_QUOT_MK _)))
      _ _ _
    refine specR_predGuardI hok4 hc.d.k.g hc.d.k.p PIN_EQ (by decide) (hD _ (by simp [kqLocals])) hB4.2
      (fun w w' h1 => ?_)
    refine specR_predGuardI hok4 hc.d.k.g hc.d.k.p PIN_QUOT (by decide) (hD _ (by simp [kqLocals]))
      (by simp +decide only [Env.get_cons, ite_false]; exact hB4.2) (fun w2 w2' h2 => ?_)
    refine specR_predGuardI hok4 hc.d.k.g hc.d.k.p PIN_QUOT_MK (by decide) (hD _ (by simp [kqLocals]))
      (by simp +decide only [Env.get_cons, ite_false]; exact hB4.2) (fun w3 w3' h3 => ?_)
    have e : predB (ctxH C H4) .lift = true := by
      show ((_ && _) && _) = true; simp only [Bool.and_eq_true]; exact ⟨⟨h1, h2⟩, h3⟩
    rw [e]
    refine hrest _ (base_cons (base_cons (base_cons (base_cons (base_cons (base_cons hB4 (by decide) (by decide) _)
      (by decide) (by decide) _) (by decide) (by decide) _) (by decide) (by decide) _) (by decide) (by decide) _)
      (by decide) (by decide) _)
      (by simp +decide only [Env.get_cons, ite_true, ite_false])
  · show SpecR _ (predGuard (ctxH C H4) PIN_QUOT (predGuard (ctxH C H4) PIN_QUOT_MK _)) _ _ _
    refine specR_predGuardI hok4 hc.d.k.g hc.d.k.p PIN_QUOT (by decide) (hD _ (by simp [kqLocals])) hB4.2
      (fun w w' h2 => ?_)
    refine specR_predGuardI hok4 hc.d.k.g hc.d.k.p PIN_QUOT_MK (by decide) (hD _ (by simp [kqLocals]))
      (by simp +decide only [Env.get_cons, ite_false]; exact hB4.2) (fun w3 w3' h3 => ?_)
    have e : predB (ctxH C H4) .ind = true := by
      show (_ && _) = true; simp only [Bool.and_eq_true]; exact ⟨h2, h3⟩
    rw [e]
    refine hrest _ (base_cons (base_cons (base_cons (base_cons hB4 (by decide) (by decide) _)
      (by decide) (by decide) _) (by decide) (by decide) _) (by decide) (by decide) _)
      (by simp +decide only [Env.get_cons, ite_true, ite_false])

/-- The twin's `checkQuotRecord` past `quotFormOk`. -/
def formCont (fe : IFEnv) (k : ConLeche.QuotKind) (cv : IConstantVal) (b : Bool) : AM IFEnv := do
  unless b do
    fail (.invalid "Quot.sound's equation is at another universe than the stored Quot's type")
  installBasisDecl fe (← quotAt k cv)

/-- The twin's `checkQuotRecord` past `quotPredsOk`. -/
def predCont (fe : IFEnv) (k : ConLeche.QuotKind) (cv : IConstantVal) (b : Bool) : AM IFEnv := do
  unless b do
    fail (.invalid "quotient declaration before what it needs")
  formCont fe k cv (← quotFormOk fe k cv)

/-- The twin's `checkQuotRecord` past `quotPinHit`. -/
def hitCont (fe : IFEnv) (k : ConLeche.QuotKind) (cv : IConstantVal) (b : Bool) : AM IFEnv := do
  unless b do
    fail (match k with
      | .sound => .notImplemented "quotient soundness axiom mismatch"
      | _ => .invalid "quotient declaration mismatch")
  predCont fe k cv (← quotPredsOk fe k)

theorem checkQuotRecord_eq (fe : IFEnv) (k : ConLeche.QuotKind) (cv : IConstantVal) :
    checkQuotRecord fe k cv = (quotLifted k cv >>= fun b => quotPinOf b k >>= fun p => quotPinHitAt p cv >>=
      hitCont fe k cv) := by
  unfold checkQuotRecord quotPinHit
  simp only [bind_assoc]
  refine bind_congr fun b => bind_congr fun p => bind_congr fun c => ?_
  cases c
  · cases k <;> rfl
  · simp [hitCont, predCont, formCont]

theorem quotLifted_eq {k : ConLeche.QuotKind} {j : Nat} (h : QKF k j) (cv : IConstantVal) :
    quotLifted k cv = (quotPinOf true k >>= fun p => quotPinHitAt p cv) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem quotAt_eq (k : ConLeche.QuotKind) (cv : IConstantVal) :
    quotAt k cv = (quotLifted k cv >>= fun b => quotPinOf b k >>= fun p => p.atLps cv.levelParams) := by
  unfold quotAt; rfl

set_option maxHeartbeats 1000000 in
/-- **`quotAt` and the install at a slot that is not a recursor**, at a record matched in form `f`. -/
theorem restP_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode)
    (C : Ctx) (hok : CtxOK C) (hc : QCodes mode C)
    (hpl : C.saved = none) (hg : TblGate C.fe) (hF : FlagsOK C.fe) (hL : LitsPinned C.fe C.pins)
    (hf : ConPanqueque.Front.FrontOK C) (hA : denoteN C.St.ns default = some .anonymous)
    (k : ConLeche.QuotKind) (j : Nat) (f : Bool) (hkj : QKJ k j) (hff : f = true → QKF k j)
    (cv : IConstantVal) (q : Nat) (hrc : RecCVQ C q cv) (ol : Nat) (hb : BlkAt C.H ol (cv.levelParams.map Enc.idxW))
    (T : IFEnv → AM IFEnv) (hT : ∀ fe s', s'.pins = C.pins → T fe s' = .ok (fe, s'))
    (Gt : IFEnv → AM Unit) (hGt : ∀ fe s', s'.pins = C.pins → Gt fe s' = .ok ((), s'))
    (H4 : List (BitVec 64)) (hp04 : C.H <+: H4) (s3 : AState) (Γ' : Env) (hB' : Base C q Γ')
    (hRL : Γ'.get kqRL = some (cellA C ol)) :
    SpecR (σ := σ) (Inv (ctxH C H4) s3 Γ' [] (ctxLocals ++ kqLocals))
      (restP C j f) s3 (do let ci ← quotAt k cv; let fe₂ ← installBasisDecl C.fe ci; Gt fe₂; flushCaches; T fe₂)
      (PostStep C) := by
  have two : QKF k j → SpecR (σ := σ) (Inv (ctxH C H4) s3 Γ' [] (ctxLocals ++ kqLocals))
      (pinHitP C j true (wantP f (restNR C j f))) s3
      (do let ci ← quotAt k cv; let fe₂ ← installBasisDecl C.fe ci; Gt fe₂; flushCaches; T fe₂) (PostStep C) := by
    intro h2
    obtain ⟨ol2, ks, hn, hl, ht, hb2, hlen, hkl, hks, -⟩ := id hrc
    rw [quotAt_eq, quotLifted_eq h2]
    simp only [bind_assoc]
    refine pinHit_spec ra hok hc (genEnv_kq' hok hf hA hc.e) k j true
      (by rcases h2 with h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h))) (fun _ => h2) cv q ol2 ks hn hl ht hb2
      hlen hkl hks H4 hp04 _ Γ' [] s3 hB' (fun b s4 Γ5 H5 hp5 hB5 hRL5 hLf => ?_)
    refine want_spec f b hLf (fun e => ?_)
    subst e
    have := restNR_spec (σ := σ) ra mode C hok hc hpl hg hF hL hf hA k j b hkj hff cv q hrc ol2 hb2 T hT Gt hGt H5 hp5 s4 Γ5
      hB5 hRL5
    simpa only [bind_assoc] using this
  rcases hkj with h | ⟨rfl, rfl⟩ | h
  · obtain ⟨rfl, rfl⟩ := h; exact two (Or.inl ⟨rfl, rfl⟩)
  · have := restNR_spec (σ := σ) ra mode C hok hc hpl hg hF hL hf hA .ctor 1 false (Or.inr (Or.inl ⟨rfl, rfl⟩))
      (fun h => by cases h) cv q hrc ol hb T hT Gt hGt H4 hp04 s3 Γ' hB' hRL
    have hl : quotLifted .ctor cv = pure false := rfl
    rw [quotAt_eq, hl]
    show SpecR _ (restNR C 1 false) _ _ _
    simp only [bind_assoc, pure_bind] at this ⊢
    exact this
  · obtain ⟨rfl, rfl⟩ := h; exact two (Or.inr ⟨rfl, rfl⟩)

set_option maxHeartbeats 4000000 in
/-- **The record at slot `j`, past `quotLifted`'s answer `f`.** -/
theorem main_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode)
    (C : Ctx) (hok : CtxOK C) (hc : QCodes mode C)
    (hf : ConPanqueque.Front.FrontOK C) (hA : denoteN C.St.ns default = some .anonymous)
    (k : ConLeche.QuotKind) (j : Nat) (f : Bool) (hkj : QKJ5 k j) (hff : f = true → QKF k j)
    (cv : IConstantVal) (q : Nat) (hrc : RecCVQ C q cv) (N : IFEnv → AM IFEnv)
    (hrestS : ∀ (ol : Nat) (H4 : List (BitVec 64)) (s3 : AState) (Γ' : Env),
      BlkAt C.H ol (cv.levelParams.map Enc.idxW) → C.H <+: H4 → Base C q Γ' → Γ'.get kqRL = some (cellA C ol) →
      SpecR (σ := σ) (Inv (ctxH C H4) s3 Γ' [] (ctxLocals ++ kqLocals)) (restP C j f) s3
        (quotAt k cv >>= fun ci => installBasisDecl C.fe ci >>= N) (PostStep C))
    (H0 : List (BitVec 64)) (hH0 : C.H <+: H0) (s : AState) (Γ : Env) (hB : Base C q Γ) :
    SpecR (σ := σ) (Inv (ctxH C H0) s Γ [] (ctxLocals ++ kqLocals)) (mainP C j f) s
      (quotPinOf f k >>= fun p => quotPinHitAt p cv >>= fun b => hitCont C.fe k cv b >>= N) (PostStep C) := by
  obtain ⟨ol, ks, hn, hl, ht, hb, hlen, hkl, hks, -⟩ := id hrc
  have G := genEnv_kq' hok hf hA hc.e
  unfold mainP
  refine pinHit_spec ra hok hc G k j f hkj hff cv q ol ks hn hl ht hb hlen hkl hks H0 hH0 _ Γ [] s hB
    (fun b s1 Γ1 H1 hp1 hB1 hRL1 hLf1 => ?_)
  refine want_spec true b hLf1 (fun e => ?_)
  subst e
  have e1 : (hitCont C.fe k cv true >>= N) = (quotPredsOk C.fe k >>= fun b => predCont C.fe k cv b >>= N) := by
    simp [hitCont]
  rw [e1]
  refine preds_spec hok hc k j hkj q H1 _ s1 Γ1 hB1 (fun Γ2 hB2 hRL2 => ?_)
  have e2 : (predCont C.fe k cv true >>= N) = (quotFormOk C.fe k cv >>= fun b => formCont C.fe k cv b >>= N) := by
    simp [predCont]
  have e3 : (formCont C.fe k cv true >>= N) = (quotAt k cv >>= fun ci => installBasisDecl C.fe ci >>= N) := by
    simp [formCont]
  rw [e2]
  have easy : (∀ r, formP C j f r = r) → quotFormOk C.fe k cv = pure true →
      SpecR (σ := σ) (Inv (ctxH C H1) s1 Γ2 [] (ctxLocals ++ kqLocals)) (formP C j f (restP C j f)) s1
        (quotFormOk C.fe k cv >>= fun b => formCont C.fe k cv b >>= N) (PostStep C) := by
    intro h1 h2
    rw [h1, h2, pure_bind, e3]
    exact hrestS ol H1 s1 Γ2 hb hp1 hB2 (hRL2.trans hRL1)
  rcases hkj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact easy (fun _ => rfl) rfl
  · exact easy (fun _ => rfl) rfl
  · have hq2 : QKF .sound 4 := Or.inr ⟨rfl, rfl⟩
    have e4 : (quotFormOk C.fe .sound cv >>= fun b => formCont C.fe .sound cv b >>= N) =
        (quotStoredLifted C.fe >>= fun a => quotPinOf true .sound >>= fun p => quotPinHitAt p cv >>= fun b =>
          formCont C.fe .sound cv (a == b) >>= N) := by
      simp only [quotFormOk, quotLifted_eq hq2, bind_assoc, pure_bind]
    rw [e4]
    show SpecR _ (storedP C (wantP f (pinHitP C 4 true (wantP f _)))) _ _ _
    refine stored_spec ra hok hc G q H1 hp1 _ Γ2 [] s1 hB2 (fun a s2 Γ3 H3 hp3 hB3 hLf3 => ?_)
    refine want_spec f a hLf3 (fun ea => ?_)
    subst ea
    refine pinHit_spec ra hok hc G .sound 4 true (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (fun _ => hq2) cv q ol ks hn hl
      ht hb hlen hkl hks H3 hp3 _ Γ3 [] s2 hB3 (fun b s3 Γ4 H4 hp4 hB4 hRL4 hLf4 => ?_)
    refine want_spec a b hLf4 (fun eb => ?_)
    subst eb
    rw [beq_self_eq_true, e3]
    exact hrestS ol H4 s3 Γ4 hb hp4 hB4 hRL4
  · exact easy (fun _ => rfl) rfl
  · exact easy (fun _ => rfl) rfl

/-- **The record at slot `j`, up to `quotAt`.** -/
theorem arm_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode)
    (C : Ctx) (hok : CtxOK C) (hc : QCodes mode C)
    (hf : ConPanqueque.Front.FrontOK C) (hA : denoteN C.St.ns default = some .anonymous)
    (k : ConLeche.QuotKind) (j : Nat) (hkj : QKJ5 k j)
    (cv : IConstantVal) (q : Nat) (hrc : RecCVQ C q cv) (N : IFEnv → AM IFEnv)
    (hrestS : ∀ (f : Bool) (ol : Nat) (H4 : List (BitVec 64)) (s3 : AState) (Γ' : Env), (f = true → QKF k j) →
      BlkAt C.H ol (cv.levelParams.map Enc.idxW) → C.H <+: H4 → Base C q Γ' → Γ'.get kqRL = some (cellA C ol) →
      SpecR (σ := σ) (Inv (ctxH C H4) s3 Γ' [] (ctxLocals ++ kqLocals)) (restP C j f) s3
        (quotAt k cv >>= fun ci => installBasisDecl C.fe ci >>= N) (PostStep C))
    (H0 : List (BitVec 64)) (hH0 : C.H <+: H0) (s : AState) (Γ : Env) (hB : Base C q Γ) :
    SpecR (σ := σ) (Inv (ctxH C H0) s Γ [] (ctxLocals ++ kqLocals)) (armP C j) s
      (checkQuotRecord C.fe k cv >>= N) (PostStep C) := by
  rw [checkQuotRecord_eq]
  have main : ∀ (f : Bool), (f = true → QKF k j) → ∀ (H1 : List (BitVec 64)) (s1 : AState) (Γ1 : Env), C.H <+: H1 →
      Base C q Γ1 → SpecR (σ := σ) (Inv (ctxH C H1) s1 Γ1 [] (ctxLocals ++ kqLocals)) (mainP C j f) s1
        (quotPinOf f k >>= fun p => quotPinHitAt p cv >>= fun b => hitCont C.fe k cv b >>= N) (PostStep C) :=
    fun f hff H1 s1 Γ1 hp1 hB1 => main_spec ra mode C hok hc hf hA k j f hkj hff cv q hrc N
      (fun ol H4 s3 Γ' h1 h2 h3 h4 => hrestS f ol H4 s3 Γ' hff h1 h2 h3 h4) H1 hp1 s1 Γ1 hB1
  have two : QKF k j → SpecR (σ := σ) (Inv (ctxH C H0) s Γ [] (ctxLocals ++ kqLocals))
      (pinHitP C j true (.ite (vv kqLf) (mainP C j true) (mainP C j false))) s
      ((quotLifted k cv >>= fun b => quotPinOf b k >>= fun p => quotPinHitAt p cv >>= hitCont C.fe k cv) >>= N)
      (PostStep C) := by
    intro h2
    obtain ⟨ol, ks, hn, hl, ht, hb, hlen, hkl, hks, -⟩ := id hrc
    rw [quotLifted_eq h2]
    simp only [bind_assoc]
    refine pinHit_spec ra hok hc (genEnv_kq' hok hf hA hc.e) k j true hkj (fun _ => h2) cv q ol ks hn hl ht hb hlen hkl
      hks H0 hH0 _ Γ [] s hB (fun b s1 Γ1 H1 hp1 hB1 hRL1 hLf1 => ?_)
    refine specR_ifI _ (boolW b) (by simp [sev_vv, hLf1]) (fun hw => ?_) (fun hw => ?_)
    · have : b = true := by cases b; exact absurd rfl hw; rfl
      subst this
      exact main true (fun _ => h2) H1 s1 Γ1 hp1 hB1
    · have : b = false := by cases b; rfl; exact absurd hw (by decide)
      subst this
      exact main false (fun h => by cases h) H1 s1 Γ1 hp1 hB1
  have one : quotLifted k cv = pure false → SpecR (σ := σ) (Inv (ctxH C H0) s Γ [] (ctxLocals ++ kqLocals))
      (mainP C j false) s
      ((quotLifted k cv >>= fun b => quotPinOf b k >>= fun p => quotPinHitAt p cv >>= hitCont C.fe k cv) >>= N)
      (PostStep C) := by
    intro h
    rw [h]
    simp only [bind_assoc, pure_bind]
    exact main false (fun h => by cases h) H0 s Γ hH0 hB
  rcases hkj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact two (Or.inl ⟨rfl, rfl⟩)
  · exact one rfl
  · exact two (Or.inr ⟨rfl, rfl⟩)
  · exact one rfl
  · exact one rfl

end

end ConPanqueque.T.Quot

namespace ConPanqueque.T.Quot

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Decl

/-- What `checkDecl` runs after the check at an axiom record: the reserved names. -/
def soundTail (cv : IConstantVal) (fe₂ : IFEnv) : AM IFEnv := do
  if ← basisNamesOk (.axiomDecl cv) then pure fe₂ else fail (← basisNamesError (.axiomDecl cv))

theorem soundTail_run {C : Ctx} (hok : CtxOK C) (cv : IConstantVal)
    (hq : cv.name = C.pins.names[PIN_QUOT_SOUND]!) (fe : IFEnv) (s : AState) (hp : s.pins = C.pins) :
    soundTail cv fe s = .ok (fe, s) := by
  simp only [soundTail, basisNamesOk, pinQuotSound, bind_assoc]
  rw [bind_run_of (pinAt_run hok hp _ (by decide))]
  simp [hq, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]

theorem checkDecl_sound {C : Ctx} (hok : CtxOK C) (mode : ConLeche.CheckMode) (pins : List INatOpPinSet)
    (cv : IConstantVal) (hq : cv.name = C.pins.names[PIN_QUOT_SOUND]!)
    (hns : cv.name ≠ C.pins.names[PIN_STRING]!) (s : AState) (hp : s.pins = C.pins) :
    checkDecl mode pins C.fe (.axiomDecl cv) s =
      (checkQuotRecord C.fe .sound cv >>= fun fe₂ =>
        strGateAfter fe₂ (.axiomDecl cv) >>= fun _ => flushCaches >>= fun _ => soundTail cv fe₂) s := by
  simp only [checkDecl, checkDeclKind, pinQuotSound, bind_assoc]
  rw [bind_run_of (strBefore_run (d := .axiomDecl cv) hok hp rfl hns mode pins C.fe)]
  rw [bind_run_of (pinAt_run hok hp _ (by decide))]
  simp only [hq, beq_self_eq_true, ite_true]
  rfl

section
variable {σ : Type}

set_option maxHeartbeats 4000000 in
/-- **`checkDecl` at the `Quot.sound` axiom record**: kind word `5`, the soundness slot. -/
theorem kqSound_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode)
    (pins : List INatOpPinSet) (C : Ctx) (hok : CtxOK C) (hc : QCodes mode C)
    (hs : C.side = false) (hpl : C.saved = none) (hg : TblGate C.fe) (hF : FlagsOK C.fe) (hL : LitsPinned C.fe C.pins)
    (hf : ConPanqueque.Front.FrontOK C) (hA : denoteN C.St.ns default = some .anonymous)
    (cv : IConstantVal) (hq : cv.name = C.pins.names[PIN_QUOT_SOUND]!) (q : Nat) (hrc : RecCVQ C q cv)
    (hns : cv.name ≠ C.pins.names[PIN_STRING]!) (s : AState) :
    SpecR (σ := σ) (Pre C s (kdParams.zip [cellA C q, BitVec.ofNat 64 5, 0])) (kqBody C) s
      (checkDecl mode pins C.fe (.axiomDecl cv)) (PostStep C) := by
  refine specR_prologue (postStep_locals C) (kq_none C _) ?_
  refine specR_atEntry fun t0 ht0 => ?_
  refine specR_congr (checkDecl_sound hok mode pins cv hq hns s ht0.sr.pins) ?_
  have hB0 : Base C q (ctxEnv C ++ kdParams.zip [cellA C q, BitVec.ofNat 64 5, 0]) :=
    ⟨by simp +decide [Env.get, kdParams, ctxEnv], by simp +decide [Env.get, kdParams, ctxEnv]⟩
  refine specR_ifI _ 0 (by simp +decide [sev, sev_vv, Env.get, kdParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
    (fun h => absurd rfl h) (fun _ => ?_)
  refine specR_ifI _ 0 (by simp +decide [sev, sev_vv, Env.get, kdParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
    (fun h => absurd rfl h) (fun _ => ?_)
  refine specR_ifI _ 1 (by simp +decide [sev, sev_vv, Env.get, kdParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
    (fun _ => ?_) (fun h => absurd h (by decide))
  refine arm_spec ra mode C hok hc hf hA .sound 4 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) cv q hrc _
    (fun f ol H4 s3 Γ' hff hb hp hB hRL => ?_) C.H (List.prefix_refl _) s _ hB0
  exact restP_spec ra mode C hok hc hpl hg hF hL hf hA .sound 4 f (Or.inr (Or.inr ⟨rfl, rfl⟩)) hff cv q hrc ol hb
    (soundTail cv) (fun fe s' hp => soundTail_run hok cv hq fe s' hp)
    (fun fe₂ => strGateAfter fe₂ (.axiomDecl cv))
    (fun fe s' hp => strAfter_run (d := .axiomDecl cv) hok hp rfl hns fe) H4 hp s3 Γ' hB hRL

end

end ConPanqueque.T.Quot
