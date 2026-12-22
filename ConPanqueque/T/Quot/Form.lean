import ConPanqueque.T.Quot.ArmBase

/-!
# The two forms of the quotient's pin

The twin's `quotPinOf`, `quotPinHitAt`, `quotLifted`, `quotStoredLifted` (`Quot` and `Quot.sound` are accepted at
result sort `Sort u` and at `Sort (max 1 u)`): a pin interned in a form (`slotP`), a constant value against it with the
answer in `kqLf` (`atEqP`, `hitP`), the stored `Quot`'s form (`storedP`).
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

/-- What a pin at a slot that is not a recursor is: its constant value under a constructor `mk`. -/
def MkOK (k : ConLeche.QuotKind) (j : Nat) (p : IConstantInfo) : Prop :=
  ∃ mk : IConstantVal → IConstantInfo, (∀ v, (mk v).toConstantVal = v) ∧ p = mk p.toConstantVal ∧
    (∀ ps, p.atLps ps = (do let v ← p.toConstantVal.atLps ps; pure (mk v))) ∧
    ((k = .type ∧ j = 0 ∧ mk = fun v => .indInfo v capsQ) ∨
      (k = .ctor ∧ j = 1 ∧ ∃ t, mk = fun v => .ctorInfo v 2 1 t) ∨
      (k = .sound ∧ j = 4 ∧ mk = fun v => .axiomInfo v))

/-- The slots with two forms. -/
def QKF (k : ConLeche.QuotKind) (j : Nat) : Prop := (k = .type ∧ j = 0) ∨ (k = .sound ∧ j = 4)

theorem plainCI_quotA {s s' : AState} {r : IConstantInfo} (h : plainCI (ConLeche.quotAOf true) s = .ok (r, s')) :
    ∃ v, r = .indInfo v capsQ := by
  simp only [ConLeche.quotAOf, plainCI] at h
  obtain ⟨v, s3, -, h4⟩ := AM.bind_ok h
  obtain ⟨c, s4, h5, h6⟩ := AM.bind_ok h4
  obtain ⟨rfl, -⟩ := AM.pure_ok h6
  simp only [ConRon.Arena.Frontend.internCaps, ConRon.Arena.Frontend.internNameList] at h5
  obtain ⟨a, s5, h7, h8⟩ := AM.bind_ok h5
  obtain ⟨rfl, -⟩ := AM.pure_ok h7
  obtain ⟨b, s6, h9, h10⟩ := AM.bind_ok h8
  obtain ⟨rfl, -⟩ := AM.pure_ok h9
  obtain ⟨rfl, -⟩ := AM.pure_ok h10
  exact ⟨v, rfl⟩

theorem plainCI_quotSoundA {s s' : AState} {r : IConstantInfo}
    (h : plainCI (ConLeche.quotSoundAOf true) s = .ok (r, s')) : ∃ v, r = .axiomInfo v := by
  simp only [ConLeche.quotSoundAOf, plainCI] at h
  obtain ⟨v, s3, -, h4⟩ := AM.bind_ok h
  obtain ⟨rfl, -⟩ := AM.pure_ok h4
  exact ⟨v, rfl⟩

theorem lit_quotAOf : CILit 0 12 (ConLeche.quotAOf true) := ciLit_of (by decide)
theorem lit_quotSoundAOf : CILit 0 12 (ConLeche.quotSoundAOf true) := ciLit_of (by decide)

section
variable {σ : Type}

theorem memKq : ∀ x ∈ kqLocals, x ∈ ctxLocals ++ kqLocals := fun _ hx => List.mem_append_right _ hx

theorem memQ : ∀ x ∈ [qN, qL, qT, qU, qX, qW], x ∈ ctxLocals ++ kqLocals := fun x hx => memKq x (by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [kqLocals])

theorem genEnv_kq' {C : Ctx} (hok : CtxOK C) (hf : ConPanqueque.Front.FrontOK C)
    (hA : denoteN C.St.ns default = some .anonymous) (hc : ECodes C) : GenEnv C (ctxLocals ++ kqLocals) 12 :=
  ⟨hok, hf, hA, hc, memKq _ (by simp [kqLocals]), memKq _ (by simp [kqLocals]),
    fun _ hc' _ hj => memKq _ (List.mem_append_right _ (gv_mem_genLocals hc' hj))⟩

/-- The environment after a tier check. -/
abbrev ocE (Γ : Env) : Env := (ocD, 0) :: (ocC, 0) :: (ocB, 0) :: (ocA, 0) :: Γ

/-- A pin interned again leaves the locals that are neither its handles nor the interner's. -/
theorem keep_of {Γ Γ' : Env} (ha : AgreeQ (ocE Γ) Γ') {y : MlS}
    (hg : y.explode.head? ≠ some (BitVec.ofNat 8 'g'.toNat))
    (hn : y ∉ [ConPanqueque.Start.vPn, ConPanqueque.Start.vKa, qN, qL, qT, qU, qX, qW, ocA, ocB, ocC, ocD]) :
    Γ'.get y = Γ.get y := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hn
  rw [ha y (fun c j e => gv_ne_of hg e.symm) h1 h2 h3 h4 h5 h6 h7 h8]
  rw [Env.get_cons, if_neg h12, Env.get_cons, if_neg h11, Env.get_cons, if_neg h10, Env.get_cons, if_neg h9]

theorem quotPinOf_false (k : ConLeche.QuotKind) : quotPinOf false k = quotPin k := by simp [quotPinOf]

set_option maxHeartbeats 1000000 in
/-- **`quotPinOf`**: the slot's pin interned in form `f`, its handles kept, its value denoting. -/
theorem slot_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (G : GenEnv C (ctxLocals ++ kqLocals) 12)
    (k : ConLeche.QuotKind) (j : Nat) (f : Bool) (hkj : QKJ5 k j) (hf : f = true → QKF k j)
    (H0 : List (BitVec 64)) (rest : ProgHOL 64) (Γ : Env) (M : Mem) (s : AState)
    {β : Type} {K : IConstantInfo → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (hk : ∀ p s' Γ' H', H0 <+: H' → AgreeQ (ocE Γ) Γ' → PinH C Γ' H' p.toConstantVal → PinX Γ' p → StateOK s' →
      (∃ x, Frontend.denoteCV s'.store p.toConstantVal = some x) →
      (∀ l ks, Frontend.denoteNList s.store.ns l = some ks → Frontend.denoteNList s'.store.ns l = some ks) →
      (QKJ k j → MkOK k j p) →
      SpecR (Inv (ctxH C H') s' Γ' [] (ctxLocals ++ kqLocals)) rest s' (K p) R) :
    SpecR (Inv (ctxH C H0) s Γ M (ctxLocals ++ kqLocals)) (slotP C j f rest) s (quotPinOf f k >>= K) R := by
  have hj5 : j < 5 := by rcases hkj with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  have hslot : k.slot = j := by rcases hkj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hoc : ocA ∈ ctxLocals ++ kqLocals ∧ ocB ∈ ctxLocals ++ kqLocals ∧ ocC ∈ ctxLocals ++ kqLocals ∧
      ocD ∈ ctxLocals ++ kqLocals :=
    ⟨memKq _ (by simp [kqLocals]), memKq _ (by simp [kqLocals]), memKq _ (by simp [kqLocals]), memKq _ (by simp [kqLocals])⟩
  refine specR_fact (fun t ht => sr_stateOK ht.sr) (fun hst => ?_)
  cases f with
  | false =>
    rw [quotPinOf_false]
    unfold quotPin slotP
    simp only [bind_assoc]
    refine specR_offCheckI hoc (fun ho => ?_)
    refine specR_basisQuot ho ?_
    refine quotSlot_spec ra G memQ j hj5 H0 _ _ M s (fun blk s1 Γ1 H1 hp1 ag1 hr1 hP1 hX1 => ?_)
    simp only [pure_bind, hslot]
    obtain ⟨hst1, xP, hxP⟩ := quotSlot_den hst ho hr1 j hj5
    exact hk _ s1 Γ1 H1 hp1 ag1 hP1 hX1 hst1.ok ⟨xP, hxP⟩
      (fun l ks h => denoteNList_ext hst1.ext.lss.ls.ns _ _ h) (fun h => quotBlk_mk h hr1)
  | true =>
    unfold slotP
    have key : ∀ (c : ConLeche.ConstantInfo), liftCI j = c → quotPinOf true k = ConRon.Arena.internCI c →
        CILit 0 12 c → c.toConstantVal.levelParams.length = 1 →
        (∀ v mI rP isK rs, c ≠ .recInfo v mI rP isK rs) → (∀ v e h, c ≠ .defnInfo v e h) → (∀ v, c ≠ .thmInfo v) →
        (∀ s' r, plainCI c s = .ok (r, s') → QKJ k j → MkOK k j r) →
        SpecR (Inv (ctxH C H0) s Γ M (ctxLocals ++ kqLocals)) (offCheckP C (genPinCI C (liftCI j) rest)) s
          (quotPinOf true k >>= K) R := by
      intro c e1 e2 hl h1 h2 h3 h4 hm
      rw [e1, e2]
      refine specR_offCheckI hoc (fun ho => ?_)
      refine specR_okImp (m' := plainCI c >>= K) (fun a s' h => ?_) ?_
      · obtain ⟨r, s1, g1, g2⟩ := AM.bind_ok h
        exact bind_ok_of (internCI_of_plain ho g1) g2
      refine genPinCI_spec ra G memQ c hl (Or.inl h1) (fun v mI rP isK rs e => absurd e (h2 v mI rP isK rs)) h3 h4
        H0 rest _ M s (fun r s1 Γ1 H1 hp1 ag1 hr1 hP1 hX1 => ?_)
      obtain ⟨hs1, hd⟩ := ConRon.Bridge.internCI_fresh hst (internCI_of_plain ho hr1)
      exact hk r s1 Γ1 H1 hp1 ag1 hP1 hX1 hs1.ok ⟨_, denoteCI_toConstantVal hd⟩
        (fun l ks h => denoteNList_ext hs1.ext.lss.ls.ns _ _ h) (hm s1 r hr1)
    rcases hf rfl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine key (ConLeche.quotAOf true) rfl (by simp [quotPinOf]) lit_quotAOf rfl (fun _ _ _ _ _ e => by cases e)
        (fun _ _ _ e => by cases e) (fun _ e => by cases e) (fun s' r hr _ => ?_)
      obtain ⟨v, rfl⟩ := plainCI_quotA hr
      exact ⟨fun v => .indInfo v capsQ, fun _ => rfl, rfl, fun _ => rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · refine key (ConLeche.quotSoundAOf true) rfl (by simp [quotPinOf]) lit_quotSoundAOf rfl
        (fun _ _ _ _ _ e => by cases e) (fun _ _ _ e => by cases e) (fun _ e => by cases e) (fun s' r hr _ => ?_)
      obtain ⟨v, rfl⟩ := plainCI_quotSoundA hr
      exact ⟨fun v => .axiomInfo v, fun _ => rfl, rfl, fun _ => rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩

/-- What the comparison writes. -/
def atEqW : List MlS := [kqRL, kqUs, kqTy, kdN, kqT2, kqLf]

set_option maxHeartbeats 4000000 in
/-- **A constant value against a pin at its own level parameters**, the answer in `kqLf`. -/
theorem atEq_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) {mode : ConLeche.CheckMode} {C : Ctx} (hok : CtxOK C)
    (hc : QCodes mode C) (x : MlS) (hxW : x ∉ atEqW) (cv pcv : IConstantVal) (q ol : Nat) (ks : List ConLeche.Name)
    (xP : ConLeche.ConstantVal) (H0 : List (BitVec 64)) (rest : ProgHOL 64) (Γ : Env) (M : Mem) (s : AState)
    (hx : Γ.get x = some (cellA C q)) (hn : H0[q]? = some (Enc.idxW cv.name)) (hl : H0[q + 1]? = some (cellA C ol))
    (ht : H0[q + 2]? = some (Enc.idxW cv.type)) (hb : BlkAt H0 ol (cv.levelParams.map Enc.idxW))
    (hlen : cv.levelParams.length < 2 ^ 59)
    (hlpd : Frontend.denoteNList s.store.ns cv.levelParams = some ks) (hst : StateOK s)
    (hxP : Frontend.denoteCV s.store pcv = some xP) (hP : PinH C Γ H0 pcv)
    {β : Type} {K : Bool → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (hk : ∀ b s' Γ' H', H0 <+: H' → (∀ y, y ∉ atEqW → Γ'.get y = Γ.get y) → Γ'.get kqRL = some (cellA C ol) →
      Γ'.get kqLf = some (boolW b) →
      SpecR (Inv (ctxH C H') s' Γ' [] (ctxLocals ++ kqLocals)) rest s' (K b) R) :
    SpecR (Inv (ctxH C H0) s Γ M (ctxLocals ++ kqLocals)) (atEqP x rest) s
      (pcv.atLps cv.levelParams >>= fun v => K (cv == v)) R := by
  simp only [atEqW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hxW
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := hxW
  obtain ⟨hPN, ⟨op, hPL, hPb⟩, hPT⟩ := hP
  obtain ⟨-, hlpP, htyP⟩ := ConRon.Bridge.denoteCV_inv hxP
  unfold atEqP
  refine UD.specR_heapLoadI' (C := ctxH C H0) kqRL _ (q + 1) _ hl (memKq _ (by simp [kqLocals]))
    (by simp only [sev, sev_vv, hx]; simp; exact cellA_add8 C q) ?_
  unfold atLpsP IConstantVal.atLps
  simp only [bind_assoc, pure_bind]
  refine specR_callNIH (C := ctxH C H0) kqUs fParamLevels plParams [vv kqRL] (plBody C) [cellA C ol] (by decide) rfl
    (memKq _ (by simp [kqLocals])) hc.pl ⟨by simp +decide only [sev, sev_vv, Env.get_cons, ite_true, ite_false], trivial⟩
    (fun a w s' st => paramLevels cv.levelParams s = .ok (a, s') ∧ PostLsH (ctxH C H0) a w s' st)
    (fun a w s' H' => paramLevels cv.levelParams s = .ok (a, s') ∧ w = Enc.idxW a)
    (fun a w s' st ⟨hr, H', hp', hw, hsr⟩ => ⟨H', hp', ⟨hr, hw⟩, hsr⟩)
    (fun u hu _ hlk => specR_run (fun w hw => by
      subst hw
      exact pl_spec ra C hok hc.pl hc.pf hc.ilp1 hc.e.ls cv.levelParams ol (by omega) H0 s hb _
        (pre_of_lookups hu plParams _ rfl hlk)))
    (fun us wu s2 H3 hp3 ⟨hr3, hwu⟩ => ?_)
  subst hwu
  have hp03 : H0 <+: H3 := hp3
  obtain ⟨hs23, hus⟩ := ConRon.Bridge.paramLevels_run hst hlpd hr3
  have hlpP2 := denoteNList_ext hs23.ext.lss.ls.ns _ _ hlpP
  have htyP2 := denote_ext htyP hs23.ext
  refine specR_callNIH (C := ctxH C H3) kqTy fInstLPF ilpParams
    [.const (BitVec.ofNat 64 coreWalkFuel), vv qT, vv qL, vv kqUs] (ilpfBody C)
    [BitVec.ofNat 64 coreWalkFuel, Enc.idxW pcv.type, cellA C op, Enc.idxW us] (by decide) rfl
    (memKq _ (by simp [kqLocals])) hc.ilpf
    ⟨rfl, by simp +decide only [sev, sev_vv, Env.get_cons, ite_true, ite_false]; exact hPT,
      by simp +decide only [sev, sev_vv, Env.get_cons, ite_true, ite_false]; exact hPL,
      by simp +decide only [sev, sev_vv, Env.get_cons, ite_true, ite_false], trivial⟩
    (PostILP (ctxH C H3)) (fun a w _ _ => w = Enc.idxW a) (fun a w s' st ⟨H'', hp, hw, hsr⟩ => ⟨H'', hp, hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ilpParams _ rfl hlk)
      (ilpf_spec ra C hok hc.ilp coreWalkFuel CV.coreWalkFuel_lt op pcv.levelParams _ us _ H3 s2 pcv.type hlpP2 hus
        (sr_stateOK hu) hu.cok.rn hu.cok.rl hu.cok.rls (by rw [htyP2]; rfl) (blkAt_mono hPb hp03)))
    (fun ty wt s3 H4 hp4 hwt => ?_)
  subst hwt
  have hp04 : H0 <+: H4 := hp03.trans hp4
  refine UD.specR_heapLoadI' (C := ctxH C H4) kdN (vv x) q _ (get_prefix hn hp04) (memKq _ (by simp [kqLocals]))
    (by simp only [sev_vv, Env.get_cons, if_neg x3, if_neg x2, if_neg x1]; exact hx) ?_
  refine specR_guardNe kdN qN (Enc.idxW cv.name) (Enc.idxW pcv.name) (by simp only [Env.get_cons, ite_true])
    (by simp +decide only [Env.get_cons, ite_true, ite_false]; exact hPN) (fun hnm => ?_)
  have hnm' : cv.name = pcv.name := Enc.idxW_inj hnm
  refine UD.specR_heapLoadI' (C := ctxH C H4) kqT2 (.op .add [vv x, .const 16]) (q + 2) _ (get_prefix ht hp04)
    (memKq _ (by simp [kqLocals]))
    (by simp only [sev, sev_vv, Env.get_cons, if_neg x4, if_neg x3, if_neg x2, if_neg x1, hx]; simp
        exact cellA_add_ofNat C q 2) ?_
  have hbeq : (cv == ⟨pcv.name, cv.levelParams, ty⟩) = (cv.type == ty) := by rw [cv_beq_iff, hnm']; simp
  rw [hbeq]
  refine specR_assignI kqLf _ (boolW (cv.type == ty)) (memKq _ (by simp [kqLocals])) ?_ ?_
  · by_cases e : cv.type = ty
    · simp +decide [sev, sev_vv, Env.get_cons, e, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
    · have e' : Enc.idxW cv.type ≠ Enc.idxW ty := fun h => e (Enc.idxW_inj h)
      have e2 : (cv.type == ty) = false := by simpa using e
      simp +decide [sev, sev_vv, Env.get_cons, e', e2, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
  refine hk _ s3 _ H4 hp04 (fun y hy => ?_) (by simp +decide only [Env.get_cons, ite_true, ite_false]) (get_head _ _ _)
  simp only [atEqW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
  obtain ⟨y1, y2, y3, y4, y5, y6⟩ := hy
  simp only [Env.get_cons, if_neg y1, if_neg y2, if_neg y3, if_neg y4, if_neg y5, if_neg y6]

set_option maxHeartbeats 4000000 in
/-- **The record against the slot's pin in form `f`** (`quotPinHitAt`), the answer in `kqLf`. -/
theorem pinHit_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) {mode : ConLeche.CheckMode} {C : Ctx} (hok : CtxOK C)
    (hc : QCodes mode C) (G : GenEnv C (ctxLocals ++ kqLocals) 12)
    (k : ConLeche.QuotKind) (j : Nat) (f : Bool) (hkj : QKJ5 k j) (hf : f = true → QKF k j)
    (cv : IConstantVal) (q ol : Nat) (ks : List ConLeche.Name)
    (hn : C.H[q]? = some (Enc.idxW cv.name)) (hl : C.H[q + 1]? = some (cellA C ol))
    (ht : C.H[q + 2]? = some (Enc.idxW cv.type)) (hb : BlkAt C.H ol (cv.levelParams.map Enc.idxW))
    (hlen : cv.levelParams.length < 2 ^ 59) (hkl : ks.length = cv.levelParams.length)
    (hks : ∀ j (hj : j < cv.levelParams.length), denoteN C.St.ns cv.levelParams[j] = some (ks[j]'(by omega)))
    (H0 : List (BitVec 64)) (hH0 : C.H <+: H0) (rest : ProgHOL 64) (Γ : Env) (M : Mem) (s : AState) (hB : Base C q Γ)
    {β : Type} {K : Bool → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (hk : ∀ b s' Γ' H', C.H <+: H' → Base C q Γ' → Γ'.get kqRL = some (cellA C ol) → Γ'.get kqLf = some (boolW b) →
      SpecR (Inv (ctxH C H') s' Γ' [] (ctxLocals ++ kqLocals)) rest s' (K b) R) :
    SpecR (Inv (ctxH C H0) s Γ M (ctxLocals ++ kqLocals)) (pinHitP C j f rest) s
      (quotPinOf f k >>= fun p => quotPinHitAt p cv >>= K) R := by
  unfold pinHitP
  refine slot_spec ra G k j f hkj hf H0 _ Γ M s (fun p s1 Γ1 H1 hp1 ag1 hP1 _ hst1 ⟨xP, hxP⟩ _ _ => ?_)
  have hB1 : Base C q Γ1 := ⟨(keep_of ag1 (by decide) (by decide)).trans hB.1,
    (keep_of ag1 (by decide) (by decide)).trans hB.2⟩
  have hp01 : C.H <+: H1 := hH0.trans hp1
  obtain ⟨hPN, ⟨op, hPL, hPb⟩, hPT⟩ := id hP1
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN1 => ?_)
  have hHN1' : H1.length ≤ C.HN := hHN1
  have hlay := hok.heapLay
  unfold quotPinHitAt
  dsimp only
  set pcv := p.toConstantVal with hpcv
  have hpl2 : pcv.levelParams.length < 2 ^ 61 := by
    have := blkAt_len hPb
    simp only [List.length_map] at this
    omega
  unfold hitP
  refine UD.specR_heapLoadI' (C := ctxH C H1) kqRL _ (q + 1) _ (get_prefix hl hp01) (memKq _ (by simp [kqLocals]))
    (by simp only [sev, sev_vv, hB1.1]; simp; exact cellA_add8 C q) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H1) kqLn (vv kqRL) ol _ (by
      have := (blkAt_mono hb hp01).1; simp only [List.length_map] at this; exact this)
    (memKq _ (by simp [kqLocals])) (by simp +decide [sev, Env.get_cons]; rfl) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H1) kqPl (vv qL) op _ (by
      have := hPb.1; simp only [List.length_map] at this; exact this)
    (memKq _ (by simp [kqLocals])) (by simp +decide [sev, Env.get_cons, hPL]; rfl) ?_
  refine specR_guardNe kqLn kqPl (BitVec.ofNat 64 cv.levelParams.length) (BitVec.ofNat 64 pcv.levelParams.length)
    (by simp +decide only [Env.get_cons, ite_true, ite_false]) (by simp +decide only [Env.get_cons, ite_true, ite_false])
    (fun hlq => ?_)
  have hlq' : cv.levelParams.length = pcv.levelParams.length := by
    have := congrArg BitVec.toNat hlq
    simp only [BitVec.toNat_ofNat] at this
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  refine ConPanqueque.T.WC.specR_callPure (C := ctxH C H1) kdX fNdg ndgParams [vv kqRL, .const 0, vv kqLn] ndgBody
    [cellA C ol, BitVec.ofNat 64 0, BitVec.ofNat 64 cv.levelParams.length] (nameNodup (cv.levelParams.drop 0))
    (by decide) rfl (memKq _ (by simp [kqLocals])) hc.d.ndg
    ⟨by simp +decide only [sev, sev_vv, Env.get_cons, ite_true, ite_false], rfl,
      by simp +decide only [sev, sev_vv, Env.get_cons, ite_true, ite_false], trivial⟩
    (PostB (ctxH C H1)) (fun b w _ _ => w = boolW b) (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ndgParams _ rfl hlk)
      (ndg_spec C hc.d.ndh hc.d.ndg cv.levelParams ol (by omega) _ 0 H1 s1 hp01 (blkAt_mono hb hp01) rfl
        (Nat.zero_le _)))
    (fun w H2 hp2 hw => ?_)
  subst hw
  refine specR_guardZ kdX (boolW (nameNodup (List.drop 0 cv.levelParams))) (by simp only [Env.get_cons, ite_true])
    (fun hnd => ?_)
  have hnd' : nameNodup cv.levelParams = true := by
    cases e : nameNodup cv.levelParams
    · simp [e, boolW] at hnd
    · rfl
  have hcond : (nameNodup cv.levelParams && cv.levelParams.length == pcv.levelParams.length) = true := by
    simp [hnd', hlq']
  rw [if_pos hcond]
  simp only [bind_assoc, pure_bind]
  have hp12 : H1 <+: H2 := hp2
  have hp02 : C.H <+: H2 := hp01.trans hp12
  refine specR_fact (fun t ht => ht.sr.floor) (fun hfl1 => ?_)
  have hlpd1 : Frontend.denoteNList s1.store.ns cv.levelParams = some ks :=
    denoteNList_of_get _ _ hkl (fun j hj => denoteN_ext (hks j hj) hfl1)
  refine atEq_spec ra hok hc kdQ (by decide) cv pcv q ol ks xP H2 rest _ _ s1
    (by simp +decide only [Env.get_cons, ite_true, ite_false]; exact hB1.1)
    (get_prefix hn hp02) (get_prefix hl hp02) (get_prefix ht hp02) (blkAt_mono hb hp02) hlen hlpd1 hst1 hxP
    ⟨by simp +decide only [Env.get_cons, ite_true, ite_false]; exact hPN,
      ⟨op, by simp +decide only [Env.get_cons, ite_true, ite_false]; exact hPL, blkAt_mono hPb hp12⟩,
      by simp +decide only [Env.get_cons, ite_true, ite_false]; exact hPT⟩
    (fun b s2 Γ2 H3 hp3 g2 hRL hLf => hk b s2 Γ2 H3 (hp02.trans hp3) ⟨?_, ?_⟩ hRL hLf)
  · rw [g2 kdQ (by decide)]; simp +decide only [Env.get_cons, ite_true, ite_false]; exact hB1.1
  · rw [g2 lKb (by decide)]; simp +decide only [Env.get_cons, ite_true, ite_false]; exact hB1.2

/-- **The answer is `f`**, else a hang. -/
theorem want_spec {α : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (f b : Bool)
    (ha : Γ.get kqLf = some (boolW b)) (hk : b = f → SpecR (Inv C s Γ M D) rest s m R) :
    SpecR (Inv C s Γ M D) (wantP f rest) s m R := by
  unfold wantP
  by_cases e : b = f
  · subst e
    exact specR_ifI _ 0 (by simp [sev, sev_vv, ha, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun h => absurd rfl h) (fun _ => hk rfl)
  · have : boolW b ≠ boolW f := by cases b <;> cases f <;> simp_all [boolW]
    exact specR_ifI _ 1 (by simp [sev, sev_vv, ha, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, this])
      (fun _ => specR_hangI) (fun h => absurd h (by decide))

set_option maxHeartbeats 1000000 in
/-- The lifted `Quot` pin interned, a constant value of the value heap compared with it. -/
theorem stored_slot (ra : ConPanqueque.Hash.RuntimeAssumptions) {mode : ConLeche.CheckMode} {C : Ctx} (hok : CtxOK C)
    (hc : QCodes mode C) (G : GenEnv C (ctxLocals ++ kqLocals) 12)
    (H0 : List (BitVec 64)) (rest : ProgHOL 64) (Γ : Env) (M : Mem) (s : AState)
    (v : IConstantVal) (q ol : Nat) (ks : List ConLeche.Name)
    (hx : Γ.get kqQ = some (cellA C q)) (hn : H0[q]? = some (Enc.idxW v.name)) (hl : H0[q + 1]? = some (cellA C ol))
    (ht : H0[q + 2]? = some (Enc.idxW v.type)) (hb : BlkAt H0 ol (v.levelParams.map Enc.idxW))
    (hlen : v.levelParams.length < 2 ^ 59) (hlpd : Frontend.denoteNList s.store.ns v.levelParams = some ks)
    {β : Type} {K : Bool → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (hk : ∀ b s' Γ' H', H0 <+: H' → (∀ y, y = kdQ ∨ y = lKb → Γ'.get y = Γ.get y) → Γ'.get kqLf = some (boolW b) →
      SpecR (Inv (ctxH C H') s' Γ' [] (ctxLocals ++ kqLocals)) rest s' (K b) R) :
    SpecR (Inv (ctxH C H0) s Γ M (ctxLocals ++ kqLocals)) (slotP C 0 true (atEqP kqQ rest)) s
      (quotPinOf true .type >>= fun p => p.toConstantVal.atLps v.levelParams >>= fun x => K (v == x)) R := by
  refine slot_spec ra G .type 0 true (Or.inl ⟨rfl, rfl⟩) (fun _ => Or.inl ⟨rfl, rfl⟩) H0 _ Γ M s
    (fun p s1 Γ1 H1 hp1 ag1 hP1 _ hst1 hx1 hlp1 _ => ?_)
  obtain ⟨xP, hxP⟩ := hx1
  refine atEq_spec ra hok hc kqQ (by decide) v p.toConstantVal q ol ks xP H1 rest Γ1 [] s1
    ((keep_of ag1 (by decide) (by decide)).trans hx) (get_prefix hn hp1) (get_prefix hl hp1) (get_prefix ht hp1)
    (blkAt_mono hb hp1) hlen (hlp1 _ _ hlpd) hst1 hxP hP1
    (fun b s2 Γ2 H2 hp2 g2 _ hLf => hk b s2 Γ2 H2 (hp1.trans hp2) (fun y hy => ?_) hLf)
  rw [g2 y (by rcases hy with rfl | rfl <;> decide)]
  exact keep_of ag1 (by rcases hy with rfl | rfl <;> decide) (by rcases hy with rfl | rfl <;> decide)

set_option maxHeartbeats 4000000 in
/-- **`quotStoredLifted`**: the stored `Quot`'s form, in `kqLf`. -/
theorem stored_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) {mode : ConLeche.CheckMode} {C : Ctx} (hok : CtxOK C)
    (hc : QCodes mode C) (G : GenEnv C (ctxLocals ++ kqLocals) 12) (q : Nat)
    (H0 : List (BitVec 64)) (hH0 : C.H <+: H0) (rest : ProgHOL 64) (Γ : Env) (M : Mem) (s : AState) (hB : Base C q Γ)
    {β : Type} {K : Bool → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (hk : ∀ b s' Γ' H', C.H <+: H' → Base C q Γ' → Γ'.get kqLf = some (boolW b) →
      SpecR (Inv (ctxH C H') s' Γ' [] (ctxLocals ++ kqLocals)) rest s' (K b) R) :
    SpecR (Inv (ctxH C H0) s Γ M (ctxLocals ++ kqLocals)) (storedP C rest) s (quotStoredLifted C.fe >>= K) R := by
  have hok0 := ctxOK_H hok H0
  unfold storedP quotStoredLifted pinQuot
  simp only [bind_assoc]
  refine specR_atEntry fun t0 ht0 => ?_
  refine specR_runBind (pinAt_run hok ht0.sr.pins PIN_QUOT (by decide)) ?_
  refine specR_findTagI (C := ctxH C H0) hok0 hc.d.k.g hc.d.k.p PIN_QUOT 3 (by decide)
    ⟨memKq _ (by simp [kqLocals]), memKq _ (by simp [kqLocals]), memKq _ (by simp [kqLocals])⟩ hB.2
    (fun ci o Γ1 hfind hcie _ hG1 g1 => ?_)
  have hB1 : Base C q Γ1 := ⟨(g1 _ (by decide) (by decide) (by decide)).trans hB.1,
    (g1 _ (by decide) (by decide) (by decide)).trans hB.2⟩
  have hfind' : C.fe.find? C.pins.names[PIN_QUOT]! = some ci := hfind
  rw [hfind']
  simp only [bind_assoc]
  refine specR_fact (fun t ht => ht.sr.envd.1 _ ci hfind') (fun hden => ?_)
  obtain ⟨hdn, -, -, -, -⟩ := hden
  obtain ⟨hsn, ⟨w, hw, o', hwo, hblk⟩, hst⟩ := hcie.1
  set v := ci.toConstantVal with hv
  refine specR_fact (fun t ht => ht.sr.env.1.len) (fun hlenE => ?_)
  refine specR_fact (fun t ht => ht.sr.env.1.lay) (fun hlayE => ?_)
  refine specR_envLoadI kqA _ (o + 1 + 1) w (memKq _ (by simp [kqLocals])) (sev_ecell (sev_vvG hG1) 16 2 rfl) hw ?_
  refine specR_envLoadI kqLn (vv kqA) o' _ (memKq _ (by simp [kqLocals])) (by simp [sev_vv, hwo]; rfl) hblk.1 ?_
  have hlb : (v.levelParams.map Enc.idxW).length < 2 ^ 61 := by
    rcases Nat.eq_zero_or_pos (v.levelParams.map Enc.idxW).length with h0 | hpos
    · omega
    · have h1 := hblk.2 ((v.levelParams.map Enc.idxW).length - 1) (by omega)
      have := (List.getElem?_eq_some_iff.mp h1).1
      omega
  refine specR_guardNeC kqLn _ 1 (get_head _ _ _) (fun e2 => ?_)
  have hvl : v.levelParams.length = 1 := by
    have := (UD.ofNat_eq_iff_small _ 1 (by omega) (by omega)).mp e2
    simpa using this
  obtain ⟨a, ha⟩ : ∃ a, v.levelParams = [a] := by
    match h : v.levelParams, hvl with
    | [a], _ => exact ⟨a, rfl⟩
  have hA0 := hblk.2 0 (by simp [ha])
  simp only [ha, List.map_cons, List.map_nil, List.getElem_cons_zero, Nat.add_zero] at hA0
  refine specR_envLoadI kqB _ (o' + 1) (Enc.idxW a) (memKq _ (by simp [kqLocals]))
    (sev_ecell (sev_vvG (by rw [Env.get_cons, if_neg (by decide), get_head, hwo]; rfl)) 8 1 rfl) hA0 ?_
  refine specR_alloc3I (C := ctxH C H0) hok0 kqA _ (vv kqB) _ (BitVec.ofNat 64 1) (Enc.idxW a) 0
    (memKq _ (by simp [kqLocals])) (fun _ => rfl)
    (fun _ => by simp +decide only [sev, sev_vv, Env.get_cons, ite_true, ite_false]) (fun _ => rfl)
    (fun H2 ws hp2 hws => ?_)
  obtain ⟨a0, a1, -⟩ := img3_get H2 ws (BitVec.ofNat 64 1) (Enc.idxW a) 0 hws
  have hpA := hp2.trans (img3_prefix H2 ws (BitVec.ofNat 64 1) (Enc.idxW a) 0 hws)
  generalize (((H2 ++ ws).set H2.length (BitVec.ofNat 64 1)).set (H2.length + 1) (Enc.idxW a)).set
    (H2.length + 2) 0 = H3 at a0 a1 hpA ⊢
  have hpA' : H0 <+: H3 := hpA
  show SpecR (Inv (ctxH C H3) _ _ _ _) _ _ _ _
  have hGs : ∀ (z : BitVec 64) (Γx : Env), Γx.get kqG = Γ1.get kqG → sev Γx (vv kqG) = some (ecell C o) :=
    fun _ Γx h => sev_vvG (h.trans hG1)
  refine specR_envLoadI (C := ctxH C H3) kdN _ (o + 1) _ (memKq _ (by simp [kqLocals]))
    (sev_ecell (hGs 0 _ (by simp +decide only [Env.get_cons, ite_true, ite_false])) 8 1 rfl) hsn ?_
  refine specR_envLoadI (C := ctxH C H3) kqT2 _ (o + 1 + 2) _ (memKq _ (by simp [kqLocals]))
    (sev_ecell (hGs 0 _ (by simp +decide only [Env.get_cons, ite_true, ite_false])) 24 3 rfl) hst ?_
  refine specR_alloc3I (C := ctxH C H3) (ctxOK_H hok H3) kqQ (vv kdN) (vv kqA) (vv kqT2) (Enc.idxW v.name)
    (cellA C H2.length) (Enc.idxW v.type) (memKq _ (by simp [kqLocals]))
    (fun _ => by simp +decide only [sev, sev_vv, Env.get_cons, ite_true, ite_false])
    (fun _ => by simp +decide only [sev, sev_vv, Env.get_cons, ite_true, ite_false]; rfl)
    (fun _ => by simp +decide only [sev, sev_vv, Env.get_cons, ite_true, ite_false])
    (fun H4 ws4 hp4 hws4 => ?_)
  obtain ⟨b0, b1, b2⟩ := img3_get H4 ws4 (Enc.idxW v.name) (cellA C H2.length) (Enc.idxW v.type) hws4
  have hpB := hp4.trans (img3_prefix H4 ws4 (Enc.idxW v.name) (cellA C H2.length) (Enc.idxW v.type) hws4)
  generalize (((H4 ++ ws4).set H4.length (Enc.idxW v.name)).set (H4.length + 1) (cellA C H2.length)).set
    (H4.length + 2) (Enc.idxW v.type) = H5 at b0 b1 b2 hpB ⊢
  have hpB' : H3 <+: H5 := hpB
  show SpecR (Inv (ctxH C H5) _ _ _ _) _ _ _ _
  have hbl : BlkAt H5 H2.length (v.levelParams.map Enc.idxW) := by
    refine blkAt_mono ⟨by simpa [ha] using a0, fun i hi => ?_⟩ hpB'
    have hi0 : i = 0 := by simp [ha] at hi; omega
    subst hi0
    simpa [ha] using a1
  obtain ⟨na, hna⟩ := Option.isSome_iff_exists.mp (hdn a (by show a ∈ v.levelParams; rw [ha]; simp))
  have hlp0 : Frontend.denoteNList s.store.ns v.levelParams = some [na] := by
    rw [ha]; simp [Frontend.denoteNList, hna]
  refine specR_congr (m' := quotPinOf true .type >>= fun p => p.toConstantVal.atLps v.levelParams >>= fun x =>
    K (v == x)) (by simp [quotPinOf]) ?_
  refine stored_slot ra hok hc G H5 rest _ [] s v H4.length H2.length [na] ?_ b0 b1 b2 hbl (by omega) hlp0
    (fun b s' Γ' H' hp' g' hLf => hk b s' Γ' H' (hH0.trans (hpA'.trans (hpB'.trans hp'))) ⟨?_, ?_⟩ hLf)
  · exact get_head _ _ _
  · rw [g' kdQ (by simp)]; simp +decide only [Env.get_cons, ite_true, ite_false]; exact hB1.1
  · rw [g' lKb (by simp)]; simp +decide only [Env.get_cons, ite_true, ite_false]; exact hB1.2

end

end ConPanqueque.T.Quot
