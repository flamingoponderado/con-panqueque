import ConPanqueque.Lift.Trial.BkAo
import ConPanqueque.Lift.Trial.BkPb
import ConLeche.Verify.Inductives.DirectGen

/-!
# Trial: the readings of a rule

**`RlR`**: what `ind_rule_reads` finds; **`RlR.reads`**: con-leche's `ruleReadsB`; **`Kx.Phb.ruleReads`**: the function.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Verify
open NM.L2 (State Atoms kindOf)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- **A rule reads**: the minor premise `d` and the type of the constructor `n` with `nf` fields state the same. -/
def RlR (f : Name → Option ConstantInfo) (plain : Prop) (R : Expr) (rp nidx : Nat) (n : Name) (nf : Nat) (d : Expr) (lift : Nat) (us : List Level) (ps : List Expr) : Prop :=
  ∃ fd inner cvj nF T bs bd fe cn, d.stripPis nf = some (fd, inner) ∧ f n = some (.ctorInfo cvj ps.length nF T) ∧
    (plain → us = cvj.levelParams.map .param ∧ ps.length ≤ rp ∧ ps = (List.range ps.length).map fun i => .bvar (rp - 1 - i)) ∧
    (cvj.type.instantiateLevelParams cvj.levelParams us).stripPis ps.length = some (bs, bd) ∧ (bd.instantiateLift ps.reverse).stripPis nf = some (fe, cn) ∧
    cn.getAppArgs.length = ps.length + nidx ∧
    (inner.piResult.getAppArgs.take nidx).map (fun a => (a.dropVars inner.piBinders.1.length).liftLooseBVars lift nf) = cn.getAppArgs.drop ps.length ∧
    (listRel Expr.lvlEq (fd.mapIdx fun j d => d.liftLooseBVars lift j) fe = true ∨
      plain ∧ (∃ rd r pd r', R.stripPis ps.length = some (rd, r) ∧ (cvj.type.instantiateLevelParams cvj.levelParams us).stripPis ps.length = some (pd, r') ∧ listRel (annEq f) rd pd = true) ∧
        listRel (annEq f) (fd.mapIdx fun j d => d.liftLooseBVars lift j) fe = true)

/-- **con-leche's test of the rule.** -/
theorem RlR.reads {f : Name → Option ConstantInfo} {plain : Prop} {cv : ConstantVal} {mI rP i k q : Nat} {rl : RecRule} {pre doms : List Expr} {body : Expr} {nc : Name} {us : List Level} {ps : List Expr}
    (h : RlR f plain cv.type rP (mI - rP) rl.ctor rl.nfields (pre.getD q default) (rP - q) us ps)
    (h1 : iotaFrame cv mI rP = some (pre, doms, body)) (h2 : body.getAppFn = .bvar k) (h3 : (minorsOf pre (rP + (mI - rP) - k))[i]? = some q)
    (h4 : (doms.getD (mI - rP) default).getAppFn = .const nc us) (hle : rP ≤ mI)
    (h5 : ps = ((doms.getD (mI - rP) default).getAppArgs.take ((doms.getD (mI - rP) default).getAppArgs.length - (mI - rP))).map (Expr.dropVars (mI - rP)))
    (hf : (plain ∧ rl.fire = .plain) ∨ (¬ plain ∧ rl.fire = .nested us ps)) : ruleReadsB f cv mI rP i rl = true := by
  obtain ⟨fd, inner, cvj, nF, T, bs, bd, fe, cn, e1, e2, e3, e4, e5, e6, e7, e8⟩ := h
  have a1 : iotaPartsOf cv mI rP i rl = some ⟨fd.mapIdx (fun j d => d.liftLooseBVars (rP - q) j), cn.getAppArgs.drop ps.length, us, ps⟩ := by
    unfold iotaPartsOf
    simp only [h1, Option.bind_eq_bind, Option.bind_some, h2, h3, e1, h4]
    rw [← e7, h5, piTele_eq]; rfl
  have hl : rl.ctorLevels cvj.levelParams = us := by
    unfold RecRule.ctorLevels
    rcases hf with ⟨hp, hf⟩ | ⟨-, hf⟩ <;> rw [hf]
    exact (e3 hp).1.symm
  have hp : rl.iotaParams rP ps.length = ps := by
    unfold RecRule.iotaParams
    rcases hf with ⟨hp, hf⟩ | ⟨-, hf⟩ <;> rw [hf]
    dsimp only; rw [Nat.min_eq_left (e3 hp).2.1]; exact (e3 hp).2.2.symm
  have a2 : iotaPartsAt cvj ps.length mI rP rl = some ⟨fe, cn.getAppArgs.drop ps.length, us, ps⟩ := by
    have g : (cn.getAppArgs.drop ps.length).length = mI - rP := by rw [List.length_drop, e6]; omega
    unfold iotaPartsAt
    simp only [hl, hp, Option.bind_eq_bind, Option.bind_some, e4, e5]
    simp [guard, g, hle]
  unfold ruleReadsB
  rw [a1, e2]; dsimp only; rw [a2]; dsimp only
  unfold iotaPartsRel
  simp only [beq_self_eq_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true]
  rcases e8 with e8 | ⟨p, ⟨rd, r, pd, r', q1, q2, q3⟩, e8⟩
  · exact .inl e8
  · refine .inr ⟨⟨?_, ?_⟩, e8⟩
    · rcases hf with ⟨-, hf⟩ | ⟨hf, -⟩
      · rw [hf]; rfl
      · exact absurd p hf
    · unfold paramsAnnEq; rw [q1, hl, q2]; exact q3

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat}

/-- The numbers of a recursor. -/
theorem Kx.RcR.rpW {x : Kx V G g0 s} {i : Nat} {r : RcE} (h : x.RcR pl i r) : nw r.np + nw r.nmo + nw r.nmi = nw r.rp ∧ nw r.np + nw r.nmo + nw r.nmi + nw r.ni - (nw r.np + nw r.nmo + nw r.nmi) = nw r.ni ∧ r.rp < 2 ^ 32 ∧ r.mi < 2 ^ 32 ∧ r.mi - r.rp = r.ni := by
  have h1 := h.np.2; have h2 := h.mo.2; have h3 := h.mi.2; have h4 := h.ni.2
  have e : nw r.np + nw r.nmo + nw r.nmi = nw r.rp := by rw [nwA, nwA]; rfl
  refine ⟨e, ?_, by unfold RcE.rp; omega, by unfold RcE.mi; omega, by unfold RcE.mi RcE.rp; omega⟩
  rw [e, BitVec.add_comm, BitVec.add_sub_cancel]

/-- The row of a rule stays. -/
theorem Kx.RuR.no {x : Kx V G g0 s} {j : Nat} {rl : RecRule} (h : x.RuR j rl) (hj : j < 1048576) {k : Nat} {y : Kx V G g0 s'} (hl : x.Le k NoW y) : y.RuR j rl := by
  have hw : ∀ (o : W) (o' : Nat), o.toNat = o' → (o' ≤ 8 ∧ o' % 4 = 0) → ld32 C s'.mem (rwU j + o) = ld32 C s.mem (rwU j + o) := fun o o' e ho => by
    have a : StA 0 (rwU j + o) := .inr (.inr (.inr (.inl ⟨j, o', hj, ho, by rw [ru_at (by omega) (by omega), e]⟩)))
    exact ld32_congr a.num.1 (hl.ps _ (by have := a.num.2.2; unfold TbA at this; unfold Pst; omega) fun q => q.elim)
  obtain ⟨⟨a, a1, a2⟩, n1, ⟨b, b1, b2⟩, fi⟩ := h
  exact ⟨⟨a, (hw 0 0 rfl (by omega)).trans a1, hl.nm a2.1, a2.2⟩, ⟨(hw 4 4 rfl (by omega)).trans n1.1, n1.2⟩, ⟨b, (hw 8 8 rfl (by omega)).trans b1, hl.den b2⟩, fi⟩

set_option maxHeartbeats 8000000 in
/-- **`ind_rule_reads`.** -/
theorem Kx.Phb.ruleReads {x : Kx V G g0 s} (h : x.Phb pl B ns) {F : Name → Nat → W} (hF : x.Im F) {f : Name → Option ConstantInfo} (hG : FndG G.env f) (hO : CtIn B f) {r : Nat} (hr : r < B.rcs.length)
    {k : Nat} (hk : k < 1048576) {rl : RecRule} (hu : x.RuR k rl) {d u p : W} {D : Expr} {us : List Level} {ps : List Expr} (hd : x.D d D) {lift : Nat} (hli : lift < 2 ^ 32) (hus : x.Lz u us) (hps : x.Ts p ps) (hnp : ps.length < 2 ^ 32) (hnn : ps.length + B.rcs[r].ni < 2 ^ 32) :
    wp (Nm.l_ind_rule_reads C (nw r) (rwU k) d (nw lift) u p (nw ps.length))
      (x.Ret NoW fun w _ _ => w ≠ 0 → RlR f (B.tgt B.rcs[r] < B.tys.length) B.rcs[r].ty B.rcs[r].rp B.rcs[r].ni rl.ctor rl.nfields D lift us ps) X s := by
  have hR := h.tab.rc r hr
  obtain ⟨q1, q2, q3, q4, q5⟩ := hR.rpW
  have hnf : rl.nfields < 2 ^ 32 := by have := hu.nf.2; omega
  have hni : B.rcs[r].ni < 2 ^ 30 := hR.ni.2
  have t8 := x.t8
  dsimp only [Nm.l_ind_rule_reads, Nm.s_ind_rule_reads]
  refine wp_ev hu.nf.1 (wp_ev hR.np.1 (wp_ev hR.mo.1 (wp_ev hR.mi.1 (wp_ev hR.np.1 (wp_ev hR.mo.1 (wp_ev hR.mi.1 (wp_ev hR.ni.1 ?_)))))))
  rw [q1, show nw B.rcs[r].rp + nw B.rcs[r].ni - nw B.rcs[r].rp = nw B.rcs[r].ni by rw [← q1]; exact q2]
  refine wp_retS (wp_call ((x.dec.room1 hnf).imp (fun fa s1 ⟨x1, a1, a2, a3⟩ => ?_) fun _ _ _ q => wp_throw q))
  have a2 : fa.toNat = x.top := a2
  have l1 : x.Le x.top NoW x1 := x.le_dec.trans a1 (Nat.le_refl _)
  have a3 : x1.Buf fa rl.nfields := ⟨a3.1, a3.2.1, by have := a3.2.2; omega⟩
  -- the fields of the minor premise
  refine wp_popS (wp_call ((x1.dec.strip bdrPi (k := x.top) hnf ((x1.le_dec (k := 0) (Z := NoW)).den (l1.den hd)) (.inr ((x1.le_dec (k := 0) (Z := NoW)).buf a3)) (.inr (by omega))).imp (fun a s2 ⟨x2, b1, b2, b3⟩ => ?_) fun _ _ _ q => wp_throw q))
  have l2 : x.Le x.top NoW x2 := (l1.trans x1.le_dec l1.top).trans b1 (Nat.le_refl _)
  refine wp_ite (fun _ => wp_pure ⟨x2, l2, fun q => absurd rfl q⟩) fun k1 => ?_
  obtain ⟨-, fd, inner, c1, c2, c3, c4⟩ := b3.resolve_left fun q => k1 q.1
  have c4 := c4 fun e => by have := a3.2.1; rw [e] at this; exact absurd this (by decide)
  refine wp_popS (wp_seqS ?_)
  show wp (PM.call (Fd C Nm.prog (nm [105, 110, 100, 95, 108, 105, 102, 116, 95, 100, 111, 109, 115]) [fa, nw rl.nfields, nw lift]) _ _) _ _ _
  rw [Fd_ind_lift_doms G.hctx]
  have fb2 : x2.dec.Buf fa fd.length := by rw [c2]; exact (x2.le_dec (k := 0) (Z := NoW)).buf (b1.buf ((x1.le_dec (k := 0) (Z := NoW)).buf a3))
  have key := x2.dec.liftDoms (k := x.top) (lift := lift) ((x2.le_dec (Z := NoW)).ts c4 (Nat.le_refl _)) fb2 (by omega) l2.top (by omega) hli
  rw [c2] at key
  refine wp_call (key.imp (fun _ s3 ⟨x3, d1, d2⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have l3 : x.Le x.top NoW x3 := (l2.trans x2.le_dec l2.top).trans d1 (Nat.le_refl _)
  have g3 : x3.D a inner := d1.den ((x2.le_dec (k := 0) (Z := NoW)).den c3)
  have no : ∀ {s4 : St σ} (y : Kx V G g0 s4), x.Le x.top NoW y → wp (PM.pure (SR.retv 0))
      (retQ (x.Ret NoW fun w _ _ => w ≠ 0 → RlR f (B.tgt B.rcs[r] < B.tys.length) B.rcs[r].ty B.rcs[r].rp B.rcs[r].ni rl.ctor rl.nfields D lift us ps)) X s4 := fun y hy => wp_pure ⟨y, hy, fun q => absurd rfl q⟩
  -- the constructor
  obtain ⟨cw, n1, n2, -⟩ := (hu.no hk l3).nm
  have n1 : ld32 C s3.mem (rwU k) = some cw := by rw [← BitVec.add_zero (rwU k)]; exact n1
  refine wp_ev n1 ?_
  have h3 := h.no l3
  refine x3.call ((h3.no (x3.le_dec (k := 0) (Z := NoW))).ctorOf ((x3.le_dec (k := 0) (Z := NoW)).im (l3.im hF fun _ q => q.elim) fun _ q => q.elim) hG hO ((x3.le_dec (k := 0) (Z := NoW)).nm n2)) fun ty s4 x4 m4 hc => ?_
  have l4 := l3.trans m4 l3.top
  refine wp_ite (fun _ => no x4 l4) fun k2 => ?_
  obtain ⟨cvj, np, nF, T, o1, o2, o3, o4, o5, o6⟩ := hc k2
  have dm : ∀ (m : W → W) (a : W), 68719478528 ≤ a.toNat ∧ a.toNat < 68719478656 ∧ a.toNat % 8 = 0 → ld64 C m a = some (m a) := fun m a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  refine wp_ev (dm _ _ (by decide)) (wp_ev (dm _ _ (by decide)) (wp_ev (dm _ _ (by decide)) (wp_ite (fun _ => no x4 l4) fun k3 => ?_)))
  have k3 : np = ps.length := nw_inj o2 hnp (o5.symm.trans (Classical.not_not.1 k3))
  subst k3
  have hus4 := l4.lz hus
  obtain ⟨p1, p2⟩ := x4.lsLen hus4
  obtain ⟨_, -, p3, p4, -⟩ := x4.nmsRow o4
  have p4 : cvj.levelParams.length < 2 ^ 32 := by omega
  refine wp_ev p1 (wp_ev p3 (wp_ite (fun _ => no x4 l4) fun k4 => ?_))
  have k4 : us.length = cvj.levelParams.length := nw_inj p2 p4 (Classical.not_not.1 k4)
  have h4 := h.no l4
  have htg : B.tgW r = nw (B.tgt B.rcs[r]) := by unfold BlE.tgW; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]; rfl
  have hnt := h.tab.ntl
  refine wp_ev ((h4.tg r hr).trans (congrArg some htg)) (wp_ev ((ld64_dom (G.hA _ (by decide) (by decide) (by decide))).trans (congrArg some h4.tab.nt)) ?_)
  -- a plain rule fires at the recursor's own parameters
  have hlt : nw (B.tgt B.rcs[r]) < nw B.tys.length ↔ B.tgt B.rcs[r] < B.tys.length := nw_ltI (by have := B.tgt_le B.rcs[r]; omega) (by omega)
  refine wp_popS (wp_seqI (fun vs s5 => (s5.mem = s4.mem ∧ s5.ffi = s4.ffi) ∧ vs = [if nw (B.tgt B.rcs[r]) < nw B.tys.length then 1 else 0, s4.mem 68719478592, s4.mem 68719478584, s4.mem 68719478576, ty, a, fa, nw B.rcs[r].ni, nw B.rcs[r].rp, nw rl.nfields, nw r, rwU k, d, nw lift, u, p, nw ps.length] ∧
      (B.tgt B.rcs[r] < B.tys.length → us = cvj.levelParams.map .param ∧ ps.length ≤ B.rcs[r].rp ∧ ps = (List.range ps.length).map fun i => .bvar (B.rcs[r].rp - 1 - i))) ?_ ?_)
  · refine wp_ite (fun j1 => ?_) fun j1 => wp_pure ⟨⟨rfl, rfl⟩, rfl, fun q => absurd (hlt.2 q) j1⟩
    refine wp_ite (fun _ => no x4 l4) fun j2 => ?_
    refine wp_ev (ld64_dom (G.hA _ (by decide) (by decide) (by decide))) (wp_ite (fun _ => no x4 l4) fun j3 => ?_)
    have j3 : us = B.lps.map .param := (Kx.Lz.iff x4 hus4 h4.lps.lsv.lz).1 (Classical.not_not.1 j3)
    refine x4.callF (x4.dec.ownParams ((x4.le_dec (Z := NoW)).ts (l4.ts hps (Nat.le_refl _)) (Nat.le_refl _)) q3 hnp) fun w5 s5 x5 l5 m5 f5 hw => ?_
    refine wp_ite (fun _ => no x5 (l4.trans (l5 x4.top NoW) l4.top)) fun j4 => wp_pure ⟨⟨m5, f5⟩, rfl, fun _ => ⟨by rw [o6 j2, j3], hw j4⟩⟩
  rintro vs s5 ⟨hm5, rfl, hpl⟩
  let x5 := x4.still (s' := s5) hm5.1 hm5.2
  have l45 : ∀ k Z, x4.Le k Z x5 := fun _ _ => x4.le_still hm5.1 hm5.2
  have l5 : x.Le x.top NoW x5 := l4.trans (l45 _ _) l4.top
  have o4 : x5.Nms (s4.mem 68719478576) cvj.levelParams := (l45 0 NoW).nms o4
  -- the type of the constructor at the levels
  refine wp_seqS ?_
  show wp (PM.call (Fd C Nm.prog (nm [120, 111, 95, 105, 110, 115, 116, 108, 118]) [ty, s4.mem 68719478576, u]) _ _) _ _ _
  rw [Fd_xo_instlv G.hctx]
  refine x5.call (x5.dec.instlvZ ((l45 0 NoW).den o3 |> (x5.le_dec (k := 0) (Z := NoW)).den) ((x5.le_dec (k := 0) (Z := NoW)).nms o4) ((x5.le_dec (k := 0) (Z := NoW)).lz (l5.lz hus)) k4) fun ty' s6 x6 m6 d6 => wp_pure ?_
  have l6 := l5.trans m6 l5.top
  have d6 : x6.D ty' _ := d6
  refine wp_call ((x6.dec.room1 hnf).imp (fun fb s7 ⟨x7, r1, r2, r3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have r2 : fb.toNat = x6.top := r2
  have t86 := x6.t8
  have l67 : x6.Le x6.top NoW x7 := x6.le_dec.trans r1 (Nat.le_refl _)
  have l7 := l6.trans l67 l6.top
  have r3 : x7.Buf fb rl.nfields := ⟨r3.1, r3.2.1, by have := r3.2.2; omega⟩
  -- the fields and the conclusion of the constructor
  refine wp_popS ?_
  show wp (PM.call (Fd C Nm.prog (nm [105, 110, 100, 95, 99, 116, 111, 114, 95, 112, 97, 114, 116, 115]) [ty', nw ps.length, p, nw rl.nfields, fb]) _ _) _ _ _
  rw [Fd_ind_ctor_parts G.hctx]
  refine wp_call ((x7.dec.ctorParts (k := x6.top) ((x7.le_dec (k := 0) (Z := NoW)).den (l67.den d6)) ((x7.le_dec (Z := NoW)).ts (l7.ts hps (Nat.le_refl _)) (Nat.le_refl _)) ((x7.le_dec (k := 0) (Z := NoW)).buf r3) (by omega) l67.top hnp hnf).imp (fun b s8 ⟨x8, u1, u2⟩ => ?_) fun _ _ _ q => wp_throw q)
  have l68 : x6.Le x6.top NoW x8 := (l67.trans x7.le_dec l67.top).trans u1 (Nat.le_refl _)
  have l8 := l6.trans l68 l6.top
  refine wp_ite (fun _ => no x8 l8) fun k5 => ?_
  obtain ⟨bs, bd, fe, cn, v1, v2, v3, v4, v5⟩ := u2 k5
  have l38 : x3.Le x3.top NoW x8 := (((m4.trans (l45 _ _) m4.top).trans m6 ((m4.trans (l45 x4.top NoW) m4.top).top)).trans l68 (((m4.trans (l45 _ _) m4.top).trans m6 ((m4.trans (l45 x4.top NoW) m4.top).top)).top))
  have g8 := l38.den g3
  -- the indices
  refine wp_popS (x8.callR (x8.dec.piCount ((x8.le_dec (k := 0) (Z := NoW)).den g8)) fun w9 s9 x9 l9 _ _ e9 => ?_)
  subst e9
  refine wp_popS (wp_seqS (x9.callR (x9.dec.piResult ((x9.le_dec (k := 0) (Z := NoW)).den ((l9 0 NoW).den g8))) fun a' s10 x10 l10 _ _ d10 => wp_pure ?_))
  have d10 : x10.D a' _ := (l10 0 NoW).den d10
  have l810 : x8.Le x8.top NoW x10 := (l9 _ _).trans (l10 x8.top _) (Nat.le_refl _)
  have la := l8.trans l810 l8.top
  have hpc := x3.pis_lt _ g3
  show wp (PM.call (Fd C Nm.prog (nm [105, 110, 100, 95, 115, 97, 109, 101, 95, 105, 100, 120]) [a', b, nw B.rcs[r].ni, nw ps.length, nw inner.piBinders.1.length, nw lift, nw rl.nfields]) _ _) _ _ _
  rw [Fd_ind_same_idx G.hctx]
  have hcn := x8.args_lt _ v4
  refine x10.call (x10.dec.sameIdx (((la.trans (x10.le_dec (Z := NoW)) la.top)).s0 (fun q => q) h.s0) ((x10.le_dec (k := 0) (Z := NoW)).den d10) ((x10.le_dec (k := 0) (Z := NoW)).den (l810.den v4)) (n := B.rcs[r].ni) (np := ps.length) hnn (by omega) hli hnf) fun w11 s11 x11 m11 hs => ?_
  have l811 := l810.trans m11 l810.top
  have lb := l8.trans l811 l8.top
  refine wp_ite (fun _ => no x11 lb) fun k6 => ?_
  obtain ⟨z1, -, z2⟩ := hs k6
  -- the domains of the fields
  have T1 : x11.Ts fa (fd.mapIdx fun j d => d.liftLooseBVars lift j) := (l38.trans l811 l38.top).ts d2 (Nat.le_refl _)
  have T2 : x11.Ts fb fe := l811.ts v5 (Nat.le_refl _)
  have eL : (fd.mapIdx fun j d => d.liftLooseBVars lift j).length = fe.length := by rw [List.length_mapIdx, c2, v3]
  have done : ∀ {w12 : W} {s12 : St σ} (y : Kx V G g0 s12), x.Le x.top NoW y → (w12 ≠ 0 → listRel Expr.lvlEq (fd.mapIdx fun j d => d.liftLooseBVars lift j) fe = true ∨
      B.tgt B.rcs[r] < B.tys.length ∧ (∃ rd r' pd r'', B.rcs[r].ty.stripPis ps.length = some (rd, r') ∧ (cvj.type.instantiateLevelParams cvj.levelParams us).stripPis ps.length = some (pd, r'') ∧ listRel (ConLeche.annEq f) rd pd = true) ∧
        listRel (ConLeche.annEq f) (fd.mapIdx fun j d => d.liftLooseBVars lift j) fe = true) → wp (PM.pure (SR.retv w12))
      (retQ (x.Ret NoW fun w _ _ => w ≠ 0 → RlR f (B.tgt B.rcs[r] < B.tys.length) B.rcs[r].ty B.rcs[r].rp B.rcs[r].ni rl.ctor rl.nfields D lift us ps)) X s12 := fun y hy hh =>
    wp_pure ⟨y, hy, fun q => ⟨fd, inner, cvj, nF, T, bs, bd, fe, cn, c1, o1, hpl, v1, v2, z1, z2, hh q⟩⟩
  refine wp_popS (wp_seqS ?_)
  show wp (PM.call (Fd C Nm.prog (nm [105, 110, 100, 95, 108, 118, 108, 101, 113, 95, 97, 108, 108]) [fa, fb, nw rl.nfields]) _ _) _ _ _
  rw [Fd_ind_lvleq_all G.hctx]
  have hW := h.wc
  have key := x11.dec.lvAll ((x11.le_dec (Z := NoW)).ts T1 (Nat.le_refl _)) ((x11.le_dec (Z := NoW)).ts T2 (Nat.le_refl _)) eL (by rw [v3]; exact hnf)
  rw [v3] at key
  refine x11.call key fun w12 s12 x12 m12 hv => wp_pure ?_
  have l12 := lb.trans m12 lb.top
  refine wp_ite (fun j1 => ?_) fun j1 => done x12 l12 fun _ => .inl (hv j1)
  refine wp_ite (fun _ => no x12 l12) fun j2 => ?_
  have hpl' : B.tgt B.rcs[r] < B.tys.length := hlt.1 (ite1 j2)
  obtain ⟨t, t1, t2⟩ := ((h.no l12).tab.rc r hr).ty
  refine wp_ev t1 (wp_seqS ?_)
  show wp (PM.call (Fd C Nm.prog (nm [105, 110, 100, 95, 97, 110, 110, 95, 112, 97, 114, 97, 109, 115]) [t, ty', nw ps.length]) _ _) _ _ _
  rw [Fd_ind_ann_params G.hctx]
  have l612 : x6.Le x6.top NoW x12 := (l68.trans l811 l68.top).trans m12 ((l68.trans l811 l68.top).top)
  refine x12.call (x12.dec.annParams ((l12.trans (x12.le_dec (Z := NoW)) l12.top).wc hW) hG hnp ((x12.le_dec (k := 0) (Z := NoW)).den t2) ((x12.le_dec (k := 0) (Z := NoW)).den (l612.den d6))) fun w13 s13 x13 m13 ha => wp_pure ?_
  have l13 := l12.trans m13 l12.top
  refine wp_ite (fun _ => no x13 l13) fun j3 => ?_
  show wp (PM.call (Fd C Nm.prog (nm [105, 110, 100, 95, 97, 110, 110, 95, 97, 108, 108]) [fa, fb, nw rl.nfields]) _ _) _ _ _
  rw [Fd_ind_ann_all G.hctx]
  have m1113 := m12.trans m13 m12.top
  have key := x13.dec.annAll ((l13.trans (x13.le_dec (Z := NoW)) l13.top).wc hW) hG ((x13.le_dec (Z := NoW)).ts (m1113.ts T1 (Nat.le_refl _)) (Nat.le_refl _)) ((x13.le_dec (Z := NoW)).ts (m1113.ts T2 (Nat.le_refl _)) (Nat.le_refl _)) eL (by rw [v3]; exact hnf)
  rw [v3] at key
  exact x13.call key fun w14 s14 x14 m14 hb => done x14 (l13.trans m14 l13.top) fun q => .inr ⟨hpl', ha j3, hb q⟩
end
end ConPanqueque.Lift.Front
