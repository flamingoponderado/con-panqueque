import ConPanqueque.Lift.Trial.BkMf

/-!
# Trial: `ind_flags_check`

**`Kx.Phb.flagsChk`**: an accepting run of `ind_flags_check` is `blockFlagsCheck`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf CtOK')
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-! ### The reference -/

theorem memsFlags_of {p : BlockShape} {ir : Bool} : ∀ {l : List MemberShape} {fl : List IndFlags} {k : Nat}, (∀ i (h : i < l.length) (h' : i < fl.length), memberFlagsCheck p ir (k + i) l[i] fl[i] = .ok ()) → membersFlagsCheck p ir k l fl = .ok ()
  | [], _, _, _ => by unfold membersFlagsCheck; rfl
  | _ :: _, [], _, _ => by unfold membersFlagsCheck; rfl
  | m :: l, f :: fl, k, h => by
    have h0 := h 0 (Nat.succ_pos _) (Nat.succ_pos _)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    unfold membersFlagsCheck
    simp only [h0, bind, Except.bind]
    exact memsFlags_of fun i h1 h2 => by
      have := h (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
      rw [show k + 1 + i = k + (i + 1) by omega]; exact this

/-- **What is asked of a class that is not a member.** -/
def OutF (isp imp : Bool) (hasProj : Name → Bool) (M : TargetMajor) : Prop :=
  M.member = none → (isp = true → (match M.ctors with | [c] => c.2 == 0 | _ => false) = false) ∧ (imp = true → hasProj M.ind = false)

/-- **`blockFlagsCheck` passes.** -/
theorem flagsChk_of {p : BlockShape} {ir : Bool} {Ms : List TargetMajor} {hasProj : Name → Bool} {fl : List IndFlags} (h0 : p.flags = some fl) (h1 : fl.length = p.k)
    (h2 : ∀ f ∈ fl, f.isImpredicative = (fl.headD default).isImpredicative ∧ f.hasLargeElim = (fl.headD default).hasLargeElim) (h3 : (fl.headD default).isImpredicative = true → p.isProp = true) (h4 : (fl.headD default).hasLargeElim = p.large)
    (h5 : (fl.headD default).hasLargeElim = true → (!(fl.headD default).isImpredicative && (p.resSort.isNeverZero || (p.k == 1 && (p.numCtors == 0 || (p.numCtors == 1 && ((fl.headD default).hasEta || (fl.headD default).isK)))))) = true)
    (h6 : membersFlagsCheck p ir 0 p.members fl = .ok ()) (h7 : ∀ M ∈ Ms, OutF p.isProp (fl.headD default).isImpredicative hasProj M) : blockFlagsCheck p ir Ms hasProj = .ok () := by
  have c2 : (fl.all fun f => f.isImpredicative == (fl.headD default).isImpredicative && f.hasLargeElim == (fl.headD default).hasLargeElim) = true := by
    rw [List.all_eq_true]; intro f hf; obtain ⟨a, b⟩ := h2 f hf; rw [a, b]; simp
  have c3 : ((fl.headD default).isImpredicative && !p.isProp) = false := by
    cases e : (fl.headD default).isImpredicative with
    | false => rfl
    | true => rw [h3 e]; rfl
  unfold blockFlagsCheck
  rw [h0]
  dsimp only
  generalize fl.headD default = f0 at *
  have c5 : (f0.hasLargeElim && !(!f0.isImpredicative && (p.resSort.isNeverZero || (p.k == 1 && (p.numCtors == 0 || (p.numCtors == 1 && (f0.hasEta || f0.isK))))))) = false := by
    cases e : f0.hasLargeElim with
    | false => rfl
    | true => rw [h5 e]; rfl
  simp only [h1, c2, c3, c5, ← h4, h6, beq_self_eq_true, bind, Except.bind, pure, Except.pure, Bool.false_eq_true, if_true, if_false, ite_true, ite_false]
  clear h0 h1 h2 h3 h4 h5 h6 c2 c3 c5
  induction Ms with
  | nil => rfl
  | cons M Ms ih =>
    have hM := h7 M List.mem_cons_self
    have a1 : (M.member.isNone && p.isProp && (match M.ctors with | [c] => c.2 == 0 | _ => false)) = false := by
      cases e : M.member with
      | some _ => rfl
      | none =>
        cases e2 : p.isProp with
        | false => rfl
        | true => rw [(hM e).1 e2]; rfl
    have a2 : (M.member.isNone && f0.isImpredicative && hasProj M.ind) = false := by
      cases e : M.member with
      | some _ => rfl
      | none =>
        cases e2 : f0.isImpredicative with
        | false => rfl
        | true => rw [(hM e).2 e2]; rfl
    have ih := ih fun M' h => h7 M' (List.mem_cons_of_mem _ h)
    rw [List.forIn_cons]
    refine Eq.trans ?_ ih
    rcases hcs : M.ctors with _ | ⟨c, _ | ⟨d, l⟩⟩ <;> rw [hcs] at a1 <;> simp only [hcs] <;> simp only [a1, a2, bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ite_false, Bool.and_false]

/-- A bit, shifted down. -/
theorem shr_lsb (w : W) (k : Nat) : (w >>> k) &&& 1 = if w.getLsbD k = true then 1 else 0 := by
  have h := and1_lsb (w >>> k)
  have e : (w >>> k).getLsbD 0 = w.getLsbD k := by rw [BitVec.getLsbD_ushiftRight]; rfl
  rw [e] at h
  cases c : w.getLsbD k with
  | false => rw [h.2 c]; rfl
  | true =>
    rw [ite_eq_left rfl]
    refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    rw [BitVec.getLsbD_and]
    cases i with
    | zero => rw [e, c]; rfl
    | succ i =>
      have : (1 : W).getLsbD (i + 1) = false := by
        show (1#64).getLsbD (i + 1) = false
        rw [BitVec.getLsbD_one]; simp
      rw [this, Bool.and_false]

/-- Two words that agree in the bits 0 and 4. -/
theorem xor17 {v w : W} (h : (v ^^^ w) &&& 17 = 0) : v.getLsbD 0 = w.getLsbD 0 ∧ v.getLsbD 4 = w.getLsbD 4 := by
  have k : ∀ i, (17 : W).getLsbD i = true → v.getLsbD i = w.getLsbD i := fun i hi => by
    have := congrArg (fun a : W => a.getLsbD i) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, hi, Bool.and_true] at this
    have z : (0 : W).getLsbD i = false := BitVec.getLsbD_zero
    rw [z] at this
    revert this
    cases v.getLsbD i <;> cases w.getLsbD i <;> simp
  exact ⟨k 0 (by decide), k 4 (by decide)⟩

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- **The flag of a constant with a table of projections.** -/
theorem Kx.rowT (x : Kx V G g0 s) {c : Nat} (hc : c < 2 ^ 27) : ∃ w fl, ld32 C s.mem (98784247808 + nw c <<< (2 : Nat)) = some w ∧ ld8 C s.mem (94489280512 + w <<< (7 : Nat) + 1) = some fl ∧ ((G.env.findTable? (x.Q.fs.atoms.name c)).isSome = true → fl &&& 16 ≠ 0) := by
  obtain ⟨cells, hp0, -⟩ := x.Q.inv.pre.far
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hct⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := x.Q.inv.pre.tab
  have ok : CtOK' G.env x.Q.fs.ct x.Q.fs.cfg x.Q.fs.atoms x.Q.fs.nodes := x.Q.inv.ct
  obtain ⟨w, w1, q⟩ := hct c hc
  obtain ⟨fl, f1, f2, -⟩ := q.flags
  refine ⟨w, fl, w1, f1, fun h f0 => ?_⟩
  have ht := ok.tbl c
  rw [f2.1 f0] at ht
  obtain ⟨t, e⟩ := Option.isSome_iff_exists.1 h
  rw [e] at ht
  exact ht

variable {pl : Nat} {B : BlE} {ns : List Nat} {cv : List Expr} {s0 : Level} {Ms : List TargetMajor} {js : List Nat}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **`ind_flags_check`** is `blockFlagsCheck`. -/
theorem Kx.Phb.flagsChk {x : Kx V G g0 s} (h : x.Phb pl B ns) {ir : Bool} (hir : s.mem 292057776248 = if ir = true then 1 else 0) (hp : s.mem 292057776232 = if Level.isEquiv s0 .zero = true then 1 else 0) (hso : x.Lv (s.mem 292057776224) s0)
    {hi n : Nat} (hM : x.MsT (s.mem 292057776472) hi n Ms js) (hml : Ms.length ≤ 2 ^ 25) (hmc : s.mem 292057776464 = nw Ms.length) (hmb : ∀ M ∈ Ms, ∀ t, M.member = some t → t < 2 ^ 31) (cv : List Expr)
    {hasProj : Name → Bool} (hHP : ∀ M ∈ Ms, M.member = none → hasProj M.ind = true → (G.env.findTable? M.ind).isSome = true) :
    wp (Nm.l_ind_flags_check C) (fun _ s' => ∃ y : Kx V G g0 s', (∀ k, x.Le k NoW y) ∧ y.top = x.top ∧ s'.mem = s.mem ∧ blockFlagsCheck ((B.shc ns cv).withSort s0) ir Ms hasProj = .ok ()) X s := by
  have hnt := h.tab.ntl
  have dm : ∀ (m : W → W) (a : W), 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0 → ld64 C m a = some (m a) := fun m a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  obtain ⟨hb, hb1, hb2, hb3⟩ := h.tab.hf
  dsimp only [Nm.l_ind_flags_check, Nm.s_ind_flags_check]
  refine wp_ev ((dm _ _ (by decide)).trans (congrArg some hb1)) ?_
  cases hb with
  | false =>
    refine wp_ite (fun _ => wp_pure ⟨x, fun _ => .refl _, rfl, rfl, ?_⟩) fun q => absurd rfl q
    unfold blockFlagsCheck
    rw [show ((B.shc ns cv).withSort s0).flags = blockFlagsOf B.block from rfl, BlE.flags_none h.nt0 (hb3 rfl)]; rfl
  | true =>
  refine wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => ?_
  -- the flags of the members
  have hfl : ∀ i (hi : i < B.tys.length), ∃ w f, ld32 C s.mem (rwT i + 40) = some w ∧ B.tys[i].fl = some f ∧ FlW w f := fun i hi => by
    obtain ⟨w, w1, w2⟩ := (h.tab.ty i hi).fl
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (hb2 rfl _ (List.getElem_mem hi))
    exact ⟨w, f, w1, hf, w2 f hf⟩
  obtain ⟨w0, f0, a1, a2, a3⟩ := hfl 0 h.nt0
  have b0 := a3.and31
  refine wp_ev ((dm _ _ (by decide)).trans (congrArg some h.tab.nt)) (wp_ev ((dm _ _ (by decide)).trans (congrArg some hp)) (wp_ev (a := w0) (by exact a1) (wp_retS (wp_seqS (wp_popS ?_)))))
  generalize w0 &&& 31 = fw at b0 ⊢
  obtain ⟨⟨c0, c1⟩, ⟨c2, c3⟩, c4⟩ := id b0
  -- they agree
  refine wp_count (a := 0) (b := 3) (n := B.tys.length) (by omega) (fun i vs s5 => i ≤ B.tys.length ∧ vs = [nw i, fw, if Level.isEquiv s0 .zero = true then 1 else 0, nw B.tys.length] ∧ (∃ u : Kx V G g0 s5, (∀ k, x.Le k NoW u) ∧ u.top = x.top ∧ s5.mem = s.mem) ∧
      ∀ j (hj : j < B.tys.length) f, j < i → B.tys[j].fl = some f → f.isImpredicative = f0.isImpredicative ∧ f.hasLargeElim = f0.hasLargeElim)
    (fun i vs s2 ⟨h, q, _⟩ => by subst q; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, ⟨x, fun _ => .refl _, rfl, rfl⟩, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  · rintro i vs s5 hi ⟨-, rfl, ⟨u, u1, u2, u3⟩, u4⟩
    have um : s5.dec.mem = s.mem := u3
    obtain ⟨v, f, v1, v2, v3⟩ := hfl i hi
    refine wp_ev (a := v) (by rw [um]; exact v1) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q => wp_pure ⟨hi, ?_, ⟨u.dec, fun k => (u1 k).trans (u.le_dec (k := k)) (Nat.le_refl _), u2, u3⟩, fun j hj f' hlt hf' => ?_⟩)
    · show [nw i + 1, _, _, _] = _; rw [nw_succ]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with c | rfl
      · exact u4 j hj f' c hf'
      · obtain ⟨d0, d4⟩ : v.getLsbD 0 = fw.getLsbD 0 ∧ v.getLsbD 4 = fw.getLsbD 4 := xor17 (Classical.not_not.1 q)
        rw [v2] at hf'
        obtain rfl := Option.some.inj hf'
        exact ⟨by rw [← v3.1.1, d0, c0], by rw [← v3.2.2, d4, c4]⟩
  rintro vs s5 ⟨-, rfl, ⟨u, u1, u2, u3⟩, u4⟩
  refine show wp _ _ _ _ from wp_seqS ?_
  -- an impredicative block is a proposition
  refine (?_ : wp _ (fun r s1 => (r = .norm [fw, if Level.isEquiv s0 .zero = true then 1 else 0, nw B.tys.length] ∧ s1 = s5) ∧ (f0.isImpredicative = true → Level.isEquiv s0 .zero = true)) X s5).imp ?_ fun _ _ _ q => q
  · refine wp_ite (fun q => wp_pure ⟨⟨rfl, rfl⟩, fun e => ?_⟩) fun _ => wp_ite (fun _ => wp_throw (G.hE _ _)) fun q => wp_pure ⟨⟨rfl, rfl⟩, fun _ => Classical.byContradiction fun e => q (ite_eq_right e)⟩
    have := c0.symm.trans ((bitK 0 (by decide) (by decide)).1 q)
    rw [e] at this; exact absurd this (by decide)
  rintro _ s1 ⟨⟨rfl, rfl⟩, k1⟩
  have hu := h.no (u1 x.top)
  refine show wp _ _ _ _ from wp_ev ((dm _ _ (by decide)).trans (by rw [u3, h.elm.lg])) ?_
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun q => wp_seqS ?_
  have k2 : f0.hasLargeElim = B.elim.isSome := by
    have q := Classical.not_not.1 q
    change (fw >>> (4 : Nat)) &&& 1 = _ at q
    rw [shr_lsb, c4] at q
    revert q
    cases f0.hasLargeElim <;> cases B.elim.isSome <;> simp
  -- a large eliminator
  refine (?_ : wp _ (fun r s2 => r = .norm [fw, if Level.isEquiv s0 .zero = true then 1 else 0, nw B.tys.length] ∧ (∃ u : Kx V G g0 s2, (∀ k, x.Le k NoW u) ∧ u.top = x.top ∧ s2.mem = s.mem) ∧
      (f0.hasLargeElim = true → (!f0.isImpredicative && (((B.shc ns cv).withSort s0).resSort.isNeverZero || (((B.shc ns cv).withSort s0).k == 1 && (((B.shc ns cv).withSort s0).numCtors == 0 || (((B.shc ns cv).withSort s0).numCtors == 1 && (f0.hasEta || f0.isK)))))) = true)) X s1).imp ?_ fun _ _ _ q => q
  · refine wp_ite (fun q => wp_pure ⟨rfl, ⟨u, u1, u2, u3⟩, fun e => ?_⟩) fun _ => ?_
    · have := c4.symm.trans ((bitK 4 (by decide) (by decide)).1 q)
      rw [e] at this; exact absurd this (by decide)
    show wp (PM.call (Fd C Nm.prog _ [fw]) _ _) _ _ _
    rw [Fd_ind_large_ok G.hctx]
    refine u.callR ((hu.no (u.le_dec (k := u.top) (Z := NoW))).largeOk (by show (u.dec).Lv (s1.mem _) _; rw [u3]; exact (u.le_dec (k := 0) (Z := NoW)).lv ((u1 0).lv hso)) b0 cv) fun r s2 z z1 z2 z3 z4 => ?_
    exact wp_ite (fun _ => wp_throw (G.hE _ _)) fun r0 => wp_pure ⟨rfl, ⟨z, fun k => (u1 k).trans (z1 k NoW) (Nat.le_refl _), z2.trans u2, z3.trans u3⟩, fun _ => z4 r0⟩
  rintro _ s2 ⟨rfl, ⟨o, o1, o2, o3⟩, k3⟩
  clear hu
  refine show wp _ _ _ _ from wp_seqS (wp_popS ?_)
  -- the members
  refine wp_count (a := 0) (b := 3) (n := B.tys.length) (by omega) (fun i vs s5 => i ≤ B.tys.length ∧ vs = [nw i, fw, if Level.isEquiv s0 .zero = true then 1 else 0, nw B.tys.length] ∧ (∃ u : Kx V G g0 s5, (∀ k, x.Le k NoW u) ∧ u.top = x.top ∧ s5.mem = s.mem) ∧
      ∀ j (hj : j < B.tys.length) f, j < i → B.tys[j].fl = some f → memberFlagsCheck ((B.shc ns cv).withSort s0) ir j (B.mbr ns j (cvZ cv j)) f = .ok ())
    (fun i vs s2 ⟨h, q, _⟩ => by subst q; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, ⟨o, o1, o2, o3⟩, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  · rintro i vs s6 hi ⟨-, rfl, ⟨z, z1, z2, z3⟩, z4⟩
    obtain ⟨v, f, v1, v2, v3⟩ := hfl i hi
    have zd : ∀ k, x.Le k NoW z.dec.dec := fun k => ((z1 k).trans (z.le_dec (k := k)) (Nat.le_refl _)).trans (z.dec.le_dec (k := k)) (Nat.le_refl _)
    have um : s6.dec.dec.mem = s.mem := z3
    refine wp_seqS (z.dec.callR ((h.no (zd x.top)).memFlags hi v2 (ir := ir) (by rw [um]; exact hir) (s0 := s0) (by rw [um]; exact hp) cv (cvZ cv i)) fun r s7 e e1 e2 e3 e4 => wp_pure (wp_pure ?_))
    refine ⟨hi, ?_, ⟨e, fun k => ((z1 k).trans (z.le_dec (k := k)) (Nat.le_refl _)).trans (e1 k NoW) (Nat.le_refl _), e2.trans z2, e3.trans z3⟩, fun j hj f' hlt hf' => ?_⟩
    · show [nw i + 1, _, _, _] = _; rw [nw_succ]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with c | rfl
      · exact z4 j hj f' c hf'
      · rw [v2] at hf'
        obtain rfl := Option.some.inj hf'
        exact e4
  rintro vs s6 ⟨-, rfl, ⟨z, z1, z2, z3⟩, k4⟩
  -- the classes that are not members
  refine show wp _ _ _ _ from wp_ev ((dm _ _ (by decide)).trans (by rw [z3, hmc])) (wp_seqS (wp_popS ?_))
  refine wp_count (a := 0) (b := 1) (n := Ms.length) (by omega) (fun i vs s5 => i ≤ Ms.length ∧ vs = [nw i, nw Ms.length, fw, if Level.isEquiv s0 .zero = true then 1 else 0, nw B.tys.length] ∧ (∃ u : Kx V G g0 s5, (∀ k, x.Le k NoW u) ∧ u.top = x.top ∧ s5.mem = s.mem) ∧
      ∀ j (hj : j < Ms.length), j < i → OutF (Level.isEquiv s0 .zero) f0.isImpredicative hasProj Ms[j])
    (fun i vs s2 ⟨h, q, _⟩ => by subst q; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, ⟨z, z1, z2, z3⟩, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  · rintro i vs s7 hi ⟨-, rfl, ⟨e, e1, e2, e3⟩, e4⟩
    have um : s7.dec.mem = s.mem := e3
    have R := hM.2.2.2.2.2 i hi
    have w32 := ((hM.wd (.refl (k := x.top) (Z := NoW) x) (Nat.le_refl _) hi).2 32 (by decide) (by decide)).2
    have hmm := hmb _ (List.getElem_mem hi)
    have hpp := hHP _ (List.getElem_mem hi)
    generalize hMM : Ms[i] = M at *
    have rd : ld64 C s7.dec.mem 292057776472 = some (s.mem 292057776472) := (dm _ _ (by decide)).trans (by rw [um])
    refine wp_ev rd (wp_ev (a := posW M.member) (by rw [um]; exact R.mb) (wp_seqS ?_))
    refine (?_ : wp _ (fun r s1 => (r = .norm [nw i, nw Ms.length, fw, if Level.isEquiv s0 .zero = true then 1 else 0, nw B.tys.length] ∧ s1 = s7.dec) ∧ OutF (Level.isEquiv s0 .zero) f0.isImpredicative hasProj M) X s7.dec).imp ?_ fun _ _ _ q => q
    · cases hmbr : M.member with
      | some t => exact wp_ite (fun q => absurd q (posW_ne0 (hmm t hmbr))) fun _ => wp_pure ⟨⟨rfl, rfl⟩, fun e => by rw [hmbr] at e; exact nomatch e⟩
      | none =>
      refine wp_ite (fun _ => wp_seqS ?_) fun q => absurd rfl q
      refine (?_ : wp _ (fun r s1 => (r = .norm [nw i, nw Ms.length, fw, if Level.isEquiv s0 .zero = true then 1 else 0, nw B.tys.length] ∧ s1 = s7.dec) ∧ (Level.isEquiv s0 .zero = true → (match M.ctors with | [c] => c.2 == 0 | _ => false) = false)) X s7.dec).imp ?_ fun _ _ _ q => q
      · cases hisp : Level.isEquiv s0 .zero with
        | false => exact wp_ite (fun _ => wp_pure ⟨⟨rfl, rfl⟩, fun q => nomatch q⟩) fun q => absurd rfl q
        | true =>
        refine wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_ev rd (wp_ev (a := nw M.ctors.length) (by rw [um]; exact R.nc.1) (wp_ite (fun q => ?_) fun q => wp_pure ⟨⟨rfl, rfl⟩, fun _ => ?_⟩))
        · have hl : M.ctors.length = 1 := nwInj (b := 1) (by have := R.nc.2; omega) (by decide) q
          obtain ⟨c, hc⟩ := List.length_eq_one_iff.1 hl
          obtain ⟨_, _, _, -, -, -, -, d1, d2, -⟩ := R.cd.2 0 c (by rw [hc]; rfl)
          refine wp_ev rd (wp_ev (a := s.mem (msA (s.mem 292057776472) i + 32)) (by rw [um]; exact w32) (wp_ev (a := nw c.2) (by rw [um]; rw [show ∀ p : W, p + nw 0 <<< (4 : Nat) = p from fun p => BitVec.add_zero p] at d1; exact d1) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q => wp_pure ⟨⟨rfl, rfl⟩, fun _ => ?_⟩)))
          rw [hc]; exact beq_eq_false_iff_ne.2 fun h => q (by rw [h]; rfl)
        · match hc : M.ctors with
          | [] => rfl
          | [_] => exact absurd (by rw [hc]; rfl) q
          | _ :: _ :: _ => rfl
      rintro _ _ ⟨⟨rfl, rfl⟩, j1⟩
      refine show wp _ _ _ _ from ?_
      refine wp_ite (fun q => wp_pure ⟨⟨rfl, rfl⟩, fun _ => ⟨j1, fun e => ?_⟩⟩) fun _ => ?_
      · have := c0.symm.trans ((bitK 0 (by decide) (by decide)).1 q)
        rw [e] at this; exact absurd this (by decide)
      obtain ⟨nw1, n1, n2⟩ := R.nm
      obtain ⟨j, rfl, j3, j4⟩ := (e1 0).nm n2
      obtain ⟨rw1, fl, r1, r2, r3⟩ := e.rowT j3
      have r3 := j4 ▸ r3
      refine wp_ev rd (wp_ev (a := nw j) (by rw [um]; exact n1) (wp_ev (a := rw1) (by exact r1) (wp_ev (a := fl) (by exact r2) (wp_ite (fun q => wp_pure ⟨⟨rfl, rfl⟩, fun _ => ⟨j1, fun _ => ?_⟩⟩) fun _ => wp_throw (G.hE _ _)))))
      exact Bool.eq_false_iff.2 fun hh => r3 (hpp hmbr hh) q
    rintro _ _ ⟨⟨rfl, rfl⟩, j1⟩
    refine show wp (PM.pure (SR.norm _)) _ _ _ from wp_pure ⟨hi, ?_, ⟨e.dec, fun k => (e1 k).trans (e.le_dec (k := k)) (Nat.le_refl _), e2, e3⟩, fun j hj hlt => ?_⟩
    · show [nw i + 1, _, _, _, _] = _; rw [nw_succ]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with c | rfl
      · exact e4 j hj c
      · rw [hMM]; exact j1
  rintro vs s7 ⟨-, rfl, ⟨e, e1, e2, e3⟩, k5⟩
  refine show wp (PM.pure (SR.retv 0)) _ _ _ from wp_pure (X := X) ⟨e, e1, e2, e3, ?_⟩
  -- the reference
  have hF : ((B.shc ns cv).withSort s0).flags = some (B.tys.map fun t => t.fl.getD default) := BlE.flags_some (hb2 rfl)
  have ek : ((B.shc ns cv).withSort s0).k = B.tys.length := by show (List.map _ (List.range _)).length = _; simp
  have hh : (B.tys.map fun t => t.fl.getD default).headD default = f0 := by
    cases hl : B.tys with
    | nil => have := h.nt0; rw [hl] at this; exact absurd this (Nat.lt_irrefl _)
    | cons t l => simp only [hl, List.getElem_cons_zero] at a2; rw [List.map_cons, a2]; rfl
  refine flagsChk_of hF (by rw [List.length_map, ek]) (fun f hf => ?_) (by rw [hh]; exact k1) (by rw [hh]; exact k2) (by rw [hh]; exact k3) (memsFlags_of fun i hi hi' => ?_) fun M hM' => ?_
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hf
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    obtain ⟨-, f, -, v2, -⟩ := hfl j hj
    rw [hh, v2]; exact u4 j hj f hj v2
  · have hi : i < B.tys.length := by rw [List.length_map] at hi'; exact hi'
    obtain ⟨-, f, -, v2, -⟩ := hfl i hi
    have em : ((B.shc ns cv).withSort s0).members = (List.range B.tys.length).map fun i => B.mbr ns i (cvZ cv i) := rfl
    simp only [em, List.getElem_map, List.getElem_range, Nat.zero_add, v2, Option.getD_some]
    exact k4 i hi f hi v2
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hM'
    rw [hh]; exact k5 j hj hj

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.flagsChk_of
#print axioms ConPanqueque.Lift.Front.Kx.Phb.flagsChk
