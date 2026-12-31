import ConPanqueque.Lift.Checker.BkMl
/-! # Inductive blocks: everything that the installation needs is computed -/
namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk
open ConLeche.Model.Rules (frame_closed DefEqSem)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem Fd_ind_type_flags (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 116, 121, 112, 101, 95, 102, 108, 97, 103, 115]) [a, b] = Nm.l_ind_type_flags C a b := by unfold Fd; rw [Nm.F_ind_type_flags hctx]; rfl

/-- The memory of the results. -/
def PrA (q : W) : Prop := 293936824320 ≤ q.toNat ∧ q.toNat < 294004195328

theorem PrA.phk {q : W} (h : PrA q) : ¬ PhK q := by
  have h := h.1
  unfold PhK TbC LpZ ElZ
  rintro (q | q | q | q | q | q)
  all_goals first
    | (subst q; exact absurd h (by decide))
    | (rcases q with q | q | q | q | q <;> subst q <;> exact absurd h (by decide))
    | (rcases q with q | q | q | q <;> subst q <;> exact absurd h (by decide))
    | (rcases q with q | q | q <;> subst q <;> exact absurd h (by decide))
    | (rcases q with q | q <;> subst q <;> exact absurd h (by decide))

theorem PrA.tb {q : W} (h : PrA q) : ¬ TbA q := by unfold PrA at h; unfold TbA; omega
theorem PrR.a {r : Nat} (hr : r < 16384) {q : W} (h : PrR r q) : PrA q := by unfold PrR at h; unfold PrA; omega
theorem PrT.a {i : Nat} (hi : i < 16384) {q : W} (h : PrT i q) : PrA q := by unfold PrT at h; unfold PrA; omega

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat} {cv : List Expr}

theorem Kx.Phb.pr {x : Kx V G g0 s} (h : x.Phb pl B ns) {y : Kx V G g0 s'} {k : Nat} (hl : x.Le k PrA y) : y.Phb pl B ns := h.move (S := NoW) (hl.lt fun _ q => q.tb) (fun _ q => q.phk) fun _ q => q.elim

/-- **What is kept of a member**: its flag byte, and the bodies of its projections when it has a table. -/
def Kx.MbR (x : Kx V G g0 s) (B : BlE) (ns : List Nat) (cv : List Expr) (P : BlockShape) (ir : Bool) (i : Nat) : Prop :=
  s.mem (prT i + 8) = capB (blockCapsAt P i ir).eta (blockCapsAt P i ir).neverZero ∧
  ((s.mem (prT i) = 0 ∧ ((P.flagsAt i).hasProjections = false ∨ (B.mbr ns i (cvZ cv i)).structCtor? = none)) ∨
   (s.mem (prT i) ≠ 0 ∧ (P.flagsAt i).hasProjections = true ∧ ns.getD i 0 = 0 ∧ ∃ (j : Nat) (hj : j < B.cts.length) (hi : i < B.tys.length) (bs : List Expr), gpu B.gm B.cts.length i = [j] ∧
      structProjBodies B.tys[i].nm B.np B.cts[j].nf B.cts[j].ty = some bs.toArray ∧ bs.length = B.cts[j].nf ∧ x.Ts (s.mem (prT i)) bs))

theorem prT_ps {i : Nat} (hi : i < 16384) {o : W} (ho : o.toNat < 16) : Pst (prT i + o) := by have := prT_at hi ho; unfold Pst; omega
theorem prT_0 {i : Nat} (hi : i < 16384) : (prT i).toNat = 294003933184 + 16 * i := by
  rw [show prT i = prT i + 0 from (BitVec.add_zero _).symm]; exact prT_at hi (by decide)

theorem Kx.MbR.move {x : Kx V G g0 s} {y : Kx V G g0 s'} {k i : Nat} {Z : W → Prop} {P : BlockShape} {ir : Bool} (h : x.MbR B ns cv P ir i) (hi : i < 16384) (hl : x.Le k Z y) (hk : x.top ≤ k) (hZ : ∀ q, Z q → ¬ PrT i q) : y.MbR B ns cv P ir i := by
  have a0 := prT_0 hi
  have a8 : (prT i + 8).toNat = 294003933184 + 16 * i + 8 := prT_at hi (by decide)
  have e8 : s'.mem (prT i + 8) = s.mem (prT i + 8) := hl.ps _ (prT_ps hi (by decide)) fun q => hZ _ q (by unfold PrT; omega)
  have e0 : s'.mem (prT i) = s.mem (prT i) := hl.ps _ (by unfold Pst; omega) fun q => hZ _ q (by unfold PrT; omega)
  unfold Kx.MbR; rw [e8, e0]
  exact ⟨h.1, h.2.imp id fun ⟨h1, h2, h3, j, hj, hi', bs, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, j, hj, hi', bs, h4, h5, h6, hl.ts h7 hk⟩⟩

/-- The recursor `r` as con-leche has it. -/
def BlE.rsh (B : BlE) (r : RcE) : RecShape := ⟨⟨r.nm, r.lps, r.ty⟩, r.rp, r.mi, B.tgt r, r.rules, r.k⟩

/-- **What `ind_prep` leaves.** -/
structure Kx.PrS (x : Kx V G g0 s) (B : BlE) (ns : List Nat) (cv : List Expr) (P : BlockShape) (ir : Bool) : Prop where
  mb : ∀ i, i < B.tys.length → x.MbR B ns cv P ir i
  rc : ∀ r (h : r < B.rcs.length), x.RbR r B.rcs[r] ∧ x.FiR r (recFire P (B.rsh B.rcs[r]))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **`ind_prep`.** -/
theorem Kx.Phb.prep {x : Kx V G g0 s} (h : x.Phb pl B ns) {s0 : Level} (hp : s.mem 292057776232 = if Level.isEquiv s0 .zero = true then 1 else 0) {ir : Bool} (hir : s.mem 292057776248 = if ir = true then 1 else 0) :
    wp (Nm.l_ind_prep C) (fun _ s' => ∃ y : Kx V G g0 s', x.Le x.top PrA y ∧ y.PrS B ns cv ((B.shc ns cv).withSort s0) ir) X s := by
  have hT := h.tab
  have hnt := hT.ntl
  have hnr := hT.nrl
  have dm : ∀ (m : W → W) (a : W), 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0 → ld64 C m a = some (m a) := fun m a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  generalize hP : (B.shc ns cv).withSort s0 = P at *
  have hPk : P.k = B.tys.length := by rw [← hP]; show (List.map _ (List.range _)).length = _; simp
  dsimp only [Nm.l_ind_prep, Nm.s_ind_prep]
  refine wp_ev ((dm _ _ (by decide)).trans (congrArg some hT.nt)) (wp_ev ((dm _ _ (by decide)).trans (congrArg some hT.nr)) (wp_retS (wp_seqS (wp_popS ?_))))
  refine wp_while (fun vs s2 => ∃ (y : Kx V G g0 s2) (i : Nat), vs = [nw i, nw B.rcs.length, nw B.tys.length] ∧ i ≤ B.tys.length ∧ x.Le x.top PrA y ∧ ∀ i', i' < i → y.MbR B ns cv P ir i') ?_ ⟨x, 0, rfl, Nat.zero_le _, .refl _, fun _ q => absurd q (Nat.not_lt_zero _)⟩
  rintro vs s2 ⟨y, i, rfl, hi, y1, y2⟩
  refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
  · have hge : ¬ i < B.tys.length := fun h => if1.1 q ((nw_ltI (by omega) (by omega)).2 h)
    obtain rfl : i = B.tys.length := by omega
    show wp _ _ _ _
    refine wp_seqS (wp_popS (wp_while (fun vs s3 => ∃ (z : Kx V G g0 s3) (r : Nat), vs = [nw r, nw B.rcs.length, nw B.tys.length] ∧ r ≤ B.rcs.length ∧ x.Le x.top PrA z ∧ (∀ i', i' < B.tys.length → z.MbR B ns cv P ir i') ∧
      ∀ r' (h : r' < B.rcs.length), r' < r → z.RbR r' B.rcs[r'] ∧ z.FiR r' (recFire P (B.rsh B.rcs[r']))) ?_ ⟨y, 0, rfl, Nat.zero_le _, y1, y2, fun _ _ q => absurd q (Nat.not_lt_zero _)⟩))
    rintro vs s3 ⟨z, r, rfl, hr, z1, z2, z3⟩
    refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
    · have hge : ¬ r < B.rcs.length := fun h => if1.1 q ((nw_ltI (by omega) (by omega)).2 h)
      exact wp_pure (X := X) ⟨z, z1, z2, fun r' h => z3 r' h (by omega)⟩
    · have hlt : r < B.rcs.length := Classical.byContradiction fun h => q (if1.2 fun h' => h ((nw_ltI (by omega) (by omega)).1 h'))
      have zd : z.Le z.top PrA z.dec := z.le_dec
      have a1 := z1.trans zd z1.top
      show wp (PM.seqS (PM.call (Fd C Nm.prog _ [nw r]) _ _) _) _ _ _
      rw [Fd_ind_prep_fire G.hctx]
      refine wp_seqS (wp_call (((h.pr (a1.trans (z.dec.le_dec (k := z.top)) a1.top)).prepFire (r := r) hlt (P := P) hPk (rc := B.rsh B.rcs[r]) rfl rfl rfl rfl (by have := B.tgt_le B.rcs[r]; omega)).imp (fun _ s4 ⟨u, u1, u2⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q))
      have zu : z.Le z.top (PrR r) u := (z.le_dec.trans (z.dec.le_dec (k := z.top)) (Nat.le_refl _)).trans u1 (Nat.le_refl _)
      have xu := z1.trans (zu.mono (Nat.le_refl _) fun _ q => q.a (by omega)) z1.top
      show wp (PM.seqS (PM.call (Nm.l_ind_prep_rules C (nw r)) _ _) _) _ _ _
      refine wp_seqS (wp_call ((u.dec.prepRules (r := r) ((h.pr (xu.trans (u.le_dec (k := u.top)) xu.top)).tab) hlt).imp (fun _ s5 ⟨v, v1, v2, v3⟩ => wp_pure (wp_pure ?_)) fun _ _ _ q => wp_throw q))
      have uv : u.Le u.top (PrR r) v := u.le_dec.trans v1 (Nat.le_refl _)
      have zv := zu.trans uv zu.top
      refine ⟨v, r + 1, ?_, hlt, xu.trans (uv.mono (Nat.le_refl _) fun _ q => q.a (by omega)) xu.top, fun i' hi' => (z2 i' hi').move (by omega) zv (Nat.le_refl _) fun q hq hq' => ?_, fun r' h' hr' => ?_⟩
      · show [nw r + 1, _, _] = _; rw [nw_succ]
      · unfold PrR at hq; unfold PrT at hq'; omega
      · by_cases e : r' = r
        · subst e
          have e : ∀ o : W, o.toNat < 64 → o ≠ 0 → s5.mem (prR r' + o) = s4.mem (prR r' + o) := v3
          refine ⟨v2, ?_⟩
          unfold Kx.FiR at u2 ⊢
          rw [e 8 (by decide) (by decide), e 16 (by decide) (by decide), e 24 (by decide) (by decide), e 32 (by decide) (by decide)]
          exact u2.imp id fun ⟨h1, us, ps, h2, h3, h4, h5, h6⟩ => ⟨h1, us, ps, h2, uv.ts h3 (Nat.le_refl _), h4, h5, uv.lz h6⟩
        · have hz : ∀ q, PrR r q → ¬ PrR r' q := fun q hq hq' => by unfold PrR at hq hq'; omega
          obtain ⟨k1, k2⟩ := z3 r' h' (by omega)
          exact ⟨k1.move (by omega) zv (Nat.le_refl _) hz, k2.move (by omega) zv (Nat.le_refl _) hz⟩
  · have hlt : i < B.tys.length := Classical.byContradiction fun h => q (if1.2 fun h' => h ((nw_ltI (by omega) (by omega)).1 h'))
    have hi6 : i < 16384 := by omega
    have a0 := prT_0 hi6
    have a8 : (prT i + 8).toNat = 294003933184 + 16 * i + 8 := prT_at hi6 (by decide)
    have ne : ∀ {a b : W}, a.toNat ≠ b.toNat → a ≠ b := fun q e => q (congrArg BitVec.toNat e)
    have cell : ∀ {s3 : St σ} {z : Kx V G g0 s3} {k : Nat} (c : W), 292057776128 ≤ c.toNat → c.toNat < 292057776696 → x.Le k PrA z → s3.mem c = s.mem c := fun c c1 c2 hl => hl.ps _ (by unfold Pst; omega) fun q => by unfold PrA at q; omega
    have yd : y.Le y.top PrA y.dec := y.le_dec
    have x2 := (y1.trans yd y1.top).trans (y.dec.le_dec (k := y.top)) y1.top
    show wp (PM.call (Nm.l_ind_flags_at C (nw i)) _ _) _ _ _
    refine y.dec.callR ((h.pr x2).flagsAt (cv := cv) (s0 := s0) hlt ((cell _ (by decide) (by decide) x2).trans hp)) fun fa s3 z z1 z1t _ hfa => wp_popS ?_
    show wp (PM.call (Fd C Nm.prog _ [nw i, fa]) _ _) _ _ _
    rw [Fd_ind_type_flags G.hctx]
    have xz : x.Le x.top PrA z := (y1.trans yd y1.top).trans (z1 y.top _) y1.top
    have xzd := xz.trans (z.le_dec (k := z.top)) xz.top
    refine z.callR ((h.pr xzd).typeFlags (cv := cv) (s0 := s0) (ir := ir) hlt ((cell _ (by decide) (by decide) xzd).trans hir) hfa) fun fl s4 u u1 u1t _ hfl => ?_
    rw [hP] at hfa hfl
    have xu := xz.trans (u1 z.top _) xz.top
    obtain ⟨e1, v, v1, v2⟩ := u.prc (a := prT i + 8) fl (Z := PrT i) (by unfold PrT; omega) (by omega) (by omega)
    refine wp_upd e1 ?_
    obtain ⟨e2, o, o1, o2⟩ := v.prc (a := prT i) 0 (Z := PrT i) (by unfold PrT; omega) (by omega) (by omega)
    refine wp_upd e2 (wp_popS (wp_seqS ?_))
    have yo : y.Le y.top (PrT i) o := ((y.le_dec.trans (z1 y.top _) (Nat.le_refl _)).trans (u1 y.top _) (Nat.le_refl _)).trans ((v1 y.top).trans (o1 _) (Nat.le_refl _)) (Nat.le_refl _)
    have xo : x.Le x.top PrA o := y1.trans (yo.mono (Nat.le_refl _) fun _ q => q.a hi6) y1.top
    have m8 : upd1 (upd1 s4.mem (prT i + 8) fl) (prT i) 0 (prT i + 8) = capB (blockCapsAt P i ir).eta (blockCapsAt P i ir).neverZero := by rw [upd1_ne _ _ (ne (by omega)), upd1_self]; exact hfl
    have m0 : upd1 (upd1 s4.mem (prT i + 8) fl) (prT i) 0 (prT i) = 0 := upd1_self _ _ _
    -- the end of a round
    have fin' : ∀ {s5 : St σ} (w : Kx V G g0 s5) (a : W), y.Le y.top (PrT i) w → w.MbR B ns cv P ir i → ∃ (y : Kx V G g0 s5) (i' : Nat), [nw i + 1, nw B.rcs.length, nw B.tys.length] = [nw i', nw B.rcs.length, nw B.tys.length] ∧ i' ≤ B.tys.length ∧ x.Le x.top PrA y ∧ ∀ i'', i'' < i' → y.MbR B ns cv P ir i'' := fun w a hl hm =>
      ⟨w, i + 1, by rw [nw_succ], hlt, y1.trans (hl.mono (Nat.le_refl _) fun _ q => q.a hi6) y1.top, fun i' hi' => by
        by_cases e : i' = i
        · subst e; exact hm
        · exact (y2 i' (by omega)).move (by omega) hl (Nat.le_refl _) fun q hq hq' => by unfold PrT at hq hq'; omega⟩
    have hgl : (gpu B.gm B.cts.length i).length ≤ 65536 := by
      have : (gpu B.gm B.cts.length i).length ≤ (List.range B.cts.length).length := List.length_filter_le _ _
      rw [List.length_range] at this; have := hT.ncl; omega
    have hil := h.il i hlt
    have eg : (B.mbr ns i (cvZ cv i)).ctors = (gpu B.gm B.cts.length i).map B.ctv := by rw [← BlE.grp_eq hlt]; rfl
    have b4 : fa &&& 4 = 0 ↔ (P.flagsAt i).hasProjections = false := by rw [bitK 2 (by decide) (by decide), hfa.2.1.1]
    have ho := h.pr xo
    refine wp_ite (fun q => wp_pure (wp_pure (fin' o 0 yo ⟨m8, .inl ⟨m0, .inl (b4.1 q)⟩⟩))) fun q => ?_
    have hpj : (P.flagsAt i).hasProjections = true := by
      cases c : (P.flagsAt i).hasProjections with
      | true => rfl
      | false => exact absurd (b4.2 c) q
    refine wp_ev (ho.ln i hlt) (wp_ite (fun q1 => wp_ev (ho.ix i hlt) (wp_ite (fun q2 => ?_) fun q2 => wp_pure (wp_pure (fin' o 0 yo ⟨m8, .inl ⟨m0, .inr ?_⟩⟩)))) fun q1 => wp_pure (wp_pure (fin' o 0 yo ⟨m8, .inl ⟨m0, .inr ?_⟩⟩)))
    · have a1 : (gpu B.gm B.cts.length i).length = 1 := nw_inj (a := _) (b := 1) (by omega) (by decide) q1
      have a2 : ns.getD i 0 = 0 := (nwZ (by omega)).1 q2
      obtain ⟨j, hj⟩ := List.length_eq_one_iff.1 a1
      have hjc : j < B.cts.length := by
        have : j ∈ gpu B.gm B.cts.length i := by rw [hj]; exact List.mem_singleton.2 rfl
        exact List.mem_range.1 (List.mem_filter.1 this).1
      show wp (PM.call (Fd C Nm.prog _ [nw i]) _ _) _ _ _
      rw [Fd_ind_proj_bodies G.hctx]
      refine wp_call (((h.pr (xo.trans (o.le_dec (k := o.top)) xo.top)).projBodies hlt hjc hj).imp (fun p s5 ⟨w, w1, w2, bs, w3, w4, w5⟩ => ?_) fun _ _ _ q => wp_throw q)
      have ow : o.Le o.top NoW w := o.le_dec.trans w1 (Nat.le_refl _)
      obtain ⟨e3, t, t1, t2⟩ := w.prc (a := prT i) p (Z := PrT i) (by unfold PrT; omega) (by omega) (by omega)
      refine wp_upd e3 (wp_pure (wp_pure (fin' t 0 ((yo.trans ow.no yo.top).trans (t1 w.top) (Nat.le_trans yo.top ow.top)) ⟨?_, .inr ⟨?_, hpj, a2, j, hjc, hlt, bs, hj, w3, w4, ?_⟩⟩)))
      · show upd1 _ _ _ _ = _
        rw [upd1_ne _ _ (ne (by omega))]; exact (ow.ps _ (prT_ps hi6 (by decide)) fun q => q).trans m8
      · show upd1 _ _ _ _ ≠ _
        rw [upd1_self]; exact w2
      · show t.Ts (upd1 _ _ _ _) _
        rw [upd1_self]; exact (t1 _).ts w5 (Nat.le_refl _)
    · have a2 : ns.getD i 0 ≠ 0 := fun e => q2 ((nwZ (by omega)).2 e)
      unfold MemberShape.structCtor?
      split
      · exact ite_eq_right (by rw [show (B.mbr ns i (cvZ cv i)).nIdx = ns.getD i 0 from rfl, beq_eq_false_iff_ne.2 a2]; decide)
      · rfl
    · have a1 : (gpu B.gm B.cts.length i).length ≠ 1 := fun e => q1 (by show nw (gpu B.gm B.cts.length i).length = 1; rw [e]; rfl)
      unfold MemberShape.structCtor?
      split
      · next c hc => rw [eg] at hc; exact absurd (by have := congrArg List.length hc; rwa [List.length_map] at this) a1
      · rfl
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.Phb.prep
