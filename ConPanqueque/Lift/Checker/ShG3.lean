import ConPanqueque.Lift.Checker.ShG2

/-!
# the group: operations on numbers, arguments, kept types, kept comparisons

`sc_nat`, `sc_eqargs`, `sc_inf`, `sc_eq`.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

section
variable {σ α : Type} {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop} {op : List Nat} {t : Nat}

/-- `sc_num` called. -/
theorem cNum (K : Kx p φ X) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e : Nat} {E : Expr} (he : g.D e = some E) {k : W → PM σ α} {Q : α → St σ → Prop}
    (hk : ∀ w s', At p R φ N s' g → (w = nw 18446744073709551615 ∨ ∃ n, w = nw n ∧ n < 2 ^ 32 ∧ rawNatLit? E = some n) → wp (k w) Q X s') : wp (PM.call (Nm.l_sc_num p.C (nw e)) k PM.throw) Q X s :=
  wp_callN hA.clk (fun _ => sc_num_wp K.hY K.hT K.hS hA.dec.inv he) fun w _ _ ⟨h1, h2⟩ => by rw [h1]; exact hk w _ hA.dec h2

/-- `sc_tick` called. -/
theorem cTick (K : Kx p φ X) (hR : Clo R) {s : St σ} {g : Gs} (hA : At p R φ N s g) {k : W → PM σ α} {Q : α → St σ → Prop} (hk : ∀ w s', At p R φ N s' g → wp (k w) Q X s') : wp (PM.call (Nm.l_sc_tick p.C) k PM.throw) Q X s :=
  wp_callN hA.clk (fun _ => sc_tick_wp K.hY hR K.hφ hA.dec) fun w s' _ h => hk w s' h

theorem nat_ne {n : Nat} (h : n < 2 ^ 32) : nw n ≠ 18446744073709551615 := fun c => by
  have := (nw_iff (b := 18446744073709551615) (by omega) (by decide)).1 c
  omega

theorem step_nat (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (hG : Cg R op t) (s : St σ) (g : Gs) (e : Nat) (E : Expr) (hA : At p R φ N s g) (he : g.D e = some E) (hE : Sb op E) : wp (Nm.l_sc_nat p.C (nw e)) (FcO p R φ N g E (.rd E ·)) X s := by
  have hC := K.hY.dm
  have hc := hG.cl.cla.clo
  have n0 : N0 = 2147483648 := rfl
  show wp (PM.ev _ _) _ _ _
  fds K.ctx
  have no : ∀ {s1 : St σ} {g1 : Gs}, At p R φ N s1 g1 → Up g g1 → FcO p R φ N g E (.rd E ·) 0 s1 := fun h u => ⟨_, h, u, .inl rfl⟩
  obtain ⟨tg, a, b, c, r, t1, a1, b1, c1, r1, r2, r3, r4⟩ := hA.inv.dec hC he
  refine wp_ev r1 (wp_ite (fun _ => wp_pure (no hA (Up.refl _))) fun q => wp_ite (fun _ => wp_pure (no hA (Up.refl _))) fun _ => ?_)
  obtain rfl := (tgt t1 (by decide)).1 (Classical.not_not.1 q)
  cases r with | @app _ _ _ F Y h1 h2 h3 h4 h5 h6 =>
  obtain ⟨t', k', l', c', r', t1', a1', b1', -, r1', r2', r3', -⟩ := hA.inv.dec hC h3
  refine wp_ev r4 (wp_ev r1' (wp_ite (fun _ => wp_pure (no hA (Up.refl _))) fun q => ?_))
  obtain rfl := (tgt t1' (by decide)).1 (Classical.not_not.1 q)
  generalize hf : F.getAppFn = H at h3 r'
  cases r' with | const k1 l1 =>
  refine wp_ev r3' (wp_ite (fun _ => wp_pure (no hA (Up.refl _))) fun q => ?_)
  obtain rfl := (nw_iff (b := 0) (by omega) (by decide)).1 (Classical.not_not.1 q)
  rw [(K.hS.ok _ _ hA.inv).1.lvls0] at hf h3
  have lit := (K.hT.lit _ _ hA.inv).1
  have f32 := hA.inv.rows.lt32 h1
  have cc := hA.inv.lt_sn h3
  refine wp_ev r2' (wp_ev r2 (wp_retS (wp_seqS (wp_ite (fun q => ?_) fun q => wp_pure ?_))))
  · -- the successor
    obtain rfl := (nw_iff (by omega) (by omega)).1 q
    have hF : F = .const (g.A.name k') [] := Option.some.inj (h1.symm.trans h3)
    subst hF
    obtain ⟨z, z1, z2, z3⟩ := K.hT.ldP hC hA.inv (k := 68719477264) (x := natSuccName) (by simp [prms]) (by decide) (by decide) (by decide)
    refine wp_ev z1 (wp_ite (fun _ => wp_pure (no hA (Up.refl _))) fun q => wp_ev (ld64_nw hC (k := 68719476792) (by decide) (by decide) (by decide)) (wp_ite (fun _ => wp_pure (no hA (Up.refl _))) fun q2 => wp_ev r3 ?_))
    obtain rfl := (nw_iff (by omega) (by omega)).1 (Classical.not_not.1 q)
    refine cFc hA (fun hc => (ih _ hc).whnf R op t hG _ _ b Y hA.dc h2 hE.app.2) fun s1 g1 r C h1' u1 d1 d2 d3 d4 => wp_popS ?_
    refine cNum K h1' d1 fun w s2 h2' hw => wp_ite (fun _ => wp_pure (no h2' u1)) fun q3 => wp_popS ?_
    obtain ⟨n, rfl, n1, n2⟩ := hw.resolve_left q3
    show wp (PM.call (Nm.l_sc_nn p.C (nw n + nw 1)) _ _) _ _ _
    rw [nw_add]
    refine cA h2' (sc_nn_wp K.hY K.hS hc K.hφ h2'.dec (by omega)) fun s3 g3 r h3' u3 e3 => wp_pure ?_
    refine ⟨g3, h3', u1.trans u3, .inr ⟨r, rfl, _, e3, ?_, fun l hl => (by simp [Expr.fvarLeaves] at hl), rfl⟩⟩
    rw [z3]; exact .natSucc (lit q2) d2 n2
  · -- an operation
    obtain ⟨ta, x, y, z, rr, ta1, x1, y1, -, s1', s2, s3, -⟩ := hA.inv.dec hC h1
    refine wp_ev r2 (wp_ev s2 (wp_ite (fun _ => wp_pure (no hA (Up.refl _))) fun q => ?_))
    have q := (nw_iff (by omega) (by omega)).1 (Classical.not_not.1 q)
    subst q
    obtain ⟨Z, hF, hY1, hX⟩ : ∃ Z, F = .app (.const (g.A.name k') []) Z ∧ g.D y = some Z ∧ True := by
      cases rr with
      | app i1 i2 i3 i4 i5 i6 =>
        have := i1.symm.trans h3
        cases this; exact ⟨_, rfl, i2, trivial⟩
      | const => exact absurd cc (by omega)
      | _ => exact nomatch hf
    subst hF
    refine wp_popS (wp_seqS (wp_popS (wp_while (fun vs s' => ∃ k, k < 14 ∧ vs = [nw (68719477272 + 8 * k), nw k, nw a, nw k', nw x, nw e] ∧ At p R φ N s' g) ?_ ⟨0, by decide, rfl, hA⟩)))
    rintro _ s1 ⟨k, k14, rfl, hA1⟩
    refine ⟨1, rfl, fun c => absurd c (by decide), fun _ => ?_⟩
    have hA1 := hA1.dec
    obtain ⟨z, z1, z2, z3⟩ := K.hT.ldP hC hA1.inv (nops_prms k k14) (by omega) (by omega) (by omega)
    refine wp_ev z1 (wp_seqS (wp_ite (fun q => wp_pure ?_) fun _ => wp_pure (wp_ite (fun _ => wp_pure (no hA1 (Up.refl _))) fun q => wp_pure ?_)))
    rotate_left
    · have k1' : (nw k + 1 : W) = nw (k + 1) := by rw [show (1 : W) = nw 1 from rfl, nw_add]
      have q : ¬ (nw k + 1 : W) = 14 := q
      rw [k1'] at q
      have q : k + 1 ≠ 14 := fun c => q (by rw [c]; rfl)
      refine ⟨k + 1, by omega, ?_, hA1⟩
      show [nw (68719477272 + 8 * k) + 8, nw k + 1, _, _, _, _] = _
      rw [k1', show (8 : W) = nw 8 from rfl, nw_add]; rfl
    have q : nw z = nw k' := q
    obtain rfl := (nw_iff (by omega) (by omega)).1 q
    refine wp_ev (ld64_nw hC (k := 68719476792) (by decide) (by decide) (by decide)) (wp_ite (fun _ => wp_pure (no hA1 (Up.refl _))) fun q2 => wp_seqS ?_)
    have go : ∀ {s2 : St σ} {g2 : Gs} {Q : SR → St σ → Prop}, (k = 4 ∨ k = 5 → (p.env.find? boolTrueName).isSome = true ∧ (p.env.find? boolFalseName).isSome = true) → At p R φ N s2 g2 → Up g g2 → (∀ w s', FcO p R φ N g (.app (.app (.const (g.A.name z) []) Z) Y) (.rd (.app (.app (.const (g.A.name z) []) Z) Y) ·) w s' → Q (.retv w) s') → wp (PM.ev (fun s => ld32 p.C s.mem (nw a + 4)) fun y => (Nm.l_sc_whnf p.C y).call (fun w => PM.popS List.tail ((Nm.l_sc_num p.C w).call (fun w => if w = 18446744073709551615 then PM.pure (SR.retv 0) else
          PM.ev (fun s => ld32 p.C s.mem (nw e + 4)) fun v => PM.popS List.tail (((Nm.l_sc_whnf p.C v).call (fun w_1 => PM.pure (SR.norm (w :: w_1 :: [nw k, nw a, nw z, nw x, nw e]))) PM.throw).seqS fun x =>
            (Nm.l_sc_num p.C (x.getD 1 0)).call (fun w => if w = 18446744073709551615 then PM.pure (SR.retv 0) else PM.popS List.tail ((Nm.l_sc_nop p.C (x.getD 2 0) (x.getD 0 0) w).call (fun w => PM.pure (SR.retv w)) PM.throw)) PM.throw)) PM.throw)) PM.throw)
        Q X s2 := fun {s2 g2 Q} hb h2' u2 hQ => by
      obtain ⟨-, _, y1, _, -, a2, -, -, a5, -⟩ := h2'.inv.rdApp hC (u2.D _ _ h1)
      refine wp_ev a2 (cFc h2' (fun hc => (ih _ hc).whnf R op t hG _ _ y1 Z h2'.dc a5 hE.app.1.app.2) fun s3 g3 r C h3' u3 d1 d2 d3 d4 => wp_popS ?_)
      refine cNum K h3' d1 fun w s4 h4' hw => wp_ite (fun _ => wp_pure (hQ _ _ <| no h4' (u2.trans u3))) fun q3 => ?_
      obtain ⟨n, rfl, n1, n2⟩ := hw.resolve_left q3
      have u3 := u2.trans u3
      obtain ⟨-, _, y2, _, -, b2', -, -, b5, -⟩ := h4'.inv.rdApp hC (u3.D _ _ he)
      refine wp_ev b2' (wp_popS (wp_seqS (cFc h4' (fun hc => (ih _ hc).whnf R op t hG _ _ y2 Y h4'.dc b5 hE.app.2) fun s5 g5 r5 C5 h5' u5 f1 f2 f3 f4 => wp_pure ?_)))
      refine cNum K h5' f1 fun w s6 h6' hw => wp_ite (fun _ => wp_pure (hQ _ _ <| no h6' (u3.trans u5))) fun q3 => wp_popS ?_
      obtain ⟨n', rfl, n1', n2'⟩ := hw.resolve_left q3
      refine wp_callN h6'.clk (fun _ => sc_nop_wp K.hY K.hS K.hT hc K.hφ h6'.dec k14 n1 n1') fun w s7 _ ⟨rr, o1, g7, r7, e1, e2, h7, u7⟩ => wp_pure (hQ _ _ ?_)
      obtain ⟨l1', l2'⟩ := nop_lf o1
      refine ⟨g7, h7, (u3.trans u5).trans u7, .inr ⟨r7, e1, _, e2, ?_, fun l hl => (by rw [l1'] at hl; exact nomatch hl), l2'⟩⟩
      rw [z3]; exact .natOp (nops_mem k k14) d2 n2 f2 n2' o1 (nop_res k14 o1 ((K.hT.lit _ _ hA1.inv).1 q2) hb)
    refine wp_ite (fun q => wp_pure (go (fun c => absurd q (by
      rcases c with rfl | rfl
      · show ¬ ((if (4 : W) = 4 then 1 else 0) ||| (if (4 : W) = 5 then 1 else 0) : W) = 0; decide
      · show ¬ ((if (5 : W) = 4 then 1 else 0) ||| (if (5 : W) = 5 then 1 else 0) : W) = 0; decide)) hA1 (Up.refl _) fun _ _ h => h)) fun _ => ?_
    exact wp_nx hc hA1 (K.hT.nb X _ g K.hY hA1.dec.inv (K.hφ.same hA1.dec.ffi)) fun w s2 g2 h2' u2 b => wp_ite (fun _ => wp_pure (no h2' u2)) fun q => wp_pure (go (fun _ => b q) h2' u2 fun _ _ h => h)

theorem step_eqargs (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (hG : Cg R op t) (s : St σ) (g : Gs) (a b : Nat) (A B : Expr) (hA : At p R φ N s g) (ha : g.D a = some A) (hb : g.D b = some B) (sa : Sb op A) (sb : Sb op B) (hl : A.getAppArgs.length = B.getAppArgs.length) :
    wp (Nm.l_sc_eqargs p.C (nw a) (nw b)) (Bo p R φ N g (Der p.env (.cv A.getAppFn B.getAppFn) → Der p.env (.cv A B))) X s := by
  have hC := K.hY.dm
  have a32 := hA.inv.rows.lt32 ha; have b32 := hA.inv.rows.lt32 hb
  show wp (if nw a = nw b then PM.pure 1 else _) _ _ _
  fds K.ctx
  refine wp_ite (fun q => wp_pure ⟨g, hA, Up.refl _, fun _ _ => ?_⟩) fun _ => ?_
  · obtain rfl := (nw_iff (by omega) (by omega)).1 q
    cases Option.some.inj (ha.symm.trans hb); exact .cvRefl
  obtain ⟨tg, t1, r1, r2, -⟩ := hA.inv.tag hC ha
  refine wp_ev r1 (wp_ite (fun q => wp_pure ⟨g, hA, Up.refl _, fun _ h => ?_⟩) fun q => ?_)
  · have n1 := args_none (e := A) fun c => q (by rw [r2.2 c]; rfl)
    rw [n1.1, List.length_nil] at hl
    have n2 := args_none (e := B) fun ⟨F, Y, c⟩ => by rw [c, args_app] at hl; omega
    rwa [n1.2, n2.2] at h
  obtain ⟨F, Y, rfl⟩ := r2.1 ((tgt t1 (by decide)).1 (Classical.not_not.1 q))
  obtain ⟨G, Z, rfl⟩ : ∃ G Z, B = .app G Z := Classical.byContradiction fun c => by rw [(args_none c).1, args_app, List.length_nil] at hl; omega
  rw [args_app, args_app] at hl
  obtain ⟨-, f1, _, _, x1, -, -, x4, -⟩ := hA.inv.rdApp hC ha
  obtain ⟨-, f2, _, _, y1, -, -, y4, -⟩ := hA.inv.rdApp hC hb
  have l1 := hA.inv.rows.lt32 x4; have l2 := hA.inv.rows.lt32 y4
  have go : ∀ (s1 : St σ) (g1 : Gs), At p R φ N s1 g1 → Up g g1 → (Der p.env (.cv F.getAppFn G.getAppFn) → Der p.env (.cv F G)) →
      wp (PM.ev (fun s => ld32 p.C s.mem (nw a + 4)) fun v => PM.ev (fun s => ld32 p.C s.mem (nw b + 4)) fun v_2 => if v = v_2 then PM.pure (SR.retv 1) else
        PM.ev (fun s => ld32 p.C s.mem (nw a + 4)) fun y => PM.ev (fun s => ld32 p.C s.mem (nw b + 4)) fun y_1 => (Nm.l_sc_eq p.C y y_1).call (fun w => PM.pure (SR.retv w)) PM.throw)
        (retQ (Bo p R φ N g (Der p.env (.cv (Expr.app F Y).getAppFn (Expr.app G Z).getAppFn) → Der p.env (.cv (.app F Y) (.app G Z))))) X s1 := fun s1 g1 h1 u1 ok => by
    obtain ⟨-, _, z1, _, -, x2, -, -, x5, -⟩ := h1.inv.rdApp hC (u1.D _ _ ha)
    obtain ⟨-, _, z2, _, -, y2, -, -, y5, -⟩ := h1.inv.rdApp hC (u1.D _ _ hb)
    have l1 := h1.inv.rows.lt32 x5; have l2 := h1.inv.rows.lt32 y5
    refine wp_ev x2 (wp_ev y2 (wp_ite (fun q => wp_pure ⟨g1, h1, u1, fun _ h => ?_⟩) fun _ => wp_ev x2 (wp_ev y2 ?_)))
    · obtain rfl := (nw_iff (by omega) (by omega)).1 q
      cases Option.some.inj (x5.symm.trans y5); exact .cvApp (ok h) .cvRefl
    · exact cBo h1 (fun hc => (ih _ hc).eq R op t hG _ _ z1 z2 Y Z h1.dc x5 y5 sa.app.2 sb.app.2) fun w s2 g2 h2 u2 ok2 => wp_pure ⟨g2, h2, u1.trans u2, fun q h => .cvApp (ok h) (ok2 q)⟩
  refine wp_ev x1 (wp_ev y1 (wp_retS (wp_seqS (wp_ite (fun _ => ?_) fun q => wp_pure (go s g hA (Up.refl _) fun _ => ?_)))))
  rotate_left
  · obtain rfl := (nw_iff (by omega) (by omega)).1 (Classical.not_not.1 q)
    cases Option.some.inj (x4.symm.trans y4); exact .cvRefl
  obtain ⟨tf, t2, r3, r4, -⟩ := hA.inv.tag hC x4
  refine wp_ev r3 (wp_ite (fun _ => wp_popS ?_) fun q => wp_pure (go s g hA (Up.refl _) fun h => ?_))
  · exact cBo hA (fun hc => (ih _ hc).eqargs R op t hG _ _ f1 f2 F G hA.dc x4 y4 sa.app.1 sb.app.1 (by omega)) fun w s1 g1 h1 u1 ok => wp_ite (fun _ => wp_pure (Bo.no h1 u1)) fun q => wp_pure (go s1 g1 h1 u1 (ok q))
  · have n1 := args_none (e := F) fun c => q (by rw [r4.2 c]; rfl)
    have n2 := args_none (e := G) fun ⟨F', Y', c⟩ => by rw [c, args_app, n1.1, List.length_nil] at hl; omega
    rwa [n1.2, n2.2] at h

theorem step_inf (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (hG : Cg R op t) (s : St σ) (g : Gs) (e : Nat) (E : Expr) (f : Bool) (hA : At p R φ N s g) (he : g.D e = some E) (hE : Sb op E) : wp (Nm.l_sc_inf p.C (nw e) (fw f)) (Fc p R φ N g E (.ty f E ·)) X s := by
  have hC := K.hY.dm
  have hc := hG.cl.cla.clo
  have n0 : N0 = 2147483648 := rfl
  have cn : ∀ j, col j = 246960621568 + j := fun _ => rfl
  have hr' := (hA.inv.rows.Rng he).ad
  have ha : (246960621568 : W) + nw e = nw (col e + 0) := by
    rw [show (246960621568 : W) = nw 246960621568 from rfl, nw_add, cn]; rfl
  show wp (PM.ev _ _) _ _ _
  fds K.ctx
  have v32 := rd_lt s.mem (col e)
  have ce := hA.inv.cells.at_ _ _ he
  refine wp_ev (hA.inv.cw hC he).1.1 (wp_ite (fun q => ?_) fun q => wp_pure ?_)
  rotate_left
  · have q : N0 ≤ rd s.mem (col e) := Nat.not_lt.1 fun c => q (by
      apply nw_eq; rw [BitVec.toNat_ushiftRight, nw64 (by omega), Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega)])
    exact ⟨g, _, rfl, (ce.ty1 hE.1 q).imp LeavesSub.rfl' fun _ _ _ d => (by cases f; exact .tyIo d; exact d), hA, Up.refl _⟩
  have q : rd s.mem (col e) < N0 := by
    have := congrArg BitVec.toNat q
    rw [BitVec.toNat_ushiftRight, nw64 (by omega), Nat.shiftRight_eq_div_pow] at this
    have : rd s.mem (col e) / 2 ^ 31 = 0 := this
    omega
  refine wp_ite (fun _ => ?_) fun q2 => wp_pure ?_
  rotate_left
  · have q3 : rd s.mem (col e) ≠ 0 ∧ fw f = 0 := ⟨fun c => q2 (by rw [c, ite_eq_right (show ¬ (nw 0 ≠ 0) from fun h => h rfl)]; exact BitVec.zero_and), Classical.byContradiction fun c => q2 (by rw [ite_eq_right c]; exact BitVec.and_zero)⟩
    have hf : f = false := by cases f; rfl; exact absurd q3.2 (by decide)
    subst hf
    refine ⟨g, _, ?_, ce.ty0 hE.1 q3.1 q, hA, Up.refl _⟩
    rw [show (2147483648 : W) = nw (2 ^ 31 * 1) from rfl, nw_or (by omega) (by decide)]
  refine wp_retS (wp_seqS (cFc hA (fun hc => (ih _ hc).inf1 R op t hG _ _ e E f hA.dc he hE) fun s1 g1 r C h1 u1 c1 c2 c3 c4 => wp_pure (wp_popS (wp_seqS ?_))))
  have rr := h1.inv.rows.Rng c1; have rr' := rr.ad; unfold Rng at rr
  have fin : ∀ (v : List W) (w : Nat), v.getD 2 0 = nw e → v.getD 1 0 = nw r → v.getD 0 0 = nw w → Wrt p.env g1.D E 0 w → (Big 0 w → N1 ≤ r) → wp (((Nm.l_sc_keep p.C (246960621568 + v.getD 2 0) (v.getD 2 0) (v.getD 1 0) (v.getD 0 0)).call (fun _ => PM.pure (SR.norm v)) PM.throw).seqS fun x => PM.pure (SR.retv (x.getD 1 0)))
      (popQ List.tail (retQ (Fc p R φ N g E (.ty f E ·)))) X s1 := fun v w v2 v1 v0 hw hb => by
    rw [v2, v1, v0, ha]
    refine wp_seqS (wp_callN h1.clk (fun _ => sc_keep_wp (o := 0) K.hY h1.dec.inv (K.hφ.same h1.dec.ffi) (u1.D _ _ he) hw (fun c => absurd c (by decide)) (fun _ => hE.1) rr'.1 hb) ?_)
    rintro w s' hcl ⟨k1, k2, k3⟩
    exact wp_pure (wp_pure ⟨g1, r, v1, ⟨C, c1, c2, c3, c4⟩, ⟨k1, hc _ _ _ _ h1.r k2, by rw [k3]; exact h1.ffi, hcl⟩, u1⟩)
  cases f with
  | false =>
    refine wp_pos rfl (wp_pure (fin [nw r - 2147483648, nw r, nw e, fw false] (r - N0) rfl rfl ?_ ⟨.inl rfl, by omega, fun _ c => by omega, fun _ _ _ => ?_, fun c => absurd c (by decide), fun c => by omega⟩ fun c => ?_))
    · show nw r - 2147483648 = _
      rw [show (2147483648 : W) = nw N0 from rfl, nw_sub (by omega) (by omega)]
    · rw [Nat.sub_add_cancel rr.1]; exact ⟨C, c1, c2, c3, c4⟩
    · have n1 : N1 = 4026531840 := rfl
      rcases c with c | ⟨-, c, -⟩ <;> omega
  | true =>
    refine wp_neg (show ¬ ((1 : W) = 0) by decide) (wp_pure (fin [nw r, nw r, nw e, fw true] r rfl rfl rfl ⟨.inl rfl, rr'.1, fun _ _ => ⟨C, c1, c2, c3, c4⟩, fun _ _ c => by omega, fun c => absurd c (by decide), fun c => by omega⟩ fun c => ?_))
    rcases c with c | ⟨-, c, c2⟩ <;> omega

theorem step_eq (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (hG : Cg R op t) (s : St σ) (g : Gs) (a b : Nat) (A B : Expr) (hA : At p R φ N s g) (ha : g.D a = some A) (hb : g.D b = some B) (sa : Sb op A) (sb : Sb op B) : wp (Nm.l_sc_eq p.C (nw a) (nw b)) (Bo p R φ N g (Der p.env (.cv A B))) X s := by
  have hC := K.hY.dm
  have hc := hG.cl.cla.clo
  have a32 := hA.inv.rows.lt32 ha; have b32 := hA.inv.rows.lt32 hb
  have a0 := (hA.inv.lt_sn ha).1; have b0 := (hA.inv.lt_sn hb).1
  show wp (if nw a = nw b then PM.pure 1 else _) _ _ _
  fds K.ctx
  refine wp_ite (fun q => wp_pure ⟨g, hA, Up.refl _, fun _ => ?_⟩) fun _ => wp_retS (wp_seqS (cTick K hc hA fun _ s1 hA => wp_pure ?_))
  · obtain rfl := (nw_iff (by omega) (by omega)).1 q
    cases Option.some.inj (ha.symm.trans hb); exact .cvRefl
  obtain ⟨tg, x, x', x'', r, t1, a1, b1, -, r1, r2, -⟩ := hA.inv.dec hC ha
  obtain ⟨tg', y, y', y'', r', t1', a1', b1', -, r1', r2', -⟩ := hA.inv.dec hC hb
  refine wp_ev r1 (wp_ev r1' (wp_popS (wp_seqS ?_)))
  have rest : wp (PM.pure (SR.norm [nw tg', nw tg, nw a, nw b])) (seqQ (fun x : List W => (if x.getD 1 0 &&& x.getD 0 0 &&& 8 = 0 then PM.pure (SR.norm x) else
      if ((if x.getD 1 0 ≤ 11 then 1 else 0) &&& if x.getD 0 0 ≤ 11 then 1 else 0 : W) = 0 then PM.pure (SR.norm x) else PM.pure (SR.retv 0)).seqS fun x =>
        PM.popS List.tail ((if x.getD 3 0 < x.getD 2 0 then PM.pure (SR.norm ((x.getD 3 0 <<< (32 : Nat) ||| x.getD 2 0) :: x)) else PM.pure (SR.norm ((x.getD 2 0 <<< (32 : Nat) ||| x.getD 3 0) :: x))).seqS fun x =>
          ((Nm.l_tab_get p.C 68720001344 (x.getD 0 0)).call (fun w => if w = 0 then PM.pure (SR.norm x) else PM.pure (SR.retv (w - 1))) PM.throw).seqS fun x =>
            (Nm.l_sc_eq1 p.C (x.getD 3 0) (x.getD 4 0)).call (fun w => PM.popS List.tail (((Nm.l_tab_put p.C 68720001344 (x.getD 0 0) (w + 1)).call (fun _ => PM.pure (SR.norm (w :: x))) PM.throw).seqS fun x => PM.pure (SR.retv (x.getD 0 0)))) PM.throw))
      (popQ (fun vs : List W => vs.tail.tail) (retQ (Bo p R φ N g (Der p.env (.cv A B))))) X) X s1 := by
    have key : ∀ {c d : Nat} {C D : Expr}, g.D c = some C → g.D d = some D → c < 2 ^ 32 ∧ 0 < c → d < 2 ^ 32 → (Der p.env (.cv C D) → Der p.env (.cv A B)) → (Der p.env (.cv A B) → Der p.env (.cv C D)) →
        wp (((Nm.l_tab_get p.C 68720001344 (nw (d + 2 ^ 32 * c))).call (fun w => if w = 0 then PM.pure (SR.norm [nw (d + 2 ^ 32 * c), nw tg', nw tg, nw a, nw b]) else PM.pure (SR.retv (w - 1))) PM.throw).seqS fun x =>
            (Nm.l_sc_eq1 p.C (x.getD 3 0) (x.getD 4 0)).call (fun w => PM.popS List.tail (((Nm.l_tab_put p.C 68720001344 (x.getD 0 0) (w + 1)).call (fun _ => PM.pure (SR.norm (w :: x))) PM.throw).seqS fun x => PM.pure (SR.retv (x.getD 0 0)))) PM.throw)
          (popQ List.tail (popQ (fun vs : List W => vs.tail.tail) (retQ (Bo p R φ N g (Der p.env (.cv A B)))))) X s1 := fun {c d C D} hc' hd hcl hdl i1 i2 => by
      refine wp_seqS (scp_get_wp K.hY hA hcl hdl hc' hd fun w s2 h2 hw => wp_ite (fun _ => wp_pure ?_) fun q => wp_pure ⟨g, h2, Up.refl _, fun q2 => i1 (hw q fun c => q2 (by rw [c]; rfl))⟩)
      refine cBo h2 (fun hc => (ih _ hc).eq1 R op t hG _ _ a b A B h2.dc ha hb sa sb) fun w s3 g3 h3 u3 ok => wp_popS (wp_seqS ?_)
      exact scp_put_wp K.hY hc K.hφ h3 hcl hdl (u3.D _ _ hc') (u3.D _ _ hd) (fun q => i2 (ok q)) fun _ s4 h4 => wp_pure (wp_pure ⟨g3, h4, u3, ok⟩)
    have r2 : wp (PM.popS List.tail ((if nw b < nw a then PM.pure (SR.norm [nw b <<< (32 : Nat) ||| nw a, nw tg', nw tg, nw a, nw b]) else PM.pure (SR.norm [nw a <<< (32 : Nat) ||| nw b, nw tg', nw tg, nw a, nw b])).seqS fun x =>
          ((Nm.l_tab_get p.C 68720001344 (x.getD 0 0)).call (fun w => if w = 0 then PM.pure (SR.norm x) else PM.pure (SR.retv (w - 1))) PM.throw).seqS fun x =>
            (Nm.l_sc_eq1 p.C (x.getD 3 0) (x.getD 4 0)).call (fun w => PM.popS List.tail (((Nm.l_tab_put p.C 68720001344 (x.getD 0 0) (w + 1)).call (fun _ => PM.pure (SR.norm (w :: x))) PM.throw).seqS fun x => PM.pure (SR.retv (x.getD 0 0)))) PM.throw))
        (popQ (fun vs : List W => vs.tail.tail) (retQ (Bo p R φ N g (Der p.env (.cv A B))))) X s1 := by
      rw [shl_or a32 (by omega), shl_or b32 (by omega)]
      refine wp_popS (wp_seqS (wp_ite (fun _ => wp_pure ?_) fun _ => wp_pure ?_))
      · exact key hb ha ⟨b32, by omega⟩ a32 .cvSymm .cvSymm
      · exact key ha hb ⟨a32, by omega⟩ b32 id id
    refine wp_pure (wp_seqS (wp_ite (fun _ => wp_pure r2) fun _ => wp_ite (fun _ => wp_pure r2) fun _ => wp_pure (Bo.no hA (Up.refl _))))
  refine wp_ite (fun q => wp_ite (fun q2 => ?_) fun _ => wp_pos (by rw [nw64 (by omega)]; exact r.t64) (wp_ite (fun _ => rest) fun q2 => ?_)) fun _ => rest
  · obtain rfl := (tgt t1 (by decide)).1 q2
    obtain rfl := (tgt t1' (by decide)).1 q.symm
    cases r with | sort l1 => cases r' with | sort l2 =>
    exact wp_ev r2 (wp_ev r2' (wp_nx hc hA (K.hS.le X _ g x y K.hY hA.dec.inv (K.hφ.same hA.dec.ffi) l1 l2) fun w s2 g2 h2 u2 ok => wp_pure ⟨g2, h2, u2, fun q => .cvSort (ok q)⟩))
  · have q3 : tg = 5 ∨ tg = 6 := Classical.byContradiction fun c => q2 ((tag56 r.t64).2 (not_or.1 c))
    exact cBo hA (fun hc => (ih _ hc).eqb R op t hG _ _ a b tg A B hA.dc ha hb sa sb q3) fun w s2 g2 h2 u2 ok => wp_pure ⟨g2, h2, u2, ok⟩

end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.step_nat
#print axioms ConPanqueque.Lift.Sh.step_eqargs
#print axioms ConPanqueque.Lift.Sh.step_inf
#print axioms ConPanqueque.Lift.Sh.step_eq
