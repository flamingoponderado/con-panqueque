import ConPanqueque.Lift.Checker.ShG13

/-!
# the group: the major premise of a recursor

`sc_etaf`: a term as the application of the constructor of its structure.  `sc_major`: the major premise in the form of a
constructor application.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

section
variable {σ α : Type} {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop} {op vs : List Nat} {t : Nat} {m0 mc : W → W} {g0 gc : Gs}

/-- A word of the row of a constant, whatever the constant is. -/
theorem cnw (hC : Dm p.C) {m : W → W} {g : Gs} {c w r : Nat} (h : CnR p m g c w r) (o : Nat) (h4 : o % 4 = 0) (h1 : o < 128) : ∃ z, ld32 p.C m (94489280512 + nw w <<< (7 : Nat) + nw o) = some (nw z) ∧ z < 2 ^ 32 := by
  have := h.lt
  refine ⟨_, ?_, rd_lt m (94489280512 + 128 * w + o)⟩
  rw [nw_shl (by omega), show (94489280512 : W) = nw 94489280512 from rfl, nw_add, nw_add]
  exact ld32_rd hC (by omega) (by omega) (by omega)

theorem NstA.args {m : W → W} {g : Gs} {b : Nat} {as : List Expr} (h : NstA m0 g0 t vs mc gc m g) (hv : Args mc gc.D b as) : Args m g.D b as :=
  hv.mono h.up.D fun k h1 h2 => h.all k (by have := hv.2.1; omega) (by have := hv.2.2.1; omega)

theorem At.all {s : St σ} {g : Gs} (h : At p (Nst m0 g0 t vs s.mem g) φ N s g) : At p (NstA m0 g0 t vs s.mem g) φ N s g := ⟨h.inv, ⟨h.r, fun _ _ _ => rfl⟩, h.ffi, h.clk⟩

theorem proj_lf {S : Name} {i : Nat} {E : Expr} : LeavesSub (.proj S i E) E := fun l q => by rwa [Expr.fvarLeaves] at q

theorem etaProjs_succ (T : Name) (b : Expr) (j : Nat) : etaProjs T b (j + 1) = etaProjs T b j ++ [.proj T j b] := by
  unfold etaProjs; rw [List.range_succ, List.map_append]; rfl

theorem etaf_ok {E : Expr} (h0 : NM.rng E = 0) {c : Name} {us : List Level} {ps : List Expr} (hp : ∀ x ∈ ps, NM.rng x = 0 ∧ LeavesSub x E) (T : Name) (n : Nat) :
    LeavesSub (Expr.mkAppN (.const c us) (ps ++ etaProjs T E n)) E ∧ NM.rng (Expr.mkAppN (.const c us) (ps ++ etaProjs T E n)) = 0 := by
  have h : ∀ x ∈ ps ++ etaProjs T E n, NM.rng x = 0 ∧ LeavesSub x E := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact hp x hx
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      exact ⟨h0, proj_lf⟩
  exact ⟨leaves_mkAppN (lvs0 rfl) fun x hx => (h x hx).2, rng_mkAppN rfl fun x hx => (h x hx).1⟩

end

section
variable {σ : Type} {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop} {op : List Nat} {t : Nat}

theorem lps32 (hT : Cts σ p) {m : W → W} {g : Gs} (h : Inv p m g) {q : Nat} {ps : List Name} (h1 : Lvl.NmL p.C m g.A q ps) : ps.length < 2 ^ 32 := by
  obtain ⟨_, -, -, ln, _⟩ := hT.ln _ _ h _ _ h1; omega

/-- **`sc_etaf`** -/
theorem step_etaf (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (hG : Cg R op t) (s : St σ) (g : Gs) (rec e : Nat) (E : Expr) (cv : ConstantVal) (mI rP : Nat) (isK : Bool) (rl : RecRule) (hA : At p R φ N s g) (he : g.D e = some E) (hE : Sb op E)
    (hr : rec < 2 ^ 27) (hf : p.env.find? (g.A.name rec) = some (.recInfo cv mI rP isK [rl])) : wp (Nm.l_sc_etaf p.C (nw rec) (nw e)) (FcO p R φ N g E (.rds E ·)) X s := by
  have hC := K.hY.dm
  have tk := hG.ok
  have hcR := hG.cl.cla.clo
  have e32 := hA.inv.rows.lt32 he
  show wp (PM.ev _ _) _ _ _
  fds K.ctx
  obtain ⟨Rl, row⟩ := K.hT.row
  have no : ∀ {s' : St σ} {g' : Gs}, At p R φ N s' g' → Up g g' → FcO p R φ N g E (.rds E ·) 0 s' := fun h u => ⟨_, h, u, .inl rfl⟩
  obtain ⟨w0, hw0⟩ := row _ _ hA.inv rec hr
  obtain ⟨-, -, -, -, r72, -, r0, rr⟩ := hw0.recu _ _ _ _ _ hf
  obtain ⟨c, c0, c27, cn⟩ := (rr 0 rl rfl).ctor
  rw [Nat.add_zero] at c0
  obtain ⟨w, hw⟩ := row _ _ hA.inv c c27
  obtain ⟨i, c44, i32⟩ := cnw hC hw 44 (by decide) (by decide)
  refine wp_ev hw0.ix (wp_ev r72 (wp_ev c0 (wp_ev hw.ix (wp_ev c44 (wp_ev hw.ix (wp_ev hw.kd (wp_ite (fun _ => wp_pure (no hA (Up.refl _))) fun q => ?_)))))))
  obtain ⟨cvc, nP, nF, T, hct⟩ := kind_ctor ((kindW (by decide)).1 (Classical.not_not.1 q))
  obtain ⟨-, -, i', -, -, c44', i27, iT⟩ := hw.ctor _ _ _ _ hct
  obtain rfl : i = i' := (nw_iff (by omega) (by omega)).1 (Option.some.inj (c44.symm.trans c44'))
  subst iT
  obtain ⟨w2, hw2⟩ := row _ _ hA.inv i i27
  refine wp_ev hw2.ix (wp_ev hw2.kd (wp_ite (fun _ => wp_pure (no hA (Up.refl _))) fun q => ?_))
  obtain ⟨cvT, caps, hind⟩ := kind_ind ((kindW (by decide)).1 (Classical.not_not.1 q))
  obtain ⟨fl, f1, f2, -, f3⟩ := hw2.fl
  refine wp_ev hw2.ix (wp_ev f1 (wp_ite (fun _ => wp_pure (no hA (Up.refl _))) fun q => ?_))
  have q := Classical.not_not.1 q
  have f16 : fl &&& 16 ≠ 0 := fun c => absurd (show (2 ||| 16 : W) &&& 16 = 0 by rw [← q, BitVec.and_assoc]; exact c) (by decide)
  have fl2 : fl &&& 2 ≠ 0 := fun c => absurd (show (2 ||| 16 : W) &&& 2 = 0 by rw [← q, BitVec.and_assoc]; exact c) (by decide)
  have heta : caps.eta = true := by cases h : caps.eta with
    | true => rfl
    | false => exact absurd ((f3 _ _ hind).2.2 h) fl2
  obtain ⟨tb, htb⟩ := f2 f16
  obtain ⟨np32, nf32, tc, ql, o, t80, tc27, tcn, -⟩ := hw2.tbl tb htb
  refine wp_ev hw2.ix (wp_ev t80 (wp_ite (fun _ => wp_pure (no hA (Up.refl _))) fun q => ?_))
  obtain rfl : c = tc := ((nw_iff (by omega) (by omega)).1 (Classical.not_not.1 q)).symm
  obtain ⟨q1, _, _, _, g1, g2, -⟩ := hw.gen _ hct
  obtain ⟨q2, _, _, _, g3, g4, -⟩ := hw2.gen _ hind
  refine wp_ev hw.ix (wp_ev g1 (wp_ev hw2.ix (wp_ev g3 (wp_ite (fun _ => wp_pure (no hA (Up.refl _))) fun q => wp_retS ?_))))
  have hlp : cvc.levelParams = cvT.levelParams := names_eq K.hT hA.inv g2 g4 (Classical.not_not.1 q)
  refine cFc hA (fun hc => (ih _ hc).inf R op t hG _ _ e E false hA.dc he hE) fun s1 g1 z1 C1 h1 u1 c1 c2 c3 c4 => wp_popS ?_
  refine cFc h1 (fun hc => (ih _ hc).whnf R op t hG _ _ z1 C1 h1.dc c1 (hE.sub c4 c3)) fun s2 g2' z2 C2 h2 u2 d1 d2 d3 d4 => wp_popS ?_
  refine wp_callN h2.clk (fun _ => sc_hd_wp K.hY h2.dec d1) ?_
  rintro _ _ hcl ⟨rfl, h', rfl, hh'⟩
  have h2 := h2.dec
  revert h2 hcl; generalize s2.dec = s2; intro hcl h2
  have u := u1.trans u2
  have nm : g2'.A.name = g.A.name := u.A.name
  obtain ⟨tg', y1, l2, _, r', t1', a1', b1', -, r1', r2', r3', -⟩ := h2.inv.dec hC hh'
  refine wp_ev r1' (wp_ite (fun _ => wp_pure (no h2 u)) fun q => ?_)
  obtain rfl := (tgt t1' (by decide)).1 (Classical.not_not.1 q)
  generalize hf' : C2.getAppFn = F' at hh' r'
  cases r' with | const k2 n2 =>
  refine wp_ev r2' (wp_ite (fun _ => wp_pure (no h2 u)) fun q => ?_)
  obtain rfl := (nw_iff (by omega) (by omega)).1 (Classical.not_not.1 q)
  obtain ⟨ll1, ll2⟩ := K.hT.ll _ _ h2.inv _ n2
  obtain ⟨w4, hw4⟩ := row _ _ h2.inv y1 i27
  obtain ⟨_, _, _, _, m1, m2, m3, -⟩ := hw4.gen _ (by rw [nm]; exact hind)
  refine wp_ev r3' (wp_ev ll1 (wp_ev hw4.ix (wp_ev m3 (wp_ite (fun _ => wp_pure (no h2 u)) fun q => ?_))))
  have l28 : cvT.levelParams.length < 2 ^ 32 := lps32 K.hT h2.inv m2
  have e1 : (g2'.A.lvls l2).length = cvT.levelParams.length := (nw_iff (by omega) (by omega)).1 (Classical.not_not.1 q)
  refine wp_ev (ld_top K hG h2.r) (wp_popS (args1_wp K hG h2 d1 fun s3 h3 ar len => ?_))
  have bk := fun {s' g'} (h : At p (NstA s2.mem g2' t [] s3.mem g2') φ N s' g') => (back_at K hG h2 h.nst)
  have h3 := h3.all
  obtain ⟨w5, hw5⟩ := row _ _ h3.inv y1 i27
  obtain ⟨-, -, _, _, _, -, -, -, t84, -⟩ := hw5.tbl tb (by rw [nm]; exact htb)
  refine wp_ev hw5.ix (wp_ev t84 (wp_ite (fun _ => wp_pure (no (bk h3).1 u)) fun q => ?_))
  have hn : C2.getAppArgs.length = tb.numParams := (nw_iff (by omega) (by omega)).1 (Classical.not_not.1 q)
  obtain ⟨-, x1, x2, -, i3, -, x4, -, -, x5⟩ := h3.inv.rdConst hC hh'
  have psE : ∀ x ∈ C2.getAppArgs, NM.rng x = 0 ∧ LeavesSub x E := fun x hx => ⟨(rng_args d4).2 _ hx, LeavesSub.trans' (leaves_args _ hx) (LeavesSub.trans' d3 c3)⟩
  have okS := (K.hS.ok _ _ h3.inv).2.2.1
  refine wp_ev i3 (wp_popS (wp_mk NstA.cla.clo h3 (mkConst_wp K.hY K.hS h3.dec.inv (K.hφ.same h3.dec.ffi) c27 x4 (by omega)) ?_))
  rintro _ s4 ⟨g4', f0, rfl, n1, h4, u4⟩
  have nm4 : g4'.A.name = g.A.name := u4.A.name.trans nm
  rw [show g2'.A.name c = g.A.name c from congrFun nm c, ← x5] at n1
  generalize hus : g2'.A.lvls l2 = us at *
  have hl32 : C2.getAppArgs.length < 2 ^ 32 := by omega
  refine wp_popS (wp_sr (fun vs s' => ∃ k fab g', vs = [nw k, nw fab, nw C2.getAppArgs.length, nw t, nw h', nw z2, nw z1, nw y1, nw c, nw rec, nw e] ∧ At p (NstA s2.mem g2' t [] s3.mem g2') φ N s' g' ∧ Up g g' ∧ g'.D fab = some (Expr.mkAppN (.const (g.A.name c) us) C2.getAppArgs)) (fun _ _ => False) (by exact fun _ _ h => h.elim)
    (wp_while (fun vs s' => ∃ k fab g', k ≤ C2.getAppArgs.length ∧ vs = [nw k, nw fab, nw C2.getAppArgs.length, nw t, nw h', nw z2, nw z1, nw y1, nw c, nw rec, nw e] ∧ At p (NstA s2.mem g2' t [] s3.mem g2') φ N s' g' ∧ Up g g' ∧ g'.D fab = some (Expr.mkAppN (.const (g.A.name c) us) (C2.getAppArgs.take k))) ?_
      ⟨0, f0, g4', Nat.zero_le _, rfl, h4, u.trans u4, n1⟩) ?_)
  · rintro _ s5 ⟨k, fab, g5, k1, rfl, h5, u5, n5⟩
    refine ⟨if nw k < nw C2.getAppArgs.length then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
    · have : ¬ nw k < nw C2.getAppArgs.length := fun c => by rw [ite_eq_left c] at q; exact absurd q (by decide)
      rw [nw_lt (by omega) (by omega)] at this
      obtain rfl : k = C2.getAppArgs.length := by omega
      rw [List.take_length] at n5
      exact ⟨_, fab, g5, rfl, h5, u5, n5⟩
    have hk : k < C2.getAppArgs.length := (nw_lt (by omega) (by omega)).1 (Classical.byContradiction fun c => q (ite_eq_right c))
    have hget := List.getElem?_eq_getElem hk
    obtain ⟨a, a1, a2⟩ := (h5.dec.r.args ar).ld hC hget
    refine wp_ev a1 (wp_seqS (wp_mk NstA.cla.clo h5.dec (sc_mka_wp K.hY K.hS h5.dec.dec.inv (K.hφ.same h5.dec.dec.ffi) n5 a2) ?_))
    rintro _ s6 ⟨g6, r, rfl, n6, h6, u6⟩
    refine wp_pure (wp_pure ⟨k + 1, r, g6, hk, ?_, h6, u5.trans u6, by rw [mkAppN_take_succ _ _ hget]; exact n6⟩)
    show [nw k + 1, _, _, _, _, _, _, _, _, _, _] = _
    rw [show (nw k + 1 : W) = nw (k + 1) from nw_add k 1]
  clear h4 u4 n1 h3
  rintro _ s5 ⟨k, fab, g5, rfl, h5, u5, n5⟩
  refine wp_sr (fun vs s' => ∃ fab g', vs = [nw tb.numFields, nw fab, nw C2.getAppArgs.length, nw t, nw h', nw z2, nw z1, nw y1, nw c, nw rec, nw e] ∧ At p (NstA s2.mem g2' t [] s3.mem g2') φ N s' g' ∧ Up g g' ∧ g'.D fab = some (Expr.mkAppN (.const (g.A.name c) us) (C2.getAppArgs ++ etaProjs (g.A.name y1) E tb.numFields))) (fun _ _ => False) (by exact fun _ _ h => h.elim)
    (wp_while (fun vs s' => ∃ k fab g', k ≤ tb.numFields ∧ vs = [nw k, nw fab, nw C2.getAppArgs.length, nw t, nw h', nw z2, nw z1, nw y1, nw c, nw rec, nw e] ∧ At p (NstA s2.mem g2' t [] s3.mem g2') φ N s' g' ∧ Up g g' ∧ g'.D fab = some (Expr.mkAppN (.const (g.A.name c) us) (C2.getAppArgs ++ etaProjs (g.A.name y1) E k))) ?_
      ⟨0, fab, g5, Nat.zero_le _, rfl, h5, u5, by rw [show etaProjs (g.A.name y1) E 0 = [] from rfl, List.append_nil]; exact n5⟩) ?_
  · clear h5 u5 n5
    rintro _ s5 ⟨k, fab, g5, k1, rfl, h5, u5, n5⟩
    obtain ⟨w6, hw6⟩ := row _ _ h5.inv y1 i27
    obtain ⟨-, -, _, _, _, -, -, -, -, t88, -⟩ := hw6.tbl tb (by rw [u5.A.name]; exact htb)
    refine ⟨if nw k < nw tb.numFields then 1 else 0, ?_, fun q => ?_, fun q => ?_⟩
    · show ((((((ld32 p.C s5.mem (98784247808 + nw y1 <<< (2 : Nat))).bind _).bind _).bind _).bind _).bind _).bind _ = _
      rw [hw6.ix]
      show ((Flapjack.wordOpHOL Flapjack.BinOp.add [94489280512, nw w6 <<< (7 : Nat), 88]).bind (ld32 p.C s5.mem)).bind _ = _
      rw [show Flapjack.wordOpHOL Flapjack.BinOp.add [94489280512, nw w6 <<< (7 : Nat), 88] = some (94489280512 + nw w6 <<< (7 : Nat) + 88) by simp [Flapjack.wordOpHOL, Flapjack.wordOp, BitVec.add_assoc]]
      show (ld32 p.C s5.mem _).bind _ = _
      rw [t88]; rfl
    · have : ¬ nw k < nw tb.numFields := fun c => by rw [ite_eq_left c] at q; exact absurd q (by decide)
      rw [nw_lt (by omega) (by omega)] at this
      obtain rfl : k = tb.numFields := by omega
      exact ⟨fab, g5, rfl, h5, u5, n5⟩
    have hk : k < tb.numFields := (nw_lt (by omega) (by omega)).1 (Classical.byContradiction fun c => q (ite_eq_right c))
    refine wp_mk NstA.cla.clo h5.dec (mkProj_wp K.hY K.hS h5.dec.dec.inv (K.hφ.same h5.dec.dec.ffi) i27 (by omega) (u5.D _ _ he)) ?_
    rintro _ s6 ⟨g6, pj, rfl, n6, h6, u6⟩
    refine wp_popS (wp_seqS (wp_mk NstA.cla.clo h6 (sc_mka_wp K.hY K.hS h6.dec.inv (K.hφ.same h6.dec.ffi) (u6.D _ _ n5) n6) ?_))
    rintro _ s7 ⟨g7, r, rfl, n7, h7, u7⟩
    refine wp_pure (wp_pure ⟨k + 1, r, g7, hk, ?_, h7, (u5.trans u6).trans u7, ?_⟩)
    · show [nw k + 1, _, _, _, _, _, _, _, _, _, _] = _
      rw [show (nw k + 1 : W) = nw (k + 1) from nw_add k 1]
    · rw [show g5.A.name y1 = g.A.name y1 from congrFun u5.A.name y1] at n7
      rw [etaProjs_succ, ← List.append_assoc, Expr.mkAppN_append_one']; exact n7
  clear h5 u5 n5
  rintro _ s5 ⟨fab, g5, rfl, h5, u5, n5⟩
  have ok := etaf_ok (c := g.A.name c) (us := us) hE.1 psE (g.A.name y1) tb.numFields
  refine wp_pure ⟨g5, (bk h5).1, u5, .inr ⟨fab, rfl, _, n5, ?_, ok.1, ok.2⟩⟩
  rw [cn]
  refine .rescueEta hf (by rw [← cn]; exact hct) hind htb heta (tcn.symm.trans cn) hlp c2 (us := us) ?_ hn e1
  have hh : Expr.mkAppN (.const (g.A.name y1) us) C2.getAppArgs = C2 := by
    have := Expr.mkAppN_getApp C2
    rw [hf', nm] at this; exact this
  rw [hh]; exact d2

/-- **`sc_major`** -/
theorem step_major (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (hG : Cg R op t) (s : St σ) (g : Gs) (rec e : Nat) (E : Expr) (cv : ConstantVal) (mI rP : Nat) (isK : Bool) (rules : List RecRule) (hA : At p R φ N s g) (he : g.D e = some E) (hE : Sb op E)
    (hr : rec < 2 ^ 27) (hf : p.env.find? (g.A.name rec) = some (.recInfo cv mI rP isK rules)) : wp (Nm.l_sc_major p.C (nw rec) (nw e)) (Fc p R φ N g E (.rds E ·)) X s := by
  have hC := K.hY.dm
  have tk := hG.ok
  have hcR := hG.cl.cla.clo
  have bad : ∀ {s1 : St σ} {g1 : Gs} {R1 : (W → W) → Gs → Prop}, At p R1 φ N s1 g1 → X (nm [69, 114, 114]) 22 s1 := fun h => K.hY.ex _ _ _ h.inv (K.hφ.same h.ffi)
  have e32 := hA.inv.rows.lt32 he
  show wp (PM.retS _) _ _ _
  fds K.ctx
  obtain ⟨Rl, row⟩ := K.hT.row
  have me : ∀ {s' : St σ} {g' : Gs}, At p R φ N s' g' → Up g g' → Fc p R φ N g E (.rds E ·) (nw e) s' := fun h u => ⟨_, e, rfl, ⟨E, u.D _ _ he, .rdsOf .rdRefl, LeavesSub.rfl', hE.1⟩, h, u⟩
  refine wp_retS (wp_sr (fun vs s' => vs = [nw rec, nw e] ∧ At p R φ N s' g) _ (by exact fun _ _ h => h) ?_ ?_)
  · refine wp_callN hA.clk (fun _ => sc_isctor_wp K.hY K.hT hA.dec he) ?_
    rintro w s' hc ⟨h, -⟩
    have h : At p R φ N s' g := ⟨h.inv, h.r, h.ffi, hc⟩
    exact wp_ite (fun _ => wp_pure ⟨rfl, h⟩) fun _ => wp_pure (me h (Up.refl _))
  clear hA
  rintro _ s ⟨rfl, hA⟩
  obtain ⟨w0, hw0⟩ := row _ _ hA.inv rec hr
  obtain ⟨-, -, -, -, r72, r76, r0, rr⟩ := hw0.recu _ _ _ _ _ hf
  obtain ⟨fl, f1, -⟩ := hw0.fl
  generalize hone : (if nw rules.length = 1 then 1 else 0 : W) = one
  have hone' : one ≠ 0 → ∃ rl, rules = [rl] := fun q => by
    have q : nw rules.length = nw 1 := Classical.byContradiction fun c => q (by rw [← hone]; exact ite_eq_right c)
    exact List.length_eq_one_iff.1 ((nw_iff (by omega) (by decide)).1 q)
  refine wp_ev hw0.ix (wp_ev r76 (wp_ev hw0.ix (wp_ev f1 (wp_popS ?_))))
  simp only [hone]
  refine wp_sr (fun vs s' => ∃ g', vs = [one, nw rec, nw e] ∧ At p R φ N s' g' ∧ Up g g') _ (by exact fun _ _ h => h) ?_ ?_
  · refine wp_ite (fun _ => wp_pure ⟨g, rfl, hA, Up.refl _⟩) fun _ => ?_
    refine wp_sr (fun vs s' => ∃ g', vs = [one, nw rec, nw e] ∧ At p R φ N s' g' ∧ Up g g') _ (by exact fun _ _ h => h) ?_ ?_
    rotate_left
    · rintro _ s' ⟨g', rfl, h', u'⟩; exact wp_pure (me h' u')
    refine wp_ite (fun q => ?_) fun _ => wp_pure ⟨g, rfl, hA, Up.refl _⟩
    obtain ⟨rl, rfl⟩ : ∃ rl, rules = [rl] := List.length_eq_one_iff.1 ((nw_iff (b := 1) (by omega) (by decide)).1 q)
    obtain ⟨c, c0, c27, cn⟩ := (rr 0 rl rfl).ctor
    rw [Nat.add_zero] at c0
    refine wp_ev hw0.ix (wp_ev r72 (wp_ev c0 (wp_popS ?_)))
    refine cFc hA (fun hc => (ih _ hc).inf R op t hG _ _ e E false hA.dc he hE) fun s1 g1 z1 C1 h1 u1 c1 c2 c3 c4 => wp_popS ?_
    refine wp_sr (fun vs s' => ∃ g', vs = [nw z1, nw c, one, nw rec, nw e] ∧ At p R φ N s' g' ∧ Up g1 g' ∧ Irr p.env C1) (fun w s' => Fc p R φ N g E (.rds E ·) w s') (by exact fun _ _ h => h) ?_ ?_
    · refine cBo h1 (fun hc => (ih _ hc).isprop R op t hG _ _ z1 C1 h1.dc c1 (hE.sub c4 c3)) fun w s2 g2 h2 u2 ok => wp_ite (fun _ => wp_pure (me h2 (u1.trans u2))) fun q => wp_pure ⟨g2, ?_, h2, u2, ok q⟩
      rw [← hone]
    clear h1
    rintro _ s2 ⟨g2, rfl, h2, u2, sT, wT, i1, i2, i3⟩
    refine cFc h2 (fun hc => (ih _ hc).whnf R op t hG _ _ z1 C1 h2.dc (u2.D _ _ c1) (hE.sub c4 c3)) fun s3 g3 z2 C2 h3 u3 d1 d2 d3 d4 => wp_popS ?_
    refine wp_callN h3.clk (fun _ => sc_hd_wp K.hY h3.dec d1) ?_
    rintro _ _ hcl ⟨rfl, h', rfl, hh'⟩
    have h3 := h3.dec
    revert h3 hcl; generalize s3.dec = s3; intro hcl h3
    have u := (u1.trans u2).trans u3
    have nm : g3.A.name = g.A.name := u.A.name
    have go : ∀ {s' : St σ} {g' : Gs}, At p R φ N s' g' → Up g3 g' → ∃ g', [one, nw rec, nw e] = [one, nw rec, nw e] ∧ At p R φ N s' g' ∧ Up g g' := fun h h' => ⟨_, rfl, h, u.trans h'⟩
    obtain ⟨tg', y1, l2, _, r', t1', a1', b1', -, r1', r2', r3', -⟩ := h3.inv.dec hC hh'
    refine wp_ev r1' (wp_ite (fun q => ?_) fun _ => wp_pure (go h3 (Up.refl _)))
    obtain rfl := (tgt t1' (by decide)).1 q
    generalize hf' : C2.getAppFn = F' at hh' r'
    cases r' with | const k2 n2 =>
    obtain ⟨w, hw⟩ := row _ _ h3.inv c c27
    obtain ⟨i, x44, i32⟩ := cnw hC hw 44 (by decide) (by decide)
    obtain ⟨n16, x16, n32⟩ := cnw hC hw 16 (by decide) (by decide)
    obtain ⟨ll1, ll2⟩ := K.hT.ll _ _ h3.inv _ n2
    refine wp_ev r2' (wp_ev hw.ix (wp_ev x44 (wp_ite (fun _ => ?_) fun _ => wp_pure (go h3 (Up.refl _)))))
    refine wp_ev hw.ix (wp_ev x16 (wp_ev r3' (wp_ev ll1 (wp_ite (fun _ => ?_) fun _ => wp_pure (go h3 (Up.refl _))))))
    refine wp_ev (ld_top K hG h3.r) (wp_popS (args1_wp K hG h3 d1 fun s4 h4 ar len => ?_))
    have bk := fun {s' g'} (h : At p (NstA s3.mem g3 t [] s4.mem g3) φ N s' g') => (back_at K hG h3 h.nst)
    have h4 := h4.all
    obtain ⟨w5, hw5⟩ := row _ _ h4.inv c c27
    obtain ⟨np, x36, np32⟩ := cnw hC hw5 36 (by decide) (by decide)
    refine wp_ev hw5.ix (wp_ev x36 (wp_ite (fun q => ?_) fun _ => wp_pure (go (bk h4).1 (Up.refl _))))
    have hn : np ≤ C2.getAppArgs.length := (nw_le (by omega) (by omega)).1 q
    obtain ⟨-, x1, x2, -, j3, -, x4, -, -, x5⟩ := h4.inv.rdConst hC hh'
    have psE : ∀ x ∈ C2.getAppArgs, NM.rng x = 0 ∧ LeavesSub x E := fun x hx => ⟨(rng_args d4).2 _ hx, LeavesSub.trans' (leaves_args _ hx) (LeavesSub.trans' d3 c3)⟩
    have okS := (K.hS.ok _ _ h4.inv).2.2.1
    refine wp_ev j3 (wp_popS (wp_mk NstA.cla.clo h4 (mkConst_wp K.hY K.hS h4.dec.inv (K.hφ.same h4.dec.ffi) c27 x4 (by omega)) ?_))
    rintro _ s5 ⟨g5, f0, rfl, n1, h5, u5⟩
    rw [show g3.A.name c = g.A.name c from congrFun nm c, ← x5] at n1
    generalize hus : g3.A.lvls l2 = us at *
    refine wp_popS (wp_sr (fun vs s' => ∃ k fab g', vs = [nw k, nw fab, nw np, nw C2.getAppArgs.length, nw t, nw h', nw z2, nw z1, nw c, one, nw rec, nw e] ∧ At p (NstA s3.mem g3 t [] s4.mem g3) φ N s' g' ∧ Up g3 g' ∧ g'.D fab = some (Expr.mkAppN (.const (g.A.name c) us) (C2.getAppArgs.take np))) (fun _ _ => False) (by exact fun _ _ h => h.elim)
      (wp_while (fun vs s' => ∃ k fab g', k ≤ np ∧ vs = [nw k, nw fab, nw np, nw C2.getAppArgs.length, nw t, nw h', nw z2, nw z1, nw c, one, nw rec, nw e] ∧ At p (NstA s3.mem g3 t [] s4.mem g3) φ N s' g' ∧ Up g3 g' ∧ g'.D fab = some (Expr.mkAppN (.const (g.A.name c) us) (C2.getAppArgs.take k))) ?_
        ⟨0, f0, g5, Nat.zero_le _, by rw [← hone]; rfl, h5, u5, n1⟩) ?_)
    · rintro _ s6 ⟨k, fab, g6, k1, rfl, h6, u6, n6⟩
      refine ⟨if nw k < nw np then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
      · have : ¬ nw k < nw np := fun c => by rw [ite_eq_left c] at q; exact absurd q (by decide)
        rw [nw_lt (by omega) (by omega)] at this
        obtain rfl : k = np := by omega
        exact ⟨_, fab, g6, rfl, h6, u6, n6⟩
      have hk : k < np := (nw_lt (by omega) (by omega)).1 (Classical.byContradiction fun c => q (ite_eq_right c))
      have hget := List.getElem?_eq_getElem (show k < C2.getAppArgs.length by omega)
      obtain ⟨a, a1, a2⟩ := (h6.dec.r.args ar).ld hC hget
      refine wp_ev a1 (wp_seqS (wp_mk NstA.cla.clo h6.dec (sc_mka_wp K.hY K.hS h6.dec.dec.inv (K.hφ.same h6.dec.dec.ffi) n6 a2) ?_))
      rintro _ s7 ⟨g7, r, rfl, n7, h7, u7⟩
      refine wp_pure (wp_pure ⟨k + 1, r, g7, hk, ?_, h7, u6.trans u7, by rw [mkAppN_take_succ _ _ hget]; exact n7⟩)
      show [nw k + 1, _, _, _, _, _, _, _, _, _, _, _] = _
      rw [show (nw k + 1 : W) = nw (k + 1) from nw_add k 1]
    clear h4 h5 u5 n1
    rintro _ s6 ⟨k, fab, g6, rfl, h6, u6, n6⟩
    have h6 := (bk h6).1
    have ok := etaf_ok (c := g.A.name c) (us := us) hE.1 (ps := C2.getAppArgs.take np) (fun x hx => psE x (List.mem_of_mem_take hx)) .anonymous 0
    rw [show etaProjs .anonymous E 0 = [] from rfl, List.append_nil] at ok
    refine cFc h6 (fun hc => (ih _ hc).inf R op t hG _ _ fab _ false h6.dc n6 (hE.sub ok.2 ok.1)) fun s7 g7 z3 C3 h7 u7 b1 b2 b3 b4 => wp_popS ?_
    refine cBo h7 (fun hc => (ih _ hc).eq R op t hG _ _ z2 z3 C2 C3 h7.dc ((u6.trans u7).D _ _ d1) b1 ((hE.sub c4 c3).sub d4 d3) ((hE.sub ok.2 ok.1).sub b4 b3)) fun w s8 g8 h8 u8 _ => wp_ite (fun _ => wp_pure (go h8 ((u6.trans u7).trans u8))) fun _ => wp_pure ?_
    refine ⟨g8, fab, rfl, ⟨_, (u7.trans u8).D _ _ n6, ?_, ok.1, ok.2⟩, h8, ((u.trans u6).trans u7).trans u8⟩
    refine .rescueK (T := g3.A.name y1) (ust := us) (ps := C2.getAppArgs) (b2.head rfl (Expr.getAppFn_mkAppN _ _)) c2 i1 i2 i3 ?_
    have hh : Expr.mkAppN (.const (g3.A.name y1) us) C2.getAppArgs = C2 := by
      have := Expr.mkAppN_getApp C2
      rw [hf'] at this; exact this
    rw [hh]; exact d2
  clear hw0 r72 r76 rr f1 hA
  rintro _ s1 ⟨g1, rfl, h1, u1⟩
  have glob : ∀ {s1 : St σ} {g1 : Gs} {a : Nat} {n : Name}, At p R φ N s1 g1 → (a, n) ∈ prms → a % 8 = 0 → 2 ^ 30 ≤ a → a < 335007449088 → ∃ k, ld64 p.C s1.mem (nw a) = some (nw k) ∧ k < 2 ^ 27 ∧ g1.A.name k = n := fun h1 m a1 a2 a3 => by
    obtain ⟨c, c1, c2, c3⟩ := K.hT.pr _ _ h1.inv _ m
    exact ⟨c, by rw [ld64_nw hC a1 a2 a3, c1], c2, c3⟩
  have cst : ∀ {k : Nat} {n : Name} {s1 : St σ} {g1 : Gs} {K' : W → PM σ SR} {Q : SR → St σ → Prop}, At p R φ N s1 g1 → k < 2 ^ 27 → g1.A.name k = n →
      (∀ s' g' r, At p R φ N s' g' → Up g1 g' → g'.D r = some (.const n []) → wp (K' (nw r)) Q X s') → wp ((Nm.l_sc_mk p.C 3 (nw k) 0 0).call K' PM.throw) Q X s1 := fun h1 k1 k2 hq => by
    obtain ⟨ok, -⟩ := K.hS.ok _ _ h1.inv
    refine wp_mk hcR h1 (mkConst_wp K.hY K.hS h1.dec.inv (K.hφ.same h1.dec.ffi) k1 ok.nls (by decide)) ?_
    rintro _ s' ⟨g', n, rfl, n1, h2, u2⟩
    exact hq _ _ _ h2 u2 (by rw [n1, ok.lvls0, k2])
  have hf1 : p.env.find? (g1.A.name rec) = some (.recInfo cv mI rP isK rules) := by rw [u1.A.name]; exact hf
  obtain ⟨w0, hw0⟩ := row _ _ h1.inv rec hr
  obtain ⟨-, -, -, -, r72, r76, r0, rr⟩ := hw0.recu _ _ _ _ _ hf1
  refine wp_ev hw0.ix (wp_ev r76 (wp_ite (fun _ => wp_pure (me h1 u1)) fun q => ?_))
  obtain ⟨rl, hrl⟩ : ∃ rl, rules[0]? = some rl := by
    cases rules with
    | nil => exact absurd rfl q
    | cons rl rs => exact ⟨rl, rfl⟩
  obtain ⟨c, c0, c27, cn⟩ := (rr 0 rl hrl).ctor
  rw [Nat.add_zero] at c0
  obtain ⟨w, hw⟩ := row _ _ h1.inv c c27
  refine wp_ev hw0.ix (wp_ev r72 (wp_ev c0 (wp_ev hw.ix (wp_ev hw.kd (wp_popS ?_)))))
  refine wp_sr (fun vs s' => ∃ nz, vs = [nz, one, nw rec, nw e] ∧ At p R φ N s' g1) (fun _ _ => False) (by exact fun _ _ h => h.elim) ?_ ?_
  · refine wp_ite (fun q => ?_) fun _ => wp_pure ⟨_, rfl, h1⟩
    obtain ⟨cvc, nP, nF, T, hct⟩ := kind_ctor ((kindW (by decide)).1 q)
    obtain ⟨-, -, i, -, -, c44, i27, -⟩ := hw.ctor _ _ _ _ hct
    obtain ⟨w2, hw2⟩ := row _ _ h1.inv i i27
    obtain ⟨fl, f1, -⟩ := hw2.fl
    exact wp_ev hw.ix (wp_ev c44 (wp_ev hw2.ix (wp_ev f1 (wp_pure ⟨_, rfl, h1⟩))))
  clear hw hw0 h1 r76 r72 rr c0
  rintro _ s1 ⟨nz, rfl, h1⟩
  refine wp_sr (fun vs s' => ∃ g', vs = [nz, one, nw rec, nw e] ∧ At p R φ N s' g' ∧ Up g g') (fun w s' => Fc p R φ N g E (.rds E ·) w s') (by exact fun _ _ h => h) ?_ ?_
  · refine wp_ite (fun _ => ?_) fun _ => wp_pure ⟨g1, rfl, h1, u1⟩
    refine cFc h1 (fun hc => (ih _ hc).inf R op t hG _ _ e E false h1.dc (u1.D _ _ he) hE) fun s2 g2 z1 C1 h2 u2 c1 c2 c3 c4 => wp_popS ?_
    refine cBo h2 (fun hc => (ih _ hc).isprop R op t hG _ _ z1 C1 h2.dc c1 (hE.sub c4 c3)) fun w s3 g3 h3 u3 _ => wp_ite (fun _ => wp_pure ⟨g3, rfl, h3, (u1.trans u2).trans u3⟩) fun _ => wp_popS ?_
    have u := (u1.trans u2).trans u3
    refine wp_sr (fun vs s' => ∃ g', vs = [w, nw z1, nz, one, nw rec, nw e] ∧ At p R φ N s' g' ∧ Up g g') (fun w s' => Fc p R φ N g E (.rds E ·) w s') (by exact fun _ _ h => h) ?_ ?_
    rotate_left
    · rintro _ s' ⟨g', rfl, h', u'⟩; exact wp_pure (me h' u')
    refine wp_ite (fun _ => wp_pure ⟨g3, rfl, h3, u⟩) fun q => ?_
    obtain ⟨rl, rfl⟩ := hone' q
    refine cO h3 (fun hc => (ih _ hc).etaf R op t hG _ _ rec e E cv mI rP isK rl h3.dc (u.D _ _ he) hE hr (by rw [u.A.name]; exact hf)) (fun s4 g4 h4 u4 => wp_pos rfl (wp_pure ⟨g4, rfl, h4, u.trans u4⟩)) fun s4 g4 r C h4 u4 d1 d2 d3 d4 d5 => wp_neg d5 (wp_pure ?_)
    exact ⟨g4, r, rfl, ⟨C, d1, d2, d3, d4⟩, h4, u.trans u4⟩
  clear h1 u1 hf1
  rintro _ s1 ⟨g1, rfl, h1, u1⟩
  refine cFc h1 (fun hc => (ih _ hc).whnf R op t hG _ _ e E h1.dc (u1.D _ _ he) hE) fun s2 g2 z V h2 u2 c1 c2 c3 c4 => wp_popS ?_
  have u := u1.trans u2
  have sV := hE.sub c4 c3
  have mz : ∀ {s' : St σ} {g' : Gs}, At p R φ N s' g' → Up g2 g' → Fc p R φ N g E (.rds E ·) (nw z) s' := fun h u' => ⟨_, z, rfl, ⟨V, u'.D _ _ c1, .rdsOf c2, c3, c4⟩, h, u.trans u'⟩
  refine wp_sr (fun vs s' => vs = [nw z, nz, one, nw rec, nw e] ∧ At p R φ N s' g2) (fun w s' => Fc p R φ N g E (.rds E ·) w s') (by exact fun _ _ h => h) ?_ ?_
  · refine wp_callN h2.clk (fun _ => sc_isctor_wp K.hY K.hT h2.dec c1) ?_
    rintro w s' hc ⟨h, -⟩
    have h : At p R φ N s' g2 := ⟨h.inv, h.r, h.ffi, hc⟩
    exact wp_ite (fun _ => wp_pure ⟨rfl, h⟩) fun _ => wp_pure (mz h (Up.refl _))
  clear h2
  rintro _ s2 ⟨rfl, h2⟩
  obtain ⟨tg, a, _, _, r, t1, a1, -, -, r1, r2, -, -⟩ := h2.inv.dec hC c1
  refine wp_ev r1 (wp_popS ?_)
  refine wp_sr (fun vs s' => vs = [nw tg, nw z, nz, one, nw rec, nw e] ∧ At p R φ N s' g2) (fun w s' => Fc p R φ N g E (.rds E ·) w s') (by exact fun _ _ h => h) ?_ ?_
  · refine wp_ite (fun _ => wp_pure ⟨rfl, h2⟩) fun q => ?_
    obtain ⟨v, v1⟩ : ∃ v, ld64 p.C s2.mem 68719476792 = some v := ⟨_, by rw [show (68719476792 : W) = nw 68719476792 from rfl, ld64_nw hC (by decide) (by decide) (by decide)]⟩
    refine wp_ev v1 (wp_ite (fun _ => wp_pure (mz h2 (Up.refl _))) fun _ => ?_)
    refine wp_sr (fun vs s' => vs = [nw tg, nw z, nz, one, nw rec, nw e] ∧ At p R φ N s' g2 ∧ (tg = 8 → a ≠ 0) ∧ ld32 p.C s'.mem (nw z) = some (nw a)) (fun w s' => Fc p R φ N g E (.rds E ·) w s') (by exact fun _ _ h => h) ?_ ?_
    · refine wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, h2, fun c => absurd (by rw [c]; rfl) q, r2⟩
      refine wp_ev r2 (wp_ite (fun q0 => ?_) fun q0 => wp_pure ⟨rfl, h2, fun _ c => q0 (by rw [c]; rfl), r2⟩)
      obtain rfl := (tgt t1 (by decide)).1 q
      obtain rfl : a = 0 := (nw_iff (b := 0) (by omega) (by decide)).1 q0
      cases r with | nat =>
      obtain ⟨k, k1, k2, k3⟩ := glob (a := 68719477256) (n := natZeroName) h2 (by decide) (by decide) (by decide) (by decide)
      refine wp_ev k1 (cst h2 k2 k3 fun s3 g3 r h3 u3 n3 => wp_pure ?_)
      exact ⟨g3, r, rfl, ⟨_, n3, .rdsOf (.rdTrans c2 (.natLit (n := 0))), lvs0 rfl, rfl⟩, h3, u.trans u3⟩
    clear h2 r2 r1 v1
    rintro _ s3 ⟨rfl, h3, ha, r2'⟩
    refine wp_ite (fun _ => wp_throw (bad h3)) fun q9 => ?_
    have t8 : tg = 8 := Classical.byContradiction fun c8 => q (by
      have e8 : ¬ nw tg = 8 := fun h => c8 ((tgt t1 (by decide)).1 h)
      show ((if nw tg = 8 then 1 else 0) ||| if nw tg = 9 then 1 else 0 : W) = 0
      have q9 : ¬ nw tg = 9 := q9
      rw [ite_eq_right e8, ite_eq_right q9]; rfl)
    subst t8
    have a0 := ha rfl
    cases r with | nat =>
    refine wp_ev r2' ?_
    rw [show (nw a - 1 : W) = nw (a - 1) from nw_sub (Nat.pos_of_ne_zero a0) (by omega)]
    refine wp_mk hcR h3 (mkNat_wp K.hY K.hS h3.dec.inv (K.hφ.same h3.dec.ffi) (by omega)) ?_
    rintro _ s4 ⟨g4, y, rfl, n4, h4, u4⟩
    obtain ⟨k, k1, k2, k3⟩ := glob (a := 68719477264) (n := natSuccName) h4 (by decide) (by decide) (by decide) (by decide)
    refine wp_ev k1 (wp_popS (cst h4 k2 k3 fun s5 g5 f h5 u5 n5 => wp_popS ?_))
    refine wp_mk hcR h5 (sc_mka_wp K.hY K.hS h5.dec.inv (K.hφ.same h5.dec.ffi) n5 (u5.D _ _ n4)) ?_
    rintro _ s6 ⟨g6, r, rfl, n6, h6, u6⟩
    refine wp_pure ⟨g6, r, rfl, ⟨_, n6, .rdsOf (.rdTrans c2 ?_), lvs0 rfl, rfl⟩, h6, ((u.trans u4).trans u5).trans u6⟩
    obtain ⟨a, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    exact .natLit (n := a + 1)
  clear h2 r2 r1
  rintro _ s3 ⟨rfl, h3⟩
  refine wp_sr (fun vs s' => ∃ g', vs = [nw tg, nw z, nz, one, nw rec, nw e] ∧ At p R φ N s' g' ∧ Up g2 g') (fun w s' => Fc p R φ N g E (.rds E ·) w s') (by exact fun _ _ h => h) ?_ ?_
  rotate_left
  · rintro _ s' ⟨g', rfl, h', u'⟩; exact wp_pure (mz h' u')
  refine wp_ite (fun _ => wp_pure ⟨g2, rfl, h3, Up.refl _⟩) fun q => ?_
  obtain ⟨rl, rfl⟩ := hone' q
  refine cO h3 (fun hc => (ih _ hc).etaf R op t hG _ _ rec z V cv mI rP isK rl h3.dc c1 sV hr (by rw [u.A.name]; exact hf)) (fun s4 g4 h4 u4 => wp_pos rfl (wp_pure ⟨g4, rfl, h4, u4⟩)) fun s4 g4 r C h4 u4 d1 d2 d3 d4 d5 => wp_neg d5 (wp_pure ?_)
  exact ⟨g4, r, rfl, ⟨C, d1, .rdsTrans (.rdsOf c2) d2, LeavesSub.trans' d3 c3, d4⟩, h4, u.trans u4⟩

end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.step_etaf
#print axioms ConPanqueque.Lift.Sh.step_major
