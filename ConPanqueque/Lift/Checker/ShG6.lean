import ConPanqueque.Lift.Checker.ShG5

/-!
# the group: a constructor application of a structure

Arguments written at the top of the scratch stack (`args1_wp`, `args2_wp`), the top set behind them (`top_wp`), the loop that compares two lists of terms; `sc_seta`.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

/-- Lists that agree place by place. -/
theorem cvl_of {env : Env} : ∀ {as bs : List Expr}, as.length = bs.length → (∀ (i : Nat) (a b : Expr), as[i]? = some a → bs[i]? = some b → Der env (.cv a b)) → Der env (.cvl as bs)
  | [], [], _, _ => .cvlNil
  | a :: _, b :: _, h, H => .cvlCons (H 0 a b rfl rfl) (cvl_of (Nat.succ.inj h) fun i a b => H (i + 1) a b)

theorem mask8' (y : W) : (y &&& 18446744073709551608).toNat = y.toNat / 8 * 8 := by
  rw [BitVec.toNat_and, show (18446744073709551608 : W).toNat = 2 ^ 64 - 8 from rfl]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show y.toNat / 8 * 8 = (y.toNat >>> 3) <<< 3 by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow], Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    show 2 ^ 64 - 8 = (2 ^ 61 - 1) <<< 3 from rfl, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases h3 : 3 ≤ i
  · rw [show 3 + (i - 3) = i by omega]
    by_cases h4 : i < 64
    · simp [h3, show i - 3 < 61 by omega]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]; simp
  · simp [h3]

/-- The place behind `n` terms, and two more, at a multiple of 8. -/
theorem round8 {s n : Nat} (hs : s < 2 ^ 40) (hn : n < 2 ^ 33) : (nw s + (nw n + 2) <<< (2 : Nat) &&& 18446744073709551608 : W) = nw ((s + 4 * (n + 2)) / 8 * 8) := by
  rw [show (nw n + 2 : W) = nw (n + 2) from nw_add n 2, nw_shl (by omega), nw_add]
  apply nw_eq
  rw [mask8', nw64 (by omega)]

theorem Args.ld {C : Ctx} (hC : Dm C) {m : W → W} {D : Nat → Option Expr} {b : Nat} {as : List Expr} (h : Args m D b as) {j : Nat} {a : Expr} (hj : as[j]? = some a) : ∃ r, ld32 C m (nw b + nw j <<< (2 : Nat)) = some (nw r) ∧ D r = some a := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hj
  exact ⟨rd m (b + 4 * j), by rw [nw_shl (by omega), nw_add]; exact ld32_rd hC (by omega) (by omega) (by omega), h4 j hl⟩

section
variable {σ α : Type} {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop} {op vs : List Nat} {t : Nat} {m0 mc : W → W} {g0 gc : Gs}

/-- **The arguments of a term are put at the top.** -/
theorem args1_wp (K : Kx p φ X) (hG : Cg R op t) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e : Nat} {E : Expr} (he : g.D e = some E) {k : W → PM σ α} {Q : α → St σ → Prop}
    (hk : ∀ s', At p (Nst s.mem g t [] s'.mem g) φ N s' g → Args s'.mem g.D t E.getAppArgs → t + 4 * E.getAppArgs.length + 64 ≤ 148176367616 → wp (k (nw E.getAppArgs.length)) Q X s') : wp (PM.call (Nm.l_sc_args p.C (nw e) (nw t)) k PM.throw) Q X s := by
  have tk := hG.ok
  refine wp_callN hA.clk (fun _ => sc_args_wp K.hY K.hφ ⟨hA.dec.inv, ⟨rfl, rfl⟩, hA.dec.ffi, hA.dec.clk⟩ he tk.1 tk.2.1 (by omega)) ?_
  rintro _ s' hc ⟨rfl, h1, h2, h3, h4, -, h5⟩
  have h5 : ∀ j, j < 2 ^ 64 → ¬ (t ≤ j ∧ j < t + 4 * E.getAppArgs.length) → s'.mem (nw j) = s.mem (nw j) := h5
  have h := Nst.ent (m' := s'.mem) (t' := t) K.hY.fr K.hY.dm hG hA (fun j a b c => h5 j a (by omega)) (by rw [← hG.ss _ _ hA.r]; unfold ssp; rw [h5 68719477760 (by decide) (by omega)]) (Nat.le_refl _)
  refine hk s' ⟨h.inv, h.r, h4, hc⟩ h2 h1

theorem args2_wp (K : Kx p φ X) (h0 : 143881404416 ≤ ssp m0) (ht : t ≤ 148176367616) (ht8 : t % 8 = 0) {s : St σ} {g : Gs} (hA : At p (Nst m0 g0 t vs mc gc) φ N s g) {e : Nat} {E : Expr} (he : g.D e = some E) {k : W → PM σ α} {Q : α → St σ → Prop}
    (hk : ∀ s', At p (Nst m0 g0 t vs s'.mem g) φ N s' g → (∀ j, 143881404416 ≤ j → j < t → s'.mem (nw j) = s.mem (nw j)) → Args s'.mem g.D t E.getAppArgs → t + 4 * E.getAppArgs.length + 64 ≤ 148176367616 → wp (k (nw E.getAppArgs.length)) Q X s') :
    wp (PM.call (Nm.l_sc_args p.C (nw e) (nw t)) k PM.throw) Q X s := by
  have hl := hA.r.le
  refine wp_callN hA.clk (fun _ => sc_args_wp K.hY K.hφ ⟨hA.dec.inv, ⟨rfl, rfl⟩, hA.dec.ffi, hA.dec.clk⟩ he ht8 (by omega) (by omega)) ?_
  rintro _ s' hc ⟨rfl, h1, h2, h3, h4, -, h5⟩
  have h5 : ∀ j, j < 2 ^ 64 → ¬ (t ≤ j ∧ j < t + 4 * E.getAppArgs.length) → s'.mem (nw j) = s.mem (nw j) := h5
  have h := Nst.wr (m' := s'.mem) (t' := t) K.hY.fr K.hY.dm h0 hA (fun j a b c => h5 j a (by omega)) (by rw [← hA.r.top]; unfold ssp; rw [h5 68719477760 (by decide) (by omega)]) hl
  exact hk s' ⟨h.inv, h.r, h4, hc⟩ (fun j a b => h5 j (by omega) (by omega)) h2 h1

/-- **The top is set.** -/
theorem top_wp (K : Kx p φ X) (h0 : 143881404416 ≤ ssp m0) {s : St σ} {g : Gs} (hA : At p (Nst m0 g0 t vs mc gc) φ N s g) {t' : Nat} (h1 : ssp m0 ≤ t') (h2 : t' < 2 ^ 64) {k : PM σ α} {Q : α → St σ → Prop}
    (hk : ∀ s', At p (Nst m0 g0 t' vs s'.mem g) φ N s' g → (∀ j, j < 2 ^ 64 → j ≠ 68719477760 → s'.mem (nw j) = s.mem (nw j)) → wp k Q X s') : wp (PM.upd (fun x => st64 p.C x 68719477760 (nw t')) k) Q X s := by
  have hC := K.hY.dm
  have e : ∀ j, j < 2 ^ 64 → j ≠ 68719477760 → upd1 s.mem (nw 68719477760) (nw t') (nw j) = s.mem (nw j) := fun j h1 h2 => upd1_ne _ _ (nw_ne h1 (by decide) h2)
  refine wp_upd (st64_nw hC (k := 68719477760) _ (by decide) (by decide) (by decide)) (hk _ (Nst.wr K.hY.fr hC h0 hA (fun j h1 h2 _ => e j h1 h2) ?_ h1) e)
  show (upd1 s.mem (nw 68719477760) (nw t') (nw 68719477760)).toNat = t'
  rw [upd1_self, nw64 h2]

/-- Terms that lie somewhere else than what changed. -/
theorem Args.cp {m m' : W → W} {D : Nat → Option Expr} {b : Nat} {as : List Expr} (h : Args m D b as) (e : ∀ k, b ≤ k → k < b + 4 * as.length → m' (nw k) = m (nw k)) : Args m' D b as := h.mono (Le.refl _) e

/-- The same list of names. -/
theorem names_eq {m : W → W} {g : Gs} (hT : Cts σ p) (h : Inv p m g) {q q' : Nat} {ps ps' : List Name} (h1 : Lvl.NmL p.C m g.A q ps) (h2 : Lvl.NmL p.C m g.A q' ps') (e : nw q = nw q') : ps = ps' := by
  obtain ⟨o, a1, a2, a3, a4⟩ := hT.ln _ _ h _ _ h1
  obtain ⟨o', b1, b2, b3, b4⟩ := hT.ln _ _ h _ _ h2
  rw [e] at a1 a2
  have e1 := (nw_iff (by omega) (by omega)).1 (Option.some.inj (a1.symm.trans b1))
  have e2 := (nw_iff (by omega) (by omega)).1 (Option.some.inj (a2.symm.trans b2))
  subst e1
  refine List.ext_getElem? fun k => ?_
  cases h3 : ps[k]? with
  | none => rw [List.getElem?_eq_none_iff] at h3; exact (List.getElem?_eq_none_iff.2 (by omega)).symm
  | some x =>
    have hk := (List.getElem?_eq_some_iff.1 h3).1
    have h4 : ps'[k]? = some ps'[k] := List.getElem?_eq_getElem (by omega)
    obtain ⟨y, c1, c2, c3⟩ := a4 k _ h3
    obtain ⟨y', d1, d2, d3⟩ := b4 k _ h4
    obtain rfl := (nw_iff (by omega) (by omega)).1 (Option.some.inj (c3.symm.trans d3))
    rw [h4, ← c2, ← d2]

theorem back' (K : Kx p φ X) (hG : Cg R op t) {s0 s : St σ} {g : Gs} (h0 : At p R φ N s0 g0) (hA : At p (Nst s0.mem g0 t [] mc gc) φ N s g) : At p R φ N s g := (back_at K hG h0 hA).1

end

section
variable {σ : Type} {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop} {op : List Nat} {t : Nat}

/-- What is known of the type of the other side. -/
def TyOk (env : Env) (T : Name) (us : List Level) (n np : Nat) (C : Expr) : Prop := ∃ us', C.getAppFn = .const T us' ∧ us'.length = n ∧ Level.isEquivList us us' = true ∧ C.getAppArgs.length = np

theorem step_seta (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (hG : Cg R op t) (s : St σ) (g : Gs) (a b : Nat) (A B : Expr) (hA : At p R φ N s g) (ha : g.D a = some A) (hb : g.D b = some B) (sa : Sb op A) (sb : Sb op B) :
    wp (Nm.l_sc_seta p.C (nw a) (nw b)) (Bo p R φ N g (Der p.env (.cv B A))) X s := by
  have hC := K.hY.dm
  have tk := hG.ok
  show wp (PM.retS _) _ _ _
  fds K.ctx
  refine wp_retS (wp_callN hA.clk (fun _ => sc_hd_wp K.hY hA.dec hb) ?_)
  rintro _ _ hcl ⟨rfl, h, rfl, hh⟩
  have hA := hA.dec
  revert hA hcl; generalize s.dec = s; intro hcl hA
  have b32 := hA.inv.rows.lt32 hb
  obtain ⟨tg, c, l1, _, r, t1, a1, b1, -, r1, r2, r3, -⟩ := hA.inv.dec hC hh
  refine wp_ev r1 (wp_ite (fun _ => wp_pure (Bo.no hA (Up.refl _))) fun q => ?_)
  obtain rfl := (tgt t1 (by decide)).1 (Classical.not_not.1 q)
  generalize hf : B.getAppFn = F at hh r
  cases r with | const k1 n1 =>
  obtain ⟨Rl, row⟩ := K.hT.row
  obtain ⟨w, hw⟩ := row _ _ hA.inv c k1
  refine wp_ev r2 (wp_ev hw.ix (wp_ev hw.kd (wp_ite (fun _ => wp_pure (Bo.no hA (Up.refl _))) fun q => ?_)))
  obtain ⟨cvc, nP, nF, T, hct⟩ := kind_ctor ((kindW (by decide)).1 (Classical.not_not.1 q))
  obtain ⟨nP32, nF32, i, c36, c40, c44, i27, iT⟩ := hw.ctor _ _ _ _ hct
  subst iT
  obtain ⟨w2, hw2⟩ := row _ _ hA.inv i i27
  refine wp_ev hw.ix (wp_ev c44 (wp_ev hw2.ix (wp_ev hw2.kd (wp_ite (fun _ => wp_pure (Bo.no hA (Up.refl _))) fun q => ?_))))
  obtain ⟨cvT, caps, hind⟩ := kind_ind ((kindW (by decide)).1 (Classical.not_not.1 q))
  obtain ⟨fl, f1, f2, -, f3⟩ := hw2.fl
  refine wp_ev hw2.ix (wp_ev f1 (wp_ite (fun _ => wp_pure (Bo.no hA (Up.refl _))) fun q => ?_))
  have q := Classical.not_not.1 q
  have f16 : fl &&& 16 ≠ 0 := fun c => absurd (show (2 ||| 16 : W) &&& 16 = 0 by rw [← q, BitVec.and_assoc]; exact c) (by decide)
  have fl2 : fl &&& 2 ≠ 0 := fun c => absurd (show (2 ||| 16 : W) &&& 2 = 0 by rw [← q, BitVec.and_assoc]; exact c) (by decide)
  have heta : caps.eta = true := by cases h : caps.eta with
    | true => rfl
    | false => exact absurd ((f3 _ _ hind).2.2 h) fl2
  obtain ⟨tb, htb⟩ := f2 f16
  obtain ⟨np32, nf32, tc, ql, o, t80, tc27, tcn, t84, t88, -⟩ := hw2.tbl tb htb
  refine wp_ev hw2.ix (wp_ev t80 (wp_ite (fun _ => wp_pure (Bo.no hA (Up.refl _))) fun q => ?_))
  obtain rfl := (nw_iff (by omega) (by omega)).1 (Classical.not_not.1 q)
  obtain ⟨q1, _, _, _, g1, g2, -⟩ := hw.gen _ hct
  obtain ⟨q2, _, _, _, g3, g4, -⟩ := hw2.gen _ hind
  refine wp_ev hw.ix (wp_ev g1 (wp_ev hw2.ix (wp_ev g3 (wp_ite (fun _ => wp_pure (Bo.no hA (Up.refl _))) fun q => ?_))))
  have hlp : cvc.levelParams = cvT.levelParams := names_eq K.hT hA.inv g2 g4 (Classical.not_not.1 q)
  have h0 : 143881404416 ≤ ssp s.mem := by rw [hG.ss _ _ hA.r]; omega
  refine wp_ev hw2.ix (wp_ev t84 (wp_ev hw2.ix (wp_ev t88 (wp_ev (ld_top K hG hA.r) (wp_popS (args1_wp K hG hA hb fun s1 h1 ar1 len1 => wp_ite (fun _ => wp_pure (Bo.no (back' K hG hA h1) (Up.refl _))) fun q => ?_))))))
  have q := Classical.not_not.1 q
  rw [nw_add] at q
  have hn : B.getAppArgs.length = tb.numParams + tb.numFields := (nw_iff (by omega) (by omega)).1 q
  obtain ⟨w3, hw3⟩ := row _ _ h1.inv tc k1
  obtain ⟨-, -, _, d36, d40, -⟩ := hw3.ctor _ _ _ _ hct
  refine wp_ev hw3.ix (wp_ev d36 (wp_ev hw3.ix (wp_ev d40 (wp_ite (fun _ => wp_pure (Bo.no (back' K hG hA h1) (Up.refl _))) fun q => ?_))))
  have q := Classical.not_not.1 q
  rw [nw_add] at q
  have hn2 : B.getAppArgs.length = nP + nF := (nw_iff (by omega) (by omega)).1 q
  rw [round8 (by omega) (by omega)]
  generalize hT' : (t + 4 * (B.getAppArgs.length + 2)) / 8 * 8 = T'
  refine top_wp K h0 h1 (t' := T') (by rw [hG.ss _ _ hA.r]; omega) (by omega) fun s2 h2 e2 => wp_popS ?_
  have ar2 : Args s2.mem g.D t B.getAppArgs := ar1.cp fun k a b => e2 k (by omega) (by omega)
  have cg : ∀ {T'' mc gc}, T'' % 8 = 0 → t ≤ T'' → T'' ≤ 148176367616 → Cg (Nst s.mem g T'' [] mc gc) op T'' := fun {T'' mc gc} h1 h2 h3 => by
    have := Nst.cg (m0 := s.mem) (g0 := g) (vs := []) (mc := mc) (gc := gc) (t := T'') ⟨h1, by omega, h3⟩
    rwa [List.append_nil, (hG.op _ _ hA.r).1] at this
  have hG' := cg (T'' := T') (mc := s2.mem) (gc := g) (by omega) (by omega) (by omega)
  refine cFc h2 (fun hc => (ih _ hc).inf _ _ _ hG' _ _ a A false h2.dc ha sa) fun s3 g3 z1 C1 h3 u3 c1 c2 c3 c4 => wp_popS (wp_seqS ?_)
  refine cFc h3 (fun hc => (ih _ hc).whnf _ _ _ hG' _ _ z1 C1 h3.dc c1 (sa.sub c4 c3)) fun s4 g4 z2 C2 h4 u4 d1 d2 d3 d4 => wp_pure (wp_popS ?_)
  refine wp_callN h4.clk (fun _ => sc_hd_wp K.hY h4.dec d1) ?_
  rintro _ _ hcl ⟨rfl, h', rfl, hh'⟩
  have h4 := h4.dec
  revert h4 hcl; generalize s4.dec = s4; intro hcl h4
  have u := u3.trans u4
  have nm : g4.A.name = g.A.name := u.A.name
  obtain ⟨tg', y1, l2, _, r', t1', a1', b1', -, r1', r2', r3', -⟩ := h4.inv.dec hC hh'
  refine wp_ev r1' (wp_popS (wp_seqS (wp_mid (fun r s' => ∃ ok, r = SR.norm [nw h', ok, nw z2, nw B.getAppArgs.length, nw t, nw tb.numFields, nw tb.numParams, nw i, nw tc, nw h, nw a, nw b] ∧
    ∃ g', At p (Nst s.mem g T' [] s2.mem g) φ N s' g' ∧ Up g4 g' ∧ (ok ≠ 0 → TyOk p.env (g.A.name i) (g.A.lvls l1) cvT.levelParams.length tb.numParams C2)) ?_ ?_)))
  rotate_left
  · have non : ∀ {s' : St σ}, At p (Nst s.mem g T' [] s2.mem g) φ N s' g4 → ∃ ok, (SR.norm [nw h', 0, nw z2, nw B.getAppArgs.length, nw t, nw tb.numFields, nw tb.numParams, nw i, nw tc, nw h, nw a, nw b]) = SR.norm [nw h', ok, nw z2, nw B.getAppArgs.length, nw t, nw tb.numFields, nw tb.numParams, nw i, nw tc, nw h, nw a, nw b] ∧
        ∃ g', At p (Nst s.mem g T' [] s2.mem g) φ N s' g' ∧ Up g4 g' ∧ (ok ≠ 0 → TyOk p.env (g.A.name i) (g.A.lvls l1) cvT.levelParams.length tb.numParams C2) := fun h => ⟨0, rfl, g4, h, Up.refl _, fun q => absurd rfl q⟩
    refine wp_ite (fun q => ?_) fun _ => wp_pure (non h4)
    obtain rfl := (tgt t1' (by decide)).1 q
    generalize hf' : C2.getAppFn = F' at hh' r'
    cases r' with | const k2 n2 =>
    refine wp_ev r2' (wp_ite (fun q => ?_) fun _ => wp_pure (non h4))
    obtain rfl := (nw_iff (by omega) (by omega)).1 q
    obtain ⟨ll1, ll2⟩ := K.hT.ll _ _ h4.inv _ n2
    obtain ⟨w4, hw4⟩ := row _ _ h4.inv y1 i27
    obtain ⟨_, _, _, _, m1, m2, m3, -⟩ := hw4.gen _ (by rw [nm]; exact hind)
    refine wp_ev r3' (wp_ev ll1 (wp_ev hw4.ix (wp_ev m3 (wp_ite (fun q => ?_) fun _ => wp_pure (non h4)))))
    have l28 : cvT.levelParams.length < 2 ^ 32 := by
      obtain ⟨_, -, -, ln, _⟩ := K.hT.ln _ _ h4.inv _ _ m2
      exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_trans ln (by decide))
    have e1 : (g4.A.lvls l2).length = cvT.levelParams.length := (nw_iff (by omega) (by omega)).1 q
    refine wp_callN h4.clk (fun _ => sc_nargs_wp K.hY h4.dec d1) ?_
    rintro _ s5 _ ⟨rfl, c1', mm, h5⟩
    have z32 := h4.inv.rows.lt32 d1
    refine wp_ite (fun q => ?_) fun _ => wp_pure (non h5)
    have e2 : C2.getAppArgs.length = tb.numParams := (nw_iff (by omega) (by omega)).1 q
    obtain ⟨-, x1, x2, -, i3, -, x4, -, -, x5⟩ := h5.inv.rdConst hC (u.D _ _ hh)
    obtain ⟨-, y1', y2, -, j3, -, y4, -, -, y5⟩ := h5.inv.rdConst hC hh'
    refine wp_ev i3 (wp_ev j3 (wp_popS (wp_nx hG'.cl.cla.clo h5 (K.hS.les X _ g4 x2 y2 K.hY h5.dec.inv (K.hφ.same h5.dec.ffi) x4 y4) fun ok s6 g6 h6 u6 e3 => wp_pure ?_)))
    refine ⟨ok, rfl, g6, h6, u6, fun q => ⟨g4.A.lvls l2, by rw [hf', nm], e1, ?_, e2⟩⟩
    have := e3 q
    rw [← x5, ← y5] at this
    exact this
  rintro _ s5 ⟨ok, rfl, g5, h5, u5, hok⟩
  have uu := u.trans u5
  have aS : ∀ {E : Expr}, Sb op E → ∀ x ∈ E.getAppArgs, Sb op x := fun h x hx => h.sub ((rng_args h.1).2 _ hx) (leaves_args _ hx)
  have sC := (sa.sub c4 c3).sub d4 d3
  refine wp_seqS (wp_mid (fun r s' => ∃ ok T'' mc gc g', r = SR.norm [nw h', ok, nw z2, nw B.getAppArgs.length, nw t, nw tb.numFields, nw tb.numParams, nw i, nw tc, nw h, nw a, nw b] ∧
    At p (Nst s.mem g T'' [] mc gc) φ N s' g' ∧ Up g g' ∧ Args mc gc.D t B.getAppArgs ∧ T'' % 8 = 0 ∧ t + 4 * B.getAppArgs.length ≤ T'' ∧ T'' ≤ 148176367616 ∧
    (ok ≠ 0 → TyOk p.env (g.A.name i) (g.A.lvls l1) cvT.levelParams.length tb.numParams C2 ∧ ∀ (j : Nat) (x y : Expr), j < tb.numParams → B.getAppArgs[j]? = some x → C2.getAppArgs[j]? = some y → Der p.env (.cv x y))) ?_ ?_)
  rotate_left
  · refine wp_ite (fun q => wp_pure ⟨ok, T', s2.mem, g, g5, rfl, h5, uu, ar2, by omega, by omega, by omega, fun c => absurd q c⟩) fun q => ?_
    have hq := hok q
    obtain ⟨us', k1', k2', k3', k4'⟩ := id hq
    refine wp_ev (ld_top' K h5.r) (wp_popS (wp_seqS (args2_wp K h0 (by omega) (by omega) h5 (u5.D _ _ d1) fun s6 h6 e6 ar6 len6 => wp_pure ?_)))
    have ar6' : Args s6.mem g5.D t B.getAppArgs := (h5.r.args ar2 (by omega) (by omega)).cp fun k a b => e6 k (by omega) (by omega)
    rw [k4'] at len6
    show wp (PM.upd (fun x => st64 p.C x 68719477760 (nw T' + (nw tb.numParams + 2) <<< (2 : Nat) &&& 18446744073709551608)) _) _ _ _
    rw [round8 (by omega) (by omega)]
    generalize hT2 : (T' + 4 * (tb.numParams + 2)) / 8 * 8 = T2
    refine top_wp K h0 h6 (t' := T2) (by rw [hG.ss _ _ hA.r]; omega) (by omega) fun s7 h7 e7 => wp_popS (wp_while (fun vs s' => ∃ j ok g', vs = (nw j :: nw T' :: [nw h', ok, nw z2, nw B.getAppArgs.length, nw t, nw tb.numFields, nw tb.numParams, nw i, nw tc, nw h, nw a, nw b]) ∧ j ≤ tb.numParams ∧
      At p (Nst s.mem g T2 [] s7.mem g5) φ N s' g' ∧ Up g5 g' ∧ (ok ≠ 0 → ∀ (i : Nat) (x y : Expr), i < j → B.getAppArgs[i]? = some x → C2.getAppArgs[i]? = some y → Der p.env (.cv x y))) ?_ ⟨0, ok, g5, rfl, Nat.zero_le _, h7, Up.refl _, fun _ i _ _ h => absurd h (Nat.not_lt_zero _)⟩)
    have ar7 := ar6'.cp (m' := s7.mem) fun k a b => e7 k (by omega) (by omega)
    have ar8 := ar6.cp (m' := s7.mem) fun k a b => e7 k (by omega) (by rw [k4'] at b; omega)
    rintro _ s8 ⟨j, ok', g8, rfl, hj, h8, u8, hok'⟩
    refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
    · have q : ¬ nw j < nw tb.numParams := fun c => absurd q (by show (if nw j < nw tb.numParams then (1 : W) else 0) ≠ 0; rw [ite_eq_left c]; decide)
      have q := mt (nw_lt (by omega) (by omega)).2 q
      obtain rfl : j = tb.numParams := by omega
      exact ⟨ok', T2, s7.mem, g5, g8, rfl, h8, uu.trans u8, ar7, by omega, by omega, by omega, fun c => ⟨hq, hok' c⟩⟩
    · have q : nw j < nw tb.numParams := Classical.byContradiction fun c => q (by show (if nw j < nw tb.numParams then (1 : W) else 0) = 0; rw [ite_eq_right c])
      have q := (nw_lt (by omega) (by omega)).1 q
      refine wp_seqS (wp_ite (fun q0 => wp_pure (wp_pure ⟨j + 1, ok', g8, by rw [← nw_add]; rfl, by omega, h8.dec, u8, fun c => absurd q0 c⟩)) fun q0 => ?_)
      obtain ⟨n1, p1, p2⟩ := (h8.r.args ar7 (by omega) (by omega)).ld hC (List.getElem?_eq_getElem (show j < B.getAppArgs.length by omega))
      obtain ⟨n2, p3, p4⟩ := (h8.r.args ar8 (by rw [k4']; omega) (by omega)).ld hC (List.getElem?_eq_getElem (show j < C2.getAppArgs.length by omega))
      refine wp_ev p1 (wp_ev p3 (cBo h8.dec (fun hc => (ih _ hc).eq _ _ _ (cg (by omega) (by omega) (by omega)) _ _ n1 n2 _ _ h8.dec.dc p2 p4 (aS sb _ (List.getElem_mem _)) (aS sC _ (List.getElem_mem _))) fun w s9 g9 h9 u9 ok9 => wp_pure (wp_pure ⟨j + 1, w, g9, by rw [← nw_add]; rfl, by omega, h9, u8.trans u9, fun c i x y h1 h2 h3 => ?_⟩)))
      by_cases e : i = j
      · subst e; obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 h2; obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 h3; exact ok9 c
      · exact hok' q0 i x y (by omega) h2 h3
  clear hok u5 uu h5
  rintro _ s5 ⟨ok, T'', mc, gc, g5, rfl, h5, uu, ar5, t1, t2, t3, hok⟩
  refine wp_popS (wp_seqS (wp_while (fun vs s' => ∃ j ok g', vs = (nw j :: [nw h', ok, nw z2, nw B.getAppArgs.length, nw t, nw tb.numFields, nw tb.numParams, nw i, nw tc, nw h, nw a, nw b]) ∧ j ≤ tb.numFields ∧
      At p (Nst s.mem g T'' [] mc gc) φ N s' g' ∧ Up g g' ∧ (ok ≠ 0 → (TyOk p.env (g.A.name i) (g.A.lvls l1) cvT.levelParams.length tb.numParams C2 ∧ ∀ (j : Nat) (x y : Expr), j < tb.numParams → B.getAppArgs[j]? = some x → C2.getAppArgs[j]? = some y → Der p.env (.cv x y)) ∧
        ∀ (k : Nat) (x : Expr), k < j → B.getAppArgs[tb.numParams + k]? = some x → Der p.env (.cv x (.proj (g.A.name i) k A)))) ?_ ⟨0, ok, g5, rfl, Nat.zero_le _, h5, uu, fun q => ⟨hok q, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩⟩))
  rintro _ s8 ⟨j, ok', g8, rfl, hj, h8, u8, hok'⟩
  -- the end
  have fin : ∀ {s' : St σ}, At p (Nst s.mem g T'' [] mc gc) φ N s' g8 → (ok' = 0 ∨ j = tb.numFields) → wp (PM.upd (fun x => st64 p.C x 68719477760 (nw t)) (PM.pure (SR.retv ok'))) (popQ List.tail (retQ (Bo p R φ N g (Der p.env (.cv B A))))) X s' := fun {s'} h hj =>
    out_wp K hG hA h fun s9 h9 u9 => wp_pure ⟨g8, h9, u8, fun c => by
      obtain ⟨⟨⟨us', k1', k2', k3', k4'⟩, k5'⟩, k6'⟩ := hok' c
      have hj : j = tb.numFields := hj.resolve_left c
      subst hj
      rw [← Expr.mkAppN_getApp B, hf]
      refine .cvStruct hct hn2 hind htb heta tcn.symm (ps := C2.getAppArgs) (us' := us') ?_ k4' k2' hlp k3' ?_ ?_
      · rw [← k1', Expr.mkAppN_getApp]; exact .tyRed c2 d2
      · exact cvl_of (by rw [List.length_take]; omega) fun i x y h1 h2 => by
          rw [List.getElem?_take] at h1
          split at h1
          · exact k5' i x y ‹_› h1 h2
          · exact nomatch h1
      · exact cvl_of (by rw [List.length_drop, etaProjs, List.length_map, List.length_range]; omega) fun i x y h1 h2 => by
          rw [List.getElem?_drop] at h1
          rw [etaProjs, List.getElem?_map] at h2
          have hi : i < tb.numFields := by have := (List.getElem?_eq_some_iff.1 h1).1; omega
          rw [List.getElem?_range hi] at h2
          cases h2; exact k6' i x hi h1⟩
  refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
  · have q : ¬ nw j < nw tb.numFields := fun c => absurd q (by show (if nw j < nw tb.numFields then (1 : W) else 0) ≠ 0; rw [ite_eq_left c]; decide)
    have q := mt (nw_lt (by omega) (by omega)).2 q
    exact fin h8 (.inr (by omega))
  · have q : nw j < nw tb.numFields := Classical.byContradiction fun c => q (by show (if nw j < nw tb.numFields then (1 : W) else 0) = 0; rw [ite_eq_right c])
    have q := (nw_lt (by omega) (by omega)).1 q
    have a27 := hA.inv.rows.lt32 ha
    refine wp_seqS (wp_ite (fun q0 => wp_pure (fin h8.dec (.inl q0))) fun q0 => wp_pure (wp_mk (cg (by omega) (by omega) (by omega)).cl.cla.clo h8.dec (mkProj_wp K.hY K.hS h8.dec.dec.inv (K.hφ.same h8.dec.dec.ffi) i27 (by omega) (u8.D _ _ ha)) ?_))
    rintro _ s9 ⟨g9, n1, rfl, p1, h9, u9⟩
    obtain ⟨n2, p3, p4⟩ := (h9.r.args ar5 (by omega) (by omega)).ld hC (List.getElem?_eq_getElem (show tb.numParams + j < B.getAppArgs.length by omega))
    rw [← nw_add] at p3
    refine wp_ev p3 (wp_popS (wp_seqS (cBo h9 (fun hc => (ih _ hc).eq _ _ _ (cg (by omega) (by omega) (by omega)) _ _ n1 n2 _ _ h9.dc p1 p4 ⟨sa.1, fun l q => sa.2 l (by rwa [Expr.fvarLeaves] at q)⟩ (aS sb _ (List.getElem_mem _))) fun w s10 g10 h10 u10 ok10 => wp_pure (wp_pure ⟨j + 1, w, g10, by rw [← nw_add]; rfl, by omega, h10, u8.trans (u9.trans u10), fun c => ⟨(hok' q0).1, fun i x h1 h2 => ?_⟩⟩))))
    by_cases e : i = j
    · subst e; obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 h2
      have := ok10 c
      rw [u8.A.name] at this; exact .cvSymm this
    · exact (hok' q0).2 i x (by omega) h2

end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.step_seta
