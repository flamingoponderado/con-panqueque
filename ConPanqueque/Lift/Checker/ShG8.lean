import ConPanqueque.Lift.Checker.ShG7

/-!
# the group: may a field be projected?

`sc_guard`.  The constructor's type is walked with its variables opened (`GdI`); what the rows say of the binders behind is carried to the front.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

/-- A number that is not in the list, and not small. -/
theorem fresh_nat (d : Nat) : ∀ l : List Nat, ∃ m, d ≤ m ∧ ∀ i, m ≤ i → i ∉ l
  | [] => ⟨d, Nat.le_refl _, fun _ _ h => nomatch h⟩
  | a :: l => let ⟨m, h1, h2⟩ := fresh_nat d l; ⟨max m (a + 1), by omega, fun i hi h => by
      rcases List.mem_cons.1 h with h | h
      · omega
      · exact h2 i (by omega) h⟩

theorem pis_succ {T B : Expr} {j : Nat} : ((Expr.forallE T B).stripPis (j + 1)).map (·.2) = (B.stripPis j).map (·.2) := by
  rw [Expr.stripPis, Option.map_map]; rfl

theorem entry_name {env : Env} {T : Name} {tb : ProjTable} (h : env.findTable? T = some tb) : tb.structName = T := by
  unfold Env.findTable? at h
  split at h
  · have := List.find?_some h; exact eq_of_beq this
  · cases h

theorem rng_lf (I : NM.Inst) : ∀ e : Expr, NM.rng (lf I e) = NM.rng e := by
  intro e
  induction e with
  | app f a h1 h2 => show max (NM.rng (lf I f)) (NM.rng (lf I a)) = _; rw [h1, h2]; rfl
  | lam f a h1 h2 => show max (NM.rng (lf I f)) (NM.rng (lf I a) - 1 + NM.rng (lf I a) / 65535) = _; rw [h1, h2]; rfl
  | forallE f a h1 h2 => show max (NM.rng (lf I f)) (NM.rng (lf I a) - 1 + NM.rng (lf I a) / 65535) = _; rw [h1, h2]; rfl
  | letE f v a h1 h3 h2 => show max (max (NM.rng (lf I f)) (NM.rng (lf I v))) (NM.rng (lf I a) - 1 + NM.rng (lf I a) / 65535) = _; rw [h1, h2, h3]; rfl
  | proj _ _ _ h => exact h
  | _ => rfl

/-- Terms under `n` values, the levels put in. -/
theorem Bd.lf' {op : List Nat} {n : Nat} {e : Expr} (I : NM.Inst) (hf : e.hasFvar = false) (h1 : NM.rng e ≤ n) (h2 : NM.rng e < 65535) : Bd op n (lf I e) := by
  exact ⟨by rw [rng_lf]; exact h1, by rw [rng_lf]; exact h2, fun l q => by rw [lf_leaves hf] at q; exact nomatch q⟩

/-- Which binders the rule looks at: the field itself, and the fields before it that are used later. -/
def gfl (C : Expr) (np n k : Nat) : Bool := decide (np ≤ k) && (decide (k = n) || structUsedLater C np (k - np))
/-- Those from `k` on. -/
def gls (C : Expr) (np n k : Nat) : List Bool := (List.range' k (n + 1 - k)).map (gfl C np n)

theorem gls_cons {C : Expr} {np n k : Nat} (h : k ≤ n) : gls C np n k = gfl C np n k :: gls C np n (k + 1) := by
  unfold gls; rw [show n + 1 - k = (n + 1 - (k + 1)) + 1 by omega, List.range'_succ, List.map_cons]
theorem gls_get {C : Expr} {np i j : Nat} (h : j ≤ i) (hj : j = i ∨ structUsedLater C np j = true) : (gls C np (np + i) 0)[np + j]? = some true := by
  unfold gls; rw [List.getElem?_map, List.getElem?_range' (by omega)]
  show some (gfl C np (np + i) (0 + 1 * (np + j))) = _
  rw [show 0 + 1 * (np + j) = np + j by omega]; unfold gfl
  rw [show np + j - np = j by omega, decide_eq_true (show np ≤ np + j by omega)]
  rcases hj with rfl | hj
  · simp
  · simp [hj]

/-- What the walk keeps, at the binder `k` (the term `x`). -/
def GdI {σ : Type} (p : Pm) (φ : HolFfiState σ) (N : Nat) (m0 : W → W) (g0 : Gs) (op : List Nat) (T b : Nat) (C : Expr) (I : NM.Inst) (np n k x : Nat) (s : St σ) : Prop :=
  ∃ g vs mc gc v E, vs.length = k ∧ k ≤ n ∧ At p (Nst m0 g0 T vs mc gc) φ N s g ∧ Arb mc gc.D b k v ∧ (∀ j, j < k → Sb (op ++ vs) (v j)) ∧ x < N1 ∧ g.D x = some E ∧ E.hasFvar = false ∧ NM.rng E ≤ k ∧ NM.rng E < 65535 ∧
    (∀ j, (C.stripPis (k + j)).map (·.2) = (E.stripPis j).map (·.2)) ∧ (Der p.env (.rows (gls C np n k) (inl I v k E 0)) → Der p.env (.rows (gls C np n 0) (lf I C)))

section
variable {σ : Type} {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop} {op : List Nat} {t : Nat}

theorem step_guard (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (hG : Cg R op t) (s : St σ) (g : Gs) (sn us i : Nat) (tb : ProjTable) (hA : At p R φ N s g) (hs : sn < 2 ^ 27) (htb : p.env.findTable? (g.A.name sn) = some tb) (hu : us < g.A.nls) (hi : i < tb.numFields) :
    wp (Nm.l_sc_guard p.C (nw sn) (nw us) (nw i)) (fun _ s' => ∃ g', At p R φ N s' g' ∧ Up g g' ∧ Der p.env (.guard (tb.entry i) (g.A.lvls us))) X s := by
  have hC := K.hY.dm
  have tk := hG.ok
  have hc := hG.cl.cla.clo
  have n0 : N0 = 2147483648 := rfl
  have bad : ∀ {s1 : St σ} {g1 : Gs} {R1 : (W → W) → Gs → Prop}, At p R1 φ N s1 g1 → X (nm [69, 114, 114]) 22 s1 := fun h => K.hY.ex _ _ _ h.inv (K.hφ.same h.ffi)
  show wp (PM.ev _ _) _ _ _
  fds K.ctx
  obtain ⟨Rl, row⟩ := K.hT.row
  obtain ⟨w, hw⟩ := row _ _ hA.inv sn hs
  refine wp_ev hw.ix (wp_ev hw.kd (wp_ite (fun _ => wp_throw (bad hA)) fun q => ?_))
  obtain ⟨cvT, caps, hind⟩ := kind_ind ((kindW (by decide)).1 (Classical.not_not.1 q))
  obtain ⟨_, _, _, res, -, -, -, -, -, -, -, -, e1, e2⟩ := hw.gen _ hind
  refine wp_ev hw.ix (wp_ev e1 (wp_ite (fun _ => wp_throw (bad hA)) fun q => ?_))
  obtain ⟨l1, l2⟩ := e2.resolve_left fun h => q (by rw [h.1]; rfl)
  have hn := entry_name htb
  refine wp_retS (wp_sr (fun vs s' => vs = [nw res, nw sn, nw us, nw i] ∧ At p R φ N s' g) _ (by exact fun _ _ h => h) ?_ ?_)
  · refine wp_callN hA.clk (fun _ => sc_lz_wp K.ctx K.hS s.dec.clock s.dec res hA.dec.inv (Nat.le_refl _) l1) ?_
    rintro w s1 hc ⟨m1, m2, m3⟩
    have h1 : At p R φ N s1 g := ⟨by rw [m1]; exact hA.inv, by rw [m1]; exact hA.r, by rw [m2]; exact hA.ffi, hc⟩
    refine wp_ite (fun q => wp_pure ⟨g, h1, Up.refl _, .guardType (s := g.A.lvl res) (by rw [show (tb.entry i).structName = tb.structName from rfl, hn]; exact hind) l2 ?_⟩) fun _ => wp_pure ⟨rfl, h1⟩
    cases h : (g.A.lvl res).isAlwaysZero with
    | false => rfl
    | true => exact absurd q (m3.2 (Level.isAlwaysZero_iff.1 h))
  clear hA
  rintro _ s1 ⟨rfl, hA⟩
  obtain ⟨w, hw⟩ := row _ _ hA.inv sn hs
  obtain ⟨np32, nf32, c, _, _, t80, c27, cn, t84, -, -, -, -, -, nf28, -⟩ := hw.tbl tb htb
  obtain ⟨w', hw'⟩ := row _ _ hA.inv c c27
  refine wp_ev hw.ix (wp_ev t80 (wp_ev hw'.ix (wp_ev hw'.kd (wp_ite (fun _ => wp_throw (bad hA)) fun q => wp_popS ?_))))
  obtain ⟨cvC, nP, nF, T, hct⟩ := kind_ctor ((kindW (by decide)).1 (Classical.not_not.1 q))
  have hu28 := (K.hS.ok _ _ hA.inv).2.2.1
  refine wp_mk hc hA (mkConst_wp K.hY K.hS hA.dec.inv (K.hφ.same hA.dec.ffi) hs hu (by omega)) ?_
  rintro _ s2 ⟨g2, key, rfl, k1, h2, u2⟩
  have k32 := h2.inv.rows.lt32 k1
  have k0 := (h2.inv.rows.Rng k1).ad
  have hp : p.env.findProj? (g.A.name sn) i = some (tb.entry i) := by unfold Env.findProj?; rw [htb]; exact ite_eq_left hi
  rw [show (nw key <<< (32 : Nat) ||| [nw res, nw sn, nw us, nw i].getD 3 0 : W) = nw (i + 2 ^ 32 * key) by rw [BitVec.or_comm]; exact pair_or (by omega) k32]
  refine wp_popS (wp_sr (fun vs s' => vs = [nw (i + 2 ^ 32 * key), nw c, nw res, nw sn, nw us, nw i] ∧ At p R φ N s' g2) _ (by exact fun _ _ h => h) ?_ ?_)
  · refine sckG_get_wp K.hY h2 ⟨k32, by omega⟩ (by omega) k1 fun w s3 h3 q => wp_ite (fun _ => wp_pure ⟨rfl, h3⟩) fun q' => wp_pure ?_
    obtain ⟨en, e1, e2⟩ := q q'
    cases hp.symm.trans e1
    exact ⟨g2, h3, u2, e2⟩
  clear h2
  rintro _ s3 ⟨rfl, h3⟩
  have hu2 : us < g2.A.nls := Nat.lt_of_lt_of_le hu u2.A.nls
  have hct2 : p.env.find? (g2.A.name c) = some (.ctorInfo cvC nP nF T) := by rw [u2.A.name]; exact hct
  obtain ⟨ll1, ll2⟩ := K.hT.ll _ _ h3.inv us hu2
  obtain ⟨w', hw'⟩ := row _ _ h3.inv c c27
  obtain ⟨q1, _, _, _, a1, a2, a3, -⟩ := hw'.gen _ hct2
  have l28 : cvC.levelParams.length < 2 ^ 32 := by
    obtain ⟨_, -, -, ln, _⟩ := K.hT.ln _ _ h3.inv _ _ a2
    exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_trans ln (by decide))
  refine wp_ev ll1 (wp_ev hw'.ix (wp_ev a3 (wp_ite (fun _ => wp_throw (bad h3)) fun q => ?_)))
  have hl : (g2.A.lvls us).length = cvC.levelParams.length := (nw_iff (by omega) (by omega)).1 (Classical.not_not.1 q)
  refine wp_ev hw'.ix (wp_ev a1 (wp_nx hc h3 (K.hS.im X _ g2 q1 us _ K.hY h3.dec.inv (K.hφ.same h3.dec.ffi) a2 hu2) ?_))
  rintro _ s4 g4 h4 u4 ⟨I, rfl, i1, i2⟩
  have hI : lf (g4.A.inst I) cvC.type = cvC.type.instantiateLevelParams cvC.levelParams (g2.A.lvls us) := by rw [i2]; exact NM.Inst.mk'_inst _ hl
  rw [u2.A.lvls us hu] at hI
  have u24 := u2.trans u4
  obtain ⟨w, hw⟩ := row _ _ h4.inv sn hs
  obtain ⟨-, -, _, _, _, -, -, -, t84, -⟩ := hw.tbl tb (by rw [u24.A.name]; exact htb)
  refine wp_ev hw.ix (wp_ev t84 (wp_ev (ld_top K hG h4.r) (wp_ite (fun _ => wp_throw (bad h4)) fun q => ?_)))
  have q : ¬ (148176367616 : W) < nw t + (nw tb.numParams + nw i) <<< (2 : Nat) + 64 := q
  rw [nw_add, nw_shl (by omega), nw_add, show (64 : W) = nw 64 from rfl, nw_add, show (148176367616 : W) = nw 148176367616 from rfl, nw_lt (by omega) (by omega)] at q
  show wp (PM.upd (fun x => st64 p.C x 68719477760 (nw t + (nw tb.numParams + nw i + 2) <<< (2 : Nat) &&& 18446744073709551608)) _) _ _ _
  rw [nw_add, round8 (by omega) (by omega)]
  generalize hT' : (t + 4 * (tb.numParams + i + 2)) / 8 * 8 = T'
  refine ent_wp K hG h4 (by omega) (by omega) fun s5 h5 _ => ?_
  have hct4 : p.env.find? (g4.A.name c) = some (.ctorInfo cvC nP nF T) := by rw [u24.A.name]; exact hct
  obtain ⟨w', hw'⟩ := row _ _ h5.inv c c27
  obtain ⟨_, ty, _, _, -, -, -, b1, b2, -⟩ := hw'.gen _ hct4
  obtain ⟨ty1, ty2, ty3, ty4⟩ := b2
  obtain ⟨v, v1, v2⟩ := h5.inv.rdG hC ty2
  refine wp_ev hw'.ix (wp_ev b1 (wp_ev v1 (wp_ite (fun _ => wp_throw (bad h5)) fun q => ?_)))
  have hr0 : NM.rng cvC.type = 0 := by
    have := Classical.not_not.1 q
    rw [v2] at this
    exact (nw_iff (b := 0) (by have := NM.rng_le cvC.type; omega) (by decide)).1 this
  have hop := (hG.op _ _ h4.r).1
  refine wp_popS (wp_sr (fun vs s' => ∃ x, vs = [nw (tb.numParams + i), nw x, nw t, nw (tb.numParams + i), nw tb.numParams, nw I, nw (i + 2 ^ 32 * key), nw c, nw res, nw sn, nw us, nw i] ∧
    ∃ g' vs mc gc, vs.length = tb.numParams + i ∧ At p (Nst s4.mem g4 T' vs mc gc) φ N s' g' ∧ Der p.env (.rows (gls cvC.type tb.numParams (tb.numParams + i) 0) (lf (g4.A.inst I) cvC.type))) _ (by exact fun _ _ h => h)
    (wp_while (fun vs s' => ∃ k x, vs = [nw k, nw x, nw t, nw (tb.numParams + i), nw tb.numParams, nw I, nw (i + 2 ^ 32 * key), nw c, nw res, nw sn, nw us, nw i] ∧ GdI p φ N s4.mem g4 op T' t cvC.type (g4.A.inst I) tb.numParams (tb.numParams + i) k x s') ?_ ?_) ?_)
  · rintro _ s6 ⟨k, x, rfl, g6, vs, mc, gc, v, E, vk, kn, h6, ar, sv, x1, x2, x3, x4, x5, x6, x7⟩
    have h6 := h6.dec
    refine ⟨1, rfl, fun q => absurd q (by decide), fun _ => ?_⟩
    revert h6; generalize s6.dec = s6; intro h6
    obtain ⟨tg, y1, y2, _, rr, t1, -, -, -, r1, r2, r3, -⟩ := h6.inv.dec hC x2
    refine wp_ev r1 (wp_ite (fun _ => wp_throw (bad h6)) fun q => ?_)
    obtain rfl := (tgt t1 (by decide)).1 (Classical.not_not.1 q)
    cases rr with | @pi _ _ _ D B d1 d2 d3 d4 =>
    have fD : D.hasFvar = false ∧ B.hasFvar = false := by rw [Expr.hasFvar, Bool.or_eq_false_iff] at x3; exact x3
    have hE : Bd [] k (bn 6 D B) := ⟨x4, x5, fun l q => by
      have q : l ∈ (Expr.forallE D B).fvarLeaves := q
      rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar x3] at q; exact nomatch q⟩
    obtain ⟨bD, bB⟩ := bn_bd' hE
    have bD' : Bd (op ++ vs) k (lf (g4.A.inst I) D) := Bd.lf' _ fD.1 bD.1 bD.2.1
    have bB' : Bd op (k + 1) (lf (g4.A.inst I) B) := Bd.lf' _ fD.2 bB.1 bB.2.1
    have hG' : ∀ {vs mc gc}, Cg (Nst s4.mem g4 T' vs mc gc) (op ++ vs) T' := fun {vs mc gc} => by rw [← hop]; exact Nst.cg ⟨by omega, by omega, by omega⟩
    have uI : g4.A.Ext g6.A := h6.r.A
    have hII := uI.inst I i1
    refine wp_ev r2 (cA h6 (sc_instl_wp K.ctx K.hY K.hS hG'.cl hG'.tp K.hφ h6.dec d1 (by omega) (h6.dec.r.arb ar (by omega) (by omega)) (by rw [show ssp _ = _ from h6.dec.r.top]; omega) bD.2.1 bD.1 (Nat.lt_of_lt_of_le i1 uI.nin)) fun s7 g7 d h7 u7 e1 => wp_popS ?_)
    rw [hII] at e1
    have sD : Sb (op ++ vs) (inl (g4.A.inst I) v k D 0) := bD'.ins sv
    refine wp_sq (fun vs' s' => vs' = [nw d, nw k, nw x, nw t, nw (tb.numParams + i), nw tb.numParams, nw I, nw (i + 2 ^ 32 * key), nw c, nw res, nw sn, nw us, nw i] ∧ ∃ g', At p (Nst s4.mem g4 T' vs mc gc) φ N s' g' ∧ Up g7 g' ∧
      (gfl cvC.type tb.numParams (tb.numParams + i) k = true → Irr p.env (inl (g4.A.inst I) v k D 0))) (fun _ _ => False) (fun _ _ => False) (fun _ _ => False) (by exact fun _ _ h => h.elim) (by exact fun _ _ h => h.elim) (by exact fun _ _ h => h.elim) ?_ ?_
    · refine wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, g7, h7, Up.refl _, fun h => ?_⟩
      · obtain ⟨_, _, y3, _, rr, -, -, -, -, -, -, r3, -⟩ := h7.inv.dec hC (u7.D _ _ x2)
        cases rr with | @pi _ _ _ _ _ _ d2' _ _ =>
        have := (h7.inv.rows.Rng d2').ad
        obtain ⟨w, w1, w2⟩ := K.hT.m1 _ _ h7.inv y3 B (by omega) d2'
        refine wp_ev r3 (wp_ev w1 (wp_ite (fun q' => wp_pure ⟨rfl, g7, h7, Up.refl _, fun h => ?_⟩) fun _ => ?_))
        · exfalso
          obtain ⟨q1, q2⟩ := BitVec.or_eq_zero_iff.1 q'
          have q1 : ¬ nw k = nw (tb.numParams + i) := fun c => by
            have q1 : (if nw k = nw (tb.numParams + i) then 1 else 0 : W) = 0 := q1
            rw [ite_eq_left c] at q1; exact absurd q1 (by decide)
          unfold gfl at h
          rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
          obtain ⟨a, b⟩ := h
          rcases b with b | b
          · exact q1 (by rw [b])
          · have := x6 1
            rw [pis_succ] at this
            unfold structUsedLater at b
            rw [show tb.numParams + (k - tb.numParams) + 1 = k + 1 by omega] at b
            cases e : cvC.type.stripPis (k + 1) with
            | none => rw [e] at b; cases b
            | some z =>
              rw [e] at b this
              have : z.2 = B := Option.some.inj this
              have b : z.2.hasLooseBVarB 0 = true := b
              rw [this, w2 q2] at b; cases b
        · exact cBo h7 (fun hc => (ih _ hc).isprop _ _ _ hG' _ _ d _ h7.dc e1 sD) fun w s8 g8 h8 u8 ok => wp_ite (fun _ => wp_throw (bad h8)) fun q => wp_pure ⟨rfl, g8, h8, u8, fun _ => ok q⟩
      · unfold gfl at h
        rw [Bool.and_eq_true, decide_eq_true_eq] at h
        exact absurd ((nw_le (by omega) (by omega)).2 h.1) q
    clear h7
    rintro _ s7 ⟨rfl, g8, h7, u8, hirr⟩
    -- the rows from here on
    have cons : ∀ {u : Nat}, Opens u (inl (g4.A.inst I) v k D 0) (inl (g4.A.inst I) v k B 1) → Der p.env (.rows (gls cvC.type tb.numParams (tb.numParams + i) (k + 1)) ((inl (g4.A.inst I) v k B 1).instantiate1 (.fvar u (inl (g4.A.inst I) v k D 0)))) →
        Der p.env (.rows (gls cvC.type tb.numParams (tb.numParams + i) 0) (lf (g4.A.inst I) cvC.type)) := fun o h => x7 (by
      rw [gls_cons kn]
      show Der p.env (.rows _ (.forallE (inl (g4.A.inst I) v k D 0) (inl (g4.A.inst I) v k B 1)))
      cases hf : gfl cvC.type tb.numParams (tb.numParams + i) k with
      | false => exact .rowsCons (s := default) (w := .zero) o (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) h
      | true => obtain ⟨S, w, a, b, c⟩ := hirr hf; exact .rowsCons o (fun _ => a) (fun _ => b) (fun _ => c) h)
    refine wp_seqS (wp_ite (fun q => wp_pure ?_) fun q => wp_pure ?_)
    · obtain rfl : k = tb.numParams + i := (nw_iff (by omega) (by omega)).1 q
      refine ⟨x, rfl, g8, vs, mc, gc, vk, h7, ?_⟩
      obtain ⟨m, m1, m2⟩ := fresh_nat (d + 1) (op ++ vs)
      refine cons (u := m) ⟨(h7.inv.rows.wscoped _ _ (u8.D _ _ e1)).mono m1, fun l q c => m2 m (Nat.le_refl _) (c ▸ (leaves_ins _ 1 q).elim (fun q => List.mem_append_left _ (bB'.2.2 l q).1) fun ⟨j, hj, q⟩ => ((sv j hj).2 l q).1)⟩ ?_
      unfold gls
      rw [show tb.numParams + i + 1 - (tb.numParams + i + 1) = 0 by omega]
      exact .rowsNil
    · have hk : k < tb.numParams + i := Nat.lt_of_le_of_ne kn fun c => q (by show nw k = nw (tb.numParams + i); rw [c])
      refine open_wp K.hY K.hS K.hφ h7 (u8.D _ _ e1) fun u s8 g9 h8 u9 du uf uw => ?_
      rw [hop] at uf
      refine push_wp K (by rw [hG.ss _ _ h4.r]; omega) h8 ar (by omega) (by rw [hG.ss _ _ h4.r]; exact Nat.le_refl _) (by omega) (by omega) (by omega) du (by rw [show ([nw d, nw k, nw x, nw t, nw (tb.numParams + i), nw tb.numParams, nw I, nw (i + 2 ^ 32 * key), nw c, nw res, nw sn, nw us, nw i].getD 1 0 : W) = nw k from rfl, nw_shl (by omega)]; exact nw_add _ _) fun s9 h9 ar9 => ?_
      obtain ⟨_, _, y3, _, rr, -, -, -, -, -, -, r3, -⟩ := h9.inv.dec hC ((u7.trans (u8.trans u9)).D _ _ x2)
      cases rr with | @pi _ _ _ _ _ _ d2' _ d4' =>
      refine wp_ev r3 (wp_pure ⟨k + 1, y3, ?_, g9, vs ++ [u], s9.mem, g9, NM.Sh.cons (.fvar u (inl (g4.A.inst I) v k D 0)) v, B, by rw [List.length_append, vk]; rfl, hk, h9, ar9, ?_, Nat.lt_trans d4' x1, d2', fD.2, bB.1, bB.2.1, fun j => ?_, fun h => ?_⟩)
      · show [nw k + 1, _, _, _, _, _, _, _, _, _, _, _] = _
        rw [show (nw k + 1 : W) = nw (k + 1) from nw_add k 1]
      · rw [← List.append_assoc]; exact Sb.cons sv sD
      · rw [show k + 1 + j = k + (j + 1) by omega, x6, pis_succ]
      · refine cons (opens_ins uw uf (bB'.mono fun _ h => List.mem_append_left _ h).2.2 sv) ?_
        rw [inl, ins_cons (Sb.cl sv)]; exact h
  · refine ⟨0, ty, by rw [← nw_add tb.numParams i]; rfl, g4, [], s5.mem, g4, fun _ => default, cvC.type, rfl, Nat.zero_le _, ?_, ⟨by omega, by omega, by omega, fun j hj => absurd hj (Nat.not_lt_zero _)⟩, fun j hj => absurd hj (Nat.not_lt_zero _), ty1, ty2, ty3, by omega, by omega, fun j => by rw [Nat.zero_add], fun h => ?_⟩
    · exact h5
    · rwa [inl_out (bounded_of_rng (by omega) (Nat.le_of_eq hr0))] at h
  · rintro _ s6 ⟨x, rfl, g6, vs, mc, gc, vk, h6, hd⟩
    refine wp_seqS (close_wp K.hY K.hS K.hφ h6 vk.symm fun _ s7 g7 h7 u7 => wp_pure ?_)
    refine out_wp K hG h4 h7 fun s8 h8 u8 => wp_seqS ?_
    have gd : Der p.env (.guard (tb.entry i) (g.A.lvls us)) :=
      .guardRows (show p.env.find? tb.ctor = _ by rw [← cn]; exact hct) (fun j h1 h2 => gls_get h1 h2) (by rw [← hI]; exact hd)
    refine sckG_put_wp K.hY hc K.hφ h8 ⟨k32, by omega⟩ (by omega) ((u4.trans u8).D _ _ k1) hp gd fun _ s9 h9 => wp_pure (wp_pure ⟨g7, h9, u24.trans u8, gd⟩)

end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.step_guard
