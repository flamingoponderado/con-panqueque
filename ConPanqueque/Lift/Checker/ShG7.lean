import ConPanqueque.Lift.Checker.ShNp

/-!
# the group: two terms that are not the same

`wp_sq`: one statement after another, by what each way out of the first one says.  `sc_eq1`: `stuck_wp` for what comes after its loop.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

section
variable {σ : Type} {X : MlS → W → St σ → Prop}

/-- What each way out says: on, back from the function, on with the loop, out of it. -/
def Rq (J : List W → St σ → Prop) (B : W → St σ → Prop) (K Br : List W → St σ → Prop) : SR → St σ → Prop
  | .norm vs, s => J vs s
  | .cont vs, s => K vs s
  | .brk vs, s => Br vs s
  | .retv w, s => B w s

theorem wp_sq {m : PM σ SR} {k : List W → PM σ SR} {Q : SR → St σ → Prop} {s : St σ} (J : List W → St σ → Prop) (B : W → St σ → Prop) (K Br : List W → St σ → Prop) (hB : ∀ w s', B w s' → Q (.retv w) s') (hK : ∀ vs s', K vs s' → Q (.cont vs) s')
    (hBr : ∀ vs s', Br vs s' → Q (.brk vs) s') (h : wp m (Rq J B K Br) X s) (hJ : ∀ vs s', J vs s' → wp (k vs) Q X s') : wp (PM.seqS m k) Q X s := by
  refine wp_seqS (wp_mid _ ?_ h)
  rintro (_ | _ | _ | _) s' h
  · exact hJ _ _ h
  · exact hBr _ _ h
  · exact hK _ _ h
  · exact hB _ _ h

/-- The same where there is no loop. -/
theorem wp_sr {m : PM σ SR} {k : List W → PM σ SR} {Q : SR → St σ → Prop} {s : St σ} (J : List W → St σ → Prop) (B : W → St σ → Prop) (hB : ∀ w s', B w s' → Q (.retv w) s')
    (h : wp m (Rq J B (fun _ _ => False) fun _ _ => False) X s) (hJ : ∀ vs s', J vs s' → wp (k vs) Q X s') : wp (PM.seqS m k) Q X s := wp_sq J B _ _ hB (fun _ _ h => h.elim) (fun _ _ h => h.elim) h hJ
end

/-! ## Numerals -/

theorem raw_rd {env : Env} {E : Expr} (h : rawNatLit? E = some 0) : Der env (.rd E (.const natZeroName [])) := by
  unfold rawNatLit? at h
  split at h
  · cases h; exact .natLit
  · split at h
    · rename_i c; rw [c]; exact .rdRefl
    · cases h
  · cases h

theorem pred_rd {env : Env} {E Y : Expr} (h : (∃ k, E = .lit (.natVal (k + 1)) ∧ Y = .lit (.natVal k)) ∨ E = .app (.const natSuccName []) Y) : Der env (.rd E (.app (.const natSuccName []) Y)) := by
  rcases h with ⟨k, rfl, rfl⟩ | rfl
  · exact .natLit
  · exact .rdRefl

section
variable {σ : Type} {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop} {op : List Nat} {t : Nat}

/-- **Two terms to compare** in place of others. -/
def Lq (p : Pm) (R : (W → W) → Gs → Prop) (φ : HolFfiState σ) (N : Nat) (op : List Nat) (g : Gs) (P : Prop) (a b : Nat) (s' : St σ) : Prop :=
  ∃ g' A B, At p R φ N s' g' ∧ Up g g' ∧ g'.D a = some A ∧ g'.D b = some B ∧ Sb op A ∧ Sb op B ∧ (Der p.env (.cv A B) → P)

/-- What `sc_uc` says: 0, or the number of the definition at the head. -/
def Ucd (env : Env) (nam : Nat → Name) (E : Expr) (w : W) : Prop :=
  w = 0 ∨ ∃ c us cv v h, w = nw c ∧ c < 2 ^ 27 ∧ E.getAppFn = .const (nam c) us ∧ env.find? (nam c) = some (.defnInfo cv v h) ∧ us.length = cv.levelParams.length

theorem Ucd.d {env : Env} {nam : Nat → Name} {E : Expr} {w : W} (h : Ucd env nam E w) (q : w ≠ 0) : ∃ k us cv v h, E.getAppFn = .const k us ∧ env.find? k = some (.defnInfo cv v h) ∧ us.length = cv.levelParams.length :=
  let ⟨_, us, cv, v, h, _, _, a, b, c⟩ := h.resolve_left q; ⟨_, us, cv, v, h, a, b, c⟩

theorem cUc {α : Type} {k : W → PM σ α} {Q : α → St σ → Prop} (ih : ∀ M, M < N → Grp p φ X M) (hG : Cg R op t) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e : Nat} {E : Expr} (he : g.D e = some E) (hE : Sb op E)
    (hk : ∀ w s' g', At p R φ N s' g' → Up g g' → Ucd p.env g.A.name E w → wp (k w) Q X s') : wp (PM.call (Nm.l_sc_uc p.C (nw e)) k PM.throw) Q X s :=
  wp_callN hA.clk (fun hc => (ih _ hc).uc R op t hG _ _ e E hA.dc he hE) fun w s' _ ⟨g', h1, h2, h3⟩ => hk w s' g' (h1.le hA.dec.clk) h2 h3

theorem cPred {α : Type} {k : W → PM σ α} {Q : α → St σ → Prop} (K : Kx p φ X) (hR : Clo R) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e : Nat} {E : Expr} (he : g.D e = some E) (hE : Sb op E) (h0 : ∀ s' g', At p R φ N s' g' → Up g g' → wp (k 0) Q X s')
    (hk : ∀ s' g' r Y, At p R φ N s' g' → Up g g' → g'.D r = some Y → Sb op Y → Der p.env (.rd E (.app (.const natSuccName []) Y)) → wp (k (nw r)) Q X s') : wp (PM.call (Nm.l_sc_pred p.C (nw e)) k PM.throw) Q X s :=
  wp_callN hA.clk (fun _ => sc_pred_wp K hR hA.dec he) fun w s' _ ⟨g', h1, h2, h3⟩ => by
    rcases h3 with rfl | ⟨r, Y, rfl, a1, a2, a3, a4⟩
    · exact h0 s' g' h1 h2
    · exact hk s' g' r Y h1 h2 a1 (hE.sub (a3 hE.1) a2) (pred_rd a4)

theorem rank_ld (K : Kx p φ X) {m : W → W} {g : Gs} (h : Inv p m g) {c : Nat} (hc : c < 2 ^ 27) : ∃ w v, ld32 p.C m (98784247808 + nw c <<< (2 : Nat)) = some (nw w) ∧ ld64 p.C m (94489280512 + nw w <<< (7 : Nat) + 56) = some v := by
  obtain ⟨Rl, row⟩ := K.hT.row
  obtain ⟨w, hw⟩ := row _ _ h c hc
  have := hw.lt
  refine ⟨w, m (nw (94489280512 + 2 ^ 7 * w + 56)), hw.ix, ?_⟩
  rw [nw_shl (by omega), show (94489280512 : W) = nw 94489280512 from rfl, nw_add, show (56 : W) = nw 56 from rfl, nw_add]
  exact ld64_nw K.hY.dm (by omega) (by omega) (by omega)

/-- A tag is small enough for a shift. -/
theorem Inv.t64 (hC : Dm p.C) {m : W → W} {g : Gs} (h : Inv p m g) {n : Nat} {e : Expr} (hn : g.D n = some e) {t : W} (h1 : ld8 p.C m (nw n + 12) = some t) : BitVec.toNat t < 64 := by
  obtain ⟨t', _, _, _, r, -, -, -, -, r1, -⟩ := h.dec hC hn
  have := r.t64
  rw [← Option.some.inj (r1.symm.trans h1), nw64 (by omega)]; exact this

/-- The kind of a constant. -/
theorem kind_ld (K : Kx p φ X) {m : W → W} {g : Gs} (h : Inv p m g) {c : Nat} (hc : c < 2 ^ 27) : ∃ w k, ld32 p.C m (98784247808 + nw c <<< (2 : Nat)) = some (nw w) ∧ ld8 p.C m (94489280512 + nw w <<< (7 : Nat)) = some k ∧ BitVec.toNat k < 64 := by
  obtain ⟨Rl, row⟩ := K.hT.row
  obtain ⟨w, hw⟩ := row _ _ h c hc
  refine ⟨w, _, hw.ix, hw.kd, ?_⟩
  generalize p.env.find? (g.A.name c) = o
  have : kindOf o < 64 := by unfold kindOf; split <;> decide
  rw [nw64 (by omega)]; exact this

theorem step_eq1 (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (hG : Cg R op t) (s : St σ) (g : Gs) (a b : Nat) (A B : Expr) (hA : At p R φ N s g) (ha : g.D a = some A) (hb : g.D b = some B) (sa : Sb op A) (sb : Sb op B) :
    wp (Nm.l_sc_eq1 p.C (nw a) (nw b)) (Bo p R φ N g (Der p.env (.cv A B))) X s := by
  have hC := K.hY.dm
  have hc := hG.cl.cla.clo
  have a32 := hA.inv.rows.lt32 ha; have b32 := hA.inv.rows.lt32 hb
  show wp (PM.ev _ _) _ _ _
  fds K.ctx
  -- the same terms
  have hP : Lq p R φ N op g (Der p.env (.cv A B)) a b s := ⟨g, A, B, hA, Up.refl _, ha, hb, sa, sb, id⟩
  obtain ⟨t1, t1', q1, qa, -⟩ := hA.inv.tag hC ha
  obtain ⟨t2, t2', q2, qb, -⟩ := hA.inv.tag hC hb
  refine wp_ev q1 (wp_ev q2 (wp_retS (wp_sr (fun vs s' => vs = [nw a, nw b] ∧ Lq p R φ N op g (Der p.env (.cv A B)) a b s') (Bo p R φ N g (Der p.env (.cv A B))) (fun _ _ h => h) ?_ ?_)))
  -- two applications of one constant
  · refine wp_ite (fun _ => wp_pure ⟨rfl, hP⟩) fun q => ?_
    have n1 : t1 = 4 := Classical.byContradiction fun c => q (by rw [ite_eq_right (show ¬ nw t1 = 4 from mt (tgt t1' (by decide)).1 c)]; exact BitVec.zero_and)
    have n2 : t2 = 4 := Classical.byContradiction fun c => q (by rw [ite_eq_right (show ¬ nw t2 = 4 from mt (tgt t2' (by decide)).1 c)]; exact BitVec.and_zero)
    obtain ⟨F, Y, rfl⟩ := qa.1 n1
    obtain ⟨G, Z, rfl⟩ := qb.1 n2
    obtain ⟨-, _, _, x1, -, -, x2, -, -, x3, -⟩ := hA.inv.rdApp hC ha
    obtain ⟨-, _, _, y1, -, -, y2, -, -, y3, -⟩ := hA.inv.rdApp hC hb
    obtain ⟨tg, c, _, _, r, k1, -, -, -, r1, r2, -⟩ := hA.inv.dec hC x3
    refine wp_ev x2 (wp_ev y2 (wp_ite (fun q => wp_ev r1 (wp_ite (fun q3 => wp_ev r2 ?_) fun _ => wp_pure ⟨rfl, hP⟩)) fun _ => wp_pure ⟨rfl, hP⟩))
    obtain rfl := (nw_iff (by have := hA.inv.rows.lt32 x3; omega) (by have := hA.inv.rows.lt32 y3; omega)).1 q
    have hh := Option.some.inj (x3.symm.trans y3)
    obtain rfl := (tgt k1 (by decide)).1 q3
    have c27 : c < 2 ^ 27 := by clear hh x3 y3; revert r; generalize F.getAppFn = H; intro r; cases r; assumption
    obtain ⟨w, k, l1, l2, l3⟩ := kind_ld K hA.inv c27
    refine wp_ev l1 (wp_ev l2 (wp_pos l3 (wp_ite (fun _ => wp_pure ⟨rfl, hP⟩) fun _ => wp_popS ?_)))
    refine wp_callN hA.clk (fun _ => sc_nargs_wp K.hY hA.dec ha) ?_
    rintro _ s3 _ ⟨rfl, m1, -, h3⟩
    refine wp_popS (wp_callN h3.clk (fun _ => sc_nargs_wp K.hY h3.dec hb) ?_)
    rintro _ s4 _ ⟨rfl, m2, -, h4⟩
    refine wp_ite (fun q => wp_popS ?_) fun _ => wp_pure ⟨rfl, g, _, _, h4, Up.refl _, ha, hb, sa, sb, id⟩
    have hl := (nw_iff (by omega) (by omega)).1 q
    exact cBo h4 (fun hc => (ih _ hc).eqargs R op t hG _ _ a b _ _ h4.dc ha hb sa sb hl) fun w s5 g5 h5 u5 ok => wp_ite (fun _ => wp_pure ⟨rfl, g5, _, _, h5, u5, u5.D _ _ ha, u5.D _ _ hb, sa, sb, id⟩) fun q => wp_pure ⟨g5, h5, u5, fun _ => ok q (by rw [show (Expr.app F Y).getAppFn = (Expr.app G Z).getAppFn from hh]; exact .cvRefl)⟩
  clear hP
  rintro _ s0 ⟨rfl, hP⟩
  generalize Der p.env (.cv A B) = P at hP ⊢
  refine wp_sr (fun vs s' => vs = [nw a, nw b] ∧ Lq p R φ N op g P a b s') (Bo p R φ N g P) (fun _ _ h => h) ?_ ?_
  · obtain ⟨g0, A0, B0, h0, u0, d1, d2, sa, sb, i0⟩ := hP
    refine cFc h0 (fun hc => (ih _ hc).core R op t hG _ _ a A0 h0.dc d1 sa) fun s1 g1 r1 C1 h1 u1 c1 c2 c3 c4 => wp_popS ?_
    refine cFc h1 (fun hc => (ih _ hc).core R op t hG _ _ b B0 h1.dc (u1.D _ _ d2) sb) fun s2 g2 r2 C2 h2 u2 e1 e2 e3 e4 => wp_ite (fun _ => wp_pure ⟨rfl, g2, A0, B0, h2, u0.trans (u1.trans u2), (u1.trans u2).D _ _ d1, (u1.trans u2).D _ _ d2, sa, sb, i0⟩) fun _ => wp_popS ?_
    exact cBo h2 (fun hc => (ih _ hc).eq R op t hG _ _ r1 r2 C1 C2 h2.dc (u2.D _ _ c1) e1 (sa.sub c4 c3) (sb.sub e4 e3)) fun w s3 g3 h3 u3 ok => wp_pure ⟨g3, h3, u0.trans (u1.trans (u2.trans u3)), fun q => i0 (.cvRed c2 (.cvSymm (.cvRed e2 (.cvSymm (ok q)))))⟩
  rintro _ s1 ⟨rfl, hP⟩
  obtain ⟨g1, A1, B1, h1, u1, d1, d2, s1a, s1b, i1⟩ := id hP
  obtain ⟨_, -, a1, -⟩ := h1.inv.tag hC d1
  obtain ⟨_, -, a2, -⟩ := h1.inv.tag hC d2
  refine wp_ev a1 (wp_ev a2 (wp_pos (h1.inv.t64 hC d1 a1) (wp_pos (h1.inv.t64 hC d2 a2) (wp_sr (fun vs s' => vs = [nw a, nw b] ∧ Lq p R φ N op g P a b s') (Bo p R φ N g P) (fun _ _ h => h) ?_ ?_))))
  · refine wp_ite (fun _ => wp_popS ?_) fun _ => wp_pure ⟨rfl, hP⟩
    refine wp_callN h1.clk (fun _ => sc_np_wp K hc h1.dec d1) fun w s2 _ h2 => wp_popS ?_
    have hL : ∀ {s' : St σ} {g' : Gs}, At p R φ N s' g' → Up g1 g' → Lq p R φ N op g P a b s' := fun h u => ⟨_, A1, B1, h, u1.trans u, u.D _ _ d1, u.D _ _ d2, s1a, s1b, i1⟩
    refine wp_sr (fun vs s' => ∃ u v x y, vs = [u, v, x, y, nw a, nw b] ∧ (u = 0 ∧ Lq p R φ N op g P a b s' ∨ ∃ g3 r2 C2, v = nw r2 ∧ At p R φ N s' g3 ∧ Up g1 g3 ∧ g3.D r2 = some C2 ∧ Der p.env (.ty false A1 C2) ∧ LeavesSub C2 A1 ∧ NM.rng C2 = 0 ∧ Irr p.env C2)) (Bo p R φ N g P) (fun _ _ h => h) ?_ ?_
    · refine wp_ite (fun _ => wp_seqS ?_) fun _ => wp_pure ⟨_, _, _, _, rfl, .inl ⟨rfl, hL h2 (Up.refl _)⟩⟩
      refine cFc h2 (fun hc => (ih _ hc).inf R op t hG _ _ a A1 false h2.dc d1 s1a) fun s3 g3 r2 C2 h3 u3 c1 c2 c3 c4 => wp_pure ?_
      refine cBo h3 (fun hc => (ih _ hc).isprop R op t hG _ _ r2 C2 h3.dc c1 (s1a.sub c4 c3)) fun w s4 g4 h4 u4 ok => wp_pure ?_
      by_cases q : w = 0
      · exact ⟨_, _, _, _, rfl, .inl ⟨q, hL h4 (u3.trans u4)⟩⟩
      · exact ⟨_, _, _, _, rfl, .inr ⟨g4, r2, C2, rfl, h4, u3.trans u4, u4.D _ _ c1, c2, c3, c4, ok q⟩⟩
    rintro _ s3 ⟨u, v, x, y, rfl, h3⟩
    refine wp_ite (fun q => ?_) fun q => ?_
    · rcases h3 with ⟨-, h3⟩ | ⟨g3, _, _, -, h3, u3, -⟩
      · exact wp_pure ⟨rfl, h3⟩
      · exact wp_pure ⟨rfl, hL h3 u3⟩
    obtain ⟨g3, r2, C2, rfl, h3, u3, c1, c2, c3, c4, S, l, k1, k2, k3⟩ := h3.resolve_left fun c => q c.1
    refine cFc h3 (fun hc => (ih _ hc).inf R op t hG _ _ b B1 false h3.dc (u3.D _ _ d2) s1b) fun s4 g4 r4 C4 h4 u4 e1 e2 e3 e4 => wp_popS ?_
    exact cBo h4 (fun hc => (ih _ hc).eq R op t hG _ _ r2 r4 C2 C4 h4.dc (u4.D _ _ c1) e1 (s1a.sub c4 c3) (s1b.sub e4 e3)) fun w s5 g5 h5 u5 ok => wp_pure ⟨g5, h5, u1.trans (u3.trans (u4.trans u5)), fun q => i1 (.cvIrrel c2 k1 k2 k3)⟩
  clear hP
  rintro _ s1 ⟨rfl, hP⟩
  refine wp_sr (fun vs s' => ∃ a b, vs = [nw a, nw b] ∧ Lq p R φ N op g P a b s') (Bo p R φ N g P) (fun _ _ h => h) (wp_while (fun vs s' => ∃ a b, vs = [nw a, nw b] ∧ Lq p R φ N op g P a b s') ?_ ⟨a, b, rfl, hP⟩) ?_
  · rintro _ s1 ⟨a, b, rfl, g1, A, B, h1, u1, d1, d2, sa, sb, i1⟩
    have h1 := h1.dec
    have a32 := h1.inv.rows.lt32 d1; have b32 := h1.inv.rows.lt32 d2
    refine ⟨1, rfl, fun q => absurd q (by decide), fun _ => wp_ite (fun q => wp_pure ?_) fun _ => wp_seqS (cTick K hc h1 fun _ s2 h2 => wp_pure ?_)⟩
    · obtain rfl := (nw_iff (by omega) (by omega)).1 q
      obtain rfl := Option.some.inj (d1.symm.trans d2)
      exact ⟨g1, h1, u1, fun _ => i1 .cvRefl⟩
    clear h1
    have mA : ∀ {s' : St σ} {g' : Gs} {r : Nat} {C : Expr}, At p R φ N s' g' → Up g1 g' → g'.D r = some C → Der p.env (.rd A C) → LeavesSub C A → NM.rng C = 0 → Lq p R φ N op g P r b s' := fun h u c1 c2 c3 c4 =>
      ⟨_, _, _, h, u1.trans u, c1, u.D _ _ d2, sa.sub c4 c3, sb, fun q => i1 (.cvRed c2 q)⟩
    have mB : ∀ {s' : St σ} {g' : Gs} {r : Nat} {C : Expr}, At p R φ N s' g' → Up g1 g' → g'.D r = some C → Der p.env (.rd B C) → LeavesSub C B → NM.rng C = 0 → Lq p R φ N op g P a r s' := fun h u c1 c2 c3 c4 =>
      ⟨_, _, _, h, u1.trans u, u.D _ _ d1, c1, sa, sb.sub c4 c3, fun q => i1 (.cvSymm (.cvRed c2 (.cvSymm q)))⟩
    obtain ⟨ta, ta1, ta2, ta3, -⟩ := h2.inv.tag hC d1
    obtain ⟨tb, tb1, tb2, tb3, -⟩ := h2.inv.tag hC d2
    have tA := h2.inv.t64 hC d1 ta2; have tB := h2.inv.t64 hC d2 tb2
    refine wp_ev ta2 (wp_ev tb2 (wp_popS (wp_sq (fun vs s' => vs = [nw tb, nw ta, nw a, nw b] ∧ ∃ g2, At p R φ N s' g2 ∧ Up g1 g2) (Bo p R φ N g P) (fun _ _ => False) (fun _ _ => False) (by exact fun _ _ h => h) (fun _ _ h => h.elim) (fun _ _ h => h.elim) ?_ ?_)))
    · refine wp_ite (fun _ => wp_pos tA (wp_ite (fun _ => wp_pure ⟨rfl, g1, h2, Up.refl _⟩) fun _ => ?_)) fun _ => wp_pure ⟨rfl, g1, h2, Up.refl _⟩
      exact cBo h2 (fun hc => (ih _ hc).eq R op t hG _ _ a b A B h2.dc d1 d2 sa sb) fun w s3 g3 h3 u3 ok => wp_pure ⟨g3, h3, u1.trans u3, fun q => i1 (ok q)⟩
    clear h2
    rintro _ s2 ⟨rfl, g2, h2, u2⟩
    -- numerals
    refine wp_pos tA (wp_pos tB ?_)
    refine wp_sq (fun vs s' => vs = [nw tb, nw ta, nw a, nw b] ∧ ∃ g2, At p R φ N s' g2 ∧ Up g1 g2) (Bo p R φ N g P) (fun _ _ => False) (fun _ _ => False) (by exact fun _ _ h => h) (fun _ _ h => h.elim) (fun _ _ h => h.elim) ?_ ?_
    · refine wp_ite (fun _ => wp_pure ⟨rfl, g2, h2, u2⟩) fun _ => ?_
      refine cNum K h2 (u2.D _ _ d1) fun za s3 h3 z1 => wp_popS (cNum K h3 (u2.D _ _ d2) fun zb s4 h4 z2 => wp_popS (wp_sq (fun vs s' => vs = [zb, za, nw tb, nw ta, nw a, nw b] ∧ ∃ g2, At p R φ N s' g2 ∧ Up g1 g2) (Bo p R φ N g P) (fun _ _ => False) (fun _ _ => False) (by exact fun _ _ h => h) (fun _ _ h => h.elim) (fun _ _ h => h.elim) ?_ ?_))
      · refine wp_ite (fun q1 => wp_ite (fun q2 => wp_pure ⟨g2, h4, u1.trans u2, fun _ => i1 ?_⟩) fun _ => wp_pure ⟨rfl, g2, h4, u2⟩) fun _ => wp_pure ⟨rfl, g2, h4, u2⟩
        have z : ∀ {w : W} {E : Expr}, w = 0 → (w = nw 18446744073709551615 ∨ ∃ n, w = nw n ∧ n < 2 ^ 32 ∧ rawNatLit? E = some n) → rawNatLit? E = some 0 := fun {w E} q h => by
          rcases h with h | ⟨n, h, hn, e⟩
          · exact absurd (h.symm.trans q) (by decide)
          · obtain rfl : n = 0 := (nw_iff (b := 0) (by omega) (by decide)).1 (h.symm.trans q)
            exact e
        exact .cvRed (raw_rd (z q1 z1)) (.cvSymm (.cvRed (raw_rd (z q2 z2)) .cvRefl))
      clear h3 h4 h2
      rintro _ s3 ⟨rfl, g3, h3, u3⟩
      refine cPred K hc h3 (u3.D _ _ d1) sa (fun s4 g4 h4 u4 => wp_ite (fun _ => wp_pure ⟨rfl, g4, h4, u3.trans u4⟩) fun q => absurd rfl q) fun s4 g4 r1 Y1 h4 u4 e1 e2 e3 => wp_ite (fun _ => wp_pure ⟨rfl, g4, h4, u3.trans u4⟩) fun _ => wp_popS ?_
      refine cPred K hc h4 ((u3.trans u4).D _ _ d2) sb (fun s5 g5 h5 u5 => wp_ite (fun _ => wp_pure ⟨rfl, g5, h5, u3.trans (u4.trans u5)⟩) fun q => absurd rfl q) fun s5 g5 r2 Y2 h5 u5 f1 f2 f3 => wp_ite (fun _ => wp_pure ⟨rfl, g5, h5, u3.trans (u4.trans u5)⟩) fun _ => wp_popS ?_
      exact cBo h5 (fun hc => (ih _ hc).eq R op t hG _ _ r1 r2 Y1 Y2 h5.dc (u5.D _ _ e1) f1 e2 f2) fun w s6 g6 h6 u6 ok => wp_pure ⟨g6, h6, u1.trans (u3.trans (u4.trans (u5.trans u6))), fun q => i1 (.cvRed e3 (.cvSymm (.cvRed f3 (.cvSymm (.cvApp .cvRefl (ok q))))))⟩
    clear h2 u2
    rintro _ s2 ⟨rfl, g2, h2, u2⟩
    -- computing
    refine wp_popS (wp_sq (fun vs s' => ∃ ra, vs = [ra, nw tb, nw ta, nw a, nw b] ∧ ∃ g2, At p R φ N s' g2 ∧ Up g1 g2) (Bo p R φ N g P) (fun vs s' => ∃ a b, vs.tail.tail.tail = [nw a, nw b] ∧ Lq p R φ N op g P a b s') (fun _ _ => False) (by exact fun _ _ h => h) (by exact fun _ _ h => h) (fun _ _ h => h.elim) ?_ ?_)
    · refine wp_ite (fun _ => wp_pure ⟨0, rfl, g2, h2, u2⟩) fun _ => wp_sq (fun vs s' => ∃ ra, vs = [ra, nw tb, nw ta, nw a, nw b] ∧ ∃ g2, At p R φ N s' g2 ∧ Up g1 g2 ∧ (ra = 0 ∨ ∃ r, ra = nw r ∧ Lq p R φ N op g P r b s')) (Bo p R φ N g P) (fun vs s' => ∃ a b, vs.tail.tail.tail = [nw a, nw b] ∧ Lq p R φ N op g P a b s') (fun _ _ => False) (by exact fun _ _ h => h) (by exact fun _ _ h => h) (fun _ _ h => h.elim) ?_ ?_
      · exact cO h2 (fun hc => (ih _ hc).nat R op t hG _ _ a A h2.dc (u2.D _ _ d1) sa) (fun s3 g3 h3 u3 => wp_pure ⟨0, rfl, g3, h3, u2.trans u3, .inl rfl⟩) fun s3 g3 r C h3 u3 c1 c2 c3 c4 _ => wp_pure ⟨_, rfl, g3, h3, u2.trans u3, .inr ⟨r, rfl, mA h3 (u2.trans u3) c1 c2 c3 c4⟩⟩
      · rintro _ s3 ⟨ra, rfl, g3, h3, u3, q3⟩
        refine wp_ite (fun _ => wp_pure ⟨_, rfl, g3, h3, u3⟩) fun q => ?_
        obtain ⟨r, rfl, hr⟩ := q3.resolve_left q
        exact wp_pure ⟨r, b, rfl, hr⟩
    clear h2 u2
    rintro _ s2 ⟨ra, rfl, g2, h2, u2⟩
    refine wp_sq (fun vs s' => ∃ ra, vs = [ra, nw tb, nw ta, nw a, nw b] ∧ ∃ g2, At p R φ N s' g2 ∧ Up g1 g2) (Bo p R φ N g P) (fun vs s' => ∃ a b, vs.tail.tail.tail = [nw a, nw b] ∧ Lq p R φ N op g P a b s') (fun _ _ => False) (by exact fun _ _ h => h) (by exact fun _ _ h => h) (fun _ _ h => h.elim) ?_ ?_
    · refine wp_ite (fun _ => wp_pure ⟨ra, rfl, g2, h2, u2⟩) fun _ => wp_sq (fun vs s' => ∃ ra, vs = [ra, nw tb, nw ta, nw a, nw b] ∧ ∃ g2, At p R φ N s' g2 ∧ Up g1 g2 ∧ (ra = 0 ∨ ∃ r, ra = nw r ∧ Lq p R φ N op g P a r s')) (Bo p R φ N g P) (fun vs s' => ∃ a b, vs.tail.tail.tail = [nw a, nw b] ∧ Lq p R φ N op g P a b s') (fun _ _ => False) (by exact fun _ _ h => h) (by exact fun _ _ h => h) (fun _ _ h => h.elim) ?_ ?_
      · exact cO h2 (fun hc => (ih _ hc).nat R op t hG _ _ b B h2.dc (u2.D _ _ d2) sb) (fun s3 g3 h3 u3 => wp_pure ⟨0, rfl, g3, h3, u2.trans u3, .inl rfl⟩) fun s3 g3 r C h3 u3 c1 c2 c3 c4 _ => wp_pure ⟨_, rfl, g3, h3, u2.trans u3, .inr ⟨r, rfl, mB h3 (u2.trans u3) c1 c2 c3 c4⟩⟩
      · rintro _ s3 ⟨ra, rfl, g3, h3, u3, q3⟩
        refine wp_ite (fun _ => wp_pure ⟨_, rfl, g3, h3, u3⟩) fun q => ?_
        obtain ⟨r, rfl, hr⟩ := q3.resolve_left q
        exact wp_pure ⟨a, r, rfl, hr⟩
    clear h2 u2
    rintro _ s2 ⟨ra, rfl, g2, h2, u2⟩
    refine wp_pos tA (wp_pos tB (wp_ite (fun _ => ?_) fun _ => wp_throw (K.hY.ex _ _ _ h2.inv (K.hφ.same h2.ffi))))
    have nm : g2.A.name = g.A.name := u2.A.name.trans u1.A.name
    refine cUc ih hG h2 (u2.D _ _ d1) sa fun ua s3 g3 h3 u3 k1 => wp_popS (cUc ih hG h3 ((u2.trans u3).D _ _ d2) sb fun ub s4 g4 h4 u4 k2 => wp_popS ?_)
    rw [nm] at k1; rw [u3.A.name, nm] at k2
    have u4 := u2.trans (u3.trans u4)
    clear h2 h3 u2 u3
    -- a has no definition at its head
    refine wp_sq (fun vs s' => ua ≠ 0 ∧ ∃ ra, vs = [ub, ua, ra, nw tb, nw ta, nw a, nw b] ∧ ∃ g2, At p R φ N s' g2 ∧ Up g1 g2) (Bo p R φ N g P) (fun vs s' => ∃ a b, vs.tail.tail.tail.tail.tail = [nw a, nw b] ∧ Lq p R φ N op g P a b s') (fun vs s' => ∃ a b, vs.tail.tail.tail.tail.tail = [nw a, nw b] ∧ Lq p R φ N op g P a b s') (by exact fun _ _ h => h) (by exact fun _ _ h => h) (by exact fun _ _ h => h) ?_ ?_
    · refine wp_ite (fun q => ?_) fun q => wp_pure ⟨q, ra, rfl, g4, h4, u4⟩
      refine wp_sq (fun vs s' => ∃ ra, vs = [ub, ua, ra, nw tb, nw ta, nw a, nw b] ∧ ∃ g2, At p R φ N s' g2 ∧ Up g1 g2 ∧ (ra = 0 ∨ ∃ r C, ra = nw r ∧ g2.D r = some C ∧ Der p.env (.rd A C) ∧ LeavesSub C A ∧ NM.rng C = 0)) (Bo p R φ N g P) (fun vs s' => ∃ a b, vs.tail.tail.tail.tail.tail = [nw a, nw b] ∧ Lq p R φ N op g P a b s') (fun vs s' => ∃ a b, vs.tail.tail.tail.tail.tail = [nw a, nw b] ∧ Lq p R φ N op g P a b s') (by exact fun _ _ h => h) (by exact fun _ _ h => h) (by exact fun _ _ h => h) ?_ ?_
      · exact cO h4 (fun hc => (ih _ hc).dproj R op t hG _ _ a A h4.dc (u4.D _ _ d1) sa) (fun s3 g3 h3 u3 => wp_pure ⟨0, rfl, g3, h3, u4.trans u3, .inl rfl⟩) fun s3 g3 r C h3 u3 c1 c2 c3 c4 _ => wp_pure ⟨_, rfl, g3, h3, u4.trans u3, .inr ⟨r, C, rfl, c1, c2, c3, c4⟩⟩
      clear h4 u4
      rintro _ s2 ⟨ra, rfl, g2, h2, u2, q2⟩
      refine wp_sq (fun vs s' => ∃ ra, vs = [ub, ua, ra, nw tb, nw ta, nw a, nw b] ∧ ∃ g2, At p R φ N s' g2 ∧ Up g1 g2) (Bo p R φ N g P) (fun vs s' => ∃ a b, vs.tail.tail.tail.tail.tail = [nw a, nw b] ∧ Lq p R φ N op g P a b s') (fun vs s' => ∃ a b, vs.tail.tail.tail.tail.tail = [nw a, nw b] ∧ Lq p R φ N op g P a b s') (by exact fun _ _ h => h) (by exact fun _ _ h => h) (by exact fun _ _ h => h) ?_ ?_
      · refine wp_ite (fun q => wp_pure ⟨ra, rfl, g2, h2, u2⟩) fun q => ?_
        obtain ⟨r, C, rfl, c1, c2, c3, c4⟩ := q2.resolve_left q
        refine wp_seqS (cFc h2 (fun hc => (ih _ hc).core R op t hG _ _ r C h2.dc c1 (sa.sub c4 c3)) fun s3 g3 r3 C3 h3 u3 e1 e2 e3 e4 => wp_pure (wp_pure ⟨r3, b, rfl, mA h3 (u2.trans u3) e1 (.rdTrans c2 e2) (LeavesSub.trans' e3 c3) e4⟩))
      clear h2 u2 q2
      rintro _ s2 ⟨ra, rfl, g2, h2, u2⟩
      refine wp_sq (fun vs s' => ub ≠ 0 ∧ ∃ ra, vs = [ub, ua, ra, nw tb, nw ta, nw a, nw b] ∧ ∃ g2, At p R φ N s' g2 ∧ Up g1 g2) (Bo p R φ N g P) (fun vs s' => ∃ a b, vs.tail.tail.tail.tail.tail = [nw a, nw b] ∧ Lq p R φ N op g P a b s') (fun vs s' => ∃ a b, vs.tail.tail.tail.tail.tail = [nw a, nw b] ∧ Lq p R φ N op g P a b s') (by exact fun _ _ h => h) (by exact fun _ _ h => h) (by exact fun _ _ h => h) ?_ ?_
      · refine wp_ite (fun _ => ?_) fun q => wp_pure ⟨q, ra, rfl, g2, h2, u2⟩
        refine wp_sq (fun vs s' => ∃ ra, vs = [ub, ua, ra, nw tb, nw ta, nw a, nw b] ∧ ∃ g2, At p R φ N s' g2 ∧ Up g1 g2 ∧ (ra = 0 ∨ ∃ r C, ra = nw r ∧ g2.D r = some C ∧ Der p.env (.rd B C) ∧ LeavesSub C B ∧ NM.rng C = 0)) (Bo p R φ N g P) (fun vs s' => ∃ a b, vs.tail.tail.tail.tail.tail = [nw a, nw b] ∧ Lq p R φ N op g P a b s') (fun vs s' => ∃ a b, vs.tail.tail.tail.tail.tail = [nw a, nw b] ∧ Lq p R φ N op g P a b s') (by exact fun _ _ h => h) (by exact fun _ _ h => h) (by exact fun _ _ h => h) ?_ ?_
        · exact cO h2 (fun hc => (ih _ hc).dproj R op t hG _ _ b B h2.dc (u2.D _ _ d2) sb) (fun s3 g3 h3 u3 => wp_pure ⟨0, rfl, g3, h3, u2.trans u3, .inl rfl⟩) fun s3 g3 r C h3 u3 c1 c2 c3 c4 _ => wp_pure ⟨_, rfl, g3, h3, u2.trans u3, .inr ⟨r, C, rfl, c1, c2, c3, c4⟩⟩
        clear h2 u2
        rintro _ s2 ⟨ra, rfl, g2, h2, u2, q2⟩
        refine wp_sq (fun vs s' => ∃ ra, vs = [ub, ua, ra, nw tb, nw ta, nw a, nw b] ∧ ∃ g2, At p R φ N s' g2 ∧ Up g1 g2) (Bo p R φ N g P) (fun vs s' => ∃ a b, vs.tail.tail.tail.tail.tail = [nw a, nw b] ∧ Lq p R φ N op g P a b s') (fun vs s' => ∃ a b, vs.tail.tail.tail.tail.tail = [nw a, nw b] ∧ Lq p R φ N op g P a b s') (by exact fun _ _ h => h) (by exact fun _ _ h => h) (by exact fun _ _ h => h) ?_ ?_
        · refine wp_ite (fun q => wp_pure ⟨ra, rfl, g2, h2, u2⟩) fun q => ?_
          obtain ⟨r, C, rfl, c1, c2, c3, c4⟩ := q2.resolve_left q
          refine wp_seqS (cFc h2 (fun hc => (ih _ hc).core R op t hG _ _ r C h2.dc c1 (sb.sub c4 c3)) fun s3 g3 r3 C3 h3 u3 e1 e2 e3 e4 => wp_pure (wp_pure ⟨a, r3, rfl, mB h3 (u2.trans u3) e1 (.rdTrans c2 e2) (LeavesSub.trans' e3 c3) e4⟩))
        clear h2 u2 q2
        rintro _ s2 ⟨ra, rfl, g2, h2, u2⟩
        exact wp_pure ⟨a, b, rfl, g2, A, B, h2, u1.trans u2, u2.D _ _ d1, u2.D _ _ d2, sa, sb, i1⟩
      clear h2 u2
      rintro _ s2 ⟨q2, ra, rfl, g2, h2, u2⟩
      exact wp_seqS (cFc h2 (fun hc => (ih _ hc).dstep R op t hG _ _ b B h2.dc (u2.D _ _ d2) sb (k2.d q2)) fun s3 g3 r3 C3 h3 u3 e1 e2 e3 e4 => wp_pure (wp_pure ⟨a, r3, rfl, mB h3 (u2.trans u3) e1 e2 e3 e4⟩))
    clear h4 u4
    rintro _ s2 ⟨qa, ra, rfl, g2, h2, u2⟩
    -- b has none
    refine wp_sq (fun vs s' => ub ≠ 0 ∧ ∃ ra, vs = [ub, ua, ra, nw tb, nw ta, nw a, nw b] ∧ ∃ g2, At p R φ N s' g2 ∧ Up g1 g2) (Bo p R φ N g P) (fun vs s' => ∃ a b, vs.tail.tail.tail.tail.tail = [nw a, nw b] ∧ Lq p R φ N op g P a b s') (fun vs s' => ∃ a b, vs.tail.tail.tail.tail.tail = [nw a, nw b] ∧ Lq p R φ N op g P a b s') (by exact fun _ _ h => h) (by exact fun _ _ h => h) (by exact fun _ _ h => h) ?_ ?_
    · refine wp_ite (fun q => ?_) fun q => wp_pure ⟨q, ra, rfl, g2, h2, u2⟩
      refine wp_sq (fun vs s' => ∃ ra, vs = [ub, ua, ra, nw tb, nw ta, nw a, nw b] ∧ ∃ g2, At p R φ N s' g2 ∧ Up g1 g2 ∧ (ra = 0 ∨ ∃ r C, ra = nw r ∧ g2.D r = some C ∧ Der p.env (.rd B C) ∧ LeavesSub C B ∧ NM.rng C = 0)) (Bo p R φ N g P) (fun vs s' => ∃ a b, vs.tail.tail.tail.tail.tail = [nw a, nw b] ∧ Lq p R φ N op g P a b s') (fun vs s' => ∃ a b, vs.tail.tail.tail.tail.tail = [nw a, nw b] ∧ Lq p R φ N op g P a b s') (by exact fun _ _ h => h) (by exact fun _ _ h => h) (by exact fun _ _ h => h) ?_ ?_
      · exact cO h2 (fun hc => (ih _ hc).dproj R op t hG _ _ b B h2.dc (u2.D _ _ d2) sb) (fun s3 g3 h3 u3 => wp_pure ⟨0, rfl, g3, h3, u2.trans u3, .inl rfl⟩) fun s3 g3 r C h3 u3 c1 c2 c3 c4 _ => wp_pure ⟨_, rfl, g3, h3, u2.trans u3, .inr ⟨r, C, rfl, c1, c2, c3, c4⟩⟩
      clear h2 u2
      rintro _ s2 ⟨ra, rfl, g2, h2, u2, q2⟩
      refine wp_sq (fun vs s' => ∃ ra, vs = [ub, ua, ra, nw tb, nw ta, nw a, nw b] ∧ ∃ g2, At p R φ N s' g2 ∧ Up g1 g2) (Bo p R φ N g P) (fun vs s' => ∃ a b, vs.tail.tail.tail.tail.tail = [nw a, nw b] ∧ Lq p R φ N op g P a b s') (fun vs s' => ∃ a b, vs.tail.tail.tail.tail.tail = [nw a, nw b] ∧ Lq p R φ N op g P a b s') (by exact fun _ _ h => h) (by exact fun _ _ h => h) (by exact fun _ _ h => h) ?_ ?_
      · refine wp_ite (fun q => wp_pure ⟨ra, rfl, g2, h2, u2⟩) fun q => ?_
        obtain ⟨r, C, rfl, c1, c2, c3, c4⟩ := q2.resolve_left q
        refine wp_seqS (cFc h2 (fun hc => (ih _ hc).core R op t hG _ _ r C h2.dc c1 (sb.sub c4 c3)) fun s3 g3 r3 C3 h3 u3 e1 e2 e3 e4 => wp_pure (wp_pure ⟨a, r3, rfl, mB h3 (u2.trans u3) e1 (.rdTrans c2 e2) (LeavesSub.trans' e3 c3) e4⟩))
      clear h2 u2 q2
      rintro _ s2 ⟨ra, rfl, g2, h2, u2⟩
      exact wp_seqS (cFc h2 (fun hc => (ih _ hc).dstep R op t hG _ _ a A h2.dc (u2.D _ _ d1) sa (k1.d qa)) fun s3 g3 r3 C3 h3 u3 e1 e2 e3 e4 => wp_pure (wp_pure ⟨r3, b, rfl, mA h3 (u2.trans u3) e1 e2 e3 e4⟩))
    clear h2 u2
    rintro _ s2 ⟨qb, ra, rfl, g2, h2, u2⟩
    -- both have one
    have da := k1.d qa; have db := k2.d qb
    obtain ⟨c, us, cv, v0, hi, rfl, c27, e1, -⟩ := k1.resolve_left qa
    obtain ⟨c', us', cv', v0', hi', rfl, c27', e1', -⟩ := k2.resolve_left qb
    obtain ⟨w1, rk1, l1, l2⟩ := rank_ld K h2.inv c27
    obtain ⟨w2, rk2, l3, l4⟩ := rank_ld K h2.inv c27'
    refine wp_ev l1 (wp_ev l2 (wp_ev l3 (wp_ev l4 (wp_popS (wp_sq (fun vs s' => vs = [rk2, rk1, nw c', nw c, ra, nw tb, nw ta, nw a, nw b] ∧ ∃ g2, At p R φ N s' g2 ∧ Up g1 g2) (Bo p R φ N g P) (fun vs s' => ∃ a b, vs.tail.tail.tail.tail.tail.tail.tail = [nw a, nw b] ∧ Lq p R φ N op g P a b s') (fun vs s' => ∃ a b, vs.tail.tail.tail.tail.tail.tail.tail = [nw a, nw b] ∧ Lq p R φ N op g P a b s') (by exact fun _ _ h => h) (by exact fun _ _ h => h) (by exact fun _ _ h => h) ?_ ?_)))))
    · refine wp_ite (fun _ => ?_) fun _ => wp_pure ⟨rfl, g2, h2, u2⟩
      exact wp_seqS (cFc h2 (fun hc => (ih _ hc).dstep R op t hG _ _ a A h2.dc (u2.D _ _ d1) sa da) fun s3 g3 r3 C3 h3 u3 e1 e2 e3 e4 => wp_pure (wp_pure ⟨r3, b, rfl, mA h3 (u2.trans u3) e1 e2 e3 e4⟩))
    clear h2 u2
    rintro _ s2 ⟨rfl, g2, h2, u2⟩
    refine wp_sq (fun vs s' => vs = [rk2, rk1, nw c', nw c, ra, nw tb, nw ta, nw a, nw b] ∧ ∃ g2, At p R φ N s' g2 ∧ Up g1 g2) (Bo p R φ N g P) (fun vs s' => ∃ a b, vs.tail.tail.tail.tail.tail.tail.tail = [nw a, nw b] ∧ Lq p R φ N op g P a b s') (fun vs s' => ∃ a b, vs.tail.tail.tail.tail.tail.tail.tail = [nw a, nw b] ∧ Lq p R φ N op g P a b s') (by exact fun _ _ h => h) (by exact fun _ _ h => h) (by exact fun _ _ h => h) ?_ ?_
    · refine wp_ite (fun _ => ?_) fun _ => wp_pure ⟨rfl, g2, h2, u2⟩
      exact wp_seqS (cFc h2 (fun hc => (ih _ hc).dstep R op t hG _ _ b B h2.dc (u2.D _ _ d2) sb db) fun s3 g3 r3 C3 h3 u3 e1 e2 e3 e4 => wp_pure (wp_pure ⟨a, r3, rfl, mB h3 (u2.trans u3) e1 e2 e3 e4⟩))
    clear h2 u2
    rintro _ s2 ⟨rfl, g2, h2, u2⟩
    refine wp_sq (fun vs s' => vs = [rk2, rk1, nw c', nw c, ra, nw tb, nw ta, nw a, nw b] ∧ ∃ g2, At p R φ N s' g2 ∧ Up g1 g2) (Bo p R φ N g P) (fun vs s' => ∃ a b, vs.tail.tail.tail.tail.tail.tail.tail = [nw a, nw b] ∧ Lq p R φ N op g P a b s') (fun vs s' => ∃ a b, vs.tail.tail.tail.tail.tail.tail.tail = [nw a, nw b] ∧ Lq p R φ N op g P a b s') (by exact fun _ _ h => h) (by exact fun _ _ h => h) (by exact fun _ _ h => h) ?_ ?_
    · refine wp_ite (fun q => wp_ite (fun qt => wp_ite (fun qt' => ?_) fun _ => wp_pure ⟨rfl, g2, h2, u2⟩) fun _ => wp_pure ⟨rfl, g2, h2, u2⟩) fun _ => wp_pure ⟨rfl, g2, h2, u2⟩
      obtain rfl := (nw_iff (by omega) (by omega)).1 q
      obtain ⟨F, Y, rfl⟩ := ta3.1 ((tgt ta1 (by decide)).1 qt)
      obtain ⟨G, Z, rfl⟩ := tb3.1 ((tgt tb1 (by decide)).1 qt')
      refine wp_callN h2.clk (fun _ => sc_nargs_wp K.hY h2.dec (u2.D _ _ d1)) ?_
      rintro _ s3 _ ⟨rfl, n1, m1, h3⟩
      refine wp_popS (wp_callN h3.clk (fun _ => sc_nargs_wp K.hY h3.dec (u2.D _ _ d2)) ?_)
      rintro _ s4 _ ⟨rfl, n2, m2, h4⟩
      refine wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, g2, h4, u2⟩
      have hl := (nw_iff (by omega) (by omega)).1 q
      obtain ⟨-, _, _, x1, -, -, x2, -, -, x3, -⟩ := h4.inv.rdApp hC (u2.D _ _ d1)
      obtain ⟨-, _, _, y1, -, -, y2, -, -, y3, -⟩ := h4.inv.rdApp hC (u2.D _ _ d2)
      have x3 : g2.D x1 = some (.const (g.A.name c) us) := by rw [x3]; exact congrArg some e1
      have y3 : g2.D y1 = some (.const (g.A.name c) us') := by rw [y3]; exact congrArg some e1'
      obtain ⟨-, _, x4, -, x5, -, x6, -, -, x7⟩ := h4.inv.rdConst hC x3
      obtain ⟨-, _, y4, -, y5, -, y6, -, -, y7⟩ := h4.inv.rdConst hC y3
      refine wp_ev x2 (wp_ev x5 (wp_ev y2 (wp_ev y5 (wp_popS (wp_nx hc h4 (K.hS.les X _ g2 x4 y4 K.hY h4.dec.inv (K.hφ.same h4.dec.ffi) x6 y6) fun w s5 g5 h5 u5 ok => wp_ite (fun _ => wp_pure ⟨rfl, g5, h5, u2.trans u5⟩) fun q => wp_popS ?_)))))
      have ok := ok q
      rw [← x7, ← y7] at ok
      refine wp_sq (fun vs s' => ∃ w, vs = [w, nw (Expr.app G Z).getAppArgs.length, nw (Expr.app F Y).getAppArgs.length, rk2, rk1, nw c, nw c, ra, nw tb, nw ta, nw a, nw b] ∧ ∃ g2, At p R φ N s' g2 ∧ Up g1 g2 ∧ (w ≠ 0 → P)) (Bo p R φ N g P) (fun _ _ => False) (fun _ _ => False) (by exact fun _ _ h => h) (fun _ _ h => h.elim) (fun _ _ h => h.elim) ?_ ?_
      · exact cBo h5 (fun hc => (ih _ hc).eqargs R op t hG _ _ a b _ _ h5.dc ((u2.trans u5).D _ _ d1) ((u2.trans u5).D _ _ d2) sa sb hl) fun w s6 g6 h6 u6 ok2 => wp_pure ⟨w, rfl, g6, h6, u2.trans (u5.trans u6), fun q => i1 (ok2 q (by rw [e1, e1']; exact .cvConst ok))⟩
      · rintro _ s6 ⟨w, rfl, g6, h6, u6, ok2⟩
        exact wp_ite (fun _ => wp_pure ⟨rfl, g6, h6, u6⟩) fun q => wp_pure ⟨g6, h6, u1.trans u6, fun _ => ok2 q⟩
    clear h2 u2
    rintro _ s2 ⟨rfl, g2, h2, u2⟩
    refine wp_seqS (cFc h2 (fun hc => (ih _ hc).dstep R op t hG _ _ a A h2.dc (u2.D _ _ d1) sa da) fun s3 g3 r3 C3 h3 u3 c1 c2 c3 c4 => wp_pure ?_)
    exact cFc h3 (fun hc => (ih _ hc).dstep R op t hG _ _ b B h3.dc ((u2.trans u3).D _ _ d2) sb db) fun s4 g4 r4 C4 h4 u4 e1 e2 e3 e4 => wp_pure ⟨r3, r4, rfl, g4, C3, C4, h4, u1.trans (u2.trans (u3.trans u4)), u4.D _ _ c1, e1, sa.sub c4 c3, sb.sub e4 e3, fun q => i1 (.cvRed c2 (.cvSymm (.cvRed e2 (.cvSymm q))))⟩
  rintro _ s1 ⟨a, b, rfl, g1, A, B, h1, u1, d1, d2, sa, sb, i1⟩
  obtain ⟨ta, x1, x2, x0, r, ta1, xl1, -, xl2, ta2, x3, x4, x5⟩ := h1.inv.dec hC d1
  obtain ⟨tb, y1, y2, y0, r', tb1, yl1, -, yl2, tb2, y3, y4, y5⟩ := h1.inv.dec hC d2
  have no : ∀ {s' : St σ}, At p R φ N s' g1 → ∃ g2, At p R φ N s' g2 ∧ Up g1 g2 := fun h => ⟨g1, h, Up.refl _⟩
  refine wp_ev ta2 (wp_ev tb2 (wp_popS (wp_sq (fun vs s' => vs = [nw tb, nw ta, nw a, nw b] ∧ ∃ g2, At p R φ N s' g2 ∧ Up g1 g2) (Bo p R φ N g P) (fun _ _ => False) (fun _ _ => False) (by exact fun _ _ h => h) (fun _ _ h => h.elim) (fun _ _ h => h.elim) ?_ ?_)))
  · refine wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, no h1⟩
    obtain rfl := (tgt ta1 (by omega)).1 q
    -- constants
    refine wp_sq (fun vs s' => vs = [nw ta, nw ta, nw a, nw b] ∧ ∃ g2, At p R φ N s' g2 ∧ Up g1 g2) (Bo p R φ N g P) (fun _ _ => False) (fun _ _ => False) (by exact fun _ _ h => h) (fun _ _ h => h.elim) (fun _ _ h => h.elim) ?_ ?_
    · refine wp_ite (fun q => wp_ev x3 (wp_ev y3 (wp_ite (fun q2 => ?_) fun _ => wp_pure ⟨rfl, no h1⟩))) fun _ => wp_pure ⟨rfl, no h1⟩
      obtain rfl := (tgt ta1 (by decide)).1 q
      cases r with | const x6 x7 =>
      cases r' with | const y6 y7 =>
      obtain rfl := (nw_iff (by omega) (by omega)).1 q2
      refine wp_ev x4 (wp_ev y4 (wp_nx hc h1 (K.hS.les X _ g1 x2 y2 K.hY h1.dec.inv (K.hφ.same h1.dec.ffi) x7 y7) fun w s5 g5 h5 u5 ok => wp_ite (fun _ => wp_pure ⟨rfl, g5, h5, u5⟩) fun q => wp_pure ⟨g5, h5, u1.trans u5, fun _ => i1 (.cvConst (ok q))⟩))
    rintro _ s2 ⟨rfl, g2, h2, u2⟩
    -- projections
    refine wp_sq (fun vs s' => vs = [nw ta, nw ta, nw a, nw b] ∧ ∃ g2, At p R φ N s' g2 ∧ Up g1 g2) (Bo p R φ N g P) (fun _ _ => False) (fun _ _ => False) (by exact fun _ _ h => h) (fun _ _ h => h.elim) (fun _ _ h => h.elim) ?_ ?_
    · refine wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, g2, h2, u2⟩
      obtain rfl := (tgt ta1 (by decide)).1 q
      cases r with | proj x6 x7 x8 =>
      cases r' with | proj y6 y7 y8 =>
      obtain ⟨-, xi, p1, p2, p3, p4, p5, p6, p7, p8, -⟩ := h2.inv.rdProj hC (u2.D _ _ d1)
      obtain ⟨-, yi, q1, q2, q3, q4, q5, q6, q7, q8, -⟩ := h2.inv.rdProj hC (u2.D _ _ d2)
      refine wp_ev p5 (wp_ev q5 (wp_ite (fun e1 => wp_ev p3 (wp_ev q3 (wp_ite (fun e2 => wp_ev p4 (wp_ev q4 ?_)) fun _ => wp_pure ⟨rfl, g2, h2, u2⟩))) fun _ => wp_pure ⟨rfl, g2, h2, u2⟩))
      obtain rfl := (nw_iff (by omega) (by omega)).1 e1
      obtain rfl := (nw_iff (by omega) (by omega)).1 e2
      have hS : ∀ {s : Name} {i : Nat} {E : Expr}, Sb op (.proj s i E) → Sb op E := fun h => ⟨h.1, fun l q => h.2 l (by rwa [Expr.fvarLeaves])⟩
      exact cBo h2 (fun hc => (ih _ hc).eq R op t hG _ _ p2 q2 _ _ h2.dc p8 q8 (hS sa) (hS sb)) fun w s5 g5 h5 u5 ok => wp_ite (fun _ => wp_pure ⟨rfl, g5, h5, u2.trans u5⟩) fun q => wp_pure ⟨g5, h5, u1.trans (u2.trans u5), fun _ => i1 (by rw [p7, q7]; exact .cvProj (ok q))⟩
    clear h2 u2
    rintro _ s2 ⟨rfl, g2, h2, u2⟩
    -- applications
    refine wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, g2, h2, u2⟩
    obtain rfl := (tgt ta1 (by decide)).1 q
    cases r with | @app _ _ _ F Y x6 x7 x8 _ _ _ =>
    cases r' with | @app _ _ _ G Z y6 y7 y8 _ _ _ =>
    have a32 := h2.inv.rows.lt32 (u2.D _ _ d1); have b32 := h2.inv.rows.lt32 (u2.D _ _ d2)
    refine wp_callN h2.clk (fun _ => sc_nargs_wp K.hY h2.dec (u2.D _ _ d1)) ?_
    rintro _ s3 _ ⟨rfl, n1, m1, h3⟩
    refine wp_popS (wp_callN h3.clk (fun _ => sc_nargs_wp K.hY h3.dec (u2.D _ _ d2)) ?_)
    rintro _ s4 _ ⟨rfl, n2, m2, h4⟩
    refine wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, g2, h4, u2⟩
    have hl := (nw_iff (by omega) (by omega)).1 q
    obtain ⟨-, _, _, x1, -, -, x2, -, -, x3, -⟩ := h4.inv.rdApp hC (u2.D _ _ d1)
    obtain ⟨-, _, _, y1, -, -, y2, -, -, y3, -⟩ := h4.inv.rdApp hC (u2.D _ _ d2)
    have hS : ∀ {E : Expr}, Sb op E → Sb op E.getAppFn := fun h => h.sub (rng_args h.1).1 leaves_fn
    refine wp_ev x2 (wp_ev y2 (wp_popS (cBo h4 (fun hc => (ih _ hc).eq R op t hG _ _ x1 y1 _ _ h4.dc x3 y3 (hS sa.app.1) (hS sb.app.1)) fun w s5 g5 h5 u5 ok => wp_ite (fun _ => wp_pure ⟨rfl, g5, h5, u2.trans u5⟩) fun q => wp_popS ?_)))
    refine wp_sq (fun vs s' => ∃ w, vs = [w, nw (Expr.app G Z).getAppArgs.length, nw (Expr.app F Y).getAppArgs.length, nw 4, nw 4, nw a, nw b] ∧ ∃ g2, At p R φ N s' g2 ∧ Up g1 g2 ∧ (w ≠ 0 → P)) (Bo p R φ N g P) (fun _ _ => False) (fun _ _ => False) (by exact fun _ _ h => h) (fun _ _ h => h.elim) (fun _ _ h => h.elim) ?_ ?_
    · exact cBo h5 (fun hc => (ih _ hc).eqargs R op t hG _ _ a b _ _ h5.dc ((u2.trans u5).D _ _ d1) ((u2.trans u5).D _ _ d2) sa sb hl) fun w s6 g6 h6 u6 ok2 => wp_pure ⟨w, rfl, g6, h6, u2.trans (u5.trans u6), fun q' => i1 (ok2 q' (ok q))⟩
    · rintro _ s6 ⟨w, rfl, g6, h6, u6, ok2⟩
      exact wp_ite (fun _ => wp_pure ⟨rfl, g6, h6, u6⟩) fun q => wp_pure ⟨g6, h6, u1.trans u6, fun _ => ok2 q⟩
  clear no
  rintro _ s2 ⟨rfl, g2, h2, u2⟩
  refine wp_ite (fun q => ?_) fun _ => wp_ite (fun q => ?_) fun _ => ?_
  · obtain rfl := (tgt ta1 (by decide)).1 q
    cases r with | lam x6 x7 =>
    exact cBo h2 (fun hc => (ih _ hc).eta R op t hG _ _ a b _ _ B h2.dc (u2.D _ _ d1) (u2.D _ _ d2) sa sb) fun w s5 g5 h5 u5 ok => wp_pure ⟨g5, h5, u1.trans (u2.trans u5), fun q => i1 (ok q)⟩
  · obtain rfl := (tgt tb1 (by decide)).1 q
    cases r' with | lam y6 y7 =>
    exact cBo h2 (fun hc => (ih _ hc).eta R op t hG _ _ b a _ _ A h2.dc (u2.D _ _ d2) (u2.D _ _ d1) sb sa) fun w s5 g5 h5 u5 ok => wp_pure ⟨g5, h5, u1.trans (u2.trans u5), fun q => i1 (.cvSymm (ok q))⟩
  refine wp_sq (fun vs s' => vs = [nw tb, nw ta, nw a, nw b] ∧ ∃ g2, At p R φ N s' g2 ∧ Up g1 g2) (Bo p R φ N g P) (fun _ _ => False) (fun _ _ => False) (by exact fun _ _ h => h) (fun _ _ h => h.elim) (fun _ _ h => h.elim) ?_ ?_
  · exact cBo h2 (fun hc => (ih _ hc).seta R op t hG _ _ a b A B h2.dc (u2.D _ _ d1) (u2.D _ _ d2) sa sb) fun w s5 g5 h5 u5 ok => wp_ite (fun _ => wp_pure ⟨rfl, g5, h5, u2.trans u5⟩) fun q => wp_pure ⟨g5, h5, u1.trans (u2.trans u5), fun _ => i1 (.cvSymm (ok q))⟩
  clear h2 u2
  rintro _ s2 ⟨rfl, g2, h2, u2⟩
  refine wp_sq (fun vs s' => vs = [nw tb, nw ta, nw a, nw b] ∧ ∃ g2, At p R φ N s' g2 ∧ Up g1 g2) (Bo p R φ N g P) (fun _ _ => False) (fun _ _ => False) (by exact fun _ _ h => h) (fun _ _ h => h.elim) (fun _ _ h => h.elim) ?_ ?_
  · exact cBo h2 (fun hc => (ih _ hc).seta R op t hG _ _ b a B A h2.dc (u2.D _ _ d2) (u2.D _ _ d1) sb sa) fun w s5 g5 h5 u5 ok => wp_ite (fun _ => wp_pure ⟨rfl, g5, h5, u2.trans u5⟩) fun q => wp_pure ⟨g5, h5, u1.trans (u2.trans u5), fun _ => i1 (ok q)⟩
  clear h2 u2
  rintro _ s2 ⟨rfl, g2, h2, u2⟩
  exact wp_pure ⟨g2, h2, u1.trans u2, fun q => absurd rfl q⟩

end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.step_eq1
