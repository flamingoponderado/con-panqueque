import ConPanqueque.Lift.Trial.GtDs

/-!
# Trial: the walk that puts the value in the place of the operation

**`subst_go_wp`**: the answer is a node of some term.  Nothing more is asked of it: the checker checks it as the proof of a statement.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}
universe w
section
variable {G : Gx σ C X} {g : State} {s s' : St σ} {V : Type w} [ConLeche.SetTheory V] {Z : W → Prop} {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} {Q0 : Bst G g s} {P : ConLeche.Model.EnvModel V G.env → Prop}
  {L : List (W × Expr)} {a b c d : W} {F T E Y : Expr}

/-- The words of the memo. -/
def PnW (q : W) : Prop := T64.Own pnD pnP 22 q

theorem PnW.num {q : W} (h : PnW q) : (68719483712 ≤ q.toNat ∧ q.toNat < 68719483776) ∨ (226427404288 ≤ q.toNat ∧ q.toNat < 226561622016) := pnOwn_num h
theorem PnW.gc {q : W} (h : PnW q) : GcW q := .inl (.inr (.inl (.inr h)))

theorem PnW.qu {q : W} (h : PnW q) : ¬ QuW q := fun x => by
  have h := h.num
  unfold QuW at x
  rcases x with x | x | x | x | x
  · have x := x.1; unfold NW at x; omega
  · have := x.num'; omega
  · omega
  · omega
  · omega

/-- **After a step in the memo.** -/
theorem Bst.pn (Q : Bst G g s) (h : PnPost C s s') : ∃ Q' : Bst G g s', Q.Le PnW Q' := by
  obtain ⟨h1, h2⟩ := Q.inv.fr.scan G.hA h
  exact ⟨{ Q with S := { Q.S with fe := s'.mem }, inv := Q.inv.step h.1 h1.p h2 }, ⟨h.1, rfl, fun _ _ h => h, fun _ _ h => (Nd.den_p G.hA h1.p).2 h, fun _ h => ⟨h, rfl⟩, fun q _ q3 _ => h.2.2 q q3, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩⟩

/-- **The memo**: its answers are nodes. -/
def PnV (g : State) (s : St σ) (Q : Bst G g s) : Prop := ∃ f, T64.Map64 C s.mem pnD pnP 22 f ∧ ∀ k, f k ≠ 0 → ∃ t, Q.D (f k) t

theorem PnV.kept {Z : W → Prop} (hz : ∀ q, Z q → ¬ PnW q) : Kept Z (PnV (G := G)) := ⟨fun _ _ h ⟨f, h1, h2⟩ =>
  ⟨f, h1.congr (pnL G.hA) fun q hq => h.mem q (fun x => PnW.qu hq x) (fun x => hz q x hq) (by have := pnOwn_num hq; unfold AreaG; omega), fun k hk => (h2 k hk).imp fun _ x => h.den _ _ x⟩⟩
instance : Kept NoW (PnV (G := G)) := PnV.kept fun _ x => x.elim

variable [hK : Kept PnW R]

theorem pn_get (h : Blt V Z (And2 R PnV) Q0 P L s') {N : W} {t : Expr} (_hN : (N, t) ∈ L) (h0 : N ≠ 0) :
    wp (Nm.l_tab_get C 68719483712 N) (fun w s2 => Blt V Z (And2 R PnV) Q0 P L s2 ∧ (w ≠ 0 → ∃ T, Blt V Z (And2 R PnV) Q0 P ((w, T) :: L) s2)) X s' := by
  have kN : Kept NoW R := hK.no
  have hh := h
  obtain ⟨g1, sg, Q, hq, h1, ⟨r0, f, r3, r4⟩, h2⟩ := h
  refine (T64.tab_get_wp (pnL G.hA) r3 h0).imp (fun w s2 ⟨e, e1, e2⟩ => ⟨hh.still e1 e2, fun w0 => ?_⟩) fun _ _ _ x => x
  subst e
  obtain ⟨T, a4⟩ := r4 _ w0
  have : Blt V Z (And2 R PnV) Q0 P ((f N, T) :: L) s' := ⟨g1, sg, Q, hq, h1, ⟨r0, f, r3, r4⟩, mem1 (P := fun p : W × Expr => Q.D p.1 p.2) a4 h2⟩
  exact ⟨T, this.still e1 e2⟩

theorem pn_put (hz : ∀ q, PnW q → Z q) (h : Blt V Z (And2 R PnV) Q0 P L s') {N w : W} {t : Expr} (h0 : N ≠ 0) (hw : (w, t) ∈ L) :
    wp (Nm.l_tab_put C 68719483712 N w) (fun _ s2 => Blt V Z (And2 R PnV) Q0 P L s2) X s' := by
  have hw2 := h.lt hw
  obtain ⟨g1, sg, Q, hq, h1, ⟨r0, f, r3, r4⟩, h2⟩ := h
  refine (T64.tab_put_wp (G.hE 11) (pnL G.hA) r3 h0 Q.inv.drop).imp (fun _ s2 ⟨e1, e2, e3⟩ => ?_) fun _ _ _ x => x
  obtain ⟨Q', q1⟩ := Q.pn ⟨e1, ⟨_, e2⟩, e3⟩
  refine ⟨g1, sg, Q', hq, h1.trans (q1.mono hz), ⟨hK.keep _ _ q1 r0, _, e2, fun K hk => ?_⟩, fun p hp => q1.den _ _ (h2 p hp)⟩
  unfold T64.fset at hk ⊢
  by_cases e : K = N
  · subst e
    rw [ite_eq_left rfl, lo32_small hw2]
    exact ⟨t, q1.den _ _ (h2 _ hw)⟩
  · rw [ite_eq_right e] at hk ⊢
    exact (r4 K hk).imp fun _ x => q1.den _ _ x

/-- **The memo is emptied.** -/
theorem pn_clr (hz : ∀ q, PnW q → Z q) (h : Blt V Z R Q0 P L s') : wp (Nm.l_tab_clear C 68719483712 8 4) (fun _ s2 => Blt V Z (And2 R PnV) Q0 P L s2) X s' := by
  obtain ⟨g1, sg, Q, hq, h1, r0, h2⟩ := h
  obtain ⟨f, r3⟩ := Q.inv.fr.pn
  refine (T64.tab_clear_wp (pnL G.hA) r3 Q.inv.drop).imp (fun _ s2 ⟨e1, e2, e3⟩ => ?_) fun _ _ _ x => x
  obtain ⟨Q', q1⟩ := Q.pn ⟨e1, ⟨_, e2⟩, e3⟩
  exact ⟨g1, sg, Q', hq, h1.trans (q1.mono hz), ⟨hK.keep _ _ q1 r0, _, e2, fun K hk => absurd rfl hk⟩, fun p hp => q1.den _ _ (h2 p hp)⟩

/-- The recursive call. -/
noncomputable def goSub (C : Ctx) (N : W) : PM σ W := Fd C Nm.prog (nm [112, 103, 95, 115, 117, 98, 115, 116, 95, 103, 111]) [N]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- **`pg_subst_go`.** -/
theorem subst_go_wp {n : Name} {v : Expr} [hU : Has R (CurR n v)] (hz : ∀ q, PnW q → Z q) : ∀ (z : Nat) {N : W} {t : Expr} {L : List (W × Expr)} {s' : St σ}, N.toNat = z → Blt V Z (And2 R PnV) Q0 P L s' → (N, t) ∈ L →
    wp (goSub C N) (fun w s2 => ∃ T, Blt V Z (And2 R PnV) Q0 P ((w, T) :: L) s2) X s' := by
  have kN : Kept NoW R := hK.no
  intro z
  induction z using Nat.strongRecOn with
  | _ z ih =>
  intro N t L s' hN h hm
  have hNl : 2 ^ 31 ≤ N.toNat := by obtain ⟨_, _, _, _, _, _, _, r, -⟩ := h.view hm; exact r.lo
  have n0 : N ≠ 0 := fun x => by subst x; exact absurd hNl (by decide)
  have kid : ∀ {x : W} {T : Expr} {L' : List (W × Expr)} {s2 : St σ} {κ : W → PM σ SR} {Q : SR → St σ → Prop}, x.toNat < N.toNat → Blt V Z (And2 R PnV) Q0 P L' s2 → (x, T) ∈ L' → (∀ w T' s3, Blt V Z (And2 R PnV) Q0 P ((w, T') :: L') s3 → wp (κ w) Q X s3) →
      wp (PM.call (Fd C Nm.prog (nm [112, 103, 95, 115, 117, 98, 115, 116, 95, 103, 111]) [x]) κ PM.throw) Q X s2 :=
    fun hx h2 hT hQ => wp_call ((ih _ (by omega) rfl h2.dec hT).imp (fun w s3 ⟨T', q⟩ => hQ w T' s3 q) fun _ _ _ x => wp_throw x)
  have self : ∃ T, Blt V Z (And2 R PnV) Q0 P ((N, T) :: L) s' := ⟨t, h.sub (mem1 hm fun _ hp => hp)⟩
  -- the end: the answer is noted
  have fin : ∀ {w : W} {T : Expr} {L' : List (W × Expr)} {s2 : St σ} {κ : W → PM σ SR} {Q : SR → St σ → Prop}, Blt V Z (And2 R PnV) Q0 P ((w, T) :: L') s2 → (∀ p ∈ L, p ∈ L') →
      (∀ w' s3, (∃ T, Blt V Z (And2 R PnV) Q0 P ((w, T) :: L) s3) → wp (κ w') Q X s3) → wp (PM.call (Nm.l_tab_put C 68719483712 N w) κ PM.throw) Q X s2 :=
    fun h2 hL hQ => callT (pn_put hz h2.dec n0 (.head _)) fun w' s3 q => hQ w' s3 ⟨_, q.sub fun p hp => (List.mem_cons.1 hp).elim (fun e => e ▸ .head _) fun x => .tail _ (hL _ x)⟩
  have look : ∀ {κ : W → PM σ SR} {Q : SR → St σ → Prop}, (∀ w s3, Blt V Z (And2 R PnV) Q0 P L s3 → (w ≠ 0 → ∃ T, Blt V Z (And2 R PnV) Q0 P ((w, T) :: L) s3) → wp (κ w) Q X s3) →
      wp (PM.call (Nm.l_tab_get C 68719483712 N) κ PM.throw) Q X s' :=
    fun hQ => callT (pn_get h.dec hm n0) fun w s3 q => hQ w s3 q.1 q.2
  unfold goSub Fd
  rw [Nm.F_pg_subst_go G.hctx]
  show wp (Nm.l_pg_subst_go C N) _ _ _
  dsimp only [Nm.l_pg_subst_go, Nm.s_pg_subst_go]
  have h0 := h
  obtain ⟨tg, a, b, c0, Bn, A, D, r, hBn, -, vw, hnm, u1, u2⟩ := h.view hm
  refine wp_ev r.tg ?_
  cases vw with
  | bvar e _ => cl2; exact wp_pure self
  | sort e _ _ => cl2; exact wp_pure self
  | @lit _ j x e e' j1 j2 _ _ =>
    have : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> subst e <;> cl2 <;> exact wp_pure self
  | fvar e hi o1 h1 => cl2; exact wp_pure self
  | const e e' _ h1 h2 =>
    cl2
    obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h
    obtain ⟨c, x, c1, c2, c3, c4, c5⟩ := hU.has Q hr.1
    refine wp_ev r.a (wp_ev c1 (wp_seqS (wp_ite (fun _ => wp_ev r.b (wp_ite (fun _ => wp_ev c4 (wp_pure ?_)) fun _ => ?_)) fun _ => ?_)))
    · show ∃ T, _
      exact ⟨v, g1, sg, Q, hq, h1, hr, mem1 (P := fun p : W × Expr => Q.D p.1 p.2) c5 h2⟩
    · cl2; exact wp_pure self
    · cl2; exact wp_pure self
  | @app F1 X1 o1 o2 h1 h2 =>
    cl2
    refine look fun w s3 g1 g2 => wp_ite (fun _ => ?_) fun w0 => wp_pure (g2 w0)
    cl2
    obtain ⟨a, b, r1, r2, o1, o2, g3⟩ := g1.two hm (.inl rfl)
    refine wp_ev r1 (kid o1 g3 (.head _) fun w1 T1 s4 g4 => ?_)
    obtain ⟨a, b, r1, r2, o1, o2, g5⟩ := g4.two (.tail _ (.tail _ (.tail _ hm))) (.inl rfl)
    refine wp_ev r2 (wp_popS (kid o2 g5 (.tail _ (.head _)) fun w2 T2 s5 g6 => ?_))
    cl2
    rw [Fd_ndmk G.hctx]
    refine callT (g6.dec.app (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)) fun w3 s6 g7 => ?_
    cl2
    exact fin g7 (fun p hp => by simp [hp]) fun _ s7 g8 => by cl2; exact wp_pure g8
  | @lam F1 X1 o1 o2 h1 h2 =>
    cl2
    refine look fun w s3 g1 g2 => wp_ite (fun _ => ?_) fun w0 => wp_pure (g2 w0)
    cl2
    obtain ⟨a, b, r1, r2, o1, o2, g3⟩ := g1.two hm (.inr (.inl rfl))
    refine wp_ev r1 (kid o1 g3 (.head _) fun w1 T1 s4 g4 => ?_)
    obtain ⟨a, b, r1, r2, o1, o2, g5⟩ := g4.two (.tail _ (.tail _ (.tail _ hm))) (.inr (.inl rfl))
    refine wp_ev r2 (wp_popS (kid o2 g5 (.tail _ (.head _)) fun w2 T2 s5 g6 => ?_))
    cl2
    rw [Fd_ndmk G.hctx]
    refine callT (g6.dec.lam (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)) fun w3 s6 g7 => ?_
    cl2
    exact fin g7 (fun p hp => by simp [hp]) fun _ s7 g8 => by cl2; exact wp_pure g8
  | @pi F1 X1 o1 o2 h1 h2 =>
    cl2
    refine look fun w s3 g1 g2 => wp_ite (fun _ => ?_) fun w0 => wp_pure (g2 w0)
    cl2
    obtain ⟨a, b, r1, r2, o1, o2, g3⟩ := g1.two hm (.inr (.inr rfl))
    refine wp_ev r1 (kid o1 g3 (.head _) fun w1 T1 s4 g4 => ?_)
    obtain ⟨a, b, r1, r2, o1, o2, g5⟩ := g4.two (.tail _ (.tail _ (.tail _ hm))) (.inr (.inr rfl))
    refine wp_ev r2 (wp_popS (kid o2 g5 (.tail _ (.head _)) fun w2 T2 s5 g6 => ?_))
    cl2
    rw [Fd_ndmk G.hctx]
    refine callT (g6.dec.pi (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)) fun w3 s6 g7 => ?_
    cl2
    exact fin g7 (fun p hp => by simp [hp]) fun _ s7 g8 => by cl2; exact wp_pure g8
  | @letE T1 V1 B1 o1 o2 o3 h1 h2 h3 =>
    cl2
    refine look fun w s3 g1 g2 => wp_ite (fun _ => ?_) fun w0 => wp_pure (g2 w0)
    cl2
    obtain ⟨a, b, c1, r1, r2, r3, o1, o2, o3, -, -, -, g3⟩ := g1.three hm
    refine wp_ev r1 (kid o1 g3 (.head _) fun w1 T1 s4 g4 => ?_)
    obtain ⟨a, b, c1, r1, r2, r3, o1, o2, o3, -, g5, -, -⟩ := g4.three (.tail _ (.tail _ hm))
    refine wp_ev r2 (wp_popS (kid o2 g5 (.head _) fun w2 T2 s5 g6 => ?_))
    cl2
    obtain ⟨a, b, c1, r1, r2, r3, o1, o2, o3, -, -, g7, -⟩ := g6.three (.tail _ (.tail _ (.tail _ (.tail _ hm))))
    refine wp_ev r3 (wp_popS (kid o3 g7 (.head _) fun w3 T3 s6 g8 => ?_))
    cl2
    rw [Fd_ndmk G.hctx]
    refine callT (g8.dec.letE (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.head _))) (.head _)) fun w4 s7 g9 => ?_
    cl2
    exact fin g9 (fun p hp => by simp [hp]) fun _ s7 g8 => by cl2; exact wp_pure g8
  | @proj s' i' E e e' h h1 o1 h2 =>
    cl2
    refine look fun w s3 g1 g2 => wp_ite (fun _ => ?_) fun w0 => wp_pure (g2 w0)
    cl2
    obtain ⟨j, b, r1, r2, r3, j1, j2, j3, o1, g3⟩ := g1.prj hm
    refine wp_ev r2 (kid o1 g3 (.head _) fun w1 T1 s4 g4 => ?_)
    obtain ⟨j, b, r1, r2, r3, j1, j2, j3, o1, -⟩ := g4.prj (.tail _ (.tail _ hm))
    refine wp_ev r1 (wp_ev r3 (wp_popS ?_))
    rw [Fd_ndmk G.hctx]
    refine callT (g4.dec.proj j1 j2 (.head _)) fun w3 s6 g7 => ?_
    cl2
    exact fin g7 (fun p hp => by simp [hp]) fun _ s7 g8 => by cl2; exact wp_pure g8
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.subst_go_wp
