import ConPanqueque.Lift.Trial.GtNop

/-!
# Trial: `pg_natop_eqs`

**`natop_eqs_wp`**: the equations that the program checks are con-leche's.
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
  {L : List (W × Expr)} {a b c d l : W} {F T E : Expr} {u : Level}

theorem vty2 {t : W} {T : Expr} (h : (t, T) ∈ L) : VtyL L [t, t] 0 [T, T] := fun k hk => by
  have : k = 0 ∨ k = 1 := by simp at hk; omega
  rcases this with rfl | rfl <;> exact ⟨t, rfl, h⟩
theorem vty0 {t : W} {T : Expr} (h : (t, T) ∈ L) : VtyL L [t, t] 0 [T] := fun k hk => by
  obtain rfl : k = 0 := by simp at hk; omega
  exact ⟨t, rfl, h⟩
theorem vty1 {t : W} {T : Expr} (h : (t, T) ∈ L) : VtyL L [t, t] 1 [T] := fun k hk => by
  obtain rfl : k = 0 := by simp at hk; omega
  exact ⟨t, rfl, h⟩
theorem vtyn {tw : List W} {i : Nat} : VtyL L tw i [] := fun k hk => absurd hk (Nat.not_lt_zero k)

theorem eqLs_nil {M : Name → List Nat → V} : EqLs M [] := fun _ h => nomatch h
theorem EqLs.cons {M : Name → List Nat → V} {q : Nat × List Expr × Expr × Expr} {l} (h : NM.EqT M q.1 q.2.1 q.2.2.1 q.2.2.2) (h' : EqLs M l) : EqLs M (q :: l) := fun _ hq => by
  rcases List.mem_cons.1 hq with rfl | hq
  · exact h
  · exact h' _ hq

set_option maxRecDepth 8000 in
theorem pg_op1_wp' [Kept NoW R] {m : Name} (n : Name) (v : Expr) [Has R (CurR n v)] (hn : m ≠ n) (h : Blt V Z R Q0 P L s') {j : Nat} (hj : j < 2 ^ 27) (e : Q0.fs.atoms.name j = m) (h1 : (b, E) ∈ L) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 111, 112, 49]) [nw j, b]) (fun w s2 => Blt V Z R Q0 P ((w, .app (.const m []) E) :: L) s2) X s' := by
  have := pg_op1_wp (X := X) (n := n) (v := v) h hj e h1
  rwa [ite_eq_right hn] at this
set_option maxRecDepth 8000 in
theorem pg_op2_wp' [Kept NoW R] {m : Name} (n : Name) (v : Expr) [Has R (CurR n v)] (hn : m ≠ n) (h : Blt V Z R Q0 P L s') {j : Nat} (hj : j < 2 ^ 27) (e : Q0.fs.atoms.name j = m) (h1 : (b, E) ∈ L) (h2 : (c, F) ∈ L) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 111, 112, 50]) [nw j, b, c]) (fun w s2 => Blt V Z R Q0 P ((w, .app (.app (.const m []) E) F) :: L) s2) X s' := by
  have := pg_op2_wp (X := X) (n := n) (v := v) h hj e h1 h2
  rwa [ite_eq_right hn] at this

theorem pure_seqQ {k : List W → PM σ SR} {Q : SR → St σ → Prop} {vs : List W} {s : St σ} (h : wp (k vs) Q X s) : wp (PM.pure (SR.norm vs)) (seqQ k Q X) X s := wp_pure h
theorem pure_popQ {f : List W → List W} {Q : SR → St σ → Prop} {vs : List W} {s : St σ} (h : wp (PM.pure (SR.norm (f vs))) Q X s) : wp (PM.pure (SR.norm vs)) (popQ f Q) X s := wp_pure h.1
/-- Down to the next call. -/
macro "cl2" : tactic => `(tactic| repeat (first | skp | (refine pure_seqQ ?_; nrm) | (refine pure_popQ ?_; nrm) | refine wp_popS ?_ | refine wp_seqS ?_ | refine wp_retS ?_))

set_option hygiene false in
/-- One equation: the types of the variables, the type, the two sides. -/
macro "eqv " i:term:max y:term:max t:term:max T:term:max A:term:max B:term:max : tactic => `(tactic| (refine callT (pg_eqv_wp Y zE hR (i := $i) (tys := $y) (tT := $T) (A := $A) (E := $B) h.dec $t (by simp) (by decide) (by mm) (by mm) (by mm) (by first | trivial | exact ⟨sco_c, trivial⟩ | exact ⟨sco_c, sco_c, trivial⟩) sco_c (by sco) (by sco)) fun _ _ h => ?_))

set_option hygiene false in
macro "done " t:term : tactic => `(tactic| exact wp_pure (((h.re fun _ _ q => ⟨q.1.1, q.2⟩).sub fun _ hp => by mm; exact hp).monoP $t))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- **`pg_natop_eqs`.** -/
theorem natop_eqs_wp (Y : Gy G) {i : Nat} (hi : i ≤ 5 ∨ i = 14) {v : Expr} [hK : Kept GaW R] [Has R CelR] [Has R (CurR (opN i) v)] (hz : ∀ q, GaW q → Z q) (hv : ∀ d, NM.Sco d v) (h : Blt V Z (And2 R XoT) Q0 P L s') (hb : (b, v) ∈ L) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 110, 97, 116, 111, 112, 95, 101, 113, 115]) [nw i, b]) (fun _ s2 => Blt V Z (And2 R XoT) Q0 (fun m => P m ∧ EqLs m.M (eqR v i)) L s2) X s' := by
  have kE : Kept EqW R := hK.sub fun _ x => .inl x
  have kV : Kept VtW R := hK.sub fun _ x => .inr x
  have kN : Kept NoW R := kE.no
  have zE : ∀ q, EqW q → Z q := fun q x => hz q (.inl x)
  have zV : ∀ q, VtW q → Z q := fun q x => hz q (.inr x)
  have h : Blt V Z (And2 R XoT) Q0 P ((b, v) :: L) s' := h.sub (mem1 hb fun _ hp => hp)
  unfold Fd; rw [Nm.F_pg_natop_eqs G.hctx]
  show wp (Nm.l_pg_natop_eqs C _ _) _ _ _
  dsimp only [Nm.l_pg_natop_eqs, Nm.s_pg_natop_eqs]
  refine wp_retS (callT (pn_cc_wp (n := natName) (by decide) h.dec) fun nt s1 h => ?_)
  have h : Blt V Z (And2 (And2 R (RAr 300648014080 [])) XoT) Q0 P ((nt, nT) :: (b, v) :: L) s1 := h.re fun _ _ q => ⟨⟨q.1, fun j x hj => by simp at hj⟩, q.2⟩
  obtain ⟨m1, e1, h⟩ := h.pushV zV (by decide) (.head _)
  refine wp_upd (by rw [show (300648014080 : W) = 300648014080 + nw ([] : List W).length <<< (2 : Nat) by decide]; exact e1) ?_
  obtain ⟨m2, e2, h⟩ := h.pushV zV (by simp) (.head _)
  refine wp_upd (by rw [show (300648014080 + 4 : W) = 300648014080 + nw ([] ++ [nt] : List W).length <<< (2 : Nat) by rfl]; exact e2) (wp_popS ?_)
  have kA : Kept EqW (RAr (G := G) 300648014080 (([] ++ [nt]) ++ [nt])) := RAr.keptE (by simp)
  have kB : Kept NoW (RAr (G := G) 300648014080 (([] ++ [nt]) ++ [nt])) := kA.no
  have hR : ∀ g s Q, And2 R (RAr (G := G) 300648014080 (([] ++ [nt]) ++ [nt])) g s Q → RAr 300648014080 [nt, nt] g s Q := fun _ _ _ q => q.2
  bd (xo_fvar_wp h.dec (i := 0) (by decide) (.head _))
  bd (xo_fvar_wp h.dec (i := 1) (by decide) (by mm))
  bd (pn_cc_wp (n := natZeroName) (by decide) h.dec)
  bd (pg_succ_wp h.dec (E := nx) (by mm))
  bd (pg_succ_wp h.dec (E := ny) (by mm))
  generalize hw : nw i = iw
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 14 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain rfl : iw = 0 := hw.symm
    cl2
    bd (pn_app2_wp (F := v) h.dec (by mm) (E := nx) (T := nz) (by mm) (by mm)); cl2
    bd (pn_app2_wp (F := v) h.dec (by mm) (E := nx) (T := ns ny) (by mm) (by mm)); cl2
    bd (pn_app2_wp (F := v) h.dec (by mm) (E := nx) (T := ny) (by mm) (by mm)); cl2
    bd (pg_succ_wp h.dec (E := ap2 v nx ny) (by mm)); cl2
    eqv 0 [nT] (vty0 (by mm)) nT (ap2 v nx nz) nx; cl2
    eqv 0 [nT, nT] (vty2 (by mm)) nT (ap2 v nx (ns ny)) (ns (ap2 v nx ny)); cl2
    done fun _ x => ⟨x.1.1, EqLs.cons x.1.2 (EqLs.cons x.2 eqLs_nil)⟩
  · obtain rfl : iw = 1 := hw.symm
    cl2
    bd (pn_app2_wp (F := v) h.dec (by mm) (E := nx) (T := nz) (by mm) (by mm)); cl2
    bd (pn_app2_wp (F := v) h.dec (by mm) (E := nx) (T := ns ny) (by mm) (by mm)); cl2
    bd (pn_app2_wp (F := v) h.dec (by mm) (E := nx) (T := ny) (by mm) (by mm)); cl2
    obtain ⟨_, i1, i2, e⟩ := h.cell (a := 300647710720) (n := natPredName) (by decide)
    refine wp_ev i2 ?_
    bd (pg_op1_wp' (opN 1) v (by decide +kernel) h.dec i1 e (E := ap2 v nx ny) (by mm)); cl2
    eqv 0 [nT] (vty0 (by mm)) nT (ap2 v nx nz) nx; cl2
    eqv 0 [nT, nT] (vty2 (by mm)) nT (ap2 v nx (ns ny)) (.app (.const natPredName []) (ap2 v nx ny)); cl2
    done fun _ x => ⟨x.1.1, EqLs.cons x.1.2 (EqLs.cons x.2 eqLs_nil)⟩
  · obtain rfl : iw = 2 := hw.symm
    cl2
    bd (pn_app2_wp (F := v) h.dec (by mm) (E := nx) (T := nz) (by mm) (by mm)); cl2
    bd (pn_app2_wp (F := v) h.dec (by mm) (E := nx) (T := ns ny) (by mm) (by mm)); cl2
    bd (pn_app2_wp (F := v) h.dec (by mm) (E := nx) (T := ny) (by mm) (by mm)); cl2
    obtain ⟨_, i1, i2, e⟩ := h.cell (a := 68719477272) (n := natAddName) (by decide)
    refine wp_ev i2 ?_
    bd (pg_op2_wp' (opN 2) v (by decide +kernel) h.dec i1 e (E := ap2 v nx ny) (F := nx) (by mm) (by mm)); cl2
    eqv 0 [nT] (vty0 (by mm)) nT (ap2 v nx nz) nz; cl2
    eqv 0 [nT, nT] (vty2 (by mm)) nT (ap2 v nx (ns ny)) (ap2 (.const natAddName []) (ap2 v nx ny) nx); cl2
    done fun _ x => ⟨x.1.1, EqLs.cons x.1.2 (EqLs.cons x.2 eqLs_nil)⟩
  · obtain rfl : iw = 3 := hw.symm
    cl2
    bd (pn_app2_wp (F := v) h.dec (by mm) (E := nx) (T := nz) (by mm) (by mm)); cl2
    bd (pn_app2_wp (F := v) h.dec (by mm) (E := nx) (T := ns ny) (by mm) (by mm)); cl2
    bd (pn_app2_wp (F := v) h.dec (by mm) (E := nx) (T := ny) (by mm) (by mm)); cl2
    bd (pg_succ_wp h.dec (E := nz) (by mm)); cl2
    obtain ⟨_, i1, i2, e⟩ := h.cell (a := 68719477288) (n := natMulName) (by decide)
    refine wp_ev i2 ?_
    bd (pg_op2_wp' (opN 3) v (by decide +kernel) h.dec i1 e (E := ap2 v nx ny) (F := nx) (by mm) (by mm)); cl2
    eqv 0 [nT] (vty0 (by mm)) nT (ap2 v nx nz) (ns nz); cl2
    eqv 0 [nT, nT] (vty2 (by mm)) nT (ap2 v nx (ns ny)) (ap2 (.const natMulName []) (ap2 v nx ny) nx); cl2
    done fun _ x => ⟨x.1.1, EqLs.cons x.1.2 (EqLs.cons x.2 eqLs_nil)⟩
  · obtain rfl : iw = 4 := hw.symm
    cl2
    bd (pn_cc_wp (n := boolTrueName) (by decide) h.dec); cl2
    bd (pn_cc_wp (n := boolFalseName) (by decide) h.dec); cl2
    bd (pn_cc_wp (n := boolName) (by decide) h.dec); cl2
    bd (pn_app2_wp (F := v) h.dec (by mm) (E := nx) (T := ny) (by mm) (by mm)); cl2
    bd (pn_app2_wp (F := v) h.dec (by mm) (E := ns nx) (T := ns ny) (by mm) (by mm)); cl2
    bd (pn_app2_wp (F := v) h.dec (by mm) (E := ns nx) (T := nz) (by mm) (by mm)); cl2
    bd (pn_app2_wp (F := v) h.dec (by mm) (E := nz) (T := nz) (by mm) (by mm)); cl2
    eqv 0 [] (vtyn (i := 0)) bT (ap2 v nz nz) (.const boolTrueName []); cl2
    bd (pn_app2_wp (F := v) h.dec (by mm) (E := nz) (T := ns ny) (by mm) (by mm)); cl2
    eqv 1 [nT] (vty1 (by mm)) bT (ap2 v nz (ns ny)) (.const boolFalseName []); cl2
    eqv 0 [nT] (vty0 (by mm)) bT (ap2 v (ns nx) nz) (.const boolFalseName []); cl2
    eqv 0 [nT, nT] (vty2 (by mm)) bT (ap2 v (ns nx) (ns ny)) (ap2 v nx ny); cl2
    done fun _ x => ⟨x.1.1.1.1, EqLs.cons x.1.1.1.2 (EqLs.cons x.1.1.2 (EqLs.cons x.1.2 (EqLs.cons x.2 eqLs_nil)))⟩
  · obtain rfl : iw = 5 := hw.symm
    cl2
    bd (pn_cc_wp (n := boolTrueName) (by decide) h.dec); cl2
    bd (pn_cc_wp (n := boolFalseName) (by decide) h.dec); cl2
    bd (pn_cc_wp (n := boolName) (by decide) h.dec); cl2
    bd (pn_app2_wp (F := v) h.dec (by mm) (E := nx) (T := ny) (by mm) (by mm)); cl2
    bd (pn_app2_wp (F := v) h.dec (by mm) (E := ns nx) (T := ns ny) (by mm) (by mm)); cl2
    bd (pn_app2_wp (F := v) h.dec (by mm) (E := ns nx) (T := nz) (by mm) (by mm)); cl2
    bd (pn_app2_wp (F := v) h.dec (by mm) (E := nz) (T := ny) (by mm) (by mm)); cl2
    eqv 1 [nT] (vty1 (by mm)) bT (ap2 v nz ny) (.const boolTrueName []); cl2
    eqv 0 [nT] (vty0 (by mm)) bT (ap2 v (ns nx) nz) (.const boolFalseName []); cl2
    eqv 0 [nT, nT] (vty2 (by mm)) bT (ap2 v (ns nx) (ns ny)) (ap2 v nx ny); cl2
    done fun _ x => ⟨x.1.1.1, EqLs.cons x.1.1.2 (EqLs.cons x.1.2 (EqLs.cons x.2 eqLs_nil))⟩
  · obtain rfl : iw = 14 := hw.symm
    cl2
    bd (pn_app_wp (F := v) h.dec (by mm) (E := nz) (by mm)); cl2
    eqv 0 [] (vtyn (i := 0)) nT (.app v nz) nz; cl2
    bd (pn_app_wp (F := v) h.dec (by mm) (E := ns nx) (by mm)); cl2
    eqv 0 [nT] (vty0 (by mm)) nT (.app v (ns nx)) nx; cl2
    done fun _ x => ⟨x.1.1, EqLs.cons x.1.2 (EqLs.cons x.2 eqLs_nil)⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.natop_eqs_wp
