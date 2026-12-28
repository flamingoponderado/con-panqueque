import ConPanqueque.Lift.Trial.GtSa

/-!
# Trial: `pg_divmod_stmts`

**`dm_stmts_wp`**: the statements that the program writes down for `Nat.div`, `Nat.mod`, `Nat.gcd` and the bit operations are con-leche's.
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

set_option maxRecDepth 8000 in
/-- The operation at hand, applied: its value. -/
theorem pg_op2_wpS [Kept NoW R] (n : Name) (v : Expr) [Has R (CurR n v)] (h : Blt V Z R Q0 P L s') {j : Nat} (hj : j < 2 ^ 27) (e : Q0.fs.atoms.name j = n) (h1 : (b, E) ∈ L) (h2 : (c, F) ∈ L) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 111, 112, 50]) [nw j, b, c]) (fun w s2 => Blt V Z R Q0 P ((w, ap2 v E F) :: L) s2) X s' := by
  have := pg_op2_wp (X := X) (n := n) (v := v) h hj e h1 h2
  rwa [ite_eq_left rfl] at this

set_option hygiene false in
/-- The operation at hand. -/
macro "oS " n:term:max E:term:max F:term:max : tactic => `(tactic| (bd (pg_op2_wpS $n v h.dec c1 c2 (E := $E) (F := $F) (by mm) (by mm)); cl2))
set_option hygiene false in
/-- Another operation. -/
macro "oO " n:term:max j:term:max e:term:max E:term:max F:term:max : tactic => `(tactic| (bd (pg_op2_wp' $n v (by decide +kernel) h.dec $j $e (E := $E) (F := $F) (by mm) (by mm)); cl2))
set_option hygiene false in
macro "bl " n:term:max E:term:max F:term:max : tactic => `(tactic| (bd (pg_ble_wp $n v (by decide +kernel) h.dec (E := $E) (F := $F) (by mm) (by mm)); cl2))
set_option hygiene false in
macro "eB " E:term:max F:term:max : tactic => `(tactic| (bd (pg_eqB_wp zB h.dec (E := $E) (F := $F) (by mm) (by mm)); cl2))
set_option hygiene false in
macro "eN " E:term:max F:term:max : tactic => `(tactic| (bd (pg_eqN_wp zB h.dec (E := $E) (F := $F) (by mm) (by mm)); cl2))
set_option hygiene false in
/-- A new row. -/
macro "sN" : tactic => `(tactic| (refine callT (st_new_wp zS h.dec) fun _ _ ⟨ew, h⟩ => ?_; cl2))
set_option hygiene false in
/-- One type. -/
macro "sT " T:term:max : tactic => `(tactic| (refine callT (st_ty_wp zS h.dec ew (E := $T) (by mm)) fun _ _ h => ?_; cl2))
set_option hygiene false in
/-- The equation. -/
macro "sE " E:term:max : tactic => `(tactic| (obtain ⟨_, e0, h⟩ := h.staE zS ew (E := $E) (by mm); refine wp_upd e0 ?_; cl2))
set_option hygiene false in
macro "sQ" : tactic => `(tactic| (refine wp_pure ⟨_, _, ?_, ?_, h⟩; · intro p hp; mm; exact hp))
macro "sR" : tactic => `(tactic| (repeat (first | exact StD.nil | refine StD.cons ?_ (by mm) ?_ | exact TyD.nil | refine TyD.cons (by mm) ?_)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`pg_divmod_stmts`.** -/
theorem dm_stmts_wp {i : Nat} (h6 : 6 ≤ i) (h13 : i ≤ 13) {v : Expr} [hS : Kept StaW R] [hB : Kept BuW R] [Has R CelR] [Has R (CurR (opN i) v)] (zS : ∀ q, StaW q → Z q) (zB : ∀ q, BuW q → Z q) (h : Blt V Z (And2 R XoT) Q0 P L s') :
    wp (Fd C Nm.prog (nm [112, 103, 95, 100, 105, 118, 109, 111, 100, 95, 115, 116, 109, 116, 115]) [nw i]) (fun _ s2 => ∃ l L', (∀ p ∈ L, p ∈ L') ∧ StD L' l (dmR v i) ∧ Blt V Z (And2 (And2 R (StaA l)) XoT) Q0 P L' s2) X s' := by
  have kN : Kept NoW R := hB.no
  unfold Fd; rw [Nm.F_pg_divmod_stmts G.hctx]
  show wp (Nm.l_pg_divmod_stmts C _) _ _ _
  dsimp only [Nm.l_pg_divmod_stmts, Nm.s_pg_divmod_stmts]
  refine wp_retS (callT (op_name_wp (i := i) h.dec (by omega)) fun w s1 h => ?_)
  obtain ⟨⟨c, rfl, c1, c2⟩, h⟩ := h
  cl2
  bd (pn_cc_wp (n := natName) (by decide) h.dec); cl2
  bd (xo_fvar_wp h.dec (i := 0) (by decide) (T := nT) (by mm)); cl2
  bd (xo_fvar_wp h.dec (i := 1) (by decide) (T := nT) (by mm)); cl2
  bd (pn_cc_wp (n := natZeroName) (by decide) h.dec); cl2
  bd (pg_succ_wp h.dec (E := nz) (by mm)); cl2
  bd (pg_succ_wp h.dec (E := one) (by mm)); cl2
  bd (pn_cc_wp (n := boolTrueName) (by decide) h.dec); cl2
  bd (pn_cc_wp (n := boolFalseName) (by decide) h.dec); cl2
  obtain ⟨_, a1, a2, a3⟩ := h.cell (a := 68719477272) (n := natAddName) (by decide)
  refine wp_ev a2 ?_
  obtain ⟨_, u1, u2, u3⟩ := h.cell (a := 68719477280) (n := natSubName) (by decide)
  refine wp_ev u2 ?_
  obtain ⟨_, t1, t2, t3⟩ := h.cell (a := 68719477288) (n := natMulName) (by decide)
  refine wp_ev t2 ?_
  obtain ⟨_, d1, d2, d3⟩ := h.cell (a := 68719477320) (n := natDivName) (by decide)
  refine wp_ev d2 ?_
  obtain ⟨_, o1, o2, o3⟩ := h.cell (a := 68719477328) (n := natModName) (by decide)
  refine wp_ev o2 ?_
  cl2
  oS (opN i) nx ny
  obtain ⟨m0, e0, h⟩ := h.sta0 zS
  refine wp_upd e0 ?_
  cl2
  generalize hw : nw i = iw
  have : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain rfl : iw = 6 := hw.symm
    cl2
    oO (opN 6) u1 u3 nx ny
    oS (opN 6) (opE 1 nx ny) ny
    bd (pg_succ_wp h.dec (E := ap2 v (opE 1 nx ny) ny) (by mm)); cl2
    bl (opN 6) ny nx
    bl (opN 6) one ny
    sN; sT nT; sT nT
    eB (opE 5 ny nx) bTr
    sT (eqB (opE 5 ny nx) bTr)
    eB (opE 5 one ny) bTr
    sT (eqB (opE 5 one ny) bTr)
    eN (ap2 v nx ny) (ns (ap2 v (opE 1 nx ny) ny))
    sE (geqN (ap2 v nx ny) (ns (ap2 v (opE 1 nx ny) ny)))
    sN; sT nT; sT nT
    eB (opE 5 ny nx) bFa
    sT (eqB (opE 5 ny nx) bFa)
    eN (ap2 v nx ny) nz
    sE (geqN (ap2 v nx ny) nz)
    sN; sT nT; sT nT
    eB (opE 5 one ny) bFa
    sT (eqB (opE 5 one ny) bFa)
    sE (geqN (ap2 v nx ny) nz)
    sQ; sR
  · obtain rfl : iw = 7 := hw.symm
    cl2
    oO (opN 7) u1 u3 nx ny
    oS (opN 7) (opE 1 nx ny) ny
    bl (opN 7) ny nx
    bl (opN 7) one ny
    sN; sT nT; sT nT
    eB (opE 5 ny nx) bTr
    sT (eqB (opE 5 ny nx) bTr)
    eB (opE 5 one ny) bTr
    sT (eqB (opE 5 one ny) bTr)
    eN (ap2 v nx ny) (ap2 v (opE 1 nx ny) ny)
    sE (geqN (ap2 v nx ny) (ap2 v (opE 1 nx ny) ny))
    sN; sT nT; sT nT
    eB (opE 5 ny nx) bFa
    sT (eqB (opE 5 ny nx) bFa)
    eN (ap2 v nx ny) nx
    sE (geqN (ap2 v nx ny) nx)
    sN; sT nT; sT nT
    eB (opE 5 one ny) bFa
    sT (eqB (opE 5 one ny) bFa)
    sE (geqN (ap2 v nx ny) nx)
    sQ; sR
  · obtain rfl : iw = 8 := hw.symm
    cl2
    oO (opN 8) o1 o3 ny nx
    oS (opN 8) (opE 7 ny nx) nx
    bl (opN 8) one nx
    sN; sT nT; sT nT
    eB (opE 5 one nx) bTr
    sT (eqB (opE 5 one nx) bTr)
    eN (ap2 v nx ny) (ap2 v (opE 7 ny nx) nx)
    sE (geqN (ap2 v nx ny) (ap2 v (opE 7 ny nx) nx))
    sN; sT nT; sT nT
    eB (opE 5 one nx) bFa
    sT (eqB (opE 5 one nx) bFa)
    eN (ap2 v nx ny) ny
    sE (geqN (ap2 v nx ny) ny)
    sQ; sR
  · obtain rfl : iw = 9 := hw.symm
    cl2
    oO (opN 9) d1 d3 nx two
    oO (opN 9) d1 d3 ny two
    oO (opN 9) o1 o3 nx two
    oO (opN 9) o1 o3 ny two
    oS (opN 9) (opE 6 nx two) (opE 6 ny two)
    oO (opN 9) t1 t3 two (ap2 v (opE 6 nx two) (opE 6 ny two))
    oO (opN 9) t1 t3 (opE 7 nx two) (opE 7 ny two)
    oO (opN 9) a1 a3 (opE 2 two (ap2 v (opE 6 nx two) (opE 6 ny two))) (opE 2 (opE 7 nx two) (opE 7 ny two))
    bl (opN 9) one nx
    sN; sT nT; sT nT
    eB (opE 5 one nx) bTr
    sT (eqB (opE 5 one nx) bTr)
    eN (ap2 v nx ny) (opE 0 (opE 2 two (ap2 v (opE 6 nx two) (opE 6 ny two))) (opE 2 (opE 7 nx two) (opE 7 ny two)))
    sE (geqN (ap2 v nx ny) (opE 0 (opE 2 two (ap2 v (opE 6 nx two) (opE 6 ny two))) (opE 2 (opE 7 nx two) (opE 7 ny two))))
    sN; sT nT; sT nT
    eB (opE 5 one nx) bFa
    sT (eqB (opE 5 one nx) bFa)
    eN (ap2 v nx ny) nz
    sE (geqN (ap2 v nx ny) nz)
    sQ; sR
  · obtain rfl : iw = 10 := hw.symm
    cl2
    oO (opN 10) d1 d3 nx two
    oO (opN 10) d1 d3 ny two
    oO (opN 10) o1 o3 nx two
    oO (opN 10) o1 o3 ny two
    oS (opN 10) (opE 6 nx two) (opE 6 ny two)
    oO (opN 10) t1 t3 two (ap2 v (opE 6 nx two) (opE 6 ny two))
    oO (opN 10) a1 a3 (opE 7 nx two) (opE 7 ny two)
    oO (opN 10) t1 t3 (opE 7 nx two) (opE 7 ny two)
    oO (opN 10) u1 u3 (opE 0 (opE 7 nx two) (opE 7 ny two)) (opE 2 (opE 7 nx two) (opE 7 ny two))
    oO (opN 10) a1 a3 (opE 2 two (ap2 v (opE 6 nx two) (opE 6 ny two))) (opE 1 (opE 0 (opE 7 nx two) (opE 7 ny two)) (opE 2 (opE 7 nx two) (opE 7 ny two)))
    bl (opN 10) one nx
    sN; sT nT; sT nT
    eB (opE 5 one nx) bTr
    sT (eqB (opE 5 one nx) bTr)
    eN (ap2 v nx ny) (opE 0 (opE 2 two (ap2 v (opE 6 nx two) (opE 6 ny two))) (opE 1 (opE 0 (opE 7 nx two) (opE 7 ny two)) (opE 2 (opE 7 nx two) (opE 7 ny two))))
    sE (geqN (ap2 v nx ny) (opE 0 (opE 2 two (ap2 v (opE 6 nx two) (opE 6 ny two))) (opE 1 (opE 0 (opE 7 nx two) (opE 7 ny two)) (opE 2 (opE 7 nx two) (opE 7 ny two)))))
    sN; sT nT; sT nT
    eB (opE 5 one nx) bFa
    sT (eqB (opE 5 one nx) bFa)
    eN (ap2 v nx ny) ny
    sE (geqN (ap2 v nx ny) ny)
    sQ; sR
  · obtain rfl : iw = 11 := hw.symm
    cl2
    oO (opN 11) d1 d3 nx two
    oO (opN 11) d1 d3 ny two
    oO (opN 11) o1 o3 nx two
    oO (opN 11) o1 o3 ny two
    oS (opN 11) (opE 6 nx two) (opE 6 ny two)
    oO (opN 11) t1 t3 two (ap2 v (opE 6 nx two) (opE 6 ny two))
    oO (opN 11) a1 a3 (opE 7 nx two) (opE 7 ny two)
    oO (opN 11) o1 o3 (opE 0 (opE 7 nx two) (opE 7 ny two)) two
    oO (opN 11) a1 a3 (opE 2 two (ap2 v (opE 6 nx two) (opE 6 ny two))) (opE 7 (opE 0 (opE 7 nx two) (opE 7 ny two)) two)
    bl (opN 11) one nx
    sN; sT nT; sT nT
    eB (opE 5 one nx) bTr
    sT (eqB (opE 5 one nx) bTr)
    eN (ap2 v nx ny) (opE 0 (opE 2 two (ap2 v (opE 6 nx two) (opE 6 ny two))) (opE 7 (opE 0 (opE 7 nx two) (opE 7 ny two)) two))
    sE (geqN (ap2 v nx ny) (opE 0 (opE 2 two (ap2 v (opE 6 nx two) (opE 6 ny two))) (opE 7 (opE 0 (opE 7 nx two) (opE 7 ny two)) two)))
    sN; sT nT; sT nT
    eB (opE 5 one nx) bFa
    sT (eqB (opE 5 one nx) bFa)
    eN (ap2 v nx ny) ny
    sE (geqN (ap2 v nx ny) ny)
    sQ; sR
  · obtain rfl : iw = 12 := hw.symm
    cl2
    oO (opN 12) t1 t3 two nx
    oO (opN 12) u1 u3 ny one
    oS (opN 12) (opE 2 two nx) (opE 1 ny one)
    bl (opN 12) one ny
    sN; sT nT; sT nT
    eB (opE 5 one ny) bTr
    sT (eqB (opE 5 one ny) bTr)
    eN (ap2 v nx ny) (ap2 v (opE 2 two nx) (opE 1 ny one))
    sE (geqN (ap2 v nx ny) (ap2 v (opE 2 two nx) (opE 1 ny one)))
    sN; sT nT; sT nT
    eB (opE 5 one ny) bFa
    sT (eqB (opE 5 one ny) bFa)
    eN (ap2 v nx ny) nx
    sE (geqN (ap2 v nx ny) nx)
    sQ; sR
  · obtain rfl : iw = 13 := hw.symm
    cl2
    oO (opN 13) u1 u3 ny one
    oS (opN 13) nx (opE 1 ny one)
    oO (opN 13) d1 d3 (ap2 v nx (opE 1 ny one)) two
    bl (opN 13) one ny
    sN; sT nT; sT nT
    eB (opE 5 one ny) bTr
    sT (eqB (opE 5 one ny) bTr)
    eN (ap2 v nx ny) (opE 6 (ap2 v nx (opE 1 ny one)) two)
    sE (geqN (ap2 v nx ny) (opE 6 (ap2 v nx (opE 1 ny one)) two))
    sN; sT nT; sT nT
    eB (opE 5 one ny) bFa
    sT (eqB (opE 5 one ny) bFa)
    eN (ap2 v nx ny) nx
    sE (geqN (ap2 v nx ny) nx)
    sQ; sR
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.dm_stmts_wp
