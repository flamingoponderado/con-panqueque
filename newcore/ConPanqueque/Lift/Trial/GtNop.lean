import ConPanqueque.Lift.Trial.GtNat

/-!
# Trial: the equations of a structural `Nat` operation

`pg_natop_eqs` against con-leche's `natOpEquations`, the operation replaced by its value: **`natop_eqs_wp`**.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
universe w
variable {V : Type w} [SetTheory V] {M : Name → List Nat → V}

/-- An equation that holds at the fitting valuations is one of con-leche's definitional equalities, where every variable occurs. -/
theorem EqT.sem {i d : Nat} {tys : List Expr} {a b : Expr} (h : EqT M i tys a b) (hl : ∀ k (hk : k < tys.length), (i + k, tys[k]) ∈ a.fvarLeaves ∨ (i + k, tys[k]) ∈ b.fvarLeaves) (φ : Name → Nat) : Rules.DefEqSem M φ d a b :=
  fun _ _ σ f1 f2 _ _ _ _ => h φ σ fun k hk => (hl k hk).elim (fun x => (f1 _ x).1) fun x => (f2 _ x).1
end NM

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open ConLeche.Model (defnC EqsSem)
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK NR absN Bnd recStart RuleEnt Rec2G Thm2 QP2 ClB kindOf)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-! ### The equations in the model -/

abbrev nT : Expr := .const natName []
abbrev bT : Expr := .const boolName []
abbrev nz : Expr := .const natZeroName []
abbrev nx : Expr := .fvar 0 nT
abbrev ny : Expr := .fvar 1 nT
abbrev ns (e : Expr) : Expr := .app (.const natSuccName []) e
abbrev ap2 (f a b : Expr) : Expr := .app (.app f a) b

/-- The equations of the operation `i` with the value `v`: the first variable, the types of the variables, the two sides. -/
def eqR (v : Expr) : Nat → List (Nat × List Expr × Expr × Expr)
  | 0 => [(0, [nT], ap2 v nx nz, nx), (0, [nT, nT], ap2 v nx (ns ny), ns (ap2 v nx ny))]
  | 1 => [(0, [nT], ap2 v nx nz, nx), (0, [nT, nT], ap2 v nx (ns ny), .app (.const natPredName []) (ap2 v nx ny))]
  | 2 => [(0, [nT], ap2 v nx nz, nz), (0, [nT, nT], ap2 v nx (ns ny), ap2 (.const natAddName []) (ap2 v nx ny) nx)]
  | 3 => [(0, [nT], ap2 v nx nz, ns nz), (0, [nT, nT], ap2 v nx (ns ny), ap2 (.const natMulName []) (ap2 v nx ny) nx)]
  | 4 => [(0, [], ap2 v nz nz, .const boolTrueName []), (1, [nT], ap2 v nz (ns ny), .const boolFalseName []), (0, [nT], ap2 v (ns nx) nz, .const boolFalseName []), (0, [nT, nT], ap2 v (ns nx) (ns ny), ap2 v nx ny)]
  | 5 => [(1, [nT], ap2 v nz ny, .const boolTrueName []), (0, [nT], ap2 v (ns nx) nz, .const boolFalseName []), (0, [nT, nT], ap2 v (ns nx) (ns ny), ap2 v nx ny)]
  | 14 => [(0, [], .app v nz, nz), (0, [nT], .app v (ns nx), nx)]
  | _ => []

/-- They are con-leche's. -/
theorem eqR_eq (v : Expr) : ∀ i, i ≤ 5 ∨ i = 14 → (natOpEquations 0 (opN i)).map (fun eq => (Expr.substConst0 (opN i) v eq.1, Expr.substConst0 (opN i) v eq.2)) = (eqR v i).map fun q => (q.2.2.1, q.2.2.2) := by
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 14 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

universe w
/-- They hold. -/
def EqLs {V : Type w} [ConLeche.SetTheory V] (M : Name → List Nat → V) (l : List (Nat × List Expr × Expr × Expr)) : Prop := ∀ q ∈ l, NM.EqT M q.1 q.2.1 q.2.2.1 q.2.2.2

theorem eqR_leaf (v : Expr) (i : Nat) : ∀ q ∈ eqR v i, ∀ k (hk : k < q.2.1.length), (q.1 + k, q.2.1[k]) ∈ q.2.2.1.fvarLeaves ∨ (q.1 + k, q.2.1[k]) ∈ q.2.2.2.fvarLeaves := by
  intro q hq k hk
  unfold eqR at hq
  split at hq <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  all_goals
    first
    | exact hq.elim
    | (rcases hq with rfl | rfl | rfl | rfl) | (rcases hq with rfl | rfl | rfl) | (rcases hq with rfl | rfl)
  all_goals
    simp only [List.length_cons, List.length_nil] at hk
    rcases k with _ | _ | k
    · first | omega | simp [Expr.fvarLeaves]
    · first | omega | simp [Expr.fvarLeaves]
    · omega

theorem eqR_sem {V : Type w} [ConLeche.SetTheory V] {M : Name → List Nat → V} {v : Expr} {i : Nat} (hi : i ≤ 5 ∨ i = 14) (h : EqLs M (eqR v i)) (φ : Name → Nat) :
    EqsSem M φ 2 ((natOpEquations 0 (opN i)).map fun eq => (Expr.substConst0 (opN i) v eq.1, Expr.substConst0 (opN i) v eq.2)) := by
  rw [eqR_eq v i hi]
  intro eq he
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 he
  exact (h q hq).sem (eqR_leaf v i q hq) φ

/-! ### Scoping -/

theorem sco_c {d : Nat} {n : Name} {ls : List Level} : NM.Sco d (.const n ls) := ⟨trivial, rfl⟩
theorem sco_v {d i : Nat} {t : Expr} (h : i < d) : NM.Sco d (.fvar i t) := ⟨h, rfl⟩
theorem sco_a {d : Nat} {f a : Expr} (h : NM.Sco d f) (h' : NM.Sco d a) : NM.Sco d (.app f a) := ⟨⟨h.1, h'.1⟩, by show (_ && _) = true; rw [h.2, h'.2]; rfl⟩
set_option hygiene false in
/-- `hv`: the value is closed. -/
macro "sco" : tactic => `(tactic| repeat (first | exact sco_c | exact hv _ | exact sco_v (by decide) | exact sco_v (by simp) | refine sco_a ?_ ?_))

section
variable {G : Gx σ C X} {g : State} {s s' : St σ} {V : Type w} [ConLeche.SetTheory V] {Z : W → Prop} {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} {Q0 : Bst G g s} {P : ConLeche.Model.EnvModel V G.env → Prop}
  {L : List (W × Expr)} {a b c d l : W} {F T E Y : Expr} {u : Level}

theorem Blt.monoP {P' : ConLeche.Model.EnvModel V G.env → Prop} (h : Blt V Z R Q0 P L s') (hp : ∀ m, P m → P' m) : Blt V Z R Q0 P' L s' := by
  obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h
  exact ⟨g1, sg, Q, hq.mono fun m _ x => hp m x, h1, hr, h2⟩

/-! ### The array of the variables' types -/

/-- The array of the variables' types. -/
def VtW (q : W) : Prop := 300648014080 ≤ q.toNat ∧ q.toNat < 300648014336
/-- What an equation check writes. -/
def GaW (q : W) : Prop := EqW q ∨ VtW q

/-- **One more type.** -/
theorem Blt.pushV [hK : Kept VtW R] (hz : ∀ q, VtW q → Z q) {xs : List W} (h : Blt V Z (And2 (And2 R (RAr 300648014080 xs)) XoT) Q0 P L s') (hx : xs.length < 64) {T : Expr} (hw : (a, T) ∈ L) :
    ∃ m', st32 C s'.mem (300648014080 + nw xs.length <<< (2 : Nat)) a = some m' ∧ Blt V Z (And2 (And2 R (RAr 300648014080 (xs ++ [a]))) XoT) Q0 P L { s' with mem := m' } := by
  have pe : (300648014080 : W).toNat = 300648014080 := rfl
  have se : ∀ j, j ≤ 64 → (slot4 300648014080 j).toNat = 300648014080 + 4 * j := fun j hj => by rw [slot4_toNat (n := 64) (by decide) hj, pe]
  have e0 := se xs.length (by omega)
  have a8 := align8_toNat (slot4 300648014080 xs.length)
  rw [slot4_shl]
  obtain ⟨m', m1, m2, m3, m4⟩ := st32_frame (C := C) (m := s'.mem) (a := slot4 300648014080 xs.length) a (by omega) (G.hA _ (by omega) (by omega) (by omega))
  refine ⟨m', m1, ?_⟩
  have lt := h.lt hw
  obtain ⟨g1, sg, Q, hq, h1, ⟨⟨r1, r2⟩, r3⟩, h2⟩ := h
  have hd : ∀ q, ¬ VtW q → m' q = s'.mem q := fun q hq => m4 q fun x => hq (by subst x; unfold VtW; omega)
  obtain ⟨Q', q1, -, -⟩ := Q.scr (Z := VtW) (s' := { s' with mem := m' }) (.refl _) hd fun q hq => .inl (by unfold VtW at hq; unfold RkW; omega)
  have kx : Kept VtW (XoT (G := G)) := XoT.kept fun q x y => by have := ownXO y; unfold VtW at x; omega
  refine ⟨g1, sg, Q', hq, h1.trans (q1.mono hz), ⟨⟨hK.keep _ _ q1 r1, fun j x hj => ?_⟩, kx.keep _ _ q1 r3⟩, fun p hp => q1.den _ _ (h2 p hp)⟩
  show ld32 C m' _ = _
  by_cases c : j < xs.length
  · rw [List.getElem?_append_left c] at hj
    have := se j (by omega)
    rw [m3 _ (by omega) (fun x => by rw [x] at this; omega)]
    exact r2 j x hj
  · have hl := (List.getElem?_eq_some_iff.mp hj).1
    rw [List.length_append, List.length_singleton] at hl
    obtain rfl : j = xs.length := by omega
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hj
    obtain rfl : a = x := Option.some.inj hj
    rw [m2, lo32_small lt]

theorem EqW.out {q : W} (h : EqW q) (h1 : 300648014080 ≤ q.toNat) (h2 : q.toNat < 300648014336) : False := by
  rcases h with h | h | h
  · have := h.num; omega
  · rcases h with h | h | h
    · subst h; revert h1; decide
    · subst h; revert h1; decide
    · have := ownXO h; omega
  · unfold DmW at h; omega

/-- An equation check keeps the array. -/
theorem RAr.keptE {tw : List W} (hl : tw.length ≤ 64) : Kept EqW (RAr (G := G) 300648014080 tw) := ⟨fun Q Q' h hr j x hx => by
  have hj := (List.getElem?_eq_some_iff.mp hx).1
  have e : (slot4 300648014080 j).toNat = 300648014080 + 4 * j := by rw [slot4_toNat (n := 64) (by decide) (by omega)]; rfl
  have a8 := align8_toNat (slot4 300648014080 j)
  exact (ld32_congr (by omega) (h.mem _ (fun q => by
    unfold QuW at q
    rcases q with q | q | q | q | q
    · have q := q.1; unfold NW at q; omega
    · have := q.num'; omega
    · omega
    · omega
    · omega) (fun q => q.out (by omega) (by omega)) (by unfold AreaG; omega))).trans (hr j x hx)⟩

/-! ### The operation at hand -/

/-- The cells of the operation at hand: its name and its value. -/
def CurR (n : Name) (v : Expr) (g : State) (s : St σ) (Q : Bst G g s) : Prop :=
  ∃ c x, ld64 C s.mem 68719478872 = some (nw c) ∧ c < 2 ^ 27 ∧ Q.fs.atoms.name c = n ∧ ld64 C s.mem 68719478880 = some x ∧ Q.D x v

theorem CurR.kept {Z : W → Prop} {n : Name} {v : Expr} (h1 : ¬ Z 68719478872) (h2 : ¬ Z 68719478880) : Kept Z (CurR (G := G) n v) := ⟨fun Q Q' h r => by
  obtain ⟨c, x, c1, c2, c3, c4, c5⟩ := r
  have k : ∀ a : W, a = 68719478872 ∨ a = 68719478880 → ¬ QuW a := fun a ha q => by
    have : a.toNat = 68719478872 ∨ a.toNat = 68719478880 := by rcases ha with rfl | rfl <;> decide
    unfold QuW at q
    rcases q with q | q | q | q | q
    · have q := q.1; unfold NW at q; omega
    · have := q.num'; omega
    · omega
    · omega
    · omega
  exact ⟨c, x, (ld64_congr' (h.mem _ (k _ (.inl rfl)) h1 (.inr (.inr (.inr (.inr (.inl (by decide)))))) )).trans c1, c2, by rw [h.name]; exact c3, (ld64_congr' (h.mem _ (k _ (.inr rfl)) h2 (.inr (.inr (.inr (.inr (.inl (by decide)))))) )).trans c4, h.den _ _ c5⟩⟩

/-- **`pg_k`**: the constant, or the value of the operation at hand. -/
theorem pg_k_wp [Kept NoW R] {n m : Name} {v : Expr} [hU : Has R (CurR n v)] (h : Blt V Z R Q0 P L s') {j : Nat} (hj : j < 2 ^ 27) (e : Q0.fs.atoms.name j = m) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 107]) [nw j]) (fun w s2 => Blt V Z R Q0 P ((w, if m = n then v else .const m []) :: L) s2) X s' := by
  unfold Fd; rw [Nm.F_pg_k G.hctx]
  show wp (Nm.l_pg_k C _) _ _ _
  dsimp only [Nm.l_pg_k, Nm.s_pg_k]
  have h0 := h
  obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h
  obtain ⟨c, x, c1, c2, c3, c4, c5⟩ := hU.has Q hr
  rw [h1.name] at c3
  refine wp_ev c1 (wp_ite (fun q => wp_ev c4 (wp_pure ?_)) fun q => ?_)
  · obtain rfl : j = c := nw_inj (by omega) (by omega) q
    rw [ite_eq_left (e.symm.trans c3)]
    exact ⟨g1, sg, Q, hq, h1, hr, mem1 (P := fun p : W × Expr => Q.D p.1 p.2) c5 h2⟩
  · have ne : m ≠ n := fun x => q (by
      rw [← e, ← c3, ← h1.name] at x
      rw [Q.inv.inj.name _ _ x])
    rw [ite_eq_right ne, Fd_ndmk G.hctx, ← e]
    exact retT (h0.dec.const0 hj)

set_option maxRecDepth 8000 in
/-- `pg_op1`, `pg_op2`, `pg_succ`: the operation of a cell, applied. -/
theorem pg_op1_wp [Kept NoW R] {n m : Name} {v : Expr} [Has R (CurR n v)] (h : Blt V Z R Q0 P L s') {j : Nat} (hj : j < 2 ^ 27) (e : Q0.fs.atoms.name j = m) (h1 : (b, E) ∈ L) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 111, 112, 49]) [nw j, b]) (fun w s2 => Blt V Z R Q0 P ((w, .app (if m = n then v else .const m []) E) :: L) s2) X s' := by
  unfold Fd; rw [Nm.F_pg_op1 G.hctx]
  show wp (Nm.l_pg_op1 C _ _) _ _ _
  dsimp only [Nm.l_pg_op1, Nm.s_pg_op1]
  refine wp_retS (callT (pg_k_wp (n := n) (v := v) h.dec hj e) fun w s2 h => wp_popS ?_)
  rw [Fd_ndmk G.hctx]
  exact callT (h.dec.app (.head _) (.tail _ h1)) fun w s2 h => wp_pure (h.sub (mem1 (.head _) fun _ hp => .tail _ (.tail _ hp)))
set_option maxRecDepth 8000 in
theorem pg_op2_wp [Kept NoW R] {n m : Name} {v : Expr} [Has R (CurR n v)] (h : Blt V Z R Q0 P L s') {j : Nat} (hj : j < 2 ^ 27) (e : Q0.fs.atoms.name j = m) (h1 : (b, E) ∈ L) (h2 : (c, F) ∈ L) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 111, 112, 50]) [nw j, b, c]) (fun w s2 => Blt V Z R Q0 P ((w, .app (.app (if m = n then v else .const m []) E) F) :: L) s2) X s' := by
  unfold Fd; rw [Nm.F_pg_op2 G.hctx]
  show wp (Nm.l_pg_op2 C _ _ _) _ _ _
  dsimp only [Nm.l_pg_op2, Nm.s_pg_op2]
  refine wp_retS (callT (pg_k_wp (n := n) (v := v) h.dec hj e) fun w s2 h => wp_popS ?_)
  exact callT (pn_app2_wp h.dec (.head _) (.tail _ h1) (.tail _ h2)) fun w s2 h => wp_pure (h.sub (mem1 (.head _) fun _ hp => .tail _ (.tail _ hp)))
set_option maxRecDepth 8000 in
theorem pg_succ_wp [Kept NoW R] [Has R CelR] (h : Blt V Z R Q0 P L s') (h1 : (a, E) ∈ L) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 115, 117, 99, 99]) [a]) (fun w s2 => Blt V Z R Q0 P ((w, .app (.const natSuccName []) E) :: L) s2) X s' := by
  unfold Fd; rw [Nm.F_pg_succ G.hctx]
  show wp (Nm.l_pg_succ C _) _ _ _
  dsimp only [Nm.l_pg_succ, Nm.s_pg_succ]
  refine wp_retS (callT (pn_cc_wp (n := natSuccName) (by decide) h.dec) fun w s2 h => wp_popS ?_)
  rw [Fd_ndmk G.hctx]
  exact callT (h.dec.app (.head _) (.tail _ h1)) fun w s2 h => wp_pure (h.sub (mem1 (.head _) fun _ hp => .tail _ (.tail _ hp)))
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.eqR_sem
#print axioms ConPanqueque.Lift.Front.pg_succ_wp
