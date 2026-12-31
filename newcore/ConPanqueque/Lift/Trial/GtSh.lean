import ConPanqueque.Lift.Trial.GtLv

/-!
# Trial: the pinned shapes

The builders `pn_*`, and **`pn_expect_wp`**: the node of a shape is the type that con-leche pins (`shE`).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK NR absN Bnd recStart RuleEnt Rec2G Thm2 QP2 ClB)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- Find a node in the list of the known ones. -/
macro "mm" : tactic => `(tactic| repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

set_option hygiene false in
/-- One builder: `h` becomes the state after it. -/
macro "bd " t:term : tactic => `(tactic| (refine callT $t fun _ _ h => ?_; try refine wp_popS ?_))

universe w
section
variable {G : Gx σ C X} {g : State} {s s' : St σ} {V : Type w} [ConLeche.SetTheory V] {Z : W → Prop} {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} {Q0 : Bst G g s} {P : ConLeche.Model.EnvModel V G.env → Prop}
  {L : List (W × Expr)} {a b c d l : W} {F T E Y : Expr} {u : Level}

theorem nnm_lt (Q : Bst G g s) : G.nnm ≤ 2 ^ 27 := Q.inv.nam.bd

section
variable [hK : Kept NoW R]
include hK
theorem pn_app_wp (h : Blt V Z R Q0 P L s') (h1 : (a, F) ∈ L) (h2 : (b, E) ∈ L) : wp (Fd C Nm.prog (nm [112, 110, 95, 97, 112, 112]) [a, b]) (fun w s2 => Blt V Z R Q0 P ((w, .app F E) :: L) s2) X s' := by
  unfold Fd; rw [Nm.F_pn_app G.hctx]
  show wp (Nm.l_pn_app C a b) _ _ _
  dsimp only [Nm.l_pn_app, Nm.s_pn_app]
  rw [Fd_ndmk G.hctx]; exact retT (h.dec.app h1 h2)
theorem pn_pi_wp (h : Blt V Z R Q0 P L s') (h1 : (a, F) ∈ L) (h2 : (b, E) ∈ L) : wp (Fd C Nm.prog (nm [112, 110, 95, 112, 105]) [a, b]) (fun w s2 => Blt V Z R Q0 P ((w, .forallE F E) :: L) s2) X s' := by
  unfold Fd; rw [Nm.F_pn_pi G.hctx]
  show wp (Nm.l_pn_pi C a b) _ _ _
  dsimp only [Nm.l_pn_pi, Nm.s_pn_pi]
  rw [Fd_ndmk G.hctx]; exact retT (h.dec.pi h1 h2)
theorem pn_app2_wp (h : Blt V Z R Q0 P L s') (h1 : (a, F) ∈ L) (h2 : (b, E) ∈ L) (h3 : (c, T) ∈ L) : wp (Fd C Nm.prog (nm [112, 110, 95, 97, 112, 112, 50]) [a, b, c]) (fun w s2 => Blt V Z R Q0 P ((w, .app (.app F E) T) :: L) s2) X s' := by
  unfold Fd; rw [Nm.F_pn_app2 G.hctx]
  show wp (Nm.l_pn_app2 C a b c) _ _ _
  dsimp only [Nm.l_pn_app2, Nm.s_pn_app2]
  rw [Fd_ndmk G.hctx]
  refine wp_retS (callT (h.dec.app h1 h2) fun w s2 h => wp_popS ?_)
  rw [Fd_ndmk G.hctx]
  exact callT (h.dec.app (.head _) (.tail _ h3)) fun w s2 h => wp_pure (h.sub (mem1 (.head _) fun _ hp => .tail _ (.tail _ hp)))
set_option maxRecDepth 4000 in
theorem pn_app3_wp (h : Blt V Z R Q0 P L s') (h1 : (a, F) ∈ L) (h2 : (b, E) ∈ L) (h3 : (c, T) ∈ L) (h4 : (d, Y) ∈ L) :
    wp (Fd C Nm.prog (nm [112, 110, 95, 97, 112, 112, 51]) [a, b, c, d]) (fun w s2 => Blt V Z R Q0 P ((w, .app (.app (.app F E) T) Y) :: L) s2) X s' := by
  unfold Fd; rw [Nm.F_pn_app3 G.hctx]
  show wp (Nm.l_pn_app3 C a b c d) _ _ _
  dsimp only [Nm.l_pn_app3, Nm.s_pn_app3]
  refine wp_retS (callT (pn_app2_wp h.dec h1 h2 h3) fun w s2 h => wp_popS ?_)
  rw [Fd_ndmk G.hctx]
  exact callT (h.dec.app (.head _) (.tail _ h4)) fun w s2 h => wp_pure (h.sub (mem1 (.head _) fun _ hp => .tail _ (.tail _ hp)))
theorem pn_bv_wp {i : Nat} (hi : i < 2 ^ 32) (h : Blt V Z R Q0 P L s') : wp (Fd C Nm.prog (nm [112, 110, 95, 98, 118]) [nw i]) (fun w s2 => Blt V Z R Q0 P ((w, .bvar i) :: L) s2) X s' := by
  unfold Fd; rw [Nm.F_pn_bv G.hctx]
  show wp (Nm.l_pn_bv C (nw i)) _ _ _
  dsimp only [Nm.l_pn_bv, Nm.s_pn_bv]
  rw [Fd_ndmk G.hctx]; exact retT (h.dec.bvar hi)
theorem pn_nat_wp {i : Nat} (hi : i < 2 ^ 32) (h : Blt V Z R Q0 P L s') : wp (Fd C Nm.prog (nm [112, 110, 95, 110, 97, 116]) [nw i]) (fun w s2 => Blt V Z R Q0 P ((w, .lit (.natVal i)) :: L) s2) X s' := by
  unfold Fd; rw [Nm.F_pn_nat G.hctx]
  show wp (Nm.l_pn_nat C (nw i)) _ _ _
  dsimp only [Nm.l_pn_nat, Nm.s_pn_nat]
  rw [Fd_ndmk G.hctx]; exact retT (h.dec.nat hi)
theorem pn_sort_wp [hl : Has R (LvR l u)] (h : Blt V Z R Q0 P L s') : wp (Fd C Nm.prog (nm [112, 110, 95, 115, 111, 114, 116]) [l]) (fun w s2 => Blt V Z R Q0 P ((w, .sort u) :: L) s2) X s' := by
  unfold Fd; rw [Nm.F_pn_sort G.hctx]
  show wp (Nm.l_pn_sort C l) _ _ _
  dsimp only [Nm.l_pn_sort, Nm.s_pn_sort]
  rw [Fd_ndmk G.hctx]; exact retT h.dec.sort

/-- A successor. -/
theorem Blt.lvsucc [hl : Has R (LvR l u)] (h : Blt V Z R Q0 P L s') : wp (Nm.l_lv_mk C 1 l 0) (fun w s2 => Blt V Z (And2 R (LvR w (.succ u))) Q0 P L s2) X s' := by
  obtain ⟨j, rfl⟩ : ∃ j, l = nw j := by obtain ⟨_, _, Q, _, _, hr, _⟩ := h; exact (hl.has Q hr).imp fun _ x => x.1
  by_cases hj : j < 2 ^ 64
  · refine h.lvmk (t := 1) (x := j) (y := 0) fun Q hr _ => ?_
    obtain ⟨j', e, j1, j2⟩ := hl.has Q hr
    have := nl_lt Q
    have : j % 2 ^ 64 = j' % 2 ^ 64 := by have := congrArg BitVec.toNat e; simpa [nw] using this
    obtain rfl : j = j' := by omega
    exact ⟨.inl ⟨rfl, rfl, j1, by rw [j2]⟩, j, j1, j2⟩
  · have e : nw j = nw (j % 2 ^ 64) := BitVec.eq_of_toNat_eq (by simp [nw])
    rw [e]
    refine h.lvmk (t := 1) (x := j % 2 ^ 64) (y := 0) fun Q hr _ => ?_
    obtain ⟨j', e', j1, j2⟩ := hl.has Q hr
    have := nl_lt Q
    have : j % 2 ^ 64 = j' % 2 ^ 64 := by have := congrArg BitVec.toNat e'; simpa [nw] using this
    have e2 : j % 2 ^ 64 = j' := by omega
    rw [e2]
    exact ⟨.inl ⟨rfl, rfl, j1, by rw [j2]⟩, j', j1, j2⟩
/-- A parameter. -/
theorem Blt.lvparam {p : Nat} (hp : p < 2 ^ 28) (h : Blt V Z R Q0 P L s') : wp (Nm.l_lv_mk C 4 (nw p) 0) (fun w s2 => Blt V Z (And2 R (LvR w (.param (Q0.fs.atoms.name p)))) Q0 P L s2) X s' :=
  h.lvmk (t := 4) (x := p) (y := 0) fun Q _ e => ⟨.inr (.inr (.inr ⟨rfl, rfl, hp, by rw [e]⟩)), trivial⟩

theorem pn_sort1_wp (h : Blt V Z R Q0 P L s') : wp (Fd C Nm.prog (nm [112, 110, 95, 115, 111, 114, 116, 49]) []) (fun w s2 => Blt V Z R Q0 P ((w, .sort (.succ .zero)) :: L) s2) X s' := by
  unfold Fd; rw [Nm.F_pn_sort1 G.hctx]
  show wp (Nm.l_pn_sort1 C) _ _ _
  dsimp only [Nm.l_pn_sort1, Nm.s_pn_sort1]
  refine wp_retS (callT (h.dec.lv0.lvsucc (u := .zero)) fun w s2 h => wp_popS ?_)
  rw [Fd_ndmk G.hctx]
  exact callT (h.dec.sort (u := .succ .zero)) fun w s2 h => wp_pure (h.re fun _ _ q => q.1.1)

omit hK in
/-- A pinned name's cell. -/
theorem Blt.cell [hc : Has R CelR] (h : Blt V Z R Q0 P L s') {n : Name} (hx : (a, n) ∈ pinCells) : ∃ i, i < 2 ^ 27 ∧ ld64 C s'.mem a = some (nw i) ∧ Q0.fs.atoms.name i = n := by
  obtain ⟨_, _, Q, -, h1, hr, -⟩ := h
  obtain ⟨i, i1, i2, i3⟩ := hc.has Q hr a n hx
  exact ⟨i, Nat.lt_of_lt_of_le i1 (nnm_lt Q), i2, by rw [← h1.name]; exact i3⟩

theorem pn_cc_wp [Has R CelR] {n : Name} (hx : (a, n) ∈ pinCells) (h : Blt V Z R Q0 P L s') : wp (Fd C Nm.prog (nm [112, 110, 95, 99, 99]) [a]) (fun w s2 => Blt V Z R Q0 P ((w, .const n []) :: L) s2) X s' := by
  unfold Fd; rw [Nm.F_pn_cc G.hctx]
  show wp (Nm.l_pn_cc C a) _ _ _
  dsimp only [Nm.l_pn_cc, Nm.s_pn_cc]
  obtain ⟨i, i1, i2, rfl⟩ := h.cell hx
  refine wp_ev i2 ?_
  rw [Fd_ndmk G.hctx]
  exact retT (h.dec.const0 i1)
end

theorem pn_c1_wp [Kept BuW R] [Has R (LvR l u)] (hz : ∀ q, BuW q → Z q) {k : Nat} (hk : k < 2 ^ 27) (h : Blt V Z R Q0 P L s') :
    wp (Fd C Nm.prog (nm [112, 110, 95, 99, 49]) [nw k, l]) (fun w s2 => Blt V Z R Q0 P ((w, .const (Q0.fs.atoms.name k) [u]) :: L) s2) X s' := by
  unfold Fd; rw [Nm.F_pn_c1 G.hctx]
  exact h.const1 hz hk

instance (priority := low) {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} [h : Kept BuW R] : Kept NoW R := h.no

set_option maxRecDepth 8000 in
/-- The same, with the name. -/
theorem pn_c1_wp' [Kept BuW R] [Has R (LvR l u)] (hz : ∀ q, BuW q → Z q) {k : Nat} {n : Name} (e : Q0.fs.atoms.name k = n) (hk : k < 2 ^ 27) (h : Blt V Z R Q0 P L s') :
    wp (Fd C Nm.prog (nm [112, 110, 95, 99, 49]) [nw k, l]) (fun w s2 => Blt V Z R Q0 P ((w, .const n [u]) :: L) s2) X s' := by
  subst e; exact pn_c1_wp hz hk h

/-! ### The shapes -/

/-- **The type that a shape pins** (`p`: the level parameter, where it has one). -/
def shE (p : Name) : Nat → Expr
  | 1 => .sort (.succ .zero)
  | 2 => .const natName []
  | 3 => .forallE (.const natName []) (.const natName [])
  | 4 => .forallE (.const byteArrayName []) (.forallE (.app (.const byteArrayIsValidUTF8Name []) (.bvar 0)) (.const stringName []))
  | 5 => .forallE (.sort (.succ (.param p))) (.sort (.succ (.param p)))
  | 6 => .forallE (.sort (.succ (.param p))) (.app (.const listName [.param p]) (.bvar 0))
  | 7 => .forallE (.sort (.succ (.param p))) (.forallE (.bvar 0) (.forallE (.app (.const listName [.param p]) (.bvar 1)) (.app (.const listName [.param p]) (.bvar 2))))
  | 8 => .forallE (.app (.const arrayName [.zero]) (.const uint8Name [])) (.const byteArrayName [])
  | 9 => .forallE (.sort (.succ (.param p))) (.forallE (.app (.const listName [.param p]) (.bvar 0)) (.app (.const arrayName [.param p]) (.bvar 1)))
  | 10 => .forallE (.const natName []) (.const uint8Name [])
  | 11 => .forallE (.const byteArrayName []) (.sort .zero)
  | 12 => .forallE (.const natName []) (.const charName [])
  | 13 => .forallE (.app (.const listName [.zero]) (.const charName [])) (.const stringName [])
  | 14 => .const boolName []
  | 15 => .forallE (.const natName []) (.forallE (.const natName []) (.const natName []))
  | 16 => .forallE (.const natName []) (.forallE (.const natName []) (.const boolName []))
  | 17 => .forallE (.const byteArrayName []) (.const natName [])
  | _ => .forallE (.const byteArrayName []) (.forallE (.const natName []) (.const natName []))

/-- `pn_expect`. -/
def ShP (V : Type w) [ConLeche.SetTheory V] (Z : W → Prop) (R : ∀ (g : State) (s : St σ), Bst G g s → Prop) (Q0 : Bst G g s) (P : ConLeche.Model.EnvModel V G.env → Prop) (L : List (W × Expr)) (s' : St σ) (kw : W) (k p : Nat) : Prop :=
  wp (Fd C Nm.prog (nm [112, 110, 95, 101, 120, 112, 101, 99, 116]) [kw, nw p]) (fun w s2 => Blt V Z R Q0 P ((w, shE (Q0.fs.atoms.name p) k) :: L) s2) X s'

/-- Down to the next call. -/
macro "clr" : tactic => `(tactic| repeat (first | refine wp_popS ?_ | skp))
set_option hygiene false in
macro "shp " : tactic => `(tactic| (unfold ShP Fd; rw [Nm.F_pn_expect G.hctx]; show wp (Nm.l_pn_expect C _ _) _ _ _; dsimp only [Nm.l_pn_expect, Nm.s_pn_expect]; refine wp_retS ?_; bd (pn_cc_wp (n := natName) (by decide) h.dec); clr))
set_option hygiene false in
/-- A constant with a level. -/
macro "bc " c:term:max n:term:max u:term:max : tactic => `(tactic| (obtain ⟨_, i1, i2, e⟩ := h.cell (a := $c) (n := $n) (by decide); refine wp_ev i2 ?_; (try refine wp_popS ?_); bd (pn_c1_wp' (u := $u) hz e i1 h.dec)))
set_option hygiene false in
/-- The end: the answer is the last node. -/
macro "fin" : tactic => `(tactic| exact wp_pure (h.sub (mem1 (by mm) fun _ hp => by mm; exact hp)))
set_option hygiene false in
macro "finl " t:term : tactic => `(tactic| exact wp_pure ((h.sub (mem1 (by mm) fun _ hp => by mm; exact hp)).re fun _ _ q => $t))

section
variable [hB : Kept BuW R] [hC : Has R CelR] (hz : ∀ q, BuW q → Z q) (h : Blt V Z R Q0 P L s') (p : Nat)
include hz h
set_option maxRecDepth 8000
omit hz in
theorem shp1 : ShP (X := X) V Z R Q0 P L s' 1 1 p := by
  shp; bd (pn_sort1_wp h.dec); fin
omit hz in
theorem shp2 : ShP (X := X) V Z R Q0 P L s' 2 2 p := by
  shp; fin
omit hz in
theorem shp3 : ShP (X := X) V Z R Q0 P L s' 3 3 p := by
  shp; bd (pn_pi_wp h.dec (by mm) (by mm)); fin
omit hz in
theorem shp4 : ShP (X := X) V Z R Q0 P L s' 4 4 p := by
  shp
  refine wp_seqS ?_
  bd (pn_cc_wp (n := byteArrayName) (by decide) h.dec)
  bd (pn_cc_wp (n := byteArrayIsValidUTF8Name) (by decide) h.dec)
  bd (pn_bv_wp (i := 0) (by decide) h.dec)
  bd (pn_app_wp h.dec (by mm) (by mm))
  bd (pn_cc_wp (n := stringName) (by decide) h.dec)
  bd (pn_pi_wp h.dec (by mm) (by mm))
  bd (pn_pi_wp h.dec (by mm) (by mm)); fin
theorem shp8 : ShP (X := X) V Z R Q0 P L s' 8 8 p := by
  shp
  have h := h.lv0
  refine wp_seqS ?_
  bc 68719477440 arrayName .zero
  bd (pn_cc_wp (n := uint8Name) (by decide) h.dec)
  bd (pn_app_wp h.dec (by mm) (by mm))
  bd (pn_cc_wp (n := byteArrayName) (by decide) h.dec)
  bd (pn_pi_wp h.dec (by mm) (by mm)); finl q.1
omit hz in
theorem shp10 : ShP (X := X) V Z R Q0 P L s' 10 10 p := by
  shp
  refine wp_seqS ?_
  bd (pn_cc_wp (n := uint8Name) (by decide) h.dec)
  bd (pn_pi_wp h.dec (by mm) (by mm))
  fin
omit hz in
theorem shp11 : ShP (X := X) V Z R Q0 P L s' 11 11 p := by
  shp
  refine wp_seqS ?_
  have h := h.lv0
  bd (pn_cc_wp (n := byteArrayName) (by decide) h.dec)
  bd (pn_sort_wp (u := .zero) h.dec)
  bd (pn_pi_wp h.dec (by mm) (by mm))
  finl q.1
omit hz in
theorem shp12 : ShP (X := X) V Z R Q0 P L s' 12 12 p := by
  shp
  refine wp_seqS ?_
  bd (pn_cc_wp (n := charName) (by decide) h.dec)
  bd (pn_pi_wp h.dec (by mm) (by mm))
  fin
theorem shp13 : ShP (X := X) V Z R Q0 P L s' 13 13 p := by
  shp
  refine wp_seqS ?_
  have h := h.lv0
  bc 68719477472 listName .zero
  bd (pn_cc_wp (n := charName) (by decide) h.dec)
  bd (pn_app_wp h.dec (by mm) (by mm))
  bd (pn_cc_wp (n := stringName) (by decide) h.dec)
  bd (pn_pi_wp h.dec (by mm) (by mm))
  finl q.1
omit hz in
theorem shp14 : ShP (X := X) V Z R Q0 P L s' 14 14 p := by
  shp
  bd (pn_cc_wp (n := boolName) (by decide) h.dec)
  fin
omit hz in
theorem shp15 : ShP (X := X) V Z R Q0 P L s' 15 15 p := by
  shp
  refine wp_seqS ?_
  bd (pn_pi_wp h.dec (by mm) (by mm))
  bd (pn_pi_wp h.dec (by mm) (by mm))
  fin
omit hz in
theorem shp16 : ShP (X := X) V Z R Q0 P L s' 16 16 p := by
  shp
  refine wp_seqS ?_
  bd (pn_cc_wp (n := boolName) (by decide) h.dec)
  bd (pn_pi_wp h.dec (by mm) (by mm))
  bd (pn_pi_wp h.dec (by mm) (by mm))
  fin
omit hz in
theorem shp17 : ShP (X := X) V Z R Q0 P L s' 17 17 p := by
  shp
  refine wp_seqS ?_
  bd (pn_cc_wp (n := byteArrayName) (by decide) h.dec)
  bd (pn_pi_wp h.dec (by mm) (by mm))
  fin
omit hz in
theorem shp18 : ShP (X := X) V Z R Q0 P L s' 18 18 p := by
  shp
  refine wp_seqS ?_
  bd (pn_cc_wp (n := byteArrayName) (by decide) h.dec)
  bd (pn_pi_wp h.dec (by mm) (by mm))
  bd (pn_pi_wp h.dec (by mm) (by mm))
  fin
omit hz in
theorem shp5 (hp : p < 2 ^ 28) : ShP (X := X) V Z R Q0 P L s' 5 5 p := by
  shp
  bd (h.dec.lvparam hp)
  bd (h.dec.lvsucc (u := .param (Q0.fs.atoms.name p)))
  bd (pn_sort_wp (u := .succ (.param (Q0.fs.atoms.name p))) h.dec)
  clr
  bd (pn_pi_wp h.dec (by mm) (by mm))
  finl q.1.1
theorem shp6 (hp : p < 2 ^ 28) : ShP (X := X) V Z R Q0 P L s' 6 6 p := by
  shp
  bd (h.dec.lvparam hp)
  bd (h.dec.lvsucc (u := .param (Q0.fs.atoms.name p)))
  bd (pn_sort_wp (u := .succ (.param (Q0.fs.atoms.name p))) h.dec)
  bc 68719477472 listName (.param (Q0.fs.atoms.name p))
  clr
  refine wp_seqS ?_
  bd (pn_bv_wp (i := 0) (by decide) h.dec)
  bd (pn_app_wp h.dec (by mm) (by mm))
  bd (pn_pi_wp h.dec (by mm) (by mm))
  finl q.1.1
theorem shp7 (hp : p < 2 ^ 28) : ShP (X := X) V Z R Q0 P L s' 7 7 p := by
  shp
  bd (h.dec.lvparam hp)
  bd (h.dec.lvsucc (u := .param (Q0.fs.atoms.name p)))
  bd (pn_sort_wp (u := .succ (.param (Q0.fs.atoms.name p))) h.dec)
  bc 68719477472 listName (.param (Q0.fs.atoms.name p))
  clr
  refine wp_seqS ?_
  bd (pn_bv_wp (i := 0) (by decide) h.dec)
  bd (pn_bv_wp (i := 1) (by decide) h.dec)
  bd (pn_bv_wp (i := 2) (by decide) h.dec)
  bd (pn_app_wp h.dec (by mm) (by mm))
  bd (pn_app_wp h.dec (by mm) (by mm))
  bd (pn_pi_wp h.dec (by mm) (by mm))
  refine wp_seqS ?_
  bd (pn_pi_wp h.dec (by mm) (by mm))
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  bd (pn_pi_wp h.dec (by mm) (by mm))
  finl q.1.1
theorem shp9 (hp : p < 2 ^ 28) : ShP (X := X) V Z R Q0 P L s' 9 9 p := by
  shp
  bd (h.dec.lvparam hp)
  bd (h.dec.lvsucc (u := .param (Q0.fs.atoms.name p)))
  bd (pn_sort_wp (u := .succ (.param (Q0.fs.atoms.name p))) h.dec)
  bc 68719477472 listName (.param (Q0.fs.atoms.name p))
  clr
  refine wp_seqS ?_
  bd (pn_bv_wp (i := 0) (by decide) h.dec)
  bd (pn_bv_wp (i := 1) (by decide) h.dec)
  bd (pn_app_wp h.dec (by mm) (by mm))
  bc 68719477440 arrayName (.param (Q0.fs.atoms.name p))
  bd (pn_app_wp h.dec (by mm) (by mm))
  bd (pn_pi_wp h.dec (by mm) (by mm))
  bd (pn_pi_wp h.dec (by mm) (by mm))
  finl q.1.1
end
end
end ConPanqueque.Lift.Front
