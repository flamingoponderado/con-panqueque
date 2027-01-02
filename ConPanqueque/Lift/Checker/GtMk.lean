import ConPanqueque.Lift.Checker.QrRec
import ConPanqueque.NM.L2.RecRows

/-!
# long texts that make nodes

`Gx`: what does not change while a record is checked.  `Bst G g s`: the invariant at `s`, with everything that the making of nodes changes inside.  `Bst.Le`: what was there is still there.  `Blt Q0 L s`: a state after `Q0`
in which the nodes of the list `L` have their terms; every constructor adds one entry to the list.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart RuleEnt)

/-- What does not change while a record is checked. -/
structure Gx (σ : Type) (C : Ctx) (X : MlS → W → St σ → Prop) where
  hctx : CtxOK C Nm.prog Nm.exns
  hA : DomAll C
  hE : ∀ v s, X (nm [69, 114, 114]) v s
  cmp : LvlCmp
  nnm : Nat
  env : Env

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The invariant, with what the making of nodes changes inside. -/
structure Bst (G : Gx σ C X) (g : State) (s : St σ) where
  slot : Nat → Nat → Nat
  B : Nat
  S : SPar
  Lp : Nat → Nat
  Rl : Nat → W
  nn : Nat
  ty : Gh
  b : W
  I : IdMap
  fs : State
  l : List (Nat × Nat)
  c : Lsp
  inv : FInv G.hctx G.hA (G.hE 11) slot G.cmp B G.nnm G.env S Lp Rl nn ty b s I fs g l c

section
variable {G : Gx σ C X} {g g' g'' : State} {s s' s'' : St σ}

/-- The node `w` has the term `t`. -/
def Bst.D (Q : Bst G g s) (w : W) (t : Expr) : Prop := Den C s.mem Q.fs.atoms Q.B w t

/-- No other words. -/
def NoW (_ : W) : Prop := False

/-- **What was there is still there**; `Z` are other words that may have changed. -/
structure Bst.Le (Z : W → Prop) (Q : Bst G g s) (Q' : Bst G g' s') : Prop where
  ffi : SameF s.ffi s'.ffi
  name : Q'.fs.atoms.name = Q.fs.atoms.name
  nml : ∀ p ps, Q.S.nm p ps → Q'.S.nm p ps
  den : ∀ w t, Q.D w t → Q'.D w t
  lv : ∀ j, j < Q.fs.atoms.nl → j < Q'.fs.atoms.nl ∧ Q'.fs.atoms.lvl j = Q.fs.atoms.lvl j
  mem : ∀ q, ¬ QuW q → ¬ Z q → AreaG q → s'.mem q = s.mem q
  le : Q.nn ≤ Q'.nn
  id : ∀ n, n < Q.nn → Q'.I.N n = Q.I.N n
  ab : ∀ n, n < Q.nn → absN Q'.fs.atoms Q'.fs.nodes n = absN Q.fs.atoms Q.fs.nodes n
  ls : ∀ j, j < Q.fs.atoms.nls → j < Q'.fs.atoms.nls ∧ Q'.fs.atoms.lvls j = Q.fs.atoms.lvls j
  is : ∀ j, j < Q.fs.atoms.nin → j < Q'.fs.atoms.nin ∧ Q'.fs.atoms.inst j = Q.fs.atoms.inst j

theorem Bst.Le.refl {Z : W → Prop} (Q : Bst G g s) : Q.Le Z Q := ⟨.refl _, rfl, fun _ _ h => h, fun _ _ h => h, fun _ h => ⟨h, rfl⟩, fun _ _ _ _ => rfl, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩

theorem Bst.Le.trans {Z : W → Prop} {Q : Bst G g s} {Q' : Bst G g' s'} {Q'' : Bst G g'' s''} (h : Q.Le Z Q') (k : Q'.Le Z Q'') : Q.Le Z Q'' :=
  ⟨h.ffi.trans k.ffi, k.name.trans h.name, fun p ps q => k.nml p ps (h.nml p ps q), fun w t q => k.den w t (h.den w t q), fun j hj => ⟨(k.lv j (h.lv j hj).1).1, (k.lv j (h.lv j hj).1).2.trans (h.lv j hj).2⟩,
    fun q q1 q3 q2 => (k.mem q q1 q3 q2).trans (h.mem q q1 q3 q2), Nat.le_trans h.le k.le, fun n hn => (k.id n (Nat.lt_of_lt_of_le hn h.le)).trans (h.id n hn), fun n hn => (k.ab n (Nat.lt_of_lt_of_le hn h.le)).trans (h.ab n hn),
    fun j hj => ⟨(k.ls j (h.ls j hj).1).1, (k.ls j (h.ls j hj).1).2.trans (h.ls j hj).2⟩, fun j hj => ⟨(k.is j (h.is j hj).1).1, (k.is j (h.is j hj).1).2.trans (h.is j hj).2⟩⟩

theorem Bst.Le.mono {Z Z' : W → Prop} {Q : Bst G g s} {Q' : Bst G g' s'} (h : Q.Le Z Q') (hz : ∀ q, Z q → Z' q) : Q.Le Z' Q' := { h with mem := fun q q1 q3 q2 => h.mem q q1 (fun x => q3 (hz q x)) q2 }

theorem Bst.Le.no {Z : W → Prop} {Q : Bst G g s} {Q' : Bst G g' s'} (h : Q.Le NoW Q') : Q.Le Z Q' := h.mono fun _ x => x.elim

theorem Bst.D.lt {Q : Bst G g s} {w : W} {t : Expr} (h : Q.D w t) : w.toNat < Q.B ∧ w.toNat < 2 ^ 32 := by
  obtain ⟨_, _, _, _, r⟩ := h.row
  exact ⟨r.bd, r.hi⟩

theorem Bst.D.uniq {Q : Bst G g s} {w : W} {t t' : Expr} (h : Q.D w t) (h' : Q.D w t') : t' = t := (Den.uniq h h').symm

/-- **A step that no store sees.** -/
def Bst.still (Q : Bst G g s) (e1 : s'.mem = s.mem) (e2 : s'.ffi = s.ffi) : Bst G g s' := { Q with S := { Q.S with fe := s'.mem }, inv := Q.inv.still ⟨e1, e2⟩ }

theorem Bst.le_still {Z : W → Prop} (Q : Bst G g s) (e1 : s'.mem = s.mem) (e2 : s'.ffi = s.ffi) : Q.Le Z (Q.still e1 e2) :=
  ⟨by rw [e2]; exact .refl _, rfl, fun _ _ h => h, fun w t h => by show Den C s'.mem _ _ _ _; rw [e1]; exact h, fun _ h => ⟨h, rfl⟩, fun _ _ _ _ => by rw [e1], Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩

/-- The working words of the gates. -/
def GtW (q : W) : Prop := RkW q ∨ q = 68719478288 ∨ q = 68719478296

/-- **A step in the gates' own words.** -/
theorem Bst.scr {Z : W → Prop} (Q : Bst G g s) (hφ : SameF s.ffi s'.ffi) (hs : ∀ q, ¬ Z q → s'.mem q = s.mem q) (hZ : ∀ q, Z q → GtW q) : ∃ Q' : Bst G g s', Q.Le Z Q' ∧ Q'.fs = Q.fs ∧ Q'.B = Q.B := by
  have a1 : (68719478288 : W).toNat = 68719478288 := rfl
  have a2 : (68719478296 : W).toNat = 68719478296 := rfl
  have hz : ∀ q, ¬ GtW q → s'.mem q = s.mem q := fun q hq => hs q fun x => hq (hZ q x)
  have h1 := Q.inv.namesU (s' := ⟨fun q => if q = 68719478288 ∨ q = 68719478296 then s.mem q else s'.mem q, s'.clock, s'.ffi⟩) hφ (fun q hq => by
      show (if _ then _ else _) = _
      split
      · rfl
      · rename_i c; exact hz q fun x => x.elim (fun x => hq (.inr (.inl x))) c)
    (Q.inv.nam.move rfl fun q q1 q2 => by
      show (if _ then _ else _) = _
      split
      · rfl
      · rename_i c; exact hz q fun x => x.elim (fun x => by unfold RkW at x; omega) c)
  have h2 := h1.xo' (s' := s') (.refl _) (fun q hq => by
      show _ = (if _ then _ else _)
      rw [ite_eq_right fun c => hq (by unfold XoR; rcases c with rfl | rfl <;> decide)]) (by
      have o : ∀ q : W, XoR q → q ≠ 68719478288 → q ≠ 68719478296 → q.toNat ≠ 68719478304 → s'.mem q = s.mem q := fun q q1 q2 q3 q4 => hz q fun x => x.elim (fun x => by unfold RkW at x; unfold XoR at q1; omega) (fun x => x.elim q2 q3)
      refine ⟨by rw [o _ (by unfold XoR; decide) (by decide) (by decide) (by decide)]; exact Q.inv.xo.xd, fun t ht => (Q.inv.xo.tab t ht).imp fun _ q => q.frame (xLay G.hA t ht) fun a ha => ?_⟩
      have r := xOwnR ht ha
      exact o a (xOwn ht ha).1 (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (by omega))
  have mn : ∀ q : W, 2 ^ 31 ≤ q.toNat → q.toNat < 2 ^ 32 → s'.mem q = s.mem q := fun q q1 q2 => hz q fun x => by
    rcases x with x | x | x
    · unfold RkW at x; omega
    · subst x; omega
    · subst x; omega
  exact ⟨{ Q with S := _, inv := h2 }, ⟨hφ, rfl, fun _ _ h => h, fun w t h => Nd.den_mem mn h, fun _ h => ⟨h, rfl⟩, fun q _ q3 _ => hs q q3, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩, rfl, rfl⟩

/-- **One node.** -/
theorem Bst.node (Q : Bst G g s) {k : Nat} {a b1 c1 : W} {t : Expr} (hv : View Q.fs.atoms Q.D (nw Q.B) a b1 c1 k t) (hk : k ≤ 13) (hcn : Canon k b1 c1)
    (ha : a.toNat < 2 ^ 32) (hb : b1.toNat < 2 ^ 32) (hc : c1.toNat < 2 ^ 32) (hls : k = 3 → ∀ j, j < 2 ^ 32 → b1 = nw j → LvL Q.fs.atoms j) :
    wp (Nm.l_nd_mk C (nw k) a b1 c1) (fun w s' => ∃ Q' : Bst G g s', Q.Le NoW Q' ∧ Q'.D w t) X s := by
  have h := Q.inv
  obtain ⟨cnt, ps, n, P, sl, hn, hB, hM⟩ := h.ndm
  have hv' : View Q.fs.atoms (Den C s.mem Q.fs.atoms (2 ^ 31 + 16 * cnt)) (nw (2 ^ 31 + 16 * cnt)) a b1 c1 k t := by rw [← hB]; exact hv
  refine (nd_mk_wp G.hctx G.hA (G.hE 11) h.litK h.drop hM hv' ha hb hc hls).imp (fun w s' q => ?_) fun _ _ _ x => x
  obtain ⟨slot', B', K, nn', ty', N', ns', r1, r2, r3, r4, r5, r6, r7, r8⟩ := h.node hB hM.t.pos hM.t.tab.cap hv hk hcn q
  have hsz := h.sz
  have ex : ∀ n, n < Q.nn → ∃ e, Q.fs.nodes[n]? = some e := fun n hn => ⟨_, Array.getElem?_eq_getElem (by rw [hsz]; exact hn)⟩
  refine ⟨⟨slot', B', _, Q.Lp, Q.Rl, nn', ty', Q.b, _, _, Q.l, Q.c, r1⟩, ⟨q.ffi, rfl, fun _ _ h => h, r6, fun _ h => ⟨h, rfl⟩, fun q hq _ _ => ?_, ?_, r5, fun n hn => ?_, fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩, r7⟩
  · rw [hB] at r8
    exact Classical.byCases (fun z : NoNd q => mkF_nond hM.t.tab.cap r8 z) fun z => mkF_nw hM.t.tab.cap r8 fun x => hq (.inl ⟨x, z⟩)
  · show Q.nn ≤ nn'
    refine Classical.byContradiction fun c => ?_
    have s2 : ns'.size = nn' := r1.sz
    obtain ⟨e, he⟩ := ex nn' (by omega)
    have := (Array.getElem?_eq_some_iff.mp (r4 nn' e he)).1
    omega
  · obtain ⟨e, he⟩ := ex n hn
    exact NM.L2.absN_ext h.wf.nodes (.refl _) r4 n e he

/-- What is kept where only the words of `Z` change. -/
class Kept (Z : W → Prop) (R : ∀ (g : State) (s : St σ), Bst G g s → Prop) : Prop where
  keep : ∀ {g g' : State} {s s' : St σ} (Q : Bst G g s) (Q' : Bst G g' s'), Q.Le Z Q' → R g s Q → R g' s' Q'

/-- Nothing. -/
def NoR (g : State) (s : St σ) (_ : Bst G g s) : Prop := True

instance {Z : W → Prop} : Kept Z (NoR (G := G)) := ⟨fun _ _ _ _ => trivial⟩

theorem Kept.no {Z : W → Prop} {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} (h : Kept Z R) : Kept NoW R := ⟨fun Q Q' q r => h.keep Q Q' q.no r⟩

universe w
variable {V : Type w} [ConLeche.SetTheory V]

/-- **A state after `Q0` in which the nodes of `L` have their terms**, and whose checks have established `P`. -/
def Blt (V : Type w) [ConLeche.SetTheory V] (Z : W → Prop) (R : ∀ (g : State) (s : St σ), Bst G g s → Prop) (Q0 : Bst G g s) (P : ConLeche.Model.EnvModel V G.env → Prop) (L : List (W × Expr)) (s' : St σ) : Prop :=
  ∃ (g' : State) (sg : List (List NM.L2.Snap)) (Q : Bst G g' s'), NM.L2.QP2 V G.env g g' sg P ∧ Q0.Le Z Q ∧ R g' s' Q ∧ ∀ p ∈ L, Q.D p.1 p.2

variable {Z : W → Prop} {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} {Q0 : Bst G g s} {P : ConLeche.Model.EnvModel V G.env → Prop} {L : List (W × Expr)} {a b c : W} {F T E Y : Expr}

theorem Blt.start (Q0 : Bst G g s) (hR : R g s Q0) (hP : ∀ m, P m) : Blt V Z R Q0 P [] s := ⟨g, [], Q0, .nil hP, .refl _, hR, fun _ h => nomatch h⟩

theorem Blt.still [hK : Kept NoW R] (h : Blt V Z R Q0 P L s') (e1 : s''.mem = s'.mem) (e2 : s''.ffi = s'.ffi) : Blt V Z R Q0 P L s'' := by
  obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h
  exact ⟨g1, sg, Q.still e1 e2, hq, h1.trans (Q.le_still e1 e2), hK.keep _ _ (Q.le_still e1 e2) hr, fun p hp => (Q.le_still (Z := NoW) e1 e2).den _ _ (h2 p hp)⟩

theorem Blt.dec [Kept NoW R] (h : Blt V Z R Q0 P L s') : Blt V Z R Q0 P L s'.dec := h.still rfl rfl

theorem Blt.sub {L' : List (W × Expr)} (h : Blt V Z R Q0 P L s') (hs : ∀ p ∈ L', p ∈ L) : Blt V Z R Q0 P L' s' := by
  obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h
  exact ⟨g1, sg, Q, hq, h1, hr, fun p hp => h2 p (hs p hp)⟩

theorem Blt.lt (h : Blt V Z R Q0 P L s') (ha : (a, F) ∈ L) : a.toNat < 2 ^ 32 := by
  obtain ⟨_, _, Q, -, -, -, h2⟩ := h
  exact (h2 _ ha).lt.2

/-- A step in the working words `Z`. -/
theorem Blt.scr {Z' : W → Prop} [hK : Kept Z' R] (h : Blt V Z R Q0 P L s') (hz : ∀ q, Z' q → Z q) (hφ : SameF s'.ffi s''.ffi) (hs : ∀ q, ¬ Z' q → s''.mem q = s'.mem q) (hZ : ∀ q, Z' q → GtW q) : Blt V Z R Q0 P L s'' := by
  obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h
  obtain ⟨Q', q1, -, -⟩ := Q.scr hφ hs hZ
  exact ⟨g1, sg, Q', hq, h1.trans (q1.mono hz), hK.keep _ _ q1 hr, fun p hp => q1.den _ _ (h2 p hp)⟩

theorem Blt.re {R' : ∀ (g : State) (s : St σ), Bst G g s → Prop} (h : Blt V Z R Q0 P L s') (hR : ∀ g' Q, R g' s' Q → R' g' s' Q) : Blt V Z R' Q0 P L s' := by
  obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h
  exact ⟨g1, sg, Q, hq, h1, hR _ Q hr, h2⟩

theorem Blt.wk {Z' : W → Prop} (h : Blt V Z R Q0 P L s') (hz : ∀ q, Z q → Z' q) : Blt V Z' R Q0 P L s' := by
  obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h
  exact ⟨g1, sg, Q, hq, h1.mono hz, hr, h2⟩

/-- A constructor. -/
theorem Blt.mk [hK : Kept NoW R] (h : Blt V Z R Q0 P L s') {k : Nat} {t : Expr} (hk : k ≤ 13) (hcn : Canon k b c) (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) (hc : c.toNat < 2 ^ 32) (h3 : k ≠ 3)
    (hv : ∀ (A : Atoms) (D : W → Expr → Prop) (N : W), LitK A → (∀ x, x < 2 ^ 32 → A.litR 2 x ∧ A.lit 2 x = .natVal x) → A.name = Q0.fs.atoms.name → A.lvl 0 = .zero → 0 < A.nl → (∀ p ∈ L, D p.1 p.2 ∧ p.1.toNat < N.toNat) → View A D N a b c k t) :
    wp (Nm.l_nd_mk C (nw k) a b c) (fun w s2 => Blt V Z R Q0 P ((w, t) :: L) s2) X s' := by
  obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h
  obtain ⟨cells, hp, -⟩ := Q.inv.pre.far
  have hB : (nw Q.B).toNat = Q.B := nw_toNat (by have := Q.inv.bB; omega)
  have hz := hp.evm.lvl.1.lv
  obtain ⟨_, _, _, _, _, _, _, _, -, -, hLt⟩ := hp.evm.lvl.2.2
  have hv := hv Q.fs.atoms Q.D (nw Q.B) Q.inv.litK (fun x hx => ⟨(hLt.nat x).2 hx, hLt.natV x hx⟩) h1.name hz.zero hz.pos fun p hp => ⟨h2 p hp, by rw [hB]; exact (h2 p hp).lt.1⟩
  refine (Q.node hv hk hcn ha hb hc fun q => absurd q h3).imp (fun w s2 q => ?_) fun _ _ _ x => x
  obtain ⟨Q', q1, q2⟩ := q
  exact ⟨g1, sg, Q', hq, h1.trans q1.no, hK.keep _ _ q1 hr, fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact q2
    · exact q1.den _ _ (h2 p hp)⟩

theorem Blt.app [hK : Kept NoW R] (h : Blt V Z R Q0 P L s') (h1 : (a, F) ∈ L) (h2 : (b, E) ∈ L) : wp (Nm.l_nd_mk C 4 a b 0) (fun w s2 => Blt V Z R Q0 P ((w, .app F E) :: L) s2) X s' :=
  h.mk (k := 4) (by decide) (by unfold Canon; simp) (h.lt h1) (h.lt h2) (by decide) (by decide) fun _ _ _ _ _ _ _ _ q => .app (q _ h1).2 (q _ h2).2 (q _ h1).1 (q _ h2).1

theorem Blt.lam [hK : Kept NoW R] (h : Blt V Z R Q0 P L s') (h1 : (a, F) ∈ L) (h2 : (b, E) ∈ L) : wp (Nm.l_nd_mk C 5 a b 0) (fun w s2 => Blt V Z R Q0 P ((w, .lam F E) :: L) s2) X s' :=
  h.mk (k := 5) (by decide) (by unfold Canon; simp) (h.lt h1) (h.lt h2) (by decide) (by decide) fun _ _ _ _ _ _ _ _ q => .lam (q _ h1).2 (q _ h2).2 (q _ h1).1 (q _ h2).1

theorem Blt.pi [hK : Kept NoW R] (h : Blt V Z R Q0 P L s') (h1 : (a, F) ∈ L) (h2 : (b, E) ∈ L) : wp (Nm.l_nd_mk C 6 a b 0) (fun w s2 => Blt V Z R Q0 P ((w, .forallE F E) :: L) s2) X s' :=
  h.mk (k := 6) (by decide) (by unfold Canon; simp) (h.lt h1) (h.lt h2) (by decide) (by decide) fun _ _ _ _ _ _ _ _ q => .pi (q _ h1).2 (q _ h2).2 (q _ h1).1 (q _ h2).1

theorem Blt.letE [hK : Kept NoW R] (h : Blt V Z R Q0 P L s') (h1 : (a, F) ∈ L) (h2 : (b, E) ∈ L) (h3 : (c, Y) ∈ L) : wp (Nm.l_nd_mk C 7 a b c) (fun w s2 => Blt V Z R Q0 P ((w, .letE F E Y) :: L) s2) X s' :=
  h.mk (k := 7) (by decide) (by unfold Canon; simp) (h.lt h1) (h.lt h2) (h.lt h3) (by decide) fun _ _ _ _ _ _ _ _ q => .letE (q _ h1).2 (q _ h2).2 (q _ h3).2 (q _ h1).1 (q _ h2).1 (q _ h3).1

theorem Blt.bvar [hK : Kept NoW R] (h : Blt V Z R Q0 P L s') {i : Nat} (hi : i < 2 ^ 32) : wp (Nm.l_nd_mk C 1 (nw i) 0 0) (fun w s2 => Blt V Z R Q0 P ((w, .bvar i) :: L) s2) X s' :=
  h.mk (k := 1) (by decide) (by unfold Canon; simp) (by rw [nw_toNat hi]; exact hi) (by decide) (by decide) (by decide) fun _ _ _ _ _ _ _ _ _ => .bvar rfl hi

theorem Blt.fvar [hK : Kept NoW R] (h : Blt V Z R Q0 P L s') {i : Nat} (hi : i < 2 ^ 32) (h1 : (b, T) ∈ L) : wp (Nm.l_nd_mk C 13 (nw i) b 0) (fun w s2 => Blt V Z R Q0 P ((w, .fvar i T) :: L) s2) X s' :=
  h.mk (k := 13) (by decide) (by unfold Canon; simp) (by rw [nw_toNat hi]; exact hi) (h.lt h1) (by decide) (by decide) fun _ _ _ _ _ _ _ _ q => .fvar rfl hi (q _ h1).2 (q _ h1).1

/-- `Prop`. -/
theorem Blt.sort0 [hK : Kept NoW R] (h : Blt V Z R Q0 P L s') : wp (Nm.l_nd_mk C 2 0 0 0) (fun w s2 => Blt V Z R Q0 P ((w, .sort .zero) :: L) s2) X s' :=
  h.mk (k := 2) (by decide) (by unfold Canon; simp) (by decide) (by decide) (by decide) (by decide) fun A _ _ _ _ _ hz h0 _ => by
    rw [← hz]; exact .sort (l := 0) rfl (by decide) h0

theorem Blt.nat [hK : Kept NoW R] (h : Blt V Z R Q0 P L s') {n : Nat} (hn : n < 2 ^ 32) : wp (Nm.l_nd_mk C 8 (nw n) 0 0) (fun w s2 => Blt V Z R Q0 P ((w, .lit (.natVal n)) :: L) s2) X s' :=
  h.mk (k := 8) (by decide) (by unfold Canon; simp) (by rw [nw_toNat hn]; exact hn) (by decide) (by decide) (by decide) fun A _ _ _ hl _ _ _ _ => by
    rw [← (hl n hn).2]; exact .lit (j := 2) rfl rfl (by decide) (by decide) hn (hl n hn).1

theorem Blt.proj [hK : Kept NoW R] (h : Blt V Z R Q0 P L s') {k i : Nat} (hk : k < 2 ^ 27) (hi : i < 2 ^ 32) (h1 : (b, E) ∈ L) :
    wp (Nm.l_nd_mk C 12 (nw k) b (nw i)) (fun w s2 => Blt V Z R Q0 P ((w, .proj (Q0.fs.atoms.name k) i E) :: L) s2) X s' :=
  h.mk (k := 12) (by decide) (by unfold Canon; simp) (by rw [nw_toNat (by omega)]; omega) (h.lt h1) (by rw [nw_toNat hi]; exact hi) (by decide) fun A _ _ _ _ hn _ _ q => by
    rw [← hn]; exact .proj rfl rfl hk hi (q _ h1).2 (q _ h1).1

/-- A constant without levels. -/
theorem Blt.const0 [hK : Kept NoW R] (h : Blt V Z R Q0 P L s') {k : Nat} (hk : k < 2 ^ 27) : wp (Nm.l_nd_mk C 3 (nw k) 0 0) (fun w s2 => Blt V Z R Q0 P ((w, .const (Q0.fs.atoms.name k) []) :: L) s2) X s' := by
  obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h
  have l0 := Q.inv.wf.atoms.lvls0
  have l1 := Q.inv.wf.atoms.nls
  have hv : View Q.fs.atoms Q.D (nw Q.B) (nw k) 0 0 3 (.const (Q0.fs.atoms.name k) []) := by
    rw [← l0, ← h1.name]; exact .const (ls := 0) rfl rfl hk (by decide) l1
  refine (Q.node (k := 3) hv (by decide) (by unfold Canon; simp) (by rw [nw_toNat (by omega)]; omega) (by decide) (by decide) fun _ j hj e => ?_).imp (fun w s2 q => ?_) fun _ _ _ x => x
  · obtain rfl : 0 = j := nw_inj (by decide) hj e
    exact ⟨[], fun _ h => (nomatch h), l0⟩
  · obtain ⟨Q', q1, q2⟩ := q
    exact ⟨g1, sg, Q', hq, h1.trans q1.no, hK.keep _ _ q1 hr, fun p hp => by
      rcases List.mem_cons.1 hp with rfl | hp
      · exact q2
      · exact q1.den _ _ (h2 p hp)⟩
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.Blt.const0
