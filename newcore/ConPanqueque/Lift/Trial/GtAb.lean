import ConPanqueque.Lift.Trial.GtMk
import ConPanqueque.Lift.Trial.OrdMem

/-!
# Trial: the abstraction of a range of free variables

`xo_absr_go`, `xo_absr`: the text of `Expr.abstractRange`, with a memo.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart RuleEnt)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The own words of the memo. -/
def XoO (q : W) : Prop := T64.Own 68719482176 224145702912 24 q

/-- The words of the abstraction. -/
def XaW (q : W) : Prop := q = 68719478288 ∨ q = 68719478296 ∨ XoO q

theorem XaW.gt {q : W} (h : XaW q) : GtW q := by
  rcases h with h | h | h
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · have := ownXO h; exact .inl (by unfold RkW; omega)

theorem qu_num {q : W} (h : QuW q) : ¬ (68719478272 ≤ q.toNat ∧ q.toNat < 68719478336) ∧ ¬ (68719482176 ≤ q.toNat ∧ q.toNat < 68719482240) ∧ ¬ (224145702912 ≤ q.toNat ∧ q.toNat < 224682573824) := by
  unfold QuW at h
  rcases h with h | h | h | h | h
  · have h := h.1; unfold NW at h; omega
  · have := h.num'; omega
  · omega
  · omega
  · omega

/-- The key of the memo. -/
def akey (e c : W) : W := e ||| c <<< (32 : Nat) ||| 3458764513820540928

theorem akey_nat {e c : W} (he : e.toNat < 2 ^ 32) (hc : c.toNat < 2 ^ 28) : (akey e c).toNat = 3 * 2 ^ 60 + (2 ^ 32 * c.toNat + e.toNat) := by
  have h := pair_nat he (b := c) (by omega)
  have hx : (e ||| c <<< (32 : Nat)).toNat < 2 ^ 60 := by rw [h]; omega
  unfold akey
  rw [BitVec.toNat_or, Nat.or_comm, ← h, show (3458764513820540928 : W).toNat = 2 ^ 60 * 3 from rfl, ← Nat.two_pow_add_eq_or_of_lt hx]

theorem akey_ne {e c : W} (he : e.toNat < 2 ^ 32) (hc : c.toNat < 2 ^ 28) : akey e c ≠ 0 := fun h => by
  have := congrArg BitVec.toNat h
  rw [akey_nat he hc, show (0 : W).toNat = 0 from rfl] at this; omega

theorem akey_inj {e c e' c' : W} (he : e.toNat < 2 ^ 32) (hc : c.toNat < 2 ^ 28) (he' : e'.toNat < 2 ^ 32) (hc' : c'.toNat < 2 ^ 28) (h : akey e c = akey e' c') : e = e' ∧ c = c' := by
  have := congrArg BitVec.toNat h
  rw [akey_nat he hc, akey_nat he' hc'] at this
  exact ⟨BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega)⟩

theorem absr_closed : ∀ {e : Expr} {d k c : Nat}, e.hasFvar = false → e.abstractRange d k c = e := by
  intro e
  induction e <;> intro d k c h <;> simp_all [Expr.hasFvar, Expr.abstractRange]

/-- The bound on a node and the depth: the depth grows by one where the node goes down. -/
def capA : Nat := 2 ^ 31 + 2 ^ 27 + 2 ^ 14

theorem mem1 {α : Type} {P : α → Prop} {x : α} {l : List α} (h : P x) (hl : ∀ p ∈ l, P p) : ∀ p ∈ x :: l, P p := fun p hp => by
  rcases List.mem_cons.1 hp with rfl | hp
  · exact h
  · exact hl p hp

universe w
section
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g : State} {s : St σ}

/-- The memo is there. -/
def XoT (g : State) (s : St σ) (_ : Bst G g s) : Prop := ∃ f, T64.Map64 C s.mem 68719482176 224145702912 24 f

/-- **The memo of a walk**, and its parameters. -/
def Rab (d k : Nat) (g : State) (s : St σ) (Q : Bst G g s) : Prop := s.mem 68719478288 = nw d ∧ s.mem 68719478296 = nw k ∧ ∃ f, T64.Map64 C s.mem 68719482176 224145702912 24 f ∧
  ∀ K, f K ≠ 0 → ∃ e c t, K = akey e c ∧ Q.D e t ∧ c.toNat < 2 ^ 28 ∧ Q.D (f K) (t.abstractRange d k c.toNat)

theorem keep_xo {g g' : State} {s s' : St σ} {Q : Bst G g s} {Q' : Bst G g' s'} (h : Q.Le NoW Q') {q : W} (hq : (68719478272 ≤ q.toNat ∧ q.toNat < 68719478336) ∨ (68719482176 ≤ q.toNat ∧ q.toNat < 68719482240) ∨ (224145702912 ≤ q.toNat ∧ q.toNat < 224682573824)) : s'.mem q = s.mem q :=
  h.mem q (fun x => by have := qu_num x; omega) (fun x => x) (by unfold AreaG; omega)

instance : Kept NoW (XoT (G := G)) := ⟨fun _ _ h hr => hr.imp fun _ t => T64.Map64.frame (layXO G.hA) t fun _ hq => keep_xo h (.inr (ownXO hq))⟩

instance {d k : Nat} : Kept NoW (Rab (G := G) d k) := ⟨fun Q Q' h hr => by
  obtain ⟨h1, h2, f, h3, h4⟩ := hr
  refine ⟨(keep_xo h (.inl (by decide))).trans h1, (keep_xo h (.inl (by decide))).trans h2, f, T64.Map64.frame (layXO G.hA) h3 fun _ hq => keep_xo h (.inr (ownXO hq)), fun K hK => ?_⟩
  obtain ⟨e, c, t, a1, a2, a3, a4⟩ := h4 K hK
  exact ⟨e, c, t, a1, h.den _ _ a2, a3, h.den _ _ a4⟩⟩

/-- Two things kept. -/
def And2 (R R' : ∀ (g : State) (s : St σ), Bst G g s → Prop) (g : State) (s : St σ) (Q : Bst G g s) : Prop := R g s Q ∧ R' g s Q

instance {Z : W → Prop} {R R' : ∀ (g : State) (s : St σ), Bst G g s → Prop} [h : Kept Z R] [h' : Kept Z R'] : Kept Z (And2 R R') := ⟨fun Q Q' l r => ⟨h.keep Q Q' l r.1, h'.keep Q Q' l r.2⟩⟩

instance (priority := low) {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} [h : Kept XaW R] : Kept NoW R := h.no

variable {Z : W → Prop} {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} {Q0 : Bst G g s} {P : ConLeche.Model.EnvModel V G.env → Prop} {L : List (W × Expr)} {s' : St σ}

/-- **The row of a node of the list.** -/
theorem Blt.view {N : W} {t : Expr} (h : Blt V Z R Q0 P L s') (hN : (N, t) ∈ L) : ∃ (k : Nat) (a b c : W) (Bn : Nat) (A : Atoms) (D : W → Expr → Prop), Row C s'.mem Bn N k a b c ∧ Bn ≤ 2281701376 ∧ k ≤ 13 ∧ View A D N a b c k t ∧ A.name = Q0.fs.atoms.name ∧
    (∀ x T, D x T → Blt V Z R Q0 P ((x, T) :: L) s') ∧ (∀ x T y T', D x T → D y T' → Blt V Z R Q0 P ((x, T) :: (y, T') :: L) s') := by
  obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h
  obtain ⟨k, a, b, c, r, hk, v⟩ := (h2 _ hN).view
  exact ⟨k, a, b, c, Q.B, Q.fs.atoms, Q.D, r, Q.inv.fr.dep.cap, hk, v, h1.name,
    fun x T hx => ⟨g1, sg, Q, hq, h1, hr, fun p hp => mem1 (P := fun p : W × Expr => Q.D p.1 p.2) hx h2 p hp⟩,
    fun x T y T' hx hy => ⟨g1, sg, Q, hq, h1, hr, mem1 (P := fun p : W × Expr => Q.D p.1 p.2) hx (mem1 (P := fun p : W × Expr => Q.D p.1 p.2) hy h2)⟩⟩

/-- **The flags of a node of the list.** -/
theorem Blt.flag {N : W} {t : Expr} (h : Blt V Z R Q0 P L s') (hN : (N, t) ∈ L) : ∃ v, ld8 C s'.mem (N <<< (4 : Nat) + 13) = some v ∧ (v &&& 4 = 0 ↔ t.hasFvar = false) := by
  obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h
  have hd : Q.D N t := h2 _ hN
  obtain ⟨_, _, _, _, _, _, q⟩ := Q.inv.nd
  obtain ⟨_, _, _, _, r⟩ := hd.row
  have e := (node_ad r.hi).1
  have lo := r.lo; have hi := r.hi
  have e13 : (N <<< (4 : Nat) + 13).toNat = 16 * N.toNat + 13 := by rw [BitVec.toNat_add, e, show (13 : W).toNat = 13 from rfl]; omega
  have a8 := align8_toNat (N <<< (4 : Nat) + 13)
  have hv : ∃ v, ld8 C s'.mem (N <<< (4 : Nat) + 13) = some v := ⟨_, by rw [ld8_eq, ite_eq_left (G.hA _ (by omega) (by omega) (by omega))]⟩
  obtain ⟨v, hv⟩ := hv
  exact ⟨v, hv, Q.inv.fr.fv N t hd v hv⟩
/-- The parts of a node with two terms. -/
theorem Blt.two {N : W} {t F E : Expr} (h : Blt V Z R Q0 P L s') (hN : (N, t) ∈ L) (ht : t = .app F E ∨ t = .lam F E ∨ t = .forallE F E) : ∃ a b : W, ld32 C s'.mem (N <<< (4 : Nat)) = some a ∧ ld32 C s'.mem (N <<< (4 : Nat) + 4) = some b ∧
    a.toNat < N.toNat ∧ b.toNat < N.toNat ∧ Blt V Z R Q0 P ((a, F) :: (b, E) :: L) s' := by
  obtain ⟨k, a, b, c, Bn, A, D, r, -, -, v, -, -, u⟩ := h.view hN
  refine ⟨a, b, r.a, r.b, ?_⟩
  rcases ht with rfl | rfl | rfl
  · cases v with
    | app o1 o2 h1 h2 => exact ⟨o1, o2, u _ _ _ _ h1 h2⟩
  · cases v with
    | lam o1 o2 h1 h2 => exact ⟨o1, o2, u _ _ _ _ h1 h2⟩
  · cases v with
    | pi o1 o2 h1 h2 => exact ⟨o1, o2, u _ _ _ _ h1 h2⟩

theorem Blt.three {N : W} {F E Y : Expr} (h : Blt V Z R Q0 P L s') (hN : (N, .letE F E Y) ∈ L) : ∃ a b c : W, ld32 C s'.mem (N <<< (4 : Nat)) = some a ∧ ld32 C s'.mem (N <<< (4 : Nat) + 4) = some b ∧ ld32 C s'.mem (N <<< (4 : Nat) + 8) = some c ∧
    a.toNat < N.toNat ∧ b.toNat < N.toNat ∧ c.toNat < N.toNat ∧ Blt V Z R Q0 P [(a, F)] s' ∧ Blt V Z R Q0 P ((b, E) :: L) s' ∧ Blt V Z R Q0 P ((c, Y) :: L) s' ∧ Blt V Z R Q0 P ((a, F) :: L) s' := by
  obtain ⟨k, a, b, c, Bn, A, D, r, -, -, v, -, u, -⟩ := h.view hN
  cases v with
  | letE o1 o2 o3 h1 h2 h3 => exact ⟨a, b, c, r.a, r.b, r.c, o1, o2, o3, (u _ _ h1).sub fun p hp => by obtain rfl := List.mem_singleton.1 hp; exact .head _, u _ _ h2, u _ _ h3, u _ _ h1⟩

theorem Blt.prj {N : W} {S : Name} {i : Nat} {E : Expr} (h : Blt V Z R Q0 P L s') (hN : (N, .proj S i E) ∈ L) : ∃ (j : Nat) (b : W), ld32 C s'.mem (N <<< (4 : Nat)) = some (nw j) ∧ ld32 C s'.mem (N <<< (4 : Nat) + 4) = some b ∧ ld32 C s'.mem (N <<< (4 : Nat) + 8) = some (nw i) ∧
    j < 2 ^ 27 ∧ i < 2 ^ 32 ∧ S = Q0.fs.atoms.name j ∧ b.toNat < N.toNat ∧ Blt V Z R Q0 P ((b, E) :: L) s' := by
  obtain ⟨k, a, b, c, Bn, A, D, r, -, -, v, hn, u, -⟩ := h.view hN
  cases v with
  | proj e e' g1 g2 o1 h1 => subst e e'; exact ⟨_, b, r.a, r.b, r.c, g1, g2, by rw [← hn], o1, u _ _ h1⟩

theorem kept_xo {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} [h : Kept XaW R] : Kept XoO R := ⟨fun Q Q' q r => h.keep Q Q' (q.mono fun _ x => .inr (.inr x)) r⟩

section
variable {d k : Nat} [hK : Kept XaW R]

omit hK in
theorem Blt.cells (h : Blt V Z (And2 R (Rab d k)) Q0 P L s') : ld64 C s'.mem 68719478288 = some (nw d) ∧ ld64 C s'.mem 68719478296 = some (nw k) := by
  obtain ⟨_, _, Q, -, -, ⟨-, h1, h2, -⟩, -⟩ := h
  exact ⟨by rw [← h1]; exact ld64_dom (G.hA _ (by decide) (by decide) (by decide)), by rw [← h2]; exact ld64_dom (G.hA _ (by decide) (by decide) (by decide))⟩

/-- **The memo is asked.** -/
theorem ab_get (h : Blt V Z (And2 R (Rab d k)) Q0 P L s') {N c : W} {t : Expr} (hN : (N, t) ∈ L) (hc : c.toNat < 2 ^ 28) :
    wp (Nm.l_tab_get C 68719482176 (akey N c)) (fun w s2 => Blt V Z (And2 R (Rab d k)) Q0 P L s2 ∧ (w ≠ 0 → Blt V Z (And2 R (Rab d k)) Q0 P ((w, t.abstractRange d k c.toNat) :: L) s2)) X s' := by
  have hh := h
  have hN2 := h.lt hN
  obtain ⟨g1, sg, Q, hq, h1, ⟨r0, r1, r2, f, r3, r4⟩, h2⟩ := h
  refine (T64.tab_get_wp (layXO G.hA) r3 (akey_ne hN2 hc)).imp (fun w s2 ⟨e, e1, e2⟩ => ⟨hh.still e1 e2, fun w0 => ?_⟩) fun _ _ _ x => x
  subst e
  obtain ⟨e', c', t', a1, a2, a3, a4⟩ := r4 _ w0
  obtain ⟨rfl, rfl⟩ := akey_inj hN2 hc a2.lt.2 a3 a1
  obtain rfl := (h2 _ hN).uniq a2
  have : Blt V Z (And2 R (Rab d k)) Q0 P ((f (akey N c), t'.abstractRange d k c.toNat) :: L) s' := ⟨g1, sg, Q, hq, h1, ⟨r0, r1, r2, f, r3, r4⟩, mem1 (P := fun p : W × Expr => Q.D p.1 p.2) a4 h2⟩
  exact this.still e1 e2

/-- **An answer is noted.** -/
theorem ab_put (hz : ∀ q, XaW q → Z q) (h : Blt V Z (And2 R (Rab d k)) Q0 P L s') {N c w : W} {t : Expr} (hN : (N, t) ∈ L) (hc : c.toNat < 2 ^ 28) (hw : (w, t.abstractRange d k c.toNat) ∈ L) :
    wp (Nm.l_tab_put C 68719482176 (akey N c) w) (fun _ s2 => Blt V Z (And2 R (Rab d k)) Q0 P L s2) X s' := by
  have hN2 := h.lt hN
  have hw2 := h.lt hw
  obtain ⟨g1, sg, Q, hq, h1, ⟨r0, r1, r2, f, r3, r4⟩, h2⟩ := h
  refine (T64.tab_put_wp (G.hE 11) (layXO G.hA) r3 (akey_ne hN2 hc) Q.inv.drop).imp (fun _ s2 ⟨e1, e2, e3⟩ => ?_) fun _ _ _ x => x
  obtain ⟨Q', q1, -, -⟩ := Q.scr (Z := XoO) e1 e3 fun q hq => XaW.gt (.inr (.inr hq))
  have nx : ∀ q : W, q.toNat < 68719482176 → s2.mem q = s'.mem q := fun q hq => e3 q fun x => by have := ownXO x; omega
  refine ⟨g1, sg, Q', hq, h1.trans (q1.mono fun q x => hz q (.inr (.inr x))), ⟨kept_xo.keep _ _ q1 r0, (nx _ (by decide)).trans r1, (nx _ (by decide)).trans r2, _, e2, fun K hK => ?_⟩, fun p hp => q1.den _ _ (h2 p hp)⟩
  have lo : lo32 w = w := BitVec.eq_of_toNat_eq (by unfold lo32; rw [BitVec.toNat_ofNat]; omega)
  unfold T64.fset at hK ⊢
  by_cases e : K = akey N c
  · subst e
    rw [ite_eq_left rfl, lo]
    exact ⟨N, c, t, rfl, q1.den _ _ (h2 _ hN), hc, q1.den _ _ (h2 _ hw)⟩
  · rw [ite_eq_right e] at hK ⊢
    obtain ⟨e', c', t', a1, a2, a3, a4⟩ := r4 K hK
    exact ⟨e', c', t', a1, q1.den _ _ a2, a3, q1.den _ _ a4⟩
/-- The recursive call. -/
noncomputable def goAbs (C : Ctx) (N c : W) : PM σ W := Fd C Nm.prog (nm [120, 111, 95, 97, 98, 115, 114, 95, 103, 111]) [N, c]

set_option maxRecDepth 8000 in
/-- **The walk.** -/
theorem absr_go_wp (hz : ∀ q, XaW q → Z q) (hdk : d + k ≤ 2 ^ 30) : ∀ (z : Nat) {N c : W} {t : Expr} {L : List (W × Expr)} {s' : St σ}, N.toNat = z → Blt V Z (And2 R (Rab d k)) Q0 P L s' → (N, t) ∈ L → c.toNat + N.toNat ≤ capA →
    wp (goAbs C N c) (fun w s2 => Blt V Z (And2 R (Rab d k)) Q0 P ((w, t.abstractRange d k c.toNat) :: L) s2) X s' := by
  intro z
  induction z using Nat.strongRecOn with
  | _ z ih =>
  intro N c t L s' hN h hm hcap
  have hN2 : N.toNat < 2 ^ 32 := h.lt hm
  have hNl : 2 ^ 31 ≤ N.toNat := by obtain ⟨_, _, _, _, _, _, _, r, -⟩ := h.view hm; exact r.lo
  have hc : c.toNat < 2 ^ 28 := by unfold capA at hcap; omega
  have hc1 : (c + 1).toNat = c.toNat + 1 := by rw [BitVec.toNat_add, show (1 : W).toNat = 1 from rfl]; omega
  have kid : ∀ {x : W} {T : Expr} {L' : List (W × Expr)} {s2 : St σ} {κ : W → PM σ SR} {Q : SR → St σ → Prop}, x.toNat < N.toNat → Blt V Z (And2 R (Rab d k)) Q0 P L' s2 → (x, T) ∈ L' → (∀ w s3, Blt V Z (And2 R (Rab d k)) Q0 P ((w, T.abstractRange d k c.toNat) :: L') s3 → wp (κ w) Q X s3) →
      wp (PM.call (Fd C Nm.prog (nm [120, 111, 95, 97, 98, 115, 114, 95, 103, 111]) [x, c]) κ PM.throw) Q X s2 :=
    fun hx h2 hT hQ => wp_call ((ih _ (by omega) rfl h2.dec hT (by omega)).imp (fun w s3 q => hQ w s3 q) fun _ _ _ x => wp_throw x)
  have kid1 : ∀ {x : W} {T : Expr} {L' : List (W × Expr)} {s2 : St σ} {κ : W → PM σ SR} {Q : SR → St σ → Prop}, x.toNat < N.toNat → Blt V Z (And2 R (Rab d k)) Q0 P L' s2 → (x, T) ∈ L' → (∀ w s3, Blt V Z (And2 R (Rab d k)) Q0 P ((w, T.abstractRange d k (c.toNat + 1)) :: L') s3 → wp (κ w) Q X s3) →
      wp (PM.call (Fd C Nm.prog (nm [120, 111, 95, 97, 98, 115, 114, 95, 103, 111]) [x, c + 1]) κ PM.throw) Q X s2 :=
    fun hx h2 hT hQ => wp_call ((ih _ (by omega) rfl h2.dec hT (by omega)).imp (fun w s3 q => hQ w s3 (hc1 ▸ q)) fun _ _ _ x => wp_throw x)
  obtain ⟨fl, f1, f2⟩ := h.flag hm
  unfold goAbs Fd
  rw [Nm.F_xo_absr_go G.hctx]
  show wp (Nm.l_xo_absr_go C N c) _ _ _
  dsimp only [Nm.l_xo_absr_go, Nm.s_xo_absr_go]
  refine wp_ev f1 (wp_ite (fun e => wp_pure ?_) fun e => ?_)
  · have : (N, t.abstractRange d k c.toNat) ∈ L := by rw [absr_closed (f2.1 e)]; exact hm
    exact h.sub (mem1 this fun _ hp => hp)
  have hfv : t.hasFvar ≠ false := fun x => e (f2.2 x)
  -- the end: the answer is noted
  have fin : ∀ {w : W} {L' : List (W × Expr)} {s2 : St σ} {κ : W → PM σ SR} {Q : SR → St σ → Prop}, Blt V Z (And2 R (Rab d k)) Q0 P ((w, t.abstractRange d k c.toNat) :: L') s2 → (∀ p ∈ L, p ∈ L') →
      (∀ w' s3, Blt V Z (And2 R (Rab d k)) Q0 P ((w, t.abstractRange d k c.toNat) :: L) s3 → wp (κ w') Q X s3) → wp (PM.call (Nm.l_tab_put C 68719482176 (N ||| c <<< (32 : Nat) ||| 3458764513820540928) w) κ PM.throw) Q X s2 :=
    fun h2 hL hQ => wp_call ((ab_put (c := c) (t := t) hz h2.dec (.tail _ (hL _ hm)) hc (.head _)).imp (fun w' s3 q => hQ w' s3 (q.sub fun p hp => (List.mem_cons.1 hp).elim (fun e => e ▸ .head _) fun x => .tail _ (hL _ x))) fun _ _ _ x => wp_throw x)
  have look : ∀ {κ : W → PM σ SR} {Q : SR → St σ → Prop}, (∀ w s3, Blt V Z (And2 R (Rab d k)) Q0 P L s3 → (w ≠ 0 → Blt V Z (And2 R (Rab d k)) Q0 P ((w, t.abstractRange d k c.toNat) :: L) s3) → wp (κ w) Q X s3) →
      wp (PM.call (Nm.l_tab_get C 68719482176 (N ||| c <<< (32 : Nat) ||| 3458764513820540928)) κ PM.throw) Q X s' :=
    fun hQ => wp_call ((ab_get h.dec hm hc).imp (fun w s3 q => hQ w s3 q.1 q.2) fun _ _ _ x => wp_throw x)
  obtain ⟨tg, a, b, c0, Bn, A, D, r, hBn, -, v, hnm, u1, u2⟩ := h.view hm
  refine wp_ev r.tg ?_
  cases v with
  | bvar e h => exact absurd rfl hfv
  | sort e h h1 => exact absurd rfl hfv
  | const e e' h h1 h2 => exact absurd rfl hfv
  | lit e e' j1 j2 h1 h2 => exact absurd rfl hfv
  | @fvar i' T e hi o1 h1 =>
    subst e
    refine wp_retS (wp_seqS (wp_ite (fun _ => ?_) fun c => absurd rfl c))
    refine wp_ev r.a (wp_ev h.cells.1 (wp_ev h.cells.2 (wp_popS ?_)))
    have e1 : (nw d ≤ nw i') ↔ d ≤ i' := by rw [BitVec.le_def, nw_toNat (by omega), nw_toNat hi]
    have e2 : (nw d + nw k : W).toNat = d + k := by rw [BitVec.toNat_add, nw_toNat (by omega), nw_toNat (by omega)]; omega
    have e3 : (nw i' < nw d + nw k) ↔ i' < d + k := by rw [BitVec.lt_def, e2, nw_toNat hi]
    refine wp_seqS (wp_ite (fun q1 => wp_ite (fun q2 => ?_) fun q2 => ?_) fun q1 => ?_)
    · have q1 := e1.1 q1; have q2 := e3.1 q2
      have e4 : c + (nw d + nw k - 1 - nw i') = nw (c.toNat + (d + k - 1 - i')) := by
        apply BitVec.eq_of_toNat_eq
        rw [nw_toNat (by omega), BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub, e2, nw_toNat hi, show (1 : W).toNat = 1 from rfl]; omega
      rw [e4, Fd_ndmk G.hctx]
      refine wp_call ((h.dec.bvar (by omega)).imp (fun w3 s6 g7 => wp_pure ?_) fun _ _ _ x => wp_throw x)
      show Blt _ _ _ _ _ ((w3, if _ then _ else _) :: L) _
      rw [ite_eq_left ⟨q1, q2⟩]; exact g7
    · have q2 := fun x => q2 (e3.2 x)
      refine wp_pure (wp_pure (h.sub (mem1 ?_ fun _ hp => hp)))
      show (_, if _ then _ else _) ∈ L
      rw [ite_eq_right fun x => q2 x.2]; exact hm
    · have q1 := fun x => q1 (e1.2 x)
      refine wp_pure (wp_pure (h.sub (mem1 ?_ fun _ hp => hp)))
      show (_, if _ then _ else _) ∈ L
      rw [ite_eq_right fun x => q1 x.1]; exact hm
  | @app F1 X1 o1 o2 h1 h2 =>
    refine wp_retS (wp_seqS (wp_ite (fun c => absurd c (by decide)) fun _ => wp_pure ?_))
    show wp _ _ _ _
    nrm
    refine wp_popS (look fun w s3 g1 g2 => wp_ite (fun _ => ?_) fun w0 => wp_pure (g2 w0))
    obtain ⟨a, b, r1, r2, o1, o2, g3⟩ := g1.two hm (.inl rfl)
    refine wp_popS (wp_seqS (wp_ev r1 (kid o1 g3 (.head _) fun w1 s4 g4 => ?_)))
    obtain ⟨a, b, r1, r2, o1, o2, g5⟩ := g4.two (.tail _ (.tail _ (.tail _ hm))) (.inl rfl)
    refine wp_ev r2 (wp_popS (kid o2 g5 (.tail _ (.head _)) fun w2 s5 g6 => wp_popS ?_))
    rw [Fd_ndmk G.hctx]
    refine wp_call ((g6.dec.app (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)).imp (fun w3 s6 g7 => wp_pure ?_) fun _ _ _ x => wp_throw x)
    show wp _ _ _ _
    nrm
    refine wp_seqS (fin g7 (fun p hp => ?_) fun _ s7 g8 => wp_pure (wp_pure g8))
    simp [hp]
  | @lam T1 B1 o1 o2 h1 h2 =>
    refine wp_retS (wp_seqS (wp_ite (fun c => absurd c (by decide)) fun _ => wp_pure ?_))
    show wp _ _ _ _
    nrm
    refine wp_popS (look fun w s3 g1 g2 => wp_ite (fun _ => ?_) fun w0 => wp_pure (g2 w0))
    obtain ⟨a, b, r1, r2, o1, o2, g3⟩ := g1.two hm (.inr (.inl rfl))
    refine wp_popS (wp_seqS (wp_ev r1 (kid o1 g3 (.head _) fun w1 s4 g4 => ?_)))
    obtain ⟨a, b, r1, r2, o1, o2, g5⟩ := g4.two (.tail _ (.tail _ (.tail _ hm))) (.inr (.inl rfl))
    refine wp_ev r2 (wp_popS (kid1 o2 g5 (.tail _ (.head _)) fun w2 s5 g6 => wp_popS ?_))
    rw [Fd_ndmk G.hctx]
    refine wp_call ((g6.dec.lam (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)).imp (fun w3 s6 g7 => wp_pure ?_) fun _ _ _ x => wp_throw x)
    show wp _ _ _ _
    nrm
    refine wp_seqS (fin g7 (fun p hp => ?_) fun _ s7 g8 => wp_pure (wp_pure g8))
    simp [hp]
  | @pi T1 B1 o1 o2 h1 h2 =>
    refine wp_retS (wp_seqS (wp_ite (fun c => absurd c (by decide)) fun _ => wp_pure ?_))
    show wp _ _ _ _
    nrm
    refine wp_popS (look fun w s3 g1 g2 => wp_ite (fun _ => ?_) fun w0 => wp_pure (g2 w0))
    obtain ⟨a, b, r1, r2, o1, o2, g3⟩ := g1.two hm (.inr (.inr rfl))
    refine wp_popS (wp_seqS (wp_ev r1 (kid o1 g3 (.head _) fun w1 s4 g4 => ?_)))
    obtain ⟨a, b, r1, r2, o1, o2, g5⟩ := g4.two (.tail _ (.tail _ (.tail _ hm))) (.inr (.inr rfl))
    refine wp_ev r2 (wp_popS (kid1 o2 g5 (.tail _ (.head _)) fun w2 s5 g6 => wp_popS ?_))
    rw [Fd_ndmk G.hctx]
    refine wp_call ((g6.dec.pi (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)).imp (fun w3 s6 g7 => wp_pure ?_) fun _ _ _ x => wp_throw x)
    show wp _ _ _ _
    nrm
    refine wp_seqS (fin g7 (fun p hp => ?_) fun _ s7 g8 => wp_pure (wp_pure g8))
    simp [hp]
  | @letE T1 V1 B1 o1 o2 o3 h1 h2 h3 =>
    refine wp_retS (wp_seqS (wp_ite (fun c => absurd c (by decide)) fun _ => wp_pure ?_))
    show wp _ _ _ _
    nrm
    refine wp_popS (look fun w s3 g1 g2 => wp_ite (fun _ => ?_) fun w0 => wp_pure (g2 w0))
    obtain ⟨a, b, c1, r1, r2, r3, o1, o2, o3, -, -, -, g3⟩ := g1.three hm
    refine wp_popS (wp_seqS (wp_ev r1 (kid o1 g3 (.head _) fun w1 s4 g4 => ?_)))
    obtain ⟨a, b, c1, r1, r2, r3, o1, o2, o3, -, g5, -, -⟩ := g4.three (.tail _ (.tail _ hm))
    refine wp_ev r2 (wp_popS (kid o2 g5 (.head _) fun w2 s5 g6 => ?_))
    obtain ⟨a, b, c1, r1, r2, r3, o1, o2, o3, -, -, g7, -⟩ := g6.three (.tail _ (.tail _ (.tail _ (.tail _ hm))))
    refine wp_ev r3 (wp_popS (kid1 o3 g7 (.head _) fun w3 s6 g8 => wp_popS ?_))
    rw [Fd_ndmk G.hctx]
    refine wp_call ((g8.dec.letE (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.head _))) (.head _)).imp (fun w4 s7 g9 => wp_pure ?_) fun _ _ _ x => wp_throw x)
    show wp _ _ _ _
    nrm
    refine wp_seqS (fin g9 (fun p hp => ?_) fun _ s8 g10 => wp_pure (wp_pure g10))
    simp [hp]
  | @proj s' i' E e e' h h1 o1 h2 =>
    refine wp_retS (wp_seqS (wp_ite (fun c => absurd c (by decide)) fun _ => wp_pure ?_))
    show wp _ _ _ _
    nrm
    refine wp_popS (look fun w s3 g1 g2 => wp_ite (fun _ => ?_) fun w0 => wp_pure (g2 w0))
    obtain ⟨j, b, r1, r2, r3, j1, j2, j3, o1, g3⟩ := g1.prj hm
    refine wp_popS (wp_seqS (wp_ev r2 (kid o1 g3 (.head _) fun w1 s4 g4 => ?_)))
    obtain ⟨j, b, r1, r2, r3, j1, j2, j3, o1, -⟩ := g4.prj (.tail _ (.tail _ hm))
    refine wp_ev r1 (wp_ev r3 (wp_popS ?_))
    rw [Fd_ndmk G.hctx]
    refine wp_call ((g4.dec.proj j1 j2 (.head _)).imp (fun w3 s6 g7 => wp_pure ?_) fun _ _ _ x => wp_throw x)
    show wp _ _ _ _
    nrm
    rw [← j3] at g7
    refine wp_seqS (fin g7 (fun p hp => ?_) fun _ s7 g8 => wp_pure (wp_pure g8))
    simp [hp]
theorem Fd_xo_absr (hctx : CtxOK C Nm.prog Nm.exns) (a b c e : W) : Fd (σ := σ) C Nm.prog (nm [120, 111, 95, 97, 98, 115, 114]) [a, b, c, e] = Nm.l_xo_absr C a b c e := by
  unfold Fd; rw [Nm.F_xo_absr hctx]; rfl

theorem Fd_goAbs (a b : W) : Fd (σ := σ) C Nm.prog (nm [120, 111, 95, 97, 98, 115, 114, 95, 103, 111]) [a, b] = goAbs C a b := rfl

set_option maxRecDepth 4000 in
/-- **`xo_absr`** is `Expr.abstractRange`. -/
theorem xo_absr_wp (hz : ∀ q, XaW q → Z q) (hdk : d + k ≤ 2 ^ 30) {N c : W} {t : Expr} (h : Blt V Z (And2 R XoT) Q0 P L s') (hm : (N, t) ∈ L) :
    wp (Nm.l_xo_absr C N (nw d) (nw k) c) (fun w s2 => Blt V Z (And2 R XoT) Q0 P ((w, t.abstractRange d k c.toNat) :: L) s2) X s' := by
  dsimp only [Nm.l_xo_absr, Nm.s_xo_absr]
  refine wp_ite (fun e => wp_pure (h.sub (mem1 ?_ fun _ hp => hp))) fun k0 => wp_ite (fun _ => wp_throw (G.hE _ _)) fun hc => ?_
  · have : k = 0 := by have := congrArg BitVec.toNat e; rwa [nw_toNat (by omega)] at this
    subst this
    show (N, t.abstractRange d 0 c.toNat) ∈ L
    rw [abstractRange_zero]; exact hm
  have hc : c.toNat < 16384 := Nat.lt_of_not_le fun x => hc (BitVec.le_def.2 x)
  have hN2 : N.toNat ≤ 2 ^ 31 + 2 ^ 27 := by obtain ⟨_, _, _, _, _, _, _, r, q, -⟩ := h.view hm; have := r.bd; omega
  obtain ⟨g1, sg, Q, hq, h1, ⟨r0, f, r3⟩, h2⟩ := h
  refine wp_retS (wp_seqS (wp_call ((T64.tab_clear_wp (s := s'.dec) (layXO G.hA) r3 Q.inv.drop).imp (fun _ s2 ⟨e1, e2, e3⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x)))
  show wp _ _ _ _
  nrm
  refine wp_upd (st64_dom (G.hA _ (by decide) (by decide) (by decide))) (wp_upd (st64_dom (G.hA _ (by decide) (by decide) (by decide))) ?_)
  have nx : ∀ q : W, XoO q → q ≠ 68719478288 ∧ q ≠ 68719478296 := fun q hq => by
    have := ownXO hq
    exact ⟨ne_of_toNat (by rw [show (68719478288 : W).toNat = 68719478288 from rfl]; omega), ne_of_toNat (by rw [show (68719478296 : W).toNat = 68719478296 from rfl]; omega)⟩
  obtain ⟨Q', q1, -, -⟩ := Q.scr (Z := XaW) (s' := ⟨upd1 (upd1 s2.mem 68719478288 (nw d)) 68719478296 (nw k), s2.clock, s2.ffi⟩) e1 (fun q hq => by
    show upd1 _ _ _ q = _
    rw [upd1_ne _ _ fun x => hq (.inr (.inl x)), upd1_ne _ _ fun x => hq (.inl x)]
    exact e3 q fun x => hq (.inr (.inr x))) fun q hq => hq.gt
  have c1 : (upd1 (upd1 s2.mem 68719478288 (nw d)) 68719478296 (nw k)) 68719478288 = nw d := by rw [upd1_ne _ _ (by decide), upd1_self]
  have c2 : (upd1 (upd1 s2.mem 68719478288 (nw d)) 68719478296 (nw k)) 68719478296 = nw k := upd1_self _ _ _
  have h3 : Blt V Z (And2 R (Rab d k)) Q0 P L ⟨upd1 (upd1 s2.mem 68719478288 (nw d)) 68719478296 (nw k), s2.clock, s2.ffi⟩ :=
    ⟨g1, sg, Q', hq, h1.trans (q1.mono hz), ⟨hK.keep _ _ q1 r0, c1, c2, _, T64.Map64.frame (layXO G.hA) e2 fun q hq => by
      show upd1 _ _ _ q = _
      rw [upd1_ne _ _ (nx q hq).2, upd1_ne _ _ (nx q hq).1], fun K hK => absurd rfl hK⟩, fun p hp => q1.den _ _ (h2 p hp)⟩
  refine wp_call ((absr_go_wp hz hdk _ rfl h3.dec hm (by unfold capA; omega)).imp (fun w s4 q => wp_pure (q.re fun _ Q hr => ?_)) fun _ _ _ x => wp_throw x)
  obtain ⟨a1, -, -, f, a2, -⟩ := hr
  exact ⟨a1, f, a2⟩

/-! ### Closing a telescope -/

/-- The telescope closed from the binder `j` on, over the variables `i ..`. -/
def closeR (mk : Expr → Expr → Expr) (i : Nat) (body : Expr) : Nat → List Expr → Expr
  | j, [] => body.abstractRange i j
  | j, ty :: tys => mk (ty.abstractRange i j) (closeR mk i body (j + 1) tys)

theorem closeR_tele (i : Nat) (body : Expr) : ∀ (tys : List Expr) (j : Nat), closeR .forallE i body j tys = (closeTelescope tys (i + j) body).abstractRange i j
  | [], _ => rfl
  | ty :: tys, j => by
    show Expr.forallE _ (closeR .forallE i body (j + 1) tys) = Expr.forallE _ (((closeTelescope tys (i + j + 1) body).abstract1 (i + j) 0).abstractRange i j (0 + 1))
    rw [closeR_tele i body tys (j + 1), abstractRange_succ]; rfl

theorem closeR_lams (i : Nat) (body : Expr) : ∀ (tys : List Expr) (j : Nat), closeR .lam i body j tys = (closeLams tys (i + j) body).abstractRange i j
  | [], _ => rfl
  | ty :: tys, j => by
    show Expr.lam _ (closeR .lam i body (j + 1) tys) = Expr.lam _ (((closeLams tys (i + j + 1) body).abstract1 (i + j) 0).abstractRange i j (0 + 1))
    rw [closeR_lams i body tys (j + 1), abstractRange_succ]; rfl

theorem closeR_tele0 (i : Nat) (body : Expr) (tys : List Expr) : closeR .forallE i body 0 tys = closeTelescope tys i body := (closeR_tele i body tys 0).trans (abstractRange_zero _ _ _)
theorem closeR_lams0 (i : Nat) (body : Expr) (tys : List Expr) : closeR .lam i body 0 tys = closeLams tys i body := (closeR_lams i body tys 0).trans (abstractRange_zero _ _ _)

/-- An array of nodes that the abstraction does not write. -/
def RAr (p : W) (tw : List W) (g : State) (s : St σ) (_ : Bst G g s) : Prop := ∀ j x, tw[j]? = some x → ld32 C s.mem (slot4 p j) = some x

theorem pin_out {q : W} (h1 : 300647710720 ≤ q.toNat) (h2 : q.toNat < 302795194368) : ¬ QuW q ∧ ¬ XaW q ∧ AreaG q := by
  refine ⟨fun h => ?_, fun h => ?_, by unfold AreaG; omega⟩
  · unfold QuW at h
    rcases h with h | h | h | h | h
    · have h := h.1; unfold NW at h; omega
    · have := h.num'; omega
    · omega
    · omega
    · omega
  · rcases h with h | h | h
    · subst h; revert h1; decide
    · subst h; revert h1; decide
    · have := ownXO h; omega

theorem RAr.kept {p : W} {tw : List W} (h1 : 300647710720 ≤ p.toNat) (h2 : p.toNat + 4 * tw.length ≤ 302795194368) (h4 : p.toNat % 4 = 0) : Kept XaW (RAr (G := G) p tw) := ⟨fun Q Q' h hr j x hx => by
  have hj := (List.getElem?_eq_some_iff.mp hx).1
  have e := slot4_toNat (b := p) (j := j) (n := tw.length) (by omega) (by omega)
  have a8 := align8_toNat (slot4 p j)
  obtain ⟨o1, o2, o3⟩ := pin_out (q := align8 (slot4 p j)) (by omega) (by omega)
  exact (ld32_congr (by omega) (h.mem _ o1 o2 o3)).trans (hr j x hx)⟩
/-- The two binders. -/
def BiTag (tag : W) (mk : Expr → Expr → Expr) : Prop := (tag = 6 ∧ mk = .forallE) ∨ (tag = 5 ∧ mk = .lam)

omit hK in
theorem Blt.bi [Kept NoW R] {tag a b : W} {mk : Expr → Expr → Expr} {F E : Expr} (ht : BiTag tag mk) (h : Blt V Z R Q0 P L s') (h1 : (a, F) ∈ L) (h2 : (b, E) ∈ L) :
    wp (Nm.l_nd_mk C tag a b 0) (fun w s2 => Blt V Z R Q0 P ((w, mk F E) :: L) s2) X s' := by
  rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h.pi h1 h2
  · exact h.lam h1 h2

/-- **`xo_close`** closes the body over the variables `i ..` of the types `tys`. -/
theorem xo_close_wp (hz : ∀ q, XaW q → Z q) {tag p e : W} {mk : Expr → Expr → Expr} (ht : BiTag tag mk) {i : Nat} {tw : List W} {tys : List Expr} {body : Expr} (hl : tw.length = tys.length) (hin : i + tys.length ≤ 2 ^ 30)
    (hR : ∀ g s Q, R g s Q → RAr p tw g s Q) (h : Blt V Z (And2 R XoT) Q0 P L s') (hb : (e, body) ∈ L) (hty : ∀ q ∈ tw.zip tys, q ∈ L) :
    wp (Nm.l_xo_close C tag p (nw tys.length) (nw i) e) (fun w s2 => Blt V Z (And2 R XoT) Q0 P ((w, closeR mk i body 0 tys) :: L) s2) X s' := by
  dsimp only [Nm.l_xo_close, Nm.s_xo_close]
  have h0 : (0 : W).toNat = 0 := rfl
  rw [Fd_xo_absr G.hctx]
  refine wp_retS (wp_call ((xo_absr_wp (c := 0) hz hin h.dec hb).imp (fun w s1 g1 => wp_popS ?_) fun _ _ _ x => wp_throw x))
  refine wp_seqI (fun vs s2 => ∃ w, vs = [0, w, tag, p, nw tys.length, nw i, e] ∧ Blt V Z (And2 R XoT) Q0 P ((w, closeR mk i body 0 tys) :: L) s2)
    (wp_while (fun vs s2 => ∃ j w, j ≤ tys.length ∧ vs = [nw j, w, tag, p, nw tys.length, nw i, e] ∧ Blt V Z (And2 R XoT) Q0 P ((w, closeR mk i body j (tys.drop j)) :: L) s2) ?_ ⟨_, w, Nat.le_refl _, rfl, by rw [List.drop_length]; exact g1⟩) ?_
  · rintro _ s2 ⟨j, w, hj, rfl, g2⟩
    refine ⟨_, rfl, fun j0 => ?_, fun j0 => ?_⟩
    · have : j = 0 := by have := congrArg BitVec.toNat j0; rwa [show List.getD [nw j, w, tag, p, nw tys.length, nw i, e] 0 0 = nw j from rfl, nw_toNat (by omega)] at this
      subst this
      exact ⟨w, rfl, g2⟩
    · obtain ⟨j, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by have : j ≠ 0 := fun x => j0 (by subst x; rfl); omega⟩
      have e1 : nw (j + 1) - 1 = nw j := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, nw_toNat (by omega), nw_toNat (by omega), show (1 : W).toNat = 1 from rfl]; omega
      nrm
      rw [e1, slot4_shl]
      have hj' : j < tw.length := by omega
      have hj2 : j < tys.length := by omega
      have r1 : ld32 C s2.mem (slot4 p j) = some tw[j] := by
        obtain ⟨_, _, Q, -, -, ⟨r0, -⟩, -⟩ := g2
        exact hR _ _ _ r0 j _ (List.getElem?_eq_getElem hj')
      have hmm : (tw[j], tys[j]) ∈ L := hty _ (List.mem_iff_getElem?.2 ⟨j, List.getElem?_zip_eq_some.2 ⟨List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hj2⟩⟩)
      refine wp_ev (by exact r1) ?_
      rw [Fd_xo_absr G.hctx]
      refine wp_call ((xo_absr_wp (c := 0) hz (by omega) g2.dec.dec (.tail _ hmm)).imp (fun w2 s3 g3 => wp_popS ?_) fun _ _ _ x => wp_throw x)
      rw [Fd_ndmk G.hctx]
      refine wp_call ((g3.dec.bi ht (.head _) (.tail _ (.head _))).imp (fun w3 s4 g4 => wp_pure ?_) fun _ _ _ x => wp_throw x)
      refine ⟨j, w3, by omega, rfl, g4.sub (mem1 ?_ fun _ hp => .tail _ (.tail _ (.tail _ hp)))⟩
      rw [List.drop_eq_getElem_cons hj2]
      exact .head _
  · rintro _ s2 ⟨w, rfl, g2⟩
    exact wp_pure g2
end
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.xo_close_wp
