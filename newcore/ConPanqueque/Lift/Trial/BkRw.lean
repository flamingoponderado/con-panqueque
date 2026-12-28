import ConPanqueque.Lift.Trial.BkSt

/-!
# Trial: the memo of a walk over terms

The rewriters of the block checker walk a term with a cursor `c` and note what they have found for a node and
a cursor in a table.  **`RwM T key ok prm Ψ`**: the table `T` holds only notes that are right (`Ψ c t w`: the
word `w` is an answer for the term `t` at `c`), and the parameters `prm` of the walk lie in their cells.
**`rw_get`**, **`rw_put`**: the memo is asked, an answer is noted.  **`NodeV Φ`**: the answers are nodes.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart QP2)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

universe w
section
variable {G : Gx σ C X} {g : State} {s s' : St σ} {V : Type w} [ConLeche.SetTheory V] {Z : W → Prop} {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} {Q0 : Bst G g s} {P : ConLeche.Model.EnvModel V G.env → Prop}
  {L : List (W × Expr)}

/-- The words of a memo table. -/
def TbW (T : T64.Tb) (q : W) : Prop := T64.Own T.d T.p T.cap q

/-- **A memo table**: a step in it is a step of the building state. -/
structure MemoT (G : Gx σ C X) (T : T64.Tb) : Prop where
  lay : T64.Lay C T.d T.p T.cap
  num : ∀ q, TbW T q → BvW q
  stp : ∀ {g : State} {s s' : St σ} (Q : Bst G g s), SameF s.ffi s'.ffi → (∀ q, ¬ TbW T q → s'.mem q = s.mem q) → (∃ f, T64.Map64 C s'.mem T.d T.p T.cap f) →
    ∃ Q' : Bst G g s', Q.Le (TbW T) Q' ∧ Q'.fs = Q.fs ∧ Q'.B = Q.B

/-- The tables `T_XO`, `T_IX`, `T_IX2`. -/
theorem MemoT.of (G : Gx σ C X) {T : T64.Tb} (ht : T ∈ mTabs) : MemoT G T :=
  ⟨mLay G.hA T ht, fun q hq => by have := mOwn ht hq; unfold BvW; omega, fun Q h1 h2 _ => Q.cel h1 h2 fun q hq => by have := mOwn ht hq; unfold Cel BvW; omega⟩

/-- The table `T_XAB`. -/
theorem MemoT.xab (G : Gx σ C X) : MemoT G ⟨68719482240, 224682573824, 24⟩ := by
  have ht : (⟨68719482240, 224682573824, 24⟩ : T64.Tb) ∈ xTabs := .head _
  refine ⟨xLay G.hA _ ht, fun q hq => by have := xOwnR ht hq; unfold BvW; omega, fun Q h1 h2 h3 => ?_⟩
  refine Q.blk h1 h2 (fun q hq => by have := xOwnR ht hq; unfold BvW; omega) ⟨by rw [h2 _ fun x => (xOwn ht x).2.1 rfl]; exact Q.inv.xo.xd, fun t ht' => ?_⟩
  by_cases e : t = ⟨68719482240, 224682573824, 24⟩
  · subst e; exact h3
  · exact (Q.inv.xo.tab t ht').imp fun _ q => q.frame (xLay G.hA t ht') fun a ha => h2 a fun x => e ((xOwn ht x).2.2 t ht' ha)

/-- **The memo**, with the parameters of the walk. -/
def RwM (T : T64.Tb) (key : W → Nat → W) (ok : Nat → Prop) (prm : List (W × W)) (Ψ : Nat → Expr → W → ∀ (g : State) (s : St σ), Bst G g s → Prop) (g : State) (s : St σ) (Q : Bst G g s) : Prop :=
  (∀ p ∈ prm, s.mem p.1 = p.2) ∧ ∃ f, T64.Map64 C s.mem T.d T.p T.cap f ∧ ∀ K, f K ≠ 0 → ∃ e c t, K = key e c ∧ ok c ∧ Q.D e t ∧ Ψ c t (f K) g s Q

/-- The keys are good. -/
structure KeyOk (key : W → Nat → W) (ok : Nat → Prop) : Prop where
  ne : ∀ {e c}, 2 ^ 31 ≤ e.toNat → e.toNat < 2 ^ 32 → ok c → key e c ≠ 0
  inj : ∀ {e c e' c'}, e.toNat < 2 ^ 32 → e'.toNat < 2 ^ 32 → ok c → ok c' → key e c = key e' c' → e = e' ∧ c = c'

/-- The cells of the parameters are not in the tables. -/
def PrmOk (T : T64.Tb) (prm : List (W × W)) : Prop := ∀ p ∈ prm, p.1.toNat % 8 = 0 ∧ BvW p.1 ∧ ¬ TbW T p.1

variable {T : T64.Tb} {key : W → Nat → W} {ok : Nat → Prop} {prm : List (W × W)} {Ψ : Nat → Expr → W → ∀ (g : State) (s : St σ), Bst G g s → Prop}

/-- The memo is kept where neither the table nor the parameters change. -/
theorem RwM.kept {Z' : W → Prop} (hT : MemoT G T) (hp : PrmOk T prm) [hΨ : ∀ c t w, Kept Z' (Ψ c t w)] (hz : ∀ q, Z' q → ¬ TbW T q ∧ ∀ p ∈ prm, q ≠ p.1) : Kept Z' (RwM T key ok prm Ψ) := ⟨fun Q Q' h ⟨h1, f, h2, h3⟩ =>
  ⟨fun p hp' => (h.mem _ (hp p hp').2.1.nqu (fun x => (hz _ x).2 p hp' rfl) (hp p hp').2.1.g).trans (h1 p hp'), f, h2.frame hT.lay fun q hq => h.mem q (hT.num q hq).nqu (fun x => (hz q x).1 hq) (hT.num q hq).g, fun K hK => by
    obtain ⟨e, c, t, a1, a2, a3, a4⟩ := h3 K hK
    exact ⟨e, c, t, a1, a2, h.den _ _ a3, (hΨ c t _).keep Q Q' h a4⟩⟩⟩

theorem RwM.keptN (hT : MemoT G T) (hp : PrmOk T prm) [hΨ : ∀ c t w, Kept NoW (Ψ c t w)] : Kept NoW (RwM T key ok prm Ψ) := RwM.kept hT hp fun _ x => x.elim

/-- The parameters are read. -/
theorem Blt.prmRd (h : Blt V Z (And2 R (RwM T key ok prm Ψ)) Q0 P L s') (hp : PrmOk T prm) {p : W × W} (hm : p ∈ prm) : ld64 C s'.mem p.1 = some p.2 := by
  obtain ⟨_, _, Q, -, -, ⟨-, h1, -⟩, -⟩ := h
  obtain ⟨a1, a2, -⟩ := hp p hm
  rw [← h1 p hm]; exact ld64_dom (G.hA _ a1 (by unfold BvW at a2; omega) (by unfold BvW at a2; omega))

theorem Blt.lo {N : W} {t : Expr} (h : Blt V Z R Q0 P L s') (hN : (N, t) ∈ L) : 2 ^ 31 ≤ N.toNat ∧ N.toNat ≤ 2281701376 := by
  obtain ⟨_, _, _, _, _, _, _, r, q, -⟩ := h.view hN
  exact ⟨r.lo, by have := r.bd; omega⟩

/-- **The memo is asked.** -/
theorem rw_get (hT : MemoT G T) (hk : KeyOk key ok) [hR : Kept NoW R] [hΨ : ∀ c t w, Kept NoW (Ψ c t w)] [hM : Kept NoW (RwM T key ok prm Ψ)] (h : Blt V Z (And2 R (RwM T key ok prm Ψ)) Q0 P L s') {N : W} {c : Nat} {t : Expr} (hN : (N, t) ∈ L) (hc : ok c) :
    wp (Nm.l_tab_get C T.d (key N c)) (fun w s2 => Blt V Z (And2 R (RwM T key ok prm Ψ)) Q0 P L s2 ∧ (w ≠ 0 → Blt V Z (And2 (And2 R (RwM T key ok prm Ψ)) (Ψ c t w)) Q0 P L s2)) X s' := by
  have hh := h
  have hN2 := h.lt hN; have hN1 := (h.lo hN).1
  obtain ⟨g1, sg, Q, hq, h1, ⟨r0, r1, f, r3, r4⟩, h2⟩ := h
  refine (T64.tab_get_wp hT.lay r3 (hk.ne hN1 hN2 hc)).imp (fun w s2 ⟨e, e1, e2⟩ => ⟨hh.still e1 e2, fun w0 => ?_⟩) fun _ _ _ x => x
  subst e
  obtain ⟨e', c', t', a1, a2, a3, a4⟩ := r4 _ w0
  obtain ⟨rfl, rfl⟩ := hk.inj hN2 a3.lt.2 hc a2 a1
  obtain rfl := (h2 _ hN).uniq a3
  have : Blt V Z (And2 (And2 R (RwM T key ok prm Ψ)) (Ψ c t' (f (key N c)))) Q0 P L s' := ⟨g1, sg, Q, hq, h1, ⟨⟨r0, r1, f, r3, r4⟩, a4⟩, h2⟩
  exact this.still e1 e2

/-- **An answer is noted.** -/
theorem rw_put (hT : MemoT G T) (hp : PrmOk T prm) (hk : KeyOk key ok) (hz : ∀ q, TbW T q → Z q) [hR : Kept (TbW T) R] [hΨ : ∀ c t w, Kept (TbW T) (Ψ c t w)] {N w : W} {c : Nat} {t : Expr}
    (h : Blt V Z (And2 (And2 R (RwM T key ok prm Ψ)) (Ψ c t w)) Q0 P L s') (hN : (N, t) ∈ L) (hc : ok c) (hw : w.toNat < 2 ^ 32) :
    wp (Nm.l_tab_put C T.d (key N c) w) (fun _ s2 => Blt V Z (And2 (And2 R (RwM T key ok prm Ψ)) (Ψ c t w)) Q0 P L s2) X s' := by
  have hN2 := h.lt hN; have hN1 := (h.lo hN).1
  obtain ⟨g1, sg, Q, hq, h1, ⟨⟨r0, r1, f, r3, r4⟩, r5⟩, h2⟩ := h
  refine (T64.tab_put_wp (G.hE 11) hT.lay r3 (hk.ne hN1 hN2 hc) Q.inv.drop).imp (fun _ s2 ⟨e1, e2, e3⟩ => ?_) fun _ _ _ x => x
  obtain ⟨Q', q1, -, -⟩ := hT.stp Q e1 e3 ⟨_, e2⟩
  refine ⟨g1, sg, Q', hq, h1.trans (q1.mono hz), ⟨⟨hR.keep _ _ q1 r0, fun p hp' => (e3 _ (hp p hp').2.2).trans (r1 p hp'), _, e2, fun K hK => ?_⟩, (hΨ c t w).keep _ _ q1 r5⟩, fun p hp => q1.den _ _ (h2 p hp)⟩
  have lo : lo32 w = w := BitVec.eq_of_toNat_eq (by unfold lo32; rw [BitVec.toNat_ofNat]; omega)
  unfold T64.fset at hK ⊢
  by_cases e : K = key N c
  · subst e
    rw [ite_eq_left rfl, lo]
    exact ⟨N, c, t, rfl, hc, q1.den _ _ (h2 _ hN), (hΨ c t w).keep _ _ q1 r5⟩
  · rw [ite_eq_right e] at hK ⊢
    obtain ⟨e', c', t', a1, a2, a3, a4⟩ := r4 K hK
    exact ⟨e', c', t', a1, a2, q1.den _ _ a3, (hΨ c' t' _).keep _ _ q1 a4⟩

/-- **The answers are nodes**: `Φ c t t'` says that `t'` is an answer for `t` at the cursor `c`. -/
def NodeV (Φ : Nat → Expr → Expr → Prop) (c : Nat) (t : Expr) (w : W) (g : State) (s : St σ) (Q : Bst G g s) : Prop := ∃ t', Φ c t t' ∧ Q.D w t'

instance {Z : W → Prop} {Φ : Nat → Expr → Expr → Prop} {c : Nat} {t : Expr} {w : W} : Kept Z (NodeV (G := G) Φ c t w) := ⟨fun _ _ h ⟨t', h1, h2⟩ => ⟨t', h1, h.den _ _ h2⟩⟩

theorem Blt.ofV {Φ : Nat → Expr → Expr → Prop} {c : Nat} {t : Expr} {w : W} (h : Blt V Z (And2 R (NodeV Φ c t w)) Q0 P L s') : ∃ t', Φ c t t' ∧ Blt V Z R Q0 P ((w, t') :: L) s' := by
  obtain ⟨g1, sg, Q, hq, h1, ⟨r0, t', r1, r2⟩, h2⟩ := h
  exact ⟨t', r1, g1, sg, Q, hq, h1, r0, mem1 (P := fun p : W × Expr => Q.D p.1 p.2) r2 h2⟩

theorem Blt.toV {Φ : Nat → Expr → Expr → Prop} {c : Nat} {t t' : Expr} {w : W} (h : Blt V Z R Q0 P L s') (hw : (w, t') ∈ L) (hΦ : Φ c t t') : Blt V Z (And2 R (NodeV Φ c t w)) Q0 P L s' := by
  obtain ⟨g1, sg, Q, hq, h1, r0, h2⟩ := h
  exact ⟨g1, sg, Q, hq, h1, ⟨r0, t', hΦ, h2 _ hw⟩, h2⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.rw_get
#print axioms ConPanqueque.Lift.Front.rw_put
