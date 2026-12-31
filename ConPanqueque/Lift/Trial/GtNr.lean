import ConPanqueque.Lift.Trial.GtNq

/-!
# Trial: `pg_natop`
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
  {L : List (W × Expr)} {a b c d l r : W} {F T E Y : Expr} {u : Level}

/-- The guard, the count of level parameters and the type of a `Nat` operation. -/
structure NoG (env : Env) (i n : Nat) (T : Expr) : Prop where
  g : NatG env i
  nl : n = 0
  ty : T = shE .anonymous (opC i)
  bool : i = 4 ∨ i = 5 → StOk env 1 0 boolName

set_option maxRecDepth 8000 in
/-- **`pg_natop`.** -/
theorem natop_wp (Y : Gy G) {i n : Nat} (hi : i ≤ 5 ∨ i = 14) {v : Expr} [hK : Kept GaW R] [hB : Kept BuW R] [Has R CelR] [Has R (CurR (opN i) v)] (hz : ∀ q, GaW q ∨ BuW q → Z q) (hv : ∀ d, NM.Sco d v) (hn : n < 2 ^ 32) (h : Blt V Z (And2 R XoT) Q0 P L s') (hb : (b, v) ∈ L) (hT : (d, T) ∈ L) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 110, 97, 116, 111, 112]) [nw i, b, nw n, d]) (fun _ s2 => NoG G.env i n T ∧ Blt V Z (And2 R XoT) Q0 (fun m => P m ∧ EqLs m.M (eqR v i)) L s2) X s' := by
  have zG : ∀ q, GaW q → Z q := fun q x => hz q (.inl x)
  have zB : ∀ q, BuW q → Z q := fun q x => hz q (.inr x)
  have kX : Kept BuW (XoT (G := G)) := XoT.kept fun q x y => by have := ownXO y; unfold BuW at x; omega
  have kN : Kept NoW R := hB.no
  unfold Fd; rw [Nm.F_pg_natop G.hctx]
  show wp (Nm.l_pg_natop C _ _ _ _) _ _ _
  dsimp only [Nm.l_pg_natop, Nm.s_pg_natop]
  refine wp_retS (callT (natop_guard_wp zB h.dec (by omega)) fun r s1 ⟨a0, h⟩ => wp_popS ?_)
  refine wp_seqI (fun vs s2 => ∃ r, vs = [r, nw i, b, nw n, d] ∧ (r ≠ 0 → NoG G.env i n T) ∧ Blt V Z (And2 R XoT) Q0 P L s2) (wp_ite (fun e => wp_pure ⟨_, rfl, fun x => absurd e x, h⟩) fun r0 => ?_) ?_
  · exact callT (natop_stored_wp zB h.dec (by omega) hn hT) fun r2 s2 ⟨a1, h⟩ => wp_pure ⟨_, rfl, fun x => ⟨a0 r0, (a1 x).1, (a1 x).2.1, (a1 x).2.2⟩, h⟩
  rintro _ s2 ⟨r, rfl, a1, h⟩
  nrm
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun r0 => ?_
  exact callT (natop_eqs_wp Y hi zG hv h.dec hb) fun _ s3 h => wp_pure ⟨a1 r0, h⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.natop_wp
