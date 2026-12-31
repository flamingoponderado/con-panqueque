import ConPanqueque.Lift.Trial.BkWk

/-!
# Trial: what a node says about its term

**`Blt.inf`**: the flags and the range stored with a node of the list; **`Blt.sortP`**, **`Blt.constP`**:
the parts of a sort and of a constant.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart QP2)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g : State} {s s' : St σ} {Z : W → Prop} {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} {Q0 : Bst G g s} {P : ConLeche.Model.EnvModel V G.env → Prop} {L : List (W × Expr)}

/-- **The flags and the range of a node.** -/
theorem Blt.inf {N : W} {t : Expr} (h : Blt V Z R Q0 P L s') (hN : (N, t) ∈ L) : ∃ f r, ld8 C s'.mem (N <<< (4 : Nat) + 13) = some f ∧ ld32 C s'.mem (N <<< (4 : Nat) + 12) = some r ∧
    (f &&& 1 = 0 → t.hasLevelParam = false) ∧ (f &&& 4 = 0 ↔ t.hasFvar = false) ∧ (r >>> (16 : Nat) = 65535 ∨ t.bvarBound ≤ (r >>> (16 : Nat)).toNat) := by
  obtain ⟨v, h1, h2⟩ := h.flag hN
  obtain ⟨g1, sg, Q, hq, -, hr, h3⟩ := h
  have hd : Q.D N t := h3 _ hN
  obtain ⟨_, _, _, _, _, _, q⟩ := Q.inv.nd
  obtain ⟨⟨w, q1, o, rfl, -⟩, ⟨r, q2, -⟩, -, -⟩ := q.all N t hd
  obtain rfl := Option.some.inj (h1.symm.trans q1)
  refine ⟨_, r, h1, q2, fun e => ?_, h2, Q.inv.fr.rng N t hd r q2⟩
  revert e; cases t.hasLevelParam <;> cases o <;> cases t.hasFvar <;> decide
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Blt.inf
