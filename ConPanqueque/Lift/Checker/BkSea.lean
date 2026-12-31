import ConPanqueque.Lift.Checker.BkInv
import ConPanqueque.NM.Blk.AbsOpen

/-!
# the closed forms of the types that the queries' variables have

`q_close` binds every variable of the queries with its type's closed form.  `q_seal` makes these forms once for each number of variables and keeps them in an area of their own.
**`Sea q T`**: if the counter says so, the area holds the closed forms for the context `q` and the types `T`.  The words are nobody else's, so the statement holds as long as the context is the same.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State)
open NM.Blk (QCtx qAbs)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The counter and the area. -/
def SeA (q : W) : Prop := q.toNat = 292057776696 ∨ (292058300416 ≤ q.toNat ∧ q.toNat < 292058824704)

theorem SeA.bv {q : W} (h : SeA q) : BvW q := by unfold SeA at h; unfold BvW; omega

/-- The cell `j` of the area. -/
abbrev seC (j : Nat) : W := 292058300416 + nw j <<< (2 : Nat)

theorem seC_nat {j : Nat} (h : j < 131072) : (seC j).toNat = 292058300416 + 4 * j ∧ SeA (align8 (seC j)) := by
  have e : (seC j).toNat = 292058300416 + 4 * j := by
    show (292058300416 + nw j <<< (2 : Nat) : W).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq, show (292058300416 : W).toNat = 292058300416 from rfl]; omega
  have := align8_toNat (seC j)
  exact ⟨e, .inr (by omega)⟩

section
variable {G : Gx σ C X} {g g' : State} {s s' : St σ} {q q' : QCtx} {T T' : Nat → Expr} {n : Nat}

/-- The first `n` cells hold closed forms. -/
def SeP (q : QCtx) (T : Nat → Expr) (n : Nat) (g : State) (s : St σ) (Q : Bst G g s) : Prop :=
  n ≤ 131072 ∧ ∀ j, j < n → ∃ w r, ld32 C s.mem (seC j) = some w ∧ qAbs q j 0 (T j) = some r ∧ (T j).looseBVarsBounded 0 = true ∧ Q.D w r

/-- **What the counter says.** -/
structure Sea (q : QCtx) (T : Nat → Expr) (g : State) (s : St σ) (Q : Bst G g s) : Prop where
  le : q.nq < 2 ^ 32 → (s.mem 292057776696).toNat ≤ q.nq
  cl : q.nq < 2 ^ 32 → s.mem 292057776696 = nw q.nq → SeP q T q.nq g s Q

theorem SeP.move {Q : Bst G g s} {Q' : Bst G g' s'} (h : SeP q T n g s Q) (hd : ∀ w t, Q.D w t → Q'.D w t) (hm : ∀ a, SeA a → s'.mem a = s.mem a) : SeP q T n g' s' Q' :=
  ⟨h.1, fun j hj => by
    obtain ⟨w, r, h1, h2, h3, h4⟩ := h.2 j hj
    obtain ⟨e1, e2⟩ := seC_nat (j := j) (Nat.lt_of_lt_of_le hj h.1)
    exact ⟨w, r, (ld32_congr (by omega) (hm _ e2)).trans h1, h2, h3, hd _ _ h4⟩⟩

theorem Sea.move {Q : Bst G g s} {Q' : Bst G g' s'} (h : Sea q T g s Q) (hd : ∀ w t, Q.D w t → Q'.D w t) (hm : ∀ a, SeA a → s'.mem a = s.mem a) : Sea q T g' s' Q' := by
  have e := hm 292057776696 (.inl rfl)
  exact ⟨fun n => by rw [e]; exact h.le n, fun n k => (h.cl n (by rw [← e]; exact k)).move hd hm⟩

/-- A new variable: the forms are to be made again. -/
theorem Sea.push {Q : Bst G g s} (h : Sea q T g s Q) (e : q'.nq = q.nq + 1) : Sea q' T' g s Q :=
  ⟨fun n => by have := h.le (by omega); omega, fun n k => by
    have a := h.le (by omega)
    have b := congrArg BitVec.toNat k
    rw [nw_toNat n] at b; omega⟩

/-- The counter is 0. -/
theorem Sea.zero {Q : Bst G g s} (h : s.mem 292057776696 = 0) : Sea q T g s Q :=
  ⟨fun _ => by rw [h]; exact Nat.zero_le _, fun n k => by
    have b := congrArg BitVec.toNat (h.symm.trans k)
    rw [nw_toNat n] at b
    have b : q.nq = 0 := b.symm
    exact ⟨by omega, fun j hj => by omega⟩⟩

/-- Before the first query. -/
theorem Sea.none {Q : Bst G g s} : Sea ⟨2 ^ 32, fun _ => .none, fun _ => []⟩ T g s Q := ⟨fun h => absurd h (Nat.lt_irrefl _), fun h => absurd h (Nat.lt_irrefl _)⟩
end
end ConPanqueque.Lift.Front
