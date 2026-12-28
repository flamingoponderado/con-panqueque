import ConPanqueque.Lift.Trial.FInvAt

/-!
# Trial: the state of the reader

The program's tables of the expressions and of the levels of the stream against con-leche's: **`ExRd`**, **`LvRd`**.  **`ex_after`**: an expression line.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart)

variable {σ : Type}

def lvxA (i : Nat) : W := 112742891520 + nw i <<< (2 : Nat)
def ll1A (i : Nat) : W := 113816633344 + nw i <<< (2 : Nat)

theorem lvxA_nat {i : Nat} (h : i ≤ 2 ^ 27) : (lvxA i).toNat = 112742891520 + 4 * i := by
  unfold lvxA; rw [BitVec.toNat_add, shl_nat, nw64 (by omega), show (112742891520 : W).toNat = 112742891520 from rfl]; omega
theorem ll1A_nat {i : Nat} (h : i ≤ 2 ^ 27) : (ll1A i).toNat = 113816633344 + 4 * i := by
  unfold ll1A; rw [BitVec.toNat_add, shl_nat, nw64 (by omega), show (113816633344 : W).toNat = 113816633344 from rfl]; omega

/-- **The expressions of the stream**: `N` of them, closed for free variables. -/
structure ExRd (C : Ctx) (m : W → W) (A : Atoms) (B N : Nat) (t : IdTable Expr) : Prop where
  cnt : m 68719483136 = nw N
  lim : N ≤ 1000000000
  ex : ∃ g : Nat → Expr, IdR t N g ∧ ∀ i, i < N → ∃ w, ld32 C m (xiA i) = some w ∧ Den C m A B w (g i) ∧ (g i).hasFvar = false

/-- **The levels of the stream**: `N` of them; and for a level that has been the only one of a constant, the list. -/
structure LvRd (C : Ctx) (m : W → W) (A : Atoms) (N : Nat) (t : IdTable Level) : Prop where
  cnt : m 68719483152 = nw N
  pos : 1 ≤ N
  lim : N ≤ 134217728
  zero : t.get? 0 = some .zero
  ex : ∃ (g : Nat → Level) (d : Nat → Nat), IdR t N g ∧ (∀ i, i < N → ld32 C m (lvxA i) = some (nw (d i)) ∧ d i < A.nl ∧ A.lvl (d i) = g i) ∧
    (∀ i, i < N → ∃ x, x < 2 ^ 32 ∧ ld32 C m (ll1A i) = some (nw x) ∧ (x ≠ 0 → x - 1 < A.nls ∧ A.lvls (x - 1) = [g i])) ∧ ∀ i, N ≤ i → i < 134217728 → ld32 C m (ll1A i) = some 0

section
variable {C : Ctx} {m m' : W → W} {A A' : Atoms} {B B' N : Nat}

/-- The reader's words of the levels, and the store of the levels. -/
theorem LvRd.congr {t : IdTable Level} (h : LvRd C m A N t) (hx : A.Ext A') (o : ∀ q : W, (112742891520 ≤ q.toNat ∧ q.toNat < 114890375168) ∨ q = 68719483152 → m' q = m q) : LvRd C m' A' N t := by
  have hl := h.lim
  obtain ⟨g, d, h1, h2, h3, h4⟩ := h.ex
  have o2 : ∀ i, i < 134217728 → ld32 C m' (ll1A i) = ld32 C m (ll1A i) := fun i hi => by
    have e := ll1A_nat (i := i) (by omega); have a := align8_toNat (ll1A i)
    exact ld32_congr (by omega) (o _ (.inl (by omega)))
  refine ⟨(o _ (.inr rfl)).trans h.cnt, h.pos, hl, h.zero, g, d, h1, fun i hi => ?_, fun i hi => ?_, fun i i1 i2 => (o2 i i2).trans (h4 i i1 i2)⟩
  · obtain ⟨a1, a2, a3⟩ := h2 i hi
    have e := lvxA_nat (i := i) (by omega); have a := align8_toNat (lvxA i)
    exact ⟨(ld32_congr (by omega) (o _ (.inl (by omega)))).trans a1, Nat.lt_of_lt_of_le a2 hx.nl, (hx.lvl _ a2).trans a3⟩
  · obtain ⟨x, x0, x1, x2⟩ := h3 i hi
    exact ⟨x, x0, (o2 i (by omega)).trans x1, fun hx0 => ⟨Nat.lt_of_lt_of_le (x2 hx0).1 hx.nls, (hx.lvls _ (x2 hx0).1).trans (x2 hx0).2⟩⟩

/-- The reader's words of the expressions, when every term is where it was. -/
theorem ExRd.congr {t : IdTable Expr} (h : ExRd C m A B N t) (hd : ∀ w e, Den C m A B w e → Den C m' A' B' w e) (o : ∀ q : W, (108447924224 ≤ q.toNat ∧ q.toNat < 112742891520) ∨ q = 68719483136 → m' q = m q) : ExRd C m' A' B' N t := by
  have hl := h.lim
  obtain ⟨g, h1, h2⟩ := h.ex
  refine ⟨(o _ (.inr rfl)).trans h.cnt, hl, g, h1, fun i hi => ?_⟩
  obtain ⟨w, a1, a2, a3⟩ := h2 i hi
  have e := xiA_nat (i := i) (by omega); have a := align8_toNat (xiA i)
  exact ⟨w, (ld32_congr (by omega) (o _ (.inl (by omega)))).trans a1, hd _ _ a2, a3⟩

/-- **One more expression.** -/
theorem ExRd.ins {t : IdTable Expr} (h : ExRd C m A B N t) (hN : N < 1000000000) (hd : ∀ w e, Den C m A B w e → Den C m' A' B' w e) {w : W} {e : Expr} (hx : LnX C m m' N w) (hw : Den C m' A' B' w e) (he : e.hasFvar = false) : ExRd C m' A' B' (N + 1) (t.insert N e) := by
  obtain ⟨g, h1, h2⟩ := h.ex
  refine ⟨hx.nie, hN, fun i => if i = N then e else g i, h1.ins e (fun i hi => ite_eq_right (by omega)) (ite_eq_left rfl), fun i hi => ?_⟩
  by_cases c : i = N
  · subst c
    simp only [ite_true]
    exact ⟨w, (hx.xi _ (by omega)).trans (ite_eq_left rfl), hw, he⟩
  · simp only [ite_eq_right c]
    obtain ⟨w', a1, a2, a3⟩ := h2 i (by omega)
    exact ⟨w', ((hx.xi i (by omega)).trans (ite_eq_right c)).trans a1, hd _ _ a2, a3⟩
end

/-- **An expression line on con-leche's side.** -/
theorem expr_apply {st : StateD} {N : Nat} {g : Nat → Expr} {r : ExprRec} {e : Expr} (h : IdR st.exprs N g) (he : exprOf st.lk r = .ok e) {lineNo : Nat} (hl : lineNo ≠ 0) :
    applyOk st (.expr N r) lineNo = some { st with exprs := st.exprs.insert N e } := by
  have e0 : (lineNo == 0) = false := beq_eq_false_iff_ne.2 hl
  simp only [applyOk, applyLine, LineRec.placed, e0, Bool.not_false, ite_true, applyRecord, parseExprEntryD, he, StateD.freshExpr, h.fresh]
  rfl

/-- **A level line on con-leche's side.** -/
theorem level_apply {st : StateD} {N : Nat} {g : Nat → Level} {r : LevelRec} {e : Level} (h : IdR st.levels N g) (he : levelOf st.lk r = .ok e) {lineNo : Nat} (hl : lineNo ≠ 0) :
    applyOk st (.level N r) lineNo = some { st with levels := st.levels.insert N e } := by
  have e0 : (lineNo == 0) = false := beq_eq_false_iff_ne.2 hl
  simp only [applyOk, applyLine, LineRec.placed, e0, Bool.not_false, ite_true, applyRecord, parseLevelEntryD, he, StateD.freshLevel, h.fresh]
  rfl

end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.LvRd.congr
#print axioms ConPanqueque.Lift.Front.ExRd.ins
#print axioms ConPanqueque.Lift.Front.expr_apply
#print axioms ConPanqueque.Lift.Front.level_apply
