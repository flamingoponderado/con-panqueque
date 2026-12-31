import ConPanqueque.Lift.Checker.FInvAt

/-!
# the state of the reader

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

/-- **The expressions of the stream**, closed for free variables: an entry of the table is 0 where con-leche has none; no number from `N` on is taken. -/
structure ExRd (C : Ctx) (m : W → W) (A : Atoms) (B N : Nat) (t : IdTable Expr) : Prop where
  cnt : m 68719483136 = nw N
  lim : N ≤ 1000000000
  rd : ∀ i, i < N → (ld32 C m (xiA i) = some 0 ∧ t.get? i = none) ∨ ∃ w e, w ≠ 0 ∧ ld32 C m (xiA i) = some w ∧ t.get? i = some e ∧ Den C m A B w e ∧ e.hasFvar = false
  up : ∀ i, N ≤ i → t.get? i = none
  z : ∀ i, N ≤ i → i < 2 ^ 30 → ld32 C m (xiA i) = some 0

/-- What an entry of the table of the levels says: 0 is the level with the number 0, elsewhere it is nothing. -/
def LvE (A : Atoms) (i d : Nat) : Option Level := if d = 0 ∧ i ≠ 0 then none else some (A.lvl d)

/-- **The levels of the stream**, none from `N` on; and for a level that has been the only one of a constant, the list. -/
structure LvRd (C : Ctx) (m : W → W) (A : Atoms) (N : Nat) (t : IdTable Level) : Prop where
  cnt : m 68719483152 = nw N
  pos : 1 ≤ N
  lim : N ≤ 134217728
  zero : t.get? 0 = some .zero
  rd : ∀ i, i < N → ∃ d, ld32 C m (lvxA i) = some (nw d) ∧ d < A.nl ∧ t.get? i = LvE A i d
  up : ∀ i, N ≤ i → t.get? i = none
  one : ∀ i, i < 134217728 → ∃ x, x < 2 ^ 32 ∧ ld32 C m (ll1A i) = some (nw x) ∧ (x ≠ 0 → x - 1 < A.nls ∧ ∃ l, t.get? i = some l ∧ A.lvls (x - 1) = [l])

theorem ExRd.of {C : Ctx} {m : W → W} {A : Atoms} {B N : Nat} {t : IdTable Expr} (h : ExRd C m A B N t) {i : Nat} {e : Expr} (hi : t.get? i = some e) :
    i < N ∧ ∃ w, w ≠ 0 ∧ ld32 C m (xiA i) = some w ∧ Den C m A B w e ∧ e.hasFvar = false := by
  have lt : i < N := Nat.not_le.mp fun c => by rw [h.up i c] at hi; cases hi
  refine ⟨lt, ?_⟩
  rcases h.rd i lt with ⟨-, a⟩ | ⟨w, e', a1, a2, a3, a4, a5⟩
  · rw [a] at hi; cases hi
  · obtain rfl := Option.some.inj (a3.symm.trans hi); exact ⟨w, a1, a2, a4, a5⟩

/-- An entry that is not 0. -/
theorem ExRd.at {C : Ctx} {m : W → W} {A : Atoms} {B N : Nat} {t : IdTable Expr} (h : ExRd C m A B N t) {i : Nat} (i30 : i < 2 ^ 30) {w : W} (hw : ld32 C m (xiA i) = some w) (h0 : w ≠ 0) :
    i < N ∧ ∃ e, t.get? i = some e ∧ Den C m A B w e ∧ e.hasFvar = false := by
  have lt : i < N := Nat.not_le.mp fun c => h0 (Option.some.inj (hw.symm.trans (h.z i c i30)))
  refine ⟨lt, ?_⟩
  rcases h.rd i lt with ⟨a, -⟩ | ⟨w', e, a1, a2, a3, a4, a5⟩
  · exact absurd (Option.some.inj (hw.symm.trans a)) h0
  · obtain rfl := Option.some.inj (a2.symm.trans hw); exact ⟨e, a3, a4, a5⟩

/-- An entry that is 0. -/
theorem ExRd.no {C : Ctx} {m : W → W} {A : Atoms} {B N : Nat} {t : IdTable Expr} (h : ExRd C m A B N t) {i : Nat} (hw : ld32 C m (xiA i) = some 0) : t.get? i = none := by
  by_cases c : i < N
  · rcases h.rd i c with ⟨-, a⟩ | ⟨w, e, a1, a2, -⟩
    · exact a
    · exact absurd (Option.some.inj (a2.symm.trans hw)) a1
  · exact h.up i (Nat.not_lt.mp c)

/-- The table with nothing in it. -/
theorem ExRd.none {C : Ctx} {m : W → W} {A : Atoms} {B : Nat} (h : m 68719483136 = 0) (hz : ∀ i, i < 2 ^ 30 → ld32 C m (xiA i) = some 0) : ExRd C m A B 0 {} :=
  ⟨h, by decide, fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ => by simp [IdTable.get?], fun i _ hi => hz i hi⟩

/-- The table with the level zero. -/
theorem LvRd.start {C : Ctx} {m : W → W} {A : Atoms} (h : m 68719483152 = 1) (h0 : ∃ d, ld32 C m (lvxA 0) = some (nw d) ∧ d < A.nl ∧ A.lvl d = .zero) (h1 : ∃ x, x < 2 ^ 32 ∧ ld32 C m (ll1A 0) = some (nw x) ∧ (x ≠ 0 → x - 1 < A.nls ∧ A.lvls (x - 1) = [.zero]))
    (h2 : ∀ i, 1 ≤ i → i < 134217728 → ld32 C m (ll1A i) = some 0) : LvRd C m A 1 (IdTable.singleton .zero) := by
  refine ⟨h, by decide, by decide, rfl, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · obtain rfl := Nat.lt_one_iff.mp hi
    obtain ⟨d, a1, a2, a3⟩ := h0
    exact ⟨d, a1, a2, by unfold LvE; rw [ite_eq_right fun c => c.2 rfl, a3]; rfl⟩
  · rw [IdTable.get?_singleton, ite_eq_right (by omega)]
  · by_cases c : i = 0
    · subst c
      obtain ⟨x, a1, a2, a3⟩ := h1
      exact ⟨x, a1, a2, fun x0 => ⟨(a3 x0).1, _, rfl, (a3 x0).2⟩⟩
    · exact ⟨0, by decide, h2 i (by omega) hi, fun x => absurd rfl x⟩

/-- What is there at the number 0. -/
theorem LvRd.at0 {C : Ctx} {m : W → W} {A : Atoms} {N : Nat} {t : IdTable Level} (h : LvRd C m A N t) :
    (∃ d, ld32 C m (lvxA 0) = some (nw d) ∧ d < A.nl ∧ A.lvl d = .zero) ∧ ∃ x, x < 2 ^ 32 ∧ ld32 C m (ll1A 0) = some (nw x) ∧ (x ≠ 0 → x - 1 < A.nls ∧ A.lvls (x - 1) = [.zero]) := by
  constructor
  · obtain ⟨d, a1, a2, a3⟩ := h.rd 0 h.pos
    refine ⟨d, a1, a2, ?_⟩
    rw [h.zero] at a3; unfold LvE at a3; rw [ite_eq_right fun c => c.2 rfl] at a3; exact (Option.some.inj a3).symm
  · obtain ⟨x, a1, a2, a3⟩ := h.one 0 (by decide)
    refine ⟨x, a1, a2, fun x0 => ⟨(a3 x0).1, ?_⟩⟩
    obtain ⟨-, l, b1, b2⟩ := a3 x0
    obtain rfl := Option.some.inj (h.zero.symm.trans b1); exact b2

section
variable {C : Ctx} {m m' : W → W} {A A' : Atoms} {B B' N : Nat}

/-- The reader's words of the levels, and the store of the levels. -/
theorem LvRd.congr {t : IdTable Level} (h : LvRd C m A N t) (hx : A.Ext A') (o : ∀ q : W, (112742891520 ≤ q.toNat ∧ q.toNat < 114890375168) ∨ q = 68719483152 → m' q = m q) : LvRd C m' A' N t := by
  have hl := h.lim
  refine ⟨(o _ (.inr rfl)).trans h.cnt, h.pos, hl, h.zero, fun i hi => ?_, h.up, fun i hi => ?_⟩
  · obtain ⟨d, a1, a2, a3⟩ := h.rd i hi
    have e := lvxA_nat (i := i) (by omega); have a := align8_toNat (lvxA i)
    exact ⟨d, (ld32_congr (by omega) (o _ (.inl (by omega)))).trans a1, Nat.lt_of_lt_of_le a2 hx.nl, by unfold LvE at a3 ⊢; rw [hx.lvl _ a2]; exact a3⟩
  · obtain ⟨x, x0, x1, x2⟩ := h.one i hi
    have e := ll1A_nat (i := i) (by omega); have a := align8_toNat (ll1A i)
    refine ⟨x, x0, (ld32_congr (by omega) (o _ (.inl (by omega)))).trans x1, fun hx0 => ?_⟩
    obtain ⟨b1, l, b2, b3⟩ := x2 hx0
    exact ⟨Nat.lt_of_lt_of_le b1 hx.nls, l, b2, (hx.lvls _ b1).trans b3⟩

/-- The reader's words of the expressions, when every term is where it was. -/
theorem ExRd.congr {t : IdTable Expr} (h : ExRd C m A B N t) (hd : ∀ w e, Den C m A B w e → Den C m' A' B' w e) (o : ∀ q : W, (108447924224 ≤ q.toNat ∧ q.toNat < 112742891520) ∨ q = 68719483136 → m' q = m q) : ExRd C m' A' B' N t := by
  have hl := h.lim
  have ox : ∀ i, i < 2 ^ 30 → ld32 C m' (xiA i) = ld32 C m (xiA i) := fun i hi => by
    have e := xiA_nat (i := i) (by omega); have a := align8_toNat (xiA i)
    exact ld32_congr (by omega) (o _ (.inl (by omega)))
  refine ⟨(o _ (.inr rfl)).trans h.cnt, hl, fun i hi => ?_, h.up, fun i i1 i2 => (ox i i2).trans (h.z i i1 i2)⟩
  rw [ox i (by omega)]
  exact (h.rd i hi).imp_right fun ⟨w, e, a0, a1, a2, a3, a4⟩ => ⟨w, e, a0, a1, a2, hd _ _ a3, a4⟩

/-- **One more expression**, with the number `n`. -/
theorem ExRd.ins {t : IdTable Expr} (h : ExRd C m A B N t) {n : Nat} (hN : n < 1000000000) (hd : ∀ w e, Den C m A B w e → Den C m' A' B' w e) {w : W} {e : Expr} (hx : LnX C m m' n w) (hw : Den C m' A' B' w e) (he : e.hasFvar = false) :
    ExRd C m' A' B' (nxN N n) (t.insert n e) := by
  have hl := h.lim
  have w0 : w ≠ 0 := fun c => by
    obtain ⟨_, _, _, _, r, -⟩ := hw.view
    have := r.lo; rw [c] at this; exact absurd this (by decide)
  have nn := nxN_le (N := N) (n := n)
  refine ⟨hx.nie N (by omega) h.cnt, nxN_lt hl hN, fun i hi => ?_, fun i hi => by rw [IdTable.get?_insert, ite_eq_right (by omega)]; exact h.up i (by omega), fun i i1 i2 => (hx.xi i i2).trans ((ite_eq_right (by omega)).trans (h.z i (by omega) i2))⟩
  have i30 : i < 2 ^ 30 := by have := nxN_lt hl hN; omega
  rw [IdTable.get?_insert, hx.xi i i30]
  by_cases c : i = n
  · subst c
    rw [ite_eq_left rfl, ite_eq_left rfl]
    exact .inr ⟨w, e, w0, rfl, rfl, hw, he⟩
  · rw [ite_eq_right c, ite_eq_right c]
    by_cases g : i < N
    · exact (h.rd i g).imp_right fun ⟨w, e, a0, a1, a2, a3, a4⟩ => ⟨w, e, a0, a1, a2, hd _ _ a3, a4⟩
    · exact .inl ⟨h.z i (Nat.not_lt.mp g) i30, h.up i (Nat.not_lt.mp g)⟩
end

/-- **An expression line on con-leche's side.** -/
theorem expr_apply {st : StateD} {N : Nat} {r : ExprRec} {e : Expr} (h : st.exprs.get? N = none) (he : exprOf st.lk r = .ok e) {lineNo : Nat} (hl : lineNo ≠ 0) :
    applyOk st (.expr N r) lineNo = some { st with exprs := st.exprs.insert N e } := by
  have e0 : (lineNo == 0) = false := beq_eq_false_iff_ne.2 hl
  simp only [applyOk, applyLine, LineRec.placed, e0, Bool.not_false, ite_true, applyRecord, parseExprEntryD, he, StateD.freshExpr, fresh_of h]
  rfl

/-- **A level line on con-leche's side.** -/
theorem level_apply {st : StateD} {N : Nat} {r : LevelRec} {e : Level} (h : st.levels.get? N = none) (he : levelOf st.lk r = .ok e) {lineNo : Nat} (hl : lineNo ≠ 0) :
    applyOk st (.level N r) lineNo = some { st with levels := st.levels.insert N e } := by
  have e0 : (lineNo == 0) = false := beq_eq_false_iff_ne.2 hl
  simp only [applyOk, applyLine, LineRec.placed, e0, Bool.not_false, ite_true, applyRecord, parseLevelEntryD, he, StateD.freshLevel, fresh_of h]
  rfl

end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.LvRd.congr
#print axioms ConPanqueque.Lift.Front.ExRd.ins
#print axioms ConPanqueque.Lift.Front.expr_apply
#print axioms ConPanqueque.Lift.Front.level_apply
