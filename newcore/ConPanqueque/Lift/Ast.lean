import ConPanqueque.Lift.Top

/-! # Lift kit: spelling of imported syntax

Names of an imported program are byte lists (`nm [116, 97, 98]`), so that comparing two of
them is a closed computation. -/

namespace ConPanqueque.Lift
open Flapjack Flapjack.Pancake.PanLang Flapjack.Basis.Pure.MlString

/-- A name from its bytes. -/
def nm (l : List Nat) : MlS := MlString.implode (l.map (BitVec.ofNat 8))

variable {σ : Type}

/-! ### Finding a function of a program

Looking a function up by unfolding `List.lookup` is linear in the program and is done by the
elaborator's evaluator; the lemmas below leave the two closed computations (the position of the
name, the length and distinctness of the parameters) to the kernel. -/

theorem lookup_of_idx {β : Type} (P : List (MlS × β)) (f : MlS) (i : Nat) (e : MlS × β)
    (hi : idx (P.map Prod.fst) f = some i) (he : P[i]? = some e) : P.lookup f = some e.2 := by
  induction P generalizing i with
  | nil => cases hi
  | cons a t ih =>
    obtain ⟨g, v⟩ := a
    simp only [List.map_cons, idx] at hi
    by_cases hfg : f = g
    · subst hfg
      rw [ite_eq_left rfl] at hi
      cases hi
      simp only [List.getElem?_cons_zero, Option.some.injEq] at he
      subst he
      simp [List.lookup]
    · rw [ite_eq_right hfg] at hi
      cases hj : idx (t.map Prod.fst) f with
      | none => rw [hj] at hi; cases hi
      | some j =>
        rw [hj] at hi
        cases hi
        simp only [List.getElem?_cons_succ] at he
        have hb : (f == g) = false := by simpa using hfg
        simp only [List.lookup, hb]
        exact ih j hj he

theorem arity_of_lookup {P : Prog} {f : MlS} {ws : List W} {ps : List MlS} {b : ProgHOL 64}
    (hl : P.lookup f = some (ps, b)) (hn : ps.Nodup) (hlen : ps.length = ws.length) :
    arity P f ws = some (ps, b) := by
  simp only [arity, hl]
  rw [ite_eq_left ⟨hn, hlen⟩]

/-! ### Recursive functions

A function that is recursive, or calls one that is, is lifted with its callees left as
`Fd C P g args`: the meaning of the program's function `g`, total. -/

/-- The meaning of function `f` of `P`, a fault if there is none of this name and arity. -/
noncomputable def Fd (C : Ctx) (P : Prog) (f : MlS) (ws : List W) : PM σ W :=
  (F C P f ws).getD PM.fault

theorem F_some {C : Ctx} {P : Prog} {f : MlS} {ws : List W} {pb : List MlS × ProgHOL 64}
    (ha : arity P f ws = some pb) : F (σ := σ) C P f ws = some (Fd C P f ws) := by
  simp only [Fd, F, ha, Option.map_some, Option.getD_some]

end ConPanqueque.Lift
