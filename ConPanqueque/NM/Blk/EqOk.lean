import ConPanqueque.NM.Blk.ConstQ
import ConLeche.Kernel.Inductives.BlockTail

/-!
# The comparison as an answer of the record

**`eqOk`**: `q_eq` said yes: `isDefEq` of `semOps` says yes, in every environment that has the telescope.
**`stg_nil`**: the empty telescope.  **`reduceMember_ok`**: a member at its telescope, from the three answers.
-/

namespace NM.Blk
open ConLeche ConLeche.Model ConLeche.Semantics ConLeche.Verify

universe w
variable {V : Type w} [SetTheory V]

/-- **`q_eq` said yes.** -/
theorem eqOk {env env' : Env} {M : Name → List Nat → V} {Q : QCtx} {T : Nat → Expr} {a b : Expr} (h : a = b ∨ ∃ cx d us, Asked env M Q T cx d 1 us a b) (hQ : QHasT Q T env') (s : Level) (d' : Nat) :
    (semOps V env M s).isDefEq env' d' a b = .ok true := by
  refine semDefEq.2 fun env'' hx m hM _ φ => ?_
  rcases h with rfl | ⟨cx, d, us, h⟩
  · exact fun _ _ _ _ _ _ _ _ _ => rfl
  · exact (h.says m hM (hQ.ext hx) φ).eq rfl d'

/-- **A member at its telescope.** -/
theorem reduceMember_ok {ops : CheckerOps CheckM} {env : Env} {ms : MemberShape} {nP : Nat} {t' : Expr} (h0 : ∀ u, ms.cvT.type.piResult ≠ .sort u) (h1 : ms.cvT.name ∉ declinedAtDefinition)
    (h2 : checkConstantVal ops env ms.cvT = .ok ()) (h3 : reducedFormer ops env ms.cvT (nP + ms.nIdx) = .ok { ms.cvT with type := t' }) (h4 : ops.isDefEq env 0 ms.cvT.type t' = .ok true) :
    reduceMember ops env ms nP = .ok { ms with cvT := { ms.cvT with type := t' } } := by
  have e0 : formerDefHeaded ms.cvT = true := by
    unfold formerDefHeaded formerResSort
    split
    · rename_i u e; exact absurd e (h0 u)
    · rfl
  have e1 : declinedAtDefinition.contains ms.cvT.name = false := by rw [List.contains_eq_mem]; exact decide_eq_false h1
  unfold reduceMember
  simp only [e0, e1, h2, h3, h4, bind, Except.bind, pure, Except.pure, if_true, Bool.false_eq_true, if_false, ite_true, ite_false]

/-- **A member that shows its telescope.** -/
theorem reduceMember_sort {ops : CheckerOps CheckM} {env : Env} {ms : MemberShape} {nP : Nat} {u : Level} (h : ms.cvT.type.piResult = .sort u) : reduceMember ops env ms nP = .ok ms := by
  have e0 : formerDefHeaded ms.cvT = false := by unfold formerDefHeaded formerResSort; rw [h]; rfl
  unfold reduceMember
  simp only [e0, Bool.false_eq_true, if_false, ite_false, pure, Except.pure]
end NM.Blk
#print axioms NM.Blk.eqOk
#print axioms NM.Blk.reduceMember_ok
#print axioms NM.Blk.reduceMember_sort
