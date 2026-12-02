import ConLeche.Verify.Frontend.Prepare
import ConPanqueque.Prelude.Hoist

/-! # con-leche's `preparePrelude`, as front, rest and hoist

`preparePrelude_eq`: the prepared stream is the ground hoist (`hoistNatOpGround usedConsts`) of
`frontSpec`'s front (each prelude slot holding the stream's own copy where it has one) followed by the rest
of the stream. -/

namespace ConPanqueque.Prelude

open ConLeche ConLeche.Frontend

theorem preparePrelude_eq (pre : PreludeIx) (ds : Array Declaration) :
    (preparePrelude pre ds).toList =
      (hoistNatOpGround Declaration.usedConsts
        ((frontSpec pre.decls.toList ds.toList).1 ++ (frontSpec pre.decls.toList ds.toList).2).toArray).1.toList := by
  obtain ⟨f1, f2⟩ := frontOf_toList pre.decls.toList #[] ds
  have e : (frontOf #[] pre.decls.toList ds).1 ++ (frontOf #[] pre.decls.toList ds).2 =
      ((frontSpec pre.decls.toList ds.toList).1 ++ (frontSpec pre.decls.toList ds.toList).2).toArray := by
    apply Array.ext'; simp only [Array.toList_append, f1, f2]; simp
  unfold preparePrelude prepareD
  show (hoistNatOpGround Declaration.usedConsts
    ((frontOf #[] pre.decls.toList ds).1 ++ (frontOf #[] pre.decls.toList ds).2)).1.toList = _
  rw [e]

end ConPanqueque.Prelude
