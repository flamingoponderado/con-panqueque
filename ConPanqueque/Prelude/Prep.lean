import ConLeche.Verify.Frontend.Prepare
import ConPanqueque.Prelude.Hoist

/-! # con-leche's `preparePrelude` at an in-time ground

`preparePrelude_front`: when every operation's ground is declared in time in the front-then-rest
list (`HoistOK`), the prepared stream is `frontSpec`'s front (each prelude slot holding the stream's
own copy where it has one) followed by the rest of the stream — the list the program folds. -/

namespace ConPanqueque.Prelude

open ConLeche ConLeche.Frontend

theorem preparePrelude_front (pre : PreludeIx) (ds : Array Declaration)
    (hH : HoistOK ((frontSpec pre.decls.toList ds.toList).1 ++ (frontSpec pre.decls.toList ds.toList).2).toArray) :
    (preparePrelude pre ds).toList =
      (frontSpec pre.decls.toList ds.toList).1 ++ (frontSpec pre.decls.toList ds.toList).2 := by
  obtain ⟨f1, f2⟩ := frontOf_toList pre.decls.toList #[] ds
  have e : (frontOf #[] pre.decls.toList ds).1 ++ (frontOf #[] pre.decls.toList ds).2 =
      ((frontSpec pre.decls.toList ds.toList).1 ++ (frontSpec pre.decls.toList ds.toList).2).toArray := by
    apply Array.ext'; simp only [Array.toList_append, f1, f2]; simp
  unfold preparePrelude prepareD
  simp only [hoistNatOpGround]
  rw [e, hoistTargets_ok _ _ hH]
  simp

end ConPanqueque.Prelude
