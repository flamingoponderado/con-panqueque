import ConLeche.Frontend.NatOpGround
import Std.Data.HashMap.Lemmas

/-! # con-leche's name index, as a fold

`nameIdx ds`: the map `hoistTargets` builds first — each name to the first record declaring it
(`HoistSpec.lean`: `nameIdx_eq`).  `forIn_id_yield'`: an `Id` loop that always yields is a fold. -/

namespace ConPanqueque.Prelude

open ConLeche ConLeche.Frontend

/-- con-leche's name index, as a fold. -/
def nameIdx (ds : Array Declaration) : Std.HashMap Name Nat :=
  List.foldl (fun b a => List.foldl (fun b n => if (!b.contains n) = true then b.insert n a else b) b ds[a]!.names)
    ∅ (List.range' 0 ds.size)

theorem forIn_id_yield' {α β : Type} (l : List α) (init : β)
    (f : α → β → Id (ForInStep β)) (F : α → β → β)
    (hf : ∀ a b, f a b = ForInStep.yield (F a b)) :
    forIn l init f = l.foldl (fun b a => F a b) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih => rw [List.forIn_cons, hf]; exact ih _

end ConPanqueque.Prelude
