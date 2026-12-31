import ConPanqueque.NM.Value

/-!
# Trial: the ghost of the head machine's store

What the objects in the machine's area mean, by index; `MStore.lean` says how the words in memory show it.  The type is part of the ghost of every call of the engine (`Gh.pool`), so it
comes before the engine's files.
-/

namespace ConPanqueque.Lift.Stores

inductive MObj where
  /-- a cell that denotes `V` -/
  | cell (V : NM.Val)
  /-- an environment: the instance's id, the entries, innermost first -/
  | chunk (ii : Nat) (s : List NM.Val)
  /-- the memo row of a state `S`, the trail's next row -/
  | row (S : NM.Val) (tr : BitVec 64)
  /-- the row of a closure -/
  | crow (V : NM.Val)

/-- An object and its room, in words of 8 bytes. -/
structure MEnt where
  obj : MObj
  sz : Nat

/-- What is where: by index (`(address - MB) / 8`). -/
abbrev MSt := Nat → Option MEnt

/-- What a caller may rely on: objects that are there, and whether a run is going on (then the area is not started again). -/
structure MStore where
  at_ : MSt
  md : Bool

/-- What a call must leave as it is: the words of the spine pool, up to a mark, and the objects of the machine. -/
structure Pinned where
  w : BitVec 64 → BitVec 64
  ms : MStore

instance : CoeFun Pinned fun _ => BitVec 64 → BitVec 64 := ⟨Pinned.w⟩

end ConPanqueque.Lift.Stores
