import ConRon.Bridge.Frontend.Prepare

/-! # Handle-level notions of the override pass

`isVal`/`valName`: a value record (not a block) and its name handle; `keyOf`: a prelude record's key
handle; `pickW`/`frontW`: con-leche's `pickSpec`/`frontSpec` on handles (the stream's own copy of a
prelude declaration moves into its slot); `KeyW`: every prelude record has a key; the index view the
override pass computes (`marksAt`, `frontAt`) and `frontW_idx`, which says it is `frontW`. -/

open ConRon.Arena

namespace ConPanqueque.Prelude

/-- Not an inductive block. -/
def isVal : IDeclaration → Bool
  | .indDecl .. => false
  | _ => true

/-- A value record's name handle. -/
def valName : IDeclaration → NIdx
  | .defnDecl cv .. | .thmDecl cv .. | .opaqueDecl cv .. | .axiomDecl cv | .quotDecl _ cv => cv.name
  | .indDecl .. => default

theorem names_val {d : IDeclaration} (h : isVal d = true) : d.names = [valName d] := by
  cases d <;> simp_all [isVal, valName, IDeclaration.names]

/-- A prelude record's key handle. -/
def keyOf (p : IDeclaration) : NIdx := p.names.head?.getD default

/-- Does `d` declare the handle `k` (con-ron's `declares`: any of its names)? -/
def declW (k : NIdx) (d : IDeclaration) : Bool := d.names.contains k

/-- con-leche's `pickSpec` on handles: the first record declaring `k`, and the list without it. -/
def pickW (k : NIdx) : List IDeclaration → Option IDeclaration × List IDeclaration
  | [] => (none, [])
  | d :: ds => if declW k d then (some d, ds) else ((pickW k ds).1, d :: (pickW k ds).2)

/-- con-leche's `frontSpec` on handles: each prelude record's slot holds the first remaining stream
record declaring its key (moved out of the stream), else the prelude record itself; then the rest. -/
def frontW : List IDeclaration → List IDeclaration → List IDeclaration × List IDeclaration
  | [], ds => ([], ds)
  | p :: ps, ds =>
    (((pickW (keyOf p) ds).1.getD p) :: (frontW ps (pickW (keyOf p) ds).2).1,
      (frontW ps (pickW (keyOf p) ds).2).2)

/-- What the pass establishes of the prelude: every record has a key (its first name). -/
def KeyW (P : List IDeclaration) : Prop := ∀ p ∈ P, p.names.head? = some (keyOf p)

/-! ## The index view the program computes

The stream is `q 0, …, q (n-1)`, the prelude `p 0, p 1, …`.  The program marks the stream records it
moves (`m`); `firstUn` is the first unmarked one declaring a key, `marksAt j` the marks after the first
`j` prelude records, `frontAt j` what slot `j` holds.  `frontW_idx`: that is `frontW`. -/

/-- `m`, and `r`'s index marked as well. -/
def markO (m : Nat → Bool) (r : Option Nat) : Nat → Bool := fun k => m k || r == some k

/-- The first unmarked index below `n` whose record declares `key`. -/
def firstUn (q : Nat → IDeclaration) (n : Nat) (m : Nat → Bool) (key : NIdx) : Option Nat :=
  (List.range n).find? (fun k => !m k && declW key (q k))

/-- The marks after the first `j` prelude records. -/
def marksAt (q : Nat → IDeclaration) (n : Nat) (p : Nat → IDeclaration) : Nat → Nat → Bool
  | 0 => fun _ => false
  | j + 1 => markO (marksAt q n p j) (firstUn q n (marksAt q n p j) (keyOf (p j)))

/-- What prelude slot `j` holds. -/
def frontAt (q : Nat → IDeclaration) (n : Nat) (p : Nat → IDeclaration) (j : Nat) : IDeclaration :=
  ((firstUn q n (marksAt q n p j) (keyOf (p j))).map q).getD (p j)

theorem pickW_sel (key : NIdx) (q : Nat → IDeclaration) (m : Nat → Bool) : ∀ L : List Nat, L.Nodup →
    (pickW key ((L.filter (fun k => !m k)).map q)).1 = (L.find? (fun k => !m k && declW key (q k))).map q ∧
    (pickW key ((L.filter (fun k => !m k)).map q)).2 =
      (L.filter (fun k => !markO m (L.find? (fun k => !m k && declW key (q k))) k)).map q
  | [], _ => by simp [pickW]
  | k :: L, hnd => by
    have hk : k ∉ L := (List.nodup_cons.mp hnd).1
    have ih := pickW_sel key q m L (List.nodup_cons.mp hnd).2
    have hfin : ∀ x, L.find? (fun k => !m k && declW key (q k)) = some x → x ≠ k := by
      intro x hx e; subst e; exact hk (List.mem_of_find?_eq_some hx)
    cases hm : m k
    · cases hd : declW key (q k)
      · -- unmarked, not declaring: kept, the search goes on
        have e1 : (k :: L).find? (fun k => !m k && declW key (q k)) = L.find? (fun k => !m k && declW key (q k)) := by
          simp [hm, hd]
        rw [e1]
        simp only [List.filter_cons, hm, Bool.not_false, ite_true, List.map_cons, pickW, hd, Bool.false_eq_true,
          ite_false]
        refine ⟨ih.1, ?_⟩
        rw [ih.2]
        have : (!markO m (L.find? (fun k => !m k && declW key (q k))) k) = true := by
          simp only [markO, hm, Bool.false_or, Bool.not_eq_true']
          cases e : L.find? (fun k => !m k && declW key (q k)) with
          | none => rfl
          | some x => simpa [beq_iff_eq] using hfin x e
        simp only [this, ↓reduceIte, List.map_cons]
      · -- unmarked, declaring: taken
        have e1 : (k :: L).find? (fun k => !m k && declW key (q k)) = some k := by
          simp [hm, hd]
        rw [e1]
        simp only [List.filter_cons, hm, Bool.not_false, ite_true, List.map_cons, pickW, hd, Option.map_some,
          true_and]
        have : (!markO m (some k) k) = false := by simp [markO]
        simp only [this, Bool.false_eq_true, ite_false]
        congr 1
        apply List.filter_congr
        intro x hx
        have hxk : x ≠ k := fun e => hk (e ▸ hx)
        simp [markO, Ne.symm hxk]
    · -- marked: skipped
      have e1 : (k :: L).find? (fun k => !m k && declW key (q k)) = L.find? (fun k => !m k && declW key (q k)) := by
        simp [hm]
      rw [e1]
      have : (!markO m (L.find? (fun k => !m k && declW key (q k))) k) = false := by simp [markO, hm]
      simp only [List.filter_cons, hm, Bool.not_true, Bool.false_eq_true, ite_false, this]
      exact ih

theorem frontW_snoc (p : IDeclaration) : ∀ (ps ds : List IDeclaration),
    frontW (ps ++ [p]) ds = ((frontW ps ds).1 ++ [(pickW (keyOf p) (frontW ps ds).2).1.getD p],
      (pickW (keyOf p) (frontW ps ds).2).2)
  | [], ds => by simp [frontW]
  | p' :: ps, ds => by
    simp only [List.cons_append, frontW, frontW_snoc p ps, List.cons_append]

/-- **The index view is `frontW`.** -/
theorem frontW_idx (q : Nat → IDeclaration) (n : Nat) (p : Nat → IDeclaration) : ∀ j,
    frontW ((List.range j).map p) ((List.range n).map q) =
      ((List.range j).map (frontAt q n p), ((List.range n).filter (fun k => !marksAt q n p j k)).map q)
  | 0 => by simp [frontW, marksAt]; congr 1; exact (List.filter_eq_self.mpr (fun _ _ => rfl)).symm
  | j + 1 => by
    rw [List.range_succ, List.map_append, List.map_append, List.map_singleton, frontW_snoc, frontW_idx q n p j]
    obtain ⟨h1, h2⟩ := pickW_sel (keyOf (p j)) q (marksAt q n p j) (List.range n) List.nodup_range
    simp only [List.map_cons, List.map_nil]
    rw [h1, h2]
    rfl

end ConPanqueque.Prelude
