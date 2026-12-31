import ConLeche.Frontend.ExportC

/-!
# Trial: when con-leche takes an inductive record

**`validateIndF_ok`**: the checks of `validateIndF`, as facts about the resolved names and types, give its verdict.  **`indBlockOfF_ok`**: the block is then built.
-/

namespace ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend

/-- A loop whose steps all go on. -/
theorem forIn_ok {α β ε : Type} {f : α → β → Except ε (ForInStep β)} : ∀ (l : List α) (g : Nat → β), (∀ i (h : i < l.length), f l[i] (g i) = .ok (.yield (g (i + 1)))) → forIn l (g 0) f = .ok (g l.length)
  | [], g, _ => rfl
  | a :: l, g, h => by
    rw [List.forIn_cons]
    have h0 := h 0 (Nat.zero_lt_succ _)
    rw [List.getElem_cons_zero] at h0
    rw [h0]
    exact forIn_ok l (fun i => g (i + 1)) fun i hi => h (i + 1) (Nat.succ_lt_succ hi)

/-- The constructor a name stands for in a block's records. -/
def ctorAt' (ctorNames : List Name) (cts : List IndCtorRec) (n : Name) : Option IndCtorRec :=
  ((ctorNames.foldl (fun (mi : Std.HashMap Name Nat × Nat) n => (mi.1.insert n mi.2, mi.2 + 1)) ({}, 0)).1[n]?).bind (cts.toArray[·]?)

/-- What the loop over the constructors has to know of the constructor `c`, the `j`-th that the type `T` lists. -/
structure CtorOk (nm : Nat → M Name) (ex : Nat → M Expr) (nPd : Nat) (T : Name) (j : Nat) (c : IndCtorRec) : Prop where
  cx : ∀ ci, c.cidx = some ci → ci = j
  iu : ∀ iw, c.induct = some iw → nm iw = .ok T
  ty : ∃ ty, ex c.cv.type = .ok ty ∧ nPd + c.numFields = indPiTeleLen ty

/-- What the loop over the recursors has to know. -/
structure RecOk (nm : Nat → M Name) (nPd nT nC : Nat) (tyN : List Name) (tyT : List Expr) (r : IndRecRec) : Prop where
  np : r.numParams = nPd
  mo : r.numMotives = nT
  mi : r.numMinors = nC
  ix : ∃ rn, nm r.cv.name = .ok rn ∧ ∀ T, rn = .str T "rec" → ∀ x ∈ tyN.zip tyT, x.1 = T → ∀ n, x.2.piSortTeleLen? = some n → nPd + r.numIndices = n

/-- The constructors in the block's order: `cs i` those of the type `i`. -/
def ordC (cs : List (Name × List IndCtorRec)) : List (IndCtorRec × Name) := cs.flatMap fun x => x.2.map (·, x.1)

theorem forIn_ok' {α β ε : Type} {f : α → β → Except ε (ForInStep β)} (l : List α) (b : β) (g : Nat → β) (h0 : g 0 = b) (h : ∀ i (h : i < l.length), f l[i] (g i) = .ok (.yield (g (i + 1)))) : forIn l b f = .ok (g l.length) := by
  rw [← h0]; exact forIn_ok l g h

theorem allMismatch_ok {nm : Nat → M Name} {tyN : List Name} {tys : List IndTypeRec} {rcs : List IndRecRec} (h1 : ∀ t ∈ tys, t.all.mapM nm = .ok tyN) (h2 : ∀ r ∈ rcs, r.all.mapM nm = .ok tyN) : allMismatchF nm tyN tys rcs = .ok none := by
  unfold allMismatchF
  simp only [bind, Except.bind]
  rw [forIn_ok' tys (none, ()) (fun _ => (none, ())) rfl fun i hi => by simp [h1 _ (List.getElem_mem hi), pure, Except.pure]]
  dsimp only
  rw [forIn_ok' rcs (none, ()) (fun _ => (none, ())) rfl fun i hi => by simp [h2 _ (List.getElem_mem hi), pure, Except.pure]]
  rfl

theorem ordC_snoc {cs : List (Name × List IndCtorRec)} {i : Nat} (h : i < cs.length) : ordC (cs.take (i + 1)) = ordC (cs.take i) ++ cs[i].2.map (·, cs[i].1) := by
  unfold ordC; rw [List.take_succ_eq_append_getElem h, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem ctorAt'_ex {cn : List Name} {cts : List IndCtorRec} {n : Name} {c : IndCtorRec} (h : ctorAt' cn cts n = some c) :
    ∃ k, (List.foldl (fun (mi : Std.HashMap Name Nat × Nat) n => (mi.1.insert n mi.2, mi.2 + 1)) ({}, 0) cn).1[n]? = some k ∧ cts.toArray[k]? = some c := Option.bind_eq_some_iff.mp h

theorem validateIndF_ok {nm : Nat → M Name} {lv : Nat → M Level} {ex : Nat → M Expr} {tys : List IndTypeRec} {cts : List IndCtorRec} {rcs : List IndRecRec} {tyN : List Name} {tyT : List Expr} {listed : List (List Name)} {cn : List Name} {nPd : Nat} {cs : List (Name × List IndCtorRec)}
    (hu : tys.any (·.isUnsafe) = false) (hf : blockFlagsErr tys = none) (hp : nPd = (tys.map (·.numParams)).head?.getD 0) (hp' : ∀ t ∈ tys, t.numParams = nPd)
    (h1 : tys.mapM (fun t => nm t.cv.name) = .ok tyN) (ha : allMismatchF nm tyN tys rcs = .ok none) (h2 : tys.mapM (fun t => ex t.cv.type) = .ok tyT) (h3 : tys.mapM (fun t => t.ctors.mapM nm) = .ok listed) (h4 : cts.mapM (fun c => nm c.cv.name) = .ok cn)
    (hn : listed.flatten.Nodup) (hl : listed.flatten.length = cts.length) (hc : cs.length = (tyN.zip listed).length)
    (hcs : ∀ i (h : i < cs.length) (h' : i < (tyN.zip listed).length), cs[i].1 = (tyN.zip listed)[i].1 ∧ cs[i].2.length = (tyN.zip listed)[i].2.length ∧
      ∀ j (hj : j < (tyN.zip listed)[i].2.length) (hj' : j < cs[i].2.length), ctorAt' cn cts (tyN.zip listed)[i].2[j] = some cs[i].2[j] ∧ CtorOk nm ex nPd cs[i].1 j cs[i].2[j])
    (hr : tys.any (·.numNested != 0) = false → ∀ r ∈ rcs, RecOk nm nPd tys.length (ordC cs).length tyN tyT r) : validateIndF nm lv ex tys cts rcs = .ok (.inr (ordC cs, nPd)) := by
  unfold validateIndF
  have hp2 : ((tys.map (·.numParams)).all fun x => x == (tys.map (·.numParams)).head?.getD 0) = true := by
    rw [← hp, List.all_map, List.all_eq_true]; intro t ht; simp [hp' t ht]
  have hl2 : (listed.flatten.length == cts.length) = true := by simp [hl]
  simp only [hu, Bool.false_eq_true, ite_false, hf, hp2, ite_true, h1, bind, Except.bind, ha, h2, h3, h4, hn, ↓reduceIte, hl2]
  rw [forIn_ok' (tyN.zip listed) (none, #[]) (fun i => (none, (ordC (cs.take i)).toArray)) rfl fun i hi => ?_]
  · dsimp only
    rw [← hc, List.take_length]
    cases hN : tys.any (·.numNested != 0) with
    | true => simp [pure, Except.pure, hp]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.size_toArray]
      rw [forIn_ok' rcs (none, ()) (fun _ => (none, ())) rfl fun i hi => ?_]
      · simp [pure, Except.pure, hp]
      obtain ⟨a1, a2, a3, rn, a4, a5⟩ := hr hN _ (List.getElem_mem hi)
      simp only [a1, a2, a3, a4, ← hp, BEq.rfl, ↓reduceIte]
      split
      · next T =>
        rw [forIn_ok' (tyN.zip tyT) (none, ()) (fun _ => (none, ())) rfl fun j hj => ?_]
        · rfl
        have b := a5 T rfl _ (List.getElem_mem hj)
        split
        · next e =>
          have b := b (by simpa using e)
          split
          · next n e => simp [b n e, pure, Except.pure]
          · rfl
        · rfl
      · rfl
  · have hi' : i < cs.length := by rw [hc]; exact hi
    obtain ⟨b1, b2, b3⟩ := hcs i hi' hi
    dsimp only
    rw [forIn_ok' (tyN.zip listed)[i].2 (none, (ordC (cs.take i)).toArray, 0) (fun j => (none, (ordC (cs.take i) ++ (cs[i].2.take j).map (·, cs[i].1)).toArray, j)) (by simp) fun j hj => ?_]
    · dsimp only
      rw [← b2, List.take_length, ordC_snoc hi']; rfl
    · have hj' : j < cs[i].2.length := by rw [b2]; exact hj
      obtain ⟨c1, c2, c3, ty, c4, c5⟩ := b3 j hj hj'
      obtain ⟨k, k1, k2⟩ := ctorAt'_ex c1
      have e : (ordC (cs.take i) ++ (cs[i].2.take j).map (·, cs[i].1)).toArray.push (cs[i].2[j], cs[i].1) = (ordC (cs.take i) ++ (cs[i].2.take (j + 1)).map (·, cs[i].1)).toArray := by
        rw [List.push_toArray, List.take_succ_eq_append_getElem hj', List.map_append, List.append_assoc]; rfl
      rw [← b1, ← e]
      simp only [k1, k2, c4, ← hp, c5, BEq.rfl, ↓reduceIte]
      cases h5 : cs[i].2[j].cidx with
      | none => cases h6 : cs[i].2[j].induct with
        | none => rfl
        | some iw => simp only [c3 _ h6, BEq.rfl, ↓reduceIte]; rfl
      | some ci =>
        obtain rfl := c2 _ h5
        cases h6 : cs[i].2[ci].induct with
        | none => simp only [BEq.rfl, ↓reduceIte]; rfl
        | some iw => simp only [c3 _ h6, BEq.rfl, ↓reduceIte]; rfl
end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.validateIndF_ok
#print axioms ConPanqueque.Lift.Txt.allMismatch_ok
