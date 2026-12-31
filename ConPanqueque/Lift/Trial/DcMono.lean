import ConPanqueque.Lift.Trial.RcSv
import ConLeche.Verify.Frontend.Olean.GroupSame

/-!
# Trial: a block's record looks only at the names that it mentions

**`MnP`**: the names that a block's record mentions have a property.  **`declInd_le`**: a block's record that con-leche builds from some tables is built the same from other ones that know what these know at the names it mentions.
-/

namespace ConPanqueque.Lift.Front
open ConPanqueque.Lift ConPanqueque.Lift.Txt ConPanqueque.Lift.Vals
open ConLeche ConLeche.Frontend

/-- What the one computes, the other does. -/
structure RfE {ε α : Type} (a b : Except ε α) : Prop where
  ok : ∀ x, a = .ok x → b = .ok x

theorem RfE.rfl' {ε α : Type} (a : Except ε α) : RfE a a := ⟨fun _ h => h⟩

theorem RfE.bindV {ε α β : Type} {a b : Except ε α} {f g : α → Except ε β} (h : RfE a b) (h' : ∀ x, a = .ok x → RfE (f x) (g x)) : RfE (a >>= f) (b >>= g) := by
  refine ⟨fun y e => ?_⟩
  cases ha : a with
  | error x => rw [ha] at e; cases e
  | ok x => rw [ha] at e; rw [h.ok x ha]; exact (h' x ha).ok y e

theorem RfE.bind {ε α β : Type} {a b : Except ε α} {f g : α → Except ε β} (h : RfE a b) (h' : ∀ x, RfE (f x) (g x)) : RfE (a >>= f) (b >>= g) := h.bindV fun x _ => h' x

theorem RfE.mapM {ε α β : Type} {f g : α → Except ε β} : ∀ {l : List α}, (∀ x ∈ l, RfE (f x) (g x)) → RfE (l.mapM f) (l.mapM g)
  | [], _ => .rfl' _
  | a :: l, h => by
    rw [List.mapM_cons, List.mapM_cons]
    exact (h a (.head _)).bind fun _ => (RfE.mapM fun x hx => h x (.tail _ hx)).bind fun _ => .rfl' _

theorem RfE.forIn {ε α β : Type} {f g : α → β → Except ε (ForInStep β)} : ∀ {l : List α}, (∀ x ∈ l, ∀ b, RfE (f x b) (g x b)) → ∀ (b : β), RfE (forIn l b f) (forIn l b g)
  | [], _, _ => .rfl' _
  | a :: l, h, b => by
    rw [List.forIn_cons, List.forIn_cons]
    exact (h a (.head _) b).bind fun r => by cases r <;> first | exact .rfl' _ | exact RfE.forIn (fun x hx => h x (.tail _ hx)) _

theorem RfE.ite {ε α : Type} {c : Prop} [Decidable c] {a b a' b' : Except ε α} (h : RfE a a') (h' : RfE b b') : RfE (if c then a else b) (if c then a' else b') := by
  split <;> assumption

/-- The names of a constant's header have the property `P`. -/
def CvP (P : Nat → Prop) (c : CVRec) : Prop := P c.name ∧ ∀ u ∈ c.levelParams, P u

/-- **The names that a block's record mentions have the property `P`.** -/
structure MnP (P : Nat → Prop) (tys : List IndTypeRec) (cts : List IndCtorRec) (rcs : List IndRecRec) : Prop where
  ty : ∀ t ∈ tys, CvP P t.cv ∧ (∀ u ∈ t.all, P u) ∧ ∀ u ∈ t.ctors, P u
  ct : ∀ c ∈ cts, CvP P c.cv ∧ ∀ u, c.induct = some u → P u
  rc : ∀ r ∈ rcs, CvP P r.cv ∧ (∀ u ∈ r.all, P u) ∧ ∀ q ∈ r.rules, P q.ctor

/-- Every name has the empty property. -/
theorem MnP.all (tys : List IndTypeRec) (cts : List IndCtorRec) (rcs : List IndRecRec) : MnP (fun _ => True) tys cts rcs :=
  ⟨fun _ _ => ⟨⟨trivial, fun _ _ => trivial⟩, fun _ _ => trivial, fun _ _ => trivial⟩, fun _ _ => ⟨⟨trivial, fun _ _ => trivial⟩, fun _ _ => trivial⟩, fun _ _ => ⟨⟨trivial, fun _ _ => trivial⟩, fun _ _ => trivial, fun _ _ => trivial⟩⟩

/-- All of them are at least `k`: a test. -/
def mnB (k : Nat) (tys : List IndTypeRec) (cts : List IndCtorRec) (rcs : List IndRecRec) : Bool :=
  let p := fun u : Nat => decide (k ≤ u)
  let v := fun c : CVRec => p c.name && c.levelParams.all p
  (tys.all fun t => v t.cv && (t.all.all p && t.ctors.all p)) && (cts.all fun c => v c.cv && (match c.induct with | some u => p u | none => true)) && rcs.all fun r => v r.cv && (r.all.all p && r.rules.all fun q => p q.ctor)

theorem mnB_ok {k : Nat} {tys : List IndTypeRec} {cts : List IndCtorRec} {rcs : List IndRecRec} (h : mnB k tys cts rcs = true) : MnP (fun u => k ≤ u) tys cts rcs := by
  unfold mnB at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun t ht => h1 t ht, fun c hc => ⟨(h2 c hc).1, fun u hu => ?_⟩, fun r hr => h3 r hr⟩
  have := (h2 c hc).2
  rw [hu] at this
  exact of_decide_eq_true this

section
variable {P : Nat → Prop} {nm nm' : Nat → M Name} {lv lv' : Nat → M Level} {ex ex' : Nat → M Expr} (hn : ∀ i, P i → RfE (nm i) (nm' i)) (he : ∀ i, RfE (ex i) (ex' i))
include hn he

theorem cvOf_le {c : CVRec} (h : CvP P c) : RfE (cvOfF nm lv ex c) (cvOfF nm' lv' ex' c) := by
  unfold cvOfF
  exact (hn _ h.1).bind fun _ => (he _).bind fun _ => (RfE.mapM fun u hu => hn u (h.2 u hu)).bind fun _ => .rfl' _

theorem ruleOf_le {c : RuleRec} (h : P c.ctor) : RfE (ruleOfF nm lv ex c) (ruleOfF nm' lv' ex' c) := by
  unfold ruleOfF
  exact (hn _ h).bind fun _ => (he _).bind fun _ => .rfl' _

variable {a : List IndTypeRec} {b : List IndCtorRec} {c : List IndRecRec}

omit he in
theorem allMis_le (H : MnP P a b c) (l : List Name) : RfE (allMismatchF nm l a c) (allMismatchF nm' l a c) := by
  unfold allMismatchF
  refine .bind (.forIn (fun t ht s => ?_) _) fun s => ?_
  · obtain ⟨h1, h2, -⟩ := H.ty t ht
    exact (RfE.mapM fun u hu => hn u (h2 u hu)).bind fun _ => .ite (.rfl' _) ((hn _ h1.1).bind fun _ => .rfl' _)
  · obtain ⟨s1, s2⟩ := s
    cases s1 with
    | some r => exact .rfl' _
    | none =>
      dsimp only
      refine .bind (.forIn (fun r hr s => ?_) _) fun s => .rfl' _
      obtain ⟨h1, h2, -⟩ := H.rc r hr
      exact (RfE.mapM fun u hu => hn u (h2 u hu)).bind fun _ => .ite (.rfl' _) ((hn _ h1.1).bind fun _ => .rfl' _)

set_option maxHeartbeats 8000000 in
theorem valInd_le (H : MnP P a b c) : RfE (validateIndF nm lv ex a b c) (validateIndF nm' lv' ex' a b c) := by
  have h := allMis_le hn H
  unfold validateIndF
  refine .ite (.rfl' _) ?_
  split
  · exact .rfl' _
  dsimp only
  refine .ite ?_ (.rfl' _)
  refine .bind (.mapM fun t ht => hn _ (H.ty t ht).1.1) fun tyNames => ?_
  refine .bind (h _) fun r => ?_
  cases r with
  | some e => exact .rfl' _
  | none =>
    dsimp only
    refine .bind (.mapM fun t _ => he _) fun tyTypes => ?_
    refine .bind (.mapM fun t ht => .mapM fun u hu => hn u ((H.ty t ht).2.2 u hu)) fun listed => ?_
    refine .bind (.mapM fun c hc => hn _ (H.ct c hc).1.1) fun ctorNames => ?_
    refine .ite (.ite ?_ (.rfl' _)) (.rfl' _)
    refine .bind (.forIn (fun tn _ s => ?_) _) fun s => ?_
    · refine .bind (.forIn (fun n _ s => ?_) _) fun s => ?_
      · generalize (List.foldl (fun (mi : Std.HashMap Name Nat × Nat) n => (mi.1.insert n mi.2, mi.2 + 1)) (∅, 0) ctorNames).1[n]? = k
        cases k with
        | none => exact .rfl' _
        | some k =>
          dsimp only
          have hm : ∀ c, b.toArray[k]? = some c → c ∈ b := fun c h => by
            rw [List.getElem?_toArray] at h; exact List.mem_of_getElem? h
          generalize b.toArray[k]? = c at hm
          cases c with
          | none => exact .rfl' _
          | some c =>
            dsimp only
            have hi := (H.ct c (hm c rfl)).2
            have fin : ∀ {α : Type} (f : Expr → M α), RfE (ex c.cv.type >>= f) (ex' c.cv.type >>= f) := fun f => (he _).bind fun _ => .rfl' _
            generalize c.cidx = ci
            generalize c.induct = iw at hi
            cases ci with
            | none =>
              dsimp only
              cases iw with
              | none => exact fin _
              | some iw => exact (hn _ (hi _ rfl)).bind fun iwn => .ite (fin _) (.rfl' _)
            | some ci =>
              dsimp only
              refine .ite ?_ (.rfl' _)
              cases iw with
              | none => exact fin _
              | some iw => exact (hn _ (hi _ rfl)).bind fun iwn => .ite (fin _) (.rfl' _)
      · exact .rfl' _
    · cases s.1 with
      | some r => exact .rfl' _
      | none =>
        dsimp only
        refine .bind (.forIn (fun r hr s => ?_) _) fun s => .rfl' _
        refine (hn _ (H.rc r ?_).1.1).bind fun rn => .rfl' _
        split at hr
        · cases hr
        · exact hr

theorem indBlk_le (H : MnP P a b c) {b' : List (IndCtorRec × Name)} (hb : ∀ x ∈ b', x.1 ∈ b) (n : Nat) : RfE (indBlockOfF nm lv ex a b' c n) (indBlockOfF nm' lv' ex' a b' c n) := by
  unfold indBlockOfF
  refine .bind (.mapM fun t ht => (cvOf_le hn he (H.ty t ht).1).bind fun _ => .rfl' _) fun _ => .bind (.mapM fun x hx => ?_) fun _ => .bind (.mapM fun r hr => ?_) fun _ => .rfl' _
  · exact (cvOf_le hn he (H.ct _ (hb x hx)).1).bind fun _ => .rfl' _
  · obtain ⟨h1, -, h2⟩ := H.rc r hr
    exact (RfE.mapM fun q hq => ruleOf_le hn he (h2 q hq)).bind fun _ => (cvOf_le hn he h1).bind fun _ => .rfl' _

/-- **A block's record looks at the names that it mentions.** -/
theorem declInd_le (H : MnP P a b c) : RfE (declOfF nm lv ex (.ind a b c)) (declOfF nm' lv' ex' (.ind a b c)) := by
  unfold declOfF
  refine (valInd_le (lv := lv) (lv' := lv') hn he H).bindV fun r hr => ?_
  cases r with
  | inl v => exact .rfl' _
  | inr q =>
    obtain ⟨cs, n⟩ := q
    refine .bind (indBlk_le hn he H (fun x hx => ?_) n) fun _ => .rfl' _
    obtain ⟨-, -, _, _, _, -, -, -, rfl⟩ := Olean.validateIndF_inr hr
    unfold Olean.ctorsListed at hx
    obtain ⟨tn, -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨nn, -, hy⟩ := List.mem_filterMap.1 hy
    unfold Olean.ctorAt at hy
    obtain ⟨k, -, hk⟩ := Option.bind_eq_some_iff.1 hy
    have hk : b.toArray[k]? = some y := hk
    rw [List.getElem?_toArray] at hk
    exact List.mem_of_getElem? hk
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.mnB_ok
#print axioms ConPanqueque.Lift.Front.declInd_le
