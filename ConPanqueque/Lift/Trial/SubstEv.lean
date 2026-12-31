import ConPanqueque.NM.L2.SubstCov
import ConPanqueque.NM.L2.RepF

/-!
# Trial: the model's substitution at a large enough fuel

`Go`: `substGo` answers this at every fuel that is large enough; its rules are the cases of the function.  `Gos`: the same for a list, as a
derivation, so that two parts of a list can be done one after the other.  **`Gos.slots`**: the program substitutes only the slots in use of the row
and the first cells of the far list; that is the substitution in all the slots.
-/

namespace ConPanqueque.Lift.Stores
open NM (look)
open NM.L2 (State VRec FRec Memo substGo substGos vdOf mkApp2 internV internF NoTrail ebind_ok fPack)

variable {τ : List (Nat × Nat)} {lm : Nat}

/-- `substGo` at every large fuel. -/
def Go (τ : List (Nat × Nat)) (lm v : Nat) (mm : Memo) (s : State) (r : Nat) (mm' : Memo) (s' : State) : Prop :=
  ∃ K0, ∀ k, K0 ≤ k → substGo τ lm k v mm s = .ok ((r, mm'), s')

inductive Gos (τ : List (Nat × Nat)) (lm : Nat) : List Nat → Memo → State → List Nat → Memo → State → Prop
  | nil {mm s} : Gos τ lm [] mm s [] mm s
  | zero {xs ys mm m1 s s1} (h : Gos τ lm xs mm s ys m1 s1) : Gos τ lm (0 :: xs) mm s (0 :: ys) m1 s1
  | cons {x y xs ys mm m1 m2 s s1 s2} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : Go τ lm x mm s y m1 s1) (h2 : Gos τ lm xs m1 s1 ys m2 s2) :
      Gos τ lm (x :: xs) mm s (y :: ys) m2 s2

theorem Gos.ok {xs ys : List Nat} {mm m1 : Memo} {s s1 : State} (h : Gos τ lm xs mm s ys m1 s1) :
    ∃ K0, ∀ k, K0 ≤ k → substGos τ lm k xs mm s = .ok ((ys, m1), s1) := by
  induction h with
  | nil => exact ⟨0, fun k _ => by cases k <;> rw [substGos]⟩
  | zero _ ih =>
    obtain ⟨K0, h⟩ := ih
    refine ⟨K0 + 1, fun k hk => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [substGos]; dsimp only
    rw [ite_eq_left rfl, h j (by omega)]; rfl
  | cons hx _ h1 _ ih =>
    obtain ⟨K0, h⟩ := ih
    obtain ⟨K1, h1⟩ := h1
    refine ⟨max K0 K1 + 1, fun k hk => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [substGos]; dsimp only
    rw [ite_eq_right hx, h1 j (by omega)]
    show (substGos τ lm j _ _ _ >>= _ : Except _ _) = _
    rw [h j (by omega)]; rfl

theorem Gos.app {xs ys us vs : List Nat} {mm m1 m2 : Memo} {s s1 s2 : State} (h : Gos τ lm xs mm s ys m1 s1) (h' : Gos τ lm us m1 s1 vs m2 s2) :
    Gos τ lm (xs ++ us) mm s (ys ++ vs) m2 s2 := by
  induction h with
  | nil => exact h'
  | zero _ ih => exact .zero (ih h')
  | cons hx hy h1 _ ih => exact .cons hx hy h1 (ih h')

theorem Gos.split {us : List Nat} {m2 : Memo} {s2 : State} : ∀ {xs zs : List Nat} {mm : Memo} {s : State}, Gos τ lm (xs ++ us) mm s zs m2 s2 →
    ∃ ys vs m1 s1, zs = ys ++ vs ∧ ys.length = xs.length ∧ Gos τ lm xs mm s ys m1 s1 ∧ Gos τ lm us m1 s1 vs m2 s2
  | [], zs, mm, s, h => ⟨[], zs, mm, s, rfl, rfl, .nil, h⟩
  | x :: xs, zs, mm, s, h => by
    cases h with
    | zero h =>
      obtain ⟨ys, vs, m1, s1, rfl, h2, h3, h4⟩ := Gos.split (xs := xs) h
      exact ⟨0 :: ys, vs, m1, s1, rfl, congrArg (· + 1) h2, .zero h3, h4⟩
    | cons hx hy h1 h =>
      obtain ⟨ys, vs, m1, s1, rfl, h2, h3, h4⟩ := Gos.split (xs := xs) h
      exact ⟨_ :: ys, vs, m1, s1, rfl, congrArg (· + 1) h2, .cons hx hy h1 h3, h4⟩

/-- Which slots are empty does not change. -/
theorem Gos.pat {xs ys : List Nat} {mm m1 : Memo} {s s1 : State} (h : Gos τ lm xs mm s ys m1 s1) : ys.map (· == 0) = xs.map (· == 0) := by
  induction h with
  | nil => rfl
  | zero _ ih => rw [List.map_cons, List.map_cons, ih]
  | cons hx hy _ _ ih => rw [List.map_cons, List.map_cons, ih, beq_eq_false_iff_ne.mpr hx, beq_eq_false_iff_ne.mpr hy]

theorem Gos.len {xs ys : List Nat} {mm m1 : Memo} {s s1 : State} (h : Gos τ lm xs mm s ys m1 s1) : ys.length = xs.length := by
  have := congrArg List.length h.pat; simpa only [List.length_map] using this

/-- The empty slots may be left out. -/
theorem Gos.unfilter {m1 : Memo} {s1 : State} : ∀ {xs zs : List Nat} {mm : Memo} {s : State}, Gos τ lm (xs.filter (· ≠ 0)) mm s zs m1 s1 →
    ∃ ys, Gos τ lm xs mm s ys m1 s1 ∧ ys.filter (· ≠ 0) = zs
  | [], zs, mm, s, h => by cases h; exact ⟨[], .nil, rfl⟩
  | x :: xs, zs, mm, s, h => by
    by_cases hx : x = 0
    · subst hx
      rw [List.filter_cons_of_neg (by simp)] at h
      obtain ⟨ys, h1, h2⟩ := Gos.unfilter (xs := xs) h
      exact ⟨0 :: ys, .zero h1, by rw [List.filter_cons_of_neg (by simp)]; exact h2⟩
    · rw [List.filter_cons_of_pos (by simpa using hx)] at h
      cases h with
      | zero h => exact absurd rfl hx
      | cons _ hy h1 h =>
        obtain ⟨ys, h3, h2⟩ := Gos.unfilter (xs := xs) h
        exact ⟨_ :: ys, .cons hx hy h1 h3, by rw [List.filter_cons_of_pos (by simpa using hy), h2]⟩

theorem Go.low {v : Nat} {mm : Memo} {s : State} (h : vdOf s v ≤ lm) : Go τ lm v mm s v mm s :=
  ⟨1, fun k hk => by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [substGo]; dsimp only; rw [ite_eq_left h]⟩

/-- Values that are not deep stay. -/
theorem Gos.low {mm : Memo} {s : State} : ∀ {xs : List Nat}, (∀ x ∈ xs, x ≠ 0 → vdOf s x ≤ lm) → Gos τ lm xs mm s xs mm s
  | [], _ => .nil
  | x :: xs, h => by
    have ih := Gos.low (mm := mm) (xs := xs) fun y hy => h y (List.mem_cons_of_mem _ hy)
    by_cases hx : x = 0
    · subst hx; exact .zero ih
    · exact .cons hx hx (.low (h x List.mem_cons_self hx)) ih

/-- **All the slots**: those in use among the first 63, the first `i` of the far list, and the rest, which is not deep. -/
theorem Gos.slots {l zs : List Nat} {i : Nat} {mm m1 : Memo} {s s1 : State} (h : Gos τ lm ((l.take 63).filter (· ≠ 0) ++ (l.drop 63).take i) mm s zs m1 s1)
    (hr : ∀ x ∈ (l.drop 63).drop i, x ≠ 0 → vdOf s1 x ≤ lm) :
    ∃ ys, Gos τ lm l mm s ys m1 s1 ∧ (ys.take 63).filter (· ≠ 0) = zs.take ((l.take 63).filter (· ≠ 0)).length ∧
      ys.drop 63 = zs.drop ((l.take 63).filter (· ≠ 0)).length ++ (l.drop 63).drop i := by
  obtain ⟨as, bs, m2, s2, rfl, h1, h2, h3⟩ := h.split
  obtain ⟨as', h4, h5⟩ := h2.unfilter
  have h6 := h4.app (h3.app (.low hr))
  rw [List.take_append_drop, List.take_append_drop] at h6
  refine ⟨_, h6, ?_⟩
  rw [← h1, List.take_left' rfl, List.drop_left' rfl]
  by_cases q : 63 ≤ l.length
  · have e : as'.length = 63 := by rw [h4.len, List.length_take]; omega
    exact ⟨by rw [List.take_left' e, h5], by rw [List.drop_left' e]⟩
  · have e : l.drop 63 = [] := List.drop_eq_nil_of_le (by omega)
    have e2 : bs = [] := by
      have := h3.len; rw [e, List.take_nil, List.length_nil] at this; exact List.length_eq_zero_iff.mp this
    have e3 : as'.length ≤ 63 := by rw [h4.len, List.length_take]; omega
    rw [e2, e, List.drop_nil, List.append_nil, List.append_nil, List.take_of_length_le e3, List.drop_eq_nil_of_le e3]
    exact ⟨h5, rfl⟩

/-! ### The cases of `substGo` -/

section
variable {v : Nat} {mm : Memo} {s : State} (hd : ¬ vdOf s v ≤ lm)
include hd

theorem Go.var {l ty : Nat} (hr : s.vals[v]? = some (.var l ty)) : Go τ lm v mm s ((look τ l).getD v) mm s :=
  ⟨1, fun k hk => by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [substGo]; dsimp only; rw [ite_eq_right hd]; simp only [hr]⟩

/-- The rows without parts. -/
def isAtomR : VRec → Bool
  | .none | .sort _ | .lit _ _ | .const _ _ => true
  | _ => false

omit hd in
theorem atomR_tag {r : VRec} (h : isAtomR r = true) : ∀ n f, r ≠ .var n f := fun n f e => by subst e; simp [isAtomR] at h

theorem Go.atom {r : VRec} (hr : s.vals[v]? = some r) (ha : isAtomR r = true) : Go τ lm v mm s v mm s :=
  ⟨1, fun k hk => by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [substGo]; dsimp only; rw [ite_eq_right hd]
    cases r <;> first | (simp [isAtomR] at ha; done) | simp only [hr]⟩

/-- The rows with a memo. -/
theorem Go.hit {r : VRec} {m : Nat} (hr : s.vals[v]? = some r) (ha : isAtomR r = false) (hv : ∀ n f, r ≠ .var n f) (hm : NM.assoc v mm = some m) : Go τ lm v mm s m mm s :=
  ⟨1, fun k hk => by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [substGo]; dsimp only; rw [ite_eq_right hd]
    cases r <;> first | (simp [isAtomR] at ha; done) | (exact absurd rfl (hv _ _)) | simp only [hr, hm]⟩

theorem Go.app {h f r : Nat} {as xs : List Nat} {m1 m2 : Memo} {s1 s2 s3 : State} (hr : s.vals[v]? = some (.app h as)) (hm : NM.assoc v mm = none)
    (h1 : Go τ lm h mm s f m1 s1) (h2 : Gos τ lm as m1 s1 xs m2 s2) (h3 : mkApp2 f xs s2 = .ok (r, s3)) : Go τ lm v mm s r ((v, r) :: m2) s3 := by
  obtain ⟨K1, h1⟩ := h1
  obtain ⟨K2, h2⟩ := h2.ok
  refine ⟨max K1 K2 + 1, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [substGo]; dsimp only; rw [ite_eq_right hd]; simp only [hr, hm]
  rw [h1 j (by omega)]
  show (substGos τ lm j _ _ _ >>= _ : Except _ _) = _
  rw [h2 j (by omega)]
  show (mkApp2 _ _ _ >>= _ : Except _ _) = _
  rw [h3]; rfl

theorem Go.proj {sn i x y r : Nat} {m1 : Memo} {s1 s2 : State} (hr : s.vals[v]? = some (.proj sn i x)) (hm : NM.assoc v mm = none)
    (h1 : Go τ lm x mm s y m1 s1) (h3 : internV (.proj sn i y) s1 = .ok (r, s2)) : Go τ lm v mm s r ((v, r) :: m1) s2 := by
  obtain ⟨K1, h1⟩ := h1
  refine ⟨K1 + 1, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [substGo]; dsimp only; rw [ite_eq_right hd]; simp only [hr, hm]
  rw [h1 j (by omega)]
  show (internV _ _ >>= _ : Except _ _) = _
  rw [h3]; rfl

/-- The constructors of the closures. -/
def IsClo (c : Nat → Nat → VRec) : Prop := c = .lam ∨ c = .pi ∨ c = .thunk

theorem Go.clo {c : Nat → Nat → VRec} (hc : IsClo c) {n f f2 r : Nat} {fr : FRec} {xs : List Nat} {m1 : Memo} {s1 s2 s3 : State} (hr : s.vals[v]? = some (c n f))
    (hf : s.frames[f]? = some fr) (hm : NM.assoc v mm = none) (h1 : Gos τ lm fr.slots mm s xs m1 s1) (h2 : internF ⟨fr.inst, xs⟩ s1 = .ok (f2, s2))
    (h3 : internV (c n f2) s2 = .ok (r, s3)) : Go τ lm v mm s r ((v, r) :: m1) s3 := by
  obtain ⟨K1, h1⟩ := h1.ok
  refine ⟨K1 + 1, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [substGo]; dsimp only; rw [ite_eq_right hd]
  rcases hc with rfl | rfl | rfl <;>
  · simp only [hr, hm, hf]
    rw [h1 j (by omega)]
    show (internF _ _ >>= _ : Except _ _) = _
    rw [h2]
    show (internV _ _ >>= _ : Except _ _) = _
    rw [h3]; rfl
end

/-! ### The packed frame -/

theorem maskLow_pat : ∀ {l ys : List Nat}, ys.map (· == 0) = l.map (· == 0) → NM.L2.maskLow ys = NM.L2.maskLow l
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: l, y :: ys, h => by
    rw [List.map_cons, List.map_cons] at h
    obtain ⟨h1, h2⟩ := List.cons.inj h
    rw [NM.L2.maskLow, NM.L2.maskLow, maskLow_pat h2]
    have e : (y = 0) ↔ (x = 0) := by
      constructor <;> intro q <;> subst q <;> simpa using h1
    simp only [e]

/-- The mask word of the substituted frame. -/
theorem fPack_pat {l ys : List Nat} (h : ys.map (· == 0) = l.map (· == 0)) : (fPack ys).word = (fPack l).word := by
  have e1 : NM.L2.maskLow (ys.take 63) = NM.L2.maskLow (l.take 63) := maskLow_pat (by rw [List.map_take, List.map_take, h])
  have e2 : (ys.drop 63).isEmpty = (l.drop 63).isEmpty := by
    have := congrArg List.length h
    rw [List.length_map, List.length_map] at this
    rw [Bool.eq_iff_iff, List.isEmpty_iff_length_eq_zero, List.isEmpty_iff_length_eq_zero, List.length_drop, List.length_drop, this]
  unfold fPack NM.L2.FPk.word
  dsimp only
  rw [e1, e2]

theorem noTrail_pat {l l' : List Nat} (h : l'.map (· == 0) = l.map (· == 0)) (h1 : NoTrail l) : NoTrail l' := by
  intro h2
  refine h1 ?_
  have e := congrArg List.getLast? h
  rw [List.getLast?_map, List.getLast?_map, h2] at e
  cases q : l.getLast? with
  | none => rw [q] at e; exact nomatch e
  | some a => rw [q] at e; simp only [Option.map_some, Option.some.injEq, beq_self_eq_true] at e; rw [beq_iff_eq.mp e.symm]

end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.Gos.slots
#print axioms ConPanqueque.Lift.Stores.Go.clo
