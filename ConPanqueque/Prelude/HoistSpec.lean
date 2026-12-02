import ConPanqueque.Prelude.Hoist
import Init.Internal.Order.While

/-! # What con-leche's ground hoist computes

`hoistTargets used ds` (`ConLeche/Frontend/NatOpGround.lean`) walks the pinned operations in order and,
from each one's late ground, pushes the records it reaches through `used` (restricted to records
after the operation) on a stack, recording the operation as their target unless they have one.

`hoistTargets_spec`: the map it returns is a function of the name index and the used sets only —
record `k`'s target is the FIRST operation `i` whose `Reach` (the least set holding `i`'s late
grounds and closed under the edges `k → m` with `m > i`, `m ≠ k`) contains `k` (`tgtOf`).  The
stack order and the per-record dedup do not matter.

`hoistOrder tgt n`: the order `applyHoist` sorts the indices into — for each position `p`, the
records targeting `p` (ascending), then `p` itself unless it moved.  `hoistNatOpGround_eq`: the
hoist is that order's map, at `tgtOf`. -/

namespace ConPanqueque.Prelude

open ConLeche ConLeche.Frontend

/-! ## Reachability and the first target -/

/-- What operation `i`'s closure reaches: its seeds, and the edges out of what it reaches to records
after `i` (other than the record itself). -/
inductive Reach (seed : Nat → Nat → Prop) (edge : Nat → Nat → Prop) (i : Nat) : Nat → Prop
  | seed {j : Nat} : seed i j → Reach seed edge i j
  | step {k m : Nat} : Reach seed edge i k → edge k m → i < m → m ≠ k → Reach seed edge i m

theorem reach_gt {seed : Nat → Nat → Prop} {edge : Nat → Nat → Prop} (hs : ∀ i j, seed i j → i < j) {i k : Nat}
    (h : Reach seed edge i k) : i < k := by
  induction h with
  | seed h => exact hs _ _ h
  | step _ _ hm _ _ => exact hm

theorem reach_iff {seed seed' : Nat → Nat → Prop} {edge edge' : Nat → Nat → Prop} (i : Nat)
    (hs : ∀ j, seed i j ↔ seed' i j) (he : ∀ k m, i < m → (edge k m ↔ edge' k m)) (k : Nat) :
    Reach seed edge i k ↔ Reach seed' edge' i k := by
  constructor
  · intro h
    induction h with
    | seed h => exact .seed ((hs _).mp h)
    | step _ he' hm hne ih => exact .step ih ((he _ _ hm).mp he') hm hne
  · intro h
    induction h with
    | seed h => exact .seed ((hs _).mpr h)
    | step _ he' hm hne ih => exact .step ih ((he _ _ hm).mpr he') hm hne

/-- `reach_iff` when the edges agree only below a bound every seed and edge target respects. -/
theorem reach_iff_lt {seed seed' : Nat → Nat → Prop} {edge edge' : Nat → Nat → Prop} (i n : Nat)
    (hs : ∀ j, seed i j ↔ seed' i j) (hsn : ∀ j, seed i j → j < n)
    (hen : ∀ k m, edge k m → m < n) (hen' : ∀ k m, edge' k m → m < n)
    (he : ∀ k m, i < m → k < n → (edge k m ↔ edge' k m)) (k : Nat) :
    Reach seed edge i k ↔ Reach seed' edge' i k := by
  have b1 : ∀ k, Reach seed edge i k → k < n := fun k h => by
    cases h with
    | seed h => exact hsn _ h
    | step _ h _ _ => exact hen _ _ h
  have b2 : ∀ k, Reach seed' edge' i k → k < n := fun k h => by
    cases h with
    | seed h => exact hsn _ ((hs _).mpr h)
    | step _ h _ _ => exact hen' _ _ h
  constructor
  · intro h
    induction h with
    | seed h => exact .seed ((hs _).mp h)
    | step hk he' hm hne ih => exact .step ih ((he _ _ hm (b1 _ hk)).mp he') hm hne
  · intro h
    induction h with
    | seed h => exact .seed ((hs _).mpr h)
    | step hk he' hm hne ih => exact .step ih ((he _ _ hm (b2 _ hk)).mpr he') hm hne

theorem reach_seed_of {seed : Nat → Nat → Prop} {edge : Nat → Nat → Prop} {i k : Nat}
    (h : Reach seed edge i k) : ∃ j, seed i j := by
  induction h with
  | seed h => exact ⟨_, h⟩
  | step _ _ _ _ ih => exact ih

open Classical in
/-- The first `i < a` whose closure reaches `k`. -/
noncomputable def tgtOf (R : Nat → Nat → Prop) (a k : Nat) : Option Nat :=
  (List.range a).find? (fun i => decide (R i k))

theorem tgtOf_zero (R : Nat → Nat → Prop) (k : Nat) : tgtOf R 0 k = none := by simp [tgtOf]

open Classical in
theorem tgtOf_succ (R : Nat → Nat → Prop) (a k : Nat) :
    tgtOf R (a + 1) k = (tgtOf R a k).or (if R a k then some a else none) := by
  unfold tgtOf
  rw [List.range_succ, List.find?_append]
  simp only [List.find?_cons, List.find?_nil]
  by_cases h : R a k <;> simp [h]

theorem tgtOf_some {R : Nat → Nat → Prop} {a k t : Nat} (h : tgtOf R a k = some t) :
    t < a ∧ R t k ∧ ∀ i, i < t → ¬ R i k := by
  unfold tgtOf at h
  obtain ⟨h1, h2⟩ := List.find?_eq_some_iff_append.mp h
  obtain ⟨as, bs, he, hall⟩ := h2
  have hmem : t ∈ List.range a := by rw [he]; simp
  refine ⟨List.mem_range.mp hmem, by simpa using h1, fun i hi hR => ?_⟩
  have hnd := List.nodup_range (n := a)
  -- `i < t` lies before `t` in the range
  have hia : i ∈ List.range a := List.mem_range.mpr (by have := List.mem_range.mp hmem; omega)
  rw [he] at hia
  rcases List.mem_append.mp hia with hi' | hi'
  · have := hall i hi'; simp [hR] at this
  · rcases List.mem_cons.mp hi' with rfl | hi''
    · omega
    · -- `i` after `t` in an ascending list
      have hs : (List.range a).Pairwise (· < ·) := List.pairwise_lt_range
      rw [he] at hs
      have := (List.pairwise_append.mp hs).2.1
      have := (List.pairwise_cons.mp this).1 i hi''
      omega

theorem tgtOf_none {R : Nat → Nat → Prop} {a k : Nat} (h : tgtOf R a k = none) : ∀ i, i < a → ¬ R i k := by
  intro i hi hR
  unfold tgtOf at h
  have := List.find?_eq_none.mp h i (List.mem_range.mpr hi)
  simp [hR] at this

/-! ## Generic loop lemmas (in `Id`) -/

theorem forIn_range'_inv {β : Type} (f : Nat → β → Id (ForInStep β)) (I : Nat → β → Prop) :
    ∀ (k a : Nat) (b : β), I a b →
      (∀ i b, a ≤ i → i < a + k → I i b → ∃ b', f i b = .yield b' ∧ I (i + 1) b') →
      I (a + k) (forIn (List.range' a k) b f)
  | 0, a, b, h0, _ => by simp only [List.range'_zero, List.forIn_nil, Nat.add_zero]; exact h0
  | k + 1, a, b, h0, hf => by
    rw [List.range'_succ, List.forIn_cons]
    obtain ⟨b', hb, hI⟩ := hf a b (Nat.le_refl _) (by omega) h0
    rw [hb]
    have := forIn_range'_inv f I k (a + 1) b' hI (fun i b h1 h2 h3 => hf i b (by omega) (by omega) h3)
    rw [show a + 1 + k = a + (k + 1) by omega] at this
    exact this

theorem forIn_range'_inv0 {β : Type} (f : Nat → β → Id (ForInStep β)) (I : Nat → β → Prop) (n : Nat) (b : β)
    (h0 : I 0 b) (hf : ∀ i b, i < n → I i b → ∃ b', f i b = .yield b' ∧ I (i + 1) b') :
    I n (forIn (List.range' 0 n) b f) := by
  have := forIn_range'_inv f I n 0 b h0 (fun i b _ h2 h3 => hf i b (by omega) h3)
  rwa [Nat.zero_add] at this

theorem forIn_list_inv {α β : Type} (f : α → β → Id (ForInStep β)) (I : List α → β → Prop) :
    ∀ (l pre : List α) (b : β), I pre b →
      (∀ x ∈ l, ∀ b pre', I pre' b → ∃ b', f x b = .yield b' ∧ I (pre' ++ [x]) b') →
      I (pre ++ l) (forIn l b f)
  | [], pre, b, h0, _ => by simp only [List.forIn_nil, List.append_nil]; exact h0
  | x :: l, pre, b, h0, hf => by
    rw [List.forIn_cons]
    obtain ⟨b', hb, hI⟩ := hf x (List.mem_cons_self ..) b pre h0
    rw [hb]
    have := forIn_list_inv f I l (pre ++ [x]) b' hI (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    rw [List.append_assoc, List.singleton_append] at this
    exact this

theorem forIn_list_inv0 {α β : Type} (f : α → β → Id (ForInStep β)) (I : List α → β → Prop) (l : List α) (b : β)
    (h0 : I [] b) (hf : ∀ x ∈ l, ∀ b pre', I pre' b → ∃ b', f x b = .yield b' ∧ I (pre' ++ [x]) b') :
    I l (forIn l b f) := by
  have := forIn_list_inv f I l [] b h0 hf
  rwa [List.nil_append] at this

/-- A `while` loop in `Id` (`Loop.forIn`), by an invariant and a lexicographic measure. -/
theorem loop_inv {β : Type} (body : Unit → β → Id (ForInStep β)) (I Q : β → Prop) (μ1 μ2 : β → Nat)
    (hb : ∀ b, I b → match body () b with
      | .done b' => Q b'
      | .yield b' => I b' ∧ (μ1 b' < μ1 b ∨ (μ1 b' = μ1 b ∧ μ2 b' < μ2 b))) :
    ∀ b, I b → Q (forIn Lean.Loop.mk b body) := by
  suffices h : ∀ c d b, μ1 b = c → μ2 b = d → I b → Q (forIn Lean.Loop.mk b body) from
    fun b hI => h _ _ b rfl rfl hI
  intro c
  induction c using Nat.strongRecOn with
  | _ c ihc =>
    intro d
    induction d using Nat.strongRecOn with
    | _ d ihd =>
      intro b h1 h2 hI
      have e : (forIn Lean.Loop.mk b body : Id β) = (do
          match ← body () b with
          | .done val => pure val
          | .yield val => forIn Lean.Loop.mk val body) := Lean.Loop.forIn_eq_of_monadTail
      rw [e]
      have hb' := hb b hI
      revert hb'
      cases hbody : body () b with
      | done b' => intro hq; exact hq
      | yield b' =>
        intro ⟨hI', hμ⟩
        show Q (forIn Lean.Loop.mk b' body)
        rcases hμ with hlt | ⟨heq, hlt⟩
        · exact ihc _ (by omega) _ b' rfl rfl hI'
        · exact ihd _ (by omega) b' (by omega) rfl hI'

end ConPanqueque.Prelude

namespace ConPanqueque.Prelude

open ConLeche ConLeche.Frontend

/-! ## The name index is the first declaring record -/

/-- The first record declaring `g`. -/
def firstDecl (ds : Array Declaration) (g : Name) : Option Nat :=
  (List.range ds.size).find? (fun i => decide (g ∈ ds[i]!.names))

theorem nameIdx_inner (ds : Array Declaration) (m : Nat) (g : Name) :
    ∀ (L : List Name) (s : Std.HashMap Name Nat) (base : Option Nat),
      s[g]? = base.or (if g ∈ ds[m]!.names ∧ g ∉ L then none else none) →
      (∀ g', s.contains g' = true ↔ (s[g']?).isSome) → True := fun _ _ _ _ _ => trivial

theorem nameIdx_step (ds : Array Declaration) (m : Nat) (g : Name) :
    ∀ (L : List Name) (s : Std.HashMap Name Nat) (base : Option Nat) (pre : List Name),
      s[g]? = base.or (if g ∈ pre then some m else none) →
      (List.foldl (fun b n => if (!b.contains n) = true then b.insert n m else b) s L)[g]? =
        base.or (if g ∈ pre ++ L then some m else none)
  | [], s, base, pre, h => by simpa using h
  | n :: L, s, base, pre, h => by
    simp only [List.foldl_cons]
    rw [show pre ++ n :: L = pre ++ [n] ++ L by simp]
    refine nameIdx_step ds m g L _ base (pre ++ [n]) ?_
    have hc : s.contains g = (s[g]?).isSome := by rw [Std.HashMap.contains_eq_isSome_getElem?]
    split
    · rename_i hn
      rw [Std.HashMap.getElem?_insert]
      by_cases e : n = g
      · subst e
        have hnone : s[n]? = none := by
          simp only [Bool.not_eq_true', Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_eq_false_iff,
            Option.isNone_iff_eq_none] at hn
          exact hn
        rw [h] at hnone
        simp only [beq_self_eq_true, ite_true]
        cases base with
        | none => simp at hnone ⊢; try simp [hnone] at *
        | some b => simp at hnone
      · simp only [show (n == g) = false from by simpa using e, Bool.false_eq_true, ite_false, h]
        congr 1
        simp [List.mem_append, Ne.symm e]
    · rename_i hn
      simp only [Bool.not_eq_true, Bool.not_eq_false', Std.HashMap.contains_eq_isSome_getElem?] at hn
      rw [h]
      by_cases e : n = g
      · subst e
        rw [h] at hn
        cases base with
        | none => simp at hn ⊢; simp [hn]
        | some b => rfl
      · congr 1; simp [List.mem_append, Ne.symm e]

theorem nameIdx_fold (ds : Array Declaration) (g : Name) : ∀ (k m : Nat) (s : Std.HashMap Name Nat),
    s[g]? = (List.range m).find? (fun i => decide (g ∈ ds[i]!.names)) →
    (List.foldl (fun b a => List.foldl (fun b n => if (!b.contains n) = true then b.insert n a else b) b ds[a]!.names)
      s (List.range' m k))[g]? = (List.range (m + k)).find? (fun i => decide (g ∈ ds[i]!.names))
  | 0, m, s, h => by simpa using h
  | k + 1, m, s, h => by
    rw [List.range'_succ, List.foldl_cons]
    have h1 := nameIdx_step ds m g ds[m]!.names s ((List.range m).find? (fun i => decide (g ∈ ds[i]!.names))) []
      (by simpa using h)
    simp only [List.nil_append] at h1
    have := nameIdx_fold ds g k (m + 1) _ (by
      rw [h1, List.range_succ, List.find?_append]
      simp only [List.find?_cons, List.find?_nil]
      by_cases hg : g ∈ ds[m]!.names <;> simp [hg])
    rwa [show m + 1 + k = m + (k + 1) by omega] at this

theorem nameIdx_eq (ds : Array Declaration) (g : Name) : (nameIdx ds)[g]? = firstDecl ds g := by
  have := nameIdx_fold ds g ds.size 0 ∅ (by simp)
  rw [Nat.zero_add] at this
  exact this

theorem find_range_some {p : Nat → Bool} {a t : Nat} (h : (List.range a).find? p = some t) :
    t < a ∧ p t = true ∧ ∀ i, i < t → p i = false := by
  induction a with
  | zero => simp at h
  | succ a ih =>
    rw [List.range_succ, List.find?_append] at h
    cases e : (List.range a).find? p with
    | some t' =>
      rw [e] at h; simp only [Option.some_or, Option.some.injEq] at h; subst h
      have := ih e; exact ⟨by omega, this.2.1, this.2.2⟩
    | none =>
      rw [e] at h
      simp only [Option.none_or, List.find?_cons, List.find?_nil] at h
      split at h
      · rename_i hp
        simp only [Option.some.injEq] at h; subst h
        refine ⟨by omega, hp, fun i hi => ?_⟩
        have := List.find?_eq_none.mp e i (List.mem_range.mpr hi)
        simpa using this
      · cases h

theorem find_range_of {p : Nat → Bool} {a t : Nat} (ht : t < a) (hp : p t = true) (hb : ∀ i, i < t → p i = false) :
    (List.range a).find? p = some t := by
  induction a with
  | zero => omega
  | succ a ih =>
    rw [List.range_succ, List.find?_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | rfl
    · rw [ih h]; rfl
    · have : (List.range t).find? p = none := List.find?_eq_none.mpr (fun i hi => by
        simp [hb i (List.mem_range.mp hi)])
      rw [this]; simp [hp]

theorem firstDecl_some {ds : Array Declaration} {g : Name} {j : Nat} (h : firstDecl ds g = some j) :
    j < ds.size ∧ g ∈ ds[j]!.names ∧ ∀ i, i < j → g ∉ ds[i]!.names := by
  obtain ⟨h1, h2, h3⟩ := find_range_some h
  exact ⟨h1, by simpa using h2, fun i hi => by simpa using h3 i hi⟩

theorem firstDecl_of {ds : Array Declaration} {g : Name} {j : Nat} (hj : j < ds.size) (hg : g ∈ ds[j]!.names)
    (hb : ∀ i, i < j → g ∉ ds[i]!.names) : firstDecl ds g = some j :=
  find_range_of hj (by simpa using hg) (fun i hi => by simpa using hb i hi)

/-! ## The edges, seeds and targets of the hoist -/

/-- `k` uses a name whose first declaring record is `m`. -/
def EdgeP (used : Declaration → Array Name) (ds : Array Declaration) (k m : Nat) : Prop :=
  ∃ nm ∈ used ds[k]!, firstDecl ds nm = some m

/-- Operation `i`'s ground `g` is first declared at `j`, after `i`. -/
def SeedP (ds : Array Declaration) (i j : Nat) : Prop :=
  ∃ c, isNatOpRecord ds[i]! = some c ∧ ∃ g ∈ natOpDeps c, firstDecl ds g = some j ∧ i < j

abbrev ReachP (used : Declaration → Array Name) (ds : Array Declaration) : Nat → Nat → Prop :=
  Reach (SeedP ds) (EdgeP used ds)

theorem seedP_lt {ds : Array Declaration} : ∀ i j, SeedP ds i j → i < j :=
  fun _ _ ⟨_, _, _, _, _, h⟩ => h

end ConPanqueque.Prelude

namespace ConPanqueque.Prelude

open ConLeche ConLeche.Frontend

theorem toList_pop_back (S : Array Nat) (h : S.size > 0) : S.toList = S.pop.toList ++ [S[S.size - 1]] := by
  rw [Array.toList_pop]
  have hne : S.toList ≠ [] := by
    intro e; have := congrArg List.length e; simp only [Array.length_toList, List.length_nil] at this; omega
  conv => lhs; rw [← List.dropLast_concat_getLast hne]
  congr 2
  rw [List.getLast_eq_getElem]; simp

theorem hm_insert (T : Std.HashMap Nat Nat) (k v a : Nat) : (T.insert k v)[a]? = if k = a then some v else T[a]? := by
  rw [Std.HashMap.getElem?_insert]; simp [beq_iff_eq]

theorem filter_len_lt {p q : Nat → Bool} (hqp : ∀ x, q x = true → p x = true) :
    ∀ (l : List Nat), (∃ x ∈ l, p x = true ∧ q x = false) → (l.filter q).length < (l.filter p).length
  | [], ⟨x, hx, _⟩ => absurd hx (by simp)
  | y :: l, ⟨x, hx, hpx, hqx⟩ => by
    have hle : ∀ l : List Nat, (l.filter q).length ≤ (l.filter p).length := by
      intro l
      induction l with
      | nil => simp
      | cons z l ih =>
        simp only [List.filter_cons]
        cases hq : q z <;> cases hp : p z <;> simp <;> try omega
        exact absurd (hqp z hq) (by simp [hp])
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · rw [hpx, hqx]; simp; exact Nat.lt_succ_of_le (hle l)
    · have ih := filter_len_lt hqp l ⟨x, hx', hpx, hqx⟩
      cases hq : q y <;> cases hp : p y <;> simp <;> try omega
      exact absurd (hqp y hq) (by simp [hp])

/-- One step of the push loop: `k`'s use `n`, pushed when its first record lies after `i` and is not
`top`. -/
def pushStep (ds : Array Declaration) (i top : Nat) (n : Name) (S : Array Nat) : Array Nat :=
  match firstDecl ds n with
  | some m => if (decide (m > i) && m != top) = true then S.push m else S
  | none => S

theorem push_step (ds : Array Declaration) (i top : Nat) (nmx : Name) (S S0 : Array Nat) (pre : List Name)
    (hI : ∀ m, m ∈ S.toList ↔ m ∈ S0.toList ∨ ∃ nm ∈ pre, firstDecl ds nm = some m ∧ i < m ∧ m ≠ top) :
    ∀ m, m ∈ (pushStep ds i top nmx S).toList ↔ m ∈ S0.toList ∨
      ∃ nm ∈ pre ++ [nmx], firstDecl ds nm = some m ∧ i < m ∧ m ≠ top := by
  intro m
  have base : m ∈ S.toList → m ∈ (pushStep ds i top nmx S).toList := by
    intro h; unfold pushStep; split
    · split
      · rw [Array.toList_push]; exact List.mem_append_left _ h
      · exact h
    · exact h
  constructor
  · intro hm
    unfold pushStep at hm
    have fromS : m ∈ S.toList → m ∈ S0.toList ∨
        ∃ nm ∈ pre ++ [nmx], firstDecl ds nm = some m ∧ i < m ∧ m ≠ top := fun h => by
      rcases (hI m).mp h with h | ⟨nm, hnm, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨nm, List.mem_append_left _ hnm, h⟩
    split at hm
    · rename_i m' hm'
      split at hm
      · rename_i hc
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | rfl
        · exact fromS hm
        · have hc' : i < m ∧ m ≠ top := by simpa using hc
          exact Or.inr ⟨nmx, by simp, hm', hc'.1, hc'.2⟩
      · exact fromS hm
    · exact fromS hm
  · intro hm
    rcases hm with h | ⟨nm, hnm, h⟩
    · exact base ((hI m).mpr (Or.inl h))
    · rcases List.mem_append.mp hnm with hnm | hnm
      · exact base ((hI m).mpr (Or.inr ⟨nm, hnm, h⟩))
      · rw [List.mem_singleton] at hnm; subst hnm
        unfold pushStep; rw [h.1]; simp only
        have hc : (decide (m > i) && m != top) = true := by simp [h.2.1, h.2.2]
        simp only [hc, ite_true, Array.toList_push]; simp

theorem push_spec (ds : Array Declaration) (i top : Nat) (f : Name → Array Nat → Id (ForInStep (Array Nat)))
    (hf : ∀ n S, f n S = .yield (pushStep ds i top n S)) (l : List Name) (S0 : Array Nat) :
    ∀ m, m ∈ (forIn l S0 f).toList ↔ m ∈ S0.toList ∨ ∃ nm ∈ l, firstDecl ds nm = some m ∧ i < m ∧ m ≠ top := by
  have := forIn_list_inv f (fun pre S => ∀ m, m ∈ S.toList ↔ m ∈ S0.toList ∨
      ∃ nm ∈ pre, firstDecl ds nm = some m ∧ i < m ∧ m ≠ top) l [] S0 (fun m => by simp)
    (fun x _ S pre hI => ⟨_, hf x S, push_step ds i top x S S0 pre hI⟩)
  simpa using this

/-! ## The target map -/

section Targets

variable (used : Declaration → Array Name) (ds : Array Declaration)

/-- The map during operation `i`: the earlier targets kept, new entries are `i` and reached. -/
structure OpInv (i : Nat) (T : Std.HashMap Nat Nat) : Prop where
  old : ∀ k t, tgtOf (ReachP used ds) i k = some t → T[k]? = some t
  new : ∀ k, tgtOf (ReachP used ds) i k = none → T[k]? = none ∨ (T[k]? = some i ∧ ReachP used ds i k)

/-- The depth-first state: the map, the stack, the grounds processed so far (`pre`). -/
structure DfsInv (i : Nat) (pre : List Name) (T : Std.HashMap Nat Nat) (S : Array Nat) : Prop where
  op : OpInv used ds i T
  closed : ∀ k, T[k]? = some i → ∀ m, EdgeP used ds k m → i < m → m ≠ k → T[m]? ≠ none ∨ m ∈ S.toList
  stack : ∀ m ∈ S.toList, ReachP used ds i m ∧ m < ds.size
  seeds : ∀ g ∈ pre, ∀ j, firstDecl ds g = some j → i < j → T[j]? ≠ none ∨ j ∈ S.toList

variable {used ds}

theorem opInv_val {i : Nat} {T : Std.HashMap Nat Nat} (h : OpInv used ds i T) {k t : Nat} (hk : T[k]? = some t) :
    (t < i ∧ tgtOf (ReachP used ds) i k = some t) ∨ (t = i ∧ tgtOf (ReachP used ds) i k = none) := by
  cases ht : tgtOf (ReachP used ds) i k with
  | some t' =>
    have := h.old k t' ht; rw [hk] at this; cases this
    exact Or.inl ⟨(tgtOf_some ht).1, rfl⟩
  | none =>
    rcases h.new k ht with h' | ⟨h', -⟩
    · rw [hk] at h'; cases h'
    · rw [hk] at h'; cases h'; exact Or.inr ⟨rfl, rfl⟩

theorem tgtOf_isSome_of {R : Nat → Nat → Prop} {a t k : Nat} (ht : t < a) (h : R t k) : tgtOf R a k ≠ none := by
  intro e; exact tgtOf_none e t ht h

/-- An earlier target's closure reaches every record its edges lead to after `i`. -/
theorem opInv_edge {i : Nat} {T : Std.HashMap Nat Nat} (h : OpInv used ds i T) {k t m : Nat} (hk : T[k]? = some t)
    (hti : t < i) (he : EdgeP used ds k m) (hm : i < m) (hne : m ≠ k) : T[m]? ≠ none := by
  rcases opInv_val h hk with ⟨-, hT⟩ | ⟨rfl, -⟩
  · have hR := (tgtOf_some hT).2.1
    have hRm : ReachP used ds t m := .step hR he (by omega) hne
    cases hT' : tgtOf (ReachP used ds) i m with
    | none => exact absurd hT' (tgtOf_isSome_of hti hRm)
    | some t' => rw [h.old m t' hT']; simp
  · omega

/-- The step of the depth-first loop. -/
theorem dfs_pop {i : Nat} {pre : List Name} {T : Std.HashMap Nat Nat} {S : Array Nat} (h : DfsInv used ds i pre T S)
    (hS : S.size > 0) {t : Nat} (ht : T[S[S.size - 1]]? = some t) : DfsInv used ds i pre T S.pop := by
  have e := toList_pop_back S hS
  have hk : T[S[S.size - 1]]? ≠ none := by rw [ht]; simp
  refine ⟨h.op, fun k hk' m he hm hne => ?_, fun m hm => h.stack m (by rw [e]; exact List.mem_append_left _ hm),
    fun g hg j hj hij => ?_⟩
  · rcases h.closed k hk' m he hm hne with h1 | h1
    · exact Or.inl h1
    · rw [e] at h1
      rcases List.mem_append.mp h1 with h1 | h1
      · exact Or.inr h1
      · rw [List.mem_singleton] at h1; subst h1; exact Or.inl hk
  · rcases h.seeds g hg j hj hij with h1 | h1
    · exact Or.inl h1
    · rw [e] at h1
      rcases List.mem_append.mp h1 with h1 | h1
      · exact Or.inr h1
      · rw [List.mem_singleton] at h1; subst h1; exact Or.inl hk

theorem dfs_visit {i : Nat} {pre : List Name} {T : Std.HashMap Nat Nat} {S S' : Array Nat}
    (h : DfsInv used ds i pre T S) (hS : S.size > 0) (hnone : T[S[S.size - 1]]? = none)
    (hS' : ∀ m, m ∈ S'.toList ↔ m ∈ S.pop.toList ∨ ∃ nm ∈ (used ds[S[S.size - 1]]!).toList,
      firstDecl ds nm = some m ∧ i < m ∧ m ≠ S[S.size - 1]) :
    DfsInv used ds i pre (T.insert S[S.size - 1] i) S' := by
  have e := toList_pop_back S hS
  have htop := h.stack (S[S.size - 1]) (by rw [e]; simp)
  have fromS : ∀ m, m ∈ S.toList → m = S[S.size - 1] ∨ m ∈ S'.toList := by
    intro m hm; rw [e] at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact Or.inr ((hS' m).mpr (Or.inl hm))
    · exact Or.inl (List.mem_singleton.mp hm)
  refine ⟨⟨fun k t hk => ?_, fun k hk => ?_⟩, fun k hk m he hm hne => ?_, fun m hm => ?_, fun g hg j hj hij => ?_⟩
  · rw [hm_insert]
    split
    · rename_i e'; subst e'; rw [h.op.old _ t hk] at hnone; cases hnone
    · exact h.op.old k t hk
  · rw [hm_insert]
    split
    · rename_i e'; subst e'; exact Or.inr ⟨rfl, htop.1⟩
    · exact h.op.new k hk
  · rw [hm_insert] at hk ⊢
    by_cases ek : S[S.size - 1] = k
    · subst ek
      by_cases em : S[S.size - 1] = m
      · exact absurd em.symm hne
      · simp only [em, ite_false]
        obtain ⟨nm, hnm, hf⟩ := he
        exact Or.inr ((hS' m).mpr (Or.inr ⟨nm, by simpa using hnm, hf, hm, hne⟩))
    · simp only [ek, ite_false] at hk
      by_cases em : S[S.size - 1] = m
      · simp [em]
      · simp only [em, ite_false]
        rcases h.closed k hk m he hm hne with h1 | h1
        · exact Or.inl h1
        · rcases fromS m h1 with h2 | h2
          · exact absurd h2.symm em
          · exact Or.inr h2
  · rcases (hS' m).mp hm with h1 | ⟨nm, hnm, hf, hlt, hne⟩
    · exact h.stack m (by rw [e]; exact List.mem_append_left _ h1)
    · refine ⟨.step htop.1 ⟨nm, by simpa using hnm, hf⟩ hlt hne, (firstDecl_some hf).1⟩
  · rw [hm_insert]
    rcases h.seeds g hg j hj hij with h1 | h1
    · split
      · simp
      · exact Or.inl h1
    · rcases fromS j h1 with h2 | h2
      · subst h2; simp
      · split
        · simp
        · exact Or.inr h2

/-- The map after operation `i` (all grounds, the stack empty) is the first-target map up to `i + 1`. -/
theorem op_done {i : Nat} {c : Name} (hc : isNatOpRecord ds[i]! = some c) {T : Std.HashMap Nat Nat}
    (h : DfsInv used ds i (natOpDeps c) T #[]) : ∀ k, T[k]? = tgtOf (ReachP used ds) (i + 1) k := by
  intro k
  rw [tgtOf_succ]
  cases ht : tgtOf (ReachP used ds) i k with
  | some t => rw [h.op.old k t ht]; rfl
  | none =>
    -- completeness: what the closure reaches is in the map
    have hc' : ∀ k', ReachP used ds i k' → T[k']? ≠ none := by
      intro k' hR
      induction hR with
      | seed hs =>
        obtain ⟨c', hc'', g, hg, hj, hij⟩ := hs
        rw [hc] at hc''; cases hc''
        rcases h.seeds g hg _ hj hij with h1 | h1
        · exact h1
        · simp at h1
      | @step k₀ m₀ hR he hm hne ih =>
        cases hk : T[k₀]? with
        | none => exact absurd hk ih
        | some t =>
          rcases opInv_val h.op hk with ⟨hti, -⟩ | ⟨rfl, -⟩
          · exact opInv_edge h.op hk hti he hm hne
          · rcases h.closed _ hk _ he hm hne with h1 | h1
            · exact h1
            · simp at h1
    rcases h.op.new k ht with h1 | ⟨h1, hR⟩
    · rw [h1]
      by_cases hR : ReachP used ds i k
      · exact absurd h1 (hc' k hR)
      · simp [hR]
    · rw [h1]; simp [hR]

theorem not_op {i : Nat} (hc : isNatOpRecord ds[i]! = none) (k : Nat) :
    tgtOf (ReachP used ds) (i + 1) k = tgtOf (ReachP used ds) i k := by
  rw [tgtOf_succ]
  have : ¬ ReachP used ds i k := fun hR => by
    obtain ⟨j, c, hc', -⟩ := reach_seed_of hR
    rw [hc] at hc'; cases hc'
  simp [this]

/-- **What `hoistTargets` computes**: each record's first target. -/
theorem hoistTargets_spec (used : Declaration → Array Name) (ds : Array Declaration) :
    ∀ k, (hoistTargets used ds)[k]? = tgtOf (ReachP used ds) ds.size k := by
  unfold hoistTargets
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Id.run_bind, Id.run_pure]
  rw [show [:ds.size].size = ds.size by simp [Std.Legacy.Range.size]]
  rw [forIn_id_yield' (List.range' 0 ds.size 1) (∅ : Std.HashMap Name Nat) _
    (fun (a : Nat) (b : Std.HashMap Name Nat) => List.foldl (fun (b : Std.HashMap Name Nat) (n : Name) =>
      if (!b.contains n) = true then b.insert n a else b) b ds[a]!.names) (fun a b => by
      rw [forIn_id_yield' _ _ _ (fun (n : Name) (b : Std.HashMap Name Nat) => if (!b.contains n) = true then b.insert n a else b)
        (fun n b => by split <;> rfl)]; rfl)]
  rw [show List.foldl (fun b a => List.foldl (fun b n => if (!b.contains n) = true then b.insert n a else b)
    b ds[a]!.names) ∅ (List.range' 0 ds.size 1) = nameIdx ds from rfl]
  simp only [Id.run, nameIdx_eq]
  refine forIn_range'_inv0 (β := Std.HashMap Nat Nat) _ (fun i T => ∀ k, T[k]? = tgtOf (ReachP used ds) i k)
    ds.size ∅ (fun k => by simp [tgtOf_zero]) ?_
  intro i T hi hT
  split
  · rename_i c hc
    refine ⟨_, rfl, ?_⟩
    -- the grounds
    refine op_done hc ?_
    refine forIn_list_inv0 (β := Std.HashMap Nat Nat) _ (fun pre T => DfsInv used ds i pre T #[]) (natOpDeps c)
      T ⟨⟨fun k t h => by rw [hT k, h], fun k h => Or.inl (by rw [hT k, h])⟩,
        fun k hk m he hm hne => absurd hk (by
          intro hk'; rcases opInv_val ⟨fun k t h => by rw [hT k, h], fun k h => Or.inl (by rw [hT k, h])⟩ hk' with
            ⟨h1, -⟩ | ⟨-, h2⟩
          · omega
          · rw [hT k] at hk'; rw [h2] at hk'; cases hk'),
        fun m hm => by simp at hm, fun g hg => by simp at hg⟩ ?_
    intro g _ T pre hI
    split
    · rename_i j hj
      split
      · rename_i hij
        refine ⟨_, rfl, ?_⟩
        -- the depth-first loop from `j`
        refine loop_inv (β := Std.HashMap Nat Nat × Array Nat) _ (fun b => DfsInv used ds i (pre ++ [g]) b.1 b.2)
          (fun b => DfsInv used ds i (pre ++ [g]) b.1 #[])
          (fun b => ((List.range ds.size).filter (fun k => (b.1[k]?).isNone)).length) (fun b => b.2.size) ?_ (T, #[j]) ?_
        · intro ⟨T', S⟩ hI'
          dsimp only
          by_cases hS : S.size > 0
          · simp only [hS, ↓reduceDIte]
            cases ht : T'[S[S.size - 1]]? with
            | some t =>
              dsimp only
              have hti : t ≤ i := by rcases opInv_val hI'.op ht with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
              rw [ite_eq_left_iff.mpr (fun h => absurd hti h)]
              exact ⟨dfs_pop hI' hS ht, Or.inr ⟨rfl, by simp; omega⟩⟩
            | none =>
              dsimp only
              refine ⟨dfs_visit hI' hS ht ?_, Or.inl ?_⟩
              · dsimp only
                rw [← Array.forIn_toList]
                refine push_spec ds i _ _ (fun n S => ?_) _ _
                simp only [pushStep]
                cases firstDecl ds n with
                | none => rfl
                | some m => rw [apply_ite ForInStep.yield]; rfl
              apply filter_len_lt
              · intro x hx; simp only [Option.isNone_iff_eq_none] at hx ⊢
                rw [hm_insert] at hx; split at hx
                · cases hx
                · exact hx
              · refine ⟨S[S.size - 1], List.mem_range.mpr (hI'.stack _ (by rw [toList_pop_back S hS]; simp)).2, ?_, ?_⟩
                · simp [ht]
                · simp
          · simp only [hS, ↓reduceDIte]
            have : S = #[] := by
              apply Array.eq_empty_of_size_eq_zero; omega
            subst this; exact hI'
        · refine ⟨hI.op, fun k hk m he hm hne => ?_, fun m hm => ?_, fun g' hg' j' hj' hij' => ?_⟩
          · rcases hI.closed k hk m he hm hne with h1 | h1
            · exact Or.inl h1
            · simp at h1
          · simp at hm; subst hm
            exact ⟨.seed ⟨c, hc, g, by assumption, hj, hij⟩, (firstDecl_some hj).1⟩
          · rcases List.mem_append.mp hg' with hg' | hg'
            · rcases hI.seeds g' hg' j' hj' hij' with h1 | h1
              · exact Or.inl h1
              · simp at h1
            · rw [List.mem_singleton] at hg'; subst hg'
              rw [hj] at hj'; cases hj'; exact Or.inr (by simp)
      · rename_i hij
        refine ⟨_, rfl, ⟨hI.op, hI.closed, hI.stack, fun g' hg' j' hj' hij' => ?_⟩⟩
        rcases List.mem_append.mp hg' with hg' | hg'
        · exact hI.seeds g' hg' j' hj' hij'
        · rw [List.mem_singleton] at hg'; subst hg'
          rw [hj] at hj'; cases hj'; exact absurd hij' hij
    · rename_i hj
      refine ⟨_, rfl, ⟨hI.op, hI.closed, hI.stack, fun g' hg' j' hj' hij' => ?_⟩⟩
      rcases List.mem_append.mp hg' with hg' | hg'
      · exact hI.seeds g' hg' j' hj' hij'
      · rw [List.mem_singleton] at hg'; subst hg'
        exact absurd hj' (by simp_all)
  · rename_i hc
    refine ⟨_, rfl, fun k => ?_⟩
    rw [not_op (by cases h : isNatOpRecord ds[i]! <;> simp_all) k]; exact hT k

end Targets

/-! ## The order `applyHoist` sorts into -/

/-- A record's sort key: `(t, 0, k)` when it moves to `t`, `(k, 1, k)` when it stays. -/
def hoistKey (tgt : Nat → Option Nat) (k : Nat) : Nat × Nat × Nat :=
  match tgt k with
  | some t => (t, 0, k)
  | none => (k, 1, k)

/-- The strict lexicographic order on keys. -/
def KeyLt (a b : Nat × Nat × Nat) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)))

/-- `applyHoist`'s comparator, at a key function: `a` before or equal to `b`. -/
def cmpOf (key : Nat → Nat × Nat × Nat) (a b : Nat) : Bool :=
  !(decide ((key b).1 < (key a).1) || ((key b).1 == (key a).1 &&
    (decide ((key b).2.1 < (key a).2.1) || ((key b).2.1 == (key a).2.1 && decide ((key b).2.2 < (key a).2.2)))))

theorem cmpOf_iff (key : Nat → Nat × Nat × Nat) (a b : Nat) : cmpOf key a b = true ↔ ¬ KeyLt (key b) (key a) := by
  unfold cmpOf KeyLt
  generalize (key a) = x
  generalize (key b) = y
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨y1, y2, y3⟩ := y
  simp only
  by_cases h1 : y1 < x1 <;> by_cases h2 : y1 = x1 <;> by_cases h3 : y2 < x2 <;> by_cases h4 : y2 = x2 <;>
    by_cases h5 : y3 < x3 <;> simp [h1, h2, h3, h4, h5]

/-- For each position: the records moving to it, then itself unless it moves. -/
def segOf (tgt : Nat → Option Nat) (n p : Nat) : List Nat :=
  (List.range n).filter (fun k => tgt k == some p) ++ (if tgt p = none then [p] else [])

/-- **The hoisted order.** -/
def hoistOrder (tgt : Nat → Option Nat) (n : Nat) : List Nat := (List.range n).flatMap (segOf tgt n)

theorem segOf_key {tgt : Nat → Option Nat} {n p x : Nat} (hx : x ∈ segOf tgt n p) : (hoistKey tgt x).1 = p := by
  unfold segOf at hx
  rcases List.mem_append.mp hx with hx | hx
  · have := (List.mem_filter.mp hx).2
    simp only [beq_iff_eq] at this
    simp [hoistKey, this]
  · split at hx
    · rename_i h; rw [List.mem_singleton] at hx; subst hx; simp [hoistKey, h]
    · simp at hx

theorem hoistOrder_pairwise (tgt : Nat → Option Nat) (n : Nat) :
    (hoistOrder tgt n).Pairwise (fun a b => KeyLt (hoistKey tgt a) (hoistKey tgt b)) := by
  unfold hoistOrder
  rw [List.pairwise_flatMap]
  refine ⟨fun p _ => ?_, ?_⟩
  · unfold segOf
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_filter]
      refine (List.pairwise_lt_range (n := n)).imp ?_
      intro a b hab ha hb
      simp only [beq_iff_eq] at ha hb
      simp [KeyLt, hoistKey, ha, hb, hab]
    · split
      · simp
      · simp
    · intro a ha b hb
      split at hb
      · rename_i h
        rw [List.mem_singleton] at hb; subst hb
        have := (List.mem_filter.mp ha).2
        simp only [beq_iff_eq] at this
        simp [KeyLt, hoistKey, this, h]
      · simp at hb
  · refine (List.pairwise_lt_range (n := n)).imp ?_
    intro p q hpq x hx y hy
    left
    rw [segOf_key hx, segOf_key hy]; exact hpq

theorem keyLt_irrefl (a : Nat × Nat × Nat) : ¬ KeyLt a a := by unfold KeyLt; omega

theorem keyLt_trans {a b c : Nat × Nat × Nat} (h1 : KeyLt a b) (h2 : KeyLt b c) : KeyLt a c := by
  unfold KeyLt at *; omega

theorem keyLt_total (a b : Nat × Nat × Nat) : KeyLt a b ∨ a = b ∨ KeyLt b a := by
  obtain ⟨a1, a2, a3⟩ := a; obtain ⟨b1, b2, b3⟩ := b
  unfold KeyLt; simp only [Prod.mk.injEq]; omega

theorem hoistKey_inj (tgt : Nat → Option Nat) {a b : Nat} (h : hoistKey tgt a = hoistKey tgt b) : a = b := by
  have : (hoistKey tgt a).2.2 = (hoistKey tgt b).2.2 := by rw [h]
  unfold hoistKey at this; split at this <;> split at this <;> exact this

theorem mem_hoistOrder {tgt : Nat → Option Nat} {n : Nat} (ht : ∀ k t, k < n → tgt k = some t → t < n) (x : Nat) :
    x ∈ hoistOrder tgt n ↔ x < n := by
  unfold hoistOrder segOf
  simp only [List.mem_flatMap, List.mem_range, List.mem_append, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨p, hp, h | h⟩
    · exact h.1
    · split at h
      · rw [List.mem_singleton] at h; subst h; exact hp
      · simp at h
  · intro hx
    cases h : tgt x with
    | some t => exact ⟨t, ht x t hx h, Or.inl ⟨hx, rfl⟩⟩
    | none => exact ⟨x, hx, Or.inr (by simp [h])⟩

/-- **`applyHoist`'s sort is the hoisted order.** -/
theorem mergeSort_hoist (tgt : Nat → Option Nat) (n : Nat) (ht : ∀ k t, k < n → tgt k = some t → t < n)
    (le : Nat → Nat → Bool) (key : Nat → Nat × Nat × Nat) (hle : ∀ a b, le a b = cmpOf key a b)
    (hkey : ∀ k, key k = hoistKey tgt k) :
    (List.range n).mergeSort le = hoistOrder tgt n := by
  have hle' : ∀ a b, le a b = true ↔ ¬ KeyLt (hoistKey tgt b) (hoistKey tgt a) := by
    intro a b; rw [hle, cmpOf_iff, hkey, hkey]
  have hp := hoistOrder_pairwise tgt n
  have hnd : (hoistOrder tgt n).Nodup := hp.imp (fun {a b} h e => by subst e; exact keyLt_irrefl _ h)
  apply List.Perm.eq_of_pairwise (le := fun a b => le a b = true)
  · intro a b _ _ h1 h2
    rw [hle'] at h1 h2
    rcases keyLt_total (hoistKey tgt a) (hoistKey tgt b) with h | h | h
    · exact absurd h h2
    · exact hoistKey_inj tgt h
    · exact absurd h h1
  · apply List.pairwise_mergeSort
    · intro a b c h1 h2
      rw [hle'] at h1 h2 ⊢
      intro h3
      rcases keyLt_total (hoistKey tgt a) (hoistKey tgt b) with h | h | h
      · exact h2 (keyLt_trans h3 h)
      · rw [h] at h3; exact h2 h3
      · exact h1 h
    · intro a b
      cases e : le a b
      · simp only [Bool.false_or]
        have := (not_congr (hle' a b)).mp (by simp [e])
        simp only [Classical.not_not] at this
        exact (hle' b a).mpr (fun h => keyLt_irrefl _ (keyLt_trans this h))
      · rfl
  · exact hp.imp (fun {a b} h => (hle' a b).mpr (fun h' => keyLt_irrefl _ (keyLt_trans h h')))
  · refine (List.mergeSort_perm _ _).trans ?_
    rw [List.perm_ext_iff_of_nodup List.nodup_range hnd]
    intro x; rw [mem_hoistOrder ht, List.mem_range]

theorem hoistOrder_none {tgt : Nat → Option Nat} {n : Nat} (h : ∀ k, tgt k = none) : hoistOrder tgt n = List.range n := by
  unfold hoistOrder segOf
  have : ∀ p, (List.range n).filter (fun k => tgt k == some p) ++ (if tgt p = none then [p] else []) = [p] := by
    intro p; simp [h]
  simp only [this, List.flatMap_singleton']

theorem tgtOf_lt {used : Declaration → Array Name} {ds : Array Declaration} {k t : Nat}
    (h : tgtOf (ReachP used ds) ds.size k = some t) : t < ds.size ∧ t < k :=
  ⟨(tgtOf_some h).1, reach_gt seedP_lt (tgtOf_some h).2.1⟩

/-- **The hoist is its order's map.** -/
theorem hoistNatOpGround_eq (used : Declaration → Array Name) (ds : Array Declaration) :
    (hoistNatOpGround used ds).1.toList =
      (hoistOrder (tgtOf (ReachP used ds) ds.size) ds.size).map (fun k => ds[k]!) := by
  have hts := hoistTargets_spec used ds
  unfold hoistNatOpGround
  dsimp only
  split
  · rename_i he
    have hn : ∀ k, tgtOf (ReachP used ds) ds.size k = none := fun k => by
      rw [← hts k]; exact Std.HashMap.getElem?_of_isEmpty he
    rw [hoistOrder_none hn]
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    simp at h1
    rw [getElem!_pos ds i h1]; simp
  · unfold applyHoist
    dsimp only
    congr 1
    refine mergeSort_hoist _ ds.size (fun k t _ h => (tgtOf_lt h).1) _
      (fun k => match (hoistTargets used ds)[k]? with
        | some t => (t, 0, k)
        | none => (k, 1, k)) (fun a b => rfl) (fun k => ?_)
    simp only [hoistKey, hts k]

end ConPanqueque.Prelude
