import ConPanqueque.Prelude.HoistSpec

/-! # The codes the hoist pass keeps, against the first targets

Record `k`'s code `Tv k`: `0` unreached, `2t+1` reached from operation `t` and not yet expanded, `2t+2` reached
and expanded.  Over abstract seeds and edges (`R := Reach seed edge`):

* `GI i Tv`: after the records below `i`, every code is the first target below `i` (`codeOf`);
* `CI i Tv`: during operation `i`, the earlier targets kept and the new codes reached from `i`;
* `ClosedX`: an expanded record's edges lead to reached records (but for an exception);
* `ci_exit`: when every seed of `i` is reached, every expanded record closed and none pending, the codes are
  `GI (i + 1)`. -/

namespace ConPanqueque.Prelude

variable (seed : Nat → Nat → Prop) (edge : Nat → Nat → Prop) (ℓ : Nat)

/-- A first target's code. -/
def codeOf : Option Nat → Nat
  | none => 0
  | some t => 2 * t + 2

/-- After the records below `i`. -/
def GI (i : Nat) (Tv : Nat → Nat) : Prop := ∀ k, k < ℓ → Tv k = codeOf (tgtOf (Reach seed edge) i k)

/-- During operation `i`. -/
structure CI (i : Nat) (Tv : Nat → Nat) : Prop where
  old : ∀ k, k < ℓ → ∀ t, tgtOf (Reach seed edge) i k = some t → Tv k = 2 * t + 2
  new : ∀ k, k < ℓ → tgtOf (Reach seed edge) i k = none →
    Tv k = 0 ∨ ((Tv k = 2 * i + 1 ∨ Tv k = 2 * i + 2) ∧ Reach seed edge i k)

/-- Expanded records are closed, but for `X`. -/
def ClosedX (i : Nat) (Tv : Nat → Nat) (X : Nat → Nat → Prop) : Prop :=
  ∀ k, k < ℓ → Tv k = 2 * i + 2 → ∀ m, m < ℓ → edge k m → i < m → m ≠ k → X k m ∨ Tv m ≠ 0

variable {seed edge ℓ}

theorem ci_of_gi {i : Nat} {Tv : Nat → Nat} (h : GI seed edge ℓ i Tv) : CI seed edge ℓ i Tv :=
  ⟨fun k hk t ht => by rw [h k hk, ht]; rfl, fun k hk ht => Or.inl (by rw [h k hk, ht]; rfl)⟩

theorem gi_closed {i : Nat} {Tv : Nat → Nat} (h : GI seed edge ℓ i Tv) (X : Nat → Nat → Prop) :
    ClosedX edge ℓ i Tv X := by
  intro k hk hT
  rw [h k hk] at hT
  cases ht : tgtOf (Reach seed edge) i k with
  | none => rw [ht] at hT; simp [codeOf] at hT
  | some t =>
    rw [ht] at hT; simp only [codeOf] at hT
    have := (tgtOf_some ht).1; omega

theorem gi_nopend {i : Nat} {Tv : Nat → Nat} (h : GI seed edge ℓ i Tv) : ∀ k, k < ℓ → Tv k ≠ 2 * i + 1 := by
  intro k hk hT
  rw [h k hk] at hT
  cases ht : tgtOf (Reach seed edge) i k with
  | none => rw [ht] at hT; simp [codeOf] at hT
  | some t => rw [ht] at hT; simp only [codeOf] at hT; omega

theorem ci_val {i : Nat} {Tv : Nat → Nat} (h : CI seed edge ℓ i Tv) {k : Nat} (hk : k < ℓ) (h0 : Tv k ≠ 0) :
    (∃ t, t < i ∧ tgtOf (Reach seed edge) i k = some t ∧ Tv k = 2 * t + 2) ∨
      (tgtOf (Reach seed edge) i k = none ∧ (Tv k = 2 * i + 1 ∨ Tv k = 2 * i + 2) ∧ Reach seed edge i k) := by
  cases ht : tgtOf (Reach seed edge) i k with
  | some t => exact Or.inl ⟨t, (tgtOf_some ht).1, rfl, h.old k hk t ht⟩
  | none =>
    rcases h.new k hk ht with h1 | h1
    · exact absurd h1 h0
    · exact Or.inr ⟨rfl, h1⟩

/-- The codes stay below `2ℓ`. -/
def CodeLe (ℓ : Nat) (Tv : Nat → Nat) : Prop := ∀ k, k < ℓ → Tv k ≤ 2 * ℓ

theorem codeLe_gi {i : Nat} {Tv : Nat → Nat} (hi : i ≤ ℓ) (h : GI seed edge ℓ i Tv) : CodeLe ℓ Tv := by
  intro k hk
  rw [h k hk]
  cases ht : tgtOf (Reach seed edge) i k with
  | none => simp [codeOf]
  | some t => have := (tgtOf_some ht).1; simp only [codeOf]; omega

/-- Writing a code. -/
def upd (Tv : Nat → Nat) (k v : Nat) : Nat → Nat := fun j => if j = k then v else Tv j

/-- Marking an unreached record reached from `i`. -/
theorem ci_mark {i : Nat} {Tv : Nat → Nat} (h : CI seed edge ℓ i Tv) {j : Nat} (hj : j < ℓ) (h0 : Tv j = 0)
    (hR : Reach seed edge i j) : CI seed edge ℓ i (upd Tv j (2 * i + 1)) := by
  refine ⟨fun k hk t ht => ?_, fun k hk ht => ?_⟩
  · simp only [upd]
    split
    · rename_i e; subst e; rw [h.old k hk t ht] at h0; omega
    · exact h.old k hk t ht
  · simp only [upd]
    split
    · rename_i e; subst e; exact Or.inr ⟨Or.inl rfl, hR⟩
    · exact h.new k hk ht

theorem closed_mark {i : Nat} {Tv : Nat → Nat} {X : Nat → Nat → Prop} (h : ClosedX edge ℓ i Tv X) {j : Nat}
    (h0 : Tv j = 0) : ClosedX edge ℓ i (upd Tv j (2 * i + 1)) X := by
  intro k hk hT m hm he him hne
  simp only [upd] at hT ⊢
  by_cases ek : k = j
  · subst ek; simp at hT; try omega
  · simp only [ek, ite_false] at hT
    rcases h k hk hT m hm he him hne with h1 | h1
    · exact Or.inl h1
    · right; split <;> omega

/-- Marking a pending record expanded. -/
theorem ci_done {i : Nat} {Tv : Nat → Nat} (h : CI seed edge ℓ i Tv) {k : Nat} (hk : k < ℓ) (hp : Tv k = 2 * i + 1) :
    CI seed edge ℓ i (upd Tv k (2 * i + 2)) := by
  refine ⟨fun k' hk' t ht => ?_, fun k' hk' ht => ?_⟩
  · simp only [upd]
    split
    · rename_i e; subst e; rw [h.old k' hk' t ht] at hp; omega
    · exact h.old k' hk' t ht
  · simp only [upd]
    split
    · rename_i e; subst e
      rcases h.new k' hk' ht with h1 | ⟨-, hR⟩
      · omega
      · exact Or.inr ⟨Or.inr rfl, hR⟩
    · exact h.new k' hk' ht

theorem closed_done {i : Nat} {Tv : Nat → Nat} (h : ClosedX edge ℓ i Tv (fun _ _ => False)) {k : Nat}
    (hp : Tv k = 2 * i + 1) :
    ClosedX edge ℓ i (upd Tv k (2 * i + 2)) (fun k' m => k' = k ∧ i + 1 ≤ m) := by
  intro k' hk' hT m hm he him hne
  simp only [upd] at hT ⊢
  by_cases ek : k' = k
  · exact Or.inl ⟨ek, by omega⟩
  · simp only [ek, ite_false] at hT
    rcases h k' hk' hT m hm he him hne with h1 | h1
    · exact h1.elim
    · right; split <;> omega

/-- **The end of an operation.** -/
theorem ci_exit {i : Nat} {Tv : Nat → Nat} (h : CI seed edge ℓ i Tv) (hc : ClosedX edge ℓ i Tv (fun _ _ => False))
    (hs : ∀ j, seed i j → j < ℓ ∧ Tv j ≠ 0) (hp : ∀ k, k < ℓ → Tv k ≠ 2 * i + 1)
    (hen : ∀ k m, edge k m → m < ℓ) : GI seed edge ℓ (i + 1) Tv := by
  intro k hk
  rw [tgtOf_succ]
  cases ht : tgtOf (Reach seed edge) i k with
  | some t => rw [h.old k hk t ht]; rfl
  | none =>
    have hreach : ∀ k', Reach seed edge i k' → k' < ℓ ∧ Tv k' ≠ 0 := by
      intro k' hR
      induction hR with
      | seed hsd => exact hs _ hsd
      | @step k₀ m₀ hR he hm hne ih =>
        have hm0 : m₀ < ℓ := hen _ _ he
        refine ⟨hm0, ?_⟩
        rcases ci_val h ih.1 ih.2 with ⟨t, hti, hT, -⟩ | ⟨-, hT, -⟩
        · -- an earlier target's closure reaches `m₀`
          have hRt : Reach seed edge t m₀ := .step (tgtOf_some hT).2.1 he (by omega) hne
          intro hz
          cases hT' : tgtOf (Reach seed edge) i m₀ with
          | none => exact tgtOf_none hT' t hti hRt
          | some t' => rw [h.old m₀ hm0 t' hT'] at hz; omega
        · rcases hT with hT | hT
          · exact absurd hT (hp k₀ ih.1)
          · rcases hc k₀ ih.1 hT m₀ hm0 he hm hne with h1 | h1
            · exact h1.elim
            · exact h1
    rcases h.new k hk ht with h1 | ⟨h1, hR⟩
    · by_cases hR : Reach seed edge i k
      · exact absurd h1 (hreach k hR).2
      · simp [hR, h1, codeOf]
    · rcases h1 with h1 | h1
      · exact absurd h1 (hp k hk)
      · simp [hR, h1, codeOf]

/-- A record with no seed leaves the codes as they are. -/
theorem gi_noseed {i : Nat} {Tv : Nat → Nat} (h : GI seed edge ℓ i Tv) (hs : ∀ j, ¬ seed i j) :
    GI seed edge ℓ (i + 1) Tv := by
  intro k hk
  rw [h k hk, tgtOf_succ]
  have : ¬ Reach seed edge i k := fun hR => by
    obtain ⟨j, hj⟩ := reach_seed_of hR; exact hs j hj
  simp [this]

end ConPanqueque.Prelude
