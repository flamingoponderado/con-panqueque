/-!
# Trial: the normal forms of levels

A normal form is a list of terms.  A term is an atom (`n + 1` for the parameter named `n`, or 0 for a constant), an offset and a guard, a sorted list of atoms; it is
worth `atom + offset` where the whole guard is non-zero, and 0 elsewhere.  A dropped term keeps its place, with the atom `D`.
The functions here are those of the program (`nf_subset`, `nf_add`, `nf_evalmin`, `nf_leq`, the loops of `lv_nf`), on lists.

* **`den_add`**: adding a term takes the maximum.
* **`leqN_iff`**: `leqN a b` holds iff `a` is at most `b` under every assignment.
-/

namespace ConPanqueque.Lift.Nf

scoped notation "D" => 4294967295

structure Tm where
  a : Nat
  k : Nat
  g : List Nat
deriving DecidableEq

def Holds (ψ : Nat → Nat) (g : List Nat) : Prop := ∀ z ∈ g, ψ z ≠ 0
instance (ψ : Nat → Nat) (g : List Nat) : Decidable (Holds ψ g) := inferInstanceAs (Decidable (∀ z ∈ g, ψ z ≠ 0))

def atm (ψ : Nat → Nat) (a : Nat) : Nat := if a = 0 then 0 else ψ a
def val (ψ : Nat → Nat) (t : Tm) : Nat := if t.a = D then 0 else if Holds ψ t.g then atm ψ t.a + t.k else 0
def den (ψ : Nat → Nat) : List Tm → Nat
  | [] => 0
  | t :: l => max (val ψ t) (den ψ l)

abbrev Srt (l : List Nat) : Prop := l.Pairwise (· < ·)

theorem den_le {ψ : Nat → Nat} {n : Nat} : ∀ {l : List Tm}, den ψ l ≤ n ↔ ∀ t ∈ l, val ψ t ≤ n
  | [] => by simp [den]
  | t :: l => by simp only [den, List.mem_cons, forall_eq_or_imp, Nat.max_le, den_le (l := l)]

theorem val_le_den {ψ : Nat → Nat} {l : List Tm} {t : Tm} (h : t ∈ l) : val ψ t ≤ den ψ l := den_le.mp (Nat.le_refl _) t h

theorem den_append (ψ : Nat → Nat) : ∀ l l' : List Tm, den ψ (l ++ l') = max (den ψ l) (den ψ l')
  | [], l' => by simp [den]
  | t :: l, l' => by simp only [List.cons_append, den, den_append ψ l l', Nat.max_assoc]

/-! ### `nf_subset` -/

def sub : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: a, y :: b => if x = y then sub a b else if y < x then sub (x :: a) b else false
termination_by a b => a.length + b.length

theorem sub_iff : ∀ {a b : List Nat}, Srt a → Srt b → (sub a b = true ↔ ∀ z ∈ a, z ∈ b)
  | [], b, _, _ => by simp [sub]
  | x :: a, [], _, _ => by
    rw [sub]
    exact ⟨(fun q => nomatch q), fun q => absurd (q x List.mem_cons_self) List.not_mem_nil⟩
  | x :: a, y :: b, ha, hb => by
    have ha' := List.pairwise_cons.mp ha
    have hb' := List.pairwise_cons.mp hb
    rw [sub]
    by_cases h : x = y
    · subst h
      rw [ite_eq_left rfl, sub_iff ha'.2 hb'.2]
      constructor
      · intro q z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (q z hz)
      · intro q z hz
        rcases List.mem_cons.mp (q z (List.mem_cons_of_mem _ hz)) with rfl | h
        · exact absurd (ha'.1 _ hz) (Nat.lt_irrefl _)
        · exact h
    · rw [ite_eq_right h]
      by_cases h2 : y < x
      · rw [ite_eq_left h2, sub_iff ha hb'.2]
        constructor
        · exact fun q z hz => List.mem_cons_of_mem _ (q z hz)
        · intro q z hz
          rcases List.mem_cons.mp (q z hz) with rfl | h
          · rcases List.mem_cons.mp hz with rfl | hz
            · exact absurd rfl h
            · exact absurd (Nat.lt_trans h2 (ha'.1 _ hz)) (Nat.lt_irrefl _)
          · exact h
      · rw [ite_eq_right h2]
        constructor
        · exact fun q => nomatch q
        · intro q
          rcases List.mem_cons.mp (q x List.mem_cons_self) with rfl | h3
          · exact absurd rfl h
          · exact absurd (hb'.1 _ h3) (by omega)
termination_by a b => a.length + b.length

/-! ### `nf_add` -/

/-- The scan of `nf_add`: the terms, some of them dropped, and whether an old term covers the new one. -/
def scan (n : Tm) : List Tm → List Tm × Bool
  | [] => ([], false)
  | t :: l =>
    if t.a = D then (t :: (scan n l).1, (scan n l).2)
    else if n.k ≤ t.k ∧ (t.a = n.a ∨ n.a = 0) ∧ sub t.g n.g = true then (t :: l, true)
    else if t.k ≤ n.k ∧ (t.a = n.a ∨ t.a = 0) ∧ sub n.g t.g = true then (⟨D, t.k, t.g⟩ :: (scan n l).1, (scan n l).2)
    else (t :: (scan n l).1, (scan n l).2)

def add (n : Tm) (l : List Tm) : List Tm :=
  if n.a = 0 ∧ n.k = 0 then l else if (scan n l).2 then (scan n l).1 else (scan n l).1 ++ [n]

/-- What the terms of a stored normal form satisfy. -/
structure Ok (B : Nat) (t : Tm) : Prop where
  srt : Srt t.g
  g : ∀ z ∈ t.g, 0 < z ∧ z < 2 ^ 29
  a : t.a = D ∨ t.a < 2 ^ 29
  k : t.k ≤ B
  nz : t.a ≠ 0 ∨ t.k ≠ 0

theorem Ok.mono {B B' : Nat} {t : Tm} (h : Ok B t) (hb : B ≤ B') : Ok B' t := ⟨h.srt, h.g, h.a, Nat.le_trans h.k hb, h.nz⟩

theorem Holds.sub {ψ : Nat → Nat} {g g' : List Nat} (h : Holds ψ g') (hs : ∀ z ∈ g, z ∈ g') : Holds ψ g := fun z hz => h z (hs z hz)

/-- `t` is at least `n` everywhere. -/
theorem val_cover {ψ : Nat → Nat} {t n : Tm} (ht : t.a ≠ D) (hk : n.k ≤ t.k) (ha : t.a = n.a ∨ n.a = 0) (hg : ∀ z ∈ t.g, z ∈ n.g) : val ψ n ≤ val ψ t := by
  unfold val
  rw [ite_eq_right ht]
  split
  · exact Nat.zero_le _
  · split
    · rename_i h
      rw [ite_eq_left (h.sub hg)]
      rcases ha with e | e
      · rw [e]; omega
      · rw [e]; simp only [atm, ↓reduceIte]; omega
    · exact Nat.zero_le _

theorem scan_den {ψ : Nat → Nat} {n : Tm} (hn : n.a ≠ D) (hs : Srt n.g) : ∀ {l : List Tm}, (∀ t ∈ l, Srt t.g) →
    (scan n l).1.length = l.length ∧ max (den ψ (scan n l).1) (val ψ n) = max (den ψ l) (val ψ n) ∧ ((scan n l).2 = true → val ψ n ≤ den ψ (scan n l).1)
  | [], _ => ⟨rfl, rfl, fun h => nomatch h⟩
  | t :: l, hl => by
    obtain ⟨i1, i2, i3⟩ := scan_den (ψ := ψ) hn hs (l := l) fun t h => hl t (List.mem_cons_of_mem _ h)
    have ht := hl t List.mem_cons_self
    rw [scan]
    split
    · refine ⟨by simp [i1], ?_, fun h => ?_⟩
      · simp only [den]; omega
      · have := i3 h; simp only [den]; omega
    rename_i hd
    split
    · rename_i h
      refine ⟨rfl, rfl, fun _ => ?_⟩
      have := val_cover (ψ := ψ) hd h.1 h.2.1 ((sub_iff ht hs).mp h.2.2)
      simp only [den]; omega
    split
    · rename_i h
      have h3 := val_cover (ψ := ψ) (t := n) (n := t) hn h.1 (h.2.1.imp Eq.symm id) ((sub_iff hs ht).mp h.2.2)
      have h4 : val ψ ⟨D, t.k, t.g⟩ = 0 := by simp [val]
      refine ⟨by simp [i1], ?_, fun h => ?_⟩
      · simp only [den, h4]; omega
      · have := i3 h; simp only [den]; omega
    · refine ⟨by simp [i1], ?_, fun h => ?_⟩
      · simp only [den]; omega
      · have := i3 h; simp only [den]; omega

theorem scan_ok {B : Nat} {n : Tm} : ∀ {l : List Tm}, (∀ t ∈ l, Ok B t) → ∀ t ∈ (scan n l).1, Ok B t
  | [], _ => fun _ h => nomatch h
  | t :: l, hl => by
    have i := scan_ok (n := n) (l := l) fun t h => hl t (List.mem_cons_of_mem _ h)
    have ht := hl t List.mem_cons_self
    rw [scan]
    split
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ht
      · exact i x hx
    split
    · exact hl
    split
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨ht.srt, ht.g, .inl rfl, ht.k, .inl (by show D ≠ 0; decide)⟩
      · exact i x hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ht
      · exact i x hx

/-- A term that may be added. -/
structure New (B : Nat) (n : Tm) : Prop where
  srt : Srt n.g
  g : ∀ z ∈ n.g, 0 < z ∧ z < 2 ^ 29
  a : n.a < 2 ^ 29
  k : n.k ≤ B

theorem add_ok {B : Nat} {n : Tm} (hn : New B n) {l : List Tm} (hl : ∀ t ∈ l, Ok B t) : ∀ t ∈ add n l, Ok B t := by
  unfold add
  split
  · exact hl
  rename_i h
  split
  · exact scan_ok hl
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact scan_ok hl t ht
    · obtain rfl := List.mem_singleton.mp ht
      exact ⟨hn.srt, hn.g, .inr hn.a, hn.k, by omega⟩

/-- **Adding a term takes the maximum.** -/
theorem den_add {B : Nat} (ψ : Nat → Nat) {n : Tm} (hn : New B n) {l : List Tm} (hl : ∀ t ∈ l, Ok B t) : den ψ (add n l) = max (den ψ l) (val ψ n) := by
  have hD : n.a ≠ D := by have := hn.a; omega
  obtain ⟨-, h2, h3⟩ := scan_den (ψ := ψ) hD hn.srt (l := l) fun t h => (hl t h).srt
  unfold add
  split
  · rename_i h
    have : val ψ n = 0 := by
      unfold val atm; rw [ite_eq_right hD]; split
      · rw [ite_eq_left h.1, h.2]
      · rfl
    omega
  split
  · rename_i h; have := h3 h; omega
  · rw [den_append]; simp only [den]; omega

/-! ### `nf_evalmin`, `nf_leq` -/

/-- The value of `b` where the parameters of `g` are 1 and the others 0. -/
def evm (g : List Nat) : List Tm → Nat → Nat
  | [], best => best
  | t :: l, best =>
    if t.a = D then evm g l best
    else if sub t.g g = true then evm g l (max best (t.k + if t.a ≠ 0 ∧ t.a ∈ g then 1 else 0))
    else evm g l best

def ind (g : List Nat) (z : Nat) : Nat := if z ∈ g then 1 else 0

theorem holds_ind {g g' : List Nat} : Holds (ind g) g' ↔ ∀ z ∈ g', z ∈ g := by
  unfold Holds ind
  constructor
  · intro h z hz
    have := h z hz
    by_cases q : z ∈ g
    · exact q
    · simp [q] at this
  · intro h z hz; simp [h z hz]

theorem evm_eq {g : List Nat} (hg : Srt g) : ∀ {l : List Tm} {best : Nat}, (∀ t ∈ l, Srt t.g) → evm g l best = max best (den (ind g) l)
  | [], best, _ => by simp [evm, den]
  | t :: l, best, hl => by
    have i := fun b => evm_eq hg (l := l) (best := b) fun t h => hl t (List.mem_cons_of_mem _ h)
    have hs := sub_iff (hl t List.mem_cons_self) hg
    rw [evm, den, val]
    split
    · rw [i]; omega
    split
    · rename_i h
      rw [i, ite_eq_left (holds_ind.mpr (hs.mp h))]
      have : atm (ind g) t.a = if t.a ≠ 0 ∧ t.a ∈ g then 1 else 0 := by
        unfold atm ind
        by_cases h0 : t.a = 0 <;> simp [h0]
      rw [this]; omega
    · rename_i h
      rw [i, ite_eq_right fun q => h (hs.mpr (holds_ind.mp q))]; omega

/-- A term of `b` with the atom of `t`, at least its offset, and a guard within that of `t` and the atom. -/
def fnd (t : Tm) (b : List Tm) : Bool := b.any fun u => decide (u.a = t.a) && decide (t.k ≤ u.k) && u.g.all fun z => decide (z = t.a) || decide (z ∈ t.g)

def leqT (b : List Tm) (t : Tm) : Bool :=
  decide (t.a = D) || ((decide (t.a = 0) || fnd t b) && (decide (t.a ≠ 0 ∧ t.a ∈ t.g) || decide (t.k = 0) || decide (t.k ≤ evm t.g b 0)))

def leqN (a b : List Tm) : Bool := a.all (leqT b)

theorem fnd_iff {t : Tm} {b : List Tm} : fnd t b = true ↔ ∃ u ∈ b, u.a = t.a ∧ t.k ≤ u.k ∧ ∀ z ∈ u.g, z = t.a ∨ z ∈ t.g := by
  simp [fnd, and_assoc]

theorem val_mono {ψ ψ' : Nat → Nat} (h : ∀ z, ψ z ≤ ψ' z) (t : Tm) : val ψ t ≤ val ψ' t := by
  unfold val
  split
  · exact Nat.le_refl _
  split
  · rename_i q
    rw [ite_eq_left (show Holds ψ' t.g from fun z hz => by have := q z hz; have := h z; omega)]
    unfold atm; split
    · omega
    · have := h t.a; omega
  · exact Nat.zero_le _

theorem den_mono {ψ ψ' : Nat → Nat} (h : ∀ z, ψ z ≤ ψ' z) (l : List Tm) : den ψ l ≤ den ψ' l :=
  den_le.mpr fun t ht => Nat.le_trans (val_mono h t) (val_le_den ht)

theorem leqT_sound {b : List Tm} {t : Tm} (hb : ∀ u ∈ b, Srt u.g) (ht : Srt t.g) (h : leqT b t = true) (ψ : Nat → Nat) : val ψ t ≤ den ψ b := by
  by_cases hD : t.a = D
  · simp [val, hD]
  by_cases hg : Holds ψ t.g
  rotate_left
  · simp [val, hg]
  simp only [leqT, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hD, false_or] at h
  obtain ⟨h1, h2⟩ := h
  have e : val ψ t = atm ψ t.a + t.k := by unfold val; rw [ite_eq_right hD, ite_eq_left hg]
  rw [e]
  by_cases h0 : atm ψ t.a = 0
  · -- the constant part
    rw [h0, Nat.zero_add]
    rcases h2 with (⟨h3, h4⟩ | h3) | h3
    · exact absurd h0 (by unfold atm; rw [ite_eq_right h3]; exact hg _ h4)
    · omega
    · rw [evm_eq ht hb, Nat.zero_max] at h3
      refine Nat.le_trans h3 (den_mono (fun z => ?_) b)
      unfold ind; split
      · rename_i q; have := hg z q; omega
      · exact Nat.zero_le _
  · have ha : t.a ≠ 0 := fun q => h0 (by unfold atm; rw [ite_eq_left q])
    have h0' : ψ t.a ≠ 0 := by unfold atm at h0; rwa [ite_eq_right ha] at h0
    obtain ⟨u, hu, a1, a2, a3⟩ := fnd_iff.mp (h1.resolve_left ha)
    refine Nat.le_trans ?_ (val_le_den hu)
    unfold val
    rw [ite_eq_right (by rw [a1]; exact hD), ite_eq_left (show Holds ψ u.g from fun z hz => ?_), a1]
    · omega
    · rcases a3 z hz with rfl | q
      · exact h0'
      · exact hg z q

/-- A bound of the offsets. -/
def top : List Tm → Nat
  | [] => 0
  | t :: l => max t.k (top l)
theorem le_top : ∀ {l : List Tm} {t : Tm}, t ∈ l → t.k ≤ top l
  | x :: l, t, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_top h) (Nat.le_max_right _ _)

theorem leqT_complete {b : List Tm} {t : Tm} (hb : ∀ u ∈ b, Srt u.g) (ht : Srt t.g) (h : ∀ ψ, val ψ t ≤ den ψ b) : leqT b t = true := by
  by_cases hD : t.a = D
  · simp [leqT, hD]
  simp only [leqT, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hD, false_or]
  constructor
  · by_cases h0 : t.a = 0
    · exact .inl h0
    refine .inr (fnd_iff.mpr ?_)
    -- the atom above every offset of `b`
    let ψ : Nat → Nat := fun z => if z = t.a then top b + 2 else ind t.g z
    have hp : ψ t.a = top b + 2 := by simp [ψ]
    have hq : ∀ z, z ≠ t.a → ψ z ≤ 1 := fun z hz => by simp only [ψ, hz, ↓reduceIte, ind]; split <;> omega
    have hv : val ψ t = top b + 2 + t.k := by
      unfold val; rw [ite_eq_right hD, ite_eq_left ?_, atm, ite_eq_right h0, hp]
      intro z hz
      simp only [ψ, ind, hz, ↓reduceIte]
      split <;> omega
    refine Classical.byContradiction fun hc => ?_
    have : den ψ b ≤ top b + 1 + t.k := den_le.mpr fun u hu => by
      have hk := le_top hu
      unfold val
      split
      · omega
      split
      · rename_i q1 q2
        by_cases e : u.a = t.a
        · rw [e, atm, ite_eq_right h0, hp]
          have hk2 : ¬ t.k ≤ u.k := fun hk2 => hc ⟨u, hu, e, hk2, fun z hz => by
            by_cases ez : z = t.a
            · exact .inl ez
            · refine .inr ?_
              have := q2 z hz
              simp only [ψ, ez, ↓reduceIte, ind] at this
              by_cases m : z ∈ t.g
              · exact m
              · simp [m] at this⟩
          omega
        · have : atm ψ u.a ≤ 1 := by
            unfold atm; split
            · omega
            · exact hq _ e
          omega
      · omega
    have := h ψ; omega
  · by_cases h1 : t.a ≠ 0 ∧ t.a ∈ t.g
    · exact .inl (.inl h1)
    refine .inr ?_
    rw [evm_eq ht hb, Nat.zero_max]
    refine Nat.le_trans ?_ (h (ind t.g))
    unfold val; rw [ite_eq_right hD, ite_eq_left (holds_ind.mpr fun _ h => h)]; omega

/-- **The comparison decides.** -/
theorem leqN_iff {a b : List Tm} (ha : ∀ t ∈ a, Srt t.g) (hb : ∀ u ∈ b, Srt u.g) : leqN a b = true ↔ ∀ ψ, den ψ a ≤ den ψ b := by
  simp only [leqN, List.all_eq_true]
  constructor
  · exact fun h ψ => den_le.mpr fun t ht => leqT_sound hb (ha t ht) (h t ht) ψ
  · exact fun h t ht => leqT_complete hb (ha t ht) fun ψ => Nat.le_trans (val_le_den ht) (h ψ)

/-! ### The normal form of a level -/

/-- All live terms of `na`, one offset higher, added to `l`: the loop for a successor. -/
def shl (na l : List Tm) : List Tm := na.foldl (fun acc t => if t.a = D then acc else add ⟨t.a, t.k + 1, t.g⟩ acc) l
/-- All live terms of `na` added to `l`. -/
def joinL (na l : List Tm) : List Tm := na.foldl (fun acc t => if t.a = D then acc else add t acc) l

theorem fold_spec {B B' : Nat} {f : Tm → Tm} (hf : ∀ t, Ok B t → t.a ≠ D → New B' (f t)) (ψ : Nat → Nat) :
    ∀ {na l : List Tm}, (∀ t ∈ na, Ok B t) → (∀ t ∈ l, Ok B' t) →
    (∀ t ∈ na.foldl (fun acc t => if t.a = D then acc else add (f t) acc) l, Ok B' t) ∧
      ∀ m, den ψ (na.foldl (fun acc t => if t.a = D then acc else add (f t) acc) l) ≤ m ↔ den ψ l ≤ m ∧ ∀ t ∈ na, t.a ≠ D → val ψ (f t) ≤ m
  | [], l, _, hl => ⟨hl, fun m => ⟨fun h => ⟨h, fun _ h => nomatch h⟩, fun h => h.1⟩⟩
  | t :: na, l, hna, hl => by
    have ht := hna t List.mem_cons_self
    have hr := fun x hx => hna x (List.mem_cons_of_mem _ hx)
    simp only [List.foldl_cons]
    by_cases hD : t.a = D
    · rw [ite_eq_left hD]
      obtain ⟨i1, i2⟩ := fold_spec hf ψ hr hl
      refine ⟨i1, fun m => (i2 m).trans ?_⟩
      simp only [List.mem_cons, forall_eq_or_imp, hD, ne_eq, not_true_eq_false, false_implies, true_and]
    · rw [ite_eq_right hD]
      obtain ⟨i1, i2⟩ := fold_spec hf ψ hr (add_ok (hf t ht hD) hl)
      refine ⟨i1, fun m => (i2 m).trans ?_⟩
      rw [den_add ψ (hf t ht hD) hl]
      simp only [List.mem_cons, forall_eq_or_imp, hD, ne_eq, not_false_eq_true, true_implies, Nat.max_le, and_assoc]

theorem eq_of_le {a b : Nat} (h : ∀ m, a ≤ m ↔ b ≤ m) : a = b := Nat.le_antisymm ((h b).mpr (Nat.le_refl _)) ((h a).mp (Nat.le_refl _))

theorem den_live {ψ : Nat → Nat} {l : List Tm} {m : Nat} : den ψ l ≤ m ↔ ∀ t ∈ l, t.a ≠ D → val ψ t ≤ m :=
  den_le.trans ⟨fun h t ht _ => h t ht, fun h t ht => by
    by_cases q : t.a = D
    · simp [val, q]
    · exact h t ht q⟩

theorem Ok.new {B : Nat} {t : Tm} (h : Ok B t) (hD : t.a ≠ D) : New B t := ⟨h.srt, h.g, h.a.resolve_left hD, h.k⟩

theorem joinL_spec {B : Nat} (ψ : Nat → Nat) {na l : List Tm} (hna : ∀ t ∈ na, Ok B t) (hl : ∀ t ∈ l, Ok B t) :
    (∀ t ∈ joinL na l, Ok B t) ∧ den ψ (joinL na l) = max (den ψ l) (den ψ na) := by
  obtain ⟨h1, h2⟩ := fold_spec (B := B) (B' := B) (f := id) (fun t h hD => h.new hD) ψ hna hl
  exact ⟨h1, eq_of_le fun m => (h2 m).trans (by rw [Nat.max_le, den_live (l := na)]; rfl)⟩

theorem shl_spec {B : Nat} (ψ : Nat → Nat) {na : List Tm} (hna : ∀ t ∈ na, Ok B t) :
    (∀ t ∈ shl na (add ⟨0, 1, []⟩ []), Ok (B + 1) t) ∧ den ψ (shl na (add ⟨0, 1, []⟩ [])) = den ψ na + 1 := by
  have h0 : New (B + 1) ⟨0, 1, []⟩ := ⟨List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil, by decide, by show 1 ≤ B + 1; omega⟩
  have hl : ∀ t ∈ add ⟨0, 1, []⟩ [], Ok (B + 1) t := add_ok h0 fun _ h => absurd h List.not_mem_nil
  obtain ⟨h1, h2⟩ := fold_spec (B := B) (B' := B + 1) (f := fun t => ⟨t.a, t.k + 1, t.g⟩)
    (fun t h hD => ⟨h.srt, h.g, h.a.resolve_left hD, Nat.succ_le_succ h.k⟩) ψ hna hl
  refine ⟨h1, eq_of_le fun m => (h2 m).trans ?_⟩
  have e : den ψ (add ⟨0, 1, []⟩ []) = 1 := by
    rw [den_add ψ h0 fun _ h => absurd h List.not_mem_nil]; simp [den, val, Holds, atm]
  rw [e]
  constructor
  · rintro ⟨q0, q⟩
    have : den ψ na ≤ m - 1 := den_live.mpr fun t ht hD => by
      have := q t ht hD
      unfold val at this ⊢
      rw [ite_eq_right hD] at this ⊢
      dsimp only at this
      split at this
      · rename_i g; rw [ite_eq_left g]; omega
      · rename_i g; rw [ite_eq_right g]; omega
    omega
  · intro q
    refine ⟨by omega, fun t ht hD => ?_⟩
    have := val_le_den (ψ := ψ) ht
    unfold val at this ⊢
    rw [ite_eq_right hD] at this ⊢
    dsimp only
    split at this
    · rename_i g; rw [ite_eq_left g]; omega
    · rename_i g; rw [ite_eq_right g]; omega

/-! ### The guard of a term of an `imax` -/

def hd (l : List Nat) : Nat := l.headD D
def adv (m : Nat) (l : List Nat) : List Nat := if hd l = m then l.tail else l

/-- The merge of the three guards, without `drop`. -/
def mg (drop : Nat) : Nat → List Nat → List Nat → List Nat → List Nat
  | 0, _, _, _ => []
  | n + 1, x, y, z =>
    let m := min (min (hd x) (hd y)) (hd z)
    if m = D then [] else if m = drop then mg drop n (adv m x) (adv m y) (adv m z) else m :: mg drop n (adv m x) (adv m y) (adv m z)

/-- A guard: sorted, and every element below the end mark. -/
structure Gd (l : List Nat) : Prop where
  srt : Srt l
  lt : ∀ z ∈ l, z < D

theorem hd_le {l : List Nat} (h : Gd l) : ∀ z ∈ l, hd l ≤ z := by
  intro z hz
  cases l with
  | nil => exact absurd hz List.not_mem_nil
  | cons x l =>
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Nat.le_refl _
    · exact Nat.le_of_lt ((List.pairwise_cons.mp h.srt).1 z hz)

theorem adv_spec {l : List Nat} (h : Gd l) {m : Nat} (hm : m ≤ hd l) (hD : m ≠ D) : Gd (adv m l) ∧ (∀ z, z ∈ l ↔ (z ∈ adv m l ∨ (z = m ∧ hd l = m))) ∧
    (∀ z ∈ adv m l, m < z) ∧ (adv m l).length + (if hd l = m then 1 else 0) = l.length := by
  unfold adv
  cases l with
  | nil =>
    have : hd [] ≠ m := fun e => hD e.symm
    simp only [this, ↓reduceIte]
    exact ⟨h, fun z => ⟨fun q => .inl q, fun q => q.resolve_right fun q => q.2⟩, fun _ q => absurd q List.not_mem_nil, rfl⟩
  | cons x l =>
    have hp := List.pairwise_cons.mp h.srt
    have e0 : hd (x :: l) = x := rfl
    rw [e0] at hm ⊢
    by_cases e : x = m
    · subst e
      simp only [↓reduceIte, List.tail_cons]
      exact ⟨⟨hp.2, fun z hz => h.lt z (List.mem_cons_of_mem _ hz)⟩, fun z => by simp [or_comm], hp.1, rfl⟩
    · simp only [e, ↓reduceIte]
      refine ⟨h, fun z => by simp, fun z hz => ?_, rfl⟩
      have := hd_le h z hz
      rw [e0] at this; omega

theorem mg_spec (drop : Nat) : ∀ {n : Nat} {x y z : List Nat}, Gd x → Gd y → Gd z → x.length + y.length + z.length ≤ n →
    Gd (mg drop n x y z) ∧ ∀ w, w ∈ mg drop n x y z ↔ (w ∈ x ∨ w ∈ y ∨ w ∈ z) ∧ w ≠ drop
  | 0, x, y, z, _, _, _, hn => by
    obtain rfl := List.length_eq_zero_iff.mp (show x.length = 0 by omega)
    obtain rfl := List.length_eq_zero_iff.mp (show y.length = 0 by omega)
    obtain rfl := List.length_eq_zero_iff.mp (show z.length = 0 by omega)
    exact ⟨⟨List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil⟩, fun w => by simp [mg]⟩
  | n + 1, x, y, z, hx, hy, hz, hn => by
    rw [mg]
    generalize hm : min (min (hd x) (hd y)) (hd z) = m
    have m1 : m ≤ hd x := by omega
    have m2 : m ≤ hd y := by omega
    have m3 : m ≤ hd z := by omega
    dsimp only
    by_cases hD : m = D
    · rw [ite_eq_left hD]
      have none : ∀ {l : List Nat}, Gd l → m ≤ hd l → ∀ w, w ∉ l := fun h q w hw => by
        have := hd_le h w hw; have := h.lt w hw; omega
      exact ⟨⟨List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil⟩, fun w => by simp [none hx m1 w, none hy m2 w, none hz m3 w]⟩
    rw [ite_eq_right hD]
    obtain ⟨a1, a2, a3, a4⟩ := adv_spec hx m1 hD
    obtain ⟨b1, b2, b3, b4⟩ := adv_spec hy m2 hD
    obtain ⟨c1, c2, c3, c4⟩ := adv_spec hz m3 hD
    have some : hd x = m ∨ hd y = m ∨ hd z = m := by omega
    obtain ⟨i1, i2⟩ := mg_spec drop (n := n) a1 b1 c1 (by
      rcases some with e | e | e
      · rw [ite_eq_left e] at a4; omega
      · rw [ite_eq_left e] at b4; omega
      · rw [ite_eq_left e] at c4; omega)
    have key : ∀ w, (w ∈ x ∨ w ∈ y ∨ w ∈ z) ↔ (w = m ∨ w ∈ adv m x ∨ w ∈ adv m y ∨ w ∈ adv m z) := fun w => by
      rw [a2 w, b2 w, c2 w]
      constructor
      · rintro ((h | h) | (h | h) | (h | h)) <;> simp [h]
      · rintro (h | h | h | h)
        · rcases some with e | e | e <;> simp [h, e]
        · simp [h]
        · simp [h]
        · simp [h]
    have mD : m < D := by
      have : ∀ {l : List Nat}, Gd l → hd l ≤ D := fun {l} h => by
        cases l with
        | nil => exact Nat.le_refl _
        | cons a l => exact Nat.le_of_lt (h.lt a List.mem_cons_self)
      have := this hx; omega
    by_cases hp : m = drop
    · rw [ite_eq_left hp]
      refine ⟨i1, fun w => (i2 w).trans ?_⟩
      rw [key]
      constructor
      · exact fun h => ⟨.inr h.1, h.2⟩
      · rintro ⟨h | h, h2⟩
        · exact absurd (h.trans hp) h2
        · exact ⟨h, h2⟩
    · rw [ite_eq_right hp]
      refine ⟨⟨List.pairwise_cons.mpr ⟨fun w hw => ?_, i1.srt⟩, fun w hw => ?_⟩, fun w => ?_⟩
      · rcases ((i2 w).mp hw).1 with h | h | h
        · exact a3 w h
        · exact b3 w h
        · exact c3 w h
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact mD
        · exact i1.lt w hw
      · rw [List.mem_cons, i2, key]
        constructor
        · rintro (rfl | h)
          · exact ⟨.inl rfl, hp⟩
          · exact ⟨.inr h.1, h.2⟩
        · rintro ⟨h | h, h2⟩
          · exact .inl h
          · exact .inr ⟨h, h2⟩

/-! ### `imax` -/

/-- The parameter that has to be non-zero besides the guard of `u`, if its offset is 0. -/
def exu (u : Tm) : List Nat := if u.a ≠ 0 ∧ u.k = 0 then [u.a] else []
/-- The term `t` where the term `u` is non-zero. -/
def gt (u t : Tm) : Tm := ⟨t.a, t.k, mg (if t.k = 0 then t.a else 0) (t.g.length + u.g.length + 1) t.g u.g (exu u)⟩
def imi (u : Tm) (na l : List Tm) : List Tm := na.foldl (fun acc t => if t.a = D then acc else add (gt u t) acc) l
def imL (nb na l : List Tm) : List Tm := nb.foldl (fun acc u => if u.a = D then acc else imi u na acc) l

theorem Ok.gd {B : Nat} {t : Tm} (h : Ok B t) : Gd t.g := ⟨h.srt, fun z hz => by have := (h.g z hz).2; omega⟩

theorem exu_gd {B : Nat} {u : Tm} (h : Ok B u) (hD : u.a ≠ D) : Gd (exu u) ∧ (∀ z ∈ exu u, 0 < z ∧ z < 2 ^ 29) ∧ (exu u).length ≤ 1 := by
  have ha := h.a.resolve_left hD
  unfold exu
  split
  · rename_i q
    refine ⟨⟨List.pairwise_singleton _ _, fun z hz => ?_⟩, fun z hz => ?_, Nat.le_refl _⟩ <;> obtain rfl := List.mem_singleton.mp hz <;> omega
  · exact ⟨⟨List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil⟩, fun _ h => absurd h List.not_mem_nil, Nat.zero_le _⟩

theorem gt_mem {B : Nat} {u t : Tm} (hu : Ok B u) (ht : Ok B t) (hD : u.a ≠ D) :
    Gd (gt u t).g ∧ ∀ w, w ∈ (gt u t).g ↔ (w ∈ t.g ∨ w ∈ u.g ∨ w ∈ exu u) ∧ w ≠ if t.k = 0 then t.a else 0 :=
  mg_spec _ ht.gd hu.gd (exu_gd hu hD).1 (by have := (exu_gd hu hD).2.2; omega)

theorem gt_new {B : Nat} {u t : Tm} (hu : Ok B u) (ht : Ok B t) (hD : u.a ≠ D) (hD' : t.a ≠ D) : New B (gt u t) :=
  ⟨(gt_mem hu ht hD).1.srt, fun z hz => by
    rcases (((gt_mem hu ht hD).2 z).mp hz).1 with h | h | h
    · exact ht.g z h
    · exact hu.g z h
    · exact (exu_gd hu hD).2.1 z h, ht.a.resolve_left hD', ht.k⟩

theorem val_zero {B : Nat} {ψ : Nat → Nat} {u : Tm} (hu : Ok B u) (hD : u.a ≠ D) : val ψ u ≠ 0 ↔ Holds ψ u.g ∧ Holds ψ (exu u) := by
  unfold val exu
  rw [ite_eq_right hD]
  by_cases hg : Holds ψ u.g
  · rw [ite_eq_left hg]
    simp only [hg, true_and]
    by_cases h0 : u.a = 0
    · have := hu.nz.resolve_left (fun q => q h0)
      simp [h0, atm, Holds, this]
    · by_cases hk : u.k = 0
      · simp [h0, hk, atm, Holds]
      · simp only [h0, hk, atm, Holds]
        exact ⟨fun _ z hz => absurd hz (by simp), fun _ => by simp only [↓reduceIte]; omega⟩
  · simp [hg]

theorem val_gt {B : Nat} {ψ : Nat → Nat} {u t : Tm} (hu : Ok B u) (ht : Ok B t) (hD : u.a ≠ D) (hD' : t.a ≠ D) :
    val ψ (gt u t) = if val ψ u = 0 then 0 else val ψ t := by
  have hm := (gt_mem hu ht hD).2
  have h0 := val_zero (ψ := ψ) hu hD
  have hmem : ∀ z, (z ∈ t.g ∨ z ∈ u.g ∨ z ∈ exu u) → 0 < z := fun z h => by
    rcases h with h | h | h
    · exact (ht.g z h).1
    · exact (hu.g z h).1
    · exact ((exu_gd hu hD).2.1 z h).1
  have e1 : val ψ (gt u t) = if Holds ψ (gt u t).g then atm ψ t.a + t.k else 0 := by
    unfold val; rw [ite_eq_right (show (gt u t).a ≠ D from hD')]; rfl
  have e2 : val ψ t = if Holds ψ t.g then atm ψ t.a + t.k else 0 := by unfold val; rw [ite_eq_right hD']
  rw [e1, e2]
  by_cases hz : atm ψ t.a + t.k = 0
  · rw [hz]; simp
  -- the atom of `t` is non-zero if its offset is 0, so leaving it out changes nothing
  have hh : Holds ψ (gt u t).g ↔ Holds ψ t.g ∧ Holds ψ u.g ∧ Holds ψ (exu u) := by
    constructor
    · intro h
      have all : ∀ z, (z ∈ t.g ∨ z ∈ u.g ∨ z ∈ exu u) → ψ z ≠ 0 := fun z hz' => by
        by_cases q : z = if t.k = 0 then t.a else 0
        · have p0 := hmem z hz'
          by_cases hk : t.k = 0
          · rw [ite_eq_left hk] at q
            subst q
            rw [hk, atm, ite_eq_right (by omega)] at hz
            exact hz
          · rw [ite_eq_right hk] at q; omega
        · exact h z ((hm z).mpr ⟨hz', q⟩)
      exact ⟨fun z q => all z (.inl q), fun z q => all z (.inr (.inl q)), fun z q => all z (.inr (.inr q))⟩
    · rintro ⟨h1, h2, h3⟩ z hz'
      rcases ((hm z).mp hz').1 with h | h | h
      · exact h1 z h
      · exact h2 z h
      · exact h3 z h
  by_cases h : Holds ψ u.g ∧ Holds ψ (exu u)
  · rw [ite_eq_right (h0.mpr h)]
    simp only [hh, h, and_true]
  · rw [ite_eq_left (Classical.byContradiction fun q => h (h0.mp q)), ite_eq_right fun q => h (hh.mp q).2]

theorem imL_spec {B : Nat} (ψ : Nat → Nat) {na : List Tm} (hna : ∀ t ∈ na, Ok B t) : ∀ {nb l : List Tm}, (∀ t ∈ nb, Ok B t) → (∀ t ∈ l, Ok B t) →
    (∀ t ∈ imL nb na l, Ok B t) ∧ den ψ (imL nb na l) = max (den ψ l) (if den ψ nb = 0 then 0 else den ψ na)
  | [], l, _, hl => ⟨hl, by simp [imL, den]⟩
  | u :: nb, l, hnb, hl => by
    have hu := hnb u List.mem_cons_self
    have hr := fun x hx => hnb x (List.mem_cons_of_mem _ hx)
    by_cases hD : u.a = D
    · have e : imL (u :: nb) na l = imL nb na l := by simp only [imL, List.foldl_cons, hD, ↓reduceIte]
      have e2 : den ψ (u :: nb) = den ψ nb := by simp [den, val, hD]
      rw [e, e2]; exact imL_spec ψ hna hr hl
    · have e : imL (u :: nb) na l = imL nb na (imi u na l) := by simp only [imL, List.foldl_cons, hD, ↓reduceIte]
      obtain ⟨h1, h2⟩ := fold_spec (B := B) (B' := B) (f := gt u) (fun t h hD' => gt_new hu h hD hD') ψ hna hl
      have h3 : den ψ (imi u na l) = max (den ψ l) (if val ψ u = 0 then 0 else den ψ na) := eq_of_le fun m => (h2 m).trans (by
        rw [Nat.max_le]
        refine and_congr_right fun _ => ?_
        by_cases hv : val ψ u = 0
        · rw [ite_eq_left hv]
          exact ⟨fun _ => Nat.zero_le _, fun _ t ht hD' => by rw [val_gt hu (hna t ht) hD hD', ite_eq_left hv]; exact Nat.zero_le _⟩
        · rw [ite_eq_right hv, den_live]
          refine forall_congr' fun t => forall_congr' fun ht => forall_congr' fun hD' => ?_
          rw [val_gt hu (hna t ht) hD hD', ite_eq_right hv])
      obtain ⟨i1, i2⟩ := imL_spec ψ hna hr h1
      rw [e]
      refine ⟨i1, i2.trans ?_⟩
      show max (den ψ (imi u na l)) _ = _
      rw [h3]
      have d : den ψ (u :: nb) = max (val ψ u) (den ψ nb) := rfl
      by_cases a1 : val ψ u = 0 <;> by_cases a2 : den ψ nb = 0
      · rw [ite_eq_left a1, ite_eq_left a2, ite_eq_left (by omega)]; omega
      · rw [ite_eq_left a1, ite_eq_right a2, ite_eq_right (by omega)]; omega
      · rw [ite_eq_right a1, ite_eq_left a2, ite_eq_right (by omega)]; omega
      · rw [ite_eq_right a1, ite_eq_right a2, ite_eq_right (by omega)]; omega
end ConPanqueque.Lift.Nf
#print axioms ConPanqueque.Lift.Nf.leqN_iff
#print axioms ConPanqueque.Lift.Nf.shl_spec
#print axioms ConPanqueque.Lift.Nf.imL_spec
