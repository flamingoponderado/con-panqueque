import ConLeche.Verify.Level

/-! # The port's level comparison

con-leche decides `l ≤ r` and `l = r` through a canonical normal form and proves the answers exact
(`Verify.Level.leq_iff`, `isEquiv_iff`).  The port needs the same answers, not the same algorithm: this is
the reference kernels' comparison (`simplify`, then `leqCore`, nanoda's `leq_core`), which con-leche itself
ran before and whose definitions and soundness proof these are, made exact by `leqX`.  A `some true` of
`leqCore` is right for every level; a `some false` is right where neither side has an `imax`; and where one
does, `leqX` splits on a parameter that decides whether the `imax` is zero.

`none` is exhausted fuel, or an `imax` with no such parameter: the program stops there. -/

namespace ConPanqueque.LvlAlg

open ConLeche ConLeche.Level

set_option autoImplicit false

/-! ## The definitions -/

def combining : Level → Level → Level
  | .zero, r => r
  | l, .zero => l
  | .succ l, .succ r => .succ (combining l r)
  | l, r => .max l r

/-- `max` and `imax` normalised bottom-up; an `imax` whose right side is never zero is a `max`. -/
def simplify : Level → Level
  | .zero => .zero
  | .param n => .param n
  | .succ l => .succ (simplify l)
  | .max l r => combining (simplify l) (simplify r)
  | .imax l r =>
    let ls := simplify l
    let rs := simplify r
    if ls = .zero || ls = .succ .zero then rs
    else if rs = .zero then .zero
    else if isNeverZero rs then combining ls rs
    else .imax ls rs

mutual

/-- `l ≤ r + diff` at every assignment? -/
def leqCore (fuel : Nat) (l r : Level) (diff : Int) : Option Bool :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    if l = .zero ∧ diff ≥ 0 then some true
    else if r = .zero ∧ diff < 0 then some false
    else rest fuel l r diff

def rest (fuel : Nat) (l r : Level) (diff : Int) : Option Bool :=
  match l, r with
  | .param a, .param x => some (a = x && diff ≥ 0)
  | .param _, .zero => some false
  | .zero, .param _ => some (diff ≥ 0)
  | .succ s, _ => leqCore fuel s r (diff - 1)
  | _, .succ s => leqCore fuel l s (diff + 1)
  | .max a b, _ => do
    if ← leqCore fuel a r diff then leqCore fuel b r diff else pure false
  | .param _, .max x y => do
    if ← leqCore fuel l x diff then pure true else leqCore fuel l y diff
  | .zero, .max x y => do
    if ← leqCore fuel l x diff then pure true else leqCore fuel l y diff
  | _, _ =>
    match l, r with
    | .imax a b, .imax x y =>
      if a = x && b = y && diff ≥ 0 then some true else imaxRules fuel l r diff
    | _, _ => imaxRules fuel l r diff

/-- The `imax` rules (nanoda's cases 10–15): case-split on a parameter, or
distribute a nested `max`/`imax` on the right of an `imax`. -/
def imaxRules (fuel : Nat) (l r : Level) (diff : Int) : Option Bool :=
  match l, r with
  | .imax _ (.param p), _ => byCases fuel p l r diff
  | _, .imax _ (.param p) => byCases fuel p l r diff
  | .imax a (.imax x y), _ => leqCore fuel (.max (.imax a y) (.imax x y)) r diff
  | .imax a (.max x y), _ => leqCore fuel (simplify (.max (.imax a x) (.imax a y))) r diff
  | _, .imax x (.imax j k) => leqCore fuel l (.max (.imax x k) (.imax j k)) diff
  | _, .imax x (.max j k) => leqCore fuel l (simplify (.max (.imax x j) (.imax x k))) diff
  | _, _ => none

def byCases (fuel : Nat) (p : Name) (l r : Level) (diff : Int) : Option Bool := do
  let l0 := simplify (subst [p] [.zero] l)
  let r0 := simplify (subst [p] [.zero] r)
  if ← leqCore fuel l0 r0 diff then
    let ls := simplify (subst [p] [.succ (.param p)] l)
    let rs := simplify (subst [p] [.succ (.param p)] r)
    leqCore fuel ls rs diff
  else pure false

end

def defaultFuel : Nat := 10000

/-- Is there an `imax`? -/
def hasImax : Level → Bool
  | .zero | .param _ => false
  | .succ u => hasImax u
  | .max a b => hasImax a || hasImax b
  | .imax _ _ => true

/-- A parameter that helps decide whether the level is zero. -/
def zeroParam : Level → Option Name
  | .zero | .succ _ => none
  | .param p => some p
  | .max a _ => zeroParam a
  | .imax _ b => zeroParam b

/-- The split parameter of the first `imax`. -/
def splitParam : Level → Option Name
  | .zero | .param _ => none
  | .succ u => splitParam u
  | .max a b => if hasImax a then splitParam a else splitParam b
  | .imax _ b => zeroParam b

/-- `l ≤ r`, exactly. -/
def leqX : Nat → Level → Level → Option Bool
  | 0, _, _ => none
  | n + 1, l, r =>
    match leqCore defaultFuel l r 0 with
    | none => none
    | some true => some true
    | some false =>
      if hasImax l || hasImax r then
        match (if hasImax l then splitParam l else splitParam r) with
        | none => none
        | some p =>
          match leqX n (simplify (subst [p] [.zero] l)) (simplify (subst [p] [.zero] r)) with
          | some true => leqX n (simplify (subst [p] [.succ (.param p)] l)) (simplify (subst [p] [.succ (.param p)] r))
          | o => o
      else some false

/-- `l ≤ r` from the levels as given. -/
def leqTop (l r : Level) : Option Bool := leqX defaultFuel (simplify l) (simplify r)

/-- `l = r`. -/
def equivTop (l r : Level) : Option Bool :=
  if simplify l = simplify r then some true
  else match leqX defaultFuel (simplify l) (simplify r) with
    | some true => leqX defaultFuel (simplify r) (simplify l)
    | o => o

/-! ## Evaluation -/

theorem eval_combining (φ : Name → Nat) (l r : Level) :
    eval φ (combining l r) = Max.max (eval φ l) (eval φ r) := by
  fun_induction combining with grind [eval]

theorem eval_pos (φ : Name → Nat) : ∀ {l : Level}, isNeverZero l = true → eval φ l ≠ 0
  | .zero, h => by simp [isNeverZero] at h
  | .param _, h => by simp [isNeverZero] at h
  | .succ _, _ => by simp [eval]
  | .max a b, h => by
    simp only [isNeverZero, Bool.or_eq_true] at h
    simp only [eval]
    rcases h with h | h
    · have := eval_pos φ h; omega
    · have := eval_pos φ h; omega
  | .imax a b, h => by
    simp only [isNeverZero] at h
    have := eval_pos φ h
    simp only [eval, this, ite_false]; omega

theorem eval_simplify (φ : Name → Nat) : ∀ l : Level, eval φ (simplify l) = eval φ l
  | .zero => rfl
  | .param _ => rfl
  | .succ l => by simp only [simplify, eval, eval_simplify φ l]
  | .max l r => by simp only [simplify, eval_combining, eval, eval_simplify φ l, eval_simplify φ r]
  | .imax l r => by
    have hl := eval_simplify φ l
    have hr := eval_simplify φ r
    simp only [simplify]
    split
    · rename_i h
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      rw [hr]; simp only [eval]
      rcases h with h | h <;> rw [h] at hl <;> simp only [eval] at hl <;> split <;> omega
    · split
      · rename_i h; rw [h] at hr; simp only [eval] at hr ⊢; rw [← hr]; simp
      · split
        · rename_i h
          have := eval_pos φ h
          rw [eval_combining, hl, hr]; simp only [eval]; rw [hr] at this; simp [this]
        · simp only [eval, hl, hr]

/-- The semantic statement `leqCore fuel l r diff` decides. -/
def Sem (l r : Level) (diff : Int) : Prop :=
  ∀ φ : Name → Nat, (eval φ l : Int) ≤ eval φ r + diff

theorem bind_and_some_true {x y : Option Bool}
    (h : (do if ← x then y else pure false : Option Bool) = some true) :
    x = some true ∧ y = some true := by
  cases x with
  | none => simp_all [Bind.bind, Option.bind]
  | some b => cases b <;> simp_all [Bind.bind, Option.bind, Pure.pure]

theorem bind_or_some_true {x y : Option Bool}
    (h : (do if ← x then pure true else y : Option Bool) = some true) :
    x = some true ∨ y = some true := by
  cases x with
  | none => simp_all [Bind.bind, Option.bind]
  | some b => cases b <;> simp_all [Bind.bind, Option.bind, Pure.pure]

/-- Point update of an assignment. -/
def upd (φ : Name → Nat) (p : Name) (v : Nat) : Name → Nat :=
  fun n => if p = n then v else φ n

theorem eval_subst_single (φ : Name → Nat) (p : Name) (v : Level) (l : Level) :
    eval φ (subst [p] [v] l) = eval (upd φ p (eval φ v)) l := by
  rw [eval_subst]
  have h : substFn φ [p] [v] = upd φ p (eval φ v) := by
    funext n; simp [substFn, upd]
  rw [h]

/-- The two cases of a split together are the whole. -/
theorem sem_split (p : Name) (l r : Level) (diff : Int) :
    Sem l r diff ↔
      Sem (simplify (subst [p] [.zero] l)) (simplify (subst [p] [.zero] r)) diff ∧
      Sem (simplify (subst [p] [.succ (.param p)] l)) (simplify (subst [p] [.succ (.param p)] r)) diff := by
  constructor
  · intro h
    constructor <;> intro φ <;> rw [eval_simplify, eval_simplify, eval_subst_single, eval_subst_single] <;> exact h _
  · rintro ⟨s0, ss⟩ φ
    by_cases hp : φ p = 0
    · have := s0 (upd φ p 0)
      rw [eval_simplify, eval_simplify, eval_subst_single, eval_subst_single] at this
      have hupd : upd (upd φ p 0) p (eval (upd φ p 0) Level.zero) = φ := by
        funext n; simp only [upd, eval]; split <;> simp_all
      rw [hupd] at this
      exact this
    · obtain ⟨k, hk⟩ : ∃ k, φ p = k + 1 := ⟨φ p - 1, by omega⟩
      have := ss (upd φ p k)
      rw [eval_simplify, eval_simplify, eval_subst_single, eval_subst_single] at this
      have hupd : upd (upd φ p k) p (eval (upd φ p k) (Level.succ (Level.param p))) = φ := by
        funext n; simp only [upd, eval]; split <;> simp_all
      rw [hupd] at this
      exact this

theorem byCases_sound {fuel : Nat}
    (ih : ∀ l r diff, leqCore fuel l r diff = some true → Sem l r diff)
    {p : Name} {l r : Level} {diff : Int}
    (h : byCases fuel p l r diff = some true) : Sem l r diff := by
  unfold byCases at h
  obtain ⟨h0, hs⟩ := bind_and_some_true h
  exact (sem_split p l r diff).mpr ⟨ih _ _ _ h0, ih _ _ _ hs⟩

theorem eval_imax_imax (φ : Name → Nat) (a x y : Level) :
    eval φ (Level.imax a (.imax x y)) = eval φ (Level.max (.imax a y) (.imax x y)) := by
  simp only [eval]; grind

theorem eval_imax_max (φ : Name → Nat) (a x y : Level) :
    eval φ (Level.imax a (.max x y)) = eval φ (Level.max (.imax a x) (.imax a y)) := by
  simp only [eval]; grind

/-- A `some true` verdict means `l ≤ r + diff` under every assignment. -/
theorem leqCore_sound : ∀ {fuel : Nat} {l r : Level} {diff : Int},
    leqCore fuel l r diff = some true → Sem l r diff := by
  intro fuel
  induction fuel with
  | zero => intro l r diff h; simp [leqCore] at h
  | succ fuel ih =>
    have imaxRules_sound : ∀ {l r diff}, imaxRules fuel l r diff = some true → Sem l r diff := by
      intro l r diff h
      unfold imaxRules at h
      split at h
      · exact byCases_sound (fun _ _ _ => ih) h
      · exact byCases_sound (fun _ _ _ => ih) h
      · intro φ; have H := ih h φ; rw [eval_imax_imax]; exact H
      · intro φ; have H := ih h φ; rw [eval_simplify] at H; rw [eval_imax_max]; exact H
      · intro φ; have H := ih h φ; rw [eval_imax_imax]; exact H
      · intro φ; have H := ih h φ; rw [eval_simplify] at H; rw [eval_imax_max]; exact H
      · simp at h
    have rest_sound : ∀ {l r diff}, rest fuel l r diff = some true → Sem l r diff := by
      intro l r diff h
      unfold rest at h
      split at h
      · simp only [Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨rfl, hd⟩ := h
        intro φ; omega
      · simp at h
      · simp only [Option.some.injEq, decide_eq_true_eq] at h
        intro φ; simp only [eval]; omega
      · intro φ; have H := ih h φ; simp only [eval]; push_cast; omega
      · intro φ; have H := ih h φ; simp only [eval] at H ⊢; push_cast at H ⊢; omega
      · obtain ⟨h1, h2⟩ := bind_and_some_true h
        intro φ; have H1 := ih h1 φ; have H2 := ih h2 φ
        simp only [eval] at H1 H2 ⊢; omega
      · rcases bind_or_some_true h with h1 | h1 <;>
          { intro φ; have H := ih h1 φ; simp only [eval] at H ⊢; omega }
      · rcases bind_or_some_true h with h1 | h1 <;>
          { intro φ; have H := ih h1 φ; simp only [eval] at H ⊢; omega }
      · split at h
        · split at h
          · subst_eqs
            rename_i hcond
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            obtain ⟨⟨rfl, rfl⟩, hd⟩ := hcond
            intro φ; omega
          · exact imaxRules_sound h
        · exact imaxRules_sound h
    intro l r diff h
    unfold leqCore at h
    split at h
    · next hc =>
      obtain ⟨rfl, hd⟩ := hc
      intro φ; simp only [eval]; omega
    · split at h
      · simp at h
      · exact rest_sound h

/-! ## A `false` without `imax` is right -/

theorem bind_and_some_false {x y : Option Bool}
    (h : (do if ← x then y else pure false : Option Bool) = some false) :
    x = some false ∨ y = some false := by
  cases x with
  | none => simp_all [Bind.bind, Option.bind]
  | some b => cases b <;> simp_all [Bind.bind, Option.bind, Pure.pure]

theorem bind_or_some_false {x y : Option Bool}
    (h : (do if ← x then pure true else y : Option Bool) = some false) :
    x = some false ∧ y = some false := by
  cases x with
  | none => simp_all [Bind.bind, Option.bind]
  | some b => cases b <;> simp_all [Bind.bind, Option.bind, Pure.pure]

/-- `0 ≤ r + diff` fails at the zero assignment. -/
theorem leqCore_false_zero : ∀ {fuel : Nat} {r : Level} {diff : Int}, hasImax r = false →
    leqCore fuel .zero r diff = some false → (eval (fun _ => 0) r : Int) + diff < 0 := by
  intro fuel
  induction fuel with
  | zero => intro r diff _ h; simp [leqCore] at h
  | succ fuel ih =>
    intro r diff hi h
    unfold leqCore at h
    split at h
    · simp at h
    split at h
    · rename_i h2; obtain ⟨rfl, hd⟩ := h2; simp only [eval]; omega
    rename_i h1 _
    have hd : diff < 0 := by simp at h1; omega
    unfold rest at h
    cases r with
    | zero => rename_i h2; exact absurd ⟨rfl, hd⟩ h2
    | param p => simp only [eval]; omega
    | succ s =>
      have := ih (r := s) (by simpa [hasImax] using hi) h
      simp only [eval]; push_cast; omega
    | max x y =>
      simp only [hasImax, Bool.or_eq_false_iff] at hi
      obtain ⟨a1, a2⟩ := bind_or_some_false h
      have b1 := ih hi.1 a1; have b2 := ih hi.2 a2
      simp only [eval]; omega
    | imax x y => simp [hasImax] at hi

/-- One parameter at `N`, the others at `0`. -/
def spike (a : Name) (N : Nat) : Name → Nat := fun n => if a = n then N else 0

/-- `a ≤ r + diff` fails where `a` is large and every other parameter is zero. -/
theorem leqCore_false_param {a : Name} : ∀ {fuel : Nat} {r : Level} {diff : Int}, hasImax r = false →
    leqCore fuel (.param a) r diff = some false →
      ∃ N0 : Nat, ∀ N, N0 ≤ N → (eval (spike a N) r : Int) + diff < N := by
  intro fuel
  induction fuel with
  | zero => intro r diff _ h; simp [leqCore] at h
  | succ fuel ih =>
    intro r diff hi h
    unfold leqCore at h
    split at h
    · simp at h
    split at h
    · rename_i h2; obtain ⟨rfl, hd⟩ := h2; exact ⟨0, fun N _ => by simp only [eval]; omega⟩
    unfold rest at h
    cases r with
    | zero => exact ⟨diff.toNat + 1, fun N hN => by simp only [eval]; omega⟩
    | param p =>
      simp only [Option.some.injEq, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
      by_cases e : a = p
      · subst e
        have hd : diff < 0 := by rcases h with h | h; exact absurd rfl h; omega
        exact ⟨0, fun N _ => by simp only [eval, spike, ite_true]; omega⟩
      · exact ⟨diff.toNat + 1, fun N hN => by simp only [eval, spike, e, ite_false]; omega⟩
    | succ s =>
      obtain ⟨N0, H⟩ := ih (r := s) (by simpa [hasImax] using hi) h
      exact ⟨N0, fun N hN => by have := H N hN; simp only [eval]; push_cast; omega⟩
    | max x y =>
      simp only [hasImax, Bool.or_eq_false_iff] at hi
      obtain ⟨a1, a2⟩ := bind_or_some_false h
      obtain ⟨N1, H1⟩ := ih hi.1 a1; obtain ⟨N2, H2⟩ := ih hi.2 a2
      exact ⟨N1 + N2, fun N hN => by
        have b1 := H1 N (by omega); have b2 := H2 N (by omega); simp only [eval]; omega⟩
    | imax x y => simp [hasImax] at hi

/-- **Without `imax`, a `some false` names a failing assignment.** -/
theorem leqCore_false : ∀ {fuel : Nat} {l r : Level} {diff : Int}, hasImax l = false → hasImax r = false →
    leqCore fuel l r diff = some false → ∃ φ, (eval φ r : Int) + diff < eval φ l := by
  intro fuel
  induction fuel with
  | zero => intro l r diff _ _ h; simp [leqCore] at h
  | succ fuel ih =>
    intro l r diff hl hr h
    cases l with
    | zero => exact ⟨_, by have := leqCore_false_zero hr h; simp only [eval]; omega⟩
    | param a =>
      obtain ⟨N0, H⟩ := leqCore_false_param hr h
      exact ⟨spike a N0, by have := H N0 (Nat.le_refl _); simpa only [eval, spike, ite_true] using this⟩
    | imax a b => simp [hasImax] at hl
    | succ s =>
      unfold leqCore at h
      split at h
      · simp at h
      split at h
      · rename_i h2; obtain ⟨rfl, hd⟩ := h2; exact ⟨fun _ => 0, by simp only [eval]; omega⟩
      unfold rest at h
      obtain ⟨φ, H⟩ := ih (l := s) (r := r) (diff := diff - 1) (by simpa [hasImax] using hl) hr
        (by cases r <;> exact h)
      exact ⟨φ, by simp only [eval]; push_cast; omega⟩
    | max a b =>
      simp only [hasImax, Bool.or_eq_false_iff] at hl
      unfold leqCore at h
      split at h
      · simp at h
      split at h
      · rename_i h2; obtain ⟨rfl, hd⟩ := h2; exact ⟨fun _ => 0, by simp only [eval]; omega⟩
      unfold rest at h
      cases r with
      | succ s =>
        obtain ⟨φ, H⟩ := ih (l := .max a b) (r := s) (diff := diff + 1) (by simp [hasImax, hl])
          (by simpa [hasImax] using hr) h
        exact ⟨φ, by simp only [eval] at H ⊢; push_cast; omega⟩
      | imax x y => simp [hasImax] at hr
      | zero | param _ | max _ _ =>
        rcases bind_and_some_false h with h1 | h1
        · obtain ⟨φ, H⟩ := ih hl.1 hr h1; exact ⟨φ, by simp only [eval] at H ⊢; omega⟩
        · obtain ⟨φ, H⟩ := ih hl.2 hr h1; exact ⟨φ, by simp only [eval] at H ⊢; omega⟩

/-! ## Exactness -/

theorem leqX_exact : ∀ (n : Nat) (l r : Level) (b : Bool), leqX n l r = some b → (b = true ↔ Sem l r 0)
  | 0, _, _, _, h => by simp [leqX] at h
  | n + 1, l, r, b, h => by
    simp only [leqX] at h
    split at h
    · cases h
    · rename_i hc; cases h; exact ⟨fun _ => leqCore_sound hc, fun _ => rfl⟩
    · rename_i hc
      split at h
      · split at h
        · cases h
        · rename_i p hp
          rw [sem_split p l r 0]
          split at h
          · rename_i h0
            have e0 := (leqX_exact n _ _ _ h0).mp rfl
            have e1 := leqX_exact n _ _ _ h
            exact ⟨fun hb => ⟨e0, e1.mp hb⟩, fun hs => e1.mpr hs.2⟩
          · rename_i h0
            have e0 := leqX_exact n _ _ _ h
            cases b with
            | true => exact absurd h (h0 ·)
            | false => exact ⟨fun hb => (by cases hb), fun hs => absurd (e0.mpr hs.1) (by simp)⟩
      · rename_i hi
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hi
        cases h
        obtain ⟨φ, H⟩ := leqCore_false hi.1 hi.2 hc
        exact ⟨fun hb => (by cases hb), fun hs => by have := hs φ; omega⟩

theorem sem_iff (l r : Level) : Sem (simplify l) (simplify r) 0 ↔ ∀ φ, eval φ l ≤ eval φ r := by
  constructor
  · intro h φ; have := h φ; rw [eval_simplify, eval_simplify] at this; omega
  · intro h φ; have := h φ; rw [eval_simplify, eval_simplify]; omega

/-- **The port's `leq` is con-leche's**, where it answers. -/
theorem leqTop_eq {l r : Level} {b : Bool} (h : leqTop l r = some b) : Level.leq l r = b := by
  have e := (leqX_exact _ _ _ _ h).trans ((sem_iff l r).trans leq_iff.symm)
  exact (Bool.eq_iff_iff.mpr e).symm

/-- **The port's level equality is con-leche's**, where it answers. -/
theorem equivTop_eq {l r : Level} {b : Bool} (h : equivTop l r = some b) : Level.isEquiv l r = b := by
  refine (Bool.eq_iff_iff.mpr (Iff.trans ?_ isEquiv_iff.symm)).symm
  unfold equivTop at h
  split at h
  · rename_i hs
    cases h
    exact ⟨fun _ φ => by have := congrArg (eval φ) hs; rwa [eval_simplify, eval_simplify] at this, fun _ => rfl⟩
  · have anti : (∀ φ, eval φ l = eval φ r) ↔ (∀ φ, eval φ l ≤ eval φ r) ∧ ∀ φ, eval φ r ≤ eval φ l :=
      ⟨fun H => ⟨fun φ => Nat.le_of_eq (H φ), fun φ => Nat.le_of_eq (H φ).symm⟩,
        fun H φ => Nat.le_antisymm (H.1 φ) (H.2 φ)⟩
    rw [anti]
    split at h
    · rename_i h0
      have e0 := (sem_iff l r).mp ((leqX_exact _ _ _ _ h0).mp rfl)
      have e1 := (leqX_exact _ _ _ _ h).trans (sem_iff r l)
      exact ⟨fun hb => ⟨e0, e1.mp hb⟩, fun H => e1.mpr H.2⟩
    · rename_i h0
      have e0 := (leqX_exact _ _ _ _ h).trans (sem_iff l r)
      cases b with
      | true => exact absurd h (h0 ·)
      | false => exact ⟨fun hb => (by cases hb), fun H => absurd (e0.mpr H.1) (by simp)⟩

end ConPanqueque.LvlAlg
