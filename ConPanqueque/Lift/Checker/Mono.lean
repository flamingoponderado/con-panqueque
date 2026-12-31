import ConPanqueque.NM.L2.CvArm

/-!
# more fuel changes no answer of the model

The order on results has one element at the bottom, "out of fuel".  Every primitive of the monads is monotone in it, and so is every function of the
flat machine in its fuels and in the functions it is given.  The tactic `up` proves `f a ⊑ f a'` by going through the text of `f`; `up1` is its list
of lemmas and grows with every function.
-/

namespace ConPanqueque.Lift.Mono
open NM.L2

/-- `y` is `x`, unless `x` is out of fuel. -/
class Up (α : Type) where
  le : α → α → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c

infix:50 " ≼ " => Up.le

instance (α : Type) : Up (Res α) where
  le x y := x = .err .fuel ∨ x = y
  refl _ := .inr rfl
  trans {a b c} h1 h2 := by
    rcases h1 with rfl | rfl
    · exact .inl rfl
    · exact h2

instance (α : Type) : Up (Except Err α) where
  le x y := x = .error .fuel ∨ x = y
  refl _ := .inr rfl
  trans {a b c} h1 h2 := by
    rcases h1 with rfl | rfl
    · exact .inl rfl
    · exact h2

/-- The order on computations, as a structure: `intro` must not look inside. -/
structure KUp {α : Type} (x y : K α) : Prop where
  at_ : ∀ s h, x s h ≼ y s h

instance (α : Type) : Up (K α) where
  le := KUp
  refl _ := ⟨fun _ _ => Up.refl _⟩
  trans h1 h2 := ⟨fun s l => Up.trans (h1.at_ s l) (h2.at_ s l)⟩

theorem out {α : Type} (y : Res α) : (Res.err .fuel : Res α) ≼ y := .inl rfl
theorem oute {α : Type} (y : Except Err α) : (Except.error .fuel : Except Err α) ≼ y := .inl rfl
theorem fail_le {α : Type} (y : K α) : (K.fail .fuel : K α) ≼ y := ⟨fun _ _ => .inl rfl⟩

theorem ebind_le {α β : Type} {a a' : Except Err α} {f f' : α → Except Err β} (h : a ≼ a') (hf : ∀ x, f x ≼ f' x) : (a >>= f) ≼ (a' >>= f') := by
  rcases h with rfl | rfl
  · exact .inl rfl
  · cases a with
    | error e => exact Up.refl _
    | ok a => exact hf a

theorem kbind_le {α β : Type} {a a' : K α} {f f' : α → K β} (h : a ≼ a') (hf : ∀ x, f x ≼ f' x) : (a >>= f) ≼ (a' >>= f') := ⟨fun s l => by
  show K.bind a f s l ≼ K.bind a' f' s l
  unfold K.bind
  rcases h.at_ s l with q | q
  · rw [q]; exact .inl rfl
  rw [q]
  cases a' s l with
  | err e => exact Up.refl _
  | out s1 g => exact Up.refl _
  | ok a s1 g =>
    dsimp only
    rcases (hf a).at_ s1 (l.drop (NM.L2.mcount g)) with q | q
    · rw [q]; exact .inl rfl
    · rw [q]; exact Up.refl _⟩

theorem lift_le {α : Type} {m m' : M α} (h : ∀ s, m s ≼ m' s) : K.lift m ≼ K.lift m' := ⟨fun s l => by
  unfold K.lift
  rcases h s with q | q
  · rw [q]; exact .inl rfl
  · rw [q]; exact Up.refl _⟩

theorem hook_le {α : Type} {m m' : M α} (h : ∀ s, m s ≼ m' s) : K.hook m ≼ K.hook m' := ⟨fun s l => by
  unfold K.hook
  rcases h s with q | q
  · rw [q]; exact .inl rfl
  · rw [q]; exact Up.refl _⟩

theorem probe_le {α : Type} {m m' : K α} (h : m ≼ m') : K.probe m ≼ K.probe m' := ⟨fun s l => by
  unfold K.probe
  rcases h.at_ s l with q | q
  · rw [q]; exact .inl rfl
  · rw [q]; exact Up.refl _⟩

theorem sip_le (a b : Nat) {m m' : K Bool} (h : m ≼ m') : sipGuard2 a b m ≼ sipGuard2 a b m' := ⟨fun s l => by
  unfold sipGuard2
  split
  · exact Up.refl _
  · rcases h.at_ (setT (fun t => { t with sip := (a, b) :: s.c.t.sip }) s) l with q | q
    · rw [q]; exact .inl rfl
    · rw [q]; exact Up.refl _⟩

theorem try_le {m m' : K Bool} (h : m ≼ m') : NM.L2.try2 m ≼ NM.L2.try2 m' := by
  unfold NM.L2.try2
  exact kbind_le (Up.refl _) fun n => by
    by_cases q : n = 0
    · rw [ite_eq_left q, ite_eq_left q]; exact h
    · rw [ite_eq_right q, ite_eq_right q]; exact Up.refl _

theorem cond_le {α : Type} (b : Bool) {x x' y y' : K α} (hx : x ≼ x') (hy : y ≼ y') : (bif b then x else y) ≼ (bif b then x' else y') := by
  cases b
  · exact hy
  · exact hx

syntax "up1" : tactic
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply ebind_le)
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply kbind_le)
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply lift_le)
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply hook_le)
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply probe_le)
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply sip_le)
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply try_le)
macro_rules | `(tactic| up1) => `(tactic| with_reducible exact out _)
macro_rules | `(tactic| up1) => `(tactic| with_reducible exact oute _)
macro_rules | `(tactic| up1) => `(tactic| with_reducible exact fail_le _)
macro_rules | `(tactic| up1) => `(tactic| exact Nat.le_succ _)
macro_rules | `(tactic| up1) => `(tactic| exact Nat.le_refl _)
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply cond_le)

syntax "up" ("[" term,* "]")? : tactic
macro_rules
  | `(tactic| up) => `(tactic| repeat' (first | with_reducible exact Up.refl _ | with_reducible assumption | up1 | intro _ | split))
  | `(tactic| up [$ts,*]) => do
    let as ← ts.getElems.mapM fun t => `(tactic| with_reducible apply $t)
    let alts ← as.mapM fun a => `(Lean.Parser.Tactic.tacticSeq| $a:tactic)
    `(tactic| repeat' (first | with_reducible exact Up.refl _ | with_reducible assumption $[| $alts]* | up1 | intro _ | split))

theorem memo_le {α : Type} (g : K (Option α)) (p : α → K Unit) {m m' : K α} (h : m ≼ m') : memo2 g p m ≼ memo2 g p m' := by
  unfold memo2; up
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply memo_le)

theorem memoF_le {α : Type} (g : K (Option α)) (p : α → K Unit) {m m' : K α} (h : m ≼ m') : memoF2 g p m ≼ memoF2 g p m' := by
  unfold memoF2; up
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply memoF_le)

theorem memoM_le {α : Type} (g : K (Option α)) (p : α → K Unit) {c c' : K (Option α)} {m m' : K α} (hc : c ≼ c') (h : m ≼ m') :
    memoM2 g p c m ≼ memoM2 g p c' m' := by
  unfold memoM2; up
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply memoM_le)

theorem hrun_le {g g' : Nat → K Nat} (h : ∀ v, g v ≼ g' v) (v : Nat) (c : HCmd) : c.run g v ≼ c.run g' v := by
  cases c <;> unfold HCmd.run <;> first | exact Up.refl _ | up [h]

theorem machRun_le {g g' : Nat → K Nat} (h : ∀ v, g v ≼ g' v) (v : Nat) : ∀ cs, machRun2 g v cs ≼ machRun2 g' v cs
  | [] => Up.refl _
  | c :: cs => by
    rw [machRun2, machRun2]
    exact kbind_le (hrun_le h v c) fun _ => machRun_le h v cs

theorem mach_le {g g' : Nat → K Nat} (h : ∀ v, g v ≼ g' v) (v : Nat) : mach2 g v ≼ mach2 g' v := by
  have := machRun_le h v
  unfold mach2
  refine kbind_le (Up.refl _) fun x => ?_
  split
  · exact Up.refl _
  · exact kbind_le (machRun_le h v _) fun _ => Up.refl _

theorem machU_le {g g' : Nat → K Nat} (h : ∀ v, g v ≼ g' v) (v : Nat) : machU2 g v ≼ machU2 g' v := by
  unfold machU2
  refine kbind_le (Up.refl _) fun x => ?_
  split
  · exact Up.refl _
  · exact kbind_le (machRun_le h v _) fun _ => Up.refl _

/-! ### `eval` -/

theorem eval_step (ops : AtomOps) (wr : Bool) : ∀ k, (∀ n env s, eval ops wr k n env s ≼ eval ops wr (k + 1) n env s) ∧
    ∀ n env s, evalSp ops wr k n env s ≼ evalSp ops wr (k + 1) n env s := by
  intro k
  induction k with
  | zero => exact ⟨fun n env s => by rw [eval]; exact .inl rfl, fun n env s => by rw [evalSp]; exact .inl rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨fun n env s => ?_, fun n env s => ?_⟩
    · rw [eval, eval]; dsimp only; up [h1, h2]
    · rw [evalSp, evalSp]; dsimp only; up [h1, h2]

theorem of_step {α : Type} [Up α] {f : Nat → α} (h : ∀ k, f k ≼ f (k + 1)) {k k' : Nat} (hk : k ≤ k') : f k ≼ f k' := by
  induction hk with
  | refl => exact Up.refl _
  | step _ ih => exact Up.trans ih (h _)

theorem eval_le (ops : AtomOps) (wr : Bool) {k k' : Nat} (hk : k ≤ k') (n env : Nat) (s : State) : eval ops wr k n env s ≼ eval ops wr k' n env s :=
  of_step (f := fun k => eval ops wr k n env s) (fun k => (eval_step ops wr k).1 n env s) hk
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply eval_le)

/-! ### Reduction -/

structure StepsUp (S S' : Steps) : Prop where
  core : ∀ {ap ap' : Nat → List Nat → K Nat} {wc wc' wh wh' : Nat → K Nat}, (∀ f as, ap f as ≼ ap' f as) → (∀ v, wc v ≼ wc' v) → (∀ v, wh v ≼ wh' v) →
    ∀ v, S.core ap wc wh v ≼ S'.core ap' wc' wh' v
  proj : ∀ sn i c, S.proj sn i c ≼ S'.proj sn i c
  lit : ∀ {wh wh' : Nat → K Nat}, (∀ v, wh v ≼ wh' v) → ∀ v, S.lit wh v ≼ S'.lit wh' v
  unf : ∀ v, S.unf v ≼ S'.unf v
  delta : ∀ v, S.delta v ≼ S'.delta v

theorem betaStep_le (ops : AtomOps) {k k' : Nat} (hk : k ≤ k') (f a : Nat) (rest : List Nat) (s : State) : betaStep2 ops k f a rest s ≼ betaStep2 ops k' f a rest s := by
  unfold betaStep2; up
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply betaStep_le)

theorem force_le {g g' : Nat → K Nat} (h : ∀ v, g v ≼ g' v) (f : Nat) : forceThunk2 g f ≼ forceThunk2 g' f := by unfold forceThunk2; up [h]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply force_le)

theorem applyHead_le (ops : AtomOps) {k k' : Nat} (hk : k ≤ k') {c c' : Nat → List Nat → K Nat} (h : ∀ f as, c f as ≼ c' f as) (f a : Nat) (rest : List Nat) :
    applyHead2 ops k c f a rest ≼ applyHead2 ops k' c' f a rest := by unfold applyHead2; up [h]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply applyHead_le)

theorem knot_up (ops : AtomOps) {S S' : Steps} (hS : StepsUp S S') : ∀ n n', n ≤ n' → (∀ f as, applyAll2 ops S n f as ≼ applyAll2 ops S' n' f as) ∧
    (∀ c v, whnfCore2 ops S n c v ≼ whnfCore2 ops S' n' c v) ∧ ∀ v, whnf2 ops S n v ≼ whnf2 ops S' n' v := by
  intro n
  induction n with
  | zero =>
    intro n' _
    refine ⟨fun f as => ?_, fun c v => ?_, fun v => ?_⟩
    · cases as with
      | nil => cases n' <;> (simp only [applyAll2]; exact Up.refl _)
      | cons a as => simp only [applyAll2]; exact fail_le _
    · cases n' with
      | zero => simp only [whnfCore2]; exact Up.refl _
      | succ n' =>
        rw [whnfCore2, whnfCore2]
        refine kbind_le (Up.refl _) fun k => ?_
        cases redK k
        · exact Up.refl _
        · exact fail_le _
    · cases n' with
      | zero => simp only [whnf2]; exact Up.refl _
      | succ n' =>
        rw [whnf2, whnf2]
        refine kbind_le (Up.refl _) fun k => ?_
        cases whnfK k
        · exact fail_le _
        · exact Up.refl _
  | succ n ih =>
    intro n' hn
    obtain ⟨m, rfl⟩ : ∃ m, n' = m + 1 := ⟨n' - 1, by omega⟩
    have hm : n ≤ m := by omega
    obtain ⟨h1, h2, h3⟩ := ih m hm
    have c1 := hS.core h1 (h2 true) h3
    have c2 := hS.proj
    have c3 := hS.lit h3
    have c4 := hS.unf
    have c5 := hS.delta
    refine ⟨fun f as => ?_, fun c v => ?_, fun v => ?_⟩
    · cases as with
      | nil => simp only [applyAll2]; exact Up.refl _
      | cons a as => rw [applyAll2, applyAll2]; up [h1, h2]
    · rw [whnfCore2, whnfCore2]; up [h1, h2, h3, c1, c2]
    · rw [whnf2, whnf2]; up [h1, h2, h3, c3, c4, c5, mach_le h3]
end ConPanqueque.Lift.Mono
