import ConPanqueque.Lift.Trial.MonoEng

/-!
# Trial: more fuel changes no answer, the knots and the tower of the model

`orcAt2_up`: an oracle of the tower answers at least as often at a higher level and with more fuel, and with the same answers.
-/

namespace ConPanqueque.Lift.Mono
open ConLeche NM.L2

section
variable (ops : AtomOps) (io : InstOps) (li : LitOps) (lo : LvlOps) (cmp : LvlCmp)

theorem core2_up {Sb Sb' : Sub} (hSb : SubUp Sb Sb') {k k' : Nat} (hk : k ≤ k') {ap ap' : Nat → List Nat → K Nat} (hap : ∀ f as, ap f as ≼ ap' f as)
    {wc wc' wh wh' : Nat → K Nat} (hwc : ∀ v, wc v ≼ wc' v) (hwh : ∀ v, wh v ≼ wh' v) (v : Nat) : core2 ops Sb k ap wc wh v ≼ core2 ops Sb' k' ap' wc' wh' v := by
  have h1 := hSb.iota hwc hwh
  unfold core2; up [hap, hwc, hwh, h1, hSb.projLit]

theorem steps_up {Sb Sb' : Sub} (hSb : SubUp Sb Sb') {k k' : Nat} (hk : k ≤ k') : StepsUp (steps ops io li Sb k) (steps ops io li Sb' k') where
  core := fun hap hwc hwh v => core2_up ops hSb hk hap hwc hwh v
  proj := fun sn i c => proj2_up hSb sn i c
  lit := fun hwh v => lit2_up li hwh v
  unf := fun _ => Up.refl _
  delta := fun v => delta2_up ops io hk v

theorem subOf_up {o o' : Orc6} (ho : OrcUp o o') {k k' : Nat} (hk : k ≤ k') : SubUp (subOf ops io li cmp k o) (subOf ops io li cmp k' o') where
  iota := fun hwc hwh c ls as => by
    show iota2 _ _ _ _ _ _ c ls as ≼ iota2 _ _ _ _ _ _ c ls as
    refine iota2_up ops io hk ho ?_ ?_ c ls as
    · intro c v; exact prepareMajor2_up li ho hwc hwh c v
    · intro x0 x1 x2 x3 x4 x5 x6 x7; exact certs2_up ops io cmp hk ho hwc _ _ _ _ _ _ _ _
  projLit := fun _ _ _ => Up.refl _

structure Orc2Up (o o' : Orc2) : Prop where
  cv : ∀ a b, o.cv a b ≼ o'.cv a b
  wh : ∀ {n n'}, n ≤ n' → ∀ v, o.wh n v ≼ o'.wh n' v
  wc : ∀ {n n'}, n ≤ n' → ∀ v, o.wc n v ≼ o'.wc n' v

theorem orc2_up {Sb Sb' : Sub} (hSb : SubUp Sb Sb') {k k' : Nat} (hk : k ≤ k') {cv cv' : Nat → Nat → K Bool} (h : ∀ a b, cv a b ≼ cv' a b) :
    Orc2Up (orc2 ops io li Sb k cv) (orc2 ops io li Sb' k' cv') where
  cv := h
  wh := fun hn v => (knot_up ops (steps_up ops io li hSb hk) _ _ hn).2.2 v
  wc := fun hn v => (knot_up ops (steps_up ops io li hSb hk) _ _ hn).2.1 true v

structure ArmsUp (A A' : Arms) : Prop where
  valP : ∀ {p p' : Nat → K (T2 × Pend2)} {n n' : Nat → Nat → K (T2 × Pend2)} {c c' : T2 → Nat → K Bool} {i i' : Nat → K Nat} {m m' : Nat},
    (∀ v, p v ≼ p' v) → (∀ a b, n a b ≼ n' a b) → (∀ a b, c a b ≼ c' a b) → (∀ v, i v ≼ i' v) → m ≤ m' → ∀ v, A.valP p n c i m v ≼ A'.valP p' n' c' i' m' v
  proj : ∀ {n n' : Nat → Nat → K (T2 × Pend2)} {i i' : Nat → K Nat} {m m' : Nat},
    (∀ a b, n a b ≼ n' a b) → (∀ v, i v ≼ i' v) → m ≤ m' → ∀ a b, A.proj n i m a b ≼ A'.proj n' i' m' a b
  ioVal : ∀ {i i' : Nat → K Nat} {m m' : Nat}, (∀ v, i v ≼ i' v) → m ≤ m' → ∀ v, A.ioVal i m v ≼ A'.ioVal i' m' v
  ioProj : ∀ {n n' : Nat → Nat → K Nat} {i i' : Nat → K Nat} {m m' : Nat},
    (∀ a b, n a b ≼ n' a b) → (∀ v, i v ≼ i' v) → m ≤ m' → ∀ a b, A.ioProj n i m a b ≼ A'.ioProj n' i' m' a b

theorem armsOf_up {o o' : Orc6} (ho : OrcUp o o') {k k' : Nat} (hk : k ≤ k') : ArmsUp (armsOf ops io li lo cmp k o) (armsOf ops io li lo cmp k' o') := by
  have hK := fun {m m' : Nat} (hm : m ≤ m') => knot_up ops (steps_up ops io li (subOf_up ops io li cmp ho hk) hk) m m' hm
  constructor
  · intro p p' n n' c c' i i' m m' hp hn hc hi hm v
    exact valP2_up ops io lo cmp hk (fun x => appV2_up ops hk (hK hm).2.2 hp hn hc x) (hK hm).2.2 hp hi v
  · intro n n' i i' m m' hn hi hm a b
    exact projN2_up ops io hk (fun x y z => guard2_up ops io cmp hk (hK hm).2.2 hi x y z) (hK hm).2.2 hn a b
  · intro i i' m m' hi hm v
    exact ioVal2_up ops io lo cmp hk ((hK hm).2.1 true) (hK hm).2.2 hi v
  · intro n n' i i' m m' hn hi hm a b
    exact ioProj2_up ops io hk (fun x y z => guard2_up ops io cmp hk (hK hm).2.2 hi x y z) (hK hm).2.2 hn a b

theorem knotIO_up (lf : Leaf2) {o o' : Orc2} (ho : Orc2Up o o') {A A' : Arms} (hA : ArmsUp A A') {k k' : Nat} (hk : k ≤ k') : ∀ n n', n ≤ n' →
    (∀ v, inferIO2 ops lo lf o A k n v ≼ inferIO2 ops lo lf o' A' k' n' v) ∧ ∀ e f, inferION2 ops lo lf o A k n e f ≼ inferION2 ops lo lf o' A' k' n' e f := by
  intro n
  induction n with
  | zero => exact fun n' _ => ⟨fun v => by rw [inferIO2]; exact fail_le _, fun e f => by rw [inferION2]; exact fail_le _⟩
  | succ n ih =>
    intro n' hn
    obtain ⟨m, rfl⟩ : ∃ m, n' = m + 1 := ⟨n' - 1, by omega⟩
    have hm : n ≤ m := by omega
    obtain ⟨h1, h2⟩ := ih m hm
    refine ⟨fun v => ?_, fun e f => ?_⟩
    · rw [inferIO2, inferIO2]
      refine kbind_le (Up.refl _) fun r => ?_
      split
      · exact h2 _ _
      · exact hA.ioVal h1 hm v
    · rw [inferION2, inferION2]
      exact inferIONode2_up ops lf hk h1 (fun a b => nodeStepIO2_up ops lo hk (ho.wh hm) h2 (hA.ioProj h2 h1 hm) a b) e f

theorem knotP_up (lf : Leaf2) {o o' : Orc2} (ho : Orc2Up o o') {A A' : Arms} (hA : ArmsUp A A') {k k' : Nat} (hk : k ≤ k') : ∀ n n', n ≤ n' →
    (∀ v, inferP2 ops lo lf o A k n v ≼ inferP2 ops lo lf o' A' k' n' v) ∧ (∀ e f, infer2 ops lo lf o A k n e f ≼ infer2 ops lo lf o' A' k' n' e f) ∧
    ∀ T a, check2 ops lo lf o A k n T a ≼ check2 ops lo lf o' A' k' n' T a := by
  intro n
  induction n with
  | zero => exact fun n' _ => ⟨fun v => by rw [inferP2]; exact fail_le _, fun e f => by rw [infer2]; exact fail_le _, fun T a => by rw [check2]; exact fail_le _⟩
  | succ n ih =>
    intro n' hn
    obtain ⟨m, rfl⟩ : ∃ m, n' = m + 1 := ⟨n' - 1, by omega⟩
    have hm : n ≤ m := by omega
    obtain ⟨h1, h2, h3⟩ := ih m hm
    have hio := (knotIO_up ops lo lf ho hA hk n m hm).1
    refine ⟨fun v => ?_, fun e f => ?_, fun T a => ?_⟩
    · rw [inferP2, inferP2]
      refine kbind_le (Up.refl _) fun r => ?_
      split
      · exact h2 _ _
      · exact h2 _ _
      · exact h2 _ _
      · exact hA.valP h1 h2 h3 hio hm v
    · rw [infer2, infer2]
      exact inferNode2_up ops lf hk h1 (fun a b => nodeStep2_up ops lo hk (ho.wh hm) h2 h3 (hA.proj h2 hio hm) a b) e f
    · rw [check2_succ, check2_succ]
      by_cases hz : n = 0
      · subst hz
        cases T with
        | lamTy _ _ => simp only [↓reduceIte]; exact fail_le _
        | val ta =>
          simp only [↓reduceIte]
          by_cases hy : m = 0
          · simp only [hy, ↓reduceIte]; exact ho.cv _ _
          · simp only [hy, ↓reduceIte]
            exact ho.cv _ _
      · rw [ite_eq_right hz, ite_eq_right (by omega)]
        exact checkT2_up ops hk (ho.wh hm) ho.cv (fun a b => dropN2_up h2 a b) h3 T a

/-! ### Conversion -/

structure LzUp (L L' : LzArms) : Prop where
  more : ∀ {n n'}, n ≤ n' → ∀ {cv cv' : Nat → Nat → Option Nat → K Bool} {cu cu' : Nat → Nat → K Bool}, (∀ a b A, cv a b A ≼ cv' a b A) →
    (∀ a b, cu a b ≼ cu' a b) → ∀ a b A, L.more n cv cu a b A ≼ L'.more n' cv' cu' a b A
  app : ∀ {n n'}, n ≤ n' → ∀ {cv cv' : Nat → Nat → Option Nat → K Bool} {pj pj' : Nat → Nat → Nat → Nat → K Bool}, (∀ a b A, cv a b A ≼ cv' a b A) → (∀ s i a b, pj s i a b ≼ pj' s i a b) →
    ∀ a b, L.app n cv pj a b ≼ L'.app n' cv' pj' a b
  str : ∀ s u, L.str s u ≼ L'.str s u

theorem lzArms_up {Sb Sb' : Sub} (hSb : SubUp Sb Sb') {A A' : Arms} (hA : ArmsUp A A') {o o' : Orc6} (ho : OrcUp o o') {k k' : Nat} (hk : k ≤ k') :
    LzUp (lzArms ops io li lo cmp k Sb A o) (lzArms ops io li lo cmp k' Sb' A' o') := by
  have hK := fun {m m' : Nat} (hm : m ≤ m') => knot_up ops (steps_up ops io li hSb hk) m m' hm
  have h2 := orc2_up ops io li hSb hk ho.conv
  have hI := fun {m m' : Nat} (hm : m ≤ m') => (knotIO_up ops lo (leaf2 ops lo) h2 hA hk m m' hm).1
  have hP := fun {m m' : Nat} (hm : m ≤ m') => knotP_up ops lo (leaf2 ops lo) h2 hA hk m m' hm
  constructor
  · intro n n' hn cv cv' cu cu' hcv hcu a b T
    exact more2_up (fun a b T => extMore2_up ops hk hcv hcu (hK hn).2.2 (hK hn).1 a b T) (fun a b => seta2_up cmp hcv (hK hn).2.2 (hI hn) a b)
      (fun a b T => unitRule2_up (fun t => unitLike2_up io ops cmp hk (hK hn).2.2 (hP hn).1 64 t) (hP hn).1 (hP hn).2.2 (hI hn) a b T) a b T
  · intro n n' hn cv cv' pj pj' hcv hpj a b
    exact appRuleP2_up ops hk (fun a b => headOk2_up cmp hpj a b) (fun h => headTy2_up (hP hn).1 (hI hn) h) hcv (hK hn).2.2 a b
  · exact fun _ _ => Up.refl _

theorem unfoldM2_up {S S' : Steps} (hS : StepsUp S S') {n n' : Nat} (hn : n ≤ n') (v : Nat) : unfoldM2 ops S n v ≼ unfoldM2 ops S' n' v := by
  have h := (knot_up ops hS n n' hn).1
  unfold unfoldM2; up [hS.unf, hS.delta, h]

theorem lazyArm_up {S S' : Steps} (hS : StepsUp S S') {k k' : Nat} (hk : k ≤ k') {L L' : LzArms} (hL : LzUp L L') {n n' : Nat} (hn : n ≤ n')
    {cv cv' lz lz' fin fin' : Nat → Nat → Option Nat → K Bool} {cu cu' ap ap' : Nat → Nat → K Bool} {pj pj' : Nat → Nat → Nat → Nat → K Bool} (hcv : ∀ a b A, cv a b A ≼ cv' a b A) (hlz : ∀ a b A, lz a b A ≼ lz' a b A)
    (hcu : ∀ a b, cu a b ≼ cu' a b) (hfin : ∀ a b A, fin a b A ≼ fin' a b A) (hap : ∀ a b, ap a b ≼ ap' a b) (hpj : ∀ s i a b, pj s i a b ≼ pj' s i a b) (a b : Nat) (T : Option Nat) :
    lazyArm ops S li cmp k L n cv lz cu fin ap pj a b T ≼ lazyArm ops S' li cmp k' L' n' cv' lz' cu' fin' ap' pj' a b T := by
  obtain ⟨h1, h2, h3⟩ := knot_up ops hS n n' hn
  unfold lazyArm
  refine lazyStep2_up cmp (fun a b => convPi2_up ops hk hcv a b) (fun a b T => lamRule2_up ops hk hcv hcu h3 h1 a b T) hfin (fun a b T => ?_) a b T
  refine lazyRest2_up (fun a b => natRule2_up li hcv a b) (fun a b => natClosed2_up (hS.lit h3) a b) (h2 true) hlz (fun a b T => ?_) a b T
  refine deltaPhase2_up (fun a b T => ?_) (fun a b => oneSided2_up hL.str (h2 false) a b) (fun v => kbind_le (unfoldM2_up ops hS hn v) (h2 true)) h3 hap hlz a b T
  exact stuck2_up (fun a b => headOk2_up cmp hpj a b) (h2 false) hfin hcv a b T

theorem finArm_up {S S' : Steps} (hS : StepsUp S S') {k k' : Nat} (hk : k ≤ k') {L L' : LzArms} (hL : LzUp L L') {n n' : Nat} (hn : n ≤ n')
    {cv cv' : Nat → Nat → Option Nat → K Bool} {cu cu' : Nat → Nat → K Bool} {pj pj' : Nat → Nat → Nat → Nat → K Bool} (hcv : ∀ a b A, cv a b A ≼ cv' a b A)
    (hcu : ∀ a b, cu a b ≼ cu' a b) (hpj : ∀ s i a b, pj s i a b ≼ pj' s i a b) (a b : Nat) (T : Option Nat) : finArm ops S k L n cv cu pj a b T ≼ finArm ops S' k' L' n' cv' cu' pj' a b T := by
  obtain ⟨h1, h2, h3⟩ := knot_up ops hS n n' hn
  exact end2_up (hL.app hn hcv hpj) (fun a b T => lamRule2_up ops hk hcv hcu h3 h1 a b T) (hL.more hn hcv hcu) a b T

theorem projArm_up {S S' : Steps} (hS : StepsUp S S') {n n' : Nat} (hn : n ≤ n') {cv cv' : Nat → Nat → Option Nat → K Bool} {ap ap' : Nat → Nat → K Bool} (hcv : ∀ a b A, cv a b A ≼ cv' a b A)
    (hap : ∀ a b, ap a b ≼ ap' a b) (s i a b : Nat) : projArm ops S n cv ap s i a b ≼ projArm ops S' n' cv' ap' s i a b :=
  projRule2_up ((knot_up ops hS n n' hn).2.1 true) (unfoldM2_up ops hS hn) hap hS.proj hcv s i a b

structure CvaUp (C C' : CvArms) : Prop where
  same : ∀ {n n'}, n ≤ n' → ∀ {cu cu' : Nat → Nat → K Bool}, (∀ a b, cu a b ≼ cu' a b) → ∀ a b, C.same n cu a b ≼ C'.same n' cu' a b
  lazy : ∀ {n n'}, n ≤ n' → ∀ {cv cv' lz lz' fin fin' : Nat → Nat → Option Nat → K Bool} {cu cu' ap ap' : Nat → Nat → K Bool} {pj pj' : Nat → Nat → Nat → Nat → K Bool}, (∀ a b A, cv a b A ≼ cv' a b A) →
    (∀ a b A, lz a b A ≼ lz' a b A) → (∀ a b, cu a b ≼ cu' a b) → (∀ a b A, fin a b A ≼ fin' a b A) → (∀ a b, ap a b ≼ ap' a b) → (∀ s i a b, pj s i a b ≼ pj' s i a b) →
    ∀ a b A, C.lazy n cv lz cu fin ap pj a b A ≼ C'.lazy n' cv' lz' cu' fin' ap' pj' a b A
  fin : ∀ {n n'}, n ≤ n' → ∀ {cv cv' : Nat → Nat → Option Nat → K Bool} {cu cu' : Nat → Nat → K Bool} {pj pj' : Nat → Nat → Nat → Nat → K Bool}, (∀ a b A, cv a b A ≼ cv' a b A) →
    (∀ a b, cu a b ≼ cu' a b) → (∀ s i a b, pj s i a b ≼ pj' s i a b) → ∀ a b A, C.fin n cv cu pj a b A ≼ C'.fin n' cv' cu' pj' a b A
  app : ∀ {n n'}, n ≤ n' → ∀ {cv cv' : Nat → Nat → Option Nat → K Bool} {pj pj' : Nat → Nat → Nat → Nat → K Bool}, (∀ a b A, cv a b A ≼ cv' a b A) → (∀ s i a b, pj s i a b ≼ pj' s i a b) →
    ∀ a b, C.app n cv pj a b ≼ C'.app n' cv' pj' a b
  proj : ∀ {n n'}, n ≤ n' → ∀ {cv cv' : Nat → Nat → Option Nat → K Bool} {ap ap' : Nat → Nat → K Bool}, (∀ a b A, cv a b A ≼ cv' a b A) → (∀ a b, ap a b ≼ ap' a b) →
    ∀ s i a b, C.proj n cv ap s i a b ≼ C'.proj n' cv' ap' s i a b
  convU : ∀ {n n'}, n ≤ n' → ∀ {cv cv' : Nat → Nat → Option Nat → K Bool} {cu cu' : Nat → Nat → K Bool}, (∀ a b A, cv a b A ≼ cv' a b A) →
    (∀ a b, cu a b ≼ cu' a b) → ∀ a b, C.convU n cv cu a b ≼ C'.convU n' cv' cu' a b

theorem cvArms_up {Sb Sb' : Sub} (hSb : SubUp Sb Sb') {A A' : Arms} (hA : ArmsUp A A') {o o' : Orc6} (ho : OrcUp o o') {k k' : Nat} (hk : k ≤ k') :
    CvaUp (cvArms ops io li lo cmp k Sb A o) (cvArms ops io li lo cmp k' Sb' A' o') := by
  have h2 := orc2_up ops io li hSb hk ho.conv
  have hP := fun {m m' : Nat} (hm : m ≤ m') => knotP_up ops lo (leaf2 ops lo) h2 hA hk m m' hm
  constructor
  · intro n n' hn cu cu' hcu a b
    exact same2_up (fun v => dropP2_up (hP hn).1 v) ho.isProof hcu a b
  · intro n n' hn cv cv' lz lz' fin fin' cu cu' ap ap' pj pj' hcv hlz hcu hfin hap hpj a b T
    exact lazyArm_up ops li cmp (steps_up ops io li hSb hk) hk (lzArms_up ops io li lo cmp hSb hA ho hk) hn hcv hlz hcu hfin hap hpj a b T
  · intro n n' hn cv cv' cu cu' pj pj' hcv hcu hpj a b T
    exact finArm_up ops (steps_up ops io li hSb hk) hk (lzArms_up ops io li lo cmp hSb hA ho hk) hn hcv hcu hpj a b T
  · exact (lzArms_up ops io li lo cmp hSb hA ho hk).app
  · intro n n' hn cv cv' ap ap' hcv hap s i a b
    exact projArm_up ops (steps_up ops io li hSb hk) hn hcv hap s i a b
  · intro n n' hn cv cv' cu cu' hcv hcu a b
    exact convUStep2_up ops hk hcv hcu (hP hn).1 (hP hn).2.2 a b

theorem knotCv_up {p p' : Nat → K Bool} (hp : ∀ v, p v ≼ p' v) {C C' : CvArms} (hC : CvaUp C C') {wc wc' : Nat → Nat → K Nat}
    (hwc : ∀ {n n'}, n ≤ n' → ∀ v, wc n v ≼ wc' n' v) : ∀ n n', n ≤ n' → (∀ a b A, convT2 p C wc n a b A ≼ convT2 p' C' wc' n' a b A) ∧
    (∀ a b A, lazy2 p C wc n a b A ≼ lazy2 p' C' wc' n' a b A) ∧ (∀ a b A, finT2 p C wc n a b A ≼ finT2 p' C' wc' n' a b A) ∧ (∀ a b, appT2 p C wc n a b ≼ appT2 p' C' wc' n' a b) ∧
    (∀ s i a b, projT2 p C wc n s i a b ≼ projT2 p' C' wc' n' s i a b) ∧ ∀ a b, convU2 p C wc n a b ≼ convU2 p' C' wc' n' a b := by
  intro n
  induction n with
  | zero => exact fun n' _ => ⟨fun a b A => by rw [convT2]; exact fail_le _, fun a b A => by rw [lazy2]; exact fail_le _, fun a b A => by rw [finT2]; exact fail_le _, fun a b => by rw [appT2]; exact fail_le _,
      fun s i a b => by rw [projT2]; exact fail_le _, fun a b => by rw [convU2]; exact fail_le _⟩
  | succ n ih =>
    intro n' hn
    obtain ⟨m, rfl⟩ : ∃ m, n' = m + 1 := ⟨n' - 1, by omega⟩
    have hm : n ≤ m := by omega
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih m hm
    refine ⟨fun a b A => ?_, fun a b A => ?_, fun a b A => ?_, fun a b => ?_, fun s i a b => ?_, fun a b => ?_⟩
    · rw [convT2, convT2]; exact cvShell_up (hC.same hm h6) hp (hwc hm) h2 a b A
    · rw [lazy2, lazy2]; exact hC.lazy hm h1 h2 h6 h3 h4 h5 a b A
    · rw [finT2, finT2]; exact hC.fin hm h1 h6 h5 a b A
    · rw [appT2, appT2]; exact hC.app hm h1 h5 a b
    · rw [projT2, projT2]; exact hC.proj hm h1 h4 s i a b
    · rw [convU2, convU2]; exact hC.convU hm h1 h6 a b

/-! ### The tower -/

theorem isProofOf_up {o o' : Orc6} (ho : OrcUp o o') {k k' : Nat} (hk : k ≤ k') {n n' : Nat} (hn : n ≤ n') (v : Nat) :
    isProofOf ops io li lo cmp k o n v ≼ isProofOf ops io li lo cmp k' o' n' v := by
  have hSb := subOf_up ops io li cmp ho hk
  have hA := armsOf_up ops io li lo cmp ho hk
  obtain ⟨-, h2, h3⟩ := knot_up ops (steps_up ops io li hSb hk) n n' hn
  have h := orc2_up ops io li hSb hk ho.conv
  exact isProof2_up (fun _ => Up.refl _) cmp (h2 true) h3 (knotP_up ops lo (leaf2 ops lo) h hA hk n n' hn).1 (knotIO_up ops lo (leaf2 ops lo) h hA hk n n' hn).1 v

theorem step2_up {o o' : Orc6} (ho : OrcUp o o') {k k' : Nat} (hk : k ≤ k') {n n' : Nat} (hn : n ≤ n') :
    OrcUp (step2 ops io li lo (partsOf ops io li lo cmp k) k o n) (step2 ops io li lo (partsOf ops io li lo cmp k') k' o' n') := by
  have hSb := subOf_up ops io li cmp ho hk
  have hA := armsOf_up ops io li lo cmp ho hk
  have h := orc2_up ops io li hSb hk ho.conv
  have hK := fun {m m' : Nat} (hm : m ≤ m') => knot_up ops (steps_up ops io li hSb hk) m m' hm
  constructor
  · intro a b
    exact (knotCv_up ho.isProof (cvArms_up ops io li lo cmp hSb hA ho hk) (fun hm v => (hK hm).2.1 true v) n n' hn).1 a b none
  · intro a w pd pf
    refine kbind_le (kbind_le ((knotP_up ops lo (leaf2 ops lo) h hA hk n n' hn).1 a) fun _ => Up.refl _) fun Ta => kbind_le (lift_le (domM_up ops hk _ _ _)) fun d => ?_
    exact (knotP_up ops lo (leaf2 ops lo) h hA hk (n + 1) (n' + 1) (by omega)).2.2 Ta d
  · exact (knotIO_up ops lo (leaf2 ops lo) h hA hk n n' hn).1
  · exact isProofOf_up ops io li lo cmp ho hk hn
  · intro q c ls
    exact case3_2_up ops io cmp hk (hK hn).2.2 q c ls
  · intro c v
    exact majorIsProof2_up (isProofOf_up ops io li lo cmp ho hk hn) c v

/-- **The tower**: a higher level with more fuel answers at least as often. -/
theorem orcAt2_up {k k' : Nat} (hk : k ≤ k') : ∀ j j', j ≤ j' →
    OrcUp (orcAt2 ops io li lo (partsOf ops io li lo cmp k) k j) (orcAt2 ops io li lo (partsOf ops io li lo cmp k') k' j') := by
  intro j
  induction j with
  | zero => exact fun j' _ => ⟨fun _ _ => fail_le _, fun _ _ _ _ => fail_le _, fun _ => fail_le _, fun _ => fail_le _, fun _ _ _ => fail_le _, fun _ _ => fail_le _⟩
  | succ j ih =>
    intro j' hj
    obtain ⟨m, rfl⟩ : ∃ m, j' = m + 1 := ⟨j' - 1, by omega⟩
    rw [orcAt2, orcAt2]
    exact step2_up ops io li lo cmp (ih m (by omega)) hk (by omega)
end
end ConPanqueque.Lift.Mono
