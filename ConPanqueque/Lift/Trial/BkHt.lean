import ConPanqueque.Lift.Trial.BkHs

/-!
# Trial: `checkBlockClasses`, from facts about each class

**`majMember`**, **`majOut`**: `targetMajorOf` at a key.  **`blockClasses_ok`**: the whole check.
-/

namespace ConPanqueque.Lift.Front
open ConLeche ConLeche.Verify
open NM.Blk

/-- **A class at its key**, checked as a major. -/
def MjR (ops : CheckerOps CheckM) (fe : FEnv) (p : BlockShape) (tv : List Expr) (k : ClassKey) (M : TargetMajor) : Prop :=
  targetMajorOf ops fe p tv tv (Expr.mkAppN (.const k.ind k.lvls) k.ds) = .ok M ∧ targetMajorPins ops fe p.nP M = .ok ()

theorem app_args (I : Name) (us : List Level) (ds : List Expr) : (Expr.mkAppN (.const I us) ds).getAppArgs = ds ∧ (Expr.mkAppN (.const I us) ds).getAppFn = .const I us := by
  rw [Expr.getAppArgs_mkAppN, Expr.getAppFn_mkAppN]
  exact ⟨rfl, rfl⟩

variable {ops : CheckerOps CheckM} {fe : FEnv} {p : BlockShape} {tv : List Expr}

/-- A member at the block's levels and parameters. -/
theorem majMember {I : Name} {t : Nat} {ms : MemberShape} (h1 : p.memberNames.findIdx? (· == I) = some t) (h2 : p.members[t]? = some ms) (hl : tv.length = p.nP) :
    MjR ops fe p tv ⟨I, p.lps.map .param, tv⟩ { ind := I, lvls := p.lps.map .param, ds := tv, nPc := p.nP, nIdx := ms.nIdx, ctors := ms.ctors, member := some t, pfvs := tv } := by
  obtain ⟨a1, a2⟩ := app_args I (p.lps.map .param) tv
  have ht : tv.take p.nP = tv := List.take_of_length_le (Nat.le_of_eq hl)
  refine ⟨?_, rfl⟩
  unfold targetMajorOf
  dsimp only
  rw [a1, a2]
  simp only [h1, h2, unwrapOr, ht, BEq.rfl, Bool.and_self]
  rfl

/-- A stored inductive at an auxiliary type of the block. -/
theorem majOut {I : Name} {us : List Level} {ds : List Expr} {np n : Nat} {cs : List (ConstantVal × Nat)} {s : Level} (h1 : p.memberNames.findIdx? (· == I) = none) (h2 : I ≠ quotName) (h3 : targetCtorsOf fe I = some (np, cs)) (h4 : np ≤ ds.length)
    (h5 : ∀ a ∈ ds.take np, a.looseBVarsBounded 0 = true ∧ a.fvarRange ≤ p.nP) (h6 : (ds.take np).any (fun x => x.nestOcc p.memberNames 0 0) = true) (h7 : targetOutsideInst ops fe I us (ds.take np) = .ok (n, s)) (h8 : Level.isEquiv s p.resSort = true)
    (h9 : familyKeyCheck ops fe.env fe.find? p.nP I us (ds.take np) = .ok ()) :
    MjR ops fe p tv ⟨I, us, ds⟩ { ind := I, lvls := us, ds := ds.take np, nPc := np, nIdx := n, ctors := cs, member := none, pfvs := tv } := by
  obtain ⟨a1, a2⟩ := app_args I us ds
  refine ⟨?_, h9⟩
  have g1 : ((ds.take np).length == np) = true := by rw [List.length_take, Nat.min_eq_left h4]; exact beq_self_eq_true _
  have g2 : (ds.take np).all (fun x => x.bvarB == 0 && x.fvarB ≤ p.nP) = true := List.all_eq_true.2 fun a ha => by
    obtain ⟨b1, b2⟩ := h5 a ha
    have := Expr.looseBVarsBounded_iff.1 b1
    rw [Expr.bvarB_eq, Expr.fvarB_eq]; simp; omega
  have g3 : (I == quotName) = false := beq_eq_false_iff_ne.2 h2
  unfold targetMajorOf
  dsimp only
  rw [a1, a2]
  simp only [h1, h3, g1, g2, g3, h6, h7, h8, Bool.and_self, bind, Except.bind]
  rfl

/-- The classes, one by one. -/
theorem majors_ok : ∀ {ks : List ClassKey} {Ms : List TargetMajor}, Ms.length = ks.length → (∀ i (h : i < ks.length) (h' : i < Ms.length), MjR ops fe p tv ks[i] Ms[i]) → classMajors ops fe p tv ks = .ok Ms
  | [], [], _, _ => rfl
  | k :: ks, M :: Ms, hl, h => by
    obtain ⟨h1, h2⟩ := h 0 (Nat.succ_pos _) (Nat.succ_pos _)
    have ih := majors_ok (ks := ks) (Ms := Ms) (Nat.succ.inj hl) fun i h1 h2 => h (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
    have h1 : targetMajorOf ops fe p tv tv (Expr.mkAppN (.const k.ind k.lvls) k.ds) = .ok M := h1
    have h2 : targetMajorPins ops fe p.nP M = .ok () := h2
    unfold classMajors
    rw [h1]
    simp only [bind, Except.bind, h2, ih]
    rfl

/-- The parameter counts of the pre-pass. -/
theorem npc_eq {env : Env} (hf : FndX env fe.find?) (hn : ∀ n, env.find? n = none → fe.find? n ≠ none → n ∈ p.memberNames) : classNPcOf p fe = npcOf env p.memberNames p.nP := by
  funext I
  unfold classNPcOf npcOf
  by_cases h : I ∈ p.memberNames
  · rw [ite_eq_left h, ite_eq_left (List.contains_iff_mem.2 h)]
  rw [ite_eq_right h, ite_eq_right (fun q => h (List.contains_iff_mem.1 q))]
  cases he : env.find? I with
  | some ci => rw [hf.1 _ _ he]; cases ci <;> rfl
  | none =>
    cases hg : fe.find? I with
    | none => rfl
    | some ci => exact absurd (hn I he (by rw [hg]; exact nofun)) h

/-- **`checkBlockClasses`**. -/
theorem blockClasses_ok {rd : ClassRead} {ks : List ClassKey} {Ms : List TargetMajor} (h1 : classRead p.nP (classNPcOf p fe) p.recs = some rd) (h2 : rd.classes.mapM (classKeyOf (m := CheckM) p.nP tv) = .ok ks) (h3 : classMajors ops fe p tv ks = .ok Ms)
    (h4 : ∀ t, t < p.k → (Ms.filter (·.member == some t)).length = 1) : checkBlockClasses ops fe p tv = .ok (rd, Ms) := by
  have g : (List.range p.k).all (fun t => (Ms.filter (·.member == some t)).length == 1) = true := List.all_eq_true.2 fun t ht => beq_iff_eq.2 (h4 t (List.mem_range.1 ht))
  unfold checkBlockClasses
  simp only [h1, unwrapOr, bind, Except.bind, pure, Except.pure, h2, h3, g]
  rfl

/-- The keys of the slots read. -/
theorem classes_snoc (sl : List ClassSlot) (c : ClassSlot) : ClassRead.classes ⟨sl ++ [c], []⟩ = ClassRead.classes ⟨sl, []⟩ ++ (match c with | .motive k => [k] | _ => []) := by
  unfold ClassRead.classes
  rw [List.filterMap_append]
  cases c <;> rfl

/-- As many classes as motives. -/
theorem classes_len (sl : List ClassSlot) : (ClassRead.classes ⟨sl, []⟩).length = (motPos sl).length := by
  have k : ∀ r : List ClassSlot, (ClassRead.classes ⟨r.reverse, []⟩).length = (motPos r.reverse).length := fun r => by
    induction r with
    | nil => rfl
    | cons c l ih => rw [List.reverse_cons, classes_snoc, motPos_snoc, List.length_append, List.length_append, ih]; cases c <;> rfl
  have := k sl.reverse
  rwa [List.reverse_reverse] at this
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.majMember
#print axioms ConPanqueque.Lift.Front.majOut
#print axioms ConPanqueque.Lift.Front.blockClasses_ok
#print axioms ConPanqueque.Lift.Front.classes_len
