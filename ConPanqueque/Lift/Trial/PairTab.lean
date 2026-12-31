import ConPanqueque.Lift.Trial.InferFKnot

/-!
# Trial: the verdicts of pairs

`T_POS` and `T_NEG` hold, under an unordered pair of values, the types at which the pair was found equal, or different: one type as `type + 1` (`1` for no type), more
than one as the number of a cell (bit 31 set) whose types are in the cell and in `T_PX`.  The model keeps the list of types.  **`CellOK`**: the word answers every
question of `pair_hit` as the list does.  It does not say that the same types are stored: the program drops a type that adds no answer.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName lo32_small optW pair pair_inj pair_toNat pair_hi pair_lo IdR)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell State VOK VRec Tabs setT posHit2 negHit2)

variable {σ : Type}

/-- The entries of `pos` and `neg`. -/
abbrev PEnt := (Nat × Nat) × Option Nat

/-- A type as `pair_hit` compares it. -/
def tyP (I : IdMap) : Option Nat → W
  | none => 1
  | some t => I.V t + 1

/-- The key of an unordered pair. -/
def pkW (I : IdMap) (a b : Nat) : W := if I.V b < I.V a then pair (I.V b) (I.V a) else pair (I.V a) (I.V b)

/-- The cell of a number. -/
def pdA (q : W) : W := 150323855360 + q <<< (2 : Nat)

/-- What `pair_hit` answers from the word `p`, the word `c` of its cell, and `T_PX`. -/
def hitW (neg : Bool) (hx : W → W) (p c t : W) (none : Bool) : Bool :=
  if p = 0 then false
  else if p >>> (31 : Nat) = 0 then
    if neg then none || decide (p = t) else decide (p = 1) || decide (p = t)
  else
    if neg then none || decide (c = t) || decide (hx (pair (p &&& 2147483647) t) ≠ 0)
    else decide (c = 1) || (!none && (decide (c = t) || decide (hx (pair (p &&& 2147483647) t) ≠ 0)))

/-- What the model answers. -/
def hitL (neg : Bool) (l : List (Option Nat)) (A : Option Nat) : Bool := if neg then negHit2 l A else posHit2 l A

/-- The word `p` stands for the list `l`. -/
def CellOK (I : IdMap) (fs : State) (neg : Bool) (hx : W → W) (p c : W) (l : List (Option Nat)) : Prop :=
  ∀ A : Option Nat, (∀ t, A = some t → VOK fs t) → hitW neg hx p c (tyP I A) A.isNone = hitL neg l A

theorem pkW_comm {I : IdMap} {a b : Nat} : pkW I a b = pkW I b a := by
  unfold pkW
  by_cases h : I.V b < I.V a
  · have h' : ¬ I.V a < I.V b := by rw [BitVec.lt_def] at h ⊢; omega
    rw [ite_eq_left h, ite_eq_right h']
  · rw [ite_eq_right h]
    by_cases h' : I.V a < I.V b
    · rw [ite_eq_left h']
    · rw [ite_eq_right h', show I.V a = I.V b from BitVec.eq_of_toNat_eq (by rw [BitVec.lt_def] at h h'; omega)]

/-- The empty list. -/
theorem CellOK.empty {I : IdMap} {fs : State} {neg : Bool} {hx : W → W} {c : W} : CellOK I fs neg hx 0 c [] := fun A _ => by
  unfold hitW hitL; rw [ite_eq_left rfl]
  cases neg <;> cases A <;> rfl

/-- The first type of a pair. -/
theorem CellOK.single {I : IdMap} {fs : State} {neg : Bool} {hx : W → W} {c : W} {A : Option Nat} (hA : ∀ t, A = some t → VOK fs t)
    (hlt : ∀ B, (∀ t, B = some t → VOK fs t) → (tyP I B).toNat < 2 ^ 31 ∧ tyP I B ≠ 0)
    (hinj : ∀ B B', (∀ t, B = some t → VOK fs t) → (∀ t, B' = some t → VOK fs t) → tyP I B = tyP I B' → B = B') : CellOK I fs neg hx (tyP I A) c [A] := fun B hB => by
  obtain ⟨h1, h2⟩ := hlt A hA
  have h3 : tyP I A >>> (31 : Nat) = 0 := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (0 : W).toNat = 0 from rfl]; omega)
  have h4 : decide (tyP I A = tyP I B) = decide (A = B) := by
    by_cases e : A = B
    · rw [e]; simp
    · simp only [e, decide_false, decide_eq_false_iff_not]; exact fun q => e (hinj A B hA hB q)
  have h5 : decide (tyP I A = 1) = A.isNone := by
    cases A with
    | none => rfl
    | some t => simp only [Option.isNone_some, decide_eq_false_iff_not]; exact fun q => nomatch hinj (some t) none hA (fun _ e => nomatch e) q
  unfold hitW hitL
  rw [ite_eq_right h2, ite_eq_left h3, h4, h5]
  cases neg <;> cases A <;> cases B <;> simp [posHit2, negHit2]

/-! ### One more type -/

/-- What a type adds to the answers. -/
def oneL (neg : Bool) (A B : Option Nat) : Bool := if neg then B.isNone || decide (A = B) else A.isNone || decide (A = B)

theorem hitL_cons {neg : Bool} {A B : Option Nat} {l : List (Option Nat)} : hitL neg (A :: l) B = (oneL neg A B || hitL neg l B) := by
  unfold hitL oneL
  cases neg <;> cases A <;> cases B <;> simp [posHit2, negHit2]

/-- The types as words. -/
structure TyWs (I : IdMap) (fs : State) : Prop where
  lt : ∀ B, (∀ t, B = some t → VOK fs t) → (tyP I B).toNat < 2 ^ 31 ∧ tyP I B ≠ 0
  inj : ∀ B B', (∀ t, B = some t → VOK fs t) → (∀ t, B' = some t → VOK fs t) → tyP I B = tyP I B' → B = B'

theorem TyWs.eq {I : IdMap} {fs : State} (h : TyWs I fs) {A B : Option Nat} (hA : ∀ t, A = some t → VOK fs t) (hB : ∀ t, B = some t → VOK fs t) : (tyP I A = tyP I B) = (A = B) :=
  propext ⟨h.inj A B hA hB, fun e => by rw [e]⟩

theorem TyWs.one {I : IdMap} {fs : State} (h : TyWs I fs) {A : Option Nat} (hA : ∀ t, A = some t → VOK fs t) : A.isNone = decide (tyP I A = 1) := by
  cases A with
  | none => rfl
  | some t => exact (decide_eq_false fun q => nomatch h.inj (some t) none hA (fun _ e => nomatch e) q).symm

/-- `oneL` on words. -/
theorem TyWs.oneW {I : IdMap} {fs : State} (h : TyWs I fs) {neg : Bool} {A B : Option Nat} (hA : ∀ t, A = some t → VOK fs t) (hB : ∀ t, B = some t → VOK fs t) :
    oneL neg A B = if neg then decide (tyP I B = 1) || decide (tyP I A = tyP I B) else decide (tyP I A = 1) || decide (tyP I A = tyP I B) := by
  unfold oneL; rw [h.one hA, h.one hB]; simp only [h.eq hA hB]

theorem CellOK.cons {I : IdMap} {fs : State} {neg : Bool} {hx hx' : W → W} {p p' c c' : W} {l : List (Option Nat)} (h : CellOK I fs neg hx p c l) (hT : TyWs I fs) {A : Option Nat} (hA : ∀ t, A = some t → VOK fs t)
    (hh : ∀ u : W, u ≠ 0 → u.toNat < 2 ^ 31 → hitW neg hx' p' c' u (decide (u = 1)) =
      ((if neg then decide (u = 1) || decide (tyP I A = u) else decide (tyP I A = 1) || decide (tyP I A = u)) || hitW neg hx p c u (decide (u = 1)))) : CellOK I fs neg hx' p' c' (A :: l) := fun B hB => by
  rw [hitL_cons, ← h B hB, hT.oneW hA hB, hT.one hB]
  exact hh _ (hT.lt B hB).2 (hT.lt B hB).1

section
variable {neg : Bool} {hx : W → W} {p c t u : W}

/-- The word that decides: the entry itself, or what its cell holds. -/
def cellW (p c : W) : W := if p >>> (31 : Nat) = 0 then p else c

/-- The type is there already. -/
theorem hitW_same (hp : p ≠ 0) (hc : cellW p c = t) : hitW neg hx p c u (decide (u = 1)) =
    ((if neg then decide (u = 1) || decide (t = u) else decide (t = 1) || decide (t = u)) || hitW neg hx p c u (decide (u = 1))) := by
  subst hc; unfold hitW cellW
  rw [ite_eq_right hp]
  by_cases h : p >>> (31 : Nat) = 0 <;> simp only [h, ite_true, ite_false] <;> cases neg <;> simp <;> grind

/-- `different` at no type adds nothing. -/
theorem hitW_negNone (hp : p ≠ 0) : hitW true hx p c u (decide (u = 1)) = ((if true then decide (u = 1) || decide ((1 : W) = u) else decide ((1 : W) = 1) || decide ((1 : W) = u)) || hitW true hx p c u (decide (u = 1))) := by
  unfold hitW; rw [ite_eq_right hp]
  by_cases h : p >>> (31 : Nat) = 0 <;> simp only [h, ite_true, ite_false] <;> simp <;> grind

/-- `equal` at no type is all answers. -/
theorem hitW_posAll (hp : p ≠ 0) (hc : cellW p c = 1) : hitW false hx p c u (decide (u = 1)) = true := by
  unfold hitW; unfold cellW at hc; rw [ite_eq_right hp]
  by_cases h : p >>> (31 : Nat) = 0 <;> simp only [h, ite_true, ite_false] at hc ⊢ <;> simp [hc]

/-- A single word is replaced: `equal` at no type. -/
theorem hitW_posOne : hitW false hx 1 c u (decide (u = 1)) = true := hitW_posAll (by decide) (by unfold cellW; rfl)

/-- `different` at no type gives way to a type. -/
theorem hitW_negRepl (hp : p ≠ 0) (hc : cellW p c = 1) (ht : t ≠ 0) (ht31 : t >>> (31 : Nat) = 0) :
    (p >>> (31 : Nat) = 0 → ∀ c', hitW true hx t c' u (decide (u = 1)) = ((decide (u = 1) || decide (t = u)) || hitW true hx p c u (decide (u = 1)))) ∧
    (p >>> (31 : Nat) ≠ 0 → hitW true hx p t u (decide (u = 1)) = ((decide (u = 1) || decide (t = u)) || hitW true hx p c u (decide (u = 1)))) := by
  unfold cellW at hc
  refine ⟨fun h c' => ?_, fun h => ?_⟩
  · rw [ite_eq_left h] at hc; subst hc
    unfold hitW; rw [ite_eq_right ht, ite_eq_left ht31, ite_eq_right hp, ite_eq_left h]; simp <;> grind
  · rw [ite_eq_right h] at hc; subst hc
    unfold hitW; rw [ite_eq_right hp, ite_eq_right h]; simp <;> grind

/-- A second type under a cell: `hx'` has one entry more. -/
theorem hitW_more {hx' : W → W} (hp : p ≠ 0) (h : p >>> (31 : Nat) ≠ 0) (hc : c ≠ 1) (ht : t ≠ 1 ∨ neg = true)
    (hh : hx' (pair (p &&& 2147483647) u) ≠ 0 ↔ (u = t ∨ hx (pair (p &&& 2147483647) u) ≠ 0)) :
    hitW neg hx' p c u (decide (u = 1)) = ((if neg then decide (u = 1) || decide (t = u) else decide (t = 1) || decide (t = u)) || hitW neg hx p c u (decide (u = 1))) := by
  have e : decide (hx' (pair (p &&& 2147483647) u) ≠ 0) = (decide (t = u) || decide (hx (pair (p &&& 2147483647) u) ≠ 0)) := by
    rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, hh]
    exact or_congr ⟨Eq.symm, Eq.symm⟩ Iff.rfl
  unfold hitW; rw [ite_eq_right hp, ite_eq_right h, e]
  simp only [hp, h, ite_false]
  cases neg <;> simp at ht ⊢ <;> grind

/-- A single word becomes a cell without types of its own in `T_PX`. -/
theorem hitW_cell {q : W} (hp : p ≠ 0) (h : p >>> (31 : Nat) = 0) (hq : q ≠ 0) (hq' : q >>> (31 : Nat) ≠ 0) (hf : hx (pair (q &&& 2147483647) u) = 0) (hc : p ≠ 1 ∨ neg = true) :
    hitW neg hx q p u (decide (u = 1)) = hitW neg hx p c u (decide (u = 1)) := by
  unfold hitW; rw [ite_eq_right hp, ite_eq_left h, ite_eq_right hq, ite_eq_right hq', hf]
  cases neg <;> simp at hc ⊢ <;> grind
end

/-! ### The lists as words -/

/-- What a list of type words answers. -/
def hitWL (neg : Bool) (l : List W) (u : W) : Bool := if neg then (decide (u = 1) && !l.isEmpty) || l.any (fun w => decide (w = u)) else l.any fun w => decide (w = 1) || decide (w = u)

theorem hitWL_cons {neg : Bool} {t u : W} {l : List W} : hitWL neg (t :: l) u = ((if neg then decide (u = 1) || decide (t = u) else decide (t = 1) || decide (t = u)) || hitWL neg l u) := by
  unfold hitWL
  cases neg
  · simp only [Bool.false_eq_true, ite_false, List.any_cons]
  · simp only [ite_true, List.any_cons, List.isEmpty_cons, Bool.not_false, Bool.and_true]
    cases decide (u = 1) <;> cases decide (t = u) <;> cases l.isEmpty <;> cases l.any (fun w => decide (w = u)) <;> rfl

/-- The types stored under a key, as words. -/
def wordsOf (I : IdMap) : List PEnt → W → List W
  | [], _ => []
  | p :: l, k => if pkW I p.1.1 p.1.2 = k then tyP I p.2 :: wordsOf I l k else wordsOf I l k

theorem wordsOf_congr {I I' : IdMap} {k : W} : ∀ {l : List PEnt}, (∀ p ∈ l, I'.V p.1.1 = I.V p.1.1 ∧ I'.V p.1.2 = I.V p.1.2 ∧ ∀ t, p.2 = some t → I'.V t = I.V t) → wordsOf I' l k = wordsOf I l k
  | [], _ => rfl
  | p :: l, h => by
    obtain ⟨h1, h2, h3⟩ := h p List.mem_cons_self
    have e1 : pkW I' p.1.1 p.1.2 = pkW I p.1.1 p.1.2 := by unfold pkW; rw [h1, h2]
    have e2 : tyP I' p.2 = tyP I p.2 := by
      cases q : p.2 with
      | none => rfl
      | some t => exact congrArg (· + 1) (h3 t q)
    unfold wordsOf; rw [e1, e2, wordsOf_congr fun q hq => h q (List.mem_cons_of_mem _ hq)]
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.CellOK.single
#print axioms ConPanqueque.Lift.Stores.hitW_more
#print axioms ConPanqueque.Lift.Stores.hitW_cell
