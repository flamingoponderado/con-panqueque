import ConPanqueque.Lift.Ast

/-!
# Lift kit, part 9: normalising `den` of a concrete body

`F_unfold` gives a function of the program the form `retS (den C (F C P) params body args)`.
Rewriting with the equations of `den`, `evalE`, `idx` and the lemmas below, in that order and
with nothing else (`lift_norm`), turns it into a term of the `PM` combinators in which

* names are gone (`idx` is computed: the only place where two names are compared);
* locals are the entries of explicit lists as long as control is straight-line, and
  `vs.getD i 0` after a join (an `if` whose two branches both fall through, a loop);
* expressions without a load are plain `BitVec` terms; expressions with loads, variable shift
  amounts or anything else that can fault stay in `Option`, under `PM.ev`;
* calls are `PM.call (g C args) …` for the lifted callee `g` (through the lemmas `F_g`).
-/

namespace ConPanqueque.Lift
open Flapjack Flapjack.Pancake.PanLang Flapjack.Compiler.Encoders.Asm

variable {σ : Type}

theorem ev_pure {α β : Type} (v : α) (k : α → PM σ β) : PM.ev (fun _ => some v) k = k v := rfl

theorem unpush_eq (ns : List MlS) (x : MlS) (vs : List W) :
    unpush ns x vs = match idx ns x with
      | some i => fun vs' => vs'.tail.set i (vs.getD i 0)
      | none => List.tail := by
  funext vs'; unfold unpush; cases idx ns x <;> rfl

theorem wop_add (a b : W) : wordOpHOL .add [a, b] = some (a + b) := by simp [wordOpHOL, wordOp]
theorem wop_add3 (a b c : W) : wordOpHOL .add [a, b, c] = some (a + b + c) := by
  simp [wordOpHOL, wordOp, BitVec.add_assoc]
theorem wop_add4 (a b c d : W) : wordOpHOL .add [a, b, c, d] = some (a + b + c + d) := by
  simp [wordOpHOL, wordOp, BitVec.add_assoc]
theorem wop_sub (a b : W) : wordOpHOL .sub [a, b] = some (a - b) := by simp [wordOpHOL, wordOp]
theorem wop_and (a b : W) : wordOpHOL .and [a, b] = some (a &&& b) := by
  simp [wordOpHOL, wordOp]
  have h : (18446744073709551615#64 : W) = BitVec.allOnes 64 := by decide
  show a &&& (b &&& 18446744073709551615#64) = a &&& b
  rw [h, BitVec.and_allOnes]
theorem wop_or (a b : W) : wordOpHOL .or [a, b] = some (a ||| b) := by
  simp [wordOpHOL, wordOp]
  show a ||| (b ||| 0#64) = a ||| b
  rw [BitVec.or_zero]
theorem wop_xor (a b : W) : wordOpHOL .xor [a, b] = some (a ^^^ b) := by
  simp [wordOpHOL, wordOp]
theorem wop_and3 (a b c : W) : wordOpHOL .and [a, b, c] = some (a &&& b &&& c) := by
  have h : wordOpHOL .and [a, b, c] = some (a &&& (b &&& (c &&& BitVec.allOnes 64))) := by
    simp [wordOpHOL, wordOp]; rfl
  rw [h, BitVec.and_allOnes, BitVec.and_assoc]
theorem wop_add5 (a b c d e : W) :
    wordOpHOL .add [a, b, c, d, e] = some (a + b + c + d + e) := by
  simp [wordOpHOL, wordOp, BitVec.add_assoc]
theorem wop_xor3 (a b c : W) : wordOpHOL .xor [a, b, c] = some (a ^^^ b ^^^ c) := by
  simp [wordOpHOL, wordOp, BitVec.xor_assoc]
theorem wop_xor4 (a b c d : W) : wordOpHOL .xor [a, b, c, d] = some (a ^^^ b ^^^ c ^^^ d) := by
  simp [wordOpHOL, wordOp, BitVec.xor_assoc]
theorem wop_xor5 (a b c d e : W) :
    wordOpHOL .xor [a, b, c, d, e] = some (a ^^^ b ^^^ c ^^^ d ^^^ e) := by
  simp [wordOpHOL, wordOp, BitVec.xor_assoc]
theorem wop_or3 (a b c : W) : wordOpHOL .or [a, b, c] = some (a ||| b ||| c) := by
  simp [wordOpHOL, wordOp, BitVec.or_assoc]
  show a ||| (b ||| (c ||| 0#64)) = a ||| (b ||| c)
  rw [BitVec.or_zero]
theorem wop_or4 (a b c d : W) : wordOpHOL .or [a, b, c, d] = some (a ||| b ||| c ||| d) := by
  simp [wordOpHOL, wordOp, BitVec.or_assoc]
  show a ||| (b ||| (c ||| (d ||| 0#64))) = a ||| (b ||| (c ||| d))
  rw [BitVec.or_zero]
theorem pop_mul (a b : W) : panOpHOL .mul [a, b] = some (a * b) := rfl

theorem sh_lsl (x : W) (n : Nat) :
    wordShiftHOL .lsl x n = if n < 64 then some (x <<< n) else none := by
  unfold wordShiftHOL; by_cases h : n < 64
  · have : ¬ (n ≠ 0 ∧ 64 ≤ n) := by omega
    simp [h, this]
  · by_cases h0 : n = 0
    · omega
    · have : n ≠ 0 ∧ 64 ≤ n := by omega
      simp [h, this]
theorem sh_lsr (x : W) (n : Nat) :
    wordShiftHOL .lsr x n = if n < 64 then some (x >>> n) else none := by
  unfold wordShiftHOL; by_cases h : n < 64
  · have : ¬ (n ≠ 0 ∧ 64 ≤ n) := by omega
    simp [h, this]
  · by_cases h0 : n = 0
    · omega
    · have : n ≠ 0 ∧ 64 ≤ n := by omega
      simp [h, this]

theorem cmp_eq (x y : W) : wordCmpHOL .equal x y = decide (x = y) := by
  unfold wordCmpHOL; by_cases h : x = y <;> simp [h]
theorem cmp_ne (x y : W) : wordCmpHOL .notEqual x y = decide (x ≠ y) := by
  unfold wordCmpHOL; by_cases h : x = y <;> simp [h]
theorem cmp_lo (x y : W) : wordCmpHOL .lower x y = decide (x < y) := rfl
theorem cmp_nlo (x y : W) : wordCmpHOL .notLower x y = decide (y ≤ x) := by
  unfold wordCmpHOL; by_cases h : x < y
  · simp [h, BitVec.not_le.mpr h]
  · simp [h, BitVec.not_lt.mp h]

/-- A comparison used as a condition.  (The instance is a parameter: rewriting leaves the
original one in place.) -/
theorem ite_cmp {γ : Type} (c : Prop) [Decidable c] (i : Decidable (decide c = true)) (a b : γ) :
    (if (@ite W (decide c = true) i 1 0) = 0 then a else b) = if c then b else a := by
  by_cases h : c <;> simp [h]

/-- The value of a comparison. -/
theorem val_cmp (c : Prop) [Decidable c] (i : Decidable (decide c = true)) :
    @ite W (decide c = true) i 1 0 = if c then 1 else 0 := by
  by_cases h : c <;> simp [h]

theorem ite_val {γ : Type} (c : Prop) [Decidable c] (a b : γ) :
    (if (if c then (1 : W) else 0) = 0 then a else b) = if c then b else a := by
  by_cases h : c <;> simp [h]

theorem retS_upd (f : (W → W) → Option (W → W)) (m : PM σ SR) :
    PM.retS (PM.upd f m) = PM.upd f (PM.retS m) := by
  funext s; simp only [PM.retS, PM.upd]; cases f s.mem <;> rfl

/-! ### Expression steps: one `PM.ev` per read of the state -/

theorem ev_bind {α β γ : Type} (f : St σ → Option α) (g : St σ → α → Option β) (k : β → PM σ γ) :
    PM.ev (fun s => (f s).bind (g s)) k = PM.ev f fun y => PM.ev (fun s => g s y) k := by
  funext s; simp only [PM.ev]; cases f s <;> rfl

theorem ev_ite {α β : Type} (c : Prop) [Decidable c] (a : α) (k : α → PM σ β) :
    PM.ev (fun _ => if c then some a else none) k = if c then k a else PM.fault := by
  by_cases h : c
  · simp [h, ev_pure]
  · simp only [h, ite_false]; rfl

/-! ### Straight-line code: `seqS`, `popS`, `retS` move inwards -/

theorem seqS_norm (vs : List W) (k : List W → PM σ SR) : PM.seqS (PM.pure (.norm vs)) k = k vs := rfl
theorem seqS_retv (w : W) (k : List W → PM σ SR) :
    PM.seqS (PM.pure (.retv w)) k = PM.pure (.retv w) := rfl
theorem seqS_brk (vs : List W) (k : List W → PM σ SR) :
    PM.seqS (PM.pure (.brk vs)) k = PM.pure (.brk vs) := rfl
theorem seqS_cont (vs : List W) (k : List W → PM σ SR) :
    PM.seqS (PM.pure (.cont vs)) k = PM.pure (.cont vs) := rfl
theorem seqS_throw (i : MlS) (w : W) (k : List W → PM σ SR) :
    PM.seqS (PM.throw i w) k = PM.throw i w := rfl
theorem seqS_fault (k : List W → PM σ SR) : PM.seqS PM.fault k = PM.fault := rfl
theorem seqS_ev {α : Type} (f : St σ → Option α) (g : α → PM σ SR) (k : List W → PM σ SR) :
    PM.seqS (PM.ev f g) k = PM.ev f fun v => PM.seqS (g v) k := by
  funext s; simp only [PM.seqS, PM.ev]; cases f s <;> rfl
theorem seqS_upd (f : (W → W) → Option (W → W)) (m : PM σ SR) (k : List W → PM σ SR) :
    PM.seqS (PM.upd f m) k = PM.upd f (PM.seqS m k) := by
  funext s; simp only [PM.seqS, PM.upd]; cases f s.mem <;> rfl
/-- `m` never falls through: it returns, raises, or faults. -/
def NoFall (m : PM σ SR) : Prop := ∀ k, PM.seqS m k = m

theorem noFall_retv (w : W) : NoFall (σ := σ) (PM.pure (.retv w)) = True :=
  eq_true fun _ => rfl
theorem noFall_throw (i : MlS) (w : W) : NoFall (σ := σ) (PM.throw i w) = True :=
  eq_true fun _ => rfl
theorem noFall_fault : NoFall (σ := σ) PM.fault = True := eq_true fun _ => rfl
theorem noFall_ev {α : Type} (f : St σ → Option α) (g : α → PM σ SR) (h : ∀ v, NoFall (g v)) :
    NoFall (PM.ev f g) = True :=
  eq_true fun k => by rw [seqS_ev]; congr 1; funext v; exact h v k
theorem noFall_upd (f : (W → W) → Option (W → W)) (m : PM σ SR) (h : NoFall m) :
    NoFall (PM.upd f m) = True :=
  eq_true fun k => by rw [seqS_upd, h k]
theorem noFall_ite (c : Prop) [Decidable c] (a b : PM σ SR) (ha : NoFall a) (hb : NoFall b) :
    NoFall (if c then a else b) = True :=
  eq_true fun k => by by_cases h : c <;> simp [h, ha k, hb k]
theorem noFall_call (m : PM σ W) (r : W → PM σ SR) (e : MlS → W → PM σ SR)
    (hr : ∀ w, NoFall (r w)) (he : ∀ i w, NoFall (e i w)) : NoFall (PM.call m r e) = True :=
  eq_true fun k => by
    funext s
    simp only [PM.seqS, PM.call]
    by_cases hc : s.clock = 0
    · simp [hc]
    · simp only [hc, ite_false]
      cases hm : m s.dec with
      | ret w s' => exact congrFun (hr w k) s'
      | exn i w s' => exact congrFun (he i w k) s'
      | timeout s' => rfl
      | final ev s' => rfl
      | fault => rfl
theorem noFall_throw' : (∀ (i : MlS) (w : W), NoFall (σ := σ) (PM.throw i w)) = True :=
  eq_true fun _ _ _ => rfl

/-- `if c { return … } rest`: the continuation goes to the branch that falls through only. -/
theorem seqS_ite_left (c : Prop) [Decidable c] (a b : PM σ SR) (k : List W → PM σ SR)
    (h : NoFall a) : PM.seqS (if c then a else b) k = if c then a else PM.seqS b k := by
  by_cases hc : c <;> simp [hc, h k]
theorem seqS_ite_right (c : Prop) [Decidable c] (a b : PM σ SR) (k : List W → PM σ SR)
    (h : NoFall b) : PM.seqS (if c then a else b) k = if c then PM.seqS a k else b := by
  by_cases hc : c <;> simp [hc, h k]

theorem popS_norm (f : List W → List W) (vs : List W) :
    PM.popS (σ := σ) f (PM.pure (.norm vs)) = PM.pure (.norm (f vs)) := rfl
theorem popS_brk (f : List W → List W) (vs : List W) :
    PM.popS (σ := σ) f (PM.pure (.brk vs)) = PM.pure (.brk (f vs)) := rfl
theorem popS_cont (f : List W → List W) (vs : List W) :
    PM.popS (σ := σ) f (PM.pure (.cont vs)) = PM.pure (.cont (f vs)) := rfl
theorem popS_retv (f : List W → List W) (w : W) :
    PM.popS (σ := σ) f (PM.pure (.retv w)) = PM.pure (.retv w) := rfl
theorem popS_throw (f : List W → List W) (i : MlS) (w : W) :
    PM.popS (σ := σ) f (PM.throw i w) = PM.throw i w := rfl
theorem popS_fault (f : List W → List W) : PM.popS (σ := σ) f PM.fault = PM.fault := rfl
theorem popS_ev {α : Type} (h : List W → List W) (f : St σ → Option α) (g : α → PM σ SR) :
    PM.popS h (PM.ev f g) = PM.ev f fun v => PM.popS h (g v) := by
  funext s; simp only [PM.popS, PM.ev]; cases f s <;> rfl
theorem popS_upd (h : List W → List W) (f : (W → W) → Option (W → W)) (m : PM σ SR) :
    PM.popS h (PM.upd f m) = PM.upd f (PM.popS h m) := by
  funext s; simp only [PM.popS, PM.upd]; cases f s.mem <;> rfl
theorem popS_ite (h : List W → List W) (c : Prop) [Decidable c] (a b : PM σ SR) :
    PM.popS h (if c then a else b) = if c then PM.popS h a else PM.popS h b := by
  by_cases hc : c <;> simp [hc]

theorem retS_retv (w : W) : PM.retS (σ := σ) (PM.pure (.retv w)) = PM.pure w := rfl
theorem retS_throw (i : MlS) (w : W) : PM.retS (σ := σ) (PM.throw i w) = PM.throw i w := rfl
theorem retS_fault : PM.retS (σ := σ) PM.fault = PM.fault := rfl
theorem retS_ev {α : Type} (f : St σ → Option α) (g : α → PM σ SR) :
    PM.retS (PM.ev f g) = PM.ev f fun v => PM.retS (g v) := by
  funext s; simp only [PM.retS, PM.ev]; cases f s <;> rfl
theorem retS_ite (c : Prop) [Decidable c] (a b : PM σ SR) :
    PM.retS (if c then a else b) = if c then PM.retS a else PM.retS b := by
  by_cases hc : c <;> simp [hc]
theorem retS_popS (f : List W → List W) (m : PM σ SR) : PM.retS (PM.popS f m) = PM.retS m := by
  funext s; simp only [PM.retS, PM.popS]
  rcases m s with ⟨(vs' | vs' | vs' | w), s'⟩ | ⟨id, w, s'⟩ | s' | ⟨ev, s'⟩ | _ <;> rfl

theorem onRet_tail (ns : List MlS) (vs : List W) :
    onRet (σ := σ) ns vs none = fun w => PM.pure (.retv w) := by funext w; rfl
theorem onRet_alone (ns : List MlS) (vs : List W) :
    onRet (σ := σ) ns vs (some none) = fun _ => PM.pure (.norm vs) := by funext w; rfl
theorem onRet_assign (ns : List MlS) (vs : List W) (k : VarKind) (x : MlS) :
    onRet (σ := σ) ns vs (some (some (k, x))) =
      fun w => setL ns x vs w fun vs' => PM.pure (.norm vs') := by funext w; rfl

theorem getD_set_other (vs : List W) (i j : Nat) (w : W) (h : i ≠ j) :
    (vs.set i w).getD j 0 = vs.getD j 0 := getD_set_ne vs i j w h

theorem popS_popS (f g : List W → List W) (m : PM σ SR) :
    PM.popS f (PM.popS g m) = PM.popS (fun vs => f (g vs)) m := by
  funext s; simp only [PM.popS]
  rcases m s with ⟨(vs' | vs' | vs' | w), s'⟩ | ⟨id, w, s'⟩ | s' | ⟨ev, s'⟩ | _ <;> rfl
/-- The rewriting that normalises `den` of a concrete body. The arguments are the definitions
of the function and its body, and the lemmas `F_g` of its callees. -/
macro "lift_norm" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (config := { decide := true, maxDischargeDepth := 8, maxSteps := 4000000, implicitDefEqProofs := false }) only [den, evalE, evalEs, look, idx, setL, onRet_tail, onRet_alone, onRet_assign,
      getD_set_other,
      unpush_eq, ev_pure, wop_add, wop_add3, wop_add4, wop_add5, wop_sub, wop_and, wop_and3, wop_or, wop_xor, wop_xor3, wop_xor4, wop_xor5, wop_or3, wop_or4, pop_mul, sh_lsl, sh_lsr,
      cmp_eq, cmp_ne, cmp_lo, cmp_nlo, ite_cmp, ev_bind, ev_ite,
      seqS_norm, seqS_retv, seqS_brk, seqS_cont, seqS_throw, seqS_fault, seqS_ev, seqS_upd,
      seqS_ite_left, seqS_ite_right, noFall_retv, noFall_throw, noFall_fault, noFall_ev,
      noFall_upd, noFall_ite, noFall_call, noFall_throw', implies_true,
      popS_norm, popS_brk, popS_cont, popS_retv, popS_throw, popS_fault, popS_ev, popS_upd,
      popS_ite, retS_retv, retS_throw, retS_fault, retS_ev, retS_ite, retS_popS, retS_upd, popS_popS, val_cmp, ite_val,
      Option.map_some, Option.map_none, Option.bind_some, Option.bind_none,
      List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ,
      List.tail_cons, ite_true, ite_false, Nat.reduceAdd, Nat.reduceLT, BitVec.toNat_ofNat,
      Nat.reducePow, Nat.reduceMod, BitVec.reduceToNat, $ts,*])

end ConPanqueque.Lift
