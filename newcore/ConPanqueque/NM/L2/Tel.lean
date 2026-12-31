import ConPanqueque.NM.L2.EvalN
import ConPanqueque.NM.S.InferIO

/-!
# NM/L2/Tel: several `∀`-binders at once

`tel_apply` and `infer_app` (`13_tc.pk`) do not make the types between two binders of one telescope: they collect the arguments and evaluate
the last body once (`eval_n`).  L1 goes one binder at a time.

* `keep_pi`: a body whose mask does not overflow keeps only what its `∀` keeps;
* **`trim_next`**: the frame trimmed at one binder and then at the next is the frame trimmed at the next;
* **`eval_trim`**: `eval` reads its frame through the trimming only.
-/

namespace NM
open ConLeche

theorem dummy_of {v : Val} (h : v.isDummy = true) : v = .dummy := by
  cases v <;> first | rfl | exact nomatch h

/-- A slot of a trimmed environment. -/
theorem trimGo_getD {m : Mask} : ∀ (xs : List Val) (k i : Nat),
    ((trimGo m k xs)[i]?).getD .dummy = if m.keep (k + i) then (xs[i]?).getD .dummy else .dummy
  | [], k, i => by show (none : Option Val).getD .dummy = if _ then (none : Option Val).getD .dummy else _; split <;> rfl
  | x :: xs, k, i => by
    have ih := trimGo_getD (m := m) xs (k + 1)
    have key : ∀ (y : Val) (r : List Val), ((if (r.isEmpty && y.isDummy) = true then [] else y :: r)[i]?).getD Val.dummy = ((y :: r)[i]?).getD .dummy := fun y r => by
      split
      · rename_i hc
        rw [Bool.and_eq_true, List.isEmpty_iff] at hc
        rw [hc.1, dummy_of hc.2]
        cases i <;> rfl
      · rfl
    simp only [trimGo, key]
    cases i with
    | zero => rfl
    | succ i => rw [List.getElem?_cons_succ, List.getElem?_cons_succ, ih i, show k + 1 + i = k + (i + 1) by omega]

/-- Trimming sees the kept slots only. -/
theorem trimGo_agree {m : Mask} : ∀ (xs ys : List Val) (k : Nat),
    (∀ i, m.keep (k + i) = true → (xs[i]?).getD .dummy = (ys[i]?).getD .dummy) → trimGo m k xs = trimGo m k ys
  | [], [], _, _ => rfl
  | [], y :: ys, k, h => by
    have ih := trimGo_agree (m := m) [] ys (k + 1) fun i hi => by
      have := h (i + 1) (by rw [← hi]; congr 1; omega)
      simpa using this
    have h0 := h 0
    simp only [trimGo, ← ih]
    cases hk : m.keep k with
    | false => simp [Val.isDummy]
    | true => have := h0 hk; simp at this; simp [← this, Val.isDummy]
  | x :: xs, [], k, h => by
    have ih := trimGo_agree (m := m) xs [] (k + 1) fun i hi => by
      have := h (i + 1) (by rw [← hi]; congr 1; omega)
      simpa using this
    have h0 := h 0
    simp only [trimGo, ih]
    cases hk : m.keep k with
    | false => simp [Val.isDummy]
    | true => have := h0 hk; simp at this; simp [this, Val.isDummy]
  | x :: xs, y :: ys, k, h => by
    have ih := trimGo_agree (m := m) xs ys (k + 1) fun i hi => by
      have := h (i + 1) (by rw [← hi]; congr 1; omega)
      simpa using this
    have h0 := h 0
    simp only [trimGo, ih]
    cases hk : m.keep k with
    | false => rfl
    | true => have := h0 hk; simp at this; rw [this]

theorem keep_clip_lt {m : Mask} {r i : Nat} (ho : (m.clip r).ovf = false) (h : (m.clip r).keep i = true) : i < r := by
  unfold Mask.clip at h ho
  by_cases hr : r ≤ 63
  · simp only [hr, ↓reduceIte, Mask.keep] at h
    split at h
    · rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
    · exact nomatch h
  · simp only [hr, ↓reduceIte] at h ho
    unfold Mask.keep at h
    split at h
    · omega
    · rw [ho] at h; exact nomatch h

/-- A mask that does not overflow keeps nothing above the range. -/
theorem keep_lt_rng {e : Expr} {i : Nat} (ho : (nmask e).ovf = false) (h : (nmask e).keep i = true) : i < rng e := by
  cases e with
  | bvar j =>
    simp only [nmask_bvar, Mask.bvar] at h ho
    split at h
    · simp only [Mask.keep] at h
      split at h
      · rw [Nat.testBit_shiftLeft] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        have : i - j = 0 := by
          have h2 := h.2
          rcases Nat.eq_zero_or_pos (i - j) with q | q
          · exact q
          · rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h2; exact h2
        show i < min (j + 1) 65535; omega
      · exact nomatch h
    · rename_i hj; rw [ite_eq_right hj] at ho; exact nomatch ho
  | fvar _ _ => simp [nmask, nmaskF] at h
  | sort _ => simp [nmask, nmaskF] at h
  | const _ _ => simp [nmask, nmaskF] at h
  | lit _ => simp [nmask, nmaskF] at h
  | app _ _ => exact keep_clip_lt ho h
  | lam _ _ => exact keep_clip_lt ho h
  | forallE _ _ => exact keep_clip_lt ho h
  | letE _ _ _ => exact keep_clip_lt ho h
  | proj _ _ _ => exact keep_clip_lt ho h

theorem keep_pi {ty b : Expr} {i : Nat} (ho : (nmask b).ovf = false) (h : (nmask b).keep (i + 1) = true) : (nmask (.forallE ty b)).keep i = true := by
  have hr := keep_lt_rng ho h
  have h63 : i + 1 < 63 := by
    refine Nat.lt_of_not_le fun q => ?_
    rw [Mask.keep, ite_eq_right (by omega), ho] at h; exact nomatch h
  rw [nmask_pi]
  refine Mask.keep_clip (by show i < max _ _; omega) ?_
  rw [Mask.keep_or, Mask.keep_down h (fun q => by omega) (nfar_ge b).1, Bool.or_true]

/-- An overflowing mask belongs to a large range. -/
theorem ovf_rng {e : Expr} (h : (nmask e).ovf = true) : 63 < rng e := by
  have clip : ∀ {m : Mask} {r : Nat}, (m.clip r).ovf = true → 63 < r := fun {m r} q => by
    unfold Mask.clip at q
    split at q
    · exact nomatch q
    · omega
  cases e with
  | bvar j =>
    simp only [nmask_bvar, Mask.bvar] at h
    split at h
    · exact nomatch h
    · show 63 < min (j + 1) 65535; omega
  | app _ _ => exact clip h
  | lam _ _ => exact clip h
  | forallE _ _ => exact clip h
  | letE _ _ _ => exact clip h
  | proj _ _ _ => exact clip h
  | _ => exact nomatch h

theorem keep_proj {s : Name} {j i : Nat} {e : Expr} (h : (nmask e).keep i = true) : (nmask (.proj s j e)).keep i = true := by
  cases ho : (nmask e).ovf with
  | false => exact Mask.keep_clip (r := rng e) (keep_lt_rng ho h) h
  | true =>
    have := ovf_rng ho
    show ((nmask e).clip (rng e)).keep i = true
    unfold Mask.clip
    rw [ite_eq_right (by omega)]; exact h

/-- The trimming for a node that keeps less, after one that keeps more. -/
theorem trimFor_sub {e e' : Expr} {F : Frame} (hk : ∀ i, (nmask e).keep i = true → (nmask e').keep i = true)
    (hl : e.hasLevelParam = true → e'.hasLevelParam = true) : trimFor e (trimFor e' F) = trimFor e F := by
  unfold trimFor
  dsimp only
  rw [trimGo_agree (m := nmask e) (trimGo (nmask e') 0 F.slots) F.slots 0 fun i hi => by
    rw [trimGo_getD, ite_eq_left (by rw [Nat.zero_add] at hi ⊢; exact hk i hi)]]
  cases he : e.hasLevelParam with
  | false => rfl
  | true => rw [hl he]; rfl

/-- **The next binder**: the frame of a `∀`, opened at its body, is the untrimmed frame opened at it. -/
theorem trim_next {ty b : Expr} {F : Frame} (X : Val) (ho : (nmask b).ovf = false) :
    trimFor b ⟨(trimFor (.forallE ty b) F).inst, X :: (trimFor (.forallE ty b) F).slots⟩ = trimFor b ⟨F.inst, X :: F.slots⟩ := by
  unfold trimFor
  dsimp only
  rw [trimGo_agree (m := nmask b) (X :: trimGo (nmask (.forallE ty b)) 0 F.slots) (X :: F.slots) 0 fun i hi => by
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.getElem?_cons_succ, List.getElem?_cons_succ, trimGo_getD, ite_eq_left (by rw [Nat.zero_add] at hi ⊢; exact keep_pi ho hi)]]
  cases he : b.hasLevelParam with
  | false => rfl
  | true => rw [show (Expr.forallE ty b).hasLevelParam = true by simp [Expr.hasLevelParam, he]]; rfl

theorem lookup_trim {F : Frame} {i : Nat} : (trimFor (.bvar i) F).lookup i = F.lookup i := by
  have h := trimGo_getD (m := nmask (.bvar i)) F.slots 0 i
  rw [Nat.zero_add, ite_eq_left (show (nmask (.bvar i)).keep i = true from Mask.keep_bvar i)] at h
  have g : ∀ G : Frame, G.lookup i = if ((G.slots[i]?).getD .dummy).isDummy then none else some ((G.slots[i]?).getD .dummy) := fun G => by
    unfold Frame.lookup
    cases G.slots[i]? <;> rfl
  rw [g, g]
  show (if (((trimGo _ 0 F.slots)[i]?).getD .dummy).isDummy then none else some (((trimGo _ 0 F.slots)[i]?).getD .dummy)) = _
  rw [h]

/-- **`eval` reads its frame through the trimming only.** -/
theorem eval_trim : ∀ (e : Expr) (F : Frame), eval e (trimFor e F) = eval e F
  | .bvar i, F => by simp only [eval]; exact lookup_trim
  | .fvar _ _, F => rfl
  | .sort u, F => by
    have h := instLevels_trim (.sort u) F.inst
    simp only [Expr.instantiateLevelParams, Expr.sort.injEq] at h
    simp only [eval]; exact congrArg (some ∘ Val.sort) h
  | .const c us, F => by
    have h := instLevels_trim (.const c us) F.inst
    simp only [Expr.instantiateLevelParams, Expr.const.injEq, true_and] at h
    simp only [eval]; exact congrArg (some ∘ Val.const c) h
  | .lit _, F => rfl
  | .proj s i e, F => by
    simp only [eval]
    rw [← eval_trim e (trimFor (.proj s i e) F), trimFor_sub (fun i h => keep_proj h) (fun h => h), eval_trim e F]
  | .lam ty b, F => (L2.eval_big (e := .lam ty b) trivial F).1
  | .forallE ty b, F => (L2.eval_big (e := .forallE ty b) trivial F).1
  | .letE ty v b, F => (L2.eval_big (e := .letE ty v b) trivial F).1
  | .app f a, F => (L2.eval_big (e := .app f a) trivial F).1

end NM
#print axioms NM.trim_next
#print axioms NM.eval_trim
