import ConPanqueque.Lift.Trial.BkSh

/-!
# Trial: groups by counting

`f j` is the group of the element `j`.  **`gpu f n m`**: the elements below `n` of the group `m`; **`gpo f n m`**: how many there are in the groups before `m`.  **`BlE.grp_eq`**: con-leche's groups of constructors are these.
-/

namespace ConPanqueque.Lift.Front
open ConLeche

def gpu (f : Nat → Option Nat) (n m : Nat) : List Nat := (List.range n).filter fun j => f j == some m

def gpo (f : Nat → Option Nat) (n : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => gpo f n m + (gpu f n m).length

variable {f : Nat → Option Nat} {n m : Nat}

theorem gpu_succ : gpu f (n + 1) m = gpu f n m ++ if f n = some m then [n] else [] := by
  unfold gpu
  rw [List.range_succ, List.filter_append]
  congr 1
  by_cases h : f n = some m
  · rw [ite_eq_left h]; simp [h]
  · rw [ite_eq_right h]; simp [h]

theorem gpu_len_succ : (gpu f (n + 1) m).length = (gpu f n m).length + if f n = some m then 1 else 0 := by
  rw [gpu_succ, List.length_append]; congr 1; split <;> rfl

theorem gpu_pre {j : Nat} (h : j ≤ n) : gpu f j m <+: gpu f n m := by
  induction n with
  | zero => rw [Nat.le_zero.1 h]; exact List.prefix_refl _
  | succ n ih =>
    by_cases c : j = n + 1
    · rw [c]; exact List.prefix_refl _
    · exact (ih (by omega)).trans (by rw [gpu_succ]; exact List.prefix_append _ _)

theorem gpu_le {j : Nat} (h : j ≤ n) : (gpu f j m).length ≤ (gpu f n m).length := (gpu_pre h).length_le

theorem gpu_lt {j : Nat} (h : j < n) (e : f j = some m) : (gpu f j m).length < (gpu f n m).length := by
  have := gpu_le (f := f) (m := m) (show j + 1 ≤ n from h)
  rw [gpu_len_succ, ite_eq_left e] at this; omega

theorem gpo_succ : gpo f (n + 1) m = gpo f n m + if ∃ i, i < m ∧ f n = some i then 1 else 0 := by
  induction m with
  | zero => rw [ite_eq_right fun ⟨i, h, _⟩ => absurd h (Nat.not_lt_zero _)]; rfl
  | succ m ih =>
    rw [gpo, gpo, ih, gpu_len_succ]
    by_cases h : f n = some m
    · rw [ite_eq_left h, ite_eq_right, ite_eq_left ⟨m, Nat.lt_succ_self _, h⟩]
      · omega
      · rintro ⟨i, h1, h2⟩
        rw [h] at h2; have := Option.some.inj h2; omega
    · rw [ite_eq_right h]
      by_cases h2 : ∃ i, i < m ∧ f n = some i
      · rw [ite_eq_left h2, ite_eq_left (by obtain ⟨i, a, b⟩ := h2; exact ⟨i, by omega, b⟩)]; omega
      · have h5 : ¬ ∃ i, i < m + 1 ∧ f n = some i := by
          rintro ⟨i, h3, h4⟩
          by_cases c : i = m
          · subst c; exact h h4
          · exact h2 ⟨i, by omega, h4⟩
        rw [ite_eq_right h2, ite_eq_right h5]; omega

theorem gpo_le : gpo f n m ≤ n := by
  induction n with
  | zero => induction m with
    | zero => exact Nat.le_refl _
    | succ m ih => rw [gpo]; exact ih
  | succ n ih => rw [gpo_succ]; split <;> omega

theorem gpo_mono {m' : Nat} (h : m < m') : gpo f n m + (gpu f n m).length ≤ gpo f n m' := by
  induction m' with
  | zero => omega
  | succ k ih =>
    rw [gpo]
    by_cases c : m = k
    · subst c; exact Nat.le_refl _
    · have := ih (by omega); omega

/-- Different places are for different elements. -/
theorem gpo_ne {m' a b : Nat} (h : m ≠ m') (ha : a < (gpu f n m).length) (hb : b < (gpu f n m').length) : gpo f n m + a ≠ gpo f n m' + b := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have := gpo_mono (f := f) (n := n) h; omega
  · have := gpo_mono (f := f) (n := n) h; omega

theorem gpo_lt {m' a : Nat} (h : m < m') (ha : a < (gpu f n m).length) : gpo f n m + a < gpo f n m' := by
  have := gpo_mono (f := f) (n := n) h; omega

theorem gpu_all (h : ∀ j, j < n → f j = some m) : gpu f n m = List.range n := List.filter_eq_self.2 fun j hj => beq_iff_eq.2 (h j (List.mem_range.1 hj))

namespace BlE
/-- The group of a constructor: with one member it is asked for nothing. -/
def gm (B : BlE) (j : Nat) : Option Nat := if B.tys.length = 1 then some 0 else B.cm j

theorem grp_eq {B : BlE} {m : Nat} (hm : m < B.tys.length) : B.grp m = gpu B.gm B.cts.length m := by
  unfold grp gpu gm
  refine List.filter_congr fun j _ => ?_
  by_cases h : B.tys.length = 1
  · obtain rfl : m = 0 := by omega
    rw [ite_eq_left h, h]; rfl
  · rw [ite_eq_right h, beq_eq_false_iff_ne.2 h, Bool.false_or]

theorem cm_lt {B : BlE} {j m : Nat} (h : B.cm j = some m) : m < B.tys.length := by
  have e : B.names.length = B.tys.length := List.length_map _
  rw [← e]
  unfold cm ctorMember? at h
  cases hs : (B.ctv j).1.type.stripPis (B.np + (B.ctv j).2) with
  | none => rw [hs] at h; exact nomatch h
  | some r =>
    rw [hs] at h
    have key : ∀ e : Expr, memberIdxAt? B.names (B.lps.map .param) e = some m → m < B.names.length := by
      intro e q
      cases e with
      | const n us =>
        unfold memberIdxAt? at q; dsimp only at q
        by_cases c : (us == B.lps.map .param) = true
        · rw [ite_eq_left c] at q; exact (List.findIdx?_eq_some_iff_getElem.1 q).1
        · rw [ite_eq_right c] at q; exact nomatch q
      | _ => exact nomatch q
    exact key _ h
end BlE
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.gpo_le
#print axioms ConPanqueque.Lift.Front.BlE.cm_lt
