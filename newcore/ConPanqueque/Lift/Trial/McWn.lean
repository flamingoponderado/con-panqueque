import ConPanqueque.Lift.Trial.McKnot

/-!
# Trial: what the table says after `whnf`

**`wn_row`**: after a run of `whnf` on `v` with the result `r`, the table `w` has the row, or `r` is `v`.
-/

namespace ConPanqueque.Lift.Stores
open NM.L2 (State K AtomOps whnf2 whnfCore2 applyAll2 rowD whnfK)
open NM (assoc)

/-- The parts of a run of two actions. -/
theorem kbind_ok {α β : Type} {x : K α} {f : α → K β} {s s2 : State} {h : List NM.L2.Hint} {b : β} {seg : List NM.L2.Snap} (e : (x >>= f) s h = .ok b s2 seg) :
    ∃ a s1 seg1 h' seg2, x s h = .ok a s1 seg1 ∧ f a s1 h' = .ok b s2 seg2 := by
  rw [NM.L2.K.bind_eq] at e; unfold NM.L2.K.bind at e
  cases c : x s h with
  | ok a s1 seg1 =>
    rw [c] at e
    simp only [] at e
    cases d : f a s1 (h.drop (NM.L2.mcount seg1)) with
    | ok b' s' seg2 => rw [d] at e; injection e with e1 e2 e3; subst e1; subst e2; exact ⟨a, s1, seg1, _, seg2, rfl, d⟩
    | out s' seg2 => rw [d] at e; exact nomatch e
    | err e' => rw [d] at e; exact nomatch e
  | out s1 seg1 => rw [c] at e; exact nomatch e
  | err e' => rw [c] at e; exact nomatch e

theorem kpure_ok {α : Type} {a b : α} {s s2 : State} {h : List NM.L2.Hint} {seg : List NM.L2.Snap} (e : (pure a : K α) s h = .ok b s2 seg) : a = b ∧ s = s2 := by
  injection e with e1 e2; exact ⟨e1, e2⟩

theorem putW_row {v r : Nat} {s s2 : State} {h : List NM.L2.Hint} {seg : List NM.L2.Snap} {u : Unit} (e : NM.L2.putW2 v r s h = .ok u s2 seg) : assoc v s2.c.t.w = some r := by
  unfold NM.L2.putW2 at e
  split at e
  · injection e with e1 e2; subst e2
    show assoc v ((v, r) :: s.c.t.w) = some r
    unfold assoc; simp
  · exact nomatch e

/-- **The row that `whnf` leaves.** -/
theorem wn_row {ops : AtomOps} {St : Nat → NM.L2.Steps} {fs fs1 : State} {v r : Nat} (h : Runs (wnR ops St v) fs r fs1) : r = v ∨ assoc v fs1.c.t.w = some r := by
  obtain ⟨N, seg, hh, -, h⟩ := h
  have h := h (N, N + 1) (Nat.le_refl _) (Nat.le_succ _) []
  unfold wnR at h
  rw [whnf2, NM.L2.K.read_bind] at h
  split at h
  · exact .inl (kpure_ok h).1.symm
  right
  unfold NM.L2.memoM2 NM.L2.getW2 at h
  rw [NM.L2.K.read_bind] at h
  cases c : assoc v fs.c.t.w with
  | some r' =>
    rw [c] at h; simp only [] at h
    obtain ⟨rfl, rfl⟩ := kpure_ok h; exact c
  | none =>
    rw [c] at h; simp only [] at h
    obtain ⟨o, s1, _, h1, _, -, h⟩ := kbind_ok h
    have put : ∀ {x : K Nat} {s : State} {h : List NM.L2.Hint} {seg : List NM.L2.Snap}, (x >>= fun r => NM.L2.putW2 v r >>= fun _ => pure r) s h = .ok r fs1 seg → assoc v fs1.c.t.w = some r := fun q => by
      obtain ⟨r', s2, _, h2, _, -, q⟩ := kbind_ok q
      obtain ⟨u, s3, _, h3, _, q1, q⟩ := kbind_ok q
      obtain ⟨rfl, rfl⟩ := kpure_ok q
      exact putW_row q1
    cases o with
    | none => exact put h
    | some r' =>
      simp only [] at h
      unfold NM.L2.memo2 at h
      rw [NM.L2.K.read_bind] at h
      cases d : assoc v s1.c.t.w with
      | some r2 =>
        rw [d] at h; simp only [] at h
        obtain ⟨rfl, rfl⟩ := kpure_ok h; exact d
      | none => rw [d] at h; exact put h
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.wn_row
