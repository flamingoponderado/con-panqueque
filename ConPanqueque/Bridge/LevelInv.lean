import ConRon.Bridge.Checker.Readback
import ConRon.Bridge.Checker.Inv
import ConRon.Bridge.EnvDenote
import ConRon.Bridge.Specs

/-! # The level tier's view inversions

The arena bridge's lemmas about reading a level, a name list or a level list back from its handle.  They came
from `ConRon/Bridge/Checker/Canon.lean`, which upstream dropped with the pinned-block comparison; its
`Readback.lean` keeps the others we use. -/

open ConLeche ConRon.Arena

namespace ConRon.Bridge

theorem denoteL_zero_inv {st : LStore} (hwf : LStoreWF st) {i : LIdx}
    {x : Level} (hv : st.view i = some .zero) (hd : denoteL st i = some x) :
    x = .zero := by
  rw [denoteL_view_eq hwf hv, denoteLView] at hd; exact (Option.some.inj hd).symm

theorem denoteL_succ_inv {st : LStore} (hwf : LStoreWF st) {i a : LIdx}
    {x : Level} (hv : st.view i = some (.succ a)) (hd : denoteL st i = some x) :
    ∃ p, x = .succ p ∧ denoteL st a = some p := by
  rw [denoteL_view_eq hwf hv, denoteLView, Option.map_eq_some_iff] at hd
  obtain ⟨p, hp, rfl⟩ := hd; exact ⟨p, rfl, hp⟩

theorem denoteL_max_inv {st : LStore} (hwf : LStoreWF st) {i a b : LIdx}
    {x : Level} (hv : st.view i = some (.max a b))
    (hd : denoteL st i = some x) :
    ∃ p q, x = .max p q ∧ denoteL st a = some p ∧ denoteL st b = some q := by
  rw [denoteL_view_eq hwf hv, denoteLView, opt2_eq_some_iff] at hd
  obtain ⟨p, q, hp, hq, rfl⟩ := hd; exact ⟨p, q, rfl, hp, hq⟩

theorem denoteL_imax_inv {st : LStore} (hwf : LStoreWF st) {i a b : LIdx}
    {x : Level} (hv : st.view i = some (.imax a b))
    (hd : denoteL st i = some x) :
    ∃ p q, x = .imax p q ∧ denoteL st a = some p ∧ denoteL st b = some q := by
  rw [denoteL_view_eq hwf hv, denoteLView, opt2_eq_some_iff] at hd
  obtain ⟨p, q, hp, hq, rfl⟩ := hd; exact ⟨p, q, rfl, hp, hq⟩

/-- con-leche: none — a name-handle list's `i`-th handle denotes the denoted
list's `i`-th name.  (`Bridge/Rel.lean` has the same three lines for `denoteE`
and `denoteL`; the name tier's copy is wanted only here.) -/
theorem denoteNList_get {ns : NStore} :
    ∀ (hs : List NIdx) (xs : List ConLeche.Name),
      Frontend.denoteNList ns hs = some xs → ∀ (i : Nat) (hi : i < hs.length),
        ∃ (hx : i < xs.length), denoteN ns hs[i] = some xs[i] := by
  intro hs
  induction hs with
  | nil => intro xs _ i hi; simp at hi
  | cons a as ih =>
    intro xs h i hi
    simp only [Frontend.denoteNList] at h
    cases ha : denoteN ns a with
    | none => rw [ha] at h; simp at h
    | some y =>
      cases has : Frontend.denoteNList ns as with
      | none => rw [ha, has] at h; simp at h
      | some ys =>
        rw [ha, has] at h
        simp only [Option.some.injEq] at h
        subst h
        cases i with
        | zero => exact ⟨by simp, by simpa using ha⟩
        | succ k =>
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
          obtain ⟨hk, hd⟩ := ih ys has k hi
          exact ⟨by simpa using hk, by simpa using hd⟩

/-- con-leche: none — `denoteLList`'s cons inversion (`Bridge/Checker/Canon.lean`'s
`denoteCIList_cons` at the level tier). -/
theorem denoteLList_cons {st : LStore} {a : LIdx} {as : List LIdx}
    {zs : List Level} (h : denoteLList st (a :: as) = some zs) :
    ∃ x xs, denoteL st a = some x ∧ denoteLList st as = some xs ∧ zs = x :: xs := by
  simp only [denoteLList, opt2_eq_some_iff] at h
  obtain ⟨x, xs, hx, hxs, rfl⟩ := h
  exact ⟨x, xs, hx, hxs, rfl⟩

/-- con-leche: none — `denoteLs`'s view inversion. -/
theorem denoteLs_view_inv {st : LsStore} {i : LsIdx} {hs : LsNodeView}
    {xs : List Level} (hv : st.view i = some hs) (hd : denoteLs st i = some xs) :
    denoteLList st.ls hs = some xs := by
  simp only [denoteLs, hv] at hd; exact hd

/-- con-leche: none — `viewLs`'s inversion, off `Bridge/Specs.lean`'s
triple. -/
theorem viewLs_run {h : LsIdx} {s s' : AState} {v : LsNodeView}
    (hr : viewLs h s = .ok (v, s')) : s' = s ∧ s.store.lss.view h = some v :=
  AM.of_run (P := fun t => t = s)
    (Q := fun r t => t = s ∧ s.store.lss.view h = some r) rfl hr (viewLs_spec s h)

end ConRon.Bridge
