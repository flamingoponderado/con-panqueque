import ConPanqueque.Lift.Trial.BkHw

/-!
# Trial: the classes that the reader names exist

**`rdB`**: in a family that `classRead` reads, every inductive hypothesis's class and every recursor's class is one of the motives'.
-/

namespace ConPanqueque.Lift.Front
open ConLeche

/-- Every class that a minor premise names is below `n`. -/
def IhB (n : Nat) (sl : List ClassSlot) : Prop := ∀ j K ihs, ClassSlot.minor j K ihs ∈ sl → j < n ∧ ∀ p ∈ ihs, p.2 < n

theorem IhB.mono {n n' : Nat} (h : n ≤ n') {sl : List ClassSlot} (hs : IhB n sl) : IhB n' sl := fun j K ihs hm => ⟨Nat.lt_of_lt_of_le (hs j K ihs hm).1 h, fun p hp => Nat.lt_of_lt_of_le ((hs j K ihs hm).2 p hp) h⟩

theorem motVar_lt {np : Nat} {mp : List Nat} {p c : Nat} (h : classOfMotiveVar np mp p = some c) : c < mp.length := by
  unfold classOfMotiveVar at h
  split at h
  · obtain ⟨h1, -⟩ := List.findIdx?_eq_some_iff_getElem.1 h; exact h1
  · exact nomatch h

theorem rdMinor_b {np : Nat} {mp : List Nat} {d : Nat} {e : Expr} {c : ClassSlot} (h : classReadMinor np mp d e = some c) : IhB mp.length [c] ∧ isMot c = false := by
  unfold classReadMinor at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨fvs, r⟩, -, h⟩ := h
  dsimp only at h
  split at h
  · rename_i p t hp
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨c1, h2, a, -, h⟩ := h
    split at h
    · obtain rfl := Option.some.inj h
      refine ⟨fun j K ihs hm => ?_, rfl⟩
      obtain ⟨rfl, rfl, rfl⟩ := ClassSlot.minor.inj (List.mem_singleton.1 hm)
      refine ⟨motVar_lt h2, fun p hp => ?_⟩
      obtain ⟨q, -, hq⟩ := List.mem_filterMap.1 hp
      split at hq
      · split at hq
        · rename_i t ht
          split at hq
          · split at hq
            · split at hq
              · obtain rfl := Option.some.inj hq; exact motVar_lt ht
              · exact nomatch hq
            · exact nomatch hq
          · exact nomatch hq
        · exact nomatch hq
      · exact nomatch hq
    · exact nomatch h
  · exact nomatch h

/-- The motives of a list of slots. -/
def motC : List ClassSlot → Nat
  | [] => 0
  | c :: l => (if isMot c then 1 else 0) + motC l

theorem rdSlots_b {nPc : Name → Nat} {np : Nat} : ∀ {n : Nat} {mp : List Nat} {d : Nat} {e : Expr} {sl : List ClassSlot}, classReadSlots nPc np n mp d e = some sl → IhB (mp.length + motC sl) sl
  | 0, _, _, _, _, h => by obtain rfl := Option.some.inj h; exact fun _ _ _ hm => nomatch hm
  | n + 1, mp, d, .forallE dom body, sl, h => by
    have key : ∀ c : ClassSlot, IhB mp.length [c] → ((classReadSlots nPc np n (match c with | .motive _ => mp ++ [d - np] | _ => mp) (d + 1) (body.instantiate1 (.fvar d dom))).bind fun rest => some (c :: rest)) = some sl → IhB (mp.length + motC sl) sl := by
      intro c hc h
      obtain ⟨rest, h2, h3⟩ := Option.bind_eq_some_iff.1 h
      obtain rfl := Option.some.inj h3
      have ih := rdSlots_b h2
      have hl : (match c with | .motive _ => mp ++ [d - np] | _ => mp).length = mp.length + if isMot c then 1 else 0 := by cases c <;> simp [isMot]
      rw [hl] at ih
      intro j K ihs hm
      show j < mp.length + ((if isMot c then 1 else 0) + motC rest) ∧ ∀ p ∈ ihs, p.2 < mp.length + ((if isMot c then 1 else 0) + motC rest)
      rcases List.mem_cons.1 hm with e | hm
      · subst e; exact (hc.mono (Nat.le_add_right _ _)) j K ihs (.head _)
      · rw [← Nat.add_assoc]; exact ih j K ihs hm
    unfold classReadSlots at h
    simp only [bind] at h
    split at h
    · obtain ⟨m, -, h⟩ := Option.bind_eq_some_iff.1 h
      split at h
      · obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
        exact key c (fun _ _ _ hm => nomatch (List.mem_singleton.1 hm).trans (Option.some.inj hc).symm) h
      · exact nomatch h
    · obtain ⟨c, h1, h⟩ := Option.bind_eq_some_iff.1 h
      exact key c (rdMinor_b h1).1 h
  | _ + 1, _, _, .bvar _, _, h | _ + 1, _, _, .fvar .., _, h | _ + 1, _, _, .sort _, _, h | _ + 1, _, _, .const .., _, h | _ + 1, _, _, .lit _, _, h
  | _ + 1, _, _, .app .., _, h | _ + 1, _, _, .lam .., _, h | _ + 1, _, _, .letE .., _, h | _ + 1, _, _, .proj .., _, h => nomatch h

theorem motC_snoc : ∀ (l : List ClassSlot) (c : ClassSlot), motC (l ++ [c]) = motC l + if isMot c then 1 else 0
  | [], c => by simp [motC]
  | a :: l, c => by show _ + motC (l ++ [c]) = (_ + motC l) + _; rw [motC_snoc l c, Nat.add_assoc]

theorem motC_eq (sl : List ClassSlot) : motC sl = (motPos sl).length := by
  have : ∀ r : List ClassSlot, motC r.reverse = (motPos r.reverse).length := fun r => by
    induction r with
    | nil => rfl
    | cons a r ih => rw [List.reverse_cons, motC_snoc, motN_snoc, ih]
  simpa using this sl.reverse

theorem mapM_mem {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ c ∈ r, ∃ a, f a = some c
  | [], r, h, c, hc => by rw [List.mapM_nil] at h; obtain rfl := Option.some.inj h; exact nomatch hc
  | a :: l, r, h, c, hc => by
    rw [List.mapM_cons] at h
    simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨b, h1, bs, h2, h3⟩ := h
    obtain rfl := Option.some.inj h3
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨a, h1⟩
    · exact mapM_mem h2 c hc

/-- **The classes named exist.** -/
theorem rdB {np : Nat} {nPc : Name → Nat} {recs : List RecShape} {sl : List ClassSlot} {cls : List Nat} (h : classRead np nPc recs = some ⟨sl, cls⟩) : IhB (motPos sl).length sl ∧ ∀ c ∈ cls, c < (motPos sl).length := by
  unfold classRead at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨rc0, -, ⟨x1, body⟩, -, sl', h1, cls', h2, h3⟩ := h
  obtain ⟨rfl, rfl⟩ := ClassRead.mk.inj (Option.some.inj h3)
  refine ⟨by have := rdSlots_b h1; rwa [motC_eq, List.length_nil, Nat.zero_add] at this, fun c hc => ?_⟩
  obtain ⟨rc, h⟩ := mapM_mem h2 c hc
  obtain ⟨x, -, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · exact motVar_lt h
  · exact nomatch h

theorem SlRs.ihB {g : Nat → Option Expr} {a b : List ClassSlot} (h : SlRs g a b) {n : Nat} (ha : IhB n a) : IhB n b := by
  induction h with
  | nil => exact ha
  | cons h t ih =>
    intro j K ihs hm
    rcases List.mem_cons.1 hm with e | hm
    · cases h with
      | motive => exact nomatch e
      | minor => obtain ⟨rfl, rfl, rfl⟩ := ClassSlot.minor.inj e; exact ha _ _ _ (.head _)
    · exact ih (fun j K ihs h => ha j K ihs (.tail _ h)) j K ihs hm

end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.rdB
#print axioms ConPanqueque.Lift.Front.SlRs.ihB
