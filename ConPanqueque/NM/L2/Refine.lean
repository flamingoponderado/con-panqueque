import ConPanqueque.NM.L2.Record

/-!
# NM/L2/Refine: data refinement of the flat machine's stores

* `MP σ`: the store monad of the flat machine (`M`) over a state type `σ`.
* `Ref R f' f`: a packed computation REFINES a flat one over a representation relation
  `R : σ → State → Prop`: from related states, a packed run that returns is a flat run that
  returns the same result, to related states.
* `RefT`: the same with fault-freedom (a packed failure is a capacity, or the flat one fails
  too); `RefT.ref`, `RefT.complete`.
* The congruence rules `Ref.pure`, `Ref.bind`, `Ref.read`, `Ref.branch`.
-/

namespace NM.L2
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w

/-! ## The packed monads -/

/-- Packed computations on the stores (`M` over a state type `σ`). -/
abbrev MP (σ α : Type) := σ → Except Err (α × σ)

/-! ## Refinement -/

section Ref
variable {σ α β : Type} {R : σ → State → Prop}

/-- **A packed store computation refines an L2a one**: a packed run that returns is an L2a run
with the same result, to related states. -/
def Ref (R : σ → State → Prop) (f' : MP σ α) (f : M α) : Prop :=
  ∀ p s, R p s → ∀ r p', f' p = .ok (r, p') → ∃ s', f s = .ok (r, s') ∧ R p' s'

/-- **Total refinement** (the form with fault-freedom): from related states the packed
computation returns what the L2a one returns, to related states; where it fails, either the
failure is a capacity (`Err.cap`: the packed machine may stop where L2a goes on, decision 5,
and it stops with this error and no other) or L2a fails too. -/
def RefT (R : σ → State → Prop) (f' : MP σ α) (f : M α) : Prop :=
  ∀ p s, R p s →
    (∀ r p', f' p = .ok (r, p') → ∃ s', f s = .ok (r, s') ∧ R p' s') ∧
    (∀ e, f' p = .error e → e = .cap ∨ ∃ e', f s = .error e')

theorem RefT.ref {f' : MP σ α} {f : M α} (h : RefT R f' f) : Ref R f' f :=
  fun p s hR => (h p s hR).1

/-- Where L2a returns, the packed computation returns the same or stops at a capacity. -/
theorem RefT.complete {f' : MP σ α} {f : M α} (h : RefT R f' f) {p : σ} {s s' : State} {r : α}
    (hR : R p s) (hf : f s = .ok (r, s')) :
    (∃ p', f' p = .ok (r, p') ∧ R p' s') ∨ f' p = .error .cap := by
  cases hp : f' p with
  | ok x =>
    obtain ⟨r', p'⟩ := x
    obtain ⟨s'', hs, hR'⟩ := (h p s hR).1 r' p' hp
    rw [hf] at hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hs)
    exact .inl ⟨p', rfl, hR'⟩
  | error e =>
    rcases (h p s hR).2 e hp with rfl | ⟨e', he'⟩
    · exact .inr rfl
    · rw [hf] at he'; exact nomatch he'

theorem Ref.pure (a : α) : Ref R (fun p => .ok (a, p) : MP σ α) (fun s => .ok (a, s)) := by
  intro p s hR r p' h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  exact ⟨s, rfl, hR⟩

theorem Ref.bind {f' : MP σ α} {f : M α} {g' : α → MP σ β} {g : α → M β}
    (h1 : Ref R f' f) (h2 : ∀ a, Ref R (g' a) (g a)) :
    Ref R (fun p => f' p >>= fun x => g' x.1 x.2) (fun s => f s >>= fun x => g x.1 x.2) := by
  intro p s hR r p' h
  obtain ⟨⟨a, p1⟩, e1, e2⟩ := ebind_ok.mp h
  obtain ⟨s1, hs1, hR1⟩ := h1 p s hR a p1 e1
  obtain ⟨s2, hs2, hR2⟩ := h2 a p1 s1 hR1 r p' e2
  exact ⟨s2, ebind_ok.mpr ⟨(a, s1), hs1, hs2⟩, hR2⟩

/-- A read: the packed side computes from its own state what L2a reads from the flat one. -/
theorem Ref.read {g' : σ → α} {g : State → α} (h : ∀ p s, R p s → g' p = g s) :
    Ref R (fun p => .ok (g' p, p) : MP σ α) (fun s => .ok (g s, s)) := by
  intro p s hR r p' hp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hp)
  exact ⟨s, by rw [h p s hR], hR⟩

/-- State-dependent choice (the direct style of the L2a texts, `fun s => F (g s) s`): the two
sides read the same datum and continue with refining computations. -/
theorem Ref.branch {γ : Type} {g' : σ → γ} {g : State → γ} {F' : γ → MP σ α} {F : γ → M α}
    (hg : ∀ p s, R p s → g' p = g s) (hF : ∀ c, Ref R (F' c) (F c)) :
    Ref R (fun p => F' (g' p) p) (fun s => F (g s) s) := by
  intro p s hR r p' hp
  have hp' : F' (g' p) p = .ok (r, p') := hp
  rw [hg p s hR] at hp'
  exact hF (g s) p s hR r p' hp'

end Ref

end NM.L2
