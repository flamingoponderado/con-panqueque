import ConPanqueque.T.Ex.GetAppFn
import ConRon.Arena.Core
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# Spine walks

`Walk st h ps e`: from `h`, the spine's `(node, argument)` pairs `ps`, outermost first, down to the head `e`
(each node wide, its view the next function position and its argument). The twin's recursive spine functions
answer from a walk whose head is not an `app` (`getAppArgs_walk`, `getAppSpineGo_walk`); the loops in
`T/Core/SpineLoop.lean` build the walk.
-/

namespace ConPanqueque.T.SW

/-- The spine from `h`: its `(node, argument)` pairs outermost first, and the head `e` below them. -/
def Walk (st : EStore) : EIdx → List (EIdx × EIdx) → EIdx → Prop
  | h, [], e => e = h
  | h, p :: ps, e => p.1 = h ∧ h.isWide = true ∧ ∃ f, st.viewApp h = some (f, p.2) ∧ Walk st f ps e

theorem walk_snoc {st : EStore} : ∀ {h : EIdx} {ps : List (EIdx × EIdx)} {e f a : EIdx}, Walk st h ps e →
    e.isWide = true → st.viewApp e = some (f, a) → Walk st h (ps ++ [(e, a)]) f
  | _, [], _, _, _, he, hw, hv => by subst he; exact ⟨rfl, hw, _, hv, rfl⟩
  | _, _ :: _, _, _, _, ⟨h1, h2, g, hg, hw'⟩, hw, hv => ⟨h1, h2, g, hg, walk_snoc hw' hw hv⟩

theorem walk_cons {st : EStore} {h e : EIdx} {p : EIdx × EIdx} {ps : List (EIdx × EIdx)}
    (hw : Walk st h (p :: ps) e) : p.1 = h ∧ h.isWide = true ∧ ∃ f, st.viewApp h = some (f, p.2) ∧ Walk st f ps e := hw

/-- The walk past its first `k` pairs, from the `k`-th function position. -/
theorem walk_drop {st : EStore} : ∀ {h : EIdx} {ps : List (EIdx × EIdx)} {e : EIdx} (k : Nat), k ≤ ps.length →
    Walk st h ps e → ∃ h', Walk st h' (ps.drop k) e
  | h, _, _, 0, _, hw => ⟨h, hw⟩
  | _, [], _, _ + 1, hk, _ => absurd hk (by simp)
  | _, _ :: _, _, k + 1, hk, ⟨_, _, _, _, hw⟩ => walk_drop k (by simp at hk; omega) hw

theorem viewApp_run' (h : EIdx) (s : AState) : ConRon.Arena.viewApp h s = .ok (s.store.viewApp h, s) := rfl

theorem getAppSpineGo_walk (s : AState) : ∀ (ps : List (EIdx × EIdx)) (fu : Nat) (h e : EIdx),
    Walk s.store h ps e → e.tag ≠ 4 → ps.length < fu →
      getAppSpineGo fu h s = .ok ((e, ((ps.map Prod.snd).reverse).toArray, ((ps.map Prod.fst).reverse).toArray), s)
  | [], fu, h, e, hw, ht, hl => by
    obtain ⟨fu, rfl⟩ : ∃ k, fu = k + 1 := ⟨fu - 1, by simp at hl; omega⟩
    have he : e = h := hw
    subst he
    rw [getAppSpineGo]
    have : (e.tag == ETag.app) = false := by simp [ETag.app, ht]
    simp only [this, Bool.false_eq_true, ↓reduceIte]; rfl
  | p :: ps, fu, h, e, ⟨h1, hw, f, hv, hw'⟩, ht, hl => by
    obtain ⟨fu, rfl⟩ : ∃ k, fu = k + 1 := ⟨fu - 1, by simp at hl; omega⟩
    have ih := getAppSpineGo_walk s ps fu f e hw' ht (by simp at hl; omega)
    rw [getAppSpineGo]
    have htg : (h.tag == ETag.app) = true := by simp [wide_tag h hw, ETag.app]
    simp only [htg, ↓reduceIte]
    show (ConRon.Arena.viewApp h >>= fun o => match o with
      | none => failDanglingE
      | some (f, a) => getAppSpineGo fu f >>= fun t => pure (t.1, t.2.1.push a, t.2.2.push h)) s = _
    simp only [bind, StateT.bind, viewApp_run', hv]
    show (getAppSpineGo fu f >>= fun t => pure (t.1, t.2.1.push p.2, t.2.2.push h)) s = _
    simp only [bind, StateT.bind, ih]
    show Except.ok _ = _
    simp [h1]

theorem getAppArgs_of_spine : ∀ (fu : Nat) (h : EIdx) (s : AState) r s',
    getAppSpineGo fu h s = .ok (r, s') → getAppArgs fu h s = .ok (r.2.1.toList, s')
  | 0, h, s, r, s', e => by rw [getAppSpineGo] at e; cases e
  | fu + 1, h, s, r, s', e => by
    rw [getAppSpineGo] at e
    rw [getAppArgs]
    by_cases ht : (h.tag == ETag.app) = true
    · simp only [ht, ↓reduceIte] at e ⊢
      change (ConRon.Arena.viewApp h >>= fun o => match o with
        | none => failDanglingE
        | some (f, a) => getAppSpineGo fu f >>= fun t => pure (t.1, t.2.1.push a, t.2.2.push h)) s = _ at e
      show (ConRon.Arena.viewApp h >>= fun o => match o with
        | none => failDanglingE
        | some (f, a) => do let as ← getAppArgs fu f; pure (as ++ [a])) s = _
      simp only [bind, StateT.bind, viewApp_run'] at e ⊢
      cases hv : s.store.viewApp h with
      | none => rw [hv] at e; cases e
      | some p =>
        obtain ⟨f, a⟩ := p
        rw [hv] at e
        change (getAppSpineGo fu f >>= fun t => pure (t.1, t.2.1.push a, t.2.2.push h)) s = _ at e
        show (getAppArgs fu f >>= fun as => pure (as ++ [a])) s = _
        simp only [bind, StateT.bind] at e ⊢
        cases hr : getAppSpineGo fu f s with
        | error x => rw [hr] at e; cases e
        | ok q =>
          obtain ⟨r1, s1⟩ := q
          rw [hr] at e
          rw [getAppArgs_of_spine fu f s r1 s1 hr]
          simp only [pure, StateT.pure, Except.pure] at e ⊢
          injection e with e; cases e
          simp; rfl
    · simp only [Bool.not_eq_true] at ht
      simp only [ht, Bool.false_eq_true, ↓reduceIte] at e ⊢
      simp only [pure, StateT.pure, Except.pure] at e ⊢
      injection e with e; cases e; rfl

end ConPanqueque.T.SW
