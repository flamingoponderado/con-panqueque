import ConPanqueque.Lift.Trial.Case3

/-!
# Trial: `zeroWhereZero` by lists of parameters

`zps l` lists the parameters that decide where `l` is zero. **`zwz_eq`**: `Level.zeroWhereZero` is the program's test.
-/

namespace ConPanqueque.Lift.Lvl
open ConLeche

/-- The parameters of a level's zero-ness (also of a level that is never zero). -/
def zps : Level → List Name
  | .zero => []
  | .succ _ => []
  | .param n => [n]
  | .max a b => zps a ++ zps b
  | .imax _ b => zps b

theorem zof_zps : ∀ l : Level, (l.isNeverZero = false → Level.zeronessOf l = .ifAllZero (zps l)) ∧ (l.isNeverZero = true → Level.zeronessOf l = .never)
  | .zero => ⟨fun _ => rfl, fun h => nomatch h⟩
  | .succ _ => ⟨fun h => (nomatch h), fun _ => rfl⟩
  | .param _ => ⟨fun _ => rfl, fun h => nomatch h⟩
  | .max a b => by
    obtain ⟨a1, a2⟩ := zof_zps a
    obtain ⟨b1, b2⟩ := zof_zps b
    simp only [Level.isNeverZero, Level.zeronessOf, zps]
    cases ha : a.isNeverZero <;> cases hb : b.isNeverZero <;> simp_all [PropWhen.inter]
  | .imax _ b => by
    obtain ⟨b1, b2⟩ := zof_zps b
    simp only [Level.isNeverZero, Level.zeronessOf, zps]
    exact ⟨b1, b2⟩

theorem zwz_eq (s u : Level) : Level.zeroWhereZero s u = (s.isNeverZero || (!u.isNeverZero && (zps u).all (zps s).contains)) := by
  unfold Level.zeroWhereZero
  cases hs : s.isNeverZero
  · rw [(zof_zps s).1 hs]
    cases hu : u.isNeverZero
    · rw [(zof_zps u).1 hu]; simp
    · rw [(zof_zps u).2 hu]; simp
  · rw [(zof_zps s).2 hs]; simp
end ConPanqueque.Lift.Lvl
#print axioms ConPanqueque.Lift.Lvl.zwz_eq
