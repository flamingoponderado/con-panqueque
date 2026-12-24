import ConPanqueque.NM.Value

/-!
# NM/Canon: decidable equality of values

Identity of ids in the flat layer is structural equality here; the machine's identity tests
(`a == b`, "stuck" detection `hp != h`) are `Val.beq`.  Written by hand: `Val` is nested
through `List`.
-/

namespace NM
open ConLeche

mutual
/-- Structural equality of values. -/
def Val.beq : Val → Val → Bool
  | .dummy, .dummy => true
  | .sort u, .sort u' => decide (u = u')
  | .lit l, .lit l' => decide (l = l')
  | .const c us, .const c' us' => decide (c = c') && decide (us = us')
  | .var l t, .var l' t' => decide (l = l') && t.beq t'
  | .lam ty b i env, .lam ty' b' i' env' =>
    decide (ty = ty') && decide (b = b') && decide (i = i') && beqs env env'
  | .pi ty b i env, .pi ty' b' i' env' =>
    decide (ty = ty') && decide (b = b') && decide (i = i') && beqs env env'
  | .app h args, .app h' args' => h.beq h' && beqs args args'
  | .proj s i v, .proj s' i' v' => decide (s = s') && decide (i = i') && v.beq v'
  | .thunk e i env, .thunk e' i' env' => decide (e = e') && decide (i = i') && beqs env env'
  | _, _ => false
/-- Structural equality of lists of values. -/
def beqs : List Val → List Val → Bool
  | [], [] => true
  | v :: vs, w :: ws => v.beq w && beqs vs ws
  | _, _ => false
end

mutual
theorem Val.beq_refl : ∀ v : Val, v.beq v = true
  | .dummy => by simp [Val.beq]
  | .sort _ => by simp [Val.beq]
  | .lit _ => by simp [Val.beq]
  | .const _ _ => by simp [Val.beq]
  | .var _ t => by simp [Val.beq, Val.beq_refl t]
  | .lam _ _ _ env => by simp [Val.beq, beqs_refl env]
  | .pi _ _ _ env => by simp [Val.beq, beqs_refl env]
  | .app h args => by simp [Val.beq, Val.beq_refl h, beqs_refl args]
  | .proj _ _ v => by simp [Val.beq, Val.beq_refl v]
  | .thunk _ _ env => by simp [Val.beq, beqs_refl env]
theorem beqs_refl : ∀ vs : List Val, beqs vs vs = true
  | [] => by simp [beqs]
  | v :: vs => by simp [beqs, Val.beq_refl v, beqs_refl vs]
end

mutual
theorem Val.eq_of_beq : ∀ (a b : Val), a.beq b = true → a = b
  | .dummy, b, h => by cases b <;> simp [Val.beq] at h ⊢
  | .sort u, b, h => by cases b <;> simp [Val.beq] at h ⊢ <;> exact h
  | .lit l, b, h => by cases b <;> simp [Val.beq] at h ⊢ <;> exact h
  | .const c us, b, h => by cases b <;> simp [Val.beq] at h ⊢ <;> exact h
  | .var l t, b, h => by
    cases b with
    | var l' t' =>
      simp only [Val.beq, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [h.1, Val.eq_of_beq t t' h.2]
    | _ => simp [Val.beq] at h
  | .lam ty bd i env, b, h => by
    cases b with
    | lam ty' bd' i' env' =>
      simp only [Val.beq, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h4⟩ := h
      rw [eq_of_beqs env env' h4]
    | _ => simp [Val.beq] at h
  | .pi ty bd i env, b, h => by
    cases b with
    | pi ty' bd' i' env' =>
      simp only [Val.beq, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h4⟩ := h
      rw [eq_of_beqs env env' h4]
    | _ => simp [Val.beq] at h
  | .app hd args, b, h => by
    cases b with
    | app hd' args' =>
      simp only [Val.beq, Bool.and_eq_true] at h
      rw [Val.eq_of_beq hd hd' h.1, eq_of_beqs args args' h.2]
    | _ => simp [Val.beq] at h
  | .proj s i v, b, h => by
    cases b with
    | proj s' i' v' =>
      simp only [Val.beq, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, rfl⟩, h3⟩ := h
      rw [Val.eq_of_beq v v' h3]
    | _ => simp [Val.beq] at h
  | .thunk e i env, b, h => by
    cases b with
    | thunk e' i' env' =>
      simp only [Val.beq, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, rfl⟩, h3⟩ := h
      rw [eq_of_beqs env env' h3]
    | _ => simp [Val.beq] at h
theorem eq_of_beqs : ∀ (as bs : List Val), beqs as bs = true → as = bs
  | [], bs, h => by cases bs <;> simp [beqs] at h ⊢
  | a :: as, bs, h => by
    cases bs with
    | nil => simp [beqs] at h
    | cons b bs =>
      simp only [beqs, Bool.and_eq_true] at h
      rw [Val.eq_of_beq a b h.1, eq_of_beqs as bs h.2]
end

theorem Val.beq_iff {a b : Val} : a.beq b = true ↔ a = b :=
  ⟨Val.eq_of_beq a b, fun h => h ▸ Val.beq_refl a⟩

instance : DecidableEq Val := fun a b =>
  if h : a.beq b = true then isTrue (Val.beq_iff.mp h)
  else isFalse fun e => h (Val.beq_iff.mpr e)

end NM
