import ConPanqueque.NM.Blk.Close
import ConPanqueque.NM.Blk.Query

/-!
# NM/Blk/Asked: what a query leaves

**`Asked`**: the rows of the closed forms of `a` and `b` in the context `cx` at a model of the environment
before the block.  **`Asked.says`**: what this says at a model of an environment with the block's
constants.  **`TypedQ`** (`q_type`): the last binder is the term itself, so its sort is known.
-/

namespace NM.Blk
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules

universe w
variable {V : Type w} [SetTheory V]

/-- **The question whether `a`, `b` in the context `cx` of length `d`** was asked with the answer yes. -/
def Asked (env : Env) (M : Name → List Nat → V) (Q : QCtx) (T : Nat → Expr) (cx : Nat → Option Expr) (d mode : Nat) (us : List Level) (a b : Expr) : Prop :=
  ∃ rs ra rb, Closes Q (domQ Q.nq T cx) rs ∧ rs.length = Q.nq + d ∧ qAbs Q (Q.nq + d) 0 a = some ra ∧ qAbs Q (Q.nq + d) 0 b = some rb ∧
    a.looseBVarsBounded 0 = true ∧ b.looseBVarsBounded 0 = true ∧ CovX cx a ∧ CovX cx b ∧ tyB env (rs.foldr Expr.lam ra) = true ∧ tyB env (rs.foldr Expr.lam rb) = true ∧
    CtxRows M (Q.nq + d) (rs.foldr Expr.lam ra) (rs.foldr Expr.lam rb) mode us

theorem cvSort {u : Level} {P : Nat × Expr → Prop} : ∀ l ∈ (Expr.sort u).fvarLeaves, P l := fun l h => by
  simp only [Expr.fvarLeaves] at h
  exact nomatch h

/-- **The entries of the telescope in an environment.** -/
structure QHasT (Q : QCtx) (T : Nat → Expr) (env' : Env) : Prop where
  lt : ∀ {c j}, Q.pos c = some j → j < Q.nq
  inj : ∀ {c c' j}, Q.pos c = some j → Q.pos c' = some j → c = c'
  has : ∀ {c j}, Q.pos c = some j → ∃ ci : ConstantInfo, env'.find? c = some ci ∧ Q.lv j = ci.toConstantVal.levelParams.map Level.param ∧ ci.toConstantVal.type = T j

theorem QHasT.dom {Q : QCtx} {T : Nat → Expr} {env' : Env} {dom : Nat → Expr} {rs : List Expr} (h : QHasT Q T env') (hd : ∀ j, j < Q.nq → dom j = T j) (hc : Closes Q dom rs) (hl : Q.nq ≤ rs.length) : QHas Q dom env' := by
  refine ⟨h.lt, h.inj, fun {c j} k => ?_⟩
  obtain ⟨ci, c1, c2, c3⟩ := h.has k
  have hj := h.lt k
  exact ⟨ci, c1, c2, by rw [hd j hj]; exact c3, qAbs_nofv (Nat.le_of_lt hj) _ _ _ (hc.abs j (by omega))⟩

/-- **What a query says.** -/
theorem Asked.says {env env' : Env} {M : Name → List Nat → V} {Q : QCtx} {T : Nat → Expr} {cx : Nat → Option Expr} {d mode : Nat} {us : List Level} {a b : Expr} (h : Asked env M Q T cx d mode us a b)
    (m : EnvModel V env') (hM : AgreeOn env M m.M) (hQ : QHasT Q T env') (φ : Name → Nat) : QSays m.M φ (domQ Q.nq T cx) (Q.nq + d) us mode a b := by
  obtain ⟨rs, ra, rb, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  rw [← h2] at h3 h4 h11 ⊢
  exact query_sound m hM (by omega) (hQ.dom (fun j hj => domQ_lt hj) h1 (by omega)) h1 h3 h4 h5 h6 (h7.dom _ _) (h8.dom _ _) h9 h10 h11 φ

/-- **`q_type`**: the term `e` in the context `cx` is a type, of the sort `u`. -/
def TypedQ (env : Env) (M : Name → List Nat → V) (Q : QCtx) (T : Nat → Expr) (cx : Nat → Option Expr) (d : Nat) (us : List Level) (e : Expr) : Prop :=
  ∃ rs re, Closes Q (domQ Q.nq T cx) rs ∧ rs.length = Q.nq + d ∧ qAbs Q (Q.nq + d) 0 e = some re ∧ e.looseBVarsBounded 0 = true ∧ CovX cx e ∧ (∀ i, d ≤ i → cx i = none) ∧ (∀ i U, cx i = some U → CovX cx U) ∧
    tyB env (rs.foldr Expr.lam (.lam re (.sort .zero))) = true ∧ CtxRows M (Q.nq + d + 1) (rs.foldr Expr.lam (.lam re (.sort .zero))) (rs.foldr Expr.lam (.lam re (.sort .zero))) 0 us

theorem TypedQ.says {env env' : Env} {M : Name → List Nat → V} {Q : QCtx} {T : Nat → Expr} {cx : Nat → Option Expr} {d : Nat} {us : List Level} {e : Expr} (h : TypedQ env M Q T cx d us e)
    (m : EnvModel V env') (hM : AgreeOn env M m.M) (hQ : QHasT Q T env') (φ : Name → Nat) :
    (∀ p, p < Q.nq + d → ∀ d', InferSemFull m.M φ d' (domQ Q.nq T cx p) (.sort (us.getD p .zero))) ∧ ∀ d', InferSemFull m.M φ d' e (.sort (us.getD (Q.nq + d) .zero)) := by
  obtain ⟨rs, re, h1, h2, h3, h4, h5, h6, h9, h7, h8⟩ := h
  let dom : Nat → Expr := fun p => if p = Q.nq + d then e else domQ Q.nq T cx p
  have d1 : ∀ p, p ≠ Q.nq + d → dom p = domQ Q.nq T cx p := fun p hp => ite_eq_right hp
  have d2 : dom (Q.nq + d) = e := ite_eq_left rfl
  have hl : (rs ++ [re]).length = Q.nq + d + 1 := by rw [List.length_append, h2]; rfl
  have hf : (rs ++ [re]).foldr Expr.lam (.sort .zero) = rs.foldr Expr.lam (.lam re (.sort .zero)) := by rw [List.foldr_append]; rfl
  have cv : ∀ t, CovX cx t → ∀ l ∈ t.fvarLeaves, l.2 = dom (Q.nq + l.1) := fun t ht l hl => by
    have : l.1 < d := Nat.lt_of_not_le fun q => by have := ht l hl; rw [h6 _ q] at this; exact nomatch this
    rw [d1 _ (by omega)]; exact ht.dom _ _ l hl
  have hC : Closes Q dom (rs ++ [re]) := by
    refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp l hl' => ?_⟩
    · by_cases q : p = Q.nq + d
      · subst q
        rw [d2, h3, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), h2, Nat.sub_self]; rfl
      · rw [d1 p q, h1.abs p (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
    · by_cases q : p = Q.nq + d
      · subst q; rw [d2]; exact h4
      · rw [d1 p q]; exact h1.cl p (by omega)
    · by_cases q : p = Q.nq + d
      · subst q; rw [d2] at hl'; exact cv e h5 l hl'
      · rw [d1 p q] at hl'
        by_cases q3 : p < Q.nq
        · rw [qAbs_nofv (Nat.le_of_lt q3) _ _ _ (h1.abs p (by omega))] at hl'
          exact nomatch hl'
        · have e1 : domQ Q.nq T cx p = (cx (p - Q.nq)).getD (.sort .zero) := by rw [← domQ_cx (nq := Q.nq) (T := T), show Q.nq + (p - Q.nq) = p by omega]
          rw [e1] at hl'
          cases hx : cx (p - Q.nq) with
          | none => rw [hx] at hl'; exact cvSort (P := fun l => l.2 = dom (Q.nq + l.1)) l hl'
          | some U => rw [hx] at hl'; exact cv U (h9 _ _ hx) l hl'
  have hs : qAbs Q (rs ++ [re]).length 0 (.sort .zero) = some (.sort .zero) := by rw [qAbs]
  have r := query_sound (mode := 0) (us := us) m hM (by omega) (hQ.dom (dom := dom) (fun j hj => by rw [d1 j (by omega)]; exact domQ_lt hj) hC (by omega)) hC hs hs rfl rfl cvSort
    cvSort (by rw [hf]; exact h7) (by rw [hf]; exact h7) (by rw [hf, hl]; exact h8) φ
  refine ⟨fun p hp d' => ?_, fun d' => ?_⟩
  · have := r.doms p (by omega) d'
    rwa [d1 p (by omega)] at this
  · have := r.doms (Q.nq + d) (by omega) d'
    rwa [d2] at this
end NM.Blk
#print axioms NM.Blk.Asked.says
#print axioms NM.Blk.TypedQ.says
