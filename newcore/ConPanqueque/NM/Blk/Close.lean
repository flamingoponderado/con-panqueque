import ConPanqueque.NM.Blk.AbsOpen

/-!
# NM/Blk/Close: the telescope of a query, built from its end

`q_close` abstracts the domains from the last to the first.  **`ClS Q dom m rs`**: `rs` are the domains
from the place `m` on.  **`ClS.closes`**: from the place 0 on, that is `Closes`.
-/

namespace NM.Blk
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory

/-- The free variables of `t` are those of the context `cx`. -/
def CovX (cx : Nat → Option Expr) (t : Expr) : Prop := ∀ l ∈ t.fvarLeaves, cx l.1 = some l.2

/-- The domains of the telescope: the types `T` of the constants, then those of the variables. -/
def domQ (nq : Nat) (T : Nat → Expr) (cx : Nat → Option Expr) (p : Nat) : Expr := if p < nq then T p else (cx (p - nq)).getD (.sort .zero)

theorem domQ_lt {nq : Nat} {T : Nat → Expr} {cx : Nat → Option Expr} {p : Nat} (h : p < nq) : domQ nq T cx p = T p := by unfold domQ; split; · rfl
                                                                                                                         · contradiction

theorem domQ_cx {nq : Nat} {T : Nat → Expr} {cx : Nat → Option Expr} {i : Nat} : domQ nq T cx (nq + i) = (cx i).getD (.sort .zero) := by
  unfold domQ
  split
  · omega
  · rw [Nat.add_sub_cancel_left]

/-- The domains from the place `m` on. -/
def ClS (Q : QCtx) (dom : Nat → Expr) (m : Nat) (rs : List Expr) : Prop :=
  ∀ k (h : k < rs.length), qAbs Q (m + k) 0 (dom (m + k)) = some rs[k] ∧ (dom (m + k)).looseBVarsBounded 0 = true

theorem ClS.nil {Q : QCtx} {dom : Nat → Expr} {m : Nat} : ClS Q dom m [] := fun _ h => absurd h (Nat.not_lt_zero _)

theorem ClS.cons {Q : QCtx} {dom : Nat → Expr} {m : Nat} {rs : List Expr} {r : Expr} (h : ClS Q dom (m + 1) rs) (h1 : qAbs Q m 0 (dom m) = some r) (h2 : (dom m).looseBVarsBounded 0 = true) : ClS Q dom m (r :: rs) := by
  intro k hk
  cases k with
  | zero => exact ⟨h1, h2⟩
  | succ k =>
    have := h k (Nat.lt_of_succ_lt_succ hk)
    rw [show m + 1 + k = m + (k + 1) by omega] at this
    exact this

/-- Below the first `Q.nq` binders a term has no free variables. -/
theorem qAbs_nofv {Q : QCtx} {d : Nat} (hd : d ≤ Q.nq) : ∀ (e : Expr) (k : Nat) (r : Expr), qAbs Q d k e = some r → e.fvarLeaves = [] := by
  intro e
  induction e with
  | bvar | sort | const | lit => intro _ _ _; simp only [Expr.fvarLeaves]
  | fvar i T _ =>
    intro k r h
    rw [qAbs] at h
    split at h
    · omega
    · exact nomatch h
  | app f a h1 h2 =>
    intro k r h
    rw [qAbs] at h
    split at h
    · next e1 e2 => rw [Expr.fvarLeaves, h1 _ _ e1, h2 _ _ e2]; rfl
    · exact nomatch h
  | lam f a h1 h2 | forallE f a h1 h2 =>
    intro k r h
    rw [qAbs] at h
    split at h
    · next e1 e2 => rw [Expr.fvarLeaves, h1 _ _ e1, h2 _ _ e2]; rfl
    · exact nomatch h
  | letE t v b h1 h2 h3 =>
    intro k r h
    rw [qAbs] at h
    split at h
    · next e1 e2 e3 => rw [Expr.fvarLeaves, h1 _ _ e1, h2 _ _ e2, h3 _ _ e3]; rfl
    · exact nomatch h
  | proj s i e h1 =>
    intro k r h
    rw [qAbs] at h
    split at h
    · next e1 e2 => rw [Expr.fvarLeaves, h1 _ _ e2]
    · exact nomatch h

theorem CovX.dom {cx : Nat → Option Expr} {t : Expr} (h : CovX cx t) (nq : Nat) (T : Nat → Expr) : ∀ l ∈ t.fvarLeaves, l.2 = domQ nq T cx (nq + l.1) := fun l hl => by
  rw [domQ_cx, h l hl]; rfl

theorem ClS.closes {Q : QCtx} {T : Nat → Expr} {cx : Nat → Option Expr} {rs : List Expr} (h : ClS Q (domQ Q.nq T cx) 0 rs) (hc : ∀ i T, cx i = some T → CovX cx T) : Closes Q (domQ Q.nq T cx) rs := by
  have g : ∀ p (hp : p < rs.length), qAbs Q p 0 (domQ Q.nq T cx p) = some rs[p] ∧ (domQ Q.nq T cx p).looseBVarsBounded 0 = true := fun p hp => by
    have := h p hp; rwa [Nat.zero_add] at this
  refine ⟨fun p hp => ?_, fun p hp => (g p hp).2, fun p hp l hl => ?_⟩
  · rw [(g p hp).1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]; rfl
  · by_cases q : p < Q.nq
    · rw [qAbs_nofv (Nat.le_of_lt q) _ _ _ (g p hp).1] at hl
      exact nomatch hl
    · have e : domQ Q.nq T cx p = (cx (p - Q.nq)).getD (.sort .zero) := by
        rw [← domQ_cx (nq := Q.nq) (T := T), show Q.nq + (p - Q.nq) = p by omega]
      rw [e] at hl
      cases hx : cx (p - Q.nq) with
      | none => rw [hx] at hl; simp only [Option.getD, Expr.fvarLeaves] at hl; exact nomatch hl
      | some U => rw [hx] at hl; exact (hc _ _ hx).dom _ _ l hl

/-- The domains are determined. -/
theorem Closes.uniq {Q : QCtx} {dom : Nat → Expr} {rs rs' : List Expr} (h : Closes Q dom rs) (h' : Closes Q dom rs') (hl : rs.length = rs'.length) : rs = rs' := by
  refine List.ext_getElem hl fun i h1 h2 => ?_
  have := (h.abs i h1).symm.trans (h'.abs i h2)
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at this
  exact Option.some.inj this

/-- The body of a binder over `Prop`. -/
theorem qAbs_lam0 {Q : QCtx} {d : Nat} {e r : Expr} (h : qAbs Q d 0 (.lam e (.sort .zero)) = some r) : ∃ re, r = .lam re (.sort .zero) ∧ qAbs Q d 0 e = some re := by
  rw [qAbs] at h
  split at h
  · next e1 e2 =>
    rw [qAbs] at e2
    obtain rfl := Option.some.inj e2
    exact ⟨_, (Option.some.inj h).symm, e1⟩
  · exact nomatch h
end NM.Blk
#print axioms NM.Blk.ClS.closes
