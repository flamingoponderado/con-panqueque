import ConPanqueque.NM.Blk.AbsRow

/-!
# NM/Blk/AbsOpen: the closed form of a query, opened

`qAbs` is `q_abs_go` (`72_ind0q.pk`) on terms: the constants of the block and the free variables
become the bound variables of a telescope.  **`openLams_foldr`**: what opening a telescope gives.
**`closed_abs`**: opened, the closed form of `e` is `e` with its constants made variables (`AbsR`),
and its domains are the types of the constants and of the variables.
-/

namespace NM.Blk
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory

/-- The block's constants that are variables: their number, their places, and at which levels. -/
structure QCtx where
  nq : Nat
  pos : Name → Option Nat
  lv : Nat → List Level

/-- **`q_abs_go(e, k)`** below `d` binders of the telescope and `k` of the term's own. -/
def qAbs (Q : QCtx) (d : Nat) : Nat → Expr → Option Expr
  | _, .bvar i => some (.bvar i)
  | _, .sort u => some (.sort u)
  | _, .lit l => some (.lit l)
  | k, .const c us =>
    match Q.pos c with
    | none => some (.const c us)
    | some j => if j < d ∧ us = Q.lv j then some (.bvar (d - (j + 1) + k)) else none
  | k, .fvar i _ => if Q.nq + i < d then some (.bvar (d - 1 - (Q.nq + i) + k)) else none
  | k, .app f a =>
    match qAbs Q d k f, qAbs Q d k a with
    | some f', some a' => some (.app f' a')
    | _, _ => none
  | k, .lam t b =>
    match qAbs Q d k t, qAbs Q d (k + 1) b with
    | some t', some b' => some (.lam t' b')
    | _, _ => none
  | k, .forallE t b =>
    match qAbs Q d k t, qAbs Q d (k + 1) b with
    | some t', some b' => some (.forallE t' b')
    | _, _ => none
  | k, .letE t v b =>
    match qAbs Q d k t, qAbs Q d k v, qAbs Q d (k + 1) b with
    | some t', some v', some b' => some (.letE t' v' b')
    | _, _, _ => none
  | k, .proj s i e =>
    match Q.pos s, qAbs Q d k e with
    | none, some e' => some (.proj s i e')
    | _, _ => none

/-- The variables by `ds`: the constant at place `j` is the variable `j` of type `ds j`. -/
def QCtx.K (Q : QCtx) (D : Nat → Expr) (j : Nat) (c : Name) (us : List Level) (T : Expr) : Prop :=
  Q.pos c = some j ∧ us = Q.lv j ∧ T = D j

/-- **The abstraction, opened**, is the term with its constants made variables. -/
theorem qAbs_rel {Q : QCtx} {D : Nat → Expr} {d : Nat} {vs : List Expr}
    (hvs : ∀ p, p < d → vs[d - 1 - p]? = some (.fvar p (D p))) : ∀ (e : Expr) (k : Nat) (r : Expr),
    qAbs Q d k e = some r → e.looseBVarsBounded k = true →
    (∀ l ∈ e.fvarLeaves, Q.nq + l.1 < d → AbsR (Q.K D) Q.nq l.2 (D (Q.nq + l.1))) →
    AbsR (Q.K D) Q.nq e (r.instantiateList vs k) := by
  have hv : ∀ p k, p < d → (Expr.bvar (d - 1 - p + k)).instantiateList vs k = .fvar p (D p) := fun p k hp => by
    rw [instantiateList_bvar_of_get (x := .fvar p (D p)) (Nat.le_add_left _ _)
      (by rw [Nat.add_sub_cancel]; exact hvs p hp) (by simp [Expr.looseBVarsBounded])]
  intro e
  induction e with
  | bvar i =>
    intro k r h hb _
    obtain rfl := Option.some.inj h
    have hi : i < k := by simpa [Expr.looseBVarsBounded] using hb
    rw [Expr.instantiateList, ite_eq_left hi]; exact .bvar i
  | sort u => intro k r h _ _; obtain rfl := Option.some.inj h; rw [Expr.instantiateList]; exact .sort u
  | lit l => intro k r h _ _; obtain rfl := Option.some.inj h; rw [Expr.instantiateList]; exact .lit l
  | const c us =>
    intro k r h _ _
    rw [qAbs] at h
    split at h
    · obtain rfl := Option.some.inj h; rw [Expr.instantiateList]; exact .old c us
    · rename_i j hj
      split at h
      · rename_i hc
        obtain rfl := Option.some.inj h
        rw [show d - (j + 1) + k = d - 1 - j + k by omega, hv j k hc.1]
        exact .new ⟨hj, hc.2, rfl⟩
      · exact nomatch h
  | fvar i A _ =>
    intro k r h _ hl
    rw [qAbs] at h
    split at h
    · rename_i hc
      obtain rfl := Option.some.inj h
      rw [hv _ k hc]
      exact .fvar i (hl (i, A) (by rw [Expr.fvarLeaves]; exact .head _) hc)
    · exact nomatch h
  | app f a i1 i2 =>
    intro k r h hb hl
    rw [qAbs] at h
    split at h
    · rename_i f' a' h1 h2
      obtain rfl := Option.some.inj h
      simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
      rw [Expr.fvarLeaves] at hl
      rw [Expr.instantiateList]
      exact .app (i1 k _ h1 hb.1 fun l m => hl l (List.mem_append_left _ m))
        (i2 k _ h2 hb.2 fun l m => hl l (List.mem_append_right _ m))
    · exact nomatch h
  | lam t b i1 i2 =>
    intro k r h hb hl
    rw [qAbs] at h
    split at h
    · rename_i f' a' h1 h2
      obtain rfl := Option.some.inj h
      simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
      rw [Expr.fvarLeaves] at hl
      rw [Expr.instantiateList]
      exact .lam (i1 k _ h1 hb.1 fun l m => hl l (List.mem_append_left _ m))
        (i2 (k + 1) _ h2 hb.2 fun l m => hl l (List.mem_append_right _ m))
    · exact nomatch h
  | forallE t b i1 i2 =>
    intro k r h hb hl
    rw [qAbs] at h
    split at h
    · rename_i f' a' h1 h2
      obtain rfl := Option.some.inj h
      simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
      rw [Expr.fvarLeaves] at hl
      rw [Expr.instantiateList]
      exact .forallE (i1 k _ h1 hb.1 fun l m => hl l (List.mem_append_left _ m))
        (i2 (k + 1) _ h2 hb.2 fun l m => hl l (List.mem_append_right _ m))
    · exact nomatch h
  | letE t v b i1 i2 i3 =>
    intro k r h hb hl
    rw [qAbs] at h
    split at h
    · rename_i t' v' b' h1 h2 h3
      obtain rfl := Option.some.inj h
      simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
      rw [Expr.fvarLeaves] at hl
      rw [Expr.instantiateList]
      exact .letE (i1 k _ h1 hb.1.1 fun l m => hl l (List.mem_append_left _ (List.mem_append_left _ m)))
        (i2 k _ h2 hb.1.2 fun l m => hl l (List.mem_append_left _ (List.mem_append_right _ m)))
        (i3 (k + 1) _ h3 hb.2 fun l m => hl l (List.mem_append_right _ m))
    · exact nomatch h
  | proj s i e ih =>
    intro k r h hb hl
    rw [qAbs] at h
    split at h
    · rename_i e' _ h1
      obtain rfl := Option.some.inj h
      simp only [Expr.looseBVarsBounded] at hb
      rw [Expr.fvarLeaves] at hl
      rw [Expr.instantiateList]
      exact .proj s i (ih k _ h1 hb hl)
    · exact nomatch h

/-! ## Opening a telescope -/

/-- The variables of a telescope with the raw domains `rs` opened from `i` on, before `vs`. -/
def opVs : Nat → List Expr → List Expr → List Expr
  | _, [], vs => vs
  | i, r :: rs, vs => opVs (i + 1) rs (.fvar i (r.instantiateList vs 0) :: vs)

/-- The opened domains. -/
def opDs : Nat → List Expr → List Expr → List Expr
  | _, [], _ => []
  | i, r :: rs, vs => r.instantiateList vs 0 :: opDs (i + 1) rs (.fvar i (r.instantiateList vs 0) :: vs)

theorem openLams_foldr (b : Expr) : ∀ (rs : List Expr) (i : Nat) (vs : List Expr),
    openLams rs.length i ((rs.foldr Expr.lam b).instantiateList vs 0) =
      some (opDs i rs vs, b.instantiateList (opVs i rs vs) 0)
  | [], _, _ => rfl
  | r :: rs, i, vs => by
    show openLams (rs.length + 1) i ((Expr.lam r (rs.foldr Expr.lam b)).instantiateList vs 0) = _
    rw [Expr.instantiateList, openLams, ← Expr.instantiateList_cons, openLams_foldr b rs]
    rfl

theorem opDs_length : ∀ (rs : List Expr) (i : Nat) (vs : List Expr), (opDs i rs vs).length = rs.length
  | [], _, _ => rfl
  | _ :: rs, i, vs => by rw [opDs, List.length_cons, List.length_cons, opDs_length rs]

theorem opVs_old : ∀ (rs : List Expr) (i : Nat) (vs : List Expr) (q : Nat),
    (opVs i rs vs)[rs.length + q]? = vs[q]?
  | [], _, _, q => by rw [opVs, List.length_nil, Nat.zero_add]
  | r :: rs, i, vs, q => by
    rw [opVs, List.length_cons, show rs.length + 1 + q = rs.length + (q + 1) by omega, opVs_old rs]
    rfl

theorem opVs_get : ∀ (rs : List Expr) (i : Nat) (vs : List Expr) (p : Nat), p < rs.length →
    (opVs i rs vs)[rs.length - 1 - p]? = some (.fvar (i + p) ((opDs i rs vs).getD p default))
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | r :: rs, i, vs, 0, _ => by
    rw [opVs, List.length_cons, show rs.length + 1 - 1 - 0 = rs.length + 0 by omega, opVs_old rs]
    rfl
  | r :: rs, i, vs, p + 1, h => by
    have h' : p < rs.length := Nat.lt_of_succ_lt_succ h
    rw [opVs, List.length_cons, show rs.length + 1 - 1 - (p + 1) = rs.length - 1 - p by omega,
      opVs_get rs _ _ p h', opDs, show i + 1 + p = i + (p + 1) by omega]
    rfl

/-- A domain is opened with the variables before it. -/
theorem opDs_get : ∀ (rs : List Expr) (i : Nat) (vs : List Expr) (p : Nat), p < rs.length →
    (opDs i rs vs).getD p default = (rs.getD p default).instantiateList (opVs i (rs.take p) vs) 0
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | r :: rs, i, vs, 0, _ => rfl
  | r :: rs, i, vs, p + 1, h => by
    rw [opDs, List.take_succ_cons, opVs]
    exact opDs_get rs (i + 1) _ p (Nat.lt_of_succ_lt_succ h)

theorem opDs_take : ∀ (rs : List Expr) (i : Nat) (vs : List Expr) (n p : Nat), p < n → n ≤ rs.length →
    (opDs i (rs.take n) vs).getD p default = (opDs i rs vs).getD p default
  | [], _, _, n, p, h, h' => by simp at h'; omega
  | r :: rs, i, vs, 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | r :: rs, i, vs, n + 1, 0, _, _ => rfl
  | r :: rs, i, vs, n + 1, p + 1, h, h' => by
    rw [List.take_succ_cons, opDs, opDs]
    exact opDs_take rs (i + 1) _ n p (Nat.lt_of_succ_lt_succ h) (Nat.le_of_succ_le_succ h')

/-- **The closed form of a query**: `dom p` is the type of the constant at place `p`, or of the free
variable `p - nq`; `rs` are the domains abstracted. -/
structure Closes (Q : QCtx) (dom : Nat → Expr) (rs : List Expr) : Prop where
  abs : ∀ p, p < rs.length → qAbs Q p 0 (dom p) = some (rs.getD p default)
  cl : ∀ p, p < rs.length → (dom p).looseBVarsBounded 0 = true
  /-- a variable has one type -/
  one : ∀ p, p < rs.length → ∀ l ∈ (dom p).fvarLeaves, l.2 = dom (Q.nq + l.1)

theorem Closes.dom {Q : QCtx} {dom : Nat → Expr} {rs : List Expr} (h : Closes Q dom rs) :
    ∀ p, p < rs.length →
      AbsR (Q.K fun j => (opDs 0 rs []).getD j default) Q.nq (dom p) ((opDs 0 rs []).getD p default) := by
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro hp
    rw [opDs_get rs 0 [] p hp]
    refine qAbs_rel (d := p) (fun j hj => ?_) _ _ _ (h.abs p hp) (h.cl p hp) fun l hl hd => ?_
    · have hlen : (rs.take p).length = p := by rw [List.length_take]; omega
      have q := opVs_get (rs.take p) 0 [] j (by omega)
      rw [hlen, Nat.zero_add, opDs_take rs 0 [] p j hj (Nat.le_of_lt hp)] at q
      exact q
    · rw [h.one p hp l hl]
      exact ih _ hd (Nat.lt_trans hd hp)

/-- **The closed form of `e`, opened.** -/
theorem closed_abs {Q : QCtx} {dom : Nat → Expr} {rs : List Expr} (h : Closes Q dom rs) {e r : Expr}
    (ha : qAbs Q rs.length 0 e = some r) (hc : e.looseBVarsBounded 0 = true)
    (h1 : ∀ l ∈ e.fvarLeaves, l.2 = dom (Q.nq + l.1)) :
    ∃ e', openLams rs.length 0 (rs.foldr Expr.lam r) = some (opDs 0 rs [], e') ∧
      AbsR (Q.K fun j => (opDs 0 rs []).getD j default) Q.nq e e' := by
  have q := openLams_foldr r rs 0 []
  rw [Expr.instantiateList_nil] at q
  refine ⟨_, q, qAbs_rel (d := rs.length) (fun j hj => ?_) _ _ _ ha hc fun l hl hd => ?_⟩
  · have q := opVs_get rs 0 [] j hj
    rwa [Nat.zero_add] at q
  · rw [h1 l hl]; exact h.dom _ hd

#print axioms NM.Blk.closed_abs
end NM.Blk
