import ConPanqueque.NM.Blk.Asked

/-!
# NM/Blk/Scope: the scoping tests of a closed form are those of the open term

A query tests the closed form once: its constants are in the environment before the block, its level
parameters are those of the block.  **`qAbs_sco`**, **`Closes.sco`**: then the open terms pass the same tests
in an environment that has the block's constants too.
-/

namespace NM.Blk
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Verify (Res)

/-- The constants of `e` are in `env`, and its level parameters among `ps` if `lp` is given. -/
def Sco (env : Env) (lp : Option (List Name)) (e : Expr) : Prop := e.constsResolve env = true ∧ ∀ ps, lp = some ps → e.allLevelParamsDefined ps = true

/-- **The block's constants are in `env'`**, their level lists within `ps`. -/
structure QIn (Q : QCtx) (env env' : Env) (lp : Option (List Name)) : Prop where
  old : ∀ n, (env.find? n).isSome = true → (env'.find? n).isSome = true
  new : ∀ {c j}, Q.pos c = some j → (env'.find? c).isSome = true
  lv : ∀ {c j}, Q.pos c = some j → ∀ ps, lp = some ps → (Q.lv j).all (Level.allParamsDefined ps) = true

variable {Q : QCtx} {env env' : Env} {lp : Option (List Name)}

theorem qAbs_sco (hQ : QIn Q env env' lp) {d : Nat} : ∀ (e : Expr) (k : Nat) (r : Expr), qAbs Q d k e = some r →
    (∀ l ∈ e.fvarLeaves, Q.nq + l.1 < d → Sco env' lp l.2) → Sco env lp r → Sco env' lp e := by
  intro e
  induction e with
  | bvar | sort | lit =>
    intro k r h _ hr
    rw [qAbs] at h
    obtain rfl := Option.some.inj h
    exact ⟨Expr.constsResolve_of_find hQ.old hr.1, hr.2⟩
  | const c us =>
    intro k r h _ hr
    rw [qAbs] at h
    split at h
    · obtain rfl := Option.some.inj h
      exact ⟨Expr.constsResolve_of_find hQ.old hr.1, hr.2⟩
    · next j e =>
      split at h
      · next q => exact ⟨by rw [Expr.constsResolve]; exact hQ.new e, fun ps hp => by rw [Expr.allLevelParamsDefined, q.2]; exact hQ.lv e ps hp⟩
      · exact nomatch h
  | fvar i T _ =>
    intro k r h hl _
    rw [qAbs] at h
    split at h
    · next q =>
      have := hl (i, T) (by rw [Expr.fvarLeaves]; exact .head _) q
      exact ⟨by rw [Expr.constsResolve]; exact this.1, fun ps hp => by rw [Expr.allLevelParamsDefined]; exact this.2 ps hp⟩
    · exact nomatch h
  | app f a h1 h2 | lam f a h1 h2 | forallE f a h1 h2 =>
    intro k r h hl hr
    rw [qAbs] at h
    split at h
    · next e1 e2 =>
      obtain rfl := Option.some.inj h
      rw [Expr.fvarLeaves] at hl
      simp only [Sco, Expr.constsResolve, Expr.allLevelParamsDefined, Bool.and_eq_true] at hr
      have a1 := h1 _ _ e1 (fun l q => hl l (List.mem_append_left _ q)) ⟨hr.1.1, fun p q => (hr.2 p q).1⟩
      have a2 := h2 _ _ e2 (fun l q => hl l (List.mem_append_right _ q)) ⟨hr.1.2, fun p q => (hr.2 p q).2⟩
      simp only [Sco, Expr.constsResolve, Expr.allLevelParamsDefined, Bool.and_eq_true]
      exact ⟨⟨a1.1, a2.1⟩, fun p q => ⟨a1.2 p q, a2.2 p q⟩⟩
    · exact nomatch h
  | letE t v b h1 h2 h3 =>
    intro k r h hl hr
    rw [qAbs] at h
    split at h
    · next e1 e2 e3 =>
      obtain rfl := Option.some.inj h
      rw [Expr.fvarLeaves] at hl
      simp only [Sco, Expr.constsResolve, Expr.allLevelParamsDefined, Bool.and_eq_true] at hr
      have a1 := h1 _ _ e1 (fun l q => hl l (List.mem_append_left _ (List.mem_append_left _ q))) ⟨hr.1.1.1, fun p q => (hr.2 p q).1.1⟩
      have a2 := h2 _ _ e2 (fun l q => hl l (List.mem_append_left _ (List.mem_append_right _ q))) ⟨hr.1.1.2, fun p q => (hr.2 p q).1.2⟩
      have a3 := h3 _ _ e3 (fun l q => hl l (List.mem_append_right _ q)) ⟨hr.1.2, fun p q => (hr.2 p q).2⟩
      simp only [Sco, Expr.constsResolve, Expr.allLevelParamsDefined, Bool.and_eq_true]
      exact ⟨⟨⟨a1.1, a2.1⟩, a3.1⟩, fun p q => ⟨⟨a1.2 p q, a2.2 p q⟩, a3.2 p q⟩⟩
    · exact nomatch h
  | proj s i e h1 =>
    intro k r h hl hr
    rw [qAbs] at h
    split at h
    · next e1 e2 =>
      obtain rfl := Option.some.inj h
      rw [Expr.fvarLeaves] at hl
      simp only [Sco, Expr.constsResolve, Expr.allLevelParamsDefined, Bool.and_eq_true] at hr
      have a1 := h1 _ _ e2 hl ⟨hr.1.2, hr.2⟩
      simp only [Sco, Expr.constsResolve, Expr.allLevelParamsDefined, Bool.and_eq_true]
      exact ⟨⟨hQ.old _ hr.1.1, a1.1⟩, a1.2⟩
    · exact nomatch h

theorem sco_lams {e : Expr} : ∀ {rs : List Expr}, Sco env lp (rs.foldr Expr.lam e) → (∀ r ∈ rs, Sco env lp r) ∧ Sco env lp e
  | [], h => ⟨fun _ q => (nomatch q), h⟩
  | r :: rs, h => by
    simp only [List.foldr_cons, Sco, Expr.constsResolve, Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := sco_lams (rs := rs) ⟨h.1.2, fun p q => (h.2 p q).2⟩
    exact ⟨fun x q => (List.mem_cons.1 q).elim (fun e => e ▸ ⟨h.1.1, fun p q => (h.2 p q).1⟩) (h1 x), h2⟩

/-- **The types of the telescope, and a term below it.** -/
theorem Closes.sco {dom : Nat → Expr} {rs : List Expr} {ra : Expr} (hC : Closes Q dom rs) (hQ : QIn Q env env' lp) (h : Sco env lp (rs.foldr Expr.lam ra)) :
    (∀ p, p < rs.length → Sco env' lp (dom p)) ∧ ∀ {a : Expr}, qAbs Q rs.length 0 a = some ra → (∀ l ∈ a.fvarLeaves, l.2 = dom (Q.nq + l.1)) → Sco env' lp a := by
  obtain ⟨h1, h2⟩ := sco_lams h
  have hd : ∀ p, p < rs.length → Sco env' lp (dom p) := by
    intro p
    induction p using Nat.strongRecOn with
    | _ p ih =>
      intro hp
      refine qAbs_sco hQ _ _ _ (hC.abs p hp) (fun l hl hlt => ?_) (h1 _ ?_)
      · rw [hC.one p hp l hl]; exact ih _ hlt (Nat.lt_trans hlt hp)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]; exact List.getElem_mem hp
  exact ⟨hd, fun ha hl => qAbs_sco hQ _ _ _ ha (fun l q hlt => by rw [hl l q]; exact hd _ hlt) h2⟩

/-- **What the tests of a query's closed form say of its terms.** -/
theorem Asked.sco {V : Type _} [SetTheory V] {M : Name → List Nat → V} {T : Nat → Expr} {cx : Nat → Option Expr} {d mode : Nat} {us : List Level} {a b : Expr} (h : Asked env M Q T cx d mode us a b) (hQ : QIn Q env env' none) :
    (∀ p, p < Q.nq + d → Res env' (domQ Q.nq T cx p)) ∧ Res env' a ∧ Res env' b := by
  obtain ⟨rs, ra, rb, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  rw [← h2] at h3 h4 ⊢
  obtain ⟨p1, p2⟩ := h1.sco (lp := none) hQ ⟨(tyB_sound h9).2.2, fun _ q => nomatch q⟩
  obtain ⟨-, p3⟩ := h1.sco (lp := none) hQ ⟨(tyB_sound h10).2.2, fun _ q => nomatch q⟩
  exact ⟨fun p hp => (p1 p hp).1, (p2 h3 (h7.dom _ _)).1, (p3 h4 (h8.dom _ _)).1⟩

/-- **The scoping of a checked type**: its constants, and its level parameters. -/
def ScoQ (env : Env) (Q : QCtx) (T : Nat → Expr) (cx : Nat → Option Expr) (d : Nat) (ps : List Name) (e : Expr) : Prop :=
  ∃ rs re b, Closes Q (domQ Q.nq T cx) rs ∧ rs.length = Q.nq + d ∧ qAbs Q (Q.nq + d) 0 (.lam e b) = some re ∧ (∀ l ∈ (Expr.lam e b).fvarLeaves, cx l.1 = some l.2) ∧ (rs.foldr Expr.lam re).allLevelParamsDefined ps = true ∧
    tyB env (rs.foldr Expr.lam re) = true

theorem ScoQ.says {T : Nat → Expr} {cx : Nat → Option Expr} {d : Nat} {ps : List Name} {e : Expr} (h : ScoQ env Q T cx d ps e) (hQ : QIn Q env env' (some ps)) : Res env' e ∧ e.allLevelParamsDefined ps = true := by
  obtain ⟨rs, re, b, h1, h2, h3, h4, h5, h6⟩ := h
  rw [← h2] at h3
  obtain ⟨-, p2⟩ := h1.sco hQ ⟨(tyB_sound h6).2.2, fun p q => Option.some.inj q ▸ h5⟩
  have := p2 h3 (CovX.dom h4 _ _)
  simp only [Sco, Expr.constsResolve, Expr.allLevelParamsDefined, Bool.and_eq_true] at this
  exact ⟨this.1.1, (this.2 ps rfl).1⟩
end NM.Blk
#print axioms NM.Blk.Asked.sco
#print axioms NM.Blk.ScoQ.says
