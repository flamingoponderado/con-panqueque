import ConPanqueque.Lift.Trial.BkJg

/-!
# Trial: the stream's recursors against the generated ones, the pure side

**`shape_of`**, **`rules_of`**, **`doms_of`**, **`recsCheck_of`**, **`kCheck_of`**: con-leche's comparison of the stored recursors with the generated family, from its steps, place by place.
-/

namespace ConPanqueque.Lift.Front
open ConLeche
open NM.Blk

theorem instMax_at : ∀ {as : List Expr} {e : Expr}, Expr.instPisAt as e = instMax as e
  | [], _ => rfl
  | a :: as, .forallE d b => by rw [Expr.instPisAt, instMax, instMax_at]
  | _ :: _, .bvar _ | _ :: _, .fvar .. | _ :: _, .sort _ | _ :: _, .const .. | _ :: _, .app .. | _ :: _, .lam .. | _ :: _, .letE .. | _ :: _, .lit _ | _ :: _, .proj .. => rfl

theorem shape_of {rec : Name} : ∀ {rs : List RecRule} {cs : List (ConstantVal × Nat)}, rs.length = cs.length → (∀ i (h : i < rs.length) (h' : i < cs.length), rs[i].ctor = cs[i].1.name ∧ rs[i].nfields = cs[i].2) →
    streamRulesShape (m := CheckM) rec rs cs = .ok ()
  | [], [], _, _ => rfl
  | r :: rs, c :: cs, hl, h => by
    obtain ⟨h1, h2⟩ := h 0 (Nat.succ_pos _) (Nat.succ_pos _)
    simp only [List.getElem_cons_zero] at h1 h2
    unfold streamRulesShape
    rw [ite_eq_left (by rw [h1, h2]; simp)]
    exact shape_of (Nat.succ.inj hl) fun i h1 h2 => h (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)

theorem rules_of {ops : CheckerOps CheckM} {fe : FEnv} {rec : Name} {lps : List Name} {rP : Nat} : ∀ {rs : List RecRule} {gs : List Expr}, rs.length = gs.length →
    (∀ i (h : i < rs.length) (h' : i < gs.length), ruleBinds (m := CheckM) rec rP rs[i] = .ok () ∧ (rs[i].rhs = gs[i] ∨ ruleAgree ops fe rec rs[i].ctor lps rs[i].rhs gs[i] = .ok ())) → streamRulesCheck ops fe rec lps rP rs gs = .ok ()
  | [], [], _, _ => rfl
  | r :: rs, g :: gs, hl, h => by
    obtain ⟨h1, h2⟩ := h 0 (Nat.succ_pos _) (Nat.succ_pos _)
    have ht := rules_of (ops := ops) (fe := fe) (rec := rec) (lps := lps) (rP := rP) (rs := rs) (gs := gs) (Nat.succ.inj hl) fun i h1 h2 => h (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
    simp only [List.getElem_cons_zero] at h1 h2
    unfold streamRulesCheck
    rw [h1]
    simp only [bind, Except.bind]
    by_cases c : (r.rhs == g) = true
    · rw [ite_eq_left c]; exact ht
    · rw [ite_eq_right c, h2.resolve_left fun e => c (by simp [e])]; exact ht

theorem doms_of {ops : CheckerOps CheckM} {env : Env} {rec : Name} {sf gd : List Expr} : ∀ {k j : Nat}, j + k ≤ sf.length → j + k ≤ gd.length →
    (∀ i (h : i < sf.length) (h' : i < gd.length), j ≤ i → i < j + k → ops.isDefEq env i sf[i].fvarTypeD gd[i] = .ok true) → recDomsAt ops env rec sf gd j k = .ok ()
  | 0, _, _, _, _ => rfl
  | k + 1, j, h1, h2, h => by
    unfold recDomsAt
    rw [List.getElem?_eq_getElem (show j < sf.length by omega), List.getElem?_eq_getElem (show j < gd.length by omega)]
    simp only [unwrapOr, bind, Except.bind, pure, Except.pure]
    rw [h j (by omega) (by omega) (Nat.le_refl _) (by omega)]
    exact doms_of (by omega) (by omega) fun i hi hi' a b => h i hi hi' (by omega) (by omega)

theorem recsCheck_of {ops : CheckerOps CheckM} {fe : FEnv} : ∀ {rcs : List RecShape} {gs : List (ConstantVal × TargetMajor × List Expr)}, rcs.length = gs.length →
    (∀ i (h : i < rcs.length) (h' : i < gs.length), streamRecCheck ops fe rcs[i] gs[i] = .ok ()) → streamRecsCheck ops fe rcs gs = .ok ()
  | [], [], _, _ => rfl
  | r :: rcs, g :: gs, hl, h => by
    unfold streamRecsCheck
    rw [show streamRecCheck ops fe r g = .ok () from h 0 (Nat.succ_pos _) (Nat.succ_pos _)]
    exact recsCheck_of (Nat.succ.inj hl) fun i h1 h2 => h (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)

theorem kCheck_of {p : BlockShape} : ∀ {rcs : List RecShape} {gs : List (ConstantVal × TargetMajor × List Expr)}, rcs.length = gs.length →
    (∀ i (h : i < rcs.length) (h' : i < gs.length), (p.noRules = true → rcs[i].rules = []) ∧ rcs[i].isK = recKExpected p gs[i].2.1) → streamKCheck (m := CheckM) p rcs gs = .ok ()
  | [], [], _, _ => rfl
  | r :: rcs, g :: gs, hl, h => by
    obtain ⟨h1, h2⟩ := h 0 (Nat.succ_pos _) (Nat.succ_pos _)
    simp only [List.getElem_cons_zero] at h1 h2
    unfold streamKCheck
    rw [ite_eq_right (by
      intro q
      obtain ⟨q1, q2⟩ := Bool.and_eq_true_iff.1 q
      rw [h1 q1] at q2; exact absurd q2 (by decide)), ite_eq_left (by rw [h2]; simp)]
    exact kCheck_of (Nat.succ.inj hl) fun i h1 h2 => h (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)

end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.rules_of
#print axioms ConPanqueque.Lift.Front.doms_of
#print axioms ConPanqueque.Lift.Front.kCheck_of
