import ConPanqueque.Lift.Trial.InsFin

/-!
# Trial: the loops of `ind_install`

**`install_wp`**: the formers, the constructors, the recursors and the tables, given what each step does; then the flags of the literals.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt RuleEnt absN CtOK CtOK' typeLeaf2 peelN sortOf NR RowOf RowG RowB RulesR kindOf)

variable {σ : Type}

/-- The first `n` constants of a list given by numbers and constants. -/
def seqL (c : Nat → Nat) (ci : Nat → ConstantInfo) (n : Nat) : List (Nat × ConstantInfo) := (List.range n).map fun i => (c i, ci i)

theorem seqL_succ (c : Nat → Nat) (ci : Nat → ConstantInfo) (n : Nat) : seqL c ci (n + 1) = seqL c ci n ++ [(c n, ci n)] := by
  unfold seqL; rw [List.range_succ, List.map_append]; rfl

/-- The tables of the first `n` formers. -/
def tabF (c : Nat → Nat) (tb : Nat → Option ProjTable) : Nat → Nat → Option ProjTable
  | 0 => fun _ => none
  | n + 1 => match tb n with | none => tabF c tb n | some t => updN (tabF c tb n) (c n) (some t)

theorem tabF_new {c : Nat → Nat} {tb : Nat → Option ProjTable} {k : Nat} : ∀ {n : Nat}, (∀ i, i < n → c i ≠ k) → tabF c tb n k = none
  | 0, _ => rfl
  | n + 1, h => by
    have ih := tabF_new (tb := tb) (n := n) fun i hi => h i (by omega)
    cases z : tb n <;> simp only [tabF, z]
    · exact ih
    · rw [updN_ne _ _ (Ne.symm (h n (by omega)))]; exact ih

theorem tabF_at {c : Nat → Nat} {tb : Nat → Option ProjTable} : ∀ {n : Nat}, (∀ i j, i < n → j < n → c i = c j → i = j) → ∀ i, i < n → tabF c tb n (c i) = tb i
  | n + 1, h, i, hi => by
    by_cases e : i = n
    · subst e
      have := tabF_new (tb := tb) (n := i) (k := c i) fun j hj e => absurd (h j i (by omega) hi e) (by omega)
      cases z : tb i <;> simp only [tabF, z]
      · exact this
      · rw [updN_self]
    · have ih := tabF_at (tb := tb) (n := n) (fun i j a b => h i j (by omega) (by omega)) i (by omega)
      cases z : tb n <;> simp only [tabF, z]
      · exact ih
      · rw [updN_ne _ _ fun x => e (h i n hi (by omega) x)]; exact ih

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {S0 : SPar} {I : IdMap} {nn : Nat} {fs : State} {m0 : W → W} {φ : HolFfiState σ} {s : St σ}

theorem InsU.far {D : List (Nat × ConstantInfo)} {T : Nat → Option ProjTable} (h : InsU C S0 I nn fs m0 φ D T s) {q : W} (hq : 171798691840 ≤ q.toNat) : s.mem q = m0 q := by
  obtain ⟨_, _, _, _, _, _, _, _, hM, _⟩ := h; exact hM.far hq

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **`ind_install`**, up to the end: every constant of the block is stored, with the tables; what comes then is left to `κ`. -/
theorem install_wp (_hA : DomAll C) (h : InsQ C S0 I nn fs m0 φ [] s) {nt nr : Nat} (hnt : nt ≤ 2 ^ 14) (hnr : nr ≤ 2 ^ 14) (w0 : ld64 C m0 292057776128 = some (nw nt)) (w1 : ld64 C m0 292057776144 = some (nw nr))
    {cT cR : Nat → Nat} {iT iR : Nat → ConstantInfo} {Dc : List (Nat × ConstantInfo)} {tb : Nat → Option ProjTable} (hinj : ∀ i j, i < nt → j < nt → cT i = cT j → i = j)
    (hT : ∀ i, i < nt → ∀ s, InsQ C S0 I nn fs m0 φ (seqL cT iT i) s → wp (Nm.l_ind_inst_type C (nw i)) (fun _ s' => InsQ C S0 I nn fs m0 φ (seqL cT iT i ++ [(cT i, iT i)]) s') X s)
    (hC : ∀ s, InsQ C S0 I nn fs m0 φ (seqL cT iT nt) s → wp (Nm.l_ind_inst_ctors C) (fun _ s' => InsQ C S0 I nn fs m0 φ (seqL cT iT nt ++ Dc) s') X s)
    (hR : ∀ r, r < nr → ∀ s, InsQ C S0 I nn fs m0 φ (seqL cT iT nt ++ Dc ++ seqL cR iR r) s → wp (Nm.l_ind_inst_rec C (nw r)) (fun _ s' => InsQ C S0 I nn fs m0 φ (seqL cT iT nt ++ Dc ++ seqL cR iR r ++ [(cR r, iR r)]) s') X s)
    (hB : ∀ i, i < nt → ∃ p, ld64 C m0 (294003933184 + nw i <<< (4 : Nat)) = some p ∧ ((p = 0 ∧ tb i = none) ∨ (p ≠ 0 ∧ ∃ t, tb i = some t ∧ ∀ T s, InsU C S0 I nn fs m0 φ (seqL cT iT nt ++ Dc ++ seqL cR iR nr) T s → T (cT i) = none →
      wp (Nm.l_ind_inst_table C (nw i) p) (fun _ s' => InsU C S0 I nn fs m0 φ (seqL cT iT nt ++ Dc ++ seqL cR iR nr) (updN T (cT i) (some t)) s') X s)))
    {Q : W → St σ → Prop}
    (κ : ∀ s1, InsU C S0 I nn fs m0 φ (seqL cT iT nt ++ Dc ++ seqL cR iR nr) (tabF cT tb nt) s1 →
      wp (Nm.l_fe_lits_upd C) (fun _ s2 => wp (Nm.l_ind_all_put C) (fun _ s3 => Q 0 s3) X s2.dec) X s1.dec) :
    wp (Nm.l_ind_install C) Q X s := by
  have far : ∀ {D s}, InsQ C S0 I nn fs m0 φ D s → ∀ q : W, 171798691840 ≤ q.toNat → s.mem q = m0 q := fun ⟨_, _, _, _, _, _, _, _, hM, _⟩ q hq => hM.far hq
  show wp (Nm.s_ind_install C).1 _ _ _
  dsimp only [Nm.s_ind_install]
  refine wp_ev ((ld64_congr' (far h _ (by decide))).trans w0) (wp_ev ((ld64_congr' (far h _ (by decide))).trans w1) (wp_retS ?_))
  refine wp_seqI (fun vs s' => vs = [nw nr, nw nt] ∧ InsQ C S0 I nn fs m0 φ (seqL cT iT nt) s') (wp_popS ?_) ?_
  · refine wp_while (fun vs s' => ∃ t, t ≤ nt ∧ vs = [nw t, nw nr, nw nt] ∧ InsQ C S0 I nn fs m0 φ (seqL cT iT t) s') ?_ ⟨0, Nat.zero_le _, rfl, h⟩
    rintro vs s1 ⟨t, htl, rfl, h1⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
    · have : ¬ t < nt := fun x => by rw [ite_eq_left ((nw_ltI (by omega) (by omega)).2 x)] at q; exact absurd q (by decide)
      obtain rfl : t = nt := by omega
      exact ⟨rfl, h1⟩
    have tl : t < nt := Classical.byContradiction fun x => q (by rw [ite_eq_right fun y => x ((nw_ltI (by omega) (by omega)).1 y)])
    refine wp_seqS (wp_call ((hT t tl s1.dec.dec h1).imp (fun _ s2 h2 => wp_pure (X := X) (wp_pure (X := X) (show ∃ _, _ from ⟨t + 1, tl, by simp only [List.set_cons_zero, List.getD_cons_zero]; rw [nwPl1], by rw [seqL_succ]; exact h2⟩))) fun _ _ _ x => wp_throw x))
  rintro _ s1 ⟨rfl, h1⟩
  refine wp_seqS (wp_call ((hC s1.dec h1).imp (fun _ s2 h2 => wp_pure (X := X) ?_) fun _ _ _ x => wp_throw x))
  refine wp_seqI (fun vs s' => vs = [nw nr, nw nt] ∧ InsQ C S0 I nn fs m0 φ (seqL cT iT nt ++ Dc ++ seqL cR iR nr) s') (wp_popS ?_) ?_
  · refine wp_while (fun vs s' => ∃ t, t ≤ nr ∧ vs = [nw t, nw nr, nw nt] ∧ InsQ C S0 I nn fs m0 φ (seqL cT iT nt ++ Dc ++ seqL cR iR t) s') ?_ ⟨0, Nat.zero_le _, rfl, by simpa [seqL] using h2⟩
    rintro vs s1 ⟨t, htl, rfl, h1⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
    · have : ¬ t < nr := fun x => by rw [ite_eq_left ((nw_ltI (by omega) (by omega)).2 x)] at q; exact absurd q (by decide)
      obtain rfl : t = nr := by omega
      exact ⟨rfl, h1⟩
    have tl : t < nr := Classical.byContradiction fun x => q (by rw [ite_eq_right fun y => x ((nw_ltI (by omega) (by omega)).1 y)])
    refine wp_seqS (wp_call ((hR t tl s1.dec.dec h1).imp (fun _ s2 h2 => wp_pure (X := X) (wp_pure (X := X) (show ∃ _, _ from ⟨t + 1, tl, by simp only [List.set_cons_zero, List.getD_cons_zero]; rw [nwPl1], by rw [seqL_succ, ← List.append_assoc]; exact h2⟩))) fun _ _ _ x => wp_throw x))
  rintro _ s3 ⟨rfl, h3⟩
  refine wp_seqI (fun vs s' => vs = [nw nr, nw nt] ∧ InsU C S0 I nn fs m0 φ (seqL cT iT nt ++ Dc ++ seqL cR iR nr) (tabF cT tb nt) s') (wp_popS ?_) ?_
  · refine wp_while (fun vs s' => ∃ t, t ≤ nt ∧ vs = [nw t, nw nr, nw nt] ∧ InsU C S0 I nn fs m0 φ (seqL cT iT nt ++ Dc ++ seqL cR iR nr) (tabF cT tb t) s') ?_ ⟨0, Nat.zero_le _, rfl, h3.tables⟩
    rintro vs s1 ⟨t, htl, rfl, h1⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
    · have : ¬ t < nt := fun x => by rw [ite_eq_left ((nw_ltI (by omega) (by omega)).2 x)] at q; exact absurd q (by decide)
      obtain rfl : t = nt := by omega
      exact ⟨rfl, h1⟩
    have tl : t < nt := Classical.byContradiction fun x => q (by rw [ite_eq_right fun y => x ((nw_ltI (by omega) (by omega)).1 y)])
    obtain ⟨p, p1, p2⟩ := hB t tl
    have ap : (294003933184 + nw t <<< (4 : Nat) : W).toNat = 294003933184 + 16 * t := by
      have e1 : (nw t <<< (4 : Nat) : W).toNat = 16 * t := by rw [BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
      rw [BitVec.toNat_add, e1, show (294003933184 : W).toNat = 294003933184 from rfl]; omega
    refine wp_ev ((ld64_congr' (h1.far (by omega))).trans p1) (wp_popS (wp_seqI (fun vs s' => vs = [p, nw t, nw nr, nw nt] ∧ InsU C S0 I nn fs m0 φ (seqL cT iT nt ++ Dc ++ seqL cR iR nr) (tabF cT tb (t + 1)) s') (wp_ite (fun e => ?_) fun e => ?_) ?_))
    · rcases p2 with ⟨-, p3⟩ | ⟨p3, -⟩
      · exact wp_pure (X := X) ⟨rfl, by unfold tabF; rw [p3]; exact h1⟩
      · exact absurd e p3
    · rcases p2 with ⟨p3, -⟩ | ⟨-, t', p3, p4⟩
      · exact absurd p3 e
      · refine wp_call ((p4 _ s1.dec.dec h1 (tabF_new fun i hi e => absurd (hinj i t (by omega) tl e) (by omega))).imp (fun _ s2 h2 => wp_pure (X := X) ⟨rfl, by unfold tabF; rw [p3]; exact h2⟩) fun _ _ _ x => wp_throw x)
    rintro _ s2 ⟨rfl, h2⟩
    exact wp_pure (X := X) (show ∃ _, _ from ⟨t + 1, tl, by simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ, List.tail]; rw [nwPl1], h2⟩)
  rintro _ s4 ⟨rfl, h4⟩
  refine wp_seqS (wp_call ((κ s4 h4).imp (fun _ s5 h5 => wp_pure (X := X) ?_) fun _ _ _ x => wp_throw x))
  exact wp_seqS (wp_call (h5.imp (fun _ s6 h6 => wp_pure (X := X) (wp_pure (X := X) h6)) fun _ _ _ x => wp_throw x))
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.install_wp
