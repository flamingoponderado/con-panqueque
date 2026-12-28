import ConPanqueque.Lift.Trial.PfTab
import ConPanqueque.Lift.Trial.CvTower

/-!
# Trial: `is_proof`

**`is_proof_wp`**: the reader of classes, the verdict in the flags, the cheap filter, the full rows.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName addK optW)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open NM.L2

variable {σ : Type}

/-! ### The model's side -/

section
variable {cmp : LvlCmp} {Wc Wh Iv : Nat × Nat → Nat → K Nat} {InP : Nat × Nat → Nat → K (T2 × Pend2)} {fs fs1 fs2 fs3 fs4 fs' : State} {v r1 t tt w : Nat} {r : Bool}

theorem runs_pf_hit {c : Nat × Nat → K Bool} (h : NM.assoc v fs.c.t.prf = some r) : Runs (fun k => memo2 (getPrf2 v) (putPrf2 v) (c k)) fs r fs := by
  unfold memo2 getPrf2
  exact runs_rd (g := fun s : State => NM.assoc v s.c.t.prf) (by rw [h]; exact Runs.pure _ _)

theorem runs_pf_miss {c : Nat × Nat → K Bool} (h : NM.assoc v fs.c.t.prf = none) (h1 : Runs c fs r fs1) :
    Runs (fun k => memo2 (getPrf2 v) (putPrf2 v) (c k)) fs r (setT (setPf ((v, r) :: fs1.c.t.prf)) fs1) := by
  unfold memo2 getPrf2
  refine runs_rd (g := fun s : State => NM.assoc v s.c.t.prf) ?_
  rw [h]
  have h2 : Runs (fun _ => putPrf2 v r) fs1 () (setT (setPf ((v, r) :: fs1.c.t.prf)) fs1) := ⟨0, _, fun _ _ _ => rfl⟩
  exact h1.bind (g := fun _ r => putPrf2 v r >>= fun _ => pure r) (h2.bind (Runs.pure _ _))

/-- What follows the cheap filter. -/
def pfK (cmp : LvlCmp) (Wh : Nat × Nat → Nat → K Nat) (InP : Nat × Nat → Nat → K (T2 × Pend2)) (v : Nat) (k : Nat × Nat) (f : Bool) : K Bool := match f with
  | false => pure false
  | true => isProofFull2 cmp (Wh k) (InP k) v

/-- What `is_proof_full` computes when it has no verdict. -/
def pfBody (cmp : LvlCmp) (Wc Wh Iv : Nat × Nat → Nat → K Nat) (InP : Nat × Nat → Nat → K (T2 × Pend2)) (v : Nat) (k : Nat × Nat) : K Bool :=
  isProofFilter2 cmp (Wc k) (Wh k) (Iv k) v >>= pfK cmp Wh InP v k

theorem runs_pb_f (h : Runs (fun k => isProofFilter2 cmp (Wc k) (Wh k) (Iv k) v) fs false fs') : Runs (pfBody cmp Wc Wh Iv InP v) fs false fs' :=
  h.bind (g := pfK cmp Wh InP v) (Runs.pure _ _)
theorem runs_pb_t (h : Runs (fun k => isProofFilter2 cmp (Wc k) (Wh k) (Iv k) v) fs true fs1) (h2 : Runs (fun k => isProofFull2 cmp (Wh k) (InP k) v) fs1 r fs') : Runs (pfBody cmp Wc Wh Iv InP v) fs r fs' :=
  h.bind (g := pfK cmp Wh InP v) h2

theorem runs_fl_lam (h : isLam2 fs v = true) : Runs (fun k => isProofFilter2 cmp (Wc k) (Wh k) (Iv k) v) fs false fs := by
  unfold isProofFilter2
  exact runs_rd (g := fun s : State => isLam2 s v) (by simp only [h, ite_true]; exact Runs.pure _ _)
theorem runs_fl_lam1 (h : isLam2 fs v = false) (h1 : Runs (fun k => Wc k v) fs r1 fs1) (h2 : isLam2 fs1 r1 = true) : Runs (fun k => isProofFilter2 cmp (Wc k) (Wh k) (Iv k) v) fs false fs1 := by
  unfold isProofFilter2
  refine runs_rd (g := fun s : State => isLam2 s v) ?_
  simp only [h, Bool.false_eq_true, ite_false]
  exact h1.bind (runs_rd (g := fun s : State => isLam2 s r1) (by simp only [h2, ite_true]; exact Runs.pure _ _))
theorem runs_fl (h : isLam2 fs v = false) (h1 : Runs (fun k => Wc k v) fs r1 fs1) (h2 : isLam2 fs1 r1 = false) (h3 : Runs (fun k => Iv k r1) fs1 t fs2) (h4 : Runs (fun k => Iv k t) fs2 tt fs3)
    (h5 : Runs (fun k => Wh k tt) fs3 w fs4) : Runs (fun k => isProofFilter2 cmp (Wc k) (Wh k) (Iv k) v) fs (sortZero cmp fs4 w) fs4 := by
  unfold isProofFilter2
  refine runs_rd (g := fun s : State => isLam2 s v) ?_
  simp only [h, Bool.false_eq_true, ite_false]
  refine h1.bind (runs_rd (g := fun s : State => isLam2 s r1) ?_)
  simp only [h2, Bool.false_eq_true, ite_false]
  exact h3.bind (h4.bind (h5.bind (runs_rd (g := fun s : State => sortZero cmp s w) (Runs.pure _ _))))

theorem runs_fu_lam {n f : Nat} (h1 : Runs (fun k => dropP2 (InP k) v) fs (.lamTy n f) fs1) (hn : ∃ d b, nodeRow fs1 n = some (.lam d b)) : Runs (fun k => isProofFull2 cmp (Wh k) (InP k) v) fs false fs1 := by
  obtain ⟨d, b, hn⟩ := hn
  unfold isProofFull2
  refine h1.bind (runs_rd (g := fun s => tyQ s (.lamTy n f)) ?_)
  simp only [tyQ, hn]; exact Runs.pure _ _
theorem runs_fu_val (h1 : Runs (fun k => dropP2 (InP k) v) fs (.val t) fs1) (h2 : Runs (fun k => propType2 cmp (Wh k) (InP k) t) fs1 r fs') : Runs (fun k => isProofFull2 cmp (Wh k) (InP k) v) fs r fs' := by
  unfold isProofFull2
  refine h1.bind (runs_rd (g := fun s => tyQ s (.val t)) ?_)
  exact h2
end

/-! ### At a level of the tower -/

section
variable (slot : Nat → Nat → Nat) (cmp : LvlCmp)

/-- `is_proof` at a level. -/
noncomputable def towPf (i : Nat × Nat) (v : Nat) : K Bool := isProofOf (lvlOps slot) (lvlInst slot) litOps lvlLo cmp i.1 (towOr slot cmp i.1) i.2 v

theorem towPf_eq (i : Nat × Nat) (v : Nat) : towPf slot cmp i v = fastRd (lvlOps slot) (lvlInst slot) cmp v >>= fun c => match c with
    | some r => pure r
    | none => memo2 (getPrf2 v) (putPrf2 v) (pfBody cmp (towWc slot cmp true) (towWh slot cmp) (towIv slot cmp) (towP slot cmp) v i) := rfl

/-- An answer at a level is the answer of the oracle one level up. -/
theorem towPf_up {v : Nat} {fs fs' : State} {r : Bool} (h : Runs (fun i => towPf slot cmp i v) fs r fs') : Runs (fun i => (towO (lvlOps slot) (lvlInst slot) litOps lvlLo cmp i).isProof v) fs r fs' := by
  obtain ⟨N, seg, h⟩ := h
  refine ⟨N + 1, seg, fun (k, n) hk _ => ?_⟩
  have hk : N + 1 ≤ k := hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have q := h (j, j) (by show N ≤ j; omega) (by show N ≤ j; omega)
  have ho := Mono.orcAt2_up (lvlOps slot) (lvlInst slot) litOps lvlLo cmp (Nat.le_succ j) j j (Nat.le_refl j)
  have hw := Mono.isProofOf_up (lvlOps slot) (lvlInst slot) litOps lvlLo cmp ho (Nat.le_succ j) (Nat.le_refl j) v
  rcases hw.at_ fs with e | e
  · exact absurd (q.symm.trans e) (by simp)
  · exact e.symm.trans q

/-- An answer of `cv` at no type, without a budget, is the answer of the oracle one level up. -/
theorem towC_up {u v : Nat} {fs fs' : State} {r : Bool} (h : Runs (fun i => towC slot cmp i u v none) (setT (fun t => { t with burn := none }) fs) r fs') :
    Runs (fun i => (towO (lvlOps slot) (lvlInst slot) litOps lvlLo cmp i).conv u v) fs r (setT (fun t => { t with burn := fs.c.t.burn }) fs') := by
  obtain ⟨N, seg, h⟩ := h
  refine ⟨N + 1, seg, fun (k, n) hk _ => ?_⟩
  have hk : N + 1 ≤ k := hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have q : withBurn2 none (towC slot cmp (j, j) u v none) fs = .ok r (setT (fun t => { t with burn := fs.c.t.burn }) fs') seg := by
    have e : towC slot cmp (j, j) u v none (setT (fun t => { t with burn := none }) fs) = .ok r fs' seg := h (j, j) (by show N ≤ j; omega) (by show N ≤ j; omega)
    unfold withBurn2; rw [e]
  have hw := (Mono.step2_up (lvlOps slot) (lvlInst slot) litOps lvlLo cmp (Mono.orcAt2_up (lvlOps slot) (lvlInst slot) litOps lvlLo cmp (Nat.le_succ j) j j (Nat.le_refl j)) (Nat.le_succ j) (Nat.le_refl j)).conv u v
  rcases hw.at_ fs with e | e
  · exact absurd (q.symm.trans e) (by simp)
  · exact e.symm.trans q

/-- **The oracle's `cv` inside inference** is that of the level. -/
theorem towC_cv {u v : Nat} {fs fs' : State} {r : Bool} (h : Runs (fun i => towC slot cmp i u v none) (setT (fun t => { t with burn := none }) fs) r fs') :
    Runs (fun i => towCv slot cmp i u v) fs r (setT (fun t => { t with burn := fs.c.t.burn }) fs') := by
  obtain ⟨N, seg, h⟩ := towC_up slot cmp h
  exact ⟨N, seg, fun i h1 _ => h (i.1, i.1) h1 h1⟩
end
end ConPanqueque.Lift.Stores
