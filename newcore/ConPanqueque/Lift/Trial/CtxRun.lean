import ConPanqueque.Lift.Trial.RecChk
import ConPanqueque.NM.L2.Ctx

/-!
# Trial: runs of the model of `nm_ctx`

**`runs_ctx_step`**: one binder of the walk, then the rest of it.  **`runs_ctx0`**, **`runs_ctx1`**,
**`runs_ctx2`**: the end of the walk in the three modes.  **`runs_ctx`**: the whole.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName addK optW)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open NM.L2

section
variable {ops : AtomOps} {In : Nat × Nat → Nat → Nat → K (T2 × Pend2)} {Wh : Nat × Nat → Nat → K Nat}
  {Cv : Nat × Nat → Nat → Nat → K Bool} {Ck : Nat × Nat → T2 → Nat → K Bool}
  {fs fs1 fs2 fs3 fs4 fs5 fs6 fs7 : State}

theorem runs_ctx_step {n i a b fa fb dn a' b' u d x ga gb : Nat} {t : T2} {r : List Nat × (Nat × Nat) × (Nat × Nat)}
    (ha : nodeRow fs a = some (.lam dn a')) (hb : nodeRow fs b = some (.lam dn b'))
    (h1 : Runs (fun k => dropN2 (In k) dn fa) fs t fs1) (h2 : Runs (fun k => ensureSortT2 (Wh k) t) fs1 u fs2)
    (h3 : Evals ops false dn fa fs2 d fs3) (h4 : fresh2 i d fs3 = .ok (x, fs4)) (h5 : frMake fa a' [x] fs4 = .ok (ga, fs5))
    (h6 : frMake fb b' [x] fs5 = .ok (gb, fs6)) (h7 : Runs (fun k => ctxWalk2 ops k.1 (In k) (Wh k) n (i + 1) a' b' ga gb) fs6 r fs7) :
    Runs (fun k => ctxWalk2 ops k.1 (In k) (Wh k) (n + 1) i a b fa fb) fs (u :: r.1, r.2) fs7 := by
  refine Runs.eq (k := fun k => (dropN2 (In k) dn fa >>= ensureSortT2 (Wh k)) >>= fun u =>
    K.lift (eval ops false k.1 dn fa) >>= fun d => K.lift (fresh2 i d) >>= fun x => K.lift (frMake fa a' [x]) >>= fun fa' =>
      K.lift (frMake fb b' [x]) >>= fun fb' => ctxWalk2 ops k.1 (In k) (Wh k) n (i + 1) a' b' fa' fb' >>= fun r => pure (u :: r.1, r.2)) ?_ fun k => ?_
  · exact (h1.bind (g := fun k => ensureSortT2 (Wh k)) h2).bind (runs_ev h3 (runs_lf h4 (runs_lf h5 (runs_lf h6 (h7.bind (Runs.pure _ _))))))
  · rw [ctxWalk2, read_bind]
    simp only [ha, hb, ite_eq_left]

theorem runs_ctx0 {a fa b fb : Nat} {t : T2} (h1 : Runs (fun k => dropN2 (In k) a fa) fs t fs1) :
    Runs (fun k => ctxEnd2 ops k.1 (In k) (Wh k) (Cv k) (Ck k) 0 a fa b fb) fs true fs1 := by
  unfold ctxEnd2
  exact h1.bind (runs_if rfl (Runs.pure _ _))

theorem runs_ctx1 {a fa b fb va vb : Nat} {t t' : T2} {r : Bool} (h1 : Runs (fun k => dropN2 (In k) a fa) fs t fs1)
    (h2 : Runs (fun k => dropN2 (In k) b fb) fs1 t' fs2) (h3 : Evals ops false a fa fs2 va fs3) (h4 : Evals ops false b fb fs3 vb fs4)
    (h5 : Runs (fun k => Cv k va vb) fs4 r fs5) :
    Runs (fun k => ctxEnd2 ops k.1 (In k) (Wh k) (Cv k) (Ck k) 1 a fa b fb) fs r fs5 := by
  unfold ctxEnd2
  exact h1.bind (runs_el (by decide) (h2.bind (runs_if rfl (runs_ev h3 (runs_ev h4 h5)))))

theorem runs_ctx2 {mode a fa b fb u vb : Nat} {t t' : T2} {r : Bool} (hm : mode ≠ 0) (hm' : mode ≠ 1)
    (h1 : Runs (fun k => dropN2 (In k) a fa) fs t fs1)
    (h2 : Runs (fun k => dropN2 (In k) b fb) fs1 t' fs2) (h3 : Runs (fun k => ensureSortT2 (Wh k) t') fs2 u fs3) (h4 : Evals ops false b fb fs3 vb fs4)
    (h5 : Runs (fun k => Ck k t vb) fs4 r fs5) :
    Runs (fun k => ctxEnd2 ops k.1 (In k) (Wh k) (Cv k) (Ck k) mode a fa b fb) fs r fs5 := by
  unfold ctxEnd2
  exact h1.bind (runs_el hm (h2.bind (runs_el hm' (h3.bind (runs_ev h4 h5)))))

theorem runs_ctx {n a b mode f0 : Nat} {r : List Nat × (Nat × Nat) × (Nat × Nat)} {q : Bool} (h1 : rootF0 fs = .ok (f0, fs1))
    (h2 : Runs (fun k => ctxWalk2 ops k.1 (In k) (Wh k) n 0 a b f0 f0) fs1 r fs2)
    (h3 : Runs (fun k => ctxEnd2 ops k.1 (In k) (Wh k) (Cv k) (Ck k) mode r.2.1.1 r.2.1.2 r.2.2.1 r.2.2.2) fs2 q fs3) :
    Runs (fun k => ctx2 ops k.1 (In k) (Wh k) (Cv k) (Ck k) n a b mode) fs (r.1, q) fs3 := by
  unfold ctx2
  exact runs_lf h1 (h2.bind (h3.bind (Runs.pure _ _)))
end

/-- **The judgement below telescopes at a level of the tower.** -/
noncomputable def towCtx (slot : Nat → Nat → Nat) (cmp : LvlCmp) (n a b mode : Nat) (i : Nat × Nat) : K (List Nat × Bool) :=
  ctx2 (lvlOps slot) i.1 (towF slot cmp i) (towWh slot cmp i) (towCv slot cmp i) (towCk slot cmp (i.1, i.2 + 1)) n a b mode
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.runs_ctx_step
#print axioms ConPanqueque.Lift.Stores.runs_ctx
