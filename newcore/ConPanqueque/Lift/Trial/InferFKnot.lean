import ConPanqueque.Lift.Trial.InferValF
import ConPanqueque.Lift.Trial.InferKnot

/-!
# Trial: the recursion of the full grade

**`full_tower`**: `infer(n, env, 1)`, `infer_val_full_x` and `check_lam` are the model's `infer2`, `inferP2` and `check2`, by induction on the clock, from reduction, the cheap type of
a value and `cv` for fewer clock units.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open NM.L2 (FCell AtomOps InstOps LitOps LvlOps LvlCmp State NRec K VOK T2 Pend2 TKey nodeRow whnf2 leaf2 infer2 inferP2 check2 checkT2 check2_succ partsOf orcOf dropN2)

variable {σ : Type}

section
variable (slot : Nat → Nat → Nat) (cmp : LvlCmp)

/-- The oracle of conversion at a level of the tower. -/
noncomputable def towCv (i : Nat × Nat) : Nat → Nat → K Bool := (orcOf (lvlOps slot) (lvlInst slot) litOps (partsOf (lvlOps slot) (lvlInst slot) litOps lvlLo cmp i.1) i.1 (towO (lvlOps slot) (lvlInst slot) litOps lvlLo cmp (i.1, 0))).cv

/-- Full inference at a level of the tower. -/
noncomputable def towF (i : Nat × Nat) : Nat → Nat → K (T2 × Pend2) :=
  infer2 (lvlOps slot) lvlLo (leaf2 (lvlOps slot) lvlLo) (orcOf (lvlOps slot) (lvlInst slot) litOps (partsOf (lvlOps slot) (lvlInst slot) litOps lvlLo cmp i.1) i.1 (towO (lvlOps slot) (lvlInst slot) litOps lvlLo cmp (i.1, 0)))
    ((partsOf (lvlOps slot) (lvlInst slot) litOps lvlLo cmp i.1).arms (towO (lvlOps slot) (lvlInst slot) litOps lvlLo cmp (i.1, 0))) i.1 i.2
noncomputable def towP (i : Nat × Nat) : Nat → K (T2 × Pend2) :=
  inferP2 (lvlOps slot) lvlLo (leaf2 (lvlOps slot) lvlLo) (orcOf (lvlOps slot) (lvlInst slot) litOps (partsOf (lvlOps slot) (lvlInst slot) litOps lvlLo cmp i.1) i.1 (towO (lvlOps slot) (lvlInst slot) litOps lvlLo cmp (i.1, 0)))
    ((partsOf (lvlOps slot) (lvlInst slot) litOps lvlLo cmp i.1).arms (towO (lvlOps slot) (lvlInst slot) litOps lvlLo cmp (i.1, 0))) i.1 i.2
noncomputable def towCk (i : Nat × Nat) : T2 → Nat → K Bool :=
  check2 (lvlOps slot) lvlLo (leaf2 (lvlOps slot) lvlLo) (orcOf (lvlOps slot) (lvlInst slot) litOps (partsOf (lvlOps slot) (lvlInst slot) litOps lvlLo cmp i.1) i.1 (towO (lvlOps slot) (lvlInst slot) litOps lvlLo cmp (i.1, 0)))
    ((partsOf (lvlOps slot) (lvlInst slot) litOps lvlLo cmp i.1).arms (towO (lvlOps slot) (lvlInst slot) litOps lvlLo cmp (i.1, 0))) i.1 i.2
/-- `whnf` at a level of the tower. -/
noncomputable def towWh (i : Nat × Nat) (v : Nat) : K Nat := whnf2 (lvlOps slot) (towSx (lvlOps slot) (lvlInst slot) litOps lvlLo cmp i.1) i.2 v

theorem towF_succ (k n e f : Nat) : towF slot cmp (k, n + 1) e f =
    infFM slot cmp (towWh slot cmp) (towIo (lvlOps slot) (lvlInst slot) litOps lvlLo cmp) (towF slot cmp) (towP slot cmp) (towCk slot cmp) e f (k, n) := by
  unfold towF; rw [infer2]; rfl

theorem towP_succ (k n v : Nat) : towP slot cmp (k, n + 1) v =
    ivFM slot cmp (towWh slot cmp) (towIo (lvlOps slot) (lvlInst slot) litOps lvlLo cmp) (towF slot cmp) (towP slot cmp) (towCk slot cmp) v (k, n) := by
  unfold towP; rw [inferP2]; rfl

theorem towCk_succ (i : Nat × Nat) (t : T2) (a : Nat) (h : i.2 ≠ 0) : towCk slot cmp (i.1, i.2 + 1) t a =
    checkT2 (lvlOps slot) i.1 (fun v => whnf2 (lvlOps slot) (towSx (lvlOps slot) (lvlInst slot) litOps lvlLo cmp i.1) i.2 v) (towCv slot cmp i) (dropN2 (towF slot cmp i)) (towCk slot cmp i) t a := by
  unfold towCk; rw [check2_succ, ite_eq_right h]; rfl

theorem towCk_val {fs fs' : State} {ta v : Nat} {r : Bool} (h : Runs (fun i => towCv slot cmp i ta v) fs r fs') : Runs (fun i => towCk slot cmp i (.val ta) v) fs r fs' := by
  refine Runs.succ (Runs.eq (k := fun i => towCv slot cmp i ta v) h fun i => ?_)
  by_cases e : i.2 = 0
  · unfold towCk; rw [check2_succ, ite_eq_left e]; rfl
  · rw [towCk_succ slot cmp i _ _ e]; rfl

theorem towF_hit : HitN (towF slot cmp) := fun fs n f0 _f _r _p hwf hr hs ht ha =>
  Runs.succ ((runs_nf_node hr hs (ht.frFor hwf) (runs_tyf_hit ha)).eq fun i => congrFun (towF_succ slot cmp i.1 i.2 n f0) fs)
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {cmp : LvlCmp} {Tf : List Ent → RestSvc σ (lvlSvc hctx hD hX slot S).A} {Th : W → RestSvc σ (lvlSvc hctx hD hX slot S).A}

/-- Inference at the full grade. -/
def FAt (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (S : SPar) (T : RestSvc σ (lvlSvc hctx hD hX slot S).A) (cmp : LvlCmp) (nn N : Nat) : Prop :=
  InNAt (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) T (towF slot cmp) nn N ∧ InVAt (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) T (towP slot cmp) nn N ∧
    ClAt (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) T (towCk slot cmp) nn N

/-- **The recursion of the full grade.** -/
theorem full_tower (hcmp : cmp.OK) (hX1 : ∀ s, X (nm [69, 114, 114]) 1 s) (hV : EnvN (lvlSvc hctx hD hX slot S)) (hg : Tf [] = Th 0) (hTy : TyIn C Th) (hL : ∀ c, LeqIn C ((Tf []).withLsp c))
    (hT : ∀ c, CtIn hctx hD hX slot S Lp Rl ((Tf []).withLsp c) nn) (hG : ∀ c, CfgIn C ((Tf []).withLsp c)) (hS : SubIn C (Tf [])) (hF : ∀ e, LspFree (Tf e)) (hFy : FyIn C Tf) (hCh : ChIn C (Tf [])) {M : Nat}
    (hN : ∀ N, N < M → (∀ c, WnAt (lvlSvc hctx hD hX slot S) ((Tf []).withLsp c) (towSx (lvlOps slot) (lvlInst slot) litOps lvlLo cmp) nn N) ∧
      (∀ c, IoPAt (lvlSvc hctx hD hX slot S) ((Tf []).withLsp c) (towIo (lvlOps slot) (lvlInst slot) litOps lvlLo cmp) nn N) ∧
      CvAt (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) (Tf []) (towCv slot cmp) nn N) :
    ∀ N, N ≤ M → FAt hctx hD hX slot S (Tf []) cmp nn N := by
  have hE := fun (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat) => eval_lvl (cells := cells) (nn := nn) (ty := ty) (wr := wr) hctx hD hX slot S N
  intro N
  induction N with
  | zero => exact fun _ => ⟨fun _ _ _ _ _ _ _ _ _ hl => absurd hl (Nat.not_lt_zero _), fun _ _ _ _ _ _ _ hl => absurd hl (Nat.not_lt_zero _), fun _ _ _ _ _ _ _ _ _ _ hl => absurd hl (Nat.not_lt_zero _)⟩
  | succ N ih =>
    intro hM
    obtain ⟨h1, h2, h3⟩ := ih (Nat.le_of_succ_le hM)
    obtain ⟨n1, n2, n3⟩ := hN N hM
    have H : FulCtx hctx hD hX slot S Tf Th nn (towCv slot cmp) (towF slot cmp) (towP slot cmp) (towCk slot cmp) (towWh slot cmp) (towIo (lvlOps slot) (lvlInst slot) litOps lvlLo cmp)
        (towSx (lvlOps slot) (lvlInst slot) litOps lvlLo cmp) cmp Lp Rl N :=
      ⟨⟨lvlOps_ok slot, hV, hE, towCk_val slot cmp, n3, h1.inF, h3⟩, h1, h2, n1, n2, fun _ _ => rfl, hg, hTy, hL, hT, hG, hS, hF, hFy, hcmp, hX1⟩
    refine ⟨fun c ty b s I fs n f fr hl h hn hf => ?_, fun c ty b s I fs v hl h hv => ?_, clAt_succ (lvlOps_ok slot) hV hCh hE (towCk_succ slot cmp) n1 n3 h1.inF h3⟩
    · exact (infer1_wp H (Nat.le_of_lt_succ hl) h hn hf).imp (fun _ _ q => ERes.imp q fun _ _ _ a => ⟨Runs.succ (a.1.eq fun i => congrFun (towF_succ slot cmp i.1 i.2 n f) fs), a.2⟩) fun _ _ _ e => e
    · exact (infer_valX_wp H (towF_hit slot cmp) (Nat.le_of_lt_succ hl) h hv).imp (fun _ _ q => ERes.imp q fun _ _ _ a => ⟨Runs.succ (a.1.eq fun i => congrFun (towP_succ slot cmp i.1 i.2 v) fs), a.2⟩) fun _ _ _ e => e
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.full_tower
