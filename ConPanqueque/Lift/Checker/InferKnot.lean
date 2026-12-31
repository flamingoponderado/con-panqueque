import ConPanqueque.Lift.Checker.InferVal

/-!
# the recursion of reduction and cheap inference

**`infer_tower`**: `whnf_core`, `whnf`, `infer_val_io`, `infer(n, env, 0)` and `infer_val_p` on all runs, at both grades, given conversion, the tests for proofs and the
full grade (`JAt`).  The step lemmas give the contracts at `N + 1` from those at `N`; the induction is on the clock.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Big ConPanqueque.Lift.Blob
open NM.L2 (FCell LitOps LvlOps LvlCmp AtomOps InstOps Orc6 inferIO2 inferION2 whnf2 whnfCore2 orcAt2 partsOf orcOf leaf2 guard2 ioProj2 nodeStepIO2 inferIONode2)
open NM.L2 (K)

variable {σ : Type}

section
variable (ops : AtomOps) (io : InstOps) (li : LitOps) (lo : LvlOps) (cmp : LvlCmp)

/-- Cheap inference at a level of the tower, by the fuel of the knot. -/
noncomputable def towIo (i : Nat × Nat) : Nat → K Nat :=
  inferIO2 ops lo (leaf2 ops lo) (orcOf ops io li (partsOf ops io li lo cmp i.1) i.1 (towO ops io li lo cmp (i.1, 0))) ((partsOf ops io li lo cmp i.1).arms (towO ops io li lo cmp (i.1, 0))) i.1 i.2
noncomputable def towIn (i : Nat × Nat) : Nat → Nat → K Nat :=
  inferION2 ops lo (leaf2 ops lo) (orcOf ops io li (partsOf ops io li lo cmp i.1) i.1 (towO ops io li lo cmp (i.1, 0))) ((partsOf ops io li lo cmp i.1).arms (towO ops io li lo cmp (i.1, 0))) i.1 i.2

theorem towIo_succ (k n v : Nat) : towIo ops io li lo cmp (k, n + 1) v =
    ioBody ops io lo cmp (fun k => whnfCore2 ops (towSx ops io li lo cmp k.1) k.2 true) (fun k v => whnf2 ops (towSx ops io li lo cmp k.1) k.2 v) (towIo ops io li lo cmp) (towIn ops io li lo cmp) v (k, n) := by
  unfold towIo; rw [inferIO2]; rfl

theorem towIn_succ (k n e f : Nat) : towIn ops io li lo cmp (k, n + 1) e f =
    inferIONode2 ops (leaf2 ops lo) k (towIo ops io li lo cmp (k, n)) (nodeStepIO2 ops lo k (fun v => whnf2 ops (towSx ops io li lo cmp k) n v) (towIn ops io li lo cmp (k, n))
      (ioProj2 ops io k (guard2 ops io cmp k (fun v => whnf2 ops (towSx ops io li lo cmp k) n v) (towIo ops io li lo cmp (k, n))) (fun v => whnf2 ops (towSx ops io li lo cmp k) n v) (towIn ops io li lo cmp (k, n)))) e f := by
  unfold towIn; rw [inferION2]; rfl

/-- An answer of cheap inference at a level is the answer of the oracle one level up. -/
theorem towIo_up (v : Nat) (fs : NM.L2.State) (r : Nat) (fs' : NM.L2.State) (h : Runs (fun i => towIo ops io li lo cmp i v) fs r fs') :
    Runs (fun i => (towO ops io li lo cmp i).inferIO v) fs r fs' := by
  obtain ⟨N, seg, mh, mhl, h⟩ := h
  refine ⟨N + 1, seg, mh, mhl, fun (k, n) hk _ t => ?_⟩
  have hk : N + 1 ≤ k := hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have q := h (j, j) (by show N ≤ j; omega) (by show N ≤ j; omega) t
  have ho := Mono.orcAt2_up ops io li lo cmp (Nat.le_succ j) j j (Nat.le_refl j)
  have hw := (Mono.knotIO_up ops lo (leaf2 ops lo) (Mono.orc2_up ops io li (Mono.subOf_up ops io li cmp ho (Nat.le_succ j)) (Nat.le_succ j) ho.conv)
    (Mono.armsOf_up ops io li lo cmp ho (Nat.le_succ j)) (Nat.le_succ j) j j (Nat.le_refl j)).1 v
  rcases hw.at_ fs _ with e | e
  · exact absurd (q.symm.trans e) (by simp)
  · exact e.symm.trans q
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {cmp : LvlCmp} {Tf : W → RestSvc σ (lvlSvc hctx hD hX slot S).A}

/-- What is left at a grade: conversion, the tests for proofs, the full grade. -/
def JAt (L : LvlSvc σ C (lvlOps slot) X) (T : RestSvc σ L.A) (cmp : LvlCmp) (nn N : Nat) : Prop :=
  ConvAt L T (towO (lvlOps slot) (lvlInst slot) litOps lvlLo cmp) nn N ∧ PrfAt L T (towO (lvlOps slot) (lvlInst slot) litOps lvlLo cmp) nn N ∧
  CnvAt L T (towO (lvlOps slot) (lvlInst slot) litOps lvlLo cmp) nn N ∧ ChkAt L T (towO (lvlOps slot) (lvlInst slot) litOps lvlLo cmp) nn N

/-- Reduction at a grade. -/
structure RAt (L : LvlSvc σ C (lvlOps slot) X) (T : RestSvc σ L.A) (cmp : LvlCmp) (nn N : Nat) : Prop where
  wc : WhAt L T (towSx (lvlOps slot) (lvlInst slot) litOps lvlLo cmp) nn N
  wn : WnAt L T (towSx (lvlOps slot) (lvlInst slot) litOps lvlLo cmp) nn N
  st : StAt L T (towSx (lvlOps slot) (lvlInst slot) litOps lvlLo cmp) nn N

/-- Cheap inference, at the grade 1. -/
def IAt (L : LvlSvc σ C (lvlOps slot) X) (T : RestSvc σ L.A) (cmp : LvlCmp) (nn N : Nat) : Prop :=
  IoVAt L T (towIo (lvlOps slot) (lvlInst slot) litOps lvlLo cmp) nn N ∧ IoNAt L T (towIn (lvlOps slot) (lvlInst slot) litOps lvlLo cmp) nn N

theorem IAt.mono {L : LvlSvc σ C (lvlOps slot) X} {T : RestSvc σ L.A} {N M : Nat} (h : IAt L T cmp nn M) (hN : N ≤ M) : IAt L T cmp nn N :=
  ⟨fun ty b s I fs v hc => h.1 ty b s I fs v (Nat.lt_of_lt_of_le hc hN), fun ty b s I fs n f fr hc => h.2 ty b s I fs n f fr (Nat.lt_of_lt_of_le hc hN)⟩

/-- The head machine at a grade (its result, and its step for conversion), given the functions that it calls. -/
def MAt (L : LvlSvc σ C (lvlOps slot) X) (T : RestSvc σ L.A) (cmp : LvlCmp) (nn : Nat) : Prop :=
  ∀ N, WhAt L T (towSx (lvlOps slot) (lvlInst slot) litOps lvlLo cmp) nn N → WfAt L T (towSx (lvlOps slot) (lvlInst slot) litOps lvlLo cmp) nn N → WgAt L T (towSx (lvlOps slot) (lvlInst slot) litOps lvlLo cmp) nn N → MwAt L T (towSx (lvlOps slot) (lvlInst slot) litOps lvlLo cmp) nn N ∧ StAt L T (towSx (lvlOps slot) (lvlInst slot) litOps lvlLo cmp) nn N

/-- **The recursion of reduction and cheap inference.** -/
theorem infer_tower {ι : Type} {Tf : ι → W → RestSvc σ (lvlSvc hctx hD hX slot S).A} (hcmp : cmp.OK) (hX1 : ∀ s, X (nm [69, 114, 114]) 1 s) (hV : EnvN (lvlSvc hctx hD hX slot S)) (hTy : ∀ i, TyIn C (Tf i)) (hDb : DomB C) (hBl : DomBl C) (hDs : Big.DomS C)
    (hT : ∀ i ch, ch = 0 ∨ ch = 1 → CtIn hctx hD hX slot S Lp Rl (Tf i ch) nn)
    (hL : ∀ i ch, ch = 0 ∨ ch = 1 → LeqIn C (Tf i ch)) (hA : ∀ i ch, ch = 0 ∨ ch = 1 → ArIn (Tf i ch))
    (hC : ∀ i ch, ch = 0 ∨ ch = 1 → ClsIn (lvlSvc hctx hD hX slot S) (Tf i ch) nn (lvlInst slot) cmp) (hG : ∀ i ch, ch = 0 ∨ ch = 1 → CfgIn C (Tf i ch))
    (hMw : ∀ i ch, ch = 0 ∨ ch = 1 → MAt (lvlSvc hctx hD hX slot S) (Tf i ch) cmp nn)
    (hJ : ∀ N, (∀ i ch, ch = 0 ∨ ch = 1 → RAt (lvlSvc hctx hD hX slot S) (Tf i ch) cmp nn N) → (∀ i, IAt (lvlSvc hctx hD hX slot S) (Tf i 1) cmp nn N) →
      ∀ i ch, ch = 0 ∨ ch = 1 → JAt (lvlSvc hctx hD hX slot S) (Tf i ch) cmp nn N) :
    ∀ N, (∀ i ch, ch = 0 ∨ ch = 1 → RAt (lvlSvc hctx hD hX slot S) (Tf i ch) cmp nn N) ∧ ∀ i, IAt (lvlSvc hctx hD hX slot S) (Tf i 1) cmp nn N := by
  have hE := fun (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat) => eval_lvl (cells := cells) (nn := nn) (ty := ty) (wr := wr) hctx hD hX slot S N
  intro N
  induction N using Nat.strongRecOn with
  | ind M ih =>
    -- inference
    have hIA : ∀ i, IAt (lvlSvc hctx hD hX slot S) (Tf i 1) cmp nn M := by
      intro i
      cases M with
      | zero => exact ⟨fun _ _ _ _ _ _ hl => absurd hl (Nat.not_lt_zero _), fun _ _ _ _ _ _ _ _ hl => absurd hl (Nat.not_lt_zero _)⟩
      | succ N =>
        obtain ⟨h1, h2⟩ := ih N (Nat.lt_succ_self N)
        have h1 := h1 i 1 (.inr rfl)
        have h2 := h2 i
        have hTy := hTy i
        have hIp : IoPAt (lvlSvc hctx hD hX slot S) (Tf i 1) (towIo (lvlOps slot) (lvlInst slot) litOps lvlLo cmp) nn N := fun ty b s I fs v hl h hv =>
          infer_val_p_wp hV hTy (.inr rfl) h2.1 (Nat.le_of_lt hl) h hv
        have h01 : (1 : W) ≠ 0 := by decide
        refine ⟨fun ty b s I fs v hl h hv => ?_, fun ty b s I fs n f fr hl h hn hf => ?_⟩
        · exact wp.imp (infer_val_io_wp hcmp hX1 hV hTy h01 hE (hG i 1 (.inr rfl)) (hL i 1 (.inr rfl)) (hT i 1 (.inr rfl)) h1.2 h1.1 h2.1 hIp h2.2 (Nat.le_of_lt_succ hl) h hv) (fun _ _ q => ERes.imp q fun _ _ _ a => ⟨Runs.succ (a.1.eq fun i => congrFun (towIo_succ _ _ _ _ _ _ _ _) fs), a.2⟩) fun _ _ _ e => e
        · exact wp.imp (infer0_wp hcmp hX1 hV hTy h01 hE (hG i 1 (.inr rfl)) (hL i 1 (.inr rfl)) (hT i 1 (.inr rfl)) h1.2 h2.1 hIp h2.2 (Nat.le_of_lt_succ hl) h hn hf) (fun _ _ q => ERes.imp q fun _ _ _ a => ⟨Runs.succ (a.1.eq fun i => congrFun (towIn_succ _ _ _ _ _ _ _ _ _) fs), a.2⟩) fun _ _ _ e => e
    refine ⟨fun i ch h01 => ?_, hIA⟩
    have hE := Lit.whnf_tower4 (lo := lvlLo) (M := M) hcmp hX1 hV (hT i ch h01) (hL i ch h01) (hA i ch h01) (hC i ch h01) (hG i ch h01) hDb hBl hDs (fun N hN _ _ => by
      obtain ⟨h1, h2⟩ := ih N hN
      refine ⟨fun ty b s I fs v hl h hv => ?_, hJ N h1 h2 i ch h01⟩
      exact wp.imp (infer_val_p_wp hV (hTy i) h01 (h2 i).1 (Nat.le_of_lt hl) h hv) (fun _ _ q => ERes.imp q fun _ _ _ a => ⟨towIo_up _ _ _ _ _ _ _ _ _ a.1, a.2⟩) fun _ _ _ e => e) (fun N _ a b c => (hMw i ch h01 N a b c).1) M (Nat.le_refl M)
    exact ⟨hE.1, hE.2.1.wn, (hMw i ch h01 M hE.1 hE.2.1 hE.2.2).2⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.infer_tower
