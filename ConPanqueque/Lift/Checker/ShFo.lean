import ConPanqueque.Lift.Checker.ShEnv

/-!
# cells are built

`sc_fo` builds what a word of the head machine stands for; small terms with `sc_lp`, `sc_lpl`, others with the walks `sc_il`, `sc_ill`.  All of them build
the cells they need, in place.  **`fo_grp`**: the five functions together.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

section
variable {σ : Type}

/-! ## The texts -/

/-- The cell `c` with the word `v` is built, and its value is the answer. -/
noncomputable def blR (C : Ctx) (v c : W) (x : List W) : PM σ SR :=
  PM.popS (fun vs => vs.tail.tail) ((if v >>> (32 : Nat) = 0 then PM.pure (SR.norm (v :: c :: x))
    else ((Nm.l_sc_fo C v).call (fun w => PM.pure (SR.norm (w :: c :: x))) PM.throw).seqS fun x => PM.upd (fun m => st64 C m (x.getD 1 0) (x.getD 0 0)) (PM.pure (SR.norm x))).seqS fun x => PM.pure (SR.retv (x.getD 0 0)))

noncomputable def blS (C : Ctx) (v c : W) (x : List W) : PM σ SR :=
  PM.popS (fun vs => vs.tail.tail) ((if v >>> (32 : Nat) = 0 then PM.pure (SR.norm (c :: v :: x))
    else ((Nm.l_sc_fo C v).call (fun w => PM.pure (SR.norm (c :: w :: x))) PM.throw).seqS fun x => PM.upd (fun m => st64 C m (x.getD 0 0) (x.getD 1 0)) (PM.pure (SR.norm x))).seqS fun x => PM.pure (SR.retv (x.getD 1 0)))

/-- The value is pushed. -/
noncomputable def blP (C : Ctx) (q : W) (x : List W) (v h : W) : PM σ SR :=
  PM.ev (fun s => ld32 C s.mem (v)) fun i => PM.ev (fun s => ld64 C s.mem (q - i <<< (3 : Nat))) fun w => if w >>> (32 : Nat) = 0 then PM.pure (SR.norm (w :: x))
    else PM.popS (fun vs => vs.tail.tail) (((Nm.l_sc_fo C w).call (fun r => PM.pure (SR.norm ((q - i <<< (3 : Nat)) :: h :: r :: x))) PM.throw).seqS fun x => PM.upd (fun m => st64 C m (x.getD 0 0) (x.getD 2 0)) (PM.pure (SR.norm x)))

noncomputable def lpI (C : Ctx) (q K _lv : W) (x : List W) (v h : W) : PM σ SR :=
  if h &&& 255 = 1 then blP C q x v h else PM.popS List.tail ((Nm.l_sc_lp C v q K).call (fun w => PM.pure (SR.norm (h :: w :: x))) PM.throw)
noncomputable def lplI (C : Ctx) (q K lv : W) (x : List W) (v h : W) : PM σ SR :=
  if h &&& 255 = 1 then blP C q x v h else if h &&& 256 = 0 then PM.popS List.tail ((Nm.l_sc_lp C v q K).call (fun w => PM.pure (SR.norm (h :: w :: x))) PM.throw)
    else PM.popS List.tail ((Nm.l_sc_lpl C v q K lv).call (fun w => PM.pure (SR.norm (h :: w :: x))) PM.throw)
noncomputable def lpL (C : Ctx) (x : List W) (k : List W → PM σ SR) : PM σ SR :=
  (if x.getD 0 0 = 1 then PM.ev (fun s => ld32 C s.mem (x.getD 2 0)) fun v => PM.ev (fun s => ld64 C s.mem (x.getD 3 0 - v <<< (3 : Nat))) fun w => blS C w (x.getD 3 0 - v <<< (3 : Nat)) x
    else PM.pure (SR.norm x)).seqS k

noncomputable def ilY (C : Ctx) (v h k : W) (x : List W) : PM σ SR :=
  if k < h >>> (16 : Nat) then PM.ev (fun s => ld8 C s.mem (v + 12)) fun y => if y = 1 then
      PM.ev (fun s => ld64 C s.mem 68720001032) fun t => PM.ev (fun s => ld32 C s.mem (v)) fun i => PM.ev (fun s => ld64 C s.mem (t - (i - k + 1) <<< (3 : Nat))) fun w =>
        if w >>> (32 : Nat) = 0 then PM.pure (SR.norm (w :: x)) else PM.popS List.tail ((Nm.l_sc_il C v k).call (fun r => PM.pure (SR.norm (w :: r :: x))) PM.throw)
    else (Nm.l_sc_il C v k).call (fun w => PM.pure (SR.norm (w :: x))) PM.throw
  else PM.pure (SR.norm (v :: x))
noncomputable def ilU (C : Ctx) (v h k : W) (x : List W) : PM σ SR :=
  if k < h >>> (16 : Nat) then (Nm.l_sc_il C v k).call (fun w => PM.pure (SR.norm (w :: x))) PM.throw else PM.pure (SR.norm (v :: x))

noncomputable def ilP (C : Ctx) (a0 a1 : W) : PM σ W :=
  PM.ev (fun s => ld8 C s.mem (a0 + 12)) fun v => ((if v = 1 then
      PM.ev (fun s => ld64 C s.mem 68720001032) fun t => PM.ev (fun s => ld32 C s.mem (a0)) fun i => PM.ev (fun s => ld64 C s.mem (t - (i - a1 + 1) <<< (3 : Nat))) fun w =>
        blR C w (t - (i - a1 + 1) <<< (3 : Nat)) [v, a0, a1]
    else PM.pure (SR.norm [v, a0, a1])).seqS fun x => rwP C (igB C (Nm.l_sc_il C) (fun v h k _ x => ilY C v h k x) (ilY C) (ilU C)) (x.getD 1 0) (x.getD 2 0) x).retS

/-- The word of the environment for a loose variable, if its value is there. -/
noncomputable def bvL (C : Ctx) (D : W → List W) (T2 : List W → List W) (L2 : W → W → W → List W) (v h k : W) : PM σ SR :=
  PM.ev (fun s => ld64 C s.mem 68720001032) fun t => PM.ev (fun s => ld32 C s.mem (v)) fun i => PM.ev (fun s => ld64 C s.mem (t - (i - k + 1) <<< (3 : Nat))) fun w =>
    if w >>> (32 : Nat) = 0 then PM.pure (SR.norm (D w)) else PM.popS T2 ((Nm.l_sc_il C v k).call (fun r => PM.pure (SR.norm (L2 w h r))) PM.throw)

noncomputable def illQ (C : Ctx) (D : W → List W) (T : List W → List W) (L : W → W → List W) (T2 : List W → List W) (L2 : W → W → W → List W) (v h k : W) : PM σ SR :=
  dP C (Nm.l_sc_il C) (Nm.l_sc_ill C) (bvL C D T2 L2 v h k) D T L v h k

/-- `sc_fo` behind the size (`x`: the size, where the environment ends, the term, the word). -/
noncomputable def foW (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld64 C s.mem 68720001032) fun v => PM.ev (fun s => ld64 C s.mem 68720001024) fun v_2 =>
    PM.popS (fun vs => vs.tail.tail) ((if x.getD 3 0 >>> (63 : Nat) = 0 then PM.pure (SR.norm (v_2 :: v :: x))
      else PM.ev (fun s => ld64 C s.mem (x.getD 1 0)) fun v_3 => PM.ev (fun s => ld32 C s.mem (x.getD 2 0 + 12)) fun v_4 =>
        if v_4 >>> (16 : Nat) = 0 then PM.popS List.tail ((Nm.l_sc_lv1 C (x.getD 2 0) v_3).call (fun w => PM.pure (SR.retv w)) PM.throw)
        else PM.ev (fun s => ld64 C s.mem 68720001168) fun v_5 => PM.popS (fun vs => vs.tail.tail)
          (((Nm.l_sc_walk C).call (fun _ => PM.pure (SR.norm (v_5 :: v_3 :: v_2 :: v :: x))) PM.throw).seqS fun x =>
            PM.upd (fun m => st64 C m 68720001032 (x.getD 5 0)) (PM.upd (fun m => st64 C m 68720001168 (x.getD 1 0))
              ((Nm.l_sc_ill C (x.getD 6 0) 0).call (fun w => PM.upd (fun m => st64 C m 68720001032 (x.getD 3 0)) (PM.upd (fun m => st64 C m 68720001024 (x.getD 2 0)) (PM.upd (fun m => st64 C m 68720001168 (x.getD 0 0)) (PM.pure (SR.retv w))))) PM.throw)))).seqS fun x =>
      ((Nm.l_sc_walk C).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun x => PM.upd (fun m => st64 C m 68720001032 (x.getD 3 0))
        ((Nm.l_sc_il C (x.getD 4 0) 0).call (fun w => PM.upd (fun m => st64 C m 68720001032 (x.getD 1 0)) (PM.upd (fun m => st64 C m 68720001024 (x.getD 0 0)) (PM.pure (SR.retv w)))) PM.throw))

noncomputable def foS (C : Ctx) (x : List W) : PM σ SR :=
  (if x.getD 0 0 < 64 then (if x.getD 3 0 >>> (63 : Nat) = 0 then PM.pure (SR.norm x) else PM.ev (fun s => ld8 C s.mem (x.getD 2 0 + 13)) fun y => if y &&& 1 = 0 then PM.pure (SR.norm x)
        else PM.ev (fun s => ld64 C s.mem (x.getD 1 0)) fun y => (Nm.l_sc_lpl C (x.getD 2 0) (x.getD 1 0 - 8) 65536 y).call (fun w => PM.pure (SR.retv w)) PM.throw).seqS fun x =>
      (Nm.l_sc_lp C (x.getD 2 0) (x.getD 1 0 - 8) 65536).call (fun w => PM.pure (SR.retv w)) PM.throw
    else PM.pure (SR.norm x)).seqS (foW C)

noncomputable def foP (C : Ctx) (a0 : W) : PM σ W :=
  if a0 >>> (32 : Nat) = 0 then PM.pure a0 else PM.ev (fun s => ld8 C s.mem ((a0 &&& 4294967295) + 12)) fun v =>
    ((if v = 1 then PM.ev (fun s => ld32 C s.mem (a0 &&& 4294967295)) fun y =>
          PM.ev (fun s => ld64 C s.mem (143881404416 + (a0 >>> (32 : Nat) &&& 2147483647) <<< (3 : Nat) - (y + 1) <<< (3 : Nat))) fun v =>
            blR C v (143881404416 + (a0 >>> (32 : Nat) &&& 2147483647) <<< (3 : Nat) - (y + 1) <<< (3 : Nat)) [143881404416 + (a0 >>> (32 : Nat) &&& 2147483647) <<< (3 : Nat), a0 &&& 4294967295, a0]
        else PM.pure (SR.norm [143881404416 + (a0 >>> (32 : Nat) &&& 2147483647) <<< (3 : Nat), a0 &&& 4294967295, a0])).seqS fun x =>
      PM.ev (fun s => ld32 C s.mem (246960621568 + x.getD 1 0 + 4)) fun v => PM.ev (fun s => ld32 C s.mem (x.getD 1 0 + 12)) fun v_1 =>
        PM.popS List.tail ((if v_1 < 65536 then PM.pure (SR.norm (64 :: x)) else if v = 0 then (Nm.l_sc_sz C (x.getD 1 0)).call (fun w => PM.pure (SR.norm (w :: x))) PM.throw
          else PM.pure (SR.norm (v :: x))).seqS (foS C))).retS

/-! ## They are the texts -/

section
variable {C : Ctx} (h : CtxOK C Nm.prog Nm.exns)
include h

theorem Fd_sc_fo (a0 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 102, 111]) [a0] = Nm.l_sc_fo C a0 := by unfold Fd; rw [Nm.F_sc_fo h]; rfl
theorem Fd_sc_lp (a0 a1 a2 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 108, 112]) [a0, a1, a2] = Nm.l_sc_lp C a0 a1 a2 := by unfold Fd; rw [Nm.F_sc_lp h]; rfl
theorem Fd_sc_lpl (a0 a1 a2 a3 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 108, 112, 108]) [a0, a1, a2, a3] = Nm.l_sc_lpl C a0 a1 a2 a3 := by unfold Fd; rw [Nm.F_sc_lpl h]; rfl
theorem Fd_sc_il (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 105, 108]) [a0, a1] = Nm.l_sc_il C a0 a1 := by unfold Fd; rw [Nm.F_sc_il h]; rfl
theorem Fd_sc_ill (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 105, 108, 108]) [a0, a1] = Nm.l_sc_ill C a0 a1 := by unfold Fd; rw [Nm.F_sc_ill h]; rfl

theorem Fd_sc_illf (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 105, 108, 108, 102]) [a0, a1] = Nm.l_sc_illf C a0 a1 := by unfold Fd; rw [Nm.F_sc_illf h]; rfl

theorem fun_fo : Nm.l_sc_fo (σ := σ) C = fun x0 => Fd C Nm.prog (nm [115, 99, 95, 102, 111]) [x0] := by funext x0; exact (Fd_sc_fo h _).symm
theorem fun_lp : Nm.l_sc_lp (σ := σ) C = fun x0 x1 x2 => Fd C Nm.prog (nm [115, 99, 95, 108, 112]) [x0, x1, x2] := by funext x0 x1 x2; exact (Fd_sc_lp h _ _ _).symm
theorem fun_lpl : Nm.l_sc_lpl (σ := σ) C = fun x0 x1 x2 x3 => Fd C Nm.prog (nm [115, 99, 95, 108, 112, 108]) [x0, x1, x2, x3] := by funext x0 x1 x2 x3; exact (Fd_sc_lpl h _ _ _ _).symm
theorem fun_il : Nm.l_sc_il (σ := σ) C = fun x0 x1 => Fd C Nm.prog (nm [115, 99, 95, 105, 108]) [x0, x1] := by funext x0 x1; exact (Fd_sc_il h _ _).symm
theorem fun_ill : Nm.l_sc_ill (σ := σ) C = fun x0 x1 => Fd C Nm.prog (nm [115, 99, 95, 105, 108, 108]) [x0, x1] := by funext x0 x1; exact (Fd_sc_ill h _ _).symm
theorem fun_illf : Nm.l_sc_illf (σ := σ) C = fun x0 x1 => Fd C Nm.prog (nm [115, 99, 95, 105, 108, 108, 102]) [x0, x1] := by funext x0 x1; exact (Fd_sc_illf h _ _).symm
theorem fun_lv1 : Nm.l_sc_lv1 (σ := σ) C = fun x0 x1 => Fd C Nm.prog (nm [115, 99, 95, 108, 118, 49]) [x0, x1] := by funext x0 x1; exact (Fd_sc_lv1 h _ _).symm
theorem fun_sz : Nm.l_sc_sz (σ := σ) C = fun x0 => Fd C Nm.prog (nm [115, 99, 95, 115, 122]) [x0] := by funext x0; exact (Fd_sc_sz h _).symm

theorem sc_lp_eq (a0 a1 a2 : W) : Nm.l_sc_lp (σ := σ) C a0 a1 a2 = plP C (ptB C (lpI C) ipO) (lpL C) 8 a0 a1 a2 [] := by
  unfold plP ptB lpI lpL blP blS; conv => rhs; rw [fun_fo h, fun_lp h]
  rfl
theorem sc_lpl_eq (a0 a1 a2 a3 : W) : Nm.l_sc_lpl (σ := σ) C a0 a1 a2 a3 = plP C (ptB C (lplI C) (iplO C)) (lpL C) 8 a0 a1 a2 [a3] := by
  unfold plP ptB lplI iplO lpL blP blS; conv => rhs; rw [fun_fo h, fun_lp h, fun_lpl h, fun_lv1 h]
  rfl
theorem sc_il_eq (a0 a1 : W) : Nm.l_sc_il (σ := σ) C a0 a1 = ilP C a0 a1 := by
  unfold ilP ilY ilU blR; conv => rhs; rw [fun_fo h, fun_il h]
  rfl
theorem sc_ill_eq (a0 a1 : W) : Nm.l_sc_ill (σ := σ) C a0 a1 = dlP C (Nm.l_sc_il C) (Nm.l_sc_ill C) (Nm.l_sc_illf C) (illQ C) a0 a1 := by
  unfold dlP dlB dF dY illQ dP bvL; conv => rhs; rw [fun_il h, fun_ill h, fun_illf h, fun_lv1 h]
  rfl
theorem sc_illf_eq (a0 a1 : W) : Nm.l_sc_illf (σ := σ) C a0 a1 = dfP C (Nm.l_sc_illf C) (illQ C) a0 a1 := by
  unfold dfP illQ dP bvL; conv => rhs; rw [fun_il h, fun_ill h, fun_illf h, fun_lv1 h]
  rfl
theorem sc_fo_eq (a0 : W) : Nm.l_sc_fo (σ := σ) C a0 = foP C a0 := by
  unfold foP foS foW blR; conv => rhs; rw [fun_fo h, fun_lp h, fun_lpl h, fun_il h, fun_ill h, fun_lv1 h, fun_sz h]
  rfl
end


/-! ## Cells and walks -/

variable {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop} {d : Den}

/-- **A cell is built**: its word is the number of what it stands for. -/
theorem At.build (hY : Hyp p X) (hR : ClE d R) (hE : ∀ m g, R m g → CEnv m g.D g.A d) {s : St σ} {g : Gs} (hA : At p R φ N s g) {c r : Nat} {E : Expr} (hc : d.c c = some E) (hr : g.D r = some E) :
    st64 p.C s.mem (nw c) (nw r) = some (upd1 s.mem (nw c) (nw r)) ∧ At p R φ N { s with mem := upd1 s.mem (nw c) (nw r) } g := by
  obtain ⟨c1, c2, c3, c4, -⟩ := hE _ _ hA.r c E hc
  have e : ∀ k, k < 2 ^ 64 → k ≠ c → upd1 s.mem (nw c) (nw r) (nw k) = s.mem (nw k) := fun k hk h => by rw [upd_nw _ _ (by omega) hk, ite_eq_right h]
  have tp : upd1 s.mem (nw c) (nw r) (nw 68719477760) = s.mem (nw 68719477760) := e _ (by decide) (by omega)
  have hn : ∀ k, 143881404416 ≤ k → k < 148176371712 → k < ssp s.mem → d.c k = none → upd1 s.mem (nw c) (nw r) (nw k) = s.mem (nw k) := fun k h1 h2 _ h3 => e k (by omega) fun q => by rw [q, hc] at h3; exact nomatch h3
  refine ⟨st64_nw hY.dm _ c1 (by omega) (by omega), hA.inv.quiet hY.fr hY.dm fun k hk hn => e k hk fun q => hn (by unfold Qt; omega), hR _ _ _ _ hA.r ⟨⟨Le.refl _, Atoms.Ext.refl _, Nat.le_refl _, fun _ _ => rfl, rfl, fun n T h => ?_, e _ (by decide) (by omega), hn, fun he k E' hk => ?_⟩, fun k hk => e k (by unfold Par at hk; omega) (by unfold Par at hk; omega)⟩, hA.ffi, hA.clk⟩
  · have := (hA.inv.rows.Rng h).ad
    exact rd_congr (by unfold col; omega) (e _ (by unfold col; omega) (by unfold col; omega))
  · obtain ⟨h1, h2, h3, h4, h5⟩ := he k E' hk
    refine ⟨h1, h2, ⟨h3.1, by show k < ssp (upd1 s.mem (nw c) (nw r)); unfold ssp; rw [tp]; exact h3.2⟩, h4, ?_⟩
    show Ent (upd1 s.mem (nw c) (nw r)) g.D g.A d (upd1 s.mem (nw c) (nw r) (nw k)) E'
    by_cases q : k = c
    · subst q
      rw [hc] at hk; cases hk
      rw [upd_nw _ _ (by omega) (by omega), ite_eq_left rfl]; exact .inl ⟨r, rfl, hr⟩
    · rw [e k (by omega) q]; exact h5.mono (Le.refl _) (Atoms.Ext.refl _) tp hn

/-! ### What the five functions do -/

def FoS (p : Pm) (φ : HolFfiState σ) (X : MlS → W → St σ → Prop) (d : Den) (N : Nat) : Prop :=
  ∀ R, ClE d R → (∀ m g, R m g → CEnv m g.D g.A d) → ∀ (s : St σ) (g : Gs) (w : W) (E : Expr), At p R φ N s g → Ent s.mem g.D g.A d w E → wp (Nm.l_sc_fo p.C w) (Ans p R φ N g E) X s

def LpS (p : Pm) (φ : HolFfiState σ) (X : MlS → W → St σ → Prop) (d : Den) (N : Nat) : Prop :=
  ∀ R, ClE d R → (∀ m g, R m g → CEnv m g.D g.A d) → ∀ (t n : Nat) (v : Nat → Expr), Frm d t n v → ∀ (s : St σ) (g : Gs) (k e : Nat) (E : Expr), At p R φ N s g → g.D e = some E → k < 65520 → k + 1 ≤ NM.rng E →
    E.looseBVarsBounded (k + n) = true → wp (Nm.l_sc_lp p.C (nw e) (nw (t - 8 + 8 * k)) (kk k)) (Ans p R φ N g (ins v n E k)) X s

def LplS (p : Pm) (φ : HolFfiState σ) (X : MlS → W → St σ → Prop) (d : Den) (N : Nat) : Prop :=
  ∀ R, ClE d R → (∀ m g, R m g → CEnv m g.D g.A d) → ∀ (t n i : Nat) (v : Nat → Expr) (I : NM.Inst), Frm d t n v → Lvi R i I → ∀ (s : St σ) (g : Gs) (k e : Nat) (E : Expr), At p R φ N s g → g.D e = some E → e < N1 → k < 65520 → k + 1 ≤ NM.rng E →
    E.looseBVarsBounded (k + n) = true → wp (Nm.l_sc_lpl p.C (nw e) (nw (t - 8 + 8 * k)) (kk k) (nw i)) (Ans p R φ N g (inl I v n E k)) X s

def IlS (p : Pm) (φ : HolFfiState σ) (X : MlS → W → St σ → Prop) (d : Den) (N : Nat) : Prop :=
  ∀ R, ClE d R → (∀ m g, R m g → CEnv m g.D g.A d) → ∀ (t n γ : Nat) (v : Nat → Expr) (f : Expr → Nat → Expr) (P : Expr → Nat → Prop), Frm d t n v → (∀ m g, R m g → m (nw 68720001032) = nw t) → IgF f P n v → Wkg R γ f →
    ∀ (s : St σ) (g : Gs) (k e : Nat) (E : Expr), At p R φ N s g → g.D e = some E → k ≤ 65520 → k + 1 ≤ NM.rng E → E.looseBVarsBounded (k + n) = true ∧ P E k → wp (Nm.l_sc_il p.C (nw e) (nw k)) (Ans p R φ N g (f E k)) X s

def IllS (p : Pm) (φ : HolFfiState σ) (X : MlS → W → St σ → Prop) (d : Den) (N : Nat) : Prop :=
  ∀ R, ClE d R → (∀ m g, R m g → CEnv m g.D g.A d) → ∀ (t n γ i : Nat) (v : Nat → Expr) (I : NM.Inst), Frm d t n v → (∀ m g, R m g → m (nw 68720001032) = nw t) → Lvi R i I → (∀ m g, R m g → m (nw 68720001168) = nw i) → Wkg R γ (inl I v n) →
    ∀ (s : St σ) (g : Gs) (k e : Nat) (E : Expr), At p R φ N s g → g.D e = some E → e < N1 → k ≤ 65520 → E.looseBVarsBounded (k + n) = true →
      wp (Nm.l_sc_ill p.C (nw e) (nw k)) (Ans p R φ N g (inl I v n E k)) X s ∧ ((∃ F Y, E = .app F Y) → wp (Nm.l_sc_illf p.C (nw e) (nw k)) (Ans p R φ N g (inl I v n E k)) X s)

theorem IllS.l (h : IllS p φ X d N) : ∀ R, ClE d R → (∀ m g, R m g → CEnv m g.D g.A d) → ∀ (t n γ i : Nat) (v : Nat → Expr) (I : NM.Inst), Frm d t n v → (∀ m g, R m g → m (nw 68720001032) = nw t) → Lvi R i I → (∀ m g, R m g → m (nw 68720001168) = nw i) → Wkg R γ (inl I v n) →
    ∀ (s : St σ) (g : Gs) (k e : Nat) (E : Expr), At p R φ N s g → g.D e = some E → e < N1 → k ≤ 65520 → E.looseBVarsBounded (k + n) = true → wp (Nm.l_sc_ill p.C (nw e) (nw k)) (Ans p R φ N g (inl I v n E k)) X s :=
  fun R h1 h2 t n γ i v I h3 h4 h5 h6 h7 s g k e E a1 a2 a3 a4 a5 => (h R h1 h2 t n γ i v I h3 h4 h5 h6 h7 s g k e E a1 a2 a3 a4 a5).1

/-- A call with less clock. -/
theorem less {P : Nat → Prop} (_ : ∀ N', N' < N → P N') {m : PM σ W} {s : St σ} {g : Gs} {E : Expr} (hc : s.dec.clock < N) (h : wp m (Ans p R φ s.dec.clock g E) X s.dec) : wp m (Ans p R φ N g E) X s.dec :=
  h.imp (fun _ _ h => h.le (Nat.le_of_lt hc)) fun _ _ _ x => x

section
variable (hY : Hyp p X) (hR : ClE d R) (hE : ∀ m g, R m g → CEnv m g.D g.A d) (ih : ∀ N', N' < N → FoS p φ X d N')
include hY hR hE ih

/-- The word of a cell is built. -/
theorem fo_call {s : St σ} {g : Gs} (hA : At p R φ N s g) {w : W} {E : Expr} (hw : Ent s.mem g.D g.A d w E) {α : Type} {k : W → PM σ α} {Q : α → St σ → Prop} (hk : ∀ w s', s'.clock ≤ N → Ans p R φ N g E w s' → wp (k w) Q X s') :
    wp ((Nm.l_sc_fo p.C w).call k PM.throw) Q X s :=
  wp_callN hA.clk (fun hc => less ih hc (ih _ hc R hR hE s.dec g w E ⟨hA.inv, hA.r, hA.ffi, Nat.le_refl _⟩ hw)) hk

theorem blR_wp {s : St σ} {g : Gs} (hA : At p R φ N s g) {c : Nat} {E : Expr} (hc : d.c c = some E) (x : List W) {Q : SR → St σ → Prop} (hQ : ∀ w s', Ans p R φ N g E w s' → Q (.retv w) s') : wp (blR p.C (s.mem (nw c)) (nw c) x) Q X s := by
  have h := (hE _ _ hA.r c E hc).2.2.2.2
  refine wp_popS (wp_seqS (wp_ite (fun c1 => ?_) fun _ => wp_seqS ?_))
  · obtain ⟨n, h1, h2⟩ := h.node (fun h => hA.inv.rows.lt32 h) c1
    exact wp_pure (wp_pure (hQ _ _ ⟨g, n, h1, h2, hA, Up.refl _⟩))
  · refine fo_call hY hR hE ih hA h fun w s' _ ⟨g1, r, h1, h2, h3, h4⟩ => wp_pure ?_
    subst h1
    obtain ⟨b1, b2⟩ := h3.build hY hR hE hc h2
    exact wp_upd b1 (wp_pure (wp_pure (hQ _ _ ⟨g1, r, rfl, h2, b2, h4⟩)))

theorem blS_wp {s : St σ} {g : Gs} (hA : At p R φ N s g) {c : Nat} {E : Expr} (hc : d.c c = some E) (x : List W) {Q : SR → St σ → Prop} (hQ : ∀ w s', Ans p R φ N g E w s' → Q (.retv w) s') : wp (blS p.C (s.mem (nw c)) (nw c) x) Q X s := by
  have h := (hE _ _ hA.r c E hc).2.2.2.2
  refine wp_popS (wp_seqS (wp_ite (fun c1 => ?_) fun _ => wp_seqS ?_))
  · obtain ⟨n, h1, h2⟩ := h.node (fun h => hA.inv.rows.lt32 h) c1
    exact wp_pure (wp_pure (hQ _ _ ⟨g, n, h1, h2, hA, Up.refl _⟩))
  · refine fo_call hY hR hE ih hA h fun w s' _ ⟨g1, r, h1, h2, h3, h4⟩ => wp_pure ?_
    subst h1
    obtain ⟨b1, b2⟩ := h3.build hY hR hE hc h2
    exact wp_upd b1 (wp_pure (wp_pure (hQ _ _ ⟨g1, r, rfl, h2, b2, h4⟩)))

/-- The value of the variable `i` under `k` binders, pushed. -/
theorem blP_wp {t n : Nat} {v : Nat → Expr} (hF : Frm d t n v) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e i k : Nat} (he : g.D e = some (.bvar i)) (h1 : k ≤ i) (h2 : i < k + n) (x : List W) (h : W) :
    wp (blP p.C (nw (t - 8 + 8 * k)) x (nw e) h) (Pt p R φ N g (v (i - k)) x) X s := by
  have f1 := hF.lo; have f2 := hF.hi
  obtain ⟨-, i32, r1⟩ := hA.inv.rdBvar hY.dm he
  obtain ⟨-, q3, -, q5⟩ := (hE _ _ hA.r).look hY.dm hF (i := i - k) (by omega)
  have e1 : nw (t - 8 + 8 * k) - nw i <<< (3 : Nat) = nw (t - 8 * (i - k + 1)) := by rw [nw_shl (by omega), nw_sub (by omega) (by omega)]; exact congrArg nw (by omega)
  unfold blP
  refine wp_ev r1 (wp_ev (by rw [e1]; exact q3) ?_)
  rw [e1]
  refine wp_ite (fun c1 => ?_) fun _ => wp_popS (wp_seqS ?_)
  · obtain ⟨n, h1, h2⟩ := q5.node (fun h => hA.inv.rows.lt32 h) c1
    exact wp_pure ⟨_, rfl, g, n, h1, h2, hA, Up.refl _⟩
  · refine fo_call hY hR hE ih hA q5 fun w s' _ ⟨g1, r, h1, h2, h3, h4⟩ => wp_pure ?_
    subst h1
    obtain ⟨b1, b2⟩ := h3.build hY hR hE (hF.at_ (i - k) (by omega)) h2
    exact wp_upd b1 (wp_pure ⟨_, rfl, g1, r, rfl, h2, b2, h4⟩)

/-- The leaf of a small term. -/
theorem lpL_ok {t n : Nat} {v : Nat → Expr} (hF : Frm d t n v) {f : Expr → Nat → Expr} (hf : ∀ i k, f (.bvar i) k = ins v n (.bvar i) k) : LeafOk p R φ N X f (fun e k => e.looseBVarsBounded (k + n) = true) (fun k => nw (t - 8 + 8 * k)) (lpL p.C) := by
  refine ⟨fun s g k e i y tl K hA he hi hk hb => ?_, fun s u x K Q hu h => wp_seqS (wp_neg hu (wp_pure h))⟩
  simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hb
  have f1 := hF.lo; have f2 := hF.hi
  obtain ⟨-, i32, r1⟩ := hA.inv.rdBvar hY.dm he
  obtain ⟨-, q3, -⟩ := (hE _ _ hA.r).look hY.dm hF (i := i - k) (by omega)
  have e1 : nw (t - 8 + 8 * k) - nw i <<< (3 : Nat) = nw (t - 8 * (i - k + 1)) := by rw [nw_shl (by omega), nw_sub (by omega) (by omega)]; exact congrArg nw (by omega)
  rw [hf, ins_bvar hi hb]
  refine wp_seqS (wp_pos rfl (wp_ev r1 (wp_ev (by show ld64 p.C s.mem (nw (t - 8 + 8 * k) - nw i <<< (3 : Nat)) = _; rw [e1]; exact q3) ?_)))
  show wp (blS p.C _ (nw (t - 8 + 8 * k) - nw i <<< (3 : Nat)) _) _ X s
  rw [e1]
  exact blS_wp hY hR hE ih hA (hF.at_ (i - k) (by omega)) _ fun _ _ h => h
end

/-! ## The five functions -/

theorem lp_step (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hS : Svc σ p) (hφ : DropOk φ relName) (i1 : ∀ N', N' < N → FoS p φ X d N') (i2 : ∀ N', N' < N → LpS p φ X d N') : LpS p φ X d N := by
  intro R hR hE t n v hF s g k e E hA he hk hr hb
  have f1 := hF.lo
  rw [sc_lp_eq hctx]
  refine plP_wp (q := fun k => nw (t - 8 + 8 * k)) (lv := 0) hY hS hR.clw.clo hφ (ins_hom v n) (bd_dn n) (fun k => ?_) (ptB_ok hY.dm ?_ ?_) (lpL_ok hY hR hE i1 hF fun _ _ => rfl) rfl hA he hk hr hb (M := 2 ^ 32) (hA.inv.rows.lt32 he)
  · show nw _ + 8 = nw _; rw [show (8 : W) = nw 8 from rfl, nw_add]; congr 1
  · intro s g k e E h x hA hk he hb _ hw hr
    refine wp_ite (fun c => ?_) fun c => wp_popS (wp_callN hA.clk (fun hc => less i2 hc (i2 _ hc R hR hE t n v hF s.dec g k e E ⟨hA.inv, hA.r, hA.ffi, Nat.le_refl _⟩ he hk hr hb)) fun w s' _ h => wp_pure ⟨w, rfl, h⟩)
    obtain ⟨i, rfl⟩ := hw.t.1 c
    simp only [NM.rng] at hr; simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hb
    rw [ins_bvar (by omega) hb]
    exact blP_wp hY hR hE i1 hF hA he (by omega) hb x h
  · intro s g k e E h x hA hk he hb _ hw hr
    exact wp_pure ⟨_, rfl, g, e, rfl, by rw [ins_self hr]; exact he, hA, Up.refl _⟩

theorem lpl_step (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hS : Svc σ p) (hφ : DropOk φ relName) (i1 : ∀ N', N' < N → FoS p φ X d N') (i2 : ∀ N', N' < N → LpS p φ X d N') (i3 : ∀ N', N' < N → LplS p φ X d N') : LplS p φ X d N := by
  intro R hR hE t n i v I hF hI s g k e E hA he e1 hk hr hb
  have f1 := hF.lo
  rw [sc_lpl_eq hctx]
  refine plP_wp (q := fun k => nw (t - 8 + 8 * k)) (lv := nw i) hY hS hR.clw.clo hφ (inl_hom I v n) (bd_dn n) (fun k => ?_) (ptB_ok hY.dm ?_ ?_) (lpL_ok hY hR hE i1 hF fun _ _ => rfl) rfl hA he hk hr hb e1
  · show nw _ + 8 = nw _; rw [show (8 : W) = nw 8 from rfl, nw_add]; congr 1
  · intro s g k e E h x hA hk he hb e1 hw hr
    refine wp_ite (fun c => ?_) fun c => wp_ite (fun c1 => wp_popS (wp_callN hA.clk (fun hc => less i2 hc ?_) fun w s' _ h => wp_pure ⟨w, rfl, h⟩)) fun _ =>
      wp_popS (wp_callN hA.clk (fun hc => less i3 hc (i3 _ hc R hR hE t n i v I hF hI s.dec g k e E ⟨hA.inv, hA.r, hA.ffi, Nat.le_refl _⟩ he e1 hk hr hb)) fun w s' _ h => wp_pure ⟨w, rfl, h⟩)
    · obtain ⟨i, rfl⟩ := hw.t.1 c
      simp only [NM.rng] at hr; simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hb
      show wp _ (Pt p R φ N g (ins v n (.bvar i) k) x) X s
      rw [ins_bvar (by omega) hb]
      exact blP_wp hY hR hE i1 hF hA he (by omega) hb x h
    · rw [inl_none (hw.l e1 c1)]
      exact i2 _ hc R hR hE t n v hF s.dec g k e E ⟨hA.inv, hA.r, hA.ffi, Nat.le_refl _⟩ he hk hr hb
  · intro s g k e E h x hA hk he hb e1 hw hr
    unfold iplO
    rw [inl_out hr]
    refine wp_ite (fun c => wp_pure ⟨_, rfl, g, e, rfl, by rw [lf_none (hw.l e1 c)]; exact he, hA, Up.refl _⟩) fun _ => wp_popS ?_
    obtain ⟨j1, j2⟩ := hI _ _ hA.r
    refine wp_callN (Q' := Ans p R φ N g (lf I E)) hA.clk (fun _ => ?_) fun w s' _ h => wp_pure ⟨w, rfl, h⟩
    rw [← j2]; exact sc_lv1_wp hctx hY hS hR.clu hφ hA.dec he e1 j1

theorem il_step (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hS : Svc σ p) (hφ : DropOk φ relName) (i1 : ∀ N', N' < N → FoS p φ X d N') (i4 : ∀ N', N' < N → IlS p φ X d N') : IlS p φ X d N := by
  intro R hR hE t n γ v f P hF hT hf hW s g k e E hA he hk hr hb
  have hC := hY.dm
  have f1 := hF.lo; have f2 := hF.hi
  have bdn : Dn fun e k => e.looseBVarsBounded (k + n) = true ∧ P e k := by
    have h1 := bd_dn n; have h2 := hf.dn
    exact ⟨fun h => ⟨⟨(h1.app h.1).1, (h2.app h.2).1⟩, ⟨(h1.app h.1).2, (h2.app h.2).2⟩⟩, fun h => ⟨⟨(h1.lam h.1).1, (h2.lam h.2).1⟩, ⟨(h1.lam h.1).2, (h2.lam h.2).2⟩⟩, fun h => ⟨⟨(h1.pi h.1).1, (h2.pi h.2).1⟩, ⟨(h1.pi h.1).2, (h2.pi h.2).2⟩⟩,
      fun h => ⟨⟨(h1.letE h.1).1, (h2.letE h.2).1⟩, ⟨(h1.letE h.1).2.1, (h2.letE h.2).2.1⟩, ⟨(h1.letE h.1).2.2, (h2.letE h.2).2.2⟩⟩, fun h => ⟨h1.proj h.1, h2.proj h.2⟩⟩
  have rc : RcOk p R φ N X f (fun e k => e.looseBVarsBounded (k + n) = true ∧ P e k) (Nm.l_sc_il p.C) := fun s g k e E h1 h2 h3 h4 h5 h6 =>
    less i4 h2 (i4 _ h2 R hR hE t n γ v f P hF hT hf hW s.dec g k e E ⟨h1.inv, h1.r, h1.ffi, Nat.le_refl _⟩ h4 h3 h6 h5)
  have psh : ∀ {g : Gs} {E : Expr} {x : List W} (w : W) (s' : St σ), s'.clock ≤ N → Ans p R φ N g E w s' → wp (PM.pure (SR.norm (w :: x))) (Pt p R φ N g E x) X s' := fun w s' _ h => wp_pure ⟨w, rfl, h⟩
  have out : ∀ {s : St σ} {g : Gs} {k n' : Nat} {E : Expr} {h : W} {x : List W}, At p R φ N s g → k ≤ 65520 → g.D n' = some E → Hw n' E h → P E k → ¬ nw k < h >>> (16 : Nat) → wp (PM.pure (SR.norm (nw n' :: x))) (Pt p R φ N g (f E k) x) X s := fun hA hk hE hw hP c =>
    wp_pure ⟨_, rfl, _, _, rfl, by rw [hf.self _ _ hP (bounded_of_rng (by omega) (by have := mt (hw.lt (by omega)).2 c; omega))]; exact hE, hA, Up.refl _⟩
  have tg : ∀ {s : St σ} {g : Gs} {n' : Nat} {E : Expr}, At p R φ N s g → g.D n' = some E → ∃ t, ld8 p.C s.mem (nw n' + 12) = some (nw t) ∧ t < 256 ∧ (t = 1 ↔ ∃ i, E = .bvar i) := fun hA hE => by
    obtain ⟨t, fl, -, h2, -, h3, -, -, h5⟩ := hA.inv.hd hC hE; exact ⟨t, h3, h2, h5⟩
  have sp : ∀ {s : St σ} {g : Gs}, At p R φ N s g → ld64 p.C s.mem 68720001032 = some (nw t) := fun hA => by rw [← hT _ _ hA.r]; exact ld64_nw hC (k := 68720001032) (by decide) (by decide) (by decide)
  have bv : ∀ {i k : Nat}, k ≤ 65520 → k + 1 ≤ NM.rng (.bvar i) → (Expr.bvar i).looseBVarsBounded (k + n) = true → k ≤ i ∧ i < k + n := fun hk h1 h2 => by
    simp only [NM.rng] at h1; simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h2; omega
  have adr : ∀ {i k : Nat}, k ≤ i → i < k + n → i < 2 ^ 32 → nw t - (nw i - nw k + 1) <<< (3 : Nat) = nw (t - 8 * (i - k + 1)) := fun h1 h2 h3 => by
    rw [nw_sub h1 (by omega), show (1 : W) = nw 1 from rfl, nw_add, nw_shl (by omega), nw_sub (by omega) (by omega)]
  have pY : PtOk p R φ N X f (fun e k => e.looseBVarsBounded (k + n) = true ∧ P e k) (ilY p.C) := fun s g k n' E h x hA hk hE' hb hw => by
    refine wp_ite (fun c => ?_) fun c => out hA hk hE' hw hb.2 c
    have c := (hw.lt (by omega)).1 c
    obtain ⟨u, t1, t2, t3⟩ := tg hA hE'
    have cal : ∀ l : W → List W, ∀ Q : SR → St σ → Prop, (∀ w s', Ans p R φ N g (f E k) w s' → Q (.norm (l w)) s') → wp ((Nm.l_sc_il p.C (nw n') (nw k)).call (fun w => PM.pure (SR.norm (l w))) PM.throw) Q X s := fun l Q hQ =>
      wp_callN hA.clk (fun hc => rc s g k n' E hA hc hk hE' hb c) fun w s' _ h => wp_pure (hQ w s' h)
    refine wp_ev t1 (wp_ite (fun c1 => ?_) fun _ => cal _ _ fun w s' h => ⟨w, rfl, h⟩)
    obtain ⟨i, rfl⟩ := t3.1 ((nw_iff (b := 1) (by omega) (by omega)).1 c1)
    obtain ⟨h1, h2⟩ := bv hk c hb.1
    obtain ⟨-, i32, r1⟩ := hA.inv.rdBvar hC hE'
    obtain ⟨-, q3, -, q5⟩ := (hE _ _ hA.r).look hC hF (i := i - k) (by omega)
    refine wp_ev (sp hA) (wp_ev r1 (wp_ev (by rw [adr h1 h2 i32]; exact q3) (wp_ite (fun c2 => ?_) fun _ => wp_popS (cal _ _ fun w s' h => ⟨w, rfl, h⟩))))
    obtain ⟨r, r2, r3⟩ := q5.node (fun h => hA.inv.rows.lt32 h) c2
    exact wp_pure ⟨_, rfl, g, r, r2, by rw [hf.bv, ins_bvar h1 h2]; exact r3, hA, Up.refl _⟩
  have pU : PtOk p R φ N X f (fun e k => e.looseBVarsBounded (k + n) = true ∧ P e k) (ilU p.C) := fun s g k n' E h x hA hk hE hb hw =>
    wp_ite (fun c => wp_callN hA.clk (fun hc => rc s g k n' E hA hc hk hE hb ((hw.lt (by omega)).1 c)) psh) fun c => out hA hk hE hw hb.2 c
  rw [sc_il_eq hctx]
  unfold ilP
  obtain ⟨u, t1, t2, t3⟩ := tg hA he
  refine wp_ev t1 (wp_retS (wp_seqS (wp_ite (fun c1 => ?_) fun c1 => wp_pure ?_)))
  · obtain ⟨i, rfl⟩ := t3.1 ((nw_iff (b := 1) (by omega) (by omega)).1 c1)
    obtain ⟨h1, h2⟩ := bv hk hr hb.1
    obtain ⟨-, i32, r1⟩ := hA.inv.rdBvar hC he
    obtain ⟨-, q3, -⟩ := (hE _ _ hA.r).look hC hF (i := i - k) (by omega)
    refine wp_ev (sp hA) (wp_ev r1 (wp_ev (by rw [adr h1 h2 i32]; exact q3) ?_))
    rw [adr h1 h2 i32, hf.bv, ins_bvar h1 h2]
    exact blR_wp hY hR hE i1 hA (hF.at_ (i - k) (by omega)) _ fun _ _ h => h
  · exact rwP_wp hY hR.clw.clo hφ hW hA he (by omega) (by omega) fun hk' y z => igB_wp hY hS hR.clw.clo hφ hf.hom bdn rc (fun _ => pY) pY pU hA he t1 c1 hk' hr hb _ _

theorem ill_step (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hS : Svc σ p) (hφ : DropOk φ relName) (i4 : ∀ N', N' < N → IlS p φ X d N') (i5 : ∀ N', N' < N → IllS p φ X d N') : IllS p φ X d N := by
  intro R hR hE t n γ i v I hF hT hI hJ hW s g k e E hA he e1 hk hb
  have hC := hY.dm
  have f1 := hF.lo; have f2 := hF.hi
  have rc : RaOk p R φ N X (inl I v n) (BD n) N1 (Nm.l_sc_ill p.C) := fun s g k e E h1 h2 h3 h4 h5 h6 =>
    less i5 h2 (i5 _ h2 R hR hE t n γ i v I hF hT hI hJ hW s.dec g k e E ⟨h1.inv, h1.r, h1.ffi, Nat.le_refl _⟩ h4 h6 h3 h5).1
  have rf : RfL p R φ N X (inl I v n) (BD n) (Nm.l_sc_illf p.C) := fun s g k e F Y h1 h2 h3 h4 h5 h6 =>
    less i5 h2 ((i5 _ h2 R hR hE t n γ i v I hF hT hI hJ hW s.dec g k e _ ⟨h1.inv, h1.r, h1.ffi, Nat.le_refl _⟩ h4 h6 h3 h5).2 ⟨F, Y, rfl⟩)
  have ig : RgL p R φ N X (inl I v n) (BD n) (Nm.l_sc_il p.C) := fun s g k e E h1 h2 h3 h4 h5 h6 h7 =>
    less i4 h2 (i4 _ h2 R hR hE t n γ v (inl I v n) (fun e _ => e.hasLevelParam = false) hF hT ⟨inl_hom I v n, nlp_dn, fun _ _ => rfl, fun _ _ h1 h2 => by rw [inl_out h2, lf_none h1]⟩ hW s.dec g k e E
      ⟨h1.inv, h1.r, h1.ffi, Nat.le_refl _⟩ h4 h3 h7 ⟨h6, h5⟩)
  have sp : ∀ {s : St σ} {g : Gs}, At p R φ N s g → ld64 p.C s.mem 68720001032 = some (nw t) := fun hA => by rw [← hT _ _ hA.r]; exact ld64_nw hC (k := 68720001032) (by decide) (by decide) (by decide)
  have pc : PcL p R φ N X (inl I v n) (BD n) (illQ p.C) := by
    intro D T L T2 L2 hTL hTL2 s g k e E h hA hk he e1 hb hw Q hQ
    unfold illQ
    refine dP_wp hctx hY hS hR.clu hφ hI hJ rc ig hTL hA hk he e1 hb hw hQ ?_
    rintro j rfl h1 h2
    have r0 : k + 1 ≤ NM.rng (.bvar j) := by simp only [NM.rng]; omega
    obtain ⟨-, i32, r1⟩ := hA.inv.rdBvar hC he
    obtain ⟨-, q3, -, q5⟩ := (hE _ _ hA.r).look hC hF (i := j - k) (by omega)
    have adr : nw t - (nw j - nw k + 1) <<< (3 : Nat) = nw (t - 8 * (j - k + 1)) := by
      rw [nw_sub h1 (by omega), show (1 : W) = nw 1 from rfl, nw_add, nw_shl (by omega), nw_sub (by omega) (by omega)]
    refine wp_ev (sp hA) (wp_ev r1 (wp_ev (by rw [adr]; exact q3) (wp_ite (fun c2 => ?_) fun _ => wp_popS (wp_callN hA.clk (fun hc => ig s g k e (.bvar j) hA hc hk he rfl hb r0) fun w s' _ h' => wp_pure ?_))))
    · obtain ⟨r, r2, r3⟩ := q5.node (fun h => hA.inv.rows.lt32 h) c2
      exact wp_pure (hQ _ _ ⟨g, r, r2, by show g.D r = some (ins v n (.bvar j) k); rw [ins_bvar h1 h2]; exact r3, hA, Up.refl _⟩)
    · show Q (.norm (T2 (L2 _ h w))) s'
      rw [hTL2]; exact hQ w s' h'
  refine ⟨?_, ?_⟩
  · rw [sc_ill_eq hctx]; exact dlP_wp hctx hY hS hR.clu hφ hI hJ hW rc rf ig pc hA he e1 hk hb
  · rintro ⟨F, Y, rfl⟩
    rw [sc_illf_eq hctx]; exact dfP_wp hY hS hR.clw.clo hφ (inl_hom I v n) (bd_dn n) rf pc hA he hk hb e1

/-- **A walk inside of a run**: what it needs (`R2`), and that all is as before when the parameters are put back. -/
theorem walk_in (hY : Hyp p X) (hR : ClE d R) (hE : ∀ m g, R m g → CEnv m g.D g.A d) (hφ : DropOk φ relName) {s : St σ} {g : Gs} (hA : At p R φ N s g) (f : Expr → Nat → Expr) {x : List W} {K : List W → PM σ SR} {Q : SR → St σ → Prop}
    (hK : ∀ s2 : St σ, (∀ k, k < 2 ^ 64 → k ≠ 68720001024 → k ≠ 68720001104 → s2.mem (nw k) = s.mem (nw k)) →
      (∀ m3 : W → W, (∀ k, k < 2 ^ 64 → ¬ (k = 68720001032 ∨ k = 68720001168) → m3 (nw k) = s2.mem (nw k)) →
        ∃ (g2 : Gs) (R2 : (W → W) → Gs → Prop), g2.D = g.D ∧ g2.A = g.A ∧ ClE d R2 ∧ (∀ m g, R2 m g → CEnv m g.D g.A d) ∧ At p R2 φ N { s2 with mem := m3 } g2 ∧ Wkg R2 (g.gn + 1) f ∧ (∀ m' g', R2 m' g' → (∀ k, Par k → m' (nw k) = m3 (nw k)) ∧ Stm d s.mem m' g g') ∧
          ∀ (s4 : St σ) (g4 : Gs) (m5 : W → W), At p R2 φ N s4 g4 → (∀ k, k < 2 ^ 64 → ¬ Par k → m5 (nw k) = s4.mem (nw k)) → (∀ k, Par k → m5 (nw k) = s.mem (nw k)) → At p R φ N { s4 with mem := m5 } g4 ∧ Up g g4) →
      wp (K x) Q X s2) : wp (((Nm.l_sc_walk p.C).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS K) Q X s := by
  refine wp_seqS (wp_callN hA.clk (fun _ => sc_walk_wp (s := s.dec) hY hA.inv (hφ.same hA.ffi) (mng f)) fun _ s2 hc2 ⟨i2, a2, f2, e2, o2⟩ => wp_pure (hK s2 o2 fun m3 h3 => ?_))
  obtain ⟨i3, a3⟩ := i2.par (m' := m3) hY.fr hY.dm fun k hk hn => h3 k hk fun c => hn (by unfold Par; omega)
  have a23 : Sta s.mem m3 g (g.walk (mng f)) := a2.trans a3
  have e3 : CEnv m3 g.D g.A d := (a23.stm (d := d)).env (hE _ _ hA.r)
  refine ⟨g.walk (mng f), fun m' g' => Stn d m3 m' (g.walk (mng f)) g', rfl, rfl, ⟨fun _ _ _ _ h1 h2 => h1.trans h2, fun m g' h => (hR.tp _ _ hA.r).of (h.top.trans a23.top)⟩, fun m g h => h.env e3, ⟨i3, Stn.refl _ _, by show SameF φ s2.ffi; rw [f2]; exact hA.ffi, hc2⟩,
    fun m g' h => ⟨by rw [h.par _ (.inl rfl), h3 _ (by decide) (by omega)]; exact e2, by rw [h.wk (g.gn + 1) (Nat.le_refl _)]; exact if_pos rfl⟩, fun m' g' h => ⟨h.par, a23.stm.trans h.toStm⟩, fun s4 g4 m5 h4 h5 h6 => ?_⟩
  obtain ⟨i5, a5⟩ := h4.inv.par (m' := m5) hY.fr hY.dm h5
  have st : Stm d s.mem m5 g g4 := (a23.stm.trans h4.r.toStm).trans a5.stm
  exact ⟨⟨i5, hR _ _ _ _ hA.r ⟨st, h6⟩, h4.ffi, h4.clk⟩, st.up⟩

theorem fo_step (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hS : Svc σ p) (hφ : DropOk φ relName) (i1 : ∀ N', N' < N → FoS p φ X d N') (i2 : ∀ N', N' < N → LpS p φ X d N') (i3 : ∀ N', N' < N → LplS p φ X d N')
    (i4 : ∀ N', N' < N → IlS p φ X d N') (i5 : ∀ N', N' < N → IllS p φ X d N') : FoS p φ X d N := by
  intro R hR hE s g w E hA hw
  have hC := hY.dm
  rw [sc_fo_eq hctx]
  unfold foP
  rcases hw with ⟨r, rfl, hr⟩ | ⟨x, t, l, n, v, I, Y, rfl, hx, hF, hL, hrn, hl0, rfl⟩
  · exact wp_pos (node_hi (hA.inv.rows.lt32 hr)) (wp_pure ⟨g, r, rfl, hr, hA, Up.refl _⟩)
  have x32 := hA.inv.rows.lt32 hx
  have f1 := hF.lo; have f2 := hF.hi; have f3 := hF.al
  have t0 : 143881404416 < t := by omega
  have l2 : l < 2 := by rcases hL with h | h <;> omega
  have r8 : NM.rng Y < 65535 := by omega
  have bd : Y.looseBVarsBounded n = true := bounded_of_rng (by omega) hrn
  rw [clo_lo x32 f2.1 l2, clo_top x32 f2.1 l2 f3 t0]
  refine wp_neg (clo_ne x32 f2.1 l2 f3 t0) ?_
  have hR1 : ClE d fun m' g' => R m' g' ∧ Stn d s.mem m' g g' := hR.and s.mem g
  have hE1 : ∀ m' g', (R m' g' ∧ Stn d s.mem m' g g') → CEnv m' g'.D g'.A d := fun m' g' h => hE _ _ h.1
  have hA1 : At p (fun m' g' => R m' g' ∧ Stn d s.mem m' g g') φ N s g := ⟨hA.inv, ⟨hA.r, Stn.refl _ _⟩, hA.ffi, hA.clk⟩
  have out : ∀ {e : Expr} w s', Ans p (fun m' g' => R m' g' ∧ Stn d s.mem m' g g') φ N g e w s' → Ans p R φ N g e w s' := fun w s' ⟨g', r, h1, h2, h3, h4⟩ => ⟨g', r, h1, h2, ⟨h3.inv, h3.r.1, h3.ffi, h3.clk⟩, h4⟩
  obtain ⟨ty, _, _, h1, _, t1, _, _, k1⟩ := hA.inv.hd hC hx
  obtain ⟨h, w1, w2⟩ := hA.inv.hw hC hx
  have q := (hA.inv.rows.Rng hx).ad; have q' := hA.inv.rows.Rng hx; unfold Rng at q'
  refine wp_ev t1 (wp_retS (wp_seqS (wp_ite (fun c1 => ?_) fun _ => wp_pure ?_)))
  · obtain ⟨i, rfl⟩ := k1.1 ((nw_iff (b := 1) (by omega) (by decide)).1 c1)
    obtain ⟨-, -, q1⟩ := hA.inv.rdBvar hC hx
    have hin : i < n := bv_lt hrn f2.2
    obtain ⟨q2, q3, -⟩ := (hE _ _ hA.r).look hC hF hin
    refine wp_ev q1 (wp_ev (by rw [q2]; exact q3) ?_)
    rw [q2, show inl I v n (.bvar i) 0 = v i from ins_bvar (Nat.zero_le _) (by omega)]
    exact blR_wp hY hR hE i1 hA (hF.at_ i hin) _ fun _ _ h => h
  have node : ∀ {s1 : St σ}, At p (fun m' g' => R m' g' ∧ Stn d s.mem m' g g') φ N s1 g → Lvc s1.mem g.A d t x l I := fun h => hL.mono (Atoms.Ext.refl _) h.r.2.top h.r.2.cel ⟨by omega, f2.1⟩
  have cl := hR1.clw.clo
  have t8 : nw t - 8 = nw (t - 8 + 8 * 0) := by rw [show (8 : W) = nw 8 from rfl, nw_sub (by omega) (by omega), Nat.mul_zero, Nat.add_zero]
  have k0 : (65536 : W) = kk 0 := by unfold kk; rfl
  have lvn : lf I Y = Y → inl I v n Y 0 = ins v n Y 0 := fun h => by unfold inl; rw [h]
  -- the walks
  have goW : ∀ (u : W) (s1 : St σ), At p (fun m' g' => R m' g' ∧ Stn d s.mem m' g g') φ N s1 g → wp (foW p.C [u, nw t, nw x, clo x t l]) (popQ List.tail (retQ (Ans p R φ N g (inl I v n Y 0)))) X s1 := fun u s1 hB => by
    unfold foW
    refine wp_ev (ld64_nw hC (k := 68720001032) (by decide) (by decide) (by decide)) (wp_ev (ld64_nw hC (k := 68720001024) (by decide) (by decide) (by decide)) (wp_popS (wp_seqS ?_)))
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [clo_lv x32 f2.1 l2]
    refine wp_ite (fun c => wp_pure ?_) fun c => ?_
    · have l0 : l = 0 := (nw_iff (b := 0) (by omega) (by decide)).1 c
      have hI : I = NM.Inst.id := by rcases hL with h | h; · exact h.2
                                     · omega
      refine walk_in hY hR1 hE1 hφ hB (ins v n) fun s2 o2 hh => ?_
      refine wp_upd (st64_nw hC (k := 68720001032) (nw t) (by decide) (by decide) (by decide)) ?_
      obtain ⟨g2, R2, e1, e2, c2, d2, hA2, hW, hV, hO⟩ := hh (upd1 s2.mem (nw 68720001032) (nw t)) fun k hk hn => by rw [upd_nw _ _ (by decide) hk, ite_eq_right fun c => hn (.inl c)]
      refine wp_callN hA2.clk (fun hc => less i4 hc (i4 _ hc R2 c2 d2 t n (g.gn + 1) v (ins v n) (fun _ _ => True) hF (fun m' g' h => by rw [(hV m' g' h).1 _ (by unfold Par; omega), upd_nw _ _ (by decide) (by decide), ite_eq_left rfl])
        ⟨ins_hom v n, ⟨fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial, trivial⟩, fun _ => trivial⟩, fun _ _ => rfl, fun _ _ _ h => ins_self h⟩ hW _ g2 0 x Y
        ⟨hA2.inv, hA2.r, hA2.ffi, Nat.le_refl _⟩ (by rw [e1]; exact hx) (by omega) (by have := hl0 l0; omega) ⟨by rw [Nat.zero_add]; exact bd, trivial⟩)) ?_
      rintro _ s4 _ ⟨g4, r, rfl, h2, h3, h4⟩
      refine wp_upd (st64_nw hC (k := 68720001032) _ (by decide) (by decide) (by decide)) (wp_upd (st64_nw hC (k := 68720001024) _ (by decide) (by decide) (by decide)) (wp_pure (out _ _ ?_)))
      have hb := hO s4 g4 (upd1 (upd1 s4.mem (nw 68720001032) (s1.mem (nw 68720001032))) (nw 68720001024) (s1.mem (nw 68720001024))) h3 (fun k hk hn => by
          rw [upd_nw _ _ (by decide) hk, ite_eq_right fun c => hn (by unfold Par; omega), upd_nw _ _ (by decide) hk, ite_eq_right fun c => hn (by unfold Par; omega)]) fun k hk => by
        have k64 : k < 2 ^ 64 := by unfold Par at hk; omega
        rw [upd_nw _ _ (by decide) k64, upd_nw _ _ (by decide) k64]
        by_cases c1 : k = 68720001024
        · rw [ite_eq_left c1, c1]
        by_cases c3 : k = 68720001032
        · rw [ite_eq_right c1, ite_eq_left c3, c3]
        rw [ite_eq_right c1, ite_eq_right c3, (hV _ _ h3.r).1 k hk, upd_nw _ _ (by decide) k64, ite_eq_right c3]
        exact o2 k k64 c1 (by unfold Par at hk; omega)
      exact ⟨g4, r, rfl, by rw [hI, inl_id]; exact h2, hb.1, hb.2⟩
    · obtain ⟨l1, x1, i, i0, j1, j2, j3, rfl⟩ : l = 1 ∧ x < N1 ∧ ∃ i, i ≠ 0 ∧ i < g.A.nin ∧ s1.mem (nw t) = nw i ∧ (d.c t = none ∧ t < d.hi ∧ t < ssp s1.mem) ∧ I = g.A.inst i := by
        rcases node hB with h | h
        · exact absurd (by rw [h.1]; rfl) c
        · exact h
      obtain ⟨h', w1', w2'⟩ := hB.inv.hw hC hx
      refine wp_ev (ld64_nw hC f3 (by omega) (by omega)) (wp_ev w1' ?_)
      rw [j2]
      have lvi : ∀ m' g', Stm d s.mem m' g g' → i < g'.A.nin ∧ g'.A.inst i = g.A.inst i := fun m' g' h => ⟨Nat.lt_of_lt_of_le j1 h.A.nin, h.A.inst i j1⟩
      refine wp_ite (fun c1 => wp_popS (wp_callN hB.clk (fun _ => sc_lv1_wp hctx hY hS hR1.clu hφ hB.dec hx x1 j1) fun w s' _ h => wp_pure (out _ _ ?_))) fun c1 => ?_
      · rw [w2'.r] at c1
        rw [inl_out (bounded_of_rng (by omega) (Nat.le_of_eq ((nw_iff (b := 0) (by omega) (by decide)).1 c1)))]; exact h
      refine wp_ev (ld64_nw hC (k := 68720001168) (by decide) (by decide) (by decide)) (wp_popS ?_)
      refine walk_in hY hR1 hE1 hφ hB (inl (g.A.inst i) v n) fun s2 o2 hh => ?_
      refine wp_upd (st64_nw hC (k := 68720001032) (nw t) (by decide) (by decide) (by decide)) (wp_upd (st64_nw hC (k := 68720001168) (nw i) (by decide) (by decide) (by decide)) ?_)
      have ev : ∀ k, k < 2 ^ 64 → upd1 (upd1 s2.mem (nw 68720001032) (nw t)) (nw 68720001168) (nw i) (nw k) = if k = 68720001168 then nw i else if k = 68720001032 then nw t else s2.mem (nw k) := fun k hk => by rw [upd_nw _ _ (by decide) hk, upd_nw _ _ (by decide) hk]
      obtain ⟨g2, R2, e1, e2, c2, d2, hA2, hW, hV, hO⟩ := hh (upd1 (upd1 s2.mem (nw 68720001032) (nw t)) (nw 68720001168) (nw i)) fun k hk hn => by rw [ev k hk, ite_eq_right fun c => hn (.inr c), ite_eq_right fun c => hn (.inl c)]
      refine wp_callN hA2.clk (fun hc => less i5 hc ((i5 _ hc).l R2 c2 d2 t n (g.gn + 1) i v (g.A.inst i) hF (fun m' g' h => by rw [(hV m' g' h).1 _ (by unfold Par; omega), ev _ (by decide)]; rfl)
        (fun m' g' h => lvi m' g' (hB.r.2.toStm.trans (hV m' g' h).2)) (fun m' g' h => by rw [(hV m' g' h).1 _ (by unfold Par; omega), ev _ (by decide)]; rfl) hW _ g2 0 x Y
        ⟨hA2.inv, hA2.r, hA2.ffi, Nat.le_refl _⟩ (by rw [e1]; exact hx) x1 (by omega) (by rw [Nat.zero_add]; exact bd))) ?_
      rintro _ s4 _ ⟨g4, r, rfl, h2, h3, h4⟩
      refine wp_upd (st64_nw hC (k := 68720001032) _ (by decide) (by decide) (by decide)) (wp_upd (st64_nw hC (k := 68720001024) _ (by decide) (by decide) (by decide)) (wp_upd (st64_nw hC (k := 68720001168) _ (by decide) (by decide) (by decide)) (wp_pure (out _ _ ?_))))
      have hb := hO s4 g4 (upd1 (upd1 (upd1 s4.mem (nw 68720001032) (s1.mem (nw 68720001032))) (nw 68720001024) (s1.mem (nw 68720001024))) (nw 68720001168) (s1.mem (nw 68720001168))) h3 (fun k hk hn => by
          rw [upd_nw _ _ (by decide) hk, ite_eq_right fun c => hn (by unfold Par; omega), upd_nw _ _ (by decide) hk, ite_eq_right fun c => hn (by unfold Par; omega), upd_nw _ _ (by decide) hk, ite_eq_right fun c => hn (by unfold Par; omega)]) fun k hk => by
        have k64 : k < 2 ^ 64 := by unfold Par at hk; omega
        rw [upd_nw _ _ (by decide) k64, upd_nw _ _ (by decide) k64, upd_nw _ _ (by decide) k64]
        by_cases c0 : k = 68720001168
        · rw [ite_eq_left c0, c0]
        by_cases c1 : k = 68720001024
        · rw [ite_eq_right c0, ite_eq_left c1, c1]
        by_cases c3 : k = 68720001032
        · rw [ite_eq_right c0, ite_eq_right c1, ite_eq_left c3, c3]
        rw [ite_eq_right c0, ite_eq_right c1, ite_eq_right c3, (hV _ _ h3.r).1 k hk, ev k k64, ite_eq_right c0, ite_eq_right c3]
        exact o2 k k64 c1 (by unfold Par at hk; omega)
      exact ⟨g4, r, rfl, h2, hb.1, hb.2⟩
  -- the size is known
  have goS : ∀ (u : W) (s1 : St σ), At p (fun m' g' => R m' g' ∧ Stn d s.mem m' g g') φ N s1 g → (u < 64 → 1 ≤ NM.rng Y) → wp (foS p.C [u, nw t, nw x, clo x t l]) (popQ List.tail (retQ (Ans p R φ N g (inl I v n Y 0)))) X s1 := fun u s1 hB hu => by
    have lp : lf I Y = Y → 1 ≤ NM.rng Y → ∀ {Q : SR → St σ → Prop}, (∀ w s', Ans p R φ N g (inl I v n Y 0) w s' → Q (.retv w) s') → wp ((Nm.l_sc_lp p.C (nw x) (nw t - 8) 65536).call (fun w => PM.pure (SR.retv w)) PM.throw) Q X s1 := fun h hr Q hQ => by
      rw [t8, k0]
      refine wp_callN hB.clk (fun hc => less i2 hc (i2 _ hc _ hR1 hE1 t n v hF s1.dec g 0 x Y ⟨hB.inv, hB.r, hB.ffi, Nat.le_refl _⟩ hx (by omega) (by omega) (by rw [Nat.zero_add]; exact bd))) fun w s' _ h' => wp_pure (hQ _ _ (out _ _ ?_))
      rw [lvn h]; exact h'
    unfold foS
    refine wp_seqS (wp_ite (fun c => wp_seqS ?_) fun _ => wp_pure (goW u s1 hB))
    have hr := hu c
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [clo_lv x32 f2.1 l2]
    refine wp_ite (fun c => wp_pure (lp ?_ hr fun _ _ h => h)) fun c => ?_
    · have l0 : l = 0 := (nw_iff (b := 0) (by omega) (by decide)).1 c
      rcases hL with h | h
      · rw [h.2]; exact lf_id _
      · omega
    obtain ⟨l1, x1, i, i0, j1, j2, j3, rfl⟩ : l = 1 ∧ x < N1 ∧ ∃ i, i ≠ 0 ∧ i < g.A.nin ∧ s1.mem (nw t) = nw i ∧ (d.c t = none ∧ t < d.hi ∧ t < ssp s1.mem) ∧ I = g.A.inst i := by
      rcases node hB with h | h
      · exact absurd (by rw [h.1]; rfl) c
      · exact h
    obtain ⟨fl, b1, b2, b3, -⟩ := hB.inv.rdFl hC hx
    refine wp_ev b2 (wp_ite (fun c2 => wp_pure (lp (lf_none ((b3 x1).1 ((nw_bit0 b1).1 c2))) hr fun _ _ h => h)) fun _ => wp_ev (ld64_nw hC f3 (by omega) (by omega)) ?_)
    rw [j2, t8, k0]
    exact wp_callN hB.clk (fun hc => less i3 hc (i3 _ hc _ hR1 hE1 t n i v _ hF (fun m' g' h => ⟨Nat.lt_of_lt_of_le j1 h.2.A.nin, h.2.A.inst i j1⟩) s1.dec g 0 x Y ⟨hB.inv, hB.r, hB.ffi, Nat.le_refl _⟩ hx x1 (by omega) (by omega) (by rw [Nat.zero_add]; exact bd)))
      fun w s' _ h' => wp_pure (out _ _ h')
  show wp (PM.ev (fun s => ld32 p.C s.mem (246960621568 + nw x + 4)) fun v => PM.ev (fun s => ld32 p.C s.mem (nw x + 12)) fun v_1 =>
    PM.popS List.tail ((if v_1 < 65536 then PM.pure (SR.norm [64, nw t, nw x, clo x t l]) else if v = 0 then (Nm.l_sc_sz p.C (nw x)).call (fun w => PM.pure (SR.norm [w, nw t, nw x, clo x t l])) PM.throw
      else PM.pure (SR.norm [v, nw t, nw x, clo x t l])).seqS (foS p.C))) (retQ (Ans p R φ N g (inl I v n Y 0))) X s
  rw [show (246960621568 : W) = nw 246960621568 from rfl, show (4 : W) = nw 4 from rfl, nw_add, nw_add]
  refine wp_ev (ld32_rd hC (by omega) (by omega) (by omega)) ?_
  refine wp_ev w1 (wp_popS (wp_seqS (wp_ite (fun c => wp_pure (goS _ _ hA1 fun h => absurd h (by decide))) fun c => ?_)))
  have r1 : 1 ≤ NM.rng Y := (w2.k 0 (by decide)).1 (by rw [← k0]; exact BitVec.not_lt.1 c)
  refine wp_ite (fun _ => wp_callN hA1.clk (fun _ => sc_sz_wp hctx hY cl N s.dec g x Y hA1.dec hx r1) fun w s' _ ⟨_, _, _, h⟩ => wp_pure (goS _ _ h fun _ => r1)) fun _ => wp_pure (goS _ _ hA1 fun _ => r1)

/-- **The five functions.** -/
theorem fo_grp (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hS : Svc σ p) (hφ : DropOk φ relName) (d : Den) : ∀ N, FoS p φ X d N ∧ LpS p φ X d N ∧ LplS p φ X d N ∧ IlS p φ X d N ∧ IllS p φ X d N := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    have i1 := fun N' h => (ih N' h).1; have i2 := fun N' h => (ih N' h).2.1; have i3 := fun N' h => (ih N' h).2.2.1; have i4 := fun N' h => (ih N' h).2.2.2.1; have i5 := fun N' h => (ih N' h).2.2.2.2
    exact ⟨fo_step hctx hY hS hφ i1 i2 i3 i4 i5, lp_step hctx hY hS hφ i1 i2, lpl_step hctx hY hS hφ i1 i2 i3, il_step hctx hY hS hφ i1 i4, ill_step hctx hY hS hφ i4 i5⟩

/-- **`sc_fo`**: the term a word stands for, built. -/
theorem sc_fo_wp (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hS : Svc σ p) (hφ : DropOk φ relName) (hR : ClE d R) (hE : ∀ m g, R m g → CEnv m g.D g.A d) {s : St σ} {g : Gs} {w : W} {E : Expr} (hA : At p R φ N s g) (hw : Ent s.mem g.D g.A d w E) :
    wp (Nm.l_sc_fo p.C w) (Ans p R φ N g E) X s := (fo_grp hctx hY hS hφ d N).1 R hR hE s g w E hA hw
end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.sc_lp_eq
#print axioms ConPanqueque.Lift.Sh.sc_lpl_eq
#print axioms ConPanqueque.Lift.Sh.sc_il_eq
#print axioms ConPanqueque.Lift.Sh.sc_ill_eq
#print axioms ConPanqueque.Lift.Sh.sc_fo_eq
#print axioms ConPanqueque.Lift.Sh.blP_wp
#print axioms ConPanqueque.Lift.Sh.lpL_ok
#print axioms ConPanqueque.Lift.Sh.lp_step
#print axioms ConPanqueque.Lift.Sh.lpl_step
#print axioms ConPanqueque.Lift.Sh.il_step
#print axioms ConPanqueque.Lift.Sh.ill_step
#print axioms ConPanqueque.Lift.Sh.sc_fo_wp
