import ConPanqueque.Lift.Trial.PairIn

/-!
# Trial: the shell of `cv`

**`cv_main_wp`**: `cv_main` is the model's `cvMain2`.  **`cv_wp`**: `cv` is `cvShell`: the tables of pairs are asked, and the verdict is stored.
Both are over `same_closure`, `is_proof`, `whnf_core` and `cv_lazy` for fewer clock units.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (pair)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM (assoc2All)
open NM.L2 (FCell AtomOps State K VOK VRec Tabs setT rowD skip2 cvMain2 cvShell getPos2 getNeg2 putPos2 putNeg2 posHit2 negHit2 whnfCore2 outside2)

variable {σ : Type}

/-! ### The model's side -/

section
variable {Sm : Nat × Nat → Nat → Nat → K Bool} {Pf : Nat × Nat → Nat → K Bool} {Wc : Nat × Nat → Nat → K Nat} {Lz : Nat × Nat → Nat → Nat → Option Nat → K Bool} {u v : Nat} {A : Option Nat} {fs fs1 fs2 fs3 fs' : State}

theorem runs_cvm_same (h : Runs (fun k => outside2 (Sm k u v)) fs true fs') : Runs (fun k => cvMain2 (Sm k) (Pf k) (Wc k) (Lz k) u v A) fs true fs' := by
  unfold cvMain2
  exact Runs.bind (a := true) (fs1 := fs') h (Runs.pure _ _)

theorem runs_cvm_prf (h : Runs (fun k => outside2 (Sm k u v)) fs false fs1) (hs : skip2 fs1 u v = false) (hp : Runs (fun k => Pf k u) fs1 true fs') : Runs (fun k => cvMain2 (Sm k) (Pf k) (Wc k) (Lz k) u v A) fs true fs' := by
  unfold cvMain2
  refine Runs.bind (a := false) (fs1 := fs1) h (Runs.bind (a := true) (fs1 := fs') (runs_rd ?_) (Runs.pure _ _))
  rw [hs]; exact hp

theorem runs_cvm_lz {r : Bool} {a1 b1 : Nat} {fs4 : State} (h : Runs (fun k => outside2 (Sm k u v)) fs false fs1) (hp : (skip2 fs1 u v = true ∧ fs2 = fs1) ∨ (skip2 fs1 u v = false ∧ Runs (fun k => Pf k u) fs1 false fs2))
    (h1 : Runs (fun k => Wc k u) fs2 a1 fs3) (h2 : Runs (fun k => Wc k v) fs3 b1 fs4) (h3 : Runs (fun k => Lz k a1 b1 A) fs4 r fs') : Runs (fun k => cvMain2 (Sm k) (Pf k) (Wc k) (Lz k) u v A) fs r fs' := by
  unfold cvMain2
  refine Runs.bind (a := false) (fs1 := fs1) h (Runs.bind (a := false) (fs1 := fs2) (runs_rd ?_) ?_)
  · rcases hp with ⟨e, rfl⟩ | ⟨e, q⟩
    · rw [e]; exact Runs.pure _ _
    · rw [e]; exact q
  · exact Runs.bind (a := a1) (fs1 := fs3) h1 (Runs.bind (a := b1) (fs1 := fs4) h2 h3)

variable {same2 : Nat × Nat → Nat → Nat → K Bool}

theorem runs_cv_eq : Runs (fun k => cvShell (Sm k) (Pf k) (Wc k) (Lz k) u u A) fs true fs := (Runs.pure true fs).eq fun k => by unfold cvShell; rw [ite_eq_left rfl]

theorem runs_cv_pos (hne : u ≠ v) (h : posHit2 (assoc2All u v fs.c.t.pos) A = true) : Runs (fun k => cvShell (Sm k) (Pf k) (Wc k) (Lz k) u v A) fs true fs := by
  unfold cvShell; simp only [if_neg hne]
  unfold getPos2; refine runs_rd ?_; rw [h]; exact Runs.pure _ _

theorem runs_cv_neg (hne : u ≠ v) (h : posHit2 (assoc2All u v fs.c.t.pos) A = false) (h' : negHit2 (assoc2All u v fs.c.t.neg) A = true) : Runs (fun k => cvShell (Sm k) (Pf k) (Wc k) (Lz k) u v A) fs false fs := by
  unfold cvShell; simp only [if_neg hne]
  unfold getPos2; refine runs_rd ?_; rw [h]; unfold getNeg2; refine runs_rd ?_; rw [h']; exact Runs.pure _ _

/-- The verdict is stored: a "no" only where the budget is not used up. -/
theorem runs_cv_main (hne : u ≠ v) (h : posHit2 (assoc2All u v fs.c.t.pos) A = false) (h' : negHit2 (assoc2All u v fs.c.t.neg) A = false) {r : Bool} (hm : Runs (fun k => cvMain2 (Sm k) (Pf k) (Wc k) (Lz k) u v A) fs r fs1)
    (hb : r = true ∨ fs1.c.t.burn ≠ some 0) :
    Runs (fun k => cvShell (Sm k) (Pf k) (Wc k) (Lz k) u v A) fs r (setT (setPr (!r) (((u, v), A) :: prL (!r) fs1.c.t)) fs1) := by
  unfold cvShell; simp only [if_neg hne]
  unfold getPos2; refine runs_rd ?_; rw [h]; unfold getNeg2; refine runs_rd ?_; rw [h']
  refine Runs.bind (a := r) (fs1 := fs1) hm (Runs.bind (a := ()) (fs1 := setT (setPr (!r) (((u, v), A) :: prL (!r) fs1.c.t)) fs1) ?_ (Runs.pure _ _))
  cases r with
  | true => exact ⟨0, _, fun _ _ _ => rfl⟩
  | false =>
    have : (A.isNone && !(assoc2All u v fs.c.t.neg).isEmpty) = false := by
      cases A with
      | none => exact h'
      | some _ => rfl
    have hb : fs1.c.t.burn ≠ some 0 := hb.resolve_left Bool.false_ne_true
    dsimp only
    refine Runs.bind (a := false) (fs1 := fs1) (decide_eq_false hb ▸ runs_spent fs1) ?_
    rw [this]; exact ⟨0, _, fun _ _ _ => rfl⟩

/-- A "no" of an attempt that has used up its budget. -/
theorem runs_cv_spent (hne : u ≠ v) (h : posHit2 (assoc2All u v fs.c.t.pos) A = false) (h' : negHit2 (assoc2All u v fs.c.t.neg) A = false) (hm : Runs (fun k => cvMain2 (Sm k) (Pf k) (Wc k) (Lz k) u v A) fs false fs1)
    (hb : fs1.c.t.burn = some 0) : Runs (fun k => cvShell (Sm k) (Pf k) (Wc k) (Lz k) u v A) fs false fs1 := by
  unfold cvShell; simp only [if_neg hne]
  unfold getPos2; refine runs_rd ?_; rw [h]; unfold getNeg2; refine runs_rd ?_; rw [h']
  refine Runs.bind (a := false) (fs1 := fs1) hm (Runs.bind (a := ()) (fs1 := fs1) ?_ (Runs.pure _ _))
  exact Runs.bind (a := true) (fs1 := fs1) (decide_eq_true hb ▸ runs_spent fs1) (Runs.pure _ _)
end

/-! ### The machine's side -/

theorem tagW_sp {nv nf nn : Nat} {r : VRec} (h : Rng nv nf nn r) : (tagW r = 1 ↔ r.kind = 1) ∧ (tagW r = 9 ↔ r.kind = 6) := by
  cases r with
  | lit k x =>
    have ht : (nw k).toNat = k := nw_toNat (by have := h.2.1; omega)
    have h1 := h.1; have h2 := h.2.1
    have ne : ∀ j : W, (j.toNat < 2 ∨ 5 < j.toNat) → nw k ≠ j := fun j hj q => by rw [← q, ht] at hj; omega
    exact ⟨⟨fun q => absurd q (ne 1 (.inl (by decide))), fun q => by simp only [VRec.kind] at q; omega⟩, ⟨fun q => absurd q (ne 9 (.inr (by decide))), fun q => by simp only [VRec.kind] at q; omega⟩⟩
  | none => exact h.elim
  | _ => simp only [tagW, VRec.kind]; decide

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State} {N : Nat} {Sx : Nat → NM.L2.Steps}
  {Sm : Nat × Nat → Nat → Nat → K Bool} {Pf : Nat × Nat → Nat → K Bool} {Lz Cm : Nat × Nat → Nat → Nat → Option Nat → K Bool}

/-- A test of two values that answers 0 or 1. -/
def BinAt (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (S : SPar) (T : RestSvc σ (lvlSvc hctx hD hX slot S).A)
    (f : MlS) (R : Nat × Nat → Nat → Nat → K Bool) (nn N : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (u v : Nat), s.clock < N → EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs → VOK fs u → VOK fs v →
    wp (Fd C Nm.prog f [I.V u, I.V v]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (fun r fs' _ => Runs (fun k => R k u v) fs r fs' ∧ x = bw r) s') X s

/-- A test of two values at a type that answers 0 or 1. -/
def TriAt (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (S : SPar) (T : RestSvc σ (lvlSvc hctx hD hX slot S).A)
    (f : MlS) (R : Nat × Nat → Nat → Nat → Option Nat → K Bool) (nn N : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (u v : Nat) (A : Option Nat), s.clock < N → EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs → VOK fs u → VOK fs v → (∀ t, A = some t → VOK fs t) →
    wp (Fd C Nm.prog f [I.V u, I.V v, tyA I A]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (fun r fs' _ => Runs (fun k => R k u v A) fs r fs' ∧ x = bw r) s') X s

/-- A test of two values that differ. -/
def BinNe (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (S : SPar) (T : RestSvc σ (lvlSvc hctx hD hX slot S).A)
    (f : MlS) (R : Nat × Nat → Nat → Nat → K Bool) (nn N : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (u v : Nat), s.clock < N → EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs → VOK fs u → VOK fs v → u ≠ v →
    wp (Fd C Nm.prog f [I.V u, I.V v]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (fun r fs' _ => Runs (fun k => R k u v) fs r fs' ∧ x = bw r) s') X s

/-- A test at a type, of two values that differ. -/
def TriNe (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (S : SPar) (T : RestSvc σ (lvlSvc hctx hD hX slot S).A)
    (f : MlS) (R : Nat × Nat → Nat → Nat → Option Nat → K Bool) (nn N : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (u v : Nat) (A : Option Nat), s.clock < N → EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs → VOK fs u → VOK fs v → (∀ t, A = some t → VOK fs t) → u ≠ v →
    wp (Fd C Nm.prog f [I.V u, I.V v, tyA I A]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (fun r fs' _ => Runs (fun k => R k u v A) fs r fs' ∧ x = bw r) s') X s

/-- `is_proof`. -/
def PrfB (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (S : SPar) (T : RestSvc σ (lvlSvc hctx hD hX slot S).A)
    (Pf : Nat × Nat → Nat → K Bool) (nn N : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (v : Nat), s.clock < N → EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs → VOK fs v →
    wp (Fd C Nm.prog (nm [105, 115, 95, 112, 114, 111, 111, 102]) [I.V v]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (fun r fs' _ => Runs (fun k => Pf k v) fs r fs' ∧ (x = 0 ↔ r = false)) s') X s

theorem tyA_ext {I I' : IdMap} {fs : State} (h : IdExt I I' fs) {A : Option Nat} (hA : ∀ t, A = some t → VOK fs t) : tyA I' A = tyA I A := by
  cases A with
  | none => rfl
  | some t => exact h.V t (hA t rfl).2

set_option maxHeartbeats 2000000 in
/-- **`cv_main`** is the model's `cvMain2`. -/
theorem cv_main_wp (hSm : BinNe hctx hD hX slot S T (nm [115, 97, 109, 101, 95, 99, 108, 111, 115, 117, 114, 101]) Sm nn N) (hPf : PrfB hctx hD hX slot S T Pf nn N) (hWc : WhAt (lvlSvc hctx hD hX slot S) T Sx nn N)
    (hLz : TriAt hctx hD hX slot S T (nm [99, 118, 95, 108, 97, 122, 121]) Lz nn N) (hL1 : ∀ fs v A, Runs (fun k => Lz k v v A) fs true fs) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs)
    {u v : Nat} {A : Option Nat} (hu : VOK fs u) (hv : VOK fs v) (hA : ∀ t, A = some t → VOK fs t) (hne : u ≠ v) :
    wp (Fd C Nm.prog (nm [99, 118, 95, 109, 97, 105, 110]) [I.V u, I.V v, tyA I A]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs
      (fun r fs' _ => Runs (fun k => cvMain2 (Sm k) (Pf k) (whnfCore2 (lvlOps slot) (Sx k.1) k.2 true) (Lz k) u v A) fs r fs' ∧ x = bw r) s') X s := by
  obtain ⟨ru, hru⟩ := NM.L2.get_of_lt hu.2
  obtain ⟨rv, hrv⟩ := NM.L2.get_of_lt hv.2
  obtain ⟨t1, g1⟩ := h.vtag hu.1 hru
  obtain ⟨t2, g2⟩ := h.vtag hv.1 hrv
  have n1 : tagW ru ≠ 10 := by obtain ⟨t, a, c⟩ := h.tagLt hu; rw [t1] at a; cases a; exact c
  have n2 : tagW rv ≠ 10 := by obtain ⟨t, a, c⟩ := h.tagLt hv; rw [t2] at a; cases a; exact c
  have hwc : ∀ w : W, Fd (σ := σ) C Nm.prog (nm [119, 104, 110, 102, 95, 99, 111, 114, 101]) [w] = Nm.l_whnf_core C w := fun w => by unfold Fd; rw [Nm.F_whnf_core hctx]; rfl
  unfold Fd; rw [Nm.F_cv_main hctx]
  show wp (Nm.l_cv_main C _ _ _) _ _ _
  dsimp only [Nm.l_cv_main, Nm.s_cv_main]
  refine wp_ev (a := tagW ru) (by exact t1) (wp_ev (a := tagW rv) (by exact t2) (wp_ite (fun _ => ?_) fun q => absurd (by rw [ite_eq_right n1, ite_eq_right n2]; decide) q))
  refine wp_ev (a := burnW fs.c.t.burn) (by exact h.cols.burn) (wp_retS (wp_seqI (fun vs s1 => ∃ fs1 I1 ty1, vs = [tagW rv, tagW ru, I.V u, I.V v, tyA I A] ∧ s1.clock ≤ N ∧ EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 ∧
    Runs (fun k => outside2 (Sm k u v)) fs false fs1) (wp_ite (fun q => ?_) fun q => wp_pure ⟨fs, I, ty, rfl, hN, .refl h, runs_outside_some fun e => q ((burnW_none h.cols.burnLt).mpr e)⟩) ?_))
  · have hb0 := (burnW_none h.cols.burnLt).mp q
    refine wp_callC (N := N) hN (fun hl => hSm ty b s.dec I fs u v hl h.dec hu hv hne) ?_
    rintro x s1 c1 ⟨r, fs1, I1, ty1, ⟨a1, rfl⟩, st1⟩
    cases r with
    | true => exact wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_pure ⟨true, fs1, I1, ty1, ⟨runs_cvm_same (runs_outside_none hb0 a1), rfl⟩, st1⟩
    | false => exact wp_ite (fun _ => wp_pure ⟨fs1, I1, ty1, rfl, c1, st1, runs_outside_none hb0 a1⟩) fun q => absurd rfl q
  rintro _ s1 ⟨fs1, I1, ty1, rfl, c1, st1, a1⟩
  have hu1 : VOK fs1 u := vokUp st1.le hu
  have hv1 : VOK fs1 v := vokUp st1.le hv
  obtain ⟨p1, p2⟩ := tagW_sp g1
  obtain ⟨p3, p4⟩ := tagW_sp g2
  have hsk : skip2 fs1 u v = ((decide (tagW ru = 1) || decide (tagW ru = 9)) && (decide (tagW rv = 1) || decide (tagW rv = 9))) := by
    unfold skip2; rw [NM.L2.rowD_of (st1.le.vals _ _ hru), NM.L2.rowD_of (st1.le.vals _ _ hrv)]; simp only [p1, p2, p3, p4]
  have orz : ∀ {P Q : Prop} [Decidable P] [Decidable Q], (((if P then (1 : W) else 0) ||| if Q then 1 else 0) = 0) ↔ (decide P || decide Q) = false := by
    intro P Q _ _; rw [bor_w]; cases (decide P || decide Q) <;> simp
  refine wp_popS (wp_seqM (fun vs s' => s1 = s' ∧ vs = [bw (skip2 fs1 u v), tagW rv, tagW ru, I.V u, I.V v, tyA I A]) ?_ ?_)
  · rw [hsk]
    refine wp_ite (fun q => wp_pure ⟨rfl, by have q : (decide (tagW ru = 1) || decide (tagW ru = 9)) = false := orz.mp q; rw [q]; rfl⟩) fun q => ?_
    have q : (decide (tagW ru = 1) || decide (tagW ru = 9)) = true := by rw [← Bool.not_eq_false]; exact fun c => q (orz.mpr c)
    rw [q]
    refine wp_ite (fun q => wp_pure ⟨rfl, by have q : (decide (tagW rv = 1) || decide (tagW rv = 9)) = false := orz.mp q; rw [q]; rfl⟩) fun q => wp_pure ⟨rfl, ?_⟩
    have q : (decide (tagW rv = 1) || decide (tagW rv = 9)) = true := by rw [← Bool.not_eq_false]; exact fun c => q (orz.mpr c)
    rw [q]; rfl
  rintro _ _ ⟨rfl, rfl⟩
  -- the reductions
  have rest : ∀ (s2 : St σ) (fs2 : State) (I2 : IdMap) (ty2 : Gh), s2.clock ≤ N → EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty2 s2 I2 fs2 →
      ((skip2 fs1 u v = true ∧ fs2 = fs1) ∨ (skip2 fs1 u v = false ∧ Runs (fun k => Pf k u) fs1 false fs2)) → ∀ sk : W,
      wp ((fun x : List W => (Fd C Nm.prog (nm [119, 104, 110, 102, 95, 99, 111, 114, 101]) [x.getD 3 0]).call (fun w => PM.popS List.tail ((Fd C Nm.prog (nm [119, 104, 110, 102, 95, 99, 111, 114, 101]) [x.getD 4 0]).call
        (fun w_1 => if w = w_1 then PM.pure (SR.retv 1) else PM.popS List.tail ((Fd C Nm.prog (nm [99, 118, 95, 108, 97, 122, 121]) [w, w_1, x.getD 5 0]).call (fun w => PM.pure (SR.retv w)) PM.throw)) PM.throw)) PM.throw)
          [sk, tagW rv, tagW ru, I.V u, I.V v, tyA I A]) (popQ List.tail (retQ fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs
      (fun r fs' _ => Runs (fun k => cvMain2 (Sm k) (Pf k) (whnfCore2 (lvlOps slot) (Sx k.1) k.2 true) (Lz k) u v A) fs r fs' ∧ x = bw r) s')) X s2 := by
    intro s2 fs2 I2 ty2 c2 st2 hp sk
    refine wp_callC (N := N) c2 (Q' := fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty2 b s2.mem s2.ffi I2 fs2 (fun r fs' I' => Runs (fun i => whnfCore2 (lvlOps slot) (Sx i.1) i.2 true u) fs2 r fs' ∧ VOK fs' r ∧ x = I'.V r) s') (fun hl => ?_) ?_
    · show wp (Fd C Nm.prog _ [I.V u]) _ _ _
      rw [hwc, ← st2.ext.V u hu.2]
      exact hWc ty2 b s2.dec I2 fs2 u hl st2.pre.dec (vokUp st2.le hu)
    rintro _ s3 c3 ⟨a1', fs3, I3, ty3, ⟨w1, w2, rfl⟩, st3⟩
    have st3 := st2.trans (st3 : EStep _ T nn ty2 b s2.mem s2.ffi I2 fs2 ty3 s3 I3 fs3)
    refine wp_popS (wp_callC (N := N) c3 (Q' := fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty3 b s3.mem s3.ffi I3 fs3 (fun r fs' I' => Runs (fun i => whnfCore2 (lvlOps slot) (Sx i.1) i.2 true v) fs3 r fs' ∧ VOK fs' r ∧ x = I'.V r) s') (fun hl => ?_) ?_)
    · show wp (Fd C Nm.prog _ [I.V v]) _ _ _
      rw [hwc, ← st3.ext.V v hv.2]
      exact hWc ty3 b s3.dec I3 fs3 v hl st3.pre.dec (vokUp st3.le hv)
    rintro _ s4 c4 ⟨b1', fs4, I4, ty4, ⟨w3, w4, rfl⟩, st4⟩
    have st4' : EStep _ T nn ty3 b s3.mem s3.ffi I3 fs3 ty4 s4 I4 fs4 := st4
    have st4 := st3.trans st4'
    have w5 : VOK fs4 a1' := vokUp st4'.le w2
    rw [← st4'.ext.V a1' w2.2]
    refine wp_ite (fun q => wp_pure ?_) fun q => wp_popS (wp_callC (N := N) c4 (Q' := fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty4 b s4.mem s4.ffi I4 fs4 (fun r fs' _ => Runs (fun k => Lz k a1' b1' A) fs4 r fs' ∧ x = bw r) s') (fun hl => ?_) ?_)
    · obtain rfl := st4.pre.V_inj w5 w4 q
      exact ⟨true, fs4, I4, ty4, ⟨runs_cvm_lz a1 hp w1 w3 (hL1 _ _ _), rfl⟩, st4⟩
    · show wp (Fd C Nm.prog _ [I4.V a1', I4.V b1', tyA I A]) _ _ _
      rw [← tyA_ext st4.ext hA]
      exact hLz ty4 b s4.dec I4 fs4 a1' b1' A hl st4.pre.dec w5 w4 fun t e => vokUp st4.le (hA t e)
    · rintro _ s5 c5 ⟨r, fs5, I5, ty5, ⟨w6, rfl⟩, st5⟩
      exact wp_pure ⟨r, fs5, I5, ty5, ⟨runs_cvm_lz a1 hp w1 w3 w6, rfl⟩, st4.trans st5⟩
  cases hs : skip2 fs1 u v with
  | true => exact wp_seqS (wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_pure (rest s1 fs1 I1 ty1 c1 st1 (.inl ⟨hs, rfl⟩) _))
  | false =>
    refine wp_seqS (wp_ite (fun _ => wp_callC (N := N) c1 (Q' := fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty1 b s1.mem s1.ffi I1 fs1 (fun r fs' _ => Runs (fun k => Pf k u) fs1 r fs' ∧ (x = 0 ↔ r = false)) s') (fun hl => ?_) ?_) fun q => absurd rfl q)
    · show wp (Fd C Nm.prog _ [I.V u]) _ _ _
      rw [← st1.ext.V u hu.2]
      exact hPf ty1 b s1.dec I1 fs1 u hl st1.pre.dec hu1
    rintro x s2 c2 ⟨r, fs2, I2, ty2, ⟨a2, a3⟩, st2⟩
    have st2 := st1.trans (st2 : EStep _ T nn ty1 b s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2)
    refine wp_ite (fun q => ?_) fun q => ?_
    · obtain rfl := a3.mp q
      exact wp_pure (rest s2 fs2 I2 ty2 c2 st2 (.inr ⟨hs, a2⟩) _)
    · have : r = true := by cases r with | true => rfl | false => exact absurd (a3.mpr rfl) q
      subst this
      exact wp_pure ⟨true, fs2, I2, ty2, ⟨runs_cvm_prf a1 hs a2, rfl⟩, st2⟩

set_option maxHeartbeats 2000000 in
/-- **`cv`** is the model's `cvShell`. -/
theorem cv_wp (hV : EnvN (lvlSvc hctx hD hX slot S)) (hT : PrIn C T) (hCm : TriNe hctx hD hX slot S T (nm [99, 118, 95, 109, 97, 105, 110]) (fun k u v A => cvMain2 (Sm k) (Pf k) (whnfCore2 (lvlOps slot) (Sx k.1) k.2 true) (Lz k) u v A) nn N)
    (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} {A : Option Nat} (hu : VOK fs u) (hv : VOK fs v) (hA : ∀ t, A = some t → VOK fs t) :
    wp (Fd C Nm.prog (nm [99, 118]) [I.V u, I.V v, tyA I A]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs
      (fun r fs' _ => Runs (fun k => cvShell (Sm k) (Pf k) (whnfCore2 (lvlOps slot) (Sx k.1) k.2 true) (Lz k) u v A) fs r fs' ∧ x = bw r) s') X s := by
  unfold Fd; rw [Nm.F_cv hctx]
  show wp (Nm.l_cv C _ _ _) _ _ _
  dsimp only [Nm.l_cv, Nm.s_cv]
  refine wp_ite (fun q => ?_) fun q => ?_
  · obtain rfl := h.V_inj hu hv q
    exact wp_pure ⟨true, fs, I, ty, ⟨runs_cv_eq, rfl⟩, .refl h⟩
  have hne : u ≠ v := fun e => q (by rw [e])
  have hR := hT.get h.tab
  refine wp_retS (wp_seqM (fun vs s' => s = s' ∧ vs = [pkW I u v, I.V u, I.V v, tyA I A]) ?_ ?_)
  · unfold pkW
    exact wp_ite (fun q => wp_pure ⟨rfl, by rw [ite_eq_left q]; rfl⟩) fun q => wp_pure ⟨rfl, by rw [ite_eq_right q]; rfl⟩
  rintro _ _ ⟨rfl, rfl⟩
  -- the pairs found equal
  refine wp_seqS (wp_callC (N := N) hN (Q' := fun r s' => (r = if hitL false (assoc2All u v (prL false fs.c.t)) A then 1 else 0) ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) (fun _ => pair_hit_wp (s := s.dec) (neg := false) h.dec hR hu hv hA) ?_)
  rintro x s1 c1 ⟨rfl, e1, e2⟩
  cases hp : hitL false (assoc2All u v (prL false fs.c.t)) A with
  | true => exact wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_pure ⟨true, fs, I, ty, ⟨runs_cv_pos hne hp, rfl⟩, (EStep.refl h).at e1 e2⟩
  | false =>
  have st1 := (EStep.refl h).at (s' := s1) e1 e2
  refine wp_ite (fun _ => wp_pure ?_) fun q => absurd rfl q
  -- the pairs found different
  refine wp_seqS (wp_callC (N := N) c1 (Q' := fun r s' => (r = if hitL true (assoc2All u v (prL true fs.c.t)) A then 1 else 0) ∧ s'.mem = s1.mem ∧ s'.ffi = s1.ffi) (fun _ => pair_hit_wp (s := s1.dec) (neg := true) st1.pre.dec (hT.get st1.pre.tab) hu hv hA) ?_)
  rintro x s2 c2 ⟨rfl, e3, e4⟩
  cases hq : hitL true (assoc2All u v (prL true fs.c.t)) A with
  | true => exact wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_pure ⟨false, fs, I, ty, ⟨runs_cv_neg hne hp hq, rfl⟩, (EStep.refl h).at (e3.trans e1) (e4.trans e2)⟩
  | false =>
  have st2 := (EStep.refl h).at (s' := s2) (e3.trans e1) (e4.trans e2)
  refine wp_ite (fun _ => wp_pure ?_) fun q => absurd rfl q
  -- the comparison
  refine wp_callC (N := N) c2 (fun hl => hCm ty b s2.dec I fs u v A hl st2.pre.dec hu hv hA hne) ?_
  rintro _ s3 c3 ⟨r, fs3, I3, ty3, ⟨a1, rfl⟩, st3⟩
  have st3 := st2.trans (st3 : EStep _ T nn ty b s2.mem s2.ffi I fs ty3 s3 I3 fs3)
  have hu3 := vokUp st3.le hu; have hv3 := vokUp st3.le hv
  have hA3 : ∀ t, A = some t → VOK fs3 t := fun t e => vokUp st3.le (hA t e)
  obtain ⟨t1, g1, g2⟩ := st3.pre.tagLt hu3
  obtain ⟨t2, g3, g4⟩ := st3.pre.tagLt hv3
  rw [st3.ext.V u hu.2] at g1; rw [st3.ext.V v hv.2] at g3
  have ek : pkW I3 u v = pkW I u v := by unfold pkW; rw [st3.ext.V u hu.2, st3.ext.V v hv.2]
  refine wp_ev (a := t1) (by exact g1) (wp_ite (fun q => absurd q g2) fun _ => wp_ev (a := t2) (by exact g3) (wp_ite (fun q => absurd q g4) fun _ => ?_))
  -- the verdict is stored
  have put : ∀ neg, neg = !r → (r = true ∨ fs3.c.t.burn ≠ some 0) → wp ((Nm.l_pair_store C (prT neg).d (if neg then 1 else 0) (pkW I u v) (tyA I A)).call (fun _ => PM.pure (SR.norm (bw r :: [pkW I u v, I.V u, I.V v, tyA I A]))) PM.throw)
      (normQ fun vs s' => vs = bw r :: [pkW I u v, I.V u, I.V v, tyA I A] ∧
        ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (fun r' fs' _ => Runs (fun k => cvShell (Sm k) (Pf k) (whnfCore2 (lvlOps slot) (Sx k.1) k.2 true) (Lz k) u v A) fs r' fs' ∧ bw r = bw r') s') X s3 := by
    rintro _ rfl hb
    have B := pr_put_wp (s := s3.dec) (neg := !r) (A := A) hV hT st3.pre.dec hu3 hv3 hA3
    rw [ek, tyA_ext st3.ext hA] at B
    refine wp_call (B.imp ?_ fun _ _ _ x => wp_throw x)
    intro _ s4 st4
    have st5 := st3.trans (st4 : EStep _ T nn ty3 b s3.mem s3.ffi I3 fs3 ty3 s4 I3 _)
    have run := runs_cv_main hne hp hq a1 hb
    exact wp_pure ⟨rfl, r, _, I3, ty3, ⟨run, rfl⟩, st5⟩
  refine wp_popS (wp_seqM _ (?_ : wp _ (normQ fun vs s' => vs = bw r :: [pkW I u v, I.V u, I.V v, tyA I A] ∧
        ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (fun r' fs' _ => Runs (fun k => cvShell (Sm k) (Pf k) (whnfCore2 (lvlOps slot) (Sx k.1) k.2 true) (Lz k) u v A) fs r' fs' ∧ bw r = bw r') s') X _) ?_)
  · cases r with
    | false =>
      refine wp_ite (fun _ => wp_ev (a := burnW fs3.c.t.burn) (by exact st3.pre.cols.burn) (wp_ite (fun q => wp_pure ⟨rfl, false, fs3, I3, ty3, ⟨runs_cv_spent hne hp hq a1 ((burnW_zero st3.pre.cols.burnLt).mp q), rfl⟩, st3⟩) fun q =>
        put true rfl (.inr fun e => q ((burnW_zero st3.pre.cols.burnLt).mpr e)))) fun q => absurd rfl q
    | true => exact wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => put false rfl (.inl rfl)
  · rintro _ s4 ⟨rfl, q⟩
    exact wp_pure q
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.cv_main_wp
#print axioms ConPanqueque.Lift.Stores.runs_cv_main
#print axioms ConPanqueque.Lift.Stores.cv_wp
