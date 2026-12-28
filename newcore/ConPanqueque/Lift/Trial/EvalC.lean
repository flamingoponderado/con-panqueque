import ConPanqueque.Lift.Trial.EvalWp

/-!
# Trial: the slow cases of `eval`

`Evals`: the model's evaluator with enough fuel.  **`eval_c_wp`**: `eval_c` on a node that is not an application and
not in the caches of the leaves.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName lo32_small pair)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames
open NM.L2 (VRec FRec FCell NEnt AtomOps Atoms lcPut lcGet cvPut evPut internV frLookup instOf linstM lsinstM)

variable {σ : Type}

/-- The model evaluates node `n` under frame `env` to `v`, with any fuel from some amount on. -/
def Evals (ops : AtomOps) (wr : Bool) (n env : Nat) (fs : NM.L2.State) (v : Nat) (fs' : NM.L2.State) : Prop :=
  ∃ K, ∀ k, K ≤ k → NM.L2.eval ops wr k n env fs = .ok (v, fs')

theorem Evals.step {ops : AtomOps} {wr : Bool} {n env : Nat} {fs : NM.L2.State} {v : Nat} {fs' : NM.L2.State} (K : Nat)
    (h : ∀ k, K ≤ k → NM.L2.eval ops wr (k + 1) n env fs = .ok (v, fs')) : Evals ops wr n env fs v fs' :=
  ⟨K + 1, fun k hk => by obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩; exact h k (by omega)⟩

/-- What the model says of an evaluation. -/
theorem Evals.facts {ops : AtomOps} (hops : ops.OK) {wr : Bool} {n env : Nat} {fs : NM.L2.State} {v : Nat} {fs' : NM.L2.State}
    {fr : FRec} (h : Evals ops wr n env fs v fs') (hwf : fs.WF) (hc : fs.COK) (hf : fs.frames[env]? = some fr) :
    fs.Le fs' ∧ fs'.WF ∧ fs'.COK ∧ 0 < v ∧ v < fs'.vals.size ∧
      NM.eval (NM.L2.absN fs.atoms fs.nodes n) (NM.L2.absF fs env) = some (NM.L2.absV fs' v) := by
  obtain ⟨K, h⟩ := h
  obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := NM.L2.eval_sim hops hwf hc hf (h K (Nat.le_refl _))
  exact ⟨a1, a2, a3, a4, a5, a6⟩

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} (L : LvlSvc σ C ops X) (cells : Array FCell)
  (nn : Nat) (ty : Gh)

/-- `f` is the model's evaluator on runs with less than `N` clock units. -/
def EvalAt (wr : Bool) (N : Nat) (f : W → W → PM σ W) : Prop :=
  ∀ (s : St σ) (I : IdMap) (fs : NM.L2.State) (b : W) (n env : Nat) (fr : FRec), s.clock < N → Pre L cells nn ty b s I fs →
    n < nn → fs.frames[env]? = some fr → wp (f (I.N n) (I.F env)) (fun x s' => Res L cells nn ty b s.mem s.ffi I fs
      (fun v fs' I' => Evals ops wr n env fs v fs' ∧ x = I'.V v) s') X s
end

/-- The two copies of the evaluator: `eval` … and `evalw` …, which notes origins. -/
noncomputable def lEval (C : Ctx) (wr : Bool) (a b : W) : PM σ W := match wr with | false => Nm.l_eval C a b | true => Nm.l_evalw C a b
noncomputable def lEvalC (C : Ctx) (wr : Bool) (a b : W) : PM σ W := match wr with | false => Nm.l_eval_c C a b | true => Nm.l_evalw_c C a b

/-- `eval_c` is called when the caches of the leaves have no entry. -/
structure Miss (ops : AtomOps) (fs : NM.L2.State) (n env : Nat) (e : NEnt) : Prop where
  app : ∀ a x h, e.row ≠ .app a x h
  c0 : ∀ c, e.row = .const c 0 → NM.assoc c fs.c.cval = none
  sort : ∀ l, e.row = .sort l → lcGet ops fs (instOf fs env e.lp) n = none
  const : ∀ c ls, e.row = .const c ls → ls ≠ 0 → lcGet ops fs (instOf fs env e.lp) n = none

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {cells : Array FCell}
  {nn : Nat} {ty : Gh} {b : W} {I : IdMap} {fs : NM.L2.State}

theorem Fd_eval (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) :
    Fd (σ := σ) C Nm.prog (nm [101, 118, 97, 108]) [a0, a1] = Nm.l_eval C a0 a1 := by
  unfold Fd; rw [Nm.F_eval h]; rfl
theorem Fd_eval_c (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) :
    Fd (σ := σ) C Nm.prog (nm [101, 118, 97, 108, 95, 99]) [a0, a1] = Nm.l_eval_c C a0 a1 := by
  unfold Fd; rw [Nm.F_eval_c h]; rfl

theorem Fd_evalw (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) :
    Fd (σ := σ) C Nm.prog (nm [101, 118, 97, 108, 119]) [a0, a1] = Nm.l_evalw C a0 a1 := by
  unfold Fd; rw [Nm.F_evalw h]; rfl
theorem Fd_evalw_c (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) :
    Fd (σ := σ) C Nm.prog (nm [101, 118, 97, 108, 119, 95, 99]) [a0, a1] = Nm.l_evalw_c C a0 a1 := by
  unfold Fd; rw [Nm.F_evalw_c h]; rfl

/-- The instance word of a leaf. -/
theorem Pre.instW {s : St σ} (h : Pre L cells nn ty b s I fs) {n env : Nat} {fr : FRec} {e : NEnt} (hn : fs.nodes[n]? = some e)
    (hf : fs.frames[env]? = some fr) : instOf fs env e.lp < 2 ^ 32 ∧ instOf fs env e.lp < fs.atoms.nin ∧
      (e.lp = true → instOf fs env e.lp = fr.inst) ∧ (e.lp = false → instOf fs env e.lp = 0) := by
  have h1 := (NM.L2.instOf_levels h.wf hn hf).1
  have h2 := (h.evm.inst hf).2.1
  refine ⟨?_, h1, fun e1 => ?_, fun e1 => ?_⟩
  · unfold instOf; rw [hf]; dsimp only; split <;> omega
  · unfold instOf; rw [hf, e1]; rfl
  · unfold instOf; rw [e1]; rfl

/-- **A variable, by the general lookup.** -/
theorem eval_c_bvar {s : St σ} (h : Pre L cells nn ty b s I fs) {wr : Bool} {n env i : Nat} {fr : FRec} {e : NEnt} (hf : fs.frames[env]? = some fr)
    (hn : fs.nodes[n]? = some e) (hr : e.row = .bvar i) :
    wp (lEvalC C wr (I.N n) (I.F env)) (fun x s' => Res L cells nn ty b s.mem s.ffi I fs
      (fun v fs' I' => Evals ops wr n env fs v fs' ∧ x = I'.V v) s') X s := by
  have hrow := (h.evm.nod.row n e hn).row
  rw [hr] at hrow
  obtain ⟨t1, t2, t3⟩ := hrow
  obtain ⟨S, F, hM⟩ := h.evm.mach
  cases wr
  all_goals
    dsimp only [lEvalC, Nm.l_eval_c, Nm.l_evalw_c, Nm.s_eval_c, Nm.s_evalw_c]
    refine wp_ev (a := 1) (by exact t1) (wp_ite (fun _ => ?_) fun q => (q (by trivial)).elim)
    refine wp_ev (a := nw i) (by exact t2) (wp_retS (wp_call ?_))
    refine (fr_lookup_wp (s := s.dec) hM h.evm.far hf (nw i)).imp ?_ fun _ _ _ x => wp_throw x
    rintro w ⟨m', c', f'⟩ ⟨rfl, rfl, rfl⟩
    rw [nw_toNat t3]
    have hlt := NM.L2.frLookup_lt h.wf hf i
    refine wp_ite (fun _ => wp_throw (h.evc.hX _ _)) fun hne => wp_pure ?_
    have h0 : frLookup fs env i ≠ 0 := fun q => hne (by rw [q]; exact hM.v0)
    refine ⟨SameF.refl _, _, fs, I, ⟨Evals.step 0 fun k _ => ?_, rfl⟩, IdExt.refl _ _, rfl, Grow.refl _, h.evm, EvO.refl _ _ _ _⟩
    rw [NM.L2.eval]; simp only [hn, hr, h0, ↓reduceIte]

/-- **A literal.** -/
theorem eval_c_lit {s : St σ} (h : Pre L cells nn ty b s I fs) {wr : Bool} {n env k x : Nat} {e : NEnt}
    (hn : fs.nodes[n]? = some e) (hr : e.row = .lit k x) :
    wp (lEvalC C wr (I.N n) (I.F env)) (fun x s' => Res L cells nn ty b s.mem s.ffi I fs
      (fun v fs' I' => Evals ops wr n env fs v fs' ∧ x = I'.V v) s') X s := by
  have hrow := (h.evm.nod.row n e hn).row
  rw [hr] at hrow
  obtain ⟨t1, k2, k5, t2, t3⟩ := hrow
  have hk : nw (k + 6) - 6 = nw k := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, nw_toNat (by omega), nw_toNat (by omega), show (6 : W).toNat = 6 from rfl]; omega
  have ht : (nw (k + 6)).toNat = k + 6 := nw_toNat (by omega)
  cases wr
  all_goals
    dsimp only [lEvalC, Nm.l_eval_c, Nm.l_evalw_c, Nm.s_eval_c, Nm.s_evalw_c]
    refine wp_ev (a := nw (k + 6)) (by exact t1) (wp_ite (fun q => ?_) fun _ => wp_retS ?_)
    · have := congrArg BitVec.toNat q; rw [ht, show (1 : W).toNat = 1 from rfl] at this; omega
    refine wp_seqI (fun vs s' => s = s' ∧ vs = [nw (k + 6), I.N n <<< (4 : Nat), I.N n, I.F env])
      (wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, rfl⟩) ?_
    · have q : (nw (k + 6)).toNat ≤ (3 : W).toNat := q
      rw [ht, show (3 : W).toNat = 3 from rfl] at q; omega
    rintro vs s' ⟨rfl, rfl⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    refine wp_seqI (fun _ _ => False) (wp_ite (fun _ => ?_) fun q => ?_) fun _ _ q => q.elim
    · refine wp_seqI (fun vs s' => s = s' ∧ vs = [nw (k + 6), I.N n <<< (4 : Nat), I.N n, I.F env])
        (wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, rfl⟩) ?_
      · have := congrArg BitVec.toNat q; rw [ht, show (12 : W).toNat = 12 from rfl] at this; omega
      rintro vs s' ⟨rfl, rfl⟩
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      rw [hk]
      refine wp_ev (a := nw x) (by exact t2) (wp_call ?_)
      have key := h.evm.intern (s := s.dec) h.evc h.top (r := .lit k x) (vd := 0) ⟨k2, k5, t3⟩ rfl
        ⟨fun q => ?_, fun q => ?_, fun q => ?_, fun _ _ => rfl⟩
      · refine key.imp (fun y s' hy => wp_pure (hy.imp ?_)) fun _ _ _ x => wp_throw x
        rintro v fs' I' ⟨a1, a2, -⟩
        refine ⟨Evals.step 0 fun k _ => ?_, a2⟩
        rw [NM.L2.eval]; simp only [hn, hr]; exact a1
      all_goals
        have hkk : (nw k).toNat = k := nw_toNat (by omega)
        first
        | (have := congrArg BitVec.toNat q; rw [hkk, show (7 : W).toNat = 7 from rfl] at this; omega)
        | (have := congrArg BitVec.toNat q; rw [hkk, show (12 : W).toNat = 12 from rfl] at this; omega)
        | (have q : (8 : W).toNat ≤ (nw k).toNat := q; rw [hkk, show (8 : W).toNat = 8 from rfl] at q; omega)
    · exact absurd (show (8 : W).toNat ≤ (nw (k + 6)).toNat by rw [ht, show (8 : W).toNat = 8 from rfl]; omega) q

/-- **A binder or a `let`**: a closure over the node's own frame. -/
theorem eval_c_clo {s : St σ} (h : Pre L cells nn ty b s I fs) {wr : Bool} {n env : Nat} {fr : FRec} {e : NEnt} {t tg : W}
    (hf : fs.frames[env]? = some fr) (hn : fs.nodes[n]? = some e) (g : Nat → Nat → VRec)
    (ht : ld8 C s.mem (I.N n <<< (4 : Nat) + 12) = some t)
    (hc : (t = 5 ∧ g = .lam ∧ tg = 8 ∧ ∃ a c, e.row = .lam a c) ∨ (t = 6 ∧ g = .pi ∧ tg = 9 ∧ ∃ a c, e.row = .pi a c) ∨
      (t = 7 ∧ g = .thunk ∧ tg = 13 ∧ ∃ a c d, e.row = .letE a c d)) :
    wp (lEvalC C wr (I.N n) (I.F env)) (fun x s' => Res L cells nn ty b s.mem s.ffi I fs
      (fun v fs' I' => Evals ops wr n env fs v fs' ∧ x = I'.V v) s') X s := by
  have hl : n < nn := h.evm.nod.sz ▸ (Array.getElem?_eq_some_iff.mp hn).1
  have ht5 : t = 5 ∨ t = 6 ∨ t = 7 := by rcases hc with ⟨q, -⟩ | ⟨q, -⟩ | ⟨q, -⟩ <;> simp [q]
  cases wr
  all_goals
    dsimp only [lEvalC, Nm.l_eval_c, Nm.l_evalw_c, Nm.s_eval_c, Nm.s_evalw_c]
    refine wp_ev (a := t) (by exact ht) (wp_ite (fun q => ?_) fun _ => wp_retS ?_)
    · subst q; rcases ht5 with q | q | q <;> exact absurd q (by decide)
    refine wp_seqI (fun vs s' => s = s' ∧ vs = [t, I.N n <<< (4 : Nat), I.N n, I.F env])
      (wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, rfl⟩) ?_
    · rcases ht5 with rfl | rfl | rfl <;> exact absurd q (by decide)
    rintro vs s' ⟨rfl, rfl⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    refine wp_seqI (fun vs s' => s = s' ∧ vs = [t, I.N n <<< (4 : Nat), I.N n, I.F env])
      (wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, rfl⟩) ?_
    · rcases ht5 with rfl | rfl | rfl <;> exact absurd q (by decide)
    rintro vs s' ⟨rfl, rfl⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    refine wp_call ((h.evm.frFor (s := s.dec) h.evc h.top hf hn).imp ?_ fun _ _ _ x => wp_throw x)
    rintro w s1 ⟨b1, f, fs1, I1, ⟨b2, rfl, b3⟩, b4, b5, b6, b7, b8⟩
    have hev : ∀ (wr : Bool) v fs', internV (g n f) fs1 = .ok (v, fs') → Evals ops wr n env fs v fs' := fun wr v fs' q => by
      refine Evals.step 0 fun k _ => ?_
      rw [NM.L2.eval]
      rcases hc with ⟨-, rfl, -, a, c, hr⟩ | ⟨-, rfl, -, a, c, hr⟩ | ⟨-, rfl, -, a, c, d, hr⟩ <;>
      · simp only [hn, hr]
        exact NM.L2.ebind_ok.mpr ⟨_, b2, q⟩
    obtain ⟨fr1, hf1⟩ : ∃ fr1, fs1.frames[f]? = some fr1 := ⟨_, Array.getElem?_eq_getElem b3⟩
    obtain ⟨vd, hvd⟩ := (b7.inst hf1).2.2
    have key : ∀ (tg' : W) (wr : Bool), tg' = tg → wp (PM.call (Nm.l_intern C tg' (I.N n) (I1.F f) 0) (fun w => PM.pure (SR.retv w)) PM.throw)
        (popQ List.tail (retQ fun x s' => Res L cells nn ty b s.mem s.ffi I fs
          (fun v fs' I' => Evals ops wr n env fs v fs' ∧ x = I'.V v) s')) X s1 := by
      rintro tg' wr rfl
      refine wp_call ((b7.intern (s := s1.dec) (h.evc.ext b4) h.top (r := g n f) (tag := tg') (a := I.N n) (c := I1.F f) (k := 0) (vd := vd)
        ?_ ?_ ?_ (fun l ty q => by rcases hc with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> exact nomatch q)).imp
        (fun y s' hy => wp_pure (Res.after (s1 := s1.dec) b1 b4 b5 b6 b8 (hy.imp ?_))) fun _ _ _ x => wp_throw x)
      · rcases hc with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> exact ⟨hl, b3⟩
      · rcases hc with ⟨-, rfl, rfl, -⟩ | ⟨-, rfl, rfl, -⟩ | ⟨-, rfl, rfl, -⟩ <;> simp only [toKey, b4.N]
      · refine ⟨fun q => ?_, fun q => ?_, fun _ _ => hvd, fun _ q => ?_⟩ <;>
          rcases hc with ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩ <;> exact absurd q (by decide)
      · rintro v fs' I' ⟨a1, a2, -⟩
        exact ⟨hev wr v fs' a1, a2⟩
    refine wp_ite (fun q => wp_popS (key 8 _ ?_)) fun q5 => wp_ite (fun q => wp_popS (key 9 _ ?_)) fun q6 => wp_popS (key 13 _ ?_)
    · rcases hc with ⟨q', -, rfl, -⟩ | ⟨q', -, -⟩ | ⟨q', -, -⟩
      · rfl
      all_goals exact absurd (q'.symm.trans q) (by decide)
    · rcases hc with ⟨q', -, -⟩ | ⟨q', -, rfl, -⟩ | ⟨q', -, -⟩
      · exact absurd (q'.symm.trans q) (by decide)
      · rfl
      · exact absurd (q'.symm.trans q) (by decide)
    · rcases hc with ⟨q', -, -⟩ | ⟨q', -, -⟩ | ⟨-, -, rfl, -⟩
      · exact absurd q' q5
      · exact absurd q' q6
      · rfl

/-- **A projection.** -/
theorem eval_c_proj (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) {s : St σ} (h : Pre L cells nn ty b s I fs) {wr : Bool} {n env sn i e' : Nat} {fr : FRec} {e : NEnt}
    {N : Nat} (hN : s.clock ≤ N) (hE : EvalAt L cells nn ty wr N (lEval C wr))
    (hf : fs.frames[env]? = some fr) (hn : fs.nodes[n]? = some e) (hr : e.row = .proj sn i e') :
    wp (lEvalC C wr (I.N n) (I.F env)) (fun x s' => Res L cells nn ty b s.mem s.ffi I fs
      (fun v fs' I' => Evals ops wr n env fs v fs' ∧ x = I'.V v) s') X s := by
  have hrow := (h.evm.nod.row n e hn).row
  rw [hr] at hrow
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hrow
  cases wr
  all_goals
    dsimp only [lEvalC, Nm.l_eval_c, Nm.l_evalw_c, Nm.s_eval_c, Nm.s_evalw_c]
    refine wp_ev (a := 12) (by exact t1) (wp_ite (fun q => absurd q (by decide)) fun _ => wp_retS ?_)
    refine wp_seqI (fun vs s' => s = s' ∧ vs = [12, I.N n <<< (4 : Nat), I.N n, I.F env])
      (wp_ite (fun q => absurd q (by decide)) fun _ => wp_pure ⟨rfl, rfl⟩) ?_
    rintro vs s' ⟨rfl, rfl⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    refine wp_seqI (fun _ _ => False) (wp_ite (fun _ => ?_) fun q => absurd (by decide) q) fun _ _ q => q.elim
    refine wp_seqI (fun _ _ => False) (wp_ite (fun _ => ?_) fun q => (q (by trivial)).elim) fun _ _ q => q.elim
    refine wp_ev (a := I.N e') (by exact t3) ?_
    first | rw [Fd_eval hctx] | rw [Fd_evalw hctx]
    refine wp_callC hN (fun hlt => hE s.dec I fs b e' env fr hlt ⟨h.evm, h.evc, h.top, h.wf, h.cok⟩ t7 hf) ?_
    rintro w s1 - ⟨b1, v, fs1, I1, ⟨b2, rfl⟩, b4, b5, b6, b7, b8⟩
    obtain ⟨c1, c2, c3, c4, c5, -⟩ := b2.facts hops h.wf h.cok hf
    have hrow1 := (b7.nod.row n e (b5 ▸ hn)).row
    rw [hr] at hrow1
    obtain ⟨-, u2, -, u4, -⟩ := hrow1
    rw [b4.N] at u2 u4
    refine wp_ev (a := nw sn) (by exact u2) (wp_ev (a := nw i) (by exact u4) (wp_popS (wp_call ?_)))
    obtain ⟨S1, F1, hM1⟩ := b7.mach
    obtain ⟨vd, hvd⟩ := (hM1.vrow c4 c5).2
    refine (b7.intern (s := s1.dec) (h.evc.ext b4) h.top (r := .proj sn i v) (tag := 12) (a := nw sn) (c := I1.V v) (k := nw i) (vd := vd)
      ⟨t5, t6, c4, c5⟩ rfl ⟨fun q => absurd q (by decide), fun _ => hvd, fun _ q => absurd rfl q, fun _ q => absurd (by decide) q⟩).imp
      (fun y s' hy => wp_pure (Res.after (s1 := s1.dec) b1 b4 b5 b6 b8 (hy.imp ?_))) fun _ _ _ x => wp_throw x
    rintro v' fs' I' ⟨a1, a2, -⟩
    obtain ⟨K, hK⟩ := b2
    refine ⟨Evals.step K fun k hk => ?_, a2⟩
    rw [NM.L2.eval]
    simp only [hn, hr]
    exact NM.L2.ebind_ok.mpr ⟨_, hK k hk, a1⟩

/-- The end of a leaf-cache miss: the value goes to the cache. -/
theorem lcWrite_res {m : W → W} {φ : HolFfiState σ} {s1 : St σ} (hC : EvC L I nn) (hb : TopOK b)
    {P : Nat → NM.L2.State → IdMap → Prop} {i n : Nat} {x : W} (hi : i < 2 ^ 32) (hn : n < nn)
    (h : Res L cells nn ty b m φ I fs (fun v fs' I' => (P v fs' I' ∧ x = I'.V v) ∧ v < fs'.vals.size) s1) {key : W} (hkey : key = lcK i (I.N n)) :
    wp (PM.upd (fun m => st64 C m (148176371712 + (key * 11400714819323198485) >>> BitVec.toNat (64 - 13 : W) <<< (4 : Nat)) key)
      (PM.upd (fun m => st32 C m (148176371712 + (key * 11400714819323198485) >>> BitVec.toNat (64 - 13 : W) <<< (4 : Nat) + 8) x)
        (PM.pure (SR.retv x)))) (retQ fun x s' => Res L cells nn ty b m φ I fs
          (fun v fs' I' => ∃ fs1, P v fs1 I' ∧ fs' = lcPut ops i n v fs1 ∧ x = I'.V v) s') X s1 := by
  obtain ⟨b1, v, fs', I', ⟨⟨a1, rfl⟩, a2⟩, b4, b5, b6, b7, b8⟩ := h
  subst hkey
  rw [LCE_eq]
  obtain ⟨m1, m2, g1, g2, g3, g4⟩ := b7.lcWrite (hC.ext b4) hb hi hn a2
  rw [b4.N] at g1 g2
  exact wp_upd g1 (wp_upd g2 (wp_pure ⟨b1, v, _, I', ⟨fs', a1, rfl, rfl⟩, b4, b5, b6.trans (Grow.of_eq rfl rfl), g3, b8.trans g4⟩))

theorem lt_of_get? {α : Type} {xs : Array α} {i : Nat} {x : α} (h : xs[i]? = some x) : i < xs.size :=
  (Array.getElem?_eq_some_iff.mp h).1

/-- **A sort** not in the leaf cache. -/
theorem eval_c_sort {s : St σ} (h : Pre L cells nn ty b s I fs) {wr : Bool} {n env l : Nat} {fr : FRec} {e : NEnt}
    (hf : fs.frames[env]? = some fr) (hn : fs.nodes[n]? = some e) (hr : e.row = .sort l)
    (hm : lcGet ops fs (instOf fs env e.lp) n = none) :
    wp (lEvalC C wr (I.N n) (I.F env)) (fun x s' => Res L cells nn ty b s.mem s.ffi I fs
      (fun v fs' I' => Evals ops wr n env fs v fs' ∧ x = I'.V v) s') X s := by
  have hl : n < nn := h.evm.nod.sz ▸ lt_of_get? hn
  have hnr := h.evm.nod.row n e hn
  have hrow := hnr.row
  rw [hr] at hrow
  obtain ⟨t1, t2, t3, w4, t4⟩ := hrow
  obtain ⟨fl, hfl, hfl'⟩ := hnr.lp
  obtain ⟨i1, i2, i3, i4⟩ := h.instW hn hf
  have hat : l < fs.atoms.nl := by have := h.wf.nodes.atoms n e hn; rw [hr] at this; exact this
  cases wr
  all_goals
    dsimp only [lEvalC, Nm.l_eval_c, Nm.l_evalw_c, Nm.s_eval_c, Nm.s_evalw_c]
    refine wp_ev (a := 2) (by exact t1) (wp_ite (fun q => absurd q (by decide)) fun _ => wp_retS ?_)
    refine wp_seqI (fun _ _ => False) (wp_ite (fun _ => ?_) fun q => absurd (by decide) q) fun _ _ q => q.elim
    refine wp_ev (a := nw l) (by exact t2) (wp_ev (a := w4) (by exact t4) (wp_popS ?_))
    refine wp_seqI (fun vs s' => s = s' ∧ vs = [w4, nw l, 2, I.N n <<< (4 : Nat), I.N n, I.F env])
      (wp_ite (fun q => absurd q (by decide)) fun _ => wp_pure ⟨rfl, rfl⟩) ?_
    rintro vs s' ⟨rfl, rfl⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    refine wp_ev (a := fl) (by exact hfl) (wp_popS ?_)
    refine wp_seqI (fun vs s' => s = s' ∧ vs = [nw (instOf fs env e.lp), w4, nw l, 2, I.N n <<< (4 : Nat), I.N n, I.F env])
      (wp_ite (fun q => wp_pure ⟨rfl, ?_⟩) fun q => wp_ev (a := nw fr.inst) (by exact (h.evm.inst hf).1) (wp_pure ⟨rfl, ?_⟩)) ?_
    · cases hlp : e.lp with
      | true => rw [hfl', hlp] at q; exact absurd q (by decide)
      | false => rw [hlp] at i4; rw [i4 rfl]; rfl
    · cases hlp : e.lp with
      | true => rw [hlp] at i3; rw [i3 rfl]
      | false => rw [hfl', hlp] at q; exact absurd rfl q
    rintro vs s' ⟨rfl, rfl⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    refine wp_popS (wp_seqS (wp_ite (fun _ => ?_) fun q => (q (by trivial)).elim))
    refine wp_call ((L.linst s.dec fs.atoms l _ b h.evm.lvl hat i2 h.evm.hint h.top h.evm.ss).imp ?_ fun _ _ _ x => wp_throw x)
    rintro x s1 ⟨a0, l', a', a1, rfl, a2, a3, a4, a5, a6⟩
    obtain ⟨g1, g2⟩ := h.evm.lvlStep a0 a3 a4 a5 a6
    refine wp_popS (wp_call ((g1.intern (s := s1.dec) h.evc h.top (r := .sort l') (tag := 1) (a := nw l') (c := 0) (k := 0) (vd := 0) a2 rfl
      ⟨fun q => absurd q (by decide), fun q => absurd q (by decide), fun q => absurd q (by decide), fun _ _ => rfl⟩).imp ?_
      fun _ _ _ x => wp_throw x))
    rintro y s2 hy
    have hy : Res L cells nn ty b s1.mem s1.ffi I { fs with atoms := a' } _ s2 := hy
    have hz := Res.after (s1 := s1) (fs := fs) (I := I) (fs1 := { fs with atoms := a' }) a0 (IdExt.refl _ _) rfl (Grow.of_eq rfl rfl) g2 hy
    refine wp_pure (show wp _ _ _ _ from ?_)
    refine (lcWrite_res (i := instOf fs env e.lp) (n := n) (x := y) (P := fun v fs' _ => internV (.sort l') { fs with atoms := a' } = .ok (v, fs'))
      h.evc h.top i1 hl (hz.imp fun v fs' I' q => ⟨⟨q.1, q.2.1⟩, lt_of_get? q.2.2⟩) rfl).imp ?_ fun _ _ _ x => x
    intro r s3 hr3
    cases r with
    | retv z =>
      refine Res.imp hr3 ?_
      rintro v fs' I' ⟨fs1, q1, rfl, q2⟩
      refine ⟨Evals.step 0 fun k _ => ?_, q2⟩
      rw [NM.L2.eval]
      simp only [hn, hr, hm]
      refine NM.L2.ebind_ok.mpr ⟨(l', { fs with atoms := a' }), ?_, ?_⟩
      · unfold linstM; rw [a1]
      · exact NM.L2.ebind_ok.mpr ⟨(v, fs1), q1, rfl⟩
    | _ => exact hr3.elim

/-- **A constant with levels** not in the leaf cache. -/
theorem eval_c_constL {s : St σ} (h : Pre L cells nn ty b s I fs) {wr : Bool} {n env c ls : Nat} {fr : FRec} {e : NEnt}
    (hf : fs.frames[env]? = some fr) (hn : fs.nodes[n]? = some e) (hr : e.row = .const c ls) (h0 : ls ≠ 0)
    (hm : lcGet ops fs (instOf fs env e.lp) n = none) :
    wp (lEvalC C wr (I.N n) (I.F env)) (fun x s' => Res L cells nn ty b s.mem s.ffi I fs
      (fun v fs' I' => Evals ops wr n env fs v fs' ∧ x = I'.V v) s') X s := by
  have hl : n < nn := h.evm.nod.sz ▸ lt_of_get? hn
  have hnr := h.evm.nod.row n e hn
  have hrow := hnr.row
  rw [hr] at hrow
  obtain ⟨t1, t2, t3, t4, t5⟩ := hrow
  obtain ⟨fl, hfl, hfl'⟩ := hnr.lp
  obtain ⟨i1, i2, i3, i4⟩ := h.instW hn hf
  have hat : ls < fs.atoms.nls := by have := h.wf.nodes.atoms n e hn; rw [hr] at this; exact this
  cases wr
  all_goals
    dsimp only [lEvalC, Nm.l_eval_c, Nm.l_evalw_c, Nm.s_eval_c, Nm.s_evalw_c]
    refine wp_ev (a := 3) (by exact t1) (wp_ite (fun q => absurd q (by decide)) fun _ => wp_retS ?_)
    refine wp_seqI (fun _ _ => False) (wp_ite (fun _ => ?_) fun q => absurd (by decide) q) fun _ _ q => q.elim
    refine wp_ev (a := nw c) (by exact t2) (wp_ev (a := nw ls) (by exact t3) (wp_popS ?_))
    refine wp_seqI (fun vs s' => s = s' ∧ vs = [nw ls, nw c, 3, I.N n <<< (4 : Nat), I.N n, I.F env])
      (wp_ite (fun _ => wp_ite (fun q => absurd (nw_inj t5 (by decide) q) h0) fun _ => wp_pure ⟨rfl, rfl⟩) fun q => (q (by trivial)).elim) ?_
    rintro vs s' ⟨rfl, rfl⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    refine wp_ev (a := fl) (by exact hfl) (wp_popS ?_)
    refine wp_seqI (fun vs s' => s = s' ∧ vs = [nw (instOf fs env e.lp), nw ls, nw c, 3, I.N n <<< (4 : Nat), I.N n, I.F env])
      (wp_ite (fun q => wp_pure ⟨rfl, ?_⟩) fun q => wp_ev (a := nw fr.inst) (by exact (h.evm.inst hf).1) (wp_pure ⟨rfl, ?_⟩)) ?_
    · cases hlp : e.lp with
      | true => rw [hfl', hlp] at q; exact absurd q (by decide)
      | false => rw [hlp] at i4; rw [i4 rfl]; rfl
    · cases hlp : e.lp with
      | true => rw [hlp] at i3; rw [i3 rfl]
      | false => rw [hfl', hlp] at q; exact absurd rfl q
    rintro vs s' ⟨rfl, rfl⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    refine wp_popS (wp_seqS (wp_ite (fun q => absurd q (by decide)) fun _ => ?_))
    refine wp_call ((L.lsinst s.dec fs.atoms ls _ b h.evm.lvl hat i2 h.evm.hint h.top h.evm.ss).imp ?_ fun _ _ _ x => wp_throw x)
    rintro x s1 ⟨a0, l', a', a1, rfl, a2, a3, a4, a5, a6⟩
    obtain ⟨g1, g2⟩ := h.evm.lvlStep a0 a3 a4 a5 a6
    refine wp_popS (wp_call ((g1.intern (s := s1.dec) h.evc h.top (r := .const c l') (tag := 6) (a := nw c) (c := nw l') (k := 0) (vd := 0) ⟨t4, a2⟩ rfl
      ⟨fun q => absurd q (by decide), fun q => absurd q (by decide), fun q => absurd q (by decide), fun _ _ => rfl⟩).imp ?_
      fun _ _ _ x => wp_throw x))
    rintro y s2 hy
    have hy : Res L cells nn ty b s1.mem s1.ffi I { fs with atoms := a' } _ s2 := hy
    have hz := Res.after (s1 := s1) (fs := fs) (I := I) (fs1 := { fs with atoms := a' }) a0 (IdExt.refl _ _) rfl (Grow.of_eq rfl rfl) g2 hy
    refine wp_pure (show wp _ _ _ _ from ?_)
    refine (lcWrite_res (i := instOf fs env e.lp) (n := n) (x := y) (P := fun v fs' _ => internV (.const c l') { fs with atoms := a' } = .ok (v, fs'))
      h.evc h.top i1 hl (hz.imp fun v fs' I' q => ⟨⟨q.1, q.2.1⟩, lt_of_get? q.2.2⟩) rfl).imp ?_ fun _ _ _ x => x
    intro r s3 hr3
    cases r with
    | retv z =>
      refine Res.imp hr3 ?_
      rintro v fs' I' ⟨fs1, q1, rfl, q2⟩
      refine ⟨Evals.step 0 fun k _ => ?_, q2⟩
      rw [NM.L2.eval]
      simp only [hn, hr, hm, h0, ↓reduceIte]
      refine NM.L2.ebind_ok.mpr ⟨(l', { fs with atoms := a' }), ?_, ?_⟩
      · unfold lsinstM; rw [a1]
      · exact NM.L2.ebind_ok.mpr ⟨(v, fs1), q1, rfl⟩
    | _ => exact hr3.elim

/-- **A constant without levels** whose value is not known in this region. -/
theorem eval_c_const0 {s : St σ} (h : Pre L cells nn ty b s I fs) {wr : Bool} {n env c : Nat} {e : NEnt}
    (hn : fs.nodes[n]? = some e) (hr : e.row = .const c 0) (hm : NM.assoc c fs.c.cval = none) :
    wp (lEvalC C wr (I.N n) (I.F env)) (fun x s' => Res L cells nn ty b s.mem s.ffi I fs
      (fun v fs' I' => Evals ops wr n env fs v fs' ∧ x = I'.V v) s') X s := by
  have hrow := (h.evm.nod.row n e hn).row
  rw [hr] at hrow
  obtain ⟨t1, t2, t3, t4, t5⟩ := hrow
  cases wr
  all_goals
    dsimp only [lEvalC, Nm.l_eval_c, Nm.l_evalw_c, Nm.s_eval_c, Nm.s_evalw_c]
    refine wp_ev (a := 3) (by exact t1) (wp_ite (fun q => absurd q (by decide)) fun _ => wp_retS ?_)
    refine wp_seqI (fun _ _ => False) (wp_ite (fun _ => ?_) fun q => absurd (by decide) q) fun _ _ q => q.elim
    refine wp_ev (a := nw c) (by exact t2) (wp_ev (a := nw 0) (by exact t3) (wp_popS ?_))
    refine wp_seqI (fun _ _ => False) (wp_ite (fun _ => wp_ite (fun _ => ?_) fun q => (q (by trivial)).elim) fun q => (q (by trivial)).elim) fun _ _ q => q.elim
    refine wp_call ((h.evm.intern (s := s.dec) h.evc h.top (r := .const c 0) (tag := 6) (a := nw c) (c := 0) (k := 0) (vd := 0) ⟨t4, by decide⟩ rfl
      ⟨fun q => absurd q (by decide), fun q => absurd q (by decide), fun q => absurd q (by decide), fun _ _ => rfl⟩).imp ?_
      fun _ _ _ x => wp_throw x)
    rintro y s1 ⟨b1, v, fs1, I1, ⟨a1, rfl, a2⟩, b4, b5, b6, b7, b8⟩
    obtain ⟨g, m1, g1, g2, g3, g4⟩ := b7.kvWrite (h.evc.ext b4) h.top t4 (lt_of_get? a2)
    refine wp_ev (a := g) (by exact g1) (wp_upd (m := m1) (by exact g2) (wp_pure ⟨b1, v, cvPut c v fs1, I1, ⟨Evals.step 0 fun k _ => ?_, rfl⟩, b4, b5,
      b6.trans (Grow.of_eq rfl rfl), g3, b8.trans g4⟩))
    rw [NM.L2.eval]
    simp only [hn, hr, hm, ↓reduceIte]
    exact NM.L2.ebind_ok.mpr ⟨(v, fs1), a1, rfl⟩

/-- **`eval_c`** on what `eval` leaves to it. -/
theorem eval_c_wp (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) {s : St σ} (h : Pre L cells nn ty b s I fs) {wr : Bool} {n env : Nat} {fr : FRec} {e : NEnt}
    {N : Nat} (hN : s.clock ≤ N) (hE : EvalAt L cells nn ty wr N (lEval C wr))
    (hf : fs.frames[env]? = some fr) (hn : fs.nodes[n]? = some e) (hm : Miss ops fs n env e) :
    wp (lEvalC C wr (I.N n) (I.F env)) (fun x s' => Res L cells nn ty b s.mem s.ffi I fs
      (fun v fs' I' => Evals ops wr n env fs v fs' ∧ x = I'.V v) s') X s := by
  have hrow := (h.evm.nod.row n e hn).row
  cases hr : e.row with
  | bvar i => exact eval_c_bvar h hf hn hr
  | sort l => exact eval_c_sort h hf hn hr (hm.sort l hr)
  | const c ls =>
    by_cases h0 : ls = 0
    · subst h0; exact eval_c_const0 h hn hr (hm.c0 c hr)
    · exact eval_c_constL h hf hn hr h0 (hm.const c ls hr h0)
  | app a x hd => exact absurd hr (hm.app a x hd)
  | lit k x => exact eval_c_lit h hn hr
  | proj sn i e' => exact eval_c_proj hctx hops h hN hE hf hn hr
  | lam a c => rw [hr] at hrow; exact eval_c_clo h hf hn .lam hrow.1 (.inl ⟨rfl, rfl, rfl, a, c, hr⟩)
  | pi a c => rw [hr] at hrow; exact eval_c_clo h hf hn .pi hrow.1 (.inr (.inl ⟨rfl, rfl, rfl, a, c, hr⟩))
  | letE a c d => rw [hr] at hrow; exact eval_c_clo h hf hn .thunk hrow.1 (.inr (.inr ⟨rfl, rfl, rfl, a, c, d, hr⟩))

end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.eval_c_wp
