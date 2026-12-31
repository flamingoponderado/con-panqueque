import ConPanqueque.Lift.Trial.EvalSpine

/-!
# Trial: `force_app`

**`wp_evArgs`**: the loop that evaluates the arguments on the scratch stack in place.  **`force_app_wp`**: `force_app` on
an application with a strict head is the model's `evalSp` and `mkApp2`.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName lo32_small pair slot4 slot4_toNat slot4_succ)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames
open NM.L2 (VRec FRec FCell NEnt AtomOps Atoms absN absF absV mkApp2)

variable {σ : Type}

/-- A word whose two halves are kept is kept. -/
theorem Keep.word {C : Ctx} {b a : W} {m m' : W → W} (h : Keep C b m m') (h8 : a.toNat % 8 = 0) (h1 : SSBn ≤ a.toNat)
    (h2 : a.toNat + 8 ≤ b.toNat) (hd : C.dom a = true) : m' a = m a := by
  have e4 : (a + 4).toNat = a.toNat + 4 := addK _ 4 (by omega)
  have q := align8_toNat (a + 4)
  have ea : align8 (a + 4) = a := BitVec.eq_of_toNat_eq (by omega)
  have k0 := h a h1 (by omega) (by omega)
  have k4 := h (a + 4) (by omega) (by omega) (by omega)
  rw [ld32_lo C _ a h8, ld32_lo C _ a h8, ite_eq_left hd, ite_eq_left hd] at k0
  rw [ld32_hi C _ _ (by omega), ld32_hi C _ _ (by omega), ea, ite_eq_left hd, ite_eq_left hd] at k4
  have k0 := congrArg BitVec.toNat (Option.some.inj k0)
  have k4 := congrArg BitVec.toNat (Option.some.inj k4)
  have l1 := (m' a).isLt; have l2 := (m a).isLt
  simp only [lo32, hi32, BitVec.toNat_ofNat] at k0 k4
  exact BitVec.eq_of_toNat_eq (by omega)

theorem Keep.le {C : Ctx} {b b' : W} {m m' : W → W} (h : Keep C b' m m') (hb : b.toNat ≤ b'.toNat) : Keep C b m m' :=
  fun a a1 a2 a3 => h a a1 a2 (by omega)

theorem EvO.le {C : Ctx} {A : W → Prop} {b b' : W} {m m' : W → W} (h : EvO C A b' m m') (hb : b.toNat ≤ b'.toNat) : EvO C A b m m' :=
  ⟨h.out, h.keep.le hb⟩

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {cells : Array FCell}
  {nn : Nat} {ty : Gh} {b b' : W} {I : IdMap} {fs : NM.L2.State}

/-- The scratch stack and its top are no part of what the invariant reads. -/
theorem EvM.scr {m m' : W → W} {φ : HolFfiState σ} (h : EvM L cells nn ty b m φ I fs)
    (ho : ∀ a, ¬ AreaT a → a ≠ GSS → m' a = m a) (hg : m' GSS = b') : EvM L cells nn ty b' m' φ I fs := by
  obtain ⟨S, F, hM⟩ := h.mach
  have e1 := GSS_nat; have e2 := GEP_nat
  have o : ∀ a, (AreaS a ∨ AreaC a ∨ AreaN a ∨ AreaFC a ∨ AreaL a ∨ AreaK a ∨ a = GEP) → m' a = m a := fun a ha => by
    refine ho a (fun q => q.not ?_) fun q => ?_
    · rcases ha with q | q | q | q | q | q | q <;> simp [q]
    · subst q
      unfold AreaC AreaN AreaFC AreaL AreaK at ha
      rcases ha with q | q | q | q | q | q | q
      · have := q.cases; omega
      all_goals first | omega | (rw [q] at e1; omega)
  exact ⟨⟨S, F, hM.own_same fun a ha => o a (ha.elim .inl fun q => by simp [q])⟩,
    h.far.frame (fun _ _ => rfl) (Nat.le_refl _) fun a ha => o a (by simp [ha]),
    h.frc.frame (IdExt.refl _ _) (Grow.refl _) fun a ha => o a (by simp [ha]),
    h.nod.frame (fun n hn => hM.idr.N_lt n hn) rfl fun a ha => o a (by simp [ha]),
    h.lc.frame (IdExt.refl _ _) (Nat.le_refl _) rfl fun a ha => o a (by simp [ha]),
    h.kv.frame (IdExt.refl _ _) (Nat.le_refl _) rfl fun a ha => o a (by rcases ha with ha | ha <;> simp [ha]),
    L.frame _ _ _ (fun a ha => ho a (fun q => L.sep a ha (by simp [q])) fun q => L.sep a ha (by simp [q])) h.lvl, hg, h.hint⟩

/-- The state of the argument loop after `i` arguments: `T` the top above the block of `b`. -/
structure ArgSt (L : LvlSvc σ C ops X) (cells : Array FCell) (nn : Nat) (ty : Gh) (wr : Bool) (b T : W) (f : Nat) (xs : List Nat)
    (hv : Nat) (rv : VRec) (I0 : IdMap) (fs0 fsh : NM.L2.State) (m0 : W → W) (φ0 : HolFfiState σ) (i : Nat) (s : St σ) (vs : List Nat) (I : IdMap)
    (fs : NM.L2.State) : Prop where
  pre : Pre L cells nn ty T s I fs
  len : vs.length = i
  le : i ≤ xs.length
  ev : EvL ops wr f (xs.take i) vs fsh fs
  vpos : ∀ v ∈ vs, 0 < v ∧ v < fs.vals.size
  ext : IdExt I0 I fs0
  nodes : fs.nodes = fs0.nodes
  grow : Grow fs0 fs
  leh : fsh.Le fs
  sf : SameF φ0 s.ffi
  out : EvO C L.A b m0 s.mem
  hv0 : 0 < hv
  hrow : fs.vals[hv]? = some rv
  done : ∀ j v, vs[j]? = some v → ld32 C s.mem (slot4 (b + 8) j) = some (I.V v)
  todo : ∀ j x, i ≤ j → xs[j]? = some x → ld32 C s.mem (slot4 (b + 8) j) = some (I.N x)
  stop : ld32 C s.mem (slot4 (b + 8) xs.length) = some 0
  base : ld64 C s.mem (T - 8) = some b
  headw : ld32 C s.mem (b + 4) = some (I.V hv)

theorem evL_take {wr : Bool} {f : Nat} {xs vs : List Nat} {fs fs1 fs2 : NM.L2.State} {i x v : Nat} (hx : xs[i]? = some x)
    (h : EvL ops wr f (xs.take i) vs fs fs1) (h' : Evals ops wr x f fs1 v fs2) : EvL ops wr f (xs.take (i + 1)) (vs ++ [v]) fs fs2 := by
  rw [List.take_add_one, hx]; exact evL_snoc h h'

/-- Where the block of `b` with `n` arguments and its top `T` lie. -/
structure Blk (b T : W) (n : Nat) : Prop where
  hb : TopOK b
  hT : TopOK T
  al : T.toNat % 8 = 0
  lo : b.toNat + 8 + 4 * n + 12 ≤ T.toNat

theorem Blk.slot {b T : W} {n : Nat} (h : Blk b T n) {j : Nat} (hj : j ≤ n) : (slot4 (b + 8) j).toNat = b.toNat + 8 + 4 * j := by
  have h1 := h.hT.hi; have h2 := h.lo; unfold SSE at h1
  have b8 : (b + 8).toNat = b.toNat + 8 := addK _ 8 (by omega)
  rw [slot4_toNat (n := n) (by omega) hj, b8]

/-- The words of the block survive an evaluation above `T`. -/
theorem Blk.kept {b T : W} {n : Nat} (h : Blk b T n) {m m' : W → W} (hk : Keep C T m m') (hd : C.dom (T - 8) = true) :
    (∀ j, j ≤ n → ld32 C m' (slot4 (b + 8) j) = ld32 C m (slot4 (b + 8) j)) ∧ ld32 C m' (b + 4) = ld32 C m (b + 4) ∧
      ld64 C m' (T - 8) = ld64 C m (T - 8) := by
  have h1 := h.hT.hi; have h2 := h.lo; have h3 := h.hb.lo; have h4 := h.hb.al; have h5 := h.al
  unfold SSE at h1; unfold SSBn at h3
  have b4 : (b + 4).toNat = b.toNat + 4 := addK _ 4 (by omega)
  have t8 : (T - 8).toNat = T.toNat - 8 := by rw [BitVec.toNat_sub, show (8 : W).toNat = 8 from rfl]; omega
  refine ⟨fun j hj => ?_, hk _ (by unfold SSBn; omega) (by omega) (by omega), ?_⟩
  · have := h.slot hj; exact hk _ (by unfold SSBn; omega) (by omega) (by omega)
  · rw [ld64, ld64, hk.word (by omega) (by unfold SSBn; omega) (by omega) hd]

/-- The name of the evaluator's copy. -/
def evN : Bool → MlS := fun wr => match wr with | false => nm [101, 118, 97, 108] | true => nm [101, 118, 97, 108, 119]

theorem Fd_ev (h : CtxOK C Nm.prog Nm.exns) (wr : Bool) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (evN wr) [a0, a1] = lEval C wr a0 a1 := by
  cases wr
  · exact Fd_eval h a0 a1
  · exact Fd_evalw h a0 a1

noncomputable def lForce (C : Ctx) (wr : Bool) (a b : W) : PM σ W := match wr with | false => Nm.l_force_app C a b | true => Nm.l_force_appw C a b

/-- **The loop that evaluates the arguments.** -/
theorem wp_evArgs (wr : Bool) (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) {N : Nat} (hE : EvalAt L cells nn ty wr N (lEval C wr))
    {T : W} {f : Nat} {fr : FRec} {xs : List Nat} {hv : Nat} {rv : VRec} {I0 : IdMap} {fs0 fsh : NM.L2.State} {m0 : W → W} {φ0 : HolFfiState σ}
    (hB : Blk b T xs.length) (hf : fs0.frames[f]? = some fr) (hxs : ∀ x ∈ xs, x < nn)
    {rest : List W} (hr : rest.getD 7 0 = I0.F f) {s : St σ} {I : IdMap} {fs : NM.L2.State} (hN : s.clock ≤ N)
    (h0 : ArgSt L cells nn ty wr b T f xs hv rv I0 fs0 fsh m0 φ0 0 s [] I fs) {Q : SR → St σ → Prop}
    (hQ : ∀ s' vs I' fs', s'.clock ≤ N → ArgSt L cells nn ty wr b T f xs hv rv I0 fs0 fsh m0 φ0 xs.length s' vs I' fs' →
      Q (.norm (slot4 (b + 8) xs.length :: rest)) s') :
    wp (PM.while (fun _x1 _x2 => some 1)
      (fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 0 0)) fun v =>
        PM.popS List.tail ((if v = 0 then PM.pure (SR.brk (v :: x)) else PM.pure (SR.norm (v :: x))).seqS fun x =>
          (Fd C Nm.prog (evN wr) [x.getD 0 0, x.getD 9 0]).call
            (fun w => PM.upd (fun x_1 => st32 C x_1 (x.getD 1 0) w) (PM.pure (SR.norm (x.set 1 (x.getD 1 0 + 4)))))
            PM.throw)) ((b + 8) :: rest)) Q X s := by
  have t1 := hB.hT.hi; have t2 := hB.lo; have t3 := hB.hb.lo; have t4 := hB.hb.al; have t5 := hB.al
  unfold SSE at t1; unfold SSBn at t3
  have t8 : (T - 8).toNat = T.toNat - 8 := by rw [BitVec.toNat_sub, show (8 : W).toNat = 8 from rfl]; omega
  refine wp_while (fun ws s' => ∃ i vs I' fs', ws = slot4 (b + 8) i :: rest ∧ s'.clock ≤ N ∧
    ArgSt L cells nn ty wr b T f xs hv rv I0 fs0 fsh m0 φ0 i s' vs I' fs') ?_ ⟨0, [], I, fs, by rw [slot4_zero], hN, h0⟩
  rintro ws s1 ⟨i, vs, I1, fs1, rfl, hcl, h⟩
  refine ⟨1, rfl, fun q => absurd q (by decide), fun _ => ?_⟩
  have hdT := h.pre.evc.dom (T - 8) (by omega) (.inr (.inr (.inr (.inl ⟨by unfold SSBn; omega, by omega⟩))))
  by_cases hi : i = xs.length
  · subst hi
    refine wp_ev (a := 0) (by exact h.stop) (wp_popS (wp_seqS (wp_ite (fun _ => wp_pure ?_) fun q => absurd rfl q)))
    exact hQ _ vs I1 fs1 (Nat.le_trans (Nat.sub_le _ _) hcl) { h with pre := { h.pre with } }
  · have hil : i < xs.length := Nat.lt_of_le_of_ne h.le hi
    obtain ⟨x, hx⟩ : ∃ x, xs[i]? = some x := ⟨_, List.getElem?_eq_getElem hil⟩
    have hxn := hxs x (List.mem_of_getElem? hx)
    obtain ⟨S1, F1, hM1⟩ := h.pre.evm.mach
    have hx0 := hM1.n0 x hxn
    have hf1 := h.grow.frames f fr hf
    have hFe : I1.F f = I0.F f := h.ext.F f (lt_of_get? hf)
    refine wp_ev (a := I1.N x) (by exact h.todo i x (Nat.le_refl _) hx) (wp_popS ?_)
    refine wp_seqI (fun ws s' => s1.dec = s' ∧ ws = I1.N x :: slot4 (b + 8) i :: rest)
      (wp_ite (fun q => absurd q hx0) fun _ => wp_pure ⟨rfl, rfl⟩) ?_
    rintro ws s' ⟨rfl, rfl⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_succ, List.set_cons_zero, hr, slot4_succ]
    rw [← hFe, Fd_ev hctx]
    have hcl1 : s1.dec.clock ≤ N := Nat.le_trans (Nat.sub_le _ _) hcl
    refine wp_callC hcl1 (fun hlt => hE s1.dec.dec I1 fs1 T x f fr hlt
      ⟨h.pre.evm, h.pre.evc, h.pre.top, h.pre.wf, h.pre.cok⟩ hxn hf1) ?_
    rintro w s2 hc2 ⟨a1, v, fs2, I2, ⟨a2, rfl⟩, a4, a5, a6, a7, a8⟩
    have a8 : EvO C L.A T s1.mem s2.mem := a8
    have a1 : SameF s1.ffi s2.ffi := a1
    obtain ⟨c1, c2, c3, c4, c5, -⟩ := a2.facts hops h.pre.wf h.pre.cok hf1
    obtain ⟨S2, F2, hM2⟩ := a7.mach
    obtain ⟨k1, k2, k3⟩ := hB.kept a8.keep hdT
    have qi := hB.slot (Nat.le_of_lt hil)
    have hdom : ∀ a : W, a.toNat % 8 = 0 → AreaT a → C.dom a = true := fun a a1 a2 => h.pre.evc.dom a a1 (by simp [a2])
    obtain ⟨m3, g1, g2, g3, g4, g5⟩ := (Scr.refl C b s2.mem).st32 hdom hB.hb (a := slot4 (b + 8) i) (w := I2.V v) (by omega) (by omega)
      (by omega) (hM2.V_lt c4 c5)
    have hgs : m3 GSS = T := by
      rw [g5.out _ (fun q => q.not (by simp))]; exact a7.ss
    have hE3 : EvM L cells nn ty T m3 s2.ffi I2 fs2 := a7.scr (fun a ha _ => g5.out a ha) hgs
    have sl : ∀ j, j ≤ xs.length → j ≠ i → ld32 C m3 (slot4 (b + 8) j) = ld32 C s1.mem (slot4 (b + 8) j) := fun j hj hne => by
      have qj := hB.slot hj
      rw [g3 _ (by omega) (ne_of_toNat (by omega)), k1 j hj]
    have b4 : (b + 4).toNat = b.toNat + 4 := addK _ 4 (by omega)
    have q8 := align8_toNat (slot4 (b + 8) i)
    refine wp_upd (m := m3) (by exact g1) (wp_pure ⟨i + 1, vs ++ [v], I2, fs2, rfl, hc2, ?_⟩)
    exact {
      pre := ⟨hE3, h.pre.evc.ext a4, h.pre.top, c2, c3⟩
      len := by simp [h.len]
      le := hil
      ev := evL_take hx h.ev a2
      vpos := fun u hu => by
        rcases List.mem_append.mp hu with hu | hu
        · have := h.vpos u hu; exact ⟨this.1, Nat.lt_of_lt_of_le this.2 a6.vals⟩
        · obtain rfl := List.mem_singleton.mp hu; exact ⟨c4, c5⟩
      ext := h.ext.trans a4 h.grow
      nodes := a5.trans h.nodes
      grow := h.grow.trans a6
      leh := h.leh.trans c1
      sf := h.sf.trans a1
      out := (h.out.trans (a8.le (by omega))).trans ⟨fun a ha => g5.out a fun q => ha (by simp [AreaE, q]), g5.keep⟩
      hv0 := h.hv0
      hrow := c1.vals _ _ h.hrow
      done := fun j u hu => by
        by_cases hji : j = i
        · subst hji
          have : v = u := by
            rw [List.getElem?_append_right (by rw [h.len]; exact Nat.le_refl _), h.len, Nat.sub_self] at hu
            simpa using hu
          subst this; exact g2
        · have hjl : j < vs.length := by
            have := (List.getElem?_eq_some_iff.mp hu).1
            rw [List.length_append, List.length_singleton, h.len] at this; rw [h.len]; omega
          rw [List.getElem?_append_left hjl] at hu
          rw [sl j (by rw [h.len] at hjl; omega) hji, h.done j u hu, a4.V u (h.vpos u (List.mem_of_getElem? hu)).2]
      todo := fun j y hj hy => by
        rw [sl j (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hy).1) (by omega), h.todo j y (by omega) hy, a4.N]
      stop := by rw [sl _ (Nat.le_refl _) (by omega)]; exact h.stop
      base := by
        show ld64 C m3 (T - 8) = _
        rw [← h.base, ← k3, ld64, ld64, g4 _ (ne_of_toNat (by omega))]
      headw := by
        rw [g3 _ (by omega) (ne_of_toNat (by omega)), k2, h.headw, a4.V hv (lt_of_get? h.hrow)] }

theorem mkApp2_all {f : Nat} {more : List Nat} {fs fs' : NM.L2.State} {v : Nat} (h : mkApp2 f more fs = .ok (v, fs')) :
    fs'.nodes = fs.nodes ∧ fs'.atoms = fs.atoms := by
  unfold mkApp2 at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); exact ⟨rfl, rfl⟩
  · split at h
    · split at h
      · exact internV_all h
      · exact nomatch h
    · split at h
      · exact internV_all h
      · exact nomatch h
    · exact nomatch h

/-- **`mk_app`** with its arguments on the scratch stack or in the pinned pool. -/
theorem EvM.mkAppP {s : St σ} (h : EvM L cells nn ty b s.mem s.ffi I fs) (hC : EvC L I nn) (hb : TopOK b) {f : Nat} {more : List Nat} {p : W}
    (f0 : 0 < f) (f1 : f < fs.vals.size) (hm : ∀ x ∈ more, 0 < x ∧ x < fs.vals.size) (hx : ArgsAt C s.mem p (more.map I.V))
    (hp : 2 ^ 36 + 2 ^ 20 ≤ p.toNat ∨ (2 ^ 30 ≤ p.toNat ∧ p.toNat + 4 * more.length ≤ 4 * ty.sp)) :
    wp (Nm.l_mk_app C (I.V f) p (BitVec.ofNat 64 more.length)) (fun x s' => Res L cells nn ty b s.mem s.ffi I fs
      (fun v fs' I' => mkApp2 f more fs = .ok (v, fs') ∧ x = I'.V v) s') X s := by
  obtain ⟨S, F, hM⟩ := h.mach
  have hmo : MoreOK S p more.length := by
    rcases hp with hp | ⟨hp, hp'⟩
    · exact .inr ⟨by omega, .inr (by have : SPP.toNat = 68719477776 := rfl; omega)⟩
    · exact .inl ⟨hp, Nat.le_trans hp' (Nat.mul_le_mul_left _ hM.pool.le)⟩
  refine (mk_app_mach (fun s => hC.hX 11 s) hM f0 f1 hm hx hmo h.hint.hint).imp ?_ fun _ _ _ x => x
  rintro x s' ⟨e1, v, fs', I', S', e2, e3, e4, e5, e6, e7⟩
  obtain ⟨n1, n2⟩ := mkApp2_all e2
  obtain ⟨g1, g2⟩ := mkApp2_st e2
  have n3 := NM.L2.mkApp2_c e2
  have hg : Grow fs fs' := ⟨fun f fr q => by rw [g1]; exact q, g2⟩
  have hCS : ∀ a, AreaC a → ¬ AreaS a := fun a ha q => by
    have := q.cases; unfold AreaC at ha; omega
  obtain ⟨q1, q2⟩ := h.step hb ⟨S', F, e6⟩ e4 hg n1 n2 (by rw [n3]) (by rw [n3]) (h.frc.frame e4 hg fun a ha => e7 a (hCS a ha))
    e1 fun a ha _ => e7 a ha
  exact ⟨e1, v, fs', I', ⟨e2, e3⟩, e4, n1, hg, q1, q2⟩

theorem EvM.mkApp {s : St σ} (h : EvM L cells nn ty b s.mem s.ffi I fs) (hC : EvC L I nn) (hb : TopOK b) {f : Nat} {more : List Nat} {p : W}
    (f0 : 0 < f) (f1 : f < fs.vals.size) (hm : ∀ x ∈ more, 0 < x ∧ x < fs.vals.size) (hx : ArgsAt C s.mem p (more.map I.V))
    (hp : 2 ^ 36 + 2 ^ 20 ≤ p.toNat) :
    wp (Nm.l_mk_app C (I.V f) p (BitVec.ofNat 64 more.length)) (fun x s' => Res L cells nn ty b s.mem s.ffi I fs
      (fun v fs' I' => mkApp2 f more fs = .ok (v, fs') ∧ x = I'.V v) s') X s := h.mkAppP hC hb f0 f1 hm hx (.inl hp)

/-- The top of the scratch stack, read. -/
theorem EvM.top {m : W → W} {φ : HolFfiState σ} (h : EvM L cells nn ty b m φ I fs) (hC : EvC L I nn) : ld64 C m 68719477760 = some b := by
  show ld64 C m GSS = some b
  rw [ld64, ite_eq_left (hC.dom GSS (by decide) (by simp)), h.ss]

/-- The model's strict application: spine, then `mk_app`. -/
def Forces (ops : AtomOps) (wr : Bool) (n f : Nat) (fs : NM.L2.State) (v : Nat) (fs' : NM.L2.State) : Prop :=
  ∃ K, ∀ k, K ≤ k → ∃ p s2, NM.L2.evalSp ops wr k n f fs = .ok (p, s2) ∧ mkApp2 p.1 p.2 s2 = .ok (v, fs')

/-- `x + 19` rounded down to a multiple of 8. -/
theorem round_eq (x : W) : (x + 19) &&& 18446744073709551608 = align8 (x + 19) := by
  apply BitVec.eq_of_toNat_eq
  rw [align8_toNat, BitVec.toNat_and, show (18446744073709551608 : W).toNat = 2 ^ 64 - 8 from rfl]
  have h := (x + 19).isLt
  generalize (x + 19).toNat = y at h ⊢
  apply Nat.eq_of_testBit_eq
  intro i
  have e : (2 ^ 64 - 8 : Nat) = (2 ^ 61 - 1) * 2 ^ 3 := by decide
  rw [Nat.testBit_and, e, show (8 : Nat) = 2 ^ 3 from rfl, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow,
    Nat.testBit_two_pow_sub_one]
  by_cases h3 : 3 ≤ i
  · by_cases h6 : i < 64
    · have h1 : i - 3 < 61 := by omega
      simp [h3, h1]
    · have : y.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this, h3]
  · simp [h3]

set_option maxHeartbeats 1000000 in
/-- **The part that `force_app` and `force_appw` have in common**: the spine is unrolled, the head and the arguments are evaluated.  Then `K` runs,
with the values in the block above `b` and the top of the stack at `T`. -/
theorem wp_force (wr : Bool) (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) {N : Nat} (hE : EvalAt L cells nn ty wr N (lEval C wr))
    {s : St σ} (h : Pre L cells nn ty b s I fs) (hN : s.clock ≤ N) {n f a x hh : Nat} {fr : FRec} {e : NEnt}
    (hf : fs.frames[f]? = some fr) (hn : fs.nodes[n]? = some e) (hr : e.row = .app a x hh) {K : List W → PM σ SR} {Q : SR → St σ → Prop}
    (hK : ∀ (hd : Nat) (xs : List Nat) (s8 : St σ) (hv : Nat) (rv : VRec) (vs : List Nat) (fsh : NM.L2.State) (I2 : IdMap) (fs2 : NM.L2.State)
      (T w1 w4 w5 w7 w8 : W), Spine fs.nodes n hd xs → xs ≠ [] → Evals ops wr hd f fs hv fsh → fsh.vals[hv]? = some rv → Blk b T xs.length →
      C.dom (T - 8) = true → s8.clock ≤ N → ArgSt L cells nn ty wr b T f xs hv rv I fs fsh s.mem s.ffi xs.length s8 vs I2 fs2 →
      wp (K [slot4 (b + 8) xs.length, w1, T, slot4 (b + 8) xs.length, w4, w5, b, w7, w8])
        (popQ (fun vs => vs.tail.tail) (popQ List.tail (popQ List.tail Q))) X s8) :
    wp ((PM.while (fun x1 x2 => (ld8 C x2.mem (x1.getD 0 0 <<< (4 : Nat) + 12)).bind fun x => some (if x = 4 then (1 : W) else 0))
        (fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 0 0 <<< (4 : Nat))) fun v =>
          PM.pure (SR.norm ((x.set 1 (x.getD 1 0 + 1)).set 0 v))) [I.N a, 1, b, I.N n, I.F f]).seqS fun x =>
      if 148176367616 < x.getD 2 0 + 8 + x.getD 1 0 <<< (2 : Nat) then PM.throw (nm [69, 114, 114]) 11
      else PM.popS List.tail ((PM.popS (fun vs => vs.tail.tail) (PM.while (fun _x1 _x2 => some 1)
          (fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 0 0 + 4)) fun v =>
            PM.upd (fun x_1 => st32 C x_1 ((x.set 1 (x.getD 1 0 - 4)).getD 1 0) v)
              ((if (x.set 1 (x.getD 1 0 - 4)).getD 1 0 = x.getD 5 0 + 8 then PM.pure (SR.brk (x.set 1 (x.getD 1 0 - 4)))
                else PM.pure (SR.norm (x.set 1 (x.getD 1 0 - 4)))).seqS fun x =>
                  PM.ev (fun s => ld32 C s.mem (x.getD 0 0)) fun y => PM.pure (SR.norm (x.set 0 (y <<< (4 : Nat))))))
          (x.getD 3 0 <<< (4 : Nat) :: (x.getD 2 0 + 8 + x.getD 1 0 <<< (2 : Nat)) :: (x.getD 2 0 + 8 + x.getD 1 0 <<< (2 : Nat)) :: x))).seqS fun x =>
        PM.upd (fun x_1 => st32 C x_1 (x.getD 0 0) 0)
          (PM.upd (fun x_1 => st64 C x_1 ((x.getD 0 0 + 19 &&& 18446744073709551608) - 8) (x.getD 3 0))
            (PM.upd (fun x_1 => st64 C x_1 68719477760 (x.getD 0 0 + 19 &&& 18446744073709551608))
              (PM.popS List.tail ((Fd C Nm.prog (evN wr) [x.getD 1 0, x.getD 5 0]).call (fun w =>
                PM.ev (fun x => ld64 C x.mem 68719477760) fun v =>
                  PM.ev (fun s => ld64 C s.mem (v - 8)) fun v =>
                    PM.upd (fun x => st32 C x (v + 8 - 4) w)
                      (PM.popS (fun vs => vs.tail.tail) ((PM.while (fun _x1 _x2 => some 1)
                        (fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 0 0)) fun v =>
                          PM.popS List.tail ((if v = 0 then PM.pure (SR.brk (v :: x)) else PM.pure (SR.norm (v :: x))).seqS fun x =>
                            (Fd C Nm.prog (evN wr) [x.getD 0 0, x.getD 9 0]).call
                              (fun w => PM.upd (fun x_1 => st32 C x_1 (x.getD 1 0) w) (PM.pure (SR.norm (x.set 1 (x.getD 1 0 + 4)))))
                              PM.throw))
                        ((v + 8) :: w :: (x.getD 0 0 + 19 &&& 18446744073709551608) :: x)).seqS K)))
                PM.throw)))))) Q X s := by
  have hrow := (h.evm.nod.row n e hn).row
  rw [hr] at hrow
  obtain ⟨t1, t2, -, -, u1, u2, -⟩ := hrow
  have hsz := h.evm.nod.sz
  obtain ⟨hd, ys, hsa, hyl⟩ := spine_exists h.wf.nodes a _ (Array.getElem?_eq_getElem (by rw [hsz]; exact u1))
  have hsp : Spine fs.nodes n hd (ys ++ [x]) := .app hn hr hsa
  have hcap := h.evm.nod.cap
  have hxs : ∀ y ∈ ys ++ [x], y < nn := fun y hy => hsz ▸ hsp.args_lt h.wf.nodes y hy
  obtain ⟨eh, heh, -⟩ := hsp.hd_ok
  have hhd : hd < nn := hsz ▸ lt_of_get? heh
  have hlen : (ys ++ [x]).length = ys.length + 1 := by simp
  generalize hxsd : ys ++ [x] = xs at hsp hxs hlen
  have b1 := h.top.lo; have b2 := h.top.hi; have b3 := h.top.al
  unfold SSBn at b1; unfold SSE at b2
  have hdom : ∀ a : W, a.toNat % 8 = 0 → AreaT a → C.dom a = true := fun a a1 a2 => h.evc.dom a a1 (by simp [a2])
  have b8 : (b + 8).toNat = b.toNat + 8 := addK _ 8 (by omega)
  have b4 : (b + 4).toNat = b.toNat + 4 := addK _ 4 (by omega)
  have eslot : b + 8 + nw (ys.length + 1) <<< (2 : Nat) = slot4 (b + 8) xs.length := by
    rw [hlen]; apply BitVec.eq_of_toNat_eq
    simp only [slot4, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, nw, BitVec.toNat_ofNat]; omega
  have hsl : (slot4 (b + 8) xs.length).toNat = b.toNat + 8 + 4 * xs.length := by
    rw [slot4_toNat (n := xs.length) (by omega) (Nat.le_refl _), b8]
  obtain ⟨S, F, hM⟩ := h.evm.mach
  refine wp_seqS ?_
  refine wp_cnt h.evm.nod hsa [b, I.N n, I.F f] ?_
  rintro ⟨m1, c1, f1⟩ hc1 rfl rfl
  show wp _ _ _ _
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  rw [eslot]
  refine wp_ite (fun _ => wp_throw (h.evc.hX _ _)) fun hle => ?_
  have hle : ¬ (148176367616 : W).toNat < (slot4 (b + 8) xs.length).toNat := hle
  rw [hsl, show (148176367616 : W).toNat = 148176367616 from rfl] at hle
  refine wp_popS (wp_seqS (wp_popS ?_))
  refine wp_args (s := ⟨s.mem, c1, s.ffi⟩) (rest := [slot4 (b + 8) xs.length, I.N hd, nw (ys.length + 1), b, I.N n, I.F f]) h.evm.nod (fun n hn => hM.idr.N_lt n hn) hdom h.top hsp (fun q => by rw [q] at hlen; simp at hlen) (by unfold SSE; omega) rfl ?_
  rintro ⟨m2, c2, f2⟩ x' p' hc2 rfl hs2 hargs
  show wp _ _ _ _
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.tail_cons]
  rw [round_eq]
  generalize hTd : align8 (slot4 (b + 8) xs.length + 19) = T
  have hT : T.toNat = (b.toNat + 8 + 4 * xs.length + 19) / 8 * 8 := by
    have e19 : (slot4 (b + 8) xs.length + 19).toNat = (slot4 (b + 8) xs.length).toNat + 19 := addK _ 19 (by omega)
    rw [← hTd, align8_toNat, e19, hsl]
  have hB : Blk b T xs.length := ⟨h.top, ⟨by unfold SSBn; omega, by unfold SSE; omega, by omega⟩, by omega, by omega⟩
  have t8 : (T - 8).toNat = T.toNat - 8 := by rw [BitVec.toNat_sub, show (8 : W).toNat = 8 from rfl]; omega
  have hdT := hdom (T - 8) (by omega) ⟨by unfold SSBn; omega, by omega⟩
  have eG := GSS_nat
  obtain ⟨m3, g1, g2, g3, g4, g5⟩ := hs2.st32 hdom h.top (a := slot4 (b + 8) xs.length) (w := 0) (by omega) (by omega) (by omega) (by decide)
  obtain ⟨m4, j1, j2, j3, j4⟩ := st64_frame (C := C) (m := m3) (a := T - 8) b hdT
  obtain ⟨m5, l1, l2, l3, l4⟩ := st64_frame (C := C) (m := m4) (a := GSS) T (h.evc.dom GSS (by decide) (by simp))
  have out5 : ∀ a, ¬ AreaT a → a ≠ GSS → m5 a = s.mem a := fun a h1 h2 => by
    rw [l4 a h2, j4 a fun q => h1 (q ▸ ⟨by unfold SSBn; omega, by omega⟩)]; exact g5.out a h1
  have a45 : ∀ a : W, a.toNat % 4 = 0 → SSBn ≤ a.toNat → a.toNat + 4 ≤ T.toNat - 8 → ld32 C m5 a = ld32 C m3 a := fun a h1 h2 h3 => by
    unfold SSBn at h2
    have q := align8_toNat a
    rw [l3 a h1 (ne_of_toNat (by omega)), j3 a h1 (ne_of_toNat (by omega))]
  have keep5 : Keep C b s.mem m5 := fun a h1 h2 h3 => (a45 a h2 h1 (by omega)).trans (g5.keep a h1 h2 h3)
  have hE5 : EvM L cells nn ty T m5 s.ffi I fs := h.evm.scr out5 l2
  have eo5 : EvO C L.A b s.mem m5 := ⟨fun a ha => out5 a (fun q => ha (by simp [AreaE, q])) fun q => ha (by simp [AreaE, q]), keep5⟩
  refine wp_upd (m := m3) (by exact g1) (wp_upd (m := m4) (by exact j1) (wp_upd (m := m5) (by exact l1) (wp_popS ?_)))
  rw [Fd_ev hctx]
  have hcN : c2 ≤ N := Nat.le_trans hc2 (Nat.le_trans hc1 hN)
  refine wp_callC (N := N) hcN (fun hlt => hE _ I fs T hd f fr hlt ⟨hE5, h.evc, hB.hT, h.wf, h.cok⟩ hhd hf) ?_
  rintro w s6 hc6 ⟨a1, hv, fs1, I1, ⟨a2, rfl⟩, a4, a5, a6, a7, a8⟩
  have a8 : EvO C L.A T m5 s6.mem := a8
  have a1 : SameF s.ffi s6.ffi := a1
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := a2.facts hops h.wf h.cok hf
  obtain ⟨S6, F6, hM6⟩ := a7.mach
  obtain ⟨rv, hrv⟩ : ∃ rv, fs1.vals[hv]? = some rv := ⟨_, Array.getElem?_eq_getElem d5⟩
  obtain ⟨k1, k2, k3⟩ := hB.kept a8.keep hdT
  have eC1 := h.evc.ext a4
  have hb4 : b + 8 - 4 = b + 4 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, b8, b4, show (4 : W).toNat = 4 from rfl]; omega
  refine wp_ev (a := T) (by exact a7.top eC1) ?_
  refine wp_ev (a := b) (by
    show ld64 C s6.mem (T - 8) = some b
    rw [k3, ld64, ite_eq_left hdT, l4 _ (ne_of_toNat (by omega)), j2]) ?_
  rw [hb4]
  obtain ⟨m7, o1, o2, o3, o4, o5⟩ := (Scr.refl C b s6.mem).st32 hdom h.top (a := b + 4) (w := I1.V hv) (by omega) (by omega) (by omega) (hM6.V_lt d4 d5)
  have hgs7 : m7 GSS = T := by rw [o5.out _ (fun q => q.not (by simp))]; exact a7.ss
  have hE7 : EvM L cells nn ty T m7 s6.ffi I1 fs1 := a7.scr (fun a ha _ => o5.out a ha) hgs7
  refine wp_upd (m := m7) (by exact o1) (wp_popS (wp_seqS ?_))
  have sl7 : ∀ j, j ≤ xs.length → ld32 C m7 (slot4 (b + 8) j) = ld32 C m3 (slot4 (b + 8) j) := fun j hj => by
    have q := hB.slot hj
    rw [o3 _ (by omega) (ne_of_toNat (by omega)), k1 j hj, a45 _ (by omega) (by unfold SSBn; omega) (by omega)]
  refine wp_evArgs wr (s := ⟨m7, s6.clock, s6.ffi⟩) hctx hops hE hB hf hxs (rest := [I1.V hv, T, slot4 (b + 8) xs.length, I.N hd, nw (ys.length + 1), b, I.N n, I.F f]) rfl
        (I := I1) (fs := fs1) (fsh := fs1) (m0 := s.mem) (φ0 := s.ffi) (hv := hv) (rv := rv) hc6 ?_ ?_
  · have q8 := align8_toNat (b + 4)
    exact {
      pre := ⟨hE7, eC1, hB.hT, d2, d3⟩
      len := rfl
      le := Nat.zero_le _
      ev := ⟨rfl, rfl⟩
      vpos := fun v hv => nomatch hv
      ext := a4
      nodes := a5
      grow := a6
      leh := .refl _
      sf := a1
      out := (eo5.trans (a8.le (by omega))).trans ⟨fun a ha => o5.out a fun q => ha (by simp [AreaE, q]), o5.keep⟩
      hv0 := d4
      hrow := hrv
      done := fun j v q => by simp at q
      todo := fun j x _ hx => by
        have hj := (List.getElem?_eq_some_iff.mp hx).1
        have q := hB.slot (Nat.le_of_lt hj)
        have q' := hB.slot (Nat.le_refl _)
        rw [a4.N]
        exact (sl7 j (Nat.le_of_lt hj)).trans ((g3 _ (by omega) (ne_of_toNat (by omega))).trans (hargs j x hx))
      stop := (sl7 _ (Nat.le_refl _)).trans g2
      base := by
        show ld64 C m7 (T - 8) = some b
        rw [ld64, o4 _ (ne_of_toNat (by omega)), ← ld64, k3, ld64, ite_eq_left hdT, l4 _ (ne_of_toNat (by omega)), j2]
      headw := o2 }
  rintro s8 vs I2 fs2 hcl8 hA
  exact hK hd xs s8 hv rv vs fs1 I2 fs2 T _ _ _ _ _ hsp (fun q => by rw [q] at hlen; simp at hlen) a2 hrv hB hdT hcl8 hA

set_option maxHeartbeats 1000000 in
/-- **`force_app`** on a strict application. -/
theorem force_app_wp {wr : Bool} (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) {N : Nat} (hE : EvalAt L cells nn ty wr N (lEval C wr))
    {s : St σ} (h : Pre L cells nn ty b s I fs) (hN : s.clock ≤ N) {n f a x hh : Nat} {fr : FRec} {e : NEnt}
    (hf : fs.frames[f]? = some fr) (hn : fs.nodes[n]? = some e) (hr : e.row = .app a x hh)
    (hs : NM.strictHead (absN fs.atoms fs.nodes n).getAppFn (absF fs f) = true) :
    wp (lForce C wr (I.N n) (I.F f)) (fun y s' => Res L cells nn ty b s.mem s.ffi I fs
      (fun v fs' I' => (Forces ops wr n f fs v fs' ∧ 0 < v ∧ v < fs'.vals.size) ∧ y = I'.V v) s') X s := by
  have hrow := (h.evm.nod.row n e hn).row
  rw [hr] at hrow
  obtain ⟨t1, t2, -, -, u1, u2, -⟩ := hrow
  cases wr
  all_goals
    dsimp only [lForce, Nm.l_force_app, Nm.l_force_appw, Nm.s_force_app, Nm.s_force_appw]
    refine wp_ev (a := 4) (by exact t1) (wp_ite (fun q => absurd rfl q) fun _ => ?_)
    refine wp_ev (a := b) (by exact h.evm.top h.evc) (wp_ev (a := I.N a) (by exact t2) (wp_retS ?_))
    refine wp_force _ hctx hops hE h hN hf hn hr ?_
    intro hd xs s8 hv rv vs fsh I2 fs2 T w1 w4 w5 w7 w8 hsp _ a2 hrv hB hdT _ hA
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := a2.facts hops h.wf h.cok hf
    have hnl : rv.isLamOrThunk = false := by
      rw [← NM.L2.isLamOrThunk_abs d2 hrv]
      refine strict_val ?_ d6
      rw [← hsp.appFn h.wf.nodes]; exact hs
    have b1 := h.top.lo; have b2 := h.top.hi; have b3 := h.top.al
    unfold SSBn at b1; unfold SSE at b2
    have t9 := hB.hT.hi; have t10 := hB.lo; unfold SSE at t9
    have b8 : (b + 8).toNat = b.toNat + 8 := addK _ 8 (by omega)
    have hsl : (slot4 (b + 8) xs.length).toNat = b.toNat + 8 + 4 * xs.length := hB.slot (Nat.le_refl _)
    have eG := GSS_nat
    show wp _ _ _ _
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_succ, List.set_cons_zero]
    obtain ⟨S8, F8, hM8⟩ := hA.pre.evm.mach
    refine wp_ev (a := T) (by exact hA.pre.evm.top hA.pre.evc) (wp_ev (a := b) (by exact hA.base) (wp_ev (a := I2.V hv) (by exact hA.headw) ?_))
    obtain ⟨t, w1, w2⟩ := hM8.vtag hA.hv0 hA.hrow
    have ht8 : t ≠ 8 := fun q => by have := w2.mp (.inl q); rw [hnl] at this; exact nomatch this
    have ht13 : t ≠ 13 := fun q => by have := w2.mp (.inr q); rw [hnl] at this; exact nomatch this
    refine wp_ev (a := t) (by exact w1) (wp_seqI (fun _ _ => False) (wp_ite (fun _ => wp_ite (fun _ => ?_) fun q => absurd ht13 q) fun q => absurd ht8 q)
      fun _ _ q => q.elim)
    obtain ⟨m9, v1, v2, v3, v4⟩ := st64_frame (C := C) (m := s8.mem) (a := GSS) b (h.evc.dom GSS (by decide) (by simp))
    have hE9 : EvM L cells nn ty b m9 s8.ffi I2 fs2 := hA.pre.evm.scr (fun a _ ha => v4 a ha) v2
    have hcnt : (slot4 (b + 8) xs.length - (b + 8)) >>> (2 : Nat) = BitVec.ofNat 64 vs.length := by
      apply BitVec.eq_of_toNat_eq
      rw [hA.len, BitVec.toNat_ushiftRight, BitVec.toNat_sub, hsl, b8, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
    have eo9 : EvO C L.A b s.mem m9 := hA.out.trans ⟨fun a ha => v4 a fun q => ha (by simp [AreaE, q]), fun a h1 h2 h3 => by
      unfold SSBn at h1
      have q := align8_toNat a
      exact v3 a h2 (ne_of_toNat (by omega))⟩
    refine wp_upd (m := m9) (by exact v1) (wp_popS ?_)
    rw [hcnt]
    refine wp_call ((hE9.mkApp (s := St.dec ⟨m9, s8.clock, s8.ffi⟩) hA.pre.evc h.top (p := b + 8) hA.hv0 (lt_of_get? hA.hrow) hA.vpos ?_ (by omega)).imp ?_
      fun _ _ _ x => wp_throw x)
    · refine ⟨by omega, by rw [List.length_map, hA.len]; omega, fun j w hw => ?_⟩
      rw [List.getElem?_map] at hw
      cases hj : vs[j]? with
      | none => rw [hj] at hw; exact nomatch hw
      | some u =>
        rw [hj] at hw
        obtain rfl := Option.some.inj hw
        have hjl := (List.getElem?_eq_some_iff.mp hj).1
        have q := hB.slot (j := j) (by rw [← hA.len]; omega)
        have q2 := align8_toNat (slot4 (b + 8) j)
        exact (v3 _ (by omega) (ne_of_toNat (by omega))).trans (hA.done j u hj)
    · rintro y s10 hy
      refine wp_pure (Res.after (s1 := St.dec ⟨m9, s8.clock, s8.ffi⟩) hA.sf hA.ext hA.nodes hA.grow eo9 (hy.imp ?_))
      rintro v fs' I' ⟨q1, q2⟩
      obtain ⟨K, hK⟩ := evalSp_of hsp a2 (by have := hA.ev; rwa [List.take_length] at this)
      obtain ⟨-, -, z1, z2, -⟩ := NM.L2.mkApp2_spec hA.pre.wf ⟨hA.hv0, lt_of_get? hA.hrow⟩ hA.vpos q1
      exact ⟨⟨⟨K, fun k hk => ⟨_, _, hK k hk, q1⟩⟩, z1, z2⟩, q2⟩

end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.wp_evArgs
#print axioms ConPanqueque.Lift.Stores.force_app_wp
