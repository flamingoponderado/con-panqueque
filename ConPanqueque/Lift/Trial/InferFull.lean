import ConPanqueque.Lift.Trial.InferBind

/-!
# Trial: `infer(n, env, 1)`

**`infer1_wp`**: the full type of a node, with its origin, is the model's `inferNode2`.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName lo32_small optW pair pair_toNat pair_hi pair_lo)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open NM.L2 (FCell AtomOps InstOps LvlOps LvlCmp State FRec NRec K VOK VRec T2 Pend2 TKey nodeRow whnf2 internV atomM frLookup setT leaf2 inferNode2 nodeStep2 inferApp2 inferLam2 inferPi2 inferLet2 memoF2 getTyf2 putTyf2 dropN2 noOg2)

variable {σ : Type}

/-! ### The memo read -/

/-- The memo read of `infer`; `w` is the trimmed frame. -/
noncomputable def ifHit (C : Ctx) (w : W) (x : List W) : PM σ SR :=
  PM.ev (fun x => ld32 C x.mem (w <<< (3 : Nat) + 24)) fun v =>
    PM.popS (fun vs => vs.tail.tail)
      ((if v = x.getD 2 0 then
            PM.ev (fun x => ld32 C x.mem (w <<< (3 : Nat) + 32)) fun w_1 =>
              PM.pure (SR.norm (w_1 :: v :: 0 :: (w <<< (32 : Nat) ||| x.getD 2 0) :: w :: x))
          else
            if v = 0 then PM.pure (SR.norm (0 :: v :: 0 :: (w <<< (32 : Nat) ||| x.getD 2 0) :: w :: x))
            else
              ((Nm.l_memo_row C (w <<< (32 : Nat) ||| x.getD 2 0)).call
                    (fun w_1 =>
                      PM.pure (SR.norm (w_1 :: v :: 0 :: (w <<< (32 : Nat) ||| x.getD 2 0) :: w :: x)))
                    PM.throw).seqS
                fun x =>
                if x.getD 0 0 = 0 then PM.pure (SR.norm x)
                else
                  PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 0 0 + 12)) fun v =>
                    PM.pure (SR.norm (x.set 0 v))).seqS
        fun x =>
        if x.getD 0 0 = 0 then PM.pure (SR.norm x) else PM.pure (SR.retv (x.getD 0 0)))

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A}
  {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}

theorem ifHit_wp (h : EPre L T nn ty b s I fs) {n g : Nat} (hn : n < fs.nodes.size) (hg : g < fs.frames.size) {x : List W} (hx : x.getD 2 0 = I.N n) {Q : SR → St σ → Prop}
    (h1 : ∀ s', s'.mem = s.mem → s'.ffi = s.ffi → s'.clock ≤ s.clock → ty.ty g n = 0 → Q (.norm (0 :: pair (I.F g) (I.N n) :: I.F g :: x)) s')
    (h2 : ∀ s', s'.mem = s.mem → s'.ffi = s.ffi → s'.clock ≤ s.clock → ty.ty g n ≠ 0 → Q (.retv (ty.ty g n)) s') : wp (ifHit C (I.F g) x) Q X s := by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨S, F, hM⟩ := hp.evm.mach
  obtain ⟨gm, hgm, -, hc⟩ := hM.memo
  obtain ⟨mn, me, mt, c⟩ := hc g hg
  have hn' := hn
  rw [hp.evm.nod.sz] at hn'
  have e := pair_lo (hM.idr.F_lt g hg) (hM.idr.N_lt n hn')
  have ety := c.hty n hn'
  unfold ifHit
  rw [hx]
  rw [Memo.look, e] at ety
  -- the end, at the type that was read
  have fin : ∀ s' : St σ, s'.mem = s.mem → s'.ffi = s.ffi → s'.clock ≤ s.clock → ∀ v r : W, r = ty.ty g n → wp (if r = 0 then PM.pure (SR.norm (r :: v :: 0 :: pair (I.F g) (I.N n) :: I.F g :: x)) else PM.pure (SR.retv r) : PM σ SR)
      (popQ (fun vs => vs.tail.tail) Q) X s' := fun s' m1 m2 m3 v r hr =>
    wp_ite (fun q => wp_pure (h1 s' m1 m2 m3 (hr ▸ q))) fun q => wp_pure (by rw [hr] at q ⊢; exact h2 s' m1 m2 m3 q)
  refine wp_ev (a := mn) (by exact c.r1) (wp_popS (wp_seqM (fun vs s' => (∃ v, vs = ty.ty g n :: v :: 0 :: pair (I.F g) (I.N n) :: I.F g :: x) ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ s'.clock ≤ s.clock) ?_ ?_))
  · refine wp_ite (fun q => ?_) fun q => wp_ite (fun q0 => ?_) fun q0 => ?_
    · rw [ite_eq_left q] at ety
      exact wp_ev (a := mt) (by exact c.r3) (wp_pure ⟨⟨mn, by rw [← ety]; rfl⟩, rfl, rfl, Nat.le_refl _⟩)
    · rw [ite_eq_right q, ite_eq_left q0] at ety
      exact wp_pure ⟨⟨mn, by rw [← ety]; rfl⟩, rfl, rfl, Nat.le_refl _⟩
    · rw [ite_eq_right q, ite_eq_right q0] at ety
      refine wp_seqM (fun vs s' => ∃ w, vs = w :: mn :: 0 :: pair (I.F g) (I.N n) :: I.F g :: x ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ s'.clock ≤ s.clock ∧
        ((w = 0 ∧ ∀ o, gm o (pair (I.F g) (I.N n)) = 0) ∨ (w ≠ 0 ∧ ∀ o, Memo.Fld o → ld32 C s.mem (w + o) = some (gm o (pair (I.F g) (I.N n)))))) ?_ ?_
      · refine wp_callC (N := s.clock) (Nat.le_refl _) (fun _ => (show wp (Memo.l_memo_row C _) _ _ _ from (Memo.memo_row_val (s := s.dec) hgm _).imp (fun _ _ q => q) fun _ _ _ q => q.elim)) ?_
        rintro w s1 hc1 ⟨m1, m2, hw⟩
        exact wp_pure ⟨w, rfl, m1, m2, hc1, hw⟩
      rintro _ s1 ⟨w, rfl, m1, m2, hc1, hw⟩
      refine wp_ite (fun q => ?_) fun q => ?_
      · have q : w = 0 := q
        rcases hw with ⟨-, h0⟩ | ⟨h0, -⟩
        · exact wp_pure ⟨⟨mn, by rw [← ety, h0 12, q]⟩, m1, m2, hc1⟩
        · exact absurd q h0
      · rcases hw with ⟨h0, -⟩ | ⟨-, h0⟩
        · exact absurd h0 q
        · exact wp_ev (a := gm 12 (pair (I.F g) (I.N n))) (by show ld32 C s1.mem (w + 12) = _; rw [m1]; exact h0 12 (.inr rfl)) (wp_pure ⟨⟨mn, by rw [← ety]; rfl⟩, m1, m2, hc1⟩)
  rintro _ s1 ⟨⟨v, rfl⟩, m1, m2, m3⟩
  exact fin s1 m1 m2 m3 v _ rfl
end

/-! ### The model's runs -/

section
variable {ops : AtomOps} {lo : LvlOps} {In St : Nat × Nat → Nat → Nat → K (T2 × Pend2)} {Ip : Nat × Nat → Nat → K (T2 × Pend2)} {fs fs1 fs2 fs3 fs' : State} {n f : Nat}

theorem runs_tyf_hit {k : TKey} {p : T2 × Pend2} {c : Nat × Nat → K (T2 × Pend2)} (h : NM.assoc k fs.c.t.tyf = some p) : Runs (fun i => memoF2 (getTyf2 k) (putTyf2 k) (c i)) fs p fs := by
  unfold memoF2 NM.L2.memo2
  refine (Runs.read (fun s => NM.assoc k s.c.t.tyf) fs).bind ?_
  rw [h]; exact Runs.pure _ _

theorem runs_tyf_new {k : TKey} {p q : T2 × Pend2} {c : Nat × Nat → K (T2 × Pend2)} (h : NM.assoc k fs.c.t.tyf = none) (h1 : Runs c fs p fs1) (hq : (NM.assoc k fs1.c.t.tyf).getD p = q) :
    Runs (fun i => memoF2 (getTyf2 k) (putTyf2 k) (c i)) fs q (setT (addTf k q) fs1) := by
  unfold memoF2 NM.L2.memo2
  refine (Runs.read (fun s => NM.assoc k s.c.t.tyf) fs).bind ?_
  rw [h]; dsimp only
  refine Runs.bind (a := q) (fs1 := fs1) (h1.bind (g := fun _ r => getTyf2 k >>= fun o => pure (o.getD r)) ?_) ?_
  · rw [← hq]
    exact Runs.bind (k := fun _ => getTyf2 k) (g := fun _ o => pure (o.getD p)) (Runs.read (fun s => NM.assoc k s.c.t.tyf) fs1) (Runs.pure _ _)
  exact Runs.bind (a := ()) (g := fun _ _ => pure q) (Runs.mk0 (0) [NM.L2.absOrg fs1] (fun _ _ _ _ => rfl)) (Runs.pure _ _)

theorem runs_nf_bvar {i : Nat} {p : T2 × Pend2} (h : nodeRow fs n = some (.bvar i)) (h0 : frLookup fs f i ≠ 0) (h1 : Runs (fun k => Ip k (frLookup fs f i)) fs p fs') :
    Runs (fun k => inferNode2 ops (leaf2 ops lo) k.1 (Ip k) (St k) n f) fs p fs' := by
  unfold inferNode2; refine runs_rd ?_; (try dsimp only); rw [h]; (try dsimp only); exact runs_el h0 h1

theorem runs_nf_const {c ls v : Nat} {p : T2 × Pend2} (h : nodeRow fs n = some (.const c ls)) (h0 : Evals ops false n f fs v fs1) (h1 : Runs (fun k => Ip k v) fs1 p fs') :
    Runs (fun k => inferNode2 ops (leaf2 ops lo) k.1 (Ip k) (St k) n f) fs p fs' := by
  unfold inferNode2; refine runs_rd ?_; (try dsimp only); rw [h]; exact runs_ev h0 h1

theorem runs_nf_sort {l l1 l2 t : Nat} {fr : FRec} (h : nodeRow fs n = some (.sort l)) (hf : fs.frames[f]? = some fr) (h1 : atomM (fun a => ops.linst a l fr.inst) fs = .ok (l1, fs1))
    (h2 : atomM (fun a => lo.succ a l1) fs1 = .ok (l2, fs2)) (h3 : internV (.sort l2) fs2 = .ok (t, fs')) :
    Runs (fun k => inferNode2 ops (leaf2 ops lo) k.1 (Ip k) (St k) n f) fs (.val t, none) fs' := by
  unfold inferNode2; refine runs_rd ?_; (try dsimp only); rw [h]; (try dsimp only)
  refine Runs.bind (a := t) (k := fun _ => NM.L2.sortTy2 ops lo n f) (g := fun _ v => pure (T2.val v, none)) ?_ (Runs.pure _ _)
  unfold NM.L2.sortTy2; refine runs_rd ?_; (try dsimp only); rw [h, hf]; (try dsimp only)
  exact runs_lf h1 (runs_lf h2 (runs_lift (m := fun _ => internV (.sort l2)) (K0 := 0) fun _ _ => h3))

theorem runs_nf_lit {kd x t : Nat} (h : nodeRow fs n = some (.lit kd x)) (h1 : Runs (fun _ => NM.L2.litTyV2 kd x) fs t fs') :
    Runs (fun k => inferNode2 ops (leaf2 ops lo) k.1 (Ip k) (St k) n f) fs (.val t, none) fs' := by
  unfold inferNode2; refine runs_rd ?_; (try dsimp only); rw [h]; (try dsimp only)
  refine Runs.bind (a := t) (k := fun _ => NM.L2.litTy2 n) (g := fun _ v => pure (T2.val v, none)) (Runs.eq h1 fun _ => ?_) (Runs.pure _ _)
  unfold NM.L2.litTy2 NM.L2.litTyV2
  rw [read_bind, read_bind]; (try dsimp only); rw [h]; rfl

theorem runs_nf_node {g : Nat} {r : NRec} {p : T2 × Pend2} (h : nodeRow fs n = some r) (hr : StepRow r) (h0 : NM.L2.frFor f n fs = .ok (g, fs1))
    (h1 : Runs (fun k => memoF2 (getTyf2 (.node n g)) (putTyf2 (.node n g)) (St k n g)) fs1 p fs') : Runs (fun k => inferNode2 ops (leaf2 ops lo) k.1 (Ip k) (St k) n f) fs p fs' := by
  unfold inferNode2; refine runs_rd ?_; (try dsimp only); rw [h]
  cases r <;> first | exact hr.elim | exact runs_lf h0 h1

theorem runs_noOg {c : Nat × Nat → K T2} {t : T2} (h : Runs c fs t fs') : Runs (fun k => noOg2 (c k)) fs (t, none) fs' := h.bind (g := fun _ T => pure (T, none)) (Runs.pure _ _)

/-- The origin of a stored type is found at the trimmed frame. -/
theorem NodO.of {I : IdMap} {g : Nat} {r : NRec} {q : T2 × Pend2} (hk : EntOK I fs (.node n g, q)) (ht : TrimAt fs n f g) (ha : NM.assoc (.node n g) fs.c.t.tyf = some q) (hr : nodeRow fs n = some r) (hs : StepRow r) : NodO fs n f q where
  bv i h := by cases h.symm.trans hr; exact hs.elim
  ap _ _ _ _ := ⟨g, ht, ha⟩
  me _ _ _ := ⟨g, ht, ha⟩
  ot r' h _ h2 := by
    cases h.symm.trans hr
    have q1 := hk.pend
    cases e : q.2 with
    | none => rfl
    | some p =>
      dsimp only at q1
      rw [e] at q1
      obtain ⟨-, -, -, a, b, c, h3⟩ := q1
      exact absurd (Option.some.inj (h.symm.trans h3)) (h2 a b c)

/-- **The value of a constant's node** is a constant row. -/
theorem evals_const {v c ls : Nat} {fr : FRec} (h : Evals ops false n f fs v fs') (hops : ops.OK) (hwf : fs.WF) (hc : fs.COK) (hf : fs.frames[f]? = some fr) (hn : nodeRow fs n = some (.const c ls)) :
    ∃ c' ls', fs'.vals[v]? = some (.const c' ls') := by
  obtain ⟨-, hwf', -, h0, hv, q⟩ := h.facts hops hwf hc hf
  obtain ⟨e, he⟩ : ∃ e, fs.nodes[n]? = some e := by
    cases he : fs.nodes[n]? with
    | none => unfold NM.L2.nodeRow at hn; rw [he] at hn; cases hn
    | some e => exact ⟨e, rfl⟩
  have hr : e.row = .const c ls := by unfold NM.L2.nodeRow at hn; rw [he] at hn; exact Option.some.inj hn
  rw [NM.L2.absN_eq (a := fs.atoms) (hwf.nodes.kids n e he) he, hr] at q
  simp only [NM.L2.absNRow, NM.eval, Option.some.injEq] at q
  obtain ⟨r, hr'⟩ := NM.L2.get_of_lt hv
  have hk := NM.L2.kind_abs hwf' hr'
  rw [← q] at hk
  obtain ⟨c', ls', rfl⟩ := NM.L2.row_const_of_kind hk.symm
  exact ⟨c', ls', hr'⟩

/-- A leaf's type has no origin. -/
theorem NodO.leaf {r : NRec} {t : T2} (hr : nodeRow fs n = some r) (h1 : ∀ i, r ≠ .bvar i) (h2 : ¬ StepRow r) : NodO fs n f (t, none) where
  bv i h := absurd (Option.some.inj (hr.symm.trans h)) (h1 i)
  ap a b c h := absurd (by rw [Option.some.inj (hr.symm.trans h)]; trivial) h2
  ot _ _ _ _ := rfl
  me r' h h' := absurd (by rw [Option.some.inj (hr.symm.trans h)]; exact h') h2
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {Tf : List Ent → RestSvc σ (lvlSvc hctx hD hX slot S).A} {Th : W → RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State} {c : Lsp} {N : Nat} {Cv : Nat × Nat → Nat → Nat → K Bool} {InN : Nat × Nat → Nat → Nat → K (T2 × Pend2)} {InP : Nat × Nat → Nat → K (T2 × Pend2)}
  {Ck : Nat × Nat → T2 → Nat → K Bool} {Wh Iv : Nat × Nat → Nat → K Nat} {Sx : Nat → NM.L2.Steps} {cmp : LvlCmp} {Lp : Nat → Nat} {Rl : Nat → W}

/-- **`infer_val_full_x`**, with the origin. -/
def InVAt (T : RestSvc σ (lvlSvc hctx hD hX slot S).A) (InP : Nat × Nat → Nat → K (T2 × Pend2)) (nn N : Nat) : Prop :=
  ∀ (c : Lsp) (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (v : Nat), s.clock < N → EPre (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s I fs → VOK fs v →
    wp (Fd C Nm.prog (nm [105, 110, 102, 101, 114, 95, 118, 97, 108, 95, 102, 117, 108, 108, 95, 120]) [I.V v]) (fun x s' =>
      ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs (fun q fs' I' => Runs (fun i => InP i v) fs q fs' ∧ TyR I' fs' q.1 ∧ x = tyW I' q.1 ∧ SubjP fs' v q) s') X s

/-- **What `infer` calls at the full grade**, with less fuel, and the tables it uses. -/
structure FulCtx (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (S : SPar) (Tf : List Ent → RestSvc σ (lvlSvc hctx hD hX slot S).A)
    (Th : W → RestSvc σ (lvlSvc hctx hD hX slot S).A) (nn : Nat) (Cv : Nat × Nat → Nat → Nat → K Bool) (InN : Nat × Nat → Nat → Nat → K (T2 × Pend2)) (InP : Nat × Nat → Nat → K (T2 × Pend2)) (Ck : Nat × Nat → T2 → Nat → K Bool)
    (Wh Iv : Nat × Nat → Nat → K Nat) (Sx : Nat → NM.L2.Steps) (cmp : LvlCmp) (Lp : Nat → Nat) (Rl : Nat → W) (N : Nat) : Prop where
  chk : ChkCtx hctx hD hX slot S (Tf []) nn Cv (fun i => dropN2 (InN i)) Ck N
  inn : InNAt (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) (Tf []) InN nn N
  inv : InVAt (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) (Tf []) InP nn N
  wn : ∀ c, WnAt (lvlSvc hctx hD hX slot S) ((Tf []).withLsp c) Sx nn N
  iop : ∀ c, IoPAt (lvlSvc hctx hD hX slot S) ((Tf []).withLsp c) Iv nn N
  wh : ∀ i v, Wh i v = whnf2 (lvlOps slot) (Sx i.1) i.2 v
  /-- the grade is the full one -/
  grade : Tf [] = Th 0
  ty : TyIn C Th
  leq : ∀ c, LeqIn C ((Tf []).withLsp c)
  ct : ∀ c, CtIn hctx hD hX slot S Lp Rl ((Tf []).withLsp c) nn
  cfg : ∀ c, CfgIn C ((Tf []).withLsp c)
  sub : SubIn C (Tf [])
  lsp : ∀ e, LspFree (Tf e)
  fy : FyIn C Tf
  cmpOk : cmp.OK
  one : ∀ s, X (nm [69, 114, 114]) 1 s

/-- **`infer_val`** at the full grade. -/
theorem infer_valF_wp (H : FulCtx hctx hD hX slot S Tf Th nn Cv InN InP Ck Wh Iv Sx cmp Lp Rl N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) ((Tf []).withLsp c) nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    wp (Fd C Nm.prog (nm [105, 110, 102, 101, 114, 95, 118, 97, 108]) [I.V v]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) ((Tf []).withLsp c) nn ty b s.mem s.ffi I fs
      (fun q fs' I' => Runs (fun i => InP i v) fs q fs' ∧ TyR I' fs' q.1 ∧ x = tyW I' q.1 ∧ SubjP fs' v q) s') X s := by
  have hg : ld64 C s.mem 68719477808 = some 0 := by
    have h' := h
    rw [H.grade] at h'
    exact h'.chp (T := fun ch => (Th ch).withLsp c) H.ty.withLsp
  unfold Fd; rw [Nm.F_infer_val hctx]
  show wp (Nm.l_infer_val C (I.V v)) _ _ _
  dsimp only [Nm.l_infer_val, Nm.s_infer_val]
  exact wp_ev (a := 0) (by exact hg) (wp_ite (fun _ => wp_retS (wp_callC (N := N) hN (fun hc => H.inv _ _ _ _ _ _ v hc h.dec hv) fun x s' _ q => wp_pure q)) fun q => absurd rfl q)

/-- `infer`'s model at the full grade. -/
noncomputable def infFM (slot : Nat → Nat → Nat) (cmp : LvlCmp) (Wh Iv : Nat × Nat → Nat → K Nat) (InN : Nat × Nat → Nat → Nat → K (T2 × Pend2)) (InP : Nat × Nat → Nat → K (T2 × Pend2)) (Ck : Nat × Nat → T2 → Nat → K Bool)
    (n f : Nat) (k : Nat × Nat) : K (T2 × Pend2) :=
  inferNode2 (lvlOps slot) (leaf2 (lvlOps slot) lvlLo) k.1 (InP k) (nodeStep2 (lvlOps slot) lvlLo k.1 (Wh k) (InN k) (Ck k) (fun n f => projFM slot cmp Wh Iv InN n f k)) n f

theorem Fd_infer_app (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 102, 101, 114, 95, 97, 112, 112]) [a0, a1, a2] = Nm.l_infer_app C a0 a1 a2 := by
  unfold Fd; rw [Nm.F_infer_app h]; rfl

/-- A new type without origin can be stored. -/
theorem PendE.none' {k : TKey} {t : T2} : PendE fs k (t, none) [] := by
  cases h : NM.assoc k fs.c.t.tyf with
  | none => exact .inl ⟨h, .inr ⟨rfl, rfl⟩⟩
  | some q => exact .inr ⟨⟨q, h⟩, rfl⟩

set_option maxHeartbeats 8000000 in
/-- **`infer(n, env, 1)`** is the model's `inferNode2`, and the origin of the type is where the program looks for it. -/
theorem infer1_wp (H : FulCtx hctx hD hX slot S Tf Th nn Cv InN InP Ck Wh Iv Sx cmp Lp Rl N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) ((Tf []).withLsp c) nn ty b s I fs) {n f : Nat} {fr : FRec} (hn : n < nn)
    (hf : fs.frames[f]? = some fr) :
    wp (Fd C Nm.prog (nm [105, 110, 102, 101, 114]) [I.N n, I.F f, 1]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) ((Tf []).withLsp c) nn ty b s.mem s.ffi I fs
      (fun q fs' I' => Runs (infFM slot cmp Wh Iv InN InP Ck n f) fs q fs' ∧ TyR I' fs' q.1 ∧ x = tyW I' q.1 ∧ NodO fs' n f q) s') X s := by
  have hops := lvlOps_ok slot
  have hV := H.chk.env
  have hE := H.chk.ev
  have hX' := h.evc.hX
  have hTl : FyIn C fun e => (Tf e).withLsp c := H.fy.withLsp
  obtain ⟨e, he, heD, hrw, -, hat⟩ := h.node hn
  have hfl : f < fs.frames.size := (Array.getElem?_eq_some_iff.mp hf).1
  obtain ⟨cells, hq, -⟩ := id h.far
  obtain ⟨SS, FF, hM⟩ := hq.evm.mach
  unfold Fd; rw [Nm.F_infer hctx]
  show wp (Nm.l_infer C (I.N n) (I.F f) 1) _ _ _
  dsimp only [Nm.l_infer, Nm.s_infer]
  have main : ∀ t : W, ld8 C s.mem (I.N n <<< (4 : Nat) + 12) = some t → ((∃ a x hd, e.row = .app a x hd ∧ t = 4) ∨ (∃ a x, e.row = .lam a x ∧ t = 5) ∨ (∃ a x, e.row = .pi a x ∧ t = 6) ∨
      (∃ a x hd, e.row = .letE a x hd ∧ t = 7) ∨ ∃ a x c, e.row = .proj a x c ∧ t = 12) → wp (Nm.s_infer C (I.N n) (I.F f) 1).1 (fun x s' => ERes (lvlSvc hctx hD hX slot S) ((Tf []).withLsp c) nn ty b s.mem s.ffi I fs
      (fun q fs' I' => Runs (infFM slot cmp Wh Iv InN InP Ck n f) fs q fs' ∧ TyR I' fs' q.1 ∧ x = tyW I' q.1 ∧ NodO fs' n f q) s') X s := by
    intro t ht hrow
    have ht' : t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 12 := by
      rcases hrow with ⟨_, _, _, _, q⟩ | ⟨_, _, _, q⟩ | ⟨_, _, _, q⟩ | ⟨_, _, _, _, q⟩ | ⟨_, _, _, _, q⟩ <;> simp [q]
    have hstep : StepRow e.row := by
      rcases hrow with ⟨_, _, _, q, _⟩ | ⟨_, _, q, _⟩ | ⟨_, _, q, _⟩ | ⟨_, _, _, q, _⟩ | ⟨_, _, _, q, _⟩ <;> rw [q] <;> trivial
    dsimp only [Nm.s_infer]
    refine wp_ev (a := t) (by exact ht) (wp_retS (wp_seqS (wp_ite (fun q => absurd (show t ≤ 3 from q) (by rcases ht' with rfl | rfl | rfl | rfl | rfl <;> decide)) fun _ => wp_pure ?_)))
    refine wp_seqI (fun vs s' => s = s' ∧ vs = [t, I.N n <<< (4 : Nat), I.N n, I.F f, 1]) (wp_ite (fun q => wp_ite (fun q' => ?_) fun _ => wp_pure ⟨rfl, rfl⟩) fun _ => wp_pure ⟨rfl, rfl⟩) ?_
    · have q : 8 ≤ t := q
      have q' : t ≠ 12 := q'
      rcases ht' with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd q (by decide) | exact absurd rfl q'
    rintro _ _ ⟨rfl, rfl⟩
    refine wp_callC (N := N) hN (fun _ => fr_for_eng hV h.dec hf hn) ?_
    rintro _ s1 hc1 ⟨g, fs1, I1, ty1, ⟨⟨e1, fr1, hg⟩, rfl⟩, st1⟩
    have hgl : g < fs1.frames.size := (Array.getElem?_eq_some_iff.mp hg).1
    have eN : I.N = I1.N := st1.ext.N.symm
    have he1 : fs1.nodes[n]? = some e := by rw [st1.nodes]; exact he
    have hns : n < fs1.nodes.size := (Array.getElem?_eq_some_iff.mp he1).1
    have hrow1 : nodeRow fs1 n = some e.row := by unfold NM.L2.nodeRow; rw [he1]; rfl
    have htr : TrimAt fs1 n f g := TrimAt.of h.wf he hf e1
    have hty1 := (hTl.get st1.pre.tab).node n g hns hgl
    refine wp_popS (wp_seqI (fun vs s' => vs = 0 :: ifL I1 n g t (I.F f) ∧ s'.clock ≤ N ∧ s'.mem = s1.mem ∧ s'.ffi = s1.ffi ∧ NM.assoc (.node n g) fs1.c.t.tyf = none)
      (wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => ?_) ?_)
    · show wp (ifHit C (I1.F g) [t, I.N n <<< (4 : Nat), I.N n, I.F f, 1]) _ _ _
      refine ifHit_wp st1.pre hns hgl (by rw [← eN]; rfl) (fun s2 m1 m2 m3 h0 => ?_) fun s2 m1 m2 m3 h0 => ?_
      · refine ⟨by rw [eN]; rfl, Nat.le_trans m3 hc1, m1, m2, ?_⟩
        rw [hty1] at h0
        cases ha : NM.assoc (.node n g) fs1.c.t.tyf with
        | none => rfl
        | some q =>
          rw [ha] at h0
          exact absurd h0 (st1.pre.tyw32 ((hTl.get st1.pre.tab).kok _ (NM.assoc_mem ha)).ty).2
      · rw [hty1] at h0 ⊢
        cases ha : NM.assoc (.node n g) fs1.c.t.tyf with
        | none => rw [ha] at h0; exact absurd rfl h0
        | some q =>
          have hk := (hTl.get st1.pre.tab).kok _ (NM.assoc_mem ha)
          exact ⟨q, fs1, I1, ty1, ⟨runs_nf_node heD hstep e1 (runs_tyf_hit ha), hk.ty, rfl, NodO.of hk htr ha hrow1 hstep⟩, st1.at m1 m2⟩
    rintro _ s2 ⟨rfl, hc2, m1, m2, hmiss⟩
    have st2 := st1.at (s' := s2) m1 m2
    have h2 := st2.pre
    refine wp_seqI (fun vs s' => ∃ q e' fs3 I3 ty3, vs = tyW I3 q.1 :: ifL I1 n g t (I.F f) ∧ s'.clock ≤ N ∧ EntOK I3 fs3 (.node n g, q) ∧ PendE fs3 (.node n g) q e' ∧
      EStep (lvlSvc hctx hD hX slot S) ((Tf e').withLsp c) nn ty1 b s2.mem s2.ffi I1 fs1 ty3 s' I3 fs3 ∧
      Runs (fun k => nodeStep2 (lvlOps slot) lvlLo k.1 (Wh k) (InN k) (Ck k) (fun n f => projFM slot cmp Wh Iv InN n f k) n g) fs1 q fs3) ?_ ?_
    · -- the arms without an origin
      have arm : ∀ {c' : Nat × Nat → K (T2 × Pend2)}, (∀ {r fs3}, Runs c' fs1 r fs3 → Runs (fun k => nodeStep2 (lvlOps slot) lvlLo k.1 (Wh k) (InN k) (Ck k) (fun n f => projFM slot cmp Wh Iv InN n f k) n g) fs1 r fs3) →
          ∀ q fs' I' ty' s', s'.clock ≤ N → Runs c' fs1 (q, none) fs' → TyR I' fs' q → EStep (lvlSvc hctx hD hX slot S) ((Tf []).withLsp c) nn ty1 b s2.mem s2.ffi I1 fs1 ty' s' I' fs' →
          ∃ q' e' fs3 I3 ty3, tyW I' q :: ifL I1 n g t (I.F f) = tyW I3 q'.1 :: ifL I1 n g t (I.F f) ∧ s'.clock ≤ N ∧ EntOK I3 fs3 (.node n g, q') ∧ PendE fs3 (.node n g) q' e' ∧
            EStep (lvlSvc hctx hD hX slot S) ((Tf e').withLsp c) nn ty1 b s2.mem s2.ffi I1 fs1 ty3 s' I3 fs3 ∧
            Runs (fun k => nodeStep2 (lvlOps slot) lvlLo k.1 (Wh k) (InN k) (Ck k) (fun n f => projFM slot cmp Wh Iv InN n f k) n g) fs1 q' fs3 := fun {c'} hc' q fs' I' ty' s' hc r1 r2 r3 =>
        ⟨(q, none), [], fs', I', ty', rfl, hc, ⟨⟨by rw [r3.nodes]; exact hns, (Array.getElem?_eq_some_iff.mp (r3.le.frames g fr1 hg)).1⟩, r2, trivial⟩, PendE.none', r3, hc' r1⟩
      rcases hrow with ⟨a, x, hd, q, rfl⟩ | ⟨a, x, q, rfl⟩ | ⟨a, x, q, rfl⟩ | ⟨a, x, hd, q, rfl⟩ | ⟨a, x, i, q, rfl⟩ <;> rw [q] at hrow1
      · refine wp_ite (fun _ => ?_) fun q => absurd rfl q
        show wp ((Fd C Nm.prog (nm [105, 110, 102, 101, 114, 95, 97, 112, 112]) [I1.N n, I1.F g, 1]).call _ _) _ _ _
        rw [Fd_infer_app hctx]
        refine wp_callC (N := N) hc2 (fun _ => infer_app_wp (s := s2.dec) H.chk H.inn H.wn H.wh (fun {g m φ I fs} hj => by rw [H.grade] at hj; exact (H.ty.get hj).chp) H.sub H.lsp H.fy (Nat.le_trans (Nat.sub_le _ _) hc2) h2.dec hn hg ⟨a, x, hd, hrow1⟩) ?_
        rintro _ s3 hc3 ⟨q, e', fs3, I3, ty3, r1, r2, rfl, r3, r4⟩
        refine wp_pure ⟨q, e', fs3, I3, ty3, rfl, hc3, r2, r3, r4, ?_⟩
        unfold nodeStep2; refine runs_rd ?_; rw [hrow1]; exact r1
      · refine wp_ite (fun q => absurd (show (5 : W) = 4 from q) (by decide)) fun _ => wp_ite (fun _ => ?_) fun q => absurd rfl q
        show wp (ifLam C (0 :: ifL I1 n g 5 (I.F f))) _ _ _
        exact ifLam_wp H.chk (H.wn c) H.wh h2 hc2 hn hrow1 hg fun q fs' I' ty' s' hc r1 r2 r3 => arm (c' := fun k => noOg2 (inferLam2 (lvlOps slot) k.1 (Wh k) (dropN2 (InN k)) n a x g)) (fun r => by
          unfold nodeStep2; refine runs_rd ?_; rw [hrow1]; exact r) q fs' I' ty' s' hc (runs_noOg r1) r2 r3
      · refine wp_ite (fun q => absurd (show (6 : W) = 4 from q) (by decide)) fun _ => wp_ite (fun q => absurd (show (6 : W) = 5 from q) (by decide)) fun _ => wp_ite (fun _ => ?_) fun q => absurd rfl q
        show wp (ifPi C (0 :: ifL I1 n g 6 (I.F f))) _ _ _
        exact ifPi_wp H.chk (H.wn c) H.wh h2 hc2 hn hrow1 hg fun q fs' I' ty' s' hc r1 r2 r3 => arm (c' := fun k => noOg2 (inferPi2 (lvlOps slot) lvlLo k.1 (Wh k) (dropN2 (InN k)) a x g)) (fun r => by
          unfold nodeStep2; refine runs_rd ?_; rw [hrow1]; exact r) q fs' I' ty' s' hc (runs_noOg r1) r2 r3
      · refine wp_ite (fun q => absurd (show (7 : W) = 4 from q) (by decide)) fun _ => wp_ite (fun q => absurd (show (7 : W) = 5 from q) (by decide)) fun _ =>
          wp_ite (fun q => absurd (show (7 : W) = 6 from q) (by decide)) fun _ => wp_ite (fun _ => ?_) fun q => absurd rfl q
        show wp (ifLet C (0 :: ifL I1 n g 7 (I.F f))) _ _ _
        exact ifLet_wp H.chk (H.wn c) H.wh h2 hc2 hn hrow1 hg fun q fs' I' ty' s' hc r1 r2 r3 => arm (c' := fun k => noOg2 (inferLet2 (lvlOps slot) k.1 (Wh k) (dropN2 (InN k)) (Ck k) a x hd g)) (fun r => by
          unfold nodeStep2; refine runs_rd ?_; rw [hrow1]; exact r) q fs' I' ty' s' hc (runs_noOg r1) r2 r3
      · refine wp_ite (fun q => absurd (show (12 : W) = 4 from q) (by decide)) fun _ => wp_ite (fun q => absurd (show (12 : W) = 5 from q) (by decide)) fun _ =>
          wp_ite (fun q => absurd (show (12 : W) = 6 from q) (by decide)) fun _ => wp_ite (fun q => absurd (show (12 : W) = 7 from q) (by decide)) fun _ => ?_
        show wp (ifProj C (0 :: ifL I1 n g 12 (I.F f))) _ _ _
        exact ifProj_wp (Tc := fun ch => (Th ch).withLsp c) (ch := 0) H.chk H.cmpOk H.one (by rw [H.grade]) H.ty.withLsp (H.leq c) (H.ct c) (H.iop c) (H.wn c) H.wh h2 hc2 hn hrow1 hg fun q fs' I' ty' s' hc r1 r2 r3 =>
          arm (c' := fun k => projFM slot cmp Wh Iv InN n g k) (fun r => by unfold nodeStep2; refine runs_rd ?_; rw [hrow1]; exact r) q fs' I' ty' s' hc r1 r2 r3
    rintro _ s3 ⟨q, e', fs3, I3, ty3, rfl, hc3, hent, hpe, st3, run⟩
    -- the store
    have eF3 : I3.F g = I1.F g := st3.ext.F g hgl
    have eN3 : I3.N = I1.N := st3.ext.N
    have fin : ∀ {q' : T2 × Pend2} {s4 : St σ} {ty4 : Gh}, (NM.assoc (.node n g) fs3.c.t.tyf).getD q = q' → EStep (lvlSvc hctx hD hX slot S) ((Tf []).withLsp c) nn ty3 b s3.mem s3.ffi I3 fs3 ty4 s4 I3 (setT (addTf (.node n g) q') fs3) →
        ERes (lvlSvc hctx hD hX slot S) ((Tf []).withLsp c) nn ty b s.mem s.ffi I fs (fun p fs' I' => Runs (infFM slot cmp Wh Iv InN InP Ck n f) fs p fs' ∧ TyR I' fs' p.1 ∧ tyW I3 q'.1 = tyW I' p.1 ∧ NodO fs' n f p) s4 := by
      intro q' s4 ty4 hq' st4
      have hst := (st2.trans' st3).trans' st4
      have ha : NM.assoc (.node n g) (setT (addTf (.node n g) q') fs3).c.t.tyf = some q' := (assoc_consE (x := .node n g)).trans (ite_eq_left rfl)
      have hk := (hTl.get hst.pre.tab).kok _ (NM.assoc_mem ha)
      exact ⟨q', _, I3, ty4, ⟨runs_nf_node heD hstep e1 (runs_tyf_new hmiss run hq'), hk.ty, rfl, NodO.of hk ((htr.up st3.le st3.nodes).up st4.le st4.nodes) ha (nodeRow_le (st3.le.trans st4.le) hrow1) hstep⟩, hst⟩
    refine wp_seqI (fun vs s' => ERes (lvlSvc hctx hD hX slot S) ((Tf []).withLsp c) nn ty b s.mem s.ffi I fs (fun p fs' I' => Runs (infFM slot cmp Wh Iv InN InP Ck n f) fs p fs' ∧ TyR I' fs' p.1 ∧ vs.getD 0 0 = tyW I' p.1 ∧ NodO fs' n f p) s')
      (wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => ?_) fun _ _ q => wp_pure q
    refine tyf_put_wp (T := fun e => (Tf e).withLsp c) (e := e') hV hTl st3.pre hent hpe (x := tyW I3 q.1 :: ifL I1 n g t (I.F f)) rfl (by rw [eF3, eN3]; rfl) (by rw [eF3]; rfl) (by rw [eN3]; rfl) (fun s4 ty4 h0 st4 => ?_) fun s4 ty4 q' h0 st4 => ?_
    · exact fin (by rw [h0]; rfl) st4
    · exact fin (by rw [h0]; rfl) st4
  cases hrow : e.row with
  | app a x hd => rw [hrow] at hrw; exact main 4 hrw.1 (.inl ⟨a, x, hd, hrow, rfl⟩)
  | lam a x => rw [hrow] at hrw; exact main 5 hrw.1 (.inr (.inl ⟨a, x, hrow, rfl⟩))
  | pi a x => rw [hrow] at hrw; exact main 6 hrw.1 (.inr (.inr (.inl ⟨a, x, hrow, rfl⟩)))
  | letE a x hd => rw [hrow] at hrw; exact main 7 hrw.1 (.inr (.inr (.inr (.inl ⟨a, x, hd, hrow, rfl⟩))))
  | proj a x c => rw [hrow] at hrw; exact main 12 hrw.1 (.inr (.inr (.inr (.inr ⟨a, x, c, hrow, rfl⟩))))
  | bvar i =>
    rw [hrow] at hrw heD
    obtain ⟨t1, t2, t3⟩ := hrw
    refine wp_ev (a := 1) (by exact t1) (wp_retS (wp_seqS (wp_ite (fun _ => wp_seqS (wp_ite (fun _ => ?_) fun q => absurd rfl q)) fun q => absurd (show (1 : W) ≤ 3 by decide) q)))
    refine wp_ev (a := nw i) (by exact t2) (wp_callC (N := N) hN (fun _ => fr_lookup_wp (s := s.dec) hM hq.evm.far hf (nw i)) ?_)
    rintro _ s1 hc1 ⟨m1, m2, rfl⟩
    rw [nw_toNat t3]
    refine wp_ite (fun _ => wp_throw (hX' _ _)) fun h0 => ?_
    have st1 := (EStep.refl h).at (s' := s1) m1 m2
    have hv0 : frLookup fs f i ≠ 0 := fun q => h0 (by rw [q]; exact h.v0)
    have hv : VOK fs (frLookup fs f i) := by
      rcases frLookup_mem hf i with q | q
      · exact absurd q hv0
      · exact ⟨Nat.pos_of_ne_zero hv0, (h.wf.frames f fr hf).2 _ q⟩
    refine wp_popS (wp_callC (N := N) hc1 (fun _ => infer_valF_wp H (by exact Nat.le_trans (Nat.sub_le _ _) hc1) st1.pre.dec hv) ?_)
    rintro _ s2 hc2 ⟨r, fs2, I2, ty2, ⟨a2, hr, rfl, ho⟩, st2⟩
    have hl : frLookup fs2 f i = frLookup fs f i := by unfold NM.L2.frLookup NM.L2.kidsF; rw [st2.le.frames f fr hf, hf]
    have hr2 := nodeRow_le st2.le heD
    refine wp_pure ⟨r, fs2, I2, ty2, ⟨runs_nf_bvar heD hv0 a2, hr, rfl, ⟨fun j hj => ?_, fun _ _ _ hj => ?_, fun r' hj h1 => ?_, fun r' hj h1 => by cases hr2.symm.trans hj; exact h1.elim⟩⟩, st1.trans st2⟩
    · cases hr2.symm.trans hj
      rw [hl]
      exact ⟨⟨hv.1, st2.le.vlt hv.2⟩, ho⟩
    · cases hr2.symm.trans hj
    · cases hr2.symm.trans hj; exact absurd rfl (h1 i)
  | sort l =>
    rw [hrow] at hrw heD hat
    obtain ⟨t1, t2, -, -⟩ := hrw
    refine wp_ev (a := 2) (by exact t1) (wp_retS (wp_seqS (wp_ite (fun _ => wp_seqS (wp_ite (fun q => absurd (show (2 : W) = 1 from q) (by decide)) fun _ => wp_pure ?_)) fun q => absurd (show (2 : W) ≤ 3 by decide) q)))
    refine wp_seqS (wp_ite (fun _ => ?_) fun q => absurd rfl q)
    refine wp_ev (a := nw l) (by exact t2) (wp_ev (a := nw fr.inst) (by exact (hq.evm.inst hf).1) (wp_callC (N := N) hN (fun _ => linst_eng hops hV h.dec hat (h.wf.frames f fr hf).1) ?_))
    rintro _ s1 hc1 ⟨l1, at1, ty1, a1, rfl, -, -, hl1, st1⟩
    refine wp_popS (wp_callC (N := N) hc1 (fun _ => lv_succ_eng hV st1.pre.dec hl1) ?_)
    rintro _ s2 hc2 ⟨l2, at2, ty2, a2, rfl, hl2, hl2', st2⟩
    refine wp_popS (wp_callC (N := N) hc2 (fun _ => mk_sort_eng hV st2.pre.dec hl2' hl2) ?_)
    rintro _ s3 hc3 ⟨r, fs3, I3, ty3, ⟨a3, hr, rfl⟩, st3⟩
    have st := (st1.trans st2).trans st3
    exact wp_pure ⟨(.val r, none), fs3, I3, ty3, ⟨runs_nf_sort heD hf (by unfold atomM; dsimp only; rw [a1]) a2 a3, hr, rfl, NodO.leaf (nodeRow_le st.le heD) (fun _ q => nomatch q) fun q => q.elim⟩, st⟩
  | const c0 ls =>
    rw [hrow] at hrw heD
    obtain ⟨t1, -⟩ := hrw
    refine wp_ev (a := 3) (by exact t1) (wp_retS (wp_seqS (wp_ite (fun _ => wp_seqS (wp_ite (fun q => absurd (show (3 : W) = 1 from q) (by decide)) fun _ => wp_pure ?_)) fun q => absurd (show (3 : W) ≤ 3 by decide) q)))
    refine wp_seqS (wp_ite (fun q => absurd (show (3 : W) = 2 from q) (by decide)) fun _ => wp_pure ?_)
    show wp ((Fd C Nm.prog (nm [101, 118, 97, 108]) [I.N n, I.F f]).call _ _) _ _ _
    rw [Fd_eval hctx]
    refine wp_callC (N := N) hN (fun _ => eval_eng hops hV hE h.dec hn hf) ?_
    rintro _ s1 hc1 ⟨v, fs1, I1, ty1, ⟨⟨a1, hv⟩, rfl⟩, st1⟩
    refine wp_popS (wp_callC (N := N) hc1 (fun _ => infer_valF_wp H (by exact Nat.le_trans (Nat.sub_le _ _) hc1) st1.pre.dec hv) ?_)
    rintro _ s2 hc2 ⟨r, fs2, I2, ty2, ⟨a2, hr, rfl, ho⟩, st2⟩
    have st := st1.trans st2
    have hr2 := nodeRow_le st.le heD
    refine wp_pure ⟨r, fs2, I2, ty2, ⟨runs_nf_const heD a1 a2, hr, rfl, ⟨fun j hj => ?_, fun _ _ _ hj => ?_, fun r' hj _ _ => ?_, fun r' hj h1 => by cases (nodeRow_le st.le heD).symm.trans hj; exact h1.elim⟩⟩, st⟩
    · cases hr2.symm.trans hj
    · cases hr2.symm.trans hj
    · obtain ⟨c', ls', hv1⟩ := evals_const a1 hops h.wf h.cok hf heD
      have hv2 := st2.le.vals _ _ hv1
      cases ho with
      | none h => exact h
      | app _ _ hr0 _ => cases hv2.symm.trans hr0
      | thunk _ _ _ _ _ _ hr0 _ _ _ => cases hv2.symm.trans hr0
  | lit k x =>
    rw [hrow] at hrw heD hat
    obtain ⟨t1, -⟩ := hrw
    have hl : fs.atoms.litR k x := hat
    have hG : CfgIn C ((Tf []).withLsp c) := H.cfg c
    have hKc := (H.ct c).rd
    obtain ⟨_, _, _, _, _, _, _, _, -, -, h3⟩ := h.rep.2.2
    have leaf : ∀ {t : Nat} {fs' : State} {I' : IdMap} {ty' : Gh} {s' : St σ}, EStep (lvlSvc hctx hD hX slot S) ((Tf []).withLsp c) nn ty b s.mem s.ffi I fs ty' s' I' fs' → Runs (fun _ => NM.L2.litTyV2 k x) fs t fs' → VOK fs' t →
        ERes (lvlSvc hctx hD hX slot S) ((Tf []).withLsp c) nn ty b s.mem s.ffi I fs (fun q fs' I'' => Runs (infFM slot cmp Wh Iv InN InP Ck n f) fs q fs' ∧ TyR I'' fs' q.1 ∧ I'.V t = tyW I'' q.1 ∧ NodO fs' n f q) s' := fun {t fs' I' ty' s'} st r hv =>
      ⟨(.val t, none), fs', I', ty', ⟨runs_nf_lit heD r, hv, rfl, NodO.leaf (nodeRow_le st.le heD) (fun _ q => nomatch q) fun q => q.elim⟩, st⟩
    have num : ∀ {m : Nat}, (k = 2 ∨ k = 3) → fs.atoms.lit k x = .natVal m → wp (Nm.s_infer C (I.N n) (I.F f) 1).1 (fun x s' => ERes (lvlSvc hctx hD hX slot S) ((Tf []).withLsp c) nn ty b s.mem s.ffi I fs
      (fun q fs' I' => Runs (infFM slot cmp Wh Iv InN InP Ck n f) fs q fs' ∧ TyR I' fs' q.1 ∧ x = tyW I' q.1 ∧ NodO fs' n f q) s') X s := fun {m} hk e => by
      dsimp only [Nm.s_infer]
      refine wp_ev (a := nw (k + 6)) (by exact t1) (wp_retS (wp_seqS (wp_ite (fun q => absurd (show nw (k + 6) ≤ 3 from q) (by rcases hk with rfl | rfl <;> decide)) fun _ => wp_pure ?_)))
      refine wp_seqS (wp_ite (fun _ =>
        wp_ite (fun _ => wp_ite (fun _ => ?_) fun q => absurd (show nw (k + 6) ≤ 9 by rcases hk with rfl | rfl <;> decide) q) fun q => absurd (show nw (k + 6) ≠ 12 by rcases hk with rfl | rfl <;> decide) q)
        fun q => absurd (show 8 ≤ nw (k + 6) by rcases hk with rfl | rfl <;> decide) q)
      refine wp_callC (N := N) hN (fun _ => nat_type_wp hV hG h.dec) ?_
      rintro _ s1 _ ⟨t, fs', I', ty', ⟨p1, p2, p3, rfl⟩, st⟩
      exact wp_pure (leaf st (runs_litTy e (Runs.eq (runs_lift (m := fun _ => internV (.const fs.cfg.natTy 0)) (K0 := 0) fun _ _ => p2) fun _ => by dsimp only [litTyG]; rw [ite_eq_left p1])) p3)
    rcases h3.oth k x hl with rfl | rfl | rfl | rfl
    · exact num (.inl rfl) (h3.natV x ((h3.nat x).mp hl))
    · obtain ⟨x0, x1⟩ := (h3.big x).mp hl
      exact num (.inr rfl) (h3.bigV x x0 x1)
    · obtain ⟨⟨x0, x1⟩, x2⟩ := (h3.str x).mp hl
      obtain ⟨z, z1, -⟩ := h3.strV x x0 x1 x2
      refine wp_ev (a := 10) (by exact t1) (wp_retS (wp_seqS (wp_ite (fun q => absurd (show (10 : W) ≤ 3 from q) (by decide)) fun _ => wp_pure ?_)))
      refine wp_seqS (wp_ite (fun _ =>
        wp_ite (fun _ => wp_ite (fun q => absurd (show (10 : W) ≤ 9 from q) (by decide)) fun _ => wp_ite (fun _ => ?_) fun q => absurd rfl q) fun q => absurd (show (10 : W) ≠ 12 by decide) q)
        fun q => absurd (show (8 : W) ≤ 10 by decide) q)
      refine wp_callC (N := N) hN (fun _ => str_type_wp hV hG hKc h.dec) ?_
      rintro _ s1 _ ⟨t, fs', I', ty', ⟨p1, p2, p3, rfl⟩, st⟩
      exact wp_pure (leaf st (runs_litTy z1 (Runs.eq (runs_lift (m := fun _ => internV (.const fs.cfg.strTy 0)) (K0 := 0) fun _ _ => p2) fun _ => by dsimp only [litTyG]; rw [ite_eq_left p1])) p3)
    · obtain ⟨⟨x0, x1⟩, x2⟩ := (h3.byt x).mp hl
      obtain ⟨z, z1, -⟩ := h3.bytV x x0 x1 x2
      refine wp_ev (a := 11) (by exact t1) (wp_retS (wp_seqS (wp_ite (fun q => absurd (show (11 : W) ≤ 3 from q) (by decide)) fun _ => wp_pure ?_)))
      refine wp_seqS (wp_ite (fun _ =>
        wp_ite (fun _ => wp_ite (fun q => absurd (show (11 : W) ≤ 9 from q) (by decide)) fun _ => wp_ite (fun q => absurd (show (11 : W) = 10 from q) (by decide)) fun _ => ?_) fun q => absurd (show (11 : W) ≠ 12 by decide) q)
        fun q => absurd (show (8 : W) ≤ 11 by decide) q)
      refine wp_callC (N := N) hN (fun _ => bytes_type_wp hV hG hKc h.dec) ?_
      rintro _ s1 _ ⟨t, fs', I', ty', ⟨p1, p2, p3, rfl⟩, st⟩
      exact wp_pure (leaf st (runs_litTy z1 (Runs.eq (runs_lift (m := fun _ => internV (.const fs.cfg.bytesTy 0)) (K0 := 0) fun _ _ => p2) fun _ => by dsimp only [litTyG]; rw [ite_eq_left p1])) p3)
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.ifHit_wp
#print axioms ConPanqueque.Lift.Stores.infer_valF_wp
#print axioms ConPanqueque.Lift.Stores.infer1_wp
