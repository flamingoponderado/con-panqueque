import ConPanqueque.Lift.Trial.Eng

/-!
# Trial: application to values (`apply_all`)

**`apply_all_wp`**: `apply_all` is the model's `applyAll2`, given what `whnf_core` does (`WhAt`).
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ ne_of_toNat relName lo32_small)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open NM.L2 (FRec FCell AtomOps Atoms VRec NEnt K VOK rowD frMake mkApp2 peelLams2 betaTarget2 betaStep2 applyAll2 applyHead2 whnfCore2 forceThunk2)

variable {σ : Type}

theorem Fd_whnf_core (h : CtxOK C Nm.prog Nm.exns) (a0 : W) :
    Fd (σ := σ) C Nm.prog (nm [119, 104, 110, 102, 95, 99, 111, 114, 101]) [a0] = Nm.l_whnf_core C a0 := by
  unfold Fd; rw [Nm.F_whnf_core h]; rfl

/-! ### The model's side -/

theorem peelLams2_le (s : NM.L2.State) : ∀ (n b : Nat), (peelLams2 s n b).1 ≤ n ∧ ((peelLams2 s n b).1 = 0 → (peelLams2 s n b).2 = b)
  | 0, b => ⟨Nat.le_refl _, fun _ => rfl⟩
  | n + 1, b => by
    rw [peelLams2]
    split
    · split
      · exact ⟨Nat.succ_le_succ (peelLams2_le s n _).1, fun h => absurd h (Nat.succ_ne_zero _)⟩
      · exact ⟨Nat.zero_le _, fun _ => rfl⟩
    · exact ⟨Nat.zero_le _, fun _ => rfl⟩

theorem applyAll2_nil {ops : AtomOps} {St : NM.L2.Steps} (n f : Nat) : applyAll2 ops St n f [] = Pure.pure f := by
  cases n <;> rw [applyAll2]

/-- A round of the model. -/
theorem runs_cons {ops : AtomOps} {St : Nat → NM.L2.Steps} {f f2 a r : Nat} {rest : List Nat} {fs fs2 fs3 : NM.L2.State}
    (h1 : Runs (fun i => forceThunk2 (whnfCore2 ops (St i.1) i.2 true) f) fs f2 fs2)
    (h2 : Runs (fun i => applyHead2 ops i.2 (applyAll2 ops (St i.1) i.2) f2 a rest) fs2 r fs3) :
    Runs (fun i => applyAll2 ops (St i.1) i.2 f (a :: rest)) fs r fs3 := by
  refine Runs.succ ((h1.bind (g := fun i f' => applyHead2 ops i.2 (applyAll2 ops (St i.1) i.2) f' a rest) h2).eq fun n => ?_)
  rw [applyAll2]

theorem runs_force {ops : AtomOps} {St : Nat → NM.L2.Steps} {f f2 : Nat} {fs fs2 : NM.L2.State}
    (h : ((rowD fs f).kind = 9 ∧ Runs (fun i => whnfCore2 ops (St i.1) i.2 true f) fs f2 fs2) ∨ ((rowD fs f).kind ≠ 9 ∧ f2 = f ∧ fs2 = fs)) :
    Runs (fun i => forceThunk2 (whnfCore2 ops (St i.1) i.2 true) f) fs f2 fs2 := by
  unfold forceThunk2
  refine (Runs.read (fun s => (rowD s f).kind) fs).bind ?_
  rcases h with ⟨h1, h2⟩ | ⟨h1, rfl, rfl⟩
  · exact h2.eq fun n => by rw [ite_eq_left h1]
  · exact (Runs.pure _ _).eq fun n => by rw [ite_eq_right h1]

theorem runs_spine {ops : AtomOps} {cont : Nat × Nat → Nat → List Nat → K Nat} {f a v : Nat} {rest : List Nat} {fs fs2 : NM.L2.State}
    (hk : (rowD fs f).kind ≠ 5) (h : mkApp2 f (a :: rest) fs = .ok (v, fs2)) :
    Runs (fun i => applyHead2 ops i.2 (cont i) f a rest) fs v fs2 := by
  unfold applyHead2
  refine (Runs.read (fun s => (rowD s f).kind) fs).bind ?_
  refine Runs.eq (k := fun _ => NM.L2.K.snap >>= fun _ => NM.L2.K.lift (mkApp2 f (a :: rest))) ?_ fun n => by rw [ite_eq_right hk]
  refine Runs.bind (a := ()) (fs1 := fs) (Runs.mk0 (0) _ (fun _ _ _ _ => rfl)) (Runs.mk0 (0) [] (fun _ _ _ _ => ?_))
  show NM.L2.K.lift _ _ _ = _
  unfold NM.L2.K.lift; rw [h]

/-- One β round: what the program computes is `betaStep2`. -/
theorem runs_beta {ops : AtomOps} {St : Nat → NM.L2.Steps} {f a n fr r ty bn : Nat} {rest : List Nat} {e : NEnt} {fs fs1 fs2 fs3 : NM.L2.State} {g v : Nat}
    (hf : fs.vals[f]? = some (.lam n fr)) (hn : fs.nodes[n]? = some e) (hr : e.row = .lam ty bn)
    (h1 : frMake fr (betaTarget2 fs bn rest.length).2 (a :: rest.take (betaTarget2 fs bn rest.length).1) fs = .ok (g, fs1))
    (h2 : Evals ops true (betaTarget2 fs bn rest.length).2 g fs1 v fs2)
    (h3 : Runs (fun i => applyAll2 ops (St i.1) i.2 v (rest.drop (betaTarget2 fs bn rest.length).1)) fs2 r fs3) :
    Runs (fun i => applyHead2 ops i.2 (applyAll2 ops (St i.1) i.2) f a rest) fs r fs3 := by
  unfold applyHead2
  refine (Runs.read (fun s => (rowD s f).kind) fs).bind ?_
  have hk : (rowD fs f).kind = 5 := by rw [NM.L2.rowD_of hf]; rfl
  refine Runs.eq (k := fun i => NM.L2.K.hook (betaStep2 ops i.2 f a rest) >>= fun p => applyAll2 ops (St i.1) i.2 p.1 p.2) ?_ fun n => by rw [ite_eq_left hk]
  refine Runs.bind (a := (v, rest.drop (betaTarget2 fs bn rest.length).1)) (fs1 := fs2) ?_ h3
  obtain ⟨N, h2⟩ := h2
  refine (Runs.mk0 (N) [NM.L2.absOrg fs2] (fun i _ hk' _ => ?_))
  have : betaStep2 ops i.2 f a rest fs = .ok ((v, rest.drop (betaTarget2 fs bn rest.length).1), fs2) := by
    unfold betaStep2
    simp only [hf, hn, hr]
    refine NM.L2.ebind_ok.mpr ⟨_, h1, NM.L2.ebind_ok.mpr ⟨_, h2 i.2 hk', rfl⟩⟩
  show NM.L2.K.hook _ fs _ = _
  unfold NM.L2.K.hook
  rw [this]

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (Sx : Nat → NM.L2.Steps) (nn : Nat)

/-- **What `whnf_core` does** on runs with less than `N` clock units. -/
def WhAt (N : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (v : Nat), s.clock < N → EPre L T nn ty b s I fs → VOK fs v →
    wp (Nm.l_whnf_core C (I.V v)) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun r fs' I' => Runs (fun i => whnfCore2 ops (Sx i.1) i.2 true v) fs r fs' ∧ VOK fs' r ∧ x = I'.V r) s') X s
end

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A} {Sx : Nat → NM.L2.Steps}
  {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- The tag of a value, read, with the tests on it. -/
theorem EPre.tag (h : EPre L T nn ty b s I fs) {v : Nat} (hv : VOK fs v) : ∃ r t, fs.vals[v]? = some r ∧
    ld8 C s.mem (I.V v <<< (5 : Nat) + 20) = some t ∧ (t = 8 ↔ r.kind = 5) ∧ (t = 13 ↔ r.kind = 9) ∧ (t = 11 ↔ r.kind = 7) ∧
    (t = 12 ↔ r.kind = 8) ∧ (t < 11 ↔ NM.L2.redK r.kind = false) := by
  obtain ⟨cells, h, -⟩ := h.far
  obtain ⟨S, F, hM⟩ := h.evm.mach
  have hr : fs.vals[v]? = some (fs.vals[v]'hv.2) := Array.getElem?_eq_getElem hv.2
  obtain ⟨h1, h2⟩ := hM.vtagW hv.1 hr
  exact ⟨_, _, hr, h1, tagW_kind h2⟩

/-- **The nested binders**: the walk ends where `peelLams2` ends. -/
theorem peel_wp {R : List W} {Q : SR → St σ → Prop} {N bn m : Nat} (hN : s.clock ≤ N) (hnod : NodeRep C s.mem I nn fs.nodes) (hb : bn < nn) (hm : m + 1 < 2 ^ 63)
    (hQ : ∀ (s' : St σ) (b2 j : Nat), s'.mem = s.mem → s'.ffi = s.ffi → s'.clock ≤ N → b2 < nn → 1 ≤ j → j ≤ m + 1 → peelLams2 fs m bn = (j - 1, b2) →
      Q (.norm (BitVec.ofNat 64 (m + 1) :: I.N b2 :: BitVec.ofNat 64 j :: R)) s') :
    wp (PM.while (fun x1 _ => some (if x1.getD 2 0 < x1.getD 0 0 then 1 else 0))
      (fun x => PM.ev (fun s => ld8 C s.mem (x.getD 1 0 <<< (4 : Nat) + 12)) fun v =>
        (if v ≠ 5 then PM.pure (SR.brk x) else PM.pure (SR.norm x)).seqS fun x =>
          PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 1 0 <<< (4 : Nat) + 4)) fun v => PM.pure (SR.norm ((x.set 1 v).set 2 (x.getD 2 0 + 1))))
      (BitVec.ofNat 64 (m + 1) :: I.N bn :: 1 :: R)) Q X s := by
  refine wp_while (fun vs s' => ∃ (b2 j k : Nat), vs = BitVec.ofNat 64 (m + 1) :: I.N b2 :: BitVec.ofNat 64 j :: R ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧
    s'.clock ≤ N ∧ b2 < nn ∧ 1 ≤ j ∧ j + k = m + 1 ∧ peelLams2 fs m bn = ((peelLams2 fs k b2).1 + (j - 1), (peelLams2 fs k b2).2)) ?_
    ⟨bn, 1, m, rfl, rfl, rfl, hN, hb, Nat.le_refl _, by omega, rfl⟩
  rintro vs s' ⟨b2, j, k, rfl, e1, e2, e3, e4, e5, e6, e7⟩
  have nj : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat]; omega
  have nm' : (BitVec.ofNat 64 (m + 1)).toNat = m + 1 := by rw [BitVec.toNat_ofNat]; omega
  refine ⟨_, rfl, fun h0 => ?_, fun h0 => ?_⟩
  · have : ¬ BitVec.ofNat 64 j < BitVec.ofNat 64 (m + 1) := fun c => by
      have h0 : (if BitVec.ofNat 64 j < BitVec.ofNat 64 (m + 1) then (1 : W) else 0) = 0 := h0
      rw [ite_eq_left c] at h0; exact absurd h0 (by decide)
    rw [BitVec.lt_def, nj, nm'] at this
    obtain rfl : k = 0 := by omega
    exact hQ s' b2 j e1 e2 e3 e4 e5 (by omega) (by rw [e7]; simp only [peelLams2, Nat.zero_add])
  · have : BitVec.ofNat 64 j < BitVec.ofNat 64 (m + 1) := Decidable.byContradiction fun c => h0 (ite_eq_right c)
    rw [BitVec.lt_def, nj, nm'] at this
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hsz := hnod.sz
    obtain ⟨e, hn⟩ : ∃ e, fs.nodes[b2]? = some e := ⟨_, Array.getElem?_eq_getElem (by omega)⟩
    have hrow := (hnod.row b2 e hn).row
    have stop : (∀ ty b', e.row ≠ .lam ty b') → peelLams2 fs m bn = (j - 1, b2) := fun hne => by
      rw [e7, peelLams2]
      simp only [hn]
      cases hr : e.row with
      | lam ty b' => exact absurd hr (hne ty b')
      | _ => simp only [Nat.zero_add]
    have tg : ∃ t, ld8 C s.mem (I.N b2 <<< (4 : Nat) + 12) = some t ∧ (t = 5 ↔ ∃ ty b', e.row = .lam ty b') := by
      cases hr : e.row with
      | lam ty b' => rw [hr] at hrow; exact ⟨5, hrow.1, fun _ => ⟨_, _, rfl⟩, fun _ => rfl⟩
      | lit k x =>
        rw [hr] at hrow; refine ⟨_, hrow.1, fun q => ?_, fun ⟨_, _, q⟩ => nomatch q⟩
        have q := congrArg BitVec.toNat q
        rw [nw_toNat (by have := hrow.2.2.1; omega), show (5 : W).toNat = 5 from rfl] at q; omega
      | _ => rw [hr] at hrow; exact ⟨_, hrow.1, fun q => absurd q (by decide), fun ⟨_, _, q⟩ => nomatch q⟩
    obtain ⟨t, t1, t2⟩ := tg
    refine wp_ev (a := t) (by show ld8 C s'.mem _ = _; rw [e1]; exact t1) (wp_seqI (fun vs s'' => s'' = s'.dec ∧ vs = BitVec.ofNat 64 (m + 1) :: I.N b2 :: BitVec.ofNat 64 j :: R ∧ t = 5)
      (wp_ite (fun ht => wp_pure ?_) fun ht => wp_pure ⟨rfl, rfl, Decidable.byContradiction ht⟩) ?_)
    · exact (hQ s'.dec b2 j e1 e2 (Nat.le_trans (Nat.sub_le _ _) e3) e4 e5 (by omega) (stop fun ty b' q => ht (t2.mpr ⟨ty, b', q⟩)))
    · rintro vs s'' ⟨rfl, rfl, ht⟩
      obtain ⟨ty, b', hr⟩ := t2.mp ht
      rw [hr] at hrow
      obtain ⟨-, -, r3, -, r5⟩ := hrow
      refine wp_ev (a := I.N b') (by show ld32 C s'.mem _ = _; rw [e1]; exact r3) (wp_pure ⟨b', j + 1, k, ?_, e1, e2, Nat.le_trans (Nat.sub_le _ _) e3, r5, by omega, by omega, ?_⟩)
      · have : BitVec.ofNat 64 j + 1 = BitVec.ofNat 64 (j + 1) := by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, nj, BitVec.toNat_ofNat, show (1 : W).toNat = 1 from rfl]
        show BitVec.ofNat 64 (m + 1) :: I.N b' :: (BitVec.ofNat 64 j + 1) :: R = _
        rw [this]
      · rw [e7, peelLams2]; simp only [hn, hr]
        exact Prod.ext (by show _ + 1 + (j - 1) = _ + (j + 1 - 1); omega) rfl

/-- **A frame, then the body in it.** -/
theorem beta_body (hops : ops.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    (h : EPre L T nn ty b s I fs) {S : ValSt} {f n : Nat} {P : List Nat} {fr : FRec} (hf : fs.frames[f]? = some fr) (hn : n < nn)
    (hP : ∀ x ∈ P, x < fs.vals.size) {x : W} {s1 : St σ} (hg : FrGot C s I S nn fs ty (frMake f n P fs) x s1) {s1' : St σ} (hm : s1'.mem = s1.mem) (hφ : s1'.ffi = s1.ffi) :
    wp (Nm.l_evalw C (I.N n) x) (fun y s' => ERes L T nn ty b s.mem s.ffi I fs (fun v fs' I' =>
      (∃ g fs1, frMake f n P fs = .ok (g, fs1) ∧ Evals ops true n g fs1 v fs' ∧ VOK fs' v) ∧ y = I'.V v) s') X s1' := by
  obtain ⟨⟨cells, h1, h2⟩, h3, h4⟩ := h
  obtain ⟨e, he⟩ : ∃ e, fs.nodes[n]? = some e := ⟨_, Array.getElem?_eq_getElem (h1.evm.nod.sz ▸ hn)⟩
  obtain ⟨b1, g, fs1, I1, cells1, ⟨b2, rfl⟩, b4, b5, b6, b7, b8, b9, b10⟩ := EvM.frGot h1.evm hV.sep h1.top hg
  obtain ⟨hle1, hwf1, ⟨fr1, hf1⟩, -, -⟩ := NM.L2.frMake_spec h1.wf he hf hP b2
  have hc1 := h1.cok.mono h1.wf hle1 (NM.L2.frMake_c b2)
  rw [← hm] at b7 b8 b9 b10; rw [← hφ] at b1 b7
  rw [← b4.N]
  refine (hE true cells1 ty _ s1' I1 fs1 b n g fr1 (Nat.lt_succ_self _) ⟨b7, h1.evc.ext b4, h1.top, hwf1, hc1⟩ hn hf1).imp ?_ fun _ _ _ x => x
  intro y s' hr
  have hr := ResG.after b1 b4 b5 b6 b9 b10 (Res.far hV.reg hV.sep b7.far b8 hr)
  refine ResG.eng h3 h4 h1.evc h1.top (hr.imp (P' := fun v fs' I' => (∃ g fs1, frMake f n P fs = .ok (g, fs1) ∧ Evals ops true n g fs1 v fs' ∧ VOK fs' v) ∧ y = I'.V v) ?_) ?_
  · rintro v fs' I' ⟨q1, q2⟩
    obtain ⟨-, -, -, c4, c5, -⟩ := q1.facts hops hwf1 hc1 hf1
    exact ⟨⟨g, fs1, b2, q1, c4, c5⟩, q2⟩
  · rintro v fs' I' ⟨⟨g', fs1', q0, ⟨K, q1⟩, -⟩, -⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (b2.symm.trans q0))
    obtain ⟨c1, c2, c3, -, -, -, c7⟩ := NM.L2.eval_sim hops hwf1 hc1 hf1 (q1 K (Nat.le_refl _))
    exact ⟨hle1.trans c1, c2, c3, c7.t.trans (by rw [NM.L2.frMake_c b2])⟩

/-- The state of the loop of `apply_all`: `f1` is still to be applied to the arguments at `p1`. -/
structure ApSt (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (Sx : Nat → NM.L2.Steps) (nn : Nat) (ty : Gh) (b : W) (N : Nat) (m : W → W) (φ : HolFfiState σ) (I : IdMap) (fs : NM.L2.State)
    (f : Nat) (As : List Nat) (e : W) (ty1 : Gh) (s1 : St σ) (I1 : IdMap) (fs1 : NM.L2.State) (f1 : Nat) (p1 : W) (As1 : List Nat) : Prop where
  st : EStep L T nn ty b m φ I fs ty1 s1 I1 fs1
  clk : s1.clock ≤ N
  fv : VOK fs1 f1
  as : ∀ x ∈ As1, VOK fs1 x
  src : ArgSrc C ty1.sp b s1.mem I1 p1 As1
  fin : p1.toNat + 4 * As1.length = e.toNat
  run : ∀ r fs2, Runs (fun i => applyAll2 ops (Sx i.1) i.2 f1 As1) fs1 r fs2 → Runs (fun i => applyAll2 ops (Sx i.1) i.2 f As) fs r fs2

theorem betaTarget2_eq {fs : NM.L2.State} {bn m j b2 : Nat} {e : NEnt} (h : peelLams2 fs m bn = (j, b2)) (he : fs.nodes[b2]? = some e) :
    betaTarget2 fs bn m = if j ≠ 0 ∧ e.mask.ovf = true then (0, bn) else (j, b2) := by
  unfold betaTarget2
  simp only [h, he]

set_option maxHeartbeats 2000000 in
/-- **`apply_all`** is the model's `applyAll2`. -/
theorem apply_all_wp (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    {N : Nat} (hW : WhAt L T Sx nn N) (hN : s.clock ≤ N) (h : EPre L T nn ty b s I fs) {f : Nat} {As : List Nat} {p : W} (hf : VOK fs f)
    (hAs : ∀ x ∈ As, VOK fs x) (hs : ArgSrc C ty.sp b s.mem I p As) :
    wp (Nm.l_apply_all C (I.V f) p (BitVec.ofNat 64 As.length)) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun r fs' I' => Runs (fun i => applyAll2 ops (Sx i.1) i.2 f As) fs r fs' ∧ VOK fs' r ∧ x = I'.V r) s') X s := by
  have hbnd : p.toNat + 4 * As.length < 2 ^ 38 := by
    obtain ⟨sp, h1, h2⟩ := h.pool
    have := h1.le; have := h.top.hi; have := hs.loc; unfold SSE at *; omega
  dsimp only [Nm.l_apply_all, Nm.s_apply_all]
  have he : (p + BitVec.ofNat 64 As.length <<< (2 : Nat)).toNat = p.toNat + 4 * As.length := by
    rw [shl_off4]; exact slot4_toNat (n := As.length) (by omega) (Nat.le_refl _)
  generalize p + BitVec.ofNat 64 As.length <<< (2 : Nat) = e at he ⊢
  generalize BitVec.ofNat 64 As.length = nw0
  refine wp_retS (wp_seqI (fun vs s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun r fs' I' => Runs (fun i => applyAll2 ops (Sx i.1) i.2 f As) fs r fs' ∧ VOK fs' r ∧ vs.getD 1 0 = I'.V r) s')
    (wp_while (fun vs s' => ∃ ty1 I1 fs1 f1 p1 As1, vs = [e, I1.V f1, p1, nw0] ∧
      ApSt L T Sx nn ty b N s.mem s.ffi I fs f As e ty1 s' I1 fs1 f1 p1 As1) ?_
      ⟨ty, I, fs, f, p, As, rfl, EStep.refl h, hN, hf, hAs, hs, he.symm, fun _ _ q => q⟩) fun vs s' q => wp_pure q)
  rintro vs s' ⟨ty1, I1, fs1, f1, p1, As1, rfl, hA⟩
  have hfin := hA.fin
  refine ⟨_, rfl, fun h0 => ?_, fun h0 => ?_⟩
  · have : ¬ p1 < e := fun c => by
      have h0 : (if p1 < e then (1 : W) else 0) = 0 := h0
      rw [ite_eq_left c] at h0; exact absurd h0 (by decide)
    rw [BitVec.lt_def] at this
    obtain rfl : As1 = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨f1, fs1, I1, ty1, ⟨hA.run _ _ ((Runs.pure _ _).eq fun n => by rw [applyAll2_nil]), hA.fv, rfl⟩, hA.st⟩
  have hlt : p1 < e := Decidable.byContradiction fun c => h0 (ite_eq_right c)
  rw [BitVec.lt_def] at hlt
  obtain ⟨a, rest, rfl⟩ : ∃ a rest, As1 = a :: rest := by
    cases As1 with
    | nil => exact absurd hlt (by have : ([] : List Nat).length = 0 := rfl; omega)
    | cons a rest => exact ⟨a, rest, rfl⟩
  have hll : (a :: rest).length = rest.length + 1 := rfl
  have hlim : (e - p1) >>> (2 : Nat) = BitVec.ofNat 64 (rest.length + 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  obtain ⟨r1, t1, hr1, ht1, -, k13, -⟩ := hA.st.pre.tag hA.fv
  refine wp_ev (a := t1) (by exact ht1) (wp_seqI (fun vs s2 => ∃ ty2 I2 fs2 f2, vs = [e, I2.V f2, p1, nw0] ∧
    EStep L T nn ty b s.mem s.ffi I fs ty2 s2 I2 fs2 ∧ s2.clock ≤ N ∧ VOK fs2 f2 ∧ (∀ x ∈ a :: rest, VOK fs2 x) ∧
    ArgSrc C ty2.sp b s2.mem I2 p1 (a :: rest) ∧ Runs (fun i => forceThunk2 (whnfCore2 ops (Sx i.1) i.2 true) f1) fs1 f2 fs2) ?_ ?_)
  · have hk : (rowD fs1 f1).kind = r1.kind := by rw [NM.L2.rowD_of hr1]
    refine wp_ite (fun q => ?_) fun q => ?_
    · rw [Fd_whnf_core hctx]
      refine wp_callC (N := N) (Nat.le_trans (Nat.sub_le _ _) hA.clk) (fun hl => hW ty1 b s'.dec.dec I1 fs1 f1 hl hA.st.pre.dec.dec hA.fv) ?_
      rintro w s2 hc ⟨f2, fs2, I2, ty2, ⟨q1, q2, rfl⟩, q3⟩
      obtain ⟨sp, hp, -⟩ := hA.st.pre.pool
      exact wp_pure ⟨ty2, I2, fs2, f2, rfl, hA.st.trans q3, hc, q2, fun x hx => (hA.as x hx).mono q3.le,
        hA.src.step (fun x hx => (hA.as x hx).2) hp q3, runs_force (.inl ⟨by rw [hk]; exact k13.mp q, q1⟩)⟩
    · exact wp_pure ⟨ty1, I1, fs1, f1, rfl, ⟨hA.st.sf, hA.st.ext, hA.st.nodes, hA.st.grow, hA.st.le, hA.st.gh, hA.st.pre.dec, hA.st.keep⟩,
        Nat.le_trans (Nat.sub_le _ _) hA.clk, hA.fv, hA.as, hA.src, runs_force (.inr ⟨by rw [hk]; exact fun c => q (k13.mpr c), rfl, rfl⟩)⟩
  rintro vs s2 ⟨ty2, I2, fs2, f2, rfl, h2, hc2, v2, a2, src2, run2⟩
  obtain ⟨r2, t2, hr2, ht2, k8, -⟩ := h2.pre.tag v2
  have hk : (rowD fs2 f2).kind = r2.kind := by rw [NM.L2.rowD_of hr2]
  obtain ⟨⟨cells, hp, hT⟩, hCo, hJ⟩ := h2.pre
  have wf2 := hp.wf; have cok2 := hp.cok
  refine wp_ev (a := t2) (by exact ht2) (wp_ite (fun q => ?_) fun q => ?_)
  · -- a neutral application
    refine wp_call ?_
    show wp (Nm.l_mk_app C (I2.V f2) p1 ((e - p1) >>> (2 : Nat))) _ _ _
    rw [hlim, ← hll]
    refine (hp.evm.mkAppP (s := s2.dec) hp.evc hp.top v2.1 v2.2 (fun x hx => a2 x hx) src2.at_ ?_).imp ?_ fun _ _ _ x => wp_throw x
    · rcases src2.loc with q | q
      · exact .inr q
      · exact .inl (by unfold SSBn at q; omega)
    intro x s3 hr3
    refine wp_pure (ERes.after h2 ((Res.eng hV hCo hJ hp.evc hp.top hp.evm.far hT hr3 ?_).imp ?_))
    · rintro v fs' I' ⟨q1, -⟩
      obtain ⟨m1, m2, -⟩ := NM.L2.mkApp2_spec wf2 v2 (fun x hx => a2 x hx) q1
      have m3 := NM.L2.mkApp2_c q1
      exact ⟨m1, m2, cok2.mono wf2 m1 m3, by rw [m3]⟩
    · rintro v fs' I' ⟨q1, q2⟩
      obtain ⟨m1, m2, m3, m4, -⟩ := NM.L2.mkApp2_spec wf2 v2 (fun x hx => a2 x hx) q1
      exact ⟨hA.run _ _ (runs_cons run2 (runs_spine (by rw [hk]; exact fun c => q (k8.mpr c)) q1)), ⟨m3, m4⟩, q2⟩
  -- a closure
  obtain ⟨nd, frm, rfl⟩ := NM.L2.row_lam_of_kind (k8.mp (Decidable.byContradiction q))
  obtain ⟨S2, F2, hM⟩ := hp.evm.mach
  obtain ⟨c1, c2, hnd, hfr⟩ := hM.vclo v2.1 hr2
  obtain ⟨⟨en, tn, bn, hen, hrow⟩, frr, hfrr, -⟩ := wf2.rows f2 _ hr2
  have hnr := (hp.evm.nod.row nd en hen).row
  rw [hrow] at hnr
  obtain ⟨-, -, n3, -, n5⟩ := hnr
  have hrl : rest.length + 1 < 2 ^ 38 := by omega
  let R2 : List W := [e, I2.V f2, p1, nw0]
  have hle := peelLams2_le fs2 rest.length bn
  refine wp_ev (a := I2.N nd) (by exact c1) (wp_ev (a := I2.N bn) (by exact n3) (wp_popS (wp_seqI (fun vs s3 => s3.mem = s2.mem ∧ s3.ffi = s2.ffi ∧ s3.clock ≤ N ∧
    (betaTarget2 fs2 bn rest.length).1 ≤ rest.length ∧ (betaTarget2 fs2 bn rest.length).2 < nn ∧
    vs = BitVec.ofNat 64 ((betaTarget2 fs2 bn rest.length).1 + 1) :: I2.N (betaTarget2 fs2 bn rest.length).2 :: R2) (wp_popS ?_) ?_)))
  · refine wp_seqI (fun vs s3 => ∃ b2 j, s3.mem = s2.mem ∧ s3.ffi = s2.ffi ∧ s3.clock ≤ N ∧ b2 < nn ∧ 1 ≤ j ∧ j ≤ rest.length + 1 ∧
      peelLams2 fs2 rest.length bn = (j - 1, b2) ∧ vs = BitVec.ofNat 64 (rest.length + 1) :: I2.N b2 :: BitVec.ofNat 64 j :: I2.N bn :: R2) ?_ ?_
    · show wp (PM.while _ _ ((e - p1) >>> (2 : Nat) :: I2.N bn :: 1 :: I2.N bn :: R2)) _ _ _
      rw [hlim]
      exact peel_wp (fs := fs2) hc2 hp.evm.nod n5 (by omega) fun s3 b2 j q1 q2 q3 q4 q5 q6 q7 => ⟨b2, j, q1, q2, q3, q4, q5, q6, q7, rfl⟩
    rintro vs s3 ⟨b2, j, e1, e2, e3, e4, e5, e6, e7, rfl⟩
    obtain ⟨e0, he0⟩ : ∃ e0, fs2.nodes[b2]? = some e0 := ⟨_, Array.getElem?_eq_getElem (hp.evm.nod.sz ▸ e4)⟩
    have hbt := betaTarget2_eq e7 he0
    obtain ⟨w, w1, w2, -⟩ := hp.evm.nod.ovf b2 e0 he0
    have nj : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat]; omega
    refine wp_ite (fun q => ?_) fun q => ?_
    · have q : (1 : W) < BitVec.ofNat 64 j := q
      rw [BitVec.lt_def, nj, show (1 : W).toNat = 1 from rfl] at q
      refine wp_ev (a := w) (by show ld32 C s3.mem _ = _; rw [e1]; exact w1) (wp_ite (fun c => wp_pure ?_) fun c => wp_pure ?_)
      · rw [ite_eq_left ⟨by omega, w2.mp c⟩] at hbt
        rw [hbt]; exact ⟨e1, e2, e3, Nat.zero_le _, n5, rfl⟩
      · rw [ite_eq_right fun c' => c (w2.mpr c'.2)] at hbt
        rw [hbt]; exact ⟨e1, e2, e3, by show j - 1 ≤ _; omega, e4, by show _ = BitVec.ofNat 64 (j - 1 + 1) :: _; rw [Nat.sub_add_cancel e5]; rfl⟩
    · have q : ¬ (1 : W) < BitVec.ofNat 64 j := q
      rw [BitVec.lt_def, nj, show (1 : W).toNat = 1 from rfl] at q
      obtain rfl : j = 1 := by omega
      rw [ite_eq_right fun c' => c'.1 rfl] at hbt
      have hb2 : b2 = bn := by have := hle.2 (by rw [e7]); rwa [e7] at this
      rw [hbt]; exact wp_pure ⟨e1, e2, e3, Nat.zero_le _, e4, by rw [hb2]; rfl⟩
  rintro vs ⟨m3, k3, φ3⟩ ⟨e1, e2, e3, e4, e5, rfl⟩
  have e1 : m3 = s2.mem := e1; have e2 : φ3 = s2.ffi := e2; have e3 : k3 ≤ N := e3
  subst e1 e2
  have runT := @runs_beta ops Sx f2 a nd frm
  have hbt : betaTarget2 fs2 bn rest.length = ((betaTarget2 fs2 bn rest.length).1, (betaTarget2 fs2 bn rest.length).2) := rfl
  generalize hj : (betaTarget2 fs2 bn rest.length).1 = j at e4 hbt
  generalize hb : (betaTarget2 fs2 bn rest.length).2 = bt at e5 hbt
  obtain ⟨eb, heb⟩ : ∃ eb, fs2.nodes[bt]? = some eb := ⟨_, Array.getElem?_eq_getElem (hp.evm.nod.sz ▸ e5)⟩
  have hPl : (a :: rest.take j).length = j + 1 := by show (rest.take j).length + 1 = _; rw [List.length_take]; omega
  have hPs : ∀ x ∈ a :: rest.take j, VOK fs2 x := fun x hx => a2 x (by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_of_mem_take hx))
  have srcP : ArgSrc C ty2.sp b s2.mem I2 p1 (a :: rest.take j) := src2.take (j + 1)
  have hdomC : ∀ x : W, x.toNat % 8 = 0 → AreaC x → C.dom x = true := fun x a1 a2 => hp.evc.dom x a1 (.inl a2)
  have nj : (BitVec.ofNat 64 (j + 1)).toNat = j + 1 := by rw [BitVec.toNat_ofNat]; omega
  refine wp_popS (wp_seqI (fun vs s4 => ∃ x, vs = x :: BitVec.ofNat 64 (j + 1) :: I2.N bt :: R2 ∧ s4.clock ≤ N ∧
    FrGot C s2 I2 S2 nn fs2 ty2 (frMake frm bt (a :: rest.take j) fs2) x s4) (wp_ite (fun q => ?_) fun q => ?_) ?_)
  · have q : BitVec.ofNat 64 (j + 1) = 1 := q
    have q := congrArg BitVec.toNat q
    rw [nj, show (1 : W).toNat = 1 from rfl] at q
    obtain rfl : j = 0 := by omega
    have ha : ld32 C s2.mem p1 = some (I2.V a) := by have := src2.at_.rd 0 (I2.V a) rfl; rwa [slot4_zero] at this
    refine wp_ev (a := I2.F frm) (by exact c2) (wp_ev (a := I2.V a) (by exact ha) ?_)
    refine wp_callC (N := N) e3 (Q' := FrGot C s2 I2 S2 nn fs2 ty2 (frMake frm bt (a :: rest.take 0) fs2))
      (fun _ => fr_open_wp (s := St.dec ⟨s2.mem, k3, s2.ffi⟩) (S := S2) hV.reg hV.far hp.evc.hX hM hp.evm.far hT hp.evm.frc hp.evm.hint hdomC hp.evm.nod hfrr heb
      (a2 a List.mem_cons_self).2 (Nat.pos_iff_ne_zero.mp (a2 a List.mem_cons_self).1)) ?_
    rintro x s4 hc hg
    exact wp_pure ⟨x, rfl, hc, hg⟩
  · refine wp_ev (a := I2.F frm) (by exact c2) ?_
    refine wp_callC (N := N) e3 (Q' := FrGot C s2 I2 S2 nn fs2 ty2 (frMake frm bt (a :: rest.take j) fs2)) (fun _ => ?_) ?_
    · show wp (Nm.l_fr_make_n C (I2.F frm) (I2.N bt) p1 (BitVec.ofNat 64 (j + 1))) _ _ _
      rw [← hPl]
      refine fr_make_n_wp (s := St.dec ⟨s2.mem, k3, s2.ffi⟩) (S := S2) hV.reg hV.far hp.evc.hX hM hp.evm.far hT hp.evm.frc hp.evm.hint hdomC hp.evm.nod hfrr heb
        (fun x hx => (hPs x hx).2) (by omega) srcP.at_ ?_
      have hsp := hM.pool.le; have hsp1 := hM.st.val.sp1
      have := srcP.loc
      unfold SSBn at this; omega
    · rintro x s4 hc hg
      exact wp_pure ⟨x, rfl, hc, hg⟩
  rintro vs s4 ⟨x, rfl, hc4, hg⟩
  rw [Fd_evalw hctx]
  refine wp_seqI (fun vs s5 => ∃ ty3 I3 fs3 v g fsm, vs = x :: BitVec.ofNat 64 (j + 1) :: I2.N bt :: [e, I3.V v, p1, nw0] ∧ s5.clock ≤ N ∧ VOK fs3 v ∧
    EStep L T nn ty2 b s2.mem s2.ffi I2 fs2 ty3 s5 I3 fs3 ∧ frMake frm bt (a :: rest.take j) fs2 = .ok (g, fsm) ∧ Evals ops true bt g fsm v fs3) ?_ ?_
  · refine wp_callC (N := N) hc4 (fun _ => beta_body hops hV hE h2.pre hfrr e5 (fun x hx => (hPs x hx).2) hg rfl rfl) ?_
    rintro y s5 hc5 ⟨v, fs3, I3, ty3, ⟨⟨g, fsm, q1, q2, q3⟩, rfl⟩, q5⟩
    exact wp_pure ⟨ty3, I3, fs3, v, g, fsm, rfl, hc5, q3, q5, q1, q2⟩
  rintro vs s5 ⟨ty3, I3, fs3, v, g, fsm, rfl, hc5, q3, q5, q1, q2⟩
  obtain ⟨sp2, hp2, -⟩ := h2.pre.pool
  have src3 := (src2.step (fun x hx => (a2 x hx).2) hp2 q5).drop (i := j + 1) (by omega)
  have hadv : p1 + BitVec.ofNat 64 (j + 1) <<< (2 : Nat) = slot4 p1 (j + 1) := by rw [shl_off4]; rfl
  refine wp_pure ⟨ty3, I3, fs3, v, slot4 p1 (j + 1), rest.drop j, by rw [← hadv]; rfl, h2.trans q5, hc5, q3,
    fun x hx => (a2 x (List.mem_cons_of_mem _ (List.mem_of_mem_drop hx))).mono q5.le, src3, ?_, fun r fs' hr => hA.run r fs' (runs_cons run2 ?_)⟩
  · rw [slot4_toNat (n := j + 1) (by omega) (Nat.le_refl _), List.length_drop]; omega
  · exact runT hr2 hen hrow (by rw [hj, hb]; exact q1) (by rw [hb]; exact q2) (by rw [hj]; exact hr)

end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.apply_all_wp
