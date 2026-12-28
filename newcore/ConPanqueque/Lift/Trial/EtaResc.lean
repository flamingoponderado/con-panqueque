import ConPanqueque.Lift.Trial.Rescue

/-!
# Trial: the structure η rescue of `major_to_ctor`

**`etaLoop_wp`**: the loop is the model's `etaFab`.  **`etaResc_wp`**: the branch, with its tests on the table, is `rescueEta2` where the plan allows it.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open NM.L2 (FCell AtomOps Atoms VRec K VOK rowD Orc6 applyAll2 whnf2 mkApp2 internV etaHead etaFab fabM fabEtaM rescueEta2)

variable {σ : Type}

/-- The loop over the fields. -/
noncomputable def etaLoop (C : Ctx) : List W → PM σ SR :=
  PM.while (fun x1 x2 => some (if x1.getD 0 0 < x1.getD 3 0 then 1 else 0)) (fun x => (Nm.l_intern C 12 (x.getD 8 0) (x.getD 12 0) (x.getD 0 0)).call (fun w => PM.popS
  List.tail (((Nm.l_mk_app1 C (x.getD 1 0) w).call (fun w_3 => PM.pure (SR.norm (w :: x.set 1 w_3))) PM.throw).seqS fun x => PM.pure (SR.norm (x.set 1 (x.getD 1 0 + 1)))))
  PM.throw)

/-- The candidate: `x` is the field count, the parameter count, the head, the reduced type, the type, the family, the constructor, the rules, the
recursor and the major premise. -/
noncomputable def etaFabT (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld32 C s.mem (x.getD 2 0 <<< (5 : Nat) + 4)) fun v => PM.ev (fun s => ld32 C s.mem (91268055040 + v <<< (4 : Nat) + 4)) fun v => PM.ev (fun s => ld32 C
  s.mem (98784247808 + x.getD 5 0 <<< (2 : Nat))) fun v_14 => PM.ev (fun s => ld32 C s.mem (94489280512 + v_14 <<< (7 : Nat) + 16)) fun v_15 => if v ≠ v_15 then PM.pure
  (SR.retv (x.getD 9 0)) else PM.ev (fun s => ld32 C s.mem (x.getD 2 0 <<< (5 : Nat) + 4)) fun y => (Nm.l_mk_const C (x.getD 6 0) y).call (fun w => PM.popS (fun vs =>
  vs.tail.tail) ((if x.getD 1 0 = 0 then PM.pure (SR.norm (w :: w :: x)) else PM.ev (fun s => ld32 C s.mem (x.getD 3 0 <<< (5 : Nat))) fun y => (Fd C Nm.prog (nm [97, 112,
  112, 108, 121, 95, 97, 108, 108]) [w, y <<< (2 : Nat), x.getD 1 0]).call (fun w_3 => PM.pure (SR.norm (w_3 :: w :: x))) PM.throw).seqS fun x => PM.popS List.tail
  ((etaLoop C (0 :: x)).seqS fun x => PM.pure (SR.retv (x.getD 1 0))))) PM.throw

/-- After the tests on the table. -/
noncomputable def etaGo (C : Ctx) (x : List W) : PM σ SR :=
  (Fd C Nm.prog (nm [105, 110, 102, 101, 114, 95, 118, 97, 108, 95, 112]) [x.getD 4 0]).call (fun w => PM.ev (fun s => ld8 C s.mem (w <<< (5 : Nat) + 20)) fun v => if v =
  10 then PM.pure (SR.retv (x.getD 4 0)) else PM.popS List.tail ((Fd C Nm.prog (nm [119, 104, 110, 102]) [w]).call (fun w_1 => PM.popS List.tail ((Nm.l_head_of C w_1).call
  (fun w_2 => PM.ev (fun s => ld8 C s.mem (w_2 <<< (5 : Nat) + 20)) fun v => if v ≠ 6 then PM.pure (SR.retv (x.getD 4 0)) else PM.ev (fun s => ld32 C s.mem (w_2 <<< (5 :
  Nat))) fun v => if v ≠ x.getD 0 0 then PM.pure (SR.retv (x.getD 4 0)) else PM.ev (fun s => ld32 C s.mem (98784247808 + x.getD 0 0 <<< (2 : Nat))) fun v => PM.ev (fun s =>
  ld32 C s.mem (94489280512 + v <<< (7 : Nat) + 84)) fun v => PM.ev (fun s => ld32 C s.mem (98784247808 + x.getD 0 0 <<< (2 : Nat))) fun v_12 => PM.ev (fun s => ld32 C
  s.mem (94489280512 + v_12 <<< (7 : Nat) + 88)) fun v_13 => PM.popS (fun vs => vs.tail.tail.tail) (((Nm.l_nargs_of C w_1).call (fun w_3 => if w_3 ≠ v then PM.pure (SR.retv
  (x.getD 4 0)) else PM.pure (SR.norm (v_13 :: v :: w_2 :: w_1 :: w :: x))) PM.throw).seqS fun x => etaFabT C x)) PM.throw)) PM.throw)) PM.throw

/-- The branch; `x` is the family, the constructor, the rules, the recursor and the major premise. -/
noncomputable def etaResc (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld32 C s.mem (98784247808 + x.getD 0 0 <<< (2 : Nat))) fun v => PM.ev (fun s => ld8 C s.mem (94489280512 + v <<< (7 : Nat) + 1)) fun v => if v &&& 2 = 0
  then PM.pure (SR.retv (x.getD 4 0)) else PM.ev (fun s => ld32 C s.mem (98784247808 + x.getD 0 0 <<< (2 : Nat))) fun v => PM.ev (fun s => ld8 C s.mem (94489280512 + v <<<
  (7 : Nat) + 1)) fun v => if v &&& 16 = 0 then PM.pure (SR.retv (x.getD 4 0)) else PM.ev (fun s => ld32 C s.mem (98784247808 + x.getD 0 0 <<< (2 : Nat))) fun v => PM.ev
  (fun s => ld32 C s.mem (94489280512 + v <<< (7 : Nat) + 80)) fun v => if v ≠ x.getD 1 0 then PM.pure (SR.retv (x.getD 4 0)) else PM.ev (fun s => ld32 C s.mem (98784247808
  + x.getD 1 0 <<< (2 : Nat))) fun v => PM.ev (fun s => ld32 C s.mem (94489280512 + v <<< (7 : Nat) + 12)) fun v => PM.ev (fun s => ld32 C s.mem (98784247808 + x.getD 0 0
  <<< (2 : Nat))) fun v_10 => PM.ev (fun s => ld32 C s.mem (94489280512 + v_10 <<< (7 : Nat) + 12)) fun v_11 => if v ≠ v_11 then PM.pure (SR.retv (x.getD 4 0)) else etaGo C
  x

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A} {Sx : Nat → NM.L2.Steps}
  {O : Nat × Nat → Orc6} {Wh : Nat × Nat → Nat → K Nat} {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- `intern` of a projection. -/
theorem proj_eng (hV : EnvN L) (h : EPre L T nn ty b s I fs) {t j a : Nat} (ht : t < 2 ^ 27) (hj : j < 2 ^ 32) (ha : VOK fs a) :
    wp (Nm.l_intern C 12 (nw t) (I.V a) (nw j)) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun v fs' I' => internV (.proj t j a) fs = .ok (v, fs') ∧ VOK fs' v ∧ x = I'.V v) s') X s := by
  obtain ⟨⟨cells, hp, hT⟩, hCo, hJ⟩ := h
  obtain ⟨S1, F1, hM1⟩ := hp.evm.mach
  obtain ⟨vd, hvd⟩ := (hM1.vrow ha.1 ha.2).2
  refine (hp.evm.intern hp.evc hp.top (r := .proj t j a) (tag := 12) (a := nw t) (c := I.V a) (k := nw j) (vd := vd)
    ⟨ht, hj, ha.1, ha.2⟩ rfl ⟨fun q => absurd q (by decide), fun _ => hvd, fun _ q => absurd rfl q, fun _ q => absurd (by decide) q⟩).imp ?_ fun _ _ _ x => x
  intro y s' hr
  refine (Res.eng hV hCo hJ hp.evc hp.top hp.evm.far hT hr ?_).imp ?_
  · rintro v fs' I' ⟨q1, -, -⟩
    obtain ⟨g, -, -⟩ := NM.L2.projG hp.wf hp.cok ha q1
    exact ⟨g.le, g.wf, g.cok, by rw [NM.L2.internV_c q1]⟩
  · rintro v fs' I' ⟨q1, q2, q3⟩
    obtain ⟨-, hv, -⟩ := NM.L2.projG hp.wf hp.cok ha q1
    exact ⟨q1, hv, q2⟩

set_option maxHeartbeats 1000000 in
/-- **The loop over the fields** is `etaFab`. -/
theorem etaLoop_wp (hV : EnvN L) (h : EPre L T nn ty b s I fs) {t major fab0 nf : Nat} {c0 a1 a2 a3 a4 a5 a6 a7 : W} (ht : t < 2 ^ 27) (hm : VOK fs major)
    (hf : VOK fs fab0) (hnf : nf < 2 ^ 32) {Q : SR → St σ → Prop}
    (hQ : ∀ (j : W) (fab : Nat) (s' : St σ) (I' : IdMap) (fs' : NM.L2.State) (ty' : Gh), etaFab t major nf 0 fab0 fs = .ok (fab, fs') → VOK fs' fab →
      EStep L T nn ty b s.mem s.ffi I fs ty' s' I' fs' → Q (.norm (j :: I'.V fab :: c0 :: nw nf :: a1 :: a2 :: a3 :: a4 :: nw t :: a5 :: a6 :: a7 :: [I.V major])) s') :
    wp (etaLoop C (0 :: I.V fab0 :: c0 :: nw nf :: a1 :: a2 :: a3 :: a4 :: nw t :: a5 :: a6 :: a7 :: [I.V major])) Q X s := by
  unfold etaLoop
  refine wp_while (fun vs s' => ∃ j n fab I' fs' ty', vs = nw j :: I'.V fab :: c0 :: nw nf :: a1 :: a2 :: a3 :: a4 :: nw t :: a5 :: a6 :: a7 :: [I.V major] ∧ j + n = nf ∧
      VOK fs' fab ∧ EStep L T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧ etaFab t major nf 0 fab0 fs = etaFab t major n j fab fs') ?_
    ⟨0, nf, fab0, I, fs, ty, rfl, Nat.zero_add _, hf, EStep.refl h, rfl⟩
  rintro _ s1 ⟨j, n, fab, I1, fs1, ty1, rfl, e1, e2, st, e3⟩
  refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
  · have q : (if nw j < nw nf then (1 : W) else 0) = 0 := q
    have q : ¬ nw j < nw nf := fun c => by rw [ite_eq_left c] at q; exact absurd q (by decide)
    rw [BitVec.lt_def, nw_toNat (by omega), nw_toNat (by omega)] at q
    obtain rfl : n = 0 := by omega
    exact hQ (nw j) fab s1 I1 fs1 ty1 (by rw [e3]; rfl) e2 st
  have q : nw j < nw nf := Decidable.byContradiction fun c => q (ite_eq_right c)
  rw [BitVec.lt_def, nw_toNat (by omega), nw_toNat (by omega)] at q
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hm1 : VOK fs1 major := ⟨hm.1, st.le.vlt hm.2⟩
  show wp ((Nm.l_intern C 12 (nw t) (I.V major) (nw j)).call _ _) _ _ _
  rw [← st.ext.V major hm.2]
  refine wp_call ((proj_eng hV st.pre.dec.dec ht (by omega) hm1).imp ?_ fun _ _ _ x => wp_throw x)
  rintro _ s2 ⟨pj, fs2, I2, ty2, ⟨b1, b2, rfl⟩, b3⟩
  have b3 : EStep L T nn ty1 b s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2 := b3
  refine wp_popS (wp_seqS ?_)
  show wp ((Nm.l_mk_app1 C (I1.V fab) (I2.V pj)).call _ _) _ _ _
  rw [← b3.ext.V fab e2.2]
  refine wp_call ((mk_app1_eng hV b3.pre.dec ⟨e2.1, b3.le.vlt e2.2⟩ b2).imp ?_ fun _ _ _ x => wp_throw x)
  rintro _ s3 ⟨fab', fs3, I3, ty3, ⟨d1, d2, rfl⟩, d3⟩
  have d3 : EStep L T nn ty2 b s2.mem s2.ffi I2 fs2 ty3 s3 I3 fs3 := d3
  refine wp_pure (wp_pure ⟨j + 1, n, fab', I3, fs3, ty3, ?_, by omega, d2, (st.trans b3).trans d3, ?_⟩)
  · rw [show nw (j + 1) = nw j + 1 from BitVec.ofNat_add _ _]
    rfl
  · rw [e3, etaFab]
    dsimp only
    rw [b1]
    dsimp only
    rw [d1]

/-! ### The model's η rescue, cut at the reduced type -/

/-- At the reduced type of the major premise. -/
def etaRest (major ctor t tmaj : Nat) : K Nat :=
  K.read (fun s => etaHead s t tmaj) >>= fun q => match q with
    | none => pure major
    | some (lsh, targs, nf) => K.lift (fabEtaM ctor t major lsh targs nf)

theorem runs_etaRest_none {major ctor t tmaj : Nat} (h : etaHead fs t tmaj = none) : Runs (fun _ => etaRest major ctor t tmaj) fs major fs :=
  (Runs.pure major fs).eq fun i => by unfold etaRest; rw [read_bind, h]

theorem runs_etaRest_some {major ctor t tmaj lsh nf r : Nat} {targs : List Nat} {fs' : NM.L2.State} (h : etaHead fs t tmaj = some (lsh, targs, nf))
    (hf : fabEtaM ctor t major lsh targs nf fs = .ok (r, fs')) : Runs (fun _ => etaRest major ctor t tmaj) fs r fs' :=
  (runs_lift (m := fun _ => fabEtaM ctor t major lsh targs nf) (K0 := 0) fun _ _ => hf).eq fun i => by unfold etaRest; rw [read_bind, h]

set_option maxHeartbeats 2000000 in
/-- **The candidate.** -/
theorem etaFabT_wp (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    (hCt : CtRd L T nn) (hMj : MjRd L T nn) {N : Nat} (hW : WhAt L T Sx nn N) (hN : s.clock ≤ N) (h : EPre L T nn ty b s I fs)
    {major ctor t tmaj mh ls tc nl nf : Nat} {tmw cw rl : W} (hm : VOK fs major) (hc : ctor < 2 ^ 27) (ht : t < 2 ^ 27) (htm : VOK fs tmaj) (hmh : VOK fs mh)
    (hh : NM.L2.headArgs2 fs tmaj = (mh, argsD fs tmaj)) (hrm : fs.vals[mh]? = some (.const t ls)) (htb : (fs.ct t).tbl = some (tc, (argsD fs tmaj).length, nf, nl))
    (hnp32 : (argsD fs tmaj).length < 2 ^ 32) (hnf : nf < 2 ^ 32) :
    wp (etaFabT C [nw nf, nw (argsD fs tmaj).length, I.V mh, I.V tmaj, tmw, nw t, nw ctor, rl, cw, I.V major]) (fun z s' => ∃ x, z = .retv x ∧
      ERes L T nn ty b s.mem s.ffi I fs (fun r fs' I' => Runs (fun _ => etaRest major ctor t tmaj) fs r fs' ∧ VOK fs' r ∧ x = I'.V r) s') X s := by
  obtain ⟨-, g2⟩ := h.vtag hmh.1 hrm
  obtain ⟨-, g4, -⟩ := h.vrow hmh.1 hrm rfl
  have hls : ls < fs.atoms.nls := h.wf.rows _ _ hrm
  obtain ⟨n1, n2⟩ := hCt.len _ _ _ _ _ ls h hls
  obtain ⟨w, -, r1, r2, r3, -⟩ := hMj.row _ _ _ _ _ t h ht
  have hH : etaHead fs t tmaj = if fs.atoms.name t = fs.atoms.name t ∧ (argsD fs tmaj).length = (argsD fs tmaj).length ∧
      (fs.atoms.lvls ls).length = (fs.ct t).nlps then some (ls, argsD fs tmaj, nf) else none := by
    unfold etaHead; rw [hh, NM.L2.rowD_of hrm]; dsimp only; rw [htb]
  unfold etaFabT
  refine wp_ev (a := nw ls) (by exact g4) (wp_ev (a := nw (fs.atoms.lvls ls).length) (by exact n1) (wp_ev (a := w) (by exact r1) (wp_ev (a := nw (fs.ct t).nlps) (by exact r2)
    (wp_ite (fun q => wp_pure ⟨_, rfl, major, fs, I, ty, ⟨runs_etaRest_none ?_, hm, rfl⟩, EStep.refl h⟩) fun q => ?_))))
  · rw [hH]; exact ite_eq_right fun z => q (by rw [z.2.2])
  have hnl : (fs.atoms.lvls ls).length = (fs.ct t).nlps := nw_inj n2 r3 (Decidable.byContradiction q)
  clear q
  have hH := hH.trans (ite_eq_left ⟨rfl, rfl, hnl⟩)
  refine wp_ev (a := nw ls) (by exact g4) (wp_callC (N := N) hN (fun _ => mk_const_eng hV h.dec hc hls g2.2) ?_)
  rintro _ s5 hc5 ⟨h0, fs5, I5, ty5, ⟨c1, c2, c3, rfl⟩, c4⟩
  have c4 : EStep L T nn ty b s.mem s.ffi I fs ty5 s5 I5 fs5 := c4
  have hv5 : VOK fs5 tmaj := ⟨htm.1, c4.le.vlt htm.2⟩
  have ea5 : argsD fs5 tmaj = argsD fs tmaj := by
    unfold argsD
    rw [c4.le.vals tmaj _ (Array.getElem?_eq_getElem htm.2), Array.getElem?_eq_getElem htm.2]
  refine wp_popS (wp_seqI (fun vs s' => ∃ fab ty6 I6 fs6, vs = I6.V fab :: I5.V h0 :: [nw nf, nw (argsD fs tmaj).length, I.V mh, I.V tmaj, tmw, nw t, nw ctor, rl, cw, I.V major] ∧
      EStep L T nn ty b s.mem s.ffi I fs ty6 s' I6 fs6 ∧ VOK fs6 fab ∧ fabM ctor ls (argsD fs tmaj) fs = .ok (fab, fs6)) ?_ ?_)
  · refine apply_if_wp hctx hops hV hE hW hc5 c4.pre c2 c3 hv5 (by rw [ea5]; exact Nat.le_refl _) hnp32 rfl (c4.ext.V tmaj htm.2).symm
      (fun x => x :: I5.V h0 :: [nw nf, nw (argsD fs tmaj).length, I.V mh, I.V tmaj, tmw, nw t, nw ctor, rl, cw, I.V major]) ?_
    intro fab s6 I6 fs6 ty6 _ k2 k3 k4
    rw [ea5, List.take_length] at k2
    refine ⟨fab, ty6, I6, fs6, rfl, c4.trans k4, k3, ?_⟩
    unfold fabM
    rw [c1]; exact k2
  rintro _ s6 ⟨fab, ty6, I6, fs6, rfl, st6, e1, e4⟩
  refine wp_popS (wp_seqS ?_)
  rw [← st6.ext.V major hm.2]
  refine etaLoop_wp hV st6.pre ht ⟨hm.1, st6.le.vlt hm.2⟩ e1 hnf ?_
  intro j r s7 I7 fs7 ty7 k1 k2 k3
  refine wp_pure ⟨I7.V r, rfl, r, fs7, I7, ty7, ⟨runs_etaRest_some hH ?_, k2, rfl⟩, st6.trans k3⟩
  unfold fabEtaM
  rw [e4]; exact k1

/-- Two runs of the same thing agree. -/
theorem Runs.uniq {α : Type} {k : Nat × Nat → K α} {a a' : α} {fs' fs'' : NM.L2.State} (h : Runs k fs a fs') (h' : Runs k fs a' fs'') : a' = a ∧ fs'' = fs' := by
  obtain ⟨N, seg, h⟩ := h
  obtain ⟨N', seg', h'⟩ := h'
  have e := (h (N + N', N + N') (Nat.le_add_right _ _) (Nat.le_add_right _ _)).symm.trans (h' (N + N', N + N') (Nat.le_add_left _ _) (Nat.le_add_left _ _))
  injection e with e1 e2 _
  exact ⟨e1.symm, e2.symm⟩

set_option maxHeartbeats 2000000 in
/-- **The η rescue after the tests on the table** is `rescueEta2`. -/
theorem etaGo_wp (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    (hCt : CtRd L T nn) (hMj : MjRd L T nn) {N : Nat} (hW : WhAt L T Sx nn N) (hWn : WnAt L T Sx nn N) (hInf : InferAt L T O nn N)
    (hWh : ∀ i v, Wh i v = whnf2 ops (Sx i.1) i.2 v) (hN : s.clock ≤ N) (h : EPre L T nn ty b s I fs) {major ctor t tc np nf nl : Nat} {cw rl : W} (hm : VOK fs major)
    (hc : ctor < 2 ^ 27) (ht : t < 2 ^ 27) (htb : (fs.ct t).tbl = some (tc, np, nf, nl)) :
    wp (etaGo C [nw t, nw ctor, rl, cw, I.V major]) (fun z s' => ∃ x, z = .retv x ∧ ERes L T nn ty b s.mem s.ffi I fs
      (fun r fs' I' => Runs (fun i => rescueEta2 (O i) (Wh i) major ctor t) fs r fs' ∧ VOK fs' r ∧ x = I'.V r) s') X s := by
  have ret : ∀ {s' : St σ} {ty' : Gh} {I' : IdMap} {fs' : NM.L2.State}, EStep L T nn ty b s.mem s.ffi I fs ty' s' I' fs' →
      Runs (fun i => rescueEta2 (O i) (Wh i) major ctor t) fs major fs' → ∃ x, SR.retv (I.V major) = .retv x ∧ ERes L T nn ty b s.mem s.ffi I fs
      (fun r fs' I' => Runs (fun i => rescueEta2 (O i) (Wh i) major ctor t) fs r fs' ∧ VOK fs' r ∧ x = I'.V r) s' := fun {s' ty' I' fs'} st q =>
    ⟨_, rfl, major, fs', I', ty', ⟨q, ⟨hm.1, st.le.vlt hm.2⟩, (st.ext.V major hm.2).symm⟩, st⟩
  unfold etaGo
  -- the type of the major premise
  refine wp_callC (N := N) hN (fun hlt => hInf ty b s.dec I fs major hlt h.dec hm) ?_
  rintro _ s1 hc1 ⟨tm, fs1, I1, ty1, ⟨a1, a2, rfl⟩, a3⟩
  have a3 : EStep L T nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 := a3
  have hrt : fs1.vals[tm]? = some (fs1.vals[tm]'a2.2) := Array.getElem?_eq_getElem a2.2
  generalize fs1.vals[tm]'a2.2 = rt at hrt
  obtain ⟨t1, t2⟩ := a3.pre.vtag a2.1 hrt
  refine wp_ev (a := tagW rt) (by exact t1) (wp_ite (fun q => absurd q (tagW_ne10 t2)) fun _ => wp_popS ?_)
  -- reduced
  rw [Fd_whnf hctx]
  refine wp_callC (N := N) hc1 (fun hlt => hWn ty1 b s1.dec I1 fs1 tm hlt a3.pre.dec a2) ?_
  rintro _ s2 hc2 ⟨tmaj, fs2, I2, ty2, ⟨b1, b2, rfl⟩, b3⟩
  have b3 : EStep L T nn ty1 b s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2 := b3
  have st2 := a3.trans b3
  have ect : fs2.ct = fs.ct := st2.le.ct
  have htb2 : (fs2.ct t).tbl = some (tc, np, nf, nl) := by rw [ect]; exact htb
  -- a `∀` is its own normal form, and its head is no constant
  have hpi : rt.kind = 6 → tmaj = tm ∧ fs2 = fs1 := fun e => by
    refine Runs.uniq (runs_wn_val (ops := ops) (St := Sx) ?_) b1
    rw [NM.L2.rowD_of hrt, e]; rfl
  have b1' : Runs (fun i => Wh i tm) fs1 tmaj fs2 := b1.eq fun i => by rw [hWh]
  have run : ∀ {r fs'}, rt.kind ≠ 6 → Runs (fun _ => etaRest major ctor t tmaj) fs2 r fs' → Runs (fun i => rescueEta2 (O i) (Wh i) major ctor t) fs r fs' := fun hne q =>
    a1.bind (g := fun i tm => K.read (fun s => (rowD s tm).kind) >>= fun kt => if kt = 6 then pure major else Wh i tm >>= fun tmaj => etaRest major ctor t tmaj)
      ((b1'.bind (g := fun _ tmaj => etaRest major ctor t tmaj) q).eq fun i => by
        rw [read_bind, NM.L2.rowD_of hrt, ite_eq_right hne])
  have runNo : etaHead fs2 t tmaj = none → Runs (fun i => rescueEta2 (O i) (Wh i) major ctor t) fs major fs2 := fun q => by
    by_cases e : rt.kind = 6
    · rw [(hpi e).2]
      exact a1.bind (g := fun i tm => K.read (fun s => (rowD s tm).kind) >>= fun kt => if kt = 6 then pure major else Wh i tm >>= fun tmaj => etaRest major ctor t tmaj)
        ((Runs.pure major fs1).eq fun i => by rw [read_bind, NM.L2.rowD_of hrt, ite_eq_left e])
    · exact run e (runs_etaRest_none q)
  -- its head
  obtain ⟨mh, -, hh, hmh, -, hhw⟩ := st2.pre.headArgs b2
  have hrm : fs2.vals[mh]? = some (fs2.vals[mh]'hmh.2) := Array.getElem?_eq_getElem hmh.2
  generalize fs2.vals[mh]'hmh.2 = rm at hrm
  refine wp_popS (wp_callC (N := N) hc2 (fun _ => head_of_wp st2.pre.dec b2) ?_)
  rintro _ s3 hc3 ⟨rfl, rfl⟩
  have hp2 := st2.pre.dec
  have st2' : EStep L T nn ty b s.mem s.ffi I fs ty2 s2.dec I2 fs2 := st2.at rfl rfl
  obtain ⟨g1, g2⟩ := hp2.vtag hmh.1 hrm
  rw [hh]
  refine wp_ev (a := tagW rm) (by exact g1) (wp_ite (fun q => wp_pure (ret st2' (runNo ?_))) fun q => ?_)
  · unfold etaHead; rw [hh, NM.L2.rowD_of hrm]
    cases rm with
    | const c' ls' => exact absurd rfl q
    | _ => rfl
  obtain ⟨c', ls, rfl⟩ := tagW_const g2 (Decidable.byContradiction q)
  clear q
  have hne : rt.kind ≠ 6 := fun e => by
    obtain ⟨rfl, rfl⟩ := hpi e
    have hD : NM.L2.headArgs2 fs2 tmaj = (tmaj, []) := by
      unfold NM.L2.headArgs2; rw [NM.L2.rowD_of hrt]
      cases rt with
      | pi n f => rfl
      | _ => exact absurd e (by simp [VRec.kind])
    obtain rfl : tmaj = mh := congrArg Prod.fst (hD.symm.trans hh)
    rw [Option.some.inj (hrt.symm.trans hrm)] at e
    exact absurd e (by simp [VRec.kind])
  obtain ⟨g3, -, -⟩ := hp2.vrow hmh.1 hrm rfl
  have hH : etaHead fs2 t tmaj = if fs2.atoms.name c' = fs2.atoms.name t ∧ (argsD fs2 tmaj).length = np ∧
      (fs2.atoms.lvls ls).length = (fs2.ct t).nlps then some (ls, argsD fs2 tmaj, nf) else none := by
    unfold etaHead; rw [hh, NM.L2.rowD_of hrm]; dsimp only; rw [htb2]
  refine wp_ev (a := nw c') (by exact g3) (wp_ite (fun q => wp_pure (ret st2' (runNo ?_))) fun q => ?_)
  · rw [hH]; exact ite_eq_right fun z => q (by rw [hMj.name _ _ _ _ _ hp2 _ _ z.1]; rfl)
  obtain rfl : c' = t := nw_inj (by have := g2.1; omega) (by omega) (Decidable.byContradiction q)
  clear q
  obtain ⟨w, w1, -, -, -, -, -, w2⟩ := hCt.row _ _ _ _ _ c' hp2 ht
  obtain ⟨-, u1, u2, -, -, u3, u4, -⟩ := w2 tc np nf nl htb2
  refine wp_ev (a := w) (by exact w1) (wp_ev (a := nw np) (by exact u3) (wp_ev (a := w) (by exact w1) (wp_ev (a := nw nf) (by exact u4) (wp_popS (wp_seqS ?_)))))
  refine wp_callC (N := N) hc3 (fun _ => nargs_of_wp hp2.dec b2) ?_
  rintro _ s4 hc4 ⟨rfl, rfl, hal⟩
  have st4 : EStep L T nn ty b s.mem s.ffi I fs ty2 s2.dec.dec I2 fs2 := st2.at rfl rfl
  refine wp_ite (fun q => wp_pure (ret st4 (runNo ?_))) fun q => wp_pure ?_
  · rw [hH]; exact ite_eq_right fun z => q (by rw [z.2.1]; rfl)
  obtain rfl : (argsD fs2 tmaj).length = np := nw_inj hal u1 (Decidable.byContradiction q)
  clear q
  show wp (etaFabT C [nw nf, nw (argsD fs2 tmaj).length, I2.V mh, I2.V tmaj, I1.V tm, nw c', nw ctor, rl, cw, I.V major]) _ _ _
  rw [← st4.ext.V major hm.2]
  refine (etaFabT_wp hctx hops hV hE hCt hMj hW hc4 st4.pre ⟨hm.1, st4.le.vlt hm.2⟩ hc ht b2 hmh hh hrm htb2 hal u2).imp ?_ fun _ _ _ x => x
  rintro z s5 ⟨x, rfl, r, fs5, I5, ty5, ⟨k1, k2, k3⟩, k4⟩
  exact ⟨x, rfl, r, fs5, I5, ty5, ⟨run hne k1, k2, k3⟩, st4.trans k4⟩

/-- The tests on the table (`rescuePlan` at a recursor that is no K). -/
def etaTest (s : NM.L2.State) (ctor t : Nat) : Bool :=
  match (s.ct t).tbl with
  | some (tc, _, _, _) => decide ((s.ct t).eta = true ∧ s.atoms.name tc = s.atoms.name ctor ∧ (s.ct ctor).lps = (s.ct t).lps)
  | none => false

set_option maxHeartbeats 1000000 in
/-- **The η branch.** -/
theorem etaResc_wp (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    (hCt : CtRd L T nn) (hMj : MjRd L T nn) {N : Nat} (hW : WhAt L T Sx nn N) (hWn : WnAt L T Sx nn N) (hInf : InferAt L T O nn N)
    (hWh : ∀ i v, Wh i v = whnf2 ops (Sx i.1) i.2 v) (hN : s.clock ≤ N) (h : EPre L T nn ty b s I fs) {major ctor t : Nat} {cw rl : W} (hm : VOK fs major)
    (hc : ctor < 2 ^ 27) (ht : t < 2 ^ 27) (hk4 : (fs.ct t).kind = 4) :
    wp (etaResc C [nw t, nw ctor, rl, cw, I.V major]) (fun z s' => ∃ x, z = .retv x ∧ ERes L T nn ty b s.mem s.ffi I fs
      (fun r fs' I' => Runs (fun i => bif etaTest fs ctor t then rescueEta2 (O i) (Wh i) major ctor t else pure major) fs r fs' ∧ VOK fs' r ∧ x = I'.V r) s') X s := by
  have no : etaTest fs ctor t = false → ∃ x, SR.retv (I.V major) = .retv x ∧ ERes L T nn ty b s.mem s.ffi I fs
      (fun r fs' I' => Runs (fun i => bif etaTest fs ctor t then rescueEta2 (O i) (Wh i) major ctor t else pure major) fs r fs' ∧ VOK fs' r ∧ x = I'.V r) s := fun q =>
    ⟨_, rfl, major, fs, I, ty, ⟨by rw [q]; exact Runs.pure _ _, hm, rfl⟩, EStep.refl h⟩
  unfold etaResc
  obtain ⟨w, fl, r1, -, -, r2, r3, -, r4⟩ := hMj.row _ _ _ _ _ t h ht
  refine wp_ev (a := w) (by exact r1) (wp_ev (a := fl) (by exact r2) (wp_ite (fun q => wp_pure (no ?_)) fun q2 => ?_))
  · have q := (r4 hk4).mp q
    unfold etaTest
    cases (fs.ct t).tbl with
    | none => rfl
    | some p => exact decide_eq_false fun z => by rw [q] at z; exact nomatch z.1
  have he : (fs.ct t).eta = true := by
    cases z : (fs.ct t).eta with
    | true => rfl
    | false => exact absurd ((r4 hk4).mpr z) q2
  refine wp_ev (a := w) (by exact r1) (wp_ev (a := fl) (by exact r2) (wp_ite (fun q => wp_pure (no ?_)) fun q => ?_))
  · unfold etaTest; rw [r3.mp q]
  obtain ⟨⟨tc, np, nf, nl⟩, htb⟩ : ∃ p, (fs.ct t).tbl = some p := by
    cases z : (fs.ct t).tbl with
    | some p => exact ⟨p, rfl⟩
    | none => exact absurd (r3.mpr z) q
  clear q
  have hT : etaTest fs ctor t = decide ((fs.ct t).eta = true ∧ fs.atoms.name tc = fs.atoms.name ctor ∧ (fs.ct ctor).lps = (fs.ct t).lps) := by
    unfold etaTest; rw [htb]
  obtain ⟨w', w1, -, -, -, -, -, w2⟩ := hCt.row _ _ _ _ _ t h ht
  obtain ⟨u0, -, -, -, u1, -⟩ := w2 tc np nf nl htb
  refine wp_ev (a := w') (by exact w1) (wp_ev (a := nw tc) (by exact u1) (wp_ite (fun q => wp_pure (no ?_)) fun q => ?_))
  · rw [hT]; exact decide_eq_false fun z => q (by rw [hMj.name _ _ _ _ _ h _ _ z.2.1]; rfl)
  obtain rfl : tc = ctor := nw_inj (by omega) (by omega) (Decidable.byContradiction q)
  clear q
  obtain ⟨v, v', p, p', v1, v2, v3, v4, v5⟩ := hMj.lps _ _ _ _ _ tc t h hc ht
  refine wp_ev (a := v) (by exact v1) (wp_ev (a := p) (by exact v3) (wp_ev (a := v') (by exact v2) (wp_ev (a := p') (by exact v4) (wp_ite (fun q => wp_pure (no ?_)) fun q => ?_))))
  · rw [hT]; exact decide_eq_false fun z => q (v5.mpr z.2.2)
  have hT := hT.trans (decide_eq_true ⟨he, rfl, v5.mp (Decidable.byContradiction q)⟩)
  refine (etaGo_wp (Wh := Wh) hctx hops hV hE hCt hMj hW hWn hInf hWh hN h hm hc ht htb).imp ?_ fun _ _ _ x => x
  rintro z s5 ⟨x, rfl, r, fs5, I5, ty5, ⟨k1, k2, k3⟩, k4⟩
  exact ⟨x, rfl, r, fs5, I5, ty5, ⟨by rw [hT]; exact k1, k2, k3⟩, k4⟩

end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.etaResc_wp
