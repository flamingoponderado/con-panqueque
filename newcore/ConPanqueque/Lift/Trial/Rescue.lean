import ConPanqueque.Lift.Trial.Major

/-!
# Trial: the K rescue of `major_to_ctor`

`MjRd` lists the facts on the tables that the rescues read.  `InferAt`, `ConvAt` and `PrfAt` are the contracts of cheap inference, conversion and
`is_proof`.  **`kResc_wp`**: the K branch of `major_to_ctor` is the model's `rescueK2`.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open NM.L2 (FCell AtomOps Atoms VRec K VOK rowD Orc6 applyAll2 whnf2 mkApp2 internV kHead fabM rescueK2)

variable {σ : Type}

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A} {Sx : Nat → NM.L2.Steps}
  {O : Nat × Nat → Orc6} {Wh : Nat × Nat → Nat → K Nat} {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- **What the rescues read in the tables**, besides `CtRd` and `CtorRd`. -/
structure MjRd (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (nn : Nat) : Prop where
  name : ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State), EPre L T nn ty b s I fs → ∀ i j, fs.atoms.name i = fs.atoms.name j → i = j
  nil : ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (ls : Nat), EPre L T nn ty b s I fs → ls < fs.atoms.nls → (fs.atoms.lvls ls = [] ↔ ls = 0)
  row : ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (c : Nat), EPre L T nn ty b s I fs → c < 2 ^ 27 →
    ∃ w fl, ld32 C s.mem (98784247808 + nw c <<< (2 : Nat)) = some w ∧ ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 16) = some (nw (fs.ct c).nlps) ∧
      (fs.ct c).nlps < 2 ^ 32 ∧ ld8 C s.mem (94489280512 + w <<< (7 : Nat) + 1) = some fl ∧ (fl &&& 16 = 0 ↔ (fs.ct c).tbl = none) ∧
      (fl &&& 8 = 0 ↔ (fs.ct c).isk = false) ∧ ((fs.ct c).kind = 4 → (fl &&& 2 = 0 ↔ (fs.ct c).eta = false))
  lps : ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (c c' : Nat), EPre L T nn ty b s I fs → c < 2 ^ 27 → c' < 2 ^ 27 →
    ∃ w w' p p', ld32 C s.mem (98784247808 + nw c <<< (2 : Nat)) = some w ∧ ld32 C s.mem (98784247808 + nw c' <<< (2 : Nat)) = some w' ∧
      ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 12) = some p ∧ ld32 C s.mem (94489280512 + w' <<< (7 : Nat) + 12) = some p' ∧
      (p = p' ↔ (fs.ct c).lps = (fs.ct c').lps)

/-- Cheap inference, `infer_val_p`. -/
def InferAt (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (O : Nat × Nat → Orc6) (nn N : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (v : Nat), s.clock < N → EPre L T nn ty b s I fs → VOK fs v →
    wp (Fd C Nm.prog (nm [105, 110, 102, 101, 114, 95, 118, 97, 108, 95, 112]) [I.V v]) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun r fs' I' => Runs (fun i => (O i).inferIO v) fs r fs' ∧ VOK fs' r ∧ x = I'.V r) s') X s

/-- Conversion of types, `conv_ty`. -/
def ConvAt (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (O : Nat × Nat → Orc6) (nn N : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (u v : Nat), s.clock < N → EPre L T nn ty b s I fs → VOK fs u → VOK fs v →
    wp (Fd C Nm.prog (nm [99, 111, 110, 118, 95, 116, 121]) [I.V u, I.V v]) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun r fs' _ => Runs (fun i => (O i).conv u v) fs r fs' ∧ (x = 0 ↔ r = false)) s') X s

/-- `is_proof`. -/
def PrfAt (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (O : Nat × Nat → Orc6) (nn N : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (v : Nat), s.clock < N → EPre L T nn ty b s I fs → VOK fs v →
    wp (Fd C Nm.prog (nm [105, 115, 95, 112, 114, 111, 111, 102]) [I.V v]) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun r fs' _ => Runs (fun i => (O i).isProof v) fs r fs' ∧ (x = 0 ↔ r = false)) s') X s

/-! ### The model's K rescue, cut at the reduced type -/

/-- After the candidate is built. -/
def kEnd (o : Orc6) (major tmaj fab : Nat) : K Nat :=
  o.inferIO fab >>= fun tf => o.conv tmaj tf >>= fun b => match b with
    | false => pure major
    | true => o.isProof major >>= fun p => match p with
      | false => pure major
      | true => pure fab

/-- At the reduced type of the major premise. -/
def kRest (o : Orc6) (major ctor t tmaj : Nat) : K Nat :=
  K.read (fun s => kHead s ctor t tmaj) >>= fun q => match q with
    | none => pure major
    | some (lsh, targs) => K.lift (fabM ctor lsh targs) >>= fun fab => kEnd o major tmaj fab

theorem rescueK_cut (o : Orc6) (wh : Nat → K Nat) (major ctor t : Nat) :
    rescueK2 o wh major ctor t = o.inferIO major >>= fun tm => wh tm >>= fun tmaj => kRest o major ctor t tmaj := rfl

theorem runs_kRest_none {major ctor t tmaj : Nat} (h : kHead fs ctor t tmaj = none) : Runs (fun i => kRest (O i) major ctor t tmaj) fs major fs :=
  (Runs.pure major fs).eq fun i => by unfold kRest; rw [read_bind, h]

theorem runs_kRest_some {major ctor t tmaj lsh fab r : Nat} {targs : List Nat} {fs1 fs' : NM.L2.State} (h : kHead fs ctor t tmaj = some (lsh, targs))
    (hf : fabM ctor lsh targs fs = .ok (fab, fs1)) (hr : Runs (fun i => kEnd (O i) major tmaj fab) fs1 r fs') :
    Runs (fun i => kRest (O i) major ctor t tmaj) fs r fs' :=
  ((runs_lift (m := fun _ => fabM ctor lsh targs) (K0 := 0) fun _ _ => hf).bind (g := fun i fab => kEnd (O i) major tmaj fab) hr).eq fun i => by
    unfold kRest; rw [read_bind, h]

/-- `apply_all` over the first `n` arguments of a value, unless `n = 0`, as the rescues do it. -/
theorem apply_if_wp (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    {N : Nat} (hW : WhAt L T Sx nn N) (hN : s.clock ≤ N) (h : EPre L T nn ty b s I fs) {hd c ls v n : Nat} {hdw vw : W} (hh : VOK fs hd)
    (hr : fs.vals[hd]? = some (.const c ls)) (hv : VOK fs v) (hn : n ≤ (argsD fs v).length) (hn32 : n < 2 ^ 32) (e1 : hdw = I.V hd) (e2 : vw = I.V v)
    {Q : SR → St σ → Prop} (G : W → List W)
    (hQ : ∀ (fab : Nat) (s' : St σ) (I' : IdMap) (fs' : NM.L2.State) (ty' : Gh), s'.clock ≤ N → mkApp2 hd ((argsD fs v).take n) fs = .ok (fab, fs') → VOK fs' fab →
      EStep L T nn ty b s.mem s.ffi I fs ty' s' I' fs' → Q (.norm (G (I'.V fab))) s') :
    wp (if nw n = 0 then PM.pure (SR.norm (G hdw)) else PM.ev (fun s => ld32 C s.mem (vw <<< (5 : Nat))) fun y =>
      (Fd C Nm.prog (nm [97, 112, 112, 108, 121, 95, 97, 108, 108]) [hdw, y <<< (2 : Nat), nw n]).call (fun w5 => PM.pure (SR.norm (G w5))) PM.throw) Q X s := by
  subst e1 e2
  refine wp_ite (fun q => wp_pure ?_) fun q => ?_
  · obtain rfl : n = 0 := nw_inj hn32 (by decide) q
    exact hQ hd s I fs ty hN (by rw [List.take_zero]; rfl) hh (EStep.refl h)
  · have n0 : n ≠ 0 := fun e => q (by rw [e]; rfl)
    obtain ⟨h0, as, hvr⟩ : ∃ h0 as, fs.vals[v]? = some (.app h0 as) := by
      have : 0 < (argsD fs v).length := by omega
      unfold argsD at this
      split at this
      · rename_i h0 as hr'; exact ⟨h0, as, hr'⟩
      · exact absurd this (Nat.lt_irrefl _)
    have ea : argsD fs v = as := by unfold argsD; rw [hvr]
    rw [ea] at hn hQ
    obtain ⟨w, w1, -⟩ := apply_const_eng hctx hops hV hE hW hN h hh hr hv hvr hn
    obtain ⟨w', w1', hw⟩ := apply_const_eng (s := s.dec) hctx hops hV hE hW (Nat.le_trans (Nat.sub_le _ _) hN) h.dec hh hr hv hvr hn
    obtain rfl : w = w' := Option.some.inj (w1.symm.trans w1')
    refine wp_ev (a := w) (by exact w1) (wp_callC (N := N) hN (fun _ => hw) ?_)
    rintro _ s1 hc1 ⟨fab, fs1, I1, ty1, ⟨a1, a2, rfl⟩, a3⟩
    exact wp_pure (hQ fab s1 I1 fs1 ty1 hc1 a1 a2 a3)

/-- The K branch of `major_to_ctor`; `x` is the recursor and the major premise. -/
noncomputable def kResc (C : Ctx) (x : List W) (rl ctor tt : W) : PM σ SR :=
  (Fd C Nm.prog (nm [105, 110, 102, 101, 114, 95, 118, 97, 108, 95, 112]) [x.getD 1 0]).call (fun w => PM.ev (fun s => ld8 C s.mem (w <<< (5 : Nat) + 20)) fun v_10 => if
  v_10 = 10 then PM.pure (SR.retv (x.getD 1 0)) else PM.popS List.tail ((Fd C Nm.prog (nm [119, 104, 110, 102]) [w]).call (fun w_1 => PM.popS List.tail ((Nm.l_head_of C
  w_1).call (fun w_2 => PM.ev (fun s => ld8 C s.mem (w_2 <<< (5 : Nat) + 20)) fun v_11 => if v_11 ≠ 6 then PM.pure (SR.retv (x.getD 1 0)) else PM.ev (fun s => ld32 C s.mem
  (w_2 <<< (5 : Nat))) fun v_12 => if v_12 ≠ tt then PM.pure (SR.retv (x.getD 1 0)) else PM.ev (fun s => ld32 C s.mem (98784247808 + ctor <<< (2 : Nat))) fun v_13 => PM.ev
  (fun s => ld32 C s.mem (94489280512 + v_13 <<< (7 : Nat) + 16)) fun v_14 => PM.ev (fun s => ld32 C s.mem (w_2 <<< (5 : Nat) + 4)) fun v_15 => PM.ev (fun s => ld32 C s.mem
  (91268055040 + v_15 <<< (4 : Nat) + 4)) fun v_16 => if v_14 ≠ v_16 then PM.pure (SR.retv (x.getD 1 0)) else PM.ev (fun s => ld32 C s.mem (98784247808 + ctor <<< (2 :
  Nat))) fun v_17 => PM.ev (fun s => ld32 C s.mem (94489280512 + v_17 <<< (7 : Nat) + 36)) fun v_18 => PM.popS (fun vs => vs.tail.tail) ((Nm.l_nargs_of C w_1).call (fun w_3
  => if w_3 < v_18 then PM.pure (SR.retv (x.getD 1 0)) else PM.ev (fun s => ld32 C s.mem (w_2 <<< (5 : Nat) + 4)) fun v_19 => PM.popS List.tail ((Nm.l_mk_const C ctor
  v_19).call (fun w_4 => PM.popS (fun vs => vs.tail.tail) ((if v_18 = 0 then PM.pure (SR.norm (w_4 :: w_4 :: w_3 :: v_18 :: w_2 :: w_1 :: w :: tt :: ctor :: rl :: x)) else
  PM.ev (fun s => ld32 C s.mem (w_1 <<< (5 : Nat))) fun y => (Fd C Nm.prog (nm [97, 112, 112, 108, 121, 95, 97, 108, 108]) [w_4, y <<< (2 : Nat), v_18]).call (fun w_5 =>
  PM.pure (SR.norm (w_5 :: w_4 :: w_3 :: v_18 :: w_2 :: w_1 :: w :: tt :: ctor :: rl :: x))) PM.throw).seqS fun x => (Fd C Nm.prog (nm [105, 110, 102, 101, 114, 95, 118,
  97, 108, 95, 112]) [x.getD 0 0]).call (fun w => PM.popS List.tail ((Fd C Nm.prog (nm [99, 111, 110, 118, 95, 116, 121]) [x.getD 5 0, w]).call (fun w_5 => if w_5 = 0 then
  PM.pure (SR.retv (x.getD 11 0)) else PM.popS List.tail (((Fd C Nm.prog (nm [105, 115, 95, 112, 114, 111, 111, 102]) [x.getD 11 0]).call (fun w_6 => PM.pure (SR.norm (w_6
  :: w :: x))) PM.throw).seqS fun x => if x.getD 0 0 = 0 then PM.pure (SR.retv (x.getD 13 0)) else PM.pure (SR.retv (x.getD 2 0)))) PM.throw)) PM.throw)) PM.throw))
  PM.throw)) PM.throw)) PM.throw)) PM.throw

set_option maxHeartbeats 2000000 in
/-- **The K branch** is the model's `rescueK2`. -/
theorem kResc_wp (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    (hCt : CtRd L T nn) (hCr : CtorRd L T nn) (hMj : MjRd L T nn) {N : Nat} (hW : WhAt L T Sx nn N) (hWn : WnAt L T Sx nn N) (hInf : InferAt L T O nn N)
    (hCv : ConvAt L T O nn N) (hPf : PrfAt L T O nn N) (hWh : ∀ i v, Wh i v = whnf2 ops (Sx i.1) i.2 v)
    (hN : s.clock ≤ N) (h : EPre L T nn ty b s I fs) {major ctor t : Nat} {cw rl : W} (hm : VOK fs major) (hc : ctor < 2 ^ 27) (hk5 : (fs.ct ctor).kind = 5)
    (ht : t < 2 ^ 27) :
    wp (kResc C [cw, I.V major] rl (nw ctor) (nw t)) (fun z s' => ∃ x, z = .retv x ∧ ERes L T nn ty b s.mem s.ffi I fs
      (fun r fs' I' => Runs (fun i => rescueK2 (O i) (Wh i) major ctor t) fs r fs' ∧ VOK fs' r ∧ x = I'.V r) s') X s := by
  have ret : ∀ {s' : St σ} {ty' : Gh} {I' : IdMap} {fs' : NM.L2.State}, EStep L T nn ty b s.mem s.ffi I fs ty' s' I' fs' →
      Runs (fun i => rescueK2 (O i) (Wh i) major ctor t) fs major fs' → ∃ x, SR.retv (I.V major) = .retv x ∧ ERes L T nn ty b s.mem s.ffi I fs
      (fun r fs' I' => Runs (fun i => rescueK2 (O i) (Wh i) major ctor t) fs r fs' ∧ VOK fs' r ∧ x = I'.V r) s' := fun {s' ty' I' fs'} st q =>
    ⟨_, rfl, major, fs', I', ty', ⟨q, ⟨hm.1, st.le.vlt hm.2⟩, (st.ext.V major hm.2).symm⟩, st⟩
  unfold kResc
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
  have b1 : Runs (fun i => Wh i tm) fs1 tmaj fs2 := b1.eq fun i => by rw [hWh]
  have st2 := a3.trans b3
  have ect : fs2.ct = fs.ct := st2.le.ct
  have run : ∀ {r fs'}, Runs (fun i => kRest (O i) major ctor t tmaj) fs2 r fs' → Runs (fun i => rescueK2 (O i) (Wh i) major ctor t) fs r fs' := fun q =>
    a1.bind (g := fun i tm => Wh i tm >>= fun tmaj => kRest (O i) major ctor t tmaj) (b1.bind (g := fun i tmaj => kRest (O i) major ctor t tmaj) q)
  -- its head
  obtain ⟨mh, -, hh, hmh, -, -⟩ := st2.pre.headArgs b2
  have hrm : fs2.vals[mh]? = some (fs2.vals[mh]'hmh.2) := Array.getElem?_eq_getElem hmh.2
  generalize fs2.vals[mh]'hmh.2 = rm at hrm
  refine wp_popS (wp_callC (N := N) hc2 (fun _ => head_of_wp st2.pre.dec b2) ?_)
  rintro _ s3 hc3 ⟨rfl, rfl⟩
  have hp2 := st2.pre.dec
  have st2' : EStep L T nn ty b s.mem s.ffi I fs ty2 s2.dec I2 fs2 := st2.at rfl rfl
  obtain ⟨g1, g2⟩ := hp2.vtag hmh.1 hrm
  rw [hh]
  refine wp_ev (a := tagW rm) (by exact g1) (wp_ite (fun q => wp_pure (ret st2' (run (runs_kRest_none ?_)))) fun q => ?_)
  · unfold kHead; rw [hh, NM.L2.rowD_of hrm]
    cases rm with
    | const c' ls' => exact absurd rfl q
    | _ => rfl
  obtain ⟨c', ls, rfl⟩ := tagW_const g2 (Decidable.byContradiction q)
  clear q
  obtain ⟨g3, g4, -⟩ := hp2.vrow hmh.1 hrm rfl
  have hK : kHead fs2 ctor t tmaj = if fs2.atoms.name c' = fs2.atoms.name t ∧ (fs2.ct ctor).nlps = (fs2.atoms.lvls ls).length ∧
      (fs2.ct ctor).cnp ≤ (argsD fs2 tmaj).length then some (ls, (argsD fs2 tmaj).take (fs2.ct ctor).cnp) else none := by
    unfold kHead; rw [hh, NM.L2.rowD_of hrm]
  refine wp_ev (a := nw c') (by exact g3) (wp_ite (fun q => wp_pure (ret st2' (run (runs_kRest_none ?_)))) fun q => ?_)
  · rw [hK]; exact ite_eq_right fun z => q (by rw [hMj.name _ _ _ _ _ hp2 _ _ z.1])
  obtain rfl : c' = t := nw_inj (by have := g2.1; omega) (by omega) (Decidable.byContradiction q)
  clear q
  have hls : ls < fs2.atoms.nls := hp2.wf.rows _ _ hrm
  obtain ⟨n1, n2⟩ := hCt.len _ _ _ _ _ ls hp2 hls
  obtain ⟨w, -, r1, r2, r3, -⟩ := hMj.row _ _ _ _ _ ctor hp2 hc
  refine wp_ev (a := w) (by exact r1) (wp_ev (a := nw (fs2.ct ctor).nlps) (by exact r2) (wp_ev (a := nw ls) (by exact g4) (wp_ev (a := nw (fs2.atoms.lvls ls).length) (by exact n1)
    (wp_ite (fun q => wp_pure (ret st2' (run (runs_kRest_none ?_)))) fun q => ?_))))
  · rw [hK]; exact ite_eq_right fun z => q (by rw [z.2.1])
  have hnl : (fs2.ct ctor).nlps = (fs2.atoms.lvls ls).length := nw_inj r3 n2 (Decidable.byContradiction q)
  clear q
  obtain ⟨p, d1, -, hrowj⟩ := hCr _ _ _ _ _ ctor hp2 hc (by rw [ect]; exact hk5)
  obtain ⟨⟨w', i1, i2, -, -⟩, -⟩ := hrowj _ _ _ _ _ hp2 rfl
  refine wp_ev (a := w') (by exact i1) (wp_ev (a := nw (fs2.ct ctor).cnp) (by exact i2) (wp_popS (wp_callC (N := N) hc3 (fun _ => nargs_of_wp hp2.dec b2) ?_)))
  rintro _ s4 hc4 ⟨rfl, rfl, hal⟩
  have eal : (BitVec.ofNat 64 (argsD fs2 tmaj).length).toNat = (argsD fs2 tmaj).length := by rw [BitVec.toNat_ofNat]; omega
  have st4 : EStep L T nn ty b s.mem s.ffi I fs ty2 s2.dec.dec I2 fs2 := st2.at rfl rfl
  refine wp_ite (fun q => wp_pure (ret st4 (run (runs_kRest_none ?_)))) fun q => ?_
  · rw [BitVec.lt_def, eal, nw_toNat (by omega)] at q
    rw [hK]; exact ite_eq_right fun z => by have := z.2.2; omega
  have hnp : (fs2.ct ctor).cnp ≤ (argsD fs2 tmaj).length := by rw [BitVec.lt_def, eal, nw_toNat (by omega)] at q; omega
  clear q
  have hK := hK.trans (ite_eq_left ⟨rfl, hnl, hnp⟩)
  -- the candidate
  refine wp_ev (a := nw ls) (by exact g4) (wp_popS (wp_callC (N := N) hc4 (fun _ => mk_const_eng hV hp2.dec.dec hc hls g2.2) ?_))
  rintro _ s5 hc5 ⟨h0, fs5, I5, ty5, ⟨c1, c2, c3, rfl⟩, c4⟩
  have c4 : EStep L T nn ty2 b s2.mem s2.ffi I2 fs2 ty5 s5 I5 fs5 := c4
  have hv5 : VOK fs5 tmaj := ⟨b2.1, c4.le.vlt b2.2⟩
  have ea5 : argsD fs5 tmaj = argsD fs2 tmaj := by
    unfold argsD
    rw [c4.le.vals tmaj _ (Array.getElem?_eq_getElem b2.2), Array.getElem?_eq_getElem b2.2]
  refine wp_popS (wp_seqI (fun vs s' => ∃ fab ty6 I6 fs6, vs = I6.V fab :: I5.V h0 :: BitVec.ofNat 64 (argsD fs2 tmaj).length :: nw (fs2.ct ctor).cnp :: I2.V mh :: I2.V tmaj ::
      I1.V tm :: nw c' :: nw ctor :: rl :: [cw, I.V major] ∧ s'.clock ≤ N ∧ EStep L T nn ty b s.mem s.ffi I fs ty6 s' I6 fs6 ∧ VOK fs6 fab ∧ VOK fs6 tmaj ∧
      I6.V tmaj = I2.V tmaj ∧ fabM ctor ls ((argsD fs2 tmaj).take (fs2.ct ctor).cnp) fs2 = .ok (fab, fs6)) ?_ ?_)
  · refine apply_if_wp hctx hops hV hE hW hc5 c4.pre c2 c3 hv5 (by rw [ea5]; exact hnp) d1 rfl (c4.ext.V tmaj b2.2).symm
      (fun x => x :: I5.V h0 :: BitVec.ofNat 64 (argsD fs2 tmaj).length :: nw (fs2.ct ctor).cnp :: I2.V mh :: I2.V tmaj :: I1.V tm :: nw c' :: nw ctor :: rl :: [cw, I.V major]) ?_
    intro fab s6 I6 fs6 ty6 k1 k2 k3 k4
    rw [ea5] at k2
    refine ⟨fab, ty6, I6, fs6, rfl, k1, (st2.trans c4).trans k4, k3, ⟨hv5.1, k4.le.vlt hv5.2⟩, (k4.ext.V tmaj hv5.2).trans (c4.ext.V tmaj b2.2), ?_⟩
    unfold fabM
    rw [c1]; exact k2
  rintro _ s6 ⟨fab, ty6, I6, fs6, rfl, hc6, st6, e1, e2, e3, e4⟩
  have run6 : ∀ {r fs'}, Runs (fun i => kEnd (O i) major tmaj fab) fs6 r fs' → Runs (fun i => rescueK2 (O i) (Wh i) major ctor c') fs r fs' := fun q =>
    run (runs_kRest_some hK e4 q)
  -- its type, and the comparison
  show wp ((Fd C Nm.prog (nm [105, 110, 102, 101, 114, 95, 118, 97, 108, 95, 112]) [I6.V fab]).call _ _) _ _ _
  refine wp_callC (N := N) hc6 (fun hlt => hInf ty6 b s6.dec I6 fs6 fab hlt st6.pre.dec e1) ?_
  rintro _ s7 hc7 ⟨tf, fs7, I7, ty7, ⟨j1, j2, rfl⟩, j3⟩
  have j3 : EStep L T nn ty6 b s6.mem s6.ffi I6 fs6 ty7 s7 I7 fs7 := j3
  have e27 : I2.V tmaj = I7.V tmaj := (e3.symm.trans (j3.ext.V tmaj e2.2).symm)
  refine wp_popS ?_
  show wp ((Fd C Nm.prog (nm [99, 111, 110, 118, 95, 116, 121]) [I2.V tmaj, I7.V tf]).call _ _) _ _ _
  rw [e27]
  refine wp_callC (N := N) hc7 (fun hlt => hCv ty7 b s7.dec I7 fs7 tmaj tf hlt j3.pre.dec ⟨e2.1, j3.le.vlt e2.2⟩ j2) ?_
  rintro x s8 hc8 ⟨ok, fs8, I8, ty8, ⟨l1, l2⟩, l3⟩
  have l3 : EStep L T nn ty7 b s7.mem s7.ffi I7 fs7 ty8 s8 I8 fs8 := l3
  have st8 := (st6.trans j3).trans l3
  have run8 : ∀ {r fs'}, Runs (fun i => (match ok with
      | false => pure major
      | true => (O i).isProof major >>= fun p => match p with
        | false => pure major
        | true => pure fab : K Nat)) fs8 r fs' → Runs (fun i => kEnd (O i) major tmaj fab) fs6 r fs' := fun q =>
    j1.bind (g := fun i tf => (O i).conv tmaj tf >>= fun b => match b with
      | false => pure major
      | true => (O i).isProof major >>= fun p => match p with
        | false => pure major
        | true => pure fab) (l1.bind (g := fun i b => match b with
      | false => pure major
      | true => (O i).isProof major >>= fun p => match p with
        | false => pure major
        | true => pure fab) q)
  refine wp_ite (fun q => wp_pure (ret st8 (run6 (run8 ?_)))) fun q => wp_popS ?_
  · rw [l2.mp q]; exact Runs.pure _ _
  obtain rfl : ok = true := by
    cases ok with
    | true => rfl
    | false => exact absurd (l2.mpr rfl) q
  clear q
  -- `is_proof`
  have hm8 : VOK fs8 major := ⟨hm.1, st8.le.vlt hm.2⟩
  have em8 : I.V major = I8.V major := (st8.ext.V major hm.2).symm
  refine wp_seqS ?_
  show wp ((Fd C Nm.prog (nm [105, 115, 95, 112, 114, 111, 111, 102]) [I.V major]).call _ _) _ _ _
  rw [em8]
  refine wp_callC (N := N) hc8 (fun hlt => hPf ty8 b s8.dec I8 fs8 major hlt l3.pre.dec hm8) ?_
  rintro y s9 hc9 ⟨pr, fs9, I9, ty9, ⟨m1, m2⟩, m3⟩
  have m3 : EStep L T nn ty8 b s8.mem s8.ffi I8 fs8 ty9 s9 I9 fs9 := m3
  have st9 := st8.trans m3
  have run9 : ∀ {r fs'}, Runs (fun _ => (match pr with
        | false => pure major
        | true => pure fab : K Nat)) fs9 r fs' → Runs (fun i => rescueK2 (O i) (Wh i) major ctor c') fs r fs' := fun q =>
    run6 (run8 (m1.bind (g := fun _ p => match p with
        | false => pure major
        | true => pure fab) q))
  rw [← em8]
  refine wp_pure (wp_ite (fun q => wp_pure (ret st9 (run9 ?_))) fun q => wp_pure ?_)
  · rw [m2.mp q]; exact Runs.pure _ _
  obtain rfl : pr = true := by
    cases pr with
    | true => rfl
    | false => exact absurd (m2.mpr rfl) q
  have st69 := (j3.trans l3).trans m3
  exact ⟨I6.V fab, rfl, fab, fs9, I9, ty9, ⟨run9 (Runs.pure _ _), ⟨e1.1, st69.le.vlt e1.2⟩, (st69.ext.V fab e1.2).symm⟩, st9⟩

end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.kResc_wp
