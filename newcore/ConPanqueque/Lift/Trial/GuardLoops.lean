import ConPanqueque.Lift.Trial.TyIoOps
import ConPanqueque.Lift.Trial.Walk
import ConPanqueque.Lift.Trial.Zww

/-!
# Trial: the loops of `check_proj_guard`

`params_wp`: the parameters of the constructor's type are opened.  `fields_wp`: the domains of the fields the projection may depend on are collected on the
scratch stack.  `rowsOk_wp`: each of them has a sort that is zero where the sort of the structure is.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr ne_of_toNat relName slot4 slot4_toNat slot4_shift lo32_small)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps InstOps LvlCmp Atoms VRec K VOK T2 domM fresh2 piCod2 vdOf piKids sortRow rowD usesVar openParams2 guardRows2 rowOk2 rowsOk2 whnf2)

variable {σ : Type}

/-! ### The model's side -/

section
variable {ops : AtomOps} {cmp : LvlCmp} {Wh Iv : Nat × Nat → Nat → K Nat} {fs fs1 fs2 fs3 fs4 : NM.L2.State}

theorem Runs.det {α : Type} {k : Nat × Nat → K α} {a a' : α} (h : Runs k fs a fs1) (h' : Runs k fs a' fs2) : a = a' ∧ fs1 = fs2 := by
  obtain ⟨N, g, h⟩ := h
  obtain ⟨N', g', h'⟩ := h'
  have q := (h (max N N', max N N') (Nat.le_max_left _ _) (Nat.le_max_left _ _)).symm.trans (h' _ (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  injection q with q1 q2
  exact ⟨q1, q2⟩

theorem runs_op_zero {i ct : Nat} : Runs (fun k => openParams2 ops k.1 0 i ct) fs ct fs := (Runs.pure ct fs).eq fun _ => by rw [openParams2]

theorem runs_op_succ {n i ct pd pb f d x cod r : Nat} (hk : piKids fs ct = some (pd, pb, f)) (h1 : Runs (fun k => K.lift (domM ops k.1 (.val ct) pd f)) fs d fs1)
    (h2 : fresh2 i d fs1 = .ok (x, fs2)) (h3 : Runs (fun k => piCod2 ops k.1 pb f x) fs2 cod fs3) (h4 : Runs (fun k => openParams2 ops k.1 n (i + 1) cod) fs3 r fs4) :
    Runs (fun k => openParams2 ops k.1 (n + 1) i ct) fs r fs4 := by
  refine Runs.eq ((Runs.read (fun s => piKids s ct) fs).bind (g := fun k q => match q with
      | some (d, b, pf) => K.lift (domM ops k.1 (.val ct) d pf) >>= fun dom => K.lift (fresh2 i dom) >>= fun x => piCod2 ops k.1 b pf x >>= fun cod => openParams2 ops k.1 n (i + 1) cod
      | none => K.fail .internal) ?_) fun k => by rw [openParams2]; rfl
  rw [hk]
  exact h1.bind (g := fun k dom => K.lift (fresh2 i dom) >>= fun x => piCod2 ops k.1 pb f x >>= fun cod => openParams2 ops k.1 n (i + 1) cod)
    ((runs_lift (m := fun _ => fresh2 i d) (K0 := 0) fun _ _ => h2).bind (g := fun k x => piCod2 ops k.1 pb f x >>= fun cod => openParams2 ops k.1 n (i + 1) cod)
      (h3.bind (g := fun k cod => openParams2 ops k.1 n (i + 1) cod) h4))

theorem runs_gr_zero {i ct pd pb f d : Nat} (hk : piKids fs ct = some (pd, pb, f)) (h1 : Runs (fun k => K.lift (domM ops k.1 (.val ct) pd f)) fs d fs1) :
    Runs (fun k => guardRows2 ops k.1 0 i ct) fs [d] fs1 := by
  refine Runs.eq ((Runs.read (fun s => piKids s ct) fs).bind (g := fun k q => match q with
      | some (d, _, pf) => K.lift (domM ops k.1 (.val ct) d pf) >>= fun dom => pure [dom]
      | none => K.fail .internal) ?_) fun k => by rw [guardRows2]; rfl
  rw [hk]
  exact h1.bind (g := fun _ dom => pure [dom]) (Runs.pure _ _)

theorem runs_gr_succ {j i ct pd pb f d x cod : Nat} {rs : List Nat} (hk : piKids fs ct = some (pd, pb, f)) (h1 : Runs (fun k => K.lift (domM ops k.1 (.val ct) pd f)) fs d fs1)
    (h2 : fresh2 i d fs1 = .ok (x, fs2)) (h3 : Runs (fun k => piCod2 ops k.1 pb f x) fs2 cod fs3) (h4 : Runs (fun k => guardRows2 ops k.1 j (i + 1) cod) fs3 rs fs4) :
    Runs (fun k => guardRows2 ops k.1 (j + 1) i ct) fs (if usesVar fs1 pb = true then d :: rs else rs) fs4 := by
  refine Runs.eq ((Runs.read (fun s => piKids s ct) fs).bind (g := fun k q => match q with
      | some (d, b, pf) => K.lift (domM ops k.1 (.val ct) d pf) >>= fun dom => K.read (fun s => usesVar s b) >>= fun u => K.lift (fresh2 i dom) >>= fun x =>
          piCod2 ops k.1 b pf x >>= fun cod => guardRows2 ops k.1 j (i + 1) cod >>= fun rows => pure (if u = true then dom :: rows else rows)
      | none => K.fail .internal) ?_) fun k => by rw [guardRows2]; rfl
  rw [hk]
  exact h1.bind (g := fun k dom => K.read (fun s => usesVar s pb) >>= fun u => K.lift (fresh2 i dom) >>= fun x =>
      piCod2 ops k.1 pb f x >>= fun cod => guardRows2 ops k.1 j (i + 1) cod >>= fun rows => pure (if u = true then dom :: rows else rows))
    ((Runs.read (fun s => usesVar s pb) fs1).bind (g := fun k u => K.lift (fresh2 i d) >>= fun x =>
      piCod2 ops k.1 pb f x >>= fun cod => guardRows2 ops k.1 j (i + 1) cod >>= fun rows => pure (if u = true then d :: rows else rows))
    ((runs_lift (m := fun _ => fresh2 i d) (K0 := 0) fun _ _ => h2).bind (g := fun k x =>
      piCod2 ops k.1 pb f x >>= fun cod => guardRows2 ops k.1 j (i + 1) cod >>= fun rows => pure (if usesVar fs1 pb = true then d :: rows else rows))
      (h3.bind (g := fun k cod => guardRows2 ops k.1 j (i + 1) cod >>= fun rows => pure (if usesVar fs1 pb = true then d :: rows else rows))
        (h4.bind (g := fun _ rows => pure (if usesVar fs1 pb = true then d :: rows else rows)) (Runs.pure _ _)))))

theorem runs_row {gs d t w l : Nat} (h1 : Runs (fun k => Iv k d) fs t fs1) (hk : (rowD fs1 t).kind ≠ 6) (h2 : Runs (fun k => Wh k t) fs1 w fs2)
    (hs : sortRow fs2 w = some l) : Runs (fun k => rowOk2 cmp (Wh k) (Iv k) gs d) fs (cmp.zww fs2.atoms gs l) fs2 := by
  refine Runs.eq (h1.bind (g := fun k t => K.read (fun s => (rowD s t).kind != 6) >>= fun np => match np with
      | true => Wh k t >>= fun w => K.read (fun s => sortRow s w) >>= fun r => match r with
        | some u => K.read fun s => cmp.zww s.atoms gs u
        | none => K.fail .internal
      | false => K.fail .internal) ((Runs.read (fun s => (rowD s t).kind != 6) fs1).bind ?_)) fun _ => rfl
  rw [show ((rowD fs1 t).kind != 6) = true from bne_iff_ne.mpr hk]
  refine h2.bind (g := fun _ w => K.read (fun s => sortRow s w) >>= fun r => match r with
        | some u => K.read fun s => cmp.zww s.atoms gs u
        | none => K.fail .internal) ((Runs.read (fun s => sortRow s w) fs2).bind ?_)
  rw [hs]
  exact Runs.read (fun s => cmp.zww s.atoms gs l) fs2

theorem runs_rows_cons {gs d : Nat} {ds : List Nat} {r : Bool} (h1 : Runs (fun k => rowOk2 cmp (Wh k) (Iv k) gs d) fs true fs1)
    (h2 : Runs (fun k => rowsOk2 cmp (Wh k) (Iv k) gs ds) fs1 r fs2) : Runs (fun k => rowsOk2 cmp (Wh k) (Iv k) gs (d :: ds)) fs r fs2 :=
  (h1.bind (g := fun k r => match r with
      | true => rowsOk2 cmp (Wh k) (Iv k) gs ds
      | false => pure false) h2).eq fun k => by rw [rowsOk2]; rfl
end

/-! ### The texts of the loops -/

noncomputable def parB (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld8 C s.mem (x.getD 1 0 <<< (5 : Nat) + 20)) fun v => if v ≠ 9 then PM.throw (nm [69, 114, 114]) 9 else
    (Fd C Nm.prog (nm [112, 105, 95, 100, 111, 109]) [x.getD 1 0]).call (fun w => PM.popS List.tail ((Nm.l_fresh C (x.getD 0 0) w).call (fun w3 =>
      PM.popS List.tail ((Fd C Nm.prog (nm [112, 105, 95, 99, 111, 100]) [x.getD 1 0, w3]).call (fun w4 =>
        PM.pure (SR.norm (w3 :: w :: (x.set 0 (x.getD 0 0 + 1)).set 1 w4))) PM.throw)) PM.throw)) PM.throw

noncomputable def fldB (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld8 C s.mem (x.getD 4 0 <<< (5 : Nat) + 20)) fun v => if v ≠ 9 then PM.throw (nm [69, 114, 114]) 9 else
    (Fd C Nm.prog (nm [112, 105, 95, 100, 111, 109]) [x.getD 4 0]).call (fun w => PM.popS List.tail
      ((if x.getD 0 0 = 0 then PM.upd (fun m => st32 C m (x.getD 2 0 + x.getD 1 0 <<< (2 : Nat)) w) (PM.pure (SR.brk (w :: x.set 1 (x.getD 1 0 + 1))))
        else PM.pure (SR.norm (w :: x))).seqS fun x =>
      PM.ev (fun s => ld32 C s.mem (x.getD 5 0 <<< (5 : Nat))) fun v => PM.ev (fun s => ld32 C s.mem (v <<< (4 : Nat) + 4)) fun v => PM.ev (fun s => ld32 C s.mem (v <<< (2 : Nat))) fun v =>
      (if v &&& 1 = 0 then PM.pure (SR.norm x)
        else PM.upd (fun m => st32 C m (x.getD 3 0 + x.getD 2 0 <<< (2 : Nat)) (x.getD 0 0)) (PM.pure (SR.norm (x.set 2 (x.getD 2 0 + 1))))).seqS fun x =>
      (Nm.l_fresh C (x.getD 4 0) (x.getD 0 0)).call (fun w => PM.popS List.tail
        (((Fd C Nm.prog (nm [112, 105, 95, 99, 111, 100]) [x.getD 5 0, w]).call (fun w3 => PM.pure (SR.norm (w :: (x.set 4 (x.getD 4 0 + 1)).set 5 w3))) PM.throw).seqS fun x =>
          PM.pure (SR.norm (x.set 2 (x.getD 2 0 - 1))))) PM.throw)) PM.throw

noncomputable def rowB (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld32 C s.mem (x.getD 2 0 + x.getD 0 0 <<< (2 : Nat))) fun y =>
    (Fd C Nm.prog (nm [105, 110, 102, 101, 114, 95, 118, 97, 108, 95, 112]) [y]).call (fun w => PM.popS List.tail
      ((Fd C Nm.prog (nm [119, 104, 110, 102]) [w]).call (fun w3 => PM.ev (fun s => ld8 C s.mem (w3 <<< (5 : Nat) + 20)) fun v =>
        if v ≠ 1 then PM.throw (nm [69, 114, 114]) 2 else PM.ev (fun s => ld32 C s.mem (w3 <<< (5 : Nat))) fun v => PM.popS List.tail
          ((Fd C Nm.prog (nm [108, 118, 95, 122, 101, 114, 111, 95, 119, 104, 101, 114, 101, 95, 122, 101, 114, 111]) [x.getD 10 0, v]).call (fun w4 =>
            if w4 = 0 then PM.throw (nm [69, 114, 114]) 9 else PM.pure (SR.norm (w3 :: w :: x.set 0 (x.getD 0 0 + 1)))) PM.throw)) PM.throw)) PM.throw

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A} {Sx : Nat → NM.L2.Steps}
  {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- Cheap inference, `infer_val_p`, against a model function `Iv`. -/
def IoPAt (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (Iv : Nat × Nat → Nat → K Nat) (nn N : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (v : Nat), s.clock < N → EPre L T nn ty b s I fs → VOK fs v →
    wp (Fd C Nm.prog (nm [105, 110, 102, 101, 114, 95, 118, 97, 108, 95, 112]) [I.V v]) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun r fs' I' => Runs (fun i => Iv i v) fs r fs' ∧ VOK fs' r ∧ x = I'.V r) s') X s

/-- A new variable stands higher than its level. -/
theorem EPre.fresh_lt (h : EPre L T nn ty b s I fs) {fs0 : NM.L2.State} (hwf : fs0.WF) {l d x : Nat} (hd : VOK fs0 d) (hx : fresh2 l d fs0 = .ok (x, fs)) : l + 1 < fs.vals.size := by
  obtain ⟨-, -, -, -, h1, h2⟩ := NM.L2.fresh2_spec hwf hd hx
  have q := (h.vdep h1).2
  unfold vdOf at q
  rw [h2, NM.L2.fresh_vd] at q
  omega

/-- The bit `NM1` of a node. -/
theorem EPre.nm1 (h : EPre L T nn ty b s I fs) {n : Nat} (hn : n < nn) : ∃ w, ld32 C s.mem (I.N n <<< (2 : Nat)) = some w ∧ (w &&& 1 = 0 ↔ usesVar fs n = false) := by
  obtain ⟨cells, hp, -⟩ := h.far
  have he : fs.nodes[n]? = some (fs.nodes[n]'(hp.evm.nod.sz ▸ hn)) := Array.getElem?_eq_getElem _
  obtain ⟨w, h1, -, h2⟩ := hp.evm.nod.ovf n _ he
  exact ⟨w, h1, by unfold usesVar; rw [he]; exact h2⟩

/-- The rows on the scratch stack survive a step above them. -/
theorem rows_step {b1 : W} {ty1 ty2 : Gh} {s1 s2 : St σ} {I1 I2 : IdMap} {fs1 fs2 : NM.L2.State} {P : List Nat} (h : ArgsAt C s1.mem b (P.map I1.V)) (hP : ∀ x ∈ P, VOK fs1 x)
    (h1 : SSBn ≤ b.toNat) (h2 : b.toNat + 4 * P.length ≤ b1.toNat) (q : EStep L T nn ty1 b1 s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2) :
    ArgsAt C s2.mem b (P.map I2.V) ∧ ∀ x ∈ P, VOK fs2 x := by
  have e : P.map I2.V = P.map I1.V := List.map_congr_left fun x hx => q.ext.V x (hP x hx).2
  exact ⟨by rw [e]; exact argsAt_keep h q.keep h1 (by rw [List.length_map]; exact h2), fun x hx => ⟨(hP x hx).1, q.le.vlt (hP x hx).2⟩⟩

set_option maxHeartbeats 1000000 in
/-- **The first loop**: the parameters. -/
theorem params_wp (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr)) {N : Nat} (hN : s.clock ≤ N)
    (h : EPre L T nn ty b s I fs) {np ct : Nat} {a c : W} {rest : List W} (hnp : np < 2 ^ 32) (hct : VOK fs ct) :
    wp (PM.while (fun x1 _ => some (if x1.getD 0 0 < x1.getD 4 0 then 1 else 0)) (parB C) (0 :: I.V ct :: a :: c :: nw np :: rest)) (fun o s' =>
      ∃ ct' ty' I' fs', o = .norm (nw np :: I'.V ct' :: a :: c :: nw np :: rest) ∧ s'.clock ≤ N ∧ EStep L T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧ VOK fs' ct' ∧
        np < fs'.vals.size ∧ Runs (fun k => openParams2 ops k.1 np 0 ct) fs ct' fs') X s := by
  have hX : ∀ w s, X (nm [69, 114, 114]) w s := h.evc.hX
  refine wp_while (fun vs s' => ∃ l ct1 ty1 I1 fs1, vs = nw l :: I1.V ct1 :: a :: c :: nw np :: rest ∧ l ≤ np ∧ l < fs1.vals.size ∧ s'.clock ≤ N ∧
    EStep L T nn ty b s.mem s.ffi I fs ty1 s' I1 fs1 ∧ VOK fs1 ct1 ∧
    ∀ r fs', Runs (fun k => openParams2 ops k.1 (np - l) l ct1) fs1 r fs' → Runs (fun k => openParams2 ops k.1 np 0 ct) fs r fs') ?_
    ⟨0, ct, ty, I, fs, rfl, Nat.zero_le _, Nat.lt_of_lt_of_le hct.1 (Nat.le_of_lt hct.2), hN, EStep.refl h, hct, fun _ _ q => q⟩
  rintro _ s1 ⟨l, ct1, ty1, I1, fs1, rfl, hl, hlv, hc1, st1, hv1, run⟩
  have lt : (nw l < nw np) ↔ l < np := by rw [BitVec.lt_def, nw_toNat (by omega), nw_toNat hnp]
  refine ⟨if nw l < nw np then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
  · obtain rfl : l = np := by
      refine Nat.le_antisymm hl (Nat.not_lt.mp fun c => ?_)
      rw [ite_eq_left (lt.mpr c)] at q; exact absurd q (by decide)
    rw [Nat.sub_self] at run
    exact ⟨ct1, ty1, I1, fs1, rfl, hc1, st1, hv1, hlv, run _ _ runs_op_zero⟩
  have hl' : l < np := Decidable.byContradiction fun c => q (ite_eq_right fun e => c (lt.mp e))
  clear q lt
  obtain ⟨j, hj⟩ : ∃ j, np - l = j + 1 := ⟨np - l - 1, by omega⟩
  rw [hj] at run
  have hrw : fs1.vals[ct1]? = some (fs1.vals[ct1]'hv1.2) := Array.getElem?_eq_getElem hv1.2
  generalize fs1.vals[ct1]'hv1.2 = rw' at hrw
  obtain ⟨t1, t2⟩ := st1.pre.vtag hv1.1 hrw
  show wp (parB C _) _ _ _
  unfold parB
  refine wp_ev (a := tagW rw') (by exact t1) (wp_ite (fun _ => wp_throw (hX _ _)) fun q9 => ?_)
  obtain ⟨pn, pf, rfl⟩ := tagW_pi t2 (Decidable.byContradiction q9)
  obtain ⟨pd, pb, hP⟩ := st1.pre.piRd hv1 hrw
  have hc1' : s1.dec.clock ≤ N := Nat.le_trans (Nat.sub_le _ _) hc1
  show wp ((Fd C Nm.prog (nm [112, 105, 95, 100, 111, 109]) [I1.V ct1]).call _ _) _ _ _
  refine wp_callC (N := N) hc1' (fun _ => pi_dom_wp hctx hops hV hE st1.pre.dec.dec hv1 hrw ⟨hP.kids, hP.tag, hP.wf, hP.wd, hP.dlt, hP.blt, hP.fr⟩) ?_
  rintro _ s2 hc2 ⟨d, fs2, I2, ty2, ⟨b1, b2, rfl⟩, b3⟩
  have b3 : EStep L T nn ty1 b s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2 := b3
  have hw2 : VOK fs2 ct1 := ⟨hv1.1, b3.le.vlt hv1.2⟩
  have hr2 := b3.le.vals ct1 _ hrw
  have hP2 := hP.step hv1 hrw b3
  refine wp_popS ?_
  show wp ((Nm.l_fresh C (nw l) (I2.V d)).call _ _) _ _ _
  refine wp_callC (N := N) hc2 (fun _ => fresh_wp b3.pre.dec hV (Nat.lt_of_lt_of_le hlv b3.grow.vals) b2) ?_
  rintro _ s3 hc3 ⟨x, fs3, I3, ty3, ⟨c1, c2, rfl⟩, c3⟩
  have c3 : EStep L T nn ty2 b s2.mem s2.ffi I2 fs2 ty3 s3 I3 fs3 := c3
  have hP3 := hP2.step hw2 hr2 c3
  have eV : I3.V ct1 = I1.V ct1 := (c3.ext.V ct1 hw2.2).trans (b3.ext.V ct1 hv1.2)
  refine wp_popS ?_
  show wp ((Fd C Nm.prog (nm [112, 105, 95, 99, 111, 100]) [I1.V ct1, I3.V x]).call _ _) _ _ _
  rw [← eV]
  refine wp_callC (N := N) hc3 (fun _ => pi_cod_wp hctx hops hV hE c3.pre.dec c2 ⟨hP3.kids, hP3.tag, hP3.wf, hP3.wd, hP3.dlt, hP3.blt, hP3.fr⟩) ?_
  rintro _ s4 hc4 ⟨cod, fs4, I4, ty4, ⟨e1, e2, rfl⟩, e3⟩
  have e3 : EStep L T nn ty3 b s3.mem s3.ffi I3 fs3 ty4 s4 I4 fs4 := e3
  refine wp_pure ⟨l + 1, cod, ty4, I4, fs4, ?_, hl', Nat.lt_of_lt_of_le (c3.pre.fresh_lt b3.pre.wf b2 c1) e3.grow.vals, hc4, ((st1.trans b3).trans c3).trans e3, e2,
    fun r fs' q => run r fs' (runs_op_succ hP.kids b1 c1 e1 (by rw [show np - (l + 1) = j by omega] at q; exact q))⟩
  show (nw l + 1) :: _ = _
  rw [show nw l + 1 = nw (l + 1) from (BitVec.ofNat_add _ _).symm]
  rfl

set_option maxHeartbeats 2000000 in
/-- **The second loop**: the fields. -/
theorem fields_wp (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr)) {N : Nat} (hN : s.clock ≤ N) {b1 : W}
    {m : W → W} {φ : HolFfiState σ} {I0 : IdMap} {ty0 : Gh} {fs0 : NM.L2.State}
    (h : EMid L T nn ty0 b b1 m φ I0 fs0 ty s I fs) (hb : TopOK b) {i l0 ct : Nat} {rest : List W} (hi : i < 2 ^ 32) (hr : b.toNat + 4 * (i + 1) ≤ b1.toNat) (hl0 : l0 < fs.vals.size) (hct : VOK fs ct) :
    wp (PM.while (fun _ _ => some 1) (fldB C) (nw i :: 0 :: b :: nw l0 :: I.V ct :: rest)) (fun o s' =>
      ∃ rows l' ct' ty' I' fs', o = .norm (0 :: nw rows.length :: b :: l' :: ct' :: rest) ∧ s'.clock ≤ N ∧ EMid L T nn ty0 b b1 m φ I0 fs0 ty' s' I' fs' ∧
        ArgsAt C s'.mem b (rows.map I'.V) ∧ (∀ x ∈ rows, VOK fs' x) ∧ rows.length ≤ i + 1 ∧ fs.atoms.Ext fs'.atoms ∧ Runs (fun k => guardRows2 ops k.1 i l0 ct) fs rows fs') X s := by
  have hX : ∀ w s, X (nm [69, 114, 114]) w s := h.pre.evc.hX
  have ht1 := h.pre.top
  have hs1 : SSBn = 143881404416 := rfl
  have hs2 : SSE = 148176367616 := rfl
  have hb1 := hb.lo; have hb3 := ht1.hi; have hbal := hb.al
  refine wp_while (fun vs s' => ∃ j P l ct1 ty1 I1 fs1, vs = nw j :: nw P.length :: b :: nw l :: I1.V ct1 :: rest ∧ j + P.length ≤ i ∧ l < fs1.vals.size ∧ s'.clock ≤ N ∧
    EMid L T nn ty0 b b1 m φ I0 fs0 ty1 s' I1 fs1 ∧ ArgsAt C s'.mem b (P.map I1.V) ∧ (∀ x ∈ P, VOK fs1 x) ∧ VOK fs1 ct1 ∧ fs.atoms.Ext fs1.atoms ∧
    ∀ rs fs', Runs (fun k => guardRows2 ops k.1 j l ct1) fs1 rs fs' → Runs (fun k => guardRows2 ops k.1 i l0 ct) fs (P ++ rs) fs') ?_
    ⟨i, [], l0, ct, ty, I, fs, rfl, Nat.le_refl _, hl0, hN, h, ⟨hb.al, by show b.toNat + 0 < _; omega, fun _ _ q => nomatch q⟩, fun _ q => (nomatch q), hct, .refl _, fun _ _ q => q⟩
  rintro _ s1 ⟨j, P, l, ct1, ty1, I1, fs1, rfl, hj, hlv, hc1, st1, hA, hPv, hv1, hx1, run⟩
  refine ⟨1, rfl, fun q => absurd q (by decide), fun _ => ?_⟩
  have hrw : fs1.vals[ct1]? = some (fs1.vals[ct1]'hv1.2) := Array.getElem?_eq_getElem hv1.2
  generalize fs1.vals[ct1]'hv1.2 = rw' at hrw
  obtain ⟨t1, t2⟩ := st1.pre.vtag hv1.1 hrw
  show wp (fldB C _) _ _ _
  unfold fldB
  refine wp_ev (a := tagW rw') (by exact t1) (wp_ite (fun _ => wp_throw (hX _ _)) fun q9 => ?_)
  obtain ⟨pn, pf, rfl⟩ := tagW_pi t2 (Decidable.byContradiction q9)
  obtain ⟨pd, pb, hP⟩ := st1.pre.piRd hv1 hrw
  have hc1' : s1.dec.clock ≤ N := Nat.le_trans (Nat.sub_le _ _) hc1
  show wp ((Fd C Nm.prog (nm [112, 105, 95, 100, 111, 109]) [I1.V ct1]).call _ _) _ _ _
  refine wp_callC (N := N) hc1' (fun _ => pi_dom_wp hctx hops hV hE st1.pre.dec.dec hv1 hrw ⟨hP.kids, hP.tag, hP.wf, hP.wd, hP.dlt, hP.blt, hP.fr⟩) ?_
  rintro _ s2 hc2 ⟨d, fs2, I2, ty2, ⟨b1', b2, rfl⟩, b3⟩
  have b3 : EStep L T nn ty1 b1 s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2 := b3
  have st2 := st1.step b3
  have hw2 : VOK fs2 ct1 := ⟨hv1.1, b3.le.vlt hv1.2⟩
  have hr2 := b3.le.vals ct1 _ hrw
  have hP2 := hP.step hv1 hrw b3
  obtain ⟨hA2, hPv2⟩ := rows_step hA hPv hb1 (by omega) b3
  have hx2 : fs.atoms.Ext fs2.atoms := Ext_trans hx1 b3.le.atoms
  have eP : ∀ I : IdMap, (P.map I.V).length = P.length := fun _ => List.length_map _
  have eslot : b + nw P.length <<< (2 : Nat) = slot4 b (P.map I2.V).length := by rw [slot4_shift, nw_toNat (by omega), eP]
  obtain ⟨m3, w1, w2, w3⟩ := st2.put hV hA2 hb (by rw [eP]; omega) (lo32_small (b3.pre.vlt b2))
  rw [← eslot] at w1
  have w2 : ArgsAt C m3 b ((P ++ [d]).map I2.V) := by rw [List.map_append]; exact w2
  have hPv3 : ∀ x ∈ P ++ [d], VOK fs2 x := fun x hx => (List.mem_append.mp hx).elim (hPv2 x) fun q => List.mem_singleton.mp q ▸ b2
  have enr : nw P.length + 1 = nw (P ++ [d]).length := by rw [List.length_append, List.length_singleton]; exact (BitVec.ofNat_add _ _).symm
  refine wp_popS (wp_seqI (fun vs s' => vs = I2.V d :: nw j :: nw P.length :: b :: nw l :: I1.V ct1 :: rest ∧ s' = s2 ∧ j ≠ 0) (wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, rfl, fun e => q (by rw [e]; rfl)⟩) ?_)
  · obtain rfl : j = 0 := nw_inj (by omega) (by decide) q
    refine wp_upd (by exact w1) (wp_pure ?_)
    refine ⟨P ++ [d], nw l, I1.V ct1, ty2, I2, fs2, ?_, hc2, w3, w2, hPv3, by rw [List.length_append, List.length_singleton]; omega, hx2,
      run [d] fs2 (runs_gr_zero hP.kids b1')⟩
    show SR.norm (nw 0 :: (nw P.length + 1) :: _) = _
    rw [enr]; rfl
  rintro _ _ ⟨rfl, rfl, hj0⟩
  obtain ⟨j, rfl⟩ : ∃ q, j = q + 1 := ⟨j - 1, by omega⟩
  have eV2 : I2.V ct1 = I1.V ct1 := b3.ext.V ct1 hv1.2
  obtain ⟨Nd, k1, k2, k3⟩ := hP2.wd
  rw [eV2] at k1
  obtain ⟨mw, k4, k5⟩ := b3.pre.nm1 hP2.blt
  refine wp_ev (a := Nd) (by exact k1) (wp_ev (a := I2.N pb) (by exact k3) (wp_ev (a := mw) (by exact k4) ?_))
  -- the row is stored where the rest depends on it
  refine wp_seqI (fun vs s' => ∃ P', P' = (if usesVar fs2 pb = true then P ++ [d] else P) ∧ vs = I2.V d :: nw (j + 1) :: nw P'.length :: b :: nw l :: I1.V ct1 :: rest ∧ s'.clock ≤ N ∧
    j + 1 + P'.length ≤ i + 1 ∧ EMid L T nn ty0 b b1 m φ I0 fs0 ty2 s' I2 fs2 ∧ ArgsAt C s'.mem b (P'.map I2.V) ∧ (∀ x ∈ P', VOK fs2 x) ∧ PiRd C s' I2 nn fs2 ct1 pd pb pf) ?_ ?_
  · refine wp_ite (fun q => wp_pure ⟨P, by rw [k5.mp q]; rfl, rfl, hc2, by omega, st2, hA2, hPv2, hP2⟩) fun q => ?_
    have hu : usesVar fs2 pb = true := (Bool.not_eq_false _).mp fun e => q (k5.mpr e)
    refine wp_upd (m := m3) (by exact w1) (wp_pure ⟨P ++ [d], by rw [hu]; rfl, ?_, hc2, by rw [List.length_append, List.length_singleton]; omega, w3, w2, hPv3, ?_⟩)
    · show _ :: _ :: (nw P.length + 1) :: _ = _
      rw [enr]
    · obtain ⟨pd', pb', q'⟩ := w3.pre.piRd hw2 hr2
      have e := q'.kids.symm.trans hP2.kids
      injection e with e
      injection e with e1 e
      injection e with e2 _
      subst e1 e2
      exact q'
  rintro _ s3 ⟨P', eP', rfl, hc3, hj3, st3, hA3, hPv3, hP3⟩
  clear w1 w2 w3 eslot enr k1 k2 k3 k4 k5 hA2 hPv2
  show wp ((Nm.l_fresh C (nw l) (I2.V d)).call _ _) _ _ _
  refine wp_callC (N := N) hc3 (fun _ => fresh_wp st3.pre.dec hV (Nat.lt_of_lt_of_le hlv b3.grow.vals) b2) ?_
  rintro _ s4 hc4 ⟨x, fs4, I4, ty4, ⟨c1, c2, rfl⟩, c3⟩
  have c3 : EStep L T nn ty2 b1 s3.mem s3.ffi I2 fs2 ty4 s4 I4 fs4 := c3
  have hP4 := hP3.step hw2 hr2 c3
  obtain ⟨hA4, hPv4⟩ := rows_step hA3 hPv3 hb1 (by omega) c3
  have eV : I4.V ct1 = I1.V ct1 := (c3.ext.V ct1 hw2.2).trans eV2
  refine wp_popS (wp_seqI (fun vs s' => ∃ cod ty5 I5 fs5, vs = I4.V x :: I2.V d :: nw (j + 1) :: nw P'.length :: b :: nw (l + 1) :: I5.V cod :: rest ∧ s'.clock ≤ N ∧
    EStep L T nn ty4 b1 s4.mem s4.ffi I4 fs4 ty5 s' I5 fs5 ∧ VOK fs5 cod ∧ Runs (fun k => piCod2 ops k.1 pb pf x) fs4 cod fs5) ?_ ?_)
  · show wp ((Fd C Nm.prog (nm [112, 105, 95, 99, 111, 100]) [I1.V ct1, I4.V x]).call _ _) _ _ _
    rw [← eV]
    refine wp_callC (N := N) hc4 (fun _ => pi_cod_wp hctx hops hV hE c3.pre.dec c2 ⟨hP4.kids, hP4.tag, hP4.wf, hP4.wd, hP4.dlt, hP4.blt, hP4.fr⟩) ?_
    rintro _ s5 hc5 ⟨cod, fs5, I5, ty5, ⟨e1, e2, rfl⟩, e3⟩
    refine wp_pure ⟨cod, ty5, I5, fs5, ?_, hc5, e3, e2, e1⟩
    show _ :: _ :: _ :: _ :: _ :: (nw l + 1) :: _ = _
    rw [show nw l + 1 = nw (l + 1) from (BitVec.ofNat_add _ _).symm]
    rfl
  rintro _ s5 ⟨cod, ty5, I5, fs5, rfl, hc5, e3, e2, e1⟩
  obtain ⟨hA5, hPv5⟩ := rows_step hA4 hPv4 hb1 (by omega) e3
  refine wp_pure ⟨j, P', l + 1, cod, ty5, I5, fs5, ?_, by omega, Nat.lt_of_lt_of_le (c3.pre.fresh_lt b3.pre.wf b2 c1) e3.grow.vals, hc5, (st3.step c3).step e3, hA5, hPv5, e2,
    Ext_trans (Ext_trans hx2 c3.le.atoms) e3.le.atoms, fun rs fs' q => ?_⟩
  · show (nw (j + 1) - 1) :: _ = _
    rw [show nw (j + 1) - 1 = nw j from by
      apply BitVec.eq_of_toNat_eq
      simp only [nw, BitVec.toNat_sub, BitVec.toNat_ofNat, show (1 : W).toNat = 1 from rfl]; omega]
  · have q2 := run _ fs' (runs_gr_succ hP.kids b1' c1 e1 q)
    rw [eP']
    by_cases u : usesVar fs2 pb = true
    · rw [ite_eq_left u] at q2 ⊢
      rw [List.append_assoc]; exact q2
    · rw [ite_eq_right u] at q2 ⊢
      exact q2
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}
  {Sx : Nat → NM.L2.Steps} {cmp : LvlCmp} {Iv : Nat × Nat → Nat → K Nat}

set_option maxHeartbeats 2000000 in
/-- **The third loop**: the sorts of the rows. -/
theorem rowsOk_wp (hcmp : cmp.OK) (hV : EnvN (lvlSvc hctx hD hX slot S)) (hL : LeqIn C T) {N : Nat} (hWn : WnAt (lvlSvc hctx hD hX slot S) T Sx nn N)
    (hIv : IoPAt (lvlSvc hctx hD hX slot S) T Iv nn N) (hN : s.clock ≤ N) {b1 : W} {m : W → W} {φ : HolFfiState σ} {I0 : IdMap} {ty0 : Gh} {fs0 : NM.L2.State}
    (h : EMid (lvlSvc hctx hD hX slot S) T nn ty0 b b1 m φ I0 fs0 ty s I fs) (hb : TopOK b) {rows : List Nat} (hrow : ∀ x ∈ rows, VOK fs x) (hA : ArgsAt C s.mem b (rows.map I.V))
    (hn : rows.length < 2 ^ 32) (hr : b.toNat + 4 * rows.length ≤ b1.toNat) {gs : Nat} (hgs : gs < fs.atoms.nl) {a1 a2 a3 a4 a5 a6 a7 : W} {rest : List W} :
    wp (PM.while (fun x1 _ => some (if x1.getD 0 0 < x1.getD 1 0 then 1 else 0)) (rowB C) (0 :: nw rows.length :: b :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: nw gs :: rest)) (fun o s' =>
      ∃ k ty' I' fs', o = .norm (k :: nw rows.length :: b :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: nw gs :: rest) ∧ s'.clock ≤ N ∧
        EMid (lvlSvc hctx hD hX slot S) T nn ty0 b b1 m φ I0 fs0 ty' s' I' fs' ∧ Runs (fun k => rowsOk2 cmp (fun v => whnf2 (lvlOps slot) (Sx k.1) k.2 v) (Iv k) gs rows) fs true fs') X s := by
  have hX' : ∀ w s, X (nm [69, 114, 114]) w s := h.pre.evc.hX
  have hb1 := hb.lo
  refine wp_while (fun vs s' => ∃ k ty1 I1 fs1, vs = nw k :: nw rows.length :: b :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: nw gs :: rest ∧ k ≤ rows.length ∧ s'.clock ≤ N ∧
    EMid (lvlSvc hctx hD hX slot S) T nn ty0 b b1 m φ I0 fs0 ty1 s' I1 fs1 ∧ ArgsAt C s'.mem b (rows.map I1.V) ∧ (∀ x ∈ rows, VOK fs1 x) ∧ gs < fs1.atoms.nl ∧
    ∀ r fs', Runs (fun i => rowsOk2 cmp (fun v => whnf2 (lvlOps slot) (Sx i.1) i.2 v) (Iv i) gs (rows.drop k)) fs1 r fs' →
      Runs (fun i => rowsOk2 cmp (fun v => whnf2 (lvlOps slot) (Sx i.1) i.2 v) (Iv i) gs rows) fs r fs') ?_
    ⟨0, ty, I, fs, rfl, Nat.zero_le _, hN, h, hA, hrow, hgs, fun _ _ q => q⟩
  rintro _ s1 ⟨k, ty1, I1, fs1, rfl, hk, hc1, st1, hA1, hv1, hg1, run⟩
  have lt : (nw k < nw rows.length) ↔ k < rows.length := by rw [BitVec.lt_def, nw_toNat (by omega), nw_toNat hn]
  refine ⟨if nw k < nw rows.length then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
  · obtain rfl : k = rows.length := by
      refine Nat.le_antisymm hk (Nat.not_lt.mp fun c => ?_)
      rw [ite_eq_left (lt.mpr c)] at q; exact absurd q (by decide)
    rw [List.drop_length] at run
    exact ⟨_, ty1, I1, fs1, rfl, hc1, st1, run _ _ ((Runs.pure true fs1).eq fun _ => by rw [rowsOk2])⟩
  have hk' : k < rows.length := Decidable.byContradiction fun c => q (ite_eq_right fun e => c (lt.mp e))
  clear q lt
  have hd := hv1 _ (List.getElem_mem hk')
  rw [List.drop_eq_getElem_cons hk'] at run
  have hrd : ld32 C s1.mem (b + nw k <<< (2 : Nat)) = some (I1.V rows[k]) := by
    rw [slot4_shift, nw_toNat (by omega)]
    exact hA1.rd k _ (by rw [List.getElem?_map, List.getElem?_eq_getElem hk']; rfl)
  generalize rows[k] = d at run hrd hd
  have hc1' : s1.dec.clock ≤ N := Nat.le_trans (Nat.sub_le _ _) hc1
  show wp (rowB C _) _ _ _
  unfold rowB
  refine wp_ev (a := I1.V d) (by exact hrd) (wp_callC (N := N) hc1' (fun hlt => hIv ty1 b1 s1.dec.dec I1 fs1 d hlt st1.pre.dec.dec hd) ?_)
  rintro _ s2 hc2 ⟨t, fs2, I2, ty2, ⟨b1', b2, rfl⟩, b3⟩
  have b3 : EStep (lvlSvc hctx hD hX slot S) T nn ty1 b1 s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2 := b3
  obtain ⟨hA2, hv2⟩ := rows_step hA1 hv1 hb1 hr b3
  rw [Fd_whnf hctx]
  refine wp_popS (wp_callC (N := N) hc2 (fun hlt => hWn ty2 b1 s2.dec I2 fs2 t hlt b3.pre.dec b2) ?_)
  rintro _ s3 hc3 ⟨w, fs3, I3, ty3, ⟨c1, c2, rfl⟩, c3⟩
  have c3 : EStep (lvlSvc hctx hD hX slot S) T nn ty2 b1 s2.mem s2.ffi I2 fs2 ty3 s3 I3 fs3 := c3
  obtain ⟨hA3, hv3⟩ := rows_step hA2 hv2 hb1 hr c3
  have hrw : fs3.vals[w]? = some (fs3.vals[w]'c2.2) := Array.getElem?_eq_getElem c2.2
  generalize fs3.vals[w]'c2.2 = rw' at hrw
  obtain ⟨t1, t2⟩ := c3.pre.vtag c2.1 hrw
  refine wp_ev (a := tagW rw') (by exact t1) (wp_ite (fun _ => wp_throw (hX' _ _)) fun q1 => ?_)
  obtain ⟨u, rfl⟩ := tagW_sort t2 (Decidable.byContradiction q1)
  obtain ⟨r1, -, -⟩ := c3.pre.vrow c2.1 hrw rfl
  have hu : u < fs3.atoms.nl := c3.pre.wf.rows w _ hrw
  have hg3 : gs < fs3.atoms.nl := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hg1 b3.le.atoms.nl) c3.le.atoms.nl
  have hk6 : (rowD fs2 t).kind ≠ 6 := fun e => by
    obtain ⟨rfl, rfl⟩ := Runs.det c1 (runs_wn_val (ops := lvlOps slot) (St := Sx) (by rw [e]; rfl))
    rw [NM.L2.rowD_of hrw] at e; exact absurd (show (1 : Nat) = 6 from e) (by decide)
  refine wp_ev (a := nw u) (by exact r1) (wp_popS ?_)
  show wp ((Fd C Nm.prog (nm [108, 118, 95, 122, 101, 114, 111, 95, 119, 104, 101, 114, 101, 95, 122, 101, 114, 111]) [nw gs, nw u]).call _ _) _ _ _
  rw [show Fd (σ := σ) C Nm.prog (nm [108, 118, 95, 122, 101, 114, 111, 95, 119, 104, 101, 114, 101, 95, 122, 101, 114, 111]) [nw gs, nw u] = Nm.l_lv_zero_where_zero C (nw gs) (nw u) from by unfold Fd; rw [Nm.F_lv_zero_where_zero hctx]; rfl]
  refine wp_callC (N := N) hc3 (fun _ => zww_eng hcmp hV hL c3.pre.dec hg3 hu) ?_
  rintro z s4 hc4 ⟨z1, ty4, e3⟩
  have e3 : EStep (lvlSvc hctx hD hX slot S) T nn ty3 b1 s3.mem s3.ffi I3 fs3 ty4 s4 I3 fs3 := e3
  obtain ⟨hA4, hv4⟩ := rows_step hA3 hv3 hb1 hr e3
  refine wp_ite (fun _ => wp_throw (hX' _ _)) fun q => wp_pure ⟨k + 1, ty4, I3, fs3, ?_, hk', hc4, ((st1.step b3).step c3).step e3, hA4, hv4, hg3, fun r fs' q' => run r fs' (runs_rows_cons ?_ q')⟩
  · show (nw k + 1) :: _ = _
    rw [show nw k + 1 = nw (k + 1) from (BitVec.ofNat_add _ _).symm]
  · have e := runs_row (cmp := cmp) (gs := gs) (l := u) (Wh := fun i v => whnf2 (lvlOps slot) (Sx i.1) i.2 v) b1' hk6 c1 (by unfold sortRow; rw [NM.L2.rowD_of hrw])
    rwa [show cmp.zww fs3.atoms gs u = true from (Bool.not_eq_false _).mp fun e => q (z1.mpr e)] at e
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.params_wp
#print axioms ConPanqueque.Lift.Stores.fields_wp
#print axioms ConPanqueque.Lift.Stores.rowsOk_wp
