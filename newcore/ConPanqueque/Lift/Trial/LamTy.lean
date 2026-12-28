import ConPanqueque.Lift.Trial.InferKnot

/-!
# Trial: the λ-type rows in the engine

The type of a λ is not a value of the flat machine: it is `T2.lamTy n f`, and the program has a row for it (`V_LAMTY`).  `tyW`: the word of a
type; `EPre.lmRd`: the row is read; `lamty_wp`: `intern(V_LAMTY, n, f, 0)` makes it; `pi_dom_lam_wp`: `pi_dom` at it is the model's `domM`.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName optW)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open NM.L2 (FRec FCell AtomOps Atoms VRec NEnt K VOK rowD T2 domM domKids nodeRow setT DomRow absN absF fvdOf)

variable {σ : Type}

/-- The word of a type. -/
def tyW (I : IdMap) : T2 → W
  | .val v => I.V v
  | .lamTy n f => I.T n f

/-- A type the program has a word for. -/
def TyR (I : IdMap) (fs : NM.L2.State) : T2 → Prop
  | .val v => VOK fs v
  | .lamTy n f => I.T n f ≠ 0 ∧ ∃ d b, nodeRow fs n = some (.lam d b)

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A}
  {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

theorem nodeRow_le {fs fs' : NM.L2.State} (hle : fs.Le fs') {n : Nat} {r : NM.L2.NRec} (h : nodeRow fs n = some r) : nodeRow fs' n = some r := by
  obtain ⟨e, he, hr⟩ := NM.L2.nodeRow_get h
  unfold nodeRow; rw [hle.nodes n e he]; exact congrArg some hr

theorem TyR.step {m : W → W} {φ : HolFfiState σ} {t1 : Gh} {s1 : St σ} {I1 : IdMap} {fs1 : NM.L2.State} {t : T2} (h : TyR I fs t)
    (q : EStep L T nn ty b m φ I fs t1 s1 I1 fs1) : TyR I1 fs1 t ∧ tyW I1 t = tyW I t := by
  cases t with
  | val v => exact ⟨⟨h.1, q.le.vlt h.2⟩, q.ext.V v h.2⟩
  | lamTy n f =>
    obtain ⟨h1, d, b', h2⟩ := h
    have e := q.ext.T n f h1
    exact ⟨⟨by rw [e]; exact h1, d, b', nodeRow_le q.le h2⟩, e⟩

/-- **A λ-type row**, as the program reads it. -/
structure LmRd (C : Ctx) (s : St σ) (I : IdMap) (nn : Nat) (fs : NM.L2.State) (n f dn bn : Nat) : Prop where
  ne : I.T n f ≠ 0
  node : nodeRow fs n = some (.lam dn bn)
  tag : ld8 C s.mem (I.T n f <<< (5 : Nat) + 20) = some 10
  wn : ld32 C s.mem (I.T n f <<< (5 : Nat)) = some (I.N n)
  wf : ld32 C s.mem (I.T n f <<< (5 : Nat) + 4) = some (I.F f)
  wd : ld32 C s.mem (I.N n <<< (4 : Nat)) = some (I.N dn)
  wb : ld32 C s.mem (I.N n <<< (4 : Nat) + 4) = some (I.N bn)
  dep : ld32 C s.mem (I.T n f <<< (5 : Nat) + 12) = some (nw (fvdOf fs f))
  nlt : n < nn
  dlt : dn < nn
  blt : bn < nn
  fr : ∃ fr, fs.frames[f]? = some fr

theorem EPre.lmRd (h : EPre L T nn ty b s I fs) {n f dn bn : Nat} (h0 : I.T n f ≠ 0) (hn : nodeRow fs n = some (.lam dn bn)) :
    LmRd C s I nn fs n f dn bn := by
  obtain ⟨e, he, her⟩ := NM.L2.nodeRow_get hn
  have hnr := h.nrow he
  rw [her] at hnr
  obtain ⟨-, n2, n3, n4, n5⟩ := hnr
  have hwf := h.wf
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨S, F, hM⟩ := hp.evm.mach
  obtain ⟨v1, v2, v3, v4⟩ := hM.st.taux h0
  obtain ⟨-, t3, t4⟩ := hM.st.vf.tys n f h0
  have hrow := hM.st.val.rows (I.T n f) v1 v2
  rw [t4] at hrow
  obtain ⟨⟨-, -, la, lb, -, -⟩, a2, a3, -⟩ := hrow
  have r0 := rowV_toNat (i := I.T n f) (by omega)
  have r4 : (rowV (I.T n f) + 4).toNat = 32 * (I.T n f).toNat + 4 := by rw [← r0]; exact addK _ 4 (by omega)
  have hd := hM.st.val.dom.lo (rowV (I.T n f)) (by omega) (by omega) (by omega)
  have b4 : align8 (rowV (I.T n f) + 4) = rowV (I.T n f) := BitVec.eq_of_toNat_eq (by rw [align8_toNat]; omega)
  obtain ⟨dv, df, d1, -⟩ := hM.dep
  have hdep := d1.tw n f h0
  rw [(d1.eq hwf).2 f v4] at hdep
  have b0 : align8 (rowV (I.T n f)) = rowV (I.T n f) := BitVec.eq_of_toNat_eq (by rw [align8_toNat]; omega)
  rw [ld64, ite_eq_left hd] at a2
  refine ⟨h0, hn, a3, ?_, ?_, n2, n3, hdep, t3.1, n4, n5, NM.L2.get_of_lt v4⟩
  · show ld32 C s.mem (rowV (I.T n f)) = _
    rw [ld32_eq C _ (by omega), b0, ite_eq_left hd, ite_eq_left (by omega), Option.some.inj a2, lo32_join la lb]
  · show ld32 C s.mem (rowV (I.T n f) + 4) = _
    rw [ld32_eq C _ (by omega), b4, ite_eq_left hd, ite_eq_right (by omega), Option.some.inj a2, hi32_join la lb]

/-- **A new λ-type row** for the engine. -/
theorem lamty_wp (hV : EnvN L) (h : EPre L T nn ty b s I fs) {n f dn bn : Nat} {vd : W} (hn : nodeRow fs n = some (.lam dn bn)) (hnn : n < nn)
    (hf : f < fs.frames.size) :
    wp (Nm.l_intern C 10 (I.N n) (I.F f) 0) (fun y s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun (_ : Nat) fs' I' => fs' = fs ∧ y = I'.T n f ∧ TyR I' fs (.lamTy n f)) s') X s := by
  obtain ⟨hvd, -⟩ := h.fdep hf
  obtain ⟨⟨cells, hp, hT⟩, hCo, hJ⟩ := h
  obtain ⟨S, F, hM⟩ := hp.evm.mach
  refine (intern_ty_mach (fun s => hp.evc.hX 11 s) hM hnn hf (fun z => ?_) hvd hp.evm.hint.hint).imp ?_ fun _ _ _ x => x
  · rw [hCo.ldom]
    cases a : NM.assoc (T2.lamTy n f) fs.c.t.dom with
    | none => rfl
    | some d => exact absurd z (hCo.rlam _ (assoc_in a) n f rfl)
  rintro y s' ⟨e1, I', S', e2, e3, e4, e5, e6, e7, e8⟩
  have hCS : ∀ a, AreaC a → ¬ AreaS a := fun a ha q => by
    have := q.cases; unfold AreaC at ha; omega
  obtain ⟨q1, q2⟩ := hp.evm.step hp.top ⟨S', F, e7⟩ e4 (.refl _) rfl rfl rfl rfl (hp.evm.frc.frame e4 (.refl _) fun a ha => e8 a (hCS a ha))
    e1 fun a ha _ => e8 a ha
  have hr : Res L cells nn ty b s.mem s.ffi I fs (fun (_ : Nat) fs' I' => fs' = fs ∧ y = I'.T n f ∧ TyR I' fs (.lamTy n f)) s' :=
    ⟨e1, 0, fs, I', ⟨rfl, e2, by rw [← e2]; exact e3, dn, bn, hn⟩, e4, rfl, .refl _, q1, q2⟩
  refine Res.eng hV hCo hJ hp.evc hp.top hp.evm.far hT hr ?_
  rintro v fs' I' ⟨rfl, -⟩
  exact ⟨.refl _, hp.wf, hp.cok, rfl⟩

/-- **The domain of a λ-type row**, in its word and in the table. -/
theorem EPre.putDomT (hV : EnvN L) (h : EPre L T nn ty b s I fs) {r n f : Nat} (h0 : I.T n f ≠ 0)
    (hd : DomRow fs (.lamTy n f) r) :
    ∃ m', st32 C s.mem (I.T n f <<< (5 : Nat) + 24) (I.V r) = some m' ∧
      EStep L T nn ty b s.mem s.ffi I fs (ty.putL n f (I.V r)) { s with mem := m' } I (setT (fun t => { t with dom := (.lamTy n f, r) :: t.dom }) fs) := by
  have hCo := h.cols
  have hr : VOK fs r := hd.1
  obtain ⟨cells, hp, hT⟩ := h.far
  obtain ⟨S, F, hMa⟩ := hp.evm.mach
  obtain ⟨m', u1, -, u3⟩ := hMa.putColT h0 (h.vlt hr)
  obtain ⟨a2, a3, a4, -⟩ := hMa.st.taux h0
  have hn := colA_nat (i := I.T n f) (by omega) 1
  have r3 := align8_toNat (colA 1 (I.T n f))
  have eF : GFUEL.toNat = 68719477800 := rfl
  have hne : ∀ a, ¬ MemoA a → m' a = s.mem a := fun a ha => u3 a fun q => ha (by rw [q]; unfold MemoA; omega)
  have hf : m' GFUEL = s.mem GFUEL := u3 _ (ne_of_toNat (by omega))
  refine ⟨m', u1, h.tabs hV (fun t => { t with dom := (.lamTy n f, r) :: t.dom }) (fun S F cells q => ?_) hne ⟨rfl, rfl⟩
    ⟨rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩ rfl (fun _ _ q => q) (fun _ _ q => q) { hCo with
      zero := hCo.zero
      dom := fun v n' f' h1 => by
        show ty.col 1 v = optW I.V (NM.assoc (T2.val v) ((T2.lamTy n f, r) :: fs.c.t.dom))
        rw [assoc_consT, ite_eq_right fun e => nomatch e]; exact hCo.dom v n' f' h1
      ldom := fun n' f' => by
        show (if n' = n ∧ f' = f then _ else _) = optW I.V (NM.assoc (T2.lamTy n' f') ((T2.lamTy n f, r) :: fs.c.t.dom))
        rw [assoc_consT]
        by_cases q : n' = n ∧ f' = f
        · rw [ite_eq_left q, ite_eq_left (by rw [q.1, q.2])]; rfl
        · rw [ite_eq_right q, ite_eq_right fun e => q (T2.lamTy.inj e)]; exact hCo.ldom n' f'
      rdom := fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨hr, fun v e => nomatch e⟩
        · exact hCo.rdom p hp
      rlam := fun p hp n' f' e => by
        rcases List.mem_cons.mp hp with rfl | hp
        · obtain ⟨rfl, rfl⟩ := T2.lamTy.inj e; exact h0
        · exact hCo.rlam p hp n' f' e
      fixC := fun k y hy => (hCo.fixC k y hy).imp id id
      fixW := fun k y hy => (hCo.fixW k y hy).imp id id
      burn := fuel_congr hf hCo.burn } ?_⟩
  · obtain ⟨m2, f1, f2, -⟩ := q.putColT h0 (h.vlt hr)
    obtain rfl := Option.some.inj (f1.symm.trans u1)
    exact f2
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact .inr hd
    · exact .inl hp

/-- **`pi_dom`** at a λ-type row is the model's `domM`. -/
theorem pi_dom_lam_wp (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    (h : EPre L T nn ty b s I fs) {n f dn bn : Nat} (hk : LmRd C s I nn fs n f dn bn) :
    wp (Fd C Nm.prog (nm [112, 105, 95, 100, 111, 109]) [I.T n f]) (fun y s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun d fs' I' => Runs (fun i => K.lift (domM ops i.1 (.lamTy n f) dn f)) fs d fs' ∧ VOK fs' d ∧ y = I'.V d) s') X s := by
  rw [Fd_pi_dom hctx]
  dsimp only [Nm.l_pi_dom, Nm.s_pi_dom]
  have hrd : ld32 C s.mem (I.T n f <<< (5 : Nat) + 24) = some (ty.lcol n f) := by
    obtain ⟨cells, hp, -⟩ := h.far
    obtain ⟨S, F, hM⟩ := hp.evm.mach
    exact (hM.col.lrd n f hk.ne).1
  refine wp_ev (a := optW I.V (NM.assoc (T2.lamTy n f) fs.c.t.dom)) (by rw [← h.cols.ldom n f]; exact hrd) ?_
  cases ha : NM.assoc (T2.lamTy n f) fs.c.t.dom with
  | some d =>
    have hd := (h.cols.rdom _ (assoc_in ha)).1
    refine wp_ite (fun q => absurd q (h.V_ne hd)) fun _ => wp_pure ⟨d, fs, I, ty, ⟨runs_lift (m := fun k => domM ops k (.lamTy n f) dn f) (K0 := 0) fun k _ => ?_, hd, rfl⟩, EStep.refl h⟩
    unfold domM; rw [ha]
  | none =>
    refine wp_ite (fun _ => wp_retS ?_) fun q => absurd rfl q
    rw [Fd_pi_dom_slow hctx]
    refine wp_call ((?_ : wp (Nm.l_pi_dom_slow C (I.T n f)) (fun y s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun d fs' I' => Runs (fun i => K.lift (domM ops i.1 (.lamTy n f) dn f)) fs d fs' ∧ VOK fs' d ∧ y = I'.V d) s') X s.dec).imp (fun _ _ q => wp_pure q)
        fun _ _ _ x => wp_throw x)
    dsimp only [Nm.l_pi_dom_slow, Nm.s_pi_dom_slow]
    obtain ⟨fr, hfr⟩ := hk.fr
    refine wp_ev (a := I.N n) (by exact hk.wn) (wp_ev (a := I.N dn) (by exact hk.wd) (wp_ev (a := I.F f) (by exact hk.wf) (wp_retS ?_)))
    rw [Fd_eval hctx]
    refine wp_call ((eval_eng (s := s.dec.dec) hops hV hE h.dec.dec hk.dlt hfr).imp ?_ fun _ _ _ x => wp_throw x)
    rintro _ s1 ⟨d, fs1, I1, ty1, ⟨⟨q1, q2⟩, rfl⟩, q3⟩
    have q3 : EStep L T nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 := q3
    have hdn : dn < fs.nodes.size := by obtain ⟨cells, hp, -⟩ := h.far; rw [hp.evm.nod.sz]; exact hk.dlt
    obtain ⟨-, -, -, -, -, q4⟩ := q1.facts hops h.wf h.cok hfr
    have eT := q3.ext.T n f hk.ne
    obtain ⟨m', p1, p2⟩ := q3.pre.putDomT hV (n := n) (f := f) (by rw [eT]; exact hk.ne) (r := d) ⟨q2, dn, bn, f, NM.L2.domKids_le q3.le (NM.L2.domKids_lam hk.node), q3.le.nlt hdn, ⟨fr, q3.le.frames f fr hfr⟩, by
      rw [NM.L2.absN_le h.wf q3.le hdn, NM.L2.absF_le h.wf q3.le hfr]; exact q4⟩
    rw [eT] at p1
    refine wp_upd (by exact p1) (wp_pure ⟨d, setT (fun t => { t with dom := (.lamTy n f, d) :: t.dom }) fs1, I1, _, ⟨?_, q2, rfl⟩, q3.trans p2⟩)
    obtain ⟨K0, q1⟩ := q1
    refine runs_lift (m := fun k => domM ops k (.lamTy n f) dn f) (K0 := K0) fun k hk => ?_
    unfold domM; rw [ha]; dsimp only; rw [q1 k hk]
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.pi_dom_lam_wp
#print axioms ConPanqueque.Lift.Stores.lamty_wp
