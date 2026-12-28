import ConPanqueque.Lift.Trial.Case3
import ConPanqueque.NM.L2.Lazy

/-!
# Trial: the parts of a `∀` value (`pi_dom`, `fresh`, `pi_cod`)

**`pi_dom_wp`** is the model's `domM` at a `∀` row, with its table in the column `VWCC`.  **`fresh_wp`** is `fresh2`: the program compares
with the depth word of the type, which is the model's depth (`EPre.vdep`).  **`pi_cod_wp`** is `piCod2`.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName optW)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open NM.L2 (FRec FCell AtomOps Atoms VRec NEnt K VOK setT T2 domM fresh2 piCod2 frMake vdOf piKids DomRow)

variable {σ : Type}

/-! ### The model's side -/

theorem runs_lift {α : Type} {m : Nat → NM.L2.M α} {fs fs1 : NM.L2.State} {a : α} {K0 : Nat} (h : ∀ k, K0 ≤ k → m k fs = .ok (a, fs1)) :
    Runs (fun i => K.lift (m i.1)) fs a fs1 := by
  refine ⟨K0, [], fun i hi _ => ?_⟩
  show K.lift _ fs = _
  unfold K.lift
  rw [h i.1 hi]

theorem assoc_consT {x k : T2} {r : Nat} {l : List (T2 × Nat)} : NM.assoc k ((x, r) :: l) = if k = x then some r else NM.assoc k l := by
  rw [NM.assoc]
  by_cases q : x = k
  · rw [ite_eq_left (by simpa using q), ite_eq_left q.symm]
  · rw [ite_eq_right (by simpa using q), ite_eq_right fun e => q e.symm]

theorem piKids_of {fs : NM.L2.State} {w n f pd pb : Nat} {e : NEnt} (hw : fs.vals[w]? = some (.pi n f)) (hn : fs.nodes[n]? = some e)
    (he : e.row = .pi pd pb) : piKids fs w = some (pd, pb, f) := by
  unfold piKids NM.L2.nodeRow
  rw [NM.L2.rowD_of hw]
  dsimp only
  rw [hn, Option.map_some, he]

theorem piKids_no {fs : NM.L2.State} {w : Nat} {r : VRec} (hw : fs.vals[w]? = some r) (h : ∀ n f, r ≠ .pi n f) : piKids fs w = none := by
  unfold piKids
  rw [NM.L2.rowD_of hw]
  cases r with
  | pi n f => exact absurd rfl (h n f)
  | _ => rfl

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A}
  {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- **The depth word of a value** is the model's depth. -/
theorem EPre.vdep (h : EPre L T nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    ld32 C s.mem (I.V v <<< (5 : Nat) + 12) = some (nw (vdOf fs v)) ∧ vdOf fs v < fs.vals.size := by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨S, F, hM⟩ := hp.evm.mach
  obtain ⟨dv, df, h1, -⟩ := hM.dep
  have e := (h1.eq h.wf).1 v hv.2
  rw [← e]
  exact ⟨h1.vw v hv.1 hv.2, Nat.lt_of_le_of_lt (h1.le v hv.2) hv.2⟩

theorem EPre.nvals (h : EPre L T nn ty b s I fs) : fs.vals.size < 2 ^ 32 := by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨S, F, hM⟩ := hp.evm.mach
  by_cases q : fs.vals.size ≤ 1
  · omega
  · have q1 := hM.st.vf.ids.V_lo (fs.vals.size - 1) (by omega) (by omega)
    have q2 := hM.st.vf.ids.V_hi (fs.vals.size - 1) (by omega) (by omega)
    omega

/-- **The domain of a `∀` row**, in the column and in the table. -/
theorem EPre.putDom (hV : EnvN L) (h : EPre L T nn ty b s I fs) {x r n f : Nat} (hx : VOK fs x) (hrow : fs.vals[x]? = some (.pi n f))
    (hd : DomRow fs (.val x) r) :
    ∃ m', st32 C s.mem (I.V x <<< (5 : Nat) + 24) (I.V r) = some m' ∧
      EStep L T nn ty b s.mem s.ffi I fs (ty.put 1 x (I.V r)) { s with mem := m' } I (setT (fun t => { t with dom := (.val x, r) :: t.dom }) fs) := by
  have hCo := h.cols
  have hr : VOK fs r := hd.1
  have oth : ∀ c v, c ≠ 1 → (ty.put 1 x (I.V r)).col c v = ty.col c v := fun c v q => ite_eq_right fun e => q e.1
  have oth' : ∀ v, v ≠ x → (ty.put 1 x (I.V r)).col 1 v = ty.col 1 v := fun v q => ite_eq_right fun e => q e.2
  refine h.putC hV (c := 1) (by decide) hx hr (fun t => { t with dom := (.val x, r) :: t.dom }) rfl
    ⟨rfl, fun c v _ q _ _ => oth c v q, fun v rr h1 _ h3 => oth' v fun e => ?_, fun v _ _ _ => oth 2 v (by decide)⟩ (fun m' hf => ?_) rfl rfl ?_
  · rw [e, hrow] at h1; obtain rfl := Option.some.inj h1; exact h3 rfl
  · exact { hCo with
      zero := fun c v hv => by
        show (if c = 1 ∧ v = x then _ else _) = _
        rw [ite_eq_right fun e => absurd hx.2 (by rw [← e.2]; exact Nat.not_lt.mpr hv)]; exact hCo.zero c v hv
      wcc := fun v rr v0 h1 h2 => (oth' v fun e => by
        have h1 : fs.vals[v]? = some rr := h1
        rw [e, hrow] at h1; obtain rfl := Option.some.inj h1; exact nomatch h2).trans (hCo.wcc v rr v0 h1 h2)
      dom := fun v n f h1 => by
        show (if 1 = 1 ∧ v = x then _ else _) = optW I.V (NM.assoc (T2.val v) ((T2.val x, r) :: fs.c.t.dom))
        rw [assoc_consT]
        by_cases q : v = x
        · rw [ite_eq_left ⟨rfl, q⟩, ite_eq_left (congrArg T2.val q)]; rfl
        · rw [ite_eq_right fun e => q e.2, ite_eq_right fun e => q (T2.val.inj e)]; exact hCo.dom v n f h1
      w := fun v rr v0 h1 h2 => (oth 2 v (by decide)).trans (hCo.w v rr v0 h1 h2)
      red := fun v h1 => (oth 4 v (by decide)).trans (hCo.red v h1)
      unf := fun v h1 => (oth 0 v (by decide)).trans (hCo.unf v h1)
      rdom := fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨hr, fun v e => T2.val.inj e ▸ hx⟩
        · exact hCo.rdom p hp
      ldom := fun n f => by
        show ty.lcol n f = optW I.V (NM.assoc (T2.lamTy n f) ((T2.val x, r) :: fs.c.t.dom))
        rw [assoc_consT, ite_eq_right fun e => nomatch e]; exact hCo.ldom n f
      rlam := fun p hp n f e => by
        rcases List.mem_cons.mp hp with rfl | hp
        · exact nomatch e
        · exact hCo.rlam p hp n f e
      fixC := fun k y hy => (hCo.fixC k y hy).imp id id
      fixW := fun k y hy => (hCo.fixW k y hy).imp id id
      burn := fuel_congr hf hCo.burn }
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact .inr hd
    · exact .inl hp

/-- **A `∀` row**, as the program reads it. -/
structure PiRd (C : Ctx) (s : St σ) (I : IdMap) (nn : Nat) (fs : NM.L2.State) (w pd pb f : Nat) : Prop where
  kids : piKids fs w = some (pd, pb, f)
  tag : ld8 C s.mem (I.V w <<< (5 : Nat) + 20) = some 9
  wf : ld32 C s.mem (I.V w <<< (5 : Nat) + 4) = some (I.F f)
  wd : ∃ N, ld32 C s.mem (I.V w <<< (5 : Nat)) = some N ∧ ld32 C s.mem (N <<< (4 : Nat)) = some (I.N pd) ∧ ld32 C s.mem (N <<< (4 : Nat) + 4) = some (I.N pb)
  dlt : pd < nn
  blt : pb < nn
  fr : ∃ fr, fs.frames[f]? = some fr

theorem EPre.piRd (h : EPre L T nn ty b s I fs) {w n f : Nat} (hw : VOK fs w) (hr : fs.vals[w]? = some (.pi n f)) : ∃ pd pb, PiRd C s I nn fs w pd pb f := by
  obtain ⟨⟨e, pd, pb, he, her⟩, hfr⟩ := h.wf.rows w _ hr
  obtain ⟨t1, t2⟩ := h.vtag hw.1 hr
  obtain ⟨r1, r2, -⟩ := h.vrow hw.1 hr rfl
  have hnr := h.nrow he
  rw [her] at hnr
  obtain ⟨-, n2, n3, n4, n5⟩ := hnr
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨S, F, hM⟩ := hp.evm.mach
  exact ⟨pd, pb, piKids_of hr he her, t1, r2, ⟨_, r1, n2, n3⟩, n4, n5, NM.L2.get_of_lt t2.2⟩

theorem Fd_pi_dom (h : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [112, 105, 95, 100, 111, 109]) [a] = Nm.l_pi_dom C a := by
  unfold Fd; rw [Nm.F_pi_dom h]; rfl
theorem Fd_pi_dom_slow (h : CtxOK C Nm.prog Nm.exns) (a : W) :
    Fd (σ := σ) C Nm.prog (nm [112, 105, 95, 100, 111, 109, 95, 115, 108, 111, 119]) [a] = Nm.l_pi_dom_slow C a := by
  unfold Fd; rw [Nm.F_pi_dom_slow h]; rfl
theorem Fd_pi_cod (h : CtxOK C Nm.prog Nm.exns) (a c : W) : Fd (σ := σ) C Nm.prog (nm [112, 105, 95, 99, 111, 100]) [a, c] = Nm.l_pi_cod C a c := by
  unfold Fd; rw [Nm.F_pi_cod h]; rfl
theorem Fd_pi_cod_og (h : CtxOK C Nm.prog Nm.exns) (a c d : W) :
    Fd (σ := σ) C Nm.prog (nm [112, 105, 95, 99, 111, 100, 95, 111, 103]) [a, c, d] = Nm.l_pi_cod_og C a c d := by
  unfold Fd; rw [Nm.F_pi_cod_og h]; rfl

/-- **`pi_dom`** at a `∀` row is the model's `domM`. -/
theorem pi_dom_wp (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    (h : EPre L T nn ty b s I fs) {w n f pd pb : Nat} (hw : VOK fs w) (hr : fs.vals[w]? = some (.pi n f)) (hk : PiRd C s I nn fs w pd pb f) :
    wp (Fd C Nm.prog (nm [112, 105, 95, 100, 111, 109]) [I.V w]) (fun y s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun d fs' I' => Runs (fun i => K.lift (domM ops i.1 (.val w) pd f)) fs d fs' ∧ VOK fs' d ∧ y = I'.V d) s') X s := by
  rw [Fd_pi_dom hctx]
  dsimp only [Nm.l_pi_dom, Nm.s_pi_dom]
  refine wp_ev (a := optW I.V (NM.assoc (T2.val w) fs.c.t.dom)) (by rw [← h.cols.dom w n f hr]; exact h.colRd hw 1) ?_
  cases ha : NM.assoc (T2.val w) fs.c.t.dom with
  | some d =>
    have hd := (h.cols.rdom _ (assoc_in ha)).1
    refine wp_ite (fun q => absurd q (h.V_ne hd)) fun _ => wp_pure ⟨d, fs, I, ty, ⟨runs_lift (m := fun k => domM ops k (.val w) pd f) (K0 := 0) fun k _ => ?_, hd, rfl⟩, EStep.refl h⟩
    unfold domM; rw [ha]
  | none =>
    refine wp_ite (fun _ => wp_retS ?_) fun q => absurd rfl q
    rw [Fd_pi_dom_slow hctx]
    refine wp_call ((?_ : wp (Nm.l_pi_dom_slow C (I.V w)) (fun y s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun d fs' I' => Runs (fun i => K.lift (domM ops i.1 (.val w) pd f)) fs d fs' ∧ VOK fs' d ∧ y = I'.V d) s') X s.dec).imp (fun _ _ q => wp_pure q)
        fun _ _ _ x => wp_throw x)
    dsimp only [Nm.l_pi_dom_slow, Nm.s_pi_dom_slow]
    obtain ⟨N, k1, k2, -⟩ := hk.wd
    obtain ⟨fr, hfr⟩ := hk.fr
    refine wp_ev (a := N) (by exact k1) (wp_ev (a := I.N pd) (by exact k2) (wp_ev (a := I.F f) (by exact hk.wf) (wp_retS ?_)))
    rw [Fd_eval hctx]
    refine wp_call ((eval_eng (s := s.dec.dec) hops hV hE h.dec.dec hk.dlt hfr).imp ?_ fun _ _ _ x => wp_throw x)
    rintro _ s1 ⟨d, fs1, I1, ty1, ⟨⟨q1, q2⟩, rfl⟩, q3⟩
    have q3 : EStep L T nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 := q3
    have hw1 : VOK fs1 w := ⟨hw.1, q3.le.vlt hw.2⟩
    have hdn : pd < fs.nodes.size := by obtain ⟨cells, hp, -⟩ := h.far; rw [hp.evm.nod.sz]; exact hk.dlt
    obtain ⟨-, -, -, -, -, q4⟩ := q1.facts hops h.wf h.cok hfr
    obtain ⟨m', p1, p2⟩ := q3.pre.putDom hV hw1 (q3.le.vals w _ hr) (r := d) ⟨q2, pd, pb, f, NM.L2.piKids_le q3.le hk.kids, q3.le.nlt hdn, ⟨fr, q3.le.frames f fr hfr⟩, by
      rw [NM.L2.absN_le h.wf q3.le hdn, NM.L2.absF_le h.wf q3.le hfr]; exact q4⟩
    rw [q3.ext.V w hw.2] at p1
    refine wp_upd (by exact p1) (wp_pure ⟨d, setT (fun t => { t with dom := (.val w, d) :: t.dom }) fs1, I1, _, ⟨?_, q2, rfl⟩, q3.trans p2⟩)
    obtain ⟨K0, q1⟩ := q1
    refine runs_lift (m := fun k => domM ops k (.val w) pd f) (K0 := K0) fun k hk => ?_
    unfold domM; rw [ha]; dsimp only; rw [q1 k hk]

/-- **`fresh`** is the model's `fresh2`. -/
theorem fresh_wp (h : EPre L T nn ty b s I fs) (hV : EnvN L) {l d : Nat} (hl : l < fs.vals.size) (hd : VOK fs d) :
    wp (Nm.l_fresh C (nw l) (I.V d)) (fun y s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun x fs' I' => fresh2 l d fs = .ok (x, fs') ∧ VOK fs' x ∧ y = I'.V x) s') X s := by
  obtain ⟨d1, d2⟩ := h.vdep hd
  have hn := h.nvals
  dsimp only [Nm.l_fresh, Nm.s_fresh]
  have hm : max l (vdOf fs d) < fs.vals.size := by omega
  refine wp_ev (a := nw (vdOf fs d)) (by exact d1) (wp_retS (wp_seqM (fun vs s' => s = s' ∧ vs.getD 1 0 = nw (max l (vdOf fs d)) ∧ vs.getD 2 0 = I.V d) ?_ ?_))
  · refine wp_ite (fun q => wp_pure ⟨rfl, ?_, rfl⟩) fun q => wp_pure ⟨rfl, ?_, rfl⟩ <;>
      rw [BitVec.lt_def, nw_toNat (by omega), nw_toNat (by omega)] at q
    · rw [Nat.max_eq_right (by omega)]; rfl
    · rw [Nat.max_eq_left (by omega)]; rfl
  rintro vs s' ⟨rfl, e1, e2⟩
  rw [e1, e2]
  obtain ⟨⟨cells, hp, hT⟩, hCo, hJ⟩ := h
  refine wp_call ((hp.evm.intern (s := s.dec) hp.evc hp.top (r := .var (max l (vdOf fs d)) d) (tag := 7) (a := nw (max l (vdOf fs d))) (c := I.V d) (k := 0)
    (vd := nw (max l (vdOf fs d)) + 1) ⟨by omega, hd⟩ rfl ⟨fun _ => rfl, fun q => absurd q (by decide), fun q => absurd q (by decide), fun q => absurd rfl q⟩
    (fun l' ty' q => by injection q with q1 q2; rw [← q1]; exact hm)).imp ?_ fun _ _ _ x => wp_throw x)
  intro y s' hr
  refine wp_pure ((Res.eng hV hCo hJ hp.evc hp.top hp.evm.far hT hr ?_).imp ?_)
  · rintro v fs' I' ⟨q1, -, -⟩
    obtain ⟨c1, c2, c3, -⟩ := NM.L2.fresh2_spec hp.wf hd q1
    exact ⟨c1, c2, hp.cok.mono hp.wf c1 c3, by rw [c3]⟩
  · rintro v fs' I' ⟨q1, q2, -⟩
    obtain ⟨-, -, -, -, c5, -⟩ := NM.L2.fresh2_spec hp.wf hd q1
    exact ⟨q1, c5, q2⟩

/-- **`fr_open`** for the engine. -/
theorem fr_open_eng (hV : EnvN L) (h : EPre L T nn ty b s I fs) {f n v : Nat} {fr : FRec} (hf : fs.frames[f]? = some fr) (hn : n < nn) (hv : VOK fs v) :
    wp (Nm.l_fr_open C (I.N n) (I.F f) (I.V v)) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun g fs' I' => (frMake f n [v] fs = .ok (g, fs') ∧ ∃ fr, fs'.frames[g]? = some fr) ∧ x = I'.F g) s') X s := by
  obtain ⟨⟨cells, hp, hT⟩, hCo, hJ⟩ := h
  obtain ⟨S, F, hM⟩ := hp.evm.mach
  obtain ⟨e, he⟩ : ∃ e, fs.nodes[n]? = some e := ⟨_, Array.getElem?_eq_getElem (hp.evm.nod.sz ▸ hn)⟩
  refine (fr_open_wp (S := S) hV.reg hV.far hp.evc.hX hM hp.evm.far hT hp.evm.frc hp.evm.hint (fun x a1 a2 => hp.evc.dom x a1 (.inl a2)) hp.evm.nod hf he hv.2
    (Nat.pos_iff_ne_zero.mp hv.1)).imp ?_ fun _ _ _ x => x
  intro x s' hg
  have hP : ∀ x ∈ [v], x < fs.vals.size := fun x hx => by rw [List.mem_singleton.mp hx]; exact hv.2
  refine ((EvM.frGot hp.evm hV.sep hp.top hg).eng hV.fuel hCo hJ hp.evc hp.top ?_).imp ?_
  · rintro g fs' I' ⟨q, -⟩
    obtain ⟨c1, c2, -, -, -⟩ := NM.L2.frMake_spec hp.wf he hf hP q
    have c3 := NM.L2.frMake_c q
    exact ⟨c1, c2, hp.cok.mono hp.wf c1 c3, by rw [c3]⟩
  · rintro g fs' I' ⟨q, q2⟩
    obtain ⟨-, -, c3, -, -⟩ := NM.L2.frMake_spec hp.wf he hf hP q
    exact ⟨⟨q, c3⟩, q2⟩

/-- **`pi_cod`** at a `∀` row is the model's `piCod2`. -/
theorem pi_cod_wp (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    (h : EPre L T nn ty b s I fs) {w x f pd pb : Nat} (hx : VOK fs x) (hk : PiRd C s I nn fs w pd pb f) :
    wp (Fd C Nm.prog (nm [112, 105, 95, 99, 111, 100]) [I.V w, I.V x]) (fun y s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun d fs' I' => Runs (fun i => piCod2 ops i.1 pb f x) fs d fs' ∧ VOK fs' d ∧ y = I'.V d) s') X s := by
  rw [Fd_pi_cod hctx]
  dsimp only [Nm.l_pi_cod, Nm.s_pi_cod]
  refine wp_retS ?_
  rw [Fd_pi_cod_og hctx]
  refine wp_call ((?_ : wp (Nm.l_pi_cod_og C (I.V w) (I.V x) 0) (fun y s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun d fs' I' => Runs (fun i => piCod2 ops i.1 pb f x) fs d fs' ∧ VOK fs' d ∧ y = I'.V d) s') X s.dec).imp (fun _ _ q => wp_pure q)
        fun _ _ _ x => wp_throw x)
  dsimp only [Nm.l_pi_cod_og, Nm.s_pi_cod_og]
  obtain ⟨N, k1, -, k3⟩ := hk.wd
  obtain ⟨fr, hfr⟩ := hk.fr
  refine wp_ev (a := N) (by exact k1) (wp_ev (a := I.N pb) (by exact k3) (wp_ev (a := 9) (by exact hk.tag) (wp_retS (wp_seqI (fun _ _ => False) ?_ fun _ _ q => q.elim))))
  refine wp_ite (fun _ => wp_ev (a := I.F f) (by exact hk.wf) ?_) fun q => absurd rfl q
  refine wp_call ((fr_open_eng (s := s.dec.dec) hV h.dec.dec hfr hk.blt hx).imp ?_ fun _ _ _ x => wp_throw x)
  rintro _ s1 ⟨g, fs1, I1, ty1, ⟨⟨q1, fr1, q2⟩, rfl⟩, q3⟩
  have q3 : EStep L T nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 := q3
  refine wp_ite (fun _ => wp_popS ?_) fun q => absurd rfl q
  rw [Fd_eval hctx, ← q3.ext.N]
  refine wp_call ((eval_eng (s := s1.dec) hops hV hE q3.pre.dec hk.blt q2).imp ?_ fun _ _ _ x => wp_throw x)
  rintro _ s2 ⟨y, fs2, I2, ty2, ⟨⟨⟨K0, u1⟩, u2⟩, rfl⟩, u3⟩
  refine wp_pure ⟨y, fs2, I2, ty2, ⟨?_, u2, rfl⟩, q3.trans u3⟩
  exact (runs_lift (m := fun _ => frMake f pb [x]) (K0 := 0) fun _ _ => q1).bind (g := fun i f2 => K.lift (NM.L2.eval ops false i.1 pb f2)) (runs_lift u1)
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.pi_dom_wp
#print axioms ConPanqueque.Lift.Stores.fresh_wp
#print axioms ConPanqueque.Lift.Stores.pi_cod_wp
