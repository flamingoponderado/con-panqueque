import ConPanqueque.Lift.Trial.Walk
import ConPanqueque.NM.L2.Prep

/-!
# Trial: the parts of `prepare_major`

`mk_const`, `mk_app1`, `apply_all` at a constant head; `peek_ctor`, `is_ctor_app`, `is_nat_succ_app`.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat ne_of_toNat relName lo32_small)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open NM.L2 (FCell AtomOps Atoms VRec NEnt K VOK rowD applyAll2 whnfCore2 mkApp2 internV peekTest peekCtor2 isCtorApp2 stripApp nodeRow)

variable {σ : Type}

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A} {Sx : Nat → NM.L2.Steps}
  {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- **`mk_const`**. -/
theorem mk_const_eng (hV : EnvN L) (h : EPre L T nn ty b s I fs) {c ls : Nat} (hc : c < 2 ^ 27) (hls : ls < fs.atoms.nls) (hl32 : ls < 2 ^ 32) :
    wp (Nm.l_mk_const C (nw c) (nw ls)) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun v fs' I' => internV (.const c ls) fs = .ok (v, fs') ∧ VOK fs' v ∧ fs'.vals[v]? = some (.const c ls) ∧ x = I'.V v) s') X s := by
  obtain ⟨⟨cells, hp, hT⟩, hCo, hJ⟩ := h
  dsimp only [Nm.l_mk_const, Nm.s_mk_const]
  refine wp_retS (wp_call ((hp.evm.intern (s := s.dec) hp.evc hp.top (r := .const c ls) (tag := 6) (a := nw c) (c := nw ls) (k := 0) (vd := 0) ⟨hc, hl32⟩ rfl
    ⟨fun q => absurd q (by decide), fun q => absurd q (by decide), fun q => absurd q (by decide), fun _ _ => rfl⟩).imp ?_ fun _ _ _ x => wp_throw x))
  intro y s' hr
  refine wp_pure ((Res.eng hV hCo hJ hp.evc hp.top hp.evm.far hT hr ?_).imp ?_)
  · rintro v fs' I' ⟨q1, -, -⟩
    obtain ⟨g, -, -⟩ := NM.L2.constG hp.wf hp.cok hls q1
    exact ⟨g.le, g.wf, g.cok, by rw [NM.L2.internV_c q1]⟩
  · rintro v fs' I' ⟨q1, q2, q3⟩
    obtain ⟨-, hv, -⟩ := NM.L2.constG hp.wf hp.cok hls q1
    exact ⟨q1, hv, q3, q2⟩

set_option maxHeartbeats 1000000 in
/-- **`mk_app1`**: the argument goes to the top of the scratch stack. -/
theorem mk_app1_eng (hV : EnvN L) (h : EPre L T nn ty b s I fs) {f a : Nat} (hf : VOK fs f) (ha : VOK fs a) :
    wp (Nm.l_mk_app1 C (I.V f) (I.V a)) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun v fs' I' => mkApp2 f [a] fs = .ok (v, fs') ∧ VOK fs' v ∧ x = I'.V v) s') X s := by
  have hb := h.top
  have e1 := GSS_nat
  have l1 := hb.lo; have l2 := hb.hi; have al := hb.al
  have hs2 : SSE = 148176367616 := rfl
  have hs1 : SSBn = 143881404416 := rfl
  have e2 : SPP.toNat = 68719477776 := rfl
  have q8 := align8_toNat b
  have hbn : (b + 8).toNat = b.toNat + 8 := addK b 8 (by omega)
  obtain ⟨m1, w1, w2, w3, w4⟩ := st32_frame (C := C) (m := s.mem) (a := b) (I.V a) (by omega) (h.evc.dom (align8 b) (by omega) (.inr (.inr (.inr (.inl (by unfold AreaT; omega))))))
  have hm1 : ∀ q, ¬ AreaT q → q ≠ GSS → m1 q = s.mem q := fun q q1 _ => w4 q fun e => q1 (by rw [e]; unfold AreaT; omega)
  have hg1 : m1 GSS = b := by
    rw [w4 GSS (ne_of_toNat (by omega))]; obtain ⟨cells, hp, -⟩ := h.far; exact hp.evm.ss
  have st1 : EStep L T nn ty b s.mem s.ffi I fs ty { s with mem := m1 } I fs :=
    ⟨SameF.refl _, IdExt.refl _ _, rfl, Grow.refl _, .refl _, ⟨rfl, rfl⟩, h.scr hV hm1 hg1 hb, fun q a1 a2 a3 => w3 q a2 fun e => by rw [e] at a3; omega⟩
  have hss := h.ss
  dsimp only [Nm.l_mk_app1, Nm.s_mk_app1]
  refine wp_ev (a := b) (by exact hss.1) (wp_upd (m := m1) (by exact w1) (wp_upd (m := upd1 m1 GSS (b + 8)) (by show st64 C m1 GSS _ = _; rw [st64_upd1, ite_eq_left hss.2]) (wp_retS ?_)))
  obtain ⟨⟨cells, hp, hT⟩, hCo, hJ⟩ := st1.pre
  obtain ⟨S, F, hM⟩ := hp.evm.mach
  have gS : ∀ q, AreaS q ∨ AreaFC q → q ≠ GSS := fun q hq e => by
    subst e
    rcases hq with hq | hq
    · have := hq.cases; omega
    · unfold AreaFC at hq; omega
  have hM2 : Mach C (upd1 m1 GSS (b + 8)) I S F cells nn fs ty := hM.own_same fun q hq => upd1_ne _ _ (gS q hq)
  have hal : ld32 C (upd1 m1 GSS (b + 8)) b = some (I.V a) := by
    rw [ld32_congr (by omega) (upd1_ne _ _ (ne_of_toNat (by omega))), w2, lo32_small (h.vlt ha)]
  refine wp_call ((mk_app_mach (s := St.dec ⟨upd1 m1 GSS (b + 8), s.clock, s.ffi⟩) (more := [a]) (b := b) (fun s => hp.evc.hX 11 s) hM2 hf.1 hf.2
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact ha)
    ⟨al, by show _ + 4 * 1 < _; omega, fun j x hj => by
      cases j with
      | zero => rw [slot4_zero]; injection hj with hj; rw [← hj]; exact hal
      | succ j => exact nomatch hj⟩
    (.inr ⟨by omega, .inr (by omega)⟩) hp.evm.hint.hint).imp ?_ fun _ _ _ x => wp_throw x)
  rintro x s3 ⟨f1, v, fs', I', S', f2, rfl, f3, f4, f5, f6⟩
  have f6 : ∀ q, ¬ AreaS q → s3.mem q = upd1 m1 GSS (b + 8) q := f6
  refine wp_upd (m := upd1 s3.mem GSS b) (by show st64 C s3.mem GSS _ = _; rw [st64_upd1, ite_eq_left hss.2]) (wp_pure ?_)
  have ho : ∀ q, ¬ AreaS q → upd1 s3.mem GSS b q = m1 q := fun q hq => by
    by_cases e : q = GSS
    · rw [e, upd1_self, hg1]
    · rw [upd1_ne _ _ e, f6 q hq, upd1_ne _ _ e]
  have f5' : Mach C (upd1 s3.mem GSS b) I' S' F cells nn fs' ty := f5.own_same fun q hq => upd1_ne _ _ (gS q hq)
  obtain ⟨n1, n2⟩ := mkApp2_all f2
  obtain ⟨g1, g2⟩ := mkApp2_st f2
  have n3 := NM.L2.mkApp2_c f2
  have hg : Grow fs fs' := ⟨fun f fr q => by rw [g1]; exact q, g2⟩
  have hCS : ∀ a, AreaC a → ¬ AreaS a := fun a ha q => by
    have := q.cases; unfold AreaC at ha; omega
  obtain ⟨q1, q2⟩ := hp.evm.step hp.top ⟨S', F, f5'⟩ f3 hg n1 n2 (by rw [n3]) (by rw [n3]) (hp.evm.frc.frame f3 hg fun a ha => ho a (hCS a ha)) f1 fun a ha _ => ho a ha
  obtain ⟨g, hv, -⟩ := NM.L2.appG hp.wf hp.cok hf (fun x hx => by rw [List.mem_singleton.mp hx]; exact ha) f2
  exact ERes.after st1 (Res.eng (P := fun v2 fs2 I2 => mkApp2 f [a] fs = .ok (v2, fs2) ∧ VOK fs2 v2 ∧ I'.V v = I2.V v2) (s' := { s3 with mem := upd1 s3.mem GSS b }) hV hCo hJ hp.evc hp.top hp.evm.far hT
    ⟨f1, v, fs', I', ⟨f2, hv, rfl⟩, f3, n1, hg, q1, q2⟩ fun v2 fs2 I2 q => by
      obtain ⟨g, -, -⟩ := NM.L2.appG hp.wf hp.cok hf (fun x hx => by rw [List.mem_singleton.mp hx]; exact ha) q.1
      exact ⟨g.le, g.wf, g.cok, by rw [NM.L2.mkApp2_c q.1]⟩)
/-! ### `apply_all` at a constant -/

theorem apply_const_run {n h ls c : Nat} {as : List Nat} {St : NM.L2.Steps} (hr : fs.vals[h]? = some (.const c ls)) {a : Nat} :
    ∃ seg, applyAll2 ops St (n + 1) h (a :: as) fs = NM.L2.K.bind (NM.L2.K.snap) (fun _ => K.lift (mkApp2 h (a :: as))) fs ∧ seg = ([] : List Nat) := by
  refine ⟨[], ?_, rfl⟩
  have hk : (rowD fs h).kind = 3 := by rw [NM.L2.rowD_of hr]; rfl
  rw [applyAll2]
  unfold NM.L2.forceThunk2 NM.L2.applyHead2
  rw [bind_at]
  have e : (K.read (fun s => (rowD s h).kind) >>= fun k => if k = 9 then whnfCore2 ops St n true h else pure h) fs = (pure h : K Nat) fs := by
    rw [read_bind, hk]; rfl
  rw [bind_cong _ e, pure_bind', read_bind, hk]; rfl

theorem apply_const_eq {h ls c r : Nat} {as : List Nat} {fs' : NM.L2.State} (hr : fs.vals[h]? = some (.const c ls))
    (q : Runs (fun i => applyAll2 ops (Sx i.1) i.2 h as) fs r fs') : mkApp2 h as fs = .ok (r, fs') := by
  obtain ⟨N, seg, mh, mhl, q⟩ := q
  have q := q (N + 1, N + 1) (Nat.le_succ _) (Nat.le_succ _) []
  cases as with
  | nil =>
    have q : applyAll2 ops (Sx (N + 1)) (N + 1) h [] fs _ = .ok r fs' seg := q
    rw [applyAll2_nil] at q
    injection q with q1 q2 _
    subst q1 q2; rfl
  | cons a as =>
    have q : applyAll2 ops (Sx (N + 1)) (N + 1) h (a :: as) fs _ = .ok r fs' seg := q
    obtain ⟨-, e, -⟩ := apply_const_run (ops := ops) (n := N) (St := Sx (N + 1)) (as := as) hr (a := a)
    rw [e] at q
    unfold NM.L2.K.bind NM.L2.K.snap K.lift at q
    dsimp only at q
    cases hm : mkApp2 h (a :: as) fs with
    | error e => rw [hm] at q; exact nomatch q
    | ok p =>
      obtain ⟨r', s'⟩ := p
      rw [hm] at q
      injection q with q1 q2 _
      rw [q1, q2]

/-- **`apply_all`** of a constant to the first `n` arguments of a value. -/
theorem apply_const_eng (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    {N : Nat} (hW : WhAt L T Sx nn N) (hN : s.clock ≤ N) (h : EPre L T nn ty b s I fs) {hd c ls v h0 n : Nat} {as : List Nat} (hh : VOK fs hd)
    (hr : fs.vals[hd]? = some (.const c ls)) (hv : VOK fs v) (hvr : fs.vals[v]? = some (.app h0 as)) (hn : n ≤ as.length) :
    ∃ w, ld32 C s.mem (I.V v <<< (5 : Nat)) = some w ∧
      wp (Fd C Nm.prog (nm [97, 112, 112, 108, 121, 95, 97, 108, 108]) [I.V hd, w <<< (2 : Nat), nw n]) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
        (fun r fs' I' => mkApp2 hd (as.take n) fs = .ok (r, fs') ∧ VOK fs' r ∧ x = I'.V r) s') X s := by
  obtain ⟨sp, p, hp, h1, h2, h3⟩ := h.pin
  obtain ⟨w, -, w1, -, -, hs⟩ := h3 v h0 as hv.1 hvr
  refine ⟨w, w1, ?_⟩
  rw [Fd_apply_all hctx]
  have hlen : (as.take n).length = n := by rw [List.length_take]; omega
  have ha : ∀ x ∈ as.take n, VOK fs x := fun x hx => by
    have := args_ok h.wf hv.2; unfold argsD at this; rw [hvr] at this
    exact this x (List.mem_of_mem_take hx)
  have key := apply_all_wp hctx hops hV hE hW hN hp hh ha (hs.take n)
  rw [hlen] at key
  refine key.imp ?_ fun _ _ _ x => x
  intro x s' q
  exact (q.imp fun r fs' I' z => ⟨apply_const_eq hr z.1, z.2⟩).unpin h1 h2

/-! ### `peek_ctor` -/

/-- The tests on the tag of a node. -/
theorem NRow.tag43 {m : W → W} {N : W} {r : NM.L2.NRec} (h : NRow C m I nn N r) :
    ∃ t, ld8 C m (N <<< (4 : Nat) + 12) = some t ∧ (t = 4 ↔ ∃ a x hh, r = .app a x hh) ∧ (t = 3 ↔ ∃ c ls, r = .const c ls) := by
  cases r with
  | app a x hh => exact ⟨4, h.1, ⟨fun _ => ⟨_, _, _, rfl⟩, fun _ => rfl⟩, ⟨fun q => absurd q (by decide), fun ⟨_, _, q⟩ => nomatch q⟩⟩
  | const c ls => exact ⟨3, h.1, ⟨fun q => absurd q (by decide), fun ⟨_, _, _, q⟩ => nomatch q⟩, ⟨fun _ => ⟨_, _, rfl⟩, fun _ => rfl⟩⟩
  | lit k x =>
    have hk := h.2.2.1
    refine ⟨_, h.1, ⟨fun q => ?_, fun ⟨_, _, _, q⟩ => nomatch q⟩, ⟨fun q => ?_, fun ⟨_, _, q⟩ => nomatch q⟩⟩ <;>
    · have q := congrArg BitVec.toNat q
      simp only [nw, BitVec.toNat_ofNat, show (4 : W).toNat = 4 from rfl, show (3 : W).toNat = 3 from rfl] at q; omega
  | _ => exact ⟨_, h.1, ⟨fun q => absurd q (by decide), fun ⟨_, _, _, q⟩ => nomatch q⟩, ⟨fun q => absurd q (by decide), fun ⟨_, _, q⟩ => nomatch q⟩⟩

theorem Fd_peek (h : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [112, 101, 101, 107, 95, 99, 116, 111, 114]) [a] = Nm.l_peek_ctor C a := by
  unfold Fd; rw [Nm.F_peek_ctor h]; rfl

/-- **`peek_ctor`** is the model's `peekCtor2`. -/
theorem peek_ctor_wp (hctx : CtxOK C Nm.prog Nm.exns) (hCt : CtRd L T nn) {N : Nat} (hW : WhAt L T Sx nn N) (hN : s.clock ≤ N) (h : EPre L T nn ty b s I fs) {v : Nat}
    (hv : VOK fs v) : wp (Nm.l_peek_ctor C (I.V v)) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun r fs' I' => Runs (fun i => peekCtor2 (whnfCore2 ops (Sx i.1) i.2 true) v) fs r fs' ∧ VOK fs' r ∧ x = I'.V r) s') X s := by
  have run : ∀ {r fs'}, Runs (fun i => bif peekTest fs v then whnfCore2 ops (Sx i.1) i.2 true v else pure v) fs r fs' →
      Runs (fun i => peekCtor2 (whnfCore2 ops (Sx i.1) i.2 true) v) fs r fs' := fun q => q.eq fun i => by
    unfold peekCtor2; rw [read_bind]
  have no : ∀ {s' : St σ}, s'.mem = s.mem → s'.ffi = s.ffi → peekTest fs v = false → ERes L T nn ty b s.mem s.ffi I fs
      (fun r fs' I' => Runs (fun i => peekCtor2 (whnfCore2 ops (Sx i.1) i.2 true) v) fs r fs' ∧ VOK fs' r ∧ I.V v = I'.V r) s' := fun e1 e2 q =>
    ⟨v, fs, I, ty, ⟨run (by rw [q]; exact Runs.pure _ _), hv, rfl⟩, (EStep.refl h).at e1 e2⟩
  obtain ⟨r, t, hr, ht, -, k13, -⟩ := h.tag hv
  dsimp only [Nm.l_peek_ctor, Nm.s_peek_ctor]
  refine wp_ev (a := t) (by exact ht) (wp_ite (fun q => wp_pure (no rfl rfl ?_)) fun q => ?_)
  · unfold peekTest; rw [NM.L2.rowD_of hr]
    cases r with
    | thunk n f => exact absurd (k13.mpr rfl) q
    | _ => rfl
  obtain ⟨n, f, rfl⟩ : ∃ n f, r = .thunk n f := by
    have := k13.mp (Decidable.byContradiction q)
    cases r with
    | thunk n f => exact ⟨n, f, rfl⟩
    | _ => exact absurd this (by simp [VRec.kind])
  clear q
  obtain ⟨cells, hp, -⟩ := h.far
  have hsz := hp.evm.nod.sz
  have hnn : n < fs.nodes.size := by rw [hsz]; exact (h.vtag hv.1 hr).2.1
  have hT : peekTest fs v = match nodeRow fs (stripApp fs fs.nodes.size n 0).1 with
      | some (.const c _) => decide ((fs.ct c).kind = 5)
      | _ => false := by unfold peekTest; rw [NM.L2.rowD_of hr]; rfl
  refine wp_ev (a := I.N n) (by exact (h.vrow hv.1 hr rfl).1) (wp_retS (wp_seqI (fun vs s' => ∃ m e, vs = [I.N m, I.V v] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ s'.clock ≤ N ∧
    fs.nodes[m]? = some e ∧ (stripApp fs fs.nodes.size n 0).1 = m) (wp_while (fun vs s' => ∃ m c k, vs = [I.N m, I.V v] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ s'.clock ≤ N ∧
      m < fs.nodes.size ∧ m < k ∧ (stripApp fs fs.nodes.size n 0).1 = (stripApp fs k m c).1) ?_ ⟨n, 0, fs.nodes.size, rfl, rfl, rfl, hN, hnn, hnn, rfl⟩) ?_))
  · rintro _ s' ⟨m, c, k, rfl, e1, e2, e3, e4, e5, e6⟩
    obtain ⟨e, he⟩ : ∃ e, fs.nodes[m]? = some e := ⟨_, Array.getElem?_eq_getElem e4⟩
    have hnr := h.nrow he
    obtain ⟨t, t1, t4, -⟩ := hnr.tag43
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hrow : nodeRow fs m = some e.row := by unfold nodeRow; rw [he]; rfl
    refine ⟨if t = 4 then 1 else 0, by show (ld8 C s'.mem (I.N m <<< (4 : Nat) + 12)).bind _ = _; rw [e1, t1]; rfl, fun q => ?_, fun q => ?_⟩
    · have q : t ≠ 4 := fun z => by rw [ite_eq_left z] at q; exact absurd q (by decide)
      refine ⟨m, e, rfl, e1, e2, e3, he, ?_⟩
      rw [e6, stripApp, hrow]
      cases hrr : e.row with
      | app a x hh => exact absurd (t4.mpr ⟨a, x, hh, hrr⟩) q
      | _ => rfl
    · have q : t = 4 := Decidable.byContradiction fun z => q (ite_eq_right z)
      obtain ⟨a, x, hh, hrr⟩ := t4.mp q
      rw [hrr] at hnr
      have hlt := h.wf.nodes.kids m e he a (by rw [hrr]; simp [NM.L2.NRec.kids])
      refine wp_ev (a := I.N a) (by show ld32 C s'.mem _ = _; rw [e1]; exact hnr.2.1) (wp_pure ⟨a, c + 1, k, rfl, e1, e2, Nat.le_trans (Nat.sub_le _ _) e3, by omega, by omega, ?_⟩)
      rw [e6, stripApp, hrow, hrr]
  rintro _ s' ⟨m, e, rfl, e1, e2, e3, he, em⟩
  have hrow : nodeRow fs m = some e.row := by unfold nodeRow; rw [he]; rfl
  rw [em, hrow] at hT
  have hnr := h.nrow he
  obtain ⟨t, t1, -, t3⟩ := hnr.tag43
  refine wp_ev (a := t) (by show ld8 C s'.mem _ = _; rw [e1]; exact t1) (wp_ite (fun q => wp_pure (no e1 e2 ?_)) fun q => ?_)
  · rw [hT]
    cases hrr : e.row with
    | const c ls => exact absurd (t3.mpr ⟨c, ls, hrr⟩) q
    | _ => rfl
  obtain ⟨c, ls, hrr⟩ := t3.mp (Decidable.byContradiction q)
  clear q
  rw [hrr] at hnr hT
  obtain ⟨-, n1, -, n2, -⟩ := hnr
  obtain ⟨w, k1, k2, k3, -⟩ := hCt.row ty b s I fs c h n2
  refine wp_ev (a := nw c) (by show ld32 C s'.mem _ = _; rw [e1]; exact n1) (wp_ev (a := w) (by show ld32 C s'.mem _ = _; rw [e1]; exact k1)
    (wp_ev (a := nw (fs.ct c).kind) (by show ld8 C s'.mem _ = _; rw [e1]; exact k2) (wp_ite (fun q => wp_pure (no e1 e2 ?_)) fun q => ?_)))
  · rw [hT]; exact decide_eq_false fun z => q (by rw [z]; rfl)
  have hk : (fs.ct c).kind = 5 := nw_inj (by omega) (by decide) (Decidable.byContradiction q)
  have hp1 := h.at e1 e2
  show wp ((Fd C Nm.prog (nm [119, 104, 110, 102, 95, 99, 111, 114, 101]) [I.V v]).call _ _) _ _ _
  rw [Fd_whnf_core hctx]
  refine wp_callC (N := N) e3 (fun hlt => hW ty b s'.dec I fs v hlt hp1.dec hv) ?_
  rintro x s2 - ⟨r, fs2, I2, ty2, ⟨a1, a2, rfl⟩, a3⟩
  refine wp_pure ⟨r, fs2, I2, ty2, ⟨run (by rw [show peekTest fs v = true from hT.trans (decide_eq_true hk)]; exact a1), a2, rfl⟩, ?_⟩
  exact ((EStep.refl h).at (s' := s'.dec) e1 e2).trans a3

/-! ### `is_ctor_app` -/

/-- **`is_ctor_app`**. -/
theorem is_ctor_app_wp (hCt : CtRd L T nn) (h : EPre L T nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    wp (Nm.l_is_ctor_app C (I.V v)) (fun x s' => s' = s ∧ (x = 0 ↔ isCtorApp2 fs v = false)) X s := by
  obtain ⟨hd, t, hh, hhd, ht, hw⟩ := h.headArgs hv
  have hr : fs.vals[hd]? = some (fs.vals[hd]'hhd.2) := Array.getElem?_eq_getElem hhd.2
  generalize fs.vals[hd]'hhd.2 = rh at hr
  obtain ⟨th, rngh⟩ := h.vtag hhd.1 hr
  have hT : isCtorApp2 fs v = match rh with
      | .const c _ => decide ((fs.ct c).kind = 5)
      | _ => false := by unfold isCtorApp2; rw [hh, NM.L2.rowD_of hr]; cases rh <;> rfl
  dsimp only [Nm.l_is_ctor_app, Nm.s_is_ctor_app]
  refine wp_ev (a := t) (by exact ht) (wp_retS (wp_seqI (fun vs s' => s = s' ∧ vs = [I.V hd, I.V v]) ?_ ?_))
  · rcases hw with ⟨q, hw⟩ | ⟨q, rfl⟩
    · exact wp_ite (fun _ => wp_ev (a := I.V hd) (by exact hw) (wp_pure ⟨rfl, rfl⟩)) fun e => absurd q e
    · exact wp_ite (fun e => absurd e q) fun _ => wp_pure ⟨rfl, rfl⟩
  rintro _ _ ⟨rfl, rfl⟩
  refine wp_ev (a := tagW rh) (by exact th) (wp_ite (fun q => wp_pure ⟨rfl, fun _ => ?_, fun _ => rfl⟩) fun q => ?_)
  · rw [hT]
    cases rh with
    | const c ls => exact absurd rfl q
    | _ => rfl
  obtain ⟨c, ls, rfl⟩ := tagW_const rngh (Decidable.byContradiction q)
  obtain ⟨w, k1, k2, k3, -⟩ := hCt.row ty b s I fs c h rngh.1
  refine wp_ev (a := nw c) (by exact (h.vrow hhd.1 hr rfl).1) (wp_ev (a := w) (by exact k1) (wp_ev (a := nw (fs.ct c).kind) (by exact k2) (wp_pure ⟨rfl, ?_⟩)))
  rw [hT]
  dsimp only
  by_cases e : (fs.ct c).kind = 5
  · rw [e, ite_eq_left (show nw 5 = 5 from rfl)]; exact ⟨fun q => absurd q (by decide), fun q => absurd q (by decide)⟩
  · have ne : ¬ nw (fs.ct c).kind = 5 := fun z => e (nw_inj (by omega) (by decide) z)
    rw [ite_eq_right ne, decide_eq_false e]; exact ⟨fun _ => rfl, fun _ => rfl⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.mk_const_eng
#print axioms ConPanqueque.Lift.Stores.mk_app1_eng
#print axioms ConPanqueque.Lift.Stores.apply_const_eng
#print axioms ConPanqueque.Lift.Stores.peek_ctor_wp
#print axioms ConPanqueque.Lift.Stores.is_ctor_app_wp
