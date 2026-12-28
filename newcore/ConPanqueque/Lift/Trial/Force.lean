import ConPanqueque.Lift.Trial.WhCore

/-!
# Trial: the force of an application (`force_appw`), in general

`EvalForce.lean` proves `force_app` for a strict application, where the evaluator needs it.  Here the head may be a closure or a thunk: then
`apply_all` runs on the arguments while their block is still on the scratch stack.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ ne_of_toNat relName lo32_small optW)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open NM.L2 (FRec FCell AtomOps Atoms VRec NEnt K VOK rowD applyAll2 whnfCore2 whnf2 setT mkApp2)

variable {σ : Type}

/-- The spine loop is the model's `evalHA`. -/
theorem evalHA_of {ops : AtomOps} {wr : Bool} {fs fs1 : NM.L2.State} {f n hd hv : Nat} {xs : List Nat} (h : Spine fs.nodes n hd xs)
    (hh : Evals ops wr hd f fs hv fs1) : ∀ {vs : List Nat} {fs2 : NM.L2.State}, EvL ops wr f xs vs fs1 fs2 →
    ∃ K, ∀ k, K ≤ k → NM.L2.evalHA ops wr k n f fs = .ok ((hv, vs), fs2) := by
  induction h with
  | @head n e h1 h2 =>
    rintro vs fs2 ⟨rfl, rfl⟩
    obtain ⟨K, hK⟩ := hh
    refine ⟨K + 1, fun k hk => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [NM.L2.evalHA]
    simp only [h1]
    exact NM.L2.ebind_ok.mpr ⟨_, hK k (by omega), rfl⟩
  | @app n e a x hd' hd xs h1 h2 _ ih =>
    intro vs fs2 hL
    obtain ⟨vs', v, fs3, rfl, h3, K2, h4⟩ := evL_unsnoc hL
    obtain ⟨K1, h5⟩ := ih hh h3
    refine ⟨max K1 K2 + 1, fun k hk => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [NM.L2.evalHA]
    simp only [h1, h2]
    exact NM.L2.ebind_ok.mpr ⟨_, h5 k (by omega), NM.L2.ebind_ok.mpr ⟨_, h4 k (by omega), rfl⟩⟩

/-- A step of the stores followed by L1's policy point. -/
theorem runs_hook {α : Type} {k : Nat → NM.L2.M α} {fs fs1 : NM.L2.State} {a : α} {K0 : Nat} (h : ∀ k', K0 ≤ k' → k k' fs = .ok (a, fs1)) :
    Runs (fun i => NM.L2.K.hook (k i.1)) fs a fs1 := by
  refine ⟨K0, [NM.L2.absOrg fs1], fun i hi _ => ?_⟩
  show NM.L2.K.hook _ fs = _
  unfold NM.L2.K.hook
  rw [h i.1 hi]

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A} {Sx : Nat → NM.L2.Steps}
  {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- The evaluator's steps with a block on the scratch stack, for the engine. -/
theorem EPre.block (hV : EnvN L) (hCo : Cols C ty s.mem I fs) (hJ : T.J ty s.mem s.ffi I fs) {cells : Array FCell} (hp : Pre L cells nn ty b s I fs)
    (hT : FarTab C s.mem I cells) {t : W} {s8 : St σ} {I2 : IdMap} {fs2 : NM.L2.State} (h1 : SameF s.ffi s8.ffi) (h2 : IdExt I I2 fs)
    (h3 : fs2.nodes = fs.nodes) (h4 : Grow fs fs2) (h5 : fs.Le fs2) (h6 : fs2.c.t = fs.c.t) (h7 : Pre L cells nn ty t s8 I2 fs2)
    (h8 : EvO C L.A b s.mem s8.mem) (h9 : b.toNat ≤ t.toNat) : EMid L T nn ty b t s.mem s.ffi I fs ty s8 I2 fs2 := by
  have e0 : GFC.toNat = 68719477792 := rfl
  have e3 : nFAR.d.toNat = 68719481856 := rfl
  have e4 : nFAR.p.toNat = 220924477440 := rfl
  have e5 := GSS_nat
  refine ⟨h1, h2, h3, h4, h5, ⟨rfl, rfl⟩, ⟨⟨cells, h7, hT.frame hV.reg hp.evm.far h2.V fun q hq => h8.out q fun c => ?_⟩,
    hCo.keep h2 h5 h4.vals h6 (h8.out _ (fuel_out hV.fuel).1), T.keep hJ h1 h2 h5 h3 (by rw [h6]) (.refl _ _) fun a a1 _ _ => h8.out a a1⟩, h8.keep, h9⟩
  have hn : q.toNat = 68719477792 ∨ (68719481856 ≤ q.toNat ∧ q.toNat < 68719481920) ∨ 220924477440 ≤ q.toNat := by
    rcases hq with hq | hq
    · rw [hq]; exact .inl e0
    · unfold T64.Own at hq; omega
  have hlt : q.toNat = 68719477792 ∨ (68719481856 ≤ q.toNat ∧ q.toNat < 68719481920) ∨ (220924477440 ≤ q.toNat ∧ q.toNat < 220924477440 + 2 ^ 30) := by
    rcases hq with hq | hq
    · rw [hq]; exact .inl e0
    · unfold T64.Own at hq; omega
  rcases c with c | c | c | c | c | c | c
  · have := c.cases; omega
  · unfold AreaC at c; omega
  · unfold AreaL at c; omega
  · unfold AreaK at c; omega
  · unfold AreaT SSBn at c; omega
  · rw [c] at hn; omega
  · exact hV.sep q c hq

set_option maxHeartbeats 1000000 in
/-- **`force_appw`** at an application: head and arguments are evaluated, and the head is applied. -/
theorem force_appw_eng (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    {N : Nat} (hW : WhAt L T Sx nn N) (hN : s.clock ≤ N) (h : EPre L T nn ty b s I fs) {n f a x hh : Nat} {fr : FRec} {e : NEnt}
    (hf : fs.frames[f]? = some fr) (hn : fs.nodes[n]? = some e) (hr : e.row = .app a x hh) :
    wp (Nm.l_force_appw C (I.N n) (I.F f)) (fun y s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun v fs' I' => Runs (fun i => NM.L2.K.hook (NM.L2.evalHA ops true i.1 n f) >>= fun p => applyAll2 ops (Sx i.1) i.2 p.1 p.2) fs v fs' ∧
        VOK fs' v ∧ y = I'.V v) s') X s := by
  obtain ⟨⟨cells, hp, hT⟩, hCo, hJ⟩ := h
  have hrow := (hp.evm.nod.row n e hn).row
  rw [hr] at hrow
  obtain ⟨t1, t2, -, -, u1, u2, -⟩ := hrow
  dsimp only [Nm.l_force_appw, Nm.s_force_appw]
  refine wp_ev (a := 4) (by exact t1) (wp_ite (fun q => absurd rfl q) fun _ => ?_)
  refine wp_ev (a := b) (by exact hp.evm.top hp.evc) (wp_ev (a := I.N a) (by exact t2) (wp_retS ?_))
  refine wp_force true hctx hops (hE true cells ty N) hp hN hf hn hr ?_
  intro hd xs s8 hv rv vs fsh I2 fs2 t w1 w4 w5 w7 w8 hsp hx0 a2 hrv hB hdT hc8 hA
  obtain ⟨K0, hK0⟩ := evalHA_of hsp a2 (by have := hA.ev; rwa [List.take_length] at this)
  obtain ⟨m1, m2, m3, m4, m5, -, m6⟩ := NM.L2.evalHA_sim hops K0 true n f fs fs2 (hv, vs) fr hp.wf hp.cok hf (hK0 K0 (Nat.le_refl _))
  have b1 := hp.top.lo; have b2 := hp.top.hi; have b3 := hp.top.al
  unfold SSBn at b1; unfold SSE at b2
  have t9 := hB.hT.hi; have t10 := hB.lo; unfold SSE at t9
  have b8 : (b + 8).toNat = b.toNat + 8 := addK _ 8 (by omega)
  have hsl : (slot4 (b + 8) xs.length).toNat = b.toNat + 8 + 4 * xs.length := hB.slot (Nat.le_refl _)
  have eG := GSS_nat
  have hlen := hA.len
  have hM8 : EMid L T nn ty b t s.mem s.ffi I fs ty s8 I2 fs2 := EPre.block hV hCo hJ hp hT hA.sf hA.ext hA.nodes hA.grow m1 m6.t hA.pre hA.out (by omega)
  have hv8 : VOK fs2 hv := m4
  obtain ⟨av, vr, rfl⟩ : ∃ av vr, vs = av :: vr := by
    cases vs with
    | nil => exact absurd (List.length_eq_zero_iff.mp hlen.symm) hx0
    | cons a r => exact ⟨a, r, rfl⟩
  have hcnt : (slot4 (b + 8) xs.length - (b + 8)) >>> (2 : Nat) = BitVec.ofNat 64 (av :: vr).length := by
    apply BitVec.eq_of_toNat_eq
    rw [hlen, BitVec.toNat_ushiftRight, BitVec.toNat_sub, hsl, b8, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  have hat : ArgsAt C s8.mem (b + 8) ((av :: vr).map I2.V) := by
    refine ⟨by omega, by rw [List.length_map, hlen]; omega, fun j w hw => ?_⟩
    rw [List.getElem?_map] at hw
    cases hj : (av :: vr)[j]? with
    | none => rw [hj] at hw; exact nomatch hw
    | some u =>
      rw [hj] at hw
      obtain rfl := Option.some.inj hw
      exact hA.done j u hj
  have hrun : ∀ r fs', Runs (fun i => applyAll2 ops (Sx i.1) i.2 hv (av :: vr)) fs2 r fs' →
      Runs (fun i => NM.L2.K.hook (NM.L2.evalHA ops true i.1 n f) >>= fun p => applyAll2 ops (Sx i.1) i.2 p.1 p.2) fs r fs' := fun r fs' q =>
    (runs_hook (k := fun k => NM.L2.evalHA ops true k n f) hK0).bind (g := fun i p => applyAll2 ops (Sx i.1) i.2 p.1 p.2) q
  obtain ⟨rr, tg, hrr, htg, k8, k13, -⟩ := hM8.pre.tag hv8
  have hk : (rowD fs2 hv).kind = rr.kind := by rw [NM.L2.rowD_of hrr]
  refine wp_ev (a := t) (by exact hM8.pre.ss.1) (wp_ev (a := b) (by exact hA.base) (wp_ev (a := I2.V hv) (by exact hA.headw) (wp_ev (a := tg) (by exact htg) ?_)))
  refine wp_seqI (fun ws s9 => s9 = s8 ∧ ws = [slot4 (b + 8) xs.length, I2.V hv, t, slot4 (b + 8) xs.length, w4, w5, b, w7, w8])
    (wp_ite (fun n8 => wp_ite (fun n13 => ?_) fun q => wp_pure ⟨rfl, rfl⟩) fun q => wp_pure ⟨rfl, rfl⟩) ?_
  · -- a neutral head
    have hP := hM8.pop hV hp.top
    refine wp_st64 (by exact hM8.pre.ss.2) (wp_popS ?_)
    show wp ((Nm.l_mk_app C (I2.V hv) (b + 8) ((slot4 (b + 8) xs.length - (b + 8)) >>> (2 : Nat))).call _ _) _ _ _
    rw [hcnt]
    obtain ⟨⟨cells9, hp9, hT9⟩, hCo9, hJ9⟩ := hP.pre
    refine wp_call ((hp9.evm.mkAppP (s := St.dec ⟨upd1 s8.mem GSS b, s8.clock, s8.ffi⟩) hp9.evc hp9.top (p := b + 8) hv8.1 hv8.2 m5
      ⟨hat.al, hat.fits, fun j w hw => ?_⟩ (.inl (by omega))).imp ?_ fun _ _ _ x => wp_throw x)
    · rw [← hat.rd j w hw]
      have hj := (List.getElem?_eq_some_iff.mp hw).1
      rw [List.length_map, hlen] at hj
      have q := hB.slot (j := j) (by omega)
      have q2 := align8_toNat (slot4 (b + 8) j)
      exact ld32_congr (by omega) (upd1_ne _ _ (ne_of_toNat (by omega)))
    · intro y s10 hy
      refine wp_pure (ERes.after (s1 := St.dec ⟨upd1 s8.mem GSS b, s8.clock, s8.ffi⟩) ⟨hP.sf, hP.ext, hP.nodes, hP.grow, hP.le, hP.gh, hP.pre.dec, hP.keep⟩
        ((Res.eng hV hCo9 hJ9 hp9.evc hp9.top hp9.evm.far hT9 hy ?_).imp ?_))
      · rintro v fs' I' ⟨q1, -⟩
        obtain ⟨z1, z2, -⟩ := NM.L2.mkApp2_spec hp9.wf hv8 m5 q1
        have z3 := NM.L2.mkApp2_c q1
        exact ⟨z1, z2, hp9.cok.mono hp9.wf z1 z3, by rw [z3]⟩
      · rintro v fs' I' ⟨q1, q2⟩
        obtain ⟨-, -, z1, z2, -⟩ := NM.L2.mkApp2_spec hp9.wf hv8 m5 q1
        exact ⟨hrun _ _ (runs_cons (runs_force (.inr ⟨by rw [hk]; exact fun c => n13 (k13.mpr c), rfl, rfl⟩))
          (runs_spine (by rw [hk]; exact fun c => n8 (k8.mpr c)) q1)), ⟨z1, z2⟩, q2⟩
  rintro ws s9 ⟨rfl, rfl⟩
  rw [Fd_apply_all hctx]
  show wp ((Nm.l_apply_all C (I2.V hv) (b + 8) ((slot4 (b + 8) xs.length - (b + 8)) >>> (2 : Nat))).call _ _) _ _ _
  rw [hcnt]
  have src : ArgSrc C ty.sp t s9.mem I2 (b + 8) (av :: vr) := ⟨hat, .inr ⟨by unfold SSBn; omega, by rw [hlen]; omega⟩⟩
  refine wp_call ((apply_all_wp (s := s9.dec) hctx hops hV hE hW (Nat.le_trans (Nat.sub_le _ _) hc8) hM8.pre.dec hv8 m5 src).imp ?_ fun _ _ _ x => wp_throw x)
  rintro y s10 ⟨r, fs3, I3, ty3, ⟨q1, q2, q3⟩, q4⟩
  have q4 : EStep L T nn ty t s9.mem s9.ffi I2 fs2 ty3 s10 I3 fs3 := q4
  have hM := hM8.step q4
  obtain ⟨-, -, k3⟩ := hB.kept q4.keep hdT
  refine wp_ev (a := t) (by exact hM.pre.ss.1) (wp_ev (a := b) (by exact k3.trans hA.base) (wp_st64 (by exact hM.pre.ss.2) (wp_pure ?_)))
  exact ⟨r, fs3, I3, ty3, ⟨hrun _ _ q1, q2, q3⟩, hM.pop hV hp.top⟩

end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.force_appw_eng
