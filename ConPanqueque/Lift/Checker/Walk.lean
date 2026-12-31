import ConPanqueque.Lift.Checker.PiDom

/-!
# `former_sort_walk`

**`walk_wp`**: the walk over the type of a family is the model's `walk2`; so `WalkAt`, the contract of `iota_case3`, follows from `whnf`.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps InstOps Atoms VRec K VOK T2 domM fresh2 piCod2 vdOf piKids sortRow instFrame formerSort2 whnf2)

variable {σ : Type}

/-! ### The model's side -/

section
variable {ops : AtomOps} {Wh : Nat × Nat → Nat → K Nat} {fs fs1 fs2 fs3 fs4 fs5 : NM.L2.State}

theorem runs_fs_zero {t w : Nat} (h : Runs (fun i => Wh i t) fs w fs1) : Runs (fun i => formerSort2 ops i.1 (Wh i) 0 t) fs (sortRow fs1 w) fs1 :=
  (h.bind (g := fun _ w => K.read fun s => sortRow s w) (Runs.read (fun s => sortRow s w) fs1)).eq fun i => by rw [formerSort2]

theorem runs_fs_none {n t w : Nat} (h : Runs (fun i => Wh i t) fs w fs1) (hk : piKids fs1 w = none) :
    Runs (fun i => formerSort2 ops i.1 (Wh i) (n + 1) t) fs none fs1 := by
  refine Runs.eq (h.bind (g := fun i w => K.read (fun s => (piKids s w, vdOf s w)) >>= fun q => _)
    ((Runs.read (fun s => (piKids s w, vdOf s w)) fs1).bind ?_)) fun i => by rw [formerSort2]
  dsimp only
  rw [hk]
  exact Runs.pure _ _

theorem runs_fs_succ {n t w pd pb f d x cod : Nat} {r : Option Nat} (h : Runs (fun i => Wh i t) fs w fs1) (hk : piKids fs1 w = some (pd, pb, f))
    (h1 : Runs (fun i => K.lift (domM ops i.1 (.val w) pd f)) fs1 d fs2) (h2 : fresh2 (vdOf fs1 w) d fs2 = .ok (x, fs3))
    (h3 : Runs (fun i => piCod2 ops i.1 pb f x) fs3 cod fs4) (h4 : Runs (fun i => formerSort2 ops i.1 (Wh i) n cod) fs4 r fs5) :
    Runs (fun i => formerSort2 ops i.1 (Wh i) (n + 1) t) fs r fs5 := by
  refine Runs.eq (h.bind (g := fun i w => K.read (fun s => (piKids s w, vdOf s w)) >>= fun q => _)
    ((Runs.read (fun s => (piKids s w, vdOf s w)) fs1).bind ?_)) fun i => by rw [formerSort2]
  dsimp only
  rw [hk]
  exact h1.bind (g := fun i dom => K.lift (fresh2 (vdOf fs1 w) dom) >>= fun x => piCod2 ops i.1 pb f x >>= fun cod => formerSort2 ops i.1 (Wh i) n cod)
    ((runs_lift (m := fun _ => fresh2 (vdOf fs1 w) d) (K0 := 0) fun _ _ => h2).bind
      (g := fun i x => piCod2 ops i.1 pb f x >>= fun cod => formerSort2 ops i.1 (Wh i) n cod) (h3.bind (g := fun i cod => formerSort2 ops i.1 (Wh i) n cod) h4))
end

section
variable {C : Ctx} {ops : AtomOps} {io : InstOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A}
  {IP : (W → W) → Atoms → Nat → List ConLeche.Name → Nat → Prop} {Sx : Nat → NM.L2.Steps}
  {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

theorem PiRd.step {ty1 : Gh} {m : W → W} {φ : HolFfiState σ} {s1 : St σ} {I1 : IdMap} {fs1 : NM.L2.State} {w n pd pb f : Nat} {s0 : St σ} (h : PiRd C s0 I nn fs w pd pb f)
    (hw : VOK fs w) (hr : fs.vals[w]? = some (.pi n f)) (q : EStep L T nn ty b m φ I fs ty1 s1 I1 fs1) : PiRd C s1 I1 nn fs1 w pd pb f := by
  obtain ⟨pd', pb', q1⟩ := q.pre.piRd ⟨hw.1, q.le.vlt hw.2⟩ (q.le.vals w _ hr)
  have e := q1.kids.symm.trans (NM.L2.piKids_le q.le h.kids)
  injection e with e
  injection e with e1 e
  injection e with e2 _
  subst e1 e2
  exact q1

theorem tagW_pi {nv nf : Nat} {r : VRec} (h : Rng nv nf nn r) (q : tagW r = 9) : ∃ n f, r = .pi n f := by
  cases r with
  | pi n f => exact ⟨n, f, rfl⟩
  | lit k x =>
    have h2 := h.2.1
    have q := congrArg BitVec.toNat (show nw k = 9 from q)
    rw [nw_toNat (by omega), show (9 : W).toNat = 9 from rfl] at q; omega
  | _ => exact absurd q (by simp only [tagW]; decide)

theorem tagW_ne10 {nv nf : Nat} {r : VRec} (h : Rng nv nf nn r) : tagW r ≠ 10 := fun q => by
  cases r with
  | lit k x =>
    have h2 := h.2.1
    have q := congrArg BitVec.toNat (show nw k = 10 from q)
    rw [nw_toNat (by omega), show (10 : W).toNat = 10 from rfl] at q; omega
  | _ => exact absurd q (by simp only [tagW]; decide)

theorem tagW_sort {nv nf : Nat} {r : VRec} (h : Rng nv nf nn r) (q : tagW r = 1) : ∃ l, r = .sort l := by
  cases r with
  | sort l => exact ⟨l, rfl⟩
  | lit k x =>
    have h1 := h.1
    have h2 := h.2.1
    have q := congrArg BitVec.toNat (show nw k = 1 from q)
    rw [nw_toNat (by omega), show (1 : W).toNat = 1 from rfl] at q; omega
  | _ => exact absurd q (by simp only [tagW]; decide)

set_option maxHeartbeats 2000000 in
/-- **`former_sort_walk`** is the model's `walk2`. -/
theorem walk_wp (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hio : io.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    (hId : IndRd L T nn IP) (hIn : InstAt L io IP) {N : Nat} (hWn : WnAt L T Sx nn N) {Wh : Nat × Nat → Nat → K Nat}
    (hWh : ∀ i v, Wh i v = whnf2 ops (Sx i.1) i.2 v) : WalkAt L T io Wh nn N := by
  intro ty b s I fs c ls hlt h hc hk hls hl
  have hN : s.clock ≤ N := Nat.le_of_lt hlt
  unfold Fd; rw [Nm.F_former_sort_walk hctx]
  show wp (Nm.l_former_sort_walk C (nw c) (nw ls)) _ _ _
  dsimp only [Nm.l_former_sort_walk, Nm.s_former_sort_walk]
  obtain ⟨w, p, w1, -, -, w2, hip, -⟩ := hId ty b s I fs c h hc hk
  refine wp_ev (a := w) (by exact w1) (wp_ev (a := nw p) (by exact w2) (wp_retS ?_))
  refine wp_callC (N := N) hN (fun _ => inst_eng hio hV hIn h.dec hls (hip ls hls)) ?_
  rintro _ s1 hc1 ⟨i, fs1, I1, ty1, ⟨rfl, rfl, z1, z2, a1, z3, rfl⟩, z5⟩
  have z5 : EStep L T nn ty b s.mem s.ffi I1 fs ty1 s1 I1 { fs with atoms := a1 } := z5
  refine wp_popS (wp_callC (N := N) hc1 (fun _ => fr_root_wp hV z5.pre.dec z1 z2) ?_)
  rintro _ s2 hc2 ⟨fe, fs2, I2, ty2, ⟨y1, rfl, y2⟩, y3⟩
  have y3 : EStep L T nn ty1 b s1.mem s1.ffi I1 { fs with atoms := a1 } ty2 s2 I2 fs2 := y3
  have st2 := z5.trans y3
  have ect2 : fs2.ct = fs.ct := st2.le.ct
  obtain ⟨w', p', v1, -, -, -, -, -, ⟨v2, v3, -⟩, -⟩ := hId ty2 b s2 I2 fs2 c st2.pre hc (by rw [ect2]; exact hk)
  rw [ect2] at v2 v3
  refine wp_ev (a := w') (by exact v1) (wp_ev (a := I2.N (fs.ct c).ty) (by exact v2) (wp_popS ?_))
  rw [Fd_eval hctx]
  refine wp_callC (N := N) hc2 (fun _ => eval_eng hops hV hE st2.pre.dec v3 y2) ?_
  rintro _ s3 hc3 ⟨t0, fs3, I3, ty3, ⟨⟨⟨K0, u1⟩, u2⟩, rfl⟩, u3⟩
  have u3 : EStep L T nn ty2 b s2.mem s2.ffi I2 fs2 ty3 s3 I3 fs3 := u3
  have st3 := st2.trans u3
  have ect3 : fs3.ct = fs.ct := st3.le.ct
  obtain ⟨w3, p3, k1, -, -, -, -, -, ⟨-, -, k2, k3, k4⟩, -⟩ := hId ty3 b s3 I3 fs3 c st3.pre hc (by rw [ect3]; exact hk)
  rw [ect3] at k2 k3 k4
  have start : ∀ r fs', Runs (fun i => formerSort2 ops i.1 (Wh i) ((fs.ct c).inp + (fs.ct c).nidx) t0) fs3 r fs' →
      Runs (fun i => walk2 ops io i.1 (Wh i) (fs.ct c) ls) fs r fs' := fun r fs' q => by
    refine (runs_lift (m := fun _ => instFrame io (fs.ct c).lps ls []) (K0 := 0) fun _ _ => ?_).bind (fs1 := fs2) (a := fe)
      (g := fun i fe => K.lift (NM.L2.eval ops false i.1 (fs.ct c).ty fe) >>= fun t => formerSort2 ops i.1 (Wh i) ((fs.ct c).inp + (fs.ct c).nidx) t)
      ((runs_lift u1).bind (g := fun i t => formerSort2 ops i.1 (Wh i) ((fs.ct c).inp + (fs.ct c).nidx) t) q)
    unfold instFrame
    rw [z3]; exact y1
  have esum : nw (fs.ct c).inp + nw (fs.ct c).nidx = nw ((fs.ct c).inp + (fs.ct c).nidx) := (BitVec.ofNat_add _ _).symm
  refine wp_ev (a := w3) (by exact k1) (wp_ev (a := nw (fs.ct c).inp) (by exact k2) (wp_ev (a := w3) (by exact k1) (wp_ev (a := nw (fs.ct c).nidx) (by exact k3) (wp_popS ?_))))
  rw [esum]
  generalize (fs.ct c).inp + (fs.ct c).nidx = n0 at k4 start
  clear k1 k2 k3 v1 v2 v3 w1 w2 esum
  -- the loop
  refine wp_seqI (fun vs s' => ∃ t ty4 I4 fs4, vs.getD 1 0 = I4.V t ∧ EStep L T nn ty b s.mem s.ffi I1 fs ty4 s' I4 fs4 ∧ s'.clock ≤ N ∧ VOK fs4 t ∧
      ∀ r fs', Runs (fun i => formerSort2 ops i.1 (Wh i) 0 t) fs4 r fs' → Runs (fun i => walk2 ops io i.1 (Wh i) (fs.ct c) ls) fs r fs')
    (wp_while (fun vs s' => ∃ n t ty4 I4 fs4, vs = [nw n, I4.V t, I2.F fe, nw i, nw c, nw ls] ∧ n < 2 ^ 32 ∧ EStep L T nn ty b s.mem s.ffi I1 fs ty4 s' I4 fs4 ∧
      s'.clock ≤ N ∧ VOK fs4 t ∧
      ∀ r fs', Runs (fun i => formerSort2 ops i.1 (Wh i) n t) fs4 r fs' → Runs (fun i => walk2 ops io i.1 (Wh i) (fs.ct c) ls) fs r fs') ?_
      ⟨n0, t0, ty3, I3, fs3, rfl, k4, st3, hc3, u2, start⟩) ?_
  · rintro _ s4 ⟨n, t, ty4, I4, fs4, rfl, hn, st4, hc4, ht, run⟩
    refine ⟨nw n, rfl, fun q => ?_, fun q => ?_⟩
    · obtain rfl : n = 0 := nw_inj hn (by decide) q
      exact ⟨t, ty4, I4, fs4, rfl, st4, hc4, ht, run⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by
      have : n ≠ 0 := fun e => q (by rw [e]; rfl)
      omega⟩
    have hc4' : s4.dec.clock ≤ N := Nat.le_trans (Nat.sub_le _ _) hc4
    show wp ((Fd C Nm.prog (nm [119, 104, 110, 102]) [I4.V t]).call _ _) _ _ _
    rw [Fd_whnf hctx]
    refine wp_callC (N := N) hc4' (fun hlt => hWn ty4 b s4.dec.dec I4 fs4 t hlt st4.pre.dec.dec ht) ?_
    rintro _ s5 hc5 ⟨w, fs5, I5, ty5, ⟨a1, a2, rfl⟩, a3⟩
    have a3 : EStep L T nn ty4 b s4.mem s4.ffi I4 fs4 ty5 s5 I5 fs5 := a3
    have a1 : Runs (fun i => Wh i t) fs4 w fs5 := a1.eq fun i => by rw [hWh]
    have hrw : fs5.vals[w]? = some (fs5.vals[w]'a2.2) := Array.getElem?_eq_getElem a2.2
    generalize fs5.vals[w]'a2.2 = rw' at hrw
    obtain ⟨t1, t2⟩ := a3.pre.vtag a2.1 hrw
    refine wp_ev (a := tagW rw') (by exact t1) (wp_popS (wp_seqI (fun vs s' => s5 = s' ∧ (∃ n f, rw' = .pi n f) ∧
      vs = [tagW rw', I5.V w, nw (n + 1), I4.V t, I2.F fe, nw i, nw c, nw ls]) ?_ ?_))
    · refine wp_ite (fun q9 => wp_ite (fun _ => wp_pure ?_) fun q => absurd (Decidable.byContradiction q) (tagW_ne10 t2)) fun q9 =>
        wp_pure ⟨rfl, tagW_pi t2 (Decidable.byContradiction q9), rfl⟩
      refine ⟨none, fs5, I5, ty5, ⟨run _ _ (runs_fs_none a1 (piKids_no hrw fun n f e => q9 (by rw [e]; rfl))), rfl⟩, st4.trans a3⟩
    rintro _ _ ⟨rfl, ⟨pn, pf, rfl⟩, rfl⟩
    obtain ⟨pd, pb, hP⟩ := a3.pre.piRd a2 hrw
    show wp ((Fd C Nm.prog (nm [112, 105, 95, 100, 111, 109]) [I5.V w]).call _ _) _ _ _
    refine wp_callC (N := N) hc5 (fun _ => pi_dom_wp hctx hops hV hE a3.pre.dec a2 hrw ⟨hP.kids, hP.tag, hP.wf, hP.wd, hP.dlt, hP.blt, hP.fr⟩) ?_
    rintro _ s6 hc6 ⟨d, fs6, I6, ty6, ⟨b1, b2, rfl⟩, b3⟩
    have b3 : EStep L T nn ty5 b s5.mem s5.ffi I5 fs5 ty6 s6 I6 fs6 := b3
    have hw6 : VOK fs6 w := ⟨a2.1, b3.le.vlt a2.2⟩
    have hr6 := b3.le.vals w _ hrw
    have hP6 := hP.step a2 hrw b3
    obtain ⟨d1, d2⟩ := b3.pre.vdep hw6
    have ed : vdOf fs6 w = vdOf fs5 w := by unfold vdOf; rw [NM.L2.absV_le' a3.pre.wf b3.le a2.2]
    rw [b3.ext.V w a2.2, ed] at d1
    rw [ed] at d2
    show wp (PM.ev (fun s => ld32 C s.mem (I5.V w <<< (5 : Nat) + 12)) _) _ _ _
    refine wp_ev (a := nw (vdOf fs5 w)) (by exact d1) (wp_popS ?_)
    refine wp_callC (N := N) hc6 (fun _ => fresh_wp b3.pre.dec hV d2 b2) ?_
    rintro _ s7 hc7 ⟨x, fs7, I7, ty7, ⟨c1, c2, rfl⟩, c3⟩
    have c3 : EStep L T nn ty6 b s6.mem s6.ffi I6 fs6 ty7 s7 I7 fs7 := c3
    have hP7 := hP6.step hw6 hr6 c3
    have eV : I7.V w = I5.V w := (c3.ext.V w hw6.2).trans (b3.ext.V w a2.2)
    refine wp_popS (wp_seqI (fun vs s' => ∃ cod ty8 I8 fs8, vs = [I7.V x, I6.V d, tagW (.pi pn pf), I5.V w, nw (n + 1), I8.V cod, I2.F fe, nw i, nw c, nw ls].drop 0 ∧
      s'.clock ≤ N ∧ EStep L T nn ty7 b s7.mem s7.ffi I7 fs7 ty8 s' I8 fs8 ∧ VOK fs8 cod ∧ Runs (fun i => piCod2 ops i.1 pb pf x) fs7 cod fs8) ?_ ?_)
    · show wp ((Fd C Nm.prog (nm [112, 105, 95, 99, 111, 100]) [I5.V w, I7.V x]).call _ _) _ _ _
      rw [← eV]
      refine wp_callC (N := N) hc7 (fun _ => pi_cod_wp hctx hops hV hE c3.pre.dec c2 ⟨hP7.kids, hP7.tag, hP7.wf, hP7.wd, hP7.dlt, hP7.blt, hP7.fr⟩) ?_
      rintro _ s8 hc8 ⟨cod, fs8, I8, ty8, ⟨e1, e2, rfl⟩, e3⟩
      exact wp_pure ⟨cod, ty8, I8, fs8, rfl, hc8, e3, e2, e1⟩
    rintro _ s8 ⟨cod, ty8, I8, fs8, rfl, hc8, e3, e2, e1⟩
    refine wp_pure ⟨n, cod, ty8, I8, fs8, ?_, by omega, (((st4.trans a3).trans b3).trans c3).trans e3, hc8, e2,
      fun r fs' q => run r fs' (runs_fs_succ a1 hP.kids b1 c1 e1 q)⟩
    have : nw (n + 1) - 1 = nw n := by
      apply BitVec.eq_of_toNat_eq
      simp only [nw, BitVec.toNat_sub, BitVec.toNat_ofNat, show (1 : W).toNat = 1 from rfl]; omega
    show [nw (n + 1) - 1, _, _, _, _, _] = _
    rw [this]
  -- the end
  rintro vs s4 ⟨t, ty4, I4, fs4, et, st4, hc4, ht, run⟩
  rw [et, Fd_whnf hctx]
  refine wp_callC (N := N) hc4 (fun hlt => hWn ty4 b s4.dec I4 fs4 t hlt st4.pre.dec ht) ?_
  rintro _ s5 hc5 ⟨w, fs5, I5, ty5, ⟨a1, a2, rfl⟩, a3⟩
  have a3 : EStep L T nn ty4 b s4.mem s4.ffi I4 fs4 ty5 s5 I5 fs5 := a3
  have a1 : Runs (fun i => Wh i t) fs4 w fs5 := a1.eq fun i => by rw [hWh]
  have hrw : fs5.vals[w]? = some (fs5.vals[w]'a2.2) := Array.getElem?_eq_getElem a2.2
  generalize fs5.vals[w]'a2.2 = rw' at hrw
  obtain ⟨t1, t2⟩ := a3.pre.vtag a2.1 hrw
  have done := run _ _ (runs_fs_zero (ops := ops) a1)
  unfold sortRow at done
  rw [NM.L2.rowD_of hrw] at done
  refine wp_ev (a := tagW rw') (by exact t1) (wp_ite (fun q => ?_) fun q => wp_pure ⟨none, fs5, I5, ty5, ⟨?_, rfl⟩, st4.trans a3⟩)
  · obtain ⟨l, rfl⟩ := tagW_sort t2 q
    obtain ⟨r1, -, -⟩ := a3.pre.vrow a2.1 hrw rfl
    refine wp_ev (a := nw l) (by exact r1) (wp_pure ⟨some l, fs5, I5, ty5, ⟨done, ?_, a3.pre.wf.rows w _ hrw, t2⟩, st4.trans a3⟩)
    exact (BitVec.ofNat_add _ _).symm
  · cases rw' with
    | sort l => exact absurd rfl q
    | _ => exact done
end
section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {Sx : Nat → NM.L2.Steps} {Sb : Nat → NM.L2.Sub} {O : Nat × Nat → NM.L2.Orc6} {cmp : NM.L2.LvlCmp}
  {Pm : Nat × Nat → Nat → Nat → K Nat} {Ce : Nat × Nat → NM.L2.RuleEnt → Nat → Nat → Nat → Nat → Nat → List Nat → List Nat → K Bool}

/-- **The recursion with `iota_case3`**: what is left are the literals, `prepare_major` and `iota_certs`. -/
theorem whnf_knot5 {M : Nat} (hcmp : cmp.OK) (hX1 : ∀ s, X (nm [69, 114, 114]) 1 s) (hV : EnvN (lvlSvc hctx hD hX slot S))
    (hSx : ∀ k, (Sx k).core = NM.L2.core2 (lvlOps slot) (Sb k) k) (hSp : ∀ k, (Sx k).proj = NM.L2.proj2 (Sb k))
    (hSu : ∀ k, (Sx k).unf = NM.L2.unf2) (hSd : ∀ k, (Sx k).delta = NM.L2.delta2 (lvlOps slot) (lvlInst slot) k)
    (hSb : ∀ i : Nat × Nat, (Sb i.1).iota (NM.L2.whnfCore2 (lvlOps slot) (Sx i.1) i.2 true) (whnf2 (lvlOps slot) (Sx i.1) i.2) =
      NM.L2.iota2 (lvlOps slot) (lvlInst slot) i.1 (O i) (Pm i) (Ce i))
    (hO : ∀ isk c ls fs r fs', Runs (fun i => NM.L2.case3_2 (lvlOps slot) (lvlInst slot) cmp i.1 (whnf2 (lvlOps slot) (Sx i.1) i.2) isk c ls) fs r fs' →
      Runs (fun i => (O i).case3 isk c ls) fs r fs')
    (hT : CtIn hctx hD hX slot S Lp Rl T nn) (hLit : ProjLitAt (lvlSvc hctx hD hX slot S) T Sb nn)
    (hI : ∀ N, N < M → WhAt (lvlSvc hctx hD hX slot S) T Sx nn N → WnAt (lvlSvc hctx hD hX slot S) T Sx nn N →
      PrepAt (lvlSvc hctx hD hX slot S) T Pm nn N ∧ CertsAt (lvlSvc hctx hD hX slot S) T Ce nn N)
    (hLi : ∀ N, N < M → WhAt (lvlSvc hctx hD hX slot S) T Sx nn N → WnAt (lvlSvc hctx hD hX slot S) T Sx nn N → LitAt (lvlSvc hctx hD hX slot S) T Sx nn N)
    (hMw : ∀ N, N < M → WhAt (lvlSvc hctx hD hX slot S) T Sx nn N → WfAt (lvlSvc hctx hD hX slot S) T Sx nn N → WgAt (lvlSvc hctx hD hX slot S) T Sx nn N → MwAt (lvlSvc hctx hD hX slot S) T Sx nn N) :
    ∀ N, N ≤ M → WhAt (lvlSvc hctx hD hX slot S) T Sx nn N ∧ WfAt (lvlSvc hctx hD hX slot S) T Sx nn N ∧
      WgAt (lvlSvc hctx hD hX slot S) T Sx nn N :=
  whnf_knot4 hX1 hV hSx hSp hSu hSd hSb hT hLit (fun N hN h1 h2 => ⟨(hI N hN h1 h2).1,
    case3At_lvl hcmp hX1 hV hT (Wh := fun i => whnf2 (lvlOps slot) (Sx i.1) i.2) hO
      (walk_wp hctx (lvlOps_ok slot) (lvlInst_ok slot) hV (fun _ _ _ N => eval_lvl hctx hD hX slot S N) hT.ind (instAt_lvl hctx hD hX hX1 slot S _) h2 fun _ _ => rfl),
    (hI N hN h1 h2).2⟩) hLi hMw
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.walk_wp
#print axioms ConPanqueque.Lift.Stores.whnf_knot5
