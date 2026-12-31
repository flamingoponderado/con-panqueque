import ConPanqueque.Lift.Trial.CvApp
import ConPanqueque.Lift.Trial.ProjGuard

/-!
# Trial: `unit_like`

**`is_prop_type_full_wp`**: `is_prop_type_full` is the model's `propType2`.  **`unit_like_wp`**: `unit_like` is the model's `unitLike2`, by induction on the fuel it is given: the tests of the head, the constructor's type at the arguments, and the fields.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ slot4_shift ne_of_toNat relName lo32_small optW)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps InstOps State FRec NRec K VOK VRec T2 Pend2 nodeRow rowD vdOf whnf2 piKids piCod2 domM fresh2 headArgs2 LvlCmp tyQ dropP2 sortZero propType2 unitFields2 peelN unitHead unitLike2
  neut2 unitRule2 atomM frBuild setT unitMemo2)

variable {σ : Type}

/-- **`lv_eq(l, 0)`** is the test for zero. -/
def LvZAt {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (cmp : LvlCmp) (nn : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (l : Nat), EPre L T nn ty b s I fs → l < fs.atoms.nl →
    wp (Fd C Nm.prog (nm [108, 118, 95, 101, 113]) [nw l, 0]) (fun r s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun q fs' _ => fs' = fs ∧ q = cmp.zero fs.atoms l ∧ r = bw q) s') X s

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}

/-- **The test for zero** meets its contract. -/
theorem lvZAt_of (hV : EnvN (lvlSvc hctx hD hX slot S)) (hL : LeqIn C T) {cmp : LvlCmp} (hcmp : cmp.OK) :
    LvZAt (lvlSvc hctx hD hX slot S) T cmp nn := fun ty b s I fs l h hl => by
  have hr := h.rep.1
  rw [Nf.Fd_lv_eq hctx]
  refine (Nf.lv_eq_wp hctx hD hX (y := 0) hr.lv (hL.get h.tab) hl hr.lv.pos (by obtain ⟨_, hq, -⟩ := h.far; exact hq.evm.hint)).imp ?_ fun _ _ _ q => q
  rintro r s' ⟨h1, h2⟩
  exact ⟨_, fs, I, ty, ⟨rfl, rfl, by rw [hcmp.zero _ _ hl, ← hr.lv.zero]; exact h2⟩, h.leq hV hL h1⟩
end

/-! ### The model's runs -/

section
variable {cmp : LvlCmp} {Wh : Nat × Nat → Nat → K Nat} {InP : Nat × Nat → Nat → K (T2 × Pend2)} {fs fs1 fs2 fs' : State} {t w : Nat}

theorem runs_prop_lam {n f : Nat} (h1 : Runs (fun k => dropP2 (InP k) t) fs (.lamTy n f) fs1) (hn : ∃ d b, nodeRow fs1 n = some (.lam d b)) :
    Runs (fun k => propType2 cmp (Wh k) (InP k) t) fs false fs1 := by
  obtain ⟨d, b, hn⟩ := hn
  unfold propType2
  refine h1.bind (runs_rd (g := fun s => tyQ s (.lamTy n f)) ?_)
  have e : tyQ fs1 (.lamTy n f) = .lam d b f := by simp only [tyQ, hn]
  rw [e]; exact Runs.pure _ _

theorem runs_prop_val {S1 : Nat} (h1 : Runs (fun k => dropP2 (InP k) t) fs (.val S1) fs1) (h2 : Runs (fun k => Wh k S1) fs1 w fs2) :
    Runs (fun k => propType2 cmp (Wh k) (InP k) t) fs (sortZero cmp fs2 w) fs2 := by
  unfold propType2
  refine h1.bind (runs_rd (g := fun s => tyQ s (.val S1)) ?_)
  exact h2.bind (runs_rd (g := fun s => sortZero cmp s w) (Runs.pure _ _))
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State} {N : Nat} {c : Lsp} {Sx : Nat → NM.L2.Steps} {Wh : Nat × Nat → Nat → K Nat}
  {InP : Nat × Nat → Nat → K (T2 × Pend2)} {cmp : LvlCmp}

set_option maxHeartbeats 1000000 in
/-- **`is_prop_sort`**: the weak head normal form is a sort at a level equivalent to zero. -/
theorem is_prop_sort_wp (hZ : LvZAt (lvlSvc hctx hD hX slot S) T cmp nn) (hWn : WnAt (lvlSvc hctx hD hX slot S) T Sx nn N) (hWh : ∀ i v, Wh i v = whnf2 (lvlOps slot) (Sx i.1) i.2 v)
    (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    wp (Fd C Nm.prog (nm [105, 115, 95, 112, 114, 111, 112, 95, 115, 111, 114, 116]) [I.V v]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs
      (fun r fs' _ => (∃ w, Runs (fun k => Wh k v) fs w fs' ∧ r = sortZero cmp fs' w) ∧ x = bw r) s') X s := by
  unfold Fd; rw [Nm.F_is_prop_sort hctx]
  show wp (Nm.l_is_prop_sort C _) _ _ _
  dsimp only [Nm.l_is_prop_sort, Nm.s_is_prop_sort]
  rw [Fd_whnf hctx]
  refine wp_retS (wp_callC (N := N) hN (fun hc => hWn _ _ _ _ _ v hc h.dec hv) ?_)
  rintro _ s1 c1 ⟨w, fs1, I1, ty1, ⟨a1, a2, rfl⟩, st1⟩
  have st1 : EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 := st1
  have a1 : Runs (fun k => Wh k v) fs w fs1 := a1.eq fun k => by rw [hWh]
  obtain ⟨r, hr⟩ := NM.L2.get_of_lt a2.2
  obtain ⟨g1, g2⟩ := st1.pre.vtag a2.1 hr
  have hk1 : tagW r = 1 → ∃ l, r = .sort l := fun q => by
    cases r with
    | sort l => exact ⟨l, rfl⟩
    | lit k x =>
      have ht : (nw k).toNat = k := nw_toNat (by have := g2.2.1; omega)
      have q : (nw k).toNat = 1 := congrArg BitVec.toNat (show nw k = 1 from q)
      have := g2.1; omega
    | _ => exact absurd q (by simp only [tagW]; decide)
  refine wp_ev (a := tagW r) (by exact g1) (wp_ite (fun q => wp_pure ?_) fun q => ?_)
  · refine ⟨false, fs1, I1, ty1, ⟨⟨w, a1, ?_⟩, rfl⟩, st1⟩
    unfold sortZero; rw [NM.L2.rowD_of hr]
    cases r <;> first | rfl | exact absurd rfl q
  · obtain ⟨l, rfl⟩ := hk1 (Decidable.not_not.mp q)
    have hl : l < fs1.atoms.nl := st1.pre.wf.rows _ _ hr
    refine wp_ev (a := nw l) (by exact (st1.pre.vrow a2.1 hr rfl).1) (wp_popS (wp_callC (N := N) c1 (fun _ => hZ _ _ _ _ _ l st1.pre.dec hl) ?_))
    rintro _ s2 c2 ⟨q, fs2, I2, ty2, ⟨rfl, rfl, rfl⟩, st2⟩
    refine wp_pure ⟨_, fs2, I2, ty2, ⟨⟨w, a1, ?_⟩, rfl⟩, st1.trans st2⟩
    unfold sortZero; rw [NM.L2.rowD_of hr]

set_option maxHeartbeats 1000000 in
/-- **`is_prop_type_full`** is the model's `propType2`. -/
theorem is_prop_type_full_wp (hG : ∀ {g m φ I fs}, T.J g m φ I fs → ld64 C m 68719477808 = some 0) (hIn : InVAt (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) T InP nn N)
    (hZ : LvZAt (lvlSvc hctx hD hX slot S) (T.withLsp c) cmp nn) (hWn : WnAt (lvlSvc hctx hD hX slot S) (T.withLsp c) Sx nn N) (hWh : ∀ i v, Wh i v = whnf2 (lvlOps slot) (Sx i.1) i.2 v)
    (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    wp (Fd C Nm.prog (nm [105, 115, 95, 112, 114, 111, 112, 95, 116, 121, 112, 101, 95, 102, 117, 108, 108]) [I.V v]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs
      (fun r fs' _ => Runs (fun k => propType2 cmp (Wh k) (InP k) v) fs r fs' ∧ x = bw r) s') X s := by
  unfold Fd; rw [Nm.F_is_prop_type_full hctx]
  show wp (Nm.l_is_prop_type_full C _) _ _ _
  dsimp only [Nm.l_is_prop_type_full, Nm.s_is_prop_type_full]
  refine wp_retS (wp_callC (N := N) hN (fun _ => infer_full_wp (s := s.dec) hG hIn (Nat.le_trans (Nat.sub_le _ _) hN) h.dec hv) ?_)
  rintro _ s1 c1 ⟨Ta, fs1, I1, ty1, ⟨a1, a2, rfl⟩, st1⟩
  have st1 : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 := st1
  cases Ta with
  | lamTy n f =>
    obtain ⟨t1, d1, b1, hn1⟩ := a2
    exact wp_ev (a := 10) (by exact (st1.pre.lmRd t1 hn1).tag) (wp_ite (fun _ => wp_pure ⟨false, fs1, I1, ty1, ⟨runs_prop_lam a1 ⟨d1, b1, hn1⟩, rfl⟩, st1⟩) fun q => absurd rfl q)
  | val t =>
    have ht : VOK fs1 t := a2
    obtain ⟨tg, g1, g2⟩ := st1.pre.tagLt ht
    refine wp_ev (a := tg) (by exact g1) (wp_ite (fun q => absurd q g2) fun _ => ?_)
    refine wp_popS (wp_callC (N := N) c1 (fun _ => is_prop_sort_wp (s := s1.dec) hZ hWn hWh (Nat.le_trans (Nat.sub_le _ _) c1) st1.pre.dec ht) ?_)
    rintro _ s2 c2 ⟨r, fs2, I2, ty2, ⟨⟨w, a3, rfl⟩, rfl⟩, st2⟩
    exact wp_pure ⟨_, fs2, I2, ty2, ⟨runs_prop_val a1 a3, rfl⟩, st1.trans st2⟩
end

/-! ### The model's `unit_like` -/

section
variable {io : InstOps} {ops : AtomOps} {cmp : LvlCmp} {Wh : Nat × Nat → Nat → K Nat} {InP : Nat × Nat → Nat → K (T2 × Pend2)} {U : Nat × Nat → Nat → K Bool}
  {fs fs1 fs2 fs3 fs4 fs' : State} {t w d pb pf x cod n f : Nat} {r : Bool}

/-- After the test for a proposition. -/
def ulR (io : InstOps) (ops : AtomOps) (cmp : LvlCmp) (Wh : Nat × Nat → Nat → K Nat) (InP : Nat × Nat → Nat → K (T2 × Pend2)) (f dom : Nat) (k : Nat × Nat) : Bool → K Bool
  | true => pure true
  | false => unitLike2 io ops cmp k.1 (Wh k) (InP k) f dom

/-- The test of a field's type. -/
def ulT (io : InstOps) (ops : AtomOps) (cmp : LvlCmp) (Wh : Nat × Nat → Nat → K Nat) (InP : Nat × Nat → Nat → K (T2 × Pend2)) (f : Nat) (k : Nat × Nat) (dom : Nat) : K Bool :=
  propType2 cmp (Wh k) (InP k) dom >>= ulR io ops cmp Wh InP f dom k

theorem runs_ulT_p {dom : Nat} (h : Runs (fun k => propType2 cmp (Wh k) (InP k) dom) fs true fs1) : Runs (fun k => ulT io ops cmp Wh InP f k dom) fs true fs1 :=
  h.bind (g := fun k => ulR io ops cmp Wh InP f dom k) (Runs.pure _ _)
theorem runs_ulT_u {dom : Nat} (h : Runs (fun k => propType2 cmp (Wh k) (InP k) dom) fs false fs1) (h' : Runs (fun k => unitLike2 io ops cmp k.1 (Wh k) (InP k) f dom) fs1 r fs') :
    Runs (fun k => ulT io ops cmp Wh InP f k dom) fs r fs' := h.bind (g := fun k => ulR io ops cmp Wh InP f dom k) h'

/-- The rest of a round, after the test. -/
def ufR (ops : AtomOps) (U : Nat × Nat → Nat → K Bool) (n vd dom pb pf : Nat) (k : Nat × Nat) : Bool → K Bool
  | true => K.lift (fresh2 vd dom) >>= fun x => piCod2 ops k.1 pb pf x >>= fun cod => unitFields2 ops k.1 (U k) n cod
  | false => pure false

theorem runs_uf (hk : piKids fs t = some (d, pb, pf)) (h : Runs (fun k => K.lift (domM ops k.1 (.val t) d pf) >>= fun dom => U k dom >>= ufR ops U n (vdOf fs t) dom pb pf k) fs r fs') :
    Runs (fun k => unitFields2 ops k.1 (U k) (n + 1) t) fs r fs' := by
  simp only [unitFields2]
  refine runs_rd (g := fun s => (piKids s t, vdOf s t)) ?_
  simp only [hk]
  exact h.eq fun k => congrArg (fun z => (K.lift (domM ops k.1 (.val t) d pf) >>= z) fs) (funext fun dom => congrArg (fun z => U k dom >>= z) (funext fun r => by cases r <;> rfl))

theorem runs_uf_zero : Runs (fun k => unitFields2 ops k.1 (U k) 0 t) fs true fs := (Runs.pure _ _).eq fun _ => by rw [unitFields2]
theorem runs_uf_none (hk : piKids fs t = none) : Runs (fun k => unitFields2 ops k.1 (U k) (n + 1) t) fs false fs := by
  simp only [unitFields2]
  refine runs_rd (g := fun s => (piKids s t, vdOf s t)) ?_
  simp only [hk]; exact Runs.pure _ _
theorem runs_uf_f {dom : Nat} (hk : piKids fs t = some (d, pb, pf)) (h1 : Runs (fun k => K.lift (domM ops k.1 (.val t) d pf)) fs dom fs1) (h2 : Runs (fun k => U k dom) fs1 false fs2) :
    Runs (fun k => unitFields2 ops k.1 (U k) (n + 1) t) fs false fs2 :=
  runs_uf hk (h1.bind (g := fun k dom => U k dom >>= ufR ops U n (vdOf fs t) dom pb pf k) (h2.bind (g := fun k => ufR ops U n (vdOf fs t) dom pb pf k) (Runs.pure _ _)))
theorem runs_uf_t {dom : Nat} (hk : piKids fs t = some (d, pb, pf)) (h1 : Runs (fun k => K.lift (domM ops k.1 (.val t) d pf)) fs dom fs1) (h2 : Runs (fun k => U k dom) fs1 true fs2)
    (h3 : fresh2 (vdOf fs t) dom fs2 = .ok (x, fs3)) (h4 : Runs (fun k => piCod2 ops k.1 pb pf x) fs3 cod fs4) (h5 : Runs (fun k => unitFields2 ops k.1 (U k) n cod) fs4 r fs') :
    Runs (fun k => unitFields2 ops k.1 (U k) (n + 1) t) fs r fs' :=
  runs_uf hk (h1.bind (g := fun k dom => U k dom >>= ufR ops U n (vdOf fs t) dom pb pf k) (h2.bind (g := fun k => ufR ops U n (vdOf fs t) dom pb pf k)
    (runs_lf (G := fun k x => piCod2 ops k.1 pb pf x >>= fun cod => unitFields2 ops k.1 (U k) n cod) h3 (h4.bind h5))))

theorem runs_ul_pi {dom : Nat} (h0 : Runs (fun k => Wh k t) fs w fs1) (hk : piKids fs1 w = some (d, pb, pf)) (h1 : Runs (fun k => K.lift (domM ops k.1 (.val w) d pf)) fs1 dom fs2)
    (h3 : fresh2 (vdOf fs1 w) dom fs2 = .ok (x, fs3)) (h4 : Runs (fun k => piCod2 ops k.1 pb pf x) fs3 cod fs4) (h5 : Runs (fun k => unitLike2 io ops cmp k.1 (Wh k) (InP k) f cod) fs4 r fs') :
    Runs (fun k => unitLike2 io ops cmp k.1 (Wh k) (InP k) (f + 1) t) fs r fs' := by
  simp only [unitLike2]
  refine h0.bind (runs_rd (g := fun s => (piKids s w, vdOf s w)) ?_)
  simp only [hk]
  exact h1.bind (runs_lf h3 (h4.bind h5))

theorem runs_ul_no (h0 : Runs (fun k => Wh k t) fs w fs1) (hk : piKids fs1 w = none) (hh : unitHead fs1 w = none) :
    Runs (fun k => unitLike2 io ops cmp k.1 (Wh k) (InP k) (f + 1) t) fs false fs1 := by
  simp only [unitLike2]
  refine h0.bind (runs_rd (g := fun s => (piKids s w, vdOf s w)) ?_)
  simp only [hk]
  refine runs_rd (g := fun s => unitHead s w) ?_
  simp only [hh]; exact Runs.pure _ _

theorem ulT_eq (k : Nat × Nat) : (fun dom => propType2 cmp (Wh k) (InP k) dom >>= fun r => match r with
    | true => pure true
    | false => unitLike2 io ops cmp k.1 (Wh k) (InP k) f dom) = ulT io ops cmp Wh InP f k := by
  funext dom
  exact congrArg (fun z => propType2 cmp (Wh k) (InP k) dom >>= z) (funext fun r => by cases r <;> rfl)

theorem runs_ul {body ls nf inst fe tele : Nat} {lps : List ConLeche.Name} {as : List Nat} {a1 : NM.L2.Atoms} (h0 : Runs (fun k => Wh k t) fs w fs1) (hk : piKids fs1 w = none)
    (hh : unitHead fs1 w = some (body, lps, ls, nf, as)) (h1 : io.instMk fs1.atoms lps ls = .ok (inst, a1)) (h2 : frBuild body inst as { fs1 with atoms := a1 } = .ok (fe, fs2))
    (h3 : Evals ops false body fe fs2 tele fs3) (h4 : Runs (fun k => unitFields2 ops k.1 (ulT io ops cmp Wh InP f k) nf tele) fs3 r fs')
    (hg : (w, 0) ∉ fs1.c.t.guard) :
    Runs (fun k => unitLike2 io ops cmp k.1 (Wh k) (InP k) (f + 1) t) fs r (if r = true then setT (addGu w 0) fs' else fs') := by
  simp only [unitLike2]
  refine h0.bind (runs_rd (g := fun s => (piKids s w, vdOf s w)) ?_)
  simp only [hk]
  refine runs_rd (g := fun s => unitHead s w) ?_
  simp only [hh]
  have e1 : atomM (fun a => io.instMk a lps ls) fs1 = .ok (inst, { fs1 with atoms := a1 }) := by unfold atomM; dsimp only; rw [h1]
  unfold unitMemo2
  refine runs_once_miss hg (runs_lf e1 (runs_lf h2 (runs_ev h3 (h4.eq fun k => ?_))))
  exact congrArg (fun z => unitFields2 ops k.1 z nf tele fs3) (ulT_eq k)

/-- The type is known to be unit-like. -/
theorem runs_ul_hit {body ls nf : Nat} {lps : List ConLeche.Name} {as : List Nat} (h0 : Runs (fun k => Wh k t) fs w fs1) (hk : piKids fs1 w = none)
    (hh : unitHead fs1 w = some (body, lps, ls, nf, as)) (hg : (w, 0) ∈ fs1.c.t.guard) : Runs (fun k => unitLike2 io ops cmp k.1 (Wh k) (InP k) (f + 1) t) fs true fs1 := by
  simp only [unitLike2]
  refine h0.bind (runs_rd (g := fun s => (piKids s w, vdOf s w)) ?_)
  simp only [hk]
  refine runs_rd (g := fun s => unitHead s w) ?_
  simp only [hh]
  unfold unitMemo2
  exact runs_once_hit hg
end

/-! ### The text -/

/-- One step under a leading `∀`. -/
noncomputable def ulPeel (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld8 C s.mem (x.getD 1 0 <<< (4 : Nat) + 12)) fun v => if v ≠ 6 then PM.pure (SR.retv 0) else
    PM.ev (fun s => ld32 C s.mem (x.getD 1 0 <<< (4 : Nat) + 4)) fun v => PM.pure (SR.norm ((x.set 1 v).set 0 (x.getD 0 0 + 1)))

/-- One field. -/
noncomputable def ulField (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld8 C s.mem (x.getD 0 0 <<< (5 : Nat) + 20)) fun v => if v ≠ 9 then PM.pure (SR.retv 0) else
    (Fd C Nm.prog (nm [112, 105, 95, 100, 111, 109]) [x.getD 0 0]).call (fun w => PM.popS List.tail
      ((Fd C Nm.prog (nm [105, 115, 95, 112, 114, 111, 112, 95, 116, 121, 112, 101, 95, 102, 117, 108, 108]) [w]).call (fun w_3 => PM.popS List.tail
        ((if w_3 = 0 then (Fd C Nm.prog (nm [117, 110, 105, 116, 95, 108, 105, 107, 101]) [w, x.getD 15 0 - 1]).call (fun w_4 => PM.pure (SR.norm (w_4 :: w :: x))) PM.throw
            else PM.pure (SR.norm (w_3 :: w :: x))).seqS fun x =>
          if x.getD 0 0 = 0 then PM.pure (SR.retv 0) else
            PM.ev (fun s => ld32 C s.mem (x.getD 2 0 <<< (5 : Nat) + 12)) fun y => (Nm.l_fresh C y (x.getD 1 0)).call (fun w => PM.popS List.tail
              (((Fd C Nm.prog (nm [112, 105, 95, 99, 111, 100]) [x.getD 2 0, w]).call (fun w_4 => PM.pure (SR.norm (w :: x.set 2 w_4))) PM.throw).seqS fun x =>
                PM.pure (SR.norm (x.set 7 (x.getD 7 0 + 1))))) PM.throw)) PM.throw)) PM.throw

/-- After the constructor's type is peeled. -/
noncomputable def ulEnd (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld64 C s.mem 68719477760) fun v => if 148176367616 < v + x.getD 3 0 <<< (2 : Nat) then PM.throw (nm [69, 114, 114]) 11 else
    PM.upd (fun m => st64 C m 68719477760 (v + ((x.getD 3 0 + 2) <<< (2 : Nat) &&& 4294967288) + 8))
      (PM.ev (fun s => ld32 C s.mem (x.getD 9 0 <<< (5 : Nat))) fun v_17 => PM.popS List.tail
        ((PM.popS (fun vs => vs.tail.tail) (PM.while (fun x1 _ => some (if x1.getD 1 0 < x1.getD 6 0 then 1 else 0))
            (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 0 0 + x.getD 1 0 <<< (2 : Nat))) fun v =>
              PM.upd (fun m => st32 C m (x.getD 2 0 + x.getD 1 0 <<< (2 : Nat)) v) (PM.pure (SR.norm (x.set 1 (x.getD 1 0 + 1)))))
            (v_17 <<< (2 : Nat) :: 0 :: v :: x))).seqS fun x =>
          PM.ev (fun s => ld32 C s.mem (98784247808 + x.getD 5 0 <<< (2 : Nat))) fun y => PM.ev (fun s => ld32 C s.mem (94489280512 + y <<< (7 : Nat) + 12)) fun y =>
          PM.ev (fun s => ld32 C s.mem (x.getD 8 0 <<< (5 : Nat) + 4)) fun y_1 => (Nm.l_inst_mk C y y_1).call (fun w => PM.popS List.tail
            ((Nm.l_fr_build C w (x.getD 0 0) (x.getD 4 0) (x.getD 2 0)).call (fun w_1 => PM.upd (fun m => st64 C m 68719477760 (x.getD 0 0)) (PM.popS List.tail
              ((Fd C Nm.prog (nm [101, 118, 97, 108]) [x.getD 2 0, w_1]).call (fun w_2 => PM.popS List.tail
                ((PM.while (fun x1 _ => some (if x1.getD 4 0 < x1.getD 6 0 then 1 else 0)) (ulField C) (w_2 :: w_1 :: w :: x.set 1 0)).seqS fun x =>
                  ((Nm.l_tab_put C 68719481600 (x.getD 13 0 <<< (32 : Nat)) 1).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun _ => PM.pure (SR.retv 1))) PM.throw))) PM.throw)) PM.throw))

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A} {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}

/-- **The body under `np` leading `∀`.** -/
theorem ulPeel_wp (h : EPre L T nn ty b s I fs) {t n : Nat} (ht : t < nn) (hn : n < 2 ^ 32) {z : W} {R : List W} {Q : SR → St σ → Prop}
    (hQ : ∀ s' t', s'.mem = s.mem → s'.ffi = s.ffi → s'.clock ≤ s.clock → peelN fs n t = some t' → t' < nn → Q (.norm (nw n :: I.N t' :: z :: nw n :: R)) s')
    (hQ0 : ∀ s', s'.mem = s.mem → s'.ffi = s.ffi → s'.clock ≤ s.clock → peelN fs n t = none → Q (.retv 0) s') :
    wp (PM.while (fun x1 _ => some (if x1.getD 0 0 < x1.getD 3 0 then 1 else 0)) (ulPeel C) (0 :: I.N t :: z :: nw n :: R)) Q X s := by
  refine wp_while (fun vs s' => ∃ j k t1, vs = nw j :: I.N t1 :: z :: nw n :: R ∧ j + k = n ∧ t1 < nn ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ s'.clock ≤ s.clock ∧
    peelN fs k t1 = peelN fs n t) ?_ ⟨0, n, t, rfl, Nat.zero_add _, ht, rfl, rfl, Nat.le_refl _, rfl⟩
  rintro _ s1 ⟨j, k, t1, rfl, hk, hlt, m1, f1, c1, e⟩
  have hc : (nw j < nw n) ↔ j < n := by rw [BitVec.lt_def, nw_toNat (by omega), nw_toNat (by omega)]
  refine ⟨if nw j < nw n then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
  · have : ¬ j < n := fun q' => by rw [ite_eq_left (hc.mpr q')] at q; exact absurd q (by decide)
    obtain rfl : k = 0 := by omega
    obtain rfl : j = n := by omega
    exact hQ s1 t1 m1 f1 c1 e.symm hlt
  have hjn : j < n := Decidable.byContradiction fun q' => q (ite_eq_right fun e => q' (hc.mp e))
  obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  obtain ⟨r, tg, hr, hw, u1, -, -, u4⟩ := h.ntag hlt
  rw [← m1] at u1 hw
  refine wp_ev (a := tg) (by exact u1) (wp_ite (fun q => wp_pure ?_) fun q => ?_)
  · refine hQ0 _ m1 f1 (Nat.le_trans (Nat.sub_le _ _) c1) ?_
    rw [← e, peelN, hr]
    cases r <;> first | rfl | exact absurd (u4.mpr ⟨_, _, rfl⟩) q
  · obtain ⟨a, b', rfl⟩ := u4.mp (Decidable.not_not.mp q)
    have hb' : b' < nn := by
      obtain ⟨en, -, hr', -, hkid, -⟩ := h.node hlt
      have er : en.row = .pi a b' := Option.some.inj (hr'.symm.trans hr)
      exact Nat.lt_trans (hkid b' (by rw [er]; simp [NM.L2.NRec.kids])) hlt
    refine wp_ev (a := I.N b') (by exact hw.2.2.1) (wp_pure ⟨j + 1, k, b', ?_, by omega, hb', m1, f1, Nat.le_trans (Nat.sub_le _ _) c1, ?_⟩)
    · rw [show nw (j + 1) = nw j + 1 from BitVec.ofNat_add _ _]; rfl
    · rw [← e, peelN.eq_2, hr]
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State} {N : Nat} {c : Lsp} {Sx : Nat → NM.L2.Steps} {Wh : Nat × Nat → Nat → K Nat}
  {InP : Nat × Nat → Nat → K (T2 × Pend2)} {cmp : LvlCmp} {Lp : Nat → Nat} {Rl : Nat → W}

/-- **What `unit_like` calls**, and the tables it uses. -/
structure UlCtx (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (S : SPar) (T : RestSvc σ (lvlSvc hctx hD hX slot S).A) (c : Lsp) (nn : Nat)
    (Sx : Nat → NM.L2.Steps) (Wh : Nat × Nat → Nat → K Nat) (InP : Nat × Nat → Nat → K (T2 × Pend2)) (cmp : LvlCmp) (Lp : Nat → Nat) (Rl : Nat → W) (N : Nat) : Prop where
  err1 : ∀ s, X (nm [69, 114, 114]) 1 s
  env : EnvN (lvlSvc hctx hD hX slot S)
  ev : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt (lvlSvc hctx hD hX slot S) cells nn ty wr N (lEval C wr)
  tab : CtIn hctx hD hX slot S Lp Rl (T.withLsp c) nn
  cheap : ∀ {g m φ I fs}, T.J g m φ I fs → ld64 C m 68719477808 = some 0
  inv : InVAt (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) T InP nn N
  zero : LvZAt (lvlSvc hctx hD hX slot S) (T.withLsp c) cmp nn
  wn : WnAt (lvlSvc hctx hD hX slot S) (T.withLsp c) Sx nn N
  wh : ∀ i v, Wh i v = whnf2 (lvlOps slot) (Sx i.1) i.2 v
  /-- the types known to be unit-like: the entries 0 of the table of the guards -/
  gug : ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (w : Nat), EPre (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s I fs → VOK fs w →
    wp (Nm.l_tab_get C 68719481600 (I.V w <<< (32 : Nat))) (fun x s' => (x = 0 ↔ (w, 0) ∉ fs.c.t.guard) ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) X s
  gup : ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (w : Nat), EPre (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s I fs → VOK fs w →
    wp (Nm.l_tab_put C 68719481600 (I.V w <<< (32 : Nat)) 1) (fun _ s' => EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty s' I (setT (addGu w 0) fs)) X s

theorem guKey_zero (I : IdMap) (w : Nat) : I.V w <<< (32 : Nat) = guKey I w 0 := by unfold guKey Memo.pair; exact (BitVec.or_zero (x := I.V w <<< (32 : Nat))).symm

/-- The two contracts, for a family of services by the grade. -/
theorem gug_of {Tf : W → RestSvc σ (lvlSvc hctx hD hX slot S).A} {ch : W} (hT : TyIn C Tf) (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (w : Nat) (h : EPre (lvlSvc hctx hD hX slot S) (Tf ch) nn ty b s I fs) (hw : VOK fs w) :
    wp (Nm.l_tab_get C 68719481600 (I.V w <<< (32 : Nat))) (fun x s' => (x = 0 ↔ (w, 0) ∉ fs.c.t.guard) ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) X s := by
  rw [guKey_zero]; exact gua_get_wp hT h hw (i := 0) (by decide)
theorem gup_of {Tf : W → RestSvc σ (lvlSvc hctx hD hX slot S).A} {ch : W} (hV : EnvN (lvlSvc hctx hD hX slot S)) (hT : TyIn C Tf) (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (w : Nat)
    (h : EPre (lvlSvc hctx hD hX slot S) (Tf ch) nn ty b s I fs) (hw : VOK fs w) :
    wp (Nm.l_tab_put C 68719481600 (I.V w <<< (32 : Nat)) 1) (fun _ s' => EStep (lvlSvc hctx hD hX slot S) (Tf ch) nn ty b s.mem s.ffi I fs ty s' I (setT (addGu w 0) fs)) X s := by
  rw [guKey_zero]; exact gua_put_wp hV hT h hw (i := 0) (w := 1) (by decide) (by decide)

/-- **`unit_like`** at the fuel `fw`. -/
def UlAt (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (S : SPar) (T : RestSvc σ (lvlSvc hctx hD hX slot S).A)
    (U : Nat × Nat → Nat → K Bool) (nn N : Nat) (fw : W) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (v : Nat), s.clock ≤ N → EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs → VOK fs v →
    wp (Fd C Nm.prog (nm [117, 110, 105, 116, 95, 108, 105, 107, 101]) [I.V v, fw]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (fun r fs' _ => Runs (fun k => U k v) fs r fs' ∧ x = bw r) s') X s

theorem piKids_none {t : Nat} {r : VRec} (hr : fs.vals[t]? = some r) (h : ∀ n f, r ≠ .pi n f) : piKids fs t = none := by
  unfold piKids; rw [NM.L2.rowD_of hr]
  cases r <;> first | rfl | exact absurd rfl (h _ _)

set_option maxHeartbeats 4000000 in
/-- **The fields.** -/
theorem ulFields_wp (H : UlCtx hctx hD hX slot S T c nn Sx Wh InP cmp Lp Rl N) {f : Nat} {fw : W}
    (hU : UlAt hctx hD hX slot S (T.withLsp c) (fun k => unitLike2 (lvlInst slot) (lvlOps slot) cmp k.1 (Wh k) (InP k) f) nn N (fw - 1)) (hN : s.clock ≤ N)
    (h : EPre (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s I fs) {t n : Nat} (ht : VOK fs t) (hn : n < 2 ^ 32) {w1 w2 w3 w5 x7 x8 x9 x10 x11 x12 x13 x14 : W} {Q : SR → St σ → Prop}
    (hQ : ∀ vs s', vs.getD 13 0 = x13 → ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs
      (fun (_ : Unit) fs' _ => Runs (fun k => unitFields2 (lvlOps slot) k.1 (ulT (lvlInst slot) (lvlOps slot) cmp Wh InP f k) n t) fs true fs') s' → Q (.norm vs) s')
    (hQ0 : ∀ s', ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs
      (fun (_ : Unit) fs' _ => Runs (fun k => unitFields2 (lvlOps slot) k.1 (ulT (lvlInst slot) (lvlOps slot) cmp Wh InP f k) n t) fs false fs') s' → Q (.retv 0) s') :
    wp (PM.while (fun x1 _ => some (if x1.getD 4 0 < x1.getD 6 0 then 1 else 0)) (ulField C) [I.V t, w1, w2, w3, 0, w5, nw n, x7, x8, x9, x10, x11, x12, x13, x14, fw]) Q X s := by
  have hops := lvlOps_ok slot; have hV := H.env; have hE := H.ev
  refine wp_while (fun vs s1 => ∃ j k t1 fs1 I1 ty1, vs = [I1.V t1, w1, w2, w3, nw j, w5, nw n, x7, x8, x9, x10, x11, x12, x13, x14, fw] ∧ j + k = n ∧ s1.clock ≤ N ∧ VOK fs1 t1 ∧
    Goes (fun k => unitFields2 (lvlOps slot) k.1 (ulT (lvlInst slot) (lvlOps slot) cmp Wh InP f k) n t) fs
      (fun i => unitFields2 (lvlOps slot) i.1 (ulT (lvlInst slot) (lvlOps slot) cmp Wh InP f i) k t1) fs1 ∧
    EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1) ?_ ⟨0, n, t, fs, I, ty, rfl, Nat.zero_add _, hN, ht, fun _ _ q => q, .refl h⟩
  rintro _ s1 ⟨j, k, t1, fs1, I1, ty1, rfl, hk, c1, ht1, go, st1⟩
  have hc : (nw j < nw n) ↔ j < n := by rw [BitVec.lt_def, nw_toNat (by omega), nw_toNat (by omega)]
  refine ⟨if nw j < nw n then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
  · have : ¬ j < n := fun q' => by rw [ite_eq_left (hc.mpr q')] at q; exact absurd q (by decide)
    obtain rfl : k = 0 := by omega
    exact hQ _ _ rfl ⟨(), fs1, I1, ty1, go _ _ runs_uf_zero, st1⟩
  have hjn : j < n := Decidable.byContradiction fun q' => q (ite_eq_right fun e => q' (hc.mp e))
  obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have st1 := st1.at (s' := s1.dec) rfl rfl
  have c1 : s1.dec.clock ≤ N := Nat.le_trans (Nat.sub_le _ _) c1
  generalize s1.dec = s1 at st1 c1
  obtain ⟨r, hr⟩ := NM.L2.get_of_lt ht1.2
  obtain ⟨g1, g2⟩ := st1.pre.vtag ht1.1 hr
  refine wp_ev (a := tagW r) (by exact g1) (wp_ite (fun q => wp_pure ?_) fun q => ?_)
  · exact hQ0 _ ⟨(), fs1, I1, ty1, go _ _ (runs_uf_none (piKids_none hr fun n f e => q (by rw [e]; rfl))), st1⟩
  obtain ⟨pn, pf, rfl⟩ := tagW_pi g2 (Decidable.not_not.mp q)
  obtain ⟨pd, pb, R1⟩ := st1.pre.piRd ht1 hr
  -- the domain
  refine wp_callC (N := N) c1 (fun _ => pi_dom_wp (s := s1.dec) hctx hops hV hE st1.pre.dec ht1 hr ⟨R1.kids, R1.tag, R1.wf, R1.wd, R1.dlt, R1.blt, R1.fr⟩) ?_
  rintro _ s2 c2 ⟨d, fs2, I2, ty2, ⟨a1, a2, rfl⟩, st2'⟩
  have st2' : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty1 b s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2 := st2'
  have st2 := st1.trans st2'
  -- a proposition, or unit-like
  refine wp_popS (wp_callC (N := N) c2 (fun _ => is_prop_type_full_wp (s := s2.dec) H.cheap H.inv H.zero H.wn H.wh (Nat.le_trans (Nat.sub_le _ _) c2) st2.pre.dec a2) ?_)
  rintro _ s3 c3 ⟨r3, fs3, I3, ty3, ⟨a3, rfl⟩, st3'⟩
  have st3' : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty2 b s2.mem s2.ffi I2 fs2 ty3 s3 I3 fs3 := st3'
  refine wp_popS (wp_seqM (fun vs s4 => ∃ r4 fs4 I4 ty4, vs = [bw r4, I2.V d, I1.V t1, w1, w2, w3, nw j, w5, nw n, x7, x8, x9, x10, x11, x12, x13, x14, fw] ∧ s4.clock ≤ N ∧
    Runs (fun k => ulT (lvlInst slot) (lvlOps slot) cmp Wh InP f k d) fs2 r4 fs4 ∧ EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty2 b s2.mem s2.ffi I2 fs2 ty4 s4 I4 fs4) ?_ ?_)
  · cases r3 with
    | true => exact wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_pure ⟨true, fs3, I3, ty3, rfl, c3, runs_ulT_p a3, st3'⟩
    | false =>
      refine wp_ite (fun _ => ?_) fun q => absurd rfl q
      refine wp_callC (N := N) c3 (Q' := fun x s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty3 b s3.mem s3.ffi I3 fs3
        (fun r fs' _ => Runs (fun k => unitLike2 (lvlInst slot) (lvlOps slot) cmp k.1 (Wh k) (InP k) f d) fs3 r fs' ∧ x = bw r) s')
        (fun _ => by rw [← st3'.ext.V d a2.2]; exact hU ty3 b s3.dec I3 fs3 d (Nat.le_trans (Nat.sub_le _ _) c3) st3'.pre.dec (vokUp st3'.le a2)) ?_
      rintro _ s4 c4 ⟨r4, fs4, I4, ty4, ⟨a4, rfl⟩, st4'⟩
      exact wp_pure ⟨r4, fs4, I4, ty4, rfl, c4, runs_ulT_u a3 a4, st3'.trans st4'⟩
  rintro _ s4 ⟨r4, fs4, I4, ty4, rfl, c4, a4, st4'⟩
  have st4 := st2.trans st4'
  cases r4 with
  | false => exact wp_ite (fun _ => wp_pure (hQ0 _ ⟨(), fs4, I4, ty4, go _ _ (runs_uf_f R1.kids a1 a4), st4⟩)) fun q => absurd rfl q
  | true =>
  refine wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => ?_
  -- the variable
  have st14 := st2'.trans st4'
  have ht4 := vokUp st14.le ht1
  obtain ⟨e1, l1⟩ := st4.pre.vdep ht4
  rw [st14.ext.V t1 ht1.2, vdOf_le st1.pre.wf st14.le ht1.2] at e1
  rw [vdOf_le st1.pre.wf st14.le ht1.2] at l1
  refine wp_ev (a := nw (vdOf fs1 t1)) (by exact e1) (wp_callC (N := N) c4 (Q' := fun y s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty4 b s4.mem s4.ffi I4 fs4
    (fun x fs' I' => fresh2 (vdOf fs1 t1) d fs4 = .ok (x, fs') ∧ VOK fs' x ∧ y = I'.V x) s') (fun _ => by rw [← st4'.ext.V d a2.2]; exact fresh_wp (s := s4.dec) st4.pre.dec hV l1 (vokUp st4'.le a2)) ?_)
  rintro _ s5 c5 ⟨x, fs5, I5, ty5, ⟨a5, a6, rfl⟩, st5'⟩
  have st5 := st4.trans st5'
  have st15 := st14.trans st5'
  have hr5 := st15.le.vals _ _ hr
  have R5 : PiRd C s5 I5 nn fs5 t1 pd pb pf := by
    obtain ⟨p, q, R⟩ := st5.pre.piRd (vokUp st15.le ht1) hr5
    have := (NM.L2.piKids_le st15.le R1.kids).symm.trans R.kids
    cases this; exact R
  -- the codomain
  refine wp_popS (wp_seqM (fun vs s6 => ∃ cod fs6 I6 ty6, vs = [I5.V x, bw true, I2.V d, I6.V cod, w1, w2, w3, nw j, w5, nw n, x7, x8, x9, x10, x11, x12, x13, x14, fw] ∧ s6.clock ≤ N ∧ VOK fs6 cod ∧
    Runs (fun k => piCod2 (lvlOps slot) k.1 pb pf x) fs5 cod fs6 ∧ EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty5 b s5.mem s5.ffi I5 fs5 ty6 s6 I6 fs6) ?_ ?_)
  · refine wp_callC (N := N) c5 (Q' := fun y s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty5 b s5.mem s5.ffi I5 fs5 (fun d fs' I' => Runs (fun i => piCod2 (lvlOps slot) i.1 pb pf x) fs5 d fs' ∧ VOK fs' d ∧ y = I'.V d) s')
      (fun _ => by rw [← st15.ext.V t1 ht1.2]; exact pi_cod_wp (s := s5.dec) hctx hops hV hE st5.pre.dec a6 ⟨R5.kids, R5.tag, R5.wf, R5.wd, R5.dlt, R5.blt, R5.fr⟩) ?_
    rintro _ s6 c6 ⟨cod, fs6, I6, ty6, ⟨a7, a8, rfl⟩, st6'⟩
    exact wp_pure ⟨cod, fs6, I6, ty6, rfl, c6, a8, a7, st6'⟩
  rintro _ s6 ⟨cod, fs6, I6, ty6, rfl, c6, a8, a7, st6'⟩
  refine wp_pure ⟨j + 1, k, cod, fs6, I6, ty6, ?_, by omega, c6, a8, fun r fs' q => go _ _ (runs_uf_t R1.kids a1 a4 a5 a7 q), st5.trans st6'⟩
  rw [show nw (j + 1) = nw j + 1 from BitVec.ofNat_add _ _]; rfl

set_option maxHeartbeats 4000000 in
/-- **The fields of an instance**: the constructor's type under its parameters, at the arguments. -/
theorem ulEnd_wp (H : UlCtx hctx hD hX slot S T c nn Sx Wh InP cmp Lp Rl N) {f : Nat} {fw : W}
    (hU : UlAt hctx hD hX slot S (T.withLsp c) (fun k => unitLike2 (lvlInst slot) (lvlOps slot) cmp k.1 (Wh k) (InP k) f) nn N (fw - 1)) (hN : s.clock ≤ N)
    (h : EPre (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s I fs) {body w hd S0 ls tc nf : Nat} {as : List Nat} {x5 x8 x10 : W}
    (hbd : body < nn) (hw : VOK fs w) (hhd : VOK fs hd) (hhr : fs.vals[hd]? = some (.const S0 ls)) (hha : headArgs2 fs w = (hd, as)) (hls : ls < fs.atoms.nls) (htc : tc < 2 ^ 27) (hnf : nf < 2 ^ 32) :
    wp (ulEnd C [nw as.length, I.N body, nw nf, nw as.length, nw tc, x5, nw S0, I.V hd, x8, I.V w, x10, fw]) (retQ fun x s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs
      (fun r fs' _ => (∃ inst a1 fe fs1 tele fs2 fs3, (lvlInst slot).instMk fs.atoms (fs.ct tc).lps ls = .ok (inst, a1) ∧ frBuild body inst as { fs with atoms := a1 } = .ok (fe, fs1) ∧
        Evals (lvlOps slot) false body fe fs1 tele fs2 ∧ Runs (fun k => unitFields2 (lvlOps slot) k.1 (ulT (lvlInst slot) (lvlOps slot) cmp Wh InP f k) nf tele) fs2 r fs3 ∧
        fs' = if r = true then setT (addGu w 0) fs3 else fs3) ∧ x = bw r) s') X s := by
  have hops := lvlOps_ok slot; have hV := H.env; have hE := H.ev
  have hio := lvlInst_ok slot
  have hIn : InstAt (lvlSvc hctx hD hX slot S) (lvlInst slot) (InstP C) := instAt_lvl hctx hD hX H.err1 slot S _
  have hb := h.top
  have hbl := hb.lo; have hbh := hb.hi; have hba := hb.al
  have hs2 : SSE = 148176367616 := rfl
  have hs1 : SSBn = 143881404416 := rfl
  have eG := GSS_nat
  obtain ⟨wv, a1, a2, a3⟩ := h.spineW hw hha hhr
  have hasv : ∀ x ∈ as, VOK fs x := by
    have q := args_ok h.wf hw.2
    obtain ⟨hd', _, e1, -⟩ := h.headArgs hw
    rw [hha] at e1
    rw [(Prod.mk.inj e1).2]; exact q
  have hal : as.length < 2 ^ 32 := by omega
  have ena : (nw as.length).toNat = as.length := nw_toNat hal
  unfold ulEnd
  refine wp_ev (a := b) (by exact h.ss.1) (wp_ite (fun _ => wp_throw (hX _)) fun hcap => ?_)
  have hcap : ¬ 148176367616 < b + nw as.length <<< (2 : Nat) := hcap
  have hbn : (b + nw as.length <<< (2 : Nat)).toNat = b.toNat + 4 * as.length := by
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ena]; omega
  have hcap : b.toNat + 4 * as.length ≤ 148176367616 := by
    rw [BitVec.lt_def, hbn, show (148176367616 : W).toNat = 148176367616 from rfl] at hcap; omega
  obtain ⟨n1, n2, n3⟩ := spill_nat (b := b) (n := as.length) (by omega) (by omega)
  obtain ⟨b', hb'⟩ : ∃ b', b' = b + ((nw as.length + 2) <<< (2 : Nat) &&& 4294967288) + 8 := ⟨_, rfl⟩
  rw [← hb'] at n1 n2 n3
  obtain ⟨u1, hm1⟩ := (EMid.refl h).room hV (b2 := b') ⟨by omega, by omega, n3 hba⟩ (by omega)
  refine wp_upd (m := upd1 s.mem GSS b') (by show st64 C s.mem GSS (b + ((nw as.length + 2) <<< (2 : Nat) &&& 4294967288) + 8) = _; rw [← hb']; exact u1) ?_
  generalize hs1e : ({ s with mem := upd1 s.mem GSS b' } : St σ) = s1 at hm1
  have em1 : s1.mem = upd1 s.mem GSS b' := by rw [← hs1e]
  have eN1 : s1.clock ≤ N := by rw [← hs1e]; exact hN
  have gsame : ∀ a : W, a.toNat % 4 = 0 → a.toNat < 2 ^ 34 → ld32 C s1.mem a = ld32 C s.mem a := fun a a1 a2 => by
    have q := align8_toNat a
    rw [em1]; exact ld32_congr a1 (upd1_ne _ _ (ne_of_toNat (by omega)))
  have hdom : ∀ j, j < as.length → C.dom (align8 (slot4 b j)) = true := fun j hj => by
    have t : (slot4 b j).toNat = b.toNat + 4 * j := by simp only [slot4, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have q := align8_toNat (slot4 b j)
    obtain ⟨cells, hp, -⟩ := h.far
    exact hp.evc.dom _ (by omega) (.inr (.inr (.inr (.inl (by unfold AreaT; omega)))))
  have hlo : ∀ x, VOK fs x → lo32 (I.V x) = I.V x := fun x hx => by
    obtain ⟨cells, hp, -⟩ := h.far
    obtain ⟨S, F, hMa⟩ := hp.evm.mach
    exact lo32_small (hMa.V_lt hx.1 hx.2)
  have hat : ArgsAt C s1.mem (wv <<< (2 : Nat)) (as.map I.V) := a2.congr fun a a1 a2 a3 => gsame a a1 (by rw [List.length_map] at a3; omega)
  have l1 : (as.map I.V).length = as.length := List.length_map _
  have a1' : ld32 C s1.mem (I.V w <<< (5 : Nat)) = some wv := by
    have hv' : (I.V w).toNat < 2 ^ 28 := by
      obtain ⟨cells, hp, -⟩ := h.far
      obtain ⟨S, F, hMa⟩ := hp.evm.mach
      have := hMa.st.vf.ids.V_hi w hw.1 hw.2; omega
    have e5 : (I.V w <<< (5 : Nat)).toNat = 32 * (I.V w).toNat := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    exact (gsame _ (by omega) (by omega)).trans a1
  refine wp_ev (a := wv) (by exact a1') (wp_popS (wp_seqS (wp_popS ?_)))
  refine wp_copyK (s := s1) (m0 := s1.mem) (p := wv <<< (2 : Nat)) (d := b) (d' := b) (nW := nw as.length) (out := []) (l := as.map I.V) (N := as.length)
    (CopiedL.start hba (by omega)) hat (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hlo y (hasv y hy)) (by rw [l1]; show 0 + _ ≤ _; omega) (by omega) hdom
    (by rw [l1]; omega) (slot4_zero b).symm (by rw [ena, l1])
    (fun q => wv <<< (2 : Nat) :: q :: b :: [nw as.length, I.N body, nw nf, nw as.length, nw tc, x5, nw S0, I.V hd, x8, I.V w, x10, fw])
    (fun _ _ => rfl) (fun _ => rfl) ?_
  intro s2 hf2 hk2 hc2
  rw [List.nil_append] at hc2
  have hm2 := hm1.copied hV hc2 hf2 hb (by omega)
  obtain ⟨wt, w1, q⟩ := H.tab ty _ _ _ _ hm2.pre.tab tc htc
  obtain ⟨p1, p2⟩ := q.lps
  refine wp_ev (a := wt) (by exact w1) (wp_ev (a := nw _) (by exact p1) (wp_ev (a := nw ls) (by exact (hm2.pre.vrow hhd.1 hhr rfl).2.1) ?_))
  refine wp_callC (N := N) (by exact Nat.le_trans hk2 eN1) (fun _ => inst_eng hio hV hIn hm2.pre.dec hls ⟨hm2.pre.rep.2.1 _ _ p2, hls⟩) ?_
  rintro _ s4 hc4 ⟨inst, fs4, I4, ty4, ⟨rfl, rfl, z1, z2, at4, z3, rfl⟩, z5⟩
  have hm4 := hm2.dec.step (s2 := s4) z5
  have k4 := argsAt_keep hc2.at_ z5.keep (by omega) (by rw [l1]; omega)
  have hsz : ({ fs with atoms := at4 } : NM.L2.State).vals.size = fs.vals.size := rfl
  have hvp : b.toNat + 4 * as.length ≤ 148176371712 := by omega
  refine wp_popS (wp_callC (N := N) hc4 (fun _ => fr_build_eng hV hm4.pre.dec z2 z1 hbd (fun x hx => hasv x hx) k4 (.inr ⟨hbl, hvp⟩)) ?_)
  rintro x s5 hc5 ⟨fe, fs5, I5, ty5, ⟨⟨j1, fr, j2⟩, rfl⟩, j3⟩
  have hm5 := hm4.dec.step (s2 := s5) j3
  have hp5 := hm5.pop hV hb
  refine wp_upd (m := upd1 s5.mem GSS b) (by show st64 C s5.mem GSS b = _; rw [st64_upd1, ite_eq_left hm5.pre.ss.2]) (wp_popS ?_)
  rw [Fd_eval hctx]
  have eNm : I4.N body = I5.N body := by rw [hm5.ext.N]
  refine wp_callC (N := N) (by exact hc5) (fun _ => by
    show wp (Nm.l_eval C (I4.N body) _) _ _ _
    rw [eNm]; exact eval_eng hops hV hE hp5.pre.dec hbd j2) ?_
  rintro x s6 hc6 ⟨tele, fs6, I6, ty6, ⟨⟨e1, e2⟩, rfl⟩, e3⟩
  have st6 := hp5.trans e3
  refine wp_popS (wp_seqI (fun vs s' => vs.getD 13 0 = I4.V w ∧ ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty6 b s6.mem s6.ffi I6 fs6
      (fun (_ : Unit) fs' _ => Runs (fun k => unitFields2 (lvlOps slot) k.1 (ulT (lvlInst slot) (lvlOps slot) cmp Wh InP f k) nf tele) fs6 true fs') s') ?_ ?_)
  · refine ulFields_wp H hU hc6 st6.pre e2 hnf (fun _ _ q0 q => ⟨q0, q⟩) ?_
    rintro s7 ⟨-, fs7, I7, ty7, r7, st7⟩
    exact ⟨false, fs7, I7, ty7, ⟨⟨inst, at4, fe, fs5, tele, fs6, fs7, z3, j1, e1, r7, rfl⟩, rfl⟩, st6.trans st7⟩
  rintro vs s7 ⟨q0, -, fs7, I7, ty7, r7, st7⟩
  -- the type is known from now on
  have st7 := st6.trans st7
  have hw7 := vokUp st7.le hw
  rw [q0, ← st7.ext.V w hw.2]
  refine wp_seqS (wp_call ((H.gup ty7 b s7.dec I7 fs7 w st7.pre.dec hw7).imp ?_ fun _ _ _ x => wp_throw x))
  intro _ s8 st8
  exact wp_pure (wp_pure ⟨true, _, I7, ty7, ⟨⟨inst, at4, fe, fs5, tele, fs6, fs7, z3, j1, e1, r7, rfl⟩, rfl⟩, st7.trans st8⟩)

/-! ### The tests of the head -/

theorem unitHead_const {w S0 ls : Nat} (hr : fs.vals[(headArgs2 fs w).1]? = some (.const S0 ls)) {tc np nf nl : Nat} (ht : (fs.ct S0).tbl = some (tc, np, nf, nl)) :
    unitHead fs w = if (fs.ct S0).kind = 4 ∧ (fs.ct S0).eta = true ∧ (fs.atoms.lvls ls).length = (fs.ct S0).nlps ∧ (headArgs2 fs w).2.length = np ∧ (fs.ct tc).kind = 5 ∧
        (fs.atoms.lvls ls).length = (fs.ct tc).nlps then (peelN fs np (fs.ct tc).ty).map fun body => (body, (fs.ct tc).lps, ls, nf, (headArgs2 fs w).2) else none := by
  unfold unitHead; rw [NM.L2.rowD_of hr]; dsimp only; rw [ht]

theorem unitHead_none {w S0 ls : Nat} (hr : fs.vals[(headArgs2 fs w).1]? = some (.const S0 ls)) (h : (fs.ct S0).tbl = none ∨ (fs.ct S0).kind ≠ 4 ∨ (fs.ct S0).eta = false) :
    unitHead fs w = none := by
  cases ht : (fs.ct S0).tbl with
  | none => unfold unitHead; rw [NM.L2.rowD_of hr]; dsimp only; rw [ht]
  | some q =>
    obtain ⟨tc, np, nf, nl⟩ := q
    rw [unitHead_const hr ht]
    refine ite_eq_right fun e => ?_
    rcases h with h | h | h
    · rw [ht] at h; exact nomatch h
    · exact h e.1
    · rw [h] at e; exact nomatch e.2.1

theorem unitHead_row {w : Nat} {r : VRec} (hr : fs.vals[(headArgs2 fs w).1]? = some r) (h : ∀ S0 ls, r ≠ .const S0 ls) : unitHead fs w = none := by
  unfold unitHead; rw [NM.L2.rowD_of hr]
  cases r <;> first | rfl | exact absurd rfl (h _ _)

theorem unit_like_zero : UlAt hctx hD hX slot S (T.withLsp c) (fun k => unitLike2 (lvlInst slot) (lvlOps slot) cmp k.1 (Wh k) (InP k) 0) nn N (nw 0) := fun ty b s I fs v hN h hv => by
  unfold Fd; rw [Nm.F_unit_like hctx]
  show wp (Nm.l_unit_like C _ _) _ _ _
  dsimp only [Nm.l_unit_like, Nm.s_unit_like]
  exact wp_ite (fun _ => wp_pure ⟨false, fs, I, ty, ⟨(Runs.pure _ _).eq fun k => by rw [unitLike2], rfl⟩, .refl h⟩) fun q => absurd rfl q

set_option maxHeartbeats 4000000 in
/-- `unit_like` with one more unit of fuel. -/
theorem unit_like_succ (H : UlCtx hctx hD hX slot S T c nn Sx Wh InP cmp Lp Rl N) {f : Nat} (hf : f + 1 < 2 ^ 32)
    (IH : UlAt hctx hD hX slot S (T.withLsp c) (fun k => unitLike2 (lvlInst slot) (lvlOps slot) cmp k.1 (Wh k) (InP k) f) nn N (nw f)) :
    UlAt hctx hD hX slot S (T.withLsp c) (fun k => unitLike2 (lvlInst slot) (lvlOps slot) cmp k.1 (Wh k) (InP k) (f + 1)) nn N (nw (f + 1)) := fun ty b s I fs v hN h hv => by
    have hops := lvlOps_ok slot; have hV := H.env; have hE := H.ev
    have ef : nw (f + 1) - 1 = nw f := nw_pred (by omega)
    unfold Fd; rw [Nm.F_unit_like hctx]
    show wp (Nm.l_unit_like C _ _) _ _ _
    dsimp only [Nm.l_unit_like, Nm.s_unit_like]
    refine wp_ite (fun q => absurd (congrArg BitVec.toNat q) (by rw [nw_toNat hf]; exact Nat.succ_ne_zero f)) fun _ => wp_retS ?_
    rw [Fd_whnf hctx]
    refine wp_callC (N := N) hN (fun hc => H.wn _ _ _ _ _ v hc h.dec hv) ?_
    rintro _ s1 c1 ⟨w, fs1, I1, ty1, ⟨a1, a2, rfl⟩, st1⟩
    have st1 : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 := st1
    have a1 : Runs (fun k => Wh k v) fs w fs1 := a1.eq fun k => by rw [H.wh]
    obtain ⟨r, hr⟩ := NM.L2.get_of_lt a2.2
    obtain ⟨g1, g2⟩ := st1.pre.vtag a2.1 hr
    have h10 : tagW r ≠ 10 := by
      obtain ⟨t, t1, t2⟩ := st1.pre.tagLt a2
      rw [Option.some.inj (g1.symm.trans t1)]; exact t2
    refine wp_ev (a := tagW r) (by exact g1) (wp_popS (wp_seqI (fun vs s' => s' = s1 ∧ vs = [tagW r, I1.V w, I.V v, nw (f + 1)] ∧ tagW r ≠ 9) ?_ ?_))
    · refine wp_ite (fun q => wp_pure ⟨rfl, rfl, fun e => ?_⟩) fun q => ?_
      · rw [ite_eq_left e, ite_eq_right h10] at q; exact absurd q (by decide)
      have q9 : tagW r = 9 := Decidable.byContradiction fun e => q (by rw [ite_eq_right e, ite_eq_right h10]; rfl)
      obtain ⟨pn, pf, rfl⟩ := tagW_pi g2 q9
      obtain ⟨pd, pb, R1⟩ := st1.pre.piRd a2 hr
      refine wp_callC (N := N) c1 (fun _ => pi_dom_wp (s := s1.dec) hctx hops hV hE st1.pre.dec a2 hr ⟨R1.kids, R1.tag, R1.wf, R1.wd, R1.dlt, R1.blt, R1.fr⟩) ?_
      rintro _ s2 c2 ⟨d, fs2, I2, ty2, ⟨b1, b2, rfl⟩, st2'⟩
      have st2' : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty1 b s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2 := st2'
      have st2 := st1.trans st2'
      obtain ⟨e1, l1⟩ := st2.pre.vdep (vokUp st2'.le a2)
      rw [st2'.ext.V w a2.2, vdOf_le st1.pre.wf st2'.le a2.2] at e1
      rw [vdOf_le st1.pre.wf st2'.le a2.2] at l1
      refine wp_ev (a := nw (vdOf fs1 w)) (by exact e1) (wp_popS (wp_callC (N := N) c2 (fun _ => fresh_wp (s := s2.dec) st2.pre.dec hV l1 b2) ?_))
      rintro _ s3 c3 ⟨x, fs3, I3, ty3, ⟨b3, b4, rfl⟩, st3'⟩
      have st3' : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty2 b s2.mem s2.ffi I2 fs2 ty3 s3 I3 fs3 := st3'
      have st3 := st2.trans st3'
      have st13 := st2'.trans st3'
      have R3 : PiRd C s3 I3 nn fs3 w pd pb pf := by
        obtain ⟨p, q, R⟩ := st3.pre.piRd (vokUp st13.le a2) (st13.le.vals _ _ hr)
        have := (NM.L2.piKids_le st13.le R1.kids).symm.trans R.kids
        cases this; exact R
      refine wp_popS (wp_callC (N := N) c3 (Q' := fun y s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty3 b s3.mem s3.ffi I3 fs3 (fun d fs' I' => Runs (fun i => piCod2 (lvlOps slot) i.1 pb pf x) fs3 d fs' ∧ VOK fs' d ∧ y = I'.V d) s')
        (fun _ => by rw [← st13.ext.V w a2.2]; exact pi_cod_wp (s := s3.dec) hctx hops hV hE st3.pre.dec b4 ⟨R3.kids, R3.tag, R3.wf, R3.wd, R3.dlt, R3.blt, R3.fr⟩) ?_)
      rintro _ s4 c4 ⟨cod, fs4, I4, ty4, ⟨b5, b6, rfl⟩, st4'⟩
      have st4' : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty3 b s3.mem s3.ffi I3 fs3 ty4 s4 I4 fs4 := st4'
      have st4 := st3.trans st4'
      rw [ef]
      refine wp_popS (wp_callC (N := N) c4 (fun _ => IH ty4 b s4.dec I4 fs4 cod (Nat.le_trans (Nat.sub_le _ _) c4) st4.pre.dec b6) ?_)
      rintro _ s5 c5 ⟨r5, fs5, I5, ty5, ⟨b7, rfl⟩, st5⟩
      exact wp_pure ⟨r5, fs5, I5, ty5, ⟨runs_ul_pi a1 R1.kids b1 b3 b5 b7, rfl⟩, st4.trans st5⟩
    rintro _ s1 ⟨rfl, rfl, q9⟩
    have hpk : piKids fs1 w = none := piKids_none hr fun n f e => q9 (by rw [e]; rfl)
    -- the head
    refine wp_callC (N := N) c1 (fun _ => head_of_wp (s := s1.dec) st1.pre.dec a2) ?_
    rintro _ s2 c2 ⟨rfl, rfl⟩
    have st1 := st1.at (s' := s1.dec) rfl rfl
    generalize s1.dec = s2 at st1 c2
    have h1 := st1.pre
    have no : unitHead fs1 w = none → ∀ {s' : St σ} {ty' : Gh} {I' : IdMap}, EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty' s' I' fs1 →
        ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs (fun r fs' _ => Runs (fun k => unitLike2 (lvlInst slot) (lvlOps slot) cmp k.1 (Wh k) (InP k) (f + 1) v) fs r fs' ∧ (0 : W) = bw r) s' :=
      fun e _ _ _ st => ⟨false, fs1, _, _, ⟨runs_ul_no a1 hpk e, rfl⟩, st⟩
    obtain ⟨rh, hrh, ah, t3, t4, ea⟩ := h1.headRow a2
    refine wp_ev (a := tagW rh) (by exact t3) (wp_ite (fun q => wp_pure (no (unitHead_row hrh fun _ _ e => q (by rw [e]; rfl)) st1)) fun q => ?_)
    obtain ⟨S0, ls, rfl⟩ := tagW_6 t4 (Decidable.not_not.mp q)
    obtain ⟨r1, r2, -⟩ := h1.vrow ah.1 hrh rfl
    have r1 : ld32 C s2.mem (I1.V (headArgs2 fs1 w).1 <<< (5 : Nat)) = some (nw S0) := r1
    have r2 : ld32 C s2.mem (I1.V (headArgs2 fs1 w).1 <<< (5 : Nat) + 4) = some (nw ls) := r2
    have hS0 : S0 < 2 ^ 27 := t4.1
    have hls : ls < fs1.atoms.nls := h1.wf.rows _ _ hrh
    obtain ⟨wt, w1, qt⟩ := H.tab _ _ _ _ _ h1.tab S0 hS0
    refine wp_ev (a := nw S0) (by exact r1) (wp_ev (a := wt) (by exact w1) (wp_ev (a := nw (fs1.ct S0).kind) (by exact qt.kind.1) (wp_ite (fun q => wp_pure (no (unitHead_none hrh (.inr (.inl fun e => q ?_))) st1)) fun q => ?_)))
    · rw [e]; rfl
    have k4 : (fs1.ct S0).kind = 4 := (kW qt.kind.2 (by decide)).mp (Decidable.not_not.mp q)
    obtain ⟨fl, f1, f2, -⟩ := qt.flags
    obtain ⟨⟨fl', f3, -, f4⟩, -⟩ := qt.ind k4
    obtain rfl : fl = fl' := Option.some.inj (f1.symm.trans f3)
    refine wp_ev (by exact w1) (wp_ev (a := fl) (by exact f1) (wp_ite (fun q => wp_pure (no (unitHead_none hrh (.inr (.inr (f4.mp q)))) st1)) fun q1 =>
      wp_ite (fun q => wp_pure (no (unitHead_none hrh (.inl (f2.mp q))) st1)) fun q2 => ?_))
    have he : (fs1.ct S0).eta = true := by rw [← Bool.not_eq_false]; exact fun e => q1 (f4.mpr e)
    obtain ⟨⟨tc, np, nf, nl⟩, htb⟩ : ∃ q, (fs1.ct S0).tbl = some q := Option.ne_none_iff_exists'.mp fun e => q2 (f2.mpr e)
    obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ := qt.tbl tc np nf nl htb
    have heq := unitHead_const hrh htb
    obtain ⟨n1, n2⟩ := H.tab.rd.len _ _ _ _ _ ls h1 hls
    refine wp_ev (a := nw ls) (by exact r2) (wp_ev (by exact n1) (wp_ev (by exact w1) (wp_ev (by exact qt.nlps.1) (wp_ite (fun q => wp_pure (no ?_ st1)) fun q => ?_))))
    · rw [heq]; exact ite_eq_right fun e => q (by rw [e.2.2.1])
    have hl1 : (fs1.atoms.lvls ls).length = (fs1.ct S0).nlps := nw_inj n2 qt.nlps.2 (Decidable.not_not.mp q)
    refine wp_ev (by exact w1) (wp_ev (a := nw tc) (by exact b4) (wp_ev (by exact w1) (wp_ev (a := nw np) (by exact b5) (wp_ev (by exact w1) (wp_ev (a := nw nf) (by exact b6) (wp_popS ?_))))))
    -- the arguments
    refine wp_seqI (fun vs s' => vs = [nw nf, nw np, nw tc, fl, nw S0, I1.V (headArgs2 fs1 w).1, tagW r, I1.V w, I.V v, nw (f + 1)] ∧ (argsD fs1 w).length = np ∧ s'.clock ≤ N ∧
      EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty1 s' I1 fs1) ?_ ?_
    · refine wp_callC (N := N) c2 (fun _ => nargs_of_wp (s := s2.dec) h1.dec a2) ?_
      rintro _ s3 c3 ⟨rfl, rfl, hl⟩
      refine wp_ite (fun q => wp_pure (no ?_ (st1.at rfl rfl))) fun q => wp_pure ⟨rfl, nw_inj hl b2 (Decidable.not_not.mp q), c3, st1.at rfl rfl⟩
      rw [heq]; exact ite_eq_right fun e => q (by rw [← ea, e.2.2.2.1]; rfl)
    rintro _ s3 ⟨rfl, hlw, c3, st3⟩
    have h3 := st3.pre
    -- the constructor
    obtain ⟨wc, v1, qc⟩ := H.tab _ _ _ _ _ h3.tab tc b1
    refine wp_ev (a := wc) (by exact v1) (wp_ev (a := nw (fs1.ct tc).kind) (by exact qc.kind.1) (wp_ite (fun q => wp_pure (no ?_ st3)) fun q => ?_))
    · rw [heq]; exact ite_eq_right fun e => q (by rw [e.2.2.2.2.1]; rfl)
    have k5 : (fs1.ct tc).kind = 5 := (kW qc.kind.2 (by decide)).mp (Decidable.not_not.mp q)
    obtain ⟨n3, -⟩ := H.tab.rd.len _ _ _ _ _ ls h3 hls
    refine wp_ev (a := nw ls) (by exact (h3.vrow ah.1 hrh rfl).2.1) (wp_ev (by exact n3) (wp_ev (by exact v1) (wp_ev (by exact qc.nlps.1) (wp_ite (fun q => wp_pure (no ?_ st3)) fun q => ?_))))
    · rw [heq]; exact ite_eq_right fun e => q (by rw [e.2.2.2.2.2])
    have hl2 : (fs1.atoms.lvls ls).length = (fs1.ct tc).nlps := nw_inj n2 qc.nlps.2 (Decidable.not_not.mp q)
    rw [ite_eq_left ⟨k4, he, hl1, by rw [ea]; exact hlw, k5, hl2⟩] at heq
    obtain ⟨-, -, -, -, t5, t6⟩ := qc.ctor k5
    refine wp_ev (by exact v1) (wp_ev (a := I1.N (fs1.ct tc).ty) (by exact t5) (wp_popS (wp_seqI (fun vs s' => ∃ body, vs = [nw np, I1.N body, nw nf, nw np, nw tc, fl, nw S0, I1.V (headArgs2 fs1 w).1, tagW r, I1.V w, I.V v, nw (f + 1)] ∧
      peelN fs1 np (fs1.ct tc).ty = some body ∧ body < nn ∧ s'.clock ≤ N ∧ EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty1 s' I1 fs1) ?_ ?_)))
    · refine ulPeel_wp h3 t6 b2 (fun s' t' m1 m2 m3 m4 m5 => ⟨t', rfl, m4, m5, Nat.le_trans m3 c3, st3.at m1 m2⟩) fun s' m1 m2 m3 m4 => ?_
      exact no (by rw [heq, m4]; rfl) (st3.at m1 m2)
    rintro _ s4 ⟨body, rfl, hpe, hbd, c4, st4⟩
    rw [hpe] at heq
    have heq : unitHead fs1 w = some (body, (fs1.ct tc).lps, ls, nf, argsD fs1 w) := heq.trans (by rw [ea]; rfl)
    obtain rfl := hlw
    -- known already?
    refine wp_seqI (fun vs s' => vs = [nw (argsD fs1 w).length, I1.N body, nw nf, nw (argsD fs1 w).length, nw tc, fl, nw S0, I1.V (headArgs2 fs1 w).1, tagW r, I1.V w, I.V v, nw (f + 1)] ∧ (w, 0) ∉ fs1.c.t.guard ∧ s'.clock ≤ N ∧
      EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty1 s' I1 fs1) ?_ ?_
    · refine wp_callC (N := N) c4 (fun _ => H.gug ty1 b s4.dec I1 fs1 w st4.pre.dec a2) ?_
      rintro g s5 c5 ⟨g1, g2, g3⟩
      have st5 := st4.at (s' := s5) g2 g3
      refine wp_ite (fun q => wp_pure ⟨rfl, g1.mp q, c5, st5⟩) fun q => wp_pure ?_
      exact ⟨true, fs1, I1, ty1, ⟨runs_ul_hit a1 hpk heq (Decidable.byContradiction fun e => q (g1.mpr e)), rfl⟩, st5⟩
    rintro _ s4 ⟨rfl, hgu, c4, st4⟩
    refine (ulEnd_wp (as := argsD fs1 w) (hd := (headArgs2 fs1 w).1) (fw := nw (f + 1)) H (by rw [ef]; exact IH) c4 st4.pre hbd a2 ah hrh (by rw [← ea]) hls b1 b3).imp ?_ fun _ _ _ q => q
    rintro (_ | _ | _ | x) s5 q
    all_goals first | exact q | skip
    obtain ⟨r5, fs5, I5, ty5, ⟨⟨inst, at1, fe, fs2, tele, fs3, fs4, d1, d2, d3, d4, rfl⟩, rfl⟩, st5⟩ := q
    exact ⟨r5, _, I5, ty5, ⟨runs_ul a1 hpk heq d1 d2 d3 d4 hgu, rfl⟩, st4.trans st5⟩

/-- **`unit_like`** is the model's `unitLike2`, at every fuel. -/
theorem unit_like_wp (H : UlCtx hctx hD hX slot S T c nn Sx Wh InP cmp Lp Rl N) (f : Nat) (hf : f < 2 ^ 32) :
    UlAt hctx hD hX slot S (T.withLsp c) (fun k => unitLike2 (lvlInst slot) (lvlOps slot) cmp k.1 (Wh k) (InP k) f) nn N (nw f) := by
  induction f with
  | zero => exact unit_like_zero
  | succ f ih => exact unit_like_succ H hf (ih (by omega))
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.is_prop_type_full_wp
#print axioms ConPanqueque.Lift.Stores.unit_like_wp
