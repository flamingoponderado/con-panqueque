import ConPanqueque.NM.L2.Ensure
import ConPanqueque.NM.L2.SubstCov
import ConPanqueque.NM.EvalVd

/-!
# NM/L2/Binder: the sort leaf from the level service; `∀` and `λ` nodes (U5)

* `Sim.bindF`, `Sim.bindLF`: `Sim.bind`/`Sim.bindL` from a fixed state, the continuation from a
  fixed later state (so a proof is a chain of states with the facts moved along `State.Le`).
* Store steps against pure L1 values: `sim_evalP` (the non-writing `eval` whose L1 value is
  known), `sim_fresh` (`fresh(FVD(f), d)` is L1's `fresh (vds slots) dom` when `d` was evaluated
  under `f`: `NM.eval_vd`), `sim_frOpen` (`fr_open`), `sim_atom` (an operation of the level
  store), `sim_internSort`.
* `LvlOps` (`lv_mk(L_SUCC, ·)`, `lv_mk(L_IMAX, ·, ·)`: the level of exactly `Level.succ`,
  `Level.imax`) with its contract; `sortTy2`, `sim_sortTy`: **the type of a sort node**
  (`13_tc.pk:537-541`) satisfies `Leaf2.OK.sort`.
* `ensureSortT2`, `sim_ensureSortT`: `ensure_sort` on a type of inference against the full
  grade's `ensureSortS` (which reduces without the `neverPi` test of the cheap grade: at a sort
  row L1's `whnf` is a read, at a `∀` row the flat machine fails first).
* `inferPi2`, `sim_inferPi`; `inferLam2`, `sim_inferLam`: **the `N_PI` and `N_LAM` arms of
  `infer`** (`13_tc.pk:565-586`) are L1's `inferPiS`, `inferLamS`.  L1 evaluates the domain
  before it types it and evaluates the body under the variable; both are pure, and return
  because the frame covers the node (`eval_total`).  The flat machine evaluates the domain
  after typing it and never evaluates the body.
-/

namespace NM.L2
open ConLeche

section
variable {env : Env} {tr : Nat → Option Snap} {α β γ δ : Type}

/-- `Sim.bind` from a fixed state; the continuation starts from a fixed later state. -/
theorem Sim.bindF {s0 : State} {m2 : K α} {mS : NM.M St β} {f2 : α → K γ} {fS : β → NM.M St δ}
    {R : State → α → β → Prop} {Q : State → γ → δ → Prop}
    (h1 : Sim env tr (fun s => s = s0) m2 mS R)
    (h2 : ∀ a b s1, Inv s1 → s0.Le s1 → R s1 a b → Sim env tr (fun s => s = s1) (f2 a) (fS b) Q) :
    Sim env tr (fun s => s = s0) (m2 >>= f2) (mS >>= fS) Q :=
  Sim.bind h1 fun a b => Sim.fix fun s1 hI1 ⟨hr, _, _, he, hle⟩ => h2 a b s1 hI1 (he ▸ hle) hr

/-- `Sim.bindL` from a fixed state. -/
theorem Sim.bindLF {s0 : State} {m2 : K α} {f2 : α → K γ} {mS : NM.M St δ} {b : β}
    {R : State → α → β → Prop} {Q : State → γ → δ → Prop}
    (h1 : Sim env tr (fun s => s = s0) m2 (Pure.pure b : NM.M St β) R)
    (h2 : ∀ a s1, Inv s1 → s0.Le s1 → R s1 a b → Sim env tr (fun s => s = s1) (f2 a) mS Q) :
    Sim env tr (fun s => s = s0) (m2 >>= f2) mS Q :=
  Sim.bindL h1 fun a => Sim.fix fun s1 hI1 ⟨hr, _, _, he, hle⟩ => h2 a s1 hI1 (he ▸ hle) hr

theorem LvR.mono {s s' : State} {l : Nat} {u : Level} (hle : s.Le s') (h : LvR s l u) :
    LvR s' l u := ⟨Nat.lt_of_lt_of_le h.1 hle.atoms.nl, by rw [hle.atoms.lvl l h.1]; exact h.2⟩

/-! ## Store steps against pure L1 values -/

/-- The non-writing `eval` of a node whose L1 value is known. -/
theorem sim_evalP {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {k n fe : Nat} {e : Expr}
    {fr : Frame} {X : Val} (hcv : Covers e fr.slots) (hX : NM.eval e fr = some X) :
    Sim env tr (fun s => NR s n e ∧ FR s fe fr) (K.lift (eval ops false k n fe))
      (Pure.pure X : NM.M St Val) VR := by
  refine Sim.lift fun s v s' hI hs hm => ?_
  obtain ⟨⟨hn, hne⟩, hf, hfe⟩ := hs
  obtain ⟨fr0, hfr0⟩ := get_of_lt hf
  obtain ⟨hle, hwf, hc, h0, hv, hev, hfr⟩ := eval_sim hops hI.wf hI.cok hfr0 hm
  obtain ⟨more, e1, e2, -⟩ := hfr.org
  refine ⟨hle, hwf, hc, hfr.inj hk hI.inj, hfr.t, by rw [e1, e2 rfl]; rfl,
    eval_rcov hops hI.wf hI.cok hI.cov hfr0 (by show Covers _ _; rw [hne, hfe]; exact hcv) hm,
    ⟨h0, hv⟩, ?_⟩
  rw [hne, hfe, hX] at hev
  exact (Option.some.inj hev).symm

/-- **`pi_dom(w)`** (`13_tc.pk`) at a `∀` row or a λ-type `w` with the domain node `pd` and the frame `f`: the domain that the table holds, else its value,
which the table then gets. -/
def domM (ops : AtomOps) (k : Nat) (w : T2) (pd f : Nat) : M Nat := fun s =>
  match assoc w s.c.t.dom with
  | some d => .ok (d, s)
  | none =>
    match eval ops false k pd f s with
    | .ok (d, s1) => .ok (d, setT (fun t => { t with dom := (w, d) :: t.dom }) s1)
    | .error e => .error e

/-- The table of the domains is not a table of L1. -/
theorem putDom_ok {env : Env} {s : State} {t : St} {w : T2} {d : Nat} (hI : Inv s) (hT : TRel env s t) (h : DomRow s w d) :
    Inv (setT (fun t => { t with dom := (w, d) :: t.dom }) s) ∧ s.Le (setT (fun t => { t with dom := (w, d) :: t.dom }) s) ∧
      TRel env (setT (fun t => { t with dom := (w, d) :: t.dom }) s) t := by
  obtain ⟨hle, hwf⟩ := hI.wf.setC { s.c with t := { s.c.t with dom := (w, d) :: s.c.t.dom } } (fun _ _ h => h) (fun _ _ h => h)
  have hc : (setT (fun t => { t with dom := (w, d) :: t.dom }) s).COK := by
    have hc := hI.cok
    refine ⟨fun p hp => (hc.ev p hp).mono hI.wf hle, fun p hp => (hc.lc p hp).mono hI.wf hle,
      fun p hp => (hc.cval p hp).mono hI.wf hle, fun p hp => (hc.org p hp).mono hI.wf hle,
      fun p hp => (hc.orgT p hp).mono hI.wf hle (hc.org p hp), fun p hp => (hc.evS p hp).mono hle, fun p hp => ?_, hc.orgE⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.mono hI.wf hle
    · exact (hc.dom p hp).mono hI.wf hle
  have hP := absP_setT (fun t => { t with dom := (w, d) :: t.dom }) s
  exact ⟨⟨hwf, hc, hI.inj, hI.wcc, hI.w, hI.red, hI.unf, hI.ty.setT _ rfl rfl rfl, hI.cov.setT hI.wf _,
    hI.fixC_setT _ rfl, hI.fixW_setT _ rfl⟩, hle,
    ⟨by rw [hP]; exact hT.wcc, by rw [hP]; exact hT.w, by rw [hP]; exact hT.red, by rw [absOrg_setT]; exact hT.org, hT.burn,
      fun p hp' => by rw [absV_setT]; exact hT.dred p hp', fun p hp' => by rw [absV_setT, absV_setT]; exact hT.unf p hp', hT.ct,
      (hT.ty.setT _ rfl rfl rfl).st rfl rfl rfl⟩⟩

/-- **The domain of a `∀` row or a λ-type** against its L1 value. -/
theorem sim_domP {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {k : Nat} {w : T2} {pd pb fe : Nat} {e : Expr}
    {fr : Frame} {X : Val} (hcv : Covers e fr.slots) (hX : NM.eval e fr = some X) :
    Sim env tr (fun s => domKids s w = some (pd, pb, fe) ∧ NR s pd e ∧ FR s fe fr) (K.lift (domM ops k w pd fe))
      (Pure.pure X : NM.M St Val) VR := by
  intro s t hI hs hT
  obtain ⟨hkd, hn, hf⟩ := hs
  unfold K.lift domM
  cases ha : assoc w s.c.t.dom with
  | some d =>
    dsimp only
    refine fun _ => ⟨hI, .refl _, X, t, rfl, hT, rfl, ?_⟩
    obtain ⟨hd, pd', pb', f', h1, -, -, h4⟩ := hI.cok.dom _ (assoc_mem ha)
    rw [hkd] at h1
    simp only [Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl, rfl⟩ := h1
    rw [hn.2, hf.2, hX] at h4
    exact ⟨hd, (Option.some.inj h4).symm⟩
  | none =>
    dsimp only
    have h0 := sim_evalP (env := env) (tr := tr) hops hk (k := k) (n := pd) (fe := fe) hcv hX s t hI ⟨hn, hf⟩ hT
    unfold K.lift at h0
    cases hm : eval ops false k pd fe s with
    | error e => trivial
    | ok p =>
      obtain ⟨d, s1⟩ := p
      rw [hm] at h0
      dsimp only at h0 ⊢
      intro hag
      obtain ⟨hI1, hle1, X', t', e1, hT1, hcl, hv⟩ := h0 hag
      obtain ⟨rfl, rfl⟩ : X = X' ∧ t = t' := by
        injection e1 with e1 e2
        exact ⟨e1, e2⟩
      have hn1 := hn.mono hI.wf hle1
      have hf1 := hf.mono hI.wf hle1
      obtain ⟨hI2, hle2, hT2⟩ := putDom_ok hI1 hT1 (w := w) (d := d)
        ⟨hv.1, pd, pb, fe, domKids_le hle1 hkd, hn1.1, get_of_lt hf1.1, by rw [hn1.2, hf1.2, hX, hv.2]⟩
      exact ⟨hI2, hle1.trans hle2, X, t, rfl, hT2, hcl, hv.mono hI1.wf hle2⟩

/-- **`fresh(FVD(f), d)`**: the variable of a binder opened under the frame `f`. -/
def freshF (f d : Nat) : M Nat := fun s => fresh2 (fvdOf s f) d s

theorem sim_fresh {f d : Nat} {fr : Frame} {D : Val} (hD : D.vd ≤ vds fr.slots) :
    Sim env tr (fun s => FR s f fr ∧ VR s d D) (K.lift (freshF f d))
      (Pure.pure (fresh (vds fr.slots) D) : NM.M St Val) VR := by
  refine Sim.lift fun s v s' hI hs hm => ?_
  obtain ⟨⟨hf, hfe⟩, hd, hde⟩ := hs
  have hm' : fresh2 (fvdOf s f) d s = .ok (v, s') := hm
  have hfv : fvdOf s f = vds fr.slots := by unfold fvdOf; rw [hfe]
  obtain ⟨hle, hwf, hc, hat, hv, -⟩ := fresh2_spec hI.wf hd hm'
  refine ⟨hle, hwf, hI.cok.mono hI.wf hle hc, hat ▸ hI.inj, by rw [hc], by rw [hc],
    hI.cov.plain hI.wf hle (fresh2_plain hm'), hv, ?_⟩
  rw [fresh2_eq hI.wf hd (by rw [hde, hfv]; exact hD) hm', hde, hfv]

/-- **`fr_open(n, f, x)`**: the frame of the node `n` under `f` extended by `x`. -/
theorem sim_frOpen {fe n x : Nat} {e : Expr} {fr : Frame} {X : Val} :
    Sim env tr (fun s => NR s n e ∧ FR s fe fr ∧ VR s x X) (K.lift (frMake fe n [x]))
      (Pure.pure (trimFor e ⟨fr.inst, X :: fr.slots⟩) : NM.M St Frame) FR := by
  refine Sim.lift fun s f s1 hI hp h => ?_
  obtain ⟨⟨hn, hne⟩, ⟨hf, hfe⟩, hx, hxe⟩ := hp
  obtain ⟨en, hen⟩ := get_of_lt hn
  obtain ⟨fr0, hfr0⟩ := get_of_lt hf
  obtain ⟨hle, hwf1, ⟨fr', hf'⟩, hv1, hF⟩ := frMake_spec hI.wf hen hfr0 (fun y hy => by
    obtain rfl := List.mem_singleton.mp hy; exact hx.2) h
  have hc := frMake_c h
  refine ⟨hle, hwf1, hI.cok.mono hI.wf hle hc, frMake_atoms h ▸ hI.inj, by rw [hc], by rw [hc],
    hI.cov.plain hI.wf hle (Plain.of_vals hv1), lt_of_get hf', ?_⟩
  rw [hF, hne, hfe, ← hxe]
  rfl

/-- An operation of the atom stores (a level service). -/
def atomM (f : Atoms → Except Err (Nat × Atoms)) : M Nat := fun s =>
  match f s.atoms with
  | .ok (l', a') => .ok (l', { s with atoms := a' })
  | .error e => .error e

/-- An operation of the atom stores that extends them and keeps them hash-consed, against a
pure L1 value. -/
theorem sim_atom {f : Atoms → Except Err (Nat × Atoms)} {pre : State → Prop} {b : β}
    {R : State → Nat → β → Prop}
    (h : ∀ s l' a', Inv s → pre s → f s.atoms = .ok (l', a') →
      s.atoms.Ext a' ∧ a'.Inj ∧ R { s with atoms := a' } l' b) :
    Sim env tr pre (K.lift (atomM f)) (Pure.pure b : NM.M St β) R := by
  refine Sim.lift fun s l s' hI hp hm => ?_
  unfold atomM at hm
  split at hm
  · rename_i l2 a' hf
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hm)
    obtain ⟨hx, hinj, hr⟩ := h s _ a' hI hp hf
    obtain ⟨hle, hwf⟩ := hI.wf.setAtoms hx
    exact ⟨hle, hwf, hI.cok.mono hI.wf hle rfl, hinj, rfl, rfl,
      hI.cov.plain hI.wf hle (Plain.of_vals rfl), hr⟩
  · exact nomatch hm

/-- `intern(V_SORT, l)`. -/
theorem sim_internSort {l : Nat} {u : Level} :
    Sim env tr (fun s => LvR s l u) (K.lift (internV (.sort l)))
      (Pure.pure (Val.sort u) : NM.M St Val) VR := by
  refine Sim.lift fun s v s' hI hp hm => ?_
  obtain ⟨hle, hwf, hv0, hv, habs⟩ := internV_abs hI.wf (r := .sort l) hp.1
    (fun hh => nomatch hh) hm
  have hc := internV_c hm
  exact ⟨hle, hwf, hI.cok.mono hI.wf hle hc, internV_atoms hm ▸ hI.inj, by rw [hc], by rw [hc],
    hI.cov.plain hI.wf hle (internV_plain rfl hm), ⟨hv0, hv⟩, by
      rw [habs]; simp only [absRow]; rw [hp.2]⟩

/-! ## The level service of inference, and the type of a sort node -/

/-- **The level constructors inference uses** (`lv_mk(L_SUCC, l, 0)`, `lv_mk(L_IMAX, a, b)` of
`02_lvl.pk`): parameters, like `AtomOps`. -/
structure LvlOps where
  succ : Atoms → Nat → Except Err (Nat × Atoms)
  imax : Atoms → Nat → Nat → Except Err (Nat × Atoms)

/-- Their contract: the id of exactly `Level.succ` / `Level.imax` (no normalisation) in a grown
store that stays hash-consed. -/
structure LvlOps.OK (lo : LvlOps) : Prop where
  succ : ∀ (a a' : Atoms) (l l' : Nat), l < a.nl → lo.succ a l = .ok (l', a') →
    a.Ext a' ∧ l' < a'.nl ∧ a'.lvl l' = .succ (a.lvl l)
  imax : ∀ (a a' : Atoms) (l1 l2 l' : Nat), l1 < a.nl → l2 < a.nl →
    lo.imax a l1 l2 = .ok (l', a') →
    a.Ext a' ∧ l' < a'.nl ∧ a'.lvl l' = .imax (a.lvl l1) (a.lvl l2)
  succInj : ∀ (a a' : Atoms) (l l' : Nat), a.Inj → lo.succ a l = .ok (l', a') → a'.Inj
  imaxInj : ∀ (a a' : Atoms) (l1 l2 l' : Nat), a.Inj → lo.imax a l1 l2 = .ok (l', a') → a'.Inj

/-- **The type of a sort node under a frame** (`13_tc.pk:537-541`): `linst` at the frame's
instance, the successor level, the sort row. -/
def sortTy2 (ops : AtomOps) (lo : LvlOps) (n fe : Nat) : K Nat :=
  K.read (fun s => (nodeRow s n, s.frames[fe]?)) >>= fun q =>
    match q.1, q.2 with
    | some (.sort l), some fr =>
      K.lift (atomM fun a => ops.linst a l fr.inst) >>= fun l1 =>
        K.lift (atomM fun a => lo.succ a l1) >>= fun l2 => K.lift (internV (.sort l2))
    | _, _ => K.fail .internal

/-- **The sort leaf satisfies `Leaf2.OK.sort`.** -/
theorem sim_sortTy {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {lo : LvlOps}
    (hlo : lo.OK) (n fe : Nat) (u : Level) (fr : Frame) :
    Sim env tr (fun s => NR s n (.sort u) ∧ FR s fe fr) (sortTy2 ops lo n fe)
      (Pure.pure (Val.sort (.succ (u.subst fr.inst.ps fr.inst.us))) : NM.M St Val) VR := by
  unfold sortTy2
  refine Sim.readL fun s0 hI0 ⟨hn, hf⟩ => ?_
  obtain ⟨en, hen⟩ := get_of_lt hn.1
  obtain ⟨fr0, hfr0⟩ := get_of_lt hf.1
  have hrow : nodeRow s0 n = some en.row := by simp [nodeRow, hen]
  have habs := absN_eq (a := s0.atoms) (hI0.wf.nodes.kids n en hen) hen
  rw [hn.2] at habs
  dsimp only
  rw [hrow, hfr0]
  cases hr : en.row with
  | sort l =>
    rw [hr] at habs
    obtain rfl : u = s0.atoms.lvl l := Expr.sort.inj habs
    dsimp only
    have hl : l < s0.atoms.nl := by
      have := hI0.wf.nodes.atoms n en hen; rw [hr] at this; exact this
    have hin := (hI0.wf.frames fe fr0 hfr0).1
    have hfi : fr.inst = s0.atoms.inst fr0.inst := by rw [← hf.2, absF_of hfr0]
    refine Sim.bindLF (b := (s0.atoms.lvl l).subst fr.inst.ps fr.inst.us) (R := LvR)
      (sim_atom fun s l' a' hI hs hm => ?_) fun l1 s1 hI1 hle1 hl1 => ?_
    · subst hs
      obtain ⟨hx, h1, h2⟩ := hops.linst _ _ _ _ _ hl hin hm
      exact ⟨hx, hk.linst _ _ _ _ _ hI.inj hm, h1, by rw [h2, hfi]⟩
    refine Sim.bindLF (b := Level.succ ((s0.atoms.lvl l).subst fr.inst.ps fr.inst.us))
      (R := LvR) (sim_atom fun s l' a' hI hs hm => ?_) fun l2 s2 hI2 hle2 hl2 => ?_
    · subst hs
      obtain ⟨hx, h1, h2⟩ := hlo.succ _ _ _ _ hl1.1 hm
      exact ⟨hx, hlo.succInj _ _ _ _ hI.inj hm, h1, by rw [h2, hl1.2]⟩
    exact sim_internSort.pre (by rintro s - rfl; exact hl2)
  | _ => exact Sim.fail

/-! ## `ensure_sort` on a type of inference -/

/-- `ensure_sort` against the full grade's `ensureSortS`. -/
theorem sim_ensureSortV {O : OracleS St} {n : Nat} {wh2 : Nat → K Nat}
    (hwh : RedSim env tr wh2 (whnfS (Policy.trace tr) O env n)) (t : Nat) (T : Val) :
    Sim env tr (fun s => VR s t T) (ensureSort2 wh2 t)
      (ensureSortS (whnfS (Policy.trace tr) O env n) (.val T)) LvR := by
  unfold ensureSort2
  refine Sim.readL fun s0 hI0 hp0 => ?_
  have hS : ensureSortS (whnfS (Policy.trace tr) O env n) (.val T) =
      (whnfS (Policy.trace tr) O env n T >>= fun w =>
        match w with
        | .sort u => pure u
        | _ => M.fail) := rfl
  cases hr : rowD s0 t with
  | sort l =>
    obtain ⟨rfl, hl⟩ := hp0.sort hI0 hr
    refine Sim.stepS (mS' := Pure.pure (s0.atoms.lvl l)) (fun s t' _ _ _ => ?_) ?_
    · rw [hS]
      show M.bind (whnfS _ O env n (.sort _)) _ t' = _
      unfold M.bind
      rw [whnfS_fix (.inl rfl)]
    · exact Sim.pure (by rintro s hI rfl; exact ⟨hl, rfl⟩)
  | pi n f => exact Sim.fail
  | _ =>
    all_goals
      rw [hS]
      refine Sim.bind ((hwh t T).pre (by rintro s hI rfl; exact hp0)) fun w W => ?_
      refine Sim.readL fun s1 hI1 ⟨hw, _⟩ => ?_
      cases hr1 : rowD s1 w with
      | sort l =>
        obtain ⟨rfl, hl⟩ := hw.sort hI1 hr1
        exact Sim.pure (by rintro s hI rfl; exact ⟨hl, rfl⟩)
      | _ => exact Sim.fail

/-- **`ensure_sort` on a type of inference**: a λ-type is no sort. -/
def ensureSortT2 (wh2 : Nat → K Nat) : T2 → K Nat
  | .val t => ensureSort2 wh2 t
  | .lamTy _ _ => K.fail .internal

theorem sim_ensureSortT {O : OracleS St} {n : Nat} {wh2 : Nat → K Nat}
    (hwh : RedSim env tr wh2 (whnfS (Policy.trace tr) O env n)) (T : T2) (X : TVal) :
    Sim env tr (fun s => TR s T X) (ensureSortT2 wh2 T)
      (ensureSortS (whnfS (Policy.trace tr) O env n) X) LvR := by
  cases T with
  | lamTy n f => exact Sim.fail
  | val t =>
    refine Sim.fix fun s0 hI0 hp0 => ?_
    obtain ⟨h1, rfl⟩ := hp0
    exact (sim_ensureSortV hwh t (absV s0 t)).pre (by rintro s hI rfl; exact ⟨h1, rfl⟩)

/-! ## Binders -/

/-- A walk that types a node under a frame simulates L1's (which also takes the node's value,
and ignores it). -/
def InfSim (env : Env) (tr : Nat → Option Snap) (inf2 : Nat → Nat → K T2)
    (infS : Expr → Frame → Val → NM.M St TVal) : Prop :=
  ∀ n f e fr X, Covers e fr.slots →
    Sim env tr (fun s => NR s n e ∧ FR s f fr) (inf2 n f) (infS e fr X) TR

/-- **The `N_PI` arm of `infer`** (`13_tc.pk:575-586`), under the frame `f` of the node:
domain and body are typed and must be sorts; the body under `fr_open(b, f, fresh(FVD(f), d))`
with `d` the value of the domain. -/
def inferPi2 (ops : AtomOps) (lo : LvlOps) (k : Nat) (wh2 : Nat → K Nat)
    (inf2 : Nat → Nat → K T2) (dn bn f : Nat) : K T2 :=
  K.snap >>= fun _ =>
    (inf2 dn f >>= ensureSortT2 wh2) >>= fun u1 =>
      K.lift (eval ops false k dn f) >>= fun d =>
        K.lift (freshF f d) >>= fun x =>
          K.lift (frMake f bn [x]) >>= fun f2 =>
            K.snap >>= fun _ =>
              (inf2 bn f2 >>= ensureSortT2 wh2) >>= fun u2 =>
                K.lift (atomM fun a => lo.imax a u1 u2) >>= fun l =>
                  K.lift (internV (.sort l)) >>= fun v => pure (.val v)

/-- **The `N_LAM` arm of `infer`** (`13_tc.pk:566-574`): the type is the λ-type of the node
over its frame. -/
def inferLam2 (ops : AtomOps) (k : Nat) (wh2 : Nat → K Nat) (inf2 : Nat → Nat → K T2)
    (n dn bn f : Nat) : K T2 :=
  K.snap >>= fun _ =>
    (inf2 dn f >>= ensureSortT2 wh2) >>= fun _ =>
      K.lift (eval ops false k dn f) >>= fun d =>
        K.lift (freshF f d) >>= fun x =>
          K.lift (frMake f bn [x]) >>= fun f2 =>
            K.snap >>= fun _ => inf2 bn f2 >>= fun _ => pure (.lamTy n f)

/-- What both binder rules share: the domain evaluates, and the body under the variable. -/
theorem binder_evals {s : State} (hI : Inv s) {dn bn : Nat} {ty b e : Expr} {inst : Inst}
    {slots : List Val} (hnd : NR s dn ty) (hnb : NR s bn b)
    (hd : ∀ i, ty.hasLooseBVar i = true → e.hasLooseBVar i = true)
    (hb : ∀ i, b.hasLooseBVar (i + 1) = true → e.hasLooseBVar i = true)
    (hcv : Covers e slots) :
    ∃ dom body, Covers ty slots ∧ NM.eval ty ⟨inst, slots⟩ = some dom ∧
      Covers b (fresh (vds slots) dom :: slots) ∧
      NM.eval b (trimFor b ⟨inst, fresh (vds slots) dom :: slots⟩) = some body := by
  have hFty : ty.hasFvar = false := by rw [← hnd.2]; exact absN_noFvar hI.wf.nodes dn
  have hFb : b.hasFvar = false := by rw [← hnb.2]; exact absN_noFvar hI.wf.nodes bn
  have hcd : Covers ty slots := hcv.mono hd
  obtain ⟨dom, hdom⟩ := eval_total (fr := ⟨inst, slots⟩) hcd hFty
  have hcb : Covers b (fresh (vds slots) dom :: slots) := Covers.cons hb hcv rfl
  obtain ⟨body, hbody⟩ := eval_total (fr := trimFor b ⟨inst, fresh (vds slots) dom :: slots⟩)
    (trimFor_covers hcb) hFb
  exact ⟨dom, body, hcd, hdom, hcb, hbody⟩

/-- **The `N_PI` arm is L1's `inferPiS`.** -/
theorem sim_inferPi {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {lo : LvlOps}
    (hlo : lo.OK) {O : OracleS St} {m k : Nat} {wh2 : Nat → K Nat}
    (hwh : RedSim env tr wh2 (whnfS (Policy.trace tr) O env m)) {inf2 : Nat → Nat → K T2}
    {infS : Expr → Frame → Val → NM.M St TVal} (hinf : InfSim env tr inf2 infS)
    {dn bn f : Nat} {ty b : Expr} {inst : Inst} {slots : List Val}
    (hcv : Covers (.forallE ty b) slots) :
    Sim env tr (fun s => NR s dn ty ∧ NR s bn b ∧ FR s f ⟨inst, slots⟩)
      (inferPi2 ops lo k wh2 inf2 dn bn f)
      (inferPiS (rcS (Policy.trace tr)) (whnfS (Policy.trace tr) O env m) infS ty b inst slots)
      TR := by
  refine Sim.fix fun s0 hI0 ⟨hnd, hnb, hf⟩ => ?_
  obtain ⟨dom, body, hcd, hdom, hcb, hbody⟩ := binder_evals (inst := inst) hI0 hnd hnb
    (fun i hi => by simp [Expr.hasLooseBVar, hi]) (fun i hi => by simp [Expr.hasLooseBVar, hi])
    hcv
  have hvd := eval_vd hdom
  unfold inferPi2 inferPiS
  rw [hdom]
  dsimp only
  rw [hbody]
  dsimp only
  refine Sim.bindF sim_snap fun _ _ s1 hI1 hle1 _ => ?_
  refine Sim.bindF (Sim.bind ((hinf dn f ty ⟨inst, slots⟩ dom hcd).pre (by
    rintro s - rfl; exact ⟨hnd.mono hI0.wf hle1, hf.mono hI0.wf hle1⟩)) fun T X =>
      (sim_ensureSortT hwh T X).pre fun s _ hp => hp.1) fun u1 U1 s2 hI2 hle2 hu1 => ?_
  have hle02 := hle1.trans hle2
  refine Sim.bindLF (b := dom) (R := VR) ((sim_evalP hops hk hcd hdom).pre (by
    rintro s - rfl; exact ⟨hnd.mono hI0.wf hle02, hf.mono hI0.wf hle02⟩))
    fun d s3 hI3 hle3 hd => ?_
  have hle03 := hle02.trans hle3
  refine Sim.bindLF (b := fresh (vds slots) dom) (R := VR)
    ((sim_fresh (fr := ⟨inst, slots⟩) hvd).pre (by
      rintro s - rfl; exact ⟨hf.mono hI0.wf hle03, hd⟩)) fun x s4 hI4 hle4 hx => ?_
  have hle04 := hle03.trans hle4
  refine Sim.bindLF (b := trimFor b ⟨inst, fresh (vds slots) dom :: slots⟩) (R := FR)
    ((sim_frOpen (fr := ⟨inst, slots⟩)).pre (by
      rintro s - rfl; exact ⟨hnb.mono hI0.wf hle04, hf.mono hI0.wf hle04, hx⟩))
    fun f2 s5 hI5 hle5 hf2 => ?_
  have hle05 := hle04.trans hle5
  refine Sim.bindF sim_snap fun _ _ s6 hI6 hle6 _ => ?_
  refine Sim.bindF (Sim.bind ((hinf bn f2 b _ body (trimFor_covers hcb)).pre (by
    rintro s - rfl; exact ⟨hnb.mono hI0.wf (hle05.trans hle6), hf2.mono hI5.wf hle6⟩))
    fun T X => (sim_ensureSortT hwh T X).pre fun s _ hp => hp.1)
    fun u2 U2 s7 hI7 hle7 hu2 => ?_
  have hu1' : LvR s7 u1 U1 := hu1.mono (hle3.trans (hle4.trans (hle5.trans (hle6.trans hle7))))
  refine Sim.bindLF (b := Level.imax U1 U2) (R := LvR) (sim_atom fun s l' a' hI hs hm => ?_)
    fun l s8 hI8 hle8 hl => ?_
  · subst hs
    obtain ⟨hx', h1, h2⟩ := hlo.imax _ _ _ _ _ hu1'.1 hu2.1 hm
    exact ⟨hx', hlo.imaxInj _ _ _ _ _ hI.inj hm, h1, by rw [h2, hu1'.2, hu2.2]⟩
  refine Sim.bindLF (b := Val.sort (.imax U1 U2)) (R := VR)
    (sim_internSort.pre (by rintro s - rfl; exact hl)) fun v s9 hI9 hle9 hv => ?_
  exact Sim.pure (by rintro s - rfl; exact ⟨hv.1, congrArg TVal.val hv.2⟩)

/-- **The `N_LAM` arm is L1's `inferLamS`**: the type is the λ-type of the node `n`. -/
theorem sim_inferLam {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {O : OracleS St}
    {m k : Nat} {wh2 : Nat → K Nat}
    (hwh : RedSim env tr wh2 (whnfS (Policy.trace tr) O env m)) {inf2 : Nat → Nat → K T2}
    {infS : Expr → Frame → Val → NM.M St TVal} (hinf : InfSim env tr inf2 infS)
    {n dn bn f : Nat} {ty b : Expr} {inst : Inst} {slots : List Val}
    (hcv : Covers (.lam ty b) slots) :
    Sim env tr (fun s => NR s n (.lam ty b) ∧ NR s dn ty ∧ NR s bn b ∧ FR s f ⟨inst, slots⟩)
      (inferLam2 ops k wh2 inf2 n dn bn f)
      (inferLamS (rcS (Policy.trace tr)) (whnfS (Policy.trace tr) O env m) infS ty b inst slots)
      TR := by
  refine Sim.fix fun s0 hI0 ⟨hn, hnd, hnb, hf⟩ => ?_
  obtain ⟨dom, body, hcd, hdom, hcb, hbody⟩ := binder_evals (inst := inst) hI0 hnd hnb
    (fun i hi => by simp [Expr.hasLooseBVar, hi]) (fun i hi => by simp [Expr.hasLooseBVar, hi])
    hcv
  have hvd := eval_vd hdom
  unfold inferLam2 inferLamS
  rw [hdom]
  dsimp only
  rw [hbody]
  dsimp only
  refine Sim.bindF sim_snap fun _ _ s1 hI1 hle1 _ => ?_
  refine Sim.bindF (Sim.bind ((hinf dn f ty ⟨inst, slots⟩ dom hcd).pre (by
    rintro s - rfl; exact ⟨hnd.mono hI0.wf hle1, hf.mono hI0.wf hle1⟩)) fun T X =>
      (sim_ensureSortT hwh T X).pre fun s _ hp => hp.1) fun u1 U1 s2 hI2 hle2 hu1 => ?_
  have hle02 := hle1.trans hle2
  refine Sim.bindLF (b := dom) (R := VR) ((sim_evalP hops hk hcd hdom).pre (by
    rintro s - rfl; exact ⟨hnd.mono hI0.wf hle02, hf.mono hI0.wf hle02⟩))
    fun d s3 hI3 hle3 hd => ?_
  have hle03 := hle02.trans hle3
  refine Sim.bindLF (b := fresh (vds slots) dom) (R := VR)
    ((sim_fresh (fr := ⟨inst, slots⟩) hvd).pre (by
      rintro s - rfl; exact ⟨hf.mono hI0.wf hle03, hd⟩)) fun x s4 hI4 hle4 hx => ?_
  have hle04 := hle03.trans hle4
  refine Sim.bindLF (b := trimFor b ⟨inst, fresh (vds slots) dom :: slots⟩) (R := FR)
    ((sim_frOpen (fr := ⟨inst, slots⟩)).pre (by
      rintro s - rfl; exact ⟨hnb.mono hI0.wf hle04, hf.mono hI0.wf hle04, hx⟩))
    fun f2 s5 hI5 hle5 hf2 => ?_
  have hle05 := hle04.trans hle5
  refine Sim.bindF sim_snap fun _ _ s6 hI6 hle6 _ => ?_
  refine Sim.bindF ((hinf bn f2 b _ body (trimFor_covers hcb)).pre (by
    rintro s - rfl; exact ⟨hnb.mono hI0.wf (hle05.trans hle6), hf2.mono hI5.wf hle6⟩))
    fun _ _ s7 hI7 hle7 _ => ?_
  have hle07 := (hle05.trans hle6).trans hle7
  refine Sim.pure ?_
  rintro s - rfl
  refine ⟨⟨(hn.mono hI0.wf hle07).1, (hf.mono hI0.wf hle07).1, ?_⟩, ?_⟩
  · show Covers _ _
    rw [(hn.mono hI0.wf hle07).2, (hf.mono hI0.wf hle07).2]
    exact hcv
  show lamTyOf _ _ = _
  rw [(hn.mono hI0.wf hle07).2, (hf.mono hI0.wf hle07).2]
  rfl

/-! ## `let` -/

/-- A check of a subject's type against a type simulates L1's, whatever the subject (L1's
`checkS` does not read it; `check_lam` of `13_tc.pk:308` takes its depth and does not read it
either). -/
def ChkSim (env : Env) (tr : Nat → Option Snap) (chk2 : T2 → Nat → K Bool)
    (chkS : Val → TVal → Val → NM.M St Bool) : Prop :=
  ∀ Ta A x Tx X, Sim env tr (fun s => TR s Ta Tx ∧ VR s A X) (chk2 Ta A)
    (chkS x Tx X) fun _ r r' => r' = r

/-- **The `N_LET` arm of `infer`** (`13_tc.pk:593-606`): the type must be a sort, the value's
type is checked against the value of the type, and the body is typed under the frame opened
with the VALUE. -/
def inferLet2 (ops : AtomOps) (k : Nat) (wh2 : Nat → K Nat) (inf2 : Nat → Nat → K T2)
    (chk2 : T2 → Nat → K Bool) (tn vn bn f : Nat) : K T2 :=
  K.snap >>= fun _ => K.snap >>= fun _ =>
    (inf2 tn f >>= ensureSortT2 wh2) >>= fun _ =>
      inf2 vn f >>= fun Tx =>
        K.lift (eval ops false k tn f) >>= fun A =>
          chk2 Tx A >>= fun r =>
            match r with
            | true =>
              K.lift (eval ops false k vn f) >>= fun x =>
                K.lift (frMake f bn [x]) >>= fun f2 => K.snap >>= fun _ => inf2 bn f2
            | false => K.fail .internal

/-- **The `N_LET` arm is L1's `inferLetS`.** -/
theorem sim_inferLet {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {O : OracleS St}
    {m k : Nat} {wh2 : Nat → K Nat}
    (hwh : RedSim env tr wh2 (whnfS (Policy.trace tr) O env m)) {inf2 : Nat → Nat → K T2}
    {infS : Expr → Frame → Val → NM.M St TVal} (hinf : InfSim env tr inf2 infS)
    {chk2 : T2 → Nat → K Bool} {chkS : Val → TVal → Val → NM.M St Bool}
    (hchk : ChkSim env tr chk2 chkS)
    {tn vn bn f : Nat} {ty v b : Expr} {inst : Inst} {slots : List Val}
    (hcv : Covers (.letE ty v b) slots) :
    Sim env tr (fun s => NR s tn ty ∧ NR s vn v ∧ NR s bn b ∧ FR s f ⟨inst, slots⟩)
      (inferLet2 ops k wh2 inf2 chk2 tn vn bn f)
      (inferLetS (rcS (Policy.trace tr)) (whnfS (Policy.trace tr) O env m) infS chkS ty v b
        inst slots) TR := by
  refine Sim.fix fun s0 hI0 ⟨hnt, hnv, hnb, hf⟩ => ?_
  have hFty : ty.hasFvar = false := by rw [← hnt.2]; exact absN_noFvar hI0.wf.nodes tn
  have hFv : v.hasFvar = false := by rw [← hnv.2]; exact absN_noFvar hI0.wf.nodes vn
  have hFb : b.hasFvar = false := by rw [← hnb.2]; exact absN_noFvar hI0.wf.nodes bn
  have hct : Covers ty slots := hcv.mono fun i hi => by simp [Expr.hasLooseBVar, hi]
  have hcvv : Covers v slots := hcv.mono fun i hi => by simp [Expr.hasLooseBVar, hi]
  obtain ⟨A, hA⟩ := eval_total (fr := ⟨inst, slots⟩) hct hFty
  obtain ⟨X, hX⟩ := eval_total (fr := ⟨inst, slots⟩) hcvv hFv
  unfold inferLet2 inferLetS
  rw [hX, hA]
  dsimp only
  refine Sim.bindF sim_snap fun _ _ s1 hI1 hle1 _ => ?_
  refine Sim.bindF sim_snap fun _ _ s2 hI2 hle2 _ => ?_
  have hle02 := hle1.trans hle2
  refine Sim.bindF (Sim.bind ((hinf tn f ty ⟨inst, slots⟩ A hct).pre (by
    rintro s - rfl; exact ⟨hnt.mono hI0.wf hle02, hf.mono hI0.wf hle02⟩)) fun T Y =>
      (sim_ensureSortT hwh T Y).pre fun s _ hp => hp.1) fun _ _ s3 hI3 hle3 _ => ?_
  have hle03 := hle02.trans hle3
  refine Sim.bindF ((hinf vn f v ⟨inst, slots⟩ X hcvv).pre (by
    rintro s - rfl; exact ⟨hnv.mono hI0.wf hle03, hf.mono hI0.wf hle03⟩))
    fun Tx TX s4 hI4 hle4 hTx => ?_
  have hle04 := hle03.trans hle4
  refine Sim.bindLF (b := A) (R := VR) ((sim_evalP hops hk hct hA).pre (by
    rintro s - rfl; exact ⟨hnt.mono hI0.wf hle04, hf.mono hI0.wf hle04⟩))
    fun a s5 hI5 hle5 ha => ?_
  have hle05 := hle04.trans hle5
  refine Sim.bindF ((hchk Tx a X TX A).pre (by
    rintro s - rfl
    exact ⟨hTx.mono hI4.wf hle5, ha⟩))
    fun r r' s6 hI6 hle6 hr => ?_
  subst hr
  have hle06 := hle05.trans hle6
  cases r' with
  | false => exact Sim.fail
  | true =>
    dsimp only
    refine Sim.bindLF (b := X) (R := VR) ((sim_evalP hops hk hcvv hX).pre (by
      rintro s - rfl; exact ⟨hnv.mono hI0.wf hle06, hf.mono hI0.wf hle06⟩))
      fun x s7 hI7 hle7 hx => ?_
    have hle07 := hle06.trans hle7
    have hXd : X.isDummy = false := by
      rw [← hx.2]; exact hI7.wf.absV_ne_dummy hx.1.1 hx.1.2
    have hcb : Covers b (X :: slots) :=
      Covers.cons (fun i hi => by simp [Expr.hasLooseBVar, hi]) hcv hXd
    obtain ⟨body, hbody⟩ := eval_total (fr := trimFor b ⟨inst, X :: slots⟩)
      (trimFor_covers hcb) hFb
    rw [hbody]
    dsimp only
    refine Sim.bindLF (b := trimFor b ⟨inst, X :: slots⟩) (R := FR)
      ((sim_frOpen (fr := ⟨inst, slots⟩)).pre (by
        rintro s - rfl
        exact ⟨hnb.mono hI0.wf hle07, hf.mono hI0.wf hle07, hx⟩))
      fun f2 s8 hI8 hle8 hf2 => ?_
    refine Sim.bindF sim_snap fun _ _ s9 hI9 hle9 _ => ?_
    exact (hinf bn f2 b _ body (trimFor_covers hcb)).pre (by
      rintro s - rfl
      exact ⟨hnb.mono hI0.wf ((hle07.trans hle8).trans hle9), hf2.mono hI8.wf hle9⟩)

end

end NM.L2

#print axioms NM.L2.sim_sortTy
#print axioms NM.L2.sim_inferPi
#print axioms NM.L2.sim_inferLam
#print axioms NM.L2.sim_inferLet
