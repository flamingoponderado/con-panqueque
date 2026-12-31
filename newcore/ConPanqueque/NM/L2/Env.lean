import ConPanqueque.NM.L2.Whnf
import ConPanqueque.NM.EvalTotal

/-!
# NM/L2/Env: the constant table, unfoldability and δ on the flat stores

The constant table is `State.ct` (`L2/Store`), its relation to the L1 environment is `CtOK`
(`L2/Tab`, a conjunct of `TRel`).  Here:

* `InstOps`: the instance service `inst_mk` (`02_lvl.pk:321`) as a parameter with a contract,
  like the level services of `AtomOps`; `rootFrame` = `fr_root(inst_mk(CLPS(c), us))`.
* `headArgs2`: head and arguments of a value id (`VHEAD`, the spine slice).
* `unf2` (`unfoldable`, `12_red.pk:119-127`): by the table alone.  `sim_unf`: it is
  `(deltaStep env X).isSome`, by eval-totality of stored values (`NM/EvalTotal`).
* `delta2` (`unfold`, `12_red.pk:129-147`, the part after `burn`): the column `VUNF`, else the
  writing copy of `eval` on the stored value under the root frame, written to the column.
  `sim_delta`: the body is `deltaBody`'s, the arguments the spine's, and the policy point is
  L1's `putOrgs (orgsDelta env X)` (at a `VUNF` hit nothing is written: the trace drops them).
-/

namespace NM.L2
open ConLeche

/-! ## The instance service -/

/-- `inst_mk`: the instance of a list of level-parameter names at a level-list id. -/
structure InstOps where
  instMk : Atoms → List Name → Nat → Except Err (Nat × Atoms)
  /-- the level list of the parameters `ps` at an instance (`lv_mk(L_PARAM, …)`, `linst` and
  `ll_mk` in `iota`, `12_red.pk:683-691`) -/
  lparams : Atoms → List Name → Nat → Except Err (Nat × Atoms)

/-- The contract: the id of exactly `Inst.mk'` (the identity instance for no parameter), in a
grown atom store that stays hash-consed. -/
structure InstOps.OK (io : InstOps) : Prop where
  instMk : ∀ (a a' : Atoms) (ps : List Name) (ls i : Nat), ls < a.nls →
    io.instMk a ps ls = .ok (i, a') →
    a.Ext a' ∧ i < a'.nin ∧ a'.inst i = Inst.mk' ps (a.lvls ls) ∧ (a.Inj → a'.Inj)
  lparams : ∀ (a a' : Atoms) (ps : List Name) (i l : Nat), i < a.nin →
    io.lparams a ps i = .ok (l, a') →
    a.Ext a' ∧ l < a'.nls ∧
      a'.lvls l = ps.map (fun p => Level.subst (a.inst i).ps (a.inst i).us (.param p)) ∧
      (a.Inj → a'.Inj)

/-- `fr_root(inst_mk(lps, us))`. -/
def rootFrame (io : InstOps) (ps : List Name) (ls : Nat) : M Nat := fun s =>
  match io.instMk s.atoms ps ls with
  | .ok (i, a') => internF ⟨i, []⟩ { s with atoms := a' }
  | .error e => .error e

theorem rootFrame_spec {io : InstOps} (hio : io.OK) {s s' : State} {ps : List Name} {ls f : Nat}
    (hwf : s.WF) (hc : s.COK) (hls : ls < s.atoms.nls) (h : rootFrame io ps ls s = .ok (f, s')) :
    s.Le s' ∧ s'.WF ∧ s'.COK ∧ (s.atoms.Inj → s'.atoms.Inj) ∧ s'.c = s.c ∧
      (∃ fr, s'.frames[f]? = some fr) ∧
      absF s' f = Frame.root (Inst.mk' ps (s.atoms.lvls ls)) := by
  unfold rootFrame at h
  split at h
  · rename_i i a' hi
    obtain ⟨hx, hin, hinst, hinj⟩ := hio.instMk _ _ _ _ _ hls hi
    obtain ⟨hle1, hwf1⟩ := hwf.setAtoms hx
    obtain ⟨hle2, hwf2, hf, ha, -, -⟩ :=
      internF_spec (fr := ⟨i, []⟩) hwf1 hin (fun _ hx => nomatch hx) NoTrail.nil h
    have hc2 : s'.c = s.c := internF_c (s := { s with atoms := a' }) h
    refine ⟨hle1.trans hle2, hwf2, hc.mono hwf (hle1.trans hle2) hc2, fun hj => ha ▸ hinj hj, hc2,
      ⟨_, hf⟩, ?_⟩
    rw [absF_of hf, ha]
    show Frame.mk (a'.inst i) [] = _
    rw [hinst]
    rfl
  · exact nomatch h

theorem rootFrame_vals {io : InstOps} {s s' : State} {ps : List Name} {ls f : Nat}
    (h : rootFrame io ps ls s = .ok (f, s')) : s'.vals = s.vals := by
  unfold rootFrame at h
  split at h
  · unfold internF at h
    split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); rfl
    · split at h
      · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); rfl
      · exact nomatch h
  · exact nomatch h

/-! ## Head and arguments of a value id -/

/-- `VHEAD` and the spine slice (`head_of`, `app_args`). -/
def headArgs2 (s : State) (v : Nat) : Nat × List Nat :=
  match rowD s v with
  | .app h args => (h, args)
  | _ => (v, [])

theorem headArgs_of_kind {X : Val} (h : kindV X ≠ 7) : X.headArgs = (X, []) := by
  cases X <;> first | rfl | exact absurd rfl h

theorem headArgs2_spec {s : State} {v : Nat} {X : Val} (hI : Inv s) (h : VR s v X) :
    X.headArgs = (absV s (headArgs2 s v).1, (headArgs2 s v).2.map (absV s)) ∧
      VOK s (headArgs2 s v).1 ∧ ∀ x ∈ (headArgs2 s v).2, VOK s x := by
  obtain ⟨r, hr⟩ := get_of_lt h.1.2
  have hX : X = absRow s.atoms s.nodes s.frames (absV s) r := by rw [← h.2, hI.wf.absV_eq hr]
  have hkd : kindV X = r.kind := by rw [← h.2]; exact kind_abs hI.wf hr
  have hok := hI.wf.rows v r hr
  unfold headArgs2
  rw [rowD_of hr]
  cases r with
  | app hd args =>
    obtain ⟨⟨hhd, hargs⟩, -, -⟩ := hok
    have hXa : X = .app (absV s hd) (args.map (absV s)) := hX
    exact ⟨by rw [hXa]; rfl, ⟨hhd.1, Nat.lt_trans hhd.2 h.1.2⟩,
      fun x hx => ⟨(hargs x hx).1, Nat.lt_trans (hargs x hx).2 h.1.2⟩⟩
  | _ =>
    refine ⟨?_, h.1, fun _ hx => nomatch hx⟩
    rw [headArgs_of_kind (by rw [hkd]; simp [VRec.kind]), h.2]
    rfl

theorem row_const_of_kind {r : VRec} (h : r.kind = 3) : ∃ c ls, r = .const c ls := by
  cases r <;> first | exact ⟨_, _, rfl⟩ | exact absurd h (by simp [VRec.kind])

theorem absV_const {s : State} (hwf : s.WF) {h c ls : Nat} (hr : s.vals[h]? = some (.const c ls)) :
    absV s h = .const (s.atoms.name c) (s.atoms.lvls ls) := by
  rw [hwf.absV_eq hr]; rfl

/-- The row of a value id whose value is a constant. -/
theorem row_of_const {s : State} (hI : Inv s) {h : Nat} (hh : VOK s h) {N : Name}
    {us : List Level} (he : absV s h = .const N us) :
    ∃ c ls, s.vals[h]? = some (.const c ls) ∧ s.atoms.name c = N ∧ s.atoms.lvls ls = us ∧
      ls < s.atoms.nls := by
  obtain ⟨r, hr⟩ := get_of_lt hh.2
  have hk := kind_abs hI.wf hr
  rw [he] at hk
  obtain ⟨c, ls, rfl⟩ := row_const_of_kind hk.symm
  have := absV_const hI.wf hr
  rw [he] at this
  obtain ⟨h1, h2⟩ := Val.const.inj this
  exact ⟨c, ls, hr, h1.symm, h2.symm, hI.wf.rows h _ hr⟩

/-! ## Unfoldability -/

/-- **`unfoldable`**: the head is a constant whose row is a definition with as many level
parameters as the constant has levels. -/
def unfRow (s : State) : VRec → Bool
  | .const c ls => (s.ct c).kind == 2 && (s.ct c).nlps == (s.atoms.lvls ls).length
  | _ => false

def unf2 (v : Nat) : K Bool := K.read fun s => unfRow s (rowD s (headArgs2 s v).1)

theorem unfRow_of_kind {s : State} {r : VRec} (h : r.kind ≠ 3) : unfRow s r = false := by
  cases r <;> first | rfl | exact absurd rfl h

section Sims
variable {env : Env} {tr : Nat → Option Snap}

/-- A read of the L2 state against a pure L1 value, with the table relation at hand. -/
theorem Sim.readT {α β : Type} {pre : State → Prop} {f : State → α} {b : β}
    {R : State → α → β → Prop} (h : ∀ s, Inv s → CtOK env s → pre s → R s (f s) b) :
    Sim env tr pre (K.read f) (Pure.pure b : NM.M St β) R :=
  fun _hh s t hI hp hT _ => ⟨hI, .refl _, b, t, rfl, hT, rfl, h s hI hT.ct hp⟩

theorem kindOf_eq_two {o : Option ConstantInfo} :
    kindOf o = 2 ↔ ∃ cv value hint, o = some (.defnInfo cv value hint) := by
  constructor
  · intro h
    cases o with
    | none => exact nomatch h
    | some ci => cases ci <;> first | exact ⟨_, _, _, rfl⟩ | exact nomatch h
  · rintro ⟨cv, value, hint, rfl⟩; rfl

/-- **`unfoldable` is `(deltaStep env X).isSome`.** -/
theorem sim_unf (v : Nat) (X : Val) :
    Sim env tr (fun s => VR s v X) (unf2 v) (Pure.pure () : NM.M St Unit)
      fun _ u _ => u = (deltaStep env X).isSome := by
  refine Sim.readT fun s hI hct hv => ?_
  obtain ⟨hha, hh, -⟩ := headArgs2_spec hI hv
  obtain ⟨r, hr⟩ := get_of_lt hh.2
  rw [rowD_of hr]
  have hk := kind_abs hI.wf hr
  have hiff := deltaStep_isSome_iff hct.wf X
  by_cases hk3 : r.kind = 3
  · obtain ⟨c, ls, rfl⟩ := row_const_of_kind hk3
    have hc := absV_const hI.wf hr
    rw [hc] at hha
    show ((s.ct c).kind == 2 && (s.ct c).nlps == (s.atoms.lvls ls).length) = _
    rw [Bool.eq_iff_iff, hiff, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, hct.kind c, kindOf_eq_two]
    constructor
    · rintro ⟨⟨cv, value, hint, hf⟩, hn⟩
      refine ⟨_, _, _, hha, cv, value, hint, hf, ?_⟩
      rw [← hn, (hct.defn c cv value hint hf).2.1]
    · rintro ⟨c', us', args', hha', cv, value, hint, hf, hl⟩
      rw [hha] at hha'
      obtain ⟨hc', -⟩ := Prod.mk.inj hha'
      obtain ⟨rfl, rfl⟩ := Val.const.inj hc'
      exact ⟨⟨cv, value, hint, hf⟩, by rw [(hct.defn c cv value hint hf).2.1, hl]⟩
  · rw [unfRow_of_kind hk3]
    symm
    rw [Bool.eq_false_iff]
    intro hs
    obtain ⟨c', us', args', hha', -⟩ := hiff.mp hs
    rw [hha] at hha'
    obtain ⟨hc', -⟩ := Prod.mk.inj hha'
    rw [hc'] at hk
    exact hk3 hk.symm

/-! ## δ -/

/-- The row of the column `VUNF` (`TRel.unf`). -/
def UnfOK (env : Env) (s : State) : Prop :=
  ∀ p ∈ s.c.t.unf, ∃ c us, absV s p.1 = .const c us ∧ deltaBody env c us = some (absV s p.2)

/-- A read of the L2 state with the state-only parts of the table relation at hand. -/
theorem Sim.readLT {α γ δ : Type} {pre : State → Prop} {f : State → α} {f2 : α → K γ}
    {mS : NM.M St δ} {Q : State → γ → δ → Prop}
    (h : ∀ s0, Inv s0 → pre s0 → CtOK env s0 → UnfOK env s0 →
      Sim env tr (fun s => s = s0) (f2 (f s0)) mS Q) :
    Sim env tr pre (K.read f >>= f2) mS Q := fun hh s t hI hp hT =>
  Sim.readL (pre := fun s => pre s ∧ CtOK env s ∧ UnfOK env s)
    (fun s0 hI0 hp0 => h s0 hI0 hp0.1 hp0.2.1 hp0.2.2) hh s t hI ⟨hp, hT.ct, hT.unf⟩ hT

theorem M.bind_pure_unit {σ : Type} (m : NM.M σ Unit) :
    m = (m >>= fun _ => (Pure.pure () : NM.M σ Unit)) := by
  funext st
  show m st = M.bind m (fun _ => Pure.pure ()) st
  unfold M.bind
  cases m st <;> rfl

/-- **`unfold`** after the budget tick: the head's column `VUNF`, else the evaluation of the
stored value by the writing copy of `eval` under the root frame of the instance (with L1's
policy point), written to the column; the arguments are the spine's. -/
def delta2 (ops : AtomOps) (io : InstOps) (k : Nat) (v : Nat) : K (Nat × List Nat) :=
  K.read (fun s => (headArgs2 s v, rowD s (headArgs2 s v).1,
      assoc (headArgs2 s v).1 s.c.t.unf, s.ct)) >>= fun q =>
    match q.2.1, q.2.2.1 with
    | .const _ _, some body => K.snap >>= fun _ => pure (body, q.1.2)
    | .const c ls, none =>
      K.lift (rootFrame io (q.2.2.2 c).lps ls) >>= fun fr =>
        K.hook (eval ops true k (q.2.2.2 c).val fr) >>= fun body =>
          putUnf2 q.1.1 body >>= fun _ => pure (body, q.1.2)
    | _, _ => K.fail .internal

/-- **δ on the flat stores**: `deltaBody`'s value and the spine's arguments, against L1's hook
of δ. -/
theorem sim_delta {ops : AtomOps} {io : InstOps} (hops : ops.OK) (hk : ops.KeepsInj)
    (hio : io.OK) (k v : Nat) (X B : Val) (Args : List Val)
    (hd : deltaStep env X = some (B, Args)) :
    Sim env tr (fun s => VR s v X) (delta2 ops io k v)
      (putOrgs (Policy.trace tr) (orgsDelta env X)) fun s p _ => VR s p.1 B ∧ VRs s p.2 Args := by
  unfold delta2
  refine Sim.readLT fun s0 hI0 hv hct hunf => ?_
  obtain ⟨hha, hh, hargs⟩ := headArgs2_spec hI0 hv
  unfold deltaStep at hd
  rw [hha] at hd
  obtain ⟨r, hr⟩ := get_of_lt hh.2
  have hkd := kind_abs hI0.wf hr
  have hk3 : r.kind = 3 := by
    rw [← hkd]
    generalize absV s0 (headArgs2 s0 v).1 = H at hd
    cases H <;> first | rfl | exact nomatch hd
  obtain ⟨c, ls, rfl⟩ := row_const_of_kind hk3
  have hc := absV_const hI0.wf hr
  have hls : ls < s0.atoms.nls := hI0.wf.rows _ _ hr
  rw [hc] at hd
  simp only [Option.map_eq_some_iff] at hd
  obtain ⟨B', hB, hBA⟩ := hd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hBA
  have hargs' : VRs s0 (headArgs2 s0 v).2 ((headArgs2 s0 v).2.map (absV s0)) := ⟨hargs, rfl⟩
  rw [rowD_of hr]
  cases hu : assoc (headArgs2 s0 v).1 s0.c.t.unf with
  | some body =>
    dsimp only
    refine Sim.eqS (M.bind_pure_unit _) (Sim.bind sim_snap fun _ _ => ?_)
    refine Sim.pure ?_
    rintro s hI ⟨-, s0', hI0', rfl, hle⟩
    have hm := assoc_mem hu
    obtain ⟨c', us', h1, h2⟩ := hunf _ hm
    rw [hc] at h1
    obtain ⟨rfl, rfl⟩ := Val.const.inj h1
    rw [hB] at h2
    exact ⟨VR.mono hI0'.wf hle ⟨(hI0'.unf _ hm).2, (Option.some.inj h2).symm⟩,
      hargs'.mono hI0'.wf hle⟩
  | none =>
    dsimp only
    -- the stored definition
    have hB0 := hB
    unfold deltaBody at hB
    split at hB
    · rename_i cv value hint hfind
      split at hB
      · rename_i hlen
        obtain ⟨hlps, -, hval, hvalN⟩ := hct.defn c cv value hint hfind
        have hOD : orgsDelta env X =
            orgsOf value (Frame.root (Inst.mk' cv.levelParams (s0.atoms.lvls ls))) := by
          unfold orgsDelta; rw [hha, hc]; simp only [hfind, hlen, ↓reduceIte]
        rw [hOD, hlps]
        refine Sim.bindL (b := ()) (R := fun s fr _ => (∃ frec, s.frames[fr]? = some frec) ∧
            absF s fr = Frame.root (Inst.mk' cv.levelParams (s0.atoms.lvls ls)))
          (Sim.lift fun s fr s' hI hs hm => ?_) fun fr => ?_
        · subst hs
          obtain ⟨hle, hwf', hc', hinj, hceq, hf, hF⟩ := rootFrame_spec hio hI.wf hI.cok hls hm
          exact ⟨hle, hwf', hc', hinj hI.inj, by rw [hceq], by rw [hceq],
            hI.cov.plain hI.wf hle (Plain.of_vals (rootFrame_vals hm)), hf, hF⟩
        · refine Sim.fix fun s1 hI1 ⟨⟨⟨frec, hfrec⟩, hF⟩, s0', hI0', hs, hle01⟩ => ?_
          subst hs
          refine Sim.eqS (M.bind_pure_unit _) (Sim.bind (R := fun s body _ => VR s body B')
            (sim_hook hk (wr := true) fun s body s' hI hs hm => ?_) fun body _ => ?_)
          · subst hs
            obtain ⟨hle, hwf', hc', hb0, hb, hev, hfr⟩ := eval_sim hops hI.wf hI.cok hfrec hm
            have hcov' := eval_rcov hops hI.wf hI.cok hI.cov hfrec (by
              show Covers _ _
              rw [absN_le hI0'.wf hle01 hval, hvalN]
              exact Covers.of_closed (defn_value_closed hct.wf hfind) _) hm
            rw [absN_le hI0'.wf hle01 hval, hvalN, hF] at hev hfr
            rw [hB] at hev
            exact ⟨hwf', hc', hcov', hfr, ⟨hb0, hb⟩, (Option.some.inj hev).symm⟩
          · refine Sim.bindL (b := ()) ((sim_putUnf (c := s0'.atoms.name c)
              (us := s0'.atoms.lvls ls)).pre ?_) fun _ => Sim.pure ?_
            · rintro s hI ⟨hbody, s1', hI1', rfl, hle12⟩
              have hle02 := hle01.trans hle12
              exact ⟨hh.mono hle02, hbody.1, by rw [absV_le' hI0'.wf hle02 hh.2]; exact hc,
                by rw [hbody.2]; exact hB0⟩
            · rintro s hI ⟨-, s2, hI2, ⟨hbody, s1', hI1', rfl, hle12⟩, hle23⟩
              exact ⟨hbody.mono hI2.wf hle23,
                hargs'.mono hI0'.wf ((hle01.trans hle12).trans hle23)⟩
      · exact nomatch hB
    · exact nomatch hB

end Sims

end NM.L2

#print axioms NM.L2.sim_unf
#print axioms NM.L2.sim_delta
