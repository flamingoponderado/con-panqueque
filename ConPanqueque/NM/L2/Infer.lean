import ConPanqueque.NM.L2.TyTab
import ConPanqueque.NM.L2.Core

/-!
# NM/L2/Infer: inference on the flat stores (first part of U5)

* `Sim.evalL`: the non-writing `eval` against a pure L1 `eval` whose result the L1 side
  matches on.
* `sim_memoTyf`, `sim_memoTyio`, `sim_memoChk`: the memo rule for the three type tables.
* `inferNode2`: **the shell of `infer(n, env, 1)`** (`nm-pancake/src/13_tc.pk:528-554,615`): a
  bound variable and a constant are typed as values, a sort and a literal by the leaf service
  `Leaf2`, every other node through `tyf` at the key `(fr_for(env, n), n)` with the step run
  under the trimmed frame.  `sim_inferNode`: it is L1's `inferNodeS` with the memo at
  `nodeKey`, for every value walk `infp2` and step `step2` that simulate L1's, from a frame that
  covers the node (`Covers`: the `eval`s of both sides then return, `L2/Cov`).

* `inferIONode2`, `sim_inferIONode`: the same for the cheap grade (`infer(n, env, 0)`,
  `inferIONodeS`, memo `tyio`).

The steps (`nodeStepS`, `nodeStepIOS`: binders, `let`, application walk, projection), the value
walks (`inferPS`, `inferIOS`), `check` and the readers are the rest of U5.
-/

namespace NM.L2
open ConLeche

section
variable {env : Env} {tr : Nat → Option Snap} {γ δ : Type}

/-- **The non-writing `eval` against a pure L1 `eval`** that the L1 side matches on: the rest
runs with the id of the value. -/
theorem Sim.evalL {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {k n fe : Nat} {e : Expr}
    {fr : Frame} {pre : State → Prop} {f2 : Nat → K γ} {mS : Option Val → NM.M St δ}
    {Q : State → γ → δ → Prop} (hp : ∀ s, Inv s → pre s → NR s n e ∧ FR s fe fr)
    (hcv : Covers e fr.slots)
    (h : ∀ v X, NM.eval e fr = some X →
      Sim env tr (fun s1 => VR s1 v X ∧ ∃ s0, Inv s0 ∧ pre s0 ∧ s0.Le s1) (f2 v) (mS (some X)) Q) :
    Sim env tr pre (K.lift (eval ops false k n fe) >>= f2) (mS (NM.eval e fr)) Q := by
  refine Sim.bindL (b := ()) (R := fun s v _ => ∃ X, VR s v X ∧ NM.eval e fr = some X)
    (Sim.lift fun s v s' hI hs hm => ?_) fun v => ?_
  · obtain ⟨⟨hn, hne⟩, hf, hfe⟩ := hp s hI hs
    obtain ⟨fr0, hfr0⟩ := get_of_lt hf
    obtain ⟨hle, hwf, hc, h0, hv, hev, hfr⟩ := eval_sim hops hI.wf hI.cok hfr0 hm
    obtain ⟨more, e1, e2, -⟩ := hfr.org
    exact ⟨hle, hwf, hc, hfr.inj hk hI.inj, hfr.t, by rw [e1, e2 rfl]; rfl,
      eval_rcov hops hI.wf hI.cok hI.cov hfr0 (by show Covers _ _; rw [hne, hfe]; exact hcv) hm,
      _, ⟨⟨h0, hv⟩, rfl⟩,
      by rw [← hne, ← hfe]; exact hev⟩
  · refine Sim.fix fun s1 hI1 ⟨⟨X, hX, hev⟩, s0, hI0, hp0, hle⟩ => ?_
    rw [hev]
    exact (h v X hev).pre (by rintro s hI rfl; exact ⟨hX, s0, hI0, hp0, hle⟩)

/-- A type with its origin, related; the origin belongs to the type (`PT`). -/
def TPR (s : State) (p : T2 × Pend2) (X : TVal × Pend) : Prop :=
  TR s p.1 X.1 ∧ PR s p.2 X.2 ∧ PT s p.1 p.2

theorem TPR.mono {s s' : State} {p : T2 × Pend2} {X : TVal × Pend} (hwf : s.WF) (hle : s.Le s')
    (h : TPR s p X) : TPR s' p X :=
  ⟨h.1.mono hwf hle, h.2.1.mono hwf hle, h.2.2.mono hwf hle h.1.1 h.2.1.1⟩

/-- **The memo rule of the full type table.** -/
theorem sim_memoTyf {pre : State → Prop} {k : TKey} {x : Val} {c2 : K (T2 × Pend2)}
    {cS : NM.M St (TVal × Pend)} (hp : ∀ s, Inv s → pre s → KR s k x)
    (hmono : ∀ s s', Inv s → s.Le s' → pre s → pre s') (hc : Sim env tr pre c2 cS TPR) :
    Sim env tr pre (memoF2 (getTyf2 k) (putTyf2 k) c2)
      (memoF (getTyf x) (putTyf (Policy.trace tr) x) cS) TPR := by
  unfold memoF2 memoF memo2 memo
  refine Sim.bind (sim_getTyf.pre hp) fun o o' =>
    Sim.fix fun s1 hI1 ⟨⟨ho, hval⟩, s0, hI0, hp0, hle⟩ => ?_
  subst ho
  have hp1 := hmono s0 s1 hI0 hle hp0
  have hk1 := hp s1 hI1 hp1
  cases o with
  | some r =>
    exact Sim.pure (by rintro s hI rfl; exact ⟨⟨(hval r rfl).1, rfl⟩, ⟨(hval r rfl).2.1, rfl⟩, (hval r rfl).2.2⟩)
  | none =>
    refine Sim.bind (R := TPR) (Sim.bind (hc.pre (by rintro s hI rfl; exact hp1)) fun r R => ?_) fun r R => ?_
    · refine Sim.bind (sim_getTyf.pre (by
        rintro s hI ⟨-, s', hI', rfl, hle'⟩
        exact hk1.mono hI'.wf hle')) fun q q' => ?_
      refine Sim.pure ?_
      rintro s hI ⟨⟨rfl, hq⟩, s', hI', ⟨hr, -⟩, hle'⟩
      cases q with
      | none => exact hr.mono hI'.wf hle'
      | some x => exact ⟨⟨(hq x rfl).1, rfl⟩, ⟨(hq x rfl).2.1, rfl⟩, (hq x rfl).2.2⟩
    refine Sim.bind (sim_putTyf.pre (by
      rintro s hI ⟨hr, s', hI', rfl, hle'⟩
      exact ⟨hk1.mono hI'.wf hle', hr.1, hr.2.1, hr.2.2⟩)) fun _ _ => ?_
    exact Sim.pure (by rintro s hI ⟨-, s', hI', ⟨hr, -⟩, hle'⟩; exact hr.mono hI'.wf hle')

/-- **The memo rule of the cheap type table.** -/
theorem sim_memoTyio {pre : State → Prop} {k : TKey} {x : Val} {c2 : K Nat}
    {cS : NM.M St Val} (hp : ∀ s, Inv s → pre s → KR s k x)
    (hmono : ∀ s s', Inv s → s.Le s' → pre s → pre s') (hc : Sim env tr pre c2 cS VR) :
    Sim env tr pre (memo2 (getTyio2 k) (putTyio2 k) c2)
      (memo (getTyio x) (putTyio (Policy.trace tr) x) cS) VR := by
  unfold memo2 memo
  refine Sim.bind (sim_getTyio.pre hp) fun o o' =>
    Sim.fix fun s1 hI1 ⟨⟨ho, hval⟩, s0, hI0, hp0, hle⟩ => ?_
  subst ho
  have hp1 := hmono s0 s1 hI0 hle hp0
  have hk1 := hp s1 hI1 hp1
  cases o with
  | some r => exact Sim.pure (by rintro s hI rfl; exact ⟨hval r rfl, rfl⟩)
  | none =>
    refine Sim.bind (hc.pre (by rintro s hI rfl; exact hp1)) fun r R => ?_
    refine Sim.bind (sim_putTyio.pre (by
      rintro s hI ⟨hr, s', hI', rfl, hle'⟩
      exact ⟨hk1.mono hI'.wf hle', hr⟩)) fun _ _ => ?_
    exact Sim.pure (by rintro s hI ⟨-, s', hI', ⟨hr, -⟩, hle'⟩; exact hr.mono hI'.wf hle')

/-- **The memo rule of the verdicts of `check_lam`.** -/
theorem sim_memoChk {pre : State → Prop} {n f w : Nat} {L A : Val} {c2 : K Bool}
    {cS : NM.M St Bool} (hp : ∀ s, Inv s → pre s → KR s (.node n f) L ∧ VR s w A)
    (hmono : ∀ s s', Inv s → s.Le s' → pre s → pre s')
    (hc : Sim env tr pre c2 cS fun _ r r' => r' = r) :
    Sim env tr pre (memo2 (getChk2 n f w) (putChk2 n f w) c2)
      (memo (getChk L A) (putChk (Policy.trace tr) L A) cS) fun _ r r' => r' = r := by
  unfold memo2 memo
  refine Sim.bind (sim_getChk.pre hp) fun o o' =>
    Sim.fix fun s1 hI1 ⟨ho, s0, hI0, hp0, hle⟩ => ?_
  subst ho
  have hp1 := hmono s0 s1 hI0 hle hp0
  have hk1 := hp s1 hI1 hp1
  cases o' with
  | some r => exact Sim.pure fun _ _ _ => rfl
  | none =>
    refine Sim.bind (hc.pre (by rintro s hI rfl; exact hp1)) fun r r' => ?_
    refine Sim.fix fun s2 hI2 ⟨hr, s', hI', hs', hle'⟩ => ?_
    subst hr
    subst hs'
    refine Sim.bind (sim_putChk.pre (by
      rintro s hI rfl
      exact ⟨hk1.1.mono hI'.wf hle', hk1.2.mono hI'.wf hle'⟩)) fun _ _ => ?_
    exact Sim.pure fun _ _ _ => rfl

/-! ## The shell of the node walk -/

/-- **The leaves of the node walk that need the level store and the literal types**: the type
of a sort node under a frame (`linst`, `lv_mk(L_SUCC, …)`, `intern(V_SORT, …)`) and the type of
a literal node (`nat_type`, `str_type`, `bytes_type`). -/
structure Leaf2 where
  sortTy : Nat → Nat → K Nat
  litTy : Nat → K Nat

/-- The contract of the leaves. -/
structure Leaf2.OK (lf : Leaf2) (env : Env) (tr : Nat → Option Snap) : Prop where
  sort : ∀ (n fe : Nat) (u : Level) (fr : Frame),
    Sim env tr (fun s => NR s n (.sort u) ∧ FR s fe fr) (lf.sortTy n fe)
      (Pure.pure (Val.sort (.succ (u.subst fr.inst.ps fr.inst.us))) : NM.M St Val) VR
  lit : ∀ (n : Nat) (l : Literal),
    Sim env tr (fun s => NR s n (.lit l)) (lf.litTy n) (M.lift (litType env l)) VR

/-- **`infer(n, env, 1)` up to the step**: the leaf cases, else the type memo at the node's key
(`T_TYT` at `(fr_for(env, n), n)`) around the step under the trimmed frame. -/
def inferNode2 (ops : AtomOps) (lf : Leaf2) (k : Nat) (infp2 : Nat → K (T2 × Pend2))
    (step2 : Nat → Nat → K (T2 × Pend2)) (n fe : Nat) : K (T2 × Pend2) :=
  K.read (fun s => (nodeRow s n, frLookup s fe)) >>= fun q =>
    match q.1 with
    | some (.bvar i) => if q.2 i = 0 then K.fail .loose else infp2 (q.2 i)
    | some (.const _ _) => K.lift (eval ops false k n fe) >>= infp2
    | some (.sort _) => lf.sortTy n fe >>= fun v => pure (.val v, none)
    | some (.lit _ _) => lf.litTy n >>= fun v => pure (.val v, none)
    | some _ =>
      K.lift (frFor fe n) >>= fun f =>
        memoF2 (getTyf2 (.node n f)) (putTyf2 (.node n f)) (step2 n f)
    | none => K.fail .internal

theorem noOg_lift_val (o : Option Val) :
    (noOg (M.lift (o.map TVal.val)) : NM.M St (TVal × Pend)) =
      M.lift o >>= fun v => pure (TVal.val v, none) := by
  cases o <;> rfl

/-- **The shell of the node walk is L1's `inferNodeS`** with the memo `tyf` at `nodeKey`. -/
theorem sim_inferNode {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {lf : Leaf2}
    (hlf : lf.OK env tr) {k : Nat} {infp2 : Nat → K (T2 × Pend2)}
    {infpS : Val → NM.M St (TVal × Pend)} {step2 : Nat → Nat → K (T2 × Pend2)}
    {stepS : Expr → Frame → NM.M St (TVal × Pend)}
    (hinfp : ∀ v X, Sim env tr (fun s => VR s v X) (infp2 v) (infpS X) TPR)
    (hstep : ∀ n f e fr, Covers e fr.slots →
      Sim env tr (fun s => NR s n e ∧ FR s f fr) (step2 n f) (stepS e fr) TPR)
    (n fe : Nat) (e : Expr) (fr : Frame) (hcv : Covers e fr.slots) :
    Sim env tr (fun s => NR s n e ∧ FR s fe fr) (inferNode2 ops lf k infp2 step2 n fe)
      (inferNodeS env infpS (fun k c => memoF (getTyf k) (putTyf (Policy.trace tr) k) c) stepS
        e fr) TPR := by
  unfold inferNode2
  refine Sim.readL fun s0 hI0 ⟨hn, hf⟩ => ?_
  obtain ⟨en, hen⟩ := get_of_lt hn.1
  obtain ⟨fr0, hfr0⟩ := get_of_lt hf.1
  have hrow : nodeRow s0 n = some en.row := by simp [nodeRow, hen]
  have habs := absN_eq (a := s0.atoms) (hI0.wf.nodes.kids n en hen) hen
  rw [hn.2] at habs
  have hpre : ∀ s, Inv s → s = s0 → NR s n e ∧ FR s fe fr := by
    rintro s - rfl; exact ⟨hn, hf⟩
  -- a node typed through the memo at its key
  have keyed : inferNodeS env infpS (fun k c => memoF (getTyf k) (putTyf (Policy.trace tr) k) c)
        stepS e fr = memoF (getTyf (nodeKey e fr)) (putTyf (Policy.trace tr) (nodeKey e fr))
          (stepS e (trimFor e fr)) →
      Sim env tr (fun s => s = s0)
        (K.lift (frFor fe n) >>= fun f =>
          memoF2 (getTyf2 (.node n f)) (putTyf2 (.node n f)) (step2 n f))
        (inferNodeS env infpS (fun k c => memoF (getTyf k) (putTyf (Policy.trace tr) k) c) stepS
          e fr) TPR := by
    intro heq
    rw [heq]
    refine Sim.bindL (b := trimFor e fr) (R := FR) (sim_frFor.pre hpre) fun f => ?_
    refine (sim_memoTyf (pre := fun s => NR s n e ∧ FR s f (trimFor e fr))
      (fun s _ hp => KR.node hp.1 hp.2)
      (fun s s' hI hle hp => ⟨hp.1.mono hI.wf hle, hp.2.mono hI.wf hle⟩)
      (hstep n f e (trimFor e fr) (trimFor_covers hcv))).pre ?_
    rintro s hI ⟨hfr, s', hI', rfl, hle⟩
    exact ⟨hn.mono hI'.wf hle, hfr⟩
  rw [hrow]
  cases hr : en.row with
  | bvar i =>
    rw [hr] at habs
    obtain rfl : e = .bvar i := habs
    dsimp only
    have hl := lookup_sim hI0.wf hfr0 i
    rw [hf.2] at hl
    have hev : NM.eval (.bvar i) fr = fr.lookup i := by rw [NM.eval]
    show Sim env tr _ _ (match NM.eval (.bvar i) fr with
      | some v => infpS v
      | none => M.fail) TPR
    rw [hev, hl]
    split
    · exact Sim.fail
    · rename_i hne
      exact (hinfp _ _).pre (by
        rintro s - rfl
        exact ⟨⟨Nat.pos_of_ne_zero hne, frLookup_lt hI0.wf hfr0 i⟩, rfl⟩)
  | const c ls =>
    rw [hr] at habs
    obtain rfl : e = .const (s0.atoms.name c) (s0.atoms.lvls ls) := habs
    dsimp only
    show Sim env tr _ _ (match NM.eval (.const (s0.atoms.name c) (s0.atoms.lvls ls)) fr with
      | some v => infpS v
      | none => M.fail) TPR
    refine Sim.evalL (mS := fun o => match o with
      | some v => infpS v
      | none => M.fail) hops hk hpre hcv fun v X _ => ?_
    exact (hinfp v X).pre fun s _ hp => hp.1
  | sort l =>
    rw [hr] at habs
    obtain rfl : e = .sort (s0.atoms.lvl l) := habs
    dsimp only
    show Sim env tr _ _ (Pure.pure (TVal.val (Val.sort
      (.succ ((s0.atoms.lvl l).subst fr.inst.ps fr.inst.us))), none)) TPR
    refine Sim.bindL (b := Val.sort (.succ ((s0.atoms.lvl l).subst fr.inst.ps fr.inst.us)))
      (R := VR) ((hlf.sort n fe _ fr).pre hpre) fun v => ?_
    exact Sim.pure fun s _ hp => ⟨⟨hp.1.1, congrArg TVal.val hp.1.2⟩, ⟨trivial, rfl⟩, trivial⟩
  | lit kd x =>
    rw [hr] at habs
    obtain rfl : e = .lit (s0.atoms.lit kd x) := habs
    dsimp only
    show Sim env tr _ _ (noOg (M.lift ((litType env (s0.atoms.lit kd x)).map TVal.val))) TPR
    rw [noOg_lift_val]
    refine Sim.bind ((hlf.lit n _).pre fun s hI hp => (hpre s hI hp).1) fun v X => ?_
    exact Sim.pure fun s _ hp => ⟨⟨hp.1.1, congrArg TVal.val hp.1.2⟩, ⟨trivial, rfl⟩, trivial⟩
  | app a b h =>
    rw [hr] at habs
    dsimp only
    exact keyed (by rw [habs]; rfl)
  | lam a b =>
    rw [hr] at habs
    dsimp only
    exact keyed (by rw [habs]; rfl)
  | pi a b =>
    rw [hr] at habs
    dsimp only
    exact keyed (by rw [habs]; rfl)
  | letE a b c =>
    rw [hr] at habs
    dsimp only
    exact keyed (by rw [habs]; rfl)
  | proj a i b =>
    rw [hr] at habs
    dsimp only
    exact keyed (by rw [habs]; rfl)

/-! ## The shell of the cheap node walk -/

/-- **`infer(n, env, 0)` up to the step**: a bound variable and a constant are typed as values;
an application and a `let` through their value under the trimmed frame; a `λ` fails; a `∀` and
a projection through `tyio` at the node's key.  (The flat engine first reads its `tyt` entry
of the cheap grade at an application or a `let`: a second cache of the value's own entry,
L2-ARCH section 8.) -/
def inferIONode2 (ops : AtomOps) (lf : Leaf2) (k : Nat) (infv2 : Nat → K Nat)
    (step2 : Nat → Nat → K Nat) (n fe : Nat) : K Nat :=
  K.read (fun s => (nodeRow s n, frLookup s fe)) >>= fun q =>
    match q.1 with
    | some (.bvar i) => if q.2 i = 0 then K.fail .loose else infv2 (q.2 i)
    | some (.const _ _) => K.lift (eval ops false k n fe) >>= infv2
    | some (.sort _) => lf.sortTy n fe
    | some (.lit _ _) => lf.litTy n
    | some (.lam _ _) => K.fail .internal
    | some (.app _ _ _) =>
      K.lift (frFor fe n) >>= fun f => K.lift (eval ops false k n f) >>= infv2
    | some (.letE _ _ _) =>
      K.lift (frFor fe n) >>= fun f => K.lift (eval ops false k n f) >>= infv2
    | some _ =>
      K.lift (frFor fe n) >>= fun f =>
        memo2 (getTyio2 (.node n f)) (putTyio2 (.node n f)) (step2 n f)
    | none => K.fail .internal

/-- **The shell of the cheap node walk is L1's `inferIONodeS`** with the memo `tyio` at
`nodeKey`. -/
theorem sim_inferIONode {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {lf : Leaf2}
    (hlf : lf.OK env tr) {k : Nat} {infv2 : Nat → K Nat} {infvS : Val → NM.M St Val}
    {step2 : Nat → Nat → K Nat} {stepS : Expr → Frame → NM.M St Val}
    (hinfv : ∀ v X, Sim env tr (fun s => VR s v X) (infv2 v) (infvS X) VR)
    (hstep : ∀ n f e fr, Covers e fr.slots →
      Sim env tr (fun s => NR s n e ∧ FR s f fr) (step2 n f) (stepS e fr) VR)
    (n fe : Nat) (e : Expr) (fr : Frame) (hcv : Covers e fr.slots) :
    Sim env tr (fun s => NR s n e ∧ FR s fe fr) (inferIONode2 ops lf k infv2 step2 n fe)
      (inferIONodeS env infvS (fun k c => memo (getTyio k) (putTyio (Policy.trace tr) k) c)
        stepS e fr) VR := by
  unfold inferIONode2
  refine Sim.readL fun s0 hI0 ⟨hn, hf⟩ => ?_
  obtain ⟨en, hen⟩ := get_of_lt hn.1
  obtain ⟨fr0, hfr0⟩ := get_of_lt hf.1
  have hrow : nodeRow s0 n = some en.row := by simp [nodeRow, hen]
  have habs := absN_eq (a := s0.atoms) (hI0.wf.nodes.kids n en hen) hen
  rw [hn.2] at habs
  have hpre : ∀ s, Inv s → s = s0 → NR s n e ∧ FR s fe fr := by
    rintro s - rfl; exact ⟨hn, hf⟩
  -- a node typed through its value under the trimmed frame
  have viaVal : inferIONodeS env infvS
        (fun k c => memo (getTyio k) (putTyio (Policy.trace tr) k) c) stepS e fr =
        (match NM.eval e (trimFor e fr) with
          | some v => infvS v
          | none => M.fail) →
      Sim env tr (fun s => s = s0)
        (K.lift (frFor fe n) >>= fun f => K.lift (eval ops false k n f) >>= infv2)
        (inferIONodeS env infvS (fun k c => memo (getTyio k) (putTyio (Policy.trace tr) k) c)
          stepS e fr) VR := by
    intro heq
    rw [heq]
    refine Sim.bindL (b := trimFor e fr) (R := FR) (sim_frFor.pre hpre) fun f => ?_
    refine Sim.evalL (mS := fun o => match o with
      | some v => infvS v
      | none => M.fail) hops hk (pre := fun s1 => FR s1 f (trimFor e fr) ∧
        ∃ s0', Inv s0' ∧ s0' = s0 ∧ s0'.Le s1) ?_ (trimFor_covers hcv) fun v X _ => ?_
    · rintro s hI ⟨hfr, s', hI', rfl, hle⟩
      exact ⟨hn.mono hI'.wf hle, hfr⟩
    · exact (hinfv v X).pre fun s _ hp => hp.1
  -- a node typed through the memo at its key
  have keyed : inferIONodeS env infvS
        (fun k c => memo (getTyio k) (putTyio (Policy.trace tr) k) c) stepS e fr =
        memo (getTyio (nodeKey e fr)) (putTyio (Policy.trace tr) (nodeKey e fr))
          (stepS e (trimFor e fr)) →
      Sim env tr (fun s => s = s0)
        (K.lift (frFor fe n) >>= fun f =>
          memo2 (getTyio2 (.node n f)) (putTyio2 (.node n f)) (step2 n f))
        (inferIONodeS env infvS (fun k c => memo (getTyio k) (putTyio (Policy.trace tr) k) c)
          stepS e fr) VR := by
    intro heq
    rw [heq]
    refine Sim.bindL (b := trimFor e fr) (R := FR) (sim_frFor.pre hpre) fun f => ?_
    refine (sim_memoTyio (pre := fun s => NR s n e ∧ FR s f (trimFor e fr))
      (fun s _ hp => KR.node hp.1 hp.2)
      (fun s s' hI hle hp => ⟨hp.1.mono hI.wf hle, hp.2.mono hI.wf hle⟩)
      (hstep n f e (trimFor e fr) (trimFor_covers hcv))).pre ?_
    rintro s hI ⟨hfr, s', hI', rfl, hle⟩
    exact ⟨hn.mono hI'.wf hle, hfr⟩
  rw [hrow]
  cases hr : en.row with
  | bvar i =>
    rw [hr] at habs
    obtain rfl : e = .bvar i := habs
    dsimp only
    have hl := lookup_sim hI0.wf hfr0 i
    rw [hf.2] at hl
    have hev : NM.eval (.bvar i) fr = fr.lookup i := by rw [NM.eval]
    show Sim env tr _ _ (match NM.eval (.bvar i) fr with
      | some v => infvS v
      | none => M.fail) VR
    rw [hev, hl]
    split
    · exact Sim.fail
    · rename_i hne
      exact (hinfv _ _).pre (by
        rintro s - rfl
        exact ⟨⟨Nat.pos_of_ne_zero hne, frLookup_lt hI0.wf hfr0 i⟩, rfl⟩)
  | const c ls =>
    rw [hr] at habs
    obtain rfl : e = .const (s0.atoms.name c) (s0.atoms.lvls ls) := habs
    dsimp only
    show Sim env tr _ _ (match NM.eval (.const (s0.atoms.name c) (s0.atoms.lvls ls)) fr with
      | some v => infvS v
      | none => M.fail) VR
    refine Sim.evalL (mS := fun o => match o with
      | some v => infvS v
      | none => M.fail) hops hk hpre hcv fun v X _ => ?_
    exact (hinfv v X).pre fun s _ hp => hp.1
  | sort l =>
    rw [hr] at habs
    obtain rfl : e = .sort (s0.atoms.lvl l) := habs
    dsimp only
    exact (hlf.sort n fe _ fr).pre hpre
  | lit kd x =>
    rw [hr] at habs
    obtain rfl : e = .lit (s0.atoms.lit kd x) := habs
    dsimp only
    exact (hlf.lit n _).pre fun s hI hp => (hpre s hI hp).1
  | lam a b => dsimp only; exact Sim.fail
  | app a b h =>
    rw [hr] at habs
    dsimp only
    exact viaVal (by rw [habs]; rfl)
  | letE a b c =>
    rw [hr] at habs
    dsimp only
    exact viaVal (by rw [habs]; rfl)
  | pi a b =>
    rw [hr] at habs
    dsimp only
    exact keyed (by rw [habs]; rfl)
  | proj a i b =>
    rw [hr] at habs
    dsimp only
    exact keyed (by rw [habs]; rfl)

end

end NM.L2

#print axioms NM.L2.sim_inferNode
#print axioms NM.L2.sim_inferIONode
#print axioms NM.L2.sim_memoTyio
#print axioms NM.L2.sim_memoChk
