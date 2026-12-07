import ConPanqueque.Bridge.ScratchFold

/-! # The pool's fold, bridged to con-leche

con-ron's check phase is a pool (`ConRon.Arena.PooledAccepts`, `Bridge/Checker/Pooled.lean`): the stream's
index is built once, the state frozen, and every worker folds `checkJobList` over the positions it claimed from
one shared counter, in increasing order.  Its single assumption about the pool (`ParallelAll`, con-ron's
`Capstone.lean`) is that the workers' position lists cover every record, each list increasing, each fold
accepting.  This file is the same shape for the port's fold.

**The port's job.**  The port's environment is the sequential index the fold pushes record by record (the
Pancake memory holds `C.fe` as one name ↦ block table; it has no frozen layer with first-counter views), so a
worker does not read a prebuilt index: it walks every record in stream order, and

* at a position it claimed, it runs the fold's own bracketed step (`checkDeclStepB`, the sequential fold's
  step, verified as before);
* at a position another worker claimed, a value record (definition, theorem, opaque) is only *installed*: its
  constant pushed at a fresh name, without its check (`installValue`; the record's check is the claimer's);
  every other record (inductive, quotient, axiom) is checked as at a claimed position;
* an answer other than "mine"/"not mine" stops the walk (the positions after it are claimed by others).

`checkJobsGo` is that walk, with the answers as a list (the `k`-th answer is position `k`'s).  Since the walk
visits positions in increasing order, a worker's claimed positions are increasing by construction; nothing is
assumed about a position being claimed once.

**Why it is sound.**  At a position `k` whose prefix con-leche accepts, the walk's index is the prefix's
environment: a checked record pushes what con-leche's `checkDecl` pushes (`step_valueB`), and an installed one
pushes the record's own constant, which is what con-leche's `checkDecl` pushes when it accepts the record
(`KernelPushes`) — and it does accept it, since the prefix one longer is accepted.  So a claimed position's
check is con-leche's step there (`jobs_procOK`: `ProcOK`).  Over the workers, coverage gives every prefix by
induction in fold order — con-ron's `pooled_foldP` with the worker step "the claimed position's prefix one
longer" (`pool_prefix`) — so the whole stream is accepted (`pool_bridge`).
-/

open ConLeche ConRon.Arena ConRon.Bridge

namespace ConPanqueque.Bridge

set_option autoImplicit false

/-! ## The walk -/

/-- The records a worker installs at a position another worker claimed: definitions, theorems, opaques. -/
def isInst : IDeclaration → Bool
  | .defnDecl .. => true
  | .thmDecl .. => true
  | .opaqueDecl .. => true
  | _ => false

/-- The caches flushed and the memos emptied (the step's own opening). -/
def instPrep : AM Unit :=
  flushCaches >>= fun _ => (get : AM AState) >>= fun s' => set { s' with memos := Memos.empty }

/-- **Install a value record without checking its value**: con-ron's front door `checkConstantVal` (the name
fresh, the guards, the type a type), the value's syntactic guards for a definition, then the record's
constant pushed — everything the record's check does except the value's typing.  What it pushes is
well formed in the environment by these checks alone, so the index invariant crosses an install whatever
the rest of the stream is (`install_seqOK`). -/
def installCore (fe : IFEnv) : IDeclaration → AM IFEnv
  | .defnDecl cv v hint => checkConstantVal .verified fe cv true false false >>= fun _ =>
      valueGuards fe cv v >>= fun _ => pure (fe.push (.defnInfo cv v hint))
  | .thmDecl cv _ => checkConstantVal .verified fe cv false false false >>= fun _ =>
      pure (fe.push (.thmInfo cv))
  | .opaqueDecl cv _ => checkConstantVal .verified fe cv false true false >>= fun _ =>
      pure (fe.push (.axiomInfo cv))
  | _ => ConRon.Arena.fail (.internal "install: not a value record")

/-- The install: the caches flushed and the memos emptied, then `installCore`. -/
def installValue (fe : IFEnv) (d : IDeclaration) : AM IFEnv := instPrep >>= fun _ => installCore fe d

/-- **One position of a worker's walk**: claimed (`b`), the fold's bracketed step; not claimed, a value record
installed and any other record checked. -/
def jobStep (mode : CheckMode) (pins : List INatOpPinSet) (b : Bool) (fe : IFEnv) (d : IDeclaration) :
    AM IFEnv :=
  if !b && isInst d then requireOff >>= fun _ => installValue fe d
  else checkDeclStepB mode pins fe d

/-- **A worker's walk** over the records, with its claim answers in stream order: `1` claimed, `0` claimed by
another worker, anything else stop. -/
def checkJobsGo (mode : CheckMode) (pins : List INatOpPinSet) :
    List Nat → IFEnv → List IDeclaration → AM IFEnv
  | _, fe, [] => pure fe
  | [], fe, _ :: _ => pure fe
  | a :: as, fe, d :: ds =>
    if a = 0 ∨ a = 1 then jobStep mode pins (a == 1) fe d >>= fun fe' => checkJobsGo mode pins as fe' ds
    else pure fe

/-- A worker's walk from the driver's start index (`checkDeclsPureB`'s start). -/
def checkJobsPure (mode : CheckMode) (pins : List INatOpPinSet) (as : List Nat) (ds : List IDeclaration) :
    AM IFEnv := do
  checkJobsGo mode pins as (← mkIFEnvLits IEnv.empty) ds

/-- **Position `k` is claimed** by the worker whose answers are `as`: answered `1` there, and the walk did not
stop before it. -/
def Claimed (as : List Nat) (k : Nat) : Prop :=
  as[k]? = some 1 ∧ ∀ j < k, as[j]? = some 0 ∨ as[j]? = some 1

/-- The prefix predicate the pool proves position by position: con-ron's `PrefixOK`, with the names so far
distinct. -/
def PrefixP (pinsP : List NatOpPinSet) (dsP : List Declaration) (k : Nat) : Prop :=
  PrefixOK pinsP dsP k ∧ ((ConLeche.Cached.recsConsts (dsP.take k)).map (·.name)).Nodup

/-- **What a worker's accepted walk gives, at con-leche's level**: at each position it claimed, every prefix up
to that position accepted makes the prefix one longer accepted. -/
def ProcOK (pinsP : List NatOpPinSet) (dsP : List Declaration) (as : List Nat) : Prop :=
  ∀ k < dsP.length, Claimed as k → (∀ j ≤ k, PrefixP pinsP dsP j) → PrefixP pinsP dsP (k + 1)

/-! ## The install, against con-leche -/

theorem instPrep_run (s : AState) :
    instPrep s = .ok ((), { s with caches := Caches.empty, memos := Memos.empty }) := by
  simp [instPrep, flushCaches, get, getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set, bind,
    StateT.bind, Except.bind, pure, StateT.pure, Except.pure]

/-- The invariant between records at the flushed state: con-ron's `FoldOK`. -/
theorem seqOK_prep {env : Env} {fe : IFEnv} {s : AState} (h : SeqOK env fe s) :
    FoldOK env fe { s with caches := Caches.empty, memos := Memos.empty } :=
  SeqOK.fold ⟨⟨h.state.wf⟩, h.pins.mono (Ext.refl _) rfl, h.ienv.mono (Ext.refl _), h.envWF,
    h.tblShape, h.persPins.mono rfl, h.coh, h.gate⟩ rfl

/-- The invariant at an extended index, from `StepOK` there and a state's own invariant. -/
theorem seqOK_of_step {env env' : Env} {fe fe' : IFEnv} {s : AState} (hst : StepOK env fe s) (hck : CheckOK false env' fe' s)
    (htb : ∀ t ∈ fe.env.tables, IProjTableOK t) (hpp : PersPins s) : SeqOK env fe s :=
  ⟨hck.state, hck.pins, hst.ienv, hst.envWF, htb, hpp, hst.coh, hst.gate⟩

theorem push_tables (fe : IFEnv) (ci : IConstantInfo) : (fe.push ci).env.tables = fe.env.tables := by
  unfold IFEnv.push; dsimp only; split <;> rfl

/-- **An install keeps the invariant**: what it pushes is con-leche's step's push (`declConstants`), well formed
in the extended environment by the front door's and the value guards' checks. -/
theorem install_seqOK {env : Env} {fe fe' : IFEnv} {s s' : AState} {pd : IDeclaration} {d : Declaration}
    (hok : SeqOK env fe s) (hd : Frontend.denoteDecl s.store pd = some d)
    (hrun : installValue fe pd s = .ok (fe', s')) :
    Ext s.store s'.store ∧ s'.pins = s.pins ∧
      SeqOK (env.pushDelta (declConstants d) (declTables d)) fe' s' := by
  have hok0 := seqOK_prep hok
  obtain ⟨u0, s1, g0, r0⟩ := AM.bind_ok hrun
  rw [instPrep_run] at g0
  simp only [Except.ok.injEq, Prod.mk.injEq] at g0
  obtain ⟨-, rfl⟩ := g0
  generalize hs0 : ({ s with caches := Caches.empty, memos := Memos.empty } : AState) = s0 at hok0 r0
  have hst0 : s0.store = s.store ∧ s0.pins = s.pins := by subst hs0; exact ⟨rfl, rfl⟩
  clear hrun
  cases pd with
  | defnDecl cv v hint =>
    simp only [Frontend.denoteDecl] at hd
    cases h1 : Frontend.denoteCV s.store cv <;> cases h2 : denoteE s.store v <;> rw [h1, h2] at hd <;>
      simp at hd
    rename_i c x
    subst hd
    simp only [installCore] at r0
    have hcv0 : Frontend.denoteCV s0.store cv = some c := by rw [hst0.1]; exact h1
    obtain ⟨u1, s2, g1, r1⟩ := AM.bind_ok r0
    obtain ⟨hstep1, F1, hpure1⟩ := checkConstantVal_bridge_of_fold CoreSpec.of_core hok0 hcv0 g1
    have htw := ConRon.Bridge.checkConstantVal_typeWF hpure1
    have hok1 := hok0.ofCore hstep1
    obtain ⟨u2, s3, g2, r2⟩ := AM.bind_ok r1
    have hcv1 : Frontend.denoteCV s2.store cv = some c := denoteCV_ext hcv0 hstep1.ext
    have hv1 : denoteE s2.store v = some x := denote_ext (by rw [hst0.1]; exact h2) (hstep1.ext)
    obtain ⟨hstep2, gb, gf, gl, gr⟩ := valueGuards_bridge hok1.check hcv1 hv1 g2
    have hok2 := hok1.ofCore hstep2
    obtain ⟨hfe, hs⟩ := AM.pure_ok r2
    rw [hfe, hs]
    have hx : Ext s.store s3.store := by rw [← hst0.1]; exact hstep1.ext.trans hstep2.ext
    have hci : Frontend.denoteCI s3.store (.defnInfo cv v hint) = some (.defnInfo c x hint) := by
      simp only [Frontend.denoteCI, denoteCV_ext hcv1 hstep2.ext, denote_ext hv1 hstep2.ext]
    have hstep := hok2.toStepOK.push hok2.check.state hci (htw.shape _ rfl)
      (constWF_defnInfo htw.cons gf gl (ConLeche.Expr.constsResolve_mono gr) gb)
    refine ⟨hx, by rw [hstep2.pins, hstep1.pins, hst0.2], ?_⟩
    exact seqOK_of_step hstep hok2.check (fun t ht => hok.tblShape t (push_tables fe _ ▸ ht))
      (hok.persPins.mono (by rw [hstep2.pins, hstep1.pins, hst0.2]))
  | thmDecl cv v =>
    simp only [Frontend.denoteDecl] at hd
    cases h1 : Frontend.denoteCV s.store cv <;> cases h2 : denoteE s.store v <;> rw [h1, h2] at hd <;>
      simp at hd
    rename_i c x
    subst hd
    simp only [installCore] at r0
    have hcv0 : Frontend.denoteCV s0.store cv = some c := by rw [hst0.1]; exact h1
    obtain ⟨u1, s2, g1, r1⟩ := AM.bind_ok r0
    obtain ⟨hstep1, F1, hpure1⟩ := checkConstantVal_bridge_of_fold CoreSpec.of_core hok0 hcv0 g1
    have htw := ConRon.Bridge.checkConstantVal_typeWF hpure1
    have hok1 := hok0.ofCore hstep1
    obtain ⟨hfe, hs⟩ := AM.pure_ok r1
    rw [hfe, hs]
    have hx : Ext s.store s2.store := by rw [← hst0.1]; exact hstep1.ext
    have hci : Frontend.denoteCI s2.store (.thmInfo cv) = some (.thmInfo c) := by
      simp only [Frontend.denoteCI, denoteCV_ext hcv0 hstep1.ext, Option.map_some]
    have hstep := hok1.toStepOK.push hok1.check.state hci (htw.shape _ rfl) (constWF_thmInfo htw.cons)
    refine ⟨hx, by rw [hstep1.pins, hst0.2], ?_⟩
    exact seqOK_of_step hstep hok1.check (fun t ht => hok.tblShape t (push_tables fe _ ▸ ht))
      (hok.persPins.mono (by rw [hstep1.pins, hst0.2]))
  | opaqueDecl cv v =>
    simp only [Frontend.denoteDecl] at hd
    cases h1 : Frontend.denoteCV s.store cv <;> cases h2 : denoteE s.store v <;> rw [h1, h2] at hd <;>
      simp at hd
    rename_i c x
    subst hd
    simp only [installCore] at r0
    have hcv0 : Frontend.denoteCV s0.store cv = some c := by rw [hst0.1]; exact h1
    obtain ⟨u1, s2, g1, r1⟩ := AM.bind_ok r0
    obtain ⟨hstep1, F1, hpure1⟩ := checkConstantVal_bridge_of_fold CoreSpec.of_core hok0 hcv0 g1
    have htw := ConRon.Bridge.checkConstantVal_typeWF hpure1
    have hok1 := hok0.ofCore hstep1
    obtain ⟨hfe, hs⟩ := AM.pure_ok r1
    rw [hfe, hs]
    have hx : Ext s.store s2.store := by rw [← hst0.1]; exact hstep1.ext
    have hci : Frontend.denoteCI s2.store (.axiomInfo cv) = some (.axiomInfo c) := by
      simp only [Frontend.denoteCI, denoteCV_ext hcv0 hstep1.ext, Option.map_some]
    have hstep := hok1.toStepOK.push hok1.check.state hci (htw.shape _ rfl) (constWF_axiomInfo htw.cons)
    refine ⟨hx, by rw [hstep1.pins, hst0.2], ?_⟩
    exact seqOK_of_step hstep hok1.check (fun t ht => hok.tblShape t (push_tables fe _ ▸ ht))
      (hok.persPins.mono (by rw [hstep1.pins, hst0.2]))
  | axiomDecl _ => exact absurd r0 (AM.Never.fail _ _ _ _)
  | indDecl _ _ => exact absurd r0 (AM.Never.fail _ _ _ _)
  | quotDecl _ _ => exact absurd r0 (AM.Never.fail _ _ _ _)

/-! ## A worker's walk, against con-leche -/

/-- **What a worker's state holds at position `k`**: the index invariant at the environment of the first `k`
denoted records (an install pushes what con-leche's step pushes, so this holds whatever con-leche says about the
records), the records checkable, the pins and the records denoting. -/
def WalkInv (pins : List INatOpPinSet) (pinsP : List NatOpPinSet) (ds : List IDeclaration)
    (dsP : List Declaration) (k : Nat) (fe : IFEnv) (s : AState) : Prop :=
  SeqOK (ConLeche.streamEnv (dsP.take k)) fe s ∧ (∀ pd ∈ ds, IsChecked s.store.ns pd) ∧
    PinsDenote s.store pins pinsP ∧ denoteDecls s.store ds = some dsP

theorem walkInv_ext {pins : List INatOpPinSet} {pinsP : List NatOpPinSet} {ds : List IDeclaration}
    {dsP : List Declaration} {k : Nat} {fe : IFEnv} {s s' : AState} (h : WalkInv pins pinsP ds dsP k fe s)
    (hx : Ext s.store s'.store) (hseq : SeqOK (ConLeche.streamEnv (dsP.take (k + 1))) fe s') :
    WalkInv pins pinsP ds dsP (k + 1) fe s' :=
  ⟨hseq, fun pd hp => isChecked_ext hx (h.2.1 pd hp), PinsDenote.mono hx _ _ h.2.2.1,
    Frontend.denoteDecls_ext hx _ _ h.2.2.2⟩

/-- **One position of the walk**: from the invariant at `k`, an accepted step gives the invariant at
`k + 1`; at a claimed position, also con-leche's step there. -/
theorem jobStep_inv
    {pins : List INatOpPinSet} {pinsP : List NatOpPinSet} {ds : List IDeclaration} {dsP : List Declaration}
    {k : Nat} (hk : k < ds.length) {b : Bool} {fe fe' : IFEnv} {s s' : AState}
    (hinv : WalkInv pins pinsP ds dsP k fe s)
    (hrun : jobStep .verified pins b fe ds[k] s = .ok (fe', s')) :
    WalkInv pins pinsP ds dsP (k + 1) fe' s' ∧
      (b = true → (∀ j ≤ k, PrefixP pinsP dsP j) → PrefixP pinsP dsP (k + 1)) := by
  obtain ⟨hok, hval, hpins, hden⟩ := hinv
  obtain ⟨hlen, hget⟩ := denoteDecls_getElem hden
  obtain ⟨hltP, hdk⟩ := hget k hk
  have hstream : ConLeche.streamEnv (dsP.take (k + 1)) =
      (ConLeche.streamEnv (dsP.take k)).pushDelta (declConstants dsP[k]) (declTables dsP[k]) := by
    rw [take_succ_eq hltP]
    show List.foldl _ _ _ = _
    rw [List.foldl_append]
    rfl
  unfold jobStep at hrun
  by_cases hb : (!b && isInst ds[k]) = true
  · rw [if_pos hb] at hrun
    obtain ⟨u0, s0, h0, k0⟩ := AM.bind_ok hrun
    obtain ⟨-, e0⟩ := requireOff_ok h0
    rw [e0] at k0
    obtain ⟨hx, -, hseq⟩ := install_seqOK hok hdk k0
    refine ⟨⟨by rw [hstream]; exact hseq, fun pd h => isChecked_ext hx (hval pd h), PinsDenote.mono hx _ _ hpins,
      Frontend.denoteDecls_ext hx _ _ hden⟩, fun hbt => ?_⟩
    subst hbt; simp at hb
  · rw [if_neg hb] at hrun
    obtain ⟨hout, hseq⟩ := step_valueB CoreSpec.of_core Inductives.indSpec_of_bridge hok hpins hdk
      (hval _ (List.getElem_mem hk)) hrun
    refine ⟨⟨by rw [hstream]; exact hseq, fun pd h => isChecked_ext hout.ext (hval pd h),
      PinsDenote.mono hout.ext _ _ hpins, Frontend.denoteDecls_ext hout.ext _ _ hden⟩, fun _ hall => ?_⟩
    obtain ⟨env', F, hF⟩ := hout.run
    obtain ⟨hP, hnd⟩ := hall k (Nat.le_refl _)
    exact PrefixOK.step (kernelPushes pinsP) hltP hP hF hnd

/-- **The walk from position `k`**: every position it claimed is con-leche's step there. -/
theorem jobs_walk
    {pins : List INatOpPinSet} {pinsP : List NatOpPinSet} {ds : List IDeclaration} {dsP : List Declaration}
    (as : List Nat) :
    ∀ m k (fe fe' : IFEnv) (s s' : AState), ds.length - k = m → k ≤ ds.length →
      WalkInv pins pinsP ds dsP k fe s →
      checkJobsGo .verified pins (as.drop k) fe (ds.drop k) s = .ok (fe', s') →
      ∀ j, k ≤ j → j < ds.length → as[j]? = some 1 → (∀ i, k ≤ i → i < j → as[i]? = some 0 ∨ as[i]? = some 1) →
        (∀ i ≤ j, PrefixP pinsP dsP i) → PrefixP pinsP dsP (j + 1) := by
  intro m
  induction m with
  | zero => intro k _ _ _ _ hm _ _ _ j hkj hj; omega
  | succ m ih =>
    intro k fe fe' s s' hm hk hinv hrun j hkj hj haj hbefore hall
    have hlt : k < ds.length := by omega
    rw [List.drop_eq_getElem_cons hlt] at hrun
    cases hak : as[k]? with
    | none =>
      exfalso
      have : as.length ≤ k := by simpa using hak
      have : as[j]? = none := List.getElem?_eq_none (by omega)
      rw [this] at haj; exact nomatch haj
    | some a =>
      have hdrop : as.drop k = a :: as.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hak).1]
        rw [(List.getElem?_eq_some_iff.mp hak).2]
      rw [hdrop] at hrun
      simp only [checkJobsGo] at hrun
      by_cases ha : a = 0 ∨ a = 1
      · rw [if_pos ha] at hrun
        obtain ⟨fe1, s1, h1, h2⟩ := AM.bind_ok hrun
        obtain ⟨hinv1, hclaim⟩ := jobStep_inv hlt hinv h1
        rcases Nat.lt_or_ge k j with hkj' | hkj'
        · exact ih (k + 1) fe1 fe' s1 s' (by omega) (by omega) hinv1 h2 j (by omega) hj haj
            (fun i h1 h2 => hbefore i (by omega) h2) hall
        · obtain rfl : k = j := by omega
          rw [haj] at hak
          obtain rfl : a = 1 := (Option.some.inj hak).symm
          exact hclaim rfl (fun i hi => hall i hi)
      · exfalso
        rcases Nat.lt_or_ge k j with hkj' | hkj'
        · rcases hbefore k (Nat.le_refl _) hkj' with h | h <;> rw [hak] at h <;> exact ha (by simp at h; omega)
        · obtain rfl : k = j := by omega
          rw [haj] at hak; exact ha (Or.inr (Option.some.inj hak).symm)

/-- The invariant at the driver's start. -/
theorem walkInv_start {pins : List INatOpPinSet} {pinsP : List NatOpPinSet} {ds : List IDeclaration}
    {dsP : List Declaration} {s : AState} (hst : StateOK s) (hp : PinsOK s) (hpp : PersPins s)
    (hpins : PinsDenote s.store pins pinsP) (hden : denoteDecls s.store ds = some dsP)
    (hval : ∀ pd ∈ ds, IsChecked s.store.ns pd) : WalkInv pins pinsP ds dsP 0 (driverFE s.pins) s :=
  ⟨by rw [List.take_zero]; exact seqOK_start hst hp hpp, hval, hpins, hden⟩

/-- **A worker's accepted walk is `ProcOK`**: at every position it claimed, con-leche's step. -/
theorem jobs_procOK
    {pins : List INatOpPinSet} {pinsP : List NatOpPinSet} {ds : List IDeclaration} {dsP : List Declaration}
    {s s' : AState} {fe' : IFEnv} {as : List Nat}
    (hst : StateOK s) (hp : PinsOK s) (hpp : PersPins s)
    (hpins : PinsDenote s.store pins pinsP) (hden : denoteDecls s.store ds = some dsP)
    (hval : ∀ pd ∈ ds, IsChecked s.store.ns pd)
    (hrun : checkJobsPure .verified pins as ds s = .ok (fe', s')) : ProcOK pinsP dsP as := by
  simp only [checkJobsPure, bind, StateT.bind, mkIFEnvLits_driver hp, Except.bind] at hrun
  have hlen : dsP.length = ds.length := (denoteDecls_getElem hden).1
  intro k hk ⟨hak, hbefore⟩ hall
  exact jobs_walk as ds.length 0 _ fe' s s' (by simp) (by simp) (walkInv_start hst hp hpp hpins hden hval)
    (by simpa using hrun) k (Nat.zero_le _) (by omega) hak (fun i _ hi => hbefore i hi) hall

/-! ## The pool -/

/-- The positions a worker claimed, below `n`, in increasing order. -/
noncomputable def claimList (as : List Nat) (n : Nat) : List Nat :=
  (List.range n).filter (fun k => @decide (Claimed as k) (Classical.propDecidable _))

theorem mem_claimList {as : List Nat} {n k : Nat} : k ∈ claimList as n ↔ k < n ∧ Claimed as k := by
  simp [claimList]

/-- **The pool at con-leche's level**: workers whose claims cover every position, each `ProcOK`, make every
prefix accepted — con-ron's `pooled_foldP`, the worker's step being "the claimed position's prefix one longer". -/
theorem pool_prefix {pinsP : List NatOpPinSet} {dsP : List Declaration} (parts : List (List Nat))
    (hcov : ∀ k < dsP.length, ∃ as ∈ parts, Claimed as k) (hproc : ∀ as ∈ parts, ProcOK pinsP dsP as) :
    PrefixP pinsP dsP dsP.length := by
  have h0 : PrefixP pinsP dsP 0 := ⟨⟨0, fun _ _ => rfl⟩, by simp [ConLeche.Cached.recsConsts]⟩
  -- the worker's step at a claimed position carries the prefixes below it
  let Run : Nat → (List Nat) → (List Nat) → Prop := fun k as as' =>
    as' = as ∧ k < dsP.length ∧ Claimed as k ∧ ProcOK pinsP dsP as
  let P : Nat → Prop := fun t => ∀ j ≤ t, PrefixP pinsP dsP j
  have hP := pooled_foldP (Inv := fun _ => True) (Run := Run) (N := dsP.length) (P := P)
    (fun j hj => by obtain rfl : j = 0 := by omega
                    exact h0)
    (fun {k w w'} hk _ hPk hr => by
      obtain ⟨-, -, hcl, hpr⟩ := hr
      refine ⟨trivial, fun j hj => ?_⟩
      rcases Nat.lt_or_ge j (k + 1) with h | h
      · exact hPk j (by omega)
      · obtain rfl : j = k + 1 := by omega
        exact hpr k hk hcl hPk)
    (fun {t w w'} hr => hr.2.1)
    (parts.map fun as => claimList as dsP.length)
    (fun t ht => by
      obtain ⟨as, has, hcl⟩ := hcov t ht
      exact ⟨claimList as dsP.length, List.mem_map_of_mem has, mem_claimList.mpr ⟨ht, hcl⟩⟩)
    (fun w hw => by
      obtain ⟨as, -, rfl⟩ := List.mem_map.mp hw
      exact (List.pairwise_lt_range).filter _)
    (fun w hw => by
      obtain ⟨as, has, rfl⟩ := List.mem_map.mp hw
      refine ⟨as, trivial, ?_⟩
      have : ∀ l : List Nat, (∀ k ∈ l, k < dsP.length ∧ Claimed as k) → JobChain Run as l := by
        intro l
        induction l with
        | nil => intro _; exact .nil as
        | cons t rest ih =>
          intro hl
          obtain ⟨h1, h2⟩ := hl t (by simp)
          exact .cons ⟨rfl, h1, h2, hproc as has⟩ (ih fun k hk => hl k (by simp [hk]))
      exact this _ fun k hk => mem_claimList.mp hk)
  exact hP dsP.length (Nat.le_refl _)

/-- **Every worker's walk accepting is an accept of con-leche's fold**: at the stream the records denote, for
workers whose claims cover every position. -/
theorem pool_bridge
    {pins : List INatOpPinSet} {pinsP : List NatOpPinSet} {ds : List IDeclaration} {dsP : List Declaration}
    {s : AState} (hst : StateOK s) (hp : PinsOK s) (hpp : PersPins s)
    (hpins : PinsDenote s.store pins pinsP) (hden : denoteDecls s.store ds = some dsP)
    (hval : ∀ pd ∈ ds, IsChecked s.store.ns pd) (parts : List (List Nat))
    (hcov : ∀ k < ds.length, ∃ as ∈ parts, Claimed as k)
    (hacc : ∀ as ∈ parts, ∃ fe' s', checkJobsPure .verified pins as ds s = .ok (fe', s')) :
    ∃ F, ConLeche.checkDeclsPure .verified (ConLeche.fueledOps .verified F) pinsP dsP
      = .ok (ConLeche.streamEnv dsP) := by
  have hlen : dsP.length = ds.length := (denoteDecls_getElem hden).1
  obtain ⟨⟨F, hF⟩, -⟩ := pool_prefix (pinsP := pinsP) (dsP := dsP) parts (fun k hk => hcov k (by omega)) (fun as has => by
    obtain ⟨fe', s', h⟩ := hacc as has
    exact jobs_procOK hst hp hpp hpins hden hval h)
  rw [List.take_of_length_le (Nat.le_refl _)] at hF
  exact ⟨F, hF F (Nat.le_refl _)⟩

/-- **A whole-stream walk is the sequential fold's accept**: a single worker that claimed every position. -/
theorem procOK_all {pinsP : List NatOpPinSet} {dsP : List Declaration} {as : List Nat}
    (hcl : ∀ k < dsP.length, Claimed as k) (hp : ProcOK pinsP dsP as) : PrefixP pinsP dsP dsP.length :=
  pool_prefix [as] (fun k hk => ⟨as, by simp, hcl k hk⟩) (fun a ha => by simp at ha; subst ha; exact hp)

end ConPanqueque.Bridge
