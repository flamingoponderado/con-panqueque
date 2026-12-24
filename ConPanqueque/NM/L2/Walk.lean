import ConPanqueque.NM.L2.Check

/-!
# NM/L2/Walk: the application step of inference on ids (`docs/new-machine/L2-ARCH.md` §9.5)

`infer_app_step` and `pi_cod_walk` of `nm-pancake/src/13_tc.pk:154-190,361-371`, and the loop of
`infer_app` (`:373-440`) without its telescope mode.

* `walkValS`, `walkLamS`, `walkTS`: L1's `walkPS` at one argument, the rest of the walk as a
  continuation (`walkPS_cons`, by `rfl`).
* `sim_ensurePiW`: `ensure_pi` against the full grade's reduction (no `neverPi` test in L1: at a
  `∀` row L1's `whnf` is a read).
* `sim_frOpen0`: **`fr_open` with an unused slot**: when the body's mask does not keep index 0,
  the frame opened with "no value" is the frame L1 opens with the argument's value.
* `walkVal2`, **`sim_walkVal`**: the step at a type VALUE: `ensure_pi`, the argument typed,
  the domain evaluated, `check_arg`, the argument evaluated only if the codomain mentions its
  variable, the codomain by the WRITING `eval` (the origin hook of L1's `rc`).
* `walkLam2`, **`sim_walkLam`**: the step at a λ-type with its origin: the ROOT's body typed
  under the root's canonical variable, then one substitution of the argument and the pending
  ones (`substm`, or `substFr` when the body's type is again a λ-type, which becomes the root).
* `walkP2`, **`sim_walkP`**: the walk over the argument nodes is L1's `walkPS`.
* `appSpine`, `inferApp2`, **`sim_inferApp`**: the application arm of the node step.
-/

namespace NM.L2
open ConLeche

section
variable {env : Env} {tr : Nat → Option Snap} {γ δ : Type}

/-! ## L1's walk, one argument at a time -/

/-- L1's `walkPS` at a type value and one argument. -/
def walkValS {σ : Type} (rc : Expr → Frame → NM.M σ Unit) (wh : Val → NM.M σ Val)
    (chk : Val → TVal → Val → NM.M σ Bool) (t : Val) (a : Val × NM.M σ TVal)
    (cont : TVal → Pend → NM.M σ δ) : NM.M σ δ :=
  wh t >>= fun w =>
    match w with
    | .pi ty b inst slots =>
      match NM.eval ty ⟨inst, slots⟩ with
      | none => M.fail
      | some dom =>
        rc ty ⟨inst, slots⟩ >>= fun _ =>
        a.2 >>= fun Ta =>
          idChk chk a.1 Ta dom >>= fun r =>
            match r with
            | true =>
              match NM.eval b (trimFor b ⟨inst, a.1 :: slots⟩) with
              | some t' =>
                rc b (trimFor b ⟨inst, a.1 :: slots⟩) >>= fun _ => cont (.val t') none
              | none => M.fail
            | false => M.fail
    | _ => M.fail

/-- L1's `walkPS` at a λ-type with the root slots `s0` and the pending arguments `σ`, and one
argument. -/
def walkLamS {σ' : Type} (rc : Expr → Frame → NM.M σ' Unit)
    (inf : Expr → Frame → Val → NM.M σ' TVal) (chk : Val → TVal → Val → NM.M σ' Bool)
    (ty b : Expr) (inst : Inst) (slots s0 : List Val) (σ : List (Nat × Val))
    (a : Val × NM.M σ' TVal) (cont : TVal → Pend → NM.M σ' δ) : NM.M σ' δ :=
  match NM.eval ty ⟨inst, slots⟩ with
  | none => M.fail
  | some dom =>
    rc ty ⟨inst, slots⟩ >>= fun _ =>
    a.2 >>= fun Ta =>
      idChk chk a.1 Ta dom >>= fun r =>
        match r with
        | true =>
          match NM.eval ty ⟨inst, s0⟩ with
          | some dom0 =>
            match NM.eval b (trimFor b ⟨inst, fresh (vds s0) dom0 :: s0⟩) with
            | some body =>
              rc b (trimFor b ⟨inst, fresh (vds s0) dom0 :: s0⟩) >>= fun _ =>
              inf b (trimFor b ⟨inst, fresh (vds s0) dom0 :: s0⟩) body >>= fun Tb =>
                match Tb with
                | .val t => cont (.val (substVs ((vds s0, a.1) :: σ) t)) none
                | .lamTy ty' b' inst' slots' =>
                  cont (.lamTy ty' b' inst' (substVss ((vds s0, a.1) :: σ) slots'))
                    (some (slots', (vds s0, a.1) :: σ))
            | none => M.fail
          | none => M.fail
        | false => M.fail

/-- One argument of L1's walk, by the shape of the type. -/
def walkTS {σ : Type} (rc : Expr → Frame → NM.M σ Unit) (wh : Val → NM.M σ Val)
    (inf : Expr → Frame → Val → NM.M σ TVal) (chk : Val → TVal → Val → NM.M σ Bool)
    (T : TVal) (og : Pend) (a : Val × NM.M σ TVal) (cont : TVal → Pend → NM.M σ δ) : NM.M σ δ :=
  match T with
  | .val t => walkValS rc wh chk t a cont
  | .lamTy ty b inst slots =>
    walkLamS rc inf chk ty b inst slots (og.getD (slots, [])).1 (og.getD (slots, [])).2 a cont

theorem walkPS_cons {σ : Type} (rc : Expr → Frame → NM.M σ Unit) (wh : Val → NM.M σ Val)
    (inf : Expr → Frame → Val → NM.M σ TVal) (chk : Val → TVal → Val → NM.M σ Bool)
    (T : TVal) (og : Pend) (a : Val × NM.M σ TVal) (as : List (Val × NM.M σ TVal)) :
    walkPS rc wh inf chk T og (a :: as) =
      walkTS rc wh inf chk T og a fun T' og' => walkPS rc wh inf chk T' og' as := by
  cases T <;> (rw [walkPS]; rfl)

theorem walkPS_nil {σ : Type} (rc : Expr → Frame → NM.M σ Unit) (wh : Val → NM.M σ Val)
    (inf : Expr → Frame → Val → NM.M σ TVal) (chk : Val → TVal → Val → NM.M σ Bool)
    (T : TVal) (og : Pend) : walkPS rc wh inf chk T og [] = pure (T, og) := by
  cases T <;> rw [walkPS]

/-! ## Helpers -/

/-- A slot the mask does not keep is not read by the trimming. -/
theorem trimFor_unused {e : Expr} {i : Inst} {X Y : Val} {sl : List Val}
    (h : (nmask e).keep 0 = false) : trimFor e ⟨i, X :: sl⟩ = trimFor e ⟨i, Y :: sl⟩ := by
  simp [trimFor, trimGo, h]

/-- **`fr_open(n, f, 0)`**: the frame of a node that does not mention its variable, opened with
"no value", is the frame opened with any value. -/
theorem sim_frOpen0 {fe n : Nat} {e : Expr} {fr : Frame} {X : Val}
    (hu : (nmask e).keep 0 = false) :
    Sim env tr (fun s => NR s n e ∧ FR s fe fr) (K.lift (frMake fe n [0]))
      (Pure.pure (trimFor e ⟨fr.inst, X :: fr.slots⟩) : NM.M St Frame) FR := by
  refine Sim.lift fun s f s1 hI hp h => ?_
  obtain ⟨⟨hn, hne⟩, ⟨hf, hfe⟩⟩ := hp
  obtain ⟨en, hen⟩ := get_of_lt hn
  obtain ⟨fr0, hfr0⟩ := get_of_lt hf
  obtain ⟨hle, hwf1, ⟨fr', hf'⟩, hv1, hF⟩ := frMake_spec hI.wf hen hfr0 (fun y hy => by
    obtain rfl := List.mem_singleton.mp hy; exact lt_of_get hI.wf.v0) h
  have hc := frMake_c h
  refine ⟨hle, hwf1, hI.cok.mono hI.wf hle hc, frMake_atoms h ▸ hI.inj, by rw [hc], by rw [hc],
    hI.cov.plain hI.wf hle (Plain.of_vals hv1), lt_of_get hf', ?_⟩
  rw [hF, hne, hfe]
  exact trimFor_unused hu

/-- What a `∀` row holds. -/
theorem VR.piRow {s : State} (hI : Inv s) {w pn pf : Nat} {W : Val} (hw : VR s w W)
    (hr : s.vals[w]? = some (.pi pn pf)) :
    ∃ e pd pb ty' b' fr', s.nodes[pn]? = some e ∧ e.row = .pi pd pb ∧
      W = .pi ty' b' fr'.inst fr'.slots ∧ Covers (.forallE ty' b') fr'.slots ∧
      NR s pd ty' ∧ NR s pb b' ∧ FR s pf fr' := by
  obtain ⟨⟨e, pd, pb, he, hrow⟩, ⟨pfr, hpfr, -⟩⟩ := hI.wf.rows w _ hr
  have hkids := hI.wf.nodes.kids pn e he
  have hpn : pn < s.nodes.size := lt_of_get he
  have hpd : pd < s.nodes.size := Nat.lt_trans (hkids pd (by rw [hrow]; simp [NRec.kids])) hpn
  have hpb : pb < s.nodes.size := Nat.lt_trans (hkids pb (by rw [hrow]; simp [NRec.kids])) hpn
  have hN : absN s.atoms s.nodes pn =
      .forallE (absN s.atoms s.nodes pd) (absN s.atoms s.nodes pb) := by
    rw [absN_eq hkids he, hrow]; rfl
  refine ⟨e, pd, pb, _, _, absF s pf, he, hrow, ?_, ?_, ⟨hpd, rfl⟩, ⟨hpb, rfl⟩,
    ⟨lt_of_get hpfr, rfl⟩⟩
  · rw [← hw.2, hI.wf.absV_eq hr]
    simp only [absRow, hN]
    rfl
  · have := hI.cov w _ hr
    rw [← hN]
    exact this

/-- **`ensure_pi` against the full grade's reduction**: L1 reduces without a test; at a `∀` row
its `whnf` returns the value in place. -/
theorem sim_ensurePiW {O : OracleS St} {n : Nat} {wh2 : Nat → K Nat}
    (hwh : RedSim env tr wh2 (whnfS (Policy.trace tr) O env n)) (t : Nat) (T : Val) :
    Sim env tr (fun s => VR s t T) (ensurePi2 wh2 t) (whnfS (Policy.trace tr) O env n T)
      fun s w W => VR s w W ∧ (rowD s w).kind = 6 := by
  unfold ensurePi2
  refine Sim.readL fun s0 hI0 hp0 => ?_
  by_cases hk : (rowD s0 t).kind = 6
  · rw [if_pos hk]
    refine Sim.stepS (mS' := Pure.pure T) (fun s t' _ _ _ => whnfS_fix (.inl ?_)) ?_
    · rw [whnfTag_kind, VR.kind hI0 hp0, hk]; rfl
    · exact Sim.pure (by rintro s hI rfl; exact ⟨hp0, hk⟩)
  · rw [if_neg hk]
    refine Sim.eqS (M.bind_pure' _).symm ?_
    refine Sim.bind ((hwh t T).pre (by rintro s hI rfl; exact hp0)) fun w W => ?_
    refine Sim.readL fun s1 hI1 ⟨hw, _⟩ => ?_
    by_cases hk1 : (rowD s1 w).kind = 6
    · rw [if_pos hk1]; exact Sim.pure (by rintro s hI rfl; exact ⟨hw, hk1⟩)
    · rw [if_neg hk1]; exact Sim.fail

/-- **`substm` under `K`**, against L1's `substVs`. -/
theorem sim_substm {σ : List (Nat × Nat)} {k t : Nat} {Sg : List (Nat × Val)} {T : Val} :
    Sim env tr (fun s => SigOK s σ ∧ absσ s σ = Sg ∧ VR s t T) (K.lift (substm σ k t))
      (Pure.pure (substVs Sg T) : NM.M St Val) VR := by
  refine Sim.lift fun s r s' hI ⟨hσ, hSg, ht⟩ hm => ?_
  obtain ⟨hle, hwf, hc, hr, habs⟩ := substm_sim hI.wf hσ ht.1 hm
  obtain ⟨hcov, hat⟩ := substm_rcov hI.wf hσ ht.1 hI.cov hm
  exact ⟨hle, hwf, hI.cok.mono hI.wf hle hc, hat ▸ hI.inj, by rw [hc], by rw [hc], hcov, hr,
    by rw [habs, hSg, ht.2]⟩

/-- **`substm` at a λ-type under `K`**: the frame with its slots substituted still covers the
node. -/
theorem sim_substFr {σ : List (Nat × Nat)} {k f n : Nat} {Sg : List (Nat × Val)} {fr : Frame} :
    Sim env tr (fun s => SigOK s σ ∧ absσ s σ = Sg ∧ FR s f fr ∧ n < s.nodes.size ∧ CovF s n f)
      (K.lift (substFr σ k f))
      (Pure.pure (⟨fr.inst, substVss Sg fr.slots⟩ : Frame) : NM.M St Frame)
      fun s f2 F => FR s f2 F ∧ CovF s n f2 := by
  refine Sim.lift fun s f2 s2 hI ⟨hσ, hSg, hf, hn, hcf⟩ hm => ?_
  obtain ⟨hle, hwf, hc, hat, hcov, hf2, hF, hcovs⟩ := substFr_spec hI.wf hσ hI.cov hf.1 hm
  exact ⟨hle, hwf, hI.cok.mono hI.wf hle hc, hat ▸ hI.inj, by rw [hc], by rw [hc], hcov,
    ⟨hf2, by rw [hF, hSg, hf.2]⟩, hcovs n hn hcf⟩

/-! ## One argument: its node under the walk's frame -/

/-- An argument of the walk: a node covered by the frame, with L1's pair of its value and the
computation that types the node. -/
def ArgR (infS : Expr → Frame → Val → NM.M St TVal) (fr : Frame) (s : State) (a : Nat)
    (A : Val × NM.M St TVal) : Prop :=
  ∃ ea, NR s a ea ∧ Covers ea fr.slots ∧ NM.eval ea fr = some A.1 ∧ A.1.isDummy = false ∧
    A.2 = infS ea fr A.1

theorem ArgR.mono {infS : Expr → Frame → Val → NM.M St TVal} {fr : Frame} {s s' : State}
    {a : Nat} {A : Val × NM.M St TVal} (hwf : s.WF) (hle : s.Le s') (h : ArgR infS fr s a A) :
    ArgR infS fr s' a A := by
  obtain ⟨ea, h1, h2⟩ := h
  exact ⟨ea, h1.mono hwf hle, h2⟩

/-- **An argument as the walk uses it**: the computation of its type, its value, and its value
where the codomain does not mention it (`0`: not evaluated).  For a node under the walk's frame
(`infer_app_step`): `infer(a, f, 1)`, `eval(a, f)`, `0`.  For a value (`infer_val_full_x` at a
spine, `13_tc.pk:745-750`): `infer_val_full_x(a)`, `a`, `a`. -/
structure WArg where
  ty : K T2
  val : K Nat
  val0 : K Nat

/-- The argument node `a` under the frame `fe`. -/
def nodeArg (ops : AtomOps) (k : Nat) (inf2 : Nat → Nat → K T2) (fe a : Nat) : WArg where
  ty := inf2 a fe
  val := K.lift (eval ops false k a fe)
  val0 := pure 0

/-- An argument against L1's pair of its value and the computation of its type: under a
precondition that holds now and is kept by growth, the three computations simulate. -/
def WArgR (env : Env) (tr : Nat → Option Snap) (s : State) (g : WArg)
    (A : Val × NM.M St TVal) : Prop :=
  ∃ P : State → Prop, P s ∧ (∀ s s', Inv s → s.Le s' → P s → P s') ∧ A.1.isDummy = false ∧
    Sim env tr P g.ty A.2 TR ∧ Sim env tr P g.val (Pure.pure A.1 : NM.M St Val) VR ∧
    Sim env tr P g.val0 (Pure.pure A.1 : NM.M St Val) fun s v X => v = 0 ∨ VR s v X

theorem WArgR.mono {s s' : State} {g : WArg} {A : Val × NM.M St TVal} (hI : Inv s)
    (hle : s.Le s') (h : WArgR env tr s g A) : WArgR env tr s' g A := by
  obtain ⟨P, h0, hm, h⟩ := h
  exact ⟨P, hm s s' hI hle h0, hm, h⟩

/-- An argument node is an argument of the walk. -/
theorem ArgR.toW {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {k : Nat}
    {inf2 : Nat → Nat → K T2} {infS : Expr → Frame → Val → NM.M St TVal}
    (hinf : InfSim env tr inf2 infS) {fe : Nat} {fr : Frame} {s : State} {a : Nat}
    {A : Val × NM.M St TVal} (hfe : FR s fe fr) (h : ArgR infS fr s a A) :
    WArgR env tr s (nodeArg ops k inf2 fe a) A := by
  obtain ⟨Av, Ac⟩ := A
  obtain ⟨ea, hna, hca, hea, hAd, hA2⟩ := h
  dsimp only at hea hAd hA2
  subst hA2
  exact ⟨fun s => NR s a ea ∧ FR s fe fr, ⟨hna, hfe⟩,
    fun s s' hI hle hp => ⟨hp.1.mono hI.wf hle, hp.2.mono hI.wf hle⟩, hAd,
    hinf a fe ea fr Av hca, sim_evalP hops hk hca hea, Sim.pure fun _ _ _ => .inl rfl⟩

/-- **`check_arg`** (`13_tc.pk:295-307`): identical ids are accepted; a λ-type is checked after
the argument has been evaluated (for a depth `check_lam` does not read), a value type is
converted.  At an argument that is a value (`:749`) the evaluation is a read. -/
def checkArg2 (chk2 : T2 → Nat → K Bool) (g : WArg) (Ta : T2) (d : Nat) : K Bool :=
  match Ta with
  | .val _ => idChk2 chk2 Ta d
  | .lamTy _ _ => g.val >>= fun _ => idChk2 chk2 Ta d

theorem sim_checkArg {chk2 : T2 → Nat → K Bool} {chkS : Val → TVal → Val → NM.M St Bool}
    (hchk : ChkSim env tr chk2 chkS) {g : WArg} {P : State → Prop} {X : Val}
    (hgv : Sim env tr P g.val (Pure.pure X : NM.M St Val) VR) (Ta : T2) (d : Nat) (TA : TVal)
    (D : Val) :
    Sim env tr (fun s => P s ∧ TR s Ta TA ∧ VR s d D)
      (checkArg2 chk2 g Ta d) (idChk chkS X TA D) fun _ r r' => r' = r := by
  cases Ta with
  | val ta => exact (sim_idChk hchk (.val ta) d X TA D).pre fun s _ hp => hp.2
  | lamTy n f =>
    refine Sim.fix fun s0 hI0 ⟨hP, hT, hd⟩ => ?_
    show Sim env tr _ (g.val >>= fun _ => idChk2 chk2 (.lamTy n f) d) _ _
    refine Sim.bindLF (b := X) (R := VR) (hgv.pre (by rintro s - rfl; exact hP))
      fun _ s1 hI1 hle1 _ => ?_
    exact (sim_idChk hchk (.lamTy n f) d X TA D).pre (by
      rintro s - rfl; exact ⟨hT.mono hI0.wf hle1, hd.mono hI0.wf hle1⟩)

/-! ## The step at a type value -/

/-- Bit 0 of a node's mask: does the body mention its variable? (`NMASK(NB(VA(w))) & 1`.) -/
def usesVar (s : State) (n : Nat) : Bool :=
  match s.nodes[n]? with
  | some e => e.mask.keep 0
  | none => false

/-- **`infer_app_step` at a type value** (`13_tc.pk:361-371`, `pi_cod_walk` with `lam == 0`,
`pi_cod_og(w, x, 1)`; and one round of the loop of `infer_val_full_x` at a spine,
`:745-750`): the argument `g`. -/
def walkVal2 (ops : AtomOps) (k : Nat) (wh2 : Nat → K Nat)
    (chk2 : T2 → Nat → K Bool) (g : WArg) (t : Nat) (cont : T2 → Pend2 → K γ) : K γ :=
  ensurePi2 wh2 t >>= fun w =>
    K.read (fun s => rowD s w) >>= fun r =>
      match r with
      | .pi pn pf =>
        K.read (fun s => nodeRow s pn) >>= fun nr =>
          match nr with
          | some (.pi pd pb) =>
            K.snap >>= fun _ =>
              g.ty >>= fun Ta =>
                K.lift (eval ops false k pd pf) >>= fun d =>
                  checkArg2 chk2 g Ta d >>= fun r =>
                    match r with
                    | true =>
                      K.read (fun s => usesVar s pb) >>= fun u =>
                        (if u = true then g.val else g.val0) >>= fun va =>
                          K.lift (frMake pf pb [va]) >>= fun f2 =>
                            K.hook (eval ops true k pb f2) >>= fun c => cont (.val c) none
                    | false => K.fail .internal
          | _ => K.fail .internal
      | _ => K.fail .internal

/-- **The step at a type value is L1's.** -/
theorem sim_walkVal {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {O : OracleS St}
    {m k : Nat} {wh2 : Nat → K Nat}
    (hwh : RedSim env tr wh2 (whnfS (Policy.trace tr) O env m))
    {chk2 : T2 → Nat → K Bool} {chkS : Val → TVal → Val → NM.M St Bool}
    (hchk : ChkSim env tr chk2 chkS) {g : WArg} {t : Nat} {T : Val}
    {A : Val × NM.M St TVal} {C : State → Prop} (hC : ∀ s s', Inv s → s.Le s' → C s → C s')
    {cont2 : T2 → Pend2 → K γ} {contS : TVal → Pend → NM.M St δ} {Q : State → γ → δ → Prop}
    (hcont : ∀ T og TX OG, Sim env tr (fun s => C s ∧ TPR s (T, og) (TX, OG)) (cont2 T og)
      (contS TX OG) Q) :
    Sim env tr (fun s => C s ∧ WArgR env tr s g A ∧ VR s t T)
      (walkVal2 ops k wh2 chk2 g t cont2)
      (walkValS (rcS (Policy.trace tr)) (whnfS (Policy.trace tr) O env m) chkS T A contS) Q := by
  obtain ⟨Av, Ac⟩ := A
  refine Sim.fix fun s0 hI0 ⟨hC0, ⟨P, hP0, hPm, hAd, hgt, hgv, hgv0⟩, ht⟩ => ?_
  dsimp only at hAd hgt hgv hgv0
  unfold walkVal2 walkValS
  refine Sim.bindF ((sim_ensurePiW hwh t T).pre (by rintro s - rfl; exact ht))
    fun w W s1 hI1 hle1 ⟨hw, hk6⟩ => ?_
  refine Sim.readL fun s1' _ hs => ?_
  subst hs
  obtain ⟨r, hr⟩ := get_of_lt hw.1.2
  rw [rowD_of hr] at hk6 ⊢
  obtain ⟨pn, pf, rfl⟩ := row_pi_of_kind hk6
  obtain ⟨e, pd, pb, ty', b', fr', he, hrow, rfl, hcp, hnpd, hnpb, hpf⟩ := VR.piRow hI1 hw hr
  dsimp only
  refine Sim.readL fun s1'' _ hs => ?_
  subst hs
  have hrd : nodeRow s1'' pn = some (.pi pd pb) := by simp [nodeRow, he, hrow]
  rw [hrd]
  dsimp only
  have hFty' : ty'.hasFvar = false := by rw [← hnpd.2]; exact absN_noFvar hI1.wf.nodes pd
  have hFb' : b'.hasFvar = false := by rw [← hnpb.2]; exact absN_noFvar hI1.wf.nodes pb
  have hcd' : Covers ty' fr'.slots := hcp.mono fun i hi => by simp [Expr.hasLooseBVar, hi]
  obtain ⟨dom, hdom⟩ := eval_total (fr := ⟨fr'.inst, fr'.slots⟩) hcd' hFty'
  have hcb' : Covers b' (Av :: fr'.slots) :=
    Covers.cons (fun i hi => by simp [Expr.hasLooseBVar, hi]) hcp hAd
  obtain ⟨cod, hcod⟩ := eval_total (fr := trimFor b' ⟨fr'.inst, Av :: fr'.slots⟩)
    (trimFor_covers hcb') hFb'
  rw [hdom]
  dsimp only
  rw [hcod]
  -- the codomain by the writing `eval`, then the rest of the walk
  have tail : ∀ s7 f2, Inv s7 → s0.Le s7 → s1''.Le s7 →
      FR s7 f2 (trimFor b' ⟨fr'.inst, Av :: fr'.slots⟩) →
      Sim env tr (fun s => s = s7)
        (K.hook (eval ops true k pb f2) >>= fun c => cont2 (.val c) none)
        (rcS (Policy.trace tr) b' (trimFor b' ⟨fr'.inst, Av :: fr'.slots⟩) >>= fun _ =>
          contS (.val cod) none) Q := by
    intro s7 f2 hI7 hle07 hle17 hf2
    refine Sim.bind (R := fun s c _ => VR s c cod)
      (sim_hook hk (wr := true) fun s c s' hI hs hm => ?_) fun c _ => ?_
    · subst hs
      obtain ⟨fr0, hfr0⟩ := get_of_lt hf2.1
      obtain ⟨hle, hwf', hc', hb0, hb, hev, hfr⟩ := eval_sim hops hI.wf hI.cok hfr0 hm
      have hnb7 := hnpb.mono hI1.wf hle17
      have hcov' := eval_rcov hops hI.wf hI.cok hI.cov hfr0 (by
        show Covers _ _
        rw [hnb7.2, hf2.2]
        exact trimFor_covers hcb') hm
      rw [hnb7.2, hf2.2] at hev hfr
      rw [hcod] at hev
      exact ⟨hwf', hc', hcov', hfr, ⟨hb0, hb⟩, (Option.some.inj hev).symm⟩
    · exact (hcont (.val c) none (.val cod) none).pre (by
        rintro s hI ⟨hc, s', hI', rfl, hle'⟩
        exact ⟨hC _ _ hI0 (hle07.trans hle') hC0,
          ⟨hc.1, congrArg TVal.val hc.2⟩, ⟨trivial, rfl⟩, trivial⟩)
  refine Sim.bindF sim_snap fun _ _ s2 hI2 hle2 _ => ?_
  have hle02 := hle1.trans hle2
  refine Sim.bindF (hgt.pre (by rintro s - rfl; exact hPm _ _ hI0 hle02 hP0))
    fun Ta TA s3 hI3 hle3 hTa => ?_
  have hle03 := hle02.trans hle3
  have hle13 := hle2.trans hle3
  refine Sim.bindLF (b := dom) (R := VR)
    ((sim_evalP (fr := ⟨fr'.inst, fr'.slots⟩) hops hk hcd' hdom).pre (by
      rintro s - rfl; exact ⟨hnpd.mono hI1.wf hle13, hpf.mono hI1.wf hle13⟩))
    fun d s4 hI4 hle4 hd => ?_
  have hle04 := hle03.trans hle4
  have hle14 := hle13.trans hle4
  refine Sim.bindF ((sim_checkArg hchk hgv Ta d TA dom).pre (by
    rintro s - rfl
    exact ⟨hPm _ _ hI0 hle04 hP0, hTa.mono hI3.wf hle4, hd⟩))
    fun r r' s5 hI5 hle5 hr => ?_
  subst hr
  have hle05 := hle04.trans hle5
  have hle15 := hle14.trans hle5
  cases r' with
  | false => exact Sim.fail
  | true =>
    dsimp only
    refine Sim.readL fun s5' _ hs => ?_
    subst hs
    have hnpb5 := hnpb.mono hI1.wf hle15
    have hu : usesVar s5' pb = (nmask b').keep 0 := by
      obtain ⟨eb, heb⟩ := get_of_lt hnpb5.1
      unfold usesVar
      rw [heb]
      dsimp only
      rw [hI5.wf.nodes.mask pb eb heb, hnpb5.2]
    rw [hu]
    cases hbit : (nmask b').keep 0 with
    | true =>
      rw [if_pos rfl]
      refine Sim.bindLF (b := Av) (R := VR) (hgv.pre (by
        rintro s - rfl; exact hPm _ _ hI0 hle05 hP0))
        fun va s6 hI6 hle6 hva => ?_
      refine Sim.bindLF (b := trimFor b' ⟨fr'.inst, Av :: fr'.slots⟩) (R := FR)
        ((sim_frOpen (fr := fr')).pre (by
          rintro s - rfl
          exact ⟨hnpb.mono hI1.wf (hle15.trans hle6), hpf.mono hI1.wf (hle15.trans hle6), hva⟩))
        fun f2 s7 hI7 hle7 hf2 => ?_
      exact tail s7 f2 hI7 ((hle05.trans hle6).trans hle7) ((hle15.trans hle6).trans hle7) hf2
    | false =>
      rw [if_neg (by decide)]
      refine Sim.bindLF (b := Av) (R := fun s v X => v = 0 ∨ VR s v X) (hgv0.pre (by
        rintro s - rfl; exact hPm _ _ hI0 hle05 hP0))
        fun va s6 hI6 hle6 hva => ?_
      rcases hva with rfl | hva
      · refine Sim.bindLF (b := trimFor b' ⟨fr'.inst, Av :: fr'.slots⟩) (R := FR)
          ((sim_frOpen0 (fr := fr') hbit).pre (by
            rintro s - rfl
            exact ⟨hnpb.mono hI1.wf (hle15.trans hle6), hpf.mono hI1.wf (hle15.trans hle6)⟩))
          fun f2 s7 hI7 hle7 hf2 => ?_
        exact tail s7 f2 hI7 ((hle05.trans hle6).trans hle7) ((hle15.trans hle6).trans hle7) hf2
      · refine Sim.bindLF (b := trimFor b' ⟨fr'.inst, Av :: fr'.slots⟩) (R := FR)
          ((sim_frOpen (fr := fr')).pre (by
            rintro s - rfl
            exact ⟨hnpb.mono hI1.wf (hle15.trans hle6), hpf.mono hI1.wf (hle15.trans hle6),
              hva⟩))
          fun f2 s7 hI7 hle7 hf2 => ?_
        exact tail s7 f2 hI7 ((hle05.trans hle6).trans hle7) ((hle15.trans hle6).trans hle7) hf2

/-! ## The step at a λ-type -/

/-- The frame of the root of a λ-type over `f` with the origin `og`: the origin's, else `f`. -/
def rootF (f : Nat) : Pend2 → Nat
  | some (_, f0, _) => f0
  | none => f

/-- The pending arguments of an origin. -/
def rootSig : Pend2 → List (Nat × Nat)
  | some (_, _, σ) => σ
  | none => []

/-- The root of a λ-type with an origin that belongs to it: the same node and instance. -/
theorem root_facts {s : State} {n f : Nat} {og : Pend2} {OG : Pend} {ty b : Expr} {inst : Inst}
    {slots : List Val} (hn : NR s n (.lam ty b)) (hf : FR s f ⟨inst, slots⟩)
    (hcv : Covers (.lam ty b) slots) (hog : PR s og OG) (hpt : PT s (.lamTy n f) og) :
    ∃ s0 Sg, OG.getD (slots, []) = (s0, Sg) ∧ FR s (rootF f og) ⟨inst, s0⟩ ∧
      Covers (.lam ty b) s0 ∧ SigOK s (rootSig og) ∧ absσ s (rootSig og) = Sg := by
  cases og with
  | none =>
    obtain rfl : none = OG := hog.2
    exact ⟨slots, [], rfl, hf, hcv, (by intro p hp; cases hp), rfl⟩
  | some q =>
    obtain ⟨n0, f0, σ⟩ := q
    obtain ⟨⟨⟨hn0, hf0, hc0⟩, hσ⟩, hOG⟩ := hog
    obtain ⟨hnn, hinst⟩ := hpt
    subst hnn
    subst hOG
    refine ⟨(absF s f0).slots, absSig s σ, rfl, ⟨hf0, ?_⟩, ?_, fun p hp => hσ p hp, rfl⟩
    · have : (absF s f0).inst = inst := by rw [hinst, hf.2]
      subst this
      rfl
    · have h : Covers (absN s.atoms s.nodes n0) (absF s f0).slots := hc0
      rw [hn.2] at h
      exact h

/-- **`infer_app_step` at a λ-type** (`13_tc.pk:361-371`, `pi_cod_walk` with `lam == 1`,
`:154-190`): the argument is checked against the λ's domain; the body of the ROOT is typed
under the root's canonical variable; the argument and the pending ones are substituted at once.
A body type that is again a λ-type is the next root. -/
def walkLam2 (ops : AtomOps) (k : Nat) (inf2 : Nat → Nat → K T2) (chk2 : T2 → Nat → K Bool)
    (g : WArg) (n f : Nat) (og : Pend2) (cont : T2 → Pend2 → K γ) : K γ :=
  K.read (fun s => nodeRow s n) >>= fun nr =>
    match nr with
    | some (.lam dn bn) =>
      K.snap >>= fun _ =>
        g.ty >>= fun Ta =>
          K.lift (eval ops false k dn f) >>= fun d =>
            checkArg2 chk2 g Ta d >>= fun r =>
              match r with
              | true =>
                g.val >>= fun va =>
                  K.lift (eval ops false k dn (rootF f og)) >>= fun d0 =>
                    K.lift (freshF (rootF f og) d0) >>= fun x0 =>
                      K.lift (frMake (rootF f og) bn [x0]) >>= fun f2 =>
                        K.snap >>= fun _ =>
                          inf2 bn f2 >>= fun Tb =>
                            K.read (fun s => fvdOf s (rootF f og)) >>= fun l =>
                              match Tb with
                              | .val t =>
                                K.lift (substm ((l, va) :: rootSig og) k t) >>= fun r =>
                                  cont (.val r) none
                              | .lamTy n' f' =>
                                K.read (fun s => nodeRow s n') >>= fun nr' =>
                                  match nr' with
                                  | some (.lam _ _) =>
                                    K.lift (substFr ((l, va) :: rootSig og) k f') >>= fun fs =>
                                      cont (.lamTy n' fs) (some (n', f', (l, va) :: rootSig og))
                                  | _ => K.fail .internal
              | false => K.fail .internal
    | _ => K.fail .internal

/-- **The step at a λ-type is L1's.** -/
theorem sim_walkLam {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {k : Nat}
    {inf2 : Nat → Nat → K T2} {infS : Expr → Frame → Val → NM.M St TVal}
    (hinf : InfSim env tr inf2 infS) {chk2 : T2 → Nat → K Bool}
    {chkS : Val → TVal → Val → NM.M St Bool} (hchk : ChkSim env tr chk2 chkS)
    {wh : Val → NM.M St Val} {g : WArg} {n f : Nat} {og : Pend2} {TX : TVal} {OG : Pend}
    {A : Val × NM.M St TVal} {C : State → Prop} (hC : ∀ s s', Inv s → s.Le s' → C s → C s')
    {cont2 : T2 → Pend2 → K γ} {contS : TVal → Pend → NM.M St δ} {Q : State → γ → δ → Prop}
    (hcont : ∀ T og TX OG, Sim env tr (fun s => C s ∧ TPR s (T, og) (TX, OG)) (cont2 T og)
      (contS TX OG) Q) :
    Sim env tr
      (fun s => C s ∧ WArgR env tr s g A ∧ TPR s (.lamTy n f, og) (TX, OG))
      (walkLam2 ops k inf2 chk2 g n f og cont2)
      (walkTS (rcS (Policy.trace tr)) wh infS chkS TX OG A contS) Q := by
  obtain ⟨Av, Ac⟩ := A
  refine Sim.fix fun s0 hI0 ⟨hC0, ⟨P, hP0, hPm, hAd, hgt, hgv, _⟩, hT, hog, hpt⟩ => ?_
  dsimp only at hAd hgt hgv hT hog hpt
  obtain ⟨⟨hn, hf, hcov⟩, hTX⟩ := hT
  obtain ⟨e, he⟩ := get_of_lt hn
  have hkids := hI0.wf.nodes.kids n e he
  unfold walkLam2
  refine Sim.readL fun s0' _ hs => ?_
  subst hs
  have hrd : nodeRow s0' n = some e.row := by simp [nodeRow, he]
  rw [hrd]
  cases hrow : e.row with
  | lam dn bn =>
    dsimp only
    have hdn : dn < s0'.nodes.size :=
      Nat.lt_trans (hkids dn (by rw [hrow]; simp [NRec.kids])) hn
    have hbn : bn < s0'.nodes.size :=
      Nat.lt_trans (hkids bn (by rw [hrow]; simp [NRec.kids])) hn
    have hN : absN s0'.atoms s0'.nodes n =
        .lam (absN s0'.atoms s0'.nodes dn) (absN s0'.atoms s0'.nodes bn) := by
      rw [absN_eq hkids he, hrow]; rfl
    have hcv : Covers (.lam (absN s0'.atoms s0'.nodes dn) (absN s0'.atoms s0'.nodes bn))
        (absF s0' f).slots := by rw [← hN]; exact hcov
    have hnn : NR s0' n (.lam (absN s0'.atoms s0'.nodes dn) (absN s0'.atoms s0'.nodes bn)) :=
      ⟨hn, hN⟩
    have hnd : NR s0' dn (absN s0'.atoms s0'.nodes dn) := ⟨hdn, rfl⟩
    have hnb : NR s0' bn (absN s0'.atoms s0'.nodes bn) := ⟨hbn, rfl⟩
    have hfr : FR s0' f ⟨(absF s0' f).inst, (absF s0' f).slots⟩ := ⟨hf, rfl⟩
    have hTX' : TX = .lamTy (absN s0'.atoms s0'.nodes dn) (absN s0'.atoms s0'.nodes bn)
        (absF s0' f).inst (absF s0' f).slots := by
      rw [← hTX]
      show lamTyOf _ _ = _
      rw [hN]; rfl
    generalize absN s0'.atoms s0'.nodes dn = ty at hcv hnn hnd hTX'
    generalize absN s0'.atoms s0'.nodes bn = b at hcv hnn hnb hTX'
    generalize (absF s0' f).inst = inst at hfr hTX'
    generalize (absF s0' f).slots = slots at hcv hfr hTX'
    subst hTX'
    obtain ⟨s0L, Sg, hOG, hf0, hcv0, hσ, hSg⟩ := root_facts hnn hfr hcv hog hpt
    have hFty : ty.hasFvar = false := by rw [← hnd.2]; exact absN_noFvar hI0.wf.nodes dn
    have hFb : b.hasFvar = false := by rw [← hnb.2]; exact absN_noFvar hI0.wf.nodes bn
    have hcd : Covers ty slots := hcv.mono fun i hi => by simp [Expr.hasLooseBVar, hi]
    have hcd0 : Covers ty s0L := hcv0.mono fun i hi => by simp [Expr.hasLooseBVar, hi]
    obtain ⟨dom, hdom⟩ := eval_total (fr := ⟨inst, slots⟩) hcd hFty
    obtain ⟨dom0, hdom0⟩ := eval_total (fr := ⟨inst, s0L⟩) hcd0 hFty
    have hvd0 := eval_vd hdom0
    have hcb0 : Covers b (fresh (vds s0L) dom0 :: s0L) :=
      Covers.cons (fun i hi => by simp [Expr.hasLooseBVar, hi]) hcv0 rfl
    obtain ⟨body, hbody⟩ := eval_total (fr := trimFor b ⟨inst, fresh (vds s0L) dom0 :: s0L⟩)
      (trimFor_covers hcb0) hFb
    show Sim env tr _ _ (walkLamS _ infS chkS ty b inst slots (OG.getD (slots, [])).1
      (OG.getD (slots, [])).2 (Av, Ac) contS) Q
    rw [hOG]
    unfold walkLamS
    dsimp only
    rw [hdom]
    dsimp only
    rw [hdom0]
    dsimp only
    rw [hbody]
    refine Sim.bindF sim_snap fun _ _ s1 hI1 hle1 _ => ?_
    refine Sim.bindF (hgt.pre (by rintro s - rfl; exact hPm _ _ hI0 hle1 hP0))
      fun Ta TA s2 hI2 hle2 hTa => ?_
    have hle02 := hle1.trans hle2
    refine Sim.bindLF (b := dom) (R := VR)
      ((sim_evalP (fr := ⟨inst, slots⟩) hops hk hcd hdom).pre (by
        rintro s - rfl; exact ⟨hnd.mono hI0.wf hle02, hfr.mono hI0.wf hle02⟩))
      fun d s3 hI3 hle3 hd => ?_
    have hle03 := hle02.trans hle3
    refine Sim.bindF ((sim_checkArg hchk hgv Ta d TA dom).pre (by
      rintro s - rfl
      exact ⟨hPm _ _ hI0 hle03 hP0, hTa.mono hI2.wf hle3, hd⟩))
      fun r r' s4 hI4 hle4 hr => ?_
    subst hr
    have hle04 := hle03.trans hle4
    cases r' with
    | false => exact Sim.fail
    | true =>
      dsimp only
      refine Sim.bindLF (b := Av) (R := VR) (hgv.pre (by
        rintro s - rfl; exact hPm _ _ hI0 hle04 hP0))
        fun va s5 hI5 hle5 hva => ?_
      have hle05 := hle04.trans hle5
      refine Sim.bindLF (b := dom0) (R := VR)
        ((sim_evalP (fr := ⟨inst, s0L⟩) hops hk hcd0 hdom0).pre (by
          rintro s - rfl; exact ⟨hnd.mono hI0.wf hle05, hf0.mono hI0.wf hle05⟩))
        fun d0 s6 hI6 hle6 hd0 => ?_
      have hle06 := hle05.trans hle6
      refine Sim.bindLF (b := fresh (vds s0L) dom0) (R := VR)
        ((sim_fresh (fr := ⟨inst, s0L⟩) hvd0).pre (by
          rintro s - rfl; exact ⟨hf0.mono hI0.wf hle06, hd0⟩)) fun x0 s7 hI7 hle7 hx0 => ?_
      have hle07 := hle06.trans hle7
      refine Sim.bindLF (b := trimFor b ⟨inst, fresh (vds s0L) dom0 :: s0L⟩) (R := FR)
        ((sim_frOpen (fr := ⟨inst, s0L⟩)).pre (by
          rintro s - rfl; exact ⟨hnb.mono hI0.wf hle07, hf0.mono hI0.wf hle07, hx0⟩))
        fun f2 s8 hI8 hle8 hf2 => ?_
      have hle08 := hle07.trans hle8
      refine Sim.bindF sim_snap fun _ _ s9 hI9 hle9 _ => ?_
      have hle09 := hle08.trans hle9
      refine Sim.bindF ((hinf bn f2 b _ body (trimFor_covers hcb0)).pre (by
        rintro s - rfl; exact ⟨hnb.mono hI0.wf hle09, hf2.mono hI8.wf hle9⟩))
        fun Tb TB s10 hI10 hle10 hTb => ?_
      have hle010 := hle09.trans hle10
      refine Sim.readL fun s10' _ hs => ?_
      subst hs
      have hf0' := hf0.mono hI0.wf hle010
      have hl : fvdOf s10' (rootF f og) = vds s0L := by unfold fvdOf; rw [hf0'.2]
      rw [hl]
      have hva' : VR s10' va Av :=
        hva.mono hI5.wf (hle6.trans (hle7.trans (hle8.trans (hle9.trans hle10))))
      have hσ' : SigOK s10' ((vds s0L, va) :: rootSig og) := fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hva'.1
        · exact (hσ.mono hle010) p hp
      have hSg' : absσ s10' ((vds s0L, va) :: rootSig og) = (vds s0L, Av) :: Sg := by
        show (vds s0L, absV s10' va) :: absσ s10' (rootSig og) = _
        rw [hva'.2, absσ_le hI0.wf hle010 hσ, hSg]
      cases Tb with
      | val t =>
        obtain ⟨ht, rfl⟩ := hTb
        show Sim env tr _ (K.lift (substm _ k t) >>= fun r => cont2 (.val r) none)
          (contS (.val (substVs ((vds s0L, Av) :: Sg) (absV s10' t))) none) Q
        refine Sim.bindLF (b := substVs ((vds s0L, Av) :: Sg) (absV s10' t)) (R := VR)
          (sim_substm.pre (by rintro s - rfl; exact ⟨hσ', hSg', ht, rfl⟩))
          fun r s11 hI11 hle11 hr => ?_
        exact (hcont (.val r) none _ none).pre (by
          rintro s - rfl
          exact ⟨hC _ _ hI0 (hle010.trans hle11) hC0, ⟨hr.1, congrArg TVal.val hr.2⟩,
            ⟨trivial, rfl⟩, trivial⟩)
      | lamTy n' f' =>
        obtain ⟨⟨hn', hf', hcf'⟩, hTB⟩ := hTb
        obtain ⟨e', he'⟩ := get_of_lt hn'
        dsimp only
        refine Sim.readL fun s10'' _ hs => ?_
        subst hs
        have hrd' : nodeRow s10'' n' = some e'.row := by simp [nodeRow, he']
        rw [hrd']
        cases hrow' : e'.row with
        | lam dn' bn' =>
          dsimp only
          have hN' : absN s10''.atoms s10''.nodes n' =
              .lam (absN s10''.atoms s10''.nodes dn') (absN s10''.atoms s10''.nodes bn') := by
            rw [absN_eq (hI10.wf.nodes.kids n' e' he') he', hrow']; rfl
          have hTB' : TB = .lamTy (absN s10''.atoms s10''.nodes dn')
              (absN s10''.atoms s10''.nodes bn') (absF s10'' f').inst (absF s10'' f').slots := by
            rw [← hTB]
            show lamTyOf _ _ = _
            rw [hN']; rfl
          subst hTB'
          dsimp only
          refine Sim.bindLF
            (b := (⟨(absF s10'' f').inst,
              substVss ((vds s0L, Av) :: Sg) (absF s10'' f').slots⟩ : Frame))
            (R := fun s f2 F => FR s f2 F ∧ CovF s n' f2)
            ((sim_substFr (fr := absF s10'' f') (n := n')).pre (by
              rintro s - rfl; exact ⟨hσ', hSg', ⟨hf', rfl⟩, hn', hcf'⟩))
            fun fs s11 hI11 hle11 ⟨hfs, hcfs⟩ => ?_
          refine (hcont (.lamTy n' fs) (some (n', f', (vds s0L, va) :: rootSig og)) _ _).pre ?_
          rintro s - rfl
          have hn11 := hle11.nlt hn'
          refine ⟨hC _ _ hI0 (hle010.trans hle11) hC0, ⟨⟨hn11, hfs.1, hcfs⟩, ?_⟩,
            ⟨⟨TOK.mono hI10.wf hle11 (T := .lamTy n' f') ⟨hn', hf', hcf'⟩,
              fun p hp => (hσ'.mono hle11) p hp⟩, ?_⟩, ⟨rfl, ?_⟩⟩
          · show lamTyOf _ _ = _
            rw [absN_le hI10.wf hle11 hn', hN', hfs.2]; rfl
          · show some (_, absσ s _) = some (_, _)
            rw [absF_le' hI10.wf hle11 hf', absσ_le hI10.wf hle11 hσ', hSg']
          · rw [hfs.2, absF_le' hI10.wf hle11 hf']
        | _ => exact Sim.fail
  | _ => exact Sim.fail

/-! ## The walk -/

/-- **The walk over the arguments** `as` (of `infer_app`: nodes under the frame; of
`infer_val_full_x`: values), from a type and its origin; the result keeps the origin the walk
ends with. -/
def walkP2 (ops : AtomOps) (k : Nat) (wh2 : Nat → K Nat) (inf2 : Nat → Nat → K T2)
    (chk2 : T2 → Nat → K Bool) : T2 → Pend2 → List WArg → K (T2 × Pend2)
  | T, og, [] => pure (T, og)
  | .val t, _, a :: as =>
    walkVal2 ops k wh2 chk2 a t fun T og => walkP2 ops k wh2 inf2 chk2 T og as
  | .lamTy n f, og, a :: as =>
    walkLam2 ops k inf2 chk2 a n f og fun T og => walkP2 ops k wh2 inf2 chk2 T og as

/-- The arguments against L1's list of values and typing computations. -/
inductive WArgsR (env : Env) (tr : Nat → Option Snap) (s : State) :
    List WArg → List (Val × NM.M St TVal) → Prop
  | nil : WArgsR env tr s [] []
  | cons {a : WArg} {A : Val × NM.M St TVal} {as : List WArg} {AS : List (Val × NM.M St TVal)} :
    WArgR env tr s a A → WArgsR env tr s as AS → WArgsR env tr s (a :: as) (A :: AS)

theorem WArgsR.mono {s s' : State} (hI : Inv s) (hle : s.Le s') {as : List WArg}
    {AS : List (Val × NM.M St TVal)} (h : WArgsR env tr s as AS) : WArgsR env tr s' as AS := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons (h1.mono hI hle) ih

/-- The argument nodes against L1's list of values and typing computations. -/
inductive ArgsR (infS : Expr → Frame → Val → NM.M St TVal) (fr : Frame) (s : State) :
    List Nat → List (Val × NM.M St TVal) → Prop
  | nil : ArgsR infS fr s [] []
  | cons {a : Nat} {A : Val × NM.M St TVal} {as : List Nat} {AS : List (Val × NM.M St TVal)} :
    ArgR infS fr s a A → ArgsR infS fr s as AS → ArgsR infS fr s (a :: as) (A :: AS)

theorem ArgsR.mono {infS : Expr → Frame → Val → NM.M St TVal} {fr : Frame} {s s' : State}
    (hwf : s.WF) (hle : s.Le s') {as : List Nat} {AS : List (Val × NM.M St TVal)}
    (h : ArgsR infS fr s as AS) : ArgsR infS fr s' as AS := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons (h1.mono hwf hle) ih

theorem ArgsR.snoc {infS : Expr → Frame → Val → NM.M St TVal} {fr : Frame} {s : State}
    {as : List Nat} {AS : List (Val × NM.M St TVal)} {a : Nat} {A : Val × NM.M St TVal}
    (h : ArgsR infS fr s as AS) (ha : ArgR infS fr s a A) :
    ArgsR infS fr s (as ++ [a]) (AS ++ [A]) := by
  induction h with
  | nil => exact .cons ha .nil
  | cons h1 _ ih => exact .cons h1 ih

/-- **The walk on ids is L1's `walkPS`.** -/
theorem sim_walkP {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {O : OracleS St}
    {m k : Nat} {wh2 : Nat → K Nat}
    (hwh : RedSim env tr wh2 (whnfS (Policy.trace tr) O env m)) {inf2 : Nat → Nat → K T2}
    {infS : Expr → Frame → Val → NM.M St TVal} (hinf : InfSim env tr inf2 infS)
    {chk2 : T2 → Nat → K Bool} {chkS : Val → TVal → Val → NM.M St Bool}
    (hchk : ChkSim env tr chk2 chkS) :
    ∀ (as : List WArg) (AS : List (Val × NM.M St TVal)) (T : T2) (og : Pend2) (TX : TVal)
      (OG : Pend),
      Sim env tr (fun s => WArgsR env tr s as AS ∧ TPR s (T, og) (TX, OG))
        (walkP2 ops k wh2 inf2 chk2 T og as)
        (walkPS (rcS (Policy.trace tr)) (whnfS (Policy.trace tr) O env m) infS chkS TX OG AS)
        TPR
  | [], AS, T, og, TX, OG => by
    refine Sim.fix fun s0 hI0 ⟨has, hT⟩ => ?_
    cases has
    rw [walkPS_nil]
    have e2 : walkP2 ops k wh2 inf2 chk2 T og [] = pure (T, og) := by cases T <;> rfl
    rw [e2]
    exact Sim.pure (by rintro s - rfl; exact hT)
  | a :: as, AS, T, og, TX, OG => by
    refine Sim.fix fun s0 hI0 ⟨has, hT⟩ => ?_
    cases has with
    | @cons _ A _ AS' hA hAS =>
      have hC : ∀ s s', Inv s → s.Le s' → WArgsR env tr s as AS' → WArgsR env tr s' as AS' :=
        fun s s' hI hle hp => hp.mono hI hle
      have hcont : ∀ T og TX OG, Sim env tr
          (fun s => WArgsR env tr s as AS' ∧ TPR s (T, og) (TX, OG))
          (walkP2 ops k wh2 inf2 chk2 T og as)
          (walkPS (rcS (Policy.trace tr)) (whnfS (Policy.trace tr) O env m) infS chkS TX OG AS')
          TPR :=
        fun T og TX OG => sim_walkP hops hk hwh hinf hchk as AS' T og TX OG
      rw [walkPS_cons]
      cases T with
      | val t =>
        have hT1 : TR s0 (.val t) TX := hT.1
        obtain ⟨ht, hTX⟩ := hT1
        subst hTX
        rw [walkP2]
        exact (sim_walkVal hops hk hwh hchk hC hcont).pre (by
          rintro s - rfl; exact ⟨hAS, hA, ht, rfl⟩)
      | lamTy n f =>
        rw [walkP2]
        exact (sim_walkLam hops hk hinf hchk hC hcont).pre (by
          rintro s - rfl; exact ⟨hAS, hA, hT⟩)

/-- Argument nodes under a frame are arguments of the walk. -/
theorem ArgsR.toW {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {k : Nat}
    {inf2 : Nat → Nat → K T2} {infS : Expr → Frame → Val → NM.M St TVal}
    (hinf : InfSim env tr inf2 infS) {fe : Nat} {fr : Frame} {s : State} (hfe : FR s fe fr)
    {as : List Nat} {AS : List (Val × NM.M St TVal)} (h : ArgsR infS fr s as AS) :
    WArgsR env tr s (as.map (nodeArg ops k inf2 fe)) AS := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons (h1.toW hops hk hinf hfe) ih

/-! ## The application arm of the node step -/

/-- **The head and the argument nodes of an application node** (`infer_app`'s first loop,
`13_tc.pk:377-378`), with the node id as fuel. -/
def appSpine (s : State) : Nat → Nat → Nat × List Nat
  | 0, n => (n, [])
  | k + 1, n =>
    match nodeRow s n with
    | some (.app f x _) => ((appSpine s k f).1, (appSpine s k f).2 ++ [x])
    | _ => (n, [])

/-- `appSpine` is L1's `nodeArgs`: under a frame that covers the node, every argument
evaluates. -/
theorem appSpine_spec {s : State} (hI : Inv s) {inf : Expr → NM.M St TVal}
    {infS : Expr → Frame → Val → NM.M St TVal} {fr : Frame}
    (hinf : ∀ e v, infS e fr v = inf e) (hfr : WFs fr.slots) :
    ∀ (k n : Nat), n < k → n < s.nodes.size → Covers (absN s.atoms s.nodes n) fr.slots →
      ∃ AS, nodeArgs inf fr (absN s.atoms s.nodes n) =
          some (absN s.atoms s.nodes (appSpine s k n).1, AS) ∧
        (appSpine s k n).1 < s.nodes.size ∧
        Covers (absN s.atoms s.nodes (appSpine s k n).1) fr.slots ∧
        ArgsR infS fr s (appSpine s k n).2 AS
  | 0, n, h, _, _ => absurd h (Nat.not_lt_zero n)
  | k + 1, n, hk, hn, hcv => by
    obtain ⟨e, he⟩ := get_of_lt hn
    have hkids := hI.wf.nodes.kids n e he
    have habs := absN_eq (a := s.atoms) hkids he
    have hrd : nodeRow s n = some e.row := by simp [nodeRow, he]
    have leaf : (appSpine s (k + 1) n = (n, [])) →
        nodeArgs inf fr (absN s.atoms s.nodes n) = some (absN s.atoms s.nodes n, []) →
        ∃ AS, nodeArgs inf fr (absN s.atoms s.nodes n) =
            some (absN s.atoms s.nodes (appSpine s (k + 1) n).1, AS) ∧
          (appSpine s (k + 1) n).1 < s.nodes.size ∧
          Covers (absN s.atoms s.nodes (appSpine s (k + 1) n).1) fr.slots ∧
          ArgsR infS fr s (appSpine s (k + 1) n).2 AS := fun h1 h2 => by
      rw [h1]; exact ⟨[], h2, hn, hcv, .nil⟩
    cases hrow : e.row with
    | app f x hd =>
      have hf : f < n := hkids f (by rw [hrow]; simp [NRec.kids])
      have hx : x < n := hkids x (by rw [hrow]; simp [NRec.kids])
      have hN : absN s.atoms s.nodes n =
          .app (absN s.atoms s.nodes f) (absN s.atoms s.nodes x) := by rw [habs, hrow]; rfl
      rw [hN] at hcv ⊢
      have hcf : Covers (absN s.atoms s.nodes f) fr.slots :=
        hcv.mono fun i hi => by simp [Expr.hasLooseBVar, hi]
      have hcx : Covers (absN s.atoms s.nodes x) fr.slots :=
        hcv.mono fun i hi => by simp [Expr.hasLooseBVar, hi]
      obtain ⟨AS, h1, h2, h3, h4⟩ := appSpine_spec hI hinf hfr k f (by omega)
        (Nat.lt_trans hf hn) hcf
      obtain ⟨v, hv⟩ := eval_total (fr := fr) hcx (absN_noFvar hI.wf.nodes x)
      have hvd := (eval_rb ⟨hfr, hcx⟩ hv).2.2
      have e1 : appSpine s (k + 1) n = ((appSpine s k f).1, (appSpine s k f).2 ++ [x]) := by
        rw [appSpine, hrd, hrow]
      rw [e1]
      refine ⟨AS ++ [(v, inf (absN s.atoms s.nodes x))], ?_, h2, h3,
        h4.snoc ⟨_, ⟨Nat.lt_trans hx hn, rfl⟩, hcx, hv, hvd, (hinf _ _).symm⟩⟩
      rw [nodeArgs, h1, hv]
    | bvar i =>
      exact leaf (by rw [appSpine, hrd, hrow]) (by rw [habs, hrow]; rfl)
    | sort l =>
      exact leaf (by rw [appSpine, hrd, hrow]) (by rw [habs, hrow]; rfl)
    | const c ls =>
      exact leaf (by rw [appSpine, hrd, hrow]) (by rw [habs, hrow]; rfl)
    | lam a b =>
      exact leaf (by rw [appSpine, hrd, hrow]) (by rw [habs, hrow]; rfl)
    | pi a b =>
      exact leaf (by rw [appSpine, hrd, hrow]) (by rw [habs, hrow]; rfl)
    | letE a b c =>
      exact leaf (by rw [appSpine, hrd, hrow]) (by rw [habs, hrow]; rfl)
    | lit kd x =>
      exact leaf (by rw [appSpine, hrd, hrow]) (by rw [habs, hrow]; rfl)
    | proj a i b =>
      exact leaf (by rw [appSpine, hrd, hrow]) (by rw [habs, hrow]; rfl)

theorem nodeStepS_app {σ : Type} (env : Env) (gm : Val → Nat → NM.M σ Bool → NM.M σ Bool)
    (rc : Expr → Frame → NM.M σ Unit)
    (wh : Val → NM.M σ Val) (infn : Expr → Frame → NM.M σ (TVal × Pend))
    (chk : Val → TVal → Val → NM.M σ Bool) (infv : Val → NM.M σ Val) (g a : Expr) (fr : Frame) :
    nodeStepS env gm rc wh infn chk infv (.app g a) fr =
      (match nodeArgs (fun x => dropN infn x fr) fr (.app g a) with
        | some (h, as) =>
          infn h fr >>= fun Th => walkS rc wh (fun e fr _ => dropN infn e fr) chk Th as
        | none => M.fail) := by
  rw [nodeStepS]
  generalize nodeArgs (fun x => dropN infn x fr) fr (.app g a) = o
  cases o with
  | none => rfl
  | some p => cases p; rfl

/-- A node walk with origins simulates L1's. -/
def InfNSim (env : Env) (tr : Nat → Option Snap) (infn2 : Nat → Nat → K (T2 × Pend2))
    (infnS : Expr → Frame → NM.M St (TVal × Pend)) : Prop :=
  ∀ n f e fr, Covers e fr.slots →
    Sim env tr (fun s => NR s n e ∧ FR s f fr) (infn2 n f) (infnS e fr) TPR

/-- The type of a node, without the origin. -/
def dropN2 (infn2 : Nat → Nat → K (T2 × Pend2)) (n f : Nat) : K T2 :=
  infn2 n f >>= fun p => pure p.1

theorem InfNSim.drop {infn2 : Nat → Nat → K (T2 × Pend2)}
    {infnS : Expr → Frame → NM.M St (TVal × Pend)} (h : InfNSim env tr infn2 infnS) :
    InfSim env tr (dropN2 infn2) fun e fr _ => dropN infnS e fr := by
  intro n f e fr X hcv
  refine Sim.bind (h n f e fr hcv) fun p P => ?_
  exact Sim.pure fun s _ hp => hp.1.1

/-- **The `N_APP` arm of `infer`** (`infer_app`, `13_tc.pk:373-440`, without the telescope
mode): the head node is typed with its origin, then the walk over the argument nodes, all under
the node's frame. -/
def inferApp2 (ops : AtomOps) (k : Nat) (wh2 : Nat → K Nat)
    (infn2 : Nat → Nat → K (T2 × Pend2)) (chk2 : T2 → Nat → K Bool) (n f : Nat) :
    K (T2 × Pend2) :=
  K.read (fun s => appSpine s (n + 1) n) >>= fun p =>
    infn2 p.1 f >>= fun Th =>
      walkP2 ops k wh2 (dropN2 infn2) chk2 Th.1 Th.2
        (p.2.map (nodeArg ops k (dropN2 infn2) f))

/-- **The application arm is L1's** (`nodeStepS` at an application: `nodeArgs`, the head's
type, `walkS`). -/
theorem sim_inferApp {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {O : OracleS St}
    {m k : Nat} {wh2 : Nat → K Nat}
    (hwh : RedSim env tr wh2 (whnfS (Policy.trace tr) O env m))
    {infn2 : Nat → Nat → K (T2 × Pend2)} {infnS : Expr → Frame → NM.M St (TVal × Pend)}
    (hinf : InfNSim env tr infn2 infnS) {chk2 : T2 → Nat → K Bool}
    {chkS : Val → TVal → Val → NM.M St Bool} (hchk : ChkSim env tr chk2 chkS)
    {infvS : Val → NM.M St Val} {n f : Nat} {g a : Expr} {fr : Frame}
    (hcv : Covers (.app g a) fr.slots) :
    Sim env tr (fun s => NR s n (.app g a) ∧ FR s f fr)
      (inferApp2 ops k wh2 infn2 chk2 n f)
      (nodeStepS env (guardMemoS (Policy.trace tr)) (rcS (Policy.trace tr)) (whnfS (Policy.trace tr) O env m) infnS chkS infvS
        (.app g a) fr) TPR := by
  rw [nodeStepS_app]
  unfold inferApp2
  refine Sim.readL fun s0 hI0 ⟨hn, hf⟩ => ?_
  have hfw : WFs fr.slots := by rw [← hf.2]; exact hI0.cov.slots hI0.wf f
  obtain ⟨AS, h1, h2, h3, h4⟩ := appSpine_spec hI0 (inf := fun x => dropN infnS x fr)
    (infS := fun e fr _ => dropN infnS e fr) (fun _ _ => rfl) hfw (n + 1) n (Nat.lt_succ_self n)
    hn.1 (by rw [hn.2]; exact hcv)
  rw [hn.2] at h1
  rw [h1]
  dsimp only
  refine Sim.bindF ((hinf _ f _ fr h3).pre (by rintro s - rfl; exact ⟨⟨h2, rfl⟩, hf⟩))
    fun Th TH s1 hI1 hle1 hTh => ?_
  exact (sim_walkP hops hk hwh hinf.drop hchk _ AS Th.1 Th.2 TH.1 TH.2).pre (by
    rintro s - rfl
    exact ⟨(h4.mono hI0.wf hle1).toW hops hk hinf.drop (hf.mono hI0.wf hle1), hTh⟩)

/-! ## The node step -/

/-- A type without origin. -/
def noOg2 (c : K T2) : K (T2 × Pend2) := c >>= fun T => pure (T, none)

theorem sim_noOg {pre : State → Prop} {c2 : K T2} {cS : NM.M St TVal}
    (h : Sim env tr pre c2 cS TR) : Sim env tr pre (noOg2 c2) (noOg cS) TPR :=
  Sim.bind h fun T _ => Sim.pure fun _ _ hp => ⟨hp.1, ⟨trivial, rfl⟩, by cases T <;> trivial⟩

/-- **One step of the node walk** (`infer` after the `T_TYT` miss, `13_tc.pk:565-614`), by the
row of the node, under the frame trimmed for it.  The projection arm (`infer_proj` with its
guard) is a parameter. -/
def nodeStep2 (ops : AtomOps) (lo : LvlOps) (k : Nat) (wh2 : Nat → K Nat)
    (infn2 : Nat → Nat → K (T2 × Pend2)) (chk2 : T2 → Nat → K Bool)
    (proj2 : Nat → Nat → K (T2 × Pend2)) (n f : Nat) : K (T2 × Pend2) :=
  K.read (fun s => nodeRow s n) >>= fun r =>
    match r with
    | some (.lam dn bn) => noOg2 (inferLam2 ops k wh2 (dropN2 infn2) n dn bn f)
    | some (.pi dn bn) => noOg2 (inferPi2 ops lo k wh2 (dropN2 infn2) dn bn f)
    | some (.letE tn vn bn) => noOg2 (inferLet2 ops k wh2 (dropN2 infn2) chk2 tn vn bn f)
    | some (.app _ _ _) => inferApp2 ops k wh2 infn2 chk2 n f
    | some (.proj _ _ _) => proj2 n f
    | _ => K.fail .internal

/-- **The node step on ids is L1's `nodeStepS`**, for every projection arm that simulates
L1's. -/
theorem sim_nodeStep {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {lo : LvlOps}
    (hlo : lo.OK) {O : OracleS St} {m k : Nat} {wh2 : Nat → K Nat}
    (hwh : RedSim env tr wh2 (whnfS (Policy.trace tr) O env m))
    {infn2 : Nat → Nat → K (T2 × Pend2)} {infnS : Expr → Frame → NM.M St (TVal × Pend)}
    (hinf : InfNSim env tr infn2 infnS) {chk2 : T2 → Nat → K Bool}
    {chkS : Val → TVal → Val → NM.M St Bool} (hchk : ChkSim env tr chk2 chkS)
    {infvS : Val → NM.M St Val} {proj2 : Nat → Nat → K (T2 × Pend2)}
    (hproj : ∀ n f sn i x fr, Covers (.proj sn i x) fr.slots →
      Sim env tr (fun s => NR s n (.proj sn i x) ∧ FR s f fr) (proj2 n f)
        (nodeStepS env (guardMemoS (Policy.trace tr)) (rcS (Policy.trace tr)) (whnfS (Policy.trace tr) O env m) infnS chkS
          infvS (.proj sn i x) fr) TPR)
    (n f : Nat) (e : Expr) (fr : Frame) (hcv : Covers e fr.slots) :
    Sim env tr (fun s => NR s n e ∧ FR s f fr) (nodeStep2 ops lo k wh2 infn2 chk2 proj2 n f)
      (nodeStepS env (guardMemoS (Policy.trace tr)) (rcS (Policy.trace tr)) (whnfS (Policy.trace tr) O env m) infnS chkS infvS
        e fr) TPR := by
  unfold nodeStep2
  refine Sim.readL fun s0 hI0 ⟨hn, hf⟩ => ?_
  obtain ⟨en, hen⟩ := get_of_lt hn.1
  have hkids := hI0.wf.nodes.kids n en hen
  have hrow : nodeRow s0 n = some en.row := by simp [nodeRow, hen]
  have habs := absN_eq (a := s0.atoms) hkids hen
  rw [hn.2] at habs
  have hkid : ∀ x ∈ en.row.kids, NR s0 x (absN s0.atoms s0.nodes x) :=
    fun x hx => ⟨Nat.lt_trans (hkids x hx) hn.1, rfl⟩
  have hfr : FR s0 f ⟨fr.inst, fr.slots⟩ := hf
  rw [hrow]
  cases hr : en.row with
  | lam dn bn =>
    rw [hr] at habs hkid
    obtain rfl : e = .lam (absN s0.atoms s0.nodes dn) (absN s0.atoms s0.nodes bn) := habs
    dsimp only
    exact sim_noOg ((sim_inferLam hops hk hwh hinf.drop hcv).pre (by
      rintro s - rfl
      exact ⟨hn, hkid dn (by simp [NRec.kids]), hkid bn (by simp [NRec.kids]), hfr⟩))
  | pi dn bn =>
    rw [hr] at habs hkid
    obtain rfl : e = .forallE (absN s0.atoms s0.nodes dn) (absN s0.atoms s0.nodes bn) := habs
    dsimp only
    exact sim_noOg ((sim_inferPi hops hk hlo hwh hinf.drop hcv).pre (by
      rintro s - rfl
      exact ⟨hkid dn (by simp [NRec.kids]), hkid bn (by simp [NRec.kids]), hfr⟩))
  | letE tn vn bn =>
    rw [hr] at habs hkid
    obtain rfl : e = .letE (absN s0.atoms s0.nodes tn) (absN s0.atoms s0.nodes vn)
      (absN s0.atoms s0.nodes bn) := habs
    dsimp only
    exact sim_noOg ((sim_inferLet hops hk hwh hinf.drop hchk hcv).pre (by
      rintro s - rfl
      exact ⟨hkid tn (by simp [NRec.kids]), hkid vn (by simp [NRec.kids]),
        hkid bn (by simp [NRec.kids]), hfr⟩))
  | app g a hd =>
    rw [hr] at habs
    obtain rfl : e = .app (absN s0.atoms s0.nodes g) (absN s0.atoms s0.nodes a) := habs
    show Sim env tr _ (inferApp2 ops k wh2 infn2 chk2 n f) _ _
    refine Sim.pre (pre' := fun s => NR s n (.app (absN s0.atoms s0.nodes g)
      (absN s0.atoms s0.nodes a)) ∧ FR s f fr) (sim_inferApp hops hk hwh hinf hchk hcv) ?_
    rintro s - rfl
    exact ⟨hn, hf⟩
  | proj sn i x =>
    rw [hr] at habs
    obtain rfl : e = .proj (s0.atoms.name sn) i (absN s0.atoms s0.nodes x) := habs
    dsimp only
    exact (hproj n f _ i _ fr hcv).pre (by rintro s - rfl; exact ⟨hn, hf⟩)
  | bvar i => exact Sim.fail
  | sort l => exact Sim.fail
  | const c ls => exact Sim.fail
  | lit kd x => exact Sim.fail

end

end NM.L2

#print axioms NM.L2.sim_walkVal
#print axioms NM.L2.sim_walkLam
#print axioms NM.L2.sim_walkP
#print axioms NM.L2.sim_inferApp
#print axioms NM.L2.sim_nodeStep
