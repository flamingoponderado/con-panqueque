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

/-- **`check_arg`** (`13_tc.pk:295-307`): identical ids are accepted; a λ-type is checked after
the argument has been evaluated (for a depth `check_lam` does not read), a value type is
converted. -/
def checkArg2 (ops : AtomOps) (k : Nat) (chk2 : T2 → Nat → K Bool) (a fe : Nat) (Ta : T2)
    (d : Nat) : K Bool :=
  match Ta with
  | .val _ => idChk2 chk2 Ta d
  | .lamTy _ _ => K.lift (eval ops false k a fe) >>= fun _ => idChk2 chk2 Ta d

theorem sim_checkArg {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {k : Nat}
    {chk2 : T2 → Nat → K Bool} {chkS : Val → TVal → Val → NM.M St Bool}
    (hchk : ChkSim env tr chk2 chkS) {a fe : Nat} {ea : Expr} {fr : Frame} {X : Val}
    (hca : Covers ea fr.slots) (hea : NM.eval ea fr = some X) (Ta : T2) (d : Nat) (TA : TVal)
    (D : Val) :
    Sim env tr (fun s => NR s a ea ∧ FR s fe fr ∧ TR s Ta TA ∧ VR s d D)
      (checkArg2 ops k chk2 a fe Ta d) (idChk chkS X TA D) fun _ r r' => r' = r := by
  cases Ta with
  | val ta => exact (sim_idChk hchk (.val ta) d X TA D).pre fun s _ hp => ⟨hp.2.2.1, hp.2.2.2⟩
  | lamTy n f =>
    refine Sim.fix fun s0 hI0 ⟨hna, hfe, hT, hd⟩ => ?_
    show Sim env tr _ (K.lift (eval ops false k a fe) >>= fun _ => idChk2 chk2 (.lamTy n f) d) _ _
    refine Sim.bindLF (b := X) (R := VR) ((sim_evalP hops hk hca hea).pre (by
      rintro s - rfl; exact ⟨hna, hfe⟩)) fun _ s1 hI1 hle1 _ => ?_
    exact (sim_idChk hchk (.lamTy n f) d X TA D).pre (by
      rintro s - rfl; exact ⟨hT.mono hI0.wf hle1, hd.mono hI0.wf hle1⟩)

/-! ## The step at a type value -/

/-- Bit 0 of a node's mask: does the body mention its variable? (`NMASK(NB(VA(w))) & 1`.) -/
def usesVar (s : State) (n : Nat) : Bool :=
  match s.nodes[n]? with
  | some e => e.mask.keep 0
  | none => false

/-- **`infer_app_step` at a type value** (`13_tc.pk:361-371`, `pi_cod_walk` with `lam == 0`,
`pi_cod_og(w, x, 1)`): the argument `a` under the frame `fe`. -/
def walkVal2 (ops : AtomOps) (k : Nat) (wh2 : Nat → K Nat) (inf2 : Nat → Nat → K T2)
    (chk2 : T2 → Nat → K Bool) (fe t a : Nat) (cont : T2 → Pend2 → K γ) : K γ :=
  ensurePi2 wh2 t >>= fun w =>
    K.read (fun s => rowD s w) >>= fun r =>
      match r with
      | .pi pn pf =>
        K.read (fun s => nodeRow s pn) >>= fun nr =>
          match nr with
          | some (.pi pd pb) =>
            K.snap >>= fun _ =>
              inf2 a fe >>= fun Ta =>
                K.lift (eval ops false k pd pf) >>= fun d =>
                  checkArg2 ops k chk2 a fe Ta d >>= fun r =>
                    match r with
                    | true =>
                      K.read (fun s => usesVar s pb) >>= fun u =>
                        (if u = true then K.lift (eval ops false k a fe) else pure 0) >>= fun va =>
                          K.lift (frMake pf pb [va]) >>= fun f2 =>
                            K.hook (eval ops true k pb f2) >>= fun c => cont (.val c) none
                    | false => K.fail .internal
          | _ => K.fail .internal
      | _ => K.fail .internal

/-- **The step at a type value is L1's.** -/
theorem sim_walkVal {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {O : OracleS St}
    {m k : Nat} {wh2 : Nat → K Nat}
    (hwh : RedSim env tr wh2 (whnfS (Policy.trace tr) O env m)) {inf2 : Nat → Nat → K T2}
    {infS : Expr → Frame → Val → NM.M St TVal} (hinf : InfSim env tr inf2 infS)
    {chk2 : T2 → Nat → K Bool} {chkS : Val → TVal → Val → NM.M St Bool}
    (hchk : ChkSim env tr chk2 chkS) {fe t a : Nat} {fr : Frame} {T : Val}
    {A : Val × NM.M St TVal} {C : State → Prop} (hC : ∀ s s', Inv s → s.Le s' → C s → C s')
    {cont2 : T2 → Pend2 → K γ} {contS : TVal → Pend → NM.M St δ} {Q : State → γ → δ → Prop}
    (hcont : ∀ T og TX OG, Sim env tr (fun s => C s ∧ TPR s (T, og) (TX, OG)) (cont2 T og)
      (contS TX OG) Q) :
    Sim env tr (fun s => C s ∧ FR s fe fr ∧ ArgR infS fr s a A ∧ VR s t T)
      (walkVal2 ops k wh2 inf2 chk2 fe t a cont2)
      (walkValS (rcS (Policy.trace tr)) (whnfS (Policy.trace tr) O env m) chkS T A contS) Q := by
  obtain ⟨Av, Ac⟩ := A
  refine Sim.fix fun s0 hI0 ⟨hC0, hfe, ⟨ea, hna, hca, hea, hAd, hA2⟩, ht⟩ => ?_
  dsimp only at hea hAd hA2
  subst hA2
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
  refine Sim.bindF ((hinf a fe ea fr Av hca).pre (by
    rintro s - rfl; exact ⟨hna.mono hI0.wf hle02, hfe.mono hI0.wf hle02⟩))
    fun Ta TA s3 hI3 hle3 hTa => ?_
  have hle03 := hle02.trans hle3
  have hle13 := hle2.trans hle3
  refine Sim.bindLF (b := dom) (R := VR)
    ((sim_evalP (fr := ⟨fr'.inst, fr'.slots⟩) hops hk hcd' hdom).pre (by
      rintro s - rfl; exact ⟨hnpd.mono hI1.wf hle13, hpf.mono hI1.wf hle13⟩))
    fun d s4 hI4 hle4 hd => ?_
  have hle04 := hle03.trans hle4
  have hle14 := hle13.trans hle4
  refine Sim.bindF ((sim_checkArg hops hk hchk hca hea Ta d TA dom).pre (by
    rintro s - rfl
    exact ⟨hna.mono hI0.wf hle04, hfe.mono hI0.wf hle04, hTa.mono hI3.wf hle4, hd⟩))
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
      refine Sim.bindLF (b := Av) (R := VR) ((sim_evalP hops hk hca hea).pre (by
        rintro s - rfl; exact ⟨hna.mono hI0.wf hle05, hfe.mono hI0.wf hle05⟩))
        fun va s6 hI6 hle6 hva => ?_
      refine Sim.bindLF (b := trimFor b' ⟨fr'.inst, Av :: fr'.slots⟩) (R := FR)
        ((sim_frOpen (fr := fr')).pre (by
          rintro s - rfl
          exact ⟨hnpb.mono hI1.wf (hle15.trans hle6), hpf.mono hI1.wf (hle15.trans hle6), hva⟩))
        fun f2 s7 hI7 hle7 hf2 => ?_
      exact tail s7 f2 hI7 ((hle05.trans hle6).trans hle7) ((hle15.trans hle6).trans hle7) hf2
    | false =>
      rw [if_neg (by decide)]
      refine Sim.bindLF (b := ()) (R := fun _ va _ => va = 0) (Sim.pure fun _ _ _ => rfl)
        fun va s6 hI6 hle6 hva => ?_
      subst hva
      refine Sim.bindLF (b := trimFor b' ⟨fr'.inst, Av :: fr'.slots⟩) (R := FR)
        ((sim_frOpen0 (fr := fr') hbit).pre (by
          rintro s - rfl
          exact ⟨hnpb.mono hI1.wf (hle15.trans hle6), hpf.mono hI1.wf (hle15.trans hle6)⟩))
        fun f2 s7 hI7 hle7 hf2 => ?_
      exact tail s7 f2 hI7 ((hle05.trans hle6).trans hle7) ((hle15.trans hle6).trans hle7) hf2

end

end NM.L2

#print axioms NM.L2.sim_walkVal
