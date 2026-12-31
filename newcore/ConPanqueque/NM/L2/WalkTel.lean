import ConPanqueque.NM.L2.Walk
import ConPanqueque.NM.L2.EvalNS

/-!
# NM/L2/WalkTel: the walk of `infer_app` with its telescope

`infer_app` (`13_tc.pk`) does not make the type between two binders of one telescope: it keeps the `∀` node reached, the frame of the first `∀` and the
arguments met since, evaluates each domain under them (`eval_n`), and makes the type (`evalw_n`) only where the telescope ends, where a mask overflows,
after 16 arguments, or after the last argument.

* `WSt`: a type, or a telescope that is open;
* `telArg2`: one argument at an open telescope; `walkT2`: the walk;
* **`sim_walkT`**: it is L1's `walkPS`, which makes every type.
-/

namespace NM.L2
open ConLeche

/-- The state of the walk: the type reached, or an open telescope: the `∀` node, the frame, the arguments since. -/
inductive WSt
  | ty (T : T2) (og : Pend2)
  | tel (pn pf : Nat) (P : List Nat)

/-- The walk opens a telescope at the `∀` row `w`. -/
def telRd (s : State) (w : Nat) : Option (Nat × Nat) :=
  match rowD s w with
  | .pi pn pf =>
    match nodeRow s pn with
    | some (.pi _ b) => if ovfN s pn = true ∨ ovfN s b = true then none else some (pn, pf)
    | _ => none
  | _ => none

/-- The telescope goes on at the node `pb` after `j` arguments. -/
def telMore (s : State) (pb j : Nat) (last : Bool) : Bool :=
  match nodeRow s pb with
  | some (.pi _ b) => !last && !ovfN s b && decide (j < 16)
  | _ => false

section
variable {env : Env} {tr : Nat → Option Snap} {γ δ : Type}

/-- **One argument at an open telescope.** -/
def telArg2 (ops : AtomOps) (k : Nat) (chk2 : T2 → Nat → K Bool) (pn pf : Nat) (P : List Nat) (g : WArg) (last : Bool) (cont : WSt → K γ) : K γ :=
  K.read (fun s => nodeRow s pn) >>= fun nr =>
    match nr with
    | some (.pi pd pb) =>
      K.snap >>= fun _ =>
        g.ty >>= fun Ta =>
          K.lift (evalN ops false k pd pf P) >>= fun d =>
            checkArg2 chk2 g Ta d >>= fun r =>
              match r with
              | true =>
                K.read (fun s => usesVar s pb) >>= fun u =>
                  (if u = true then g.val else g.val0) >>= fun va =>
                    K.read (fun s => telMore s pb (P.length + 1) last) >>= fun more =>
                      match more with
                      | true => K.snap >>= fun _ => cont (.tel pb pf (P ++ [va]))
                      | false => K.hook (evalN ops true k pb pf (P ++ [va])) >>= fun c => cont (.ty (.val c) none)
              | false => K.fail .internal
    | _ => K.fail .internal

/-- **The walk of `infer_app`.** -/
def walkT2 (ops : AtomOps) (k : Nat) (wh2 : Nat → K Nat) (inf2 : Nat → Nat → K T2) (chk2 : T2 → Nat → K Bool) : List WArg → WSt → K (T2 × Pend2)
  | [], .ty T og => pure (T, og)
  | [], .tel _ _ _ => K.fail .internal
  | a :: as, .ty (.val t) _ =>
    ensurePi2 wh2 t >>= fun w =>
      K.read (fun s => telRd s w) >>= fun q =>
        match q with
        | some (pn, pf) => telArg2 ops k chk2 pn pf [] a as.isEmpty fun S => walkT2 ops k wh2 inf2 chk2 as S
        | none => walkPi2 ops k chk2 a w fun T og => walkT2 ops k wh2 inf2 chk2 as (.ty T og)
  | a :: as, .ty (.lamTy n f) og => walkLam2 ops k inf2 chk2 a n f og fun T og => walkT2 ops k wh2 inf2 chk2 as (.ty T og)
  | a :: as, .tel pn pf P => telArg2 ops k chk2 pn pf P a as.isEmpty fun S => walkT2 ops k wh2 inf2 chk2 as S

/-! ### The simulation -/

theorem nodeRow_get {s : State} {n : Nat} {r : NRec} (h : nodeRow s n = some r) : ∃ e, s.nodes[n]? = some e ∧ e.row = r := by
  unfold nodeRow at h
  cases hg : s.nodes[n]? with
  | none => rw [hg] at h; exact nomatch h
  | some e => rw [hg] at h; exact ⟨e, rfl, Option.some.inj h⟩

/-- An open telescope and the type L1 has made there. -/
structure Pnd (s : State) (pn pf : Nat) (P : List Nat) (X : Val) : Prop where
  n : pn < s.nodes.size
  f : pf < s.frames.size
  lt : ∀ x ∈ P, x < s.vals.size
  pi : ∃ pd pb, nodeRow s pn = some (.pi pd pb) ∧ ovfN s pb = false
  cov : Covers (absN s.atoms s.nodes pn) (absFP s pf P).slots
  ev : ∃ ty b G, absN s.atoms s.nodes pn = .forallE ty b ∧ X = .pi ty b G.inst G.slots ∧ trimFor (.forallE ty b) G = trimFor (.forallE ty b) (absFP s pf P)

theorem Pnd.mono {s s' : State} (hwf : s.WF) (hle : s.Le s') {pn pf : Nat} {P : List Nat} {X : Val} (h : Pnd s pn pf P X) : Pnd s' pn pf P X := by
  have eF := absFP_le hwf hle h.f h.lt
  have eN := absN_le hwf hle h.n
  obtain ⟨pd, pb, h1, h2⟩ := h.pi
  refine ⟨hle.nlt h.n, hle.flt h.f, fun x hx => hle.vlt (h.lt x hx), ?_, ?_, ?_⟩
  · obtain ⟨e, he, hrow⟩ := nodeRow_get h1
    refine ⟨pd, pb, by unfold nodeRow; rw [hle.nodes _ _ he]; exact congrArg some hrow, ?_⟩
    unfold ovfN at h2 ⊢
    split at h2
    · rename_i e' he'; rw [hle.nodes _ _ he']; exact h2
    · exact nomatch h2
  · rw [eN, eF]; exact h.cov
  · rw [eN, eF]; exact h.ev

/-- The state of the walk against L1's. -/
def WStR (s : State) (S : WSt) (X : TVal × Pend) : Prop :=
  match S with
  | .ty T og => TPR s (T, og) X
  | .tel pn pf P => ∃ Y, X.1 = .val Y ∧ Pnd s pn pf P Y

theorem keep_ty {ty b : Expr} {i : Nat} (h : (nmask ty).keep i = true) : (nmask (.forallE ty b)).keep i = true := by
  have k : ((nmask ty).or ((nmask b).down (nfar b))).keep i = true := by rw [Mask.keep_or, h, Bool.true_or]
  cases ho : (nmask ty).ovf with
  | false =>
    have := keep_lt_rng ho h
    exact Mask.keep_clip (by show i < max _ _; omega) k
  | true =>
    have := ovf_rng ho
    show ((((nmask ty).or ((nmask b).down (nfar b))).clip (max (rng ty) (rng b - 1 + rng b / 65535)))).keep i = true
    unfold Mask.clip
    rw [ite_eq_right (by omega)]; exact k

/-- **One argument at an open telescope is L1's step at the type made there.** -/
theorem sim_telArg {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {k : Nat} {chk2 : T2 → Nat → K Bool} {chkS : Val → TVal → Val → NM.M St Bool}
    (hchk : ChkSim env tr chk2 chkS) {g : WArg} {pn pf : Nat} {P0 : List Nat} {last : Bool} {W : Val} {A : Val × NM.M St TVal} {C : State → Prop}
    (hC : ∀ s s', Inv s → s.Le s' → C s → C s')
    {cont2 : WSt → K γ} {contS : TVal → Pend → NM.M St δ} {Q : State → γ → δ → Prop}
    (hcont : ∀ S TX OG, Sim env tr (fun s => C s ∧ WStR s S (TX, OG)) (cont2 S) (contS TX OG) Q) :
    Sim env tr (fun s => C s ∧ WArgR env tr s g A ∧ Pnd s pn pf P0 W) (telArg2 ops k chk2 pn pf P0 g last cont2)
      (walkPiS (rcS (Policy.trace tr)) chkS W A contS) Q := by
  obtain ⟨Av, Ac⟩ := A
  refine Sim.fix fun s0 hI0 ⟨hC0, ⟨P, hP0, hPm, hAd, hgt, hgv, hgv0⟩, hp⟩ => ?_
  dsimp only at hAd hgt hgv hgv0
  obtain ⟨pd, pb, hnr, ho⟩ := hp.pi
  obtain ⟨e, he, hrow⟩ := nodeRow_get hnr
  have hkids := hI0.wf.nodes.kids pn e he
  have hpd : pd < s0.nodes.size := Nat.lt_trans (hkids pd (by rw [hrow]; simp [NRec.kids])) hp.n
  obtain ⟨hpb, ho⟩ := ovfN_eq hI0.wf ho
  have hN : absN s0.atoms s0.nodes pn = .forallE (absN s0.atoms s0.nodes pd) (absN s0.atoms s0.nodes pb) := by rw [absN_eq hkids he, hrow]; rfl
  have hcv := hp.cov
  obtain ⟨ty', b', G, hN', hW, hG⟩ := hp.ev
  rw [hN] at hcv
  obtain ⟨rfl, rfl⟩ : absN s0.atoms s0.nodes pd = ty' ∧ absN s0.atoms s0.nodes pb = b' := by rw [hN] at hN'; exact ⟨(Expr.forallE.inj hN').1, (Expr.forallE.inj hN').2⟩
  have hFty : (absN s0.atoms s0.nodes pd).hasFvar = false := absN_noFvar hI0.wf.nodes pd
  have hFb : (absN s0.atoms s0.nodes pb).hasFvar = false := absN_noFvar hI0.wf.nodes pb
  have hcd : Covers (absN s0.atoms s0.nodes pd) (absFP s0 pf P0).slots := hcv.mono fun i hi => by simp [Expr.hasLooseBVar, hi]
  have hcb : Covers (absN s0.atoms s0.nodes pb) (Av :: (absFP s0 pf P0).slots) := Covers.cons (fun i hi => by simp [Expr.hasLooseBVar, hi]) hcv hAd
  obtain ⟨dom, hdom⟩ := eval_total (fr := absFP s0 pf P0) hcd hFty
  obtain ⟨cod, hcod⟩ := eval_total (fr := ⟨(absFP s0 pf P0).inst, Av :: (absFP s0 pf P0).slots⟩) hcb hFb
  have hdT : NM.eval (absN s0.atoms s0.nodes pd) ⟨G.inst, G.slots⟩ = some dom := by
    rw [← hdom, ← eval_trim _ ⟨G.inst, G.slots⟩, ← trimFor_sub (e' := .forallE (absN s0.atoms s0.nodes pd) (absN s0.atoms s0.nodes pb)) (fun i h => keep_ty h) (fun h => by simp [Expr.hasLevelParam, h]),
      show trimFor _ (⟨G.inst, G.slots⟩ : Frame) = _ from hG, trimFor_sub (fun i h => keep_ty h) (fun h => by simp [Expr.hasLevelParam, h]), eval_trim]
  have hcT : trimFor (absN s0.atoms s0.nodes pb) ⟨G.inst, Av :: G.slots⟩ = trimFor (absN s0.atoms s0.nodes pb) ⟨(absFP s0 pf P0).inst, Av :: (absFP s0 pf P0).slots⟩ := by
    rw [← trim_next (ty := absN s0.atoms s0.nodes pd) Av ho, hG, trim_next Av ho]
  unfold telArg2
  refine Sim.readL fun s0' _ hs => ?_
  subst hs
  rw [hnr, hW]
  unfold walkPiS
  dsimp only
  rw [hdT]
  dsimp only
  rw [hcT]
  rw [show NM.eval (absN s0'.atoms s0'.nodes pb) (trimFor (absN s0'.atoms s0'.nodes pb) ⟨(absFP s0' pf P0).inst, Av :: (absFP s0' pf P0).slots⟩) = some cod by rw [eval_trim]; exact hcod]
  dsimp only
  refine Sim.bindF sim_snap fun _ _ s1 hI1 hle1 _ => ?_
  refine Sim.bindF (hgt.pre (by rintro s - rfl; exact hPm _ _ hI0 hle1 hP0)) fun Ta TA s2 hI2 hle2 hTa => ?_
  have hle02 := hle1.trans hle2
  have eF2 := absFP_le hI0.wf hle02 hp.f hp.lt
  refine Sim.bindLF (b := dom) (R := VR) ?_ fun d s3 hI3 hle3 hd => ?_
  · refine Sim.lift fun s v s' hI hs hm => ?_
    subst hs
    obtain ⟨fr0, hfr0⟩ := get_of_lt (hle02.flt hp.f)
    have hP2 : ∀ x ∈ P0, x < s.vals.size := fun x hx => hle02.vlt (hp.lt x hx)
    have eN2 := absN_le hI0.wf hle02 hpd
    obtain ⟨hle, hwf, hc, h0, hv, hev, hfr⟩ := evalN_sim hops hI.wf hI.cok hfr0 hP2 hm
    obtain ⟨more, e1, e2, -⟩ := hfr.org
    refine ⟨hle, hwf, hc, hfr.inj hk hI.inj, hfr.t, by rw [e1, e2 rfl]; rfl, evalN_rcov hops hI.wf hI.cok hI.cov hfr0 hP2 (by rw [eN2, eF2]; exact hcd) hm, ⟨h0, hv⟩, ?_⟩
    rw [eN2, eF2, hdom] at hev
    exact (Option.some.inj hev).symm
  have hle03 := hle02.trans hle3
  refine Sim.bindF ((sim_checkArg hchk hgv Ta d TA dom).pre (by
    rintro s - rfl
    exact ⟨hPm _ _ hI0 hle03 hP0, hTa.mono hI2.wf hle3, hd⟩)) fun r r' s4 hI4 hle4 hr => ?_
  subst hr
  have hle04 := hle03.trans hle4
  cases r' with
  | false => exact Sim.fail
  | true =>
    dsimp only
    refine Sim.readL fun s4' _ hs => ?_
    subst hs
    have hu : usesVar s4' pb = (nmask (absN s0'.atoms s0'.nodes pb)).keep 0 := by
      obtain ⟨eb, heb⟩ := get_of_lt (hle04.nlt hpb)
      unfold usesVar
      rw [heb]
      dsimp only
      rw [hI4.wf.nodes.mask pb eb heb, absN_le hI0.wf hle04 hpb]
    rw [hu]
    -- the value of the argument, or none where the body does not mention it
    refine Sim.bindLF (b := Av) (R := fun s v X => v < s.vals.size ∧ (absV s v = X ∨ (nmask (absN s0'.atoms s0'.nodes pb)).keep 0 = false)) ?_ fun va s5 hI5 hle5 hva => ?_
    · cases hbit : (nmask (absN s0'.atoms s0'.nodes pb)).keep 0 with
      | true =>
        rw [ite_eq_left rfl]
        exact (hgv.pre (by rintro s - rfl; exact hPm _ _ hI0 hle04 hP0)).weaken (fun _ _ h => h) fun s v X hI h => ⟨h.1.2, .inl h.2⟩
      | false =>
        rw [ite_eq_right (by decide)]
        refine (hgv0.pre (by rintro s - rfl; exact hPm _ _ hI0 hle04 hP0)).weaken (fun _ _ h => h) fun s v X hI h => ⟨?_, .inr rfl⟩
        rcases h with rfl | h
        · exact lt_of_get hI.wf.v0
        · exact h.1.2
    have hle05 := hle04.trans hle5
    have eF5 : absFP s5 pf (P0 ++ [va]) = ⟨(absFP s0' pf P0).inst, absV s5 va :: (absFP s0' pf P0).slots⟩ := by
      have q := absFP_le hI0.wf hle05 hp.f hp.lt
      rw [← q]; unfold absFP
      rw [List.map_append, List.reverse_append]; rfl
    have eN5 := absN_le hI0.wf hle05 hpb
    have eT : trimFor (absN s0'.atoms s0'.nodes pb) (absFP s5 pf (P0 ++ [va])) = trimFor (absN s0'.atoms s0'.nodes pb) ⟨(absFP s0' pf P0).inst, Av :: (absFP s0' pf P0).slots⟩ := by
      rw [eF5]
      rcases hva.2 with h | h
      · rw [h]
      · exact trimFor_unused h
    have hev5 : NM.eval (absN s0'.atoms s0'.nodes pb) (absFP s5 pf (P0 ++ [va])) = some cod := by rw [← eval_trim, eT, eval_trim]; exact hcod
    have hor5 : orgsOf (absN s0'.atoms s0'.nodes pb) (absFP s5 pf (P0 ++ [va])) =
        orgsOf (absN s0'.atoms s0'.nodes pb) (trimFor (absN s0'.atoms s0'.nodes pb) ⟨(absFP s0' pf P0).inst, Av :: (absFP s0' pf P0).slots⟩) := by
      rw [← orgsOf_trim, eT]
    have hcv5 : Covers (absN s0'.atoms s0'.nodes pb) (absFP s5 pf (P0 ++ [va])).slots := by
      rw [eF5]
      rcases hva.2 with h | h
      · rw [h]; exact hcb
      · intro i hi
        cases i with
        | zero => exact absurd (nmask_sound _ _ hi) (by rw [h]; decide)
        | succ i => exact hcb (i + 1) hi
    have hP5 : ∀ x ∈ P0 ++ [va], x < s5.vals.size := fun x hx => by
      rcases List.mem_append.mp hx with h | h
      · exact hle05.vlt (hp.lt x h)
      · obtain rfl := List.mem_singleton.mp h; exact hva.1
    refine Sim.readL fun s5' _ hs => ?_
    subst hs
    cases hm : telMore s5' pb (P0.length + 1) last with
    | true =>
      dsimp only
      refine Sim.bindF sim_snap fun _ _ s6 hI6 hle6 _ => ?_
      refine (hcont _ (.val cod) none).pre ?_
      rintro s - rfl
      refine ⟨hC _ _ hI0 (hle05.trans hle6) hC0, cod, rfl, Pnd.mono hI5.wf hle6 ⟨hle05.nlt hpb, hle05.flt hp.f, hP5, ?_, by rw [eN5]; exact hcv5, ?_⟩⟩
      rotate_left
      · unfold telMore at hm
        split at hm
        · rename_i a b hrb
          obtain ⟨e', he', hrow'⟩ := nodeRow_get hrb
          have hNb : absN s0'.atoms s0'.nodes pb = .forallE (absN s5'.atoms s5'.nodes a) (absN s5'.atoms s5'.nodes b) := by rw [← eN5, absN_eq (hI5.wf.nodes.kids pb e' he') he', hrow']; rfl
          refine ⟨_, _, trimFor (absN s0'.atoms s0'.nodes pb) (absFP s5' pf (P0 ++ [va])), eN5.trans hNb, ?_, by rw [hNb, trimFor_idem]⟩
          have q := hev5
          rw [hNb] at q ⊢
          simp only [NM.eval, Option.some.injEq] at q
          exact q.symm
        · exact nomatch hm
      unfold telMore at hm
      split at hm
      · rename_i a b hrb
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hm
        exact ⟨a, b, hrb, hm.1.2⟩
      · exact nomatch hm
    | false =>
      dsimp only
      refine Sim.bindF (sim_evalNw hops hk (hle05.nlt hpb) (hle05.flt hp.f) hP5 (by rw [eN5]; exact hcv5) (by rw [eN5]; exact hev5) (by rw [eN5]; exact hor5)) fun c _ s6 hI6 hle6 hc => ?_
      refine (hcont _ (.val cod) none).pre ?_
      rintro s - rfl
      exact ⟨hC _ _ hI0 (hle05.trans hle6) hC0, ⟨hc.1, congrArg TVal.val hc.2⟩, ⟨trivial, rfl⟩, trivial⟩

/-- **The walk of `infer_app` is L1's `walkPS`.** -/
theorem sim_walkT {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {O : OracleS St} {m k : Nat} {wh2 : Nat → K Nat}
    (hwh : RedSim env tr wh2 (whnfS (Policy.trace tr) O env m)) {inf2 : Nat → Nat → K T2} {infS : Expr → Frame → Val → NM.M St TVal} (hinf : InfSim env tr inf2 infS)
    {chk2 : T2 → Nat → K Bool} {chkS : Val → TVal → Val → NM.M St Bool} (hchk : ChkSim env tr chk2 chkS) :
    ∀ (as : List WArg) (AS : List (Val × NM.M St TVal)) (S : WSt) (TX : TVal) (OG : Pend),
      Sim env tr (fun s => WArgsR env tr s as AS ∧ WStR s S (TX, OG)) (walkT2 ops k wh2 inf2 chk2 as S)
        (walkPS (rcS (Policy.trace tr)) (whnfS (Policy.trace tr) O env m) infS chkS TX OG AS) TPR
  | [], AS, .ty T og, TX, OG => by
    refine Sim.fix fun s0 hI0 ⟨has, hT⟩ => ?_
    cases has
    rw [walkPS_nil, show walkT2 ops k wh2 inf2 chk2 [] (.ty T og) = pure (T, og) by rw [walkT2]]
    exact Sim.pure (by rintro s - rfl; exact hT)
  | [], AS, .tel _ _ _, TX, OG => by rw [walkT2]; exact Sim.fail
  | a :: as, AS, S, TX, OG => by
    refine Sim.fix fun s0 hI0 ⟨has, hT⟩ => ?_
    cases has with
    | @cons _ A _ AS' hA hAS =>
      have hC : ∀ s s', Inv s → s.Le s' → WArgsR env tr s as AS' → WArgsR env tr s' as AS' := fun s s' hI hle hp => hp.mono hI hle
      have hcont : ∀ S TX OG, Sim env tr (fun s => WArgsR env tr s as AS' ∧ WStR s S (TX, OG)) (walkT2 ops k wh2 inf2 chk2 as S)
          (walkPS (rcS (Policy.trace tr)) (whnfS (Policy.trace tr) O env m) infS chkS TX OG AS') TPR := fun S TX OG => sim_walkT hops hk hwh hinf hchk as AS' S TX OG
      rw [walkPS_cons]
      -- the step at a type value, by the row reached
      have tel : ∀ (s1 : State) (pn pf : Nat) (P : List Nat) (W : Val), Inv s1 → WArgsR env tr s1 as AS' → WArgR env tr s1 a A → Pnd s1 pn pf P W →
          Sim env tr (fun s => s = s1) (telArg2 ops k chk2 pn pf P a as.isEmpty fun S => walkT2 ops k wh2 inf2 chk2 as S)
            (walkPiS (rcS (Policy.trace tr)) chkS W A fun T' og' => walkPS (rcS (Policy.trace tr)) (whnfS (Policy.trace tr) O env m) infS chkS T' og' AS') TPR :=
        fun s1 pn pf P W _ h1 h2 h3 => (sim_telArg hops hk hchk hC hcont).pre (by rintro s - rfl; exact ⟨h1, h2, h3⟩)
      cases S with
      | tel pn pf P =>
        obtain ⟨Y, rfl, hp⟩ := hT
        rw [walkT2]
        have hkY : Y.whnfTag = true := by
          obtain ⟨ty, b, G, -, rfl, -⟩ := hp.ev
          rfl
        show Sim env tr _ _ (whnfS (Policy.trace tr) O env m Y >>= fun w => walkPiS (rcS (Policy.trace tr)) chkS w A _) TPR
        refine Sim.stepS (mS' := walkPiS (rcS (Policy.trace tr)) chkS Y A _) (fun s t _ _ _ => ?_) (tel s0 pn pf P Y hI0 hAS hA hp)
        show NM.M.bind _ _ t = _
        unfold NM.M.bind
        rw [whnfS_fix (.inl hkY)]
      | ty T og =>
        cases T with
        | lamTy n f =>
          rw [walkT2]
          exact (sim_walkLam hops hk hinf hchk hC fun T og TX OG => hcont (.ty T og) TX OG).pre (by rintro s - rfl; exact ⟨hAS, hA, hT⟩)
        | val t =>
          have hT1 : TR s0 (.val t) TX := hT.1
          obtain ⟨ht, hTX⟩ := hT1
          subst hTX
          rw [walkT2]
          show Sim env tr _ _ (whnfS (Policy.trace tr) O env m (absV s0 t) >>= fun w => walkPiS (rcS (Policy.trace tr)) chkS w A _) TPR
          refine Sim.bindF ((sim_ensurePiW hwh t (absV s0 t)).pre (by rintro s - rfl; exact ⟨ht, rfl⟩)) fun w W s1 hI1 hle1 ⟨hw, hk6⟩ => ?_
          refine Sim.readL fun s1' _ hs => ?_
          subst hs
          cases hq : telRd s1' w with
          | none => exact (sim_walkPi hops hk hchk hC fun T og TX OG => hcont (.ty T og) TX OG).pre (by rintro s - rfl; exact ⟨hAS.mono hI0 hle1, hA.mono hI0 hle1, hw, hk6⟩)
          | some q =>
            obtain ⟨pn, pf⟩ := q
            dsimp only
            refine tel s1' pn pf [] W hI1 (hAS.mono hI0 hle1) (hA.mono hI0 hle1) ?_
            obtain ⟨r, hr⟩ := get_of_lt hw.1.2
            unfold telRd at hq
            rw [rowD_of hr] at hq
            split at hq
            · rename_i pn' pf' 
              obtain ⟨e, pd, pb, ty', b', fr', he, hrow, rfl, hcp, hnpd, hnpb, hpf⟩ := VR.piRow hI1 hw hr
              have hnr : nodeRow s1' pn' = some (.pi pd pb) := by simp [nodeRow, he, hrow]
              rw [hnr] at hq
              dsimp only at hq
              split at hq
              · exact nomatch hq
              · rename_i hov
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hq)
                have hN : absN s1'.atoms s1'.nodes pn' = .forallE ty' b' := by rw [absN_eq (hI1.wf.nodes.kids pn' e he) he, hrow, ← hnpd.2, ← hnpb.2]; rfl
                have hrow1 := hI1.wf.rows w _ hr
                have eF : absFP s1' pf' [] = fr' := by unfold absFP; rw [hpf.2]; rfl
                refine ⟨lt_of_get he, hpf.1, fun x hx => (nomatch hx), ⟨pd, pb, hnr, by simpa using fun q => hov (.inr q)⟩, by rw [hN, eF]; exact hcp, _, _, _, hN, rfl, by rw [eF]⟩
            · exact nomatch hq
end
end NM.L2
#print axioms NM.L2.sim_walkT
