import ConPanqueque.NM.L2.Case3

/-!
# NM/L2/ProjArm: `infer_proj` on rows, both grades, over its guard

`infer_proj` (`13_tc.pk:521-542` at nm-pancake 3953d8e) and its two callers on nodes
(`infer` at `N_PROJ`, `:629-633`) against L1's `inferProjS`/`inferProjIOS` under `nodeStepS`/
`nodeStepIOS`.  The body of the guard `check_proj_guard` stays a parameter (`Guard`,
`Guard.OK`); its memo `T_GUARD` (`:459-462,518` at ab85d44) is here.

* `getGuard2`, `putGuard2`, `guardMemo2`, **`sim_guardMemo`**: the memo around the guard against
  L1's `guardMemoS`.

* `projTailS`: what the two L1 texts share after the subject's type (`inferProjIOS_tail`,
  `inferProjS_tail`).
* `projHead`, `projHead_spec`: the table tests on the head normal form of the subject's type.
* `projType2`, **`sim_projTail`**: `infer_proj`.
* `ioProj2`, `projN2`, **`sim_ioProj`**, **`sim_projN`**: the two fields `ioProj` and `proj` of
  `Arms`.
-/

namespace NM.L2
open ConLeche

variable {env : Env} {tr : Nat → Option Snap}

/-! ## The L1 text after the subject's type -/

/-- `infer_proj` after the type `tp` of the subject: reduce it, test the head against the
table, the guard, the field's body under the parameters and the subject; `fin` ends. -/
def projTailS {σ β : Type} (env : Env) (wh : Val → NM.M σ Val)
    (guard : ProjEntry → List Level → NM.M σ Bool) (fin : Option Val → NM.M σ β) (s : Name)
    (i : Nat) (subj tp : Val) : NM.M σ β := do
  let te ← wh tp
  match te.headArgs with
  | (.const sn us, targs) =>
    match env.findProj? s i with
    | some entry =>
      if sn = s ∧ targs.length = entry.numParams ∧
          us.length = entry.levelParams.length then do
        let g ← guard entry us
        match g with
        | true =>
          fin (NM.eval entry.body (trimFor entry.body
            ⟨Inst.mk' entry.levelParams us, subj :: targs.reverse⟩))
        | false => M.fail
      else M.fail
    | none => M.fail
  | _ => M.fail

/-- The end of the full grade. -/
def finVal {σ : Type} (o : Option Val) : NM.M σ TVal :=
  match o with
  | some t => pure (.val t)
  | none => M.fail

theorem inferProjIOS_tail {σ : Type} (wh : Val → NM.M σ Val) (inf : Val → NM.M σ Val)
    (guard : ProjEntry → List Level → NM.M σ Bool) (s : Name) (i : Nat) (subj : Val) :
    inferProjIOS env wh inf guard s i subj =
      inf subj >>= fun tp =>
        if tp.neverPi = true then projTailS env wh guard M.lift s i subj tp else M.fail := rfl

theorem inferProjS_tail {σ : Type} (wh : Val → NM.M σ Val) (inf : Val → NM.M σ TVal)
    (guard : ProjEntry → List Level → NM.M σ Bool) (s : Name) (i : Nat) (subj : Val) :
    inferProjS env wh inf guard s i subj =
      inf subj >>= fun T =>
        match T with
        | .val tp => projTailS env wh guard finVal s i subj tp
        | _ => M.fail := rfl

/-! ## The guard, a parameter -/

/-- `check_proj_guard`: the cheap value inference, the fuel of `whnf`, the structure's
constant id, the level list, the field. -/
abbrev Guard := (Nat → K Nat) → Nat → Nat → Nat → Nat → K Bool

/-- The guard simulates L1's `projGuardS` over `guardRowsS`. -/
def Guard.OK (g : Guard) (env : Env) (tr : Nat → Option Snap) (O : OracleS St) : Prop :=
  ∀ (m : Nat) infv2 infvS, IoSim env tr infv2 infvS → ∀ (t ls i : Nat) entry us,
    Sim env tr (fun s => env.findProj? (s.atoms.name t) i = some entry ∧ ls < s.atoms.nls ∧
        s.atoms.lvls ls = us) (g infv2 m t ls i)
      (projGuardS env (whnfS (Policy.trace tr) O env m)
        (guardRowsS env (whnfS (Policy.trace tr) O env m) infvS) entry us) BR

/-! ## The memo of the guard (`T_GUARD`) -/

/-- `tab_get(T_GUARD, key)` (`13_tc.pk:460-462` at nm-pancake ab85d44): the key is the head
value of the subject's type and the field. -/
def getGuard2 (v i : Nat) : K Bool := K.read fun s => decide ((v, i) ∈ s.c.t.guard)

/-- `tab_put(T_GUARD, key, 1 + may)` (`13_tc.pk:518`). -/
def putGuard2 (v i : Nat) : K Unit := fun s =>
  .ok () (setT (fun t => { t with guard := (v, i) :: t.guard }) s) [absOrg s]

/-- **`check_proj_guard` around its body**: a hit answers at once; the guard that ran to its
end is recorded. -/
def guardMemo2 (v i : Nat) (c : K Bool) : K Bool :=
  getGuard2 v i >>= fun hit =>
    match hit with
    | true => pure true
    | false => c >>= fun r =>
      match r with
      | true => putGuard2 v i >>= fun _ => pure true
      | false => pure false

theorem guard_mem {s : State} {t : St} (hI : Inv s) (hT : TRel env s t) {v i : Nat} {X : Val}
    (hp : VR s v X) : decide ((X, i) ∈ t.guard) = decide ((v, i) ∈ s.c.t.guard) := by
  rw [hT.ty.cv.guard, ← hp.2]
  refine decide_eq_decide.mpr ⟨fun h => ?_, fun h => List.mem_map.mpr ⟨_, h, rfl⟩⟩
  obtain ⟨p, hp', he⟩ := List.mem_map.mp h
  obtain ⟨p1, p2⟩ := p
  obtain ⟨h1, h2⟩ := Prod.mk.inj he
  have := (absV_eq_iff hI.wf hI.inj (hI.ty.cv.guard _ hp').2 hp.1.2).mp h1
  dsimp only at this h2
  subst this; subst h2
  exact hp'

theorem sim_putGuard {v i : Nat} {X : Val} :
    Sim env tr (fun s => VR s v X) (putGuard2 v i) (putGuard (Policy.trace tr) X i)
      fun _ _ _ => True := by
  intro s t hI hp hT hag
  have hag' := agree_one hag
  rw [← hT.org] at hag'
  have hle := (setT_spec hI.wf hI.cok fun t => { t with guard := (v, i) :: t.guard }).1
  have hty : TyInv (setT (fun t => { t with guard := (v, i) :: t.guard }) s) :=
    hI.ty.setT' _ rfl rfl rfl ⟨hI.ty.cv.pos, hI.ty.cv.neg, hI.ty.cv.sip, hI.ty.cv.prf,
      fun p hp' => by
        rcases List.mem_cons.mp hp' with rfl | hp'
        · exact hp.1
        · exact hI.ty.cv.guard p hp'⟩
  refine ⟨hI.setTy _ rfl rfl rfl rfl hty, hle, (),
    { t with guard := (X, i) :: t.guard, clk := t.clk + 1 }, ?_,
    hT.setTy _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      ⟨by rw [absIo_setT]; exact hT.ty.tyio, by rw [absTf_setT]; exact hT.ty.tyf,
        by rw [absCk_setT]; exact hT.ty.chk, ?_, ?_, ?_, hT.ty.cv.sipOn, ?_, ?_⟩, rfl, trivial⟩
  · show Out.ok () ((Policy.trace tr).f { t with guard := (X, i) :: t.guard }) = _
    rw [trace_keep (st := { t with guard := (X, i) :: t.guard }) hag']
  · rw [absPr_setT]; exact hT.ty.cv.pos
  · rw [absPr_setT]; exact hT.ty.cv.neg
  · rw [absSp_setT]; exact hT.ty.cv.sip
  · rw [absPf_setT]; exact hT.ty.cv.prf
  · rw [absGd_setT]
    show (X, i) :: t.guard = (absV s v, i) :: s.c.t.guard.map (absGd s)
    rw [hT.ty.cv.guard, hp.2]

/-- **The memo rule of the guard**, from a fixed state. -/
theorem sim_guardMemo {s0 : State} {v i : Nat} {X : Val} {c2 : K Bool} {cS : NM.M St Bool}
    (hv : VR s0 v X) (hc : Sim env tr (fun s => s = s0) c2 cS BR) :
    Sim env tr (fun s => s = s0) (guardMemo2 v i c2)
      (guardMemoS (Policy.trace tr) X i cS) BR := by
  unfold guardMemo2 getGuard2
  refine Sim.readL fun s1 hI1 hs => ?_
  subst hs
  refine Sim.stepS (mS' := match decide ((v, i) ∈ s1.c.t.guard) with
      | true => pure true
      | false => cS >>= fun r =>
        match r with
        | true => putGuard (Policy.trace tr) X i >>= fun _ => pure true
        | false => pure false) (fun s t hI hs hT => by
      subst hs
      rw [← guard_mem hI hT hv]
      rfl) ?_
  cases decide ((v, i) ∈ s1.c.t.guard) with
  | true => exact Sim.pure fun _ _ _ => rfl
  | false =>
    refine Sim.bindF hc fun r r' s2 hI2 hle2 hr => ?_
    subst hr
    cases r' with
    | false => exact Sim.pure fun _ _ _ => rfl
    | true =>
      refine Sim.bind (sim_putGuard.pre (by rintro s hI rfl; exact hv.mono hI1.wf hle2))
        fun _ _ => ?_
      exact Sim.pure fun _ _ _ => rfl

/-! ## The table tests -/

/-- **The table tests of `infer_proj`** on the head normal form `te` of the subject's type:
the body node, the table's level parameters, the level list, the arguments. -/
def projHead (s : State) (te sn i : Nat) : Option (Nat × List Name × Nat × List Nat) :=
  match rowD s (headArgs2 s te).1 with
  | .const t ls =>
    match (s.ct t).tbl with
    | some q =>
      match (s.ct t).bodies[i]? with
      | some body =>
        if i < q.2.2.1 ∧ t = sn ∧ (headArgs2 s te).2.length = q.2.1 ∧
            (s.atoms.lvls ls).length = q.2.2.2 then
          some (body, (s.ct t).lps, ls, (headArgs2 s te).2)
        else none
      | none => none
    | none => none
  | _ => none

theorem projHead_spec {s : State} (hI : Inv s) (hct : CtOK env s) {te sn i : Nat} {Te : Val}
    (hw : VR s te Te) {body : Nat} {lps : List Name} {ls : Nat} {targs : List Nat}
    (h : projHead s te sn i = some (body, lps, ls, targs)) :
    ∃ entry, env.findProj? (s.atoms.name sn) i = some entry ∧
      Te.headArgs = (.const (s.atoms.name sn) (s.atoms.lvls ls), targs.map (absV s)) ∧
      targs.length = entry.numParams ∧
      (s.atoms.lvls ls).length = entry.levelParams.length ∧ lps = entry.levelParams ∧
      NR s body entry.body ∧ ls < s.atoms.nls ∧ ∀ x ∈ targs, VOK s x := by
  obtain ⟨hha, hh, hargs⟩ := headArgs2_spec hI hw
  obtain ⟨r, hr⟩ := get_of_lt hh.2
  unfold projHead at h
  rw [rowD_of hr] at h
  cases r with
  | const t ls' =>
    have htbl := hct.tbl t
    dsimp only at h
    cases hq : (s.ct t).tbl with
    | none => rw [hq] at h; exact nomatch h
    | some q =>
      obtain ⟨tc, np, nf, nl⟩ := q
      rw [hq] at h
      dsimp only at h
      cases hft : env.findTable? (s.atoms.name t) with
      | none => rw [hq, hft] at htbl; exact htbl.elim
      | some tb =>
        rw [hq, hft] at htbl
        obtain ⟨-, hnp, hnf, hnl⟩ := htbl
        cases hb : (s.ct t).bodies[i]? with
        | none => rw [hb] at h; exact nomatch h
        | some b =>
          rw [hb] at h
          dsimp only at h
          split at h
          · rename_i hc
            obtain ⟨hi, rfl, hlen, hl⟩ := hc
            obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h) |>.imp id
              (fun h2 => (Prod.mk.inj h2).imp id fun h3 => Prod.mk.inj h3) |> fun ⟨a, b, c, d⟩ =>
                (⟨a, b, c, d⟩ : _ ∧ _ ∧ _ ∧ _)
            obtain ⟨-, hbody⟩ := hct.bodies t tb hft
            obtain ⟨-, hbn, hbN⟩ := hbody i b hb
            refine ⟨tb.entry i, ?_, ?_, ?_, ?_, hct.tlps t tb hft, ⟨hbn, hbN⟩,
              hI.wf.rows _ _ hr, hargs⟩
            · unfold Env.findProj?; rw [hft]; exact if_pos (hnf ▸ hi)
            · rw [hha, absV_const hI.wf hr]
            · rw [hlen, hnp]; rfl
            · rw [hl, hnl]; rfl
          · exact nomatch h
  | _ => exact nomatch h

/-! ## `infer_proj` -/

/-- `fr_build`: the frame of a node under a frame extended with values, interned. -/
theorem sim_frMakeN {fe n : Nat} {xs : List Nat} {e : Expr} {fr : Frame} {Xs : List Val} :
    Sim env tr (fun s => NR s n e ∧ FR s fe fr ∧ VRs s xs Xs) (K.lift (frMake fe n xs))
      (Pure.pure (trimFor e ⟨fr.inst, Xs.reverse ++ fr.slots⟩) : NM.M St Frame) FR := by
  refine Sim.lift fun s f s1 hI hp h => ?_
  obtain ⟨⟨hn, hne⟩, ⟨hf, hfe⟩, hx, hxe⟩ := hp
  obtain ⟨en, hen⟩ := get_of_lt hn
  obtain ⟨fr0, hfr0⟩ := get_of_lt hf
  obtain ⟨hle, hwf1, ⟨fr', hf'⟩, hv1, hF⟩ := frMake_spec hI.wf hen hfr0
    (fun y hy => (hx y hy).2) h
  have hc := frMake_c h
  refine ⟨hle, hwf1, hI.cok.mono hI.wf hle hc, frMake_atoms h ▸ hI.inj, by rw [hc], by rw [hc],
    hI.cov.plain hI.wf hle (Plain.of_vals hv1), lt_of_get hf', ?_⟩
  rw [hF, hne, hfe, hxe]

/-- **`infer_proj`** (`13_tc.pk:521-542`) after the subject's type; `fin2` ends. -/
def projType2 {γ : Type} (ops : AtomOps) (io : InstOps) (k : Nat) (g2 : Nat → Nat → Nat → K Bool)
    (wh2 : Nat → K Nat) (fin2 : Nat → K γ) (sn i tp subj : Nat) : K γ :=
  wh2 tp >>= fun te =>
    K.read (fun s => projHead s te sn i) >>= fun q =>
      match q with
      | none => K.fail .internal
      | some (body, lps, ls, targs) =>
        K.read (fun s => (headArgs2 s te).1) >>= fun hv =>
        guardMemo2 hv i (g2 sn ls i) >>= fun g =>
          match g with
          | false => K.fail .internal
          | true =>
            K.lift (instFrame io lps ls []) >>= fun fe =>
              K.lift (frMake fe body (targs ++ [subj])) >>= fun f2 =>
                K.lift (eval ops false k body f2) >>= fin2

theorem sim_projTail {ops : AtomOps} {io : InstOps} (hops : ops.OK) (hk : ops.KeepsInj)
    (hio : io.OK) {k : Nat} {wh2 : Nat → K Nat} {whS : Val → NM.M St Val}
    (hwh : RedSim env tr wh2 whS) {g2 : Nat → Nat → Nat → K Bool}
    {gS : ProjEntry → List Level → NM.M St Bool}
    (hg : ∀ (t ls i : Nat) entry us,
      Sim env tr (fun s => env.findProj? (s.atoms.name t) i = some entry ∧ ls < s.atoms.nls ∧
        s.atoms.lvls ls = us) (g2 t ls i) (gS entry us) BR)
    {γ β : Type} {fin2 : Nat → K γ} {fin : Option Val → NM.M St β}
    {R : State → γ → β → Prop}
    (hfin : ∀ t T, Sim env tr (fun s => VR s t T) (fin2 t) (fin (some T)) R)
    (sn i tp subj : Nat) (S : Name) (Tp Subj : Val) :
    Sim env tr (fun s => s.atoms.name sn = S ∧ VR s tp Tp ∧ VR s subj Subj)
      (projType2 ops io k g2 wh2 fin2 sn i tp subj)
      (projTailS env whS (fun entry us => guardMemoS (Policy.trace tr) (.const S us) i
        (gS entry us)) fin S i Subj Tp) R := by
  unfold projType2 projTailS
  refine Sim.fix fun s0 hI0 ⟨hS, htp, hsubj⟩ => ?_
  refine Sim.bindF ((hwh tp Tp).pre (by rintro s - rfl; exact htp)) fun te Te s1 hI1 hle1 hte => ?_
  refine Sim.readLT (pre := fun s => s = s1) fun s1' _ hs hct _ => ?_
  subst hs
  cases hq : projHead s1' te sn i with
  | none => exact Sim.fail
  | some q =>
    obtain ⟨body, lps, ls, targs⟩ := q
    dsimp only
    obtain ⟨entry, hfp, hha, hlen, hl, rfl, hNR, hls, htas⟩ := projHead_spec hI1 hct hte hq
    have hS1 : s1'.atoms.name sn = S := by rw [hle1.atoms.name]; exact hS
    rw [hS1] at hfp hha
    have hsubj1 := hsubj.mono hI0.wf hle1
    obtain ⟨hbF, -, -, hbcl⟩ := projEntry_body_wf hct.wf hfp
    have hd : ∀ x ∈ Subj :: (targs.map (absV s1')).reverse, x.isDummy = false := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [← hsubj1.2]; exact hI1.wf.absV_ne_dummy hsubj1.1.1 hsubj1.1.2
      · obtain ⟨id, hid, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
        exact hI1.wf.absV_ne_dummy (htas id hid).1 (htas id hid).2
    have hcov : Covers entry.body (Subj :: (targs.map (absV s1')).reverse) :=
      Covers.of_bounded hbcl (by simp [hlen]) hd
    obtain ⟨Tl, hTl⟩ := eval_total
      (fr := trimFor entry.body
        ⟨Inst.mk' entry.levelParams (s1'.atoms.lvls ls), Subj :: (targs.map (absV s1')).reverse⟩)
      (trimFor_covers hcov) hbF
    refine Sim.eqS (mS' := guardMemoS (Policy.trace tr) (.const S (s1'.atoms.lvls ls)) i
        (gS entry (s1'.atoms.lvls ls)) >>= fun g =>
        match g with
        | true => fin (some Tl)
        | false => M.fail) (by
      rw [hha]
      dsimp only
      rw [hfp]
      dsimp only
      rw [if_pos ⟨rfl, by rw [List.length_map]; exact hlen, hl⟩, hTl]) ?_
    refine Sim.readL (pre := fun s => s = s1') fun s1q _ hs => ?_
    have hs' := hs.symm
    subst hs'
    have hhv : VR s1' (headArgs2 s1' te).1 (.const S (s1'.atoms.lvls ls)) := by
      obtain ⟨hha', hh, -⟩ := headArgs2_spec hI1 hte
      exact ⟨hh, ((Prod.mk.inj (hha'.symm.trans hha)).1)⟩
    refine Sim.bindF (sim_guardMemo hhv ((hg sn ls i entry _).pre (by
      rintro s - rfl; exact ⟨by rw [hS1]; exact hfp, hls, rfl⟩))) fun g g' s2 hI2 hle2 hgr => ?_
    subst hgr
    cases g' with
    | false => exact Sim.fail
    | true =>
      dsimp only
      refine Sim.bindLF
        (b := (⟨Inst.mk' entry.levelParams (s1'.atoms.lvls ls), []⟩ : Frame)) (R := FR)
        ((sim_instFrame hio).pre (by
          rintro s - rfl
          exact ⟨Nat.lt_of_lt_of_le hls hle2.atoms.nls, hle2.atoms.lvls ls hls,
            ⟨fun _ hv => (nomatch hv), rfl⟩⟩)) fun fe s3 hI3 hle3 hfe => ?_
      have hle13 := hle2.trans hle3
      have hfrEq : trimFor entry.body
          ⟨Inst.mk' entry.levelParams (s1'.atoms.lvls ls),
            (targs.map (absV s1') ++ [Subj]).reverse ++ []⟩ = trimFor entry.body
          ⟨Inst.mk' entry.levelParams (s1'.atoms.lvls ls),
            Subj :: (targs.map (absV s1')).reverse⟩ := by simp
      refine Sim.bindLF (b := trimFor entry.body
          ⟨Inst.mk' entry.levelParams (s1'.atoms.lvls ls),
            (targs.map (absV s1') ++ [Subj]).reverse ++ []⟩) (R := FR)
        ((sim_frMakeN (fr := ⟨Inst.mk' entry.levelParams (s1'.atoms.lvls ls), []⟩)
          (Xs := targs.map (absV s1') ++ [Subj])).pre (by
            rintro s - rfl
            refine ⟨hNR.mono hI1.wf hle13, hfe, fun v hv => ?_, ?_⟩
            · rcases List.mem_append.mp hv with hv | hv
              · exact (htas v hv).mono hle13
              · obtain rfl := List.mem_singleton.mp hv
                exact (hsubj1.mono hI1.wf hle13).1
            · rw [List.map_append, List.map_cons, List.map_nil,
                (hsubj1.mono hI1.wf hle13).2,
                List.map_congr_left fun v hv => absV_le' hI1.wf hle13 (htas v hv).2]))
        fun f2 s4 hI4 hle4 hf2 => ?_
      rw [hfrEq] at hf2
      refine Sim.bindLF (b := Tl) (R := VR) ((sim_evalP hops hk (trimFor_covers hcov) hTl).pre
        (by rintro s - rfl; exact ⟨hNR.mono hI1.wf (hle13.trans hle4), hf2⟩))
        fun t s5 hI5 hle5 ht => ?_
      exact (hfin t Tl).pre (by rintro s - rfl; exact ht)

/-! ## The two arms on nodes -/

/-- **`infer` at `N_PROJ`, cheap grade** (`13_tc.pk:629-633`): the type of the subject's node,
the subject, `infer_proj`. -/
def ioProj2 (ops : AtomOps) (io : InstOps) (k : Nat) (g2 : Nat → Nat → Nat → K Bool)
    (wh2 : Nat → K Nat) (infn2 : Nat → Nat → K Nat) (n f : Nat) : K Nat :=
  K.read (fun s => nodeRow s n) >>= fun r =>
    match r with
    | some (.proj sn i x) =>
      infn2 x f >>= fun tp =>
        K.lift (eval ops false k x f) >>= fun subj =>
          K.read (fun s => (rowD s tp).kind != 6) >>= fun np =>
            match np with
            | true => projType2 ops io k g2 wh2 pure sn i tp subj
            | false => K.fail .internal
    | _ => K.fail .internal

/-- **`infer` at `N_PROJ`, full grade.** -/
def projN2 (ops : AtomOps) (io : InstOps) (k : Nat) (g2 : Nat → Nat → Nat → K Bool)
    (wh2 : Nat → K Nat) (infn2 : Nat → Nat → K (T2 × Pend2)) (n f : Nat) : K (T2 × Pend2) :=
  K.read (fun s => nodeRow s n) >>= fun r =>
    match r with
    | some (.proj sn i x) =>
      noOg2 (dropN2 infn2 x f >>= fun T =>
        match T with
        | .val tp =>
          K.lift (eval ops false k x f) >>= fun subj =>
            projType2 ops io k g2 wh2 (fun t => pure (.val t)) sn i tp subj
        | .lamTy _ _ => K.fail .internal)
    | _ => K.fail .internal

/-- The node of a projection: its row, the subject's node. -/
theorem proj_view {s : State} (hwf : s.WF) {n : Nat} {S : Name} {i : Nat} {x : Expr}
    (hn : NR s n (.proj S i x)) :
    ∃ sn xn, nodeRow s n = some (.proj sn i xn) ∧ s.atoms.name sn = S ∧ NR s xn x := by
  obtain ⟨r, hrd, hkids, -, hN⟩ := node_view hwf hn
  cases r with
  | proj sn j xn =>
    simp only [absNRow, Expr.proj.injEq] at hN
    obtain ⟨rfl, rfl, rfl⟩ := hN
    exact ⟨sn, xn, hrd, rfl, (hkids xn (by simp [NRec.kids])).1, rfl⟩
  | _ => exact nomatch hN

theorem sim_ioProj {ops : AtomOps} {io : InstOps} (hops : ops.OK) (hk : ops.KeepsInj)
    (hio : io.OK) {k : Nat} {wh2 : Nat → K Nat} {whS : Val → NM.M St Val}
    (hwh : RedSim env tr wh2 whS) {g2 : Nat → Nat → Nat → K Bool}
    {gS : ProjEntry → List Level → NM.M St Bool}
    (hg : ∀ (t ls i : Nat) entry us,
      Sim env tr (fun s => env.findProj? (s.atoms.name t) i = some entry ∧ ls < s.atoms.nls ∧
        s.atoms.lvls ls = us) (g2 t ls i) (gS entry us) BR)
    {infn2 : Nat → Nat → K Nat} {infnS : Expr → Frame → NM.M St Val}
    (hinfn : IoNSim env tr infn2 infnS) (rc : Expr → Frame → NM.M St Unit)
    (infvS : Val → NM.M St Val) (hgS : gS = projGuardS env whS (guardRowsS env whS infvS))
    (n f : Nat) (S : Name) (i : Nat) (x : Expr) (fr : Frame)
    (hcv : Covers (.proj S i x) fr.slots) :
    Sim env tr (fun s => NR s n (.proj S i x) ∧ FR s f fr) (ioProj2 ops io k g2 wh2 infn2 n f)
      (nodeStepIOS env (guardMemoS (Policy.trace tr)) rc whS infnS infvS (.proj S i x) fr)
      VR := by
  subst hgS
  unfold ioProj2
  refine Sim.readL fun s0 hI0 ⟨hn, hf⟩ => ?_
  obtain ⟨sn, xn, hrd, hS, hx⟩ := proj_view hI0.wf hn
  rw [hrd]
  dsimp only
  have hFv : x.hasFvar = false := by rw [← hx.2]; exact absN_noFvar hI0.wf.nodes _
  obtain ⟨Subj, hSubj⟩ := eval_total (fr := fr) hcv.proj hFv
  refine Sim.eqS (mS' := infnS x fr >>= fun tp =>
      if tp.neverPi = true then
        projTailS env whS (fun entry us => guardMemoS (Policy.trace tr) (.const S us) i
          (projGuardS env whS (guardRowsS env whS infvS) entry us)) M.lift S i Subj tp
      else M.fail) (by
    unfold nodeStepIOS
    dsimp only
    rw [hSubj]
    exact inferProjIOS_tail _ _ _ _ _ _) ?_
  refine Sim.bindF ((hinfn xn f x fr hcv.proj).pre (by rintro s - rfl; exact ⟨hx, hf⟩))
    fun tp Tp s1 hI1 hle1 htp => ?_
  refine Sim.bindLF (b := Subj) (R := VR) ((sim_evalP hops hk hcv.proj hSubj).pre (by
    rintro s - rfl; exact ⟨hx.mono hI0.wf hle1, hf.mono hI0.wf hle1⟩))
    fun subj s2 hI2 hle2 hsubj => ?_
  refine Sim.readL (pre := fun s => s = s2) fun s2' _ hs => ?_
  subst hs
  have htp2 := htp.mono hI1.wf hle2
  rw [VR.neverPi hI2 htp2]
  cases (rowD s2' tp).kind != 6 with
  | false => exact Sim.fail
  | true =>
    rw [if_pos rfl]
    exact (sim_projTail (R := VR) (fin2 := pure) (fin := M.lift) hops hk hio hwh hg
      (fun t T => Sim.pure fun s _ ht => ht)
      sn i tp subj S Tp Subj).pre (by
        rintro s - rfl
        exact ⟨by rw [(hle1.trans hle2).atoms.name]; exact hS, htp2, hsubj⟩)

theorem sim_projN {ops : AtomOps} {io : InstOps} (hops : ops.OK) (hk : ops.KeepsInj)
    (hio : io.OK) {k : Nat} {wh2 : Nat → K Nat} {whS : Val → NM.M St Val}
    (hwh : RedSim env tr wh2 whS) {g2 : Nat → Nat → Nat → K Bool}
    {gS : ProjEntry → List Level → NM.M St Bool}
    (hg : ∀ (t ls i : Nat) entry us,
      Sim env tr (fun s => env.findProj? (s.atoms.name t) i = some entry ∧ ls < s.atoms.nls ∧
        s.atoms.lvls ls = us) (g2 t ls i) (gS entry us) BR)
    {infn2 : Nat → Nat → K (T2 × Pend2)} {infnS : Expr → Frame → NM.M St (TVal × Pend)}
    (hinfn : InfNSim env tr infn2 infnS) (rc : Expr → Frame → NM.M St Unit)
    (chkS : Val → TVal → Val → NM.M St Bool)
    (infvS : Val → NM.M St Val) (hgS : gS = projGuardS env whS (guardRowsS env whS infvS))
    (n f : Nat) (S : Name) (i : Nat) (x : Expr) (fr : Frame)
    (hcv : Covers (.proj S i x) fr.slots) :
    Sim env tr (fun s => NR s n (.proj S i x) ∧ FR s f fr) (projN2 ops io k g2 wh2 infn2 n f)
      (nodeStepS env (guardMemoS (Policy.trace tr)) rc whS infnS chkS infvS (.proj S i x) fr)
      TPR := by
  subst hgS
  unfold projN2
  refine Sim.readL fun s0 hI0 ⟨hn, hf⟩ => ?_
  obtain ⟨sn, xn, hrd, hS, hx⟩ := proj_view hI0.wf hn
  rw [hrd]
  dsimp only
  have hFv : x.hasFvar = false := by rw [← hx.2]; exact absN_noFvar hI0.wf.nodes _
  obtain ⟨Subj, hSubj⟩ := eval_total (fr := fr) hcv.proj hFv
  refine Sim.eqS (mS' := noOg (dropN infnS x fr >>= fun T =>
      match T with
      | .val tp =>
        projTailS env whS (fun entry us => guardMemoS (Policy.trace tr) (.const S us) i
          (projGuardS env whS (guardRowsS env whS infvS) entry us)) finVal S i Subj tp
      | _ => M.fail)) (by
    unfold nodeStepS
    rw [hSubj]
    exact congrArg noOg (inferProjS_tail _ _ _ _ _ _)) ?_
  refine sim_noOg ?_
  refine Sim.bindF ((hinfn.drop xn f x fr Subj hcv.proj).pre (by
    rintro s - rfl; exact ⟨hx, hf⟩)) fun T T' s1 hI1 hle1 hT => ?_
  cases T with
  | lamTy a b => exact Sim.fail
  | val tp =>
    obtain ⟨htok, rfl⟩ := hT
    have htp : VR s1 tp (absV s1 tp) := ⟨htok, rfl⟩
    show Sim env tr _ _ (projTailS env whS _ finVal S i Subj (absV s1 tp)) TR
    refine Sim.bindLF (b := Subj) (R := VR) ((sim_evalP hops hk hcv.proj hSubj).pre (by
      rintro s - rfl; exact ⟨hx.mono hI0.wf hle1, hf.mono hI0.wf hle1⟩))
      fun subj s2 hI2 hle2 hsubj => ?_
    have hfin : ∀ (t : Nat) (T : Val), Sim env tr (fun s => VR s t T)
        (Pure.pure (T2.val t) : K T2) (finVal (some T) : NM.M St TVal) TR := fun t T =>
      Sim.pure (b := TVal.val T) fun s _ ht =>
        (show TR s (T2.val t) (TVal.val T) from ⟨ht.1, congrArg TVal.val ht.2⟩)
    exact (sim_projTail (R := TR) (fin2 := fun t => Pure.pure (T2.val t)) (fin := finVal)
      hops hk hio hwh hg hfin sn i tp subj S (absV s1 tp) Subj).pre (by
        rintro s - rfl
        exact ⟨by rw [(hle1.trans hle2).atoms.name]; exact hS, htp.mono hI1.wf hle2, hsubj⟩)

end NM.L2

#print axioms NM.L2.sim_projN
#print axioms NM.L2.sim_ioProj
