import ConPanqueque.NM.L2.Guard

/-!
# L2: `infer_val_io` at a value (`13_tc.pk:644-692` at ab85d44)

The value step of cheap inference as flat text, against L1's `ioStepS` (`L2/Knot`): the memo
at the value (`VTY(v)`), then by the row

* `infer_atom` (`:634-642`): a sort (`lv_mk(L_SUCC, ..)`), a constant (`const_type`,
  `:262-268`), a variable (its type field), a literal (the type constant of its kind);
* a thunk (`:653-667`): the head node of the spine; the step is taken when the node is a `let`
  or the head evaluates to a λ-closure or a thunk; `whnf_core`, then the walk again;
* a spine (`:680-682`): the type of the head, then `tel_apply` (`:619-633`), here ONE binder at
  a time (L2-ARCH section 8);
* a projection (`:683-687`): the type of the subject, `infer_proj` (`projType2`, with the guard
  `guard2`).

`sim_ioVal` discharges `Arms.OK.ioVal`.  `valP2`, `sim_valP`: `infer_val_full_x` (`:693-742`)
at an atom and at a projection, for any arm `appV` of the spine that simulates.
-/

namespace NM.L2
open ConLeche

variable {env : Env} {tr : Nat → Option Snap}

/-! ## L1 facts -/

/-- The heads the walk starts from, on the constructor number. -/
def ioK (k : Nat) : Bool := k == 1 || k == 2 || k == 3 || k == 4 || k == 8

theorem ioHead_kind (X : Val) : X.ioHead = ioK (kindV X) := by cases X <;> rfl

theorem redHead_of_kind {H : Val} (h : kindV H = 5 ∨ kindV H = 9) :
    H.ioHead = false ∧ H.redHead = true := by
  cases H <;> simp [kindV] at h <;> exact ⟨rfl, rfl⟩

theorem redHead0_of_kind {H : Val} (h : kindV H = 5) : H.redHead0 = true := by
  cases H <;> simp [kindV] at h <;> rfl

theorem covers_getAppFn : ∀ (e : Expr) {vs : List Val}, Covers e vs → Covers e.getAppFn vs
  | .app f a, _, h => covers_getAppFn f h.app.1
  | .bvar _, _, h => h
  | .fvar _ _, _, h => h
  | .sort _, _, h => h
  | .const _ _, _, h => h
  | .lam _ _, _, h => h
  | .forallE _ _, _, h => h
  | .letE _ _ _, _, h => h
  | .lit _, _, h => h
  | .proj _ _ _, _, h => h

/-- The head of `evalHeadArgs` is the value of the head of the spine. -/
theorem evalHeadArgs_fn : ∀ (e : Expr) (fr : Frame), Covers e fr.slots → e.hasFvar = false →
    ∃ H args, evalHeadArgs e fr = some (H, args) ∧ NM.eval e.getAppFn fr = some H := by
  intro e
  induction e with
  | app f a ihf _ =>
    intro fr hc hF
    have hF2 : f.hasFvar = false ∧ a.hasFvar = false := by simpa [Expr.hasFvar] using hF
    obtain ⟨H, args, h1, h2⟩ := ihf fr hc.app.1 hF2.1
    obtain ⟨v, hv⟩ := eval_total hc.app.2 hF2.2
    exact ⟨H, args ++ [v], by simp only [evalHeadArgs, h1, hv], h2⟩
  | _ =>
    intro fr hc hF
    obtain ⟨v, hv⟩ := eval_total hc hF
    exact ⟨v, [], by rw [evalHeadArgs_of_head _ _ (fun _ _ h => by cases h), hv]; rfl, hv⟩

section L1
variable {σ : Type} (rc : Expr → Frame → NM.M σ Unit) (gm : Val → Nat → NM.M σ Bool → NM.M σ Bool)
  (wc wh inf : Val → NM.M σ Val)

/-- L1's step at a thunk whose head is a λ-closure or a thunk. -/
theorem ioStepS_thunk {e : Expr} {inst : Inst} {slots : List Val} {H : Val} {args : List Val}
    (hsp : evalHeadArgs e ⟨inst, slots⟩ = some (H, args)) (h1 : H.ioHead = false)
    (h2 : H.redHead = true) :
    inferIOStepS rc env gm wc wh inf (.thunk e inst slots) =
      wc (.thunk e inst slots) >>= fun r =>
        if (H.redHead0 || r.neutTag) = true then inf r else M.fail := by
  simp only [inferIOStepS, Val.spine?, hsp, h1, h2]
  rfl

/-- L1's step at a spine whose head the walk starts from. -/
theorem ioStepS_app {H : Val} {As : List Val} (h1 : H.ioHead = true) :
    inferIOStepS rc env gm wc wh inf (.app H As) = inf H >>= fun t => walkIOS rc wh t As := by
  simp only [inferIOStepS, Val.spine?, Val.headArgs, h1]
  rfl

theorem piOfS_other {T : Val} (hk : kindV T ≠ 6) (hnp : T.neverPi = true) :
    piOfS wh T = wh T := by
  unfold piOfS
  split
  · exact absurd rfl hk
  · rw [if_pos hnp]

end L1

/-! ## The atoms (`infer_atom`) -/

/-- **`const_type`** (`13_tc.pk:262-268`). -/
def constTy2 (ops : AtomOps) (io : InstOps) (k c ls : Nat) : K Nat :=
  K.read (fun s => (s.ct c, (s.atoms.lvls ls).length)) >>= fun q =>
    if q.1.kind ≠ 0 ∧ q.1.nlps = q.2 then
      K.lift (instFrame io q.1.lps ls []) >>= fun fe => K.lift (eval ops false k q.1.ty fe)
    else K.fail .internal

theorem sim_constTy {ops : AtomOps} {io : InstOps} (hops : ops.OK) (hk : ops.KeepsInj)
    (hio : io.OK) {k : Nat} (c ls : Nat) (N : Name) (us : List Level) :
    Sim env tr (fun s => ls < s.atoms.nls ∧ s.atoms.lvls ls = us ∧ s.atoms.name c = N)
      (constTy2 ops io k c ls) (M.lift (constType env N us)) VR := by
  unfold constTy2
  refine Sim.readLT fun s0 hI0 ⟨hls, hus, hN⟩ hct _ => ?_
  dsimp only
  by_cases hc : (s0.ct c).kind ≠ 0 ∧ (s0.ct c).nlps = (s0.atoms.lvls ls).length
  · rw [if_pos hc]
    obtain ⟨hk0, hnl⟩ := hc
    have hkind := hct.kind c
    cases hfind : env.find? (s0.atoms.name c) with
    | none => rw [hfind] at hkind; exact absurd hkind hk0
    | some ci =>
      obtain ⟨hlps, hnlps, hty, htyN, -, -⟩ := hct.gen c ci hfind
      have hl : us.length = ci.toConstantVal.levelParams.length := by rw [← hnlps, hnl, hus]
      obtain ⟨-, -, -, hcl, -, -⟩ := hct.wf.consts _ (Env.find?_mem hfind)
      have hcov : Covers ci.toConstantVal.type
          (Frame.root (Inst.mk' ci.toConstantVal.levelParams us)).slots := Covers.of_closed hcl _
      have hFv : ci.toConstantVal.type.hasFvar = false := by
        rw [← htyN]; exact absN_noFvar hI0.wf.nodes _
      obtain ⟨CT, hCT⟩ := eval_total hcov hFv
      refine Sim.eqS (mS' := (Pure.pure CT : NM.M St Val)) (by
        unfold constType
        rw [← hN, hfind]
        dsimp only
        rw [if_pos hl, hCT]
        rfl) ?_
      rw [hlps]
      refine Sim.bindLF (b := Frame.root (Inst.mk' ci.toConstantVal.levelParams us)) (R := FR)
        ((sim_instFrame hio).pre (by
          rintro s - rfl
          exact ⟨hls, hus, ⟨fun _ hv => (nomatch hv), rfl⟩⟩)) fun fe s2 hI2 hle2 hfe => ?_
      exact (sim_evalP hops hk hcov hCT).pre (by
        rintro s - rfl
        exact ⟨(show NR s0 _ _ from ⟨hty, htyN⟩).mono hI0.wf hle2, hfe⟩)
  · rw [if_neg hc]; exact Sim.fail

/-- **The type of a literal value** (`infer_atom`, `13_tc.pk:639-641`): the type constant of
its kind, under the flag of the kind. -/
def litTyV2 (kd x : Nat) : K Nat :=
  K.read (fun s => (s.atoms.lit kd x, s.cfg)) >>= fun q =>
    match q.1 with
    | .natVal _ =>
      if q.2.natLit = true then K.lift (internV (.const q.2.natTy 0)) else K.fail .internal
    | .strVal _ =>
      if q.2.strOk = true then K.lift (internV (.const q.2.strTy 0)) else K.fail .internal
    | .byteArrayVal _ =>
      if q.2.bytesOk = true then K.lift (internV (.const q.2.bytesTy 0)) else K.fail .internal

theorem sim_litTyV (kd x : Nat) (l : Literal) :
    Sim env tr (fun s => s.atoms.lit kd x = l) (litTyV2 kd x) (M.lift (litType env l)) VR := by
  unfold litTyV2
  refine Sim.readLT fun s0 hI0 hl0 hct _ => ?_
  dsimp only
  subst hl0
  cases hl : s0.atoms.lit kd x with
  | natVal m =>
    dsimp only
    by_cases hf : s0.cfg.natLit = true
    · have hf' : natLitStored env = true := by rw [← hct.natLit]; exact hf
      rw [if_pos hf]
      show Sim env tr _ _ (M.lift (if natLitStored env = true then _ else _)) _
      rw [if_pos hf']
      exact sim_internConst.pre (by rintro s - rfl; exact hct.natTy)
    · rw [if_neg hf]; exact Sim.fail
  | strVal m =>
    dsimp only
    by_cases hf : s0.cfg.strOk = true
    · have hf' : strLitStored env = true ∧ strTableOk env = true := by
        rw [hct.strOk] at hf; simpa using hf
      rw [if_pos hf]
      show Sim env tr _ _ (M.lift (if strLitStored env = true ∧ strTableOk env = true then _
        else _)) _
      rw [if_pos hf']
      exact sim_internConst.pre (by rintro s - rfl; exact hct.strTy)
    · rw [if_neg hf]; exact Sim.fail
  | byteArrayVal m =>
    dsimp only
    by_cases hf : s0.cfg.bytesOk = true
    · have hf' : byteLitStored env = true ∧ byteTableOk env = true := by
        rw [hct.bytesOk] at hf; simpa using hf
      rw [if_pos hf]
      show Sim env tr _ _ (M.lift (if byteLitStored env = true ∧ byteTableOk env = true then _
        else _)) _
      rw [if_pos hf']
      exact sim_internConst.pre (by rintro s - rfl; exact hct.bytesTy)
    · rw [if_neg hf]; exact Sim.fail

/-- L1's type of an atom. -/
def atomS (env : Env) : Val → NM.M St Val
  | .sort u => pure (.sort (.succ u))
  | .lit l => M.lift (litType env l)
  | .const c us => M.lift (constType env c us)
  | .var _ ty => pure ty
  | _ => M.fail

theorem ioStepS_atom (rc : Expr → Frame → NM.M St Unit)
    (gm : Val → Nat → NM.M St Bool → NM.M St Bool) (wc wh inf : Val → NM.M St Val) {X : Val}
    (h : kindV X = 1 ∨ kindV X = 2 ∨ kindV X = 3 ∨ kindV X = 4) :
    inferIOStepS rc env gm wc wh inf X = atomS env X := by
  cases X <;> first | rfl | (simp [kindV] at h)

theorem inferStepS_atom (gm : Val → Nat → NM.M St Bool → NM.M St Bool)
    (rc rh : Expr → Frame → NM.M St Unit) (wh : Val → NM.M St Val)
    (infp : Val → NM.M St (TVal × Pend)) (infe : Expr → Frame → Val → NM.M St TVal)
    (chk : Val → TVal → Val → NM.M St Bool)
    (infv : Val → NM.M St Val) {X : Val}
    (h : kindV X = 1 ∨ kindV X = 2 ∨ kindV X = 3 ∨ kindV X = 4) :
    inferStepS env gm rc rh wh infp infe chk infv X =
      atomS env X >>= fun t => pure (TVal.val t, none) := by
  cases X <;> first
    | rfl
    | exact noOg_lift_val _
    | (simp [kindV] at h)

/-- **`infer_atom`** (`13_tc.pk:634-642`) by the row: a sort, a constant, a variable, a
literal. -/
def inferAtom2 (ops : AtomOps) (io : InstOps) (lo : LvlOps) (k : Nat) : VRec → K Nat
  | .sort l => K.lift (atomM fun a => lo.succ a l) >>= fun l2 => K.lift (internV (.sort l2))
  | .const c ls => constTy2 ops io k c ls
  | .var _ ty => pure ty
  | .lit kd x => litTyV2 kd x
  | _ => K.fail .internal

theorem sim_inferAtom {ops : AtomOps} {io : InstOps} {lo : LvlOps} (hops : ops.OK)
    (hk : ops.KeepsInj) (hio : io.OK) (hlo : lo.OK) {k : Nat} (v : Nat) (X : Val) (r : VRec) :
    Sim env tr (fun s => VR s v X ∧ s.vals[v]? = some r) (inferAtom2 ops io lo k r)
      (atomS env X) VR := by
  refine Sim.fix fun s0 hI0 ⟨hv, hr⟩ => ?_
  have hX : X = absRow s0.atoms s0.nodes s0.frames (absV s0) r := by
    rw [← hv.2, hI0.wf.absV_eq hr]
  have hok := hI0.wf.rows v r hr
  unfold inferAtom2
  cases r with
  | sort l =>
    subst hX
    have hl : l < s0.atoms.nl := hok
    refine Sim.eqS (mS' := (Pure.pure (Val.sort (.succ (s0.atoms.lvl l))) : NM.M St Val)) rfl ?_
    refine Sim.bindLF (b := Level.succ (s0.atoms.lvl l)) (R := LvR)
      (sim_atom fun s l' a' hI hs hm => ?_) fun l2 s2 hI2 hle2 hl2 => ?_
    · subst hs
      obtain ⟨hx, h1, h2⟩ := hlo.succ _ _ _ _ hl hm
      exact ⟨hx, hlo.succInj _ _ _ _ hI.inj hm, h1, h2⟩
    exact sim_internSort.pre (by rintro s - rfl; exact hl2)
  | const c ls =>
    subst hX
    exact (sim_constTy hops hk hio c ls _ _).pre (by rintro s - rfl; exact ⟨hok, rfl, rfl⟩)
  | var lv ty =>
    subst hX
    refine Sim.eqS (mS' := (Pure.pure (absV s0 ty) : NM.M St Val)) rfl ?_
    exact Sim.pure (by
      rintro s - rfl
      exact ⟨⟨hok.1, Nat.lt_trans hok.2 hv.1.2⟩, rfl⟩)
  | lit kd x =>
    subst hX
    exact (sim_litTyV kd x _).pre (by rintro s - rfl; rfl)
  | _ => exact Sim.fail

/-! ## The telescope walk (`tel_apply`), one binder at a time -/

/-- **`tel_apply`** (`13_tc.pk:619-633`), one binder at a time: `ensure_pi`, `pi_cod`. -/
def walkIO2 (ops : AtomOps) (k : Nat) (wh2 : Nat → K Nat) : Nat → List Nat → K Nat
  | t, [] => pure t
  | t, a :: as =>
    K.read (fun s => (rowD s t).kind) >>= fun kd =>
      (if kd = 6 then pure t else wh2 t) >>= fun w =>
        K.read (fun s => piKids s w) >>= fun q =>
          match q with
          | some (_, pb, pf) =>
            piCod2 ops k pb pf a >>= fun t' => K.snap >>= fun _ => walkIO2 ops k wh2 t' as
          | none => K.fail .internal

theorem sim_walkIO {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {k : Nat}
    {wh2 : Nat → K Nat} {whS : Val → NM.M St Val} (hwh : RedSim env tr wh2 whS) :
    ∀ (as : List Nat) (t : Nat) (T : Val) (As : List Val),
      Sim env tr (fun s => VR s t T ∧ VRs s as As) (walkIO2 ops k wh2 t as)
        (walkIOS (rcS (Policy.trace tr)) whS T As) VR
  | [], t, T, As => by
    refine Sim.fix fun s0 hI0 ⟨ht, ha⟩ => ?_
    obtain rfl := ha.nil
    rw [walkIO2, walkIOS]
    exact Sim.pure (by rintro s - rfl; exact ht)
  | a :: as, t, T, As => by
    refine Sim.fix fun s0 hI0 ⟨ht, ha⟩ => ?_
    obtain ⟨X, As', rfl, hx, has⟩ := ha.cons
    rw [walkIO2, walkIOS]
    refine Sim.readL fun s0' _ hs => ?_
    subst hs
    refine Sim.bindF (R := VR) (mS := piOfS whS T) ?_ fun w W s1 hI1 hle1 hw => ?_
    · by_cases hk6 : (rowD s0' t).kind = 6
      · rw [if_pos hk6]
        have hT : piOfS whS T = pure T := by
          rcases piKids_spec hI0 ht with ⟨_, _, _, _, _, _, _, rfl, _⟩ | ⟨_, hne⟩
          · rfl
          · exact absurd (by rw [VR.kind hI0 ht]; exact hk6) hne
        rw [hT]
        exact Sim.pure (by rintro s - rfl; exact ht)
      · rw [if_neg hk6]
        rw [piOfS_other whS (by rw [VR.kind hI0 ht]; exact hk6)
          (by rw [VR.neverPi hI0 ht]; simpa using hk6)]
        exact (hwh t T).pre (by rintro s - rfl; exact ht)
    refine Sim.readL fun s1' _ hs => ?_
    subst hs
    rcases piKids_spec hI1 hw with h1 | ⟨hkn, -⟩
    case inr => rw [hkn]; exact Sim.fail
    obtain ⟨pd, pb, pf, ty, bd, fr, hkids, rfl, hcp, hnd, hnb, hf⟩ := h1
    rw [hkids]
    dsimp only
    have hx1 := hx.mono hI0.wf hle1
    obtain ⟨-, -, hbody⟩ := pi_evals hI1 hnd hnb hcp
    have hXd : X.isDummy = false := by rw [← hx1.2]; exact hI1.wf.absV_ne_dummy hx1.1.1 hx1.1.2
    obtain ⟨hcb, cod, hcod⟩ := hbody X hXd
    rw [hcod]
    dsimp only
    refine Sim.bindLF (b := cod) (R := VR) ((sim_piCod hops hk hcb hcod).pre (by
      rintro s - rfl; exact ⟨hnb, hf, hx1⟩)) fun t' s2 hI2 hle2 ht' => ?_
    refine Sim.bindF (sim_snap (L := orgsOf bd (trimFor bd ⟨fr.inst, X :: fr.slots⟩)))
      fun _ _ s3 hI3 hle3 _ => ?_
    exact (sim_walkIO hops hk hwh as t' cod As').pre (by
      rintro s - rfl
      exact ⟨ht'.mono hI2.wf hle3, has.mono hI0.wf (hle1.trans (hle2.trans hle3))⟩)

/-! ## The step -/

/-- "Neutral by tag" on the rows (`Val.neutTag`). -/
def neutTag2 (s : State) (r : Nat) : Bool :=
  match rowD s r with
  | .lam _ _ => false
  | .thunk _ _ => false
  | .app h _ => ioK (rowD s h).kind
  | _ => true

theorem neutTag_spec {s : State} (hI : Inv s) {r : Nat} {R : Val} (hr : VR s r R) :
    R.neutTag = neutTag2 s r := by
  obtain ⟨row, hrow⟩ := get_of_lt hr.1.2
  have hX : R = absRow s.atoms s.nodes s.frames (absV s) row := by
    rw [← hr.2, hI.wf.absV_eq hrow]
  unfold neutTag2
  rw [rowD_of hrow]
  cases row with
  | lam n f =>
    obtain ⟨e, fr, -, -, -, hc⟩ := VR.clos hI hr hrow (.inl rfl)
    rcases hc with ⟨-, ty, b, -, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · rfl
    · exact nomatch h
    · exact nomatch h
  | pi n f =>
    obtain ⟨e, fr, -, -, -, hc⟩ := VR.clos hI hr hrow (.inr (.inl rfl))
    rcases hc with ⟨h, -⟩ | ⟨-, ty, b, -, rfl⟩ | ⟨h, -⟩
    · exact nomatch h
    · rfl
    · exact nomatch h
  | thunk n f =>
    obtain ⟨e, fr, -, -, -, hc⟩ := VR.clos hI hr hrow (.inr (.inr rfl))
    rcases hc with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩
    · exact nomatch h
    · exact nomatch h
    · rfl
  | app h args =>
    subst hX
    obtain ⟨-, -, rh, hrh, -⟩ := hI.wf.rows _ _ hrow
    show (absV s h).ioHead = ioK (rowD s h).kind
    rw [ioHead_kind, rowD_of hrh, kind_abs hI.wf hrh]
  | _ => subst hX; rfl

/-- **`infer_val_io` after the memo read** (`13_tc.pk:648-689`). -/
def ioStep2 (ops : AtomOps) (io : InstOps) (lo : LvlOps) (cmp : LvlCmp) (k : Nat)
    (wc2 wh2 infio2 : Nat → K Nat) (v : Nat) : K Nat :=
  K.read (fun s => rowD s v) >>= fun r =>
    match r with
    | .sort l => inferAtom2 ops io lo k (.sort l)
    | .const c ls => inferAtom2 ops io lo k (.const c ls)
    | .var l ty => inferAtom2 ops io lo k (.var l ty)
    | .lit kd x => inferAtom2 ops io lo k (.lit kd x)
    | .app h args =>
      K.read (fun s => ioK (rowD s h).kind) >>= fun b =>
        match b with
        | true => infio2 h >>= fun t => walkIO2 ops k wh2 t args
        | false => K.fail .internal
    | .proj sn i subj =>
      infio2 subj >>= fun tp =>
        K.read (fun s => (rowD s tp).kind != 6) >>= fun np =>
          match np with
          | true => projType2 ops io k (guard2 ops io cmp k wh2 infio2) wh2 pure sn i tp subj
          | false => K.fail .internal
    | .thunk n f =>
      K.read (fun s => nodeRow s n) >>= fun nr =>
        match nr with
        | some (.letE _ _ _) =>
          wc2 v >>= fun r => if r = v then K.fail .internal else infio2 r
        | some (.app _ _ hd) =>
          K.lift (eval ops false k hd f) >>= fun hv =>
            K.read (fun s => (rowD s hv).kind) >>= fun kd =>
              if kd = 5 ∨ kd = 9 then
                wc2 v >>= fun r =>
                  if r = v then K.fail .internal
                  else
                    K.read (fun s => kd == 5 || neutTag2 s r) >>= fun ok =>
                      match ok with
                      | true => infio2 r
                      | false => K.fail .internal
              else K.fail .internal
        | _ => K.fail .internal
    | _ => K.fail .internal

section Step
variable {ops : AtomOps} {io : InstOps} {lo : LvlOps} {cmp : LvlCmp} (hops : ops.OK)
  (hk : ops.KeepsInj) (hio : io.OK) (hlo : lo.OK) (hcmp : cmp.OK) {k : Nat}
  {wc2 wh2 infio2 : Nat → K Nat} {wcS whS infioS : Val → NM.M St Val}
  (hwc : RedSim env tr wc2 wcS) (hwh : RedSim env tr wh2 whS) (hinf : IoSim env tr infio2 infioS)
include hops hk hio hlo hcmp hwc hwh hinf

theorem sim_ioStep (v : Nat) (X : Val) :
    Sim env tr (fun s => VR s v X) (ioStep2 ops io lo cmp k wc2 wh2 infio2 v)
      (inferIOStepS (rcS (Policy.trace tr)) env (guardMemoS (Policy.trace tr)) wcS whS infioS X)
      VR := by
  unfold ioStep2
  refine Sim.readL fun s0 hI0 hv => ?_
  obtain ⟨r, hr⟩ := get_of_lt hv.1.2
  have hX : X = absRow s0.atoms s0.nodes s0.frames (absV s0) r := by
    rw [← hv.2, hI0.wf.absV_eq hr]
  have hok := hI0.wf.rows v r hr
  have hkX : kindV X = r.kind := by rw [← hv.2]; exact kind_abs hI0.wf hr
  rw [rowD_of hr]
  cases r with
  | none => exact Sim.fail
  | lam n f => exact Sim.fail
  | pi n f => exact Sim.fail
  | sort l =>
    exact Sim.eqS (ioStepS_atom _ _ _ _ _ (hkX.trans rfl ▸ .inl rfl))
      ((sim_inferAtom hops hk hio hlo v X _).pre (by rintro s - rfl; exact ⟨hv, hr⟩))
  | const c ls =>
    exact Sim.eqS (ioStepS_atom _ _ _ _ _ (hkX.trans rfl ▸ .inr (.inr (.inl rfl))))
      ((sim_inferAtom hops hk hio hlo v X _).pre (by rintro s - rfl; exact ⟨hv, hr⟩))
  | var lv ty =>
    exact Sim.eqS (ioStepS_atom _ _ _ _ _ (hkX.trans rfl ▸ .inr (.inr (.inr rfl))))
      ((sim_inferAtom hops hk hio hlo v X _).pre (by rintro s - rfl; exact ⟨hv, hr⟩))
  | lit kd x =>
    exact Sim.eqS (ioStepS_atom _ _ _ _ _ (hkX.trans rfl ▸ .inr (.inl rfl)))
      ((sim_inferAtom hops hk hio hlo v X _).pre (by rintro s - rfl; exact ⟨hv, hr⟩))
  | app h args =>
    subst hX
    dsimp only
    obtain ⟨⟨hh, hargs⟩, -, rh, hrh, -⟩ := hok
    have hvh : VR s0 h (absV s0 h) := ⟨⟨hh.1, Nat.lt_trans hh.2 hv.1.2⟩, rfl⟩
    refine Sim.readL fun s0' _ hs => ?_
    subst hs
    cases hb : ioK (rowD s0' h).kind with
    | false => exact Sim.fail
    | true =>
      dsimp only
      have hio1 : (absV s0' h).ioHead = true := by
        rw [ioHead_kind, VR.kind hI0 hvh]; exact hb
      refine Sim.eqS (ioStepS_app _ _ _ _ _ hio1) ?_
      refine Sim.bindF ((hinf h _).pre (by rintro s - rfl; exact hvh))
        fun t T s1 hI1 hle1 ht => ?_
      exact (sim_walkIO hops hk hwh args t T _).pre (by
        rintro s - rfl
        exact ⟨ht, VRs.mono hI0.wf hle1
          ⟨fun x hx => ⟨(hargs x hx).1, Nat.lt_trans (hargs x hx).2 hv.1.2⟩, rfl⟩⟩)
  | proj sn i subj =>
    subst hX
    dsimp only
    have hsb : VR s0 subj (absV s0 subj) := ⟨⟨hok.1, Nat.lt_trans hok.2 hv.1.2⟩, rfl⟩
    refine Sim.eqS (inferProjIOS_tail _ _ _ _ _ _) ?_
    refine Sim.bindF ((hinf subj _).pre (by rintro s - rfl; exact hsb))
      fun tp Tp s1 hI1 hle1 htp => ?_
    refine Sim.readL fun s1' _ hs => ?_
    subst hs
    rw [VR.neverPi hI1 htp]
    cases (rowD s1' tp).kind != 6 with
    | false => exact Sim.fail
    | true =>
      rw [if_pos rfl]
      exact (sim_projTail (R := VR) (fin2 := pure) (fin := M.lift) hops hk hio hwh
        (sim_guard hops hk hio hcmp hwh hinf) (fun t T => Sim.pure fun s _ ht => ht)
        sn i tp subj _ Tp _).pre (by
          rintro s - rfl
          exact ⟨by rw [hle1.atoms.name], htp, hsb.mono hI0.wf hle1⟩)
  | thunk n f =>
    dsimp only
    obtain ⟨e, fr, hn, hf, hcov, hc⟩ := VR.clos hI0 hv hr (.inr (.inr rfl))
    obtain rfl : X = .thunk e fr.inst fr.slots := by
      rcases hc with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
      · exact nomatch h
      · exact nomatch h
      · exact h
    clear hX hc
    obtain ⟨en, hen⟩ := get_of_lt hn.1
    have hrow : nodeRow s0 n = some en.row := by simp [nodeRow, hen]
    have habs := absN_eq (a := s0.atoms) (hI0.wf.nodes.kids n en hen) hen
    rw [hn.2] at habs
    have hFv : e.hasFvar = false := by rw [← hn.2]; exact absN_noFvar hI0.wf.nodes _
    obtain ⟨H, As, hHA, hH⟩ := evalHeadArgs_fn e fr hcov hFv
    refine Sim.readL fun s0' _ hs => ?_
    subst hs
    rw [hrow]
    cases hnr : en.row with
    | letE ty vv b =>
      rw [hnr] at habs
      dsimp only
      have hH' : H = .thunk e (trimFor e fr).inst (trimFor e fr).slots := by
        rw [habs] at hH ⊢
        exact (Option.some.inj hH).symm
      have hr12 := redHead_of_kind (H := H) (.inr (by rw [hH']; rfl))
      have hr0 : H.redHead0 = true := by rw [hH', habs]; rfl
      refine Sim.eqS (mS' := wcS (.thunk e fr.inst fr.slots) >>= infioS) (by
        rw [ioStepS_thunk _ _ _ _ _ hHA hr12.1 hr12.2]
        simp only [hr0, Bool.true_or, if_true]) ?_
      refine Sim.bindF ((hwc v _).pre (by rintro s - rfl; exact hv))
        fun r R s1 hI1 hle1 hr1 => ?_
      by_cases hrv : r = v
      · rw [if_pos hrv]; exact Sim.fail
      · rw [if_neg hrv]; exact (hinf r R).pre (by rintro s - rfl; exact hr1)
    | app fn x hd =>
      rw [hnr] at habs
      dsimp only
      obtain ⟨hhd, hhdN⟩ := hI0.wf.nodes.head n en fn x hd hen hnr
      have hnhd : NR s0' hd e.getAppFn := ⟨Nat.lt_trans hhd hn.1, by rw [hhdN, habs]; rfl⟩
      refine Sim.bindLF (b := H) (R := VR)
        ((sim_evalP hops hk (covers_getAppFn e hcov) hH).pre (by
          rintro s - rfl; exact ⟨hnhd, hf⟩)) fun hv' s1 hI1 hle1 hhv => ?_
      refine Sim.readL fun s1' _ hs => ?_
      subst hs
      by_cases hkd : (rowD s1' hv').kind = 5 ∨ (rowD s1' hv').kind = 9
      · rw [if_pos hkd]
        have hkH : kindV H = (rowD s1' hv').kind := VR.kind hI1 hhv
        have hr12 := redHead_of_kind (H := H) (by rw [hkH]; exact hkd)
        rw [ioStepS_thunk _ _ _ _ _ hHA hr12.1 hr12.2]
        refine Sim.bindF ((hwc v _).pre (by rintro s - rfl; exact hv.mono hI0.wf hle1))
          fun r R s2 hI2 hle2 hr2 => ?_
        by_cases hrv : r = v
        · rw [if_pos hrv]; exact Sim.fail
        · rw [if_neg hrv]
          refine Sim.readL fun s2' _ hs => ?_
          subst hs
          cases hok2 : ((rowD s1' hv').kind == 5 || neutTag2 s2' r) with
          | false => exact Sim.fail
          | true =>
            dsimp only
            have hcond : (H.redHead0 || R.neutTag) = true := by
              rcases Bool.or_eq_true _ _ |>.mp hok2 with h5 | hnt
              · rw [redHead0_of_kind (by rw [hkH]; exact beq_iff_eq.mp h5)]; rfl
              · rw [neutTag_spec hI2 hr2, hnt, Bool.or_true]
            rw [if_pos hcond]
            exact (hinf r R).pre (by rintro s - rfl; exact hr2)
      · rw [if_neg hkd]; exact Sim.fail
    | _ => exact Sim.fail

end Step

/-! ## The memo around the step -/

/-- **`infer_val_io`** (`13_tc.pk:644-692`) at a value that is not a `∀`-closure: the memo
`VTY(v)` (a thunk and a λ-closure are keyed by their node and frame, `L2/TyKey`). -/
def ioVal2 (ops : AtomOps) (io : InstOps) (lo : LvlOps) (cmp : LvlCmp) (k : Nat)
    (wc2 wh2 infio2 : Nat → K Nat) (v : Nat) : K Nat :=
  K.read (fun s => rowD s v) >>= fun r =>
    match r with
    | .thunk n f =>
      memo2 (getTyio2 (.node n f)) (putTyio2 (.node n f))
        (ioStep2 ops io lo cmp k wc2 wh2 infio2 v)
    | .lam n f =>
      memo2 (getTyio2 (.node n f)) (putTyio2 (.node n f))
        (ioStep2 ops io lo cmp k wc2 wh2 infio2 v)
    | .pi _ _ => K.fail .internal
    | .none => K.fail .internal
    | _ =>
      memo2 (getTyio2 (.val v)) (putTyio2 (.val v)) (ioStep2 ops io lo cmp k wc2 wh2 infio2 v)

section Val
variable {ops : AtomOps} {io : InstOps} {lo : LvlOps} {cmp : LvlCmp} (hops : ops.OK)
  (hk : ops.KeepsInj) (hio : io.OK) (hlo : lo.OK) (hcmp : cmp.OK) {k : Nat}
  {wc2 wh2 infio2 : Nat → K Nat} {wcS whS infioS : Val → NM.M St Val}
  (hwc : RedSim env tr wc2 wcS) (hwh : RedSim env tr wh2 whS) (hinf : IoSim env tr infio2 infioS)
include hops hk hio hlo hcmp hwc hwh hinf

/-- **`infer_val_io` is L1's cheap value step** (`Arms.OK.ioVal`). -/
theorem sim_ioVal (v : Nat) (X : Val) :
    Sim env tr (fun s => VR s v X) (ioVal2 ops io lo cmp k wc2 wh2 infio2 v)
      (memo (getTyio X) (putTyio (Policy.trace tr) X)
        (inferIOStepS (rcS (Policy.trace tr)) env (guardMemoS (Policy.trace tr)) wcS whS
          infioS X)) VR := by
  unfold ioVal2
  refine Sim.readL fun s0 hI0 hv => ?_
  obtain ⟨r, hr⟩ := get_of_lt hv.1.2
  rw [rowD_of hr]
  have hstep := sim_ioStep hops hk hio hlo hcmp hwc hwh hinf (k := k) v X
  have hmono : ∀ s s', Inv s → s.Le s' → (VR s v X ∧ s.vals[v]? = some r) →
      (VR s' v X ∧ s'.vals[v]? = some r) :=
    fun s s' hI hle h => ⟨h.1.mono hI.wf hle, hle.vals v r h.2⟩
  have hstep' : Sim env tr (fun s => VR s v X ∧ s.vals[v]? = some r)
      (ioStep2 ops io lo cmp k wc2 wh2 infio2 v)
      (inferIOStepS (rcS (Policy.trace tr)) env (guardMemoS (Policy.trace tr)) wcS whS
        infioS X) VR := hstep.pre fun s _ h => h.1
  have hpre : ∀ s, Inv s → s = s0 → VR s v X ∧ s.vals[v]? = some r := by
    rintro s - rfl; exact ⟨hv, hr⟩
  have hnode : ∀ n f, r = .thunk n f ∨ r = .lam n f →
      ∀ s, Inv s → (VR s v X ∧ s.vals[v]? = some r) → KR s (.node n f) X := by
    intro n f hc s hI ⟨hv', hr'⟩
    obtain ⟨e, fr, hn, hf, -, hcase⟩ := VR.clos hI hv' hr'
      (hc.elim (fun h => .inr (.inr h)) fun h => .inl h)
    refine ⟨⟨hn.1, hf.1⟩, ?_⟩
    show nodeVal (absN s.atoms s.nodes n) (absF s f) = X
    rw [hn.2, hf.2]
    rcases hcase with ⟨-, ty, b, rfl, rfl⟩ | ⟨h1, -⟩ | ⟨h1, rfl⟩
    · rfl
    · rcases hc with h | h <;> (rw [h] at h1; cases h1)
    · subst h1
      obtain ⟨⟨en, hen, hal⟩, -⟩ := hI.wf.rows v _ hr'
      have habs := absN_eq (a := s.atoms) (hI.wf.nodes.kids _ en hen) hen
      rw [hn.2] at habs
      cases hrow : en.row <;> rw [hrow] at hal habs <;>
        first | (rw [habs]; rfl) | cases hal
  have hval : r.isClos = false →
      ∀ s, Inv s → (VR s v X ∧ s.vals[v]? = some r) → KR s (.val v) X :=
    fun hcl s _ ⟨hv', hr'⟩ =>
      ⟨⟨hv'.1, fun r' h => by rw [hr'] at h; exact Option.some.inj h ▸ hcl⟩, hv'.2⟩
  cases r with
  | none => exact Sim.fail
  | pi n f => exact Sim.fail
  | thunk n f =>
    exact (sim_memoTyio (hnode n f (.inl rfl)) hmono hstep').pre hpre
  | lam n f =>
    exact (sim_memoTyio (hnode n f (.inr rfl)) hmono hstep').pre hpre
  | sort l => exact (sim_memoTyio (hval rfl) hmono hstep').pre hpre
  | const c ls => exact (sim_memoTyio (hval rfl) hmono hstep').pre hpre
  | var lv ty => exact (sim_memoTyio (hval rfl) hmono hstep').pre hpre
  | lit kd x => exact (sim_memoTyio (hval rfl) hmono hstep').pre hpre
  | app h args => exact (sim_memoTyio (hval rfl) hmono hstep').pre hpre
  | proj sn i subj => exact (sim_memoTyio (hval rfl) hmono hstep').pre hpre

end Val

/-! ## `infer_val_full_x` away from the spines (`13_tc.pk:693-742`) -/

theorem valStepS_plain {O : OracleS St} {n : Nat} {infpS : Val → NM.M St (TVal × Pend)}
    {infnS : Expr → Frame → NM.M St (TVal × Pend)}
    {chkS : Val → TVal → Val → NM.M St Bool} {infioS : Val → NM.M St Val} {X : Val}
    (h : kindV X ≠ 7) :
    valStepS O env tr n infpS infnS chkS infioS X =
      memo (getTyf X) (putTyf (Policy.trace tr) X)
        (inferStepS env (guardMemoS (Policy.trace tr)) (rcS (Policy.trace tr))
          (rhS (Policy.trace tr)) (whnfS (Policy.trace tr) O env n) infpS
          (fun e fr _ => dropN infnS e fr) chkS infioS X) := by
  unfold valStepS
  cases X <;> first | rfl | exact absurd rfl h

/-- A type that is a value, without origin. -/
theorem sim_valOg {pre : State → Prop} {c2 : K Nat} {cS : NM.M St Val}
    (h : Sim env tr pre c2 cS VR) :
    Sim env tr pre (c2 >>= fun t => pure (T2.val t, none))
      (cS >>= fun t => pure (TVal.val t, none)) TPR :=
  Sim.bind h fun t T => Sim.pure fun s _ hp =>
    ⟨(show TR s (T2.val t) (TVal.val T) from ⟨hp.1.1, congrArg TVal.val hp.1.2⟩),
      ⟨trivial, rfl⟩, trivial⟩

/-- **`infer_val_full_x`** at a value that is not a thunk or a closure: the memo `VTYF(v)`;
`infer_atom`; a projection through the type of its subject and `infer_proj`.  The spine
(`:701-731`, the origin entry and the walk over the argument values) is the parameter
`appV`. -/
def valP2 (ops : AtomOps) (io : InstOps) (lo : LvlOps) (cmp : LvlCmp) (k : Nat)
    (appV : Nat → K (T2 × Pend2)) (wh2 : Nat → K Nat) (infp2 : Nat → K (T2 × Pend2))
    (infio2 : Nat → K Nat) (v : Nat) : K (T2 × Pend2) :=
  K.read (fun s => rowD s v) >>= fun r =>
    match r with
    | .app _ _ => appV v
    | .proj sn i subj =>
      memo2 (getTyf2 (.val v)) (putTyf2 (.val v))
        (noOg2 ((infp2 subj >>= fun p => pure p.1) >>= fun T =>
          match T with
          | .val tp =>
            projType2 ops io k (guard2 ops io cmp k wh2 infio2) wh2 (fun t => pure (.val t))
              sn i tp subj
          | .lamTy _ _ => K.fail .internal))
    | .lam _ _ => K.fail .internal
    | .pi _ _ => K.fail .internal
    | .thunk _ _ => K.fail .internal
    | .none => K.fail .internal
    | r =>
      memo2 (getTyf2 (.val v)) (putTyf2 (.val v))
        (inferAtom2 ops io lo k r >>= fun t => pure (.val t, none))

theorem sim_valP {ops : AtomOps} {io : InstOps} {lo : LvlOps} {cmp : LvlCmp} (hops : ops.OK)
    (hk : ops.KeepsInj) (hio : io.OK) (hlo : lo.OK) (hcmp : cmp.OK) {k m : Nat}
    {O : OracleS St} {wh2 : Nat → K Nat}
    (hwh : RedSim env tr wh2 (whnfS (Policy.trace tr) O env m))
    {infp2 : Nat → K (T2 × Pend2)} {infpS : Val → NM.M St (TVal × Pend)}
    (hinfp : InfPSim env tr infp2 infpS) {infio2 : Nat → K Nat} {infioS : Val → NM.M St Val}
    (hinf : IoSim env tr infio2 infioS) {chkS : Val → TVal → Val → NM.M St Bool}
    {infnS : Expr → Frame → NM.M St (TVal × Pend)}
    {appV : Nat → K (T2 × Pend2)}
    (happ : ∀ v X, kindV X = 7 → Sim env tr (fun s => VR s v X) (appV v)
      (valStepS O env tr m infpS infnS chkS infioS X) TPR) (v : Nat) (X : Val) :
    Sim env tr (fun s => VR s v X) (valP2 ops io lo cmp k appV wh2 infp2 infio2 v)
      (valStepS O env tr m infpS infnS chkS infioS X) TPR := by
  unfold valP2
  refine Sim.readL fun s0 hI0 hv => ?_
  obtain ⟨r, hr⟩ := get_of_lt hv.1.2
  have hkX : kindV X = r.kind := by rw [← hv.2]; exact kind_abs hI0.wf hr
  rw [rowD_of hr]
  have hmono : ∀ s s', Inv s → s.Le s' → (VR s v X ∧ s.vals[v]? = some r) →
      (VR s' v X ∧ s'.vals[v]? = some r) :=
    fun s s' hI hle h => ⟨h.1.mono hI.wf hle, hle.vals v r h.2⟩
  have hpre : ∀ s, Inv s → s = s0 → VR s v X ∧ s.vals[v]? = some r := by
    rintro s - rfl; exact ⟨hv, hr⟩
  have hval : r.isClos = false →
      ∀ s, Inv s → (VR s v X ∧ s.vals[v]? = some r) → KR s (.val v) X :=
    fun hcl s _ ⟨hv', hr'⟩ =>
      ⟨⟨hv'.1, fun r' h => by rw [hr'] at h; exact Option.some.inj h ▸ hcl⟩, hv'.2⟩
  have hatom : r.kind = 1 ∨ r.kind = 2 ∨ r.kind = 3 ∨ r.kind = 4 → r.isClos = false →
      Sim env tr (fun s => s = s0)
        (memo2 (getTyf2 (.val v)) (putTyf2 (.val v))
          (inferAtom2 ops io lo k r >>= fun t => pure (.val t, none)))
        (valStepS O env tr m infpS infnS chkS infioS X) TPR := by
    intro hat hcl
    have hat' : kindV X = 1 ∨ kindV X = 2 ∨ kindV X = 3 ∨ kindV X = 4 := by rw [hkX]; exact hat
    rw [valStepS_plain (by rcases hat' with h | h | h | h <;> rw [h] <;> decide)]
    exact (sim_memoTyf (hval hcl) hmono (Sim.eqS (inferStepS_atom _ _ _ _ _ _ _ _ hat')
      (sim_valOg (sim_inferAtom hops hk hio hlo v X r)))).pre hpre
  cases r with
  | none => exact Sim.fail
  | lam n f => exact Sim.fail
  | pi n f => exact Sim.fail
  | thunk n f => exact Sim.fail
  | app h args => exact (happ v X hkX).pre (by rintro s - rfl; exact hv)
  | sort l => exact hatom (.inl rfl) rfl
  | lit kd x => exact hatom (.inr (.inl rfl)) rfl
  | const c ls => exact hatom (.inr (.inr (.inl rfl))) rfl
  | var lv ty => exact hatom (.inr (.inr (.inr rfl))) rfl
  | proj sn i subj =>
    rw [valStepS_plain (by rw [hkX]; exact fun h => nomatch h)]
    refine (sim_memoTyf (hval rfl) hmono ?_).pre hpre
    refine Sim.fix fun s1 hI1 ⟨hv1, hr1⟩ => ?_
    obtain rfl : X = .proj (s1.atoms.name sn) i (absV s1 subj) := by
      rw [← hv1.2, hI1.wf.absV_eq hr1]; rfl
    have hok := hI1.wf.rows v _ hr1
    have hsb : VR s1 subj (absV s1 subj) := ⟨⟨hok.1, Nat.lt_trans hok.2 hv1.1.2⟩, rfl⟩
    refine Sim.eqS (mS' := noOg (dropOg infpS (absV s1 subj) >>= fun T =>
        match T with
        | .val tp =>
          projTailS env (whnfS (Policy.trace tr) O env m)
            (fun entry us => guardMemoS (Policy.trace tr) (.const (s1.atoms.name sn) us) i
              (projGuardS env (whnfS (Policy.trace tr) O env m)
                (guardRowsS env (whnfS (Policy.trace tr) O env m) infioS) entry us))
            finVal (s1.atoms.name sn) i (absV s1 subj) tp
        | _ => M.fail)) (congrArg noOg (inferProjS_tail _ _ _ _ _ _)) ?_
    refine sim_noOg ?_
    refine Sim.bindF (R := TR) (Sim.bind ((hinfp subj _).pre (by rintro s - rfl; exact hsb))
      fun p P => Sim.pure fun s _ hp => hp.1.1) fun T T' s2 hI2 hle2 hT => ?_
    cases T with
    | lamTy a b => exact Sim.fail
    | val tp =>
      obtain ⟨htok, rfl⟩ := hT
      have htp : VR s2 tp (absV s2 tp) := ⟨htok, rfl⟩
      have hfin : ∀ (t : Nat) (T : Val), Sim env tr (fun s => VR s t T)
          (Pure.pure (T2.val t) : K T2) (finVal (some T) : NM.M St TVal) TR := fun t T =>
        Sim.pure (b := TVal.val T) fun s _ ht =>
          (show TR s (T2.val t) (TVal.val T) from ⟨ht.1, congrArg TVal.val ht.2⟩)
      exact (sim_projTail (R := TR) (fin2 := fun t => Pure.pure (T2.val t)) (fin := finVal)
        hops hk hio hwh (sim_guard hops hk hio hcmp hwh hinf) hfin sn i tp subj _
        (absV s2 tp) _).pre (by
          rintro s - rfl
          exact ⟨by rw [hle2.atoms.name], htp, hsb.mono hI1.wf hle2⟩)

#print axioms NM.L2.sim_ioVal
#print axioms NM.L2.sim_valP

end NM.L2
