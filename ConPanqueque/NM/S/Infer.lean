import ConPanqueque.NM.S.Whnf
import ConPanqueque.NM.S.InferRules
import ConPanqueque.NM.S.InferIO

/-!
# NM/S/Infer: inference and checking of the stateful machine, with the type memos

* `inferStepS` — one step of full inference by the shape of the value (`inferStep`).
* `inferIOS` — the cheap grade (`infer_val`), memo `tyio`.
* `inferS` / `checkS` — the full grade (`infer_val_full`, `check_arg`), memo `tyf`: keyed by
  the value; for a thunk or a closure the value IS "node + trimmed frame", the prototype's
  `tyt` key; the entry is the type value or "the type of this λ-closure" (`TVal`).
* `checkS` at a λ-closure type: the verdict memo `chk`, keyed by (closure, `whnf` of the type), whoever the
  subject is; the row is `ChkPAt` (the closure's grading a premise, `NM/S/State.lean`).
* `inferCheckS_sound`, `inferIOS_sound`: sound at every fuel and depth, for every policy,
  relative to a stateful oracle sound at every depth.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V]

/-- The guard memo of the stateful machine satisfies the memo's contract. -/
theorem guardMemoS_gm {P : Policy} {env : Env} (m : EnvModel V env) :
    GmFnS m (St.Inv env m.M) (guardMemoS P) :=
  fun _ _ _ _ _ hent hc => guardMemoS_spec m hent hc

/-- A type without origin. -/
def noOg {σ : Type} (c : M σ TVal) : M σ (TVal × Pend) := c >>= fun T => pure (T, none)

theorem noOg_spec {σ : Type} {env : Env} {m : EnvModel V env} {I : σ → Prop} {c : M σ TVal}
    {d : Nat} {e : Expr} (h : Triple I c fun T => TClaim m.M d e T ∧ T.GoodAt env d) :
    Triple I (noOg c) fun p =>
      TClaim m.M d e p.1 ∧ p.1.GoodAt env d ∧ PendInv m d e p.1 p.2 :=
  Triple.bind h fun T hT => Triple.pure ⟨hT.1, hT.2, by cases T <;> trivial⟩

/-- **One step of inference**, by the shape of the value.  The result carries the origin of a
λ-type (PROOF-ARCH §20.2): the walk of a spine starts from the head's type WITH its origin
(`infp`) and returns the origin it ends with; every other shape has none.  The body of the root
of a λ-type met by the walk is typed by `infe` (the flat engine: as a NODE under its frame,
`pi_cod_walk`, `nm-pancake/src/13_tc.pk:171` at ab85d44). -/
def inferStepS {σ : Type} (env : Env) (gm : Val → Nat → M σ Bool → M σ Bool)
    (rc rh : Expr → Frame → M σ Unit) (wh : Val → M σ Val)
    (infp : Val → M σ (TVal × Pend)) (infe : Expr → Frame → Val → M σ TVal)
    (chk : Val → TVal → Val → M σ Bool) (infv : Val → M σ Val) : Val → M σ (TVal × Pend)
  | .dummy => M.fail
  | .sort u => pure (.val (.sort (.succ u)), none)
  | .lit l => noOg (M.lift ((litType env l).map .val))
  | .const c us => noOg (M.lift ((constType env c us).map .val))
  | .var _ ty => pure (.val ty, none)
  | .pi ty b inst slots => noOg (inferPiS rc wh (fun _ _ => dropOg infp) ty b inst slots)
  | .lam ty b inst slots => noOg (inferLamS rc wh (fun _ _ => dropOg infp) ty b inst slots)
  | .app h args =>
    infp h >>= fun Th =>
      walkS rc wh infe chk Th (args.map fun a => (a, dropOg infp a))
  | .proj s i subj =>
    noOg (inferProjS env wh (dropOg infp) (memoGuard env gm wh infv s i) s i subj)
  | .thunk (.letE ty v b) inst slots =>
    noOg (inferLetS rc wh (fun _ _ => dropOg infp) chk ty v b inst slots)
  | .thunk e inst slots =>
    match evalHeadArgs e ⟨inst, slots⟩ with
    | some (h, args) =>
      rh e ⟨inst, slots⟩ >>= fun _ => infp h >>= fun Th =>
        walkS rc wh infe chk Th (args.map fun a => (a, dropOg infp a))
    | none => M.fail

theorem inferStepS_sound {σ : Type} {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    {I : σ → Prop} {rc rh : Expr → Frame → M σ Unit} {wh : Val → M σ Val}
    {infp : Val → M σ (TVal × Pend)} {infe : Expr → Frame → Val → M σ TVal}
    {chk : Val → TVal → Val → M σ Bool} {infv : Val → M σ Val} (hrc : RecFnS env I rc)
    (hrh : RecFnS env I rh) {gm : Val → Nat → M σ Bool → M σ Bool} (hgm : GmFnS m I gm)
    (hwh : ∀ d, RedFnS m d I wh) (hinfp : ∀ d, InfPFnS m d I infp)
    (hinfe : ∀ d, InfEFnS m d I infe)
    (hchk : ∀ d, ChkFnS m d I chk)
    (hinfv : ∀ d, IoFnS m d I infv) {d : Nat} {v : Val} (hv : v.GoodAt env d) :
    Triple I (inferStepS env gm rc rh wh infp infe chk infv v) fun T =>
      TClaim m.M d v.rb T.1 ∧ T.1.GoodAt env d ∧ PendInv m d v.rb T.1 T.2 := by
  have hinf : ∀ d, InfFnS m d I (dropOg infp) := fun d => (hinfp d).drop
  have hinfE : ∀ d, InfEFnS m d I fun _ _ => dropOg infp := fun d => (hinf d).toE
  have spine : ∀ (hd : Val) (args : List Val), v.rb = Expr.mkAppN hd.rb (rbs args) →
      hd.GoodAt env d → Goods env d args →
      Triple I (infp hd >>= fun Th => walkS rc wh infe chk Th
          (args.map fun a => (a, dropOg infp a))) fun T =>
        TClaim m.M d v.rb T.1 ∧ T.1.GoodAt env d ∧ PendInv m d v.rb T.1 T.2 := by
    intro hd args hrb hhd hargs
    refine Triple.bind (hinfp d hd hhd) fun Th ⟨h1, h2, h3⟩ => ?_
    rw [hrb]
    have hmap : (args.map fun a => (a, dropOg infp a)).map (·.1) = args := by
      rw [List.map_map]; exact List.map_id _
    have hok : ArgsOk m d I (args.map fun a => (a, dropOg infp a)) := by
      intro p hp
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
      exact ⟨hargs a ha, hinf d a (hargs a ha)⟩
    have := walkS_sound m hrc (hwh d) hinfe (hchk d) _ Th hd.rb h1 h2 h3 hok
    rwa [hmap] at this
  unfold inferStepS
  split
  · exact Triple.fail
  · exact Triple.pure ⟨fun φ => Infer.sort_sound, ⟨⟨trivial, rfl, trivial⟩, trivial⟩, trivial⟩
  · refine noOg_spec (Triple.lift fun T h => ?_)
    rw [Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    exact litType_sound m hin ht
  · refine noOg_spec (Triple.lift fun T h => ?_)
    rw [Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    exact constType_sound m ht
  · rename_i l ty
    have hwf := hv.wf
    have hres := hv.res
    have hbl := hv.below
    rw [Val.WF] at hwf
    rw [Val.Res] at hres
    rw [Val.Below] at hbl
    refine Triple.pure ⟨fun φ => ?_, ⟨⟨hwf.1, hwf.2, hres⟩, hbl.2.mono (Nat.le_of_lt hbl.1) _⟩,
      trivial⟩
    rw [Val.rb]
    exact Infer.fvar_sound hbl.1
  · exact noOg_spec (inferPiS_sound m hrc hwh hinfE hv)
  · exact noOg_spec (inferLamS_sound m hrc hwh hinfE hv)
  · rename_i hd args
    obtain ⟨h1, h2⟩ := app_good_inv hv
    exact spine hd args (by rw [Val.rb]) h1 h2
  · exact noOg_spec (inferProjS_sound m (hwh d)
      (fun entry us hent => memoGuard_sound m hgm hwh hinfv entry us hent) hv
      (hinf d _ (proj_good_inv hv)))
  · exact noOg_spec (inferLetS_sound m hrc (hwh d) (hinfE d) (hchk d) hv)
  · rename_i e inst slots _
    split
    · rename_i hd args hs
      obtain ⟨h1, h2, h3⟩ := Val.spine?_good (v := .thunk e inst slots) hv hs
      exact Triple.bind (hrh _ _ _ (EvOk.of_thunk hv)) fun _ _ => spine hd args h1 h2 h3
    · exact Triple.fail

/-- **The λ-against-`∀` check of a closure, for the verdict memo**: `checkLamS` with the
closure itself as the subject (the fresh variable is at the closure's and the type's own
level, whoever the subject is); the claim is about the closure, its grading a premise. -/
theorem checkLamS_clos {σ : Type} {env : Env} (m : EnvModel V env) {I : σ → Prop}
    {rc : Expr → Frame → M σ Unit}
    {cv : Val → Val → M σ Bool} {wh : Val → M σ Val} {inf : Expr → Frame → Val → M σ TVal}
    {rec : Val → TVal → Val → M σ Bool} (hrc : RecFnS env I rc)
    (hcv : ∀ d, ConvFnS m d I cv) (hwh : ∀ d, RedFnS m d I wh) (hinf : ∀ d, InfEFnS m d I inf)
    (hrec : ∀ d, ChkFnS m d I rec) {d : Nat} {A : Val} {ty b : Expr} {inst : Inst}
    {slots : List Val} (hA : A.GoodAt env d) (hG : (Val.lam ty b inst slots).GoodAt env d) :
    Triple I (checkLamS rc cv wh inf rec (.lam ty b inst slots) ty b inst slots A) fun r =>
      r = true → ChkPAt m.M d (Val.lam ty b inst slots).rb A.rb := by
  have hAl : A.GoodAt env (lamLevel (.lam ty b inst slots) A slots) :=
    hA.at_vd.mono (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
  have hGl : (Val.lam ty b inst slots).GoodAt env (lamLevel (.lam ty b inst slots) A slots) :=
    hG.at_vd.mono (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
  have hc := Clo.of_lam hGl
  unfold checkLamS
  refine Triple.bind (hwh _ A hAl) fun w ⟨hred, hpG⟩ => ?_
  split
  · rename_i ty' b' inst' slots' _
    have hc' := Clo.of_pi hpG
    split
    · rename_i dom dom' hdom hdom'
      obtain ⟨hd1, hdG⟩ := hc.dom hdom
      obtain ⟨hd1', hdG'⟩ := hc'.dom hdom'
      refine Triple.bind (hrc _ _ _ hc.evOkDom) fun _ _ => ?_
      refine Triple.bind (hrc _ _ _ hc'.evOkDom) fun _ _ => ?_
      refine Triple.bind (idConv_fn (hcv _) dom dom' hdG hdG') fun r hr => ?_
      split
      · have hconv' := hr rfl
        split
        · rename_i body cod hbody hcod
          obtain ⟨hb1, hbG⟩ := (hc.mono (Nat.le_succ _)).body (fresh_good hdG) hbody
          obtain ⟨hcd1, hcdG⟩ := (hc'.mono (Nat.le_succ _)).body (fresh_good hdG) hcod
          refine Triple.bind (hrc _ _ _ ((hc.mono (Nat.le_succ _)).evOk (fresh_good hdG)).trim)
            fun _ _ => ?_
          refine Triple.bind (hrc _ _ _ ((hc'.mono (Nat.le_succ _)).evOk (fresh_good hdG)).trim)
            fun _ _ => ?_
          refine Triple.bind (hinf _ _ _ body
            ((hc.mono (Nat.le_succ _)).evOk (fresh_good hdG)).trim hbody hbG) fun Tb ⟨hTb1, hTb2⟩ => ?_
          refine Triple.mono (idChk_fn (hrec _) body Tb cod hbG hcdG hTb1 hTb2) fun r' hr' h => ?_
          have hck := hr' h
          rw [hb1, hcd1, fresh_rb] at hck
          have hrb : (Val.lam ty b inst slots).rb = .lam dom.rb
              ((b.instantiateLevelParams inst.ps inst.us).instantiateList (rbs slots) 1) := by
            rw [Val.rb, clos_lam, hd1]
          have hrb' : (Val.pi ty' b' inst' slots').rb = .forallE dom'.rb
              ((b'.instantiateLevelParams inst'.ps inst'.us).instantiateList (rbs slots')
                1) := by
            rw [Val.rb, clos_forallE, hd1']
          have hwl := hGl.below.wscoped (Val.lam ty b inst slots)
          rw [hrb'] at hred
          refine ChkPAt.mono (l := lamLevel (.lam ty b inst slots) A slots) ?_ hwl
            (hAl.below.wscoped _)
          rw [hrb]
          exact fun φ => ChkPSem.red (hred φ) (ChkPSem.lam (hconv' φ) (hck φ))
        · exact Triple.fail
      · exact Triple.pure fun h => nomatch h
    · exact Triple.fail
  · exact Triple.pure fun h => nomatch h

/-- The row of the full type table is the inference claim at every depth. -/
theorem tyRow_iff {env : Env} {M : Name → List Nat → V} {v : Val} {T : TVal × Pend} {d₀ : Nat}
    (hv : v.GoodAt env d₀) :
    TyRowS env M v T ↔ ∀ d, v.GoodAt env d →
      TClaim M d v.rb T.1 ∧ T.1.GoodAt env d ∧ PendRow env M d v.rb T.1 T.2 :=
  ⟨fun h d hd => h.2 d hd.below, fun h => ⟨hv.toGood, fun d hb => h d ⟨hv.toGood, hb⟩⟩⟩

/-- The origin's row is the walk's invariant. -/
theorem pendRow_iff {env : Env} {m : EnvModel V env} {d : Nat} {e : Expr} {T : TVal} {og : Pend} :
    PendInv m d e T og ↔ PendRow env m.M d e T og := by
  cases T with
  | val t => cases og <;> exact ⟨fun _ => trivial, fun _ => trivial⟩
  | lamTy ty b inst slots =>
    cases og with
    | none => exact ⟨fun _ => trivial, fun _ => trivial⟩
    | some p =>
      exact ⟨fun h => ⟨h.rbs, h.root, h.good, h.cov, h.kok, h.psem⟩,
        fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩⟩

theorem ioRow_iff {env : Env} {M : Name → List Nat → V} {v t : Val} {d₀ : Nat}
    (hv : v.GoodAt env d₀) :
    IoRowS env M v t ↔ ∀ d, v.GoodAt env d → InferIOAt M d v.rb t.rb ∧ t.GoodAt env d :=
  ⟨fun h d hd => h.2 d hd.below, fun h => ⟨hv.toGood, fun d hb => h d ⟨hv.toGood, hb⟩⟩⟩

/-- **The thunk an evaluated application is the value of**, by its recorded origin, the
evaluation checked (`NM_ORGTY`; PROOF-ARCH §19.3). -/
def orgThunk (org : Val → Option (Expr × Inst × List Val)) (v : Val) : Option Val :=
  match v with
  | .app _ _ =>
    match org v with
    | some (e, i, s) => if eval e ⟨i, s⟩ = some v then some (.thunk e i s) else none
    | none => none
  | _ => none

theorem orgThunk_spec {env : Env} {d : Nat} {org : Val → Option (Expr × Inst × List Val)}
    (horg : ∀ v e i s, org v = some (e, i, s) → v.GoodAt env d → (Val.thunk e i s).GoodAt env d)
    {v t : Val} (hv : v.GoodAt env d) (h : orgThunk org v = some t) :
    t.GoodAt env d ∧ v.rb = t.rb := by
  unfold orgThunk at h
  split at h
  · split at h
    · rename_i e i s ho
      split at h
      · rename_i he
        obtain rfl := Option.some.inj h
        have ht := horg _ e i s ho hv
        have hwf := ht.wf
        rw [Val.WF] at hwf
        obtain ⟨h1, -, -⟩ := eval_rb (fr := ⟨i, s⟩) ⟨hwf.2, hwf.1⟩ he
        exact ⟨ht, by rw [h1, Val.rb]; rfl⟩
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h

/-- **The node and frame an evaluated application is the value of**, by its recorded origin,
the evaluation checked: the flat engine types the value by `infer` at that node under that frame
(`infer_val_full_x`, `nm-pancake/src/13_tc.pk:732-735` at ab85d44). -/
def orgNode (org : Val → Option (Expr × Inst × List Val)) (v : Val) : Option (Expr × Frame) :=
  match orgThunk org v with
  | some (.thunk e i s) => some (e, ⟨i, s⟩)
  | _ => none

theorem orgNode_eq {org : Val → Option (Expr × Inst × List Val)} {v : Val} {e : Expr}
    {fr : Frame} (h : orgNode org v = some (e, fr)) :
    orgThunk org v = some (.thunk e fr.inst fr.slots) := by
  unfold orgNode at h
  split at h
  · rename_i e' i s ht
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ht
  · exact nomatch h

theorem orgNode_spec {env : Env} {d : Nat} {org : Val → Option (Expr × Inst × List Val)}
    (horg : ∀ v e i s, org v = some (e, i, s) → v.GoodAt env d → (Val.thunk e i s).GoodAt env d)
    {v : Val} {e : Expr} {fr : Frame} (hv : v.GoodAt env d) (h : orgNode org v = some (e, fr)) :
    EvOk env d e fr ∧ v.rb = fr.rb e := by
  obtain ⟨htG, hrb⟩ := orgThunk_spec horg hv (orgNode_eq h)
  refine ⟨EvOk.of_thunk htG, ?_⟩
  rw [hrb, Val.rb]
  rfl

/-! ## The node walk (PO-35; L2-ARCH decision 7)

The flat engine types a NODE under a frame (`infer(n, env, full)`, `nm-pancake/src/13_tc.pk`):
the arguments of an application node are typed as nodes under the frame of the application,
not through the values they evaluate to.  `inferNodeS` is that walk at the full grade; its memo
key is the value `nodeKey e fr` (the thunk of the node over its trimmed frame; for a `λ`/`∀`
node the closure), the prototype's `tyt[(frame, node)]`. -/

/-- The type of a node, without the origin. -/
def dropN {σ : Type} (infn : Expr → Frame → M σ (TVal × Pend)) (e : Expr) (fr : Frame) :
    M σ TVal :=
  infn e fr >>= fun p => pure p.1

/-- The claim of a node walk at a depth: the type of the node's instance under the frame, with
the origin of a λ-type. -/
def InfNFnS {σ : Type} {env : Env} (m : EnvModel V env) (d : Nat) (I : σ → Prop)
    (infn : Expr → Frame → M σ (TVal × Pend)) : Prop :=
  ∀ e fr, EvOk env d e fr → Triple I (infn e fr) fun p =>
    TClaim m.M d (fr.rb e) p.1 ∧ p.1.GoodAt env d ∧ PendInv m d (fr.rb e) p.1 p.2

theorem InfNFnS.drop {σ : Type} {env : Env} {m : EnvModel V env} {d : Nat} {I : σ → Prop}
    {infn : Expr → Frame → M σ (TVal × Pend)} (h : InfNFnS m d I infn) {e : Expr} {fr : Frame}
    (he : EvOk env d e fr) :
    Triple I (dropN infn e fr) fun T => TClaim m.M d (fr.rb e) T ∧ T.GoodAt env d :=
  Triple.bind (h e fr he) fun _ hp => Triple.pure ⟨hp.1, hp.2.1⟩

/-- The node walk types the value of the node. -/
theorem InfNFnS.toE {σ : Type} {env : Env} {m : EnvModel V env} {d : Nat} {I : σ → Prop}
    {infn : Expr → Frame → M σ (TVal × Pend)} (h : InfNFnS m d I infn) :
    InfEFnS m d I fun e fr _ => dropN infn e fr := by
  intro e fr v he hv _
  rw [(eval_rb he.wf hv).1]
  exact h.drop he

/-- The value a node denotes as a memo key, under a frame trimmed for it: the closure of a
`λ`/`∀` node, the thunk of any other. -/
def nodeVal (e : Expr) (fr : Frame) : Val :=
  match e with
  | .lam ty b => .lam ty b fr.inst fr.slots
  | .forallE ty b => .pi ty b fr.inst fr.slots
  | e => .thunk e fr.inst fr.slots

/-- **The key of a node under a frame in the type memo** (`tyt[(fr_for(env, n), n)]`). -/
def nodeKey (e : Expr) (fr : Frame) : Val := nodeVal e (trimFor e fr)

theorem nodeVal_good {env : Env} {d : Nat} {e : Expr} {fr : Frame} :
    (nodeVal e fr).GoodAt env d ↔ EvOk env d e fr := by
  have key : ∀ v : Val, v.WF = (Covers e fr.slots ∧ WFs fr.slots) → v.isDummy = false →
      v.Res env = (Verify.Res env e ∧ Ress env fr.slots) →
      v.Below d = (e.hasFvar = false ∧ Belows d fr.slots) → (v.GoodAt env d ↔ EvOk env d e fr) := by
    intro v h1 h2 h3 h4
    constructor
    · intro h
      have hwf := h.wf
      have hres := h.res
      have hbl := h.below
      rw [h1] at hwf
      rw [h3] at hres
      rw [h4] at hbl
      exact ⟨⟨hwf.2, hwf.1⟩, hres.1, hbl.1, hres.2, hbl.2⟩
    · intro h
      exact ⟨⟨by rw [h1]; exact ⟨h.wf.covers, h.wf.slots⟩, h2, by rw [h3]; exact ⟨h.res, h.ress⟩⟩,
        by rw [h4]; exact ⟨h.nf, h.belows⟩⟩
  cases e <;> exact key _ (by simp only [nodeVal, Val.WF]) rfl (by simp only [nodeVal, Val.Res])
    (by simp only [nodeVal, Val.Below])

theorem nodeVal_rb (e : Expr) (fr : Frame) : (nodeVal e fr).rb = fr.rb e := by
  cases e <;> simp only [nodeVal, Val.rb, Frame.rb]

theorem nodeKey_good {env : Env} {d : Nat} {e : Expr} {fr : Frame} (h : EvOk env d e fr) :
    (nodeKey e fr).GoodAt env d ∧ (nodeKey e fr).rb = fr.rb e :=
  ⟨nodeVal_good.mpr h.trim, by rw [nodeKey, nodeVal_rb, trimFor_rb h.wf]⟩

/-- **The head node and the arguments of an application node** (`infer_app`): each argument is
its value under the frame with the computation that types its NODE under the frame. -/
def nodeArgs {σ : Type} (inf : Expr → M σ TVal) (fr : Frame) :
    Expr → Option (Expr × List (Val × M σ TVal))
  | .app f a =>
    match nodeArgs inf fr f, eval a fr with
    | some (h, as), some v => some (h, as ++ [(v, inf a)])
    | _, _ => none
  | .bvar i => some (.bvar i, [])
  | .fvar i t => some (.fvar i t, [])
  | .sort u => some (.sort u, [])
  | .const c us => some (.const c us, [])
  | .lam t b => some (.lam t b, [])
  | .forallE t b => some (.forallE t b, [])
  | .letE t v b => some (.letE t v b, [])
  | .lit l => some (.lit l, [])
  | .proj s i e => some (.proj s i e, [])

theorem nodeArgs_spec {σ : Type} {env : Env} (m : EnvModel V env) {I : σ → Prop} {d : Nat}
    {inf : Expr → M σ TVal} {fr : Frame}
    (hinf : ∀ a, EvOk env d a fr →
      Triple I (inf a) fun T => TClaim m.M d (fr.rb a) T ∧ T.GoodAt env d) :
    ∀ (e h : Expr) (as : List (Val × M σ TVal)), EvOk env d e fr →
      nodeArgs inf fr e = some (h, as) →
      EvOk env d h fr ∧ fr.rb e = Expr.mkAppN (fr.rb h) (rbs (as.map (·.1))) ∧ ArgsOk m d I as := by
  have leaf : ∀ (e h : Expr) (as : List (Val × M σ TVal)), EvOk env d e fr →
      some (e, ([] : List (Val × M σ TVal))) = some (h, as) →
      EvOk env d h fr ∧ fr.rb e = Expr.mkAppN (fr.rb h) (rbs (as.map (·.1))) ∧
        ArgsOk m d I as := by
    intro e h as he hn
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hn)
    exact ⟨he, rfl, fun _ hx => nomatch hx⟩
  intro e
  induction e with
  | app f a ihf _ =>
    intro h as he hn
    rw [nodeArgs] at hn
    split at hn
    · rename_i h0 as0 v hf hv
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hn)
      obtain ⟨h1, h2, h3⟩ := ihf h0 as0 he.appFn hf
      have hea := he.appArg
      obtain ⟨hv1, hvG⟩ := eval_good hea.wf hea.res hea.nf hea.ress hea.belows hv
      refine ⟨h1, ?_, ?_⟩
      · have happ : fr.rb (.app f a) = .app (fr.rb f) (fr.rb a) := clos_app f a _ _
        rw [happ, h2, ← hv1]
        simp only [rbs_eq_map, List.map_append, List.map_cons, List.map_nil, mkAppN_append_one]
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact h3 p hp
        · obtain rfl := List.mem_singleton.mp hp
          exact ⟨hvG, by rw [hv1]; exact hinf a hea⟩
    · exact nomatch hn
  | bvar _ => intro h as he hn; rw [nodeArgs] at hn; exact leaf _ h as he hn
  | fvar _ _ => intro h as he hn; rw [nodeArgs] at hn; exact leaf _ h as he hn
  | sort _ => intro h as he hn; rw [nodeArgs] at hn; exact leaf _ h as he hn
  | const _ _ => intro h as he hn; rw [nodeArgs] at hn; exact leaf _ h as he hn
  | lam _ _ => intro h as he hn; rw [nodeArgs] at hn; exact leaf _ h as he hn
  | forallE _ _ => intro h as he hn; rw [nodeArgs] at hn; exact leaf _ h as he hn
  | letE _ _ _ => intro h as he hn; rw [nodeArgs] at hn; exact leaf _ h as he hn
  | lit _ => intro h as he hn; rw [nodeArgs] at hn; exact leaf _ h as he hn
  | proj _ _ _ => intro h as he hn; rw [nodeArgs] at hn; exact leaf _ h as he hn

/-- **One step of the node walk**, by the shape of the node, under the frame trimmed for it
(`infer` after the `tyt` miss): binders and `let` type their sub-NODES; an application types
its head node, then walks the argument nodes (`infer_app`, `infer_app_step`); a projection
types the subject's node. -/
def nodeStepS {σ : Type} (env : Env) (gm : Val → Nat → M σ Bool → M σ Bool)
    (rc : Expr → Frame → M σ Unit) (wh : Val → M σ Val)
    (infn : Expr → Frame → M σ (TVal × Pend))
    (chk : Val → TVal → Val → M σ Bool) (infv : Val → M σ Val) (e : Expr) (fr : Frame) :
    M σ (TVal × Pend) :=
  match e with
  | .lam ty b => noOg (inferLamS rc wh (fun e fr _ => dropN infn e fr) ty b fr.inst fr.slots)
  | .forallE ty b => noOg (inferPiS rc wh (fun e fr _ => dropN infn e fr) ty b fr.inst fr.slots)
  | .letE ty v b =>
    noOg (inferLetS rc wh (fun e fr _ => dropN infn e fr) chk ty v b fr.inst fr.slots)
  | .proj s i x =>
    match eval x fr with
    | some subj =>
      noOg (inferProjS env wh (fun _ => dropN infn x fr) (memoGuard env gm wh infv s i) s i
        subj)
    | none => M.fail
  | .app f a =>
    match nodeArgs (fun x => dropN infn x fr) fr (.app f a) with
    | some (h, as) =>
      infn h fr >>= fun Th => walkS rc wh (fun e fr _ => dropN infn e fr) chk Th as
    | none => M.fail
  | _ => M.fail

theorem nodeStepS_sound {σ : Type} {env : Env} (m : EnvModel V env)
    {I : σ → Prop} {rc : Expr → Frame → M σ Unit} {wh : Val → M σ Val}
    {infn : Expr → Frame → M σ (TVal × Pend)}
    {chk : Val → TVal → Val → M σ Bool} {infv : Val → M σ Val} (hrc : RecFnS env I rc)
    {gm : Val → Nat → M σ Bool → M σ Bool} (hgm : GmFnS m I gm)
    (hwh : ∀ d, RedFnS m d I wh) (hinfn : ∀ d, InfNFnS m d I infn)
    (hchk : ∀ d, ChkFnS m d I chk)
    (hinfv : ∀ d, IoFnS m d I infv) {d : Nat} {e : Expr} {fr : Frame}
    (hv : (nodeVal e fr).GoodAt env d) :
    Triple I (nodeStepS env gm rc wh infn chk infv e fr) fun T =>
      TClaim m.M d (nodeVal e fr).rb T.1 ∧ T.1.GoodAt env d ∧
        PendInv m d (nodeVal e fr).rb T.1 T.2 := by
  have hinfE : ∀ d, InfEFnS m d I fun e fr _ => dropN infn e fr := fun d => (hinfn d).toE
  have he : EvOk env d e fr := nodeVal_good.mp hv
  unfold nodeStepS
  split
  · exact noOg_spec (inferLamS_sound m hrc hwh hinfE hv)
  · exact noOg_spec (inferPiS_sound m hrc hwh hinfE hv)
  · exact noOg_spec (inferLetS_sound m hrc (hwh d) (hinfE d) (hchk d) hv)
  · rename_i s i x
    split
    · rename_i subj hx
      have hex := he.proj
      obtain ⟨hs1, hsG⟩ := eval_good hex.wf hex.res hex.nf hex.ress hex.belows hx
      have hp : eval (.proj s i x) fr = some (.proj s i subj) := by rw [eval, hx]; rfl
      obtain ⟨hp1, hpG⟩ := eval_good he.wf he.res he.nf he.ress he.belows hp
      have hrb : (nodeVal (.proj s i x) fr).rb = (Val.proj s i subj).rb := by
        rw [nodeVal_rb, hp1]
      rw [hrb]
      exact noOg_spec (inferProjS_sound m (hwh d)
        (fun entry us hent => memoGuard_sound m hgm hwh hinfv entry us hent) hpG
        (by rw [hs1]; exact (hinfn d).drop hex))
    · exact Triple.fail
  · rename_i f a
    split
    · rename_i h as hna
      obtain ⟨h1, h2, h3⟩ := nodeArgs_spec m (fun x hx => (hinfn d).drop hx) _ h as he hna
      refine Triple.bind (hinfn d h fr h1) fun Th ⟨t1, t2, t3⟩ => ?_
      rw [nodeVal_rb, h2]
      exact walkS_sound m hrc (hwh d) hinfE (hchk d) as Th _ t1 t2 t3 h3
    · exact Triple.fail
  · exact Triple.fail

/-- **The node walk of inference** (`infer(n, env, 1)`): a bound variable and a constant are
typed as values (`infer_val`); a sort and a literal directly; every other node through the
type memo at its key, the step run under the trimmed frame. -/
def inferNodeS {σ : Type} (env : Env) (infp : Val → M σ (TVal × Pend))
    (mem : Val → M σ (TVal × Pend) → M σ (TVal × Pend))
    (step : Expr → Frame → M σ (TVal × Pend)) (e : Expr) (fr : Frame) : M σ (TVal × Pend) :=
  match e with
  | .bvar i =>
    match eval (.bvar i) fr with
    | some v => infp v
    | none => M.fail
  | .const c us =>
    match eval (.const c us) fr with
    | some v => infp v
    | none => M.fail
  | .sort u => pure (.val (.sort (.succ (u.subst fr.inst.ps fr.inst.us))), none)
  | .lit l => noOg (M.lift ((litType env l).map .val))
  | .fvar _ _ => M.fail
  | e => mem (nodeKey e fr) (step e (trimFor e fr))

theorem inferNodeS_sound {σ : Type} {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    {I : σ → Prop} {infp : Val → M σ (TVal × Pend)}
    {mem : Val → M σ (TVal × Pend) → M σ (TVal × Pend)}
    {step : Expr → Frame → M σ (TVal × Pend)} {d : Nat}
    (hinfp : InfPFnS m d I infp)
    (hmem : ∀ (e : Expr) (fr : Frame), EvOk env d e fr →
      Triple I (mem (nodeKey e fr) (step e (trimFor e fr))) fun T =>
        TClaim m.M d (nodeKey e fr).rb T.1 ∧ T.1.GoodAt env d ∧
          PendInv m d (nodeKey e fr).rb T.1 T.2) :
    InfNFnS m d I (inferNodeS env infp mem step) := by
  intro e fr he
  have viaVal : ∀ v, eval e fr = some v → Triple I (infp v) fun p =>
      TClaim m.M d (fr.rb e) p.1 ∧ p.1.GoodAt env d ∧ PendInv m d (fr.rb e) p.1 p.2 := by
    intro v hv
    obtain ⟨h1, hG⟩ := eval_good he.wf he.res he.nf he.ress he.belows hv
    rw [← h1]
    exact hinfp v hG
  have viaKey : Triple I (mem (nodeKey e fr) (step e (trimFor e fr))) fun p =>
      TClaim m.M d (fr.rb e) p.1 ∧ p.1.GoodAt env d ∧ PendInv m d (fr.rb e) p.1 p.2 := by
    have := hmem e fr he
    rwa [(nodeKey_good he).2] at this
  unfold inferNodeS
  split
  · split
    · rename_i v hv; exact viaVal v hv
    · exact Triple.fail
  · split
    · rename_i v hv; exact viaVal v hv
    · exact Triple.fail
  · rename_i u
    have hs : eval (.sort u) fr = some (.sort (u.subst fr.inst.ps fr.inst.us)) := by rw [eval]
    obtain ⟨h1, -⟩ := eval_good he.wf he.res he.nf he.ress he.belows hs
    refine Triple.pure ⟨?_, ⟨⟨trivial, rfl, trivial⟩, trivial⟩, trivial⟩
    rw [← h1]
    exact fun φ => Infer.sort_sound
  · rename_i l
    have hs : eval (.lit l) fr = some (.lit l) := by rw [eval]
    obtain ⟨h1, -⟩ := eval_good he.wf he.res he.nf he.ress he.belows hs
    refine noOg_spec (Triple.lift fun T h => ?_)
    rw [Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    rw [← h1]
    exact litType_sound m hin ht
  · exact Triple.fail
  · exact viaKey

/-! ## The node walk at the cheap grade (`infer(n, env, 0)`; L2-ARCH 9.6 item 4)

The cheap grade is strict: a `λ` node fails; an application and a `let` node are typed through
their VALUE under the trimmed frame (the value's own memo; the flat engine's `tyt` entry with
the grade bit clear is a second cache of it); a `∀` and a projection node recurse on their
sub-nodes at the cheap grade, memoised in `tyio` at the node's key. -/

/-- The claim of a cheap node walk at a depth. -/
def IoNFnS {σ : Type} {env : Env} (m : EnvModel V env) (d : Nat) (I : σ → Prop)
    (infn : Expr → Frame → M σ Val) : Prop :=
  ∀ e fr, EvOk env d e fr → Triple I (infn e fr) fun t =>
    InferIOAt m.M d (fr.rb e) t.rb ∧ t.GoodAt env d

/-- The cheap node walk types the value of the node. -/
theorem IoNFnS.toE {σ : Type} {env : Env} {m : EnvModel V env} {d : Nat} {I : σ → Prop}
    {infn : Expr → Frame → M σ Val} (h : IoNFnS m d I infn) :
    IoEFnS m d I fun e fr _ => infn e fr := by
  intro e fr v he hv _
  rw [(eval_rb he.wf hv).1]
  exact h e fr he

/-- **One step of the cheap node walk** under the frame trimmed for the node: a `∀` types its
sub-nodes, a projection the subject's node. -/
def nodeStepIOS {σ : Type} (env : Env) (gm : Val → Nat → M σ Bool → M σ Bool)
    (rc : Expr → Frame → M σ Unit) (wh : Val → M σ Val)
    (infn : Expr → Frame → M σ Val) (infv : Val → M σ Val) (e : Expr) (fr : Frame) : M σ Val :=
  match e with
  | .forallE ty b => inferPiIOS rc wh (fun e fr _ => infn e fr) ty b fr.inst fr.slots
  | .proj s i x =>
    match eval x fr with
    | some subj =>
      inferProjIOS env wh (fun _ => infn x fr) (memoGuard env gm wh infv s i) s i subj
    | none => M.fail
  | _ => M.fail

theorem nodeStepIOS_sound {σ : Type} {env : Env} (m : EnvModel V env)
    {I : σ → Prop} {rc : Expr → Frame → M σ Unit} {wh : Val → M σ Val}
    {infn : Expr → Frame → M σ Val} {infv : Val → M σ Val} (hrc : RecFnS env I rc)
    {gm : Val → Nat → M σ Bool → M σ Bool} (hgm : GmFnS m I gm)
    (hwh : ∀ d, RedFnS m d I wh) (hinfn : ∀ d, IoNFnS m d I infn)
    (hinfv : ∀ d, IoFnS m d I infv) {d : Nat} {e : Expr} {fr : Frame}
    (hv : (nodeVal e fr).GoodAt env d) :
    Triple I (nodeStepIOS env gm rc wh infn infv e fr) fun t =>
      InferIOAt m.M d (nodeVal e fr).rb t.rb ∧ t.GoodAt env d := by
  have he : EvOk env d e fr := nodeVal_good.mp hv
  unfold nodeStepIOS
  split
  · exact inferPiIOS_sound m hrc hwh (fun d => (hinfn d).toE) hv
  · rename_i s i x
    split
    · rename_i subj hx
      have hex := he.proj
      obtain ⟨hs1, hsG⟩ := eval_good hex.wf hex.res hex.nf hex.ress hex.belows hx
      have hp : eval (.proj s i x) fr = some (.proj s i subj) := by rw [eval, hx]; rfl
      obtain ⟨hp1, hpG⟩ := eval_good he.wf he.res he.nf he.ress he.belows hp
      have hrb : (nodeVal (.proj s i x) fr).rb = (Val.proj s i subj).rb := by
        rw [nodeVal_rb, hp1]
      rw [hrb]
      exact inferProjIOS_sound m (hwh d) (by rw [hs1]; exact hinfn d x fr hex)
        (fun entry us hent => memoGuard_sound m hgm hwh hinfv entry us hent) hpG
    · exact Triple.fail
  · exact Triple.fail

/-- **The cheap node walk** (`infer(n, env, 0)`): a bound variable, a constant, an application
and a `let` are typed through their values (`infer_val_io`); a sort and a literal directly; a
`λ` fails; a `∀` and a projection through the memo at the node's key. -/
def inferIONodeS {σ : Type} (env : Env) (infv : Val → M σ Val)
    (mem : Val → M σ Val → M σ Val) (step : Expr → Frame → M σ Val) (e : Expr) (fr : Frame) :
    M σ Val :=
  match e with
  | .bvar i =>
    match eval (.bvar i) fr with
    | some v => infv v
    | none => M.fail
  | .const c us =>
    match eval (.const c us) fr with
    | some v => infv v
    | none => M.fail
  | .sort u => pure (.sort (.succ (u.subst fr.inst.ps fr.inst.us)))
  | .lit l => M.lift (litType env l)
  | .fvar _ _ => M.fail
  | .lam _ _ => M.fail
  | .app f a =>
    match eval (.app f a) (trimFor (.app f a) fr) with
    | some v => infv v
    | none => M.fail
  | .letE t v b =>
    match eval (.letE t v b) (trimFor (.letE t v b) fr) with
    | some v => infv v
    | none => M.fail
  | e => mem (nodeKey e fr) (step e (trimFor e fr))

theorem inferIONodeS_sound {σ : Type} {env : Env} (m : EnvModel V env)
    (hin : ∀ φ, RulesInputs m φ) {I : σ → Prop} {infv : Val → M σ Val}
    {mem : Val → M σ Val → M σ Val} {step : Expr → Frame → M σ Val} {d : Nat}
    (hinfv : IoFnS m d I infv)
    (hmem : ∀ (e : Expr) (fr : Frame), EvOk env d e fr →
      Triple I (mem (nodeKey e fr) (step e (trimFor e fr))) fun t =>
        InferIOAt m.M d (nodeKey e fr).rb t.rb ∧ t.GoodAt env d) :
    IoNFnS m d I (inferIONodeS env infv mem step) := by
  intro e fr he
  have viaVal : ∀ v, eval e fr = some v → Triple I (infv v) fun t =>
      InferIOAt m.M d (fr.rb e) t.rb ∧ t.GoodAt env d := by
    intro v hv
    obtain ⟨h1, hG⟩ := eval_good he.wf he.res he.nf he.ress he.belows hv
    rw [← h1]
    exact hinfv v hG
  have viaTrim : ∀ v, eval e (trimFor e fr) = some v → Triple I (infv v) fun t =>
      InferIOAt m.M d (fr.rb e) t.rb ∧ t.GoodAt env d := by
    intro v hv
    have ht := he.trim
    obtain ⟨h1, hG⟩ := eval_good ht.wf ht.res ht.nf ht.ress ht.belows hv
    rw [← trimFor_rb he.wf, ← h1]
    exact hinfv v hG
  have viaKey : Triple I (mem (nodeKey e fr) (step e (trimFor e fr))) fun t =>
      InferIOAt m.M d (fr.rb e) t.rb ∧ t.GoodAt env d := by
    have := hmem e fr he
    rwa [(nodeKey_good he).2] at this
  unfold inferIONodeS
  split
  · split
    · rename_i v hv; exact viaVal v hv
    · exact Triple.fail
  · split
    · rename_i v hv; exact viaVal v hv
    · exact Triple.fail
  · rename_i u
    have hs : eval (.sort u) fr = some (.sort (u.subst fr.inst.ps fr.inst.us)) := by rw [eval]
    obtain ⟨h1, -⟩ := eval_good he.wf he.res he.nf he.ress he.belows hs
    refine Triple.pure ⟨?_, ⟨⟨trivial, rfl, trivial⟩, trivial⟩⟩
    rw [← h1]
    exact InferAt.toIO fun φ => Infer.sort_sound
  · rename_i l
    have hs : eval (.lit l) fr = some (.lit l) := by rw [eval]
    obtain ⟨h1, -⟩ := eval_good he.wf he.res he.nf he.ress he.belows hs
    refine Triple.lift fun t h => ?_
    obtain ⟨h2, h3⟩ := litType_sound m hin h
    rw [← h1]
    exact ⟨InferAt.toIO h2, h3⟩
  · exact Triple.fail
  · exact Triple.fail
  · split
    · rename_i v hv; exact viaTrim v hv
    · exact Triple.fail
  · split
    · rename_i v hv; exact viaTrim v hv
    · exact Triple.fail
  · exact viaKey

section Machine
variable (P : Policy) (O : OracleS St) (env : Env)

mutual
/-- **`infer_val_io`**, the cheap grade on values, with the memo `tyio`; a `∀`-closure is typed
by the node walk (`tg == V_PI`: `infer(VA(v), VB(v), 0)`), whose key is the closure. -/
def inferIOS : Nat → Val → M St Val
  | 0, _ => M.fail
  | n + 1, v =>
    match v with
    | .pi ty b inst slots => inferIONS n (.forallE ty b) ⟨inst, slots⟩
    | v =>
      memo (getTyio v) (putTyio P v)
        (inferIOStepS (rcS P) env (guardMemoS P) (whnfCoreS P O env n true) (whnfS P O env n)
          (inferIOS n) v)
/-- **`infer(n, env, 0)`: the cheap node walk**, with the memo `tyio` at the node's key. -/
def inferIONS : Nat → Expr → Frame → M St Val
  | 0, _, _ => M.fail
  | n + 1, e, fr =>
    inferIONodeS env (inferIOS n) (fun k c => memo (getTyio k) (putTyio P k) c)
      (nodeStepIOS env (guardMemoS P) (rcS P) (whnfS P O env n) (inferIONS n) (inferIOS n)) e fr
end

mutual
/-- **`infer_val_full` with the origin of a λ-type**, with the memo `tyf` (the entry holds the
type value and the origin; PROOF-ARCH §20.2). -/
def inferPS : Nat → Val → M St (TVal × Pend)
  | 0, _ => M.fail
  | n + 1, v =>
    match v with
    | .thunk e inst slots => inferNS n e ⟨inst, slots⟩
    | .lam ty b inst slots => inferNS n (.lam ty b) ⟨inst, slots⟩
    | .pi ty b inst slots => inferNS n (.forallE ty b) ⟨inst, slots⟩
    | v =>
      memoF (getTyf v) (putTyf P v)
        (getOrg >>= fun org =>
          match orgNode org v with
          | some (e, fr) => inferNS n e fr
          | none =>
            inferStepS env (guardMemoS P) (rcS P) (rhS P) (whnfS P O env n) (inferPS n)
              (fun e fr _ => dropN (inferNS n) e fr) (checkS n) (inferIOS P O env n) v)
/-- **`infer(n, env, 1)`: the node walk**, with the memo `tyf` at the node's key (the thunk of
the node over its trimmed frame, the closure for a binder: the prototype's `tyt`). -/
def inferNS : Nat → Expr → Frame → M St (TVal × Pend)
  | 0, _, _ => M.fail
  | n + 1, e, fr =>
    inferNodeS env (inferPS n) (fun k c => memoF (getTyf k) (putTyf P k) c)
      (nodeStepS env (guardMemoS P) (rcS P) (whnfS P O env n) (inferNS n) (checkS n) (inferIOS P O env n)) e fr
/-- **`check_arg`**: conversion, or the λ-against-`∀` check. -/
def checkS : Nat → Val → TVal → Val → M St Bool
  | 0, _, _, _ => M.fail
  | _ + 1, _, .val ta, A => O.conv ta A
  | n + 1, _, .lamTy ty b inst slots, A =>
    whnfS P O env n A >>= fun W =>
      memo (getChk (.lam ty b inst slots) W) (putChk P (.lam ty b inst slots) W)
        (checkLamS (rcS P) O.conv (whnfS P O env n) (fun e fr _ => dropN (inferNS n) e fr)
          (checkS n)
          (.lam ty b inst slots) ty b inst slots W)
end

/-- **`infer_val_full`**: the type value of `inferPS`. -/
def inferS (n : Nat) : Val → M St TVal := dropOg (inferPS P O env n)

end Machine

variable {P : Policy} {O : OracleS St} {env : Env}

/-- The memo rule of the cheap type table at a key. -/
theorem ioMemo_spec (m : EnvModel V env) {k : Val} {c : M St Val} {d : Nat}
    (hk : k.GoodAt env d)
    (hc : ∀ d, k.GoodAt env d → Triple (St.Inv env m.M) c fun t =>
      InferIOAt m.M d k.rb t.rb ∧ t.GoodAt env d) :
    Triple (St.Inv env m.M) (memo (getTyio k) (putTyio P k) c) fun t =>
      InferIOAt m.M d k.rb t.rb ∧ t.GoodAt env d :=
  memo_spec (Row := IoRowS env m.M k) (Pd := fun d => k.GoodAt env d)
    (Q := fun d t => InferIOAt m.M d k.rb t.rb ∧ t.GoodAt env d) (getTyio_spec k)
    (fun _ hr => putTyio_spec hr) (fun _ hr => (ioRow_iff hk).mp hr)
    (fun _ hr => (ioRow_iff hk).mpr hr) hc hk

/-- **Cheap inference on values and the cheap node walk are sound**, with their memo. -/
theorem inferIONS_sound (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    (hO : ∀ d, O.Sound m d (St.Inv env m.M)) : ∀ n : Nat,
    (∀ d, IoFnS m d (St.Inv env m.M) (inferIOS P O env n)) ∧
      (∀ d, IoNFnS m d (St.Inv env m.M) (inferIONS P O env n)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun d v _ => ?_, fun d e fr _ => ?_⟩
    · rw [inferIOS]; exact Triple.fail
    · rw [inferIONS]; exact Triple.fail
  | succ n ih =>
    obtain ⟨ihV, ihN⟩ := ih
    have hwh : ∀ d, RedFnS m d (St.Inv env m.M) (whnfS P O env n) :=
      fun d => (machineS_sound m hin hO n d).2.2
    refine ⟨fun d v hv => ?_, fun d => ?_⟩
    · have rest : Triple (St.Inv env m.M) (memo (getTyio v) (putTyio P v)
          (inferIOStepS (rcS P) env (guardMemoS P) (whnfCoreS P O env n true) (whnfS P O env n)
            (inferIOS P O env n) v)) fun t => InferIOAt m.M d v.rb t.rb ∧ t.GoodAt env d := by
        refine ioMemo_spec m hv fun d hv => ?_
        exact inferIOStepS_sound m hin rcS_fn (guardMemoS_gm m) (fun d => (machineS_sound m hin hO n d).2.1 true)
          hwh ihV hv
      cases v with
      | pi ty b inst slots =>
        rw [inferIOS]
        rw [show (Val.pi ty b inst slots).rb = _ from nodeVal_rb (.forallE ty b) ⟨inst, slots⟩]
        exact ihN d _ ⟨inst, slots⟩
          ((nodeVal_good (e := .forallE ty b) (fr := ⟨inst, slots⟩)).mp hv)
      | _ =>
        rw [inferIOS] <;>
          first | exact rest | (intros; contradiction)
    · have hdef : inferIONS P O env (n + 1) = fun e fr =>
          inferIONodeS env (inferIOS P O env n) (fun k c => memo (getTyio k) (putTyio P k) c)
            (nodeStepIOS env (guardMemoS P) (rcS P) (whnfS P O env n) (inferIONS P O env n)
              (inferIOS P O env n)) e fr := by
        funext e fr; rw [inferIONS]
      rw [hdef]
      refine inferIONodeS_sound m hin (ihV d) fun e fr he => ?_
      refine ioMemo_spec m (nodeKey_good he).1 fun d hk => ?_
      exact nodeStepIOS_sound m rcS_fn (guardMemoS_gm m) hwh ihN ihV hk

/-- **Cheap inference is sound**, with its memo. -/
theorem inferIOS_sound (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    (hO : ∀ d, O.Sound m d (St.Inv env m.M)) (n d : Nat) :
    IoFnS m d (St.Inv env m.M) (inferIOS P O env n) :=
  (inferIONS_sound m hin hO n).1 d

/-- The memo rule of the full type table at a key. -/
theorem tyMemo_spec (m : EnvModel V env) {k : Val} {c : M St (TVal × Pend)} {d : Nat}
    (hk : k.GoodAt env d)
    (hc : ∀ d, k.GoodAt env d → Triple (St.Inv env m.M) c fun T =>
      TClaim m.M d k.rb T.1 ∧ T.1.GoodAt env d ∧ PendInv m d k.rb T.1 T.2) :
    Triple (St.Inv env m.M) (memoF (getTyf k) (putTyf P k) c) fun T =>
      TClaim m.M d k.rb T.1 ∧ T.1.GoodAt env d ∧ PendInv m d k.rb T.1 T.2 :=
  memoF_spec (Row := TyRowS env m.M k) (Pd := fun d => k.GoodAt env d)
    (Q := fun d T => TClaim m.M d k.rb T.1 ∧ T.1.GoodAt env d ∧ PendInv m d k.rb T.1 T.2)
    (getTyf_spec k)
    (fun _ hr => putTyf_spec hr)
    (fun _ hr d hd => let h := (tyRow_iff hk).mp hr d hd; ⟨h.1, h.2.1, pendRow_iff.mpr h.2.2⟩)
    (fun _ hr => (tyRow_iff hk).mpr fun d hd =>
      let h := hr d hd; ⟨h.1, h.2.1, pendRow_iff.mp h.2.2⟩) hc hk

/-- **Inference on values (with origins), the node walk and checking are sound**, with the
type memo. -/
theorem inferNPCheckS_sound (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    (hO : ∀ d, O.Sound m d (St.Inv env m.M)) : ∀ n : Nat,
    (∀ d, InfPFnS m d (St.Inv env m.M) (inferPS P O env n)) ∧
      (∀ d, InfNFnS m d (St.Inv env m.M) (inferNS P O env n)) ∧
      (∀ d, ChkFnS m d (St.Inv env m.M) (checkS P O env n)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun d v _ => ?_, fun d e fr _ => ?_, fun d a Ta A _ _ _ _ => ?_⟩
    · rw [inferPS]; exact Triple.fail
    · rw [inferNS]; exact Triple.fail
    · rw [checkS]; exact Triple.fail
  | succ n ih =>
    obtain ⟨ihP, ihN, ihC⟩ := ih
    have ihE : ∀ d, InfEFnS m d (St.Inv env m.M) fun e fr _ => dropN (inferNS P O env n) e fr :=
      fun d => (ihN d).toE
    have hwh : ∀ d, RedFnS m d (St.Inv env m.M) (whnfS P O env n) :=
      fun d => (machineS_sound m hin hO n d).2.2
    refine ⟨fun d v hv => ?_, fun d => ?_, fun d a Ta A ha hA hT hG => ?_⟩
    · have rest : Triple (St.Inv env m.M) (memoF (getTyf v) (putTyf P v)
          (getOrg >>= fun org =>
            match orgNode org v with
            | some (e, fr) => inferNS P O env n e fr
            | none =>
              inferStepS env (guardMemoS P) (rcS P) (rhS P) (whnfS P O env n) (inferPS P O env n)
                (fun e fr _ => dropN (inferNS P O env n) e fr) (checkS P O env n)
                (inferIOS P O env n) v)) fun T =>
          TClaim m.M d v.rb T.1 ∧ T.1.GoodAt env d ∧ PendInv m d v.rb T.1 T.2 := by
        refine tyMemo_spec m hv fun d hv => ?_
        refine Triple.bind getOrg_spec fun org horg => ?_
        split
        · rename_i e fr ht
          obtain ⟨hev, hrb⟩ := orgNode_spec (horg d) hv ht
          rw [hrb]
          exact ihN d e fr hev
        · exact inferStepS_sound m hin rcS_fn rhS_fn (guardMemoS_gm m) hwh ihP ihE ihC
            (fun d => inferIOS_sound m hin hO n d) hv
      cases v with
      | thunk e inst slots =>
        rw [inferPS]
        have hrb : (Val.thunk e inst slots).rb = (Frame.mk inst slots).rb e := by
          rw [Val.rb]; rfl
        rw [hrb]
        exact ihN d e ⟨inst, slots⟩ (EvOk.of_thunk hv)
      | lam ty b inst slots =>
        rw [inferPS]
        rw [show (Val.lam ty b inst slots).rb = _ from nodeVal_rb (.lam ty b) ⟨inst, slots⟩]
        exact ihN d _ ⟨inst, slots⟩ ((nodeVal_good (e := .lam ty b) (fr := ⟨inst, slots⟩)).mp hv)
      | pi ty b inst slots =>
        rw [inferPS]
        rw [show (Val.pi ty b inst slots).rb = _ from nodeVal_rb (.forallE ty b) ⟨inst, slots⟩]
        exact ihN d _ ⟨inst, slots⟩
          ((nodeVal_good (e := .forallE ty b) (fr := ⟨inst, slots⟩)).mp hv)
      | _ =>
        rw [inferPS] <;>
          first | exact rest | (intros; contradiction)
    · have hdef : inferNS P O env (n + 1) = fun e fr =>
          inferNodeS env (inferPS P O env n) (fun k c => memoF (getTyf k) (putTyf P k) c)
            (nodeStepS env (guardMemoS P) (rcS P) (whnfS P O env n) (inferNS P O env n) (checkS P O env n)
              (inferIOS P O env n)) e fr := by
        funext e fr; rw [inferNS]
      rw [hdef]
      refine inferNodeS_sound m hin (ihP d) fun e fr he => ?_
      refine tyMemo_spec m (nodeKey_good he).1 fun d hk => ?_
      exact nodeStepS_sound m rcS_fn (guardMemoS_gm m) hwh ihN ihC (fun d => inferIOS_sound m hin hO n d) hk
    · cases Ta with
      | val ta =>
        rw [checkS]
        exact ((hO d).conv hG hA).mono fun r hr h φ => ChkSem.of_infer (hT φ) (hr h φ)
      | lamTy ty b inst slots =>
        rw [checkS]
        have hG' : (Val.lam ty b inst slots).GoodAt env d := hG
        refine Triple.bind (hwh d A hA) fun W ⟨hred, hW⟩ => ?_
        refine Triple.mono (memo_spec (Row := ChkRowS env m.M (.lam ty b inst slots) W)
          (Pd := fun d => (Val.lam ty b inst slots).GoodAt env d ∧ W.GoodAt env d)
          (Q := fun d r => r = true → ChkPAt m.M d (Val.lam ty b inst slots).rb W.rb)
          (getChk_spec _ W) (fun r hr => putChk_spec hr)
          (fun r hr d hd ht => (hr ht).2.2 d hd.1.below hd.2.below)
          (fun r hr ht => ⟨hG'.toGood, hW.toGood, fun d hb hbA =>
            hr d ⟨⟨hG'.toGood, hb⟩, ⟨hW.toGood, hbA⟩⟩ ht⟩)
          (fun d hd => checkLamS_clos m rcS_fn (fun d a b ha hb => (hO d).conv ha hb) hwh ihE ihC
            hd.2 hd.1) ⟨hG', hW⟩) fun r hr h φ =>
              ChkPSem.transport (hT φ) (ChkPSem.red (hred φ) (hr h φ))

/-- **Inference (with origins) and checking are sound**, with the type memo. -/
theorem inferPCheckS_sound (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    (hO : ∀ d, O.Sound m d (St.Inv env m.M)) (n : Nat) :
    (∀ d, InfPFnS m d (St.Inv env m.M) (inferPS P O env n)) ∧
      (∀ d, ChkFnS m d (St.Inv env m.M) (checkS P O env n)) :=
  ⟨(inferNPCheckS_sound m hin hO n).1, (inferNPCheckS_sound m hin hO n).2.2⟩

/-- **Inference and checking are sound**, with the type memo. -/
theorem inferCheckS_sound (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    (hO : ∀ d, O.Sound m d (St.Inv env m.M)) (n : Nat) :
    (∀ d, InfFnS m d (St.Inv env m.M) (inferS P O env n)) ∧
      (∀ d, ChkFnS m d (St.Inv env m.M) (checkS P O env n)) :=
  ⟨fun d => ((inferPCheckS_sound m hin hO n).1 d).drop, (inferPCheckS_sound m hin hO n).2⟩

end NM

#print axioms NM.inferCheckS_sound
#print axioms NM.inferNPCheckS_sound
#print axioms NM.inferIOS_sound
#print axioms NM.inferIONS_sound
