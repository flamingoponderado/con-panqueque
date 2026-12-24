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

/-- **The origin hook of the machine** (`rc`; PROOF-ARCH §20.1, §21.1): the origins of the
evaluation of a node under a frame are appended to the origin table. -/
def rcS (P : Policy) : Expr → Frame → M St Unit := fun e fr => putOrgs P (orgsOf e fr)

/-- The hook at `evalHeadArgs` (`force_app`). -/
def rhS (P : Policy) : Expr → Frame → M St Unit := fun e fr => putOrgs P (orgsHA e fr)

theorem rcS_fn {P : Policy} {env : Env} {M : Name → List Nat → V} :
    RecFnS env (St.Inv env M) (rcS P) := fun _ _ _ h => putOrgs_spec (orgsOf_good h)

theorem rhS_fn {P : Policy} {env : Env} {M : Name → List Nat → V} :
    RecFnS env (St.Inv env M) (rhS P) := fun _ _ _ h => putOrgs_spec (orgsHA_good _ _ h)

/-- A type without origin. -/
def noOg {σ : Type} (c : M σ TVal) : M σ (TVal × Pend) := c >>= fun T => pure (T, none)

theorem noOg_spec {σ : Type} {env : Env} {m : EnvModel V env} {I : σ → Prop} {c : M σ TVal}
    {d : Nat} {e : Expr} (h : Triple I c fun T => TClaim m.M d e T ∧ T.GoodAt env d) :
    Triple I (noOg c) fun p =>
      TClaim m.M d e p.1 ∧ p.1.GoodAt env d ∧ PendInv m d e p.1 p.2 :=
  Triple.bind h fun T hT => Triple.pure ⟨hT.1, hT.2, by cases T <;> trivial⟩

/-- **One step of inference**, by the shape of the value.  The result carries the origin of a
λ-type (PROOF-ARCH §20.2): the walk of a spine starts from the head's type WITH its origin
(`infp`) and returns the origin it ends with; every other shape has none. -/
def inferStepS {σ : Type} (env : Env) (rc rh : Expr → Frame → M σ Unit) (wh : Val → M σ Val)
    (infp : Val → M σ (TVal × Pend))
    (chk : Val → TVal → Val → M σ Bool) (infv : Val → M σ Val) : Val → M σ (TVal × Pend)
  | .dummy => M.fail
  | .sort u => pure (.val (.sort (.succ u)), none)
  | .lit l => noOg (M.lift ((litType env l).map .val))
  | .const c us => noOg (M.lift ((constType env c us).map .val))
  | .var _ ty => pure (.val ty, none)
  | .pi ty b inst slots => noOg (inferPiS rc wh (dropOg infp) ty b inst slots)
  | .lam ty b inst slots => noOg (inferLamS rc wh (dropOg infp) ty b inst slots)
  | .app h args => infp h >>= fun Th => walkS rc wh (dropOg infp) chk Th args
  | .proj s i subj =>
    noOg (inferProjS env wh (dropOg infp) (projGuardS env wh (guardRowsS env wh infv)) s i subj)
  | .thunk (.letE ty v b) inst slots => noOg (inferLetS rc wh (dropOg infp) chk ty v b inst slots)
  | .thunk e inst slots =>
    match evalHeadArgs e ⟨inst, slots⟩ with
    | some (h, args) =>
      rh e ⟨inst, slots⟩ >>= fun _ => infp h >>= fun Th => walkS rc wh (dropOg infp) chk Th args
    | none => M.fail

theorem inferStepS_sound {σ : Type} {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    {I : σ → Prop} {rc rh : Expr → Frame → M σ Unit} {wh : Val → M σ Val}
    {infp : Val → M σ (TVal × Pend)}
    {chk : Val → TVal → Val → M σ Bool} {infv : Val → M σ Val} (hrc : RecFnS env I rc)
    (hrh : RecFnS env I rh)
    (hwh : ∀ d, RedFnS m d I wh) (hinfp : ∀ d, InfPFnS m d I infp)
    (hchk : ∀ d, ChkFnS m d I chk)
    (hinfv : ∀ d, IoFnS m d I infv) {d : Nat} {v : Val} (hv : v.GoodAt env d) :
    Triple I (inferStepS env rc rh wh infp chk infv v) fun T =>
      TClaim m.M d v.rb T.1 ∧ T.1.GoodAt env d ∧ PendInv m d v.rb T.1 T.2 := by
  have hinf : ∀ d, InfFnS m d I (dropOg infp) := fun d => (hinfp d).drop
  have spine : ∀ (hd : Val) (args : List Val), v.rb = Expr.mkAppN hd.rb (rbs args) →
      hd.GoodAt env d → Goods env d args →
      Triple I (infp hd >>= fun Th => walkS rc wh (dropOg infp) chk Th args) fun T =>
        TClaim m.M d v.rb T.1 ∧ T.1.GoodAt env d ∧ PendInv m d v.rb T.1 T.2 := by
    intro hd args hrb hhd hargs
    refine Triple.bind (hinfp d hd hhd) fun Th ⟨h1, h2, h3⟩ => ?_
    rw [hrb]
    exact walkS_sound m hrc (hwh d) hinf (hchk d) args Th hd.rb h1 h2 h3 hargs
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
  · exact noOg_spec (inferPiS_sound m hrc hwh hinf hv)
  · exact noOg_spec (inferLamS_sound m hrc hwh hinf hv)
  · rename_i hd args
    obtain ⟨h1, h2⟩ := app_good_inv hv
    exact spine hd args (by rw [Val.rb]) h1 h2
  · exact noOg_spec (inferProjS_sound m (hwh d) (hinf d)
      (fun entry us => projGuardS_sound m hwh (guardRowsS_fn m hwh hinfv)) hv)
  · exact noOg_spec (inferLetS_sound m hrc (hwh d) (hinf d) (hchk d) hv)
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
    {cv : Val → Val → M σ Bool} {wh : Val → M σ Val} {inf : Val → M σ TVal}
    {rec : Val → TVal → Val → M σ Bool} (hrc : RecFnS env I rc)
    (hcv : ∀ d, ConvFnS m d I cv) (hwh : ∀ d, RedFnS m d I wh) (hinf : ∀ d, InfFnS m d I inf)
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
      refine Triple.bind (hcv _ dom dom' hdG hdG') fun r hr => ?_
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
          refine Triple.bind (hinf _ body hbG) fun Tb ⟨hTb1, hTb2⟩ => ?_
          refine Triple.mono (hrec _ body Tb cod hbG hcdG hTb1 hTb2) fun r' hr' h => ?_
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

section Machine
variable (P : Policy) (O : OracleS St) (env : Env)

/-- **`infer_val`**, the cheap grade, with the memo `tyio`. -/
def inferIOS : Nat → Val → M St Val
  | 0, _ => M.fail
  | n + 1, v =>
    memo (getTyio v) (putTyio P v)
      (inferIOStepS env (whnfCoreS P O env n true) (whnfS P O env n) (inferIOS n) v)

mutual
/-- **`infer_val_full` with the origin of a λ-type**, with the memo `tyf` (the entry holds the
type value and the origin; PROOF-ARCH §20.2). -/
def inferPS : Nat → Val → M St (TVal × Pend)
  | 0, _ => M.fail
  | n + 1, v =>
    memo (getTyf v) (putTyf P v)
      (getOrg >>= fun org =>
        match orgThunk org v with
        | some t => inferPS n t
        | none =>
          inferStepS env (rcS P) (rhS P) (whnfS P O env n) (inferPS n)
            (checkS n) (inferIOS P O env n) v)
/-- **`check_arg`**: conversion, or the λ-against-`∀` check. -/
def checkS : Nat → Val → TVal → Val → M St Bool
  | 0, _, _, _ => M.fail
  | _ + 1, _, .val ta, A => O.conv ta A
  | n + 1, _, .lamTy ty b inst slots, A =>
    whnfS P O env n A >>= fun W =>
      memo (getChk (.lam ty b inst slots) W) (putChk P (.lam ty b inst slots) W)
        (checkLamS (rcS P) O.conv (whnfS P O env n) (dropOg (inferPS n)) (checkS n)
          (.lam ty b inst slots) ty b inst slots W)
end

/-- **`infer_val_full`**: the type value of `inferPS`. -/
def inferS (n : Nat) : Val → M St TVal := dropOg (inferPS P O env n)

end Machine

variable {P : Policy} {O : OracleS St} {env : Env}

/-- **Cheap inference is sound**, with its memo. -/
theorem inferIOS_sound (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    (hO : ∀ d, O.Sound m d (St.Inv env m.M)) :
    ∀ n d : Nat, IoFnS m d (St.Inv env m.M) (inferIOS P O env n)
  | 0, _ => fun _ _ => by rw [inferIOS]; exact Triple.fail
  | n + 1, d => fun v hv => by
    rw [inferIOS]
    refine memo_spec (Row := IoRowS env m.M v) (Pd := fun d => v.GoodAt env d)
      (Q := fun d t => InferIOAt m.M d v.rb t.rb ∧ t.GoodAt env d) (getTyio_spec v)
      (fun r hr => putTyio_spec hr) (fun r hr => (ioRow_iff hv).mp hr)
      (fun r hr => (ioRow_iff hv).mpr hr) (fun d hv => ?_) hv
    exact inferIOStepS_sound m hin (fun d => (machineS_sound m hin hO n d).2.1 true)
      (fun d => (machineS_sound m hin hO n d).2.2) (fun d => inferIOS_sound m hin hO n d) hv

/-- **Inference (with origins) and checking are sound**, with the type memo. -/
theorem inferPCheckS_sound (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    (hO : ∀ d, O.Sound m d (St.Inv env m.M)) : ∀ n : Nat,
    (∀ d, InfPFnS m d (St.Inv env m.M) (inferPS P O env n)) ∧
      (∀ d, ChkFnS m d (St.Inv env m.M) (checkS P O env n)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun d v _ => ?_, fun d a Ta A _ _ _ _ => ?_⟩
    · rw [inferPS]; exact Triple.fail
    · rw [checkS]; exact Triple.fail
  | succ n ih =>
    obtain ⟨ihP, ihC⟩ := ih
    have ihI : ∀ d, InfFnS m d (St.Inv env m.M) (dropOg (inferPS P O env n)) :=
      fun d => (ihP d).drop
    have hwh : ∀ d, RedFnS m d (St.Inv env m.M) (whnfS P O env n) :=
      fun d => (machineS_sound m hin hO n d).2.2
    refine ⟨fun d v hv => ?_, fun d a Ta A ha hA hT hG => ?_⟩
    · rw [inferPS]
      refine memo_spec (Row := TyRowS env m.M v) (Pd := fun d => v.GoodAt env d)
        (Q := fun d T => TClaim m.M d v.rb T.1 ∧ T.1.GoodAt env d ∧ PendInv m d v.rb T.1 T.2)
        (getTyf_spec v)
        (fun r hr => putTyf_spec hr)
        (fun r hr d hd => let h := (tyRow_iff hv).mp hr d hd; ⟨h.1, h.2.1, pendRow_iff.mpr h.2.2⟩)
        (fun r hr => (tyRow_iff hv).mpr fun d hd =>
          let h := hr d hd; ⟨h.1, h.2.1, pendRow_iff.mp h.2.2⟩) (fun d hv => ?_) hv
      refine Triple.bind getOrg_spec fun org horg => ?_
      split
      · rename_i t ht
        obtain ⟨htG, hrb⟩ := orgThunk_spec (horg d) hv ht
        rw [hrb]
        exact ihP d t htG
      · exact inferStepS_sound m hin rcS_fn rhS_fn hwh ihP ihC
          (fun d => inferIOS_sound m hin hO n d) hv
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
          (fun d hd => checkLamS_clos m rcS_fn (fun d a b ha hb => (hO d).conv ha hb) hwh ihI ihC
            hd.2 hd.1) ⟨hG', hW⟩) fun r hr h φ =>
              ChkPSem.transport (hT φ) (ChkPSem.red (hred φ) (hr h φ))

/-- **Inference and checking are sound**, with the type memo. -/
theorem inferCheckS_sound (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    (hO : ∀ d, O.Sound m d (St.Inv env m.M)) (n : Nat) :
    (∀ d, InfFnS m d (St.Inv env m.M) (inferS P O env n)) ∧
      (∀ d, ChkFnS m d (St.Inv env m.M) (checkS P O env n)) :=
  ⟨fun d => ((inferPCheckS_sound m hin hO n).1 d).drop, (inferPCheckS_sound m hin hO n).2⟩

end NM

#print axioms NM.inferCheckS_sound
#print axioms NM.inferIOS_sound
