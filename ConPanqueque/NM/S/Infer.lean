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

/-- **One step of inference**, by the shape of the value. -/
def inferStepS {σ : Type} (env : Env) (rc : Expr → Frame → M σ Unit) (wh : Val → M σ Val)
    (inf : Val → M σ TVal)
    (chk : Val → TVal → Val → M σ Bool) (infv : Val → M σ Val) : Val → M σ TVal
  | .dummy => M.fail
  | .sort u => pure (.val (.sort (.succ u)))
  | .lit l => M.lift ((litType env l).map .val)
  | .const c us => M.lift ((constType env c us).map .val)
  | .var _ ty => pure (.val ty)
  | .pi ty b inst slots => inferPiS wh inf ty b inst slots
  | .lam ty b inst slots => inferLamS rc wh inf ty b inst slots
  | .app h args => inf h >>= fun Th => walkS rc wh inf chk Th args
  | .proj s i subj =>
    inferProjS env wh inf (projGuardS env wh (guardRowsS env wh infv)) s i subj
  | .thunk (.letE ty v b) inst slots => inferLetS wh inf chk ty v b inst slots
  | .thunk e inst slots =>
    match evalHeadArgs e ⟨inst, slots⟩ with
    | some (h, args) => inf h >>= fun Th => walkS rc wh inf chk Th args
    | none => M.fail

theorem inferStepS_sound {σ : Type} {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    {I : σ → Prop} {rc : Expr → Frame → M σ Unit} {wh : Val → M σ Val} {inf : Val → M σ TVal}
    {chk : Val → TVal → Val → M σ Bool} {infv : Val → M σ Val} (hrc : RecFnS env I rc)
    (hwh : ∀ d, RedFnS m d I wh) (hinf : ∀ d, InfFnS m d I inf) (hchk : ∀ d, ChkFnS m d I chk)
    (hinfv : ∀ d, IoFnS m d I infv) {d : Nat} {v : Val} (hv : v.GoodAt env d) :
    Triple I (inferStepS env rc wh inf chk infv v) fun T =>
      TClaim m.M d v.rb T ∧ T.GoodAt env d := by
  have spine : ∀ (hd : Val) (args : List Val), v.rb = Expr.mkAppN hd.rb (rbs args) →
      hd.GoodAt env d → Goods env d args →
      Triple I (inf hd >>= fun Th => walkS rc wh inf chk Th args) fun T =>
        TClaim m.M d v.rb T ∧ T.GoodAt env d := by
    intro hd args hrb hhd hargs
    refine Triple.bind (hinf d hd hhd) fun Th ⟨h1, h2⟩ => ?_
    rw [hrb]
    exact walkS_sound m hrc (hwh d) hinf (hchk d) args Th hd.rb h1 h2 hargs
  unfold inferStepS
  split
  · exact Triple.fail
  · exact Triple.pure ⟨fun φ => Infer.sort_sound, ⟨⟨trivial, rfl, trivial⟩, trivial⟩⟩
  · refine Triple.lift fun T h => ?_
    rw [Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    exact litType_sound m hin ht
  · refine Triple.lift fun T h => ?_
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
    refine Triple.pure ⟨fun φ => ?_, ⟨⟨hwf.1, hwf.2, hres⟩, hbl.2.mono (Nat.le_of_lt hbl.1) _⟩⟩
    rw [Val.rb]
    exact Infer.fvar_sound hbl.1
  · exact inferPiS_sound m hwh hinf hv
  · exact inferLamS_sound m hrc hwh hinf hv
  · rename_i hd args
    obtain ⟨h1, h2⟩ := app_good_inv hv
    exact spine hd args (by rw [Val.rb]) h1 h2
  · exact inferProjS_sound m (hwh d) (hinf d)
      (fun entry us => projGuardS_sound m hwh (guardRowsS_fn m hwh hinfv)) hv
  · exact inferLetS_sound m (hwh d) (hinf d) (hchk d) hv
  · rename_i e inst slots _
    split
    · rename_i hd args hs
      obtain ⟨h1, h2, h3⟩ := Val.spine?_good (v := .thunk e inst slots) hv hs
      exact spine hd args h1 h2 h3
    · exact Triple.fail

/-- **The λ-against-`∀` check of a closure, for the verdict memo**: `checkLamS` with the
closure itself as the subject (the fresh variable is at the closure's and the type's own
level, whoever the subject is); the claim is about the closure, its grading a premise. -/
theorem checkLamS_clos {σ : Type} {env : Env} (m : EnvModel V env) {I : σ → Prop}
    {cv : Val → Val → M σ Bool} {wh : Val → M σ Val} {inf : Val → M σ TVal}
    {rec : Val → TVal → Val → M σ Bool}
    (hcv : ∀ d, ConvFnS m d I cv) (hwh : ∀ d, RedFnS m d I wh) (hinf : ∀ d, InfFnS m d I inf)
    (hrec : ∀ d, ChkFnS m d I rec) {d : Nat} {A : Val} {ty b : Expr} {inst : Inst}
    {slots : List Val} (hA : A.GoodAt env d) (hG : (Val.lam ty b inst slots).GoodAt env d) :
    Triple I (checkLamS cv wh inf rec (.lam ty b inst slots) ty b inst slots A) fun r =>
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
      refine Triple.bind (hcv _ dom dom' hdG hdG') fun r hr => ?_
      split
      · have hconv' := hr rfl
        split
        · rename_i body cod hbody hcod
          obtain ⟨hb1, hbG⟩ := (hc.mono (Nat.le_succ _)).body (fresh_good hdG) hbody
          obtain ⟨hcd1, hcdG⟩ := (hc'.mono (Nat.le_succ _)).body (fresh_good hdG) hcod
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
theorem tyRow_iff {env : Env} {M : Name → List Nat → V} {v : Val} {T : TVal} {d₀ : Nat}
    (hv : v.GoodAt env d₀) :
    TyRowS env M v T ↔ ∀ d, v.GoodAt env d → TClaim M d v.rb T ∧ T.GoodAt env d :=
  ⟨fun h d hd => h.2 d hd.below, fun h => ⟨hv.toGood, fun d hb => h d ⟨hv.toGood, hb⟩⟩⟩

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
/-- **`infer_val_full`**, with the memo `tyf`. -/
def inferS : Nat → Val → M St TVal
  | 0, _ => M.fail
  | n + 1, v =>
    memo (getTyf v) (putTyf P v)
      (getOrg >>= fun org =>
        match orgThunk org v with
        | some t => inferS n t
        | none =>
          inferStepS env (fun e fr => putOrgs P (orgsOf e fr)) (whnfS P O env n) (inferS n)
            (checkS n) (inferIOS P O env n) v)
/-- **`check_arg`**: conversion, or the λ-against-`∀` check. -/
def checkS : Nat → Val → TVal → Val → M St Bool
  | 0, _, _, _ => M.fail
  | _ + 1, _, .val ta, A => O.conv ta A
  | n + 1, a, .lamTy ty b inst slots, A =>
    whnfS P O env n A >>= fun W =>
      memo (getChk (.lam ty b inst slots) W) (putChk P (.lam ty b inst slots) W)
        (checkLamS O.conv (whnfS P O env n) (inferS n) (checkS n) (.lam ty b inst slots) ty b
          inst slots W)
end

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

/-- **Inference and checking are sound**, with the type memo. -/
theorem inferCheckS_sound (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    (hO : ∀ d, O.Sound m d (St.Inv env m.M)) : ∀ n : Nat,
    (∀ d, InfFnS m d (St.Inv env m.M) (inferS P O env n)) ∧
      (∀ d, ChkFnS m d (St.Inv env m.M) (checkS P O env n)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun d v _ => ?_, fun d a Ta A _ _ _ _ => ?_⟩
    · rw [inferS]; exact Triple.fail
    · rw [checkS]; exact Triple.fail
  | succ n ih =>
    obtain ⟨ihI, ihC⟩ := ih
    have hwh : ∀ d, RedFnS m d (St.Inv env m.M) (whnfS P O env n) :=
      fun d => (machineS_sound m hin hO n d).2.2
    refine ⟨fun d v hv => ?_, fun d a Ta A ha hA hT hG => ?_⟩
    · rw [inferS]
      refine memo_spec (Row := TyRowS env m.M v) (Pd := fun d => v.GoodAt env d)
        (Q := fun d T => TClaim m.M d v.rb T ∧ T.GoodAt env d) (getTyf_spec v)
        (fun r hr => putTyf_spec hr) (fun r hr => (tyRow_iff hv).mp hr)
        (fun r hr => (tyRow_iff hv).mpr hr) (fun d hv => ?_) hv
      refine Triple.bind getOrg_spec fun org horg => ?_
      split
      · rename_i t ht
        obtain ⟨htG, hrb⟩ := orgThunk_spec (horg d) hv ht
        rw [hrb]
        exact ihI d t htG
      · exact inferStepS_sound m hin (fun _ _ _ h => putOrgs_spec (orgsOf_good h)) hwh ihI ihC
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
          (fun d hd => checkLamS_clos m (fun d a b ha hb => (hO d).conv ha hb) hwh ihI ihC
            hd.2 hd.1) ⟨hG', hW⟩) fun r hr h φ =>
              ChkPSem.transport (hT φ) (ChkPSem.red (hred φ) (hr h φ))

end NM

#print axioms NM.inferCheckS_sound
#print axioms NM.inferIOS_sound
