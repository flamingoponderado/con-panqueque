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
* `inferCheckS_sound`, `inferIOS_sound`: sound at every fuel and depth, for every policy,
  relative to a stateful oracle sound at every depth.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V]

/-- **One step of inference**, by the shape of the value. -/
def inferStepS {σ : Type} (env : Env) (wh : Val → M σ Val) (inf : Val → M σ TVal)
    (chk : Val → TVal → Val → M σ Bool) (infv : Val → M σ Val) : Val → M σ TVal
  | .dummy => M.fail
  | .sort u => pure (.val (.sort (.succ u)))
  | .lit l => M.lift ((litType env l).map .val)
  | .const c us => M.lift ((constType env c us).map .val)
  | .var _ ty => pure (.val ty)
  | .pi ty b inst slots => inferPiS wh inf ty b inst slots
  | .lam ty b inst slots => inferLamS wh inf ty b inst slots
  | .app h args => inf h >>= fun Th => walkS wh inf chk Th args
  | .proj s i subj =>
    inferProjS env wh inf (projGuardS env wh (guardRowsS env wh infv)) s i subj
  | .thunk (.letE ty v b) inst slots => inferLetS wh inf chk ty v b inst slots
  | .thunk e inst slots =>
    match evalHeadArgs e ⟨inst, slots⟩ with
    | some (h, args) => inf h >>= fun Th => walkS wh inf chk Th args
    | none => M.fail

theorem inferStepS_sound {σ : Type} {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    {I : σ → Prop} {wh : Val → M σ Val} {inf : Val → M σ TVal}
    {chk : Val → TVal → Val → M σ Bool} {infv : Val → M σ Val}
    (hwh : ∀ d, RedFnS m d I wh) (hinf : ∀ d, InfFnS m d I inf) (hchk : ∀ d, ChkFnS m d I chk)
    (hinfv : ∀ d, IoFnS m d I infv) {d : Nat} {v : Val} (hv : v.GoodAt env d) :
    Triple I (inferStepS env wh inf chk infv v) fun T =>
      TClaim m.M d v.rb T ∧ T.GoodAt env d := by
  have spine : ∀ (hd : Val) (args : List Val), v.rb = Expr.mkAppN hd.rb (rbs args) →
      hd.GoodAt env d → Goods env d args →
      Triple I (inf hd >>= fun Th => walkS wh inf chk Th args) fun T =>
        TClaim m.M d v.rb T ∧ T.GoodAt env d := by
    intro hd args hrb hhd hargs
    refine Triple.bind (hinf d hd hhd) fun Th ⟨h1, h2⟩ => ?_
    rw [hrb]
    exact walkS_sound m (hwh d) (hinf d) (hchk d) args Th hd.rb h1 h2 hargs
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
  · exact inferLamS_sound m hwh hinf hv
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

/-- The row of the full type table is the inference claim at every depth. -/
theorem tyRow_iff {env : Env} {M : Name → List Nat → V} {v : Val} {T : TVal} {d₀ : Nat}
    (hv : v.GoodAt env d₀) :
    TyRowS env M v T ↔ ∀ d, v.GoodAt env d → TClaim M d v.rb T ∧ T.GoodAt env d :=
  ⟨fun h d hd => h.2 d hd.below, fun h => ⟨hv.toGood, fun d hb => h d ⟨hv.toGood, hb⟩⟩⟩

theorem ioRow_iff {env : Env} {M : Name → List Nat → V} {v t : Val} {d₀ : Nat}
    (hv : v.GoodAt env d₀) :
    IoRowS env M v t ↔ ∀ d, v.GoodAt env d → InferIOAt M d v.rb t.rb ∧ t.GoodAt env d :=
  ⟨fun h d hd => h.2 d hd.below, fun h => ⟨hv.toGood, fun d hb => h d ⟨hv.toGood, hb⟩⟩⟩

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
      (inferStepS env (whnfS P O env n) (inferS n) (checkS n) (inferIOS P O env n) v)
/-- **`check_arg`**: conversion, or the λ-against-`∀` check. -/
def checkS : Nat → Val → TVal → Val → M St Bool
  | 0, _, _, _ => M.fail
  | _ + 1, _, .val ta, A => O.conv ta A
  | n + 1, a, .lamTy ty b inst slots, A =>
    checkLamS O.conv (whnfS P O env n) (inferS n) (checkS n) a ty b inst slots A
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
      exact inferStepS_sound m hin hwh ihI ihC (fun d => inferIOS_sound m hin hO n d) hv
    · cases Ta with
      | val ta =>
        rw [checkS]
        exact ((hO d).conv hG hA).mono fun r hr h φ => ChkSem.of_infer (hT φ) (hr h φ)
      | lamTy ty b inst slots =>
        rw [checkS]
        exact checkLamS_sound m (fun d a b ha hb => (hO d).conv ha hb) hwh ihI ihC ha hA hT hG

end NM

#print axioms NM.inferCheckS_sound
#print axioms NM.inferIOS_sound
