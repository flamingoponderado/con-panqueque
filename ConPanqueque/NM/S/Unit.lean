import ConPanqueque.NM.S.InferRules

/-!
# NM/S/Unit: unit-like types, stateful

`propTypeM`, `unitFieldsM`, `unitLikeM` of `NM/Unit.lean` with their function arguments
stateful.  `unitShapeM` and the model lemmas are the pure ones.  `andThen r k` and `orElse r k`
become "run `r`, then `k` only after `true`" (resp. `false`).
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V] {σ : Type} {d : Nat}

/-! ## A proposition -/

/-- `is_prop_type` (`propTypeM`), stateful. -/
def propTypeS (wh : Val → M σ Val) (inf : Val → M σ TVal) (T : Val) : M σ Bool :=
  inf T >>= fun S =>
    match S with
    | .val s =>
      wh s >>= fun w =>
        match w with
        | .sort u => pure u.isAlwaysZero
        | _ => pure false
    | .lamTy .. => pure false

theorem propTypeS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop} {wh : Val → M σ Val}
    {inf : Val → M σ TVal} (hwh : ∀ d, RedFnS m d I wh) (hinf : ∀ d, InfFnS m d I inf) :
    UlFnS m I (propTypeS wh inf) := by
  intro d T hT
  unfold propTypeS
  refine Triple.bind (hinf d T hT) fun S ⟨hrow, hsG⟩ => ?_
  split
  · rename_i s _
    refine Triple.bind (hwh d s hsG) fun w ⟨hred, _⟩ => ?_
    split
    · exact Triple.pure fun h φ =>
        UnitLike.of_prop (hrow φ) (hred φ) (Level.isAlwaysZero_iff.mp h φ)
    · exact Triple.pure fun h => nomatch h
  · exact Triple.pure fun h => nomatch h

/-! ## The fields of an η family's constructor -/

/-- The field loop (`unitFieldsM`), stateful. -/
def unitFieldsS (ul : Val → M σ Bool) : Nat → Val → M σ Bool
  | 0, _ => pure true
  | n + 1, .pi ty b inst slots =>
    match eval ty ⟨inst, slots⟩ with
    | some dom =>
      ul dom >>= fun r =>
        match r with
        | true =>
          match eval b (trimFor b ⟨inst, fresh (vds slots) dom :: slots⟩) with
          | some cod => unitFieldsS ul n cod
          | none => M.fail
        | false => pure false
    | none => M.fail
  | _ + 1, _ => pure false

theorem unitFieldsS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop} {ul : Val → M σ Bool}
    (hul : UlFnS m I ul) : ∀ (n d : Nat) (tele : Val), tele.GoodAt env d →
    Triple I (unitFieldsS ul n tele) fun r => r = true → ∀ φ, UnitFieldsSem m.M φ d tele.rb n
  | 0, _, _, _ => by
    rw [unitFieldsS]
    exact Triple.pure fun _ _ => UnitFields.nil_sound
  | n + 1, d, tele, ht => by
    cases tele with
    | pi ty b inst slots =>
      rw [unitFieldsS]
      split
      · rename_i dom hdom
        have hpl : (Val.pi ty b inst slots).GoodAt env (vds slots) := by
          have := ht.at_vd; rwa [Val.vd] at this
        have hc := Clo.of_pi hpl
        obtain ⟨-, hdG⟩ := hc.dom hdom
        refine Triple.bind (hul _ dom hdG) fun r hr => ?_
        split
        · have h1 := hr rfl
          split
          · rename_i cod hcod
            obtain ⟨hrb, -, hcrb, hcG⟩ := pi_open hpl hdom hcod
            refine Triple.mono (unitFieldsS_sound m hul n _ cod hcG) fun r' hr' h φ => ?_
            have ih := hr' h φ
            rw [hcrb] at ih
            refine UnitFields.mono (l := vds slots) ?_ (hpl.below.wscoped _)
            rw [hrb]
            exact UnitFields.cons_sound (h1 φ) ih
          · exact Triple.fail
        · exact Triple.pure fun h => nomatch h
      · exact Triple.fail
    | _ =>
      rw [unitFieldsS]
      · exact Triple.pure fun h => nomatch h
      · exact fun _ _ _ _ h => nomatch h

/-! ## `unit_like` -/

/-- The claim of a memo of `unit_like` around the fields of a head normal form. -/
def UmFnS {env : Env} (m : EnvModel V env) (I : σ → Prop) (um : Val → M σ Bool → M σ Bool) :
    Prop :=
  ∀ T c, (∀ d, T.GoodAt env d → Triple I c fun r => r = true → ∀ φ, UnitLikeSem m.M φ d T.rb) →
    ∀ d, T.GoodAt env d → Triple I (um T c) fun r => r = true → ∀ φ, UnitLikeSem m.M φ d T.rb

/-- **`unit_like`** (`unitLikeM`), stateful, over its own fuel; `um` is its memo. -/
def unitLikeS (um : Val → M σ Bool → M σ Bool) (env : Env) (wh : Val → M σ Val) (inf : Val → M σ TVal) : Nat → Val → M σ Bool
  | 0, _ => pure false
  | f + 1, T =>
    wh T >>= fun w =>
      match w with
      | .pi ty b inst slots =>
        match eval ty ⟨inst, slots⟩ with
        | some dom =>
          match eval b (trimFor b ⟨inst, fresh (vds slots) dom :: slots⟩) with
          | some cod => unitLikeS um env wh inf f cod
          | none => M.fail
        | none => M.fail
      | w =>
        match unitShapeM env w with
        | none => M.fail
        | some none => pure false
        | some (some (tele, n)) =>
          um w (unitFieldsS (fun dom =>
            propTypeS wh inf dom >>= fun r =>
              match r with
              | true => pure true
              | false => unitLikeS um env wh inf f dom) n tele)

theorem unitLikeS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop}
    {um : Val → M σ Bool → M σ Bool} (hum : UmFnS m I um) {wh : Val → M σ Val}
    {inf : Val → M σ TVal} (hwh : ∀ d, RedFnS m d I wh) (hinf : ∀ d, InfFnS m d I inf) :
    ∀ f : Nat, UlFnS m I (unitLikeS um env wh inf f)
  | 0 => fun _ _ _ => by
    rw [unitLikeS]
    exact Triple.pure fun h => nomatch h
  | f + 1 => by
    have ih := unitLikeS_sound m hum hwh hinf f
    intro d T hT
    rw [unitLikeS]
    refine Triple.bind (hwh d T hT) fun w ⟨hred, hwG⟩ => ?_
    split
    · rename_i ty b inst slots _
      have hpl : (Val.pi ty b inst slots).GoodAt env (vds slots) := by
        have := hwG.at_vd; rwa [Val.vd] at this
      split
      · rename_i dom hdom
        split
        · rename_i cod hcod
          obtain ⟨hrb, -, hcrb, hcG⟩ := pi_open hpl hdom hcod
          refine Triple.mono (ih _ cod hcG) fun r hr h φ => ?_
          have hc := hr h φ
          rw [hcrb] at hc
          refine UnitLike.red (hred φ) (UnitLike.mono (l := vds slots) ?_ (hpl.below.wscoped _))
          rw [hrb]
          exact UnitLike.pi_sound Red.refl_sound hc
        · exact Triple.fail
      · exact Triple.fail
    · split
      · exact Triple.fail
      · exact Triple.pure fun h => nomatch h
      · rename_i tele n hsh
        have hul : UlFnS m I fun dom =>
            propTypeS wh inf dom >>= fun r =>
              match r with
              | true => pure true
              | false => unitLikeS um env wh inf f dom := by
          intro d' D hD
          refine Triple.bind (propTypeS_sound m hwh hinf d' D hD) fun r hr => ?_
          split
          · exact Triple.pure fun _ => hr rfl
          · exact ih d' D hD
        refine Triple.mono (hum w _ (fun d' hwG' => ?_) d hwG) fun r hr h φ => UnitLike.red (hred φ) (hr h φ)
        obtain ⟨hshape, hteleG⟩ := unitShapeM_sound m hwG' hsh
        exact Triple.mono (unitFieldsS_sound m hul n d' tele hteleG) fun r hr h φ =>
          UnitLike.struct_sound m Red.refl_sound hshape (hr h φ)

end NM

#print axioms NM.propTypeS_sound
#print axioms NM.unitFieldsS_sound
#print axioms NM.unitLikeS_sound
