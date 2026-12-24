import ConPanqueque.NM.ConvRules
import ConLeche.Model.Rules.UnitSound

/-!
# NM/Unit: unit-like types (`unit_like`), for S8

`unitLikeM env wh inf fuel T` decides that the type value `T` has at most one member:

* `T` reduces to a `∀`: the codomain under a fresh variable is unit-like (`UnitLike.pi_sound`);
* `T` reduces to an η family at its parameters (`unitShapeM`, con-leche's `unitLikeShape`): every
  field of the constructor's telescope at those parameters is a proposition (`propTypeM`: typed
  at the full grade, its type reduces to a sort that is zero at every valuation) or unit-like
  (`unitFieldsM`, `UnitFields.cons_sound`, `UnitLike.struct_sound`).

The claim is con-leche's `UnitLikeSem` at every depth at which the type is in scope
(`unitLikeM_sound`).  It is consumed by the typed comparison directly (`DefEqExpand.of_unit`:
two members of a unit-like type are equal); `DefEq.unitLike_sound`, with its io rows and its
`Rules.Red` derivations, is not used.

The field telescope is the constructor's type with its parameter binders peeled, as a NODE,
evaluated under the frame of the parameter values (as `fireParams` does for nested pins), not
walked as a value binder by binder.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V] {d : Nat}

/-! ## The motive: reduction, depth, propositions -/

theorem UnitLike.red {M : Name → List Nat → V} {φ : Name → Nat} {T w : Expr}
    (hr : RedSem M φ d T w) (h : UnitLikeSem M φ d w) : UnitLikeSem M φ d T := by
  intro hfT σ hσT hokT x y hx hy
  obtain ⟨hfW, hsubW, hY⟩ := hr hfT
  obtain ⟨hokW, heqW⟩ := hY σ hσT hokT.1 hokT.2.ne_pt
  rw [heqW] at hx hy
  exact h hfW σ (hσT.of_subset hsubW) ⟨hokW, heqW ▸ hokT.2⟩ x y hx hy

theorem UnitLike.mono {M : Name → List Nat → V} {φ : Name → Nat} {l : Nat} {T : Expr}
    (h : UnitLikeSem M φ l T) (hw : Expr.WScoped l T) : UnitLikeSem M φ d T :=
  fun hf => h (frame_lower hf hw)

theorem UnitFields.mono {M : Name → List Nat → V} {φ : Name → Nat} {l n : Nat} {tele : Expr}
    (h : UnitFieldsSem M φ l tele n) (hw : Expr.WScoped l tele) : UnitFieldsSem M φ d tele n :=
  fun hf => h (frame_lower hf hw)

/-- A proposition is unit-like: its type reduces to a sort that is zero at the valuation. -/
theorem UnitLike.of_prop {M : Name → List Nat → V} {φ : Name → Nat} {T s : Expr} {u : Level}
    (h1 : InferSemFull M φ d T s) (h2 : RedSem M φ d s (.sort u)) (hu : u.eval φ = 0) :
    UnitLikeSem M φ d T := by
  intro hfT σ hσT _ x y hx hy
  obtain ⟨hfs, hsub, hX⟩ := h1 hfT
  obtain ⟨-, hws, hmem⟩ := hX σ hσT
  obtain ⟨-, -, hZ⟩ := h2 hfs
  obtain ⟨-, heq⟩ := hZ σ (hσT.of_subset hsub) hws.1 hws.2.ne_pt
  rw [heq, eval_sort, hu] at hmem
  rw [mem_univ_zero hmem hx, mem_univ_zero hmem hy]

/-- Two members of a unit-like type are equal: the typed comparison's claim. -/
theorem DefEqExpand.of_unit {M : Name → List Nat → V} {φ : Name → Nat} {a b T : Expr}
    (h : UnitLikeSem M φ d T) : DefEqExpandSem M φ d a b T :=
  fun _ _ hfT σ _ _ hσT _ _ hokT hma hmb => h hfT σ hσT hokT _ _ hma hmb

/-- The claim of a unit-likeness test, at every depth. -/
def UlFn {env : Env} (m : EnvModel V env) (ul : Val → Option Bool) : Prop :=
  ∀ d T, T.GoodAt env d → ul T = some true → ∀ φ, UnitLikeSem m.M φ d T.rb

/-! ## A proposition -/

/-- `is_prop_type`: the type of the type reduces to a sort that is zero at every valuation. -/
def propTypeM (wh : Val → Option Val) (inf : Val → Option TVal) (T : Val) : Option Bool :=
  match inf T with
  | some (.val s) =>
    match wh s with
    | some (.sort u) => some u.isAlwaysZero
    | some _ => some false
    | none => none
  | some (.lamTy ..) => some false
  | none => none

theorem propTypeM_sound {env : Env} (m : EnvModel V env) {wh : Val → Option Val}
    {inf : Val → Option TVal} (hwh : ∀ d, RedFn m d wh) (hinf : ∀ d, InfFn m d inf) :
    UlFn m (propTypeM wh inf) := by
  intro d T hT h φ
  unfold propTypeM at h
  split at h
  · rename_i s hs
    obtain ⟨hrow, hsG⟩ := hinf d T _ hT hs
    split at h
    · rename_i u hw
      obtain ⟨hred, -⟩ := hwh d s _ hsG hw
      exact UnitLike.of_prop (hrow φ) (hred φ) (Level.isAlwaysZero_iff.mp (Option.some.inj h) φ)
    · exact nomatch h
    · exact nomatch h
  · exact nomatch h
  · exact nomatch h

/-! ## The fields of an η family's constructor -/

/-- The field loop: each field's domain passes `ul`, the rest under a fresh variable. -/
def unitFieldsM (ul : Val → Option Bool) : Nat → Val → Option Bool
  | 0, _ => some true
  | n + 1, .pi ty b inst slots =>
    match eval ty ⟨inst, slots⟩ with
    | some dom =>
      andThen (ul dom)
        (match eval b (trimFor b ⟨inst, fresh (vds slots) dom :: slots⟩) with
          | some cod => unitFieldsM ul n cod
          | none => none)
    | none => none
  | _ + 1, _ => some false

theorem unitFieldsM_sound {env : Env} (m : EnvModel V env) {ul : Val → Option Bool}
    (hul : UlFn m ul) : ∀ (n d : Nat) (tele : Val), tele.GoodAt env d →
    unitFieldsM ul n tele = some true → ∀ φ, UnitFieldsSem m.M φ d tele.rb n
  | 0, _, _, _, _, _ => UnitFields.nil_sound
  | n + 1, d, tele, ht, h, φ => by
    cases tele with
    | pi ty b inst slots =>
      rw [unitFieldsM] at h
      split at h
      · rename_i dom hdom
        obtain ⟨h1, h2⟩ := andThen_true h
        split at h2
        · rename_i cod hcod
          have hpl : (Val.pi ty b inst slots).GoodAt env (vds slots) := by
            have := ht.at_vd; rwa [Val.vd] at this
          obtain ⟨hrb, hdG, hcrb, hcG⟩ := pi_open hpl hdom hcod
          have ih := unitFieldsM_sound m hul n _ cod hcG h2 φ
          rw [hcrb] at ih
          refine UnitFields.mono (l := vds slots) ?_ (hpl.below.wscoped _)
          rw [hrb]
          exact UnitFields.cons_sound (hul _ dom hdG h1 φ) ih
        · exact nomatch h2
      · exact nomatch h
    | _ => exact nomatch h

/-! ## The shape of an instance of an η family -/

theorem peelPis_instantiateLevelParams (ks : List Name) (us : List Level) :
    ∀ (k : Nat) {e r : Expr}, Expr.peelPis k e = some r →
      Expr.peelPis k (e.instantiateLevelParams ks us) = some (r.instantiateLevelParams ks us)
  | 0, _, _, h => by
    simp only [Expr.peelPis, Option.some.injEq] at h ⊢; rw [h]
  | k + 1, .forallE _ b, r, h => by
    simp only [Expr.instantiateLevelParams, Expr.peelPis] at h ⊢
    exact peelPis_instantiateLevelParams ks us k h
  | _ + 1, .bvar _, _, h | _ + 1, .fvar _ _, _, h | _ + 1, .sort _, _, h
  | _ + 1, .const _ _, _, h | _ + 1, .app _ _, _, h | _ + 1, .lam _ _, _, h
  | _ + 1, .letE _ _ _, _, h | _ + 1, .lit _, _, h | _ + 1, .proj _ _ _, _, h => nomatch h

/-- `unitLikeShape` on a head normal form: an η family at its parameters; the result is the
constructor's field telescope at them and the field count.  `some none`: not such an instance;
`none`: an error of `eval`. -/
def unitShapeM (env : Env) (w : Val) : Option (Option (Val × Nat)) :=
  match w.headArgs with
  | (.const S us, targs) =>
    match env.find? S, env.findTable? S with
    | some (.indInfo cvS caps), some tbl =>
      if caps.eta = true ∧ us.length = cvS.levelParams.length ∧ targs.length = tbl.numParams then
        match env.find? tbl.ctor with
        | some (.ctorInfo cvC _ _ _) =>
          if us.length = cvC.levelParams.length then
            match Expr.peelPis tbl.numParams cvC.type with
            | some body =>
              (eval body ⟨Inst.mk' cvC.levelParams us, targs.reverse⟩).map fun t =>
                some (t, tbl.numFields)
            | none => some none
          else some none
        | _ => some none
      else some none
    | _, _ => some none
  | _ => some none

theorem unitShapeM_sound {env : Env} (m : EnvModel V env) {w tele : Val} {n : Nat}
    (hw : w.GoodAt env d) (h : unitShapeM env w = some (some (tele, n))) :
    unitLikeShape env w.rb = some (tele.rb, n) ∧ tele.GoodAt env d := by
  unfold unitShapeM at h
  split at h
  · rename_i S us targs hha
    obtain ⟨-, htargs⟩ := Val.headArgs_good hw hha
    have hwrb : w.rb = Expr.mkAppN (.const S us) (rbs targs) := Val.rb_of_headArgs hha
    split at h
    · rename_i cvS caps tbl hind htbl
      split at h
      · rename_i hc
        obtain ⟨heta, hus, hlen⟩ := hc
        split at h
        · rename_i cvC nP nF Tc hctor
          split at h
          · rename_i husC
            split at h
            · rename_i body hpeel
              rw [Option.map_eq_some_iff] at h
              obtain ⟨t, ht, heq⟩ := h
              obtain ⟨rfl, rfl⟩ : t = tele ∧ tbl.numFields = n := by
                simpa using heq
              obtain ⟨htF, -, htres, hcl, -, -⟩ := m.wf.consts _ (Env.find?_mem hctor)
              simp only [ConstantInfo.toConstantVal] at htF htres hcl
              have hrev : Goods env d targs.reverse := htargs.reverse
              have hbb := looseBVarsBounded_peelPis _ hcl hpeel
              rw [Nat.zero_add] at hbb
              obtain ⟨hrb, hG⟩ := eval_good
                (fr := ⟨Inst.mk' cvC.levelParams us, targs.reverse⟩)
                ⟨hrev.wfs, Covers.of_bounded hbb (by simp [hlen]) hrev.nd⟩
                (Verify.res_peelPis htres hpeel) (ConLeche.hasFvar_peelPis htF hpeel)
                hrev.ress hrev.belows ht
              refine ⟨?_, hG⟩
              unfold unitLikeShape
              rw [hwrb, getAppFn_const_spine, getAppArgs_const_spine]
              simp only [hind, heta, hus, htbl, rbs_length, hlen, hctor, and_self, ite_true]
              rw [unitFieldTele, peelPis_instantiateLevelParams _ _ _ hpeel, hrb]
              show _ = some (clos body (Inst.mk' cvC.levelParams us) (rbs targs.reverse),
                tbl.numFields)
              rw [clos, Inst.mk'_inst _ husC, rbs_reverse]
              rfl
            · exact nomatch h
          · exact nomatch h
        · exact nomatch h
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h

/-! ## `unit_like` -/

/-- **`unit_like`**, over its own fuel (the prototype starts at 64). -/
def unitLikeM (env : Env) (wh : Val → Option Val) (inf : Val → Option TVal) :
    Nat → Val → Option Bool
  | 0, _ => some false
  | f + 1, T =>
    match wh T with
    | none => none
    | some (.pi ty b inst slots) =>
      match eval ty ⟨inst, slots⟩ with
      | some dom =>
        match eval b (trimFor b ⟨inst, fresh (vds slots) dom :: slots⟩) with
        | some cod => unitLikeM env wh inf f cod
        | none => none
      | none => none
    | some w =>
      match unitShapeM env w with
      | none => none
      | some none => some false
      | some (some (tele, n)) =>
        unitFieldsM (fun dom => orElse (propTypeM wh inf dom) (unitLikeM env wh inf f dom)) n tele

theorem unitLikeM_sound {env : Env} (m : EnvModel V env) {wh : Val → Option Val}
    {inf : Val → Option TVal} (hwh : ∀ d, RedFn m d wh) (hinf : ∀ d, InfFn m d inf) :
    ∀ f : Nat, UlFn m (unitLikeM env wh inf f)
  | 0 => fun _ _ _ h => by simp [unitLikeM] at h
  | f + 1 => by
    have ih := unitLikeM_sound m hwh hinf f
    intro d T hT h φ
    rw [unitLikeM] at h
    split at h
    · exact nomatch h
    · rename_i ty b inst slots hw
      obtain ⟨hred, hpG⟩ := hwh d T _ hT hw
      have hpl : (Val.pi ty b inst slots).GoodAt env (vds slots) := by
        have := hpG.at_vd; rwa [Val.vd] at this
      split at h
      · rename_i dom hdom
        split at h
        · rename_i cod hcod
          obtain ⟨hrb, -, hcrb, hcG⟩ := pi_open hpl hdom hcod
          have hc := ih _ cod hcG h φ
          rw [hcrb] at hc
          refine UnitLike.red (hred φ) (UnitLike.mono (l := vds slots) ?_ (hpl.below.wscoped _))
          rw [hrb]
          exact UnitLike.pi_sound Red.refl_sound hc
        · exact nomatch h
      · exact nomatch h
    · rename_i w _ hw
      obtain ⟨hred, hwG⟩ := hwh d T _ hT hw
      split at h
      · exact nomatch h
      · exact nomatch h
      · rename_i tele n hsh
        obtain ⟨hshape, hteleG⟩ := unitShapeM_sound m hwG hsh
        have hul : UlFn m fun dom =>
            orElse (propTypeM wh inf dom) (unitLikeM env wh inf f dom) := by
          intro d' D hD hd
          rcases orElse_true hd with hd | hd
          · exact propTypeM_sound m hwh hinf d' D hD hd
          · exact ih d' D hD hd
        exact UnitLike.struct_sound m (hred φ) hshape
          (unitFieldsM_sound m hul n d tele hteleG h φ)

end NM

#print axioms NM.unitLikeM_sound
