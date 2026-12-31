import ConPanqueque.NM.S.ConvRules
import ConPanqueque.NM.S.Unit

/-!
# NM/S/ConvEta: structure η (S7) and the rules after λ-η, stateful

The stateful ports of `setaRule`, `extMore`, `unitRule`, `moreStep` of `NM/ConvEta.lean`.
`extGate`, `etaProjVals` and the lemmas (`rbs_take`, `rbs_drop`, …) are pure and reused; the
unit-likeness test of `moreStepS` is `unitLikeS um env wh inf 64` of `NM/S/Unit.lean`.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V] {σ : Type} {d : Nat}

/-- Pairwise conversion as con-leche's list motive (`convArgs_list`). -/
theorem convArgsS_list {env : Env} (m : EnvModel V env) {I : σ → Prop} {cv : CvS σ}
    (hcv : TCvFnS m d I cv) : ∀ (as bs : List Val), Goods env d as → Goods env d bs →
    Triple I (convArgsS cv as bs) fun r => r = true →
      ∀ φ, DefEqListSem m.M φ d (rbs as) (rbs bs)
  | [], [], _, _ => by
    rw [convArgsS]
    exact Triple.pure fun _ _ => DefEqList.nil_sound
  | a :: as, b :: bs, ha, hb => by
    rw [convArgsS]
    refine andThenS_true (hcv.conv (ha a List.mem_cons_self) (hb b List.mem_cons_self))
      fun h1 => ?_
    refine (convArgsS_list m hcv as bs (fun x hx => ha x (List.mem_cons_of_mem _ hx))
      (fun x hx => hb x (List.mem_cons_of_mem _ hx))).mono fun r hr h φ => ?_
    exact DefEqList.cons_sound (h1 φ) (hr h φ)
  | [], _ :: _, _, _ => by
    simp only [convArgsS]
    exact Triple.pure fun h => nomatch h
  | _ :: _, [], _, _ => by
    simp only [convArgsS]
    exact Triple.pure fun h => nomatch h

/-- **Structure η** against a fully applied constructor `a` (`setaRule`). -/
def setaRuleS (env : Env) (cv : CvS σ) (wh : Val → M σ Val) (inf : Val → M σ Val)
    (a b : Val) : M σ Bool :=
  match a.headArgs with
  | (.const c us, as) =>
    match env.find? c with
    | some (.ctorInfo cvc cnP cnF _) =>
      if as.length = cnP + cnF then
        if b.isLam = true then pure false
        else do
          let tb ← inf b
          if tb.neverPi = false then pure false
          else do
            let wtb ← wh tb
            match wtb.headArgs with
            | (.const T us', targs) =>
              match env.find? T, env.findTable? T with
              | some (.indInfo cvT caps), some tbl =>
                if caps.eta = true ∧ tbl.ctor = c ∧ targs.length = tbl.numParams ∧
                    us'.length = cvT.levelParams.length ∧
                    cvc.levelParams = cvT.levelParams ∧ Level.isEquivList us us' = true then
                  andThenS (convArgsS cv (as.take tbl.numParams) targs)
                    (convArgsS cv (as.drop tbl.numParams) (etaProjVals T b tbl.numFields))
                else pure false
              | _, _ => pure false
            | _ => pure false
      else pure false
    | _ => pure false
  | _ => pure false

theorem setaRuleS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop} {cv : CvS σ}
    {wh : Val → M σ Val} {inf : Val → M σ Val} (hcv : TCvFnS m d I cv)
    (hwh : RedFnS m d I wh) (hinf : IoFnS m d I inf) {a b : Val} (ha : a.GoodAt env d)
    (hb : b.GoodAt env d) :
    Triple I (setaRuleS env cv wh inf a b) fun r => r = true → ConvAt m.M d a.rb b.rb := by
  unfold setaRuleS
  split
  · rename_i c us as hha
    obtain ⟨-, hasG⟩ := Val.headArgs_good ha hha
    have harb := Val.rb_of_headArgs hha
    split
    · rename_i cvc cnP cnF cT hctor
      split
      · rename_i hlen
        split
        · exact Triple.pure fun h => nomatch h
        · refine Triple.bind (hinf b hb) fun tb htb => ?_
          obtain ⟨hib, htbG⟩ := htb
          split
          · exact Triple.pure fun h => nomatch h
          · rename_i hnp
            have hnp : tb.neverPi = true := by
              cases hq : tb.neverPi with
              | true => rfl
              | false => exact absurd hq hnp
            refine Triple.bind (hwh tb htbG) fun wtb hw => ?_
            obtain ⟨hred, hwG⟩ := hw
            split
            · rename_i T us' targs hhw
              obtain ⟨-, htargsG⟩ := Val.headArgs_good hwG hhw
              have hwrb := Val.rb_of_headArgs hhw
              split
              · rename_i cvT caps tbl hind htbl
                split
                · rename_i hc
                  obtain ⟨heta, hctorE, htlen, hlv, hlps, hus⟩ := hc
                  have hTs : (env.find? T).isSome = true := by rw [hind]; rfl
                  have hprojs : Goods env d (etaProjVals T b tbl.numFields) := by
                    intro x hx
                    simp only [etaProjVals, List.mem_map] at hx
                    obtain ⟨j, -, rfl⟩ := hx
                    exact ⟨⟨by rw [Val.WF]; exact ⟨hb.wf, hb.nd⟩, rfl,
                      by rw [Val.Res]; exact ⟨hTs, hb.res⟩⟩, by rw [Val.Below]; exact hb.below⟩
                  have hga : a.rb.getAppArgs = rbs as := by
                    rw [harb]; exact getAppArgs_const_spine _ _ _
                  have hgw : wtb.rb.getAppArgs = rbs targs := by
                    rw [hwrb]; exact getAppArgs_const_spine _ _ _
                  refine andThenS_true (convArgsS_list m hcv _ _ (hasG.take _) htargsG)
                    fun h1 => ?_
                  refine (convArgsS_list m hcv _ _ (hasG.drop _) hprojs).mono fun r hr h => ?_
                  have h2 := hr h
                  intro φ
                  have hio : InferSemIO m.M φ d b.rb wtb.rb :=
                    InferSemIO.red (hib φ) (hred φ) (Val.neverPi_rb hnp)
                  exact DefEq.structEta_sound m hio Red.refl_sound Rules.Red.refl
                    (by rw [harb]; exact getAppFn_const_spine _ _ _) hctor
                    (by rw [hga, rbs_length]; exact hlen)
                    (by rw [hwrb]; exact getAppFn_const_spine _ _ _) hind htbl heta hctorE
                    (by rw [hgw, rbs_length]; exact htlen) hlv hlps hus
                    (by
                      rw [hga, hgw, ← rbs_take]
                      exact h1 φ)
                    (by
                      rw [hga, ← rbs_drop, ← rbs_etaProjVals]
                      exact h2 φ)
                · exact Triple.pure fun h => nomatch h
              · exact Triple.pure fun h => nomatch h
            · exact Triple.pure fun h => nomatch h
      · exact Triple.pure fun h => nomatch h
    · exact Triple.pure fun h => nomatch h
  · exact Triple.pure fun h => nomatch h

/-! ## Extensionality as a fallback: recursor η (S6), the partially applied constructor (S7) -/

/-- **S6 and the partial S7, as extensionality** (`extMore`). -/
def extMoreS (rc : Expr → Frame → M σ Unit)
    (env : Env) (cv : CvS σ) (cu : Val → Val → M σ Bool) (wh : Val → M σ Val)
    (ap : Val → List Val → M σ Val) (a b : Val) (A : Option Val) : M σ Bool :=
  if extGate env a = true ∨ extGate env b = true then
    match A with
    | some T => do
      let w ← wh T
      match w with
      | .pi .. => extRuleS rc cv wh ap a b T
      | _ => pure false
    | none => cu a b
  else pure false

theorem extMoreS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop}
    {rc : Expr → Frame → M σ Unit} (hrc : RecFnS env I rc) {cv : CvS σ}
    {cu : Val → Val → M σ Bool} {wh : Val → M σ Val} {ap : Val → List Val → M σ Val}
    (hcv : ∀ d, TCvFnS m d I cv) (hcu : UFnS m d I cu) (hwh : ∀ d, RedFnS m d I wh)
    (hap : ∀ d, AppFnS m d I ap) : TCvFnS m d I (extMoreS rc env cv cu wh ap) := by
  intro a b A ha hb hA
  unfold extMoreS
  split
  · cases A with
    | none => exact (hcu a b ha hb).mono fun r hr h => (hr h).tc none
    | some T =>
      refine Triple.bind (hwh d T (hA T rfl)) fun w _ => ?_
      split
      · exact extRuleS_sound m hrc hcv hwh hap ha hb (hA T rfl)
      · exact Triple.pure fun h => nomatch h
  · exact Triple.pure fun h => nomatch h

/-! ## Unit-like η (S8) -/

/-- The cheap pre-test of the untyped S8: `unit_like` of the CHEAP type of a side that is
neutral by tag (no claim: `false` gives the rule up before the full inference). -/
def unitPreS (ul : Val → M σ Bool) (infv : Val → M σ Val) (a : Val) : M σ Bool :=
  if a.neutTag = true then do
    let t ← infv a
    ul t
  else pure true

/-- **S8** (`unitRule`). -/
def unitRuleS (ul : Val → M σ Bool) (inf : Val → M σ TVal)
    (chk : Val → TVal → Val → M σ Bool) (infv : Val → M σ Val) (a b : Val) :
    Option Val → M σ Bool
  | some T => ul T
  | none => do
    let p ← unitPreS ul infv a
    match p with
    | false => pure false
    | true => do
      let Ta ← inf a
      match Ta with
      | .val ta => do
        let r ← ul ta
        match r with
        | true => do
          let Tb ← inf b
          chk b Tb ta
        | false => pure false
      | .lamTy .. => pure false

theorem unitRuleS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop} {ul : Val → M σ Bool}
    {inf : Val → M σ TVal} {chk : Val → TVal → Val → M σ Bool} (hul : UlFnS m I ul)
    (hinf : InfFnS m d I inf) (hchk : ChkFnS m d I chk) {infv : Val → M σ Val}
    (hinfv : IoFnS m d I infv) :
    TCvFnS m d I (unitRuleS ul inf chk infv) := by
  intro a b A ha hb hA
  cases A with
  | some T => exact (hul d T (hA T rfl)).mono fun r hr h φ => DefEqExpand.of_unit (hr h φ)
  | none =>
    simp only [unitRuleS]
    have hpre : Triple I (unitPreS ul infv a) fun _ => True := by
      unfold unitPreS
      split
      · exact Triple.bind (hinfv a ha) fun t ht => (hul d t ht.2).mono fun _ _ => trivial
      · exact Triple.pure trivial
    refine Triple.bind hpre fun p _ => ?_
    split
    · exact Triple.pure fun h => nomatch h
    refine Triple.bind (hinf a ha) fun Ta hTa => ?_
    obtain ⟨hca, hTaG⟩ := hTa
    split
    · rename_i ta
      have htG : ta.GoodAt env d := hTaG
      refine Triple.bind (hul d ta htG) fun r hu => ?_
      split
      · refine Triple.bind (hinf b hb) fun Tb hTb => ?_
        obtain ⟨hcb, hTbG⟩ := hTb
        refine (hchk b Tb ta hb htG hcb hTbG).mono fun r hr h => ?_
        have hck := hr h
        exact EqUAt.tc (fun φ => DefEqSemU.of_typed (hca φ) (hck φ)
          (DefEqExpand.of_unit (hu rfl φ))) none
      · exact Triple.pure fun h => nomatch h
    · exact Triple.pure fun h => nomatch h

/-- **The rules after λ-η** (`moreStep`): S6 and the partial S7 (`extMoreS`), S7 in both
orientations, S8. -/
def moreStepS (um : Val → M σ Bool → M σ Bool) (rc : Expr → Frame → M σ Unit)
    (env : Env) (cv : CvS σ) (cu : Val → Val → M σ Bool) (wh : Val → M σ Val)
    (ap : Val → List Val → M σ Val) (inf : Val → M σ TVal)
    (chk : Val → TVal → Val → M σ Bool) (infv : Val → M σ Val) : CvS σ :=
  fun a b A =>
    orElseS (extMoreS rc env cv cu wh ap a b A)
      (orElseS (setaRuleS env cv wh infv a b)
        (orElseS (setaRuleS env cv wh infv b a)
          (unitRuleS (unitLikeS um env wh inf 64) inf chk infv a b A)))

theorem moreStepS_fn {env : Env} (m : EnvModel V env) {I : σ → Prop}
    {um : Val → M σ Bool → M σ Bool} (hum : UmFnS m I um)
    {rc : Expr → Frame → M σ Unit} (hrc : RecFnS env I rc) {cv : CvS σ}
    {cu : Val → Val → M σ Bool} {wh : Val → M σ Val} {ap : Val → List Val → M σ Val}
    {inf : Val → M σ TVal} {chk : Val → TVal → Val → M σ Bool} {infv : Val → M σ Val}
    (hcv : ∀ d, TCvFnS m d I cv) (hcu : UFnS m d I cu)
    (hwh : ∀ d, RedFnS m d I wh) (hap : ∀ d, AppFnS m d I ap) (hinf : ∀ d, InfFnS m d I inf)
    (hchk : ChkFnS m d I chk) (hinfv : IoFnS m d I infv) :
    TCvFnS m d I (moreStepS um rc env cv cu wh ap inf chk infv) := by
  intro a b A ha hb hA
  refine orElseS_true (extMoreS_sound m hrc hcv hcu hwh hap a b A ha hb hA) ?_
  refine orElseS_true
    ((setaRuleS_sound m (hcv d) (hwh d) hinfv ha hb).mono fun r hr h => (hr h).tc _) ?_
  refine orElseS_true
    ((setaRuleS_sound m (hcv d) (hwh d) hinfv hb ha).mono fun r hr h =>
      ConvAt.tc (fun φ => DefEq.symm_sound (hr h φ)) _) ?_
  exact unitRuleS_sound m (unitLikeS_sound m hum hwh hinf 64) (hinf d) hchk hinfv a b A ha hb hA

end NM

#print axioms NM.setaRuleS_sound
#print axioms NM.moreStepS_fn
