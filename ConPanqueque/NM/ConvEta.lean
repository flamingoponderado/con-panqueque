import ConPanqueque.NM.Unit

/-!
# NM/ConvEta: structure η (S7), the rules after λ-η in the stuck phase

`setaRule env cv wh inf a b` (`try_seta` on a FULLY applied constructor): `a` is headed by a
constructor at exactly its parameters and fields; the type of `b` is inferred and reduced to
the constructor's family at its parameters, a structure with η whose table names that
constructor; the levels are equivalent, the parameters convert, and every field of `a`
converts with the projection of `b`.  `setaRule_sound` is `DefEq.structEta_sound`; its
`Rules.Red` derivation of the type's reduction is `Red.refl` after `InferSemIO.red` (the
inferred type is tested `neverPi` first; PROOF-ARCH §9 mismatches 1 and 17).  The type of `b`
is inferred at the io grade (`NM/InferIO.lean`); a λ-closure `b` answers `false`.

`moreStep` is the stuck phase's continuation: recursor η (S6) and the partially applied
constructor as extensionality at the type (`extMore`), the rule above in both orientations,
unit-like η (S8, `unitRule` over `NM/Unit.lean`).
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V] {d : Nat}

theorem rbs_take (vs : List Val) (n : Nat) : rbs (vs.take n) = (rbs vs).take n := by
  simp [rbs_eq_map, List.map_take]

theorem rbs_drop (vs : List Val) (n : Nat) : rbs (vs.drop n) = (rbs vs).drop n := by
  simp [rbs_eq_map, List.map_drop]

/-- Pairwise conversion as con-leche's list motive. -/
theorem convArgs_list {env : Env} (m : EnvModel V env) {cv : Cv} (hcv : TCvFn m d cv)
    (φ : Name → Nat) : ∀ (as bs : List Val), Goods env d as → Goods env d bs →
    convArgs cv as bs = some true → DefEqListSem m.M φ d (rbs as) (rbs bs)
  | [], [], _, _, _ => DefEqList.nil_sound
  | a :: as, b :: bs, ha, hb, h => by
    rw [convArgs] at h
    obtain ⟨h1, h2⟩ := andThen_true h
    exact DefEqList.cons_sound
      (hcv.conv (ha a List.mem_cons_self) (hb b List.mem_cons_self) h1 φ)
      (convArgs_list m hcv φ as bs (fun x hx => ha x (List.mem_cons_of_mem _ hx))
        (fun x hx => hb x (List.mem_cons_of_mem _ hx)) h2)
  | [], _ :: _, _, _, h => by simp [convArgs] at h
  | _ :: _, [], _, _, h => by simp [convArgs] at h

/-- **Structure η** against a fully applied constructor `a`. -/
def setaRule (env : Env) (cv : Cv) (wh : Val → Option Val) (inf : Val → Option Val)
    (a b : Val) : Option Bool :=
  match a.headArgs with
  | (.const c us, as) =>
    match env.find? c with
    | some (.ctorInfo cvc cnP cnF _) =>
      if as.length = cnP + cnF then
        match (if b.isLam = true then some none else (inf b).map some) with
        | some (some tb) =>
          if tb.neverPi = false then some false
          else
            match wh tb with
            | none => none
            | some wtb =>
              match wtb.headArgs with
              | (.const T us', targs) =>
                match env.find? T, env.findTable? T with
                | some (.indInfo cvT caps), some tbl =>
                  if caps.eta = true ∧ tbl.ctor = c ∧ targs.length = tbl.numParams ∧
                      us'.length = cvT.levelParams.length ∧
                      cvc.levelParams = cvT.levelParams ∧ Level.isEquivList us us' = true then
                    andThen (convArgs cv (as.take tbl.numParams) targs)
                      (convArgs cv (as.drop tbl.numParams) (etaProjVals T b tbl.numFields))
                  else some false
                | _, _ => some false
              | _ => some false
        | some none => some false
        | none => none
      else some false
    | _ => some false
  | _ => some false

theorem setaRule_sound {env : Env} (m : EnvModel V env) {cv : Cv} {wh : Val → Option Val}
    {inf : Val → Option Val} (hcv : TCvFn m d cv) (hwh : RedFn m d wh) (hinf : IoFn m d inf)
    {a b : Val} (ha : a.GoodAt env d) (hb : b.GoodAt env d)
    (h : setaRule env cv wh inf a b = some true) : ConvAt m.M d a.rb b.rb := by
  unfold setaRule at h
  split at h
  · rename_i c us as hha
    obtain ⟨-, hasG⟩ := Val.headArgs_good ha hha
    have harb := Val.rb_of_headArgs hha
    split at h
    · rename_i cvc cnP cnF cT hctor
      split at h
      · rename_i hlen
        split at h
        · rename_i tb htb
          have htb : inf b = some tb := by
            split at htb
            · exact nomatch htb
            · rw [Option.map_eq_some_iff] at htb
              obtain ⟨x, hx, hxe⟩ := htb
              rw [hx, Option.some.inj hxe]
          obtain ⟨hib, htbG⟩ := hinf b _ hb htb
          split at h
          · exact nomatch h
          · rename_i hnp
            have hnp : tb.neverPi = true := by
              cases hq : tb.neverPi with
              | true => rfl
              | false => exact absurd hq hnp
            split at h
            · exact nomatch h
            · rename_i wtb hw
              obtain ⟨hred, hwG⟩ := hwh tb wtb htbG hw
              split at h
              · rename_i T us' targs hhw
                obtain ⟨-, htargsG⟩ := Val.headArgs_good hwG hhw
                have hwrb := Val.rb_of_headArgs hhw
                split at h
                · rename_i cvT caps tbl hind htbl
                  split at h
                  · rename_i hc
                    obtain ⟨heta, hctorE, htlen, hlv, hlps, hus⟩ := hc
                    obtain ⟨h1, h2⟩ := andThen_true h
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
                        exact convArgs_list m hcv φ _ _ (hasG.take _) htargsG h1)
                      (by
                        rw [hga, ← rbs_drop, ← rbs_etaProjVals]
                        exact convArgs_list m hcv φ _ _ (hasG.drop _) hprojs h2)
                  · exact nomatch h
                · exact nomatch h
              · exact nomatch h
        · exact nomatch h
        · exact nomatch h
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h

/-! ## Extensionality as a fallback: recursor η (S6), the partially applied constructor (S7) -/

/-- The sides the fallback is tried for: a recursor applied to at most its arguments up to the
major (`try_receta`'s `nb ≤ mi`), a constructor short of its fields. -/
def extGate (env : Env) (v : Val) : Bool :=
  match v.headArgs with
  | (.const c _, args) =>
    match env.find? c with
    | some (.recInfo _ mI _ _ _) => decide (args.length ≤ mI)
    | some (.ctorInfo _ cnP cnF _) => decide (args.length < cnP + cnF)
    | _ => false
  | _ => false

/-- **S6 and the partial S7, as extensionality.**  At a type that reduces to a `∀`: `extRule`
(both sides applied to one fresh variable, compared at the codomain; the recursor then fires on
the variable through the structure-η or K rescue of ι, the constructor reaches its fields and
`setaRule`).  With no type: the unconditional comparison, which infers one and comes back
typed. -/
def extMore (env : Env) (cv : Cv) (cu : Val → Val → Option Bool) (wh : Val → Option Val)
    (ap : Val → List Val → Option Val) (a b : Val) (A : Option Val) : Option Bool :=
  if extGate env a = true ∨ extGate env b = true then
    match A with
    | some T =>
      match wh T with
      | some (.pi ..) => extRule cv wh ap a b T
      | some _ => some false
      | none => none
    | none => cu a b
  else some false

theorem extMore_sound {env : Env} (m : EnvModel V env) {cv : Cv}
    {cu : Val → Val → Option Bool} {wh : Val → Option Val} {ap : Val → List Val → Option Val}
    (hcv : ∀ d, TCvFn m d cv) (hcu : UFn m d cu) (hwh : ∀ d, RedFn m d wh)
    (hap : ∀ d, AppFn m d ap) : TCvFn m d (extMore env cv cu wh ap) := by
  intro a b A ha hb hA h
  unfold extMore at h
  split at h
  · cases A with
    | none => exact (hcu a b ha hb h).tc none
    | some T =>
      simp only [] at h
      split at h
      · exact extRule_sound m hcv hwh hap ha hb (hA T rfl) h
      · exact nomatch h
      · exact nomatch h
  · exact nomatch h

/-! ## Unit-like η (S8) -/

/-- **S8.**  At a type: the type is unit-like.  With no type: the type of the left side is
unit-like and the right side checks against it. -/
def unitRule (ul : Val → Option Bool) (inf : Val → Option TVal)
    (chk : Val → TVal → Val → Option Bool) (a b : Val) : Option Val → Option Bool
  | some T => ul T
  | none =>
    match inf a with
    | some (.val ta) =>
      match ul ta with
      | some true =>
        match inf b with
        | some Tb => chk b Tb ta
        | none => none
      | r => r
    | some (.lamTy ..) => some false
    | none => none

theorem unitRule_sound {env : Env} (m : EnvModel V env) {ul : Val → Option Bool}
    {inf : Val → Option TVal} {chk : Val → TVal → Val → Option Bool} (hul : UlFn m ul)
    (hinf : InfFn m d inf) (hchk : ChkFn m d chk) : TCvFn m d (unitRule ul inf chk) := by
  intro a b A ha hb hA h
  cases A with
  | some T => exact fun φ => DefEqExpand.of_unit (hul d T (hA T rfl) h φ)
  | none =>
    simp only [unitRule] at h
    split at h
    · rename_i ta hia
      obtain ⟨hca, htG⟩ := hinf a _ ha hia
      split at h
      · rename_i hu
        split at h
        · rename_i Tb hib
          obtain ⟨hcb, hTbG⟩ := hinf b _ hb hib
          have hck := hchk b Tb ta hb htG hcb hTbG h
          exact EqUAt.tc (fun φ => DefEqSemU.of_typed (hca φ) (hck φ)
            (DefEqExpand.of_unit (hul d ta htG hu φ))) none
        · exact nomatch h
      · rename_i hne
        exact absurd h (hne ·)
    · exact nomatch h
    · exact nomatch h

/-- **The rules after λ-η**: S6 and the partial S7 (`extMore`), S7 in both orientations, S8. -/
def moreStep (env : Env) (cv : Cv) (cu : Val → Val → Option Bool) (wh : Val → Option Val)
    (ap : Val → List Val → Option Val) (inf : Val → Option TVal)
    (chk : Val → TVal → Val → Option Bool) (infv : Val → Option Val) : Cv :=
  fun a b A =>
    orElse (extMore env cv cu wh ap a b A)
      (orElse (setaRule env cv wh infv a b)
        (orElse (setaRule env cv wh infv b a)
          (unitRule (unitLikeM env wh inf 64) inf chk a b A)))

theorem moreStep_fn {env : Env} (m : EnvModel V env) {cv : Cv} {cu : Val → Val → Option Bool}
    {wh : Val → Option Val} {ap : Val → List Val → Option Val} {inf : Val → Option TVal}
    {chk : Val → TVal → Val → Option Bool} {infv : Val → Option Val}
    (hcv : ∀ d, TCvFn m d cv) (hcu : UFn m d cu)
    (hwh : ∀ d, RedFn m d wh) (hap : ∀ d, AppFn m d ap) (hinf : ∀ d, InfFn m d inf)
    (hchk : ChkFn m d chk) (hinfv : IoFn m d infv) :
    TCvFn m d (moreStep env cv cu wh ap inf chk infv) := by
  intro a b A ha hb hA h
  rcases orElse_true h with h | h
  · exact extMore_sound m hcv hcu hwh hap a b A ha hb hA h
  rcases orElse_true h with h | h
  · exact (setaRule_sound m (hcv d) (hwh d) hinfv ha hb h).tc _
  rcases orElse_true h with h | h
  · have h' := setaRule_sound m (hcv d) (hwh d) hinfv hb ha h
    exact ConvAt.tc (fun φ => DefEq.symm_sound (h' φ)) _
  · exact unitRule_sound m (unitLikeM_sound m hwh hinf 64) (hinf d) hchk a b A ha hb hA h

end NM

#print axioms NM.setaRule_sound
