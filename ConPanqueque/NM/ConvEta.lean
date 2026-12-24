import ConPanqueque.NM.ConvRules

/-!
# NM/ConvEta: structure η (S7), the rules after λ-η in the stuck phase

`setaRule env cv wh inf a b` (`try_seta` on a FULLY applied constructor): `a` is headed by a
constructor at exactly its parameters and fields; the type of `b` is inferred and reduced to
the constructor's family at its parameters, a structure with η whose table names that
constructor; the levels are equivalent, the parameters convert, and every field of `a`
converts with the projection of `b`.  `setaRule_sound` is `DefEq.structEta_sound`; its
`Rules.Red` derivation of the type's reduction is `Red.refl` after `InferSemIO.red` (the
inferred type is tested `neverPi` first; PROOF-ARCH §9 mismatches 1 and 17).

`moreStep` is the stuck phase's continuation: the rule in both orientations.  Not here:
the partially applied constructor, recursor η (S6), unit-like η (S8).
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
def setaRule (env : Env) (cv : Cv) (wh : Val → Option Val) (inf : Val → Option TVal)
    (a b : Val) : Option Bool :=
  match a.headArgs with
  | (.const c us, as) =>
    match env.find? c with
    | some (.ctorInfo cvc cnP cnF _) =>
      if as.length = cnP + cnF then
        match inf b with
        | some (.val tb) =>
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
        | some (.lamTy ..) => some false
        | none => none
      else some false
    | _ => some false
  | _ => some false

theorem setaRule_sound {env : Env} (m : EnvModel V env) {cv : Cv} {wh : Val → Option Val}
    {inf : Val → Option TVal} (hcv : TCvFn m d cv) (hwh : RedFn m d wh) (hinf : InfFn m d inf)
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
                      InferSemIO.red (InferAt.toIO hib φ) (hred φ) (Val.neverPi_rb hnp)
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

/-- **The rules after λ-η** (S7 in both orientations). -/
def moreStep (env : Env) (cv : Cv) (wh : Val → Option Val) (inf : Val → Option TVal) : Cv :=
  fun a b _ => orElse (setaRule env cv wh inf a b) (setaRule env cv wh inf b a)

theorem moreStep_fn {env : Env} (m : EnvModel V env) {cv : Cv} {wh : Val → Option Val}
    {inf : Val → Option TVal} (hcv : TCvFn m d cv) (hwh : RedFn m d wh) (hinf : InfFn m d inf) :
    TCvFn m d (moreStep env cv wh inf) := by
  intro a b A ha hb _ h
  rcases orElse_true h with h | h
  · exact (setaRule_sound m hcv hwh hinf ha hb h).tc _
  · have h' := setaRule_sound m hcv hwh hinf hb ha h
    exact ConvAt.tc (fun φ => DefEq.symm_sound (h' φ)) _

end NM

#print axioms NM.setaRule_sound
