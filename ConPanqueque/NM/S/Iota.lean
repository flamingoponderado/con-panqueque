import ConPanqueque.NM.S.Kit

/-!
# NM/S/Iota: ι of the stateful machine

`convAll`, `certWalk`, `iotaCerts`, `iotaFire` of `NM/Iota.lean` with their oracle (and
`iotaFire`'s `prep`) stateful: the same control flow and the same order of calls, the same
rows as postconditions of a `Triple`.  The pure helpers (`Val.spine?`, `fireLevels`,
`evalList`, `fireParams`) and their lemmas are those of `NM/Iota.lean`.

Result of `iotaFireS`: an error is `M.fail`, `none` is "stuck" (no rule fires), `some (r,
rest)` is the reduct's head value and the arguments beyond the major.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules

universe w
variable {V : Type w} [SetTheory V] {σ : Type} {d : Nat}

/-! ## Pairwise conversion (C2, C4) -/

/-- Pairwise conversion of two lists (`convAll`), stateful. -/
def convAllS (O : OracleS σ) : List Val → List Val → M σ Bool
  | [], [] => pure true
  | a :: as, b :: bs => do
    let r ← O.conv a b
    match r with
    | false => pure false
    | true => convAllS O as bs
  | _, _ => pure false

theorem convAllS_sound {O : OracleS σ} {env : Env} {m : EnvModel V env} {I : σ → Prop}
    (hO : O.Sound m d I) : ∀ (as bs : List Val), Goods env d as → Goods env d bs →
    Triple I (convAllS O as bs) fun r => r = true →
      ∀ φ, DefEqListSem m.M φ d (rbs as) (rbs bs)
  | [], [], _, _ => by
    rw [convAllS]
    exact Triple.pure fun _ _ => DefEqList.nil_sound
  | a :: as, b :: bs, ha, hb => by
    rw [convAllS]
    refine Triple.bind (hO.conv (ha a List.mem_cons_self) (hb b List.mem_cons_self))
      fun r hr => ?_
    cases r with
    | false => exact Triple.pure fun h => nomatch h
    | true =>
      exact Triple.mono (convAllS_sound hO as bs (fun x hx => ha x (List.mem_cons_of_mem _ hx))
        (fun x hx => hb x (List.mem_cons_of_mem _ hx))) fun _ h hr' φ =>
          DefEqList.cons_sound (hr rfl φ) (h hr' φ)
  | [], _ :: _, _, _ => by
    unfold convAllS
    exact Triple.pure fun h => nomatch h
  | _ :: _, [], _, _ => by
    unfold convAllS
    exact Triple.pure fun h => nomatch h

/-! ## The telescope walk (C3) -/

/-- **Certificate C3 and the residual** (`certWalk`), stateful: `none` is "a certificate
failed". -/
def certWalkS (O : OracleS σ) : Val → List Val → M σ (Option Val)
  | ct, [] => pure (some ct)
  | .pi ty b inst slots, a :: as =>
    match eval ty ⟨inst, slots⟩ with
    | none => M.fail
    | some dom => do
      let r ← O.check a dom
      match r with
      | false => pure none
      | true =>
        match eval b (trimFor b ⟨inst, a :: slots⟩) with
        | none => M.fail
        | some ct' => certWalkS O ct' as
  | _, _ :: _ => pure none

theorem certWalkS_sound {O : OracleS σ} {env : Env} {m : EnvModel V env} {I : σ → Prop}
    (hO : O.Sound m d I) :
    ∀ (as : List Val) (ct : Val), ct.GoodAt env d → Goods env d as →
    Triple I (certWalkS O ct as) fun o => ∀ res, o = some res →
      (∀ φ, CertsFSem m.M φ d ct.rb (rbs as)) ∧ piResidual ct.rb (rbs as) = some res.rb ∧
        res.GoodAt env d
  | [], ct, hct, _ => by
    rw [certWalkS]
    refine Triple.pure fun res h => ?_
    obtain rfl := Option.some.inj h
    exact ⟨fun φ => CertsF.nil_sound, rfl, hct⟩
  | a :: as, ct, hct, has => by
    have ha := has a List.mem_cons_self
    have hrest : Goods env d as := fun x hx => has x (List.mem_cons_of_mem _ hx)
    unfold certWalkS
    split
    · exact nomatch (List.cons_ne_nil _ _ (by assumption))
    · rename_i ty b inst slots a' as' heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      have hwf := hct.wf
      have hres := hct.res
      have hbl := hct.below
      rw [Val.WF] at hwf
      rw [Val.Res] at hres
      rw [Val.Below] at hbl
      have hrty : Verify.Res env ty ∧ Verify.Res env b := by
        have := hres.1
        simp only [Verify.Res, Expr.constsResolve, Bool.and_eq_true] at this
        exact this
      split
      · exact Triple.fail
      · rename_i dom hdom
        have hfty : (Frame.mk inst slots).WF ty :=
          ⟨hwf.2, hwf.1.mono fun i hi => by simp [Expr.hasLooseBVar, hi]⟩
        have hFtb : ty.hasFvar = false ∧ b.hasFvar = false := by
          have := hbl.1
          simp only [Expr.hasFvar, Bool.or_eq_false_iff] at this; exact this
        obtain ⟨hdrb, hdG⟩ := eval_good hfty hrty.1 hFtb.1 hres.2 hbl.2 hdom
        refine Triple.bind (hO.check ha hdG) fun r hrowC => ?_
        cases r with
        | false => exact Triple.pure fun _ h => nomatch h
        | true =>
          have hrowC := hrowC rfl
          dsimp only
          split
          · exact Triple.fail
          · rename_i ct' hct'
            have hfb : (Frame.mk inst (a :: slots)).WF b :=
              ⟨by rw [WFs]; exact ⟨ha.wf, hwf.2⟩,
                Covers.cons (fun i hi => by simp [Expr.hasLooseBVar, hi]) hwf.1 ha.nd⟩
            obtain ⟨hcrb, hcG⟩ := evalTrim_good hfb hrty.2 hFtb.2
              (by rw [Ress]; exact ⟨ha.res, hres.2⟩) (by rw [Belows]; exact ⟨ha.below, hbl.2⟩) hct'
            refine Triple.mono (certWalkS_sound hO as ct' hcG hrest) fun o hih res ho => ?_
            obtain ⟨ih1, ih2, ih3⟩ := hih res ho
            have hrbct : (Val.pi ty b inst slots).rb = .forallE dom.rb
                ((b.instantiateLevelParams inst.ps inst.us).instantiateList (rbs slots) 1) := by
              rw [Val.rb, clos_forallE, hdrb]; rfl
            have hrbct' : ct'.rb =
                ((b.instantiateLevelParams inst.ps inst.us).instantiateList (rbs slots)
                  1).instantiate1 a.rb := by
              rw [hcrb]
              show clos b inst (rbs (a :: slots)) = _
              rw [rbs, clos_cons]
            rw [hrbct, show rbs (a :: as) = a.rb :: rbs as from rfl]
            rw [hrbct'] at ih1 ih2
            exact ⟨fun φ => CertsF.cert_chk (hrowC φ) (ih1 φ), ih2, ih3⟩
    · exact Triple.pure fun _ h => nomatch h

/-! ## The certificates of case 3 -/

/-- **Certificates C1–C4** (`iotaCerts`), stateful.  Where the recursor has indices
(`mI ≠ rP`) the residual is reduced by `wc` as the program does (`whnf_core(ct)`,
`12_red.pk:641`: the reduction writes its memo); the residual of a constructor's type is an
application of the family and does not move, and a residual that moves is a failure.  The
count of the residual's arguments is tested before the comparisons (`:643-644`). -/
def iotaCertsS (O : OracleS σ) (wc : Val → M σ Val) (rl : RecRule) (cv : ConstantVal)
    (mI rP : Nat) (us : List Level)
    (cvj : ConstantVal) (cnP : Nat) (usj : List Level) (args margs : List Val) : M σ Bool :=
  if Level.isEquivList usj (fireLevels rl cv.levelParams us cvj.levelParams) = false ∨
      usj.length ≠ cvj.levelParams.length then pure false
  else
    match fireParams rl cnP (Inst.mk' cv.levelParams us) args rP with
    | none => M.fail
    | some none => pure false
    | some (some ps) => do
      let r ← convAllS O (margs.take cnP) ps
      match r with
      | false => pure false
      | true =>
        match eval cvj.type (Frame.root (Inst.mk' cvj.levelParams usj)) with
        | none => M.fail
        | some ct => do
          let o ← certWalkS O ct margs
          match o with
          | none => pure false
          | some res =>
            if mI = rP then pure true
            else do
              let res' ← wc res
              if res' ≠ res then M.fail
              else
                match res.headArgs with
                | (.const _ _, rargs) =>
                  if rargs.length < cnP ∨ rargs.length - cnP ≠ mI - rP then pure false
                  else convAllS O (rargs.drop cnP) ((args.take mI).drop rP)
                | _ => pure false

theorem iotaCertsS_sound {O : OracleS σ} {env : Env} {m : EnvModel V env} {I : σ → Prop}
    (hO : O.Sound m d I) {wc : Val → M σ Val} (hwc : RedFnS m d I wc)
    {rl : RecRule} {cv : ConstantVal} {mI rP : Nat} {us : List Level} {cvj : ConstantVal}
    {cnP cnF : Nat} {cj cT : Name} {usj : List Level} {args margs : List Val}
    (hctor : env.find? cj = some (.ctorInfo cvj cnP cnF cT))
    (hus : us.length = cv.levelParams.length) (hargs : Goods env d args) (hrP : rP ≤ args.length)
    (hm : Goods env d margs)
    (hpins : ∀ lvls pins, rl.fire = .nested lvls pins →
      ∀ pin ∈ pins, Verify.Res env pin ∧ pin.looseBVarsBounded rP = true ∧ pin.hasFvar = false) :
    Triple I (iotaCertsS O wc rl cv mI rP us cvj cnP usj args margs) fun r => r = true →
      Level.isEquivList usj (fireLevels rl cv.levelParams us cvj.levelParams) = true ∧
      (∀ φ, DefEqListSem m.M φ d ((rbs margs).take cnP)
        (recFireComparands rl cnP cv.levelParams us cvj.levelParams (rbs args) rP).2) ∧
      (∀ φ, CertsFSem m.M φ d (cvj.type.instantiateLevelParams cvj.levelParams usj)
        (rbs margs)) ∧
      ∃ residual, piResidual (cvj.type.instantiateLevelParams cvj.levelParams usj) (rbs margs) =
          some residual ∧
        (mI ≠ rP → ∀ φ, DefEqListSem m.M φ d (residual.getAppArgs.drop cnP)
          (((rbs args).take mI).drop rP)) := by
  unfold iotaCertsS
  split
  · exact Triple.pure fun h => nomatch h
  rename_i hc1
  have hlv : Level.isEquivList usj (fireLevels rl cv.levelParams us cvj.levelParams) = true := by
    cases hb : Level.isEquivList usj (fireLevels rl cv.levelParams us cvj.levelParams) with
    | true => rfl
    | false => exact absurd (Or.inl hb) hc1
  have husj : usj.length = cvj.levelParams.length := Classical.byContradiction fun hne =>
    hc1 (Or.inr hne)
  split
  · exact Triple.fail
  · exact Triple.pure fun h => nomatch h
  rename_i ps hps
  obtain ⟨hpsrb, hpsG⟩ := fireParams_sound cvj.levelParams hus hargs hrP hpins hps
  refine Triple.bind (convAllS_sound hO _ _ (hm.take cnP) hpsG) fun r2 hC2 => ?_
  cases r2 with
  | false => exact Triple.pure fun h => nomatch h
  | true =>
  have hC2 := hC2 rfl
  dsimp only
  split
  · exact Triple.fail
  rename_i ct hct
  obtain ⟨htF, -, htres, hcl, -, -⟩ := m.wf.consts _ (Env.find?_mem hctor)
  obtain ⟨hctrb, hctG⟩ := eval_good (fr := Frame.root (Inst.mk' cvj.levelParams usj))
    ⟨trivial, Covers.of_closed hcl _⟩ htres htF trivial trivial hct
  have hctrb' : ct.rb = cvj.type.instantiateLevelParams cvj.levelParams usj := by
    rw [hctrb]
    show clos cvj.type (Inst.mk' cvj.levelParams usj) (rbs []) = _
    rw [clos, rbs, Expr.instantiateList_nil, Inst.mk'_inst _ husj]
  refine Triple.bind (certWalkS_sound hO margs ct hctG hm) fun o hwalk => ?_
  cases o with
  | none => exact Triple.pure fun h => nomatch h
  | some res =>
  obtain ⟨hC3, hresid, hresG⟩ := hwalk res rfl
  rw [hctrb'] at hC3 hresid
  have fin : (mI ≠ rP → ∀ φ, DefEqListSem m.M φ d (res.rb.getAppArgs.drop cnP)
        (((rbs args).take mI).drop rP)) →
      Level.isEquivList usj (fireLevels rl cv.levelParams us cvj.levelParams) = true ∧
      (∀ φ, DefEqListSem m.M φ d ((rbs margs).take cnP)
        (recFireComparands rl cnP cv.levelParams us cvj.levelParams (rbs args) rP).2) ∧
      (∀ φ, CertsFSem m.M φ d (cvj.type.instantiateLevelParams cvj.levelParams usj)
        (rbs margs)) ∧
      ∃ residual, piResidual (cvj.type.instantiateLevelParams cvj.levelParams usj) (rbs margs) =
          some residual ∧
        (mI ≠ rP → ∀ φ, DefEqListSem m.M φ d (residual.getAppArgs.drop cnP)
          (((rbs args).take mI).drop rP)) := by
    intro h4
    refine ⟨hlv, fun φ => ?_, hC3, res.rb, hresid, h4⟩
    have := hC2 φ
    rwa [hpsrb, show rbs (margs.take cnP) = (rbs margs).take cnP by
      rw [rbs_eq_map, rbs_eq_map, List.map_take]] at this
  dsimp only
  split
  · rename_i heq
    exact Triple.pure fun _ => fin fun hne => absurd heq hne
  refine Triple.bind (hwc res hresG) fun res' _ => ?_
  split
  · exact Triple.fail
  split
  · rename_i cT' usT rargs hsp
    have hrb : res.rb = Expr.mkAppN (Val.const cT' usT).rb (rbs rargs) := Val.rb_of_headArgs hsp
    obtain ⟨-, hrG⟩ := Val.headArgs_good hresG hsp
    split
    · exact Triple.pure fun h => nomatch h
    refine Triple.mono (convAllS_sound hO _ _ (hrG.drop cnP) ((hargs.take mI).drop rP))
      fun r h hr => fin fun _ φ => ?_
    have := h hr φ
    rw [hrb, show (Val.const cT' usT).rb = .const cT' usT from rfl, getAppArgs_const_spine]
    rwa [show rbs (rargs.drop cnP) = (rbs rargs).drop cnP by
        rw [rbs_eq_map, rbs_eq_map, List.map_drop],
      show rbs ((args.take mI).drop rP) = ((rbs args).take mI).drop rP by
        rw [rbs_eq_map, rbs_eq_map, List.map_drop, List.map_take]] at this
  · exact Triple.pure fun h => nomatch h

/-! ## The ι step -/

/-- **ι** (`iotaFire`), stateful: `none` is "stuck".  `tk` is run once per call at a recursor
head (the machine passes `tick`: one unit of the probe budget, as the prototype's `iota`). -/
def iotaFireS (O : OracleS σ) (env : Env) (tk : M σ Unit) (rc : Expr → Frame → M σ Unit)
    (wc : Val → M σ Val) (prep : Val → M σ Val) (c : Name)
    (us : List Level) (all : List Val) : M σ (Option (Val × List Val)) :=
  match env.find? c with
  | some (.recInfo cv mI rP isK rules) =>
    tk >>= fun _ =>
    if us.length ≠ cv.levelParams.length ∨ (Expr.peelPis (mI + 1) cv.type).isSome = false then
      pure none
    else
      match all[mI]? with
      | none => pure none
      | some major0 => do
        let major ← prep major0
        match major.headArgs with
        | (.const cj usj, margs) =>
          match env.find? cj, rules.find? (fun r' => r'.ctor == cj) with
          | some (.ctorInfo cvj cnP _ cT), some rl =>
            if margs.length ≠ cnP + rl.nfields then pure none
            else do
              let c3 ← O.case3 isK cT (fireLevels rl cv.levelParams us cvj.levelParams)
              let ok ← (if c3 then
                  iotaCertsS O wc rl cv mI rP us cvj cnP usj (all.take (mI + 1)) margs
                else pure true)
              match ok with
              | false => pure none
              | true =>
                match eval (rl.rhs.lamBody (rP + rl.nfields))
                    (trimFor (rl.rhs.lamBody (rP + rl.nfields)) ⟨Inst.mk' cv.levelParams us,
                      (all.take rP ++ margs.drop cnP).reverse⟩) with
                | none => M.fail
                | some r =>
                  rc (rl.rhs.lamBody (rP + rl.nfields))
                    (trimFor (rl.rhs.lamBody (rP + rl.nfields)) ⟨Inst.mk' cv.levelParams us,
                      (all.take rP ++ margs.drop cnP).reverse⟩) >>= fun _ =>
                  pure (some (r, all.drop (mI + 1)))
          | _, _ => pure none
        | _ => pure none
  | _ => pure none

/-- The guarded certificates: nothing is claimed unless they ran. -/
private theorem certs_ite {I : σ → Prop} {c3 : Bool} {x : M σ Bool} {P : Prop}
    (h : Triple I x fun r => r = true → P) :
    Triple I (if c3 = true then x else pure true) fun r => r = true → c3 = true → P := by
  cases c3 with
  | false => exact Triple.pure fun _ h => nomatch h
  | true => exact Triple.mono h fun _ h hr _ => h hr

/-- **ι is sound** (`iotaFire_sound`). -/
theorem iotaFireS_sound {O : OracleS σ} {env : Env} (m : EnvModel V env) {I : σ → Prop}
    (hO : O.Sound m d I) {tk : M σ Unit} (htk : Triple I tk fun _ => True)
    {rc : Expr → Frame → M σ Unit} (hrc : RecFnS env I rc)
    {wc : Val → M σ Val} {prep : Val → M σ Val} {c : Name} {us : List Level} {all : List Val}
    (hall : Goods env d all) (hwc : RedFnS m d I wc) (hprep : RedFnS m d I prep) :
    Triple I (iotaFireS O env tk rc wc prep c us all) fun o => ∀ r rest, o = some (r, rest) →
      RedAt m.M d (Expr.mkAppN (.const c us) (rbs all)) (Expr.mkAppN r.rb (rbs rest)) ∧
        r.GoodAt env d ∧ Goods env d rest := by
  unfold iotaFireS
  split
  case h_2 => exact Triple.pure fun _ _ h => nomatch h
  rename_i cv mI rP isK rules hrec
  refine Triple.bind htk fun _ _ => ?_
  split
  · exact Triple.pure fun _ _ h => nomatch h
  rename_i hg1
  have hus : us.length = cv.levelParams.length := Classical.byContradiction fun hne =>
    hg1 (Or.inl hne)
  have hpeel : (Expr.peelPis (mI + 1) cv.type).isSome = true := by
    cases hb : (Expr.peelPis (mI + 1) cv.type).isSome with
    | true => rfl
    | false => exact absurd (Or.inr hb) hg1
  split
  · exact Triple.pure fun _ _ h => nomatch h
  rename_i major0 hmaj0
  have hmI : mI < all.length := (List.getElem?_eq_some_iff.mp hmaj0).1
  refine Triple.bind (hprep major0 (hall major0 (List.mem_of_getElem? hmaj0)))
    fun major ⟨hmrow, hmG⟩ => ?_
  split
  case h_2 => exact Triple.pure fun _ _ h => nomatch h
  rename_i cj usj margs hha
  obtain ⟨-, hmargs⟩ := Val.headArgs_good hmG hha
  have hmrb : major.rb = Expr.mkAppN (.const cj usj) (rbs margs) := Val.rb_of_headArgs hha
  split
  case h_2 => exact Triple.pure fun _ _ h => nomatch h
  rename_i cvj cnP cnF cT rl hctor hrule
  split
  · exact Triple.pure fun _ _ h => nomatch h
  rename_i hmlen
  have hmlen : margs.length = cnP + rl.nfields := Classical.byContradiction hmlen
  -- the record's well-formedness
  have hrl : rl ∈ rules := List.mem_of_find?_eq_some hrule
  obtain ⟨-, -, -, -, -, hrecwf⟩ := m.wf.consts _ (Env.find?_mem hrec)
  obtain ⟨hrhsF, -, hrhsres, hrhscl, hnested⟩ := hrecwf cv mI rP isK rules rfl rl hrl
  obtain ⟨hrPle, hbinds⟩ := m.wf.rules _ (Env.find?_mem hrec) cv mI rP isK rules rfl rl hrl
  obtain ⟨⟨bs, b⟩, hs⟩ := Option.isSome_iff_exists.mp hbinds
  have hpins : ∀ lvls pins, rl.fire = .nested lvls pins →
      ∀ pin ∈ pins, Verify.Res env pin ∧ pin.looseBVarsBounded rP = true ∧
        pin.hasFvar = false := by
    intro lvls pins hf pin hp
    obtain ⟨-, -, hp', -⟩ := hnested lvls pins hf
    exact ⟨(hp' pin hp).2.2.1, (hp' pin hp).2.2.2, (hp' pin hp).1⟩
  have hargsG : Goods env d (all.take (mI + 1)) := hall.take _
  have htklen : (all.take (mI + 1)).length = mI + 1 := by rw [List.length_take]; omega
  refine Triple.bind (hO.case3 isK cT _) fun c3 hc3 => ?_
  refine Triple.bind (certs_ite (iotaCertsS_sound (mI := mI) (usj := usj) hO hwc hctor hus hargsG
    (by rw [htklen]; omega) hmargs hpins)) fun ok hC => ?_
  cases ok with
  | false => exact Triple.pure fun _ _ h => nomatch h
  | true =>
  have hC := hC rfl
  dsimp only
  split
  · exact Triple.fail
  rename_i r' hr'
  suffices key : (RedAt m.M d (Expr.mkAppN (.const c us) (rbs all))
      (Expr.mkAppN r'.rb (rbs (all.drop (mI + 1)))) ∧ r'.GoodAt env d ∧
        Goods env d (all.drop (mI + 1))) ∧
      EvOk env d (rl.rhs.lamBody (rP + rl.nfields))
        (trimFor (rl.rhs.lamBody (rP + rl.nfields)) ⟨Inst.mk' cv.levelParams us,
          (all.take rP ++ margs.drop cnP).reverse⟩) by
    refine Triple.bind (hrc _ _ _ key.2) fun _ _ => Triple.pure fun r rest heq => ?_
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
    exact key.1
  -- the reduct
  have hvs : Goods env d (all.take rP ++ margs.drop cnP).reverse :=
    ((hall.take rP).append (hmargs.drop cnP)).reverse
  have hvlen : (all.take rP ++ margs.drop cnP).reverse.length = rP + rl.nfields := by
    simp; omega
  have hbody : rl.rhs.lamBody (rP + rl.nfields) = b := ConLeche.Expr.lamBody_of_stripLams hs
  rw [hbody] at hr' ⊢
  have hfr : (Frame.mk (Inst.mk' cv.levelParams us) (all.take rP ++ margs.drop cnP).reverse).WF b := by
    refine ⟨hvs.wfs, ?_⟩
    have := Covers.stripLams (env := []) (xs := (all.take rP ++ margs.drop cnP).reverse)
      (by rw [hvlen]; exact hs) (Covers.of_closed hrhscl _) hvs.nd
    rwa [List.append_nil] at this
  obtain ⟨hrrb, hrG⟩ := evalTrim_good hfr (res_stripLams _ _ hs hrhsres)
    (hasFvar_stripLams _ _ hs hrhsF) hvs.ress hvs.belows hr'
  refine ⟨⟨?_, hrG, hall.drop _⟩, (EvOk.mk hfr (res_stripLams _ _ hs hrhsres)
    (hasFvar_stripLams _ _ hs hrhsF) hvs.ress hvs.belows).trim⟩
  -- the redex: the recursor applied to exactly its telescope
  have hsplit : rbs all = rbs (all.take (mI + 1)) ++ rbs (all.drop (mI + 1)) := by
    rw [← rbs_append, List.take_append_drop]
  rw [hsplit, mkAppN_append]
  refine RedAt.spine ?_ _
  intro φ
  have hga : (Expr.mkAppN (.const c us) (rbs (all.take (mI + 1)))).getAppArgs =
      rbs (all.take (mI + 1)) := getAppArgs_const_spine _ _ _
  have hmga : major.rb.getAppArgs = rbs margs := by rw [hmrb]; exact getAppArgs_const_spine _ _ _
  have hred := Red.iota_sound (φ := φ) (d := d) m
    (e := Expr.mkAppN (.const c us) (rbs (all.take (mI + 1)))) (major := major.rb)
    (residual := match (show Decidable (c3 = true) from inferInstance) with
      | isTrue h3 => (hC h3).2.2.2.choose
      | isFalse _ => .bvar 0)
    (c3 := c3)
    (getAppFn_const_spine _ _ _) hrec (by rw [hga, rbs_length, htklen]) hus
    (by
      rw [hga, List.getD_eq_getElem?_getD, rbs_getElem?, List.getElem?_take_of_lt (by omega),
        hmaj0]
      exact hmrow φ)
    (by rw [hmrb]; exact getAppFn_const_spine _ _ _) hctor hrule
    (by rw [hmga, rbs_length]; exact hmlen)
    (by
      rw [fireLevels_eq]
      cases c3 with
      | true => exact IotaCase.three_sound
      | false => exact hc3 rfl hctor φ)
    (fun h3 => by rw [fireLevels_eq]; exact (hC h3).1)
    (fun h3 => by rw [hmga, hga]; exact (hC h3).2.1 φ)
    (teleArity_sound (by
      rw [hga, rbs_length, htklen]
      exact ConLeche.Rules.peelPis_isSome_instantiateLevelParams _ _ _ hpeel))
    (fun h3 => by rw [hmga]; exact (hC h3).2.2.1 φ)
    (fun h3 _ => by
      rw [hmga]
      cases c3 with
      | true => exact (hC h3).2.2.2.choose_spec.1
      | false => exact nomatch h3)
    (fun h3 hne => by
      rw [hga]
      cases c3 with
      | true => exact (hC h3).2.2.2.choose_spec.2 hne φ
      | false => exact nomatch h3)
    (m.ctor_arity _ _ _ _ _ hctor)
  have hrb : r'.rb = rl.iotaReduct cv.levelParams us rP
      ((Expr.mkAppN (.const c us) (rbs (all.take (mI + 1)))).getAppArgs.take rP ++
        major.rb.getAppArgs.drop cnP) := by
    rw [hrrb, hga, hmga, RecRule.iotaReduct, hbody]
    show clos b (Inst.mk' cv.levelParams us) (rbs (all.take rP ++ margs.drop cnP).reverse) = _
    rw [clos, Inst.mk'_inst _ hus, rbs_reverse, rbs_append]
    congr 2
    rw [rbs_eq_map, rbs_eq_map, rbs_eq_map, rbs_eq_map, List.map_take, List.map_drop,
      List.map_take, List.take_take, Nat.min_eq_left (by omega)]
  rw [hrb]
  exact hred

end NM

#print axioms NM.convAllS_sound
#print axioms NM.certWalkS_sound
#print axioms NM.iotaCertsS_sound
#print axioms NM.iotaFireS_sound
