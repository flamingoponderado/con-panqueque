import ConPanqueque.NM.Oracle
import ConLeche.Verify.InstSpine

/-!
# NM/Iota: ι on a constructor-headed major, with its certificates

`iotaFire` is `iota` of PROTOTYPE-SPEC Part C §3.7 AFTER `prepare_major`: the recursor's spine
`all`, the prepared major `major` (a row from the spine's major to it is the caller's), the
rule lookup, the arities, the case split (`Oracle.case3`), for case 3 the certificates
C1–C4 (`iotaCerts`), and the rule body evaluated under the frame of the recursor's leading
arguments and the constructor's fields.  Its row is con-leche's `Red.iota_sound`
(`Model/Rules/IotaSound.lean`), every hypothesis of which is discharged here from the
machine's checks, `EnvWF`, and `Oracle.Sound`.

Result type: `none` is an error, `some none` is "stuck" (no rule fires), `some (some (r,
rest))` is the reduct's head value and the arguments beyond the major.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules

universe w
variable {V : Type w} [SetTheory V] {d : Nat}

/-! ## Small facts about values -/

theorem Covers.of_bounded {e : Expr} {k : Nat} (h : e.looseBVarsBounded k = true) {xs : List Val}
    (hl : k ≤ xs.length) (hd : ∀ x ∈ xs, x.isDummy = false) : Covers e xs := by
  intro i hi
  by_cases hik : i < xs.length
  · exact ⟨xs[i], List.getElem?_eq_getElem hik, hd _ (List.getElem_mem hik)⟩
  · rw [Expr.hasLooseBVar_eq_false_of_bounded e h (by omega)] at hi; exact nomatch hi

/-- `eval` at a well-formed, resolving frame: the readback and the side conditions. -/
theorem eval_good {env : Env} {e : Expr} {fr : Frame} {v : Val} (hwf : fr.WF e)
    (he : Verify.Res env e) (hF : e.hasFvar = false) (hs : Ress env fr.slots)
    (hb : Belows d fr.slots)
    (h : eval e fr = some v) : v.rb = fr.rb e ∧ v.GoodAt env d := by
  obtain ⟨h1, h2, h3⟩ := eval_rb hwf h
  exact ⟨h1, ⟨h2, h3, eval_res he hs h⟩, eval_below hF hb h⟩

/-- The same under the trimmed frame. -/
theorem evalTrim_good {env : Env} {e : Expr} {fr : Frame} {v : Val} (hwf : fr.WF e)
    (he : Verify.Res env e) (hF : e.hasFvar = false) (hs : Ress env fr.slots)
    (hb : Belows d fr.slots)
    (h : eval e (trimFor e fr) = some v) : v.rb = fr.rb e ∧ v.GoodAt env d := by
  obtain ⟨h1, h2⟩ := eval_good (trimFor_WF hwf) he hF (Ress_trimGo hs) (Belows_trimGo hb) h
  rw [trimFor_rb hwf] at h1
  exact ⟨h1, h2⟩

theorem clos_forallE (ty b : Expr) (i : Inst) (vs : List Expr) :
    clos (.forallE ty b) i vs =
      .forallE (clos ty i vs) ((b.instantiateLevelParams i.ps i.us).instantiateList vs 1) := by
  simp [clos, Expr.instantiateLevelParams, Expr.instantiateList]

theorem clos_cons (b : Expr) (i : Inst) (x : Expr) (vs : List Expr) :
    clos b i (x :: vs) =
      ((b.instantiateLevelParams i.ps i.us).instantiateList vs 1).instantiate1 x := by
  rw [clos, Expr.instantiateList_cons]

theorem Val.headArgs_good {env : Env} {v h : Val} {args : List Val} (hv : v.GoodAt env d)
    (hh : v.headArgs = (h, args)) : h.GoodAt env d ∧ Goods env d args := by
  cases v with
  | app hd as =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
    have hwf := hv.wf
    have hres := hv.res
    have hbl := hv.below
    rw [Val.WF] at hwf
    rw [Val.Res] at hres
    rw [Val.Below] at hbl
    exact ⟨⟨⟨hwf.1.1, hwf.2.1, hres.1⟩, hbl.1⟩, Goods.of hwf.1.2 hwf.2.2 hres.2 hbl.2⟩
  | _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
    exact ⟨hv, Goods.nil⟩

theorem Val.rb_of_headArgs {v h : Val} {args : List Val} (hh : v.headArgs = (h, args)) :
    v.rb = Expr.mkAppN h.rb (rbs args) := by
  rw [v.rb_headArgs, hh]

theorem getAppArgs_const_spine (c : Name) (us : List Level) (xs : List Expr) :
    (Expr.mkAppN (.const c us) xs).getAppArgs = xs := by
  rw [Expr.getAppArgs_mkAppN]; rfl

theorem getAppFn_const_spine (c : Name) (us : List Level) (xs : List Expr) :
    (Expr.mkAppN (.const c us) xs).getAppFn = .const c us := by
  rw [Expr.getAppFn_mkAppN]; rfl

theorem evalHeadArgs_res {env : Env} : ∀ (e : Expr) (fr : Frame) (h : Val) (args : List Val),
    Verify.Res env e → Ress env fr.slots → evalHeadArgs e fr = some (h, args) →
    h.Res env ∧ Ress env args := by
  have leaf : ∀ (e : Expr) (fr : Frame) (h : Val) (args : List Val), Verify.Res env e →
      Ress env fr.slots → (eval e fr).map (·, ([] : List Val)) = some (h, args) →
      h.Res env ∧ Ress env args := by
    intro e fr h args he hs hm
    rw [Option.map_eq_some_iff] at hm
    obtain ⟨v, hv, heq⟩ := hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨eval_res he hs hv, trivial⟩
  intro e
  induction e with
  | app f a ihf _ =>
    intro fr h args he hs hm
    rw [evalHeadArgs] at hm
    simp only [Verify.Res, Expr.constsResolve, Bool.and_eq_true] at he
    split at hm
    · rename_i hd as w hs' hw
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
      obtain ⟨h1, h2⟩ := ihf fr hd as he.1 hs hs'
      exact ⟨h1, h2.append (by rw [Ress]; exact ⟨eval_res he.2 hs hw, trivial⟩)⟩
    · exact nomatch hm
  | bvar _ => intro fr h args he hs hm; rw [evalHeadArgs] at hm; exact leaf _ fr h args he hs hm
  | fvar _ _ => intro fr h args he hs hm; rw [evalHeadArgs] at hm; exact leaf _ fr h args he hs hm
  | sort _ => intro fr h args he hs hm; rw [evalHeadArgs] at hm; exact leaf _ fr h args he hs hm
  | const _ _ => intro fr h args he hs hm; rw [evalHeadArgs] at hm; exact leaf _ fr h args he hs hm
  | lam _ _ => intro fr h args he hs hm; rw [evalHeadArgs] at hm; exact leaf _ fr h args he hs hm
  | forallE _ _ => intro fr h args he hs hm; rw [evalHeadArgs] at hm; exact leaf _ fr h args he hs hm
  | letE _ _ _ => intro fr h args he hs hm; rw [evalHeadArgs] at hm; exact leaf _ fr h args he hs hm
  | lit _ => intro fr h args he hs hm; rw [evalHeadArgs] at hm; exact leaf _ fr h args he hs hm
  | proj _ _ _ => intro fr h args he hs hm; rw [evalHeadArgs] at hm; exact leaf _ fr h args he hs hm

/-- The head and the arguments of a value, a thunk's read off its node WITHOUT reducing (the
head is evaluated, no β fires). -/
def Val.spine? : Val → Option (Val × List Val)
  | .thunk e inst slots => evalHeadArgs e ⟨inst, slots⟩
  | v => some v.headArgs

theorem Val.spine?_good {env : Env} {v h : Val} {args : List Val} (hv : v.GoodAt env d)
    (hs : v.spine? = some (h, args)) :
    v.rb = Expr.mkAppN h.rb (rbs args) ∧ h.GoodAt env d ∧ Goods env d args := by
  have other : ∀ w : Val, w.GoodAt env d → some w.headArgs = some (h, args) →
      w.rb = Expr.mkAppN h.rb (rbs args) ∧ h.GoodAt env d ∧ Goods env d args := by
    intro w hw hh
    have hh' := Option.some.inj hh
    exact ⟨Val.rb_of_headArgs hh', Val.headArgs_good hw hh'⟩
  cases v with
  | thunk e inst slots =>
    rw [Val.spine?] at hs
    have hwf := hv.wf
    have hres := hv.res
    have hbl := hv.below
    rw [Val.WF] at hwf
    rw [Val.Res] at hres
    rw [Val.Below] at hbl
    obtain ⟨h1, h2, h3⟩ := evalHeadArgs_rb e ⟨inst, slots⟩ h args ⟨hwf.2, hwf.1⟩ hs
    obtain ⟨h4, h5⟩ := evalHeadArgs_res e ⟨inst, slots⟩ h args hres.1 hres.2 hs
    obtain ⟨h6, h7⟩ := evalHeadArgs_below e ⟨inst, slots⟩ h args hbl.1 hbl.2 hs
    exact ⟨h1.symm, ⟨⟨h2.1, h2.2, h4⟩, h6⟩, Goods.of h3.1 h3.2 h5 h7⟩
  | dummy => exact other _ hv hs
  | sort _ => exact other _ hv hs
  | lit _ => exact other _ hv hs
  | const _ _ => exact other _ hv hs
  | var _ _ => exact other _ hv hs
  | lam _ _ _ _ => exact other _ hv hs
  | pi _ _ _ _ => exact other _ hv hs
  | app _ _ => exact other _ hv hs
  | proj _ _ _ => exact other _ hv hs

/-! ## Pairwise conversion (C2, C4) -/

/-- Pairwise conversion of two lists (`false` on a length mismatch or the first failing
pair). -/
def convAll (O : Oracle) : List Val → List Val → Option Bool
  | [], [] => some true
  | a :: as, b :: bs =>
    match O.conv a b with
    | none => none
    | some false => some false
    | some true => convAll O as bs
  | _, _ => some false

theorem convAll_sound {O : Oracle} {env : Env} {m : EnvModel V env} (hO : O.Sound m d)
    (φ : Name → Nat) : ∀ (as bs : List Val), Goods env d as → Goods env d bs →
    convAll O as bs = some true → DefEqListSem m.M φ d (rbs as) (rbs bs)
  | [], [], _, _, _ => DefEqList.nil_sound
  | a :: as, b :: bs, ha, hb, h => by
    rw [convAll] at h
    split at h
    · exact nomatch h
    · exact nomatch h
    · rename_i hc
      exact DefEqList.cons_sound
        (hO.conv (ha a List.mem_cons_self) (hb b List.mem_cons_self) hc φ)
        (convAll_sound hO φ as bs (fun x hx => ha x (List.mem_cons_of_mem _ hx))
          (fun x hx => hb x (List.mem_cons_of_mem _ hx)) h)
  | [], _ :: _, _, _, h => by simp [convAll] at h
  | _ :: _, [], _, _, h => by simp [convAll] at h

/-! ## The telescope walk (C3) -/

/-- The certified slot, from a check (`CertsF.cert_sound`, which reads of its two premises
exactly the check). -/
theorem CertsF.cert_chk {M : Name → List Nat → V} {φ : Name → Nat} {ty body arg : Expr}
    {rest : List Expr} (hc : ChkSem M φ d arg ty)
    (hrest : CertsFSem M φ d (body.instantiate1 arg) rest) :
    CertsFSem M φ d (.forallE ty body) (arg :: rest) := by
  intro hfT hargs σ hσT hσa hwT
  have hfarg := hargs arg List.mem_cons_self
  have hσarg := hσa arg List.mem_cons_self
  obtain ⟨hfty, hwb, hbb, hLb, hsty, hsb⟩ := Frame.binder (Or.inr rfl) hfT
  obtain ⟨hfbi, hsubbi⟩ := ConLeche.Model.Rules.Frame.inst hwb hbb hLb hfarg
  have hσbi : FvarsOk M φ σ (body.instantiate1 arg) := fun l hl =>
    (hsubbi l hl).elim (fun h => hσT l (hsb l h)) (hσarg l)
  rw [WD_forallE] at hwT
  obtain ⟨hwty, hIty, hwbody, -⟩ := hwT
  obtain ⟨hokA, hmemA⟩ := hc hfarg hfty σ hσarg (hσT.of_subset hsty) ⟨hwty, hIty⟩
  obtain ⟨hgrest, hfit⟩ := hrest hfbi (fun x hx => hargs x (List.mem_cons_of_mem arg hx)) σ hσbi
    (fun x hx => hσa x (List.mem_cons_of_mem arg hx))
    ((WD_inst0 hfarg.2.1 body hokA).mpr (hwbody _ hmemA))
  refine ⟨fun x hx => ?_, hmemA, hfit⟩
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact hokA
  · exact hgrest x hx'

/-- **Certificate C3 and the residual**: walk the constructor's type value along the major's
arguments; each argument checks, at the full grade, against the binder's domain; the type
value is a Π at each step WITHOUT reduction.  `some none`: a certificate failed. -/
def certWalk (O : Oracle) : Val → List Val → Option (Option Val)
  | ct, [] => some (some ct)
  | .pi ty b inst slots, a :: as =>
    match eval ty ⟨inst, slots⟩ with
    | none => none
    | some dom =>
      match O.check a dom with
      | none => none
      | some false => some none
      | some true =>
        match eval b (trimFor b ⟨inst, a :: slots⟩) with
        | none => none
        | some ct' => certWalk O ct' as
  | _, _ :: _ => some none

theorem certWalk_sound {O : Oracle} {env : Env} {m : EnvModel V env} (hO : O.Sound m d) :
    ∀ (as : List Val) (ct res : Val), ct.GoodAt env d → Goods env d as →
    certWalk O ct as = some (some res) →
    (∀ φ, CertsFSem m.M φ d ct.rb (rbs as)) ∧ piResidual ct.rb (rbs as) = some res.rb ∧
      res.GoodAt env d
  | [], ct, res, hct, _, h => by
    rw [certWalk] at h
    obtain rfl := Option.some.inj (Option.some.inj h)
    exact ⟨fun φ => CertsF.nil_sound, rfl, hct⟩
  | a :: as, ct, res, hct, has, h => by
    have ha := has a List.mem_cons_self
    have hrest : Goods env d as := fun x hx => has x (List.mem_cons_of_mem _ hx)
    unfold certWalk at h
    split at h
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
      · split at h
        · exact nomatch h
        · rename_i dom hdom
          have hfty : (Frame.mk inst slots).WF ty :=
            ⟨hwf.2, hwf.1.mono fun i hi => by simp [Expr.hasLooseBVar, hi]⟩
          have hFtb : ty.hasFvar = false ∧ b.hasFvar = false := by
            have := hbl.1
            simp only [Expr.hasFvar, Bool.or_eq_false_iff] at this; exact this
          obtain ⟨hdrb, hdG⟩ := eval_good hfty hrty.1 hFtb.1 hres.2 hbl.2 hdom
          split at h
          · exact nomatch h
          · exact nomatch h
          · rename_i hconv
            have hrowC := hO.check ha hdG hconv
            split at h
            · exact nomatch h
            · rename_i ct' hct'
              have hfb : (Frame.mk inst (a :: slots)).WF b :=
                ⟨by rw [WFs]; exact ⟨ha.wf, hwf.2⟩,
                  Covers.cons (fun i hi => by simp [Expr.hasLooseBVar, hi]) hwf.1 ha.nd⟩
              obtain ⟨hcrb, hcG⟩ := evalTrim_good hfb hrty.2 hFtb.2
                (by rw [Ress]; exact ⟨ha.res, hres.2⟩) (by rw [Belows]; exact ⟨ha.below, hbl.2⟩) hct'
              obtain ⟨ih1, ih2, ih3⟩ := certWalk_sound hO as ct' res hcG hrest h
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
    · exact nomatch h

/-! ## The comparands of a firing rule (C1, C2) -/

/-- The comparand levels of a firing rule (`recFireComparands`' first component, which reads
no argument). -/
def fireLevels (rl : RecRule) (lps : List Name) (us : List Level) (cvjLps : List Name) :
    List Level :=
  (recFireComparands rl 0 lps us cvjLps [] 0).1

theorem fireLevels_eq (rl : RecRule) (cnP : Nat) (lps : List Name) (us : List Level)
    (cvjLps : List Name) (args : List Expr) (rP : Nat) :
    (recFireComparands rl cnP lps us cvjLps args rP).1 = fireLevels rl lps us cvjLps := by
  unfold fireLevels recFireComparands
  cases rl.fire <;> rfl

/-- Evaluate a list of nodes under one frame, each under the frame trimmed for it (the
program builds one frame per node: `fr_build`, `12_red.pk:609`). -/
def evalList : List Expr → Frame → Option (List Val)
  | [], _ => some []
  | p :: ps, fr =>
    match eval p (trimFor p fr), evalList ps fr with
    | some v, some vs => some (v :: vs)
    | _, _ => none

theorem evalList_good {env : Env} {fr : Frame} (hs : WFs fr.slots) (hr : Ress env fr.slots)
    (hb : Belows d fr.slots) :
    ∀ (ps : List Expr) (vs : List Val),
    (∀ p ∈ ps, Covers p fr.slots ∧ Verify.Res env p ∧ p.hasFvar = false) →
    evalList ps fr = some vs → rbs vs = ps.map fr.rb ∧ Goods env d vs
  | [], vs, _, h => by
    rw [evalList] at h
    obtain rfl := Option.some.inj h
    exact ⟨rfl, Goods.nil⟩
  | p :: ps, vs, hp, h => by
    rw [evalList] at h
    split at h
    · rename_i v ws hv hws
      obtain rfl := Option.some.inj h
      obtain ⟨h1, h2⟩ := evalTrim_good ⟨hs, (hp p List.mem_cons_self).1⟩
        (hp p List.mem_cons_self).2.1 (hp p List.mem_cons_self).2.2 hr hb hv
      obtain ⟨h3, h4⟩ := evalList_good hs hr hb ps ws (fun q hq => hp q (List.mem_cons_of_mem _ hq)) hws
      exact ⟨by rw [rbs, h1, h3]; rfl, Goods.cons h2 h4⟩
    · exact nomatch h

/-- The comparand parameter values of a firing rule: at a nested rule the stored pins under
the frame of the recursor's rule-prefix arguments (there must be as many as the constructor
has parameters), otherwise the recursor's leading arguments (declined when there are fewer of
them than parameters: `12_red.pk:616`).  `args` is the recursor's spine up to the major. -/
def fireParams (rl : RecRule) (cnP : Nat) (inst : Inst) (args : List Val) (rP : Nat) :
    Option (Option (List Val)) :=
  match rl.fire with
  | .nested _ pins =>
    if pins.length ≠ cnP then some none
    else (evalList pins ⟨inst, (args.take rP).reverse⟩).map some
  | _ => if args.length < cnP then some none else some (some (args.take cnP))

theorem fireParams_sound {env : Env} {rl : RecRule} {cnP : Nat} {lps : List Name}
    {us : List Level} {args : List Val} {rP : Nat} {ps : List Val} (cvjLps : List Name)
    (hus : us.length = lps.length) (hargs : Goods env d args) (hrP : rP ≤ args.length)
    (hpins : ∀ lvls pins, rl.fire = .nested lvls pins →
      ∀ pin ∈ pins, Verify.Res env pin ∧ pin.looseBVarsBounded rP = true ∧ pin.hasFvar = false)
    (h : fireParams rl cnP (Inst.mk' lps us) args rP = some (some ps)) :
    rbs ps = (recFireComparands rl cnP lps us cvjLps (rbs args) rP).2 ∧ Goods env d ps := by
  unfold fireParams at h
  unfold recFireComparands
  split at h
  · rename_i lvls pins hfire
    rw [hfire]
    split at h
    · exact nomatch h
    · rw [Option.map_eq_some_iff] at h
      obtain ⟨vs, hvs, heq⟩ := h
      obtain rfl := Option.some.inj heq
      have htk : Goods env d (args.take rP).reverse := (hargs.take rP).reverse
      have hlen : (args.take rP).reverse.length = rP := by simp; omega
      obtain ⟨h1, h2⟩ := evalList_good (fr := ⟨Inst.mk' lps us, (args.take rP).reverse⟩)
        htk.wfs htk.ress htk.belows pins vs (fun p hp =>
          ⟨Covers.of_bounded (hpins lvls pins hfire p hp).2.1 (by rw [hlen]; exact Nat.le_refl _)
            htk.nd, (hpins lvls pins hfire p hp).1, (hpins lvls pins hfire p hp).2.2⟩) hvs
      refine ⟨?_, h2⟩
      rw [h1]
      refine List.map_congr_left fun p _ => ?_
      show clos p (Inst.mk' lps us) (rbs (args.take rP).reverse) = _
      rw [clos, Inst.mk'_inst _ hus, rbs_reverse,
        ConLeche.instantiateList_reverse_eq_instSpine, rbs_length, List.length_take,
        Nat.min_eq_left hrP, rbs_eq_map, rbs_eq_map, List.map_take]
  · rename_i hnn
    split at h
    · exact nomatch h
    have hps : ps = args.take cnP := (Option.some.inj (Option.some.inj h)).symm
    subst hps
    refine ⟨?_, hargs.take cnP⟩
    have : rbs (args.take cnP) = (rbs args).take cnP := by rw [rbs_eq_map, rbs_eq_map, List.map_take]
    rw [this]
    split
    · rename_i lvls pins hfire
      exact absurd hfire (hnn lvls pins)
    · rfl
    · rfl

/-! ## The certificates of case 3 -/

/-- **Certificates C1–C4** of ι at a family that may be a proposition.  `args` is the
recursor's spine up to the major, `margs` the major's arguments, `usj` its levels. -/
def iotaCerts (O : Oracle) (rl : RecRule) (cv : ConstantVal) (mI rP : Nat) (us : List Level)
    (cvj : ConstantVal) (cnP : Nat) (usj : List Level) (args margs : List Val) : Option Bool :=
  if Level.isEquivList usj (fireLevels rl cv.levelParams us cvj.levelParams) = false ∨
      usj.length ≠ cvj.levelParams.length then some false
  else
    match fireParams rl cnP (Inst.mk' cv.levelParams us) args rP with
    | none => none
    | some none => some false
    | some (some ps) =>
      match convAll O (margs.take cnP) ps with
      | none => none
      | some false => some false
      | some true =>
        match eval cvj.type (Frame.root (Inst.mk' cvj.levelParams usj)) with
        | none => none
        | some ct =>
          match certWalk O ct margs with
          | none => none
          | some none => some false
          | some (some res) =>
            if mI = rP then some true
            else
              match res.spine? with
              | none => none
              | some (.const _ _, rargs) => convAll O (rargs.drop cnP) ((args.take mI).drop rP)
              | some _ => some false

theorem iotaCerts_sound {O : Oracle} {env : Env} {m : EnvModel V env} (hO : O.Sound m d)
    {rl : RecRule} {cv : ConstantVal} {mI rP : Nat} {us : List Level} {cvj : ConstantVal}
    {cnP cnF : Nat} {cj cT : Name} {usj : List Level} {args margs : List Val}
    (hctor : env.find? cj = some (.ctorInfo cvj cnP cnF cT))
    (hus : us.length = cv.levelParams.length) (hargs : Goods env d args) (hrP : rP ≤ args.length)
    (hm : Goods env d margs)
    (hpins : ∀ lvls pins, rl.fire = .nested lvls pins →
      ∀ pin ∈ pins, Verify.Res env pin ∧ pin.looseBVarsBounded rP = true ∧ pin.hasFvar = false)
    (h : iotaCerts O rl cv mI rP us cvj cnP usj args margs = some true) :
    Level.isEquivList usj (fireLevels rl cv.levelParams us cvj.levelParams) = true ∧
    (∀ φ, DefEqListSem m.M φ d ((rbs margs).take cnP)
      (recFireComparands rl cnP cv.levelParams us cvj.levelParams (rbs args) rP).2) ∧
    (∀ φ, CertsFSem m.M φ d (cvj.type.instantiateLevelParams cvj.levelParams usj)
      (rbs margs)) ∧
    ∃ residual, piResidual (cvj.type.instantiateLevelParams cvj.levelParams usj) (rbs margs) =
        some residual ∧
      (mI ≠ rP → ∀ φ, DefEqListSem m.M φ d (residual.getAppArgs.drop cnP)
        (((rbs args).take mI).drop rP)) := by
  unfold iotaCerts at h
  split at h
  · exact nomatch h
  rename_i hc1
  have hlv : Level.isEquivList usj (fireLevels rl cv.levelParams us cvj.levelParams) = true := by
    cases hb : Level.isEquivList usj (fireLevels rl cv.levelParams us cvj.levelParams) with
    | true => rfl
    | false => exact absurd (Or.inl hb) hc1
  have husj : usj.length = cvj.levelParams.length := Classical.byContradiction fun hne =>
    hc1 (Or.inr hne)
  split at h
  · exact nomatch h
  · exact nomatch h
  rename_i ps hps
  obtain ⟨hpsrb, hpsG⟩ := fireParams_sound cvj.levelParams hus hargs hrP hpins hps
  split at h
  · exact nomatch h
  · exact nomatch h
  rename_i hconv
  have hC2 := fun φ => convAll_sound hO φ _ _ (hm.take cnP) hpsG hconv
  split at h
  · exact nomatch h
  rename_i ct hct
  obtain ⟨htF, -, htres, hcl, -, -⟩ := m.wf.consts _ (Env.find?_mem hctor)
  obtain ⟨hctrb, hctG⟩ := eval_good (fr := Frame.root (Inst.mk' cvj.levelParams usj))
    ⟨trivial, Covers.of_closed hcl _⟩ htres htF trivial trivial hct
  have hctrb' : ct.rb = cvj.type.instantiateLevelParams cvj.levelParams usj := by
    rw [hctrb]
    show clos cvj.type (Inst.mk' cvj.levelParams usj) (rbs []) = _
    rw [clos, rbs, Expr.instantiateList_nil, Inst.mk'_inst _ husj]
  split at h
  · exact nomatch h
  · exact nomatch h
  rename_i res hwalk
  obtain ⟨hC3, hresid, hresG⟩ := certWalk_sound hO margs ct res hctG hm hwalk
  rw [hctrb'] at hC3 hresid
  refine ⟨hlv, fun φ => ?_, hC3, res.rb, hresid, fun hne φ => ?_⟩
  · have := hC2 φ
    rwa [hpsrb, show rbs (margs.take cnP) = (rbs margs).take cnP by
      rw [rbs_eq_map, rbs_eq_map, List.map_take]] at this
  · split at h
    · rename_i heq; exact absurd heq hne
    split at h
    · exact nomatch h
    · rename_i cT' usT rargs hsp
      obtain ⟨hrb, -, hrG⟩ := Val.spine?_good hresG hsp
      have := convAll_sound hO φ _ _ (hrG.drop cnP) ((hargs.take mI).drop rP) h
      rw [hrb, show (Val.const cT' usT).rb = .const cT' usT from rfl, getAppArgs_const_spine]
      rwa [show rbs (rargs.drop cnP) = (rbs rargs).drop cnP by
          rw [rbs_eq_map, rbs_eq_map, List.map_drop],
        show rbs ((args.take mI).drop rP) = ((rbs args).take mI).drop rP by
          rw [rbs_eq_map, rbs_eq_map, List.map_drop, List.map_take]] at this
    · exact nomatch h

/-! ## The ι step -/

/-- **ι** on the spine `all` of the recursor `c` at the levels `us`: prepare the major (`prep`
is `prepare_major`), find the rule of its constructor, check the arities, run the case split
and (case 3) the certificates, and evaluate the rule's body under the frame of the recursor's
rule-prefix arguments and the constructor's fields. -/
def iotaFire (O : Oracle) (env : Env) (prep : Val → Option Val) (c : Name) (us : List Level)
    (all : List Val) : Option (Option (Val × List Val)) :=
  match env.find? c with
  | some (.recInfo cv mI rP isK rules) =>
    if us.length ≠ cv.levelParams.length ∨ (Expr.peelPis (mI + 1) cv.type).isSome = false then
      some none
    else
      match all[mI]? with
      | none => some none
      | some major0 =>
        match prep major0 with
        | none => none
        | some major =>
          match major.headArgs with
          | (.const cj usj, margs) =>
            match env.find? cj, rules.find? (fun r' => r'.ctor == cj) with
            | some (.ctorInfo cvj cnP _ cT), some rl =>
              if margs.length ≠ cnP + rl.nfields then some none
              else
                match O.case3 isK cT (fireLevels rl cv.levelParams us cvj.levelParams) with
                | none => none
                | some c3 =>
                  match (if c3 then iotaCerts O rl cv mI rP us cvj cnP usj (all.take (mI + 1)) margs
                    else some true) with
                  | none => none
                  | some false => some none
                  | some true =>
                    let body := rl.rhs.lamBody (rP + rl.nfields)
                    (eval body (trimFor body ⟨Inst.mk' cv.levelParams us,
                      (all.take rP ++ margs.drop cnP).reverse⟩)).map
                      fun r => some (r, all.drop (mI + 1))
            | _, _ => some none
          | _ => some none
  | _ => some none

/-- **ι is sound**: the recursor's spine reduces to the rule body's value applied to the
arguments beyond the major (`Red.iota_sound`, then head congruence). -/
theorem iotaFire_sound {O : Oracle} {env : Env} (m : EnvModel V env) (hO : O.Sound m d)
    {prep : Val → Option Val} {c : Name} {us : List Level} {all : List Val} {r : Val}
    {rest : List Val} (hall : Goods env d all)
    (hprep : ∀ x y, x.GoodAt env d → prep x = some y → RedAt m.M d x.rb y.rb ∧ y.GoodAt env d)
    (h : iotaFire O env prep c us all = some (some (r, rest))) :
    RedAt m.M d (Expr.mkAppN (.const c us) (rbs all)) (Expr.mkAppN r.rb (rbs rest)) ∧
      r.GoodAt env d ∧ Goods env d rest := by
  unfold iotaFire at h
  split at h
  case h_2 => exact nomatch h
  rename_i cv mI rP isK rules hrec
  split at h
  · exact nomatch h
  rename_i hg1
  have hus : us.length = cv.levelParams.length := Classical.byContradiction fun hne =>
    hg1 (Or.inl hne)
  have hpeel : (Expr.peelPis (mI + 1) cv.type).isSome = true := by
    cases hb : (Expr.peelPis (mI + 1) cv.type).isSome with
    | true => rfl
    | false => exact absurd (Or.inr hb) hg1
  split at h
  · exact nomatch h
  rename_i major0 hmaj0
  have hmI : mI < all.length := (List.getElem?_eq_some_iff.mp hmaj0).1
  split at h
  · exact nomatch h
  rename_i major hmajor
  obtain ⟨hmrow, hmG⟩ := hprep major0 major (hall major0 (List.mem_of_getElem? hmaj0)) hmajor
  split at h
  case h_2 => exact nomatch h
  rename_i cj usj margs hha
  obtain ⟨-, hmargs⟩ := Val.headArgs_good hmG hha
  have hmrb : major.rb = Expr.mkAppN (.const cj usj) (rbs margs) := Val.rb_of_headArgs hha
  split at h
  case h_2 => exact nomatch h
  rename_i cvj cnP cnF cT rl hctor hrule
  split at h
  · exact nomatch h
  rename_i hmlen
  have hmlen : margs.length = cnP + rl.nfields := Classical.byContradiction hmlen
  split at h
  · exact nomatch h
  rename_i c3 hc3
  split at h
  · exact nomatch h
  · exact nomatch h
  rename_i hcerts
  dsimp only at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨r', hr', heq⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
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
  -- the reduct
  have hvs : Goods env d (all.take rP ++ margs.drop cnP).reverse :=
    ((hall.take rP).append (hmargs.drop cnP)).reverse
  have hvlen : (all.take rP ++ margs.drop cnP).reverse.length = rP + rl.nfields := by
    simp; omega
  have hbody : rl.rhs.lamBody (rP + rl.nfields) = b := ConLeche.Expr.lamBody_of_stripLams hs
  rw [hbody] at hr'
  have hfr : (Frame.mk (Inst.mk' cv.levelParams us) (all.take rP ++ margs.drop cnP).reverse).WF b := by
    refine ⟨hvs.wfs, ?_⟩
    have := Covers.stripLams (env := []) (xs := (all.take rP ++ margs.drop cnP).reverse)
      (by rw [hvlen]; exact hs) (Covers.of_closed hrhscl _) hvs.nd
    rwa [List.append_nil] at this
  obtain ⟨hrrb, hrG⟩ := evalTrim_good hfr (res_stripLams _ _ hs hrhsres)
    (hasFvar_stripLams _ _ hs hrhsF) hvs.ress hvs.belows hr'
  refine ⟨?_, hrG, hall.drop _⟩
  -- the redex: the recursor applied to exactly its telescope
  have hsplit : rbs all = rbs (all.take (mI + 1)) ++ rbs (all.drop (mI + 1)) := by
    rw [← rbs_append, List.take_append_drop]
  rw [hsplit, mkAppN_append]
  refine RedAt.spine ?_ _
  have hargsG : Goods env d (all.take (mI + 1)) := hall.take _
  have htklen : (all.take (mI + 1)).length = mI + 1 := by rw [List.length_take]; omega
  have hcertsAll : c3 = true →
      iotaCerts O rl cv mI rP us cvj cnP usj (all.take (mI + 1)) margs = some true := by
    intro h3; rw [h3] at hcerts; exact hcerts
  have hC := fun h3 => iotaCerts_sound hO hctor hus hargsG (by rw [htklen]; omega) hmargs hpins
    (hcertsAll h3)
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
      | false => exact hO.case3 hctor hc3 φ)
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

#print axioms NM.iotaFire_sound
