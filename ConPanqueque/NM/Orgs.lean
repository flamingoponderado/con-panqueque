import ConPanqueque.NM.InferRules

/-!
# NM/Orgs: the origins an evaluation produces (PROOF-ARCH §20.1)

The prototype records, at every `eval` that builds an application value eagerly (an `ev` miss
at a strict application node), the pair (node, trimmed frame) as the ORIGIN of the value.
`eval` is a pure function in L1; `orgsOf e fr` is the pure list of the origins `eval e fr`
produces, in evaluation order: one entry per strict application node met, nested ones
included (inside the arguments and inside projection subjects; the spine of a strict
application is ONE evaluation and gives one entry).

The only claim about an entry is that its thunk `THUNK(node, frame)` is good wherever the
frame evaluated is (`orgsOf_good`): that is the row of the origin table (`OrgRowS`).  That the
value is the evaluation of the node is NOT claimed: the readers re-evaluate.

`EvOk env d e fr`: the side conditions under which `eval e fr` is called anywhere in the
machine.  `orgsCore`, `orgsBeta`, `orgsDelta`: the origins of the evaluations of one
`whnf_core` step (ζ, the force of a thunk over an application), of β, of δ.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules

/-- An origin entry: the value, the node, the node's trimmed frame. -/
abbrev OrgE := Val × Expr × Inst × List Val

mutual
/-- **The origins `eval e fr` produces**, in evaluation order. -/
def orgsOf : Expr → Frame → List OrgE
  | .proj _ _ e, fr => orgsOf e fr
  | .app f a, fr =>
    if strictHead f.getAppFn (trimFor (.app f a) fr) then
      orgsSp f (trimFor (.app f a) fr) ++ orgsOf a (trimFor (.app f a) fr) ++
        (match eval (.app f a) fr with
        | some v => [(v, .app f a, (trimFor (.app f a) fr).inst, (trimFor (.app f a) fr).slots)]
        | none => [])
    else []
  | .bvar _, _ => []
  | .fvar _ _, _ => []
  | .sort _, _ => []
  | .const _ _, _ => []
  | .lit _, _ => []
  | .lam _ _, _ => []
  | .forallE _ _, _ => []
  | .letE _ _ _, _ => []
/-- The origins `evalSp e fr` produces. -/
def orgsSp : Expr → Frame → List OrgE
  | .app f a, fr => orgsSp f fr ++ orgsOf a fr
  | .proj _ _ e, fr => orgsOf e fr
  | .bvar _, _ => []
  | .fvar _ _, _ => []
  | .sort _, _ => []
  | .const _ _, _ => []
  | .lit _, _ => []
  | .lam _ _, _ => []
  | .forallE _ _, _ => []
  | .letE _ _ _, _ => []
end

/-- The origins `evalHeadArgs e fr` produces (`force_app`: the arguments and the head). -/
def orgsHA : Expr → Frame → List OrgE
  | .app f a, fr => orgsHA f fr ++ orgsOf a fr
  | .bvar _, _ => []
  | .fvar _ _, _ => []
  | .sort _, _ => []
  | .const _ _, _ => []
  | .lit _, _ => []
  | .lam _ _, _ => []
  | .forallE _ _, _ => []
  | .letE _ _ _, _ => []
  | .proj _ _ e, fr => orgsOf e fr

variable {env : Env} {d : Nat}

/-- **The side conditions of an evaluation** at a depth: the frame is well formed for the node
and resolves, the node resolves and has no free variable, the frame is in scope. -/
structure EvOk (env : Env) (d : Nat) (e : Expr) (fr : Frame) : Prop where
  wf : fr.WF e
  res : Verify.Res env e
  nf : e.hasFvar = false
  ress : Ress env fr.slots
  belows : Belows d fr.slots

/-- The row of an origin entry at a depth: its thunk is good there. -/
def OrgGood (env : Env) (d : Nat) (p : OrgE) : Prop :=
  (Val.thunk p.2.1 p.2.2.1 p.2.2.2).GoodAt env d

theorem EvOk.trim {e : Expr} {fr : Frame} (h : EvOk env d e fr) : EvOk env d e (trimFor e fr) :=
  ⟨trimFor_WF h.wf, h.res, h.nf, Ress_trimGo h.ress, Belows_trimGo h.belows⟩

theorem EvOk.mono {e : Expr} {fr : Frame} {d' : Nat} (h : EvOk env d e fr) (hd : d ≤ d') :
    EvOk env d' e fr :=
  ⟨h.wf, h.res, h.nf, h.ress, Belows.mono hd _ h.belows⟩

theorem EvOk.thunk {e : Expr} {fr : Frame} (h : EvOk env d e fr) :
    (Val.thunk e fr.inst fr.slots).GoodAt env d := by
  refine ⟨⟨?_, rfl, ?_⟩, ?_⟩
  · rw [Val.WF]; exact ⟨h.wf.covers, h.wf.slots⟩
  · rw [Val.Res]; exact ⟨h.res, h.ress⟩
  · rw [Val.Below]; exact ⟨h.nf, h.belows⟩

theorem EvOk.of_thunk {e : Expr} {i : Inst} {s : List Val}
    (h : (Val.thunk e i s).GoodAt env d) : EvOk env d e ⟨i, s⟩ := by
  have hwf := h.wf
  have hres := h.res
  have hbl := h.below
  rw [Val.WF] at hwf
  rw [Val.Res] at hres
  rw [Val.Below] at hbl
  exact ⟨⟨hwf.2, hwf.1⟩, hres.1, hbl.1, hres.2, hbl.2⟩

theorem EvOk.appFn {f a : Expr} {fr : Frame} (h : EvOk env d (.app f a) fr) : EvOk env d f fr := by
  have hr := h.res
  simp only [Verify.Res, Expr.constsResolve, Bool.and_eq_true] at hr
  have hF := h.nf
  simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hF
  exact ⟨⟨h.wf.slots, h.wf.covers.app.1⟩, hr.1, hF.1, h.ress, h.belows⟩

theorem EvOk.appArg {f a : Expr} {fr : Frame} (h : EvOk env d (.app f a) fr) : EvOk env d a fr := by
  have hr := h.res
  simp only [Verify.Res, Expr.constsResolve, Bool.and_eq_true] at hr
  have hF := h.nf
  simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hF
  exact ⟨⟨h.wf.slots, h.wf.covers.app.2⟩, hr.2, hF.2, h.ress, h.belows⟩

theorem EvOk.proj {s : Name} {j : Nat} {e : Expr} {fr : Frame} (h : EvOk env d (.proj s j e) fr) :
    EvOk env d e fr := by
  have hr := h.res
  simp only [Verify.Res, Expr.constsResolve, Bool.and_eq_true] at hr
  have hF := h.nf
  simp only [Expr.hasFvar] at hF
  exact ⟨⟨h.wf.slots, h.wf.covers.proj⟩, hr.2, hF, h.ress, h.belows⟩

theorem EvOk.letVal {ty v b : Expr} {fr : Frame} (h : EvOk env d (.letE ty v b) fr) :
    EvOk env d v fr := by
  have hr := h.res
  simp only [Verify.Res, Expr.constsResolve, Bool.and_eq_true] at hr
  have hF := h.nf
  simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hF
  exact ⟨⟨h.wf.slots, h.wf.covers.letVal⟩, hr.1.2, hF.1.2, h.ress, h.belows⟩

theorem EvOk.letTy {ty v b : Expr} {fr : Frame} (h : EvOk env d (.letE ty v b) fr) :
    EvOk env d ty fr := by
  have hr := h.res
  simp only [Verify.Res, Expr.constsResolve, Bool.and_eq_true] at hr
  have hF := h.nf
  simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hF
  exact ⟨⟨h.wf.slots, h.wf.covers.mono fun i hi => by simp [Expr.hasLooseBVar, hi]⟩, hr.1.1,
    hF.1.1, h.ress, h.belows⟩

theorem EvOk.letBody {ty v b : Expr} {fr : Frame} (h : EvOk env d (.letE ty v b) fr) {x : Val}
    (hx : x.GoodAt env d) : EvOk env d b ⟨fr.inst, x :: fr.slots⟩ := by
  have hr := h.res
  simp only [Verify.Res, Expr.constsResolve, Bool.and_eq_true] at hr
  have hF := h.nf
  simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hF
  exact ⟨⟨by rw [WFs]; exact ⟨hx.wf, h.wf.slots⟩, h.wf.covers.letBody hx.nd⟩, hr.2, hF.2,
    by rw [Ress]; exact ⟨hx.res, h.ress⟩, by rw [Belows]; exact ⟨hx.below, h.belows⟩⟩

/-- **The origins of an evaluation are good where the evaluation is.** -/
theorem orgs_good : ∀ (e : Expr) (fr : Frame), EvOk env d e fr →
    (∀ p ∈ orgsOf e fr, OrgGood env d p) ∧ (∀ p ∈ orgsSp e fr, OrgGood env d p) := by
  intro e
  induction e with
  | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ _ =>
    intro fr _
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · rw [orgsOf] at hp; exact nomatch hp
    · rw [orgsSp] at hp; exact nomatch hp
  | proj s j e ih =>
    intro fr h
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · rw [orgsOf] at hp; exact (ih fr h.proj).1 p hp
    · rw [orgsSp] at hp; exact (ih fr h.proj).1 p hp
  | app f a ihf iha =>
    intro fr h
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · rw [orgsOf] at hp
      split at hp
      · have ht := h.trim
        rcases List.mem_append.mp hp with hp | hp
        · rcases List.mem_append.mp hp with hp | hp
          · exact (ihf _ ht.appFn).2 p hp
          · exact (iha _ ht.appArg).1 p hp
        · split at hp
          · obtain rfl := List.mem_singleton.mp hp
            exact ht.thunk
          · exact nomatch hp
      · exact nomatch hp
    · rw [orgsSp] at hp
      rcases List.mem_append.mp hp with hp | hp
      · exact (ihf fr h.appFn).2 p hp
      · exact (iha fr h.appArg).1 p hp

theorem orgsOf_good {e : Expr} {fr : Frame} (h : EvOk env d e fr) :
    ∀ p ∈ orgsOf e fr, OrgGood env d p := (orgs_good e fr h).1

theorem orgsHA_good : ∀ (e : Expr) (fr : Frame), EvOk env d e fr →
    ∀ p ∈ orgsHA e fr, OrgGood env d p := by
  intro e
  induction e with
  | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ _ =>
    intro fr _ p hp
    rw [orgsHA] at hp; exact nomatch hp
  | proj s j e _ =>
    intro fr h p hp
    rw [orgsHA] at hp; exact orgsOf_good h.proj p hp
  | app f a ihf _ =>
    intro fr h p hp
    rw [orgsHA] at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact ihf fr h.appFn p hp
    · exact orgsOf_good h.appArg p hp

/-! ## The evaluations of the weak-head machine -/

/-- The body of a binder closure under an argument (the frame before trimming). -/
theorem Clo.evOk {ty b : Expr} {slots : List Val} (h : Clo env d ty b slots) {inst : Inst}
    {x : Val} (hx : x.GoodAt env d) : EvOk env d b ⟨inst, x :: slots⟩ :=
  ⟨⟨by rw [WFs]; exact ⟨hx.wf, h.wfs⟩, h.cb x hx.nd⟩, h.rb, h.fb,
    by rw [Ress]; exact ⟨hx.res, h.ress⟩, by rw [Belows]; exact ⟨hx.below, h.belows⟩⟩

/-- The domain of a binder closure. -/
theorem Clo.evOkDom {ty b : Expr} {slots : List Val} (h : Clo env d ty b slots) {inst : Inst} :
    EvOk env d ty ⟨inst, slots⟩ :=
  ⟨⟨h.wfs, h.cty⟩, h.rty, h.fty, h.ress, h.belows⟩

/-- The body of a λ-closure under its canonical variable. -/
theorem lam_body_evOk {ty b : Expr} {inst : Inst} {slots : List Val} {dom : Val}
    (hG : (Val.lam ty b inst slots).GoodAt env d) (hdom : eval ty ⟨inst, slots⟩ = some dom) :
    EvOk env (vds slots + 1) b ⟨inst, fresh (vds slots) dom :: slots⟩ := by
  have hvl : (Val.lam ty b inst slots).GoodAt env (vds slots) := by
    have := hG.at_vd; rwa [Val.vd] at this
  have hc := Clo.of_lam hvl
  obtain ⟨-, hdG⟩ := hc.dom hdom
  exact (hc.mono (Nat.le_succ _)).evOk (fresh_good hdG)

/-- The origins of the evaluations of one `whnf_core` step at a thunk: ζ evaluates the value
and the body; a thunk over an application evaluates its head and arguments. -/
def orgsCore : Val → List OrgE
  | .thunk (.letE _ x b) inst slots =>
    match eval x ⟨inst, slots⟩ with
    | some xv => orgsOf x ⟨inst, slots⟩ ++ orgsOf b (trimFor b ⟨inst, xv :: slots⟩)
    | none => []
  | .thunk e inst slots => orgsHA e ⟨inst, slots⟩
  | _ => []

theorem orgsCore_good {v : Val} (hv : v.GoodAt env d) : ∀ p ∈ orgsCore v, OrgGood env d p := by
  intro p hp
  unfold orgsCore at hp
  split at hp
  · rename_i ty x b inst slots
    have h := EvOk.of_thunk hv
    split at hp
    · rename_i xv hx
      rcases List.mem_append.mp hp with hp | hp
      · exact orgsOf_good h.letVal p hp
      · have hxG := (eval_good h.letVal.wf h.letVal.res h.letVal.nf h.ress h.belows hx).2
        exact orgsOf_good (h.letBody hxG).trim p hp
    · exact nomatch hp
  · exact orgsHA_good _ _ (EvOk.of_thunk hv) p hp
  · exact nomatch hp

/-- The frame the β step evaluates the body reached in (before trimming). -/
theorem beta_evOk {ty b : Expr} {inst : Inst} {slots : List Val} {a : Val} {rest : List Val}
    (hf : (Val.lam ty b inst slots).GoodAt env d) (ha : a.GoodAt env d)
    (hr : Goods env d rest) :
    EvOk env d (betaTarget b rest.length).2
      ⟨inst, (rest.take (betaTarget b rest.length).1).reverse ++ a :: slots⟩ := by
  have hwf := hf.wf
  have hres := hf.res
  have hbl := hf.below
  rw [Val.WF] at hwf
  rw [Val.Res] at hres
  rw [Val.Below] at hbl
  obtain ⟨hcov, henv⟩ := hwf
  obtain ⟨hj, bs, hs⟩ := betaTarget_spec b rest.length
  generalize betaTarget b rest.length = t at hj hs ⊢
  obtain ⟨j, b'⟩ := t
  dsimp only at hj hs ⊢
  let xs : List Val := a :: rest.take j
  have hxl : xs.length = j + 1 := by simp [xs]; omega
  have hslots : (rest.take j).reverse ++ a :: slots = xs.reverse ++ slots := by simp [xs]
  have hmem : ∀ x ∈ xs.reverse ++ slots, x = a ∨ x ∈ rest ∨ x ∈ slots := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · rcases List.mem_cons.mp (List.mem_reverse.mp h) with rfl | h
      · exact .inl rfl
      · exact .inr (.inl (List.mem_of_mem_take h))
    · exact .inr (.inr h)
  have hxs : WFs xs := by
    rw [WFs_iff]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha.wf
    · exact (hr x (List.mem_of_mem_take hx)).wf
  have hxd : ∀ x ∈ xs, x.isDummy = false := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha.nd
    · exact (hr x (List.mem_of_mem_take hx)).nd
  have hstrip : (Expr.lam ty b).stripLams xs.reverse.length = some (ty :: bs, b') := by
    rw [List.length_reverse, hxl]; simp only [Expr.stripLams, hs, Option.map_some]
  have hfr : (Frame.mk inst (xs.reverse ++ slots)).WF b' :=
    ⟨(WFs_iff.mpr fun x hx => WFs_iff.mp hxs x (List.mem_reverse.mp hx)).append henv,
      Covers.stripLams hstrip hcov fun x hx => hxd x (List.mem_reverse.mp hx)⟩
  rw [hslots]
  have hb : Verify.Res env b := by
    have := hres.1
    simp only [Verify.Res, Expr.constsResolve, Bool.and_eq_true] at this; exact this.2
  have hFb : b.hasFvar = false := by
    have := hbl.1; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at this; exact this.2
  have hRs : Ress env (xs.reverse ++ slots) := Ress_iff.mpr fun x hx => by
    rcases hmem x hx with rfl | h | h
    · exact ha.res
    · exact (hr x h).res
    · exact Ress_iff.mp hres.2 x h
  have hBs : Belows d (xs.reverse ++ slots) := Belows_iff.mpr fun x hx => by
    rcases hmem x hx with rfl | h | h
    · exact ha.below
    · exact (hr x h).below
    · exact Belows_iff.mp hbl.2 x h
  exact ⟨hfr, res_stripLams _ b hs hb, hasFvar_stripLams _ _ hs hFb, hRs, hBs⟩

/-- The origins of the β step's evaluation. -/
def orgsBeta (f a : Val) (rest : List Val) : List OrgE :=
  match f with
  | .lam _ b inst slots =>
    orgsOf (betaTarget b rest.length).2 (trimFor (betaTarget b rest.length).2
      ⟨inst, (rest.take (betaTarget b rest.length).1).reverse ++ a :: slots⟩)
  | _ => []

theorem orgsBeta_good {f a : Val} {rest : List Val} (hf : f.GoodAt env d) (ha : a.GoodAt env d)
    (hr : Goods env d rest) : ∀ p ∈ orgsBeta f a rest, OrgGood env d p := by
  intro p hp
  unfold orgsBeta at hp
  split at hp
  · exact orgsOf_good (beta_evOk hf ha hr).trim p hp
  · exact nomatch hp

/-- The origins of the δ step's evaluation (the stored value under the root frame). -/
def orgsDelta (env : Env) (v : Val) : List OrgE :=
  match v.headArgs with
  | (.const c us, _) =>
    match env.find? c with
    | some (.defnInfo cv value _) =>
      if us.length = cv.levelParams.length then
        orgsOf value (Frame.root (Inst.mk' cv.levelParams us))
      else []
    | _ => []
  | _ => []

theorem orgsDelta_good (hwf : EnvWF env) (v : Val) : ∀ p ∈ orgsDelta env v, OrgGood env d p := by
  intro p hp
  unfold orgsDelta at hp
  split at hp
  · split at hp
    · rename_i cv value hint hfind
      split at hp
      · have hcl := (unfoldDefinition_value_wf hwf hfind (by assumption)).2
        rw [Expr.looseBVarsBounded_instantiateLevelParams] at hcl
        obtain ⟨-, -, -, -, hval, -⟩ := hwf.consts _ (Env.find?_mem hfind)
        have h := hval cv value hint rfl
        exact orgsOf_good (d := d) (fr := Frame.root _)
          ⟨⟨trivial, Covers.of_closed hcl _⟩, h.2.2.1, h.1, trivial, trivial⟩ p hp
      · exact nomatch hp
    · exact nomatch hp
  · exact nomatch hp

end NM

#print axioms NM.orgs_good
#print axioms NM.orgsCore_good
#print axioms NM.orgsBeta_good
#print axioms NM.orgsDelta_good
