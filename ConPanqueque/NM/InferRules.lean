import ConPanqueque.NM.InferKit
import ConPanqueque.NM.OracleKit
import ConPanqueque.NM.SubstV
import ConPanqueque.NM.SubstVs
import ConLeche.Model.Rules.InferSoundStr
import ConLeche.Model.Rules.InferSoundByte

/-!
# NM/InferRules: the rules of full-grade type inference on values (the machine is `NM/Infer.lean`)

`inferM O env n v` is the type of the VALUE `v` (inference of a node under a frame is inference
of its value: `eval` is lazy, a thunk is typed by its node's shape), with every check the model
needs: level arity at constants, binder domains are sorts, λ bodies typed under a fresh
variable, every argument CHECKED against the domain, `let` values typed.

**Type values.**  The type of a λ-closure is not a value: it is `TVal.lamTy`, the closure
itself (PROTOTYPE-SPEC's `V_LAMTY`; PROOF-ARCH §7 problem 2).  Its claim is not a membership
but `SameAt`: "the subject is graded and equals this checked λ".  It is consumed in two ways,
neither of which builds a codomain:

* applied to an argument (a β-redex in a term): the argument is checked against the λ's
  domain, the BODY is typed under the λ's canonical variable `fresh (vds slots) dom` (the
  typing `inferLam` ran; a memo hit in the stateful machine) and the argument is SUBSTITUTED
  for that variable in the body's type value (`TVal.subst`, `lamTy_subst`; PROOF-ARCH §8.1
  variant A, §17.1).  The body is not typed again per argument;
* checked against a `∀` (an argument position, a `let` type): domains convert and the body
  under a fresh variable is checked against the codomain at it (`checkLam`, `ChkSem.lam`).

**Depths.**  A binder is opened at `fresh (vd …)`; its rule concludes at that depth and the row
is moved to the caller's by monotonicity (`NM/Depth.lean`).  So the functions take no depth,
and the claim of every function holds at every depth at which its arguments are in scope.

Conversion is the oracle's (`O.conv`); weak-head reduction is `whnfM O env n`.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V] {d : Nat}

/-- **A type as inference returns it**: a value, or "the type of this λ-closure". -/
inductive TVal where
  | val (t : Val)
  | lamTy (ty b : Expr) (inst : Inst) (slots : List Val)

/-- The side conditions of a type value. -/
def TVal.GoodAt (env : Env) (d : Nat) : TVal → Prop
  | .val t => t.GoodAt env d
  | .lamTy ty b inst slots => (Val.lam ty b inst slots).GoodAt env d

/-- **What a type value claims of a subject**: membership, or equality with the checked
λ-closure. -/
def TClaim (M : Name → List Nat → V) (d : Nat) (e : Expr) : TVal → Prop
  | .val t => InferAt M d e t.rb
  | .lamTy ty b inst slots => SameAt M d e (Val.lam ty b inst slots).rb

theorem TVal.GoodAt.mono {env : Env} {l : Nat} {T : TVal} (h : T.GoodAt env l) (hld : l ≤ d) :
    T.GoodAt env d := by
  cases T with
  | val t => exact Val.GoodAt.mono h hld
  | lamTy ty b inst slots => exact Val.GoodAt.mono h hld

theorem TClaim.graded {M : Name → List Nat → V} {e : Expr} {T : TVal} (h : TClaim M d e T) :
    GradedAt M d e := by
  cases T with
  | val t => exact fun φ => InferSemFull.graded (h φ)
  | lamTy ty b inst slots => exact fun φ => SameSem.graded (h φ)

theorem TClaim.transport {M : Name → List Nat → V} {e e' : Expr} {T : TVal}
    (hs : SameAt M d e e') (h : TClaim M d e' T) : TClaim M d e T := by
  cases T with
  | val t => exact fun φ => SameSem.infer (hs φ) (h φ)
  | lamTy ty b inst slots => exact fun φ => SameSem.trans (hs φ) (h φ)

theorem TClaim.mono {M : Name → List Nat → V} {l : Nat} {e : Expr} {T : TVal}
    (h : TClaim M l e T) (hw : Expr.WScoped l e) (hld : l ≤ d) : TClaim M d e T := by
  cases T with
  | val t => exact InferAt.mono h hw hld
  | lamTy ty b inst slots => exact SameAt.mono h hw hld

/-! ## Closures: the domain and the opened body -/

theorem clos_lam (ty b : Expr) (i : Inst) (vs : List Expr) :
    clos (.lam ty b) i vs =
      .lam (clos ty i vs) ((b.instantiateLevelParams i.ps i.us).instantiateList vs 1) := by
  simp [clos, Expr.instantiateLevelParams, Expr.instantiateList]

theorem clos_letE (ty v b : Expr) (i : Inst) (vs : List Expr) :
    clos (.letE ty v b) i vs =
      .letE (clos ty i vs) (clos v i vs)
        ((b.instantiateLevelParams i.ps i.us).instantiateList vs 1) := by
  simp [clos, Expr.instantiateLevelParams, Expr.instantiateList]

theorem fresh_rb (l : Nat) (dom : Val) : (fresh l dom).rb = .fvar l dom.rb := by
  rw [fresh, Val.rb]

/-- The side conditions of a binder closure `(ty, b)` over `slots`, at a depth. -/
structure Clo (env : Env) (d : Nat) (ty b : Expr) (slots : List Val) : Prop where
  wfs : WFs slots
  cty : Covers ty slots
  cb : ∀ x : Val, x.isDummy = false → Covers b (x :: slots)
  rty : Verify.Res env ty
  rb : Verify.Res env b
  fty : ty.hasFvar = false
  fb : b.hasFvar = false
  ress : Ress env slots
  belows : Belows d slots

theorem Clo.of_lam {env : Env} {ty b : Expr} {inst : Inst} {slots : List Val}
    (h : (Val.lam ty b inst slots).GoodAt env d) : Clo env d ty b slots := by
  have hwf := h.wf
  have hres := h.res
  have hbl := h.below
  rw [Val.WF] at hwf
  rw [Val.Res] at hres
  rw [Val.Below] at hbl
  have hr := hres.1
  simp only [Verify.Res, Expr.constsResolve, Bool.and_eq_true] at hr
  have hF := hbl.1
  simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hF
  exact ⟨hwf.2, hwf.1.mono fun i hi => by simp [Expr.hasLooseBVar, hi],
    fun x hx => Covers.cons (fun i hi => by simp [Expr.hasLooseBVar, hi]) hwf.1 hx,
    hr.1, hr.2, hF.1, hF.2, hres.2, hbl.2⟩

theorem Clo.of_pi {env : Env} {ty b : Expr} {inst : Inst} {slots : List Val}
    (h : (Val.pi ty b inst slots).GoodAt env d) : Clo env d ty b slots := by
  have hwf := h.wf
  have hres := h.res
  have hbl := h.below
  rw [Val.WF] at hwf
  rw [Val.Res] at hres
  rw [Val.Below] at hbl
  have hr := hres.1
  simp only [Verify.Res, Expr.constsResolve, Bool.and_eq_true] at hr
  have hF := hbl.1
  simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hF
  exact ⟨hwf.2, hwf.1.mono fun i hi => by simp [Expr.hasLooseBVar, hi],
    fun x hx => Covers.cons (fun i hi => by simp [Expr.hasLooseBVar, hi]) hwf.1 hx,
    hr.1, hr.2, hF.1, hF.2, hres.2, hbl.2⟩

theorem Clo.mono {env : Env} {l : Nat} {ty b : Expr} {slots : List Val} (h : Clo env l ty b slots)
    (hld : l ≤ d) : Clo env d ty b slots :=
  ⟨h.wfs, h.cty, h.cb, h.rty, h.rb, h.fty, h.fb, h.ress, Belows.mono hld slots h.belows⟩

/-- The closure at its own depth. -/
theorem Clo.at_vds {env : Env} {ty b : Expr} {slots : List Val} (h : Clo env d ty b slots) :
    Clo env (vds slots) ty b slots :=
  ⟨h.wfs, h.cty, h.cb, h.rty, h.rb, h.fty, h.fb, h.ress, Belows.at_vds slots h.belows⟩

theorem Clo.dom {env : Env} {ty b : Expr} {slots : List Val} (h : Clo env d ty b slots)
    {inst : Inst} {dom : Val} (he : eval ty ⟨inst, slots⟩ = some dom) :
    dom.rb = clos ty inst (rbs slots) ∧ dom.GoodAt env d :=
  eval_good (fr := ⟨inst, slots⟩) ⟨h.wfs, h.cty⟩ h.rty h.fty h.ress h.belows he

theorem Clo.body {env : Env} {ty b : Expr} {slots : List Val} (h : Clo env d ty b slots)
    {inst : Inst} {x body : Val} (hx : x.GoodAt env d)
    (he : eval b (trimFor b ⟨inst, x :: slots⟩) = some body) :
    body.rb = ((b.instantiateLevelParams inst.ps inst.us).instantiateList (rbs slots)
      1).instantiate1 x.rb ∧ body.GoodAt env d := by
  obtain ⟨h1, h2⟩ := evalTrim_good (fr := ⟨inst, x :: slots⟩)
    ⟨by rw [WFs]; exact ⟨hx.wf, h.wfs⟩, h.cb x hx.nd⟩ h.rb h.fb
    (by rw [Ress]; exact ⟨hx.res, h.ress⟩) (by rw [Belows]; exact ⟨hx.below, h.belows⟩) he
  refine ⟨?_, h2⟩
  rw [h1]
  show clos b inst (rbs (x :: slots)) = _
  rw [rbs, clos_cons]

/-! ## The type of an applied λ: substitution in the type of the body -/

/-- `subst` on a type value. -/
def TVal.subst (l : Nat) (a : Val) : TVal → TVal
  | .val t => .val (substV l a t)
  | .lamTy ty b inst slots => .lamTy ty b inst (substs l a slots)

/-- The body of a λ-closure under its canonical variable is a value at the closure's depth
plus one, whatever the depth the closure is used at. -/
theorem lamTy_body {env : Env} {ty b : Expr} {inst : Inst} {slots : List Val} {dom body : Val}
    (hG : (Val.lam ty b inst slots).GoodAt env d) (hdom : eval ty ⟨inst, slots⟩ = some dom)
    (hbody : eval b (trimFor b ⟨inst, fresh (vds slots) dom :: slots⟩) = some body) :
    body.GoodAt env (vds slots + 1) := by
  have hvl : (Val.lam ty b inst slots).GoodAt env (vds slots) := by
    have := hG.at_vd; rwa [Val.vd] at this
  have hc := Clo.of_lam hvl
  obtain ⟨-, hdG⟩ := hc.dom hdom
  exact ((hc.mono (Nat.le_succ _)).body (fresh_good hdG) hbody).2

/-- **The type of an applied λ by substitution** (PROOF-ARCH §17.1).  The subject `f` equals
the checked λ-closure; the argument checks against its domain; `Tb` is the type value of the
closure's body under the canonical variable `fresh (vds slots) dom`, a claim at depth
`vds slots + 1`.  Then `Tb` with the argument substituted for that variable is the type value
of `f a`, at the depth of the application. -/
theorem lamTy_subst {env : Env} (m : EnvModel V env) {f : Expr} {ty b : Expr} {inst : Inst}
    {slots : List Val} {a dom body : Val} {Tb : TVal}
    (hT : SameAt m.M d f (Val.lam ty b inst slots).rb)
    (hG : (Val.lam ty b inst slots).GoodAt env d) (ha : a.GoodAt env d)
    (hdom : eval ty ⟨inst, slots⟩ = some dom) (hcA : ChkAt m.M d a.rb dom.rb)
    (hbody : eval b (trimFor b ⟨inst, fresh (vds slots) dom :: slots⟩) = some body)
    (hTb : TClaim m.M (vds slots + 1) body.rb Tb) (hTbG : Tb.GoodAt env (vds slots + 1)) :
    TClaim m.M d (.app f a.rb) (Tb.subst (vds slots) a) ∧
      (Tb.subst (vds slots) a).GoodAt env d := by
  have hld : vds slots ≤ d := by
    have := hG.below.vd_le; rwa [Val.vd] at this
  have hvl : (Val.lam ty b inst slots).GoodAt env (vds slots) := by
    have := hG.at_vd; rwa [Val.vd] at this
  have hc := Clo.of_lam hvl
  obtain ⟨hd1, hdG⟩ := hc.dom hdom
  obtain ⟨hb1, -⟩ := (hc.mono (Nat.le_succ _)).body (fresh_good hdG) hbody
  have hrb : (Val.lam ty b inst slots).rb = .lam dom.rb
      ((b.instantiateLevelParams inst.ps inst.us).instantiateList (rbs slots) 1) := by
    rw [Val.rb, clos_lam, hd1]
  have hwl := hvl.below.wscoped _
  rw [hrb] at hT hwl
  rw [hb1, fresh_rb] at hTb
  cases Tb with
  | val t =>
    obtain ⟨e1, e2⟩ := Val.subst_good hld ha hTbG
    refine ⟨?_, e2⟩
    show InferAt m.M d (.app f a.rb) (substV (vds slots) a t).rb
    rw [e1]
    exact fun φ => Infer.app_lam_subst hld (hT φ) hwl (hcA φ) (hTb φ)
  | lamTy ty' b' inst' slots' =>
    obtain ⟨e1, e2⟩ := Val.subst_good hld ha (v := .lam ty' b' inst' slots') hTbG
    have e0 : substV (vds slots) a (.lam ty' b' inst' slots') =
        .lam ty' b' inst' (substs (vds slots) a slots') := by rw [substV]
    rw [e0] at e1 e2
    refine ⟨?_, e2⟩
    show SameAt m.M d (.app f a.rb) (Val.lam ty' b' inst' (substs (vds slots) a slots')).rb
    rw [e1]
    exact fun φ => SameSem.app_lam_subst hld (hT φ) hwl (hcA φ) (hTb φ)

/-! ## The claims of the three functions -/

/-- The claim of an inference function at a depth. -/
def InfFn {env : Env} (m : EnvModel V env) (d : Nat) (inf : Val → Option TVal) : Prop :=
  ∀ v T, v.GoodAt env d → inf v = some T → TClaim m.M d v.rb T ∧ T.GoodAt env d

/-- The claim of a checking function at a depth: a subject with its inferred type value,
against a type. -/
def ChkFn {env : Env} (m : EnvModel V env) (d : Nat) (chk : Val → TVal → Val → Option Bool) :
    Prop :=
  ∀ a Ta A, a.GoodAt env d → A.GoodAt env d → TClaim m.M d a.rb Ta → Ta.GoodAt env d →
    chk a Ta A = some true → ChkAt m.M d a.rb A.rb

/-! ## Leaves: sorts, literals, constants -/

/-- The type of a literal, where its constants are stored. -/
def litType (env : Env) : Literal → Option Val
  | .natVal _ => if natLitStored env = true then some (.const natName []) else none
  | .strVal _ =>
    if strLitStored env = true ∧ strTableOk env = true then some (.const stringName []) else none
  | .byteArrayVal _ =>
    if byteLitStored env = true ∧ byteTableOk env = true then some (.const byteArrayName [])
    else none

theorem litType_sound {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    {l : Literal} {t : Val} (h : litType env l = some t) :
    InferAt m.M d (Val.lit l).rb t.rb ∧ t.GoodAt env d := by
  cases l with
  | natVal n =>
    simp only [litType] at h
    split at h
    · rename_i hs
      obtain rfl := Option.some.inj h
      refine ⟨fun φ => Infer.natLit_sound m ((hin φ).natLitSupported hs), const_good ?_ _⟩
      simp only [natLitStored, Bool.and_eq_true] at hs
      exact hs.1.1
    · exact nomatch h
  | strVal s =>
    simp only [litType] at h
    split at h
    · rename_i hs
      obtain rfl := Option.some.inj h
      refine ⟨fun φ => Infer.strLit_sound m ((hin φ).strLitSupported hs.1)
        (m.laws.str_law hs.2).2.1 (m.laws.str_law hs.2).2.2, const_good ?_ _⟩
      have := hs.1
      simp only [strLitStored, Bool.and_eq_true] at this
      exact this.1.2
    · exact nomatch h
  | byteArrayVal b =>
    simp only [litType] at h
    split at h
    · rename_i hs
      obtain rfl := Option.some.inj h
      refine ⟨fun φ => Infer.byteLit_sound m ((hin φ).byteLitSupported hs.1), const_good ?_ _⟩
      have := hs.1
      simp only [byteLitStored, Bool.and_eq_true] at this
      exact this.1.1.1.1.1.1.1.1.2
    · exact nomatch h

/-- `const_type`: the stored type under the root frame of the instance; the level count must
match. -/
def constType (env : Env) (c : Name) (us : List Level) : Option Val :=
  match env.find? c with
  | some ci =>
    if us.length = ci.toConstantVal.levelParams.length then
      eval ci.toConstantVal.type (Frame.root (Inst.mk' ci.toConstantVal.levelParams us))
    else none
  | none => none

theorem constType_sound {env : Env} (m : EnvModel V env) {c : Name} {us : List Level} {t : Val}
    (h : constType env c us = some t) :
    InferAt m.M d (Val.const c us).rb t.rb ∧ t.GoodAt env d := by
  unfold constType at h
  split at h
  · rename_i ci hf
    split at h
    · rename_i hus
      obtain ⟨htF, -, htres, hcl, -, -⟩ := m.wf.consts _ (Env.find?_mem hf)
      obtain ⟨hrb, hG⟩ := eval_good (d := d)
        (fr := Frame.root (Inst.mk' ci.toConstantVal.levelParams us))
        ⟨trivial, Covers.of_closed hcl _⟩ htres htF trivial trivial h
      have hrb' : t.rb = ci.toConstantVal.type.instantiateLevelParams
          ci.toConstantVal.levelParams us := by
        rw [hrb]
        show clos ci.toConstantVal.type (Inst.mk' ci.toConstantVal.levelParams us) (rbs []) = _
        rw [clos, rbs, Expr.instantiateList_nil, Inst.mk'_inst _ hus]
      refine ⟨fun φ => ?_, hG⟩
      rw [hrb']
      exact Infer.const_sound m hf hus
    · exact nomatch h
  · exact nomatch h

/-! ## `ensure_sort` -/

/-- `ensure_sort`: the type value reduces to a sort. -/
def ensureSort (wh : Val → Option Val) : TVal → Option Level
  | .val t =>
    match wh t with
    | some (.sort u) => some u
    | _ => none
  | .lamTy .. => none

theorem ensureSort_sound {env : Env} {m : EnvModel V env} {wh : Val → Option Val}
    (hwh : RedFn m d wh) {e : Expr} {T : TVal} {u : Level} (hT : TClaim m.M d e T)
    (hG : T.GoodAt env d) (h : ensureSort wh T = some u) :
    ∃ s : Expr, InferAt m.M d e s ∧ RedAt m.M d s (.sort u) := by
  cases T with
  | lamTy ty b inst slots => exact nomatch h
  | val t =>
    simp only [ensureSort] at h
    split at h
    · rename_i u' hw
      obtain rfl := Option.some.inj h
      exact ⟨t.rb, hT, (hwh t _ hG hw).1⟩
    · exact nomatch h

/-! ## Binders -/

/-- A `∀`-closure: the domain is a sort's member, the body under a fresh variable too. -/
def inferPi (wh : Val → Option Val) (inf : Val → Option TVal) (ty b : Expr) (inst : Inst)
    (slots : List Val) : Option TVal :=
  match eval ty ⟨inst, slots⟩ with
  | none => none
  | some dom =>
    match (inf dom).bind (ensureSort wh) with
    | none => none
    | some u =>
      match eval b (trimFor b ⟨inst, fresh (vds slots) dom :: slots⟩) with
      | none => none
      | some body =>
        match (inf body).bind (ensureSort wh) with
        | none => none
        | some w => some (.val (.sort (.imax u w)))

/-- A λ-closure: the domain is a sort's member, the body is typed under a fresh variable (its
type is not kept); the type is the closure itself. -/
def inferLam (wh : Val → Option Val) (inf : Val → Option TVal) (ty b : Expr) (inst : Inst)
    (slots : List Val) : Option TVal :=
  match eval ty ⟨inst, slots⟩ with
  | none => none
  | some dom =>
    match (inf dom).bind (ensureSort wh) with
    | none => none
    | some _ =>
      match eval b (trimFor b ⟨inst, fresh (vds slots) dom :: slots⟩) with
      | none => none
      | some body =>
        match inf body with
        | none => none
        | some _ => some (.lamTy ty b inst slots)

theorem bind_ensureSort {env : Env} {m : EnvModel V env} {wh : Val → Option Val}
    {inf : Val → Option TVal} (hwh : RedFn m d wh) (hinf : InfFn m d inf) {v : Val} {u : Level}
    (hv : v.GoodAt env d) (h : (inf v).bind (ensureSort wh) = some u) :
    ∃ s : Expr, InferAt m.M d v.rb s ∧ RedAt m.M d s (.sort u) := by
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨T, hT, hs⟩ := h
  obtain ⟨h1, h2⟩ := hinf v T hv hT
  exact ensureSort_sound hwh h1 h2 hs

theorem inferPi_sound {env : Env} (m : EnvModel V env) {wh : Val → Option Val}
    {inf : Val → Option TVal} (hwh : ∀ d, RedFn m d wh) (hinf : ∀ d, InfFn m d inf)
    {ty b : Expr} {inst : Inst} {slots : List Val} {T : TVal}
    (hv : (Val.pi ty b inst slots).GoodAt env d) (h : inferPi wh inf ty b inst slots = some T) :
    TClaim m.M d (Val.pi ty b inst slots).rb T ∧ T.GoodAt env d := by
  have hld : vds slots ≤ d := by
    have := hv.below.vd_le; rwa [Val.vd] at this
  have hvl : (Val.pi ty b inst slots).GoodAt env (vds slots) := by
    have := hv.at_vd; rwa [Val.vd] at this
  have hc := Clo.of_pi hvl
  unfold inferPi at h
  split at h
  · exact nomatch h
  rename_i dom hdom
  obtain ⟨hd1, hdG⟩ := hc.dom hdom
  split at h
  · exact nomatch h
  rename_i u hu
  obtain ⟨s, hs1, hs2⟩ := bind_ensureSort (hwh _) (hinf _) hdG hu
  split at h
  · exact nomatch h
  rename_i body hbody
  obtain ⟨hb1, hbG⟩ := (hc.mono (Nat.le_succ _)).body (fresh_good hdG) hbody
  split at h
  · exact nomatch h
  rename_i w hw
  obtain ⟨bs, hbs1, hbs2⟩ := bind_ensureSort (hwh _) (hinf _) hbG hw
  obtain rfl := Option.some.inj h
  refine ⟨?_, ⟨⟨trivial, rfl, trivial⟩, trivial⟩⟩
  have hrb : (Val.pi ty b inst slots).rb = .forallE dom.rb
      ((b.instantiateLevelParams inst.ps inst.us).instantiateList (rbs slots) 1) := by
    rw [Val.rb, clos_forallE, hd1]
  rw [hb1, fresh_rb] at hbs1
  refine InferAt.mono (l := vds slots) (fun φ => ?_) (hvl.below.wscoped _) hld
  rw [hrb]
  exact Infer.forallE_sound (hs1 φ) (hs2 φ) (hbs1 φ) (hbs2 φ)

theorem inferLam_sound {env : Env} (m : EnvModel V env) {wh : Val → Option Val}
    {inf : Val → Option TVal} (hwh : ∀ d, RedFn m d wh) (hinf : ∀ d, InfFn m d inf)
    {ty b : Expr} {inst : Inst} {slots : List Val} {T : TVal}
    (hv : (Val.lam ty b inst slots).GoodAt env d) (h : inferLam wh inf ty b inst slots = some T) :
    TClaim m.M d (Val.lam ty b inst slots).rb T ∧ T.GoodAt env d := by
  have hld : vds slots ≤ d := by
    have := hv.below.vd_le; rwa [Val.vd] at this
  have hvl : (Val.lam ty b inst slots).GoodAt env (vds slots) := by
    have := hv.at_vd; rwa [Val.vd] at this
  have hc := Clo.of_lam hvl
  unfold inferLam at h
  split at h
  · exact nomatch h
  rename_i dom hdom
  obtain ⟨hd1, hdG⟩ := hc.dom hdom
  split at h
  · exact nomatch h
  rename_i u hu
  obtain ⟨s, hs1, hs2⟩ := bind_ensureSort (hwh _) (hinf _) hdG hu
  split at h
  · exact nomatch h
  rename_i body hbody
  obtain ⟨hb1, hbG⟩ := (hc.mono (Nat.le_succ _)).body (fresh_good hdG) hbody
  split at h
  · exact nomatch h
  rename_i Tb hTb
  obtain ⟨hTb1, -⟩ := hinf _ body Tb hbG hTb
  obtain rfl := Option.some.inj h
  refine ⟨?_, hv⟩
  have hrb : (Val.lam ty b inst slots).rb = .lam dom.rb
      ((b.instantiateLevelParams inst.ps inst.us).instantiateList (rbs slots) 1) := by
    rw [Val.rb, clos_lam, hd1]
  have hgr := hTb1.graded
  rw [hb1, fresh_rb] at hgr
  refine SameAt.mono (l := vds slots) (fun φ => ?_) (hvl.below.wscoped _) hld
  rw [hrb]
  exact GradedSem.same (GradedSem.lam (hs1 φ) (hs2 φ) (hgr φ))

/-! ## A λ-type with pending arguments (PROOF-ARCH §19.1, `NM_LSUB`) -/

/-- **The origin of a λ-type in the walk**: the slots of the ROOT closure (the same node and
instance, typed at canonical variables) and the arguments supplied so far, by level, the last
one first.  `none`: the λ-type is its own root. -/
abbrev Pend := Option (List Val × List (Nat × Val))

theorem KOk.rb {σ : List (Nat × Val)} {D : Nat} (h : KOk σ D) : KOk (rbσ σ) D := by
  intro lv hlv hn lv' hle
  rw [rbσ, look_map] at hn ⊢
  have h1 : look σ lv = none := by simpa using hn
  rw [h lv hlv h1 lv' hle]; rfl

/-- **The invariant of the walk at a λ-type with a root**: the current closure
`(ty, b, inst, slots)` is the root `(ty, b, inst, s0)` under the pending arguments `σ`. -/
structure PendOk {env : Env} (m : EnvModel V env) (d : Nat) (f : Expr) (ty b : Expr)
    (inst : Inst) (slots s0 : List Val) (σ : List (Nat × Val)) : Prop where
  rbs : rbs slots = (rbs s0).map (replFs (rbσ σ))
  root : (Val.lam ty b inst s0).GoodAt env (vds s0)
  good : ∀ p ∈ σ, p.2.GoodAt env d
  cov : Cov σ (vds s0) d
  kok : KOk σ (vds s0)
  psem : ∀ φ, PSem m.M φ d f (Val.lam ty b inst s0).rb (rbσ σ)

/-- The invariant of the walk's origin field. -/
def PendInv {env : Env} (m : EnvModel V env) (d : Nat) (f : Expr) : TVal → Pend → Prop
  | .lamTy ty b inst slots, some p => PendOk m d f ty b inst slots p.1 p.2
  | _, _ => True

/-- A λ-type is its own root, with no pending argument. -/
theorem PendOk.base {env : Env} (m : EnvModel V env) {f : Expr} {ty b : Expr} {inst : Inst}
    {slots : List Val} (hT : SameAt m.M d f (Val.lam ty b inst slots).rb)
    (hG : (Val.lam ty b inst slots).GoodAt env d) : PendOk m d f ty b inst slots slots [] := by
  have hld : vds slots ≤ d := by
    have := hG.below.vd_le; rwa [Val.vd] at this
  refine ⟨?_, ?_, ?_, fun lv hlv => Or.inl (Nat.lt_of_lt_of_le hlv hld), KOk.nil _,
    fun φ => PSem.of_same (hT φ)⟩
  · rw [show rbσ [] = [] from rfl, show replFs [] = id from funext replFs_nil, List.map_id]
  · have := hG.at_vd; rwa [Val.vd] at this
  · intro p hp; cases hp

theorem pend_get {env : Env} (m : EnvModel V env) {f : Expr} {ty b : Expr} {inst : Inst}
    {slots s0 : List Val} {σ : List (Nat × Val)} {og : Pend}
    (hT : SameAt m.M d f (Val.lam ty b inst slots).rb)
    (hG : (Val.lam ty b inst slots).GoodAt env d) (hI : PendInv m d f (.lamTy ty b inst slots) og)
    (hog : og.getD (slots, []) = (s0, σ)) : PendOk m d f ty b inst slots s0 σ := by
  cases og with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hog
    exact PendOk.base m hT hG
  | some p =>
    have e : p = (s0, σ) := hog
    subst e
    exact hI

/-- What the two forms of the rule share, on readbacks. -/
theorem pend_setup {env : Env} (m : EnvModel V env) {f : Expr} {ty b : Expr} {inst : Inst}
    {slots s0 : List Val} {σ : List (Nat × Val)} {a dom dom0 body : Val}
    (hT : SameAt m.M d f (Val.lam ty b inst slots).rb)
    (hG : (Val.lam ty b inst slots).GoodAt env d) (hP : PendOk m d f ty b inst slots s0 σ)
    (hdom : eval ty ⟨inst, slots⟩ = some dom) (hcA : ChkAt m.M d a.rb dom.rb)
    (hdom0 : eval ty ⟨inst, s0⟩ = some dom0)
    (hbody : eval b (trimFor b ⟨inst, fresh (vds s0) dom0 :: s0⟩) = some body) :
    ∃ B : Expr, body.rb = B.instantiate1 (.fvar (vds s0) dom0.rb) ∧
      Expr.WScoped (vds s0) (.lam dom0.rb B) ∧
      (∀ φ, SameSem m.M φ d f (replFs (rbσ σ) (.lam dom0.rb B))) ∧
      (∀ φ, PSem m.M φ d f (.lam dom0.rb B) (rbσ σ)) ∧
      (∀ φ, ChkSem m.M φ d a.rb (replFs (rbσ σ) dom0.rb)) := by
  have hc := Clo.of_lam hP.root
  obtain ⟨hd0, hd0G⟩ := hc.dom hdom0
  obtain ⟨hb1, -⟩ := (hc.mono (Nat.le_succ _)).body (fresh_good hd0G) hbody
  have hrb0 : (Val.lam ty b inst s0).rb = .lam dom0.rb
      ((b.instantiateLevelParams inst.ps inst.us).instantiateList (rbs s0) 1) := by
    rw [Val.rb, clos_lam, hd0]
  have hcσ : ∀ p ∈ rbσ σ, p.2.looseBVarsBounded 0 = true :=
    rbσ_closed fun p hp => (hP.good p hp).wf
  have hbl := hP.root.below
  rw [Val.Below] at hbl
  have hrbS : (Val.lam ty b inst slots).rb = replFs (rbσ σ) (Val.lam ty b inst s0).rb := by
    rw [Val.rb, Val.rb, hP.rbs]
    exact (replFs_clos hcσ inst hbl.1 (rbs_closed s0 hc.wfs)).symm
  have hdomrb : dom.rb = replFs (rbσ σ) dom0.rb := by
    rw [((Clo.of_lam hG).dom hdom).1, hd0, hP.rbs]
    exact (replFs_clos hcσ inst hc.fty (rbs_closed s0 hc.wfs)).symm
  have hwl := hP.root.below.wscoped _
  have hps := hP.psem
  rw [hrbS, hrb0] at hT
  rw [hrb0] at hwl hps
  rw [hdomrb] at hcA
  refine ⟨_, ?_, hwl, hT, hps, hcA⟩
  rw [hb1, fresh_rb]

/-- **The type of a λ-type with pending arguments, applied** (PROOF-ARCH §19.1): the ROOT's
body is typed under the root's canonical variable (a claim at depth `vds s0 + 1`), and the
pending arguments and the new one are substituted at once.  Here the body's type is a value. -/
theorem lamTy_substs_val {env : Env} (m : EnvModel V env) {f : Expr} {ty b : Expr} {inst : Inst}
    {slots s0 : List Val} {σ : List (Nat × Val)} {a dom dom0 body t : Val}
    (hT : SameAt m.M d f (Val.lam ty b inst slots).rb)
    (hG : (Val.lam ty b inst slots).GoodAt env d) (hP : PendOk m d f ty b inst slots s0 σ)
    (ha : a.GoodAt env d)
    (hdom : eval ty ⟨inst, slots⟩ = some dom) (hcA : ChkAt m.M d a.rb dom.rb)
    (hdom0 : eval ty ⟨inst, s0⟩ = some dom0)
    (hbody : eval b (trimFor b ⟨inst, fresh (vds s0) dom0 :: s0⟩) = some body)
    (hTb : InferAt m.M (vds s0 + 1) body.rb t.rb) (hTbG : t.GoodAt env (vds s0 + 1)) :
    InferAt m.M d (.app f a.rb) (substVs ((vds s0, a) :: σ) t).rb ∧
      (substVs ((vds s0, a) :: σ) t).GoodAt env d := by
  obtain ⟨B, hb1, hwl, hS, hps, hc⟩ := pend_setup m hT hG hP hdom hcA hdom0 hbody
  have hgood : ∀ p ∈ (vds s0, a) :: σ, p.2.GoodAt env d := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ha
    · exact hP.good p hp
  obtain ⟨e1, e2⟩ := Val.substs_good hgood (hP.cov.cons (Nat.le_refl _) a) hTbG
  refine ⟨?_, e2⟩
  have hws := e2.below.wscoped _
  rw [e1, rbσ_cons] at hws ⊢
  rw [hb1] at hTb
  exact fun φ => Infer.app_lam_substs (hS φ) (hps φ) hwl (hc φ) (hTb φ)
    ((hP.kok.cons (Nat.le_refl _) a).rb) hws

/-- The same where the root body's type is that of a λ-closure: it is the new root. -/
theorem lamTy_substs_lam {env : Env} (m : EnvModel V env) {f : Expr} {ty b : Expr} {inst : Inst}
    {slots s0 : List Val} {σ : List (Nat × Val)} {a dom dom0 body : Val}
    {ty' b' : Expr} {inst' : Inst} {slots' : List Val}
    (hT : SameAt m.M d f (Val.lam ty b inst slots).rb)
    (hG : (Val.lam ty b inst slots).GoodAt env d) (hP : PendOk m d f ty b inst slots s0 σ)
    (ha : a.GoodAt env d)
    (hdom : eval ty ⟨inst, slots⟩ = some dom) (hcA : ChkAt m.M d a.rb dom.rb)
    (hdom0 : eval ty ⟨inst, s0⟩ = some dom0)
    (hbody : eval b (trimFor b ⟨inst, fresh (vds s0) dom0 :: s0⟩) = some body)
    (hTb : SameAt m.M (vds s0 + 1) body.rb (Val.lam ty' b' inst' slots').rb)
    (hTbG : (Val.lam ty' b' inst' slots').GoodAt env (vds s0 + 1)) :
    SameAt m.M d (.app f a.rb)
        (Val.lam ty' b' inst' (substVss ((vds s0, a) :: σ) slots')).rb ∧
      (Val.lam ty' b' inst' (substVss ((vds s0, a) :: σ) slots')).GoodAt env d ∧
      PendOk m d (.app f a.rb) ty' b' inst' (substVss ((vds s0, a) :: σ) slots') slots'
        ((vds s0, a) :: σ) := by
  obtain ⟨B, hb1, hwl, hS, hps, hc⟩ := pend_setup m hT hG hP hdom hcA hdom0 hbody
  have hgood : ∀ p ∈ (vds s0, a) :: σ, p.2.GoodAt env d := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ha
    · exact hP.good p hp
  have hcov := hP.cov.cons (Nat.le_refl _) a
  obtain ⟨e1, e2⟩ := Val.substs_good hgood hcov hTbG
  have e0 : substVs ((vds s0, a) :: σ) (.lam ty' b' inst' slots') =
      .lam ty' b' inst' (substVss ((vds s0, a) :: σ) slots') := by rw [substVs]
  rw [e0] at e1 e2
  have hws := e2.below.wscoped _
  rw [e1, rbσ_cons] at hws
  rw [hb1] at hTb
  have hboth := fun φ => SameSem.app_lam_substs (hS φ) (hps φ) hwl (hc φ) (hTb φ)
    ((hP.kok.cons (Nat.le_refl _) a).rb) hws
  have hle : vds slots' ≤ vds s0 + 1 := by
    have := hTbG.below.vd_le; rwa [Val.vd] at this
  have hw' := hTbG.wf
  have hr' := hTbG.res
  have hb' := hTbG.below
  rw [Val.WF] at hw'
  rw [Val.Res] at hr'
  rw [Val.Below] at hb'
  refine ⟨?_, e2, (substssOk hgood hcov slots' hw'.2 hr'.2 hb'.2).rb, ?_, hgood,
    hP.cov.cons hle a, hP.kok.cons hle a, ?_⟩
  · rw [e1, rbσ_cons]; exact fun φ => (hboth φ).1
  · have := hTbG.at_vd; rwa [Val.vd] at this
  · rw [rbσ_cons]; exact fun φ => (hboth φ).2

/-! ## The telescope walk -/

/-- **The type of a head applied to argument VALUES**: at a type value, reduce to a `∀`, check
the argument against the domain, continue at the codomain under the argument; at the type of a
λ-closure, check the argument against the λ's domain, type the body of the closure's ROOT
under the root's canonical variable and substitute the pending arguments and this one for the
canonical variables in that type value, at once (`lamTy_substs_val`, `lamTy_substs_lam`).  A
λ-type that is not a substitution instance made by this walk is its own root, and the rule is
then that of §17.1 (`lamTy_subst`). -/
def walkP (wh : Val → Option Val) (inf : Val → Option TVal)
    (chk : Val → TVal → Val → Option Bool) : TVal → Pend → List Val → Option TVal
  | T, _, [] => some T
  | .val t, _, a :: as =>
    match wh t with
    | some (.pi ty b inst slots) =>
      match eval ty ⟨inst, slots⟩, inf a with
      | some dom, some Ta =>
        match chk a Ta dom with
        | some true =>
          match eval b (trimFor b ⟨inst, a :: slots⟩) with
          | some t' => walkP wh inf chk (.val t') none as
          | none => none
        | _ => none
      | _, _ => none
    | _ => none
  | .lamTy ty b inst slots, og, a :: as =>
    match eval ty ⟨inst, slots⟩, inf a with
    | some dom, some Ta =>
      match chk a Ta dom with
      | some true =>
        match eval ty ⟨inst, (og.getD (slots, [])).1⟩ with
        | some dom0 =>
          match eval b (trimFor b ⟨inst, fresh (vds (og.getD (slots, [])).1) dom0 ::
              (og.getD (slots, [])).1⟩) with
          | some body =>
            match inf body with
            | some (.val t) =>
              walkP wh inf chk
                (.val (substVs ((vds (og.getD (slots, [])).1, a) :: (og.getD (slots, [])).2) t))
                none as
            | some (.lamTy ty' b' inst' slots') =>
              walkP wh inf chk
                (.lamTy ty' b' inst'
                  (substVss ((vds (og.getD (slots, [])).1, a) :: (og.getD (slots, [])).2) slots'))
                (some (slots', (vds (og.getD (slots, [])).1, a) :: (og.getD (slots, [])).2)) as
            | none => none
          | none => none
        | none => none
      | _ => none
    | _, _ => none

/-- The walk from a head's type value. -/
def walkM (wh : Val → Option Val) (inf : Val → Option TVal)
    (chk : Val → TVal → Val → Option Bool) (T : TVal) (as : List Val) : Option TVal :=
  walkP wh inf chk T none as

theorem walkP_sound {env : Env} (m : EnvModel V env) {wh : Val → Option Val}
    {inf : Val → Option TVal} {chk : Val → TVal → Val → Option Bool}
    (hwh : RedFn m d wh) (hinf : ∀ d, InfFn m d inf) (hchk : ChkFn m d chk) :
    ∀ (as : List Val) (T : TVal) (og : Pend) (T' : TVal) (f : Expr), TClaim m.M d f T →
      T.GoodAt env d → PendInv m d f T og →
      Goods env d as → walkP wh inf chk T og as = some T' →
      TClaim m.M d (Expr.mkAppN f (rbs as)) T' ∧ T'.GoodAt env d
  | [], T, og, T', f, hT, hG, _, _, h => by
    cases T <;> (rw [walkP] at h; obtain rfl := Option.some.inj h; exact ⟨hT, hG⟩)
  | a :: as, .val t, og, T', f, hT, hG, _, has, h => by
    have ha := has a List.mem_cons_self
    have hrest : Goods env d as := fun x hx => has x (List.mem_cons_of_mem _ hx)
    rw [walkP] at h
    split at h
    · rename_i ty b inst slots hw
      obtain ⟨hred, hpG⟩ := hwh t _ hG hw
      have hc := Clo.of_pi hpG
      split at h
      · rename_i dom Ta hdom hTa
        obtain ⟨hd1, hdG⟩ := hc.dom hdom
        obtain ⟨hTa1, hTa2⟩ := hinf d a Ta ha hTa
        split at h
        · rename_i hck
          have hcA := hchk a Ta dom ha hdG hTa1 hTa2 hck
          split at h
          · rename_i t' ht'
            obtain ⟨hb1, hbG⟩ := hc.body ha ht'
            have hrb : (Val.pi ty b inst slots).rb = .forallE dom.rb
                ((b.instantiateLevelParams inst.ps inst.us).instantiateList (rbs slots) 1) := by
              rw [Val.rb, clos_forallE, hd1]
            rw [hrb] at hred
            have hrow : TClaim m.M d (.app f a.rb) (.val t') := by
              show InferAt m.M d (.app f a.rb) t'.rb
              rw [hb1]
              exact fun φ => Infer.app_chk (hT φ) (hred φ) (hcA φ)
            exact walkP_sound m hwh hinf hchk as (.val t') none T' (.app f a.rb) hrow hbG
              trivial hrest h
          · exact nomatch h
        · exact nomatch h
      · exact nomatch h
    · exact nomatch h
  | a :: as, .lamTy ty b inst slots, og, T', f, hT, hG, hI, has, h => by
    have ha := has a List.mem_cons_self
    have hrest : Goods env d as := fun x hx => has x (List.mem_cons_of_mem _ hx)
    have hc := Clo.of_lam hG
    rw [walkP] at h
    generalize hog : og.getD (slots, []) = p at h
    obtain ⟨s0, σ⟩ := p
    have hP : PendOk m d f ty b inst slots s0 σ := pend_get m hT hG hI hog
    split at h
    · rename_i dom Ta hdom hTa
      obtain ⟨hd1, hdG⟩ := hc.dom hdom
      obtain ⟨hTa1, hTa2⟩ := hinf d a Ta ha hTa
      split at h
      · rename_i hck
        have hcA := hchk a Ta dom ha hdG hTa1 hTa2 hck
        split at h
        · rename_i dom0 hdom0
          split at h
          · rename_i body hbody
            have hbG := lamTy_body hP.root hdom0 hbody
            split at h
            · rename_i t hTb
              obtain ⟨hTb1, hTb2⟩ := hinf _ body _ hbG hTb
              obtain ⟨h1, h2⟩ :=
                lamTy_substs_val m hT hG hP ha hdom hcA hdom0 hbody hTb1 hTb2
              exact walkP_sound m hwh hinf hchk as (.val _) none T' (.app f a.rb) h1 h2 trivial hrest h
            · rename_i ty' b' inst' slots' hTb
              obtain ⟨hTb1, hTb2⟩ := hinf _ body _ hbG hTb
              obtain ⟨h1, h2, h3⟩ :=
                lamTy_substs_lam m hT hG hP ha hdom hcA hdom0 hbody hTb1 hTb2
              exact walkP_sound m hwh hinf hchk as (.lamTy _ _ _ _) (some (_, _)) T' (.app f a.rb) h1 h2 h3 hrest h
            · exact nomatch h
          · exact nomatch h
        · exact nomatch h
      · exact nomatch h
    · exact nomatch h

theorem walkM_sound {env : Env} (m : EnvModel V env) {wh : Val → Option Val}
    {inf : Val → Option TVal} {chk : Val → TVal → Val → Option Bool}
    (hwh : RedFn m d wh) (hinf : ∀ d, InfFn m d inf) (hchk : ChkFn m d chk)
    (as : List Val) (T T' : TVal) (f : Expr) (hT : TClaim m.M d f T) (hG : T.GoodAt env d)
    (has : Goods env d as) (h : walkM wh inf chk T as = some T') :
    TClaim m.M d (Expr.mkAppN f (rbs as)) T' ∧ T'.GoodAt env d :=
  walkP_sound m hwh hinf hchk as T none T' f hT hG (by cases T <;> trivial) has h

/-! ## `let` -/

/-- A thunk over `let _ : ty := v; b`: the value is typed and checked against the declared
type (a sort's member), and the body is typed with the VALUE bound. -/
def inferLet (wh : Val → Option Val) (inf : Val → Option TVal)
    (chk : Val → TVal → Val → Option Bool) (ty v b : Expr) (inst : Inst) (slots : List Val) :
    Option TVal :=
  match eval v ⟨inst, slots⟩, eval ty ⟨inst, slots⟩ with
  | some x, some A =>
    match inf x, (inf A).bind (ensureSort wh) with
    | some Tx, some _ =>
      match chk x Tx A with
      | some true =>
        match eval b (trimFor b ⟨inst, x :: slots⟩) with
        | some body => inf body
        | none => none
      | _ => none
    | _, _ => none
  | _, _ => none

theorem inferLet_sound {env : Env} (m : EnvModel V env) {wh : Val → Option Val}
    {inf : Val → Option TVal} {chk : Val → TVal → Val → Option Bool} (hinf : InfFn m d inf)
    {ty v b : Expr} {inst : Inst} {slots : List Val} {T : TVal}
    (hv : (Val.thunk (.letE ty v b) inst slots).GoodAt env d)
    (h : inferLet wh inf chk ty v b inst slots = some T) :
    TClaim m.M d (Val.thunk (.letE ty v b) inst slots).rb T ∧ T.GoodAt env d := by
  have hwf := hv.wf
  have hres := hv.res
  have hbl := hv.below
  rw [Val.WF] at hwf
  rw [Val.Res] at hres
  rw [Val.Below] at hbl
  have hr := hres.1
  simp only [Verify.Res, Expr.constsResolve, Bool.and_eq_true] at hr
  have hF := hbl.1
  simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hF
  unfold inferLet at h
  split at h
  · rename_i x A hx hA
    obtain ⟨hx1, hxG⟩ := eval_good (fr := ⟨inst, slots⟩) ⟨hwf.2, hwf.1.letVal⟩ hr.1.2 hF.1.2
      hres.2 hbl.2 hx
    split at h
    · rename_i Tx _ hTx _
      obtain ⟨hTx1, -⟩ := hinf x Tx hxG hTx
      split at h
      · split at h
        · rename_i body hbody
          obtain ⟨hb1, hbG⟩ := evalTrim_good (fr := ⟨inst, x :: slots⟩)
            ⟨by rw [WFs]; exact ⟨hxG.wf, hwf.2⟩, hwf.1.letBody hxG.nd⟩ hr.2 hF.2
            (by rw [Ress]; exact ⟨hxG.res, hres.2⟩) (by rw [Belows]; exact ⟨hxG.below, hbl.2⟩)
            hbody
          obtain ⟨hT1, hT2⟩ := hinf body T hbG h
          refine ⟨?_, hT2⟩
          have hb1' : body.rb = ((b.instantiateLevelParams inst.ps inst.us).instantiateList
              (rbs slots) 1).instantiate1 x.rb := by
            rw [hb1]
            show clos b inst (rbs (x :: slots)) = _
            rw [rbs, clos_cons]
          have hrb : (Val.thunk (.letE ty v b) inst slots).rb = .letE (clos ty inst (rbs slots))
              x.rb ((b.instantiateLevelParams inst.ps inst.us).instantiateList (rbs slots) 1) := by
            rw [Val.rb, clos_letE, hx1]; rfl
          have hgb := hT1.graded
          rw [hb1'] at hgb
          refine TClaim.transport (e' := body.rb) ?_ hT1
          rw [hrb, hb1']
          exact fun φ => SameSem.zeta (hTx1.graded φ) (hgb φ)
        · exact nomatch h
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h

/-! ## Checking a λ against a `∀` -/

/-- The level of the variable at which a λ-closure over `slots`, the type of `a`, is compared
with the type `A`. -/
def lamLevel (a A : Val) (slots : List Val) : Nat := max (max a.vd A.vd) (vds slots)

/-- **A subject whose type is that of a λ-closure, against a type**: the type reduces to a
`∀`, the domains convert, and the λ's body under a fresh variable, with its own inferred type,
is checked (`rec`) against the codomain under the same variable. -/
def checkLam (cv : Val → Val → Option Bool) (wh : Val → Option Val) (inf : Val → Option TVal)
    (rec : Val → TVal → Val → Option Bool) (a : Val) (ty b : Expr) (inst : Inst)
    (slots : List Val) (A : Val) : Option Bool :=
  match wh A with
  | some (.pi ty' b' inst' slots') =>
    match eval ty ⟨inst, slots⟩, eval ty' ⟨inst', slots'⟩ with
    | some dom, some dom' =>
      match cv dom dom' with
      | some true =>
        match eval b (trimFor b ⟨inst, fresh (lamLevel a A slots) dom :: slots⟩),
            eval b' (trimFor b' ⟨inst', fresh (lamLevel a A slots) dom :: slots'⟩) with
        | some body, some cod =>
          match inf body with
          | some Tb => rec body Tb cod
          | none => none
        | _, _ => none
      | some false => some false
      | none => none
    | _, _ => none
  | some _ => some false
  | none => none

/-- The claim of a conversion function at a depth. -/
def ConvFn {env : Env} (m : EnvModel V env) (d : Nat) (cv : Val → Val → Option Bool) : Prop :=
  ∀ a b, a.GoodAt env d → b.GoodAt env d → cv a b = some true → ConvAt m.M d a.rb b.rb

theorem checkLam_sound {env : Env} (m : EnvModel V env) {cv : Val → Val → Option Bool}
    {wh : Val → Option Val} {inf : Val → Option TVal} {rec : Val → TVal → Val → Option Bool}
    (hcv : ∀ d, ConvFn m d cv) (hwh : ∀ d, RedFn m d wh) (hinf : ∀ d, InfFn m d inf)
    (hrec : ∀ d, ChkFn m d rec) {a A : Val} {ty b : Expr} {inst : Inst} {slots : List Val}
    (ha : a.GoodAt env d) (hA : A.GoodAt env d)
    (hT : SameAt m.M d a.rb (Val.lam ty b inst slots).rb)
    (hG : (Val.lam ty b inst slots).GoodAt env d)
    (h : checkLam cv wh inf rec a ty b inst slots A = some true) : ChkAt m.M d a.rb A.rb := by
  have hl : lamLevel a A slots ≤ d := by
    have h1 := ha.below.vd_le
    have h2 := hA.below.vd_le
    have h3 := hG.below.vd_le
    rw [Val.vd] at h3
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨h1, h2⟩, h3⟩
  have hal : a.GoodAt env (lamLevel a A slots) :=
    ha.at_vd.mono (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
  have hAl : A.GoodAt env (lamLevel a A slots) :=
    hA.at_vd.mono (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
  have hGl : (Val.lam ty b inst slots).GoodAt env (lamLevel a A slots) := by
    have := hG.at_vd
    rw [Val.vd] at this
    exact this.mono (Nat.le_max_right _ _)
  have hc := Clo.of_lam hGl
  unfold checkLam at h
  split at h
  · rename_i ty' b' inst' slots' hw
    obtain ⟨hred, hpG⟩ := hwh _ A _ hAl hw
    have hc' := Clo.of_pi hpG
    split at h
    · rename_i dom dom' hdom hdom'
      obtain ⟨hd1, hdG⟩ := hc.dom hdom
      obtain ⟨hd1', hdG'⟩ := hc'.dom hdom'
      split at h
      · rename_i hconv
        have hconv' := hcv _ dom dom' hdG hdG' hconv
        split at h
        · rename_i body cod hbody hcod
          obtain ⟨hb1, hbG⟩ := (hc.mono (Nat.le_succ _)).body (fresh_good hdG) hbody
          obtain ⟨hcd1, hcdG⟩ := (hc'.mono (Nat.le_succ _)).body (fresh_good hdG) hcod
          split at h
          · rename_i Tb hTb
            obtain ⟨hTb1, hTb2⟩ := hinf _ body Tb hbG hTb
            have hck := hrec _ body Tb cod hbG hcdG hTb1 hTb2 h
            rw [hb1, hcd1, fresh_rb] at hck
            have hrb : (Val.lam ty b inst slots).rb = .lam dom.rb
                ((b.instantiateLevelParams inst.ps inst.us).instantiateList (rbs slots) 1) := by
              rw [Val.rb, clos_lam, hd1]
            have hrb' : (Val.pi ty' b' inst' slots').rb = .forallE dom'.rb
                ((b'.instantiateLevelParams inst'.ps inst'.us).instantiateList (rbs slots')
                  1) := by
              rw [Val.rb, clos_forallE, hd1']
            have hsl := SameAt.lower hT (hGl.below.wscoped _) hl
            rw [hrb] at hsl
            rw [hrb'] at hred
            exact ChkAt.mono (l := lamLevel a A slots)
              (fun φ => ChkSem.red (hred φ) (ChkSem.lam (hsl φ) (hconv' φ) (hck φ)))
              (hal.below.wscoped _) (hAl.below.wscoped _) hl
          · exact nomatch h
        · exact nomatch h
      · exact nomatch h
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h
  · exact nomatch h

end NM
