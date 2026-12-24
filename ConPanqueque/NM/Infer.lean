import ConPanqueque.NM.InferKit
import ConPanqueque.NM.OracleKit
import ConLeche.Model.Rules.InferSoundStr
import ConLeche.Model.Rules.InferSoundByte

/-!
# NM/Infer: type inference of the memo-free machine, at the full grade

`inferM O env n v` is the type of the VALUE `v` (inference of a node under a frame is inference
of its value: `eval` is lazy, a thunk is typed by its node's shape), with every check the model
needs: level arity at constants, binder domains are sorts, λ bodies typed under a fresh
variable, every argument CHECKED against the domain, `let` values typed.

**Type values.**  The type of a λ-closure is not a value: it is `TVal.lamTy`, the closure
itself (PROTOTYPE-SPEC's `V_LAMTY`; PROOF-ARCH §7 problem 2).  Its claim is not a membership
but `SameAt`: "the subject is graded and equals this checked λ".  It is consumed in two ways,
neither of which builds a codomain:

* applied to an argument (a β-redex in a term): the argument is checked against the λ's
  domain and the BODY is typed with the argument bound (`SameSem.beta`; PROOF-ARCH §8.1
  variant B, so there is no `subst` on values);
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

/-! ## The telescope walk -/

/-- **The type of a head applied to argument VALUES**: at a type value, reduce to a `∀`, check
the argument against the domain, continue at the codomain under the argument; at the type of a
λ-closure, check the argument against the λ's domain and type the body under the argument. -/
def walkM (wh : Val → Option Val) (inf : Val → Option TVal)
    (chk : Val → TVal → Val → Option Bool) : TVal → List Val → Option TVal
  | T, [] => some T
  | .val t, a :: as =>
    match wh t with
    | some (.pi ty b inst slots) =>
      match eval ty ⟨inst, slots⟩, inf a with
      | some dom, some Ta =>
        match chk a Ta dom with
        | some true =>
          match eval b (trimFor b ⟨inst, a :: slots⟩) with
          | some t' => walkM wh inf chk (.val t') as
          | none => none
        | _ => none
      | _, _ => none
    | _ => none
  | .lamTy ty b inst slots, a :: as =>
    match eval ty ⟨inst, slots⟩, inf a with
    | some dom, some Ta =>
      match chk a Ta dom with
      | some true =>
        match eval b (trimFor b ⟨inst, a :: slots⟩) with
        | some body =>
          match inf body with
          | some T' => walkM wh inf chk T' as
          | none => none
        | none => none
      | _ => none
    | _, _ => none

theorem walkM_sound {env : Env} (m : EnvModel V env) {wh : Val → Option Val}
    {inf : Val → Option TVal} {chk : Val → TVal → Val → Option Bool}
    (hwh : RedFn m d wh) (hinf : InfFn m d inf) (hchk : ChkFn m d chk) :
    ∀ (as : List Val) (T T' : TVal) (f : Expr), TClaim m.M d f T → T.GoodAt env d →
      Goods env d as → walkM wh inf chk T as = some T' →
      TClaim m.M d (Expr.mkAppN f (rbs as)) T' ∧ T'.GoodAt env d
  | [], T, T', f, hT, hG, _, h => by
    cases T <;> (rw [walkM] at h; obtain rfl := Option.some.inj h; exact ⟨hT, hG⟩)
  | a :: as, .val t, T', f, hT, hG, has, h => by
    have ha := has a List.mem_cons_self
    have hrest : Goods env d as := fun x hx => has x (List.mem_cons_of_mem _ hx)
    rw [walkM] at h
    split at h
    · rename_i ty b inst slots hw
      obtain ⟨hred, hpG⟩ := hwh t _ hG hw
      have hc := Clo.of_pi hpG
      split at h
      · rename_i dom Ta hdom hTa
        obtain ⟨hd1, hdG⟩ := hc.dom hdom
        obtain ⟨hTa1, hTa2⟩ := hinf a Ta ha hTa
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
            exact walkM_sound m hwh hinf hchk as (.val t') T' (.app f a.rb) hrow hbG hrest h
          · exact nomatch h
        · exact nomatch h
      · exact nomatch h
    · exact nomatch h
  | a :: as, .lamTy ty b inst slots, T', f, hT, hG, has, h => by
    have ha := has a List.mem_cons_self
    have hrest : Goods env d as := fun x hx => has x (List.mem_cons_of_mem _ hx)
    have hc := Clo.of_lam hG
    rw [walkM] at h
    split at h
    · rename_i dom Ta hdom hTa
      obtain ⟨hd1, hdG⟩ := hc.dom hdom
      obtain ⟨hTa1, hTa2⟩ := hinf a Ta ha hTa
      split at h
      · rename_i hck
        have hcA := hchk a Ta dom ha hdG hTa1 hTa2 hck
        split at h
        · rename_i body hbody
          obtain ⟨hb1, hbG⟩ := hc.body ha hbody
          split at h
          · rename_i T1 hT1
            obtain ⟨hT11, hT12⟩ := hinf body T1 hbG hT1
            have hrb : (Val.lam ty b inst slots).rb = .lam dom.rb
                ((b.instantiateLevelParams inst.ps inst.us).instantiateList (rbs slots) 1) := by
              rw [Val.rb, clos_lam, hd1]
            have hT' : SameAt m.M d f (.lam dom.rb
                ((b.instantiateLevelParams inst.ps inst.us).instantiateList (rbs slots) 1)) := by
              rw [← hrb]; exact hT
            have hsame : SameAt m.M d (.app f a.rb) body.rb := by
              rw [hb1]
              exact fun φ => SameSem.beta (hT' φ) (hcA φ)
            exact walkM_sound m hwh hinf hchk as T1 T' (.app f a.rb)
              (TClaim.transport hsame hT11) hT12 hrest h
          · exact nomatch h
        · exact nomatch h
      · exact nomatch h
    · exact nomatch h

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

/-! ## The machine -/

section Machine
variable (O : Oracle) (env : Env)

/-- **One step of inference**, by the shape of the value. -/
def inferStep (wh : Val → Option Val) (inf : Val → Option TVal)
    (chk : Val → TVal → Val → Option Bool) : Val → Option TVal
  | .dummy => none
  | .sort u => some (.val (.sort (.succ u)))
  | .lit l => (litType env l).map .val
  | .const c us => (constType env c us).map .val
  | .var _ ty => some (.val ty)
  | .pi ty b inst slots => inferPi wh inf ty b inst slots
  | .lam ty b inst slots => inferLam wh inf ty b inst slots
  | .app h args =>
    match inf h with
    | some Th => walkM wh inf chk Th args
    | none => none
  | .proj _ _ _ => none
  | .thunk (.letE ty v b) inst slots => inferLet wh inf chk ty v b inst slots
  | .thunk e inst slots =>
    match evalHeadArgs e ⟨inst, slots⟩ with
    | some (h, args) =>
      match inf h with
      | some Th => walkM wh inf chk Th args
      | none => none
    | none => none

mutual
/-- **`infer_val_full`**, without memo: the type value of a value, every check run. -/
def inferM : Nat → Val → Option TVal
  | 0, _ => none
  | n + 1, v => inferStep env (whnfM O env n) (inferM n) (checkM n) v
/-- **The comparison of an inferred type value with a type** (`check_arg`): conversion, or the
λ-against-`∀` check. -/
def checkM : Nat → Val → TVal → Val → Option Bool
  | 0, _, _, _ => none
  | _ + 1, _, .val ta, A => O.conv ta A
  | n + 1, a, .lamTy ty b inst slots, A =>
    checkLam O.conv (whnfM O env n) (inferM n) (checkM n) a ty b inst slots A
end

end Machine

theorem inferStep_sound {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    {wh : Val → Option Val} {inf : Val → Option TVal} {chk : Val → TVal → Val → Option Bool}
    (hwh : ∀ d, RedFn m d wh) (hinf : ∀ d, InfFn m d inf) (hchk : ∀ d, ChkFn m d chk)
    {v : Val} {T : TVal} (hv : v.GoodAt env d) (h : inferStep env wh inf chk v = some T) :
    TClaim m.M d v.rb T ∧ T.GoodAt env d := by
  have spine : ∀ (hd : Val) (args : List Val), v.rb = Expr.mkAppN hd.rb (rbs args) →
      hd.GoodAt env d → Goods env d args →
      (match inf hd with
        | some Th => walkM wh inf chk Th args
        | none => none) = some T → TClaim m.M d v.rb T ∧ T.GoodAt env d := by
    intro hd args hrb hhd hargs h
    split at h
    · rename_i Th hTh
      obtain ⟨h1, h2⟩ := hinf d hd Th hhd hTh
      rw [hrb]
      exact walkM_sound m (hwh d) (hinf d) (hchk d) args Th T hd.rb h1 h2 hargs h
    · exact nomatch h
  unfold inferStep at h
  split at h
  · exact nomatch h
  · obtain rfl := Option.some.inj h
    exact ⟨fun φ => Infer.sort_sound, ⟨⟨trivial, rfl, trivial⟩, trivial⟩⟩
  · rw [Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    exact litType_sound m hin ht
  · rw [Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    exact constType_sound m ht
  · rename_i l ty
    obtain rfl := Option.some.inj h
    have hwf := hv.wf
    have hres := hv.res
    have hbl := hv.below
    rw [Val.WF] at hwf
    rw [Val.Res] at hres
    rw [Val.Below] at hbl
    refine ⟨fun φ => ?_, ⟨⟨hwf.1, hwf.2, hres⟩, hbl.2.mono (Nat.le_of_lt hbl.1) _⟩⟩
    rw [Val.rb]
    exact Infer.fvar_sound hbl.1
  · exact inferPi_sound m hwh hinf hv h
  · exact inferLam_sound m hwh hinf hv h
  · rename_i hd args
    obtain ⟨h1, h2⟩ := app_good_inv hv
    exact spine hd args (by rw [Val.rb]) h1 h2 h
  · exact nomatch h
  · exact inferLet_sound m (hinf d) hv h
  · rename_i e inst slots _
    split at h
    · rename_i hd args hs
      obtain ⟨h1, h2, h3⟩ := Val.spine?_good (v := .thunk e inst slots) hv hs
      exact spine hd args h1 h2 h3 h
    · exact nomatch h

/-- **Inference and checking are sound**, at every fuel and at every depth, relative to an
oracle sound at every depth. -/
theorem infer_check_sound {O : Oracle} {env : Env} (m : EnvModel V env)
    (hin : ∀ φ, RulesInputs m φ) (hO : ∀ d, O.Sound m d) : ∀ n : Nat,
    (∀ d, InfFn m d (inferM O env n)) ∧ (∀ d, ChkFn m d (checkM O env n)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun d v T _ h => ?_, fun d a Ta A _ _ _ _ h => ?_⟩
    · rw [inferM] at h; exact nomatch h
    · rw [checkM] at h; exact nomatch h
  | succ n ih =>
    obtain ⟨ihI, ihC⟩ := ih
    have hwh : ∀ d, RedFn m d (whnfM O env n) := fun d x y hx hxy =>
      whnf_sound m hin (hO d) hx hxy
    refine ⟨fun d v T hv h => ?_, fun d a Ta A ha hA hT hG h => ?_⟩
    · rw [inferM] at h
      exact inferStep_sound m hin hwh ihI ihC hv h
    · cases Ta with
      | val ta =>
        rw [checkM] at h
        exact fun φ => ChkSem.of_infer (hT φ) ((hO d).conv hG hA h φ)
      | lamTy ty b inst slots =>
        rw [checkM] at h
        exact checkLam_sound m (fun d a b ha hb hab => (hO d).conv ha hb hab) hwh ihI ihC ha hA
          hT hG h

theorem inferM_sound {O : Oracle} {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    (hO : ∀ d, O.Sound m d) {n : Nat} {v : Val} {T : TVal} (hv : v.GoodAt env d)
    (h : inferM O env n v = some T) : TClaim m.M d v.rb T ∧ T.GoodAt env d :=
  (infer_check_sound m hin hO n).1 d v T hv h

end NM

#print axioms NM.infer_check_sound
