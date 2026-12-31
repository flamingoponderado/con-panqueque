import ConPanqueque.NM.Conv
import ConPanqueque.NM.Orgs
import ConPanqueque.NM.S.Monad

/-!
# NM/S/Kit: the claims of the stateful machine's functions

The stateful counterparts of `RedFn`, `AppFn`, `InfFn`, `ChkFn`, `ConvFn`, `IoFn`, `RowsFn`,
`TCvFn`, `UFn`, `UlFn` and of `Oracle`/`Oracle.Sound`: the same claims as postconditions of a
`Triple` over an arbitrary state `σ` with invariant `I`.  A function that returns a verdict
claims something of `true` only; every function keeps the invariant whatever it returns.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V] {σ : Type}

/-- The claim of a reduction function. -/
def RedFnS {env : Env} (m : EnvModel V env) (d : Nat) (I : σ → Prop) (f : Val → M σ Val) :
    Prop :=
  ∀ x, x.GoodAt env d → Triple I (f x) fun y => RedAt m.M d x.rb y.rb ∧ y.GoodAt env d

/-- The claim of an application function. -/
def AppFnS {env : Env} (m : EnvModel V env) (d : Nat) (I : σ → Prop)
    (ap : Val → List Val → M σ Val) : Prop :=
  ∀ f args, f.GoodAt env d → Goods env d args →
    Triple I (ap f args) fun r => RedAt m.M d (Expr.mkAppN f.rb (rbs args)) r.rb ∧ r.GoodAt env d

/-- The claim of an inference function at a depth. -/
def InfFnS {env : Env} (m : EnvModel V env) (d : Nat) (I : σ → Prop) (inf : Val → M σ TVal) :
    Prop :=
  ∀ v, v.GoodAt env d → Triple I (inf v) fun T => TClaim m.M d v.rb T ∧ T.GoodAt env d

/-- The claim of an inference function that returns the type WITH the origin of a λ-type
(PROOF-ARCH §20.2): the claim of `InfFnS`, and the origin's invariant for THIS subject. -/
def InfPFnS {env : Env} (m : EnvModel V env) (d : Nat) (I : σ → Prop)
    (infp : Val → M σ (TVal × Pend)) : Prop :=
  ∀ v, v.GoodAt env d → Triple I (infp v) fun p =>
    TClaim m.M d v.rb p.1 ∧ p.1.GoodAt env d ∧ PendInv m d v.rb p.1 p.2

/-- The claim of an inference function that is told which node, under which frame, its subject
is the value of (the node walk of inference types the node; PO-35, L2-ARCH decision 7). -/
def InfEFnS {env : Env} (m : EnvModel V env) (d : Nat) (I : σ → Prop)
    (inf : Expr → Frame → Val → M σ TVal) : Prop :=
  ∀ e fr v, EvOk env d e fr → eval e fr = some v → v.GoodAt env d →
    Triple I (inf e fr v) fun T => TClaim m.M d v.rb T ∧ T.GoodAt env d

/-- The value walk: the node is ignored. -/
theorem InfFnS.toE {env : Env} {m : EnvModel V env} {d : Nat} {I : σ → Prop}
    {inf : Val → M σ TVal} (h : InfFnS m d I inf) : InfEFnS m d I fun _ _ v => inf v :=
  fun _ _ v _ _ hv => h v hv

/-- The arguments of a spine walk: each value with the computation of its type. -/
def ArgsOk {env : Env} (m : EnvModel V env) (d : Nat) (I : σ → Prop)
    (as : List (Val × M σ TVal)) : Prop :=
  ∀ a ∈ as, a.1.GoodAt env d ∧
    Triple I a.2 fun T => TClaim m.M d a.1.rb T ∧ T.GoodAt env d

/-- The type without its origin. -/
def dropOg (infp : Val → M σ (TVal × Pend)) (v : Val) : M σ TVal :=
  infp v >>= fun p => pure p.1

theorem InfPFnS.drop {env : Env} {m : EnvModel V env} {d : Nat} {I : σ → Prop}
    {infp : Val → M σ (TVal × Pend)} (h : InfPFnS m d I infp) : InfFnS m d I (dropOg infp) :=
  fun v hv => Triple.bind (h v hv) fun _ hp => Triple.pure ⟨hp.1, hp.2.1⟩

/-- The claim of a checking function at a depth. -/
def ChkFnS {env : Env} (m : EnvModel V env) (d : Nat) (I : σ → Prop)
    (chk : Val → TVal → Val → M σ Bool) : Prop :=
  ∀ a Ta A, a.GoodAt env d → A.GoodAt env d → TClaim m.M d a.rb Ta → Ta.GoodAt env d →
    Triple I (chk a Ta A) fun r => r = true → ChkAt m.M d a.rb A.rb

/-- The claim of a conversion function at a depth. -/
def ConvFnS {env : Env} (m : EnvModel V env) (d : Nat) (I : σ → Prop)
    (cv : Val → Val → M σ Bool) : Prop :=
  ∀ a b, a.GoodAt env d → b.GoodAt env d →
    Triple I (cv a b) fun r => r = true → ConvAt m.M d a.rb b.rb

/-- **The identity shortcut of a conversion** (`if d != d2 { cv(d, d2, 0) }` in `check_lam`,
`nm-pancake/src/13_tc.pk`): identical values are convertible, the conversion is not called. -/
def idConv (cv : Val → Val → M σ Bool) (a b : Val) : M σ Bool :=
  if a = b then pure true else cv a b

theorem idConv_fn {env : Env} {m : EnvModel V env} {d : Nat} {I : σ → Prop}
    {cv : Val → Val → M σ Bool} (h : ConvFnS m d I cv) : ConvFnS m d I (idConv cv) := by
  intro a b ha hb
  unfold idConv
  split
  · rename_i hab
    subst hab
    exact Triple.pure fun _ φ => DefEq.refl_sound
  · exact h a b ha hb

/-- **The identity shortcut of a check** (`check_arg`: `ta == d`; `check_lam`: `tb != cod`):
a type value identical to the expected type is accepted, the check is not called. -/
def idChk (chk : Val → TVal → Val → M σ Bool) (a : Val) (Ta : TVal) (A : Val) : M σ Bool :=
  match Ta with
  | .val ta => if ta = A then pure true else chk a (.val ta) A
  | .lamTy ty b inst slots => chk a (.lamTy ty b inst slots) A

theorem idChk_fn {env : Env} {m : EnvModel V env} {d : Nat} {I : σ → Prop}
    {chk : Val → TVal → Val → M σ Bool} (h : ChkFnS m d I chk) : ChkFnS m d I (idChk chk) := by
  intro a Ta A ha hA hT hG
  cases Ta with
  | val ta =>
    show Triple I (if ta = A then pure true else chk a (.val ta) A) _
    split
    · rename_i hab
      subst hab
      exact Triple.pure fun _ φ => ChkSem.of_infer (hT φ) DefEq.refl_sound
    · exact h a _ A ha hA hT hG
  | lamTy ty b inst slots => exact h a _ A ha hA hT hG

/-- The claim of an io-grade inference function at a depth. -/
def IoFnS {env : Env} (m : EnvModel V env) (d : Nat) (I : σ → Prop) (f : Val → M σ Val) : Prop :=
  ∀ v, v.GoodAt env d → Triple I (f v) fun t => InferIOAt m.M d v.rb t.rb ∧ t.GoodAt env d

/-- What the rows of a guard must show. -/
def RowsFnS {env : Env} (m : EnvModel V env) (I : σ → Prop)
    (rows : ProjEntry → List Level → Level → M σ Bool) : Prop :=
  ∀ entry us g, Triple I (rows entry us g) fun r => r = true →
    ∃ rs, projGuardRows env.find? entry us = some rs ∧
      ∀ φ, GuardRowsSem (env := env) m.M φ g rs

/-- A stateful conversion function: two values and the type they are compared at, if any. -/
abbrev CvS (σ : Type) := Val → Val → Option Val → M σ Bool

/-- The claim of a conversion function at a depth. -/
def TCvFnS {env : Env} (m : EnvModel V env) (d : Nat) (I : σ → Prop) (cv : CvS σ) : Prop :=
  ∀ a b A, a.GoodAt env d → b.GoodAt env d → (∀ T, A = some T → T.GoodAt env d) →
    Triple I (cv a b A) fun r => r = true → TcAt m.M d a.rb b.rb (A.map Val.rb)

/-- The claim of the unconditional comparison at a depth. -/
def UFnS {env : Env} (m : EnvModel V env) (d : Nat) (I : σ → Prop) (cu : Val → Val → M σ Bool) :
    Prop :=
  ∀ a b, a.GoodAt env d → b.GoodAt env d →
    Triple I (cu a b) fun r => r = true → EqUAt m.M d a.rb b.rb

/-- **The claim of the origin hook** (`rc e fr` runs where `eval e fr` is called; PROOF-ARCH
§20.1): it keeps the invariant wherever the evaluation's side conditions hold.  It returns
nothing; `fun _ _ => pure ()` is the machine without origins. -/
def RecFnS (env : Env) (I : σ → Prop) (rc : Expr → Frame → M σ Unit) : Prop :=
  ∀ d e fr, EvOk env d e fr → Triple I (rc e fr) fun _ => True

/-- A rule that is tried unless a choice `pk` says no (not `0`); then the answer is `false`,
which is no claim. -/
def tryS (pk : M σ Nat) (c : M σ Bool) : M σ Bool :=
  pk >>= fun n => if n = 0 then c else pure false

theorem tryS_spec {I : σ → Prop} {pk : M σ Nat} (hpk : Triple I pk fun _ => True)
    {c : M σ Bool} {Q : Prop} (h : Triple I c fun r => r = true → Q) :
    Triple I (tryS pk c) fun r => r = true → Q := by
  unfold tryS
  refine Triple.bind hpk fun n _ => ?_
  split
  · exact h
  · exact Triple.pure fun h => nomatch h

/-- The claim of a comparison of the field `i` of two structures of `s`. -/
def PjFnS {env : Env} (m : EnvModel V env) (d : Nat) (I : σ → Prop)
    (pj : Name → Nat → Val → Val → M σ Bool) : Prop :=
  ∀ s i a b, a.GoodAt env d → b.GoodAt env d →
    Triple I (pj s i a b) fun r => r = true →
      ConvAt m.M d (Val.proj s i a).rb (Val.proj s i b).rb

/-- The claim of a unit-likeness test, at every depth. -/
def UlFnS {env : Env} (m : EnvModel V env) (I : σ → Prop) (ul : Val → M σ Bool) : Prop :=
  ∀ d T, T.GoodAt env d → Triple I (ul T) fun r => r = true → ∀ φ, UnitLikeSem m.M φ d T.rb

theorem TCvFnS.conv {env : Env} {m : EnvModel V env} {d : Nat} {I : σ → Prop} {cv : CvS σ}
    (h : TCvFnS m d I cv) {a b : Val} (ha : a.GoodAt env d) (hb : b.GoodAt env d) :
    Triple I (cv a b none) fun r => r = true → ConvAt m.M d a.rb b.rb :=
  h a b none ha hb (fun _ h => nomatch h)

theorem TCvFnS.typed {env : Env} {m : EnvModel V env} {d : Nat} {I : σ → Prop} {cv : CvS σ}
    (h : TCvFnS m d I cv) {a b T : Val} (ha : a.GoodAt env d) (hb : b.GoodAt env d)
    (hT : T.GoodAt env d) :
    Triple I (cv a b (some T)) fun r => r = true → ∀ φ, DefEqExpandSem m.M φ d a.rb b.rb T.rb :=
  h a b (some T) ha hb (fun _ h => by cases h; exact hT)

/-- **The operations weak-head reduction calls**, stateful (`Oracle`). -/
structure OracleS (σ : Type) where
  conv : Val → Val → M σ Bool
  check : Val → Val → M σ Bool
  inferIO : Val → M σ Val
  isProof : Val → M σ Bool
  case3 : Bool → Name → List Level → M σ Bool
  majorIsProof : Name → Val → M σ Bool

/-- **What the stateful oracle's answers mean** at one depth (`Oracle.Sound`), and that every
field keeps the invariant (also `majorIsProof`, which claims nothing). -/
structure OracleS.Sound (O : OracleS σ) {env : Env} (m : EnvModel V env) (d : Nat)
    (I : σ → Prop) : Prop where
  conv : ∀ {a b : Val}, a.GoodAt env d → b.GoodAt env d →
    Triple I (O.conv a b) fun r => r = true → ConvAt m.M d a.rb b.rb
  check : ∀ {a A : Val}, a.GoodAt env d → A.GoodAt env d →
    Triple I (O.check a A) fun r => r = true → ChkAt m.M d a.rb A.rb
  inferIO : ∀ {v : Val}, v.GoodAt env d →
    Triple I (O.inferIO v) fun t => InferIOAt m.M d v.rb t.rb ∧ t.GoodAt env d
  isProof : ∀ {v : Val}, v.GoodAt env d →
    Triple I (O.isProof v) fun r => r = true → PtAt m.M d v.rb
  case3 : ∀ (isK : Bool) (T : Name) (us : List Level),
    Triple I (O.case3 isK T us) fun r => r = false →
      ∀ {cj : Name} {cvj : ConstantVal} {cnP cnF : Nat},
        env.find? cj = some (.ctorInfo cvj cnP cnF T) → ∀ φ, IotaCaseSem env m.M φ isK cvj us false
  majorIsProof : ∀ {c : Name} {v : Val}, v.GoodAt env d →
    Triple I (O.majorIsProof c v) fun _ => True

end NM
