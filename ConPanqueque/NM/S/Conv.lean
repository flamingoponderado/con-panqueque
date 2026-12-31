import ConPanqueque.NM.S.Knot
import ConPanqueque.NM.S.ConvEta
import ConPanqueque.NM.S.ClosCongr
import ConPanqueque.NM.Origin

/-!
# NM/S/Conv: conversion of the stateful machine with the pair caches, and the closed knot

`convTS n a b A` (`cv(a, b, ty)` of the prototype under typed conversion):

1. identity;
2. `pos`: ONE entry per unordered pair, `none` (an untyped `true`) or `some T` (a `true` at the
   type `T`).  An untyped entry answers every query; a typed entry answers the query at the
   identical type value only (`posHit`).  The row of an entry is `TcAt` at the stored type;
   an untyped claim gives every typed one (`ConvAt.tc`), a typed one nothing else.
3. `neg`: one entry per pair, `none` (an untyped `false`) or `some T`.  Any entry answers an
   UNTYPED query `false`; a typed entry answers the query at the identical type `false`
   (`negHit`).  A negative entry has no row: the answer `false` carries no claim.
4. `convMainS`: closure congruence (`sameClosS`, PROOF-ARCH §17.2), then one-sided proof irrelevance on the unreduced left side (skipped when both
   sides are a sort or a `∀`-closure by tag), cheap `whnf_core` of both, `lazy_delta`.
5. on `true`: write `pos` at the query's type (an untyped entry already there would have
   answered); on `false`: write `neg` at the query's type, except that an untyped `false`
   does not replace an entry, and it is a choice whether it is written at all (an answer given
   because a budget was used up is not).  An error writes nothing.

**Why a negative entry cannot become an acceptance.**  Every claim of every function of the
machine that returns a verdict is a claim about `true` (`TCvFnS`, `UFnS`, `ConvFnS`,
`ChkFnS`, the oracle's `isProof`); each rule is proved for EVERY conversion function whose
`true` answers are sound, in particular for one that answers `false` at will.  The only
verdict whose `false` is evidence is `case3` ("no certificate needed"), which is not a
conversion verdict and never reads `neg`.

**Choices** (`pickS`).  The program runs some comparisons under budgets and has rules of thumb for
which side to unfold, how far, and which rule to try first.  None of this is modelled: since the
answer `false` carries no claim, the machine below ASKS for a number wherever the program decides
by such means, and is sound for every answer.

The `Nat` literal step of `lazy_delta` runs on a closed side only (`natClosedS`).

`machineOracleS`, `machineOracleS_sound`: the knot closed, no operation abstract.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V]

theorem ConvAt.symm {M : Name → List Nat → V} {d : Nat} {a b : Expr} (h : ConvAt M d a b) :
    ConvAt M d b a :=
  fun φ hfb hfa σ hσb hσa hwb hwa hnb hna => (h φ hfa hfb σ hσa hσb hwa hwb hna hnb).symm

theorem TcAt.symm {M : Name → List Nat → V} {d : Nat} {a b : Expr} {A : Option Expr}
    (h : TcAt M d a b A) : TcAt M d b a A := by
  cases A with
  | none => exact ConvAt.symm h
  | some T => exact fun φ => DefEqExpand.symm (h φ)

/-- Do the positive entries of the pair answer the query at `A`?  An untyped entry answers
every query, a typed one the identical type (`NM_PAIR2`: every typed verdict is kept). -/
def posHit (p : List (Option Val)) (A : Option Val) : Bool :=
  p.any fun X => X.isNone || decide (X = A)

/-- Do the negative entries answer the query at `A`?  Any entry answers the untyped query, a
typed entry the identical type. -/
def negHit (q : List (Option Val)) : Option Val → Bool
  | none => !q.isEmpty
  | some T => q.any fun X => decide (X = some T)

/-- A sort or a `∀`-closure, by tag: never asked `is_proof`. -/
def Val.isSortPi : Val → Bool
  | .sort _ | .pi .. => true
  | _ => false

/-- **The literal step of one side** (`reduce_nat` in `cv_lazy` of `14_cv.pk`, which is the `Nat` cases and then the byte-array cases: `reduceLitS`): on a closed side; an open one is not tried. -/
def natClosedS (P : Policy) (O : OracleS St) (env : Env) (n : Nat) (v _other : Val) :
    M St (Option Val) :=
  if v.vd = 0 then reduceLitS env (whnfS P O env n) v else pure none

theorem natClosedS_sound {P : Policy} {O : OracleS St} {env : Env} (m : EnvModel V env)
    (hin : ∀ φ, RulesInputs m φ) (hO : ∀ d, O.Sound m d (St.Inv env m.M)) {n d : Nat} {v : Val}
    (hv : v.GoodAt env d) (other : Val) :
    Triple (St.Inv env m.M) (natClosedS P O env n v other) fun o => ∀ r, o = some r →
      RedAt m.M d v.rb r.rb ∧ r.GoodAt env d := by
  unfold natClosedS
  split
  · exact reduceLitS_sound m hin hv (machineS_sound m hin hO n d).2.2
  · exact Triple.pure fun _ h => nomatch h

/-- **Closure congruence, then congruence at the recorded origins** (`same_closure`,
`same_origin`: PROOF-ARCH §17.2, §18.5, §19.3).  The origin table is read from the state; an
origin whose frame is deeper than its value is not used (`St.orgOf`).  Both entry loops run
under the in-progress guard of the pair `(a, b)` (`sipGuard`, the prototype's `NM_SIP`;
PROOF-ARCH §21.2): the congruence at the origins of `(f x, g x)` asks for `(f, g)`, whose
λ rule at the fresh variable asks for `(f x, g x)` again; on re-entry the rule declines and
the other rules of `conv_t` decide. -/
def sameCS (inf : Val → M St TVal) (isp : Val → M St Bool) (cu : Val → Val → M St Bool)
    (a b : Val) : M St Bool :=
  sameClosS (sipGuard a b) inf isp cu a b >>= fun sc =>
    match sc with
    | true => pure true
    | false => getOrg >>= fun org => sameOrgS (sipGuard a b) org inf isp cu a b

theorem sameCS_sound {env : Env} (m : EnvModel V env) {d : Nat} {inf : Val → M St TVal}
    {isp : Val → M St Bool} {cu : Val → Val → M St Bool}
    (hinf : InfFnS m d (St.Inv env m.M) inf) (hisp : PrfFnS m d (St.Inv env m.M) isp)
    (hcu : UFnS m d (St.Inv env m.M) cu) {a b : Val} (ha : a.GoodAt env d)
    (hb : b.GoodAt env d) :
    Triple (St.Inv env m.M) (sameCS inf isp cu a b) fun r => r = true → EqUAt m.M d a.rb b.rb := by
  unfold sameCS
  refine Triple.bind (sameClosS_sound m (fun _ _ => sipGuard_spec) hinf hisp hcu ha hb)
    fun sc hsc => ?_
  split
  · exact Triple.pure fun _ => hsc rfl
  · exact Triple.bind getOrg_spec fun org horg =>
      sameOrgS_sound m (fun _ _ => sipGuard_spec) (horg d) hinf hisp hcu ha hb

section Machine
variable (P : Policy) (O : OracleS St) (env : Env)

mutual
/-- **`cv(a, b, ty)`**: identity, the pair caches, `convMainS`. -/
def convTS : Nat → Val → Val → Option Val → M St Bool
  | 0, _, _, _ => M.fail
  | n + 1, a, b, A =>
    if a = b then pure true
    else
      getPos a b >>= fun p =>
        if posHit p A then pure true
        else
          getNeg a b >>= fun q =>
            if negHit q A then pure false
            else
              (tryS (pickS P) (sameCS (inferS P O env n) O.isProof (convUS n) a b) >>= fun sc =>
                match sc with
                | true => pure true
                | false =>
                  (if a.isSortPi && b.isSortPi then pure false else O.isProof a) >>= fun pr =>
                    match pr with
                    | true => pure true
                    | false =>
                      whnfCoreS P O env n true a >>= fun a₁ =>
                        whnfCoreS P O env n true b >>= fun b₁ => lazyS n a₁ b₁ A) >>= fun r =>
                (match r with
                  | true => putPos P a b A
                  | false => pickS P >>= fun z =>
                    if decide (z ≠ 0) || (A.isNone && !q.isEmpty) then pure () else putNeg P a b A) >>=
                  fun _ => pure r
/-- **`lazy_delta`**, one round per unit of fuel. -/
def lazyS : Nat → Val → Val → Option Val → M St Bool
  | 0, _, _, _ => M.fail
  | n + 1, a, b, A =>
    lazyStepS (pickS P) (rcS P) env (convTS n) (lazyS n) (convUS n) (finS n)
      (stuckStepS (projS n) (convTS n) (finS n) (whnfCoreS P O env n false)) (appS n)
      (whnfS P O env n) (whnfCoreS P O env n true) (whnfCoreS P O env n false) (unfoldMS P O env n)
      (applyAllS P O env n) (natClosedS P O env n) a b A
/-- **The last rules** of `cv_lazy`. -/
def finS : Nat → Val → Val → Option Val → M St Bool
  | 0, _, _, _ => M.fail
  | n + 1, a, b, A =>
    endStepS (pickS P) (projS n) (rcS P) (convTS n) (convUS n)
      (moreStepS (unitMemoS P) (rcS P) env (convTS n) (convUS n) (whnfS P O env n)
        (applyAllS P O env n) (inferS P O env n) (checkS P O env n) (inferIOS P O env n))
      (whnfS P O env n) (applyAllS P O env n)
      (headTyS (inferS P O env n) (inferIOS P O env n)) a b A
/-- **`app_rule`**. -/
def appS : Nat → Val → Val → M St Bool
  | 0, _, _ => M.fail
  | n + 1, a, b =>
    appRuleS (pickS P) (projS n) (rcS P) (convTS n) (whnfS P O env n)
      (headTyS (inferS P O env n) (inferIOS P O env n)) a b
/-- **`cv_proj`**. -/
def projS : Nat → Name → Nat → Val → Val → M St Bool
  | 0, _, _, _, _ => M.fail
  | n + 1, s, i, a, b =>
    projRuleS (pickS P) env (whnfCoreS P O env n true) (unfoldMS P O env n) (appS n) (convTS n)
      s i a b
/-- **The unconditional comparison**. -/
def convUS : Nat → Val → Val → M St Bool
  | 0, _, _ => M.fail
  | n + 1, a, b =>
    convUStepS (rcS P) (convTS n) (convUS n) (inferS P O env n) (checkS P O env n) a b
end

/-- **`conv`**: the oracle's field at fuel `k`. -/
def convS (k : Nat) (a b : Val) : M St Bool := convTS P O env k a b none

end Machine

variable {P : Policy} {O : OracleS St} {env : Env}

/-- **Conversion with the pair caches is sound.** -/
theorem convS_sound (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    (hO : ∀ d, O.Sound m d (St.Inv env m.M)) : ∀ n : Nat,
    (∀ d, TCvFnS m d (St.Inv env m.M) (convTS P O env n)) ∧
      (∀ d, TCvFnS m d (St.Inv env m.M) (lazyS P O env n)) ∧
      (∀ d, UFnS m d (St.Inv env m.M) (convUS P O env n)) ∧
      (∀ d, TCvFnS m d (St.Inv env m.M) (finS P O env n)) ∧
      (∀ d a b, a.GoodAt env d → b.GoodAt env d →
        Triple (St.Inv env m.M) (appS P O env n a b) fun r => r = true → ConvAt m.M d a.rb b.rb) ∧
      (∀ d, PjFnS m d (St.Inv env m.M) (projS P O env n)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun d a b A _ _ _ => ?_, fun d a b A _ _ _ => ?_, fun d a b _ _ => ?_,
      fun d a b A _ _ _ => ?_, fun d a b _ _ => ?_, fun d s i a b _ _ => ?_⟩
    · rw [convTS]; exact Triple.fail
    · rw [lazyS]; exact Triple.fail
    · rw [convUS]; exact Triple.fail
    · rw [finS]; exact Triple.fail
    · rw [appS]; exact Triple.fail
    · rw [projS]; exact Triple.fail
  | succ n ih =>
    obtain ⟨ihT, ihL, ihU, ihF, ihA, ihP⟩ := ih
    have hmach := fun d => machineS_sound (P := P) m hin hO n d
    have hinf := inferCheckS_sound (P := P) m hin hO n
    refine ⟨fun d a b A ha hb hA => ?_, fun d => ?_, fun d => ?_, fun d => ?_,
      fun d a b ha hb => ?_, fun d => ?_⟩
    · rw [convTS]
      split
      · rename_i he
        subst he
        exact Triple.pure fun _ => ConvAt.tc (fun φ => DefEq.refl_sound) _
      refine Triple.bind (getPos_spec a b) fun p hp => ?_
      split
      · rename_i hit
        refine Triple.pure fun _ => ?_
        have key : ∀ X, X ∈ p → (X = none ∨ X = A) → TcAt m.M d a.rb b.rb (A.map Val.rb) := by
          intro X hX hXA
          have hA' : ∀ T, X = some T → T.Below d := fun T hT => by
            rcases hXA with h | h
            · rw [h] at hT; exact nomatch hT
            · exact (hA T (h ▸ hT)).below
          have h1 : TcAt m.M d a.rb b.rb (X.map Val.rb) := by
            rcases hp X hX with h | h
            · exact h.2.2.2 d ha.below hb.below hA'
            · exact (h.2.2.2 d hb.below ha.below hA').symm
          rcases hXA with h | h
          · subst h; exact ConvAt.tc h1 _
          · subst h; exact h1
        unfold posHit at hit
        obtain ⟨X, hX, hXA⟩ := List.any_eq_true.mp hit
        refine key X hX ?_
        rcases Bool.or_eq_true _ _ ▸ hXA with h | h
        · exact .inl (Option.isNone_iff_eq_none.mp h)
        · exact .inr (of_decide_eq_true h)
      refine Triple.bind (getNeg_spec a b) fun q _ => ?_
      split
      · exact Triple.pure fun h => nomatch h
      -- the main computation, at every depth at which the query is in scope
      have hmain : ∀ d, (a.GoodAt env d ∧ b.GoodAt env d ∧ ∀ T, A = some T → T.GoodAt env d) →
          Triple (St.Inv env m.M)
            (tryS (pickS P) (sameCS (inferS P O env n) O.isProof (convUS P O env n) a b) >>= fun sc =>
              match sc with
              | true => pure true
              | false =>
                (if a.isSortPi && b.isSortPi then pure false else O.isProof a) >>= fun pr =>
                  match pr with
                  | true => pure true
                  | false =>
                    whnfCoreS P O env n true a >>= fun a₁ =>
                      whnfCoreS P O env n true b >>= fun b₁ => lazyS P O env n a₁ b₁ A)
            fun r => r = true → TcAt m.M d a.rb b.rb (A.map Val.rb) := by
        intro d ⟨ha, hb, hA⟩
        refine Triple.bind (tryS_spec pickS_spec (sameCS_sound m (hinf.1 d) (fun v hv => (hO d).isProof hv) (ihU d)
          ha hb)) fun sc hsc => ?_
        split
        · exact Triple.pure fun _ => (hsc rfl).tc _
        · have hpr : Triple (St.Inv env m.M)
              (if a.isSortPi && b.isSortPi then pure false else O.isProof a)
              fun r => r = true → PtAt m.M d a.rb := by
            split
            · exact Triple.pure fun h => nomatch h
            · exact (hO d).isProof ha
          refine Triple.bind hpr fun pr hpr => ?_
          split
          · exact Triple.pure fun _ => (hpr rfl).tc _ _
          · refine Triple.bind ((hmach d).2.1 true a ha) fun a₁ ⟨hra, haG⟩ => ?_
            refine Triple.bind ((hmach d).2.1 true b hb) fun b₁ ⟨hrb, hbG⟩ => ?_
            exact (ihL d a₁ b₁ A haG hbG hA).mono fun r hr h => TcAt.red hra hrb (hr h)
      refine Triple.bind (Triple.all (hmain d ⟨ha, hb, hA⟩) hmain) fun r hr => ?_
      have hstore : Triple (St.Inv env m.M)
          (match r with
            | true => putPos P a b A
            | false => pickS P >>= fun z =>
              if decide (z ≠ 0) || (A.isNone && !q.isEmpty) then pure () else putNeg P a b A)
          fun _ => True := by
        split
        · refine putPos_spec ⟨ha.toGood, hb.toGood, fun T hT => (hA T hT).toGood,
            fun d' ha' hb' hA' => hr.2 d' ⟨⟨ha.toGood, ha'⟩, ⟨hb.toGood, hb'⟩,
              fun T hT => ⟨(hA T hT).toGood, hA' T hT⟩⟩ rfl⟩
        · refine Triple.bind pickS_spec fun z _ => ?_
          split
          · exact Triple.pure trivial
          · exact putNeg_spec a b A
      exact Triple.bind hstore fun _ _ => Triple.pure hr.1
    · rw [show lazyS P O env (n + 1) = fun a b A => lazyStepS (pickS P) (rcS P) env
        (convTS P O env n) (lazyS P O env n) (convUS P O env n) (finS P O env n)
        (stuckStepS (projS P O env n) (convTS P O env n) (finS P O env n) (whnfCoreS P O env n false))
        (appS P O env n) (whnfS P O env n) (whnfCoreS P O env n true) (whnfCoreS P O env n false)
        (unfoldMS P O env n) (applyAllS P O env n) (natClosedS P O env n) a b A from by
          funext a b A; rw [lazyS]]
      exact lazyStepS_sound m hin pickS_spec rcS_fn ihT (ihL d) (ihU d) (ihF d)
        (stuckStepS_sound m (ihP d) (ihT d) (ihF d) ((hmach d).2.1 false)) (ihA d)
        (fun d => (hmach d).2.2) ((hmach d).2.1 true) ((hmach d).2.1 false)
        (unfoldMS_sound m hin hO n d) (fun d => (hmach d).1)
        (fun v o hv => natClosedS_sound m hin hO hv o)
    · rw [show convUS P O env (n + 1) = convUStepS (rcS P) (convTS P O env n)
        (convUS P O env n)
        (inferS P O env n) (checkS P O env n) from by funext a b; rw [convUS]]
      exact convUStepS_sound m rcS_fn ihT ihU (hinf.1 d) (hinf.2 d)
    · rw [show finS P O env (n + 1) = endStepS (pickS P) (projS P O env n) (rcS P) (convTS P O env n)
        (convUS P O env n)
        (moreStepS (unitMemoS P) (rcS P) env (convTS P O env n) (convUS P O env n) (whnfS P O env n)
          (applyAllS P O env n) (inferS P O env n) (checkS P O env n) (inferIOS P O env n))
        (whnfS P O env n) (applyAllS P O env n)
        (headTyS (inferS P O env n) (inferIOS P O env n)) from by funext a b A; rw [finS]]
      exact endStepS_sound m pickS_spec (ihP d) rcS_fn ihT (ihU d)
        (moreStepS_fn m (fun _ _ hc => unitMemoS_spec m hc) rcS_fn ihT (ihU d)
          (fun d => (hmach d).2.2) (fun d => (hmach d).1) hinf.1
          (hinf.2 d) (inferIOS_sound m hin hO n d))
        (fun d => (hmach d).2.2) (fun d => (hmach d).1)
        (headTyS_fn (hinf.1 d) (inferIOS_sound m hin hO n d))
    · rw [appS]
      exact appRuleS_sound m pickS_spec (ihP d) rcS_fn (ihT d) ((hmach d).2.2)
        (headTyS_fn (hinf.1 d) (inferIOS_sound m hin hO n d)) ha hb
    · rw [show projS P O env (n + 1) = projRuleS (pickS P) env (whnfCoreS P O env n true)
        (unfoldMS P O env n) (appS P O env n) (convTS P O env n) from by
          funext s i a b; rw [projS]]
      exact projRuleS_sound m hin pickS_spec ((hmach d).2.1 true) (unfoldMS_sound m hin hO n d)
        (ihA d) (ihT d)

/-- The oracle's contract for `convS`. -/
theorem convS_fn (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ) (k : Nat) (O : OracleS St)
    (hO : ∀ d, O.Sound m d (St.Inv env m.M)) (d : Nat) :
    ConvFnS m d (St.Inv env m.M) (convS P O env k) :=
  fun _ _ ha hb => ((convS_sound m hin hO k).1 d).conv ha hb

/-- **The stateful machine's oracle at fuel level `k`**: every field concrete. -/
def machineOracleS (P : Policy) (env : Env) : Nat → OracleS St :=
  oracleAtS P env fun k O => convS P O env k

/-- **The knot is closed.** -/
theorem machineOracleS_sound (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ) (k d : Nat) :
    (machineOracleS P env k).Sound m d (St.Inv env m.M) :=
  oracleAtS_sound m hin (convS_fn m hin) k d

end NM

#print axioms NM.convS_sound
#print axioms NM.machineOracleS_sound
