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
   does not replace an entry.  An error or "out of budget" writes nothing.

**Why a negative entry cannot become an acceptance.**  Every claim of every function of the
machine that returns a verdict is a claim about `true` (`TCvFnS`, `UFnS`, `ConvFnS`,
`ChkFnS`, the oracle's `isProof`); each rule is proved for EVERY conversion function whose
`true` answers are sound, in particular for one that answers `false` at will.  The only
verdict whose `false` is evidence is `case3` ("no certificate needed"), which is not a
conversion verdict and never reads `neg`.

The `Nat` literal step of `lazy_delta` runs outright on a closed side and as a budgeted probe
(`probeS`, `tick`) on an open side (`natProbeS`); the memo-free machine has the closed side only.  The same-head attempt at an
abbreviation runs under a budget too (`probeB`); "out of budget" is `false`, which is no claim.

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

/-- The budget of the same-head attempt at an abbreviation (`args_conv_probe`). -/
def abbrevBudget : Nat := 32

/-- **A verdict under a budget**: "out of budget" is the answer `false`. -/
def probeB (k : Nat) (c : M St Bool) : M St Bool :=
  probeS k (c >>= fun r => pure (some r)) >>= fun o => pure (o.getD false)

theorem probeB_spec {env : Env} {Mo : Name → List Nat → V} {k : Nat} {c : M St Bool}
    {Q : Prop} (h : Triple (St.Inv env Mo) c fun r => r = true → Q) :
    Triple (St.Inv env Mo) (probeB k c) fun r => r = true → Q := by
  unfold probeB
  refine Triple.bind (probeS_spec (Q := fun o => o = some true → Q) (fun h => nomatch h)
    (Triple.bind h fun r hr => Triple.pure fun e => hr (Option.some.inj e))) fun o ho => ?_
  refine Triple.pure fun e => ho ?_
  cases o with
  | none => exact nomatch e
  | some r => exact congrArg some e

/-- The budget of a `Nat` probe on an open side (`reduce_nat_probe`). -/
def natProbeBudget : Nat := 32

/-- **The literal step of one side** (`reduce_nat` of `14_cv.pk:473,476`, which is the `Nat`
cases and then the byte-array cases: `reduceLitS`): outright on a closed side; on an open one under
the probe budget, and only when the OTHER side is a `Nat` literal by tag (the prototype's gate
`PGATE`, `ISLIT` of `14_cv.pk:452,473,476`: a string or byte-array literal does not open the
gate; out of budget: no reduct). -/
def natProbeS (P : Policy) (O : OracleS St) (env : Env) (n : Nat) (v other : Val) :
    M St (Option Val) :=
  if v.vd = 0 then reduceLitS env (whnfS P O env n) v
  else
    match other with
    | .lit (.natVal _) => probeS natProbeBudget (reduceLitS env (whnfS P O env n) v)
    | _ => pure none

theorem natProbeS_sound {P : Policy} {O : OracleS St} {env : Env} (m : EnvModel V env)
    (hin : ∀ φ, RulesInputs m φ) (hO : ∀ d, O.Sound m d (St.Inv env m.M)) {n d : Nat} {v : Val}
    (hv : v.GoodAt env d) (other : Val) :
    Triple (St.Inv env m.M) (natProbeS P O env n v other) fun o => ∀ r, o = some r →
      RedAt m.M d v.rb r.rb ∧ r.GoodAt env d := by
  unfold natProbeS
  split
  · exact reduceLitS_sound m hin hv (machineS_sound m hin hO n d).2.2
  · split
    · exact probeS_spec (fun _ h => nomatch h)
        (reduceLitS_sound m hin hv (machineS_sound m hin hO n d).2.2)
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
              (sameCS (inferS P O env n) O.isProof (convUS n) a b >>= fun sc =>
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
                  | false => if A.isNone && !q.isEmpty then pure () else putNeg P a b A) >>=
                  fun _ => pure r
/-- **`lazy_delta`**, one round per unit of fuel. -/
def lazyS : Nat → Val → Val → Option Val → M St Bool
  | 0, _, _, _ => M.fail
  | n + 1, a, b, A =>
    lazyStepS (rcS P) env (convTS n) (lazyS n) (convUS n)
      (moreStepS (rcS P) env (convTS n) (convUS n) (whnfS P O env n) (applyAllS P O env n)
        (inferS P O env n) (checkS P O env n) (inferIOS P O env n)) (whnfS P O env n)
      (whnfCoreS P O env n true) (whnfCoreS P O env n false) (unfoldMS P O env n)
      (applyAllS P O env n)
      (headTyS (inferS P O env n) (inferIOS P O env n)) (natProbeS P O env n)
      (probeB abbrevBudget) a b A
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
      (∀ d, UFnS m d (St.Inv env m.M) (convUS P O env n)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun d a b A _ _ _ => ?_, fun d a b A _ _ _ => ?_, fun d a b _ _ => ?_⟩
    · rw [convTS]; exact Triple.fail
    · rw [lazyS]; exact Triple.fail
    · rw [convUS]; exact Triple.fail
  | succ n ih =>
    obtain ⟨ihT, ihL, ihU⟩ := ih
    have hmach := fun d => machineS_sound (P := P) m hin hO n d
    have hinf := inferCheckS_sound (P := P) m hin hO n
    refine ⟨fun d a b A ha hb hA => ?_, fun d => ?_, fun d => ?_⟩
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
            (sameCS (inferS P O env n) O.isProof (convUS P O env n) a b >>= fun sc =>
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
        refine Triple.bind (sameCS_sound m (hinf.1 d) (fun v hv => (hO d).isProof hv) (ihU d)
          ha hb) fun sc hsc => ?_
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
            | false => if A.isNone && !q.isEmpty then pure () else putNeg P a b A)
          fun _ => True := by
        split
        · refine putPos_spec ⟨ha.toGood, hb.toGood, fun T hT => (hA T hT).toGood,
            fun d' ha' hb' hA' => hr.2 d' ⟨⟨ha.toGood, ha'⟩, ⟨hb.toGood, hb'⟩,
              fun T hT => ⟨(hA T hT).toGood, hA' T hT⟩⟩ rfl⟩
        · split
          · exact Triple.pure trivial
          · exact putNeg_spec a b A
      exact Triple.bind hstore fun _ _ => Triple.pure hr.1
    · rw [show lazyS P O env (n + 1) = fun a b A => lazyStepS (rcS P) env (convTS P O env n)
        (lazyS P O env n) (convUS P O env n)
        (moreStepS (rcS P) env (convTS P O env n) (convUS P O env n) (whnfS P O env n)
          (applyAllS P O env n) (inferS P O env n) (checkS P O env n) (inferIOS P O env n))
        (whnfS P O env n) (whnfCoreS P O env n true) (whnfCoreS P O env n false)
        (unfoldMS P O env n)
        (applyAllS P O env n) (headTyS (inferS P O env n) (inferIOS P O env n))
        (natProbeS P O env n) (probeB abbrevBudget) a b A from by
          funext a b A; rw [lazyS]]
      exact lazyStepS_sound m hin rcS_fn ihT (ihL d) (ihU d)
        (moreStepS_fn m rcS_fn ihT (ihU d) (fun d => (hmach d).2.2) (fun d => (hmach d).1) hinf.1
          (hinf.2 d) (inferIOS_sound m hin hO n d))
        (fun d => (hmach d).2.2) ((hmach d).2.1 true) ((hmach d).2.1 false)
        (unfoldMS_sound m hin hO n d) (fun d => (hmach d).1) (headTyS_fn (hinf.1 d) (inferIOS_sound m hin hO n d))
        (fun v o hv => natProbeS_sound m hin hO hv o)
        (fun c Q h => probeB_spec h)
    · rw [show convUS P O env (n + 1) = convUStepS (rcS P) (convTS P O env n)
        (convUS P O env n)
        (inferS P O env n) (checkS P O env n) from by funext a b; rw [convUS]]
      exact convUStepS_sound m rcS_fn ihT ihU (hinf.1 d) (hinf.2 d)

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
