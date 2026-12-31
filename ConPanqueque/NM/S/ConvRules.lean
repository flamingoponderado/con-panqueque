import ConPanqueque.NM.S.Kit
import ConPanqueque.NM.S.Lit

/-!
# NM/S/ConvRules: the rules of conversion of the stateful machine

The stateful ports of the function-taking definitions of `NM/ConvRules.lean`, each with its
soundness as a `Triple`.  The pure helpers (`rankGt`, `Val.isLam`, `Val.etaTag`, `extLevel`,
`unfoldable`, `deltaStep`, `eval`, `fresh`, …) and the pure lemmas (`lam_lower`, `pi_rb`, …)
are reused.

A verdict is `M σ Bool`: only `true` carries a claim; an error (`M.fail`) propagates and is
never caught.  `andThenS r k` runs `r` and runs `k` only after a `true`; `orElseS r k` runs `k`
only after a `false`.  Where the pure code matches on a tuple of calls, the calls are run left
to right, all of them, before the match.

Two shapes differ from the pure functions, both forced by the monad:
* `natRuleS : M σ (Option Bool)` — `none` is "the rule does not apply" (the pure function's
  OUTER `none`), `some r` is the verdict; an error of `cv` is the monad's error.
* `appRuleS` — an error of `inf` on the head is an error (the pure `appRule` fell back to the
  untyped comparison of the arguments also when `inf` answered `none`).
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V] {σ : Type} {d : Nat}

/-! ## Verdict combinators: errors propagate -/

/-- Both: the second is run only after a `true`. -/
def andThenS (r k : M σ Bool) : M σ Bool := do
  let x ← r
  match x with
  | true => k
  | false => pure false

/-- Either: the second is run only after a `false`. -/
def orElseS (r k : M σ Bool) : M σ Bool := do
  let x ← r
  match x with
  | true => pure true
  | false => k

/-- `andThen_true`: the second claim may use the first. -/
theorem andThenS_true {I : σ → Prop} {r k : M σ Bool} {P Q : Prop}
    (hr : Triple I r fun x => x = true → P)
    (hk : P → Triple I k fun x => x = true → Q) :
    Triple I (andThenS r k) fun x => x = true → Q := by
  unfold andThenS
  refine Triple.bind hr fun x hx => ?_
  cases x with
  | false => exact Triple.pure fun h => nomatch h
  | true => exact hk (hx rfl)

/-- `andThen_true`, both claims. -/
theorem andThenS_both {I : σ → Prop} {r k : M σ Bool} {P Q : Prop}
    (hr : Triple I r fun x => x = true → P)
    (hk : P → Triple I k fun x => x = true → Q) :
    Triple I (andThenS r k) fun x => x = true → P ∧ Q :=
  andThenS_true hr fun hp => (hk hp).mono fun _ hq h => ⟨hp, hq h⟩

/-- `orElse_true`. -/
theorem orElseS_true {I : σ → Prop} {r k : M σ Bool} {P : Prop}
    (hr : Triple I r fun x => x = true → P) (hk : Triple I k fun x => x = true → P) :
    Triple I (orElseS r k) fun x => x = true → P := by
  unfold orElseS
  refine Triple.bind hr fun x hx => ?_
  cases x with
  | false => exact hk
  | true => exact Triple.pure fun _ => hx rfl

/-! ## `∀` against `∀` -/

/-- **`conv_pi`** (`convPi`). -/
def convPiS (rc : Expr → Frame → M σ Unit)
    (cv : CvS σ) (a b : Val) : M σ Bool :=
  match a, b with
  | .pi ty₁ b₁ i₁ s₁, .pi ty₂ b₂ i₂ s₂ =>
    match eval ty₁ ⟨i₁, s₁⟩, eval ty₂ ⟨i₂, s₂⟩ with
    | some d₁, some d₂ =>
      rc ty₁ ⟨i₁, s₁⟩ >>= fun _ => rc ty₂ ⟨i₂, s₂⟩ >>= fun _ =>
      andThenS (cv d₁ d₂ none)
        (match eval b₁ (trimFor b₁ ⟨i₁, fresh (max (vds s₁) (vds s₂)) d₂ :: s₁⟩),
            eval b₂ (trimFor b₂ ⟨i₂, fresh (max (vds s₁) (vds s₂)) d₂ :: s₂⟩) with
          | some c₁, some c₂ =>
            rc b₁ (trimFor b₁ ⟨i₁, fresh (max (vds s₁) (vds s₂)) d₂ :: s₁⟩) >>= fun _ =>
            rc b₂ (trimFor b₂ ⟨i₂, fresh (max (vds s₁) (vds s₂)) d₂ :: s₂⟩) >>= fun _ =>
            cv c₁ c₂ none
          | _, _ => M.fail)
    | _, _ => M.fail
  | _, _ => M.fail

theorem convPiS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop}
    {rc : Expr → Frame → M σ Unit} (hrc : RecFnS env I rc) {cv : CvS σ}
    (hcv : ∀ d, TCvFnS m d I cv) {a b : Val} (ha : a.GoodAt env d) (hb : b.GoodAt env d) :
    Triple I (convPiS rc cv a b) fun r => r = true → ConvAt m.M d a.rb b.rb := by
  unfold convPiS
  split
  · rename_i ty₁ b₁ i₁ s₁ ty₂ b₂ i₂ s₂
    have hl : max (vds s₁) (vds s₂) ≤ d := Nat.max_le.mpr ⟨vds_le_of_pi ha, vds_le_of_pi hb⟩
    have hal := pi_lower ha (Nat.le_max_left (vds s₁) (vds s₂))
    have hbl := pi_lower hb (Nat.le_max_right (vds s₁) (vds s₂))
    have hc₁ := Clo.of_pi hal
    have hc₂ := Clo.of_pi hbl
    split
    · rename_i d₁ d₂ hd₁ hd₂
      obtain ⟨hr₁, hG₁⟩ := hc₁.dom hd₁
      obtain ⟨hr₂, hG₂⟩ := hc₂.dom hd₂
      refine Triple.bind (hrc _ _ _ hc₁.evOkDom) fun _ _ => ?_
      refine Triple.bind (hrc _ _ _ hc₂.evOkDom) fun _ _ => ?_
      refine andThenS_true ((hcv _).conv hG₁ hG₂) fun hdom => ?_
      split
      · rename_i c₁ c₂ he₁ he₂
        obtain ⟨hb₁, hbG₁⟩ := (hc₁.mono (Nat.le_succ _)).body (fresh_good hG₂) he₁
        obtain ⟨hb₂, hbG₂⟩ := (hc₂.mono (Nat.le_succ _)).body (fresh_good hG₂) he₂
        refine Triple.bind (hrc _ _ _ ((hc₁.mono (Nat.le_succ _)).evOk (fresh_good hG₂)).trim)
          fun _ _ => ?_
        refine Triple.bind (hrc _ _ _ ((hc₂.mono (Nat.le_succ _)).evOk (fresh_good hG₂)).trim)
          fun _ _ => ?_
        refine ((hcv _).conv hbG₁ hbG₂).mono fun r hr h => ?_
        have hbody := hr h
        rw [hb₁, hb₂, fresh_rb] at hbody
        refine ConvAt.mono (l := max (vds s₁) (vds s₂)) (fun φ => ?_)
          (Val.Below.wscoped _ hal.below) (Val.Below.wscoped _ hbl.below) hl
        rw [pi_rb hr₁, pi_rb hr₂]
        exact DefEq.forallE_sound (hdom φ) (hbody φ)
      · exact Triple.fail
    · exact Triple.fail
  · exact Triple.fail

/-! ## The typed rule for a λ: extensionality at the `∀` -/

/-- **λ-congruence and λ-η, typed** (`extRule`).  The variable is `fresh(l, d)` of `lam_rule`
(`14_cv.pk`), whose level is the maximum of the three depths AND the domain's (`fresh` of
`10_store.pk`); under the invariants the domain is no deeper (`extRuleS_sound`). -/
def extRuleS (rc : Expr → Frame → M σ Unit)
    (cv : CvS σ) (wh : Val → M σ Val) (ap : Val → List Val → M σ Val)
    (a b T : Val) : M σ Bool := do
  let w ← wh T
  match w with
  | .pi ty bd inst slots =>
    match eval ty ⟨inst, slots⟩ with
    | some dom => do
      rc ty ⟨inst, slots⟩
      let a' ← ap a [fresh (max (extLevel a b T) dom.vd) dom]
      let b' ← ap b [fresh (max (extLevel a b T) dom.vd) dom]
      match eval bd (trimFor bd ⟨inst, fresh (max (extLevel a b T) dom.vd) dom :: slots⟩) with
      | some cod =>
        rc bd (trimFor bd ⟨inst, fresh (max (extLevel a b T) dom.vd) dom :: slots⟩) >>= fun _ =>
          cv a' b' (some cod)
      | none => M.fail
    | none => M.fail
  | _ => M.fail

theorem extRuleS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop}
    {rc : Expr → Frame → M σ Unit} (hrc : RecFnS env I rc) {cv : CvS σ}
    {wh : Val → M σ Val} {ap : Val → List Val → M σ Val} (hcv : ∀ d, TCvFnS m d I cv)
    (hwh : ∀ d, RedFnS m d I wh) (hap : ∀ d, AppFnS m d I ap) {a b T : Val}
    (ha : a.GoodAt env d) (hb : b.GoodAt env d) (hT : T.GoodAt env d) :
    Triple I (extRuleS rc cv wh ap a b T) fun r => r = true →
      TcAt m.M d a.rb b.rb (some T.rb) := by
  have hl : extLevel a b T ≤ d := Nat.max_le.mpr ⟨Nat.max_le.mpr
    ⟨Val.Below.vd_le a ha.below, Val.Below.vd_le b hb.below⟩, Val.Below.vd_le T hT.below⟩
  have hal : a.GoodAt env (extLevel a b T) :=
    ha.at_vd.mono (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
  have hbl : b.GoodAt env (extLevel a b T) :=
    hb.at_vd.mono (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
  have hTl : T.GoodAt env (extLevel a b T) := hT.at_vd.mono (Nat.le_max_right _ _)
  unfold extRuleS
  refine Triple.bind (hwh _ T hTl) fun w hw => ?_
  obtain ⟨hred, hpG⟩ := hw
  split
  · rename_i ty bd inst slots
    have hc := Clo.of_pi hpG
    split
    · rename_i dom hdom
      obtain ⟨hd1, hdG⟩ := hc.dom hdom
      have hxG := fresh_good hdG
      rw [show max (extLevel a b T) dom.vd = extLevel a b T from
        Nat.max_eq_left (Val.Below.vd_le dom hdG.below)]
      refine Triple.bind (hrc _ _ _ hc.evOkDom) fun _ _ => ?_
      refine Triple.bind (hap _ a _ (hal.mono (Nat.le_succ _)) (Goods.cons hxG Goods.nil))
        fun a' ha' => ?_
      obtain ⟨hra, haG⟩ := ha'
      refine Triple.bind (hap _ b _ (hbl.mono (Nat.le_succ _)) (Goods.cons hxG Goods.nil))
        fun b' hb' => ?_
      obtain ⟨hrb, hbG⟩ := hb'
      split
      · rename_i cod hcod
        obtain ⟨hc1, hcG⟩ := (hc.mono (Nat.le_succ _)).body hxG hcod
        refine Triple.bind (hrc _ _ _ ((hc.mono (Nat.le_succ _)).evOk hxG).trim) fun _ _ => ?_
        refine ((hcv _).typed haG hbG hcG).mono fun r hr h => ?_
        have hk := hr h
        have hrbx : rbs [fresh (extLevel a b T) dom] = [.fvar (extLevel a b T) dom.rb] := by
          simp [rbs, fresh_rb]
        rw [hrbx] at hra hrb
        simp only [Expr.mkAppN] at hra hrb
        rw [pi_rb hd1] at hred
        rw [hc1, fresh_rb] at hk
        refine TcAt.mono (l := extLevel a b T) (fun φ => ?_) (Val.Below.wscoped _ hal.below)
          (Val.Below.wscoped _ hbl.below)
          (fun T' hT' => by cases hT'; exact Val.Below.wscoped _ hTl.below) hl
        exact DefEqExpand.redTy (hred φ) (DefEqExpand.step_sound (DefEqExpand.redL (hra φ)
          (DefEqExpand.symm (DefEqExpand.redL (hrb φ) (DefEqExpand.symm (hk φ))))))
      · exact Triple.fail
    · exact Triple.fail
  · exact Triple.fail

/-- **A λ on either side** (`lamRule`). -/
def lamRuleS (rc : Expr → Frame → M σ Unit)
    (cv : CvS σ) (cu : Val → Val → M σ Bool) (wh : Val → M σ Val)
    (ap : Val → List Val → M σ Val) (a b : Val) : Option Val → M σ Bool
  | some T => extRuleS rc cv wh ap a b T
  | none => cu a b

theorem lamRuleS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop}
    {rc : Expr → Frame → M σ Unit} (hrc : RecFnS env I rc) {cv : CvS σ}
    {cu : Val → Val → M σ Bool} {wh : Val → M σ Val} {ap : Val → List Val → M σ Val}
    (hcv : ∀ d, TCvFnS m d I cv) (hcu : UFnS m d I cu) (hwh : ∀ d, RedFnS m d I wh)
    (hap : ∀ d, AppFnS m d I ap) {a b : Val} {A : Option Val} (ha : a.GoodAt env d)
    (hb : b.GoodAt env d) (hA : ∀ T, A = some T → T.GoodAt env d) :
    Triple I (lamRuleS rc cv cu wh ap a b A) fun r => r = true →
      TcAt m.M d a.rb b.rb (A.map Val.rb) := by
  cases A with
  | none => exact (hcu a b ha hb).mono fun r hr h => (hr h).tc none
  | some T => exact extRuleS_sound m hrc hcv hwh hap ha hb (hA T rfl)

/-! ## An untyped comparison that meets a λ -/

/-- Two λ-closures, unconditionally (`lamsRule`). -/
def lamsRuleS (rc : Expr → Frame → M σ Unit)
    (cv : CvS σ) (cu : Val → Val → M σ Bool) (ty₁ b₁ : Expr) (i₁ : Inst)
    (s₁ : List Val) (ty₂ b₂ : Expr) (i₂ : Inst) (s₂ : List Val) : M σ Bool :=
  match eval ty₁ ⟨i₁, s₁⟩, eval ty₂ ⟨i₂, s₂⟩ with
  | some d₁, some d₂ =>
    rc ty₁ ⟨i₁, s₁⟩ >>= fun _ => rc ty₂ ⟨i₂, s₂⟩ >>= fun _ =>
    andThenS (cv d₁ d₂ none)
      (match eval b₁ (trimFor b₁ ⟨i₁, fresh (max (vds s₁) (vds s₂)) d₂ :: s₁⟩),
          eval b₂ (trimFor b₂ ⟨i₂, fresh (max (vds s₁) (vds s₂)) d₂ :: s₂⟩) with
        | some c₁, some c₂ =>
          rc b₁ (trimFor b₁ ⟨i₁, fresh (max (vds s₁) (vds s₂)) d₂ :: s₁⟩) >>= fun _ =>
          rc b₂ (trimFor b₂ ⟨i₂, fresh (max (vds s₁) (vds s₂)) d₂ :: s₂⟩) >>= fun _ =>
          cu c₁ c₂
        | _, _ => M.fail)
  | _, _ => M.fail

theorem lamsRuleS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop}
    {rc : Expr → Frame → M σ Unit} (hrc : RecFnS env I rc) {cv : CvS σ}
    {cu : Val → Val → M σ Bool} (hcv : ∀ d, TCvFnS m d I cv) (hcu : ∀ d, UFnS m d I cu)
    {ty₁ b₁ : Expr} {i₁ : Inst} {s₁ : List Val} {ty₂ b₂ : Expr} {i₂ : Inst} {s₂ : List Val}
    (ha : (Val.lam ty₁ b₁ i₁ s₁).GoodAt env d) (hb : (Val.lam ty₂ b₂ i₂ s₂).GoodAt env d) :
    Triple I (lamsRuleS rc cv cu ty₁ b₁ i₁ s₁ ty₂ b₂ i₂ s₂) fun r => r = true →
      EqUAt m.M d (Val.lam ty₁ b₁ i₁ s₁).rb (Val.lam ty₂ b₂ i₂ s₂).rb := by
  have hl : max (vds s₁) (vds s₂) ≤ d := Nat.max_le.mpr ⟨vds_le_of_lam ha, vds_le_of_lam hb⟩
  have hal := lam_lower ha (Nat.le_max_left (vds s₁) (vds s₂))
  have hbl := lam_lower hb (Nat.le_max_right (vds s₁) (vds s₂))
  have hc₁ := Clo.of_lam hal
  have hc₂ := Clo.of_lam hbl
  unfold lamsRuleS
  split
  · rename_i d₁ d₂ hd₁ hd₂
    obtain ⟨hr₁, hG₁⟩ := hc₁.dom hd₁
    obtain ⟨hr₂, hG₂⟩ := hc₂.dom hd₂
    refine Triple.bind (hrc _ _ _ hc₁.evOkDom) fun _ _ => ?_
    refine Triple.bind (hrc _ _ _ hc₂.evOkDom) fun _ _ => ?_
    refine andThenS_true ((hcv _).conv hG₁ hG₂) fun hdom => ?_
    split
    · rename_i c₁ c₂ he₁ he₂
      obtain ⟨hb₁, hbG₁⟩ := (hc₁.mono (Nat.le_succ _)).body (fresh_good hG₂) he₁
      obtain ⟨hb₂, hbG₂⟩ := (hc₂.mono (Nat.le_succ _)).body (fresh_good hG₂) he₂
      refine Triple.bind (hrc _ _ _ ((hc₁.mono (Nat.le_succ _)).evOk (fresh_good hG₂)).trim)
        fun _ _ => ?_
      refine Triple.bind (hrc _ _ _ ((hc₂.mono (Nat.le_succ _)).evOk (fresh_good hG₂)).trim)
        fun _ _ => ?_
      refine (hcu _ c₁ c₂ hbG₁ hbG₂).mono fun r hr h => ?_
      have hbody := hr h
      rw [hb₁, hb₂, fresh_rb] at hbody
      refine EqUAt.mono (l := max (vds s₁) (vds s₂)) (fun φ => ?_)
        (Val.Below.wscoped _ hal.below) (Val.Below.wscoped _ hbl.below) hl
      rw [lam_rb hr₁, lam_rb hr₂]
      exact DefEqLams.outer_sound (hdom φ) (hbody φ)
    · exact Triple.fail
  · exact Triple.fail

/-- **The unconditional comparison** (`convUStep`): identical values are equal outright
(`conv_u`, `14_cv.pk`: `if a == b { return 1; }`); else both sides are inferred, left then
right; at a value type on the left, the right type is checked against it only if it is not the
same value (`if ta != tb { … check_ty … }`: `idChk`). -/
def convUStepS (rc : Expr → Frame → M σ Unit)
    (cv : CvS σ) (cu : Val → Val → M σ Bool) (inf : Val → M σ TVal)
    (chk : Val → TVal → Val → M σ Bool) (a b : Val) : M σ Bool :=
  if a = b then pure true else do
  let Ta ← inf a
  let Tb ← inf b
  match Ta, Tb with
  | .val t, Tb => andThenS (idChk chk b Tb t) (cv a b (some t))
  | .lamTy ty₁ b₁ i₁ s₁, .val t =>
    andThenS (chk a (.lamTy ty₁ b₁ i₁ s₁) t) (cv a b (some t))
  | .lamTy ty₁ b₁ i₁ s₁, .lamTy ty₂ b₂ i₂ s₂ =>
    lamsRuleS rc cv cu ty₁ b₁ i₁ s₁ ty₂ b₂ i₂ s₂

theorem convUStepS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop}
    {rc : Expr → Frame → M σ Unit} (hrc : RecFnS env I rc) {cv : CvS σ}
    {cu : Val → Val → M σ Bool} {inf : Val → M σ TVal}
    {chk : Val → TVal → Val → M σ Bool} (hcv : ∀ d, TCvFnS m d I cv)
    (hcu : ∀ d, UFnS m d I cu) (hinf : InfFnS m d I inf) (hchk : ChkFnS m d I chk) :
    UFnS m d I (convUStepS rc cv cu inf chk) := by
  intro a b ha hb
  unfold convUStepS
  split
  · rename_i he
    subst he
    exact Triple.pure fun _ _ => DefEq.refl_soundU
  refine Triple.bind (hinf a ha) fun Ta hTa => ?_
  obtain ⟨hca, hTaG⟩ := hTa
  refine Triple.bind (hinf b hb) fun Tb hTb => ?_
  obtain ⟨hcb, hTbG⟩ := hTb
  cases Ta with
  | val t =>
    have htG : t.GoodAt env d := hTaG
    refine Triple.mono (P := fun r => r = true → _ ∧ _) (andThenS_both
      (idChk_fn hchk b Tb t hb htG hcb hTbG) fun _ => (hcv d).typed ha hb htG) fun r hr h => ?_
    obtain ⟨hck, hk⟩ := hr h
    exact fun φ => DefEqSemU.of_typed (hca φ) (hck φ) (hk φ)
  | lamTy ty₁ b₁ i₁ s₁ =>
    cases Tb with
    | val t =>
      have htG : t.GoodAt env d := hTbG
      refine Triple.mono (P := fun r => r = true → _ ∧ _) (andThenS_both
        (hchk a _ t ha htG hca hTaG) fun _ => (hcv d).typed ha hb htG) fun r hr h => ?_
      obtain ⟨hck, hk⟩ := hr h
      exact fun φ =>
        DefEqSemU.symm (DefEqSemU.of_typed (hcb φ) (hck φ) (DefEqExpand.symm (hk φ)))
    | lamTy ty₂ b₂ i₂ s₂ =>
      refine Triple.mono (lamsRuleS_sound m hrc hcv hcu hTaG hTbG) fun r hr h => ?_
      have hlam := hr h
      exact fun φ => DefEqSemU.same (hca φ) (hcb φ) (hlam φ)

/-! ## Same-head spines -/

/-- **The heads of two spines** (`headOk`). -/
def headOkS (pj : Name → Nat → Val → Val → M σ Bool) (h h' : Val) : M σ Bool :=
  if h = h' then pure true
  else
    match h, h' with
    | .const c us, .const c' us' => pure (decide (c = c') && Level.isEquivList us us')
    | .proj s i x, .proj s' i' x' => if s = s' ∧ i = i' then pj s i x x' else pure false
    | _, _ => pure false

theorem headOkS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop}
    {pj : Name → Nat → Val → Val → M σ Bool} (hpj : PjFnS m d I pj) {h h' : Val} (hh : h.GoodAt env d) (hh' : h'.GoodAt env d) :
    Triple I (headOkS pj h h') fun r => r = true → ConvAt m.M d h.rb h'.rb := by
  unfold headOkS
  split
  · rename_i he
    subst he
    exact Triple.pure fun _ φ => DefEq.refl_sound
  · split
    · rename_i c us c' us'
      refine Triple.pure fun hk => ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      obtain ⟨rfl, hl⟩ := hk
      simp only [Val.rb]
      exact fun φ => DefEq.const_sound hl
    · rename_i s i x s' i' x'
      split
      · rename_i hsi
        obtain ⟨rfl, rfl⟩ := hsi
        exact hpj _ _ _ _ (proj_good_inv hh) (proj_good_inv hh')
      · exact Triple.pure fun hk => nomatch hk
    · exact Triple.pure fun hk => nomatch hk

/-- Pairwise untyped comparison, left to right (`convArgs`). -/
def convArgsS (cv : CvS σ) : List Val → List Val → M σ Bool
  | [], [] => pure true
  | a :: as, b :: bs => andThenS (cv a b none) (convArgsS cv as bs)
  | _, _ => pure false

theorem convArgsS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop} {cv : CvS σ}
    (hcv : TCvFnS m d I cv) :
    ∀ (as bs : List Val) (f₁ f₂ : Expr), Goods env d as → Goods env d bs →
      ConvAt m.M d f₁ f₂ →
      Triple I (convArgsS cv as bs) fun r => r = true →
        ConvAt m.M d (Expr.mkAppN f₁ (rbs as)) (Expr.mkAppN f₂ (rbs bs))
  | [], [], _, _, _, _, hf => by
    rw [convArgsS]
    exact Triple.pure fun _ => hf
  | a :: as, b :: bs, f₁, f₂, ha, hb, hf => by
    rw [convArgsS]
    refine andThenS_true (hcv.conv (ha a List.mem_cons_self) (hb b List.mem_cons_self))
      fun hab => ?_
    simp only [rbs, Expr.mkAppN]
    exact convArgsS_sound m hcv as bs _ _ (fun x hx => ha x (List.mem_cons_of_mem _ hx))
      (fun x hx => hb x (List.mem_cons_of_mem _ hx))
      (fun φ => DefEq.app_sound (hf φ) (hab φ))
  | [], _ :: _, _, _, _, _, _ => by
    simp only [convArgsS]
    exact Triple.pure fun h => nomatch h
  | _ :: _, [], _, _, _, _, _ => by
    simp only [convArgsS]
    exact Triple.pure fun h => nomatch h

/-- **The arguments of two spines against the head's type**, left to right (`spineT`). -/
def spineTS (rc : Expr → Frame → M σ Unit)
    (cv : CvS σ) (wh : Val → M σ Val) : Val → List Val → List Val → M σ Bool
  | _, [], [] => pure true
  | t, a :: as, b :: bs => do
    let w ← wh t
    match w with
    | .pi ty bd inst slots =>
      match eval ty ⟨inst, slots⟩ with
      | some dom => do
        rc ty ⟨inst, slots⟩
        let r ← cv a b (some dom)
        match r with
        | true =>
          match eval bd (trimFor bd ⟨inst, a :: slots⟩) with
          | some t' =>
            rc bd (trimFor bd ⟨inst, a :: slots⟩) >>= fun _ => spineTS rc cv wh t' as bs
          | none => M.fail
        | false => pure false
      | none => M.fail
    | _ => convArgsS cv (a :: as) (b :: bs)
  | _, _, _ => pure false

theorem spineTS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop}
    {rc : Expr → Frame → M σ Unit} (hrc : RecFnS env I rc) {cv : CvS σ}
    {wh : Val → M σ Val} (hcv : TCvFnS m d I cv) (hwh : RedFnS m d I wh) :
    ∀ (as bs : List Val) (t : Val) (f₁ f₂ : Expr), t.GoodAt env d → Goods env d as →
      Goods env d bs → (∀ φ, SpSem m.M φ d f₁ f₂ t.rb) →
      Triple I (spineTS rc cv wh t as bs) fun r => r = true →
        ConvAt m.M d (Expr.mkAppN f₁ (rbs as)) (Expr.mkAppN f₂ (rbs bs))
  | [], [], _, _, _, _, _, _, hs => by
    rw [spineTS]
    exact Triple.pure fun _ φ => (hs φ).conv
  | a :: as, b :: bs, t, f₁, f₂, ht, ha, hb, hs => by
    have haG := ha a List.mem_cons_self
    have hbG := hb b List.mem_cons_self
    have has : Goods env d as := fun x hx => ha x (List.mem_cons_of_mem _ hx)
    have hbs : Goods env d bs := fun x hx => hb x (List.mem_cons_of_mem _ hx)
    rw [spineTS]
    refine Triple.bind (hwh t ht) fun w hw => ?_
    obtain ⟨hred, hpG⟩ := hw
    split
    · rename_i ty bd inst slots
      have hc := Clo.of_pi hpG
      split
      · rename_i dom hdom
        obtain ⟨hd1, hdG⟩ := hc.dom hdom
        refine Triple.bind (hrc _ _ _ hc.evOkDom) fun _ _ => ?_
        refine Triple.bind (hcv.typed haG hbG hdG) fun r hr => ?_
        split
        · have hk := hr rfl
          split
          · rename_i t' ht'
            obtain ⟨hc1, hcG⟩ := hc.body haG ht'
            rw [pi_rb hd1] at hred
            simp only [rbs, Expr.mkAppN]
            refine Triple.bind (hrc _ _ _ (hc.evOk haG).trim) fun _ _ => ?_
            exact spineTS_sound m hrc hcv hwh as bs t' _ _ hcG has hbs
              (fun φ => by rw [hc1]; exact SpSem.step (hs φ) (hred φ) (hk φ))
          · exact Triple.fail
        · exact Triple.pure fun h => nomatch h
      · exact Triple.fail
    · exact convArgsS_sound m hcv (a :: as) (b :: bs) f₁ f₂ ha hb (fun φ => (hs φ).conv)
  | [], _ :: _, _, _, _, _, _, _, _ => by
    simp only [spineTS]
    exact Triple.pure fun h => nomatch h
  | _ :: _, [], _, _, _, _, _, _, _ => by
    simp only [spineTS]
    exact Triple.pure fun h => nomatch h

/-- **The claim of the head-type function of the spine walk**: a type VALUE it returns starts
the walk's invariant against any convertible head.  Full inference has it (`InfFnS.hd`); so
has the cheap grade at an io-neutral head (`headTyS`; PROOF-ARCH §20.4). -/
def HdFnS {env : Env} (m : EnvModel V env) (d : Nat) (I : σ → Prop) (hd : Val → M σ TVal) :
    Prop :=
  ∀ h, h.GoodAt env d → Triple I (hd h) fun T => ∀ t, T = .val t →
    (∀ φ f₂, DefEqSem m.M φ d h.rb f₂ → SpSem m.M φ d h.rb f₂ t.rb) ∧ t.GoodAt env d

theorem InfFnS.hd {env : Env} {m : EnvModel V env} {I : σ → Prop} {inf : Val → M σ TVal}
    (h : InfFnS m d I inf) : HdFnS m d I inf := fun hd hhd =>
  (h hd hhd).mono fun T hT t e => by
    subst e
    exact ⟨fun φ f₂ hc => SpSem.base (hT.1 φ) hc, hT.2⟩

/-- **The head's type for the spine walk**: the cheap grade at a projection head (`IO_VAL`),
full inference at every other head. -/
def headTyS (inf : Val → M σ TVal) (infio : Val → M σ Val) (h : Val) : M σ TVal :=
  match h with
  | .proj s i subj => infio (.proj s i subj) >>= fun t => pure (.val t)
  | h => inf h

theorem headTyS_fn {env : Env} {m : EnvModel V env} {I : σ → Prop} {inf : Val → M σ TVal}
    {infio : Val → M σ Val} (hinf : InfFnS m d I inf) (hio : IoFnS m d I infio) :
    HdFnS m d I (headTyS inf infio) := by
  intro h hh
  unfold headTyS
  split
  · rename_i s i subj
    refine Triple.bind (hio _ hh) fun t ht => Triple.pure fun t' e => ?_
    obtain rfl := TVal.val.inj e
    exact ⟨fun φ f₂ hc =>
      SpSem.baseIO (ht.1 φ) (Val.neutTag_rb (r := .proj s i subj) rfl) hc, ht.2⟩
  · exact hinf.hd h hh

/-- One pair of arguments that is told (`0`: none) is compared before the others: at a recursor
its major, whose difference decides the rest.  Only the answer `false` has a consequence. -/
def firstArgS (pk : M σ Nat) (cv : CvS σ) (as bs : List Val) : M σ Bool :=
  pk >>= fun c =>
    match c with
    | 0 => pure true
    | j + 1 =>
      match as[j]?, bs[j]? with
      | some p, some q => cv p q none
      | _, _ => pure true

theorem firstArgS_spec {env : Env} (m : EnvModel V env) {I : σ → Prop} {pk : M σ Nat}
    (hpk : Triple I pk fun _ => True) {cv : CvS σ} (hcv : TCvFnS m d I cv) {as bs : List Val}
    (ha : Goods env d as) (hb : Goods env d bs) :
    Triple I (firstArgS pk cv as bs) fun r => r = true → True := by
  unfold firstArgS
  refine Triple.bind hpk fun c _ => ?_
  split
  · exact Triple.pure fun _ => trivial
  · split
    · rename_i p q hp hq
      exact (hcv.conv (ha p (List.mem_of_getElem? hp)) (hb q (List.mem_of_getElem? hq))).mono
        fun _ _ _ => trivial
    · exact Triple.pure fun _ => trivial

/-- **`args_conv` on two applications** (`appRule`).  An error of `inf` is an error. -/
def appRuleS (pk : M σ Nat) (pj : Name → Nat → Val → Val → M σ Bool) (rc : Expr → Frame → M σ Unit)
    (cv : CvS σ) (wh : Val → M σ Val) (inf : Val → M σ TVal) (a b : Val) :
    M σ Bool :=
  match a, b with
  | .app h as, .app h' bs =>
    if as.length = bs.length then
      andThenS (headOkS pj h h')
        (andThenS (firstArgS pk cv as bs)
          (do
            let T ← inf h
            match T with
            | .val t => spineTS rc cv wh t as bs
            | _ => convArgsS cv as bs))
    else pure false
  | _, _ => pure false

theorem appRuleS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop}
    {pk : M σ Nat} (hpk : Triple I pk fun _ => True)
    {pj : Name → Nat → Val → Val → M σ Bool} (hpj : PjFnS m d I pj)
    {rc : Expr → Frame → M σ Unit} (hrc : RecFnS env I rc) {cv : CvS σ}
    {wh : Val → M σ Val} {inf : Val → M σ TVal} (hcv : TCvFnS m d I cv)
    (hwh : RedFnS m d I wh) (hinf : HdFnS m d I inf) {a b : Val} (ha : a.GoodAt env d)
    (hb : b.GoodAt env d) :
    Triple I (appRuleS pk pj rc cv wh inf a b) fun r => r = true → ConvAt m.M d a.rb b.rb := by
  unfold appRuleS
  split
  · rename_i hd as hd' bs
    obtain ⟨hhd, has⟩ := app_good_inv ha
    obtain ⟨hhd', hbs⟩ := app_good_inv hb
    split
    · refine andThenS_true (headOkS_sound m hpj hhd hhd') fun hhead => ?_
      refine andThenS_true (firstArgS_spec m hpk hcv has hbs) fun _ => ?_
      rw [Val.rb, Val.rb]
      refine Triple.bind (hinf hd hhd) fun T hT => ?_
      split
      · rename_i t
        obtain ⟨hcl, htG⟩ := hT t rfl
        exact spineTS_sound m hrc hcv hwh as bs t _ _ htG has hbs
          (fun φ => hcl φ _ (hhead φ))
      · exact convArgsS_sound m hcv as bs _ _ has hbs hhead
    · exact Triple.pure fun h => nomatch h
  · exact Triple.pure fun h => nomatch h

/-! ## Two projections of the same field -/

/-- **`cv_proj`** (`14_cv.pk`): the field `i` of the structures `a₀` and `b₀` of `s`.  They are
reduced, and unfolded in turn as often as is told, the side that is told; they may come out the
same, or be equal by the rule of applications.  Then the fields themselves are compared, where
both reduce, and otherwise the two structures as they were. -/
def projLoopS (pk : M σ Nat) (env : Env) (wc unf : Val → M σ Val) (app : Val → Val → M σ Bool)
    (cv : CvS σ) (s : Name) (i : Nat) (a₀ b₀ : Val) : Nat → Val → Val → M σ Bool
  | n, a, b =>
    wc a >>= fun a₁ => wc b >>= fun b₁ =>
      if a₁ = b₁ then pure true
      else
        match n with
        | 0 =>
          match projRed env s i a₁ with
          | none => cv a₀ b₀ none
          | some x =>
            match projRed env s i b₁ with
            | none => cv a₀ b₀ none
            | some y => cv x y none
        | n + 1 =>
          orElseS (tryS pk (app a₁ b₁))
            (pk >>= fun c =>
              (if c = 1 then pure a₁ else unf a₁) >>= fun a₂ =>
                (if c = 0 then pure b₁ else unf b₁) >>= fun b₂ =>
                  projLoopS pk env wc unf app cv s i a₀ b₀ n a₂ b₂)

def projRuleS (pk : M σ Nat) (env : Env) (wc unf : Val → M σ Val) (app : Val → Val → M σ Bool)
    (cv : CvS σ) (s : Name) (i : Nat) (a b : Val) : M σ Bool :=
  pk >>= fun n => projLoopS pk env wc unf app cv s i a b n a b

theorem projLoopS_sound {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    {I : σ → Prop} {pk : M σ Nat} (hpk : Triple I pk fun _ => True) {wc unf : Val → M σ Val}
    (hwc : RedFnS m d I wc) (hunf : RedFnS m d I unf) {app : Val → Val → M σ Bool}
    (happ : ∀ a b, a.GoodAt env d → b.GoodAt env d →
      Triple I (app a b) fun r => r = true → ConvAt m.M d a.rb b.rb)
    {cv : CvS σ} (hcv : TCvFnS m d I cv) {s : Name} {i : Nat} {a₀ b₀ : Val}
    (ha₀ : a₀.GoodAt env d) (hb₀ : b₀.GoodAt env d) :
    ∀ (n : Nat) (a b : Val), a.GoodAt env d → b.GoodAt env d → RedAt m.M d a₀.rb a.rb →
      RedAt m.M d b₀.rb b.rb →
      Triple I (projLoopS pk env wc unf app cv s i a₀ b₀ n a b) fun r => r = true →
        ConvAt m.M d (Val.proj s i a₀).rb (Val.proj s i b₀).rb := by
  have last : Triple I (cv a₀ b₀ none) fun r => r = true →
      ConvAt m.M d (Val.proj s i a₀).rb (Val.proj s i b₀).rb := by
    refine (hcv.conv ha₀ hb₀).mono fun r hr hk => ?_
    have hx := hr hk
    simp only [Val.rb]
    exact fun φ => DefEq.proj_sound (hx φ)
  intro n
  induction n with
  | zero =>
    intro a b ha hb hra hrb
    rw [projLoopS]
    refine Triple.bind (hwc a ha) fun a₁ ⟨ha1, haG⟩ => ?_
    refine Triple.bind (hwc b hb) fun b₁ ⟨hb1, hbG⟩ => ?_
    have ra := (hra.trans ha1).proj s i
    have rb := (hrb.trans hb1).proj s i
    split
    · rename_i he
      subst he
      exact Triple.pure fun _ => (TcAt.red ra rb (A := none) fun φ => DefEq.refl_sound : TcAt _ _ _ _ none)
    · dsimp only
      cases hx : projRed env s i a₁ with
      | none => exact last
      | some x =>
        cases hy : projRed env s i b₁ with
        | none => exact last
        | some y =>
          obtain ⟨hx1, hxG⟩ := projRed_sound m hin haG hx
          obtain ⟨hy1, hyG⟩ := projRed_sound m hin hbG hy
          exact (hcv.conv hxG hyG).mono fun r hr hk =>
            (TcAt.red (ra.trans hx1) (rb.trans hy1) (A := none) (hr hk) : TcAt _ _ _ _ none)
  | succ n ih =>
    intro a b ha hb hra hrb
    rw [projLoopS]
    refine Triple.bind (hwc a ha) fun a₁ ⟨ha1, haG⟩ => ?_
    refine Triple.bind (hwc b hb) fun b₁ ⟨hb1, hbG⟩ => ?_
    have ra := (hra.trans ha1).proj s i
    have rb := (hrb.trans hb1).proj s i
    split
    · rename_i he
      subst he
      exact Triple.pure fun _ => (TcAt.red ra rb (A := none) fun φ => DefEq.refl_sound : TcAt _ _ _ _ none)
    · refine orElseS_true (tryS_spec hpk ((happ a₁ b₁ haG hbG).mono fun r hr hk => ?_)) ?_
      · have hx := hr hk
        refine (TcAt.red ra rb (A := none) ?_ : TcAt _ _ _ _ none)
        exact fun φ => DefEq.proj_sound (hx φ)
      · refine Triple.bind hpk fun c _ => ?_
        have ua : Triple I (if c = 1 then pure a₁ else unf a₁) fun y =>
            RedAt m.M d a₁.rb y.rb ∧ y.GoodAt env d := by
          split
          · exact Triple.pure ⟨redAt_refl _ _ _, haG⟩
          · exact hunf a₁ haG
        have ub : Triple I (if c = 0 then pure b₁ else unf b₁) fun y =>
            RedAt m.M d b₁.rb y.rb ∧ y.GoodAt env d := by
          split
          · exact Triple.pure ⟨redAt_refl _ _ _, hbG⟩
          · exact hunf b₁ hbG
        refine Triple.bind ua fun a₂ ⟨ha2, haG2⟩ => ?_
        refine Triple.bind ub fun b₂ ⟨hb2, hbG2⟩ => ?_
        exact ih a₂ b₂ haG2 hbG2 ((hra.trans ha1).trans ha2) ((hrb.trans hb1).trans hb2)

theorem projRuleS_sound {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    {I : σ → Prop} {pk : M σ Nat} (hpk : Triple I pk fun _ => True) {wc unf : Val → M σ Val}
    (hwc : RedFnS m d I wc) (hunf : RedFnS m d I unf) {app : Val → Val → M σ Bool}
    (happ : ∀ a b, a.GoodAt env d → b.GoodAt env d →
      Triple I (app a b) fun r => r = true → ConvAt m.M d a.rb b.rb)
    {cv : CvS σ} (hcv : TCvFnS m d I cv) :
    PjFnS m d I (projRuleS pk env wc unf app cv) := by
  intro s i a b ha hb
  unfold projRuleS
  exact Triple.bind hpk fun n _ => projLoopS_sound m hin hpk hwc hunf happ hcv ha hb n a b ha hb
    (redAt_refl _ _ _) (redAt_refl _ _ _)

/-! ## `Nat` literals against constructor forms (L5) -/

/-- A literal against `Nat.zero`, or against `Nat.succ x` (`natRule`).  `none`: the rule does
not apply; `some r`: its verdict. -/
def natRuleS (cv : CvS σ) (a b : Val) : M σ (Option Bool) :=
  match a, b with
  | .lit (.natVal 0), .const c [] => if c = natZeroName then pure (some true) else pure none
  | .const c [], .lit (.natVal 0) => if c = natZeroName then pure (some true) else pure none
  | .lit (.natVal (k + 1)), .app (.const c []) [x] =>
    if c = natSuccName then do
      let r ← cv (.lit (.natVal k)) x none
      pure (some r)
    else pure none
  | .app (.const c []) [x], .lit (.natVal (k + 1)) =>
    if c = natSuccName then do
      let r ← cv x (.lit (.natVal k)) none
      pure (some r)
    else pure none
  | _, _ => pure none

theorem natRuleS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop} {cv : CvS σ}
    (hcv : TCvFnS m d I cv) {a b : Val} (ha : a.GoodAt env d) (hb : b.GoodAt env d) :
    Triple I (natRuleS cv a b) fun o => o = some true → ConvAt m.M d a.rb b.rb := by
  unfold natRuleS
  split
  · split
    · rename_i hc
      subst hc
      refine Triple.pure fun _ => ?_
      simp only [Val.rb]
      exact fun φ => DefEq.natZero_sound
    · exact Triple.pure fun h => nomatch h
  · split
    · rename_i hc
      subst hc
      refine Triple.pure fun _ => ?_
      simp only [Val.rb]
      exact fun φ => DefEq.symm_sound DefEq.natZero_sound
    · exact Triple.pure fun h => nomatch h
  · rename_i k c x
    split
    · rename_i hc
      subst hc
      have hx : x.GoodAt env d := (app_good_inv hb).2 x List.mem_cons_self
      refine Triple.bind (hcv.conv (lit_nat_good ha) hx) fun r hr => ?_
      refine Triple.pure fun h => ?_
      have hc := hr (Option.some.inj h)
      simp only [Val.rb, rbs, Expr.mkAppN] at hc ⊢
      exact fun φ => DefEq.natSucc_sound (hc φ)
    · exact Triple.pure fun h => nomatch h
  · rename_i c x k
    split
    · rename_i hc
      subst hc
      have hx : x.GoodAt env d := (app_good_inv ha).2 x List.mem_cons_self
      refine Triple.bind (hcv.conv hx (lit_nat_good hb)) fun r hr => ?_
      refine Triple.pure fun h => ?_
      have hc := hr (Option.some.inj h)
      simp only [Val.rb, rbs, Expr.mkAppN] at hc ⊢
      exact fun φ => DefEq.symm_sound (DefEq.natSucc_sound (DefEq.symm_sound (hc φ)))
    · exact Triple.pure fun h => nomatch h
  · exact Triple.pure fun h => nomatch h

/-! ## δ -/

/-- **`whnf_core(unfold(v))`** (`14_cv.pk`: `var x = unfold(a); a = whnf_core(x);`).  `unf` is
the machine's δ step (`unfoldMS`: the memo `red`, the budget tick, the origins of the stored
value's evaluation, `apply_all`); the rule is proved for every reduction. -/
def unfoldS (unf : Val → M σ Val) (wc : Val → M σ Val) (v : Val) : M σ Val :=
  unf v >>= fun r => wc r

theorem unfoldS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop}
    {unf : Val → M σ Val} {wc : Val → M σ Val} (hunf : RedFnS m d I unf)
    (hwc : RedFnS m d I wc) : RedFnS m d I (unfoldS unf wc) := by
  intro v hv
  unfold unfoldS
  refine Triple.bind (hunf v hv) fun r' hr' => ?_
  exact (hwc r' hr'.2).mono fun r hr => ⟨hr'.1.trans hr.1, hr.2⟩

/-- A side is unfolded as many times as is told. -/
def unfoldNS (uw : Val → M σ Val) : Nat → Val → M σ Val
  | 0, v => pure v
  | n + 1, v => uw v >>= unfoldNS uw n

theorem unfoldNS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop} {uw : Val → M σ Val}
    (huw : RedFnS m d I uw) : ∀ n, RedFnS m d I (unfoldNS uw n)
  | 0 => fun v hv => Triple.pure ⟨redAt_refl _ _ _, hv⟩
  | n + 1 => fun v hv => by
    rw [unfoldNS]
    refine Triple.bind (huw v hv) fun r hr => ?_
    exact (unfoldNS_sound m huw n r hr.2).mono fun r' hr' => ⟨hr.1.trans hr'.1, hr'.2⟩

/-- **Do the two sides meet** after as many unfoldings of each as is told?  (`cv_low`: the lower
side unfolds to the other one; two applications with a constructor among their arguments: both
once.) -/
def meetS (pk : M σ Nat) (uw : Val → M σ Val) (a b : Val) : M σ Bool :=
  pk >>= fun j => pk >>= fun k =>
    unfoldNS uw j a >>= fun a' => unfoldNS uw k b >>= fun b' => pure (decide (a' = b'))

theorem meetS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop} {pk : M σ Nat}
    (hpk : Triple I pk fun _ => True) {uw : Val → M σ Val} (huw : RedFnS m d I uw) {a b : Val}
    (ha : a.GoodAt env d) (hb : b.GoodAt env d) (A : Option Expr) :
    Triple I (meetS pk uw a b) fun r => r = true → TcAt m.M d a.rb b.rb A := by
  unfold meetS
  refine Triple.bind hpk fun j _ => Triple.bind hpk fun k _ => ?_
  refine Triple.bind (unfoldNS_sound m huw j a ha) fun a' ha' => ?_
  refine Triple.bind (unfoldNS_sound m huw k b hb) fun b' hb' => ?_
  refine Triple.pure fun h => ?_
  have h := of_decide_eq_true h
  subst h
  exact TcAt.red ha'.1 hb'.1 (ConvAt.tc (fun φ => DefEq.refl_sound) _)

/-- One unfolding, or all the way (`whnf`), as is told. -/
def goS (pk : M σ Nat) (uw wh : Val → M σ Val) (v : Val) : M σ Val :=
  pk >>= fun c => if c = 0 then uw v else wh v

theorem goS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop} {pk : M σ Nat}
    (hpk : Triple I pk fun _ => True) {uw wh : Val → M σ Val} (huw : RedFnS m d I uw)
    (hwh : RedFnS m d I wh) : RedFnS m d I (goS pk uw wh) := by
  intro v hv
  unfold goS
  refine Triple.bind hpk fun c _ => ?_
  split
  · exact huw v hv
  · exact hwh v hv

/-- **`one_sided`** (`oneSided`).  `none`: nothing changed.  At a string literal the constructor
form is returned as built (`str_lit_of_list`, `14_cv.pk`: no `whnf_core` of it). -/
def oneSidedS (env : Env) (wcf : Val → M σ Val) (s u : Val) : M σ (Option Val) :=
  match s with
  | .lit (.strVal str) =>
    match u with
    | .app (.const c []) [_] =>
      if c = stringOfListName then
        match strOfListVal env str with
        | some r => pure (some r)
        | none => pure none
      else pure none
    | _ => pure none
  | _ =>
    match s.headArgs.1 with
    | .proj .. => do
      let s₂ ← wcf s
      pure (if s₂ = s then none else some s₂)
    | _ => pure none

theorem oneSidedS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop} {wcf : Val → M σ Val}
    (hwcf : RedFnS m d I wcf) {s u : Val} (hs : s.GoodAt env d) :
    Triple I (oneSidedS env wcf s u) fun o => ∀ s₂, o = some s₂ →
      RedAt m.M d s.rb s₂.rb ∧ s₂.GoodAt env d := by
  unfold oneSidedS
  split
  · split
    · split
      · split
        · rename_i r hr
          obtain ⟨h1, h2⟩ := strOfListVal_sound m hs hr
          refine Triple.pure fun s₂ h => ?_
          obtain rfl := Option.some.inj h
          exact ⟨h1.cond, h2⟩
        · exact Triple.pure fun _ h => nomatch h
      · exact Triple.pure fun _ h => nomatch h
    · exact Triple.pure fun _ h => nomatch h
  · split
    · refine Triple.bind (hwcf s hs) fun s' hs' => ?_
      refine Triple.pure fun s₂ h' => ?_
      split at h'
      · exact nomatch h'
      · obtain rfl := Option.some.inj h'
        exact hs'
    · exact Triple.pure fun _ h => nomatch h

/-! ## The stuck phase -/

/-- **S5** (`etaRule`): exactly one side is a λ-closure. -/
def etaRuleS (rc : Expr → Frame → M σ Unit)
    (cv : CvS σ) (cu : Val → Val → M σ Bool) (wh : Val → M σ Val)
    (ap : Val → List Val → M σ Val) (a b : Val) (A : Option Val) : M σ Bool :=
  if (a.isLam && b.etaTag) || (b.isLam && a.etaTag) then lamRuleS rc cv cu wh ap a b A
  else pure false

theorem etaRuleS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop}
    {rc : Expr → Frame → M σ Unit} (hrc : RecFnS env I rc) {cv : CvS σ}
    {cu : Val → Val → M σ Bool} {wh : Val → M σ Val} {ap : Val → List Val → M σ Val}
    (hcv : ∀ d, TCvFnS m d I cv) (hcu : UFnS m d I cu) (hwh : ∀ d, RedFnS m d I wh)
    (hap : ∀ d, AppFnS m d I ap) : TCvFnS m d I (etaRuleS rc cv cu wh ap) := by
  intro a b A ha hb hA
  unfold etaRuleS
  split
  · exact lamRuleS_sound m hrc hcv hcu hwh hap ha hb hA
  · exact Triple.pure fun h => nomatch h

/-- **The last rules**: the arguments of two applications, λ-η by tags, the rest (`moreStepS`). -/
def endStepS (pk : M σ Nat) (pj : Name → Nat → Val → Val → M σ Bool) (rc : Expr → Frame → M σ Unit)
    (cv : CvS σ) (cu : Val → Val → M σ Bool) (more : CvS σ) (wh : Val → M σ Val)
    (ap : Val → List Val → M σ Val) (inf : Val → M σ TVal) (a b : Val)
    (A : Option Val) : M σ Bool :=
  orElseS (appRuleS pk pj rc cv wh inf a b) (orElseS (etaRuleS rc cv cu wh ap a b A) (more a b A))

theorem endStepS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop}
    {pk : M σ Nat} (hpk : Triple I pk fun _ => True)
    {pj : Name → Nat → Val → Val → M σ Bool} (hpj : PjFnS m d I pj)
    {rc : Expr → Frame → M σ Unit} (hrc : RecFnS env I rc) {cv more : CvS σ}
    {cu : Val → Val → M σ Bool} {wh : Val → M σ Val}
    {ap : Val → List Val → M σ Val} {inf : Val → M σ TVal}
    (hcv : ∀ d, TCvFnS m d I cv) (hcu : UFnS m d I cu) (hmore : TCvFnS m d I more)
    (hwh : ∀ d, RedFnS m d I wh) (hap : ∀ d, AppFnS m d I ap)
    (hinf : HdFnS m d I inf) : TCvFnS m d I (endStepS pk pj rc cv cu more wh ap inf) := by
  intro a b A ha hb hA
  unfold endStepS
  refine orElseS_true
    ((appRuleS_sound m hpk hpj hrc (hcv d) (hwh d) hinf ha hb).mono fun r hr h => (hr h).tc _) ?_
  exact orElseS_true (etaRuleS_sound m hrc hcv hcu hwh hap a b A ha hb hA)
    (hmore a b A ha hb hA)

/-- **The stuck phase** (`stuckStep`). -/
def stuckStepS (pj : Name → Nat → Val → Val → M σ Bool) (cv fin : CvS σ) (wcf : Val → M σ Val)
    (a b : Val) (A : Option Val) : M σ Bool :=
  orElseS (headOkS pj a b)
    (do
      let a₂ ← wcf a
      let b₂ ← wcf b
      if a₂ = a ∧ b₂ = b then fin a b A
      else cv a₂ b₂ A)

theorem stuckStepS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop}
    {pj : Name → Nat → Val → Val → M σ Bool} (hpj : PjFnS m d I pj) {cv fin : CvS σ}
    {wcf : Val → M σ Val} (hcv : TCvFnS m d I cv) (hfin : TCvFnS m d I fin)
    (hwcf : RedFnS m d I wcf) : TCvFnS m d I (stuckStepS pj cv fin wcf) := by
  intro a b A ha hb hA
  unfold stuckStepS
  refine orElseS_true ((headOkS_sound m hpj ha hb).mono fun r hr h => (hr h).tc _) ?_
  refine Triple.bind (hwcf a ha) fun a₂ ha₂ => ?_
  obtain ⟨hra, haG⟩ := ha₂
  refine Triple.bind (hwcf b hb) fun b₂ hb₂ => ?_
  obtain ⟨hrb, hbG⟩ := hb₂
  split
  · exact hfin a b A ha hb hA
  · exact (hcv a₂ b₂ A haG hbG hA).mono fun r hr h => TcAt.red hra hrb (hr h)

/-! ## Lazy δ -/

/-- **L7** (`deltaPhase`).  Where one side alone unfolds it may be reduced all the way (`goS`);
where both do, they may meet (`meetS`); at one constant on both sides the arguments are compared
before the unfolding. -/
def deltaPhaseS (pk : M σ Nat) (env : Env) (loop stuck : CvS σ) (app : Val → Val → M σ Bool)
    (wh wc wcf unf : Val → M σ Val) (a b : Val) (A : Option Val) : M σ Bool :=
  match unfoldable env a, unfoldable env b with
  | none, none => stuck a b A
  | some _, none => do
    let o ← oneSidedS env wcf b a
    match o with
    | some b₂ => loop a b₂ A
    | none => do
      let a₂ ← goS pk (unfoldS unf wc) wh a
      loop a₂ b A
  | none, some _ => do
    let o ← oneSidedS env wcf a b
    match o with
    | some a₂ => loop a₂ b A
    | none => do
      let b₂ ← goS pk (unfoldS unf wc) wh b
      loop a b₂ A
  | some (ra, _, ca), some (rb, _, cb) =>
    orElseS (meetS pk (unfoldS unf wc) a b)
      (if rankGt ra rb then do
        let a₂ ← unfoldS unf wc a
        loop a₂ b A
      else if rankGt rb ra then do
        let b₂ ← unfoldS unf wc b
        loop a b₂ A
      else
        orElseS (if ca = cb then app a b else pure false)
          (do
            let a₂ ← unfoldS unf wc a
            let b₂ ← unfoldS unf wc b
            loop a₂ b₂ A))

theorem deltaPhaseS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop}
    {pk : M σ Nat} (hpk : Triple I pk fun _ => True) {loop stuck : CvS σ}
    {app : Val → Val → M σ Bool} {wh wc wcf unf : Val → M σ Val}
    (hloop : TCvFnS m d I loop) (hstuck : TCvFnS m d I stuck)
    (happ : ∀ a b, a.GoodAt env d → b.GoodAt env d →
      Triple I (app a b) fun r => r = true → ConvAt m.M d a.rb b.rb)
    (hwh : RedFnS m d I wh) (hwc : RedFnS m d I wc) (hwcf : RedFnS m d I wcf)
    (hunf0 : RedFnS m d I unf) :
    TCvFnS m d I (deltaPhaseS pk env loop stuck app wh wc wcf unf) := by
  intro a b A ha hb hA
  have hunf := unfoldS_sound (env := env) m hunf0 hwc
  have hgo := goS_sound m hpk hunf hwh
  have left : ∀ {f : Val → M σ Val}, RedFnS m d I f → Triple I (f a >>= fun a₂ => loop a₂ b A)
      fun r => r = true → TcAt m.M d a.rb b.rb (A.map Val.rb) := fun hf => by
    refine Triple.bind (hf a ha) fun a₂ h₂ => ?_
    exact (hloop a₂ b A h₂.2 hb hA).mono fun r hr hl =>
      TcAt.red h₂.1 (redAt_refl _ _ _) (hr hl)
  have right : ∀ {f : Val → M σ Val}, RedFnS m d I f → Triple I (f b >>= fun b₂ => loop a b₂ A)
      fun r => r = true → TcAt m.M d a.rb b.rb (A.map Val.rb) := fun hf => by
    refine Triple.bind (hf b hb) fun b₂ h₂ => ?_
    exact (hloop a b₂ A ha h₂.2 hA).mono fun r hr hl =>
      TcAt.red (redAt_refl _ _ _) h₂.1 (hr hl)
  unfold deltaPhaseS
  split
  · exact hstuck a b A ha hb hA
  · refine Triple.bind (oneSidedS_sound m hwcf hb) fun o ho => ?_
    split
    · rename_i b₂
      obtain ⟨hr, hG⟩ := ho b₂ rfl
      exact (hloop a b₂ A ha hG hA).mono fun r hr' hl =>
        TcAt.red (redAt_refl _ _ _) hr (hr' hl)
    · exact left hgo
  · refine Triple.bind (oneSidedS_sound m hwcf ha) fun o ho => ?_
    split
    · rename_i a₂
      obtain ⟨hr, hG⟩ := ho a₂ rfl
      exact (hloop a₂ b A hG hb hA).mono fun r hr' hl =>
        TcAt.red hr (redAt_refl _ _ _) (hr' hl)
    · exact right hgo
  · refine orElseS_true (meetS_sound m hpk hunf ha hb _) ?_
    split
    · exact left hunf
    · split
      · exact right hunf
      · refine orElseS_true ?_ ?_
        · split
          · exact (happ a b ha hb).mono fun r hr (h : r = true) => (hr h).tc (A.map Val.rb)
          · exact Triple.pure fun h => nomatch h
        · refine Triple.bind (hunf a ha) fun a₂ ha₂ => ?_
          refine Triple.bind (hunf b hb) fun b₂ hb₂ => ?_
          exact (hloop a₂ b₂ A ha₂.2 hb₂.2 hA).mono fun r hr hl =>
            TcAt.red ha₂.1 hb₂.1 (hr hl)

/-- **L6** (`natStep`): `Nat` acceleration of a CLOSED side.  `none`: not applicable. -/
def natStepS (env : Env) (wh : Val → M σ Val) (v : Val) : M σ (Option Val) :=
  if v.vd = 0 then reduceNatS env wh v else pure none

theorem natStepS_sound {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    {I : σ → Prop} {wh : Val → M σ Val} {v : Val} (hv : v.GoodAt env d)
    (hwh : RedFnS m d I wh) :
    Triple I (natStepS env wh v) fun o => ∀ r, o = some r →
      RedAt m.M d v.rb r.rb ∧ r.GoodAt env d := by
  unfold natStepS
  split
  · exact reduceNatS_sound m hin hv hwh
  · exact Triple.pure fun _ h => nomatch h

/-- **One round of `lazy_delta`** (`lazyStep`).  `nat` is the `Nat` literal step of a side
(`natStepS` on a closed side); its second argument is the OTHER side.  Two choices are asked for
at the start of a round of two different sides: whether to stop (the answer is `false`: a budget
is used up), and whether to go to the last rules at once (two applications whose
heads do not unfold). -/
def lazyStepS (pk : M σ Nat) (rc : Expr → Frame → M σ Unit)
    (env : Env) (cv loop : CvS σ) (cu : Val → Val → M σ Bool) (fin stuck : CvS σ)
    (app : Val → Val → M σ Bool)
    (wh wc wcf unf : Val → M σ Val) (ap : Val → List Val → M σ Val)
    (nat : Val → Val → M σ (Option Val)) (a b : Val) (A : Option Val) : M σ Bool :=
  if a = b then pure true
  else
    pk >>= fun stop =>
    if stop ≠ 0 then pure false
    else
    pk >>= fun e =>
    if e ≠ 0 then fin a b A
    else
    match a, b with
    | .sort u, .sort v => pure (Level.isEquiv u v)
    | .pi .., .pi .. => convPiS rc cv a b
    | .lam .., .lam .. => lamRuleS rc cv cu wh ap a b A
    | .lit _, .lit _ => pure false
    | _, _ => do
      let o ← natRuleS cv a b
      match o with
      | some r => pure r
      | none => do
        let oa ← nat a b
        match oa with
        | some a₂ => do
          let a₃ ← wc a₂
          loop a₃ b A
        | none => do
          let ob ← nat b a
          match ob with
          | some b₂ => do
            let b₃ ← wc b₂
            loop a b₃ A
          | none => deltaPhaseS pk env loop stuck app wh wc wcf unf a b A

theorem lazyStepS_sound {env : Env} (m : EnvModel V env) (_hin : ∀ φ, RulesInputs m φ)
    {I : σ → Prop} {pk : M σ Nat} (hpk : Triple I pk fun _ => True)
    {rc : Expr → Frame → M σ Unit} (hrc : RecFnS env I rc) {cv loop fin stuck : CvS σ}
    {cu : Val → Val → M σ Bool} {app : Val → Val → M σ Bool}
    {wh wc wcf unf : Val → M σ Val} {ap : Val → List Val → M σ Val}
    (hcv : ∀ d, TCvFnS m d I cv) (hloop : TCvFnS m d I loop) (hcu : UFnS m d I cu)
    (hfin : TCvFnS m d I fin) (hstuck : TCvFnS m d I stuck)
    (happ : ∀ a b, a.GoodAt env d → b.GoodAt env d →
      Triple I (app a b) fun r => r = true → ConvAt m.M d a.rb b.rb)
    (hwh : ∀ d, RedFnS m d I wh) (hwc : RedFnS m d I wc)
    (hwcf : RedFnS m d I wcf) (hunf : RedFnS m d I unf) (hap : ∀ d, AppFnS m d I ap)
    {nat : Val → Val → M σ (Option Val)}
    (hnat : ∀ v o, v.GoodAt env d → Triple I (nat v o) fun o => ∀ r, o = some r →
      RedAt m.M d v.rb r.rb ∧ r.GoodAt env d) :
    TCvFnS m d I (lazyStepS pk rc env cv loop cu fin stuck app wh wc wcf unf ap nat) := by
  intro a b A ha hb hA
  unfold lazyStepS
  split
  · rename_i he
    subst he
    exact Triple.pure fun _ => ConvAt.tc (fun φ => DefEq.refl_sound) _
  · refine Triple.bind hpk fun go _ => ?_
    split
    · exact Triple.pure fun h => nomatch h
    refine Triple.bind hpk fun e _ => ?_
    split
    · exact hfin a b A ha hb hA
    split
    · rename_i u v _
      refine Triple.pure fun hl => ?_
      simp only [Val.rb]
      exact ConvAt.tc (fun φ => DefEq.sort_sound hl) _
    · exact (convPiS_sound m hrc hcv ha hb).mono fun r hr h => (hr h).tc _
    · exact lamRuleS_sound m hrc hcv hcu hwh hap ha hb hA
    · exact Triple.pure fun h => nomatch h
    · refine Triple.bind (natRuleS_sound m (hcv d) ha hb) fun o ho => ?_
      split
      · rename_i r
        exact Triple.pure fun h => (ho (by rw [h])).tc _
      · refine Triple.bind (hnat a b ha) fun oa hoa => ?_
        split
        · rename_i a₂
          obtain ⟨hr1, hG1⟩ := hoa a₂ rfl
          refine Triple.bind (hwc a₂ hG1) fun a₃ h₃ => ?_
          exact (hloop a₃ b A h₃.2 hb hA).mono fun r hr h =>
            TcAt.red (hr1.trans h₃.1) (redAt_refl _ _ _) (hr h)
        · refine Triple.bind (hnat b a hb) fun ob hob => ?_
          split
          · rename_i b₂
            obtain ⟨hr1, hG1⟩ := hob b₂ rfl
            refine Triple.bind (hwc b₂ hG1) fun b₃ h₃ => ?_
            exact (hloop a b₃ A ha h₃.2 hA).mono fun r hr h =>
              TcAt.red (redAt_refl _ _ _) (hr1.trans h₃.1) (hr h)
          · exact deltaPhaseS_sound m hpk hloop hstuck happ (hwh d) hwc hwcf hunf a b A ha hb hA

end NM

#print axioms NM.lazyStepS_sound
#print axioms NM.convUStepS_sound
