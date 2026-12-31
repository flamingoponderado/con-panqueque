import ConPanqueque.NM.ConvKit

/-!
# NM/ConvRules: the rules of conversion, each with its soundness

Every rule takes the functions it calls as parameters (`cv`: conversion at an optional type,
`cu`: the unconditional comparison, `wh`/`wc`/`wcf`: `whnf`, cheap and full `whnf_core`, `ap`:
`apply_all`, `inf`/`chk`: inference and checking) with their claims, as `NM/InferRules.lean`
does; `NM/Conv.lean` ties them by fuel.

A verdict is `Option Bool`: only `some true` carries a claim.  `none` is an error (or "out of
fuel") and PROPAGATES through every combinator (`andThen`, `orElse`): a sub-attempt that errs
makes the whole query err, it is never read as "no".

* `convPi` — `∀` against `∀`: domains, then codomains at one fresh variable (untyped).
* `extRule` — the typed rule for a λ on either side: the type reduces to a `∀`; both sides are
  APPLIED to one fresh variable of its domain and compared at its codomain.  λ-congruence and
  λ-η at once; no domain comparison, no inference.
* `lamsRule`, `convUStep` — an UNTYPED comparison that meets a λ: both sides are inferred; a
  side with a type value gives the type, the other is checked against it, and the comparison
  is repeated at that type; two λ-closures compare domains and recurse on the bodies.
* `headOk`, `convArgs`, `spineT`, `appRule` — same-head spines, arguments LEFT TO RIGHT, each
  pair at the domain of the head's type (walked along the first spine's arguments).
* `natRule` — a `Nat` literal against `Nat.zero` / `Nat.succ x`.
* `unfoldM`, `deltaPhase`, `stuckStep`, `lazyStep` — lazy δ and the stuck phase.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V] {d : Nat}

/-- A conversion function: two values and the type they are compared at, if one is known. -/
abbrev Cv := Val → Val → Option Val → Option Bool

/-- The claim of a conversion function at a depth. -/
def TCvFn {env : Env} (m : EnvModel V env) (d : Nat) (cv : Cv) : Prop :=
  ∀ a b A, a.GoodAt env d → b.GoodAt env d → (∀ T, A = some T → T.GoodAt env d) →
    cv a b A = some true → TcAt m.M d a.rb b.rb (A.map Val.rb)

/-- The claim of the unconditional comparison at a depth. -/
def UFn {env : Env} (m : EnvModel V env) (d : Nat) (cu : Val → Val → Option Bool) : Prop :=
  ∀ a b, a.GoodAt env d → b.GoodAt env d → cu a b = some true → EqUAt m.M d a.rb b.rb

theorem TCvFn.conv {env : Env} {m : EnvModel V env} {cv : Cv} (h : TCvFn m d cv) {a b : Val}
    (ha : a.GoodAt env d) (hb : b.GoodAt env d) (hc : cv a b none = some true) :
    ConvAt m.M d a.rb b.rb :=
  h a b none ha hb (fun _ h => nomatch h) hc

theorem TCvFn.typed {env : Env} {m : EnvModel V env} {cv : Cv} (h : TCvFn m d cv) {a b T : Val}
    (ha : a.GoodAt env d) (hb : b.GoodAt env d) (hT : T.GoodAt env d)
    (hc : cv a b (some T) = some true) (φ : Name → Nat) :
    DefEqExpandSem m.M φ d a.rb b.rb T.rb :=
  h a b (some T) ha hb (fun _ h => by cases h; exact hT) hc φ

theorem TcAt.red {M : Name → List Nat → V} {a a' b b' : Expr} {A : Option Expr}
    (ha : RedAt M d a a') (hb : RedAt M d b b') (h : TcAt M d a' b' A) : TcAt M d a b A :=
  fun φ => TcSem.redL (ha φ) (TcSem.redR (hb φ) (h φ))

/-! ## Verdict combinators: errors propagate -/

/-- Both: the second is consulted only after a `true`. -/
def andThen (r k : Option Bool) : Option Bool :=
  match r with
  | some true => k
  | some false => some false
  | none => none

/-- Either: the second is consulted only after a `false`. -/
def orElse (r k : Option Bool) : Option Bool :=
  match r with
  | some true => some true
  | some false => k
  | none => none

theorem andThen_true {r k : Option Bool} (h : andThen r k = some true) :
    r = some true ∧ k = some true := by
  cases r with
  | none => simp [andThen] at h
  | some x => cases x with
    | false => simp [andThen] at h
    | true => exact ⟨rfl, h⟩

theorem orElse_true {r k : Option Bool} (h : orElse r k = some true) :
    r = some true ∨ k = some true := by
  cases r with
  | none => simp [orElse] at h
  | some x => cases x with
    | false => exact Or.inr h
    | true => exact Or.inl rfl

/-! ## `∀` against `∀` -/

/-- **`conv_pi`**: the domains, then the codomains at one fresh variable typed with the second
domain, at the depth of the two closures. -/
def convPi (cv : Cv) (a b : Val) : Option Bool :=
  match a, b with
  | .pi ty₁ b₁ i₁ s₁, .pi ty₂ b₂ i₂ s₂ =>
    match eval ty₁ ⟨i₁, s₁⟩, eval ty₂ ⟨i₂, s₂⟩ with
    | some d₁, some d₂ =>
      andThen (cv d₁ d₂ none)
        (match eval b₁ (trimFor b₁ ⟨i₁, fresh (max (vds s₁) (vds s₂)) d₂ :: s₁⟩),
            eval b₂ (trimFor b₂ ⟨i₂, fresh (max (vds s₁) (vds s₂)) d₂ :: s₂⟩) with
          | some c₁, some c₂ => cv c₁ c₂ none
          | _, _ => none)
    | _, _ => none
  | _, _ => none

theorem lam_lower {env : Env} {ty b : Expr} {i : Inst} {s : List Val} {l : Nat}
    (h : (Val.lam ty b i s).GoodAt env d) (hl : vds s ≤ l) : (Val.lam ty b i s).GoodAt env l := by
  have := h.at_vd
  rw [Val.vd] at this
  exact this.mono hl

theorem pi_lower {env : Env} {ty b : Expr} {i : Inst} {s : List Val} {l : Nat}
    (h : (Val.pi ty b i s).GoodAt env d) (hl : vds s ≤ l) : (Val.pi ty b i s).GoodAt env l := by
  have := h.at_vd
  rw [Val.vd] at this
  exact this.mono hl

theorem vds_le_of_lam {env : Env} {ty b : Expr} {i : Inst} {s : List Val}
    (h : (Val.lam ty b i s).GoodAt env d) : vds s ≤ d := by
  have := Val.Below.vd_le _ h.below
  rwa [Val.vd] at this

theorem vds_le_of_pi {env : Env} {ty b : Expr} {i : Inst} {s : List Val}
    (h : (Val.pi ty b i s).GoodAt env d) : vds s ≤ d := by
  have := Val.Below.vd_le _ h.below
  rwa [Val.vd] at this

theorem pi_rb {ty b : Expr} {i : Inst} {s : List Val} {dom : Val}
    (h : dom.rb = clos ty i (rbs s)) :
    (Val.pi ty b i s).rb = .forallE dom.rb
      ((b.instantiateLevelParams i.ps i.us).instantiateList (rbs s) 1) := by
  rw [Val.rb, clos_forallE, h]

theorem lam_rb {ty b : Expr} {i : Inst} {s : List Val} {dom : Val}
    (h : dom.rb = clos ty i (rbs s)) :
    (Val.lam ty b i s).rb = .lam dom.rb
      ((b.instantiateLevelParams i.ps i.us).instantiateList (rbs s) 1) := by
  rw [Val.rb, clos_lam, h]

theorem convPi_sound {env : Env} (m : EnvModel V env) {cv : Cv} (hcv : ∀ d, TCvFn m d cv)
    {a b : Val} (ha : a.GoodAt env d) (hb : b.GoodAt env d) (h : convPi cv a b = some true) :
    ConvAt m.M d a.rb b.rb := by
  unfold convPi at h
  split at h
  · rename_i ty₁ b₁ i₁ s₁ ty₂ b₂ i₂ s₂
    have hl : max (vds s₁) (vds s₂) ≤ d := Nat.max_le.mpr ⟨vds_le_of_pi ha, vds_le_of_pi hb⟩
    have hal := pi_lower ha (Nat.le_max_left (vds s₁) (vds s₂))
    have hbl := pi_lower hb (Nat.le_max_right (vds s₁) (vds s₂))
    have hc₁ := Clo.of_pi hal
    have hc₂ := Clo.of_pi hbl
    split at h
    · rename_i d₁ d₂ hd₁ hd₂
      obtain ⟨hr₁, hG₁⟩ := hc₁.dom hd₁
      obtain ⟨hr₂, hG₂⟩ := hc₂.dom hd₂
      obtain ⟨hdc, h⟩ := andThen_true h
      have hdom := (hcv _).conv hG₁ hG₂ hdc
      split at h
      · rename_i c₁ c₂ he₁ he₂
        obtain ⟨hb₁, hbG₁⟩ := (hc₁.mono (Nat.le_succ _)).body (fresh_good hG₂) he₁
        obtain ⟨hb₂, hbG₂⟩ := (hc₂.mono (Nat.le_succ _)).body (fresh_good hG₂) he₂
        have hbody := (hcv _).conv hbG₁ hbG₂ h
        rw [hb₁, hb₂, fresh_rb] at hbody
        refine ConvAt.mono (l := max (vds s₁) (vds s₂)) (fun φ => ?_)
          (Val.Below.wscoped _ hal.below) (Val.Below.wscoped _ hbl.below) hl
        rw [pi_rb hr₁, pi_rb hr₂]
        exact DefEq.forallE_sound (hdom φ) (hbody φ)
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h

/-! ## The typed rule for a λ: extensionality at the `∀` -/

/-- The level of the variable both sides are applied to. -/
def extLevel (a b T : Val) : Nat := max (max a.vd b.vd) T.vd

/-- **λ-congruence and λ-η, typed**: the type reduces to a `∀`; both sides applied to one fresh
variable of its domain are compared at its codomain under that variable. -/
def extRule (cv : Cv) (wh : Val → Option Val) (ap : Val → List Val → Option Val)
    (a b T : Val) : Option Bool :=
  match wh T with
  | some (.pi ty bd inst slots) =>
    match eval ty ⟨inst, slots⟩ with
    | some dom =>
      match ap a [fresh (extLevel a b T) dom], ap b [fresh (extLevel a b T) dom],
          eval bd (trimFor bd ⟨inst, fresh (extLevel a b T) dom :: slots⟩) with
      | some a', some b', some cod => cv a' b' (some cod)
      | _, _, _ => none
    | none => none
  | _ => none

theorem extRule_sound {env : Env} (m : EnvModel V env) {cv : Cv} {wh : Val → Option Val}
    {ap : Val → List Val → Option Val} (hcv : ∀ d, TCvFn m d cv) (hwh : ∀ d, RedFn m d wh)
    (hap : ∀ d, AppFn m d ap) {a b T : Val} (ha : a.GoodAt env d) (hb : b.GoodAt env d)
    (hT : T.GoodAt env d) (h : extRule cv wh ap a b T = some true) :
    TcAt m.M d a.rb b.rb (some T.rb) := by
  have hl : extLevel a b T ≤ d := Nat.max_le.mpr ⟨Nat.max_le.mpr
    ⟨Val.Below.vd_le a ha.below, Val.Below.vd_le b hb.below⟩, Val.Below.vd_le T hT.below⟩
  have hal : a.GoodAt env (extLevel a b T) :=
    ha.at_vd.mono (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
  have hbl : b.GoodAt env (extLevel a b T) :=
    hb.at_vd.mono (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
  have hTl : T.GoodAt env (extLevel a b T) := hT.at_vd.mono (Nat.le_max_right _ _)
  unfold extRule at h
  split at h
  · rename_i ty bd inst slots hw
    obtain ⟨hred, hpG⟩ := hwh _ T _ hTl hw
    have hc := Clo.of_pi hpG
    split at h
    · rename_i dom hdom
      obtain ⟨hd1, hdG⟩ := hc.dom hdom
      have hxG := fresh_good hdG
      split at h
      · rename_i a' b' cod ha' hb' hcod
        obtain ⟨hra, haG⟩ := hap _ a _ a' (hal.mono (Nat.le_succ _))
          (Goods.cons hxG Goods.nil) ha'
        obtain ⟨hrb, hbG⟩ := hap _ b _ b' (hbl.mono (Nat.le_succ _))
          (Goods.cons hxG Goods.nil) hb'
        obtain ⟨hc1, hcG⟩ := (hc.mono (Nat.le_succ _)).body hxG hcod
        have hk := (hcv _).typed haG hbG hcG h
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
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h

/-- **A λ on either side**: at a type, extensionality; with no type, the unconditional
comparison (which finds one). -/
def lamRule (cv : Cv) (cu : Val → Val → Option Bool) (wh : Val → Option Val)
    (ap : Val → List Val → Option Val) (a b : Val) : Option Val → Option Bool
  | some T => extRule cv wh ap a b T
  | none => cu a b

theorem lamRule_sound {env : Env} (m : EnvModel V env) {cv : Cv}
    {cu : Val → Val → Option Bool} {wh : Val → Option Val} {ap : Val → List Val → Option Val}
    (hcv : ∀ d, TCvFn m d cv) (hcu : UFn m d cu) (hwh : ∀ d, RedFn m d wh)
    (hap : ∀ d, AppFn m d ap) {a b : Val} {A : Option Val} (ha : a.GoodAt env d)
    (hb : b.GoodAt env d) (hA : ∀ T, A = some T → T.GoodAt env d)
    (h : lamRule cv cu wh ap a b A = some true) : TcAt m.M d a.rb b.rb (A.map Val.rb) := by
  cases A with
  | none => exact (hcu a b ha hb h).tc none
  | some T => exact extRule_sound m hcv hwh hap ha hb (hA T rfl) h

/-! ## An untyped comparison that meets a λ -/

/-- Two λ-closures, unconditionally: the domains, then the bodies under one fresh variable. -/
def lamsRule (cv : Cv) (cu : Val → Val → Option Bool) (ty₁ b₁ : Expr) (i₁ : Inst)
    (s₁ : List Val) (ty₂ b₂ : Expr) (i₂ : Inst) (s₂ : List Val) : Option Bool :=
  match eval ty₁ ⟨i₁, s₁⟩, eval ty₂ ⟨i₂, s₂⟩ with
  | some d₁, some d₂ =>
    andThen (cv d₁ d₂ none)
      (match eval b₁ (trimFor b₁ ⟨i₁, fresh (max (vds s₁) (vds s₂)) d₂ :: s₁⟩),
          eval b₂ (trimFor b₂ ⟨i₂, fresh (max (vds s₁) (vds s₂)) d₂ :: s₂⟩) with
        | some c₁, some c₂ => cu c₁ c₂
        | _, _ => none)
  | _, _ => none

theorem lamsRule_sound {env : Env} (m : EnvModel V env) {cv : Cv}
    {cu : Val → Val → Option Bool} (hcv : ∀ d, TCvFn m d cv) (hcu : ∀ d, UFn m d cu)
    {ty₁ b₁ : Expr} {i₁ : Inst} {s₁ : List Val} {ty₂ b₂ : Expr} {i₂ : Inst} {s₂ : List Val}
    (ha : (Val.lam ty₁ b₁ i₁ s₁).GoodAt env d) (hb : (Val.lam ty₂ b₂ i₂ s₂).GoodAt env d)
    (h : lamsRule cv cu ty₁ b₁ i₁ s₁ ty₂ b₂ i₂ s₂ = some true) :
    EqUAt m.M d (Val.lam ty₁ b₁ i₁ s₁).rb (Val.lam ty₂ b₂ i₂ s₂).rb := by
  have hl : max (vds s₁) (vds s₂) ≤ d := Nat.max_le.mpr ⟨vds_le_of_lam ha, vds_le_of_lam hb⟩
  have hal := lam_lower ha (Nat.le_max_left (vds s₁) (vds s₂))
  have hbl := lam_lower hb (Nat.le_max_right (vds s₁) (vds s₂))
  have hc₁ := Clo.of_lam hal
  have hc₂ := Clo.of_lam hbl
  unfold lamsRule at h
  split at h
  · rename_i d₁ d₂ hd₁ hd₂
    obtain ⟨hr₁, hG₁⟩ := hc₁.dom hd₁
    obtain ⟨hr₂, hG₂⟩ := hc₂.dom hd₂
    obtain ⟨hdc, h⟩ := andThen_true h
    have hdom := (hcv _).conv hG₁ hG₂ hdc
    split at h
    · rename_i c₁ c₂ he₁ he₂
      obtain ⟨hb₁, hbG₁⟩ := (hc₁.mono (Nat.le_succ _)).body (fresh_good hG₂) he₁
      obtain ⟨hb₂, hbG₂⟩ := (hc₂.mono (Nat.le_succ _)).body (fresh_good hG₂) he₂
      have hbody := hcu _ c₁ c₂ hbG₁ hbG₂ h
      rw [hb₁, hb₂, fresh_rb] at hbody
      refine EqUAt.mono (l := max (vds s₁) (vds s₂)) (fun φ => ?_)
        (Val.Below.wscoped _ hal.below) (Val.Below.wscoped _ hbl.below) hl
      rw [lam_rb hr₁, lam_rb hr₂]
      exact DefEqLams.outer_sound (hdom φ) (hbody φ)
    · exact nomatch h
  · exact nomatch h

/-- **The unconditional comparison**: both sides are inferred.  A type value of one side: the
other is checked against it and the two are compared at it.  Two λ-closures: `lamsRule`. -/
def convUStep (cv : Cv) (cu : Val → Val → Option Bool) (inf : Val → Option TVal)
    (chk : Val → TVal → Val → Option Bool) (a b : Val) : Option Bool :=
  match inf a, inf b with
  | some (.val t), some Tb => andThen (chk b Tb t) (cv a b (some t))
  | some (.lamTy ty₁ b₁ i₁ s₁), some (.val t) =>
    andThen (chk a (.lamTy ty₁ b₁ i₁ s₁) t) (cv a b (some t))
  | some (.lamTy ty₁ b₁ i₁ s₁), some (.lamTy ty₂ b₂ i₂ s₂) =>
    lamsRule cv cu ty₁ b₁ i₁ s₁ ty₂ b₂ i₂ s₂
  | _, _ => none

theorem convUStep_sound {env : Env} (m : EnvModel V env) {cv : Cv}
    {cu : Val → Val → Option Bool} {inf : Val → Option TVal}
    {chk : Val → TVal → Val → Option Bool} (hcv : ∀ d, TCvFn m d cv) (hcu : ∀ d, UFn m d cu)
    (hinf : InfFn m d inf) (hchk : ChkFn m d chk) : UFn m d (convUStep cv cu inf chk) := by
  intro a b ha hb h
  unfold convUStep at h
  split at h
  · rename_i t Tb hia hib
    obtain ⟨hca, htG⟩ := hinf a _ ha hia
    obtain ⟨hcb, hTbG⟩ := hinf b _ hb hib
    obtain ⟨h1, h2⟩ := andThen_true h
    have hck := hchk b Tb t hb htG hcb hTbG h1
    have hk := (hcv d).typed ha hb htG h2
    exact fun φ => DefEqSemU.of_typed (hca φ) (hck φ) (hk φ)
  · rename_i ty₁ b₁ i₁ s₁ t hia hib
    obtain ⟨hca, hTaG⟩ := hinf a _ ha hia
    obtain ⟨hcb, htG⟩ := hinf b _ hb hib
    obtain ⟨h1, h2⟩ := andThen_true h
    have hck := hchk a _ t ha htG hca hTaG h1
    have hk := (hcv d).typed ha hb htG h2
    exact fun φ => DefEqSemU.symm (DefEqSemU.of_typed (hcb φ) (hck φ) (DefEqExpand.symm (hk φ)))
  · rename_i ty₁ b₁ i₁ s₁ ty₂ b₂ i₂ s₂ hia hib
    obtain ⟨hca, hTaG⟩ := hinf a _ ha hia
    obtain ⟨hcb, hTbG⟩ := hinf b _ hb hib
    have hlam := lamsRule_sound m hcv hcu hTaG hTbG h
    exact fun φ => DefEqSemU.same (hca φ) (hcb φ) (hlam φ)
  · exact nomatch h

/-! ## Same-head spines -/

/-- **The heads of two spines** (S1, S2, S4): identical, the same constant at equivalent
levels, or the same projection of convertible subjects. -/
def headOk (cv : Cv) (h h' : Val) : Option Bool :=
  if h = h' then some true
  else
    match h, h' with
    | .const c us, .const c' us' => some (decide (c = c') && Level.isEquivList us us')
    | .proj s i x, .proj s' i' x' => if s = s' ∧ i = i' then cv x x' none else some false
    | _, _ => some false

theorem headOk_sound {env : Env} (m : EnvModel V env) {cv : Cv} (hcv : TCvFn m d cv)
    {h h' : Val} (hh : h.GoodAt env d) (hh' : h'.GoodAt env d)
    (hk : headOk cv h h' = some true) : ConvAt m.M d h.rb h'.rb := by
  unfold headOk at hk
  split at hk
  · rename_i he
    subst he
    exact fun φ => DefEq.refl_sound
  · split at hk
    · rename_i c us c' us'
      simp only [Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq] at hk
      obtain ⟨rfl, hl⟩ := hk
      simp only [Val.rb]
      exact fun φ => DefEq.const_sound hl
    · rename_i s i x s' i' x'
      split at hk
      · rename_i hsi
        obtain ⟨rfl, rfl⟩ := hsi
        have hx := hcv.conv (proj_good_inv hh) (proj_good_inv hh') hk
        simp only [Val.rb]
        exact fun φ => DefEq.proj_sound (hx φ)
      · exact nomatch hk
    · exact nomatch hk

/-- Pairwise untyped comparison, left to right. -/
def convArgs (cv : Cv) : List Val → List Val → Option Bool
  | [], [] => some true
  | a :: as, b :: bs => andThen (cv a b none) (convArgs cv as bs)
  | _, _ => some false

theorem convArgs_sound {env : Env} (m : EnvModel V env) {cv : Cv} (hcv : TCvFn m d cv) :
    ∀ (as bs : List Val) (f₁ f₂ : Expr), Goods env d as → Goods env d bs →
      ConvAt m.M d f₁ f₂ → convArgs cv as bs = some true →
      ConvAt m.M d (Expr.mkAppN f₁ (rbs as)) (Expr.mkAppN f₂ (rbs bs))
  | [], [], _, _, _, _, hf, _ => hf
  | a :: as, b :: bs, f₁, f₂, ha, hb, hf, h => by
    rw [convArgs] at h
    obtain ⟨h1, h2⟩ := andThen_true h
    have hab := hcv.conv (ha a List.mem_cons_self) (hb b List.mem_cons_self) h1
    simp only [rbs, Expr.mkAppN]
    exact convArgs_sound m hcv as bs _ _ (fun x hx => ha x (List.mem_cons_of_mem _ hx))
      (fun x hx => hb x (List.mem_cons_of_mem _ hx))
      (fun φ => DefEq.app_sound (hf φ) (hab φ)) h2
  | [], _ :: _, _, _, _, _, _, h => by simp [convArgs] at h
  | _ :: _, [], _, _, _, _, _, h => by simp [convArgs] at h

/-- **The arguments of two spines against the head's type**, left to right: the type reduces
to a `∀`, the pair is compared at its domain, the walk continues at the codomain under the
FIRST spine's argument.  A type that is no `∀`: the remaining pairs untyped. -/
def spineT (cv : Cv) (wh : Val → Option Val) : Val → List Val → List Val → Option Bool
  | _, [], [] => some true
  | t, a :: as, b :: bs =>
    match wh t with
    | some (.pi ty bd inst slots) =>
      match eval ty ⟨inst, slots⟩ with
      | some dom =>
        match cv a b (some dom) with
        | some true =>
          match eval bd (trimFor bd ⟨inst, a :: slots⟩) with
          | some t' => spineT cv wh t' as bs
          | none => none
        | some false => some false
        | none => none
      | none => none
    | some _ => convArgs cv (a :: as) (b :: bs)
    | none => none
  | _, _, _ => some false

theorem spineT_sound {env : Env} (m : EnvModel V env) {cv : Cv} {wh : Val → Option Val}
    (hcv : TCvFn m d cv) (hwh : RedFn m d wh) :
    ∀ (as bs : List Val) (t : Val) (f₁ f₂ : Expr), t.GoodAt env d → Goods env d as →
      Goods env d bs → (∀ φ, SpSem m.M φ d f₁ f₂ t.rb) → spineT cv wh t as bs = some true →
      ConvAt m.M d (Expr.mkAppN f₁ (rbs as)) (Expr.mkAppN f₂ (rbs bs))
  | [], [], _, _, _, _, _, _, hs, _ => fun φ => (hs φ).conv
  | a :: as, b :: bs, t, f₁, f₂, ht, ha, hb, hs, h => by
    have haG := ha a List.mem_cons_self
    have hbG := hb b List.mem_cons_self
    have has : Goods env d as := fun x hx => ha x (List.mem_cons_of_mem _ hx)
    have hbs : Goods env d bs := fun x hx => hb x (List.mem_cons_of_mem _ hx)
    rw [spineT] at h
    split at h
    · rename_i ty bd inst slots hw
      obtain ⟨hred, hpG⟩ := hwh t _ ht hw
      have hc := Clo.of_pi hpG
      split at h
      · rename_i dom hdom
        obtain ⟨hd1, hdG⟩ := hc.dom hdom
        split at h
        · rename_i hab
          have hk := hcv.typed haG hbG hdG hab
          split at h
          · rename_i t' ht'
            obtain ⟨hc1, hcG⟩ := hc.body haG ht'
            rw [pi_rb hd1] at hred
            simp only [rbs, Expr.mkAppN]
            exact spineT_sound m hcv hwh as bs t' _ _ hcG has hbs
              (fun φ => by rw [hc1]; exact SpSem.step (hs φ) (hred φ) (hk φ)) h
          · exact nomatch h
        · exact nomatch h
        · exact nomatch h
      · exact nomatch h
    · exact convArgs_sound m hcv (a :: as) (b :: bs) f₁ f₂ ha hb (fun φ => (hs φ).conv) h
    · exact nomatch h
  | [], _ :: _, _, _, _, _, _, _, _, h => by simp [spineT] at h
  | _ :: _, [], _, _, _, _, _, _, _, h => by simp [spineT] at h

/-- **`args_conv` on two applications**: equal argument counts, heads, then the arguments
against the head's inferred type (untyped when the head has no type value). -/
def appRule (cv : Cv) (wh : Val → Option Val) (inf : Val → Option TVal) (a b : Val) :
    Option Bool :=
  match a, b with
  | .app h as, .app h' bs =>
    if as.length = bs.length then
      andThen (headOk cv h h')
        (match inf h with
          | some (.val t) => spineT cv wh t as bs
          | _ => convArgs cv as bs)
    else some false
  | _, _ => some false

theorem appRule_sound {env : Env} (m : EnvModel V env) {cv : Cv} {wh : Val → Option Val}
    {inf : Val → Option TVal} (hcv : TCvFn m d cv) (hwh : RedFn m d wh) (hinf : InfFn m d inf)
    {a b : Val} (ha : a.GoodAt env d) (hb : b.GoodAt env d)
    (h : appRule cv wh inf a b = some true) : ConvAt m.M d a.rb b.rb := by
  unfold appRule at h
  split at h
  · rename_i hd as hd' bs
    obtain ⟨hhd, has⟩ := app_good_inv ha
    obtain ⟨hhd', hbs⟩ := app_good_inv hb
    split at h
    · obtain ⟨h1, h2⟩ := andThen_true h
      have hhead := headOk_sound m hcv hhd hhd' h1
      rw [Val.rb, Val.rb]
      split at h2
      · rename_i t ht
        obtain ⟨hcl, htG⟩ := hinf hd _ hhd ht
        exact spineT_sound m hcv hwh as bs t _ _ htG has hbs
          (fun φ => SpSem.base (hcl φ) (hhead φ)) h2
      · exact convArgs_sound m hcv as bs _ _ has hbs hhead h2
    · exact nomatch h
  · exact nomatch h

/-! ## `Nat` literals against constructor forms (L5) -/

/-- A literal against `Nat.zero`, or against `Nat.succ x` (the predecessors are compared).
`none`: the rule does not apply. -/
def natRule (cv : Cv) (a b : Val) : Option (Option Bool) :=
  match a, b with
  | .lit (.natVal 0), .const c [] => if c = natZeroName then some (some true) else none
  | .const c [], .lit (.natVal 0) => if c = natZeroName then some (some true) else none
  | .lit (.natVal (k + 1)), .app (.const c []) [x] =>
    if c = natSuccName then some (cv (.lit (.natVal k)) x none) else none
  | .app (.const c []) [x], .lit (.natVal (k + 1)) =>
    if c = natSuccName then some (cv x (.lit (.natVal k)) none) else none
  | _, _ => none

theorem lit_nat_good {env : Env} {n k : Nat} (h : (Val.lit (.natVal n)).GoodAt env d) :
    (Val.lit (.natVal k)).GoodAt env d := by
  have hres := h.res
  refine ⟨⟨by simp [Val.WF], rfl, ?_⟩, by simp [Val.Below]⟩
  simp only [Val.Res] at hres ⊢
  exact hres

theorem natRule_sound {env : Env} (m : EnvModel V env) {cv : Cv} (hcv : TCvFn m d cv)
    {a b : Val} (ha : a.GoodAt env d) (hb : b.GoodAt env d)
    (h : natRule cv a b = some (some true)) : ConvAt m.M d a.rb b.rb := by
  unfold natRule at h
  split at h
  · split at h
    · rename_i hc
      subst hc
      simp only [Val.rb]
      exact fun φ => DefEq.natZero_sound
    · exact nomatch h
  · split at h
    · rename_i hc
      subst hc
      simp only [Val.rb]
      exact fun φ => DefEq.symm_sound DefEq.natZero_sound
    · exact nomatch h
  · rename_i k c x
    split at h
    · rename_i hc
      subst hc
      have hx : x.GoodAt env d := (app_good_inv hb).2 x List.mem_cons_self
      have hc := hcv.conv (lit_nat_good ha) hx (Option.some.inj h)
      simp only [Val.rb, rbs, Expr.mkAppN] at hc ⊢
      exact fun φ => DefEq.natSucc_sound (hc φ)
    · exact nomatch h
  · rename_i c x k
    split at h
    · rename_i hc
      subst hc
      have hx : x.GoodAt env d := (app_good_inv ha).2 x List.mem_cons_self
      have hc := hcv.conv hx (lit_nat_good hb) (Option.some.inj h)
      simp only [Val.rb, rbs, Expr.mkAppN] at hc ⊢
      exact fun φ => DefEq.symm_sound (DefEq.natSucc_sound (DefEq.symm_sound (hc φ)))
    · exact nomatch h
  · exact nomatch h

/-! ## δ -/

/-- **`whnf_core(unfold(v), cheap)`**: δ, `apply_all` of the body, cheap weak-head form. -/
def unfoldM (env : Env) (ap : Val → List Val → Option Val) (wc : Val → Option Val) (v : Val) :
    Option Val :=
  match deltaStep env v with
  | some (body, args) =>
    match ap body args with
    | some r => wc r
    | none => none
  | none => none

theorem unfoldM_sound {env : Env} (m : EnvModel V env) {ap : Val → List Val → Option Val}
    {wc : Val → Option Val} (hap : AppFn m d ap) (hwc : RedFn m d wc) :
    RedFn m d (unfoldM env ap wc) := by
  intro v r hv h
  unfold unfoldM at h
  split at h
  · rename_i body args hd
    obtain ⟨h1, h2, h3⟩ := deltaStep_sound m hv hd
    split at h
    · rename_i r' hr'
      obtain ⟨h4, h5⟩ := hap body args r' h2 h3 hr'
      obtain ⟨h6, h7⟩ := hwc r' r h5 h
      exact ⟨(h1.cond.trans h4).trans h6, h7⟩
    · exact nomatch h
  · exact nomatch h

/-- The rank order of lazy δ: an abbreviation (`none`) is above every height. -/
def rankGt : Option Nat → Option Nat → Bool
  | none, some _ => true
  | some x, some y => decide (y < x)
  | _, none => false

/-- **`one_sided`**: a side `s` that cannot unfold, against the unfoldable side `u`.  A string
literal against an application of `String.ofList` becomes its old constructor form (where
`ofListOn` holds); a side headed by a projection is given a full `whnf_core`.  `some none`:
nothing changed. -/
def oneSided (env : Env) (wcf : Val → Option Val) (s u : Val) : Option (Option Val) :=
  match s with
  | .lit (.strVal str) =>
    match u with
    | .app (.const c []) [_] =>
      if c = stringOfListName then
        match strOfListVal env str with
        | some r => (wcf r).map some
        | none => some none
      else some none
    | _ => some none
  | _ =>
    match s.headArgs.1 with
    | .proj .. =>
      match wcf s with
      | some s₂ => some (if s₂ = s then none else some s₂)
      | none => none
    | _ => some none

theorem oneSided_sound {env : Env} (m : EnvModel V env) {wcf : Val → Option Val}
    (hwcf : RedFn m d wcf) {s u s₂ : Val} (hs : s.GoodAt env d)
    (h : oneSided env wcf s u = some (some s₂)) : RedAt m.M d s.rb s₂.rb ∧ s₂.GoodAt env d := by
  unfold oneSided at h
  split at h
  · split at h
    · split at h
      · split at h
        · rename_i r hr
          obtain ⟨h1, h2⟩ := strOfListVal_sound m hs hr
          rw [Option.map_eq_some_iff] at h
          obtain ⟨r', hr', he⟩ := h
          obtain rfl := Option.some.inj he
          obtain ⟨h3, h4⟩ := hwcf r _ h2 hr'
          exact ⟨h1.cond.trans h3, h4⟩
        · exact nomatch h
      · exact nomatch h
    · exact nomatch h
  · split at h
    · split at h
      · rename_i s' hs'
        have h' := Option.some.inj h
        split at h'
        · exact nomatch h'
        · obtain rfl := Option.some.inj h'
          exact hwcf s _ hs hs'
      · exact nomatch h
    · exact nomatch h

/-! ## The stuck phase -/

def Val.isLam : Val → Bool
  | .lam .. => true
  | _ => false

/-- The shapes λ-η is tried against (`try_eta`). -/
def Val.etaTag : Val → Bool
  | .app .. | .const .. | .var .. | .proj .. => true
  | _ => false

/-- **S5**: exactly one side is a λ-closure. -/
def etaRule (cv : Cv) (cu : Val → Val → Option Bool) (wh : Val → Option Val)
    (ap : Val → List Val → Option Val) (a b : Val) (A : Option Val) : Option Bool :=
  if (a.isLam && b.etaTag) || (b.isLam && a.etaTag) then lamRule cv cu wh ap a b A
  else some false

/-- **The stuck phase** (neither side unfolds): heads (S1, S2); full `whnf_core` of both and
a restart if either moved (S3); same-head spines (S4); λ-η (S5); `more` (S6–S8). -/
def stuckStep (cv : Cv) (cu : Val → Val → Option Bool) (more : Cv) (wh wcf : Val → Option Val)
    (ap : Val → List Val → Option Val) (inf : Val → Option TVal) (a b : Val)
    (A : Option Val) : Option Bool :=
  orElse (headOk cv a b)
    (match wcf a, wcf b with
      | some a₂, some b₂ =>
        if a₂ = a ∧ b₂ = b then
          orElse (appRule cv wh inf a b) (orElse (etaRule cv cu wh ap a b A) (more a b A))
        else cv a₂ b₂ A
      | _, _ => none)

theorem stuckStep_sound {env : Env} (m : EnvModel V env) {cv more : Cv}
    {cu : Val → Val → Option Bool} {wh wcf : Val → Option Val}
    {ap : Val → List Val → Option Val} {inf : Val → Option TVal}
    (hcv : ∀ d, TCvFn m d cv) (hcu : UFn m d cu) (hmore : TCvFn m d more)
    (hwh : ∀ d, RedFn m d wh) (hwcf : RedFn m d wcf) (hap : ∀ d, AppFn m d ap)
    (hinf : InfFn m d inf) : TCvFn m d (stuckStep cv cu more wh wcf ap inf) := by
  intro a b A ha hb hA h
  unfold stuckStep at h
  rcases orElse_true h with h | h
  · exact (headOk_sound m (hcv d) ha hb h).tc _
  · split at h
    · rename_i a₂ b₂ ha₂ hb₂
      split at h
      · rcases orElse_true h with h | h
        · exact (appRule_sound m (hcv d) (hwh d) hinf ha hb h).tc _
        · rcases orElse_true h with h | h
          · unfold etaRule at h
            split at h
            · exact lamRule_sound m hcv hcu hwh hap ha hb hA h
            · exact nomatch h
          · exact hmore a b A ha hb hA h
      · obtain ⟨hra, haG⟩ := hwcf a _ ha ha₂
        obtain ⟨hrb, hbG⟩ := hwcf b _ hb hb₂
        exact TcAt.red hra hrb (hcv d a₂ b₂ A haG hbG hA h)
    · exact nomatch h

/-! ## Lazy δ -/

/-- **L7**: unfold the side of greater rank; at equal rank and the same regular constant, the
arguments first (a `false` there falls through to unfolding both). -/
def deltaPhase (env : Env) (cv loop : Cv) (cu : Val → Val → Option Bool) (more : Cv)
    (wh wc wcf : Val → Option Val) (ap : Val → List Val → Option Val)
    (inf : Val → Option TVal) (a b : Val) (A : Option Val) : Option Bool :=
  match unfoldable env a, unfoldable env b with
  | none, none => stuckStep cv cu more wh wcf ap inf a b A
  | some _, none =>
    match oneSided env wcf b a with
    | none => none
    | some (some b₂) => loop a b₂ A
    | some none =>
      match unfoldM env ap wc a with
      | some a₂ => loop a₂ b A
      | none => none
  | none, some _ =>
    match oneSided env wcf a b with
    | none => none
    | some (some a₂) => loop a₂ b A
    | some none =>
      match unfoldM env ap wc b with
      | some b₂ => loop a b₂ A
      | none => none
  | some (ra, reg, ca), some (rb, _, cb) =>
    if rankGt ra rb then
      match unfoldM env ap wc a with
      | some a₂ => loop a₂ b A
      | none => none
    else if rankGt rb ra then
      match unfoldM env ap wc b with
      | some b₂ => loop a b₂ A
      | none => none
    else
      orElse (if ca = cb ∧ reg = true then appRule cv wh inf a b else some false)
        (match unfoldM env ap wc a, unfoldM env ap wc b with
          | some a₂, some b₂ => loop a₂ b₂ A
          | _, _ => none)

theorem deltaPhase_sound {env : Env} (m : EnvModel V env) {cv loop more : Cv}
    {cu : Val → Val → Option Bool} {wh wc wcf : Val → Option Val}
    {ap : Val → List Val → Option Val} {inf : Val → Option TVal}
    (hcv : ∀ d, TCvFn m d cv) (hloop : TCvFn m d loop) (hcu : UFn m d cu)
    (hmore : TCvFn m d more) (hwh : ∀ d, RedFn m d wh) (hwc : RedFn m d wc)
    (hwcf : RedFn m d wcf) (hap : ∀ d, AppFn m d ap) (hinf : InfFn m d inf) :
    TCvFn m d (deltaPhase env cv loop cu more wh wc wcf ap inf) := by
  intro a b A ha hb hA h
  have hunf := unfoldM_sound m (hap d) hwc
  have left : ∀ a₂, unfoldM env ap wc a = some a₂ → loop a₂ b A = some true →
      TcAt m.M d a.rb b.rb (A.map Val.rb) := fun a₂ hu hl => by
    obtain ⟨hr, hG⟩ := hunf a a₂ ha hu
    exact TcAt.red hr (redAt_refl _ _ _) (hloop a₂ b A hG hb hA hl)
  have right : ∀ b₂, unfoldM env ap wc b = some b₂ → loop a b₂ A = some true →
      TcAt m.M d a.rb b.rb (A.map Val.rb) := fun b₂ hu hl => by
    obtain ⟨hr, hG⟩ := hunf b b₂ hb hu
    exact TcAt.red (redAt_refl _ _ _) hr (hloop a b₂ A ha hG hA hl)
  unfold deltaPhase at h
  split at h
  · exact stuckStep_sound m hcv hcu hmore hwh hwcf hap hinf a b A ha hb hA h
  · split at h
    · exact nomatch h
    · rename_i b₂ ho
      obtain ⟨hr, hG⟩ := oneSided_sound m hwcf hb ho
      exact TcAt.red (redAt_refl _ _ _) hr (hloop a b₂ A ha hG hA h)
    · split at h
      · rename_i a₂ hu
        exact left a₂ hu h
      · exact nomatch h
  · split at h
    · exact nomatch h
    · rename_i a₂ ho
      obtain ⟨hr, hG⟩ := oneSided_sound m hwcf ha ho
      exact TcAt.red hr (redAt_refl _ _ _) (hloop a₂ b A hG hb hA h)
    · split at h
      · rename_i b₂ hu
        exact right b₂ hu h
      · exact nomatch h
  · split at h
    · split at h
      · rename_i a₂ hu
        exact left a₂ hu h
      · exact nomatch h
    · split at h
      · split at h
        · rename_i b₂ hu
          exact right b₂ hu h
        · exact nomatch h
      · rcases orElse_true h with h | h
        · split at h
          · exact (appRule_sound m (hcv d) (hwh d) hinf ha hb h).tc _
          · exact nomatch h
        · split at h
          · rename_i a₂ b₂ hua hub
            obtain ⟨hra, haG⟩ := hunf a a₂ ha hua
            obtain ⟨hrb, hbG⟩ := hunf b b₂ hb hub
            exact TcAt.red hra hrb (hloop a₂ b₂ A haG hbG hA h)
          · exact nomatch h

/-- **L6**: `Nat` acceleration of a CLOSED side, whatever the other side is (`NM_NATOPEN`'s
"a closed side is computed alone").  The budgeted probe of an open side against a numeral is
not here: "budget out" needs the probe counter as state (PROOF-ARCH §9, unit 6). -/
def natStep (env : Env) (wh : Val → Option Val) (v : Val) : Option (Option Val) :=
  if v.vd = 0 then reduceNat env wh v else some none

/-- **One round of `lazy_delta`** on two values in cheap weak-head form: identity, sorts, `∀`,
λ, distinct literals, `Nat` offsets, `Nat` acceleration, δ by rank, the stuck phase. -/
def lazyStep (env : Env) (cv loop : Cv) (cu : Val → Val → Option Bool) (more : Cv)
    (wh wc wcf : Val → Option Val) (ap : Val → List Val → Option Val)
    (inf : Val → Option TVal) (a b : Val) (A : Option Val) : Option Bool :=
  if a = b then some true
  else
    match a, b with
    | .sort u, .sort v => some (Level.isEquiv u v)
    | .pi .., .pi .. => convPi cv a b
    | .lam .., .lam .. => lamRule cv cu wh ap a b A
    | .lit _, .lit _ => some false
    | _, _ =>
      match natRule cv a b with
      | some r => r
      | none =>
        match natStep env wh a with
        | none => none
        | some (some a₂) =>
          match wc a₂ with
          | some a₃ => loop a₃ b A
          | none => none
        | some none =>
          match natStep env wh b with
          | none => none
          | some (some b₂) =>
            match wc b₂ with
            | some b₃ => loop a b₃ A
            | none => none
          | some none => deltaPhase env cv loop cu more wh wc wcf ap inf a b A

theorem lazyStep_sound {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    {cv loop more : Cv} {cu : Val → Val → Option Bool} {wh wc wcf : Val → Option Val}
    {ap : Val → List Val → Option Val} {inf : Val → Option TVal}
    (hcv : ∀ d, TCvFn m d cv) (hloop : TCvFn m d loop) (hcu : UFn m d cu)
    (hmore : TCvFn m d more) (hwh : ∀ d, RedFn m d wh) (hwc : RedFn m d wc)
    (hwcf : RedFn m d wcf) (hap : ∀ d, AppFn m d ap) (hinf : InfFn m d inf) :
    TCvFn m d (lazyStep env cv loop cu more wh wc wcf ap inf) := by
  intro a b A ha hb hA h
  have tail : ∀ {a b : Val}, a.GoodAt env d → b.GoodAt env d →
      (match natRule cv a b with
        | some r => r
        | none =>
          match natStep env wh a with
          | none => none
          | some (some a₂) =>
            match wc a₂ with
            | some a₃ => loop a₃ b A
            | none => none
          | some none =>
            match natStep env wh b with
            | none => none
            | some (some b₂) =>
              match wc b₂ with
              | some b₃ => loop a b₃ A
              | none => none
            | some none => deltaPhase env cv loop cu more wh wc wcf ap inf a b A) = some true →
      TcAt m.M d a.rb b.rb (A.map Val.rb) := by
    intro a b ha hb h
    split at h
    · rename_i r hr
      subst h
      exact (natRule_sound m (hcv d) ha hb hr).tc _
    · split at h
      · exact nomatch h
      · rename_i a₂ hn
        unfold natStep at hn
        split at hn
        · obtain ⟨hr1, hG1⟩ := reduceNat_sound m hin ha (hwh d) hn
          split at h
          · rename_i a₃ hw
            obtain ⟨hr2, hG2⟩ := hwc a₂ a₃ hG1 hw
            exact TcAt.red (hr1.trans hr2) (redAt_refl _ _ _) (hloop a₃ b A hG2 hb hA h)
          · exact nomatch h
        · exact nomatch hn
      · split at h
        · exact nomatch h
        · rename_i b₂ hn
          unfold natStep at hn
          split at hn
          · obtain ⟨hr1, hG1⟩ := reduceNat_sound m hin hb (hwh d) hn
            split at h
            · rename_i b₃ hw
              obtain ⟨hr2, hG2⟩ := hwc b₂ b₃ hG1 hw
              exact TcAt.red (redAt_refl _ _ _) (hr1.trans hr2) (hloop a b₃ A ha hG2 hA h)
            · exact nomatch h
          · exact nomatch hn
        · exact deltaPhase_sound m hcv hloop hcu hmore hwh hwc hwcf hap hinf a b A ha hb hA h
  unfold lazyStep at h
  split at h
  · rename_i he
    subst he
    exact ConvAt.tc (fun φ => DefEq.refl_sound) _
  · split at h
    · rename_i u v _
      have hl : Level.isEquiv u v = true := Option.some.inj h
      simp only [Val.rb]
      exact ConvAt.tc (fun φ => DefEq.sort_sound hl) _
    · exact (convPi_sound m hcv ha hb h).tc _
    · exact lamRule_sound m hcv hcu hwh hap ha hb hA h
    · exact nomatch h
    · exact tail ha hb h

end NM

#print axioms NM.lazyStep_sound
#print axioms NM.convUStep_sound
