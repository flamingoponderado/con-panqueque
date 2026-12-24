import ConPanqueque.NM.Rescue

/-!
# NM/Whnf: weak-head reduction of the memo-free machine, complete rule set

`applyAll`, `whnfCore` (cheap and not) and `whnf` of PROTOTYPE-SPEC Part C §3.3–3.8, indexed by
fuel, WITHOUT the memo tables (`wcc`, `w`, `red`, `unf`) and without the probe budget, over an
`Oracle` (`NM/Oracle.lean`) for the inference and conversion that ι's certificates and the
rescues of a major call.

* `coreStep` — one step of `whnf_core`: ζ, forcing a thunk over an application (β),
  projection of a constructor application or a literal, ι (`iotaFire` on the major
  prepared by `prepareMajor`), a projection-headed spine whose head moves, and the RAW SPINE
  rule of PROOF-ARCH §8.1 variant A: an application value whose head is a λ-closure or a thunk
  is `apply_all` of its head to its arguments.
* `whnfCore n cheap` — iterate `coreStep`; when stuck and not `cheap`, unblock a projection
  head by the full `whnf` of its subject.
* `whnf` — `whnfCore`, then `reduceLit` (`Nat` and byte array acceleration), then δ (`deltaStep` and `apply_all`), repeated.

`whnf_sound`: at every depth `d`, for every oracle sound at `d` and every fuel, a successful
run on a value in scope at `d` is a `RedAt … d` between readbacks and keeps `Val.GoodAt`
(PROOF-ARCH §11; closed values are in scope at every depth, which gives `RedRow`).
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V] {d : Nat}

/-- The claim of a reduction function: a row between readbacks, side conditions kept. -/
def RedFn {env : Env} (m : EnvModel V env) (d : Nat) (f : Val → Option Val) : Prop :=
  ∀ x y, x.GoodAt env d → f x = some y → RedAt m.M d x.rb y.rb ∧ y.GoodAt env d

/-- The claim of an application function. -/
def AppFn {env : Env} (m : EnvModel V env) (d : Nat) (ap : Val → List Val → Option Val) : Prop :=
  ∀ f args r, f.GoodAt env d → Goods env d args → ap f args = some r →
    RedAt m.M d (Expr.mkAppN f.rb (rbs args)) r.rb ∧ r.GoodAt env d

/-! ## δ: the lookup functions -/

/-- The rank of a reducibility hint (`CInfo.rank`): opaque `0`, regular of height `h` is
`h + 1`, abbreviation `none` (the prototype's `u64::MAX`). -/
def hintRank : ReducibilityHint → Option Nat
  | .opaque => some 0
  | .regular h => some (h + 1)
  | .abbrev => none

/-- `unfoldable`: the head is a stored definition at the right number of levels; its rank,
whether it is a regular definition, and its name. -/
def unfoldable (env : Env) (v : Val) : Option (Option Nat × Bool × Name) :=
  match v.headArgs.1 with
  | .const c us =>
    match env.find? c with
    | some (.defnInfo cv _ hint) =>
      if us.length = cv.levelParams.length then
        some (hintRank hint, (match hint with | .regular _ => true | _ => false), c)
      else none
    | _ => none
  | _ => none

/-- **One δ step, before `reapply`**: the unfolded body and the arguments it is applied to. -/
def deltaStep (env : Env) (v : Val) : Option (Val × List Val) :=
  match v.headArgs with
  | (.const c us, args) => (deltaBody env c us).map (·, args)
  | _ => none

/-- A value unfolds exactly when it is `unfoldable`. -/
theorem deltaStep_isSome_of_unfoldable {env : Env} {v : Val} {x : Option Nat × Bool × Name}
    (h : unfoldable env v = some x) : ∃ c us args, v.headArgs = (.const c us, args) ∧
      ∃ cv value hint, env.find? c = some (.defnInfo cv value hint) ∧
        us.length = cv.levelParams.length := by
  unfold unfoldable at h
  split at h
  · rename_i c us hh
    split at h
    · rename_i cv value hint hf
      split at h
      · rename_i hl
        exact ⟨c, us, v.headArgs.2, Prod.ext hh rfl, cv, value, hint, hf, hl⟩
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h

/-- **δ is sound, unconditionally** (`MachineSound.unfold`'s row, for the step before
`reapply`; the machine's `unfold` continues with `apply_all`, whose β is conditional). -/
theorem deltaStep_sound {env : Env} (m : EnvModel V env) {v body : Val} {args : List Val}
    (hv : v.GoodAt env d) (h : deltaStep env v = some (body, args)) :
    RedAtU m.M d v.rb (Expr.mkAppN body.rb (rbs args)) ∧ body.GoodAt env d ∧ Goods env d args := by
  unfold deltaStep at h
  split at h
  · rename_i c us as hha
    rw [Option.map_eq_some_iff] at h
    obtain ⟨b, hb, heq⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨h1, h2, h3⟩ := deltaBody_sound m hb (rbs as)
    rw [Val.rb_of_headArgs hha]
    exact ⟨h1.at d, ⟨⟨h2, h3, deltaBody_res m.wf hb⟩, deltaBody_below m.wf d hb⟩,
      (Val.headArgs_good hv hha).2⟩
  · exact nomatch h

/-! ## Projection -/

/-- `reduce_proj_core`: a constructor application, else a literal. -/
def projRed (env : Env) (s : Name) (i : Nat) (c : Val) : Option Val :=
  match projStep env s i c with
  | some r => some r
  | none => projLit env s i c

theorem projRed_sound {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ) {s : Name}
    {i : Nat} {c r : Val} (hc : c.GoodAt env d) (h : projRed env s i c = some r) :
    RedAt m.M d (Val.proj s i c).rb r.rb ∧ r.GoodAt env d := by
  unfold projRed at h
  split at h
  · rename_i r' hr
    obtain rfl := Option.some.inj h
    obtain ⟨h1, h2, h3⟩ := projStep_sound m hc.wf hr
    exact ⟨h1.at d, ⟨h2, h3, projStep_res hc.res hr⟩, projStep_below hc.below hr⟩
  · exact projLit_sound m hin h

theorem proj_good_inv {env : Env} {s : Name} {i : Nat} {subj : Val}
    (h : (Val.proj s i subj).GoodAt env d) : subj.GoodAt env d := by
  have hwf := h.wf
  have hres := h.res
  have hbl := h.below
  rw [Val.WF] at hwf
  rw [Val.Res] at hres
  rw [Val.Below] at hbl
  exact ⟨⟨hwf.1, hwf.2, hres.2⟩, hbl⟩

/-! ## The major's preparation -/

/-- The recursor has the K flag. -/
def recIsK (env : Env) (c : Name) : Bool :=
  match env.find? c with
  | some (.recInfo _ _ _ isK _) => isK
  | _ => false

/-- The value is `Nat.succ x` (`is_nat_succ_app`, `12_red.pk:450-456`: one argument, the
constant at the empty level list). -/
def Val.isNatSucc : Val → Bool
  | .app (.const c []) [_] => c = natSuccName
  | _ => false

/-- **`prepare_major`.** -/
def prepareMajor (O : Oracle) (env : Env) (wc wh : Val → Option Val) (c : Name) (major : Val) :
    Option Val :=
  match majorToCtor O env wc wh c major with
  | none => none
  | some me =>
    if recIsK env c then some me
    else if me.isCtorApp env && !me.isNatSucc then some me
    else
      match O.majorIsProof c me with
      | none => none
      | some true => some me
      | some false =>
        match wh me with
        | none => none
        | some m0 => majorToCtor O env wc wh c (litToCtor m0)

theorem prepareMajor_sound {O : Oracle} {env : Env} (m : EnvModel V env) (hO : O.Sound m d)
    {wc wh : Val → Option Val} (hwc : RedFn m d wc) (hwh : RedFn m d wh) (c : Name) :
    RedFn m d (prepareMajor O env wc wh c) := by
  intro v r hv h
  unfold prepareMajor at h
  split at h
  · exact nomatch h
  rename_i me hme
  obtain ⟨h1, h2⟩ := majorToCtor_sound m hO hv hwc hwh hme
  split at h
  · obtain rfl := Option.some.inj h; exact ⟨h1, h2⟩
  split at h
  · obtain rfl := Option.some.inj h; exact ⟨h1, h2⟩
  split at h
  · exact nomatch h
  · obtain rfl := Option.some.inj h; exact ⟨h1, h2⟩
  split at h
  · exact nomatch h
  rename_i m0 hm0
  obtain ⟨h3, h4⟩ := hwh me m0 h2 hm0
  obtain ⟨h5, h6⟩ := litToCtor_sound m.M h4
  obtain ⟨h7, h8⟩ := majorToCtor_sound m hO h6 hwc hwh h
  exact ⟨((h1.trans h3).trans h5).trans h7, h8⟩

/-! ## One step of `whnf_core` -/

/-- The step of an application value, by its head: a raw spine (head a λ-closure or a thunk)
is applied; a recursor fires ι; a projection head that moves is re-applied. -/
def appStep (O : Oracle) (env : Env) (ap : Val → List Val → Option Val) (wc wh : Val → Option Val)
    (h : Val) (args : List Val) : Option (Option Val) :=
  match h with
  | .lam ty b inst slots => (ap (.lam ty b inst slots) args).map some
  | .thunk e inst slots => (ap (.thunk e inst slots) args).map some
  | .const c us =>
    match iotaFire O env (prepareMajor O env wc wh c) c us args with
    | none => none
    | some none => some none
    | some (some (r, rest)) => (ap r rest).map some
  | .proj s i subj =>
    match wc (.proj s i subj) with
    | none => none
    | some hp => if hp = .proj s i subj then some none else (ap hp args).map some
  | _ => some none

/-- **`core_step`**: `none` is an error, `some none` is "stuck". -/
def coreStep (O : Oracle) (env : Env) (ap : Val → List Val → Option Val) (wc wh : Val → Option Val)
    (v : Val) : Option (Option Val) :=
  match v with
  | .thunk (.letE _ x b) inst slots => (zetaStep x b ⟨inst, slots⟩).map some
  | .thunk e inst slots =>
    match evalHeadArgs e ⟨inst, slots⟩ with
    | some (h, args) => (ap h args).map some
    | none => none
  | .proj s i subj =>
    match wc subj with
    | none => none
    | some c => some (projRed env s i c)
  | .app h args => appStep O env ap wc wh h args
  | _ => some none

theorem app_good_inv {env : Env} {h : Val} {args : List Val} (hv : (Val.app h args).GoodAt env d) :
    h.GoodAt env d ∧ Goods env d args := Val.headArgs_good (v := .app h args) hv rfl

theorem appStep_sound {O : Oracle} {env : Env} (m : EnvModel V env) (hO : O.Sound m d)
    {ap : Val → List Val → Option Val} {wc wh : Val → Option Val} (hap : AppFn m d ap)
    (hwc : RedFn m d wc) (hwh : RedFn m d wh) {h : Val} {args : List Val} {nx : Val}
    (hh : h.GoodAt env d) (hargs : Goods env d args)
    (hs : appStep O env ap wc wh h args = some (some nx)) :
    RedAt m.M d (Expr.mkAppN h.rb (rbs args)) nx.rb ∧ nx.GoodAt env d := by
  have viaAp : ∀ (f : Val) (as : List Val), f.GoodAt env d → Goods env d as →
      (ap f as).map some = some (some nx) →
      RedAt m.M d (Expr.mkAppN f.rb (rbs as)) nx.rb ∧ nx.GoodAt env d := by
    intro f as hf has hm
    rw [Option.map_eq_some_iff] at hm
    obtain ⟨r, hr, heq⟩ := hm
    obtain rfl := Option.some.inj heq
    exact hap f as r hf has hr
  unfold appStep at hs
  split at hs
  · exact viaAp _ _ hh hargs hs
  · exact viaAp _ _ hh hargs hs
  · rename_i c us
    split at hs
    · exact nomatch hs
    · exact nomatch hs
    · rename_i r rest hio
      obtain ⟨h1, h2, h3⟩ := iotaFire_sound m hO hargs (prepareMajor_sound m hO hwc hwh c) hio
      obtain ⟨h4, h5⟩ := viaAp r rest h2 h3 hs
      exact ⟨h1.trans h4, h5⟩
  · rename_i s i subj
    split at hs
    · exact nomatch hs
    · rename_i hp hhp
      obtain ⟨h1, h2⟩ := hwc _ hp hh hhp
      split at hs
      · exact nomatch hs
      · obtain ⟨h4, h5⟩ := viaAp hp args h2 hargs hs
        exact ⟨(h1.spine _).trans h4, h5⟩
  · exact nomatch hs

theorem coreStep_sound {O : Oracle} {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    (hO : O.Sound m d) {ap : Val → List Val → Option Val} {wc wh : Val → Option Val}
    (hap : AppFn m d ap) (hwc : RedFn m d wc) (hwh : RedFn m d wh) {v nx : Val} (hv : v.GoodAt env d)
    (hs : coreStep O env ap wc wh v = some (some nx)) : RedAt m.M d v.rb nx.rb ∧ nx.GoodAt env d := by
  unfold coreStep at hs
  split at hs
  · -- ζ
    rename_i ty x b inst slots
    rw [Option.map_eq_some_iff] at hs
    obtain ⟨z, hz, heq⟩ := hs
    obtain rfl := Option.some.inj heq
    have hwf := hv.wf
    have hres := hv.res
    rw [Val.WF] at hwf
    rw [Val.Res] at hres
    have hbl := hv.below
    rw [Val.Below] at hbl
    obtain ⟨h1, h2, h3⟩ := zetaStep_sound m.M (ty := ty) ⟨hwf.2, hwf.1⟩ hz
    exact ⟨by rw [Val.rb]; exact h1.cond.at d,
      ⟨h2, h3, zetaStep_res (ty := ty) hres.1 hres.2 hz⟩, zetaStep_below (fr := ⟨inst, slots⟩)
        (by have := hbl.1; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at this; exact this.1.2)
        (by have := hbl.1; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at this; exact this.2)
        hbl.2 hz⟩
  · -- a thunk over an application
    rename_i e inst slots _
    have hwf := hv.wf
    have hres := hv.res
    rw [Val.WF] at hwf
    rw [Val.Res] at hres
    split at hs
    · rename_i hd args hha
      rw [Option.map_eq_some_iff] at hs
      obtain ⟨r, hr, heq⟩ := hs
      obtain rfl := Option.some.inj heq
      obtain ⟨h1, h2, h3⟩ := evalHeadArgs_rb e ⟨inst, slots⟩ hd args ⟨hwf.2, hwf.1⟩ hha
      obtain ⟨h4, h5⟩ := evalHeadArgs_res e ⟨inst, slots⟩ hd args hres.1 hres.2 hha
      have hbl := hv.below
      rw [Val.Below] at hbl
      obtain ⟨h8, h9⟩ := evalHeadArgs_below e ⟨inst, slots⟩ hd args hbl.1 hbl.2 hha
      have hargs : Goods env d args := Goods.of h3.1 h3.2 h5 h9
      obtain ⟨h6, h7⟩ := hap hd args r ⟨⟨h2.1, h2.2, h4⟩, h8⟩ hargs hr
      refine ⟨?_, h7⟩
      rw [Val.rb, show clos e inst (rbs slots) = (Frame.mk inst slots).rb e from rfl, ← h1]
      exact h6
    · exact nomatch hs
  · -- a projection
    rename_i s i subj
    split at hs
    · exact nomatch hs
    · rename_i c hc
      obtain ⟨h1, h2⟩ := hwc subj c (proj_good_inv hv) hc
      obtain ⟨h3, h4⟩ := projRed_sound m hin h2 (Option.some.inj hs)
      exact ⟨RedAt.trans (by rw [Val.rb]; exact h1.proj s i) h3, h4⟩
  · rename_i h args
    obtain ⟨hh, hargs⟩ := app_good_inv hv
    rw [Val.rb]
    exact appStep_sound m hO hap hwc hwh hh hargs hs
  · exact nomatch hs

/-! ## The machine -/

/-- A value `whnf_core` may reduce: an application, a projection or a thunk. -/
def Val.redTag : Val → Bool
  | .app .. | .proj .. | .thunk .. => true
  | _ => false

/-- A value `whnf` returns at once: neither reducible by `whnf_core` nor a constant. -/
def Val.whnfTag : Val → Bool
  | .app .. | .proj .. | .thunk .. | .const .. => false
  | _ => true

section Machine
variable (O : Oracle) (env : Env)

mutual
/-- `apply_all`: apply `f` to the arguments in order (β on as many arguments as a λ-closure
has leading binders; a thunk head is forced; anything else becomes one spine). -/
def applyAllM : Nat → Val → List Val → Option Val
  | _, f, [] => some f
  | 0, _, _ :: _ => none
  | n + 1, f, a :: rest =>
    match forceThunk (whnfCoreM n true) f with
    | some f' => applyHead (applyAllM n) f' a rest
    | none => none
/-- `whnf_core(v, cheap)`, without memo. -/
def whnfCoreM : Nat → Bool → Val → Option Val
  | 0, _, v => if v.redTag then none else some v
  | n + 1, cheap, v =>
    match coreStep O env (applyAllM n) (whnfCoreM n true) (whnfM n) v with
    | none => none
    | some (some nx) => whnfCoreM n cheap nx
    | some none =>
      if cheap then some v
      else
        match v.headArgs with
        | (.proj s i subj, args) =>
          match whnfM n subj with
          | none => none
          | some c =>
            match projRed env s i c with
            | none => some v
            | some x =>
              match applyAllM n x args with
              | none => none
              | some y => whnfCoreM n false y
        | _ => some v
/-- `whnf`, without memo: `whnf_core`, then `Nat` acceleration, then δ, repeated. -/
def whnfM : Nat → Val → Option Val
  | 0, v => if v.whnfTag then some v else none
  | n + 1, v =>
    if v.whnfTag then some v
    else
      match whnfCoreM n false v with
      | none => none
      | some e1 =>
        if e1 ≠ v then whnfM n e1
        else
          match reduceLit env (whnfM n) v with
          | none => none
          | some (some e2) => whnfM n e2
          | some none =>
            match deltaStep env v with
            | none => some v
            | some (body, args) =>
              match applyAllM n body args with
              | none => none
              | some e2 => whnfM n e2
end

end Machine

/-- **The fuel induction of the whole machine.** -/
theorem machine_sound {O : Oracle} {env : Env} (m : EnvModel V env) (d : Nat)
    (hin : ∀ φ, RulesInputs m φ) (hO : O.Sound m d) : ∀ n : Nat,
    AppFn m d (applyAllM O env n) ∧ (∀ cheap, RedFn m d (whnfCoreM O env n cheap)) ∧
      RedFn m d (whnfM O env n) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun f args r hf _ h => ?_, fun cheap v r hv h => ?_, fun v r hv h => ?_⟩
    · cases args with
      | nil => rw [applyAllM] at h; obtain rfl := Option.some.inj h; exact ⟨redAt_refl _ _ _, hf⟩
      | cons _ _ => rw [applyAllM] at h; exact nomatch h
    · rw [whnfCoreM] at h
      split at h
      · exact nomatch h
      · obtain rfl := Option.some.inj h; exact ⟨redAt_refl _ _ _, hv⟩
    · rw [whnfM] at h
      split at h
      · obtain rfl := Option.some.inj h; exact ⟨redAt_refl _ _ _, hv⟩
      · exact nomatch h
  | succ n ih =>
    obtain ⟨ihA, ihW, ihH⟩ := ih
    refine ⟨fun f args r hf hargs h => ?_, fun cheap v r hv h => ?_, fun v r hv h => ?_⟩
    · -- apply_all
      cases args with
      | nil => rw [applyAllM] at h; obtain rfl := Option.some.inj h; exact ⟨redAt_refl _ _ _, hf⟩
      | cons a rest =>
        rw [applyAllM] at h
        have ha := hargs a List.mem_cons_self
        have hrest : Goods env d rest := fun x hx => hargs x (List.mem_cons_of_mem _ hx)
        split at h
        · rename_i f' hfo
          have hhead : RedAt m.M d f.rb f'.rb ∧ f'.GoodAt env d := by
            unfold forceThunk at hfo
            split at hfo
            · exact ihW true _ f' hf hfo
            · obtain rfl := Option.some.inj hfo
              exact ⟨redAt_refl _ _ _, hf⟩
          obtain ⟨h1, h2⟩ := hhead
          unfold applyHead at h
          split at h
          · rename_i ty b inst slots
            split at h
            · rename_i z rest' hb
              obtain ⟨h3, h4, h5, h6, h7⟩ :=
                betaStep_sound m.M h2.wf ha.wf ha.nd hrest.wfs hrest.nd hb
              obtain ⟨h8, h9⟩ := betaStep_res h2.res ha.res hrest.ress hb
              obtain ⟨h12, h13⟩ := betaStep_below h2.below ha.below hrest.belows hb
              obtain ⟨h10, h11⟩ := ihA z rest' r ⟨⟨h4, h5, h8⟩, h12⟩ (Goods.of h6 h7 h9 h13) h
              exact ⟨((h1.spine _).trans (h3.at d)).trans h10, h11⟩
            · exact nomatch h
          · obtain rfl := Option.some.inj h
            refine ⟨?_, mkApp_good h2 hargs⟩
            rw [rb_mkApp]
            exact h1.spine _
        · exact nomatch h
    · -- whnf_core
      rw [whnfCoreM] at h
      split at h
      · exact nomatch h
      · rename_i nx hs
        obtain ⟨h1, h2⟩ := coreStep_sound m hin hO ihA (ihW true) ihH hv hs
        obtain ⟨h3, h4⟩ := ihW cheap nx r h2 h
        exact ⟨h1.trans h3, h4⟩
      · split at h
        · obtain rfl := Option.some.inj h; exact ⟨redAt_refl _ _ _, hv⟩
        split at h
        · rename_i s i subj args hha
          obtain ⟨hpG, hargs⟩ := Val.headArgs_good hv hha
          split at h
          · exact nomatch h
          rename_i c hc
          obtain ⟨h1, h2⟩ := ihH subj c (proj_good_inv hpG) hc
          split at h
          · obtain rfl := Option.some.inj h; exact ⟨redAt_refl _ _ _, hv⟩
          rename_i x hx
          obtain ⟨h3, h4⟩ := projRed_sound m hin h2 hx
          split at h
          · exact nomatch h
          rename_i y hy
          obtain ⟨h5, h6⟩ := ihA x args y h4 hargs hy
          obtain ⟨h7, h8⟩ := ihW false y r h6 h
          refine ⟨?_, h8⟩
          rw [Val.rb_of_headArgs hha]
          exact (((RedAt.trans (by rw [Val.rb]; exact h1.proj s i) h3).spine _).trans h5).trans h7
        · obtain rfl := Option.some.inj h; exact ⟨redAt_refl _ _ _, hv⟩
    · -- whnf
      rw [whnfM] at h
      split at h
      · obtain rfl := Option.some.inj h; exact ⟨redAt_refl _ _ _, hv⟩
      split at h
      · exact nomatch h
      rename_i e1 he1
      obtain ⟨h1, h2⟩ := ihW false v e1 hv he1
      split at h
      · obtain ⟨h3, h4⟩ := ihH e1 r h2 h
        exact ⟨h1.trans h3, h4⟩
      split at h
      · exact nomatch h
      · rename_i e2 hn
        obtain ⟨h3, h4⟩ := reduceLit_sound m hin hv ihH hn
        obtain ⟨h5, h6⟩ := ihH e2 r h4 h
        exact ⟨h3.trans h5, h6⟩
      · split at h
        · obtain rfl := Option.some.inj h; exact ⟨redAt_refl _ _ _, hv⟩
        rename_i body args hd
        obtain ⟨h3, h4, h5⟩ := deltaStep_sound m hv hd
        split at h
        · exact nomatch h
        rename_i e2 he2
        obtain ⟨h6, h7⟩ := ihA body args e2 h4 h5 he2
        obtain ⟨h8, h9⟩ := ihH e2 r h7 h
        exact ⟨(h3.cond.trans h6).trans h8, h9⟩

/-- **Weak-head reduction to core normal form is sound** (`MachineSound.whnf`'s row), at
every fuel, relative to the oracle. -/
theorem whnfCore_sound' {O : Oracle} {env : Env} (m : EnvModel V env)
    (hin : ∀ φ, RulesInputs m φ) (hO : O.Sound m d) {n : Nat} {cheap : Bool} {v r : Val}
    (hv : v.GoodAt env d) (h : whnfCoreM O env n cheap v = some r) :
    RedAt m.M d v.rb r.rb ∧ r.GoodAt env d :=
  (machine_sound m d hin hO n).2.1 cheap v r hv h

/-- **Weak-head reduction is sound**, at every fuel, relative to the oracle. -/
theorem whnf_sound {O : Oracle} {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    (hO : O.Sound m d) {n : Nat} {v r : Val} (hv : v.GoodAt env d) (h : whnfM O env n v = some r) :
    RedAt m.M d v.rb r.rb ∧ r.GoodAt env d :=
  (machine_sound m d hin hO n).2.2 v r hv h

/-- **`apply_all` is sound.** -/
theorem applyAll_sound {O : Oracle} {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    (hO : O.Sound m d) {n : Nat} {f : Val} {args : List Val} {r : Val} (hf : f.GoodAt env d)
    (hargs : Goods env d args) (h : applyAllM O env n f args = some r) :
    RedAt m.M d (Expr.mkAppN f.rb (rbs args)) r.rb ∧ r.GoodAt env d :=
  (machine_sound m d hin hO n).1 f args r hf hargs h

end NM

#print axioms NM.whnf_sound
#print axioms NM.whnfCore_sound'
#print axioms NM.applyAll_sound
