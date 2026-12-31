import ConPanqueque.NM.S.WhnfSteps
import ConPanqueque.NM.S.State
import ConPanqueque.NM.S.Mach

/-!
# NM/S/Whnf: weak-head reduction of the stateful machine, with its memos

`applyAllS`, `whnfCoreS`, `whnfS` over the tables of `NM/S/State.lean`:

* `wcc` — the cheap `whnf_core` of a reducible value (an application, projection or thunk) is
  read from the table or computed and written; the non-cheap form continues from it by
  unblocking a projection head (`whnf_core`, PROTOTYPE-SPEC C §3.4);
* `w` — `whnf` of a value that is not in weak-head form by its tag;
* `red` — `unfold(v)`: δ of a constant-headed spine followed by `apply_all`.

Origins (PROOF-ARCH §20.1): `putOrgs` records the origins of every evaluation the three
functions perform: β (`orgsBeta`), ζ and the force of a thunk over an application (`orgsCore`,
at a `wcc` miss), δ (`orgsDelta`, at a `red` miss).

An entry is written only when the computation completed (an error or "out of budget" leaves
none).  `memo_spec` is the one place where a table is read and written: reading instantiates
the row at the reader's depth, writing needs the claim at every depth at which the key is in
scope, which the fuel induction supplies because it is stated for all depths.

`machineS_sound`: sound at every fuel and every depth, relative to a stateful oracle sound at
every depth, for every flush policy.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V]

/-- **Read the table, or compute and write.** -/
def memo {σ α : Type} (get : M σ (Option α)) (put : α → M σ Unit) (c : M σ α) : M σ α :=
  get >>= fun o =>
    match o with
    | some r => pure r
    | none => c >>= fun r => put r >>= fun _ => pure r

/-- **The memo rule.**  `Row` is the table's row for this key; a row gives the claim `Q d` at
every admissible depth (`Pd`), and the claim at every admissible depth gives the row. -/
theorem memo_spec {σ α : Type} {I : σ → Prop} {get : M σ (Option α)} {put : α → M σ Unit}
    {c : M σ α} {Row : α → Prop} {Pd : Nat → Prop} {Q : Nat → α → Prop}
    (hget : Triple I get fun o => ∀ r, o = some r → Row r)
    (hput : ∀ r, Row r → Triple I (put r) fun _ => True)
    (hrow : ∀ r, Row r → ∀ d, Pd d → Q d r)
    (hmk : ∀ r, (∀ d, Pd d → Q d r) → Row r)
    (hc : ∀ d, Pd d → Triple I c (Q d)) {d : Nat} (hd : Pd d) :
    Triple I (memo get put c) (Q d) := by
  unfold memo
  refine Triple.bind hget fun o ho => ?_
  split
  · rename_i r
    exact Triple.pure (hrow r (ho r rfl) d hd)
  · refine Triple.bind (Triple.all (hc d hd) hc) fun r hr => ?_
    exact Triple.bind (hput r (hmk r hr.2)) fun _ _ => Triple.pure hr.1

/-- **`memo` with a short cut**: at a miss `mc` is asked first; its answer is stored unless an entry
was made meanwhile. -/
def memoM {σ α : Type} (get : M σ (Option α)) (put : α → M σ Unit) (mc : M σ (Option α)) (c : M σ α) : M σ α :=
  get >>= fun o =>
    match o with
    | some r => pure r
    | none => mc >>= fun o =>
      match o with
      | some r => memo get put (pure r)
      | none => c >>= fun r => put r >>= fun _ => pure r

theorem memoM_spec {σ α : Type} {I : σ → Prop} {get : M σ (Option α)} {put : α → M σ Unit}
    {mc : M σ (Option α)} {c : M σ α} {Row : α → Prop} {Pd : Nat → Prop} {Q : Nat → α → Prop}
    (hget : Triple I get fun o => ∀ r, o = some r → Row r)
    (hput : ∀ r, Row r → Triple I (put r) fun _ => True)
    (hrow : ∀ r, Row r → ∀ d, Pd d → Q d r)
    (hmk : ∀ r, (∀ d, Pd d → Q d r) → Row r)
    (hm : ∀ d, Pd d → Triple I mc fun o => ∀ r, o = some r → Q d r)
    (hc : ∀ d, Pd d → Triple I c (Q d)) {d : Nat} (hd : Pd d) :
    Triple I (memoM get put mc c) (Q d) := by
  unfold memoM
  refine Triple.bind hget fun o ho => ?_
  split
  · rename_i r
    exact Triple.pure (hrow r (ho r rfl) d hd)
  · refine Triple.bind (Triple.all (hm d hd) hm) fun o' ho' => ?_
    split
    · rename_i r
      have hr : Row r := hmk r fun d' hd' => ho'.2 d' hd' r rfl
      exact memo_spec hget hput hrow hmk (fun d' hd' => Triple.pure (hrow r hr d' hd')) hd
    · refine Triple.bind (Triple.all (hc d hd) hc) fun r hr => ?_
      exact Triple.bind (hput r (hmk r hr.2)) fun _ _ => Triple.pure hr.1

/-- **`memo` with a second look**: an entry that `c` has stored for the same key stays. -/
def memoF {σ α : Type} (get : M σ (Option α)) (put : α → M σ Unit) (c : M σ α) : M σ α :=
  memo get put (c >>= fun r => get >>= fun o => pure (o.getD r))

theorem memoF_spec {σ α : Type} {I : σ → Prop} {get : M σ (Option α)} {put : α → M σ Unit}
    {c : M σ α} {Row : α → Prop} {Pd : Nat → Prop} {Q : Nat → α → Prop}
    (hget : Triple I get fun o => ∀ r, o = some r → Row r)
    (hput : ∀ r, Row r → Triple I (put r) fun _ => True)
    (hrow : ∀ r, Row r → ∀ d, Pd d → Q d r)
    (hmk : ∀ r, (∀ d, Pd d → Q d r) → Row r)
    (hc : ∀ d, Pd d → Triple I c (Q d)) {d : Nat} (hd : Pd d) :
    Triple I (memoF get put c) (Q d) :=
  memo_spec hget hput hrow hmk (fun d hd => Triple.bind (hc d hd) fun r hr => Triple.bind hget fun o ho => by
    cases o with
    | none => exact Triple.pure hr
    | some x => exact Triple.pure (hrow x (ho x rfl) d hd)) hd

/-- The row of a reduction table is the reduction claim at every depth. -/
theorem redRow_iff {env : Env} {M : Name → List Nat → V} {v r : Val} {d₀ : Nat}
    (hv : v.GoodAt env d₀) :
    RedRowS env M v r ↔ ∀ d, v.GoodAt env d → RedAt M d v.rb r.rb ∧ r.GoodAt env d :=
  ⟨fun h d hd => h.2 d hd.below, fun h => ⟨hv.toGood, fun d hb => h d ⟨hv.toGood, hb⟩⟩⟩

/-- **The origin hook of the machine** (`rc`; PROOF-ARCH §20.1, §21.1): the origins of the
evaluation of a node under a frame are appended to the origin table. -/
def rcS (P : Policy) : Expr → Frame → M St Unit := fun e fr => putOrgs P (orgsOf e fr)

/-- The hook at `evalHeadArgs` (`force_app`). -/
def rhS (P : Policy) : Expr → Frame → M St Unit := fun e fr => putOrgs P (orgsHA e fr)

theorem rcS_fn {P : Policy} {env : Env} {M : Name → List Nat → V} :
    RecFnS env (St.Inv env M) (rcS P) := fun _ _ _ h => putOrgs_spec (orgsOf_good h)

theorem rhS_fn {P : Policy} {env : Env} {M : Name → List Nat → V} :
    RecFnS env (St.Inv env M) (rhS P) := fun _ _ _ h => putOrgs_spec (orgsHA_good _ _ h)

/-- A thunk head is forced. -/
def forceThunkS {σ : Type} (force : Val → M σ Val) (f : Val) : M σ Val :=
  match f with
  | .thunk e i s => force (.thunk e i s)
  | f => pure f

/-- One round of `apply_all` on a forced head. -/
def applyHeadS {σ : Type} (cont : Val → List Val → M σ Val) (f a : Val) (rest : List Val) :
    M σ Val :=
  match f with
  | .lam _ b inst slots =>
    match betaStep b inst slots a rest with
    | some (v, rest') => cont v rest'
    | none => M.fail
  | f => pure (mkApp f (a :: rest))

section Machine
variable (P : Policy) (O : OracleS St) (env : Env)

mutual
/-- `apply_all`. -/
def applyAllS : Nat → Val → List Val → M St Val
  | _, f, [] => pure f
  | 0, _, _ :: _ => M.fail
  | n + 1, f, a :: rest =>
    forceThunkS (whnfCoreS n true) f >>= fun f' =>
      putOrgs P (orgsBeta f' a rest) >>= fun _ => applyHeadS (applyAllS n) f' a rest
/-- `whnf_core(v, cheap)`, with the memo `wcc`. -/
def whnfCoreS : Nat → Bool → Val → M St Val
  | 0, _, v => if v.redTag then M.fail else pure v
  | n + 1, cheap, v =>
    if v.redTag = false then pure v
    else
      memo (getWcc v) (putWcc P v)
        (putOrgs P (orgsCore v) >>= fun _ =>
          coreStepS O env (rcS P) (applyAllS n) (whnfCoreS n true) (whnfS n) v >>= fun o =>
          match o with
          | some nx => whnfCoreS n true nx
          | none => pure v) >>= fun cur =>
      if cheap then pure cur
      else
        match cur.headArgs with
        | (.proj s i subj, args) =>
          whnfS n subj >>= fun c =>
            match projRed env s i c with
            | none => pure cur
            | some x => applyAllS n x args >>= fun y => whnfCoreS n false y
        | _ => pure cur
/-- `whnf`, with the memos `w` and `red`. -/
def whnfS : Nat → Val → M St Val
  | 0, v => if v.whnfTag then pure v else M.fail
  | n + 1, v =>
    if v.whnfTag then pure v
    else
      memoM (getW v) (putW P v) (machS P env (whnfS n) v)
        (whnfCoreS n false v >>= fun e1 =>
          if e1 ≠ v then whnfS n e1
          else
            reduceLitS env (whnfS n) v >>= fun o =>
              match o with
              | some e2 => whnfS n e2
              | none =>
                match deltaStep env v with
                | none => pure v
                | some (body, args) =>
                  memo (getRed v) (putRed P v)
                    (putOrgs P (orgsDelta env v) >>= fun _ =>
                      applyAllS n body args) >>= fun e2 => whnfS n e2)
end

end Machine

variable {P : Policy} {O : OracleS St} {env : Env}

/-- **The fuel induction of the stateful weak-head machine.** -/
theorem machineS_sound (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    (hO : ∀ d, O.Sound m d (St.Inv env m.M)) : ∀ n d : Nat,
    AppFnS m d (St.Inv env m.M) (applyAllS P O env n) ∧
      (∀ cheap, RedFnS m d (St.Inv env m.M) (whnfCoreS P O env n cheap)) ∧
      RedFnS m d (St.Inv env m.M) (whnfS P O env n) := by
  intro n
  induction n with
  | zero =>
    intro d
    refine ⟨fun f args hf _ => ?_, fun cheap v hv => ?_, fun v hv => ?_⟩
    · cases args with
      | nil => rw [applyAllS]; exact Triple.pure ⟨redAt_refl _ _ _, hf⟩
      | cons _ _ => rw [applyAllS]; exact Triple.fail
    · rw [whnfCoreS]
      split
      · exact Triple.fail
      · exact Triple.pure ⟨redAt_refl _ _ _, hv⟩
    · rw [whnfS]
      split
      · exact Triple.pure ⟨redAt_refl _ _ _, hv⟩
      · exact Triple.fail
  | succ n ih =>
    have ihA := fun d => (ih d).1
    have ihW := fun d => (ih d).2.1
    have ihH := fun d => (ih d).2.2
    intro d
    refine ⟨fun f args hf hargs => ?_, fun cheap v hv => ?_, fun v hv => ?_⟩
    · -- apply_all
      cases args with
      | nil => rw [applyAllS]; exact Triple.pure ⟨redAt_refl _ _ _, hf⟩
      | cons a rest =>
        rw [applyAllS]
        have ha := hargs a List.mem_cons_self
        have hrest : Goods env d rest := fun x hx => hargs x (List.mem_cons_of_mem _ hx)
        have hforce : Triple (St.Inv env m.M) (forceThunkS (whnfCoreS P O env n true) f)
            fun f' => RedAt m.M d f.rb f'.rb ∧ f'.GoodAt env d := by
          unfold forceThunkS
          split
          · exact ihW d true _ hf
          · exact Triple.pure ⟨redAt_refl _ _ _, hf⟩
        refine Triple.bind hforce fun f' ⟨h1, h2⟩ => ?_
        refine Triple.bind (putOrgs_spec (orgsBeta_good h2 ha hrest)) fun _ _ => ?_
        unfold applyHeadS
        split
        · rename_i ty b inst slots
          split
          · rename_i z rest' hb
            obtain ⟨h3, h4, h5, h6, h7⟩ :=
              betaStep_sound m.M h2.wf ha.wf ha.nd hrest.wfs hrest.nd hb
            obtain ⟨h8, h9⟩ := betaStep_res h2.res ha.res hrest.ress hb
            obtain ⟨h12, h13⟩ := betaStep_below h2.below ha.below hrest.belows hb
            refine (ihA d z rest' ⟨⟨h4, h5, h8⟩, h12⟩ (Goods.of h6 h7 h9 h13)).mono
              fun r ⟨h10, h11⟩ => ?_
            exact ⟨((h1.spine _).trans (h3.at d)).trans h10, h11⟩
          · exact Triple.fail
        · refine Triple.pure ⟨?_, mkApp_good h2 hargs⟩
          rw [rb_mkApp]
          exact h1.spine _
    · -- whnf_core
      rw [whnfCoreS]
      split
      · exact Triple.pure ⟨redAt_refl _ _ _, hv⟩
      have hcur : Triple (St.Inv env m.M)
          (memo (getWcc v) (putWcc P v)
            (putOrgs P (orgsCore v) >>= fun _ =>
              coreStepS O env (rcS P) (applyAllS P O env n) (whnfCoreS P O env n true)
              (whnfS P O env n) v >>= fun o =>
              match o with
              | some nx => whnfCoreS P O env n true nx
              | none => pure v))
          fun cur => RedAt m.M d v.rb cur.rb ∧ cur.GoodAt env d := by
        refine memo_spec (Row := RedRowS env m.M v) (Pd := fun d => v.GoodAt env d)
          (Q := fun d r => RedAt m.M d v.rb r.rb ∧ r.GoodAt env d) (getWcc_spec v)
          (fun r hr => putWcc_spec hr) (fun r hr => (redRow_iff hv).mp hr)
          (fun r hr => (redRow_iff hv).mpr hr) (fun d' hv' => ?_) hv
        refine Triple.bind (putOrgs_spec (orgsCore_good hv')) fun _ _ => ?_
        refine Triple.bind
          (coreStepS_sound m hin (hO d') rcS_fn (ihA d') (ihW d' true) (ihH d') hv')
          fun o ho => ?_
        split
        · rename_i nx
          obtain ⟨h1, h2⟩ := ho nx rfl
          exact (ihW d' true nx h2).mono fun r ⟨h3, h4⟩ => ⟨h1.trans h3, h4⟩
        · exact Triple.pure ⟨redAt_refl _ _ _, hv'⟩
      refine Triple.bind hcur fun cur ⟨hc1, hc2⟩ => ?_
      split
      · exact Triple.pure ⟨hc1, hc2⟩
      split
      · rename_i s i subj args hha
        obtain ⟨hpG, hargs⟩ := Val.headArgs_good hc2 hha
        refine Triple.bind (ihH d subj (proj_good_inv hpG)) fun c ⟨h1, h2⟩ => ?_
        split
        · exact Triple.pure ⟨hc1, hc2⟩
        rename_i x hx
        obtain ⟨h3, h4⟩ := projRed_sound m hin h2 hx
        refine Triple.bind (ihA d x args h4 hargs) fun y ⟨h5, h6⟩ => ?_
        refine (ihW d false y h6).mono fun r ⟨h7, h8⟩ => ⟨hc1.trans ?_, h8⟩
        rw [Val.rb_of_headArgs hha]
        exact (((RedAt.trans (by rw [Val.rb]; exact h1.proj s i) h3).spine _).trans h5).trans h7
      · exact Triple.pure ⟨hc1, hc2⟩
    · -- whnf
      rw [whnfS]
      split
      · exact Triple.pure ⟨redAt_refl _ _ _, hv⟩
      refine memoM_spec (Row := RedRowS env m.M v) (Pd := fun d => v.GoodAt env d)
        (Q := fun d r => RedAt m.M d v.rb r.rb ∧ r.GoodAt env d) (getW_spec v)
        (fun r hr => putW_spec hr) (fun r hr => (redRow_iff hv).mp hr)
        (fun r hr => (redRow_iff hv).mpr hr) (fun d hv => machS_sound m hin ihH hv) (fun d hv => ?_) hv
      refine Triple.bind (ihW d false v hv) fun e1 ⟨h1, h2⟩ => ?_
      split
      · exact (ihH d e1 h2).mono fun r ⟨h3, h4⟩ => ⟨h1.trans h3, h4⟩
      refine Triple.bind (reduceLitS_sound m hin hv (ihH d)) fun o ho => ?_
      split
      · rename_i e2
        obtain ⟨h3, h4⟩ := ho e2 rfl
        exact (ihH d e2 h4).mono fun r ⟨h5, h6⟩ => ⟨h3.trans h5, h6⟩
      · split
        · exact Triple.pure ⟨redAt_refl _ _ _, hv⟩
        rename_i body args hd
        have hred : Triple (St.Inv env m.M)
            (memo (getRed v) (putRed P v) (putOrgs P (orgsDelta env v) >>= fun _ => applyAllS P O env n body args))
            fun e2 => RedAt m.M d v.rb e2.rb ∧ e2.GoodAt env d := by
          refine memo_spec (Row := RedRowS env m.M v) (Pd := fun d => v.GoodAt env d)
            (Q := fun d r => RedAt m.M d v.rb r.rb ∧ r.GoodAt env d) (getRed_spec v)
            (fun r hr => putRed_spec hr) (fun r hr => (redRow_iff hv).mp hr)
            (fun r hr => (redRow_iff hv).mpr hr) (fun d' hv' => ?_) hv
          obtain ⟨h3, h4, h5⟩ := deltaStep_sound m hv' hd
          refine Triple.bind (putOrgs_spec (d := d') (orgsDelta_good m.wf v)) fun _ _ => ?_
          exact (ihA d' body args h4 h5).mono fun e2 ⟨h6, h7⟩ => ⟨h3.cond.trans h6, h7⟩
        refine Triple.bind hred fun e2 ⟨h6, h7⟩ => ?_
        exact (ihH d e2 h7).mono fun r ⟨h8, h9⟩ => ⟨h6.trans h8, h9⟩

/-- **`m_step(v)`** (`12_red_m.pk`), as conversion calls it at an unfoldable side: the memo `red`, else what the head machine
makes of `v` in one step (the policy says what; the machine's rules must derive it), reduced by `whnf_core`.  Where the policy says
nothing, `v` is unfolded once and reduced.  It fails where the head is not an unfoldable definition. -/
def stepMS (P : Policy) (O : OracleS St) (env : Env) (n : Nat) (v : Val) : M St Val :=
  match deltaStep env v with
  | none => M.fail
  | some (body, args) =>
    memo (getRed v) (putRed P v)
      (machS P env (whnfS P O env n) v >>= fun o =>
        match o with
        | none => (putOrgs P (orgsDelta env v) >>= fun _ => applyAllS P O env n body args) >>= fun r => whnfCoreS P O env n true r
        | some r => whnfCoreS P O env n true r)

theorem stepMS_sound (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    (hO : ∀ d, O.Sound m d (St.Inv env m.M)) (n d : Nat) :
    RedFnS m d (St.Inv env m.M) (stepMS P O env n) := by
  intro v hv
  unfold stepMS
  split
  · exact Triple.fail
  rename_i body args hd
  refine memo_spec (Row := RedRowS env m.M v) (Pd := fun d => v.GoodAt env d)
    (Q := fun d r => RedAt m.M d v.rb r.rb ∧ r.GoodAt env d) (getRed_spec v)
    (fun r hr => putRed_spec hr) (fun r hr => (redRow_iff hv).mp hr)
    (fun r hr => (redRow_iff hv).mpr hr) (fun d' hv' => ?_) hv
  refine Triple.bind (machS_sound m hin (fun d => (machineS_sound m hin hO n d).2.2) hv') fun o ho => ?_
  cases o with
  | none =>
    obtain ⟨h3, h4, h5⟩ := deltaStep_sound m hv' hd
    refine Triple.bind (Triple.bind (putOrgs_spec (d := d') (orgsDelta_good m.wf v)) fun _ _ => (machineS_sound m hin hO n d').1 body args h4 h5) fun r ⟨h6, h7⟩ => ?_
    exact ((machineS_sound m hin hO n d').2.1 true r h7).mono fun e ⟨h8, h9⟩ => ⟨(h3.cond.trans h6).trans h8, h9⟩
  | some r =>
    obtain ⟨h1, h2⟩ := ho r rfl
    exact ((machineS_sound m hin hO n d').2.1 true r h2).mono fun e ⟨h3, h4⟩ => ⟨h1.trans h3, h4⟩

end NM

#print axioms NM.machineS_sound
