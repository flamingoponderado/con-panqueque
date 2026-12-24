import ConPanqueque.NM.S.WhnfSteps
import ConPanqueque.NM.S.State

/-!
# NM/S/Whnf: weak-head reduction of the stateful machine, with its memos

`applyAllS`, `whnfCoreS`, `whnfS` over the tables of `NM/S/State.lean`:

* `wcc` — the cheap `whnf_core` of a reducible value (an application, projection or thunk) is
  read from the table or computed and written; the non-cheap form continues from it by
  unblocking a projection head (`whnf_core`, PROTOTYPE-SPEC C §3.4);
* `w` — `whnf` of a value that is not in weak-head form by its tag;
* `red` — `unfold(v)`: δ of a constant-headed spine followed by `apply_all`.

`tick` spends one unit of the probe budget at every ι call at a recursor head and at every `unfold` that misses its memo
(`NM/S/State.lean`).  An entry is written only when the computation completed (an error or "out of budget" leaves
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

/-- The row of a reduction table is the reduction claim at every depth. -/
theorem redRow_iff {env : Env} {M : Name → List Nat → V} {v r : Val} {d₀ : Nat}
    (hv : v.GoodAt env d₀) :
    RedRowS env M v r ↔ ∀ d, v.GoodAt env d → RedAt M d v.rb r.rb ∧ r.GoodAt env d :=
  ⟨fun h d hd => h.2 d hd.below, fun h => ⟨hv.toGood, fun d hb => h d ⟨hv.toGood, hb⟩⟩⟩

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

/-- **The node and trimmed frame the β step evaluates**: the origin of its value. -/
def betaOrg (b : Expr) (inst : Inst) (slots : List Val) (a : Val) (rest : List Val) :
    Expr × Inst × List Val :=
  let t := betaTarget b rest.length
  let fr := trimFor t.2 ⟨inst, (rest.take t.1).reverse ++ a :: slots⟩
  (t.2, fr.inst, fr.slots)

theorem betaOrg_good {env : Env} {d : Nat} {ty b : Expr} {inst : Inst} {slots : List Val}
    {a : Val} {rest : List Val} (hf : (Val.lam ty b inst slots).GoodAt env d)
    (ha : a.GoodAt env d) (hr : Goods env d rest) :
    (Val.thunk (betaOrg b inst slots a rest).1 (betaOrg b inst slots a rest).2.1
      (betaOrg b inst slots a rest).2.2).GoodAt env d := by
  have hwf := hf.wf
  have hres := hf.res
  have hbl := hf.below
  rw [Val.WF] at hwf
  rw [Val.Res] at hres
  rw [Val.Below] at hbl
  obtain ⟨hcov, henv⟩ := hwf
  unfold betaOrg
  dsimp only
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
  have hT := trimFor_WF hfr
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
  refine ⟨⟨?_, rfl, ?_⟩, ?_⟩
  · rw [Val.WF]; exact ⟨hT.covers, hT.slots⟩
  · rw [Val.Res]; exact ⟨res_stripLams _ b hs hb, Ress_trimGo hRs⟩
  · rw [Val.Below]; exact ⟨hasFvar_stripLams _ _ hs hFb, Belows_trimGo hBs⟩

/-- **The origin write at β** (`org[v] := (node, trimmed frame)` where an application value is
built by evaluating a closure's body; PROOF-ARCH §19.3). -/
def recBetaS (P : Policy) (f a : Val) (rest : List Val) : M St Unit :=
  match f with
  | .lam _ b inst slots =>
    match betaStep b inst slots a rest with
    | some (.app h args, _) =>
      putOrg P (.app h args) (betaOrg b inst slots a rest).1 (betaOrg b inst slots a rest).2.1
        (betaOrg b inst slots a rest).2.2
    | _ => pure ()
  | _ => pure ()

theorem recBetaS_spec {P : Policy} {env : Env} {M : Name → List Nat → V} {d : Nat} {f a : Val}
    {rest : List Val} (hf : f.GoodAt env d) (ha : a.GoodAt env d) (hr : Goods env d rest) :
    Triple (St.Inv env M) (recBetaS P f a rest) fun _ => True := by
  unfold recBetaS
  split
  · split
    · exact putOrg_spec (betaOrg_good hf ha hr)
    · exact Triple.pure trivial
  · exact Triple.pure trivial

section Machine
variable (P : Policy) (O : OracleS St) (env : Env)

mutual
/-- `apply_all`. -/
def applyAllS : Nat → Val → List Val → M St Val
  | _, f, [] => pure f
  | 0, _, _ :: _ => M.fail
  | n + 1, f, a :: rest =>
    forceThunkS (whnfCoreS n true) f >>= fun f' =>
      recBetaS P f' a rest >>= fun _ => applyHeadS (applyAllS n) f' a rest
/-- `whnf_core(v, cheap)`, with the memo `wcc`. -/
def whnfCoreS : Nat → Bool → Val → M St Val
  | 0, _, v => if v.redTag then M.fail else pure v
  | n + 1, cheap, v =>
    if v.redTag = false then pure v
    else
      memo (getWcc v) (putWcc P v)
        (coreStepS O env tick (applyAllS n) (whnfCoreS n true) (whnfS n) v >>= fun o =>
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
      memo (getW v) (putW P v)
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
                    (tick >>= fun _ => applyAllS n body args) >>= fun e2 => whnfS n e2)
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
        refine Triple.bind (recBetaS_spec h2 ha hrest) fun _ _ => ?_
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
            (coreStepS O env tick (applyAllS P O env n) (whnfCoreS P O env n true)
              (whnfS P O env n) v >>= fun o =>
              match o with
              | some nx => whnfCoreS P O env n true nx
              | none => pure v))
          fun cur => RedAt m.M d v.rb cur.rb ∧ cur.GoodAt env d := by
        refine memo_spec (Row := RedRowS env m.M v) (Pd := fun d => v.GoodAt env d)
          (Q := fun d r => RedAt m.M d v.rb r.rb ∧ r.GoodAt env d) (getWcc_spec v)
          (fun r hr => putWcc_spec hr) (fun r hr => (redRow_iff hv).mp hr)
          (fun r hr => (redRow_iff hv).mpr hr) (fun d' hv' => ?_) hv
        refine Triple.bind
          (coreStepS_sound m hin (hO d') tick_spec (ihA d') (ihW d' true) (ihH d') hv')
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
      refine memo_spec (Row := RedRowS env m.M v) (Pd := fun d => v.GoodAt env d)
        (Q := fun d r => RedAt m.M d v.rb r.rb ∧ r.GoodAt env d) (getW_spec v)
        (fun r hr => putW_spec hr) (fun r hr => (redRow_iff hv).mp hr)
        (fun r hr => (redRow_iff hv).mpr hr) (fun d hv => ?_) hv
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
            (memo (getRed v) (putRed P v) (tick >>= fun _ => applyAllS P O env n body args))
            fun e2 => RedAt m.M d v.rb e2.rb ∧ e2.GoodAt env d := by
          refine memo_spec (Row := RedRowS env m.M v) (Pd := fun d => v.GoodAt env d)
            (Q := fun d r => RedAt m.M d v.rb r.rb ∧ r.GoodAt env d) (getRed_spec v)
            (fun r hr => putRed_spec hr) (fun r hr => (redRow_iff hv).mp hr)
            (fun r hr => (redRow_iff hv).mpr hr) (fun d' hv' => ?_) hv
          obtain ⟨h3, h4, h5⟩ := deltaStep_sound m hv' hd
          refine Triple.bind tick_spec fun _ _ => ?_
          exact (ihA d' body args h4 h5).mono fun e2 ⟨h6, h7⟩ => ⟨h3.cond.trans h6, h7⟩
        refine Triple.bind hred fun e2 ⟨h6, h7⟩ => ?_
        exact (ihH d e2 h7).mono fun r ⟨h8, h9⟩ => ⟨h6.trans h8, h9⟩

end NM

#print axioms NM.machineS_sound
