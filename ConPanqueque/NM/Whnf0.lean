import ConPanqueque.NM.Step

/-!
# NM/Whnf0: the fuel induction, on the memo-free, ι-free fragment of cheap whnf-core

`applyAll` and `whnfCore` below are `apply_all` and `whnf_core(·, cheap)` of PROTOTYPE-SPEC
Part C §3.3–3.4 WITHOUT the memo `wcc`, WITHOUT ι (a recursor-headed spine is stuck here) and
with the stuck test on a projection head taken from the projection step instead of from value
identity.  They are indexed by fuel; `none` is "error or out of fuel".

This module is a pilot, not the final machine: it fixes the SHAPE of the soundness induction of
the stateful machine (one induction on fuel over all mutually recursive operations, each
operation's claim a row between readbacks plus well-formedness of the result), and proves it on
the fragment whose steps are already sound (`NM/Step.lean`).  The final `whnfCore` threads the
machine state and reads the memo; its claim is the same row.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules

universe w
variable {V : Type w} [SetTheory V]

/-- The head value and the argument values of an application node (`force_app`: no strictness
test; the head may be a closure or a thunk). -/
def evalHeadArgs : Expr → Frame → Option (Val × List Val)
  | .app f a, fr =>
    match evalHeadArgs f fr, eval a fr with
    | some (h, args), some v => some (h, args ++ [v])
    | _, _ => none
  | .bvar i, fr => (eval (.bvar i) fr).map (·, [])
  | .fvar i t, fr => (eval (.fvar i t) fr).map (·, [])
  | .sort u, fr => (eval (.sort u) fr).map (·, [])
  | .const c us, fr => (eval (.const c us) fr).map (·, [])
  | .lam t b, fr => (eval (.lam t b) fr).map (·, [])
  | .forallE t b, fr => (eval (.forallE t b) fr).map (·, [])
  | .letE t v b, fr => (eval (.letE t v b) fr).map (·, [])
  | .lit l, fr => (eval (.lit l) fr).map (·, [])
  | .proj s i e, fr => (eval (.proj s i e) fr).map (·, [])

/-- A value with its side conditions: well formed and not `dummy`. -/
def Val.OK (v : Val) : Prop := v.WF ∧ v.isDummy = false

/-- All of a list are `OK`. -/
def OKs (vs : List Val) : Prop := WFs vs ∧ ∀ x ∈ vs, x.isDummy = false

theorem evalHeadArgs_rb : ∀ (e : Expr) (fr : Frame) (h : Val) (args : List Val), fr.WF e →
    evalHeadArgs e fr = some (h, args) →
    Expr.mkAppN h.rb (rbs args) = fr.rb e ∧ h.OK ∧ OKs args := by
  have leaf : ∀ (e : Expr) (fr : Frame) (h : Val) (args : List Val), fr.WF e →
      (eval e fr).map (·, ([] : List Val)) = some (h, args) →
      Expr.mkAppN h.rb (rbs args) = fr.rb e ∧ h.OK ∧ OKs args := by
    intro e fr h args hwf hs
    rw [Option.map_eq_some_iff] at hs
    obtain ⟨v, hv, he⟩ := hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨h1, h2, h3⟩ := eval_rb hwf hv
    exact ⟨h1, ⟨h2, h3⟩, trivial, fun _ hx => nomatch hx⟩
  intro e
  induction e with
  | app f a ihf _ =>
    intro fr h args hwf hs
    rw [evalHeadArgs] at hs
    split at hs
    · rename_i hd as w hs' hw
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
      obtain ⟨h1, h2, h3, h4⟩ := ihf fr hd as ⟨hwf.slots, hwf.covers.app.1⟩ hs'
      obtain ⟨h5, h6, h7⟩ := eval_rb ⟨hwf.slots, hwf.covers.app.2⟩ hw
      refine ⟨?_, h2, h3.append (by rw [WFs]; exact ⟨h6, trivial⟩), fun x hx => ?_⟩
      · rw [rbs_append, show rbs [w] = [w.rb] from rfl, mkAppN_append_one, h1, h5]
        exact (clos_app ..).symm
      · rcases List.mem_append.mp hx with hx | hx
        · exact h4 x hx
        · rw [List.mem_singleton.mp hx]; exact h7
    · exact nomatch hs
  | bvar _ => intro fr h args hwf hs; rw [evalHeadArgs] at hs; exact leaf _ fr h args hwf hs
  | fvar _ _ => intro fr h args hwf hs; rw [evalHeadArgs] at hs; exact leaf _ fr h args hwf hs
  | sort _ => intro fr h args hwf hs; rw [evalHeadArgs] at hs; exact leaf _ fr h args hwf hs
  | const _ _ => intro fr h args hwf hs; rw [evalHeadArgs] at hs; exact leaf _ fr h args hwf hs
  | lam _ _ => intro fr h args hwf hs; rw [evalHeadArgs] at hs; exact leaf _ fr h args hwf hs
  | forallE _ _ => intro fr h args hwf hs; rw [evalHeadArgs] at hs; exact leaf _ fr h args hwf hs
  | letE _ _ _ => intro fr h args hwf hs; rw [evalHeadArgs] at hs; exact leaf _ fr h args hwf hs
  | lit _ => intro fr h args hwf hs; rw [evalHeadArgs] at hs; exact leaf _ fr h args hwf hs
  | proj _ _ _ => intro fr h args hwf hs; rw [evalHeadArgs] at hs; exact leaf _ fr h args hwf hs

/-- A thunk is forced; anything else is left alone. -/
def forceThunk (force : Val → Option Val) (f : Val) : Option Val :=
  match f with
  | .thunk e i s => force (.thunk e i s)
  | f => some f

/-- One round of `apply_all` on a forced head: a λ-closure fires β on as many arguments as it
has leading binders and continues; anything else becomes one neutral spine. -/
def applyHead (cont : Val → List Val → Option Val) (f a : Val) (rest : List Val) : Option Val :=
  match f with
  | .lam _ b inst slots =>
    match betaStep b inst slots a rest with
    | some (v, rest') => cont v rest'
    | none => none
  | f => some (mkApp f (a :: rest))

mutual
/-- `apply_all`: apply `f` to the arguments in order. -/
def applyAll : Nat → Env → Val → List Val → Option Val
  | _, _, f, [] => some f
  | 0, _, _, _ :: _ => none
  | n + 1, env, f, a :: rest =>
    match forceThunk (whnfCore n env) f with
    | some f' => applyHead (applyAll n env) f' a rest
    | none => none
/-- Cheap whnf-core, without memo and without ι. -/
def whnfCore : Nat → Env → Val → Option Val
  | 0, _, _ => none
  | n + 1, env, v =>
    match v with
    | .thunk (.letE _ x b) inst slots =>
      match zetaStep x b ⟨inst, slots⟩ with
      | some r => whnfCore n env r
      | none => none
    | .thunk e inst slots =>
      match evalHeadArgs e ⟨inst, slots⟩ with
      | some (h, args) =>
        match applyAll n env h args with
        | some r => whnfCore n env r
        | none => none
      | none => none
    | .proj s i subj =>
      match whnfCore n env subj with
      | some c =>
        match projStep env s i c with
        | some r => whnfCore n env r
        | none => some v
      | none => none
    | .app (.proj s i subj) args =>
      match whnfCore n env subj with
      | some c =>
        match projStep env s i c with
        | some r =>
          match whnfCore n env r with
          | some hp =>
            match applyAll n env hp args with
            | some r' => whnfCore n env r'
            | none => none
          | none => none
        | none => some v
      | none => none
    | v => some v
end

/-- **The fuel induction**: both operations return a value the input's readback reduces to. -/
theorem whnfCore_applyAll_sound {env : Env} (m : EnvModel V env) : ∀ (n : Nat),
    (∀ (v r : Val), v.OK → whnfCore n env v = some r → RedRow m.M v.rb r.rb ∧ r.OK) ∧
    (∀ (f : Val) (args : List Val) (r : Val), f.OK → OKs args → applyAll n env f args = some r →
      RedRow m.M (Expr.mkAppN f.rb (rbs args)) r.rb ∧ r.OK) := by
  have refl : ∀ e : Expr, RedRow m.M e e := fun _ _ _ => Red.refl_sound
  intro n
  induction n with
  | zero =>
    refine ⟨fun v r _ h => ?_, fun f args r hf _ h => ?_⟩
    · rw [whnfCore] at h; exact nomatch h
    cases args with
    | nil => rw [applyAll] at h; obtain rfl := Option.some.inj h; exact ⟨refl _, hf⟩
    | cons _ _ => rw [applyAll] at h; exact nomatch h
  | succ n ih =>
    obtain ⟨ihW, ihA⟩ := ih
    refine ⟨fun v r hv h => ?_, fun f args r hf hargs h => ?_⟩
    · unfold whnfCore at h
      split at h
      · -- ζ
        rename_i ty x b inst slots
        split at h
        · rename_i z hz
          have hwf := hv.1
          rw [Val.WF] at hwf
          obtain ⟨h1, h2, h3⟩ := zetaStep_sound m.M (ty := ty) ⟨hwf.2, hwf.1⟩ hz
          obtain ⟨h4, h5⟩ := ihW z r ⟨h2, h3⟩ h
          exact ⟨RedRow.trans (by rw [Val.rb]; exact h1.cond) h4, h5⟩
        · exact nomatch h
      · -- a thunk over an application: force
        rename_i e inst slots _
        split at h
        · rename_i hd args hs
          have hwf := hv.1
          rw [Val.WF] at hwf
          obtain ⟨h1, h2, h3⟩ := evalHeadArgs_rb e ⟨inst, slots⟩ hd args ⟨hwf.2, hwf.1⟩ hs
          split at h
          · rename_i z hz
            obtain ⟨h4, h5⟩ := ihA hd args z h2 h3 hz
            obtain ⟨h6, h7⟩ := ihW z r h5 h
            refine ⟨RedRow.trans ?_ h6, h7⟩
            rw [Val.rb, show clos e inst (rbs slots) = (Frame.mk inst slots).rb e from rfl, ← h1]
            exact h4
          · exact nomatch h
        · exact nomatch h
      · -- a projection
        rename_i s i subj
        have hwf := hv.1
        rw [Val.WF] at hwf
        split at h
        · rename_i c hc
          obtain ⟨h1, h2⟩ := ihW subj c hwf hc
          split at h
          · rename_i z hz
            obtain ⟨h3, h4, h5⟩ := projStep_sound m h2.1 hz
            obtain ⟨h6, h7⟩ := ihW z r ⟨h4, h5⟩ h
            exact ⟨RedRow.trans (RedRow.trans (by rw [Val.rb]; exact h1.proj s i) h3) h6, h7⟩
          · obtain rfl := Option.some.inj h
            exact ⟨refl _, hv⟩
        · exact nomatch h
      · -- a spine whose head is a projection
        rename_i s i subj args
        have hwf := hv.1
        rw [Val.WF] at hwf
        obtain ⟨⟨hwp, hwa⟩, hpd, had⟩ := hwf
        rw [Val.WF] at hwp
        split at h
        · rename_i c hc
          obtain ⟨h1, h2⟩ := ihW subj c hwp hc
          split at h
          · rename_i z hz
            obtain ⟨h3, h4, h5⟩ := projStep_sound m h2.1 hz
            split at h
            · rename_i hp hhp
              obtain ⟨h6, h7⟩ := ihW z hp ⟨h4, h5⟩ hhp
              split at h
              · rename_i r' hr'
                obtain ⟨h8, h9⟩ := ihA hp args r' h7 ⟨hwa, had⟩ hr'
                obtain ⟨h10, h11⟩ := ihW r' r h9 h
                refine ⟨RedRow.trans (RedRow.trans ?_ h8) h10, h11⟩
                rw [Val.rb]
                exact RedRow.spine
                  (RedRow.trans (RedRow.trans (by rw [Val.rb]; exact h1.proj s i) h3) h6) _
              · exact nomatch h
            · exact nomatch h
          · obtain rfl := Option.some.inj h
            exact ⟨refl _, hv⟩
        · exact nomatch h
      · obtain rfl := Option.some.inj h
        exact ⟨refl _, hv⟩
    · cases args with
      | nil => rw [applyAll] at h; obtain rfl := Option.some.inj h; exact ⟨refl _, hf⟩
      | cons a rest =>
        rw [applyAll] at h
        have haok : a.OK := ⟨(WFs_iff.mp hargs.1) a List.mem_cons_self, hargs.2 a List.mem_cons_self⟩
        have hrest : OKs rest := ⟨WFs_iff.mpr fun x hx => WFs_iff.mp hargs.1 x (List.mem_cons_of_mem _ hx),
          fun x hx => hargs.2 x (List.mem_cons_of_mem _ hx)⟩
        split at h
        · rename_i f' hfo
          -- the forced head
          have hhead : RedRow m.M f.rb f'.rb ∧ f'.OK := by
            unfold forceThunk at hfo
            split at hfo
            · exact ihW _ f' hf hfo
            · obtain rfl := Option.some.inj hfo
              exact ⟨refl _, hf⟩
          obtain ⟨h1, h2⟩ := hhead
          unfold applyHead at h
          split at h
          · rename_i ty b inst slots
            split at h
            · rename_i z rest' hb
              obtain ⟨h3, h4, h5, h6, h7⟩ :=
                betaStep_sound m.M h2.1 haok.1 haok.2 hrest.1 hrest.2 hb
              obtain ⟨h8, h9⟩ := ihA z rest' r ⟨h4, h5⟩ ⟨h6, h7⟩ h
              exact ⟨RedRow.trans (RedRow.trans (h1.spine _) h3) h8, h9⟩
            · exact nomatch h
          · obtain rfl := Option.some.inj h
            refine ⟨?_, WF_mkApp h2.1 h2.2 hargs.1 hargs.2, isDummy_mkApp h2.2⟩
            rw [rb_mkApp]
            exact h1.spine _
        · exact nomatch h

/-- **Cheap whnf-core (fragment) in the form `MachineSound.whnf` asks for.** -/
theorem whnfCore_sound {env : Env} (m : EnvModel V env) {n : Nat} {v r : Val} (hv : v.OK)
    (h : whnfCore n env v = some r) : RedRow m.M v.rb r.rb ∧ r.OK :=
  (whnfCore_applyAll_sound m n).1 v r hv h

end NM

#print axioms NM.eval_sound
#print axioms NM.trimFor_rb
#print axioms NM.betaStep_sound
#print axioms NM.zetaStep_sound
#print axioms NM.deltaBody_sound
#print axioms NM.projStep_sound
#print axioms NM.whnfCore_sound
