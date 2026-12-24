import ConPanqueque.NM.S.ClosCongr

/-!
# NM/Origin: closure congruence at an evaluated application, by its recorded origin

An application node with a strict head evaluates to a spine value, not to a thunk, so "one
node under two frames" is not visible on the two values.  The prototype (`NM_SAMEPA=1`)
records for such a value the node and frame it was evaluated from (`org`, first origin wins).

Here the origin is an UNTRUSTED HINT: `org : Val → Option (Expr × Inst × List Val)` is any
function.  The rule re-evaluates the recorded node under the recorded frame and compares with
the value (`eval e ⟨i, s⟩ = some v`: in the flat layer this is the table's invariant, not a
computation), then runs closure congruence (`sameClos`, PROOF-ARCH §17.2) on the two THUNKS
`thunk e i s`, whose readbacks are those of the two values.

What is not checked by the rule and is the table's second invariant (`OrgOk`): the recorded
thunk is good at every depth at which the value is.  It holds for a frame that is in scope
where the evaluation was made; a value's goodness alone does not give it back (an entry of an
untrimmed frame that the node does not use).
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V] {σ : Type} {d : Nat}

/-- An origin hint. -/
abbrev Org := Val → Option (Expr × Inst × List Val)

/-- **The invariant of the origin table** that the rule does not check: the recorded thunk is
in scope where the value is. -/
def OrgOk (env : Env) (d : Nat) (org : Org) : Prop :=
  ∀ v e i s, org v = some (e, i, s) → v.GoodAt env d → (Val.thunk e i s).GoodAt env d

/-- No origin is recorded. -/
def Org.none : Org := fun _ => Option.none

theorem OrgOk.none (env : Env) (d : Nat) : OrgOk env d Org.none := fun _ _ _ _ h => nomatch h

/-- The readback of a value is that of the thunk it was evaluated from. -/
theorem rb_of_origin {env : Env} {e : Expr} {i : Inst} {s : List Val} {v : Val}
    (ht : (Val.thunk e i s).GoodAt env d) (he : eval e ⟨i, s⟩ = some v) :
    v.rb = (Val.thunk e i s).rb := by
  have hwf := ht.wf
  rw [Val.WF] at hwf
  obtain ⟨h1, -, -⟩ := eval_rb (fr := ⟨i, s⟩) ⟨hwf.2, hwf.1⟩ he
  rw [h1, Val.rb]; rfl

/-- Both values have a recorded origin with the same node and instance, and are the values of
that node under the recorded frames. -/
def orgPair (org : Org) (a b : Val) : Option (Val × Val) :=
  match org a, org b with
  | some (e, i, sa), some (e', i', sb) =>
    if e = e' ∧ i = i' ∧ eval e ⟨i, sa⟩ = some a ∧ eval e ⟨i, sb⟩ = some b then
      some (.thunk e i sa, .thunk e i sb)
    else none
  | _, _ => none

theorem orgPair_spec {env : Env} {org : Org} (horg : OrgOk env d org) {a b ta tb : Val}
    (ha : a.GoodAt env d) (hb : b.GoodAt env d) (h : orgPair org a b = some (ta, tb)) :
    ta.GoodAt env d ∧ tb.GoodAt env d ∧ a.rb = ta.rb ∧ b.rb = tb.rb := by
  unfold orgPair at h
  split at h
  · rename_i e i sa e' i' sb hoa hob
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl, hea, heb⟩ := hc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have hta := horg a e i sa hoa ha
      have htb := horg b e i sb hob hb
      exact ⟨hta, htb, rb_of_origin hta hea, rb_of_origin htb heb⟩
    · exact nomatch h
  · exact nomatch h

/-- **Closure congruence at two values with the same origin node** (memo-free). -/
def sameOrg (org : Org) (inf : Val → Option TVal) (isp : Val → Option Bool)
    (cu : Val → Val → Option Bool) (a b : Val) : Option Bool :=
  match orgPair org a b with
  | some (ta, tb) => sameClos inf isp cu ta tb
  | none => some false

theorem sameOrg_sound {env : Env} (m : EnvModel V env) {org : Org} (horg : OrgOk env d org)
    {inf : Val → Option TVal} {isp : Val → Option Bool} {cu : Val → Val → Option Bool}
    (hinf : InfFn m d inf) (hisp : PrfFn m d isp) (hcu : UFn m d cu) {a b : Val}
    (ha : a.GoodAt env d) (hb : b.GoodAt env d) (h : sameOrg org inf isp cu a b = some true) :
    EqUAt m.M d a.rb b.rb := by
  unfold sameOrg at h
  split at h
  · rename_i ta tb hp
    obtain ⟨hta, htb, e1, e2⟩ := orgPair_spec horg ha hb hp
    rw [e1, e2]
    exact sameClos_sound m hinf hisp hcu hta htb h
  · exact nomatch h

/-- The same, stateful. -/
def sameOrgS (gd : M σ Bool → M σ Bool) (org : Org) (inf : Val → M σ TVal)
    (isp : Val → M σ Bool) (cu : Val → Val → M σ Bool) (a b : Val) : M σ Bool :=
  match orgPair org a b with
  | some (ta, tb) => sameClosS gd inf isp cu ta tb
  | none => pure false

theorem sameOrgS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop}
    {gd : M σ Bool → M σ Bool} (hgd : GdFnS I gd) {org : Org}
    (horg : OrgOk env d org) {inf : Val → M σ TVal} {isp : Val → M σ Bool}
    {cu : Val → Val → M σ Bool} (hinf : InfFnS m d I inf) (hisp : PrfFnS m d I isp)
    (hcu : UFnS m d I cu) {a b : Val} (ha : a.GoodAt env d) (hb : b.GoodAt env d) :
    Triple I (sameOrgS gd org inf isp cu a b) fun r => r = true → EqUAt m.M d a.rb b.rb := by
  unfold sameOrgS
  split
  · rename_i ta tb hp
    obtain ⟨hta, htb, e1, e2⟩ := orgPair_spec horg ha hb hp
    rw [e1, e2]
    exact sameClosS_sound m hgd hinf hisp hcu hta htb
  · exact Triple.pure fun h => nomatch h

end NM

#print axioms NM.sameOrg_sound
#print axioms NM.sameOrgS_sound
