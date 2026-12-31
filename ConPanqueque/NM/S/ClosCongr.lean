import ConPanqueque.NM.ClosCongr
import ConPanqueque.NM.S.ConvRules

/-!
# NM/S/ClosCongr: closure congruence, stateful (`sameClos` of `NM/ClosCongr.lean`)

The same rule in the machine's monad: the inferences of the entries are `tyf` reads after the
first, the proof tests `prf` reads.  An error of an entry's inference or proof test is an
error of the query (PROOF-ARCH §16.6 (g)); "out of budget" propagates to the enclosing probe.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V] {d : Nat} {σ : Type}

/-- The claim of a stateful proof test at a depth. -/
def PrfFnS {env : Env} (m : EnvModel V env) (d : Nat) (I : σ → Prop) (isp : Val → M σ Bool) :
    Prop :=
  ∀ v, v.GoodAt env d → Triple I (isp v) fun r => r = true → PtAt m.M d v.rb

/-- One pair of entries (`pairEq`). -/
def pairEqS (inf : Val → M σ TVal) (isp : Val → M σ Bool) (cu : Val → Val → M σ Bool)
    (p q : Val) : M σ Bool :=
  if p = q then pure true
  else if p.isDummy || q.isDummy then pure false
  else
    inf p >>= fun _ =>
      inf q >>= fun _ =>
        isp p >>= fun r =>
          match r with
          | true =>
            isp q >>= fun r' =>
              match r' with
              | true => pure true
              | false => cu p q
          | false => cu p q

/-- The entries of two frames, pairwise (`entriesEq`). -/
def entriesEqS (inf : Val → M σ TVal) (isp : Val → M σ Bool) (cu : Val → Val → M σ Bool) :
    List Val → List Val → M σ Bool
  | [], [] => pure true
  | p :: ps, q :: qs => andThenS (pairEqS inf isp cu p q) (entriesEqS inf isp cu ps qs)
  | _, _ => pure false

/-- **The claim of a guard of a rule** (`gd c` runs the attempt `c` or declines): a `true` it
returns is a `true` of the attempt.  A guard that only ever makes a rule decline has no other
obligation (PROOF-ARCH §21.2). -/
def GdFnS (I : σ → Prop) (gd : M σ Bool → M σ Bool) : Prop :=
  ∀ (c : M σ Bool) (Q : Prop), Triple I c (fun r => r = true → Q) →
    Triple I (gd c) fun r => r = true → Q

theorem GdFnS.id {I : σ → Prop} : GdFnS I (fun c => c) := fun _ _ h => h

/-- **The shapes of two frames agree** (`same_closure`, `14_cv.pk`: the mask word and the word
that holds the far list and the entry count are compared before any entry): the same slots are
bound, and the slots beyond the 63 direct entries are identical (the far lists are one list). -/
def slotsShape (s s' : List Val) : Bool :=
  decide (s.map Val.isDummy = s'.map Val.isDummy) && decide (s.drop 63 = s'.drop 63)

/-- **`same_closure`**, stateful (`sameClos`).  The rule declines unless the frames' shapes
agree (`slotsShape`).  The entry loop runs under the guard `gd` (the machine passes the
in-progress guard of the pair, `sipGuard`). -/
def sameClosS (gd : M σ Bool → M σ Bool) (inf : Val → M σ TVal) (isp : Val → M σ Bool)
    (cu : Val → Val → M σ Bool) (a b : Val) : M σ Bool :=
  match a.closParts, b.closParts with
  | some (e, i, s), some (e', i', s') =>
    if e = e' ∧ i = i' ∧ slotsShape s s' = true then gd (entriesEqS inf isp cu s s')
    else pure false
  | _, _ => pure false

theorem pairEqS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop} {inf : Val → M σ TVal}
    {isp : Val → M σ Bool} {cu : Val → Val → M σ Bool} (hinf : InfFnS m d I inf)
    (hisp : PrfFnS m d I isp) (hcu : UFnS m d I cu) {p q : Val}
    (hp : p.WF ∧ p.Res env ∧ p.Below d) (hq : q.WF ∧ q.Res env ∧ q.Below d) :
    Triple I (pairEqS inf isp cu p q) fun r => r = true → ∀ φ, ValEqSem m.M φ d p.rb q.rb := by
  unfold pairEqS
  split
  · rename_i he; subst he; exact Triple.pure fun _ _ => ValEqSem.refl _
  split
  · exact Triple.pure fun h => nomatch h
  rename_i hnd
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hnd
  have hpG : p.GoodAt env d := ⟨⟨hp.1, hnd.1, hp.2.1⟩, hp.2.2⟩
  have hqG : q.GoodAt env d := ⟨⟨hq.1, hnd.2, hq.2.1⟩, hq.2.2⟩
  refine Triple.bind (hinf p hpG) fun Tp ⟨hTp, _⟩ => ?_
  refine Triple.bind (hinf q hqG) fun Tq ⟨hTq, _⟩ => ?_
  have viaCu : Triple I (cu p q) fun r => r = true → ∀ φ, ValEqSem m.M φ d p.rb q.rb :=
    (hcu p q hpG hqG).mono fun r hr h φ => ValEqSem.of_eqU (hTp.graded φ) (hTq.graded φ) (hr h φ)
  refine Triple.bind (hisp p hpG) fun r hr => ?_
  split
  · refine Triple.bind (hisp q hqG) fun r' hr' => ?_
    split
    · exact Triple.pure fun _ φ =>
        ValEqSem.of_pt (hTp.graded φ) (hTq.graded φ) (hr rfl φ) (hr' rfl φ)
    · exact viaCu
  · exact viaCu

theorem entriesEqS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop} {inf : Val → M σ TVal}
    {isp : Val → M σ Bool} {cu : Val → Val → M σ Bool} (hinf : InfFnS m d I inf)
    (hisp : PrfFnS m d I isp) (hcu : UFnS m d I cu) : ∀ (s s' : List Val),
    WFs s → Ress env s → Belows d s → WFs s' → Ress env s' → Belows d s' →
    Triple I (entriesEqS inf isp cu s s') fun r => r = true →
      ∀ (j : Nat) (p q : Val), s[j]? = some p → s'[j]? = some q → ∀ φ, ValEqSem m.M φ d p.rb q.rb
  | [], [], _, _, _, _, _, _ => by
    rw [entriesEqS]; exact Triple.pure fun _ j p q hp => by simp at hp
  | [], _ :: _, _, _, _, _, _, _ => by
    simp only [entriesEqS]; exact Triple.pure fun h => nomatch h
  | _ :: _, [], _, _, _, _, _, _ => by
    simp only [entriesEqS]; exact Triple.pure fun h => nomatch h
  | x :: xs, y :: ys, hw, hr, hb, hw', hr', hb' => by
    rw [WFs] at hw hw'
    rw [Ress] at hr hr'
    rw [Belows] at hb hb'
    rw [entriesEqS]
    refine (andThenS_both (pairEqS_sound m hinf hisp hcu ⟨hw.1, hr.1, hb.1⟩ ⟨hw'.1, hr'.1, hb'.1⟩)
      fun _ => entriesEqS_sound m hinf hisp hcu xs ys hw.2 hr.2 hb.2 hw'.2 hr'.2 hb'.2).mono
      fun r hr h j p q hp hq => ?_
    obtain ⟨h1, h2⟩ := hr h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hq
      subst hp; subst hq
      exact h1
    | succ j =>
      simp only [List.getElem?_cons_succ] at hp hq
      exact h2 j p q hp hq

/-- **Closure congruence is sound**, stateful. -/
theorem sameClosS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop}
    {gd : M σ Bool → M σ Bool} (hgd : GdFnS I gd) {inf : Val → M σ TVal}
    {isp : Val → M σ Bool} {cu : Val → Val → M σ Bool} (hinf : InfFnS m d I inf)
    (hisp : PrfFnS m d I isp) (hcu : UFnS m d I cu) {a b : Val} (ha : a.GoodAt env d)
    (hb : b.GoodAt env d) :
    Triple I (sameClosS gd inf isp cu a b) fun r => r = true → EqUAt m.M d a.rb b.rb := by
  unfold sameClosS
  split
  · rename_i e i s e' i' s' hpa hpb
    split
    · rename_i hei
      obtain ⟨rfl, rfl, -⟩ := hei
      obtain ⟨ra, wa, sa, ba⟩ := Val.closParts_spec (env := env) (d := d) hpa
      obtain ⟨rb', wb, sb, bb⟩ := Val.closParts_spec (env := env) (d := d) hpb
      rw [ra, rb']
      exact hgd _ _ ((entriesEqS_sound m hinf hisp hcu s s' (wa ha.wf).2 (sa ha.res)
        (ba ha.below) (wb hb.wf).2 (sb hb.res) (bb hb.below)).mono fun r hr h =>
          clos_entries_sound m i (wa ha.wf).1 (wb hb.wf).1 (wa ha.wf).2 (wb hb.wf).2
            (ba ha.below) (bb hb.below) (hr h))
    · exact Triple.pure fun h => nomatch h
  · exact Triple.pure fun h => nomatch h

end NM

#print axioms NM.sameClosS_sound
