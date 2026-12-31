import ConPanqueque.NM.InferRules

/-!
# NM/Proj: the walk to a sort, the projection guard, the type of a projection

* `formerSortM` — the walk of a type value to its sort under fresh variables
  (`former_sort_walk`), with `formerSortM_sound` (`FormerSort.sort_sound`, `pi_sound`).
* `projGuardM` — `check_proj_guard`: the structure's sort is read off its stored type or
  reached by the walk; a sort that is not `Prop` asks nothing.
* `inferProj` — the type of `subj.i`: the subject's type reduces to the structure applied to
  its parameters, the guard holds, the stored field type is evaluated under the parameters and
  the subject (`Infer.proj_soundFull`).
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V] {d : Nat}

/-! ## The walk to a sort -/

/-- `former_sort_walk`: `n` binders, each reached by weak-head reduction and opened at a fresh
variable, then a sort. -/
def formerSortM (wh : Val → Option Val) : Nat → Val → Option Level
  | 0, t =>
    match wh t with
    | some (.sort s) => some s
    | _ => none
  | n + 1, t =>
    match wh t with
    | some (.pi ty b inst slots) =>
      match eval ty ⟨inst, slots⟩ with
      | some dom =>
        match eval b (trimFor b ⟨inst, fresh (vds slots) dom :: slots⟩) with
        | some cod => formerSortM wh n cod
        | none => none
      | none => none
    | _ => none

theorem formerSort_red {M : Name → List Nat → V} {φ : Name → Nat} {n : Nat} {e e' : Expr}
    {s : Level} (hr : RedSem M φ d e e') (h : FormerSortSem M φ d n e' s) :
    FormerSortSem M φ d n e s := by
  intro hf σ hσ hw
  by_cases hpt : Sem.eval M φ σ ρ₀ e = pt
  · cases n <;> exact .inl hpt
  obtain ⟨hf', hsub, hall⟩ := hr hf
  obtain ⟨hw', heq⟩ := hall σ hσ hw hpt
  rw [heq]
  exact h hf' σ (hσ.of_subset hsub) hw'

theorem formerSortM_sound {env : Env} (m : EnvModel V env) {wh : Val → Option Val}
    (hwh : ∀ d, RedFn m d wh) : ∀ (n d : Nat) (t : Val) (s : Level), t.GoodAt env d →
    formerSortM wh n t = some s → ∀ φ, FormerSortSem m.M φ d n t.rb s
  | 0, d, t, s, ht, h, φ => by
    rw [formerSortM] at h
    split at h
    · rename_i s' hw
      obtain rfl := Option.some.inj h
      exact FormerSort.sort_sound ((hwh d t _ ht hw).1 φ)
    · exact nomatch h
  | n + 1, d, t, s, ht, h, φ => by
    rw [formerSortM] at h
    split at h
    · rename_i ty b inst slots hw
      obtain ⟨hred, hpG⟩ := hwh d t _ ht hw
      have hld : vds slots ≤ d := by
        have := hpG.below.vd_le; rwa [Val.vd] at this
      have hpl : (Val.pi ty b inst slots).GoodAt env (vds slots) := by
        have := hpG.at_vd; rwa [Val.vd] at this
      have hc := Clo.of_pi hpl
      split at h
      · rename_i dom hdom
        obtain ⟨hd1, hdG⟩ := hc.dom hdom
        split at h
        · rename_i cod hcod
          obtain ⟨hb1, hbG⟩ := (hc.mono (Nat.le_succ _)).body (fresh_good hdG) hcod
          have ih := formerSortM_sound m hwh n _ cod s hbG h φ
          rw [hb1, fresh_rb] at ih
          have hrb : (Val.pi ty b inst slots).rb = .forallE dom.rb
              ((b.instantiateLevelParams inst.ps inst.us).instantiateList (rbs slots) 1) := by
            rw [Val.rb, clos_forallE, hd1]
          have hl : FormerSortSem m.M φ (vds slots) (n + 1) (Val.pi ty b inst slots).rb s := by
            rw [hrb]
            exact FormerSort.pi_sound Red.refl_sound ih
          exact formerSort_red (hred φ) fun hf =>
            hl (frame_lower hf (hpl.below.wscoped _))
        · exact nomatch h
      · exact nomatch h
    · exact nomatch h

/-! ## The projection guard -/

/-- **`check_proj_guard`**, the part that asks no row: the structure's sort, read off its
stored type or reached by the walk, is not `Prop` at any level valuation of the use.
`some false`: rows would have to be shown (`rows`). -/
def projGuardM (env : Env) (wh : Val → Option Val) (rows : ProjEntry → List Level → Level →
    Option Bool) (entry : ProjEntry) (us : List Level) : Option Bool :=
  match env.find? entry.structName with
  | some (.indInfo cvT caps) =>
    match formerResSort cvT.type with
    | some s => if s.isAlwaysZero = false then some true else rows entry us .zero
    | none =>
      if us.length = cvT.levelParams.length then
        match eval cvT.type (Frame.root (Inst.mk' cvT.levelParams us)) with
        | none => none
        | some t =>
          match formerSortM wh (caps.nparams + caps.nIdx) t with
          | none => none
          | some s => if (Level.zeronessOf s).isNever = true then some true else rows entry us s
      else none
  | _ => none

/-- What the rows of a guard must show (`GuardRowsSem` of the rows `projGuardRows` computes). -/
def RowsFn {env : Env} (m : EnvModel V env) (rows : ProjEntry → List Level → Level → Option Bool) :
    Prop :=
  ∀ entry us g, rows entry us g = some true →
    ∃ rs, projGuardRows env.find? entry us = some rs ∧
      ∀ φ, GuardRowsSem (env := env) m.M φ g rs

theorem projGuardM_sound {env : Env} (m : EnvModel V env) {wh : Val → Option Val}
    {rows : ProjEntry → List Level → Level → Option Bool} (hwh : ∀ d, RedFn m d wh)
    (hrows : RowsFn m rows) {entry : ProjEntry} {us : List Level}
    (h : projGuardM env wh rows entry us = some true) (φ : Name → Nat) :
    ProjGuardSem env m.M φ entry us := by
  unfold projGuardM at h
  split at h
  · rename_i cvT caps hT
    split at h
    · rename_i s hs
      split at h
      · rename_i hz
        exact fun _ _ _ _ _ _ _ => .inl ⟨_, _, _, hT, hs, hz⟩
      · rename_i hz
        obtain ⟨rs, hr, hg⟩ := hrows entry us _ h
        exact fun _ _ _ _ hfC hus _ => .inr (.inl (rowsAt_of_rows m hfC hus hr (hg φ) rfl))
    · rename_i hnone
      split at h
      · rename_i hlen
        split at h
        · exact nomatch h
        · rename_i t ht
          obtain ⟨htF, -, htres, hcl, -, -⟩ := m.wf.consts _ (Env.find?_mem hT)
          obtain ⟨hrb, hG⟩ := eval_good (d := 0)
            (fr := Frame.root (Inst.mk' cvT.levelParams us))
            ⟨trivial, Covers.of_closed hcl _⟩ htres htF trivial trivial ht
          have hrb' : t.rb = cvT.type.instantiateLevelParams cvT.levelParams us := by
            rw [hrb]
            show clos cvT.type (Inst.mk' cvT.levelParams us) (rbs []) = _
            rw [clos, rbs, Expr.instantiateList_nil, Inst.mk'_inst _ hlen]
          split at h
          · exact nomatch h
          · rename_i s hs
            have hsem := formerSortM_sound m hwh _ 0 t s hG hs φ
            rw [hrb'] at hsem
            split at h
            · rename_i hnv
              exact fun _ _ _ _ _ _ hl => .inr (.inr ⟨_, _, _, hT,
                formerSort_tower m hT (hl _ _ hT) hsem, .inl (eval_ne_zero_of_isNever hnv φ)⟩)
            · obtain ⟨rs, hr, hg⟩ := hrows entry us _ h
              exact fun _ _ _ _ hfC hus hl => .inr (.inr ⟨_, _, _, hT,
                formerSort_tower m hT (hl _ _ hT) hsem,
                if hz : Level.eval φ s = 0 then
                  .inr (by rw [hz]; exact rowsAt_of_rows m hfC hus hr (hg φ) hz)
                else .inl hz⟩)
      · exact nomatch h
  · exact nomatch h

/-! ## The rows of the guard: the constructor's telescope walked as values

`projGuardRows` of con-leche is a walk of the constructor's type as a TERM: the parameters are
opened at the variables `.fvar 0 …`, `.fvar 1 …` (`openPisAtFvars` from level `0`), then the
fields before the projected one are stepped, one row per field the rest of the telescope uses,
and the projected field's domain is the last row.  The machine walks the same telescope as
VALUES, opening binder number `j` at `fresh j dom` (the COUNTER level, not `vd`), and the
readbacks of the domains it collects are syntactically con-leche's rows (`openParamsM_sound`,
`guardRowsM_sound`).  Each row is then typed at the full grade, its type must be visibly no `∀`
and reduce to a sort that is zero where the guard sort is (`rowsOk`). -/

/-- An index below the cursor occurs after an instantiation by closed terms as it did. -/
theorem hasLooseBVar_instantiateList_closed_lt : ∀ (vs : List Expr),
    (∀ x ∈ vs, x.looseBVarsBounded 0 = true) → ∀ (e : Expr) {off i : Nat}, i < off →
      (e.instantiateList vs off).hasLooseBVar i = e.hasLooseBVar i
  | [], _, e, off, _, _ => by rw [Expr.instantiateList_nil]
  | v :: vs, hvs, e, off, i, hi => by
    rw [Expr.instantiateList_cons,
      Expr.hasLooseBVar_instantiate1_lt (hvs v (List.mem_cons_self ..)) _ hi,
      hasLooseBVar_instantiateList_closed_lt vs (fun x hx => hvs x (List.mem_cons_of_mem _ hx)) e
        (Nat.lt_succ_of_lt hi)]

/-- The readback of a `∀`-closure, and the parts of its side conditions the walks use. -/
theorem pi_open {env : Env} {ty b : Expr} {inst : Inst} {slots : List Val} {dom cod : Val}
    {j : Nat} (hv : (Val.pi ty b inst slots).GoodAt env j)
    (hdom : eval ty ⟨inst, slots⟩ = some dom)
    (hcod : eval b (trimFor b ⟨inst, fresh j dom :: slots⟩) = some cod) :
    (Val.pi ty b inst slots).rb = .forallE dom.rb
        ((b.instantiateLevelParams inst.ps inst.us).instantiateList (rbs slots) 1) ∧
      dom.GoodAt env j ∧
      cod.rb = ((b.instantiateLevelParams inst.ps inst.us).instantiateList (rbs slots)
        1).instantiate1 (.fvar j dom.rb) ∧ cod.GoodAt env (j + 1) := by
  have hc := Clo.of_pi hv
  obtain ⟨hd1, hdG⟩ := hc.dom hdom
  obtain ⟨hb1, hbG⟩ := (hc.mono (Nat.le_succ _)).body (fresh_good hdG) hcod
  rw [fresh_rb] at hb1
  exact ⟨by rw [Val.rb, clos_forallE, hd1], hdG, hb1, hbG⟩

/-- Open `n` binders of a telescope value at the variables of levels `i`, `i + 1`, …; no
reduction: each must be a `∀`-closure as it stands. -/
def openParamsM : Nat → Nat → Val → Option Val
  | 0, _, v => some v
  | n + 1, i, .pi ty b inst slots =>
    match eval ty ⟨inst, slots⟩ with
    | some dom =>
      match eval b (trimFor b ⟨inst, fresh i dom :: slots⟩) with
      | some cod => openParamsM n (i + 1) cod
      | none => none
    | none => none
  | _ + 1, _, _ => none

theorem openParamsM_sound {env : Env} : ∀ (n i : Nat) (v r : Val), v.GoodAt env i →
    openParamsM n i v = some r →
    r.GoodAt env (i + n) ∧ ∃ fvs, openPisAtFvars n v.rb i = some (fvs, r.rb)
  | 0, i, v, r, hv, h => by
    rw [openParamsM] at h
    obtain rfl := Option.some.inj h
    exact ⟨hv, [], rfl⟩
  | n + 1, i, v, r, hv, h => by
    cases v with
    | pi ty b inst slots =>
      rw [openParamsM] at h
      split at h
      · rename_i dom hdom
        split at h
        · rename_i cod hcod
          obtain ⟨hrb, -, hcrb, hcG⟩ := pi_open hv hdom hcod
          obtain ⟨hrG, fvs, hop⟩ := openParamsM_sound n (i + 1) cod r hcG h
          refine ⟨by rw [← Nat.add_assoc, Nat.add_right_comm]; exact hrG, ?_⟩
          rw [hrb, openPisAtFvars]
          dsimp only
          rw [← hcrb, hop]
          exact ⟨_, rfl⟩
        · exact nomatch h
      · exact nomatch h
    | _ => exact nomatch h

/-- The field loop: `k` fields before the projected one remain, the current binder is number
`d`.  A field the rest of the telescope may mention is a row; the projected field's domain is
the last row.  The occurrence test is the program's (`NM1(NB(VA(ct)))`, `13_tc.pk:504` at
nm-pancake ab85d44): bit 0 of the MASK of the codomain's node, which over-approximates the
exact test `hasLooseBVar 0` of con-leche's `projGuardRowsGo` (`nmask_sound`), so the machine's
rows are a superset of con-leche's (`guardRowsM_sound`). -/
def guardRowsM : Nat → Nat → Val → Option (List (Nat × Val))
  | 0, d, .pi ty _ inst slots => (eval ty ⟨inst, slots⟩).map fun dom => [(d, dom)]
  | k + 1, d, .pi ty b inst slots =>
    match eval ty ⟨inst, slots⟩ with
    | some dom =>
      match eval b (trimFor b ⟨inst, fresh d dom :: slots⟩) with
      | some cod =>
        match guardRowsM k (d + 1) cod with
        | some rows => some (if (nmask b).keep 0 = true then (d, dom) :: rows else rows)
        | none => none
      | none => none
    | none => none
  | _, _, _ => none

/-- The rows as terms. -/
def rowsRb (rows : List (Nat × Val)) : List (Nat × Expr) := rows.map fun p => (p.1, p.2.rb)

theorem guardRowsM_sound {env : Env} : ∀ (k d : Nat) (v : Val) (rows : List (Nat × Val)),
    v.GoodAt env d → guardRowsM k d v = some rows →
    (∃ rs, projGuardRowsGo k d v.rb = some rs ∧ ∀ p ∈ rs, p ∈ rowsRb rows) ∧
      ∀ p ∈ rows, p.2.GoodAt env p.1
  | 0, d, v, rows, hv, h => by
    cases v with
    | pi ty b inst slots =>
      rw [guardRowsM, Option.map_eq_some_iff] at h
      obtain ⟨dom, hdom, rfl⟩ := h
      obtain ⟨hd1, hdG⟩ := (Clo.of_pi hv).dom hdom
      refine ⟨⟨_, ?_, fun p hp => hp⟩, fun p hp => ?_⟩
      · rw [Val.rb, clos_forallE, ← hd1]; rfl
      · obtain rfl := List.mem_singleton.mp hp; exact hdG
    | _ => exact nomatch h
  | k + 1, d, v, rows, hv, h => by
    cases v with
    | pi ty b inst slots =>
      rw [guardRowsM] at h
      split at h
      · rename_i dom hdom
        split at h
        · rename_i cod hcod
          split at h
          · rename_i rows' hrec
            obtain rfl := Option.some.inj h
            obtain ⟨hrb, hdG, hcrb, hcG⟩ := pi_open hv hdom hcod
            obtain ⟨⟨rs, hgo, hsub⟩, hgood⟩ := guardRowsM_sound k (d + 1) cod rows' hcG hrec
            have hocc : ((b.instantiateLevelParams inst.ps inst.us).instantiateList (rbs slots)
                1).hasLooseBVarB 0 = b.hasLooseBVar 0 := by
              rw [Expr.hasLooseBVarB_eq, hasLooseBVar_instantiateList_closed_lt _
                (rbs_closed slots (Clo.of_pi hv).wfs) _ (Nat.zero_lt_one),
                Expr.hasLooseBVar_instantiateLevelParams]
            rw [hrb, projGuardRowsGo, hocc]
            by_cases hb : b.hasLooseBVar 0 = true
            · simp only [hb, ite_true, nmask_sound b 0 hb]
              rw [← hcrb, hgo]
              refine ⟨⟨_, rfl, fun p hp => ?_⟩, fun p hp => ?_⟩
              · rcases List.mem_cons.mp hp with rfl | hp
                · exact List.mem_cons_self ..
                · exact List.mem_cons_of_mem _ (hsub p hp)
              · rcases List.mem_cons.mp hp with rfl | hp
                · exact hdG
                · exact hgood p hp
            · simp only [hb, Bool.false_eq_true, ite_false]
              have hcl := Val.rb_closed _ hv.wf
              rw [hrb] at hcl
              simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hcl
              have hb0 := Expr.looseBVarsBounded_of_not_hasLooseBVar _ hcl.2
                (by rw [← Expr.hasLooseBVarB_eq, hocc]; simpa using hb)
              rw [Expr.instantiate1_eq_self hb0] at hcrb
              rw [← hcrb]
              refine ⟨⟨rs, hgo, fun p hp => ?_⟩, fun p hp => ?_⟩
              · split
                · exact List.mem_cons_of_mem _ (hsub p hp)
                · exact hsub p hp
              · split at hp
                · rcases List.mem_cons.mp hp with rfl | hp
                  · exact hdG
                  · exact hgood p hp
                · exact hgood p hp
          · exact nomatch h
        · exact nomatch h
      · exact nomatch h
    | _ => exact nomatch h

/-- The claim of an io-grade inference function at a depth: a type VALUE, the io row. -/
def IoFn {env : Env} (m : EnvModel V env) (d : Nat) (f : Val → Option Val) : Prop :=
  ∀ v t, v.GoodAt env d → f v = some t → InferIOAt m.M d v.rb t.rb ∧ t.GoodAt env d

/-- Full inference as an io-grade function: the type value, where there is one. -/
def valOf (inf : Val → Option TVal) (v : Val) : Option Val :=
  match inf v with
  | some (.val t) => some t
  | _ => none

theorem valOf_io {env : Env} {m : EnvModel V env} {inf : Val → Option TVal}
    (hinf : InfFn m d inf) : IoFn m d (valOf inf) := by
  intro v t hv h
  unfold valOf at h
  split at h
  · rename_i t' ht
    obtain rfl := Option.some.inj h
    obtain ⟨h1, h2⟩ := hinf v _ hv ht
    exact ⟨InferAt.toIO h1, h2⟩
  · exact nomatch h

/-- One row: the domain is typed (io grade), its type value is visibly no `∀` and reduces to
a sort that is zero wherever the guard sort is. -/
def rowOk (wh : Val → Option Val) (inf : Val → Option Val) (g : Level) (dom : Val) :
    Option Bool :=
  match inf dom with
  | some t =>
    if t.neverPi = true then
      match wh t with
      | some (.sort u) => some (Level.zeroWhereZero g u)
      | _ => none
    else none
  | none => none

/-- All rows, left to right; an error propagates, a row that fails answers `false`. -/
def rowsOk (wh : Val → Option Val) (inf : Val → Option Val) (g : Level) :
    List (Nat × Val) → Option Bool
  | [] => some true
  | p :: rest =>
    match rowOk wh inf g p.2 with
    | some true => rowsOk wh inf g rest
    | r => r

theorem rowOk_sound {env : Env} (m : EnvModel V env) {wh : Val → Option Val}
    {inf : Val → Option Val} (hwh : RedFn m d wh) (hinf : IoFn m d inf) {g : Level} {dom : Val}
    (hdom : dom.GoodAt env d) (h : rowOk wh inf g dom = some true) (φ : Name → Nat) :
    ∃ (t : Expr) (u : Level), InferSemIO m.M φ d dom.rb t ∧ RedSem m.M φ d t (.sort u) ∧
      Rules.Red env d t (.sort u) ∧ Level.zeroWhereZero g u = true := by
  unfold rowOk at h
  split at h
  · rename_i t ht
    obtain ⟨hrow, htG⟩ := hinf dom _ hdom ht
    split at h
    · rename_i hnp
      split at h
      · rename_i u hw
        have hz : Level.zeroWhereZero g u = true := Option.some.inj h
        obtain ⟨hred, -⟩ := hwh t _ htG hw
        exact ⟨.sort u, u, InferSemIO.red (hrow φ) (hred φ) (Val.neverPi_rb hnp),
          Red.refl_sound, .refl, hz⟩
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h

theorem rowsOk_sound {env : Env} (m : EnvModel V env) {wh : Val → Option Val}
    {inf : Val → Option Val} (hwh : ∀ d, RedFn m d wh) (hinf : ∀ d, IoFn m d inf) {g : Level}
    (φ : Name → Nat) : ∀ (rows : List (Nat × Val)), (∀ p ∈ rows, p.2.GoodAt env p.1) →
    rowsOk wh inf g rows = some true → GuardRowsSem (env := env) m.M φ g (rowsRb rows)
  | [], _, _ => GuardRows.nil_sound
  | p :: rest, hG, h => by
    rw [rowsOk] at h
    split at h
    · rename_i hp
      obtain ⟨t, u, h1, h2, h3, h4⟩ :=
        rowOk_sound m (hwh p.1) (hinf p.1) (hG p (List.mem_cons_self ..)) hp φ
      exact GuardRows.row_sound h1 h2 h3 h4
        (rowsOk_sound m hwh hinf φ rest (fun q hq => hG q (List.mem_cons_of_mem _ hq)) h)
    · rename_i hne
      exact absurd h (hne ·)

/-- **The rows of `check_proj_guard`**: the constructor's type under the use's levels, its
parameters opened, the fields stepped, every row a proposition where the guard sort is zero. -/
def guardRows (env : Env) (wh : Val → Option Val) (inf : Val → Option Val) (entry : ProjEntry)
    (us : List Level) (g : Level) : Option Bool :=
  match env.find? entry.ctor with
  | some ci =>
    if us.length = ci.toConstantVal.levelParams.length then
      match eval ci.toConstantVal.type (Frame.root (Inst.mk' ci.toConstantVal.levelParams us)) with
      | some ct =>
        match openParamsM entry.numParams 0 ct with
        | some r =>
          match guardRowsM entry.idx entry.numParams r with
          | some rows => rowsOk wh inf g rows
          | none => none
        | none => none
      | none => none
    else none
  | none => none

theorem guardRows_fn {env : Env} (m : EnvModel V env) {wh : Val → Option Val}
    {inf : Val → Option Val} (hwh : ∀ d, RedFn m d wh) (hinf : ∀ d, IoFn m d inf) :
    RowsFn m (guardRows env wh inf) := by
  intro entry us g h
  unfold guardRows at h
  split at h
  · rename_i ci hf
    split at h
    · rename_i hus
      split at h
      · rename_i ct hct
        obtain ⟨htF, -, htres, hcl, -, -⟩ := m.wf.consts _ (Env.find?_mem hf)
        obtain ⟨hrb, hG⟩ := eval_good (d := 0)
          (fr := Frame.root (Inst.mk' ci.toConstantVal.levelParams us))
          ⟨trivial, Covers.of_closed hcl _⟩ htres htF trivial trivial hct
        have hrb' : ct.rb = ci.toConstantVal.type.instantiateLevelParams
            ci.toConstantVal.levelParams us := by
          rw [hrb]
          show clos ci.toConstantVal.type (Inst.mk' ci.toConstantVal.levelParams us) (rbs []) = _
          rw [clos, rbs, Expr.instantiateList_nil, Inst.mk'_inst _ hus]
        split at h
        · rename_i r hr
          obtain ⟨hrG, fvs, hop⟩ := openParamsM_sound _ 0 ct r hG hr
          rw [Nat.zero_add] at hrG
          split at h
          · rename_i rows hrows
            obtain ⟨⟨rs, hgo, hsub⟩, hgood⟩ := guardRowsM_sound _ _ r rows hrG hrows
            refine ⟨rs, ?_, fun φ p hp => rowsOk_sound m hwh hinf φ rows hgood h p (hsub p hp)⟩
            unfold projGuardRows
            rw [hf]
            simp only []
            rw [← hrb', hop]
            exact hgo
          · exact nomatch h
        · exact nomatch h
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h

/-! ## The type of a projection -/

/-- **`infer_proj`.** -/
def inferProj (env : Env) (wh : Val → Option Val) (inf : Val → Option TVal)
    (guard : ProjEntry → List Level → Option Bool) (s : Name) (i : Nat) (subj : Val) :
    Option TVal :=
  match inf subj with
  | some (.val tp) =>
    match wh tp with
    | some te =>
      match te.headArgs with
      | (.const sn us, targs) =>
        match env.findProj? s i with
        | some entry =>
          if sn = s ∧ targs.length = entry.numParams ∧ us.length = entry.levelParams.length then
            match guard entry us with
            | some true =>
              (eval entry.body (trimFor entry.body
                ⟨Inst.mk' entry.levelParams us, subj :: targs.reverse⟩)).map .val
            | _ => none
          else none
        | none => none
      | _ => none
    | none => none
  | _ => none

theorem inferProj_sound {env : Env} (m : EnvModel V env) {wh : Val → Option Val}
    {inf : Val → Option TVal} {guard : ProjEntry → List Level → Option Bool}
    (hwh : RedFn m d wh) (hinf : InfFn m d inf)
    (hguard : ∀ entry us, guard entry us = some true → ∀ φ, ProjGuardSem env m.M φ entry us)
    {s : Name} {i : Nat} {subj : Val} {T : TVal} (hv : (Val.proj s i subj).GoodAt env d)
    (h : inferProj env wh inf guard s i subj = some T) :
    TClaim m.M d (Val.proj s i subj).rb T ∧ T.GoodAt env d := by
  have hsubj := proj_good_inv hv
  unfold inferProj at h
  split at h
  · rename_i tp htp
    obtain ⟨hrow, htpG⟩ := hinf subj _ hsubj htp
    split at h
    · rename_i te hte
      obtain ⟨hred, hteG⟩ := hwh tp te htpG hte
      split at h
      · rename_i sn us targs hha
        obtain ⟨-, htargs⟩ := Val.headArgs_good hteG hha
        have hterb : te.rb = Expr.mkAppN (.const sn us) (rbs targs) := Val.rb_of_headArgs hha
        split at h
        · rename_i entry hent
          split at h
          · rename_i hc
            obtain ⟨rfl, hlen, hus⟩ := hc
            split at h
            · rename_i hg
              rw [Option.map_eq_some_iff] at h
              obtain ⟨t, ht, rfl⟩ := h
              obtain ⟨hbF, -, hbres, hbcl⟩ := projEntry_body_wf m.wf hent
              have hall : Goods env d (subj :: targs.reverse) := Goods.cons hsubj htargs.reverse
              obtain ⟨hrb, hG⟩ := evalTrim_good
                (fr := ⟨Inst.mk' entry.levelParams us, subj :: targs.reverse⟩)
                ⟨hall.wfs, Covers.of_bounded hbcl (by simp [hlen]) hall.nd⟩ hbres hbF
                hall.ress hall.belows ht
              refine ⟨?_, hG⟩
              have hrb' : t.rb = entry.typeAt us te.rb.getAppArgs subj.rb := by
                rw [hrb, hterb, getAppArgs_const_spine]
                show clos entry.body (Inst.mk' entry.levelParams us)
                  (rbs (subj :: targs.reverse)) = _
                rw [clos, Inst.mk'_inst _ hus, rbs, rbs_reverse]
                rfl
              show InferAt m.M d (Val.proj sn i subj).rb t.rb
              rw [hrb', Val.rb]
              exact fun φ => Infer.proj_soundFull m (hrow φ) (hred φ)
                (by rw [hterb, getAppFn_const_spine]) hent
                (by rw [hterb, getAppArgs_const_spine, rbs_length]; exact hlen) hus
                (hguard entry us hg φ)
            · exact nomatch h
          · exact nomatch h
        · exact nomatch h
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h

end NM
