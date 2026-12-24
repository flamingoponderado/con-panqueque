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

/-- No row is shown (placeholder for the walk of the constructor's fields). -/
def noRows : ProjEntry → List Level → Level → Option Bool := fun _ _ _ => some false

theorem noRows_fn {env : Env} (m : EnvModel V env) : RowsFn m noRows :=
  fun _ _ _ h => by simp [noRows] at h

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
