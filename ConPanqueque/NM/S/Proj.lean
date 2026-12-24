import ConPanqueque.NM.S.Kit

/-!
# NM/S/Proj: the walk to a sort, the projection guard, the type of a projection, stateful

`formerSortM`, `projGuardM`, `valOf`, `rowOk`, `rowsOk`, `guardRows`, `inferProj` of
`NM/Proj.lean` with their function arguments stateful.  The walks that call no function
(`openParamsM`, `guardRowsM`) and the lemmas are reused.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V] {σ : Type} {d : Nat}

/-! ## The walk to a sort -/

/-- `former_sort_walk` (`formerSortM`), stateful. -/
def formerSortS (wh : Val → M σ Val) : Nat → Val → M σ Level
  | 0, t => do
    let w ← wh t
    match w with
    | .sort s => pure s
    | _ => M.fail
  | n + 1, t => do
    let w ← wh t
    match w with
    | .pi ty b inst slots =>
      match eval ty ⟨inst, slots⟩ with
      | some dom =>
        match eval b (trimFor b ⟨inst, fresh (vds slots) dom :: slots⟩) with
        | some cod => formerSortS wh n cod
        | none => M.fail
      | none => M.fail
    | _ => M.fail

theorem formerSortS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop} {wh : Val → M σ Val}
    (hwh : ∀ d, RedFnS m d I wh) : ∀ (n d : Nat) (t : Val), t.GoodAt env d →
    Triple I (formerSortS wh n t) fun s => ∀ φ, FormerSortSem m.M φ d n t.rb s
  | 0, d, t, ht => by
    rw [formerSortS]
    refine Triple.bind (hwh d t ht) fun w hw => ?_
    split
    · rename_i s
      exact Triple.pure fun φ => FormerSort.sort_sound (hw.1 φ)
    · exact Triple.fail
  | n + 1, d, t, ht => by
    rw [formerSortS]
    refine Triple.bind (hwh d t ht) fun w hw => ?_
    split
    · rename_i ty b inst slots
      obtain ⟨hred, hpG⟩ := hw
      have hld : vds slots ≤ d := by
        have := hpG.below.vd_le; rwa [Val.vd] at this
      have hpl : (Val.pi ty b inst slots).GoodAt env (vds slots) := by
        have := hpG.at_vd; rwa [Val.vd] at this
      have hc := Clo.of_pi hpl
      split
      · rename_i dom hdom
        obtain ⟨hd1, hdG⟩ := hc.dom hdom
        split
        · rename_i cod hcod
          obtain ⟨hb1, hbG⟩ := (hc.mono (Nat.le_succ _)).body (fresh_good hdG) hcod
          refine Triple.mono (formerSortS_sound m hwh n _ cod hbG) fun s ih φ => ?_
          have ih := ih φ
          rw [hb1, fresh_rb] at ih
          have hrb : (Val.pi ty b inst slots).rb = .forallE dom.rb
              ((b.instantiateLevelParams inst.ps inst.us).instantiateList (rbs slots) 1) := by
            rw [Val.rb, clos_forallE, hd1]
          have hl : FormerSortSem m.M φ (vds slots) (n + 1) (Val.pi ty b inst slots).rb s := by
            rw [hrb]
            exact FormerSort.pi_sound Red.refl_sound ih
          exact formerSort_red (hred φ) fun hf =>
            hl (frame_lower hf (hpl.below.wscoped _))
        · exact Triple.fail
      · exact Triple.fail
    · exact Triple.fail

/-- **`former_sort_walk` with its answer "no sort reached"** (`0` in the program,
`12_red.pk:556-573`): `none` where a head normal form on the way is not a `∀`, or the last one
is not a sort. -/
def formerSortOS (wh : Val → M σ Val) : Nat → Val → M σ (Option Level)
  | 0, t => do
    let w ← wh t
    match w with
    | .sort s => pure (some s)
    | _ => pure none
  | n + 1, t => do
    let w ← wh t
    match w with
    | .pi ty b inst slots =>
      match eval ty ⟨inst, slots⟩ with
      | some dom =>
        match eval b (trimFor b ⟨inst, fresh (vds slots) dom :: slots⟩) with
        | some cod => formerSortOS wh n cod
        | none => M.fail
      | none => M.fail
    | _ => pure none

theorem formerSortOS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop} {wh : Val → M σ Val}
    (hwh : ∀ d, RedFnS m d I wh) : ∀ (n d : Nat) (t : Val), t.GoodAt env d →
    Triple I (formerSortOS wh n t) fun r => ∀ s, r = some s →
      ∀ φ, FormerSortSem m.M φ d n t.rb s
  | 0, d, t, ht => by
    rw [formerSortOS]
    refine Triple.bind (hwh d t ht) fun w hw => ?_
    split
    · rename_i s
      exact Triple.pure fun s' hs φ => by
        cases hs; exact FormerSort.sort_sound (hw.1 φ)
    · exact Triple.pure fun _ hs => nomatch hs
  | n + 1, d, t, ht => by
    rw [formerSortOS]
    refine Triple.bind (hwh d t ht) fun w hw => ?_
    split
    · rename_i ty b inst slots
      obtain ⟨hred, hpG⟩ := hw
      have hld : vds slots ≤ d := by
        have := hpG.below.vd_le; rwa [Val.vd] at this
      have hpl : (Val.pi ty b inst slots).GoodAt env (vds slots) := by
        have := hpG.at_vd; rwa [Val.vd] at this
      have hc := Clo.of_pi hpl
      split
      · rename_i dom hdom
        obtain ⟨hd1, hdG⟩ := hc.dom hdom
        split
        · rename_i cod hcod
          obtain ⟨hb1, hbG⟩ := (hc.mono (Nat.le_succ _)).body (fresh_good hdG) hcod
          refine Triple.mono (formerSortOS_sound m hwh n _ cod hbG) fun r ih s hs φ => ?_
          have ih := ih s hs φ
          rw [hb1, fresh_rb] at ih
          have hrb : (Val.pi ty b inst slots).rb = .forallE dom.rb
              ((b.instantiateLevelParams inst.ps inst.us).instantiateList (rbs slots) 1) := by
            rw [Val.rb, clos_forallE, hd1]
          have hl : FormerSortSem m.M φ (vds slots) (n + 1) (Val.pi ty b inst slots).rb s := by
            rw [hrb]
            exact FormerSort.pi_sound Red.refl_sound ih
          exact formerSort_red (hred φ) fun hf =>
            hl (frame_lower hf (hpl.below.wscoped _))
        · exact Triple.fail
      · exact Triple.fail
    · exact Triple.pure fun _ hs => nomatch hs

/-! ## The projection guard -/

/-- **`check_proj_guard`** (`projGuardM`), stateful. -/
def projGuardS (env : Env) (wh : Val → M σ Val) (rows : ProjEntry → List Level → Level →
    M σ Bool) (entry : ProjEntry) (us : List Level) : M σ Bool :=
  match env.find? entry.structName with
  | some (.indInfo cvT caps) =>
    match formerResSort cvT.type with
    | some s =>
      if us.length = cvT.levelParams.length then
        if (s.subst cvT.levelParams us).isNeverZero = true then pure true
        else rows entry us (s.subst cvT.levelParams us)
      else M.fail
    | none =>
      if us.length = cvT.levelParams.length then
        match eval cvT.type (Frame.root (Inst.mk' cvT.levelParams us)) with
        | none => M.fail
        | some t => do
          let s ← formerSortS wh (caps.nparams + caps.nIdx) t
          if (Level.zeronessOf s).isNever = true then pure true else rows entry us s
      else M.fail
  | _ => M.fail

theorem projGuardS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop} {wh : Val → M σ Val}
    {rows : ProjEntry → List Level → Level → M σ Bool} (hwh : ∀ d, RedFnS m d I wh)
    (hrows : RowsFnS m I rows) {entry : ProjEntry} {us : List Level} :
    Triple I (projGuardS env wh rows entry us) fun r => r = true →
      ∀ φ, ProjGuardSem env m.M φ entry us := by
  unfold projGuardS
  split
  · rename_i cvT caps hT
    split
    · rename_i s hs
      split
      · split
        · rename_i hnz
          refine Triple.pure fun _ φ => fun _ _ _ _ _ _ _ => .inl ⟨_, _, _, hT, hs, ?_⟩
          cases hz : s.isAlwaysZero with
          | false => rfl
          | true =>
            exact absurd (by rw [Level.eval_subst]; exact Level.isAlwaysZero_iff.mp hz _)
              (Level.isNeverZero_sound φ _ hnz)
        · refine Triple.mono (hrows entry us _) fun r hr h φ => ?_
          obtain ⟨rs, hr, hg⟩ := hr h
          cases hz : s.isAlwaysZero with
          | false => exact fun _ _ _ _ _ _ _ => .inl ⟨_, _, _, hT, hs, hz⟩
          | true =>
            exact fun _ _ _ _ hfC hus _ => .inr (.inl (rowsAt_of_rows m hfC hus hr (hg φ)
              (by rw [Level.eval_subst]; exact Level.isAlwaysZero_iff.mp hz _)))
      · exact Triple.fail
    · rename_i hnone
      split
      · rename_i hlen
        split
        · exact Triple.fail
        · rename_i t ht
          obtain ⟨htF, -, htres, hcl, -, -⟩ := m.wf.consts _ (Env.find?_mem hT)
          obtain ⟨hrb, hG⟩ := eval_good (d := 0)
            (fr := Frame.root (Inst.mk' cvT.levelParams us))
            ⟨trivial, Covers.of_closed hcl _⟩ htres htF trivial trivial ht
          have hrb' : t.rb = cvT.type.instantiateLevelParams cvT.levelParams us := by
            rw [hrb]
            show clos cvT.type (Inst.mk' cvT.levelParams us) (rbs []) = _
            rw [clos, rbs, Expr.instantiateList_nil, Inst.mk'_inst _ hlen]
          refine Triple.bind (formerSortS_sound m hwh _ 0 t hG) fun s hsem => ?_
          rw [hrb'] at hsem
          split
          · rename_i hnv
            exact Triple.pure fun _ φ => fun _ _ _ _ _ _ hl => .inr (.inr ⟨_, _, _, hT,
              formerSort_tower m hT (hl _ _ hT) (hsem φ), .inl (eval_ne_zero_of_isNever hnv φ)⟩)
          · refine Triple.mono (hrows entry us _) fun r hr h φ => ?_
            obtain ⟨rs, hr, hg⟩ := hr h
            exact fun _ _ _ _ hfC hus hl => .inr (.inr ⟨_, _, _, hT,
              formerSort_tower m hT (hl _ _ hT) (hsem φ),
              if hz : Level.eval φ s = 0 then
                .inr (by rw [hz]; exact rowsAt_of_rows m hfC hus hr (hg φ) hz)
              else .inl hz⟩)
      · exact Triple.fail
  · exact Triple.fail

/-! ## The rows of the guard -/

/-- Full inference as an io-grade function (`valOf`), stateful. -/
def valOfS (inf : Val → M σ TVal) (v : Val) : M σ Val := do
  let T ← inf v
  match T with
  | .val t => pure t
  | _ => M.fail

theorem valOfS_io {env : Env} {m : EnvModel V env} {I : σ → Prop} {inf : Val → M σ TVal}
    (hinf : InfFnS m d I inf) : IoFnS m d I (valOfS inf) := by
  intro v hv
  unfold valOfS
  refine Triple.bind (hinf v hv) fun T hT => ?_
  split
  · rename_i t
    obtain ⟨h1, h2⟩ := hT
    exact Triple.pure ⟨InferAt.toIO h1, h2⟩
  · exact Triple.fail

/-- One row (`rowOk`), stateful. -/
def rowOkS (wh : Val → M σ Val) (inf : Val → M σ Val) (g : Level) (dom : Val) : M σ Bool := do
  let t ← inf dom
  if t.neverPi = true then do
    let w ← wh t
    match w with
    | .sort u => pure (Level.zeroWhereZero g u)
    | _ => M.fail
  else M.fail

/-- All rows, left to right (`rowsOk`), stateful. -/
def rowsOkS (wh : Val → M σ Val) (inf : Val → M σ Val) (g : Level) :
    List (Nat × Val) → M σ Bool
  | [] => pure true
  | p :: rest => do
    let r ← rowOkS wh inf g p.2
    match r with
    | true => rowsOkS wh inf g rest
    | false => pure false

theorem rowOkS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop} {wh : Val → M σ Val}
    {inf : Val → M σ Val} (hwh : RedFnS m d I wh) (hinf : IoFnS m d I inf) {g : Level}
    {dom : Val} (hdom : dom.GoodAt env d) :
    Triple I (rowOkS wh inf g dom) fun r => r = true → ∀ φ : Name → Nat,
      ∃ (t : Expr) (u : Level), InferSemIO m.M φ d dom.rb t ∧ RedSem m.M φ d t (.sort u) ∧
        Rules.Red env d t (.sort u) ∧ Level.zeroWhereZero g u = true := by
  unfold rowOkS
  refine Triple.bind (hinf dom hdom) fun t ⟨hrow, htG⟩ => ?_
  split
  · rename_i hnp
    refine Triple.bind (hwh t htG) fun w hw => ?_
    split
    · rename_i u
      obtain ⟨hred, -⟩ := hw
      exact Triple.pure fun hz φ =>
        ⟨.sort u, u, InferSemIO.red (hrow φ) (hred φ) (Val.neverPi_rb hnp),
          Red.refl_sound, .refl, hz⟩
    · exact Triple.fail
  · exact Triple.fail

theorem rowsOkS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop} {wh : Val → M σ Val}
    {inf : Val → M σ Val} (hwh : ∀ d, RedFnS m d I wh) (hinf : ∀ d, IoFnS m d I inf)
    {g : Level} : ∀ (rows : List (Nat × Val)), (∀ p ∈ rows, p.2.GoodAt env p.1) →
    Triple I (rowsOkS wh inf g rows) fun r => r = true →
      ∀ φ : Name → Nat, GuardRowsSem (env := env) m.M φ g (rowsRb rows)
  | [], _ => by
    rw [rowsOkS]
    exact Triple.pure fun _ _ => GuardRows.nil_sound
  | p :: rest, hG => by
    rw [rowsOkS]
    refine Triple.bind (rowOkS_sound m (hwh p.1) (hinf p.1) (hG p (List.mem_cons_self ..)))
      fun r hp => ?_
    split
    · refine Triple.mono
        (rowsOkS_sound m hwh hinf rest (fun q hq => hG q (List.mem_cons_of_mem _ hq)))
        fun r' hrest h φ => ?_
      obtain ⟨t, u, h1, h2, h3, h4⟩ := hp rfl φ
      exact GuardRows.row_sound h1 h2 h3 h4 (hrest h φ)
    · exact Triple.pure fun h => nomatch h

/-- **The rows of `check_proj_guard`** (`guardRows`), stateful. -/
def guardRowsS (env : Env) (wh : Val → M σ Val) (inf : Val → M σ Val) (entry : ProjEntry)
    (us : List Level) (g : Level) : M σ Bool :=
  match env.find? entry.ctor with
  | some ci =>
    if us.length = ci.toConstantVal.levelParams.length then
      match eval ci.toConstantVal.type (Frame.root (Inst.mk' ci.toConstantVal.levelParams us)) with
      | some ct =>
        match openParamsM entry.numParams 0 ct with
        | some r =>
          match guardRowsM entry.idx entry.numParams r with
          | some rows => rowsOkS wh inf g rows
          | none => M.fail
        | none => M.fail
      | none => M.fail
    else M.fail
  | none => M.fail

theorem guardRowsS_fn {env : Env} (m : EnvModel V env) {I : σ → Prop} {wh : Val → M σ Val}
    {inf : Val → M σ Val} (hwh : ∀ d, RedFnS m d I wh) (hinf : ∀ d, IoFnS m d I inf) :
    RowsFnS m I (guardRowsS env wh inf) := by
  intro entry us g
  unfold guardRowsS
  split
  · rename_i ci hf
    split
    · rename_i hus
      split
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
        split
        · rename_i r hr
          obtain ⟨hrG, fvs, hop⟩ := openParamsM_sound _ 0 ct r hG hr
          rw [Nat.zero_add] at hrG
          split
          · rename_i rows hrows
            obtain ⟨⟨rs, hgo, hsub⟩, hgood⟩ := guardRowsM_sound _ _ r rows hrG hrows
            refine Triple.mono (rowsOkS_sound m hwh hinf rows hgood) fun b hb h => ?_
            refine ⟨rs, ?_, fun φ p hp => hb h φ p (hsub p hp)⟩
            unfold projGuardRows
            rw [hf]
            simp only []
            rw [← hrb', hop]
            exact hgo
          · exact Triple.fail
        · exact Triple.fail
      · exact Triple.fail
    · exact Triple.fail
  · exact Triple.fail

/-! ## The type of a projection -/

/-- **The contract of the guard's memo** (`T_GUARD`): around a guard of a stored entry, keyed
by the structure's constant at the levels and the field, it answers `true` only where the
guard's claim holds. -/
def GmFnS {env : Env} (m : EnvModel V env) (I : σ → Prop)
    (gm : Val → Nat → M σ Bool → M σ Bool) : Prop :=
  ∀ (s : Name) (i : Nat) (entry : ProjEntry) (us : List Level) (c : M σ Bool),
    env.findProj? s i = some entry →
    Triple I c (fun r => r = true → ∀ φ, ProjGuardSem env m.M φ entry us) →
    Triple I (gm (.const s us) i c) fun r => r = true → ∀ φ, ProjGuardSem env m.M φ entry us

/-- The guard of `infer_proj` under its memo: the key is the head constant of the subject's
type with its levels, and the field. -/
def memoGuard (env : Env) (gm : Val → Nat → M σ Bool → M σ Bool) (wh : Val → M σ Val)
    (infv : Val → M σ Val) (s : Name) (i : Nat) (entry : ProjEntry) (us : List Level) :
    M σ Bool :=
  gm (.const s us) i (projGuardS env wh (guardRowsS env wh infv) entry us)

theorem memoGuard_sound {env : Env} (m : EnvModel V env) {I : σ → Prop}
    {gm : Val → Nat → M σ Bool → M σ Bool} (hgm : GmFnS m I gm) {wh : Val → M σ Val}
    {infv : Val → M σ Val} (hwh : ∀ d, RedFnS m d I wh) (hinfv : ∀ d, IoFnS m d I infv)
    {s : Name} {i : Nat} (entry : ProjEntry) (us : List Level)
    (hent : env.findProj? s i = some entry) :
    Triple I (memoGuard env gm wh infv s i entry us) fun r => r = true →
      ∀ φ, ProjGuardSem env m.M φ entry us :=
  hgm s i entry us _ hent (projGuardS_sound m hwh (guardRowsS_fn m hwh hinfv))

/-- **`infer_proj`** (`inferProj`), stateful. -/
def inferProjS (env : Env) (wh : Val → M σ Val) (inf : Val → M σ TVal)
    (guard : ProjEntry → List Level → M σ Bool) (s : Name) (i : Nat) (subj : Val) :
    M σ TVal := do
  let T ← inf subj
  match T with
  | .val tp => do
    let te ← wh tp
    match te.headArgs with
    | (.const sn us, targs) =>
      match env.findProj? s i with
      | some entry =>
        if sn = s ∧ targs.length = entry.numParams ∧ us.length = entry.levelParams.length then do
          let g ← guard entry us
          match g with
          | true =>
            match eval entry.body (trimFor entry.body
                ⟨Inst.mk' entry.levelParams us, subj :: targs.reverse⟩) with
            | some t => pure (.val t)
            | none => M.fail
          | false => M.fail
        else M.fail
      | none => M.fail
    | _ => M.fail
  | _ => M.fail

theorem inferProjS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop} {wh : Val → M σ Val}
    {inf : Val → M σ TVal} {guard : ProjEntry → List Level → M σ Bool}
    (hwh : RedFnS m d I wh) {s : Name} {i : Nat}
    (hguard : ∀ entry us, env.findProj? s i = some entry →
      Triple I (guard entry us) fun r => r = true → ∀ φ, ProjGuardSem env m.M φ entry us)
    {subj : Val} (hv : (Val.proj s i subj).GoodAt env d)
    (hinf : Triple I (inf subj) fun T => TClaim m.M d subj.rb T ∧ T.GoodAt env d) :
    Triple I (inferProjS env wh inf guard s i subj) fun T =>
      TClaim m.M d (Val.proj s i subj).rb T ∧ T.GoodAt env d := by
  have hsubj := proj_good_inv hv
  unfold inferProjS
  refine Triple.bind hinf fun T hT => ?_
  split
  · rename_i tp
    obtain ⟨hrow, htpG⟩ := hT
    refine Triple.bind (hwh tp htpG) fun te ⟨hred, hteG⟩ => ?_
    split
    · rename_i sn us targs hha
      obtain ⟨-, htargs⟩ := Val.headArgs_good hteG hha
      have hterb : te.rb = Expr.mkAppN (.const sn us) (rbs targs) := Val.rb_of_headArgs hha
      split
      · rename_i entry hent
        split
        · rename_i hc
          obtain ⟨rfl, hlen, hus⟩ := hc
          refine Triple.bind (hguard entry us hent) fun g hg => ?_
          split
          · split
            · rename_i t ht
              obtain ⟨hbF, -, hbres, hbcl⟩ := projEntry_body_wf m.wf hent
              have hall : Goods env d (subj :: targs.reverse) := Goods.cons hsubj htargs.reverse
              obtain ⟨hrb, hG⟩ := evalTrim_good
                (fr := ⟨Inst.mk' entry.levelParams us, subj :: targs.reverse⟩)
                ⟨hall.wfs, Covers.of_bounded hbcl (by simp [hlen]) hall.nd⟩ hbres hbF
                hall.ress hall.belows ht
              refine Triple.pure ⟨?_, hG⟩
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
                (hg rfl φ)
            · exact Triple.fail
          · exact Triple.fail
        · exact Triple.fail
      · exact Triple.fail
    · exact Triple.fail
  · exact Triple.fail

end NM

#print axioms NM.formerSortS_sound
#print axioms NM.projGuardS_sound
#print axioms NM.guardRowsS_fn
#print axioms NM.inferProjS_sound
