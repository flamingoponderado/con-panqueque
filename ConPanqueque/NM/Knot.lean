import ConPanqueque.NM.Infer

/-!
# NM/Knot: the oracle's fields from the concrete inference

After this module the only abstract operation of the machine is conversion.

* `formerSortM` — the walk of a type value to its sort under fresh variables
  (`former_sort_walk`), with `formerSortM_sound` (`FormerSort.sort_sound`, `pi_sound`).
* `case3M` — `iota_case3`: the static part (`case3Static`), then the walk at a family whose
  type does not show its sort; `case3M_sound` (`IotaCase.walk_sound`).
* `isProofM` — `is_proof` by full rows: the subject's type, the type's type, a sort that is
  zero at every level valuation (`PtAt.of_full`).
* `majorIsProofM` — `major_is_proof` (no claim).
* `stepOracle O env cv n` — the oracle one level up: conversion `cv`, everything else from
  `inferM O env n` and `whnfM O env n`; `stepOracle_sound`: sound at every depth if `O` is and
  `cv` is.  The knot of PROOF-ARCH §10 is `oracleAt (k+1) = stepOracle (oracleAt k) env
  (convAt k) k`.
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

/-! ## `iota_case3` -/

/-- **`iota_case3`**: `false` (no certificate) by the static facts, else by the walk of a
family whose stored type does not show its sort, when the sort reached is never zero. -/
def case3M (env : Env) (wh : Val → Option Val) (isK : Bool) (T : Name) (us : List Level) :
    Option Bool :=
  if case3Static env isK T us = false then some false
  else
    match ctorFamily env.find? T with
    | some (cvT, caps) =>
      if cvT.levelParams.length = us.length ∧ formerResSort cvT.type = none then
        match eval cvT.type (Frame.root (Inst.mk' cvT.levelParams us)) with
        | none => none
        | some t =>
          match formerSortM wh (caps.nparams + caps.nIdx) t with
          | none => some true
          | some s => some (!(Level.zeronessOf s).isNever)
      else some true
    | none => some true

theorem case3M_sound {env : Env} (m : EnvModel V env) {wh : Val → Option Val}
    (hwh : ∀ d, RedFn m d wh) {isK : Bool} {cj T : Name} {us : List Level} {cvj : ConstantVal}
    {cnP cnF : Nat} (hctor : env.find? cj = some (.ctorInfo cvj cnP cnF T))
    (h : case3M env wh isK T us = some false) (φ : Name → Nat) :
    IotaCaseSem env m.M φ isK cvj us false := by
  unfold case3M at h
  split at h
  · rename_i hs
    exact case3Static_sound m hctor hs φ
  · cases isK with
    | true => exact IotaCase.k_sound
    | false =>
      obtain ⟨us₀, hh⟩ := m.wf.ctorHead hctor
      split at h
      · rename_i cvT caps hfam
        split at h
        · rename_i hc
          split at h
          · exact nomatch h
          · rename_i t ht
            have hT : env.find? T = some (.indInfo cvT caps) := by
              unfold ctorFamily at hfam
              split at hfam
              · rename_i cvT' caps' hf
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hfam)
                exact hf
              · exact nomatch hfam
            obtain ⟨htF, -, htres, hcl, -, -⟩ := m.wf.consts _ (Env.find?_mem hT)
            obtain ⟨hrb, hG⟩ := eval_good (d := 0)
              (fr := Frame.root (Inst.mk' cvT.levelParams us))
              ⟨trivial, Covers.of_closed hcl _⟩ htres htF trivial trivial ht
            have hrb' : t.rb = cvT.type.instantiateLevelParams cvT.levelParams us := by
              rw [hrb]
              show clos cvT.type (Inst.mk' cvT.levelParams us) (rbs []) = _
              rw [clos, rbs, Expr.instantiateList_nil, Inst.mk'_inst _ hc.1.symm]
            split at h
            · exact nomatch h
            · rename_i s hs
              have hnv : (Level.zeronessOf s).isNever = true := by
                have := Option.some.inj h
                simpa using this
              have hsem := formerSortM_sound m hwh _ 0 t s hG hs φ
              rw [hrb'] at hsem
              exact IotaCase.walk_sound m (by rw [ctorTypeFamilyS_eq hh]; exact hfam) hc.1 hc.2
                hsem hnv
        · exact nomatch h
      · exact nomatch h

/-! ## `is_proof` -/

section Machine
variable (O : Oracle) (env : Env)

/-- **`is_proof`, by full rows**: the subject's type value, that type's type value, which
reduces to a sort that is zero at every level valuation.  A λ-closure is answered `false` (no
claim). -/
def isProofM (n : Nat) (v : Val) : Option Bool :=
  match inferM O env n v with
  | none => none
  | some (.lamTy ..) => some false
  | some (.val t) =>
    match inferM O env n t with
    | none => none
    | some (.lamTy ..) => some false
    | some (.val tt) =>
      match whnfM O env n tt with
      | none => none
      | some (.sort w) => some w.isAlwaysZero
      | some _ => some false

/-- A recursor whose first rule's family is recorded as never zero has no proof major. -/
def recNeverZero (c : Name) : Bool :=
  match env.find? c with
  | some (.recInfo _ _ _ _ rules) => rulesNeverZero env.find? rules
  | _ => false

/-- **`major_is_proof`** (control only). -/
def majorIsProofM (n : Nat) (c : Name) (v : Val) : Option Bool :=
  if recNeverZero env c then some false else isProofM O env n v

/-- The full-grade check of a value against a type: infer, then compare. -/
def checkValM (n : Nat) (a A : Val) : Option Bool :=
  match inferM O env n a with
  | none => none
  | some Ta => checkM O env (n + 1) a Ta A

/-- The type VALUE of a value, where it has one (`none` at a λ-closure). -/
def inferValM (n : Nat) (v : Val) : Option Val :=
  match inferM O env n v with
  | some (.val t) => some t
  | _ => none

/-- **The oracle one level up**: conversion `cv`, the rest from inference and weak-head
reduction over `O` at fuel `n`. -/
def stepOracle (cv : Val → Val → Option Bool) (n : Nat) : Oracle where
  conv := cv
  check := checkValM O env n
  inferIO := inferValM O env n
  isProof := isProofM O env n
  case3 := case3M env (whnfM O env n)
  majorIsProof := majorIsProofM O env n

end Machine

theorem isProofM_sound {O : Oracle} {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    (hO : ∀ d, O.Sound m d) {n : Nat} {v : Val} (hv : v.GoodAt env d)
    (h : isProofM O env n v = some true) : PtAt m.M d v.rb := by
  unfold isProofM at h
  split at h
  · exact nomatch h
  · exact nomatch h
  · rename_i t ht
    obtain ⟨h1, h1G⟩ := inferM_sound m hin hO hv ht
    split at h
    · exact nomatch h
    · exact nomatch h
    · rename_i tt htt
      obtain ⟨h2, h2G⟩ := inferM_sound m hin hO (T := .val tt) h1G htt
      split at h
      · exact nomatch h
      · rename_i w hw
        obtain ⟨h3, -⟩ := whnf_sound m hin (hO d) h2G hw
        exact PtAt.of_full h1 h2 h3 (Level.isAlwaysZero_iff.mp (Option.some.inj h))
      · exact nomatch h

/-- **The oracle one level up is sound at every depth**, if the oracle below is and the
conversion is. -/
theorem stepOracle_sound {O : Oracle} {env : Env} (m : EnvModel V env)
    (hin : ∀ φ, RulesInputs m φ) (hO : ∀ d, O.Sound m d) {cv : Val → Val → Option Bool}
    (hcv : ∀ d, ConvFn m d cv) (n d : Nat) : (stepOracle O env cv n).Sound m d where
  conv := fun ha hb h => hcv d _ _ ha hb h
  check := fun {a A} ha hA h => by
    simp only [stepOracle, checkValM] at h
    split at h
    · exact nomatch h
    · rename_i Ta hTa
      obtain ⟨h1, h2⟩ := inferM_sound m hin hO ha hTa
      exact (infer_check_sound m hin hO (n + 1)).2 d a Ta A ha hA h1 h2 h
  inferIO := fun {v t} hv h => by
    simp only [stepOracle, inferValM] at h
    split at h
    · rename_i t' ht
      obtain rfl := Option.some.inj h
      obtain ⟨h1, h2⟩ := inferM_sound m hin hO hv ht
      exact ⟨InferAt.toIO h1, h2⟩
    · exact nomatch h
  isProof := fun hv h => isProofM_sound m hin hO hv h
  case3 := fun hctor h φ =>
    case3M_sound m (fun d x y hx hxy => whnf_sound m hin (hO d) hx hxy) hctor h φ

/-! ## The knot, conversion left open -/

/-- The oracle that answers nothing (fuel level `0`). -/
def Oracle.none : Oracle where
  conv := fun _ _ => Option.none
  check := fun _ _ => Option.none
  inferIO := fun _ => Option.none
  isProof := fun _ => Option.none
  case3 := fun _ _ _ => Option.none
  majorIsProof := fun _ _ => Option.none

theorem Oracle.none_sound {env : Env} (m : EnvModel V env) (d : Nat) : Oracle.none.Sound m d where
  conv := fun _ _ h => nomatch h
  check := fun _ _ h => nomatch h
  inferIO := fun _ h => nomatch h
  isProof := fun _ h => nomatch h
  case3 := fun _ h => nomatch h

/-- **The oracle at fuel level `k`**, for a conversion `cv k O` defined over the oracle `O` of
the level below (unit 4 supplies it). -/
def oracleAt (env : Env) (cv : Nat → Oracle → Val → Val → Option Bool) : Nat → Oracle
  | 0 => Oracle.none
  | k + 1 => stepOracle (oracleAt env cv k) env (cv k (oracleAt env cv k)) k

/-- **The knot is tied by fuel level and for all depths**: if conversion over a sound oracle is
sound, every level's oracle is sound at every depth. -/
theorem oracleAt_sound {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    {cv : Nat → Oracle → Val → Val → Option Bool}
    (hcv : ∀ k O, (∀ d, O.Sound m d) → ∀ d, ConvFn m d (cv k O)) :
    ∀ k d, (oracleAt env cv k).Sound m d
  | 0, d => Oracle.none_sound m d
  | k + 1, d =>
    stepOracle_sound m hin (fun d => oracleAt_sound m hin hcv k d)
      (hcv k _ fun d => oracleAt_sound m hin hcv k d) k d

/-! ## Top-level entries (closed nodes) -/

/-- **The type of a closed term** (`MachineSound.inferTop`), where it is a value. -/
theorem inferTop_sound {O : Oracle} {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    (hO : ∀ d, O.Sound m d) {n : Nat} {e : Expr} {v t : Val}
    (hcl : e.looseBVarsBounded 0 = true) (hF : e.hasFvar = false)
    (hr : e.constsResolve env = true) (hv : eval e (Frame.root Inst.id) = some v)
    (h : inferM O env n v = some (.val t)) :
    (∀ φ d, InferSemFull m.M φ d e t.rb) ∧ ∀ d, t.GoodAt env d := by
  refine ⟨fun φ d => ?_, fun d => ?_⟩
  · obtain ⟨h1, h2⟩ := evalClosed_good (d := d) hcl hr hF hv
    have := (inferM_sound m hin hO h2 h).1 φ
    rwa [h1] at this
  · obtain ⟨-, h2⟩ := evalClosed_good (d := d) hcl hr hF hv
    exact (inferM_sound m hin hO h2 h).2

/-- **The sort of a type value** (`MachineSound.ensureSort`). -/
theorem ensureSortTop_sound {O : Oracle} {env : Env} (m : EnvModel V env)
    (hin : ∀ φ, RulesInputs m φ) (hO : ∀ d, O.Sound m d) {n : Nat} {t : Val} {u : Level}
    (ht : ∀ d, t.GoodAt env d) (h : whnfM O env n t = some (.sort u)) :
    ∀ φ d, RedSem m.M φ d t.rb (.sort u) :=
  fun φ d => (whnf_sound m hin (hO d) (ht d) h).1 φ

/-- **A closed term checks against a type value**: the form in which the record driver uses
the value of a definition or theorem (its type may be that of a λ-closure, so there is no
`inferTop` row for it; PROOF-ARCH §13). -/
theorem checkTop_sound {O : Oracle} {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    (hO : ∀ d, O.Sound m d) {n : Nat} {e : Expr} {v T : Val}
    (hcl : e.looseBVarsBounded 0 = true) (hF : e.hasFvar = false)
    (hr : e.constsResolve env = true) (hv : eval e (Frame.root Inst.id) = some v)
    (hT : ∀ d, T.GoodAt env d) (h : checkValM O env n v T = some true) :
    ∀ φ d, ChkSem m.M φ d e T.rb := by
  intro φ d
  obtain ⟨h1, h2⟩ := evalClosed_good (d := d) hcl hr hF hv
  have := ((stepOracle_sound m hin hO (cv := fun _ _ => Option.none)
    (fun _ _ _ _ _ h => nomatch h) n d).check h2 (hT d) h) φ
  rwa [h1] at this

end NM

#print axioms NM.stepOracle_sound
#print axioms NM.oracleAt_sound
#print axioms NM.checkTop_sound
