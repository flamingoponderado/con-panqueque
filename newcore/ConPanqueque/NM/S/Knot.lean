import ConPanqueque.NM.S.Infer
import ConPanqueque.NM.FastClass

/-!
# NM/S/Knot: the stateful oracle's fields and the knot by fuel level

The stateful counterparts of `NM/Knot.lean`: `case3S`, `isProofS` (memo `prf`, and the
cheap-grade FILTER of the prototype: a value whose cheap type is not a proposition is answered
`false` without the full rows; a `false` has no claim, so the filter needs no soundness, only
that it keeps the invariant), `majorIsProofS`, `checkValS`, `stepOracleS`, `oracleAtS` and
`oracleAtS_sound`: only conversion is left abstract.

A difference from the memo-free `case3M`: an error of the family-type walk is an error (the
memo-free machine answered "certificates needed"); the state monad does not catch errors.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V]

/-- **`iota_case3`**, stateful.  Where the walk does not reach a sort the answer is `true`
(the certificates run), as in the program and in `case3M` (until the sixteenth unit of L2 the
walk failed there). -/
def case3S {σ : Type} (env : Env) (wh : Val → M σ Val) (isK : Bool) (T : Name)
    (us : List Level) : M σ Bool :=
  if case3Static env isK T us = false then pure false
  else
    match ctorFamily env.find? T with
    | some (cvT, caps) =>
      if cvT.levelParams.length = us.length ∧ formerResSort cvT.type = none then
        match eval cvT.type (Frame.root (Inst.mk' cvT.levelParams us)) with
        | none => M.fail
        | some t =>
          formerSortOS wh (caps.nparams + caps.nIdx) t >>= fun r =>
            match r with
            | some s => pure (!(Level.zeronessOf s).isNever)
            | none => pure true
      else pure true
    | none => pure true

theorem case3S_sound {σ : Type} {env : Env} (m : EnvModel V env) {I : σ → Prop}
    {wh : Val → M σ Val} (hwh : ∀ d, RedFnS m d I wh) (isK : Bool) (T : Name)
    (us : List Level) :
    Triple I (case3S env wh isK T us) fun r => r = false →
      ∀ {cj : Name} {cvj : ConstantVal} {cnP cnF : Nat},
        env.find? cj = some (.ctorInfo cvj cnP cnF T) →
        ∀ φ, IotaCaseSem env m.M φ isK cvj us false := by
  unfold case3S
  split
  · rename_i hs
    exact Triple.pure fun _ _ _ _ _ hctor φ => case3Static_sound m hctor hs φ
  · split
    · rename_i cvT caps hfam
      split
      · rename_i hc
        split
        · exact Triple.fail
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
          refine Triple.bind (formerSortOS_sound m hwh _ 0 t hG) fun r hsem => ?_
          cases r with
          | none => exact Triple.pure fun h => nomatch h
          | some s =>
            refine Triple.pure fun h cj cvj cnP cnF hctor φ => ?_
            cases isK with
            | true => exact IotaCase.k_sound
            | false =>
              obtain ⟨us₀, hh⟩ := m.wf.ctorHead hctor
              have hnv : (Level.zeronessOf s).isNever = true := by simpa using h
              have hsem' := hsem s rfl φ
              rw [hrb'] at hsem'
              exact IotaCase.walk_sound m (by rw [ctorTypeFamilyS_eq hh]; exact hfam) hc.1 hc.2
                hsem' hnv
      · exact Triple.pure fun h => nomatch h
    · exact Triple.pure fun h => nomatch h

section Machine
variable (P : Policy) (O : OracleS St) (env : Env)

/-- The full rows of `is_proof`. -/
def isProofFullS (n : Nat) (v : Val) : M St Bool :=
  inferS P O env n v >>= fun T =>
    match T with
    | .lamTy .. => pure false
    | .val t =>
      inferS P O env n t >>= fun T2 =>
        match T2 with
        | .lamTy .. => pure false
        | .val tt =>
          whnfS P O env n tt >>= fun w =>
            match w with
            | .sort u => pure u.isAlwaysZero
            | _ => pure false

/-- The cheap-grade filter of `is_proof`: `false` = certainly answered "no" (no claim).  The
subject is first reduced by the cheap `whnf_core` (repair F1: a β-redex whose reduct is a
λ-closure is answered "no", not an error). -/
def isProofFilterS (n : Nat) (v : Val) : M St Bool :=
  if v.isLam then pure false
  else
    whnfCoreS P O env n true v >>= fun r =>
      if r.isLam then pure false
      else
        inferIOS P O env n r >>= fun t =>
          inferIOS P O env n t >>= fun tt =>
            whnfS P O env n tt >>= fun w =>
              match w with
              | .sort u => pure u.isAlwaysZero
              | _ => pure false

/-- **`is_proof`**: the stored-data reader as the program computes it (`fastV` of
`NM/FastClass`: `fast_class`, both answers, before the memo), then memo `prf`, the cheap
filter, the full rows.  (Until the fifteenth unit of L2 the reader here was `readProof2`,
con-leche's reader on the readback, which answers on more values than the program's.) -/
def isProofS (n : Nat) (v : Val) : M St Bool :=
  match fastV env v with
  | some r => pure r
  | none =>
    memo (getPrf v) (putPrf P v)
      (isProofFilterS P O env n v >>= fun f =>
        match f with
        | false => pure false
        | true => isProofFullS P O env n v)

/-- **`major_is_proof`** (control only). -/
def majorIsProofS (n : Nat) (c : Name) (v : Val) : M St Bool :=
  if recNeverZero env c then pure false else isProofS P O env n v

/-- The full-grade check of a value against a type: infer, then compare. -/
def checkValS (n : Nat) (a A : Val) : M St Bool :=
  inferS P O env n a >>= fun Ta => checkS P O env (n + 1) a Ta A

/-- **The stateful oracle one level up.** -/
def stepOracleS (cv : Val → Val → M St Bool) (n : Nat) : OracleS St where
  conv := cv
  check := checkValS P O env n
  inferIO := inferIOS P O env n
  isProof := isProofS P O env n
  case3 := case3S env (whnfS P O env n)
  majorIsProof := majorIsProofS P O env n

end Machine

variable {P : Policy} {O : OracleS St} {env : Env}

theorem isProofS_sound (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    (hO : ∀ d, O.Sound m d (St.Inv env m.M)) {n d : Nat} {v : Val} (hv : v.GoodAt env d) :
    Triple (St.Inv env m.M) (isProofS P O env n v) fun r => r = true → PtAt m.M d v.rb := by
  unfold isProofS
  split
  · rename_i r hr
    exact Triple.pure fun h => fastV_pt m hv (h ▸ hr)
  have hwh := fun d => (machineS_sound (P := P) m hin hO n d).2.2
  have hinf := (inferCheckS_sound (P := P) m hin hO n).1
  have hio := fun d => inferIOS_sound (P := P) m hin hO n d
  refine memo_spec (Row := PrfRowS env m.M v) (Pd := fun d => v.GoodAt env d)
    (Q := fun d r => r = true → PtAt m.M d v.rb) (getPrf_spec v)
    (fun r hr => putPrf_spec hr) (fun r hr d hd ht => (hr ht).2 d hd.below)
    (fun r hr ht => ⟨hv.toGood, fun d hb => hr d ⟨hv.toGood, hb⟩ ht⟩) (fun d hv => ?_) hv
  have hfilter : Triple (St.Inv env m.M) (isProofFilterS P O env n v) fun _ => True := by
    unfold isProofFilterS
    split
    · exact Triple.pure trivial
    · refine Triple.bind ((machineS_sound (P := P) m hin hO n d).2.1 true v hv) fun r ⟨_, hr⟩ => ?_
      split
      · exact Triple.pure trivial
      · refine Triple.bind (hio d r hr) fun t ⟨_, h2⟩ => ?_
        refine Triple.bind (hio d t h2) fun tt ⟨_, h4⟩ => ?_
        refine Triple.bind (hwh d tt h4) fun w _ => ?_
        split <;> exact Triple.pure trivial
  refine Triple.bind hfilter fun f _ => ?_
  split
  · exact Triple.pure fun h => nomatch h
  unfold isProofFullS
  refine Triple.bind (hinf d v hv) fun T hT => ?_
  split
  · exact Triple.pure fun h => nomatch h
  · rename_i t
    obtain ⟨h1, h1G⟩ := hT
    refine Triple.bind (hinf d t h1G) fun T2 hT2 => ?_
    split
    · exact Triple.pure fun h => nomatch h
    · rename_i tt
      obtain ⟨h2, h2G⟩ := hT2
      refine Triple.bind (hwh d tt h2G) fun w hw => ?_
      split
      · rename_i u
        obtain ⟨h3, -⟩ := hw
        exact Triple.pure fun h => PtAt.of_full h1 h2 h3 (Level.isAlwaysZero_iff.mp h)
      · exact Triple.pure fun h => nomatch h

/-- **The stateful oracle one level up is sound at every depth.** -/
theorem stepOracleS_sound (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    (hO : ∀ d, O.Sound m d (St.Inv env m.M)) {cv : Val → Val → M St Bool}
    (hcv : ∀ d, ConvFnS m d (St.Inv env m.M) cv) (n d : Nat) :
    (stepOracleS P O env cv n).Sound m d (St.Inv env m.M) where
  conv := fun ha hb => hcv d _ _ ha hb
  check := fun {a A} ha hA => by
    show Triple _ (checkValS P O env n a A) _
    unfold checkValS
    refine Triple.bind ((inferCheckS_sound m hin hO n).1 d a ha) fun Ta ⟨h1, h2⟩ => ?_
    exact (inferCheckS_sound m hin hO (n + 1)).2 d a Ta A ha hA h1 h2
  inferIO := fun {v} hv => inferIOS_sound m hin hO n d v hv
  isProof := fun hv => isProofS_sound m hin hO hv
  case3 := fun isK T us =>
    case3S_sound m (fun d => (machineS_sound m hin hO n d).2.2) isK T us
  majorIsProof := fun {c v} hv => by
    show Triple _ (majorIsProofS P O env n c v) _
    unfold majorIsProofS
    split
    · exact Triple.pure trivial
    · exact (isProofS_sound m hin hO hv).mono fun _ _ => trivial

/-- The stateful oracle that answers nothing (fuel level `0`). -/
def OracleS.none : OracleS St where
  conv := fun _ _ => M.fail
  check := fun _ _ => M.fail
  inferIO := fun _ => M.fail
  isProof := fun _ => M.fail
  case3 := fun _ _ _ => M.fail
  majorIsProof := fun _ _ => M.fail

theorem OracleS.none_sound (m : EnvModel V env) (d : Nat) (I : St → Prop) :
    OracleS.none.Sound m d I where
  conv := fun _ _ => Triple.fail
  check := fun _ _ => Triple.fail
  inferIO := fun _ => Triple.fail
  isProof := fun _ => Triple.fail
  case3 := fun _ _ _ => Triple.fail
  majorIsProof := fun _ => Triple.fail

/-- **The stateful oracle at fuel level `k`**, for a conversion `cv k O` over the oracle of
the level below. -/
def oracleAtS (P : Policy) (env : Env) (cv : Nat → OracleS St → Val → Val → M St Bool) :
    Nat → OracleS St
  | 0 => OracleS.none
  | k + 1 => stepOracleS P (oracleAtS P env cv k) env (cv k (oracleAtS P env cv k)) k

theorem oracleAtS_sound (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    {cv : Nat → OracleS St → Val → Val → M St Bool}
    (hcv : ∀ k O, (∀ d, O.Sound m d (St.Inv env m.M)) →
      ∀ d, ConvFnS m d (St.Inv env m.M) (cv k O)) :
    ∀ k d, (oracleAtS P env cv k).Sound m d (St.Inv env m.M)
  | 0, d => OracleS.none_sound m d _
  | k + 1, d =>
    stepOracleS_sound m hin (fun d => oracleAtS_sound m hin hcv k d)
      (hcv k _ fun d => oracleAtS_sound m hin hcv k d) k d

end NM

#print axioms NM.oracleAtS_sound
