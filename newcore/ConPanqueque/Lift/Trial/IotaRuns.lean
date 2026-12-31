import ConPanqueque.Lift.Trial.IotaParts

/-!
# Trial: the model's `iota2` in pieces

Each way through `iota` gives a run of the model's step.
-/

namespace ConPanqueque.Lift.Stores
open ConPanqueque.Lift.Model
open NM.L2 (FRec AtomOps InstOps Atoms VRec K VOK rowD CEnt RuleEnt Orc6)

variable {ops : AtomOps} {io : InstOps} {O : Nat × Nat → Orc6} {Pm : Nat × Nat → Nat → Nat → K Nat}
  {Ce : Nat × Nat → RuleEnt → Nat → Nat → Nat → Nat → Nat → List Nat → List Nat → K Bool}
  {fs fs1 fs2 fs3 fs4 fs5 fs6 : NM.L2.State} {c ls : Nat} {as : List Nat}

/-- After the certificates. -/
def iEnd (ops : AtomOps) (k : Nat) (e : CEnt) (cnp : Nat) (re : RuleEnt) (i : Nat) (args margs : List Nat) (ok : Bool) : K (Option (Nat × List Nat)) :=
  match ok with
  | false => pure none
  | true =>
    K.lift (NM.L2.frBuild re.body i (args.take e.rp ++ margs.drop cnp)) >>= fun fr =>
      K.hook (NM.L2.eval ops false k re.body fr) >>= fun r => pure (some (r, args.drop (e.mi + 1)))

/-- After the rule. -/
def iCert (ops : AtomOps) (io : InstOps) (k : Nat) (o : Orc6) (certs2 : RuleEnt → Nat → Nat → Nat → Nat → Nat → List Nat → List Nat → K Bool)
    (c ls : Nat) (args : List Nat) (e : CEnt) (ct : Nat → CEnt) (cj lsj : Nat) (margs : List Nat) (re : RuleEnt) : K (Option (Nat × List Nat)) :=
  K.lift (NM.L2.atomM fun a => io.instMk a e.lps ls) >>= fun i =>
    K.lift (NM.L2.atomM fun a => if re.fire = 0 then io.lparams a (ct cj).lps i else ops.lsinst a re.lvls i) >>= fun cmpl =>
      o.case3 e.isk (ct cj).induct cmpl >>= fun c3 =>
        (if c3 then certs2 re c cj i lsj cmpl (args.take (e.mi + 1)) margs else pure true) >>= fun ok =>
          iEnd ops k e (ct cj).cnp re i args margs ok

/-- After the major. -/
def iRule (ops : AtomOps) (io : InstOps) (k : Nat) (o : Orc6) (certs2 : RuleEnt → Nat → Nat → Nat → Nat → Nat → List Nat → List Nat → K Bool)
    (c ls : Nat) (args : List Nat) (e : CEnt) (major : Nat) : K (Option (Nat × List Nat)) :=
  K.read (fun s => (NM.L2.iotaRule s e major, s.ct)) >>= fun r =>
    match r.1 with
    | none => pure none
    | some (cj, lsj, margs, re) => iCert ops io k o certs2 c ls args e r.2 cj lsj margs re

theorem iota2_eq (k : Nat) (o : Orc6) (prep2 : Nat → Nat → K Nat) (certs2 : RuleEnt → Nat → Nat → Nat → Nat → Nat → List Nat → List Nat → K Bool)
    (hk : (fs.ct c).kind = 6) :
    NM.L2.iota2 ops io k o prep2 certs2 c ls as fs = (
      if (fs.atoms.lvls ls).length ≠ (fs.ct c).nlps ∨ (fs.ct c).arity < (fs.ct c).mi + 1 then pure none
      else match as[(fs.ct c).mi]? with
        | none => pure none
        | some major0 => prep2 c major0 >>= fun major => iRule ops io k o certs2 c ls as (fs.ct c) major : K (Option (Nat × List Nat))) fs := by
  unfold NM.L2.iota2
  rw [read_bind]
  dsimp only
  rw [ite_eq_left hk]
  rfl

/-- The tests before the major is prepared. -/
theorem runs_iota_early (hk : (fs.ct c).kind = 6)
    (hc : (fs.atoms.lvls ls).length ≠ (fs.ct c).nlps ∨ (fs.ct c).arity < (fs.ct c).mi + 1 ∨ as.length < (fs.ct c).mi + 1) :
    Runs (fun i => NM.L2.iota2 ops io i.1 (O i) (Pm i) (Ce i) c ls as) fs none fs := by
  refine Runs.eq (Runs.pure none fs) fun i => (iota2_eq _ _ _ _ hk).trans ?_
  by_cases q : (fs.atoms.lvls ls).length ≠ (fs.ct c).nlps ∨ (fs.ct c).arity < (fs.ct c).mi + 1
  · rw [ite_eq_left q]
  · rw [ite_eq_right q]
    have : as[(fs.ct c).mi]? = none := List.getElem?_eq_none (by
      rcases hc with h | h | h
      · exact absurd (.inl h) q
      · exact absurd (.inr h) q
      · omega)
    rw [this]

theorem runs_iota_go (hk : (fs.ct c).kind = 6) (hc : ¬ ((fs.atoms.lvls ls).length ≠ (fs.ct c).nlps ∨ (fs.ct c).arity < (fs.ct c).mi + 1))
    {m0 major : Nat} (hm : as[(fs.ct c).mi]? = some m0) (h2 : Runs (fun i => Pm i c m0) fs major fs2) {o : Option (Nat × List Nat)}
    (h3 : Runs (fun i => iRule ops io i.1 (O i) (Ce i) c ls as (fs.ct c) major) fs2 o fs3) :
    Runs (fun i => NM.L2.iota2 ops io i.1 (O i) (Pm i) (Ce i) c ls as) fs o fs3 := by
  refine Runs.eq (h2.bind (g := fun i major => iRule ops io i.1 (O i) (Ce i) c ls as (fs.ct c) major) h3) fun i => ?_
  rw [iota2_eq _ _ _ _ hk, ite_eq_right hc]
  simp only [hm]

theorem runs_rule_none {e : CEnt} {major : Nat} (h : NM.L2.iotaRule fs e major = none) :
    Runs (fun i => iRule ops io i.1 (O i) (Ce i) c ls as e major) fs none fs := by
  refine Runs.eq (Runs.pure none fs) fun i => ?_
  unfold iRule
  rw [read_bind]
  simp only [h]

theorem runs_atom {f : Atoms → Except NM.L2.Err (Nat × Atoms)} {i : Nat} {a' : Atoms} (h : f fs.atoms = .ok (i, a')) :
    Runs (fun _ => K.lift (NM.L2.atomM f)) fs i { fs with atoms := a' } := by
  refine (Runs.mk0 (0) [] (fun _ _ _ _ => ?_))
  show K.lift _ _ _ = _
  unfold K.lift NM.L2.atomM
  rw [h]

theorem runs_rule_some {e : CEnt} {major cj lsj i cmpl : Nat} {margs : List Nat} {re : RuleEnt} (h : NM.L2.iotaRule fs e major = some (cj, lsj, margs, re))
    {a1 a2 : Atoms} (h1 : io.instMk fs.atoms e.lps ls = .ok (i, a1))
    (h2 : (if re.fire = 0 then io.lparams a1 (fs.ct cj).lps i else ops.lsinst a1 re.lvls i) = .ok (cmpl, a2)) {c3 ok : Bool}
    (h3 : Runs (fun i => (O i).case3 e.isk (fs.ct cj).induct cmpl) { fs with atoms := a2 } c3 fs2)
    (h4 : Runs (fun j => if c3 then Ce j re c cj i lsj cmpl (as.take (e.mi + 1)) margs else pure true) fs2 ok fs3) {o : Option (Nat × List Nat)}
    (h5 : Runs (fun j => iEnd ops j.1 e (fs.ct cj).cnp re i as margs ok) fs3 o fs4) :
    Runs (fun i => iRule ops io i.1 (O i) (Ce i) c ls as e major) fs o fs4 := by
  refine Runs.eq (k := fun i => iCert ops io i.1 (O i) (Ce i) c ls as e fs.ct cj lsj margs re) ?_ fun i => ?_
  · unfold iCert
    refine (runs_atom h1).bind (g := fun j i => _) ?_
    refine (runs_atom (fs := { fs with atoms := a1 }) (f := fun a => if re.fire = 0 then io.lparams a (fs.ct cj).lps i else ops.lsinst a re.lvls i) h2).bind (g := fun j cmpl => _) ?_
    exact h3.bind (g := fun j c3 => _) (h4.bind (g := fun j ok => _) h5)
  · unfold iRule
    rw [read_bind]
    simp only [h]

theorem runs_end_none {e : CEnt} {cnp i : Nat} {margs : List Nat} {re : RuleEnt} : Runs (fun j => iEnd ops j.1 e cnp re i as margs false) fs none fs :=
  Runs.pure _ _

theorem runs_end_some {e : CEnt} {cnp i f r : Nat} {margs : List Nat} {re : RuleEnt} (h1 : NM.L2.frBuild re.body i (as.take e.rp ++ margs.drop cnp) fs = .ok (f, fs1))
    (h2 : Evals ops false re.body f fs1 r fs2) : Runs (fun j => iEnd ops j.1 e cnp re i as margs true) fs (some (r, as.drop (e.mi + 1))) fs2 := by
  unfold iEnd
  refine Runs.bind (a := f) (fs1 := fs1) (g := fun j fr => K.hook (NM.L2.eval ops false j.1 re.body fr) >>= fun r => pure (some (r, as.drop (e.mi + 1)))) (Runs.mk0 (0) [] (fun _ _ _ _ => ?_)) ?_
  · show K.lift _ _ _ = _
    unfold K.lift; rw [h1]
  · exact (runs_hook (k := fun k => NM.L2.eval ops false k re.body f) h2.choose_spec).bind (g := fun _ r => pure (some (r, as.drop (e.mi + 1)))) (Runs.pure _ _)

/-- The step with the arguments left applied. -/
theorem runs_iota_none {Sx : Nat → NM.L2.Steps} {k : Nat × Nat → K (Option (Nat × List Nat))} (h : Runs k fs none fs1) :
    Runs (fun i => k i >>= fun o => match o with
      | none => pure none
      | some p => NM.L2.applyAll2 ops (Sx i.1) i.2 p.1 p.2 >>= fun r => pure (some r)) fs none fs1 :=
  h.bind (g := fun i o => match o with
      | none => pure none
      | some p => NM.L2.applyAll2 ops (Sx i.1) i.2 p.1 p.2 >>= fun r => pure (some r)) (Runs.pure _ _)

theorem runs_iota_some {Sx : Nat → NM.L2.Steps} {k : Nat × Nat → K (Option (Nat × List Nat))} {p : Nat × List Nat} {r : Nat} (h : Runs k fs (some p) fs1)
    (h2 : Runs (fun i => NM.L2.applyAll2 ops (Sx i.1) i.2 p.1 p.2) fs1 r fs2) :
    Runs (fun i => k i >>= fun o => match o with
      | none => pure none
      | some p => NM.L2.applyAll2 ops (Sx i.1) i.2 p.1 p.2 >>= fun r => pure (some r)) fs (some r) fs2 :=
  h.bind (g := fun i o => match o with
      | none => pure none
      | some p => NM.L2.applyAll2 ops (Sx i.1) i.2 p.1 p.2 >>= fun r => pure (some r)) (runs_some h2)

end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.runs_iota_go
#print axioms ConPanqueque.Lift.Stores.runs_rule_some
#print axioms ConPanqueque.Lift.Stores.runs_end_some
