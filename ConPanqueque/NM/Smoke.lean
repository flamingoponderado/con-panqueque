import ConPanqueque.NM.Core
import ConPanqueque.NM.S.Core
import ConPanqueque.NM.Origin
import ConLeche.Frontend.ExportC

/-!
# NM/Smoke: executable checks of the memo-free and the stateful machine (NOT part of the proved modules)

Nothing here is proved and nothing imports this file; it guards against a machine that is
sound and useless.  Build: `lake build ConPanqueque.NM.Smoke` (a failed expectation is a build
error).

Two kinds of checks, all through the front door `checkRecord env k n cv value isThm`:

* hand-written records over the empty environment (`#guard`);
* replays of con-leche's end-to-end fixtures (`deps/con-leche/tests/e2e/*.ndjson`, read at
  elaboration time relative to the package root): every theorem and definition record of the
  stream is given to `checkRecord` on the environment of the records before it; every record
  is then installed unchecked (`declConstants`, `declTables`), so the other record kinds
  (inductive blocks, axioms, quotients) are trusted here.  The expectation of a fixture is the
  exact list of records that are NOT accepted, each with the stage that refused it:
  `H` the header guards (the certified `Nat` operations are refused there by design: they are
  con-leche's), `V` the value guards, `F` the engine answered "no", `E` the engine erred or
  ran out of fuel.

Every fixture below "Accepted"/"Refused" runs on BOTH machines with one expectation
(`fixture2`): the memo-free `checkRecord` and the stateful `engineRecordS` of `NM/S/Core.lean`,
whose tables are carried from record to record (`Policy.keep`).

Fuel: `k` is the oracle's level (the fuel of every conversion an inference asks for), `n` the
driver's own fuel.  The machine has no memo, so its cost grows fast with `k`; some valid
fixtures need more than is practical here and are not listed.
-/

namespace NM.Smoke
open ConLeche

/-! ## Hand-written records, empty environment -/

def prop : Expr := .sort .zero
def arrow (a b : Expr) : Expr := .forallE a b
def nm (s : String) : Name := .str .anonymous s

def thm (ty value : Expr) : Bool :=
  checkRecord Env.empty 8 200 ⟨nm "t", [], ty⟩ value true

/-- `(Prop → Prop) → Prop`, closed. -/
def predTy : Expr := arrow (arrow prop prop) prop

-- `∀ P : Prop, P → P`, by `fun P h => h`
#guard thm (.forallE prop (arrow (.bvar 0) (.bvar 1))) (.lam prop (.lam (.bvar 0) (.bvar 0)))
-- the same statement, by `fun P h => P`: rejected
#guard !thm (.forallE prop (arrow (.bvar 0) (.bvar 1))) (.lam prop (.lam (.bvar 0) (.bvar 1)))
-- a λ against a type with a β-redex: `(fun A : Prop => A → A) P`
#guard thm (.forallE prop (.app (.lam prop (arrow (.bvar 0) (.bvar 1))) (.bvar 0)))
  (.lam prop (.lam (.bvar 0) (.bvar 0)))
-- typed λ-congruence under a variable-headed spine:
-- `∀ Q, Q (fun x => x) → Q (fun y => (fun z => z) y)`, by `fun Q h => h`
#guard thm
  (.forallE predTy (arrow (.app (.bvar 0) (.lam prop (.bvar 0)))
    (.app (.bvar 1) (.lam prop (.app (.lam prop (.bvar 0)) (.bvar 0))))))
  (.lam predTy (.lam (.app (.bvar 0) (.lam prop (.bvar 0))) (.bvar 0)))
-- λ-η: `∀ Q f, Q f → Q (fun x => f x)`, by `fun Q f h => h`
#guard thm
  (.forallE predTy (.forallE (arrow prop prop) (arrow (.app (.bvar 1) (.bvar 0))
    (.app (.bvar 2) (.lam prop (.app (.bvar 2) (.bvar 0)))))))
  (.lam predTy (.lam (arrow prop prop) (.lam (.app (.bvar 1) (.bvar 0)) (.bvar 0))))
-- two distinct variables are not convertible: `∀ Q f g, Q f → Q g`, by `fun Q f g h => h`
#guard !thm
  (.forallE predTy (.forallE (arrow prop prop) (.forallE (arrow prop prop)
    (arrow (.app (.bvar 2) (.bvar 1)) (.app (.bvar 3) (.bvar 1))))))
  (.lam predTy (.lam (arrow prop prop) (.lam (arrow prop prop)
    (.lam (.app (.bvar 2) (.bvar 1)) (.bvar 0)))))
-- proof irrelevance: `∀ (P : Prop) (R : P → Prop) (h₁ h₂ : P), R h₁ → R h₂`
#guard thm
  (.forallE prop (.forallE (arrow (.bvar 0) prop) (.forallE (.bvar 1) (.forallE (.bvar 2)
    (arrow (.app (.bvar 2) (.bvar 1)) (.app (.bvar 3) (.bvar 1)))))))
  (.lam prop (.lam (arrow (.bvar 0) prop) (.lam (.bvar 1) (.lam (.bvar 2)
    (.lam (.app (.bvar 2) (.bvar 1)) (.bvar 0))))))
-- a theorem whose statement is not a proposition is rejected; the same record as a definition
-- is accepted
#guard !thm (.sort (.succ .zero)) prop
#guard checkRecord Env.empty 8 200 ⟨nm "d", [], .sort (.succ .zero)⟩ prop false
-- an ill-typed application in the value
#guard !thm (.forallE prop (arrow (.bvar 0) (.bvar 1)))
  (.lam prop (.lam (.bvar 0) (.app (.bvar 0) (.bvar 0))))

/-! ## Fixture replay -/

/-- The stage that refused a record (`""`: accepted). -/
def stage (env : Env) (k n : Nat) (cv : ConstantVal) (v : Expr) (isThm : Bool) : String :=
  if !headerB env cv then "H"
  else if !valueB env cv v then "V"
  else
    match engineRecord env k n cv v isThm with
    | some true => ""
    | some false => "F"
    | none => "E"

def showName : Name → String
  | .anonymous => ""
  | .str p s => (if showName p == "" then "" else showName p ++ ".") ++ s
  | .num p n => showName p ++ "." ++ toString n

/-- The records of the stream that `checkRecord` does not accept, with their stage. -/
def refused (k n : Nat) (ds : List Declaration) : List (String × String) :=
  (ds.foldl (fun (p : Env × List (String × String)) d =>
    let acc :=
      match d with
      | .thmDecl cv v =>
        let s := stage p.1 k n cv v true
        if s == "" then p.2 else (showName cv.name, s) :: p.2
      | .defnDecl cv v _ =>
        let s := stage p.1 k n cv v false
        if s == "" then p.2 else (showName cv.name, s) :: p.2
      | _ => p.2
    (p.1.pushDelta (declConstants d) (declTables d), acc)) (Env.empty, [])).2.reverse

/-- Replay one fixture and compare with the expectation. -/
def fixture (name : String) (expect : List (String × String)) (k : Nat := 48) (n : Nat := 300) :
    IO Unit := do
  let b ← IO.FS.readBinFile ("deps/con-leche/tests/e2e/" ++ name ++ ".ndjson")
  match Frontend.parseBytes b with
  | .error _ => throw (IO.userError s!"{name}: parse error")
  | .ok r =>
    let got := refused k n r.decls.toList
    unless got == expect do
      throw (IO.userError s!"{name}: refused {got}, expected {expect}")

/-! ## The stateful machine (`NM/S`), tables retained from record to record -/

/-- The stage that refused a record and the state after it (`B`: out of budget). -/
def stageS (env : Env) (k n : Nat) (st : St) (cv : ConstantVal) (v : Expr) (isThm : Bool)
    (P : Policy := Policy.keep) : String × St :=
  if !headerB env cv then ("H", st)
  else if !valueB env cv v then ("V", st)
  else
    match engineRecordS P env k n cv v isThm st with
    | .ok true st' => ("", st')
    | .ok false st' => ("F", st')
    | .out st' => ("B", st')
    | .err => ("E", st)

/-- The records of the stream that the stateful machine does not accept, with their stage. -/
def refusedS (k n : Nat) (ds : List Declaration) (P : Policy := Policy.keep) :
    List (String × String) :=
  (ds.foldl (fun (p : Env × St × List (String × String)) d =>
    let (st, acc) :=
      match d with
      | .thmDecl cv v =>
        let (s, st) := stageS p.1 k n p.2.1 cv v true P
        (st, if s == "" then p.2.2 else (showName cv.name, s) :: p.2.2)
      | .defnDecl cv v _ =>
        let (s, st) := stageS p.1 k n p.2.1 cv v false P
        (st, if s == "" then p.2.2 else (showName cv.name, s) :: p.2.2)
      | _ => (p.2.1, p.2.2)
    (p.1.pushDelta (declConstants d) (declTables d), st, acc)) (Env.empty, {}, [])).2.2.reverse

/-- Replay one fixture on the stateful machine and compare with the expectation. -/
def fixtureS (name : String) (expect : List (String × String)) (k : Nat := 48) (n : Nat := 300) :
    IO Unit := do
  let b ← IO.FS.readBinFile ("deps/con-leche/tests/e2e/" ++ name ++ ".ndjson")
  match Frontend.parseBytes b with
  | .error _ => throw (IO.userError s!"{name}: parse error")
  | .ok r =>
    let got := refusedS k n r.decls.toList
    unless got == expect do
      throw (IO.userError s!"{name} (stateful): refused {got}, expected {expect}")

/-- Both machines, the same expectation. -/
def fixture2 (name : String) (expect : List (String × String)) (k : Nat := 48) (n : Nat := 300) :
    IO Unit := do
  fixture name expect k n
  fixtureS name expect k n

/-! ### Accepted -/

-- projection out of a proof of a `Prop` structure (`h.second`; the guard's rows)
#eval fixture2 "prop_proj" []
#eval fixture2 "prop_proj_raw" []
-- `And.rec` on a definition, structure-η rescue of a major
#eval fixture2 "and_rec_def" []
#eval fixture2 "eta_struct_major_and_no_whnf" []
#eval fixture2 "eta_prop_struct" []
-- unit-like η (S8)
#eval fixture2 "unitlike_fieldless" []
#eval fixture2 "ind_flags_unitlike" []
#eval fixture2 "corner_punit_unit_eta" []
-- recursor η (S6)
#eval fixture2 "rec_eta" []
#eval fixture2 "psigma_rec_eta" []
-- structure η (S7), fully and partially applied constructors
#eval fixture2 "ctor_sc_struct_eta" []
#eval fixture2 "eta_partial_ctor" []
#eval fixture2 "ctor_sc_partial_eta" []
-- `Nat` literal computation (the certified operations themselves are con-leche's: `H`)
#eval fixture2 "nat_ops"
  [("Nat.add", "H"), ("Nat.pred", "H"), ("Nat.sub", "H"), ("Nat.mul", "H"), ("Nat.pow", "H"),
    ("Nat.beq", "H"), ("Nat.ble", "H")]
-- proof irrelevance
#eval fixture2 "irrel_commit" []
-- the K rule, ι on indexed families
#eval fixture2 "direct_idx_eq" []
#eval fixture2 "k_skip_open_eta" []
#eval fixture2 "direct_idx_vec" []
-- structural recursion through `brecOn`, well-founded recursion through `Acc.rec`
#eval fixture2 "direct_fix_nat" []
#eval fixture2 "direct_fix_acc" []

/-! ### Refused -/

#eval fixture2 "rec_eta_eqrec_bad" [("reEqRecMustReject", "F")]
#eval fixture2 "rec_eta_struct_bad" [("reProdSwapMustReject", "F")]
#eval fixture2 "rec_eta_noeta_bad" [("reNoEtaMustReject", "F")]
#eval fixture2 "eta_partial_ctor_bad" [("etaExplicitMustReject", "F")]
#eval fixture2 "unitlike_wide_foo_nat_bad" [("foo_nat", "F")]
#eval fixture2 "direct_fix_struct_eta" [("Chain.eta", "F"), ("Chain.eta_use", "F")]
#eval fixture2 "nat_add_wrong"
  [("Nat.add", "H"), ("addOk", "F"), ("Nat.pred", "H"), ("Nat.sub", "H"), ("Nat.mul", "H"),
    ("Nat.pow", "H")]
#eval fixture2 "nat_beq_wrong" [("Nat.beq", "H"), ("t", "F")]
#eval fixture2 "proj_non_structure" [("bad", "E")]

/-! ### Stateful machine only

Not replayable here, for reasons outside the tables: `proj_share` and `tower_*` are DAGs whose
tree has 2^27 nodes and L1 terms are trees (the front-door scans and `eval` walk them; in L2
these are per node id); `mutual_rec_motive_redex` does not get past the unchecked install of
its inductive block (`declConstants`, con-leche's, in the interpreter). -/

#eval fixtureS "level_dag_tower" []
#eval fixtureS "nested_comp_tower" []

/-! ## Stage 4 rules, hand-written records on BOTH machines (PROOF-ARCH §17)

`both ty value` is the pair of stages (memo-free, stateful) of the theorem record. -/

def both (ty value : Expr) : String × String :=
  (stage Env.empty 16 200 ⟨nm "t", [], ty⟩ value true,
    (stageS Env.empty 16 200 {} ⟨nm "t", [], ty⟩ value true).1)

/-- `∀ P : Prop, P → P`. -/
def idPP : Expr := .forallE prop (arrow (.bvar 0) (.bvar 1))

/-! ### §17.1: an applied λ whose type depends on the argument (`subst` on type values) -/

-- nested, the body's type is that of a λ: `fun P h => (fun (A : Prop) (x : A) => x) P h`
#guard both idPP (.lam prop (.lam (.bvar 0)
  (.app (.app (.lam prop (.lam (.bvar 0) (.bvar 0))) (.bvar 1)) (.bvar 0)))) == ("", "")
-- the second argument is not in the substituted domain: `(fun A (x : A) => x) P P`
#guard both idPP (.lam prop (.lam (.bvar 0)
  (.app (.app (.lam prop (.lam (.bvar 0) (.bvar 0))) (.bvar 1)) (.bvar 1)))) == ("E", "E")
/-- `fun (A : Prop) (f : A → A) (x : A) => f x`. -/
def appFn : Expr :=
  .lam prop (.lam (arrow (.bvar 0) (.bvar 1)) (.lam (.bvar 1) (.app (.bvar 1) (.bvar 0))))
-- three arguments, the second a λ checked against the substituted domain `P → P`:
-- `fun P h => appFn P (fun y => y) h`
#guard both idPP (.lam prop (.lam (.bvar 0)
  (.app (.app (.app appFn (.bvar 1)) (.lam (.bvar 1) (.bvar 0))) (.bvar 0)))) == ("", "")
-- the body's type is a VALUE mentioning the variable: `∀ Q, (∀ A, Q A) → ∀ P, Q P` by
-- `fun Q g P => (fun A => g A) P`
#guard both
  (.forallE (arrow prop prop) (.forallE (.forallE prop (.app (.bvar 1) (.bvar 0)))
    (.forallE prop (.app (.bvar 2) (.bvar 0)))))
  (.lam (arrow prop prop) (.lam (.forallE prop (.app (.bvar 1) (.bvar 0)))
    (.lam prop (.app (.lam prop (.app (.bvar 2) (.bvar 0))) (.bvar 0))))) == ("", "")
/-- `∀ F : Prop → Prop, F P` under `P`. -/
def allF : Expr := .forallE (arrow prop prop) (.app (.bvar 0) (.bvar 1))
-- a RAW SPINE: the variable is the head of the type `F P` and a λ is substituted for it;
-- the spine `(fun X => X) P` is forced only by the comparison with `P`:
-- `∀ P, (∀ F, F P) → P` by `fun P g => (fun F => g F) (fun X => X)`
#guard both (.forallE prop (.forallE allF (.bvar 1)))
  (.lam prop (.lam allF
    (.app (.lam (arrow prop prop) (.app (.bvar 1) (.bvar 0))) (.lam prop (.bvar 0))))) == ("", "")
-- the same at `fun X => X → X`: the type is `P → P`, not `P`
#guard both (.forallE prop (.forallE allF (.bvar 1)))
  (.lam prop (.lam allF (.app (.lam (arrow prop prop) (.app (.bvar 1) (.bvar 0)))
    (.lam prop (arrow (.bvar 0) (.bvar 1)))))) == ("F", "F")
#guard both (.forallE prop (.forallE allF (arrow (.bvar 1) (.bvar 2))))
  (.lam prop (.lam allF (.app (.lam (arrow prop prop) (.app (.bvar 1) (.bvar 0)))
    (.lam prop (arrow (.bvar 0) (.bvar 1)))))) == ("", "")

/-! ### §19.1: a λ-type with pending arguments (one simultaneous substitution, `NM_LSUB`) -/

/-- `∀ P Q : Prop, P → Q → P`. -/
def kPQ : Expr := .forallE prop (.forallE prop (arrow (.bvar 1) (arrow (.bvar 1) (.bvar 3))))
/-- `fun (A B : Prop) (x : A) (y : B) => bvar i`. -/
def sel (i : Nat) : Expr := .lam prop (.lam prop (.lam (.bvar 1) (.lam (.bvar 1) (.bvar i))))
-- four arguments, each living at the level of a canonical variable of the root chain
-- (the outer `P Q h k` are the levels 0..3, the canonical variables too), and SWAPPED, so a
-- sequential substitution would capture: `fun P Q h k => (fun A B x y => y) Q P k h : P`
#guard both kPQ (.lam prop (.lam prop (.lam (.bvar 1) (.lam (.bvar 1)
  (.app (.app (.app (.app (sel 0) (.bvar 2)) (.bvar 3)) (.bvar 0)) (.bvar 1)))))) == ("", "")
-- the same returning `x : A = Q`: not `P`
#guard both kPQ (.lam prop (.lam prop (.lam (.bvar 1) (.lam (.bvar 1)
  (.app (.app (.app (.app (sel 1) (.bvar 2)) (.bvar 3)) (.bvar 0)) (.bvar 1)))))) == ("F", "F")
-- the third argument is checked against the domain under the pending arguments (`A := Q`):
-- `h : P` is refused
#guard both kPQ (.lam prop (.lam prop (.lam (.bvar 1) (.lam (.bvar 1)
  (.app (.app (.app (.app (sel 0) (.bvar 2)) (.bvar 3)) (.bvar 1)) (.bvar 1)))))) == ("E", "E")
-- nested multi-argument redexes: `fun P h => (fun A (x : A) => (fun B (y : B) => y) A x) P h`
#guard both idPP (.lam prop (.lam (.bvar 0)
  (.app (.app (.lam prop (.lam (.bvar 0)
    (.app (.app (.lam prop (.lam (.bvar 0) (.bvar 0))) (.bvar 1)) (.bvar 0)))) (.bvar 1))
    (.bvar 0)))) == ("", "")

/-! ### §17.2: closure congruence (`sameClos`), the rule itself and through the front door -/

/-- `fun X => Q (fun y => X)` with `Q` at index `q`: its body holds the closure node
`fun y => X`. -/
def cF (q : Nat) : Expr := .lam prop (.app (.bvar q) (.lam prop (.bvar 1)))

-- `∀ Q P, F P → F ((fun Z => Z) P)` by `fun Q P h => h`: after β the two sides are
-- `Q clo[X := P]` and `Q clo[X := (fun Z => Z) P]`, one node over two frames
#guard both
  (.forallE predTy (.forallE prop (.forallE (.app (cF 2) (.bvar 0))
    (.app (cF 3) (.app (.lam prop (.bvar 0)) (.bvar 1))))))
  (.lam predTy (.lam prop (.lam (.app (cF 2) (.bvar 0)) (.bvar 0)))) == ("", "")
-- `∀ Q P R, F P → F R`: the entries are distinct variables
#guard both
  (.forallE predTy (.forallE prop (.forallE prop (.forallE (.app (cF 3) (.bvar 1))
    (.app (cF 4) (.bvar 1))))))
  (.lam predTy (.lam prop (.lam prop (.lam (.app (cF 3) (.bvar 1)) (.bvar 0))))) == ("F", "F")

/-- Two propositions as variables. -/
def vP : Val := .var 0 (.sort .zero)
def vQ : Val := .var 1 (.sort .zero)
/-- The closure of the node `fun y : Prop => X` with `X` bound to `slot`. -/
def kClo (slot : Val) : Val := .lam prop (.bvar 1) Inst.id [slot]
/-- The thunk `(fun Z => Z) X` with `X := P`. -/
def idP : Val := .thunk (.app (.lam prop (.bvar 0)) (.bvar 0)) Inst.id [vP]

/-- The rule on the memo-free machine. -/
def scM (a b : Val) : Option Bool :=
  let O := machineOracle Env.empty 8
  sameClos (inferM O Env.empty 50) O.isProof (convUM O Env.empty 50) a b

/-- The rule on the stateful machine, from the empty tables. -/
def scS (a b : Val) : Option Bool :=
  let O := machineOracleS Policy.keep Env.empty 8
  match sameClosS (fun c => c) (inferS Policy.keep O Env.empty 50) O.isProof
      (convUS Policy.keep O Env.empty 50) a b {} with
  | .ok r _ => some r
  | _ => none

def sc2 (a b : Val) : Option Bool × Option Bool := (scM a b, scS a b)

-- entries `P` and `(fun Z => Z) P`: both inferred, unconditionally equal
#guard sc2 (kClo vP) (kClo idP) == (some true, some true)
-- entries `P` and `Q`
#guard sc2 (kClo vP) (kClo vQ) == (some false, some false)
-- two proofs of `P`; two proofs of DIFFERENT propositions (both are the point: no comparison)
#guard sc2 (kClo (.var 2 vP)) (kClo (.var 3 vP)) == (some true, some true)
#guard sc2 (kClo (.var 2 vP)) (kClo (.var 3 vQ)) == (some true, some true)
-- a proof against a proposition
#guard sc2 (kClo (.var 2 vP)) (kClo vQ) == (some false, some false)
-- not the same node (a `∀`-closure of the same parts); a dummy slot against a value
#guard sc2 (kClo vP) (.pi prop (.bvar 1) Inst.id [idP]) == (some false, some false)
#guard sc2 (kClo vP) (kClo .dummy) == (some false, some false)

/-! ## Stage 5 rules (PROOF-ARCH §18) -/

/-! ### §18.1: the two repairs of the cheap grade (F1, F2) -/

-- F1 (the `funext` shape): `is_proof` is asked of a β-redex whose reduct is a λ:
-- `∀ Q P, Q ((fun x y => y) P) → Q (fun y => y)` by `fun Q P h => h`
#guard both
  (.forallE predTy (.forallE prop (arrow
    (.app (.bvar 1) (.app (.lam prop (.lam prop (.bvar 0))) (.bvar 0)))
    (.app (.bvar 2) (.lam prop (.bvar 0))))))
  (.lam predTy (.lam prop
    (.lam (.app (.bvar 1) (.app (.lam prop (.lam prop (.bvar 0))) (.bvar 0))) (.bvar 0))))
  == ("", "")

/-- The thunk `(fun x y => y) P`. -/
def constP : Val := .thunk (.app (.lam prop (.lam prop (.bvar 0))) (.bvar 0)) Inst.id [vP]
/-- F2: the thunk `g P` with `g` bound to the APPLICATION thunk `(fun x y => y) P`. -/
def thunkHead : Val := .thunk (.app (.bvar 0) (.bvar 1)) Inst.id [constP, vP]

def ioM (v : Val) : Option Val := inferIOM (machineOracle Env.empty 8) Env.empty 50 v
def ioS (v : Val) : Option Val :=
  match inferIOS Policy.keep (machineOracleS Policy.keep Env.empty 8) Env.empty 50 v {} with
  | .ok r _ => some r
  | _ => none

-- the cheap type of `g P` is that of its reduct `P`
#guard (ioM thunkHead, ioS thunkHead) == (some (.sort .zero), some (.sort .zero))
-- a redex whose reduct is a λ has no cheap type (and `is_proof` answers "no": above)
#guard (ioM constP, ioS constP) == (none, none)

/-! ### §18.2: the stored-data readers of `is_proof` -/

-- a variable whose type is a proposition variable is a proof; a proposition, a sort are not
#guard readProof Env.empty readFuel (.var 2 vP) == some true
#guard readProof Env.empty readFuel vP == some false
#guard readProof Env.empty readFuel (.sort .zero) == some false
-- through a bound head: the thunk `g P` with `g` bound to a proof variable `h : P`
#guard readProof Env.empty readFuel
  (.thunk (.app (.bvar 0) (.bvar 1)) Inst.id [.var 2 vP, vP]) == some true
-- a β-redex is not read (the head is a λ-closure)
#guard readProof Env.empty readFuel constP == none

/-! ### §18.5: closure congruence at a recorded origin (`sameOrg`, the origin a hint) -/

/-- A variable `Q : Prop → Prop`. -/
def qV : Val := .var 1 (.pi prop prop Inst.id [])
/-- The node `Q X` (a strict head: it evaluates to a spine, not to a thunk). -/
def orgE : Expr := .app (.bvar 0) (.bvar 1)
def orgA : Option Val := eval orgE ⟨Inst.id, [qV, vP]⟩
def orgB : Option Val := eval orgE ⟨Inst.id, [qV, idP]⟩
def orgC : Option Val := eval orgE ⟨Inst.id, [qV, vQ]⟩
def orgHint : Org := fun v =>
  if some v == orgA then some (orgE, Inst.id, [qV, vP])
  else if some v == orgB then some (orgE, Inst.id, [qV, idP])
  else if some v == orgC then some (orgE, Inst.id, [qV, vQ])
  else none

def soM (org : Org) (a b : Option Val) : Option Bool :=
  match a, b with
  | some a, some b =>
    let O := machineOracle Env.empty 8
    sameOrg org (inferM O Env.empty 50) O.isProof (convUM O Env.empty 50) a b
  | _, _ => none

-- `Q P` and `Q ((fun Z => Z) P)`: one node under two frames with congruent entries
#guard soM orgHint orgA orgB == some true
-- `Q P` and `Q R`
#guard soM orgHint orgA orgC == some false
-- no origin recorded: the rule does not apply
#guard soM Org.none orgA orgB == some false

/-! ### §19.2: the pair caches keep one verdict per type (`NM_PAIR2`) -/

/-- A state whose positive cache holds the pair `(P, Q)` at two types, the negative one at one. -/
def st2 : St := { pos := [((vP, vQ), some vP), ((vP, vQ), some vQ)], neg := [((vQ, vP), some vP)] }
def hitP (a b : Val) (A : Option Val) : Bool :=
  match getPos a b st2 with
  | .ok p _ => posHit p A
  | _ => false
def hitN (a b : Val) (A : Option Val) : Bool :=
  match getNeg a b st2 with
  | .ok q _ => negHit q A
  | _ => false
-- both typed verdicts answer (a single-entry cache would have kept one), in either order
#guard hitP vP vQ (some vP) && hitP vP vQ (some vQ) && hitP vQ vP (some vQ)
-- a typed verdict answers neither the untyped query nor another type
#guard !hitP vP vQ none && !hitP vP vQ (some (.sort .zero))
-- negative: any entry answers the untyped query, a typed one the identical type only
#guard hitN vP vQ none && hitN vP vQ (some vP) && !hitN vP vQ (some vQ)

/-! ### §19.3: the origin table as state (written at β, read by `sameCS` in `conv_t`) -/

/-- The closure `fun X => Q X` over `[Q]`: its body `Q X` is a strict application. -/
def lamQ : Val := .lam prop (.app (.bvar 1) (.bvar 0)) Inst.id [qV]
/-- β at `P` and at `(fun Z => Z) P` on the stateful machine, then the congruence of the two
results by their origins; also the number of origins written and the plain closure rule. -/
def orgRun : Option (Bool × Nat × Bool) :=
  let O := machineOracleS Policy.keep Env.empty 8
  match applyAllS Policy.keep O Env.empty 20 lamQ [vP] {} with
  | .ok a st1 =>
    match applyAllS Policy.keep O Env.empty 20 lamQ [idP] st1 with
    | .ok b st2 =>
      match sameCS (inferS Policy.keep O Env.empty 50) O.isProof
          (convUS Policy.keep O Env.empty 50) a b st2,
        sameClosS (fun c => c) (inferS Policy.keep O Env.empty 50) O.isProof
          (convUS Policy.keep O Env.empty 50) a b st2 with
      | .ok r _, .ok r0 _ => some (r, st2.org.length, r0)
      | _, _ => none
    | _ => none
  | _ => none
-- two origins written; `Q P` and `Q ((fun Z => Z) P)` are congruent by origin, not as closures
#guard orgRun == some (true, 2, false)



/-! ## §20.1: origins of every evaluation; a reduced `good/perf/loop-unfolded-once`

`SmokeData/loop_unfolded_once_reduced.ndjson` is the export (`leanexport`, Lean v4.37.0) of
`SmokeData/loop_unfolded_once_reduced.lean.txt`: the arena file with `Nat.allTR` replaced by
the same loop without its bound proofs, written with `Nat.rec` (59 declarations instead of
the 84.7 k lines of the original export; same statement shape, same `N = 1000000`):

    allInK 0 N (fun i => g w i) = decide (allT (N - 0) (fun k => (fun i => g w i) (0 + k)) = true)

The stateful machine accepts every record at the fixtures' fuel (so it does not run the
loop); with a policy that drops the origin table it runs out of fuel on the theorem. -/

/-- Replay a stream at a path on the stateful machine under a policy. -/
def fixtureAtS (path : String) (expect : List (String × String)) (P : Policy := Policy.keep)
    (k : Nat := 48) (n : Nat := 300) : IO Unit := do
  let b ← IO.FS.readBinFile path
  match Frontend.parseBytes b with
  | .error _ => throw (IO.userError s!"{path}: parse error")
  | .ok r =>
    let got := refusedS k n r.decls.toList P
    unless got == expect do
      throw (IO.userError s!"{path} (stateful): refused {got}, expected {expect}")

/-- The policy that drops every origin (the machine without the origin table). -/
def noOrg : Policy :=
  { f := fun st => { st with org := [] }
    sub := fun st => { (St.Sub.refl st) with org := fun _ h => nomatch h } }

-- oracle level 28: with the node walk of inference (`inferNS`) a value typed through its node
-- costs one more level than at the value walk, and the theorem needs more than the default 24
#eval fixtureAtS "ConPanqueque/NM/SmokeData/loop_unfolded_once_reduced.ndjson"
  [("Nat.pred", "H"), ("Nat.sub", "H"), ("Nat.add", "H")] Policy.keep 28
#eval fixtureAtS "ConPanqueque/NM/SmokeData/loop_unfolded_once_reduced.ndjson"
  [("Nat.pred", "H"), ("Nat.sub", "H"), ("Nat.add", "H"), ("loop_unfolded_once", "E")] noOrg 28

/-! ## §20.2: the origin of a λ-type stored with the type in `tyf` -/

/-- `fun x y => x`, closed. -/
def lamK : Val := .lam prop (.lam prop (.bvar 1)) Inst.id []
/-- The thunk `(fun x y => x) P`: its type is a λ-type with one pending argument. -/
def kPt : Val := .thunk (.app (.bvar 0) (.bvar 1)) Inst.id [lamK, vP]
/-- The thunk `g Q` with `g` bound to the thunk above: its head's type comes from `tyf`. -/
def kPthenQ : Val := .thunk (.app (.bvar 0) (.bvar 1)) Inst.id [kPt, vQ]
/-- (the prefix's type is a λ-type with an origin of one pending argument, the entry of `tyf`
holds it, the type of `g Q` is `Prop` without origin). -/
def ogRun : Option (Bool × Bool × Bool) :=
  let O := machineOracleS Policy.keep Env.empty 8
  match inferPS Policy.keep O Env.empty 50 kPt {} with
  | .ok (.lamTy _ _ _ _, some (_, [_])) st1 =>
    match inferPS Policy.keep O Env.empty 50 kPthenQ st1 with
    | .ok (.val (.sort .zero), none) _ =>
      some (true, (match assoc kPt st1.tyf with | some (_, some _) => true | _ => false), true)
    | _ => some (true, false, false)
  | _ => none
#guard ogRun == some (true, true, true)

/-! ## §20.3: the reader on the readback (λ descent, a `∀`-typed variable) -/

/-- A proof variable `h : P`. -/
def hP : Val := .var 1 vP
/-- `fun _ : Prop => h` over `[h]`: a λ-closure whose body's head is bound in the frame. -/
def lamH : Val := .lam prop (.bvar 1) Inst.id [hP]
/-- A variable of type `∀ _ : Prop, P` (a `∀`-closure). -/
def fPiP : Val := .var 2 (.pi prop (.bvar 1) Inst.id [vP])
-- the head reader does not know; the reader on the readback answers "a proof"
#guard readProof Env.empty readFuel lamH == none && readProof2 Env.empty lamH == some true
#guard readProof Env.empty readFuel fPiP == none && readProof2 Env.empty fPiP == some true
-- "not a proof" through a λ: `fun _ : Prop => P`
#guard readProof2 Env.empty (.lam prop (.bvar 1) Inst.id [vP]) == some false

/-! ## §21.2: the in-progress guard of the origin congruence (`sipGuard`, the prototype's `NM_SIP`)

`a = G₁ x`, `b = G₂ x` with origins `(#1 #2, [p, G₁, x])`, `(#1 #2, [q, G₂, x])`, where
`p = fun y => G₁ y`, `q = fun y => G₂ y` and `x` IS the fresh variable the λ rule opens `p`
and `q` at.  `same_origin(a, b)` asks for the entries `(p, q)`, whose λ rule asks for
`(p x, q x) = (a, b)`, whose origins ask for `(p, q)` again.  With the guard the second
attempt declines and the other rules answer `false`; without it the fuel runs out. -/

def gA : Val := .var 0 (.pi prop prop Inst.id [])
def xS : Val := .var 2 (.sort .zero)
def sipP : Val := .lam prop (.app (.bvar 1) (.bvar 0)) Inst.id [gA]
def sipQ : Val := .lam prop (.app (.bvar 1) (.bvar 0)) Inst.id [qV]
def sipN : Expr := .app (.bvar 1) (.bvar 2)
def sipA : Val := .app gA [xS]
def sipB : Val := .app qV [xS]
-- the origins evaluate to the values, and the values are the λs' bodies at the fresh variable
#guard eval sipN ⟨Inst.id, [sipP, gA, xS]⟩ == some sipA && eval sipN ⟨Inst.id, [sipQ, qV, xS]⟩ == some sipB
#guard eval (.app (.bvar 1) (.bvar 0)) ⟨Inst.id, [fresh 2 (.sort .zero), gA]⟩ == some sipA
def sipRun (on : Bool) (n : Nat) : Option Bool :=
  let O := machineOracleS Policy.keep Env.empty 8
  match convTS Policy.keep O Env.empty n sipA sipB none
      { org := [(sipA, (sipN, Inst.id, [sipP, gA, xS])), (sipB, (sipN, Inst.id, [sipQ, qV, xS]))],
        sipOn := on } with
  | .ok r _ => some r
  | _ => none
-- with the guard: refused by the other rules; without: out of fuel (an error), at any fuel
#guard sipRun true 40 == some false
#guard sipRun false 40 == none && sipRun false 200 == none

end NM.Smoke
