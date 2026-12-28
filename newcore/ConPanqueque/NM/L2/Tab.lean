import ConPanqueque.NM.L2.TyKey
import ConPanqueque.NM.FastClass

/-!
# NM/L2/Tab: the tables that are L1 state, and the simulation of the stateful machine

`L2/Eval`, `L2/Subst`, `L2/Beta` refine PURE L1 functions.  From here on the L1 side is the
stateful machine `NM/S` (monad `NM.M St`, outcome `ok`/`out`/`err`), run under the policy
`Policy.trace tr` (`L2-ARCH.md` decision 8).

* `K`: the monad of the stateful L2 functions.  An outcome is `ok`, `out` (the probe budget ran
  out; the state after is kept, as in L1) or `err`; `ok` and `out` carry a GHOST list with one
  entry per point where the L1 run applies its policy (every table write): the origin table at
  that point, as L1 entries.  A computation can only append to it (`K.bind` concatenates), so
  "the policy of the run" is the trace that lists these entries in order.
* `Inv`: the store invariant, the tables of `eval`, hash-consed atoms, that the ids in the
  memo columns are value ids, and coverage (`RCov`, `L2/Cov.lean`: every closure row's frame
  covers its node, so every value id denotes a `Val.WF` value: `Inv.vwf`).
* `TRel env s t`: the L2 tables ARE the L1 tables of `t` (equal lists, read through `absV`).
* `Sim`: an L2 computation simulates an L1 computation: from related states, an `ok` (`out`)
  outcome of L2 whose ghost list the trace agrees with is an `ok` (`out`) outcome of L1 with
  related results and states, and the L1 clock has advanced by the length of the list.
  `Sim.bind`, `Sim.fix`, `Sim.weaken` are its rules; `sim_hook` is the origin hook (an `eval`
  of either copy followed by a policy point against `putOrgs`: L1 appends all origins of the
  evaluation, the trace keeps those the flat layer wrote); `sim_get*`, `sim_put*`, `sim_round`
  are the table operations.
-/

namespace NM.L2
open ConLeche

/-- The origin table at one policy point, as L1 has it. -/
abbrev Snap := List OrgE

/-- The outcome of a stateful L2 computation. -/
inductive Res (α : Type) where
  | ok (a : α) (s : State) (seg : List Snap)
  | out (s : State) (seg : List Snap)
  | err (e : Err)

/-- **The monad of the stateful L2 functions.** -/
def K (α : Type) : Type := State → Res α

/-- The origin column as L1 reads it (L1 appends, the column is consed). -/
def absOrg (s : State) : Snap := s.c.org.reverse.map (absO s)

namespace K
variable {α β : Type}

protected def pure (a : α) : K α := fun s => .ok a s []

protected def bind (x : K α) (f : α → K β) : K β := fun s =>
  match x s with
  | .ok a s1 seg1 =>
    match f a s1 with
    | .ok b s2 seg2 => .ok b s2 (seg1 ++ seg2)
    | .out s2 seg2 => .out s2 (seg1 ++ seg2)
    | .err e => .err e
  | .out s1 seg1 => .out s1 seg1
  | .err e => .err e

instance : Monad K where
  pure := K.pure
  bind := K.bind

def fail (e : Err) : K α := fun _ => .err e

/-- A computation on the stores and the tables of `eval` alone. -/
def lift (m : M α) : K α := fun s =>
  match m s with
  | .ok (a, s') => .ok a s' []
  | .error e => .err e

/-- A read of the state. -/
def read (f : State → α) : K α := fun s => .ok (f s) s []

/-- A policy point of L1 without a write of L2's own. -/
def snap : K Unit := fun s => .ok () s [absOrg s]

/-- **The origin hook**: a computation that may write origins (an `eval` of either copy),
then the policy point of L1's `putOrgs`. -/
def hook (m : M α) : K α := fun s =>
  match m s with
  | .ok (a, s') => .ok a s' [absOrg s']
  | .error e => .err e

/-- Run as a probe: "out of budget" is the answer `none`. -/
def probe (c : K α) : K (Option α) := fun s =>
  match c s with
  | .ok a s' seg => .ok (some a) s' seg
  | .out s' seg => .ok none s' seg
  | .err e => .err e

end K

/-- The trace names the policy points of a segment that starts at clock `c`. -/
def AgreeSeg (tr : Nat → Option Snap) (c : Nat) (seg : List Snap) : Prop :=
  ∀ i x, seg[i]? = some x → tr (c + i) = some x

theorem AgreeSeg.left {tr : Nat → Option Snap} {c : Nat} {a b : List Snap}
    (h : AgreeSeg tr c (a ++ b)) : AgreeSeg tr c a := fun i x hx =>
  h i x (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]; exact hx)

theorem AgreeSeg.right {tr : Nat → Option Snap} {c : Nat} {a b : List Snap}
    (h : AgreeSeg tr c (a ++ b)) : AgreeSeg tr (c + a.length) b := fun i x hx => by
  have := h (a.length + i) x (by
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hx)
  rwa [Nat.add_assoc]

/-! ## The invariant and the table relation -/

/-- The id `v` is a value id and denotes `x`. -/
def VR (s : State) (v : Nat) (x : Val) : Prop := VOK s v ∧ absV s v = x

/-- The same for lists. -/
def VRs (s : State) (vs : List Nat) (xs : List Val) : Prop :=
  (∀ v ∈ vs, VOK s v) ∧ vs.map (absV s) = xs

/-! ## Rows, and the fixed points of the columns `wcc` and `w` -/

def VRec.kind : VRec → Nat
  | .none => 0
  | .sort _ => 1
  | .lit _ _ => 2
  | .const _ _ => 3
  | .var _ _ => 4
  | .lam _ _ => 5
  | .pi _ _ => 6
  | .app _ _ => 7
  | .proj _ _ _ => 8
  | .thunk _ _ => 9

/-- `redTag` and `whnfTag` on the constructor number. -/
def redK (k : Nat) : Bool := k == 7 || k == 8 || k == 9
def whnfK (k : Nat) : Bool := !(k == 7 || k == 8 || k == 9 || k == 3)


/-- **`r` is a fixed point of the column `wcc`**: not reducible by its tag, or the column holds
`r` for `r`.  Every id the column holds is one (`Inv.fixC`), so `whnf_core` of a result of
`whnf_core` is a read (L2-ARCH decision 12 (b)). -/
def FixC (s : State) (r : Nat) : Prop :=
  redK (rowD s r).kind = false ∨ assoc r s.c.t.wcc = some r

/-- The same for the column `w` and `whnf`. -/
def FixW (s : State) (r : Nat) : Prop :=
  whnfK (rowD s r).kind = true ∨ assoc r s.c.t.w = some r

theorem rowD_le {s s' : State} (hle : s.Le s') {v : Nat} (hv : v < s.vals.size) :
    rowD s' v = rowD s v := by
  obtain ⟨r, hr⟩ := get_of_lt hv
  rw [rowD_of hr, rowD_of (hle.vals v r hr)]

theorem FixC.mono {s s' : State} {v : Nat} (hle : s.Le s') (hv : v < s.vals.size)
    (h : FixC s v) : FixC s' v :=
  h.elim (fun h => .inl (by rw [rowD_le hle hv]; exact h)) fun h => .inr (hle.wcc _ _ h)

theorem FixW.mono {s s' : State} {v : Nat} (hle : s.Le s') (hv : v < s.vals.size)
    (h : FixW s v) : FixW s' v :=
  h.elim (fun h => .inl (by rw [rowD_le hle hv]; exact h)) fun h => .inr (hle.w _ _ h)

/-- A column write that keeps what the column holds: the key is new, or it holds this id. -/
theorem assoc_cons_keep {v r : Nat} {l : List (Nat × Nat)}
    (hg : assoc v l = none ∨ assoc v l = some r) {k r' : Nat} (h : assoc k l = some r') :
    assoc k ((v, r) :: l) = some r' := by
  rw [assoc]
  split
  · rename_i hk
    subst hk
    rcases hg with hg | hg
    · rw [hg] at h; exact nomatch h
    · rw [hg] at h; exact h
  · exact h

theorem assoc_cons_self {v r : Nat} {l : List (Nat × Nat)} : assoc v ((v, r) :: l) = some r := by
  simp [assoc]

/-- **The invariant of the stateful L2 machine.** -/
structure Inv (s : State) : Prop where
  wf : s.WF
  cok : s.COK
  inj : s.atoms.Inj
  wcc : ∀ p ∈ s.c.t.wcc, VOK s p.1 ∧ VOK s p.2
  w : ∀ p ∈ s.c.t.w, VOK s p.1 ∧ VOK s p.2
  red : ∀ p ∈ s.c.t.red, VOK s p.1 ∧ VOK s p.2
  unf : ∀ p ∈ s.c.t.unf, VOK s p.1 ∧ VOK s p.2
  ty : TyInv s
  cov : RCov s
  fixC : ∀ (k r : Nat), assoc k s.c.t.wcc = some r → FixC s r
  fixW : ∀ (k r : Nat), assoc k s.c.t.w = some r → FixW s r

/-- **Every value id denotes a well-formed value.** -/
theorem Inv.vwf {s : State} (h : Inv s) (v : Nat) : (absV s v).WF := h.cov.wf h.wf v

def absP (s : State) (p : Nat × Nat) : Val × Val := (absV s p.1, absV s p.2)

/-- `CKIND` of a stored constant. -/
def kindOf : Option ConstantInfo → Nat
  | none => 0
  | some (.axiomInfo _) => 1
  | some (.defnInfo ..) => 2
  | some (.thmInfo _) => 3
  | some (.indInfo ..) => 4
  | some (.ctorInfo ..) => 5
  | some (.recInfo ..) => 6

/-- A node list against a term list, entry for entry. -/
def NRs (a : Atoms) (ns : Array NEnt) : List Nat → List Expr → Prop
  | [], [] => True
  | n :: l, e :: l' => (n < ns.size ∧ absN a ns n = e) ∧ NRs a ns l l'
  | _, _ => False

/-- **The firing mode of a rule's row** (`RFIRE`, `RLVLS`, the pins) against the stored rule:
mode 0 at a plain rule; mode 1 with the level list and the pin nodes at a nested rule; mode 2
with the level list at a rule with stored levels. -/
def FireR (a : Atoms) (ns : Array NEnt) (re : RuleEnt) (rl : RecRule) : Prop :=
  match rl.fire with
  | .plain => re.fire = 0
  | .nested lvls pins => re.fire = 1 ∧ (re.lvls < a.nls ∧ a.lvls re.lvls = lvls) ∧
      NRs a ns re.pins pins
  | .levels lvls => re.fire = 2 ∧ re.lvls < a.nls ∧ a.lvls re.lvls = lvls

/-- The rules of a recursor's row against the stored rules: the same constructors in the same
order, the field counts, the body node denotes the right-hand side under its lambdas, and the
firing mode. -/
def RulesR (a : Atoms) (ns : Array NEnt) (rP : Nat) : List RuleEnt → List RecRule → Prop
  | [], [] => True
  | re :: l, rl :: l' =>
    (a.name re.ctor = rl.ctor ∧ re.nfields = rl.nfields ∧ re.body < ns.size ∧
      absN a ns re.body = rl.rhs.lamBody (rP + rl.nfields) ∧ FireR a ns re rl) ∧
      RulesR a ns rP l l'
  | _, _ => False

theorem NRs.mono {s s' : State} (hwf : s.WF) (hle : s.Le s') :
    ∀ {l : List Nat} {l' : List Expr}, NRs s.atoms s.nodes l l' → NRs s'.atoms s'.nodes l l'
  | [], [], _ => trivial
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | n :: l, e :: l', ⟨⟨h1, h2⟩, h⟩ => by
    obtain ⟨en, hen⟩ := get_of_lt h1
    exact ⟨⟨lt_of_get (hle.nodes _ en hen), by rw [absN_le hwf hle h1]; exact h2⟩,
      NRs.mono hwf hle h⟩

theorem FireR.mono {s s' : State} (hwf : s.WF) (hle : s.Le s') {re : RuleEnt} {rl : RecRule}
    (h : FireR s.atoms s.nodes re rl) : FireR s'.atoms s'.nodes re rl := by
  unfold FireR at h ⊢
  split
  · rename_i hf; rw [hf] at h; exact h
  · rename_i lvls pins hf
    rw [hf] at h
    obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := h
    exact ⟨h1, ⟨Nat.lt_of_lt_of_le h2 hle.atoms.nls, by rw [hle.atoms.lvls _ h2]; exact h3⟩,
      h4.mono hwf hle⟩
  · rename_i lvls hf
    rw [hf] at h
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨h1, Nat.lt_of_lt_of_le h2 hle.atoms.nls, by rw [hle.atoms.lvls _ h2]; exact h3⟩

theorem RulesR.mono {s s' : State} (hwf : s.WF) (hle : s.Le s') {rP : Nat} :
    ∀ {l : List RuleEnt} {l' : List RecRule}, RulesR s.atoms s.nodes rP l l' →
      RulesR s'.atoms s'.nodes rP l l'
  | [], [], _ => trivial
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | re :: l, rl :: l', ⟨⟨h1, h2, h3, h4, h5⟩, h⟩ => by
    obtain ⟨e, he⟩ := get_of_lt h3
    exact ⟨⟨by rw [hle.atoms.name]; exact h1, h2, lt_of_get (hle.nodes _ e he),
      by rw [absN_le hwf hle h3]; exact h4, h5.mono hwf hle⟩, RulesR.mono hwf hle h⟩

/-- A rule found by constructor id is the rule found by the constructor's name. -/
theorem RulesR.find {a : Atoms} (hinj : a.Inj) {ns : Array NEnt} {rP cj : Nat} :
    ∀ {l : List RuleEnt} {l' : List RecRule}, RulesR a ns rP l l' →
      match l.find? (fun re => re.ctor == cj), l'.find? (fun r' => r'.ctor == a.name cj) with
      | some re, some rl => a.name re.ctor = rl.ctor ∧ re.nfields = rl.nfields ∧
          re.body < ns.size ∧ absN a ns re.body = rl.rhs.lamBody (rP + rl.nfields) ∧
          FireR a ns re rl
      | none, none => True
      | _, _ => False
  | [], [], _ => trivial
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | re :: l, rl :: l', ⟨hr, h⟩ => by
    have ih := RulesR.find hinj (cj := cj) h
    by_cases hc : re.ctor = cj
    · have hc' : rl.ctor = a.name cj := by rw [← hr.1, hc]
      simp only [List.find?_cons, hc, hc', beq_self_eq_true]
      exact ⟨trivial, hr.2⟩
    · have hc' : rl.ctor ≠ a.name cj := fun h' => hc (hinj.name _ _ (hr.1.trans h'))
      simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hc, beq_eq_false_iff_ne.mpr hc']
      exact ih

/-- Is the hint of a definition `regular`? (`CF_REGULAR`.) -/
def hintReg : ReducibilityHint → Bool
  | .regular _ => true
  | _ => false

/-- **The constant table against the L1 environment** (on the components of the state it
reads: names, nodes).  The environment is well formed; the kind of every id is the kind of the
constant of its name; a definition's row holds its level parameters and the node of its value;
a constructor's `arity` counts the leading `∀` of its type; a structure's row holds its
projection table exactly when the environment has one; the literal flags are the
environment's. -/
structure CtOK' (env : Env) (ct : CTab) (cfg : LitCfg) (a : Atoms) (ns : Array NEnt) :
    Prop where
  wf : EnvWF env
  natLit : cfg.natLit = natLitStored env
  byteLit : cfg.byteLit = byteLitStored env
  kind : ∀ c, (ct c).kind = kindOf (env.find? (a.name c))
  defn : ∀ c cv value hint, env.find? (a.name c) = some (.defnInfo cv value hint) →
    (ct c).lps = cv.levelParams ∧ (ct c).nlps = cv.levelParams.length ∧ (ct c).val < ns.size ∧
      absN a ns (ct c).val = value
  ctor : ∀ c cv np nf ind, env.find? (a.name c) = some (.ctorInfo cv np nf ind) →
    (ct c).cnp = np ∧ (ct c).cnf = nf ∧
      ∀ n, n ≤ (ct c).arity ↔ (Expr.peelPis n cv.type).isSome = true
  recr : ∀ c cv mI rP isK rules, env.find? (a.name c) = some (.recInfo cv mI rP isK rules) →
    (ct c).lps = cv.levelParams ∧ (ct c).nlps = cv.levelParams.length ∧ (ct c).mi = mI ∧
      (ct c).rp = rP ∧ (∀ n, n ≤ (ct c).arity ↔ (Expr.peelPis n cv.type).isSome = true) ∧
      RulesR a ns rP (ct c).rules rules
  tbl : ∀ c,
    match (ct c).tbl, env.findTable? (a.name c) with
    | some (tc, np, nf, nl), some t =>
      a.name tc = t.ctor ∧ np = t.numParams ∧ nf = t.numFields ∧ nl = t.levelParams.length
    | none, none => True
    | _, _ => False
  strOk : cfg.strOk = (strLitStored env && strTableOk env)
  bytesOk : cfg.bytesOk = (byteLitStored env && byteTableOk env)
  natTy : a.name cfg.natTy = natName
  strTy : a.name cfg.strTy = stringName
  bytesTy : a.name cfg.bytesTy = byteArrayName
  /-- `G_P_BOOL_TRUE`, `G_P_BOOL_FALSE` -/
  boolT : a.name cfg.boolTrue = boolTrueName
  boolF : a.name cfg.boolFalse = boolFalseName
  /-- `CRANK`, `CF_REGULAR`: the rank and the kind of a definition's hint -/
  hint : ∀ c cv value hint, env.find? (a.name c) = some (.defnInfo cv value hint) →
    (ct c).rank = hintRank hint ∧ (ct c).reg = hintReg hint
  /-- an inductive's row: `CLPS`, `CNLPS`, `CF_ETA` -/
  ind : ∀ c cv caps, env.find? (a.name c) = some (.indInfo cv caps) →
    (ct c).lps = cv.levelParams ∧ (ct c).nlps = cv.levelParams.length ∧ (ct c).eta = caps.eta
  /-- `CLPS` of a constructor -/
  clps : ∀ c cv np nf ind, env.find? (a.name c) = some (.ctorInfo cv np nf ind) →
    (ct c).lps = cv.levelParams
  /-- `CNLPS`, `CTY` of a constructor -/
  cty : ∀ c cv np nf ind, env.find? (a.name c) = some (.ctorInfo cv np nf ind) →
    (ct c).nlps = cv.levelParams.length ∧ (ct c).ty < ns.size ∧ absN a ns (ct c).ty = cv.type
  /-- `CINDUCT` of a constructor -/
  induct : ∀ c cv np nf ind, env.find? (a.name c) = some (.ctorInfo cv np nf ind) →
    a.name (ct c).induct = ind
  /-- the never-zero flag of an inductive -/
  nz : ∀ c cv caps, env.find? (a.name c) = some (.indInfo cv caps) →
    (ct c).nz = caps.neverZero
  /-- the guard of the old string-literal rule, and the constants of the constructor forms of
  literals -/
  lits : cfg.ofList = ofListOn env ∧ a.name cfg.charC = charName ∧
    a.name cfg.charOfNat = charOfNatName ∧ a.name cfg.listNil = listNilName ∧
    a.name cfg.listCons = listConsName ∧ a.name cfg.strOfList = stringOfListName ∧
    a.name cfg.uint8 = uint8Name ∧ a.name cfg.uint8OfNat = uint8OfNatName ∧
    a.name cfg.arrayMk = arrayMkName
  /-- every constant's row (`fe_inst`): `CLPS`, `CNLPS`, `CTY`, `CARITY` (the leading `∀` of the
  type, counted on the node) and `CRESSORT` (the level of the sort under them, or none) -/
  gen : ∀ c ci, env.find? (a.name c) = some ci →
    (ct c).lps = ci.toConstantVal.levelParams ∧
    (ct c).nlps = ci.toConstantVal.levelParams.length ∧
    (ct c).ty < ns.size ∧ absN a ns (ct c).ty = ci.toConstantVal.type ∧
    (ct c).arity = piCount ci.toConstantVal.type ∧
    match (ct c).res with
    | some l => l < a.nl ∧ formerResSort ci.toConstantVal.type = some (a.lvl l)
    | none => formerResSort ci.toConstantVal.type = none
  /-- `CTBODIES`, `CTNBODIES`: every field body of a structure's table is stored, as a node -/
  bodies : ∀ c t, env.findTable? (a.name c) = some t →
    (ct c).bodies.length = t.bodies.size ∧
    ∀ i n, (ct c).bodies[i]? = some n →
      n < ns.size ∧ absN a ns n = t.bodies.getD i default
  /-- `CNPARAMS`, `CNIDX` and the constructors of an inductive -/
  icaps : ∀ c cv caps, env.find? (a.name c) = some (.indInfo cv caps) →
    (ct c).inp = caps.nparams ∧ (ct c).nidx = caps.nIdx ∧ (ct c).cts.map a.name = caps.ctors
  /-- `CTLPS`: the level parameters of a structure's table are the row's `CLPS` -/
  tlps : ∀ c t, env.findTable? (a.name c) = some t → (ct c).lps = t.levelParams
  /-- `CF_ISK` of a recursor -/
  isk : ∀ c cv mI rP isK rules, env.find? (a.name c) = some (.recInfo cv mI rP isK rules) →
    (ct c).isk = isK
  /-- `G_P_NAT_ZERO`, `G_P_NAT_SUCC` -/
  natC : a.name cfg.natZero = natZeroName ∧ a.name cfg.natSucc = natSuccName

/-- The constant table of a state against the environment. -/
def CtOK (env : Env) (s : State) : Prop := CtOK' env s.ct s.cfg s.atoms s.nodes

theorem CtOK.mono {env : Env} {s s' : State} (h : CtOK env s) (hwf : s.WF) (hle : s.Le s') :
    CtOK env s' := by
  unfold CtOK at *
  rw [hle.ct, hle.cfg]
  refine ⟨h.wf, h.natLit, h.byteLit, ?_, ?_, ?_, ?_, ?_, h.strOk, h.bytesOk, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hle.atoms.name]; exact h.isk,
    by rw [hle.atoms.name]; exact h.natC⟩
  iterate 7 rotate_right
  · rw [hle.atoms.name]; exact h.induct
  · rw [hle.atoms.name]; exact h.nz
  · rw [hle.atoms.name]; exact h.lits
  · rw [hle.atoms.name]
    intro c ci hf
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.gen c ci hf
    obtain ⟨e, he⟩ := get_of_lt h3
    refine ⟨h1, h2, lt_of_get (hle.nodes _ e he), by rw [absN_le hwf hle h3]; exact h4, h5, ?_⟩
    cases hr : (s.ct c).res with
    | none => rw [hr] at h6; exact h6
    | some l =>
      rw [hr] at h6
      exact ⟨Nat.lt_of_lt_of_le h6.1 hle.atoms.nl, by rw [hle.atoms.lvl l h6.1]; exact h6.2⟩
  · rw [hle.atoms.name]
    intro c t hf
    obtain ⟨h1, h2⟩ := h.bodies c t hf
    refine ⟨h1, fun i n hn => ?_⟩
    obtain ⟨h4, h5⟩ := h2 i n hn
    obtain ⟨e, he⟩ := get_of_lt h4
    exact ⟨lt_of_get (hle.nodes _ e he), by rw [absN_le hwf hle h4]; exact h5⟩
  · rw [hle.atoms.name]; exact h.icaps
  · rw [hle.atoms.name]; exact h.tlps
  · rw [hle.atoms.name]; exact h.kind
  · rw [hle.atoms.name]
    intro c cv value hint hf
    obtain ⟨h1, h2, h3, h4⟩ := h.defn c cv value hint hf
    obtain ⟨e, he⟩ := get_of_lt h3
    exact ⟨h1, h2, lt_of_get (hle.nodes _ e he), by rw [absN_le hwf hle h3]; exact h4⟩
  · rw [hle.atoms.name]; exact h.ctor
  · rw [hle.atoms.name]
    intro c cv mI rP isK rules hf
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.recr c cv mI rP isK rules hf
    exact ⟨h1, h2, h3, h4, h5, h6.mono hwf hle⟩
  · rw [hle.atoms.name]; exact h.tbl
  · rw [hle.atoms.name]; exact h.natTy
  · rw [hle.atoms.name]; exact h.strTy
  · rw [hle.atoms.name]; exact h.bytesTy
  · rw [hle.atoms.name]; exact h.boolT
  · rw [hle.atoms.name]; exact h.boolF
  · rw [hle.atoms.name]; exact h.hint
  · rw [hle.atoms.name]; exact h.ind
  · rw [hle.atoms.name]; exact h.clps
  · rw [hle.atoms.name]
    intro c cv np nf ind hf
    obtain ⟨h1, h2, h3⟩ := h.cty c cv np nf ind hf
    obtain ⟨e, he⟩ := get_of_lt h2
    exact ⟨h1, lt_of_get (hle.nodes _ e he), by rw [absN_le hwf hle h2]; exact h3⟩

/-- **The table relation**: the memo columns and the origin column are L1's tables, entry for
entry; the budgets are equal.  `dred`: a key of `red` unfolds (L1 tests `deltaStep` before it
reads the memo, the flat machine after).  `unf`: the column `VUNF` holds bodies of `deltaBody`
(a pure-function cache; stated here because its row mentions the environment). -/
structure TRel (env : Env) (s : State) (t : St) : Prop where
  wcc : t.wcc = s.c.t.wcc.map (absP s)
  w : t.w = s.c.t.w.map (absP s)
  red : t.red = s.c.t.red.map (absP s)
  org : t.org = absOrg s
  burn : t.burn = s.c.t.burn
  dred : ∀ p ∈ s.c.t.red, (deltaStep env (absV s p.1)).isSome = true
  unf : ∀ p ∈ s.c.t.unf, ∃ c us, absV s p.1 = .const c us ∧
    deltaBody env c us = some (absV s p.2)
  ct : CtOK env s
  ty : TyRel s t

theorem VR.mono {s s' : State} {v : Nat} {x : Val} (hwf : s.WF) (hle : s.Le s') (h : VR s v x) :
    VR s' v x := ⟨h.1.mono hle, by rw [absV_le' hwf hle h.1.2]; exact h.2⟩

theorem VRs.mono {s s' : State} {vs : List Nat} {xs : List Val} (hwf : s.WF) (hle : s.Le s')
    (h : VRs s vs xs) : VRs s' vs xs :=
  ⟨fun v hv => (h.1 v hv).mono hle, by
    rw [List.map_congr_left fun v hv => absV_le' hwf hle (h.1 v hv).2]; exact h.2⟩

theorem absOrg_le {s s' : State} (hwf : s.WF) (hc : s.COK) (hle : s.Le s')
    (ho : s'.c.org = s.c.org) : absOrg s' = absOrg s := by
  unfold absOrg
  rw [ho]
  exact List.map_congr_left fun p hp => absO_le hwf hle (hc.org p (List.mem_reverse.mp hp))

/-- The invariant after a growth of the stores that leaves the memo columns alone. -/
theorem Inv.grow {s s' : State} (h : Inv s) (hle : s.Le s') (hwf : s'.WF) (hc : s'.COK)
    (hinj : s'.atoms.Inj) (ht : s'.c.t = s.c.t) (hcov : RCov s') : Inv s' := by
  refine ⟨hwf, hc, hinj, ?_, ?_, ?_, ?_, h.ty.grow h.wf hle ht, hcov, ?_, ?_⟩ <;> rw [ht]
  · exact fun p hp => ⟨(h.wcc p hp).1.mono hle, (h.wcc p hp).2.mono hle⟩
  · exact fun p hp => ⟨(h.w p hp).1.mono hle, (h.w p hp).2.mono hle⟩
  · exact fun p hp => ⟨(h.red p hp).1.mono hle, (h.red p hp).2.mono hle⟩
  · exact fun p hp => ⟨(h.unf p hp).1.mono hle, (h.unf p hp).2.mono hle⟩
  · exact fun k r hk => (h.fixC k r hk).mono hle (h.wcc _ (assoc_mem hk)).2.2
  · exact fun k r hk => (h.fixW k r hk).mono hle (h.w _ (assoc_mem hk)).2.2

theorem absP_le {s s' : State} (hwf : s.WF) (hle : s.Le s') {l : List (Nat × Nat)}
    (hl : ∀ p ∈ l, VOK s p.1 ∧ VOK s p.2) : l.map (absP s') = l.map (absP s) :=
  List.map_congr_left fun p hp => by
    unfold absP
    rw [absV_le' hwf hle (hl p hp).1.2, absV_le' hwf hle (hl p hp).2.2]

/-- The relation after a growth that leaves the memo columns and the origin column alone. -/
theorem TRel.grow {env : Env} {s s' : State} {t : St} (hI : Inv s) (h : TRel env s t)
    (hle : s.Le s') (ht : s'.c.t = s.c.t) (ho : s'.c.org = s.c.org) : TRel env s' t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h.ct.mono hI.wf hle, h.ty.grow hI.wf hI.ty hle ht⟩
  · rw [ht, absP_le hI.wf hle hI.wcc]; exact h.wcc
  · rw [ht, absP_le hI.wf hle hI.w]; exact h.w
  · rw [ht, absP_le hI.wf hle hI.red]; exact h.red
  · rw [absOrg_le hI.wf hI.cok hle ho]; exact h.org
  · rw [ht]; exact h.burn
  · rw [ht]
    intro p hp
    rw [absV_le' hI.wf hle (hI.red p hp).1.2]
    exact h.dred p hp
  · rw [ht]
    intro p hp
    rw [absV_le' hI.wf hle (hI.unf p hp).1.2, absV_le' hI.wf hle (hI.unf p hp).2.2]
    exact h.unf p hp

/-! ## The simulation relation -/

/-- **`m2` simulates `mS`** under the trace `tr`, from states with `pre`, with results related
by `R`. -/
def Sim {α β : Type} (env : Env) (tr : Nat → Option Snap) (pre : State → Prop) (m2 : K α)
    (mS : NM.M St β) (R : State → α → β → Prop) : Prop :=
  ∀ s t, Inv s → pre s → TRel env s t →
    match m2 s with
    | .ok a s' seg => AgreeSeg tr t.clk seg →
      Inv s' ∧ s.Le s' ∧ ∃ b t', mS t = .ok b t' ∧ TRel env s' t' ∧
        t'.clk = t.clk + seg.length ∧ R s' a b
    | .out s' seg => AgreeSeg tr t.clk seg →
      Inv s' ∧ s.Le s' ∧ ∃ t', mS t = .out t' ∧ TRel env s' t' ∧ t'.clk = t.clk + seg.length
    | .err _ => True

section Rules
variable {α β γ δ : Type} {env : Env} {tr : Nat → Option Snap}

/-- The start state may be fixed (so that what `pre` says of it can rewrite the L1 side). -/
theorem Sim.fix {pre : State → Prop} {m2 : K α} {mS : NM.M St β} {R : State → α → β → Prop}
    (h : ∀ s0, Inv s0 → pre s0 → Sim env tr (fun s => s = s0) m2 mS R) : Sim env tr pre m2 mS R :=
  fun s t hI hp hT => h s hI hp s t hI rfl hT

theorem Sim.weaken {pre pre' : State → Prop} {m2 : K α} {mS : NM.M St β}
    {R R' : State → α → β → Prop} (h : Sim env tr pre' m2 mS R')
    (hp : ∀ s, Inv s → pre s → pre' s) (hR : ∀ s a b, Inv s → R' s a b → R s a b) :
    Sim env tr pre m2 mS R := by
  intro s t hI hpre hT
  have h1 := h s t hI (hp s hI hpre) hT
  cases hm : m2 s with
  | ok a s' seg =>
    rw [hm] at h1
    intro hag
    obtain ⟨hI', hle, b, t', e, hT', hc, hr⟩ := h1 hag
    exact ⟨hI', hle, b, t', e, hT', hc, hR _ _ _ hI' hr⟩
  | out s' seg => rw [hm] at h1; exact h1
  | err e => trivial

theorem Sim.pre {pre pre' : State → Prop} {m2 : K α} {mS : NM.M St β}
    {R : State → α → β → Prop} (h : Sim env tr pre' m2 mS R)
    (hp : ∀ s, Inv s → pre s → pre' s) : Sim env tr pre m2 mS R :=
  h.weaken hp fun _ _ _ _ hr => hr

theorem Sim.pure {pre : State → Prop} {a : α} {b : β} {R : State → α → β → Prop}
    (h : ∀ s, Inv s → pre s → R s a b) :
    Sim env tr pre (Pure.pure a : K α) (Pure.pure b : NM.M St β) R :=
  fun s t hI hp hT _ => ⟨hI, .refl _, b, t, rfl, hT, rfl, h s hI hp⟩

/-- L2 fails: nothing is claimed. -/
theorem Sim.fail {pre : State → Prop} {e : Err} {mS : NM.M St β} {R : State → α → β → Prop} :
    Sim env tr pre (K.fail e : K α) mS R := fun _ _ _ _ _ => trivial

theorem K.bind_eq (x : K α) (f : α → K γ) (s : State) : (x >>= f) s = K.bind x f s := rfl

theorem Sim.bind {pre : State → Prop} {m2 : K α} {mS : NM.M St β} {f2 : α → K γ}
    {fS : β → NM.M St δ} {R : State → α → β → Prop} {Q : State → γ → δ → Prop}
    (h1 : Sim env tr pre m2 mS R)
    (h2 : ∀ a b, Sim env tr (fun s1 => R s1 a b ∧ ∃ s0, Inv s0 ∧ pre s0 ∧ s0.Le s1)
      (f2 a) (fS b) Q) :
    Sim env tr pre (m2 >>= f2) (mS >>= fS) Q := by
  intro s t hI hp hT
  have g1 := h1 s t hI hp hT
  rw [K.bind_eq]
  unfold K.bind
  cases hm : m2 s with
  | err e => trivial
  | out s1 seg1 =>
    rw [hm] at g1
    intro hag
    obtain ⟨hI1, hle1, t1, e1, hT1, hc1⟩ := g1 hag
    refine ⟨hI1, hle1, t1, ?_, hT1, hc1⟩
    show M.bind mS fS t = _
    unfold M.bind
    rw [e1]
  | ok a s1 seg1 =>
    rw [hm] at g1
    dsimp only
    cases hf : f2 a s1 with
    | err e => trivial
    | out s2 seg2 =>
      intro hag
      obtain ⟨hI1, hle1, b, t1, e1, hT1, hc1, hr1⟩ := g1 hag.left
      have g2 := h2 a b s1 t1 hI1 ⟨hr1, s, hI, hp, hle1⟩ hT1
      rw [hf] at g2
      obtain ⟨hI2, hle2, t2, e2, hT2, hc2⟩ := g2 (hc1 ▸ hag.right)
      refine ⟨hI2, hle1.trans hle2, t2, ?_, hT2, by
        rw [hc2, hc1, List.length_append, Nat.add_assoc]⟩
      show M.bind mS fS t = _
      unfold M.bind
      rw [e1]
      exact e2
    | ok c s2 seg2 =>
      intro hag
      obtain ⟨hI1, hle1, b, t1, e1, hT1, hc1, hr1⟩ := g1 hag.left
      have g2 := h2 a b s1 t1 hI1 ⟨hr1, s, hI, hp, hle1⟩ hT1
      rw [hf] at g2
      obtain ⟨hI2, hle2, d, t2, e2, hT2, hc2, hr2⟩ := g2 (hc1 ▸ hag.right)
      refine ⟨hI2, hle1.trans hle2, d, t2, ?_, hT2, by
        rw [hc2, hc1, List.length_append, Nat.add_assoc], hr2⟩
      show M.bind mS fS t = _
      unfold M.bind
      rw [e1]
      exact e2

/-- A read of the L2 state, with nothing on the L1 side: the rest runs from the same state. -/
theorem Sim.readL {pre : State → Prop} {f : State → α} {f2 : α → K γ} {mS : NM.M St δ}
    {Q : State → γ → δ → Prop}
    (h : ∀ s0, Inv s0 → pre s0 → Sim env tr (fun s => s = s0) (f2 (f s0)) mS Q) :
    Sim env tr pre (K.read f >>= f2) mS Q := by
  intro s t hI hp hT
  have g := h s hI hp s t hI rfl hT
  rw [K.bind_eq]
  unfold K.bind K.read
  dsimp only
  cases hf : f2 (f s) s with
  | err e => trivial
  | out s' seg => rw [hf] at g; exact g
  | ok c s' seg => rw [hf] at g; exact g

/-- An L2 step against a PURE L1 value `b` that the L1 side does not bind (it matches on it,
or does not compute it at all). -/
theorem Sim.bindL {pre : State → Prop} {m2 : K α} {f2 : α → K γ} {mS : NM.M St δ} {b : β}
    {R : State → α → β → Prop} {Q : State → γ → δ → Prop}
    (h1 : Sim env tr pre m2 (Pure.pure b : NM.M St β) R)
    (h2 : ∀ a, Sim env tr (fun s1 => R s1 a b ∧ ∃ s0, Inv s0 ∧ pre s0 ∧ s0.Le s1) (f2 a) mS Q) :
    Sim env tr pre (m2 >>= f2) mS Q := by
  have h1' : Sim env tr pre m2 (Pure.pure b : NM.M St β) fun s a b' => b' = b ∧ R s a b := by
    intro s t hI hp hT
    have g := h1 s t hI hp hT
    cases hm : m2 s with
    | err e => trivial
    | out s' seg => rw [hm] at g; exact g
    | ok a s' seg =>
      rw [hm] at g
      intro hag
      obtain ⟨hI', hle, b0, t', e, hT', hc, hr⟩ := g hag
      cases e
      exact ⟨hI', hle, b, t, rfl, hT', hc, rfl, hr⟩
  exact Sim.bind (fS := fun _ => mS) h1' fun a b' =>
    Sim.fix fun s1 _ hp1 => (h2 a).pre (by rintro s _ rfl; exact ⟨hp1.1.1 ▸ hp1.1.2, hp1.2⟩)

/-- **The L1 side may be replaced by a computation that agrees with it on the related
states** (an L1 step that is a read there, and that the flat machine does not perform). -/
theorem Sim.stepS {pre : State → Prop} {m2 : K α} {mS mS' : NM.M St β}
    {R : State → α → β → Prop}
    (he : ∀ s t, Inv s → pre s → TRel env s t → mS t = mS' t)
    (h : Sim env tr pre m2 mS' R) : Sim env tr pre m2 mS R := by
  intro s t hI hp hT
  have g := h s t hI hp hT
  rw [he s t hI hp hT]
  exact g

/-- A read of the L2 state against a pure L1 value. -/
theorem Sim.read {pre : State → Prop} {f : State → α} {b : β} {R : State → α → β → Prop}
    (h : ∀ s, Inv s → pre s → R s (f s) b) :
    Sim env tr pre (K.read f) (Pure.pure b : NM.M St β) R :=
  fun s t hI hp hT _ => ⟨hI, .refl _, b, t, rfl, hT, rfl, h s hI hp⟩

/-- **A computation on the stores alone against a pure L1 value**: it must keep the invariants
(coverage included) and leave the memo columns and the origin column alone. -/
theorem Sim.lift {pre : State → Prop} {m : M α} {b : β} {R : State → α → β → Prop}
    (h : ∀ s a s', Inv s → pre s → m s = .ok (a, s') →
      s.Le s' ∧ s'.WF ∧ s'.COK ∧ s'.atoms.Inj ∧ s'.c.t = s.c.t ∧ s'.c.org = s.c.org ∧ RCov s' ∧
        R s' a b) :
    Sim env tr pre (K.lift m) (Pure.pure b : NM.M St β) R := by
  intro s t hI hp hT
  unfold K.lift
  cases hm : m s with
  | error e => trivial
  | ok p =>
    obtain ⟨a, s'⟩ := p
    obtain ⟨hle, hwf, hc, hinj, ht, ho, hcov, hr⟩ := h s a s' hI hp hm
    exact fun _ => ⟨hI.grow hle hwf hc hinj ht hcov, hle, b, t, rfl, hT.grow hI hle ht ho, rfl, hr⟩

end Rules

/-! ## The policy of a trace, at a policy point -/

theorem trace_f {tr : Nat → Option Snap} {st : St} {l : Snap} (h : tr st.clk = some l)
    (hsub : ∀ p ∈ l, p ∈ st.org) :
    (Policy.trace tr).f st = { st with clk := st.clk + 1, org := l } := by
  show ({ st with clk := st.clk + 1, org := match tr st.clk with
      | some l => if ∀ p ∈ l, p ∈ st.org then l else st.org
      | none => st.org } : St) = _
  rw [h]
  have : (if ∀ p ∈ l, p ∈ st.org then l else st.org) = l := by
    split
    · rfl
    · rename_i hn; exact absurd hsub hn
  simp only [this]

theorem agree_one {tr : Nat → Option Snap} {c : Nat} {x : Snap} (h : AgreeSeg tr c [x]) :
    tr c = some x := h 0 x rfl

section Hook
variable {α β : Type} {env : Env} {tr : Nat → Option Snap} {ops : AtomOps}

/-- **The origin hook.**  `m` (an `eval` of either copy, a β step, …) keeps the invariants and
writes only origins of the list `L`; then the policy point.  L1 appends `L` and applies the
policy, which keeps the entries the flat layer has. -/
theorem sim_hook (hk : ops.KeepsInj) {wr : Bool} {pre : State → Prop} {m : M α} {L : List OrgE}
    {R : State → α → Unit → Prop}
    (h : ∀ s a s', Inv s → pre s → m s = .ok (a, s') →
      s'.WF ∧ s'.COK ∧ RCov s' ∧ Fr ops wr s s' L ∧ R s' a ()) :
    Sim env tr pre (K.hook m) (putOrgs (Policy.trace tr) L) R := by
  intro s t hI hp hT
  unfold K.hook
  cases hm : m s with
  | error e => trivial
  | ok p =>
    obtain ⟨a, s'⟩ := p
    obtain ⟨hwf, hc, hcov, hfr, hr⟩ := h s a s' hI hp hm
    intro hag
    have hI' := hI.grow hfr.le hwf hc (hfr.inj hk hI.inj) hfr.t hcov
    obtain ⟨more, hmore, -, hin⟩ := hfr.org
    have hsub : ∀ p ∈ absOrg s', p ∈ t.org ++ L := by
      intro p hp
      unfold absOrg at hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      rw [hmore] at hq
      rcases List.mem_append.mp (List.mem_reverse.mp hq) with hq | hq
      · exact List.mem_append_right _ (hin q hq s' (.refl _))
      · refine List.mem_append_left _ ?_
        rw [hT.org, absO_le hI.wf hfr.le (hI.cok.org q hq)]
        exact List.mem_map.mpr ⟨q, List.mem_reverse.mpr hq, rfl⟩
    refine ⟨hI', hfr.le, (), { t with clk := t.clk + 1, org := absOrg s' }, ?_, ?_, rfl, hr⟩
    · show Out.ok () ((Policy.trace tr).f { t with org := t.org ++ L }) = _
      rw [trace_f (st := { t with org := t.org ++ L }) (agree_one hag) hsub]
    · refine ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_, hT.ct.mono hI.wf hfr.le,
        (hT.ty.grow hI.wf hI.ty hfr.le hfr.t).st rfl rfl rfl⟩
      · rw [hfr.t, absP_le hI.wf hfr.le hI.wcc]; exact hT.wcc
      · rw [hfr.t, absP_le hI.wf hfr.le hI.w]; exact hT.w
      · rw [hfr.t, absP_le hI.wf hfr.le hI.red]; exact hT.red
      · rw [hfr.t]; exact hT.burn
      · rw [hfr.t]
        intro p hp
        rw [absV_le' hI.wf hfr.le (hI.red p hp).1.2]
        exact hT.dred p hp
      · rw [hfr.t]
        intro p hp
        rw [absV_le' hI.wf hfr.le (hI.unf p hp).1.2, absV_le' hI.wf hfr.le (hI.unf p hp).2.2]
        exact hT.unf p hp

end Hook

/-! ## Table operations -/

/-- A change of the memo columns. -/
def setT (f : Tabs → Tabs) (s : State) : State := { s with c := { s.c with t := f s.c.t } }

theorem absV_setT (f : Tabs → Tabs) (s : State) : ∀ v, absV (setT f s) v = absV s v := by
  intro v
  induction v using Nat.strongRecOn with
  | _ v ih =>
    have hfn : (fun x => if _h : x < v then absV (setT f s) x else Val.dummy) =
        fun x => if _h : x < v then absV s x else Val.dummy := by
      funext x
      split
      · exact ih x ‹_›
      · rfl
    rw [absV, absV]
    show (match s.vals[v]? with
      | none => Val.dummy
      | some r => absRow s.atoms s.nodes s.frames
          (fun x => if _h : x < v then absV (setT f s) x else Val.dummy) r) = _
    rw [hfn]
    rfl

theorem absP_setT (f : Tabs → Tabs) (s : State) : absP (setT f s) = absP s := by
  funext p; unfold absP; rw [absV_setT, absV_setT]

theorem absOrg_setT (f : Tabs → Tabs) (s : State) : absOrg (setT f s) = absOrg s := by
  unfold absOrg
  refine List.map_congr_left fun p _ => ?_
  have hF : absF (setT f s) p.2.1 = absF s p.2.1 := by
    unfold absF
    rw [show absV (setT f s) = absV s from funext (absV_setT f s)]
    rfl
  show (absV (setT f s) p.1, absN s.atoms s.nodes p.2.2, (absF (setT f s) p.2.1).inst,
    (absF (setT f s) p.2.1).slots) = _
  rw [absV_setT, hF]
  rfl

theorem setT_spec {s : State} (hwf : s.WF) (hc : s.COK) (f : Tabs → Tabs)
    (hwcc : ∀ (k r : Nat), assoc k s.c.t.wcc = some r → assoc k (f s.c.t).wcc = some r := by
      exact fun _ _ h => h)
    (hw : ∀ (k r : Nat), assoc k s.c.t.w = some r → assoc k (f s.c.t).w = some r := by
      exact fun _ _ h => h) 
    (hd : ∀ p ∈ (f s.c.t).dom, p ∈ s.c.t.dom ∨ DomRow s p.1 p.2 := by exact fun _ h => .inl h) :
    s.Le (setT f s) ∧ (setT f s).WF ∧ (setT f s).COK := by
  obtain ⟨hle, hwf'⟩ := hwf.setC { s.c with t := f s.c.t } hwcc hw
  exact ⟨hle, hwf', fun p hp => (hc.ev p hp).mono hwf hle, fun p hp => (hc.lc p hp).mono hwf hle,
    fun p hp => (hc.cval p hp).mono hwf hle, fun p hp => (hc.org p hp).mono hwf hle,
    fun p hp => (hc.orgT p hp).mono hwf hle (hc.org p hp), fun p hp => (hc.evS p hp).mono hle,
    fun p hp => ((hd p hp).elim (hc.dom p) id).mono hwf hle, hc.orgE⟩

theorem absF_setT (f : Tabs → Tabs) (s : State) (x : Nat) : absF (setT f s) x = absF s x := by
  unfold absF
  rw [show absV (setT f s) = absV s from funext (absV_setT f s)]
  rfl

/-- Coverage does not read the memo columns. -/
theorem RCov.setT {s : State} (h : RCov s) (_hwf : s.WF) (f : Tabs → Tabs) :
    RCov (L2.setT f s) :=
  fun id r hr => by
    have h0 : RowCov s r := h id r hr
    cases r <;> first
      | trivial
      | (show Covers _ (absF (L2.setT f s) _).slots; rw [absF_setT]; exact h0)

theorem absKey_setT (f : Tabs → Tabs) (s : State) (k : TKey) :
    absKey (setT f s) k = absKey s k := by
  cases k with
  | val v => exact absV_setT f s v
  | node n x => show nodeVal _ (absF (setT f s) x) = _; rw [absF_setT]; rfl

theorem absT_setT (f : Tabs → Tabs) (s : State) (T : T2) : absT (setT f s) T = absT s T := by
  cases T with
  | val v => show TVal.val (absV (setT f s) v) = _; rw [absV_setT]; rfl
  | lamTy n x => show lamTyOf _ (absF (setT f s) x) = _; rw [absF_setT]; rfl

theorem absPend_setT (f : Tabs → Tabs) (s : State) (p : Pend2) :
    absPend (setT f s) p = absPend s p := by
  cases p with
  | none => rfl
  | some q =>
    show some ((absF (setT f s) q.2.1).slots, q.2.2.map fun p => (p.1, absV (setT f s) p.2)) = _
    rw [absF_setT, show absV (setT f s) = absV s from funext (absV_setT f s)]
    rfl

theorem absIo_setT (f : Tabs → Tabs) (s : State) : absIo (setT f s) = absIo s := by
  funext p; unfold absIo; rw [absKey_setT, absV_setT]

theorem absTf_setT (f : Tabs → Tabs) (s : State) : absTf (setT f s) = absTf s := by
  funext p; unfold absTf absTP; rw [absKey_setT, absT_setT, absPend_setT]

theorem absCk_setT (f : Tabs → Tabs) (s : State) : absCk (setT f s) = absCk s := by
  funext p; unfold absCk absCkK; rw [absKey_setT, absV_setT]

theorem KOK.setT {s : State} {k : TKey} (h : KOK s k) (f : Tabs → Tabs) : KOK (setT f s) k := by
  cases k <;> exact h

theorem TOK.setT {s : State} {T : T2} (h : TOK s T) (f : Tabs → Tabs) : TOK (setT f s) T := by
  cases T with
  | val v => exact h
  | lamTy n x =>
    refine ⟨h.1, h.2.1, ?_⟩
    show Covers _ (absF (L2.setT f s) x).slots
    rw [absF_setT]
    exact h.2.2

theorem POK.setT {s : State} {p : Pend2} (h : POK s p) (f : Tabs → Tabs) : POK (setT f s) p := by
  cases p with
  | none => trivial
  | some q => exact ⟨TOK.setT h.1 f, h.2⟩

theorem PT.setT {s : State} {T : T2} {p : Pend2} (h : PT s T p) (f : Tabs → Tabs) :
    PT (setT f s) T p := by
  cases T with
  | val v => cases p <;> trivial
  | lamTy n x =>
    cases p with
    | none => trivial
    | some q =>
      obtain ⟨n0, f0, σ⟩ := q
      refine ⟨h.1, ?_⟩
      rw [absF_setT, absF_setT]
      exact h.2

theorem absPr_setT (f : Tabs → Tabs) (s : State) : absPr (setT f s) = absPr s := by
  funext p; unfold absPr; rw [absV_setT, absV_setT, funext (absV_setT f s)]

theorem absSp_setT (f : Tabs → Tabs) (s : State) : absSp (setT f s) = absSp s := by
  funext p; unfold absSp; rw [absV_setT, absV_setT]

theorem absPf_setT (f : Tabs → Tabs) (s : State) : absPf (setT f s) = absPf s := by
  funext p; unfold absPf; rw [absV_setT]

theorem absGd_setT (f : Tabs → Tabs) (s : State) : absGd (setT f s) = absGd s := by
  funext p; unfold absGd; rw [absV_setT]

/-- The tables of conversion after a change of other columns. -/
theorem CvInv.setT {s : State} (h : CvInv s) (f : Tabs → Tabs)
    (e1 : (f s.c.t).pos = s.c.t.pos) (e2 : (f s.c.t).neg = s.c.t.neg)
    (e3 : (f s.c.t).sip = s.c.t.sip) (e4 : (f s.c.t).prf = s.c.t.prf)
    (e5 : (f s.c.t).guard = s.c.t.guard := by rfl) : CvInv (setT f s) :=
  ⟨fun p hp => h.pos p (e1 ▸ hp), fun p hp => h.neg p (e2 ▸ hp), fun p hp => h.sip p (e3 ▸ hp),
    fun p hp => h.prf p (e4 ▸ hp), fun p hp => h.guard p (e5 ▸ hp)⟩

theorem CvRel.setT {s : State} {t : St} (h : CvRel s t) (f : Tabs → Tabs)
    (e1 : (f s.c.t).pos = s.c.t.pos) (e2 : (f s.c.t).neg = s.c.t.neg)
    (e3 : (f s.c.t).sip = s.c.t.sip) (e4 : (f s.c.t).prf = s.c.t.prf)
    (e5 : (f s.c.t).guard = s.c.t.guard := by rfl) : CvRel (setT f s) t := by
  refine ⟨?_, ?_, ?_, h.sipOn, ?_, ?_⟩
  · rw [absPr_setT]; show t.pos = (f s.c.t).pos.map _; rw [e1]; exact h.pos
  · rw [absPr_setT]; show t.neg = (f s.c.t).neg.map _; rw [e2]; exact h.neg
  · rw [absSp_setT]; show t.sip = (f s.c.t).sip.map _; rw [e3]; exact h.sip
  · rw [absPf_setT]; show t.prf = (f s.c.t).prf.map _; rw [e4]; exact h.prf
  · rw [absGd_setT]; show t.guard = (f s.c.t).guard.map _; rw [e5]; exact h.guard

/-- The type memos' invariant after a change of other columns; `hcv`: the tables of
conversion, by default unchanged too. -/
theorem TyInv.setT' {s : State} (h : TyInv s) (f : Tabs → Tabs)
    (e1 : (f s.c.t).tyio = s.c.t.tyio) (e2 : (f s.c.t).tyf = s.c.t.tyf)
    (e3 : (f s.c.t).chk = s.c.t.chk) (hcv : CvInv (setT f s)) : TyInv (setT f s) :=
  ⟨fun p hp => h.tyio p (e1 ▸ hp), fun p hp =>
    have h0 := h.tyf p (e2 ▸ hp)
    ⟨h0.1.setT f, h0.2.1.setT f, h0.2.2.1.setT f, h0.2.2.2.setT f⟩, fun p hp => h.chk p (e3 ▸ hp),
    hcv⟩

theorem TyInv.setT {s : State} (h : TyInv s) (f : Tabs → Tabs)
    (e1 : (f s.c.t).tyio = s.c.t.tyio) (e2 : (f s.c.t).tyf = s.c.t.tyf)
    (e3 : (f s.c.t).chk = s.c.t.chk)
    (e4 : (f s.c.t).pos = s.c.t.pos := by rfl) (e5 : (f s.c.t).neg = s.c.t.neg := by rfl)
    (e6 : (f s.c.t).sip = s.c.t.sip := by rfl) (e7 : (f s.c.t).prf = s.c.t.prf := by rfl)
    (e8 : (f s.c.t).guard = s.c.t.guard := by rfl) :
    TyInv (setT f s) := h.setT' f e1 e2 e3 (h.cv.setT f e4 e5 e6 e7 e8)

theorem TyRel.setT' {s : State} {t : St} (h : TyRel s t) (f : Tabs → Tabs)
    (e1 : (f s.c.t).tyio = s.c.t.tyio) (e2 : (f s.c.t).tyf = s.c.t.tyf)
    (e3 : (f s.c.t).chk = s.c.t.chk) (hcv : CvRel (setT f s) t) : TyRel (setT f s) t := by
  refine ⟨?_, ?_, ?_, hcv⟩
  · rw [absIo_setT]; show t.tyio = (f s.c.t).tyio.map _; rw [e1]; exact h.tyio
  · rw [absTf_setT]; show t.tyf = (f s.c.t).tyf.map _; rw [e2]; exact h.tyf
  · rw [absCk_setT]; show t.chk = (f s.c.t).chk.map _; rw [e3]; exact h.chk

theorem TyRel.setT {s : State} {t : St} (h : TyRel s t) (f : Tabs → Tabs)
    (e1 : (f s.c.t).tyio = s.c.t.tyio) (e2 : (f s.c.t).tyf = s.c.t.tyf)
    (e3 : (f s.c.t).chk = s.c.t.chk)
    (e4 : (f s.c.t).pos = s.c.t.pos := by rfl) (e5 : (f s.c.t).neg = s.c.t.neg := by rfl)
    (e6 : (f s.c.t).sip = s.c.t.sip := by rfl) (e7 : (f s.c.t).prf = s.c.t.prf := by rfl)
    (e8 : (f s.c.t).guard = s.c.t.guard := by rfl) :
    TyRel (setT f s) t := h.setT' f e1 e2 e3 (h.cv.setT f e4 e5 e6 e7 e8)

/-- The fixed points after a change of other columns. -/
theorem Inv.fixC_setT {s : State} (hI : Inv s) (f : Tabs → Tabs)
    (e : (f s.c.t).wcc = s.c.t.wcc) :
    ∀ (k r : Nat), assoc k (setT f s).c.t.wcc = some r → FixC (setT f s) r := by
  intro k r hk
  have hk' : assoc k (f s.c.t).wcc = some r := hk
  rw [e] at hk'
  rcases hI.fixC k r hk' with h | h
  · exact .inl h
  · exact .inr (by show assoc r (f s.c.t).wcc = some r; rw [e]; exact h)

theorem Inv.fixW_setT {s : State} (hI : Inv s) (f : Tabs → Tabs) (e : (f s.c.t).w = s.c.t.w) :
    ∀ (k r : Nat), assoc k (setT f s).c.t.w = some r → FixW (setT f s) r := by
  intro k r hk
  have hk' : assoc k (f s.c.t).w = some r := hk
  rw [e] at hk'
  rcases hI.fixW k r hk' with h | h
  · exact .inl h
  · exact .inr (by show assoc r (f s.c.t).w = some r; rw [e]; exact h)

/-- **A write to a type memo**: the invariant, given the type memos' own. -/
theorem Inv.setTy {s : State} (hI : Inv s) (f : Tabs → Tabs)
    (e1 : (f s.c.t).wcc = s.c.t.wcc) (e2 : (f s.c.t).w = s.c.t.w)
    (e3 : (f s.c.t).red = s.c.t.red) (e4 : (f s.c.t).unf = s.c.t.unf)
    (hty : TyInv (setT f s)) (e5 : (f s.c.t).dom = s.c.t.dom := by rfl) : Inv (setT f s) := by
  obtain ⟨-, hwf, hc⟩ := setT_spec hI.wf hI.cok f (fun _ _ h => e1 ▸ h) (fun _ _ h => e2 ▸ h) (fun _ h => .inl (e5 ▸ h))
  exact ⟨hwf, hc, hI.inj, fun p hp => hI.wcc p (e1 ▸ hp), fun p hp => hI.w p (e2 ▸ hp),
    fun p hp => hI.red p (e3 ▸ hp), fun p hp => hI.unf p (e4 ▸ hp), hty, hI.cov.setT hI.wf _,
    hI.fixC_setT f e1, hI.fixW_setT f e2⟩

/-- **A write to a type memo**: the relation, given the type memos' own; the L1 state `t'`
has the other tables of `t`. -/
theorem TRel.setTy {env : Env} {s : State} {t t' : St} (hT : TRel env s t) (f : Tabs → Tabs)
    (e1 : (f s.c.t).wcc = s.c.t.wcc) (e2 : (f s.c.t).w = s.c.t.w)
    (e3 : (f s.c.t).red = s.c.t.red) (e4 : (f s.c.t).unf = s.c.t.unf)
    (e5 : (f s.c.t).burn = s.c.t.burn)
    (g1 : t'.wcc = t.wcc) (g2 : t'.w = t.w) (g3 : t'.red = t.red) (g4 : t'.org = t.org)
    (g5 : t'.burn = t.burn) (hty : TyRel (setT f s) t') : TRel env (setT f s) t' := by
  have hP := absP_setT f s
  refine ⟨?_, ?_, ?_, by rw [absOrg_setT, g4]; exact hT.org, ?_, ?_, ?_, hT.ct, hty⟩
  · rw [hP, g1]; show t.wcc = (f s.c.t).wcc.map _; rw [e1]; exact hT.wcc
  · rw [hP, g2]; show t.w = (f s.c.t).w.map _; rw [e2]; exact hT.w
  · rw [hP, g3]; show t.red = (f s.c.t).red.map _; rw [e3]; exact hT.red
  · rw [g5]; show t.burn = (f s.c.t).burn; rw [e5]; exact hT.burn
  · intro p hp
    rw [absV_setT]
    exact hT.dred p (e3 ▸ hp)
  · intro p hp
    rw [absV_setT, absV_setT]
    exact hT.unf p (e4 ▸ hp)

theorem assoc_map_abs {s : State} (hI : Inv s) : ∀ {l : List (Nat × Nat)},
    (∀ p ∈ l, VOK s p.1 ∧ VOK s p.2) → ∀ {v : Nat}, VOK s v →
    assoc (absV s v) (l.map (absP s)) = (assoc v l).map (absV s)
  | [], _, _, _ => rfl
  | p :: l, hl, v, hv => by
    obtain ⟨k, r⟩ := p
    have hk := (hl (k, r) List.mem_cons_self).1
    rw [List.map_cons]
    show assoc (absV s v) ((absV s k, absV s r) :: l.map (absP s)) = _
    rw [assoc, assoc]
    by_cases hkv : k = v
    · subst hkv; simp
    · have hne : absV s k ≠ absV s v := fun he =>
        hkv ((absV_eq_iff hI.wf hI.inj hk.2 hv.2).mp he)
      simp only [hkv, hne, ↓reduceIte]
      exact assoc_map_abs hI (fun q hq => hl q (List.mem_cons_of_mem _ hq)) hv

def getWcc2 (v : Nat) : K (Option Nat) := K.read fun s => assoc v s.c.t.wcc
def getW2 (v : Nat) : K (Option Nat) := K.read fun s => assoc v s.c.t.w
def getRed2 (v : Nat) : K (Option Nat) := K.read fun s => assoc v s.c.t.red

/-- A column write: the entry, then L1's policy point.  The columns `wcc` and `w` are written
for a key that has no entry, or again with the id they hold; a write of ANOTHER id is an
internal error (L2-ARCH decision 17: L1 would hide the earlier entry, and the fixed points of
the column, which the loops of `12_red.pk` rely on, would be lost). -/
def putWcc2 (v r : Nat) : K Unit := fun s =>
  if assoc v s.c.t.wcc = none ∨ assoc v s.c.t.wcc = some r then
    .ok () (setT (fun t => { t with wcc := (v, r) :: t.wcc }) s) [absOrg s]
  else .err .internal
def putW2 (v r : Nat) : K Unit := fun s =>
  if assoc v s.c.t.w = none ∨ assoc v s.c.t.w = some r then
    .ok () (setT (fun t => { t with w := (v, r) :: t.w }) s) [absOrg s]
  else .err .internal
def putRed2 (v r : Nat) : K Unit := fun s =>
  .ok () (setT (fun t => { t with red := (v, r) :: t.red }) s) [absOrg s]

/-- One round of `cv_lazy` under the budget (`G_FUEL`): `false` where it is used up. -/
def round2 : K Bool := fun s =>
  match s.c.t.burn with
  | none => .ok true s []
  | some 0 => .ok false s []
  | some (k + 1) => .ok true (setT (fun t => { t with burn := some k }) s) []
/-- Is the budget used up?  (`if ld64 G_FUEL` at the store of a negative verdict.) -/
def spent2 : K Bool := fun s => .ok (decide (s.c.t.burn = some 0)) s []
/-- Run `c` under the budget `b`; the caller's budget is put back. -/
def withBurn2 {α : Type} (b : Option Nat) (c : K α) : K α := fun s =>
  match c (setT (fun t => { t with burn := b }) s) with
  | .ok r s' seg => .ok r (setT (fun t => { t with burn := s.c.t.burn }) s') seg
  | .out s' seg => .out (setT (fun t => { t with burn := s.c.t.burn }) s') seg
  | .err e => .err e
/-- An attempt: under a budget of its own, or under the budget already running. -/
def attempt2 (c : K Bool) : K Bool := fun s =>
  match s.c.t.burn with
  | none => withBurn2 (some attemptRounds) c s
  | some _ => c s
/-- A rule that is not tried inside an attempt. -/
def outside2 (c : K Bool) : K Bool := fun s =>
  match s.c.t.burn with
  | none => c s
  | some _ => .ok false s []

section Ops
variable {env : Env} {tr : Nat → Option Snap}

/-- The relation of a memo read: the same answer, and a value id. -/
def OptR (s : State) (o : Option Nat) (o' : Option Val) : Prop :=
  o' = o.map (absV s) ∧ ∀ r, o = some r → VOK s r

/-- A read of `wcc`: the same answer, a value id, and a fixed point of the column. -/
theorem sim_getWcc {v : Nat} {x : Val} :
    Sim env tr (fun s => VR s v x) (getWcc2 v) (getWcc x)
      fun s o o' => OptR s o o' ∧ ∀ r, o = some r → FixC s r := by
  intro s t hI hp hT _
  refine ⟨hI, .refl _, _, t, rfl, hT, rfl, ⟨?_, fun r hr => (hI.wcc _ (assoc_mem hr)).2⟩,
    fun r hr => hI.fixC v r hr⟩
  rw [hT.wcc, ← hp.2, assoc_map_abs hI hI.wcc hp.1]

theorem sim_getW {v : Nat} {x : Val} :
    Sim env tr (fun s => VR s v x) (getW2 v) (getW x)
      fun s o o' => OptR s o o' ∧ ∀ r, o = some r → FixW s r := by
  intro s t hI hp hT _
  refine ⟨hI, .refl _, _, t, rfl, hT, rfl, ⟨?_, fun r hr => (hI.w _ (assoc_mem hr)).2⟩,
    fun r hr => hI.fixW v r hr⟩
  rw [hT.w, ← hp.2, assoc_map_abs hI hI.w hp.1]

theorem sim_getRed {v : Nat} {x : Val} :
    Sim env tr (fun s => VR s v x) (getRed2 v) (getRed x) OptR := by
  intro s t hI hp hT _
  refine ⟨hI, .refl _, _, t, rfl, hT, rfl, ?_, fun r hr => (hI.red _ (assoc_mem hr)).2⟩
  rw [hT.red, ← hp.2, assoc_map_abs hI hI.red hp.1]

theorem trace_keep {tr : Nat → Option Snap} {st : St} (h : tr st.clk = some st.org) :
    (Policy.trace tr).f st = { st with clk := st.clk + 1 } := by
  rw [trace_f h fun _ hp => hp]

/-- **The write of `wcc`** of an id that is the key or a fixed point of the column: the column
keeps what it holds, and its ids stay fixed points. -/
theorem sim_putWcc {v r : Nat} {x y : Val} :
    Sim env tr (fun s => VR s v x ∧ VR s r y ∧ (r = v ∨ FixC s r)) (putWcc2 v r)
      (putWcc (Policy.trace tr) x y) fun s _ _ => FixC s r := by
  intro s t hI hp hT
  unfold putWcc2
  by_cases hg : assoc v s.c.t.wcc = none ∨ assoc v s.c.t.wcc = some r
  case neg => rw [ite_eq_right_of_eq_false _ _ (eq_false hg)]; exact trivial
  rw [ite_eq_left_of_eq_true _ _ (eq_true hg)]
  intro hag
  have hp : (VR s v x ∧ VR s r y) ∧ (r = v ∨ FixC s r) := ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩
  obtain ⟨hp, hfx⟩ := hp
  obtain ⟨hle, hwf, hc⟩ := setT_spec hI.wf hI.cok (fun t => { t with wcc := (v, r) :: t.wcc })
    (fun _ _ h => assoc_cons_keep hg h)
  have hag' := agree_one hag
  rw [← hT.org] at hag'
  have hfix : ∀ r', FixC s r' → FixC (setT (fun t => { t with wcc := (v, r) :: t.wcc }) s) r' :=
    fun r' h => h.elim .inl fun h => .inr (assoc_cons_keep hg h)
  have hfr : FixC (setT (fun t => { t with wcc := (v, r) :: t.wcc }) s) r :=
    hfx.elim (fun e => .inr (by rw [e]; exact assoc_cons_self)) (hfix r)
  have hfk : ∀ (k r' : Nat), assoc k ((v, r) :: s.c.t.wcc) = some r' →
      FixC (setT (fun t => { t with wcc := (v, r) :: t.wcc }) s) r' := by
    intro k r' hk'
    rw [assoc] at hk'
    split at hk'
    · obtain rfl := Option.some.inj hk'; exact hfr
    · exact hfix r' (hI.fixC k r' hk')
  refine ⟨⟨hwf, hc, hI.inj, fun p hp' => ?_, hI.w, hI.red, hI.unf, hI.ty.setT _ rfl rfl rfl,
    hI.cov.setT hI.wf _, hfk, hI.fixW_setT _ rfl⟩, hle, (),
    { t with wcc := (x, y) :: t.wcc, clk := t.clk + 1 }, ?_, ?_, rfl, hfr⟩
  · rcases List.mem_cons.mp hp' with rfl | hp'
    · exact ⟨hp.1.1, hp.2.1⟩
    · exact hI.wcc p hp'
  · show Out.ok () ((Policy.trace tr).f { t with wcc := (x, y) :: t.wcc }) = _
    rw [trace_keep (st := { t with wcc := (x, y) :: t.wcc }) hag']
  · have hP := absP_setT (fun t => { t with wcc := (v, r) :: t.wcc }) s
    refine ⟨?_, by rw [hP]; exact hT.w, by rw [hP]; exact hT.red,
      by rw [absOrg_setT]; exact hT.org, hT.burn, fun p hp' => by
        rw [absV_setT]; exact hT.dred p hp',
      fun p hp' => by rw [absV_setT, absV_setT]; exact hT.unf p hp', hT.ct, (hT.ty.setT _ rfl rfl rfl).st rfl rfl rfl⟩
    rw [hP]
    show (x, y) :: t.wcc = absP s (v, r) :: s.c.t.wcc.map (absP s)
    rw [hT.wcc]; unfold absP; rw [hp.1.2, hp.2.2]

theorem sim_putW {v r : Nat} {x y : Val} :
    Sim env tr (fun s => VR s v x ∧ VR s r y ∧ (r = v ∨ FixW s r)) (putW2 v r)
      (putW (Policy.trace tr) x y) fun s _ _ => FixW s r := by
  intro s t hI hp hT
  unfold putW2
  by_cases hg : assoc v s.c.t.w = none ∨ assoc v s.c.t.w = some r
  case neg => rw [ite_eq_right_of_eq_false _ _ (eq_false hg)]; exact trivial
  rw [ite_eq_left_of_eq_true _ _ (eq_true hg)]
  intro hag
  have hp : (VR s v x ∧ VR s r y) ∧ (r = v ∨ FixW s r) := ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩
  obtain ⟨hp, hfx⟩ := hp
  obtain ⟨hle, hwf, hc⟩ := setT_spec hI.wf hI.cok (fun t => { t with w := (v, r) :: t.w })
    (fun _ _ h => h) (fun _ _ h => assoc_cons_keep hg h)
  have hag' := agree_one hag
  rw [← hT.org] at hag'
  have hfix : ∀ r', FixW s r' → FixW (setT (fun t => { t with w := (v, r) :: t.w }) s) r' :=
    fun r' h => h.elim .inl fun h => .inr (assoc_cons_keep hg h)
  have hfr : FixW (setT (fun t => { t with w := (v, r) :: t.w }) s) r :=
    hfx.elim (fun e => .inr (by rw [e]; exact assoc_cons_self)) (hfix r)
  have hfk : ∀ (k r' : Nat), assoc k ((v, r) :: s.c.t.w) = some r' →
      FixW (setT (fun t => { t with w := (v, r) :: t.w }) s) r' := by
    intro k r' hk'
    rw [assoc] at hk'
    split at hk'
    · obtain rfl := Option.some.inj hk'; exact hfr
    · exact hfix r' (hI.fixW k r' hk')
  refine ⟨⟨hwf, hc, hI.inj, hI.wcc, fun p hp' => ?_, hI.red, hI.unf, hI.ty.setT _ rfl rfl rfl,
    hI.cov.setT hI.wf _, hI.fixC_setT _ rfl, hfk⟩, hle, (),
    { t with w := (x, y) :: t.w, clk := t.clk + 1 }, ?_, ?_, rfl, hfr⟩
  · rcases List.mem_cons.mp hp' with rfl | hp'
    · exact ⟨hp.1.1, hp.2.1⟩
    · exact hI.w p hp'
  · show Out.ok () ((Policy.trace tr).f { t with w := (x, y) :: t.w }) = _
    rw [trace_keep (st := { t with w := (x, y) :: t.w }) hag']
  · have hP := absP_setT (fun t => { t with w := (v, r) :: t.w }) s
    refine ⟨by rw [hP]; exact hT.wcc, ?_, by rw [hP]; exact hT.red,
      by rw [absOrg_setT]; exact hT.org, hT.burn, fun p hp' => by
        rw [absV_setT]; exact hT.dred p hp',
      fun p hp' => by rw [absV_setT, absV_setT]; exact hT.unf p hp', hT.ct, (hT.ty.setT _ rfl rfl rfl).st rfl rfl rfl⟩
    rw [hP]
    show (x, y) :: t.w = absP s (v, r) :: s.c.t.w.map (absP s)
    rw [hT.w]; unfold absP; rw [hp.1.2, hp.2.2]

/-- The write of `red` needs the key to unfold (`TRel.dred`). -/
theorem sim_putRed {v r : Nat} {x y : Val} :
    Sim env tr (fun s => VR s v x ∧ VR s r y ∧ (deltaStep env x).isSome = true) (putRed2 v r)
      (putRed (Policy.trace tr) x y) fun _ _ _ => True := by
  intro s t hI hp hT hag
  obtain ⟨hle, hwf, hc⟩ := setT_spec hI.wf hI.cok fun t => { t with red := (v, r) :: t.red }
  have hag' := agree_one hag
  rw [← hT.org] at hag'
  refine ⟨⟨hwf, hc, hI.inj, hI.wcc, hI.w, fun p hp' => ?_, hI.unf, hI.ty.setT _ rfl rfl rfl, hI.cov.setT hI.wf _,
    hI.fixC_setT _ rfl, hI.fixW_setT _ rfl⟩, hle, (),
    { t with red := (x, y) :: t.red, clk := t.clk + 1 }, ?_, ?_, rfl, trivial⟩
  · rcases List.mem_cons.mp hp' with rfl | hp'
    · exact ⟨hp.1.1, hp.2.1.1⟩
    · exact hI.red p hp'
  · show Out.ok () ((Policy.trace tr).f { t with red := (x, y) :: t.red }) = _
    rw [trace_keep (st := { t with red := (x, y) :: t.red }) hag']
  · have hP := absP_setT (fun t => { t with red := (v, r) :: t.red }) s
    refine ⟨by rw [hP]; exact hT.wcc, by rw [hP]; exact hT.w, ?_,
      by rw [absOrg_setT]; exact hT.org, hT.burn, fun p hp' => ?_,
      fun p hp' => by rw [absV_setT, absV_setT]; exact hT.unf p hp', hT.ct, (hT.ty.setT _ rfl rfl rfl).st rfl rfl rfl⟩
    · rw [hP]
      show (x, y) :: t.red = absP s (v, r) :: s.c.t.red.map (absP s)
      rw [hT.red]; unfold absP; rw [hp.1.2, hp.2.1.2]
    · rw [absV_setT]
      rcases List.mem_cons.mp hp' with rfl | hp'
      · rw [hp.1.2]; exact hp.2.2
      · exact hT.dred p hp'

theorem Inv.setBurn {s : State} (hI : Inv s) (b : Option Nat) :
    Inv (setT (fun t => { t with burn := b }) s) ∧
      s.Le (setT (fun t => { t with burn := b }) s) := by
  obtain ⟨hle, hwf, hc⟩ := setT_spec hI.wf hI.cok fun t => { t with burn := b }
  exact ⟨⟨hwf, hc, hI.inj, hI.wcc, hI.w, hI.red, hI.unf, hI.ty.setT _ rfl rfl rfl,
    hI.cov.setT hI.wf _, hI.fixC_setT _ rfl, hI.fixW_setT _ rfl⟩, hle⟩

theorem TRel.setBurn {s : State} {t : St} (hT : TRel env s t) (b : Option Nat) :
    TRel env (setT (fun t => { t with burn := b }) s) { t with burn := b } := by
  have hP := absP_setT (fun t => { t with burn := b }) s
  exact ⟨by rw [hP]; exact hT.wcc, by rw [hP]; exact hT.w, by rw [hP]; exact hT.red,
    by rw [absOrg_setT]; exact hT.org, rfl, fun p hp' => by rw [absV_setT]; exact hT.dred p hp',
    fun p hp' => by rw [absV_setT, absV_setT]; exact hT.unf p hp', hT.ct,
    (hT.ty.setT _ rfl rfl rfl).st rfl rfl rfl⟩

theorem sim_round {pre : State → Prop} :
    Sim env tr pre round2 (roundS : NM.M St Bool) fun _ a b => b = a := by
  intro s t hI _ hT
  unfold round2
  have hb := hT.burn
  cases hburn : s.c.t.burn with
  | none =>
    rw [hburn] at hb
    exact fun _ => ⟨hI, .refl _, true, t, by unfold roundS; rw [hb], hT, rfl, rfl⟩
  | some k =>
    rw [hburn] at hb
    cases k with
    | zero => exact fun _ => ⟨hI, .refl _, false, t, by unfold roundS; rw [hb], hT, rfl, rfl⟩
    | succ k =>
      obtain ⟨hI', hle⟩ := hI.setBurn (some k)
      exact fun _ => ⟨hI', hle, true, { t with burn := some k }, by unfold roundS; rw [hb],
        hT.setBurn _, rfl, rfl⟩

theorem sim_spent {pre : State → Prop} :
    Sim env tr pre spent2 (spentS : NM.M St Bool) fun _ a b => b = a := by
  intro s t hI _ hT
  exact fun _ => ⟨hI, .refl _, _, t, rfl, hT, rfl, by rw [hT.burn]⟩

/-- **Running under another budget** is L1's `withBurn`, where the relation of the results does
not read the budget. -/
theorem sim_withBurn {α β : Type} {b : Option Nat} {pre : State → Prop} {c2 : K α}
    {cS : NM.M St β} {R : State → α → β → Prop}
    (hpre : ∀ s b, pre s → pre (setT (fun t => { t with burn := b }) s))
    (hR : ∀ s b x y, R s x y → R (setT (fun t => { t with burn := b }) s) x y)
    (h : Sim env tr pre c2 cS R) : Sim env tr pre (withBurn2 b c2) (withBurn b cS) R := by
  intro s t hI hp hT
  obtain ⟨hI1, hle1⟩ := hI.setBurn b
  have g := h _ _ hI1 (hpre s b hp) (hT.setBurn b)
  unfold withBurn2 withBurn
  rw [hT.burn]
  cases hm2 : c2 (setT (fun t => { t with burn := b }) s) with
  | err e => trivial
  | ok r s' seg =>
    rw [hm2] at g
    dsimp only
    intro hag
    obtain ⟨hI', hle, r', t', e1, hT', hc, hr⟩ := g hag
    obtain ⟨hI2, hle2⟩ := hI'.setBurn s.c.t.burn
    refine ⟨hI2, (hle1.trans hle).trans hle2, r', { t' with burn := s.c.t.burn }, ?_,
      hT'.setBurn _, hc, hR _ _ _ _ hr⟩
    rw [e1]
  | out s' seg =>
    rw [hm2] at g
    dsimp only
    intro hag
    obtain ⟨hI', hle, t', e1, hT', hc⟩ := g hag
    obtain ⟨hI2, hle2⟩ := hI'.setBurn s.c.t.burn
    refine ⟨hI2, (hle1.trans hle).trans hle2, { t' with burn := s.c.t.burn }, ?_, hT'.setBurn _, hc⟩
    rw [e1]

/-- **An attempt** is L1's `attemptS`. -/
theorem sim_attempt {pre : State → Prop} {c2 : K Bool} {cS : NM.M St Bool}
    (hpre : ∀ s b, pre s → pre (setT (fun t => { t with burn := b }) s))
    (h : Sim env tr pre c2 cS fun _ a b => b = a) :
    Sim env tr pre (attempt2 c2) (attemptS cS) fun _ a b => b = a := by
  intro s t hI hp hT
  unfold attempt2 attemptS
  rw [hT.burn]
  cases s.c.t.burn with
  | none => exact sim_withBurn hpre (fun _ _ _ _ h => h) h s t hI hp hT
  | some _ => exact h s t hI hp hT

theorem sim_outside {pre : State → Prop} {c2 : K Bool} {cS : NM.M St Bool}
    (h : Sim env tr pre c2 cS fun _ a b => b = a) :
    Sim env tr pre (outside2 c2) (outsideS cS) fun _ a b => b = a := by
  intro s t hI hp hT
  unfold outside2 outsideS
  rw [hT.burn]
  cases s.c.t.burn with
  | none => exact h s t hI hp hT
  | some _ => exact fun _ => ⟨hI, .refl _, false, t, rfl, hT, rfl, rfl⟩

/-- The write of the column `VUNF` (no L1 table, no policy point): the entry must be a body of
`deltaBody`. -/
def putUnf2 (h b : Nat) : K Unit := fun s =>
  .ok () (setT (fun t => { t with unf := (h, b) :: t.unf }) s) []

theorem sim_putUnf {h b : Nat} {c : Name} {us : List Level} :
    Sim env tr (fun s => VOK s h ∧ VOK s b ∧ absV s h = .const c us ∧
        deltaBody env c us = some (absV s b)) (putUnf2 h b) (Pure.pure () : NM.M St Unit)
      fun _ _ _ => True := by
  intro s t hI hp hT _
  obtain ⟨hle, hwf, hc⟩ := setT_spec hI.wf hI.cok fun t => { t with unf := (h, b) :: t.unf }
  have hP := absP_setT (fun t => { t with unf := (h, b) :: t.unf }) s
  refine ⟨⟨hwf, hc, hI.inj, hI.wcc, hI.w, hI.red, fun p hp' => ?_, hI.ty.setT _ rfl rfl rfl, hI.cov.setT hI.wf _,
    hI.fixC_setT _ rfl, hI.fixW_setT _ rfl⟩, hle, (), t, rfl,
    ⟨by rw [hP]; exact hT.wcc, by rw [hP]; exact hT.w, by rw [hP]; exact hT.red,
      by rw [absOrg_setT]; exact hT.org, hT.burn, fun p hp' => by
        rw [absV_setT]; exact hT.dred p hp', fun p hp' => ?_, hT.ct, (hT.ty.setT _ rfl rfl rfl).st rfl rfl rfl⟩, rfl, trivial⟩
  · rcases List.mem_cons.mp hp' with rfl | hp'
    · exact ⟨hp.1, hp.2.1⟩
    · exact hI.unf p hp'
  · rw [absV_setT, absV_setT]
    rcases List.mem_cons.mp hp' with rfl | hp'
    · exact ⟨c, us, hp.2.2.1, hp.2.2.2⟩
    · exact hT.unf p hp'

/-- A policy point without a write against `putOrgs` of an evaluation the flat machine does
not perform (or whose origins it does not record). -/
theorem sim_snap {pre : State → Prop} {L : List OrgE} :
    Sim env tr pre K.snap (putOrgs (Policy.trace tr) L) fun _ _ _ => True := by
  intro s t hI _ hT hag
  have hag' := agree_one hag
  have hsub : ∀ p ∈ absOrg s, p ∈ t.org ++ L := fun p hp =>
    List.mem_append_left _ (hT.org ▸ hp)
  refine ⟨hI, .refl _, (), { t with clk := t.clk + 1, org := absOrg s }, ?_,
    ⟨hT.wcc, hT.w, hT.red, rfl, hT.burn, hT.dred, hT.unf, hT.ct, hT.ty.st rfl rfl rfl⟩,
      rfl, trivial⟩
  show Out.ok () ((Policy.trace tr).f { t with org := t.org ++ L }) = _
  rw [trace_f (st := { t with org := t.org ++ L }) hag' hsub]

end Ops

end NM.L2

#print axioms NM.L2.Sim.bind
#print axioms NM.L2.sim_hook
#print axioms NM.L2.sim_putRed
