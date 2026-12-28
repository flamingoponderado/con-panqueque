import ConPanqueque.NM.L2.Bound
import ConPanqueque.NM.S.Core

/-!
# NM/L2/Record: the record driver on the flat stores, and `nm_modelL2` (U7)

* `rootF0`, `sim_rootF0`: `fr_root(0)`, the root frame at the identity instance.
* `engineRecord2`, **`sim_engineRecord`**: `nm_check` (`14_cv.pk`) on ids: the type node typed
  under the root frame and reduced to a sort, the `Prop` test of a theorem (`lv_eq(u, 0)`), the
  value of the type, the value node typed, `check_ty`; against L1's `engineRecordS`
  (`engineRecordS_eq`), for every node walk, reduction and check that simulate.
* `TRel.fresh`: a state with empty caches is related to the empty L1 tables at any clock.
* `Rec2`: **one accepted record of the flat machine**, from a state to a state: the model-free
  guards of the front door (`headerB`, `valueB`), and a run of `engineRecord2` over the tower of
  a level that returns `true`, from a state that holds the constant table of the environment
  (`CtOK`) and two nodes that denote the record's type and value.
* `Run2`: a stream accepted by the hybrid of con-leche's checker (every other record kind) and
  the flat machine (theorem and definition records), the state of the flat machine carried from
  record to record across the boundaries `Bnd` (`L2/Bound`: region kept, or reset).
* **`nm_modelL2`**: such a stream has a model, and no constant of it has type `False`.  Its
  hypotheses are the contracts of the services alone: every part of the flat machine is flat
  text with a simulation theorem (the last, ι with its certificates and the preparation of
  the major premise: `L2/Iota`, `L2/Prep`).

The driver modelled here is the retaining one: `nm_check` starts with `nm_boundary`
(`10_store.pk:470-477` at nm-pancake b9eb9e2), which resets the region only when it is large.
The L1 run starts a record from the tables the record before left, or from a part of them
(`nmCoreS.Run`: `st₀.Sub st`); after a reset the part is empty.  The trace of the L1 run is
built from the snapshot segments of the records in stream order; the L1 clock is carried across
records and boundaries (L2-ARCH 9.4 risk 8).  NOT covered: a record of another kind that runs
the engine and leaves entries in the retained region (`60_xo.pk`: `xe_whnf`, `xe_infer`, …):
`Run2.old` does not touch the state, so `Bnd.keep` after such a record is not available and the
next boundary must be `Bnd.reset` (L2-ARCH section 10).
-/

namespace NM.L2
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w

section
variable {env : Env} {tr : Nat → Option Snap}

/-! ## The root frame -/

/-- **`fr_root(0)`**: the frame without slots at the identity instance. -/
def rootF0 : M Nat := internF ⟨0, []⟩

theorem sim_rootF0 :
    Sim env tr (fun _ => True) (K.lift rootF0)
      (Pure.pure (Frame.root Inst.id) : NM.M St Frame) FR := by
  refine Sim.lift fun s f s' hI _ hm => ?_
  obtain ⟨hle, hwf, hf, ha, -, hv⟩ :=
    internF_spec (fr := ⟨0, []⟩) hI.wf hI.wf.atoms.nin (fun _ hx => nomatch hx) NoTrail.nil hm
  have hc : s'.c = s.c := internF_c hm
  refine ⟨hle, hwf, hI.cok.mono hI.wf hle hc, by rw [ha]; exact hI.inj, by rw [hc], by rw [hc],
    hI.cov.plain hI.wf hle (Plain.of_vals hv), lt_of_get hf, ?_⟩
  rw [absF_of hf, ha]
  show Frame.mk (s.atoms.inst 0) [] = _
  rw [hI.wf.atoms.inst0]
  rfl

/-! ## `nm_check` -/

/-- A branch on a sort row. -/
def sortSel2 {α : Type} (r : VRec) (f : Nat → α) (d : α) : α :=
  match r with
  | .sort l => f l
  | _ => d

theorem sortSel2_other {α : Type} {r : VRec} (f : Nat → α) (d : α) (h : r.kind ≠ 1) :
    sortSel2 r f d = d := by
  cases r <;> first | rfl | exact absurd rfl h

/-- **`nm_check`** (`14_cv.pk`): the type node is typed under the root frame and its type
reduced to a sort; a theorem's sort must be `Prop`; the type is evaluated, the value node typed,
and its type checked against the value of the type. -/
def engineRecord2 (ops : AtomOps) (cmp : LvlCmp) (k : Nat)
    (inf2 : Nat → Nat → K (T2 × Pend2)) (wh2 : Nat → K Nat) (chk2 : T2 → Nat → K Bool)
    (tn vn : Nat) (isThm : Bool) : K Bool :=
  K.lift rootF0 >>= fun f0 =>
    dropN2 inf2 tn f0 >>= fun TT =>
      match TT with
      | .lamTy _ _ => K.fail .internal
      | .val t =>
        wh2 t >>= fun w =>
          K.read (fun s => (rowD s w, s.atoms)) >>= fun q =>
            sortSel2 q.1
              (fun l =>
                if isThm = true ∧ cmp.zero q.2 l = false then pure false
                else
                  K.lift (eval ops false k tn f0) >>= fun dt =>
                    dropN2 inf2 vn f0 >>= fun Tv => chk2 Tv dt)
              (pure false)

/-- L1's branch on a sort value. -/
def engineSortS (rest : Level → NM.M St Bool) (w : Val) : NM.M St Bool :=
  match w with
  | .sort u => rest u
  | _ => pure false

theorem engineSortS_other (rest : Level → NM.M St Bool) {w : Val} (h : kindV w ≠ 1) :
    engineSortS rest w = pure false := by
  cases w <;> first | rfl | exact absurd rfl h

/-- L1's `engineRecordS` over a node walk, a reduction and a check. -/
def engineS (infS : Expr → Frame → NM.M St (TVal × Pend)) (whS : Val → NM.M St Val)
    (chkS : Val → TVal → Val → NM.M St Bool) (ty value : Expr) (isThm : Bool) : NM.M St Bool :=
  match NM.eval ty (Frame.root Inst.id) with
  | none => M.fail
  | some T =>
    dropN infS ty (Frame.root Inst.id) >>= fun TT =>
      match TT with
      | .val tT =>
        whS tT >>= engineSortS fun u =>
          if isThm = true ∧ Level.isEquiv u .zero = false then pure false
          else
            match NM.eval value (Frame.root Inst.id) with
            | none => M.fail
            | some v => dropN infS value (Frame.root Inst.id) >>= fun Tv => chkS v Tv T
      | .lamTy .. => M.fail

theorem engineRecordS_eq (P : Policy) (env : Env) (k n : Nat) (cv : ConstantVal) (value : Expr)
    (isThm : Bool) :
    engineRecordS P env k n cv value isThm =
      engineS (inferNS P (machineOracleS P env k) env n) (whnfS P (machineOracleS P env k) env n)
        (checkS P (machineOracleS P env k) env (n + 1)) cv.type value isThm := by
  unfold engineRecordS engineS
  cases NM.eval cv.type (Frame.root Inst.id) with
  | none => rfl
  | some T =>
    rfl

/-- **`nm_check` on ids is L1's `engineRecordS`**, for every node walk, reduction and check
that simulate, at a closed type and a closed value. -/
theorem sim_engineRecord {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {cmp : LvlCmp}
    (hcmp : cmp.OK) {k : Nat} {inf2 : Nat → Nat → K (T2 × Pend2)}
    {infS : Expr → Frame → NM.M St (TVal × Pend)} (hinf : InfNSim env tr inf2 infS)
    {wh2 : Nat → K Nat} {whS : Val → NM.M St Val} (hwh : RedSim env tr wh2 whS)
    {chk2 : T2 → Nat → K Bool} {chkS : Val → TVal → Val → NM.M St Bool}
    (hchk : ChkSim env tr chk2 chkS) {ty value : Expr}
    (hcT : ty.looseBVarsBounded 0 = true) (hcV : value.looseBVarsBounded 0 = true)
    (tn vn : Nat) (isThm : Bool) :
    Sim env tr (fun s => NR s tn ty ∧ NR s vn value)
      (engineRecord2 ops cmp k inf2 wh2 chk2 tn vn isThm)
      (engineS infS whS chkS ty value isThm) BR := by
  refine Sim.fix fun s0 hI0 ⟨hnt, hnv⟩ => ?_
  have hcovT : Covers ty (Frame.root Inst.id).slots := Covers.of_closed hcT _
  have hcovV : Covers value (Frame.root Inst.id).slots := Covers.of_closed hcV _
  have hFT : ty.hasFvar = false := by rw [← hnt.2]; exact absN_noFvar hI0.wf.nodes tn
  have hFV : value.hasFvar = false := by rw [← hnv.2]; exact absN_noFvar hI0.wf.nodes vn
  obtain ⟨T, hT⟩ := eval_total hcovT hFT
  obtain ⟨v, hv⟩ := eval_total hcovV hFV
  unfold engineRecord2 engineS
  rw [hT]
  dsimp only
  refine Sim.bindLF (R := FR) (sim_rootF0.pre fun _ _ _ => trivial)
    fun f0 s1 hI1 hle1 hf0 => ?_
  have hnt1 := hnt.mono hI0.wf hle1
  have hnv1 := hnv.mono hI0.wf hle1
  refine Sim.bindF ((hinf.drop tn f0 ty _ .dummy hcovT).pre (by
    rintro s - rfl; exact ⟨hnt1, hf0⟩)) fun TT TX s2 hI2 hle2 hTT => ?_
  cases TT with
  | lamTy _ _ => exact Sim.fail
  | val t =>
    obtain ⟨ht, rfl⟩ := hTT
    dsimp only
    refine Sim.bindF ((hwh t _).pre (by rintro s - rfl; exact ⟨ht, rfl⟩))
      fun w W s3 hI3 hle3 hw => ?_
    refine Sim.readL fun s3' _ hs => ?_
    subst hs
    dsimp only
    by_cases h1 : (rowD s3' w).kind = 1
    case neg =>
      rw [sortSel2_other _ _ h1, engineSortS_other _ (by rw [VR.kind hI3 hw]; exact h1)]
      exact Sim.pure fun _ _ _ => rfl
    obtain ⟨l, hrow⟩ := row_sort_of_kind h1
    obtain ⟨rfl, hl⟩ := VR.sort hI3 hw hrow
    rw [hrow]
    show Sim env tr _
      (if isThm = true ∧ cmp.zero s3'.atoms l = false then pure false
        else K.lift (eval ops false k tn f0) >>= fun dt =>
          dropN2 inf2 vn f0 >>= fun Tv => chk2 Tv dt)
      (if isThm = true ∧ Level.isEquiv (s3'.atoms.lvl l) .zero = false then pure false
        else
          match NM.eval value (Frame.root Inst.id) with
          | none => M.fail
          | some v => dropN infS value (Frame.root Inst.id) >>= fun Tv =>
              chkS v Tv T) _
    rw [hcmp.zero _ _ hl]
    by_cases hz : isThm = true ∧ Level.isEquiv (s3'.atoms.lvl l) .zero = false
    · rw [if_pos hz, if_pos hz]
      exact Sim.pure fun _ _ _ => rfl
    rw [if_neg hz, if_neg hz, hv]
    dsimp only
    have hle13 := hle2.trans hle3
    refine Sim.bindLF (b := T) (R := VR) ((sim_evalP hops hk hcovT hT).pre (by
      rintro s - rfl; exact ⟨hnt1.mono hI1.wf hle13, hf0.mono hI1.wf hle13⟩))
      fun dt s4 hI4 hle4 hdt => ?_
    have hle14 := hle13.trans hle4
    refine Sim.bindF ((hinf.drop vn f0 value _ v hcovV).pre (by
      rintro s - rfl; exact ⟨hnv1.mono hI1.wf hle14, hf0.mono hI1.wf hle14⟩))
      fun Tv TXv s5 hI5 hle5 hTv => ?_
    exact (hchk Tv dt v TXv T).pre (by rintro s - rfl; exact ⟨hTv, hdt.mono hI4.wf hle5⟩)

/-! ## The type of a header is a type -/

/-- **`infer` and `ensure_sort` in the empty frame** (`xe_sort_of`, `60_xo.pk`, at a term without
free variables): the sort of a node. -/
def engineTy2 (inf2 : Nat → Nat → K (T2 × Pend2)) (wh2 : Nat → K Nat) (tn : Nat) : K Nat :=
  K.lift rootF0 >>= fun f0 => dropN2 inf2 tn f0 >>= ensureSortT2 wh2

/-- **`engineTy2` on ids is L1's `engineTyS`**, at a closed type. -/
theorem sim_engineTy {j n : Nat} {inf2 : Nat → Nat → K (T2 × Pend2)}
    (hinf : InfNSim env tr inf2
      (inferNS (Policy.trace tr) (machineOracleS (Policy.trace tr) env j) env n))
    {wh2 : Nat → K Nat} (hwh : RedSim env tr wh2
      (whnfS (Policy.trace tr) (machineOracleS (Policy.trace tr) env j) env n)) {ty : Expr}
    (hcT : ty.looseBVarsBounded 0 = true) (tn : Nat) :
    Sim env tr (fun s => NR s tn ty) (engineTy2 inf2 wh2 tn)
      (engineTyS (Policy.trace tr) env j n ty) LvR := by
  refine Sim.fix fun s0 hI0 hnt => ?_
  have hcovT : Covers ty (Frame.root Inst.id).slots := Covers.of_closed hcT _
  have hFT : ty.hasFvar = false := by rw [← hnt.2]; exact absN_noFvar hI0.wf.nodes tn
  obtain ⟨T, hT⟩ := eval_total hcovT hFT
  unfold engineTy2 engineTyS
  rw [hT]
  dsimp only
  refine Sim.bindLF (R := FR) (sim_rootF0.pre fun _ _ _ => trivial)
    fun f0 s1 hI1 hle1 hf0 => ?_
  have hnt1 := hnt.mono hI0.wf hle1
  refine Sim.bindF ((hinf.drop tn f0 ty _ .dummy hcovT).pre (by
    rintro s - rfl; exact ⟨hnt1, hf0⟩)) fun TT TX s2 hI2 hle2 hTT => ?_
  exact (sim_ensureSortT hwh TT TX).pre (by rintro s - rfl; exact hTT)

/-! ## A state after `region_reset` -/

/-- **A state with empty caches is related to the empty L1 tables**, at any clock. -/
theorem TRel.fresh {s : State} (hc : s.c = {}) (hct : CtOK env s) (c : Nat) :
    TRel env s { clk := c } := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hct, ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, rfl, ?_, ?_⟩⟩⟩ <;>
    simp [hc, absOrg]

theorem St.Sub.fresh (c : Nat) (st : St) : St.Sub { clk := c } st := by
  constructor <;> intro p hp <;> cases hp

end

/-! ## One record, a stream, and the end-to-end theorem -/

section Top
variable (ops : AtomOps) (io : InstOps) (li : LitOps) (lo : LvlOps) (cmp : LvlCmp)

/-- **The cells `nm_check` resets after `nm_boundary`** (`14_cv.pk:542-543` at nm-pancake
4b647de: `st G_FUEL, NOFUEL; st G_SIPN, 0;`): no probe budget, an empty in-progress stack.  (The
other three, `G_SS`, `G_CHEAP`, `G_LSPN`, have no cell in L2a.) -/
def recStart (s : State) : State :=
  setT (fun t => { t with sip := [] }) (setT (fun t => { t with burn := none }) s)

/-- **One theorem (`isThm`) or definition record accepted by the flat machine**, from the state
`s` to the state `s'`, with the snapshot segment `seg` of its run: the model-free guards of the
front door hold, the state holds the constant table of the environment (`CtOK`: the obligation
of the ingest and of the installs) and nodes `tn`, `vn` that denote the record's type and
value, and `nm_check` over the machine of some level `j` at some fuels `k` (of `eval`) and `n`
returns `true` from `recStart s`.  Nothing is said of the caches of `s`: they are what the
boundary before the record left (`Bnd`). -/
def Rec2 (env : Env) (s s' : State) (cv : ConstantVal) (value : Expr) (isThm : Bool)
    (seg : List Snap) : Prop :=
  (headerB env cv && valueB env cv value) = true ∧
    ∃ (tn vn k j n : Nat),
      CtOK env s ∧ NR s tn cv.type ∧ NR s vn value ∧
        engineRecord2 ops cmp k
          (infer2 ops lo (leaf2 ops lo)
            (orcOf ops io li (partsOf ops io li lo cmp k) k
              (orcAt2 ops io li lo (partsOf ops io li lo cmp k) k j))
            ((partsOf ops io li lo cmp k).arms
              (orcAt2 ops io li lo (partsOf ops io li lo cmp k) k j)) k n)
          (whnf2 ops
            (steps ops io li
              ((partsOf ops io li lo cmp k).sub
                (orcAt2 ops io li lo (partsOf ops io li lo cmp k) k j)) k) n)
          (check2 ops lo (leaf2 ops lo)
            (orcOf ops io li (partsOf ops io li lo cmp k) k
              (orcAt2 ops io li lo (partsOf ops io li lo cmp k) k j))
            ((partsOf ops io li lo cmp k).arms
              (orcAt2 ops io li lo (partsOf ops io li lo cmp k) k j)) k (n + 1))
          tn vn isThm (recStart s) = .ok true s' seg

/-- **An axiom's type accepted by the flat machine**: a closed term of the environment, whose sort
is inferred from the start of a judgement. -/
def Ty2 (env : Env) (s s' : State) (ty : Expr) (seg : List Snap) : Prop :=
  tyB env ty = true ∧
    ∃ (tn k j n l : Nat), CtOK env s ∧ NR s tn ty ∧
      engineTy2
        (infer2 ops lo (leaf2 ops lo)
          (orcOf ops io li (partsOf ops io li lo cmp k) k
            (orcAt2 ops io li lo (partsOf ops io li lo cmp k) k j))
          ((partsOf ops io li lo cmp k).arms
            (orcAt2 ops io li lo (partsOf ops io li lo cmp k) k j)) k n)
        (whnf2 ops
          (steps ops io li
            ((partsOf ops io li lo cmp k).sub
              (orcAt2 ops io li lo (partsOf ops io li lo cmp k) k j)) k) n)
        tn (recStart s) = .ok l s' seg

end Top

/-- **A stream accepted by the hybrid, with the state of the flat machine carried from record
to record**: con-leche's checker on every record it is given (`old`; the state of the flat
machine is not touched), the record relation `R` on theorem and definition records.  The state
argument is the state the last run of `nm_check` left (at the start: the state of the boot);
before a record the driver takes it across a boundary `Bnd` (the region kept, or reset) to the
state the record runs from.  `L` lists the snapshot segments of the `R` records in stream
order.  `T` is the relation on an axiom's type. -/
inductive Run2 (R : Env → State → State → ConstantVal → Expr → Bool → List Snap → Prop)
    (Q : Env → State → Declaration → Env → State → List (List Snap) → Prop)
    (T : Env → State → State → Expr → List Snap → Prop) (pins : List NatOpPinSet) :
    Env → State → List Declaration → Env → List (List Snap) → Prop
  | nil {env : Env} {s : State} : Run2 R Q T pins env s [] env []
  | old {env env₁ env₂ : Env} {s : State} {d : Declaration} {ds : List Declaration}
      {L : List (List Snap)} :
      checkDecl .verified (pureOps .verified) pins env d = .ok env₁ →
      Run2 R Q T pins env₁ s ds env₂ L → Run2 R Q T pins env s (d :: ds) env₂ L
  | thm {env env₂ : Env} {s s₀ s₁ : State} {cv : ConstantVal} {value : Expr}
      {ds : List Declaration} {seg : List Snap} {L : List (List Snap)} :
      Bnd s s₀ → R env s₀ s₁ cv value true seg →
      Run2 R Q T pins (env.consC (thmC cv)) s₁ ds env₂ L →
      Run2 R Q T pins env s (.thmDecl cv value :: ds) env₂ (seg :: L)
  | defn {env env₂ : Env} {s s₀ s₁ : State} {cv : ConstantVal} {value : Expr}
      {hint : ReducibilityHint} {ds : List Declaration} {seg : List Snap}
      {L : List (List Snap)} :
      Bnd s s₀ → R env s₀ s₁ cv value false seg →
      Run2 R Q T pins (env.consC (defnC cv value hint)) s₁ ds env₂ L →
      Run2 R Q T pins env s (.defnDecl cv value hint :: ds) env₂ (seg :: L)
  /-- a record whose facts the driver knows without the engine (the quotient's constants) -/
  | facts {env env₁ env₂ : Env} {s : State} {d : Declaration} {ds : List Declaration}
      {L : List (List Snap)} :
      DeclFacts env d env₁ → Run2 R Q T pins env₁ s ds env₂ L →
      Run2 R Q T pins env s (d :: ds) env₂ L
  | opq {env env₂ : Env} {s s₀ s₁ : State} {cv : ConstantVal} {value : Expr}
      {ds : List Declaration} {seg : List Snap} {L : List (List Snap)} :
      Bnd s s₀ → R env s₀ s₁ cv value false seg → cv.name ∉ ConLeche.reduceOpNames →
      Run2 R Q T pins (env.consC (.axiomInfo cv)) s₁ ds env₂ L →
      Run2 R Q T pins env s (.opaqueDecl cv value :: ds) env₂ (seg :: L)
  | axm {env env₂ : Env} {s s₀ s₁ : State} {cv : ConstantVal}
      {ds : List Declaration} {seg : List Snap} {L : List (List Snap)} :
      Bnd s s₀ → T env s₀ s₁ cv.type seg → HeaderGuards env cv → AxOk env cv →
      Run2 R Q T pins (env.consC (.axiomInfo cv)) s₁ ds env₂ L →
      Run2 R Q T pins env s (.axiomDecl cv :: ds) env₂ (seg :: L)
  | skip {env env₂ : Env} {s s₀ s₁ : State} {cv : ConstantVal}
      {ds : List Declaration} {seg : List Snap} {L : List (List Snap)} :
      Bnd s s₀ → T env s₀ s₁ cv.type seg → cv.name = ConLeche.sorryAxName →
      Run2 R Q T pins env s₁ ds env₂ L →
      Run2 R Q T pins env s (.axiomDecl cv :: ds) env₂ (seg :: L)
  /-- a record of any other kind that the machine checks itself: `Q` relates the state before it to
  the state after it, with the segments of its engine queries -/
  | oth {env env₁ env₂ : Env} {s s₁ : State} {d : Declaration} {ds : List Declaration}
      {L' L : List (List Snap)} :
      Q env s d env₁ s₁ L' → Run2 R Q T pins env₁ s₁ ds env₂ L →
      Run2 R Q T pins env s (d :: ds) env₂ (L' ++ L)

section Thm
variable {V : Type w} [SetTheory V]
variable {ops : AtomOps} {io : InstOps} {li : LitOps} {lo : LvlOps} {cmp : LvlCmp}

/-- **A part of a run that establishes `P`**: from related tables (`Carry`), under the policy of any
trace that names the snapshots of its segments, there are tables after it that are related to its
last state; at every model of the environment their invariant is kept and `P` holds. -/
def QP2 (V : Type w) [SetTheory V] (env : Env) (s s' : State) (L : List (List Snap))
    (P : EnvModel V env → Prop) : Prop :=
  ∀ (tr : Nat → Option Snap) (t : St), AgreeSeg tr t.clk L.flatten → Carry env s t →
    ∃ t' : St, (nmCoreS V (Policy.trace tr)).QryP env t t' P ∧
      t'.clk = t.clk + L.flatten.length ∧ Carry env s' t'

namespace QP2
variable {env : Env} {s s' s'' : State} {L L' : List (List Snap)} {P Q : EnvModel V env → Prop}

theorem nil (h : ∀ m, P m) : QP2 V env s s [] P :=
  fun _ t _ hC => ⟨t, fun m _ hI => ⟨h m, hI⟩, rfl, hC⟩

theorem mono (h : QP2 V env s s' L P) (hPQ : ∀ m, OffBase env m.M → P m → Q m) :
    QP2 V env s s' L Q := fun tr t hag hC =>
  have ⟨t', h1, h2, h3⟩ := h tr t hag hC
  ⟨t', fun m hoff hI => have ⟨a, b⟩ := h1 m hoff hI; ⟨hPQ m hoff a, b⟩, h2, h3⟩

theorem seq (h : QP2 V env s s' L P) (h' : QP2 V env s' s'' L' Q) :
    QP2 V env s s'' (L ++ L') fun m => P m ∧ Q m := fun tr t hag hC => by
  rw [List.flatten_append] at hag
  obtain ⟨t', h1, h2, h3⟩ := h tr t hag.left hC
  obtain ⟨t'', h4, h5, h6⟩ := h' tr t' (h2 ▸ hag.right) h3
  exact ⟨t'', fun m hoff hI => have ⟨a, b⟩ := h1 m hoff hI; have ⟨c, d⟩ := h4 m hoff b; ⟨⟨a, c⟩, d⟩,
    by rw [h5, h2, List.flatten_append, List.length_append, Nat.add_assoc], h6⟩

/-- A boundary establishes nothing and costs nothing. -/
theorem bnd (h : Bnd s s') : QP2 V env s s' [] fun _ => True := fun _ t _ hC => by
  obtain ⟨hI, t₀, hsub, hclk, hT⟩ := h.rel hC
  exact ⟨t₀, fun m _ hI => ⟨trivial, hI.weaken hsub⟩, by rw [hclk]; rfl, hI, env, EnvLe.refl _, hT⟩

/-- **A computation of the flat machine from the start of a judgement** that simulates a
computation of L1's engine whose answers satisfy `Qs`. -/
theorem qry {α β : Type} {c2 : K α} {cS : (Nat → Option Snap) → NM.M St β}
    {Qs : (Nat → Option Snap) → (m : EnvModel V env) → β → Prop} {R : State → α → β → Prop} {a : α}
    {seg : List Snap} (hct : CtOK env s)
    (hsim : ∀ tr, Sim env tr (fun x => x = recStart s) c2 (cS tr) R)
    (heng : ∀ tr, EngineS V env (cS tr) (Qs tr)) (hrun : c2 (recStart s) = .ok a s' seg)
    (hP : ∀ tr m b, OffBase env m.M → R s' a b → Qs tr m b → P m) :
    QP2 V env s s' [seg] P := fun tr t hag hC => by
  rw [show [seg].flatten = seg by simp] at hag ⊢
  obtain ⟨hI, env₀, he, hT⟩ := hC
  obtain ⟨hIb, -⟩ := hI.setBurn none
  obtain ⟨hIs, -⟩ := hIb.setSip [] (fun _ hp => nomatch hp)
  have hTs : TRel env (recStart s) { t with burn := none, sip := [] } :=
    (((hT.envLe he).rel hct).setBurn none).setSip [] [] rfl
  have h1 := hsim tr (recStart s) { t with burn := none, sip := [] } hIs rfl hTs
  rw [hrun] at h1
  obtain ⟨hI', -, b, t', hS, hT', hclk, hR⟩ := h1 hag
  have hsub : St.Sub { t with burn := none, sip := [] } t :=
    ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
      fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
  exact ⟨t', fun m hoff hinv => have ⟨q, i⟩ := EngineS.qryP hsub (heng tr) hS m hoff hinv
      ⟨hP tr m b hoff hR q, i⟩, hclk, hI', env, EnvLe.refl _, hT'.toN⟩
end QP2

/-- **A record that the machine's own queries justify.** -/
def Oth2 (V : Type w) [SetTheory V] (env : Env) (s : State) (d : Declaration) (env₁ : Env)
    (s₁ : State) (L : List (List Snap)) : Prop :=
  ∃ P : EnvModel V env → Prop, QP2 V env s s₁ L P ∧ SemStep V env d env₁ P

/-- **An accepted record of the flat machine is an accepted record of L1's stateful machine**:
from a state related to the L1 tables `t` (`Inv`, `TRelN`), under the policy of any trace that
names the record's snapshots from the clock of `t` on; the L1 record starts from `t` with the
budget cleared and the in-progress stack emptied (a part of `t`: `St.Sub` reads neither); the
state it leaves is related to the L1 tables the record leaves. -/
theorem rec2_run (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hli : li.OK) (hlo : lo.OK)
    (hcmp : cmp.OK) {env : Env} {s s' : State} {cv : ConstantVal}
    {value : Expr} {isThm : Bool} {seg : List Snap}
    (h : Rec2 ops io li lo cmp env s s' cv value isThm seg) {t : St} (hI : Inv s)
    (hT : TRelN env s t) (tr : Nat → Option Snap) (hag : AgreeSeg tr t.clk seg) :
    HeaderGuards env cv ∧
      ∃ t₁ j n st', t₁.Sub t ∧ t₁.clk = t.clk ∧
        checkRecordS (Policy.trace tr) env j n t₁ cv value isThm = some st' ∧
        st'.clk = t.clk + seg.length ∧ Inv s' ∧ TRelN env s' st' := by
  obtain ⟨hg, tn, vn, k, j, n, hct, hnt, hnv, hrun⟩ := h
  obtain ⟨hIb, -⟩ := hI.setBurn none
  obtain ⟨hIs, -⟩ := hIb.setSip [] (fun _ hp => nomatch hp)
  have hTs : TRel env (recStart s) { t with burn := none, sip := [] } :=
    ((hT.rel hct).setBurn none).setSip [] [] rfl
  have hPP := partsOf_ok (env := env) (tr := tr) (k := k) hops hk hio hli hlo hcmp
  have ho := tower_ok (env := env) (tr := tr) (k := k) hops hk hio hli hlo hPP j
  have hSb := hPP.sub _ _ ho
  have hg' := hg
  rw [Bool.and_eq_true] at hg'
  have hsim := sim_engineRecord (env := env) (tr := tr) hops hk hcmp (k := k)
    (knot2_tower (k := k) hops hk hio hli hlo hPP j n).1
    (knot_simF' hops hk hio hli hSb k n).2.2.red
    (knot2_tower (k := k) hops hk hio hli hlo hPP j (n + 1)).2
    (headerB_sound hg'.1).closed (valueB_sound hg'.2).closed tn vn isThm
    (recStart s) { t with burn := none, sip := [] } hIs ⟨hnt, hnv⟩ hTs
  rw [hrun] at hsim
  obtain ⟨hI', -, b, t', hS, hT', hclk, hb⟩ := hsim hag
  obtain rfl : b = true := hb
  refine ⟨headerB_sound hg'.1, { t with burn := none, sip := [] }, j, n, t',
    ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
      fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩, rfl, ?_, hclk, hI', hT'.toN⟩
  unfold checkRecordS
  rw [if_pos hg, engineRecordS_eq, hS]

/-- **An axiom's type accepted by the flat machine is accepted by L1's stateful machine**
(`rec2_run` for the type alone). -/
theorem ty2_run (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hli : li.OK) (hlo : lo.OK)
    (hcmp : cmp.OK) {env : Env} {s s' : State} {ty : Expr} {seg : List Snap}
    (h : Ty2 ops io li lo cmp env s s' ty seg) {t : St} (hI : Inv s)
    (hT : TRelN env s t) (tr : Nat → Option Snap) (hag : AgreeSeg tr t.clk seg) :
    ∃ t₁ j n st', t₁.Sub t ∧ t₁.clk = t.clk ∧
        checkTypeS (Policy.trace tr) env j n t₁ ty = some st' ∧
        st'.clk = t.clk + seg.length ∧ Inv s' ∧ TRelN env s' st' := by
  obtain ⟨hg, tn, k, j, n, l, hct, hnt, hrun⟩ := h
  obtain ⟨hIb, -⟩ := hI.setBurn none
  obtain ⟨hIs, -⟩ := hIb.setSip [] (fun _ hp => nomatch hp)
  have hTs : TRel env (recStart s) { t with burn := none, sip := [] } :=
    ((hT.rel hct).setBurn none).setSip [] [] rfl
  have hPP := partsOf_ok (env := env) (tr := tr) (k := k) hops hk hio hli hlo hcmp
  have ho := tower_ok (env := env) (tr := tr) (k := k) hops hk hio hli hlo hPP j
  have hSb := hPP.sub _ _ ho
  have hsim := sim_engineTy (env := env) (tr := tr) (j := j) (n := n)
    (knot2_tower (k := k) hops hk hio hli hlo hPP j n).1
    (knot_simF' hops hk hio hli hSb k n).2.2.red (tyB_sound hg).1 tn
    (recStart s) { t with burn := none, sip := [] } hIs hnt hTs
  rw [hrun] at hsim
  obtain ⟨hI', -, b, t', hS, hT', hclk, -⟩ := hsim hag
  refine ⟨{ t with burn := none, sip := [] }, j, n, t',
    ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
      fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩, rfl, ?_, hclk, hI', hT'.toN⟩
  unfold checkTypeS
  rw [ite_eq_left hg, hS]

/-- A stream accepted by the hybrid with `R` is a run of L1's hybrid under the policy of any
trace that names the snapshots of the records, if every `R` record is an L1 record from related
tables that leaves related tables.  The L1 run starts every record from a part of the tables
the record before left (`Bnd.rel`). -/
theorem run2_crun {R : Env → State → State → ConstantVal → Expr → Bool → List Snap → Prop}
    (hR : ∀ env s s' cv value isThm seg, R env s s' cv value isThm seg → ∀ t, Inv s →
      TRelN env s t → ∀ tr, AgreeSeg tr t.clk seg → HeaderGuards env cv ∧
        ∃ t₁ j n st', t₁.Sub t ∧ t₁.clk = t.clk ∧
          checkRecordS (Policy.trace tr) env j n t₁ cv value isThm = some st' ∧
          st'.clk = t.clk + seg.length ∧ Inv s' ∧ TRelN env s' st')
    {Q : Env → State → Declaration → Env → State → List (List Snap) → Prop}
    (hQ : ∀ env s d env₁ s₁ L, Q env s d env₁ s₁ L → Oth2 V env s d env₁ s₁ L)
    {T : Env → State → State → Expr → List Snap → Prop}
    (hTy : ∀ env s s' ty seg, T env s s' ty seg → ∀ t, Inv s → TRelN env s t → ∀ tr,
      AgreeSeg tr t.clk seg →
        ∃ t₁ j n st', t₁.Sub t ∧ t₁.clk = t.clk ∧
          checkTypeS (Policy.trace tr) env j n t₁ ty = some st' ∧
          st'.clk = t.clk + seg.length ∧ Inv s' ∧ TRelN env s' st')
    {pins : List NatOpPinSet} {env env' : Env} {s : State} {ds : List Declaration}
    {L : List (List Snap)} (h : Run2 R Q T pins env s ds env' L) :
    ∀ (tr : Nat → Option Snap) (st : St), AgreeSeg tr st.clk L.flatten → Carry env s st →
      ∃ st', CRun (nmCoreS V (Policy.trace tr)) pins env st ds env' st' := by
  have subT : ∀ {a b c : St}, a.Sub b → b.Sub c → a.Sub c := fun h1 h2 =>
    ⟨fun p h => h2.wcc p (h1.wcc p h), fun p h => h2.w p (h1.w p h),
      fun p h => h2.red p (h1.red p h), fun p h => h2.tyio p (h1.tyio p h),
      fun p h => h2.tyf p (h1.tyf p h), fun p h => h2.pos p (h1.pos p h),
      fun p h => h2.prf p (h1.prf p h), fun p h => h2.chk p (h1.chk p h),
      fun p h => h2.org p (h1.org p h), fun p h => h2.guard p (h1.guard p h)⟩
  induction h with
  | nil => exact fun _ st _ _ => ⟨st, .nil⟩
  | old hd _ ih =>
    intro tr st hag hC
    have hp := ConLeche.Cached.checkDecl_pushes hd
    obtain ⟨st', h'⟩ := ih tr st hag
      (hC.envLe (hp ▸ EnvLe.push (ConLeche.Cached.checkDecl_fresh hd).2))
    exact ⟨st', .cons (.old hd) h'⟩
  | @thm env env₂ s s₀ s₁ cv value ds seg L hb hr _ ih =>
    intro tr st hag hC
    rw [List.flatten_cons] at hag
    obtain ⟨hI0, t₀, hsub, hclk0, hT0⟩ := hb.rel hC
    obtain ⟨g, t₁, j, n, st1, hsub1, -, h1, hclk1, hI1, hT1⟩ :=
      hR _ _ _ _ _ _ _ hr t₀ hI0 hT0 tr (hclk0 ▸ hag.left)
    have hsub := subT hsub1 hsub
    have he : EnvLe env (env.consC (thmC cv)) :=
      EnvLe.push (L := [thmC cv]) (Q := [])
        (fun c hc => by rw [List.mem_singleton.mp hc]; exact g.fresh)
    obtain ⟨st', h'⟩ := ih tr st1 (by rw [hclk1, hclk0]; exact hag.right)
      (Carry.envLe ⟨hI1, env, EnvLe.refl _, hT1⟩ he)
    exact ⟨st', .cons (.thm ⟨j, n, t₁, hsub, h1⟩) h'⟩
  | @defn env env₂ s s₀ s₁ cv value hint ds seg L hb hr _ ih =>
    intro tr st hag hC
    rw [List.flatten_cons] at hag
    obtain ⟨hI0, t₀, hsub, hclk0, hT0⟩ := hb.rel hC
    obtain ⟨g, t₁, j, n, st1, hsub1, -, h1, hclk1, hI1, hT1⟩ :=
      hR _ _ _ _ _ _ _ hr t₀ hI0 hT0 tr (hclk0 ▸ hag.left)
    have hsub := subT hsub1 hsub
    have he : EnvLe env (env.consC (defnC cv value hint)) :=
      EnvLe.push (L := [defnC cv value hint]) (Q := [])
        (fun c hc => by rw [List.mem_singleton.mp hc]; exact g.fresh)
    obtain ⟨st', h'⟩ := ih tr st1 (by rw [hclk1, hclk0]; exact hag.right)
      (Carry.envLe ⟨hI1, env, EnvLe.refl _, hT1⟩ he)
    exact ⟨st', .cons (.defn ⟨j, n, t₁, hsub, h1⟩) h'⟩
  | facts hd _ ih =>
    intro tr st hag hC
    obtain ⟨st', h'⟩ := ih tr st hag (hC.envLe (hd.push ▸ EnvLe.push hd.fresh))
    exact ⟨st', .cons (.facts hd) h'⟩
  | @opq env env₂ s s₀ s₁ cv value ds seg L hb hr hnr _ ih =>
    intro tr st hag hC
    rw [List.flatten_cons] at hag
    obtain ⟨hI0, t₀, hsub, hclk0, hT0⟩ := hb.rel hC
    obtain ⟨g, t₁, j, n, st1, hsub1, -, h1, hclk1, hI1, hT1⟩ :=
      hR _ _ _ _ _ _ _ hr t₀ hI0 hT0 tr (hclk0 ▸ hag.left)
    have hsub := subT hsub1 hsub
    have he : EnvLe env (env.consC (.axiomInfo cv)) :=
      EnvLe.push (L := [.axiomInfo cv]) (Q := [])
        (fun c hc => by rw [List.mem_singleton.mp hc]; exact g.fresh)
    obtain ⟨st', h'⟩ := ih tr st1 (by rw [hclk1, hclk0]; exact hag.right)
      (Carry.envLe ⟨hI1, env, EnvLe.refl _, hT1⟩ he)
    exact ⟨st', .cons (.opq ⟨j, n, t₁, hsub, h1⟩ hnr) h'⟩
  | @axm env env₂ s s₀ s₁ cv ds seg L hb hr g hok _ ih =>
    intro tr st hag hC
    rw [List.flatten_cons] at hag
    obtain ⟨hI0, t₀, hsub, hclk0, hT0⟩ := hb.rel hC
    obtain ⟨t₁, j, n, st1, hsub1, -, h1, hclk1, hI1, hT1⟩ :=
      hTy _ _ _ _ _ hr t₀ hI0 hT0 tr (hclk0 ▸ hag.left)
    have hsub := subT hsub1 hsub
    have he : EnvLe env (env.consC (.axiomInfo cv)) :=
      EnvLe.push (L := [.axiomInfo cv]) (Q := [])
        (fun c hc => by rw [List.mem_singleton.mp hc]; exact g.fresh)
    obtain ⟨st', h'⟩ := ih tr st1 (by rw [hclk1, hclk0]; exact hag.right)
      (Carry.envLe ⟨hI1, env, EnvLe.refl _, hT1⟩ he)
    exact ⟨st', .cons (.axm ⟨j, n, t₁, hsub, h1⟩ g hok) h'⟩
  | @skip env env₂ s s₀ s₁ cv ds seg L hb hr hn _ ih =>
    intro tr st hag hC
    rw [List.flatten_cons] at hag
    obtain ⟨hI0, t₀, hsub, hclk0, hT0⟩ := hb.rel hC
    obtain ⟨t₁, j, n, st1, hsub1, -, h1, hclk1, hI1, hT1⟩ :=
      hTy _ _ _ _ _ hr t₀ hI0 hT0 tr (hclk0 ▸ hag.left)
    obtain ⟨st', h'⟩ := ih tr st1 (by rw [hclk1, hclk0]; exact hag.right)
      ⟨hI1, env, EnvLe.refl _, hT1⟩
    exact ⟨st', .cons (.skip ⟨j, n, t₁, subT hsub1 hsub, h1⟩ hn) h'⟩
  | @oth env env₁ env₂ s s₁ d ds L' L hq _ ih =>
    intro tr st hag hC
    rw [List.flatten_append] at hag
    obtain ⟨P, hq, hs⟩ := hQ _ _ _ _ _ _ hq
    obtain ⟨st1, h1, hclk1, hC1⟩ := hq tr st hag.left hC
    obtain ⟨st', h'⟩ := ih tr st1 (by rw [hclk1]; exact hag.right)
      (hC1.envLe (hs.push ▸ EnvLe.push hs.fresh))
    exact ⟨st', .cons (.sem h1 hs) h'⟩

/-- **The end-to-end theorem of the flat machine, with the caches retained across records.**
A stream accepted by the hybrid of con-leche's checker and the flat machine's record driver
has a model, and no constant of it has type `False`.  The driver: theorem and definition
records are checked by `nm_check` on ids; between two such runs the region is kept or reset
(`Bnd`); the state `s₀` before the first record has empty caches.  Hypotheses: the contracts of
the services (level instantiation, instances, numerals, level constructors, level comparison),
and what `Run2` states of the stream: the ingest and driver facts of each record (`Rec2`:
`CtOK`, the nodes of the type and the value, the guards) and the steps of the other record
kinds.  No part of the flat machine is a parameter. -/
theorem nm_modelL2 (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hli : li.OK) (hlo : lo.OK)
    (hcmp : cmp.OK) {pins : List NatOpPinSet}
    {ds : List Declaration} {env' : Env} {L : List (List Snap)} {s₀ : State} (h0 : Inv s₀)
    (hc0 : s₀.c = {})
    (h : Run2 (Rec2 ops io li lo cmp) (Oth2 V) (Ty2 ops io li lo cmp) pins Env.empty s₀ ds env' L) :
    Nonempty (EnvModel V (streamEnv ds)) ∧
      ∀ c ∈ (streamEnv ds).consts, c.toConstantVal.type = .const falseName [] → False := by
  obtain ⟨st', hrun⟩ := run2_crun (V := V)
    (fun env s s' cv value isThm seg hr t hI hT tr hag =>
      rec2_run hops hk hio hli hlo hcmp hr hI hT tr hag)
    (fun _ _ _ _ _ _ h => h)
    (fun env s s' ty seg hr t hI hT tr hag =>
      ty2_run hops hk hio hli hlo hcmp hr hI hT tr hag)
    h (fun i => L.flatten[i]?) {} (fun i x hx => by rw [Nat.zero_add]; exact hx)
    ⟨h0, Env.empty, EnvLe.refl _, TRelN.fresh hc0 0⟩
  exact nm_modelS hrun

end Thm

end NM.L2

#print axioms NM.L2.sim_engineRecord
#print axioms NM.L2.rec2_run
#print axioms NM.L2.nm_modelL2
