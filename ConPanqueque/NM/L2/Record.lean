import ConPanqueque.NM.L2.CvArm
import ConPanqueque.NM.S.Core

/-!
# NM/L2/Record: the record driver on the flat stores, and `nm_modelL2` (U7)

* `rootF0`, `sim_rootF0`: `fr_root(0)`, the root frame at the identity instance.
* `engineRecord2`, **`sim_engineRecord`**: `nm_check` (`14_cv.pk`) on ids: the type node typed
  under the root frame and reduced to a sort, the `Prop` test of a theorem (`lv_eq(u, 0)`), the
  value of the type, the value node typed, `check_ty`; against L1's `engineRecordS`
  (`engineRecordS_eq`), for every node walk, reduction and check that simulate.
* `TRel.fresh`: a state with empty caches is related to the empty L1 tables at any clock.
* `Rec2`: **one accepted record of the flat machine**: the model-free guards of the front door
  (`headerB`, `valueB`), and a run of `engineRecord2` over the tower of a level that returns
  `true`, from a state with empty caches (the state after `region_reset`) whose stores and
  constant table the ingest established (`Inv`, `CtOK`) and in which two nodes denote the
  record's type and value.
* `Run2`: a stream accepted by the hybrid of con-leche's checker (every other record kind) and
  the flat machine (theorem and definition records).
* **`nm_modelL2`**: such a stream has a model, and no constant of it has type `False`.  Its
  hypotheses are the contracts of the services and `Rest.OK` (what of the flat machine is not
  yet flat text with a simulation theorem).

The driver modelled here resets the region before every record (`nm_boundary` does so only
when the region is large: retention across records is a refinement, L2-ARCH 9.5).  The trace
of the L1 run is built from the snapshot segments of the records in stream order (L2-ARCH 9.4
risk 8).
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
    internF_spec (fr := ⟨0, []⟩) hI.wf hI.wf.atoms.nin (fun _ hx => nomatch hx) hm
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

/-! ## A state after `region_reset` -/

/-- **A state with empty caches is related to the empty L1 tables**, at any clock. -/
theorem TRel.fresh {s : State} (hc : s.c = {}) (hct : CtOK env s) (c : Nat) :
    TRel env s { clk := c } := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hct, ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, rfl, ?_⟩⟩⟩ <;>
    simp [hc, absOrg]

theorem St.Sub.fresh (c : Nat) (st : St) : St.Sub { clk := c } st := by
  constructor <;> intro p hp <;> cases hp

end

/-! ## One record, a stream, and the end-to-end theorem -/

section Top
variable (ops : AtomOps) (io : InstOps) (li : LitOps) (lo : LvlOps) (cmp : LvlCmp) (P : Rest)

/-- **One theorem (`isThm`) or definition record accepted by the flat machine**, with the
snapshot segment `seg` of its run: the model-free guards of the front door hold, and
`nm_check` over the machine of some level `j` at some fuels `k` (of `eval`) and `n` returns
`true` from a state `s`
with empty caches (the region after `region_reset`) whose stores and constant table are those
of the environment (`Inv`, `CtOK`: the obligations of the ingest) and in which the nodes `tn`,
`vn` denote the record's type and value. -/
def Rec2 (env : Env) (cv : ConstantVal) (value : Expr) (isThm : Bool) (seg : List Snap) :
    Prop :=
  (headerB env cv && valueB env cv value) = true ∧
    ∃ (s s' : State) (tn vn k j n : Nat),
      Inv s ∧ s.c = {} ∧ CtOK env s ∧ NR s tn cv.type ∧ NR s vn value ∧
        engineRecord2 ops cmp k
          (infer2 ops lo (leaf2 ops lo)
            (orcOf ops io li (partsOf ops io li lo cmp k P) k
              (orcAt2 ops io li lo (partsOf ops io li lo cmp k P) k j))
            ((partsOf ops io li lo cmp k P).arms
              (orcAt2 ops io li lo (partsOf ops io li lo cmp k P) k j)) k n)
          (whnf2 ops
            (steps ops io li
              ((partsOf ops io li lo cmp k P).sub
                (orcAt2 ops io li lo (partsOf ops io li lo cmp k P) k j)) k) n)
          (check2 ops lo (leaf2 ops lo)
            (orcOf ops io li (partsOf ops io li lo cmp k P) k
              (orcAt2 ops io li lo (partsOf ops io li lo cmp k P) k j))
            ((partsOf ops io li lo cmp k P).arms
              (orcAt2 ops io li lo (partsOf ops io li lo cmp k P) k j)) k (n + 1))
          tn vn isThm s = .ok true s' seg

end Top

/-- **A stream accepted by the hybrid**: con-leche's checker on every record it is given
(`old`), the record relation `R` on theorem and definition records; `L` lists the snapshot
segments of the `R` records in stream order. -/
inductive Run2 (R : Env → ConstantVal → Expr → Bool → List Snap → Prop)
    (pins : List NatOpPinSet) : Env → List Declaration → Env → List (List Snap) → Prop
  | nil {env : Env} : Run2 R pins env [] env []
  | old {env env₁ env₂ : Env} {d : Declaration} {ds : List Declaration} {L : List (List Snap)} :
      checkDecl .verified (pureOps .verified) pins env d = .ok env₁ →
      Run2 R pins env₁ ds env₂ L → Run2 R pins env (d :: ds) env₂ L
  | thm {env env₂ : Env} {cv : ConstantVal} {value : Expr} {ds : List Declaration}
      {seg : List Snap} {L : List (List Snap)} :
      R env cv value true seg → Run2 R pins (env.consC (thmC cv)) ds env₂ L →
      Run2 R pins env (.thmDecl cv value :: ds) env₂ (seg :: L)
  | defn {env env₂ : Env} {cv : ConstantVal} {value : Expr} {hint : ReducibilityHint}
      {ds : List Declaration} {seg : List Snap} {L : List (List Snap)} :
      R env cv value false seg → Run2 R pins (env.consC (defnC cv value hint)) ds env₂ L →
      Run2 R pins env (.defnDecl cv value hint :: ds) env₂ (seg :: L)

section Thm
variable {V : Type w} [SetTheory V]
variable {ops : AtomOps} {io : InstOps} {li : LitOps} {lo : LvlOps} {cmp : LvlCmp} {P : Rest}

/-- **An accepted record of the flat machine is an accepted record of L1's stateful machine**,
from the empty tables at any clock `c`, under the policy of any trace that names the record's
snapshots from `c` on. -/
theorem rec2_run (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hli : li.OK) (hlo : lo.OK)
    (hcmp : cmp.OK) (hP : ∀ env tr, P.OK env tr) {env : Env} {cv : ConstantVal} {value : Expr}
    {isThm : Bool} {seg : List Snap} (h : Rec2 ops io li lo cmp P env cv value isThm seg)
    (tr : Nat → Option Snap) (c : Nat) (hag : AgreeSeg tr c seg) :
    ∃ j n st', checkRecordS (Policy.trace tr) env j n { clk := c } cv value isThm = some st' ∧
      st'.clk = c + seg.length := by
  obtain ⟨hg, s, s', tn, vn, k, j, n, hI, hc, hct, hnt, hnv, hrun⟩ := h
  have hPP := partsOf_ok (env := env) (tr := tr) (k := k) hops hk hio hli hlo hcmp (hP env tr)
  have ho := tower_ok (env := env) (tr := tr) (k := k) hops hk hio hli hlo hPP j
  have hSb := hPP.sub _ _ ho
  have hg' := hg
  rw [Bool.and_eq_true] at hg'
  have hsim := sim_engineRecord (env := env) (tr := tr) hops hk hcmp (k := k)
    (knot2_tower (k := k) hops hk hio hli hlo hPP j n).1
    (knot_simF' hops hk hio hli hSb k n).2.2.red
    (knot2_tower (k := k) hops hk hio hli hlo hPP j (n + 1)).2
    (headerB_sound hg'.1).closed (valueB_sound hg'.2).closed tn vn isThm
    s { clk := c } hI ⟨hnt, hnv⟩ (TRel.fresh hc hct c)
  rw [hrun] at hsim
  obtain ⟨-, -, b, t', hS, -, hclk, hb⟩ := hsim hag
  obtain rfl : b = true := hb
  refine ⟨j, n, t', ?_, hclk⟩
  unfold checkRecordS
  rw [if_pos hg, engineRecordS_eq, hS]

/-- A stream accepted by the hybrid with `R` is a run of L1's hybrid under the policy of any
trace that names the snapshots of the records, if every `R` record is an L1 record from the
empty tables. -/
theorem run2_crun {R : Env → ConstantVal → Expr → Bool → List Snap → Prop}
    (hR : ∀ env cv value isThm seg, R env cv value isThm seg → ∀ tr c, AgreeSeg tr c seg →
      ∃ j n st', checkRecordS (Policy.trace tr) env j n { clk := c } cv value isThm = some st' ∧
        st'.clk = c + seg.length)
    {pins : List NatOpPinSet} {env env' : Env} {ds : List Declaration} {L : List (List Snap)}
    (h : Run2 R pins env ds env' L) :
    ∀ (tr : Nat → Option Snap) (c : Nat), AgreeSeg tr c L.flatten → ∀ st : St,
      ∃ st', CRun (nmCoreS V (Policy.trace tr)) pins env st ds env' st' := by
  induction h with
  | nil => exact fun _ _ _ st => ⟨st, .nil⟩
  | old hd _ ih =>
    intro tr c hag st
    obtain ⟨st', h'⟩ := ih tr c hag st
    exact ⟨st', .cons (.old hd) h'⟩
  | thm hr _ ih =>
    intro tr c hag st
    rw [List.flatten_cons] at hag
    obtain ⟨j, n, st1, h1, -⟩ := hR _ _ _ _ _ hr tr c hag.left
    obtain ⟨st', h'⟩ := ih tr _ hag.right st1
    exact ⟨st', .cons (.thm ⟨j, n, { clk := c }, St.Sub.fresh c st, h1⟩) h'⟩
  | defn hr _ ih =>
    intro tr c hag st
    rw [List.flatten_cons] at hag
    obtain ⟨j, n, st1, h1, -⟩ := hR _ _ _ _ _ hr tr c hag.left
    obtain ⟨st', h'⟩ := ih tr _ hag.right st1
    exact ⟨st', .cons (.defn ⟨j, n, { clk := c }, St.Sub.fresh c st, h1⟩) h'⟩

/-- **The end-to-end theorem of the flat machine.**  A stream accepted by the hybrid of
con-leche's checker and the flat machine's record driver (theorem and definition records, each
checked by `nm_check` on ids from a reset region) has a model, and no constant of it has type
`False`.  Hypotheses: the contracts of the services (level instantiation, instances, numerals,
level constructors, level comparison) and `Rest.OK`: the simulation statements of the parts of
the flat machine that are not yet flat text. -/
theorem nm_modelL2 (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hli : li.OK) (hlo : lo.OK)
    (hcmp : cmp.OK) (hP : ∀ env tr, P.OK env tr) {pins : List NatOpPinSet}
    {ds : List Declaration} {env' : Env} {L : List (List Snap)}
    (h : Run2 (Rec2 ops io li lo cmp P) pins Env.empty ds env' L) :
    Nonempty (EnvModel V (streamEnv ds)) ∧
      ∀ c ∈ (streamEnv ds).consts, c.toConstantVal.type = .const falseName [] → False := by
  obtain ⟨st', hrun⟩ := run2_crun (V := V)
    (fun env cv value isThm seg hr tr c hag =>
      rec2_run hops hk hio hli hlo hcmp hP hr tr c hag)
    h (fun i => L.flatten[i]?) 0 (fun i x hx => by rw [Nat.zero_add]; exact hx) {}
  exact nm_modelS hrun

end Thm

end NM.L2

#print axioms NM.L2.sim_engineRecord
#print axioms NM.L2.rec2_run
#print axioms NM.L2.nm_modelL2
