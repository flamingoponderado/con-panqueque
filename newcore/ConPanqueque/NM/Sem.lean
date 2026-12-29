import ConLeche.Model.Fold
import ConLeche.Model.IndTier
import ConLeche.Model.Rules.Motive
import ConLeche.Model.Rules.UnitSound
import ConLeche.Verify.IsModelRecords

/-!
# NM/Sem: the new core's semantic layer against con-leche's set model

Part 1: the top-level obligation (`Accepts`) and the fold step it buys (`hybrid_model`).
Part 2: the abstract machine's interpretation, rows, their survival, the union-find, the
per-operation soundness statements (`MachineSound`) and their composition (`accepts_of_machine`).

Everything here is stated against con-leche's own definitions.  No `sorry`.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory

universe w
variable {V : Type w} [SetTheory V]

/-- **The model-free guards on a constant's header** (what `ConstantValRun` carries besides its
runs).  The new front door must check each of these itself; none is semantic. -/
structure HeaderG (env : Env) (cv : ConstantVal) : Prop where
  fresh : env.find? cv.name = none
  closed : cv.type.looseBVarsBounded 0 = true
  nofvar : cv.type.hasFvar = false
  lps : cv.type.allLevelParamsDefined cv.levelParams = true
  resolve : cv.type.constsResolve env = true
  shape : LitShapeAt cv
  unreserved : reservedBasisNames.contains cv.name = false

/-- **The guards of a header without a gate.** -/
structure HeaderGuards (env : Env) (cv : ConstantVal) : Prop extends HeaderG env cv where
  /-- not one of the names whose installation carries certificates (`Nat.add`, `Nat.div`,
  `ByteArray.*`, `String.ofList`, `Char.ofNat`, …): those stay on con-leche's core -/
  notOp : natOpName cv.name = false

/-- **The model-free guards on a value.** -/
structure ValueGuards (env : Env) (cv : ConstantVal) (value : Expr) : Prop where
  closed : value.looseBVarsBounded 0 = true
  nofvar : value.hasFvar = false
  lps : value.allLevelParamsDefined cv.levelParams = true
  resolve : value.constsResolve env = true

/-- **The new core's semantic obligation for one `theorem`/`def` record**, at one model:
at every level valuation, the declared type is a graded type and the value is a graded member
of it. -/
def ValueRows (M : Name → List Nat → V) (cv : ConstantVal) (value : Expr) : Prop :=
  ∀ φ : Name → Nat,
    WellDenotedTy M φ σ₀ ρ₀ cv.type ∧
    WellDenoted M φ σ₀ ρ₀ value ∧
    eval M φ σ₀ ρ₀ value ∈ˢ eval M φ σ₀ ρ₀ cv.type

/-- **The extra obligation of a `theorem`**: its statement is a proposition at every level
valuation. -/
def PropRows (M : Name → List Nat → V) (cv : ConstantVal) : Prop :=
  ∀ φ : Name → Nat, eval M φ σ₀ ρ₀ cv.type ∈ˢ (univZero : V)


variable {env : Env}

/-- The extension is well formed: from the guards alone. -/
theorem envWF_thm (hwf : EnvWF env) {cv : ConstantVal} (g : HeaderG env cv) :
    EnvWF (env.consC (thmC cv)) :=
  EnvWF.cons (g.shape _ rfl) hwf
    ⟨g.nofvar, g.lps, Expr.constsResolve_mono g.resolve, g.closed,
      fun _ _ _ h => (nomatch h), fun _ _ _ _ _ h => (nomatch h)⟩

theorem envWF_defn (hwf : EnvWF env) {cv : ConstantVal} {value : Expr} (hint : ReducibilityHint)
    (g : HeaderG env cv) (gv : ValueGuards env cv value) :
    EnvWF (env.consC (defnC cv value hint)) :=
  EnvWF.cons (g.shape _ rfl) hwf
    ⟨g.nofvar, g.lps, Expr.constsResolve_mono g.resolve, g.closed,
      fun _ _ _ h => by
        obtain ⟨rfl, rfl, rfl⟩ := ConstantInfo.defnInfo.inj h
        exact ⟨gv.nofvar, gv.lps, Expr.constsResolve_mono gv.resolve, gv.closed⟩,
      fun _ _ _ _ _ h => (nomatch h)⟩

/-- **The `theorem` step from the semantic rows** (con-leche's `thmStep` with its run record
replaced by what the record is used for). -/
theorem thmStepSem (m : EnvModel V env) (hcov : LfpCover m [])
    {cv : ConstantVal} {value : Expr}
    (g : HeaderGuards env cv) (rows : ValueRows m.M cv value) (prop : PropRows m.M cv) :
    StepS V env m.M (env.consC (thmC cv)) := by
  have hfresh := g.fresh
  have hwf₂ := envWF_thm m.wf g.toHeaderG
  have hag := agreeOn_MWith (M := m.M) (fun _ => (pt : V)) hfresh
  have hrows : ∀ vals : List Nat, vals.length = cv.levelParams.length →
      WellDenotedTy m.M (Level.assign cv.levelParams vals) σ₀ ρ₀ cv.type ∧
        (pt : V) ∈ˢ eval m.M (Level.assign cv.levelParams vals) σ₀ ρ₀ cv.type := fun vals _ =>
    ⟨(rows _).1, eq_pt_of_mem_univZero (prop _) (rows _).2.2 ▸ (rows _).2.2⟩
  obtain ⟨m', hM', hL⟩ := harvestCons m (c₀ := thmC cv) _ hfresh hwf₂ g.unreserved
    (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
    (constTyS_of_rows m hfresh g.resolve hrows)
    (Defn.of_not_defn fun _ _ _ h => nomatch h)
    (reduceOpsS_cons_fresh m.laws.reduce_ops hfresh hag (Or.inl fun _ h => nomatch h))
    (ownedLawsS_fresh m (c₀ := thmC cv) hfresh hwf₂ g.notOp fun _ _ _ _ _ h => nomatch h)
    (consTransport.lfp m hfresh hwf₂ hag)
  have hag' : AgreeOn env m.M m'.M := by rw [hM']; exact hag
  refine ⟨m', hag', hcov.consValue hfresh hL (fun _ _ h => nomatch h)
    (fun _ _ _ _ h => nomatch h), newProofs_consC hfresh (fun cv' he => ?_) fun _ _ => ?_⟩
  · cases he
    exact (semPropTypeS_congr hag' g.resolve _).mp fun vals _ => prop _
  · rw [hM']; show MWith m.M cv.name _ cv.name = _; rw [MWith_self]

/-- **The `def` step from the semantic rows**, at a name that carries no certificate
(`HeaderGuards.notOp`). -/
theorem defnStepSem (m : EnvModel V env) (hcov : LfpCover m [])
    {cv : ConstantVal} {value : Expr} (hint : ReducibilityHint)
    (g : HeaderGuards env cv) (gv : ValueGuards env cv value) (rows : ValueRows m.M cv value) :
    StepS V env m.M (env.consC (defnC cv value hint)) := by
  have hfresh := g.fresh
  have hwf₂ := envWF_defn m.wf hint g.toHeaderG gv
  let L := valueLeaf m.M cv.levelParams value
  have hag := agreeOn_MWith (M := m.M) L hfresh
  have hdef : Defn (MWith m.M cv.name L) (defnC cv value hint) := by
    intro cv₂ value₂ hint₂ he vals
    injection he with h1 h2
    subst h1; subst h2
    exact ⟨by rw [show (defnC cv value hint).name = cv.name from rfl, MWith_self,
        ← eval_congr_M hag ρ₀ gv.resolve]; rfl,
      (WD_congr_M hag ρ₀ gv.resolve).mp (rows _).2.1⟩
  obtain ⟨m', hM', hL⟩ := harvestCons m (c₀ := defnC cv value hint) L hfresh hwf₂ g.unreserved
    (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
    (constTyS_of_rows m hfresh g.resolve fun vals _ => ⟨(rows _).1, (rows _).2.2⟩)
    hdef
    (reduceOpsS_cons_fresh m.laws.reduce_ops hfresh hag (Or.inl fun _ h => nomatch h))
    (ownedLawsS_fresh m (c₀ := defnC cv value hint) hfresh hwf₂ g.notOp
      fun _ _ _ _ _ h => nomatch h)
    (consTransport.lfp m hfresh hwf₂ hag)
  have hag' : AgreeOn env m.M m'.M := by rw [hM']; exact hag
  refine ⟨m', hag', hcov.consValue hfresh hL (fun _ _ h => nomatch h)
    (fun _ _ _ _ h => nomatch h), newProofs_consC hfresh (fun _ h => nomatch h) fun _ hs => ?_⟩
  have hs' : SemPropType m.M cv.levelParams cv.type := (semPropTypeS_congr hag' g.resolve _).mpr hs
  rw [hM']; show MWith m.M cv.name _ cv.name = _; rw [MWith_self]
  exact valueLeafS_pt_all gv.lps
    (valueLeafS_pt (fun vals _ => (rows (Level.assign cv.levelParams vals)).2.2) hs')

/-- The extension by a constant without a value is well formed: from the guards alone. -/
theorem envWF_axiom (hwf : EnvWF env) {cv : ConstantVal} (g : HeaderG env cv) :
    EnvWF (env.consC (.axiomInfo cv)) :=
  EnvWF.cons (g.shape _ rfl) hwf
    ⟨g.nofvar, g.lps, Expr.constsResolve_mono g.resolve, g.closed,
      fun _ _ _ h => (nomatch h), fun _ _ _ _ _ h => (nomatch h)⟩

/-- **The `opaque` step from the semantic rows**, at a name that is not a pinned reduce
operation: the constant is stored without its value, the model reads it as the value. -/
theorem opaqueStepSem (m : EnvModel V env) (hcov : LfpCover m [])
    {cv : ConstantVal} {value : Expr}
    (g : HeaderGuards env cv) (gv : ValueGuards env cv value) (rows : ValueRows m.M cv value)
    (hnr : cv.name ∉ ConLeche.reduceOpNames) :
    StepS V env m.M (env.consC (.axiomInfo cv)) := by
  have hfresh := g.fresh
  have hwf₂ := envWF_axiom m.wf g.toHeaderG
  let L := valueLeaf m.M cv.levelParams value
  have hag := agreeOn_MWith (M := m.M) L hfresh
  obtain ⟨m', hM', hL⟩ := harvestCons m (c₀ := .axiomInfo cv) L hfresh hwf₂ g.unreserved
    (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
    (constTyS_of_rows m hfresh g.resolve fun vals _ => ⟨(rows _).1, (rows _).2.2⟩)
    (Defn.of_not_defn fun _ _ _ h => nomatch h)
    (reduceOpsS_cons_fresh m.laws.reduce_ops hfresh hag (Or.inr hnr))
    (ownedLawsS_fresh m (c₀ := .axiomInfo cv) hfresh hwf₂ g.notOp
      fun _ _ _ _ _ h => nomatch h)
    (consTransport.lfp m hfresh hwf₂ hag)
  have hag' : AgreeOn env m.M m'.M := by rw [hM']; exact hag
  refine ⟨m', hag', hcov.consValue hfresh hL (fun _ _ h => nomatch h)
    (fun _ _ _ _ h => nomatch h), newProofs_consC hfresh (fun _ h => nomatch h) fun _ hs => ?_⟩
  have hs' : SemPropType m.M cv.levelParams cv.type := (semPropTypeS_congr hag' g.resolve _).mpr hs
  rw [hM']; show MWith m.M cv.name _ cv.name = _; rw [MWith_self]
  exact valueLeafS_pt_all gv.lps
    (valueLeafS_pt (fun vals _ => (rows (Level.assign cv.levelParams vals)).2.2) hs')

/-- **An axiom's cons from the grading of its type**, from its leaf's membership (con-leche's
`axiomCons` with the run record replaced by what it is used for). -/
theorem axiomConsSem (m : EnvModel V env) (hcov : LfpCover m []) {cv : ConstantVal}
    {A : List Nat → V} (g : HeaderGuards env cv)
    (rows : ∀ φ : Name → Nat, WellDenotedTy m.M φ σ₀ ρ₀ cv.type)
    (hmemA : LeafMem m.M cv A) (hnr : cv.name ∉ ConLeche.reduceOpNames) :
    StepS V env m.M (env.consC (.axiomInfo cv)) := by
  have hfresh := g.fresh
  have hwf₂ := envWF_axiom m.wf g.toHeaderG
  have hag := agreeOn_MWith (M := m.M) (axiomLeaf m.M cv.levelParams cv.type A) hfresh
  have hrows : ∀ vals : List Nat, vals.length = cv.levelParams.length →
      WellDenotedTy m.M (Level.assign cv.levelParams vals) σ₀ ρ₀ cv.type ∧
        axiomLeaf m.M cv.levelParams cv.type A vals ∈ˢ
          eval m.M (Level.assign cv.levelParams vals) σ₀ ρ₀ cv.type := by
    intro vals hl
    refine ⟨rows _, ?_⟩
    unfold axiomLeaf
    split
    · next hp => exact eq_pt_of_mem_univZero (hp vals hl) (hmemA vals hl) ▸ hmemA vals hl
    · exact hmemA vals hl
  obtain ⟨m', hM', hL⟩ := harvestCons m (c₀ := .axiomInfo cv) _ hfresh hwf₂ g.unreserved
    (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
    (constTyS_of_rows m hfresh g.resolve hrows)
    (Defn.of_not_defn fun _ _ _ h => nomatch h)
    (reduceOpsS_cons_fresh m.laws.reduce_ops hfresh hag (Or.inr hnr))
    (ownedLawsS_fresh m (c₀ := .axiomInfo cv) hfresh hwf₂ g.notOp
      fun _ _ _ _ _ h => nomatch h)
    (consTransport.lfp m hfresh hwf₂ hag)
  have hag' : AgreeOn env m.M m'.M := by rw [hM']; exact hag
  refine ⟨m', hag', hcov.consValue hfresh hL (fun _ _ h => nomatch h)
    (fun _ _ _ _ h => nomatch h), newProofs_consC hfresh (fun _ h => nomatch h) fun _ hs => ?_⟩
  have hs' : SemPropType m.M cv.levelParams cv.type := (semPropTypeS_congr hag' g.resolve _).mpr hs
  rw [hM']; show MWith m.M cv.name _ cv.name = _
  rw [MWith_self, axiomLeaf, ite_eq_left hs']

/-- **The stored-data tests under which an axiom is installed** (`DeclAxiomRun`'s installing
branches, verbatim): the standard axioms and the compiler-trust family, each against its pin. -/
def AxOk (env : Env) (cv : ConstantVal) : Prop :=
  ConLeche.stdAxiomOk env cv = true ∨
    (cv.name = ConLeche.trustCompilerName ∧ ConLeche.trustCompilerOk env cv = true) ∨
    ((cv.name = ConLeche.ofReduceNatName ∨ cv.name = ConLeche.ofReduceBoolName) ∧
      ConLeche.ofReduceAxOk env cv = true)

/-- The installed axioms' names. -/
theorem AxOk.name {cv : ConstantVal} (h : AxOk env cv) :
    cv.name ∈ [ConLeche.propextName, ConLeche.choiceName, ConLeche.trustCompilerName,
      ConLeche.ofReduceNatName, ConLeche.ofReduceBoolName] := by
  rcases h with h | ⟨h, -⟩ | ⟨h | h, -⟩
  · unfold ConLeche.stdAxiomOk at h
    by_cases h1 : cv.name = ConLeche.propextName
    · rw [h1]; decide
    · by_cases h2 : cv.name = ConLeche.choiceName
      · rw [h2]; decide
      · rw [ite_eq_right h1, ite_eq_right h2] at h; exact nomatch h
  all_goals rw [h]; decide

/-- An installed axiom pushes its constant. -/
theorem AxOk.pushes {cv : ConstantVal} (h : AxOk env cv) (env' : Env) :
    env'.pushDelta (declConstants (.axiomDecl cv)) (declTables (.axiomDecl cv)) =
      env'.consC (.axiomInfo cv) := by
  have h := h.name
  have : declConstants (.axiomDecl cv) = [.axiomInfo cv] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    show (if cv.name = ConLeche.quotSoundName then _
      else if cv.name = ConLeche.sorryAxName then [] else [ConstantInfo.axiomInfo cv]) = _
    rcases h with h | h | h | h | h <;>
      rw [ite_eq_right (by rw [h]; decide), ite_eq_right (by rw [h]; decide)]
  rw [this]; rfl

/-- **The `axiom` step from the grading of its type.** -/
theorem axiomStepSem (m : EnvModel V env) (hcov : LfpCover m []) {cv : ConstantVal}
    (g : HeaderGuards env cv) (rows : ∀ φ : Name → Nat, WellDenotedTy m.M φ σ₀ ρ₀ cv.type)
    (hok : AxOk env cv) : StepS V env m.M (env.consC (.axiomInfo cv)) := by
  have hnr : cv.name ∉ ConLeche.reduceOpNames := by
    have h := hok.name
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h <;> (rw [h]; decide)
  rcases hok with h | ⟨-, h⟩ | ⟨hor, h⟩
  · exact axiomConsSem m hcov g rows (stdAxiom_leafMem m h) hnr
  · exact axiomConsSem m hcov g rows (trustCompiler_leafMem m h) hnr
  · exact axiomConsSem m hcov g rows (ofReduce_leafMem m h hor) hnr

/-- **A block is read, and its recursors read** (con-leche's `RecReads`: each rule's equation can be read off the recursor's type) at the environment after it.  Nothing at any other record. -/
def BlkReads (d : Declaration) (env₂ : Env) : Prop :=
  ∀ block nP, d = .indDecl block nP → BlockRead nP block ∧ ∀ ci ∈ declConstants d, RecReads env₂.find? ci

/-- con-leche's own check has the rule. -/
theorem BlkReads.ofCheck {pins : List NatOpPinSet} {env env₂ : Env} {d : Declaration}
    (h : checkDecl .verified (pureOps .verified) pins env d = .ok env₂) : BlkReads d env₂ := by
  rintro block nP rfl
  have hb := ConLeche.Cached.checkDecl_blockRead h
  refine ⟨hb, fun ci hci cv mI rP isK rules hcr => ?_⟩
  obtain ⟨p, hp, -⟩ := hb
  simp only [declConstants, hp] at hci
  exact blockReadsOk_reads (ConLeche.Cached.checkDecl_blockReadsOk h hp) ci (ConLeche.Cached.blockConstants_rec hci hcr) cv mI rP isK rules hcr

/-- **What con-leche's step needs to know of a record**: the declaration's run facts, and what it
pushes.  `checkDecl` gives them (`DeclFacts.ofCheck`); a record kind checked by stored-data tests
alone gives them directly (`DeclFacts.quot`). -/
structure DeclFacts (env : Env) (d : Declaration) (env₂ : Env) : Prop where
  run : ConLeche.Semantics.DeclRun (ConLeche.Semantics.DeclIndRunDispatchK env) env d env₂
  fresh : ∀ c ∈ declConstants d, env.find? c.name = none
  nodup : ((declConstants d).map (·.name)).Nodup
  tables : ∀ t ∈ declTables d, ∃ c ∈ declConstants d, c.name = t.structName
  push : env₂ = env.pushDelta (declConstants d) (declTables d)
  rd : BlkReads d env₂

/-- The records con-leche's checker accepts. -/
theorem DeclFacts.ofCheck {pins : List NatOpPinSet} {env₂ : Env} {d : Declaration}
    (h : checkDecl .verified (pureOps .verified) pins env d = .ok env₂) : DeclFacts env d env₂ where
  run := ConLeche.Semantics.checkDeclRun_ofEnvFactsK h
  fresh := (ConLeche.Cached.checkDecl_fresh h).2
  nodup := (ConLeche.Cached.checkDecl_fresh h).1
  tables := fun _ ht =>
    let ⟨cv, caps, hc, hn⟩ := ConLeche.Cached.declTables_former ht
    ⟨.indInfo cv caps, hc, hn⟩
  push := ConLeche.Cached.checkDecl_pushes h
  rd := .ofCheck h

/-- **A quotient record**: stored-data tests only. -/
theorem DeclFacts.quot {k : ConLeche.QuotKind} {cv : ConstantVal} {env₂ : Env}
    (h : ConLeche.Semantics.DeclQuotRun env k cv env₂) : DeclFacts env (.quotDecl k cv) env₂ where
  run := ⟨rfl, h, fun h => nomatch h⟩
  fresh := fun c hc => by
    rw [List.mem_singleton.mp hc]; exact Option.isNone_iff_eq_none.mp h.2.2.2.1
  nodup := List.pairwise_singleton _ _
  tables := fun _ ht => nomatch ht
  push := h.2.2.2.2
  rd := fun _ _ h => nomatch h

/-- **`Quot.sound`'s record**: the quotient package's own axiom, compared with its pin. -/
theorem DeclFacts.quotSound {cv : ConstantVal} {env₂ : Env} (hn : cv.name = ConLeche.quotSoundName)
    (h : ConLeche.Semantics.DeclQuotRun env .sound cv env₂) :
    DeclFacts env (.axiomDecl cv) env₂ := by
  have hd : declConstants (.axiomDecl cv) = [ConLeche.quotAt .sound cv] := ite_eq_left hn
  refine ⟨⟨by simp [ConLeche.basisNamesOk, hn], .inl ⟨hn, h⟩, fun hs => ?_⟩, ?_, ?_,
    fun _ ht => (nomatch ht), ?_, fun _ _ h => nomatch h⟩
  · have hs : (cv.name == ConLeche.stringName) = true := hs
    rw [hn] at hs; exact absurd hs (by decide)
  · rw [hd]; intro c hc
    rw [List.mem_singleton.mp hc]; exact Option.isNone_iff_eq_none.mp h.2.2.2.1
  · rw [hd]; exact (by simp)
  · rw [hd]; exact h.2.2.2.2

/-! ## The contract of the new core, and the fold step -/

/-- **What the new core says about one record it accepts** — the whole interface between the
machine's soundness proof and con-leche's fold.  `isThm` selects the proposition row. -/
structure Accepts (V : Type w) [SetTheory V] (env : Env) (cv : ConstantVal) (value : Expr)
    (isThm : Bool) : Prop where
  header : HeaderGuards env cv
  val : ValueGuards env cv value
  /-- the semantic rows, at every model of the prefix valued as the base off the stored names
  (the hypothesis con-leche's own claims are proved under, `Model/Capstone.lean`) -/
  rows : ∀ m : EnvModel V env, OffBase env m.M → ValueRows m.M cv value
  prop : isThm = true → ∀ m : EnvModel V env, OffBase env m.M → PropRows m.M cv

/-- Names stay distinct at a fresh cons. -/
theorem names_nodup_consC {c : ConstantInfo} (hfresh : env.find? c.name = none)
    (hnd : (env.consts.map (·.name)).Nodup) : ((env.consC c).consts.map (·.name)).Nodup := by
  show ((c :: env.consts).map (·.name)).Nodup
  rw [List.map_cons, List.nodup_cons]
  exact ⟨ConLeche.Cached.not_mem_names_of_find_none hfresh, hnd⟩

/-- Normalising first (as `declStepS` does), then one of the two steps: the model at the
extension agrees with the input model on the prefix. -/
theorem stepSem_thm (m : EnvModel V env) (hcov : LfpCover m [])
    {cv : ConstantVal} {value : Expr} (h : Accepts V env cv value true) :
    StepS V env m.M (env.consC (thmC cv)) := by
  have hcov₀ : LfpCover m.normalize [] := hcov.ofLfpBlocks m.normalize_lfpBlocks
  obtain ⟨m', h1, h2, h3⟩ := thmStepSem m.normalize hcov₀ h.header
    (h.rows _ m.normalize_offBase) (h.prop rfl _ m.normalize_offBase)
  exact ⟨m', fun n hn => (m.normalize_agree n hn).trans (h1 n hn), h2, h3⟩

theorem stepSem_defn (m : EnvModel V env) (hcov : LfpCover m [])
    {cv : ConstantVal} {value : Expr} (hint : ReducibilityHint)
    (h : Accepts V env cv value false) :
    StepS V env m.M (env.consC (defnC cv value hint)) := by
  have hcov₀ : LfpCover m.normalize [] := hcov.ofLfpBlocks m.normalize_lfpBlocks
  obtain ⟨m', h1, h2, h3⟩ := defnStepSem m.normalize hcov₀ hint h.header h.val
    (h.rows _ m.normalize_offBase)
  exact ⟨m', fun n hn => (m.normalize_agree n hn).trans (h1 n hn), h2, h3⟩

/-- **The top-level theorem for a theorem record**: acceptance by the new core carries
con-leche's fold invariant across the record. -/
theorem foldInv_thm (hinv : FoldInv V env) {cv : ConstantVal} {value : Expr}
    (h : Accepts V env cv value true) : FoldInv V (env.consC (thmC cv)) := by
  obtain ⟨⟨m, hcov⟩, hN, hnd⟩ := hinv
  obtain ⟨m', -, hcov', -⟩ := stepSem_thm m hcov h
  exact ⟨⟨m', hcov'⟩, (PlainStep.cons (c := thmC cv) h.header.unreserved).nat hN,
    names_nodup_consC h.header.fresh hnd⟩

/-- **The top-level theorem for a definition record.** -/
theorem foldInv_defn (hinv : FoldInv V env) {cv : ConstantVal} {value : Expr}
    (hint : ReducibilityHint) (h : Accepts V env cv value false) :
    FoldInv V (env.consC (defnC cv value hint)) := by
  obtain ⟨⟨m, hcov⟩, hN, hnd⟩ := hinv
  obtain ⟨m', -, hcov', -⟩ := stepSem_defn m hcov hint h
  exact ⟨⟨m', hcov'⟩, (PlainStep.cons (c := defnC cv value hint) h.header.unreserved).nat hN,
    names_nodup_consC h.header.fresh hnd⟩

/-! ## The hybrid fold

A record is checked EITHER by con-leche's verified checker (every kind; in particular inductive
blocks, quotient records, axioms, opaques and the certificate-carrying definitions) OR, if it is
a theorem or a plain definition, by the new core. -/

variable {pins : List NatOpPinSet}

/-- One step of the hybrid checker, as a relation. -/
inductive HStep (V : Type w) [SetTheory V] (pins : List NatOpPinSet) : Env → Declaration → Env → Prop
  | old {env env₂ : Env} {d : Declaration} :
      checkDecl .verified (pureOps .verified) pins env d = .ok env₂ → HStep V pins env d env₂
  | thm {env : Env} {cv : ConstantVal} {value : Expr} :
      Accepts V env cv value true → HStep V pins env (.thmDecl cv value) (env.consC (thmC cv))
  | defn {env : Env} {cv : ConstantVal} {value : Expr} {hint : ReducibilityHint} :
      Accepts V env cv value false →
      HStep V pins env (.defnDecl cv value hint) (env.consC (defnC cv value hint))

/-- A run of the hybrid checker over a stream. -/
inductive HRun (V : Type w) [SetTheory V] (pins : List NatOpPinSet) : Env → List Declaration → Env → Prop
  | nil {env : Env} : HRun V pins env [] env
  | cons {env env₁ env₂ : Env} {d : Declaration} {ds : List Declaration} :
      HStep V pins env d env₁ → HRun V pins env₁ ds env₂ → HRun V pins env (d :: ds) env₂

theorem HStep.inv (hind : IndTier V) {env env₂ : Env} {d : Declaration}
    (h : HStep V pins env d env₂) (hinv : FoldInv V env) : FoldInv V env₂ := by
  cases h with
  | old h => exact declStepS_check hind hinv h
  | thm h => exact foldInv_thm hinv h
  | defn h => exact foldInv_defn hinv _ h

/-- Every hybrid step pushes exactly the record's constants: the accepted environment is the
one the stream denotes. -/
theorem HStep.pushes {env env₂ : Env} {d : Declaration} (h : HStep V pins env d env₂) :
    env₂ = env.pushDelta (declConstants d) (declTables d) := by
  cases h with
  | old h => exact ConLeche.Cached.checkDecl_pushes h
  | thm h => rfl
  | defn h => rfl

theorem HRun.inv (hind : IndTier V) {env env₂ : Env} {ds : List Declaration}
    (h : HRun V pins env ds env₂) (hinv : FoldInv V env) : FoldInv V env₂ := by
  induction h with
  | nil => exact hinv
  | cons hs _ ih => exact ih (hs.inv hind hinv)

theorem HRun.streamEnv {env env₂ : Env} {ds : List Declaration}
    (h : HRun V pins env ds env₂) : env₂ = streamEnv ds env := by
  induction h with
  | nil => rfl
  | cons hs _ ih => rw [ih, hs.pushes]; rfl

/-- **The hybrid checker's capstone**: the conclusion of `main_model`'s model half, for a stream
accepted by the hybrid of con-leche's checker and a new core satisfying `Accepts`. -/
theorem hybrid_model {ds : List Declaration} {env' : Env}
    (h : HRun V pins Env.empty ds env') :
    Nonempty (EnvModel V (streamEnv ds)) ∧
      ∀ c ∈ (streamEnv ds).consts, c.toConstantVal.type = .const falseName [] → False := by
  have hinv : FoldInv V env' := h.inv indTier FoldInv.empty
  rw [h.streamEnv] at hinv
  exact ⟨hinv.nonempty, hinv.no_False⟩


/-! # Part 2 — the machine's semantic interpretation

The machine is kept abstract: a type of values with a GHOST readback `rb : Val → Expr` into
con-leche's terms (a closure reads back as its body instantiated at its environment's readbacks
and its universe instance; a variable `(level, type)` as `.fvar level (rb type)`; a neutral as
`mkAppN head spine`).  The machine never computes `rb`.  A value's denotation is
`eval M φ σ ρ₀ (rb v)`; `den_closure` below is the "direct" reading of a closure. -/

section Machine
open ConLeche.Model.Rules

/-- **A closure's denotation**: body `e` (loose bound variables = environment slots), universe
instance `us` for the level parameters `ps`, environment readbacks `vs` (closed terms).  Its
readback's value is the body read at the shifted level valuation and the environment's values. -/
theorem den_closure {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}
    (e : Expr) (ps : List Name) (us : List Level) (vs : List Expr)
    (hvs : ∀ v ∈ vs, v.looseBVarsBounded 0 = true) :
    eval M φ σ ρ₀ ((e.instantiateLevelParams ps us).instantiateList vs 0) =
      eval M (Level.substFn φ ps us) σ (instEList 0 (vs.map (eval M φ σ ρ₀)) ρ₀) e := by
  rw [eval_instantiateList vs hvs, eval_instLevels]

/-! ## Rows: what a cache entry means

Every row is a statement about one model `M`, at EVERY level valuation `φ`, EVERY depth `d`
and (inside con-leche's motives) EVERY free-variable valuation `σ` that places the row's own
leaves.  That is what makes a row independent of the binder context and of the universe
assignment. -/

/-- directed, conditional on the point: eval / whnf / ι / projection / literal steps -/
def RedRow (M : Name → List Nat → V) (e e' : Expr) : Prop := ∀ φ d, RedSem M φ d e e'
/-- directed, unconditional: δ, ζ, literal↔constructor -/
def RedRowU (M : Name → List Nat → V) (e e' : Expr) : Prop := ∀ φ d, RedSemU M φ d e e'
/-- a positive conversion verdict (conditional on the point; NOT transitive) -/
def ConvRow (M : Name → List Nat → V) (a b : Expr) : Prop := ∀ φ d, DefEqSem M φ d a b
/-- an upgraded conversion verdict (unconditional; the only thing a union-find may hold) -/
def EqRow (M : Name → List Nat → V) (a b : Expr) : Prop := ∀ φ d, DefEqSemU M φ d a b
/-- an inference result -/
def InferRow (M : Name → List Nat → V) (e t : Expr) : Prop := ∀ φ d, InferSemFull M φ d e t

/-! ## (a) Rows survive environment growth

The model CHANGES at every declaration, but only off the stored names (`StepS` gives
`AgreeOn env M M'`).  A row whose terms — leaves' annotations included — resolve in `env` reads
alike in both models. -/

/-- A term's support lies in `env`.  (The second conjunct follows from the first by induction
on the term, `constsResolve` descends into annotations; kept explicit here.) -/
def Supp (env : Env) (e : Expr) : Prop :=
  e.constsResolve env = true ∧ ∀ l ∈ e.fvarLeaves, l.2.constsResolve env = true

theorem fvarsOk_congr {env : Env} {M M' : Name → List Nat → V} (hM : AgreeOn env M M')
    {φ : Name → Nat} {σ : Nat → V} {x : Expr} (hres : Supp env x) :
    FvarsOk M φ σ x ↔ FvarsOk M' φ σ x := by
  have h : ∀ l ∈ x.fvarLeaves, eval M φ σ ρ₀ l.2 = eval M' φ σ ρ₀ l.2 ∧
      (WellDenoted M φ σ ρ₀ l.2 ↔ WellDenoted M' φ σ ρ₀ l.2) := fun l hl =>
    ⟨eval_congr_M hM ρ₀ (hres.2 l hl), WD_congr_M hM ρ₀ (hres.2 l hl)⟩
  constructor
  · intro hx l hl
    obtain ⟨he, hw⟩ := h l hl
    obtain ⟨hm, hwd, hty⟩ := hx l hl
    exact ⟨he ▸ hm, hw.mp hwd, he ▸ hty⟩
  · intro hx l hl
    obtain ⟨he, hw⟩ := h l hl
    obtain ⟨hm, hwd, hty⟩ := hx l hl
    exact ⟨he ▸ hm, hw.mpr hwd, he ▸ hty⟩

/-- **A conversion row survives growth.** -/
theorem ConvRow.agree {env : Env} {M M' : Name → List Nat → V} (hM : AgreeOn env M M')
    {a b : Expr} (ha : Supp env a) (hb : Supp env b) (h : ConvRow M a b) : ConvRow M' a b := by
  intro φ d hfa hfb σ hσa hσb hwa hwb hna hnb
  rw [← eval_congr_M hM ρ₀ ha.1] at hna ⊢
  rw [← eval_congr_M hM ρ₀ hb.1] at hnb ⊢
  exact h φ d hfa hfb σ ((fvarsOk_congr hM ha).mpr hσa) ((fvarsOk_congr hM hb).mpr hσb)
    ((WD_congr_M hM ρ₀ ha.1).mpr hwa) ((WD_congr_M hM ρ₀ hb.1).mpr hwb) hna hnb

/-- **An equality row survives growth.** -/
theorem EqRow.agree {env : Env} {M M' : Name → List Nat → V} (hM : AgreeOn env M M')
    {a b : Expr} (ha : Supp env a) (hb : Supp env b) (h : EqRow M a b) : EqRow M' a b := by
  intro φ d hfa hfb σ hσa hσb hwa hwb
  rw [← eval_congr_M hM ρ₀ ha.1, ← eval_congr_M hM ρ₀ hb.1]
  exact h φ d hfa hfb σ ((fvarsOk_congr hM ha).mpr hσa) ((fvarsOk_congr hM hb).mpr hσb)
    ((WD_congr_M hM ρ₀ ha.1).mpr hwa) ((WD_congr_M hM ρ₀ hb.1).mpr hwb)

/-- **A reduction row survives growth** (the reduct's support is part of the row's footprint). -/
theorem RedRow.agree {env : Env} {M M' : Name → List Nat → V} (hM : AgreeOn env M M')
    {e e' : Expr} (he : Supp env e) (he' : Supp env e') (h : RedRow M e e') : RedRow M' e e' := by
  intro φ d hf
  obtain ⟨hf', hsub, hr⟩ := h φ d hf
  refine ⟨hf', hsub, fun σ hσ hw hne => ?_⟩
  rw [← eval_congr_M hM ρ₀ he.1] at hne ⊢
  obtain ⟨hw', heq⟩ := hr σ ((fvarsOk_congr hM he).mpr hσ) ((WD_congr_M hM ρ₀ he.1).mpr hw) hne
  exact ⟨(WD_congr_M hM ρ₀ he'.1).mp hw', by rw [heq, eval_congr_M hM ρ₀ he'.1]⟩

/-- **An inference row survives growth.** -/
theorem InferRow.agree {env : Env} {M M' : Name → List Nat → V} (hM : AgreeOn env M M')
    {e t : Expr} (he : Supp env e) (ht : Supp env t) (h : InferRow M e t) : InferRow M' e t := by
  intro φ d hf
  obtain ⟨hf', hsub, hr⟩ := h φ d hf
  refine ⟨hf', hsub, fun σ hσ => ?_⟩
  obtain ⟨hw, ⟨hwt, hty⟩, hm⟩ := hr σ ((fvarsOk_congr hM he).mpr hσ)
  refine ⟨(WD_congr_M hM ρ₀ he.1).mp hw, ⟨(WD_congr_M hM ρ₀ ht.1).mp hwt, ?_⟩, ?_⟩
  · rw [← eval_congr_M hM ρ₀ ht.1]; exact hty
  · rw [← eval_congr_M hM ρ₀ he.1, ← eval_congr_M hM ρ₀ ht.1]; exact hm

/-! ## The upgrades: from a conditional verdict to an equation

`ConvRow` says nothing where a side is the point.  Three situations make it an equation; they
are the ONLY places a union may be recorded. -/

/-- **NP**: two graded types. -/
theorem eq_of_conv_types {M : Name → List Nat → V} {φ : Name → Nat} {d : Nat} {a b : Expr}
    (h : DefEqSem M φ d a b) (hfa : Frame d a) (hfb : Frame d b) {σ : Nat → V}
    (hσa : FvarsOk M φ σ a) (hσb : FvarsOk M φ σ b)
    (hta : WellDenotedTy M φ σ ρ₀ a) (htb : WellDenotedTy M φ σ ρ₀ b) :
    eval M φ σ ρ₀ a = eval M φ σ ρ₀ b :=
  h hfa hfb σ hσa hσb hta.1 htb.1 hta.2.ne_pt htb.2.ne_pt

/-- **ST**: two graded members of one type. -/
theorem eq_of_conv_sameTy {M : Name → List Nat → V} {φ : Name → Nat} {d : Nat} {a b : Expr}
    (h : DefEqSem M φ d a b) (hfa : Frame d a) (hfb : Frame d b) {σ : Nat → V}
    (hσa : FvarsOk M φ σ a) (hσb : FvarsOk M φ σ b)
    (hwa : WellDenoted M φ σ ρ₀ a) (hwb : WellDenoted M φ σ ρ₀ b)
    {T : V} (hT : IsTy T) (hma : eval M φ σ ρ₀ a ∈ˢ T) (hmb : eval M φ σ ρ₀ b ∈ˢ T) :
    eval M φ σ ρ₀ a = eval M φ σ ρ₀ b :=
  hT.eq_of_ne_pt hma hmb (h hfa hfb σ hσa hσb hwa hwb)

/-- **The arguments of one non-point head lie in one type** — why the argument pairs of a
spine that is not the point (e.g. a type) are ST. -/
theorem args_sameTy {f a b : V} (hf : f ≠ pt) (ha : AppliesTo f a) (hb : AppliesTo f b) :
    ∃ T : V, IsTy T ∧ a ∈ˢ T ∧ b ∈ˢ T := by
  obtain ⟨F₁, A₁, hg₁, hT₁, hm₁⟩ := ha.resolve_left hf
  obtain ⟨F₂, A₂, hg₂, -, hm₂⟩ := hb.resolve_left hf
  have hA : A₁ = A₂ := graph_dom_unique (hg₁.symm.trans hg₂)
  exact ⟨A₁, hT₁, hm₁, hA ▸ hm₂⟩

/-- **Type-directed λ-congruence and η in one lemma**: two members of one function space with
typed fibres are equal as soon as their applications agree away from the point.  No body type
is inferred, no neutrality guard is needed. -/
theorem ext_at_pi {A f g : V} {B : V → V} (hf : f ∈ˢ piV A B) (hg : g ∈ˢ piV A B)
    (hB : ∀ x, x ∈ˢ A → IsTy (B x))
    (h : ∀ x, x ∈ˢ A → app f x ≠ pt → app g x ≠ pt → app f x = app g x) : f = g :=
  piV_ext hf hg hB fun x hx =>
    (hB x hx).eq_of_ne_pt (app_mem_piV hf hx) (app_mem_piV hg hx) (h x hx)

/-- **Type-directed proof irrelevance**: two members of one truth value. -/
theorem eq_at_prop {T a b : V} (hT : T ∈ˢ (univZero : V)) (ha : a ∈ˢ T) (hb : b ∈ˢ T) : a = b := by
  rw [eq_pt_of_mem_univZero hT ha, eq_pt_of_mem_univZero hT hb]

/-! ## The union-find

`EqRow` is not transitive on its own: its claim at `σ` needs BOTH sides placed and graded at
`σ`, and a middle term may have a leaf the two ends do not (a variable of an empty type makes
both edges vacuous).  It is transitive over any set of terms that are all placed and graded at
the valuation in question — the class's SCOPE. -/

/-- placed and graded at one valuation -/
def OKAt (M : Name → List Nat → V) (φ : Name → Nat) (d : Nat) (σ : Nat → V) (e : Expr) : Prop :=
  Frame d e ∧ FvarsOk M φ σ e ∧ WellDenoted M φ σ ρ₀ e

/-- connected by edges, in either direction -/
inductive Conn (E : Expr → Expr → Prop) : Expr → Expr → Prop
  | refl (a : Expr) : Conn E a a
  | step {a b c : Expr} : E a b ∨ E b a → Conn E b c → Conn E a c

/-- **Union-find soundness.**  `E` is the set of recorded unions, each an `EqRow`; at a
valuation where every endpoint of every recorded union is placed and graded (the scope test),
connected terms have one value. -/
theorem uf_sound {M : Name → List Nat → V} {φ : Name → Nat} {d : Nat} {σ : Nat → V}
    {E : Expr → Expr → Prop} (hE : ∀ a b, E a b → EqRow M a b)
    (hscope : ∀ a b, E a b → OKAt M φ d σ a ∧ OKAt M φ d σ b)
    {a c : Expr} (h : Conn E a c) : eval M φ σ ρ₀ a = eval M φ σ ρ₀ c := by
  induction h with
  | refl a => rfl
  | step hab _ ih =>
    refine Eq.trans ?_ ih
    rcases hab with hab | hab
    · obtain ⟨⟨f1, s1, w1⟩, ⟨f2, s2, w2⟩⟩ := hscope _ _ hab
      exact hE _ _ hab φ d f1 f2 σ s1 s2 w1 w2
    · obtain ⟨⟨f1, s1, w1⟩, ⟨f2, s2, w2⟩⟩ := hscope _ _ hab
      exact (hE _ _ hab φ d f1 f2 σ s1 s2 w1 w2).symm

/-! ## The machine and its per-operation soundness statements -/

/-- **The abstract machine**: values, the ghost readback, and the operations as relations
("the run returned this").  Caches, hash-consing and the union-find are invisible here: a cache
hit returns a row proved earlier (and transported by `*.agree`), which is why each operation's
soundness is stated on the result alone. -/
structure Machine where
  Val : Type
  rb : Val → Expr
  /-- the side conditions under which an operation's claim holds of a value: well formed and
  resolving in the environment (for the concrete machine `Val.WF`, not `dummy`, `Val.Res`) -/
  Ok : Env → Val → Prop
  /-- evaluate node `e` (level parameters `ps` at `us`) in the value environment `vs` -/
  Eval : Env → Expr → List Name → List Level → List Val → Val → Prop
  /-- weak head normal form / forcing (β, ι, projection, literals, and δ where it unfolds) -/
  Whnf : Env → Val → Val → Prop
  /-- one δ step at the head -/
  Unfold : Env → Val → Val → Prop
  /-- conversion, verdict `true` -/
  Conv : Env → Val → Val → Prop
  /-- conversion of two values the machine has established to be types, verdict `true`
  (may consult and extend the union-find) -/
  ConvTy : Env → Val → Val → Prop
  /-- inference of node `e` in the value environment `vs` -/
  Infer : Env → Expr → List Name → List Level → List Val → Val → Prop
  /-- the value is (reduces to) a sort -/
  EnsureSort : Env → Val → Level → Prop
  /-- top-level entries on a closed, level-polymorphic declaration term (the instances of
  `Eval`/`Infer` at the empty environment and the identity universe instance) -/
  EvalTop : Env → Expr → Val → Prop
  InferTop : Env → Expr → Val → Prop

/-- The readback of a closure. -/
def Machine.rbClosure (K : Machine) (e : Expr) (ps : List Name) (us : List Level)
    (vs : List K.Val) : Expr :=
  (e.instantiateLevelParams ps us).instantiateList (vs.map K.rb) 0

/-- **The per-operation soundness statements**, at one environment and one model.  These are
the proof obligations of the semantic layer; each is stated as a row, so each is
context-independent and survives growth.  Each takes the side conditions `Ok` of its inputs
and returns those of its outputs; the top-level entries take the front door's guards. -/
structure MachineSound (K : Machine) (env : Env) (M : Name → List Nat → V) : Prop where
  eval : ∀ {e ps us vs v}, (∀ x ∈ vs, K.Ok env x) → K.Eval env e ps us vs v →
    RedRow M (K.rbClosure e ps us vs) (K.rb v) ∧ K.Ok env v
  whnf : ∀ {v v'}, K.Ok env v → K.Whnf env v v' → RedRow M (K.rb v) (K.rb v') ∧ K.Ok env v'
  unfold : ∀ {v v'}, K.Ok env v → K.Unfold env v v' →
    RedRowU M (K.rb v) (K.rb v') ∧ K.Ok env v'
  conv : ∀ {a b}, K.Ok env a → K.Ok env b → K.Conv env a b → ConvRow M (K.rb a) (K.rb b)
  convTy : ∀ {a b}, K.Ok env a → K.Ok env b → K.ConvTy env a b → ConvRow M (K.rb a) (K.rb b)
  infer : ∀ {e ps us vs t}, (∀ x ∈ vs, K.Ok env x) → K.Infer env e ps us vs t →
    InferRow M (K.rbClosure e ps us vs) (K.rb t) ∧ K.Ok env t
  ensureSort : ∀ {t u}, K.Ok env t → K.EnsureSort env t u → RedRow M (K.rb t) (.sort u)
  evalTop : ∀ {e v}, e.looseBVarsBounded 0 = true → e.hasFvar = false →
    e.constsResolve env = true → K.EvalTop env e v → RedRow M e (K.rb v) ∧ K.Ok env v
  inferTop : ∀ {e t}, e.looseBVarsBounded 0 = true → e.hasFvar = false →
    e.constsResolve env = true → K.InferTop env e t → InferRow M e (K.rb t) ∧ K.Ok env t

/-- **What the new front door runs on a theorem or definition record.** -/
def Machine.AcceptsRec (K : Machine) (env : Env) (cv : ConstantVal) (value : Expr)
    (isThm : Bool) : Prop :=
  HeaderGuards env cv ∧ ValueGuards env cv value ∧
  ∃ (tT vT T : K.Val) (u : Level),
    K.InferTop env cv.type tT ∧ K.EnsureSort env tT u ∧
    (isThm = true → Level.isEquiv u .zero = true) ∧
    K.InferTop env value vT ∧ K.EvalTop env cv.type T ∧ K.ConvTy env vT T

theorem frame0 {e : Expr} (hf : e.hasFvar = false) (hb : e.looseBVarsBounded 0 = true) :
    Frame 0 e ∧ e.fvarLeaves = [] :=
  ⟨frame0_of_closed hf hb, Expr.fvarLeaves_eq_nil_of_not_hasFvar hf⟩

theorem leaves_nil_of_sub {e' e : Expr} (h : LeavesSub e' e) (he : e.fvarLeaves = []) :
    e'.fvarLeaves = [] := by
  cases hh : e'.fvarLeaves with
  | nil => rfl
  | cons l ls =>
    have := h l (by rw [hh]; exact List.mem_cons_self ..)
    rw [he] at this; exact nomatch this

/-- **The rows of an accepted record**, from the per-operation statements: the composition
the whole design rests on. -/
theorem rows_of_accepts {K : Machine} {M : Name → List Nat → V}
    (hs : MachineSound K env M) {cv : ConstantVal} {value : Expr} {isThm : Bool}
    (h : K.AcceptsRec env cv value isThm) :
    ValueRows M cv value ∧ (isThm = true → PropRows M cv) := by
  obtain ⟨g, gv, tT, vT, T, u, hiT, hsT, hprop, hiV, heT, hconv⟩ := h
  obtain ⟨hfT, hnT⟩ := frame0 g.nofvar g.closed
  obtain ⟨hfV, hnV⟩ := frame0 gv.nofvar gv.closed
  -- the declared type lies in its sort's universe, at every `φ`
  have hsort : ∀ φ : Name → Nat, WellDenoted M φ σ₀ ρ₀ cv.type ∧
      eval M φ σ₀ ρ₀ cv.type ∈ˢ (univ (u.eval φ) : V) := by
    intro φ
    obtain ⟨hrowT, hokT⟩ := hs.inferTop g.closed g.nofvar g.resolve hiT
    obtain ⟨hftT, hsub, hrow⟩ := hrowT φ 0 hfT
    obtain ⟨hwd, hgs, hm⟩ := hrow σ₀ (fvarsOk_of_nil hnT)
    obtain ⟨-, -, hred⟩ := hs.ensureSort hokT hsT φ 0 hftT
    have heq := (hred σ₀ (fvarsOk_of_nil (leaves_nil_of_sub hsub hnT)) hgs.1 hgs.2.ne_pt).2
    rw [heq, eval_sort] at hm
    exact ⟨hwd, hm⟩
  refine ⟨fun φ => ?_, fun ht φ => ?_⟩
  · obtain ⟨hwdT, hmT⟩ := hsort φ
    have hTy : IsTy (eval M φ σ₀ ρ₀ cv.type) := IsTy_of_mem_univ hmT
    -- the value's inferred type
    obtain ⟨hrowV', hokV⟩ := hs.inferTop gv.closed gv.nofvar gv.resolve hiV
    obtain ⟨hfvT, hsubV, hrowV⟩ := hrowV' φ 0 hfV
    obtain ⟨hwdV, hgV, hmV⟩ := hrowV σ₀ (fvarsOk_of_nil hnV)
    -- the declared type's value
    obtain ⟨hredT', hokTv⟩ := hs.evalTop g.closed g.nofvar g.resolve heT
    obtain ⟨hfTv, hsubT, hredT⟩ := hredT' φ 0 hfT
    obtain ⟨hwTv, heqT⟩ := hredT σ₀ (fvarsOk_of_nil hnT) hwdT hTy.ne_pt
    -- the conversion, between two types
    have heq := hs.convTy hokV hokTv hconv φ 0 hfvT hfTv σ₀
      (fvarsOk_of_nil (leaves_nil_of_sub hsubV hnV)) (fvarsOk_of_nil (leaves_nil_of_sub hsubT hnT))
      hgV.1 hwTv hgV.2.ne_pt (heqT ▸ hTy.ne_pt)
    exact ⟨⟨hwdT, hTy⟩, hwdV, by rw [heqT, ← heq]; exact hmV⟩
  · have hm := (hsort φ).2
    rw [ConLeche.Level.isEquiv_sound (hprop ht), show Level.eval _ Level.zero = 0 from rfl,
      univ_zero] at hm
    exact hm

/-- **The top-level theorem of the semantic layer**: a machine whose operations are sound at
every model of the prefix (valued as the base off the stored names) accepts only records that
satisfy the fold's contract `Accepts`. -/
theorem accepts_of_machine {K : Machine}
    (hs : ∀ m : EnvModel V env, OffBase env m.M → MachineSound K env m.M)
    {cv : ConstantVal} {value : Expr} {isThm : Bool}
    (h : K.AcceptsRec env cv value isThm) : Accepts V env cv value isThm where
  header := h.1
  val := h.2.1
  rows m hoff := (rows_of_accepts (hs m hoff) h).1
  prop ht m hoff := (rows_of_accepts (hs m hoff) h).2 ht

end Machine


/-! # Part 3 — the stateful core: caches retained across declarations

`Accepts` (Part 1) quantifies over every model of the prefix, which a core with retained caches
cannot offer: a retained row was proved at ONE model, the one the fold held when the row was
made.  The fold therefore carries the cache invariant at its own model, and moves it along the
agreements the steps produce (`StepS`: the new model agrees with the old on the prefix). -/

section Stateful

/-- **A core with retained state.**  `Inv env M st`: every row of `st` holds at the model `M`
and has its support in `env`. -/
structure Core (V : Type w) [SetTheory V] where
  St : Type
  init : St
  Inv : Env → (Name → List Nat → V) → St → Prop
  /-- rows read the model only at stored names (`ConvRow.agree`, `RedRow.agree`, …) -/
  stable : ∀ {env : Env} {M M' : Name → List Nat → V} {st : St},
    AgreeOn env M M' → Inv env M st → Inv env M' st
  /-- supports stay resolved when fresh constants (and tables) are pushed -/
  mono : ∀ {env : Env} {L : List ConstantInfo} {Q : List ProjTable} {M : Name → List Nat → V}
    {st : St}, (∀ c ∈ L, env.find? c.name = none) →
      (∀ t ∈ Q, ∃ c ∈ L, c.name = t.structName) → Inv env M st → Inv (env.pushDelta L Q) M st
  init_inv : ∀ M, Inv Env.empty M init
  /-- the front door on one theorem (`true`) or definition (`false`) record: "the run on this
  record from this state succeeded with that state".  A relation, not a function: the concrete
  machine is indexed by fuel (`∃ fuel, runFuel fuel … = some st'`), and the fold needs nothing
  but the result. -/
  Run : Env → St → ConstantVal → Expr → Bool → St → Prop
  /-- **the core's whole obligation** -/
  sound : ∀ {env : Env} (m : EnvModel V env) {st st' : St} {cv : ConstantVal} {value : Expr}
    {isThm : Bool}, OffBase env m.M → Inv env m.M st → Run env st cv value isThm st' →
      HeaderGuards env cv ∧ ValueGuards env cv value ∧ ValueRows m.M cv value ∧
        (isThm = true → PropRows m.M cv) ∧ Inv env m.M st'
  /-- the judgement that a closed term of the environment is a type (of an axiom) -/
  RunTy : Env → St → Expr → St → Prop
  soundTy : ∀ {env : Env} (m : EnvModel V env) {st st' : St} {ty : Expr},
    OffBase env m.M → Inv env m.M st → RunTy env st ty st' →
      (∀ φ : Name → Nat, WellDenotedTy m.M φ σ₀ ρ₀ ty) ∧ Inv env m.M st'

/-- **A sequence of engine computations that establishes `P`**: at every model of the environment
(valued as the base off the stored names) it keeps the invariant, and `P` holds. -/
def Core.QryP (C : Core V) (env : Env) (st st' : C.St) (P : EnvModel V env → Prop) : Prop :=
  ∀ m : EnvModel V env, OffBase env m.M → C.Inv env m.M st → P m ∧ C.Inv env m.M st'

/-- **A record that facts of the model justify**: from `P` the declaration has its step; what it
pushes is known. -/
structure SemStep (V : Type w) [SetTheory V] (env : Env) (d : Declaration) (env₂ : Env)
    (P : EnvModel V env → Prop) : Prop where
  step : ∀ m : EnvModel V env, OffBase env m.M → LfpCover m [] → NatFacts env → P m →
    StepS V env m.M env₂
  nat : NatFacts env → NatFacts env₂
  fresh : ∀ c ∈ declConstants d, env.find? c.name = none
  nodup : ((declConstants d).map (·.name)).Nodup
  tables : ∀ t ∈ declTables d, ∃ c ∈ declConstants d, c.name = t.structName
  push : env₂ = env.pushDelta (declConstants d) (declTables d)
  rd : BlkReads d env₂

variable (C : Core V)

/-- The fold invariant with the cache. -/
structure FoldInvC (env : Env) (st : C.St) : Prop where
  model : ∃ m : EnvModel V env, LfpCover m [] ∧ C.Inv env m.M st
  nat : NatFacts env
  names : (env.consts.map (·.name)).Nodup

theorem FoldInvC.toFoldInv {env : Env} {st : C.St} (h : FoldInvC C env st) : FoldInv V env :=
  ⟨h.model.elim fun m hm => ⟨m, hm.1⟩, h.nat, h.names⟩

/-- One step of the hybrid checker with state. -/
inductive CStep (pins : List NatOpPinSet) : Env → C.St → Declaration → Env → C.St → Prop
  | old {env env₂ : Env} {st : C.St} {d : Declaration} :
      checkDecl .verified (pureOps .verified) pins env d = .ok env₂ → CStep pins env st d env₂ st
  | thm {env : Env} {st st' : C.St} {cv : ConstantVal} {value : Expr} :
      C.Run env st cv value true st' →
      CStep pins env st (.thmDecl cv value) (env.consC (thmC cv)) st'
  | defn {env : Env} {st st' : C.St} {cv : ConstantVal} {value : Expr} {hint : ReducibilityHint} :
      C.Run env st cv value false st' →
      CStep pins env st (.defnDecl cv value hint) (env.consC (defnC cv value hint)) st'
  /-- a record whose facts are known without con-leche's checker -/
  | facts {env env₂ : Env} {st : C.St} {d : Declaration} :
      DeclFacts env d env₂ → CStep pins env st d env₂ st
  /-- an opaque constant, off the pinned reduce operations -/
  | opq {env : Env} {st st' : C.St} {cv : ConstantVal} {value : Expr} :
      C.Run env st cv value false st' → cv.name ∉ ConLeche.reduceOpNames →
      CStep pins env st (.opaqueDecl cv value) (env.consC (.axiomInfo cv)) st'
  /-- an installed axiom -/
  | axm {env : Env} {st st' : C.St} {cv : ConstantVal} :
      C.RunTy env st cv.type st' → HeaderGuards env cv → AxOk env cv →
      CStep pins env st (.axiomDecl cv) (env.consC (.axiomInfo cv)) st'
  /-- the tolerated axiom, which installs nothing -/
  | skip {env : Env} {st st' : C.St} {cv : ConstantVal} :
      C.RunTy env st cv.type st' → cv.name = ConLeche.sorryAxName →
      CStep pins env st (.axiomDecl cv) env st'
  /-- a record of any kind, justified by what engine computations establish -/
  | sem {env env₂ : Env} {st st' : C.St} {d : Declaration} {P : EnvModel V env → Prop} :
      C.QryP env st st' P → SemStep V env d env₂ P → CStep pins env st d env₂ st'

inductive CRun (pins : List NatOpPinSet) : Env → C.St → List Declaration → Env → C.St → Prop
  | nil {env : Env} {st : C.St} : CRun pins env st [] env st
  | cons {env env₁ env₂ : Env} {st st₁ st₂ : C.St} {d : Declaration} {ds : List Declaration} :
      CStep C pins env st d env₁ st₁ → CRun pins env₁ st₁ ds env₂ st₂ →
      CRun pins env st (d :: ds) env₂ st₂

theorem CStep.inv (hind : IndTier V) {env env₂ : Env} {st st₂ : C.St} {d : Declaration}
    (h : CStep C pins env st d env₂ st₂) (hinv : FoldInvC C env st) : FoldInvC C env₂ st₂ := by
  obtain ⟨⟨m, hcov, hI⟩, hN, hnd⟩ := hinv
  cases h with
  | old hd =>
    obtain ⟨⟨m', hag, hcov', -⟩, hN'⟩ := declStepS hind m hcov hN
      (ConLeche.Semantics.checkDeclRun_ofEnvFactsK hd) (ConLeche.Cached.checkDecl_fresh hd).2
      (checkDecl_new hd) (ConLeche.Cached.checkDecl_pushes hd)
    refine ⟨⟨m', hcov', ?_⟩, hN', names_nodup_step hd hnd⟩
    have hp := ConLeche.Cached.checkDecl_pushes hd
    subst hp
    exact C.mono (ConLeche.Cached.checkDecl_fresh hd).2
      (fun t ht =>
        let ⟨cv, caps, hc, hn⟩ := ConLeche.Cached.declTables_former ht
        ⟨.indInfo cv caps, hc, hn⟩)
      (C.stable hag hI)
  | thm hr =>
    rename_i cv value
    have hcov₀ : LfpCover m.normalize [] := hcov.ofLfpBlocks m.normalize_lfpBlocks
    obtain ⟨g, -, rows, prop, hI'⟩ := C.sound m.normalize m.normalize_offBase
      (C.stable m.normalize_agree hI) hr
    obtain ⟨m', hag, hcov', -⟩ := thmStepSem m.normalize hcov₀ g rows (prop rfl)
    refine ⟨⟨m', hcov', ?_⟩, (PlainStep.cons (c := thmC cv) g.unreserved).nat hN,
      names_nodup_consC g.fresh hnd⟩
    exact C.mono (L := [thmC cv]) (Q := [])
      (fun c hc => by rw [List.mem_singleton.mp hc]; exact g.fresh) (fun _ ht => nomatch ht)
      (C.stable hag hI')
  | defn hr =>
    rename_i cv value hint
    have hcov₀ : LfpCover m.normalize [] := hcov.ofLfpBlocks m.normalize_lfpBlocks
    obtain ⟨g, gv, rows, -, hI'⟩ := C.sound m.normalize m.normalize_offBase
      (C.stable m.normalize_agree hI) hr
    obtain ⟨m', hag, hcov', -⟩ := defnStepSem m.normalize hcov₀ hint g gv rows
    refine ⟨⟨m', hcov', ?_⟩, (PlainStep.cons (c := defnC cv value hint) g.unreserved).nat hN,
      names_nodup_consC g.fresh hnd⟩
    exact C.mono (L := [defnC cv value hint]) (Q := [])
      (fun c hc => by rw [List.mem_singleton.mp hc]; exact g.fresh) (fun _ ht => nomatch ht)
      (C.stable hag hI')

  | facts hd =>
    have hnew : ∀ n ci, env₂.find? n = some ci → env.find? n = none → ci ∈ declConstants d := by
      intro n ci hf hn
      rw [hd.push] at hf
      have hm := ConLeche.Env.find?_mem hf
      simp only [ConLeche.Env.pushDelta, List.mem_append, List.mem_reverse] at hm
      rcases hm with hm | hm
      · exact hm
      · have : (env.find? ci.name).isSome = true := by
          unfold Env.find?; rw [List.find?_isSome]; exact ⟨ci, hm, by simp⟩
        rw [ConLeche.Env.find?_name hf, hn] at this; exact nomatch this
    obtain ⟨⟨m', hag, hcov', -⟩, hN'⟩ := declStepS hind m hcov hN hd.run hd.fresh hnew hd.push
    have hp := hd.push
    subst hp
    refine ⟨⟨m', hcov', C.mono hd.fresh hd.tables (C.stable hag hI)⟩, hN', ?_⟩
    show (((declConstants d).reverse ++ env.consts).map (·.name)).Nodup
    rw [List.map_append, List.nodup_append, List.map_reverse]
    refine ⟨(List.reverse_perm _).nodup_iff.mpr hd.nodup, hnd, fun a ha b hb hab => ?_⟩
    subst hab
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
    exact ConLeche.Cached.not_mem_names_of_find_none (hd.fresh c hc) hb
  | opq hr hnr =>
    rename_i cv value
    have hcov₀ : LfpCover m.normalize [] := hcov.ofLfpBlocks m.normalize_lfpBlocks
    obtain ⟨g, gv, rows, -, hI'⟩ := C.sound m.normalize m.normalize_offBase
      (C.stable m.normalize_agree hI) hr
    obtain ⟨m', hag, hcov', -⟩ := opaqueStepSem m.normalize hcov₀ g gv rows hnr
    refine ⟨⟨m', hcov', ?_⟩, (PlainStep.cons (c := .axiomInfo cv) g.unreserved).nat hN,
      names_nodup_consC g.fresh hnd⟩
    exact C.mono (L := [.axiomInfo cv]) (Q := [])
      (fun c hc => by rw [List.mem_singleton.mp hc]; exact g.fresh) (fun _ ht => nomatch ht)
      (C.stable hag hI')
  | axm hr g hok =>
    rename_i cv
    have hcov₀ : LfpCover m.normalize [] := hcov.ofLfpBlocks m.normalize_lfpBlocks
    obtain ⟨rows, hI'⟩ := C.soundTy m.normalize m.normalize_offBase
      (C.stable m.normalize_agree hI) hr
    obtain ⟨m', hag, hcov', -⟩ := axiomStepSem m.normalize hcov₀ g rows hok
    refine ⟨⟨m', hcov', ?_⟩, (PlainStep.cons (c := .axiomInfo cv) g.unreserved).nat hN,
      names_nodup_consC g.fresh hnd⟩
    exact C.mono (L := [.axiomInfo cv]) (Q := [])
      (fun c hc => by rw [List.mem_singleton.mp hc]; exact g.fresh) (fun _ ht => nomatch ht)
      (C.stable hag hI')
  | skip hr _ =>
    exact ⟨⟨m, hcov, C.stable (fun n hn => (m.normalize_agree n hn).symm)
      (C.soundTy m.normalize m.normalize_offBase (C.stable m.normalize_agree hI) hr).2⟩, hN, hnd⟩
  | sem hq hs =>
    have hcov₀ : LfpCover m.normalize [] := hcov.ofLfpBlocks m.normalize_lfpBlocks
    obtain ⟨hP, hI'⟩ := hq m.normalize m.normalize_offBase (C.stable m.normalize_agree hI)
    obtain ⟨m', hag, hcov', -⟩ := hs.step m.normalize m.normalize_offBase hcov₀ hN hP
    have hp := hs.push
    subst hp
    refine ⟨⟨m', hcov', C.mono hs.fresh hs.tables (C.stable hag hI')⟩, hs.nat hN, ?_⟩
    show (((declConstants d).reverse ++ env.consts).map (·.name)).Nodup
    rw [List.map_append, List.nodup_append, List.map_reverse]
    refine ⟨(List.reverse_perm _).nodup_iff.mpr hs.nodup, hnd, fun a ha b hb hab => ?_⟩
    subst hab
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
    exact ConLeche.Cached.not_mem_names_of_find_none (hs.fresh c hc) hb

theorem CStep.pushes {env env₂ : Env} {st st₂ : C.St} {d : Declaration}
    (h : CStep C pins env st d env₂ st₂) :
    env₂ = env.pushDelta (declConstants d) (declTables d) := by
  cases h with
  | old h => exact ConLeche.Cached.checkDecl_pushes h
  | thm h => rfl
  | defn h => rfl
  | facts h => exact h.push
  | sem _ h => exact h.push
  | opq h _ => rfl
  | axm _ _ hok => exact (hok.pushes env).symm
  | skip hr h =>
    rename_i cv
    show env = env.pushDelta (if cv.name = ConLeche.quotSoundName then _
      else if cv.name = ConLeche.sorryAxName then [] else _) []
    rw [ite_eq_right (by rw [h]; decide), ite_eq_left h]; rfl

theorem CRun.inv (hind : IndTier V) {env env₂ : Env} {st st₂ : C.St} {ds : List Declaration}
    (h : CRun C pins env st ds env₂ st₂) (hinv : FoldInvC C env st) : FoldInvC C env₂ st₂ := by
  induction h with
  | nil => exact hinv
  | cons hs _ ih => exact ih (hs.inv C hind hinv)

theorem CRun.streamEnv {env env₂ : Env} {st st₂ : C.St} {ds : List Declaration}
    (h : CRun C pins env st ds env₂ st₂) : env₂ = streamEnv ds env := by
  induction h with
  | nil => rfl
  | cons hs _ ih => rw [ih, hs.pushes]; rfl

/-- **The target theorem** (the model half of `main_model`'s conclusion), for a stream accepted
by the hybrid of con-leche's checker and a stateful new core. -/
theorem core_model {ds : List Declaration} {env' : Env} {st' : C.St}
    (h : CRun C pins Env.empty C.init ds env' st') :
    Nonempty (EnvModel V (streamEnv ds)) ∧
      ∀ c ∈ (streamEnv ds).consts, c.toConstantVal.type = .const falseName [] → False := by
  have h0 : FoldInvC C Env.empty C.init :=
    ⟨⟨EnvModel.base, lfpCover_empty EnvModel.base_lfpBlocks, C.init_inv _⟩,
      (FoldInv.empty (V := V)).nat, List.nodup_nil⟩
  have hinv : FoldInv V env' := (h.inv C indTier h0).toFoldInv
  rw [h.streamEnv] at hinv
  exact ⟨hinv.nonempty, hinv.no_False⟩

end Stateful

end NM

#print axioms NM.hybrid_model
#print axioms NM.core_model
#print axioms NM.accepts_of_machine
#print axioms NM.uf_sound
