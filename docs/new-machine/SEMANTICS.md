# SEMANTICS: proving the new environment-machine core directly against con-leche's set model

Checked skeleton (no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound` only):
`<scratch>/nm/sem/Sem.lean` (692 lines).
Typecheck: `cd ~/cp437 && lake env lean <that path>` (about 5 s, nothing rebuilt).

Paths below are relative to `~/cp437/deps/con-leche/ConLeche/` unless they name `Sem.lean`.

## 0. Results in one page

1. **The top-level obligation is small and already isolated in con-leche.** A theorem or plain definition record needs, at every level valuation `φ`: the declared type is a graded type, the value is graded, and the value's denotation is a member of the type's; for a theorem also that the type lies in `univZero`. Plus eight model-free guards. From exactly that, `Sem.lean` proves the fold step (`thmStepSem`, `defnStepSem`) and the target conclusion (`hybrid_model`, `core_model`) using con-leche's public `harvestCons`, `constTyS_of_rows`, `ownedLawsS_fresh`, `consTransport`. No con-leche file needs to change.
2. **Cheapest sound architecture: a hybrid fold.** The new core handles `thmDecl` and those `defnDecl` whose name carries no certificate (`natOpName = false`). Every other record runs con-leche's `checkDecl … (pureOps .verified)` unchanged. Both paths preserve one invariant; `core_model` is the model half of `main_model`'s conclusion.
3. **The semantic invariant is a ghost readback** `rb : Val → Expr`, with denotation `eval M φ σ ρ₀ (rb v)`. Then every per-rule lemma in `Model/Rules/*.lean` applies verbatim, because those lemmas are stated on the motives (`RedSem`, `DefEqSem`, `InferSemFull`), not on `Rel` derivations. No derivation and no refinement of con-leche's functions is needed.
4. **Caches.** Directed rows (eval, whnf, unfold, infer) and pair verdicts are context-independent, hold at all `φ`, and survive environment growth (proved: `RedRow.agree`, `ConvRow.agree`, `EqRow.agree`, `InferRow.agree`). A core with retained caches cannot offer "for every model of the prefix"; the fold must carry the cache invariant at its own model (`Core`, `FoldInvC`, proved).
5. **Union-find: the conversion claim is not an equivalence.** Three independent reasons (§3.4). A union-find is sound only over upgraded, unconditional equations (`EqRow`) and only at valuations that place every member of the class (`uf_sound`, proved). This forces a scope stamp on classes and restricts which verdicts may be unioned.
6. **λ-congruence and η cannot be untyped**, but they do not need body-type inference either: comparing at a known Π type suffices (`ext_at_pi`, proved from existing `piV_ext`, `app_mem_piV`). Signature-based skipping of proof arguments is justified by the model. In-place normalisation of arguments is not.

## 1. The semantic invariant

### 1.1 Denotation of values

Keep the machine abstract and give every value a ghost readback into con-leche's `Expr`:

| value | readback `rb v` | denotation |
|---|---|---|
| closure / thunk `(node e, env vs, universe instance us for params ps)` | `(e.instantiateLevelParams ps us).instantiateList (vs.map rb) 0` | `eval M (Level.substFn φ ps us) σ (instEList 0 (vs.map den) ρ₀) e` |
| variable `(level l, type value T)` | `.fvar l (rb T)` | `σ l` |
| neutral `head` + spine | `Expr.mkAppN (rb head) (spine.map rb)` | `appList` of the denotations (`eval_mkAppN`, `Semantics/Eval.lean:120`) |
| folded constant application `c.{us} args` (lazy δ) | `mkAppN (.const c us) (args.map rb)` | `M c (us.map (Level.eval φ))` applied |
| sort, literal, Π, λ, projection | the same constructor | the `eval` clause |

The closure row is `den_closure` in `Sem.lean`, proved by `eval_instantiateList` (`Semantics/EvalKit.lean:395`) and `eval_instLevels` (`Semantics/Eval.lean:386`). Levels are never instantiated into terms by the machine; the universe instance is part of the environment and is read as a change of `φ`.

**Variables under binders.** con-leche's `.fvar level ty` already is a context-independent variable: it carries its type and there is no context list. `FvarsOk M φ σ e` (`Semantics/EvalWD.lean:654`) asks, for every leaf `(l, ty)` of `e` including annotations, `σ l ∈ eval ty` and `WellDenotedTy ty`. Every claim is "for all `σ` placing the subject's own leaves", so a row never mentions a context. Opening a binder is `FvarsOk.open` (`EvalWD.lean:673`) with `eval_open` (`Eval.lean:370`). Scoping is `Frame d e` (`EvalWD.lean:658`); rows are quantified over all `d`.

**A value's denotation is fixed at creation.** Forcing a thunk yields a different value linked by a directed row. The forced form may be cached in a slot, but it must not replace the thunk semantically (§2, "reduction in argument position").

### 1.2 Well-denotedness: who establishes it and when

`WellDenoted` (`EvalWD.lean:142`) is hereditary: an application needs `AppliesTo f a` (`SetModel/Ops.lean:202`), a λ/Π needs a typed domain and well-denoted bodies over it.

- **Inference establishes it.** `InferSemFull` (`Model/Rules/Motive.lean:73`) concludes `WellDenoted e ∧ WellDenotedTy t ∧ eval e ∈ eval t` from `FvarsOk` alone. The machine must therefore infer a node before any claim about its evaluation is used. This matches kernel order.
- **Reduction preserves it only away from the point.** `RedSem` (`Motive.lean:44`): `WellDenoted e`, `eval e ≠ pt` give `WellDenoted e'` and equal values. At a proof redex nothing is known about the reduct (`WD_beta`, `EvalWD.lean:289`, needs the redex not the point to put the argument in the domain).
- **Types are never the point** (`IsTy.ne_pt`, `SetTheory/Derive/TypeU.lean:98`), so everything said about types is unconditional. Inferred types are types (`WellDenotedTy t`).

### 1.3 What each operation must guarantee

Stated as `MachineSound` in `Sem.lean`; each is a row.

| operation | guarantee | row |
|---|---|---|
| eval (thunk creation) | readback of result is reachable from the closure's readback; with lazy thunks it is the identity | `RedRow M (rbClosure e ps us vs) (rb v)` |
| whnf / force | `RedSem` at all `φ`, `d` | `RedRow` |
| unfold (δ) | unconditional | `RedRowU` (`Red.delta_soundU`, `RedSound.lean:168`) |
| ι, projection, Nat/String ops | conditional reduction | `RedRow` |
| conv verdict `true` | both framed, placed, graded, neither the point ⇒ equal values | `ConvRow` = `∀ φ d, DefEqSem` |
| conv between two types, or two members of one type | equal values, unconditional | upgrade lemmas, then `EqRow` |
| infer | subject graded, type a graded type holding it | `InferRow` = `∀ φ d, InferSemFull` |
| ensureSort | `RedRow (rb t) (.sort u)` | |
| quote | not needed; `rb` is ghost | |

Composition is proved: `rows_of_accepts` derives `ValueRows`/`PropRows` from `inferTop`, `ensureSort`, `evalTop`, `convTy`; `accepts_of_machine` packages it. The conversion premises "neither is the point" are discharged because both sides are types.

## 2. The point and the typing premises, rule by rule

"Forced" = a runtime check the model needs. "Not needed" = the official kernel does it, the model does not.

| rule | weakest premises in the model | lemma | forced runtime checks |
|---|---|---|---|
| β | redex graded and not the point | `Red.beta_sound` `Model/Rules/RedSound.lean:87` | none |
| ζ | none | `Red.zeta_soundU` `:155` | none |
| δ | head stored definition, level count matches | `Red.delta_soundU` `:168` | arity of levels (done at infer of the constant). Theorems and opaques never unfold |
| head congruence of reduction | conditional | `appFn_sound :50`, `projArg_sound :65`, `trans_sound :38` | none |
| reduction in argument position / under a binder | **not justified** | no lemma; `Red` has none | forbidden: an argument may be a proof whose reduct is junk |
| app congruence | both applications graded, not the point | `DefEq.app_sound` `DefEqSound.lean:145` | none |
| Π congruence | domains, bodies opened with one domain | `forallE_sound :119` | none (untyped binder comparison is fine for Π) |
| λ congruence | domains; bodies; **and** bodies in one type | `DefEqLams.inner_sound :261`, `outer_sound :298` | either full inference of both innermost bodies plus conversion of their types (con-leche), or both λs known members of one Π (`ext_at_pi`, `Sem.lean`) |
| η for λ | as above, plus io-inference of the neutral side and an io-neutrality guard | `DefEq.eta_sound :330` | same choice; `ext_at_pi` needs neither inference nor the guard |
| sort / const | `Level.isEquiv`, `isEquivList` | `sort_soundU :39`, `const_soundU :46` | level equivalence |
| variable | same level index | `fvar_soundU :43` | none; types not compared |
| projection congruence | same structure and index | `proj_sound :171` | none |
| proof irrelevance | ONE side's inferred type is a proposition | `proofIrrel_sound :247`, `propPt_of_not_forallE :203`, `propPt_forallE :214` | infer one side and its type's sort. The two types need not be compared. For a unionable result both sides must be proofs, or both in one type |
| proof irrelevance by stored data | both heads statically proofs | `prf_of_isProofFast` `ProofFastSound.lean:492`, `proofFast_sound :500` | none at run time |
| structure η | stuck side's type reduces to the structure; η capability; levels; parameters; fields against projections | `structEta_sound :430` | io-infer the stuck side, whnf, the listed comparisons |
| unit-like η | both types inferred, one unit-like, types convertible | `unitLike_sound` `UnitSound.lean:402` | as listed; type-directed version needs only the common type to be unit-like (`UnitLikeSem`, `Motive.lean`) |
| partial-constructor η, recursor η | | `etaExpand_sound` `UnitSound.lean:119`, `recEta_sound` `RecEtaSound.lean:175` | as in con-leche |
| ι, family never `Prop` at the levels (case 2) | recursor spine arity; major reduces to a constructor with a firing rule; field count | `Red.iota_sound` `IotaSound.lean:923`, `IotaCase.never_sound` `FormerSound.lean:80`, `walk_sound :110` | arities; the static "never zero" fact |
| ι, K rule | same; nothing about the constructor application | `IotaCase.k_sound :58` | arities only |
| K rescue | major is a proof (then the claim is vacuous) | `Red.rescueK_sound` `IotaSound.lean:276` | infer the major, sort of its type. The comparison of the major's type with the fabricated constructor's type is **not needed** by the model |
| ι, possibly-`Prop` family, not K (case 3) | level equivalence, parameter comparison, full-grade certificate of every constructor argument, index comparison | `iota_sound` with `CertsFSem`, `CertsF.cert_sound` `CertsSound.lean:88` | all four. This is leap's "major ≡ constructor" warning: at a proof major the reduction says nothing, so the constructor's spine must be typed independently. Affects `Acc.rec`, `Quot` at `Sort u`, `Prop` structures |
| structure-η rescue of a major | major's type reduces to the structure | `rescueEta_sound :305` | io-infer the major |
| projection of a constructor | syntactic arity over the constructor's telescope | `Red.proj_sound` `RedSoundLit.lean:234`, `teleArity_sound` `CertsSound.lean:72` | arity only |
| Nat literal ops | operation stored, arguments reduce to literals | `natSucc_sound :36`, `natOp_sound :58` (needs `RulesInputs`, i.e. `OffBase`) | none beyond the reductions |
| Nat literal vs constructor | | `DefEq.natZero_soundU :51`, `natSucc_sound :99`, `Red.natLit_soundU` `RedSound.lean:198` | none |
| String / ByteArray | | `strLit_sound :115`, `strProj_sound :312`, `strOfList_soundU :336`, `byteSize :168`, `byteGet :192`, `byteProj :352` | the stored-ness guards |
| Quot | fires through ι (`Kernel/Basis/Quot.lean:69,99`) | `iota_sound` | case 3 when the level may be zero |
| inference | standard | `InferSound.lean:46,55,69,86,114,178,211`, `InferSoundG.lean:301,444` | level arity at constants; domain is a sort; argument type converts to the domain; `let` value typed; the `Prop`-structure projection guard |

### Shortcuts the model does not justify as it stands

- **Untyped comparison of λ bodies.** Two λs that are not the point need bodies equal at every domain value, including values where one body is the point. Remedy: `ext_at_pi`. Membership in one Π is available for argument pairs of a same-head spine: where the spine is not the point its arguments fit the head's telescope (`fit_of_spine`, `CertsSound.lean:47`), and under the conditional contract that is exactly the case being claimed. So the machine can compare λ arguments at the telescope's domain, computed lazily from the head's type. No new model lemma beyond `ext_at_pi`. Fallback when no type is at hand (projection- or recursor-headed neutrals): con-leche's body-type inference.
- **Skipping proof arguments by signature** (leap's `argument_props`). Justified: both arguments are members of the binder's domain, which lies in `univZero`, so both are the point (`eq_at_prop`). Extra lemma required: the static bit means "the binder's domain is in `univZero` at every `φ` and every fitting prefix". It is one inference at install time; true in the model.
- **Unused-argument bits** need "`eval` ignores an unused bound variable": a small new lemma, true (variant of `eval_congr_ρ`, `Eval.lean:187`).
- **Replacing a thunk by its weak head normal form in place, eager β inside arguments, full normalisation.** Not justified: `f a ≠ pt` does not make `a ≠ pt`, and a proof-valued λ may be applied outside its domain semantically. No true lemma repairs this; keep thunks lazy and force only at heads, in conversion, at majors and at literal operands.
- **Unions from reductions and from arbitrary sub-verdicts.** See §3.4.

## 3. Cache rows

### 3.1 Environment growth

The model changes at every declaration. What holds is `AgreeOn env M M'` (`Eval.lean:266`): the new model agrees with the old on stored names (`StepS`, `Model/Fold.lean:377`; also across `EnvModel.normalize`, `Model/Install.lean:150`). A row whose terms resolve in `env`, annotations included (`Supp` in `Sem.lean`), reads alike in both models by `eval_congr_M` (`Eval.lean:272`) and `WD_congr_M` (`EvalWD.lean:578`). Proved for all four row kinds.

Consequence for the proof architecture: a retained row is valid at the fold's own model chain, not at "every model of the prefix". There is no restriction lemma taking a model of a later environment to a model of an earlier one. Hence `Core.sound` takes `Inv env m.M st` and returns `Inv env m.M st'`, and `CStep.inv` moves `Inv` along `C.stable` and `C.mono`.

### 3.2 Binder contexts

Directed rows and pair verdicts quantify over all `σ` placing their own leaves, and reducts and inferred types add no leaf (`LeavesSub` in every motive). So they are valid in any context in which their subject can occur. This is con-leche's existing design and needs nothing new.

### 3.3 Universe assignments

Rows are quantified over all `φ`. A universe instance is a list of levels over the current declaration's parameter names; a later declaration reusing the same names reuses the row soundly. Hash-consing levels up to `Level.isEquiv` is sound by `Level.isEquiv_sound`.

### 3.4 Union-find

`DefEqSem a b` at `σ` reads: both placed, both graded, neither the point ⇒ equal. It fails to be transitive for three reasons.

1. **Leaves.** A middle term may mention a variable the ends do not. If that variable's type is empty at `σ`, both edges are vacuous and the conclusion is not.
2. **Grading.** A reduct of a proof is not known to be graded.
3. **The point.** A verdict between a proof and a non-proof is vacuous; chaining through it is not.

What is sound (`uf_sound`): take edges that are unconditional equations (`EqRow`), and use the class only at valuations where every endpoint is framed, placed and graded.

**Which verdicts upgrade to an equation** (proved lemmas in `Sem.lean`):

- two graded types (`eq_of_conv_types`);
- two graded members of one type (`eq_of_conv_sameTy`, by `IsTy.eq_of_ne_pt`, `TypeU.lean:118`);
- the argument pairs of a spine that is nowhere the point, for instance a type-valued spine (`args_sameTy`), and its heads.

Argument pairs of a spine that may be a proof, reducts of possible proofs, and sub-verdicts below a member that may be the point do not upgrade. They stay in the pair memo, which is sound without transitivity.

**Scope.** A class must record a context containing every leaf of every member, and may be consulted only under an extension of that context. With variables identified by `(level, type)` this needs a context-trie node per class and an O(1) ancestor test. Classes of closed values have the root scope and are valid everywhere, including across declarations. A pair verdict that consulted a scoped class inherits its scope.

**Congruence.** Equal denotations are a congruence for every `eval` clause, trivially. Grading of a composed value is a separate fact, from inference.

## 4. Declaration level

### 4.1 What the existing arm needs

`thmStep` and `defnStep` (`Model/Fold.lean:560,454`) take `DeclThmRun`/`DeclDefnRun` (`Semantics/DeclRun.lean`), which name `inferTypeCore` and `isDefEqCore` literally. They use those runs only through `sortRow` and `valueRow` (`Model/Harvest.lean:98,115`). Below the run records, con-leche exposes the semantic layer: `harvestCons` (`Harvest.lean:226`), `constTyS_of_rows` (`:208`), `EnvModel.consS` (`Model/BasisCons.lean:134`).

Precise hypothesis (`Sem.lean`, `ValueRows`, `PropRows`, `HeaderGuards`, `ValueGuards`):

```lean
def ValueRows (M) (cv : ConstantVal) (value : Expr) : Prop :=
  ∀ φ : Name → Nat,
    WellDenotedTy M φ σ₀ ρ₀ cv.type ∧ WellDenoted M φ σ₀ ρ₀ value ∧
    eval M φ σ₀ ρ₀ value ∈ˢ eval M φ σ₀ ρ₀ cv.type
def PropRows (M) (cv : ConstantVal) : Prop :=
  ∀ φ : Name → Nat, eval M φ σ₀ ρ₀ cv.type ∈ˢ (univZero : V)
```

at a model with `OffBase env m.M`. Note "every `φ`", not only `Level.assign` of the right length: the definition law is stated at level lists of any length (`Defn`, `BasisCons.lean:86`).

Guards the front door must check itself: name fresh; type and value closed, free of fvars, level parameters defined, constants resolve in `env`; `LitShapeAt cv`; name not reserved; `natOpName cv.name = false`. Distinct level parameter names (`Name.nodup`) is in `ConstantValRun` but unused by these arms; keep checking it, the `IsModel` statements need it (`map_assign_self`, `Eval.lean:429`).

### 4.2 Architecture

- New core: `thmDecl`, and `defnDecl` with `natOpName = false`.
- con-leche's verified checker, unchanged: inductive blocks and recursors, quotient records, axioms, opaques, and the definitions that carry certificates (`Nat.add` family, `Nat.div`/`mod` family, byte array operations, `String.ofList`, `Char.ofNat`). Their installs consume `EqsRun` and certificate runs on `pureOps` and are not worth porting.
- Proved: `HStep.inv`, `HRun.streamEnv`, `hybrid_model` (stateless contract `Accepts`); `CStep.inv`, `core_model` (stateful `Core` with retained caches). The old-path step uses `declStepS` (`Fold.lean:817`), which returns the agreement the cache needs.

## 5. Estimate, order, risks

**Size of the semantic layer** (abstract machine as Lean functions, sound against the model; excludes the Pancake refinement). My estimates, not measured:

| part | lines |
|---|---|
| fold glue (done in `Sem.lean`) plus a deterministic driver | 0.7k |
| readback algebra: closures, trimmed environments, spines, frames, supports | 2–3k |
| eval / force: β, ζ, δ, projection, literals | 2k |
| ι: three cases, K, rescues, Quot | 2–3k |
| infer, including projections and literals | 2–3k |
| conversion: congruences, lazy δ loop, type-directed λ/η, proof irrelevance, structure and unit η | 4–6k |
| signature bits and their static soundness | 1–1.5k |
| caches, growth, union-find with scopes | 2–3k |
| **total** | **16–22k** |

For scale: con-leche's `Model/Rules` is 6.1k and its run-to-derivation bridge 2.2k.

**Order.**
1. Two measurements before any proof (below).
2. Cache-free functional machine; `MachineSound` for sort/const/app/Π/λ/β/δ; instantiate `Core` with trivial state; end-to-end `core_model` on simple streams.
3. Inference complete.
4. Conversion complete, type-directed.
5. ι including case 3, literals.
6. Memo tables with `Inv`, `stable`, `mono`.
7. Union-find with scopes; signature shortcuts.

**Risks.**
1. **Old core on the remaining records.** con-leche's core is about 25× slower than the target. If inductive blocks and the other old-path records are more than about 2 % of today's instruction count, they alone exceed the budget. Not measured; measure the per-kind split on Mathlib first.
2. **Restricted union-find.** AITP reports −12 % on one corpus and none on another for an unrestricted union-find. How many unions fall in the upgradable classes is unknown; instrument a prototype.
3. **Π type in hand for λ arguments.** Lazy telescope instantiation costs something; the fallback is body-type inference, which leap measured at 48 G of 595 G.
4. **ι case 3** needs full-grade inference of constructor arguments on values. Proof is the heaviest single item; run-time cost is confined to `Prop`-valued families that are not K.
5. **Negative tests.** The model accepts some terms the official kernel rejects (K without the type comparison, proof irrelevance without comparing types). Dropping those checks keeps the theorem but may fail must-reject tests. Decide per check.
6. **Lazy thunks are mandatory.** A design that normalises arguments in place cannot be proved against this model.
7. **Partiality.** Claims are "success implies"; the machine needs fuel or `partial_fixpoint` with a fixpoint induction, as con-leche has.
8. The second conjunct of `Supp` (annotations resolve) follows from the first by an induction not yet written.
