# MODEL-ROUTE: proving a different core against con-leche's model

Read-only study; nothing built. Paths are relative to `~/cp437/deps/con-leche/ConLeche/` unless they start with `ConPanqueque/`.

## Headline

con-leche already has the two-step shape you want: **run ⇒ derivation in a relational rules tier ⇒ model**. A new core does not need new model proofs if it can produce derivations in `Rules/Rel.lean`. The catch is that those rules include typed certificates leap does not run, and the declaration/inductive proofs (about 70k lines) are stated on the concrete `pureOps .verified` functions, using function-level facts beyond soundness.

## 1. Top theorems

- `ConPanqueque/Start/Model.lean:21` `main_model (V : Type w) [ConLeche.SetTheory V] (ra : RuntimeAssumptions) (hbits …) … (hret : … = some (.returned …))` concludes: input was read, `parseBytes … = .ok rc`, `Nonempty (ConLeche.Model.EnvModel V (streamEnv rc.decls.toList))`, and `∀ c ∈ (streamEnv …).consts, c.type = .const falseName [] → False`. Its proof is `main_verdict2` plus `checkDeclsPure_inv (indTier) hacc` and `no_proof_of_False_pure V hacc`.
- `V` is a parameter with a `[SetTheory V]` instance argument, so the result holds for every such `V`.
- con-leche's own statements (`MainTheorem.lean:47`, `Model/PureChecker.lean:32`): `∃ model, IsModel V model (· ∈ constantsOf ds)`. Each constant is a member of its type's value, each definition equals its value's value, each recursor rule holds (`IsModel.lean`). So every accepted theorem's statement is inhabited.
- The pure capstone is fixed to one core: `Model/Fold.lean:961` `checkDeclsPure_inv (hind : IndTier V) (h : checkDeclsPure .verified (pureOps .verified) pins ds = .ok env') : FoldInv V env'`.

## 2. Architecture of the core proof

There is no syntactic typing judgment (OVERVIEW §4), but there is an intermediate layer.

- **Relations** (`Rules/Rel.lean:104-807`): mutual inductives `Red env d e e'`, `DefEq env d a b`, `Infer env g d e t` (grade `full`/`io`), plus `DefEqLams`, `DefEqExpand`, `RecEtaTele`, `UnitLike`, `CertsF`, `DefEqList`. They range over the checker's own `Expr`; scoping is not a premise.
- **Bridge**, run ⇒ derivation (`Verify/Rules/Bridge.lean:32` `bridgeAt`, 2249 lines): one fixpoint induction over the knot.
- **Soundness**, derivation ⇒ motive (`Model/Rules/Sound.lean:44,83` `red_sound`, `defeq_sound`, `infer_sound (m : EnvModel V env) (hin : RulesInputs m φ)`, 6107 lines): "Every case is one per-rule lemma".
- **Recomposition** (`Model/Rules/Recompose.lean:31` `checkSoundAtP5`) gives the claims of `Model/Claims.lean:34-64`.

The motives (`Model/Rules/Motive.lean:44-99`):

- `RedSem`: `Frame d e → Frame d e' ∧ LeavesSub e' e ∧ ∀ σ, FvarsOk M φ σ e → WellDenoted M φ σ ρ₀ e → eval M φ σ ρ₀ e ≠ pt → WellDenoted … e' ∧ eval … e = eval … e'`.
- `DefEqSem`: both sides `Frame`, `FvarsOk`, `WellDenoted`, both `≠ pt` ⇒ equal values.
- `InferSemFull`: `Frame d e →` … `WellDenoted e ∧ WellDenotedTy t ∧ eval e ∈ˢ eval t`. Here well-denotedness is a conclusion.
- `InferSemIO`: takes `WellDenoted e` as a premise and concludes the hereditary `IORelN` (`Model/Rules/IORel.lean:55`), not membership.

Side conditions:

- `Frame` (`Semantics/EvalWD.lean:658`) is `WScoped d e ∧ looseBVarsBounded 0 ∧ LeavesBounded e`.
- `FvarsOk` (`:654`) asks each fvar leaf's value to lie in its annotation's value.
- Environment: `EnvModel V env` (`Model/Env/EnvModel.lean:76`) plus `RulesInputs` (`Model/Rules/Inputs.lean:78`, literal-operation rows).
- No fuel appears in the claims. They hold for every `φ` and `σ`.

**Everything is conditional on the proof point `pt`.** The model forgets the domains of proofs, so β on a proof redex claims nothing. The typed certificates in the rules exist for this reason.

## 3. Per-rule lemmas

They are stated about terms, not control flow, and are citable in any order.

- β, ζ, δ, congruences: `Model/Rules/RedSound.lean` (`Red.beta_sound :87`, `zeta_sound :162`, `delta_sound :192`, `appFn_sound :50`, `projArg_sound :65`, `trans_sound :38`).
- Nat literals and operations, ByteArray, String, projection of a constructor: `RedSoundLit.lean` (`natOp_sound :58`, `proj_sound :234`, `strProj_sound :312`, `strOfList_soundU :336`).
- ι, K, structure-η rescue: `IotaSound.lean` (`iota_sound :923`, `rescueK_sound :276`, `rescueEta_sound :305`).
- Proof irrelevance, λ-η, structure η, congruences: `DefEqSound.lean` (`proofIrrel_sound :247`, `eta_sound :330`, `structEta_sound :430`, `app_sound :145`).
- Unit-like: `UnitSound.lean`. Recursor η: `RecEtaSound.lean`. Syntactic "is a proof": `ProofFastSound.lean`.
- `Quot.lift` and `Quot.ind` are stored as `recInfo` (`Kernel/Basis/Quot.lean:69,99`) and fire through `Red.iota`. I found no separate quotient rule.

Constraints a new algorithm must respect:

- `Red` has `refl`, `trans`, `appFn`, `projArg` only. There is no reduction in argument position or under binders.
- `DefEq` has no `trans`: "There is no `trans` rule, deliberately, and none can be added" (`Rel.lean:327`).
- λ-congruence and η need `Infer .full` of the opened bodies plus a `DefEq` of their types (`:421-429`, `:603-610`).
- ι at a possibly-Prop family needs `CertsF` and parameter/index `DefEqList` (`:248-266`).

## 4. Substitution, levels, fvars, environment growth, partiality

- **Substitution**: `Semantics/Eval.lean:331` `eval_instantiate1`; `EvalKit.lean:395` `eval_instantiateList`; `WD_instantiate1`, `WD_instantiateList` (`EvalWD.lean:429`, `EvalKit.lean:408`).
- **Binders**: `eval_open` (`Eval.lean:370`), `eval_abstract1`, `WD_open`.
- **Levels**: `eval_instLevels` (`Eval.lean:386`): `eval M φ σ ρ (e.instantiateLevelParams ks us) = eval M (Level.substFn φ ks us) σ ρ e`.
- **Free variables**: `.fvar level ty` carries its type. There is no context list; `σ : Nat → V` is indexed by de Bruijn level.
- **Environment growth**:
  - Semantic: `eval_congr_M` (`Eval.lean:272`, models agreeing on stored constants read resolved terms alike), and `EnvModel.consS` with transports (`Model/Install.lean`).
  - Derivations: `Rules/Mono.lean:347,377` `Red.mono`, `DefEq.mono` (upward only).
  - Functions: `Verify/EnvExt.lean:545` `knot_ext`, where the run at an extension equals the run at the prefix and results resolve there.
- **Partiality**: `partial_fixpoint`. Claims are "success ⇒ …", so partial correctness only, by `knot_induct_sat`.
- I found no depth-shift lemma for the relations. Depth invariance exists only for the functions (`Verify/Deep.lean:3111`).

## 5. Declaration level

The code is abstract: `Kernel/CheckerBase.lean:28` `structure CheckerOps (m)` has fields `inferType`, `isDefEq`, `ensureSort`, `whnf`, and `checkDecl` and the inductive code take `ops`.

The proofs are not abstract. 103 files under `Model`, `Semantics`, `Verify/Inductives`, `Verify/Extend` name `pureOps`/`inferTypeCore`/`isDefEqCore` (about 920 occurrences). Run records hold literal runs (`Semantics/Decl.lean:32` `EqsRun`).

Most consumers use only the claims or the bridges. Semantic specs alone would break these:

- **Syntactic identities**: `whnf_forallE_eq` (`Verify/InferLemmas.lean:370`), `whnf_sort_eq`.
- **A completeness-like fact**: `isDefEqCore_self : isDefEqCore .verified false envK d a a = .ok true` (`Model/Inductives/GenRecStage.lean:196`).
- **Inversions returning sub-runs**: `inferTypeCore_app_inv'`, `inferTypeCore_mkAppN_fn_inv`, `inferTypeCore_openPis_body`, `infer_openPis_dom` (`Verify/Inductives/ClassGenReadFacts.lean:157,272`, `Model/Inductives/GenFrame.lean:208`). These could be restated as `Infer`-derivation inversions, since `Infer` is syntax-directed.
- **Same output across environments and depths**: `knot_ext` (10 uses, e.g. `GenOutLive.lean:235,279`), `inferTypeCore_depth_inv` (5 uses).
- **Closure of results**: `whnf_occDeep` (`Verify/Inductives/NfMemberFree.lean:411`, whnf introduces no block-member names), `whnf_WScoped`, `whnf_looseBVars`, `inferTypeCore_fvarLeaves`.

## 6. Closures

`Expr.eval model φ σ ρ e` (`IsModel.lean:139`) takes both a de Bruijn valuation `ρ : BVarIdx → V` and a level-indexed fvar valuation `σ`; `WellDenoted` takes `ρ` too. So a closure `(body, env)` has a ready denotation, `eval M φ σ (values of env) body`, and `eval_instantiateList` equates it with the substituted closed term.

All claims and per-rule lemmas, however, are stated at `ρ₀` on closed terms with binders opened by `.fvar d ty`. Reuse therefore goes through a quote function ("value ↦ closed `Expr` by unfolding environments"), with the invariant being a `Red`/`DefEq`/`Infer` derivation on quotes.

Memoised thunks must quote to their *original* term, with the cached whnf as a side fact `Red orig cached`, because `Red` has no argument congruence and its claim is void at `pt`. NbE neutral variables need the binder type as a term, for the `.fvar` annotation.

## 7. Estimate

**Reusable as-is**: `SetTheory`, `SetModel`, `Semantics/Eval*`, `Model/Env`, `Rules/*` (1.7k), `Model/Rules/*` (6.1k), the claims, and the whole declaration/inductive tier if the functions stay.

**Full NbE core, direct to the rules tier** — new work:

- The evaluator spec and quote invariant, then "NbE run ⇒ derivation". This replaces `Verify/Rules` plus the relevant parts of `InferLemmas`, `BetaSpine`, `Knot*` (roughly 8-10k lines in con-leche today).
- Depth-shift lemmas for the relations, for context-independent caches.
- Cache invariants: sound verdicts under `mono` and environment growth.

My guess is 10-20k lines of Lean before the Pancake refinement. I did not study con-panqueque's refinement proofs (`ConPanqueque/T`, 275k lines) and cannot size that part.

**Middle route**: keep `checkDecl` and the inductive code, supply `newOps : CheckerOps`. The top theorem is unchanged (`main_model`, through a `checkDeclsPure_inv` generalised over `ops`). To prove:

- (a) The three derivation bridges for `newOps`, with `ensureSort` ⇒ `Red … (.sort u)`.
- (b) The §5 list for `newOps`, or restated consumers.
- (c) Generalising about 100 con-leche files from `pureOps` to an `ops` with a spec record. This is mechanical but it is an upstream fork.

**Risks**

1. The rules demand the verified-mode certificates: typed λ-congruence and η, `CertsF` on ι, io-inference for proof irrelevance. leap's signature-based proof skipping and untyped binder comparison have no rule. The measured 7x is for an algorithm without these, so the gain after adding them is unknown.
2. No `trans`: union-find or "stamp every visited pair" caches are not derivable as they stand.
3. `knot_ext` and depth invariance require the new functions' outputs to be independent of cache state.
4. `isDefEqCore_self` and the whnf identities are needed exactly as stated.
