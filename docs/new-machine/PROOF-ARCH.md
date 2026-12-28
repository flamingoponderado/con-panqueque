# PROOF-ARCH: how the new core is proved sound

Scope: the verified version of the environment machine of `PROTOTYPE-SPEC.md` Part C, for
theorem and plain-definition records, against con-leche's set model. Lean sources:
`newcore/ConPanqueque/NM/` (build, in `newcore`: `lake build ConPanqueque.NM`; not imported by `ConPanqueque.lean`).
Status of what is proved is in section 9; the oracle contract of units 3 and 4 in section 10.

## 1. Layers

```
Pancake program
   │  (later)  Spec/SR technique of ConPanqueque/T, clock = fuel
L2 flat twin: ids, arrays, hash-consing, sp pool, masks as words, far lists, width limits
   │  (later)  data refinement, same control flow; success of L2 ⇒ success of L1
L1 abstract machine: inductive values, frames as lists, memo tables as finite maps, fuel
   │  soundness by ghost readback  rb : Val → Expr   (this work)
con-leche's set model: RedRow / ConvRow / InferRow  ⇒  ValueRows, PropRows
   │  NM/Sem.lean (done): thmStepSem, defnStepSem, CStep.inv
core_model:  Nonempty (EnvModel V (streamEnv ds)) ∧ no constant of type False
```

**L1 and L2 are not merged.** Reasons:

- The soundness argument is substitution algebra on trees (`instantiateList`, `mkAppN`,
  λ-telescopes). Hash-consing, the in-place extension of `sp`, `popcount` indexing of frame
  entries, far lists, `frc`/`ft`/`vt`/`ev`/`lc`/`cval` and every width limit are facts about a
  representation, none of them semantic. Mixing them would put an id-to-tree abstraction
  function under every model lemma.
- The existing chain has the same cut (flat twin in `AM` ⟶ pure con-leche by Theorem 1).
- L1 already carries the state that matters for soundness (memo tables keyed by values), so
  L1 and L2 have the same control flow and the L2 proof is a simulation without semantic
  content.

What L1 must get exactly right, because L2 can only refine it if it does:

- **Identity.** An L2 id denotes an L1 value injectively; id equality is structural
  equality in L1. So L1 makes the same trimming choices as the prototype (the mask is defined
  bit for bit, `NM/Mask.lean`), frames are canonical (a dropped slot is `dummy`, trailing
  `dummy` slots are removed), spines are flat.
- **Order of table reads and writes** for every table whose content is not a function of its
  key (`wcc`, `w`, `red`, `unf`, `ty`, `tyt`, `pos`, `neg`, `uf`, class flags, `org`,
  `guard_ok`). These are L1 state.
- Tables that memoise or intern a **pure total function** (`vt`, `ft`, `far_tab`, `frc`, `ev`,
  `lc`, `cval`, level and literal interning) do not exist in L1. L2 proves "entry = function
  value". `eval` is such a function (structural recursion, no fuel).
- **Failure.** L1 returns `none` where the prototype raises `ERR`; L2 may fail more often
  (capacity, `poison`). Refinement is stated on success only.

## 2. Modules

| module | content | state |
|---|---|---|
| `NM/Sem.lean` | fold glue, rows, `MachineSound`, `Core`, `core_model` | done (695 lines) |
| `NM/Subst.lean` | `instantiateList` on exact loose indices: congruence, closedness, append, λ-telescopes | done (249) |
| `NM/Value.lean` | `Inst`, `Val`, `Frame`, `rb`, `clos`, `Covers`, `Val.WF`, `rb_closed` | done (273) |
| `NM/Mask.lean` | `Mask`, `rng`, `nmask`, `nmask_sound`, `trimFor`, `trimFor_rb` | done (272) |
| `NM/Eval.lean` | `eval`, `evalSp`, `mkApp`, `eval_rb`, `eval_sound`, `eval_den` | done (315) |
| `NM/Step.lean` | `betaStep`, `zetaStep`, `deltaBody`, `projStep` and their rows | done (311) |
| `NM/Whnf0.lean` | pilot of the fuel induction: memo-free, ι-free cheap whnf-core | done (287) |
| `NM/Canon.lean` | `Val.beq`, `DecidableEq Val`, `Val.vd`, `fresh` | done (147); canonical forms to do |
| `NM/Res.lean` | `Val.Res`, supports, resolution kept by `eval` and the steps, monotone | done (382) |
| `NM/Ok.lean` | `Val.Good`, `EvalRel`, the `eval`/`evalTop` fields of `MachineSound` | done (70) |
| `NM/Below.lean` | `Val.Below d` (a value in scope at a depth, and its closure nodes carry no `fvar`), monotone, kept by `eval`, trimming, `mkApp` and the steps | done (310) |
| `NM/Depth.lean` | `Val.Below.vd_le`, `Val.Below.at_vd`, `fresh_below`, `Val.Below.wscoped`, the rows monotone in the depth (`RedAt.mono`, `ConvAt.mono`, `InferAt.mono`, `InferIOAt.mono`, `PtAt.mono`) | done (175) |
| `NM/Oracle.lean` | `Oracle` (`conv`, `check`, `inferIO`, `isProof`, `case3`, `majorIsProof`), `Oracle.Sound m d` (what whnf asks of inference and conversion, at one depth), `Val.GoodAt`, `Goods`, the rows at a depth `RedAt`, `ConvAt`, `InferAt`, `InferIOAt`, `PtAt`, `ChkAt` | done (161) |
| `NM/EvalTotal.lean` (addition, L2-ARCH twentieth unit) | `eval_covers`: a node whose value under a frame is well formed is covered by the frame (`covers_of_trim`, `trimGo_get_inv`, `mkApp_wf_inv`) | done (+162) |
| `NM/Iota.lean` | `certWalk`, `convAll`, `fireParams`, `iotaCerts`, `iotaFire` and `iotaFire_sound` (ι on a constructor major, case 3 certificates); L2-ARCH twenty-first unit: `evalList` trims per pin, `fireParams` declines below the parameter count | done (686) |
| `NM/Lit.lean` | `litToCtor`, `reduceNat` (`Nat.succ`, binary operations), `reduceByte`, `reduceLit`, `projLit` (string and byte array literals), `strOfListVal` | done (389) |
| `NM/Rescue.lean` | `peekCtor`, `rescueK`, `rescueEta`, `majorToCtor`, `Val.neverPi`, `InferSemIO.red` | done (401) |
| `NM/Whnf.lean` | `coreStep`, `prepareMajor`, `deltaStep`, `unfoldable`, `applyAllM`/`whnfCoreM`/`whnfM` over fuel, `machine_sound`, `whnf_sound`; `isNatSucc` at the empty level list (L2-ARCH twenty-first unit) | done (533), memo-free |
| `NM/OracleKit.lean` | `InferAt.toIO`, `PtAt.of_full`, `PtAt.of_io`, `case3Static` with `case3Static_sound` | done (86) |
| `NM/InferKit.lean` | model side of the typing rules: `GradedSem`, `SameSem`, `ChkSem` lemmas (`Infer.app_chk`, `SameSem.beta`, `SameSem.zeta`, `GradedSem.lam`, `ChkSem.lam`, `ChkSem.red`, `ChkSem.of_infer`), their `…At` forms and monotonicity | done (254) |
| `NM/SubstV.lean` | substitution of a value for a variable (section 17.1): `replF`, `substF` (`(T.abstract1 l).instantiate1 a`), `substV`/`substs` (pure, raw spines by `mkApp`), `Val.subst_good` (readback is syntactic substitution; side conditions move from depth `l+1` to the argument's), `frame_substF`, `eval_substF`, `WD_substF`, `Infer.app_lam_subst`, `SameSem.app_lam_subst` | done (461) |
| `NM/SubstVs.lean` | simultaneous substitution (section 19.1): `look`, `replFs`, `substVs`/`substVss`, `Val.substs_good`, `updS`, `eval_replFs`, `WD_replFs`, `fvarLeaves_replFs`, `KOk`, `Cov`, `PSem` (a λ-type with pending arguments), `Infer.app_lam_substs`, `SameSem.app_lam_substs` | done (691) |
| `NM/InferRules.lean` | `TVal` (`val`, `lamTy`), `TClaim`, `Clo`, `litType`, `constType`, `ensureSort`, `inferPi`, `inferLam`, `TVal.subst`, `lamTy_subst`, `Pend`, `PendOk`, `lamTy_substs_val`, `lamTy_substs_lam`, `walkP`/`walkM` (telescope walk; at a λ-typed head the ROOT's body type under one simultaneous substitution, 19.1), `inferLet`, `checkLam`, each with its soundness | done (948) |
| `NM/Proj.lean` | `formerSortM` (walk to a sort), `projGuardM`, `openParamsM`, `guardRowsM`, `rowsOk`, `guardRows` (the guard's rows, `guardRows_fn`), `inferProj` | done (517) |
| `NM/InferIO.lean` | the cheap grade: `piOf`, `sortOf`, `walkIO` (`tel_apply`), `inferPiIO`, `inferProjIO`, `inferIOStep`, `inferIOM`, `inferIO_sound` (`IoFn`: the io row `InferSemIO`), `InferSemIO.expand`, `InferSemIO.expandN`, `Val.redHead` (a λ or any thunk: F2), `Val.neutTag`, `ioExpand_ok` | done (458) |
| `NM/Reader.lean` | the stored-data readers of `is_proof` (section 18.2): `typeSortV`, `readProof`, `readProof_sound` (con-leche's `prf_core` on the readback of a spine); `readProofRb`, `readProof2` (the reader on the readback: λ/`let` descent, `∀`-typed variables; section 20.3) | done (207) |
| `NM/NodeRead.lean` | the readers as walks of nodes and frames (section 21.3): `nodePW`, `valPW` (`fast_class`'s term side), `nodePW_rb`, `valPW_rb`, `readNode`, `readNode_eq`, `readProof_rb`, `readProof2_eq_rb` (`readProof2 = readProofRb` on good values) | done (286) |
| `NM/FastClass.lean` | the reader of `is_proof` as the program computes it (`fast_class`, `13_tc.pk:771-921`): `headTC`, `typeLeaf`, `typeNodeC`, `constTC`, `varTC`, `atc`, `termLeaf`, `projTC`, `fastV`; `fastV_sound` (answer "proof" ⇒ `proofPW` of the readback is known and always zero), `fastV_pt`; the reading equations L2 uses | done (990) |
| `NM/Origin.lean` | closure congruence at a recorded origin (section 18.5): `Org` (an untrusted hint), `OrgOk`, `orgPair`, `sameOrg`/`sameOrgS` with soundness | done (120); wired in the stateful machine (19.3) |
| `NM/Orgs.lean` | the origins an evaluation produces (section 20.1): `orgsOf`/`orgsSp`/`orgsHA`, `EvOk` (the side conditions of an evaluation), `OrgGood`, `orgs_good`, `orgsCore` (ζ, force), `orgsBeta`, `orgsDelta` with goodness, `Clo.evOk`, `Clo.evOkDom`, `EvOk.letTy`, `lam_body_evOk`, `beta_evOk` | done (379) |
| `NM/Infer.lean` | `inferStep`, `inferM`/`checkM` over fuel, `infer_check_sound`, `inferM_sound` | done (150) |
| `NM/Knot.lean` | `case3M`, `isProofM`, `majorIsProofM`, `checkValM`, `inferValM`, `stepOracle`, `stepOracle_sound`, `oracleAt`, `oracleAt_sound`, `inferTop_sound`, `ensureSortTop_sound`, `checkTop_sound` | done (290) |
| `NM/Class.lean` | sort classes, proof flags, signature bits | to do |
| `NM/ConvKit.lean` | model side of conversion: `TcSem` (untyped `DefEqSem` / typed `DefEqExpandSem`), reduction of a side and of the type, `TcSem.of_pt`, `DefEqSemU.of_typed`, the spine invariant `SpSem` (`base`, `step`, `conv`), `TcAt.mono`; `SpSem.baseIO` (20.4) | done (242) |
| `NM/ConvRules.lean` | `convPi`, `extRule` (typed λ/η), `lamsRule`, `convUStep`, `headOk`, `convArgs`, `spineT`, `appRule`, `natRule`, `unfoldM`, `oneSided` (projection head; string literal vs `String.ofList`), `stuckStep`, `deltaPhase`, `lazyStep`, each with its soundness | done (905) |
| `NM/Unit.lean` | `unitLikeM` (`unit_like`: a `∀` into a unit-like type; an η family whose fields are propositions or unit-like), `propTypeM`, `unitFieldsM`, `unitShapeM`, `unitLikeM_sound : UlFn m (unitLikeM env wh inf f)` (con-leche's `UnitLikeSem` at every depth), `UnitLike.red`, `UnitLike.of_prop`, `DefEqExpand.of_unit` | done (294) |
| `NM/ConvEta.lean` | `setaRule` (structure η against a fully applied constructor, `DefEq.structEta_sound`), `extMore` (S6 recursor η and the partially applied constructor of S7, as extensionality at the type), `unitRule` (S8), `convArgs_list`, `moreStep` | done (270) |
| `NM/ClosCongr.lean` | closure congruence (section 17.2): `eval_instantiateList_congr`, `fvarLeaves_instantiateList_of_loose`, `ValEqSem`, `DefEqSemU.closCongr`, `Val.closParts`, `pairEq`, `entriesEq`, `sameClos`, `sameClos_sound : EqUAt` | done (340) |
| `NM/Conv.lean` | `convT`/`lazyM`/`convUM` over fuel, `conv_sound`, `convM`, `machineOracle`, `machineOracle_sound` (the knot closed), `nm_whnf_sound`, `nm_infer_sound`, `nm_check_sound`, `nm_conv_sound`, `nm_convT_sound`, `nm_ensureSort_sound` | done (180) |
| `NM/UF.lean` | union-find | dropped (section 16.7) |
| `NM/S/Monad.lean` | the machine's monad `M σ α` (ok / out of budget / error), `M.probe`, the Hoare triple `Triple I c Q` and its rules | done (163) |
| `NM/S/Kit.lean` | the contracts of the stateful operations (`RecFnS` (origin hook, 20.1), `InfPFnS`/`dropOg` (type with origin, 20.2), `RedFnS`, `AppFnS`, `InfFnS`, `ChkFnS`, `ConvFnS`, `TCvFnS`, `UFnS`, `IoFnS`, `RowsFnS`, `UlFnS`), `OracleS`, `OracleS.Sound` | done (138) |
| `NM/S/State.lean` | `St` (the tables), the rows, `St.Inv`, `St.Sub`, `St.Inv.weaken` (flush), `Policy`, `St.Inv.stable`, `St.Inv.mono`, `ChkPSem` (check of a closure, grading a premise), the table operations with their triples, `tick`, `probeS`; `putOrgs` (20.1); `sip`, `sipGuard`, `sipGuard_spec` (the in-progress guard, 21.2); `PendRow`, `PSem.agree` (the origin of a stored λ-type, 20.2) | done (772) |
| `NM/S/Lit.lean` | `reduceNatS`, `reduceByteS`, `reduceLitS` (twins of `NM/Lit`) | done (192) |
| `NM/S/Iota.lean` | `convAllS`, `certWalkS`, `iotaCertsS`, `iotaFireS`; since L2's twenty-first unit `iotaCertsS` reduces the residual by `wc`, fails if it moves, and tests its argument count (`12_red.pk:641-644`) | done (482) |
| `NM/S/Rescue.lean` | `peekCtorS`, `rescueKS`, `rescueEtaS`, `majorToCtorS` | done (236) |
| `NM/S/WhnfSteps.lean` | `prepareMajorS` (the literal expanded under `natLitStored` only, L2-ARCH twenty-first unit), `appStepS`, `coreStepS` | done (207) |
| `NM/S/Whnf.lean` | `memo`, `memo_spec`, `applyAllS`/`whnfCoreS`/`whnfS` with `wcc`, `w`, `red`, `machineS_sound`; origin writes at β, ζ, force, δ (20.1); `rcS`, `rhS` (the machine's origin hooks, 21.1) ; `unfoldMS`, `unfoldMS_sound`: the δ step as conversion calls it (L2-ARCH 9.7 item 2) | done (321) |
| `NM/S/InferRules.lean` | `ensureSortS`, `inferPiS`, `inferLamS`, `walkS`, `inferLetS`, `checkLamS`; `walkPS` returns the origin; the `rc` hook (20.1, 20.2) | done (466) |
| `NM/S/Unit.lean` | `propTypeS`, `unitFieldsS`, `unitLikeS` | done (176) |
| `NM/S/Proj.lean` | `formerSortS`, `projGuardS`, `guardRowsS`, `inferProjS` | done (372) |
| `NM/S/InferIO.lean` | `piOfS`, `sortOfS`, `walkIOS`, `inferIOStepS` | done (322) |
| `NM/S/Infer.lean` | `inferStepS`, `checkLamS_clos`, `inferIOS` (`tyio`), `inferS`/`checkS` (`tyf`, `chk`), `inferCheckS_sound`; `inferPS` (type with origin, `tyf` holds the pair), `inferPCheckS_sound` (20.2); the node walk `inferNS` with `inferNPCheckS_sound` (PO-35; L2-ARCH 9.6) | done (699) |
| `NM/S/Knot.lean` | `case3S`, `isProofS` (`prf`, cheap filter), `majorIsProofS`, `checkValS`, `stepOracleS`, `oracleAtS_sound` | done (258) |
| `NM/S/ConvRules.lean` | `convPiS`, `extRuleS`, `lamsRuleS`, `convUStepS`, `appRuleS`, `natRuleS`, `unfoldS`, `oneSidedS`, `deltaPhaseS`, `lazyStepS`; `HdFnS`, `headTyS` (`IO_VAL` at a projection head, 20.4) ; since L2's twelfth unit (L2-ARCH 9.7 items 2, 3, 5, 10): `unfoldS` over a δ step `unf`, `convUStepS` answers at identical values, `oneSidedS` returns the string constructor form as built, `extRuleS`'s variable at `max` with the domain's depth | done (932) |
| `NM/S/ConvEta.lean` | `setaRuleS`, `extMoreS`, `unitRuleS`, `moreStepS` | done (247) |
| `NM/S/ClosCongr.lean` | `pairEqS`, `entriesEqS`, `sameClosS` (entry loop under a guard, `GdFnS`; 21.2), `sameClosS_sound` ; `slotsShape` in `sameClosS`'s test (L2-ARCH 9.7 item 4) | done (156) |
| `NM/S/Conv.lean` | `convTS` (`pos`, `neg`, `TY`), `lazyS`, `convUS`, `natProbeS` (since L2's eleventh unit: the literal step is `reduceLitS`, the probe's gate a `Nat` literal; L2-ARCH 9.7 items 8, 9), `probeB`, `convS_sound`, `machineOracleS_sound` | done (327) |
| `NM/S/Core.lean` | `engineRecordS`, `checkRecordS`, `checkRecordS_sound`, `nmCoreS` (tables retained across declarations, any flush policy), `nm_modelS` | done (164) |
| `NM/L2/Store.lean` | layer L2 (`L2-ARCH.md`): atoms, node/value/frame rows, the tables of `eval` (`Caches`), `absN`/`absV`/`absF`, `NodesOK` (ingest invariant), `State.WF` (canonical spines), `State.Le`, `absN_ext`, `absV_le`, `absF_le`, `internV_spec`, `internF_spec` | done (761) |
| `NM/L2/Inj.lean` | `absN_inj`, `absV_inj`, `absV_eq_iff`: id equality is structural equality | done (300) |
| `NM/L2/Eval.lean` | `eval` on the flat stores with `ev`, the leaf cache, `cval`, the origin column (`frFor`, `strictHead2`, `mkApp2`, `evalSp`); `State.COK`; `eval_sim`: refines `NM.eval`, hit or miss | done (973) |
| `NM/L2/Subst.lean` | `vdOf`, `vdOf_row`; `subst_fix` (the `vd` shortcut); `substm` with its memo; `substm_sim`: refines `substVs` | done (539) |
| `NM/L2/Beta.lean` | `frMake`, `betaTarget2`, `betaStep2`; `betaStep2_sim`: refines `betaStep`, with the origin frame `Fr` | done (220) |
| `NM/L2/Tab.lean` | monad `K` (snapshots of the origin column at L1's policy points), `Sim` and its rules, `Inv`, `TRel` (with `CtOK` and the row of `VUNF`); the columns `wcc`, `w`, `red`, `unf`, the budget, `sim_hook` | done (741) |
| `NM/L2/Whnf.lean` | `applyAll2`, `whnfCore2`, `whnf2` over `Steps`; `knot_sim`, `knot_simF` (results are fixed points of the columns `wcc`/`w`), `whnfS_again`: refine `applyAllS`, `whnfCoreS`, `whnfS` under `Policy.trace`, conditional on `Steps.OK` (discharged up to ι and the literal projections in `L2/Lit`: `steps_ok`) | knot done (594) |
| `NM/L2/Zeta.lean` | `zeta2`; `zeta2_sim`: refines `zetaStep` with the origins of `orgsCore` | done (83) |
| `NM/EvalTotal.lean` | L1: `eval_total` (a covered node without `fvar` evaluates), `deltaBody_isSome`, `deltaStep_isSome_iff` (what `unfoldable` by the constant table needs) | done (111) |
| `NM/L2/Env.lean` | the constant table against the environment (`CtOK`, defined in `L2/Tab`; `State.ct` in `L2/Store`), `InstOps`, `unf2`, `delta2` with the column `VUNF`; `sim_unf`, `sim_delta` | done (304) |
| `NM/L2/Core.lean` | `evalHA` (`force_app`), `projCtor2`, `proj2`, `core2` (`core_step`); `evalHA_sim`, `projCtor2_spec`, `sim_core`; `Sub` (ι, literal projections: still parameters) | done (541) |
| `NM/L2/Lit.lean` | `LitOps` (numeral service and its contract), `lit2` (`reduce_nat`); `sim_lit`; `steps_ok`, `knot_sim'`: the knot conditional on `Sub.OK` only | done (545) |
| `NM/L2/Cov.lean` | coverage as an invariant: `RCov` (every closure and thunk row's frame covers its node), `RCov.wf` (every id denotes a `Val.WF` value), `eval_ret`, `eval_rcov`, β, ζ; carried by `Inv.cov` | done (573) |
| `NM/L2/Ensure.lean` | `neverPi_abs` (`neverPi` on a stored value is the tag test); `ensure_sort`, `ensure_pi`: `sim_ensureSort`, `sim_ensurePi` | done (160) |
| `NM/EvalVd.lean` | L1: `eval_vd` (the depth of the value of a node is at most the depth of the frame's slots); no existing definition changed | done (164) |
| `NM/L2/SubstCov.lean` | `substm_rcov` (`substm` keeps coverage and the atom stores); `substFr` (`substm` at a λ-type) with `substFr_spec` | done (297) |
| `NM/L2/Binder.lean` | `LvlOps`; the sort leaf (`sim_sortTy`); `ensure_sort` on a type; the `N_PI`, `N_LAM`, `N_LET` arms on ids: `sim_inferPi`, `sim_inferLam`, `sim_inferLet` | done (518) |
| `NM/L2/Check.lean` | `check_lam` on ids after the reduction of the type (`sim_checkLamW` against `checkLamTail`), the id tests, `check_ty` under the verdict memo (`sim_checkT` against `checkS`) | done (440) |
| `NM/L2/Walk.lean` | the application walk on ids: the step at a type value (`sim_walkVal`) and at a λ-type with its origin (`sim_walkLam`), `sim_walkP` against `walkPS`, the `N_APP` arm (`appSpine_spec`, `sim_inferApp`), the node step (`sim_nodeStep` against `nodeStepS`; the projection arm a parameter); `PT` (an origin belongs to its type) is in `L2/TyKey` | done (983) |
| `NM/L2/Knot.lean` | the fuel knots of inference on ids: `inferIO2`/`inferION2` and `inferP2`/`infer2`/`check2`, with `knotIO_sim`, `knot2_sim`, `knot2_flat` against `inferIOS`/`inferIONS` and `inferPS`/`inferNS`/`checkS`, over the oracle contract `Orc2.OK` and four arms that are still parameters (`Arms.OK`: the value steps of both grades, `infer_proj` at both grades); the literal leaf (`sim_litTy`, `leaf2_ok`); the cheap node step (`sim_inferPiIO`, `sim_nodeStepIO`) | knot done (615) |
| `NM/L2/Conv.lean` | conversion on ids, first part: the pair caches (`sim_getPos`, `sim_putPos`, `sim_getNeg`, `sim_putNeg`, `posHit_abs`, `negHit_abs`), `cv` (`cvShell`, `sim_cvShell` against `convTS`), the fuel knot `convT2`/`lazy2`/`convU2` over three rules that are still parameters (`CvArms`, `knotCv_sim`), and the tower of oracle levels (`Orc6`, `Parts`, `orcAt2`, `tower_ok` against `machineOracleS`; `knot2_tower`: `knot2_flat` without `CvSim`). L2-ARCH decisions 20, 21, section 9.7 (L1 against `14_cv.pk`) | done (702) |
| `NM/L2/Lazy.lean` | conversion on ids, second part: the level-comparison service `LvlCmp`; one round of `cv_lazy` as flat text (`lazyArm`) with `lazyArm_ok` against `lazyS` (the statement of `CvArms.OK.lazy`): `sim_convPi`, `sim_lamRule`, `sim_natRule`, `sim_probe`/`sim_natProbe`, `sim_lazyStep`, `sim_unfoldM` (against `unfoldMS`), `sim_oneSided`, `sim_deltaPhase`, `sim_headOk`, `sim_stuck`; over `LzArms.OK` (`moreStepS`, `appRuleS`, `one_sided` at a string literal). L2-ARCH 9.1, 9.7 | done (1618) |
| `NM/L2/Iota.lean` | ι on ids (L2-ARCH twenty-first unit): `frBuild`, `iotaRule`, `iota2` with `sim_iota` against `iotaFireS`; `convAll2`, `pinsConv2`, `certWalk2`, `certsEnd2`, `certs2` with `sim_certs` against `iotaCertsS` | done (1,047) |
| `NM/L2/Prep.lean` | the major's preparation on ids: `peekCtor2`, `isCtorApp2`, `isNatSucc2`, `rescueK2`, `rescueEta2`, `rescuePlan`, `majorToCtor2`, `litToCtor2`, `prepareMajor2` with `sim_prep` against `prepareMajorS`. With it `Rest` is deleted (`L2/CvArm`: `subOf`) and `nm_modelL2` assumes the services only | done (914) |
| `NM/L2/Pack.lean` | L2b (L2-ARCH 2.3): `fPack`, `fLookup_pack`, `fLookupW_pack`, `fPack_inj` (frames as mask, entries, far list); `VRep`, `VRep.unique` (value rows as word fields over the spine pool) | done (367) |
| `NM/L2/PTab.lean` | L2b: open-addressing tables once (`OA.Inv`, `get_some_iff`, `get_none_iff`, `put_inv`, `rehash_inv`); `TabRep` against the association lists of `Tabs`; `tabGetP`, `tabPutP` with growth (`TabOK`) | done (712) |
| `NM/L2/Refine.lean` | L2b: `Ref`/`RefK`/`RefT` over a representation relation, `Prog.ref` (programs over primitives), `PMach`, `run2_of_runP`, `nm_modelL2b` | done (552); `PMach.OK` is the open part |
| `NM/L2/RepV.lean` | L2b: packed value store; `intern`, `mk_app` refine `internV`, `mkApp2`, with fault-freedom | done (482); `V_LAMTY` rows open (L2-ARCH 2.3 (a)) |
| `NM/L2/RepF.lean` | L2b: packed frame store: far cells hash-consed through `T_FAR` (`farConsP_ok`, `farLookupP_eq`), `FRep`, `RepF`, `frCommitP_ok` (`fr_commit` is `internF`), `frLookupP_eq` | done (754) |
| `NM/L2/FTrim.lean` | L2b: trimming on the packed row (`fPack_trim`, `FRep.trim`), `frForP_ok` (`fr_for` with its shortcut is `frFor`), `frRootP_ok` | done (426) |
| `NM/L2/RepC.lean` | L2b: columns (`ColRep`), the frames' memo cells with `T_EV`/`T_TYT` (`RepM`, `evGetP_eq`, `evPutP_ok`, `tytPutP_ok`), the frame cache hit (`frc_hit`) | done (483) |
| `NM/L2/RepN.lean` | L2b: node rows (`NRep`, `RepN.read`) and the constant table with rule rows and the pool (`CRep`, `RepCt`) | done (286) |
| `NM/L2/RepS.lean` | L2b: the packed state `PS`, the caches `PC`/`RepCa` with every write, the global `Rep`, the frame rules (`Rep.cache`, `Rep.liftV`, `Rep.liftF`), the store primitives on `PS`, `Rep.reset`, `ev_probe_first` | done (827); open: L2-ARCH 2.3, unproved part |
| `NM/L2/Smoke.lean` | not in the default build: `State.WF` and `AtomOps.OK` have models, `#guard` runs of `eval`, `substm`, β, `eval_sim` on a run | done (270) |
| `NM/Smoke.lean` | NOT proved, not imported: `#guard`s on hand-written records and replays of con-leche's e2e fixtures through `checkRecord` (`lake build ConPanqueque.NM.Smoke`) | done (543) |
| `NM/Core.lean` | `headerB`, `valueB`, `engineRecord`, `checkRecord`, `checkRecord_sound`, `nmCore : Core V` (no retained state), `nm_model` | done (174), memo-free |

## 3. L1 data

- **Terms** are con-leche's `Expr`, free of `fvar` (an `fvar` node evaluates to `none`). A
  node's mask, range and level-parameter flag are functions of the term. No translation layer.
- **Universe instance** `Inst = (ps, us)`; the identity is `([], [])`. Levels are substituted
  only at `sort` and `const` leaves (`Level.subst`), exactly `Expr.instantiateLevelParams`.
- **Values** (`Val`): `dummy` (the prototype's id 0, only as a frame slot), `sort`, `lit`,
  `const c us`, `var l T`, `lam`/`pi` closures (node, instance, environment), `app head args`
  (N-ary), `proj s i subj`, `thunk` (node, instance, environment). `V_LAMTY` is not yet a
  constructor (section 7).
- **Frames**: instance plus a list of values by de Bruijn index.
- **Readback** `rb`: a closure reads back as `clos e i (rbs env) =
  (e.instantiateLevelParams i.ps i.us).instantiateList (rbs env) 0`, a spine as `mkAppN`, a
  variable as `.fvar l (rb T)`, `dummy` as `.sort .zero`. This is `Machine.rbClosure` of
  `Sem.lean`.

## 4. Invariants

1. **Value well-formedness** (`Val.WF`, proved preserved by everything so far): every
   closure's environment *covers* its node (each loose index has a slot that is not `dummy`),
   hereditarily, and `dummy` occurs only as a slot. Consequences: `rb v` is closed
   (`Val.rb_closed`), so `eval_instantiateList` applies; `eval`'s "loose bound variable" error
   is unreachable from the front door, whose guard `looseBVarsBounded 0` gives `Covers e []`.
2. **Readback rows.** Every operation's claim is a row of `Sem.lean` between readbacks:
   `eval`: syntactic identity `v.rb = fr.rb e`, hence `RedRow` by reflexivity; whnf, ι,
   projection, literals: `RedRow`; δ, ζ: `RedRowU`; conversion: `ConvRow`, upgraded to `EqRow`
   only as in SEMANTICS §3.4; inference: `InferRow`.
3. **Infer before use.** A `RedRow` speaks only where its subject is graded and not the
   point. Grading comes from `InferRow` (full grade) on the same readback. The state invariant
   records, per value, which grade has been established (`VF_FULL`, the `full` bit of `tyt`);
   no operation's row assumes grading, each row is conditional as in `RedSem`.
4. **Frame trimming** needs only that the mask over-approximates the loose indices
   (`nmask_sound`). Exactness of masks, and PO-34 (multi-binder frames equal step-by-step
   frames), are not needed: L1 builds the same frame the prototype builds, and the β row is
   proved for that frame directly (`betaStep_sound`, by `Red.betaSpine_sound` and
   `instantiateList_append`).
5. **N-ary spines.** `rb (mkApp f more) = mkAppN f.rb (rbs more)` for every `f`
   (`rb_mkApp`); sharing of `sp` words is invisible in L1. The shape invariant (head not `app`,
   `lam`, `thunk`; arguments not empty) is needed by L2 and by exhaustive case analysis, not
   by any row; it goes into `Val.Canon`.
6. **State invariant** `Inv env M st` (to do): each entry of each L1 table satisfies its row
   at `M`, its values are well formed, and its readbacks have support in `env` (`Supp`). Then
   `Core.stable` is `RedRow.agree`/`ConvRow.agree`/`EqRow.agree`/`InferRow.agree` and
   `Core.mono` is `constsResolve_mono`. Needed first: `Supp env v.rb` for well-formed values
   whose nodes resolve in `env` (add "nodes resolve" to `Val.WF`).
7. **Variables** (PO-1): `var l T` with `l ≥ vd T`; `fresh` picks `l = vd` of the frame. The
   rows are quantified over all `d` and all `σ` placing the subject's leaves, so the level
   discipline is needed only to open binders (`FvarsOk.open`, `Frame`), in inference and
   conversion.

## 5. Partiality: fuel

L1 operations that may loop take a fuel argument and return `none` when it runs out; all
mutually recursive operations decrease the same fuel. Claims are "success implies".

- Soundness is one induction on fuel over the conjunction of all operations' claims
  (`whnfCore_applyAll_sound` is the pilot). No admissibility side conditions, no fixpoint
  induction principle, and the monad may be any `StateT … (Except …)`.
- Refinement: the Pancake semantics is clocked and the existing twin's knot is indexed by a
  fuel level (`coreKnot : Nat → CoreFnsA`, `ConRon/Arena/Core.lean`), related to Pancake by
  `Spec` with "clock exhausted = stop". A terminating Pancake run with clock `c` is matched by
  L1 at fuel `c`: every L1 recursive call corresponds to at least one Pancake call.
- `partial_fixpoint` would need a CCPO structure on the state monad and a `knot_induct_sat`
  for a machine whose results depend on cache state; it buys fuel-free statements nobody needs,
  since `Core.Run` is a relation ("some fuel succeeds").
- The prototype's probe budget (`fuel`, `burn`) is different: it changes results. It is
  explicit L1 state, not the termination fuel.

Consequence for `Sem.lean`: `Core.run : … → Option St` became the relation `Core.Run`.

## 6. Target theorem

```lean
def nmCore (V) [SetTheory V] : Core V where
  St   := NM.State
  init := NM.State.empty
  Inv  := fun env M st => st.Inv env M
  Run  := fun env st cv value isThm st' =>
            ∃ fuel, NM.checkRecord fuel env cv value isThm st = .ok ((), st')
  stable := …   mono := …   init_inv := …
  sound  := …   -- HeaderGuards ∧ ValueGuards ∧ ValueRows m.M cv value ∧
                -- (isThm → PropRows m.M cv) ∧ Inv env m.M st'

theorem nm_model {ds env' st'} (h : CRun (nmCore V) pins Env.empty State.empty ds env' st') :
    Nonempty (EnvModel V (streamEnv ds)) ∧
    ∀ c ∈ (streamEnv ds).consts, c.toConstantVal.type = .const falseName [] → False :=
  core_model (nmCore V) h
```

`sound` is `rows_of_accepts` applied to per-operation statements of the shape of
`MachineSound`, each under `Inv` and returning `Inv`: "from a state satisfying `Inv`, on
well-formed inputs, a successful run returns well-formed outputs, the row, and a state
satisfying `Inv`". `MachineSound` as written has no such premises; its fields will be
instantiated by relations that include them (`K.Eval env e ps us vs v := Frame.WF … ∧ eval … =
some v`), or the structure will be restated over states. `checkRecord` is the driver of
PROTOTYPE-SPEC B.3 (`check_type`, `check_value`, `thm_is_prop`).

## 7. Milestones

Sizes are my estimates except where marked done.

| # | milestone | lines |
|---|---|---|
| M0 | fold glue (`Sem.lean`) | 695 done |
| M1 | substitution algebra, values, readback, masks, trimming, `eval` | 1109 done |
| M2 | β (multi-binder), ζ, δ, projection steps; pilot fuel induction | 598 done |
| M3 | canonical forms, decidable equality, `vd`, `fresh` | 0.5–0.8k |
| M4 | state, monad, `Inv`, `stable`, `mono`, supports | 1.5–2k |
| M5 | `whnfCore`, `whnf`, `unfold` with memos, projection-head unblocking | 0.8–1.2k |
| M6 | ι: general, K, case 3 with certificates, structure-η rescue, `Quot` | 2.5–3.5k |
| M7 | literals: Nat operations, literal vs constructor, String and ByteArray | 1–1.5k |
| M8 | inference: nodes, values, telescopes, projection typing and guard, `V_LAMTY` | 3–4k |
| M9 | sort classes, proof flags, signature bits | 1–1.5k |
| M10 | conversion: congruences, lazy δ, type-directed λ/η, proof irrelevance, η rules, pair caches | 4–6k |
| M11 | union-find with scopes | 1.5–2.5k |
| M12 | record driver, `nmCore`, `nm_model` | 0.6–1k |

Remaining: 17–24k lines. With M0–M2: 19–26k. A cache-free end-to-end theorem (M3, M5 without
memos, M8 and M10 without `V_LAMTY`, shortcuts and tables, M12) is about 8–10k and should come
first, as SEMANTICS §5 proposes.

Open design problems, in order of concern:

1. **`subst` (Part C §3.9, PO-18) reduces in argument position.** `subst_go` rebuilds a
   spine whose head was the replaced variable with `apply_all`, wherever that spine sits,
   including inside an argument of the type being substituted. The model justifies β only at
   a redex that is graded and not the point (`Red.beta_sound`); an argument may be a proof
   whose redex is the point, and then the reduct's value is unconstrained (SEMANTICS §2,
   "reduction in argument position"). At the head of a type β is fine (types are not the
   point). I have not found a true lemma that makes the nested case go through with the
   `WellDenoted` invariant alone. Remedies: (a) a value form for a suspended application of a
   value to values, so that `subst` is a pure substitution and
   `rb (subst t x a) = (rb t)[x := rb a]` syntactically; (b) no `subst`: re-infer the body
   with the argument bound; (c) a stronger per-value invariant ("fully inferred,
   hereditarily"). (a) or (b) change the prototype and need measuring. Not yet confirmed by a
   failed proof attempt; it follows from reading the pseudo-code.
2. **`V_LAMTY` has no readback of its own.** Its codomain is the inferred type of the body,
   computed on demand and stored in `vm.w`. In the pseudo-code a `V_LAMTY` occurs only as a
   whole type value, never inside a frame, a spine or a variable's type. Proposal: L1 keeps it
   outside `Val`, in a type `TVal = val v | lamTy closure`; "`e` has type `lamTy c`" means
   `e`'s readback is the closure's, and the content moves to `pi_dom`, `pi_cod` and
   `infer_val`. To be checked against conversion on `V_LAMTY` (3.11) before M8.
3. **Stuck detection by identity** (`hp != h`, `e1 != cur`) needs decidable equality on `Val`
   (nested inductive; by hand, M3).
4. **Supports** for cache survival (invariant 6) are not started.

## 8. Changes fed back to the prototype

### 8.1 `subst` must not reduce below the root (replaces the APP case of `subst_go`, §3.9)

Variant to prove (A), "raw spine":

- **What is built.** In `subst_go`, for `APP(h; a1..ak)` let `h' = go(h)`, `ai' = go(ai)`.
  If `h'` is not `V_LAM` and not `V_THUNK`: `mk_app(h', [a1'..ak'])` as today. Otherwise, and
  only when this `APP` is NOT the root value passed to `subst`: build the spine
  `raw_app(h'; a1'..ak')`, i.e. a `V_APP` whose head is the `V_LAM`/`V_THUNK` (hash-consed on
  head and arguments like any `V_APP`; if `h'` is itself a raw spine, extend it). No `apply`,
  no `whnf_core`, no β. At the root, `apply_all(h', args')` as today.
- **Readback.** Unchanged: `mkAppN (rb h') [rb a1' .. rb ak']`. With it
  `rb (subst t xc a) = (rb t)[xc := rb a]` holds syntactically below the root, and at the root
  up to one `RedRow` (β at the head of a type, which is never the point).
- **When it is forced.** A raw spine is "reducible by core": `core_step` gets the case
  `APP with head V_LAM or V_THUNK → some(apply_all(head, args))`, memoised in `wcc` like a
  thunk. Nothing else changes, provided every consumer that reads `head_of(v)` expecting a
  constant, variable or projection has passed `v` through `whnf_core` first. Places to check
  in the prototype: `unfoldable`/`unfold`, `iota`, `reduce_nat`, `lazy_delta`'s same-head
  comparison, `infer_val(APP)` (fine as is: `infer_val(V_LAM)` is the `V_LAMTY`),
  `fast_class`. Section 1.7's invariant "the head is never `V_LAM`/`V_THUNK`" becomes "except
  in raw spines, which only `subst` builds".
- L1 needs no new constructor: `Val.app` already admits any head and `rb_mkApp` holds for
  every head.

Cheaper to prove, possibly slower (B), "no `subst`": in `pi_cod(V_LAMTY w, x)` with
`x ≠ xc`, return `infer(body, open(body, frame(w), x), full = false)` (memoised by `tyt` on the
frame). Its row is the ordinary inference row at the actual frame; no substitution lemma on
values is needed at all. Cost: one inference of the body per distinct argument.

Neither is proved yet (unit 3 of stage 2).

### 8.2 From unit 2 (weak-head reduction): checks L1 runs that the pseudo-code does not show

None changes a verdict on a well-formed environment; each is what the row needed and the
flat layer must either run or prove redundant.

1. **ι, case 3, level count.** `iotaCerts` requires `len(mh.levels) = nlps(ctor)` next to C1.
   `fr_root(inst_mk(lps, us))` reads as `instantiateLevelParams` only at equal lengths
   (`Inst.mk'_inst`). At a `.plain` rule C1 implies it; at `.nested`/`.levels` rules it would
   follow from an install invariant `EnvWF` does not state.
2. **ι, C4.** The residual type's spine is read off the value WITHOUT reduction
   (`Val.spine?`: a thunk's head and arguments are evaluated, no β), and its head must be a
   constant. `Red.iota_sound` compares the indices of the syntactic residual
   (`piResidual`), and a `RedRow` to a reduced residual would not give them. Same value as
   `whnf_core(ct, cheap)` whenever the head is the family's constant, which `CtorWF` makes it.
3. **Structure-η rescue.** After `infer_val(major)` the rescue is abandoned (major unchanged)
   if the type value may read back as a Π (`Val.neverPi = false`: a `pi`, a thunk over a
   node that is no application and no `let`, an application with no argument). On canonical
   values this is "tag = V_PI", where the later test "head is the structure" fails anyway.
4. **`Nat` operations returning `Bool`.** The result constant must be stored
   (`natResult`), else the redex is stuck; needed for `Val.Res` of the result only.
5. **`whnf`'s first test** (`whnf-tag`, undefined in the spec) is taken to be: not an
   application, projection, thunk or constant (`Val.whnfTag`).
6. **Scope guards of the rescues.** con-leche's rules carry three boolean guards on the
   fabrication (`wscopedB`, `looseBVarsBounded`, leaves within the major's). The machine runs
   none: they follow from the frames of the io row and of the reduction of the type
   (`frame_fab`).

## 9. Status

### 9.0 The authoritative table: every rule of the prototype's X (PROTO-REPORT A10.S) against the Lean development

"L1" = proved for the stateful machine `nm_modelS` (and where marked "both", also for the
memo-free `nm_model`). "L2 refinement" = the prototype computes the L1 function by other
means; nothing to prove at L1, the lemma L2 needs is named. Sections 9.1 onwards and the
per-stage tables (16.3, 18.9, 19.5, 20.6, 21.5) are history; where they disagree, this table
is right.

| rule of X (A10.S) | Lean definition | theorem | status |
|---|---|---|---|
| **inference** | | | |
| `infer_val_full` with the type memo `tyt`/`tyf` | `inferPS`, `inferS` | `inferPCheckS_sound`, `inferCheckS_sound` | L1 (both: `inferM`) |
| `appRule` with the `lamTy` walk; origin `Pend` per walk (19.1) | `walkPS` | `walkPS_sound`, `Infer.app_lam_substs`, `SameSem.app_lam_substs` | L1 (both) |
| origin started from and returned to the type memo of the SUBJECT (20.2, `NM_LSUB=5`, `tyo`) | `inferPS`, `inferStepS` (`tyf` holds `(type, origin)`) | `inferStepS_sound`, `PendRow.agree`, `PendRow.push` | L1 |
| σ without the entry of an unused variable | - | - | no longer a difference: nm-pancake 9a05134 always stores the entry (L2-ARCH 9.6 item 10); was an L2 refinement (21.4 item 8) |
| `substVs` simultaneous, first entry of a level | `substVs` | `Val.substs_good`, `eval_replFs` | L1 (both) |
| `checkLam` | `checkLamS` | `checkLamS_sound`, `checkLamS_clos` | L1 (both) |
| `chk` memo keyed (closure, `whnf A`) (17.3) | `checkS` | `inferPCheckS_sound` (row `ChkRowS`, `ChkPSem.transport`) | L1 |
| strict cheap grade with F1, F2 (18.1) | `inferIOStepS`, `inferIOS` (`tyio`) | `inferIOStepS_sound`, `inferIOS_sound` | L1 (both; F1 stateful only) |
| guard rows of a projection | `projGuardS`, `guardRowsS`, `inferProjS` | `projGuardS_sound`, `guardRowsS_fn`, `inferProjS_sound` | L1 (both) |
| the memo of the guard (`T_GUARD`; L2-ARCH, eighteenth unit) | `St.guard`, `guardMemoS`, `memoGuard` | row `GuardRowS` (closed under growth of the environment `EnvLeT` and agreement of the model), `guardRow_of_sem`, `guardMemoS_spec`, `memoGuard_sound`; `Core.mono` takes "pushed tables sit at pushed names" | L1 stateful |
| engine queries outside a theorem or definition record (L2-ARCH, eighteenth unit) | `Core.Qry`, `CRun.qry`; `EngineS`, `QryS` | `Core.qry`, `CRun.inv`; `EngineS.whnf`, `.inferN`, `.hasType`, `.bind`, `QryS.inv` | L1 (both cores; trivial in `nmCore`) |
| an application value through its origin's node (`NM_ORGTY`, 19.3) | `orgNode` (over `orgThunk`), `inferPS`: `inferNS` at the origin's node and frame (L2-ARCH, twentieth unit; was `inferPS` of the thunk value) | `orgNode_spec`, `orgThunk_spec` | L1; the `tyt` key is the node key of the origin (`nodeKey`), as `infer(o)` of `13_tc.pk:735` |
| the root body of a λ-type in the VALUE walk is typed as a node (`pi_cod_walk`, `infer(body0, f2, 1)`; L2-ARCH, twentieth unit) | `inferStepS` (parameter `infe`, the knot passes `dropN (inferNS n)`) | `inferStepS_sound` (hypothesis `InfEFnS` for `infe`) | L1 (stateful) |
| inference on NODES instead of values (PO-35) | `inferNS`, `inferNodeS`, `nodeStepS`, `nodeArgs`, `nodeKey` (`NM/S/Infer.lean`); the record driver `engineRecordS` on nodes | `inferNPCheckS_sound`, `nodeStepS_sound`, `inferNodeS_sound` | L1 (stateful), full grade (L2-ARCH decision 7, 9.6) |
| the cheap grade on nodes (`infer(n, env, 0)`) | `inferIONS`, `inferIONodeS`, `nodeStepIOS`; `inferIOS` at a `∀`-closure is the node walk | `inferIONS_sound`, `inferIONodeS_sound`, `nodeStepIOS_sound` | L1 (stateful) (L2-ARCH decision 16) |
| identity shortcuts of `check_arg` and `check_lam` (`ta == d`, `d != d2`, `tb != cod`) | `idChk`, `idConv` in `walkPS`, `checkLamS` | `idChk_fn`, `idConv_fn` | L1 (stateful) (L2-ARCH decision 16) |
| one type column per grade; `check_lam`'s memo around the `∀` test and the domain comparison | `tyio`/`tyf`, `checkS` (unchanged) | - | L1 as it was; the prototype's successor nm-pancake was changed to it at 582ca39. Open: the level of `check_lam`'s variable (L2-ARCH 9.6 item 8) |
| a `V_LAMTY` value where a value is expected | - | - | unreachable by typing in L1 (`TVal`/`Val`); L2-ARCH decision 15 |
| **`is_proof`** | | | |
| `readProof2`: head reader (18.2), then `proofPW` of the readback (20.3) | `readProof`, `readProofRb`, `readProof2` | `readProof2_sound`; `readProof2_eq_rb` (`= readProofRb`) | L1 (both) |
| `fast_class` as the program computes it (L2-ARCH, sixteenth unit): the reader `isProofS` calls since then; answers on fewer values than `readProof2` | `fastV`, `atc`, `typeNodeC`, `constTC`, `projTC` (`NM/FastClass`) | `fastV_sound`, `fastV_pt` | L1 (stateful: `isProofS`; the memo-free `isProofM` keeps `readProof2`) |
| `iota_case3` where `former_sort_walk` reaches no sort: the certificates run (L2-ARCH, sixteenth unit; the stateful text failed there) | `formerSortOS`, `case3S` | `formerSortOS_sound`, `case3S_sound` | L1 (both: `case3M` always answered so) |
| `check_proj_guard` at a family whose type shows its sort (L2-ARCH, seventeenth unit): level count tested, the stored sort instantiated, `true` where never zero, else the rows at the instantiated sort (was: `true` unless `isAlwaysZero`, else the rows at `.zero`) | `projGuardS` | `projGuardS_sound` (statement unchanged) |
| computed by `fast_class` (node walk) | `nodePW`, `valPW`, `readNode` | `valPW_rb`, `readNode_eq` | term side L1; type side an L2 statement (21.3) |
| memo `prf` → filter (F1) → full rows | `isProofS`, `isProofFilterS`, `isProofFullS` | `isProofS_sound` | L1 (memo-free: no memo, no filter) |
| **conversion** | | | |
| identity; pair caches keeping every typed verdict (19.2) | `convTS`, `posHit`, `negHit`, `assoc2All` | `convS_sound` (row `PosRowS`; `neg` no row) | L1 |
| `same_closure` (17.2) | `sameClosS`, `entriesEqS`, `pairEqS` | `sameClosS_sound` | L1 (both: `sameClos`) |
| `same_origin` (18.5, 19.3) | `sameOrgS`, `orgPair`, `sameCS` | `sameOrgS_sound`, `sameCS_sound` | L1 (memo-free: with the empty origin hint) |
| in-progress guard (`NM_SIP`) | `sipGuard`, state `sip` | `sipGuard_spec` (`GdFnS`) | L1 (21.2) |
| no `is_proof` at sort/`∀` pairs by tag | `Val.isSortPi` in `convTS` | none needed (skipping a rule) | L1 |
| lazy δ with the literal step (`reduceLitS`): closed side alone; open side under budget 32 and only against a `Nat` literal (18.3) | `lazyStepS`, `natStepS`, `natProbeS`, `natRuleS` | `lazyStepS_sound`, `natProbeS_sound`, `natRuleS_sound` | L1 (memo-free: closed side only) |
| same-head attempt: regular outright, abbreviation under budget 32 | `deltaPhaseS`, `probeB` | `deltaPhaseS_sound`, `probeB_spec` | L1 (memo-free: regular only) |
| stuck phase: `app_rule` with the spine walk `spineT` | `stuckStepS`, `appRuleS`, `spineTS` | `stuckStepS_sound`, `appRuleS_sound`, `spineTS_sound` | L1 (both) |
| the spine walk as a telescope (`SPTEL`) | - | `trimFor_rb` (same readbacks) | L2 refinement (21.4 item 5) |
| head type: cheap grade at a `PROJ` head (20.4, `NM_PJIO`) | `headTyS` | `headTyS_fn`, `SpSem.baseIO` | L1 |
| `lam_rule` (typed λ/η; two λs unconditionally) | `lamRuleS`, `extRuleS`, `lamsRuleS`, `etaRuleS`, `convUStepS` | `extRuleS_sound`, `lamsRuleS_sound`, `convUStepS_sound` | L1 (both) |
| `conv_u`: the right type checked against the left only if it is not the same value (`14_cv.pk:180`, nm-pancake 9d886ec) | `idChk` in `convUStepS` | `idChk_fn`, `convUStepS_sound` | L1 (stateful) (L2-ARCH 9.7 item 11) |
| `ext_more` (S6, partial S7) | `extMoreS` | `extMoreS_sound` | L1 (both) |
| `seta_rule` | `setaRuleS` | `setaRuleS_sound` | L1 (both) |
| `unit_rule` with the pre-test (18.4) | `unitRuleS`, `unitPreS`, `unitLikeS` | `unitRuleS_sound`, `unitLikeS_sound` | L1 (pre-test stateful only) |
| `∀` against `∀` | `convPiS` | `convPiS_sound` | L1 (both) |
| **weak-head reduction** | | | |
| `whnf_core`, `whnf`, `apply_all`, memos `wcc`, `w`, `red` | `whnfCoreS`, `whnfS`, `applyAllS` | `machineS_sound` | L1 (both, memo-free without memos) |
| ι with case-3 certificates, K and structure-η rescue | `iotaFireS`, `iotaCertsS`, `majorToCtorS`, `case3S` | `iotaFireS_sound`, `majorToCtorS_sound`, `case3S_sound` | L1 (both) |
| literals | `reduceLitS` | `reduceLitS_sound` | L1 (both) |
| budgets (`tick` at an `unfold` miss and at ι) | `tick`, `probeS` | `tick_spec`, `probeS_spec` | L1; placement has no claim (18.8) |
| **origins** | | | |
| `org[v] := (node, trimmed frame)`, first wins | `putOrgs`, `St.orgOf` | `putOrgs_spec`, `getOrg_spec` (row `OrgRowS`) | L1 |
| written at every strict application node evaluated (nested included) | `orgsOf`, `orgsSp`, `orgsHA` | `orgs_good`, `orgsHA_good` | L1 |
| sites of X: β, force, ζ, δ, codomain of the full walk (mask 31) | `applyAllS`, `whnfCoreS`, `whnfS`, `walkPS` | `orgsBeta_good`, `orgsCore_good`, `orgsDelta_good`, `Clo.evOk` | L1 (20.1) |
| sites of X' (mask 511): ι right-hand sides, domains, inference's spine arguments, `inferPi`/`inferLet`/`check_lam`, conversion rules, cheap grade | the `rc`/`rh` hooks (`rcS`, `rhS`) | `rcS_fn`, `rhS_fn`, `Clo.evOkDom`, `EvOk.letTy` | L1 except projection type walks, ι certificates, `unit_like`, `case3`, `dom0`, record top (21.1) |
| origins recorded at `ev` misses only (nothing at a hit) | `St.clk`, `Policy.trace` | `St.Inv.weaken`; every theorem for every `Policy` | L1 (the choice is the policy's; L2-ARCH decision 8). Settled (L2-ARCH decision 9): the Pancake evaluator has a writing copy (`evalw*`) called only at sites L1 hooks; no further L1 hook needed |
| **tables, flush, top level** | | | |
| any eviction / per-declaration flush / size limit | `Policy`; `nmCoreS.Run` from any `st₀.Sub st` (flush between records) | `St.Inv.weaken`, every theorem for every `P` | L1 |
| the engine's tables written by the checkers of OTHER record kinds (`60_xo.pk`) and kept | `CRun.qry` | `Core.qry` | L1 for queries at the environment before or after the record; a query at a staged table (an inductive block's formers pushed) is not in L1 (L2-ARCH section 10: needs a model of the intermediate environment) |
| tables kept across declarations | `nmCoreS` | `St.Inv.stable`, `St.Inv.mono` | L1 |
| the record check | `checkRecordS`, `engineRecordS` | `checkRecordS_sound`, `nm_modelS` | L1 (both: `nm_model`) |
| scans and table keys on hash-consed terms (DAG inputs) | - | - | L2 (16.8): L1 terms are trees |
| **NOT in X** (A10.S) | | | |
| union-find | - | - | dropped (16.7) |
| `eagerReduce`, `spf`, exact accounting of `args_conv_probe` | - | - | not done, no obstacle known |
| early stop of the spine walk | - | - | provable, not done (18.7) |
| liberal cheap grade, `IO_VAL` (except 20.4), `IO_BODY`, `IO_BETA` | - | - | NOT provable (18.6, 18.7); alternative in use: retyping by `substVs` (17.1, 19.1) |
| round-6 closure congruence (an entry inference dropped) | - | - | NOT provable (17.2, 20.5); alternative in use: `sameClosS` with both entries typed |
| the `lso` table (origin by the closure), composed origins (`NM_LSUB=2`) | - | - | not proved (20.2); alternative in use: the origin in the subject's `tyf` entry |

### 9.1 History by stage

**Stage 8 (section 21): the origin write sites of X' (inference's spine arguments, `inferPi`,
`inferLet`, `check_lam`, the conversion rules, domains, ι right-hand sides, the cheap grade);
the in-progress guard of the closure congruence as state; the node-walk reader's term side
and `readProof2 = readProofRb`; A10.5's unstated assumptions classified. Table: 21.5.**

**Stage 7 (section 20): origins written at every evaluation of the weak-head machine and of
the full walk (`orgsOf`); a reduced `loop-unfolded-once` replayed; the origin of a substituted
λ-type stored with the type in `tyf`; the reader on the readback (λ/`let` descent, `∀`-typed
variables); `IO_VAL` at a projection head of the spine walk: proved. Table: 20.6.**

**Stage 5 (section 18): repairs F1/F2, the readers of `is_proof`, the probe's literal gate, the
unit rule's pre-test: proved; congruence at an origin: rule proved, table not built; cheap
typing at an applied λ: not provable (18.6). Table: 18.9.**

**Stage 3 (section 16): proved.** The stateful machine `NM/S` with the tables `wcc`, `w`,
`red`, `tyio`, `tyf`, `chk`, `pos`, `neg`, `prf` and the probe budget as state;
`checkRecordS_sound`; `nm_modelS` (`core_model` for `nmCoreS`, tables retained across
declarations, any flush policy). Build `lake build ConPanqueque.NM`; the memo-free machine and
`nm_model` below are unchanged. Not proved: cheap grade at an applied lambda and closure
congruence, each with its obstacle in 16.7.

Build: `lake build ConPanqueque.NM`, 0 errors, 0 `sorry`; axioms of every theorem below are
`propext`, `Classical.choice`, `Quot.sound`.

**Proved** (statements trimmed):

- `instantiateList_congr`: environments agreeing, with closed entries, at the loose indices of
  `e` give `e.instantiateList vs d = e.instantiateList ws d`.
- `instantiateList_closed`, `instantiateList_append`, `stripLams_instantiateList`,
  `hasLooseBVar_of_stripLams`, `bounded_of_noLoose`.
- `Val.rb_closed : v.WF → v.rb.looseBVarsBounded 0 = true`.
- `nmask_sound : e.hasLooseBVar i = true → (nmask e).keep i = true`; `lt_rng`.
- `trimFor_rb : fr.WF e → (trimFor e fr).rb e = fr.rb e`; `trimFor_WF`.
- `rb_mkApp : (mkApp f more).rb = Expr.mkAppN f.rb (rbs more)`; `WF_mkApp`.
- `eval_rb : fr.WF e → eval e fr = some v → v.rb = fr.rb e ∧ v.WF ∧ v.isDummy = false`.
- `eval_sound : … → RedRow M (fr.rb e) v.rb`.
- `eval_den : … → eval M φ σ ρ₀ v.rb = eval M (Level.substFn φ ps us) σ (instEList 0 (slot
  values) ρ₀) e`.
- `betaStep_sound : betaStep b inst env a rest = some (v, rest') → RedRow M (mkAppN (lam ty b
  inst env).rb (rbs (a :: rest))) (mkAppN v.rb (rbs rest'))`, with well-formedness of `v` and
  `rest'`.
- `zetaStep_sound : zetaStep v b fr = some r → RedRowU M (fr.rb (.letE ty v b)) r.rb`.
- `deltaBody_sound : deltaBody env c us = some body → RedRowU m.M (mkAppN (.const c us) xs)
  (mkAppN body.rb xs)`.
- `projStep_sound : projStep env s i c = some r → RedRow m.M (Val.proj s i c).rb r.rb`.
- `whnfCore_applyAll_sound`, `whnfCore_sound : whnfCore n env v = some r → RedRow m.M v.rb
  r.rb ∧ r.OK` (fragment: no memo, no ι, no literals).
- `Sem.lean` as before, with `Core.Run`.

Stage 2, unit 1 (done):

- `DecidableEq Val` from `Val.beq_iff : a.beq b = true ↔ a = b`.
- `Val.Res.rb : v.Res env → Res env v.rb`, `Val.Res.supp : v.Res env → Supp env v.rb`
  (with `leaves_res`, the induction SEMANTICS §5 risk 8 asked for), `Val.Res.mono`,
  `eval_res`, `betaStep_res`, `zetaStep_res`, `deltaBody_res`, `projStep_res`.
- `MachineSound` restated: `Machine.Ok`, every field takes `Ok` of its inputs and returns `Ok`
  of its outputs, the top entries take the guards; `rows_of_accepts`, `accepts_of_machine`,
  `core_model` unchanged in statement and still proved.
- `evalRel_sound`, `evalTop_sound`: the `eval` and `evalTop` fields for the concrete `eval`.

Stage 2, unit 2 (done; `NM/Oracle`, `Iota`, `Lit`, `Rescue`, `Whnf`, `OracleKit`, 2147 lines). Everything
is relative to an oracle `O` with `hO : O.Sound m d`, at ONE depth `d` (section 11) (section 10) and to
`hin : ∀ φ, RulesInputs m φ` (from `OffBase`, con-leche's `rulesInputsS_of`):

- `iotaFire_sound : Goods env d all → RedFn m d prep → iotaFire O env prep c us all = some (some
  (r, rest)) → RedAt m.M d (mkAppN (.const c us) (rbs all)) (mkAppN r.rb (rbs rest)) ∧ r.GoodAt
  env d ∧ Goods env d rest`. Every hypothesis of `Red.iota_sound` is discharged: head, record,
  arity (the spine is split at the major, the rest by head congruence), level count, the
  major's row, rule lookup, field count, `IotaCaseSem` (`Oracle.case3`), C1
  (`Level.isEquivList`), C2 (`convAll_sound`, pins by `fireParams_sound` through
  `instantiateList_reverse_eq_instSpine` and `NestedRead`), the recursor's telescope arity
  (`teleArity_sound` from `peelPis`), C3 (`certWalk_sound`, by `CertsF.cert_sound`), residual
  and C4, `m.ctor_arity`; the reduct is `RecRule.iotaReduct` by `RuleWF` and `Covers.stripLams`.
- `litToCtor_sound` (`Red.natLit_soundU`), `reduceNat_sound` (`Red.natSucc_sound`,
  `Red.natOp_sound`; gate `natLitStored env`), `reduceByte_sound` (`Red.byteSize_sound`,
  `Red.byteGet_sound`; gate `byteLitStored env`), `reduceLit_sound`, `projLit_sound`
  (`Red.strProj_sound`, gates `strLitStored`, `strTableOk`; `Red.byteProj_sound`, gates
  `byteLitStored`, `byteTableOk`, the data built by `eval` of `byteLitData`),
  `strOfListVal_sound` (`Red.strOfList_soundU`, a `RedRowU`; the rule itself is fired by
  conversion, unit 4).
- `rescueK_sound` (K rule; the major-type comparison is run, the proof reads only
  `Oracle.isProof`), `rescueEta_sound` (`Red.rescueEta_sound`), `majorToCtor_sound`,
  `prepareMajor_sound`.
- `deltaStep_sound : deltaStep env v = some (body, args) → RedAtU m.M d v.rb (mkAppN body.rb
  (rbs args))` (δ before `reapply`); `unfoldable` (rank, regular flag, name) with
  `deltaStep_isSome_of_unfoldable`.
- `coreStep_sound` (ζ, forcing, projection, ι, projection head, and the raw spine of §8.1 A:
  `appStep` applies a λ-closure or thunk head to its arguments).
- `machine_sound : ∀ n, AppFn m (applyAllM O env n) ∧ (∀ cheap, RedFn m d (whnfCoreM O env n
  cheap)) ∧ RedFn m d (whnfM O env n)`, and its projections `applyAll_sound`,
  `whnfCore_sound'`, `whnf_sound : v.GoodAt env d → whnfM O env n v = some r → RedAt m.M d v.rb
  r.rb ∧ r.GoodAt env d`.

Mismatches between con-leche's lemmas and what the machine knows (unit 2):

1. `Red.rescueEta_sound` takes `htmajr : Rules.Red env d tm tmaj`, a derivation; the machine
   has a row. The lemma reads only "a ∀ reduces to itself" off it (`IORel.mem_of_red`).
   Resolved WITHOUT a new model lemma: `InferSemIO.red` moves the io row to the normal form
   of the type when the type is no ∀ (`Val.neverPi`, §8.2 item 3), and the lemma is applied
   with `Red.refl`. The same shape will recur at `DefEq.structEta_sound`, `unitLike_sound`
   and the projection guard (`GuardRowsSem` contains a `Rules.Red`): use the same adapter.
2. The rescues need the io grade (`InferSemIO`); `MachineSound.infer` has only the full
   grade. `Oracle.Sound.inferIO` asks for `InferIOAt`. A full row gives it for free
   (`IORelN.of_mem`), so unit 3 may implement `inferIO` by full inference first.
3. `MachineSound.unfold` asks `RedRowU`. That holds for δ before `reapply` (`deltaStep`);
   `unfold` as specified ends with `apply_all`, whose β is conditional, so the machine's
   `unfold` has `RedRow`. Either the field becomes `RedRow` (enough for `DefEq.redL_sound`)
   or `Unfold` is instantiated by `deltaStep` and a raw spine. Decide in unit 4.
4. `Red.rescueK_sound`: the model needs only "the major is a proof". The kept type
   comparison and the io type of the fabrication are control flow.
6. `is_proof` at the io grade: con-leche's `prop_pt_io` (`Sound.lean:190`) is a recursion over
   a `Rules.Infer` derivation of the TYPE and takes `Rules.Red` derivations
   (`propPt_forallE`, `propPt_of_mem`, `DefEqSound.lean:186–226`). The machine has neither.
   Proved instead (`NM/OracleKit.lean`): `PtAt.of_full` — `e : t` and `t : tt` at the FULL
   grade and `tt` reducing to a sort that is zero at every valuation make `e` the point; no
   derivation. So `is_proof` must be backed by full rows of the subject and of its type
   (cache bit `VF_FULL`), or a new model lemma is needed for the io grade at a ∀ type
   ("`PropPt` of a ∀ from `PropPt` of its body opened", stated on rows). Affects
   `Oracle.isProof` and proof irrelevance in conversion (unit 4).
5. No mismatch at `Red.iota_sound`, but two machine checks had to be made explicit (§8.2
   items 1, 2).

Not in L1 yet (unit 2 leftovers, none blocks units 3–5):

- the size limits of `reduce_nat` (errors of the flat layer) and the budgeted probe
  `reduce_nat_probe`/`burn` (L1 state; conversion's concern);
- the memos (`NM/WhnfMemo.lean` over `NM/State.lean`);
- `Oracle.case3` and `Oracle.majorIsProof` are not implemented (unit 3: the former-sort walk
  needs `fresh`; section 10).

Stage 2, unit 3 (done except the rows of the projection guard; `NM/Depth`, `InferKit`,
`InferRules`, `Proj`, `Infer`, `Knot`, 1764 lines). Design and reasons in section 13.
Everything is relative to an oracle sound at EVERY depth (`hO : ∀ d, O.Sound m d`) and to `hin`:

- `Val.Below.vd_le`, `Val.Below.at_vd` (`vd v` is the least depth of `v`), `fresh_good :
  dom.GoodAt env l → (fresh l dom).GoodAt env (l+1)`, `Val.Below.wscoped : v.Below d →
  WScoped d v.rb`, the monotonicity of all rows (section 12).
- Model lemmas (`NM/InferKit.lean`; from con-leche's `eval`/`WellDenoted` lemmas, no new axiom
  of the model): `Infer.app_chk`, `SameSem.beta`, `SameSem.zeta`, `GradedSem.lam`,
  `ChkSem.lam`, `ChkSem.red`, `ChkSem.of_infer`, `SameSem.infer`, `SameSem.chk`,
  `CertsF.cert_chk` (`NM/Iota.lean`).
- `inferPi_sound`, `inferLam_sound` (binder rules: the body's row is taken at `vds slots + 1`
  from the functions' claims at that depth, the rule concludes at `vds slots`, the row is
  moved to the caller's depth by `InferAt.mono`/`SameAt.mono`), `walkM_sound : TClaim m.M d f
  T → Goods env d as → walkM wh inf chk T as = some T' → TClaim m.M d (mkAppN f (rbs as)) T' ∧
  T'.GoodAt env d`, `inferLet_sound`, `checkLam_sound`, `litType_sound`, `constType_sound`,
  `ensureSort_sound`, `formerSortM_sound : t.GoodAt env d → formerSortM wh n t = some s → ∀ φ,
  FormerSortSem m.M φ d n t.rb s`, `projGuardM_sound : … → ∀ φ, ProjGuardSem env m.M φ entry
  us`, `inferProj_sound`.
- `infer_check_sound : (∀ d, O.Sound m d) → ∀ n, (∀ d, InfFn m d (inferM O env n)) ∧ (∀ d,
  ChkFn m d (checkM O env n))`, i.e. `inferM_sound : v.GoodAt env d → inferM O env n v = some
  T → TClaim m.M d v.rb T ∧ T.GoodAt env d` with `TClaim M d e (.val t) = InferAt M d e t.rb`
  and `TClaim M d e (.lamTy ty b inst slots) = SameAt M d e (Val.lam ty b inst slots).rb`, and
  for `checkM`: `ChkAt m.M d a.rb A.rb`.
- `case3M_sound` (static part, then `IotaCase.walk_sound` on the walk), `isProofM_sound`
  (`PtAt.of_full`), `stepOracle_sound : (∀ d, O.Sound m d) → (∀ d, ConvFn m d cv) → ∀ n d,
  (stepOracle O env cv n).Sound m d`, `oracleAt_sound : (∀ k O, (∀ d, O.Sound m d) → ∀ d,
  ConvFn m d (cv k O)) → ∀ k d, (oracleAt env cv k).Sound m d`. **Only `conv` is abstract.**
- Top-level entries, in the form the record driver needs: `inferTop_sound : … eval e root =
  some v → inferM O env n v = some (.val t) → (∀ φ d, InferSemFull m.M φ d e t.rb) ∧ ∀ d,
  t.GoodAt env d`, `ensureSortTop_sound : … → ∀ φ d, RedSem m.M φ d t.rb (.sort u)`,
  `checkTop_sound : … → checkValM O env n v T = some true → ∀ φ d, ChkSem m.M φ d e T.rb`.

Mismatches between con-leche's lemmas and what the machine knows (unit 3):

7. `Infer.lam_sound` concludes at the type `.forallE ty (bt.abstract1 d)`. The machine has no
   value for it (it would have to abstract a value). Not forced: the lemma is not used. A
   λ-closure's claim is `SameAt` (graded, equal to the closure), obtained from `GradedSem.lam`
   (the first half of `lam_sound`'s proof); its two uses are `SameSem.beta` and `ChkSem.lam`.
   New model lemmas, no algorithm change beyond section 13.
8. `Infer.app_sound` takes `InferSemFull a ta` and `DefEqSem ta ty`. For an argument that is a
   λ-closure there is no `ta`. It reads of the two exactly `ChkSem a ty`: `Infer.app_chk`.
   Same at `CertsF.cert_sound` (ι's C3): `CertsF.cert_chk`; the oracle's field `inferFull` is
   replaced by `check`.
9. The io grade. `Infer.app_soundIO`, `Infer.proj_soundIO`, `sortSem_ofG` (so
   `forallE_soundG`) take a `Rules.Red` derivation of the head type's reduction, used only
   through `Red.rigid` ("a ∀ reduces to itself"). The machine has a row. DONE (unit 6,
   `NM/InferIO.lean`, `inferIO_sound : (∀ d, O.Sound m d) → ∀ n d, IoFn m d (inferIOM O env
   n)`) WITHOUT restating any lemma: the io row is first moved to the type's normal form by
   `InferSemIO.red` (needs `Val.neverPi` of the type value), then con-leche's lemma is applied
   with `Red.refl`. So the rule at an application, a projection and a sort is "the type value
   is a `pi` closure as it stands, or it is `neverPi` and is reduced; else error" (`piOf`,
   `sortOf`). Two more facts were needed: a subject that is not io-neutral (a spine with a
   λ-closure or `let` head) has no io rule usable on values (`Infer.lam_soundIO` concludes at
   `.forallE ty (bt.abstract1 d)`), so it is reduced by the cheap `whnf_core` and the reduct
   is typed (`InferSemIO.expand`, new, 12 lines: an io row moves back along a `RedSem` when
   the subject is not `ioNeutral`); and a bare λ-closure has no cheap type (`none`). Used by:
   `Oracle.inferIO` (the two rescues), `setaRule` (S7), the guard rows. NOT by `is_proof`
   (mismatch 6), the head type of `spineT`, `convUM`, `unit_like`'s `is_prop_type`: those
   need membership.
10. `GuardRowsSem` (the projection guard's rows) contains `Rules.Red env d t (.sort u)`.
    DONE (stage 2, unit 6; `NM/Proj.lean`, `guardRows`, `guardRows_fn : RowsFn m (guardRows env
    wh inf)`). The rows are SYNTACTICALLY those of con-leche's `projGuardRows`: `ct = eval
    ty(ctor)` under the use's levels (level count checked); `openParamsM np 0 ct` opens binder
    `j` at `fresh j dom`, the COUNTER level, with NO reduction (each value must be a `pi`
    closure as it stands; `openParamsM_sound`: the readback is `openPisAtFvars`'s result);
    `guardRowsM idx np r` steps the fields, a row `(j, dom)` where the codomain NODE has
    bit 0 of its mask set (`(nmask b).keep 0`, the program's `NM1`, `13_tc.pk:504` at ab85d44;
    CHANGED in the nineteenth L2 unit, was the exact `hasLooseBVar 0`: the mask
    over-approximates only past its 63 bits, and then the machine has a row con-leche does not
    have, i.e. one more test) and the projected field's domain last (`guardRowsM_sound`:
    con-leche's `projGuardRowsGo` rows are AMONG the readbacks, and every machine row is good;
    `GuardRowsSem` is a statement for every row, so a superset serves; the unused case by
    `instantiate1_eq_self`).
    Each row: `inferM dom` at the FULL grade must be a type value with `neverPi`, `whnf` of it
    a sort `u`, `Level.zeroWhereZero g u` (`rowOk_sound`: `InferAt.toIO`, `InferSemIO.red`,
    `Red.refl`). No new model lemma. Completeness risk: a row whose type value is Pi-like
    before reduction is an error (never the case for the type of a type).
11. `MachineSound.infer`/`inferTop` (`NM/Sem.lean`) ask a value for the type of every term.
    A λ has none. The driver must CHECK the value against the declared type
    (`checkTop_sound`); `AcceptsRec`'s `InferTop value vT ∧ ConvTy vT T` becomes one
    `CheckTop value T` with the row `∀ φ d, ChkSem M φ d value T.rb`, from which
    `rows_of_accepts` gets what it now derives from the two rows. Unit 5.
12. `Infer.letE_sound` needs only the value typed. The declared type's sort and the check of
    the value against it are run (control flow, as in the prototype) and their rows unused.

Stage 2, unit 4 (done except the rules listed as missing; `NM/ConvKit`, `ConvRules`, `ConvEta`,
`Conv`, 1467 lines). Design and reasons in section 14. Relative to `hin` only: **no operation is
abstract any more.**

- `conv_sound : (∀ d, O.Sound m d) → ∀ n, (∀ d, TCvFn m d (convT O env n)) ∧ (∀ d, TCvFn m d
  (lazyM O env n)) ∧ (∀ d, UFn m d (convUM O env n))` with `TCvFn m d cv := ∀ a b A, a.GoodAt
  env d → b.GoodAt env d → (∀ T, A = some T → T.GoodAt env d) → cv a b A = some true → TcAt
  m.M d a.rb b.rb (A.map rb)`; `TcAt … none` is `ConvAt` (`DefEqSem` at every `φ`), `TcAt …
  (some T)` is con-leche's `DefEqExpandSem` (wherever `T` is a graded type holding both graded
  sides, they are equal); `UFn`: `DefEqSemU` (equal wherever both are placed and graded).
- `machineOracle env k := oracleAt env (fun k O => convM O env k) k` and
  `machineOracle_sound : ∀ k d, (machineOracle env k).Sound m d`.
- For the concrete machine at fuel level `k` and own fuel `n`: `nm_whnf_sound : v.GoodAt env d
  → whnfM (machineOracle env k) env n v = some r → RedAt m.M d v.rb r.rb ∧ r.GoodAt env d`,
  `nm_infer_sound : … inferM … v = some T → TClaim m.M d v.rb T ∧ T.GoodAt env d`,
  `nm_check_sound : … checkValM … a A = some true → ChkAt m.M d a.rb A.rb`, `nm_conv_sound : …
  convM … a b = some true → ConvAt m.M d a.rb b.rb`, `nm_convT_sound` (at a type),
  `nm_ensureSort_sound : (∀ d, t.GoodAt env d) → whnfM … t = some (.sort u) → ∀ φ d, RedSem m.M
  φ d t.rb (.sort u)`.
- Model lemmas (`NM/ConvKit.lean`, from con-leche's definitions; no new axiom of the model):
  `DefEqExpand.redL`, `DefEqExpand.redTy`, `DefEqExpand.symm`, `TcSem.of_pt`,
  `DefEqSemU.of_typed`, `DefEqSemU.same`, `SpSem.base`, `SpSem.step`, `SpSem.conv`.

Mismatches between con-leche's lemmas and what the machine knows (unit 4):

13. `DefEqLams.inner_sound` and `DefEq.eta_sound` need full inference of the opened bodies, a
    comparison of their types, and (η) an io row of the neutral side with the guard
    `ioNeutral`. NOT used. Replaced by con-leche's own `DefEqExpand.step_sound` (the motive of
    its partial-constructor η): at a `∀` type, two members are equal if their applications to
    one variable of the domain are equal as members of the codomain. Needs the TYPE of the two
    sides as a value. No new model lemma; algorithm change 8.4 items 1–3.
14. The prototype's flag `ST` ("both sides have one type", the type not named) is NOT enough:
    no lemma of the model says that a type holding a λ that is not the point is a function
    space, so `ext_at_pi` cannot be applied to an unnamed type. The flag must be the type
    value.
15. `DefEq.proofIrrel_sound` takes an io row and `PropPt` of the io type. The machine has
    `PtAt` from full rows (`Oracle.isProof`, mismatch 6); `TcSem.of_pt` is the rule, in typed
    mode too (the other member of the type is then the point as well).
16. Reduction rows are conditional (`RedSem` excludes the point), the unconditional comparison
    `convUM` claims equality at the point too. So `convUM` does not reduce: it INFERS both
    sides (`SameAt` to a λ-closure, or a type value) and goes back to the typed comparison,
    which may reduce.
17. `DefEq.structEta_sound` takes a `Rules.Red` derivation of the stuck side's type reduction.
    DONE with the adapter of mismatch 1 (`setaRule_sound`): the stuck side is inferred at the
    FULL grade (`InferAt.toIO`), its type value must be `neverPi`, `InferSemIO.red` moves the
    row to the reduct and the lemma is applied with `Red.refl`. Parameters and fields are
    compared UNTYPED (`convArgs`; a λ field goes through `convUM`); the fully applied
    constructor only. `DefEq.unitLike_sound` (same adapter; in typed mode it needs only
    `UnitLikeSem` of the common type, from `UnitLike.struct_sound`/`pi_sound`, a walk of the
    constructor's telescope) and `RecEtaSound`: not attempted, S6 and S8 answer `false`.

Missing from L1's conversion (each answers `false` or is skipped; sound, incomplete):
`reduce_nat` on open terms and all budgeted probes, the flag `TY`, `same_closure`, `pos`/`neg`,
the union-find. S6, the partial S7 and S8 are in (unit 6, below).

Stage 2, unit 5 (done for the memo-free machine; `NM/Core.lean`, 174 lines):

- `checkRecord env k n cv value isThm : Bool` = `headerB` (fresh name, distinct level
  parameters, type closed, `fvar`-free, level parameters declared, constants resolve,
  `litShapeOk`, not reserved, not a certified operation) ∧ `valueB` ∧ `engineRecord … = some
  true`. `engineRecord`: `T = eval type`; `inferM T` must be a type value whose `whnfM` is a
  sort `u`; a theorem needs `Level.isEquiv u 0`; `v = eval value`; `checkValM v T`.
- `checkRecord_sound : OffBase env m.M → checkRecord env k n cv value isThm = true →
  HeaderGuards env cv ∧ ValueGuards env cv value ∧ ValueRows m.M cv value ∧ (isThm = true →
  PropRows m.M cv)` (`RulesInputs` from `rulesInputsS_of`).
- `nmCore V : Core V` with `St := Unit`, `Inv := True`, `Run env _ cv value isThm _ := ∃ k n,
  checkRecord env k n cv value isThm = true`.
- **`nm_model : CRun (nmCore V) pins Env.empty () ds env' st' → Nonempty (EnvModel V (streamEnv
  ds)) ∧ ∀ c ∈ (streamEnv ds).consts, c.toConstantVal.type = .const falseName [] → False`**,
  axioms `propext`, `Classical.choice`, `Quot.sound`.
- Mismatch 11 resolved without touching `NM/Sem.lean`: `MachineSound`/`AcceptsRec`/
  `rows_of_accepts` are NOT instantiated (they ask a type value for the record's value); the
  composition is redone in `checkRecord_sound` from the one row `checkTop_sound : ∀ φ d, ChkSem
  m.M φ d value T.rb`, straight into `Core.sound`. `MachineSound` is now dead code of the
  first design and can go when `Sem.lean` is next edited.
- Smoke test (not committed; `#eval`, the definitions are computable): `engineRecord` accepts
  `∀ P : Prop, P → P` with `fun P h => h`, rejects `fun P h => P`, accepts a value at a type
  with a β-redex, an η-expanded value, and `∀ Q, Q (fun x => x) → Q (fun y => (fun z => z) y)`
  with `fun Q h => h` (typed λ comparison under a variable-headed spine) at `k = 8, n = 200`.

Stage 2, unit 6 (completeness of the memo-free machine; `NM/Proj` rows, `NM/Unit`, `NM/ConvEta`):

- The guard rows: mismatch 10 above (`guardRows_fn`); `inferM` types a projection out of a
  structure that may be a proposition.
- S8, unit-like η (`unitRule`, `unitLikeM_sound`). Typed mode: `unitLikeM T` alone
  (`DefEqExpand.of_unit`: two members of a unit-like type are equal; the claim of the typed
  comparison IS `UnitLikeSem` applied). Untyped: `ta = infer(a)` a type value, `unitLikeM ta`,
  then `b` CHECKED against `ta` (`DefEqSemU.of_typed`). `DefEq.unitLike_sound` (io rows,
  `Rules.Red`, `ioNeutral`) is NOT used; `UnitLike.pi_sound`, `UnitLike.struct_sound`,
  `UnitFields.cons_sound` are. A field that is a proposition: `UnitLike.of_prop` from full rows
  (`propTypeM`), in place of `UnitFields.prop_sound`'s `PropPt`.
- S6, recursor η, and S7 on a partially applied constructor: ONE rule, `extMore`. If either
  side is a recursor applied to at most `majorIdx` arguments or a constructor short of its
  fields: at a type whose `whnf` is a `∀`, `extRule` (both sides applied to one fresh variable,
  compared at the codomain); with no type, `convUM` (infer one side, check the other, come back
  typed). The recursor then fires on the variable through ι's structure-η or K rescue, the
  constructor reaches its fields and `setaRule`. `RecEtaSound.lean` (`RecEtaTele`, which builds
  `.lam dom (e.abstract1 d)`; a value cannot be abstracted) is NOT used: no new model lemma,
  the soundness is `extRule_sound` (`DefEqExpand.step_sound`).
- `NM_NATOPEN` (L6). The first half is in: a CLOSED side is computed alone, whatever the
  other side is (`natStep env wh v := if vd v = 0 then reduce_nat v`; before: both sides
  closed). Soundness needed nothing: `reduceNat_sound` never assumed closedness (the operands
  reduce to literals, `Red.natSucc_sound`/`Red.natOp_sound`). The second half, an OPEN side
  read against a numeral under the 256-step budget (`reduce_nat_probe`), is NOT in, and not
  for lack of a model lemma (the same `reduceNat_sound` covers it): "budget out → no" turns a
  failure of the probe's `whnf` into a verdict. The memo-free L1 has one failure signal,
  `none`, shared by errors and by exhaustion of the termination fuel; a rule that maps `none`
  to "no" makes the machine's answer non-monotone in the fuel, and "the Pancake run at clock
  `c` is matched by L1 at fuel `c`" (section 5) is then false. Without the budget the rule
  must not be added: con-leche's fixture `reducenat_guard` (`x + 2147483647 + 1 = Nat.succ (x
  + 2147483647)`) grinds the literal down unarily. Needed: the probe counter `burn` as L1
  state with a result type that separates `probe_out` from `ERR` (stage 3, section 15); no
  algorithm change.
- Replay of con-leche's e2e fixtures through `checkRecord` (theorem and definition records;
  the other kinds are installed unchecked): see `NM/Smoke.lean`.

**Next** (after unit 6: guard rows, S6/S8/partial S7, the io grade, closed-side `Nat`
acceleration and `NM/Smoke.lean` are done): (1) the memo tables and union-find as L1 state,
planned in section 15, which also unblocks the budgeted probes; (2) `is_proof` at the cheap
grade (mismatch 6); (3) L2.

(Unit 5's own starting note, kept:) **unit 5 (record driver)**: `checkRecord` over `machineOracle`, front-door guards
(PROTOTYPE-SPEC B.3), `checkTop_sound` for the value, `nm_ensureSort_sound` for the declared
type, `AcceptsRec`/`rows_of_accepts` restated with one `CheckTop` row (mismatch 11),
`nmCore`, `nm_model`. Then S7/S8 through `moreRule`, the guard rows (mismatch 10), the cheap
grade (mismatch 9).

(Unit 4's own starting note, kept:) **unit 4 (conversion)**, against `oracleAt`: define `convM O env k` over the oracle `O`
of the level below (`whnfM O env k`, `inferM O env k`, `O.conv` for recursive calls at lower
fuel or its own fuel recursion), prove `∀ k O, (∀ d, O.Sound m d) → ∀ d, ConvFn m d (convM O
env k)`, and `oracleAt_sound` closes the knot. It should start with: identity and
sorts/levels, Π congruence (`DefEq.forallE_sound`, binder opened at `fresh (max vd)`, row
moved by `ConvAt.mono`), spine congruence, lazy δ (`deltaStep_sound`), then typed λ
congruence/η, where `ChkAt` of both sides at one Π (from `checkM`) is the natural premise of
`ext_at_pi`. Before unit 4 or inside it: the rows of the projection guard (mismatch 10).
Unit 5 (driver, `nm_model`) after.

**Stated only:** nothing in Lean. Sections 4 (items 3, 6, 7), 6 and 7 of this note are plans.

**Differences from SEMANTICS.md and PROTOTYPE-SPEC.md**

- `Core.run` is the relation `Core.Run` (fuel).
- A dropped frame slot is the value `dummy`, as in the prototype (id 0), not an option; frames
  are lists with trailing `dummy` slots removed.
- `eval`'s strict branch builds the spine with `mkApp` on the evaluated head and arguments
  instead of going through `force_app`/`apply_all`. Same result, since the head is neither a
  λ-closure nor a thunk; it makes `eval` structurally recursive and total.
- `eval` on a `proj` node whose subject fails returns `none`; on an `fvar` node `none`.
- `clip` (the final AND with `2^rng − 1`) is applied at every composite node, `proj`
  included. If the prototype does not clip at `proj`, the two masks keep the same indices
  there; say so if the code differs elsewhere.
- `Whnf0` decides "the projection head is stuck" from the projection step's outcome, not from
  `hp != h`. The final machine follows the prototype.
- PO-34 and mask exactness are not proof obligations (section 4, item 4). PO-4 is
  `nmask_sound` plus `Covers`.
- `Whnf.lean`'s functions are `applyAllM`, `whnfCoreM`, `whnfM` (the pilot `Whnf0` keeps the
  unsuffixed names). ι's result type is `Option (Option _)`: error / stuck / reduct.
- **No change to the algorithm was forced by stage 1.** Two are anticipated and need the
  prototype's attention before M8: `subst` (problem 1) and the placement of `V_LAMTY`
  (problem 2).

## 10. The oracle: the contract between weak-head reduction and units 3–4

**Unit 3 changed the contract**: the field `inferFull` (and its row) is replaced by `check :
Val → Val → Option Bool` with `a.GoodAt env d → A.GoodAt env d → O.check a A = some true →
ChkAt m.M d a.rb A.rb` (section 13), and the knot below is implemented (`NM/Knot.lean`:
`stepOracle`, `oracleAt`, `oracleAt_sound`); the text below is the contract as unit 2 left it.

`NM/Oracle.lean`. Weak-head reduction is a function of an `Oracle` and proved for every
oracle satisfying `Oracle.Sound m`:

```lean
structure Oracle where
  conv : Val → Val → Option Bool          -- conv / conv_ty (C2, C3, C4, K's type comparison)
  inferFull : Val → Option Val            -- infer_val_full (C3)
  inferIO : Val → Option Val              -- infer_val (the two rescues)
  isProof : Val → Option Bool             -- is_proof (K)
  case3 : Bool → Name → List Level → Option Bool   -- iota_case3 isk induct cmp_lvls
  majorIsProof : Name → Val → Option Bool -- major_is_proof (control only, no claim)

structure Oracle.Sound (O : Oracle) (m : EnvModel V env) : Prop where
  -- Oracle.Sound O m d: every claim at ONE depth d, of values in scope at d (section 11)
  conv      : a.GoodAt env d → b.GoodAt env d → O.conv a b = some true → ConvAt m.M d a.rb b.rb
  inferFull : v.GoodAt env d → O.inferFull v = some t → InferAt m.M d v.rb t.rb ∧ t.GoodAt env d
  inferIO   : v.GoodAt env d → O.inferIO v = some t → InferIOAt m.M d v.rb t.rb ∧ t.GoodAt env d
  isProof   : v.GoodAt env d → O.isProof v = some true → PtAt m.M d v.rb
  case3     : env.find? cj = some (.ctorInfo cvj cnP cnF T) → O.case3 isK T us = some false →
              ∀ φ, IotaCaseSem env m.M φ isK cvj us false
```

`none` is an error and propagates; `Val.GoodAt env d v` is `Val.Good env v` and `v.Below d`; `XAt M d …` is the row `X` at the one
depth `d` (`InferIOAt M d e t := ∀ φ, InferSemIO M φ d e t`);
`PtAt M d e := ∀ φ, Frame d e → ∀ σ, FvarsOk M φ σ e → WellDenoted M φ σ ρ₀ e → eval M φ σ ρ₀
e = pt`.

**Tying the knot.** The oracle is a plain record of functions and `whnfM O env n` has its own
fuel `n`, so no mutual definition across modules is needed:

```lean
def oracleAt : Nat → Oracle            -- fuel k: built from inferAt k, convAt k
def whnfAt (k : Nat) := whnfM (oracleAt k) env (k + 1)    -- any fuel of its own will do
-- inferAt (k+1), convAt (k+1) call whnfAt k and inferAt k, convAt k; oracleAt 0 answers none
theorem oracleAt_sound : ∀ k, (oracleAt k).Sound m
-- induction on k: step = (unit 3/4 rows, given RedFn m (whnfAt k)) ∘ (whnf_sound at oracleAt k)
```

How each field is discharged:

- `conv`: unit 4's verdict row, unchanged.
- `inferFull`: unit 3's membership row on VALUES (`infer_val_full`), not on nodes: the
  subject is `v.rb`.
- `inferIO`: either the io row of cheap inference, or `inferFull`'s row through
  `IORelN.of_mem`.
- `isProof`: `PtAt.of_full` (full rows of the subject and of its type, and the type's type
  reducing to a sort that is zero at every valuation), or `PtAt.of_io` where a `PropPt` of
  the io type is at hand (mismatch 6 of section 9: con-leche's own `prop_pt_io` needs
  derivations).
- `case3`: `false` only where (a) `isK`, or the family's record says never zero at this
  level count: `iotaNoCert_sem` (`FormerSound.lean:126`); (b) `formerNeverZero cvT us`:
  `IotaCase.never_sound`; (c) the walk of the family's type to its sort
  (`former_sort_walk`): `IotaCase.walk_sound`, whose premise `FormerSortSem` is `whnf` rows
  under fresh variables (`FormerSort.sort_sound`, `pi_sound`). (a) and (b) are pure and are
  `case3Static` with `case3Static_sound` (`NM/OracleKit.lean`); (c) needs `fresh`/`vd` (M3) and `whnf_sound`.
- `majorIsProof`: no obligation.

What units 3 and 4 get from unit 2: `whnf_sound`, `whnfCore_sound'`, `applyAll_sound`
(values in, `RedRow` between readbacks and `Val.Good` out), `deltaStep_sound` and
`unfoldable` for lazy δ, `Val.spine?_good`, `eval_good`/`evalTrim_good`, `certWalk` as the
model of a telescope walk on values (`pi_dom` is `eval ty ⟨inst, slots⟩`, `pi_cod(ct, a)` is
`eval b (trimFor b ⟨inst, a :: slots⟩)`, with `clos_forallE` and `clos_cons` for the
readbacks).

## 11. Depths: rows hold from the frame's depth only (found at the end of unit 2; applied to it)

**Finding.** Every row of `Sem.lean` and every field of `Oracle.Sound` is quantified over ALL
depths `d` (`∀ φ d, InferSemFull M φ d e t`). Membership rows produced under a binder cannot
be proved in that form. con-leche's binder rules fix the opened variable's level to the
row's depth:

```lean
Infer.forallE_sound : InferSemFull M φ d ty s → RedSem M φ d s (.sort u) →
  InferSemFull M φ (d+1) (body.instantiate1 (.fvar d ty)) bs → … →
  InferSemFull M φ d (.forallE ty body) (.sort (.imax u v))
Infer.lam_sound : … → InferSemFull M φ (d+1) (body.instantiate1 (.fvar d ty)) bt →
  InferSemFull M φ d (.lam ty body) (.forallE ty (bt.abstract1 d))
```

The machine opens a binder with `fresh(vd(f), dom)`: ONE level `l = vd(f)`. So it obtains the
conclusion at depth `l`, and at every `d ≥ l` by weakening (`Frame l e` is known to the
machine, frames are monotone in `d`), but not at `d < l`, where `Frame d e` can still hold
(a frame slot the node does not use, kept by an over-approximating mask). Proving it there
needs a renaming lemma for free-variable levels on the motives, which con-leche does not have
(MODEL-ROUTE §4: no depth-shift lemma).

**Consequence.** The claim of a value is "at every depth at which the value is in scope":

```lean
def Val.Below (d : Nat) : Val → Prop      -- hereditary, like Val.Res; monotone in d
  | .var l ty => l < d ∧ ty.Below l       -- matches WScoped d (.fvar l ty)
  | .lam _ _ _ slots | .pi _ _ _ slots | .thunk _ _ slots => every slot Below d (dummy: True)
  | .app h args => h.Below d ∧ every arg Below d | .proj _ _ v => v.Below d | _ => True
-- rows: ∀ φ d, v.Below d → RedSem m.M φ d v.rb r.rb   (and r.Below d)
--       ∀ φ d, v.Below d → InferSemFull m.M φ d v.rb t.rb   (and t.Below d)
--       ∀ φ d, a.Below d → b.Below d → DefEqSem m.M φ d a.rb b.rb
```

`vd v` is the least such `d`; `fresh` at `vd(f)` then gives exactly the premise of the binder
rules at `d = vd(f)`, and `Below` gives `Frame`. Top-level terms are closed (`Below 0`), so
`rows_of_accepts` and `core_model` are unaffected: they use rows of closed terms, which hold at
every depth. V_LAMTY reads back as `.forallE dom.rb ((rb t).abstract1 l)` with `l` the level
of the canonical variable.

**Applied to unit 2 (done).** Nothing in its proofs depended on the quantifier: every use of
an oracle row in `Iota`, `Rescue`, `Lit`, `Whnf` is at the same `(φ, d)` as the conclusion.

1. `NM/Below.lean`: `Val.Below`, `Belows`, monotone (`Val.Below.mono`), kept by `eval`
   (`eval_below`, `evalTrim_below`, `evalHeadArgs_below`), `mkApp`, `headArgs`, β, ζ, proj;
   a δ body is `Below` every depth (`deltaBody_below`).
2. `Val.GoodAt env d v` = `Val.Good env v` + `v.Below d`; `Goods env d`; the rows at a depth
   `RedAt`, `RedAtU`, `ConvAt`, `InferAt`, `InferIOAt`, `PtAt`; `Oracle.Sound O m d`; every
   theorem of unit 2 is stated at a fixed `d` and returns `GoodAt env d`:
   `whnf_sound : O.Sound m d → v.GoodAt env d → whnfM O env n v = some r →
   RedAt m.M d v.rb r.rb ∧ r.GoodAt env d`.
3. The `∀ d` rows of `MachineSound` (`Sem.lean`) are untouched: they are for top-level entries,
   whose values are closed, hence `Below` every depth.

**Left for unit 3.** `vd` and `fresh` (`NM/Canon.lean`, M3) with `v.Below (vd v)`; the opened
variable `Val.var l dom` is `Below (l+1)` when `dom.Below l`; the binder rules then take the
body's row at depth `l+1` from an oracle sound at `l+1` and conclude at `l`, and weaken to any
`d ≥ l` only where a caller needs it (weakening a row in `d` needs `Frame` monotone plus
`Below`, since `RedSem`'s premise is `Frame d e`). The knot (section 10) is therefore tied by
fuel level AND for all depths at once: `∀ d, (oracleAt k).Sound m d`.

## 12. Depths and caches: every row kind is monotone in the depth (unit 3)

**Question.** Rows are stated at one depth `d`. A cached row produced at depth `d1` and
consulted at `d2 ≥ d1` for the same values (which are `Below d1`) needs either a
depth-monotonicity lemma or the depth in the cache key.

**Answer: all row kinds are monotone, no depth in any key.** Proved in `NM/Depth.lean`, from
the definitions of con-leche's motives alone (no new model lemma, no renaming of levels):

```lean
theorem RedAt.mono     : RedAt M l e e'   → WScoped l e → l ≤ d → RedAt M d e e'      -- also RedAtU
theorem ConvAt.mono    : ConvAt M l a b   → WScoped l a → WScoped l b → l ≤ d → ConvAt M d a b
theorem InferAt.mono   : InferAt M l e t  → WScoped l e → l ≤ d → InferAt M d e t
theorem InferIOAt.mono : InferIOAt M l e t → WScoped l e → l ≤ d → InferIOAt M d e t
theorem PtAt.mono      : PtAt M l e       → WScoped l e → l ≤ d → PtAt M d e
theorem Val.Below.wscoped : v.Below d → Expr.WScoped d v.rb
```

Why: `RedSem`, `DefEqSem`, `InferSemFull`, `InferSemIO` and `PropPt` read the depth ONLY through
the premise `Frame d subject` and the conclusion `Frame d result`; the part quantified over
valuations `σ` does not mention `d`. `Frame d e` is `WScoped d e ∧ looseBVarsBounded 0 e ∧
LeavesBounded e`, the last two do not mention `d`, and `WScoped` is monotone
(`Expr.WScoped.mono`). So a row at `l` gives the row at `d ≥ l` as soon as the SUBJECT(S) are
`WScoped l`, which is `Val.Below l` of the value(s) (`Val.Below.wscoped`).

Consequences:

- A cache entry keyed by values only (`wcc`, `w`, `red`, `unf`, `ty`, `tyt`, `pos`, class
  flags) is sound at every depth above the one it was produced at: a row produced at `d1`,
  whose key values are `Below d1`, holds at every `d2 ≥ d1`. The prototype's
  context-independent caches can be kept as designed.
- A consultation at `d2 < d1` (the same value met again under FEWER binders; possible, since
  values are shared) is covered when the entry is stored at `l = max vd(keys)`: the operations
  are functions of the values and are proved at every depth at which their inputs are in scope
  (`whnf_sound`, `inferM_sound` hold at `l`), so the entry's row holds at `l`, hence at every
  depth at which the keys can occur. The invariant of a table is therefore "the row holds at
  `max vd(keys)`", and no depth is stored.
- Downward: a row at `d` restricted to `l ≤ d` needs the RESULT to be `WScoped l` too. That is
  `GoodAt l` of the result value, which every operation proves when run on inputs `GoodAt l`
  (`whnf_sound` at `l`), so in practice the row is simply re-derived at `l = vd` of the key.
  Not needed for cache soundness.
- NOT monotone downward in general, and no lemma moves a row to a depth at which the subject
  is not in scope (no renaming of levels in con-leche; MODEL-ROUTE §4). Negative entries
  (`neg`) carry no claim.
- **What made this provable: `Val.Below` now includes "closure nodes carry no `fvar`"**
  (`(Expr.lam ty b).hasFvar = false` etc.). Without it a closure's readback could contain a
  free variable of any level and `Below d → WScoped d` would be false. The fact comes from
  `EnvWF` (stored types, values, rule right-hand sides, nested pins, projection bodies are
  `fvar`-free), from the literal data, and from the front door's `hasFvar` guard; `eval`, β, ζ,
  δ, ι keep it (subterms). The flat layer needs no run-time check.

## 13. Inference as proved (unit 3): type values, checking, no `subst`

**Inference is on values.** `eval` is lazy, so a node under a frame is a value (a thunk for an
application or a `let`, a closure for a binder) and `infer(n, env)` of the prototype is
`inferM` of that value; the `tyt` memo keyed by `(frame, node)` is a memo on thunk and closure
values. One function, by the shape of the value (`inferStep`):

| value | rule | con-leche lemma |
|---|---|---|
| `sort u` | `sort (succ u)` | `Infer.sort_sound` |
| literal | `Nat`/`String`/`ByteArray`, gated on the stored-ness tests | `natLit_sound`, `strLit_sound`, `byteLit_sound` |
| `const c us` | stored type under the instance; level count checked | `Infer.const_sound` |
| `var l ty` | `ty` | `Infer.fvar_sound` |
| `pi` closure | domain typed, its type reduces to a sort; body under `fresh (vds slots) dom` typed, its type reduces to a sort; `sort (imax u w)` | `Infer.forallE_sound` at depth `vds slots`, then `InferAt.mono` |
| `lam` closure | domain as above; body under the fresh variable typed, type DISCARDED; result `lamTy` of the closure | `GradedSem.lam` at `vds slots`, then `SameAt.mono` |
| `app h args`, thunk over an application | type of the head, then `walkM` along the argument VALUES | `Infer.app_chk`, `SameSem.beta` |
| thunk over `let` | value typed (and checked against the declared type, which is a sort's member); body typed with the VALUE bound | `SameSem.zeta` |
| `proj s i subj` | subject's type reduces to `s us params`; guard; the stored field type under `params, subj` | `Infer.proj_soundFull` |

**Type values.** `TVal = val t | lamTy ty b inst slots`. `lamTy` is the prototype's `V_LAMTY`
but it is NOT a value: it never enters a frame, a spine or a variable's type, and it has no
readback. Its claim about a subject `e` is `SameAt`: `e` is graded and has the value of the
(checked) closure, the point included. This is what problem 2 of section 7 proposed. It is
consumed in exactly two places:

1. **Applied** (`walkM`, the `lamTy` case; a β-redex in a term, e.g. `(fun x => b) a`): the
   argument is checked against the λ's domain, the body is evaluated with the ARGUMENT bound
   and typed (`inf body`); the result is that type value. This is section 8.1's variant B.
   **There is no `subst` on values anywhere in L1**, so problem 1 of section 7 does not arise.
   (SUPERSEDED by section 17.1: the body is typed once under the canonical variable and the
   argument is substituted in its type value; variant A, proved.)
   The row is `SameSem.beta` (β without the point condition, because the argument is known to
   lie in the domain) and the transport of the body's claim along it.
2. **Checked against a type** (`checkLam`; an argument position, a `let` type, the top-level
   value): the type reduces to a Π, the domains convert, and the λ's body under a fresh
   variable at level `lamLevel = max (vd a) (vd A) (vds slots)` is typed again and checked
   (recursively) against the Π's codomain under the same variable. Row: `ChkSem.lam`. No Π is
   built for the λ, no codomain value exists, `abstract1` appears nowhere.

Costs relative to the prototype, to be measured there: a λ body is typed once when the λ is
typed and once more when it is checked against a Π or applied (the prototype's `vm[w].w`
shares the first with the second when the variable is the canonical one: an L2 memo on
`(body frame)` recovers that, since `lamLevel` equals `vds slots` whenever the Π does not
reach deeper than the λ).

**Checking** (`ChkAt M d e A`: wherever `A` is a graded type, `e` is graded and lies in it) is
the premise the application rule and C3 need of an argument, in place of "infer, then
convert". `checkM a Ta A` takes the inferred type value: `val ta` → `O.conv ta A`
(`ChkSem.of_infer`); `lamTy` → `checkLam`.

**Depths.** No function takes a depth. A binder is opened at `fresh (vd …)`. The claim of
every function is proved for all depths at once ("at every `d` at which the arguments are
`GoodAt`"), the body's claim is used at `l + 1`, the rule concludes at `l`, and
`InferAt.mono`/`SameAt.mono`/`ChkAt.mono` move the conclusion to the caller's depth. The
induction is on fuel, with `∀ d` inside (`infer_check_sound`), and the oracle is sound at
every depth (`oracleAt_sound`).

**The knot** (`NM/Knot.lean`). `stepOracle O env cv n`: `conv := cv`, `check := checkValM`
(infer, then `checkM`), `inferIO := inferValM` (the full type where it is a value; an error at
a λ-closure, which is never a major of a rescue on a well-typed term), `isProof := isProofM`
(full rows of the subject and of its type, sort `isAlwaysZero`; `false` at a λ-closure),
`case3 := case3M` (`case3Static`, then `formerSortM` at a family whose stored type hides its
sort), `majorIsProof := majorIsProofM`. `oracleAt env cv : Nat → Oracle` with `cv k O` the
conversion at level `k` over the oracle `O` of the level below; `oracleAt_sound` needs of it
exactly `∀ k O, (∀ d, O.Sound m d) → ∀ d, ConvFn m d (cv k O)`.

### Changes fed back to the prototype (8.3)

1. `V_LAMTY` is not a value and `pi_cod(V_LAMTY, x)` for `x` not the canonical variable is
   "type the body with `x` bound" (8.1 B); `subst` is deleted.
2. `conv_ty(V_LAMTY w, T)`: `T` must reduce to a `V_PI`; compare domains; compare
   `infer(body of w under x)` with `pi_cod(T, x)` at ONE fresh variable `x` whose level is at
   least `vd` of both sides and of the subject.
3. ι's C3 is `check_arg(field, domain)` (so a λ field, e.g. `Acc.intro`'s, is certified by
   the λ-against-Π check), not "infer then conv".
4. Two grades. `infer_val` (cheap) as proved (`inferIOM`; mismatch 9): `SORT`, literals,
   `CONST`, `VAR` as specified; `LAM` → no type value (`ERR`; `V_LAMTY` does not exist);
   `PI` → both sorts by `sort_of(infer_val(·))`; `PROJ` → `tp = infer_val(subj)`, `tp` must
   not be Pi-like before `whnf` (else `ERR`), then `infer_proj` with the guard's rows typed
   by `infer_val`; `APP`/`THUNK` with spine `h; a1..ak`: `h` a constant, variable,
   projection, sort or literal → `tel_apply(infer_val(h), args)` where each step is
   `pi_of(t)`; `h` a `V_LAM` or a `let` thunk → `infer_val(whnf_core(v, cheap))`; any other
   head → `ERR`. `pi_of(t)` = `t` if `tag(t) = V_PI`, else `whnf(t)` if `t` is not Pi-like
   (a thunk over an application or `let`, a spine with arguments, any non-thunk non-`V_PI`
   tag), else `ERR`; `sort_of(t)` = the level of `whnf(t)` if `t` is not Pi-like and the
   result is a sort, else `ERR`. `infer(n, env, full=false)` on a LAM node under a spine is
   therefore "β first", not `V_LAMTY` + `pi_cod`.
5. `is_proof` is backed by FULL rows of the subject and of its type (as section 9 mismatch 6
   asked) and answers `false` at a λ-closure.
6. The closure nodes of every value are `fvar`-free (`Val.Below`); the front door's `hasFvar`
   guard and `EnvWF` give it, no run-time check.
7. `former_sort_walk` opens at `fresh (vd w)` as specified; the projection guard's row walk
   opens binder number `j` of the constructor's telescope (parameters included, from `0`) at
   the variable of LEVEL `j`, never reduces the telescope (`tag = V_PI` as it stands, else
   `ERR`), decides "the codomain mentions the bound variable" by exact occurrence in the
   codomain node (bit 0 of the mask only if masks are exact there), and each row's type
   (`infer_val_full(d)`) must not be Pi-like before `whnf` (mismatch 10).
8. The record driver checks the value against the declared type (`checkValM`), it does not
   infer it (mismatch 11).

## 14. Conversion as proved (unit 4)

**Signature.** `convT n a b A : Option Bool` with `A : Option Val` the type both sides are
known to lie in, or `none`. `convM O env k a b = convT O env k a b none` is the oracle's field.
Only `some true` has a claim. `none` (error, out of fuel) PROPAGATES through every sub-attempt
(`andThen`, `orElse`): the same-head attempt of lazy δ, the head comparison, λ-η; only `some
false` falls through to the next rule. This is the prototype's `ERR` behaviour.

**Claims.** Untyped: `DefEqSem` (placed, graded, neither the point ⇒ equal). Typed at `T`:
`DefEqExpandSem` (`T` a graded type holding both graded sides ⇒ equal, the point included).
An untyped verdict is a typed one (`TcSem.of_conv`); the converse is false, so a verdict
obtained at a type may be reused only at that type (matters for `pos`: the key needs the type
or a bit, as `ST` did).

**Order of one query** (`convT (n+1)`): identity; `O.isProof a` on the UNREDUCED left side
(`none` propagates; in typed mode too, there is no `TY` flag); cheap `whnf_core` of both;
`lazyM`. One round of `lazyM` (`lazyStep`): identity; sort/sort `Level.isEquiv`; `∀`/`∀`
`convPi`; λ/λ `lamRule`; literal/literal `false`; `natRule` (literal `0` vs `Nat.zero`,
literal `k+1` vs `Nat.succ x` → `conv (lit k) x`); `reduceNat` of the left side if it is closed
(`vd = 0`), else of the right side if it is closed, then cheap `whnf_core` and loop; `deltaPhase`.

`deltaPhase`: neither unfoldable → `stuckStep`. One unfoldable → `oneSided` of the other
(a string literal against `String.ofList x`, where `ofListOn`: its constructor form, full
`whnf_core`; projection-headed: full `whnf_core`; if it moved, loop with it), else unfold. Both: greater
rank unfolds (`rankGt`, an abbreviation is above every height); equal rank: if same constant
and regular, `appRule` first (`true` answers, `false` falls through, `none` propagates), then
unfold BOTH and loop. `unfoldM` = δ, `apply_all`, cheap `whnf_core`.

`stuckStep`: `headOk a b` (S1 same constant with `isEquivList` levels, S2 same projection with
`conv` of the subjects, untyped); full `whnf_core` of both, and if either moved `convT a₂ b₂
A` (S3); `appRule` (S4); `etaRule` (S5: exactly one side a λ-closure, the other an
application, constant, variable or projection → `lamRule`); `moreStep` (`extMore`: S6 and the
partial S7 as extensionality; S7 `setaRule a b`, then `setaRule b a`; S8 `unitRule`).

**Π congruence** (`convPi`): `cv dom₁ dom₂ none`; `x = fresh (max (vds slots₁) (vds slots₂))
dom₂`; `cv cod₁[x] cod₂[x] none`. `DefEq.forallE_sound` at that level, then `ConvAt.mono`.

**Typed λ-congruence and λ-η: one rule** (`extRule`, used by `lamRule` when `A = some T`):

```
w = whnf(T); need V_PI (else ERR); dom = pi_dom(w)
x = fresh(max(vd a, vd b, vd T), dom)
return conv_t(apply_all(a, [x]), apply_all(b, [x]), some(pi_cod(w, x)))
```

No domain of a λ is compared, nothing is inferred, the neutral side is not inspected. For a
λ-closure `apply_all` is β (the body under `x`), for a neutral it is the spine extended by
`x`. Proof: `DefEqExpand.redTy` (the type's reduction), `DefEqExpand.step_sound`,
`DefEqExpand.redL` twice (the two `apply_all` rows; a row that is void at the point is enough
because both sides are members of one type).

**Where the type comes from: same-head spines** (`appRule`, `spineT`). `headOk h h'`, then
`inferM h`; if it is a type VALUE `t` (constant: the stored type under the instance; variable:
its type; projection: its inferred type), walk LEFT TO RIGHT:

```
spine(t, a::as, b::bs): w = whnf(t)
   w is V_PI:  need conv_t(a, b, some(pi_dom(w)));  spine(pi_cod(w, a), as, bs)
   else:       the remaining pairs untyped (conv_t(a_i, b_i, none))
```

and all pairs untyped when the head has no type value. Premises of the spine congruence, as
proved (`SpSem`): NOTHING is assumed of the arguments. Where the two spines are graded and not
the point (the untyped claim's own premises), every prefix is graded and not the point, the
prefixes are equal and lie in `t` (from the head's full row); `t`'s reduct is a `∀`, so the
application clauses (`AppliesTo.mem`, `mem_piSet_of_mem_piV`) put BOTH next arguments in its
domain — that is the membership the typed claim of the pair needs — and the pair's equality
gives the next prefixes equal and in the codomain under the first argument. So the "upgraded
pair" of SEMANTICS §3.4 is not an input: membership in the domain is derived inside the
conditional claim. `DefEq.app_sound` is used only for the untyped tail.

**Untyped comparison meeting a λ** (`lamRule` with `A = none` → `convUM`): `inferM a`,
`inferM b` (errors propagate):

- `a` has a type value `t`: `checkM b Tb t`, then `convT a b (some t)`;
- `a` is a λ-closure, `b` has a type value `t`: `checkM a Ta t`, then `convT a b (some t)`;
- both are (unconditionally equal to) λ-closures: `conv dom₁ dom₂`, `x = fresh (max vds) dom₂`,
  `convUM body₁[x] body₂[x]` (`DefEqLams.outer_sound`).

Reached from: ι's C2/C4 parameter and index comparisons, `conv` of two λ-headed things with
no spine around them. Everything under a constant-, variable- or projection-headed spine is
typed and never comes here.

**Depths.** As in section 13: every rule that opens a binder computes its level from `vd`,
proves at that level, and moves the claim up by `ConvAt.mono`/`TcAt.mono`/`EqUAt.mono`.

### Changes fed back to the prototype (8.4)

1. `conv_t(a, b, fl)` becomes `conv_t(a, b, A)`, `A` an optional type VALUE. `ST` alone is not
   provable (mismatch 14). `conv_ty` and every caller that compares two types pass `none`.
2. `args_conv(a, b)`: `t = infer_val(head)` (L1: full grade; constants and variables are a
   table read), then the walk above: one `whnf` of the telescope type and one `pi_cod` per
   argument. To measure: this replaces `arg_flags`; it could be made lazy (the type is consumed
   only if the pair reaches L3/S5, i.e. a λ on either side), which L1 does not model.
3. `conv_lam` and `try_eta` with a type are ONE rule, `extRule` above. `try_eta`'s inference
   of `o` and both `conv_ty` calls, and `conv_lam`'s domain comparison and body inferences,
   are gone in typed mode.
4. Without a type, λ/λ and η go through `convUM` (above): two full inferences and a check.
   `NM_LAMTY`'s "infer both bodies, compare the types" is replaced by "infer one side, CHECK
   the other against that type" (a λ body may itself be a λ and have no type value).
5. Errors propagate out of the same-head attempt, `headOk`, η: `spf` must not be set by an
   erring attempt, and an `ERR` there is not "no".
6. Proof irrelevance runs in typed mode too and has no `TY` exemption in L1 (the flat layer
   may skip it for types with a lemma "a type is never a proof", or L1 gets the flag).
7. L6 is `reduce_nat` of a closed side (the other side may be open; unit 6); no probe (`reduce_nat_probe`, `args_conv_probe`,
   `NM_ABBREV`): the same-head attempt needs `reg`.
8. S7 as proved (`setaRule`, tried as `(a, b)` then `(b, a)`): `a`'s head is a constructor `c`
   with `nargs(a) = cnp + cnf`; `tb = infer_val_full(b)` must be a type value that is not
   Pi-like BEFORE reduction (`neverPi`, as in 8.2 item 3; else `false`); `w = whnf(tb)` headed
   by a constant `T us'` that is an inductive with a table, `eta`, `tbl.ctor = c`, `nargs(w) =
   np`, `len(us') = nlps(T)`, `lps(c) = lps(T)`, `lvs_eq(us, us')`; parameters then fields by
   `conv_t(·, ·, none)` left to right. Errors of `infer_val_full(b)` propagate. S6,
   S8 and the partially applied constructor: items 10–12.
9. `pos`/`neg`: a typed verdict is valid at that type only; an untyped verdict at every type.
10. S6 (`try_receta`) and the partial case of S7 as proved, one rule tried BEFORE S7: if `a`
    or `b` is headed by a recursor with `nargs ≤ mi` or by a constructor with `nargs < cnp +
    cnf`: with a type `T`: `w = whnf(T)`; not `V_PI` → `false`; else `x = fresh(max(vd a, vd b,
    vd T), pi_dom(w))` and `conv_t(apply_all(a,[x]), apply_all(b,[x]), some(pi_cod(w, x)))`
    (the rule of item 3; it repeats while the codomain is a `∀`, then the recursor's major is
    the variable and ι's rescues fire, or it is stuck and the answer is `false`). With no
    type: the untyped rule of item 4. `try_receta`'s own loop, its `iota(f)` call, the
    `NM_IOTA` type comparison and `tg`/`tf` are gone; `isk`/"one rule of an η family" is not
    tested (the rescues test it).
11. S8 (`try_unit`) as proved. With a type `T`: `unit_like(T, 64)` and nothing else (no
    `TY` exemption needed: the answer is about the type). With no type: `ta = infer_val_full(a)`
    (a λ-closure: `false`), `unit_like(ta, 64)`, then `check_arg(b, ta)` in place of
    `conv_ty(wta, wtb)`.
12. `unit_like(t, fuel)` as proved: `w = whnf(t)`; `V_PI` → codomain under `fresh(vd(w),
    pi_dom(w))`; else head `V_CONST(s, us)` an inductive with a table, `eta`, `len(us) =
    nlps(s) = nlps(ctor)`, `nargs(w) = tbl.np`, the constructor stored; `tele = eval(body,
    frame(inst_mk(lps(ctor), us), reverse(args(w))))` with `body` the constructor's type NODE
    after `np` binders (not `pi_cod` step by step; a constructor type with fewer than `np`
    syntactic binders: `false`); for each of the `nf` fields: `tag(tele) = V_PI` else `false`,
    `d = pi_dom(tele)`, need `is_prop_type(d)` or `unit_like(d, fuel-1)`, `tele = pi_cod(tele,
    fresh(vd(tele), d))`. `is_prop_type(d)`: `s = infer_val_full(d)` is a type value and
    `whnf(s)` is a sort that is zero at every valuation.

## 15. Stage 3 plan: memo tables and union-find as L1 state (the plan; what was proved is section 16)

Goal: replace `St := Unit` in `nmCore` (`NM/Core.lean`) by the machine's tables, with a real
`Inv`, `stable`, `mono`, so that L1 is the function the Pancake program refines INCLUDING its
caches, and so that the exponential cost of the memo-free machine (section 9: `proj_share`
does not finish; fuel 24 to 40 on fixtures the prototype checks in microseconds) disappears.

### 15.1 Shape

Values stay the inductive `Val`; a table is a finite map keyed by values (L2 turns keys into
ids; "the id determines the value" is L2's interning invariant and is not stated here).

```lean
structure St where
  wcc : List (Val × Val)                 -- cheap whnf_core memo
  w   : List (Val × Val)                 -- whnf memo
  red : List (Val × Val)                 -- unfold memo (δ reduct of a constant-headed spine)
  ty  : List (Val × Val)                 -- infer_val, io grade
  tyf : List (Val × TVal)                -- inferM, full grade (the prototype's VF_FULL + tyt)
  pos : List (Val × Val × Option Val)    -- typed positive verdicts, KEYED WITH THEIR TYPE
  neg : List (Val × Val × Option Val)    -- negative verdicts (no claim)
  cls : List (Val × Bool)                -- VF_CLASS: true = proof
  uf  : List (Val × Val × Nat)           -- parent links, each with its scope stamp
  burn : Nat                             -- probe counters (15.6)
```

Every operation becomes `Nat → St → … → Option (α × St)` (fuel, state in, state out); `none`
= error or out of fuel and the caller keeps the state it had (a failed run writes nothing the
caller sees, as `conv_t` step 5 "ERR propagates, nothing recorded").

Invariant: `St.Inv env M st : Prop` is the conjunction of the per-table statements of 15.2.
Each is "for every entry, at `l := max vd` of the entry's key values, the keys are `GoodAt
env l` and the entry's row holds at `l` with `GoodAt env l` results". No depth is stored
(section 12).

### 15.2 Invariant per table

| table | entry | invariant of the entry (`l` = max `vd` of the key values) |
|---|---|---|
| `wcc` | `(v, r)` | `v.GoodAt env l`, `r.GoodAt env l`, `RedAt M l v.rb r.rb` |
| `w` | `(v, r)` | the same |
| `red` | `(v, r)` | the same (the unconditional `RedAtU` is available from `Red.delta_soundU` but nothing needs it) |
| `ty` | `(v, t)` | `v.GoodAt env l`, `t.GoodAt env l`, `InferIOAt M l v.rb t.rb` |
| `tyf` | `(v, T)` | `v.GoodAt env l`, `T.GoodAt env l`, `TClaim M l v.rb T` |
| `pos` | `(a, b, A)` | all three `GoodAt env l`, `TcAt M l a.rb b.rb (A.map rb)` |
| `neg` | any | `True` |
| `cls` | `(v, true)` | `v.GoodAt env l`, `PtAt M l v.rb`; `(v, false)`: `True` |
| `uf` | `(a, p, s)` | 15.4 |
| `burn` | | `True` |

Reading an entry at depth `d`: the caller has `v.GoodAt env d`, so `l ≤ d` (`Val.Below.vd_le`, `NM/Depth.lean`) and the row moves up by
`RedAt.mono`, `InferIOAt.mono`, `TClaim.mono`, `TcAt.mono`, `PtAt.mono`, `GoodAt.mono`.
Writing an entry at depth `d ≥ l`: the operation's soundness theorem is applied at `l`, not at
`d`. For that the theorems must be available at `l` for inputs that are `GoodAt env d` and
have `vd ≤ l`: needs `GoodAt env d → vd v ≤ l → GoodAt env l` (downward on the VALUE, true:
`Below` is the only depth-dependent part of `GoodAt` and is exactly "every variable level
`< d`", which `vd` measures). `Val.Below.at_vd` (`NM/Depth.lean`) is the `Below` half; the wrapper `Val.GoodAt.lower`
is to be added and is syntactic. For `pos`, `A` may have `vd A > max (vd a) (vd b)`: `l`
includes `vd A`, so the entry is read only where `A` is in scope, which is where it is asked.

**Typed verdicts are keyed with their type.** `TcAt M d a b (some A)` is the claim "wherever
both are members of `A`, equal" (ConvKit); it does not imply `TcAt … none` nor `TcAt … (some
A')`. So the key of `pos` is `(a, b, A)` up to symmetry in `(a, b)`. The prototype's `pos`
key is the pair with a mode bit (ST): to be changed to carry the type value id, or the bit
has to be given the reading "at the common inferred type", which L1 does not have. Fed back
as item 15.7(a). Lookup rule: an untyped entry `(a, b, none)` answers every query (`ConvAt.tc`,
ConvKit: the untyped claim gives every typed one);
a typed entry answers only the query with the identical type value.

### 15.3 `stable` and `mono` (retention across declarations)

- `stable : AgreeOn env M M' → Inv env M st → Inv env M' st`. Each row is a `∀ φ, …Sem M φ d
  …` whose terms resolve in `env` (`GoodAt` contains `Val.Res env`, so `Supp env` of the
  readbacks). `NM/Sem.lean` has `RedRow.agree`, `ConvRow.agree`, `EqRow.agree`,
  `InferRow.agree` for the all-depth rows; the `…At` forms are the same proofs at one depth
  (restate, about 10 lines each). New: `InferIOAt.agree`, `TClaim.agree`, `TcAt.agree`,
  `PtAt.agree`: `TcSem`, `ChkSem`, `PropPt` are built from `eval`, `WellDenoted`, `FvarsOk`
  only, all of which have `…_congr_M` under `AgreeOn` given resolution (`eval_congr_M`,
  `WD_congr_M`, `fvarsOk_congr`). Estimate 150 lines.
- `mono : (fresh constants) → Inv env M st → Inv (env.pushDelta L Q) M st`. The rows do not
  mention `env`; only `GoodAt env l` does, through `Val.Res env` and through `Clo`'s reference
  to stored data. `Val.Res.mono` (`NM/Res.lean:144`) and `Ress.mono` exist. To add:
  `Val.GoodAt.push`, `TVal.GoodAt.push` (wrappers).
- What does NOT survive a declaration and must be cleared or excluded: nothing by soundness.
  `find?` on a stored name is stable under `pushDelta` of fresh names, so `red` entries stay
  the δ reducts. Entries that say "stuck" (`wcc`/`w` entry equal to its key) stay TRUE as
  equations but stop being the machine's answer if a later declaration made the head
  reducible; that cannot happen (a name that resolved keeps its record; a name that did not
  resolve is not in a `Res` value). So retention is sound with no flush, and `flush` (`st :=
  init`) is sound trivially (`init_inv`). The flush policy is therefore unconstrained.

### 15.4 Union-find, restricted as SEMANTICS §3.4 requires

`ConvAt`/`TcAt` are not transitive (leaves, grading, the point). The class relation is over
UNCONDITIONAL equations and is consulted only where every member is placed:

- Edge invariant, entry `(a, p, s)` with stamp `s`: `a.GoodAt env s`, `p.GoodAt env s`,
  `EqUAt M s a.rb p.rb` (`DefEqSemU`: equal values at every valuation that frames and places
  both, with no grading premise), and both are GRADED there: `GradedAt M s a.rb`, `GradedAt M
  s p.rb` (InferKit). The stamp is a depth, not a context-trie node: variables are `(level,
  type)` pairs and a row quantifies over every `σ` placing its own leaves, so "a context
  containing every leaf of every member" is "depth ≥ `s`" together with `Below s`.
- Class soundness (`uf_sound`, `NM/Sem.lean:424`, restated at a depth): if `find a = find b`
  along edges with stamps `≤ d`, then `EqUAt M d a.rb b.rb`. Proof: induction on the path;
  transitivity of `DefEqSemU` needs every middle term framed, placed and graded at the
  valuation, which is the edge invariant moved up by `EqUAt.mono`/`GradedAt.mono`; "placed"
  (`FvarsOk` of a middle term at a `σ` that places only `a` and `b`) is the first of
  SEMANTICS' three failures and is why a class with an OPEN member needs more than the stamp:
  the middle term's leaves must be leaves of the query. Two options, to be chosen by
  measurement:
  - (U0, the prototype today, PO-23) union only when `vd a = 0 ∧ vd b = 0`: no leaves at
    all, `s = 0`, the lemma is `uf_sound` as it stands. The prototype measured 2.2 % of
    positive verdicts closed and upgradable.
  - (U1, scoped) allow open members; `find` follows only edges whose stamp is `≤` the query's
    depth AND whose members' leaves are among the variables below the stamp IN THE SAME
    CONTEXT. Levels do not identify a context (two branches reuse level `3` with different
    types), but a variable VALUE is `(level, type value)`, so "same context" is "the variable
    values agree", i.e. `LeavesSub` of readbacks. The checkable form: every edge stores the
    pair's `vd` and the machine consults it only while the binder stack that produced it is
    still open (a stamp = a counter incremented at every `fresh`, popped classes are dropped).
    The invariant then is "every live edge's members are `GoodAt` the current stack", and
    `FvarsOk` of the middle terms follows from the stack's own placement, which the callers
    have (they are under those binders). This needs the conversion claims restated with the
    binder stack as an explicit parameter, which L1 does not have today (rows are context
    free). Cost estimate 600 to 900 lines; do it only if the measurement (63 % of upgradable
    verdicts are open) holds on the new machine.
- Which successes may be unioned (the caller's obligation `UP`): the verdict must upgrade to
  `EqUAt` and both sides must be graded. From ConvKit/Sem: two graded types
  (`eq_of_conv_types`); two graded members of one type that is not a proposition, or any two
  members of one type (`eq_of_conv_sameTy`); argument pairs of a spine that is nowhere the
  point (`args_sameTy`). In L1 terms: a `convT … (some A)` success where both sides were
  CHECKED against `A` (`ChkAt`), and `convU` successes between type values that came out of
  `inferM` (`TVal.val` of a `TClaim`, which is `WellDenotedTy`). A success between arguments
  of a proof-headed spine, or one reached through a reduct of a possible proof, is not
  unioned; it goes to `pos` only.
- Consultation sites: `conv_t` step 2 and `conv_main` step 3 may answer `true` from a class
  only for a query whose own claim is implied by `EqUAt`: every `TcAt`/`ConvAt` query is
  (the unconditional equation is stronger). `same_closure` comparing frame entries by `uf_eq`
  is sound for the same reason provided the closure rule itself is (it is `rb`-congruence:
  equal values slot by slot give equal `eval` of one node, `eval_congr_ρ`; grading of the
  two closures is the callers').

### 15.5 Order of work and the theorem

1. `NM/State.lean`: `St`, lookups, `St.Inv`, `init_inv`, `Inv.stable`, `Inv.mono`, the
   `…At.agree` lemmas, `Val.GoodAt.lower`. No machine change. (400 lines.)
2. State-passing reduction: `whnfCoreM`, `whnfM`, `unfold` thread `St`, read and write `wcc`,
   `w`, `red`. Statement, replacing `RedFn`:
   `RedFnS m d f := ∀ st v r st', St.Inv env m.M st → v.GoodAt env d → f st v = some (r, st')
   → RedAt m.M d v.rb r.rb ∧ r.GoodAt env d ∧ St.Inv env m.M st'`.
   The oracle `O` becomes state-passing too (`O.conv : St → Val → Val → Option (Bool × St)`)
   and `Oracle.Sound` gains the `Inv` in and out. The existing step lemmas (`whnfCoreStep`
   and so on) take their recursive calls as functions with a `RedFn` hypothesis; they are
   reused by instantiating the function at the current state and carrying `Inv` through a
   `bind` lemma: `RedFnS` composed with a pure step gives `RedFnS`. Risk: the steps call
   their arguments several times in sequence, so each step's proof must be re-run in the
   state monad; expect to restate, not reuse, about half of `Whnf*.lean` (1.5k lines).
3. Inference with `ty`, `tyf`, `cls`.
4. Conversion with `pos`, `neg`.
5. `uf` in form U0, then measure for U1.
6. `burn` and the probes (15.6).
7. `nmCore` with `St := NM.St`, `Inv env M st := St.Inv env M st`, `Run env st cv value isThm
   st' := ∃ k n, checkRecordS env k n st cv value isThm = some (true, st')`, and

```lean
theorem checkRecordS_sound (m : EnvModel V env) (hoff : OffBase env m.M)
    (hinv : St.Inv env m.M st) (h : checkRecordS env k n st cv value isThm = some (true, st')) :
    HeaderGuards env cv ∧ ValueGuards env cv value ∧ ValueRows m.M cv value ∧
      (isThm = true → PropRows m.M cv) ∧ St.Inv env m.M st'
```

   `nm_model` is then `core_model (nmCore V) h` unchanged, with `st' : NM.St`.

The oracle knot (`machineOracle env k`, section 10) is by recursion on the level `k` with
the state threaded through; `Inv` does not depend on `k`, so entries written at one level are
read at another: that is the point of the tables and needs no lemma beyond `Inv` itself.

### 15.6 Budgets as state (unblocks the second half of `NM_NATOPEN`, `args_conv_probe`, `spf`)

A probe is a run whose FAILURE is turned into a verdict ("budget out: not applicable"). With
a single failure signal the machine's answer would depend non-monotonically on the
termination fuel (section 9, `NM_NATOPEN`). Plan: results are `Option (Res α × St)` with `Res
α := ok a | out`; `none` stays "error or termination fuel exhausted" and is never caught;
`out` is produced only by the decrement of `st.burn` reaching zero inside a probe and is
caught only by the probe's caller, which restores `burn` and continues with the rule's
fallback. Soundness is unaffected (an `out` carries no claim, the state it returns satisfies
`Inv` because every write before it was sound). L1/L2 correspondence: `burn` is real machine
state in the prototype (`budget`, 256 steps), so the refinement is exact.

### 15.7 Changes this plan feeds back to the prototype

(a) `pos` is keyed `(min(a,b), max(a,b), type value or 0)`; an entry with type 0 answers every
    query, an entry with a type answers that type only. Replaces the ST bit of `pos`.
(b) `union` only for successes of `conv_t` whose two sides were both checked against the
    query's type, or are both type values produced by inference (15.4); never under a
    proof-headed spine. This is PO-23's "UP only when `H(a,b)` is established", stated on the
    data L1 has.
(c) A "stuck" memo entry is never read as a negative verdict by a rule that concludes
    acceptance (already so in the prototype: class P).
(d) `neg` and `spf` are unconstrained.

## 16. Stage 3 as proved: the stateful machine `NM/S` (caches as L1 state)

Status: proved, 0 `sorry`; `checkRecordS_sound` and `nm_modelS` depend on `propext`,
`Classical.choice`, `Quot.sound` only. The memo-free machine and `nm_model` are untouched and
stay the reference. Section 15 was the plan; what was built differs from it where 16.6 says.

### 16.1 Architecture

- `NM/S/Monad.lean`: `M σ α := σ → Out σ α`, three outcomes `ok a st`, `out st` ("out of
  budget": no result, the state kept, caught only by a probe), `err`. Hoare triple
  `Triple I c Q`: from a state with `I`, `ok` gives `Q` and `I`, `out` gives `I`, `err` nothing.
- Every step function of the memo-free machine has a twin generic in the state `σ` and the
  invariant `I` (`NM/S/Lit`, `Iota`, `Rescue`, `WhnfSteps`, `InferRules`, `Unit`, `Proj`,
  `InferIO`, `ConvRules`, `ConvEta`): the same code in the monad, the same per-rule lemma as a
  triple, quantified over all operations with sound triples (`RedFnS`, `AppFnS`, `InfFnS`,
  `ChkFnS`, `ConvFnS`, `TCvFnS`, `UFnS`, `IoFnS`, `RowsFnS`, `UlFnS`, `OracleS.Sound`,
  `NM/S/Kit.lean`). The model-side lemmas are reused unchanged.
- Tables enter only at the fuel knots, over the concrete state `St` (`NM/S/State.lean`):
  `NM/S/Whnf.lean` (`machineS_sound`), `NM/S/Infer.lean` (`inferCheckS_sound`,
  `inferIOS_sound`), `NM/S/Knot.lean` (`oracleAtS_sound`), `NM/S/Conv.lean` (`convS_sound`,
  `machineOracleS_sound`), `NM/S/Core.lean` (`checkRecordS_sound`, `nmCoreS`, `nm_modelS`).
- `memo get put c` with `memo_spec` is the one place a table is read and written.

### 16.2 Rows without depths

Section 15.2 stored a depth per entry. Not needed, and nothing has to be computed: a row is
"the key is `Good`, and at EVERY depth `d` at which the key is in scope (`Val.Below d`) the
claim holds at `d` and the result is `GoodAt d`". A reader instantiates at its own depth. A
writer needs the claim at all depths: the computation does not depend on the depth, so the
triple at each depth, for one run, gives all of them (`Triple.all`); this is why every knot
theorem is stated for all depths inside its fuel induction and the oracle is assumed sound
at all depths.

### 16.3 Final table list

| table | key | value | row (`St.Inv`) | written | read |
|---|---|---|---|---|---|
| `wcc` | value with a reducible tag | value | `RedRowS`: `RedAt d key.rb val.rb`, `val.GoodAt d`, at every depth of the key | `whnfCoreS`, after the cheap run completes | `whnfCoreS` (cheap and non-cheap; the non-cheap form continues from the entry by unblocking a projection head) |
| `w` | value not in weak-head form by tag | value | `RedRowS` | `whnfS` on completion | `whnfS` |
| `red` | constant-headed spine value | value (δ then `apply_all`) | `RedRowS` | `whnfS`'s unfold on completion; a miss spends one `tick` | the same |
| `tyio` | value | type value, cheap grade | `IoRowS`: `InferIOAt` | `inferIOS` | `inferIOS` |
| `tyf` | value (for a thunk or closure the value is node + trimmed frame: the prototype's `tyt`) | `TVal`: a type value, or "the type of this λ-closure" | `TyRowS`: `TClaim` (`InferAt` / `SameAt` to the closure) | `inferS` | `inferS` |
| `chk` | (λ-closure, `whnf` of the type value; 17.3) | verdict | `ChkRowS`: on `true`, `ChkPAt d closure.rb type.rb` at every depth of both | `checkS` at a `lamTy` | the same, for ANY subject |
| `pos` | unordered pair | `none` (untyped) or `some T` | `PosRowS`: `TcAt d a.rb b.rb T` at every depth of `a`, `b`, `T` | `convTS` on `true`, at the query's type | `convTS`: an untyped entry answers every query, a typed one the identical type only |
| `neg` | unordered pair | `none` or `some T` | none | `convTS` on `false` (an untyped `false` does not replace an entry) | `convTS`: any entry answers the untyped query; a typed entry the identical type |
| `prf` | value | verdict of `is_proof` | `PrfRowS`: on `true`, `PtAt` at every depth | `isProofS` | `isProofS` |
| `burn` | - | `Option Nat` | none | `probeS`, `tick` | `tick` |

Tables are association lists with decidable equality of keys (abstract finite maps); the
first entry for a key wins. `pos`/`neg` are symmetric by lookup (`assoc2`), `TcAt.symm`.

### 16.4 Flush, retention

- `St.Sub st' st`: every entry of `st'` is an entry of `st` (`neg` and `burn` arbitrary).
  `St.Inv.weaken`: the invariant survives. A `Policy` is any function `St → St` with
  `Sub`; the machine applies it at every write, and every theorem holds for every policy:
  dropping any entries at any time (eviction, per-declaration flush, table size limits) is
  sound and needs no further proof.
- `St.Inv.stable` (`Core.stable`): rows survive a change of the model off the environment's
  names (`…At.agree` lemmas from `eval_congr_M`, `WD_congr_M`). `St.Inv.mono` (`Core.mono`):
  rows survive the push of constants and tables (rows mention `env` only through `Good`).
  So `nmCoreS` keeps the tables ACROSS declarations.

### 16.5 Negative verdicts cannot become acceptance

Every claim of a verdict-returning function is of the form `r = true → …` (`TCvFnS`, `UFnS`,
`ConvFnS`, `ChkFnS`, `isProof`, the `chk` and `prf` rows). Every rule lemma is proved for ALL
conversion functions with that contract, so in particular for one that answers `false`
arbitrarily: a `neg` answer, a budget exhaustion turned into `false`, the cheap filter of
`is_proof`, the rule "a typed `false` answers the untyped query". The only `false` that is
evidence is `case3` ("no certificate needed"), computed by `case3S` from the family's sort
walk; it never consults `neg`, `prf` or a conversion verdict's `false`.

### 16.6 What differs from the prototype / from the plan (fed back)

(a) No depth or level is stored in any table (16.2); the prototype's `chkm` level field is
    not needed, see (b).
(b) **`check_lam` memo.** `ChkAt closure A` is NOT a valid row: `ChkAt` concludes that the
    closure is well denoted, and a closure is graded only under its subject's `FvarsOk`
    (example: `(λ y : Empty. λ x. junk) c` is graded where `c` is; its type closure
    `λ x. junk` alone is not). The row is `ChkPAt`: membership with the closure's grading as a
    premise (`ChkPSem.lam`, `ChkPSem.red`); a subject's `SameAt` supplies the premise
    (`ChkPSem.transport`). Consequence for the algorithm: the memoised check opens the fresh
    variable at `max(vd(closure), vd(A))`, NOT at `max(svd, …)` with the subject's depth; the
    verdict then does not depend on the subject and the memo needs no level. Key is
    `(closure, A)` before `whnf(A)`; keying by `whnf(A)` is equally sound (`ChkPSem.red`),
    not done.
(c) `pos`/`neg` exactly as PROTO-REPORT A.S.2. One entry per pair is modelled by "first
    entry wins" plus a policy that drops the older one; soundness does not depend on it.
(d) `is_proof`: memo `prf`, then the cheap-grade filter (`isProofFilterS`: λ ⇒ no; cheap
    type of the cheap type reduces to `Sort 0` or else no), then the full rows. The filter has
    no claim; it only has to keep the invariant.
(e) `TY`: `convTS` does not ask `is_proof` when both sides are a sort or a `∀`-closure by tag
    (`Val.isSortPi`). Skipping a rule needs no lemma.
(f) Budgets: `tick` at an `unfold` memo miss only (the prototype also burns in `iota`);
    `probeS k c` sets the budget, turns "out" into "no result", clears it; a nested probe
    shares the outer budget. Used by the `Nat` literal step on an OPEN side (`natProbeS`, the
    closed side runs outright) and by the same-head attempt at an ABBREVIATION (`probeB`;
    regular hints run outright as before). Budgets are constants 32 (`natProbeBudget`,
    `abbrevBudget`); any value is sound.
(g) Errors are not caught: where the memo-free machine turned an error of a sub-computation
    into "rule does not apply" the stateful one errs (`appRuleS`: an error of the head's
    inference; `case3S`: an error of the sort walk). Only "out of budget" is caught.
(h) `red` is keyed by the spine value, not by (constant, levels) + arguments.

### 16.7 Not proved, with the exact obstacle

1. (Variant (i) below is now PROVED: section 17.1.) **Cheap grade at an applied lambda (`IO_BETA`), as the prototype does it: not provable.**
   The full walk needs for `(λ x. b) a …` a type with the full claim `InferAt` (the type
   graded, the value a member). Cheap inference of `b[a]` gives `InferSemIO`: `IORelN`, which
   is "the value is the point, OR a member of a graded type, OR hereditarily so at a `∀`".
   In the first and third cases there is no membership and no grading of the type, and the
   result is next used as a domain to check the following argument against or returned as
   the type of the application. `b[a]` being graded is available (from the λ's `SameAt` and
   the checked argument), the membership is not. L1 keeps the full retyping of `b[a]`
   (`walkS`, lamTy case), now memoised by `tyf`. Weakest provable variants: (i) `subst` on
   type values: type the body once at the canonical variable (memo hit) and substitute the
   argument for the variable in the type value; needs a value-level substitution with
   `rb (subst T) = (rb T)[x := rb a]` and the model's `Infer` substitution lemma (the route
   8.1 describes; the prototype deleted `subst`); (ii) a third `TVal` grade carrying
   `GradedAt ∧ InferIOAt`, usable only where the consumer needs `IORel` (typed conversion's
   type argument, the guard rows), not for `check_arg`. Neither is done.
2. (The weakest provable variant below is now PROVED, with a both-proofs case: section 17.2.) **Closure congruence (`same_closure`): not provable as specified.** The claim needed is
   `ConvAt (clos e xs) (clos e ys)`: equal values when both closures are well denoted. Entry
   verdicts `conv_t(p, q, 0)` are conditional on `p` and `q` being well denoted and neither
   the point, and well-denotedness of a closure does not give that of its frame entries (an
   entry used only under a binder whose domain is empty at this valuation). Weakest provable
   variant: for each differing pair require `inferS p` and `inferS q` to succeed at the full
   grade (memoised; gives grading) and `convUS p q` (the unconditional comparison, `EqUAt`);
   then `eval` of the two closures agree by substitution congruence
   (`instantiateList_congr` on the model side). Needs: `LeavesSub` of a trimmed frame's
   entries in the closure's read-back, and the congruence lemma. Not done. Without it
   `good/perf/loop-unfolded-once` is the one file affected.
3. Union-find: dropped (measured worthless under typed conversion).
4. `eagerReduce`; `args_conv_probe`'s exact budget accounting: not done, no obstacle known.
   (`tick` in `iota` and keying `chk` by `whnf(A)`: done, section 17.3.)

### 16.8 Smoke test

`NM/Smoke.lean` replays every fixture on both machines with one exact expectation
(`fixture2`); the stateful machine carries its tables from record to record. All 25
fixtures of the memo-free list give the same refusals on the stateful machine, each in 5 to
75 ms (the whole file builds in 6 s). Stateful only: `level_dag_tower`, `nested_comp_tower`.

Not replayable, and not because of the tables:

- `proj_share`, `tower_*` (`tower_thm` checked): the stream is a DAG whose tree has 2^27
  nodes. L1 terms and values are trees: the front-door scans (`headerB`, `valueB`), `eval`
  and structural equality of table keys walk the tree. The replay stops inside the first
  record with such a term (`def unbox`, `thm towerThm`). In L2 these walks are per node id;
  an L1 that passes these fixtures needs the scans stated on a hash-consed term, which is
  not a cache of the machine.
- `mutual_rec_motive_redex`: the replay does not reach the machine; the unchecked install
  of its inductive block (`declConstants`, con-leche's code, in the interpreter) does not
  finish.

## 17. Stage 4: the two rules the measurements require

Status: sections 17.1 and 17.2 proved in both machines (0 `sorry`; `nm_model`, `nm_modelS` on
`propext`, `Classical.choice`, `Quot.sound`). Smoke cases for both: `NM/Smoke.lean`, "Stage 4
rules".

### 17.1 Application walk at a λ-typed head: `subst` on type values (8.1 variant A; replaces 13 item 1, 8.3 item 1, 16.7 item 1)

**The rule as proved** (`walkM`/`walkS`, the `lamTy` case; `NM/InferRules.lean`,
`NM/S/InferRules.lean`). The head's type value is `lamTy(node λ ty. b, inst, slots)`, the next
argument value is `a`:

```
dom  = eval(ty, frame(inst, slots))
Ta   = infer_full(a);  need check_arg(a, Ta, dom)            -- as before
xc   = fresh(vds(slots), dom)                               -- the closure's canonical variable; its level l = vds(slots)
body = eval(b, trim(b, frame(inst, xc :: slots)))
Tb   = infer_full(body)                                     -- the SAME call infer_lam made: a `tyf` hit
T'   = subst(Tb, l, a)                                      -- continue the walk at T'
subst(val t, l, a)                 = val(substV(l, a, t))
subst(lamTy(n, i, slots'), l, a)   = lamTy(n, i, [substV(l, a, s) | s in slots'])
substV(l, a, v):                                            -- PURE: no forcing, no beta, no whnf, at the root too
   VAR(l', T)        -> a if l' == l, else v                -- by LEVEL; the annotation T is not entered
   APP(h; a1..ak)    -> mk_app(substV(h), [substV(a1)..substV(ak)])   -- a raw spine if the new head is V_LAM/V_THUNK;
                                                                        -- one longer spine if it is a spine
   PROJ(s, i, subj)  -> PROJ(s, i, substV(subj))
   LAM/PI/THUNK(node, inst, slots) -> same tag, node, inst over [substV(s) | s in slots]   (a dummy slot stays dummy)
   DUMMY, SORT, literal, CONST -> v
```

The body is typed once per closure, never per argument. Nothing is reduced by `subst`; a raw
spine is forced by `core_step` when it is the value being weak-head reduced (`appStep`, the
`V_LAM`/`V_THUNK` head cases, in L1 since unit 2), and every consumer of a type value reduces
it at the head first (`walkM` at `val t`: `wh t`; `ensureSort`: `wh`; `checkM`: conversion).

Differences from PROTO-REPORT C §3.9 `subst` (round 6), for the prototype worker:

1. **No `apply_all` at the root.** L1 returns `go(t)` also when `t` is an `APP`. (The
   prototype's root reduction is sound, by one `RedAt`, and could be added as "then
   `whnf_core`", but it is not what was proved, and it is not needed: consumers reduce.)
2. **The occurrence test is "a `VAR` of level `l`"**, not identity with the value id `xc`.
   On values produced by typing the body under `xc` the two coincide; the proof needs no
   invariant relating the annotation to `dom`.
3. `vd(v) <= l -> v` (the shortcut) is a refinement: such a value has no variable of level
   `l` (`Val.Below`), so `substV` is the identity on it. Not stated in L1; L2 may add it.
4. A variable of a level above `l` cannot occur (the type value is in scope at `l + 1`); L1
   leaves it alone where the prototype raises an internal error.
5. `lamTy` is mapped by substituting in its frame (as the prototype does for `V_LAMTY`).

**Why it is sound.** Readback: `rb(substV(l, a, v)) = ((rb v).abstract1 l).instantiate1 (rb a)`
SYNTACTICALLY (`Val.subst_good`), for `v` good at depth `l + 1` and `a` good at any depth
`d >= l`; the result is good at `d`. Ingredients: closure nodes carry no `fvar` (`Val.Below`),
so substitution commutes with `instantiateList` and goes into the frame
(`replF_instantiateList`); spines are flat in the readback, so `mk_app` extending a spine is
the same term (`rb_mkApp`); slots are closed terms (`Val.rb_closed`).

Model side (`Infer.app_lam_subst`, `NM/SubstV.lean`), at one `(φ, d)`, `l <= d`:

```
SameSem d f (λ ty. b)                -- the head is graded and equals the checked λ (the lamTy claim)
WScoped l (λ ty. b)                  -- the closure is in scope at its own depth l
ChkSem d a ty                        -- the argument checks against the domain
InferSemFull (l+1) (b[fvar l ty]) T  -- the body under the canonical variable has type T, at depth l+1
⊢ InferSemFull d (f a) ((T.abstract1 l).instantiate1 a)
```

and `SameSem.app_lam_subst` with `SameSem (l+1) (b[fvar l ty]) L ⊢ SameSem d (f a)
(L[l := a])` for a body that is itself a λ. Proof: at a valuation `σ` placing the leaves of
`f a`, let `x = ⟦a⟧σ`, a member of `⟦ty⟧σ` by the check. The valuation `σ[l ↦ x]` places the
leaves of the opened body (`FvarsOk.open`; the closure's own leaves are below `l`, where `σ`
is untouched, although `σ` may be defined, and `a` may have variables, at and above `l`), so
the body's row applies at it. `⟦f a⟧σ = ⟦b[fvar l]⟧σ[l ↦ x]` by β at a member of the domain
(`app_lamV`, `eval_open`), and `⟦T[l := a]⟧σ = ⟦T⟧σ[l ↦ x]`, with the same for `WellDenoted`,
by con-leche's `eval_abstract1F`/`WD_abstract1F` (closing a binder at ANY annotations) and
`eval_inst0`/`WD_inst0`. Frames and leaves: `Frame.inst`, `WScoped.abstract1`,
`fvarLeaves_abstract1_lt`. No mismatch with con-leche was found: `Infer.app_sound` is not
used (it needs a `∀` for the head's type); the lemma is the fvar-level substitution lemma,
which con-leche has in the "close then instantiate" form.

**No restriction was needed.** Value-level substitution is provable in general because (a)
it never reduces (problem 1 of section 7 was the β in argument position, not substitution),
and (b) `Val.app` admits any head.

**What it does not cover.** `checkLam` still types the body again under `fresh(lamLevel)`
when that level differs from `vds(slots)` (then it is a `tyf` miss); the same lemma would
give "type at `xc`, substitute the fresh variable" there, not done. The cheap grade
(`inferIOM`) is unchanged ("β first").

### 17.2 Closure congruence (`same_closure`; replaces 16.7 item 2)

**The rule as proved** (`sameClos`/`sameClosS`, `NM/ClosCongr.lean`, `NM/S/ClosCongr.lean`),
run in `conv_t` right after the identity test (and, in the stateful machine, after the
`pos`/`neg` reads), BEFORE `is_proof` and before any reduction; its `true` is written to `pos`
like any other:

```
same_closure(a, b):                       -- a, b: V_LAM, V_PI or V_THUNK
   need node(a) == node(b) and inst(a) == inst(b)          else false
   frames entry by entry, left to right (different lengths: false):
      pair(p, q):
         p == q                         -> true                    (identity; includes dummy/dummy)
         p or q is the dummy            -> false
         infer_val_full(p); infer_val_full(q)                      -- BOTH must succeed; ERR propagates
         is_proof(p) and is_proof(q)    -> true                    -- no comparison of the two types
         else                           -> conv_u(p, q)            -- the UNCONDITIONAL comparison (convUM/convUS)
      first false -> false; ERR -> ERR
conv_u(p, q) (unchanged, section 14): t = type value of one side, check_arg(other, t), conv_t(p, q, some t);
                                       two lambda closures: domains, then conv_u of the bodies
```

`is_proof(q)` is asked only if `is_proof(p)` answered `true`; if only one of them is a proof
the pair goes to `conv_u` (which then needs the other side to check against the proof's
type). The tag is not compared beyond the node: a thunk and a λ-closure over
the same λ node read back alike (does not occur on canonical values).

**Claim.** `EqUAt a b` (unconditional: equal values wherever both are placed, no premise on
their grading, the point included), hence `TcAt a b A` at every `A` (`EqUAt.tc`); the `pos`
entry may be untyped.

**Why the entry premises are these, and what each gives.** In the model the value of a
closure `clos e i vs` is `⟦e⟧` at the values of the entries the node uses
(`eval_instantiateList_congr`; an entry at an index that does not occur in the node has no
premise, although the machine compares it as well: masks over-approximate). So what is needed
of a pair `(p, q)` at a used index is `⟦p⟧σ = ⟦q⟧σ` at every `σ` placing the leaves of the two
closures. `σ` places the leaves of `p` because an entry at a used index contributes its leaves
to the read-back (`fvarLeaves_instantiateList_of_loose`; this is the `LeavesSub` 16.7 asked
for). Then:

- `infer_val_full(p)` succeeded ⇒ `p` is graded at `σ` (`TClaim.graded`). This is the premise
  no conversion verdict supplies: the grading of a closure does not give the grading of its
  entries (an entry used only under a binder whose domain is empty at this valuation), and
  every verdict of the machine is conditional on the grading of both sides.
- `conv_u(p, q)` ⇒ `DefEqSemU`: equal where both are graded, the point included. A plain
  `conv_t(p, q, none)` (`DefEqSem`) would not do: it is void where a side is the point.
- `is_proof(p)` ⇒ `PtAt`: `p` is the point where it is graded. Two graded proofs are both the
  point, so they are equal whatever they prove. So "both are proofs" needs no comparison of
  the propositions; it does need the two inferences (the proof test's claim is conditional on
  the grading, like every other).

**Not provable / not done.** The specified rule (`conv_t(p, q, 0)` per pair, or `uf_eq`)
stays unprovable for the reason in 16.7. Not covered: `V_LAMTY` (not a value; the prototype
excludes it too); spines by origin (`org`); frames compared by far-cell id. The cost question
for the prototype: two full inferences per DIFFERING pair (memoised by `tyf`), then
`is_proof` (memoised by `prf`) or `conv_u`.

### 17.3 Small items of 16.6/16.7 (stateful machine only)

- **`tick` in ι.** `iotaFireS` takes the budget step `tk` and runs it once per call whose
  head is a recursor, before anything else (the prototype's `burn()` at the top of `iota`);
  `appStepS`/`coreStepS` pass it on and `whnfCoreS` passes `tick`. Its triple is
  `Triple I tk (fun _ => True)`: it claims nothing, it may answer "out of budget", which the
  enclosing probe turns into "no result". Replaces 16.6 (f) "`tick` at an `unfold` memo miss
  only".
- **`chk` keyed by `whnf(A)`.** `checkS a (lamTy L) A = W ← whnf(A); memo chk[(L, W)]
  (check_lam(L, W))`. The row is `ChkPAt L W`; the reader gets `ChkPAt L A` by `ChkPSem.red`
  along `A ⟶ W`, then the subject's claim by `ChkPSem.transport`. Replaces "Key is
  `(closure, A)` before `whnf(A)`" of 16.6 (b). (`check_lam` reduces `W` again: a `w` hit or
  a weak-head form by tag.)

### 17.4 What remains

- `checkLam` with `subst` (type the body once at the canonical variable, substitute the fresh
  variable of `lamLevel`): the lemma of 17.1 applies as it stands with `a` a variable; not
  done.
- The cheap grade at an applied λ (`inferIOM`: still "β first") and the third `TVal` grade of
  16.7 item 1 (ii): not done.
- `eagerReduce`, `args_conv_probe`'s exact accounting, union-find: as in 16.7.
- L2 (the flat twin) for `subst`: the per-call memo, the `vd(v) <= l` shortcut and far-cell
  substitution are refinements of `substV`.

## 18. Stage 5: closing the gap to the prototype's rule set (PROTO-REPORT A8.2)

Status per item at the end (18.9). Everything below is in both machines unless marked
"stateful only"; `nm_model`, `nm_modelS` on `propext`, `Classical.choice`, `Quot.sound`.
Smoke cases: `NM/Smoke.lean`, "Stage 5 rules".

### 18.1 The two repairs of the cheap grade (A8.2.1 F1, F2). Changes fed back to the prototype

**F2, `inferIOStep`/`inferIOStepS` at a spine value `v` (a thunk or an application) with head
value `h`:**

```
h a constant, variable, projection, sort, literal        -> walk (unchanged)
h a LAM or ANY THUNK (was: a LAM or a THUNK over a let)   -> r = whnf_core(v, cheap)
       need: h a LAM or a THUNK over a let, OR r "neutral by tag"      else ERR
       infer_val_io(r)
neutral by tag (Val.neutTag): r is not a LAM, not a THUNK, and if an APP its head is a
       constant, variable, projection, sort or literal
```

The tag test is NOT a run-time cost and never fails on a result of `whnf_core`: `core_step`
is never stuck at a thunk or at an application whose head is a λ-closure or a thunk, so a
result of `whnf_core` is a λ-closure (then `infer_val_io` errs anyway) or neutral by tag. L1
states it as a test because `RedFn` does not carry "the result is weak-head normal"; the
prototype keeps its rule as it is ("r == v -> ERR" is L1's fuel running out).

Why: the io row moves back along a reduction if the subject is not io-neutral
(`InferSemIO.expand`, the old case) or if the REDUCT is io-neutral (`InferSemIO.expandN`,
new: the member clause of the reduct is the member clause of the subject, same value). A
thunk head over an application reads back as an application whose own head may be a
constant, so the subject can be io-neutral; then the reduct must be (`Val.neutTag_rb`).
`ioExpand_ok` packs the two cases.

**F1, `isProofFilterS` (stateful only; the memo-free `isProofM` has no filter):**

```
is_proof filter(v):  v a LAM -> false
   r = whnf_core(v, cheap) (ERR propagates);  r a LAM -> false
   t = infer_val_io(r); tt = infer_val_io(t); whnf(tt) a sort that is always 0 -> full rows on v, else false
```

The filter has no claim (16.5); only the invariant is kept. The full rows run on `v`.

### 18.2 The stored-data readers of `is_proof` (`NM_PCLASS=2`, `fast_class`). Changes fed back to the prototype

**Proved, both answers, both machines** (`NM/Reader.lean`; `isProofM`, `isProofS`).

```
is_proof(v):  r = read_proof(v, 8);  r known -> r           -- BEFORE the memo, the filter, the full rows
              else as before (memo prf, cheap filter, full rows)
read_proof(v, k):  k == 0 -> unknown
   (h; args) = the spine of v  (v itself with no arguments; a thunk: its node's head evaluated
                                 in its frame; ONLY THE HEAD VALUE is used)
   h CONST c us          -> datum(headProofPW(c, us))        -- at ANY arity
   h VAR(_, ty)          -> datum(type_sort(ty))
   h PROJ s i _          -> datum(headProofPW(proj s i))     -- the field's stored type; only ever "not a proof"
   h SORT, PI, literal   -> not a proof
   h APP or THUNK        -> read_proof(h, k - 1)             -- a bound head
   else (LAM, dummy)     -> unknown
type_sort(ty):  SORT -> never;  VAR(_, SORT u) -> zeroness(u)
   ty's spine (CONST k us; args) -> headTypePW(k, us, |args|)   -- k's stored type, |args| Pis peeled
                                                                 -- (through outParam-like wrappers), the residual a sort
   else unknown
datum(some pw) = "proof" if pw is "zero at every level assignment", else "not a proof";  datum(none) = unknown
```

`headProofPW`, `headTypePW`, `typeSortPW` are con-leche's readers (`Kernel/PropRead.lean`),
unchanged: `headProofPW(c, us)` is `typeSortPW` of `c`'s stored type at `us` (peel all leading
`∀`; a sort residual: never; a residual `k as` or `bvar as`: the head's stored type / the
binder's domain peeled `|as|` times must be a sort).

- **"proof" has a claim**: `readProof_sound : readProof env k v = some true → PtAt v.rb`.
  Proof: `proofPW` of the readback is known and always zero (`readProof_pw`: the readback of a
  spine is `mkAppN h.rb args`, and `proofPW` reads the head only, `proofPW_mkAppN`), then
  con-leche's `prf_core` (`Model/Rules/ProofFastSound.lean`): the constant's value is a member of
  its stored type's value (`EnvModel.const_at`), a `∀` tower ending in a truth value is a truth
  value, a member of a truth value is the point, the point applied is the point.
- **"not a proof" has no claim** (16.5).
- **Nothing is stored at install time and nothing is needed from the old checker path**: the
  datum is a pure function of the constant's stored type and the use's levels; `EnvModel`
  (which every installed constant satisfies, whoever checked it) supplies the membership. The
  prototype's `pd_state`/`res_sort` fields are caches of that function.
- Differences from the prototype's `fast_class` (C 3.10), for the prototype worker:
  1. a THUNK or APP is read through its HEAD VALUE (L1 `spine?`); the prototype's
     `term_class_node` walks the node and looks a bound head up in the frame: the same answer
     where the head is a constant, a variable or a bound spine. NOT covered by L1 (unknown, so
     the slow path): `term_class_node` THROUGH a λ or `let` node (a λ-closure, a thunk over a
     `let`), a variable whose type is a `∀`-closure or a thunk
     (`applied_type_class` at PI/THUNK, `var_applied_class` with arguments). con-leche's
     `proofPW` covers the λ/`let` descent and the `∀` type on READBACKS; on values it needs
     "the reader commutes with `instantiateList`" (con-leche has `proofPW_instantiate1`,
     `typeSortPW_instantiateLevelParams`); not done.
  2. "not a proof" is `!pw.isProp`: zero at SOME assignments only is "not a proof", as
     `zclass`. The strict reading (`strict_class`) is not used by a proved rule.
  3. The bound `k = 8` on bound heads is arbitrary.

### 18.3 The literal gate of the `Nat` probe (`PGATE`), stateful only

`natProbeS v other`: a closed side runs outright; an open side is probed (budget 32) only
when the OTHER side is a `Nat` literal by tag (`.lit (.natVal _)`; it was `.lit _` until L2's
eleventh unit: the Pancake gate `ISLIT` is `V_NAT`/`V_BIG`). The step itself is `reduceLitS`
(the `Nat` cases, then the byte-array cases, as `reduce_nat` has them; it was `reduceNatS`).
`lazyStepS` passes the other side (`nat a b`, `nat b a`). No claim is involved: not probing
is "no reduct".

### 18.4 The cheap pre-test of the untyped unit rule (stateful only)

```
unit_rule(a, b, none):
   pre:  a neutral by tag (18.1) -> t = infer_val_io(a); unit_like(t, 64) false -> false   (ERR propagates)
         a not neutral by tag    -> no pre-test
   then as before: ta = infer_val_full(a); LAMTY -> false; unit_like(ta, 64); check(b, infer_val_full(b), ta)
```

`unitPreS`, `unitRuleS` (`NM/S/ConvEta.lean`). The pre-test has no claim (`false` only). It
uses the cheap grade and the same `unit_like` (field domains by full rows). `extMore` needs no
pre-test: it is gated by the shape of the sides before anything is inferred.

### 18.5 Closure congruence at an evaluated application, by its recorded origin (`NM_SAMEPA=1`)

**The rule is proved; the table behind it is stated as an invariant and not built**
(`NM/Origin.lean`; not called by `conv_t`).

```
same_origin(a, b):                              -- a, b any values (in practice APP)
   org[a] = (e, i, sa), org[b] = (e', i', sb), e == e', i == i'        else false
   [L1 only: eval(e, frame(i, sa)) == a and eval(e, frame(i, sb)) == b  else false]
   same_closure(THUNK(e, i, sa), THUNK(e, i, sb))                      -- 17.2, unchanged
```

`sameOrg_sound`/`sameOrgS_sound`: `true` gives `EqUAt a b`. The origin is an UNTRUSTED HINT in
L1 (`org : Val → Option (Expr × Inst × List Val)`, any function): the rule re-evaluates and
compares, so no claim about the table is needed for the equation "this value is `eval e fr`"
(`rb_of_origin`: the value's readback is the thunk's). One hypothesis remains on the hint,
`OrgOk env d org`: *the recorded thunk `THUNK(e, i, s)` is good (well formed, resolved, in
scope) at every depth at which the value is.* It is the precondition of the entry inferences
of `same_closure`.

**What the implementation must store, and what L2 must prove.** Per eagerly built
application value: `(node, frame)` of ONE evaluation that produced it. Invariants: (1) `eval
node frame` is this value (then the L1 re-evaluation is dropped); (2) `OrgOk`: the frame
recorded is in scope where the value is. (2) holds if the frame is the TRIMMED frame of the
node (every entry is used by the node and so occurs in the value) and fails for an untrimmed
frame (an unused entry of a deeper level). The cheapest way to have (2) without a proof of
"`eval` reflects scope": test `vd(frame) <= vd(value)` at the read (`Val.Below.at_vd` and
monotonicity then give the scope from the scope at the evaluation's depth); for that the
table's row is "the thunk is good at SOME depth" and the table is L1 state written where
`eval` is called (a `Policy`-style table like `prf`). Not done: `eval` is a pure function in
L1 and is called from the step functions (`betaStep`, `zetaStep`, `deltaBody`), so the write
needs a stateful twin of those call sites.

To wire it: `conv_t` runs `same_origin` right after `same_closure`; its `true` is stored
untyped like `same_closure`'s. With `org = Org.none` the machine is the one proved.

### 18.6 Cheap typing at an applied lambda (`IO_BETA`): NOT provable; what is, and what to measure

The prototype (Y), in the full walk at a `V_LAMTY` head, argument `a` checked against the
domain: `T' = infer(body, open(body, frame, a), cheap)`, the cheap type of the body under the
argument, used as the type of `f a` (next: `ensure_pi(T')`, its domain checks the next
argument; or `T'` is the result).

What the rule would need: `InferAt (f a) T'`, i.e. at every valuation `T'` graded and
`⟦f a⟧ ∈ ⟦T'⟧`. Three attempts, each with the exact point of failure:

1. **Upgrade "io claim + full row of the same subject".** A full row exists: the body's type
   `T` at the canonical variable gives `⟦f a⟧ ∈ ⟦T[a]⟧` (`Infer.app_lam_subst`). The cheap
   claim for the instantiated body, in THIS machine, is stronger than con-leche's `IORelN`:
   every rule of `inferIOStep` has an io-neutral subject, and a redex is reduced first, so
   the hereditary case never arises and the claim is "the point, or a member of the graded
   `T'`" (`IORelN`'s neutral clause; `InferSemIO.expandN` is the transport). So where
   `⟦f a⟧ ≠ pt` the upgrade holds. Where `⟦f a⟧ = pt` (the application is a proof) the cheap
   claim says NOTHING about `T'`, and the full row only says that `⟦T[a]⟧` is the true truth
   value. The cheap rule loses information exactly at `h x` with `⟦h⟧ = pt`: `WellDenoted (h
   x)` holds whatever `x` is (`AppliesTo pt x`), so "the argument is in the domain" is not
   recoverable from the grading, and the codomain at `x` is ungrounded.
2. **Split by class: cheap where the body is never a proof, `substV` where it may be.** Fails
   in the model: `univ n` is cumulative over the truth values (`mem_univ_of_mem_univZero`), so
   a sort row `T : Sort u` with `u` never zero does not make `⟦T⟧` strict, and
   `⟦b⟧ ∈ ⟦T⟧` does not give `⟦b⟧ ≠ pt`. con-leche has no "never a proposition ⇒ not the
   point" lemma (its `notProofFast` arm has no claim). A lemma of that kind per type former
   (inductive families with `neverZero`) would make this variant provable for bodies whose
   type is such a family; it is a model-side development (strictness of the family's value).
3. **Simulation: the cheap type of `b[a]` equals `T[a]` in the model.** Needs, at each step of
   the walk, the codomains of two `∀` values equal from the equality of the `∀` values:
   false in a set model (an empty function space does not determine its domain or codomain).
   A syntactic simulation needs a definitional-equality judgement with transitivity and
   subject reduction, which the model proof does not have.

(Items 1 to 3 are arguments on paper against the model's definitions, not Lean statements;
the only Lean artefact is `InferSemIO.expandN`. Likewise the comparison of `substV` with the
cheap type below.)

So the rule stays 17.1 (`substV`), which is exact. **What the measurement should try instead
(no proof change):** in L1 the value `substV(l, a, T)` and the prototype's cheap `T'` are the
SAME value whenever `T'` is obtained without a reduction between the head's type and the
result (`substV` of `THUNK(n, i, xc :: s)` is `THUNK(n, i, a :: s)`, which is what
`eval(b, a :: s)` builds; they differ only where the variable is a spine head replaced by a
λ, a raw spine against a thunk). The prototype's 24 % is therefore the cost of frames that are
equal and not identical: `substV` allocates the frame `a :: s` again where `open(body, frame,
a)` and the frame trimming of `eval` would return the cached one. Candidates: (a) `substV` on
a frame goes through the same frame constructor / cache as `open` and the trimming (a memo
`(frame, l, a) → frame` that lives across calls, or interned frames); (b) for
`THUNK(n, frame)` with `frame = trim(n, open(body, F, xc))`, rebuild as `trim(n, open(body, F,
a))`. Both are L2 refinements of `substV` (same L1 value).

Also recorded for a later "third grade": the claim "graded, and the point or a member"
(`GradedAt` + the neutral clause) is what the cheap grade of this machine proves for EVERY
subject; it is closed under the telescope walk (at a head that is the point the application
is the point; at a member the argument is in the domain by `AppliesTo`). It suffices for a
consumer whose conclusion is void at the point (the spine walk of `app_rule`: both spines are
the point if the head is) and not for `check_arg` or a returned type.

### 18.7 `IO_VAL`, `IO_BODY`, the telescope walk, early stop

- `IO_BODY` (cheap type of a body retyped by `check_lam`), `IO_VAL` at `conv_u` and at a
  bound variable: blocked by 18.6 item 1 (the consumer needs a membership at a proof).
- `IO_VAL` at the head of `app_rule`'s spine walk: for a constant or variable head the cheap
  and the full type are the same value with the full claim (nothing to prove; the prototype
  may use either). For a projection head it is provable by the pointwise argument of 18.6
  (last paragraph): not done; needs `SpSem` restated with "the point or a member" for the
  prefix.
- Telescope walk (`XR` bit 512): the same values as `spineT`; an L2 refinement, no L1 change.
- Early stop (bit 128): not L1's `spineT` where a later step errs (L1 errs, the prototype
  answers `true`). Provable (the skipped pairs are identical, the conclusion does not need
  their domains) but `spineT`'s loop would have to carry "all remaining pairs identical";
  0.1 %; not done.

### 18.8 The three small differences listed at the end of A8.2

- `tick` placement: no claim on either side (`tick`'s triple is `True`); L1 follows the
  prototype wherever it burns. The prototype need not change; L1's placement (17.3) differs
  only in when a probe gives up.
- `pi_of`/`sort_of` refusing a "Pi-like, not Pi" type before reduction: L1 is stricter only
  on values the evaluator does not make; the prototype's rule (reduce) is provable for a
  NEUTRAL subject by the claim of 18.6 (no hereditary case, so `InferSemIO.red`'s `neverPi`
  premise is not needed there) and not for a redex subject. Decision: the prototype keeps its
  rule; L1 unchanged (no reachable difference).
- The guard walk's loose-variable test: identical below index 63; the prototype's mask bit
  is the same function there. No change.

### 18.9 Status of stage 5

| item (A8.2.4) | state | where |
|---|---|---|
| F1, F2 | proved, both machines (F1 stateful only) | 18.1 |
| readers, "proof" and "not a proof" | proved for constant, variable, projection and bound-spine heads; λ/`let` descent and `∀`-typed variables not covered (slow path) | 18.2, `NM/Reader.lean` |
| literal gate of the Nat probe | proved (no claim) | 18.3 |
| pre-test before `unitRule` | proved (no claim) | 18.4 |
| congruence at a recorded origin | rule proved over an untrusted hint; table invariant `OrgOk` stated, table not built, not wired | 18.5, `NM/Origin.lean` |
| cheap typing at an applied λ | not provable (three obstacles); measurement proposal | 18.6 |
| `IO_VAL`, `IO_BODY`, telescope walk, early stop | blocked / L2 / not done | 18.7 |
| tick, Pi-like refusal, loose-variable test | decided, no change | 18.8 |

## 19. Stage 6: what separated X from X+ (PROTO-REPORT A9)

Status table at the end (19.5). `nm_model`, `nm_modelS` on `propext`, `Classical.choice`,
`Quot.sound`; 0 `sorry`. Smoke cases: `NM/Smoke.lean`, sections "§19.1" to "§19.3".

### 19.1 `NM_LSUB`: a λ-type with pending arguments. PROVED, both machines. Changes fed back to the prototype

**Representation.** No new `TVal` constructor. The WALK carries, next to the current type
value, an origin `Pend = Option (root slots, σ)`: when the current type is
`lamTy(n, i, slots)` made by this walk, `slots = substVs(σ, root slots)` and the root
`lamTy(n, i, root slots)` is a λ-type whose frame holds canonical variables; `σ` is the list
of (level, argument) supplied so far, newest first. `none` = the λ-type is its own root.

**The rule as proved** (`walkP`/`walkPS`, the `lamTy` case; `walkM = walkP … none`):

```
walk(T = lamTy(λ ty. b, i, slots), og, a :: rest):
   dom  = eval(ty, frame(i, slots));  check_arg(a, infer_full(a), dom)     -- unchanged: the domain under the SUBSTITUTED frame
   (s0, σ) = og, or (slots, []) if og is none
   l0   = vds(s0);  dom0 = eval(ty, frame(i, s0));  xc0 = fresh(l0, dom0)
   body = eval(b, trim(b, frame(i, xc0 :: s0)));  Tb = infer_full(body)    -- the root's body: a `tyf` hit
   σ'   = (l0, a) :: σ                                                     -- NO filter; lookup takes the FIRST entry of a level
   Tb = val t                  -> walk(val(substVs(σ', t)), none, rest)
   Tb = lamTy(n', i', slots')  -> walk(lamTy(n', i', substVs(σ', slots')), some(slots', σ'), rest)
walk(val t, _, a :: rest): as before (17.1), continuing with origin none
substVs(σ, v): substV of 17.1 with "VAR(l, _) -> the first entry of level l in σ, else v"; pure, no reduction;
               the substituted values are not entered (simultaneous)
```

Differences from A9.S `NM_LSUB`, for the prototype worker:

1. **The origin belongs to the walk, not to the closure.** A9.S keeps `lso[s]` in a region
   table keyed by the substituted closure `s`, so a later walk whose head type happens to be
   the same value `s` (a `tyt` hit of a prefix, `infer_lam` of the closure as a value, another
   subject) uses the origin. That is NOT proved and is not provable from a row keyed by `s`
   alone: the claim (`PSem`, below) says that the arguments of THIS subject were checked
   against the domains; it is a fact about the subject, not about the closure. Proved: the
   origin is created by the walk at one spine and dies with it. If the prototype types
   `f a c` from the memoised type of the prefix `f a`, the origin must be stored with THAT
   entry ((node, frame) of the prefix, next to the type), never looked up by the closure id.
   L1 walks every spine from its head (`evalHeadArgs`), so it needs no such entry. To make
   the origin survive in `tyf`, add a `TVal` constructor carrying `(s0, σ)` with the claim
   `SameAt ∧ PSem` (the lemmas are stated for that; about 15 `match` sites gain a case).
2. **`σ' = (l0, a) :: σ`, no restriction to levels below `vd(w0)`.** On values in scope the two
   give the same value (an entry of a level `>= l0` other than the new one is never looked up:
   the root body's type is in scope at `l0 + 1`); the proof needs no filter. The prototype may
   keep its filter.
3. **The composed case does not exist**: `infer_full(body)` returns a type without origin.
   (A9.2: it never fires on cslib.)
4. **No test `s != t`**: the origin is recorded also when the substitution changed nothing.
5. `dom0` (the domain under the ROOT frame) is evaluated for the canonical variable; the
   argument is checked against `dom` (under the substituted frame), as A9.S says.

**Why it is sound** (`NM/SubstVs.lean`).

- Values: `rb(substVs(σ, v)) = replFs(rb σ, rb v)` syntactically (`Val.substs_good`), for `v`
  good at any depth `D`, entries good at `d`, and `Cov σ D d` (every level below `D` is below
  `d` or has an entry); the result is good at `d`.
- Model: `⟦replFs σ T⟧ν = ⟦T⟧(updS ν σ)`, `updS ν σ` = `ν` with every level of `σ` set to the
  value of its entry AT `ν` (`eval_replFs`, `WD_replFs`: a direct induction on the term; not
  by iterated `abstract1`/`instantiate1`, which would need fresh intermediate levels).
- The walk's invariant at subject `f`, root `L = λ ty. b`, pending `σ` (`PendOk`):
  `SameAt f (replFs σ L)` (the ordinary `lamTy` claim of the substituted closure) and
  `PSem f L σ`: at every valuation `ν` placing `f`'s leaves, the ROOT's leaves are placed at
  `updS ν σ` (`FvarsOk`: each canonical variable's value, the argument's, lies in its
  annotation read at the updated valuation), the entries are graded, their leaves are `f`'s,
  and the root's leaves at unsubstituted levels are `f`'s. Initially `σ = []` and `PSem` is
  `SameAt`'s `LeavesSub` (`PSem.of_same`).
- Step (`Infer.app_lam_substs`, `SameSem.app_lam_substs`), at one `(φ, d)`:

```
SameSem d f (replFs σ (λ ty. b));  PSem d f (λ ty. b) σ;  WScoped l (λ ty. b)
ChkSem d a (replFs σ ty)
InferSemFull (l+1) (b[fvar l ty]) T                      [or SameSem (l+1) (b[fvar l ty]) L']
KOk ((l,a) :: σ) (l+1)                                   -- the unsubstituted levels below l+1 are closed downwards
⊢ InferSemFull d (f a) (replFs ((l,a) :: σ) T)           [or SameSem d (f a) (replFs ((l,a)::σ) L') ∧ PSem d (f a) L' ((l,a)::σ)]
```

  Proof: `x = ⟦a⟧ν ∈ ⟦replFs σ ty⟧ν = ⟦ty⟧(updS ν σ)` by the check; `FvarsOk.open` at
  `updS ν σ` (where the root's leaves are placed, by `PSem`) gives the opened body's leaves
  placed at `setF (updS ν σ) l x = updS ν ((l,a) :: σ)`; β at a member (`app_lamV`,
  `eval_open`); the body's row at that valuation. Leaves of the result: `fvarLeaves_replFs`
  (needs `KOk`: an annotation of an unsubstituted leaf has no substituted leaf).
  `KOk`/`Cov` are kept by `cons` because the new root's depth is at most `l + 1`.

**Also closed by the same lemma, not wired:** 17.4's "`checkLam` with `subst`".

### 19.2 `NM_PAIR2`: the pair caches keep every typed verdict. PROVED (stateful)

`getPos`/`getNeg` return ALL entries of the unordered pair (`assoc2All`); `posHit(p, A)`: some
entry is untyped or is `A`; `negHit(q, A)`: `A` untyped and `q` not empty, or some entry is
`some A`; a `true` is consed at the query's type; an untyped `false` is written only if the
pair has no negative entry. The invariant (`PosRowS` per entry) is unchanged; the prototype's
`pd`/`px` layout is a representation of this list. No rule changed.

### 19.3 The origin table as state; `same_origin` wired; `NM_ORGTY`. PROVED (stateful), with ONE write site

```
state:  org : value -> (node, instance, slots)            row: THUNK(node, instance, slots) is good at vds(slots)
                                                           (NOT in the row: "eval node frame = value"; readers re-evaluate)
read:   orgOf(v) = org[v] if vds(slots) <= vd(v), else none          -- the OrgOk test (St.orgOf, getOrg_spec)
write:  apply_all, head a LAM closure (λ _. b, i, slots), arguments a :: rest:
           (k, b') = beta_target(b, |rest|);  fr = trim(b', frame(i, reverse(take k rest) ++ a :: slots))
           v = eval(b', fr);  v an APP -> org[v] := (b', fr)   (consed; the policy may drop it)       (recBetaS, betaOrg_good)
conv_t: same_closure(a, b) false -> same_origin(a, b) with orgOf (18.5, unchanged: both origins, same node and
           instance, eval(node, frame) == value for both, then same_closure on the two thunks); true is stored untyped  (sameCS)
infer_val_full(v), v an APP, orgOf(v) = (n, i, s), eval(n, frame(i, s)) == v:
           -> infer_val_full(THUNK(n, i, s))   (its `tyf` entry is the prototype's `tyt`), stored at v too          (orgThunk, inferS)
        else the value walk
```

- `NM_ORGTY` needs no transport lemma: `rb(v) = rb(THUNK(n, i, s))` syntactically (`eval_rb`),
  so the thunk's `TClaim` IS the value's. It is in `inferS`, i.e. wherever the full type of a
  value is asked (bound variables' values, `conv_u`, entries of `same_closure`).
- **Not done: the other write sites.** The prototype writes at every `ev` miss that builds an
  application, i.e. also for NESTED strict applications inside an evaluated node and at the
  evaluations of ζ, δ, the walk's codomain and `infer_lam`'s body. L1's `eval` is a pure
  function; only the β site (top-level value of the body) is written. Needed for the rest:
  (i) a pure `orgsOf(node, frame)` listing (value, sub-node, trimmed frame) of every strict
  application met by `eval`, with "each thunk is good where the frame is" by the mutual
  induction of `eval_rb`; (ii) a `putOrg` hook at each call site (each already has the frame's
  `WF`/`Res`/`Below` facts: `zetaStep_*`, `deltaBody_*`, `Clo.body`). No obstacle in the
  model: the row is only "the thunk is good". Until then L1 has FEWER origins than the
  prototype (sound; less complete). `loop-unfolded-once` was not replayed.
- The memo-free machine is unchanged (no state): `sameOrg` with `Org.none`.

### 19.4 Not done in this unit

- Readers' descent through λ/`let` nodes and at variables of `∀`/thunk type (18.2 item 1):
  needs `proofPW`/`typeSortPW` commuting with `instantiateList` on readbacks; untouched.
- `IO_VAL` at a projection head of the spine walk (18.7): needs `SpSem` restated with "the
  point or a member"; untouched.
- A cheaper entry rule for the closure congruence: nothing proved. Candidates to measure,
  both inside the proved rule's function (no proof change): the two inferences per differing
  pair are `tyf` hits when the entries were typed before (the cost is then two lookups), and
  with 19.3's `NM_ORGTY` an application entry is typed through its origin's node.
- Smoke: no reduced `loop-unfolded-once`.

### 19.5 Status of stage 6

| item | state | where |
|---|---|---|
| `NM_LSUB` | proved, both machines; origin per walk (differs from A9.S: 19.1 item 1) | `NM/SubstVs.lean`, `walkP`, `walkPS` |
| `NM_PAIR2` | proved (stateful) | `S/State.lean` (`assoc2All`), `S/Conv.lean` (`posHit`, `negHit`) |
| origin table, `same_origin` in `conv_t` | proved (stateful); written at β only | `S/State.lean` (`org`), `S/Whnf.lean` (`recBetaS`), `S/Conv.lean` (`sameCS`) |
| `NM_ORGTY` | proved (stateful) | `S/Infer.lean` (`orgThunk`) |
| readers' descent, `IO_VAL` at a projection head, cheaper entry rule | not done | 19.4 |

## 20. Stage 7: origins at every evaluation; the origin of a substituted λ-type in the type memo; small rules

Status table at the end (20.6). `nm_model`, `nm_modelS` on `propext`, `Classical.choice`,
`Quot.sound`; 0 `sorry`. Smoke: `NM/Smoke.lean`, section "§20.1".

### 20.1 Origin write sites. PROVED (stateful): every evaluation of the weak-head machine and of the full walk

**The pure list.** `orgsOf(node, frame)` (`NM/Orgs.lean`) is the list of origins `eval(node,
frame)` produces, in evaluation order (inner before outer, spine arguments left to right):

```
orgsOf(PROJ(_, _, e), fr) = orgsOf(e, fr)
orgsOf(APP(f, a), fr)     = let fr' = trim(APP(f, a), fr)
                            if strict_head(head(f), fr'):  orgsSp(f, fr') ++ orgsOf(a, fr') ++ [(eval(APP(f, a), fr), APP(f, a), fr')]
                            else []                               -- a thunk: nothing is evaluated
orgsOf(other, fr)         = []                                    -- leaves; binders and `let` are closures/thunks
orgsSp(APP(f, a), fr)     = orgsSp(f, fr) ++ orgsOf(a, fr)        -- the spine of ONE strict application: no entry of its own
orgsSp(PROJ(_, _, e), fr) = orgsOf(e, fr);   orgsSp(other, fr) = []
orgsHA(APP(f, a), fr)     = orgsHA(f, fr) ++ orgsOf(a, fr)        -- force_app (`evalHeadArgs`): no strictness test, no trim
orgsHA(PROJ(_, _, e), fr) = orgsOf(e, fr);   orgsHA(other, fr) = []
```

This is exactly the prototype's "`ev` miss at a strict application node records `(n, f)`",
without the `ev` memo (an `ev` hit records nothing new: the entry is there).

**Goodness** (`orgs_good`, by the mutual induction of `eval`): if `EvOk env d e fr` (the frame
is well formed for the node and resolves, the node resolves and has no `fvar`, the frame is in
scope at `d`: the side conditions every call of `eval` in the machine already has), then for
every entry `(v, n, i, s)` of `orgsOf(e, fr)` the thunk `THUNK(n, i, s)` is good at `d`. Hence
at `vds(s)` (`Val.GoodAt.at_vd`), which is the table's row `OrgRowS` (19.3, unchanged). Nothing
else is claimed: the readers (`same_origin`, `NM_ORGTY`) still re-evaluate and still test
`vds(s) <= vd(v)`.

**The write.** `putOrgs(l)`: `org := org ++ l` (then the policy). The FIRST origin recorded
for a value is the one read, as in the prototype (`if org[v] == 0`); 19.3's single write at β
consed. `putOrgs_spec`: every entry good at some depth.

**The sites** (all of them are in the stateful machine only; the memo-free machine has no
table):

| evaluation | where | origins | lemma |
|---|---|---|---|
| β: the body reached, under the trimmed frame of the consumed arguments | `applyAllS`, every round, before `applyHeadS` | `orgsBeta(f', a, rest) = orgsOf(b', trim(b', frame))` (19.3 wrote the top entry only) | `beta_evOk`, `orgsBeta_good` |
| ζ: the `let` value and the body | `whnfCoreS`, at a `wcc` miss, before `coreStepS` | `orgsCore(THUNK(let _ := x; b, i, s)) = orgsOf(x, (i, s)) ++ orgsOf(b, trim(b, (i, eval(x) :: s)))` | `orgsCore_good` (`EvOk.letVal`, `EvOk.letBody`) |
| force of a thunk over an application: head and arguments | the same place | `orgsCore(THUNK(e, i, s)) = orgsHA(e, (i, s))` | `orgsHA_good` |
| δ: the stored value under the root frame | `whnfS`, at a `red` miss, after `tick` | `orgsDelta(env, v) = orgsOf(value, root(inst))` | `orgsDelta_good` (from `EnvWF`) |
| the walk's codomain at a `∀` (`eval(b, trim(b, a :: slots))`) | `walkPS`, `val` case | `rc(b, frame)` | `Clo.evOk` |
| the walk's root body at a λ-type (19.1: `eval(b, trim(b, xc0 :: s0))`) | `walkPS`, `lamTy` case | `rc(b, frame)` | `lam_body_evOk` |
| `infer_lam`'s body under the canonical variable | `inferLamS` | `rc(b, frame)` | `lam_body_evOk` |

`rc` is a new parameter of `walkPS`/`walkS`/`inferLamS`/`inferStepS` with the contract
`RecFnS env I rc`: "`rc e fr` keeps the invariant whenever `EvOk env d e fr`" (it returns
nothing, so it cannot change a verdict). The knot passes `fun e fr => putOrgs (orgsOf e fr)`.
The weak-head sites are hooked at the knot (`NM/S/Whnf.lean`); `coreStepS` is unchanged.

**Not hooked** (same pattern, `rc` at the call; no obstacle, not asked for): the evaluations
of `inferPiS` (domain, body), `inferLetS`, `checkLamS`, the conversion rules (`convPiS`,
`extRuleS`, `lamsRuleS`), the cheap grade, ι (rule right-hand sides), projections' type
walks, the top-level `eval` of a record. Domains (`eval(ty, frame)`) are not hooked anywhere.
L1 therefore still has FEWER origins than the prototype (sound; less complete).

**Replay** (`NM/Smoke.lean` §20.1). The arena export of `good/perf/loop-unfolded-once` is
84 733 lines (4.3 MB, the closure of `Nat.allTR` and its bound proofs); not replayed as is: L1
replays check every definition and theorem of the stream on tree terms (16.8). Reduced form,
built programmatically: `NM/SmokeData/loop_unfolded_once_reduced.lean.txt` is the arena source
with `Nat.allTR` replaced by the same loop without the bound proofs, written with `Nat.rec`;
its `leanexport` (v4.37.0) is `loop_unfolded_once_reduced.ndjson` (59 declarations, 83 kB).
Same statement, `N = 1000000`:

```
allInK 0 N (fun i => g w i) = decide (allT (N - 0) (fun k => (fun i => g w i) (0 + k)) = true)
```

Result, stateful machine, fuel `k = 24`, `n = 300` (the fixtures' default), tables retained
from record to record: every record accepted except the three certified `Nat` operations
refused at the header by design (`Nat.pred`, `Nat.sub`, `Nat.add`); 0.14 s; the theorem leaves
333 origins. With the policy that drops the origin table (`noOrg`: the same machine, `org`
always empty) the theorem runs out of fuel (`E`), also at `k = 40`, `n = 1000`. Both are exact
expectations in the smoke file. With an empty state at the theorem (no tables from the
earlier records) `k = 24`, `n = 300` is not enough and `k = 40`, `n = 1000` is (63 origins).
Not measured: the machine of 19.3 (β's top entry only) on this file.

### 20.2 The origin of a substituted λ-type stored with the type. PROVED (stateful): `tyf` holds `(type, origin)`

19.1 kept the origin `Pend = none | (root slots s0, pending σ)` inside one walk. Now it is
part of what full inference returns and of the type memo, so it survives between spine walks.
No new `TVal` constructor (the 15 `match` sites are untouched): the equivalent is a PAIR.

**The rule as proved** (`inferPS`, `inferStepS`, `walkPS`; `NM/S/Infer.lean`, `NM/S/InferRules.lean`):

```
tyf[v] = (T, og)                                   og = none | (s0, σ)
row (TyRowS), at every depth d at which v is in scope:
      TClaim(v, T);  T good at d;
      if T = lamTy(n, i, slots) and og = (s0, σ):   PendOk(v; n, i, slots; s0, σ)          (PendRow)
          = rbs(slots) = map (replFs σ) (rbs s0);  LAM(n, i, s0) good at vds(s0);  σ's values good at d;
            Cov σ (vds s0) d;  KOk σ (vds s0);  PSem(v, LAM(n, i, s0), σ)                   -- 19.1's invariant, subject v

infer_full_p(v) = tyf[v] if present
                | infer_full_p(THUNK(origin of v))          (NM_ORGTY, 19.3: same readback, so the same row)
                | infer_step_p(v);                           stored in tyf[v]
infer_step_p(v):
   v a spine with head h and arguments as (APP(h, as); a THUNK over an application, by force_app):
        (Th, og) = infer_full_p(h);   walk(Th, og, as)  ->  (T', og')
        -- the walk STARTS from the head's stored origin and RETURNS the origin it ends with
   every other shape: (T, none)
infer_full(v) = the first component of infer_full_p(v)
        -- every other consumer: check_arg, ensure_sort, infer_lam's body, `let`, projections, conversion,
        -- and the walk's own "type of the root body" (so an origin of THAT type is dropped: the composed
        -- case of A9.S stays absent, 19.1 item 3)
walk(T, og, []) = (T, og);   walk(.., a :: rest): 19.1 unchanged
```

**The claim is about the subject, so the key is the subject.** `PSem(v, root, σ)` says that
the arguments in `σ` were checked against the domains for `v` (the root's leaves are placed
at the valuation updated by the arguments' values, at every valuation placing `v`'s leaves).
The entry is `tyf[v]`: `v` is the value (for a thunk: node + trimmed frame, the prototype's
`tyt` key) whose type the walk computed. **For the prototype:** this is the proved counterpart
of the `lso` table, with ONE difference: `lso` is keyed by the substituted closure `s`; the
proved table is the type memo itself, keyed by the subject. Store the origin record next to
the type id in the `tyt`/`tyf` entry; at a walk, take the origin from the entry the head's
type was read from (or from the walk in progress), never by `lso[s]`. A lookup by the closure
alone is not proved: for another subject with the same type closure, `PSem` would need that
the pending arguments are in the domains at the valuations of THAT subject, and an argument
that the closure does not mention (trimmed away) is not constrained by it.

**What had to be proved beyond 19.1.**

- `walkPS_sound` returns `PendInv` for the result (the base case returns the invariant it holds).
- The row is retained across declarations and survives flush like every other: `PendRow.agree`
  (`St.Inv.stable`; from `PSem.agree`: `PSem` reads the model at the subject, the root and the
  pending arguments only: `fvarsOk_congr`, `eval_congr_M` under `updS`, `WD_congr_M`) and
  `PendRow.push` (`St.Inv.mono`).
- The row holds at every depth of the key because the computation does not depend on the
  depth (16.2); nothing new.
- New contract `InfPFnS` (`InfFnS` and the origin's invariant); `dropOg`, `InfPFnS.drop` give
  the old `inferS` and its theorem `inferCheckS_sound` unchanged for every caller.

**Reach in L1.** A head whose type comes from the memo with an origin is a thunk over an
application (a `let`-bound or β-bound partial application `g := f a` used as `g c`), or an
application value typed through its origin's thunk. Value spines are flat, so `APP(h, as)`
with a non-thunk `h` starts without origin as before. Smoke (§20.2): `(fun x y => x) P` as a
thunk gets `(lamTy, origin with one pending argument)` in `tyf`; `g Q` with `g` bound to it
is typed `Prop` from that entry.

**Not done.** The memo-free machine (no memo, nothing to store). The composed origin
(`substVs` of an origin's arguments by the outer ones, `NM_LSUB >= 2`): needs `PSem` closed
under composition of substitutions (`updS` of `updS`); A9.2 says it never fires on cslib.

### 20.3 Readers' descent through λ/`let` nodes and at `∀`-typed variables. PROVED (both machines), as the reader on the readback

```
is_proof(v):  r = read_proof(v, 8)                      -- 18.2, the head reader
              r unknown -> r = datum(proofPW(rb(v)))    -- NEW (readProofRb): con-leche's reader on the readback
              r known -> r;  else memo prf, cheap filter, full rows (unchanged)
proofPW(λ _. b) = proofPW(b);  proofPW(let _ := _; b) = proofPW(b);  proofPW(f a) = proofPW(f);  else headProofPW
```

`readProofRb_sound`: "proof" gives `PtAt v.rb`, directly from con-leche's `prf_core` (the
head reader's soundness already went through `proofPW` of the readback). "Not a proof" has no
claim. Covered now, in L1: a λ-closure, a thunk over a `let`, a thunk or λ whose body's head
is bound in the frame (the readback has the slot's value there), a variable whose type is a
`∀`-closure or any value whose readback `typeSortPW` reads (it peels the `∀`s). Smoke §20.3.

**For the prototype (L2, not proved here):** `term_class_node(node, frame)` must COMPUTE
`proofPW(rb(THUNK(node, frame)))`. It can do so without building the readback, because
`proofPW` follows one path: `λ`/`let` to the body (binder depth `k + 1`), an application to its
function, and at the end of the path
`BVAR i`, `i < k` → unknown; `BVAR i`, `i >= k` → the reader on the frame's slot value
`i - k`; a constant (levels instantiated by the frame's instance), a sort, a `∀`, a literal, a
projection → `headProofPW`. The equation "this walk = `proofPW ∘ rb`" is the commuting lemma
18.2 asked for (`proofPW` against `instantiateList` at depth `k`, by induction on the node,
from `instantiateList_bvar_of_get` and `proofPW_mkAppN`; for the type of a variable the same
for `typeSortPWGo`); it is a statement about two pure functions, no model. NOT proved; the
exact obstacle is only its size (`typeSortPWGo` has three helper recursions). Until then the
proved rule is the one on the readback.

### 20.4 `IO_VAL` at a projection head of the spine walk. PROVED (stateful)

```
app_rule(APP(h, as), APP(h', bs)):  |as| = |bs|, heads convertible (unchanged), then
   t = infer_val(h)       (cheap grade, memo tyio)   if h is a PROJ           -- NEW (headTyS)
     = infer_val_full(h)                              otherwise (a type VALUE; else untyped args, unchanged)
   spine walk of the argument pairs from t (unchanged)
```

No restatement of `SpSem` was needed (18.7 expected one): its clause is already conditional
on both prefixes not being the point. `SpSem.baseIO`: at an io-neutral head (`ioNeutral`; a
projection is) the cheap claim `IORelN` is "the point, or a member of the graded type", which
is the invariant's base. The walk's steps are unchanged. In the code the head-type function
of `appRuleS`/`stuckStepS`/`deltaPhaseS`/`lazyStepS` now has the contract `HdFnS` ("a type
value it returns starts `SpSem` against any convertible head"; `InfFnS.hd`, `headTyS_fn`).
The same lemma covers ANY io-neutral head (a constant, a variable: there the cheap and the
full type are the same value). Memo-free machine: unchanged (full inference).

### 20.5 The two entry-rule candidates of 19.4 for the closure congruence. No new rule: both ARE the proved rule

`same_closure`'s entry premise is `infer_val_full(p)`, `infer_val_full(q)` (17.2). The two
candidates of 19.4 are behaviours of that function in the stateful machine, so they are
covered by `sameClosS_sound` as it stands:

1. "A `tyf` hit when the entry was typed before": `inferS` is the memoised function; the hit
   is the row read at the reader's depth (16.2). Cost: one lookup per differing entry.
2. "An application entry typed through its origin's node" (`NM_ORGTY`): `inferS` at an `APP`
   with a usable origin types `THUNK(node, frame)` (19.3); with 20.1 more applications have
   origins, with 20.2 a thunk entry's type keeps its origin.

A rule that DROPS an inference (e.g. `conv_t(p, q, 0)` alone, or "both entries have the same
origin node, compare their frames" without typing the entries) is not provable for the reason
of 17.2: the grading of an entry is not implied by the grading of the closure, and every
verdict is conditional on it. The recursion `same_origin` → `same_closure` on the two origin
thunks (18.5) is the provable form of the second.

### 20.6 Status of stage 7

| item | state | where |
|---|---|---|
| origin write sites: β (all nested), ζ, force, δ, walk codomain, walk root body, `infer_lam` body | proved (stateful) | 20.1; `NM/Orgs.lean`, `putOrgs`, `RecFnS` |
| other evaluations (`∀` inference, `let` inference, `check_lam`, conversion rules, cheap grade, ι right-hand sides, domains) | hooked in stage 8 (21.1), except the walks listed there | 21.1 |
| reduced `loop-unfolded-once` | replayed: accepted; out of fuel without the origin table | 20.1; `NM/Smoke.lean`, `NM/SmokeData/` |
| origin of a substituted λ-type in the type memo | proved (stateful): `tyf` holds `(type, origin)`, keyed by the SUBJECT | 20.2 |
| composed origins (`NM_LSUB >= 2`); lookup of an origin by the closure alone (`lso[s]`) | not proved | 20.2 |
| readers through λ/`let`, `∀`-typed variables | proved on the readback (both machines); the node walk's equation with it is L2, not proved | 20.3 |
| `IO_VAL` at a projection head of the spine walk | proved (stateful) | 20.4 |
| cheaper entry rule of the closure congruence | the two candidates are the proved rule; dropping an inference is not provable | 20.5 |

Still open from 18/19: cheap typing at an applied λ (18.6, not provable), `IO_BODY`, `IO_VAL`
at `conv_u` and at a bound variable (18.7, blocked by 18.6 item 1), early stop of the spine
walk (18.7), `eagerReduce`, the scans on hash-consed terms (16.8).

## 21. Stage 8: the origin write sites of X', the in-progress guard, the node-walk reader; what X assumes (PROTO-REPORT A10)

The authoritative status table is section 9.0. `nm_model`, `nm_modelS` on `propext`,
`Classical.choice`, `Quot.sound`; 0 `sorry`. Smoke: `NM/Smoke.lean`, section "§21.2".

### 21.1 Origin write sites: the rest of inference, conversion, ι and the cheap grade. PROVED (stateful)

Same pattern as 20.1 (`rc e fr` with `RecFnS`: it keeps the invariant wherever `EvOk env d e fr`;
it returns nothing). The hook is now a parameter of every rule function below; the knots pass
`rcS P = fun e fr => putOrgs P (orgsOf e fr)` and, at `evalHeadArgs`,
`rhS P = fun e fr => putOrgs P (orgsHA e fr)` (`NM/S/Whnf.lean`; `rcS_fn`, `rhS_fn`).

| evaluation (prototype bit of `NM_ORGW`) | where | lemma for `EvOk` |
|---|---|---|
| head and arguments of a thunk spine in inference (`evalHeadArgs` in `infer_step`; 128) | `inferStepS`, thunk case: `rh e (inst, slots)` | `EvOk.of_thunk` |
| `∀` inference: domain, body (256, 64) | `inferPiS` | `Clo.evOkDom`, `Clo.evOk` |
| `let` inference: value, declared type, body (256) | `inferLetS` | `EvOk.letVal`, `EvOk.letTy`, `EvOk.letBody` |
| `check_lam`: both domains, body, codomain (256, 64) | `checkLamS` (and `checkLamS_clos`) | `Clo.evOkDom`, `Clo.evOk` |
| conversion: `∀`/`∀` domains and bodies; typed λ rule: domain, codomain; two λs: domains, bodies; spine walk: domain, codomain (256, 64) | `convPiS`, `extRuleS`, `lamsRuleS`, `spineTS` | the same |
| the full walk's domain (64) | `walkPS`, both cases (the domain under the SUBSTITUTED frame; the root's `dom0` is not hooked) | `Clo.evOkDom` |
| `infer_lam`'s domain (64) | `inferLamS` | `Clo.evOkDom` |
| ι: the rule's right-hand side under the frame of parameters and fields (32) | `iotaFireS` (through `appStepS`, `coreStepS`) | built in `iotaFireS_sound` from the rule's `stripLams` facts |
| cheap grade: codomain of `tel_apply`; domain and body of a `∀` (256) | `walkIOS`, `inferPiIOS` (through `inferIOStepS`) | `Clo.evOk`, `Clo.evOkDom` |

Threaded through: `lamRuleS`, `convUStepS`, `appRuleS`, `etaRuleS`, `stuckStepS`, `deltaPhaseS`,
`lazyStepS`, `extMoreS`, `moreStepS` (one more parameter and one more hypothesis each; no proof
changed otherwise).

**Still not hooked** (same pattern; each needs `rc` threaded through one more family of
functions; A10.2 measured none of them separately): projection type walks (`inferProjS`,
`inferProjIOS`, `formerSortS`, `projGuardS`, `guardRowsS`), the ι certificates' telescope
(`certWalkS`, `iotaCertsS`), `unit_like`'s walks (`unitFieldsS`, `unitLikeS`), `case3S`, the
root domain `dom0` of the λ-type walk, a record's top-level `eval` (`engineRecordS`). So:
L1's origin set now contains what the prototype's mask 511 writes at bits 1, 2, 4, 8, 16, 32,
64 (except `dom0` and the walks just listed), 128 and, of 256, `inferPi`/`inferLet`/`check_lam`,
the conversion rules and the cheap grade's `∀` and telescope. X' = X is reached for those
bits; the prototype must leave the listed walks out of its mask (or the hooks be added) for
"X' writes a subset of L1".

Two differences that remain by construction (both "fewer or other origins", 21.4 items 3, 6):
L1 evaluates ALL of a thunk spine's arguments in `infer_step` (`orgsHA`), the prototype only
those the codomain mentions; L1 has no `ev` memo.

### 21.2 The in-progress guard of the closure congruence (`NM_SIP`). PROVED (stateful): a guard carries no claim

```
state:  sip : list of pairs of values          (no row: St.Inv does not mention it)
        sipOn : bool, default true             (false: the machine without the guard; for measurement and the smoke test only)
conv_t(a, b): ... same_closure(a, b) under guard(a, b); false -> same_origin(a, b) under guard(a, b) ...     (sameCS)
same_closure(x, y) under g:   same node and instance -> g(entry loop over the two frames);  else false      (sameClosS)
same_origin(a, b) under g:    (ta, tb) = the two origin thunks (18.5) -> same_closure(ta, tb) under g        (sameOrgS)
guard(a, b)(c):  sipOn false -> c
                 (a, b) in sip -> false                              -- "not established by this rule"; the other rules decide
                 else push (a, b); r = c; sip := the stack before; r -- restored also when c ends "out of budget"
```

- The key is the pair of VALUES given to `conv_t` (for an application: the application
  values, not their origin thunks), ordered, as in the prototype (`sip[k] == (a, b)`); the
  stack is restored on every exit that returns (result or out of budget), as the
  prototype's `truncate` after `same_entries` returns either way.
- One difference from the prototype's placement, without effect: the prototype tests the
  stack only when some entry pair differs; L1 tests before the loop. A pair on the stack has
  a differing entry (frames do not change, there is no union-find in X), so the two agree.
- **Contract** (`GdFnS I gd`): for every attempt `c` and proposition `Q`, if `c` keeps the
  invariant and its `true` gives `Q`, so does `gd c`. `sameClosS_sound`, `sameOrgS_sound`
  hold for every such guard; `sipGuard_spec` is the instance (`St.Inv.sip`: the invariant
  ignores the stack). `GdFnS.id` is the machine without a guard. Nothing about termination is
  claimed or needed: the guard turns "fuel error" into "the other rules decide".
- Memo-free machine: no state, no guard (it runs out of fuel on such a cycle).
- **Smoke** (§21.2 of `NM/Smoke.lean`): `a = G₁ x`, `b = G₂ x` with origins
  `(#1 #2, [p, G₁, x])`, `(#1 #2, [q, G₂, x])`, `p = fun y => G₁ y`, `q = fun y => G₂ y`, `x` the
  fresh variable the λ rule opens `p`, `q` at. `conv_t(a, b)`: with the guard `false`
  (fuel 40); with `sipOn = false` a fuel error at fuel 40 and at 200. The cycle is
  `same_origin(a, b)` → entries `(p, q)` → `conv_u` → two λs (`lamsRule`) → bodies
  `(a, b)` → `conv_u` → `conv_t(a, b)` → `same_origin(a, b)`. (The prototype's instance goes
  through the typed rule at a partially applied constructor, A10.2; the same mechanism.)

### 21.3 The node-walk reader (`fast_class`). Term side PROVED (`NM/NodeRead.lean`); type side: statement

```
nodePW(e, inst, slots, k):                 -- term_class_node: the head of node e, k binders deep
   LAM(_, b) / LET(_, _, b) -> nodePW(b, k + 1);   APP(f, _) -> nodePW(f, k)
   BVAR j, j < k -> unknown;   BVAR j, j >= k -> rd(slots[j - k])  (unknown if absent)
   CONST(c, us) -> headProofPW(CONST(c, us[inst]));   SORT / PI / literal -> never a proof
   PROJ(S, j, _) -> headProofPW(PROJ(S, j, _));   else unknown
valPW(n, v):                               -- fast_class; n bounds the chain of heads and slots
   THUNK(e, i, s) -> nodePW(e, i, s, 0) with rd = valPW(n - 1);   LAM(_, b, i, s) -> nodePW(b, i, s, 1)
   APP(h, _) -> valPW(n - 1, h);   CONST -> headProofPW;   VAR(_, ty) -> typeSortV(ty)
   SORT / PI closure / literal -> never;   PROJ -> headProofPW;   dummy -> unknown
readNode(v) = verdict(valPW(8, v))
```

Proved (pure functions, no model):

- `nodePW_rb`: if `rd` answers `proofPW` of the readback on every slot, then
  `nodePW e i s k = some pw → proofPW ((e[i]).instantiateList (rbs s) k) = some pw` (induction
  on the node; the bound-variable case is `instantiateList_bvar_of_get` + `rbs_closed`).
- `valPW_rb`: `valPW n v = some pw → proofPW (rb v) = some pw` for `v` well formed, resolved
  and in scope. `readNode_rb`, `readNode_eq`: where the node walk answers, `readProofRb` and
  `readProof2` give the same answer, both answers. `readNode_sound`.
- `readProof_rb`, `readProof2_eq_rb`: the head reader of 18.2 agrees with the reader on the
  readback in BOTH answers, so on good values **`readProof2 = readProofRb`**: the function L1
  calls in `is_proof` is `verdict ∘ proofPW ∘ rb`, and the head reader and the node walk are
  two ways to compute it.

So the L2 obligation for the term side is only "the Pancake loop refines `valPW`" (the
prototype's `term_class_node`/`fast_class` are `nodePW`/`valPW` literally, with `const_class`
= `headProofPW` at a constant and `proj_class` = `headProofPW` at a projection; a per-value
flag cache and `pd_state` are memos of a pure function). `is_proof` is NOT rewired to
`readNode`: `readProof2` answers whenever `readNode` does, with the same answer.

**Type side, not proved; precise statement.** `valPW` at a variable calls `typeSortV`
(18.2: a sort; a variable of type `Sort u`; a constant-headed spine). The prototype's
`applied_type_class(ty, 0)` answers on more type values: a `∀`-closure and a thunk over an
application (`type_class_node`: peel the `∀` nodes counting `d`, then the head of the
residual), a variable-headed application (`var_applied_class`). Needed:

```
typeValPW(ty) = some pw  →  typeSortPW(rb ty) = some pw        for ty good
   where typeValPW mirrors applied_type_class / type_class_node / var_applied_class / head_type_class
```

Lemmas this needs, none hard, each a commuting of `instantiateList (rbs slots) k` with one
helper of con-leche's reader: (a) `typeSortPWGo` peels `∀` nodes: the instantiated node is a
`∀` exactly when the node is (a slot's value at the head position is the only exception:
`applied_type_class(v, n)` continues on the value with `n` pending arguments, which is
`typeSortPWGo` on `mkAppN (rb v) args`); (b) `getAppFn`/`numArgs` of an instantiated spine
whose head is not a slot are those of the node (`typeSortPWGo_other` is the entry);
(c) a telescope-bound head (`i < d`): `binderDom` of the instantiated root is the
instantiated `binderDom`; then `n` syntactic `∀`s and a sort, which instantiation preserves
(`peelPisW` at a `∀` is `peelPis`; `unwrapIdDefs` is the identity at a sort); (d) per
constant, the cached `(pi_arity, res_sort)` is `residualPW (peelPisW n type)` WITHOUT
identity-wrapper unfolding: where con-leche unfolds a wrapper the prototype answers
"unknown" (fewer answers). Estimated 250 lines. Until then: the prototype's type-side
answers are covered at L1 by `readProofRb` (the same answer by the statement above, not by a
Lean theorem), and a wrong "not a proof" there has no claim; only a wrong "proof" would
matter, i.e. the statement restricted to `pw.isProp`.

### 21.4 What X assumes without a Lean statement (A10.5), item by item

| # | item | status | detail |
|---|---|---|---|
| 1 | in-progress guard of `same_closure` | **proved at L1** | 21.2 |
| 2 | `fast_class = readProof2` | **term side proved at L1**; type side an L2 statement | 21.3 |
| 3 | an `ev` hit under a writing site does not revisit nested applications | **L2 refinement** (fewer origins) | below |
| 4 | `NM_ORGTY` reads `tyt` by the origin's key | **proved at L1** | below |
| 5 | `SPTEL` (telescope walk of `app_rule`) | **L2 refinement**; readback identity proved, value identity stated | below |
| 6 | node walk of inference against the value walk (PO-35) | **L2 refinement up to convertible type values**; the alternative in use is proved | below |
| 7 | `tick` placement; `pi_of`/`sort_of` at a "Pi-like" type; the guard walk's loose-variable test | decided in 18.8: no claim / unreachable / same function | 18.8 |
| 8 | the entry `(l0, a)` left out of σ when the root's body does not mention its variable (A10.1) | **L2 refinement**: `substVs` never looks the level up | below |

3. **`ev` hit.** L1 writes `orgsOf(node, frame)` at every evaluation; the prototype writes,
   at an `ev` hit, the top entry only. Every origin the prototype writes is one L1 writes at
   the same call (same node, same trimmed frame). Soundness does not depend on which are
   written: each rule lemma is proved for EVERY hook with `RecFnS` (in particular the hook
   that writes a sublist: `putOrgs_spec` needs only that each written entry is good), and
   the state invariant survives dropping entries (`St.Inv.weaken`; every theorem holds for
   every `Policy`). Not a Lean statement: "the prototype's table is L1's under some policy"
   is false as stated, because a `Policy` is a function of the state and the prototype's
   choice depends on the `ev` memo, which L1 does not have. What L2 needs: its own hook
   satisfies `RecFnS` (immediate from `orgs_good` for a sublist), and the knots
   (`inferPS`, `checkS`, `convTS`, `whnfCoreS`), which today fix `rcS P`, taken with `rc` as a
   parameter (mechanical: `rcS P`/`rhS P` occur at 8 call sites of the definitions). The order matters for completeness
   only ("first origin wins").
4. **`NM_ORGTY` key.** L1 (`inferPS`, 19.3/20.2): an application value with a usable origin
   is typed as `THUNK(node, trimmed frame)`, whose `tyf` key is that thunk VALUE, i.e. the
   prototype's `tyt` key `(frame, node)`; the origin entry holds the trimmed frame
   (`orgsOf` stores `trimFor`). The row read is the thunk's own (`orgThunk_spec`: equal
   readbacks). L2 needs only what every table needs: equal ids iff equal values
   (hash-consing), here for frames.
5. **`SPTEL`.** L1's `spineTS` evaluates the codomain to a `∀`-closure
   `PI(ty', b', inst, trim(a :: slots))` and then the next domain under that TRIMMED frame;
   the prototype keeps `(∀ node, frame, pending arguments)` and evaluates the domain under
   the untrimmed frame. Proved: the two domains have the same readback (`trimFor_rb`), and
   every claim of the walk is about readbacks, so the steps of `spineTS_sound`'s proof (the domain's readback
   equation and its side conditions) are the ones a proof of the telescope form needs; that
   proof is not written. Not proved: that they are the same VALUE, which is what "same
   function" needs (`conv_t`'s identity test and cache keys see values). Statement for L2:
   `FV(e) ⊆ FV(e') → eval e (trimFor e' fr) = eval e fr` (by `eval`'s induction; needs
   `trimFor e (trimFor e' fr) = trimFor e fr`, a statement about `nmask` under inclusion of loose
   variables that was not checked here, in particular where a mask overflows). PO-35 already
   says "identical whenever the trimmed frames coincide, same terms otherwise". Cheapest
   provable alternative if the identity fails somewhere: a second L1 function `spineTelS`
   with the same soundness proof.
6. **PO-35 (inference on nodes).** L1 types VALUES: `infer_step` at a thunk over an
   application evaluates head and arguments (`evalHeadArgs`) and walks the argument values;
   a lazy argument is `THUNK(node, frame)`, whose `tyf` entry is the prototype's
   `tyt[(frame, node)]`; a strictly evaluated argument is typed through its origin
   (item 4), which is that node unless the value had an earlier origin; then L1 types the
   earlier thunk: same readback, a possibly different but convertible type value. So the
   prototype's node walk computes L1's function up to the choice of origin; verdicts can
   differ only through value identity of types (a `check_arg` shortcut, a cache hit),
   never in soundness. No L1 change; L2's simulation relation must be "types equal up to
   `rb`", not "equal values", at this point.
8. **σ without unused entries.** L1's `σ' = (l0, a) :: σ` always; the prototype omits the
   entry when the root's body does not mention its variable (it has not evaluated `a`).
   `substVs` looks up a level only at a `VAR` of that level; the body's type has none, and
   no later root is deeper (19.1 item 2). Lemma for L2: `substVs` is unchanged by removing
   an entry whose level does not occur in the value (induction on the value; not stated in
   Lean).

### 21.5 Status of stage 8

| item | state | where |
|---|---|---|
| origin write sites of X' (bits 32, 64, 128, 256) | proved (stateful) except projection type walks, ι certificates, `unit_like`, `case3`, `dom0`, record top | 21.1 |
| in-progress guard | proved (stateful); smoke case | 21.2 |
| node-walk reader | term side proved, `readProof2 = readProofRb` proved; type side stated | 21.3 |
| A10.5's unstated assumptions | 2 proved, 1 half proved, 4 L2 refinements with the lemma named, 1 decided earlier | 21.4 |
