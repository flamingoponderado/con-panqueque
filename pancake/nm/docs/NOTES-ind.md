# Inductive blocks (slice `ind`)

UNVERIFIED.  The record `{"inductive":{"ctors":[..],"recs":[..],"types":[..]}}` is no longer installed
on trust: it is checked by a port of con-leche's arm `.indDecl` of `checkDeclKind`
(`ConLeche/Kernel/CheckDecl.lean`) and of everything it calls in `ConLeche/Kernel/Inductives/*.lean`,
with the parser side (`ExportC.lean` `validateIndF`, `indBlockOfF`).  The order of the checks is
con-leche's; where two checks were swapped or merged, both give the same verdict class (see (b)).

Files: `fe/4ind.pkt` (reader, block arrays), `src/72_ind0.pk` (cells, leaves of the rewriter, telescopes), `72_ind0q.pk` (closed judgements, head reduction),
`72_ind1.pk` (validation, block shape, rows), `72_ind2.pk` (entry, formers, constructors),
`72_ind3.pk` (positivity), `72_ind4.pk` (classes, generated recursors), `72_ind5.pk` (driver, flags,
stream comparison, iota readings).

## (a) Correspondence

| con-leche | here |
|---|---|
| `ExportC.validateIndF` (unsafe: declined; partial / mixed flags; numParams disagreement: declined; `all` lists; listed constructors: duplicates, count, `cidx`, `induct`, field count against the telescope; recursor counts unless a record declares nested occurrences) | `ind_validate` (72_ind1) |
| `ExportC.indBlockOfF` (constructors in the types' order, rP / mI of a recursor) | `ind_validate` (ICT), macros `IRP`, `IMI` |
| `Declaration.names` of an `indDecl` (types, ordered constructors, recursors) | `ind_decl` (72_ind2): `rk_decl_begin` / `rk_decl_end`, phase-1 `rk_note_name` / `rk_note_expr` |
| `indParamsOk` | `ind_check` |
| `readBlock` / `readBlockShape`, `recTargetOf`, `blockMemberCounts`, `blockCounts`, `blockGroups`, `ctorMember?`, elim / large | `ind_read_block`, `ind_rec_target`, `ind_ctor_member` |
| `BlockShape.flagsAt`, `derivedFlags` | `ind_flags_at` |
| `checkBlock` (names distinct, no member at a `Bool` constructor's name) | `ind_check_block` (72_ind5) |
| `blockIsRec`, `piDomsMentionAny` | `ind_block_is_rec` |
| `reduceMembers`, `reduceMember`, `declinedAtDefinition`, `reducedFormer`, `whnfTelescope`, `closeTelescope` | `ind_reduce_member`, `ind_reduced_former` |
| `familyTelescope` | `ind_family_tele` |
| `checkBlockInds`, `checkBlockTele`, `checkSumTele`, `checkBlockAgree`, `checkBlockDomsAt`, `withSort`, `consBlockInds` | `ind_block_inds`, `ind_inst_type` |
| `checkBlockCtors`, `checkSumCtor`, `structCtorResidOk`, `checkStructDomsAt` | `ind_block_ctors`, `ind_sum_ctor` |
| `checkStructFieldSortsI` | `ind_field_sorts` |
| `blockNestCtx`, `nestHoles`, `boundedProp` | `ind_nest_ctx` |
| `checkBlockClasses`, `classRead`, `classReadSlots`, `classReadMinor`, `classOfMotiveVar`, `classNPcOf`, `classKeyOf`, `classMajors`, `targetMajorOf`, `targetCtorsOf`, `targetOutsideInst`, `targetMajorPins` | `ind_block_classes`, `ind_class_read`, `ind_class_of_var`, `ind_outside_inst` (72_ind4) |
| `checkBlockPositivity`, `nestUniform`, `nestUniformOk`, `nestRootCanon`, `nestRoot`, `checkAbsCtorSortsAll` | `ind_block_positivity`, `nest_out_sorts` (72_ind3) |
| `nestCtors`, `nestCrest`, `nestCanonCrest`, `nestKeyMap`, `nestFields`, `structUsedLater`, `nestResHead`, `nestCtorNf` | `nest_ctors` |
| `nestPos`, `nestHoleAt`, `nestCont`, `nestContainer`, `nestCtorEntry`, `nestInstType`, `nestContKey`, `nestContNew`, `nestWalkStack`, `nestFrameMates`, `nestGrowGroup`, `nestAcceptGroup`, `nestFrame`, `nestGroupCtors`, `nestFrameSorts`, `familyKeyCheck(s)`, `checkSpineAt` | `nest_pos`, `nest_cont`, `nest_container`, `nest_inst_type`, `nest_cont_key`, `nest_cont_new`, `nest_frame`, `ind_family_key_check`, `ind_all_of` |
| `nestHoleImg`, `replaceFVars`, `replaceApps`, `nestCanonSub`, `phApp?`, `nestPhs`, `eraseFVarTys`, `targetAbs`, `instantiateLift`, `dropVars` | one walk `rw_go(op, e, c)` (60_xo) for all of them but `dropVars` (`ix_drop_vars`); what an operation does with a node by itself is in `rw_lf` (`rw_lf_bv`, `rw_lf_lv` in 60_xo, `rw_lf_fv`, `rw_lf_ct` in 72_ind0, `rw_lf_q` in 72_ind0q, `nest_hole_img` in 72_ind3); `nest_phs` |
| `nestSeeds`, `classSeeds`, `nestSeedOf` | `ind_class_seeds`, `ind_nest_seed` |
| `blockTables`, `projMembers`, `structProjBodies` | `ind_proj_bodies`, `ind_inst_table` (written at the end) |
| `checkBlockTail` | `ind_check_block` |
| `blockFlagsCheck`, `memberFlagsCheck` | `ind_flags_check` |
| `checkBlockBound`, `checkBlockIdxSorts` | `ind_block_ctors(0)`, `ind_block_idx_sorts` |
| `consBlockCtors` | `ind_inst_ctors` |
| `blockNestedBit`, `nestKindsFlat` | cell `I_NONFLAT`, `I_NESTED` |
| `genRecCheck`, `targetRecPins`, `blockRecLpsOk`, `blockRecNameSetOk`, `classStreamRecs`, `blockLargeElimAllowed` | `ind_gen_rec_check`, `ind_rec_pins` |
| `classesNfs`, `targetMajorNfs`, `targetClassMatch`, `targetParamsDefEq`, `targetHoles` | `ind_classes_nfs`, `ind_class_match`, `ind_params_defeq` |
| `classesCtors`, `classCtorOf`, `classMinorSlot`, `classFieldsOf`, `classFieldsAgree`, `classNodesAgree`, `classLeafAt`, `targetK53`, `targetPiDomsWith`, `targetCtorAt` | `ind_classes_ctors`, `ind_class_ctor`, `ind_k53` |
| `classFormerTy`, `ClassGen.major`, `motiveTy`, `ihParts`, `minorTy`, `prefixBinders`, `classGenRecTy`, `classGenRule`, `closeLams` | `ind_gen_prefix`, `ind_gen_major`, `ind_gen_motive_ty`, `ind_gen_ih_parts`, `ind_gen_minor_ty`, `ind_gen_rec_ty`, `ind_gen_rule` |
| `classRecTysOk`, `classRecTyOk`, `classRecTyCheck`, `classConstOk` | in `ind_gen_rec_check` |
| `classFeR`, `consBlockRecsBare(F)` (the recursors without rules) | SHADOW constants: `ind_inst_shadow`, `ix_shadow` |
| `classRecOf`, `classRecsRulesOk`, `classRulesOk`, `classRuleCheck` | in `ind_gen_rec_check` |
| `streamKCheck`, `recKExpected`, `noRules` | `ind_stream_k`, `ind_no_rules` |
| `streamRecsCheck`, `ruleOut`, `streamRulesShape`, `streamNestedOk`, `generatedFire`, `auxRuleFire`, `streamRecCompare`, `recTyCheck`, `recTyOpened`, `recDomsAt`, `streamRulesCheck`, `ruleBinds`, `ruleAgree` | `ind_stream_recs`, `ind_stream_nested_ok`, `ind_rec_ty_check`, `ind_rule_agree` |
| `env.pushDelta (blockConstants p0) Q`: `blockFormers` / `blockCapsAt`, `blockCtors`, `blockRecs` / `recFire`, tables | `ind_inst_type`, `ind_inst_ctors`, `ind_inst_rec`, `ind_fire`, `ind_inst_table` |
| `blockReadsOk`, `recReadsOk`, `ruleReadsB`, `iotaFrame`, `iotaPartsOf`, `minorsOf`, `iotaPartsAt`, `iotaPartsRel`, `paramsAnnEq`, `annEq`, `annIdent`, `annIdentVal`, `annWitness`, `Expr.lvlEq` | `ind_block_reads`, `ind_rec_reads`, `ind_rule_reads`, `ind_ann_eq`, `ind_ann_ident`, `ind_ann_witness`, `ix_lvleq` |

### The record's fields: where each one ends

Every field the earlier installer copied from the stream:

| Field | Now |
|---|---|
| type `name`, `type`, `levelParams` | checked: `rk_const_val` (in the environment before the block), telescope ending in a sort (`checkSumTele`), parameter domains agree across members, one universe; a def-headed former is compared with its reduct.  The row stores the declared type, as con-leche does |
| type `numParams` | checked: `indParamsOk`, constructor / recursor telescopes; the row's np is the block's nP |
| type `numIndices` | NOT read (con-leche: no input of the check).  The row's nIdx is COMPUTED from the type's telescope (`blockMemberCounts`), for a def-headed former from the first recursor's counts, themselves checked against the generated recursor |
| type `ctors` | parser validation; the row's list is the COMPUTED group (`blockGroups`: constructors by the head of their result), and `targetRecPins` requires it to be the records' order |
| type `all` | parser validation: must be the block's type names.  Kept in a side table for mutual blocks (`ind_all_put`) from the checked names |
| type `hasEta` | checked (`blockFlagsCheck`); CF_ETA is COMPUTED: one constructor, no index, block not recursive (`blockIsRec`, computed), and the flag (or, without flags, the derived one) |
| type `hasProjections` | checked (`blockFlagsCheck`); the projection table (CF_TBL, bodies) is COMPUTED from the checked constructor type, only for a member with the flag (derived: one constructor, no index) |
| type `isK`, `isImpredicative`, `hasLargeElim` | checked (`blockFlagsCheck`), `isK` against the generated recursor's K (`recKExpected`), `hasLargeElim` against the recursors' level parameters |
| type `isRec`, `isReflexive` | NOT read (con-leche: not read) |
| type `numNested` | only switches off the parser's recursor-count check, as in con-leche |
| type `isUnsafe` | true: declined |
| CF_NEVERZ | COMPUTED from the declared type's sort |
| ctor `name`, `type`, `levelParams` | checked: `checkSumCtor` (`rk_const_val`, result shape, parameter domains against the former's, field universes), positivity |
| ctor `numFields`, `numParams` | checked against the telescope (parser) and nP (`indParamsOk`) |
| ctor `cidx`, `induct` | checked by the parser validation when present; the row's inductive is the COMPUTED group's member |
| rec `name`, `levelParams` | checked: `targetRecPins` (generated names, generated level parameters) |
| rec `type` | checked: `rk_const_val`, then definitionally equal to the GENERATED type (`classRecTyCheck`), then binder by binder (`recTyCheck`) unless it is the same node; for an auxiliary recursor the major's shape syntactically (`streamNestedOk`).  The row stores the stream's type (con-leche stores it) |
| rec `numParams`, `numMotives`, `numMinors`, `numIndices` | only through rP and mI, checked equal to the generated ones (`classRecTyOk`) |
| rec `k` | checked equal to the generated recursor's K (`streamKCheck`); CF_ISK is that value |
| rec `rules` (`ctor`, `nfields`, `rhs`) | checked: one per constructor of the class in order with its field count (`streamRulesShape`; none when the flags say no large elimination), binds rP + nfields lambdas (`ruleBinds`), right-hand side = the GENERATED one syntactically or else by type and definitional equality in the environment of the bare generated recursors (`ruleAgree`).  The rule rows store the stream's right-hand side stripped of its lambdas, as before |
| rule firing data of an auxiliary recursor (levels, leading arguments) | COMPUTED from the checked type (`recFire`), as before |
| rec `all` | parser validation |
| rec / ctor `isUnsafe` | not read (con-leche: not read) |

No unchecked stream field is installed.

## (b) Deviations from con-leche's text

1. **One telescope's variables for two telescopes.**  con-leche opens two telescopes at fvars of the
   same indices with different annotations and compares domains (`checkBlockAgree`,
   `checkStructDomsAt`, `recDomsAt`); its conversion identifies fvars by index.  The bridge of
   60_xo.pk wants one annotation per index within a judgement, so the second telescope's domains are
   taken at the FIRST telescope's variables (`ix_inst_pis`).  In `checkSumCtor` the fields are then
   opened below the former's parameter variables (whose domains were just found definitionally
   equal to the constructor's): same judgements up to that conversion.
2. **Checks that cannot fail are not repeated**: the two `constsResolve env0` tests of `checkSumCtor`
   (env0 = env there, and `checkConstantVal` resolved the type), the "opened residual" test (implied
   by `structCtorResidOk`), `checkStructProjTable` (scoping of bodies derived from a checked
   constructor type; the structure is new), the closedness / level-parameter / resolution / sort
   tests of `recTyCheck` (made on the same node by `classStreamRecs`), the domains' resolution of
   `classRuleCheck`, `allLevelParamsDefined` of `checkAbsCtorSorts` (an internal error there),
   `blockRecNamesUnreserved` (no reserved name ends in `rec` / `rec_<n>`; the name tests follow).
3. **Recursors without rules are shadow constants.**  The environment `classFeR` (generated
   recursors, no rules) is modelled by fresh constant ids (K_REC rows with the generated type, no
   rules, not K); terms judged there are rewritten (`ix_shadow`).  The real recursor rows are
   written once, complete, after every check.  The shadow rows stay (unnamed ids above the input's
   names; `NM_FE_DUMP` lists them as extra `k6` rows).
4. **`classRead` opens the first recursor's parameters at the block's canonical parameter variables**
   directly; con-leche opens them at the recursor's own and moves the keys (`classKeyCanon`).  The
   keys are the same nodes; nothing else read there depends on the annotations.
5. **`classesNfs` membership** of a table entry's constructor in a class is tested by the stored
   constructor row (kind and inductive) instead of the class's list: the same set.
6. **Error order inside one check**: `nestInstType` tests the index telescope's occurrences and the
   sort in one walk (both `invalid`); `targetMajorOf` likewise.  No reject / decline change.
7. **Absurd counts**: a recursor prefix longer than its type's telescope is refused before
   allocation (con-leche: `classReadSlots` fails, same verdict); a def-headed former with a
   telescope claim of 2^24 or more binders is walked without storing (reject at the first reduct
   that is no Pi, else E_CAP).
8. Type rows keep the earlier installer's marker bit 32 (`hasProjections`); nothing reads it.

Limitations (not deviations of the algorithm):

* The engine's projection / eta rules need CF_TBL, written at the end of the block as con-leche's
  tables are.  A definitional-equality FAILURE the engine cached while the block was being checked
  (no table yet) is not invalidated; no judgement of a valid block is known to depend on it.
* A failed block ends the run (`fe_fail`); under NM_FE_KEEP the block's rows are unmarked
  (`ind_undo`) but shadow rows, pool space and the `all` side table are not reclaimed.

## (c) Engine entry points (all through `xe_*` of 60_xo.pk, fvar-opened telescopes)

| xe | where |
|---|---|
| `xe_sort_of` (infer + ensureSort) | `rk_const_val` (types, constructors, stream recursors); `ind_field_sorts` (fields, index binders, positivity normal forms); `nest_ctors` (a constructor at an instantiation); generated recursor types |
| `xe_whnf` | `ind_reduced_former` (def-headed formers, stored or of the block), `nest_pos` (every field type walked) |
| `xe_defeq` | reduced former against the declared; parameter domains across members and constructors; `ind_family_key_check`; `ind_params_defeq`; stream recursor type against the generated (whole, then per binder); stream rule against the generated (types, terms) |
| `xe_infer` | `ind_family_key_check` (container parameters), `ixe_check` (outside class parameters, class-match parameters, every generated rule in the shadow environment), `ind_rule_agree` |

`xe_infer_whnf`, `xe_ensure_sort`, `xe_has_type` are not used.

## (d) Not done / open

* `rk_name_rules`, `rk_decl_begin`, `rk_decl_end`, `rk_unresolved` are the pins slice's stubs: a
  block at a literal's name with another shape (`litShapeOk`: con-leche declines), reserved basis
  names in a block (`basisNamesOk`), the string gates, the sorry decline are theirs.  All remaining
  inductive-position differences from con-leche come from there.
* Phase 1 (`FE_PHASE = 1`) parses, validates and notes names / expressions; the driver never sets
  it yet (tested by forcing the path once).
* No proof; the port was compared with con-leche's binary only by verdicts (tests below).
* Performance: no dedicated tuning (see numbers).

## Tests and numbers

* `tests/cmp483.sh [BIN]`: the 483 arena files against the oracle: 460 agree, 23 differ (before:
  378 / 105).  The 23: pins-slice records (forged Nat operations at `False`, quotient records,
  axioms, unsafe / partial definitions, `Nat.pow` bound, a literal-shape decline and a basis-name
  reject at `inductive Nat`), and two literal parses (invalid UTF-8, upper-case hex).  Under parallel
  load a run can exit 3 with `mmap memory: File exists` (runtime, fixed mapping); rerun.
* `tests/ind_mut.sh [BIN]`: 17,069 mutants of the good files (record fields; single expression
  lines) against con-leche's binary: 16,920 same verdict class; 149 differ, none at an inductive
  check (95 quotient records, 41 `litShapeOk`, 5 `Quot.sound`, 1 basis name, 7 definitions at
  watched names).
* init-prelude, init, std, con-leche: accepted.  `NM_FE_DUMP` of init, std, con-leche: every row
  identical to the earlier installer's (plus the shadow rows).
* init, instructions: gcc build (`nmc`) 18.624 G -> 18.853 G; Flapjack build (`nm`) 25.710 G ->
  26.041 G (+1.3 %; 618 blocks).  87 recursor types and 108 rules of init are not the generated
  node and take the definitional-equality route.

## Edits outside the slice's files

* `fe/3rec.pkt`: the trusted installer (`fe_rw`, `fe_tbl`, `fe_fire`, `fe_r_ctor`, `fe_r_rec`,
  `fe_r_type`, `fe_r_ind`) removed; `fe_record` still calls `fe_r_ind` (now in `fe/4ind.pkt`);
  `fe_rw` moved to `72_ind1.pk` unchanged.
* `docs/LAYOUT-CHANGES.md`: section "Inductive slice".
