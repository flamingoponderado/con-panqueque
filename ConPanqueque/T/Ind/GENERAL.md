# Generalizing the inductive path: survey

Status on 2026-11-27, commit 0be975b plus the work recorded at the end. The goal is general inductive
blocks: k members, one recursor per member, then nested blocks with auxiliary recursors.

The twin (`deps/con-ron/proof/ConRon/Arena/Inductives/*`, `Arena/Install.lean`,
`Arena/Frontend/ExportC.lean`) is general. So are the bridge (`Bridge/IndTail.lean`) and the pipeline
(`Pipeline/IndExt/*`). Every restriction listed below is in the Pancake port: the procedures and
their `SpecR` refinement proofs. A port procedure may hang wherever the twin goes on. So a
restriction costs completeness, never soundness: an unsupported block makes the program hang.

## 0. Findings that come before mutual blocks

1. **Recursive constructors hung, even in one-member blocks** (closed in the second round, see §5).
   Before, the generator supported only *ordinary* fields:
   * `ClassCtor.cfo_spec`: `classFieldsOf p [] …` hangs at a field that mentions a member.
   * `ClassCtor.cms_spec`: a minor slot with inductive hypotheses hangs.
   * `GenRule.cgr_spec`: "a constructor with ordinary fields".

   So `Nat` (`succ : Nat → Nat`), `List` and every recursive type hang. `ClassRead` (the pre-pass)
   already reads inductive hypotheses. What is missing is the generator's recursive branch:
   * `classFieldsOf`'s `.recursive` arm (`piBinders`);
   * `classFieldsAgree`, `classNodesAgree` (`targetK53`) and `classLeafAt`;
   * `ClassGen.minorTy`'s `ihsGo` (`ihParts`, `closeTelescope`);
   * `classGenRule`'s `callsGo` (`classRecOf`, `closeLams`).

   Almost every mutual block is recursive, since its members mention each other. So mutual support
   is of little use without this, and this work is effectively part of milestone 2.
2. **The prelude cannot pass the fold today.** con-leche's built-in prelude has six blocks:
   `Eq`, `Nat`, `Empty`, `False`, `And` and `Bool`. All have one member and one recursor, and none
   is nested.
   * `Nat` is recursive (finding 1).
   * `ki_spec` (`IndArm2`) hangs on blocks that hit a pinned basis block (`basisNameHit`: Eq, Nat,
     Empty, False). The twin compares those blocks with the pin (`pinListOk`); `andPinOk` does the
     same for `And` (`canonEqList`).

   The prelude runs through the fold first. So until both gaps are closed, the program accepts no
   input at all. This is independent of mutual or nested support.
3. **Other restrictions on the one-member path:**
   * a member stored at a definition hangs (`CheckBlock.rmFill`; the twin reduces it);
   * at most one projection table (`cbkInst`);
   * the recursor's target must be member 0 (`rc.tgt = 0`).

## 1. The block path, procedure by procedure

Legend:
* **G**: the spec is already general over the member, constructor and recursor lists.
* **1**: specialised to one member, one class or one recursor. Other counts hang, or the spec takes
  `p.members = [ms0]`, `p.recs = [rc]`, `g.cls = [m]` or `p.k = 1`.
* **U**: unnested only.

Effort scale:
* S: under 300 lines;
* M: 300 to 1000 lines;
* L: over 1000 lines of new Pancake and proof.

| Procedure (file, spec) | Twin | State | Generalization work | Effort |
|---|---|---|---|---|
| `cbkBody` (`CheckBlockK`, `cbk_spec`) / `cbk_spec_any` (`CheckBlockAny`) | `checkBlock` | 1 | Loops over members for the name, `Bool` and freshness checks, then calls the general sub-procedures. It reads the pass's pieces for k classes, k recursors and the tables. Hangs on the K-class and nested parts. | L |
| `CBKFacts` / `CBKRun` | (port facts) | 1 | The bounds and denotations hold for all members and recursors; `indRun_of_front` already derives them for all (`HMb`, `HRb`). The `crt` field is stated at the port's own twin decomposition (`ctbPre`, `gaPre`), so it changes when those do. | S (bounds), M (crt) |
| `cnn` (`CtorNames`) | `nameNodup (allCtors.map name)` | 1 | Fill the flattened constructor names of all members, then `ndg`. Member names also need `nameNodup`, which is trivial at k = 1. | S |
| Bool-name check, `envFind` of the declared name (inline in `cbkBody`) | `memberNames.contains bt/bf`, per-member freshness | 1 | A loop over members. | S |
| `rmFill` (`CheckBlock`, `rm_spec`) | `reduceMembers` | G (no member at a definition) | none for milestone 2 | – |
| `bi_spec` (`BlockIsRec`) | `blockIsRec` | G | none | – |
| `cps` (`CheckPass`, `cps_spec`) | `checkBlockPass` | 1 | Consumes `cbi` and `sumCtors` per member; hangs unless exactly one class sits at member 0. Generalize: k classes, one per member (`classSeeds` stays empty when unnested). | M |
| `cbi` (`CheckInds`, `cbi_spec`) | `checkBlockInds` | G since §7 (was: `members.length = 1` tested) | done (§7: `ctl`, `cag`, `cbn`) | – |
| `fSumCtors` (`SumCtor`) | `checkBlockCtors` | per member | The loop exists (§7: `sca`, `SumCtorsAll`), not yet called from `cps`. | S |
| `bn` (`NestCtx`) | `blockNestCtx` | G | none | – |
| `cbc` (`ClassPass`), `crd` (`ClassRead`), `cmj`/`tmo` (`TargetMajor`) | `checkBlockClasses`, `classRead`, `classMajors` | G, U (an outside inductive halts) | none for milestone 2 | – |
| `cbp` (`CheckPos`) with `nrt`, `nul`, `num`, `nt`/`np` (`NestPos`), `RFHole`, `NestCtors` | `checkBlockPositivity` | G over members, U (empty frame stack; `nestCont` hangs) | none for milestone 2. Nested blocks need container frames (`nestCont`, `nestKeyOf`, `NestCtorNf` keys). | L (nested) |
| `sd` (`Seeds`) | `classSeeds` | U (no seeds) | Nested: seeds for outside classes plus `nestSeeds`. | M (nested) |
| `kf1`/`kf2`/`kf3` (`KindsFlat`) | `nestKindsFlat` (`blockNestedBit = false`) | G | Nested: drop the check and carry `nested`. | S |
| `cfh` (`CtorsFresh`) | constructor freshness at `env1` | 1 (only `ms0.ctors`) | Run over the flattened constructors. | S |
| `bt` (`BlockTables`, `bt_spec`) | `blockTables` | G since §9 (`bta`, at most one table in all) | done: `bta` loops over members (§9 step 5); more than one table waits for `cbkInst`'s table loop. | – |
| `ctb` (`BlockTail`, `ctb_spec`) | `checkBlockTail` | 1 | Calls `bis`, `consCtors`, `cts`, `cst`. Generalize to k classes and recursors. | M |
| `bis` (`IdxSorts`) | `checkBlockIdxSorts` | 1 | A loop over members. | S |
| `consCtors` (`ConsCtors`, `csc_spec`) | `consBlockCtors` (per group) | 1 group | A loop over groups (members). | S |
| `cts` (`BlockTail`, `cts_spec`) with `ga` (`GenRecHead`), `kexp` (`StreamK`), `srr`/`srs` (`StreamChk`) | `checkBlockRec`, `streamKCheck`, `streamRecsCheck` | 1 (`p.k = 1`, `recs = [rc]`) | `genRecCheck` over all classes and recursors; `streamKCheck`/`streamRecsCheck` per recursor (`recKExpected` is false when k > 1); `blockRecInfosTF`/`consBlockRecsTemp` over the list. | L |
| `ga` (`GenRecHead`): `trp` (`RecPins`), `lgd`/`lea` (`LargeElim`), `tmn`/`cnm` (`ClassNfs`), `tcc` (`TargetMatch`), `ccl`/`cco`/`cfo`/`cms` (`ClassCtor`), `cmc`, `elv` | `targetRecPins`, `blockLargeElimAllowed`, `targetMajorNfs`, `targetParamsDefEq`, `classesCtors`, `structElimLevel` | 1 (one member and class), ordinary fields only (finding 1) | Each over k classes. `blockLargeElimAllowed` at k > 1 is the never-zero test only. `elv` needs `structElimLevel` per class. | L |
| `gb` (`GenRecCheck`): `pb`/`psl`/`mot`/`mjr`/`grt` (`GenMotive`), `mty`/`tpw` (`GenPre`), `cro` (`ClassConst`), `cfr` (`FeR`), `cgr`/`fms`/`pvg` (`GenRule`), `crc` (`RuleCheck`) | `prefixBinders`, `classGenRecTy`, `classRecTysOk`, `classFeR`, `classRecsRulesOk` | 1 (`g.cls = [m]`, `formerTys[0]`, slot 0 a motive, one recursor at class 0), ordinary fields only | `motiveTy` and `motVar` per class (the motive index counts motives before slot `s`), `minorTy` with IHs, one generated recursor per class, the temporary push of k recursors, rules per class. | L |
| `cst`/`csb` (`BlockTables2`) | `checkBlockTables` | G over the table list (but the caller passes ≤ 1) | none | – |
| `cbkInst` (`CheckBlockInst`, `ci_spec`), `rin` (`RecInstall`), `fx` (`RecFire`), `tw` (`TblWrite`) | `blockRecs` and `pushDelta recs Q` | 1 recursor, ≤ 1 table; `fx` general (`.nested` fire at `tgt ≥ k`) | A loop over recursors (`recFire` is per recursor) and tables. | M |
| `ki` (`IndArm2`, `ki_spec`) | `checkDeclStep` at `.indDecl` | G except the basis hit (finding 2) | Calls `cbk_spec_any`, so nothing to do once that is general. Pin branch: `pinListOk` / `canonEqList`. | M (pin branch) |
| `rb` (`ReadBlock`), `br` (`BlockReadsSpec`), `ReadBlockSplit` | `readBlock`, `blockReadsAt` | G (`readBlock_splitOK` needs `members.length = 1`; general `SplitOK` follows from `readBlock` inversion) | `SplitOK` for k members (`ReadBlockSplit`: `g = [cs]` when k = 1). | S |

### Front end (`Front/IndLine*.lean`, `indLine_spec`)

The line hangs unless:
* `tys = [t]` and `rcs = [r]`;
* `t.numNested = 0`;
* the constructor records come in `t.ctors` order (`cts[j].name = t.ctors[j]`);
* `r.numMotives = 1`.

Generalizing to k types and one recursor per type (still unnested) needs:
* a type loop that writes k `indInfo` records and checks every `numParams` against `tys[0]`;
* the constructor loop per type at a running offset (the twin's `ordered` list, read positionally:
  the port hangs unless the constructor records come in block order);
* distinct names over the flattened list;
* a recursor loop: `numMotives = k`, `numMinors` = the total constructor count, and the
  `numIndices` check against the type whose name prefixes `.rec`, run over all types;
* the block layout `types ++ ctors ++ recs`.

Effort: about 1500 lines, because the loops in `IndLineE`/`F` can be reused.

`IndShape` is internal to the line. Downstream only `DeclPost … (.indDecl blk nP)` is used, with
`IndBoundsP` (already general). So the change stays inside `Front/IndLine*` and `Front/IndTwin`
(`processInd_ok` for general `tys`/`rcs`). `indRun_of_front` takes only `IndBoundsP` and is
already general in its statement.

### Prelude and pipeline

Already general:
* the prelude override pass compares whole blocks (`Prelude/BlkEq`);
* the bridge: `checkBlock_bridge` in `Bridge/IndTail`;
* the pipeline: `checkDecl_ind_ext` and `recNames` (`d.names ++ declConstants`).

## 2. Nested blocks (milestone 3)

Needs, on top of milestone 2:
* container frames in the positivity walk (`nestCont`, `NestKey` canonicalisation, `nestSeeds`);
* `classSeeds` for outside classes;
* `targetMajorOf`'s outside branch;
* the `.nested` firing mode in the install (`recFire` is already general);
* auxiliary recursors `T.rec_i` in `targetRecPins` and `streamRecsCheck`;
* in the front end, `numNested ≠ 0` and the recursor records skipped in `validateIndD`.

Effort: L across `NestPos`, `NestCtors`, `NestCtorNf`, `TargetMajor`, `Seeds`, `RecPins`,
`StreamChk`, `KindsFlat` and `IndLine`.

## 3. Suggested order

1. Recursive fields in the one-member generator (`ClassCtor`, `GenMotive.minorTy`, `GenRule`): this
   unlocks `Nat`, `List` and so on.
2. The basis-pin branch in `ki` (`pinListOk`, `andPinOk`): with step 1, the prelude passes.
3. The small k-member loops: `cnn`, `cfh`, `bis`, `consCtors`, `bt`, `cbi`, the install loop.
4. The generator over k classes (`ga`, `gb`, `FeR`, `GenRule`), then `cps`/`ctb`/`cbk` assembled
   over k members; `CBKFacts`/`CBKRun` restated generally.
5. The front end for k types (independent; can go in parallel).
6. Nested blocks.

## 4. Work done in this round

New Pancake procedures, each with its refinement proof, general over any number of members or recursors.
None is wired into `cbkBody` yet, so none is in the code table.

| File | Procedure | Refines |
|---|---|---|
| `IdxSortsAll` | `bsaBody` (`fBsa`), calls `bis` per member | `checkBlockIdxSorts mode fe p (p.members.drop i)` (`bsa_spec`) |
| `ConsCtorsAll` | `ccaBody` (`fCca`), calls `consSumCtors` per member | `pure (consBlockCtors nP ((ms.map memberGroup).drop i) fe)` (`cca_spec`; the constructor names distinct and fresh) |
| `CtorsFreshAll` | `cfaBody` (`fCfa`), calls `cfh` per member | the freshness of every member's constructors at `C.fe` (`cfa_spec`) |
| `CtorNamesAll` | `cctBody` (count), `cnaBody` (all constructor names into one block), `mnaBody` (member names), `cnkBody` (`fCnk`) | `pure (nameNodup (allCtors names) && nameNodup memberNames)` (`cnk_spec`; see `flatCtors_allCtors`, `memberNames_eq`) |
| `MembersOk` | `mokBody` (`fMok`) | no member former at the `Bool` constructors' names, every declared name fresh (`mok_spec`, `MembersOk`); `membersOk_contains` gives the twin's `memberNames.contains bt || … = false` |
| `RecInstallAll` | `riaBody` (`fRia`), calls `rin` per recursor | `pure (fe.pushAll ((recs.drop i).map plainRec))` (`ria_spec`); `blockRecs_plain`: the twin's `blockRecs` at an unnested block (`tgt < k`) |

How they slot into a general `cbkBody`:
* the name checks: `cnk` replaces `cnn`, and `mok` covers the `Bool` names and the declared names'
  freshness;
* `cfa` replaces `cfh` after the pass;
* inside `ctb`: `bsa` replaces `bis`, and `cca` replaces `consCtors`;
* the install: `ria` replaces `rin`.

Each takes the members' or recursors' pointer block of the shape (`ShapeRep`: `om`, `or`), so the caller
passes the same cells it already loads.

Statements generalized in existing files (each old statement is kept as a corollary or extended compatibly):
* `IdxSorts.bis_spec1`: one member, given only the pointer-block cell `om + 1`. Twin:
  `checkBlockIdxSorts … p [ms0]`. `bis_spec` keeps its statement.
* `CtorNames.PostCNF` has a new argument `n` and a new conjunct `n ≤ H'.length`. `cnf_spec` posts it at
  `H.length`, and `cnn_spec` is unchanged.

## 5. Second round: recursive fields in the one-member generator

Finding 1 is closed for one-member blocks: a field naming the member (its inductive hypothesis at class `0`,
with any telescope, so reflexive fields too) now runs through the generator. An inductive hypothesis at another
class hangs (none exists in a one-member block).

| File | Procedure | Refines |
|---|---|---|
| `PiCount` | `pbn` (`fPbn`) | `piBinders k h`, its binder count |
| `EraseFVars` | `rfe` (`fRfe`), `eft` (`fEft`) | `replaceFVarsGo .erase`, `eraseFVarTys` (the walk of `ReplaceFVars` with the erasing map) |
| `K53` | `elm`, `tkb` | `(xs.drop i).mapM eraseFVarTys`, `(xs.take n).drop i` |
| `K53` | `k53` (`fK53`) | `targetK53` (every `false` hangs) |
| `K53` | `cnd` (`fCnd`), `cfg` (`fCfg`) | `classNodesAgree` over a class's table entries of one constructor, `classFieldsAgree` over the kinds block |
| `ClassCtorRec` | `ihk`, `cmi`, `cfs` (`fCfs`) | the inductive hypotheses at a field, the minor slot's (`firstIhs`), `classFieldsOf p ihs` |
| `ClassCtorRec` | `cco`, `ccl` | `classCtorOf`/`classCtorsOf` at the one class, node agreement included (moved from `ClassCtor`) |
| `GenPre` | `mih` (`fMih`), `mty` | `ClassGen.minorTy.ihsGo` (`recsFrom`), `ClassGen.minorTy` with its inductive hypotheses |
| `GenRule` | `pvg` (now builds the block), `cgo` (`fCgo`), `cgr` | the prefix variables, `classGenRule.callsGo`, `classGenRule` with its recursive calls |

Representation changes:
* `CCRep`: word `o + 5` is the kinds block (`cfKindW`: `0` ordinary, `tele + 1` recursive), with `KindsOK`
  (every recursive field at class `0`, telescope below `2^32`) and `kinds.length = nF`.
* `ClassRead.PairsRep` carries the pairs' bounds (`< 2^63`, from the port's `ihOf`), so `ihk` compares words.
* `cms` no longer hangs on inductive hypotheses (`PostCMS` dropped that conjunct); `classMinorSlot_one` answers
  `firstIhs`.

New spec arguments threaded to the callers: `cgr`/`crl` take the class (`g.cls = [m]`, `m.nPc`), the
recursor's name (`classRecOf recCls cvGs 0 = some rn`) and the recursor's levels; `FeR.cfr` takes `m.nPc`
(`genRules` at `[0] [cvG]` gives `rn = cvG.name`); `ccl`/`cco` take the class-match data `k53` hands to `tcc`
(`p.members = [ms0]`, the level-parameter and opener blocks, `m.nPc < 2^62`). Lengths the port cannot read off
an `AM` result (opened telescopes, argument lists, the rule's argument list) are checked at run time against
`2^56` and hang past it.


## 5. The basis-pin branch (finding 2, the pinned basis blocks)

`ki` (`IndArm2`) no longer hangs on a block under a pinned basis block's names (`Eq`, `Nat`, `Empty`, `False`).
The record's names are matched against the reserved slices first (`bhitBody`, `BasisHit`: the kind word of the
first match, `hitW`); only a block with no match runs the freshness check (`ibkBody` wraps `ibnBody`). At a hit,
`andPinOk` passes (`andPinOk_hit`: the reserved names are none of the pinned `And` names, off `PinsOK`), and after
the block's own checks `basisNamesOk` is the twin's `pinListOk` against the pin's interning
(`basisNamesOk_hit`), which `bpnBody` (`BasisPin`, `bpn_spec`) refines:

| File | Procedure | Refines |
|---|---|---|
| `PinRec` | `genPinBlk` (inline generator) | `plainCIList cs`, every pinned constant a record (`PinRec`, `PinBlk`) |
| `PinCopy` | `pcpBody` (`fPcp`), `prlBody` (`fPrl`), `pcsBody` (`fPcs`) | `pinCopyOk`, `rulesAtLps` against the record's rules, `pinCopiesOk` |
| `PinLinks` | `fndBody`, `sgoBody`, `lgoBody`, `rllBody`, `bllBody` | `constNamed?`, `Level.subst.go` over handles (`goH`, `pinLink_val`), `rulesLinkOk`, `blockLinksOkGo` |
| `BasisPin` | `bpnBody` (`fBpn`) | `pinListOk block (BasisKind.decls k)` (scratch tier off, else hang) |
| `BasisHit` | `bhitBody` (`fBhit`), `ibkBody` (`fIbk`) | `hitW`; the freshness check at no hit |

The comparison is the twin's, renaming included (the prelude's `Eq` is `Eq.{u_1}`, the pin's `Eq.{u}`): `atLps`
runs `paramLevels` and `instLPFast` on the pin's type and rule right-hand sides; the links compare the stream
constructor's level-parameter handles with the pin constructor's renamed through the recursors' (`goH`).

`Nat` passes the pin branch but hangs earlier on its recursive constructor (finding 1).

## 6. The `And` pin (`andPinOk`'s `canonEqList` branch)

A block named exactly `[And, And.intro, And.rec]` (pins `11`, `48`, `49`) no longer hangs in `ibnBody`.
`anmBody` (`AndPin`, `fAnm`) tests the names (`AndNames`); `ibkBody` is called with `hitW + [AndNames]`, so the
freshness check is skipped at the `And` names (they are not reserved, `andNames_res` off `reserved_not_and`, which
is all `basisNamesOk` needs: `basisNamesOk_res`). `apkBody` (`fApk`) refines `andPinOk (.indDecl block nP)`: off
the `And` names it returns at once (the caller supplies the twin's `true`, `andPinOk_ind`/`andPinOk_hit`); at them
`nP = 2` (else hang), the scratch tier off (else hang), `genPinBlk` interns `andPin` (`andPinDecls_plain`), then
the three records are compared with the pin's word by word (`specR_rec0/1/2`: kind, name, level-parameter count
and handles, type, a constructor's counts and family, a recursor's counts, `K` flag, and its one rule's
constructor, field count, firing tag and right-hand side; a mismatch hangs), giving `CanonAgree`. The recursor's
`canonNames 1` is `.num .anonymous 0` interned (`numTail`, `fInternNNum`).

The twin side (`AndCanon`): `canonExprEq ps ps cs fuel e e` is `true` with the state kept when the fuel exceeds
the depth of `e`'s denotation (`canonExprEq_refl`, `edep`); the pin's records are that shallow (`andPin_shallow`,
by `decide`), so `canonEqList block pinned` is `true` at the state `canonNames 1` leaves (`canonEqList_and`).
`ki_spec` continues from `andPinOk`'s state (`andPinOk_run` carries `SeqOK`).

## 7. Mutual blocks, round 1: `checkBlockInds` at any number of members (progress log)

Goal of the round: mutual blocks (k > 1, unnested). Done so far, in order:

1. **`cbi` is general** (`CheckInds`, `cbi_spec` with its statement unchanged). The body no longer tests
   `members.length = 1`; it hangs only at k = 0 (the twin fails there) and at `nP ≥ 2^56` (a guard). It runs:
   member 0's telescope (`ct`), the other members' (`ctl`), the two agreements (`cag`), the block's `Prop`-ness,
   the new shape, every member's cvT name into an environment block (`mna` + `envBlkP`), and every member's former
   pushed (`cbn`, which also recomputes the literal flags after each push). New procedures, each refining the twin
   over `p.members.drop i`:

   | File | Procedure | Refines |
   |---|---|---|
   | `BlockTeles` | `ctlBody` (`fCtl`) | `checkBlockTeles mode fe nP (p.members.drop i)`; the sorts come back as a linked list of `[sort, next]` cells (`SLink`, at the heap base `C.HB`), each denoted (`PostCTL`); stated for any context (`∀ C`), since each step raises the store floor |
   | `BlockAgree` | `cagBody` (`fCag`) | `checkBlockAgree mode fe nP cv0 s0 rs` for the tele loop's `rs`: both telescopes opened (`of`), equal lengths, member 0's domains through `ftf` into a block, the domains defeq through `sd` (`checkStructDomsAt`; `cbd_of_csd`: its successful runs are `checkBlockDomsAt`'s, so `specR_okMonoA` switches the twin), the sort `lvlEq?`-equal to member 0's (`some true`, anything else hangs) |
   | `ConsInds` | `cbnBody` (`fCbn`) | `consBlockInds p isRec ((p.members.drop i).map (·.declared)) i fe`: per member a run-time freshness check (`envFindP`; a found name hangs, so no `Nodup` hypothesis is needed), `fMemberNZ`, `fFormerRec`, `idxIns`, `fFlags`; stated for any context (`∀ C`) since the environment grows |

   `CBICodes` gained `ac`, `ctl`, `cag`, `mna`, `cbn`; the code table was regenerated (`fCtl`, `fCag`, `fCbn`,
   `fMna` new; `check_code_names.py` reports the usual 6 BODIES warnings). The four new files are imported from
   `ConPanqueque.lean`.
   `cbi_spec` still takes `hmem` with `C.fe.find? ms.declared.name = none` per member; only `CVDen` and the
   bounds are used now (the freshness is checked at run time).

2. **`checkBlockCtors` loop** (`SumCtorsAll`, `scaBody`/`fSca`, `sca_spec`): `checkBlockCtors mode fe fe p
   (p.members.drop i)` through `scs` per member (each against its own former and the block's level parameters).
   Not wired yet (not in the code table): `cps` still calls `fSumCtors` for member 0 only.

What still hangs at k > 1, in pipeline order (the next steps):
* `cps` (`CheckPass`): replace the member-0 `fSumCtors` call by `fSca [om, 0, n, olw, nP, rs, ip, lg]`
  (`sca_spec`), and relax `ncl = 1` (`PostCPS` has `q.cls.length = 1`, read by `cbk`). `cps_spec` takes
  `p₀.members = [ms0]`, `p₀.recs = [rc]` and per-member facts for `ms0` only: restate with `∀ ms ∈ p₀.members`.
* `cbk` (`CheckBlockK`): the `nm0 = 1` and `nrl = 1` tests; swap in the round-1 loops (`cnk`, `mok`, `cfa`, `bsa`,
  `cca`, `ria`, see §4); the class reads (`nrc = 1`, `rc0 = 0`, slot 0 a motive) and `tgt = 0`.
* `ctb`/`cts`/`ga`/`gb` (the generator over k classes: `ClassCtorRec`, `K53`, `GenPre`, `GenRule`, `FeR`,
  `RecPins`, `LargeElim`, `ClassNfs`, `TargetMatch`, `StreamK`, `StreamChk`): every `g.cls = [m]`, `recs = [rc]`,
  `p.k = 1` restriction (§1 table), and inductive hypotheses at classes other than `0` (`KindsOK`).
* `bt` (`BlockTables`) over members (needs the table list built across members), `cbkInst` over tables.
* the front end (`Front/IndLine*`): `tys = [t]`, `rcs = [r]`, `numMotives = 1` (§1 "Front end").

## 8. Mutual blocks, round 2: the pass and the k-generic loops wired in (progress log)

Every step below ends with a green build; nothing here accepts a k > 1 block yet (the generator still hangs
there), but the pass and every per-member loop that `cbk` runs before and after the generator are now the general
ones, so lifting `nm0 = 1` only waits for the generator and the tables.

1. **`cps` is general** (`CheckPass`). The member-0 `fSumCtors` call is replaced by `fSca [om, 0, nm, olw, nP, rs,
   ip, lg]` (`sca_spec`, `nm` read from the members' pointer block, `olw` = member 0's level-parameter block =
   `p.lps`). The `ncl = 1` test is gone: `cse` already hangs at a class without a member; the class count is only
   guarded below `2^58` (`guardP cps_ncl 58`, needed by `cse_spec`). `cps_spec` now takes
   `p₀.members ≠ []`, `p₀.members.length < 2^55`, `p₀.recs.length < 2^59`, `∀ ms ∈ p₀.members, CPSMemberOK C p₀.nP ms`
   (the bundle of the per-member facts `cbi`/`sca`/`cbp` need: level-parameter bound and names, `nIdx`, constructor
   count, `CVDen` of the declared value, freshness, every constructor's `CVDen` and `SumCtorOK`) and
   `∀ rc ∈ p₀.recs, rc.mI < 2^56 ∧ rc.rP < 2^61`. `PostCPS` lost `q.cls.length = 1`.
   `CPSCodes` gained `sca` (the `fSca` lookup).
2. **`cbk` reads `ncl = 1` itself** (`CheckBlockK`, new local `cbk_ncl`): just before it reads class 0 it tests the
   class count (else hang). This is where the restriction now lives (with `nm0 = 1`, `nrl = 1`, `nrc = 1`, `rc0 = 0`,
   slot 0 a motive, `mb = 1`/member `0`, `tgt = 0`).
3. **`cbk`'s name checks are the k-generic loops**: `cnn` (member 0's constructors) is replaced by
   `fCnk [om, nm0]` (all constructor names and all member names distinct; the twin's condition is matched by
   `specR_congr` with `Bool.not_and`, `flatCtors` = `allCtors` by `rfl`); the inline `Bool`-name tests and the
   declared name's `envFindP` are replaced by `fMok [om, 0, nm0, bt, bf]` (`mok_spec`, `membersOk_contains` turns
   the twin's `memberNames.contains` test to `false`, freshness of member 0's declared name read off `MembersOk`).
   The loads of `cbk_oc`, `cbk_nm`, `cbk_od`, `cbk_dnm` were dropped (the locals stay declared, unused).
   `cfh` (member 0's constructors fresh at the formers' environment) is replaced by `fCfa [om, 0, nm0]`.
   `CBKCodes` gained `cnk`, `mok`, `cfa`, `ria`.
4. **`ctb` runs `bsa` and `cca`** (`BlockTail`): `ctb_k := load ctb_om` (the member count), then
   `fBsa [om, 0, k, nP, rs]` (`checkBlockIdxSorts … p.members`) and `fCca [om, 0, k, nP]`
   (`consBlockCtors nP (p.members.map memberGroup)`; the twin's `ctorGroups` is that list by `rfl`). `ctb_spec`'s
   statement is unchanged (still `p.members = [ms0]` elsewhere); `CTBCodes` gained `bsa`, `cca`.
5. **The install runs `ria`** (`CheckBlockInst`): `cbkInst` calls `fRia [cbk_or1, 0, cbk_nrl]` (the pass's recursor
   pointer block, the recursor count) instead of `fRin [cbk_orr1]`. `ci_spec` takes the recursor list
   (`PtrsRep … rcs`, `rcs.length < 2^58`, per-recursor level-parameter bound and `CVDen`) and refines
   `pure (pushTables Q (pushAll (rcs.map plainRec) K.fe))`, the twin's `pushDelta` at `blockRecs = rcs.map plainRec`
   (`blockRecs_plain`, every unnested recursor has `tgt < k`). `cbk` passes `[rc]` (defeq to the old `push`).

Code table regenerated (`fSca`, `fCnk` and its helpers, `fMok`, `fCfa`, `fBsa`, `fCca`, `fRia` now reachable).
`CheckBlockAny` (the hang paths of `cbkBody` at `nm0 ≠ 1`/`nrl ≠ 1`) follows the body: the four dropped loads were
removed there too. Full `lake build` green (no `sorry`), `main_pipeline_prelude` unchanged.

Suggested next step: the generator over k classes (§1 rows `ga`, `gb`, `cts`), starting with `ctb_spec`'s
member-0 premises (`hms`, `hmc`, `hcvd` at `consSumCtors`) restated at `consBlockCtors p.nP p.ctorGroups`; then
`cbk_spec` over `∀ ms ∈ p₀.members` and the `nm0`/`nrl`/`ncl`/`nrc` tests replaced by loops over classes.

What still hangs at k > 1, in pipeline order (unchanged from §7 except the done items):
* `cbk`: the tests `nm0 = 1`, `nrl = 1`, `ncl = 1`, `nrc = 1`, `rc0 = 0`, slot 0 a motive, the class at member `0`,
  `tgt = 0`, `≤ 1` table (`guardP cbk_nqq 1`). (`fRmFill` and `fBlockIsRec` now get the member count `cbk_nm0`
  instead of the constant `1`.) Lifting `nm0 = 1` also means restating `cbk_spec` over `∀ ms ∈ p₀.members` (its
  hypotheses `hms`, `hcl`, `hni`, `hcs`, … are member-0 shaped; `cps_spec`'s `CPSMemberOK` is the bundle to pass).
* `ctb_spec`/`cts`/`ga`/`gb` (the generator over k classes, the §1 table), `CBKRun.crt` (stated at `m ∈ q.cls`,
  `rc ∈ q.p.recs`, so already list-shaped, but `ctb_spec`'s `hcvd` premise is member-0 shaped:
  `consSumCtors p.nP ms0.cvT.name ms0.ctors` should become `consBlockCtors p.nP p.ctorGroups`).
* `bt` over members and `cbkInst`'s table branch over a list of tables.
* the front end (`Front/IndLine*`).

## 9. Mutual blocks, round 3: the generator's k-generic pieces (progress log)

Every step ends with a green build. Nothing accepts a k > 1 block end to end yet: the generator's class-shaped
core (`tmn`, `ccl`/`cco`, `gb`) still takes one class at member `0`. What changed is that every piece of the
generator's head and tail that does not depend on the class walk is now k-generic, `ctb_spec` speaks of the
twin's `consBlockCtors`, and the tables are built over all members.

1. **`ctb_spec` at `consBlockCtors`** (`BlockTail`): the premise `hcvd` and the postcondition (`PostCB`) are stated at
   `consBlockCtors p.nP p.ctorGroups C.fe` (the twin's `fe₂`) instead of member 0's `consSumCtors`. `cca` already
   answers that environment, so the proof lost its `hms` rewrite there; `cbk_spec`'s discharge of `hcvd` lost the
   `consSumCtors = consBlockCtors` bridge (`hcc`), it passes `hrun.crt` directly.
2. **The large-elimination guard at any member count** (`LargeElim`, `GenRecHead`): `lea`/`lgd` take the member
   count `k` (`leaK`, `lgdK`). Never-zero sort: pass; otherwise `k = 1` and at most one constructor pass, anything
   else hangs (the twin's `blockLargeElimAllowed p false` is `false` there, so it fails). `lea_spec`/`lgd_spec` take
   `p.k < 2^63` instead of `p.k = 1`. `ga` reads `k` from the members' pointer block (`gaK := load ga_om`) and
   `gaNk := nP + k` (was `nP + 1`).
3. **`recKExpected` at any member count** (`StreamK`): `kx` reads `k` from the shape (`load (load sh)`) and returns
   `false` unless `k = 1`. `kx_spec` takes the shape's member cells (`hom`, `hkm`, `p.k < 2^63`) and any member
   index `t` (`m.member = some t`) instead of `p.k = 1`, `m.member = some 0`. `cts` passes them from `ShapeRep`.
4. **`classStreamRecs` over all recursors** (new `StreamRecsAll`, `csrBody`/`fCsr`, `csr_spec`): each recursor's
   constant checked (`ccv` with `false false false`) from the recursors' pointer block, answering
   `(rcs.drop i).map (·.cvR)` (`PostCSR`). Wired: `ga` loads the shape's recursor block (`ga_orl`, `ga_nrl`) and
   calls `fCsr` instead of `ccv` on the one record; `GACodes` gained `csr`. `ga_spec` still has `recs = [rc]` for
   the rest of its body. `csr_spec` takes, per recursor, the level-parameter bound and denotations (`hks`).
5. **`blockTables` over all members** (new `BlockTablesAll`, `btaBody`/`fBta`, `bta_spec`): member `i`'s tables
   (`bt`), then the rest's; the two blocks are joined when one is empty, two non-empty ones hang (the install still
   takes at most one table, `guardP cbk_nqq 1`). `blockTables_cons` splits the twin's walk at the head member and
   `blockTables_len` bounds its answer (at most one table per member). `bt_spec` is now per member: it takes
   `p.lps = ms0.cvT.levelParams` instead of `p.members = [ms0]` and refines `blockTables p [ms0]`
   (`readBlock` checks that every member has the block's level parameters, so the premise holds for every member).
   Wired: `cbk` calls `fBta [om, 0, nm0, nP]` instead of `fBt [omr, nP]`; `CBKCodes` gained `bta`.
   `bta_spec` takes `∀ ms ∈ p.members, p.lps = ms.cvT.levelParams` and the per-member bounds.

What still hangs at k > 1, in pipeline order (the next steps, with what each needs):
* `cbk`: `nm0 = 1`, `nrl = 1`, `ncl = 1`, `nrc = 1`, `rc0 = 0`, slot 0 a motive, the class at member `0` (`mb = 1`),
  `tgt = 0`. Lifting them means restating `cbk_spec` over `∀ ms ∈ p₀.members` (`CPSMemberOK` is the bundle) and
  `CBKRun`/`CBKFacts` over the lists, then passing the class pointer block (`TMBlk`, `cbk_oms`) to the generator
  instead of class 0's unpacked fields.
* The generator's class walk (§1 rows `ga`, `gb`), which is the real remaining work:
  - `tmn` (`ClassNfs`): its spec answers `tbl.drop i` (every entry kept; an entry of another class hangs at `cnm`).
    At k classes `targetMajorNfs` filters: the port must build the kept entries' block per class
    (`classesNfs` = a loop over the `TMBlk`, each class's own constructors `m.ctors`, its levels and parameters),
    and `tcc` (`TargetMatch`) must compare against the class's former (`formerTys[t]`, `t = m.member`) instead of
    member 0's `ty0`/`olp`.
  - `ccl`/`cco`/`cfs` (`ClassCtorRec`): `classesCtors` over classes; `KindsOK` restricts every recursive field to
    class `0` — the kinds word must carry the class (`cfKindW`), and `ihk` must look up the IH's class
    (`firstIhs` over `rd`'s minor slots of the class), then `cfg`/`cnd` (`K53`), `mih`/`mty` (`GenPre`) and `cgo`
    (`GenRule`) must read that class instead of `0`.
  - `gb` (`GenRecCheck`): one `classRecTyOk` per recursor (`classRecTysOk` with `rd.recCls`), the motive per class
    (`motiveTy`, `motVar` counting the motives before the slot), `classFeR` pushing k recursors (`FeR`: a loop of
    the one-recursor push, then a loop of pops), `classRecsRulesOk` per recursor.
  - `cts` (`BlockTail`): `streamKCheck`/`streamRecsCheck`/`blockRecInfosTF` over the list (the one-record pieces
    `kx`, `srr`, `srs` loop naturally once the generator returns k records).
* `cbkInst`'s table branch over a list (the caller passes at most one table; `bta` hangs on two).
* The front end (`Front/IndLine*`: `tys = [t]`, `rcs = [r]`, `numMotives = 1`), §1 "Front end".

Code table regenerated (`fCsr`, `fBta` new; `check_code_names.py`: the usual 6 BODIES warnings). The two new files
are imported from `ConPanqueque.lean`. Full `lake build` green (0 errors, no `sorry`), `main_pipeline_prelude`
unchanged.

Suggested next step: `tmn`/`classesNfs` over the class block (the first class-shaped piece `ga` runs), with its
spec answering the filtered entries per class; then `ccl` over classes with the class carried in the kinds word.

## 10. Mutual blocks, round 4: the generator core over classes (progress log)

Every step ends with a green build. Still nothing accepts a k > 1 block end to end (the `ga`/`gb` class walk and
`cbk`'s tests remain), but the class-matching half of the generator (§9 plan item 1) is now k-generic.

1. **`targetAbs` over all members** (`TargetAbs`): `tab`/`ta` take the members' pointer block (`tabMs`/`taMs`) and
   a block of holes (`tabHb`/`taHb`) instead of one name and one hole. The const arm looks the constant's name up
   with `fMemFindIdx` (`mfi`, the members' `cvT` names) and, on a hit `t`, returns hole `t` from the block.
   `tab_spec`/`ta_spec` refine `targetAbsGo (ms.map (·.cvT.name)) us holes` for any member list, given
   `PtrsRep … om ms`, `BlkAt … ohb (holes.map Enc.idxW)` and `holes.length = ms.length`. `TABCodes` gained `mfi`.
2. **`targetHoles` into a block** (new `thf`/`fThf` "targetHolesFill" in `TargetMatch`, `thf_spec`): member `i`'s
   hole `.fvar (b + i)` at its former's type (`cvT.type`, read off the member record), interned in member order and
   stored at cell `i` of a fresh block (`PostTHF`: the holes, their count, the cells).
3. **`targetParamsDefEq`, `targetClassMatch` at any member count** (`TargetMatch`): `tpd` passes the members' block
   and the holes block to `ta` (`tpd_spec` over `ms`, `holes`). `tcc` no longer takes `ty0`/`nm`: it takes the
   members' block `om`, reads `k`, allocates a `k + 1` block, fills it with `thf` (the twin's `targetHoles formerTys
   pfvs.length`, run inside every match exactly as the twin does) and calls `tpd` at depth `pn + k`. `tcc_spec`
   refines `targetClassMatch mode fe p fts …` at `fts = p.formers.map (·.type)` with `EBlk … p.lps` (no
   `p.members = [ms0]`). `TCCCodes`: `fv` replaced by `thf`. `K53` (`classNodesAgree`'s match) passes `k53Ms`
   (the `[ms0.cvT.type]` / `ms0.cvT.levelParams` premises turned into `p.formers`/`p.lps` with `hms`).
4. **`targetMajorNfs` filters** (`ClassNfs`): an entry whose constructor is not one of the class's is skipped
   (was: hang), a kept entry still has to match (`tcc`; a mismatch hangs). `tmn` takes the members' block instead
   of `ty0`/`nm`; `tmn_spec` (any `p`, formers `fts = p.formers.map (·.type)`) answers
   `(tbl.drop i).filter (fun e => ctors.any (·.1.name == e.ctor))`. The kept entries are **not copied**: the only
   reader of a class's `nfs` is `classCtorOf`'s `m.nfs.filter (·.ctor == c)`, and `nfs_filter_ctor` shows that the
   class's filtered table, filtered again to one of its constructors, is the table filtered to it. So `cco`/`ccl`
   keep reading the whole table `ot` (`cco_spec`/`ccl_spec` take `tbl` and the premise
   `m.nfs.filter (·.ctor == c) = tbl.filter (·.ctor == c)` per constructor).
   `ga_spec`'s class is now `{ m with nfs := tbl.filter (fun e => m.ctors.any (·.1.name == e.ctor)) }` (also in
   `PostGR`, the `gb` call, `hgaPre`); `ctb` follows (`BlockTail`, `q.tbl`). The statements of `ctb_spec`,
   `cbk_spec` and `main_pipeline_prelude` are unchanged.
5. **`classesNfs` over the class block** (new `cns`/`fCns` "classesNfs" in `ClassNfs`, `cns_spec`): class `i` of a
   `TMBlk` (its constructors, levels, parameters read off the `TMRep`) through `tmn`, then the rest; refines
   `classesNfs mode fe p fts tbl (ms.drop i)` with answer `(ms.drop i).map (fun m => { m with nfs := tbl.filter … })`.
   Not wired yet: `ga` still unpacks class 0 (it gets class 0's fields from `cbk` through `ctb`); wiring needs the
   class pointer block (`cbk_oms`) threaded through `ctb` into `ga`, which is part of item 2 below. Not in the code
   table until wired (`check_code_names.py` does not see it).

Code table regenerated (`fThf` new; `fTab`, `fTa`, `fTpd`, `fTcc`, `fTmn` changed). Full `lake build` green
(no `sorry`), `main_pipeline_prelude` unchanged.

What still hangs at k > 1 (ordered plan, continuing §9's):
1. **Thread the class block into the generator**: `cbk` passes `cbk_oms` (the `TMBlk`, `PostCPS`) and the class
   count through `ctb` into `ga` (new `ctb`/`ga` parameters; `ctb_spec`/`ga_spec` take `TMBlk C C.H oms q.params
   q.cls` instead of class 0's unpacked fields and `hcls : q.cls = [m]`); `ga` calls `fCns [oms, 0, ncl, ot, nt,
   olp, om, pp, npp]` instead of `fTmn` (`cns_spec` is ready; `ga_spec`'s `genRecCheck_eq` lemma must then be
   restated without `hk : p.k = 1`, keeping `classesNfs` as a call).
2. **`ccl`/`cco`/`cfs` over classes** (`ClassCtorRec`): a loop `classesCtors` over the class block (per class its
   constructors, `c` its index); `cfKindW` must carry the class (e.g. `(tele + 1) + 2^32 * cls`, the telescope is
   already bounded by `2^32` in `KindsOK`); `ihk` returns the hit's class (`firstIhs` on `rd`'s minor slot of the
   class); `KindsOK` relaxed to `.recursive c tele` with `c < #classes`; `cfg`/`cnd` (`K53`) read class `c`'s
   `TMRep` (`targetMajorAt ms c`) instead of class 0's unpacked fields; `cco_spec`'s `classCtorOf … [m] 0` becomes
   `… ms c`. The `nfs` premise of `cco_spec` is already in the shape every class needs (`nfs_filter_ctor`).
3. **`mih`/`mty` (`GenPre`) and `cgo` (`GenRule`)**: read the IH's class from the kinds word (motive index of
   class `c` = `motVar` counting the motives before the slot) instead of `0`.
4. **`gb` per recursor** (`GenRecCheck`, `FeR`): `classRecTysOk` loop (`classRecTyOk` with `rd.recCls[r]`), a
   motive per class (`motiveTy`), `classFeR` as a loop of the one-recursor push and a loop of pops,
   `classRecsRulesOk` per recursor; `PostGR` over the output list.
5. **`cts`** (`BlockTail`): `streamKCheck`/`streamRecsCheck`/`blockRecInfosTF` over the output list (the
   one-record `kx`, `srr`, `srs` looped).
6. **`cbk`**: drop `nm0 = 1`, `nrl = 1`, `ncl = 1`, `nrc = 1`, `rc0 = 0`, slot-0 motive, member-0 class, `tgt = 0`;
   restate `cbk_spec`/`CBKRun`/`CBKFacts` over all members (`CPSMemberOK`); `cbkInst`'s table branch over a list.
7. **Front end** (`Front/IndLine*`, `IndBoundsP`/`indRun_of_front`), §1 "Front end".

## 11. Mutual blocks, round 5: the class block in the generator, kinds carry the class (progress log)

Every step ends with a green build. Still nothing accepts a k > 1 block end to end; `cbk` still tests `ncl = 1`
and the generator's per-class core (`ccl`/`cco`, `gb`) still works on class 0.

1. **The class block reaches `ga`** (§10 plan item 1). `cbk` passes its `cbk_oms` (the pass's `TMBlk`) and the
   class count `cbk_ncl` to `ctb` (new trailing parameters `ctb_oms`, `ctb_ncl`), which passes them on to `ga`
   (`ga_oms`, `ga_ncl`). `ga` calls `fCns [oms, 0, ncl, ot, nt, olp, om, pp, npp]` (`cns_spec`, `classesNfs` over
   the class block) instead of `fTmn` on class 0's unpacked fields; `GACodes.tmn` became `GACodes.cns`.
   `ctb_spec` takes `oms` and `hT : TMBlk C C.H oms q.params q.cls` (the `q.cls = [m]` premise stays: `ccl` and `gb`
   still read class 0); `ga_spec` takes `hT : TMBlk C C.H oms m.pfvs [m]` (derived in `ctb_spec` from `hcls` and the
   block's `pfvs` field). `genRecA` is stated for any class list `cls`, and `genRecCheck_eq` holds for every
   unnested block with `p.k ≠ 0` and every class at a member (`∀ m ∈ cls, m.member.isSome`); `p.k = 1` is gone.
   The statements of `cbk_spec` and `main_pipeline_prelude` are unchanged.
2. **The kinds word carries the class** (first half of §10 plan item 2). `cfKindW (.recursive c tele)` is now
   `(tele + 1) + 2 ^ 32 * c` (was `tele + 1`), and `KindsOK` allows any class: every kind is `.ordinary` or
   `.recursive c tele` with `tele + 1 < 2 ^ 32` and `c < 2 ^ 24` (was: class `0` only).
   * `ihk` (`ClassCtorRec`, "ihsAtField") returns `0` (no inductive hypothesis at the field), `c + 2` (exactly
     one, at class `c < 2 ^ 24`) or `1` (anything else); `ihkVal` and its lemmas (`ihkVal_cons`, `ihkVal_le`,
     `ihkVal_zero`, `ihkVal_hit`, which replaced `ihkVal_one`) follow. `PostIK` bounds the answer by `2 ^ 24 + 2`.
   * `cfs` ("classFieldsOf") hangs at an answer below `2` on an occurring field and otherwise writes
     `(|bs| + 1) + (K - 2) * 2 ^ 32` (`kindW_word`), so `cfs_spec` answers the twin's `.recursive c |bs|` for the
     hit's class `c` (was: a hit at a class other than `0` hung here).
   * The three readers of the kinds word, `cfg` (`K53`, `classFieldsAgree`), `mih` (`GenPre`, `minorTy.ihsGo`) and
     `cgo` (`GenRule`, `classGenRule.callsGo`), test the word with `guardP _ 32` right after its `≠ 0` test: a word
     at class `c ≠ 0` hangs there (they still read class 0's record), class `0` decodes as before. So the hang
     moved from the producer to the consumers, which is where plan item 3 below replaces it by the class's record.
   No statement above `ccl` changed (`CCRep` keeps `KindsOK`).
3. **The minor-slot lookups take the class** (prerequisite of `cco` at class `c`). `isHitC c cn` (was: class `0`
   built in), `cmsHit l c cn`, `firstIhs c cn`, `cmsHits_cons`/`cmsHits_props`/`classMinorSlot_one rd c cn` (the twin's
   `classMinorSlot rd c cn` at any class). The three slot walks gained a trailing class parameter and compare the slot's
   class with it instead of `0`: `cms` (`ClassCtor`, "minorSlotCount", `cms_spec … cn cc hcc`), `cmi` (`ClassCtorRec`,
   "minorSlotIhs", `cmi_spec`, `PostCMI … cn cc`) and `fms` (`GenRule`, "findMinorSlot", `fms_spec`, `PostFMS … cn cc`;
   `find_zip_hit` takes the class). The callers still pass class `0`: `cco` (`fCms`/`fCmi` with `.const 0`) and `cgr`
   (`fFms` with `.const 0`), so no statement above them changed.

Code table regenerated after the steps above (`fCns` new; the other changes keep every procedure name, so the table
is otherwise unchanged; `check_code_names.py`: the usual 6 BODIES warnings). Full `lake build` green (0 errors, no
`sorry`), `main_pipeline_prelude` unchanged.

What still hangs at k > 1 (ordered plan, continuing §10's; items 1 and the kinds/slot halves of 2 are done):
1. **`cfg` over the class list** (`K53`): `cfg_spec` still takes `p.members = [ms0]` and answers
   `classFieldsAgree … [ms0.cvT.type] [m] …`. Restate it over `fts = p.formers.map (·.type)` (as `tcc` already is,
   §10 step 3), `p.lps`, and a class list `ms` with `ms[0]? = some m` (the guard admits only class-0 hypotheses, so
   `targetMajorAt ms 0 = m` is the only class it reads); its `ms0.cvT.type`/`ms0.cvT.name` parameters (`cfgTy0`,
   `cfgNm`, passed on to `cnd`/`k53`) then become `p.formers`/`p.lps`-based, as `k53Ms` already is.
2. **`cco`/`ccl` at class `c`, then `ccs` (`classesCtors`) over the class block** (`ClassCtorRec`): `cco` takes the
   class index (passed on to `fCms`/`fCmi`, which are ready) and class `c`'s `ds` (for `instPis`) and `member` (for
   `targetCtorAt`) besides class 0's fields (for `cfg`); `cco_spec` answers `classCtorOf … ms c ctor` with
   `ms[c]? = some mc`, `ms[0]? = some m0`. `ccl` loops `cco` over class `c`'s constructors; a new `ccs` loops `ccl`
   over the `TMBlk` (per class its `CtorsRep`, `ds`, `member`), answering `classesCtors … ms 0 ms` as a block of
   `PRep … CCRep` blocks; `ga` calls `ccs` instead of `ccl` and `cmc` compares against the summed lengths.
3. **Readers of the IH's class** (`mih`/`mty` in `GenPre`, `cgo` in `GenRule`, `cfg` in `K53`): replace the
   `guardP _ 32` hang by decoding `c = w >>> 32`, `tele = (w &&& (2^32-1)) - 1` and reading class `c`'s record
   (motive index of class `c` = `motVar`, counting the motives before the slot; `ihParts g c`).
4. **`gb` per recursor** (`GenRecCheck`, `FeR`, `RuleCheck`, `GenMotive`): `ClassGen` with `cls`/`ctors` lists
   (`gb_spec` takes `g.cls = [m]`, `ctors = [xs]`, `recs = [rc]`, `recCls = [0]`, slot 0 a motive):
   `classRecTysOk` loop (`classRecTyOk` with `rd.recCls[r]`), a motive per class, `classFeR` as a loop of the
   one-recursor push and a loop of pops, `classRecsRulesOk` per recursor; `PostGR` over the output list. Then
   `ga_spec`/`ctb_spec` drop `q.cls = [m]`/`p.recs = [rc]` (the class block is already threaded, step 1).
5. **`cts`** (`BlockTail`): `streamKCheck`/`streamRecsCheck`/`blockRecInfosTF` over the output list.
6. **`cbk`**: drop `nm0 = 1`, `nrl = 1`, `ncl = 1`, `nrc = 1`, `rc0 = 0`, slot-0 motive, member-0 class, `tgt = 0`;
   `cbk_spec`/`CBKRun`/`CBKFacts` over all members (`CPSMemberOK`); `cbkInst`'s table branch over a list.
7. **Front end** (`Front/IndLine*`, `IndBoundsP`/`indRun_of_front`), §1 "Front end".

## 12. Mutual blocks, round 6: node agreement and the constructors over the class block (progress log)

Every step ends with a green build. Still nothing accepts a k > 1 block end to end (`cbk` still tests `ncl = 1`
and the rest of §11's restrictions; `gb` and the IH readers in `GenPre`/`GenRule` still read class 0), but the whole
`classesCtors` stage of the generator (node agreement included) is now k-generic and wired.

1. **`k53`/`cnd`/`cfg` off member 0** (`K53`, §11 plan item 1). `k53_spec`, `cnd_spec`, `cfg_spec` (and `cco_spec`,
   `ccl_spec`) no longer take `p.members = [ms0]`: they take `fts` with `fts = p.formers.map (·.type)`,
   `p.members.length < 2 ^ 58`, `p.lps` for the level parameters, and two arbitrary words `wty wnm` for the dead
   `k53_ty0`/`k53_nm` parameters (no procedure reads them since §10 step 3; they are only passed through).
2. **`cfg` decodes the field's class** (§11 plan items 1 and 3 for `cfg`). New `KindDecode` (lemmas `kindW_cls`,
   `kindW_tele`; `TMBlkR`, a block of `TMRep` records with no condition on `nfs`/`pfvs`, with `tmBlkR_mono`,
   `tmBlkR_of_tmBlk`, `tmBlkR_nfs`). `cfg` ("classFieldsAgree") takes the class block `oms` and the class count
   instead of class 0's unpacked fields (`cfgParams` lost `cfgK`, `k53Npc`, `k53Us`, `k53Pa`, `k53Nd`, gained
   `cfgOms`, `cfgNcl`; the five became locals). At a recursive field it computes `c = w >>> 32` (hang unless
   `c < ncl`; the twin's `targetMajorDefault` is never reached), `tele = (w &&& (2^32-1)) - 1`, reads class `c`'s
   `ind`, `lvls`, `ds`, `nPc` off the block (`guardP` 58 on `nPc` and `|ds|`) and runs `classLeafAt`/`cnd` against
   class `c`. `cfg_spec` answers `classFieldsAgree … fts ms …` for any class list `ms` with
   `TMBlkR C H0 oms ms`, `∀ m ∈ ms, m.pfvs = pfvs`. The `guardP cfgX 32` hang is gone.
3. **`cco`/`ccl` at class `cl`** (§11 plan item 2, first half). `cco` ("classCtorOf") gained trailing parameters
   `ccoC` (the class index, passed to `fCms`/`fCmi` instead of `.const 0`), `ccoOms`, `ccoNcl` (passed to `cfg`);
   `ccl` passes `cclC`, `cclOms`, `cclNcl` through. `cco_spec`/`ccl_spec` answer `classCtorOf … ms cl` /
   `classCtorsOf … ms cl` for `ms[cl]? = some m`, `m.member = some t0` (any member), `TMBlkR C C.H oms ms`;
   `hnpc0` relaxed to `2 ^ 63`.
4. **`classesCtors` over the class block** (new `ccs`/`fCcs` "classesCtors" and `sll`/`fSll` "sumLengths" in
   `ClassCtorRec`). `ccs` reads class `i`'s constructors, `ds`, `ind`, `lvls`, `nPc` off the `TMBlkR` and runs `ccl`
   at class `i`, then the rest, answering `classesCtors … ms i (ms.drop i)` as a block of blocks (`PostCCss`);
   `ccs_spec` needs every class at a member, per-class bounds, and the `nfs` premise per class. `sll` sums the
   inner lengths (a sum reaching `2 ^ 62` hangs), answering `acc + ((xss.drop i).map List.length).sum`.
   **Wired**: `ga` calls `fCcs [oms, 0, ncl, …]` then `fSll` and compares the minor count with the sum (the twin's
   `(ctors.map List.length).sum`), then loads class 0's block for `gb` (still single-class). `GACodes.ccl` became
   `GACodes.ccs` + `GACodes.sll`; `classesCtors_one` recovers class 0's run for the rest of `ga_spec`.
5. **`motiveSlotOf`** (new `MotiveSlot`, `msl`/`fMsl`, `msl_spec`): the slot of the `c`-th motive from slot `i`
   on, `0` if none; `motiveSlot_eq` turns the twin's `ClassRead.motiveSlot` into the walked form. Not wired yet
   (not in the code table): it is the piece `mih`/`cgo`/`gb` need for `ClassGen.motVar c`.

Code table regenerated (`fCcs`, `fSll` new; `fCfg`, `fCco`, `fCcl`, `fGa` changed; `check_code_names.py`: the usual
6 BODIES warnings). `KindDecode` and `MotiveSlot` are imported from `ConPanqueque.lean`. The statements of
`ga_spec`, `ctb_spec`, `cbk_spec` and `main_pipeline_prelude` are unchanged.

What still hangs at k > 1 (ordered plan, continuing §11's; items 1, 2 and the `cfg` part of 3 are done):
1. **Readers of the IH's class in `GenPre`/`GenRule`** (`mih`, `cgo`, and `mty`'s conclusion motive): replace the
   `guardP _ 32` hang by the `cfg` decoding (`kindW_cls`/`kindW_tele`), read class `t`'s `nPc` off a `TMBlkR`
   (hang past the block; the twin's `nPc := 0` default is never needed) and the motive variable
   `fvar (nP + msl slots t)` (`msl_spec` + `motiveSlot_eq` give `ClassGen.motVar t`). This needs the class block and
   the slot block threaded from `ga` through `gb` into `mty`/`mih`/`cgr`/`cgo` (their specs take
   `g.cls = [m]`, `hsl0` today; replace by `TMBlkR C H oms g.cls` + `SlotBlk … g.slots`).
2. **`gb` per recursor** (`GenRecCheck`, `FeR`, `RuleCheck`, `GenMotive`), unchanged from §11 item 4; `ga` already
   holds every class's constructors (`ga_css`, a block of blocks), so `gb` should take that block instead of class
   0's (`ga` now loads `ga_css[0]` only to feed today's `gb`).
3. **`ga_spec`/`ctb_spec` over class lists**: drop `q.cls = [m]`, `p.recs = [rc]`, `p.members = [ms0]`; `ccs_spec`
   already states everything per class (`classesCtors_one` is then no longer needed).
4. **`cts`** (`BlockTail`): `streamKCheck`/`streamRecsCheck`/`blockRecInfosTF` over the output list.
5. **`cbk`**: drop `nm0 = 1`, `nrl = 1`, `ncl = 1`, `nrc = 1`, `rc0 = 0`, slot-0 motive, member-0 class, `tgt = 0`;
   `cbk_spec`/`CBKRun`/`CBKFacts` over all members (`CPSMemberOK`); `cbkInst`'s table branch over a list.
6. **Front end** (`Front/IndLine*`, `IndBoundsP`/`indRun_of_front`), §1 "Front end".

## 13. Mutual blocks, round 7: the IH readers, the prefix and the rules over the class block (progress log)

Every step ends with a green build. Still nothing accepts a k > 1 block end to end (`cbk` still tests `ncl = 1` and
the rest of §11's restrictions; `ga`/`gb` still check one recursor at class `0`), but every *per-class reader* in the
generator now reads its class off the class block, and the prefix (`prefixBinders`) is generated for any number of
classes and motives.

1. **IH readers decode the class** (§12 plan item 1). `mih` (`GenPre`, "minorIhs") and `cgo` (`GenRule`,
   "ruleCalls") replace the `guardP _ 32` hang by the `cfg` decoding (`kindW_cls`/`kindW_tele`): class
   `c = w >>> 32` (hang unless `c <` the class block's length word), telescope `(w &&& (2^32-1)) - 1`, class `c`'s
   `nPc` read off the class block (`guardP` 58). `mih` takes the class block and the slot block (`mih_oms`,
   `mih_osl`, replacing `mih_npc`) and builds the motive variable `fvar (nP + motiveSlotOf slots c)` (`fMsl`, first
   use of `msl`; `motiveSlot_eq` turns the twin's `ClassGen.motVar`); `cgo` takes the class block and a block of
   recursor names indexed by class (`cgo_oms`, `cgo_rnb`, replacing `cgo_npc`/`cgo_rn`), its spec asking
   `classRecOf recCls cvGs t = some rns[t]` for every `t < |rns|` (a class past the block hangs).
   `mih_spec`/`cgo_spec` take `TMBlkR … g.cls` (+ `SlotBlk … g.slots` / the names block) instead of `g.cls = [m]`.
   `blk_len_lt` moved from `K53` to `GenPre`.
2. **`minorTy` at class `c`** (`mty`, `GenPre`): params `[cc, d, oms, osl, nP, cl]` (was class 0's `ds`, `lvls`,
   `nPc` unpacked); reads class `cl`'s `lvls`, `ds`, `nPc` off the block (`guardP` 58/56), the conclusion's motive
   through `msl`. `mty_spec` answers `g.minorTy cl x d` for any `cl < 2^63` (past the block hangs).
3. **`classGenRule` and `classRulesOk` at class `cl`** (`cgr`, `GenRule`; `crl`, `RuleCheck`): the minor-slot search
   (`fms`) at `cl` (was `.const 0`), the class block and the names block passed to `cgo`. `crl_spec` answers
   `classRulesOk … cl xs`; the names block is a premise under the `∀ H` (it is allocated after the context, like the
   pushed block). `cfr` (`FeR`) passes its pushed-names block `[cvG.name]` as the names block (one recursor at class
   0: `classRecOf [0] [cvG] 0 = cvG.name`), and the class block; `cfr_spec` lost `hnpc`, gained `oms`/`TMBlkR`.
4. **`ClassGen.major`, `motiveTy`, `classGenRecTy` at class `c`** (`mjr`, `mot`, `grt`, `GenMotive`): `mjr` takes
   `[oms, fts, cl, d]` — class `cl`'s record off the class block and its former type off a former-type block
   (`BlkAt … g.formerTys`), both hanging past the block (`guardP` 56 on `nIdx`, `|ds|`); `mot` `[oms, fts, cl, d,
   elim]`; `grt` `[pre, |pre|, nP, oms, fts, osl, cl]` (its motive through `msl`). Specs answer `g.major cl d`,
   `g.motiveTy cl d`, `classGenRecTy g cl`.
5. **`prefixBinders` over any number of classes** (`psl`, `pb`, `GenMotive`): `psl` walks the slot stream with a
   running motive count (`psl_mc`, `motCnt slots i`, `motCnt_succ`): a motive slot is `mot` at class
   `motCnt slots i` (the twin's count of motives before it; the twin's anonymous filter predicate is matched with
   `List.filter_congr`), a minor slot `.minor c C _` looks `C` up in class `c`'s block of the constructor
   block-of-blocks (`ga_css`, `PostCCss`'s `PRep … PRep … CCRep`; a class past it hangs) and runs `mty` at `c`. No
   more slot-0-is-the-motive or class-0-only restriction in the prefix. `pb` passes `[ps, sl, n, nP, css, fts, el,
   oms]`.
6. **Threading**: `cro` (`ClassConst`) passes `oms`/`fts`/`osl` to `grt` (still at class 0, its own member/index
   checks still class 0's); `gb` takes `[opp, osl, nsl, nP, oc, nc, nIdx, elim, orr, oms, css, fts]` (lost class 0's
   `ds`, `|ds|`, former type, `ind`, `lvls`, `nPc`); `ga` passes its `ga_css` and allocates the former-type block
   `[ms0.cvT.type]` (`ga_fts`) right before `gb`. `gb_spec` lost `hft`, `hsl0`, `hds`, `hdl`, `hnpc`, gained the
   constructor block-of-blocks and the former-type block. The statements of `ga_spec`, `ctb_spec`, `cbk_spec` and
   `main_pipeline_prelude` are unchanged.

Code table regenerated (no new procedure names; `fMsl` "motiveSlotOf" now reachable and in the table; `gaBody` now
takes the context, `gaBody C`, since it allocates; `check_code_names.py`: the usual 6 BODIES warnings). Full
`lake build` green (0 errors, no `sorry`), `main_pipeline_prelude` unchanged.

What still hangs at k > 1 (ordered plan, continuing §12's; item 1 is done, and the prefix half of item 2):
1. **`cro` at class `c`** (`ClassConst`, `classRecTyOk … c`): read class `c`'s record (`nIdx`, and the member word
   `optNatW member` at record offset 2) instead of taking class 0's `nIdx`/`m.member = some 0`; the member test is
   `rc.tgt == member.getD k` (decode: `0 ↦ k`, `t + 1 ↦ t`; compute it without an `ite` inside a `seq`, e.g.
   `(Mb - 1) + (Mb == 0) * (k + 1)`, or split before the record reads); pass `c` to `grt` (ready, `grt_spec … cl`).
2. **`classRecTysOk` loop** (new procedure over the stream's recursor records `ga_orl`/`ga_nrl` and the `recCls`
   block, `BlkAt … (rd.recCls.map ofNat)` from `ClassRead`): per recursor `r` run `cro` at class `recCls[r]`, collect
   the `cvG` records into a block; `gb_spec` over `p.recs`, `cvRis = p.recs.map (·.cvR)`, `rd.recCls` (drop
   `hrecs : p.recs = [rc]`, `hrc0`).
3. **`genRules` over the recursors** (`FeR`, `cfr`): the push of every rule-less recursor (`classFeR.go` as a loop of
   today's one push), the flush, `crl` per recursor at class `recCls[r]` over `css[recCls[r]]` (`crl_spec` is
   already per class, `cl`), the names block built from `classRecOf recCls cvGs t` for every class (a loop: first `r`
   with `recCls[r] = t`; `cgo` hangs on a class past the block, so a block of the classes that have a recursor is
   enough), the pops in reverse, the flush; `PostGR` over the output list `[(cvG, m, rhss)]`.
4. **`ga_spec`/`ctb_spec` over class lists**: drop `q.cls = [m]`, `p.recs = [rc]`, `p.members = [ms0]`,
   `rd.recCls = [0]`; `ccs_spec` already states everything per class (`classesCtors_one` no longer needed); the
   former-type block must become `formerTysC = ms2.mapM (classFormerTy …)` (today `ga` allocates `[ms0.cvT.type]`;
   for an unnested block it is the class's member's `cvT.type`, a loop over the class block reading each class's
   member and the members' block).
5. **`cts`** (`BlockTail`): `streamKCheck`/`streamRecsCheck`/`blockRecInfosTF` over the output list.
6. **`cbk`**: drop `nm0 = 1`, `nrl = 1`, `ncl = 1`, `nrc = 1`, `rc0 = 0`, slot-0 motive, member-0 class, `tgt = 0`;
   `cbk_spec`/`CBKRun`/`CBKFacts` over all members (`CPSMemberOK`); `cbkInst`'s table branch over a list.
7. **Front end** (`Front/IndLine*`, `IndBoundsP`/`indRun_of_front`), §1 "Front end".

## 14. Mutual blocks, round 8: the recursor types and the rules over every recursor (progress log)

Items 1–3 of §13's plan are done as procedures and specs general in the recursor list; `gb` calls them (still at
`p.recs = [rc]`, `g.cls = [m]`, `recCls = [0]`, because `ga`/`ctb`/`cbk`/`cts` are still one-member).  Every step
ends with a green build; no `sorry`.

1. **`cro` at class `c`** (`ClassConst`, `classRecTyOk … c`): params `[rr, ns, pre, prl, nP, oms, fts, osl, cl]`
   (lost `ni`).  Reads the class block's length (a class past it hangs), class `c`'s record pointer, its `nIdx`
   (`guardP` 56) and its member word (`optNatW`, record offset 2).  An outside class (`member = none`, word `0`)
   hangs (nested blocks only); otherwise the recursor's `tgt` is compared with `word - 1`.  `croTail` (the
   `rP`/`mI` checks, `grt` now at `cl`, the constant check, the defeq) is unchanged otherwise.  `cro_spec` lost
   `hcls`/`hmm`/`hni`, gained `cl < 2^63`.
2. **`classRecTysOk` loop** (`RecTys`, new procedure `crs` "classRecTysOk"): over the stream's recursor records (a
   `PtrsRep … RecRep` block) and the recursors' classes (the `ClassRead` word block `recCls`), `cro` on recursor `i`
   at class `recCls[i]`, the generated constants collected (`PRep … CVRep`, `PostCVGs`); a class list shorter than
   the recursor list hangs.  `crs_spec` answers `classRecTysOk mode fe g k (rcs.drop i) ((rcs.map (·.cvR)).drop i)
   (recCls.drop i)`.  `ptrsRep_len_lt` (a pointer block is shorter than `2^61`).
   *Wiring*: `gb` takes the recursor block and the class block (`gbOrl`, `gbOrc`, new params) and calls `crs`
   (`classRecTysOk_one` inverts the run at one recursor); `ga` passes its `gaOrl` and a new param `gaOrc`; `ctb`
   passes a new param `ctbOrc`; `cbk` passes the `ClassRead` record's class block `cbkOrc`.  `ga_spec`/`ctb_spec`
   gained `orc`/`hRC : BlkAt … (rd.recCls.map ofNat)`.
3. **`genRules` over every recursor** (`RecRules`, `RecPush`, `RecNames`, `RecGen`):
   * `crr` "classRecsRulesOk" (`RecRules`): recursor `i` at class `c = recCls[i]` runs `crl` over class `c`'s
     constructor block (the block-of-blocks `css`), and contributes the triple record `[rules block, constant,
     class c's record]` (`RRRep`, `PostOut`); stops when either list runs out (the twin's zip); a class past `css`
     or the class block hangs.  `crr_spec` answers `classRecsRulesOk mode C.fe pushed g recCls cvGs (cvGs.drop i)
     (recCls.drop i)`.
   * `gpr` "genRulesPush" (`RecPush`): recursor `i`'s rule-less record written (`constRec`, rules block empty), its
     name inserted (present: hang), the flags read, recursors `i+1…` recursively, then the name undone and the
     flags read again; past the last recursor the flush and `crr`.  `gpr_spec` is by fuel induction over contexts
     whose environment is the one with recursors `0…i-1` pushed (`classFeR.go`), answering `gprM … i C.fe`
     (`gprM_succ`/`gprM_end`, `classFeR_go_fst`), and comes back at exactly the entry environment (`PostGP`: the
     constant map answering alike, `sr_fe`/`specR_feI` to switch the environment).
   * `cvn` "constNames" (the pushed names), `frc` "firstRecAt" and `rnb` "classRecNames" (`RecNames`): every
     class's first recursor name, `classRecOf_of_first` (`firstRecFrom`); a class with no recursor hangs.
   * `cfk` "genRulesAll" (`RecGen`): names, recursor names, `gpr`, the flush; the environment handed back is the
     twin's `feBack` (`classFeR`'s pops, flags set back), which answers as the entry one (`classFeR_pop`,
     `classFeR_pop_flags`; `feBack_find`/`_findTable`/`_tblGate`/`_flagsOK`/`_litsPinned`).  `cfk_spec` answers
     `genRules mode C.fe p g recCls cvGs` with `PostGRK` (the output list as triple records).
   *Wiring*: `gb` calls `cfk` instead of `cfr` and returns the first triple (`genRules_out_one` inverts the run at
   one recursor, so `gb_spec`'s `PostGR` is unchanged).  `cfr` (`FeR`) is no longer called.

The statements of `ga_spec` (+ `orc`), `ctb_spec` (+ `orc`), `cbk_spec` and `main_pipeline_prelude` are otherwise
unchanged.  New procedures in the code table: `classRecTysOk`, `classRecsRulesOk`, `genRulesPush`, `constNames`,
`firstRecAt`, `classRecNames`, `genRulesAll`.

Binary (re-emitted, compiled from a snapshot of `checker.pnk` in the scratchpad, literal work included): 113/612
e2e fixtures accepted (95 before; the gain is the literal lines). No change from accept to reject. No fixture
accepted that `e2e-expected.txt` lists as reject/decline/error; the seven accepted `cmp_*_s` files appear only as
the solution half of `--compare` pairs (whole solution exports, checked in full). The mutual fixtures still die
in the front end (`f_line23`), which sits upstream of every piece changed here.

What remains for k > 1 (ordered):
1. **`gb_spec` over the lists**: drop `hrecs`, `hcls`, `hctors`, `[0]`; `recCls = rd.recCls`, `cvRis = p.recs.map
   (·.cvR)`; return the whole output list (`PostGRK`'s `PRep … RRRep`) instead of its first triple, and restate
   `PostGR` over the list (its consumers: `ga`, `ctb`, `cts`).  `hcvd` becomes a statement about
   `classRecTysOk`'s output (every generated type denotes).
2. **`ga_spec`/`ctb_spec` over class lists** (§13 item 4): `ga` still checks one member's pins, one class's table
   entries (`tmn`) and allocates the former-type block `[ms0.cvT.type]`; generalize to `formerTysC`.
3. **`cts`** over the output list (`streamKCheck`/`streamRecsCheck`/`blockRecInfosTF`), §13 item 5.
4. **`cbk`** (§13 item 6) and the **front end** (§13 item 7; the 29 mutual fixtures die there, `f_line23` 7673).

## 15. Mutual blocks, round 9: the checker side over every member, class and recursor (progress log)

Items 1–4 of §14's plan are done: from `cbk` down, every procedure on the block path is stated and proved over the
member, class and recursor lists (unnested blocks).  The front end (§14 item 5) is unchanged: it still hangs unless
the line has one type and one recursor, so the mutual fixtures still die there (`f_line23`).

1. **`gb` over the lists** (`GenRecCheck`).  `gbParams` lost class 0's constructor block, its count, `nIdx` and the
   recursor record (`gb_oc`, `gb_nc`, `gb_ni`, `gb_orr`); the body returns `cfk`'s whole output block.  `gb_spec`
   answers `genRecB mode C.fe p g0 (p.recs.map (·.cvR)) recCls` for any class generator, recursor list and class
   list, with `PostGRK` (the output list as triple records).  Its premises are per recursor (`hlr`, `hks`), per
   class (`hxb`), the class list's bound (`hrcb`), and `hcvd` over `classRecTysOk`'s output list.
   `classRecTysOk_lps` (every generated constant carries some record's level parameters) feeds `cfk`'s `CVDen`/name
   premises.
2. **`ga` over class lists** (`GenRecHead`).  New procedures:
   * `trk` "targetRecPinsAll" (`RecPinsAll`): the twin's `targetRecPins` at any member/recursor count.  `trl`
     "recPinsLoop" checks every record's level parameters (`lpsEq` against member 0's, `elim ::` in front at the
     large eliminator), target below the member count (an auxiliary recursor hangs), and the four reserved pin
     ranges; `trw` "recWantFill" interns `T_m.rec` in member order into a block (`strStepP`, the twin's interning
     order), `trg` "recNamesFill" copies the records' names into a block, `bai` "blkAllIn" checks both inclusions
     (`ndh`), `ndg` the records' names distinct; the record count must equal the member count.  `trkM`/`trk_twin`:
     past the per-record facts the twin's run is the interning and the set test (`blockRecNamesUnreserved_true`,
     the auxiliary list empty, `SplitOK`'s split).  Recursor records may come in any order (the fixtures list them
     sorted by name, not by member).
   * `cft` "classFormerTys" (`FormerTys`): class `i`'s member (record word, an outside class hangs) and that
     member's former type into cell `i` of a block: `ms.mapM (classFormerTy mode fe p.formers)`.
   `ga`'s parameters lost every class-0 field (`ga_orr`, `ga_oq`, `ga_nq`, `ga_lv`, `ga_ty0`, `ga_pa`, `ga_nd`,
   `ga_nm`, `ga_ni`, `ga_ind`, `ga_npc`); it calls `trk`, `csr`, `lgd`, `cns`, `ccs` (dead words `0`), `sll`, `cmc`,
   allocates the former-type block and fills it with `cft`, `elv`, then `gb` with the class block, the block of
   constructor blocks and the former-type block.  `ga_spec` answers `genRecCheck … cls block` for any class list
   with `PostGRK`; `hcvd` is stated over `gaPreL` (the list form of `gaPre`, `gaPre_eq`) and `classRecTysOk`.
   `classesCtors_props`/`classesCtors_len_eq` bound the generated constructor lists.
3. **`cts`/`ctb` over the output list** (`StreamTail`, `BlockTail`).  `sqk` "streamKChecks": per record, its
   generated major's member word (an outside major hangs), constructor count (`< 2^58`, else hang), `kx`, the
   record's K flag; answers `streamKCheck` and learns `OutOK` of every output triple.  `sqr` "streamRecsChecks": per
   record, the rules' shape (`srs`), the types (hash-consed equal, else hang), the right-hand sides' count, `rP < 2^62`
   (else hang), the rules (`srr`), at any environment.  `cts` (params `[out, shape, Q]`): equal counts, `sqk`, the
   flush, `sqr`, the flush, `cq`; `blockRecInfosTF_pure` (every major a member) and `tail_fe` at `recInfosL`.
   `ctb` lost every class-0/member-0 parameter (17 params); `ctb_spec` is stated over the member list
   (constructor counts, `CVDen`, the flattened names distinct, freshness, `nIdx`), the class list, the recursor
   list (`hlr`, `hks`, rule counts) and `hcvd` over `gaPreL`/`classRecTysOk`.
4. **`cbk` over all members** (`CheckBlockK`, `CheckBlockLoops`, `SplitCheck`, `IndArm2`, `IndRun`).
   * The body: member count `< 2^55` (guard) and non-zero, recursor count non-zero, `cnk`, `mok`, `rmFill`, the
     flush, `blockIsRec`, `cps`, `cfa`, `bta`, the pass's pieces read, `ccm` "classesAtMembers" (every class at a
     member, its parameters `< 2^58`), `kf3`, `rtk` "recsAtMembers" (every target a member: the container bit is
     `false`), `cct` (the total constructor count, the block's `numCtors`), `ctb`, `cbkInst` over every recursor.
     The tests `nm0 = 1`, `nrl = 1`, `ncl = 1`, `nrc = 1`, `rc0 = 0`, slot 0 a motive, class at member 0, `tgt = 0`
     are gone.
   * `CBKFacts` (now in `CheckBlockK`) is per member (`CBKMember`) and per recursor (`CBKRec`), plus the split,
     `nP`, the recursor count and every member at the block's level parameters (`lps`); `CBKRun.crt` is stated over
     `gaPreL`/`classRecTysOk` and discharged by `crt_discharge` through con-ron's `classRecTysOk_spec`.
     `cbk_spec_any` is `cbk_spec`.
   * `SplitOK`'s last conjunct (the members' constructors, flattened, are the block's constructor records in order)
     does not follow from `readBlock` at k > 1 (`blockGroups` filters by `ctorMember?`).  The fold's inductive arm
     (`ki`) now checks it at run time right after `readBlock`: `spk` "splitCheck" (`spm` "splitMembers", `spc`
     "splitCtors") compares the members' constructor names with the block's records from index `k` on and the
     block's length with `k + #ctors + #recs`; `blockSplit_layout` and `splitOK_of` turn that and
     `readBlock_facts` (`SplitPre`: the split, one type record per member, one recursor record per recursor; every
     member at `p.lps`) into `SplitOK`.  `IndRun` now gives `BRFacts ∧ SplitPre ∧ (SplitOK → CBKFacts)`;
     `indRun_of_front` derives every member/recursor fact from `IndBoundsP` as before (`readBlock_splitOK`, the
     one-member lemma, is no longer used).

The statement of `main_pipeline_prelude` is unchanged.  New procedures in the code table: `targetRecPinsAll`,
`recPinsLoop`, `recWantFill`, `recNamesFill`, `blkAllIn`, `classFormerTys`, `streamKChecks`, `streamRecsChecks`,
`classesAtMembers`, `recsAtMembers`, `splitCheck`, `splitMembers`, `splitCtors`; `targetRecPins` (the one-member
`trp`) is no longer called.

What remains for k > 1 end to end:
1. **The front end** (`Front/IndLine*`, `IndTwin`), §1 "Front end": a type loop writing `k` `indInfo` records (every
   `numParams` against `tys[0]`, unsafe/nested tests per type), the constructor loop per type at a running offset
   (the twin's `orderBlockCtorsD`), the flattened names distinct, a recursor loop (`numMotives = k`, `numMinors` =
   the constructor total, the `numIndices` check of `checkRecIndicesD` against the type the name prefixes), and the
   block layout `types ++ ctors ++ recs`; `IndShape`/`IndBounds` restated for lists.
2. Nested blocks (§2), and blocks with more than one projection table (`bta` still hangs on two).

## 16. Mutual blocks, round 10: the front end over every type and recursor (progress log)

Item 1 of §15's "What remains" is done: the inductive line (`Front/IndLine.lean`, `indLineG_spec`) is stated and
proved for any number of type, constructor and recursor records (unnested).  The one-type line (`indLine_spec`,
`IndShape`, `IndBounds`, `typePart`/`ctorPart`/`recP`) is gone; `IndLineA`–`H` stay as the library of pieces
(`cvP`, `distP`, `ctorBody`, the rule loop, the robust-record lemmas).  New files:

1. **`IndGTwin`** (pure twin): `processIndG_ok` — `processLineCoreD st (.ind tys cts rcs)` pushes
   `indBlockG st tys cts rcs Ts = types ++ (ctorsOf tys Ts cts) ++ recs` when the types are safe, unnested, at one
   `numParams`; type `i`'s constructors sit at `tyOff tys i` (`tyOff` = the running offset) and carry `CtorTw`
   (`cidx`, `induct`, the telescope); the flattened names are distinct; every recursor carries `RecTw` (counts,
   the index test against every type whose name handle is the recursor name's prefix).  The twin's three loops
   (`orderBlockCtorsD` outer/inner, `checkRecRecordsD`/`checkRecIndicesD`) are proved by induction
   (`outerG_ok`, `innerG_ok`, `recsG_ok`, `recIdxList_ok`); `installG_ok` for the three `mapM`s.
2. **`IndGCtor`**: `indCtorLoopG` (`ctorBodyG`/`ctorCoreG`): as `ctorBody`, but constructor record `G = O + J`
   (running offset `O`) is the type's `J`-th: record index and pointer slot by `G`, name slot and `cidx` by `J`.
   `CtorFactsG` keeps every cell outside the constructor slots.
3. **`IndGName`**: `namePrefixOf(h)` (`nmpreBody`, `specR_nmpreI`): view a name handle, hang unless a string node,
   answer its prefix handle; the store is only read.
4. **`IndGRecIdx`**: `indRecIdxLoop` (`rxCore`): for every type record whose stored name word is the prefix,
   `fPiSortTele` of its stored type must be absent or `nP + numIndices` long (the type records are read back
   through the pointer block: name at `o + 1`, type at `o + 3`).
5. **`IndGRec`**: `recRulesG` (the rules, the record `[5, …]` with `mi`/`rp` from `nP + nT + nC`, the pointer in
   recursor slot `Ri`), `recBodyG` (fields, `cvP`, `namePrefixOf`, `numParams = nP`, `numMotives = nT`,
   `numMinors = nC`, the index loop), `indRecLoop` (`recCoreG`, `RecFactsG`, `RecOKG`).
6. **`IndGType`**: `indTypeLoop` (`tyCoreG`): type record `I` (safe, unnested, `numParams = ilP`), its record and
   pointer slot, its constructor-name block (`lstBlk`), the fit check `|fb| + L ≤ nC`, the constructor loop at
   offset `|fb| = tyOff tys I`, the names appended to `fb` (`appendBlock`; `catF_spec` adds that the answer is
   the old block or fresh, so `fb` stays above the robustness bound), then itself.  `TyFactsG`/`TyOKG`.
7. **`IndLine`** (rewritten): `indLinePG` — the three counts (`nT ≠ 0`, `nT + nC + nR < 2⁵⁵`), `nP` of type 0,
   the pointer block (`nT + nC + nR` slots; types at `ob + 1 + i`, constructors at `ob + 1 + nT + g`, recursors
   at `ob + 1 + nT + nC + r`), the empty block, the empty name block, the type loop, the name count `= nC`,
   `distP` over the flattened names, the recursor loop, the record `[4, nP, ob]` and the push.  `indTailG_spec`
   assembles `processIndG_ok`, `IndBoundsP` (`indBlockG_bounds`) and `IndBlk` (`indBlk_cells`).
   `indLineP C := indLinePG C`; `ILCodesG` = `ILCodes` + the five new lookups + `CatCodes` (in `FrontCodes.ilc`,
   the one changed line of `Apply.lean`; discharged by `front_ok`'s `code_auto'`).

Code table: new procedures `indCtorLoopG`, `indTypeLoop`, `indRecLoop`, `indRecIdxLoop`, `namePrefixOf`
(`appendBlock` was already there); `indCtorLoop` (the one-type loop) is still required by `FrontCodes.cCL`
but no longer called.  `main_pipeline_prelude` is unchanged.

**Binary (re-emitted, cake `--reg_alg=4`, heap 4000, 6 min):** 124/612 fixtures accepted (117 expected-accept,
r9: 112); no expected-reject/decline/error fixture is accepted (the 7 `cmp_*_s` stream halves have no standalone
expectation and were accepted before).  Newly accepted: `ind_mutual_three`, `ind_mutual_zero_ctor`,
`ind_mutual_param_defeq`, `corner_prop_mutual_small`, `restrict_a12_mutual_indexed`.  The front end's die
(`f_line23`) is gone; the line now dies only where it should:

| die (instrumented numbering) | where | expected-accept fixtures | what |
|---|---|---|---|
| 7704 | `f_indTypeLoop` | 122 (all nested blocks) | `numNested ≠ 0` (nested blocks, §2) |
| 3614 | `f_streamRecsChecks` | 35 (6 mutual) | the stream recursor's type is not hash-cons equal to the generated one; the twin then runs `recTyCheck` (defeq up to the telescope), the port hangs (`sqr`) |
| 2274 | `f_checkDefn` | 16 | Nat-op pins (the other agent's) |
| 2907 | `f_reduceMembers` | 10 (`ind_defhead_mutual`) | a member's type stored at a definition |
| 3310 | `f_blockTablesAll` | 8 (5 mutual: `ind_mutual_sort_defeq`, `ind_mutual_wide_telescope`, `mutual_struct_proj`, `tower_mutual`, `corner_unitcaps_mutual_free`) | more than one projection table in a block (`bta`) |
| 7694 | `f_indCtorLoopG` | 1 (`ind_ctor_order`) | constructor records not in block order (the twin reorders them by name) |

What remains for mutual blocks: (1) `recTyCheck` in `sqr` (stream recursor types equal only up to defeq);
(2) `bta`/`cbkInst` over several projection tables; (3) `rmFill` reducing members stored at definitions;
(4) nested blocks (§2), which now die at the type loop's `numNested` test; (5) constructor records in any order
(a name lookup instead of the positional test).

## 17. Nested blocks, round 1: the front end accepts `numNested ≠ 0` (progress log)

Goal of the milestone: nested blocks (`inductive T | mk : List T → T`) end to end.  The twin's nested
machinery is in `Arena/Inductives/{RecCheck,GenRec,Positivity,BlockInstall,StreamRecs}.lean`; every piece below
names the twin function it must refine.

### Step 1 (done): the front end

The twin (`validateIndD`) computes `nested := tys.any (·.numNested != 0)` and then skips the recursor records'
count checks (`numParams`/`numMotives`/`numMinors`/the index test); every record is still installed, and a
recursor's `mi`/`rp` are its OWN `numParams + numMotives + numMinors (+ numIndices)` (an auxiliary recursor
`T.rec_1` has more motives and minors than the block has types and constructors).

* `IndGType`: the type loop no longer reads `numNested` (`TyOKG.nest` dropped).
* New `Front/IndGNest.lean`: `indNestAny(kba, kbn, tpz, I, nT)` (`naCore`, `naCore_spec`) answers
  `bw (nestFrom tys I)`, `nestFrom tys I = (tys.drop I).any (·.numNested != 0)`; heap and state untouched.
* `IndGRec`: `recBodyG` reads the record's `numParams`/`numMotives`/`numMinors`/`numIndices` into
  `il_rpp`/`il_rpm`/`il_rpn`/`il_d` (each guarded `< 2^55`), then `recChkG`: at `il_ns ≠ 0` straight to
  `recRulesG`, else the three equalities and the index loop first.  `recRulesG` computes `mi`/`rp` from
  `il_rpp + il_rpm + il_rpn` (its spec takes those words instead of `nP`/`nT`/`nC`, so `hmi`/`hrp'` are `rfl`).
  The rec loop has a new last parameter `il_ns`; `RecOKG`/`RecFactsG`/`RecPostG` take `ns : Bool` and
  `RecOKG.tw : ns = false → RecTw …` (plus the new field `nm`, the name's table entry).
* `IndGTwin.processIndG_ok`: no `numNested = 0` premise; `hR` asks `RecTw` only when
  `tys.any (·.numNested != 0) = false`.
* `IndLine`: `indTailG` calls `fNestAny` after `distP` and passes `il_ns` to the rec loop; `indTailG_spec`
  takes `pT`/`hpT`/`hTp` (the type list), `ILCodesG` gained `cN` (the `fNestAny` lookup).
  `IndDisp.indL_none` follows `indModsG` (+`ilNs`).  Code table regenerated (`fNestAny` new).

### Where a nested block dies now (diagnostic binary, front end patched as above)

Running the 151 fixtures that died at `f_indTypeLoop` through an instrumented binary with the step-1 front end:
122 (103 expected-accept, 19 expected-reject) die at **`f_targetMajorOf`** (`tmo`, the outside branch: an
auxiliary recursor's major `List T` is no member); 12 reach `f_streamRecsChecks` (the `sqr` defeq gap, owned by
another agent; do not edit `StreamTail.lean` without coordinating), 5 `f_blockTablesAll`, 3 `f_reduceMembers`,
the rest are expected rejects dying in the core checker.  (The patch script: scratchpad `n1/`; patching the
emitted `.pnk` is a cheap way to look past a hang before proving anything.)

### The remaining plan, in pipeline order (each step a green build)

2. **`nestContainer`** (twin `Positivity.nestContainer`/`nestCtorEntry`): a new procedure: `envFindP` of `C`,
   tag `3`, `caps.ctors` (env-heap `ENList` at `o + 8`), `caps.nparams` (`o + 6`); per constructor name
   `envFindP`, tag `4`, `stripPis (nPc + nF)` of its type, `getAppFn`, `viewConst`, name `== C`; answer
   `(nPc, [(cv, nF)])`, or `(caps.nparams, [])` when no constructor qualifies.  The answer's constructors must be a
   `CtorsRep` in the VALUE heap: the stored `cv` lives in the environment heap (`CIE C.EB`), so its level-parameter
   list has to be copied (`EnvCopy.specR_copyEI`) and a fresh `[name, lps, type]` record written.  Needed by step 3
   and by the positivity walk's container frames (step 5).
   **Started** (`T/Ind/NestCont.lean`, imported from `ConPanqueque.lean`, not yet in the code table since nothing
   calls it): `nceBody`/`fNce` "nestCtorEntry" with `nce_spec` (refines `nestEntryOf fe c n := match fe.find? n
   with | some ci => nestCtorEntry c ci | none => pure none`, answer `PostNE`: `0`, or a fresh `[cv, nPc, nF]` whose
   `cv` is a value-heap `CVRep` — the level-parameter block copied with `specR_envBlkCopyI`), and `prepend2P`
   (`prepend2_spec`: a `PairBlk` `[n, w₀ … w₂ₙ₋₁]` with a pair in front, a fresh block — the `CtorsRep` shape).
   Remaining for step 2: the loop over `caps.ctors` (env-heap `ENList`, element `i` at `os + 1 + i`): per name
   `fNce`, recurse, then on a hit `prepend2P` the pair `(cv, nF)` and keep the first hit's `nPc`; the twin side is
   `(l.drop i).filterMapM (nestEntryOf fe c)` (`List.filterMapM_cons`; rewrite it to `f a >>= fun o => rest >>=
   fun cs => pure (match o with | none => cs | some b => b :: cs)` to match the program order); then the outer
   procedure (`envFindP c`, tag `3`, `caps.nparams` at `o + 6`, `caps.ctors` at `o + 8`; `[] ↦ (nparams, [])`).
3. **`targetMajorOf`'s outside branch** (`TargetMajor.tmo`; twin `RecCheck.targetMajorOf`, `none` arm): `pinQuot`
   comparison; `nestContainer`; `ds := args.take nPc` with the length test; each `d` closed (`bvarB = 0`,
   `fvarB ≤ nP`); `nestOcc names 0 0` true for some `d` (`NestOcc`); `targetOutsideInst`: `familyTelescope` (the
   port may hang when `formerDefHeaded`), `instLPFast` at the major's levels, `instPisWith ds`, `piBinders`, the
   sort; `lvlEq? sI p.resSort = some true`.  The record is the same `TMRep` with member word `0`
   (`optNatW none`); `CtorsRep` from step 2.  `tmo_spec` must stop claiming `m.member = some _`.
4. **`checkBlockClasses` over outside classes** (`cmj`, `PassCls`): exactly one class per member already only
   counts members; check that nothing downstream reads `member.get!` (the generator's class walk: `cro`, `ccl`,
   `mih`/`cgo` read the class's member to find its former; an outside class instead uses `targetCtorAt`'s
   `instLPFast` of the outside constructor type, and its former is the outside inductive's instantiated type).
   Several procedures hang at member word `0` today (`cro` and others, §15) — list them with the diagnostic
   binary once step 3 passes.
5. **Positivity through containers** (`CheckPos`/`NestPos`/`NestCtors`/`NestRoot`; twin `nestPos`'s
   `nestCont`, `nestContKey`, `nestContNew`, `nestFrame`, the `NestState` keys/active list and `ctorNfs`): today
   the frame stack is empty and `nestCont` hangs.  This is the largest piece (L).  `nestUniform` is already
   ported (`NestUniform`).
6. **Seeds** (`Seeds`, twin `classSeeds`/`nestSeedOf`, `nestSeeds`): one seed per outside class, then the
   seeds' walk adds their constructors' normal forms to the table.
7. **`blockNestedBit`/`KindsFlat`**: drop the unnested assumption (`kf*`), carry `nested`;
   `blockLargeElimAllowed` at `nested = true` (`LargeElim`).
8. **The generator at outside classes** (`ga`/`gb`: `ClassCtorRec`, `K53`, `GenPre`, `GenRule`, `FeR`,
   `RuleCheck`): `targetCtorAt`'s outside arm, `classLeafAt`, the major/motive of an outside class, the rules'
   `auxRuleFire` (`.nested lvls pins`, `IotaRead`), `targetMajorPins` (`familyKeyCheck`).
9. **`targetRecPins`'s auxiliary names** (`RecPins`/`RecPinsAll`): `T_0.rec_1 … rec_n` as a set.
10. **Stream checks** (`StreamChk`, `StreamRecsAll`; twin `streamNestedOk`, `streamRecsCheck`'s `.nested`
    fire): coordinate with the owner of `StreamTail.lean`.
11. **Install** (`cbkInst`/`ria`): `blockRecs` with `.nested` firing for `tgt ≥ k` (`recFire` is general; `ria`
    currently uses `blockRecs_plain`, which assumes every `tgt < k`).

### Binary after step 1 (cake `--reg_alg=4`, heap 4000)

135/612 fixtures accepted (122 expected-accept; r10: 124/117).  The front-end change itself changes no verdict
(the nested blocks now die in the checker instead of the type loop).  The other 11 new accepts come from the
Nat-op pin work committed in e496911 (`nat_ops`, `nat_ops_edge`, `nat_size_limit_mul_ok`, `direct_fix_vec`,
`sorry_unused`, …) — but **three expected-reject fixtures are now accepted**: `nat_size_limit_mul_big`,
`nat_size_limit_pow_big`, `nat_size_limit_pow_huge_exp` (con-leche rejects them on its literal size limit).  This
is the Nat-op path, not the inductive path; it needs the owner of `T/Decl/NatPin.lean` (the size guard of the
certified Nat operations).  The 3 `nat_*_bad_base` and 7 `cmp_*_s` accepts have no expectation line.

### Progress after round 2 (commits 445d2cf, 3314be3)

- **Step 3 done** (`ClassMajors.lean`): `targetOutsideInst`, `targetMajorOut`; `tmo` calls the outside branch when no
  member matches.
- **Step 4 done** (`FamilyKey.lean`): `targetPinTys` (`tpt`), `checkSpineAt` (`csa`), `familyKeyCheck` (`fkc`; a
  former stored at a definition hangs, `reducedFormer` not ported), `targetMajorPins` (`tmp`, a procedure taking the
  `TMRep` record and `rP`).  `classMajors` calls `fTargetMajorPins` in place of the old member-word hang;
  `cmj_spec`/`cbc_spec` gained `hs`, `hk`, `hac` (from `CPSCodes.k`/`.ac` in `CheckPass`), `cmj_spec`'s `hpnP` is now
  `< 2^62`.  Code table: 808 entries.
- **Binary after step 4** (instrumented run `scratchpad/s4`): 158 expected-accept accepted (unchanged); the nested
  fixtures moved from `f_targetMajorOf` to **`f_nestPos` (109)**.  Others: `f_reduceMembers` 14, `f_blockTablesAll`
  14, `f_checkDefn` 11, `f_classSeedsNone` 5.  No new unexpected accept.

### Step 5 scope (next)

The twin's nested positivity is the mutual block `nestFields`/`nestCtors`/`nestFrame`/`nestContNew`/`nestContKey`/
`nestCont`/`nestPos` (`Positivity.lean` ~900–1230) over a `NestState` (`keys : Array NestKey`, `active : List NestKey`,
`ctorNfs : Array NestCtorNf`), with helpers `nestGroupCtors`, `nestBlockOf`, `nestFrameMates`, `nestGrowGroup`,
`nestAcceptGroup`, `nestWalkStack`.  The port's `nestPos` (`NestPos.lean`) is stateless and hangs at a container
application.  Needed: a heap representation of `NestState` (key records `[ind, us, ds]`, an active list, a
constructor-normal-form list), the per-function procedures with SpecR proofs (one mutual fuel induction, like
`Inst1`/`ExI`), and threading the state's `ctorNfs` out to `classSeeds`/`nestSeeds` (step 6).  Largest remaining piece.

### Step 5 progress (commits b2a94ca … be7b3b3; all proved, none wired yet)

| Twin | Port | File |
|---|---|---|
| `familyKeyChecks` | `fksBody`/`fks_spec` | `FamilyKey.lean` |
| `ds.allM (fvarB ≤ b)` | `fclBody`/`fcl_spec` (`fvClosedAll`, 1/0) | `NestKeys.lean` |
| `NestKey ==`, `keys.contains` | `beq`/`bq`/`ke`/`km` (`NKRep`, `nestKey_beq_iff`); `PRep` moved here | `NestKeys.lean` |
| `piBinders` with the binders as a block | `pbbBody`/`pbb_spec`, `ppBody` (`prependBlk`) | `NestInst.lean` |
| `nestOcc`/`anyM` leave the state alone | `Pres`, `nestOccGo_pres`, `nestOcc_pres`, `anyM_pres` | `NestInst.lean` |
| `nestInstType` | `nitBody`/`nit_spec` (`PostNIT`: `[nI, ty]`) | `NestInst.lean` |
| `nestAcceptGroup` | `nagBody`/`nag_spec` over `acceptL` (`nestAcceptGroup_toList`) | `NestGroup.lean` |
| `nestFrameMates` | `nmmBody` (`nameMem`), `fgBody` (`frameMatesGo` = `nestFrameMates.go`), `nfmBody` | `NestGroup.lean` |
| `nestGrowGroup` | `nggBody`/`ngg_spec`, a group = `[names block, types block]` (`PostGrp`) | `NestGroup.lean` |
| — | `appendBlock` (`cat`) moved here from `CheckPos` | `NestGroup.lean` |
| `nestGroupCtors` | `cpuBody` (`ctorsPush`), `ngcBody`/`ngc_spec`; frame constructors = `PRep … CtorRec` of `[cv, nF]` records (`PostCRs`) | `NestGroup.lean` |

Import layering: `FamilyKey` is below `NestPos`/`NestCtors`; `NestKeys` → `NestPos` → … ; `NestInst` (imports `NestPos`,
`FamilyKey`, `BlockTele`) → `NestGroup` (imports `NestFields`) → `CheckPos`; `ClassMajors` imports `NestInst`.  The
mutual group must live in a new file above `NestGroup` and below `CheckPos` (the root caller).

Remaining for step 5, in order:
1. ~~`nestGroupCtors`~~ done (9e473a6).
2. `nestHoleAt` / the frame stack: a `NestHole` record `[cname, lvls, dsBlk, base, nIdx]`, `prog` a `PRep`; root holes
   computed from `ctx`.
3. `nestWalkStack` (= `fvClosedAll` then `[]` or `prog`).
4. The mutual group in one file: non-root `nestCtors` (copy `NestCtors.lean`'s root version, frame names/holes
   abstracted with `nestCrest`, fuel the walk's), `nestFields` (copy `NestFields.lean`), `nestPos` with the container arm
   (`nestCont` → `nestContainer`, idx `anyNestOcc`, `pinQuot`, params closed via `bvarB`/`fvarB`, `nestInstType`, full
   application, `nestContKey`: `keyMem` on `active` (hang on hit) and on `keys` when closed, else `nestContNew`:
   `nestWalkStack`, `nestFrameMates`, `nestGrowGroup`, active pushed, `nestFrame` (`familyKeyChecks`, holes via
   `piBinders`/`internFVarE`, `nestGroupCtors`, non-root `nestCtors`), `nestAcceptGroup` when closed, active restored).
   `NestState` in the heap: `[keys PRep, active PRep, ctorNfs PRep]`.  One proof by strong induction on the twin's
   termination measure `(root?1:0, fuel, tag, size)` — model on `Knot`/`Inst1`.
5. Rewire `CheckPos`/`NestRoot` to the new group; the old frameless `NestPos`/`NestFields`/`NestCtors` become the
   group's root case or are deleted.

### Members stored at a definition (`f_reduceMembers`, 14 expected-accept fixtures)

Done (c735b45, `ReduceMember.lean`, proved, not wired): `whnfTelescope` (`wtBody`/`wt_spec`, `PostWT` with the
domains' count) and `reducedFormer`'s type (`rdfBody`/`rdf_spec` against `reducedTy`, `reducedFormer_eq`).
Remaining:
1. `reduceMember` (twin `BlockTail.reduceMember`): `formerDefHeaded` (`fFs`); the declined names
   `[pinStringOfList, pinListNil, pinListCons, pinCharOfNat, pinBool]` (pin slots `PIN_STRING_OF_LIST` … in
   `Pins.lean`; read them off `C.pins` like `AndPin`'s pin reads) — a hit hangs; `checkConstantVal` (the defn arm's
   `cc` procedure); `reducedFormer`; the knot's `isDefEq` of the declared type against the reduct (false hangs); a
   fresh member record with `cvT := { cvT with type := ty }` (copy the `CVRep` record with the new type word).
2. `rmFill` must then return a FRESH members block (`PtrsRep … MemberRep`) instead of `r = ms.drop i`; `cbk_spec`
   (CheckBlockK.lean ~387) currently relies on the members being unchanged and must switch to the new block from
   there on (the reduced members are what every later check reads).
   **Update:** `reduceMember` is done as `rmcBody`/`rmc_spec` against `reducedCv` (`reduceMember_eq`): the
   declined-pin checks (`specR_pimSkip` over `pinNameMem` at slots 6, 8–9, 12, 29), `ccv_full`, `rdf_spec`, the knot's
   defeq at depth 0, and a fresh `CVRep` record with the reduct as type.  Remaining is item 2: the twin passes
   `{ p₀ with members := ms }` to `checkBlockPass` only (`blockIsRec`/`blockTables` keep `p₀`), so the port needs a fresh
   members block and a fresh shape record for `cps`, `cps_spec`'s `CPSMemberOK` facts for the reduced constants, and
   `cbk_spec`'s later facts restated for the reduced shape.
   **Progress (item 2, wired):** `T/Ind/ReduceMembers.lean` (above `ReduceMember`/`NestCtors`; `CheckBlock.lean`
   is now only an import hub, since `IdxIns` imports it): `rmFill(ms, i, k, nP, out)` = the twin's `reduceMembers`
   (flush, `rmc`, a fresh 4-word member record, appended to `out` with `fAppend`; `MemsAt` invariant), `rms(sh)`
   allocates the empty block, runs `rmFill` and a fresh 7-word shape with the new members (`rms_spec`:
   `ShapeRep … { p₀ with members := r }`).  Twin side: `reduceMembers_keep` (`memKeep`: declared, nIdx, ctors,
   cvT name and level parameters unchanged; `memKeep_mem`/`memKeep_ctors`/`memKeep_len`).  `cbk` calls `rms`
   (`CBKCodes.rms`) and passes the fresh shape to `cps`; the pass runs at the store floor raised to `s4` (after
   `blockIsRec`), since the reducts are new nodes: `cps_spec` at `ctxSt (ctxH C H4) s4.store`, `CPSMemberOK` of
   the reduced members from `memKeep_mem` + `cvDen_ext`/`sumCtorOK_ext`.  `CBKRun.bn` is restated along the
   twin's `cbkPre` from a checking state (as `crt`), discharged by `Front/IndRun.bn_discharge`
   (`reduceMembers_spec` → `BT.dShape_members` → `blockNestCtx_facts`).  `ctb`'s member facts go through
   `memKeep`; `blockTables`/`cfa`/`cct`/`bta` keep the original block, as the twin does.
   Binary (lit/d17): 303/329 expected accepts (d16: 291), no new unexpected accept.  Of the 14, 12 accept;
   `complete_c10_idx_delta_recfield` and `ind_defhead_nested` now die at `f_targetOutsideInst`.  Note `cbk_spec`
   now takes ~70 min to elaborate (`maxHeartbeats` raised to 200M); splitting it is worth doing.

### Step 5: the mutual group — concrete design (for the next round)

All helpers are proved (`NestKeys`, `NestInst`, `NestGroup`, `FamilyKey`, `ReduceMember`).  New file `NestFrames.lean`
(imports `NestGroup`, `ClassMajors`-free; above `NestGroup`, below `CheckPos`).

**Data.**  A `NestState` is a fresh 3-word block `[keys, active, nfs]`: `keys`/`active` are `PRep … NKRep`, `nfs` is
`PRep … NfRep` (the existing `NestCtors` representation).  `prog` is `PRep … HoleRep`.  The context is passed as
`ms` (members pointer: names and `nIdx`), `nP`, `lvls`, `params` block, `sort`; `hiAt n = nP + ms.length + n`.

**Procedures** (each mirrors the twin function of the same name; every twin `fail` is a hang):
1. `npF(fu, dep, kb, e, ctx…, prog, ns)` → `[kindW, expr, ns']`: as `npBody` (whnf; `nestOcc` at `hi = hiAt |prog|`;
   forall arm recursing at `fu-1`), the fvar arm via `holeAt` (root hole `i < hiAt 0` → recursive/reflexive kind,
   frame hole → `inProgress` = 3; index count compared with `holeAt`'s answer), the const arm: hang when the name is a
   member (`fMemFindIdx`), else `ncF` at `fu-1` and the kind it answers.
2. `ncF` (`nestCont`): `nestContainer`; `|args| < nPc` hangs; `anyNestOcc` from `nPc` (`ay` takes a start index);
   `pinQuot` comparison; `ds` = `blockSlice` (`fTkb`) of the first `nPc`; `closedAll` (`ckl`, hangs on false = the
   twin's fail); `nestInstType`; `|args| ≠ nPc + nI` hangs; then `nckF`.
3. `nckF` (`nestContKey`): `keyMem` on `active` (hit hangs); `fvClosedAll ds (hiAt 0)`; closed and `keyMem` on `keys`
   → answer `.nested (kb ≠ 0)` (kind word 11 / 7) with `ns`; else `ncnF`.
4. `ncnF` (`nestContNew`): `wp := closed ? [] : prog` (`nestWalkStack`); `nestFrameMates`; `hw := hiAt |wp|`;
   `nestGrowGroup` from `[(n, cty)]`; new procedure `keysOf(gn, us, ds)` (key records) `cat` `active`; `nfrF`;
   `nestAcceptGroup` when closed; answer `[kind, [keys, ns.active, ns2.nfs]]`.
5. `nfrF` (`nestFrame`): `familyKeyChecks`; new `framesOf(gn, gt, us, ds, hi)` (hole records, `nIdx` from
   `piBindersBlk`'s count); `prog2 := cat prog frames`; `nestGroupCtors`; new `holesOf(gt, hi)` (`internFVarE (hi+i)`);
   `nctF` non-root at `hi + |grp|` with `names = gn`; answer its state.
6. `nctF` (`nestCtors`, root and non-root): generalise `NestCtors.nctBody` — names/holes/prog/`us`/`ds` as
   parameters, the fuel `whnfWalkFuel crest` at the root and the caller's `fu` otherwise, constructors from a
   `PRep … CtorRec` block (`nestGroupCtors`' output) or the root's `CtorsRep`; `nestCtorNf` at `prog`.
7. `nfF` (`nestFields`): generalise `NestFields.nfBody` with `prog`/`ns` threading, calling `npF`.

**Proof.**  One induction on `fuel` proving all seven specs at once (at level `k+1`: `npF` uses `ncF` at `k`; then
`nfF`, `nctF`(non-root), `nfrF`, `ncnF`, `nckF`, `ncF` at `k+1` in that order, inner inductions on `nF`/`cs`); the
root `nctF` afterwards at any fuel.  Then `CheckPos`/`NestRoot` call `nctF` root instead of the frameless chain.

### Step 5 done (68545a7, 08f933e); step 6 design

Step 5 is proved and wired: `NestFrames*.lean` (the group, `NestFramesAll.nqf_all`/`ncg_root`), `NestRootF` replaces
`nestRoot` in `CheckPos`.  On the fixtures every nested block now passes positivity and stops at `classSeedsNone`.

Step 6 (`classSeeds` + `nestSeeds`, twin `BlockTail.checkBlockPass`), new file `SeedsF.lean` above `NestFramesAll`:
1. `sdo` (`nestSeedOf`): the key `[I, us, ds2]` with `ds2 = ds.mapM (replaceApps names lvls 0 nP ; targetCanonParams
   (params ++ holes))` (`rpt_spec` with the members block as names, `tcp_spec` with the `ds ++ holes` block; `rf_keyMap`),
   and `nPc`.
2. `csf` (`classSeeds`): over the class block (`TMBlk`), member word `0` → a seed, else skip; a `PRep` of seed records.
3. `nsf` (`nestSeeds`): per seed, the fuel `foldl max (whnfWalkFuel d) fuelSlack` (`wwf` loop), a runtime `lsViewP` of
   the key's levels (hang if dangling; the view gives `denoteLs` at the current store, then the floor is raised),
   `nestInstType` at `hiAt 0`, guards (fuel `< 2^58`, `nPc`/`|ds| < 2^56`), `nestContKeyF` at the empty stack with the
   threaded state (`NCKSpec` from `nqf_all`'s chain at every good context).
4. `CheckPos` returns the state block (not only `ctorNfs`); `CheckPass` calls `csf`/`nsf` and reads the table from the
   final state's third word.

### Step 6 done (95dfd65, 4e50194)

`SeedsF.lean` (`sdo`/`csf`/`sfl`/`nsf`, all proved) is wired: `CheckPos` returns the whole state block (`PostCBP`
has `NSRep`); `CheckPass` (`cps`) builds the `params ++ holes` block (two `cat`s), runs `classSeedsF` over the
classes and `nestSeedsF` from the positivity state (guard: seed count `< 2^58`), and returns `[outs, ctorNfs]` as
its positivity pair.  The proof raises the store floor right after `blockNestCtx` (context `C3`) so the walk
context's levels denote at the floor (`NGood` built at `ctxH C3 H6`, lifted with `nGood_H`).  `ctx_tr` to a
`set`-bound heap can time out: transport at a plain context first, or use a generic lemma (`sdCodes_H`).

Binary: the same verdicts (186 accepted, 168/329 expected-accepts); the 118 nested blocks now die in `ccm`
("classesAtMembers", every class at a member) inside `cbk` instead of in the seeds.  Next: `ccm` over outside
classes together with step 7 (`kf*`) and step 8 (the generator at outside classes).

### Steps 7–8 progress (deee66c, d07d106, b35c791)

Done (proved, wired, binary unchanged until `ccm` goes):
- `cfo` (`ClassFormerOut.lean`): an outside class's former type; `cft` calls it (no hang on member word 0).
- `cco` outside branch: the constructor's stored record found by name, its type/level parameters checked equal to
  the class's copy (runtime check, so `sr_tyDen`/`sr_lpDen` give the denotations without threading `EnvCV`
  facts), `instLPFast` at the class's levels.  `ccl`/`ccs` no longer need classes at members.
- `ano` (`AnyOutside.lean`); `lea`/`lgd` take the nested bit; `ga_spec` is stated over `genRecCheck … nb …`
  (`genRecCheck_eq` general; `genRecA`/`gaPreL` take `nb`).  `ctb` still passes `0`.

Remaining for nested blocks end to end (in order):
1. `sqk` (StreamTail): outside major → expected K `false` (no hang); `OutOK` keeps only the constructor bound.
2. Rule infos at outside majors: a procedure for `auxRuleFire` (`viewLs` of the class's levels into a heap block,
   `abstractPrefixList rP ds` via `abstractRangeFast`), `generatedRules`/`blockRecInfosTF` no longer pure
   (`blockRecInfosTF_pure` only at member outputs); the heap rule records carry `.nested lvls pins`.
3. `sqr`: `generatedFire` + `streamNestedOk`/`streamNestedDom` (`liftLooseBVarsFast`, bvar interning, block
   compares) before `streamRecCompare`.
4. `StreamPush`/install (`cbkInst`/`ria`): `blockRecs` with `.nested` fires for `tgt ≥ k`.
5. `cbk`: drop `ccm`/`kf3`/`rtk` hangs; compute `blockNestedBit` (kinds flat ? some `tgt ≥ k` : true) and pass it
   to `ctb`/`ga`; the class facts for outside classes' constructors (`hnfc`, `hmsb`, `hclsC`) from the class
   block itself (constructor counts/fields are stored in the class record) instead of from members.

Progress (8cf6ab1, 524bca5, 949c58a): item 2 done — `AuxFire.lean` (`apFill`, `arf` = `auxRuleFire`, `viewAllE`,
`FireDenL`), `GenFire.lean` (`gfw` = `generatedFire` as environment words, `specR_idxInsIF`: pushes a recursor
whose rules' fires denote), `rgw`/`grq` take fire words, `gps` pushes each generated recursor at `gfw`'s fire,
`gpsM` effectful in `blockRecInfosTF` (returns the infos; `cts` applies `tail_fe` to them).  Still member-only
upstream: `sqk` hangs on an outside major (so `OutOK` keeps its member part), `sqr` simplifies `generatedFire` with
it.  Next: `sno`/`snd` (`generatedFire` + `streamNestedOk`/`streamNestedDom`) in `sqr`, then `sqk`/`OutOK`.

Progress (edde76b): items 1 and 3 done — `StreamNested.lean` (`liftPinsFill`, `snd` = `streamNestedOk` at a nested
fire, `sno` = `generatedFire >>= streamNestedOk`), `sqr` calls `sno` (guards `rP`, `mI` < 2^62), `sqk` takes an
outside major's K as `false`, `OutOK` is only the constructor bound.

Item 4 plan (install): `rin` computes the fire with `fx` (`recFire`, params `[tgt, k, mI, rP, ty]`; `rin` gains
`k`), writes the record at that fire (`rq_spec` already takes any heap `FireE`), pushes with `specR_idxInsIF`; the
`FireDenL` comes from a hypothesis `∀ sa sb f, StateOK sa → PinsOK sa → Ext C.St sa.store → recFire p rc sa =
.ok (f, sb) → FireDen f sb.store` (as `br_spec`'s `hRD`, discharged in `IndRun` by `recFires_den`) plus the level
count bound from the heap record.  `ria`/`cbkInst` are restated over `blockRecs p rcs >>= pushAll` (per-element
bind; pushes are pure), `CheckBlockK` drops `blockRecs_plain`.

Progress (cf71f2b, f6b26ec, 3192c3c): items 4 and 5 done — install at `recFire` fires (`rin` calls `fx`,
`specR_idxInsIF`, `ria`/`cbkInst` over `blockRecs`, `CBKRun.fires` via `recFires_den`, `cbk` takes `hpa`);
`ctb` takes the nested bit (`CBKRun.crt`/`crt_discharge` at any bit); `kf*` decide flatness, `rtk` decides "some
target ≥ k", `cbk` passes `!flat || outer` = `blockNestedBit`; `ccm` checks bounds (`cfb`: constructor fields
< 2^56) instead of membership.  Binary (851 table entries): 186 accepted (unchanged); the 116 nested fixtures now
die in `targetRecPinsAll` (step 9).

Step 9 plan: `trk` hangs unless records = members and every target < k (`trl`).  Generalize to the twin: `own`
= records with `tgt < k` against `T_m.rec` (as now, over `own`), `aux` = the rest against `n₀.rec_{i+1}`
(`i < |aux|`, needs a decimal `Nat.repr` procedure to build the string `rec_<i+1>` and intern it), both as sets
(`bai` both ways + counts), all names distinct (`ndg`), level parameters/reserved names over every record.

Step 9 done (2fa9f15): `T/Ind/RecAux.lean` — `ran` (intern `.str p "rec_<d>"`, `d < 100` from digits `t`,`u`;
bytes by `decide` over `d < 100`), `tra` (aux names `n₀.rec_{i+1}` into a block; carries the digits; hangs past
`rec_99`), `trf` (record names selected by `tgt < k == f`, returns the count).  `trk`: `trl` drops the target
check; `trkSel` builds own/aux name blocks, `tra` the wanted aux names; checks own count = k, `bai` both ways for
each kind, `ndg` over all names; `nr < 2^58` guard replaces `nr = k`.  `trkM`/`trk_twin` follow the twin
(`n₀` = first member's name, loaded as `trkN0`).  Binary: nested fixtures (106) then die in `classRecTyOk` at an
outside class (member word 0).

Step 10 (uncommitted at time of writing): `cro` compares the record's target with `croTgE = mb - 1 + (mb == 0)·(k+1)`
(= `member.getD k`); `k` plumbed `ga → gb (gbK) → crs (crsK) → cro (croK)`.

Step 10 done (4d9220e): binary 271/329 expected-accept.  Step 11 done (4cb3990): `tpd`/`tcc` answer `false`;
`tmn` returns the class's matching entries as a block, `cns` a block of per-class blocks (`PostCns`), `ccs`
reads class `i`'s table from it (`tbls`, per-class `hnfs`), `ga` instantiates `ccs_spec` at `ctxH C H4`.
Binary 283/329.  Remaining expected-accept rejects: reduceMembers 14, checkDefn 11 (Nat div pins: user
decision), prelude override with renamed copies (main 352/326/323, 6; needs frontOf-style move semantics in
OverPass + bridge), hoist (main 385, 4), classRecNames 3, internApp 3, misc 6.

## Nat operation pins, con-ron's way (USER DECISION 2026-12-01)

The theorem stops fixing `pins = []`: like con-ron's `Capstone` (`hpins : decode text = ok pins`, con-leche's
theorems hold at every pin list), `main_pipeline_prelude` will conclude
`∃ pins, decodePins pinText = some pins ∧ PureRun pins (preparePrelude pre r.decls) Env.empty E`.  Nothing proves the
embedded data equals con-leche's `natOpPinSets`.  Plan:
1. **Pin text.**  An offline script turns con-leche's four JSON dumps (`deps/con-leche/pins/*.json`, ~650 KB each,
   newest first) into a text the existing scanner reads: the pin expressions as export lines (`in`/`ie`/`il` …),
   then one record line per pin set (toolchain string, the eight value pins, the proof lists, the type pins).
   `decodePins` (Lean) = `parseChunks` of the text + the record layer; the program parses it at startup through
   the proved front end, after the prelude (`Prelude/Text.lean` shows how a large text is embedded).
2. **Interning** (`internPinSets`, con-ron `Checker.lean:149`): the records into `INatOpPinSet`s in the store.
3. **The gate**: port `checkDivModPin` and its parts (con-ron `Arena/DeclCheck.lean` ~180–745: `divModPinGuard`,
   `groundGuards`, `typePinsGuard`, `divModCertsGuard`, `checkDivModCerts` with `substConstAll`/`substConst0`,
   `checkTypePins`, `checkDivModPinValue`, the variant loop) into `T/Decl/NatPin` in place of the hang at pins
   21–28.
4. **Threading**: the fold's pin list from the startup records instead of `[]` (`PureRun`, `checkDecl` pins
   argument through `fold_spec`/`step_spec`/`Main4`).
5. Restate `main_pipeline_prelude` (and `_P`, `_D`).

Step 1 done (ebc8b09): `scripts/gen_pins_text.py` → `pins/pins.ndjson` (1.4 MB, 132 axiom records), `Prelude/Pins.lean`
`decodePins`; checked with con-leche's own `parseChunks` that it decodes to exactly `natOpPinSets` (4 sets).

Step 2 design (not started): the prelude is embedded as ~2 000 word stores (`preStoreP`) and parsed by `parseP2`
(fresh tables, registry kept); the pin text is ~90× larger, so embedding it as stores would blow up the CakeML
compile.  Read it through the FFI instead, as con-ron's `--pins FILE`: a second `fRead` (length-prefixed, like the
stream) into its own buffer before the stream's, parsed by a third `parseP2`-style pass whose records go to a
separate registry (never folded); then `internPinSets` builds the in-store pin sets from those records.  The theorem
gains the second read event and concludes `∃ rP, parseChunks [pinBytes] = .ok rP ∧ ∃ pins, decodePins
rP.decls.toList = some pins ∧ … PureRun pins …`.  The C driver (`pancake/` FFI) concatenates or sequences the two
inputs; `make -C pancake checker` and `scratchpad/lit/run.sh` pass the pin file.

Nat pins progress (99feb96): `Prelude/PinsI.lean` `decodePinsI st ds` (the parsed records' handles as con-ron
`INatOpPinSet`s) and `decodePinsI_denote` (records denoting `dsP` ⇒ `PinsDenote st ips (decodePins dsP)`), proved.
Finding: `fold_spec`/`step_spec` are already generic in the twin's `pins : List INatOpPinSet` (the port never reads
them; it hangs at the division family), so step 4 (threading) is free at the twin level.  Remaining: (a) the program
reads the pin file (second FFI read into the input buffer after the prelude's parse), parses it with a `parseP2`-style
pass, decodes the new records into in-heap pin-set records (`decodePinsI`'s port), and resets the registry count so
the fold never sees them — `twin3` gains `feedAll … pinBytes` and `decodePinsI`, `Post3`/`main_pipeline_prelude`
the pin read and `∃ pins, decodePins rP.decls.toList = some pins ∧ PureRun pins …`; (b) `checkDivModPin` reading
those records (a pointer to them in the fold's context).

### Nat pins step (a): concrete design (Rest3/Main4)

Layout facts: the input buffer is `[j0, j0 + Lw)` and the heap frontier is `F = j0 + Lw`, so after the stream's and
the prelude's parses the buffer is scratch (the override pass later uses `j0 + 4096 …` for its second registry).
`preludeP` becomes
    kNQ := |registry|; preStoreP (capP (parseP2 (kNP := |registry|; readPinsP (capP (parseP2
      (decodePinsP (resetRegP (overP (hoistP foldCallP))))))))
* `readPinsP`: `extCall fReadPins` into `[j0, j0 + Lw)` (the stream read's `read_step` is generic in the FFI name),
  the length guard, `kBA`/`kBN` as `restP3` sets them; `BufOK` of the pin bytes as `rest_spec3` gets it from
  `writeH`.
* the second `parseP2` appends the pin records (twin: `feedAll (stPre s0 st2.decls) pinBytes`, `feedAll_withPre`).
* `decodePinsP`: walks registry entries `[kNP, |registry|)`, compares each record's name handle with the handles of
  `tc`/`pin`/`proof`/`tpin` (interned once with `strStepP`; hash-consing makes handle equality name equality,
  `declares_denote`), checks a `tc` type is a `strVal` node, and builds the pin-set records in the heap
  (`PinSetRep`: the sixteen term words, the eight proof blocks, the eight type-pin blocks; the toolchain string
  is not represented) — hang wherever `decodePinsI` is `none`.  Twin: `decodePinsI s3.store (st3.decls.drop
  st2.size) = some ips` (plus the role interns, which are hits).
* `resetRegP`: the registry count back to `kNP` (`DeclsRel` of the prefix: a `declsRel_take` lemma).
* `foldCall_spec ips …` with `PinsDenote s3.store ips pinsP` from `decodePinsI_denote`; `seq_bridge'` at `ips`.
* `Post3`/`Verdict3`: the pin read event, `∃ rPin, parseBytes pinBytes = .ok rPin ∧ ∃ pins, decodePins
  rPin.decls.toList = some pins ∧ PureRun pins …`; `main_pipeline_prelude` likewise.
* C driver: `ffireadpins` reads the file named by `$CONPANQUEQUE_PINS` (default `pins/pins.ndjson`) with the
  same length-header convention; `scratchpad/lit/run.sh` sets it.
* Simplification: the theorem need not name the pin read's FFI event (con-leche's theorems hold at every pin
  list, as con-ron's `hpins` is a free premise): `Verdict3` gains `∃ pinBytes rPin pins, parseBytes pinBytes = .ok
  rPin ∧ decodePins rPin.decls.toList = some pins ∧ PureRun pins …`, so `Post3` needs no ioEvents.  The pin read
  is `read_step` at `fReadPins` (Stop, or the buffer written: `header_value`, `bufOK_of_read` as in `rest_spec3`),
  then `capP_spec` and `parseP2_spec` as for the prelude; `DeclsRel` survives the buffer write by
  `declsRel_agree` (the registry ends below `j0 + 1`, records start at `F = j0 + Lw`).
Done so far: pin records are opaques (157bb60; the front end takes axioms only at pinned names); C driver
`ffireadpins` (pancake/ffi_checker.c).  The debug driver (scratchpad/cake3/ffi_dbg.c) needs the same function once
the program calls it.
* **Correction:** the pin read cannot sit inside `restP3`: `SpecR`'s twin is fixed before the run, and the twin
  must parse the pin bytes.  So read the pins at top level, right after the stream read (`core_verdict3`, which
  already does `read_step` before `rest_spec3`), into the TOP `LwP = 2^18` words of the input buffer (2 MB; the
  pin text is 1.4 MB): the stream read's length becomes `8 * (Lw - LwP)` (its buffer `[j0, j0 + Lw - LwP)`; the
  prelude stores at `j0 + 1 …` and the override pass's second registry at `j0 + 4096 … j0 + 4097 + capD` stay below
  `j0 + Lw - LwP`), the pin read writes `[j0 + Lw - LwP, j0 + Lw)` (`read_step` is stated over `kRA`/`kRL`:
  reassign them around the second call, or generalise it to two fresh locals).  `rest_spec3` then takes both byte
  lists and `twin3 s b bP` parses `bP` (after the prelude, `parseP2` from `bufJ = j0 + Lw - LwP + 1`) before the
  override pass; `F = j0 + Lw` is unchanged.

### Nat pins step (a) done (program reads and parses the pin file; theorem at the decoded pins)

* `mainCore3` reads the pin file first (`fReadPins`, FFI `readpins`, `8 * LwP` bytes at `jP = j0F + (Lw - LwP)`,
  `LwP = 2^18`), then the stream (`8 * (Lw - LwP)` bytes at `j0F`); `frontAssigns3` (Main4) sets `kRM` to the
  stream's bound, `kRPM := 8 * LwP - 16`, `kRP := cA jP` (`frontAssigns` itself is unchanged: Main3 uses it).
* `restP3`: both headers loaded and guarded; `kBA`, `kPA`.  `preludeP` gains `pinsParseP` (save the registry count
  in `kNP`, `capP` + `parseP2` on the pin bytes, `store kRB kNP`); `declsRel_prefix` for the reset.
* `twin3 s b bP` parses `bP` after the prelude and folds at `pinsOf s.store st2 st3 =
  (decodePinsI … (st3.decls.drop st2.size)).getD []`; `Verdict3 b bP` / `main_pipeline_prelude*` conclude
  `∃ nbP pins, (pins = [] ∨ ∃ rP, parseBytes (inputOf nbP …) = .ok rP ∧ decodePins rP.decls = some pins) ∧ PureRun pins …`.
* **The frame through a parse.**  The pin bytes must survive the stream's and the prelude's parses, which nothing
  stated.  `FrontSt` gained a parameter `pX : PinX` (a kept byte block `⟨j, bs⟩`, `PinX.none` empty) and a field
  `pin : pX.OK rb capD F H` (packed in the image, between the registry and the frontier); every line keeps it
  (`pinX_set`, `pinX_agree` in `frontSt_set*`/`frontSt_decl`).  `initP_spec`/`initP2_spec`/`parseP_spec`/
  `parseP2_spec` take `pX` and `hpin`; the dispatchers carry `pX` as an auto-bound implicit.
* The program does not yet build in-heap pin sets (step (b) will need `decodePinsI`'s port and a pointer for the fold).

### Nat pins step (b): the division family's gate (progress note)

* **The gate** (con-ron `checkDivModPin` and its parts), all SpecR-proved against the twin:
  `T/Decl/DmEnv` (`divModEnvGuard` + the stored value at the pushed environment, `dmgBody`; `nbBody` now runs
  the `Bool`-constructor conjunct at the eight names instead of stopping), `DmGuards` (`groundGuards`,
  `typePinGuard`/`typePinsGuard`, the heap shapes `EList`/`TPList`/`OpsRep`/`SetsRep`), `DmSubst`
  (`substConstAll`), `DmCert`…`DmCert4`, `DmEq` (`substConst0List`, `constsResolveAll`, `divModCertGuard`,
  `divModCertsGuardGo`, `divModCertApplied`, `checkDivModCerts`, `checkTypePins`, `eqAt1`), `DmStmts`…`DmStmts3`
  (`certCtx` and the seven branches of `divModCertStmts`, interns in the twin's order), `DmSel` (the selectors'
  comparison chain computed once, `dmIdx`, and the walk to the operation), `DmLoop` (`checkDivModPinLoop`),
  `DmTop` (`checkDivModPin`, and `divModPinAt`, the gate at a definition).  `checkDefn` calls `divModPinAt`
  where it used to stop at pins 21–28.
* **The pin sets in the heap**: `T/Decl/PinDec`…`PinDec3` decode the pin file's records (the registry slots past
  the prelude's) into `SetsRep` cells: each record's role off its name node (`.str 0 x`, the bytes compared, the
  level-parameter count), the scans, the proof and type-pin lists, the operations and the sets.  The pure model
  is `Prelude/PinsDec` (`decSetsI`, `decSetsI_decode`: when it succeeds, `decodePinsI` gives the same sets);
  the program hangs wherever the model is `none`, so its result is exactly `pinsOf …`.  No interns: the roles
  are read off the name nodes, so `twin3` is unchanged.
* **Threading**: the pin-set word is a procedure parameter (fold `foS`, step `stS`, `checkDefn` `kdS` —
  `kddParams`; `foldCallP` takes it as an expression).  A `Ctx` field is a compile-time constant of the code, a
  global would add a conjunct to `SR` and to every frame lemma, an environment-image cell would move the pin
  block's layout; a parameter touches four procedures and their specs.  The word `0` means no sets (the loop
  stops at once), so the older pipelines (`mainP`, `mainP2`) pass `.const 0` and stay generic in their pins.
* **Placement**: the decoding runs after the hoist pass, right before the fold.  The registry count is cut back
  before the override pass, but the slots and the records stay (`Prelude/PinSlots`: `PinSlots`, kept through the
  count's store and the override pass's `Agree` by `pinSlots_keep`), so the pin-set cells are allocated after
  every pass that rewrites the image and only the fold's prefix growth follows.

## Prelude copies moved, con-leche's way (progress note)

con-leche's `preparePrelude` (`frontOf`/`pick`/`preludeKey`/`declares`, `ConLeche/Frontend/Prepare.lean`) MOVES the
stream's own copy of each prelude declaration into that prelude slot: for each prelude record `p`, in order, the
first remaining stream record whose `names` contains `preludeKey p` takes `p`'s slot whatever it says and leaves
the stream; later duplicates stay in the rest.  The port's override pass used to demand that copy be the prelude
record word for word (`eqP`: `recEqP`/`blkEqP`) and the only stream record of that key (`scanP`), hanging
otherwise, and folded `ps ++ ds.filter (keep ps)`.  It now does what con-leche does.

* **The program** (`Prelude/OverPass.lean`, `overP`): the second registry (`kRA + 8·4096`) gets, in slot `j`, the
  pointer of the first unmarked stream record declaring `key(P_j)` (`keyP`, then `declP` per record), else
  `P_j`'s own pointer, and then the unmarked stream records in order.  The marks live in the second registry's
  slots `np + k` (`k < nq`): cleared first (`clearBody`), set by `pickBody`, read and overwritten in place by
  `restBody` (it writes slot `np + w` with `w ≤ k` after reading mark `k`), so the pass still writes only inside
  `Agree (j0 + 4096) (j0 + 4096 + 1 + capD)` — the pin slots in the first registry, `pinSlots_keep`,
  `frontSt_prefix`, the hoist pass and the fold are untouched.  No new procedure: the code table is unchanged.
* **The model** (`Prelude/Defs.lean`): `pickW`/`frontW` are con-leche's `pickSpec`/`frontSpec` on handles; the
  index view the program computes is `firstUn`/`marksAt`/`frontAt` (marks as `Nat → Bool`), and `frontW_idx`
  proves it equals `frontW` (via `pickW_sel`: picking from the unmarked indices is `find?` + marking, and
  `frontW_snoc`).  `KeyW P` (every prelude record has a first name) replaces `OverW`.
* **The proofs**: `clear_step`, `pickBody_step`/`pick_step` (`PickSt`: marks, taken flag, `ovD`'s record, by
  `pickR = (range i).find? …`), `frontBody_step`/`front_step` (`FrontInv`), `restBody_step`/`rest_step`
  (`RestInv`, `keptI`), `overP_spec` (continuation at `DeclsRel … ((frontW P Q).1 ++ (frontW P Q).2)` and
  `KeyW P`).  At con-leche's records: `pickW_denote`/`frontW_denote` (`Prelude/OverDen.lean`, by
  `declares_denote`), `preparePrelude_front` (`Prelude/Prep.lean`: under `HoistOK` of front ++ rest, the prepared
  stream is `frontSpec`'s front ++ rest, by `frontOf_toList`), `final_verdict` (`Prelude/Final.lean`).
  `joinedI` (`Prelude/Rest3.lean`) is now `frontW` of the prelude over the stream; `Post3` carries `KeyW`.
  `main_pipeline_prelude`'s statement is unchanged.
* **Removed as dead**: `Prelude/Front.lean` (`keep`, `OverOK`, `frontSpec_over`, `frontOf_over`), `joined`,
  `preparePrelude_over`, `OverW`, `keepW`, `overOK_of_overW`, `denoteDecls_keep`, `scanP`/`eqP`/`innerBody`/
  `streamBody`/`copyBody` and their steps, `recEqP`/`lpEqP`/`cmpAt` (OverStep), `blkEqP`/`cieEqP` and the
  member/rule comparisons (BlkEq), `recEnc_eq` and its injectivity lemmas (RecEq), 18 override locals.
* **Not in scope / next**: the hoist pass (`hoistP`, die 386 in `main`: `natop_order`, `natop_before_ble`,
  `nat_size`, `nat_size_ok`) still demands `hoistNatOpGround` be the identity.
* **Run d18** (scratchpad `pipe18.sh`, `lit/d18`): full build EXIT 0, 0 errors, 0 sorry; 309/329 expected accepts
  (d17: 303).  New accepts: `basis_eq_other_names`, `basis_eq_rec_motive_name`, `pre_decline_imax_field`,
  `basis_quot_other_names`, `basis_quot_all_other_names`, `tower_prelude`.  Unexpected accepts: the same 18
  explained ones as d17, none new.  Expected rejects that used to hang in the override pass now reject in the fold
  (e.g. `basis_eq_rec_swapped_names_bad`, `prelude_bool_redefined`, `tower_quot`).  Die numbers shifted −38 (the
  pass has fewer hang sites).  Remaining expected-accept rejects: `f_internApp` 551 ×8, `main` 348 ×4 (hoist pass),
  `f_targetOutsideInst` ×2, `f_feed` 8559 ×2 and 8571, `f_indCtorLoopG`, `f_skipBraced`, `f_bigDiv`.

## Ground hoist, con-leche's way (progress note)

con-leche's `preparePrelude` runs `hoistNatOpGround Declaration.usedConsts` on front ++ rest
(`ConLeche/Frontend/NatOpGround.lean`): a pinned `Nat` operation record whose `natOpDeps` ground is first declared
after it gets that ground, and the ground's closure under `usedConsts` restricted to records after the operation,
moved in front of it.  The port used to check the no-move case only (`HoistOK`, hang otherwise).  It now computes
the reorder.

* **What con-leche computes** (`Prelude/HoistSpec.lean`, pure, generic in `used`): `hoistTargets_spec` —
  `(hoistTargets used ds)[k]? = tgtOf (ReachP used ds) ds.size k`: record `k`'s target is the FIRST operation `i`
  whose `Reach` (least set holding `i`'s late grounds, closed under the edges `k → m` "k uses a name whose first
  declaring record is m", `m > i`, `m ≠ k`) contains `k`.  Stack order and the per-record dedup do not matter
  (proved by unfolding the `while` with `Lean.Loop.forIn_eq_of_monadTail`, invariants `OpInv`/`DfsInv`, a
  lexicographic measure).  `nameIdx_eq`: the name index is `firstDecl` (first declaring record).
  `mergeSort_hoist`/`hoistNatOpGround_eq`: the hoist is `(hoistOrder tgt n).map ds[·]!` where `hoistOrder` lists, for
  each position `p`, the records targeting `p` (ascending) then `p` unless it moved (sorted-perm uniqueness,
  `List.Perm.eq_of_pairwise`).  `Prelude/UsedConsts.lean`: `usedConsts_iff` — `n ∈ usedConsts d ↔ ∃ e ∈ exprsP d,
  mentionsAnyConst [n] e`; the `Std.HashSet Expr` dedup is irrelevant (`usedConstsGo_spec`, pending-ancestor
  invariant).
* **The handle model** (`Prelude/HoistW.lean`): `exprsOf`, `Ment` (mentions, through denotations), `firstW`,
  `EdgeW`, `SeedW` (via `opTable` and the pin words), `tgtW`, `hoistI`; `hoistI_denote`: the hoisted handle list
  denotes `(hoistNatOpGround usedConsts X).1`.  `opTable` moved here (old `HoistDen.lean` deleted).
* **The program** (`Prelude/HoistProg.lean`, `hoistP Cp`): allocate `2ℓ` words (`allocP Cp`, hang if `ℓ ≥ 2^58`):
  codes `T` (`0` / `2t+1` pending / `2t+2` expanded) and a copy of the registry's slots.  Outer loop over records
  (`recordBody`): at an operation's record (`opsP`, name word vs pin words), each ground's first declaring record
  (`firstP`, via `declP`) is marked when later and unreached (`seedP`); then `closureP` scans until nothing is
  pending, expanding each pending record (`expandP`): for every unreached later record `m`, the edge test `edgeP`
  — over `m`'s names (block members included), `mentP` asks the existing `mentionsAnyGo` procedure (`fMx`) on each
  of the record's expressions (type, value, members' types, recursors' rule rhs) with a one-name block, then
  `firstP` checks the name's first declaring record is `m`.  Write-back (`outBody`): for each `p`, if `p` is an
  operation's record (`opTestP`) the records with code `2p+2`, then `p` if its code is `0`, from the copy into the
  registry.  No new procedure (code table unchanged); `main` takes `Cprog` for the allocation bounds
  (`restP3 Cprog`, `mainP3 Cp`, `preludeP Cp`).  Cost: linear when no ground is late (mathlib's toolchain order);
  with late grounds `O(|closure| · names · |record|)` `mentionsAnyGo` walks.
* **The proofs**: `HoistFirst` (`HzFix`, `HzHeap`, `firstP_step`), `HoistMent` (`mentCall_step` with
  `mentionsAnyGo_spec`, `rules_step`, `members_step`, `mentP_step`), `HoistEdge` (`nameStep_step`, `edgeP_step`),
  `HoistModel` (codes vs first targets: `GI`, `CI`, `ClosedX`, `ci_exit`), `HoistClos` (`HzSt`, `expandP_step`,
  `scan_step`, `closureP_step`), `HoistOuter` (`seedP`/`seedsP`/`opsP`/`recordBody`/`outerP_step`), `HoistOut`
  (`initP_step`, `opTestP_step`, `moveP_step`, `outBody_step`, `outP_step`, `declsRel_out`), `HoistPass`
  (`hoistP_spec`: continuation at `DeclsRel … (hoistI s.store P.names L).toArray`, heap kept outside the registry's
  slots and extended).  `Prep.preparePrelude_eq` (no `HoistOK`), `Final.final_verdict` (at `hoistI`),
  `Rest3` (twin3/Post3 fold over `hoistI`).  `main_pipeline_prelude`'s statement is unchanged.
* **Run d19** (scratchpad `pipe19.sh`, `lit/d19`): full build EXIT 0, 0 errors, 0 sorry; 312/329 expected accepts
  (d18: 309).  New accepts: `natop_order`, `natop_before_ble`, `nat_size`.  `nat_size_ok` now passes the hoist and
  dies in `f_nbPow` (its `1^4000000000`/`2^16777216` literals).  One new unexpected accept,
  `nat_size_limit_shift_big`: it has a late ground (`Nat.sub` after `Nat.shiftLeft`, so it used to die in the hoist
  check) and its expected reject comes from `tests/arena.sh`'s `--max-nat-size=16` flag, the same explained case as
  `nat_size_limit_mul_big`/`pow_big`/`pow_huge_exp` (the port runs at the default size limit).  The other 18
  unexpected accepts are unchanged.  Remaining expected-accept rejects: `f_internApp` ×8, `f_targetOutsideInst` ×2,
  `f_feed` ×3, `f_indCtorLoopG`, `f_skipBraced`, `f_bigDiv`, `f_nbPow`.

## Capacities raised for scale (progress note, 2026-12-02)

Goal: millions of names and expressions and multi-GB exports without hitting a fixed capacity (a
capacity hit is a sound `reject`/no verdict, but useless at scale). Only the concrete layout and the
start-up constants changed: every procedure reads its table geometry from the descriptors and its
heap bounds from `Ctx`, so no `T/` or `V/` proof was touched (only `Code/Layout.lean` and
`Start/{InitCtx,InitMem,InitSR}.lean` rebuild, plus the regenerated code table).

### Limits before and after

| what | where | before | after |
|---|---|---|---|
| hash slots per table / memo (`gN = 2^gB`) | `Code/Layout.lean` | 2^17 | 2^26 |
| rows per table / memo (`gCap`, handle index `< 2^26`) | same | 2^17 (load 1.0 when full) | 2^25 (load ≤ 1/2) |
| key heap per table (`gKcap`, words) | same | 2^20 | 2^27 |
| band per table/memo (`TW`), 38 + 37 bands | same | 16 MiB | 4 GiB |
| env heap (`ENw`, words) | same | 2^24 | 2^30 |
| value heap (`HNw`, words; also `appendWord`'s blocks) | same | 2^28 (2 GiB) | 2^35 (256 GiB) |
| frontend id tables (`capF`, each) | `Start/InitCtx.lean` | 2^20 | 2^28 |
| declaration registry (`capD`) | same | 2^18 | 2^24 |
| input buffer (`Lw` words; stream ≤ `8·(Lw−LwP)−16` bytes) | same | 2^24 (≈126 MiB) | 2^31 (≈16 GiB) |
| harness mapping (`PNK_MEM_SIZE` default) | `pancake/ffi_checker.c` | 4096 MiB | 577552 + 1024 MiB |

The geometry now lives in one place (`gB`, `gN`, `gCap`, `gKcap`, `TW`, `ENw`, `HNw` in
`Code/Layout.lean`); `InitMem.SZ_mib : SZ = 577552 * 2^20` pins the extent that `ffi_checker.c`'s
`PNK_LAYOUT_MIB` must match. The mapping is `MAP_NORESERVE` anonymous memory: 564 GiB of address space,
only touched pages cost memory, fresh pages read zero (`InitMem`). `inR_geoAt`'s band bound went from
`2^34` to `2^40`.

### Scale results (instrumented binary, `gen.py SHAPE N`, 900 s timeout, 8 runs in parallel)

| shape N | stream | before (d19) | after |
|---|---|---|---|
| chain 10000 | 2 MB | accept 0.22 s | accept 0.37 s |
| chain 100000 | 20 MB | accept 2.80 s | accept 2.57 s |
| chain 1000000 | 206 MB | die `main` (input > 126 MiB) | accept 23.6 s, 3.1 GB |
| spine 5000 | 1 MB | accept 0.46 s | accept 0.50 s |
| spine 16000 | 4 MB | die `f_appendWord` (value heap) | accept 3.8 s, 6.2 GB |
| spine 100000 | 20 MB | die `f_appendWord` | killed at 58 GB RSS (quadratic `appendWord`) |
| many 300000 | 46 MB | die `f_internNStr` (key heap) | accept 5.9 s |
| many 1000000 | 153 MB | die `main` (input) | accept 21.5 s, 1.6 GB |
| telescope 20000 | 4 MB | die `f_appendWord` | accept 4.7 s, 6.5 GB |
| telescope 160000 | 30 MB | die `f_internBVar` (table full) | stopped (quadratic heap, est. > 300 GB) |
| dag 6400 | 0.5 MB | accept 0.07 s | accept 0.15 s |
| delta 32000 | 8 MB | accept 5.22 s | accept 1.17 s |
| delta 100000 | 24 MB | accept 47.0 s | accept 3.13 s |
| ctors 1000 | 79 MB | die `f_internLam` (table full) | accept 37.2 s, 21.7 GB |
| ctors 2000 | 321 MB | die `main` (input) | killed at 89 GB RSS |
| fields 8000 | 5 MB | die `f_appendWord` | accept 12.2 s, 10.8 GB |
| fanout 32000 | 9 MB | die `f_appendWord` | accept 11.2 s, 8.7 GB |
| fanout 320000 | 89 MB | die `f_internNStr` | killed at 92 GB RSS |
| lets 32000 | 3 MB | accept 0.20 s | accept 0.26 s |
| lets 100000 | 8 MB | die `f_internLet` (table full, 54 s) | accept 0.58 s |
| lparams 32000 | 4 MB | accept 112 s | accept 96 s |
| thm 64000 | 3 MB | accept 18.3 s | accept 0.27 s |
| thm 200000 | 8 MB | die `f_internApp` (table full) | accept 0.87 s |
| many 5000000 (release binary) | 778 MB | die `main` (input) | accept 98 s, 7.1 GB |

Linear probing at load ≤ 1/2 instead of a full 2^17 table removes the slowdowns near full
(delta, thm, lets). Fixtures: 317/329 expected accepts (d19: 312); the 5 new accepts died in
`f_internApp` before. Three expected accepts that died in `f_internApp` (`eager_open_nat_control`,
`natmul_deep_major`, `strict_succ_counter`) now run past the 60 s fixture timeout (the first two
still had no verdict at 600 s, at about 2 GB: unary Nat peeling, ~4 s in con-leche, a speed gap rather than a capacity limit); `whnf_core_loop` and
`whnf_delta_loop` (expected 124) now time out instead of dying on a full table.

### Remaining limits

- **Quadratic `appendWord`** (`inferSpine`, `inferLams`/`inferPis`, `getAppSpine`, the binder
  telescopes): each step copies the accumulated block into a fresh one, so an n-argument spine or an
  n-binder telescope allocates ~n²/2 words of value heap that is never reclaimed. spine/fanout/fields
  ~30000 and telescope ~40000 need tens of GB. Fix: an amortized buffer (doubling, in-place push when the
  block is at the heap top) proved against the same twin, or a per-declaration heap reset; both change
  procedures under `T/Core` that `cbk_spec` imports.
- **Bump-only value heap**: nothing is reclaimed across declarations; a full mathlib run needs its total
  allocation below 256 GiB *and* below physical memory. A per-declaration mark/reset would need a
  frame argument for every cached handle into the heap.
- **Handles**: 26-bit index field (`V/EIntern.lean` `cap < 2^26`, `ESort` `≤ 2^26`), so `gCap ≤ 2^25`
  per kind and tier with the current load factor; more needs a wider handle word.
- **Uniform geometry**: every one of the 75 bands has the same 2.5 GiB table; a busy table's slot
  array (512 MiB) is fully touched after ~130k random inserts. Per-kind geometry would cut RSS.
- Input ≤ 16 GiB (`Lw`), registry ≤ 2^24 declarations, env heap 8 GiB: raise in `InitCtx`/`Layout`
  (then `PNK_LAYOUT_MIB` and `SZ_mib`).

## General multi-limb `Nat` div, mod and gcd (progress note, 2026-12-02)

The real `Init` export (lean4export 4.33, 58k declarations) died at `f_bigMod`: `dmCore` only divided
operands of at most one limb (`wdivLoop`), and `UInt8.size_dvd_usizeSize` (decl 6975) reduces
`USize.size % 256` with `USize.size = 2^64` (two limbs). `nat_div_declined` died for the same reason.
`Gcd.lean` had the same limit.

- `T/Big/DivMath.lean`: the arithmetic. `shc` (carry of the in-place `2 r + c`), `shl1_digit`/`shc_succ`,
  `ld_step` (with `P e = a / 2^e`: `P e % b` and `P e / b` from `P (e+1)` and bit `e`), `bit_limb`,
  `qw_step`, `dg_add_top`/`bor_top`/`dg_sub_top` (the borrow of `(t + B^w) - b` over `w` limbs is `t < b`),
  `div_digit`.
- `T/Big/Div.lean`: `dmBody C isMod` is binary long division over raw limbs, for operands of any length.
  `dm_spec` is unchanged (`pure (dmRes isMod a b)`, `PostH`). With `w = limbs b + 1`, one call allocates
  `T` (w+1), the divisor padded to `w` digits, `R` (w+1) and `Q` (limbs a + 1): O(limbs), nothing per bit.
  For each limb of `a` from the top (`dvLimbLoop`) and each of its bits (`ldBitLoop`, bit `63 - m` by a
  variable shift): `shLoop` doubles `R` in place and brings the bit in, `sbLoop` writes `R - b` to `T`
  (`sdigitP`, the borrow chain of `Sub.lean`), `copyLoop` copies `T` back when there was no borrow, and the
  verdict is shifted into the quotient word, stored when the limb is done. Both blocks are trimmed by
  `subLoop3` and get their headers (`fin_spec`). The middle and outer loops use `step_forH`, a counted loop
  whose invariant fixes the image and locals only up to a predicate (`DLay` layout + `dvRaw` digit runs +
  `dvQD` written quotient digits); the inner loops are `step_forI` over `fillI` images.
- `T/Big/Gcd.lean`: recursive Euclid, `gcd(x, y) = y = 0 ? x : gcd(y, bigMod(x, y))`, by strong induction
  on `y` (`gcd_spec_aux`). `gcd_spec` gained the two code hypotheses (`fDm true`, `fGcd`); `fDm`/`fGcd`
  moved from `NatBin.lean` to `Gcd.lean` (same namespace). `nbGcd_spec` passes `hc.dm true`, `hc.gcd`.
- Cost: `64 · limbs a` bit steps of `O(limbs b)` each; gcd recursion depth is the number of Euclid steps.

### Results (d21, `pipe21.sh`)

Full build EXIT 0, no errors, no `sorry`. Fixtures 318/329 expected accepts (d20: 317): the only change is
`nat_div_declined` (was `f_bigDiv`), which now accepts. The 19 unexpected accepts are the same as before.
Real `Init`: the instrumented binary gets past `UInt8.size_dvd_usizeSize` and now stops at **`f_checkOpaque`**
(83 s, 9.4 GB) on the opaque `Lean.reduceNat` (decl 19968; `Lean.reduceBool` is decl 56725). `koBody`
hangs at every name among pins 43 and 44 (`rejectP`), where the twin runs
`checkReducePin` (`ConRon/Arena/DeclCheck.lean`). That gate checks that `reduceStoredOk` holds at the pushed
environment, then `checkReducePinPre` at `feBack`: `reduceElemOk`, `reducePinGuard`, `isDefEqCore value pin`, and
`isDefEqCore (value x) x` with `x = fvar 0 : Nat/Bool`. An exploration-only binary with that one die patched to
`skip` (`lit/x21`, unsound, not for use) **accepts the whole `Init` export in 176.5 s at 16.3 GB peak RSS**, so
the reduce-opaque gate is the last blocker found. To port it, follow the division gate (`DmTop.lean`): an
`rpmBody` gate at the opaque arm, like `dmmBody`, and `kd_spec`'s handling of `dmm` for the arm. The pieces exist: `findTagP`/`pinP`/`cmpEP`/`cmpRP`
(`T/Quot/Arm.lean`, used by `ofRedP` for the same `reduceStoredOk`/`reduceElemOk` reads); `genE` interns the pinned
`fun b => b`; the value guards (`vg_spec`) and the defeq procedure handle the rest.

## The reduce-operation gate at an opaque (progress note, 2026-12-02)

`koBody` used to hang at `Lean.reduceNat`/`Lean.reduceBool` (pins 43, 44), the last blocker on the real
`Init` export. It now calls `reducePinAt` (`fRpm`, `T/Decl/StepKo.lean`), the twin's `checkReducePin`, wired
like the division gate in `kd_spec`: the gate returns `PostNP` (an environment answering as `C.fe`'s), and the
install, flags, flush and reserved names run at that environment.

- `rpmBody`: the name not among pins 43..44 returns at once (`pure C.fe`); otherwise pin 43's name picks the
  arm (`c == reduceNatName`, as the twin's every `reduceOpCvA`/`reduceElemOk`/`reduceDeclPin`/`reduceCertVar`).
- `rpArmP C ie ce cr pe`: `pinP cr` + `cmpRP 0` (`reduceStoredOk` at `fe.push ci`, which finds the record
  itself), then `findTagP ie 3` + `pinP ce` + `cmpEP 0` (`reduceElemOk`; `fe.find?` of `feBack` rewritten to
  `C.fe`'s), then `rpTailP`.
- `rpTailP`: `genE` interns the pinned `fun x => x` (behind `offCheckP`; `internExpr_of_plain` turns the twin's
  memoised `internExpr` into `plainE`), the four `reducePinGuard` guards by the value guards' procedures
  (`fLBB`, `fHasFvar`, `fAt` on the record's own level block, which `cmpRP` showed empty, `fCrff`), the pin
  interned again, `defeq` at depth 0, then `x = fvar 0 (const elem [])` (`fInternConst`, `fInternFVar`),
  `app value x` (`fInternApp`), `defeq` at depth 1. Any `false` hangs.
- The environment: proofs stay at `ctxH C H`; only around `fCrff` and the two `defeq` calls does
  `specR_toFe`/`specR_ofFe` switch to `ctxFe C (feBack C.fe ci)` (find/table/literal flags agree). `genE`
  under `ctxFe` does not unify with the code's `genE C`, hence the local switches.
- Twin regrouping: `rpTail` (= `checkReducePinPre` past the element guard, `checkReducePinPre_eq` by `rfl`);
  `specR_pinI4`/`specR_pinCII4` are `specR_pinI`/`specR_pinCII` that also keep `kdV`.
- Proofs: `rpTail_spec` (generic over the element pin `ie` and pin `pe`, given `reduceDeclPin c ≡ internExpr pe`
  and `reduceCertVar c ≡ constE (pin ie) >>= fvar 0` at pin-correct states), `rpNat_spec`, `rpBool_spec`,
  `rp_spec`, and `ko_spec` (moved here from `StepDefn.lean`, now taking `RpCodes`, `FrontOK`, `hA`).
  `RpCodes` (`QCodes`, `fInternFVar`, `fRpm`) is a new `FoldCodes` field; `step_spec` takes `hrp`.

### Results (d22, `pipe22.sh`)

Full build EXIT 0, no errors, no `sorry` (885 table entries, one more: `reducePinAt`). Fixtures unchanged from
d21 by die function name: 318/329 expected accepts, the same 19 explained unexpected accepts. **Real `Init`
(lean4export 4.33, `scratchpad/real/init.ndjson`): `lit/d22/dbg_checker` accepts, 2:49.6 wall clock,
16.3 GB peak RSS** (`/usr/bin/time -v`). No blocker left on that export.

## Linear-memory accumulators: blocks with capacity (progress note, 2026-12-03)

`appendWord` (`T/Ex/AppendFn.lean`) builds `xs ++ [x]` as a fresh block, and the value heap is append-only
(`C.H <+: H'`, never freed), so a sequence built by `n` appends costs `n²/2` words: a spine of 10⁵ arguments
needed ~40 GB. The same holds for every recursion that copies its sub-result to add one word (an inline
`prependP`/copy loop after the recursive call). con-ron's `Array.push` is amortised in place and its lists are
GC'd. The port now gets the same asymptotics with blocks that own spare room.

**Push at the end (`T/Ex/CapBlk.lean`, `T/Ex/PushCap.lean`).** `pushCPx C x` keeps the block layout
`[k, x₀ … xₖ₋₁]`, so every `BlkAt` reader is unchanged, but a block of length `k` owns `c` data cells, `c` the
least power of two `≥ k` (`0` for `k = 0`; `CInv k c`). A push tests `k &&& (k - 1) = 0` (true at every power
of two and at `0`, `cinv_test`): then it copies into a fresh block with `2k + 1` data cells (`k < 2^59`, else
`hang`); otherwise it writes `x` into cell `k` and bumps the header in place. `pushCapWord` (`fPushC`) is the
same program as a callable function; `getAppArgs` inlines it.

Writing in place breaks the image-prefix discipline, so ownership is explicit:
- `CapAt H L o xs c := BlkAt H o xs ∧ CInv |xs| c ∧ (|xs| < c → L ≤ o ∧ o + c < |H|)`: a non-full block's
  footprint lies past the boundary `L`. Full blocks (any block of length `0` or `1`, `capAt_of_blk`) are never
  written, so callers' fresh empty/singleton blocks need nothing.
- `PostPC` / the continuation of `pushCx_spec`: `|H| ≤ |H'|`; a changed cell `j < |H|` has `L ≤ o ≤ j ≤ o + c`;
  the new block is in place (`o' = o, c' = c`) or fresh (`|H| ≤ o'`). Helpers: `prefix_frame` (the image below
  `L` is kept), `capAt_frameD`/`blkAt_frameD` (blocks with disjoint footprints survive), `capAt_mono`, `capAt_L`.
- `specR_callPC` is the call rule, built on `specR_callNIA` (the callee's image need not extend the caller's).

**Prepend at the front (`T/Ex/CapBlkF.lean`).** For recursions that build `x :: rest` after their recursive call,
`prependCPx C x` keeps the same layout but owns `c - k` spare cells *in front of* the header
(`CapAtF H L o xs c := BlkAt H o xs ∧ CInv |xs| c ∧ (|xs| < c → L + (c - |xs|) ≤ o)`). With room it writes `x`
over the old header (cell `o`) and the new header into cell `o - 1`; the block moves to `o - 1`. A full block is
copied into a fresh allocation of `2k + 2` cells with the header at offset `k`. `PostAF`/`postAF_postA` are the
`PostA` analogues.

**Recursions.** Two patterns:
- *Non-tail recursion returning a block* (`getAppArgs`, `stripLams`/`stripPis`, `prefixVarsGo`,
  `liftFieldDoms`, `liftIdxArgs`, `targetPiDomsWith`, `classFieldsOf`): the callee returns a capacity block owned
  past *its* entry image (`PostAC`, `PostSPC`, `PostAF`, `PostSLC`, `PostKSC`); the caller pushes/prepends in place
  with `L` = the callee's entry length, then `prefix_frame` gives back its own prefix and `capAt(F)_L` weakens the
  boundary to its own entry. The old statement (`PostA`, `PostSP`, `PostSL`, `PostKS`) survives unchanged as a
  corollary (`gaa_spec`, `strip_spec`, `pvg_spec`, `lf_spec`, `li_spec`, `tpw_spec`, `cfs_spec`), so no caller
  changed.
- *Tail-recursive worker with an accumulator* (inferSpine, inferLams, inferPis, openPisRawGo, defeqBinders,
  whnfApp): the spec takes a boundary image `HL` (the image of its top-level caller), `HL <+: H`,
  `CapAt H HL.length …`, and promises `PostK (ctxH C HL)` instead of `PostK (ctxH C H)`; the self-call uses
  `specR_callNIA`. The old statement is a corollary for an initial block of length `≤ 1` (`op_spec`, `db_spec`,
  …; callers add one `(by simp)`). `whnfApp` starts from `getAppArgs`'s block, so `whnfCoreStepApp` first copies
  it into a capacity block (`capCopyWord`, `T/Ex/CapCopy.lean`).

**`appendBlock`** (`T/Ind/NestGroup.lean`, 17 callers in the inductive-group code) appended a block word by word
through `appendWord`; it now calls `blockCat` (`T/Ex/BlkCat.lean`): one exact-size allocation and two copy
loops, `O(|xs| + |ys|)`.

**The `telescope` time cliff (diagnosis, not fixed).** `telescope` ran in 2.7 s at 32000 binders and 77 s at
33000. Above `2^15 - 1` binders the expression data's loose-bvar field saturates (con-leche's `satRange`, a
deliberate representation choice), so `bvarB` falls back to the exact memoized walk `bvarBoundGo`. Its memo is a
generic word table, and the word hash (`hashW`, `V/Key.lean`) folds `h ↦ h·M + w`: a one-word key hashes to
itself, tables index by the low bits and probe linearly, so consecutive handle indices of several expression tags
fill one contiguous run that every later probe walks (~`10^10` probe steps at 33000). con-ron's `HashMap` mixes,
so its fallback walk is linear. Tried and reverted: `hStep h w = t ⊕ (t >> 32)`, `t = (h + w)·M` (proof change
confined to `hash_step`) removed the cliff (`telescope` 4·10⁴: 110 s → 5.3 s, 10⁵: timeout → 23 s) but cost
~1.1 s and ~150 MB at every input size and made the Init export 2:38/16.1 GB → 3:40/19.3 GB (the scattered keys
touch many more table pages). A fix needs a mix that keeps locality for the common tables (e.g. mixing only in
the `bvarBoundGo`/`fvarRangeGo` memo), or a probe that is not linear.

**Time below the cliff.** `memoLookup` (`T/Core/MemoList.lean`) is a linked list (the twin's functional `HashMap`
memo for `constsResolveFGo`, `allLevelParamsDefinedGo`, `mentionsAnyGo`, `wscopedBGo`, `leavesSubGo`,
`fvarLeavesGo`, `hasLooseBVarInGo`), so a per-declaration walk of an `n`-node term takes `O(n²)` steps (2·10⁹ at
`telescope` 32000). It allocates linearly; its time is the remaining superlinear term on large single terms.

**Sites converted** (round 1, d371663: getAppSpine, inferSpine(IO), inferLams, inferPis; round 2):
`getAppArgs` (inlined push; it was the whole of `spine`'s heap: 30230 calls, 3.4 GB at 3·10⁴), `openPisRawGo`
(+ `OpenFvars`, `ProjGuardRowsF`), `defeqBinders` (+ `QuickDefEq`), `whnfApp` (+ `whnfCoreStepApp`, `WhnfCoreC`),
`stripLams`/`stripPis`, `prefixVarsGo`, `liftFieldDoms`, `liftIdxArgs`, `targetPiDomsWith`, `classFieldsOf`,
`structProjBodiesGo` (its result; its `vs` accumulator still uses `appendWord`), `appendBlock`. Fixtures identical
to d23, fixture by fixture (d25: 318/329 expected accepts, the 19 explained unexpected accepts).

**Results** (`dbg_checker`, `gen.py SHAPE N`, time / max RSS; d23 → d25):

| shape | d23 | d25 |
|---|---|---|
| spine 10⁴ | 0.47 s / 533 MB | 0.25 s / 142 MB |
| spine 3·10⁴ | 2.9 s / 3.8 GB | 0.9 s / 245 MB |
| spine 10⁵ | 27.6 s / 39.5 GB | 6.8 s / 482 MB |
| spine 10⁶ | — | timeout 900 s at 1.9 GB (time: `memoLookup`) |
| telescope 10⁴ | 0.44 s / 183 MB | 0.43 s / 182 MB |
| telescope 3.2·10⁴ | 2.7 s / 369 MB | 2.7 s / 369 MB |
| telescope 10⁵ | timeout 300 s | timeout 300 s (the cliff above) |
| fanout 32000 | 2.3 s / 680 MB | 2.2 s / 680 MB |
| ctors 1000 | 24.2 s / 13.9 GB | 18.7 s / 2.1 GB |
| ctors 2000 | OOM (89 GB) | 93 s / 4.9 GB |
| fields 4000 / 8000 / 16000 | 1.7 s / 1.9 GB, 5.6 s / 6.8 GB, — | 0.9 s / 0.5 GB, 2.6 s / 1.3 GB, 8.8 s / 3.9 GB |
| Init export | 2:38 / 16.1 GB | 2:31 / 16.0 GB |

**Still superlinear in memory** (fields: 3× per doubling): `nestFieldsF` (two `appendWord` accumulators inside
the `NFGSpec` knot of `T/Ind/NestFramesSpec.lean`), `structProjBodiesGo`'s `vs`, and the other `appendWord`
callers listed in the round-1 note (NestGroup, NestFrames, NestCtors, NestRoot, RFFrame, Crest, ClassRead, SeedsF,
ReduceMember(s), ZpsCollect, SubstPW, RecFire, IotaPins, IotaCerts, EtaProjs, StructEta, RescueAnd/Eta, TypeAt) and
the inline-copy recursions not yet converted (`minorIhs`, `minorsFrom`, `motPosFrom`, `ruleCalls`, `class*Of`,
`classes*`, `prefixSlots`, `slotKeys`, `tcpMap`, `dropMap`, `eraseList`, `iotaBVars`, `lsGoS`, `blockSlice`,
`constNames`, `targetMajorNfs`). Each is one of the two patterns above. They were found with an allocation profile
(per-function call and heap-byte counters, and `appendWord`/`pushCapWord` bytes by caller, instrumented into
`checker.pnk`; the instrumenter is not in the repo).

### Round 3 (2026-12-03): hashed memos, a mixed key for the bvar/fvar memos, cons-list accumulators

**Hashed memos (`T/Core/HMemo.lean`).** The memo-list walks took `O(n²)` steps per large term (`memoLookup`:
2·10⁹ calls at `telescope` 32000, 7·10⁹ at `ctors` 1000). A *hashed memo* is a stack of layers in the value
heap, newest first; a layer at `o` is `[cnt, m, older, b₀ … b_m]`, bucket `i` heading a memo list (`MNodes`) of
the keys whose `hmHash` (multiply/xor-fold of the two key words) masked by `m` is `i`. `hmemoLookup` probes one
bucket per layer, newest first (reusing `memoLookup` on the chain); `hmemoInsert` prepends a node to its bucket
of the newest layer and writes the bucket head and the count in place; at `2(m+1)` keys it pushes a fresh
zeroed layer of `2m+2` buckets (old layers are kept: memory stays linear, `4` words a key plus at most `2` words
of buckets; time `O(log n)` layers per miss). Representation `HM L C H p f` (`f` the lookup function): every
layer at or above `L`, older layers below it, its chains' nodes above its block, so the in-place writes change
no other part of the structure and no cell below `L` (`PostHI`: `|H| ≤ |H'|`, agreement below `L`).
The walks' recursion specs are now relative to their top-level context `C` (`C.H <+: H'`, the self-call by
`specR_callNIA`) instead of the image at each call; the memo footprint lies above `C.H`. Converted:
`constsResolveFGo` + `allLevelParamsDefinedGo` (`CrRep`), `mentionsAnyGo` (`MxRep`, `mx_specH` restates the
old shape at an image `H` for `RuleCheck`, `BlockIsRec`, `HoistMent`), `wscopedBGo` (`WsHRep`, `ws_specH` for
`FabScope`), `hasLooseBVarInGo` (`WsHRep`). Not converted (still memo lists): `leavesSubGo`, `fvarLeavesGo`
(they also thread an accumulator list of nodes allocated during the walk, which would need its own frame facts).

**The `telescope` cliff.** The `EIdx → Nat` memos (`bvarBC`, `fvarBC`; only their memos) now key on
`mixW (idxW h)` (`T/Store.lean`: `encNM`; multiply by an odd constant then fold the high half down, a bijection,
`mixW_inj` in `T/MemoN.lean`); `bvarBoundGo`/`fvarRangeGo` store `mixE (vv pH)` in the key buffer. The generic
`hashW` and every other table are unchanged, so the common tables keep their locality.

**`nestFieldsF`' accumulators (`T/Ex/RevList.lean`).** `ks`, `nds` are cons lists of `[x, next]` nodes
(`ExRL.RL`, newest first; two words a field, no old cell written); at `nF = 0` `revBlk` (count, one exact
allocation, fill from the end; it hangs above `2^58` entries) turns each into the block of its reversal, so
`PostNFG` is unchanged. `NFGSpec` takes the lists (`ks.length ≤ j`); `nestCtorsF` passes `0, 0`.

**Still superlinear in memory:** `structProjBodiesGo`'s `vs` (`appendWord` per field; a capacity push would
write a block owned by a caller while the callee's result block is also owned: two owned objects per level),
and the other input-growing `appendWord` callers / inline-copy recursions listed above.

**Results** (`dbg_checker`, d25 → d26; d25 numbers from the round-2 table, Init measured back to back):

| shape | d25 | d26 |
|---|---|---|
| spine 10⁵ | 6.8 s / 482 MB | 1.1 s / 486 MB |
| spine 10⁶ | timeout 900 s at 1.9 GB | 9.7 s / 2.1 GB |
| telescope 3.2·10⁴ | 2.7 s / 369 MB | 0.52 s / 374 MB |
| telescope 10⁵ | timeout | 1.8 s / 1.2 GB |
| fanout 32000 | 2.2 s / 680 MB | 1.2 s / 688 MB |
| ctors 1000 | 18.7 s / 2.1 GB | 8.8 s / 2.2 GB |
| ctors 2000 | 93 s / 4.9 GB | 38 s / 5.5 GB |
| fields 4000 / 8000 / 16000 | 0.9 s / 0.5 GB, 2.6 s / 1.3 GB, 8.8 s / 3.9 GB | 0.43 s / 0.38 GB, 0.87 s / 0.78 GB, 1.9 s / 1.9 GB |
| Init export | 2:47 / 16.05 GB | 2:42 / 16.22 GB |

Fixtures (d26, `pipe26.sh`): identical to d25 fixture by fixture (318/329 expected accepts, the 19 explained
unexpected accepts); four rejects die at the same `nestCtorsF` site, its die index shifted by the two removed
`alloc1` sites in each inlined `ncgAfter`.

### Round 4 (2026-12-03): `structProjBodiesGo`'s values, `leavesSubGo` on a hashed memo

**`structProjBodiesGo`'s `vs`.** It is read at every level (by `instantiateLiftFast`), so it is not a candidate
for a cons list. But it is dead once the recursive call returns: the caller only prepends to the callee's
result. So the values are now a capacity block (`pushCapWord`, written in place when there is room), and
`spg_specC` uses the tail-worker shape: a boundary image `HL` (`C.H <+: HL <+: H`,
`CapAt H HL.length ov vs cv`), and the post `PostSLC (ctxH C HL)`. The front-capacity result is owned past `HL`
too. Since nothing the caller holds lies between `HL` and the result's spare cells, the "two owned objects per
level" problem goes away: after the call the values block is garbage. `structProjBodies` copies the parameter
spine into a capacity block once (`capCopyWord`). The plain-block corollary `spg_spec` is gone, because its only
caller is `spb_spec`.

**`leavesSubGo`.** Its memo is now a hashed memo (`LbHRep`, keys `(h, 0)`), done the same way as `wscopedBGo`
(post relative to the context `C`, self-call by `specR_callNIA`, `hmemoInsert`/`hmemoLookup`). The base leaf
list `bl` sits below the walk's image (`AccRep C C.H`), so the in-place memo writes, which are all above
`C.H.length`, leave it alone. `FabScope` was adjusted.

**Not done:** `fvarLeavesGo`. Its `acc` nodes are allocated during the walk, above `L`. `PostHI` only promises
agreement below `L`, so this needs a frame fact saying "`hmemoInsert` changes only cells of the newest layer's
block", plus disjointness of the acc nodes from the layers. Also not done: the rest of the round-1 list of
`appendWord` callers and inline-copy recursions. The profile below shows none of them matter on ctors, fields or
Init: in ctors 1000, the inline copies (`prefixSlots`, `minorsFrom`, `classCtorsOf`, …) are about 4 MB each.
They are quadratic in the constructor count, but the ctors input is itself quadratic in that count.

**Profile (allocation counters, `scratchpad/prof2`).** fields 16000 (d26): value heap 1030 MB, of which 977 MB
came from `appendWord` called by `structProjBodiesGo`; that was the whole superlinear term. ctors 1000: heap
755 MB of 2.2 GB RSS (`hmemoInsert` 376 MB, `constsResolveFGo` 107 MB), linear in the input. **Init export**
(d26, 118 s / 16.2 GB RSS): value heap 8.3 GB, nearly all of it per-call temporaries that are never freed:

- `pushCapWord` 2.28 GB, of which `getAppSpine` accounts for 1.90 GB and `inferSpine` for 0.27 GB
- `getAppArgs` 1.73 GB (77 M calls, push inlined)
- `getAppSpine` 1.28 GB itself (48 M calls: a 3-cell result block per level)
- `hmemoInsert` 0.97 GB
- `whnfCoreLoop` 0.78 GB
- `constsResolveFGo` and `allLevelParamsDefinedGo` 0.36 GB each (a 2-cell `[r, memo]` block per call)

The other ~8 GB of RSS is the arena and its tables. This is the gap to con-ron: con-ron's GC keeps only live data,
while here the value heap is append-only, so memory grows with total allocation, i.e. with running time. Two ways
forward:

1. Constant-factor (about 2.5 GB on Init): `getAppSpine`/`getAppArgs` could count the spine first and then
   allocate exactly once. The `[r, memo]` pair returns could pack `r` into bit 0 of the memo pointer.
2. Asymptotic (the one that matters for mathlib): reclaim the value heap per declaration line. `FrontSt` is
   footprint-local: the fixed-capacity tables, the registry and the buffer lie below the frontier `F`, and the
   declaration records (`RecEnc`) lie above `F`. So after a line, the heap top could go back to the mark taken
   once the line's record is stored. This needs (a) `SR`'s `HeapAt` to hold at a prefix of the image, and
   (b) no fact in the `AState` part of `SR` (memos, caches) to refer to value-heap cells above the mark.

**Results** (`dbg_checker`, d26 → d27, run back to back): see the table in the round report.
Fixtures (d27, `pipe27.sh`): identical to d26 fixture by fixture once die numbers are mapped to function names
(`lit/cmpdie.py`): 318/329 expected accepts, the 19 explained unexpected accepts.

## Value heap reclaimed per declaration (round 5, 2026-12-03)

**What lives where.** The program's memory has separate regions, fixed by the layout and kept apart by `CtxOK`
(`heapOut`, `heapMemo`, `heapEnv`, `kbHeap`, `mdescHeap`, …):

- the arena stores (names, levels, level lists, expressions, literals with their limbs and strings): `SRep` at the
  layout `C.L`;
- the memos, the mirrored caches and the mode memos (eager tower), and the environment's two tables `envM`/`tblM`:
  each a `MemoAtG` region at `C.mG r`/`C.mg r`, keyed and valued by handle words (never value-heap addresses);
- the environment heap (`EHeapAt` at `C.EB`): stored constants, rules, projection tables, the pin block;
- the value heap (`HeapAt` at `C.HB`): the frontend's tables, registry, input buffer and declaration records
  (`FrontSt`), the pin sets (`SetsRep`), and every temporary of the checker (spines, argument blocks, hashed-memo
  layers, `[r, memo]` pairs, capacity blocks, …).

`SR C s t` mentions the value heap only through `heap : HeapEx t C.HB C.HN C.H`: "the heap holds *some* extension
of the image `C.H`". No memo, cache or store fact refers to a value-heap cell (hashed memos are per walk; their
layers are temporaries of one call).

**What must survive a declaration.** The fold `checkDeclsGo` (`T/Decl/Fold.lean`) carries across records only `SR`
at the step's new context `ctxNewT C a EH envM tblM H` plus invariants stated at the fold's entry image: the
record block (`BlkAt C.H ob …`), the records (`RecOK C …`), and the pin sets (`SetsRep C.HB C.H wS pins`). All of
these lie in the image the fold started from. `CtxOK` does not mention `H` at all. So the cells a step allocates
are dead once the step returns.

**The invariant that makes truncation sound.** `HeapAt t HB HN H₀` only needs the top to be `HB + 8|H₀|` and the
cells below `|H₀|` to hold `H₀`; every other cell only has to hold *some* word (`HeapAt.words`), which is what lets
a later allocation adopt them. So if `H₀ <+: C.H`, then setting `Ght := HB + 8|H₀|` gives `SR (ctxH C H₀) s t'`
(`specR_resetI`, `T/HeapMark.lean`): the other `SR` fields frame over a change of the one global `gHt`.
`specR_markI` is the matching read: `x := Ght` runs its continuation in the context whose image is the whole
current heap `H₀` (taken from `HeapEx`), with `x = HB + 8|H₀|`.

**Where the reset goes.** In `foldBody`, around the step:

    fo_q := record i;  fo_m := Ght;  fo_r := checkDeclStep(fo_q, fo_s);  Ght := fo_m;  checkDeclsGo(…, i + 1, …)

`fold_spec`'s step case: `specR_markI` gives `H₀` (`C.H <+: H₀`); the step runs at
`C0 = ctxNewT C C.fe C.EH C.envM C.tblM H₀` (every hypothesis moves by `ctxOK_H`, `foldCodes_new`, `recOK_new`,
`setsRep_mono`); its `PostStep` gives `H₀ <+: H1`; `specR_resetI` puts the image back to `H₀`; the recursive call
runs at `ctxNewT C0 a EH envM tblM H₀`. No other lemma changed; `fold_spec`'s statement is unchanged, so neither
`foldCall_spec` nor `main_spec3`/`main_pipeline_prelude` moved.

**Granularity.** One reset per record, so peak value-heap use is (frontend tables + records + pin sets + the
hoist/override passes' allocations) + the largest single record's temporaries. The parse and the passes still
allocate append-only, but in proportion to the input, not to checking time. A record that is itself huge (`ctors`,
`fields`, `spine`) is unchanged: its temporaries are freed only when it ends.

**Not done / possible next steps.** (1) Reset inside a record (e.g. per constructor of an inductive group, or per
top-level `whnf`/`infer` call of the definition check): needs the step's internal contexts to expose a mark the
same way, and no temporary of the outer computation above the mark — harder, since the inductive-group code keeps
blocks across those calls. (2) The hoist pass (`hoistP`) and the override pass allocate per record too; they could
reset the same way if their per-record results are written into the registry slots (they are: `hoistP_spec`
rewrites only the registry and cells above the heap) — but the rewritten records live above the mark, so a reset
there would need them copied below it first, or the reset limited to the walk's memo.

**Results** (`dbg_checker`; d27 = before, d28 = with the reset. The table's d28 column was taken with d27's
`checker.pnk` patched by hand in `checkDeclsGo`; the emitted d28 function is byte-identical to that patch, and the
pipeline's d28 binary gives the same memory: Init 7.79 GB, many 10⁶ 1.11 GB, chain 10⁶ 2.96 GB. Times are noisy:
the machine had a load of about 11 from other jobs, and the d28 binary took 172 s on Init in one run):

| input | d27 | d28 |
|---|---|---|
| Init export | 140.6 s / 16.22 GB | 123.4 s / 7.79 GB |
| many 10⁵ / 10⁶ | 1.97 s / 272 MB, 18.5 s / 1.83 GB | 1.90 s / 202 MB, 18.7 s / 1.11 GB |
| chain 10⁵ / 10⁶ | 3.05 s / 1.07 GB, 23.2 s / 3.20 GB | 3.36 s / 1.05 GB, 23.2 s / 2.96 GB |
| spine 10⁶ | 10.6 s / 2.15 GB | 10.0 s / 1.98 GB |
| fields 32000 | 2.64 s / 1.36 GB | 2.69 s / 1.34 GB |
| ctors 2000 | 44.6 s / 5.47 GB | 53.5 s / 5.47 GB (one record: no change; time noise, a build ran alongside) |

Allocation profile (`prof2`, heap top at exit): Init 8299 MB → **18.8 MB** (total allocation still 8.3 GB, now
reused); chain 10⁶ 404 MB → 167 MB; many 10⁶ 839 MB → 137 MB (what is left is the records, the frontend's
tables and the passes, all proportional to the input).

**What the remaining memory is.** On Init the value heap is now negligible; the other ~7.8 GB of RSS is the arena
stores, the memo/cache regions and the environment heap. On chain 10⁶ the value heap is 167 MB of 2.96 GB: about
2 KB per declaration is persistent outside the value heap (the arena's expressions and names, the environment heap
and its tables, the persistent caches `constTy`/`constVal`/`ruleBody`). Whether that is proportional to the
*input* (as con-ron's environment is) or carries per-declaration scratch that is never released (the arena's
scratch tier, the per-declaration caches) is the next thing to measure for mathlib.

Fixtures (d28, `pipe28.sh`): identical to d27 fixture by fixture (`cmpdie.py d27 d28`: 612 runs, 0 diffs; 318/329
expected accepts, the 19 explained unexpected accepts). No die site moved, because the reset adds no `hang`.

## Where the memory goes, against con-ron (round 6, 2026-12-03)

**The baseline.** con-ron and con-leche, the toolchain binaries (`~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/`,
built 2026-11-16), one worker (`--jobs=1`), on the same inputs as ours (`dbg_checker`, d28). Peak RSS from
`/usr/bin/time`; times are noisy (load ≈ 10 from other users):

| input | con-ron `--verified` | con-ron `--trusted` | con-leche | ours (d28) |
|---|---|---|---|---|
| Init export (348 MB, 57 972 decls) | 94 s / **873 MB** | 83 s / 863 MB | 153 s / 465 MB | 161 s / **7 605 MB** |
| many 10⁵ | 1.1 s / 161 MB | 1.1 s / 162 MB | 0.9 s / 81 MB | 2.0 s / 195 MB |
| many 10⁶ | 11.3 s / 1 205 MB | 11.3 s / 1 204 MB | 9.3 s / 666 MB | 18.6 s / 1 082 MB |
| chain 10⁵ | 1.1 s / 193 MB (†) | 1.2 s / 196 MB (†) | 0.8 s / 100 MB (†) | 2.7 s / 1 020 MB |
| chain 10⁶ | 10.5 s / 1 020 MB (†) | 10.8 s / 1 022 MB (†) | 7.8 s / 623 MB (†) | 21.7 s / 2 891 MB |

(†) con-ron and con-leche give up on chain's last record `top` ("fuel exhausted: defeq loop", an internal
error, not a verdict); we accept it. Their chain numbers are the environment of 10⁵/10⁶ definitions without the
final 10⁶-step unfolding, ours include it. con-ron's DESIGN.md records Mathlib (27 GiB export) at **6.9–7.3 GB**
peak with one worker: that is the concrete target. On many we are already at con-ron's level; on Init we are at
8.7×.

**Measuring per region.** `scratchpad/rss29/ffi_rss.c` is the checker's C side plus a dump at exit: for every
band of the layout (the 38 store tables `(kind, tier)`, the 37 memo regions, the environment heap, the value
heap) the bytes of pages that count towards RSS, split into each table's slot array, rows, derived words and
key heap, with the table's row count. It reads `/proc/self/pagemap` (present *and* exclusively mapped; `mincore`
alone also counts the shared zero page that a read of a never-written page maps, which costs no RSS). It links
against any `dbg.S`, so no Lean build is needed. Init, d28 (MB):

| part | MB | what it is |
|---|---|---|
| store slot arrays | 2 920 | 15 tables; 6 of them (k13 app, k14 lam, k15 forallE, …) saturated at 512 MiB |
| store rows + derived + keys | 1 185 | of which app nodes (k13) 1 026: **22.4 M app rows**, 2/3 of `gCap = 2^25` |
| memos (inst1, instL, lift, abs1, inst1L, instLP) | 1 388 | flushed every record, all empty at exit |
| caches + eager/plain mode memos | 1 195 | flushed every record, all empty at exit |
| value heap (peak) | 898 | input buffer 348 + frontend tables + records + largest record's temporaries |
| environment heap, envM, tblM | 8 | |

chain 10⁶: store slots 872 (k12 const 512 saturated, k1 names 286), store rows 146, caches 1 078 (constTy and
constVal, 512 each, both touched by `top`'s single 10⁶-step unfolding), value heap 689, envM/env heap 99.
many 10⁶: store slots 350 (k1 names 275), store rows 100, value heap 526 (input 160), envM/env heap 99.

**Three causes, in order of size.**

1. *Sparse slot arrays (constant per table, but large).* Every table has `gN = 2^26` slots (512 MiB) and the
   home slot is the key's hash masked to 26 bits, so each new row writes a slot on a fresh page until the array
   is saturated: about 4 KiB of RSS per row up to 131 072 rows, then 512 MiB flat. k1 (names) on many 10⁶ holds
   1 M rows in 275 MB of slots, where a dense array at load ½ would be 16 MB; on Init the 15 store tables' slots
   are 2.9 GB for 25.6 M rows (dense: 410 MB). It is a constant, ≤ 512 MiB × 75 tables in the worst case, but
   on any real input it is several GB. It is persistent data in the sense of (a), only stored wastefully.
2. *Flushed tables keep their pages (per-record scratch, (b)).* The caches and memos are emptied at every record
   (`flushCode`/`clearCode` zero exactly the slots in use), but the zeroed pages stay resident, and the next
   record's entries land on other random pages. So their RSS is the union of all pages ever touched, up to
   512 MiB per region: 2.6 GB on Init, all of it in tables that are empty. con-ron frees these maps per job.
3. *Interned temporaries are persistent ((b), and a capacity limit).* The fold refines con-ron's
   `checkDeclsPureGo`, which keeps the scratch tier OFF ("what the record pushes is persistent"), so every
   expression the checker builds (instantiations, whnf results, fvars) is hash-consed into tier 0 forever. Init's
   input has 5.2 M app nodes, the store ends with 22.4 M; k10 (fvars) has 177 k rows that are all temporaries.
   Beyond memory this is a hard limit: each table holds `gCap = 2^25` rows (a full table hangs: no verdict), and
   Init alone fills 2/3 of the app table. Mathlib's export is ~78× Init's, so the current design cannot finish
   Mathlib at all, whatever the RSS. (con-ron's own handle gives app nodes a 30-bit index and runs the check
   phase with the scratch tier on and `dropScratch` per job, `Arena/OleanJobs.lean`.)

The value heap (the round-5 reset) is now small next to these: input + frontend + records, proportional to the
input as con-ron's parse is.

**What this round changed: give back the zero pages of the flushed tables.** After the heap reset, the fold now
calls `@release(0, 0, 0, 0)` (`T/Decl/Fold.lean`, `fRel`):

    fo_m := Ght;  fo_r := checkDeclStep(fo_q, fo_s);  Ght := fo_m;  @release(0, 0, 0, 0);  checkDeclsGo(…)

In the semantics this call reads and writes no bytes (both lengths are 0): the oracle either ends the run (a
`finalFfi`, a stop) or returns with memory, locals, globals and code unchanged (`callFFI_ret_nil`,
`specR_ffiNopI`, proved in `Fold.lean`; `fold_spec` gains one `refine specR_ffiNopI fRel ?_`, its statement is
unchanged, and `main_pipeline_prelude` is untouched: the read event is still in the trace by
`evaluateHOLFiniteState_ioEvents_mono`). The C side (`pancake/ffi_checker.c`, `ffirelease`) scans the slot
arrays of the 35 memo/cache/mode-memo regions (not envM/tblM), finds the resident pages with `mincore`, checks
each one reads all zero and `madvise(MADV_DONTNEED)`s runs of such pages. A private anonymous page reads zero
after `MADV_DONTNEED`, so a page that reads zero before the call reads the same after it: no value the program
can read changes, whatever the program's state (the C side does not rely on the tables being empty; it checks).
The scan costs time in proportion to those regions' page tables (tens of ms when they are populated), so it runs
only when the time since the previous scan is at least 50× that scan's cost (at most ~2 % of the run); `PNK_RELEASE=0` turns it off. At the fold point the caches are empty (the step's last
flush) and the memos hold only the last record's entries (they are emptied at the next step's start), so almost
every page touched by earlier records is zero.

Measured on Init (RSS sampled every 2 s, the three runs side by side): peak 7.43 GB (release off) → 6.27 GB
(factor 50) → 5.04 GB (factor 5, at about +30 % time). The scale shapes are unchanged: many touches no memo, and
chain's 1 GB of cache pages are `top`'s single record (one record's own peak, which no per-record release can
lower).

**Results** (`dbg_checker`, d28 vs d29 run back to back; d29 = this round, `pipe29.sh`):

| input | d28 | d29 |
|---|---|---|
| Init export | 130.8 s / 7 604 MB | 132.4 s / **6 462 MB** (−15 %) |
| many 10⁵ / 10⁶ | 1.84 s / 196 MB, 17.7 s / 1 083 MB | 1.84 s / 196 MB, 17.7 s / 1 083 MB |
| chain 10⁵ / 10⁶ | 2.52 s / 1 021 MB, 19.9 s / 2 891 MB | 2.62 s / 982 MB, 20.3 s / 2 885 MB |
| spine 10⁶ | 9.2 s / 1 986 MB | 9.5 s / 1 985 MB |
| fields 32000 | 2.43 s / 1 343 MB | 2.53 s / 1 220 MB |
| ctors 2000 | 32.9 s / 5 466 MB | 33.7 s / 5 465 MB (one record) |

So against con-ron: Init 6.46 GB vs 0.87 GB (7.4×), many at parity, chain 2.9× (part of it `top`, which con-ron
does not finish). What remains on Init is causes 1 and 3 (store slots 2.9 GB, app rows 1.0 GB) and the memo
pages of the records inside one scan interval.

Build and fixtures (d29): full build EXIT 0, 0 errors, 0 `sorry`; restore/emit/make/dbg 0; the emitted program
differs from d28 only by `@release(0, 0, 0, 0);` after `v_Ght = v_fo_m;` in `f_checkDeclsGo`;
`cmpdie.py d28 d29`: 612 runs, 0 diffs (318/329 expected accepts, the 19 explained unexpected accepts). The pipeline's
`make`/`dbg` linked a first version of `ffirelease` whose `mincore` length was mis-parenthesised (it scanned 31
pages per region, so released almost nothing; harmless, only less useful); the C file was fixed afterwards, the
binaries relinked from the same `checker.S`/`dbg.S` (no Lean change), the fixtures re-run with the relinked
`dbg_checker` (`lit/d29b`: `cmpdie.py d28 d29b` 612 runs, 0 diffs), and the table above is the fixed binary.

**Next steps (design, not done).**

1. *Growable slot arrays* (cause 1, and most of cause 2). Keep the band and `gN` as the maximum, but make the
   live slot count `n` a runtime value: the descriptor's word 2 already holds the mask `n − 1` and the probe
   (`withGeo`, `probeLoop`) already reads it from memory, so the code side is small. On a miss with
   `rows + 1 ≥ n/2` (and `n < gN`), `grow` sets the mask to `2n − 1`, zeroes slots `[0, n)` (the upper half is
   still zero: slots above the live count are kept zero as an invariant) and re-inserts rows `0 … count − 1`
   (each a probe miss and a slot write; the rows are distinct, so the existing insertion step applies).
   `clearCode` resets the mask to the minimum after zeroing the used slots. Proof side: `DescV`/`Desc` take `n`
   existentially (`n = 2^b`, `b₀ ≤ b ≤ gB`, `rows < n/2`, slots `[n, gN)` zero) instead of from `VGeo`;
   `ConsModel` needs one lemma (inserting distinct rows one by one into empty slots of size `n` gives a table
   whose `probe` answers as the old one); `TierRepV`'s users that mention `g.n` (about 15 files) take `n` from
   the representation. Effect: slots cost ≤ 32 B per row (load ¼…½) instead of 4 KiB per row up to 512 MiB:
   Init's store slots 2.9 GB → ~0.6 GB, the flushed tables only their largest record's use (the release above
   then has nothing left to do and can go).
2. *Scratch tier per record* (cause 3; necessary for Mathlib). Refine a fold that brackets each record with
   `enableScratch … dropScratch`, as con-ron's check phase does (`Arena/OleanJobs.lean`, `AState.worker`):
   what a record interns goes to tier 1 and is dropped (tables cleared in place, as `V/Layout.lean` already
   allows), and only the record's environment additions are copied (re-interned) into tier 0. The twin we refine
   is con-ron's `checkDeclsPureGo` with the scratch tier off, so this needs a twin-level theorem that the
   bracketed fold computes the same verdict (con-ron's `Pooled`/`Justify` development is where such facts live)
   before any Pancake work; `T/ReIntern.lean` already has the re-intern direction. Effect: tier 0 holds only the
   input's terms (Init: 5.2 M app nodes instead of 22.4 M), and the app table's `gCap` stops being a wall.
3. *Capacity for Mathlib.* Even with (2), Mathlib's input alone is ~400 M app nodes (78 × Init's 5.2 M): the app
   table needs `gCap ≥ 2^29` (con-ron's wide handle allows 2^30), i.e. its own band larger than `TW = 4 GiB`, and
   a row cheaper than today's 56 B (16 B row + 16 B derived words + 24 B key copy; con-ron stores an app node in
   8 B). A per-kind geometry (`geo k tier` is already a function of the kind) with the key stored inline in the
   row for fixed-arity nodes would be the shape of that change.

## A scratch tier per value record (round 7, 2026-12-03)

**The problem (round 6, cause 3).** The fold refined con-ron's `checkDeclsPureGo`, which keeps the arena's
scratch tier OFF, so every expression the checker hash-conses while checking a record became permanent: on Init
22.4 M app rows against 5.2 M in the input, 2/3 of the app table's `gCap = 2^25`; Mathlib (~78× Init) cannot
finish.

**What the round does.** The Pancake fold now refines a *bracketed* twin, `checkDeclsBGo` / `checkDeclsPureB`
(`ConPanqueque/Bridge/ScratchFold.lean`):

    checkDeclStepB d := requireOff; (if isValueB d then openScratch); checkDeclStep d; (if isValueB d then dropScratch)

* `requireOff`: the scratch tier must be closed at the record's boundary (an internal error otherwise; every
  bracket closes, so a real run never takes it — in Pancake it is one `hang`, test of the expression store's flag
  word, `scrOnE`);
* `openScratch`: the store's `enableScratch` (memos and caches untouched — the step flushes and empties them
  itself before it reads them);
* `dropScratch`: con-ron's own (`Arena/Core.lean`: `flushCaches`, then the store's `dropScratch`);
* `isValueB`: definitions and theorems. Inductive, quotient, axiom and opaque records run unbracketed, as
  before. Opaques are left out because their compiler-trust gate (`checkReducePin`, `f_reducePinAt`) builds its
  pinned terms with the port's pin walk, which the port only runs with the scratch tier closed
  (`T/Decl/OffCheck.lean`: a set flag word is a stop). A first version bracketed opaques too: every fixture
  still passed, but Init stopped at `Lean.reduceBool`'s record (die in `f_reducePinAt`, the off-check). The
  same off-check guards `checkInductive`, `checkQuot`, `basisPinOk` and `andPinCheck`; the last two run for
  value records only at the reserved basis names and `And`, which are inductive records in a real export.

**The twin-level theorem** (proved, no new axioms): `seq_bridgeB'` — an accepting run of
`checkDeclsPureB .verified` is an accepting run of con-leche's pure fold on the denoted stream, the exact
statement `seq_bridge'` gave for `checkDeclsPure`. It is not a verdict equivalence with the unbracketed twin
(the two states differ handle by handle); it goes through con-ron's denotational bridge the same way
`seq_fold` does, with one new step lemma `step_valueB`:

* *Entry.* After `requireOff` the store is scratch-closed, so every handle that denotes is persistent
  (`Frontend.PersN_of_denote` …), hence `PExt` (con-ron, `Bridge/Pers.lean`) upgrades to the total `Ext`
  (`ext_of_off`), and `SeqOK` moves to the opened state (`seqOK_open`).
* *The step* is `step_value` (unchanged, at the opened state).
* *What crosses the drop.* A value record's step pushes exactly one constant built from the record's own handles
  — `defnInfo cv v hint` or `thmInfo cv` (the shape lemma also covers opaques' `axiomInfo cv`) — on an index whose view is the old one (the pinned
  gates push, read, pop): `checkDeclStep_shape`, proved syntactically (`Returns`, no invariant). The record's
  handles denote at the closed boundary, so they are persistent (`PersDecl_of_denote`); so is every entry of the
  old index (`persFE_of_off`, from `IFEnvOK`); so the new index is persistent (`PersFE`, `persFE_shape`), and
  `IFEnvOK` crosses `dropScratch` (`IFEnvOK.pmonoFE` via `PExt.dropScratch`). `PinsOK` crosses by con-ron's
  `PinsOK.pmono` (the pin table is persistent: `PersPins`).
* Inductive records stay unbracketed, so the new index's generated recursors (scratch-built if bracketed) never
  meet a drop. Bracketing them would need their pushes re-interned persistently after the drop
  (con-ron's index route, `Arena/Install.lean`'s `declConstants`/`declTables`); not done.

**The port** (`ConPanqueque/T/Decl/Scratch.lean`, `T/Decl/Fold.lean`). The store tables are two-tier
already (`internTwo`, the four flag words `FLn/FLl/FLs/FLe`), so only the two ends are new:

* `openK C rest` = `clearAll` (the scratch table of each of the 19 kinds cleared with the memos' `clearCode`:
  used slots zeroed row by row, row count and key-heap top reset) then the four flag words set to 1;
* `closeK C rest` = the cache flush (`flushCode C (flushRegions false)`, the step's own) then the same clears,
  flags set to 0.

`sr_scrSet`: after the clears and stores the memory represents the twin state whose store is
`scrStore st b` (same persistent tier, empty scratch tier, flag `b` in all four stores; `enableScratch` and
`dropScratch` are `scrStore _ true/false` by `rfl`); memos, caches, mode memos, environment and value heap are
framed (apart from the store regions and flag words). The twin facts at the new store: at open, `Ext` (closed
boundary); at close, `EnvDen` by `envDen_pmono` (the index is `PersFE`, handed down from the twin lemma
`persFE_after`), the store floor by `ext_of_off` (the floor `C.St` is the fold's entry store, scratch-closed —
`fold_spec` carries `(StoreWF C.St ∧ C.St.scratchOn = false) ∨ C.St = s.store`), the caches empty.

The layout facts this needs beyond `CtxOK` are `ScrLay C` (every kind's `SepK`, kind 0 included, which no
existing structure had; the flag words apart from the store and memo descriptors). It is a new hypothesis of
`fold_spec` … `foldCall_spec` and their callers (`main_spec`, `front_verdict`, `top_verdict(_table)`,
`rest_verdict`, `main_spec2`, `front_verdict2`, `rest_verdict2`, `main_spec3`, `rest_spec3`), discharged at the
concrete layout by `scrLay_ctxOf` (`Code/Layout.lean`, `lay_tac`) / `scrLay_C1` (`Start/PinCtx.lean`) in
`Start/Main3.lean` and `Start/Main4.lean`. `main_pipeline_prelude`'s statement is unchanged (it mentions only
con-leche's `PureRun`).

The fold body:

    fo_q := record i; fo_m := Ght; fo_t := tag(fo_q); if flag(FLe) ≠ 0 then hang;
    if fo_t - 1 <u 2 then openK (fo_r := step(...); closeK (TAIL)) else (fo_r := step(...); TAIL)
    TAIL = Ght := fo_m; @release(0,0,0,0); fo_r := checkDeclsGo(..., i + 1, ...); return fo_r

`foldBody` now takes the context (the clears' geometry and the flush's regions), like `stepBody`.

**C side.** `ffirelease` (`pancake/ffi_checker.c`, and the copies `cake3/ffi_dbg.c`, `prof2/ffi_prof.c`) also
scans the 19 scratch store tables' slot arrays (`REL_NSCR`): after a drop their used slots read zero, so their
pages go back like the memos'. The scratch tables' row/derived/key pages are not zero (stale rows above the
count) and stay resident: one record's peak, reused by the next.

**Results** (`rss30/` tool = the round-6 per-region dump linked against the current C side, both binaries run
back to back on a loaded machine; d29 = before, d30 = this round; time is noisy, memory is the metric):

| input | d29 | d30 |
|---|---|---|
| Init export | 158.8 s / 6 595 MB | 187.4 s / **6 035 MB** |
| many 10⁶ | 19.9 s / 1 110 MB | 20.1 s / 1 110 MB |
| chain 10⁶ | 22.7 s / 2 480 MB | 24.1 s / 2 937 MB (see below) |
| spine 10⁶ | 10.8 s / 1 987 MB | 11.0 s / 1 985 MB |
| ctors 2000 | 48.3 s / 5 466 MB | 41.1 s / 5 466 MB |
| fields 32000 | 3.6 s / 1 219 MB | **23.1 s** / 1 222 MB (see below) |

Init, per region at exit (MB): persistent store tables 4 105 → 2 496, scratch store tables 0 → 640 (the app
table's slot array 500 of it: one large record's pages, released only at a throttled scan), memos/caches 1 391 →
372, value heap 898 unchanged. **Persistent app rows 22 404 429 → 5 316 724** (the input has 5.2 M app nodes):
the app table's `gCap` is no longer approached by the checker's temporaries; fvar rows 177 071 → 7 923
(what is left comes from inductive records, which stay unbracketed). Lambda and forall rows fall 1.49 M →
0.54 M and 1.00 M → 0.35 M.

* chain 10⁶: identical store tables (its records are tiny); the difference is the memo/cache pages of `top`
  resident at exit (653 vs 1 099 MB), i.e. whether a throttled release scan happened after the last record. The
  d29 figure in round 6 was 2 885 MB; this is release timing, not the bracket.
* **fields 32000 is 8× slower**, a real regression. Diagnosis (gdb samples, all in `internLImax`; call counts
  unchanged): with the scratch tier open, every intern first probes the *persistent* table. A store table's home
  slot is `(w₁·K + w₂) mod 2²⁶` over the key's handle words, so it ignores the tier bit (bit 31) of the child
  handles: scratch indices restart at 0 and collide with the low persistent indices. The inductive record leaves a
  contiguous run of ~64 000 occupied slots in the persistent `imax` table (sequential keys), and each of the
  definition's 80 000 imax interns, whose homes fall inside that run, walks to its end on the persistent miss.
  Before this round those keys had indices above the run. Fix (not done): mix the high bits into the home slot
  (e.g. a final xor-shift), i.e. change `homeV`/`hashLoop` for the store tables (V/Probe and its users).
  Init is 18 % slower, plausibly the same cause.

Build and fixtures (d30, `pipe30.sh`, the final run started after the last Lean edit): full build EXIT 0,
0 errors, 0 `sorry`; restore/emit/make/dbg 0; `cmpdie.py d29b d30`: 612 runs, 0 diffs (318/329 expected accepts, the 19 explained unexpected accepts); `#print axioms
main_pipeline_prelude`: `propext, Classical.choice, Quot.sound`.

**Not done / next steps.** (1) The home-slot mixing above (necessary before this is a speed-up rather than a
slow-down on adversarial shapes). (2) Inductive records in the bracket: their generated recursors would need
re-interning after the drop (con-ron's `declConstants`/`declTables` route) — a value of Init's remaining
lambda/forall/fvar rows. (3) Opaques: the pin walk's off-check (`OffCheck`) would have to be lifted (the twin
interns pins in whatever tier is open, and con-ron's `internAllPins` makes those persistent). (4) The growable
slot arrays of round 6's step 1 (the scratch app table alone costs 500 MB of slots after one big record).

## The home slot sees the tier and the tag; the env undo probes (round 8, 2026-12-03)

**The collision (round 7).** Every store table, memo and cache masks its key's hash to the low `gB = 26` bits,
and the hash was `hashW ws = fold (h ↦ h·M + w) 0 ws` (`M` the golden-ratio constant). A handle word keeps its
tier (bit 31), its shape (bit 30) and its constructor tag (bits 29…26) *above* bit 26, so none of them reached
the slot: for a one-word key the slot was the handle's index, for a two-word key `[u, v]` the slot was
`u·M + v mod 2²⁶`, where a tier bit contributes `2³¹·(M + 1)`, a multiple of `2²⁶`. So a scratch handle and the
persistent handle with the same index had the same home (and so did two handles of different tags), and with
the scratch tier open each intern, which probes the persistent table first, walked whatever persistent run
sat at its index. On `fields 32000` the inductive record leaves ~64 000 consecutive persistent `imax` rows and
the definition's 80 000 scratch `imax` interns walked to the end of that run: 512 M probe steps in that one
table (counted, see below), 21.8 s against 3.6 s before the scratch tier.

**The finish (`V/Key.lean`).** `hashW = finW ∘ hashF`, `hashF` the old fold and

    finW h = h + M · (h >>> 26)

computed once after the loop (`hashBody`'s `wn = 0` branch now assigns `wh := finE wh` before `wg := 0`; one
more statement per hash site). The bits above the slot width are added back in, multiplied by an odd
constant, so each (tier, shape, tag) class of one-word keys gets its own offset while consecutive handles of
one class stay consecutive (page locality as before); a key whose bits above 26 are zero is unchanged. This
is deliberately *not* a full per-word mix, which round 3 measured as a large Init regression.

Proof side: `HI` (the loop invariant) states `hashF (xs.take k)` while running and `hashW xs` once done;
`hash_step` gains the extra assignment (`eval_fin`); `hashLoop_spec`'s statement is unchanged, so every
user (`internV`, `probeOnly`, the row clear and row undo, the memos) is untouched. The one wrinkle: with
`finW h = h + (h >>> 26)·M` the kernel's `Nat.mul` unfolding on the literal second argument hit "deep
recursion" in `internV_spec` (a defeq check that unfolds `homeV`); writing the product as `M · (h >>> 26)`
(literal first) keeps it stuck. `Start/Empty.lean` uses `hashW_nil` (`finW 0 = 0`). The hash function is
only a performance parameter: it occurs in `homeV`, i.e. in `ConsModel.Inv`'s home function, which every
lemma takes as an argument; no twin-level statement mentions it.

**What the finish exposed: the env table's undo swept from slot 0.** Measured with only the finish (cake on a
hand-patched `checker.pnk`), fields 32000 went 21.8 → 3.9 s, but *every* run got ~1.2 s slower (an empty
input 0.11 → 1.32 s) and Init 141 → 273 s. Probe and row-clear step counts (an FFI counter in the probe and
clear loops, `scratchpad/h8/ffi_cc.c`) fell everywhere (Init: 195 M probe steps → 5 M), so the time was
elsewhere; a SIGPROF self-profiler linked into the C side (`scratchpad/h8/ffi_prof.c`, cake keeps a symbol
per Pancake function) put it in `genRulesPush` and `streamRecsPushed`, in a loop `j < 2²⁶` over a slot
array: `undoCode` (`T/MemoUndo.lean`), which undoes the temporary pushes of an inductive block's recursors
on the constant table, found the newest row's slot by **sweeping the slot array from slot 0**. Its cost is
the slot's position: before, the key's name index (already `O(#names)` per undo); after the finish, the name
tag's class offset, up to `2²⁶` (a 512 MiB read per undo, most of it of never-touched zero pages).

`undoCode` now runs the row clear from the newest row on (`rowUndo g`: `cj0 := count − 1`, then `rowLoop`,
inside the same six scratch `dec`s as `rowClear`): hash the row's key, walk from its home to the slot naming
it (`findSlot`), zero it. The proved pieces existed already (`T/RowUndo.lean`'s `rowLoop_specL`, written for
`blockReadsAt` and so far unused); new are `UPost`/`upost_dec`/`rowUndo_spec` (the row-clear-from-`lo`
analogue of `rowClear_spec`) and the middle of `undoCode_core`, which derives the old sweep's facts (the slot
`jf` naming the newest row, from `Inv.reach`; memory = the old one with that slot zeroed, from
`Inv.uniq`/`Inv.named`) and keeps the rest of the proof. `undoCode_core`'s statement is unchanged, so its
four users (`EnvUndo`, `RecPush`, `FeR`, `StreamPush`) are untouched. The hang after the walk is kept (now
`cj0 ≠ count`, never taken), so the die sites per function are as before.

**Results** (`dbg_checker`-equivalent binaries with the `rss30/` per-region dump linked in; d30 = round 7's
final binary `rss30f_checker`, d31 = this round, `pipe31.sh`). The machine was heavily shared during the
measurements (load average 12 … 60 on 32 cores), so wall times swing by ±30 % between passes; the first
table is d30 and d31 back to back, the second runs them *simultaneously* (same load) and reports user time.

| input (back to back) | d30 | d31 |
|---|---|---|
| fields 32000 | 39.7 s / 1 222 MB (21.8 s at lower load) | **3.8 s** / 1 095 MB |
| ctors 2000 | 56.2 s / 5 468 MB | 54.6 s / 5 477 MB |
| many 10⁶ | 27.9 s / 1 112 MB | 28.7 s / 1 144 MB |
| chain 10⁶ | 32.2 s / 2 963 MB | 32.7 s / 2 491 MB |
| spine 10⁶ | 14.9 s / 1 986 MB | 16.4 s / 1 908 MB |
| telescope 10⁵ | 3.0 s / 1 195 MB | 2.7 s / 987 MB |
| Init export | 223.9 s / 5 926 MB | 218.4 s / 5 938 MB |

| input (simultaneous, user s) | d30 | d31 | s2 (see below) |
|---|---|---|---|
| Init, load ≈ 12 | 115.6 (wall 126.7) | **107.3** (wall 117.5) | — |
| Init, load ≈ 55 | 173.7 | 173.1 | 182.8 |
| spine 10⁶, load ≈ 12 / 55 | 9.3 / 13.3 | 10.1 / 16.4 | — / 13.1 |
| many 10⁶ | 18.9 | 18.2 | — |
| chain 10⁶ | 31.8 | 28.9 | 30.8 |
| ctors 2000 | 35.3 | 35.6 | 33.4 |
| telescope 10⁵ | 1.07 | 1.10 | 1.08 |

Peak RSS is unchanged within noise (Init 5.93–6.00 GB for both); persistent app rows 5 316 724 in both.
Probe steps on Init (counter binaries, finish only): 195 M → 5 M; the empty input is back at 0.11 s.

**Spine, and a measured option not taken (stride 2).** spine 10⁶ is 8–20 % slower in d31. Not a hash defect
in the usual sense: its lambda and forall tables hold one contiguous run of 10⁶ rows each (sequential bodies,
`encBind = [ty, body]`, so consecutive homes; a run-length dump of the slot arrays, `scratchpad/h8/ffi_runs2.c`,
shows `max 1000055` in both d30 and d31), and every *miss* whose home falls inside such a run walks ~500 000
slots. Which misses land there is a lottery decided by the offsets: d30 26.8 M steps in the lambda table, d31
54.5 M. (fields 32000 has a 160 000-row forall run as well; Init's longest run is 142.) A finish that also
doubles the home (`finW h = (h + M·(h >>> 26)) <<< 1`: homes only on even slots, so consecutive keys leave
odd gaps and a miss stops after ≤ 2 steps) removes the lottery: hand-patched and measured as `s2` above, spine
13.1 s (d30 13.3, d31 16.4), fields 3.6 s, but slot pages of contiguous classes double (fields 1 303 MB vs
1 095 MB) and Init was +5 % in the one loaded comparison. Not adopted this round (it would need another full
pipeline for an unclear Init trade); it is a one-line change of `finW`/`finE` (`V/Key.lean`, the `eval_fin`
simp set covers `lsl`) if the synthetic shapes matter more.

Build and fixtures (d31, `pipe31.sh`, run after the last Lean edit): full build EXIT 0, 0 errors, 0 `sorry`;
CodeScan 846 required functions, 6 problems (as always); restore/emit/make/dbg 0; 8577 die sites;
`cmpdie.py d30 d31`: 612 runs, 0 diffs (318/329 expected accepts, the 19 explained unexpected accepts);
`#print axioms main_pipeline_prelude`: `propext, Classical.choice, Quot.sound`. The emitted program differs
from d30 by the finish in each of the 636 hash sites (634 before, plus the two inlined `rowUndo`s) and by the
two undo sweeps (`while (v_cj0 <+ 67108864)`) replaced with the row clear from the newest row.

**Growable slot arrays: not done; the concrete shape.** Round 6's step 1 is still the largest memory item
(Init: persistent slot arrays 2.4 GB, scratch and memo slot arrays a record's peak each). What the code and
proofs look like now:

* *Where `n` lives.* `VGeo` carries `n`, `b`; `VT` uses `g.n` in `slot` (`∀ j < g.n`) and `layS`; `Inv` is
  `ConsModel.Inv (homeV enc g.b) rows slots g.n`; the descriptor word 2 (`descV`) holds `g.n − 1`. The intern
  and memo probe (`withGeoV`, `probeLoop`) already read the mask from the descriptor, but the *row clear*,
  the row undo (now also `undoCode`) and the scratch clears (`openK`/`closeK`) use the static geometry
  (`maskE g = const (g.n − 1)`, literal `67108863` in the program).
* *The representation.* Everything goes through `MemoAtG` (13 files, 41 uses, `T/MemoRep.lean`: `DescV t G g 1 ∧
  g.n = 2^g.b ∧ … ∧ VT … g … ∧ Inv … g.n …`), `TierRepV` (4 files), `CacheAt` (7 files) and `DescV` (9 files).
  The change is to quantify the live size there: `∃ b', b₀ ≤ b' ≤ gB ∧ DescV t G (g.live b') 1 ∧ VT … (g.live b')
  … ∧ Inv … (2^b') ∧ (∀ j, 2^b' ≤ j < gN → slot j = 0)`, with `g.live b' = {g with n := 2^b', b := b'}`. Every
  lemma about a table (`internV_spec`, `probeOnly`, `rowClear_spec`, `rowUndo_spec`, `undoCode_core`,
  `memoAtG_pop`, the frames) is already generic in `g` and is applied at `g.live b'` unchanged; `inR g` (the
  region `[C, KH + 8·kcap)`) does not depend on `n`, so the frame facts are unchanged. The users destructure
  `MemoAtG`/`TierRepV` and re-pack them; they gain one `obtain ⟨b', …⟩` / one witness each.
* *New code with proofs.* (1) `grow` on the insert path of `internV` and `memoIns` when `rows + 1 > 2^b'/2`
  and `b' < gB`: zero slots `[0, 2^b')` (the `clearLoop` sweep exists, proved), store mask `2^(b'+1) − 1` in
  word 2, re-insert rows `0 … count − 1` (hash, probe to the first empty slot, store `i + 1` — `insBody`'s
  slot write). ConsModel needs one lemma, `rebuild_inv`: inserting `rows` in order into all-zero slots of size
  `n'` with `insert_inv` gives `Inv home' rows slots' n'` (`rows_nodup` supplies the `∉`). (2) The row clear,
  the row undo and the scratch clears read the mask from word 2 (`maskE g` becomes a load), and `clearCode`
  writes the minimal mask back after zeroing (the zero-above invariant then holds trivially). (3) The initial
  memory (`Code/Layout.lean`, `Start/InitMem`, `Start/Empty.lean`'s empty tables) starts at `b₀`.
* *Effect.* Slots ≤ 32 B per row at load ¼…½ instead of up to 4 KiB per row: Init's persistent slot arrays
  2.4 GB → ~0.4 GB, the scratch/memo tables one record's live rows; the round-6 `@release` scan of slot pages
  becomes almost moot. Dense slot arrays also make the stride-2 option above cheap in memory.
* *Why not this round.* It touches the representation used by every table consumer plus three new proved
  loops and the initial-memory proofs; each full build is ~2 h here (CheckBlockK alone ~70 min), so it could
  not be brought to a consistent, fully building tree in the time left. The order to do it in: `rebuild_inv`
  (pure ConsModel) → `grow` + its spec against `MemoAtG`'s new shape → dynamic mask in `rowBody`/`findSlot` →
  repack users → initial memory.

**Remaining items.** (1) Growable slot arrays (above). (2) The stride-2 option (above), ideally together with
(1). (3) Inductive records and opaques in the scratch bracket (round 7's items 2 and 3). (4) App-table capacity
and row size for Mathlib (round 6, step 3).

## Growable store slot arrays (round 9, 2026-12-04)

**What changed.** Every *persistent* store table (tier 0, the 19 kinds) now starts with a live slot range of
`2^gB0 = 1024` slots inside its band of `gN = 2^26` and doubles it when it is at least half full, so its slot
array costs ~16–32 B per row instead of a 4 KiB page per row (up to 512 MiB). The scratch tier and the memos
are unchanged (live size = band, `b0 = b`); that is the next step (below).

* *Geometry* (`V/Ins.lean`, `Code/Layout.lean`): `VGeo` gains `b0`, the smallest live size; `geoAt o b0` puts
  the slots at `C + 24` (the band header is count, key-heap top and the **live mask** at `C + 16`);
  `layout.geo k tier := geoAt … (bOf tier)` with `bOf 0 = gB0 = 10`, `bOf _ = gB`. `VGeo.live g b'` (`V/Grow.lean`)
  is `g` with `n := 2^b'`, `b := b'`; every existing table lemma (`internV_spec`, `probeV_spec`, row clear, …) is
  generic in the geometry and is applied at `g.live b'` unchanged.
* *Representation* (`V/Two.lean`): `TierRepV` (signature unchanged, so `TabAt` and its ~34 user files are
  untouched) is now `live : ∃ b', LiveT …` (`b0 ≤ b' ≤ b`, `VT`/`Inv` at `g.live b'`, the mask word
  `2^b' − 1` at `C + 16`), `geo : GeoOK g` (`n = 2^b`, `b ≤ 56`, `2·cap ≤ n`, `C + 24 ≤ S`, `S + 8n ≤ R`),
  `sroom` (the whole band's slot addresses), `rel`, `der`. The mask lives in the table's own region, so the
  existing frames (`tierRepV_frame`: memory in `inR g`) carry it; `TierRepV.le`/`TierRepV.vtL` replace the old
  `.vt` projections (`RowRead`, `DerRead`, `NodeCount`, `T/Intern`).
* *Code*: stores load their geometry with `withGeoS` (as `withGeoV`, but `cm := load(C + 16)`), and intern with
  `internVG = growChk; internV`. `growChk`: if `count < cap` and `cm < 2·count + 1` (at least half full) run
  `growV`: `cm := 2cm + 1`, store it at `C + 16`, zero slots `[0, 2^(b'+1))`, then re-insert rows
  `0 … count − 1` (hash the row's key with `hashLoop`, walk from the home to the first zero slot, store
  `i + 1`). `2·cap ≤ n` makes the doubled size fit the band. Memos keep `withGeoV`/`internV` (descriptor
  word 2, static).
* *Proofs* (`V/Grow.lean`, all proved): `walkLoop_spec` (the walk ends at `firstEmpty`, via `d' % n`),
  `zeroLoop_spec`, `reinsBody_spec`/`reinsLoop_spec` (invariant `GI`: the first `i` rows re-inserted satisfy
  `ConsModel.Inv` at the new home function; each step is `insert_inv` with `firstEmpty_of` and
  `not_mem_take`), `vt_relive` (a table read at another live size), `growV_spec`, `growChk_spec`,
  `internVG_spec` (result `VResG`: `internV`'s result at some live size). `VRes`/`IP` gained one conjunct
  (`C + 24 ≤ S → memory (C + 16)` unchanged) so the mask survives `internV`; memo users ignore it.
* *Scratch tier* (`T/Decl/Scratch.lean`): `ScrLay` gains `full` (`(geo k 1).b0 = (geo k 1).b`, `rfl` at the
  concrete layout), `EmptyVT`/`ClearIn` carry `MaskFull` (the full mask at `C + 16`), so the per-record clears
  still use the static mask.
* *Initial memory* (`Start/Image`, `InitMem`, `Empty`, `InitSR`): the image writes each store table's mask
  (`maskOf i = 2^bOf(i % 2) − 1`); `EmptyMem.congr`/`OneMem.congr` move the empty/one-row facts to the live
  geometry; `tabAt_empty`/`tabAt_one` build the new `TierRepV` (`geoOK_layout`, `bOf_le`, `mask_store`).
* *The hash finish* (`V/Key.lean`): with dense tables the round-8 finish (`h + M·(h >>> 26)`, consecutive
  keys of a class on consecutive homes) made every table one long run: measured on the first d32 build
  (`rss32/pre.*`), fields 32000 2.5 → 103 s, ctors 2000 35 → 253 s, spine 10⁶ 16 → 70 s. A full multiplicative
  mix fixed the time but scattered the (still sparse, `2^26`-slot) memos over a page per entry (envM on
  many 10⁶: 8 → 512 MB; Init 7.7 GB). Adopted, measured by hand-patched binaries first (`scratchpad/h9`):
  `finW h = ((h & 255) << 1) ^ (mix(h >>> 8) << 9)`, `mix m = M·m ^ (M·m >>> 32)` — 256 consecutive keys share
  one 512-slot block (a page) on every other slot, blocks placed by a mix of all higher bits (tier, tag
  included). `eval_fin` is the only proof that changed.
* *C side*: `ffirelease` scans slot arrays from offset 24 (comment and constant; functionally the same pages),
  in `pancake/ffi_checker.c`, `cake3/ffi_dbg.c`, `prof2/ffi_prof.c`. `rss32/ffi_rss.c` = the checker's C side
  plus the per-region dump at the new offsets, printing each table's live size.

**Build and fixtures** (d32, `pipe32.sh`, run after the last Lean edit): full build EXIT 0, 0 errors,
0 `sorry`; CodeScan 846 required functions, 6 problems (as always); restore/emit/make/dbg 0; 8577 die sites;
`#print axioms main_pipeline_prelude`: `propext, Classical.choice, Quot.sound` (statement unchanged).
`cmpdie.py d31 d32`: 612 runs, **3 diffs, all expected-accept fixtures that timed out (60 s) before and now
accept**: `eager_open_nat_control` 10.7 s, `natmul_deep_major` 14.5 s, `strict_succ_counter` 7.6 s (d31: >200 s
each) — 321/329 expected accepts (318 before), the 19 explained unexpected accepts unchanged, no other change.
The first d32 build (before the hash change, `lit/d32pre`) had 0 diffs.

**Results** (`rss32/pair.sh`: d31 = `rss31_checker`, d32 = `rss32_checker`, back to back, load ≈ 15 on 32
cores, so times are ±20 %; memory is the metric):

| input | d31 | d32 |
|---|---|---|
| empty | 0.21 s / 94 MB | 0.15 s / **17 MB** |
| fields 32000 | 2.5 s / 1 093 MB | 4.0 s / **664 MB** |
| ctors 2000 | 37.4 s / 5 474 MB | 68.5 s / **4 456 MB** |
| many 10⁶ | 18.4 s / 1 142 MB | 20.7 s / **792 MB** |
| chain 10⁶ | 25.9 s / 2 428 MB | 27.6 s / **1 684 MB** |
| spine 10⁶ | 13.4 s / 1 906 MB | 21.9 s / **1 528 MB** |
| telescope 10⁵ | 2.7 s / 987 MB | 2.9 s / **649 MB** |
| Init export | 223 s / 6 090 MB | 244 s / **4 084 MB** |

con-ron for reference (round 6): Init 94 s / 873 MB, many 10⁶ 11.3 s / 1 205 MB, chain 10⁶ 10.5 s / 1 020 MB.
Per region at exit (MB, Init d31 → d32): persistent store slots **2 102 → 160**, persistent rows/derived/keys
312 → 312, scratch store slots 1 087 → 919, memos/caches 1 085 → 941, value heap 898. many 10⁶: persistent
slots 382 → 17; chain 10⁶: 795 → 33; spine 10⁶: 462 → 48.

**Not done / next steps.**
1. *Growable memos and scratch tables* (Init: ~1.9 GB of slot pages left, a record's peak each). Same
   representation for `MemoAtG` (13 files) and the scratch tier (`ScrLay.full` dropped); the memo insert path
   switches to `withGeoS`/`internVG`; the row clear (`rowBody`/`findSlot`), the row undo (`rowUndo`,
   `undoCode`) and `clearCode` read the mask from `C + 16` (`maskE g := load (C + 16)`; `rowClear g` then
   equals `rowClear (g.live b')` by `rfl`, so `rowClear_spec` applies at the live geometry). Optionally
   `clearCode` stores the minimal mask back. Once memos are dense the block/stride finish can become a plain
   mix (better for the store tables' time). The initial image writes the memo masks too.
2. *Time*: d32 is 1.1–1.8× slower than d31 on the synthetic shapes (fields, ctors, spine) and ~9 % on Init.
   Candidates: the in-block run structure of the finish on dense tables (a plain mix after (1)), the re-insert
   cost (2× rows hashed; negligible in the counts so far but not profiled), memo probes with the new finish.
   Not profiled this round.
3. Round 7/8 items: inductives/opaques in the scratch bracket; app-table capacity and row size for Mathlib.
4. `V/Key.lean`'s module comment above `hM` still describes the round-8 finish (the `finW` docstring is
   current). (Done in round 10.)

## Growable memos and scratch tables; a plain mix hash (round 10, 2026-12-04)

**What changed.** Every table of the layout is now growable (round 9 did the 19 persistent store tables):
the 19 scratch store tables and all 37 memo regions (per-record memos, caches, mode memos, and the persistent
constant table `envM` and projection-table map `tblM`) start with a live slot range of `2^gB1 = 64` slots
(`Code/Layout.lean`: `gB1`, `bOf 1 = gB1`, `mbOf _ = gB1`, `ctxOf.mg r = geoAt … (mbOf …)`), keep the live mask
at `C + 16`, and double when half full. A per-record table goes back to 64 slots at every clear, so its cost is
what the record (or the call) put in it, not a 4 KiB page per entry up to 512 MiB. With every table dense, the
hash finish is a plain multiplicative mix.

* *Clearing a growable table* (`T/MemoClear.lean`, used by the memo clears, the cache flush and the scratch
  tier's open/drop): `clearCode g rest = zeroIf g; C := 0; C + 8 := KH; C + 16 := 2^b0 − 1; rest`, with
  `zeroIf` = if the count is nonzero, zero slots `[0, mask + 1)` (the mask loaded from `C + 16`, round 9's
  `zeroLoop`). An empty table's slots are zero already (`Inv.named`), so the skip is sound. The cost is the live
  size, ≤ 4·rows + 64 stores; it replaces round 6's row clear (hash and probe per row), whose proofs are gone
  (`T/RowClear.lean` keeps only the pieces the undo uses). Proved: `zeroLive_spec`, `zeroIf_spec`,
  `clearCode_gen` (generic: any table at any live size → an empty table at `2^b0`, `EmptyVT`), `clearCode_core`
  (statement unchanged, so `Flush`, the fast-path memo clears and `specR_memoClear*I` are untouched).
  `T/Decl/Scratch.lean` uses the same clear (`ScrLay.full` is gone; its anonymous constructors in `Fold`,
  `Rest3`, `FoldCall`, `Front/Main`, `Front/Top`, `Start/Main2/3/4`, `Start/Rest/Rest2` lost one field;
  `main_pipeline_prelude` is untouched).
* *Memo representation* (`T/MemoRep.lean`): `MemoAtG` = descriptor, `n = 2^b`, `b ≤ 56`, `cap < 2^30`, and
  `∃ tb rows ders slots hu b', LiveT … b' ∧ GeoOK g ∧ (slot band addressable) ∧ TblRel ∧ ders ∧ MemoRel` —
  the same shape as round 9's `TierRepV`. Only the memo core files destructure it; `liveT_frame` gives the
  frame lemma.
* *Memo code* (`T/Memo.lean`): `memoProbe` loads its geometry with `withGeoS` (mask from `C + 16`), `memoIns`
  interns with `internVG` (grow check, then `internV`); `memoProbe_spec`/`memoIns_spec` are stated at a live
  size, `memoGet_spec`/`memoSet_spec` keep their statements.
* *The undo* (`T/RowClear.lean`, `T/RowUndo.lean`, `T/MemoUndo.lean`, `T/MemoPop.lean`): the row walk's mask is
  `maskE g = load (C + 16)`; `findSlot_specL`/`rowBody_specL`/`rowLoop_specL`/`rowUndo_spec` take the mask word's
  value (`hM`) and `C + 24 ≤ S`; `undoCode_core` (statement unchanged) runs the code as the code of
  `g.live b'` (`undoCode g = undoCode (g.live b')` by `rfl`: the program does not mention `n`), and
  `memoAtG_pop` takes the live size `bl` and the mask word (it recovers `b' = bl` from the word).
* *Initial memory* (`Start/Image`, `InitMem`, `InitCtx`, `Empty`): the image writes each memo region's mask
  (`memoMaskOf i = 2^mbOf i − 1`); `mask_memo`, `geoOK_memo`, `mbOf_le`, `memoAtG_empty` (now at the live size).
* *The hash finish* (`V/Key.lean`): `finW h = M·h ^ (M·h >>> 32)`. Round 9's block/stride finish
  (256 consecutive keys on every other slot of a 512-slot block) was a compromise for the then sparse memos;
  on a dense table, two or three blocks landing together form runs that misses walk to the end. Profiled on
  the d32 binary (`scratchpad/r10/prof32`, SIGPROF on the cake code, symbols via `nm`): ctors 2000 spends 38 %
  in `internFVar` (sequential fvar ids), spine 10⁶ 29 % in `internForallE` and 25 % in `internLam` (sequential
  bodies), fields 32000 20 % + 20 % in `internForallE`/`internFVar`; Init 33 % in `internApp`, 13 % in
  `memoProbe`, 11 % in `checkDeclsGo` (the fold body, i.e. the per-record clears). A simulation of growable
  linear probing (`scratchpad/r10/sim.py`, 3·10⁵ inserts, doubling at half load) gives 55 probe steps per insert
  for consecutive keys with round 9's finish against 1.2 with the plain mix (random keys: 1.0 vs 0.8).
  `eval_fin` is the only proof that changed; the stale module comment above `hM` is rewritten.
* *C side*: unchanged (`ffirelease` scans the same slot bands; growing and clearing write only the live range,
  whose zero pages it gives back as before).

**Build and fixtures** (d33, `pipe33.sh`, re-run after the last Lean edit, a proof-only fix in
`Start/InitCtx.lean`'s `memoR`; the emitted program is byte-identical to the first run's): full build EXIT 0,
0 errors, 0 `sorry`; `#print axioms main_pipeline_prelude`: `propext, Classical.choice, Quot.sound`; CodeScan 846
required functions, 6 problems (as always); restore/emit/make/dbg 0; 8577 die sites;
`cmpdie.py d32 d33`: 612 runs, **0 diffs** (321/329 expected accepts, the 19 explained unexpected accepts).
`main_pipeline_prelude`'s statement is unchanged.

**Results** (`scratchpad/rss33/pair.sh`: d32 = `rss32_checker`, d33 = `rss33_checker` = the d33 program with
the per-region dump, back to back, load ≈ 15–19 on 32 cores; wall s / peak RSS):

| input | d32 | d33 |
|---|---|---|
| empty | 0.16 s / 16 MB | 0.14 s / 16 MB |
| fields 32000 | 4.2 s / 664 MB | **1.9 s / 232 MB** |
| ctors 2000 | 69.6 s / 4 456 MB | **42.9 s** / 4 425 MB |
| many 10⁶ | 19.3 s / 790 MB | 21.0 s / 776 MB |
| chain 10⁶ | 22.1 s / 1 844 MB | 22.3 s / **1 069 MB** |
| spine 10⁶ | 19.6 s / 1 526 MB | **11.5 s** / 1 499 MB |
| telescope 10⁵ | 1.6 s / 649 MB | 1.2 s / **178 MB** |
| Init export | 165 s / 4 080 MB | **143 s / 1 458 MB** |

con-ron for reference (round 6): Init 94 s / 873 MB, many 10⁶ 11.3 s / 1 205 MB, chain 10⁶ 10.5 s / 1 020 MB.
Per region at exit, Init (MB, d32 → d33): persistent store slots 160 → 160, persistent rows/derived/keys
311 → 311, scratch store slots 833 → 0, memo/cache slots 787 → 0, envM/tblM 7 → 3, value heap 898 → 898
(the round-6 release scan gives back the zero pages of the reset tables; the peak is now one record's live
tables). chain 10⁶: memo/cache slots 759 → 0 (`top`'s caches). ctors 2000 is one inductive record whose
value heap is 3.8 GB (its temporaries): no table is large there, the time gain is the hash.

**Not done / next steps.**
1. *Value heap within a record* (ctors 2000: 3.8 GB in one record; Init's 898 MB is the 348 MB input plus the
   front end's tables): the round-5 reset is per record; con-ron frees temporaries by GC. A mark/reset around
   the large inner loops (or region-scoped temporaries) would be the next memory item for single huge records.
2. *Init vs con-ron*: 1.46 GB vs 0.87 GB; what remains is the value heap (898) and the persistent store rows
   (311, 56 B per app row against con-ron's 8 B, round 6 step 3).
3. *Time*: many 10⁶ is ~9 % slower than d32 (the mix costs a second multiply per hash, and its scattered homes
   lose the sequential-key locality the block finish had on this shape); Init, spine, ctors and fields are faster.
   Profile with `scratchpad/r10/prof32`'s recipe (`cc -O2 -no-pie … ffi_prof.c`, `PROF_OUT=…`, `sym.py`).
4. Round 7/8 items: inductives/opaques in the scratch bracket; app-table capacity and row size for Mathlib.

## Growth of one huge record; the id tables' pages; walks that give their heap back (round 11, 2026-12-04)

**Question (a): is `ctors` super-linear?** `ctors n` is one inductive with `n` constructors; its export is
quadratic in `n` (the recursor carries `n` rules of `n` λs each: 4.0 M λ and 4.0 M ∀ nodes at `n = 2000`), so
the right yardstick is the input size. Measured back to back (`scratchpad/r11/sweep.sh`, `gen.py ctors n`; con-ron
= the toolchain binary, `--jobs=1`, `--verified`; d33 = round 10's `rss33_checker`):

| n | input | d33 | con-ron | this round (hand-patched d33, = d34's program) |
|---|---|---|---|---|
| 250 | 5.0 MB | 0.75 s / 84 MB | 0.14 s / 52 MB | 0.72 s / 40 MB |
| 500 | 20.3 MB | 2.6 s / 290 MB | 0.53 s / 138 MB | 2.8 s / 111 MB |
| 1000 | 82 MB | 11.5 s / 1 114 MB | 2.2 s / 486 MB | 10.6 s / 397 MB |
| 2000 | 336 MB | 54 s / 4 425 MB | 8.4 s / 1 870 MB | 50 s / 1 551 MB |
| 4000 | 1 372 MB | 216 s / 17 705 MB | 34 s / 7 386 MB | 222 s / 6 177 MB |

Both checkers grow ×4 per doubling of `n` from 1000 on, i.e. linearly in the input; neither is super-linear.
d33 used 12.9 bytes of RSS per input byte against con-ron's 5.4 (a constant factor of 2.4); this round uses 4.5. Time is linear for
both (ours ×3.98, con-ron ×4.0 from 2000 to 4000), at about 6.5× con-ron's.

**Where d33's 3.8 GB of value heap went** (`ctors 2000`; allocation counters, `scratchpad/prof2/build.sh` on the
d33 program, `scratchpad/r11/prof33`): the input buffer 336 MB; the three id tables 504 MB (below); and 3.0 GB of
checker temporaries in the one record: `hmemoInsert` 1 500 MB (32 M inserts), `constsResolveFGo` 428 MB (28 M
calls, a `[r, memo]` block each), `allLevelParamsDefinedGo` 245 MB, `pushCapWord` 187 MB (`inferLams` 126,
`inferSpine` 61), `mentionsAnyGo` 183 MB, `stripLams` 126 MB, `getAppArgs` 92 MB, `prefixVarsGo` 63 MB, the rest
under 31 MB each. The first five are the three memoized walks: `constsResolveFFast` is called 4.0 M times (once
per domain, from `ruleDomainsOk` and the rule checks), `allLevelParamsDefined` 6 043 times, and `ruleDomainsOk`'s
`mentionsAnyGo` 4.0 M times; each call's hashed memo and pair blocks were kept until the record ended.

**What changed.**

1. *The id tables cost only the ids a stream binds* (`Front/Init.lean`, `zeroFillP`). The frontend clears its
   three id tables, `3·min(capF, len/16 + 2)` cells (1.5 bytes per input byte), before parsing. The loop now
   stores a zero only into a cell that reads nonzero (`if (lds 1 c) { st c, 0 }`). The tables lie in value-heap
   pages nothing has written (the bottom of the heap; only the small prelude stream used them before), and a read
   of a never-written anonymous page maps the kernel's shared zero page, which costs no RSS. So the tables cost
   pages only where the parse binds ids (Init: 6.1 M expression ids, 49 MB, where 521 MB were zeroed before).
   Proof: the loop invariant is unchanged; the step is `ite_word` on the loaded cell, the store branch is
   `step_heapStoreI` as before, the skip branch uses `List.set_getElem_self` (the cell is already 0).
   `zeroFill_spec`'s statement is unchanged.
2. *Three walks give their heap back* (`specR_markI`/`specR_resetI`, `T/HeapMark.lean`, round 5's per-record
   reset applied inside a record). A walk whose answer is one word leaves nothing in the heap that its caller
   reads, so the heap top can go back to its entry value as soon as the answer is loaded:
   * `constsResolveFFast` (`T/Decl/ConstsResolveF.lean`, `crffBody`): `crff_m := Ght; k := constsResolveFGo(…);
     r := lds k; Ght := crff_m; return r`. The proof marks (`H₀ ⊒ C.H`), runs the walk's spec at `ctxH C H₀`
     (`crf_spec`, codes by structure eta, `ctxOK_H`), loads, resets to `H₀`, and returns `PostB C` with `H₀`.
   * `allLevelParamsDefined` (`T/Decl/AllLevelParams.lean`, `atBody`): the same, with the parameter block moved
     to the marked image (`LpsAt` by `blkAt_mono`).
   * `ruleDomainsOk`'s `mentionsAnyGo` (`T/Ind/RuleCheck.lean`, `draBody`): `dra_s := Ght` before the walk,
     `Ght := dra_s` after its answer is loaded, before the next domain. In `dra_spec`, the walk runs at the marked
     image `Hm` and the rest of the proof continues at `Hm` instead of the walk's final image.
   All three statements are unchanged (each callee's post is "some extension of the entry image", which the mark
   provides), so no caller moved.
3. *Capacities for a Mathlib export* (`Start/InitCtx.lean`): `capF` 2^28 → 2^30 id-table cells,
   `Lw` 2^31 → 2^33 words of input buffer (streams up to 64 GiB). After (1) the larger tables cost nothing unless
   used, and only touched buffer pages cost memory; both stay inside the value-heap band
   (`NH = 3·2^30 + 2^24 + 2^33 < HNw = 2^35` words). No program change other than the constants.

**Measured on the hand-patched d33 program** (the three changes above applied to `checker.pnk` by hand,
`scratchpad/r11/zf` = (1) only, `scratchpad/r11/hp` = (1) + (2); the emitted d34 program is the same code):
Init 1 458 → 998 MB with (1) alone (value heap 898 → 450 MB); `ctors 2000` 4 425 → 3 965 MB with (1) and
→ 1 551 MB with (1) + (2) (value heap 3 812 → 1 007 MB).

**Question (b): which fixed capacity stops a Mathlib export first?** Mathlib's export is ~27 GiB (con-ron's
`DESIGN.md`), ~80× Init's 348 MB. Scaling Init's use of each static limit by 80 (Init numbers from the d33
per-region dump, `scratchpad/rss33/d33.init.txt`, and the export itself):

| limit | Init uses | reached at | Mathlib (80×) |
|---|---|---|---|
| store rows `gCap = 2^25`, app table (k13) | 5.32 M rows | **6.3× Init** | 425 M |
| store rows, λ (k14) / ∀ (k15) | 544 k / 347 k | 62× / 97× | 44 M / 28 M |
| key heap `gKcap = 2^27` words, names (k1) | 12.0 MB | 85× | 960 MB |
| key heap, apps (2 words a row) | 81 MB | 12.6× (after `gCap`) | 6.5 GB |
| id tables `capF` (was 2^28) | 6.14 M expression ids | 43× | ~490 M |
| input buffer (was `8·(2^31 − 2^18)` B = 16 GiB) | 348 MB | 47× | 27 GiB |
| registry `capD = 2^24` | 58 k records | 290× | 4.6 M |
| environment heap `ENw = 2^30` words | 4.2 MB | 2 000× | 340 MB |
| value heap band `HNw = 2^35` words | 450 MB peak | (address space) | ~30 GB |

A full store table is a `hang`, i.e. a reject that is not a verdict on the input. So the first wall is the
**app table at ~6.3× Init**: `Init Std Lean` (con-ron's `core`, ~2.5× Init) fits, Mathlib does not, by a factor of
13. The id tables and the input buffer, the next walls, are lifted by this round (change 3). The λ table and the
names' key heap would stop at 60–85×, the ∀ table soon after.

**Design for the store tables (not done this round).** Per-kind geometry, the app table only:

* *Capacity.* The handle already allows it: an app handle is wide (bit 30 set, 30 index bits; `L.base 13 _ =
  tier·2^31 + 2^30`, `eInternApp2_spec` instantiates `icap = 2^30`). What caps it at `2^26` is `SepK.cap`
  (`V/ESort.lean`: `(L.geo k tier).cap ≤ 2^26`, the narrow index width), used by every kind's intern spec. Make
  it `≤ capW k` with `capW 13 = 2^30`, `capW _ = 2^26`; each narrow intern spec rewrites `capW k` at its literal
  `k` (one `rfl`), the app spec uses `2^30` directly.
* *Geometry.* `layout.geo k tier := if k = 13 then geoAtA tier else geoAt (T0 + (2k + tier)·TW) (bOf tier)`, with
  `geoAtA` a band of its own past the value heap (`A0 = H0 + 8·HNw`, width `TWA = 2^36`): `gNA = 2^30` slots
  (8 GiB), `gCapA = 2^29` rows (16 GiB of rows and derived words), `gKcapA = 2^30` key words (8 GiB). Only the
  live slot range and the used rows are touched (round 9/10 growth), so the reservation is address space. The
  scratch tier's app table can keep the narrow geometry (one record's temporaries).
* *Proofs to touch.* `Code/Layout.lean` (`lay_tac`, the `SepK`/`GeoOK`/disjointness facts gain an app case),
  `Start/InitMem.lean`/`Image` (the image writes descriptors and masks by band index `i`: the app bands become
  a separate case), `T/Decl/Scratch.lean`'s `ScrLay` (per-kind clears are generic in the geometry already).
  Each `simp [geoAt, …]; omega` stays numeric.
* *C side.* `PNK_LAYOUT_MIB` (+64 GiB of address space), `ffirelease`'s band constants (`ffi_checker.c`,
  `cake3/ffi_dbg.c`, `prof2/ffi_prof.c`) and the per-region dump (`rss33/ffi_rss.c`) for the moved band.
* With the narrow tables also raised to `gCap = 2^26` (`gB = 27`, `gKcap = 2^28`, `TW = 2^33`: span 5 GiB per
  band; `SepK.cap ≤ 2^26` already allows it), the λ/∀/names walls move to 120×–190× Init.

**Memory at Mathlib scale (design notes).** Even with the walls lifted, two terms keep us above con-ron's
6.9–7.3 GB there:
1. *The input buffer* is resident for the whole run (Init: 348 MB of the 998 MB). The frontend interns every
   name, level and term into the store while parsing, so after the parse the buffer is very likely dead (not
   checked this round: string and big-number literals, the hoist and override passes, and the pin text would
   have to be shown not to read it), but its pages stay. Ways out: (i) a release FFI after the parse whose oracle may overwrite the buffer (the C side
   `madvise(MADV_DONTNEED)`s it; in the proofs the buffer cells become arbitrary words, so every invariant the
   fold needs must be shown to lie outside the buffer: `RecOK`/records, `SetsRep`, the registry, `PinX`);
   (ii) a streaming frontend that refills a fixed window (con-ron reads its 27 GiB export in pieces) — a
   larger change to `BufOK`/`FrontSt`. Expected effect on Init: −348 MB (below con-ron's 873 MB).
2. *App rows at 72 B* (16 B key words, 16 B derived words, 16 B key-heap copy, 24 B of slots at load ⅓–⅔)
   against con-ron's 8 B: 30 GB at 425 M apps. A compact app table would store the two child handles as 32-bit
   words in the row (8 B, no key-heap copy: the key is the row), derive the hash on probe, and keep 4-byte slot
   entries — about 24 B a row. This changes `VT`/`TblRel` for one kind (the key read from the row instead of the
   key heap), so it is best done together with the app geometry above.

**Build and fixtures** (d34, `pipe34.sh`, run after the last Lean edit): full build EXIT 0, 0 errors, 0 `sorry`;
CodeScan 846 required functions, 6 problems (as always); restore/emit/make/dbg 0; 8577 die sites;
`#print axioms main_pipeline_prelude`: `propext, Classical.choice, Quot.sound` (statement unchanged);
`cmpdie.py d33 d34`: 612 runs, **0 diffs** (321/329 expected accepts, the 19 explained unexpected accepts).
The emitted program differs from d33 by the three conditional clears, the constants of change 3 (`v_Ght`'s start,
the buffer and table addresses, `krl`/`krm`/`fcap`) and the three mark/reset pairs.

**Results** (`scratchpad/rss34/pair.sh`: d33 = `rss33_checker`, d34 = `rss34_checker` = the d34 program with the
per-region dump, back to back, load ≈ 13; wall s / peak RSS; value heap in parentheses):

| input | d33 | d34 |
|---|---|---|
| empty | 0.15 s / 16 MB | 0.15 s / 14 MB |
| fields 32000 | 2.5 s / 231 MB (136) | 2.4 s / **155 MB** (61) |
| ctors 2000 | 53.0 s / 4 425 MB (3 813) | 56.5 s / **1 552 MB** (1 007) |
| many 10⁶ | 23.3 s / 777 MB (526) | 24.2 s / **551 MB** (305) |
| chain 10⁶ | 24.9 s / 1 070 MB (689) | 25.4 s / **769 MB** (396) |
| spine 10⁶ | 13.6 s / 1 499 MB (825) | 12.0 s / **982 MB** (322) |
| telescope 10⁵ | 1.7 s / 177 MB (88) | 1.6 s / **125 MB** (36) |
| Init export | 130 s / 1 458 MB (898) | 141 s / **994 MB** (447) |

con-ron (round 6, and this round's sweep): Init 94 s / 873 MB, many 10⁶ 11.3 s / 1 205 MB, chain 10⁶ 10.5 s /
1 020 MB, ctors 2000 8.4 s / 1 870 MB. So d34 is below con-ron on ctors, many and chain and at 1.14× on Init. Times are
within the machine's noise except Init (+8 % in this pass; the (1)-only binary took 132 s on the same input
earlier, so most of it is load): the clears now read 3·cap cells instead of writing them, and the walks add two
assignments per call.

**Not done / next steps.**
1. *App-table capacity* (the Mathlib wall at ~6.3× Init): the per-kind geometry above.
2. *Input buffer release or streaming* (Init −348 MB; at Mathlib scale −27 GB).
3. *Compact app rows* (72 B → ~24 B a row).
4. *More walls inside one record*: `ctors 4000` still holds 2.4 GB of one record's temporaries (`stripLams`,
   `inferLams`' capacity pushes, `getAppArgs`, `prefixVarsGo`), linear in the input. A mark/reset around each rule
   check at the call sites in `classRulesOk`/`streamRulesCheckD` (`crc_spec`'s post is `PostU`, so the call site
   can mark, call at the marked image, and reset) would bound it by one rule.
5. Round 7/8 items: inductives/opaques in the scratch bracket.

## The app table's own band; every table past 80× Init; rule checks give their heap back (round 12, 2026-12-04)

**Goal.** Remove the fixed table capacities that would stop a Mathlib-scale run (~80× Init's export) with no verdict
(round 11, question (b): the persistent app table fills at ~6.3× Init, then λ 62×, names' key heap 85×, ∀ 97×).

**What changed.**

1. *Per-kind row bound* (`V/ESort.lean`). `SepK.cap` is now `(L.geo k tier).cap ≤ capW k` with
   `capW k = if k = 13 then 2^29 else 2^26`, `capW_le : capW k < 2^30`. An `app` handle is wide (30 index bits,
   `eInternApp2_spec` already instantiated `icap = 2^30`, and the twin's `ENodeView.cap (.app _ _) = Idx.wideCap = 2^30`);
   `2^29` rather than `2^30` because the table code's row arithmetic and `tabAt_empty`/`ScrLay` need `cap < 2^30`. Every
   narrow intern spec still receives `hS.cap` as `≤ 2^26` (`capW 14` reduces to `2^26` by `whnf`, no proof changed);
   `internNodeE_app` (`T/Intern.lean`) takes `≤ 2^30` (its caller goes through `capW 13 ≤ 2^30`); `T/Decl/Scratch.lean`'s
   per-record clear uses `capW_le`.
2. *The persistent app table's own band* (`Code/Layout.lean`). `layout.geo k tier := if k = 13 ∧ tier = 0 then geoA (bOf
   tier) else geoAt (T0 + (2k + tier)·TW) (bOf tier)`. `geoA`: `gNA = 2^30` slots, `gCapA = 2^29` rows, `gKcapA = 2^30`
   key words (two a row), 32 GiB in a `TWA = 2^36` band at `A0 = E0 + 8·ENw`, between the environment heap and the value
   heap (`H0 = A0 + TWA`), so every address the initial image writes stays below `H0` (`clear_heap` unchanged) and in
   increasing order. Band 26 of the store array (the old place) is left unused. The scratch tier's app table keeps the
   narrow geometry (one record's temporaries). Proof support: `geo_app`/`geo_nar` (the two cases), `inR_layout`
   (membership as a disjunction over the two cases, so `lay_tac` rewrites with it before unfolding and `omega` does the
   case split), `geoOK_layout`/`bOf_le`/`sepK_layout` by cases.
3. *Narrow tables and memos raised* (`Code/Layout.lean`): `gB` 26 → 27, `gCap` 2^25 → 2^26, `gKcap` 2^27 → 2^28,
   `TW` 2^32 → 2^33 (a table spans 5 GiB). The memo regions share `geoAt`, so they get the same capacity.
4. *Initial image* (`Start/Image.lean`, `InitMem.lean`, `InitSR.lean`, `InitCtx.lean`): `tblL 26 = []`; the app table's
   top word and mask (`appTblL`) are appended to `envL` (they lie just above the environment heap, so `initL` stays
   sorted); `clear_app` (decided by kernel), `mem_appTbl`, `emptyMem_app`, `mask_store` by cases, `tab_empty` takes
   `¬ (k = 13 ∧ tier = 0)` and moves its `EmptyMem` across `geo_nar`, `tab_emptyA` for the app table. The extent is
   `SZ = H0 + 8·HNw = 950288 MiB` (928 GiB of address space, was 564 GiB): `SZ_mib`.
5. *C side*: `PNK_LAYOUT_MIB 950288`, `REL_TW 1<<33`, `REL_SLOTS 8<<27` in `pancake/ffi_checker.c`,
   `scratchpad/cake3/ffi_dbg.c`, `scratchpad/prof2/ffi_prof.c` and the per-region dump `scratchpad/rss35/ffi_rss.c` (which
   also reads the app table at `A0`). The release scan covers the memo and scratch slot arrays, now 1 GiB each (it
   checks `mincore` first, so untouched pages cost a page-table walk only); the persistent app band is not scanned.
6. *Secondary (ii) done: a heap mark/reset around each class rule check* (`T/Ind/RuleCheck.lean`, `crlBody`):
   `crl_m := Ght; crl_x := classRuleCheck(…); Ght := crl_m`. `crc_spec`'s post is `PostU` (no value), so the check runs
   at the marked image `Hm` and the rest of `crl_spec` continues at `Hm` (round 11's `specR_markI`/`specR_resetI`, as in
   `dra_spec`); statement unchanged. `streamRulesCheckD` (`T/Ind/StreamRules2.lean`, `sr2Body`) is not done: the same
   pattern applies around `stripLams` + `rag` (`sr2Y` is only compared with 0).
7. *Secondary (i), the input buffer, not done* (documented). Releasing it after the parse needs a release FFI whose oracle
   may overwrite the buffer cells and a proof that no invariant the fold uses lies in `[j0F, j0F + Lw)`: `RecOK`/records
   (the frontend leaves the declaration records in the heap; their fields are store handles, but string/`Nat` literal
   limbs and the pin block `PinX` (`jP`, the top `LwP` words of the same buffer) would have to be shown to have been
   copied out). The pin text lives inside the buffer, so at least the `LwP` top words must stay or be copied first.
   Expected effect unchanged (Init −348 MB; ~27 GB at Mathlib scale).

**Capacity table** (Init's use from round 11's dump `rss34/d34.init.txt`; "×" = the multiple of Init's export at which the
limit is reached):

| limit | Init uses | before (d34) | after (d35) |
|---|---|---|---|
| app rows (persistent) | 5.32 M | 2^25: **6.3×** | 2^29: **101×** |
| app key heap (2 words a row) | 10.6 M words | 2^27: 12.6× | 2^30: 101× |
| λ rows (k14) | 544 k | 2^25: 62× | 2^26: 123× |
| names' key heap (k1) | 1.57 M words | 2^27: 86× | 2^28: 171× |
| ∀ rows (k15) | 347 k | 2^25: 97× | 2^26: 193× |
| λ key heap | 1.09 M words | 2^27: 123× | 2^28: 247× |
| names rows (k1) | 172 k | 2^25: 195× | 2^26: 390× |
| id tables `capF` | 6.14 M ids | 2^30: 175× (round 11) | same |
| input buffer `Lw` | 348 MB | 64 GiB: 188× (round 11) | same |
| registry `capD` | 58 k records | 2^24: 290× | same |
| environment heap `ENw` | 4.2 MB | 2^30 words: 2 000× | same |
| memo/scratch rows per record | — | 2^25 | 2^26 |

The first wall is now the app table at ~101× Init (a 1.26× margin over a Mathlib export), then λ at 123×; every other
table clears 160×. Beyond that, the wide handle itself (30 index bits) caps apps at 2^30 − 1 even with a bigger band.

**Capacity demonstration** (`scratchpad/r12/apps.py N`: a left spine of N distinct `app` nodes over `Sort 0` referenced by
no declaration, plus one tiny definition; every expression line is interned into the persistent store while parsing):

| input | d34 | d35 |
|---|---|---|
| apps 34·10^6 (1.54 GB; 34.02 M persistent app rows > 2^25) | **reject** at 33 554 432 rows (table full, no verdict), 99 s / 3.87 GB | **accept**, 72 s / 4.42 GB |
| apps 70·10^6 (3.20 GB; 70.02 M rows > 2^26) | — | **accept**, 150 s / 9.06 GB |

**Build and fixtures** (d35, `pipe35.sh`, run after the last Lean edit): full build EXIT 0, 0 errors, 0 `sorry`;
CodeScan 846 required functions, 6 problems (as always); restore/emit/make/dbg 0; 8577 die sites;
`#print axioms main_pipeline_prelude`: `propext, Classical.choice, Quot.sound` (statement unchanged);
`cmpdie.py d34 d35`: 612 runs, **0 diffs** (321/329 expected accepts, the 19 explained unexpected accepts). The emitted
program differs from d34 by the layout constants (descriptors, band addresses, `v_Ght`/`v_Get` starts, heap bounds) and
the mark/reset pair in `classRulesOk`.

**Results** (`scratchpad/rss35/pair.sh`: d34 = `rss34_checker`, d35 = `rss35_checker`, back to back; wall s / peak RSS
MB (kB/1000, as round 11); value heap in parentheses where it changed):

| input | d34 | d35 |
|---|---|---|
| empty | 0.14 s / 14 | 0.17 s / 13 |
| fields 32000 | 1.74 s / 156 | 1.74 s / 155 |
| ctors 2000 | 40.0 s / 1 552 (1 007) | 40.5 s / **1 140** (605) |
| many 10⁶ | 20.5 s / 550 | 20.3 s / 550 |
| chain 10⁶ | 21.9 s / 769 | 22.0 s / 769 |
| spine 10⁶ | 11.1 s / 982 | 11.5 s / 983 |
| telescope 10⁵ | 1.13 s / 126 | 1.14 s / 125 |
| Init export | 113.6 s / 995 | 118.3 s / 996 |
| ctors 4000 (separate pair) | 182.0 s / 6 177 (4 037) | 179.1 s / **4 533** (2 431) |

The larger reservations cost address space only: peak RSS is unchanged on every input except `ctors`, where the rule-check
reset gives back that record's temporaries. Times are within the machine's noise (Init +4 % in this pass).

**Not done / next steps.**
1. *Input buffer release or streaming* (above, item 7).
2. *Mark/reset in `streamRulesCheckD`* (item 6) and around the other per-element loops of one huge record.
3. *Compact app rows* (72 B → ~24 B a row; at 425 M apps, 30 GB → 10 GB): now the main memory term at Mathlib scale
   (apps 34·10^6 above: 2.6 GB of the 4.4 GB is the app table).
4. Round 7/8 items: inductives/opaques in the scratch bracket.

## Parallel checking: a pool of forked workers (round 13, 2026-12-07)

**Goal.** Check on several cores the way con-ron's check phase does (`Arena/Pooled.lean` `PooledAccepts`,
`Bridge/Checker/Pooled.lean` `pooled_fold`, `Capstone.lean`'s `ParallelAll`): the front end once, then workers
that claim record positions from one shared counter, each running the verified job on its positions in
increasing order; the only assumption about the pool is con-ron's — position lists, one per worker, covering
every record, each increasing, each accepting.

**Why not con-ron's index.** con-ron's job reads a *frozen stream index* (`buildIndex`: every record's
`declConstants`, recursors included, interned up front; a job sees `IStreamIndex.view k`, the entries below its
first counter). The port's environment is the sequential index the fold pushes (`EnvRel`: `C.fe.find?` is one
name ↦ block table in memory, no first-counter views), and its Pancake step proofs rely on that (the inductive
arm's `IndRun`/`blockReadsAt_bridge` need `FoldOK` at the walked environment). Porting con-ron's index would
mean a Pancake `declConstants` (the recursor generator without the checks) and counter-gated lookups at every
environment read. Instead a worker **walks** the records in stream order (`ConPanqueque/Bridge/PoolFold.lean`):

* at a position it claimed: the sequential fold's bracketed step (`checkDeclStepB`, unchanged);
* at another worker's position: a definition, theorem or opaque is *installed* (`installValue`: the caches
  flushed, con-ron's front door `checkConstantVal` — name fresh, guards, the type a type — the value's syntactic
  guards `valueGuards` for a definition, then the constant pushed; the value is not type-checked); every other
  record (inductive, quotient, axiom) is checked as at a claimed position;
* any other answer stops the walk.

The front door is what keeps the walk's invariant **unconditional**: what an install pushes is well formed in the
extended environment (`ConstWF` from `checkConstantVal_typeWF`, `valueGuards_bridge`, `constWF_defnInfo`), so
`SeqOK (streamEnv (take k)) fe s` holds at every position whatever the rest of the stream is
(`install_seqOK`, `jobStep_inv`), and every Pancake step proof (which needs `SeqOK`) applies at every position.
A first version installed without the front door: the twin proof went through with the invariant conditional
on con-leche accepting the prefix, but then a position past an unaccepted prefix had no Pancake refinement at
all (the inductive arm needs `FoldOK`), and the walk's spec could only be "if it returns, …" — which the
SpecR-composed front end cannot consume. Measured on Init (unverified prototype): the front door costs ~25 %
of the parallel wall time at 8–16 workers (34.6 s vs 28.2 s at 8).

**The twin theorem** (`PoolFold.lean`): `jobs_procOK`: an accepted walk with claim answers `as` is `ProcOK`: at
each claimed position `k`, every prefix up to `k` accepted by con-leche makes the prefix `k+1` accepted (the
claimed step's `DeclOut.run` + con-ron's `PrefixOK.step`). `pool_prefix`: workers whose claims cover every
position, each `ProcOK`, give every prefix — con-ron's `pooled_foldP` with the worker step "the claimed
position's prefix one longer" (`JobChain` over `claimList`). `pool_bridge`: con-leche's `checkDeclsPure`
accepts.

**The Pancake walk** (`ConPanqueque/T/Decl/Jobs.lean`): `installStep` (`ins_spec`, the arms' install tail
`ins_tail`), `jobPos` (one position: two fresh heap cells, `@claim(0, 0, c, 16)` — the C side writes the answer
and the position, the program checks the position — the heap mark reset, then by the answer the install, the
bracketed step (the fold body's code) or `return 1`), `checkJobsGo` (the recursion). The twin step depends on
the FFI answer, so these are proved with the trivial twin `pure ()` and every fact in the answer relation
(`specR_forget`, `specR_callP`/`specR_callRetP` thread the real twin state through `Qc`, trace facts through
`Keeps`: an FFI event in the trace and the byte order survive any program, `ioEvents_mono`/`eval_be'`). The byte
order is not in `SR`, so the FFI write lemma (`specR_ffiwI`, `writeHB`/`sr_writeB` = the front end's
`writeH`/`sr_write` at any byte order) hands the continuation the state's `be`; the verdict theorems fix it to
little-endian. `JobsPost`: the answers `as` (each a `ClaimEv` in the trace), the walk reaching every position
unless it stopped, every answer but the last `0`/`1`, and `ProcOK`-from-`i`.

**The pool program** (`Front/PoolCall.lean`, `Start/MainPool.lean`, `Start/PoolTop.lean`): the front-end chain is
generalized over its last piece (`Prelude/Rest3.lean`: `preludePG`/`mainP3G`/`restP3G`/`twin3G`/`Post3G`/`FCSpec`,
`main_spec3G`, `rest_spec3G`; `Start/Main4.lean`: `mainCore3G`, `core_verdict3G` with a verdict parameter); the
sequential instances (`foldFC`, `main_spec3`, `core_verdict3`) keep `main_pipeline_prelude` and the emitted
`checker.pnk` (byte-identical to d35 apart from three unused functions). `poolCallP`: the record count stored in
a fresh cell, `@spawn(0, 0, c, 8)`, the word read back checked, then `checkJobsGo(kRB, 0, n, kps)`. `post3_pool`
reads `Post3G … PoolQ` at con-leche's level (`PoolVerdict`); `Post3G` now also records that the pin file decoded
(`decodePinsI = some`, which the sets phase already knew), so every process works at the same pin list.
`main_pool`: one process of the emitted pool program. `main_pipeline_pool`: every process returning +
`ParallelAll` ⇒ `main_pipeline_prelude`'s conclusion (at the decoded pin list). Robustness of the assumption:
a claim event names its position, and the assumption reads "every answer of that process at `k` is 1, at every
`j < k` 0 or 1", so it holds of the real traces and no event the proof does not account for can make it true
wrongly.

**C side** (`pancake/ffi_checker.c`): `ffispawn` (fork `PNK_JOBS − 1`, `PR_SET_PDEATHSIG`), `fficlaim`
(`__atomic_fetch_add` on a `MAP_SHARED` counter, taken when the process has passed its previous claim; `2` when
the counter passed `n` or the pool aborted), `cml_exit` (parent: accept iff own return and every child exit
status 0), `ffireject` (abort flag, kill children). The sequential `checker` never calls them.

**Results** (one run each, 32 hardware threads, load 7–17 from other users; wall time s / speed-up over the
same checker's 1 worker; ours = `checker_pool`, sum of PSS over the processes in parentheses; con-ron and
con-leche `--verified --jobs=N`, the toolchain binaries):

| input | N | ours | con-ron | con-leche |
|---|---|---|---|---|
| Init (348 MB, 57 972 decls) | 1 | 124.1 (0.97 GB) | 83.9 | 165.3 |
| | 2 | 82.1 / 1.5× (1.2 GB) | 51.9 / 1.6× | 50.2 / 3.3× |
| | 4 | 49.1 / 2.5× (1.7 GB) | 30.8 / 2.7× | 31.0 / 5.3× |
| | 8 | 34.0 / 3.7× (2.7 GB) | 29.3 / 2.9× | 18.0 / 9.2× |
| | 16 | 30.2 / 4.1× (4.4 GB) | 21.2 / 4.0× | 17.9 / 9.2× |
| Std (558 MB, 96 622) | 1 | 184.2 (1.4 GB) | 168.0 | 212.6 |
| | 4 | 76.7 / 2.4× (2.9 GB) | 68.1 / 2.5× | 46.6 / 4.6× |
| | 8 | 68.1 / 2.7× (4.6 GB) | 42.5 / 4.0× | 34.3 / 6.2× |
| | 16 | 62.5 / 2.9× (7.9 GB) | 35.6 / 4.7× | 30.5 / 7.0× |
| Mathlib.Order.Basic closure (526 MB, 117 915) | 1 | 165.2 (1.5 GB) | 253.5 | 156.6 |
| | 4 | 70.3 / 2.4× (2.4 GB) | 67.2 / 3.8× | 37.4 / 4.2× |
| | 8 | 54.1 / 3.1× (3.5 GB) | 65.2 / 3.9× | 29.1 / 5.4× |
| | 16 | 55.9 / 3.0× (5.5 GB) | 57.7 / 4.4× | 24.5 / 6.4× |
| many 10⁶ | 1 | 19.9 | 10.8 | 8.3 |
| | 16 | 17.2 / 1.2× | 10.2 | 6.6 |

What limits ours: the front end (parse + passes, single-threaded before the fork) and the walk's serial part
(every process checks every inductive/quotient/axiom record and runs the front door on every value record up to
its last claim). On many 10⁶ (trivial records) the front end is the whole run. Each process's RSS is about the
sequential one (copy-on-write after the fork; sum of PSS grows ~0.25 GB per worker on Init).
Fixtures: `checker_pool` at `PNK_JOBS=1` and `=4` gives the same accept/reject verdict as `checker` on all 612
e2e fixtures (340 accepts).

## Round 14: Lean Kernel Arena gaps (2026-12-08)

Arena tests (github.com/leanprover/lean-kernel-arena, built locally in ~/lean-kernel-arena) that con-leche
accepts and we did not: `perf/gf3-matrix-product` rejected at die 385 (`litBlk`'s key-heap-full guard: the
test keeps ~3.5 GiB of 609 961-bit literals alive inside one declaration, the key heap was 2 GiB).

- `Code/Layout.lean`: `gKcap` 2^28 → 2^31 words (16 GiB key heap per narrow table/memo), `TW` 2^33 → 2^35;
  extent 2.66 TiB of address space (`SZ_mib` 2793488, `pancake/ffi_checker.c`'s `PNK_LAYOUT_MIB`), still
  `MAP_NORESERVE`.
- `T/Big/ReduceNat.lean`: `rdLeaf`/`rdSucc` mark the heap top on entry (`zM`) and reset it before returning,
  so a `Nat` operation's argument whnfs, copies, temporaries and result block are freed; only the literal's
  interned key stays. `rd_spec`/`rdTab_ok` statements unchanged.
- Result: gf3 accepted, 31 s / 3.6 GB (was: reject at 23 s / 10.6 GB); con-leche `--jobs=1` 13 s / 3.3 GB.
  Fixtures: 612 runs, 0 diffs vs d36 (d37, d37p1).
- Note: con-leche runs multi-threaded by default; compare `checker` with `--jobs=1` and `checker_pool` with
  the default. Profiles of grind/ite/magma: `internApp` ~50 %, memo probe/insert ~23 % (cache misses, three
  dependent loads per intern); the fix is compact app rows (key inline). gf3: schoolbook `bigMul` 39 %.

## Round 15: arena perf, hoisted literal view (2026-12-08)

- `T/Big/LitCopy.lean`: `litLoop` no longer views the handle once per limb. `litCore` views it once, then
  `litBelow` checks `rp < HB ∧ rn ≤ (HB - rp) >>> 3` (else hang; always passes: every store band lies below
  `H0` in `Code/Layout.lean`), so the row's words sit below the value heap and survive heap stores
  (`step_heapStoreKI`, `wordsAt_below`, `below_of_checks`). `lit_loop` is generic in the row (`w0 :: ws`);
  `LitCopyG.litg_loop` is gone (`litg_spec` uses `lit_loop`). gf3: 28.3 s → 25.4 s.
- Tried and reverted: a pre-probe for app/lam/forallE interns (`eBin2P`: write the key, probe both tiers,
  and read the children's derived words only on a miss). Proved end to end (`V/PreProbe.lean`, ~400 lines,
  kept outside the tree), but measured 12-20 % *slower* on magma/grind and 5 % on ite: a miss probes twice,
  and the derived-word loads it saves were not the bottleneck. Compact app rows (key inline) remain the
  real fix for the intern-dominated tests.

## Round 16: register allocator, huge pages

Goal: magma-list-pair-n21 toward con-leche `--jobs=1` (38 s / 5.65 GB) without regressing grind, ite, gf3.

- Profile (SIGPROF histogram, magma): `internApp` ~52 %, `memoIns` ~14 %, `memoProbe` ~9.5 %, `internLam`
  ~7 %, `instantiateListGo` ~5 %. Counters: 110 M scratch app interns (56 M hits, 1.43 slot loads/call),
  67 M rehashed rows over 340 grows; 151 M memo probes (32 M hits), 127 M memo inserts, 1.03 M memo grows
  (instL memo alone: 107 M probes, 98 M inserts, 945 K grows). Inside `internApp`: slot load 27 %, row 17 %,
  key 15 %, rehash slot loads 16 %, i.e. cache/TLB misses on dependent loads.
- **Kept: `pancake/Makefile` `CAKEFLAGS = --reg_alg=2`** (cake's default IRC allocator instead of linear
  scan). The emitted `.pnk` is unchanged; only the cake back end's choice of registers differs, so nothing
  in the proofs moves (the trust base already includes the cake compiler). Linear scan spilled nearly every
  live variable to the stack frame; IRC cuts user time by ~28 % on magma and ~30-50 % on the others.
  The compile takes ~6 min at `CML_HEAP_SIZE=4000` (same `.S` as with 16000); `--reg_alg=3` (IRC with
  spill heuristics) took 7 min and was no better on a single run.
- **Kept: transparent huge pages for the hot bands** (`pancake/ffi_checker.c`, `thp_advise`):
  `madvise(MADV_HUGEPAGE)` on memo regions 1, 17, 18 (instL, the two whnfCore mode memos), the scratch
  tier's app/lam/forallE tables and the persistent app band; `PNK_NOTHP=1` turns it off. The release pass
  skips those bands while THP is on (a 4 KiB `MADV_DONTNEED` would split the huge pages). Huge pages change
  no value the program reads. With THP on the *whole* mapping, user time fell 14 % but sys time rose to
  ~13 s and RSS +3.6 % (n7 +40 %); adding the value heap to the hot bands cost ~5 s of sys time on magma
  for no user-time gain, so it is left out. The hot bands alone: magma 57.4 s vs 67 s with IRC and no THP,
  RSS 8.62 vs 8.58 GB.
- Tried and reverted (all within noise, ±2 %, on pinned and unpinned runs; copies in the round's scratch):
  a branchless two-word fast compare in the probe loop (`spec3`, proved through `V/Two.lean`/`T/Memo.lean`
  with the `lD`/`lCap` hypotheses on `probe_step`), several unproved `.pnk` prototypes of the same idea
  (`fast`, `spec`, `spec2`), and keeping the live table size across clears (`keep`, 651 clear sites). The
  probe's dependent-load chain is memory-latency bound; shaving instructions does not help.
- Measurement note: the 7950X3D's CCD1 (cores 8-15, 24-31) is shared with other users and has the small
  L3; unpinned runs vary ±8 %. Pin A/B runs to cores 2-7 (`taskset`).

Pinned (cores 2-7), wall s / max RSS (magma, gf3: 3 runs of the final build; grind, ite: 2 runs with the
value heap also on huge pages, which made no difference there):

| test | before (r15) | after (r16) | con-leche `--jobs=1` |
|---|---|---|---|
| magma-list-pair-n21 | 91.1 s (user 87) / 8.58 GB | 57.4 s (user 55.6) / 8.62 GB | 37.9 s / 5.65 GB |
| grind-field-kernel-cancel | 83.7-92.1 s / 589 MB | 54.0-66.5 s / 636 MB | 48.8-54.5 s / 441 MB |
| ite-taken-branch | 59.6-60.7 s / 1.01 GB | 37.1 s / 1.05 GB | 32.8-49.8 s / 1.64 GB |
| gf3-matrix-product | 26.4-27.4 s / 3.64 GB | 13.8-14.5 s / 3.68 GB | 10.5-10.6 s / 3.29 GB |

Next: the remaining magma gap (1.5x time, 1.53x RSS) is the intern/memo tables' memory traffic: compact app
rows (key inline in the row, one dependent load fewer), and fewer instL memo inserts (98 M inserts for 9 M
hits) if the twin's memo policy can be matched with a cheaper table (e.g. a direct-mapped cache).

## Round 17: peak memory, the value heap given back by every `whnfCore`

Goal: peak RSS of the sequential `checker` against con-leche `--jobs=1` (magma-list-pair-n21 8.62 GB vs
5.65 GB; grind-field-kernel-cancel 0.63 GB vs 0.44 GB).

**Where the RSS was.** Two throwaway C sides (round scratch, `r17/`): a sampler thread that, at each new RSS
high (+1 %), `mincore`s every band of the layout and splits each store table / memo region into slots, rows,
derived words and key heap, plus the value heap per GiB; and a heap-owner profile (`hinstr.py`: after every
`Ght := x + n` in the emitted `.pnk`, store the function's index into a shadow word per 4 KiB page of the value
heap; at exit, attribute every resident heap page to the last allocating function, carried forward over
multi-page blocks). magma at its peak (end of the one big theorem, 8.73 GB):

| region | MB |
|---|---|
| value heap | 3294 (`pushCapWord` 1203, `getAppSpine` 841, `getAppArgs` 687, `whnfCoreLoop` 425, `whnfCoreStepApp` 64, `iotaVals` 42) |
| scratch `app` table (kind 13, tier 1): slots 1074 (2^27, full), rows 841, derived 841, keys 841 | 3597 |
| scratch `lam` / `forallE` / `proj` tables | 533 / 183 / 69 |
| whnfCore mode memos (regions 17, 18), whnf, infer mode memos (19, 21) | 468 / 426 / 90 / 58 |

grind (0.64 GB): value heap 287 MB (`pushCapWord` 96, `getAppArgs` 78, `getAppSpine` 62, `whnfCoreLoop` 32),
scratch `app` table 220 MB, mode memos 80 MB. No THP inflation: every huge-page band's resident bytes equal
its used rows (52.5 M scratch app rows × 16 B per part on magma).

So the value heap was the whnfCore loop's temporaries (spines, argument blocks, the pending key lists), never
freed inside a record: the fold resets the heap only between records (round 5), and magma's and grind's peaks
are inside one declaration.

**Kept: `T/Knot.lean`, `whnfCoreCore`.** The `whnfCore` entry now runs its body between a mark and a reset of
the heap top: `kx := Ght; ky := whnfCoreBody(…); Ght := kx; return ky`. The answer is a handle, and every
memo, cache and store lives outside the value heap (`CtxOK.heapOut`/`heapMemo`), so nothing the caller can
read refers to a cell above the mark. Proof: `whnfCore_succ` takes `specR_markI` (image `H₀` with
`C.H <+: H₀`), calls the body at `ctxH C H₀`, then `specR_resetI` back to `H₀`, and `PostK C` holds with the
image `H₀`; its body hypothesis is now `∀ H₀, C.H <+: H₀ → WCBodySpec (ctxH C H₀) …`. `knot_all` gets one more
hypothesis, `hTIH : ∀ C s H, TI C s → TI (ctxH C H) s` (`KnotC.knot_closed`: `ctx_tr`), and feeds the body
spec at `ctxH C H₀` (`ctxOK_H`, `kcodes_H`, `KBodies.inv_H`). No other statement moved; trust base unchanged
(no C change). Variant v2 (also around the `whnf`, `infer`, `inferIO`, `defeq` bodies, hand-patched `.pnk`)
gave no further gain (5.37 vs 5.35 GB magma), so only `whnfCore` resets.

After: magma's value heap at peak is 5 MB; what is left is the scratch `app` table (3.6 GB, 52.5 M rows at
48 B/row — row words, derived words, key — plus 20 B/row of slots), the scratch `lam`/`forallE` tables (0.7 GB) and the mode memos (1.0 GB).

Pinned (cores 2-7), wall s / max RSS: three interleaved A/B rounds (two with the hand-patched binary, whose
`whnfCore` is the emitted one statement for statement; one with the pipeline's `pancake/build/checker`; load
6-12, a `lake build` on cores 8-15/24-31; a fourth round under load 55 from another user's build was discarded
for time, its RSS agrees), con-leche `--jobs=1` one round. Max RSS is the same in every round to ±0.3 %.

| test | before (r16) | after (r17) | con-leche `--jobs=1` |
|---|---|---|---|
| magma-list-pair-n21 | 53.9-55.8 s / 8.62 GB | 52.2-56.3 s / 5.37 GB (0.95x leche) | 34.9 s / 5.65 GB |
| grind-field-kernel-cancel | 48.3-52.0 s / 626 MB | 47.5-51.9 s / 357 MB (0.85x) | 48.7 s / 422 MB |
| gf3-matrix-product | 14.1-14.3 s / 3.67 GB | 13.8-14.0 s / 3.32 GB (1.01x) | 10.3 s / 3.29 GB |
| ite-taken-branch | 33.3-34.4 s / 1.04 GB | 33.6-34.1 s / 1.03 GB | 32.3 s / 1.64 GB |
| magma-list-deep-n36 | 72.3-76.6 s / 4.03 GB | 73.4-75.3 s / 4.00 GB | 87.8 s / 9.19 GB |

Time is unchanged within noise (the reset is two instructions per `whnfCore` call; sys time drops 1.7 → 0.4 s
on magma with fewer fresh pages). Verification (`pipe41.sh`): full `lake build` 0 errors, 0 `sorry`; the
emitted `checker.pnk`/`checker_pool.pnk` differ from d40 only in `f_whnfCore`; axioms of both main theorems
[propext, Classical.choice, Quot.sound]; fixtures `cmpdie d40 d41` 612 runs, 0 diffs; `d41p1` 0 diffs;
`d41p4` same verdicts (die tags of the pool race only, as d39p4 → d40p4). All 128 built arena tests: r16 `checker`, r17
`checker` and r17 `checker_pool` (`PNK_JOBS=4`) give the same verdict on every test (64 accept, 64 reject).

Next (memory): the scratch `app` table is now 2/3 of magma's peak. Inline 2-word keys in the row (drop the
`(P, len)` row words: 48 → 32 B/row, −0.84 GB on magma) is the same refactor as for speed; 4-byte slots or a
load-factor-3/4 growth would save up to half the slot array but magma's 52.5 M rows sit just above 3/4 of
2^26.

## Round 18 (2026-12-09): declining non-standard axioms

con-leche and con-ron decline (exit 2, `notImplemented`) an axiom they do not support; the port rejected
it. `ConPanqueque/T/Decline.lean` adds `declineHang`: the FFI `decline` (the harness prints `declined`
and exits 2), then the endless loop, proved like `hang` (`declineHang_stop`, `specR_declineHangI`).
It replaces `hang` at the two places an unsupported axiom stops the program:
- the front end's axiom record (`axChain`'s end, `Front/AxiomRec.lean`), where such an axiom is met
  first (before the fold, so a stream with an earlier bad record declines where con-leche rejects);
- `checkDecl` at an axiom (`kaBody`, `T/Decl/Axiom.lean`), past the pinned names.
Unsafe axioms still reject. The pool (`checker_pool`): the front end runs before the fork, so the
parent declines; a child that declines exits 2, and the parent declines if every failing child declined
(a reject or crash anywhere wins). No theorem statement changed: any non-returning end is a `Stop`.
`scripts/arena-run.sh` no longer scans the stream (`scripts/arena_axioms.py` removed).
