# Pins slice: `checkDecl` without the body of the inductive arm

Reference: con-leche `ConLeche/Kernel/CheckDecl.lean` (`checkDecl`, `checkDeclKind`,
`strGateBefore`, `strGateAfter`), `Basis.lean` (`basisNamesOk`), and what they call. Everything
here is UNVERIFIED code. Every function is headed by the con-leche definition it follows.

## Where things are

| File | Contents |
|---|---|
| `src/74_pin0.pk` | memory, term builders, the pinned shapes of `CoreDefs.lean`, reserved names, `rk_name_rules`, `rk_unresolved` |
| `src/74_pin1_ax.pk` | `pk_axiom`: the `.axiomDecl` and `.quotDecl` arms |
| `src/74_pin2_val.pk` | `pk_value`: the `.defnDecl` / `.thmDecl` / `.opaqueDecl` arms; `rk_decl_begin`, `rk_decl_end` |
| `src/74_pin3_aux.pk` | the pin tables, `pin_load` |
| `src/74_pin4_gate.pk` | the gates of definitions at reserved names |
| `fe/3rec.pkt` | readers `fe_decl`, `fe_r_thm`, `fe_r_def`, `fe_r_opaque`, `fe_r_axiom`, `fe_winit`, `fe_wintern`, the raw block reader `pb_block`, `pa_record` |
| `tools/gen_basis.py`, `tools/gen_pins.py` | generators of `pins/pins.ndjson` and `src/53_basis.pk` |
| `tests/oracle.sh`, `tests/pin_probe.py`, `tests/pin_cases.py`, `tests/conleche-verdicts.txt` | tests |

## Correspondence

| con-leche | here | judgement made by |
|---|---|---|
| `checkConstantVal` (duplicate, `natOpName`, `reduceOpNames`, `sorryAxNameAt`, `litShapeOk`, nodup, loose bvar, fvar, level params, `constsResolve` / `unresolvedConstsErrorL`, the type is a type) | `pk_const_syn` + the type's judgement; for axioms `rk_const_val` (70_rk_base.pk) with `rk_name_rules`, `rk_unresolved` | `nm_check` (value records), `xe_sort_of` (axioms, and value records whose value has a syntactic fault) |
| `natOpNames`, `natDivModNames`, `byteOpNames`, `ofListGateNames`, `natOpName` | `pn_class` | syntactic |
| `litShapeOk`, `natIndOk` .. `stringOfListOk`, `natLitSupported`, `byteArraySupported`, `byteLitSupported`, `strTableOk` | `pn_lit_shape`, `pn_expect` / `pn_shape` / `pn_stored`, `pn_nat_sup`, `pn_ba_sup`, `pn_bytelit_sup`, `pn_str_table` | syntactic (node identity) |
| `unresolvedConstsErrorL`, `Expr.hasStrLit`, `mentionsAnyConst [sorryAx]` | `pn_unres_code`, `pn_scan_go` | syntactic |
| `checkDefnVal`, `checkThmVal`, `checkOpaqueVal` | `pk_term_syn`, then `nm_check(c, ty, vl, kind)` | `nm_check` (14_cv.pk) |
| `natOpGuard`, `natOpDeps`, `natOpStoredOk`, `natOpEquations`, `certifyEqs` | `pg_natop_guard`, `pg_deps`, `pg_natop_stored`, `pg_natop_eqs`, `pg_certify` | `xe_defeq` |
| `checkByteOp` (`byteOpGuard`, `byteOpStoredOk`, `byteOpTowerOk`, `byteFieldOk`, `structTypeValued`, `byteOpEquations`) | `pg_byteop`, `pg_byte_tower`, `pg_field_ok`, `pg_type_valued` | `xe_defeq` |
| `checkDivModPin` (`divModEnvGuard`, `checkDivModPinLoop`, `divModPinGuard`, `checkTypePins`, `divModCertStmts`, `checkDivModCerts`) | `pg_divmod`, `pg_loop`, `pg_set`, `pg_divmod_stmts`, `pg_certs` | `xe_defeq` (type pins, value pin), `xe_infer` + `xe_defeq` (certificates) |
| `checkStrCertPin` (`strCertEnvGuard`, `strCertStmts`, `checkStrCerts`) | `pg_string`, `pg_str_env`, `pg_str_stmts` | as above |
| `checkOfListGate` (`ofListEnvOk`, `charTowerOk`, `ofListBytesEq`, `ofListCertStmts`, `charOfNatCertStmts`) | `pg_oflist`, `pg_char_tower`, `pg_oflist_stmts`, `pg_charofnat_stmts` | as above |
| `checkReducePin` (`reduceStoredOk`, `reduceElemOk`, `reducePinGuard`) | `pg_reduce` | `xe_defeq` |
| `Expr.substConst0`, `substConstAll` | `pg_k`, `pg_subst_go` | |
| `.axiomDecl` arm, `stdAxiomOk`, `matchesPin`, `trustCompilerOk`, `ofReduceAxOk` | `pk_axiom`, `px_std_ok`, `px_matches`, `px_trustc_ok`, `px_ofreduce_ok` | `xe_sort_of` in `rk_const_val`; the rest syntactic |
| `checkQuotRecord`, `quotPinHit`, `quotPinHitAt`, `quotLifted`, `quotStoredLifted`, `quotPredsOk`, `quotFormOk`, `quotAt` | `pq_record`, `pq_hit_at`, `pq_lifted`, `pq_stored_lifted` | syntactic (`xo_instlv` of the pin, node identity) |
| `strGateBefore`, `declStoresString` | `rk_decl_begin`, `pk_stores_string` | |
| `strGateAfter`, `strGateOk` | `rk_decl_end` | syntactic |
| `basisNamesOk`, `basisNameHit`, `reservedBasisNames`, `pinListOk`, `pinCopyOk`, `blockLinksOk`, `pinLinkOk` | `pk_basis_names`, `pn_reserved`, `pk_pin_copy`, `pk_links` | syntactic |
| `declOfF` (ExportC.lean): unsafe axiom / unsafe opaque / definition with safety other than safe decline before the value is looked up; unknown quot kind is a reject | `fe_r_axiom`, `fe_r_opaque`, `fe_r_def`, `fe_decl` | in both phases |

Verdict classes: reject = `E_FRONT`, `E_AX`, `E_NOT_PROP` or an engine code; decline =
`E_DECLINE`; `E_INTERNAL` only where con-leche has `.internal` (the identity test of
`checkReducePin`) and for a fault in the pin stream.

## Order and environments

* `pk_value`: `rk_decl_begin`; `checkConstantVal`'s syntactic tests; the value's syntactic
  tests are computed without throwing; if they fail, the type's judgement runs first
  (`xe_sort_of`, and for a theorem the proposition test) and then the value's error is thrown,
  because con-leche judges the type before it looks at the value. Otherwise `nm_check`.
* The gates run BEFORE the constant is stored. con-leche judges them in the environment before
  insertion with the constant replaced by its value, and its tests on the environment after
  insertion only read the new constant's own name, level parameters and type. So no second
  environment is needed.
* `sorryAx` is checked and NOT stored (before this slice it was stored). A later use is an
  unresolved constant and declines (`pn_unres_code`).
* The quotient kind comes from the record's `kind` field, not from the name.

## Literal rules

con-leche's `reduceNat` fires on names; its guards are the gates at the definitions plus
`constsResolve`. `reduce_nat` is unchanged. Two things make the name cells sound to use:
`fe_wintern` interns every watched name at start, so every cell is set before the first record,
and a definition at such a name is stored only after its gate passed. Not covered here: a
constructor or recursor of an inductive block at an operation's name (the inductive arm).

## The two pin streams

Both are lean4export text, read at start by `pin_load` with the ordinary line readers, each like an
input of its own before the real one (`aux_read`, `aux_end` in `src/73_rk_drive.pk`): their indices
start where an input's do, and the index maps are cleared after them, so no binding of theirs is
left when the input is read. Their records go to the pin tables; nothing is installed in the
environment.

* **The basis pins** (the pinned constants, the basis blocks, the two values of the compiler-trust
  constants) are program text: `src/53_basis.pk`, generated by `tools/gen_pins.py`. No file has to
  be trusted for them.
* **The Nat-operation pins** (`pins/pins.ndjson`) are a file. They are only proposals: what is used
  of them is checked by the gates.

The runtime maps the file into the last 64 MiB of the input's region (`map_aux` in `rt/ffi.c`): `NM_PINS`, else
`pins/pins.ndjson` in the working directory, else three path components above the executable.
A missing file prints a message and exits 3.

Sources (regenerate with `python3 tools/gen_basis.py && python3 tools/gen_pins.py`):

* `pins/natop.src.ndjson`: a verbatim copy of the released checker's `pins/pins.ndjson`
  (con-leche's `pins/*.json` re-encoded by its `scripts/gen_pin_records.py`). Five pin sets,
  newest first; opaque records `tc` (new set), `pin` (next of the eleven slots), `proof`, `tpin`.
* `pins/basis.src.ndjson`: written by `tools/gen_basis.py`, a transcription of con-leche
  `Basis/{Eq,Nat,Empty,False,Quot}.lean`, `StdAxioms.lean`, `TrustAxioms.lean`, `TrustPins.lean`.
  Four inductive records, 24 axiom records in the order of `PCV_*` (74_pin0.pk), two opaque
  records `val` (`reduceNatDeclPin`, `reduceBoolDeclPin`). The script compares its four blocks
  with con-leche's `pins/leanprover-lean4-v4.37.0.prelude.ndjson` up to renaming.

### Trusted and checked

* Trusted: the STATEMENTS of the gates. They are built in `74_pin4_gate.pk` from con-leche's
  definitions, not read from the stream. Also trusted: the basis and axiom pins (types of
  `propext`, `Classical.choice`, the quotient constants, the four basis blocks, the
  compiler-trust constants). They are a hand transcription; a wrong one makes a real export fail
  (init accepts) or, in the worst case, lets a different axiom type through. The four blocks are
  cross-checked against con-leche's prelude stream; the 24 `ConstantVal` pins are not
  cross-checked by a script.
* Checked: pinned VALUES are only compared with the input's by `xe_defeq`; type pins are compared
  with stored types by `xe_defeq`; certificate PROOFS are type-checked by the engine against the
  statements built here. A wrong value pin or proof can make a gate decline, never pass.

## Edits outside the slice's files

* `rt/ffi.c`: `map_aux` and its call in `main`.
* `fe/3rec.pkt` `fe_record`: `if FE_AUX != 0 return pa_record(p)`.
* `fe/3rec.pkt` `fe_init`: `fe_wintern()` after `fe_winit()`.
* `fe/3rec.pkt` `fe_r_ind` (inductive slice): `pb_block` + `rk_decl_begin` at the start,
  `rk_decl_end` before the return, in phase 3.
* `src/99_main.pk`: `pin_init()` after `xo_init()`.
* `src/71_rk_stub.pk` removed.
* Branch `pin` contains main's commit 582ca39 (bignum): the String certificates need
  arithmetic above 2^32.

## Phase 1

With `FE_PHASE = 1` the readers resolve name, type and level parameters, decline unsafe
records, reject an unknown quot kind and malformed lines, call `rk_note_name` / `rk_note_expr`
and return; nothing is checked or stored. Tested by forcing phase 1 in `main`.

## Results (2026-12-24, gcc build `build/full/nmc`)

* init-prelude, init (68,493), std (120,898), con-leche (46,386): accepted. The Flapjack build
  (`tools/full.sh build/full/nm`) builds and accepts init-prelude.
* init instructions: 19,531,498,486 at 582ca39, 19,608,322,949 with this slice (+0.39 %).
* `tests/pin_probe.py`: 42 mutants of init-prelude's records at reserved names, all with
  con-leche's verdict.
* 483 files against con-leche itself (run with `--jobs=1`): 82 differences, none in
  this slice.
  * 77 files accepted here, rejected by con-leche: the inductive arm.
  * `nat-in-prop-lit`, `nat-univ-poly-lit`: reject here, decline in con-leche. The decline is
    `litShapeOk` inside the inductive arm; `basisNamesOk` rejects after it.
  * `gf3-matrix-product`: decline here, accept in con-leche. `Nat.land` stands before `Nat.mul`
    in the file; con-leche's fold order hoists the operations (the driver).
  * `nat-pow-huge`: `E_CAP` here, reject in con-leche (engine; handled in main).
  * `bvar-index-overflow`: reject here; the con-leche binary printed no verdict.
* Against the released checker (`tests/oracle.sh`): 87 differences. The released checker is not
  con-leche on reject versus decline. It declines only at axiom records and rejects elsewhere:

| file | con-leche | released |
|---|---|---|
| tutorial/137_falseFromUnsafe, 138_falseFromPartial, bad-prelude/unsafe-nat-false, unsafe-string-false | decline: definition with safety "unsafe" / "partial" | reject |
| bad-prelude/nat-add-native, nat-lor-sampled | decline: nonstandard structural Nat operation | reject |
| bad-prelude/str-wrong-ctor-lit | decline: unsupported String environment | reject |
| bad-prelude/nat-in-prop-lit, nat-univ-poly-lit | decline: a declaration at a literal's name with another shape | reject |
| tutorial/011_nonTypeAxiom | reject: expected a sort | decline (it declines a non-pinned axiom before `checkConstantVal`) |
| bugs/bvar-index-overflow | no verdict | reject |

## Not done, not tested

* No input exercises `Lean.trustCompiler`, `Lean.ofReduceNat/Bool`, the `Lean.reduceNat/Bool`
  opaques (`pg_reduce`), a lifted `Quot` / `Quot.sound`, or `pinListOk` failing on a block with
  the pinned names; these paths are written but have never run to an accept.
* The String, `String.ofList` and `Char.ofNat` certificates pass on init and std (pin set of
  that toolchain); the four older pin sets are reached only through the loop's fall-through.
* The fold order (prelude first, operation hoist) is the driver's; the gates assume it.
* Nothing is accepted without a check in this slice.
