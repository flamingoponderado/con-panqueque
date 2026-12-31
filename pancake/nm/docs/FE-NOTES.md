# Front end notes (export ingest and record driver)

Unverified measurement prototype. Numbers are instructions (user mode, `pstat`), single runs.

## What was built

| File | Content |
|---|---|
| `fe/gen.py` | generator `fe/NAME.pkt -> src/50_fe_NAME.pk`: 8-byte literal compares (`@LIT`, `@CHK`, `@W`, `@N`), number parsers (`@NUM`, `@SKIPNUM`). Options `NUM=loop\|swar\|tree`, `LOOP=call`. Edit the `.pkt` files, never the generated `.pk`. |
| `fe/0defs.pkt` | regions inside FEB, cells `GLOB+0x1800..0x1B00`, statistics block |
| `fe/1node.pkt` | level-parameter sets, literal support (`G_NATLIT` ..), blobs (`blob_ptr`, `blob_mk`), `nd_mk(tag, a, b, c)` |
| `fe/2lines.pkt` | the line loop: names, levels, expression lines, JSON strings |
| `fe/3rec.pkt` | records: front door, `nm_check` call, trusted installs, watched names |
| `src/99_main.pk` | `main`: init, `fe_run`, `@stat`, `@verdict` |
| `src/90_stub.pk` | `nm_init` / `nm_check` stubs (front end alone; exclude from a full build) |
| `rt/ffi_fe.c` | options, messages, dump, exit statistics (M0 also had GMP bignums here; arithmetic is now `src/03_big.pk`) |
| `tests/` | `build.sh`, `run.sh`, `counts.sh`, `names.sh`, `dump.sh` + `refdump.py`, `verd.sh` + `one.sh`, `canon.py`, `special.py`, `synth.py` |

Build: `tests/build.sh stub` -> `build/fe/{nm,nmc}`; `tests/build.sh full` -> `build/fe-full/{nm,nmc}`.

Environment switches: `NM_KEEP_GOING=1` (continue after a failed record; verdict is still reject,
with the first failure), `NM_FE_NAMES=1` (print `NMFE begin <kind> <name>` per natively checked
record, `NMFE fail ...` per failure), `NM_FE_DUMP=file` (dump every installed constant).

## Design of the ingest

- One pass over the mapped input; a zero byte after the input ends the loop, so there are no end
  checks. Only canonical lean4export lines are read (sorted keys, no spaces); anything else is
  `E_PARSE`.
- Indices may come in any order and with gaps. `FE_XI`, `FE_NMX` and `FE_LVX` map an index to the store's
  number; 0 means that the index is not defined. The next index in order is the fast case; `fe_newix` handles
  the others for names and levels, and fills the gap below a new highest index with zeros
  (`FE_XI` is zero from the start). An index that is taken already is refused.
  A definition of an index beyond the tables is reported as "declined" (`big_index` in `rt/ffi.c`;
  tests: `make test`, `tests/big_index.py`).
- The line functions form a tail-call chain (`fe_line -> fe_app -> fe_line`); the hot path has no
  returning call.
- Numbers: 8 bytes loaded at once, digit count by a branch tree, value by three multiplications.
- Hash-consing: `node_hash` of the Rust prototype (two multiplications), open addressing in NHCB
  WITHOUT wrap-around (the second GiB of the region is slack). The engine must create nodes with
  `nd_mk`, not probe NHCB itself.
- Per node: mask, flags, range, and a u16 level-parameter set (interned sets, unions cached).
- Names: 16-byte records pointing into the input; cinfo is indexed by the canonical name id. Pinned
  and special names are recognised when their name line is read ("watch" table).
- Input pages already read are given back to the system every 64 MiB.

## What is trusted

Natively checked (front-door checks 1, 3, 4, 5, 6, 9 of the Rust `plain`, then `nm_check`): theorem,
safe definition, non-unsafe opaque, unless the name is special. Everything below is installed
without any check:

- axioms; unsafe / partial definitions and opaques; definitions at special names;
- inductive blocks: types, constructors, recursors, their rules and all numbers in them
  (`numParams`, `numIndices`, `numFields`, `numMotives`, `numMinors`, `nfields`, `k`), and the export
  flags `isRec` and `hasEta` (the Rust prototype derives these two; we read them);
- quot records;
- GMP arithmetic behind `@big`;
- the list of special names.

### Derivation rules as implemented

- def: rank abbrev -> 2^64-1, opaque -> 0, regular h -> h+1 with `CF_REGULAR`; thm: `K_THM`, value
  0; opaque: `K_AX`, value 0; axiom: `K_AX`.
- every constant: lps (`ll_mk` name list), Pi arity, residual sort (`NONE32` if the telescope does not
  end in a Sort).
- type: `K_IND`, `CNPARAMS`, `CNIDX`, constructor list; `CF_ETA` iff one constructor, no indices,
  `!isRec`, `hasEta`; `CF_NEVERZ` iff the telescope ends in `Sort l` with `lv_never_zero(l)`;
  `CF_TBL` iff one constructor, no indices, the constructor belongs to this type and its type has
  numParams + numFields Pis: bodies = field types with earlier fields replaced by projections of
  `bvar 0`.
- constructor: `K_CTOR`, `CCNP`, `CCNF`, `CINDUCT`.
- recursor: `K_REC`, `CRP` = params + motives + minors, `CMI` = `CRP` + indices, `CF_ISK` from `k`;
  per rule: constructor, nfields, body = rhs under `CRP` + nfields lambdas (0 if fewer). If the
  major premise's head constant is not a type of the block (nested): fire 1, `RLVLS` = that
  constant's level list, pins = its leading arguments with the index variables dropped.
- quot records, by name: `Quot` `K_IND` (no parameters, indices, constructors, flags); `Quot.mk`
  `K_CTOR` (2 parameters, 1 field); `Quot.lift` / `Quot.ind` `K_REC` with `CMI = CRP` = 5 / 4 and
  one rule (`Quot.mk`, 1 field, body `bvar 2 (bvar 0)` / `bvar 1 (bvar 0)`, fire 2, levels
  `[param u]`, u the first level parameter); any other name `K_AX`.
- `G_NATLIT` / `G_BYTELIT` / `G_STRLIT`: set once the support constants are installed with the
  expected kinds.

All of this is compared with an independent derivation in Python (`tests/dump.sh`).

### Special names

22 names, not natively checked: `Nat.{add,sub,mul,pow,beq,ble,div,mod,gcd,land,lor,xor,shiftLeft,
shiftRight,pred}`, `String.ofList`, `ByteArray.size`, `ByteArray.getAsNat!`, `UInt8.ofNat`,
`List.utf8Encode`, `Char.ofNat`, `eagerReduce`. Source: empirical. `tests/special.py` takes every
thm / def / opaque record of an export that the Rust prototype does not announce with
`NMFE begin`; the result is the same set on init, std, cslib and mathlib. The Rust prototype's own
list is longer (Eq, propext, Quot.sound, Classical.choice, ...), but those names are never thm /
def / opaque records in real exports; a hand-made export declaring one of them as a definition
would be checked natively here and not by Rust.

## Counts against the Rust prototype

`tests/counts.sh`. Identical on all four inputs:

| | lines | names | levels | exprs | psets | native | other |
|---|---|---|---|---|---|---|---|
| init | 7368427 | 340767 | 596 | 6958570 | 238 | 67845 | 648 |
| std | 12522321 | 657646 | 4529 | 11739247 | 4477 | 119776 | 1122 |
| cslib | 48102808 | 2726787 | 13253 | 44886597 | 5521 | 471335 | 4835 |
| mathlib | 118667316 | 4762517 | 52445 | 113031998 | 26695 | 812783 | 7572 |

Nodes made are not comparable by construction: the export has no structural duplicates (Rust
parse-only makes exactly `exprs` nodes); our count is `exprs` minus the lines that hit a node
derived earlier for a trusted install (mathlib 113004341, 27657 hits); Rust's full run has its own
runtime nodes (113007124).

Further checks, all without difference:

- `tests/names.sh`: the sequence of natively checked records (kind, name, order) equals the Rust
  prototype's on init (67845), std (119776), cslib (471335), mathlib (812783).
- `tests/dump.sh`: every installed constant equals the Python reference on init-prelude (2296
  constants), init (69956; 493 projection tables, 612 nested rules), std (123818; 859; 996). The
  quotient installs were compared on init-prelude only, after the last change.

## Verdicts on the 483 arena files

`tests/verd.sh` (Rust: 254 accept, 92 reject at a natively checked record, 95 reject at a trusted
record kind, 40 reject at parse, 2 handed to its stock pipeline).

| build | ok-accept | ok-reject | nc-accept | nc-reject | MISS | FALSE-REJECT |
|---|---|---|---|---|---|---|
| stub engine | 254 | 7 | 108 | 29 | 85 | 0 |
| full engine (first state, 24 Dec) | 250 | 88 | 101 | 36 | 4 | 4 |
| full engine (delivered) | 254 | 92 | 101 | 36 | 0 | 0 |

ok = comparable and equal; nc = not comparable (Rust rejects where we trust, or at parse); MISS =
Rust rejects at a natively checked record and we accept. With the stub every MISS is expected (the
stub accepts every value); the 7 ok-reject are front-door rejections (undeclared universe, loose
bound variable, undeclared constant, duplicate name). With the first engine state the 8 differences (all removed since)
were in the engine, not the front end: MISS `058_pNoProjFst`, `064_impAndLeft`, `089_projProp1`,
`091_projProp3`; FALSE-REJECT `nat-shift-huge`, `nat-pow-base-zero-one` (code 10, the engine's
exponent cap in `src/12_red.pk` fires before `@big` is asked), `123_levelImaxSuccSelfMaxOne`,
`124_levelBasPair` (code 12).

## Instructions, ingest only (stub engine)

Whole run, G instructions. Rust = `NM_FE_PARSEONLY=1` (its in-process counters are unavailable).

| | Pancake (Flapjack) | C route (gcc -O2) | Rust | Pancake / Rust |
|---|---|---|---|---|
| init | 2.367 | 1.793 | 4.052 | 0.58 |
| std | 4.151 | 3.135 | 6.948 | 0.60 |
| cslib | 16.099 | 11.906 | 27.209 | 0.59 |
| mathlib | 39.379 | 28.943 | 64.690 | 0.61 |

Mathlib split (Pancake / C): ingest 37.81 / 27.88, front door 1.38 / 0.92 (includes reading the
record lines), trusted installs 0.13 / 0.10.

VmHWM, GiB (Pancake / Rust parse-only / Rust full run): init 1.30 / 1.45 / 1.82, std 1.47 / 1.60 /
1.90, cslib 2.73 / 2.75 / 3.23, mathlib 4.96 / 4.71 / 5.81.

### Where the instructions go

Per line, from synthetic exports of one line kind (`tests/synth.py`, 2 M lines, 7-digit indices):

| line kind | share of lines (mathlib) | Pancake | C route | Rust |
|---|---|---|---|---|
| app | 75% | 288 | 217 | 416 |
| lam | 10% | 332 | 284 | 507 |
| forallE | 7% | 345 | 278 | 457 |
| name | 5% | 507 | 367 | 2748 |

Mathlib average: 319 per line (Pancake). Inside an app line, read off the disassembly (estimates,
not measured separately): three numbers about 40 each, literal compares about 20, hash and probe
about 35, node / mask / flags / range write about 60, level-parameter set about 12, frame about 7
(`mul` clobbers the register Flapjack keeps the return address in, so `fe_app` has a frame).

### Source forms tried (init, ingest, G)

| form | Pancake | C route |
|---|---|---|
| numbers: byte loop | 3.246 | 2.094 |
| numbers: 8 bytes at once, digit count by trailing-zero arithmetic | 2.462 | 1.867 |
| numbers: 8 bytes at once, digit count by branch tree (kept) | 2.264 | 1.724 |
| line loop: `while` calling `fe_line`, each line function returns | 2.316 | 1.864 |
| line loop: tail-call chain (kept) | 2.264 | 1.724 |

Giving input pages back lowers VmHWM on init from 1.70 to 1.37 GB at no measurable instruction
cost. Not implemented: predicting `fn == ie - 1` / `arg == ie - 1` by comparing text with the
previous line (holds for 50% / 30% of app lines; estimated gain 5%).

## Differences from the Rust prototype

- Only canonical lines are accepted. 65 of the 483 arena files have lines with another key order or
  with spaces (`tests/canon.py`); `tests/one.sh` rewrites such lines before running us and marks the
  result "(canonicalised)". This rewriting is test harness, not checker.
- Level-parameter sets: more than 65533 distinct sets is `E_CAP` (Rust degrades to a slow path).
- Front-door check 9 (value) runs before `nm_check`, not after the type checks.
- A second record at an installed name is `E_FRONT` for trusted kinds too.
- `natVal` with leading zeros is accepted; lone surrogates in strings are rejected (`E_PARSE`);
  numeric name components and indices are limited to 14 digits.
- `byteArrayVal` is read as a JSON string of hex digits.
- `@big`: result tag 3 = refused (bad operand, or a pow / shiftLeft result above 2^27 bits). This is
  an addition to the FFI contract.
- Fixed capacities (`E_CAP`): 2^27 nodes, 2^25 rules, the regions in `fe/0defs.pkt`.
- In keep-going mode a failed record is not installed, so records using it fail the front door
  (code 14), as in Rust.

## Not tested

- `@big` operations 0..15: no caller in the stub build; only `@bigparse` is exercised (61 calls on
  init).
- `E_CAP` paths, the saturated-range path of `fe_xrng`, exports above 2^27 nodes.
- Reject paths are exercised only by the arena files (below), not systematically per error site.
- The reference dump was compared on init-prelude, init and std, not on cslib or mathlib.
