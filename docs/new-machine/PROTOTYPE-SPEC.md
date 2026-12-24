# nm prototype: report and specification (round 6)

This file has these parts.

- Part A: round-6 results (alignment with the soundness proof: `subst` without reduction below
  a head, audit of every reduction site, placement of `V_LAMTY`, identity tests; memory).
- Part A5: round-5 results (engine changes that closed the gap to leap). History.
- Part A4: round-4 results (soundness verdicts and fixes, differential testing, native rejection),
  followed by the round-3 results as A.7. History; its performance figures are superseded.
- Part B: specification of the front end and record driver (`nm/fe.rs`, switch `NM_FE=1`).
- Part C: specification of the engine as built (data layouts, tables, pseudo-code, proof obligations).
  Its text is updated to the code of round 6 (changed in round 6: C 0.1, 1.4, 1.7, 3.3, 3.4, 3.9
  `pi_cod` / `subst`, 3.11 `conv_t`, PO-18); the list of suspected soundness issues in C 4.1 is
  the round-3 list, with the round-4 verdicts in A4 A.2.
- Part D: the reports of rounds 1 and 2, unchanged (history, ablations, leap comparison). Where
  Part D disagrees with Parts A to C, Parts A to C are current.

Code: worktree `con-ron-fe` (branch `proto-nm-r6`, local only). Measured binary:
`bin/con-ron-g10`. Everything is unverified Rust.

# Part A. Round 6 results (alignment with the soundness proof; memory)

Code: worktree `con-ron-fe`, branch `proto-nm-r6` (from `proto-nm-r5`), commit 85a655e8, local only. Measured
binary: `bin/con-ron-g10` (run with `NM_FE=1`). Scripts and raw outputs: `r6/` (`m.sh TAG INPUT
[ENV..]`, `out-INPUT-TAG*.txt`, `g2-runs.log`, `g9-runs.log`), `res/r6-*.txt` (verdicts),
`fuzz/r6-*.log`. Everything is unverified Rust. Part C describes the code of this round.

## A.1 Results (instructions in G, `pstat`, one thread; RSS in MB)

| input | leap | round 6 (`NM_FE=1`) | ratio to leap | round 5 |
|---|---|---|---|---|
| init | 47.1 / 339 | 33.7 / 929 | 0.72 | 33.7 / 957 |
| std | 74.6 / 483 | 57.7 / 880 | 0.77 | 57.6 / 921 |
| con-leche | rejected by leap (format) | 72.4 / 1007 | - | 72.2 / 1040 |
| cslib | 235.5 / 1555 | 206.9 / 2232 | 0.88 | 206.2 / 2472 |
| mathlib | 621.6 / 3291 | 565.6 / 4373 | 0.91 | 562.6 / 5154 |

All five accepted with the expected declaration counts (68,493 / 120,898 / 46,386 / 476,170 /
820,355). Speed is unchanged within 0.5 % (the proof-motivated change is free; 0.4 % on mathlib
is paid for memory, A.5). Memory on mathlib went from 5.15 GB to 4.37 GB. The 4 GB target is
NOT reached; A.5 says what is left and what it would cost.

| tag | change | init | cslib | mathlib G / MB |
|---|---|---|---|---|
| f10 | round 5 | 33.69 | 206.2 | 562.6 / 5154 |
| g2 | `subst` variant A (default), variant B and the round-5 rule behind `NM_SUBST` | 33.67 | 206.1 | 562.2 / 5096 |
| g4 | `V_LAMTY` kept out of the union-find (`NM_LTX=1`) | 33.71 | | |
| g8 | 32-bit mask words with a side table for wide masks | 33.70 | 206.4 / 2230 | 563.1 / 4643 (g9, `NM_LVF=0`) |
| g10 (final) | level-instantiation memos dropped at a flush once they pass 2^20 slots (`NM_LVF`, `NM_LVFBITS`) | 33.70 | 206.9 / 2232 | 565.6 / 4373 |

## A.2 Task 1: no reduction below a head

The finding (PROOF-ARCH 7.1, 8.1): the round-5 `subst` rebuilt every spine whose head was the
replaced variable with `apply_all`, so substituting a lambda for `x` in `f (x a)` beta-reduced
`x a` inside an argument. The model justifies beta only at a redex that is being reduced at the
head.

Both candidate rules of PROOF-ARCH 8.1 are implemented behind `NM_SUBST` and measured.

| | init | std | cslib | mathlib G / MB | 483-file verdicts |
|---|---|---|---|---|---|
| round-5 rule (`NM_SUBST=1`) | 33.67 | 57.6 | 206.2 | 562.6 / 5154 | identical |
| variant A, raw spine (`NM_SUBST=2`, DEFAULT) | 33.67 | 57.55 | 206.09 | 562.2 / 5096 | identical |
| variant B, no `subst` (`NM_SUBST=0`) | 36.56 (+8.6 %) | 61.09 (+6.2 %) | 209.33 (+1.6 %) | 566.6 / 5199 (+0.8 %) | ONE DIFFERENCE |

- Variant A costs nothing (substitutions are rare: 0.6 M calls touching 0.9 M values on
  mathlib; raw spines alive when a region is dropped, summed over the run: 12 on init, 13 to 93 on std / con-leche / cslib, 266 on mathlib).
- Variant B is slower (one inference of the lambda body per distinct argument, and the type
  it returns for a bound-variable body is the argument's inferred type, not the domain, so
  later comparisons see different values) and it is INCOMPLETE in practice:
  `good/perf/beta-ladder.ndjson` (accepted by stock and by variant A) dies with an 11 GB
  allocation under B. All five large inputs are accepted under B.
- Adopted: A. The exact rule is in C 3.9 ("The exact rule of round 6"), the value form in
  C 1.7, the forcing in C 3.4 (`core_step`), the obligation in PO-18. In short: below the root
  of the instantiated type, `go(APP(h; as)) = mk_app(go(h), go(as))` with NO reduction (a
  `V_APP` whose head is a `V_LAM`/`V_THUNK`, hash-consed like any spine, extended if `go(h)` is
  a spine); readback = application of the readbacks; forced only by `core_step` when the value
  is itself being weak-head reduced; at the root, `apply_all` as before.
- Difference from the wording of 8.1: raw spines are not built by `subst` only. `mk_app` on a
  raw spine extends it, so the strict branch of `eval` (head variable bound to a raw spine)
  and `apply_all` (function value is a raw spine, or beta returned one with arguments left)
  also produce raw spines. None of these reduce; the extended spine is forced by the next
  `core_step` when it is at a head. Excluding raw spines from the strict test would cost one
  more load in the hottest path of `eval` for no benefit.
- This also replaces the round-4 completeness fix ("`subst` calls `apply` unconditionally"):
  a thunk-headed spine is no longer stuck, because `core_step` forces it.

Audit: every place where a reduction step (beta, zeta, delta, iota, projection, literal
arithmetic, forcing a thunk) can happen, and whether it can happen below a head.

| place | what happens | verdict |
|---|---|---|
| `subst` (round 5) | `apply_all` at every rebuilt spine | WAS a reduction in argument position; fixed (variant A) |
| `subst` (round 6) at the root | `apply_all(go(h), args)`: forces a thunk head, beta | head of a type: allowed |
| `eval`, strict branch (`NM_STRICT=1`) | builds `mk_app(head value, argument values)`; head is a constant, a projection value, or a frame value that is not `V_LAM`/`V_THUNK` | no reduction (`apply_all` falls through to `mk_app`); a raw-spine head is extended, not forced |
| `eval` with `NM_STRICT=2` | forces every application node in `eval` | REDUCES in argument position. Non-default diagnostic switch; must not be ported, should be deleted |
| `eval` of `N_PROJ`, `N_LET`, `N_LAM`, `N_PI`, leaves; leaf cache `lc`; `cval` | closures, thunks, projection values over the evaluated subject | no reduction |
| `eval_n`, `fr_make_n`, telescope walk in `infer_app`, `tel_apply` | instantiate a Pi telescope by building one frame; the result is `eval` of the codomain node | no reduction (same values as the step rule) |
| `pi_cod(V_PI)`, `pi_dom`, `fresh` | `eval` of a node; variable types are `pi_dom` results (never reduced values) | no reduction |
| `infer`, `infer_val`, `infer_val_full` | reduce only the TYPE of a function / subject / sort at its head (`ensure_pi`, `ensure_sort`, `whnf(tp)` in `infer_proj`); `N_LET` binds the evaluated value (a thunk) | head of a type only |
| `apply_all` multi-binder beta (`NM_MBETA`) | j beta steps at once | callers: `force_app` from `core_step`, `reapply` from `core_step` / `unfold` / `whnf_core`, `iota` (rule body applied to the remaining arguments), `subst` root: all heads. From `force_app` in the strict `eval` branch it cannot fire |
| `apply` | forces a thunk function, beta | callers `try_seta` (b is in whnf-core form and not a lambda: never fires), `try_receta` (`g` is a conversion side: head) |
| `core_step`, `whnf_core`, `whnf`, `unfold` (+ `red`, `Val.unf`), `iota`, `reduce_nat`, `reduce_proj_core` | the reduction rules | applied to the value under reduction only. Inside they reduce: the recursor major (`prepare_major`, `peek_ctor`), a projection subject, literal operands, the major's type (K, structure eta): the scrutinee positions |
| memos `vm.wcc`, `vm.w`, `red` | reduct of a value, read only by the functions above | a value is never REPLACED by its reduct inside another value, frame or spine (no in-place update); union-find parents are used for equality tests only |
| `NM_UF=2` | unions a value with its reduct | non-default; equality only, no replacement |
| `major_to_ctor`, `lit_to_ctor`, `try_seta`, `try_receta`, `try_eta`, `list_of`, `str_lit_of_list` | fabricate spines (`mk_app`) and projection values | no reduction; `prefix`-style rebuilding only |
| conversion (`conv_t`, `lazy_delta`, `args_conv`, `conv_pi`, `conv_lam`, `same_closure`) | reduces each side at its head; arguments, binder bodies and frame entries are compared by recursive conversion (which reduces THEM at their heads), never rewritten | allowed |
| `infer_proj` | field type = table body under a frame of the arguments of the whnf of the subject's type | head of a type, then `eval` |
| front end (`fe.rs`), `hook.rs` | no value operations besides `infer` / `eval` / `conv_t` at the roots | none |

So after this round the only reduction below a head in the tree is behind `NM_STRICT=2`
(and the measurement switch `NM_SUBST=1`).

## A.3 Task 2: where a `V_LAMTY` can sit

Checked in the code and by a run-time scan (`NM_CHECK=1`: at every flush and at the end, every
frame, far cell, spine, variable, projection value and union-find link of the region is
inspected). Result on init, std, con-leche, cslib and mathlib: `V_LAMTY` in a frame 0, far cell
0, spine head 0, spine argument 0, variable type 0, projection subject 0.

- Why: `eval` never returns a `V_LAMTY`; frames, spines, variable types and projection subjects
  are filled only with `eval` results, fresh variables, and values taken from frames and
  spines. A `V_LAMTY` comes only from `infer(N_LAM)`, `infer_val(V_LAM)`, `infer_val_full` and
  from `subst` applied to a type that is one (`go` keeps the tag).
- Union-find: in round 5 YES (`conv_ty` carries UP, so two closed function types that compared
  equal were united; 68,182 links on init). Changed: `conv_t` never unites when either side is
  a `V_LAMTY` (`NM_LTX=1`, default). Cost: init 33.71 against 33.69 (+0.05 %).
- Memo keys: a `V_LAMTY` id is still (a) the key of its own `VMemo` slots (`wcc` = domain,
  `w` = codomain at the canonical variable, `ty` = its sort) and flags, (b) a VALUE in `tyt`
  and `vm.ty` (the type of a lambda), (c) a member of a key pair of `pos` / `neg` (verdicts of
  `conv_t` on types), (d) an entry of the value intern table. (c) can be removed as well
  (`NM_LTX=2`): init 33.88 (+0.6 %), not adopted, because a pair cache over type values is no
  harder to state than one over values. `spf`, `guard_ok`, `org`, `red`, `ev` never see one.
- `same_closure` never applies to a `V_LAMTY` (round 4). `fast_class(V_LAMTY) = 2`.
- A `V_LAMTY` can be INSIDE nothing, but its frame holds ordinary values, and `subst` maps
  `V_LAMTY(n, fr)` to `V_LAMTY(n, fr')`.

## A.4 Task 3: where control flow depends on identity of value ids

Values are hash-consed, so "same id" is "same value term" (same tag and fields; frames and
far cells are hash-consed too; nodes are NOT, a node id is a position in the store).
Fast paths (identity implies the answer the slow path would give) are marked F; the others
change what is computed.

| place | test | role |
|---|---|---|
| `whnf` | `e1 != cur` after `whnf_core(cur, false)` | "whnf-core made progress"; otherwise try `reduce_nat`, then `unfold` |
| `core_step`, spine with projection head | `hp != head` | the projection head reduced; otherwise stuck |
| `whnf_core_run`, `whnf` | `vm.wcc == v`, `vm.w == v` written for a stuck value | memo of "stuck" (read as the equation v = v) |
| `lazy_delta` S3 | `a2 != a or b2 != b` after full whnf-core | restart `conv_t` on the reducts; otherwise go on to the stuck rules |
| `one_sided` | `s2 != s` | the projection-headed side made progress |
| `conv_main` step 3 | `(a1 != a or b1 != b) and uf_eq(a1, b1)` | F |
| `conv_t` steps 1, 2 | `a == b`, `find(a) == find(b)` | F for identity; union-find classes are state |
| `lazy_delta` L4 | two literals of the same kind reaching it are different ids | answers `false` (distinct ids = distinct literals: needs literal interning to be complete) |
| `lazy_delta` S4 | `ha == hb` (head values) | the ONLY way two variable-headed spines (or spines with any head other than constant / projection) get their arguments compared; a variable is the id of `(level, type id)` |
| `args_conv`, `args_conv_fwd` | `p != q` per argument; `x == y` | F |
| `same_closure` | equal node id; equal frame instance, mask, far-cell id, count; entries `uf_eq` | node identity is position identity; far lists are compared by id only |
| `check_arg` | `ta != d` | F |
| `pi_cod(V_LAMTY)` | `x == xc or x == 0` | return the memoised type; otherwise substitute |
| `subst`, `go` | `v == xc` | an occurrence of the variable is exactly the value id `xc`; a variable at a level above `l` with another id is an internal error |
| `fresh` | interned on `(level, type id)` | two binders opened at the same depth over identical domain ids get the SAME variable; convertible but non-identical domains get different ones. `tyt` and `vm[lamty].w` rely on the canonical variable being recomputed to the same id |
| memo keys | `ev`, `tyt`, `frc`, `lc` (frame id, node id), `vm.*`, `red`, `org` (value id), `pos` / `neg` / `spf` (id pair), `guard_ok` (id of the head constant value, field) | a hit replaces the computation; `neg` and `spf` hits answer "no" without computing |
| `eval`, strict branch | `org[v] == 0` | first origin wins; `same_closure` on spines uses it |
| `union` | `ra < rb` | which root survives; no semantic effect |
| `mk_app` | `off + n0 == |sp|` | representation only (in-place extension) |
| `fr_make` | `m == mask(src)` | returns the same frame; representation only |
| levels | `lv_eq`: `a == b` F; level lists `x == y` F; `try_seta` / `major_to_ctor`: `lps(ctor) == lps(t)` as list ids (interned, so structural) | |
| dummy id 0 | `x == 0` / `va == 0` for "argument not evaluated", `v == 0` absent binding | sentinel, not a value |

## A.5 Task 4: memory

Mathlib, peak RSS, before (round 5, 5.15 to 5.2 GB) and after (4.37 GB). "Touched" is what the
arrays actually use; capacities are larger but untouched pages are not resident.

| part | round 5 | round 6 |
|---|---|---|
| nodes, 115.1 M of 16 bytes | 1842 MB | 1842 MB |
| masks | 921 MB (8 bytes per node) | 491 MB (4 bytes per node + 3.79 M wide masks) |
| `nps` (level-parameter set id per node, 2 bytes) | 230 MB | 230 MB |
| `CInfo` (838,926 constants of 136 bytes + their vectors) | 136 MB + | 136 MB + |
| levels, level lists, instances, `linst_memo`, `lsinst_memo` | 340 MB | 108 MB |
| front-end index tables | 86 MB | 86 MB |
| engine region at its peak (values 80, `sp` 32, `vt` 32, frames 84, `ft` 32, `ev` 128, `tyt` 64, pair caches 34, `org` + `red` 27, small caches 7) | 520 MB | 520 MB |
| not itemised: con-ron's name store (4.76 M names), hash maps of the persistent tables (`lv_map`, `ll_map`, `cmap`, `inst_map`, `lveq_memo`, level trees), old-path environment (7,572 records, 1.4 M converted expression nodes), allocator | about 1.1 GB | about 0.96 GB |
| total (RSS) | 5.15 to 5.2 GB | 4.37 GB |

With `NM_FE_PARSEONLY=1` (ingest only, round-5 layout) the RSS is already 3.84 GB: 2.99 GB of
node arrays, 0.2 GB of constants and index tables, 0.64 GB of con-ron's name store and reader.

Adopted:

1. Masks in 32-bit words (C 1.4): a mask below 2^31 is stored inline, others (7 % of the nodes
   have a free index above 31) in a side array of 64-bit words; a wide mask equal to a child's
   shares the child's entry (3.79 M entries for 8.1 M such nodes). mathlib 5096 to 4643 MB at
   563.1 G against 562.2 G (+0.15 %); cslib 2436 to 2230 MB, 206.37 against 206.38 G.
2. `linst_memo` / `lsinst_memo` become region tables with an adaptive rule: at a flush each is
   dropped (and its memory returned) if it has grown past 2^20 slots (`NM_LVF=1`,
   `NM_LVFBITS=20`). Results are interned levels and lists, so a dropped entry is recomputed
   to the same id. mathlib 4643 to 4373 MB at 565.6 G (+0.44 %); cslib +0.27 %. THIS COSTS
   SPEED; `NM_LVF=0` gives 563.1 G / 4643 MB. Dropping them at every flush (first attempt)
   cost +0.8 % on mathlib for 4397 MB, so the adaptive rule is both cheaper and smaller.

Measured and not adopted:

- Flush threshold 1 M values instead of 2 M (`NM_FLUSH=1000000`): mathlib 571.8 G / 4453 MB
  against 563.1 / 4643 (with `NM_LVF=0`): 190 MB for +1.5 %. The region is 0.5 GB per worker;
  for several workers this is the switch to turn, and it is linear.

Not done, with the expected gain:

- con-ron's name store (0.6 GB at ingest). The native path needs names only as keys
  (constant id by export name index exists already: `ncid`), for the pins, and for the
  7,572 old-path records and what they reference. An own table (parent, component, 12 bytes +
  string bytes) with con-ron names made on demand should save about 0.5 GB. It is front-end
  surgery (`fe.rs`, written by another agent) and was not attempted.
- `nps` (230 MB) is read only at declaration roots but is computed bottom-up through every
  node; dropping it needs a per-declaration walk with marks or a set id folded into the node.
- `Tab64` slots are 16 bytes for 12 of payload (key u64 + value u32): split arrays would save
  a quarter of `ev`, `tyt`, `pos`, `neg` (about 60 MB at the peak).
- The persistent level store grows during checking (1.73 M levels on mathlib, 52 k of them
  from the file): levels made by instantiation could live in the region, but values and
  persistent memos refer to level ids, so this is a design change.

With the name store replaced and the flush threshold at 1 M the estimate is 3.7 GB; as
measured today it is 4.37 GB (4.2 GB with `NM_FLUSH=1000000`, at +1.5 %).

For several workers: the node arrays, masks, constants and names (3.3 GB now) are read-only
after ingest of a prefix and could be shared; per worker the cost is the region (0.5 GB at the
2 M threshold) plus level tables.

## A.6 Checks after the adopted changes

| binary | 483-file verdicts vs stock (`r4v.sh`) | fuzz (`fuzz.py`, seeds x attempts) | inputs accepted |
|---|---|---|---|
| g6 (variant A, `NM_LTX=1`) | identical | 81, 82 x 1500: 1,795 mutants (257 accepted by both, 1,538 rejected by both), 0 differences | init |
| g6 with `NM_SUBST=0` (variant B) | ONE difference: `good/perf/beta-ladder.ndjson` aborts (allocation of 11 GB) | - | all five (g2) |
| g10 (final) | identical | 91, 92, 93 x 1500: 2,580 mutants (410 / 2,170), 0 differences | all five |

"Identical" as in round 5: same verdict on all 483 files; the diff against stock output has
the same two lines (message text on `bad/bad-prelude/nat-zero-ctors-lit.ndjson`).

## A.7 Not done in this round

- Task 5 (fixed per-record cost; conversion strategy against leap's): not started.
- The name store (A.5).
- `NM_STRICT=2` and `NM_SUBST=1` are still in the tree as switches; both reduce below a head
  and must not be ported.
- Variant A's rule is checked by the verdict suite, the fuzz runs and the five inputs, not
  proved. The `NM_CHECK` scan was run on the five inputs, not on the verdict suite.
- RSS figures vary by about 50 MB between identical runs (cslib: 2230, 2281, 2232).

# Part A5. Round 5 results (engine gap to leap closed; history, its performance and memory figures are superseded)

Code: worktree `con-ron-fe`, branch `proto-nm-r5` (from `proto-nm-r4`), commits ba357f66,
c8481460, d4ccc79f, local only. Measured binary: `bin/con-ron-f10` (run with `NM_FE=1`).
Scripts and raw outputs: `r5/` (`m.sh TAG INPUT [ENV..]` = instructions and RSS, `cg.sh` =
callgrind on init, `out-INPUT-TAG*.txt`, `leap-*.txt`, `decl-mathlib-f8s.txt`), `res/r5-*.txt`
(verdicts), `fuzz/r5-*.log`. Everything is unverified Rust. No soundness rule of round 4 was
changed or weakened; the changes are representation and bookkeeping (C 3.2, 3.3, 3.9; PO-34 to
PO-38).

## A.1 Results (instructions in G, `pstat`, one thread; RSS in MB)

| input | leap | prototype round 5 (`NM_FE=1`) | ratio to leap | round 4 | stock con-ron |
|---|---|---|---|---|---|
| init | 47.1 / 339 | 33.7 / 957 | 0.72 | 52.7 / 887 | 194.2 / 400 |
| std | 74.6 / 483 | 57.6 / 921 | 0.77 | 86.6 / 944 | 307.6 / 628 |
| con-leche | rejected by leap (format) | 72.2 / 1040 | - | 107.2 / 852 | 291.7 / 665 |
| cslib | 235.5 / 1555 | 206.2 / 2472 | 0.88 | 311.4 / 2378 | 1167.9 / 2373 |
| mathlib | 621.6 / 3291 | 562.6 / 5154 | 0.91 | 858.9 / 5309 | 3499.2 / 4509 |

All five accepted with the expected declaration counts (68,493 / 120,898 / 46,386 / 476,170 /
820,355). The target (leap's 621.6 G on mathlib) is reached: 562.6 G, 9.5 % below leap, 34 %
below round 4. Memory is NOT at leap's level: 5.15 GB against 3.29 GB (within the 6 GB bound).

## A.2 Changes, in the order adopted, each measured

Representation changes cannot be switched at run time; they are measured binary against binary
(`bin/con-ron-<tag>`, each built from the previous one plus the change). The three changes with
a run-time switch are also measured by switching them off in the final engine.

| tag | change | init | cslib | mathlib |
|---|---|---|---|---|
| e3 | round 4 | 52.65 | 311.4 | 858.9 |
| f1 | event counters compiled out (`NM_BUILD_STATS`), growth check of the hash tables inlined with a cold grow path | 48.44 | | |
| f2 | frames built in place at the end of `fw` and committed on a miss (no buffer, one pass); cheaper frame-cache hash; slimmer `intern` (two multiplies, unchecked probe, cold path for a new value); application nodes carry the head node of their spine (no walk in the strict test) | 44.06 | | |
| f3 | multi-binder beta (`NM_MBETA`); telescope walk in `infer_app` / `tel_apply` (`NM_TEL`); constant types through the value memo | 38.31 | 237.2 | |
| f4 | inline fast paths for `eval` (variable, plain constant), `fr_make` (same frame), table probes; popcount gather in frame construction | 37.04 | 227.5 | |
| f5 | N-ary application spines (argument pool `sp`) | 35.07 | 213.5 | 584.2 |
| f8 | leaf cache `lc` (`NM_LC`) for sort nodes and constants with level arguments; `cval` inlined | 33.67 | 206.2 | 564.5 |
| f10 | overflow guard in `fr_make_n`; big-literal table hashed with a multiplicative hash, operands borrowed instead of copied | 33.69 | 206.2 | 562.6 |

Switch ablations on the final engine (cslib, f8): `NM_TEL=0` 219.2 (+6.3 %), `NM_MBETA=0` 215.1
(+4.3 %), `NM_LC=0` 213.9 (+3.7 %). On init at f3: `NM_TEL=0` 40.56, `NM_MBETA=0` 40.95 against
38.31.

What each change removes, from callgrind on init (exact instruction counts):

- e3 spent 112 instructions per `intern` call plus 21 for the growth check, 25 % of the run in
  frame construction, 19 % in interning, 10.6 % in `eval` itself. Counter increments and the
  out-of-line growth check together were 8 % of the run (e3 to f1).
- Multi-binder beta: `(λx1..xj. b) a1..aj` costs one frame and one evaluation instead of `j`
  closures, `j` frames and `j` evaluations. Betas on mathlib: 85.6 M steps (leap counts 251.9 M
  single steps).
- Telescope walk: checking `f a1..ak` against `Π x1..xk. T` creates no `V_PI` value and no
  frame per argument; only compound domains (when checking) and the result are evaluated.
- N-ary spines: one value and one intern probe per spine instead of one per argument;
  argument access by index. Neutral applications on mathlib: 82.8 M values (leap 117.5 M).

Tried and rejected:

- `NM_DIRECT` (evaluate small application spines without building the frame or consulting the
  `ev` memo): init 35.59 at 0, 36.34 at 1, 37.25 at 2, up to 40.97 at 7. The memo hit rate
  (about 60 %) is worth more than the frame it costs. Reverted, not in the tree.
- Flush threshold (`NM_FLUSH`, in values; default 2 M): init 500 k 37.59 G / 635 MB, 1 M 36.11 /
  699, 2 M 35.07 / 930, 4 M 34.20 / 1295; cslib 1 M 217.3 / 2199, 4 M 209.4 / 2729. Kept at 2 M:
  4 M buys 2 % for 300 to 600 MB.
- Popcount-indexed gather in `fr_make_slow`: no measurable effect (about 280 instructions per
  constructed frame either way, 2.2 entries per frame); kept because it is the simpler loop.

Not attempted, with the reason:

- Lazy un-interned thunks: thunk values are 9.1 M of 154.5 M values on mathlib (5.9 %); the
  strict-spine rule already avoids most of them. The possible saving is below 2 %, and
  un-interned values would cost the identity shortcuts.
- Telescopes as a value REPRESENTATION (one value for `Π x1..xk`): the walk above removes the
  per-argument Pi values in the application rule, which was the measured cost; 16.4 M `V_PI`
  and 13.6 M `V_LAM` values remain on mathlib (19 % of values).
- Ingest (57 G on mathlib, leap 66 G outside its checks), old-path records (44.3 G, see A.4),
  memory.

## A.3 Checks after the adopted changes

| binary | 483-file verdicts vs stock (`r4v.sh`) | fuzz (`fuzz.py`, seeds x attempts) | inputs accepted |
|---|---|---|---|
| f2, f3 | identical (see note) | - | init (f3 also cslib) |
| f5 | identical | 51, 52, 53 x 1500: 2,592 mutants, 0 differences | all five |
| f8 | identical | 61 to 64 x 2500: 5,844 mutants (851 accepted by both, 4,993 rejected by both), 0 differences | all five |
| f10 (final) | identical | 71, 72, 73 x 1500: 2,633 mutants (399 / 2,234), 0 differences | all five |

Note: "identical" means the same accept/reject verdict on all 483 files; the diff against stock
output has the same two lines as round 4 (message text only, on
`bad/bad-prelude/nat-zero-ctors-lit.ndjson`). f9 (the overflow guard alone) was only run on
init; f10 contains it and went through everything.

## A.4 Side by side with leap

Events, in millions (leap: instrumented private copy `bin/leap-2`, `LEAP_STATS=1`; cslib run
again this round, `r5/leap-cslib.txt`; mathlib from the round-3 run of the same binary,
`res/leap1-mathlib.txt`. Prototype: stats build of f8, `bin/con-ron-f8s`; counter names in
brackets).

| event | leap cslib | nm cslib | leap mathlib | nm mathlib |
|---|---|---|---|---|
| values created | 69.6 | 60.0 | 175.1 | 154.5 |
| of which neutral applications | 44.0 | 29.6 | 117.5 | 82.8 |
| value intern hits [vals_found] | none (not interned) | 73.7 | none | 180.6 |
| frames created | 51.1 + 17.6 cons cells | 41.5 | 125.8 + 41.9 | 107.0 |
| frame intern hits [frames_found] | none | 44.8 | none | 122.9 |
| evaluation memo hits | 92.7 | 71.0 | 275.3 | 226.7 |
| evaluation memo misses [ev_miss] / leap compound evals | 78.4 | 49.4 | 215.6 | 141.2 |
| beta steps | 97.1 | 31.1 | 251.9 | 85.6 |
| delta unfoldings (+ cache hits) | 9.7 (+7.7) | 6.3 (+1.4) | 23.8 (+18.5) | 17.0 (+4.8) |
| iota | 2.25 | 1.08 | 4.51 | 2.78 |
| node inferences computed / memo hits | 85.2 / 26.0 | 26.8 / 29.2 | 207.4 / 72.0 | 61.8 / 78.0 |
| argument type checks not settled by identity | 14.2 | 13.5 | 36.4 | 36.2 |
| conversion calls | 25.6 | 30.9 | 65.9 | 86.1 |
| lazy-delta steps in conversion (leap `conv_delta`, nm `conv_lazy_steps`; possibly not the same unit) | 12.0 | 20.8 | 30.4 | 53.6 |

Reading: the prototype now creates fewer values and frames than leap and does a third of the
beta steps; what it pays per value is higher (hash-consing: 180.6 M intern hits and 122.9 M
frame hits on mathlib are probes leap does not do). Run total per value created: leap 3,550
instructions, prototype 3,640. The one place where the prototype does MORE work than leap is
conversion: 31 % more conversion calls and 76 % more lazy-delta steps on mathlib. That is the
main lead left in the engine (A.5).

Per declaration, mathlib (`cmp.py`, `r5/decl-mathlib-f8s.txt` against
`res/decl-leap-mathlib.txt`; prototype figures from the stats build with per-record counter
reads, which costs 4.5 % overall, so they are biased against the prototype): 805,530 records in
common, leap 554.7 G, prototype 468.7 G (0.84).

| prototype / leap | records | leap G | nm G | difference |
|---|---|---|---|---|
| below 1/4 | 34,666 | 27.1 | 3.5 | -23.6 |
| 1/4 to 1/2 | 43,608 | 51.2 | 20.2 | -31.1 |
| 1/2 to 1 | 330,640 | 360.7 | 290.1 | -70.6 |
| 1 to 2 | 344,332 | 109.8 | 126.0 | +16.2 |
| 2 to 4 | 31,909 | 4.3 | 11.5 | +7.2 |
| above 4 | 20,375 | 1.5 | 17.2 | +15.7 |

By size of the record (leap's cost): below 2^17 instructions (421,461 records) the prototype is
slower, 25.9 G against 19.8 G, a fixed cost of roughly 15 k instructions per record (front door,
freeze, flush bookkeeping); from 2^18 up the ratio is 0.93 falling to 0.78 for the records
between 2^22 and 2^25, which hold most of the instructions.

Largest single excesses: twelve records between 0.3 and 1.4 G each where leap needs 0.01 to
0.25 G, with event counts close to leap's (for example a private proof in
`Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula`: 1.38 G against 0.06 G with
fewer values than leap). The likely cause is big-number arithmetic; this was not verified
record by record. Big-number operations were 10.1 G on mathlib (51,901
operations, operands up to 60,740 limbs); f10 removed 1.9 G of that (table hashing and operand
copies); the remaining 8 G is the arithmetic of con-ron's shared `nat` module.

## A.5 Where the instructions go now, and what remains

Mathlib, stats build (590.0 G; the measured build is 562.6 G, the difference is counters and
per-record counter reads spread over all rows):

| part | G |
|---|---|
| engine, natively checked records (812,783) | 467.3 |
| of which top-level argument conversions [i_conv_top] | 197.2 |
| of which big-number operations | 10.1 (8.2 after f10) |
| old-path records (7,572; by kind: inductive 37.5 G, pinned definitions 2.4 G) | 44.3 |
| front door of native records | 1.8 |
| other per-record work, not broken down (includes conversion of referenced constants to the old representation and freeze/thaw) | 19.8 |
| ingest (parse, node construction) | 56.6 |

Callgrind on init (f7, 33.8 G), self cost: `Fe::lines` 7.4 %, `fr_make_slow` 6.9 %, `eval_c`
11.1 %, `force_app` 7.4 %, `infer_app` 4.9 %, `infer` 4.8 %, `fr_make_n` 5.0 %, `fr_make_c`
3.4 %, `mk_app` + `app_new` 5.5 %, `intern` + `intern_new` 3.2 %, old-core `subst_const_all`
3.5 %; inclusive: old-path records 10.5 %.

Remaining leads, largest first (none is forbidden by the MUST list):

1. Old-path records, 44 G on mathlib (7.9 %): inductive blocks and pinned definitions still go
   through the old core and force conversions of everything they reference. A native
   inductive check is front-end work, outside this round's scope.
2. Conversion strategy: 86.1 M conversion calls and 53.6 M lazy-delta steps against leap's 65.9 M
   and 30.4 M. The argument conversions are 197 G. Not analysed further in this round.
3. Ingest, 57 G: one pass, already below leap's 66 G; 2.76 GB of nodes are kept for the whole
   run (115 M nodes of 24 bytes), which is also the largest part of the RSS.
4. Big-number arithmetic, 8 G: needs a better `nat` module (shared with the old core).
5. Per-record fixed cost, about 6 G over the small records.
6. Memory: 5.15 GB against leap's 3.29 GB. Node store 2.76 GB (115 M nodes of 24 bytes), values
   and frames at peak 0.15 GB; the rest was not broken down. Not attacked.

Nothing leap does had to be given up because of the MUST list in this round: values still
denote their readback, thunks stay lazy except for neutral spines, lambda congruence and eta
are typed, proof irrelevance is one-sided with an inferred Prop check, there is no eager beta
inside arguments (multi-binder beta fires only at the head, with the arguments already at
hand) and no in-place normalisation.

## A.6 Honest notes

- Per-change figures in A.2 are binary against binary for the representation changes; only
  `NM_MBETA`, `NM_TEL`, `NM_LC` have switches. Several small changes share one binary (f2, f4)
  and were not separated.
- The measured binary has no event counters; event tables come from a separate build of the
  same source (`NM_BUILD_STATS=1`), f8 not f10 (f10 differs only in the big-literal table and
  the overflow guard).
- leap's mathlib event counts were not re-run this round (cslib and init were).
- New proof obligations PO-34 to PO-38 are stated, not proved; PO-35's claim that the
  telescope walk computes the same values as the step rule was checked only by the verdict
  suite, the fuzz runs and the five inputs.
- The 16-argument limit of the telescope and the stack buffers of 16 in `force_app` are
  prototype conveniences; in Pancake both are explicit stack segments.

# Part A4. Round 4 results (soundness pass, differential testing, native rejection; history)

Code: worktree `con-ron-fe`, branch `proto-nm-r4` (from `proto-nm-fe`), commits a1801f11 and
92d80110, local only. Measured binary: `bin/con-ron-e3`. Scripts: `r4p.sh TAG INPUT SUFFIX [ENV..]`
(instructions, RSS), `r4v.sh TAG OUT [ENV..]` (483 verdicts against stock), `fuzz/fuzz.py`,
`adv/xb.py` (export builder). Raw outputs: `res/perf-*-r4-*.txt`, `res/r4-*.txt`, `fuzz/r*.log`.
Every number in A.1 is for the fixed engine in its default configuration.

## A.1 Results (instructions in G, `pstat`, one thread; RSS in MB)

| input | leap | prototype round 4 (`NM_FE=1`) | ratio to leap | round 3 | stock con-ron |
|---|---|---|---|---|---|
| init | 47.1 / 339 | 52.7 / 887 | 1.12 | 53.9 / 852 | 194.2 / 400 |
| std | 74.6 / 483 | 86.6 / 944 | 1.16 | 88.4 / 948 | 307.6 / 628 |
| con-leche | rejected by leap (format) | 107.2 / 852 | - | 110.0 / 854 | 291.7 / 665 |
| cslib | 235.5 / 1555 | 311.4 / 2378 | 1.32 | 316.5 / 2357 | 1167.9 / 2373 |
| mathlib | 621.6 / 3291 | 858.9 / 5309 | 1.38 | 870.3 / 5273 | 3499.2 / 4509 |

All five accepted with the expected declaration counts (68,493 / 120,898 / 46,386 / 476,170 /
820,355). The target (leap's 621.6 G on mathlib) is NOT reached; the engine gap of A.5 is
essentially where round 3 left it.

Path of the mathlib figure: 870.3 (round 3) -> 877.5 (all soundness fixes, `con-ron-e1`,
+0.8 %) -> 858.9 (constant cache and instance table, `con-ron-e3`, -2.1 %).

483-file suite, default configuration: verdicts identical to stock on all 483; message text
identical on 482 (`res/r4-e3.txt`; the one difference is in B.4). With `NM_FE_FB=1`: 0
differing lines. With `NM_FE_XCHK=1`: no verdict mismatch (one file, `magma-list-pair-n21`,
runs out of the 24 GB address-space limit because both pipelines run in one process).

## A.2 Soundness issues: verdict, fix, cost

No file that the prototype wrongly accepts was produced in this round: `adv/` holds no
counterexample. For PO-31 I worked out how spine-length saturation could be turned into a wrong
reduction but did NOT build or run the file, so "real" there rests on reading the code, not on a
demonstrated wrong accept. Costs are on mathlib, same binary (`con-ron-e3`), switch off against
on, unless noted.

| # | issue (Part C) | verdict | fix | cost |
|---|---|---|---|---|
| 1 | PO-19 projection guard reads the family's sort uninstantiated | not reachable, given the inductive admission rule "every field's sort is below the family's sort at every assignment, or the family's sort is syntactically zero": wherever the instantiated sort is zero, every field sort is zero too, so the missing guard would have passed. Stock has the same shape. Not tested with a file | guard now instantiates the stored sort at the head's levels and uses the conditional test (`NM_GUARDI`); the engine no longer needs the admission rule for this | cslib 311.36 vs 311.37: nil |
| 2 | PO-6 / PO-21 `same_closure` | contract hole, no counterexample. Two separate defects. (a) For `V_LAMTY` the rule is not a congruence at all: the type of a lambda depends on the TYPES of the frame entries, not on their values, so equal entries do not give equal types. (b) Entry verdicts at flag 0 are only "equal unless one side is a proof", but the rule used them as equations, also between types | (a) `same_closure` never applies to `V_LAMTY` (`NM_SAMELT=0`); Pi congruence decides. (b) each differing entry pair must be equal outright: both proofs at every level assignment, or both never proofs and convertible, or types compared and then convertible (`NM_SAMEH`, 3.11) | cslib: (a) 0.00, (b) +0.09 G. Entry pairs on cslib: 8,566 both-proof, 326,310 both-never, 48,206 by type comparison |
| 3 | PO-31 unchecked widths | real by reading (see above): a spine of more than 65535 arguments had a saturated `nargs`, after which `args_of` / iota / projection reduction read the wrong arguments | every packed field checked (table in C 1.8): spine overflow poisons the run and the declaration is rejected; id spaces exit with a reject; clamps and truncating casts are errors | always on; part of the +5.6 G below |
| 4 | PO-24(b) / PO-23 unions of closed bodies under ST | not real under the model reading of ST ("both sides are members of ONE type"): the bodies are then members of that type's codomain, no Pi injectivity is involved. A related weakness was real: UP was handed to the arguments of a spine with `fast_class == 2`, which includes spines that are proofs at SOME level assignments (type in `Sort u`), where argument grading is not available | UP only when the spine is never a proof at any assignment (`strict_class`, `NM_UPSTRICT`) | cslib +0.43 G; unions on init 277,925 -> 218,838 |
| 5 | PO-17 `infer_val_full` certifies without checking | not reachable (`V_LAMTY` never occurs among constructor arguments or iota reducts; variables, constants, sorts and literals need no further check) | `V_LAMTY` is now checked by full inference of its lambda before the flag is set | nil |
| 6 | PO-13 structure eta at majors, no proposition test, unguarded projections | not real: stock con-ron and con-leche do exactly this (no sort test, con-leche task #669, lemma `rescueEta_sound`), and for families that may be propositions certificate C3 types every fabricated projection | none (a proposition test would also be a verdict difference from stock) | - |
| 7 | PO-14 binary Nat operations fire on a constant-id match | not real: stock fires on the name alone too; soundness is the old path's rule that such a name can only be installed as the certified definition. `adv/natadd-axiom.ndjson` (an axiom named `Nat.add`) is rejected by stock and by the prototype with the same message | gate on `nat_lit` added (cannot differ from stock: a certified operation needs `Nat`, `Nat.zero`, `Nat.succ`) | nil |
| 8 | PO-26 `NM_RREV` / `NM_PREV` | unsound as written (round 3 finding), non-default | not changed; do not port | - |
| 9 | PO-18 `subst` renames a variable whose type mentions the substituted one | not reached on any input | now an internal error | nil |

Cost in total on mathlib: the four switchable fixes (1, 2a, 2b, 4) 857.4 -> 858.9 G (+1.6 G,
0.18 %); the always-on checks (3, 5, 7, 9 and the `soft` wrappers) about +5.6 G (0.65 %,
inferred as 877.5 - 870.3 - 1.6; not separated further).

What the proof still has to carry (not closed by code): `conv_t` verdicts at flags 0 and ST remain
"equal unless a side is a proof" (PO-21), and the pair cache stores them at one level (PO-22);
`same_closure` for the both-never-proof case relies on "a value whose type's sort is never zero
is never the point"; the mixed case relies on `eq_of_conv_sameTy`.

Completeness defects:

| defect | decision |
|---|---|
| `subst` building thunk-headed applications | fixed: `apply` is called unconditionally (forces the head, fires beta) |
| errors instead of `false` in speculative positions | switch `NM_SPEC=1` implemented (C 0.1), default OFF: stock propagates the same errors, so turning them into "rule does not apply" could accept what stock rejects. With `NM_SPEC=1`: 0 soft events on init and cslib, suite unchanged, 8,719 mutants with no verdict difference; no input where it matters was found |
| proof majors never reduced; no whnf after a failed K rescue | NOT changed: this is stock's and con-leche's rule (`prepare_major_proof`, lean4#15371), not a prototype defect; changing it would accept what stock rejects |
| `tag == V_PI` tests without whnf (C3, guard, `unit_like`, `try_seta`) | not changed: they walk stored constructor types, which are syntactic Pi telescopes, as in stock |

## A.3 Differential testing

`fuzz/fuzz.py BIN SEED COUNT OUTDIR [ENV..]` mutates a random accepted suite file under 200 kB
(1 or 2 mutations: a record takes another record's type or value; an operand index replaced; app
or lambda operands swapped; bound-variable index shifted; constant name or level argument
replaced; sort level; level entry; lambda/Pi swapped; literal perturbed; projection index;
theorem/definition kind; level parameter dropped; adjacent records swapped; recursor K flag,
minor count, rule field count, constructor field count, eta flag, rule right-hand side) and runs
the same binary as stock (`NM=0`) and as prototype (`NM_FE=1`), comparing accept / reject.

| run | binary, configuration | mutants | both accept | both reject | differences |
|---|---|---|---|---|---|
| r1 | e1, fallback on failure | 17,539 | 2,687 | 14,852 | 0 |
| r2 | e3, default (native rejection) | 14,536 | 2,146 | 12,390 | 0 |
| r3 | e3, `NM_SPEC=1` | 8,719 | 1,408 | 7,311 | 0 |

No ACCEPT where stock rejects, and no REJECT where stock accepts, in 40,794 mutants. Limits: the
mutations are blind (most are rejected at the front door or by the first inference), stock is the
same binary with `NM=0`, only exit status is compared, and the suite's 228 expected-REJECT files
are the only targeted negative tests. No MAY-rule difference was observed, so that list is empty.
Hand-written: `adv/natadd-axiom.ndjson`, `adv/natadd-wrongdef.ndjson` (both rejected by both; the
second with a different message and class, "declined" in stock against "rejected" natively,
because stock looks at pinned-name records before resolving constants).

## A.4 Native rejection (B.4 is rewritten accordingly)

The fast path now rejects by itself, with con-ron's message and fold position; this is the
default. On the suite: 255 accepted natively, 226 rejected natively (the run with `NM_FE_STATS` reports 40 parse
failures and 187 check failures, one more than the file count; not looked into), 2 files
bail ("a pinned Nat operation before its ground") and are decided by the stock pipeline.
`NM_FE_FB=1` restores "any failure goes to the stock pipeline". `NM_FE_XCHK=1` runs the stock
pipeline after the native verdict and exits 70 on a mismatch. The pipeline used for a bail, for
`NM_FE_FB` and for the cross-check is now really stock: before this round it was con-ron's driver
with the nm engine still hooked in.

## A.5 Engine (task 3) and old-path records (task 4): what was and was not done

Done, behind `NM_CC` (default 1): a per-region value cache for constants without level
arguments (22 M of 64.6 M constant interns removed on cslib) and an open-addressing table for
level instances instead of a SipHash map. init 54.38 -> 52.65 G (-3.2 %), cslib 319.0 -> 311.4
(-2.4 %), mathlib 877.5 -> 858.9 (-2.1 %).

NOT done: N-ary spines, `(env, node)` telescope types, a cheaper frame representation, a fresh
event comparison with leap. These need the value layer rewritten and did not fit. Profile of the
fixed engine on cslib (`res/r4-prof-cslib.txt`, instruction samples): `intern` 20.5 %,
`fr_intern` 11.1 %, `fr_make` 10.7 %, `eval` 8.0 %, ingest (`Fe::lines`) 5.2 %, `Tab64::get`
4.8 %, `infer` 3.8 %, `conv_t` 2.6 %, `fr_lookup` 2.5 %. Counts on cslib: 424.7 M value interns
(131.1 M new; applications 180.8 M of them, Pi closures 80.7 M, constants 45.6 M), 415.2 M frame
requests (185.6 M same frame, 141.2 M cache hits, 88.3 M built). So about 64 G of 311 G is value
interning at about 150 instructions each, and binary applications plus one Pi closure per
telescope step are 60 % of it: the two structural changes are still where the gap is.

Remaining gap on mathlib, 858.9 against 621.6 G: ingest 55.7 and front door 1.8 (round-3
measurement, code unchanged), old-code records 44.3, engine about 757 (inferred) against leap's
555 inside checks.

Inductive blocks: the 763 retries are an artefact of the driver, not of the check. A block's
constants are converted to con-ron's representation at depth 0; when con-ron's check then asks
for a constant that was not converted, the driver converts it (depth 2) and runs the whole check
again. The cost is mostly intrinsic to con-ron's inductive checker: stock spends 31.5 G in 7,542
inductive records on mathlib, the prototype 37.5 G, so conversion and re-runs are at most 6 G.
Inductive, quot, axiom and pinned records were not moved to the new core and not made cheaper.

## A.6 Not done in this round

1. No concrete wrongly-accepted file for any issue; PO-31 in particular is argued, not shown.
2. Engine gap work beyond `NM_CC` (A.5).
3. Inductive / quot / axiom records still on the old path; retries not removed.
4. Per-fix costs measured on cslib only; on mathlib only the four switchable fixes together.
5. The fuzzer is blind mutation; no grammar-aware or type-aware generation.
6. Two message-level differences from stock in native rejection (B.4).

## A.7 Round 3 results (history, unchanged; its section numbers A.1 to A.4 are round 3's)

### R3-A.1 Results (instructions in G, `pstat`, one thread; RSS in MB)

| input | leap | prototype (`NM_FE=1`) | prototype round 2 | stock con-ron |
|---|---|---|---|---|
| init | 47.1 / 339 | 53.9 / 852 | 82.3 / 870 | 194.2 / 400 |
| std | 74.6 / 483 | 88.4 / 948 | 138.9 / 1402 | 307.6 / 628 |
| con-leche | rejected by leap (format) | 110.0 / 854 | 157.6 / 1320 | 291.7 / 665 |
| cslib | 235.5 / 1555 | 316.5 / 2357 | 530.3 / 3915 | 1167.9 / 2373 |
| mathlib | 621.6 / 3291 | 870.3 / 5273 | 1412.4 / 8930 | 3499.2 / 4509 |

With `NM_FLUSH=6000000` (default 2,000,000): mathlib 847.3 G / 5845 MB, std 85.5 G / 1464 MB.
With `NM_FLUSH=16000000`: std 83.4 G / 2936 MB (mathlib not run; would exceed 6 GB).

The target (mathlib at or below 621.6 G) was NOT reached: the prototype needs 1.40 times leap's
instructions on mathlib (1.36 with the larger flush limit), 1.14 on init, 1.19 on std, 1.34 on cslib.
The 6 GB RSS target was reached.

Verdicts: the 483 small files give the stock verdicts and messages with `NM_FE=1`
(`res/v12-d1-fe.txt`, 0 diff lines) and with `NM_FE=0` on the engine branch (`res/v11-c7.txt`).
All five large inputs are accepted with the expected declaration counts.

### R3-A.2 Changes of this round, each behind a switch

Mathlib effect is measured unless marked.

| change | switch (default) | mathlib |
|---|---|---|
| own single-pass front end and record driver | `NM_FE` (0; all figures above use 1) | 1415.9 -> 927.3 G, RSS 8931 -> 5285 MB (measured on the round-2 engine) |
| reduceNat on the closed side of a conversion when the other side is open; budgeted reading of an open side against a numeral | `NM_NATOPEN` (256 steps; 0 = off) | together with the next two: 1412.4 -> 1357.6 G without the front end (-3.9 %), 927.3 -> 870.3 G with it (-6.1 %); not separated on mathlib |
| same-head argument comparison also for definitions with the abbreviation hint, under a step budget | `NM_ABBREV` (256; 0 = off) | init 82.3 -> 80.1; cslib 531.2 -> 512.4 |
| argument comparison left to right in the regular same-head case | `NM_RREV` (0), `NM_PREV` (0) | neutral (init 79.99 vs 79.99) |
| larger flush limit | `NM_FLUSH` (2,000,000) | 870.3 -> 847.3 G at 6 M, +572 MB |

Findings behind these:

- B1 (literals). `Char.succ?_eq` unfolded `Nat.add` 2049 times because `Nat.add x Char.numSurrogates`
  with an open `x` was compared with a closed `Nat.mod 57344 _`: the official rule only tries
  reduceNat when BOTH sides are closed, so neither side was computed. Now a closed side is computed
  on its own, and an open side is read under a 256-step budget when the other side is a numeral
  (budget exhausted = no). Unbudgeted or unconditional probing of open sides was a net loss.
  `Real.pi_lt_d6` went from 578 M to 12 M instructions with this.
- B1 (bignum). Measured on mathlib: 54,620 operations on big operands cost 10.1 G in total
  (0.7 % of the run), operands up to 60,740 limbs (3.9 M bits). By operation: mul 5.55 G (5,523
  calls), sub 1.71, add 1.34, shiftLeft 1.03, pow 0.28, gcd 0.14. These are con-ron's `ron::nat`
  routines (Karatsuba above a threshold, one allocation per row; operands cloned, results hashed
  for interning). They explain the numeral-heavy outliers (for instance 1.37 of 1.38 G of the
  `DimensionFormula` record) but not the gap. Not changed.
- B2 (`Lean.Omega.Constraint.sat'` unfolded 2047 times, leap 0). Cause: the definition has the
  abbreviation hint, and same-head argument comparison was only done for regular hints (the
  official rule), so both sides were unfolded and evaluated 1023 times. leap compares the
  arguments of equal heads first whatever the hint. Fixed by `NM_ABBREV`. Unbudgeted it was a
  large loss on init (125 G); with a 256-step budget it gains.
- While doing this, a reverse-order argument comparison rejected a valid cslib theorem
  (`ContinuousMultilinearMap.hasStrictFDerivAt_uncurry`, "function expected"): a later argument
  was compared before the earlier ones were known equal, so its type was not yet known to agree,
  and inference on that assumption raised an error. The regular case used the same reverse order
  since round 1 without a failure on the inputs; both are now left to right.
- B3. Budgeted same-head congruence exists for abbreviation heads (above) and unbudgeted for
  regular heads; delta order uses the hint heights. A mismatch of constructor heads fails without
  unfolding. No further probe (leap's per-argument `probe_spines`) was added.
- B4 (fixed cost per record). It was con-ron's driver, not the engine: with the front end, the
  front-door checks cost 1.78 G on mathlib in total.
- B5 (value count). Not done: values are still binary applications and are counted as before
  (427 M on mathlib against leap's 175 M). See A.4.

### R3-A.3 Where the instructions go now (mathlib, `NM_FE=1`, measured on the round-2 engine: 927.3 G)

| part | G |
|---|---|
| ingest (parse, node store, metadata) | 55.7 (8.26 instructions per input byte) |
| front-door checks | 1.8 |
| engine, theorem/definition/opaque records | 824.5 (767 expected after this round's engine changes; inferred from the total 870.3) |
| old-code records (inductive blocks 37.5, pinned definitions 2.4, conversion and index) | 44.3 |
| other | 0.8 |

leap: 555 G inside record checks, about 66 G outside.

### R3-A.4 Remaining gap (870 vs 622 G)

- Engine: about 767 G against leap's 555 G for all record kinds (ours excludes inductives).
  Measured profile shares (cslib, before the front end): interning of values 13 %, frame
  interning/trimming/lookup 15 %, eval 5 %. The prototype makes 2.4 times leap's values because
  applications are binary and every prefix of a spine is a value; frames are copied and hashed on
  every trim. N-ary spines and cheaper frames are the structural changes that were not attempted
  in this round; I expect (not measured) most of the remaining engine gap to be there.
- Old-code records: 44 G against a few G in leap. Inductive blocks need con-ron's checker
  (37.5 G over 8,304 runs including 763 retries after an environment miss). Removing this needs
  inductive checking in the new core.
- Ingest is at 55.7 G, comparable to leap's total non-check cost.
- Bignum: 10 G.

Not done: inductive/quot/axiom records in the new core; native error messages (see B.4); N-ary
spines; telescope types; a mathlib run with `NM_FE_NOFB=1`.

# Part B. Front end and record driver (`nm/fe.rs`)

Written by a delegated agent; the description below is its report, checked by me only through the
measurements and the verdict suite.

## B.1 Layouts

- Node, 16 bytes: `{a: u32, b: u32, c: u32, tag: u8, flags: u8, rng: u16}`. Node id = export
  expression index + `base`, where `base` is the size of a reserved region (2^21 slots, `NM_FE_RT`)
  for nodes the engine makes itself. `rng` = loose-bvar range, saturating at 65535.
  Flags: `NF_LP` (mentions a level parameter), `NF_OK` (every constant below, and the support
  constants of every literal below, is declared).
- Per node side tables: `nmask: u64` (loose-bvar mask, bit 63 = overflow), `nps: u16` (id of the
  interned set of level parameters; 0 = empty, 65534 = poisoned; more than 65533 sets = bail).
- Names: con-ron's name store (the name word keys the pinned constants); `dense[in]` -> name
  handle (4 B), `ncid[in]` -> constant id + 1 (4 B).
- Levels: nm `Lv {tag: u8, flags: u8, a: u32, b: u32}`, `lvl[il]` -> level id, `ll1[il]` ->
  one-element list, `lv_ps` / `ll_ps` -> parameter-set id. con-ron's level store is filled in
  parallel for the old path.
- Constants: `CInfo`, 136 bytes, found by name word through `cmap`; fields `old` (installed by the
  old checker, read lazily by `load_const`) and `conv` (already handed to con-ron).
- No hash-consing at ingest: node id = export index. Only "same id implies same term" is used.

Memory on mathlib: nodes 2.0 GiB (113.0 M + reserve), nmask 1.0 GiB, nps 256 MiB, CInfo 136 MiB,
name tables 64 MiB, level lists 28 MiB, nm-to-con-ron memo 21 MiB; the remaining about 1.7 GB is
con-ron's name store (4.76 M names), the engine's run-time tables and the read buffer. Only
1.41 M con-ron expression nodes are made (113 M before).

## B.2 Ingest

```
read the file in 8 MB chunks; for each complete line:
  fast(line), only when >= 320 bytes remain in the buffer: exact byte-template match (u64 compares)
    for app / forallE / lam / letE / const / bvar / sort / proj and ASCII name lines:
      require index == next sequential index, operands < current count
      push Node, nmask, nps:
        rng  = max of children, minus 1 under a binder
        mask = or of children, shifted under a binder
        ps   = union(ps_a, ps_b)  (equal or empty: free; else 4096-entry cache; else merge + intern)
        NF_OK = and of children; const: declared(c) now; literal: support constants declared now
  else slow(line): con-ron's line scanner
      name / level: con-ron's entry parsers, plus the nm level and its parameter set
      expression: the same builders; a non-sequential index = bail
      declaration: record driver
any parse error, bail, missing final newline, empty file -> fallback (B.4)
```

Cost: 8.2 to 8.6 instructions per input byte (about 330 per expression line). Declaration lines,
literals and non-ASCII names (1.41 M of 118.7 M lines on mathlib) use con-ron's scanner.

## B.3 Record driver and front-door checks

Streaming: records are checked in file order against the prefix environment.

A theorem, a safe definition or a non-unsafe opaque whose name is not special (pinned or reserved
names) goes to `plain`; everything else (axiom, quot, inductive block, pinned definition,
unsafe/partial, undefined indices) goes to `old_decl`.

`plain`, in con-ron's order:

| # | check | how |
|---|---|---|
| 1 | name is fresh | `cinfo[c].kind != NONE or old`, O(1) |
| 2 | reserved / certified-operation / `sorryAx` names | never reach `plain` (routed to old path by name set) |
| 3 | level parameters distinct | quadratic in the record's own list |
| 4 | type has no loose bvar | `rng == 0`, O(1); exact walk only if `rng` saturated |
| 5 | type's level parameters are declared | iterate the root's interned parameter set, O(size of set) |
| 6 | type's constants resolve; literal shape | `NF_OK` bit, O(1); if clear, walk only non-OK nodes and set the bit where it now holds (614,924 nodes walked on mathlib in total) |
| 7 | type is a type | engine: `infer`, `ensure_sort` |
| 8 | theorem: sort is Prop | level comparison |
| 9 | value: checks 4 to 6 again | same |
| 10 | value has the type | engine: `infer(value)`, `conv`; then install `CInfo` (rank, regular, pi arity, result sort; value kept for definitions only) |

`old_decl`:

```
convert the record's expressions nm -> con-ron (memoised both ways)
con-ron's own line processing (its parse errors and messages)
order rules, bail if violated:
  R1 a prelude record (Eq, Nat, Empty, False, Bool) mentions only its own names
  R2/R3 prelude names sit in their own record
  H1 a pinned Nat operation whose ground is not yet declared
convert the constants the record mentions (inductive: depth 0; others: transitive closure)
loop: freeze; con-ron check_record
      if the environment-miss hook saw names nm holds and has not converted:
          convert them (inductive: depth 2; others: closure), re-run
      else break
on success: add to con-ron's index; mark the names old in nm
```

## B.4 Rejection (round 4)

Default: the fast path is a streaming checker that accepts or rejects by itself. A parse failure
or a failed record check ends the run with con-ron's message, label and fold position
(`Fail::Parse`, `Fail::Check`). Only a bail (a situation whose order con-ron handles differently:
prelude records out of place, a pinned Nat operation before its ground, non-sequential indices,
capacity) hands the file to the stock pipeline, which is run from scratch in the same process
with the nm module switched off (`stock_mode`). On the suite: 255 native accepts, 226 native
rejects, 2 bails.

Switches: `NM_FE_FB=1` sends every failure to the stock pipeline (the round-3 behaviour, except
that the pipeline is now really stock); `NM_FE_XCHK=1` runs the stock pipeline after every native
verdict and exits 70 if accept / reject differ (it prints a second verdict line).

Known differences from stock in a native rejection, both in files with more than one defect and
both in message only: `bad/bad-prelude/nat-zero-ctors-lit` (stock checks its prelude records
first and reports the inductive `Nat`; the stream reaches the forged `False` first) and a
definition at a pinned operation name whose type mentions an undeclared constant (stock:
"declined: nonstandard structural Nat operation"; native: "rejected: unknown constant").
con-ron is not a streaming checker, so identical messages in such files need its order rules.

## B.5 Assumptions the proof (or the Pancake design) must discharge

1. A fast-path accept implies a con-ron accept. This rests on rules R1 to R3 and H1 covering every
   record con-ron checks out of file order; they were derived by reading con-ron and are tested
   only by the 483 files.
2. `rng`, mask, parameter set and `NF_OK` computed at ingest equal what the walks compute.
   `NF_OK` is monotone only because declarations are never removed. The poisoned parameter-set id
   and the union cache err towards rejection.
3. Node id = export index: a non-sequential index bails; duplicated terms lose sharing only.
4. The reserved region panics when exhausted (mathlib used 70,907 of 2^21 slots).
5. nm -> con-ron conversion for old-path records is faithful; a check that had an environment miss
   is discarded and re-run. Theorems are converted without value.
6. con-ron's capacity limits (2^26 names, 2^30 applications) are not reproduced; a file con-ron
   rejects for capacity could be accepted.
7. The line recogniser uses unchecked reads relying on 320 bytes of slack.
8. A bail (and `NM_FE_FB`, `NM_FE_XCHK`) resets `nm::NM` and the hook state, switches the module
   off and assumes other global state is clean.
10. (round 4) A native rejection ends the run; nothing is checked after it, so retained caches
   never outlive a rejected declaration.
9. The `--verified` banner is still printed on this unverified path.


# Part C. Engine specification

Additions of this round not in the text below: the step budget (`fuel`, `burn` in `unfold` and `iota`; `reduce_nat_probe`, `args_conv_probe`) and the `lazy_delta` cases of A.2. A probe that runs out of budget returns an internal error which the probe's starter turns into "no"; nothing is cached for an aborted computation (memo and pair-cache entries are written only on completion). Obligation: no state is left modified by an aborted probe other than completed, individually valid cache entries.

## nm engine: specification of the code as built (default configuration)

Round 5 changed the value layer; round 6 changed `subst`, raw spines, the mask storage and the
placement of `V_LAMTY`; the text below describes the code of round 6 (branch `proto-nm-r6`). Sections changed in round 5: 0.1, 0.2, 1.4, 1.7, 1.8, 2.1, 3.2, 3.3, 3.9, 3.11
(`args_conv`), and obligations PO-2, PO-4, PO-5, PO-7, PO-17, PO-26, PO-31, PO-34 to PO-38.

Source read: `con-ron/crates/con-ron-core/src/nm/{mod.rs,red.rs,tc.rs,syn.rs,hook.rs}`.
The code is authoritative; `REPORT.md` is stale in places (for example it says the two-sided
proof-irrelevance form is the default; the code defaults to `NM_PI1=1`, the one-sided form).
This document covers the engine only: stores, evaluation, reduction, inference, conversion.
The front end (export parsing, record driver, inductive admission, pin certification) is out
of scope and appears only as the interface in section 0.3.

Notation. `x.f` is a field. Ids are 32-bit unsigned unless stated. `0` is the universal
"absent" id for values, nodes, frames-far cells, table results. `ERR(kind)` aborts the whole
current check with a reject (Rust `Err`); `false`/`none` is an ordinary result. Pseudo-code is
imperative; `intern`, `eval` and so on are the functions of section 3.

---------------------------------------------------------------------------------------------

### 0. Configuration, state, interface

### 0.1 Switches (environment variables, read once in `Nm::new`)

| Variable | Default | Effect |
|---|---|---|
| `NM` | 1 | 0: the engine handles nothing (old core used) |
| `NM_STRICT` | 1 | 0: every application node evaluates to a thunk. 1: an application whose syntactic head is a constant, a projection, or a bound variable bound to a value that is neither `V_LAM` nor `V_THUNK` is built eagerly as a neutral spine (3.3). 2: every application node is forced eagerly (reductions may happen in `eval`) |
| `NM_PI1` | 1 | 1: one-sided proof irrelevance: `a` a proof ⇒ `true`. 0: additionally infer both types and compare them |
| `NM_LAMTY` | 1 | lambda congruence / lambda eta: 0 never infer body types; 1 infer and compare them when flag ST is absent; 2 always |
| `NM_IOTA` | 1 | 1: iota certificates ("case 3") and the reduct-type certificate of recursor eta. 0: none |
| `NM_KTY` | 1 | 1: K rule compares the fabricated constructor's type with the major's type |
| `NM_PIFAST` | 1 | 0: `fast_class` answers only for trivially non-proof tags; everything else goes through inference |
| `NM_UF` | 1 | 0: no union-find. 1: union on a positive verdict only if flag UP is set and both values are closed. 2: union on every positive verdict and on every reduction (whnf/whnf-core trails) |
| `NM_RED` | 1 | per-value cache of the delta reduct (`red`) |
| `NM_FRC` | 1 | direct-mapped cache in front of frame construction (`frc`) |
| `NM_TRIM` | 1 | 0: frames are not trimmed (mask = all bindings, instance always kept, no skipped pushes) |
| `NM_SAMENODE` | 1 | 0: `same_closure` succeeds only if all frame entries are identical/union-find equal (no recursive conversion of entries) |
| `NM_NEG` | 1 | negative pair cache `neg` |
| `NM_RETAIN` | 1 | 0: flush the region at every declaration boundary |
| `NM_FLUSH` | 2000000 | flush threshold (values; frames use 8x in words) |
| `NM_NATOPEN` | 256 | step budget for reading a Nat operation on an open term against a numeral; 0 disables that case |
| `NM_ABBREV` | 256 | step budget for the same-head argument comparison when the head definition is not `regular`; 0 disables the attempt for such heads |
| `NM_RREV`, `NM_PREV` | 0, 0 | compare same-head arguments last-to-first (regular heads / budgeted heads). Non-default; see PO-26 |
| `NM_GUARDI` | 1 | (round 4) projection guard decides "the family is a proposition" from the stored sort INSTANTIATED at the head's levels; 0: round-3 behaviour (uninstantiated) |
| `NM_SAMEH` | 1 | (round 4) `same_closure` requires each pair of differing frame entries to be equal outright (3.11); 0: `conv_t(p, q, 0)` only |
| `NM_SAMELT` | 0 | (round 4) 1: `same_closure` also applies to `V_LAMTY`; default: never (PO-6) |
| `NM_UPSTRICT` | 1 | (round 4) arguments of a spine get UP only if the spine is never a proof at ANY level assignment (`strict_class`); 0: `fast_class == 2` |
| `NM_SPEC` | 0 | (round 4) 1: a typing failure inside an optional rule (eta rules, unit-like, proof test, K / structure rescue, certificate C3, `same_closure` entry types) means "rule does not apply" instead of rejecting. Off by default because stock con-ron propagates these errors, so 1 could accept what stock rejects |
| `NM_CC` | 1 | (round 4) per-region value cache for constants without level arguments (`cval`), instance interning through an open-addressing table |
| `NM_MBETA` | 1 | (round 5) several nested lambdas are entered by one beta step when the arguments are at hand (`apply_all`); 0: one binder per step |
| `NM_TEL` | 1 | (round 5) `infer_app` and `tel_apply` walk the function type as a telescope `(Pi node, frame, pending arguments)`; 0: one Pi closure per argument (`pi_cod`) |
| `NM_LC` | 1 | (round 5) leaf cache `lc` for sort nodes and constant nodes with level arguments |
| `NM_SUBST` | 2 | (round 6) instantiation of a lambda type's codomain, `pi_cod(V_LAMTY, x)` with `x` not the canonical variable. 2 (variant A): pure substitution on values, raw spines below the root, beta only at the root (3.9). 0 (variant B): no substitution, the body is inferred again under the frame extended with `x`. 1: the round-5 rule (re-applies every spine whose head was replaced, so it reduces inside arguments; NOT provable, kept for measurement only) |
| `NM_LTX` | 1 | (round 6) 1: a `V_LAMTY` value never enters the union-find. 2: it is in addition never a key of `pos` / `neg`. 0: round-5 behaviour |
| `NM_LVF`, `NM_LVFBITS` | 1, 20 | (round 6) at a flush, `linst_memo` and `lsinst_memo` are each dropped if grown past `2^NM_LVFBITS` slots; `NM_LVF=0`: persistent as in round 5 |
| `NM_CHECK` | 0 | (round 6) diagnostics: at every flush and at the end, count the `V_LAMTY` values found in frames, far cells, spine heads, spine arguments, variable types, projection subjects, the union-find, and the raw spines (line `NMCHK`) |
| `NM_SYN` | 0 | budget for a syntactic readback-identity pre-check in `conv_t` (`syn.rs`); 0 = off, not specified further here |
| `NM_STATS`, `NM_TRACE`, `NM_MAXVALS`, `NM_WATCH`, `NM_WCONST`, `NM_WARGS`, `NM_WTRACE`, `NM_KINDSTAT`, `NM_BIG` | off | diagnostics only (`NM_MAXVALS` panics past a value count) |
| `NM_XCHK` | 0 | declared, unused |
| `NM_SKIPOLD` | 0 | measurement only: skips old-core whole-term walks; must stay 0 |
| `NM_FE_DECL=file` with `NM_KINDSTAT=1` | off | (round 5) diagnostics: one line per natively checked record (kind, instructions, event deltas, name) |

Build-time switch (round 5): event counters (`NM_STATS` output, the per-record event columns)
are compiled in only when the environment variable `NM_BUILD_STATS` is set during
`cargo build`; the measured binary carries none (macro `cnt!`). With the counters compiled in,
init costs 35.4 G instead of 35.1 G (binary f5).

Everything below describes the default column unless a switch is named.

### 0.2 Global state

One global mutable `Nm` (single-threaded). Persistent part (never cleared): levels, level
lists, instances, level memo tables, literals, nodes (`nd`, `nmask`, node memo maps), constants
(`cinfo`, `cmap`, `pin_pool`), pins. Flushable region (cleared together by `reset_region`):
values, value memos, value intern table, the argument pool `sp` of application spines, frames,
frame intern table, far cells, the leaf cache `lc`, the per-constant value cache `cval`, and
every table keyed by a value or frame id. Scalars: `eager: bool` (inside the argument check of an
`eagerReduce _ _` argument), `fuel: u64` (`u64::MAX` = unlimited; otherwise a probe is
running), `probe_out: bool`, `zstrict: bool` (inside `strict_class`), `poison: bool` (sticky: a
spine longer than 65535 arguments was built; every declaration check ends in a reject once it is
set, 1.8).

### 0.3 Interface to the front end (not specified here)

* `cv_node(handle) -> node`: converts a con-ron term to a node id, memoised per persistent
  handle (`amap`/`emap`). Nodes from non-persistent handles are created anew on each call and
  never freed. Free-variable terms are rejected (`ERR`).
* `kind(c)` / `load_const(c)`: on first use reads the constant's record from the environment
  and fills `cinfo[c]`; returns `K_NONE` (not cached) when the name is not in the
  environment. `tbl(c)` loads a structure's projection table on demand, likewise.
* Environment flags read live: `nat_lit` (Nat literal extension established), `str_lit`,
  `byte_lit_stored_by`, `max_nat_size`.
* Pins: 37 constant names resolved once to cids (`Pins`): `Nat`, `Nat.zero`, `Nat.succ`, the 14
  binary operations in the order add sub mul pow beq ble div mod gcd land lor xor shiftLeft
  shiftRight, `Bool.true/false`, `String`, `String.ofByteArray`, `String.ofList`,
  `ByteArray`, `ByteArray.mk`, `Array`, `Array.mk`, `UInt8`, `UInt8.ofNat`, `List`,
  `List.nil`, `List.cons`, `Char`, `Char.ofNat`, `ByteArray.size`, the ByteArray
  get-as-Nat reader, `eagerReduce`, `sorryAx`.
* Entry points (hook.rs), for definition and theorem records whose name is not a pinned Nat
  operation: `check_type` calls `boundary()` (the only flush point), then
  `infer(type_node, root_frame(inst 0), full=true)` and `ensure_sort`; `check_value` runs
  `vt = infer(value_node, root, full=true)`, `dt = eval(type_node, root)` and requires
  `conv_t(vt, dt, TYF)`; `thm_is_prop` repeats `check_type`'s inference and requires
  `lv_eq(level, 0)`. The declaration's own level parameters stay symbolic (`L_PARAM`).

---------------------------------------------------------------------------------------------

### 1. Data layouts

### 1.1 Levels

`Lv` (12 bytes as built): `tag: u8`, `flags: u8`, `a: u32`, `b: u32`.

| tag | a | b |
|---|---|---|
| `L_ZERO`=0 | - | - |
| `L_SUCC`=1 | level | 0 |
| `L_MAX`=2 | level | level |
| `L_IMAX`=3 | level | level |
| `L_PARAM`=4 | name word (front-end name handle) | 0 |

Levels are hash-consed structurally on `(tag,a,b)` (`lv_map`); there is NO normalisation at
construction (`max(u,u)`, `imax(u,0)` etc. stay as written). Level id 0 is `zero`.
Flags, computed at construction:
* `LF_PARAM`=1: some parameter occurs.
* `LF_ZERO`=2: "always zero": ZERO; MAX with both sides LF_ZERO; IMAX with right side LF_ZERO.
  This coincides with `zeroness(l) = Some([])`.

`lv_tree[l]`: lazily built tree form used only to call the external `klevel::is_equiv`.

### 1.2 Level lists, name lists, instances

* Pool `ll: [u32]`, index `ll_idx[i] = (offset, len, has_param)`, interned by content
  (`ll_map`). List id 0 is the empty list. Level lists and level-parameter NAME lists share
  the id space and pool; a name list is interned under a key prefixed with a sentinel so the
  two kinds never unify; name lists have `has_param = false`.
* Instance `insts[i] = (lps: name list, us: level list)`, interned (`inst_map`). Instance 0 is
  the identity. `inst_mk(lps, us)` returns 0 when `lps` is empty. No length check is made
  here; `linst` leaves a parameter untouched when its position is beyond `len(us)`.

### 1.3 Literals

* Small naturals (`< 2^32`) are stored inline in nodes/values (`N_NAT`/`V_NAT`, field `a`).
* Big naturals: `nats: [Nat]` (limb vectors), interned on limbs (`nat_map`); only values
  `>= 2^32` are ever stored there, so `V_NAT` and `V_BIG` never denote the same number.
* Blobs: `blobs: [[u32]]`, one u32 per code point (strings) or per byte (byte arrays),
  interned on `(is_bytes, content)` (`blob_map`).

### 1.4 Nodes (immutable term store)

`Node`, 16 bytes: `a: u32`, `b: u32`, `c: u32`, `tag: u8`, `flags: u8`, `rng: u16`; parallel
mask table `nmask` (a 64-bit mask per node; stored since round 6 as one 32-bit word per node:
a mask below 2^31 is the word itself, any other mask is the word `2^31 + k` with the mask in
`wide[k]`, a second array of 64-bit words; at ingest a wide mask equal to a child's reuses the
child's word). Node 0 is a dummy. Nodes are NOT hash-consed: equal node ids imply equal
terms, not conversely.

| tag | a | b | c |
|---|---|---|---|
| `N_BVAR`=1 | de Bruijn index (clamped, see below) | | |
| `N_SORT`=2 | level | | |
| `N_CONST`=3 | cid | level list | |
| `N_APP`=4 | function node | argument node | (round 5) the node at the head of the spine: `c(f a) = (f is N_APP) ? c(f) : f` |
| `N_LAM`=5 | domain node | body node | |
| `N_PI`=6 | domain node | body node | |
| `N_LET`=7 | type node | value node | body node |
| `N_NAT`=8 | value `< 2^32` | | |
| `N_BIG`=9 | bignum index | | |
| `N_STR`=10 | blob index | | |
| `N_BYTES`=11 | blob index | | |
| `N_PROJ`=12 | structure cid | subject node | field index |

* `flags & NF_LP` (1): the node mentions a level parameter (so the frame's level instance
  matters). Sort: level has LF_PARAM. Const: list `has_param`. Composite: OR of children.
* `rng`: 1 + the largest free de Bruijn index, saturating at 65535 (0 = closed). Binder
  bodies contribute `rng-1` (65535 stays 65535).
* `nmask[n]`: bit `i` (`0 <= i <= 62`) set if index `i` may occur free in `n`; bit 63 (`OVF`)
  set if some index `>= 63` may occur free. BVar `i`: `1<<i` if `i < 63` else `OVF`.
  Composite: OR of children, binder bodies shifted by `shift_down(m) = ((m & LOW63) >> 1)`,
  plus, if `m & OVF`, `OVF | bit 62` (over-approximation: index 63 becomes 62, others may
  remain above). Finally, if `rng <= 63`, the mask is ANDed with `2^rng - 1`, so masks are
  exact whenever all free indices are `< 63`.
* A `N_BVAR` stores `min(i+1, 2^30) - 1` as its index: indices `>= 2^30` are silently clamped
  (see PO-31).

### 1.5 Constants

`cinfo[cid]` (`CInfo`), created empty by `cid_of(name)`; cid 0 is a valid constant.

| field | meaning |
|---|---|
| `name: u32` | front-end name handle |
| `kind: u8` | `K_NONE`=0 (not loaded / not in env), `K_AX`, `K_DEFN`, `K_THM`, `K_IND`, `K_CTOR`, `K_REC` |
| `ty: node` | stored type |
| `val: node` | definition body (K_DEFN only; theorems carry none here and are never unfolded) |
| `lps: name list`, `nlps: u32` | level parameter names and count |
| `rank: u64`, `regular: bool` | delta rank: hint opaque → 0, regular(h) → h+1 with `regular=true`, abbrev → `u64::MAX` |
| `eta: bool` | K_IND: structure-like (front end: one constructor, no index, non-recursive block) |
| `never_zero: bool` | K_IND: the family's sort is never zero at every level instantiation (front-end claim; `false` claims nothing) |
| `nparams`, `nidx` | K_IND: parameter and index counts |
| `ctors: [cid]` | K_IND |
| `cnp`, `cnf`, `induct` | K_CTOR: parameter count, field count, family |
| `mi`, `rp`, `isk` | K_REC: major index (position of the major argument), number of leading recursor arguments a rule body abstracts (params+motives+minors), K flag |
| `rules: [Rule]` | K_REC |
| `tbl: Option<Tbl>` | structure projection table (loaded on demand) |
| `pi_arity: u32` | number of syntactic leading `N_PI` of `ty` |
| `res_sort: level or NONE32` | the level of the `N_SORT` the syntactic Pi telescope of `ty` ends in, uninstantiated; `NONE32` if it does not end in a sort node |
| `pd_state: u8`, `pd_level` | cache for `const_class` when `nlps = 0`: 0 not computed, else class+1 (`pd_level` unused) |

`Rule`: `ctor: cid`, `nfields`, `body: node` (the rule's right-hand side with `rp + nfields`
leading lambdas stripped, their domains discarded; 0 if the rhs did not have that many
lambdas), `fire: u8` (0 plain, 1 nested, 2 levels), `lvls: level list` (fire 1 and 2: the
levels the major's constructor must carry, in the recursor's parameters), `pin_off`,
`pin_len` (fire 1: slice of `pin_pool`, one node per constructor parameter, each a term over
the `rp` leading recursor arguments).

`Tbl`: `ctor: cid`, `np` (parameters), `nf` (fields), `lps: name list`, `bodies: [node]`
(`bodies[i]` is the type of field `i` as a term whose free variables are the `np` parameters
(outermost) and then the subject (index 0)).

### 1.6 Frames

A frame is a hash-consed record in the u32 array `fw`; its id is its word offset (`>= 8`).

```
fw[f+0] inst      level instance (0 if the node has no NF_LP)
fw[f+1] vd        max vd over entries and far list
fw[f+2] mask lo   } 64-bit mask m: bit i (i<=62): a binding for de Bruijn index i is present
fw[f+3] mask hi   } bit 63 (OVF): a far list is present
fw[f+4] far       far-list cell id (0 = none); non-zero only if OVF
fw[f+5] n         number of entries = popcount(m & LOW63)
fw[f+6..] entries value ids, by DECREASING de Bruijn index (entry 0 = highest present index)
```

Entries are never 0. Identity (intern key) is `(inst, m, far, entries)`; `vd` is derived.
The root frame of an instance is `(inst, 0, 0, [])`.

Far list (bindings for indices `>= 63`): array `fc` of 5-word cells, id = offset (`>= 5`),
hash-consed on `(value, next)`:

```
fc[c+0] value   value id, or 0 for a binding that is absent (trimmed in the source frame)
fc[c+1] next    cell for the next higher index (0 = end)
fc[c+2] jump    skip pointer (pure accelerator)
fc[c+3] len     number of cells from here to the end
fc[c+4] vd      max vd of the values from here to the end
```

The head cell is index 63, `next` is index 64, and so on. The far list is untrimmed: it holds
every binding at index `>= 63` regardless of use, with 0 for bindings already trimmed away.

### 1.7 Values

`Val`, 24 bytes: `a: u32`, `b: u32`, `head: u32`, `vd: u32`, `unf: u32`, `tag: u8`,
`flags: u8`, `nargs: u16`. `VMemo`, 16 bytes, parallel: `wcc`, `w`, `ty`, `uf` (all u32).
Value 0 is a dummy (`V_DUMMY`). Values other than `V_APP` are hash-consed on `(tag, a, b)`, plus
`head` for `V_PROJ`. A `V_APP` is an N-ary neutral application (round 5): it is hash-consed on
`(head, argument list)`; its arguments are the `nargs` words `sp[a .. a + nargs)` of the region
array `sp` (u32 words; word 0 is unused so that offset 0 never names a spine).

| tag | a | b | head | vd | notes |
|---|---|---|---|---|---|
| `V_SORT`=1 | level | 0 | 0 | 0 | |
| `V_NAT`=2 | value `< 2^32` | 0 | 0 | 0 | |
| `V_BIG`=3 | bignum index | 0 | 0 | 0 | |
| `V_STR`=4 | blob | 0 | 0 | 0 | |
| `V_BYTES`=5 | blob | 0 | 0 | 0 | |
| `V_CONST`=6 | cid | level list (instantiated) | 0 | 0 | `unf` = evaluated definition body, 0 if not yet |
| `V_VAR`=7 | level `l` | type value | 0 | `l+1` | a variable NAMED by `(l, type)`; `l >= vd(type)` |
| `V_LAM`=8 | `N_LAM` node | frame | 0 | frame vd | closure |
| `V_PI`=9 | `N_PI` node | frame | 0 | frame vd | closure |
| `V_LAMTY`=10 | `N_LAM` node | frame | 0 | frame vd | the TYPE of that lambda closure (a Pi-like value) |
| `V_APP`=11 | offset of the arguments in `sp` | the LAST argument (redundant copy) | head value (never `V_APP`, `V_LAM`, `V_THUNK`) | max over head and arguments | `nargs` = number of arguments, 1..65535 |
| `V_PROJ`=12 | structure cid | subject value | field index | subject vd | |
| `V_THUNK`=13 | `N_APP` or `N_LET` node | frame | 0 | frame vd | unevaluated |

* `vd` = 1 + the largest variable level occurring anywhere inside (including inside types of
  variables and inside frames); 0 = closed.
* For tags other than `V_APP`: `head_of(v) = v`, `nargs(v) = 0`, `app_args(v) = []`.
* Invariants of `V_APP` (maintained by `mk_app`, the only constructor): `nargs >= 1`; the head is
  not a `V_APP` (applying a spine to more arguments yields ONE longer spine with the same head);
  the head is never `V_LAM` and never `V_THUNK`, EXCEPT in a raw spine (round 6): `subst`
  (3.9) builds, below the root of the type it instantiates, `mk_app(h', args')` also when the
  substituted head `h'` is a lambda closure or a thunk, and `mk_app` on a raw spine extends
  it (the strict branch of `eval` and `apply_all` do that when a frame entry or a function
  value is a raw spine). A raw spine is an UNREDUCED application: its readback is the
  application of the readbacks, like any spine; it is reducible by core (3.4) and is forced
  only there. Every other caller of `mk_app` passes a head that is a constant, variable,
  projection, literal, or an existing spine; `apply`/`apply_all` test for lambda and thunk first.
  Consumers that read `head_of(v)` and expect a constant, variable or projection either run on
  whnf-core results (`lazy_delta`, `iota`, `reduce_proj_core`, eta rules) or treat any other
  head as "does not apply" (`unfoldable`, `unfold`, `reduce_nat`, `applied_type_class`,
  `arg_flags`, `nat_pred_of`, `syn_head_const`); `fast_class(APP) = fast_class(head)` holds for
  a lambda or thunk head as well (an application is a proof iff its function is).
* Two spines may share words of `sp`: a spine that extends the spine whose arguments end the
  pool is written in place (same offset, larger count), and `prefix` reuses the offset. `sp`
  words are never modified once written.
* `flags`: bits 0-1 `VF_CLASS` (0 unknown, 1 "is a proof", 2 "is not a proof"); bit 2
  `VF_FULL` (full-grade inference of this value succeeded); bit 3 `VF_NEVER` (round 4: class 2
  holds in the strict sense, "a proof at no level assignment"; only set together with class 2).
* `VMemo` use depends on the tag:
  * `V_APP`, `V_PROJ`, `V_THUNK`: `wcc` = result of cheap whnf-core (itself if stuck);
    `w` = result of full whnf (itself if stuck).
  * `V_CONST`: `w` = whnf result (`wcc` unused).
  * `V_PI`, `V_LAMTY`: `wcc` = evaluated domain; `V_LAMTY` only: `w` = type of the lambda's
    body at the canonical variable (3.9). These tags are never passed through the whnf memo
    paths, which is what makes the reuse safe.
  * all tags: `ty` = inferred type (infer-only grade); `uf` = union-find parent (0 = root).

Tag classes: "whnf tag" = not in {APP, PROJ, CONST, THUNK}; "reducible-by-core tag" =
{APP, PROJ, THUNK}; "Pi-like" = {PI, LAMTY}; "nat literal" = {NAT, BIG}.

### 1.8 Width limits (all checked since round 4)

| field | limit | on overflow |
|---|---|---|
| value id | `< 2^31 - 1` (`tyt` stores `id << 1 | full`) | process exits 1, "rejected: nm capacity exceeded (values)" |
| frame word offset, far cell offset | `< 2^32 - 1` | same (frame words / far cells) |
| level id, level-list pool offset, instance id | `< 2^32 - 1` | same |
| `Val.nargs` (u16) | spine of at most 65535 arguments | `poison = true` (sticky: this and every later declaration is rejected when its check ends, `plain` before install, `do_value`); `mk_app` builds the spine with the surplus arguments DROPPED, so what is computed after that point is meaningless and is never installed |
| `sp` offset | `< 2^32 - 1` | process exits 1, "rejected: nm capacity exceeded (spine words)" |
| BVar index (`cv_node`) | `< 2^30` | `ERR(internal)`; the front end bails for the same bound |
| projection field index (`cv_node`) | `< 2^32` | `ERR(internal)`; front end bails |
| counts read from the old environment (`nparams`, `nidx`, `cnp`, `cnf`, `mi`, `rp`, `nfields`, table `np`/`nf`) | `< 2^32` | `ERR(internal)` (`u32c`) |
| hint height + 1 | u64 | saturating (strategy only) |
| node id | `< 2^32 - base - 16` | front end bails ("too many expressions"); reserved region exhausted = panic |
| `rng` (u16), `nps` (u16) | saturating / poisoned id | conservative: exact walk, or bail |

A port must give every packed field such a row.

---------------------------------------------------------------------------------------------

### 2. Tables and caches

"S" = soundness-relevant (a wrong entry can cause an acceptance); "P" = performance or
completeness only. All region tables are cleared only by `reset_region`.

Flush policy. `boundary()` runs once per handled declaration, at the start of `check_type`
(not before `check_value`). It calls `flush()` (= `reset_region` plus counters) iff
`!NM_RETAIN` or `vals.len > NM_FLUSH` or `fw.len > 8 * NM_FLUSH`. There is no flush inside a
declaration, so one declaration can grow the region without bound. `reset_region` resets:
`vals` (to the dummy), `vm`, `vt`, `fw` (to 8 zero words), `ft`, `ev`, `org`, `red`, the
valid field of every `frc` slot, `tyt`, `neg`, `pos`, `fc` (to 5 zero words), `far_tab`,
`spf`, `guard_ok`, and (round 6) `linst_memo` / `lsinst_memo` each when grown past 2^20 slots. Per-value fields (`unf`, flags, `VMemo`) die with `vals`.

### 2.1 Region tables

| Name | Key | Value | Meaning of an entry | Written | Read | Class |
|---|---|---|---|---|---|---|
| `vt` value intern | `(tag,a,b)` (+`head` for PROJ); for `V_APP`: `(head, nargs, the nargs argument ids)` | value id | the unique value with these fields | `intern`, `mk_app` | same | S (identity = syntactic identity of the value term, PO-2) |
| `lc` (65536 direct-mapped slots, round 5) | `(inst + 1, node)`, `inst` = the frame's instance if the node has NF_LP, else 0 | value id | `eval` of that sort node / constant node with level arguments under any frame with that instance | `eval` | `eval` | S (exact key compare; the value is a function of the key, PO-37) |
| `cval` (array by cid) | cid | value id | the `V_CONST` value of the constant at the empty level list | `eval` | `eval` | S |
| `ft` frame intern | `(inst, mask, far, entries)` | frame id | unique frame | `fr_intern` | `fr_intern` | S |
| `far_tab` | `(value+1, next)` | cell id | unique far cell | `far_cons` | `far_cons` | S |
| `frc` (65536 direct-mapped slots) | `(src, pv, m, push, lp)` | frame id | result of `fr_make_slow` on that key | `fr_make` | `fr_make` | S (exact key compare; value is a pure function of the key) |
| `ev` | `(frame, node)` packed in 64 bits | value id | the eagerly built spine of application `node` under `frame` | `eval` strict branch | same | S |
| `org` (array by value id) | value id | `(frame, node)` packed in 64 bits or 0 | this value is exactly `node` evaluated under `frame` by the strict rule (first such pair seen) | `eval` strict branch | `same_closure` | S (PO-5, PO-6) |
| `red` (array by value id) | value id | value id or 0 | `unfold(v)` returned this | `unfold` | `unfold` | S (must be the delta reduct) |
| `Val.unf` | `V_CONST` value | value id | `eval(val_node, root(inst(lps, us)))` | `unfold` | `unfold` | S |
| `VMemo.wcc` (APP/PROJ/THUNK) | value | value | `v` whnf-core-reduces (cheap) to it; equal to `v` means "stuck" | `whnf_core_run` | `whnf_core`, `whnf_core_run` | S as an equation; the "stuck" reading is P |
| `VMemo.wcc` (PI/LAMTY) | value | value | evaluated domain | `pi_dom` | `pi_dom` | S |
| `VMemo.w` (APP/PROJ/THUNK/CONST) | value | value | `v` reduces to it (whnf); itself = stuck | `whnf` | `whnf` | S as an equation; "stuck" is P |
| `VMemo.w` (LAMTY) | value | value | type of the lambda body under the frame extended with the canonical variable | `pi_cod` | `pi_cod` | S |
| `VMemo.ty` | value | value | `infer_val(v)` (infer-only grade) | `infer_val` | `infer_val` | S |
| `VMemo.uf` | value | parent value | union-find forest; same class ⇒ convertible, unconditionally | `union`, `find` (path halving) | `find`, `uf_eq` | S (PO-23) |
| `Val.flags & VF_CLASS` | value | 1/2 | 1: the value is a proof (its type's type is `Sort 0` up to level equivalence); 2: it is not | `fast_class`, `is_proof` | same | 1 is S (enables proof irrelevance and K); 2 is P except that it enables UP propagation in `arg_flags` |
| `Val.flags & VF_FULL` | value | bit | `infer_val_full(v)` succeeded | `infer_val_full` | same | S (skips re-checking) |
| `tyt` | `(frame, node)` packed in 64 bits, `frame` = the frame trimmed for `node` | `2 * type value + full` | `infer(node, frame, ·)` returned that type; bit 0: the full check of every subterm succeeded | end of `infer` (composite nodes only) | start of `infer`: a hit needs `full` bit set or a non-full request | S (PO-17) |
| `pos` | `(min(a,b), max(a,b))` packed | 1 or 2 | 1: `conv_main(a,b,fl)` returned true with ST in `fl`; 2: it returned true without ST | `conv_t` on success | `conv_t`: 2 answers every query, 1 answers queries with ST | S (PO-21, PO-22) |
| `neg` | same key | 1 or 2 | 1: a query with ST returned false; 2: a query without ST returned false (and `eager` was off) | `conv_t` on failure when `!eager` | `conv_t` when `!eager`: 1 answers every query false; 2 answers queries without ST false | P (only rejects) |
| `spf` | pair key as `pos` | 1 | the same-head argument comparison for this pair of spines was tried and did not succeed (including: budget ran out) | `lazy_delta` | `lazy_delta` | P |
| `guard_ok` | `(V_CONST value of the structure head, field+1)` | 1 | the projection guard for this structure, at these levels, for this field passed | `check_proj_guard` | same | S (PO-19) |

### 2.2 Persistent tables

| Name | Key → value | Meaning | Class |
|---|---|---|---|
| `lv_map` | `(tag,a,b)` → level | structural interning | S |
| `lv_tree` | level → tree | cache for `is_equiv` | S |
| `lveq_memo` | `(min,max)` level pair → bool | result of `klevel::is_equiv` | S (true entries), P (false) |
| `ll_map` | content → list id | list interning | S |
| `inst_map` | `(lps, us)` → instance | interning | S |
| `linst_memo` | `(inst, level+1)` → level+1 | `linst(level, inst)`. Round 6: emptied at a flush when grown past 2^20 slots (results are interned, so nothing else changes) | S |
| `lsinst_memo` | `(inst, list+1)` → list+1 | `lsinst(list, inst)`; emptied as `linst_memo` | S |
| `lv_conv`, `ls_conv` | persistent front-end handle → level / list | front-end memo | S |
| `amap`, `emap[tag]` | persistent term handle → node | `cv_node` memo | S |
| `cmap` | name word → cid | | S |
| `cinfo[c]` lazy fields | `kind`, record fields, `tbl`, `pd_state` | loaded once, never invalidated | S (relies on environment monotonicity, PO-30) |
| `nat_map`, `blob_map` | content → index | literal interning | P for soundness (distinct ids are only used to answer `false`), but identity of equal literals is used for `true` via value identity, which is trivially sound |
| `pin_pool` | - | nodes of nested-rule pins | S |
| `Pins` | - | cids of trusted names | S (PO-14, PO-15) |

Scratch: `fbuf` (frame build buffer), per-call `HashMap` memo in `subst`, `trail` vectors in
`whnf`/`whnf_core_run`, `whist`/`Cnt` (diagnostics).

Table primitives as built: `Tab64` open addressing `u64 -> u32` with key 0 and value 0
reserved as "absent" (all keys above are non-zero by construction because value/frame/
instance ids in the high half are non-zero or the low half is offset by one); `ITab` open
addressing storing `(hash32 << 32) | id`, equality decided on the stored record.

---------------------------------------------------------------------------------------------

### 3. Algorithms

Recursion in the Rust code is native and unbounded: `conv_t`/`whnf`/`infer`/`iota` are
mutually recursive, and `eval`/`force_app`/`apply_all`, `eval_n`, `subst_go`,
and the level functions recurse along spines or trees. A re-implementation needs explicit
stacks for all of them.

### 3.1 Levels

```
lv_mk(tag, a, b):            intern on (tag,a,b); flags as in 1.1; no simplification
lv_succ(a)        = lv_mk(SUCC, a, 0)
lv_is_zero(l)     = l.flags & LF_ZERO
lv_never_zero(l)  = SUCC: true | MAX: nz(a) or nz(b) | IMAX: nz(b) | else false
zeroness(l) : none | some(set of parameter names)
   ZERO  -> some({})            SUCC -> none          PARAM p -> some({p})
   MAX   -> both some: union; else none               IMAX -> zeroness(b)
   -- none: never zero; some(ps): zero exactly when every parameter in ps is zero
zero_where_zero(s, u) =  zeroness(s) = none  or
                         (zeroness(u) = some(qs) and zeroness(s) = some(ps) and qs ⊆ ps)
   -- "u is zero at every assignment where s is"
zclass(l) = 1 if zeroness(l) = some({}) else 2
lv_eq(a, b):
   if a == b: true
   else memo lveq_memo[(min,max)]; compute klevel::is_equiv(tree(a), tree(b))
   -- is_equiv (external, kernel/level.rs): syntactic equality, then a flattened max
   -- comparison, then comparison of guarded normal forms; contract: true iff the two
   -- levels agree at every assignment of naturals to parameters.
lvs_eq(x, y): same id, or same length and lv_eq pointwise
linst(l, inst):
   if inst == 0 or not (l.flags & LF_PARAM): return l
   memo linst_memo
   PARAM p : i = first position of p in inst.lps;
             if found and i < len(inst.us): inst.us[i] else l
   SUCC a  : lv_mk(SUCC, linst(a), 0)
   MAX/IMAX: lv_mk(tag, linst(a), linst(b))
lsinst(ls, inst): if inst == 0 or not ls.has_param: ls; else memo; pointwise linst, re-intern
ll_levels(xs): intern list with has_param = any LF_PARAM
```

There is no level normal form in the engine; `imax(u1,u2)` built by inference is stored as
written. All semantic level reasoning is `lv_eq`, `zeroness`, `zero_where_zero`, the
`LF_ZERO` flag and `lv_never_zero` (the last two are sufficient conditions only).

### 3.2 Frames

```
fr_lookup(f, i):                                  -- 0 = absent
   if i < 63: m = mask(f)
              if bit i of m clear: return 0
              return entry[f][ popcount( (m & LOW63) >> (i+1) ) ]
   else: return far_lookup(far(f), i - 63)

far_cons(v, next):                                -- interned on (v, next)
   len = len(next)+1 (len(0) = 0); vd = max(vd(next), v == 0 ? 0 : vals[v].vd)
   jump = next
   if next != 0 and next.jump != 0:
       j = next.jump; jj = j.jump
       if len(next) - len(j) == len(j) - len(jj): jump = jj      -- len(0) = 0
   new cell [v, next, jump, len, vd]

far_lookup(c, k):
   if c == 0 or k >= len(c): return 0
   t = len(c) - k
   loop: if len(c) == t: return value(c)
         if jump(c) != 0 and len(jump(c)) >= t: c = jump(c) else c = next(c)

fr_intern(inst, m, far, entries):
   look up exact (inst, m, far, n, entries); if found return it
   vd = max(far == 0 ? 0 : fc[far].vd, max over entries of vals[e].vd)
   append [inst, vd, m lo, m hi, far, n, entries...]; return its offset

fr_root(inst) = fr_intern(inst, 0, 0, [])

-- The frame for a node with mask m and NF_LP flag lp, read out of `src`:
--   push = 0: same binder depth as src
--   push = 1: one more innermost binding pv (new index 0; src indices shift by one)
--   push = 2: one more innermost binding that the node does not use (not stored)
fr_make(src, m, lp, push, pv):
   sm = mask(src)
   if push == 0 and m == sm and (lp or inst(src) == 0): return src
   [frc: return cached result for (src, pv, m, push, lp) if present; else compute and store]
   inst = lp ? inst(src) : 0
   off  = (push == 0) ? 0 : 1
   far  = 0
   if m & OVF:
       far = far(src)
       if off == 1:
           v62 = (bit 62 of sm) ? entry[src][0] : 0
           if v62 != 0 or far(src) != 0: far = far_cons(v62, far(src))
       if far == 0: m = m & LOW63
   buf = []
   for i = 62 downto 0 where bit i of m is set:
       if off == 1 and i == 0:
           if push == 1: buf.append(pv)
           else: ERR(internal "skipped binding is used")
       else:
           x = fr_lookup(src, i - off)            -- always an index < 63
           if x == 0: clear bit i of m            -- absent in src: the node cannot use it
           else: buf.append(x)
   return fr_intern(inst, m, far, buf)
-- As built in round 5 the same result is computed without the buffer: with
--   take = ((m & LOW63) >> off) & (sm & LOW63)        -- wanted bindings the source has
--   fm   = (far != 0 ? OVF : 0) | (take << off) | (off == 1 and bit 0 of m ? 1 : 0)
-- the entries (source entries of `take` by decreasing index, located by
-- popcount((sm & LOW63) >> (i + 1)); then pv) are written past the END of `fw`, hashed while
-- written, and looked up in `ft`; a hit leaves `fw` unchanged, a miss writes the header in front
-- and commits the words (`fr_commit`).  `fr_make` itself is: the "same frame" test, then the
-- direct-mapped cache `frc`, then this construction.

-- (round 5) The frame for a node with mask m WITHOUT the overflow bit under `src` extended
-- with k bindings pend[0..k) (outermost first; pend[j] = 0 marks a binding known to be unused):
fr_make_n(src, m, lp, pend):
   k == 0: fr_make(src, m, lp, 0, 0)
   k == 1: bit 0 of m ? fr_make(src, m, lp, 1, pend[0]) : fr_make(src, m, lp, 2, 0)
   else:   take = (k >= 63) ? 0 : (m >> k) & (mask(src) & LOW63)
           low  = (k >= 63) ? m : m & (2^k - 1)
           fm   = (take << k) | low
           entries = [source entry of index i | bit i of take, decreasing i]
                  ++ [pend[k-1-i] | bit i of low, decreasing i]      -- a 0 here: ERR(internal)
           intern (lp ? inst(src) : 0, fm, far = 0, entries)         -- no frc entry
-- Equal, as a frame, to opening the k binders one at a time and trimming for m (PO-34).

-- A frame from explicit bindings vs (outermost first) for a node with mask m:
fr_build(inst, vs, m, lp):
   inst = lp ? inst : 0; len = |vs|; far = 0
   if m & OVF and len > 63: for k = 0 .. len-64: far = far_cons(vs[k], far)
   else: m = m & LOW63
   buf = []
   for i = 62 downto 0 where bit i of m set:
       if i >= len: clear bit i else buf.append(vs[len-1-i])
   return fr_intern(inst, m, far, buf)

-- Frame for a binder body under env extended with v:
open(body, env, v):
   m = nmask[body]; lp = NF_LP(body)
   if bit 0 of m clear: return fr_make(env, m, lp, 2, 0)      -- v is dropped
   else:                return fr_make(env, m, lp, 1, v)
```

Consequences: (a) a frame holds exactly the bindings its node's mask asks for and its source
has; (b) the level instance is kept only for nodes with NF_LP; (c) two evaluations of the same
node under environments that agree on the node's (over-approximated) free variables, on the
far list, and (if NF_LP) on the instance yield the same frame id.

### 3.3 Values, eval, apply

```
intern(tag, a, b, k):                -- every tag except V_APP
   look up (tag,a,b) (and head == k if tag == V_PROJ); if found return
   (vd, head) = VAR: (a+1, 0) | LAM/PI/LAMTY/THUNK: (fw[b].vd, 0) | PROJ: (vals[b].vd, k) | else (0, 0)
   append Val{a,b,head,vd,unf=0,tag,flags=0,nargs=0}, VMemo{0,0,0,0}

mk_app(f, more):                     -- neutral application; f is not V_LAM and not V_THUNK
   if more is empty: return f
   (head, off, n0) = (tag(f) == V_APP) ? (f.head, f.a, f.nargs) : (f, 0, 0)
   if n0 + |more| > 65535: poison = true; more = more[0 .. 65535 - n0); if empty: return f   -- 1.8
   n = n0 + |more|
   look up the V_APP with this head, nargs == n and arguments sp[off..off+n0) ++ more; if found return
   if n0 > 0 and off + n0 == |sp|:  noff = off                      -- f's arguments end the pool
   else:                            noff = |sp|; sp.append(sp[off..off+n0))
   sp.append(more)
   append Val{a = noff, b = last(more), head, vd = max(vd(f), vd of each of more),
              unf = 0, tag = V_APP, flags = 0, nargs = n}, VMemo{0,0,0,0}

app_args(v) = sp[v.a .. v.a + v.nargs) for V_APP, [] otherwise;  args_of = a copy;  arg_at(v, i) = sp[v.a + i]
prefix(v, k) = v if k >= nargs(v); head(v) if k == 0; else mk_app(head(v), app_args(v)[0..k))
fresh(vd, ty) = intern(V_VAR, max(vd, vals[ty].vd), ty, 0)
mk_small(n: u64) = n < 2^32 ? intern(V_NAT, n) : intern(V_BIG, big_mk(n))
mk_nat(n: Nat)   = same normalisation

eval(n, env):                        -- no reduction (see below)
   BVAR i : v = fr_lookup(env, i); if v == 0: ERR(internal "loose bound variable"); return v
   SORT l, or CONST c ls with ls not the empty list (NM_LC):
            inst = NF_LP(n) ? inst(env) : 0
            v = lc[(inst + 1, n)]; if present return it              -- direct-mapped, exact key
            v = SORT: intern(V_SORT, linst(l, inst)) | CONST: intern(V_CONST, c, lsinst(ls, inst))
            lc[(inst + 1, n)] = v; return v
   CONST c with the empty list (NM_CC): v = cval[c]; if v == 0: v = cval[c] = intern(V_CONST, c, 0); return v
   NAT/BIG/STR/BYTES : the literal value with the same payload
   PROJ s e i : intern(V_PROJ, s, eval(e, env), i)
   APP / LAM / PI / LET:
       f = fr_make(env, nmask[n], NF_LP(n), 0, 0)
       if tag == APP:                                         -- NM_STRICT = 1
           h = n.c                                            -- the head node of the spine (1.4)
           ok = h is CONST or PROJ
                or (h is BVAR i and hv = fr_lookup(f, i) != 0
                    and vals[hv].tag not in {V_LAM, V_THUNK})
           if ok:
               if ev[(f,n)] != 0: return it
               v = force_app(n, f)
               ev[(f,n)] = v
               if org[v] == 0: org[v] = (f,n)                 -- first origin wins
               return v
       return intern(LAM -> V_LAM | PI -> V_PI | else V_THUNK, n, f)

eval_n(n, src, pend):                -- (round 5) n under src extended with pend (as fr_make_n)
   pend empty: eval(n, src)
   BVAR i : i < k ? pend[k-1-i] : fr_lookup(src, i - k);  0 -> ERR(internal)
   SORT, CONST, literals: eval(n, src)                        -- only the instance of src is read
   PROJ s e i : intern(V_PROJ, s, eval_n(e, src, pend), i)
   APP / LAM / PI / LET : eval(n, fr_make_n(src, nmask[n], NF_LP(n), pend))
   -- precondition: no compound node met has the overflow bit in its mask (callers test the root;
   -- the mask of a subnode of a node without the overflow bit has none either, within one binder
   -- level; PROJ subjects and the like are at the same level)

force_app(n, fr):                    -- the application spine n = h a1 .. ak, head forced
   if n is not APP: return eval(n, fr)
   f = eval(h, fr); vi = eval(ai, fr) for i = 1..k; return apply_all(f, [v1..vk])

apply(vf, va):                       -- one argument
   if tag(vf) == V_THUNK: vf = whnf_core(vf, cheap = true)
   if tag(vf) == V_LAM: body = node(vf).b
                        return eval(body, open(body, frame(vf), va))      -- beta
   return mk_app(vf, [va])

apply_all(f, args):                  -- args in order
   i = 0
   while i < |args|:
       if tag(f) == V_THUNK: f = whnf_core(f, cheap = true)
       if tag(f) == V_LAM:
           b = node(f).b; j = 1
           (NM_MBETA) while i + j < |args| and b is a LAM node: b = b.b; j += 1
                      if j > 1 and nmask[b] has the overflow bit: b = node(f).b; j = 1
           fr = (j == 1) ? open(b, frame(f), args[i]) : fr_make_n(frame(f), nmask[b], NF_LP(b), args[i..i+j))
           f = eval(b, fr); i += j                            -- j beta steps at once
       else:
           return mk_app(f, args[i..])                        -- neutral: one spine
   return f

reapply(h, old) = apply_all(h, app_args(old))
```

In the strict branch with `NM_STRICT=1` the head is a constant, a projection value, or a
frame value that is not a lambda or thunk, so `apply_all` never fires beta and never forces: the
result is ONE spine `mk_app(head, [a1..ak])` with each `ai = eval(arg_i)` (if the head value is
itself a spine, the spine is extended). Arguments are themselves thunks or eager spines. Delta,
iota, projection reduction are never performed by `eval`. A type computed at the canonical
variable of a lambda type is instantiated by `subst` (3.9), which builds a raw spine (1.7)
where the replaced variable headed a spine below the root.

The multi-binder beta step is the composition of `j` single steps: the intermediate closures
`V_LAM(λx2.., frame + a1)` are not created and the intermediate frames are not built; the final
frame is the one `open` would have produced after `j` steps (PO-34).

### 3.4 whnf-core and whnf

```
whnf_core(v, cheap):
   if tag(v) not in {APP, PROJ, THUNK}: return v
   cur = (vm[v].wcc != 0) ? vm[v].wcc : whnf_core_run(v)
   if cheap: return cur
   loop:                                     -- non-cheap: also unblock a projection head by full whnf
       h = head_of(cur); if tag(h) != V_PROJ: return cur
       c = whnf(subject(h))
       x = reduce_proj_core(struct(h), field(h), c)
       if x == none: return cur
       cur = whnf_core(reapply(x, cur), cheap = true)

whnf_core_run(v):
   cur = v; trail = []
   loop: if tag(cur) not in {APP, PROJ, THUNK}: break
         if vm[cur].wcc != 0: cur = vm[cur].wcc; break
         nx = core_step(cur); if nx == none: break
         trail.append(cur); cur = nx
   if tag(cur) in {APP, PROJ, THUNK}: vm[cur].wcc = cur          -- stuck
   for x in trail: vm[x].wcc = cur                               -- (NM_UF=2: union(x, cur))
   return cur

core_step(cur):
   THUNK over APP node n, frame f : some(force_app(n, f))        -- forces the head, fires beta
   THUNK over LET node (ty, val, body), frame f:                 -- zeta
        vv = eval(val, f); some(eval(body, open(body, f, vv)))
   APP, head h:
        h is V_LAM or V_THUNK : some(reapply(h, cur))            -- (round 6) a raw spine is forced HERE only:
                                                                 -- apply_all(h, args) forces a thunk head, fires beta
        h is V_CONST with kind K_REC : iota(cur)                 -- some/none
        h is V_PROJ : hp = whnf_core(h, cheap); if hp != h: some(reapply(hp, cur)) else none
        else none
   PROJ s subj i: c = whnf_core(subj, cheap); reduce_proj_core(s, i, c)     -- some/none
   else none

whnf(v):
   if whnf-tag(v): return v
   if vm[v].w != 0: return it
   cur = v; trail = []
   loop: if whnf-tag(cur): res = cur; break
         if vm[cur].w != 0: res = vm[cur].w; break
         e1 = whnf_core(cur, cheap = false)
         if e1 != cur: trail.append(cur); cur = e1; continue
         e2 = reduce_nat(cur)
         if e2 != none: trail.append(cur)
                        if e2 is a nat literal: res = e2; break
                        cur = e2; continue
         e2 = unfold(cur)
         if e2 != none: trail.append(cur); cur = e2 else: res = cur; break
   if not whnf-tag(res): vm[res].w = res
   for x in trail: vm[x].w = res                                 -- (NM_UF=2: union)
   return res
```

Memo entries are written only when the loop completes; an `ERR` (including a probe running
out of fuel) leaves no entry.

### 3.5 Delta

```
unfoldable(v):            -- some(rank, regular, cid) / none
   h = head_of(v); need tag(h) == V_CONST, kind(h.cid) == K_DEFN, nlps == len(h.levels)
unfold(v):
   same test, else none
   if red[v] != 0: return some(red[v])
   burn()                                    -- one unit of probe fuel; ERR if exhausted
   body = h.unf; if body == 0: body = eval(cinfo.val, fr_root(inst_mk(lps, h.levels))); h.unf = body
   r = reapply(body, v); red[v] = r; return some(r)
burn(): if fuel != MAX: if fuel == 0: probe_out = true; ERR(internal "probe budget"); fuel -= 1
```

Only `K_DEFN` is unfolded (any hint, including opaque-hint definitions at rank 0).
`K_THM` is never unfolded.

### 3.6 Projection reduction

```
reduce_proj_core(s, i, c):                   -- c: the reduced subject
   c is V_STR blob:
        if s == pins.String and i == 0 and str_lit and str_table_ok():
             return some(intern(V_BYTES, blob(utf8(code points))))
        else none
   c is V_BYTES blob:
        if s == pins.ByteArray and i == 0 and byte_lit_stored and byte_table_ok():
             return some(  Array.mk.{0} UInt8 (list_of [UInt8.ofNat b | b in bytes])  )
        else none
   c is APP or CONST with head V_CONST(k, us):
        need tbl(s) loaded, k == tbl.ctor, i < tbl.nf, nargs(c) == tbl.np + tbl.nf,
             len(us) == len(tbl.lps), kind(k) == K_CTOR, cinfo[k].pi_arity >= nargs(c)
        return some(arg_at(c, tbl.np + i))
   else none

str_table_ok():  tbl(String): ctor == String.ofByteArray, np == 0, nf == 2, no level params
byte_table_ok(): tbl(ByteArray): ctor == ByteArray.mk, np == 0, nf == 1, no level params
list_of(elem_ty, of_nat, xs) = List.cons.{0} T (of_nat x1) (... (List.nil.{0} T))
        with each xi a V_NAT literal; built with intern(V_APP,...) directly
utf8(cps): standard 1-4 byte encoding by range (<0x80, <0x800, <0x10000, else 4 bytes);
        no validation of scalar values
```

### 3.7 Iota

```
iota(v):                                     -- v: V_APP spine whose head is V_CONST(rec, us), kind K_REC
   burn()
   (mi, rp, isk, nlps, lps, ar) = cinfo[rec]
   na = nargs(v)
   if na < mi+1 or len(us) != nlps or ar < mi+1: return none
   all = args_of(v); args = all[0 .. mi]; major0 = args[mi]
   major = prepare_major(rec, major0)
   mh = head_of(major); need tag(mh) == V_CONST and kind(mh.cid) == K_CTOR, else none
   cj = mh.cid; rl = the rule of rec with ctor == cj, else none
   if rl.body == 0: none
   margs = args_of(major); if |margs| != cinfo[cj].cnp + rl.nfields: none
   inst = inst_mk(lps, us)
   if NM_IOTA:
       cmp_lvls = (rl.fire == 0) ? [ linst(PARAM p, inst) | p in cinfo[cj].lps ]
                                 : lsinst(rl.lvls, inst)
       if iota_case3(isk, cinfo[cj].induct, cmp_lvls):
           -- certificates; any failure = none (stuck), errors propagate
           C1  lvs_eq(mh.levels, cmp_lvls)
           C2  fire == 1: need rl.pin_len == cnp; for k < cnp:
                              pv = eval(pin_k, fr_build(inst, args[0..rp), mask, lp))
                              conv(margs[k], pv)
               else:      need cnp <= mi+1; for k < cnp: conv(margs[k], args[k])
           C3  ct = eval(cinfo[cj].ty, fr_root(inst_mk(cinfo[cj].lps, mh.levels)))
               for a in margs (all, parameters and fields, in order):
                   need tag(ct) in {V_PI, V_LAMTY}            -- no whnf
                   ta = infer_val_full(a)                      -- may ERR
                   need conv_ty(ta, pi_dom(ct))
                   ct = pi_cod(ct, a)
           C4  if mi != rp:                                    -- the family has indices
                   ct = whnf_core(ct, cheap); rargs = args_of(ct); idx = args[rp .. mi)
                   need |rargs| >= cnp and |rargs| - cnp == |idx|
                   for k: conv(rargs[cnp+k], idx[k])
   vs = args[0 .. rp) ++ margs[cnp ..]                         -- outermost first
   r = eval(rl.body, fr_build(inst, vs, nmask[rl.body], NF_LP(rl.body)))
   if na > mi+1: r = apply_all(r, all[mi+1 ..])
   return some(r)

iota_case3(isk, induct, us):                 -- "the family may be a proposition here"
   if isk: false
   if kind(induct) != K_IND: true
   if cinfo[induct].never_zero and nlps(induct) == len(us): false
   if nlps(induct) == len(us): not former_never_zero_at(induct, us)
   else true

former_never_zero_at(t, us):
   if res_sort(t) != NONE: return zeroness(linst(res_sort, inst_mk(lps, us))) == none
   s = former_sort_walk(t, us); return s != none and zeroness(s) == none

former_sort_walk(t, us):                     -- sort reached by t's type after nparams+nidx binders
   cur = eval(ty(t), fr_root(inst_mk(lps, us)))
   repeat nparams+nidx times: w = whnf(cur); need Pi-like else none
                              x = fresh(vd(w), pi_dom(w)); cur = pi_cod(w, x)
   w = whnf(cur); return V_SORT ? some(level) : none

prepare_major(rec, major):
   if cinfo[rec].isk: return major_to_ctor(rec, major)          -- no whnf of the major at all
   me = major_to_ctor(rec, major)
   if is_ctor_app(me) and not (me is `Nat.succ x`): return me
   if major_is_proof(rec, me): return me                        -- a proof major is NOT reduced
   m0 = whnf(me)
   m1 = lit_to_ctor(m0)
   return major_to_ctor(rec, m1)

major_is_proof(rec, m):
   if rules_never_zero(rec): false           -- family of the first rule's ctor has never_zero
   fast_class(m) = 2: false | 1: true | else is_proof(m)

lit_to_ctor(v):                              -- only if nat_lit is established
   V_NAT 0 -> V_CONST Nat.zero | V_NAT n -> Nat.succ (V_NAT n-1) | V_BIG n -> Nat.succ (n-1)
   anything else unchanged                    -- strings/byte arrays are not converted

peek_ctor(v): if v is V_THUNK whose syntactic head is a constant of kind K_CTOR:
                  whnf_core(v, cheap) else v
is_ctor_app(v): head_of(v) is V_CONST of kind K_CTOR

major_to_ctor(rec, major):                   -- returns major unchanged when no rescue applies
   major = peek_ctor(major); if is_ctor_app(major): return major
   need rec has exactly one rule rl, kind(rl.ctor) == K_CTOR, t = its family, kind(t) == K_IND
   if isk:                                                      -- K
       tmaj = whnf(infer_val(major))
       need head_of(tmaj) = V_CONST(t, us) with len(us) == nlps(ctor); need cnp <= nargs(tmaj)
       fab = apply_all(V_CONST(rl.ctor, us), first cnp args of tmaj)
       if NM_KTY: need conv_ty(tmaj, infer_val(fab))
       need is_proof(major)
       return fab
   -- structure eta at the major
   need cinfo[t].eta, tbl(t) loaded, tbl.ctor == rl.ctor, lps(ctor) == lps(t) (same list id)
   tmaj = whnf(infer_val(major))
   need head_of(tmaj) = V_CONST(t, us), nargs(tmaj) == tbl.np, len(us) == nlps(t)
   fab = apply_all(V_CONST(tbl.ctor, us), args_of(tmaj))
   for j < tbl.nf: fab = intern(V_APP, fab, intern(V_PROJ, t, major, j))
   return fab
```

Notes. (1) In the K branch nothing checks the family is in Prop except `is_proof(major)`;
there is no test on the inductive itself. (2) The structure-eta branch has no "the type is not
a proposition" test and builds projection values without running the projection guard; for a
non-K family that may be in Prop the fabricated arguments then go through certificate C3,
whose `infer_val_full` runs the guard and raises `ERR` (not `none`) if it fails. (3) For K
recursors, if the rescue fails the major is never weak-head normalised. (4) Rule bodies are
evaluated under the recursor's level instance.

### 3.8 Literal acceleration

```
raw_nat(w):  V_NAT n -> n | V_BIG -> its value | V_CONST Nat.zero with empty levels -> 0 | none

reduce_nat(e):                               -- none = not applicable
   need e = V_APP with nargs <= 2, head V_CONST c with the EMPTY level list (list id 0)
   nargs == 1:
       c == Nat.succ: need nat_lit; w = whnf(arg); n = raw_nat(w), else none
                      return literal n+1                        -- no size check
       c == ByteArray.size: w = whnf(arg); if w is V_BYTES and byte_lit_stored:
                      return literal length; else none
       else none
   nargs == 2:
       c == ByteArray get-as-Nat: wa = whnf(arg1) must be V_BYTES; i = raw_nat(whnf(arg2));
                      need byte_lit_stored; return literal (i < length ? byte i : 0)
       c is the op-th pinned binary operation, else none
       need nat_lit                                             -- round 4
       wa = whnf(arg1); if raw_nat(wa) == none: none
       wb = whnf(arg2); if raw_nat(wb) == none: none
       both < 2^32 and op in {add, sub (truncated), mul, div (x/0 = 0), mod (x%0 = x),
            land, lor, xor, shiftRight (0 if y >= 64)}: 64-bit arithmetic, mk_small
       both < 2^32 and op in {beq, ble}: V_CONST Bool.true / Bool.false
       otherwise bignum:
            add, sub, mul: ERR(numeral too big) if the result exceeds max_nat_size bytes
            pow: ERR if exponent > 2^32-1; ERR if base > 1, exponent != 0 and
                 size_bytes(base) > max_nat_size / exponent
            shiftLeft: if a != 0: ERR if b > 2^32-1; ERR if size_bytes(a) + (b >> 3) + 1 > max_nat_size
            beq, ble -> Bool constants; div, mod, gcd, land, lor, xor, shiftRight unchecked
reduce_nat_probe(e): if a probe is already running: reduce_nat(e)
                     else fuel = NM_NATOPEN; r = reduce_nat(e); fuel = MAX;
                          ERR caused by the budget -> none (probe_out reset); other ERR propagate
```

`Nat.succ` and (since round 4) the binary operations are gated on `nat_lit`; a binary operation
fires when the head is the pinned cid with no levels and both arguments read as naturals (a
literal or `Nat.zero`). The engine does not test that the operation is a stored certified
definition: the old path refuses any record at such a name that is not one
(`adv/natadd-axiom.ndjson`: rejected by stock and by the prototype).
Size-limit violations are errors (the declaration is rejected), also inside speculative
comparisons.

Types of literals (`infer`): Nat literal → `V_CONST Nat` if `nat_lit`, else `ERR`; big
literal additionally `ERR` if it exceeds `max_nat_size` bytes; string → `String` if `str_lit`
and `str_table_ok`, else `ERR(not implemented)`; byte array likewise with `ByteArray`.

### 3.9 Inference

```
ensure_sort(t): w = (t is V_SORT) ? t : whnf(t); V_SORT ? level : ERR(sort expected)
ensure_pi(t):   t Pi-like ? t : (w = whnf(t); Pi-like ? w : ERR(function expected))
pi_dom(w):      memo vm[w].wcc; eval(node(w).a, frame(w))                  -- w Pi-like
pi_cod(w, x):
   body = node(w).b
   V_PI:    return eval(body, open(body, frame(w), x))
   V_LAMTY: d = pi_dom(w); xc = fresh(vd(w), d)                -- the canonical variable
            t = vm[w].w; if t == 0: t = infer(body, open(body, frame(w), xc), full=false); vm[w].w = t
            if x == xc or x == 0: return t
            NM_SUBST = 2 (default, variant A): return subst(t, xc, x)
            NM_SUBST = 0 (variant B): return infer(body, open(body, frame(w), x), full=false)
const_type(c, ls): kind NONE -> ERR(unknown constant; `sorryAx`: not implemented)
                   len(ls) != nlps -> ERR(levels)
                   eval(ty(c), fr_root(inst_mk(lps, ls)))

infer(n, env, full):                         -- type of node n under env
   BVAR i : v = fr_lookup(env, i) (0 -> ERR internal); return infer_val(v)
   SORT l : V_SORT(succ(linst(l, inst(env))))
   CONST  : infer_val(eval(n, env))            -- round 5: const_type through the value memo vm.ty
   literals: as in 3.8
   APP/LAM/PI/LET/PROJ:
       f = fr_make(env, nmask[n], NF_LP(n), 0, 0)
       r = tyt[(f,n)]; if r != 0 and (r & 1 or not full): return r >> 1
       t = case n of
         APP : infer_app(n, f, full)
         LAM dom body:
               if full: ensure_sort(infer(dom, f, true))
                        d = eval(dom, f); x = fresh(vd(f), d)
                        infer(body, open(body, f, x), true)     -- result discarded
               intern(V_LAMTY, n, f)                            -- in both modes
         PI dom body:
               u1 = ensure_sort(infer(dom, f, full))
               d = eval(dom, f); x = fresh(vd(f), d)
               u2 = ensure_sort(infer(body, open(body, f, x), full))
               V_SORT(lv_mk(IMAX, u1, u2))
         LET ty val body:
               if full: ensure_sort(infer(ty, f, true)); vt = infer(val, f, true)
                        if not conv_ty(vt, eval(ty, f)): ERR(let value)
               vv = eval(val, f)
               infer(body, open(body, f, vv), full)             -- body typed with the VALUE bound
         PROJ s e i:
               tp = infer(e, f, full); subj = eval(e, f); infer_proj(s, i, tp, subj)
       tyt[(f,n)] = (t << 1) | full
       return t

check_arg(a, ta, d):                         -- the application rule's comparison
   if ta != d:
       saved = eager; if a is `eagerReduce _ _` (App(App(Const eagerReduce,_),_)): eager = true
       ok = conv_ty(ta, d); eager = saved
       if not ok: ERR(application type mismatch)

infer_app_step(ft, a, f, full):              -- one argument at a type VALUE (round 4's rule)
   w = ensure_pi(ft)
   if full: ta = infer(a, f, true); check_arg(a, ta, pi_dom(w))
   body = node(w).b
   va = (bit 0 of nmask[body] clear) ? 0 : eval(a, f)          -- argument not even evaluated
   return pi_cod(w, va)

infer_app(n, f, full):                       -- n = h a1 .. ak; inner spine nodes are not memoised
   t = infer(h, f, full)
   tel = false                               -- tel: the current type is (Pi node pn, frame pf, pend)
   for a in a1 .. ak:
       if tel and (pn is not a PI node or nmask[pn.b] has the overflow bit or |pend| == 16):
           t = eval_n(pn, pf, pend); tel = false               -- materialise the type value
       if not tel:
           (NM_TEL) w = ensure_pi(t)
                    if tag(w) == V_PI and neither nmask[node(w)] nor nmask[node(w).b] has the
                       overflow bit: tel = true; pn = node(w); pf = frame(w); pend = []
           if not tel: t = infer_app_step(t, a, f, full); continue
       -- telescope step: pn = Pi dom body, read under pf extended with pend
       if full: ta = infer(a, f, true); d = eval_n(pn.a, pf, pend); check_arg(a, ta, d)
       va = (bit 0 of nmask[pn.b] clear) ? 0 : eval(a, f)
       pend.append(va); pn = pn.b
   if tel: t = eval_n(pn, pf, pend)
   return t
-- The telescope form creates no V_PI value and no frame per argument: a frame is built only for
-- a compound domain node (when `full`) and for the result.  It computes exactly the values the
-- step rule computes: d = pi_dom of the Pi closure the step rule would hold, and the result is
-- the value pi_cod would return after the last argument (PO-35).

tel_apply(t, args):                          -- type of a value of type t applied to VALUES args
   i = 0
   while i < |args|:
       w = ensure_pi(t)
       if NM_TEL and tag(w) == V_PI and nmask[node(w)] has no overflow bit:
           pn = node(w); j = 0
           while pn is a PI node and i + j < |args| and nmask[pn.b] has no overflow bit: pn = pn.b; j += 1
           if j > 0: t = eval_n(pn, frame(w), args[i..i+j)); i += j; continue
       t = pi_cod(w, args[i]); i += 1
   return t

infer_proj(sn, i, tp, subj):                 -- tp: type of the subject
   te = whnf(tp); h = head_of(te); need V_CONST(t, us) else ERR
   need tbl(t) with i < |bodies| else ERR; need t == sn else ERR
   need nargs(te) == tbl.np else ERR; need len(us) == len(tbl.lps) else ERR(not implemented)
   check_proj_guard(h, t, us, i)
   return eval(tbl.bodies[i], fr_build(inst_mk(tbl.lps, us), args_of(te) ++ [subj], mask, lp))

check_proj_guard(hval, t, us, idx):          -- memo guard_ok[(hval, idx)]
   need kind(t) == K_IND else ERR
   rs = cinfo[t].res_sort
   gs = if rs != NONE:  need len(us) == nlps(t) else ERR(prop)
                        l = linst(rs, inst_mk(lps(t), us))      -- round 4: instantiated (NM_GUARDI)
                        (zeroness(l) == none ? none : some(l))
        else: s = former_sort_walk(t, us) (none -> ERR)
              (zeroness(s) == none ? none : some(s))
   if gs = some(g):
       ct = eval(ty(tbl.ctor), fr_root(inst_mk(lps(ctor), us)))
       open tbl.np binders at fresh variables (each step needs tag V_PI, else ERR)
       rows = []
       for field j = 0, 1, ..., idx (walking the field binders):
           need tag(ct) == V_PI else ERR; d = pi_dom(ct)
           if j == idx: rows.append(d); stop
           if the codomain node mentions the bound variable (bit 0 of its mask): rows.append(d)
           ct = pi_cod(ct, fresh(vd(ct), d))
       for d in rows: w = whnf(infer_val(d)); need V_SORT u else ERR
                      need zero_where_zero(g, u) else ERR(prop)
   guard_ok[(hval, idx)] = 1

infer_val(v):                                -- infer-only grade; memo vm[v].ty
   SORT l -> V_SORT(succ l) | literals as 3.8 | CONST -> const_type | VAR -> its type field
   LAM  -> intern(V_LAMTY, node, frame)
   PI, THUNK -> infer(node, frame, full=false)
   LAMTY -> u1 = ensure_sort(infer_val(pi_dom(v))); xv = fresh(vd(v), pi_dom(v))
            u2 = ensure_sort(infer_val(pi_cod(v, xv))); V_SORT(imax(u1,u2))
   APP h; a1..ak -> tel_apply(infer_val(h), [a1..ak])           -- argument types not looked at;
                                                                -- no memo for the prefixes
   PROJ s subj i -> infer_proj(s, i, infer_val(subj), subj)

infer_val_full(v):                           -- full grade; flag VF_FULL
   if VF_FULL: return infer_val(v)
   THUNK, PI -> infer(node, frame, true)
   LAM -> infer(node, frame, true); V_LAMTY(node, frame)
   APP h; a1..ak -> t = infer_val_full(h)
              for x in a1..ak: w = ensure_pi(t); ta = infer_val_full(x)
                               if not conv_ty(ta, pi_dom(w)): ERR(application type mismatch)
                               t = pi_cod(w, x)
   PROJ -> infer_val_full(subject); infer_val(v)
   LAMTY -> infer(node, frame, true); infer_val(v)               -- round 4: the lambda is checked
   SORT, literals, CONST, VAR -> infer_val(v)                   -- const_type / literal checks only
   set VF_FULL

subst(t, xc, a):                             -- t with the variable value xc replaced by a (round 6, variant A)
   l = level(xc); if vd(t) <= l: return t
   memo = {}                                                   -- per call
   if t is APP(h; a1..ak):                                     -- the ROOT, and only the root:
       return apply_all(go(h), [go(a1)..go(ak)])               --   forces a thunk head, fires beta (the head of a type)
   return go(t)
   go(v):                                                      -- pure: no forcing, no beta, no whnf
       v == xc -> a                                            -- identity of value ids
       vd(v) <= l -> v
       memo hit -> it
       VAR(l', ty) -> ERR(internal)                            -- not reached on any input
       APP(h; a1..ak) -> mk_app(go(h), [go(a1)..go(ak)])       -- a raw spine if go(h) is V_LAM or V_THUNK;
                                                               -- one longer spine if go(h) is a spine (raw or not)
       PROJ(s, subj, i) -> intern(V_PROJ, s, go(subj), i)
       LAM/PI/LAMTY/THUNK(node, fr) -> same tag and node over
              fr_intern(inst(fr), mask(fr), far', [go(e) | e in entries(fr)])
              where far' = the far list with go applied to every cell whose suffix vd > l
       else v
```

The exact rule of round 6 (variant A; this is what the proof formalises).
* What is built. `go` maps `APP(h; a1..ak)` to the hash-consed spine with head `go(h)` and
  arguments `go(ai)`, whatever `go(h)` is. If `go(h)` is a `V_LAM` or `V_THUNK` the result is a
  raw spine (a `V_APP` with that head); if `go(h)` is itself a spine, raw or neutral, with head
  `h0` and arguments `bs`, the result is the spine `(h0; bs ++ [go(a1)..go(ak)])`.
* Readback. `rb(go(v)) = rb(v)[xc := rb(a)]` syntactically (application spines are flattened in
  the readback, so the extension case is the same term). At the root the result is
  `apply_all(go(h), args)`, which is related to that term by head reduction only.
* When it is forced. Only by `core_step` (3.4), i.e. when the raw spine is the value being
  weak-head reduced: the head of a term or type under `whnf_core` / `whnf`, a conversion side,
  a recursor major, a projection subject, a literal operand. The result of forcing is memoised
  in `vm.wcc` like a thunk's. Nothing looks inside a raw spine otherwise; `infer_val` types it
  as any spine (`tel_apply(infer_val(head), args)`, with `infer_val(V_LAM) = V_LAMTY`).
* No other code path reduces below a head (audit in Part A, A.2).

What `full` does: the type RETURNED is the same in both modes; `full` adds (a) the check
that binder domains and let types are sorts, (b) the check of every lambda body under a
fresh variable, (c) for each application, the full inference of the argument and the
comparison of its type with the domain, (d) the let-value type comparison. Non-full mode
never looks at argument types. `N_PI` computes both sorts in both modes.

Binder opening in inference always uses `fresh(vd(frame of the binder node), domain)`; the
canonical variable of a `V_LAMTY` is computed by the same formula from the same frame, so
the `tyt` entry of a lambda body and `vm[lamty].w` refer to the same variable.

### 3.10 Sort classes and proofs

Class of a value: 1 = proof (its type is a proposition), 2 = not a proof, 0 = unknown.

```
fast_class(v):                               -- memo VF_CLASS when non-zero
   SORT, PI, LAMTY, NAT, BIG, STR, BYTES -> 2
   CONST c us -> const_class(c, us)
   APP        -> fast_class(head)                              -- at any arity
   VAR(_, ty) -> applied_type_class(ty, 0)
   PROJ s _ i -> proj_class(s, i)
   THUNK, LAM (node, fr) -> term_class_node(node, fr)

const_class(c, us):   -- class of `c.{us} args` at any arity, from the stored type
   kind NONE or len(us) != nlps -> 0;   (memo pd_state when nlps == 0)
   type_class_node(ty(c), ty(c), inst_mk(lps, us), frame = 0)

type_class_node(root, t, inst, fr):  -- class of the MEMBERS of type node t (after its Pis)
   d = number of leading N_PI of t; t = what follows
   t is SORT -> 2
   t = h a1..an:
      h CONST (k, ls) -> head_type_class(k, lsinst(ls, inst), n)
      h BVAR i, i < d -> the i-th enclosing binder's domain node must be Π^n ... Sort l
                         syntactically; then zclass(linst(l, inst)); else 0
      h BVAR i, i >= d, fr != 0 -> v = fr_lookup(fr, i-d); v == 0 ? 0 : applied_type_class(v, n)
      else 0

head_type_class(k, ls, n):  -- members of `k.{ls} a1..an`
   kind NONE, len(ls) != nlps, n > pi_arity -> 0
   n == pi_arity: res_sort NONE -> 0; else zclass(linst(res_sort, inst_mk(lps, ls)))
   n <  pi_arity: the node after n Pis must be a SORT (it never is) -> effectively 0

applied_type_class(v, n):   -- members of `v a1..an`, v a type former value
   CONST -> head_type_class(c, ls, n)
   APP with head CONST -> head_type_class(c, ls, n + nargs)
   APP with head VAR(_, ty) -> var_applied_class(ty, n + nargs)
   VAR(_, ty) -> var_applied_class(ty, n)
   SORT, n == 0 -> 2
   PI (node, fr), n == 0 -> type_class_node(node, node, inst(fr), fr)
   THUNK over an APP node, n == 0 -> type_class_node(node, node, inst(fr), fr)
   else 0

var_applied_class(ty, n):   -- a variable of type ty applied to n arguments is a type
   ty SORT l, n == 0 -> zclass(l)
   ty PI (node, fr): after n syntactic Pis the node is SORT l -> zclass(linst(l, inst(fr)))
   else 0

term_class_node(n, fr):     -- class of the TERM n under fr, by its syntactic head
   walk: APP -> function part | LAM -> body (d += 1) | LET -> body (d += 1)
   CONST -> const_class | BVAR i: i < d -> 0; else fast_class(fr_lookup(fr, i-d)) (absent -> 0)
   SORT, PI, literals -> 2 | PROJ s _ i -> proj_class(s, i) | else 0

proj_class(s, i):           -- only the level-independent "never a proposition" answer
   field type node, Pis peeled: SORT -> 2;
   `k a1..an` with n == pi_arity(k), res_sort(k) != NONE, lv_never_zero(res_sort(k)) -> 2; else 0

is_prop_type(t): w = whnf(infer_val(t)); V_SORT l and lv_eq(l, 0)
is_proof(v): fast_class(v) = 1 -> true; 2 -> false;
             else r = is_prop_type(infer_val(v)); set VF_CLASS (1 or 2); r
```

Round 4, the strict reading used where an EQUATION is derived from the class:

```
strict_class(v):     -- 1: a proof at every level assignment; 2: at none; 0: unknown / at some
   VF_CLASS == 1 -> 1;  VF_NEVER -> 2
   else run fast_class(v) with zstrict = true:
        zclass(l) answers 0 (not 2) when zeroness(l) = some(non-empty set)
        a cached class 2 without VF_NEVER is recomputed; a strict 2 sets VF_NEVER
```

`zclass` returns 2 for a level that is zero only at some assignments: a term whose type lives
in `Sort u` for a parameter `u` is classified "not a proof", consistently with
`is_prop_type` (`lv_eq(l, 0)`).

### 3.11 Conversion

Flags (bit set): `ST`=1 "the caller asserts the two sides have the same type", `UP`=2 "a
positive verdict may be recorded as an unconditional equation (union-find)", `TY`=4 "both
sides are types". `TYF` = 7. `conv(a,b)` = `conv_t(a,b,0)`; `conv_ty(a,b)` = `conv_t(a,b,TYF)`.

```
uf_eq(a, b) = a == b or find(a) == find(b)
find(v): root with path halving;  union(a, b): link the root with the SMALLER id under the other

conv_t(a, b, fl):
 1 if a == b: true
 2 if find(a) == find(b): true
 3 key = (min(a,b), max(a,b)); p = pos[key]
   if p == 2 or (p == 1 and fl has ST): true
 4 if not eager: n = neg[key]; if n == 1 or (n == 2 and fl lacks ST): false
 5 r = conv_main(a, b, fl)                   -- ERR propagates, nothing recorded
 6 if r: if p != 2: pos[key] = (fl has ST) ? 1 : 2
         if fl has UP and vd(a) == 0 and vd(b) == 0
            and neither a nor b is a V_LAMTY: union(a, b)               -- NM_UF = 1; round 6 (NM_LTX = 1)
    else: if not eager: neg[key] = (fl has ST) ? 1 : 2
   return r

conv_main(a, b, fl):
 1 if same_closure(a, b): true
 2 if fl lacks TY and is_proof(a): true      -- one-sided proof irrelevance (NM_PI1 = 1);
                                             -- b is not inspected at all
                                             -- (NM_PI1 = 0: return conv_ty(infer_val(a), infer_val(b)))
 3 a1 = whnf_core(a, cheap); b1 = whnf_core(b, cheap)
   if (a1 != a or b1 != b) and uf_eq(a1, b1): true
 4 return lazy_delta(a1, b1, fl)

same_closure(a, b):                          -- same code under EQUAL frames (round 4)
   need tag(a) == tag(b)
   tag == LAMTY: false                       -- NM_SAMELT = 0, see PO-6
   tag in {THUNK, LAM, PI}: need node(a) == node(b); fa = frame(a); fb = frame(b)
   tag == APP: oa = org[a]; ob = org[b]; need both non-zero and node(oa) == node(ob)
               fa = frame(oa); fb = frame(ob)
   else false
   need inst, mask (both words), far id, n of fa and fb all equal
   pend = [ (p, q) | entries pairwise, not uf_eq(p, q) ]      -- by decreasing de Bruijn index
   for (p, q) in pend, in that order:                         -- NM_SAMEH = 1
       cp = strict_class(p); cq = strict_class(q)
       cp == 1 and cq == 1: continue                          -- both proofs everywhere: equal in the model
       cp == 2 and cq == 2: need conv_t(p, q, 0)              -- neither is ever a proof
       else: need conv_ty(infer_val(p), infer_val(q))         -- members of one type ...
             need conv_t(p, q, ST)                            -- ... and convertible
   true

lazy_delta(a, b, fl):                        -- a, b in cheap whnf-core form
 loop:
  L1 both V_SORT: return lv_eq(levels)
  L2 both Pi-like: return conv_pi(a, b)
  L3 both V_LAM: return conv_lam(a, b, fl)
  L4 both nat literals, or both V_STR, or both V_BYTES: return false   -- distinct ids = distinct literals
  L5 if nat_lit and (a or b is a nat literal):
        if zero_like(a) and zero_like(b): return true          -- literal 0 or const Nat.zero
        if pred(a) = pa and pred(b) = pb: return conv_t(pa, pb, 0)
            -- pred: V_NAT n>0 -> n-1; V_BIG n -> n-1; `Nat.succ x` (1 arg, no levels) -> x
  L6 if eager or (vd(a) == 0 and vd(b) == 0):
        if reduce_nat(a) = a2: a = whnf_core(a2, cheap); if uf_eq(a,b): true; continue
        if reduce_nat(b) = b2: likewise on b
     else (NM_NATOPEN != 0):
        ra = closed(a) ? reduce_nat(a) : (b is a nat literal ? reduce_nat_probe(a) : none)
        if ra = a2: a = whnf_core(a2, cheap); if uf_eq(a,b): true; continue
        rb symmetric
  L7 ua = unfoldable(a); ub = unfoldable(b)
     none, none: break
     some, none: if one_sided(b, a) = b2: b = b2
                 else a = whnf_core(unfold(a), cheap)
     none, some: symmetric
     some(ra, reg, ca), some(rb, _, cb):
        ra > rb: a = whnf_core(unfold(a), cheap)               -- higher rank unfolds first
        ra < rb: b = whnf_core(unfold(b), cheap)
        equal:
           if ca == cb and (reg or NM_ABBREV != 0) and both V_APP and nargs equal
              and spf[pair(a,b)] == 0:
                 if lvs_eq(levels of the two heads) and
                    (reg ? args_conv(a, b, fl) : args_conv_probe(a, b, fl)): return true
                 spf[pair(a,b)] = 1
           a = whnf_core(unfold(a), cheap); b = whnf_core(unfold(b), cheap)
     if uf_eq(a, b): return true
 -- neither side unfoldable:
  S1 both V_CONST, same cid, lvs_eq(levels): true
  S2 both V_PROJ, same structure cid and field, conv_t(subjects, 0): true
  S3 a2 = whnf_core(a, cheap=false); b2 = whnf_core(b, cheap=false)
     if a2 != a or b2 != b: return conv_t(a2, b2, fl)
  S4 both V_APP, nargs equal:
        heads ok = identical, or both V_CONST same cid with lvs_eq levels,
                   or both V_PROJ with conv_t(ha, hb, 0)
        if heads ok and args_conv(a, b, fl): true
  S5 exactly one side V_LAM: if try_eta(lam side, other, fl): true
  S6 if try_receta(a, b, fl) or try_receta(b, a, fl): true
  S7 if try_seta(a, b) or try_seta(b, a): true
  S8 if fl lacks TY and try_unit(a, b): true
  false

one_sided(s, u):                             -- s: the side that cannot unfold
   s is V_STR: if u is `String.ofList x` (1 arg, no levels), str_lit, str_table_ok,
                  kind(String.ofList) == K_DEFN, kind(Char.ofNat) == K_DEFN, Char in env:
                  return String.ofList (list_of Char Char.ofNat code points)
               else none
   head_of(s) is V_PROJ: s2 = whnf_core(s, cheap=false); s2 != s ? s2 : none
   else none

arg_flags(a, fl):                            -- flags for comparing the arguments of spine a
   head VAR, or head CONST whose kind is not K_REC: r = ST
        if fl has UP and (fl has TY or strict_class(a) == 2): r |= UP     -- round 4 (NM_UPSTRICT)
        return r
   else 0
args_conv(a, b, fl):                         -- default order: first argument first
   need nargs equal; af = arg_flags(a, fl)
   for i = 0 .. nargs-1 (the two argument arrays in `sp`):
       identical ids, or conv_t(x_i, y_i, af); stop at the first failure
args_conv_probe(a, b, fl): as reduce_nat_probe with budget NM_ABBREV; budget out -> false

conv_pi(a, b):                               -- a, b Pi-like (any mix of V_PI / V_LAMTY)
   da = pi_dom(a); db = pi_dom(b); need conv_t(da, db, TYF)
   x = fresh(max(vd(a), vd(b)), db)          -- typed with b's domain
   return conv_t(pi_cod(a, x), pi_cod(b, x), TYF)

conv_lam(a, b, fl):
   da = eval(dom_a, frame(a)); db = eval(dom_b, frame(b)); need conv_t(da, db, TYF)
   x = fresh(max(vd(a), vd(b)), db)
   fa = open(body_a, frame(a), x); fb = open(body_b, frame(b), x)
   bf = fl & (ST|UP)
   if fl lacks ST:                           -- NM_LAMTY = 1
       ta = infer(body_a, fa, false); tb = infer(body_b, fb, false)
       need conv_ty(ta, tb); bf = ST|UP
   return conv_t(eval(body_a, fa), eval(body_b, fb), bf)

try_eta(lam, o, fl):                         -- o: not a lambda
   need tag(o) in {APP, CONST, VAR, PROJ}
   d = eval(dom, frame(lam)); x = fresh(max(vd(lam), vd(o)), d)
   f2 = open(body, frame(lam), x); bf = fl & (ST|UP)
   if fl lacks ST:
       w = whnf(infer_val(o)); need Pi-like
       need conv_ty(d, pi_dom(w))
       need conv_ty(infer(body, f2, false), pi_cod(w, x)); bf = ST|UP
   -- with ST nothing about o's type is examined
   return conv_t(eval(body, f2), intern(V_APP, o, x), bf)

try_seta(a, b):                              -- structure eta; a headed by a constructor of an eta family
   need head_of(a) = V_CONST of kind K_CTOR whose family has kind K_IND and eta
   na = nargs(a); full = cnp + cnf
   na == full: return seta_with(a, b, whnf(infer_val(b)))
   na > full or b is V_LAM: false
   -- partially applied constructor
   ta = infer_val(a); need conv_ty(infer_val(b), ta)
   repeat full - na times: need tag(ta) == V_PI
          x = fresh(max(vd(a), vd(b), vd(ta)), pi_dom(ta))
          a = intern(V_APP, a, x); b = apply(b, x); ta = pi_cod(ta, x)
   return seta_with(a, b, whnf(infer_val(b)))
seta_with(a, b, wtb):
   need head_of(wtb) = V_CONST(t, us), kind K_IND, tbl(t), eta(t), tbl.ctor == head cid of a,
        nargs(wtb) == tbl.np, len(us) == nlps(t), lps(ctor) == lps(t), lvs_eq(levels of a's head, us),
        nargs(a) == np + nf
   for k < np: need conv_t(arg_k(a), arg_k(wtb), ST)
   for j < nf: need conv_t(arg_{np+j}(a), intern(V_PROJ, t, b, j), ST)
   true

unit_like(t, fuel):                          -- fuel starts at 64
   fuel == 0 -> false; w = whnf(t)
   w Pi-like: return unit_like(pi_cod(w, fresh(vd(w), pi_dom(w))), fuel-1)
   need head_of(w) = V_CONST(s, us), kind K_IND, eta, len(us) == nlps, tbl(s),
        nargs(w) == tbl.np, kind(tbl.ctor) == K_CTOR
   tele = eval(ty(ctor), fr_root(inst_mk(lps(ctor), us)))
   for each parameter p of w: need tag(tele) == V_PI; tele = pi_cod(tele, p)
   for each of the nf fields: need tag(tele) == V_PI; d = pi_dom(tele)
        need is_prop_type(d) or unit_like(d, fuel-1)
        tele = pi_cod(tele, fresh(vd(tele), d))
   true
try_unit(a, b):
   wta = whnf(infer_val(a)); if wta Pi-like and a is V_LAM: false
   need unit_like(wta, 64)
   wtb = whnf(infer_val(b)); if wtb Pi-like and b is V_LAM: false
   return conv_ty(wta, wtb)

try_receta(a, b, fl):                        -- b: a recursor applied to at most mi arguments
   need a not V_LAM; head_of(b) = V_CONST of kind K_REC; nb = nargs(b) <= mi
   need isk, or (exactly one rule, its ctor K_CTOR, its family K_IND with eta)
   f = b; tf = infer_val(b); g = a; tg = (fl lacks ST) ? infer_val(a) : -
   repeat mi + 1 - nb times:
       w = whnf(tf); need Pi-like; d = pi_dom(w)
       x = fresh(max(vd(a), vd(f), vd(w)), d)
       f = intern(V_APP, f, x); tf = pi_cod(w, x)
       if fl lacks ST: wg = whnf(tg); need Pi-like; need conv_ty(pi_dom(wg), d); tg = pi_cod(wg, x)
       g = apply(g, x)
   e = iota(f); need some
   if NM_IOTA: need conv_ty(infer_val_full(e), tf)
   if fl lacks ST: need conv_ty(tg, tf)
   return conv_t(g, e, ST | (fl & UP))
```

Order summary for one `conv_t` query: identity; union-find; `pos`; `neg`; `same_closure`;
proof irrelevance on the unreduced left side; cheap whnf-core of both sides; then the
`lazy_delta` loop (sorts, Pi, lambda, literal clash, Nat offsets, Nat computation, delta by
rank with the same-head attempt) and the stuck phase (constants, projections, projection
unblocking, same-head spines, lambda eta, recursor eta, structure eta, unit-like).

Probes. A probe sets `fuel`; every `unfold` (cache miss) and every `iota` call burns one
unit; exhaustion raises an internal `ERR` with `probe_out` set, which the probe's owner turns
into "no"/`false`. No memo, `pos`, `neg` or `tyt` entry is written by the frames the error
unwinds through; frames that had already completed keep their entries (PO-28).

---------------------------------------------------------------------------------------------

### 4. Proof obligations

Each item: the fact relied on (R), where it is used (U), what breaks if it fails (F).
Tags: **[SUSPECT]** = I believe the code may be unsound as written, or sound only under a
front-end invariant I could not confirm; **[INCOMPLETE]** = can only cause false rejections;
**[FE]** = discharged by the front end, outside this document. "Typed" = denotes a
well-typed term; "≡" = definitional equality (or equality of denotations in the model).

**PO-1 Variables are names `(level, type)`.**
R: a `V_VAR(l, T)` is a globally named variable; every value is a term over these names;
`l >= vd(T)`, so names are stratified and each value sits in the context made of the names it
mentions. A binder is opened with `fresh(vd, T)` where `vd` bounds every name occurring in
the closure(s) being opened (inference: the binder node's frame; conversion: the maximum over
both sides and, in the eta rules, the other term and the type being walked), so the chosen
name does not occur in them. Two different binders with the same depth and domain get the
same name; this is harmless only because (i) no value mentioning a binder's name escapes the
binder's scope except through a closure or through `subst` (inference of `N_LAM` discards
the body type, `N_PI` returns only a level, `pi_cod` on `V_LAMTY` returns the canonical-name
type only to callers that passed that very name or no argument), and (ii) every comparison
under a binder uses one name fresh for BOTH sides.
U: `infer` (LAM, PI), `pi_cod`, `conv_pi`, `conv_lam`, `try_eta`, `try_seta`, `try_receta`,
`unit_like`, `check_proj_guard`, `former_sort_walk`; all caches keyed by value ids.
F: if a name chosen for a binder already occurs free in what is being opened, distinct
variables are identified and `λx y. x ≡ λx y. y`-style equations become provable; if a name
escapes, a later reuse of the same `(l, T)` captures it. Note that the same binder may be
opened under different names in different places (different trimmed frames); that only costs
sharing.

**PO-2 Hash-consing.** R: equal value ids ⇔ identical `(tag, a, b[, head])` (for `V_APP`:
identical head id and identical argument-id sequence, see PO-36), recursively identical frames; hence equal ids ⇒ the same term over names (not conversely: nodes are not
hash-consed, frames may differ in unused far bindings). Value identity is used as `true` in
`conv_t` step 1, in `args_conv`, `infer_app` (`ta == d` skips the comparison), `pi_cod`
(`x == xc`). F: a collision in `vt`/`ft`/`far_tab` equality (not hashing) would equate
different terms. All derived fields (`vd`, `head`, `nargs`) are functions of the key.

**PO-3 Nodes.** R: a node id denotes one fixed term for the whole run; the `cv_node` memo is
valid because persistent front-end handles are immutable **[FE]**; `nmask[n]` is a SUPERSET
of the free indices of `n` and exact below index 63 when `rng <= 63`; NF_LP is set whenever a
level parameter occurs; input terms have no free variables and constants' stored terms are
closed **[FE]**. U: everything. F: a mask missing a used index makes `same_closure`, `ev`,
`tyt` and frame interning identify closures that differ in that binding (unsound); a missing
NF_LP drops the level instance (unsound).

**PO-4 Trimmed frames.** R: the frame built by `fr_make`/`fr_build`/`open` for node `n`
agrees with the source environment on every index in `nmask[n]` that the source has; an
index absent from the source frame is not free in `n` (because the source was itself built
for an enclosing node whose mask covers `n`'s, shifted); a pushed binding dropped by `open`
(push = 2) is not free in the body; the level instance is irrelevant for nodes without NF_LP;
the far list is carried whole, with 0 cells for bindings already dropped. Therefore the
denotation of `n` under the trimmed frame equals its denotation under the full environment.
U: `eval`, `infer`, `pi_cod`, beta, zeta, iota reducts, projection types.
F: unsound sharing as in PO-3. Violations that are detected raise internal errors ("loose
bound variable", "skipped binding is used"), which must be rejects. The frame cache `frc`
returns exactly what `fr_make_slow` would. Round 5: the in-place construction (candidate
written past the end of `fw`, committed only on a miss) produces the same `(inst, mask, far,
entries)` as the buffer version; a candidate that is found is never visible (the array length
is restored). `fr_make_n` is covered by PO-34.

**PO-5 Eval, strict spines, `ev`, `org`.** R: `eval(n, f)` denotes `n` under `f` with no
reduction; in the strict branch the result is the application spine of the evaluated head and
arguments, and it is the same term as the thunk `(n, f)` would denote (for `NM_STRICT=2`:
a reduct of it). `ev[(f,n)] = v` and `org[v] = (f,n)` both assert `v ≡ n[f]`. `org` keeps
only the first origin; any recorded origin is a true one. The strict test reads the head
variable's binding at build time; `subst` re-applies a spine whose head later becomes a
lambda. F: a wrong `org` makes `same_closure` compare the wrong frames (unsound).
Round 5: the strict test reads the spine's head node from field `c` of the application node
(R: `c` is the head of the spine, a function of the node; set at node creation by the front
end and by `push_node`); the leaf cases of `eval` may come from `lc`/`cval` (PO-37).

**PO-6 Same node, convertible frames.** R: if `a ≡ n[fa]`, `b ≡ n[fb]`, both typed, the two
frames have the same mask, instance, far list id and length, and each pair of entries is
identical, in one union-find class, or accepted by `conv_t(p, q, 0)`, then `a ≡ b`; for
`V_LAMTY` the claim is about the TYPES of the two lambda closures, for `V_PI` about types.
This is used before proof irrelevance and also when `fl` has TY.
The delicate part: entry comparisons run with flag 0, and with one-sided proof irrelevance
(PO-21) `conv_t(p, q, 0)` is `true` for every `q` as soon as `p` is a proof; the types of
`p` and `q` are never compared, and the bindings their types depend on may have been trimmed
away. The congruence therefore needs a typed argument: by induction on `n`, every occurrence
of a proof-valued variable lies in a maximal proof subterm that stands in a checked position
(argument, let value) whose expected type is fixed by the already-equal surrounding
structure (unique typing and injectivity of Pi for ≡ are needed), or else flows up to the
type of `n[f]` itself (then `n[f]` is a proof, or the caller must know the two sides have the
same type). For `V_LAMTY(n, [.. p ..])` vs `V_LAMTY(n, [.. q ..])` compared as types this
last case is NOT covered by any caller-side assumption: the function answers
`(A → typeof p) ≡ (A → typeof q)` for arbitrary `q`. I found no reachable call with two
`V_LAMTY` of one node and non-identical proof entries other than the body-type comparison in
`conv_lam` (where the enclosing lambdas are then proofs and step 2 of `conv_main` has
already answered), but nothing in the code enforces it. **[SUSPECT]** (contract-level hole;
closed by `NM_PI1=0` or by comparing entry types in `same_closure` when an entry is a proof).
F: a false equation between closures, including between types.

**PO-7 Beta, zeta, dropped arguments.** R: `(λx:D. t) u ≡ t[x := u]` and
`let x : T := v; t ≡ t[x := v]` hold for typed terms regardless of whether `u : D` was
checked at this instance (substitution lemma; the lambda was full-checked at a fresh
variable somewhere, PO-17). `infer_app` does not evaluate an argument when the codomain
node does not mention its variable (`va = 0`), and `pi_cod` then returns a value independent
of it. U: `apply`, `core_step`, `infer` (LET), `infer_app`. F: ill-typed redexes could be
contracted; with a wrong mask the skipped argument would be needed (internal error).
Round 5: `apply_all` contracts `j` nested redexes at once (PO-34); in the telescope form of
`infer_app` a skipped argument is a 0 in the pending list, and `fr_make_n`/`eval_n` raise the
internal error if a 0 is ever needed.

**PO-8 Delta.** R: for `K_DEFN` `c` with `nlps = len(us)`, `c.{us} ≡ val[lps := us]`;
`Val.unf` and `red` hold exactly that reduct (spine re-applied). Level instantiation is by
parameter NAME, first match; **[FE]** parameter names are distinct and the body mentions only
declared parameters. Theorems are never unfolded and opaque-hint definitions are (rank 0):
neither matters for soundness **[INCOMPLETE]** relative to a kernel that unfolds theorems.
Rank order, the same-head attempt and `spf` are strategy only.

**PO-9 Projection reduction.** R: if `tbl(s)` says constructor `k`, `np` parameters, `nf`
fields, then `proj s i (k.{us} p1..pnp f0..f(nf-1)) ≡ fi`. The code checks the head cid,
exact arity, level count, `K_CTOR` and `pi_arity >= nargs`; it does not look at the subject's
type and does not require the projection node's structure name to be the subject's family
beyond `k == tbl(s).ctor`. **[FE]** the table is the certified one for `s`. U:
`reduce_proj_core`. F: a wrong table gives arbitrary reducts.

**PO-10 Iota, general.** R: for a recursor rule `(ctor, nfields, rhs)`,
`rec.{us} as.. (ctor.{vs} ps fs) ≡ body[lps := us][as[0..rp), fs]` where `body` is `rhs`
minus `rp + nfields` lambdas (domains ignored) **[FE]** rules, `mi`, `rp`, `nfields`,
`cnp` are the certified ones and the stored recursor type has at least `mi+1` Pis. Outside
case 3 (K recursors and families whose sort is never zero at these levels) the code does
NOT compare the major constructor's levels or parameters with the recursor's and does not
re-type the fields: it relies on the major being typed at the recursor's family instance, so
that these agree up to ≡ by typing inversion. U: `iota`. F: wrong reducts.

**PO-11 Iota, case 3 (non-K family that may be a proposition).** R: the equation of PO-10
is justified in the model only together with: C1 the constructor's levels equal the
expected ones; C2 its parameters are convertible to the recursor's (or to the nested rule's
pins); C3 every constructor argument has, at full grade, the type the constructor's
telescope demands; C4 the indices of the constructor's result type are convertible to the
recursor's index arguments. `iota_case3` must return `true` whenever the family can be a
proposition at these levels: it trusts `never_zero` **[FE]**, `res_sort` read syntactically
and instantiated, or the whnf walk. The parameter and index comparisons use `conv` (flag 0),
so with PO-21 they are vacuous for proof-valued parameters; their types agree by induction
over earlier parameters. A proof major that is not syntactically a constructor application
is never reduced (`major_is_proof`), so recursors over propositions (`Acc.rec`, `Or.rec`,
...) only fire on literal constructor majors **[INCOMPLETE]** by design. C3 raises `ERR`
rather than "stuck" when an argument is ill-typed at full grade **[INCOMPLETE]**; C3 and
`check_proj_guard` test `tag == V_PI` without whnf **[INCOMPLETE]**.

**PO-12 K.** R: if the major `m` is a proof, `tmaj = whnf(type m)` is `I.{us} args`, and
`fab = ctor.{us} (first cnp args)` has a type convertible to `tmaj` (`NM_KTY`), then
`m ≡ fab` by proof irrelevance; the rule then fires on `fab` with no further certificate.
The `isk` flag itself is only used to select this path and to skip case 3; soundness of the
replacement does not depend on it, but skipping the certificates for a syntactic-constructor
major does **[FE]** (`isk` ⇒ the family is a proposition with one constructor without
fields). With `NM_KTY=0` the index agreement would be unchecked (unsound). If the rescue
fails the major is not reduced further **[INCOMPLETE]**.

**PO-13 Structure eta at majors.** R: for an `eta` family `t` with table constructor
`mk`, if `whnf(type m) = t.{us} ps` then `m ≡ mk.{us} ps (m.0) .. (m.(nf-1))`. The code
does not exclude propositions (the official kernel does) and creates the projection values
without the projection guard. For a proposition-valued structure whose fields are all
proofs this fires and is fine in a proof-irrelevant model; with a data field the later
`infer_val_full` in C3 raises `ERR` (reject, not stuck) **[INCOMPLETE]**; for families
outside case 3 the unguarded projections are never typed. Soundness needs: `eta` ⇒ one
constructor, no indices, non-recursive **[FE]**, and for never-zero families that all
projections are legitimate (true: the guard only restricts propositions). **[SUSPECT, low]**
only if `iota_case3` can answer `false` for a family that is a proposition at these levels.

**PO-14 Nat acceleration.** R: every environment constant bearing a pinned name is the
certified definition **[FE]** (the engine compares cids only; it does not check kind, type or
that the constant is installed; records with pinned operation names are not handled by this
engine at all); then (a) `Nat.succ n ≡ n+1`, literal `0 ≡ Nat.zero`, literal
`n+1 ≡ Nat.succ n` (`lit_to_ctor`, Nat offsets, `raw_nat`), gated on `nat_lit` except
`raw_nat`'s reading of `Nat.zero` and the binary operations, which fire without it;
(b) each binary operation applied to numerals equals the computed numeral, including the
64-bit fast paths (inputs `< 2^32`, so add/mul cannot overflow; div and mod by zero give 0
and x; truncated subtraction; shiftRight by `>= 64` gives 0) and `Nat.beq/ble` returning the
pinned `Bool` constructors; (c) two distinct numeral ids are distinct numbers (only used to
answer `false`). Size-limit `ERR`s are rejects, also in speculative positions
**[INCOMPLETE]**. `lit_to_ctor` does not check that the recursor is `Nat.rec`; a wrong
recursor has no rule for `Nat.succ` and stays stuck.

**PO-15 String and ByteArray literals.** R: with `str_lit`/`byte_lit` and the table shapes
of 3.6 **[FE]**: `proj String 0 "s" ≡ ` the byte-array literal of the UTF-8 encoding;
`proj ByteArray 0 lit ≡ Array.mk.{0} UInt8 [UInt8.ofNat b ..]`; a string literal
`≡ String.ofList [Char.ofNat c ..]` (used only against a `String.ofList _` application);
`ByteArray.size lit` and the get-as-Nat reader compute on the blob (out of range reads 0).
The UTF-8 encoder assumes valid scalar values **[FE]**. Distinct blobs answer `false` only.
The types `String`, `ByteArray`, `Nat` assigned to literals rely on the same pins.

**PO-16 Reduction memos.** R: `vm.wcc`, `vm.w`, `red`, `unf` record `v ≡ result`
(a chain of beta, zeta, delta, iota, projection, literal steps). Only the equation is used
for soundness. "Stuck" entries (`result == v`) may become stale when the environment grows
(a table or literal flag appears, PO-30) or when they were computed while a certificate
conversion happened to fail; that only loses reductions. The memo fields of `V_PI`/`V_LAMTY`
are reused for domain and body type; soundness needs that no whnf path reads them for these
tags (true: both are whnf tags and not core-reducible).

**PO-17 Inference grades and the `tyt` memo.** R: (a) `infer(n, f, false)` and
`infer_val(v)` return a type of the term PROVIDED the term is typed; they check nothing
about arguments, let values, lambda bodies. Every use on an unchecked term must be covered
by: the term is an instance (by substitution of typed values for variables, PO-7) or a
reduct (subject reduction for every rule of PO-8..15) of something checked at full grade.
(b) `infer(n, f, true)` checks everything below `n` under `f`. (c) The result and the
success of a full check depend only on `(n, f)` and the environment: not on the caller's
untrimmed environment (PO-4), not on an expected type (there is none), not on `eager` or
probe fuel except through acceptance of more or fewer TRUE equations (an `ERR` writes no
entry). (d) An entry with the full bit clear is never served to a full request. (e) Let
bodies are typed with the value substituted, not under an abstract variable. (f) Inner
application nodes of a spine share the outer node's frame and are not memoised. (g) Round 5:
the type of a constant node is `infer_val` of its value, i.e. `const_type` memoised in
`vm[v].ty` (a function of `(c, levels)`; the unknown-constant and level-count errors are raised
on the first computation and nothing is stored on error). (h) Round 5: `infer_val` of a spine
no longer memoises the types of the spine's prefixes (they are not values any more); the
result is memoised on the spine itself as before.
U: everywhere. F: accepting an ill-typed application.
Gap: `infer_val_full` sets `VF_FULL` without any check for `V_LAMTY`, `V_VAR`, `V_CONST`
and literals; for `V_LAMTY(n, f)` this assumes `n` is typed under `f` although nothing was
checked at that frame. It is only used inside iota certificate C3 and recursor eta.
**[SUSPECT, low]**: the certificate is weaker than its name, soundness then rests on (a).

**PO-18 `V_LAMTY` and `subst` (rewritten in round 6).** R: `V_LAMTY(n, f)` denotes
`Π x : D. T` where `T` is the inferred type of the body; `pi_cod(w, x)` is convertible to
`T[xc := x]`. `subst(t, xc, x)` computes the capture-free substitution on VALUES: below the
root `rb(go(v)) = rb(v)[xc := rb(x)]` holds syntactically (no reduction; raw spines, 1.7, 3.9);
at the root one `apply_all` is a head reduction of a type. It relies on `vd` (a value with
`vd <= level(xc)` cannot mention `xc`), on `xc` not occurring in the closure's frame (PO-1),
on occurrences of `xc` being found by identity of value ids, and on `core_step` forcing raw
spines (otherwise a reducible type would look stuck: the round-3 defect, now handled by the
rule instead of by re-applying). It returns `t` unchanged for `x = 0`, relying on the mask
(PO-4). The `V_VAR` case is an internal error; it appears unreachable (PO-1 (i)).
A `V_LAMTY` is a type value only: it is never stored in a frame, a far cell, a spine, a
variable's type, a projection subject or the union-find (checked by `NM_CHECK=1` on all five
inputs: all counts 0), see Part A, A.3.

**PO-19 Projection typing and guard.** R: `infer_proj` returns `bodies[i]` instantiated at
the parameters read off the whnf of the subject's type and at the subject **[FE]** table
bodies are the certified field types. The guard must reject a non-proof field (or a
dependency on one) projected out of a proof. `guard_ok` caches success per (head constant
value, field): valid because the verdict depends only on the family, its levels and the
field.
**[SUSPECT]** `check_proj_guard` decides whether the family is a proposition from the
UNINSTANTIATED stored sort when the stored type ends syntactically in a sort:
`lv_is_zero(res_sort) ? guard at 0 : no guard`. A family stored as `... → Sort u` (or
`Sort (imax 1 u)`, `Sort (max u v)`) is therefore unguarded at `u := 0`, where it IS a
proposition; with proof irrelevance, projecting a data field out of two proofs yields
`0 = 1`. The walk branch (no syntactic sort) does instantiate and does guard conditionally
(`zero_where_zero`), and `former_never_zero_at` instantiates `res_sort` correctly, so the
first branch is the odd one. The old core's `proj_guard_sort` has the same shape, so this is
inherited; it is sound only if **[FE]** no family with a projection table has a stored sort
that is zero at some but not all instantiations (or such families have only proof fields).
I could not confirm that invariant. Fix: `l = linst(res_sort, inst_mk(lps, us));
zeroness(l) == none ? none : some(l)`.

**PO-20 Sort classes.** R: class 1 is claimed only when the value's type provably lives in
`Sort 0`: from `zclass` of an instantiated level read at the end of a stored type's
syntactic Pi telescope, of a binder domain, or of a variable's type; the lemmas needed are
"a term whose head has type `Π.., H as` with `H as : Sort l`, applied to any number of
arguments (also beyond the syntactic telescope), is a proof iff `l ≡ 0`" (uses
`Sort (imax u v) ≡ Sort 0 ⇔ v ≡ 0`), "λ and let have the class of their body", "an
application has the class of its head", and that the stored types are typed so the
syntactic sort is the actual sort **[FE]**. Class 2 errors cannot make proof irrelevance
or K fire; they only (i) forward UP to arguments in `arg_flags` and (ii) allow whnf of a
major, both harmless given PO-11 and PO-26. `pd_state` caches per constant without levels.
F (class 1 wrong): unequal data identified by proof irrelevance.

**PO-21 Contract of `conv_t`; one-sided proof irrelevance.** With `NM_PI1=1`,
`conv_main` returns `true` whenever TY is absent and the LEFT side is a proof; the right
side is not inspected, for every `fl`, including 0. Hence no flag value gives an
unconditional verdict. The only contract the code can satisfy is:

> for typed `a`, `b`: if `conv_t(a, b, fl)` and `H(a, b)` then `a ≡ b`, where `H(a,b)` is
> "type(a) ≡ type(b)" (model form: "if `a` is a proof then so is `b`"); with TY, `H` is
> "both are types" and proof irrelevance and unit-like eta are off.

ST then means only "the callee need not re-establish type agreement before going under a
lambda / eta-expanding / recursor-eta" (and selects the cache level); without ST the callee
verifies body types in `conv_lam`, `try_eta`, `try_receta`, but still assumes `H` at step 2.
So `H` must be discharged at EVERY call site:

| Call site | flags | why `H` holds |
|---|---|---|
| `infer_app`, let, `check_value`, K, C3, body-type checks, `try_unit`, `try_seta` (types) | TYF | types; needs "a typed type in whnf is never a lambda or a partial recursor application" so that ST inside TYF is inert |
| `conv_pi` domain, codomain | TYF | types |
| `conv_lam` bodies with ST | `fl` restricted to ST, UP | from `H` of the lambdas by injectivity of Pi (PO-24) |
| `conv_lam` bodies without ST | ST, UP | body types just compared |
| same-head arguments | `arg_flags` | by induction left to right over earlier arguments (PO-26) |
| arguments under a recursor or projection head, projection subjects (S2, S4) | 0 | recursor: telescope induction; projection: a projection of a proof is a proof (guard, PO-19), so a non-proof projection has non-proof subjects and the comparison is structural |
| `same_closure` entries | 0 | NOT by any local argument; PO-6 |
| iota C2, C4 | 0 | telescope induction (PO-11) |
| Nat predecessor | 0 | both are naturals |
| `try_seta` parameters and fields | ST | telescope induction after `lvs_eq`; `b`'s type was computed |
| `try_receta` final | ST, UP of caller | reduct type and (without ST) `a`'s type compared with `tf` |

Asymmetry: `conv_t(a, b)` with `b` a proof and `a` not is decided structurally; under `H`
that cannot happen. F: if `H` fails at a site where the result is consumed, any proof is
equated with any term. **[SUSPECT]** as a whole: the ST/UP discipline in the code comments
("without ST the verdict is unconditional") is not what the default configuration
implements; the proof has to carry `H` through every site above, and `same_closure` is the
site without a local justification.

**PO-22 Pair caches.** R: `pos = 2` is written for a success without ST and then answers
every later query; `pos = 1` answers only ST queries. Given PO-21 both levels really mean
"`H(a,b)` ⇒ `a ≡ b`" for the level-2 entries that went through step 2 or `same_closure`, so
level 2 is not an unconditional equation. This is consistent only because `H(a,b)` is a
property of the pair of values (types are intrinsic to values over named variables), so a
later consumer needs the same `H`. A cache hit never unions. TY is not part of the key: a
success obtained without TY may answer a TYF query; needs "for typed types, the non-TY
algorithm accepts nothing the TY algorithm would not" (proof irrelevance and unit-like eta
never apply to types). `neg`: level 1 (failed with ST) answers all queries, level 2 only
non-ST queries; assumes ST mode accepts a superset. `neg` is not consulted or written while
`eager`. Entries can depend on probe budgets and on memo state at the time (PO-28); all of
that is completeness only.

**PO-23 Union-find.** R: every `union(a, b)` is an unconditional `a ≡ b` between closed
values (no free names; level parameters are implicitly universally quantified, see PO-29),
because classes are consulted by every later query with any flags (`conv_t` step 2,
`uf_eq` in `same_closure`, `conv_main` step 3, `lazy_delta`). Unions happen only in
`conv_t` on a computed success with UP and both sides closed. So UP must be given only
when `H(a,b)` is actually established at the call, not merely assumed: TYF queries; body
comparisons after the body types were compared; arguments of a non-proof spine in
left-to-right order after the earlier arguments succeeded; bodies under ST|UP (PO-24).
Closed proofs of one proposition do get merged. F: one wrong union poisons its whole class
until the next flush, which may be many declarations later.

**PO-24 Lambda congruence and eta (type-directed), UP under binders.** R: (a)
`λx:A.t ≡ λx:B.u` if `A ≡ B` and `t ≡ u` at a name fresh for both, typed with `B`
(context conversion: `t` was built for `x : A`). (b) With ST the body types are not
compared: from `Π x:A. T ≡ Π x:B. U` one needs `T ≡ U` under `x`, i.e. injectivity of Pi
for definitional equality. This cannot be read off a set model directly (if the domain is
empty the two Pi types are equal whatever the codomains are); the code keeps UP across the
binder, so closed bodies compared under ST|UP are unioned on the strength of that
injectivity. (c) Eta: `λx:D. t ≡ o` if `t ≡ o x` at fresh `x`; without ST the code checks
that `o`'s type is a Pi with domain ≡ `D` and codomain ≡ the body type; with ST it checks
NOTHING about `o` (not even that its type is a function type) and relies on `H`. `o x` is
built with `intern(V_APP, ..)`, legitimate because `o` is a whnf-core-stuck non-lambda.
F: with a wrong `H`, eta-equates a lambda with a non-function. **[SUSPECT, low]** for (b):
needs a syntactic (not model) argument, or dropping UP under binders.

**PO-25 Pi congruence.** R: `Π x:A. T ≡ Π x:B. U` if `A ≡ B` and `T ≡ U` at one fresh
name typed `B`; mixed `V_PI`/`V_LAMTY` operands are both Pi types (PO-18). No ST question
arises (TYF throughout).

**PO-26 Same-head argument comparison.** R: for spines with identical head, or constant
heads with the same cid and `lvs_eq` levels (checked before the arguments), argument `i` of
both sides has the same type once arguments `< i` are ≡ (round 5: the arguments are the two
`sp` slices; there is no prefix value whose identity could be tested, so a shared prefix is
recognised argument by argument, by identical ids); the code compares left to right and
stops at the first failure, so each argument query (ST, possibly UP) is issued only after
its `H` is established; that is what makes the `pos` level-1 entries and the UP unions of
argument pairs valid. With `NM_RREV=1` or `NM_PREV=1` the order is reversed and later
arguments are cached and unioned before their `H` holds: **unsound as implemented**
(non-default switches; do not port). For heads that are recursors, projections or anything
else the arguments get flag 0 (no ST, no UP), which changes nothing at step 2 (PO-21).

**PO-27 Structure eta, unit-like, recursor eta (conversion).** R: (a) `try_seta`:
`mk.{us} ps fs ≡ b` if `whnf(type b) = t.{us'} ps'`, `mk` is `t`'s table constructor, levels
and parameters agree and each `fs_j ≡ b.j`; no restriction to non-propositions is needed
(a proposition-typed left side was answered by step 2). Projections are created unguarded;
they are typed because the family is not a proposition here or all is proof-irrelevant.
The partial-application branch first requires the two types convertible and then extends
both sides with fresh names. (b) `try_unit`: two terms whose types are convertible and
unit-like are ≡, where unit-like = an `eta` family all of whose fields are propositions or
unit-like, or a Pi into a unit-like type; this is derivable from structure eta, function
eta and proof irrelevance (the official kernel only has the zero-field case). (c)
`try_receta`: eta-expands both sides to the major and fires K / structure eta on a variable
major; needs function eta for both sides and PO-12/13. All three rely on `eta` **[FE]**.

**PO-28 Speculation, errors, probes.** R: only `true` results and absence of `ERR` are
used for acceptance; `false`, "stuck" and `none` never are. Therefore strategy (rank order,
`spf`, one-sided unfolding, budgets, `eager`) is irrelevant to soundness. `ERR` raised
inside a speculative comparison (inference of an ill-typed intermediate, size limits,
C3 mismatches, "function expected" from PO-18's defect) rejects the declaration even if
another route would succeed **[INCOMPLETE]**. A probe that runs out turns into `false`/
`none` at its owner; inner queries that completed before that keep their `pos`/`neg`/memo
entries, `spf` records the pair as failed, and an enclosing `conv_t` may record `neg` for a
verdict that depended on the budget: completeness only. `fuel` and `eager` are restored on
every exit path; `probe_out` is cleared by the owner.

**PO-29 Levels.** R: `lv_eq` true ⇒ equal at every assignment (contract of the external
`is_equiv`; a port needs its own verified decision procedure, the engine has no normal
form); `zeroness`, `zero_where_zero`, `LF_ZERO`, `lv_never_zero` as specified in 3.1;
`linst` is substitution by name. Level parameters of the declaration under check are
symbolic and SHARED by name across declarations in retained tables: every cached fact
about values mentioning `L_PARAM p` must hold for all values of `p` (true of everything the
engine derives, since it never case-splits on a parameter). Sorts built by inference are
`imax(u1, u2)` unnormalised. A constant's level count is checked in `const_type`,
`unfoldable`, `iota`, projection paths; well-formedness of level arguments is **[FE]**.

**PO-30 Retention across declarations.** Everything in the region survives until a flush:
values, frames, `tyt` (including full bits), `pos`, `neg`, union-find, class flags,
`VF_FULL`, `guard_ok`, reduction memos, `ev`/`org`. R: all positive facts are about terms
and stay true when the environment grows, because existing constants never change and
`cinfo` is loaded once **[FE]** (monotone environment; a name is never rebound). Facts
derived while a constant was absent (`K_NONE`) are purely structural. Negative and "stuck"
facts can become stale when a constant, a projection table or a literal flag appears later
**[INCOMPLETE]**. Nothing is rolled back when a declaration is rejected: entries written
before the error remain; they are still true facts, but if the driver continues after a
rejection this must be argued. `boundary()` is the only flush point and all ids die
together, so no dangling id survives a flush (persistent structures hold no value or frame
ids).

**PO-31 Width limits [SUSPECT].** (Round-3 text; since round 4 every limit is checked, see
1.8. Round 5: a spine of more than 65535 arguments is truncated and sets the sticky `poison`
flag, which rejects the declaration; the truncated value is never installed.) Originally:
(a) `nargs` saturates at 65535, after which `args_of`,
`arg_at`, `prefix`, iota's argument split and projection reduction read the wrong
arguments; (b) a bound-variable index `>= 2^30` is clamped to `2^30 - 1`; (c) a value id
`>= 2^31` overflows the `tyt` encoding and returns another value as the type; (d) frame
and far offsets, node ids and list offsets are u32 and wrap. A port must turn each into an
explicit reject. (`rng` saturation at 65535 is handled conservatively.)

**PO-32 `eager`.** R: the flag only removes the "both sides closed" precondition of Nat
computation in `lazy_delta` and disables `neg`; it adds no rule. It is set from a purely
syntactic test on the argument node (`eagerReduce _ _`), whatever that constant is.

**PO-33 Front-end contract (summary of the [FE] items).** Nodes closed and well-scoped;
level parameters declared and distinct; the environment monotone; every `cinfo` field
(kinds, counts, `eta`, `never_zero`, `isk`, rules with `fire`/levels/pins, hints), every
projection table, the literal flags and the pinned names certified; declarations with
pinned operation names kept away from this engine; the record driver calls `check_type`
before `check_value` and treats every `ERR` as a rejection.

**PO-34 Several binders at once (round 5: `fr_make_n`, `eval_n`, multi-binder beta).**
R: let `F` be a frame for a node `λx1..λxj. b` (or `Πx1..Πxj. b`) and `a1..aj` values. Then the
frame `fr_make_n(F, nmask[b], lp(b), [a1..aj])` agrees, on every index in `nmask[b]`, with the
environment obtained by `j` successive `open` steps: index `i < j` is `a_{j-i}`, index `i >= j`
is `F`'s index `i - j`. Needed facts: (a) `nmask[b]` has no overflow bit (tested by every
caller; with the bit set the single-step path is used), so all its free indices are below 63
and the far list is irrelevant: the new frame has `far = 0`; (b) an index `i >= j` in `nmask[b]`
is free in the enclosing binder node, hence `i - j` is in `F`'s mask or not free at all (PO-4),
so intersecting with `mask(F)` loses nothing; an index `i - j >= 63` of `F` cannot be wanted
because `i < 63`; (c) a pending 0 stands for a binding that the caller proved unused (bit 0 of
the mask of the body it was pushed for); if the mask of `b` nevertheless selects it the call
fails with an internal error (reject), it is never read as a value; (d) domains of the skipped
binders are not evaluated and not needed: `(λx1:D1..λxj:Dj. b) a1..aj ≡ b[x := a]` by `j` uses of
PO-7, none of which mentions `D_i`; the intermediate closures and frames of the step-by-step
path are not observable (no memo entry is keyed by them in this path).
`eval_n(n, F, pend)` denotes `n` under the same extended environment: variables are read from
`pend` or `F`, leaves depend only on the instance, compound nodes go through `fr_make_n`.
U: `apply_all`, `infer_app`, `tel_apply`. F: a wrong index mapping substitutes the wrong
argument (unsound).

**PO-35 Telescope typing (round 5: `infer_app`, `tel_apply`).** R: the state
`(pn, pf, pend)` denotes the type `pn[pf + pend]`; initially `pn = node(w)`, `pf = frame(w)`,
`pend = []` for a `V_PI` value `w`, which is `w` itself. A step with argument `a` at a Pi node
`pn = Π x:D. B`: the domain used for the check is `eval_n(D, pf, pend)`, the same term as
`pi_dom` of the closure `(pn, pf + pend)`; the new state `(B, pf, pend ++ [va])` denotes
`B[x := va]`, the same term as `pi_cod`. When `pn` is not syntactically a Pi (the codomain
must be reduced to expose one), or a mask overflows, or 16 arguments are pending, the type is
materialised with `eval_n` and the walk restarts from that value through `ensure_pi`: exactly
the step rule. Hence the telescope form accepts the same applications as the step rule up to
value identity: the domain and result VALUES are the ones the step rule computes whenever the
trimmed frames coincide, and denote the same terms otherwise (a frame built by `fr_make_n`
directly for a subnode can differ from the frame reached through intermediate closures only
in bindings the subnode does not use). The `ta == d` shortcut of `check_arg` therefore fires
on the same pairs except where two frames differ in unused far/trimmed bindings; in that case
`conv_ty` is called and decides by its own rules (same answer, more work). No `V_PI` value is
created for the intermediate types, so nothing is memoised for them.
U: every application. F: checking an argument against the wrong domain.

**PO-36 N-ary spines (round 5).** R: (a) `V_APP(head; a1..an)` denotes `head a1 .. an`
(left-nested application); `mk_app(f, more)` denotes `f` applied to `more`, and for `f` a
spine it is the spine with the concatenated arguments (application is left-associative, so
this is the SAME term, not merely a convertible one). (b) Canonical form: the head is never a
spine, so two spines denote syntactically identical terms iff head ids and argument ids agree;
the intern lookup compares exactly that (head, count, every argument). (c) The pool `sp` is
append-only within a region: a spine's words never change. In-place extension (the new spine
uses offset `off` of the spine it extends and appends its extra arguments) is done only when
`sp[off .. off+n0)` are the LAST words of the pool, so the older spine's slice is a prefix of
the new one and remains intact. (d) `prefix(v, k)` is the spine of the first `k` arguments
(built through `mk_app`, hence interned); `arg_at`, `args_of` read the slice. (e) All callers
that used to walk `a`/`b` links (iota's split into parameters, motives, minors, indices, major
and extra arguments; projection reduction; `try_seta`; recursor eta; `infer_proj`; K) now index
the slice: the obligation is the index arithmetic, as before. (f) A region flush resets `sp`
together with the values. U: everywhere. F: a wrong slice equates or reduces with the wrong
arguments (unsound).

**PO-37 Leaf cache and constant cache (round 5).** R: for a sort node or a constant node `n`,
`eval(n, env)` depends only on `n` and, if `n` has NF_LP, on `inst(env)`; if `n` lacks NF_LP no
level parameter occurs in it (PO-3) and the instance is irrelevant, so the key uses 0. The
cache compares the full key `(inst + 1, n)` (never 0, so an empty slot cannot match) and is
cleared at every flush (it holds value ids). `cval[c]` is `V_CONST(c, [])`.
F: a stale or mismatched entry returns a different sort or level instance (unsound).

**PO-38 Big literal table (round 5).** R: `big_mk(n)` returns the same id for equal numbers:
the table maps a hash of the limbs to candidate ids and compares limbs; `V_BIG` identity is
used as equality of literals. During a binary operation the literal table is detached and the
operands are borrowed from it; the operation itself creates no literal (results are interned
after the table is put back). F: two ids for one number would make equal literals compare
through the slow path (incomplete, and unsound where distinct ids are taken as distinct
numbers).

### 4.1 Suspected soundness problems, in order of concern

Status of every item after round 4: Part A, section A.2. The list below is the round-3 text.

1. PO-19: projection guard reads the family's sort uninstantiated (`Sort u` at `u := 0`).
2. PO-21/PO-6: one-sided proof irrelevance makes all verdicts conditional on type agreement;
   `same_closure` compares frame entries with no such guarantee, also for `V_LAMTY`/`V_PI`
   closures compared as types; results are cached at the "unconditional" level.
3. PO-31: unchecked saturation/clamping (`nargs`, BVar index, `tyt` id packing, u32 offsets).
4. PO-24(b)/PO-23: UP is kept under binders with ST; needs Pi injectivity, not available in a
   set model when the domain is empty.
5. PO-17 gap: `infer_val_full` certifies `V_LAMTY`/variables/constants without checking.
6. PO-13: structure eta at majors without the proposition test and without the guard.
7. PO-26: `NM_RREV`/`NM_PREV` (non-default) are unsound with the caches.
8. PO-14: binary Nat operations fire on cid match alone, not gated on `nat_lit`.

### 4.2 Completeness defects found

`subst` building thunk-headed applications (PO-18); no whnf of the major after a failed K
rescue (PO-12); proof majors never reduced (PO-11); `ERR` instead of `false` in speculative
positions (PO-28); `tag == V_PI` tests without whnf in C3, guard, `unit_like`, `try_seta`;
theorems never unfolded (PO-8); no quotient computation rule anywhere in the engine; no
symmetric proof-irrelevance test on the right side; stale stuck/negative memos (PO-30).

---------------------------------------------------------------------------------------------

### 5. Code facts I could not determine with confidence

1. Whether the front end can install a family with a projection table whose stored type ends
   in a sort that is zero for some but not all level instantiations (decides whether PO-19
   is reachable). The old core has the same guard shape.
2. Whether `eta` is set for proposition-valued structure-like families (`And`, `Exists`-like)
   and whether they get projection tables; this decides how often PO-13's `ERR` path and the
   Prop case of `try_seta` occur.
3. Whether a family's projection table and capability flags become visible atomically with
   the family, and whether `nat_lit`/`str_lit` can turn on while values mentioning the
   literal constants are retained (stale "stuck" memos, PO-30).
4. Whether the driver keeps checking after a rejected declaration with the region retained.
5. The exact contract of `klevel::is_equiv` (I read only its top level: syntactic equality,
   a flattened comparison, guarded normal forms); soundness and completeness were not audited.
6. The precise meaning of `Rule.fire`, `Rule.lvls` and the nested pins: inferred from their
   use in `iota` (expected constructor levels; expected constructor parameters as terms over
   the first `rp` recursor arguments).
7. That `rp` is params+motives+minors and that constructor parameters are the first `cnp`
   recursor arguments in the plain case: inferred from `iota`, not from the loader.
8. The free-variable convention of `Tbl.bodies` (parameters outermost, subject at index 0,
   earlier fields expressed as projections of the subject): inferred from `infer_proj`.
9. Whether constructor level-parameter names always occur among the recursor's (the plain
   C1 instantiates the constructor's names through the recursor's instance; a mismatch only
   leaves the rule stuck).
10. How Lean `opaque` declarations arrive: if as `K_DEFN` with the opaque hint, this engine
    unfolds them (rank 0), unlike the official kernel.
11. Whether `V_LAMTY` values can reach frame entries or constructor arguments in practice
    (I argued they only occur along the result spine of inferred types).
12. Whether the `V_VAR` case of `subst` and the `x == 0` shortcut for `V_LAMTY` are ever
    exercised with a type that mentions the variable (believed not, by masks).
13. The other agent is still adding switches to `lazy_delta`; section 3.11 reflects the file
    as read once.

# Part D. Reports of rounds 1 and 2 (unchanged)

## nm prototype: an environment-machine core for theorem and definition records

Unverified Rust prototype, module `con-ron/crates/con-ron-core/src/nm/` (4.9 k lines:
`mod.rs` store / frames / eval, `red.rs` reduction, `tc.rs` inference and conversion,
`syn.rs` syntactic identity, `hook.rs` entry points, flush policy, counters). Local branch
`proto-nm` of the worktree `proto/con-ron` (base bec27833), four commits, last c9faf24f. Nothing pushed.

All numbers are instruction counts from `pstat` (user+kernel, whole process, `--jobs=1`).
Wall and user seconds were taken on a loaded shared machine and are only indicative.

**Headline.** The verdicts on the 483-file set are identical to stock con-ron. Init, Std,
con-leche, cslib and Mathlib are all accepted. The speed target is **not** met. On Mathlib:

| configuration | instructions G | vs stock 3498.6 | vs leap ~475 |
|---|---|---|---|
| default (most conservative: two-sided proof irrelevance) | 2813.5 | 1.24x faster | 5.9x slower |
| `NM_PI1=1` (one-sided proof irrelevance, what SEMANTICS.md item 4 asks for) | 2124.5 | 1.65x faster | 4.5x slower |
| `NM_PI1=1 NM_UF=2 NM_LAMTY=0 NM_IOTA=0` (most permissive that still accepts Mathlib) | 2045.0 | 1.71x faster | 4.3x slower |

It is 1.8x faster than stock on Init and 1.7x on Std. Sections 7 to 9 say where the
instructions go. Three findings matter for the design decision more than the totals:

1. Comparing the two types in proof irrelevance costs 689 G on Mathlib (a quarter of the
   run) and changes no verdict anywhere.
2. Dropping the K rule's major-type comparison is not an option: it turns three
   expected-REJECT tests into ACCEPT and makes Mathlib fail (a valid theorem is rejected).
3. Outside the new core, the run already costs about 553 G on Mathlib (front end 288 G,
   record-level passes in old code 230 G, other record kinds 35 G), more than leap's total.

## 1. Design as built

### 1.1 Stores

| store | element | size | key / meaning | lifetime |
|---|---|---|---|---|
| `nd` nodes | `Node{a,b,c:u32, tag:u8, flags:u8, rng:u16}` | 16 B | immutable term DAG, converted lazily from con-ron's persistent handles (`amap`/`emap`: handle -> node). `rng` = loose-bvar range (saturates at 65535, sticky flag `rng_dec`), `flags` bit 0 = has level params | persistent |
| `nmask` | `u64` per node | 8 B | bits 0..62 = loose bvar i occurs (over-approximation), bit 63 = some index >= 63 | persistent |
| `lv`, `ll`, `insts` | interned levels, level lists, instances `(param list, argument list)` | 12 B / 4 B per entry / 8 B | `linst_memo[(level, inst)]`, `lsinst_memo[(list, inst)]` memoise substitution; `lveq_memo[(l1,l2)]` memoises the kernel's `is_equiv` | persistent |
| `cinfo` | per constant: kind, type node, value node, hint rank, level params, recursor rules, structure info, static proof class | ~100 B | loaded on first use from con-ron's environment | persistent |
| `vals` | `Val{a,b,head,vd,unf:u32, tag,flags:u8, nargs:u16}` | 24 B | hash-consed values (table `vt`: 8 B slots `hash32<<32 | id`, open addressing, key `(tag,a,b)`) | flushable |
| `vm` | `VMemo{wcc,w,ty,uf:u32}` | 16 B | per value: cheap whnf (or cached Pi domain), full whnf (or cached lambda-type codomain), inferred type, union-find parent | flushable |
| `fw` frames | `[inst, vd, mask_lo, mask_hi, far, n, entry...]` u32 words | 24 B + 4 B per live entry | hash-consed (table `ft`, key = whole record except `vd`). Entries exist only for mask bits; `far` is the untrimmed tail for indices >= 63 | flushable |
| `fc` far cells | `[value, next, jump, len, vd]` | 20 B | hash-consed Myers skip list (`far_tab[(value,next)]`), O(log n) lookup | flushable |
| `tyt` | 16 B slots | `(frame<<32 | node) -> (type value<<1 | full)` : type of a node under a frame | flushable |
| `pos`, `neg` | 16 B slots | unordered value pair -> 1 (verdict obtained with the same-type premise) / 2 (without) | flushable |
| `spf` | 16 B slots | same-head spine pairs whose argument comparison failed | flushable |
| `guard_ok` | 16 B slots | projection guard verdicts | flushable |

Value tags: `SORT(level)`, `NAT(u32)`, `BIG(bignum)`, `STR`, `BYTES`, `CONST(cid, levels)`,
`VAR(level, type value)`, `LAM(node, frame)`, `PI(node, frame)`, `LAMTY(lam node, frame)`
(the type of that lambda, never built as a Pi node), `APP(fn, arg)` with cached `head` and
`nargs`, `PROJ(struct, subject; field)`, `THUNK(node, frame)` for an unevaluated application
or let. `vd` = 1 + highest variable level occurring, 0 = closed. `flags`: 2 bits proof class
(unknown / proof / not a proof), full-inference-done, no-iota.

Peak sizes on Mathlib at the default flush limit: 4.2 M values (169 MB with memo), 13.5 M
frame words (54 MB), 0.5 M type entries. The persistent part is what costs memory: 113 M
nodes = 2.7 GB (16 B node + 8 B mask) on top of con-ron's own store; max RSS 9.0 GB against
4.5 GB for stock.

### 1.2 Evaluation

Nothing is instantiated. `eval(node, frame)`:

```
eval(n, f):
  BVAR i        -> fr_lookup(f, i)
  SORT l        -> SORT(linst(l, f.inst))          (no lookup when the node has no params)
  CONST c ls    -> CONST(c, lsinst(ls, f.inst))
  literal       -> literal value
  LAM / PI      -> intern(LAM|PI, n, trim(f, mask n))
  APP / LET     -> closed-constant spine with closed args: built directly as APP values
                   otherwise intern(THUNK, n, trim(f, mask n))
  PROJ          -> intern(PROJ, struct, eval(subject))
```

`trim(f, mask)` builds the frame holding only the entries named by the node's mask (identity
when the masks agree: 45 % of the calls). Because closures and thunks are hash-consed on
`(node, trimmed frame)`, equal code under equal live bindings is one value in every context,
and every memo slot hangs off that identity.

Arguments stay thunks. `whnf_core` forces a thunk only when it is the term being
weak-head-normalised (the head of a spine, an iota major, a projection subject, a literal
operand, a conversion side). `apply(f, a)` forces `f` only if it is a thunk and beta-reduces a
`LAM`; a lambda whose body does not use its variable does not evaluate the argument's
binding at all (`beta_skip`, 40 % of the betas on Init, 16 % on Mathlib).

Variables are canonical: `fresh(vd, ty) = VAR(max(vd(ty), vd of the frame), ty)`. Opening a
binder under a frame always produces the same value for the same `(frame depth, domain)`,
so a body's type is cached once per closure, in every context.

### 1.3 whnf

```
whnf_core(v, cheap):                       memo vm[v].wcc
  loop:
    THUNK(n,f)  -> force: eval head, apply arguments one by one (beta / zeta)
    APP, head LAM (cannot occur: apply reduces)        
    APP, head CONST recursor -> iota(v) or stop
    PROJ        -> whnf_core subject; constructor application => field (projCert checks)
    else stop
whnf(v):                                   memo vm[v].w
  loop: v = whnf_core(v); try reduceNat (GMP-free bignums, con-ron's guards);
        try delta (unfold = eval of the definition body under the root frame of the
        level instance, cached in the CONST value's `unf` slot); else stop
iota(v): arity check; major = whnf(major argument); literal -> constructor;
        K-like family: official comparison of the major's type against the nullary
        constructor's type (NM_KTY), proof test; structure-eta on the major for structure
        recursors; constructor name and field count check; for a possibly-Prop non-K
        family additionally con-leche's case-3 certificate (level equivalence, parameter
        comparison, typing of every constructor argument, index comparison) (NM_IOTA);
        then rule right-hand side applied to params / motives / minors / fields / extra args
```

### 1.4 infer

```
infer(n, f, full):                         memo tyt[(f, n)] with a "full" bit
  BVAR i    -> type slot of the variable value fr_lookup(f,i)
  SORT l    -> SORT(succ l)            (level params must be declared)
  CONST     -> eval(declared type, root frame of the level instance)   (arity check)
  LIT       -> Nat / String constant
  APP f a   -> ft = infer f; w = ensure_pi(ft)        (whnf only if not already a Pi)
               full: ta = infer a; conv_ty(ta, dom w) unless identical
               result = codomain of w at eval(a) (not evaluated when the codomain
               does not mention the variable)
  LAM       -> full: domain must be a sort; x = fresh(domain); infer body under f+x
               result = LAMTY(n, f); its codomain at the canonical variable is cached and
               instantiated for other arguments by value substitution `subst`
  PI        -> sorts of domain and of body under f+x; SORT(imax)
  LET       -> full: type is a sort, value has it; body under f+value
  PROJ      -> whnf of the subject's type must be the structure applied to its
               parameters; field type by walking the constructor type; Prop guard
infer_val(v): the same on values (vm[v].ty); spines by repeated pi_cod
```

Every node is inferred in full mode under its frame before any claim about its evaluation
is used: the declaration entry is `infer(value, root, full)` followed by
`conv(type of value, eval(declared type))`.

### 1.5 conv

```
conv_t(a, b, fl):        fl: ST both sides known to share a type, UP upgradable to an
                             equation, TY both sides are types
  a == b                                     -> true        (hash-consing)
  find(a) == find(b)                         -> true        (union-find)
  pos[(a,b)] / neg[(a,b)]                    -> cached      (respecting ST)
  [NM_SYN] bounded lockstep walk of the two readbacks without forcing -> true
  same node, frames with pairwise convertible entries -> true            (NM_SAMENODE)
  not TY and is_proof(a): Prop check of a's type; default additionally conv of both types
  a1 = whnf_core(a); b1 = whnf_core(b); identical or same class -> true
  lazy_delta(a1, b1):
     loop:
       structural: sorts by level equivalence; literals; Pi congruence (untyped);
                   lambda congruence (NM_LAMTY: type-directed, see 3); same stuck head ->
                   arguments pairwise; projections
       Nat offsets (succ / literal / zero), reduceNat on either side
       delta by hint rank (opaque 0 < regular h+1 < abbrev MAX): unfold the higher side;
           equal rank, same constant, same levels: arguments first (last to first,
           failure cache), then unfold both; one-sided: String literal against
           String.ofList, projection-headed stuck side gets whnf_core
       no unfolding left: lambda eta (type-directed), structure eta (full and partial
           constructor), unit-like, recursor eta; else false
  on true: pos[(a,b)]; union when permitted (section 3, item 7)
  on false: neg[(a,b)]
```

### 1.6 Flush policy

At each declaration boundary: if more than `NM_FLUSH` values (default 2 000 000) or more than
8x that many frame words exist, the whole flushable region is dropped (tables keep their
capacity). Nodes, levels, constants and literals survive. There is no flush inside a
declaration (see section 10). Mathlib: 657 flushes for 809 090 declarations.

## 2. Results

Stock = con-ron bec27833 (`NM=0` of the same binary reproduces it: Init 194.151 G).

| input | decls | stock G | nm G (default, final) | ratio | user s (nm) | max RSS MB (nm / stock) |
|---|---|---|---|---|---|---|
| init | 68 493 | 194.2 | 107.2 | 1.81 | 17.7 | 892 / 400 |
| std | 120 898 | 307.6 | 180.4 | 1.71 | 26.2 | 1256 / 628 |
| con-leche | 46 386 | 291.7 | 198.9 | 1.47 | 32.0 | 1319 / 665 |
| cslib | 476 170 | 1167.9 | 854.4 | 1.37 | 155.2 | 3831 / 2373 |
| mathlib | 820 355 | 3499.2 | 2813.5 | 1.24 | 506.1 | 8952 / 4509 |

All five are accepted with the same declaration counts as stock. The gain shrinks as the
library gets more abstract.

leap on Mathlib: about 475 G; the fastest checkers about 130 G. The prototype is 5.9x
slower than leap in the default configuration and 4.5x with one-sided proof irrelevance.

Earlier builds, for the record (same inputs):

| build | Init | Std | con-leche | cslib | Mathlib |
|---|---|---|---|---|---|
| first complete (`base`) | 122.2 | 207.3 | – | – | – |
| b3 (stored-data proof readers, lazy `apply`) | 114.0 | – | 211.6 | 909.1 | 3012.8 |
| b5 (cheaper hashes, allocation-free spines, NM_SYN=256) | 105.5 | 181.7 | – | – | 3345.3 |
| b6 = final (b5 with NM_SYN off) | 107.2 | 180.4 | 198.9 | 854.4 | 2813.5 |

### 2.1 Ingest

Conversion of con-ron's persistent terms into nodes (`cv_node`) is 1.5 % of Init's
instructions; it is paid once per distinct term. The NDJSON front end and the
declaration-level checks that stayed in old code are outside the module: on Init the
thread-level accounting gives 17.7 G of 194 G outside any declaration check (parse and
store), on Mathlib 288 G of 3499 G (8.2 %).

## 3. The MUST list of SEMANTICS.md, as implemented

1. Infer before use: yes (1.4). The entry point infers the value in full mode first.
2. Laziness: yes (1.2). No in-place normalisation, no eager beta in arguments, no NbE.
3. Lambda congruence and lambda eta type-directed (`NM_LAMTY=1`, default): with ST the
   bodies are compared under one fresh variable; without, both body types are inferred and
   compared first. Pi congruence is untyped. `NM_LAMTY=2` always infers; `0` never.
4. Proof irrelevance: default is the official form (both types inferred and compared after
   the Prop test). `NM_PI1=1` is the one-sided form the semantics permits.
5. Iota: arity, major constructor and field count always; case-3 certificate for
   possibly-Prop non-K families (`NM_IOTA`); K with the official major-type comparison
   (`NM_KTY`, default on; see section 6 for why it has to stay).
6. Structure eta / unit-like eta: stuck side's type inferred and weak-head-normalised,
   con-leche's comparisons ported (full and partial constructor, unit-like loop, recursor eta).
7. Union-find (`NM_UF=1`, default): unions only for UP pairs **whose two sides are closed**.
   Scope-stamped open classes are NOT implemented. `NM_UF=2` unions every positive verdict
   including reductions (permissive), `0` none. Syntactic identity (NM_SYN) also unions; it
   is identity of terms up to level equivalence, so no premise is needed.

Scope: theorem records and plain definition records. Pinned Nat/String/ByteArray
definitions, opaques, axioms, inductive blocks, recursor generation, quotients and all
record-level checks (names, level parameters, hint validation, safety) stay in con-ron.

## 4. Ablations

Init and Std, binary b5 (default there had NM_SYN=256), instructions in G, whole process.

| configuration | Init G | Init RSS MB | Std G | Std RSS MB |
|---|---|---|---|---|
| **final default** (NM_SYN=0) | 107.2 | 856 | 180.4 | 1259 |
| NM_SYN=256 (b5 default; the rows below are relative to this one) | 105.5 | 766 | 181.7 | 1263 |
| NM_LAMTY=0 untyped lambda congruence / eta | 105.2 | 718 | 181.2 | 1277 |
| NM_LAMTY=2 always infer body types | 105.8 | 727 | 182.3 | 1278 |
| NM_IOTA=0 no case-3 certificate | 105.0 | 711 | 180.9 | 1282 |
| NM_KTY=0 K without major-type comparison | 105.4 | 714 | 181.5 | 1283 |
| NM_PI1=1 one-sided proof irrelevance | 104.2 | 836 | 179.7 | 1270 |
| permissive: LAMTY=0 IOTA=0 KTY=0 PI1=1 UF=2 | 102.3 | 878 | 176.0 | 1310 |
| NM_UF=0 no union-find | 105.8 | 718 | 182.7 | 1266 |
| NM_UF=2 unrestricted unions | 103.9 | 718 | 178.5 | 1262 |
| NM_PIFAST=0 no stored-data proof readers | 107.3 | 816 | 185.3 | 1229 |
| NM_SAMENODE=0 | 106.6 | 851 | 184.8 | 1302 |
| NM_RETAIN=0 flush at every declaration | 242.8 | 668 | 415.3 | 1096 |
| NM_NEG=0 no negative pair cache | 331.5 | 769 | stopped by hand after 25 min | 1019 |
| NM_TRIM=0 no frame trimming | stopped by hand at 388 G | 36 876 | stopped by hand at once | - |
| NM_FLUSH=200000 | 119.7 | 711 | 201.6 | 1103 |
| NM_FLUSH=20000000 | 100.7 | 3306 | 175.8 | 3657 |
| NM=0 (stock) | 194.2 | 400 | 307.6 | 628 |

Mathlib, final build (b6), one switch at a time:

| configuration | Mathlib G | difference | accepted |
|---|---|---|---|
| default | 2813.5 | | yes |
| NM_PI1=1 one-sided proof irrelevance | 2124.5 | -689.0 (-24.5 %) | yes |
| NM_UF=2 unrestricted unions | 2656.1 | -157.4 (-5.6 %) | yes |
| NM_LAMTY=0 NM_IOTA=0 | 2808.8 | -4.7 (-0.2 %) | yes |
| NM_PI1=1 NM_UF=2 NM_LAMTY=0 NM_IOTA=0 | 2045.0 | -768.5 (-27.3 %) | yes |
| NM_KTY=0 (alone, or with the four above) | - | - | **no**: rejects `Multiset.pmap._proof_3` ("application type mismatch") after 48 s; with the four above, rejects `CategoryTheory.IsPreconnected.IsoConstantAux.liftToDiscrete._proof_6` |
| NM_SYN=256 | 3345.3 | +531.8 | yes |

Counters, default against the four-switch permissive run on Mathlib: delta steps 210.7 M ->
104.9 M, betas 769.6 M -> 394.5 M, values created 1359 M -> 935 M, value-level type
inferences 33.4 M -> 16.0 M, lazy-delta iterations 243.3 M -> 129.9 M.


Reading:

- **Init and Std hide the one expensive check.** On Mathlib, comparing the two types in
  proof irrelevance is a quarter of the run: the second side's type has to be inferred on
  a value (a spine walk with codomain instantiation) and then the two propositions are
  compared; that accounts for about 40 % of all delta and beta steps of the run. The
  one-sided rule (infer one side, check that its type is a proposition) is what
  SEMANTICS.md item 4 allows; it changes no verdict on the 483 files, and Init, Std and
  Mathlib are accepted with it. The default was left two-sided only because the task asked
  for the most conservative default.
- On Init and Std the soundness-relevant MUST items cost almost nothing: type-directed lambda
  (`lamty0` vs default) 0.2 %, always-infer (`lamty2`) +0.3 %, case-3 iota certificate
  0.4 %, K type comparison 0.1 %, two-sided proof irrelevance 1.2 %. All MUST items
  together against the most permissive configuration: 105.5 vs 102.3 G on Init (3.1 %),
  181.7 vs 176.0 G on Std (3.1 %); about half of that is the unrestricted union-find and a
  third the one-sided proof irrelevance. The checks are not what makes the prototype slow.
- Union-find, as restricted, earns little: off 105.8, restricted 105.5, unrestricted 103.9
  on Init; unrestricted gains 5.6 % on Mathlib.
  On Init (final build) 6.75 M positive verdicts were computed; 277 935 (4.1 %) were
  upgradable and closed (the only ones unioned), 5 759 717 (85.4 %) upgradable but open,
  707 865 (10.5 %) not upgradable. On Mathlib: 215.6 M positive verdicts, 4.84 M closed
  (2.2 %), 136.6 M open (63.3 %), 74.2 M not upgradable (34.4 %). Scoped classes would cover the 63-85 % that are upgradable but open. The upper
  bound of what they can buy is the unrestricted figure: 1.5 % on Init, 1.8 % on Std,
  5.6 % on Mathlib (the pair cache `pos` already answers repeated pairs; union-find adds
  only transitivity and congruence through hash-consing).
- What does matter: retained caches (`retain0`: 2.3x), the negative pair cache (`neg0`:
  3.1x on Init; Std did not finish in 25 minutes), frame trimming (`trim0`: did not finish Init; stopped at 388 G and 36.9 GB),
  the flush limit (200 k: +13 %; 20 M: -4.6 % at 3.3 GB RSS).
- `NM_SAMENODE=0` +1.1 %, `NM_PIFAST=0` (no stored-data proof readers) +1.7 %.
- `NM_SYN`: see section 9.

## 5. Record kinds under stock con-ron (coordinator item a)

`NM=0 NM_KINDSTAT=1`, Mathlib, instructions of the checking thread between entry and exit
of each record's check (hardware counter via `perf_event_open`):

| kind | records | instructions G | share of 3499.2 G |
|---|---|---|---|
| theorem | 573 487 | 2827.29 | 80.8 % |
| plain definition | 235 603 | 342.15 | 9.8 % |
| inductive block (incl. recursor generation) | 7 542 | 31.48 | 0.90 % |
| pinned definitions | 20 | 2.43 | 0.07 % |
| opaque | 3 695 | 0.35 | 0.01 % |
| axiom | 4 | 0.0004 | – |
| quot | 4 | 0.0014 | – |
| outside any record check (parse, store, environment) | – | 288.3 | 8.2 % |

No single record costs more than 5 G under stock.

Conclusion for the budget: the kinds left on old code (inductive, pinned, opaque, axiom,
quot) are 34.3 G = 0.98 % of stock, under the 2 % line, so opaques and inductives do **not**
need to move for a 2 %-of-stock floor. Against a leap-level target (475 G) the same 34.3 G
is 7 %, and the 288 G outside the checks is 61 %: the front end, not the old kernel code,
is the floor that breaks a leap-level budget. (On Init: inductive 0.88 G, pinned 2.43 G,
opaque 0.02 G, outside 17.7 G of 194.2 G.)

## 6. Official-kernel-only checks and the verdict set (coordinator item c)

483 files, compared with stock's verdicts (binary b5; the final build b6 was re-run in its
default configuration and with `NM_PI1=1`: 0 changed lines in both):

| configuration | changed lines | wrong verdicts |
|---|---|---|
| b5 default (NM_SYN=256) | 0 | none |
| `NM_PI1=1` (one-sided proof irrelevance) | 0 | none |
| `NM_LAMTY=0` (untyped lambda congruence / eta) | 0 | none |
| `NM_IOTA=0` (no case-3 certificate) | 0 | none |
| `NM_UF=2` (unrestricted unions) | 0 | none |
| `NM_SYN=0` | 0 | none (this is the final default) |
| `NM_KTY=0` (K without the major-type comparison) | 5 | **3 expected-REJECT files accepted** |
| everything off (`NM_TRIM=0 NM_RETAIN=0 NM_UF=0 NM_SYN=0 NM_SAMENODE=0 NM_PIFAST=0`) | 25 | no wrong verdict; 25 files abort on a 2 GB table allocation (resource failure) |

With `NM_KTY=0` these become ACCEPT:

- `bad/bugs/k-rec-conv.ndjson`
- `bad/bugs/k-rec-nested-type-index.ndjson`
- `bad/tutorial/100_ruleKbad.ndjson`

and two stay REJECT with a different message (`bad/bugs/binder-local-reuse.ndjson`,
`bad/bugs/binder-local-reuse-deferred.ndjson`: "application type mismatch" instead of
"expected a sort" / "function expected").

What `NM_KTY=0` removes is exactly one comparison: the weak-head normal form of the major's
type against the type of the nullary constructor applied to the type's parameters (index
agreement). The major's type is still inferred and the major must still be a proof. Without
the comparison the rule fires for a major `h : a = b` with `a` and `b` not convertible, and
the recursor application becomes its minor premise at the wrong type. That (1) accepts the
three files above and (2) **rejects valid Mathlib theorems** (`Multiset.pmap._proof_3`
after 48 s), presumably because the official kernel leaves such a recursor stuck and
compares the two stuck spines argument by argument, while the reduced forms no longer
match. I did not analyse the Mathlib case further. Whatever the set model permits, the
statement "the K rule needs no type check of the major" does not survive: the default
keeps the comparison and the switch stays. Its cost is nil (0.1 % on Init). The proof-type comparison in proof
irrelevance changes no verdict in the suite. The suite has no file that separates typed
from untyped lambda congruence, or the case-3 certificate from its absence, in this
implementation; that is absence of a test, not evidence that the checks are redundant.

## 7. Counters (final build, default)

| counter | Init | Mathlib | meaning |
|---|---|---|---|
| decls | 67 587 | 809 090 | records handled by the module |
| flushes | 19 | 657 | region flushes |
| nodes | 6 955 385 | 112 990 107 | term nodes (persistent) |
| levels | 48 903 | 1 719 244 | interned levels |
| level_insts | 3 907 | 682 058 | level instances |
| vals_new | 39 453 084 | 1 359 419 899 | values created |
| vals_found | 77 279 485 | 1 999 828 285 | value interns that hit |
| frames_new | 16 088 062 | 409 329 174 | frames created |
| frames_found | 45 260 601 | 1 228 505 826 | frame interns that hit |
| fr_calls | 99 421 877 | 2 808 695 096 | frame trims requested |
| fr_same | 44 212 540 | 1 263 833 173 | ... answered by the same frame |
| peak_vals | 2 857 695 | 4 213 445 | peak live values |
| peak_frame_words | 11 351 263 | 13 526 854 | peak frame words |
| thunks | 52 816 873 | 1 513 416 897 | eval calls on App/Let (thunk requests) |
| force | 10 309 682 | 273 257 681 | thunks forced |
| beta | 19 233 425 | 769 605 874 | beta steps |
| beta_skip | 7 700 068 | 124 873 572 | ... argument unused |
| zeta | 34 252 | 2 333 389 | zeta steps |
| delta | 4 452 471 | 210 689 454 | delta steps |
| iota | 533 915 | 3 665 625 | iota steps |
| iota_k | 248 | 68 281 | ... K |
| iota_eta | 23 467 | 177 624 | ... structure eta on the major |
| iota_cert | 3 344 | 7 064 | ... case-3 certificate run |
| proj | 2 006 684 | 94 560 100 | projection reductions |
| natop | 42 125 | 509 601 | Nat primitive reductions |
| ty_miss | 4 674 889 | 84 704 898 | node inferences computed |
| ty_hit | 5 611 741 | 82 330 942 | node inferences from memo |
| tyv_miss | 881 927 | 33 412 384 | value inferences computed |
| tyv_hit | 3 207 937 | 87 471 893 | value inferences from memo |
| whnf_calls | 2 617 484 | 135 129 468 | whnf calls |
| whnf_hit | 2 151 092 | 93 431 418 | ... memo hits |
| wcc_calls | 26 571 318 | 1 071 930 327 | whnf_core calls |
| wcc_hit | 15 068 266 | 669 821 510 | ... memo hits |
| conv_calls | 11 282 650 | 391 480 391 | conv calls on non-identical pairs |
| conv_uf | 1 674 305 | 22 367 075 | ... answered by union-find |
| conv_pos | 2 844 262 | 137 388 894 | ... answered by positive pair cache |
| conv_neg | 6 613 | 15 330 586 | ... answered by negative pair cache |
| conv_quick | 1 876 092 | 58 627 071 | ... same node / same class after whnf_core |
| conv_true | 6 745 517 | 215 637 650 | ... computed, true |
| conv_false | 11 953 | 756 186 | ... computed, false |
| conv_lazy_steps | 7 267 242 | 243 277 534 | lazy-delta loop iterations |
| conv_spine | 866 902 | 16 962 507 | same-head spine attempts |
| conv_spine_ok | 863 809 | 16 157 698 | ... successful |
| conv_stuck | 2 614 315 | 109 770 060 | reached the stuck phase |
| conv_eta | 2 383 | 111 357 | lambda eta |
| conv_seta | 1 203 | 276 660 | structure eta |
| conv_unit | 5 | 7 677 | unit-like eta |
| lam_typed | 185 934 | 4 117 751 | lambda congruence, type known |
| lam_infer | 68 010 | 497 706 | lambda congruence, body types inferred |
| eta_typed | 1 169 | 78 546 | lambda eta, type known |
| eta_infer | 1 214 | 32 810 | lambda eta, type inferred |
| unions | 277 925 | 4 839 422 | unions |
| pos_up_closed | 277 935 | 4 841 157 | positive verdicts: upgradable, closed |
| pos_up_open | 5 759 717 | 136 561 947 | positive verdicts: upgradable, open |
| pos_noup | 707 865 | 74 234 546 | positive verdicts: not upgradable |
| is_proof_slow | 459 823 | 13 362 754 | proof tests that needed an inference |
| substs | 139 004 | 1 178 534 | value substitutions (lambda-type codomain) |
| same_try | 234 781 | 37 336 945 | same-node rule attempts |
| same_ok | 231 967 | 23 015 133 | ... successful |
| lv_eq_slow | 8 969 | 283 812 | level equivalence computed (not memo) |

Instruction accounting inside the run (`NM_KINDSTAT=1`):

| | Init (b4) | Mathlib (b5, NM_SYN=256) |
|---|---|---|
| theorem records | 79.4 G | 2707.0 G |
| plain definition records | 6.3 G | 311.8 G |
| ... of which inside the module | 74.9 G | 2789.3 G |
| ... of which record-level old code (name / level-parameter / constant resolution passes) | 10.8 G | 229.6 G |
| inductive + pinned + opaque + axiom + quot | 3.3 G | 34.8 G |
| outside record checks (front end, store) | 17.7 G | 288.3 G |

The final build differs from b5 only by NM_SYN and is 531.8 G cheaper on Mathlib, all of
it inside the module: about 2257 G in the module.

Where the module's instructions go (b5): conversions started by the application rule
(argument type against domain) are 51 G of 75 G on Init and 2182 G of 2789 G on Mathlib
(78 %). On Init, 2.76 M of the 4.41 M such conversions cost under 512 instructions each
(0.36 G together) and 1 % of them carry 55 % of the cost. On Mathlib, 63 M of 98 M cost
under 512 instructions (8 G together); the 3.5 M conversions costing 2^17..2^23
instructions each carry 1257 G, and 3 092 conversions of about 85 M instructions each
carry another 264 G. Only 10 records cost more than 5 G (64 G together; the largest,
`AlgebraicGeometry.StructureSheaf.commRingCatStalkEquivModuleStalk._proof_1`, 11.8 G), so
the cost is not a handful of pathological records: it is spread over a million
medium-sized unfolding conversions.

## 8. Flat profile (instruction samples)

Init (b4, which has the final default behaviour):

```
 16.03%  16.03%  con_ron_core::nm::Nm::intern
 15.33%  31.36%  con_ron_core::nm::Nm::fr_intern
  5.58%  36.94%  con_ron_core::nm::Nm::eval
  4.82%  41.76%  con_ron_core::frontend::scan_scanner::scan_line_loop
  4.04%  45.79%  con_ron_core::frontend::scan_scanner::slot_nat
  3.84%  49.63%  con_ron_core::nm::Nm::fr_make_slow
  3.06%  52.69%  con_ron_core::arena::checker_base::consts_resolve_f_go
  3.01%  55.70%  con_ron_core::nm::tc::<impl con_ron_core::nm::Nm>::conv_t
  2.66%  58.36%  con_ron_core::nm::Nm::fr_lookup
  2.61%  60.98%  con_ron_core::nm::ITab::reserve1
  2.42%  63.39%  con_ron_core::nm::tc::<impl con_ron_core::nm::Nm>::infer
  2.19%  65.58%  con_ron_core::arena::checker_base::all_level_params_defined_go
  1.85%  67.44%  con_ron_core::arena::cons_map::ConsMap<I>::get
  1.61%  69.05%  con_ron_core::nm::red::<impl con_ron_core::nm::Nm>::force_app
  1.51%  70.55%  con_ron_core::nm::red::<impl con_ron_core::nm::Nm>::whnf_core
  1.47%  72.02%  con_ron_core::nm::Nm::open
  1.42%  73.43%  con_ron_core::frontend::scan_scanner::next_member
  1.41%  74.84%  con_ron_core::nm::Nm::cv_node
  1.32%  76.16%  con_ron_core::arena::core::subst_const_all
  1.16%  77.32%  con_ron_core::nm::tc::<impl con_ron_core::nm::Nm>::lazy_delta
  1.12%  78.44%  con_ron_core::nm::tc::<impl con_ron_core::nm::Nm>::infer_app
  1.00%  79.45%  con_ron_core::nm::Nm::apply
  0.90%  80.34%  con_ron_core::ron::hashmap2::HashMap2<K,V>::insert_no_resize
  0.84%  81.18%  con_ron_core::frontend::scan_scanner::key_of_member
  0.82%  82.01%  con_ron_core::nm::Nm::reapply_go
```

Mathlib (final build, 1.4 M samples; module 77 %, front end 8 %):

```
 18.63%  18.63%  con_ron_core::nm::Nm::intern
 15.42%  34.05%  con_ron_core::nm::Nm::fr_intern
  6.51%  40.56%  con_ron_core::nm::Nm::eval
  5.02%  45.59%  con_ron_core::nm::Nm::fr_make_slow
  3.76%  49.35%  con_ron_core::nm::tc::<impl con_ron_core::nm::Nm>::conv_t
  3.71%  53.06%  con_ron_core::nm::Nm::fr_lookup
  2.86%  55.93%  con_ron_core::frontend::scan_scanner::scan_line_loop
  2.77%  58.69%  con_ron_core::frontend::scan_scanner::slot_nat
  2.66%  61.36%  con_ron_core::nm::ITab::reserve1
  2.26%  63.61%  con_ron_core::arena::checker_base::consts_resolve_f_go
  2.17%  65.79%  con_ron_core::nm::red::<impl con_ron_core::nm::Nm>::whnf_core
  1.80%  67.59%  con_ron_core::nm::Nm::open
  1.80%  69.38%  con_ron_core::nm::red::<impl con_ron_core::nm::Nm>::force_app
  1.69%  71.08%  con_ron_core::nm::tc::<impl con_ron_core::nm::Nm>::lazy_delta
  1.64%  72.72%  con_ron_core::arena::checker_base::all_level_params_defined_go
  1.57%  74.28%  con_ron_core::nm::tc::<impl con_ron_core::nm::Nm>::infer
  1.51%  75.79%  con_ron_core::nm::Nm::apply
  1.35%  77.14%  con_ron_core::nm::Nm::reapply_go
  1.10%  78.24%  con_ron_core::arena::cons_map::ConsMap<I>::get
  0.97%  79.21%  con_ron_core::nm::tc::<impl con_ron_core::nm::Nm>::infer_app
  0.85%  80.05%  con_ron_core::nm::Nm::cv_node
  0.84%  80.90%  con_ron_core::frontend::scan_scanner::next_member
  0.70%  81.60%  con_ron_core::nm::Nm::lsinst
  0.65%  82.25%  con_ron_core::nm::red::<impl con_ron_core::nm::Nm>::unfoldable
  0.62%  82.87%  con_ron_core::ron::hashmap2::HashMap2<K,V>::insert_no_resize
```


About 68 % of Init is the module, 12 % the NDJSON front end, the rest record-level checks
in old code (`consts_resolve`, `all_level_params_defined`, store interning).

Hash-consing is the cost centre: `intern` + `fr_intern` + `fr_make_slow` + `fr_lookup` +
table growth are 40 % of the whole Init run and 45 % of the whole Mathlib run, about 60 %
of the module in both. The module spends
about 1 900 instructions per new value on Init and 1 660 on Mathlib. 52.8 M thunk requests
are made on Init and 10.3 M thunks are ever forced (20 %); on Mathlib 1.51 G requested,
0.27 G forced (18 %). Every one of the others
paid a frame trim (mask walk, entry copy, hash, probe) and a value intern (hash, probe)
for nothing.

## 9. What did not work, and what was learned

- **The speed target.** The design as specified (hash-cons every value, closure and frame;
  trim every frame) costs too much per step. leap gets its speed without paying an intern
  per closure. Mathlib: 2813.5 G vs leap 475 G.
- **Mathlib scales worse than Init.** The part of theorem and definition checking that the
  module replaces costs stock about 162 G on Init and 2940 G on Mathlib; the module does it
  in 75 G (2.2x) and about 2257 G (1.3x). Mathlib's cost is unfolding-heavy conversion
  (211 M delta steps, 770 M betas, 243 M lazy-delta iterations), where the prototype
  follows con-leche's unfolding strategy. My reading, not measured (stock has no step
  counters to compare with): it performs about as many steps as stock, and the caches that
  win on Init (retained types, pair verdicts) do not remove them. I did not find out what leap does differently on these conversions; that
  comparison (same record, step counts side by side) is the experiment that is missing.
- **The floor outside the module is already above leap's total.** On Mathlib, front end
  288 G + record-level passes of theorem / definition records in old code 230 G + other
  kinds 35 G = 553 G, against leap's 475 G for everything.
- **NM_SYN (lockstep syntactic identity before conversion)** helped Init by 1.6 %
  (107.2 -> 105.5), Std not at all (180.4 -> 181.7) and hurt Mathlib badly: 3345.3 G with
  it, 2813.5 G without. It did cut value creation by 20-25 %, but the walk (budget 256
  nodes per attempt, 143 M attempts, 26 % successful) costs more than the interning it
  saves. A much smaller budget was not measured on Mathlib. Final default: off.
- **Restricted union-find** gains 0.3 % on Init (section 4).
- **Two-sided proof irrelevance** is the single most expensive rule on Mathlib (689 G).
- **Stored-data proof readers** (PropRead port) cut `is_proof` inferences from 2.87 M to
  0.15 M on Init and gave 8 % there.
- **Cheaper hash functions / unchecked probes / allocation-free spine walks** (b3 -> b4):
  114.0 -> 106.8 on Init, 3012.8 -> 2813.5 on Mathlib (same counters), i.e. the constant factors of interning are not where a factor of
  five is hiding.
- **Beta ladders**: re-inferring a lambda's body type per argument was cubic
  (`beta-ladder` test ran out of memory). Fixed by the `LAMTY` value with a codomain cached
  at the canonical variable plus value substitution.
- **Dense environments with indices >= 63** (`bvar-index-overflow`): the mask cannot name
  them; copying the tail was quadratic. Fixed by the hash-consed skip list. Masks are
  over-approximations there and frame building tolerates absent bindings.
- **Same code, different frames** (`loop-unfolded-once`): hash-consing alone does not
  identify closures whose frames are convertible but not identical; without the
  same-node rule this test is Θ(N) deep re-comparison. The rule compares lambda nodes
  inside the shared node without a body-type check, so it needs its own congruence lemma
  in the proof (substitution of convertible values into one well-typed term).
- **No trimming** is not an option (section 4).
- **No flush inside a declaration**: `magma-list-deep-n36` and `magma-list-pair-n21` take
  about 20 s and 5.5 GB each (they pass with a 200 s limit; stock's verdicts are the same).

## 10. Known deviations and missing pieces

Verdict differences from stock on the 483 files: none in the default configuration.

Not implemented or approximated (each would have to be settled before a proof):

- scope-stamped union-find classes (only closed upgradable pairs are unioned);
- proof-argument skipping by a static per-constant signature; skipping unused arguments
  exists only as "codomain / body does not mention the variable";
- `NM_XCHK` / `NM_CHECK` (lockstep cross-check against the old core) are declared but empty;
- con-leche's constructor shortcut (`defeqBody`), same-head step budget, `unwrapIdDefs`
  in the readers;
- recursor eta is done on values, an approximation of con-leche's telescope version;
- the `ofListOn` guard of the String-literal expansion is approximated;
- variables are compared by value identity `(level, type)`: two binders at the same depth
  with the same domain are the same variable. This is what makes caches context-free and
  it is the main thing the soundness proof has to justify;
- masks over-approximate beyond index 62;
- the region flush is all-or-nothing at declaration boundaries;
- error messages and fold positions agree with stock on the suite, but only verdicts and
  the message text were compared.

## 11. What stayed in old code

`check_constant_val` (names, level parameters, duplicate check), hint and safety
validation, the theorem-is-Prop record check's surrounding logic, pinned definitions, all
of inductive / recursor / quot / axiom / opaque checking, the environment and the front
end. The hooks are in `arena/checker_base.rs` (`check_constant_val`), `arena/decl_check.rs`
(`check_defn_val`, `check_thm_val`, `check_thm_val_witness`) and `arena/check_decl.rs`.

## 12. Reproduction

`proto/perf.sh NAME TAG [ENV=VAL...]`, `proto/perfb.sh BIN NAME TAG [ENV=VAL...]`,
`proto/verd.sh OUT [ENV=VAL...]` (set `TMO=250`), `proto/abl.sh BIN NAME`. Raw outputs in
`proto/res/`. Switches: `NM` (0 = stock), `NM_LAMTY`, `NM_IOTA`, `NM_KTY`, `NM_PI1`,
`NM_PIFAST`, `NM_UF`, `NM_SYN`, `NM_RETAIN`, `NM_TRIM`, `NM_NEG`, `NM_SAMENODE`,
`NM_FLUSH=N`, `NM_STATS`, `NM_KINDSTAT`, `NM_BIG=N`, `NM_TRACE=depth`.

---

## Gap analysis vs leap

Second stage. leap (Apache-2.0) was built from a private copy under `proto/leap/`
(`cargo build --release -j8 --locked`, stock toolchain 1.93.1, no network needed beyond the
already-cached crates, **no PGO and no `-Ctarget-cpu=native`**, which leap's own `build.sh`
uses). Counters were added to the copy (`kernel/src/stat.rs`; `LEAP_STATS=1`,
`LEAP_DECL=file`, `LEAP_WATCH=name`); `unsafe_code` was switched from forbid to allow in
the copy's `Cargo.toml` for the instruction-counter syscall. Two local commits in
`proto/leap/kernel` (its own git repository, nothing published). The description of leap's
internals in G.3 comes from a full read of `nbe.rs` and its submodules by a delegated
reader plus my own spot checks of the functions I instrumented; items I did not check
myself are marked "(read, not measured)".

"Measured" below means an instruction or event count from a run. "Inferred" is marked.

## G.1 leap on this machine

`KERNEL_THREADS=1`, pstat, whole process:

| input | leap G | user s | max RSS MB | nm final G (G.6) | stock con-ron G |
|---|---|---|---|---|---|
| init | 47.1 | 4.5 | 339 | 82.3 | 194.2 |
| std | 74.6 | 7.4 | 483 | 138.9 | 307.6 |
| con-leche | rejected at line 1: "unsupported export format" | – | – | 157.6 | 291.7 |
| cslib | 235.5 | 32.6 | 1555 | 530.3 | 1167.9 |
| mathlib | 621.6 | 83.9 | 3291 | 1412.4 | 3499.2 |

The arena's 475 G is not reproduced by this build: 621.6 G single-threaded, generic
x86-64, no PGO. I did not build the PGO variant (it needs `llvm-profdata` and a Lean
toolchain to export the training input).

Split (per-thread instruction counter around each record's check, leap's `check_one`):

| | init | mathlib |
|---|---|---|
| inside record checks | 43.6 G | 555.2 G |
| everything else (read, parse, install-time checks, scheduling) | 3.9 G | about 66 G (621.6 - 555.2; the instrumented run totals 628.7 G) |

Flat profile of leap on Mathlib (instruction samples): engine (`nbe::`) 84 %, parsing and
install about 8 %. Top symbols: `eval_app` 12.4 %, `eval_memo_keyed` 7.8 %,
`infer_compound` 7.0 %, `neutral_apply_head` 6.0 %, `fast_lines_block` (parser) 5.1 %,
`infer` 4.5 %, `intern_frame` 4.4 %, `eval_under_args_mut` 4.0 %, `IdIndex::probe` 3.9 %.

## G.2 Events side by side

Mathlib. "nm before" = the first-stage build with one-sided proof irrelevance (b6,
`NM_PI1=1`, 2124.5 G). "nm after" = final build of this stage (b12 defaults, 1412.4 G).
Units differ where the designs differ; the row label says what is counted.

| event | leap | nm before | nm after |
|---|---|---|---|
| values created | 175.1 M (117.5 M interned neutrals; rest closures, sorts, literals) | 941 M | 426.7 M |
| environment objects created | 125.8 M pruned frames + 41.9 M cons cells | 290.2 M frames | 179.4 M frames |
| delta unfoldings actually computed | 23.8 M | 127.7 M | 28.5 M (+10.2 M answered by the new per-value memo) |
| beta | 251.9 M (`eval_under_args` calls, multi-argument) | 462.8 M (single-argument) | 135.7 M |
| iota | 4.51 M calls | 3.47 M | 3.06 M |
| conversions requested by the application rule | 197.2 M argument checks; 171.6 M (82.5 %) answered by identity of the two type values; 36.4 M not identical | 98.2 M not identical | 36.5 M not identical |
| conversion calls on non-identical pairs (all sources) | 65.9 M | 284.4 M | 85.0 M |
| ... answered by pair caches / union-find | 28.4 M equal, 0.69 M unequal | 100.4 M pos, 22.1 M union-find | 20.7 M pos, 14.9 M union-find, 0.98 M neg |
| node inferences computed (memo misses) | 207.4 M (includes leaves) | 70.0 M (compound nodes) | 63.4 M |
| proof-irrelevance attempts needing a value's type | 2.2 M of 17.5 M calls (the rest decided by per-constant signatures or type/literal shape) | 6.5 M | 2.6 M |
| region resets | 5 054 clears + 150 releases (adaptive 4..216 MiB budget) | 467 | 212 |
| instructions inside record checks | 555 G | 1568 G (+230 G record-level walks) | 852 G (+200 G record-level walks) |
| instructions per value created | 3 170 | 1 670 | 2 000 |

The headline of the comparison: **leap is not cheaper per value or per step; it does
fewer steps.** Before this stage the prototype computed 5.4x leap's unfoldings and 4.3x
its non-identical conversions. The cause was not the unfolding strategy but lost
identity: see G.4 item 1.

Init, same columns (leap / nm before (b6) / nm after): values 14.8 M / 39.5 M / 21.2 M;
unfoldings 3.17 M / 4.45 M / 2.06 M; non-identical application-rule conversions
2.68 M / 4.44 M / 1.96 M; instructions inside record checks 43.6 G / 74.9 G / 50.2 G.

## G.3 What leap does differently (read from its source)

1. **Strict evaluation with one exact memo keyed `(pruned environment, node)`** used by
   both eval and infer (`eval_memo_keyed`, `infer`). No thunks. An application with a
   constant head becomes one interned N-ary neutral with a contiguous argument array;
   a lambda head is beta-reduced at evaluation time, also inside arguments. Definitions
   stay folded. Consequence: two occurrences of the same type are the same value id, and
   82.5 % of argument checks end at `x == y` (`conv_types`).
2. **What is interned:** neutrals (head + argument array), constants, variables
   `(level, type)`, sorts, literals, environment cons cells, pruned frames. Lambda/Pi
   closures are not interned as such but are unique per `(pruned env, node)` through the
   eval memo. So leap hash-conses about as much as the prototype; the difference is not
   "bump allocation instead of interning".
3. **Environments:** cons cells, pruned frames selected by a per-node 31/64-bit mask, dense
   frames for long runs. Pruning happens when a memo key is formed, behind three shortcuts
   (mask equals presence; a one-slot cache on the environment node; a 1024-entry
   direct-mapped cache) before any hashing (`masked_key`).
4. **Reduction caches in the value slot:** whnf and one-step reduct (`red`) are two words
   on each value, so a repeated unfolding of the same neutral is a load.
5. **Types along a telescope are `(env, node)` pairs** (`Ty::Term`), so no Pi closure is
   created per argument; the argument is evaluated only if the codomain mentions the
   binder; the top-level value is checked against the declared type binder by binder and
   skips the domain comparison when the two domain nodes are the same node
   (`check_value_binders`). (read, not measured)
6. **Conversion order:** identity / same closure with agreeing environments; pair caches
   (equal, unequal; keyed by value pair, context-free, store lifetime); structural cases;
   for two neutrals with the same head a **budgeted purely structural congruence pass**
   (`congruent`, 2 048 steps, 67.2 M calls) and then argument-wise comparison under
   per-argument probes of 2 048 steps whose abort means "undecided" (3.36 M calls, 793
   aborts); proof irrelevance; then lazy delta by (abbrev/regular/opaque, height) with a
   "wrapper" heuristic; eta, structure eta, unit-like at the end. No union-find.
7. **Per-constant signatures** (which arguments are proofs, which arguments the definition
   never uses), computed once from the constant's type, used (a) to answer "is this a
   proof" without inference (15.3 M of 17.5 M calls) and (b) to skip proof and unused
   arguments in spine comparison. (read; the 15.3 M is measured)
8. **Proof irrelevance is two-sided** (both types obtained and compared), like the
   prototype's former default, but the type of a value is obtained by trusting
   applications (`value_type`, cached per neutral), and only 2.2 M calls get that far.
9. **Region policy:** per worker, cleared when live size exceeds an adaptive budget that
   starts at 4 MiB (5 054 clears on Mathlib against the prototype's 212 flushes of a
   2 M-value region). This costs leap re-evaluation but keeps tables small; it is
   invisible in instruction counts and matters for time (leap: 0.68 cycles per
   instruction on Mathlib; prototype: 0.85).
10. **Record-level checks are amortised O(1):** "all constants declared" is one bit per
    node, set once (the environment only grows); "level parameters in scope" is a memoised
    parameter mask per node; closedness is node metadata. Checking happens after the whole
    file is read.
11. **Parser:** single pass with an exact-layout fast path for `app` / `lam` / `forallE`
    lines; expression nodes are 16-byte records that are *not* hash-consed on import.

## G.4 Differences quantified

Each row was measured by switching the technique in the prototype (Mathlib unless noted).

| # | technique | measured effect | status |
|---|---|---|---|
| 1 | Neutral spines built at evaluation time instead of a thunk per application (`NM_STRICT=1`): an application whose head is a constant, a projection, or a variable bound to a non-lambda, non-thunk value is evaluated to `APP` values (arguments evaluated the same way), memoised on `(trimmed frame, node)`. Beta-redexes and lets stay thunks: no reduction is performed. | 2124.5 -> 1624.9 G (-23.5 %); non-identical application-rule conversions 98.2 M -> 36.6 M (leap: 36.4 M); unfoldings 127.7 M -> 48.9 M | **adopted, default.** My reading is that it does not conflict with MUST item 2 (nothing is reduced; only the representation of an unreduced application changes); the proof side should confirm. |
| 2 | leap's full strictness: beta at evaluation time, also inside arguments (`NM_STRICT=2`) | 1624.9 -> 1540.1 G on the same build (-5.2 %); final build: 1412.4 -> 1388.0 G (-1.7 %) | **not adopted** (conflicts with MUST item 2: eager beta inside arguments). Value on the final build: 1.7 %. |
| 3 | Per-value memo of the one-step unfolding (`NM_RED`) | Init 106.9 -> 104.8 G in lazy mode; on Mathlib 10.2 M of 38.7 M unfold requests are answered by it | adopted |
| 4 | Direct-mapped cache in front of frame trimming (`NM_FRC`, 65 536 entries keyed by source frame, mask, pushed value) | Init 89.0 -> 82.1 G; Mathlib: 423 M of 673 M slow-path trims answered | adopted |
| 3+4 | both on Mathlib | 1624.9 -> 1409.4 G (-13.3 %) | |
| 5 | One-sided proof irrelevance (`NM_PI1`, first stage) | 2813.5 -> 2124.5 G | adopted, default (SEMANTICS.md item 4) |
| 6 | Record-level walks removed for records the module handles (`NM_SKIPOLD=1`): con-ron's `all_level_params_defined` and `consts_resolve` over the type and the value, each a full DAG walk with a per-record memo table | Mathlib 1409.4 -> 1208.9 G (-200.6 G); Init 82.2 -> 72.7 G | **measurement only, not a valid configuration**: the module's own inference checks constants and level parameters, but its inference memo is shared across records with different parameter lists, so the walks are not redundant as built. The real fix is leap's: one "dependencies declared" bit and one parameter mask per node, computed once. |
| 7 | Front end | con-ron's verified scanner and store: 17.7 G on Init, 288 G on Mathlib outside record checks (profile: `frontend::` symbols were 8.0 % of the first-stage Mathlib run = 226 G, and are 17.6 % of the final cslib run). leap: 3.9 G and about 66 G | not touched (old code). A 220 G gap that the new core cannot close. |
| 8 | Budgeted structural congruence before unfolding; per-argument probes | not ported, not measured. After item 1 the prototype computes 28.5 M unfoldings against leap's 23.8 M, so the remaining step-count difference from the unfolding strategy is at most about 20 % of unfoldings. | open |
| 9 | Signatures for proof arguments / unused arguments in spine comparison | not ported. The prototype's stored-data readers already avoid inference for most proof tests (2.6 M inferences left, leap 2.2 M). Allowed by the MAY list. | open |
| 10 | `(env, node)` types along telescopes, no Pi closure per argument | not ported. On Init the prototype creates 3.35 M Pi closures and 0.78 M lambda-type values of 21.2 M values; leap creates 4.5 M closures of all kinds. Upper bound about 15 % of values. | open |
| 11 | Small adaptive region (4 MiB) | not ported; affects cycles, not instructions (first stage: `NM_FLUSH=200000` costs +13 % instructions). | open |

Where the remaining factor is, final build against leap on Mathlib (1412.4 vs 621.6 G,
2.27x):

| part | leap | nm final | difference |
|---|---|---|---|
| inside record checks, engine | 555 G | 852 G | 297 G |
| record-level walks in old code | (amortised O(1), inside the 66 G) | 200 G | 200 G |
| front end, store, other record kinds | about 66 G | about 360 G (1412 - 852 - 200) | about 294 G |

So of the 791 G gap, about 62 % is outside the new core. Inside the core the ratio is
1.54x.

## G.5 Per declaration

Records matched by name (805 556 of 812 809 on Mathlib; leap prints private-name
numerals as `#0`, normalised). nm = build b10 with `NM_SKIPOLD=1` (b12 gives the same totals: 867.6 G; its per-record event counts are in `res/cmp-mathlib-b12.txt`) so that both sides
measure the core only; instructions between entry and exit of the record's check.

Mathlib, before (b6, `NM_PI1=1`, with record-level walks): nm 1799.3 G vs leap 554.7 G,
ratio 3.24, the ratio nearly constant across record sizes (3.0-3.3 for records costing
leap 2^19..2^25 instructions): a systematic factor, not outliers.

Mathlib, after (b10 + `NM_SKIPOLD`): nm 864.6 G vs leap 554.7 G, ratio 1.56.

Distribution of the ratio nm/leap (after):

| ratio | records | leap G | nm G | excess G |
|---|---|---|---|---|
| < 1/2 | 27 297 | 27.2 | 7.3 | -19.9 |
| 1/2 .. 1 | 47 285 | 58.4 | 46.3 | -12.1 |
| 1 .. 2 | 376 050 | 399.0 | 614.3 | 215.3 |
| 2 .. 4 | 293 648 | 65.8 | 155.9 | 90.2 |
| 4 .. 16 | 50 059 | 4.0 | 24.2 | 20.2 |
| > 16 | 11 217 | 0.3 | 16.6 | 16.2 |

By size of the record in leap: ratio 2.4 at 2^15 instructions, 1.85 at 2^17, 1.55 at
2^20, 1.48 at 2^23, 1.41 at 2^25-2^26, 1.16-1.3 above. Small records carry a fixed
per-record cost in the prototype (conversion of the record's terms to nodes, constant
loading, level interning through std hash maps); large ones converge towards 1.2-1.4.
On Init the after-ratio is 1.23 overall and below 1 for records above 2^23 instructions.

The 30 records with the largest absolute excess (after) are in
`proto/res/cmp-mathlib-b10.txt`. They are of three kinds:

- **Pinned Nat primitives** (`Nat.xor` 0.80 G, `Nat.lor` 0.72 G, `Nat.land` 0.61 G,
  `Nat.mod`, `Nat.div`, `Nat.gcd`): con-ron's certification of the pinned operations, old
  code, no counterpart in leap. About 3 G in total.
- **Arithmetic side-goal proofs** with ratios 10-100: e.g.
  `ModularForm...DimensionFormula...eq_zero...` 1.38 G vs 0.06 G,
  `arithGeom_eq._proof_1_2` 0.97 vs 0.08, `Real.pi_lt_d6` 0.58 vs 0.006,
  `Nat.choose_mul._proof_1_2` 0.32 vs 0.02, `WeakPNT...isEquivalent_primeCounting._proof_1_2`
  0.68 vs 0.03. In leap each of these is a few thousand values and a few hundred
  unfoldings, **and so it is in the prototype** (per-record events of the final build:
  `...eq_zero...` 4 807 values, 435 unfoldings, 569 conversions; `Real.pi_lt_d6` 4 937
  values, 421 unfoldings), yet it spends 0.6-1.4 G instructions there. The cost is
  therefore outside the counted events. These are `norm_num`-style proofs over large
  numerals; my inference, not verified by a profile of one record, is that it is con-ron's
  own bignum arithmetic in the Nat primitives (multiplication, division, gcd on long
  literals; `ron::nat::mul_row` is visible in the Mathlib profile) against leap's
  `num-bigint`. That is old code reused by the module, not the machine design.
- **Large category-theory / algebraic-geometry records** at ratio 1.3-1.8
  (`isIso_ranCounit_app_of_isDenseSubsite` 0.69 vs 0.53, `mateEquiv_vcomp` 0.46 vs 0.26,
  `variableChange_Δ` 0.36 vs 0.20): the systematic factor.

Records examined with a histogram of unfolded constants and iota recursors in both
checkers (`NM_WATCH` / `LEAP_WATCH`), all from Init:

| record | leap | nm | what differs |
|---|---|---|---|
| `Char.succ?_eq` | 0.005 G; 121 unfoldings; top: `OfNat.ofNat` 12, `instOfNatNat` 8 | 0.12 G; 6 239 unfoldings; `Nat.rec` iota 4 095, `Nat.casesOn` 2 050, `Nat.add._f` 2 049, `Nat.add.match_1` 2 049 | The prototype runs `Nat.add` structurally 2 049 times: an addition with the literal 2 048 (`Char.numSurrogates`) and a non-literal other operand is unfolded one successor at a time. leap never unfolds `Nat.add` in this record. Where the prototype enters that loop was not isolated (the conversion trace at depth 3 does not show it; it is below a whnf). Not the pattern behind the Mathlib arithmetic outliers (those have few unfoldings, see above). |
| `Char.succ?_eq._proof_1_10` | 5 008 unfoldings, 16.7 K values | 12 451 unfoldings, 109.6 K values | same family |
| `Nat.allLTTR_eq_true._proof_1_2` | `Int.rec` 14, `List.rec` 14, `HAdd.hAdd` 16 | `List.rec` 107, `Int.rec` 104, `HAdd.hAdd` 52, `Int.add.match_1` 43 | The prototype evaluates the same `Int`/`List` computation about 7 times as often: the result of a reduction is not shared where leap shares it (leap stamps every value on a whnf trail with the result; the prototype memoises only the start and the cheap-whnf result). Inferred from the counts. |
| `Array.extract_append_extract._proof_1_1` (omega certificate) | `List.rec` 3 672, `List.casesOn` 2 283, `HAdd.hAdd` 939, `List.zipWithAll._f` 868 | `List.rec` 3 390, `List.casesOn` 2 562, `HAdd.hAdd` 1 148, `List.zipWithAll._f` 934, and **`Lean.Omega.Constraint.sat'` 2 047** | The computation proper is step-for-step the same. The prototype additionally unfolds the proposition-valued definition `Constraint.sat'` 2 047 times; leap not once. leap's budgeted congruence pass and proof-irrelevance-before-delta order are the candidates; not verified. Instructions: 0.30 G vs 0.17 G. |
| `String.fromUTF8Lossy_surrogate_append._proof_1_10` (largest Init record) | 1.03 G; 390 K values; 113.8 K unfoldings | 1.41 G; 1 041 K values; 113.5 K unfoldings | Same unfoldings, 2.7x the values: the prototype's binary application nodes and one frame per closure against leap's N-ary neutrals. |
| `Lean.Runtime.Big.divNLoop._unary.eq_def` | 0.11 G; 22.0 K conversion iterations; 43.2 K node inferences | 0.14 G; 17.9 K conversions; 10.0 K node inferences | Inference-dominated record; the prototype infers a quarter as many nodes (its memo ignores leaves and is keyed on trimmed frames) and is near parity. |
| `Lean.Runtime.Big.mul._unary._proof_12` | 0.31 G | 0.20 G | leap slower (one of 74 582 Mathlib records where the prototype needs less than leap). |

## G.6 Results after this stage

Final build (b12 defaults: `NM_PI1=1 NM_STRICT=1 NM_RED=1 NM_FRC=1`, everything else as in
the first stage; MUST items kept: typed lambda/eta, iota certificates, K major-type
comparison, restricted union-find, lazy thunks for beta-redexes and lets).

| input | stock G | first stage G | final G | vs stock | leap G (this machine) | final / leap | max RSS MB |
|---|---|---|---|---|---|---|---|
| init | 194.2 | 107.2 | 82.3 | 2.36x | 47.1 | 1.75 | 870 |
| std | 307.6 | 180.4 | 138.9 | 2.21x | 74.6 | 1.86 | 1402 |
| con-leche | 291.7 | 198.9 | 157.6 | 1.85x | (format not supported) | – | 1320 |
| cslib | 1167.9 | 854.4 | 530.3 | 2.20x | 235.5 | 2.25 | 3915 |
| mathlib | 3499.2 | 2813.5 | 1412.4 | 2.48x | 621.6 | 2.27 | 8930 |

All five accepted with stock's declaration counts. The 483-file verdict set: 0 changed
lines against stock with the final defaults, and 0 with `NM_STRICT=2`
(`res/v10-b12.txt`, `res/v9-strict2.txt`). The first attempt at item 1 broke
`good/perf/loop-unfolded-once` (memory): eager spines removed the thunk identity that the
same-node rule relied on; fixed by remembering for each eagerly built value the
`(frame, node)` it came from and applying the same-node rule to those origins.

Mathlib steps of this stage: 2813.5 (first stage) -> 2124.5 (one-sided proof
irrelevance) -> 1624.9 (eager neutral spines) -> 1409.4 (unfold memo + frame cache) ->
1412.4 (same, with extra counters). With the invalid `NM_SKIPOLD=1`: 1214.4 (b12, includes the per-record accounting overhead; b10: 1208.9) G.

## G.7 What I would do next, in order of measured or bounded value

1. Per-node "dependencies declared" bit and level-parameter mask at ingest, replacing the
   two per-record walks: 200 G on Mathlib (measured), valid by leap's argument (the
   environment only grows).
2. A faster front end, or at least no second term store: up to about 220 G (difference to
   leap's ingest; measured on both sides, not attributed further).
3. The tail of records with ratio above 4 is 36 G on Mathlib: bignum primitives (inferred
   cause of the largest ones), the `Nat.add`-with-literal loop and the `Constraint.sat'`
   unfolding (G.5).
4. `(env, node)` telescope types and N-ary spines: bounded by the value-count difference
   (427 M vs 175 M values), which is most of the remaining 297 G in the core.
5. Eager beta (`NM_STRICT=2`): 1.7 % on the final build, conflicts with MUST item 2.

## G.8 Not done in this stage

- No PGO build of leap; the arena figure of 475 G is not reproduced.
- "Bytes allocated" was not counted in either checker (peak RSS only).
- Conversion outcome paths are counted in leap by function entered (G.2, G.3), not as
  one exclusive outcome per call.
- No full conversion traces of both checkers on one record; the per-record comparison is
  by event totals and by the histogram of unfolded constants.
- The 30 largest Mathlib excess records were classified from their names and event
  counts; only Init records were examined in detail.
- Budgeted congruence, signatures, telescope types, small regions: not ported.
