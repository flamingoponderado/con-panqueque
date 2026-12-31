# LIFT: lifting Pancake function bodies to Lean (units U1 to U3; §11 is the newest)

Status: trial unit. Branch `lift`, files under `ConPanqueque/Lift/`. Nothing here is imported
by the root module; build with an explicit target (`ConPanqueque.Lift.Checker.TabLift`).
No `sorry`, `native_decide`, `bv_decide`; axioms of the lifting theorems are
`[propext, Classical.choice, Quot.sound]`.

## 1. What was built, in one paragraph

The plan (PANCAKE-PROOF-PLAN §3.3) asked for a judgement `Lifts` proved per function by a
chain of construct lemmas. What was built instead is a *denotational* lift: a Lean function
`den` from Pancake syntax to terms of a small monad `PM`, and ONE theorem `den_sound`, proved
once by recursion on syntax with one construct lemma per node. The per-function Pancake-level
proof is therefore empty. What remains per function is Lean-to-Lean: rewriting `den` of the
concrete body into a readable term (`lift_norm`, a fixed `simp only` set). A generator emits
both the syntax tree and that rewriting step for every function.

## 2. Definitions

| File | Lines | Content |
|---|---|---|
| `Mem.lean` | 114 | `W = BitVec 64`; `St σ = {mem : W → W, clock, ffi}`; `Ctx` (code, exception shapes, memory domain, base/top); `mk C locals s` builds the Pancake state; `ld64/ld32/ld8`, `st64/st32/st8` |
| `Exp.lean` | 201 | locals as a static name list `ns` plus a value list `vs` (`idx`, `look`, `envOf`); `WfE`; `evalE : … → Option W`; `evalE_sound` |
| `Sem.lean` | 278 | `Out` (`ret`, `exn id w`, `timeout`, `final ev`, `fault`); `PM σ α = St σ → Out σ α`; statement results `SR` (`norm vs`, `brk vs`, `cont vs`, `retv w`); combinators `ev, upd, seqS, popS, while, call, tick, ffi, retS, throw`; `WfP`; `den`; `Prog`, `arity`, `fn` (by level), `F` (level-free) |
| `Rel.lean` | 176 | `Rel` (statement) and `RelF` (function body seen from its caller) |
| `Constr.lean` | 334 | construct lemmas: skip, annot, break, continue, tick, return, raise, assign, store (64/32/8), seq, if, dec, while |
| `Call.lean` | 223 | `lifts_call` (tail call, call with/without target, handler), `lifts_decCall` |
| `Sound.lean` | 188 | `lifts_extCall` (FFI), `den_sound` |
| `Top.lean` | 228 | `CtxOK C P exns`; `fn_sound`; `F_lifts`; `F_unfold` |
| `Ast.lean` | 66 | names as byte lists (`nm`), `lookup_of_idx`, `arity_of_lookup`, `Fd`, `F_some` |
| `Norm.lean` | 236 | normalisation lemmas and the tactic `lift_norm` |
| `Import.lean` | 276 | untrusted tool: `.pnk` → syntax file + lifting file |

Kit total: 2,320 lines.

**Fault-freedom.** `Rel`/`RelF` are functions of the lifted outcome. For `ret/exn/timeout/final`
they fix the Pancake result and the whole final state (memory, clock, FFI; for normal statement
outcomes also the locals). For `fault` they say only that the Pancake result is `error` (or, for
a body, one of the results a call turns into `error`). So "the lifted function does not return
`fault` from `s`" gives "the Pancake semantics is not `fail`" (findings 2/3 of the plan), and it
is a statement about a Lean function.

**Clock.** The Pancake clock is a field of `St`. Loops are `whileN` with fuel = current clock.
Functions: `fn C P n` by recursion on a level; `F C P` uses level `clock + 1`. That the level
does not matter comes from soundness plus the fact that `RelF` determines the outcome
(`relF_fun`), not from a separate monotonicity proof. Nothing per function.

**Calls.** `den` takes the meaning of callees as a parameter `Φ`; `den_sound` assumes `Φ` sound
up to the current clock (`SoundΦ`). `F_unfold`: `F C P f ws = retS (den C (F C P) params body ws)`.

**The theorem per program** (`F_lifts`): if `CtxOK C P exns`, `arity P f ws = some (ps, b)` and
`F C P f ws = some m` then `RelF C (evaluateHOLFiniteState (mk C (envOf ps ws) s) b) (m s)`.

**Fragment** (`WfE`/`WfP`): shapes `one` only, no Pancake global variables, no struct
expressions, no shared-memory primitives. The whole of `nm.pnk` (627 functions) is in it:
`prog.all (WfP exns ·)` is proved by `decide +kernel` in 14.5 s.

## 3. Order of a construct lemma's proof

Every construct lemma follows the same five steps: (1) rewrite the evaluator by its clause;
(2) replace expression evaluations by `evalE` (`evalE_sound`); (3) split on their results;
(4) split on the outcome of each sub-statement and rewrite with its `Rel`; (5) close by `rfl`
on `mk` states. `den_sound` applies them by pattern matching on the syntax.

## 4. How the program text gets into Lean

`lake env lean --run ConPanqueque/Lift/Import.lean FILE.pnk OUT.lean NAMESPACE [fun …]`
parses with Flapjack's parser and prints, as Lean source, one `def b_f : ProgHOL 64` per
function, `prog`, `exns`; and a second file `OUTLift.lean` with, per function,
`ar_f` (where it is in the program), `s_f`/`l_f` (the lifted function, found by `lift_norm`;
the term is not written by the generator, the hole is filled by `rfl`), `F_f` and `lifts_f`.
Functions are emitted callees first; a function that is recursive or above a recursive one
(369 of 627) keeps such callees as `Fd C prog g args`.

Measured on the whole of `nm.pnk`: parse 5.3–9.5 s; syntax file 1.98 MB, 23.9k lines,
elaborates in 35 s. So the import itself is not a cost.

Two things found on the way:

* The Flapjack revision this repository builds with does not localise variables under
  `ld32`/`st32` (it follows CakeML's `localise_prog`, which has no clause for them); the
  compiler that builds the checker does. The tool re-localises (`fixP`). The tree that is lifted
  must be shown to be the tree that is compiled; today that link is this untrusted pass.
* `nm.pnk` has no Pancake global variables: its "globals" are memory cells at constant
  addresses, and its two exceptions have shape one. That is why the fragment suffices.

## 5. Trial

Sample `Checker/Tab.lean` (generated): 14 functions, 227 statements, among them the five kinds
asked for: `bg_nlimbs`, `bg_len32` (loads, shifts, compares), `tab_get` (hash probe loop with
two returns), `tab_put`, `tab_new` (stores of both widths), `tab_put_ret`/`tab_grow_ret`
(calls, tail calls, early returns), `c_row`, `tab_grow` (memory-cell global, `throw Err`,
nested loops, FFI `@release`).

| | measured |
|---|---|
| hand-written proof lines per function | 0 (9 generated lines) |
| `TabLift.lean` (14 functions, 227 statements) | 6.1 s wall, about 4.5 s after imports: about 0.3 s per function, 20 ms per statement |
| `lift_norm` per function | 20–600 ms |
| whole program, one file | first attempt failed (below); achieved later: §12 |

First whole-program attempt (generated, not committed): in a 560 s limit Lean got through 74
functions (1,357 statements). 72 succeeded. `far_cons` (35 statements) failed with simp's
step limit; `fr_make_slow` (59 statements) took 154 s in the kernel and failed with "deep
recursion". Peak memory 17–22 GB. The causes were not diagnosed. Suspects: local lists
after a join are opaque (`x.getD i 0`, `(x.set i v).set j w`), so terms grow with the number
of assignments after an `if`; the side condition "this branch never falls through" (`NoFall`)
is re-proved at every nesting level; simp proof terms are large for the kernel.

Readability of the result (see `#print s_tab_put_ret`): straight-line code is good (named
loads, plain `BitVec` arithmetic, `if c then … else …` on propositions). After a join or
inside a loop the locals are positions in a list, which is correct but not pleasant; loop
state is the list of all variables in scope.

A fault that is easy to miss: a shift by a variable amount faults in Pancake when the amount
is 64 or more, so `tab_get` and friends carry `if v.toNat < 64 then … else fault`. Fault-freedom
of the hash tables needs the invariant on the stored shift.

## 6. What did not work

* The per-function chain of the plan was not tried; the generic theorem made it unnecessary.
* `decide`/`rfl` through the elaborator on program lookups and on `WfP` for 627 functions: the
  first whole-program run used 22 GB and was stopped after 9 minutes. Replaced by
  `decide +kernel` and position lemmas (`lookup_of_idx`).
* Rewriting a comparison under an `if` left the old `Decidable` instance in place, so the lemma
  did not match; the instance had to be a parameter (`ite_cmp`, `val_cmp`).
* `⟨_, by …; rfl⟩` gives no definition for recursive functions; they are tied through `Fd`.
  This is generated but was exercised only on the part of the whole-program run that finished;
  no recursive function is in the committed sample.

## 7. Does the design hold

Yes for soundness and for cost of the Pancake-level proof: one theorem, done, covering every
statement form the program uses. Open for the Lean-side normal form at scale: it is cheap on
small and medium functions and fails or is very slow on some functions of 35–60 statements;
the largest function has 1,602 statements, ten have more than 140.

Not done in this unit: any proof ABOUT a lifted function (a loop invariant for `tab_get`);
readable formulas for `ld32/st32/st8` (only `ld8` has one); `CtxOK` for the real context (the
code table of the compiled program equals `prog`); the link from `RelF … ≠ fault` to
`semanticsDecls ≠ fail`.

## 8. Revised estimate

* Lifting the whole program: no hand proof. Remaining engineering to make the normal form
  scale (keep joins as named tuples instead of lists, or stop at a coarser normal form and
  normalise on demand inside proofs; split the output into several files): 3–6 days, with the
  risk that the largest functions need `den` used un-normalised.
* The work the plan priced per statement moves to the specifications over lifted functions.
  That rate is still unmeasured; U1 gives no evidence about it.

## 9. Next unit

1. Diagnose `far_cons` and `fr_make_slow`; make all 627 liftings build, in files of about 50
   functions; record time and memory.
2. One real proof over a lifted loop: `tab_get` against a table invariant, including
   fault-freedom (domain of the loads, shift below 64) and termination within the clock.
   This measures the rate that decides the whole plan.
3. `CtxOK` for the compiled program and the top-level link to `semanticsDecls`.

## 10. Second unit: the first proofs about lifted functions

Proved (standard axioms only):

* `tab_get_assoc`, and `tab_get_pancake` for the Pancake evaluator: under `TabAt` (the memory
  holds the array) and `TabRep` (the array holds an association list), with a clock of at least
  the number of slots, `tab_get` does not fault, returns the value of the key (0 if none) and
  changes nothing but the clock.
* `tab_put_ret_spec`: under `TabW` the lifted `tab_put_ret` writes the array
  `OA.put slots (k, v)`, keeps `TabW`, changes no word outside the counter and the area, and
  returns `v`, or ends in the tail call of `tab_grow_ret` where the load has reached one half.
  `tab_grow` itself is NOT proved. The invariant of the new array is a model lemma (`OA.put_inv`)
  and is not yet combined with this theorem; there is no Pancake-level corollary for it yet.

Kit added: `Loop.lean` (loop rule; the clock is the variant), `Probe.lean` (the probe loop of
every open-addressing table, once; exits through scopes and sequences; tail calls),
`Mem32.lean` (32-bit loads and stores as `lo32`/`setLo`), `OA.lean` (a copy of
`NM/L2/PTab.lean`, to be deleted when the branches merge).

Measured, in non-blank lines:

| | statements | lines for this function only | per statement | checking time |
|---|---|---|---|---|
| `tab_get` | 11 | about 108 (17 of them the body restated by hand) | about 10 | 1.5 s |
| `tab_put_ret` | 18 | about 197 (30 of them the body restated by hand) | about 11 | 3 s |

Reusable: kit 355 lines (without `OA.lean`), facts about the table's memory about 110 lines.

What this does and does not say. Two functions, both dense table primitives. At 10 to 11 lines
per statement the 13.9k statements of the program would cost about 140–150k lines, the top of
the plan's range of 90–146k, before the representation relations. Straight-line and call-heavy
code may be cheaper; that is NOT measured. The restated bodies can be generated.

Two lessons on cost:

* Keep the lifted body behind a named definition and prove one lemma per iteration. With the
  whole term unfolded inside the loop rule the kernel took six minutes and failed with "deep
  recursion"; split, the same proof takes under two seconds. `fr_make_slow` fails with the same
  message; whether the cause is the same has not been checked.
* `omega` over several nested `/` and `%` does not finish. One lemma per byte, with only the
  hypotheses it needs, takes milliseconds.

Next: one call-heavy engine function (to measure the other kind of code), generation of the
restated bodies, `tab_grow`, and the two normalisation failures of §5.

## 11. Third unit: a calculus without clocks, call-heavy code, recursion

**The change of statement.** The proofs of §10 count clock units and prove that the loop ends.
Soundness needs neither: the compiler theorem asks that the Pancake semantics is never `error`,
and a verdict exists only on runs that end. `Wp.lean` therefore defines `wp m Q X s`: no fault;
a normal result satisfies `Q`, an exception `X`; a time-out or final FFI event is allowed; the
clock does not grow. Because the last clause is part of `wp`:

* a loop needs an invariant and nothing else (`wp_while`);
* a call needs the callee's `wp` and nothing else (`wp_call`);
* recursion is closed once (`Ref.rec` in `Ref.lean`): a call runs with strictly less clock, so the
  bodies of a recursive group are proved assuming the group's specifications at smaller clocks.

`Ref R n m f s` is the form the engine proof uses: from every state related to the model state
`s` with at most `n` clock units, a normal result of the lifted `m` is the result of the model
function `f`, with related final states. The direction is that of L2b (a run of the program is a
run of the model); exceptions prove nothing.

**Measured** (`Checker/CallsWp.lean`): `ensure_sort`, `ensure_pi`, `ensure_pi_slow`, `pi_dom`,
`pi_dom_slow`, `check_arg_slow`, `const_type` of `13_tc.pk`, against model functions on an abstract
state; the reads, the relation and the callees' specifications are hypotheses (`Eng`). 42
statements, 104 non-blank lines with the model functions included: **about 2.5 lines per
statement**, against 10 to 11 for the table primitives of §10. Checking takes 2 s.

What this does and does not say. It is the easy end of the engine: short functions, no loops,
reads given as hypotheses in exactly the needed form (proving those once is the memory relation,
not measured). Functions that move words themselves (`fr_make_n`, `mk_app`, the parser) will be
nearer to §10, though without its clock arithmetic. With `Ref.rec` proved and not yet used on the
real recursive group: there the model side needs its fuel (`f` with enough fuel, `Ref.model`).

**A whole table with writes, growth and a runtime call** (`Checker/MemoWp.lean`, `Checker/Double.lean`,
`Checker/MemoPut.lean`): the seven functions of the memo table of nm-pancake after M6 (4-byte slots
`tag | row number`), 109 statements, lifted from the text. What a caller sees is one predicate,
`Memo C A m f`: memory `m` holds, inside the words `A`, a table with the values `f : field -> key -> value`,
0 where there is none.

* `memo_put_wp`: `f` changes at one point, no word outside `A` changes. The capacity test may throw.
* `memo_grow_wp`: growth leaves `f` as it is (doubling, clearing, entering every row again).
* `ev_get_val`, `tyt_get_val`: the lookups return `f`'s value (or the frame's own cell).

Kit parts this needed, for every table: `WpProbe.lean` (the probe loop: one obligation, for the body at
one slot), `MemFrame.lean` (what a 32-bit store does to every other read), `Hint.lean` (a runtime call
that is a hint), `rtab_enter_wp` and `rtab_double_wp` (generic in the payload, so also for `T_VT`, `T_FT`).

Assumption on the runtime (`HintOk`): `@release` leaves the state of the outside world as it is and
returns zero bytes for zero bytes. It is part of the trusted runtime, like the other FFI calls.

Lines, not counting blank ones:

| | lines |
|---|---|
| kit (three files) | 408 |
| generic index, `rtab_enter`, `rtab_double` | about 430 |
| memo table: relation, row writes, insertion | about 460 |
| `memo_grow_ret` 180, `memo_put` 108, lookups 59 | 347 |

That is about 7 lines per statement for this table alone and 11 with the generic parts, against 2.5 for
the call-heavy functions above: a table that writes is NOT cheap, the cost is in the relation and in
the row insertion, not in stepping through the text.

The code by kind (nm.pnk after M6, counting `;`):

| | functions | statements |
|---|---|---|
| no store, no loop | 252 | 2,225 |
| a loop, no store | 100 | 2,234 |
| stores, no loop | 127 | 4,035 |
| stores and a loop | 155 | 5,511 |

At 2.5 to 3 lines for the first two kinds and 7 to 11 for the others: about 80k to 120k lines. This
extrapolates from two samples (42 and 109 statements), and the front end is in none of them.
So the generic parts have to carry more: the other tables on `rtab_enter`/`rtab_double`, one
insertion lemma for rows of any shape.

**From memory to the flat machine without the packed table** (`Checker/MemoFlat.lean`; `new-machine` is
merged into this branch for it). `MemoFlat C A I nf m ev ty`: the frames' own cells together with the
memo table hold the flat machine's value memo `ev` (the association list `s.c.ev` of `NM.L2`) and a type
memo `ty`. `ev_get_flat`, `tyt_get_flat`: the lookups return what the lists hold. `put_own`,
`memo_put_flat`: the ways `eval_app2` enters a value (cell free, cell of this node, table) are the cons
that `NM.L2.evPut` makes.

So the slot arrays of L2b (`tabGetP`, `evPutP`) are not needed for tables proved in memory: `Memo` says what
they say, and the relation can go straight from memory to the flat state. What L2b remains needed for
is the packing of rows (values, frames, nodes) into words.

Next: the same for the value and frame rows, then `eval_app2` as the first function of the recursive
group proved against `NM.L2` (its calls as `Ref` hypotheses).

## 12. The whole program, and the value rows

**All 660 functions of `nm.pnk` are lifted** (18,164 statements; nm-pancake f933c2a). One file, 9 min 19 s,
no errors, no `sorry`; `Nm.lifts_main` depends on `propext`, `Classical.choice`, `Quot.sound` only. It says
that the Pancake semantics of `main` is `l_main`, under `CtxOK` (still to be shown for the compiled
program). The generated files (`Checker/Nm.lean` 2.0 MB, `Checker/NmLift.lean` 1.2 MB) are not committed:

    lake env lean --run ConPanqueque/Lift/Import.lean nm.pnk ConPanqueque/Lift/Checker/Nm.lean ConPanqueque.Lift.Nm

and `NmLift.lean` needs `set_option maxHeartbeats 0` after its `maxRecDepth` line.

What had failed was the kernel, not the size of the terms:

* it unfolded `st32 C m (x + K) v` and counted the constant `K` in unary. `ld32`, `ld8`, `st32`, `st8` are
  now opaque constants with a proved equation (`ld32_def`, ..);
* simp left steps "true by `rfl`" for the kernel to find again (`implicitDefEqProofs := false` in `lift_norm`);
* and/or/xor/add with 3 to 5 arguments had no rewrite rule; the step limit was too low;
* `pre_load` was one run of 1,601 stores: nm-pancake now stores the prelude in 26 pieces.

The same trap exists in hand proofs: a constant address or a hash compared by evaluation. State the
equation on the constants alone (`tyA_text`), and prove projections of a state by rewriting (`ixOwn_push`).

`Checker/Whole.lean`: the functions proved in the trials ARE functions of the whole program (each by `rfl`).

**The value rows** (`Checker/ValsWp.lean`, `ValsNew.lean`, `ValsGrow.lean`): `ValRep C m S`, the memory holds the
value store `S` (rows, spine pool, index, counters).

* `intern_spec`: `intern` returns the id of the row with these words and changes nothing, or there is no
  such row and it adds one with the next id; every old row keeps all its words, memo columns included.
* `ValRep.push`: the insertion for a row of ANY shape, once the row's own words are written (for `mk_app`).
* `vt_grow_wp`: the index rebuilt with twice the slots, every hash recomputed from the row's words.

**Against the flat machine** (`Checker/ValsFlat.lean`): `intern_flat`, `intern` does what `NM.L2.internV` does.
`VFlat I S vals`: the rows of `S` are the rows `vals` under an increasing translation `I` of ids, together
with the λ-type rows (tag 10), which the flat machine does not have. The flat machine has room whenever
the program did not throw.

**Shared loops** (`Loops.lean`): `wp_fold` (hash a list of words), `wp_cmp` (compare two lists), `wp_copy`
(copy a list), for any arrangement of the locals. For `mk_app` and the frame constructors.

Lines, not counting blank ones: `ValsWp` 195, `ValsNew` 337, `ValsGrow` 527 for `intern`, `intern_new`,
`vt_grow_ret` (`rtab_enter` and `rtab_double` were done before). The rate per statement is as for the
memo table: a store that is written is not cheap.

**Spines** (`Checker/SpineWp.lean`, `SpineNew.lean`, `SpineFlat.lean`): `mk_app_spec` and `mk_app_flat`, `mk_app` does
what `NM.L2.mkApp2` does. Stated on the function of the whole program (`Nm.l_mk_app`). It covers the
shared end of the pool, the copy, the growth of the index and the depth of the new row
(`mstep`, the running maximum).
- Assumption on the caller: the arguments lie in the used part of the pool, or above the rows and away from
  the pool's fill pointer (`MoreOK`). The scratch stack (`SSB`) is such a place.
- `wp_full` is the end every constructor shares (count, grow if half full).
- `mkNew` is the text after the lookup, copied from the lifted form; the proof breaks if the text changes.
- A comparison loop needs its locals and its text compared after the state is known: `wp_cmp'`.

Lines, not counting blank ones: `SpineWp` 525 (about 120 of them the copied text), `SpineNew` 454,
`SpineFlat` 97, `ValsFlat` 319, `Loops` 259.

**Frames** (`Checker/FrameStore.lean`, `FrameCommit.lean`): `fr_commit_spec`, `ft_grow_wp`. Rows have variable size and lie one
after the other (`Chain`). Frame tags have 4 bits, so the tag lemmas are there a second time. The seven
header writes are a lemma of their own (`header`): in the main proof each `omega` saw forty hypotheses
and the proof ran out of steps.

**Both stores** (`Checker/Stores.lean`): `Stores` is the invariant of the value store and the frame store
together: the two representations, the relations to the flat machine (`VFlat`, `FrFlat` over `NM.L2.FRep`),
and that the areas do not meet (`AreaV`, `AreaF`). `intern_stores`, `mk_app_stores`, `fr_commit_stores`:
each operation is `internV`, `mkApp2`, `internF` and gives `Stores` back; ids in use keep their words
(`IdExt`).

**The start state** (`Checker/StoreInit.lean`): `tab_new_wp`; `Stores.init`: two empty tables of any size
and the three counters are the empty stores; `stores_exist`: a memory that satisfies `Stores`, so the store
theorems are not about nothing. The empty stores have no frames (the smoke test of the flat machine has
one; the theorems about it start from any well-formed state).

**Emptying a table** (`Checker/Reset.lean`): `tab_reset_wp` for tables with 4-byte slots. `Two` now has the
exact descriptor word at +48 (first size 16 bits).

**Calls to the runtime** (`Lift/Calls.lean`): three assumptions, for each name the one its use needs.
`HintOk` (`Hint.lean`): zero bytes come back zero. `RetOk`: the call returns, the bytes may be anything
(`@release` on value rows in `region_reset`). `KeepOk`: the array comes back as it was (`@stat`, `@huge`).
Both buffers have to be mapped: Pancake reads them. Up to nm-pancake f933c2a the program gave an id or the
error code as the length of a buffer at address 0, which is not mapped, so by the semantics every run
failed (`@stat` 100 at the end of each run) and the compiler theorem would have said nothing. Since
33722d8 the ids come with a mapped buffer and the verdict code is the fifth word of the block.

**Tables with 16-byte slots** (`Checker/Tab64.lean`, `Tab64Grow`, `Tab64Put`, `Tab64Reset`): `Map64 C m d p cap f`, the
table with descriptor `d` is the finite map `f` (0 = no entry). `tab_get`, `tab_put`, `tab_put_ret`, `tab_grow`,
`tab_clear`, `tab_reset` are proved against it. Emptying gives memory back that is not zero, so there is a
fourth assumption on runtime calls, `DropOk`: every byte comes back as it was or as 0.

**Between two regions** (`Checker/RegionTabs.lean`, `RegionReset.lean`): `region_reset_wp`: all tables of a region are
empty, the counters have their first values, the keys of the two caches are zero, nothing else changed; `Post.stores`:
the stores are then the empty stores of the flat machine. The addresses are the ones the start gives (the order of
the `tab_new` calls). `bg_trim` is a parameter (`BgSpec`) in these files.

**Tables with 8-byte slots and the big numbers** (`Checker/Tab8.lean`, `BigTrim.lean`): `Set8`: the table is a set of
words (hash in the upper half, id in the lower); `itab_grow`, `tab_clear`. `BigRep`: the store of the big numbers
(rows, limb pool, table). `bg_trim_wp`: the numbers below the bound are kept with their limbs, also when the memory
given back starts in the middle of a word. `region_reset_big`: `region_reset` with `BgSpec` proved.

A trap: introducing any hypothesis makes Lean evaluate the head of the goal, and `if 0x7FFFFFFF00000000 <= x + 0x100000000`
is then decided successor by successor ("maximum recursion depth", which no option raises). Give the sum a name first.

**The start** (`Checker/TabNew.lean`, `NmInit.lean`, `LvlInit.lean`): `Virgin m p`: the table space from `p` on is
untouched. `Made.new`: `tab_new` makes one more empty table of any of the three kinds and touches only the
descriptor. `lvl_init_wp`, `bg_init_wp`, `nm_init_wp`: after them the level store, the big numbers and the first
region are empty (`Started`: `region_reset`'s `Post`, the type table, fuel). `@huge` needs `KeepOk`.

**One invariant** (`Checker/Mach.lean`, `MachInit.lean`): `Mach`: the stores together with the memo of values and types; each
constructor keeps it and writes only inside its own area. `Far.lean`, `FrCopy.lean`, `FrMake.lean`, `FrFor.lean`: reading far
cells and frames, `fr_make_slow`/`fr_make_c` without a new binding, the frame cache; `fr_for` is the model's `frFor`.

**The evaluator** (`Checker/EvalInv.lean` … `EvalTop.lean`): `eval_all`: the text of `eval` (with `eval_c`, `eval_app1`,
`eval_app2`, `force_app`) is the evaluator of the flat machine on every run that ends. The recursion is closed by induction on the
clock. It takes the level functions as a contract, `LvlSvc`.

**The level store** (`Checker/LvlModel.lean`, `LvlRep.lean`, `LvlInst.lean`, `LvlList.lean`, `LvlSvc.lean`, `LvlStart.lean`, `LvlIns.lean`):
`Reps`: rows of levels, lists and instances, their tables, the memo tables of `linst` and `lsinst`. `lv_mk` stores a level whose
children are stored, `ll_mk` a list, `inst_mk` an instance, `linst` and `lsinst` the substituted level and list. `lvlSvc` is the contract, proved;
`lvl_init_reps`: the store `lvl_init` leaves in zeroed memory satisfies `Reps`. A name list has a ghost value that no list of levels
has, so an id tells the value for both kinds.

`eval_lvl` (`Checker/EvalLvl.lean`) puts the two together: no contract of a function of the program is left. What it still assumes: the
program context (`CtxOK`), the memory map (`DomL`), `DropOk` for `@release`, and the invariant `Pre` at the call.

Both copies of the evaluator are covered (`wr` in `eval_lvl`): `eval`, and `evalw`, which the engine calls and which notes for the value of
a strict application the frame and node it came from. The column of these origins is part of the machine's invariant (`OrgOK` in
`Checker/Mach.lean`: 0 for no origin, else frame and node in one word), and `Checker/EvalOrg.lean` has the write (`wp_org`, the model's `orgW`).
Each proof is stated once and split over the two copies.

`Checker/FarCons.lean` has `far_cons`, which makes the list cells for the slots of a frame beyond the 63rd (`far_cons_wp`, over the invariant
`FarTab` of the table `T_FAR` and the cell counter). The frame constructors that add bindings are over it: `fr_make_slow` with a new
innermost slot (`Checker/FrPush.lean`), the cached `fr_make_c` and `fr_open` (`Checker/FrOpen.lean`), and `fr_make_n`
(`Checker/FrMakeN.lean`). `fr_open_wp` and `fr_make_n_wp` say that the result is the model's `frMake`, over far cells that may have grown
(`FrGot`). `fr_make_n` expects the words of the new bindings to lie outside the frame rows.

Evaluation under pending bindings (`eval_n`, `evalw_n`) builds no frame for a variable, a leaf or a projection, so the flat machine has a
function of its own for it: `evalN` in `NM/L2/EvalN.lean`, with `evalN_sim`: its result is the model's evaluation under the extended frame.
`Checker/EvalPend.lean` proves that both program functions are `evalN` (`evalN_lvl`, no contract of a program function assumed). There the
far cells may grow, so the result `ResG` says which cells hold afterwards, and `EvM.frGot` is the step of the invariant `EvM` for a new
frame.

### The engine: application and `whnf_core`

`Checker/Eng.lean` states what holds when a function of the engine is called (`EPre`) and what it has done when it returns (`EStep`, `ERes`).
The memo words of the value rows are ghost columns of the machine's invariant (`Gh`, `ColOK` in `Mach.lean`); `Cols` says that the columns of
weak-head reduction hold the model's tables `wcc`, `w`, `red`, `unf` and the probe budget. The words `VWCC` and `VW` are other memos in rows
that are not reducible (`pi_dom` stores a domain there), so `Cols` speaks about reducible rows only. The tables of inference and conversion
are still an abstract predicate (`RestSvc`), which its later instance must show to survive evaluation and weak-head reduction. `Runs k fs a fs'`
says that the model's function ends with `a` in `fs'` for all large enough fuels.

| Pancake | model | file |
|---|---|---|
| `apply_all` | `applyAll2` | `Apply.lean` |
| `reapply` | `applyAll2` on the arguments of a spine | `Reapply.lean` |
| `whnf_core`, `whnf_core_run` | `whnfCore2` (cheap) | `WhCore.lean` |
| `force_appw` (any head) | `evalHA`, then `applyAll2` | `Force.lean` |
| `core_step` | `core2` | `CoreStep.lean` |
| `reduce_proj_core` (constructor case) | `proj2` | `Proj.lean` |
| `whnf_core_full` | `whnfCore2` (full) | `WhFull.lean` |
| `whnf` | `whnf2` | `Whnf.lean` |
| `burn` | `tick2` | `Unfold.lean` |
| `fr_root` | `internF` | `Unfold.lean` |
| `unfold` | `unf2`, `delta2`, `applyAll2` with the column `red` | `Unfold.lean` |
| `fr_build` | `frBuild` | `FrBuild.lean` |
| `iota` | `iota2`, `applyAll2` | `Iota.lean` (parts: `IotaParts`, `IotaEnd`, `IotaLvl`, `IotaRuns`) |
| `lv_never_zero` | `Level.isNeverZero` | `Case3.lean` |
| `iota_case3`, `former_never_zero_at` | `case3_2`, `resStep` | `Case3.lean` |
| `pi_dom`, `fresh`, `pi_cod` | `domM`, `fresh2`, `piCod2` | `PiDom.lean` |
| `former_sort_walk` | `formerSort2` | `Walk.lean` |
| `mk_const`, `mk_app1`, `peek_ctor`, `is_ctor_app` | `internV`, `mkApp2`, `peekCtor2`, `isCtorApp2` | `Major.lean` |
| `major_to_ctor` | `majorToCtor2` (`rescueK2`, `rescueEta2`) | `Rescue.lean`, `EtaResc.lean`, `Prepare.lean` |
| `is_nat_succ_app`, `prepare_major` | `isNatSucc2`, `prepareMajor2` | `Prepare.lean` |
| `iota_certs` | `certs2` (`pinsConv2`, `convAll2`, `certWalk2`, `certsEnd2`) | `Certs.lean`, `CertsWalk.lean`, `CertsTop.lean` |
| `rules_never_zero`, `major_is_proof` | `neverZero2`, `majorIsProof2` | `MajorPrf.lean` |
| `lv_eq`, `lvs_eq` | `Level.isEquiv`, `Level.isEquivList` of con-leche | `NfEq.lean` |

The functions call each other, so each is proved against contracts for the others on runs with less clock (`WhAt`, `CoreAt`, `WnAt`), and `whnf_knot`
closes the recursion by induction on the clock. What it still assumes, as contracts and not as axioms:

- `CnvAt`: `conv` is the oracle's `conv`; `ChkAt`: `infer_val_full`, then in any later state `check_ty_o`, are the two halves of the oracle's
  `check`, with the domain evaluated between them. `certsAt_of` proves `CertsAt` (`iota_certs`) from them and from `LvsEqAt` (`lvs_eq` is the
  comparison of level lists), which `lvsEqAt_of` proves;
- `InferAt`, `ConvAt`, `PrfAt`: `infer_val_p`, `conv_ty` and `is_proof` are the model's oracles; `FastAt`: `fast_class` is the reader inside the
  model's `isProof`, and reading twice changes nothing. `majPrfAt_of` proves `MajPrfAt` (`major_is_proof`) from the last two. `prepAt_of` proves
  `PrepAt` (`prepare_major`) from them;
- `LitCtorAt`: `lit_to_ctor` is `litToCtor2`; `SuccRd`: the word that holds the name `Nat.succ`;
- `LitAt`: `reduce_nat` is the model's `lit`;
- `ProbeOk`: when the budget is empty, `burn` throws `Probe`; this end must be allowed in every good state with an empty budget.  What the
  program does after it catches `Probe` is not yet related to the model's `.out`;
- `ProjLitAt`: `reduce_proj_core` at a string or byte-array literal is the model's `projLit`;
- `CtIn`: the tables of the engine hold the table of constants (`CtTab`: the words of the rows and of the rules);
- `RestSvc`: the tables of inference and conversion survive evaluation and weak-head reduction.

`reapply` reads its arguments in place from the spine pool, so it pins the pool (`EPre.pin`) and takes the pin off afterwards.

Name ids are below 2^27 everywhere (`Rng`, `NRow`, `KvOK`), the cap at which the front end declines. An earlier version of `KvOK` spoke about
2^32 ids; its table has room for 2^27, so no start state could have satisfied it. Now `epre_start` (`EngStart.lean`) proves the invariant
`EPre` after `region_reset`, for any number of nodes, given that the nodes and levels of the front end are in memory (`NodeRep`, `L.Rep`),
that the mapped memory is as the runtime makes it, and that no word of the constant-value cache has a later generation (`KvOld`; `KvOK.old`
says that a region leaves this for the next one). The contracts above are not covered by that check.

`UnfoldKnot.lean`: `inst_mk` for the level store in memory (`instAt_lvl`), and `whnf_knot2`, the closed recursion with `unfold`.
`IotaKnot.lean`: `whnf_knot3`, the same with `iota` proved.
`CtTab.lean`: the contracts `CtRd`, `DefRd`, `RecRd`, `CtorRd` of the parts follow from `CtIn`, and `whnf_knot4` has only `CtIn` for the table.
`CtTab.keep`: no step of the engine writes the table, so any other tables can be extended by it (`RestSvc.withCt`, `ctIn_withCt`). That the front end
builds the table is still to be proved.

The table refers to lists of names. The model gives such a list no content, so the level store keeps the lists `S` itself (`RepsN`, `LvlNames.lean`):
every writer leaves them or adds a list at the end. A list of names and a list of levels have ids of the same kind, and no invariant says that a
constant's row names a list of levels. `inst_mk` (on a miss) and `lvs_eq` (when the ids differ) test the flag of the list and throw, which never happens
for a store the program has built.

`PiDom.lean`: `pi_dom` keeps the domain of a `∀` value in its row, so the model has a table `dom` for these domains, as it has for `whnf`, and the
invariant holds the depth word of every row (`EPre.vdep`). `Walk.lean`: `whnf_knot5`, with `iota_case3` proved. `PrepKnot.lean`: `CtIn.mj` (equal lists
of names have equal ids, among others) and `whnf_knot6`, with `prepare_major` proved from the contracts above.
`CertsTop.lean`: `whnf_knot7`, with `iota_certs` proved as well, so `iota` has no contract of its own left. The rows of rules now hold the pins of a
nested rule (`RuleRow.pins`), and the rows of constructors their type (`CtW.ctor`).

**The model's side of the closed recursion.** `whnf_knot` to `whnf_knot7` are stated for any reducers `Sx`, `Sb` and oracle `O` that satisfy some
equations. `whnf_tower` (`MajorPrf.lean`) applies them to the machine whose soundness is proved, with `O i` level `i.1` of the tower `orcAt2`. All the
equations hold there by definition, but for one: an answer of `case3_2` over the reducer of a level must be the answer of the oracle, which takes its
reducer one level down. This is `tower_up`, proved from monotonicity in the fuel: `x ≼ y` says that `y` is `x` unless `x` is out of fuel, and
`Mono.orcAt2_up` says that an oracle of the tower is below every one of a higher level with more fuel. `Mono.lean` has the order and the tactic `up`,
`MonoRed.lean` the reductions, `MonoEng.lean` inference and conversion, `MonoTow.lean` the knots and the tower. Until 2026-12-25 the
hypothesis on `case3` was an equality at every fuel. That is false at the tower, so `whnf_knot5` to `whnf_knot7` could not have been applied to it;
the hypothesis now speaks about runs.

**The comparison of levels.** `lv_nf` stores a normal form of each level: a list of terms, each an atom (a parameter or none), an offset and a guard (the
parameters that must be non-zero for the term to count). `NfModel.lean` has the lists as pure data. `leqN_iff`: the test `nf_leq` answers yes exactly
if the value of the left list is at most that of the right one under every assignment. `shl_spec`, `joinL_spec`, `imL_spec`: the loops for successor,
maximum and `imax` build lists with the right values. The memory side: `NfMem.lean` and `NfAdd.lean` (`nf_subset`, `nf_add`), `NfCmp.lean`
(`nf_evalmin`, `nf_leq`), `NfLoops.lean` and `NfMk.lean` (`lv_nf`), `NfEq.lean` (`lv_eq`, `lvs_eq`). The invariant `LeqRep` says that every stored
normal form has the value of its level under every assignment and that every stored answer is that of `Level.isEquiv`; `lvl_init` establishes it
(`leqRep_start`). `NfEng.lean`: the engine's tables can be extended by this store (`RestSvc.withLeq`), and `whnf_tower2` is `whnf_tower` without the
assumption `LvsEqAt`.

This proof found an error in the program: the atom of a parameter was the id of its name, the atom of the constant was 0, and the anonymous name had
id 0 (it now has id 1, and 0 is no name). So a parameter without a name counted as the constant 0, and `Type : Type` was accepted. The atom is now the id plus one. Three scratch lists had
no bound; the program now declines when one is full.

**The classes of terms.** `fast_class` decides without inference whether a term is a proof. `FastRd.lean` (the node loops, `head_type_class`,
`var_applied_class`), `FastTy.lean` (`type_class_node` and `applied_type_class`), `FastPrj.lean` (`proj_class`) and `FastCls.lean` (`const_class`,
`term_class_node`, `fast_class`) prove that each reader computes the model's (`NM/L2/FastClass.lean`). The program keeps answers in two places the model
does not have: two bits in the flags of a value, and a byte in the row of a constant without level parameters. An answer may be kept because it does not
change: `fast2_stb` (`FastStb.lean`) says that a reader that has answered in one state gives the same answer in every later state with the same nodes and
writes nothing there. `ClsIn` is the contract of the two caches. `ClsTab.lean` proves it for tables that hold them (`RestSvc.withCls`, `clsIn_of`);
for this, `ByteSt.lean` says what a byte store leaves alone. `fastAt_of` is the contract `FastAt`, and `whnf_tower3` is `whnf_tower2` without that
assumption. `tabs3_ok`: any tables that these writes do not touch can be extended by the comparison's store, the constants and the classes.

New duties of the front end, in `CtW` and `ClsRep`: the type, the result sort and the field types of every constant are in its row, each constant has a
row of its own that is not row 0, its class byte starts at 0, and its arity is at most the number of leading binders of its type (`ArOK`).

**Literals.** The atom service now holds literals as well as levels and level lists (`AtA`, `RepsN`, `LitRep`). A literal of the model is a kind and an
id; `litR k x` says that the id is in use. The two stores behind it are the bignum files (limb pool, rows, the canonical form of a number of 2^32 or more)
and the blobs (`BlobC`: strings as code points, byte arrays as bytes, one u32 each). `Atoms.Ext` keeps the literals in use, not the whole function, since
a new number gets its id at run time.

* `LitMk.lean`, `LitOpEng.lean`: making a number and the operations on big numbers, as steps of the engine.
* `LitCfg.lean`: `CfgTab`, the configuration words (flags, and the ids of the constants a literal reduces to), kept by every step (`RestSvc.withCfg`).
* `LitCtor.lean`: `lit_to_ctor`. `NatDivmod.lean`, `LitSmall.lean`: division and the operations done inline on numbers below 2^32.
* `LitRed.lean`: `litAt_of`, `reduce_nat` is the model's `lit2`: `Nat.succ`, the fourteen binary operations, size and element of a byte array.
* `Utf8.lean`, `StrBytes.lean`: `str_to_bytes` makes the byte array `String.toUTF8` (`utf8_eq` relates Lean's encoder to the program's four cases).
* `LitListWp.lean`: `lit_list`, `byte_lit_data`, `str_lit_of_list`: a literal as a list of `Char` or `UInt8`.
* `ProjLitWp.lean`: `projLitAt_of`, `reduce_proj_core` at a string or a byte array is the model's `projLit2`.

Two changes to the program came out of these proofs: `lit_list` and `byte_lit_data` test the scratch stack for overflow, as every other push does, and
`lit_list` takes the id of the blob and reads its place again for each element, because the invariant speaks of ids and not of addresses that were read
before other values were made.

New duties of the front end: `CfgTab`, with `strOk` and `bytesOk` the flag together with the test of the structure's table (`tblIs`).

`LitTop.lean`: `whnf_tower4`, the closed recursion with no assumption about literals left; what it still assumes is inference and conversion.

**`lv_zero_where_zero`** (`ZwzModel.lean`, `Zww.lean`): `zww_wp` is `Level.zeroWhereZero`. The two lists of parameters are written to working areas
with different owners (the comparison of levels and the literal store), so the engine step `zww_eng` is made of two.

**Cheap inference.** The program computes types at two grades: the cheap one trusts that the term is well typed, the full one checks it. The word `GCHP`
holds the grade, so the tables of the engine are a family over it, `Tf ch`, with `TyIn C Tf` for the memo tables of types.

* `InferAtom.lean`: types of sorts, constants, variables and literals. `TyIoTab.lean`, `TyIoOps.lean`: the memo tables (closure, projection guard, the
  column of a value). `TelApply.lean`: `tel_apply`, the type of an application by walking the `∀`s of the head's type.
* `GuardLoops.lean`, `ProjGuard.lean`, `InferProj.lean`: `check_proj_guard` and `infer_proj`.
* `InferRuns.lean` (the model, one lemma for each case), `InferNode.lean` (`ensure_sort`, `infer_val`, `infer_val_p`, `infer(n, env, 0)`), `InferVal.lean`
  (`infer_val_io`).
* `InferKnot.lean`: **`infer_tower`**, the induction on the clock for reduction and cheap inference together, at both grades. For this, `whnf_knot` to
  `whnf_tower4` take the contracts of inference and conversion only below a bound `M` and give those of reduction up to `M`. What `infer_tower` still
  assumes is `JAt`: `conv`, `conv_ty`, `is_proof` and the full grade.

Two places where program and model built the same thing in a different order: the model of `infer_proj` now builds the frame of the field's type as the
program does, and `infer_val_io` now reads the head of a spine from its node, as the model does, where it used a loop.

**Substitution.** `Substm*.lean`, `SubstTop.lean`: `substm` and its memo (`SubIn`), with frames interned as it goes.

**The full grade, so far.** A type comes with its origin: the λ-type at a node may be the type of a codomain under a list of pairs, and the program keeps
the pairs so that the next argument can continue from the original instead of evaluating again.

* `LspTab.lean`, `CodPairs.lean`, `CodWalk.lean`: the stack of pairs, the 16 bytes of an origin (`OgAt`), and `pi_cod_walk` at a λ-type (`codLam2`).
* `FyTab.lean`, `FyIn.lean`, `FyOps.lean`, `FySubj.lean`, `FyPut.lean`: the stored types and origins (`FyRep`), `og_store`, `og_of_subject`, and the two ends
  that write a type (`tyf_put_wp`, `vtyf_put_wp`).
* `ChTab.lean`, `ChkLam.lean`: the verdicts of `check_ty` and `check_lam`.
* `AppStep.lean`, `AppBlk.lean`, `AppLoop.lean`, `InferApp.lean`: **`infer_app_wp`**, `infer_app` is the model's `inferApp2`. The loop has three states (a type
  with its origin, a telescope that may have to stop, a telescope that goes on); the model's side is carried as "any run from here is a run from the start".

One change to the program came out of this: the reduction loop raises the scratch stack by 4 bytes, so a block at its top is 4-aligned only, and the
blocks of `infer_app` and `app_rule` now use 32-bit accesses.

* `InferBind.lean`, `InferFull.lean`: the other arms, and **`infer1_wp`**, `infer(n, env, 1)` on all nodes.
* `ValLoop.lean`, `ValOrg.lean`, `InferValF.lean`: **`infer_valX_wp`**, `infer_val_full_x` is the model's `inferP2`. A closure is typed at its node; a spine
  whose origin is recorded is typed at the origin, and shares the origin's record; any other spine is walked argument by argument.
* `InferFKnot.lean`: **`full_tower`**, the induction on the clock for the three functions of the full grade together. It assumes, below the clock, `whnf`, the
  cheap type of a value, and `cv`; and the services of the tables.

The model's invariant gained one field for this, `State.COK.orgE`: a value has at most one origin, and the memo of evaluation has the value at that origin.

**Conversion, so far.** `T_POS` and `T_NEG` hold the types at which a pair was found equal, or different; the program packs them in one word, or in a numbered
cell and `T_PX` from the second type on, and drops a type that adds no answer.

* `PairTab.lean`: what a word answers (`hitW`), and what a list of type words answers (`hitWL`).
* `PairRep.lean`: `PrRep`, the tables in memory; **`pair_hit_wp`**, `pair_hit` is the model's `posHit2` and `negHit2`.
* `PairPut.lean`, `PairStore.lean`, `PairStoreF.lean`: **`pair_store_wp`**, `pair_store` adds a type to the model's list; `pair_skip_wp`, where it writes nothing.
* `PairIn.lean`: the pairs as tables of the engine (`PrIn`), `pr_put_wp`.

`PrRep` speaks of words and not of values: for every key and every type word the tables answer as the stored words do. An invariant over the values in use is not
kept when a value is made, because nothing there says that the new id is in no entry.

**The rules of conversion, so far.** Each is proved against the model's rule, assuming `cv` below the clock (`TriAt`: with or without a type).

* `CvShell.lean`: `cv_main_wp`, `cv_wp`, the order of the tests, the tables and the rules.
* `CvPi.lean`, `ApplyOne.lean`, `CvLam.lean`, `CvU.lean`, `CvUWp.lean`: the rules for `∀`, `λ`, and at a known type (`conv_u_wp`).
* `CvHead.lean`: `head_ok_wp`, `ext_gate_wp`. `CvSeta.lean`: `seta_rule_wp`, structure η.
* `CvApp.lean`: **`app_rule_wp`**, the walk along two spines with the telescope of the head's type (`appRuleP2`). It uses that `cv` on a value with itself answers yes
  (`ApCtx.refl`), which is still to be derived from the model of `cv`.

**No probes.** The program used to try the argument comparison, and a literal step, under a small budget, and caught the exception when the budget ran out. A caught
exception leaves a half-finished state, about which the proof would have to say something. The probes are gone from program and model: arguments are compared before
unfolding only when the head is a regular definition, and the literal step is tried only on closed values. This costs 6 to 13 percent more instructions (Mathlib 482 to
547 G). No exception is now caught inside a judgement.

**The other rules of conversion.**

* `CvUnit.lean`, `CvUnitR.lean`: `unit_like`, `is_prop_type_full`, `unit_rule`. `CvNat.lean`, `CvOne.lean`: the literal shapes and `one_sided`.
* `SameShape.lean`, `SameRead.lean`, `SipTab.lean`, `CvSame.lean`: `same_closure`, with the stack of pairs under comparison (`RestSvc.withSip l`). The pair is pushed, the
  entries of the frames are compared, the pair is taken off; so everything `cv` calls is stated for every stack `l`.
* `LazyRuns.lean`, `CvLazy.lean`, `LazyA.lean`, `LazyB.lean`, `LazyC.lean`: **`cv_lazy_wp`**, from what it calls (`LzCtx`).

**`is_proof`.** `PfTab.lean`: the verdicts in the flag byte of a value (`PfRep`, `PfIn`). `IsPrf.lean`, `IsPrfWp.lean`: **`pf_succ`**, the reader of classes, the stored verdict, the
cheap filter at grade 1, the full rows. One change to the program: a verdict used to be ORed into the flag byte, so a 1 stored meanwhile by a nested call survived a later 0; now the
verdict is replaced, as in the model.

**The knot.** `CvTower.lean` names conversion at a level of the model's tower (`towC`, `towL`, `towU`). `CvTie.lean`: `CvTabs` is what the rules ask of the tables, `CvK` is everything
a level calls; `cv_succ`, `lz_succ`, `cu_succ`, `f_succ` give one more unit of fuel. `Entry.lean`: `conv`, `conv_ty`, `check_ty_o` run at the full grade whatever the caller's; `jAt_of`
turns a level into the oracle of the next one, and **`engine`** is the induction. The model's answer at a level is its answer at the next (`towC_up`, `towPf_up`, `ckInf_up`, `ckChk_up`,
from the monotonicity in `MonoTow.lean`).

`Tabs.lean`: `tb`, all tables of the engine together, and `cvTabs_of`, that they are what the rules ask for. Most of the file says that a write to one table leaves the others alone.
`EngTop.lean`: **`engine_ok`**, on these tables, assuming only the code, the memory `DomAll`, and that the two exceptions of the runtime are allowed.

Not covered: that the tables of `tb` can be met at the start of a declaration; the check of one declaration; `fe_init`, the parser and the checks of inductive types and recursors
(`50_fe_*` to `74_pin*`, about 11,000 lines); the link to the machine code.
