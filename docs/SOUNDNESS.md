# Soundness: the statement and everything it assumes

## The statement

[`ConPanqueque.Start.main_pipeline_prelude`](../ConPanqueque/Start/Main4.lean):
take the Pancake program `mainBody3` and start it from the initial state
(`InitMem`, `InitGlobals`, little-endian). If it returns, then it read input `b`,
`ConLeche.Frontend.parseChunks [b] = .ok r`, `ConLeche.Frontend.builtinPreludeE = .ok pre`, and

```
∃ E, ConLeche.PureRun pins (preparePrelude pre r.decls).toList Env.empty E
```

for a list `pins` of con-leche's certificates for `Nat` operations: either `[]`, or what the pin file that
the program read (FFI `readpins`) decodes to. The pin file need not be trusted: con-leche's model theorem
below holds for every `pins`.

This is a statement about the Pancake program in Flapjack's semantics of Pancake, not about the compiled
binary: see A4.

The C harness exits 0 (`accept`) only when the program returns (with several processes: when every one
does). The program's rejecting exit prints `reject` and exits 1; its declining exit (an axiom con-leche
declines) prints `declined` and exits 2. The harness itself stops with 3 or 4 when a system call fails or
a buffer has the wrong size. So an `accept` from the port means con-leche's **pure**
checker accepts the input prepared with con-leche's own built-in prelude.

### What follows about `False`

con-leche proves that whatever its pure checker accepts has a model in set theory in which no stored
constant has type `False` (`ConLeche.Model.checkDeclsPure_inv`, `no_proof_of_False_pure`), for every
universe `V` with its `SetTheory V` interface (ZFC and a strictly increasing ω-sequence of inaccessible
cardinals). This repository states that consequence as one theorem only for an earlier version of the
program: [`main_model`](../ConPanqueque/Start/Model.lean) is about `mainBody2`, which does not have the
built-in prelude and is no longer the program that is compiled. For `mainBody3` the step from the theorem
above to con-leche's is not stated as a theorem here.

## Assumptions

Anyone relying on the theorem must trust each of these. A2 and A3 are hypotheses of the theorem; A4 is
what lies between the theorem and the binary; A5 is a hypothesis of the parallel program's theorem.

### A1. (removed) The prelude

The program parses con-leche's built-in prelude itself: its bytes are con-leche's
`builtinPreludeText` (proved: `Prelude/Text.lean`'s `preludeText_eq`, a kernel-only
definitional check of the `include_str` literal against generated character chunks), and
the fold checks the prelude's records like the input's. No hypothesis about the prelude
remains.

### A2. Runtime hashes match their definitions (`RuntimeAssumptions`)

`ConPanqueque/Hash.lean`: five of the Lean runtime's opaque hash functions equal the
written-out functions the Pancake code implements: `mixHash`, `mixHash32`, `String.hash`,
`ByteArray.hash` (the string hash of the bytes) and con-leche's `natHash` (Lean's runtime
hash of a `Nat`). `mixHash32` and `ByteArray.hash` are new with export format 3.2.0
(con-leche hashes byte array literals); each equation was compared with the running
Lean 4.37 runtime on sample values, which is a test, not a proof.

### A3. 64-bit platform

`System.Platform.numBits = 64`.

### A4. The tool chain

- Lean's kernel, with the axioms `propext`, `Classical.choice` and `Quot.sound`.
  No `sorry`, `native_decide` or `bv_decide`.
- The compiler. By default the binary is built with `x64main`, the Pancake compiler
  written in Lean in Flapjack. Flapjack proves it correct end to end
  (`x64CLIOutput_correct`, `panToTargetCompileSemanticsX64Executable`) at the revision
  pinned in `pancake/Makefile`; the program theorems here use the Pancake semantics of
  the revision in `deps/flapjack`. No theorem in this repository composes the two, so
  that they fit together is an assumption. With `make COMPILER=cake` (the CakeML
  release's `cake --pancake`) CakeML's correctness theorem is about its own HOL
  semantics, and Flapjack's Lean port of them must be faithful.
- The assembler and linker (`cc`), which turn the generated assembly into the binary.
- The C harness `pancake/ffi_checker.c`, read by hand: it exits 0 only on
  `cml_exit(0)`.
- The input file does not change while the checker runs. When the input is a regular file the harness
  maps it into the read buffer instead of copying it (`map_input`), so the buffer reads as the file reads at
  that moment; the proofs take the buffer's content to be the bytes the one `read` returned. `PNK_NOMAP=1`
  copies the input as earlier versions did.

## The parallel program (`checker_pool`)

[`ConPanqueque.Start.main_pipeline_pool`](../ConPanqueque/Start/PoolTop.lean) is the same conclusion for the
pool program `mainBodyPool` (`scripts/EmitPool.lean` → `pancake/checker_pool.pnk`): the sequential program
with the fold's call replaced by the pool's (`ConPanqueque/Front/PoolCall.lean`). After the front end it
announces the record count to the C side (FFI `spawn`; the harness forks `PNK_JOBS - 1` children there, every
process returns from the call), and each process walks the records in stream order (`checkJobsGo`,
`ConPanqueque/T/Decl/Jobs.lean`), asking at each position (FFI `claim`) whether it is its own: its own
positions get the sequential fold's bracketed step; at another process's position a definition, theorem or
opaque is only *installed* (con-ron's front door `checkConstantVal` and the value's syntactic guards, then the
constant pushed — the value is not type-checked), and every other record is checked. The theorem: take a list
`procs` of start states (one per process), each `InitMem`/`InitGlobals codeT`/little-endian, each run
returning, and assume

### A5. The pool (`ParallelAll`, `ConPanqueque/Start/PoolTop.lean`)

The processes' traces satisfy:

1. every `read` event of every process returned the same bytes, and likewise every `readpins` event (one
   input, one pin file: the reads happen before the fork, so the children inherit them);
2. for every `spawn` event announcing `n` records (the word the C side wrote back; the program checks it is
   its record count), every position `k < n` is *claimed* by some process: every `claim` event of that
   process for position `k` answered `1`, and every one for a position `j < k` answered `0` or `1`.

Each child is modeled as a run of the program from the start state whose FFI answers up to the `spawn` call
are the parent's (the child is a copy of the parent's memory at that call, and the program's behaviour up to
it depends only on those answers), so `procs` holds one start state per process.

A process's claimed positions are increasing by construction (it asks for them in stream order); nothing is
assumed about a position being claimed only once. This is the shape of con-ron's `ParallelAll`
(`proof/ConRon/Capstone.lean`, `Arena/Pooled.lean`'s `PooledAccepts`): position lists, one per worker,
covering every record, each increasing, each accepting. The C side (`pancake/ffi_checker.c`, `ffispawn`,
`fficlaim`, `cml_exit`) meets it by handing out positions from one atomic counter in a `MAP_SHARED` page and by
the parent printing `accept` only when its own run returned and every child exited with status 0 (a child
that rejects, crashes or is killed makes the parent reject; a child's failure also makes the other processes'
next claim answer stop).

Under A1–A5: con-leche's frontend parses the input, its built-in prelude parses, the pin file parses and
decodes to `pins`, and `∃ E, PureRun pins (preparePrelude pre r.decls).toList Env.empty E`. The proof
(`ConPanqueque/Bridge/PoolFold.lean`) inducts in fold order with con-ron's `pooled_foldP`: at a position
whose prefix con-leche accepts, the claimer's index is that prefix's environment (an install pushes exactly
what con-leche's step pushes, and the front door makes it well formed), so its check is con-leche's step
there. The sequential theorem `main_pipeline_prelude` is unchanged and still about `mainBody3`.

## What the theorem does not say

- It is not about con-leche's executable. That binary's exit 0 comes from
  `Cached.checkDecls`. con-leche proves cached ⇒ pure; pure ⇒ cached is unproved
  and may be false.
- It is not completeness: con-leche accepting an input does not imply the port
  accepts it.
- It says nothing about rejections: a reject may come from an unsupported feature or an
  exhausted resource.

See [../STATUS.md](../STATUS.md) for the overall status.
