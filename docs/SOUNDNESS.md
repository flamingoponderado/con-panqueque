# Soundness: the statement and everything it assumes

This repository has two checkers with separate proofs. The **con-leche port** (`ConPanqueque/`, `pancake/`)
is the subject of the next sections. The **new core** (`newcore/`, `pancake/nm`)
has its own section at the end: [The new core](#the-new-core). The assumptions A2 to A5 are those of the
con-leche port.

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

## The new core

The theorems about the new core are about the x86-64 machine code that Flapjack's compiler returns for the
program in [`pancake/nm`](../pancake/nm), the `lean4export` reader included. They do not go through
con-leche's pure checker.

Their conclusions are those of con-leche's main theorems about a file, `main_json_model` and `main_no_False`
(`ConLeche/MainTheorem.lean`). [`MachModel.lean`](../newcore/ConPanqueque/Lift/Trial/MachModel.lean) has them
for one process (`mach_json_model`, `mach_no_False`) and for a pool (`mach_pool_json_model`,
`mach_pool_no_False`). If the machine with the file `b` in its memory shows the verdict "accepted", then

```
∃ r, parseChunks [b] = .ok r ∧ ∃ model, IsModel V model (· ∈ constantsOf r.decls.toList)
```

and `jsonWithTheoremFalse [b] → False`. `parseChunks`, `IsModel`, `constantsOf` and `jsonWithTheoremFalse` are
con-leche's definitions; the files that state them are the same in our fork as in the original. A model in the
sense of `IsModel` gives one set per constant and list of universe levels such that every constant is a member
of what its type denotes, every definition is what its value denotes, and every recursor computes by its rules.

They ask for `b.size < USize.size`, because con-leche's reader counts in `USize`. On a 64-bit platform every
file that the program can take satisfies it (`fits64`).

They follow from [`mach_main` and `mach_pool`](../newcore/ConPanqueque/Lift/Trial/MachThm.lean). An input `l`
is **sound** (`Sound V l`, [`PoolRun.lean`](../newcore/ConPanqueque/Lift/Trial/PoolRun.lean)) if con-leche's
parser reads it and there is a list of declarations `Ds`, containing all of the file's, with

```
(∃ model, IsModel V model (· ∈ constantsOf Ds)) ∧ Nonempty (EnvModel V (streamEnv Ds)) ∧
  ∀ c ∈ (streamEnv Ds).consts, c.toConstantVal.type = .const falseName [] → False
```

`Ds` may contain more than the file, because the built-in declarations are added. `V` is any universe with
con-leche's `SetTheory V` interface; if there is none, the statement is empty.

- `mach_main`, one process: no behaviour of the loaded machine is a failure, and an event "accepted" occurs
  in one only if the input is sound.
- `mach_pool`, several processes: if some process that read the whole input shows "accepted", and for every
  position of the records some process that shows "accepted" was told that the position is its own, the input
  is sound.

The proofs use the axioms `propext`, `Classical.choice` and `Quot.sound`, without `sorry`, `native_decide` or
`bv_decide`. Nobody has reviewed them. The theorems have no hypotheses like A2 and A3. These are the
assumptions:

### N1. The text and the compiler's output

The theorem's hypotheses are that the compiler returned this output for a source text (`compile col lay
source = .ok out`), that the compiler's parser reads the text as some declarations, and that these are the
declarations the proof is about, for some choice of the functions marked `inline`. The register colourings
`col` and the layout hints `lay` are arbitrary. That the hypotheses hold for the text in this repository is
checked by running programs (the compiler itself, and
[`ImportCheck.lean`](../newcore/ConPanqueque/Lift/ImportCheck.lean) for the text), not by a proof. So Lean's
compiler and runtime are trusted at this point, besides Lean's kernel for the proofs.

### N2. Loading (`Loaded`)

When `main` starts, the code, the memory and the registers are as the compiler's theorem asks. The program's
memory holds the input, the file of number certificates (`pins`; its content is checked, not trusted) and
otherwise zeros. This is the work of the C runtime ([`pancake/nm/rt`](../pancake/nm/rt)), of the assembler
and of the linker. The input is mapped or copied before the program starts and must not change afterwards.

### N3. The calls to the runtime (`FfiOk`, `AnsOk`, `TwoOk`)

A call changes nothing but the array it is given, and that only as stated: releasing pages leaves each page
as it was or zero, and a hint about large pages changes nothing. With one process every position is answered
as its own. The timer that the runtime uses for large
inputs in one process is part of this assumption.

### N4. The pool (`PoolOk`, `PoolAcc`)

The runtime prints "accepted" only if every process whose work counts accepted, one of them had read the
whole input, and every position was given to one of them. The processes that read the whole input differ only
in the answers to `claim`. A process that stopped reading early counts only if it reports the same built-in
records as the others and both report that their order is the input's; the runtime ends it otherwise.

### N5. The machine

Flapjack's model of x86-64, the operating system and the hardware.

### The reference

The new core's proofs use con-leche's parser and model with changes to its checking rules, in the branch
[`con-panqueque`](https://github.com/flamingoponderado/con-leche/tree/con-panqueque) of a fork. The model
theorem is proved for the changed rules, so this is not a further assumption about soundness. It does mean
that an accepted input need not be accepted by con-leche itself.

## What the theorems do not say

- It is not about con-leche's executable. That binary's exit 0 comes from
  `Cached.checkDecls`. con-leche proves cached ⇒ pure; pure ⇒ cached is unproved
  and may be false.
- It is not completeness: con-leche accepting an input does not imply that the port or the
  new core accepts it.
- It says nothing about rejections: a reject may come from an unsupported feature or an
  exhausted resource.

See [../STATUS.md](../STATUS.md) for the overall status.
