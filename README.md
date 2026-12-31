# con-panqueque

Verified checkers for Lean 4 proofs, written in [Pancake](https://cakeml.org/pancake) and verified in
Lean with [Flapjack](https://github.com/flamingoponderado/flapjack)'s Lean port of the
Pancake language and compiler. There are two:

- **the new core** ([pancake/nm](pancake/nm), proofs in [newcore](newcore)): an environment machine over
  hash-consed terms. It is much the faster one, its soundness theorem reaches the compiled x86-64 machine
  code, and it is the one to use;
- **the con-leche port** ([pancake](pancake), proofs in [ConPanqueque](ConPanqueque)): the older checker, a
  port of [con-leche](https://github.com/leanprover/con-leche), a verified Lean 4 kernel checker. Its theorem
  is about the Pancake program and refers to con-leche's pure checker.

A sibling of
[con-pastel](https://github.com/flamingoponderado/con-pastel), which
translates con-leche to CakeML.

> **Warning: experimental.** This is research code. Nobody has reviewed it carefully,
> neither the proofs' statements and assumptions nor the trusted C harness and toolchain. It is
> distributed as is, without warranty of any kind (see [LICENSE](LICENSE)). Do not rely on it
> as your only check.

**Status of the new core: soundness of the machine code, under stated assumptions.** If it accepts an input,
the input's declarations have a model in set theory in which no constant has type `False`. The
[next section](#what-acceptance-means-consistency) gives the statement and the assumptions.

**Status of the con-leche port: soundness relative to con-leche's pure checker, under stated hypotheses.**
The theorem [`main_pipeline_prelude`](ConPanqueque/Start/Main4.lean) proves that if the
checker's Pancake program accepts an input, con-leche's frontend parses it, con-leche's own
built-in prelude parses (`builtinPreludeE = .ok pre`), and con-leche's pure checker accepts
the input prepared with that prelude (`preparePrelude pre r.decls`). The program parses the
prelude's bytes itself (`ConPanqueque/Prelude/`), moves the input's own copy of each
prelude declaration into that declaration's slot (con-ron's `frontOf`), and checks that the
`Nat`-operation hoist is the identity. The proof assumes that Lean's runtime hashes match their
definitions. The port does not prove that it gives the same verdict as con-leche: it does
not reach con-leche's cached checker and it does not prove completeness. See
[docs/SOUNDNESS.md](docs/SOUNDNESS.md) for every assumption, [STATUS.md](STATUS.md)
for the exact statement and gaps, and [PLAN.md](PLAN.md) for the design.

## What acceptance means: consistency

An accepted input cannot contain a proof of `False`, assuming a set theory of the strength
Lean is known to need. This section states that claim and how far down it currently reaches.
It is kept current with the proofs.

**The statement.** For the new core it has the form of con-leche's main theorems (`main_json_model` and
`main_no_False`). If the checker accepts the file `b`, then

- con-leche's reader reads it, and its records have a model in every set theory `V`:

  ```
  ∃ r, parseChunks [b] = .ok r ∧ ∃ model, IsModel V model (· ∈ constantsOf r.decls.toList)
  ```

  `IsModel` is con-leche's definition: one set per constant and list of universe levels, under which every
  constant is a member of what its type denotes, every definition is what its value denotes, and every
  recursor computes by its rules;
- it is not a file that declares a theorem of type `False` (`jsonWithTheoremFalse [b] → False`).

These conclusions are con-leche's, word for word. The hypothesis is not: con-leche's theorems speak of its
own program giving exit code 0, and these speak of the compiled machine code showing the verdict "accepted".

**Which axioms.** The input does not choose its axioms. An axiom record is installed only if
it is one of:

- `propext`, `Classical.choice`, `Quot.sound`, with exactly the pinned statements; the model
  interprets them;
- the compiler-trust family `Lean.trustCompiler`, `Lean.ofReduceBool`, `Lean.ofReduceNat`,
  over pinned identity functions.

`sorryAx` may be declared but installs nothing, so any use of it is declined. Any other axiom
is declined at its own record. A file declaring `axiom bad : False` is therefore not accepted.

**The set-theoretic hypothesis.** The theorems hold for every `V` with con-leche's
`SetTheory V` interface, which is calibrated to ZFC plus a strictly increasing ω-sequence of
inaccessible cardinals (Carneiro, *The Type Theory of Lean*, 2019). If no such `V` exists the
statement is vacuous; consistency of that theory is the assumption. The Lean proofs themselves
use only `propext`, `Classical.choice` and `Quot.sound`.

**How far down it reaches.**

| checker | theorem | level |
|---|---|---|
| con-leche port | [`main_pipeline_prelude`, `main_pipeline_pool`](docs/SOUNDNESS.md) | the Pancake program, in Flapjack's semantics of Pancake: con-leche's pure checker accepts what it accepts. con-leche's own theorem then gives the model. That the compiled binary behaves like the program is an assumption here ([docs/SOUNDNESS.md](docs/SOUNDNESS.md), A4). The model is stated as a theorem in this repository only for an earlier version of the program ([`main_model`](ConPanqueque/Start/Model.lean)) |
| new core, the program ([pancake/nm](pancake/nm)) | [`mach_json_model`, `mach_no_False`, `mach_pool_json_model`, `mach_pool_no_False`](newcore/ConPanqueque/Lift/Trial/MachModel.lean) | the compiled machine code, for one process and for a pool, through Flapjack's compiler theorem, under the assumptions listed below |
| new core, the model | `NM.nm_model`, `NM.nm_modelS` ([newcore/ConPanqueque/NM](newcore/ConPanqueque/NM)) | the Lean model of the machine only |
| new core, flat-memory layer | `NM.L2.nm_modelL2` ([newcore/ConPanqueque/NM/L2](newcore/ConPanqueque/NM/L2)) | a machine over hash-consed flat stores and tables that simulates the Lean model rule for rule. No part of that machine is a hypothesis any more; the theorem still assumes contracts for six services (levels, instantiation, literals) and facts the input reader must establish, listed in [docs/new-machine/L2-ARCH.md](docs/new-machine/L2-ARCH.md) §11. It is a statement about a Lean definition. The proofs in [newcore/ConPanqueque/Lift](newcore/ConPanqueque/Lift) close these assumptions |

**The new core's program** is in [pancake/nm](pancake/nm). Its proofs are in
[newcore/ConPanqueque/Lift](newcore/ConPanqueque/Lift) and [newcore/ConPanqueque/NM](newcore/ConPanqueque/NM). They are complete, but
nobody has reviewed them. They build under Lean v4.37.0 without `sorry` and use only `propext`,
`Classical.choice` and `Quot.sound`. The
theorems speak about the behaviours of Flapjack's x86-64 model running the compiled program. `mach_json_model`
and `mach_no_False` are the statement above for one process, `mach_pool_json_model` and `mach_pool_no_False`
for a pool of processes. They follow from two theorems that say a little more
([`MachThm.lean`](newcore/ConPanqueque/Lift/Trial/MachThm.lean)):

- `mach_main`, for one process: no behaviour is a failure, and if a verdict "accepted" is among its
  events, the input is sound;
- `mach_pool`, for a pool of processes that share the records: if for every position of the records
  some process that shows "accepted" was told that the position is its own, the input is sound.

"The input is sound" means: con-leche's parser reads the file, and there is a stream of declarations
that contains all of the file's (the built-in ones are added), whose records have a model in the sense of
`IsModel`, and whose environment has a model (`EnvModel`) and no constant of type `False`.

What these theorems assume, beyond the set theory:

- **The size of the file.** It is smaller than the address space of the platform on which con-leche's reader
  is meant (`b.size < USize.size`). On a 64-bit platform every file that fits the program's input buffer
  (about 17 GB) is; this is proved (`fits64`).
- **The text is the one that was proved.** The theorem takes as hypotheses that the compiler's
  parser reads the program text as the declarations the proof is about, and that the compiler
  returned the code (for some table of register colourings and some table of layout hints: the theorem
  holds for all of them). Both are checked by running Lean code, not by a proof.
- **Loading.** The code, the memory and the registers are as the compiler's theorem asks when `main`
  starts; the program's memory holds the input, the certificates for operations on numbers (which are
  checked, not trusted; for many inputs the runtime loads only a part of them) and otherwise zeros. This is the
  work of the C runtime in [pancake/nm/rt](pancake/nm/rt), of the assembler and of the linker.
- **The calls to the runtime.** They change nothing but the array they are given, and do with it what
  the theorem says: a release of pages leaves each page as it was or zero, for example.
  With one process and a large input the runtime also has a timer, whose handler decides whether the memory
  is backed by large pages; that it leaves the program's memory and registers alone is part of this assumption.
- **The pool.** The runtime reports "accepted" only if every process whose work counts accepted, at least
  one of them read the whole input, and every position was given to one of them. The processes that read
  the whole input are runs from the same start that differ only in the answers to `claim`. A process
  that was told to stop reading early counts only if it reports the same built-in records as the others
  (`agree`) and that its order is the input's (`spawn`), and the others report the same about theirs;
  the runtime ends it otherwise. That each process reports its order truthfully is proved, not assumed.
- **The verdict.** The runtime prints "accepted" and exits with 0 only after the program's call that reports
  it (and, with a pool, under the conditions above).
- **The machine.** The model of x86-64 in Flapjack, the operating system and the hardware.
- **The reference.** The theorems use con-leche's parser and model with some changes of ours to its
  checking rules (for example, class parameters of nested inductive types are compared as terms, and
  the generated recursor rules are not inferred again). These changes are part of the proof: the model
  theorem is proved for the changed rules. The modified version is the branch
  [`con-panqueque`](https://github.com/flamingoponderado/con-leche/tree/con-panqueque) of our fork of
  con-leche, which the new core's proofs use (`newcore/deps/con-leche`). The proofs of the con-leche port
  are about the original.

[docs/SOUNDNESS.md](docs/SOUNDNESS.md#the-new-core) lists the same assumptions hypothesis by hypothesis.

A file that is not spelled as `lean4export` spells it (white space, another order of the members) is rewritten by
the program before it is read. The theorems cover this too, and speak of the original file.

**What it is not.** It is soundness, not completeness: acceptance implies a model, and a valid
file may still be declined or rejected. It is not a proof that the verdict equals con-leche's
or Lean's.

## Where the ideas come from

The new core is not an original design. Its proofs are our own, but most of what
makes it fast was learned from other checkers and from the literature. No code was copied.

- **[leap](https://github.com/zksecurity/leap)** (zksecurity; Apache-2.0) is the main source,
  and the checker this work measures itself against. Taken from its design: checking by an
  environment machine instead of substitution, with a closure as (term, environment, universe
  instance); variables that carry their type and are independent of the context, so that
  results can be kept across declarations; memo tables retained from one declaration to the
  next and bounded by a flush; neutral applications kept folded and unfolded lazily; a bounded
  "compare arguments first, then unfold" strategy in conversion; checking a lambda against a
  known function type in lockstep; and removing checks that the soundness argument shows to be
  redundant. leap is also formally verified, against a typing judgment; its practice of
  proving by induction on finite successful runs, with one contract per cache, shaped how our
  cache invariants are stated.
- **[doppio](https://github.com/leanprover/doppio)** (Apache-2.0), a checker in verified x86-64 assembly, is the one
  that versions from 0.2.3 on measure themselves against. Taken from its design: a machine for weak head normal
  forms whose states are a head and a stack of arguments that are not evaluated; keeping the values of recursors;
  a memo table over the machine's states; leaving out the zero digits in products of large numbers; and asking
  the system for large pages.
- **[con-leche](https://github.com/leanprover/con-leche)** supplies the set-theoretic model,
  the per-rule model lemmas, the pure checker that the record kinds follow, and the idea of
  proving acceptance sound directly against a model. The older checker here is a port
  of it.
- **hyperlean** and **AITP** (other entries on the Lean Kernel Arena), from their documentation:
  exact free-variable masks per node with environment trimming and memo keys on the trimmed
  environment; sizing of retained tables; cheap rejection of distinct constructors.
- **Lean's own kernel, nanoda and lean4lean** (Carneiro): lazy unfolding ordered by definition
  height, the inference and reduction caches, the treatment of literals, eta and proof
  irrelevance that every Lean checker has to reproduce.
- **Rocq's `cClosure`** and **smalltt** (Kovács): delayed substitution of terms and universe
  instances together; glued evaluation; levels for values and indices for terms.
- **Courant and Leroy, "A Lazy, Concurrent Convertibility Checker"** (POPL 2026): the analysis
  of why conversion heuristics blow up, and evidence for what a soundness-only proof of a lazy
  conversion machine costs.
- **[CakeML](https://cakeml.org) and Pancake**, through
  [Flapjack](https://github.com/flamingoponderado/flapjack): the language, the verified
  compiler and its correctness theorem.

The fuller survey, with what was measured and what was not adopted, is in
[docs/new-machine/LITERATURE.md](docs/new-machine/LITERATURE.md). Two faster checkers on the
arena, bee-lean and lean-meat, are published under a licence that reserves rights against
automated systems such as the one that wrote most of this code; their source was not read and
nothing here derives from it.

## Layout

`lake build` in the root builds every Lean file, of both checkers; see [Building the proofs](#building-the-proofs).

The new core:

- `pancake/nm/`: the checker's program, its C runtime and its Makefile.
- `newcore/`: the proofs, a Lake package of its own, with our modified
  con-leche and Flapjack's branch `codegen-437` as its submodules.
- `docs/new-machine/`: design documents from its development.

The con-leche port:

- `deps/con-leche`, `deps/con-ron`, `deps/flapjack`: submodules (Lean v4.37.0).
- `ConPanqueque/`: the Lean side (specifications, translator, proofs).
- `pancake/`: Pancake programs and the C FFI harness; `make -C pancake test`
  builds the compiler, compiles `count.pnk` and runs it.

## Platform

Linux x86-64 only; tested on Ubuntu (26.04). Each checker's Makefile clones a pinned revision of Flapjack, builds
its x86-64 Pancake compiler `x64main` (this needs `elan`), and links an x86-64 binary. For the con-leche port
that revision uses its own Lean version, v4.36.0, separate from the proofs', and `make COMPILER=cake` uses CakeML's own compiler
release instead (checked against its SHA-256). Other targets are not set up.

## Building the proofs

```sh
git submodule update --init
lake exe cache get     # Mathlib, compiled
lake build             # every Lean file: the port, then the new core
```

This takes long (the new core alone about 50 minutes on 16 cores). The parts can be built alone:

| target | what |
|---|---|
| `lake build ConPanqueque` | the con-leche port without its code table |
| `lake build ConPanquequeCode` | the port's code table and end theorems |
| `lake build ConPanquequeAll` | every module of the port |
| `lake build newcore` | everything of the new core |
| `lake build Scripts` | `scripts/*.lean`; this also writes the port's program text |

`scripts/check_lean_files.py` checks that no Lean file is left out of `lake build`.

## The new core: building and running

```sh
make -C pancake checker_pool         # builds the compiler (about 9 GB) and the checker, pancake/build/nm
scripts/arena-run.sh FILE.ndjson     # checks a file with eight processes (PNK_JOBS=N for another number)
```

This does not need the proofs or the submodules. It exits with 0 (accepted), 1 (rejected), 2 (declined) or 3 (abnormal stop,
no verdict). [pancake/nm/README.md](pancake/nm/README.md) has the details and the timings.

The proofs are a package of their own, `newcore/`, because they need other versions of con-leche and Flapjack than the
port's. Two of its files are generated from the program text, and a check compares them with it
([`ImportCheck.lean`](newcore/ConPanqueque/Lift/ImportCheck.lean)). `lake build newcore` in the root, or
`newcore/scripts/build.sh`, does all of this.

## The con-leche port: building and running

```sh
git submodule update --init
lake build ConPanqueque ConPanquequeCode   # the Lean side
make -C pancake test                       # the Pancake toolchain check
```

The checker is the Pancake program `mainBody3` (`ConPanqueque/Start/Main4.lean`), the program the theorem
is about. `scripts/Emit.lean` prints it as Pancake source and checks that the printed text parses back to
the same program; Flapjack's `x64main` compiles it; `pancake/ffi_checker.c` is the C harness (input on stdin,
memory mapped at a fixed address).

```sh
lake build ConPanquequeAll          # the proofs must build first
lake env lean scripts/Emit.lean     # writes pancake/checker.pnk
make -C pancake checker             # x64main + cc -> pancake/build/checker
pancake/build/checker < deps/con-leche/tests/e2e/wide_ok.ndjson
```

Run it from the repository root: it reads con-leche's `Nat`-operation pins from `pins/pins.ndjson`
(or the file named by `$CONPANQUEQUE_PINS`).

It reads a lean4export NDJSON file on stdin and prints `accept` (exit 0), `reject` (exit 1) or `declined`
(exit 2: an axiom con-leche declines, anything but the standard axioms, the compiler-trust family and
`sorryAx`; like con-leche and con-ron, it declines at the axiom's record). Only `accept`
carries the theorem's guarantee. A rejection may also mean an unsupported feature or an exhausted resource. The harness maps the layout's whole extent (2.66 TiB of address
space, `MAP_NORESERVE`: only touched pages use memory); `PNK_MEM_SIZE` / `PNK_STACK_SIZE` (MiB) change the
mapping (a smaller one turns an access past it into a crash, never an acceptance).

### Parallel checking

`pancake/build/port_pool` (`make -C pancake port_pool`, from `scripts/EmitPool.lean`'s
`checker_pool.pnk`) is the pool program: the same front end, then `PNK_JOBS` processes (default 1; the
harness forks after the input and the pin file are read) that walk the records in stream order, each
checking the positions it claims from one shared counter and installing the others' definitions, theorems
and opaques after con-ron's front door (the value is checked by its claimer only). It prints `accept` only if
every process returned. The theorem
[`main_pipeline_pool`](ConPanqueque/Start/PoolTop.lean) gives `main_pipeline_prelude`'s conclusion for it
under one more assumption about the C harness, `ParallelAll` (one input, every record claimed by some
process; see [docs/SOUNDNESS.md](docs/SOUNDNESS.md), A5).

```sh
PNK_JOBS=8 pancake/build/port_pool < deps/con-leche/tests/e2e/wide_ok.ndjson
```

## Lean Kernel Arena

The entry for the [Lean Kernel Arena](https://arena.lean-lang.org) builds with `make -C pancake checker_pool` and runs
`PNK_JOBS=8 scripts/arena-run.sh FILE.ndjson`. These names stay the same from version to version. Up to 0.1.2 they
stood for the con-leche port, and since 0.2.2 for the new core. The port's are now `make -C pancake port_pool` and
`scripts/arena-run-port.sh FILE.ndjson` (`PNK_JOBS` processes, default 4). Exit codes are the arena's: 0 accept,
1 reject, 2 declined.

## Benchmarks of the con-leche port

The new core's timings are in [pancake/nm/README.md](pancake/nm/README.md). These numbers are from before the move to Lean v4.37.0 and lean4export format 3.2.0.

Wall time and peak resident memory, one run each, on one machine (32 hardware threads, 125 GiB,
Ubuntu 26.04; load about 4). These runs are sequential: con-ron and con-leche (the
binaries shipped with the Lean v4.36.0 toolchain) ran with `--verified --jobs=1`. Commit `7b916ac`.

| input | con-panqueque | con-ron | con-leche |
|---|---|---|---|
| Lean's `Init` library (lean4export, 348 MB, 57 972 declarations) | 104 s / 0.99 GB | 61 s / 0.88 GB | 101 s / 0.48 GB |
| many: 10^6 small independent definitions (160 MB) | 19.7 s / 0.55 GB | 10.6 s / 1.27 GB | 8.5 s / 0.68 GB |
| chain: 10^6 definitions, each unfolding to the previous (215 MB) | 21.6 s / 0.77 GB, accept | 10.3 s / 1.07 GB, no verdict (fuel exhausted) | 6.7 s / 0.64 GB, no verdict (fuel exhausted) |
| ctors: one inductive with 2 000 constructors (336 MB) | 37.6 s / 1.14 GB | 7.6 s / 1.87 GB | 12.3 s / 0.77 GB |
| spine: one definition applying a term to 10^6 arguments (210 MB) | 10.2 s / 0.98 GB | no verdict after 4.5 h (stopped) | not run |

All three accept `Init`, many and ctors. These
are single runs on a shared machine, so times vary by about ±20 %. The synthetic inputs are
generated test shapes, not real libraries.

### Parallel

Wall time by number of workers: `PNK_JOBS` for the port's pool program, `--verified --jobs=N` for con-ron and
con-leche. Speedups are over the same checker at one worker. One run each on the same machine, at load 7–17
from other users, so these are rough. The Std and Mathlib inputs were exported with the toolchain's
`leanexport`.

| input | workers | con-panqueque | con-ron | con-leche |
|---|---|---|---|---|
| `Init` (57 972 decls) | 1 | 124 s | 84 s | 165 s |
| | 4 | 49 s (2.5×) | 31 s (2.7×) | 31 s (5.3×) |
| | 8 | 34 s (3.7×) | 29 s (2.9×) | 18 s (9.2×) |
| | 16 | 30 s (4.1×) | 21 s (4.0×) | 18 s (9.2×) |
| `Std` (558 MB, 96 622 decls) | 1 | 184 s | 168 s | 213 s |
| | 4 | 77 s (2.4×) | 68 s (2.5×) | 47 s (4.6×) |
| | 8 | 68 s (2.7×) | 43 s (4.0×) | 34 s (6.2×) |
| | 16 | 63 s (2.9×) | 36 s (4.7×) | 31 s (7.0×) |
| `Mathlib.Order.Basic` and its imports (526 MB, 117 915 decls) | 1 | 165 s | 254 s | 157 s |
| | 4 | 70 s (2.4×) | 67 s (3.8×) | 37 s (4.2×) |
| | 8 | 54 s (3.1×) | 65 s (3.9×) | 29 s (5.4×) |
| | 16 | 56 s (3.0×) | 58 s (4.4×) | 25 s (6.4×) |

Every checker accepts every input at every worker count. Our speedup is limited by the single-threaded
front end that runs before the fork, and by the work every process repeats: checking inductives, and running
the front door on every definition it installs. Each worker shares the parent's pages copy-on-write. On Init
at 16 workers the processes' total proportional memory (PSS) is 4.4 GB; on Std it is 7.9 GB.

## Licence

con-panqueque is derived from con-leche and from
[con-ron](https://github.com/leanprover/con-ron) (whose Lean "twin" of the
checker and its refinement proof the Pancake port follows), and is distributed
under the same licence as both, the Apache License 2.0:

- [LICENSE](LICENSE): con-leche's licence, copied from con-leche;
- [LICENSE-con-ron](LICENSE-con-ron): con-ron's licence, copied from con-ron.

Changes from con-leche and con-ron: the checker is being rewritten in Pancake;
see the commit history.
