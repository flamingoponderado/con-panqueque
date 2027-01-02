# con-panqueque

A verified checker for Lean 4 proofs, written in [Pancake](https://cakeml.org/pancake) and verified in
Lean with [Flapjack](https://github.com/flamingoponderado/flapjack)'s Lean port of the
Pancake language and compiler. The program ([pancake/nm](pancake/nm)) checks on shared (hash-consed) terms, with an
environment machine for what that does not settle, and its soundness theorem ([ConPanqueque](ConPanqueque)) reaches the compiled x86-64 machine code.

A sibling of
[con-pastel](https://github.com/flamingoponderado/con-pastel), which
translates con-leche to CakeML.

> **Warning: experimental.** This is research code. Nobody has reviewed it carefully,
> neither the proofs' statements and assumptions nor the trusted C harness and toolchain. It is
> distributed as is, without warranty of any kind (see [LICENSE](LICENSE)). Do not rely on it
> as your only check.

**Status: soundness of the machine code, under stated assumptions.** If it accepts an input,
the input's declarations have a model in set theory in which no constant has type `False`. The
[next section](#what-acceptance-means-consistency) gives the statement and the assumptions.

Up to version 0.2.3 this repository also had an older checker, a port of
[con-leche](https://github.com/leanprover/con-leche); it is in the git history (tag `v0.2.3`).

## What acceptance means: consistency

An accepted input cannot contain a proof of `False`, assuming a set theory of the strength
Lean is known to need. This section states that claim and how far down it currently reaches.
It is kept current with the proofs.

**The statement.** It has the form of con-leche's main theorems (`main_json_model` and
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

| what | theorem | level |
|---|---|---|
| the program ([pancake/nm](pancake/nm)) | [`mach_json_model`, `mach_no_False`, `mach_pool_json_model`, `mach_pool_no_False`](ConPanqueque/Lift/Checker/MachModel.lean) | the compiled machine code, for one process and for a pool, through Flapjack's compiler theorem, under the assumptions listed below |
| the model | `NM.nm_model`, `NM.nm_modelS` ([ConPanqueque/NM](ConPanqueque/NM)) | the Lean model of the machine only |
| the flat-memory layer | `NM.L2.nm_modelL2` ([ConPanqueque/NM/L2](ConPanqueque/NM/L2)) | a machine over hash-consed flat stores and tables that simulates the Lean model rule for rule. No part of that machine is a hypothesis any more; the theorem still assumes contracts for six services (levels, instantiation, literals) and facts the input reader must establish, listed in [docs/new-machine/L2-ARCH.md](docs/new-machine/L2-ARCH.md) §11. It is a statement about a Lean definition. The proofs in [ConPanqueque/Lift](ConPanqueque/Lift) close these assumptions |

**The program** is in [pancake/nm](pancake/nm). Its proofs are in
[ConPanqueque/Lift](ConPanqueque/Lift) and [ConPanqueque/NM](ConPanqueque/NM). They are complete, but
nobody has reviewed them. They build under Lean v4.37.0 without `sorry` and use only `propext`,
`Classical.choice` and `Quot.sound`. The
theorems speak about the behaviours of Flapjack's x86-64 model running the compiled program. `mach_json_model`
and `mach_no_False` are the statement above for one process, `mach_pool_json_model` and `mach_pool_no_False`
for a pool of processes. They follow from two theorems that say a little more
([`MachThm.lean`](ConPanqueque/Lift/Checker/MachThm.lean)):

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
  con-leche, which the proofs use (`deps/con-leche`).

[docs/SOUNDNESS.md](docs/SOUNDNESS.md) lists the same assumptions hypothesis by hypothesis.

A file that is not spelled as `lean4export` spells it (white space, another order of the members) is rewritten by
the program before it is read. The theorems cover this too, and speak of the original file. Names, levels and
expressions may be numbered in any order and with gaps, within the
[limits of the reader's tables](docs/SOUNDNESS.md#files-in-another-spelling).

**What it is not.** It is soundness, not completeness: acceptance implies a model, and a valid
file may still be declined or rejected. It is not a proof that the verdict equals con-leche's
or Lean's.

## Where the ideas come from

This is not an original design. Its proofs are our own, but most of what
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
  the system for large pages. The core that every definition and theorem goes to first
  ([`61_sc.pk`](pancake/nm/src/61_sc.pk)) follows doppio's central design: it checks on shared terms, where equal terms are
  the same node. Its types are kept with the terms; several variables are substituted at once; an argument's type is matched
  with the domain before the substitution is carried out; variables are named by their type; universe levels wait until they
  are needed; and temporary terms are dropped together. Two more ideas are doppio's as well: a term's number leads straight
  to its node (here it is the node's address, in doppio an offset from the start of the nodes), and the type of the constant
  at the head of a term often shows at once that the term is no proof. A third one is that an application right behind its
  newer child is found there and takes no place in the hash table. doppio does this for the nodes of the export as well as for
  the terms made while checking. Here only the latter did at first; that the reader should too was suggested by con-advisor,
  a Codex agent that advises on this project. The proofs of this core are our own.
- **[leaner](https://github.com/CarterT27/leaner-public)** (Apache-2.0) uses the declared type of the constant at the head to
  recognise proofs. Our test above uses the same information to recognise terms that are none.
- **[con-leche](https://github.com/leanprover/con-leche)** supplies the set-theoretic model,
  the per-rule model lemmas, the pure checker that the record kinds follow, and the idea of
  proving acceptance sound directly against a model.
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

- `pancake/nm/`: the checker's program, its C runtime and its Makefile ([README](pancake/nm/README.md)).
- `ConPanqueque/`: the proofs. `Lift/Checker/` is about the program, up to the main theorems
  ([`MachModel.lean`](ConPanqueque/Lift/Checker/MachModel.lean)); the rest of `Lift/` is what turns the program's text into
  Lean functions; `NM/` is the model of the machine.
- `deps/`: submodules, our modified con-leche and Flapjack's branch `codegen-437`.
- `docs/SOUNDNESS.md`: what the theorems say and assume. `docs/new-machine/`: design documents from the development.
- `scripts/arena-run.sh`: runs the checker as the Lean Kernel Arena does.

## Platform

Linux x86-64 only; tested on Ubuntu (26.04). The Makefile clones a pinned revision of Flapjack, builds
its x86-64 Pancake compiler `x64main` (this needs `elan`), and links an x86-64 binary. Other targets are not set up.

## Building and running the checker

```sh
make -C pancake checker_pool         # builds the compiler (about 9 GB) and the checker, pancake/build/nm
scripts/arena-run.sh FILE.ndjson     # checks a file with eight processes (PNK_JOBS=N for another number)
```

This does not need the proofs or the submodules. It exits with 0 (accepted), 1 (rejected), 2 (declined) or 3 (abnormal stop,
no verdict). [pancake/nm/README.md](pancake/nm/README.md) has the details and the timings.

The entry for the [Lean Kernel Arena](https://arena.lean-lang.org) uses these two commands. Their names stay the same
from version to version.

## Building the proofs

```sh
git submodule sync && git submodule update --init
lake exe cache get     # Mathlib, compiled
lake build             # every Lean file
```

This takes long, about 50 minutes on 16 cores. Two of the files are generated from the program's text
(`scripts/generate.sh`, which `lake build` runs), and a check compares them with it
([`ImportCheck.lean`](ConPanqueque/Lift/ImportCheck.lean)). Parts can be built alone:

| target | what |
|---|---|
| `lake build ConPanqueque` | the end theorems ([`MachModel.lean`](ConPanqueque/Lift/Checker/MachModel.lean)) and what they need |
| `lake build ConPanquequeAll` | every module of `ConPanqueque/`, with the tests and `ImportCheck.lean` |
| `lake build PinSources` | the source of the shorter certificates of `Nat.div` and `Nat.mod` |

`scripts/check_lean_files.py` checks that no Lean file is left out of `lake build`, and `scripts/check_axioms.py` that
the main theorems depend on no axioms but `propext`, `Classical.choice` and `Quot.sound`. CI runs both, then compiles
the checker and runs its tests (`make -C pancake test`).

## Licence

con-panqueque is derived from con-leche and from
[con-ron](https://github.com/leanprover/con-ron) (the program's design was tried out in a copy of it, and the
older checker followed its Lean "twin" and refinement proof), and is distributed
under the same licence as both, the Apache License 2.0:

- [LICENSE](LICENSE): con-leche's licence, copied from con-leche;
- [LICENSE-con-ron](LICENSE-con-ron): con-ron's licence, copied from con-ron.

Changes from con-leche and con-ron: the checker is written in Pancake, with proofs of its own;
see the commit history.
