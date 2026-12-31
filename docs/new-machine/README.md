# Design documents

Goal: an environment-machine core for con-panqueque that is as fast as the
fastest verified checkers, written in Pancake, with a soundness theorem at the
machine-code level proved directly against con-leche's set-theoretic model.

Status: the Pancake program is in `pancake/nm`. Its soundness theorem reaches the x86-64 machine
code; the proofs are in `ConPanqueque/Lift` and `ConPanqueque/NM`. What the theorem says and assumes is in the front page's
section on consistency. These documents call it the new core or the new
machine, because there was an older checker beside it, a port of con-leche (up to version 0.2.3). The design was fixed by an
unverified Rust prototype (branch `proto-nm` of the con-ron repository); the documents here are
from that time and describe the design, not the present state of the proofs.

- `PROTOTYPE-SPEC.md`: the prototype's report; Part C is the engine
  specification (layouts, tables, pseudo-code, proof obligations), Part B the
  front end and record driver.
- `SEMANTICS.md`: the semantic invariant and the checks the model requires.
- `Sem.lean.txt`: Lean skeleton of the top-level composition (typechecks
  against this repository with `lake env lean` when renamed to `.lean`).
- `MODEL-ROUTE.md`: how con-leche's model proof can be reused.
- `LITERATURE.md`: survey of techniques.
- `LIFT.md`: how the program text becomes Lean functions, written while that was being built.

Comments in the proofs cite places in the program as `file:line at nm-pancake COMMIT`. That was the
program's development repository, which is not public; the line numbers are of that time, and the file
is the one of the same name in `pancake/nm/src`.

Prototype, single thread, instructions (10^9): Mathlib 565.6 at 4.4 GB (leap built
locally 621.6, current algorithm 3499.2); init 33.7 (47.1, 194.2).
