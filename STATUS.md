# Status: what is proved, and what is not

The goal is narrowed to **soundness relative to con-leche's pure checker**.
Commit 967b787 delivers that result, under the hypotheses listed below.
The port does **not** prove that it gives the same verdict as con-leche on every
input. The gaps below are documented future work.

## The theorem

[`ConPanqueque.Start.main_pipeline_prelude`](ConPanqueque/Start/Main4.lean) says:
take the Pancake program `mainBody3`, the program that `scripts/Emit.lean` emits
and `cake --pancake` compiles (the proved program `mainBody3P` with every failure exit `hang`
replaced by a tail call to the one function `die`; `ConPanqueque/Logic/Die.lean` proves the
replacement only adds ways to stop). Start it from the initial state (`InitMem`,
`InitGlobals`, little-endian). If it returns, then:

- it recorded a `read` FFI event with input bytes `b`;
- con-leche's frontend parses that input: `parseChunks [b] = .ok r`;
- con-leche's built-in prelude parses: `builtinPreludeE = .ok pre`;
- con-leche's pure checker accepts the input prepared with it:
  `∃ E, PureRun [] (preparePrelude pre r.decls).toList Env.empty E`
  (`[]`: the `Nat`-operation pin list the program's fold uses).

How the program gets there (`ConPanqueque/Prelude/`): after the stream's parse it stores the
prelude's bytes (`builtinPreludeText`'s UTF-8, `Prelude/Text.lean` + `Prelude/Bytes.lean`)
over the input buffer and parses them into the same registry from fresh tables
(`parseP2`; `feedAll_withPre`: the twin's parse ignores the records in front). The override
pass (`overP`) builds con-leche's `frontOf`: for each prelude record in order, the first
remaining stream record declaring its key (any of its names) is moved into its slot (else the
prelude record itself fills it), then the stream records not moved follow in order. The hoist check (`hoistP`)
hangs unless each pinned `Nat` operation's ground is declared before it, which makes
`hoistTargets` empty (`Prelude/Hoist.lean`). The fold runs over the result, which is
`(preparePrelude pre r.decls).toList` (`Prelude/Prep.lean`, `Prelude/Final.lean`).

Axioms: `propext`, `Classical.choice`, `Quot.sound`. The proof uses no
`native_decide`, no `bv_decide` and no `sorry`.

**The parallel program.** [`ConPanqueque.Start.main_pipeline_pool`](ConPanqueque/Start/PoolTop.lean) gives the
same conclusion (at the pin list the pin file decodes to) for the pool program `mainBodyPool`
(`scripts/EmitPool.lean`, `pancake/build/checker_pool`, `PNK_JOBS` processes), from every process returning
and one more hypothesis about the C harness, `ParallelAll` (the processes read one input and one pin file, and
every record position is claimed by some process): see [docs/SOUNDNESS.md](docs/SOUNDNESS.md), A5, and
`ConPanqueque/T/Ind/GENERAL.md` (round 13).

## Hypotheses of the theorem

1. `RuntimeAssumptions` (`Hash.lean`): Lean's runtime `mixHash`, `String.hash` and
   big-`Nat` hash agree with their written-out definitions.
2. `System.Platform.numBits = 64`.

(The former hypothesis `PreludeOK` is gone: the program checks the prelude's records itself.)

## Gaps (not proved; future work)

- **con-leche's real verdict.** con-leche's executable exits 0 from its cached
  checker (`Cached.checkDecls`) at `natOpPinSets`. The theorem reaches the pure checker at
  the pin list `[]` only.
- **Completeness.** The direction "con-leche accepts ⇒ port accepts" is not proved.
- **Coverage.** Not yet accepted (the port hangs, which is sound): nested inductive blocks
  (the stateful positivity walk, `T/Ind/GENERAL.md` §17), inductive members stored at a
  definition (`reduceMember` is proved but not wired), the `Nat` division-family pins (they
  need the theorem's pin list changed), and surrogate `\u` escapes.
- **Prelude override.** Like con-leche's `preparePrelude` (`frontOf`), the override pass
  (`Prelude/OverPass.lean`) moves the stream's first remaining record declaring each prelude
  key into that prelude slot, whatever it says, and keeps the other stream records after the
  prelude in order (`overP_spec`, proved against `frontSpec` via `frontW_idx`/`frontW_denote`);
  the fold then checks the stream's copy.  Exit 385 (4 fixtures: `natop_order`, `nat_size`, …)
  is the hoist pass (`hoistNatOpGround` must be the identity in the port).

## Executable evidence (not proofs)

- 394 translated functions round-trip.
- End-to-end run over the 612 con-leche e2e fixtures (commit 7f2cbac, `cake --pancake
  --reg_alg=4`): 186 accepted, 168 of them expected-accept (of 329). The other 18 accepts
  have no standalone reject expectation that applies: 12 `cmp_*_s` compare halves, 3
  `nat_*_bad_base` unpatched bases, and 3 `nat_size_limit_*` that con-leche rejects only under
  `--max-nat-size=16`. No fixture expected to reject, decline or error is accepted otherwise.
