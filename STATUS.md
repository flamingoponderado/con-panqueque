# Status: what is proved, and what is not

This file is about the con-leche port. For the new core see [README.md](README.md) and
[docs/SOUNDNESS.md](docs/SOUNDNESS.md).

The goal is narrowed to **soundness relative to con-leche's pure checker**.
Commit 967b787 delivers that result, under the hypotheses listed below.
The port does **not** prove that it gives the same verdict as con-leche on every
input. The gaps below are documented future work.

## The theorem

[`ConPanqueque.Start.main_pipeline_prelude`](ConPanqueque/Start/Main4.lean) says:
take the Pancake program `mainBody3`, the program that `scripts/Emit.lean` emits
and the Pancake compiler compiles (the proved program `mainBody3P` with every failure exit `hang`
replaced by a tail call to the one function `die`; `ConPanqueque/Logic/Die.lean` proves the
replacement only adds ways to stop). Start it from the initial state (`InitMem`,
`InitGlobals`, little-endian). If it returns, then:

- it recorded a `read` FFI event with input bytes `b`;
- con-leche's frontend parses that input: `parseChunks [b] = .ok r`;
- con-leche's built-in prelude parses: `builtinPreludeE = .ok pre`;
- con-leche's pure checker accepts the input prepared with it:
  `∃ E, PureRun pins (preparePrelude pre r.decls).toList Env.empty E`, where `pins` is `[]` or the
  `Nat`-operation pins that the pin file read by the program decodes to.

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

1. `RuntimeAssumptions` (`Hash.lean`): Lean's runtime `mixHash`, `mixHash32`, `String.hash`,
   `ByteArray.hash` and big-`Nat` hash agree with their written-out definitions.
2. `System.Platform.numBits = 64`.

(The former hypothesis `PreludeOK` is gone: the program checks the prelude's records itself.)

## Gaps (not proved; future work)

- **con-leche's real verdict.** con-leche's executable exits 0 from its cached
  checker (`Cached.checkDecls`) at `natOpPinSets`. The theorem reaches the pure checker, at `[]` or
  at the pins that the pin file decodes to; that these are `natOpPinSets` is not proved.
- **The compiler.** The theorem is about the Pancake program. No theorem here joins it to Flapjack's
  proof of the compiler (see [docs/SOUNDNESS.md](docs/SOUNDNESS.md), A4).
- **Completeness.** The direction "con-leche accepts ⇒ port accepts" is not proved.
- **Coverage.** Known inputs that con-leche accepts and the port rejects: JSON escapes in object
  keys or in fixed words such as `"default"`, the number `-0`, header values other than strings and
  objects, constructor records listed in another order than the type's, nested inductives whose
  container is reached through a definition, one delta-reducible recursive-field shape, a few very
  large `Nat` powers, record indices with huge gaps, and some streams that declare a tolerated
  axiom outside the three standard ones. All of these are sound rejections.
- **Prelude override.** Like con-leche's `preparePrelude` (`frontOf`), the override pass
  (`Prelude/OverPass.lean`) moves the stream's first remaining record declaring each prelude
  key into that prelude slot, whatever it says, and keeps the other stream records after the
  prelude in order (`overP_spec`, proved against `frontSpec` via `frontW_idx`/`frontW_denote`);
  the fold then checks the stream's copy.

## Executable evidence (not proofs)

For the port to Lean v4.37.0 and lean4export format 3.2.0, `checker_pool` built with `x64main`, one worker,
compared with con-leche at the revision in `deps/con-leche` (`--verified --jobs=1`):

- 1042 translated functions and `main` round-trip through Flapjack's parser.
- Lean Kernel Arena tests in the site's download on 2026-12-22 (466 files): every valid file accepted
  (248 of 248), no invalid file accepted.
- con-leche's end-to-end fixtures (683 `.ndjson` files, most in format 3.1.0): nothing is accepted that
  con-leche does not accept. con-leche accepts 11 files the port rejects (the shapes listed under Coverage).
