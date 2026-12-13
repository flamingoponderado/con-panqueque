# App-table side keys (design)

## Why

On reachability and init the checker is memory-bound. Most cycles go to `internApp`, whose probe
follows three dependent random reads per step: slot → row (key pointer, length) → key words. An
unproved prototype (session scratchpad `wk/`) gives each app table a side array of keys, so a probe
reads the slot word and the key at the same index in two *independent* loads. Measured with
`perf stat`, one job, against the proved instL-cache build:

| | reachability cycles | init cycles |
|---|---|---|
| proved build (icv) | 132.0G | 232.8G |
| `internApp` specialized (hash once, two-word unrolled) | 129.0G | 229.8G |
| + side keys | 119.4G (−9.5%) | 215.3G (−7.5%) |

## Layout

App tables are kind 13, tiers 0 and 1. For a table with geometry `g` and live mask `m` (word
`C + 16`), the side array starts at

    W(g, m) = g.KH + 8·g.kcap − 16·(m + 1)

that is, at the top of the key heap. Entry `j` (`j ≤ m`) is two words at `W + 16j`: the key of the
row that slot `j` names. The key heap grows upward from `KH`; an insert first checks that the new key
stays below `W` (and hangs otherwise, as on a full table).

## Invariant `KW`

Stated on memory alone, not on the proof-only slot and row lists. So it sits as one extra field next
to the app tiers in `ERep`, outside `TabAt`'s existentials. With `m` the mask word at `C + 16` and
`W = W(g, m)`:

* the side array `[W, W + 16·(m+1))` lies in the table's region, above `D + 16·cap`, and is
  addressable;
* the key-heap top word (`C + 8`) is at most `W`, so the key heap stays below the side array;
* for each `j ≤ m` whose slot word `v` is non-zero: row `v−1` has length word 2, and its key
  pointer's two words equal the words at `W + 16j`.

Because `KW` reads only memory, its frame lemma is immediate. A probe hit through `W` is a hit of the
generic probe, because a live slot's row has exactly the matching key.

Slots holding 0 impose nothing. So a table whose live slots are all zero satisfies `KW`: the boot
image, and every clear (`clearCode`, scratch clears, flushes, row undo). Those sites need only one
lemma, `kw_of_zero`, plus the frame lemma `kw_frame` (memory unchanged in the region ⇒ `KW` kept).
Row undo zeroes only the slots naming the dropped rows and keeps the mask, so it needs `kw_mono`:
non-zero slots a subset of the old ones, the rows a prefix of the old rows, the side array unchanged.

Only `internApp` writes non-zero app slots. Checked in the emitted `checker_pool.pnk`: every other
write to an app slot array is a clear storing 0.

## Code

`internAppBody` keeps its prologue and data computation (`eBin2With Der.appDataE`). Its tail
`eRest 13 2` becomes an app-specific `eRestApp`:

1. Hash `(f, a)` once (the same hash as the generic loop on a two-word key).
2. Probe the persistent tier when the scratch tier is on and both children are persistent. A step
   reads slot `j` and `W + 16j`; it is a hit when the slot is non-zero and both words match.
3. Grow the target tier as before (the generic `growChk`, unchanged). If it grew, rebuild the side
   array with a separate loop `kwFill`: for each live slot `j` naming row `v − 1`, copy the row's two
   key words to `W + 16j`. This costs the same order as the rehash and leaves the rehash proof alone.
4. Probe the target tier the same way. On a miss, check that the key heap has 16 bytes free below
   `W` (and hang otherwise), run the generic insert, then store the key at `W + 16j`.

## Proof plan

1. `V/KW.lean`: define `KW`; lemmas `kw_frame`, `kw_of_zero`; `W` address arithmetic.
2. `V/ProbeW.lean` (done): `probeWLoop_spec`, the side-key probe loop. Given `SideOK` (the side keys
   agree with the rows), it gives the model's `probeR` answer, as `probeLoop_spec` does.
3. `V/KwFill.lean`: the rebuild loop. After it, `KW` holds for the current mask.
4. `V/InsW.lean`: the guard, the generic insert, the two side-key stores. `KW` holds after.
5. `V/EAppW.lean`: `eRestApp_spec`, mirroring `eRest`'s spec (`internTwo_spec` / `TRes`), at kind 13.
6. `ERep` gains `KW` for the app tiers (`erep_apps`, `SRep` frame lemmas). Clear and frame sites
   are discharged with `kw_of_zero` and `kw_frame`.
7. `T/Intern.lean`: `internAppBody` uses `eRestApp`; `internApp_body_spec` statement unchanged.
8. Boot: `KW` holds for empty app tables (all slots zero).

Acceptance criteria, as for every con-panqueque change: the main theorem statements are unchanged;
the axioms are exactly [propext, Classical.choice, Quot.sound]; the 612 e2e fixtures give the same
verdicts; and the speedup is measured with `perf stat` cycles at one job.

## Next step after this

Read-side locality: store two-word keys inline in the rows, so that `getAppFn` and views read one
line. After the side keys, `getAppFn` rose from 5% to 12% of cycles.
