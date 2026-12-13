# App-table packed keys (design)

## Why

On reachability and init the checker is memory-bound. Much of the time goes to interning and viewing
`app` nodes, whose rows are read through a dependent chain: slot → row (key pointer, length) → key
words. Removing a link of that chain is what pays.

## The fact used

Every `app` key is two words (`f`, `a` handles), and keys are appended to the key heap in row order.
So in an app table (kind 13, tiers 0 and 1) row `i`'s key pointer is

    KH + 16·i  =  top − 16·(cnt − i)

where `cnt` (word `C`) and `top` (word `C + 8`) sit on the same cache line. The pointer no longer has
to be loaded from the row array.

## Invariant `KA` (`V/KA.lean`)

    KA t g := ∃ n ≤ g.cap, mem C = n ∧ mem (C+8) = KH + 16n ∧ ∀ i < n, mem (R + 16i) = KH + 16i

It is stated on memory alone and sits next to each app table's `TabAt` (`TabAtW = TabAt ∧ KA`,
`V/Layout.lean`), so a store-level frame argument (`ka_frame`, `ka_frameT`) keeps it across writes
to other tables. It holds on an empty table (`ka_zero`: boot, `InitSR`; scratch clear,
`ka_of_emptyVT`), and the generic insert keeps it (`ka_ins`, from `IP`'s new row/top clause in
`V/Ins.lean`), as does growth (`GPost`'s frame clause in `V/Grow.lean`: rehash touches only slots).

## Where it is used

* **Probe** (`V/Probe.lean`): the loop is generic in how a row's key length and pointer are computed
  (`probeLoopG lenE keyE`, side condition `RowE`). App tables use `lenAE = 2` and
  `keyAE = cka + ((v − 1) << 4)` with `cka = KH` computed once per intern (`kaE`, `rowE_A`).
  Layers: `InternA` (`internVA`), `GrowA` (`internVGA`), `ProbeOnlyA` (`probeVA`), `TwoA`
  (`internTwoA`, used by `eRestApp` in `V/EApp2.lean`).
* **View** (`V/RowReadE.lean`, `V/View.lean`): `rowReadG g rpSet` is `rowRead` with the key-pointer
  assignment as a parameter (contract `RpOK`). The expression store's `rpSetE` computes
  `top − ((cnt − di) << 4)` for `dg = 4` and loads the row word otherwise. `eView_spec`'s statement
  is unchanged.

## Measured

`perf stat`, one job (`PNK_JOBS=1`, pins set), full inputs, two runs each, shared machine:

| | reachability cycles | init cycles |
|---|---|---|
| before (instL cache build) | 119.2G / 114.4G | 205.6G / 210.3G |
| packed keys | 109.8G / 102.3G | 183.0G / 190.2G |

About −9% / −10% cycles, at +3% / +2% instructions.

## History

A first design gave each app table a side array of keys indexed by slot (`KW`). It was proved
(commit bf3567c, branch `app-side-keys`) but measured slower: rebuilding the side array after growth
walks slots in order and chases random rows. Its files were removed when packed keys replaced it.
