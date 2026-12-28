# The new machine's checker

A complete checker for lean4export files (format 3.1.0 and 3.2.0) in Pancake: input reader,
environment-machine core, inductive blocks, axioms, quotients, pinned definitions, and a pool of
worker processes.

**Verified, but the proofs are not published yet.** The theorems reach the compiled x86-64 machine
code, for one process and for a pool of processes; the front page's section on consistency says what
they state and what they assume. Nobody has reviewed them. The released checker on `main` is still
the one to use.

## Build and run

    make X64MAIN=/path/to/x64main          # build/nm
    ulimit -s unlimited
    NM_PINS=pins/pins.ndjson NM_JOBS=4 build/nm FILE.ndjson

`x64main` is the Pancake compiler of
[Flapjack](https://github.com/flamingoponderado/flapjack), branch `codegen-437` or, with the same
output, `codegen-verified` at `d6f1930546` (`lake build x64main`). The rest is a C compiler and Python 3.

It prints `accepted N declarations`, exit 0; `rejected`, exit 1; `declined` (outside the
supported fragment), exit 2; `abnormal stop`, exit 3, which is not a verdict. `NM_JOBS` is the
number of processes (default 1). `NM_EARLY=1` lets worker processes start while the input is still
being read; the theorems do not cover that.

## Speed

Wall time in seconds, 2026-12-28, medians of alternating runs on the same four cores (Ryzen 9
7950X3D), against [leap](https://github.com/zksecurity/leap) (`aa3a287`, its profile-guided build).
Both accept all four inputs.

Four processes, and leap with four threads; five runs each:

| input | this program | leap |
|---|---|---|
| init | 1.57 | 2.39 |
| std | 2.62 | 2.95 |
| cslib | 12.6 | 14.1 |
| Mathlib | 33.8 | 36.9 |

One process, and leap with one thread; three runs each:

| input | this program | leap |
|---|---|---|
| init | 3.67 | 3.94 |
| std | 7.02 | 6.67 |
| cslib | 29.4 | 24.7 |
| Mathlib | 94.9 | 84.7 |

So with four processes this program is ahead on all four inputs; with one it is ahead on init only,
and behind by 5 % on std, 19 % on cslib and 12 % on Mathlib. The machine was shared (load 7 to 12),
and other programs' load costs this one more than leap: an earlier set of one-process runs of
Mathlib, under changing load, had medians of 114 s and 78 s, and with four processes at a load of 45
to 60 on 32 hardware threads this program was 15 to 20 % slower than leap on cslib and Mathlib.

## Files

| file | content |
|---|---|
| `src/00_defs.pk`, `01_tab.pk` | memory layout; hash tables |
| `src/02_lvl.pk`, `03_big.pk` | universe levels; natural numbers of any size |
| `src/10_store.pk`, `11_eval.pkt`, `12_red.pk`, `13_tc.pk`, `14_cv.pk` | the core: environments and values, evaluation, reduction, inference, conversion |
| `fe/*.pkt` | the input reader (`make gen` writes `src/50_fe_*.pk` from it), with `src/51_fe_canon.pk` |
| `src/52_prelude.pk` | the built-in prelude as program text (made by `tools/pregen.py`) |
| `src/53_basis.pk` | the pinned constants and blocks as program text (made by `tools/gen_pins.py`) |
| `src/60_xo.pk`, `70_rk_base.pk` | judgements on open terms for the record checkers |
| `src/72_ind*.pk` | inductive blocks, see `docs/NOTES-ind.md` |
| `src/73_rk_drive.pk` | the order of the records, the worker pool |
| `src/74_pin*.pk` | axioms, quotients, pinned definitions, see `docs/NOTES-pin.md` |
| `rt/` | the C runtime: memory, input, processes |
| `pins/` | the certificates for the operations on numbers, read at start, and the sources of both pin streams |

`tools/pp.py` expands constants and macros into plain Pancake (`build/nm.pnk`).
