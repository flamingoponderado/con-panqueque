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
number of processes (default 1). With more than one, worker processes start while the input is still
being read; the theorems cover that. `NM_NOEARLY=1` makes them wait until it has been read.

## Speed

Against [leap](https://github.com/zksecurity/leap) (`aa3a287`, built with its own `build.sh`), 2026-12-28,
on a Ryzen 9 7950X3D that was shared with other work (load 6 to 9). Alternating runs, medians. Both accept
all four inputs.

Four processes here, four threads for leap, wall time in seconds (best run in brackets):

| input | this program | leap | rounds |
|---|---|---|---|
| init | 1.15 (1.11) | 1.27 (1.25) | 11 |
| std | 1.95 (1.92) | 2.09 (2.06) | 9 |
| cslib | 8.93 (8.71) | 10.83 (9.38) | 7 |
| Mathlib | 22.1 (21.7) | 28.8 (26.7) | 5 |

One process, one thread for leap, processor time in seconds (user and system together):

| input | this program | leap | rounds |
|---|---|---|---|
| init | 3.3 | 4.0 | 7 |
| std | 5.7 | 6.4 | 7 |
| cslib | 24.6 | 24.4 | 5 |
| Mathlib | 70.3 and 70.7 | 67.4 and 76.7 | 3 and 4 |

So it is faster with four processes, and with one process on the two small inputs. With one process on the
two large inputs the two are about even: this program needs about 5 % more user time there and less system
time, and leap's system time varies a lot from run to run. With four processes this program uses more
processor time in total than leap on cslib and Mathlib (cslib 33 against 28 s, Mathlib 83 against 73 s).

Earlier versions of this section were wrong or are out of date: one compared against a leap binary that
contained event counters of ours, which slow it down, and the next one, correctly, said that this program
was slower on all four inputs.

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
