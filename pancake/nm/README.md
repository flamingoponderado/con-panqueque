# The new machine's checker

A complete checker for lean4export files (format 3.1.0 and 3.2.0) in Pancake: input reader,
environment-machine core, inductive blocks, axioms, quotients, pinned definitions, and a pool of
worker processes.

**Not verified yet.** The released checker on `main` is the one with a soundness theorem about
its machine code. The proof about this program is in progress; what is proved so far, and what is
not, is in the front page's section on consistency. Do not rely on this program's verdicts.

## Build and run

    make X64MAIN=/path/to/x64main          # build/nm
    ulimit -s unlimited
    NM_PINS=pins/pins.ndjson NM_JOBS=4 build/nm FILE.ndjson

`x64main` is the Pancake compiler of
[Flapjack](https://github.com/flamingoponderado/flapjack), branch `codegen-verified`, commit
`d6f1930546` (`lake build x64main`). The rest is a C compiler and Python 3.

It prints `accepted N declarations`, exit 0; `rejected`, exit 1; `declined` (outside the
supported fragment), exit 2; `abnormal stop`, exit 3, which is not a verdict. `NM_JOBS` is the
number of processes (default 1).

## Speed

Wall time in seconds, median of five alternating runs on the same four cores (Ryzen 9 7950X3D),
this program with 4 processes and [leap](https://github.com/zksecurity/leap) (`aa3a287`, its
profile-guided build) with 4 threads. 2026-12-26. All inputs are accepted.

| input | this program | leap |
|---|---|---|
| init | 1.39 | 1.86 |
| std | 2.19 | 2.92 |
| cslib | 9.74 | 13.4 |
| Mathlib | 26.6 | 35.0 |

Two reservations. Other programs were running (load 6 to 9, once 17), which costs leap more than
this program: earlier the same day, at a similar load, leap needed about 10 s for cslib and the
version of this program before the last change needed slightly more than that. So on cslib the two
are better called even; a run on a quiet machine is still to be done. And the total processor time
is not lower than leap's: on cslib and Mathlib it is about the same (Mathlib 98 s and 93 s, user and
system together). The program timed is the one before a last small change, which adds a few tests to
the ordering of the records.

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
