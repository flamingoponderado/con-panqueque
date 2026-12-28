# The new machine's checker

A complete checker for lean4export files (format 3.1.0 and 3.2.0) in Pancake: input reader,
environment-machine core, inductive blocks, axioms, quotients, pinned definitions, and a pool of
worker processes.

**Verified, but nobody has reviewed the proofs.** The theorems reach the compiled x86-64 machine
code, for one process and for a pool of processes; the front page's section on consistency says what
they state and what they assume. The released checker on `main` is still
the one to use.

## Build and run

    make X64MAIN=/path/to/x64main          # build/nm
    ulimit -s unlimited
    NM_PINS=pins/pins.ndjson NM_JOBS=4 build/nm FILE.ndjson

`x64main` is the Pancake compiler of
[Flapjack](https://github.com/flamingoponderado/flapjack), branch `codegen-437` at
`27ac59ad00` or later (`lake build x64main`). The rest is a C compiler and Python 3. `layout.txt` tells the
compiler which branches of the program rarely run, so that it puts them behind their function; it was
derived from a profile by Flapjack's `scripts/layout-hints.py`. It is not trusted: the compiler's theorem
holds for every such file, and a file that does not fit the program costs speed only.

It prints `accepted N declarations`, exit 0; `rejected`, exit 1; `declined` (outside the
supported fragment), exit 2; `abnormal stop`, exit 3, which is not a verdict. `NM_JOBS` is the
number of processes (default 1). With more than one, worker processes start while the input is still
being read; the theorems cover that. `NM_NOEARLY=1` makes them wait until it has been read.

## Speed

Against [leap](https://github.com/zksecurity/leap) (`aa3a287`, built with its own `build.sh`), night of
2026-12-28, on a Ryzen 9 7950X3D that was busy with other work (load 10 to 20). Alternating runs, medians,
best run in brackets. Both accept all four inputs.

Four processes here, four threads for leap, wall time in seconds:

| input | this program | leap | rounds |
|---|---|---|---|
| init | 1.59 (1.49) | 1.76 (1.51) | 11 |
| std | 2.47 (1.94) | 2.56 (2.12) | 9 |
| cslib | 11.20 (9.81) | 12.95 (11.35) | 7 |
| Mathlib | 29.4 (26.3) | 39.8 (30.6) | 7 |

One process, one thread for leap, processor time in seconds (user and system together, which here is also
the wall time):

| input | this program | leap | rounds |
|---|---|---|---|
| init | 3.52 (3.33) | 4.36 (4.17) | 9 |
| std | 7.10 (5.68) | 7.12 (6.77) | 9 |
| cslib | 32.0 (26.9) | 34.5 (27.6) | 9 |
| Mathlib | 88.4 (79.0) | 92.3 (87.7) | 7 |

So it was ahead in all eight comparisons, but not by much with one process on the large inputs, and single
runs vary by 20 % and more on this machine. In user time alone leap is ahead there (cslib 27.8 against 30.7 s,
Mathlib 76.0 against 85.2 s); it spends more time in the system, which depends on how much free memory in
large blocks the machine has. With four processes this program uses more processor time in total than
leap on cslib and Mathlib. It also uses more memory: about 5.0 GB on Mathlib with one process.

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
| `layout.txt` | the layout hints for the compiler |
| `rt/` | the C runtime: memory, input, processes |
| `pins/` | the certificates for the operations on numbers, read at start, and the sources of both pin streams |

`tools/pp.py` expands constants and macros into plain Pancake (`build/nm.pnk`).
