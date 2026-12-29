# The new machine's checker

A complete checker for lean4export files (format 3.1.0 and 3.2.0) in Pancake: input reader,
environment-machine core, inductive blocks, axioms, quotients, pinned definitions, and a pool of
worker processes.

**Verified, but nobody has reviewed the proofs.** The theorems reach the compiled x86-64 machine
code, for one process and for a pool of processes; the front page's section on consistency says what
they state and what they assume. This branch has not been merged: the checker on
`main` is the older one (0.1.2).

## Build and run

    make                                   # build/nm; clones and builds the compiler (about 9 GB)
    make X64MAIN=/path/to/x64main          # the same with a compiler built before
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
`arena-run.sh FILE.ndjson` runs it as the Lean Kernel Arena does, with eight processes.

A constant whose name is the anonymous name is declined, although it is valid (the arena's test
`other/anonymous-name-def`): the program uses that name's number for "no name".

## Speed

Against [leap](https://github.com/zksecurity/leap) (`aa3a287`, built with its own `build.sh`), midday of
2026-12-29, on a Ryzen 9 7950X3D that was busy with other work (load about 10). Alternating runs, medians,
best run in brackets. Both accept all four inputs.

Four processes here, four threads for leap, wall time in seconds:

| input | this program | leap | rounds |
|---|---|---|---|
| init | 1.23 (1.18) | 1.37 (1.31) | 9 |
| std | 2.11 (1.96) | 2.39 (2.13) | 9 |
| cslib | 9.00 (8.27) | 10.34 (9.79) | 7 |
| Mathlib | 22.8 (22.2) | 30.3 (28.7) | 5 |

One process, one thread for leap, processor time in seconds (user and system together, which here is also
the wall time), and user time alone:

| input | this program | leap | this program, user | leap, user | rounds |
|---|---|---|---|---|---|
| init | 3.61 (3.41) | 4.39 (4.02) | 3.54 (3.34) | 4.29 (3.96) | 9 |
| std | 6.10 (5.81) | 6.71 (6.50) | 6.01 (5.71) | 6.55 (6.39) | 9 |
| cslib | 30.0 (25.2) | 33.7 (30.2) | 28.7 (24.2) | 30.9 (25.0) | 11 |
| Mathlib | 75.1 (72.4) | 85.7 (76.0) | 71.9 (69.1) | 70.3 (63.9) | 8 |

In these series it was ahead on every input, except in user time alone on Mathlib, where leap was ahead by 2 %
(8 % comparing the best runs).

The result on cslib with one process depends on the state of the machine. leap asks the system for huge
pages; when the system has free blocks of 2 MB these cost it almost nothing, and in a series of 12 rounds
in that state, an hour before the one above, leap was ahead: 24.8 against 26.7 s. When there are few free
blocks, leap spends several seconds in the system. This program (with one process) asks for huge pages only
while there are free blocks.

Both programs slow down when others load the memory, so single runs vary by 50 % and more on this machine.
With four processes this program uses more processor time in total than leap on cslib (33 against 27 s) and
Mathlib (85 against 76 s).

The program throws away its evaluated values and frames between two declarations once there are more than
31,250 values or 156,250 words of frames. These limits were chosen by measuring. Compared with limits four
times as large it runs about 9 % more instructions on cslib, because values are computed again, and loads
fewer cache lines from main memory (20 to 40 %). That was faster on init, std and Mathlib. On cslib it was
faster while other programs loaded the memory and up to 8 % slower while they did not.

Which functions are marked `inline` was chosen by measuring: 17 of the 35 that used to be marked are
ordinary functions now, because the smaller hot code is worth more than the saved calls (about 2 % of the
cycles on cslib and Mathlib). The theorem holds for every choice.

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
