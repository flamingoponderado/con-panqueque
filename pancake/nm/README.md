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
2026-12-29, on a Ryzen 9 7950X3D that was busy with other work (load about 10). Alternating runs, medians,
best run in brackets. Both accept all four inputs.

Four processes here, four threads for leap, wall time in seconds:

| input | this program | leap | rounds |
|---|---|---|---|
| init | 1.28 (1.15) | 1.40 (1.32) | 9 |
| std | 2.09 (1.85) | 2.22 (2.10) | 9 |
| cslib | 10.20 (9.62) | 11.45 (9.76) | 7 |
| Mathlib | 27.2 (25.4) | 41.3 (38.6) | 5 |

One process, one thread for leap, processor time in seconds (user and system together, which here is also
the wall time), and user time alone:

| input | this program | leap | this program, user | leap, user | rounds |
|---|---|---|---|---|---|
| init | 4.52 (3.69) | 5.90 (5.16) | 4.36 (3.37) | 4.80 (4.30) | 11 |
| std | 8.29 (5.77) | 10.50 (7.08) | 7.86 (5.44) | 8.21 (6.85) | 11 |
| cslib | 30.95 (26.31) | 36.12 (27.93) | 29.55 (25.12) | 28.26 (23.64) | 13 |
| Mathlib | 100.3 (86.8) | 101.9 (82.5) | 91.0 (77.2) | 81.1 (66.8) | 7 |

In wall time with four processes it was ahead on every input. With one process it was ahead on init, std and
cslib, and Mathlib was a tie. In user time alone leap is ahead on cslib (4 %) and Mathlib (11 %); on Mathlib
it spends more time in the system (16 to 30 s against about 9 s here).

What we know about the user time: this program waits more for memory. On cslib it loads about 60 % more cache
lines from main memory than leap and needs several times as many page-table walks (0.12 to 0.20 against 0.02
to 0.05 billion). About 0.9 of leap's 1.5 GB were in huge pages there, and 0.4 of the 2.2 GB here. How much of
the difference each of these explains was not measured. Both programs slow down when others load the memory,
this one more, so single runs vary by 50 % and more on this machine.

With four processes this program uses more processor time in total than leap (cslib 37.6 against 30.8 s,
Mathlib 99.8 against 97.6 s). It also uses more memory: about 5.0 GB on Mathlib with one process.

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
