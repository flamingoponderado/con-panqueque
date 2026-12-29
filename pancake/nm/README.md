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

Against [leap](https://github.com/zksecurity/leap) (`aa3a287`, built with its own `build.sh`), morning of
2026-12-29, on a Ryzen 9 7950X3D that was busy with other work (load about 10). Alternating runs, medians,
best run in brackets. Both accept all four inputs.

Four processes here, four threads for leap, wall time in seconds:

| input | this program | leap | rounds |
|---|---|---|---|
| init | 1.33 (1.17) | 1.47 (1.39) | 9 |
| std | 2.33 (2.17) | 4.99 (3.23) | 9 |
| cslib | 10.7 (10.5) | 19.0 (14.1) | 7 |
| Mathlib | 27.7 (26.0) | 45.4 (35.3) | 5 |

leap's times on std and cslib were much better in a series a few hours earlier (2.22 and 11.45 s, against
2.09 and 10.20 s for the version of this program before the present one); in the series above it spent
several seconds in the system.

One process, one thread for leap, processor time in seconds (user and system together, which here is also
the wall time), and user time alone:

| input | this program | leap | this program, user | leap, user | rounds |
|---|---|---|---|---|---|
| init | 3.76 (3.63) | 4.34 (4.05) | 3.61 (3.47) | 4.25 (3.97) | 9 |
| std | 6.39 (6.06) | 6.85 (6.65) | 6.11 (5.81) | 6.69 (6.49) | 9 |
| cslib, first series | 31.4 (28.9) | 30.3 (26.7) | 30.2 (27.6) | 28.1 (23.3) | 11 |
| cslib, second series | 29.5 (28.4) | 32.0 (27.8) | 28.0 (27.1) | 26.5 (23.8) | 10 |
| Mathlib | 77.9 (71.0) | 89.5 (81.3) | 73.9 (68.2) | 70.1 (65.2) | 6 |

In wall time with four processes it was ahead on every input. With one process it was ahead on init, std and
Mathlib, and cslib was a tie: each program won one series, and leap had the best single run in both. In user
time alone leap is ahead on cslib (6 to 7 %) and Mathlib (5 %); it spends more time in the system.

Both programs slow down when others load the memory, so single runs vary by 50 % and more on this machine.
With four processes this program uses more processor time in total than leap on Mathlib (101 against 97 s).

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
