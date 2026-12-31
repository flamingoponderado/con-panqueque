# The new machine's checker

A complete checker for lean4export files (format 3.1.0 and 3.2.0) in Pancake: input reader,
environment-machine core, inductive blocks, axioms, quotients, pinned definitions, and a pool of
worker processes.

**Verified, but nobody has reviewed the proofs.** The theorems reach the compiled x86-64 machine
code, for one process and for a pool of processes; the front page's section on consistency says what
they state and what they assume.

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
`make -C pancake checker_pool` and `scripts/arena-run.sh FILE.ndjson`, from the repository's root, build it in
`pancake/build` and run it as the Lean Kernel Arena does, with eight processes.

## Speed

Against [doppio](https://github.com/leanprover/doppio) (release of 2026-12-24, `83734e6`, the one on the Lean Kernel
Arena), on 2026-12-31, on a quiet Ryzen 7 7700 (8 cores) with Debian 13. Both were started with the arena's
command lines, this program with eight processes; doppio has one thread. The runs alternated. Wall time in
milliseconds, medians, best run in brackets:

| input | this program | doppio | this program, one process |
|---|---|---|---|
| reachability | 407 (403) | 499 (495) | 473 (473) |
| init | 787 (783) | 1688 (1674) | 2582 (2581) |
| std | 1339 (1332) | 2706 (2679) | 4649 (4646) |
| con-leche | 1694 (1687) | 2831 (2823) | 5028 (5011) |
| cedar (both decline it) | 1608 (1600) | 1941 (1940) | 3055 (3052) |
| navier-stokes-euler | 3808 (3777) | 7678 (7667) | 14429 (14399) |
| cslib | 6319 (6316) | 12815 (12794) | 20086 (19973) |
| Mathlib | 15851 (15814) | 36312 (36304) | 53995 (53802) |

There were 3 to 5 rounds for each (2 for Mathlib with one process). On the arena's 492 small inputs (up to 5 rounds) it is
ahead on every one by median, with eight processes and with one. The geometric mean of the ratio of the times is 0.67 in
both cases. The closest are `proj-lazy-struct` (0.98), `args-before-unfold-tree` (0.97) and `magma-string-n4` (0.97 with one
process). Most of the small inputs take 2 to 5 ms, and there the time to start a program counts most.

The first column is wall time with eight processes against one thread. **With one process this program is slower than
doppio on the large libraries**, by a factor of 1.5 to 1.9, as the last column shows. Eight processes also use more
processor time in total than one.

Conversion unfolds a definition with the head machine (`m_step` in `src/12_red_m.pk`). One step passes the
abbreviations behind it, so most forms in between are never stored. It passes 16 of them at most: a structural
recursion consists of nothing but abbreviations, and a step without a limit runs such a loop to its end.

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
| `src/12_red_m.pk` | the head machine: weak head normal forms, and the steps of conversion, without evaluating the arguments |
| `fe/*.pkt` | the input reader (`make gen` writes `src/50_fe_*.pk` from it), with `src/51_fe_canon.pk` |
| `src/52_prelude.pk` | the built-in prelude as program text (made by `tools/pregen.py`) |
| `src/53_basis.pk` | the pinned constants and blocks as program text (made by `tools/gen_pins.py`) |
| `src/60_xo.pk`, `70_rk_base.pk` | judgements on open terms for the record checkers |
| `src/72_ind*.pk` | inductive blocks, see `docs/NOTES-ind.md` |
| `src/73_rk_drive.pk` | the order of the records, the worker pool |
| `src/74_pin*.pk` | axioms, quotients, pinned definitions, see `docs/NOTES-pin.md` |
| `layout.txt` | the layout hints for the compiler |
| `rt/` | the C runtime: memory, input, processes |
| `pins/` | the certificates for the operations on numbers, read at start (`pins.ndjson`; `pins-*.ndjson` are parts of it for small inputs), and the sources of both pin streams |
| `tools/pins/` | where our shorter certificates of `Nat.div` and `Nat.mod` come from |

`tools/pp.py` expands constants and macros into plain Pancake (`build/nm.pnk`).
