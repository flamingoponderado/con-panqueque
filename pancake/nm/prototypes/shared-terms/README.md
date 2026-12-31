# Prototype: a checker on shared terms

**Not proved, and not part of the checker.** Nothing here is built, imported or covered by the soundness
theorem. It answers one question: would the engine be faster on one process if it worked on shared terms, where
equal terms are the same node, instead of on values with environments?

## Credit

The design is that of [doppio](https://github.com/leanprover/doppio) (Apache-2.0), a checker in verified x86-64
assembly that follows [con-leche](https://github.com/leanprover/con-leche). Taken from it: the types kept with the
terms; substitution of several variables at once on shared terms with a small memo; matching an argument's type with
the domain as it stands, before the substitution is carried out; a machine for head normal forms that keeps the
substitution at the head pending; and temporary terms that are dropped together. The order of the steps of conversion
is that of Lean's own kernel. No code was copied.

## Files

- `61_sc.pk`: the prototype. It is tried first at every definition and theorem. What it does not settle goes to the
  proved engine, so it never rejects anything itself.
- `hook.patch`: what changes in `pancake/nm/src` to call it (`patch -p1 < hook.patch` in a copy of that directory,
  with `61_sc.pk` beside the other files).

## Results

Seconds on an 8-core machine. Both programs were translated to C and compiled with gcc, not with the verified
compiler, so compare the columns with each other. One or two runs each. doppio's times are medians from an earlier
session on the same machine.

| library | today, 1 process | prototype, 1 process | doppio | today, 8 processes | prototype, 8 processes |
|---|---|---|---|---|---|
| init | 2.24 | 2.10 | 1.67 | 0.73 | 0.78 |
| std | 4.01 | 3.69 | 2.70 | 1.24 | 1.31 |
| con-leche | 4.42 | 4.08 | 2.82 | 1.56 | 1.47 |
| navier-stokes-euler | 12.5 | 11.9 | 7.64 | 3.55 | 4.28 |
| cslib | 17.7 | 22.3 | 12.7 | 5.91 | 7.01 |
| Mathlib | 47.8 | out of room | 36.4 | 14.9 | out of room |

- The verdicts are those of the present program on 989 small files (384 of them rejected by both) and on the libraries above
  except Mathlib.
- It settles 98.8 % or more of the definitions and theorems of each of these libraries by itself (99.7 % or more
  outside con-leche).
- On one process it takes 1.4 to 2 times the memory.

## What is missing

- Closed terms made on the way are kept for good. Mathlib's own terms take 113 million of the 117 million places, so
  it stops there; cslib gets 47.5 million such terms from full reductions alone. doppio drops them in tiers.
- Most of the time goes into substitution and into looking up the terms that it makes.
- Types and definitions are copied for every list of universe levels they are used at.
