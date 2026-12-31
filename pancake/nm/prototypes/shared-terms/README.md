# Prototype: a checker on shared terms

**Not proved, and not part of the checker.** Nothing here is built, imported or covered by the soundness
theorem. It answers one question: would the engine be faster on one process if it worked on shared terms, where
equal terms are the same node, instead of on values with environments?

## Credit

The design is that of [doppio](https://github.com/leanprover/doppio) (Apache-2.0), a checker in verified x86-64
assembly that follows [con-leche](https://github.com/leanprover/con-leche). Taken from it: the types kept with the
terms; substitution of several variables at once on shared terms with a small memo; matching an argument's type with
the domain as it stands, before the substitution is carried out; a machine for head normal forms that keeps the
substitution at the head pending; variables named by their type; universe levels that wait while a type is matched or a
term is put in; levels simplified as they are built; and temporary terms, closed ones too, that are dropped together
only when there are many. The order of the steps of conversion
is that of Lean's own kernel. No code was copied.

## Files

- `61_sc.pk`: the prototype. It is tried first at every definition and theorem. What it does not settle goes to the
  proved engine, so it never rejects anything itself.
- `hook.patch`: what changes in `pancake/nm/src` to call it (`patch -p1 < hook.patch` in a copy of that directory,
  with `61_sc.pk` beside the other files).

## Results

Seconds on an 8-core machine. Both programs were translated to C and compiled with gcc, not with the verified
compiler, so compare the columns with each other. Medians of three runs for the first three libraries, single runs for
the others. doppio's times are medians from an earlier session on the same machine.

| library | today, 1 process | prototype, 1 process | doppio | today, 8 processes | prototype, 8 processes |
|---|---|---|---|---|---|
| init | 2.23 | 1.62 | 1.67 | 0.73 | 0.68 |
| std | 4.01 | 2.74 | 2.70 | 1.26 | 1.20 |
| con-leche | 4.42 | 3.05 | 2.82 | 1.57 | 1.31 |
| navier-stokes-euler | 12.55 | 9.59 | 7.64 | 3.58 | 3.29 |
| cslib | 17.7 | 15.3 | 12.7 | 5.97 | 5.80 |
| Mathlib | 47.8 | 44.6 | 36.4 | 14.8 | 14.8 |

- The verdicts are those of the present program on 989 small files and on the libraries above.
- What it does not settle by itself (about 10 declarations of init, 20 of std, 540 of cslib) goes to the proved engine.
- On one process it takes 1.2 to 1.3 times the memory on the first four libraries.

## What the numbers taught

- Terms made on the way are of two kinds. Those with a free variable are dropped often, so that they stay in the
  cache; closed ones are kept until there are 4 million.
- On the large libraries most closed terms were copies of types and definitions for a list of universe levels. Now the
  levels wait, and a copy is made only for a constant that has been used a dozen times at the same levels.
- An operation on numbers with an open operand and a large number is left alone. Unfolding it goes one unit at a time.
- A term keeps its type for as long as it is kept. If that type names a variable that is not open any more, a proof has
  to say why this is harmless. That is open.

## What is missing

- Proofs: none exist for this program.
- Most of the time still goes into substitution and into looking up the terms that it makes.
