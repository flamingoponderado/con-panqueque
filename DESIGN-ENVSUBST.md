# Substitution under an environment (design, in progress)

## Why

On substitution-heavy inputs every checker that substitutes eagerly does Θ(n²) copying (each binder
opened copies the body below it). con-leche pays that at about 50 ns per node; con-panqueque, which
hash-conses every copied node, pays about 700 ns.

## What was tried first, and why it failed

**Unshared substitution results ("raw rows")**: build substitution results without hash-consing.
Prototype (con-ron branch `proto-raw-subst`): on the 856 arena inputs it changed 6 verdicts (stack
overflow, declines, crashes) and made some inputs 1000× slower. The kernel relies on "equal terms
have equal handles" in its defeq fast paths and in caches keyed by handle. Dropped.

**Faster hash-consing** (table growth ×4, one-cache-line memo cells): 0–7 % in Pancake. Dropped.

## The change

Carry the substitution instead of performing it.

* **Reduction (`beta_env`)**: whnf's β and ζ steps keep peeling the redexes nested in the body
  under an environment (bound variable `j` is `env[len-1-j]`) and substitute once, when the head
  is no longer a λ applied to arguments or a `let`.
* **Inference (`infer_env`)**: `infer_env(t, env)` = `infer(instantiate(t, env))`. `let`, `λ` and
  application spines are walked under the environment; a `λ` pushes a fresh free variable, a `let`
  pushes its (closed) value; everything else is closed and inferred as before. Hooked into
  `infer_let` and the λ/∀ telescope leaves.
* **Hybrid**: a term that can be closed within depth 128 is closed and inferred through the normal,
  handle-keyed cache. This keeps the cache hits the old path had on shallow terms; without it,
  `perf/fueled-chain` (which depends on alpha-equal terms meeting after opening) went 0.03 → 0.78 s.
* **Cache**: results are keyed by (term, depth, lane/eager, environment id), where environment ids
  are hash-consed prefix ids (`(parent id, value) ↦ id`), so equal ids mean equal environments and a
  lookup is O(1). With the hybrid this key is as fast as keying by only the entries the term can
  see (measured: fueled-chain 0.02 s, beta/let-ladder 0.03, app-lam 0.05, magma-list-pair-n21 13.5,
  reachability 7.9), and it is exact.

## Prototype results (con-ron branch `proto-env`, commit ff530cf, local)

All 856 arena inputs up to 20 MB: **no verdict change** against stock con-ron; total time
1944 → 1925 s; worst slowdown about 5 % (`proj-applied-struct`, `unfold-before-literal`).

| input (jobs=1, user+sys s) | con-leche | con-ron | con-ron + env |
|---|---|---|---|
| perf/beta-ladder | 0.32 | 1.48 | 0.05 |
| perf/let-ladder | 0.17 | 0.57 | 0.04 |
| perf/app-lam | 2.5 | 6.88 | 0.06 |
| perf/magma-list-pair-n21 | 22.2 | 18.1 | 13.5 |
| reachability | 14.6 | 9.2 | 7.9 |

**v2, the twin's exact algorithm** (`proto-env` 630f741; Lean twin `inferEnvA` in the con-ron
fork, branch `env-subst`): per-call cache keyed by (term, depth, env id) with a fresh id per push;
terms whose open part is at most 128 deep are substituted and inferred through the knot (an
open-node *count* criterion was either slow on fueled-chain or quadratic on app-lam). All 857
inputs: no verdict change, nothing slower than stock con-ron by more than 10 % + 0.05 s, total
1939 → 1923 s; beta-ladder 1.34 → 0.03, let-ladder 0.56 → 0.02, app-lam 6.46 → 0.03,
fueled-chain 0.03.

With it, con-ron is at or ahead of con-leche on every arena input except
`perf/gf3-matrix-product` (3.40 vs 2.97 s) and `e2e/whnf_core_loop` (both time out).

## What is left after the port

Scaling con-panqueque's current times by the prototype's speedup, 51 inputs would still be slower
than con-leche. On all of them con-ron + env is already faster than con-leche, so the remainder is
the Pancake constant factor (about 2.3× con-ron), plus:

* **Small inputs** (0.11 vs 0.03 s): pin loading is about 10 ms; the rest is the pin certificate
  check, the same algorithm as con-leche's.
* **gf3-matrix-product**: `bigMul` is 67 % of the time. Pancake has no high-half multiply, so each
  limb product is four 32×32 multiplies plus carries; con-ron uses one 128-bit multiply. Parity
  likely needs a long-multiply primitive in flapjack's Pancake (CakeML's word language has
  `LongMul`).

## What has to hold (proof plan)

1. **Expr level** (con-leche's mirror style) — **done** (`scratch/EnvInfer.lean`, axioms
   `propext`, `Classical.choice`, `Quot.sound`):
   * `inferEnv_sound`: `inferEnv (pureFns F) env d t vs = ok T` implies
     `∃ G, inferTypeCore G d (t.instantiateList vs) = ok T`;
   * `betaEnv_sound`: whatever the continuation `betaEnv t vs pend` head-normalizes to (some fuel),
     `mkAppN (t.instantiateList vs) pend` does too (`WR`, lifted through applications by the spec's
     app clause).
2. **Cache invariant**: an entry `(t, d, id) ↦ T` means `∃ G, inferTypeCore G d
   (t.instantiateList (envOf id)) = ok T`; `envOf` is injective on the id table. The cache can be
   **local to one top-level call** (emptied at each `infer_let` / λ-leaf entry) at no measured cost
   (fueled-chain 0.03 s, beta-ladder 0.04, app-lam 0.05, reachability 8.0), so the checker state and
   its invariant (`CheckOK`) do not change: the cache's invariant lives in the new walk's own
   triple.
3. **Twin** (con-ron `Arena/Core.lean`): `inferEnv`, `betaEnv`; bridge to (1) through `denoteE`.
4. **Rust + Aeneas + Refine2** in the con-ron fork.
5. **con-panqueque**: Pancake code for both, T-level specs, re-proved infer/whnf arms; full build,
   axioms, fixtures, perf.
