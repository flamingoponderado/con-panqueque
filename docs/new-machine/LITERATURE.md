# Literature and prior-art survey: fast, provable checking of Lean 4 kernel terms

Survey date: 2026-12-23. Clones used for reading are under `scratchpad/lazy/lit/`
(`leap`, `AITP`, `hyperlean`, `Diesis`, `nano-lean`, `sokonanoda`, `nanoda_lib`, `lean4lean`).

Evidence labels used throughout:

- **[V]** verified today from a primary source (URL or file given).
- **[M]** from memory of the paper/source; not re-fetched today. Treat details as to-be-confirmed.
- **[I]** my own inference or estimate.

---

## 0. Two findings that change the premise

### 0.1 leap is no longer the fastest checker; the target is ~130 G instructions, not ~475 G

[V] Arena front page, https://arena.lean-lang.org/ (read 2026-12-23). Time is instructions / 6.0 G per second, summed over all threads.

| checker | Mathlib virtual time | approx. instructions | peak mem | threads | notes |
|---|---:|---:|---:|---|---|
| lean-meat (fork of bee-lean) | 22.0 s | 132 G [V, its BENCHMARKS.md] | 10.4 GB | 1 | |
| bee-lean | 22.6 s | 135 G [V, its README] | 9.3 GB | 1 | closures over file nodes, "pair programs" |
| diesis (C#) | 24.7 s | 148 G | 6.0 GB | 8 | interned values + closures |
| lojok (Mojo) | 29.9 s | ~180 G [I] | 10.3 GB | ? | NbE + fallback engine |
| aitp | 39.6 s | 238 G [V, its README] | 0.8 GB | 8 | hash-consed lazy delta + UF |
| hyperlean | 43.7 s | 262 G | 3.5 GB | 1 | NbE, 16-byte SoA values, UF, derived rules |
| slean | 54.3 s | ~326 G [I] | 3.5 GB | 4 | NbE after nano-lean |
| nano-lean | 55.4 s | ~332 G [I] | 5.7 GB | n | NbE over hash-consed terms |
| rpylean | 61.8 s | 371 G | 2.0 GB | | |
| gruszka | 68.4 s | 411 G | 1.9 GB | 4 | NbE, binary input |
| sokonanoda | 74.9 s | ~450 G [I] | 4.2 GB | | nanoda + closure-based conversion |
| **leap-kernel** | **79.1 s** | ~475 G [I] | 3.3 GB | 4 | fastest *verified* |
| con-ron | 9.72 min | ~3500 G [I] | 4.4 GB | | verified |
| con-agua | 11.2 min | | 10.4 GB | | verified |
| con-leche | 17.2 min | ~6200 G [I] | 5.2 GB | | verified |
| official C++ | 20.2 min | ~7300 G [I] | 5.7 GB | 1 | |

Consequences:

- Every checker under 80 s is closure/NbE-based. Every checker above 9 min is substitution-based. The architectural gap is 15-50x and no amount of tuning of an eager-instantiate design closes it.
- "Match leap" means ~475 G. "Be the fastest" means ~130 G on one thread with ~9-10 GB. "Fastest verified" currently only requires beating 475 G.
- Parallelism does not help the arena metric (instructions are summed); AITP measured the same instruction count at 1/2/4/8 workers, and +9-13 % when each worker has a smaller retention window [V, `lit/AITP/profiling/2026-12-22-hyperlean-vs-aitp.md`].
- The official kernel's row is the scale of what our current design class costs.

### 0.2 leap is now itself formally verified, and its repo contains a design contract worth reading in full

[V] `lit/leap/kernel/README.md`, `lit/leap/kernel/verification/README.md`, `lit/leap/lab/ideas/kernel-soundness/kernel-contract.md`.

- Proof chain: Rust source -> (Charon + Aeneas) -> extracted Lean -> refinement -> typing rules (metalean) -> set model. Zero `sorry`. The export reader used on the arena is outside the proof.
- leap's notes explicitly contrast this with the con-leche lineage ("prove directly that accepted declarations have a set-theoretic model, bypassing an abstract typing judgment").
- `kernel-contract.md` is the single most useful document found: it states, per cache table, the physical key, the invariant, and which hits are admissible; lists 12 checks with "removable / removed / still needed"; and gives measured instruction costs for them (baseline 595 G total at the time; body-type checks in lambda conversion + eta were 48 G; iota/quotient major fitting 7 G; round-trip WHNF recheck 5 G).
- It records a warning directly relevant to a model-based proof: "if the submitted major of a recursor checks at `I ps is` and evaluating it gives constructor k, the handle supplies `major == k : I ps is` ... A set model in which all proofs have the same denotation cannot recover it." That is, iota on Prop-valued families (and K) needs a syntactic/definitional fact, not only equal denotations. This is the place where a purely semantic invariant is weakest; we already face this in the existing proof, but it deserves an explicit design decision for the value machine.

### 0.3 Licence caveat (needs a user decision)

[V] `bee-lean` and `lean-meat` (the two fastest) are under "MIT + NO CLAUDE License (MITNC-1.0)". It reserves all rights against Anthropic and its automated systems; clause 2(c) says it does not restrict independent third-party licensees using "their own chosen tools". I read their READMEs and benchmark files before seeing the licence, then deleted both clones and did not read their source. Everything below about bee-lean comes from its README / arena page only. Whether to study that source further is the user's call. hyperlean has no LICENSE file at all (docs read, no code copied). AITP, Diesis, sokonanoda, leap are Apache-2.0; nano-lean MIT.

---

## 1. What the fast checkers actually do (item 7), with measured ablations

### 1.1 leap-kernel
[V] `lit/leap/kernel/src/nbe.rs` header and doc comments; `kernel-contract.md`.

- Values: closures over environments, neutrals = head + contiguous n-ary spine (`Spine{start,len}` into one array), sorts, literals. Beta = environment push. Definitions stay folded in a neutral head until conversion or a recursor needs them (lazy delta). Reduction results are memoised in slots on the value itself (`Slot.whnf_or_domain`, `Slot.red`, with distinct `NONE`/`STUCK`).
- Context-independent variables: "a bound variable entering scope is a de Bruijn *level* together with its type, so a value's meaning never depends on the context it is used in. This lets every cache live for a whole Store, across many declarations."
- Environments: cons nodes plus dense 64-bit masked frames and sparse pruned frames; a universe substitution id is a field of the environment node (levels are never instantiated into terms); `(env, mask) -> pruned env` cached inline plus an 8 KiB direct-mapped overflow cache.
- Memo keys: eval by (support-pruned env, expr); constants by (universe substitution, const expr); infer by (compacted env, term) with a scope stamp; conv verdicts by ordered value pair, split eager/lazy; `incongruent` for structural mismatches.
- Signatures per constant: bit i of `argument_props` when argument i is a proof (skipped in same-head comparison), bit i of `absent` when the definition's body and type never mention argument i.
- Search: `same_head` congruence with a 2048-step probe budget per outer argument before unfolding; hint-directed delta (`(u8,u32)` rank); `reduces_first`; `check_value` checks a lambda against a known Pi in lockstep instead of inferring then converting.
- Rollback: speculative trials with arena checkpoint/rollback.
- Known weakness [V, CHANGELOG]: "When comparing two applications of the same function, Leap can unfold the function body and repeat work for every copy of an argument."
- Build: PGO trained on an `Init.Prelude` export.

### 1.2 hyperlean (262 G; best documented)
[V] `lit/hyperlean/OPTIMIZATIONS.md`, `ACKNOWLEDGMENTS.md`; ablations in `lit/AITP/profiling/2026-12-22-hyperlean-vs-aitp.md`.

Ablation table (G instructions, one mechanism off at a time):

| | init | std | cedar | con-leche |
|---|---:|---:|---:|---:|
| hyperlean | 13.03 | 24.28 | 33.96 | 28.06 |
| no environment-agreement hit (exact env only) | 16.46 | 32.16 | 41.92 | 39.57 |
| no closure trimming | 16.54 | 28.96 | 39.46 | 33.00 |
| no derived rules | 16.02 | 28.14 | 38.72 | 34.25 |
| unused arguments evaluated and kept | 14.20 | 26.84 | 37.35 | 31.04 |
| no structural pre-comparison | 13.22 | 24.55 | 34.10 | 28.06 |
| no quick non-proof test | 13.20 | 24.55 | 34.37 | 28.32 |
| iota through the rule RHS | 13.14 | 24.49 | 34.32 | 28.43 |
| no unions from reductions | 13.06 | 24.40 | 34.01 | 28.55 |

Other measured items:
- 16-byte packed input `Node`, 16-byte value record + parallel 16-byte memo record (whnf, core, type, unfold).
- Exact 64-bit free-variable mask per node computed by the parser; `trimmed(env, mask)`; environment "agreement" window: last environment seen per node, hit if it agrees on the mask.
- Bounded retention across declarations: flush all tables past 1.55 M entries; choosing the flush point below the tables' grow threshold was worth -15.5 % on init. More retention buys ~11 % at 2x RSS (AITP).
- Hash-cons tables store the hash (8-byte `(tag,val)` slots) so growth never rehashes (Filliatre-Conchon trick).
- 1-byte `head_class` per constant for WHNF dispatch; 1-byte `sort_class` for static "is this a proof / a Prop" answers.
- Union-find over values with path halving: unions for whnf results, unfold results, and positive defeq; `def_eq` compares roots first; negative verdicts stamped with a declaration epoch. Excluding lambdas from the UF cost +3.0 %.
- "Derived rules": after 32 unfolds of `(name, levels)`, run the definition on fresh locals, split on recursor majors, compile to <=16-byte template ops with self tail calls. Worth 2.7 % on Mathlib, 5.6 % on cslib, ~18 % on init/con-leche. A version that let rules jump into recursors during lazy-delta conversion caused an 8x blowup on `bv-lrat`.
- Pi-telescope fusion (consume consecutive Pi binders against a spine without intermediate closures); stop spine unwinding at shared partial applications (`uses >= 2`) so they are inferred once.
- Parser: `app` ~80 %, `lam` ~10 %, `forallE` ~6 % of NDJSON lines; dedicated fast path, SWAR decimal parsing; 81-86 MB/s.
- Negative results worth not repeating: dropping intermediate WHNF aliases (+76 %); trim memo tables (AITP: slower); head-class byte inside AITP's literal path (slower); tables growing mid-cycle.

### 1.3 AITP (238 G, 0.8 GB)
[V] `lit/AITP/profiling/*.md`.

- Hash-consed lazy-delta checker over a compact paged arena; copying-GC evaluator (`fast_eval`) only for closed `decide`/numeric terms.
- Union-find over values (4 bytes/value): -12.4 % on con-leche, +0.2 % on init. "Equal hits" in the exact-pair memo fell from 5.41 M to 1.93 M because the UF answers them.
- Exact free-variable mask widened to 59 bits; closure capture directly from the mask: capture had been 12 % of con-leche.
- The profile is flat (top site 2.2 %): the remaining gap between checkers is the *number of events* (eval misses, type misses), not cost per event. Cost per event is ~230-320 instructions per eval miss, ~60-90 per new environment row, ~120-150 per application lookup.
- Derived-rule port was first **unsound**: rule parameters were typed `Prop`, so proof irrelevance and K fired on them. Fix: parameters get a type about which nothing can be inferred. Also: native Nat ops must stay folded inside rules.
- "Outside conversion the two engines cost the same, although hyperlean checks on syntax and aitp on values."

### 1.4 bee-lean / lean-meat (135 G / 132 G) - README-level only (see 0.3)
[V] arena pages https://arena.lean-lang.org/checker/bee-lean/ and /lean-meat/.

- "Terms are not evaluated to values first. Types are kept as file nodes with an environment, so stating a type builds nothing."
- Three tiers: (a) when the same two declared-type nodes meet a second time they are compared once symbolically and the result is kept as a short program that later checks run; (b) a walk that compares closures under binders side by side without building them; (c) the general conversion checker. Tiers (a) and (b) "may say equal or pass the question on, never different".
- 32-byte record per expression with precomputed facts; common line shapes read by byte-exact templates.
- An audit build re-asks every shortcut "equal" to plain rules (66 M questions on Mathlib, no contradiction).
- lean-meat adds: length-aware hash for equality-question cache, short substitution keys, cached digests of Nat literals.
- Memory 9.5 GB, wall 146 s on one thread: it trades memory and wall time for instructions.

### 1.5 Others
- gruszka [V, arena page]: "Unread arguments are never evaluated, proof arguments are not compared once earlier arguments agree, and casesOn reduces only its major premise"; facts stamped with the producing declaration so nothing flows backward; proof blocks stay as bytes until their theorem is checked; within one heavy declaration a whnf call can release values; closed computations past 2^26 values run on a call-by-need machine.
- slean [V, arena page]: 32-bit support mask per node; worker-local arenas; sessions sized to L3, reset before any declaration that names a later constant.
- diesis [V, `lit/Diesis/docs/optimization-patterns.md`]: negative screens: typing source terms in place and reusing "generalised conversions" by abstracting arguments both lost badly ("Open terms at different binder depths often had different identities"). Rule: "Count repeats after existing caches and with every context dependency. A frequent syntax node can still be a first visit for the checker."
- nano-lean README: ~710-750 G at the time; binary export format `blean`.
- Official kernel / nanoda / lean4lean [M]: eager `instantiate`, `whnf_core` + lazy delta with reducibility heights, per-declaration `infer` (two modes), `whnf_core`, `whnf` caches, `EquivManager` (union-find over expression pointers used by `is_def_eq`), a failure cache for same-head argument comparison, GMP Nat, cached `Expr` data (hash, loose-bvar range, flags). lean4lean (Carneiro, arXiv:2403.14064) [V via leap notes]: verifies against a typing judgment; unique typing and definitional inversion were left as conjectures, since proved in metalean via "Definitional Inversion, without Normalisation" (arXiv:2607.13662 [V]).

---

## 2. Classical literature (items 1-6, 8)

### 2.1 Conversion by evaluation
- **Gregoire & Leroy, "A compiled implementation of strong reduction" (ICFP 2002)** [M]: compile terms to a ZAM-like bytecode; strong normal forms by evaluating to weak values with "accumulators" for free variables and reading back. Reported order-of-magnitude speedups over Coq's lazy machine on computation-heavy proofs. Cost removed: interpretive overhead of reduction. Pitfall: readback under binders is not shared; no lazy delta so it is bad for ordinary conversion problems that are solved by *not* computing. Proof: the compiler+VM is a second semantics to verify. Evidence from 1.2: on Mathlib the equivalent (derived rules) is worth ~3 %. Verdict: not for the first version.
- **Boespflug, "Conversion by evaluation" (PADL 2010)** [V as cited by hyperlean]: minimise closures, uncurried application. Usable as "telescope fusion".
- **Rocq `kernel/cClosure.ml`** [V for the type names from `cClosure.mli`: `FFlex`, `FCLOS of constr * usubs`, `FLIFT`, `FIrrelevant`, `FLOCKED`, `Zupdate`, `Zshift`, `type usubs = subs_content subs UVars.puniverses`, "Global and local constant cache"; the rest [M]]: Krivine-style lazy machine on mutable `fconstr` nodes; `FCLOS(t, (subst, univ instance))` delays both term substitution and universe-instance substitution; `Zupdate` gives call-by-need sharing; `clos_tab` caches unfolded bodies. `reduction.ml`: compare stacks, on `FFlex` vs `FFlex` use `Conv_oracle.oracle_order` (user `Strategy` levels) to pick which side to unfold; same constant: try arguments first. What to take: the pair (substitution, level instance) as one closure component - exactly leap's `EnvNode.subst`.
- **Courant & Leroy, "A Lazy, Concurrent Convertibility Checker" (POPL 2026, arXiv:2510.18418)** [V, text extracted to `lit/pdf/courant-leroy.txt`]: lazy shared thunks + fair interleaving of the alternatives (compare arguments vs unfold) so that an easy proof is always found with cost bounded in terms of the smallest convertibility proof; distinct head constructors reject without computing. Documents pathologies of Rocq's heuristics (right-to-left argument order; O(n^2.8) where O(n) expected; once unfolded, stays unfolded). **Partial correctness mechanised in Rocq, about 10,000 lines**, for an untyped calculus with constants, constructors and matching - the best available cost estimate for a soundness-only proof of a lazy conversion machine. hyperlean uses its constructor-mismatch rejection and right-to-left *syntactic* pre-comparison. The bounded probe budget (leap: 2048 steps per argument; smalltt: one speculative attempt) is the cheap deterministic approximation of the fair interleaving.
- **Matita** (Asperti, Ricciotti, Sacerdoti Coen, Tassi, "A compact kernel for the calculus of inductive constructions", 2009) [M]: a generic environment machine parametrised by reduction strategy (call-by-name/need/value for stack items and environment items), with "heights" of constants to pick the unfolding order - the origin of Lean's definitional heights. Useful as a proof-structuring idea: one machine, strategy as a parameter that does not affect soundness.
- **Agda fast reduce** (`Agda.TypeChecking.Reduce.Fast`) [M]: call-by-need abstract machine with compiled clauses, used for closed-ish computation only; conversion is type-directed elsewhere.
- **Dedukti / Kontroli** (Farber, CPP 2022, arXiv:2102.08766 [V abstract]): Kontroli is faster than Dedukti on all five datasets and gets up to 6.6x on 8 threads for the checking phase; design [M]: parse sequentially, share the immutable signature via reference counting, check each command on a thread pool; terms use shared pointers so pointer equality short-cuts conversion.

### 2.2 NbE practice
- **smalltt** (Kovacs) [V second-hand via `lit/leap/lab/refs/smalltt.md`, which quotes the README]: no substitution anywhere; glued evaluation (`VUnfold head spine ~value`: keep the folded application and a lazy unfolding); bounded speculation in conversion (rigid / flex / full modes, backtrack at most once); "no pervasive hash-consing, on the argument that it does not prevent the size explosions that come from beta-reduction"; laziness only for definitions and top-level spines. Church numeral conversion at 10 M in 0.71 s vs 61 s in Lean.
  - Note the disagreement with the arena: all the fast Lean checkers *do* hash-cons values, because Mathlib's proof DAGs are heavily shared and memo tables need identities. smalltt's inputs are trees written by people.
  - Glued evaluation in a first-order setting = a neutral with a `red` slot (leap) or a UF link from the folded application to its unfolding (hyperlean). No thunks needed.
- **Levels vs indices** [M, standard]: values use levels (weakening is free), terms use indices. leap strengthens this by attaching the type to the level so a variable is context-independent.
- **Eta / proof irrelevance in untyped conversion**: Lean compares lambda against non-lambda by eta-expanding, tries proof irrelevance by inferring the type of one side, structure eta when one side is a constructor application, unit-like eta by type [M]. Rocq's SProp (Gilbert, Cockx, Sozeau, Tabareau, "Definitional proof-irrelevance without K", POPL 2019 [M]) marks relevance on binders so conversion never infers types - the analogue for us is a precomputed per-constant "argument i is a proof" mask and a 1-byte sort class (1.1, 1.2), which answer most irrelevance questions without inference.

### 2.3 Sharing
- **Filliatre & Conchon, "Type-safe modular hash-consing" (2006)** [V as cited]: store the hash in the table slot; unique tags as keys for memo tables.
- **Maziarz et al., "Hashing modulo alpha-equivalence" (PLDI 2021)** [M]: O(n log^2 n) compositional alpha-invariant hashes of all subterms of a term with named binders. Not needed: de Bruijn terms are already alpha-canonical, and context-independent variables give open values canonical identities.
- **Optimal reduction / interaction nets (Lamping, HVM)** [M]: no evidence of use in any competitive proof checker; bookkeeping overhead and no story for lazy delta or eta. Skip.

### 2.4 Verified checkers and proof-cost evidence (item 8)
- **leap** [V]: see 0.2. Invariant: a representation judgment `Rep(W, v, r)` (value v represents core expression r in demand world W) plus a per-table cache contract; proofs by induction on finite successful executions ("a hit consumes an earlier store theorem"); no termination, no completeness, no normalisation, no Church-Rosser. It needed heavy syntactic metatheory (unique typing, definitional inversion, weak-head subject reduction) because the target is a typing judgment.
- **MetaCoq/MetaRocq, "Coq Coq Correct!" (POPL 2020)** [M; relationship to Courant-Leroy V]: verified conversion with a stack machine and fixed unfolding strategy; termination proved assuming strong normalisation as an axiom; soundness part is comparatively small, completeness and termination dominate.
- **Abel-Ohman-Vezzosi (POPL 2018), Wieczorek-Biernacki (CPP 2018), Adjedj et al. "Martin-Lof a la Coq" (CPP 2024)** [M]: full decidability of conversion via Kripke logical relations: tens of thousands of lines for small MLTT fragments. All of that cost is for completeness/termination. Not our problem.
- **Candle (Abrahamsson, Myreen, Kumar, Sewell, ITP 2022)** [M]: HOL Light kernel in CakeML proved sound w.r.t. set-theoretic semantics of HOL and compiled by the verified compiler; the invariant is "every value of type `thm` is a true sequent in the model", closest in spirit to ours.
- **Model-based soundness of a conversion algorithm** [I]: with a set model, the obligations are (1) each reduction rule preserves denotation, (2) each cache row is a true equation of denotations, (3) each value denotes its term under the environment's valuation. Equality of denotations is reflexive, symmetric, transitive and congruent for free, with no typing side conditions. This is exactly why union-find / congruence caches are *cheaper* to justify in our setting than in leap's (whose contract spends pages on "strong vs common-type-only" equalities, retyping, and domain alignment). The exception is 0.2's iota/K remark.

---

## 3. Ranked techniques

Proof difficulty is for a rule-by-rule proof against a set model. Benefit numbers cite section 1.

| # | Technique | Expected benefit | Cost in a flat first-order language | Proof difficulty | Interactions |
|---|---|---|---|---|---|
| 1 | **Environment machine instead of substitution**: value = (file node, env id); beta = push; universe instance is a field of the env; never build instantiated terms or levels | The 15-50x class gap (table 0.1). Removes exactly our three hot spots: hash-consing of substituted terms, eager substitution, level instantiation | Medium-high: values array, env array, spine array, explicit stacks for eval/whnf/conv | Medium. One invariant: `[[v]] rho = [[t]] (rho . sigma_env)`. Substitution lemma is used once, in the proof, not at run time | Prerequisite for everything else |
| 2 | **Exact free-variable mask per node (64-bit, computed at ingest) + env trimming + memo key (trimmed env, node)** | hyperlean: no trimming +18-27 %; exact-env-only hits +26-41 %; AITP: capture was 12 % before masks | Low: one u64 per node; trimmed frames as contiguous arrays; overflow path for >64 | Low-medium: "denotation depends only on masked positions" (leap's support lemma; purely semantic for us) | Makes caches hit; needs 1 |
| 3 | **Context-independent variables + cross-declaration retention of all tables, bounded by a flush threshold** | leap's main trick; hyperlean retention sizing -15.5 %; AITP ~-11 % for 2x RSS | Low: variable = (level, type value); global generation counter; flush = reset bump pointers | Low: facts are true in every extension of the environment (model grows monotonically); flush is always sound | Needs hash-consed values; decides memory budget |
| 4 | **Hash-consed values with memo slots on the value** (whnf, unfolding, type) in 16-byte records; stored-hash tables | Identity = memo key; flat profile says event count matters, so every hit counts | Medium: open addressing with stored hash, no rehash on growth | Low: interning is "equal ids => equal denotation"; collisions only lose hits | Basis for 5, 6 |
| 5 | **Union-find over values** (unions from whnf/unfold results and positive conversions; compare roots first; congruence on argument roots) | AITP -12 % con-leche, ~0 % init; hyperlean without lambdas in UF +3 % | Low: 4 bytes/value, path halving | **Low for us** (denotational equality is an equivalence). Rollback of speculative unions needs care | Replaces the positive pair cache; negative cache stays heuristic |
| 6 | **Skip-masks per constant**: proof arguments not compared once earlier arguments agree; unread arguments never evaluated; 1-byte head class and sort class | hyperlean: unused args +9-11 % when disabled; leap removes body-type checks worth 48 G of 595 G | Low: bitmasks computed when the constant is admitted | Medium: proof-arg skip needs "domain is Prop given earlier args equal" (leap: `SubstEq.of_proof_or_eq`); absent-arg skip needs an insensitivity lemma. In a model with irrelevant proofs the first is easy | With 9 |
| 7 | **Lazy delta with height hints + same-head "arguments first" under a fixed step budget, then unfold; cheap syntactic pre-compare; O(1) distinct-constructor rejection** | Avoids the classic blowups (Courant-Leroy examples); leap budget 2048 | Low | Low: strategy never affects soundness; budget exhaustion = fall through | Needs rollback or tolerance for garbage from failed probes |
| 8 | **Cheap ingest**: byte-exact templates for `app`/`lam`/`forallE` lines (95 % of lines), SWAR integers, masks and facts computed during parse, no hash-consing of input terms (use exporter ids as identities; duplicates only lose cache hits) | [I] 6.7 GB at even 4 instr/byte is 27 G = 20 % of a 130 G budget; hyperlean 81-86 MB/s | Low-medium | Medium (we already verify a parser; templates need "template match => same parse") | Node layout feeds 2 |
| 9 | **Check, don't infer-then-convert**: lambda against known Pi in lockstep; telescope fusion; stop at shared partial applications; types as (node, env) pairs so stating a type allocates nothing | leap site list; bee-lean's core idea; AITP says syntax vs values is a wash outside conversion | Medium | Low-medium | With 1 |
| 10 | **Remove redundant checks justified by the proof** (re-inference of lambda body types in conversion, major-premise fitting for iota/quot, re-checking generated recursors) | leap: 48 + 7 + 5 G of 595 G | Negative cost | This is where the model-based proof must say precisely what conversion is allowed to assume about its inputs' typing | |
| 11 | **Universe levels**: interned levels; closure (subst id, level id) with a memo; pair memo for `<=`/`=`; identity substitution fast path | Removes level instantiation entirely on the common path | Low | Low: level equality "at all assignments" | Part of 1 |
| 12 | **Native Nat with checked definitions; keep Nat ops folded; iterative succ chains** | Required for acceptance, not speed on Mathlib | Medium (bignum) | Medium (already done in our lineage) | AITP: never let rules unfold Nat ops |
| 13 | **Pair programs / compiled comparisons for recurring type pairs** (bee-lean) | Unknown split; bee-lean is 2x below hyperlean overall | High | High unless run as an untrusted oracle whose "equal" answers are re-derivable; licence issue (0.3) | Defer |
| 14 | **Derived rules / bytecode for hot definitions** (vm_compute-like) | Mathlib 2.7 %; cslib 5.6 %; decide-heavy inputs much more | High (1.3 kLoC in AITP) | High; one port was unsound | Defer |
| 15 | **Parallel checking** (threads over a frozen environment, per-worker stores) | Wall time only; +9-13 % instructions | Depends on host language | Low if workers share only immutable data | Conflicts with 3 (retention per worker) |

---

## 4. Proposed architecture

All of this is [I], assembled from the above.

**Storage (flat arrays, bump-allocated, no GC)**
- `nodes`: one 16-byte record per exported expression (tag, two child ids, small payload) plus a parallel `mask: u64` array (exact loose-bvar set, overflow bit for depth >= 63) and a `facts` byte (closed, has-level-params, is-lambda-chain length, ...). Filled once at ingest; immutable. 110 M nodes = 1.8 GB + 0.9 GB masks.
- `vals`: 16-byte records: kind, head/node, env or spine reference. Parallel `memo`: whnf link, unfold link, type link, UF parent.
- `envs`: (parent, value, level-substitution id) cons rows, plus contiguous trimmed frames keyed by (subst, mask, values).
- `spines`: contiguous argument runs; neutral = (head, start, len).
- Tables: open addressing with stored hashes for val interning, env interning, `eval(env_trimmed, node)`, `infer(env_trimmed, node)`, level closures, level pair verdicts.
- Lifetime: everything above `nodes` is one region with a generation number. Flush when the value count passes a fixed threshold (start at ~1.5 M; tune against the 12 GB budget - bee-lean's 9.5 GB suggests more retention is where its advantage partly comes from). Per-declaration checkpoints for rolling back failed speculation are optional: a simpler first version lets failed probes leave garbage and relies on the flush.

**Invariants (each is one lemma family)**
1. Node: `mask(n)` is a superset of the free indices of `n`.
2. Value: `Den(v)` is defined from the node and env; `Den(mk(n, e)) = [[n]] (Den . e)`.
3. Trim: if `e` and `e'` agree on `mask(n)` then `[[n]] e = [[n]] e'`.
4. Memo slot / UF edge / eval row / pair row: an equation between denotations, true in the model of the current environment and hence of every extension.
5. Infer row: `Den(v) in Den(T)`.
6. Variable: a rigid (level, type) denotes an arbitrary element of its type; all facts are quantified over valuations of the rigids that respect their types.
7. Strategy state (budgets, hints, negative caches, head classes used only to choose order): no invariant.

**Algorithm**
- Check a declaration by `check(node, env, expected type value)`, descending lambdas against Pis in lockstep; `infer` only for applications/constants/projections; arguments checked against the Pi domain as (node, env) pairs.
- Conversion: ids equal -> UF roots equal -> cheap structural pre-compare with small fuel -> proof-irrelevance by sort class -> whnf-core both sides -> lazy delta by height; same head: compare argument roots, skipping proof/absent positions, within a step budget; else unfold the higher side, union the folded value with its unfolding.
- iota: reduce only the major; apply the minor to fields directly rather than instantiating the rule RHS where the recursor shape allows (hyperlean `direct_rec_fields`; worth ~1 %, optional).

**Order of work**: 1+11 -> 2 -> 4 -> 3 -> 7 -> 6 -> 5 -> 9/10 -> 8. Measure event counts (eval misses, type misses, conversions past the memo, unfolds, iota) from the first day: the flat-profile finding says these, not hot loops, are what to drive down. Use deterministic instruction counts, not wall time.

---

## 5. Ideas for going beyond leap (and what "beyond" now has to mean)

All [I] unless marked.

1. **Beating leap's 475 G needs nothing novel**: items 1-7 of section 3 are what hyperlean (262 G) and AITP (238 G) do, and both are documented well enough to reproduce.
2. **Use the model-based proof as a performance advantage.** leap keeps checks and key components because its syntactic contract needs them (scope stamps, strong vs common-type equalities, `congruent_body` ban, site 8). Under a denotational invariant: conversion verdicts need no type or scope in the key; UF with full congruence closure (hash-cons applications on argument *roots*) is sound by construction; transitivity across declarations is free. Expected: more hits than hyperlean's UF, which is limited to what its authors could convince themselves of.
3. **Global closed-term facts.** Nodes with `mask = 0` and no level parameters (or with the identity level substitution) have context-free denotations: their type, whnf and "is a proof" bit can live in arrays indexed by node id for the whole run, never flushed, no hashing at all. Mathlib's exporter-shared proof subterms are mostly of this kind [I, to be measured]. This is the concrete form of "skip re-checking structurally shared proof terms".
4. **Proofs are checked once and never evaluated.** A theorem body only needs `check`; its value is never unfolded. Keep proof subterms as nodes (gruszka: "proof blocks stay as bytes until their theorem is checked"), and never intern values for arguments in proof positions.
5. **Ingest**: template-match the three dominant line shapes, compute masks in the same pass, and avoid any per-node hash table. Verify the fast path by proving it agrees with the existing verified parser on lines it accepts.
6. **Memory for instructions.** bee-lean uses 9.5 GB; we have 12 GB. Larger retention windows and direct-indexed (not hashed) per-node tables are the cheapest instruction savings available.
7. **Deferred**: bytecode/derived rules (3 % on Mathlib, high proof cost, a known unsoundness trap); pair programs (unknown, licence); parallelism (does not reduce instructions; if wall time matters later, fork after ingest so the node arrays are shared copy-on-write and each worker owns its value region).
8. **Courant-Leroy interleaving** as a later replacement for fixed budgets if specific Mathlib declarations blow up; their 10 kLoC Rocq proof is the cost reference.

## 6. Open risks

- iota/K on proofs under a purely semantic invariant (0.2).
- Rigid variables whose type is empty: facts are vacuous there, which is fine for soundness but the lemma statements must quantify correctly (leap's contract mentions "contexts with uninhabited domains").
- Speculation leaving UF unions behind is sound (they are true) but a rollback that frees values must not leave dangling UF parents (AITP had to repair links on rollback).
- Lazy-delta pathologies: leap's own changelog admits timeouts on generated proofs; budgeted probes and "do not jump into recursors during conversion" (hyperlean) are the known mitigations.
- Numbers in column 3 of table 0.1 marked [I] are time x 6 G; the arena's `results.json` has exact counts.
