# L2: the flat twin of the new machine (design, and what is proved)

Layer L2 sits between the proved abstract machine L1 (`ConPanqueque/NM`, `NM.nm_modelS`,
`PROOF-ARCH.md`) and the Pancake program (unverified today: `nm-pancake/src/*.pk`). L2 names
every object by an id and keeps them in arrays; its theorems say that a successful L2 run is an
L1 run on the abstractions. Sections 1–8 are the design; section 9 is what is proved, what it
cost and the revised estimate.

Sources read for the layouts: `nm-pancake/src/00_defs.pk`, `01_tab.pk`, `10_store.pk`,
`11_eval.pk` (in full), `12_red.pk`–`14_cv.pk` (function lists and table writes only);
`PROTOTYPE-SPEC.md` Part C was not re-read for this unit: where the two differ, the Pancake
source is what L2 follows, because it is the program to be proved.

## 1. Decisions

1. **Monad.** L2 computations are `M α := State → Except Err (α × State)`, i.e.
   `StateT State (Except Err)` written out (`L2/Store.lean`). This is the shape of con-ron's
   `AM = StateT AState (Except CheckError)`, which `Spec`/`SpecR` (`T/Spec.lean`) consume as
   `m s = .ok (a, s')`. L2 is NOT written over `AM` itself, for three reasons:
   (a) the Pancake engine has its own level, level-list, instance, name and literal stores
   (`02_lvl.pk`, `T_LV`, `T_LL`, `T_INST`, `T_LINST`, `T_LSINST`), not con-ron's `EStore`, so
   lifting `AM` services would model stores the program does not have;
   (b) `Spec`/`SpecR` are two definitions over `AState` and `AM` that use only
   `m s = .ok (a, s')` (`T/Spec.lean:30-40`, read); a copy at `State`/`Err` is the same text.
   Whether every combinator lemma of `T/Spec.lean`, `T/Call*.lean`, `T/Loop*.lean` is equally
   independent of `AState` was NOT checked (only `spec_mono` was read); if some are not, the
   fallback is the product state below;
   (c) the engine reaches levels only through two operations (`linst`, `lsinst`) and, later,
   level comparison; these are PARAMETERS of the L2 engine with a contract (`AtomOps.OK`,
   `L2/Eval.lean`), so the engine proofs do not depend on which level store implements them.
   If the hybrid driver (L2-PANCAKE-PLAN §3) needs one state for old and new records, the
   product state `AState × State` and the two lifts are mechanical.
2. **Two sub-levels inside L2.** L2a (this unit): a row is a decoded RECORD whose fields are
   ids (`NRec`, `VRec`, `FRec`); spine arguments and frame slots are lists of ids inside the
   row. L2b (later, section 2.3): the packing of a frame into mask word, entries and far list,
   and of a spine into a slice of the argument pool. L2b is a bijection between rows and
   memory images and changes no control flow; it is where `popcount` indexing, `far_cons`'s
   skip pointers and the in-place extension of `sp` are proved. The Pancake proof then has
   `SR`-style conjuncts "memory at `v << 5` decodes to `vals[v]`".
3. **Hash tables are not L2 state.** `internV r` is "the index of the row equal to `r`, else a
   new row" (`findIx` on the row array). The open-addressed table (`T_VT`, `T_FT`: slot =
   `hash32 << 32 | id`, key compared in the row) is a property of Pancake memory proved against
   exactly this function: `ConsModel.probe_correct` (`ConPanqueque/ConsModel.lean`) is that
   statement for the existing cons table, with `rows` = the row list. The twin stays
   executable (`findIx` is linear; a `Std.HashMap` index with a one-line equality to `findIx`
   can be added if fixtures need speed).
4. **Fuel.** Every L2 function that recurses takes a fuel argument and fails with `Err.fuel`
   at zero; the Pancake clock decreases at every call, so a terminating Pancake run is an L2
   run at the clock's value (the existing knot pattern, `T/Knot.lean`). L2's explicit stacks
   (`G_SS`) are below L2: an L2 recursion is a Pancake recursion or a loop over a scratch
   buffer. A simulation theorem has the form "L2 at fuel `k` returns ⇒ L1 returns": where L1
   is structural (`eval`) there is no L1 fuel; where L1 has fuel (`whnfCoreS`, `inferS`,
   `convTS`), the statement is `∃ k', L1 at k' returns the related result`, with `k' = k`
   whenever every L1 recursive call is matched by an L2 call (to be kept true by writing L2
   functions call for call).
5. **Soundness direction only.** `L2 returns r from s` ⇒ `L1 returns abs r`. L2 fails more
   often: `Err.cap` (store full, `nargs > 65535`, later every packed field width), `Err.fuel`,
   `Err.loose`. Nothing is claimed about failures.
6. **Node identity** (L2-PANCAKE-PLAN recommendation 2) is settled as option Z: nodes are
   hash-consed on their row (`NodesOK.nodup`); `absN_inj` is proved from it. The Pancake front
   end has a node hash table (`NHCB`, `50_fe_1node.pk:245`); that it hash-conses EVERY node on
   exactly the row `(tag, a, b, c)` was not checked.

## 2. State

### 2.1 Proved part (`L2/Store.lean`)

| component | Lean | Pancake row | notes |
|---|---|---|---|
| atoms | `Atoms`: `lvl`, `lvls`, `inst`, `name`, `lit` (denotations of ids) with counters `nl`, `nls`, `nin` | level 16 B at `LVB`, lists at `LLIB`/`LLB`, instances 8 B at `INSB`, names (front end), literal blobs | ghost: only `Atoms.Ext` (ids in use keep their denotation) and `Atoms.OK` (instance `0` is the identity) are used |
| nodes | `nodes : Array NEnt`, `NEnt = {row : NRec, mask : Mask, lp : Bool}` | 16 B at `n << 4`: `a b c tag flags rng`; mask `u64` at `n << 3` | `NRec.app f x head`: field `c` is the spine's head node |
| values | `vals : Array VRec`; row `0` is `none` | 32 B at `v << 5`: `a b head vd unf tag flags nargs wcc w`; aux 16 B at `v << 4`: `org ty red` | key fields only; memo columns are section 4 |
| frames | `frames : Array FRec`, `FRec = {inst, slots : List Nat}` (slot `0` = no binding) | at `f << 3`: `inst vd mask far n entries…` | packing: 2.3 |

Not yet in `State` (each arrives with the unit that reads it): the memo columns and tables
(section 4), the pure-function caches (section 5), `vd` (2.4), scalars (`burn`, `G_CHEAP`,
counters), the constant table (`CIB`: kind, flags, type and value nodes, rules) which is
persistent and read-only for the engine.

### 2.2 Abstraction

- `absN a ns n : Expr` by well-founded recursion on the id (a child not below its parent reads
  as junk). `absN_eq`: one unfolding step under `NodesOK.kids`.
- `absV s v : Val`, the same on value ids; a closure row `lam n f` denotes
  `Val.lam ty b (inst f.inst) (f.slots.map absV)` where `absN n = .lam ty b`.
  `absF s f : Frame`. `absV s 0 = dummy`.
- **`NodesOK a ns`: the invariant the ingest must establish** (the ingest itself is a later
  unit): `kids` (children below the parent), `atoms` (level and level-list ids in use),
  `mask` (`e.mask = nmask (absN n)`: the mask word is L1's `nmask`, which follows the
  prototype bit for bit), `lp` (`e.lp = (absN n).hasLevelParam`), `head` (the `c` field of an
  application is a node whose term is the spine's `getAppFn`), `nodup` (hash-consed).
  Not yet in it, needed by later units: `rng`, `NF_OK` (front-door flag), no `fvar` (holds by
  construction of `absN`).
- `State.WF`: `Atoms.OK`, `NodesOK`, row `0`, `RowOK` for every value row (what it refers to
  exists; value ids it reaches, directly or through its frame, are BELOW it: this is what makes
  `absV` well defined and stable), frame slots are value ids, `vnodup`/`fnodup` (hash-consed).
- `State.Le`: atoms grow, the three arrays are extended at the end.
  **`absN_ext`, `absV_le`, `absF_le`: every earlier id keeps its meaning.**
- **Injectivity** (`L2/Inj.lean`): `absN_inj`, `absV_inj`, `absV_eq_iff`: in a well-formed
  store over injective atom stores (`Atoms.Inj`), `absV s i = absV s j ↔ i = j`. This is what
  L1's `==` on values, the identity shortcuts of `conv`, and every table keyed by a value need.
  Frames are injective inside the proof (`frames`), from `fnodup` and the slots' injectivity.

### 2.3 L2b: packing (not started)

- Frame `FRec ↔ (mask u64, entries, far)`: bit `i < 63` of the mask ⇔ `slots[i] ≠ 0`; entries
  = the non-zero slots among the first 63, by increasing index (`fr_lookup` counts the mask
  bits below `i`); bit 63 ⇔ the far list is not empty; far list = `slots[63..]` as hash-consed
  cons cells with length and skip pointer (`far_cons`, `far_lookup`). Canonical because L1
  frames are (no trailing `dummy`; `trimGoI` produces this form).
- `fr_make_slow`, `fr_make_c` (`push` = 0/1/2), `fr_make_n`, `fr_build`: each is `internF` of
  a list expression (`trimGoI m 0 slots`, `trimGoI m 0 (v :: slots)`, …). The shortcut of
  `fr_for` (same mask and instance ⇒ the same frame id) needs "a frame trimmed by a mask equal
  to its own mask is itself" and `fnodup`.
- Spine `VRec.app h args ↔ (head, off, nargs)` with `sp[off..off+nargs) = args`; `mk_app`
  extends in place when the old spine ends the pool: invisible in L2a because rows hold lists.
- Lemmas: `popcount` by the clear-lowest-bit loop (no `bv_decide`: an induction on the number
  of set bits), `Mask.keep` on words = `Nat.testBit` (L1's `Mask` is already `low : Nat`,
  `ovf : Bool`).

### 2.4 `vd`

`vd(v)` (value row field; frame field; far cell field) = L1's `Val.vd` (`NM/Canon.lean`): the
largest variable level + 1. L2 invariant: `vals[v].vd = (absV s v).vd`, computed at interning
from the children's fields. Used by `fresh` (the next level), by `substm` (`vd(v) ≤ lmin` ⇒
unchanged: needs "`substVs σ v = v` when no level of `σ` is below `vd v`", the lemma PROOF-ARCH
17.1 names and L1 does not state) and by depth checks. Unit U3.

## 3. Simulation statements

For an L1 function `f : X → Option Y` and its twin `f2 : X₂ → M Y₂`:

```
s.WF → valid inputs in s → f2 x₂ s = .ok (y₂, s') →
  s.Le s' ∧ s'.WF ∧ valid y₂ in s' ∧ f (abs s x₂) = some (abs s' y₂)
```

Inputs are abstracted in `s`, outputs in `s'`; `absV_le` moves facts forward. Proved instance:
`eval_sim` (section 9). For the stateful machine (`NM/S`, monad `M St`), the statement adds a
table relation `TRel s t` (section 4):

```
s.WF → TRel s t → f2 x₂ s = .ok (y₂, s') →
  ∃ t', fS (abs s x₂) t = .ok (abs s' y₂) t' ∧ s.Le s' ∧ s'.WF ∧ TRel s' t'
```

and `out` (probe budget exhausted) maps to `out`. The final theorem is
`checkRecord2 … s = .ok true s' → ∃ k t', checkRecordS P env k … t = … t'` followed by the
existing `checkRecordS_sound`.

## 4. Tables that are L1 state, and `Policy`

| L1 table (`NM/S/State.lean`) | L2 | relation |
|---|---|---|
| `wcc`, `w` | value columns `wcc`, `w` (u32 at `v << 5 + 24/28`) | column of `v` is `r ≠ 0` ⇒ `(absV v, absV r) ∈ t.wcc` |
| `red` | aux column `red` | same |
| `tyio`, `tyf` on values | aux column `ty` + flag `VF_FULL` | `tyf` holds `TVal × Pend`: the encoding of the `lamTy` case (`V_LAMTY`) is part of U5 |
| `tyf` on thunks/closures | `T_TYT`: `(frame << 32 | node) ↦ (type << 1) | full` | key ↦ the thunk VALUE `thunk (absN n) (absF f)`; needs frame injectivity (PROOF-ARCH 21.4 item 4) |
| `pos`, `neg` | `T_POS`, `T_NEG`, pair numbers (`PDB`), `T_PX` | unordered pair of ids ↦ pair of values; typed entries carry the type id |
| `prf` | flags `VF_PRF`, `VF_PRFT`, class bits | |
| `chk` | `T_CHKM` | |
| `org` | aux column `org` (u64 key `frame << 32 | node`) | first origin wins in both |
| in-progress guard `sip` | `T_GUARD` | no claim (21.2) |
| `burn` | `G_FUEL` | equal |

`TRel s t`: the L2 tables, read through `absV`/`absF`/`absN`, ARE the L1 tables `t` (equality
of the lookup functions, not inclusion). Inclusion is not enough: on an L2 miss where L1 hits,
L1 returns the stored value and L2 recomputes, and for a table whose content is not a function
of its key the two may differ, so the simulation would lose "same control flow".

**Policy.** L1's machine is parameterised by a `Policy : St → St` with `St.Sub (P st) st`,
applied at every write; every theorem holds for every policy (PROOF-ARCH 16.4). How L2's
eviction maps to it:

- Inside a record the Pancake engine never drops an entry of a control-steering table: tables
  grow (`tab_grow`) and the run stops with `E_CAP` when an area is exhausted (checked in
  `01_tab.pk`, `10_store.pk`). So the simulation runs L1 with the IDENTITY policy inside a
  record. (The direct-mapped caches `LCB`, `FRCB` do overwrite; they are pure-function caches,
  section 5, and are not L1 state.)
- `region_reset` is called from `nm_boundary` only (record boundary, when the region is
  large; `14_cv.pk:529`). It empties every region table and resets the stores, so all value
  and frame ids die with the tables that mention them. On the L1 side this is the step
  `t ↦ init`, which is sound (`St.Inv.weaken`, `init_inv`) but which `Core.Run`/`nmCoreS` must
  admit between records: L2-PANCAKE-PLAN §1.3 "Flush" (`Run' := Run from st ∨ Run from init`).
  Not done; a few lines of L1.
- A `Policy` that mirrors a size-dependent L2 choice cannot be exhibited as a function of the
  L1 state (PROOF-ARCH 21.4 item 3 makes the same observation for `ev`); it is not needed,
  by the two points above. If a later Pancake version evicts inside a record, the eviction
  must be made an L1-visible step (a policy chosen by an oracle sequence), not a new proof.

Insertion semantics to fix before U4: L1's association lists are "first entry wins";
`tab_put` on a key that is present OVERWRITES the value (`01_tab.pk:60`). They agree where the
Pancake code only puts after a miss. Where it puts on a present key (`T_TYT`: an entry
upgraded from cheap to full, `13_tc.pk:498/552`), L1 must model the upgrade (the `tyio`/`tyf`
split does for values; to be checked for `tyt`). Columns written once (`org`: only when `0`)
are first-wins on both sides.

## 5. Tables that memoise a pure function (no L1 counterpart)

`T_VT`, `T_FT`, `T_FAR` (interning: section 1.3), `LCB` (leaf cache: `(inst, node) ↦ value`),
`CVB` (constant without levels ↦ value), `T_EV` (`(frame, node) ↦ value` of a strict
application), `FRCB` (`fr_make_c` cache), `T_LINST`, `T_LSINST`, `T_LVEQ`, `T_SUB` (per-call
memo of `substm`), `T_LSO`.

Invariant per cache `C` of a function `f2`: "an entry `k ↦ r` of `C` in state `s` satisfies:
`f2 k` run from any `s₁ ≥ s` returns `r` without changing `absV`/`absF` of old ids", in the
form that is closed under `State.Le`: **`entry k ↦ r` ⇒ `f (abs k) = some (abs r)`** (the L1
function, on abstractions). With injectivity this determines `r`: a hit returns the id the
recomputation would return. So the cached function has the same `…_sim` theorem as the
uncached one, and L2 can be defined WITH the caches as state (`ev : List (Nat × Nat × Nat)`
or an array column) and one more conjunct of `State.WF`. `eval` of this unit is written
without `lc`/`cval`/`ev`; adding them is unit U2 (the invariant above, about 150 lines by the
measured rate, because `eval_sim` already gives the right-hand side). Flush empties them.

## 6. L2-only refinements identified in PROOF-ARCH §21.4

| item | what L2 does | lemma needed | where |
|---|---|---|---|
| 3 `ev` hit records the top origin only | at an `ev` hit only the top `org` entry is written | the L1 knots (`inferPS`, `checkS`, `convTS`, `whnfCoreS`) taken with the origin hook `rc` as a parameter (8 call sites) and `RecFnS` for the hook "write a sublist of `orgsOf`"; then L2's hook is an instance. Completeness only ("first origin wins"). | L1 change + U4 |
| 4 `ORGTY` key | `tyt[(frame, node)]` read by the origin's key | frame injectivity: `absF s f = absF s f' → f = f'` (inside `absV_inj`; to be exported as `absF_inj`) | U5 |
| 5 `SPTEL` telescope walk | domain evaluated under the untrimmed frame | `FV(e) ⊆ FV(e') → eval e (trimFor e' fr) = eval e fr` as L1 values; needs `trimFor e (trimFor e' fr) = trimFor e fr`, i.e. `nmask e ⊆ nmask e'` bitwise when the loose indices are included, INCLUDING the overflow bit (unchecked; if false at overflow, a second L1 function `spineTelS` with the same soundness proof) | L1 lemma, before U5 |
| 6 PO-35 node walk of inference | types nodes, L1 types values | simulation relation at this point is "type ids whose values have equal readbacks", not equal ids; so the L2 function refines an L1 function only up to `rb` and its verdict feeds `conv`, whose L1 soundness is stated on readbacks: prove this function's soundness against the L1 ROW (`InferRow` via `TyRowS`), not against the L1 function | U5, the one place where L2 needs L1's rows and not only L1's functions |
| 8 σ without unused entries | omits `(l0, a)` when the body does not mention the variable | `substVs` unchanged by removing an entry whose level does not occur in the value (induction on the value; `vd`-style) | L1 lemma, U3 |
| 2 reader's type side (`fast_class`) | node walk on types | statement of 21.3 on node ids: `nodePW` on `absN` (term side is `nodePW_rb`); type side to be stated on `absV` of the type id | U5 |
| ORGTY key injectivity | ids as table keys | `absV_eq_iff` (proved) | done |

## 7. Module plan

Order = dependency order. "L1 fns" = L1 definitions refined. Estimates use the measured
rates of section 9.2.

| unit | modules | content | L1 fns | lines (est.) |
|---|---|---|---|---|
| U1 | `L2/Store`, `L2/Inj`, `L2/Eval` | stores, abstraction, growth, interning, injectivity, `eval` | 6 | 1,677 (done) |
| U2 | `L2/Cache` | `lc`, `cval`, `ev`, `frc` as state; pure-function cache invariant; `eval` with caches | 0 | 300–450 |
| U3 | `L2/Vd`, `L2/Subst` | `vd` column; `fresh`; `substVs` with `T_SUB` memo and the `vd` shortcut; σ lemma (item 8) | 4 | 600–900 |
| U4 | `L2/Tab`, `L2/Whnf` | table relation (section 4), memo columns; `apply`, `apply_all` (multi-binder β: `fr_make_n`), `whnf_core`, `core_step`, projections, δ (`unfold`, `red`), ι, literals (`Nat` operations as parameters like `AtomOps`), `whnf` | ~45 | 4,500–6,500 |
| U5 | `L2/Infer` | `infer`, cheap grade, `check`, spine walk (items 5, 6), `is_proof` readers, origins (items 3, 4) | ~60 | 6,000–9,000 |
| U6 | `L2/Conv` | `conv_t`, lazy δ, η, unit, closure congruence with guard, pair caches, `Nat` probe | ~50 | 5,000–7,500 |
| U7 | `L2/Record` | record driver, flush, `checkRecord2_sim`, composition with `nm_modelS` | ~8 | 800–1,200 |
| U8 | `L2/Pack` | L2b: frames (mask/entries/far), spines (`sp`), `popcount`; rows as words; field widths | 0 | 2,500–4,000 |
| U9 | `L2/Lvl` | the level store of `02_lvl.pk` as an instance of `AtomOps` (+ comparison); or the bridge to con-ron's level store | - | 2,000–3,500 |
| U10 | `L2/Ingest` | front end establishes `NodesOK` (Stage A conversion or Stage B ingest, PLAN §2) | - | PLAN §2 (3–5k / 15–25k) |

## 8. Deviations of the L2 text from the Pancake text (to be discharged at the Pancake proof)

- `eval`'s fast paths (`eval` vs `eval_c`: inline mask test; `CVB`; `LCB`; `T_EV`) are caches
  (U2).
- A constant node with the empty level list calls `lsinstM` in L2; Pancake interns
  `(V_CONST, c, 0)` directly. Equal by `lsinst` of the empty list = list `0` (level-list
  injectivity).
- `force_app` collects argument nodes on the scratch stack and evaluates head then arguments
  left to right; L2's `evalSp` is the same order by recursion.
- `apply_all` is not called by L2's `eval`: at a strict head it reduces to `mk_app`
  (`VTAG` is neither `V_LAM` nor `V_THUNK`). The Pancake proof needs this one case of
  `apply_all` before U4 defines the rest.
- `fr_for`'s shortcut and `frc`: section 2.3.
- Literals: node tags `N_NAT..N_BYTES` map to value tags by `t - 6`; L2 has one `lit kind x`
  row with the same `kind` on both sides.

## 9. Status (2026-12-24)

### 9.1 Proved (0 `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

| theorem | module | statement |
|---|---|---|
| `absN_ext`, `absV_le`, `absF_le`, `absN_le` | `L2/Store` | an id of a well-formed state denotes the same term/value/frame in every grown state |
| `State.WF.absV_ne_dummy` | `L2/Store` | a non-zero value id does not denote `dummy` |
| `internV_spec`, `internF_spec` | `L2/Store` | the constructor returns an id holding the row; the state grows, stays well formed (hash-consed), only that store changes |
| `absN_inj`, `absV_inj`, `absV_eq_iff` | `L2/Inj` | equal denotations ⇔ equal ids |
| `frFor_spec` | `L2/Eval` | the interned trimmed frame denotes `trimFor (absN n) (absF env)` (`trimGoI_map`: trimming on ids is `trimGo` on values) |
| `strictHead2_eq`, `lookup_sim`, `mkApp2_spec` | `L2/Eval` | the strictness test, `fr_lookup` and `mk_app` are L1's |
| **`eval_sim`** (`eval_evalSp_sim`) | `L2/Eval` | `eval ops k n env s = .ok (v, s')` from `s.WF` ⇒ `s.Le s'`, `s'.WF`, `v` a value id of `s'`, `NM.eval (absN n) (absF s env) = some (absV s' v)`; for every `ops` with `AtomOps.OK` |

No executable check exists yet: there is no `#guard` run of `eval`, and no concrete state is
shown to satisfy `State.WF` (the empty store with row `0` and a root frame is the intended
witness; proving `NodesOK` for a non-empty node store is the ingest's job). Until one is
written the invariant is not known to be satisfiable beyond inspection.

Not proved in this unit: caches (section 5), packing (2.3), `vd`, everything from `substVs`
on. Assumed as parameters: `AtomOps.OK` (level instantiation), `Atoms.Inj` (for injectivity
only), `NodesOK` of the initial state (ingest).

### 9.2 Measured cost

| part | lines | L1 functions refined | per function |
|---|---|---|---|
| `L2/Store` (one-time: rows, abstraction, invariant, growth, interning) | 706 | - | - |
| `L2/Inj` (one-time) | 300 | - | - |
| `L2/Eval` | 671 | 6 (`Frame.lookup`, `trimGo`/`trimFor`, `strictHead`, `mkApp`, `eval`, `evalSp`; 75 lines of L1 definitions) | 112 |

`L2/Eval` holds about 130 lines of twin definitions and 540 of proof: 4.2 proof lines per twin
line, 7 per L1 definition line. L2-PANCAKE-PLAN §4 assumed 4–6 per twin line: confirmed for
pure functions. Each build of the three modules takes under 2 s; the unit took one session.

What made it cheap, and will not carry over unchanged:
- `eval` has no table that steers control and no fuel in L1; U4–U6 have both (section 4).
- Rows hold lists (L2a); the packing cost is deferred to U8.
- Atoms are parameters.

### 9.3 Revised estimate for L2 (L2a + L2b, without ingest and level store)

- Stateful L1 machine: 169 definitions in `NM/S` plus the step functions they call in `NM/`
  (about 320 definitions in all, many of them proof-side); the prototype engine is 86
  functions, the Pancake engine (`10_store`–`14_cv`) about 2,700 lines. Taking 160–200 L1
  functions actually executed, at 110–150 lines each with tables: **18–30k lines** for U2–U7,
  plus U8 2.5–4k: **20–34k lines for L2 ⟶ L1** (PLAN: 20–28k). The upper end moves up because
  of the table relation and items 5–6 of section 6; the lower end is supported by the
  measured rate.
- U9 (level store) 2–3.5k if the Pancake level store is kept; U10 as PLAN §2.

### 9.4 Risks

1. **Tables steering control flow need equality, not inclusion** (section 4): the simulation
   must run L1 at exactly the abstraction of L2's tables. Any place where the Pancake code
   reads a table L1 does not have as state, or reads it at a different point, breaks the
   simulation and must be fixed in L1 (same control flow is a requirement on L1, PROOF-ARCH
   §1). The Pancake engine is still being edited; it must stay rule for rule equal to L1
   (PROOF-ARCH §9.0) or the difference must be one of section 6's refinements.
2. **PO-35 (item 6)**: the one place where L2 does not refine an L1 function up to equality.
   It needs L1's rows inside L2's proof; if it spreads (types "up to `rb`" flowing into cache
   keys), the relation for `ty`/`tyt` becomes "equal readbacks" and section 4's equality
   fails there. Decide before U5; the fallback is to make L1 type nodes too.
3. **`SPTEL` (item 5)** depends on an unchecked mask-inclusion fact at overflow.
4. **Injectivity of atoms** is assumed: the level store must be hash-consed without
   normalisation and `linst` must return the id of exactly `Level.subst` (con-leche's
   function): `AtomOps.OK.linst` says so. If the Pancake level store simplifies (e.g.
   `max u u`), L1 must apply the same simplification or the contract fails.
5. **Literals** are static in `Atoms` (no counter); `Nat` literal reduction creates literals,
   so `Atoms.lit` gets a counter and `Ext` a clause in U4 (mechanical, touches `Store`).
6. **`findIx` twin vs table**: `probe_correct` covers the existing table shape (slot names a
   row); `T_VT`'s slot also holds 32 hash bits, and `T_EV`-style `Tab64` holds the key in the
   slot: new table models (PLAN §1.4: 3–5k lines, Pancake side).
7. Executable speed of the twin (linear `findIx`) limits fixtures to small records until an
   index is added.

### 9.5 Next piece

U2 (caches in `eval`: `ev` first, since origins need its key), then U3 (`vd`, `substVs`).
Before U4: the L1 flush step in `Core.Run` and the origin hook as a parameter (section 6
item 3).
