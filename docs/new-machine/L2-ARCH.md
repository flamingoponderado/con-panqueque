# L2: the flat twin of the new machine (design, and what is proved)

Layer L2 sits between the proved abstract machine L1 (`ConPanqueque/NM`, `NM.nm_modelS`,
`PROOF-ARCH.md`) and the Pancake program (unverified today: `nm-pancake/src/*.pk`). L2 names
every object by an id and keeps them in arrays; its theorems say that a successful L2 run is an
L1 run on the abstractions. Sections 1–8 are the design; section 9 is what is proved, what it
cost and the revised estimate.

Sources read for the layouts: `nm-pancake/src/00_defs.pk`, `01_tab.pk`, `10_store.pk`,
`11_eval.pk` (in full), `13_tc.pk:35-110` (`substm`), `12_red.pk`–`14_cv.pk` otherwise
(function lists and table writes only). `nm-pancake/docs/LAYOUT-CHANGES.md` did not exist on
2026-12-24 at the start or at the end of the second unit (no layout change recorded);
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

7. **PO-35 is decided: L1 gets the node walk; L2 never refines "up to readback".** (Decided
   before U5, as section 9.4 risk 2 asked.) The Pancake `infer(n, f, full)` types a NODE
   under a frame; L1's `inferPS` types the VALUE and, for an evaluated application, the thunk
   of its first origin, which can be another node with the same readback and a convertible
   but different type value (PROOF-ARCH 21.4 item 6). A simulation relation "type ids whose
   values have equal readbacks" does not compose with section 4: the type flows into `tyt`,
   `ty`, the pair caches and `conv`'s identity test, all of which need EQUAL ids, so one
   "up to `rb`" point would turn every later statement into "up to `rb`" and the table
   relation into an inclusion. Therefore the difference is removed in L1: a function
   `inferNS` on (node, frame) with the control flow of the Pancake walk, whose key in `tyf`
   is the thunk value `thunk e fr` (the prototype's `tyt[(frame, node)]`), proved sound
   against the same row (`TyRowS`) from the lemmas of `walkPS`/`inferStepS`; `inferPS` at an
   application value with a usable origin calls it (it already types `orgThunk`). L2's
   `infer` then refines `inferNS` by equality. Estimated L1 cost: 600–1,000 lines, no new
   semantic lemma (`orgThunk_spec`, `PendRow.*` are there). Not started.
8. **Which origins are recorded is a choice of the policy, not of the machine** (replaces
   "the origin hook as a parameter of the knots", section 6 item 3). The knots already take
   a `Policy`, applied at every write to the state AFTER the write, and a policy may drop any
   entries. L1's hook appends all origins of an evaluation (`putOrgs P (orgsOf e fr)`); the
   flat layer records fewer (at an `ev` hit: none; at a miss: one per strict application
   that misses). What was missing is that a `Policy` is a function of the L1 state and the
   flat layer's choice depends on `ev`, which L1 does not have. Done in L1 (`NM/S/State`):
   `St.clk`, a clock without a row that the machine neither reads nor writes, and
   `Policy.trace tr`, which counts its applications in `clk` and at application `j` replaces
   the origin table by `tr j` if that only drops entries. The simulation will run L1 under
   `Policy.trace` of the L2 run's own sequence of origin tables: the statement has the form
   "for every policy that agrees with the trace on the writes of this run". No knot changed.
   A hook parameter would have needed the same clock, because a hook is also a function of
   the L1 state.

## 2. State

### 2.1 Proved part (`L2/Store.lean`)

| component | Lean | Pancake row | notes |
|---|---|---|---|
| atoms | `Atoms`: `lvl`, `lvls`, `inst`, `name`, `lit` (denotations of ids) with counters `nl`, `nls`, `nin` | level 16 B at `LVB`, lists at `LLIB`/`LLB`, instances 8 B at `INSB`, names (front end), literal blobs | ghost: only `Atoms.Ext` (ids in use keep their denotation) and `Atoms.OK` (instance `0` is the identity) are used |
| nodes | `nodes : Array NEnt`, `NEnt = {row : NRec, mask : Mask, lp : Bool}` | 16 B at `n << 4`: `a b c tag flags rng`; mask `u64` at `n << 3` | `NRec.app f x head`: field `c` is the spine's head node |
| values | `vals : Array VRec`; row `0` is `none` | 32 B at `v << 5`: `a b head vd unf tag flags nargs wcc w`; aux 16 B at `v << 4`: `org ty red` | key fields only; memo columns are section 4 |
| frames | `frames : Array FRec`, `FRec = {inst, slots : List Nat}` (slot `0` = no binding) | at `f << 3`: `inst vd mask far n entries…` | packing: 2.3 |

| tables of `eval` | `c : Caches`: `ev`, `lc`, `cval`, `org` (association lists; `lc` keyed by SLOT, first entry of a slot = its content) | `T_EV`, `LCB`, `CVB`, aux column `org` | invariant `State.COK` (`L2/Eval`), not part of `State.WF` |

`RowOK` of a spine row says it is canonical: at least one argument, and the head's row is not
a spine (`mk_app` extends, never nests). `subst_fix` needs it.

Not yet in `State` (each arrives with the unit that reads it): the memo columns and tables
of section 4, scalars (`burn`, `G_CHEAP`, counters), the constant table (`CIB`: kind, flags,
type and value nodes, rules) which is persistent and read-only for the engine. `vd` is not a
stored column in L2a (2.4). The per-call memo of `substm` is an argument, not state.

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

### 2.4 `vd` (done, `L2/Subst`)

`vdOf s v := (absV s v).vd` (L1's `Val.vd`, `NM/Canon.lean`); `fvdOf s f` the depth of a
frame's slots. L2a reads the FUNCTION; the stored column (value row, frame header, far cell)
is L2b: "column = `vdOf`", proved from `vdOf_row`, the recurrence `intern`/`mk_app` compute
(`10_store.pk:300-302`, `384-386`: `var` → level + 1; closure and thunk → the frame's;
spine → max of head and arguments; projection → the subject's; else 0; compared by reading).
Used so far by `substm` (`vd(v) ≤ lmin` ⇒ unchanged: `subst_fix`). `fresh(vd, ty)` =
`intern(V_VAR, max(vd, vd(ty)), ty)` arrives with its first caller (U4).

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
  admit between records. DONE: `nmCoreS.Run` is "the record runs from some `st₀` with
  `st₀.Sub st`" (`NM/S/Core.lean`; soundness by `St.Inv.weaken`), which covers no flush,
  `region_reset`, and any partial flush. Inside a record the L1 tables change only by the
  machine's writes and the policy, so the simulation relates the tables by equality with the
  policy of decision 8.
- A `Policy` that mirrors a choice depending on L2-only data (the `ev` table; a table size)
  is a function of the L1 state through the clock `St.clk` (decision 8): `Policy.trace`.
  Today it is used for the origin table only. If a later Pancake version evicts another
  table inside a record, `Policy.trace` is extended to that table; no proof changes.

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
or an array column) and one more conjunct of `State.WF`. DONE for `eval` (U2, `L2/Eval`): `ev`,
`lc`, `cval` and the origin column are state, `State.COK` is the conjunct, and `eval_sim` holds
with them. The rows: `EvRow s f n v` = "`v` is `NM.eval` of node `n` under EVERY L1 frame whose
trimming for `n` is the frame `f`" (the key is the trimmed frame; `eval_app_of_trim`: L1's
`eval` of an application reads its frame only through the trimming); `LeafRow` = the value
of a sort/constant node at an instance; `CvRow`. Flush empties them (`State.COK.empty`).

Not modelled, because a hit and a miss return the same id AND the same state: `frc` (`FRCB`;
`fr_make_slow` is `internF`, which finds the frame). `lc` is modelled only because the level
services are parameters (a miss may grow the atom store).

## 6. L2-only refinements identified in PROOF-ARCH §21.4

| item | what L2 does | lemma needed | where |
|---|---|---|---|
| 3 origins recorded at `ev` misses only | `eval_c` writes `org[v]` at an `ev` miss when the column is empty, at EVERY evaluation, whatever the caller (`11_eval.pk:64`); nothing at a hit | decision 8: L1 appends `orgsOf`, `Policy.trace` keeps what L2 wrote (L1 done). Open: every origin L2 writes must be one L1 appends at the same point, so L1 needs its hook at EVERY `eval` call; the sites PROOF-ARCH 21.1 lists as not hooked (projection type walks, ι certificates, `unit_like`, `case3`, `dom0`, record top) must be hooked (same pattern as 21.1), or the Pancake `eval_c` must not write there | L1 change before the origin table (U4/U5) |
| 4 `ORGTY` key | `tyt[(frame, node)]` read by the origin's key | frame injectivity: `absF s f = absF s f' → f = f'` (inside `absV_inj`; to be exported as `absF_inj`) | U5 |
| 5 `SPTEL` telescope walk | domain evaluated under the untrimmed frame | `FV(e) ⊆ FV(e') → eval e (trimFor e' fr) = eval e fr` as L1 values; needs `trimFor e (trimFor e' fr) = trimFor e fr`, i.e. `nmask e ⊆ nmask e'` bitwise when the loose indices are included, INCLUDING the overflow bit (unchecked; if false at overflow, a second L1 function `spineTelS` with the same soundness proof) | L1 lemma, before U5 |
| 6 PO-35 node walk of inference | types nodes, L1 types values | decision 7: L1 gets `inferNS` on (node, frame), sound against `TyRowS`; L2 refines it by equality | L1 change before U5 |
| 8 σ without unused entries | omits `(l0, a)` when the body does not mention the variable | `substVs` unchanged by removing an entry whose level does not occur in the value. Not proved. `subst_fix` (proved) is the neighbouring fact "no level of σ below `vd`"; the entry-removal lemma is an induction of the same shape and is needed only where the σ is built (U5) | L1 lemma, U5 |
| 2 reader's type side (`fast_class`) | node walk on types | statement of 21.3 on node ids: `nodePW` on `absN` (term side is `nodePW_rb`); type side to be stated on `absV` of the type id | U5 |
| ORGTY key injectivity | ids as table keys | `absV_eq_iff` (proved) | done |

## 7. Module plan

Order = dependency order. "L1 fns" = L1 definitions refined. Estimates use the measured
rates of section 9.2.

| unit | modules | content | L1 fns | lines (est.) |
|---|---|---|---|---|
| U1 | `L2/Store`, `L2/Inj`, `L2/Eval` | stores, abstraction, growth, interning, injectivity, `eval` | 6 | 1,677 (done) |
| U2 | `L2/Eval` (in place), `L2/Store` | `ev`, `lc`, `cval`, the origin column as state; `State.COK`; `eval_sim` with them | 0 | 357 (done; est. 300–450) |
| U3 | `L2/Subst` | `vdOf` and its recurrence; `subst_fix`; `substm` with the per-call memo; `substm_sim` | 3 (`Val.vd`, `substVs`, `substVss`) | 539 (done; est. 600–900 with `fresh` and the σ lemma, which moved to U4/U5) |
| U4a | `L2/Beta` | `frMake` (`fr_for`/`fr_open`/`fr_make_n` as one interned trimmed frame), `betaTarget2`, `betaStep2`, `betaStep2_sim` | 3 (`peelLams`, `betaTarget`, `betaStep`) | 184 (done) |
| L1 | `NM/S/Core`, `NM/S/State` | flush between records; `St.clk`, `Policy.trace` | - | 40 (done) |
| L1 | `NM/S/*` | hooks at the remaining `eval` sites (section 6 item 3); `inferNS` (decision 7) | - | 300–500; 600–1,000 |
| U4 | `L2/Tab`, `L2/Whnf` | table relation (section 4), memo columns; `apply`, `apply_all` (multi-binder β: `fr_make_n`), `whnf_core`, `core_step`, projections, δ (`unfold`, `red`), ι, literals (`Nat` operations as parameters like `AtomOps`), `whnf` | ~45 | 4,500–6,500 |
| U5 | `L2/Infer` | `infer`, cheap grade, `check`, spine walk (items 5, 6), `is_proof` readers, origins (items 3, 4) | ~60 | 6,000–9,000 |
| U6 | `L2/Conv` | `conv_t`, lazy δ, η, unit, closure congruence with guard, pair caches, `Nat` probe | ~50 | 5,000–7,500 |
| U7 | `L2/Record` | record driver, flush, `checkRecord2_sim`, composition with `nm_modelS` | ~8 | 800–1,200 |
| U8 | `L2/Pack` | L2b: frames (mask/entries/far), spines (`sp`), `popcount`; rows as words; field widths | 0 | 2,500–4,000 |
| U9 | `L2/Lvl` | the level store of `02_lvl.pk` as an instance of `AtomOps` (+ comparison); or the bridge to con-ron's level store | - | 2,000–3,500 |
| U10 | `L2/Ingest` | front end establishes `NodesOK` (Stage A conversion or Stage B ingest, PLAN §2) | - | PLAN §2 (3–5k / 15–25k) |

## 8. Deviations of the L2 text from the Pancake text (to be discharged at the Pancake proof)

- `eval`'s inline test of the mask word at a bound variable is `fr_lookup` (L2b). `CVB`,
  `LCB`, `T_EV` are now L2 state with the Pancake's hit/miss structure (`eval`'s `CVB` read,
  `eval_c`'s `LCB` read keyed by `(inst + 1) << 32 | n` at slot `(key * GOLD) >> 48`, the
  `T_EV` probe keyed by (trimmed frame, node)).
- A constant node with level list `0` interns `(V_CONST, c, 0)` in L2 as in Pancake;
  `Atoms.OK` says list `0` is the empty list (to be established by the level store).
- `substm`: the walk over a frame visits every slot in L2; Pancake skips the far cells with
  `vd ≤ lmin` and re-conses the others (`subst_fix` says the skipped ones are unchanged; the
  cell-level statement is L2b). `T_SUB` under a fresh generation is the empty memo argument.
- `force_app` collects argument nodes on the scratch stack and evaluates head then arguments
  left to right; L2's `evalSp` is the same order by recursion.
- `apply_all` is not called by L2's `eval`: at a strict head it reduces to `mk_app`
  (`VTAG` is neither `V_LAM` nor `V_THUNK`). The Pancake proof needs this one case of
  `apply_all` before U4 defines the rest.
- `fr_for`'s shortcut and `frc`: section 2.3.
- Literals: node tags `N_NAT..N_BYTES` map to value tags by `t - 6`; L2 has one `lit kind x`
  row with the same `kind` on both sides.

## 9. Status (2026-12-24, after the second unit)

### 9.1 Proved (0 `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

| theorem | module | statement |
|---|---|---|
| `absN_ext`, `absV_le`, `absF_le`, `absN_le` | `L2/Store` | an id of a well-formed state denotes the same term/value/frame in every grown state |
| `State.WF.absV_ne_dummy` | `L2/Store` | a non-zero value id does not denote `dummy` |
| `internV_spec`, `internF_spec` | `L2/Store` | the constructor returns an id holding the row; the state grows, stays well formed (hash-consed), only that store changes |
| `absN_inj`, `absV_inj`, `absV_eq_iff` | `L2/Inj` | equal denotations ⇔ equal ids |
| `frFor_spec` | `L2/Eval` | the interned trimmed frame denotes `trimFor (absN n) (absF env)` |
| `strictHead2_eq`, `lookup_sim`, `mkApp2_spec` | `L2/Eval` | the strictness test, `fr_lookup` and `mk_app` are L1's; `mk_app` keeps spines canonical |
| `State.COK.mono`, `evPut_spec`, `lcPut_spec`, `cvPut_spec` | `L2/Eval` | table entries survive every growth; a write of a true entry keeps the invariant |
| **`eval_sim`** (`eval_evalSp_sim`) | `L2/Eval` | `eval ops k n env s = .ok (v, s')` from `s.WF`, `s.COK` ⇒ `s.Le s'`, `s'.WF`, `s'.COK`, `v` a value id of `s'`, `NM.eval (absN n) (absF s env) = some (absV s' v)`: with `ev`, the leaf cache, `cval` and the origin column, hit or miss; for every `ops` with `AtomOps.OK` |
| `vdOf_row` | `L2/Subst` | the recurrence of the `vd` column |
| **`subst_fix`** | `L2/Subst` | in a well-formed store, `(absV s v).vd ≤` every level of `τ` ⇒ `substVs τ (absV s v) = absV s v` |
| **`substm_sim`** (`go_gos_sim`) | `L2/Subst` | `substm σ k v s = .ok (r, s')` ⇒ `s.Le s'`, `s'.WF`, `s'.c = s.c`, `r` a value id, `absV s' r = substVs (absσ s σ) (absV s v)` |
| `frMake_spec`, `betaTarget2_spec`, **`betaStep2_sim`** | `L2/Beta` | one round of `apply_all` at a λ-closure: `betaStep2 ops k f a rest s = .ok ((v, rest'), s')` ⇒ growth, `WF`, `COK`, and `NM.betaStep b inst slots (absV a) (rest.map absV) = some (absV s' v, rest'.map absV)` where `absV s f = .lam ty b inst slots` |
| `st0_wf`, `ops0_ok`, `run6_l1` | `L2/Smoke` (not in the default build) | `State.WF` (with `NodesOK` on seven nodes) and `AtomOps.OK` have models; `eval_sim` applied to a concrete run |
| `nm_modelS` (re-proved) | `NM/S/Core` | unchanged statement; `nmCoreS.Run` now admits a flush before a record |

Executable checks (`L2/Smoke`, `#guard`): `eval` on the seven nodes (rows created, one spine
row for a two-argument application, `ev`/`org`/`cval`/leaf-cache entries, a second run is a
hit that changes nothing); `substm` on a spine and on a closure, and above the value's depth;
one β step with an argument left over.

L1 statement changes: none in `nm_model`, `nm_modelS` (text and axioms). Changed definitions
they mention: `nmCoreS.Run` is `∃ k n st₀, st₀.Sub st ∧ checkRecordS P env k n st₀ … = some st'`
(was: from `st` only); `St` has one more field `clk : Nat := 0` without a row; new definition
`Policy.trace`.

Assumed as parameters: `AtomOps.OK` (level instantiation), `Atoms.Inj` (injectivity only),
`Atoms.OK` (instance `0` identity, level list `0` empty), `NodesOK` of the initial state.

### 9.2 Measured cost

| part | lines | L1 functions refined | per function |
|---|---|---|---|
| `L2/Store` (one-time) | 761 | - | - |
| `L2/Inj` (one-time) | 300 | - | - |
| `L2/Eval` without tables (U1) | 671 | 6 | 112 |
| tables of `eval` (U2: 4 tables, 3 row kinds) | +302 in `Eval`, +55 in `Store` | 0 | 90 per table |
| `L2/Subst` (U3) | 539: 95 definitions, 444 proof | 3 | 180 |
| `L2/Beta` (first piece of U4) | 184: 45 definitions, 139 proof | 3 | 61 |
| `L2/Smoke` | 270 | - | - |
| L1 (flush, clock, trace policy) | 40 | - | - |

- A table that memoises a pure function costs about 90 lines once its row is stated in the
  monotone form; the estimate (150) was high. The proof change in the function that uses it
  is the hit case (5–10 lines) and one `mono` per intermediate state.
- `substm` cost 180 lines per L1 function, above the 112 of `eval`: three closure cases that
  are copies (lam, pi, thunk; 20 lines each), the memo, and `subst_fix` (60 lines), which is
  a fact about the STORE (canonical spines) that L1 did not have.
- Every build of the L2 modules takes under 5 s; both units took one session each.

### 9.3 Revised estimate for L2 (L2a + L2b, without ingest and level store)

Unchanged in total, with the lower half better supported: **20–34k lines for L2 ⟶ L1**
(done: 2,757 without the smoke module). Per-function rate for pure functions 110–180; the
stateful units (U4–U6) are still unmeasured, and they carry the table relation of section 4
and now also the trace policy (decision 8), so the 110–150 assumed for them is a floor.
New L1 work found by this unit: hooks at the remaining `eval` sites (300–500 lines by the
rate of PROOF-ARCH 21.1) and `inferNS` (600–1,000). U9 and U10 as before.

### 9.4 Risks

1. **Tables steering control flow need equality, not inclusion** (section 4). Unchanged. The
   Pancake engine is still being edited; it must stay rule for rule equal to L1
   (PROOF-ARCH §9.0) or the difference must be one of section 6's refinements.
2. **Origins: the Pancake writes at every `ev` miss, L1 only where a hook is** (section 6
   item 3). `Policy.trace` can drop entries, not add them. Until L1 hooks every `eval` call
   the origin tables cannot be related by equality at the unhooked sites. This is the first
   thing to settle in U4, because `whnf_core` already reads nothing from `org` but writes it.
3. **PO-35**: decided (decision 7); the cost moved to L1 and is an estimate.
4. **`SPTEL` (item 5)** depends on an unchecked mask-inclusion fact at overflow.
5. **Injectivity of atoms** is assumed: the level store must be hash-consed without
   normalisation and `linst` must return the id of exactly `Level.subst`.
6. **Literals** are static in `Atoms`; `Nat` literal reduction creates literals (U4).
7. **`findIx` twin vs table**: `T_VT`'s slot holds 32 hash bits, `Tab64` holds the key in the
   slot: new table models (PLAN §1.4). `T_EV` is now L2 state as an association list:
   "`tab_get`/`tab_put` on `Tab64` = `assoc`/cons, never dropping inside a region" is a
   Pancake-side lemma of that model.
8. The trace policy makes the final statement existential in the policy
   (`∃ P, CRun (nmCoreS V P) …`); `nm_modelS` holds for every `P`, so nothing is lost, but
   the record driver's simulation (U7) must construct the trace across records (the clock
   is not reset by a flush: `st₀.Sub st` leaves `clk` free, and the driver keeps it).

### 9.5 Next piece

U4, in this order: (1) L1 hooks at the unhooked `eval` sites, or the decision that the
Pancake `eval_c` takes a flag; (2) `fresh` (β is done: `L2/Beta`); (3) the table relation
`TRel` for `wcc` with `Policy.trace`, then the knot `apply_all`/`whnf_core`/`whnf`
(`applyAllS`, `whnfCoreS`, `whnfS` of `NM/S/Whnf.lean`): the force of a thunk head, the loop
over `betaStep2`, ζ, projections, ι with the stored recursor data, literals with a contract
for the bignum operations like `AtomOps`, the memos `w` and `red`. The Pancake packing facts
β adds to section 10: `fr_open` and `fr_make_n` build the row `frMake` interns (in
particular `fr_make_n` fails with `E_INTERNAL` where a used binding is `0`, and L2a does not
fail there: L2 fails more often is allowed, the Pancake failing more often than L2a is a
refinement L2b must state as "fails or agrees").

## 10. Facts the Pancake program must satisfy that L2 assumes and nobody has checked against the source

"Read" = compared with the source text by eye in this or the previous unit; none is a proof.

| fact | where L2 uses it | status |
|---|---|---|
| every node is hash-consed on exactly `(tag, a, b, c)` | `NodesOK.nodup`, `absN_inj` | not checked (`NHCB`, `50_fe_1node.pk`) |
| field `c` of an application node is the node of the spine's head | `NodesOK.head`, `strictHead2` | not checked |
| the mask word is `nmask`, bit for bit, overflow bit included; `NF_LP` = `hasLevelParam` | `NodesOK.mask`, `.lp`, `frFor_spec` | not checked (front end) |
| children of a node have smaller ids | `NodesOK.kids` | not checked |
| value id `0` is "no value"; a row refers only to smaller value ids | `State.WF.v0`, `RowOK` | not checked |
| `mk_app` never nests a spine and never builds one without arguments | `RowOK` (canonical), `subst_fix` | `mk_app` read in part (`10_store.pk:375-395`), `mk_app1`/`reapply` not |
| `intern`/`fr_commit` return the existing row when there is one | `internV`, `internF` (`findIx`) | not checked; needs the `T_VT`/`T_FT` table model |
| instance id `0` is the identity instance; level-list id `0` is the empty list | `Atoms.OK` | not checked (`02_lvl.pk`) |
| `linst`/`lsinst` return the id of exactly `Level.subst` / its map; the level store never renames an id | `AtomOps.OK`, `Atoms.Ext` | not checked |
| levels, level lists, names, literals: equal ids ⇔ equal objects | `Atoms.Inj` | not checked |
| `T_EV` keeps every entry inside a region; `tab_get` returns the value last put for the key | `Caches.ev` as an association list | growth read (`01_tab.pk`); probe not |
| the leaf cache slot is `((inst + 1) << 32 | n) * GOLD >> 48`, the key is compared in full | `lcSlot`, `lcGet` | read (`11_eval.pk:19-27`) |
| `CVB[c]` is written only with `intern(V_CONST, c, 0)` and is emptied when value ids die | `CvRow`, flush | write read; reset not checked |
| the `org` column is written only when it is `0`, with the key `(trimmed frame, node)` of the `ev` entry just put | `evPut`, `EvRow` for `org` | read (`11_eval.pk:61-64`) |
| `force_app` at a strict head: `apply_all` reduces to `mk_app` | `eval` calls `mkApp2` | not checked (needs `apply_all`'s first case) |
| `region_reset` empties `T_EV`, `LCB`, `CVB`, the `org` column and every table of section 4 together with the stores | flush = empty state | not checked beyond the call site |
| the `vd` column of a row is the recurrence of `vdOf_row`; of a frame, the maximum over entries and far list | `vdOf`, `fvdOf` | read for `intern`, `mk_app`; frames (`fr_commit`, `far_cons`) not |
| `substm`: `lmin` is the least level of the pairs; the first pair of a level wins; values with tag below `V_LAM` other than `VAR` are returned; a far cell with `vd ≤ lmin` is kept | `substGo`, `look`, `subst_fix` | read (`13_tc.pk:35-110`) |
| `substm`'s closure case re-interns the frame with the SAME mask word | `internF ⟨fr.inst, xs⟩` with the same zero pattern | read; relies on "a substituted value is never id `0`" (proved: `GoSim`) |
| `T_SUB` entries of an earlier generation are never read | memo starts empty | read (`G_SUBGEN` in the key) |
| `fr_for`, `fr_open`, `fr_make_n`, `fr_make_c` (with `FRCB`) return the id of the row `⟨inst if NF_LP else 0, trimGoI mask 0 (pend.reverse ++ slots)⟩`, or fail | `frFor`, `frMake` | not checked (L2b); `fr_make_n` read |
| `apply_all`'s inner loop opens `j` binders exactly when `betaTarget2` says so (nested `N_LAM` bodies up to the number of arguments left; `j = 1` when the body reached has `OVF`) | `betaTarget2`, `betaStep2` | read (`11_eval.pk:97-111`) |
| field widths: `nargs ≤ 65535`, value ids below `2^27`, frame ids, node ids in 32 bits | `Err.cap` in `mkApp2`, `vCap`, `fCap` | caps modelled for `nargs` and the two stores only |
