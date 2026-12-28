# L2: the flat twin of the new machine (design, and what is proved)

Layer L2 sits between the proved abstract machine L1 (`newcore/ConPanqueque/NM`, `NM.nm_modelS`,
`PROOF-ARCH.md`) and the Pancake program (unverified today: `nm-pancake/src/*.pk`). L2 names
every object by an id and keeps them in arrays; its theorems say that a successful L2 run is an
L1 run on the abstractions. Sections 1–8 are the design; section 9 is what is proved, what it
cost and the revised estimate.

Sources read for the layouts: `nm-pancake/src/00_defs.pk`, `01_tab.pk`, `10_store.pk`,
`11_eval.pk` (in full), `13_tc.pk:35-110` (`substm`), `12_red.pk`–`14_cv.pk` otherwise
(function lists and table writes only). `nm-pancake/docs/LAYOUT-CHANGES.md` did not exist on
2026-12-24 at the start or at the end of the second unit (no layout change recorded);
`PROTOTYPE-SPEC.md` Part C was not re-read for this unit: where the two differ, the Pancake
source is what L2 follows, because it is the program to be proved. Fourth unit (U4e):
`12_red.pk` read in full at nm-pancake eb8cb9e (its working tree differs from eb8cb9e only in
`fe/`, `rt/ffi.c`, `src/50_fe_*.pk`, `src/51_fe_canon.pk`, which L2 does not model yet);
`docs/LAYOUT-CHANGES.md` re-read at the start and at the end of the unit (unchanged, 44 lines).
At the end of the unit nm-pancake was at 0794d90: `git diff eb8cb9e 0794d90` touches no file
cited in section 10 for U4e (`src/00_defs.pk`, `02_lvl.pk`, `10_store.pk`, `11_eval.pk*`,
`12_red.pk` are identical); it changes `src/50_fe_*.pk`, `51_fe_canon.pk`, `rt/ffi.c`, which
bear on the unchecked `CtOK` rows (ingest) only. `LAYOUT-CHANGES.md` was committed in ae2bb1b
with the text read here. Fifth unit (L1 `inferNS`): `13_tc.pk` read in full and `nm_check`
(`14_cv.pk:534-550`) at nm-pancake 8ed485f; `git diff 0794d90 8ed485f` leaves `13_tc.pk`,
`14_cv.pk`, `10_store.pk`, `11_eval.pk*` identical and adds two explicit errors to `core_step`
(`12_red.pk:44-45,66-67`), which discharge one deviation of section 8.
`docs/LAYOUT-CHANGES.md` re-read at the end of the unit: unchanged (44 lines).
Sixth unit (9.6 items 3–5 in L1; the type memos and the shells of inference in L2): started at
nm-pancake 69a7b28 (`13_tc.pk`, `14_cv.pk` as at 8ed485f); at the end nm-pancake was at
582ca39, where the two edits requested by 9.6 items 1 and 2 are in (`git diff 8ed485f 582ca39
-- src/13_tc.pk src/14_cv.pk` read in full: `VTYF`, `T_TYI`, `infer_atom`, the placement of
`T_CHKM`; `nat_pred_of` at a `V_BIG`). `docs/LAYOUT-CHANGES.md` re-read at 582ca39 (101
lines: section "M2", the bignum store, the behaviour changes of `reduce_nat`); `12_red.pk`,
`03_big.pk` at 582ca39 were NOT re-read (section 10 says which rows that leaves open).
Seventh unit (coverage, the fixed points of `wcc`/`w`, 9.6 items 8–10): started at nm-pancake
582ca39, which moved to b2e5fc9 during the unit; `12_red.pk:1-120` (`whnf_core`,
`whnf_core_run`, `core_step`, `whnf`) and `13_tc.pk:1-34,505-527` were read at b2e5fc9; `git
diff 582ca39 b2e5fc9 -- src/12_red.pk src/13_tc.pk` is the one line of 9.6 item 8. At the end
nm-pancake was at 4754b69 (its working tree in a merge the proof side did not touch): `git
diff b2e5fc9 4754b69` changes `src/03_big.pk` and tests only (size refusals of the bignum
operations become rejections: failures, about which L2 claims nothing).
`docs/LAYOUT-CHANGES.md` re-read at 4754b69: 102 lines, one row more than at 582ca39 (the
level of `check_lam`'s variable).
Ninth unit (the application walk and the node step on ids): nm-pancake at 4992e90 at the
start, de038e0 at the end (`git diff 5308d14 de038e0` touches no file under `src/` that L2a
models: `13_tc.pk`, `11_eval.pk`, `12_red.pk`, `10_store.pk`, `02_lvl.pk`, `14_cv.pk` are
unchanged, so the line numbers of the eighth unit hold; working tree there: `rt/ffi.c`
modified). `docs/LAYOUT-CHANGES.md` re-read at de038e0: 152 lines, unchanged since 5308d14.
`13_tc.pk:114-246,295-307,361-440` were read at 4992e90.

Tenth unit (the fuel knot of inference): nm-pancake at 9a05134 (working tree there: the front
end `fe/*.pkt`, `src/50_fe_*.pk` modified). `git diff de038e0 9a05134 -- src` changes
`13_tc.pk` (the edit of 9.6 item 10, read in full: `pi_cod_walk` `:173-180`, `infer_app_step`
`:372-374`), one measurement line of `10_store.pk`, and `50_fe_2lines.pk`, `73_rk_drive.pk`
(not modelled). Line numbers of `13_tc.pk` after `:156` are 2 to 5 higher than at 4992e90
(`infer_app_step` `:362`, `infer_app` `:378`, `check_proj_guard` `:446`, `infer_proj` `:508`,
`infer` `:533`, `infer_val_io` `:655`, `infer_val_full_x` `:702`); rows of section 10 that
cite 4992e90 or earlier were not renumbered. `nat_type`/`str_type`/`bytes_type` (`:246-261`)
read at 9a05134. `docs/LAYOUT-CHANGES.md` re-read at the end of the unit: 177 lines, new
section "M3" (the σ alignment; the telescope mode, `og_of_subject`, `og_store` stated as
unchanged).

Thirteenth unit (`app_rule`, `conv_u`, `ext_gate`, the record driver): nm-pancake read at
commit 9d886ec (later commits to the end of the unit, 63bccc9 and b9eb9e2, change
`10_store.pk` and a report only; working tree clean but for an untracked tool). Read there:
`14_cv.pk:53-145` (`conv`, `cv`, `cv_main`, `same_closure`), `:174-200` (`conv_u`), `:201-216`
(`head_ok`), `:217-284` (`app_rule`), `:285-294` (`ext_gate`), `:295-340` (`seta_rule`),
`:341-405` (`unit_like`, `unit_rule`), `:406-448` (`nat_zero_like`, `nat_pred_of`,
`one_sided`), `:459-482` (the head of `cv_lazy`), `:538-558` (`nm_check`), `10_store.pk:470-477`
(`nm_boundary`). 9.7 items 1 and 7 (a), (b), (c) are now COMMITTED (586f26b, 9d886ec) and were
re-read there (9.7 status). `docs/LAYOUT-CHANGES.md` re-read at the end (274 lines; new since
the twelfth unit: the paragraphs on items 1 and 7, which say what 9.7 says).

Fourteenth unit (decisions of the coordinator: the guard of `conv_u`, retention across
records, two facts of the Pancake performance round): nm-pancake read at commit b9eb9e2; at the
end of the unit its head was 8061832 (`git diff b9eb9e2 8061832 -- src`: counter lines `//#C`
in `10_store.pk`, `11_eval.pk*`, `13_tc.pk`, `99_main.pk`, statements re-wrapped around them;
`14_cv.pk`, `12_red.pk`, `03_big.pk`, `60_xo.pk` unchanged; working tree there: `01_tab.pk`,
`10_store.pk` modified, not read). Read at b9eb9e2: `conv_u` (`14_cv.pk:174-200`),
`nm_boundary` and `region_reset` (`10_store.pk:430-477`), `nm_check` (`14_cv.pk:542-558`), the
header of `60_xo.pk` (`:1-30`) and `xe_whnf`/`xe_infer` (`:610-626`), `70_rk_base.pk:1-27`; the
commits efe05c2 (`bg_trim`, `03_big.pk:135-162`; `nd_new`, `50_fe_1node.pk:220-221`) and
74131c5 (message and file list only: `fe_ok_sweep` touches front-end files).
`docs/LAYOUT-CHANGES.md` re-read at 8061832: 274 lines, unchanged since the thirteenth unit.
Later in the same unit (`L2/Seta`, `L2/UnitLike`): `seta_with`/`seta_rule`
(`14_cv.pk:295-340`), `unit_like`/`unit_rule` (`:341-405`), `is_prop_sort` and
`is_prop_type_full` (`13_tc.pk:911-920`) read at b9eb9e2; nm-pancake's head was then 4b647de
(`14_cv.pk` identical to b9eb9e2; `13_tc.pk` differs in `//#C` counter lines only, the two
functions now at `:923-932`; working tree there modified in `01_tab.pk`, `10_store.pk`,
`11_eval.pk*`, `12_red.pk`, not read). `docs/LAYOUT-CHANGES.md` re-read at 4b647de: 274
lines, unchanged.

Twelfth unit (`cv_lazy`): started at nm-pancake 74131c5 (`14_cv.pk`, `12_red.pk`, `13_tc.pk`,
`11_eval.pk`, `02_lvl.pk` as at 2484ab2); at the end nm-pancake was at 2c63db0 with an
uncommitted working tree in `10_store.pk`, `12_red.pk`, `14_cv.pk`, `60_xo.pk`. Read: the diff
`2484ab2..2c63db0` of `12_red.pk`, `13_tc.pk`, `14_cv.pk` (9.7 item 6), the working-tree diff
of `12_red.pk`, `14_cv.pk` (9.7 items 1 and 7; `10_store.pk` there only changes how globals
are addressed), `fresh` (`10_store.pk:420-424`), `one_sided` (`14_cv.pk:425-445`), `unfold`
(`12_red.pk:134-150`). `docs/LAYOUT-CHANGES.md` re-read at the end (257 lines; new since the
eleventh unit: table capacities at a reset, the front door's resolve pass, resident region
memory, none of which L2 models, and "Proof-side alignments of conversion", which is 9.7
item 6).
Eleventh unit (U6 begun: conversion): `14_cv.pk` read in full at nm-pancake 2484ab2 (its
text is the same at 2298357, the head at the end of the unit: `git diff 2484ab2 2298357 --
src/14_cv.pk src/12_red.pk src/13_tc.pk src/11_eval.pk src/02_lvl.pk` is empty; working tree
there: the front end and the record driver modified). Against 9a05134, `14_cv.pk` and
`13_tc.pk` differ only in how a node's mask bits are read (`NM1`, `NMOVF`). Also read at
2484ab2: `unfoldable`, `unfold`, `whnf_core_full`, `is_nat_succ_app`, `reduce_nat_probe`
(`12_red.pk:74-86,124-154,313-321,450-456`), `apply` (`11_eval.pk:301-309`), `pi_dom`,
`pi_cod_og`, `infer_val`, `infer_val_full`, `infer_val_p` (`13_tc.pk:23-32,114-150,270-288`),
`fast_class`, `is_prop_type_full`, `is_proof_full`, `is_proof` (`13_tc.pk:887-946`), `lv_eq`,
`lvs_eq` (`02_lvl.pk:296-318`). `docs/LAYOUT-CHANGES.md` re-read at 2298357: 214 lines; new
since 9a05134: the node mask in one u32 word with a side table for wide masks (the mask VALUE
is unchanged), frame ids in `[2^31, 2^32)`, constant rows through a per-name index, bignums
dropped between records when no node holds them, region tables resized at a reset. None
changes a row L2a models; "a bignum id is in use only while a node or a live value holds it"
is a fact for `Atoms.Ext.lit` at the record driver (U7).

Eighth unit (the rules of inference on ids): started at nm-pancake 4a4c992, which moved to
5308d14 during the unit (working tree there: `src/73_rk_drive.pk` modified). `13_tc.pk:1-34,
100-617` and `02_lvl.pk:5-24` were read at 4a4c992; `git diff 4a4c992 5308d14 -- src/13_tc.pk
src/02_lvl.pk src/11_eval.pk` is empty, so the line numbers of this unit hold at 5308d14.
`docs/LAYOUT-CHANGES.md` re-read at 5308d14: 152 lines. New against 4754b69: the guarded
`VWCC`/`VW` writes of decision 17 are IN (33602af; `E_MEMO` = 21, an abnormal stop, see
section 10); the pins slice and the inductive slice add regions, cells and tables of the
record driver and the front end (`PINB`, `AUXB`, `IB`, `T_PN`, `T_IX`, `T_IMEM`, `T_IX2`,
`T_IALL`) and no row layout L2a models; "a definition at a reserved name is stored only after
its gate passed" and "`sorryAx` is no longer stored" are facts for `CtOK` at U7/U10.

Fifteenth unit (order and decisions of the coordinator: `same_closure`, the string arm of
`one_sided`, the per-record resets of `nm_check`, then `major_is_proof`): nm-pancake read at
commit 4b647de: `same_closure` (`14_cv.pk:87-145`), `one_sided` (`:425-448`), `nm_check`
(`:542-560`), `nm_boundary` (`10_store.pk:502-509`), `lit_list`, `byte_lit_data`,
`str_lit_of_list`, `str_table_ok` (`12_red.pk:322-385`), `rules_never_zero`, `major_is_proof`
(`12_red.pk:457-472`). At the end of the unit its head was 093467d (`git diff 4b647de 093467d
-- src/12_red.pk src/14_cv.pk src/10_store.pk`: the keyword `inline` on function headers
only); its working tree had `10_store.pk` and `60_xo.pk` modified and uncommitted: the dirty
flag `G_XDIRTY` requested by decision (1) of this unit (set by `xc_begin`, read and cleared by
`nm_boundary`, which then resets the region). `docs/LAYOUT-CHANGES.md` re-read at the end:
274 lines, unchanged (the per-record resets of `nm_check` are not described there yet).

Sixteenth unit (order of the coordinator: shrink `Rest.OK`, `is_proof` first): nm-pancake read
at commit 093467d, re-checked at 3953d8e at the end (`git diff 093467d 3953d8e -- src/13_tc.pk
src/12_red.pk`: empty): `ZCLASS`, `head_type_class`, `var_applied_class`,
`applied_type_class`, `type_class_node`, `proj_class`, `const_class`, `term_class_node`,
`fast_class`, `is_prop_sort`, `is_prop_type_full`, `is_proof_full`, `is_proof`
(`13_tc.pk:771-967`), `major_is_proof` (`12_red.pk:465-472`), `fe_inst`
(`50_fe_3rec.pk:144-157`: `CARITY`, `CRESSORT`), `former_sort_walk`, `former_never_zero_at`,
`iota_case3` (`12_red.pk:556-592`). `docs/LAYOUT-CHANGES.md`
re-read at the end: 388 lines; new since the fifteenth unit: (i) the dirty flag `G_XDIRTY` is
on the branch `m4-xdirty` only, NOT on main (measured +11.8% on mathlib): decision (1) of the
fifteenth unit is open again (section 10); (ii) the two count tests requested by decision (3)
are in (60e3a77); (iii) the per-record resets of `nm_check` are described and agree with
`recStart` (budget and in-progress stack; `G_SS`, `G_CHEAP`, `G_LSPN` have no L2 cell).
Nothing in it touches the readers of this unit.

Seventeenth unit (continuation of the order: `Rest.arms`): nm-pancake read at 3953d8e
(`13_tc.pk`: `check_proj_guard` `:461-520`, `infer_proj` `:521-542`, `infer` at `N_PROJ`
`:629-633`, `infer_atom`/`infer_val_io` `:664-720`, `tel_apply` `:642-662`, `infer_val_p`
`:282-288`; `00_defs.pk:173` `CTLPS`). `docs/LAYOUT-CHANGES.md` re-read at the end: 402 lines;
new: "Representation changes of M4 (no proof-side decision needed)": node hash table size,
`FRH1`, and the call structure of `eval` (`T_EV` probed BEFORE the strict/thunk test of the
head; an entry exists only for a strict application; `eval_app1`/`eval_app2`; `force_app`'s
scratch block). Section 10 has the row. Nothing in it touches `infer_proj`.

Eighteenth unit (the memo of the guard; engine queries outside `nm_check`; the M4 order of
`eval`): nm-pancake read at ab85d44 (`13_tc.pk:455-543` `check_proj_guard`, `infer_proj`;
`11_eval.pk:45-165,268-366` `eval`, `eval_app1`, `eval_app2` and the writing copies;
`60_xo.pk:1-48,370-493,606-672` the bridge `xc_*`, `xe_*`; `70_rk_base.pk:14-26`).
`docs/LAYOUT-CHANGES.md` re-read at the end at ab85d44: 402 lines, nothing new since 3953d8e.

Nineteenth unit (the body of the guard; `infer_val_io`; `infer_val_full_x` away from the
spines): nm-pancake read at ab85d44 (`13_tc.pk:262-268` `const_type`, `:282-288`
`infer_val_p`, `:459-520` `check_proj_guard`, `:619-692` `tel_apply`, `infer_atom`,
`infer_val_io`, `:693-742` `infer_val_full_x`; `12_red.pk:556-595`; `02_lvl.pk`
`lv_never_zero`, `lv_zero_where_zero` (head only); `11_eval.pk:450-484` `apply_all`,
`reapply`; `00_defs.pk:66-67` `NM1`, `NMOVF`). `docs/LAYOUT-CHANGES.md` at ab85d44 is the
file read in the eighteenth unit (402 lines, the repository head has not moved); the rows on
`VTY`/`VTYF` (M2) and on the 32-bit mask word (`NM1` = bit 0 of the mask) were read again.

Twentieth unit (`infer_val_full_x` at a spine; the projection of a literal): nm-pancake read
at ab85d44, working tree clean (`13_tc.pk:190-262` `og_store`, `og_of_subject`, `nat_type`;
`:355-460` `infer_app_step`, `infer_app`; `:690-775` `infer_val_full_x`; `12_red.pk:318-432`
`lit_list`, `byte_lit_data`, `str_lit_of_list`, the two table tests, `str_to_bytes`,
`reduce_proj_core`; `:432-720` `peek_ctor` to `iota`, read for the plan of section 11, not
modelled). `docs/LAYOUT-CHANGES.md` re-read in full at the end at ab85d44: 402 lines, the file
of the eighteenth unit; the rows used here: `T_TYO` (key = type-memo key or
`(value << 32) | NONE32`), value aux word 0 (the origin, written only for `V_APP` values, only
if still 0), and "NOT changed: `og_of_subject` (called only for a `N_BVAR` head with a
`V_LAMTY` type, and from `infer_val_full_x`), `og_store` and its `keep` test".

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
   semantic lemma (`orgThunk_spec`, `PendRow.*` are there). DONE for the full grade (fifth
   unit, section 9.6): 395 lines net, no new semantic lemma. The cheap grade's node walk and
   five differences from the Pancake text are open (9.6).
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

`RowOK` of a thunk row says its node is an application or a `let` (`NRec.isAL`; seventh unit):
`eval` suspends nothing else and `substm` keeps the node. `neverPi_abs` needs it. `State.Le`
(growth) also says that the columns `wcc` and `w` keep what they hold for a key (decision 17).

`RowOK` of a spine row says it is canonical: at least one argument, and the head's row is not
a spine (`mk_app` extends, never nests). `subst_fix` needs it.

| constant table | `ct : CTab`, `CEnt = {kind, lps, nlps, ty, val, arity, tbl}` | 128 B at `CIB + (c << 7)`: `CKIND`, `CLPS`, `CNLPS`, `CTY`, `CVAL`, `CARITY`, `CF_TBL` with `CTCTOR`/`CTNP`/`CTNF`/`CTLPS` | read-only (`State.Le.ct`); `CtOK env s` in `TRel`. Also `cnp` (`CCNP`), `mi` (`CMI`), `rp` (`CRP`), `rules : List RuleEnt` (`CRULES`: constructor id, field count, body node `RBODY`) with `CtOK.recr`, `RulesR`, `RulesR.find` (rule lookup by constructor id = by name): in place, not yet read by any function. `CF_ISK`, fire mode and pins, `CINDUCT`, `CF_ETA`, never-zero data arrive with ι |
| literal cells | `cfg : LitCfg` = `natLit`, `byteLit`, `boolTrue`, `boolFalse` | `G_NATLIT`, `G_BYTELIT`, `G_P_BOOL_TRUE`, `G_P_BOOL_FALSE` | read-only; flags = `natLitStored env`, `byteLitStored env` (`CtOK`) |
| `VUNF` | `c.t.unf` (association list) | u32 at `v << 5 + 16` of a constant value | row `TRel.unf`; decision 11 |
| tables of conversion | `c.t.pos`, `c.t.neg : List ((Nat × Nat) × Option Nat)`, `c.t.sip : List (Nat × Nat)`, `c.t.prf : List (Nat × Bool)` | `T_POS`, `T_NEG` with `PDB`, `T_PX`; `SIPB[0 .. G_SIPN)`; `VF_PRF` and the verdict bit | decision 21; `CvInv` in `TyInv`, `CvRel` in `TyRel` |
| type memos | `c.t.tyio : List (TKey × Nat)`, `c.t.tyf : List (TKey × (T2 × Pend2))`, `c.t.chk : List (((node, frame), value) × Bool)` | `VTY` and `T_TYI`; `VTYF`, `T_TYT` and `T_TYO`; `T_CHKM` | decision 14; `TyInv` in `Inv`, `TyRel` in `TRel` |

Not yet in `State` (each arrives with the unit that reads it): the tables of section 4 other
than `wcc`/`w`/`red`/`org`/`burn`/`tyio`/`tyf`/`chk`, scalars (`G_CHEAP`, counters), the recursor rules. `vd` is not a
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

### 2.3 L2b: packing (U8; `L2/Pack`, `L2/PTab`, `L2/Refine`, `L2/RepV`, `L2/RepF`, `L2/FTrim`, `L2/RepC`, `L2/RepN`, `L2/RepS`)

L2b has the control flow of L2a (the same functions in the same order, the same tables at the
same points) on a state of machine words. It is a data refinement: a representation relation
`Rep m s` between a memory `m` (bytes, with the cells `G_*`) and an L2a state `s`, and for
every L2a function `f` its packed text `f'` with

    Rep m s → f' m = .ok (r, m') → ∃ s', f s = .ok (r, s') ∧ Rep m' s'

(the direction of decision 5: a packed run that succeeds is an L2a run; ids and booleans are
the same numbers on both sides, so results need no relation, with ONE exception found in the
twenty-third unit: a type result `T2.lamTy n f` is a `V_LAMTY` row id in the program and no
row in L2a; see "What remains of the interface" (a) below). `nm_modelL2` is then restated
with `Rep` in the place of the L2a state in `Rec2`/`Bnd`, by composing with `rec2_run`.

**The state as words**, and what `Rep` says of each store:

| store | words (`00_defs.pk` at nm-pancake 2e2d75e) | `Rep` |
|---|---|---|
| value rows | 32 B at `v << 5`: `a` u32 (0), `b` u32 (4), `head` u32 (8), `vd` u32 (12), `unf` u32 (16), tag u8 (20), flags u8 (21), `nargs` u16 (22), `wcc` u32 (24), `w` u32 (28); aux 16 B at `v << 4`: `org` u64, `ty` u32, `red` u32; `VTYF` u32 at `TYFB + (v << 2)` | for `v < G_VN`: `VRep sp (fields of row v) vals[v]` (`L2/Pack`: tags 1–13, the literal kind is the tag, a spine is `head`, `nargs` and `nargs` pool words at offset `a`, a projection has its index in `head`); `vd` = `vdOf s v` (2.4); the memo columns are the association lists of `Tabs` restricted to row keys (`wcc`, `w`, `red`, `unf`, `tyio`, `tyf` at a row key, `org`): a zero field = no entry |
| spine pool | u32 words; `mk_app` extends in place where the old spine ends the pool | a list `sp`; rows only ever read `sp[a .. a + nargs)`; extension in place keeps every such window (`List.take_append`) |
| frames | at `f << 3`: `inst` u32, `vd` u32, mask u64, `far` u32, `n` u32, (since nm-pancake d90c2e3: the memo cell `mn`, `mev`, `mty`, u32 each; `FH` 24 → 36,) then `n` entries u32 | `fPack frames[f].slots` = (bits 0–62 of the mask, bit 63, the entries, the far list as a list) (`L2/Pack`: `fLookup_pack`, `fPack_inj`); `n` = the entry count; `vd` = `fvdOf`; the far list is a chain of hash-consed cells (value, next, length, skip pointer) that denotes the list |
| nodes | 16 B at `n << 4`: `a b c` u32, tag, flags, `rng`; mask u64 at `n << 3` | the row of `NEnt`; `NF_LP` = `lp`; the mask word = `Mask.low` in bits 0–62 and `ovf` in bit 63 |
| atoms | level rows, level lists, instances, names, blobs, bignums | not in U8: the services stay abstract (U9) |
| hash tables (`T_VT`, `T_FT`: id sets; `T_EV`, `T_TYT`, `T_TYI`, `T_TYO`, `T_CHKM`, `T_POS`/`T_NEG`, `T_PX`, `T_GUARD`: key ↦ value) | open addressing, linear probing, load ≤ 1/2, growth by rehash, no deletion inside a region | one statement for all: "the slots hold exactly the pairs of the association list, each key once, and no empty slot lies between a key's home and its slot"; `tab_get` = `assoc`, `tab_put` of an absent key = cons, growth keeps both. For `T_VT`/`T_FT` the list is the row array, and `intern`/`fr_commit` = `internV`/`internF` (`findIx`) |
| scratch (`G_SS` stack, `LSPB`/`G_LSPN`, `SIPB`/`G_SIPN`, the `og` block) | a pointer and words above it | stack discipline: every function returns the pointer it was given; the words above it are free. `SIPB[0 .. G_SIPN)` is the list `Tabs.sip` |
| constant table, rule rows, the pool `CX` | 128 B rows at `CIB`, 32 B rules at `RLB`, u32 pool | the fields of `CEnt`, `RuleEnt` (list-valued fields as pool windows or list ids); read-only in U8 |

**Width.** Every id field is 32 bits and every store has a capacity test at allocation
(`E_CAP`); `Rep` carries `G_VN ≤ VEND`, the node, frame and pool bounds, and `nargs ≤ 65535`
(L2a already fails with `.cap` there: `mkApp2`). A packed function that would overflow
stops; nothing wraps.

**What U8 discharges** (rows of 11.4 and of section 10):

- second caches (`VTY`/`VTYF` of a thunk or closure value against `T_TYT`/`T_TYI` at the node
  key; `pi_dom`'s domain cache; `VF_CLASS`, `CPD`): each is "the column holds what the table
  holds", an invariant of `Rep`;
- `T_TYO`: the origin beside the type memo is the second component of the `tyf` pair;
- `eval_n`/`tel_apply` opening several binders with one frame: the same L1 values, fewer
  rows; needs `Rep` up to rows that no id reaches, or an L2a variant with the same rows;
- the scratch areas; the order of the `VWCC`/`VW` writes (final cells only);
- "an `ev` entry exists only at a strict head" as a field of `State.COK` (probe before the
  strictness test, section 10): DONE, `State.COK.evS`, `ev_probe_first`;
- the facts "not checked" of section 10 that are about rows: hash-consing of values and
  frames, value id 0, `fr_for`'s shortcut (a frame trimmed by its own mask is itself:
  `trimGoI` idempotent, `fnodup`), `fr_make_*`/`fr_build` = `internF` of a `trimGoI` list,
  the `vd` column, `mk_app1`/`reapply`, `tab_get` probing, the reset of every region table.

Not discharged by U8: the services (U9), the ingest facts (U10), and the rows of 11.4/11.5
that are facts about values or the environment (the residual of `iota_certs`, level counts,
`neverPi`, the neutral head of a spine).

**Order of work**: (1) `Rep` for value rows, the pool and frames, with `intern`, `mk_app`,
`fr_commit`, `fr_lookup` against `internV`, `mkApp2`, `internF`, the slot read; (2) the
table statement once, then each table as an instance; (3) `eval` (the largest function: its
three copies share the packed text up to the origin write); (4) the rest in the order of the
L2a units, each a mechanical transcription with the memo columns as fields.

**Ids, not addresses.** L2b keeps the ids of L2a (row indices). The program's ids are
addresses (a value id is `v << 5`'s base shifted, a frame id the frame's word offset, rows of
variable length); the map "index ↦ address" is strictly increasing and belongs to the memory
relation of the Pancake proof, not to L2b: no L2b statement mentions an address.

**The generic refinement theorem** (`L2/Refine`, 522 lines). L2a is written in direct style
(`fun s => match s.vals[v]? …`), about 500 definitions, so "the same text over packed
primitives" is not a statement about the existing definitions. The layer is therefore:

- `Ref R f' f` / `RefK R f' f`: a packed computation that succeeds is the flat one, at related
  states (for `K`: the same result class, snapshots related one by one); rules for `pure`,
  `bind`, a read, a branch on a read, `lift`, the origin hook, a snapshot, `fail`;
- `Prog ι ar α`: programs over a signature of primitives (`ret`, `fail`, `op`, `probe`), with
  the two interpretations `Prog.run` (flat) and `Prog.runP` (packed), and **`Prog.ref`**: if
  every primitive refines, every program does (no axioms at all). `IsProg f` says a flat
  function is the interpretation of a program; `IsProg.refines` gives its packed text and the
  refinement at once;
- `PMach σ` (a packed machine: `Rep`, the packed record function, start, bound, query) with
  `PMach.OK` (the record function refines `machRec` = `engineRecord2 …` of `Rec2`; start,
  bound and query agree), `run2_of_runP` (a packed run is a flat run) and **`nm_modelL2b`**.

**`nm_modelL2b`** (`L2/Refine`): hypotheses, in full: the six service contracts of
`nm_modelL2` (`ops.OK`, `ops.KeepsInj`, `io.OK`, `li.OK`, `lo.OK`, `cmp.OK`); `pm.OK`;
`pm.Rep p₀ s₀`; `Inv s₀`; `s₀.c = {}`; and the packed run `RunP pm.bnd (RecP pm) pm.qry pins
Env.empty p₀ ds env'`. Conclusion: that of `nm_modelL2` (the model exists and no constant is
`False`). What `pm.OK` still hides: `recP` (the reification of the machine's text as a `Prog`
over the primitives, plus the primitives not yet proved, below), and the three small fields
`start`, `bnd`, `qry`.

**The packed state and `Rep`** (`L2/RepS`, twenty-third unit). The data side of L2b is
written over a packed state of ARRAYS OF WORD FIELDS and table slots, not over bytes (the
bytes are the memory relation of the Pancake proof):

- `PS` = `PV` (value rows `VW`, the spine pool, the slots of `T_VT`; `L2/RepV`), `PF` (frame
  rows `FW` = instance, mask word, far id, entries; the slots of `T_FT`; the far cells with
  `T_FAR`; `L2/RepF`), the node rows `NW` and the constant table `PCt` (`L2/RepN`), and the
  caches `PC` (`L2/RepS`).
- **`Rep H D p s`** = `RepV ∧ RepF ∧ RepN ∧ RepCt ∧ RepCa`. Parameters: `H : Homes` (the hash
  functions; `H.OK`: a home slot is a slot) and `D : Dec` (three decodings of stores U8 does
  not model: the names of a level-list id, `LLLEN`, the rank word `CRANK`).
- `RepCa H c nv nf k` (the caches `c` hold the `Caches` `k` for stores of `nv` value rows and
  `nf` frame rows): `RepM` for `ev` and for `tyf` at node keys (the frames' memo cells with
  `T_EV`, `T_TYT`; `L2/RepC`); `TabMap` for `tyio` at node keys (`T_TYI`), `chk` (`T_CHKM`),
  `guard` (`T_GUARD`); `ColRep` for `wcc`, `w`, `red`, `unf`, `org`, `prf` and for `tyio`,
  `tyf` at value keys (`VTY`, `VTYF`), for `lc` (`LCB`) and `cval` (`CVB`); equality for `sip`
  and `burn`; the pair caches as their hit functions (unproved part, (b)).
- **The memo cell** (LAYOUT-CHANGES "memo cell", nm-pancake d90c2e3): `FMemo` = (`mn`, `mev`,
  `mty`) per frame row; `CellTab memo pick L g`: the map `g` (frame, node) ↦ value is the
  cell where the cell's node is the key's, else the table's list `L`, and a frame whose cell
  has no node has no entry in `L` ("cell and table never both hold a key" is not needed as a
  field: the cell wins and the program never writes the table at the cell's node).

**The form of every primitive statement** (usable both ways): the plain lemma

    Rep p s → op' p = .ok (r, p') → ∃ s', op s = .ok (r, s') ∧ Rep p' s'

(for a pure read: `op' p = op s`), its fault-freedom `op' p = .error e → e = .cap ∨ ∃ e', op s
= .error e'` (the packed operation fails only at a capacity or where L2a fails), and
`RefT R op' op` = both (`L2/Refine`); the `Ref` form of `Prog.ref` is the corollary
`RefT.ref`. Capacities are parameters (`maxn` slots of a table, `cap` rows).

**The primitive interface** (final list; Pancake lines at nm-pancake 552abcc, `10_store.pk`
unless another file is named; at head f1a9fa5 `10_store.pk` differs only by six lines of
huge-page hints in `nm_init`):

| primitive (Lean) | Pancake | statement | fault-freedom | state |
|---|---|---|---|---|
| `internP`, `internS` | `intern`, `intern_new` `:343-386` | `internP_ref`, `internS_ok`: for word fields that hold the row `r ≠ .none`, it is `internV r`, and `Rep` holds again (new columns zero: `PC.fit`) | `internS_err`: `.cap` only | proved |
| `mkAppP`, `mkAppS` | `mk_app` `:388-463` | `mkAppP_ref`, `mkAppS_ok`: it is `mkApp2 f more` (extension in place where the old spine ends the pool) | `mkAppP_refT`, `mkAppS_err`: `.cap` or `mkApp2` fails | proved |
| the row read | `VTAG`, `VA`, `VB`, `VHEAD`, `VNARGS`, the pool | `RepV.key`: the words at an id decode to `rowD` | total | proved |
| `frLookupP`, `farLookupP` | `fr_lookup` `:79-91`, `far_lookup` `:64-77` | `frLookupP_eq`: `= frLookup s f i`; `farLookupP_eq` (the skip pointers) | total | proved |
| `farConsP` | `far_cons` `:41-63` | `farConsP_ok`: the new id denotes `v :: farL next`, old ids keep their lists, `PFar.OK` again | `farConsP_err`: `.cap` | proved |
| `frCommitP`, `frCommitS` | `fr_commit` `:96-138` | `frCommitP_ok`, `frCommitS_ok`: for a candidate row with `FRep cells w fr` and `NoTrail fr.slots` it is `internF fr` (new memo cell zero) | `frCommitP_err`: `.cap` | proved |
| `frForP`, `frForS` | `fr_for` `:227-241` with `fr_make_slow` `:159-209` | `frForP_ok`, `frForS_ok`, `frForS_node`: with the node's mask word and `NF_LP` it is `frFor env n`, the shortcut included (`trim_own`); `fTrimW`, `FRep.trim`, `fPack_trim`: the trimmed candidate row | `frForP_err`: `.cap` or `frFor` fails | proved; the bit loops of `fr_make_slow` against `selE`/`keepL` are left to the program text |
| `frRootP` | `fr_root` `:156-158` | `frRootP_ok`: `internF ⟨inst, []⟩` | `.cap` | proved |
| a hit of the frame cache | `fr_make_c` `:212-225` (`FRCB`) | `frc_hit`: an entry with `FrcOK` is the frame `internF` returns for its key, state unchanged; `FrcOK.mono` | total | proved (the write of an entry: (d)) |
| `evGetP` | `ev_get` `:140-146`; the probe of `eval_app2`, `11_eval.pk:57-81` | `evGetP_eq`, `Rep.evGet`: `= assoc (f, n) s.c.ev` | total | proved |
| `evPutP` | the insertion of `eval_app2`, `11_eval.pk:96-104` | `evPutP_ok`, `RepCa.evPut`, `Rep.evPut`: it is `evPut f n v`, and keeps `tyf` | `evPutP_err`: `.cap` (given the frame id is a row) | proved |
| `tytGetP`, `tytPutP` | `tyt_get` `:148-155`; the full-grade store of `infer` (`13_tc.pk`) | `tytGetP_eq`, `Rep.tyfGet`, `tytPutP_ok`, `RepCa.tyfPutN`: `assoc (.node n f) tyf` and `putTyf2` at a node key; `Rep.tyfGetV`, `RepCa.tyfPutV`: at a value key (`VTYF`) | `.cap` | proved, with the type word and the origin decoded, (a), (c) |
| `tabGetP`, `tabPutP` | `tab_get` `01_tab.pk:36-49`, `tab_put` `:97-115`, `tab_grow` `:51-72` | `tabGetP_eq` (`= assoc`), `tabPutP_ok` (the cons, growth included); `TabMap.get`, `TabMap.put`; instances `RepCa.putTyioN` (`T_TYI`), `putChk` (`T_CHKM`), `putGuard` (`T_GUARD`) | `tabPutP_err`: `.cap` | proved |
| the columns | `VWCC`, `VW`, `VRED`, `VUNF`, `VTY`, `VORG`, `VF_PRF` | reads: the fields of `RepCa` (`colGet = assoc`); writes `RepCa.putWcc`, `putW`, `putRed`, `putUnf`, `putTyioV`, `putOrg`, `putPrf` (the cons, for a row id) | total | proved |
| direct-mapped arrays | `LCB`, `CVB` | `RepCa.putLc`, `putCval` (`lcPut`, `cvPut`; reads: `ColRep`) | total | proved (the generation tag of `CVB` is the memory relation's) |
| stack and budget | `SIPB`/`G_SIPN`, `G_FUEL` | `RepCa.setSip`, `setBurn` | total | proved |
| node reads | `NA`, `NB`, `NC`, `NTAG`, `NLP`, `NM1`, `NMOVF`, `nd_mask` (`00_defs.pk:31-67`) | `RepN.read` (the words decode to the row), `RepN.lp`, `RepN.m1`, `RepN.movf`, `NRep.keep` (the mask word against `Mask.keep`) | total | proved (the 32-bit word `NMW` with the wide masks: memory relation) |
| constant-table reads | the `C*` and `R*` macros, `CX` (`00_defs.pk:140-193`) | one field of `CRep` per macro; `RepCt.rules` (the rule window), `RepCt.body` (a field-type body) | total | proved as a relation; `CPD` has no L2a field |
| reset | `region_reset` `:482-509`, `tab_reset` `01_tab.pk:137-154` | `RepCa.empty`, `Rep.reset`, `TabOK.empty`: the emptied caches represent `{}` (the state of `Bnd.reset`) | `.cap` (the generation counter) | proved; the stores after the reset (`RepV`/`RepF` of the one-row stores) are hypotheses |
| the frame rule | all | `Rep.cache` (a cache write keeps the four stores' relations), `Rep.liftV`, `Rep.liftF` (a store primitive keeps everything else; `RepCa.fit`), `RepV.congr`, `RepF.congr`, `RepN.congr`, `RepCt.congr` | | proved |
| the order of the `T_EV` probe | `eval_app2` (probe, then strictness) | `ev_probe_first` from the new field `State.COK.evS` (`EvStrict`: an `ev` entry exists only at a strict head) | | proved |

**What remains of the interface** ((a) and (c) are done, the rest is open):

(a) **`V_LAMTY`: DONE (twenty-fourth unit).** The program's value ids are the disjoint union of
    the L2a ids and a second hash-consed store of pairs (node, frame), `PV.lts`; `T_VT` holds
    `Nat ⊕ Nat` (`TW`, `VK`, `keyT`). `internLT_ok` / `internLTS_ok` (`intern(V_LAMTY, n, f, 0)`:
    the word returned denotes `T2.lamTy n f`, the flat state is the same one, still
    represented), `internLT_err` (`.cap` only), `decT` (a type word to its `T2`), `Rep.tyEq`
    (equal type words are equal types, and conversely).
(b) The pair caches: `pair_hit`, `pair_store` (`14_cv.pk:3-47`) over `T_POS`/`T_NEG`, the cells
    `PDB` and `T_PX`. `PC.posHit`/`negHit` are the hit functions; to prove: `pair_hit` computes
    them and `pair_store` is the cons up to `posHit2`/`negHit2` (the store drops entries a
    later hit does not need). 300–400 lines.
(c) **`T_TYO`: DONE (twenty-fourth unit).** The origin record beside a type entry denotes the
    `Pend2` component (`OgOK`, `decO`); `TyD` states what a type word and its origin entry
    denote together. Reads `Rep.tyfGet` (node key), `Rep.tyfGetV` (value key); stores
    `Rep.tyfPutN`, `Rep.tyfPutV` (`og_store`, then the word, after a miss: the cons of
    `putTyf2`), failing with `.cap` only (`tyfPutNP_err`, `tyfPutVP_err`).
(d) The frame builders with pushed slots: `fr_open` `:243-248`, `fr_make_n` `:251-300`,
    `fr_build` `:302-332`, `fr_intern` `:335-341`, and the write of a frame-cache entry: the
    candidate row of `v :: slots` (the mask shifted, `far_cons` of the slot that leaves the
    word) against `frMake`/`frBuild`. `fPack_trim` and `farConsP_ok` are the two halves.
(e) The `vd` columns (`VVD`, `FVD`, the far cell's `vd`): "column = `vdOf`/`fvdOf`" (2.4).
(f) Second caches with no L2a cell: `VTY`/`VTYF` of a thunk or closure against the node key,
    `pi_dom`'s cache, `VF_CLASS`, `CPD`, `T_SUB` (each "the cell holds what the function
    returns"); the scratch areas (`G_SS`, `LSPB`).
(g) `eval_n`/`tel_apply` and `unit_like`'s nested trimming: a lemma about L1 values (`eval`
    of a `∀` node in the root frame followed by `np` codomains is `eval` of the peeled body
    in the frame of the arguments), 300–500 lines, not started.
(h) The `RefK` corollaries of the cache writes (each is `Rep.cache` with the rule of the
    policy hook), and capacities in words where the model counts rows.
(i) Reification (ON HOLD: the lifting experiment decides whether packed texts are lifted
    from the Pancake bodies or written as `Prog`).

**L2a definitions changed in the twenty-third unit** (the statements of `nm_model`, `nm_modelS`,
`nm_modelL2` are textually unchanged; `Inv` in the hypotheses of `nm_modelL2` is stronger by
the two fields, both true of the start state: `st0_wf`, `State.COK.empty`):
`State.WF.fcanon` (`NoTrail` of every stored slot list; `NoTrail` moved from `L2/Pack` to
`L2/Store`, `trimGoI_noTrail` to `L2/Eval`); `internF_spec` takes `NoTrail fr.slots`
(callers: `Eval`, `Beta`, `Iota`, `Env`, `Record`, `UnitLike`, `Subst`, `SubstCov`, `Bound`);
the positivity conjunct of `GosSim` (`L2/Subst`) carries `NoTrail`; `State.COK.evS`
(`EvStrict`) with one more hypothesis of `evPut_spec`, discharged in `eval_sim`
(`strictHead2_le`).

The probe of `intern` compares decoded rows in the model and words in the program; they agree
where the word fields a row does not use are zero (`intern_new` writes them so): a fact of the
memory relation. The hash function is a parameter (`home`).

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

9. **The origin question of section 9.4 risk 2 is settled without hooking more L1 sites**
   (third unit). The premise "the Pancake `eval_c` writes an origin at every `ev` miss,
   whatever the caller" was true of nm-pancake at 223c59b and is false from ffff1fd on
   (re-read at eb8cb9e): `src/11_eval.pkt` generates TWO copies of the evaluator. `eval`,
   `eval_c`, `force_app`, `eval_n` write no origin. `evalw`, `evalw_c`, `force_appw`,
   `evalw_n` (the lines `//W`, `11_eval.pkt:67,76`) write `org[v] = (frame << 32 | node)` for
   a `V_APP` value whose column is `0`, at an `ev` miss AND at an `ev` hit. The writing copy
   is called only at β (`apply`, `apply_all`: `11_eval.pk:296,306`), ζ and the force of a
   thunk (`core_step`: `12_red.pk:44,47` and `force_appw`), δ (`unfold`: `12_red.pk:143`,
   only when the `VUNF` cache is empty) and the codomain of the FULL walk
   (`13_tc.pk:119,403,432`). These are sites where L1 already has its hook (PROOF-ARCH 20.1).
   So at every point "what L2 wrote ⊆ what L1 appended", which is what `Policy.trace` needs;
   the L1 sites without a hook (projection type walks, ι certificates, `unit_like`, `case3`,
   `dom0`, record top, the pure walks) use the non-writing copy in Pancake and need nothing.
   L2 follows: `eval ops (wr : Bool)`, one definition, the flag is the copy.
   One L1 change was needed: `putOrgs` now applies the policy at EVERY call, also with an
   empty list (5 lines, `NM/S/State`; `nm_modelS` unchanged), so that the number of policy
   applications of an L1 run is a function of its control flow and not of whether an origin
   list happens to be empty. If total hooking is wanted later anyway: the direct `eval` sites
   of `NM/S` have `EvOk` at hand (`hc.evOkDom`, `((hc.mono _).evOk (fresh_good _)).trim`,
   root frames from `m.wf.consts`); the pure walks (`openParamsM`, `guardRowsM`, the literal
   expansions) would each need an `orgsX` list with its goodness lemma (300–500 lines).
10. **The stateful L2 functions live in a writer-style monad `K`** (`L2/Tab`): the outcome
   carries the list of origin-table snapshots taken at the points where L1 applies its
   policy (`K.snap`, `K.hook`). `Sim env tr pre m2 mS R`: from related states (`Inv`,
   `TRel`), if the trace `tr` agrees with the run's snapshots from the L1 clock on
   (`AgreeSeg`), the L1 computation `mS` under `Policy.trace tr` has the same outcome kind,
   related results, related tables, and its clock advanced by the number of snapshots. The
   snapshots are ghost: no Pancake counterpart, nothing in the state. (A ghost log in the
   STATE was tried first and is circular: the agreement hypothesis would be needed at
   intermediate states that the hypothesis itself quantifies over.)

11. **The constant table is state, read-only for the engine** (fourth unit). `State.ct : CTab`
   (`Nat → CEnt`, keyed by the constant's NAME id as `CIB + (c << 7)` is) and `State.cfg`
   (the literal flags and the two `Bool` ids) are fields of the L2 state; `State.Le` says they
   do not change, so every engine function keeps them for free and the record driver (U7) is
   the only writer. Their relation to the L1 environment, `CtOK env s`, mentions `env`, so it
   is a conjunct of `TRel` (which is the only invariant that has `env`), not of `State.WF`:
   every `Sim` rule then carries it (`Sim.readT`, `Sim.readLT` expose it). `CtOK` contains
   `EnvWF env`. A row is DECODED (L2a): `lps` is the list of level-parameter NAMES where
   Pancake has a list id (`CLPS`), `tbl` is the projection table as an option.
   The column `VUNF` (`Tabs.unf`) is a pure-function cache like `cval`, but its row
   ("the body `deltaBody env c us`") needs `env`, so it sits in `Tabs` with its row in
   `TRel.unf`; it is not an L1 table and its write is not a policy point.
12. **The table-order deviation is resolved without changing `TRel`** (it stays EQUALITY of
   the association lists, L2 written in L1's recursion order). Reason: the order of the
   entries matters only to whoever relates the L2 list to something else. Towards L1 the
   lists are equal by construction. Towards Pancake the relation is necessarily a LOOKUP
   relation, because the Pancake table is a column (`VWCC(v) = (assoc v wcc).getD 0`), and
   under a lookup relation the order of writes to different keys is invisible; writes to the
   same key inside one loop run all store the same value (`cur`/`res`). Inference and
   conversion read `wcc`/`w` only through `assoc`. So nothing later needs the weaker
   `TRel`, and weakening it would cost the "same control flow" argument of section 4. What
   the Pancake proof needs instead, and L2 does not yet prove: (a) all writes of one run of
   `whnf_core_run`/`whnf` happen at the end, contiguously, in L2 as well (true by inspection:
   the puts are on the return path of the recursion); (b) `wcc`/`w` values are fixed points
   (`assoc r wcc = some r` for a reducible value `r` in the range), because the Pancake loop
   re-writes `wcc[m] = m` after a memo hit `m` (`12_red.pk:31`), a no-op only under (b).
   (b) is an L2 invariant, DONE in the seventh unit with a change of the writes: decision
   17 (was: est. 150 lines; needs "the result of
   `whnfCore2` is stuck or memoised to itself").
13. **Numerals: the denotation is read, one service creates.** (`L2/Lit`.) A numeral is a
   literal row `(kind, x)` with `Atoms.lit kind x = natVal n`. L2a reads `n` from the
   denotation and computes an operation by the specification `natOpResult`; the only service
   is `LitOps.mkNat m` (the row of the numeral `m`, in a grown atom store, or a failure) with
   the contract `LitOps.OK`: `a.Ext a'`, `a'.lit k x = natVal m`, hash-consing kept. It is
   satisfied by (i) the engine at eb8cb9e (`mk_small`: `(V_NAT, m)` below `2^32`, else
   `E_DEFER`; operands above `2^32` are refused before the operation, i.e. Pancake fails
   where L2a would go on, which the direction "Pancake returns ⇒ L2 returns the same" allows),
   (ii) verified bignum routines on digit strings (each proved against `natOpResult` on the
   strings' values), (iii) an FFI (the same statement, assumed). For (ii) and (iii) `mkNat`
   allocates ids, and `Atoms.Ext.lit` (today: the denotation function is unchanged) must first
   become "ids in use keep their denotation" with a counter, as for levels; `NRec.AtomsOK`,
   `RowOK` and `Atoms.Inj.lit` get the bound (est. 200 lines in `Store`/`Inj`/`Eval`). Not
   done because (i) needs no allocation.

14. **The type memos are keyed by `TKey`; a λ-type is a `T2`, not a value row** (sixth unit,
   `L2/Store`, `L2/TyKey`). L1 keys `tyf`/`tyio` by a VALUE, and for a node under a frame by
   the thunk (closure) of the node over the trimmed frame (`nodeKey`); Pancake keys `T_TYT`/
   `T_TYI` by `frame << 32 | node` and creates no value row. L2a: `TKey = val v | node n f`,
   read by `absKey` (`node n f` ↦ `nodeVal (absN n) (absF f)`). A value key must not be a
   thunk or closure row (`KOK`; those are typed through their node), which makes `absKey`
   injective (`absKey_inj`, from `absV_eq_iff`, `absN_inj` and the new `absF_inj`), so a
   lookup by the L2 key is L1's lookup by the value (`assoc_map_key`) and `TRel` stays
   equality of lists. A type is `T2 = val v | lamTy n f` (`absT`: `TVal`), an origin is
   `Pend2 = Option (frame id × List (level × value id))` (`absPend`). L2a has NO `V_LAMTY`
   row: `VRec`, `absV`, the injectivity proof and every proved module are unchanged. The
   Pancake row `intern(V_LAMTY, n, f)` is the L2b image of `T2.lamTy n f`.
15. **9.6 item 5 needs no L1 function** (this replaces "to be done on the L1 side"). In L1
   and in L2a a λ-type cannot occur where a value is expected, by typing (`TVal`/`Val`,
   `T2`/value id). Every Pancake branch on `V_LAMTY` in a value position was traced at
   582ca39 and is unreachable if no `V_LAMTY` id is ever passed where a value is expected:
   `check_lam`'s `ta == V_LAMTY → conv_pi` (its third argument is a `pi_dom`, an `eval` of a
   declared type, or a `pi_cod` of a `V_PI`: `13_tc.pk:299,336,601`, `14_cv.pk:179,547`;
   `check_ty`'s callers pass a domain or a type tested non-`V_LAMTY`: `12_red.pk:633`,
   `14_cv.pk:175,398`), `conv_lamty` (reached from `cv_main` only with a `V_LAMTY` operand;
   `cv`'s operands are terms, domains, codomains of `V_PI`, or types tested first), the
   `V_LAMTY` arms of `infer_val_io`/`infer_val_full_x` (their callers test the tag:
   `is_proof_full`, `unit_rule`, `is_prop_type_full`), the `V_LAMTY` tests after `whnf` in
   `unit_like`, `former_sort_walk`, the ι certificates. Giving L1 these branches would mean
   new semantics ("the type of the type of a λ-closure") for dead code. Instead the Pancake
   proof carries the invariant "a value id in a `Val` position of L2 is not a `V_LAMTY`
   row" (true of the L2b image by decision 14) and discharges each branch by it. This is an
   argument by reading, not a proof; it becomes one when L2b states the image.
16. **Identity shortcuts and the cheap node walk are in L1** (9.6 items 3, 4; `NM/S/Kit`,
   `S/InferRules`, `S/InferIO`, `S/Infer`). `idChk chk a Ta A`: a type VALUE identical to the
   expected type is accepted without calling `chk` (`check_arg`'s `ta == d`,
   `13_tc.pk:305`; `check_lam`'s `tb != cod`, `:333`; the value walk's `ta != d`); used in
   `walkPS` (both cases) and for `checkLamS`'s recursive check. `idConv cv`: the same for
   `check_lam`'s domain comparison (`d != d2`, `:325`). `inferLetS` calls `chk` without the
   shortcut, as `infer` does at `N_LET` (`cv` itself starts with `a == b`, `14_cv.pk:52`).
   `inferIONS` is `infer(n, env, 0)`: a bound variable, a constant, an application and a
   `let` are typed through their VALUE (`inferIOS`; the last two under the trimmed frame), a
   `λ` fails, a sort and a literal directly, a `∀` and a projection node recurse on their
   sub-nodes with the memo `tyio` at `nodeKey`; `inferIOS` at a `∀`-closure IS the node walk
   (`infer_val_io`: `tg == V_PI → infer(VA, VB, 0)`). `inferPiIOS` takes (node, frame, value)
   (`IoEFnS`), `inferProjIOS_sound` a claim for its subject only. An application or `let`
   node has no L1 memo entry of its own at the cheap grade: Pancake's `T_TYI` entry for it
   (`13_tc.pk:564`) is a second cache of the value's `VTY` entry (section 8).

17. **The fixed points of `wcc` and `w` are an invariant, at the price of guarded writes**
   (seventh unit; closes decision 12 (b)). `FixC s r`: the row of `r` is not reducible by its
   tag, or `wcc` holds `r` for `r`; `FixW` the same for `w` and `whnfTag`. `Inv.fixC`,
   `Inv.fixW`: every id the column holds is one. The invariant is NOT provable for the
   columns as L1 and Pancake write them: `memo` writes its key after the computation, and a
   nested run (ι's oracle calls, a probe under another budget) may have written the same key
   with another id in between; L1's `putW` then hides the earlier entry (first-wins `assoc`),
   Pancake's `st32` overwrites the cell, and an id the column held elsewhere for a third key
   is no fixed point any more; Pancake's re-write `wcc[m] = m` after a hit then differs from
   L1. Nothing we have proved excludes this, and it was not shown to occur. Resolution:
   `putWcc2`/`putW2` FAIL with `Err.internal` unless the key has no entry or holds the id
   being written (a same-id write conses a duplicate, so `TRel` stays equality with L1's
   list); L1 is unchanged (L2 fails more often, decision 5). With the guard, a column keeps
   what it holds, which is stated once as two fields of `State.Le` (`wcc`, `w`: lookup
   monotonicity under every growth), so `FixC.mono`/`FixW.mono` hold across arbitrary
   computations and the knot's proof carries the fixed point through the projection case.
   The Pancake side: an explicit test at the three write sites, or a proof that the cell is
   `0` or equal (section 10). Uses: 9.6 item 9 (`whnfS_again`), and the Pancake proof of the
   two loops.
18. **Coverage is a property of rows, checked against L1's `Covers`** (seventh unit).
   `RCov s`: for every `lam`/`pi`/`thunk` row `(n, f)`, `Covers (absN n) (absF f).slots`.
   It is syntactic in the store (one statement per row, no recursion through values) and
   implies the semantic fact (`RCov.wf`: every id denotes a `Val.WF` value) by induction on
   ids. Preservation is by `Plain s s'` ("the rows added are no closures or thunks") for
   every operation but the four that create such rows (`eval`'s closure and thunk cases, β's
   frame, ζ's frame, `substm`), each of which is an L1 covering lemma (`trimFor_covers`,
   `Covers.app`/`.letBody`/`.stripLams`, `beta_covers`). `Inv.cov`; `Sim.lift` and `sim_hook`
   ask for `RCov` of the result. A node under a frame enters a simulation with the hypothesis
   `Covers e fr.slots` (the shells, `Sim.evalL`); the record driver starts from closed nodes
   (`Covers.of_closed`).
19. **`neverPi` is the tag test** (seventh unit; 9.6 item 10). See 9.6: with `RowOK` of a
   thunk row strengthened to "application or `let` node", `neverPi (absV s v)` is "row of `v`
   is not a `∀`", and the cheap grade's F1/F2 tests are the Pancake tag tests.

20. **The two knots are tied by oracle levels, as in L1** (eleventh unit, `L2/Conv`). L1 has
   no single fuel knot of conversion and inference: the machine of level `j + 1` (reduction,
   inference, conversion, each its own fuel knot, at fuel `j`) calls the conversion, the
   check, the cheap inference, `is_proof`, `iota_case3` and `major_is_proof` of level `j` as
   an oracle (`stepOracleS`, `oracleAtS`, `machineOracleS`). Inference never calls the
   conversion of its own level (`checkS` calls `O.conv`); conversion calls inference of its
   own level (`inferS … n`) and the oracle's `is_proof`. L2 has the same tower: `Orc6` is the
   flat image of `OracleS` (six fields, `Orc6.OK`), `step2 o n` builds the oracle one level up
   from the flat knots over `o` (`convT2`, `inferP2`/`check2`, `inferIO2`), `orcAt2 j` is the
   level, and `tower_ok` is the induction on `j`: `(orcAt2 j).OK env tr (machineOracleS
   (Policy.trace tr) env j)`. One combined fuel knot was not written because it would not be
   L1's recursion, and the simulation is call for call. What is not yet flat text is a
   function of the oracle of the level below (`Parts`: `sub`, `arms`, `cva`, `isProof`,
   `case3`, `majorIsProof`), with the statement "over any oracle that simulates an L1 oracle
   `O`, the part simulates the L1 text over `O`" (`Parts.OK`). The Pancake program has no
   levels: a Pancake run corresponds to the level and fuel at which every call returns
   (decision 4).
21. **The pair caches are L1's lists; the Pancake cell structure is a lookup relation**
   (eleventh unit). `Tabs.pos`, `Tabs.neg : List ((Nat × Nat) × Option Nat)`, consed at a
   write as L1 does; `Tabs.sip` (the in-progress pairs), `Tabs.prf` (the `is_proof` memo).
   Their invariant and relation (`CvInv`, `CvRel`: the L1 lists entry for entry, `sipOn =
   true`) are the last fields of `TyInv` and `TyRel`, so `Inv` and `TRel` kept their shape
   and no earlier proof changed beyond the two structures' constructors. The Pancake cell
   (`T_POS`/`T_NEG`: one type or a pair number; `PDB`: the first type of a numbered pair;
   `T_PX`: the others) is related to the list by the two hit functions only: `pair_hit(T_POS,
   0, key, ty) = posHit2 (assoc2All a b pos) ty`, `pair_hit(T_NEG, 1, …) = negHit2 …`. Under
   that relation `pair_store`'s case analysis (`14_cv.pk:19-48`) is "cons, up to the hit
   functions": an untyped positive entry replaces the cell's type (it answers every query),
   an untyped negative write on a pair that has an entry is dropped by `cv` and by
   `pair_store`, a typed negative write replaces an untyped cell (both answer the untyped
   query; only the typed one answers its type). Read, not proved (section 10).

22. **Retention across records is a boundary relation between two runs of `nm_check`**
   (fourteenth unit, `L2/Bound`, `L2/Record`). `Run2` carries the state of the flat machine:
   its state argument is the state the last run of `nm_check` left. Before a theorem or
   definition record the driver takes it across `Bnd s s₀`, and the record runs from `s₀`
   (`Rec2 env s₀ s₁ …`, which asks `CtOK env s₀` and the two nodes, and nothing of the caches).
   `Bnd.reset`: `Inv s₀`, empty caches, nothing else (the stores and the atom stores of `s₀`
   are unrelated to those of `s`). `Bnd.keep`: `s.atoms.Ext s₀.atoms`, the node store extended
   at the end, the SAME value rows, frames and caches, `s₀.WF`, `s₀.atoms.Inj`; the constant
   table and the literal cells are free. What the loop carries is `Carry env s t`: `Inv s` and
   `TRelN env₀ s t` for an environment `env₀` that the current one extends (`EnvLe`: a stored
   constant stays the same constant; proved for the three steps from `headerB`'s freshness
   guard and con-leche's `checkDecl_fresh`). `TRelN` is `TRel` without `CtOK`: nothing else of
   `Inv`/`TRel` reads the constant table (`Inv.setCt`, `TRelN.setCt`), and the two rows that
   read the environment (`dred`, `unf`) are monotone in it (`deltaStep_envLe`,
   `deltaBody_envLe`). `Bnd.rel`: after a boundary the state has `Inv` and `TRelN env` with an
   L1 state `t₀` with `t₀.Sub t` and the same clock; that is what `nmCoreS.Run` admits, so no L1
   change was needed. The record then runs under `Policy.trace` from `t₀` (after `keep`:
   `t₀ = t`; after `reset`: the empty tables at the clock of `t`).
   **Not covered** (section 10): a record of another kind that runs the engine in the retained
   region. `Run2.old` leaves the state alone, so after such a record only `Bnd.reset` matches
   the program.
23. **Bignum ids reused between records are compatible with the model as it is** (fourteenth
   unit; nm-pancake efe05c2). `bg_trim` runs only inside `region_reset`, i.e. only at a
   `Bnd.reset`, and `Bnd.reset` relates the new atom stores to nothing: the ghost function
   `Atoms.lit` of the new state is chosen anew. `Atoms.Ext.lit` (the function is unchanged) is
   asked only by `Bnd.keep` and inside a record, where no id is dropped. What the Pancake must
   guarantee is in the hypotheses the reset state already has: `NodesOK`, `CtOK` and `NR` of
   the state after the reset, under its own `lit`: a literal id held by a node of the new state
   denotes the number the node had. `bg_trim` keeps the ids below `G_BGKEEP` with their rows,
   and `nd_new` raises `G_BGKEEP` above the id of every `N_BIG` node (read; section 10).
   `KeepsInj`/`Atoms.Inj.lit` (hash-consing) of the new state: `T_BIG` is rebuilt from the kept
   rows. Unchanged and still open: inside one region the static `lit` is a prophecy of the ids
   `mkNat` will allocate (decision 13 (ii): the counter).

## 4. Tables that are L1 state, and `Policy`

| L1 table (`NM/S/State.lean`) | L2 | relation |
|---|---|---|
| `wcc`, `w` | value columns `wcc`, `w` (u32 at `v << 5 + 24/28`) | column of `v` is `r ≠ 0` ⇒ `(absV v, absV r) ∈ t.wcc` |
| `red` | aux column `red` | same |
| `tyio` | `Tabs.tyio`; Pancake: column `VTY` (values), `T_TYI` (nodes) | DONE (`TyRel.tyio`, `sim_getTyio`, `sim_putTyio`): key by `absKey`, type by `absV` |
| `tyf` | `Tabs.tyf`; Pancake: column `VTYF` (values, 582ca39), `T_TYT` (nodes), origin part `T_TYO` | DONE (`TyRel.tyf`, `sim_getTyf`, `sim_putTyf`): `(absKey k, (absT T, absPend og))`; frame injectivity is `absF_inj` |
| `pos`, `neg` | `Tabs.pos`, `Tabs.neg`; Pancake `T_POS`, `T_NEG`, pair numbers (`PDB`), `T_PX` | DONE (`CvRel.pos`, `.neg`; `sim_getPos`, `sim_putPos`, `sim_getNeg`, `sim_putNeg`; `posHit_abs`, `negHit_abs`): the L1 list entry for entry through `absPr`; decision 21 |
| `prf` | `Tabs.prf`; Pancake flags `VF_PRF` and the verdict bit (the class bits `VF_CLASS` are a pure cache of the readers) | state and relation in place (`CvRel.prf`); read and write arrive with `is_proof` |
| `chk` | `Tabs.chk`; Pancake `T_CHKM` keyed `(V_LAMTY id << 32) | reduced type` | DONE (`TyRel.chk`, `sim_getChk`, `sim_putChk`): key `((n, f), w)` ↦ (the λ-closure of `n` over `f`, `absV w`). The Pancake value also holds `lvl + 1`: not L1 state |
| `org` | aux column `org` (u64 key `frame << 32 | node`) | first origin wins in both |
| in-progress guard `sip` | `Tabs.sip`; Pancake `SIPB[0 .. G_SIPN)` (ordered key `a << 32 \| b`; `T_GUARD` is the guard of `check_proj_guard`, another table) | state and relation in place (`CvRel.sip`, `.sipOn`): the guard steers control flow (a re-entry answers `false`), so the lists must be equal although the guard carries no claim (21.2) |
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
  `region_reset`, and any partial flush. L2 uses the first two (decision 22: `Bnd.keep`,
  `Bnd.reset`). Inside a record the L1 tables change only by the
  machine's writes and the policy, so the simulation relates the tables by equality with the
  policy of decision 8.
- A `Policy` that mirrors a choice depending on L2-only data (the `ev` table; a table size)
  is a function of the L1 state through the clock `St.clk` (decision 8): `Policy.trace`.
  Today it is used for the origin table only. If a later Pancake version evicts another
  table inside a record, `Policy.trace` is extended to that table; no proof changes.

Proved for `wcc`, `w`, `red`, `org`, `burn` (`L2/Tab`): `TRel env s t` is equality of the
association lists read through `absV` (`absP`), `t.org = absOrg s` (the column in write
order), equal budgets, plus one side condition `dred`: every key of `red` unfolds
(`deltaStep`), because Pancake reads `red` AFTER the unfoldability test and L1 before. `Inv`
(what the stateful functions keep): `WF`, `COK`, `Atoms.Inj`, valid ids in the columns.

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
| 3 origins recorded by the writing copy only | `evalw*` writes `org[v]` when the column is empty, at a hit or a miss, only where called (decision 9) | decision 8 + 9: L1 appends `orgsOf` at its hooks, `Policy.trace` keeps what L2 wrote; `Fr ops wr s s' L` (`L2/Eval`): the entries a run adds to the column are in `L`, none when `wr = false` | done for `eval`, β, and the knot (`sim_hook`) |
| 4 `ORGTY` key | `tyt[(frame, node)]` read by the origin's key | frame injectivity: `absF_inj` (`L2/TyKey`), and `absKey_inj` for the keys | lemma done; the reader is U5 |
| 5 `SPTEL` telescope walk | domain evaluated under the untrimmed frame | `FV(e) ⊆ FV(e') → eval e (trimFor e' fr) = eval e fr` as L1 values; needs `trimFor e (trimFor e' fr) = trimFor e fr`, i.e. `nmask e ⊆ nmask e'` bitwise when the loose indices are included, INCLUDING the overflow bit (unchecked; if false at overflow, a second L1 function `spineTelS` with the same soundness proof) | L1 lemma, before U5 |
| 6 PO-35 node walk of inference | types nodes, L1 types values | decision 7: L1 gets `inferNS` on (node, frame), sound against `TyRowS`; L2 refines it by equality | done: L1 in the fifth unit, L2 `knot2_sim` (tenth unit) up to the arms of `Arms.OK` |
| 8 σ without unused entries | omits `(l0, a)` when the body does not mention the variable | `substVs` unchanged by removing an entry whose level does not occur in the value. Not proved. `subst_fix` (proved) is the neighbouring fact "no level of σ below `vd`"; the entry-removal lemma is an induction of the same shape and is needed only where the σ is built (U5) | NOT NEEDED any more: nm-pancake 9a05134 stores every entry (9.6 item 10) |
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
| L1 | `NM/S/State` | `putOrgs` applies the policy at every call (decision 9) | - | 5 (done) |
| L1 | `NM/S/Infer`, `S/InferRules`, `S/Kit`, `S/Proj`, `S/Core` | `inferNS` (decision 7), full grade: `nodeKey`, `nodeArgs`, `nodeStepS`, `inferNodeS`, `inferNS` in the knot with `inferPS`/`checkS`, the record driver on nodes | - | +395 net (done) |
| L1 | `NM/S/Kit`, `S/InferRules`, `S/InferIO`, `S/Infer` | 9.6 items 3, 4: `idChk`, `idConv`; the cheap node walk `inferIONS` in one knot with `inferIOS` | - | +293/−37 (done; items 1, 2 were done in Pancake, item 5 needs nothing: decision 15) |
| U4b | `L2/Eval` (in place), `L2/Subst` | the two copies of `eval` (`wr`), `Fr` (origin frame of a run, `Atoms.Inj` kept), `fresh2` | 1 (`fresh`) | +209 in `Eval`, +36 in `Beta`, +24 in `Subst` (done) |
| U4c | `L2/Tab` | monad `K`, `Sim` and its rules, `Inv`, `TRel`, the columns `wcc`/`w`/`red`, the budget, the origin hook | 8 (table operations, `tick`, `putOrgs`) | 635 (done) |
| U4d | `L2/Whnf` | the knot `applyAll2`/`whnfCore2`/`whnf2` over `Steps`; `knot_sim` | 6 (`applyAllS`, `whnfCoreS`, `whnfS`, `memo`, `forceThunkS`, `applyHeadS`) | 594 (done) |
| L1 | `NM/EvalTotal` | `eval` of a covered node without `fvar` returns; `deltaStep_isSome_iff` | - | 111 (done) |
| U4e-1 | `L2/Store`, `L2/Tab` (in place) | constant table and literal cells as state, `CtOK`, `VUNF` | 0 | +150 (done) |
| U4e-2 | `L2/Env` | `InstOps`, `rootFrame`, `headArgs2`, `unf2`, `delta2` | 3 (`deltaStep`, `deltaBody`, `orgsDelta`) | 304 (done) |
| U4e-3 | `L2/Core` | `evalHA`, `projCtor2`, `proj2`, `core2`, `Sub` | 6 (`evalHeadArgs`, `projStep`, `projRed`, `coreStepS`, `appStepS`, `zetaStep` wired) | 541 (done) |
| U4e-4 | `L2/Lit` | `LitOps`, readers, `natRed2`, `byteRed2`, `lit2`; `steps`, `steps_ok`, `knot_sim'` | 6 (`rawNat?`, `rawBytes?`, `natResult`, `reduceNatS`, `reduceByteS`, `reduceLitS`) | 545 (done) |
| U4e-5 | `L2/Iota` | recursor columns of the constant table; `peek_ctor`, `major_to_ctor` (K, structure η), `prepare_major`, `iota_certs`, `iota`; over an L2 oracle `Orc2` (conv, check, inferIO, isProof, case3, majorIsProof) with contract | ~14 (`peekCtorS`, `rescueKS`, `rescueEtaS`, `majorToCtorS`, `prepareMajorS`, `litToCtor`, `fireLevels`, `fireParams`, `evalList`, `convAllS`, `certWalkS`, `iotaCertsS`, `iotaFireS`, `etaRescueTable?`) | 1,400–2,000 |
| U4e-6 | `L2/Lit` (in place) | `projLit` (`str_to_bytes`, `byte_lit_data`: values built by `mk_const`/`mk_app`, to be shown equal to `eval (byteLitData b)`); a byte-array service like `mkNat` | 2 | 300–450 |
| U5a | `L2/Store`, `L2/TyKey`, `L2/Tab`, `L2/TyTab` | the type memos as state: `TKey`, `T2`, `Pend2`, readings, injectivity, `TyInv`/`TyRel`, reads and writes, `fr_for` as a `Sim` rule, the node key | 6 (`getTyio`, `putTyio`, `getTyf`, `putTyf`, `getChk`, `putChk`) + `nodeKey` | 260 + 228 + 90 in `Tab` + 30 in `Store` (done) |
| U5b | `L2/Infer` | `Sim.evalL`, the three memo rules, the shells `inferNode2`, `inferIONode2` over `Leaf2` | 2 (`inferNodeS`, `inferIONodeS`) | 415 (done) |
| U5c-1 | `L2/Cov`, `L2/Tab` (in place) | coverage as an invariant: `RCov`, `Plain`, `RCov.wf`, `eval_ret`, `eval_rcov`, β, ζ, `force_app`; `Inv.cov`; L1 `defn_value_closed` | 0 | 573 + 130 (done; est. 300–500) |
| U5c-2 | `L2/Store`, `L2/Tab`, `L2/Whnf` (in place) | fixed points of `wcc`/`w` (decisions 12 (b), 17): `FixC`, `FixW`, `Inv.fixC/fixW`, guarded writes, `knot_simF`, `whnfS_again` | 0 | +367/−90 (done; est. 150) |
| U5c-3 | `L2/Ensure` | `neverPi_abs`; `ensure_sort`, `ensure_pi` | 2 (`sortOfS`, `piOfS`) | 160 (done) |
| U5c-5 | `L2/Walk` | the spine walk with the origin, the `N_APP` arm, the node step | 5 | 983 (done) |
| U5c-6 | `L2/Knot`, `L2/Store`/`Tab` (in place) | **the fuel knot** `inferIO2`/`inferION2`, `inferP2`/`infer2`/`check2` over `Orc2` and `Arms` (`knotIO_sim`, `knot2_sim`, `knot2_flat`); the literal leaf and `leaf2_ok`; the cheap node step (`inferPiIO2`, `nodeStepIO2`) | 8 (`inferIOS`, `inferIONS`, `inferPS`, `inferNS`, `checkS` as knots; `litType`, `inferPiIOS`, `nodeStepIOS`) | 615 + 15 (done) |
| U5c-7… | `L2/Proj`, `L2/ValWalk` (new) | the four arms of `Arms.OK`: `infer_proj` with the guard at both grades (projection and inductive columns of the constant table, `former_sort_walk`, the guard rows), the value step of the full grade (`tyf` at a value key, `getOrg`/`orgThunk`, `inferStepS` at an application value and a projection value), the value step of the cheap grade (`inferIOStepS`: `walkIOS`, the `redHead` cases); then the `is_proof` readers and the telescope mode | ~25 | 2,300–3,600 |
| U5c-4 | `L2/SubstCov`, `NM/EvalVd` (L1), `L2/Binder`, `L2/Check`, `L2/TyKey`/`Store` (in place) | `substm_rcov`, `substFr`; `eval_vd`; the sort leaf over `LvlOps`; `ensure_sort` on a type; `N_PI`, `N_LAM`, `N_LET`; `check_lam` after the reduction, the id tests, `check_ty` under the verdict memo; `TOK` with coverage, `Pend2` with the root's node | 9 (`ensureSortS`, `inferPiS`, `inferLamS`, `inferLetS`, `checkLamS`, `checkS`, `idChk`, `idConv`, `lamLevel`) | 297 + 164 + 518 + 440 + 40 (done) |
| U6-1 | `L2/Store`, `L2/TyKey`, `L2/Tab`, `L2/TyTab` (in place) | the tables of conversion as state: `pos`, `neg`, `sip`, `prf`; `CvInv`, `CvRel` | 0 | +130 (done) |
| U6-2 | `L2/Conv` | the pair caches (`getPos2`, `putPos2`, `getNeg2`, `putNeg2`, the hit functions); `cv` (`cvShell`, `cvMain2`, `sim_cvShell`); the fuel knot `convT2`/`lazy2`/`convU2` over `CvArms` (`knotCv_sim`); the tower (`Orc6`, `Parts`, `step2`, `orcAt2`, `tower_ok`, `knot2_tower`, `conv_tower`) | 9 (`getPos`, `putPos`, `getNeg`, `putNeg`, `posHit`, `negHit`, `convTS`, `checkValS`, `stepOracleS`/`oracleAtS`) | 702 (done) |
| L1 | `NM/S/Conv` | 9.7 items 8, 9: the literal gate of the probe at a `Nat` literal only; the literal step is `reduceLitS` | - | +9/−7 (done) |
| U6-3 | `L2/Lazy` | DONE (twelfth unit): `LvlCmp`; one round of `cv_lazy` (`lazyArm`, `lazyArm_ok`) with `cv_pi`, `lam_rule`, the `Nat` rule, the probes, `unfoldable`/`unfold`/`one_sided`/the δ phase, `head_ok`, the stuck phase; over `LzArms` (`moreStepS`, `appRuleS`, the string arm of `one_sided`) | 14 | 1,618 |
| U6-4 | `L2/Spine`, `L2/ConvU`, `L2/More`, `L2/CvArm` | DONE (thirteenth unit): `app_rule` with `spineT`, `headTy`, `convArgs`; `lamsRule`, `conv_u`; `ext_gate`, `extMore`, `moreStepS`; `lazyArm` in `Parts` (`partsOf_ok`) | 9 | 1,083 (done) |
| U6-5… | `L2/Conv*` (new) | what is left (`seta_rule`, `unit_rule` with `unit_like`, `same`, `is_proof` with the readers, the string arm; 1,800–2,800) of: the three rules of `CvArms`: `lazy` (quick tests with a level-comparison service; `cv_pi`; `lam_rule`; the `Nat` rule and the literal step with the probe; `unfoldable` ranks, `one_sided`, `unfold`; `head_ok`, `app_rule` with `spineT`; η; `ext_gate`; `seta_rule`; `unit_rule` with `unit_like`), `convU`, `same` (closure and origin congruence under `sipGuard`); then `is_proof` with the readers | ~40 | 4,300–6,800 |
| U7 | `L2/Record` | DONE (thirteenth unit): `engineRecord2`, `sim_engineRecord`, `Rec2`, `Run2`, `nm_modelL2` by `nm_modelS`; reset before every record (retention: U7b) | 1 | 354 (done) |
| U6-5a | `L2/Seta`, `L2/Store`/`Tab` (in place) | DONE (fourteenth unit): `seta_rule` (`setaHead`, `setaTbl`, `etaArgs2`, `seta2`); columns `CF_ETA`, `CLPS` of inductives and constructors | 1 (`setaRuleS`) | 435 + 12 (done; est. 350–500) |
| U6-5b | `L2/UnitLike`, `L2/Tab` (in place) | DONE (fourteenth unit): `unit_rule`, `unit_like`, `is_prop_type_full`; column `CTY`/`CNLPS` of a constructor | 5 (`unitRuleS`, `unitPreS`, `unitLikeS`, `unitFieldsS`, `propTypeS`; `unitShapeM` pure) | 677 + 9 (done; est. 500–800) |
| U7b | `L2/Bound`, `L2/Record` | DONE (fourteenth unit): retention across records: `setCt`, `TRelN`, `EnvLe`, `Bnd`, `Carry`, `Bnd.rel`; `Run2` threads the state; `nm_modelL2` restated | 0 | 350 + 36 net in `Record` (done; est. 200–400) |
| U6-6 | `L2/Same`, `L2/Eval` (in place) | DONE (fifteenth unit): `same_closure` (`closPair`, `slotsShape2`, `orgOf2`/`orgPair2`, `sipGuard2`, `pairEq2`, `entriesEq2`, `same2`); invariant `COK.orgT` | 6 (`sameCS`, `sameClosS`, `sipGuard`, `pairEqS`, `entriesEqS`, `sameOrgS`) | 668 + 74 (done; est. 500–800) |
| U6-7 | `L2/LitList`, `L2/Store`/`Tab`/`Lit` (in place) | DONE (fifteenth unit): `lit_list`, `str_lit_of_list`, the string arm of `one_sided` (`litList2`, `strBuild`, `str2`); `LitCfg.ofList` and eight constant ids, `CtOK'.lits`; service `LitOps.zeroList` | 1 (`oneSidedS` at a string; `strOfListVal` pure) | 381 + 30 (done; est. 200–300) |
| U6-8a | `L2/CvArm`, `L2/Store`/`Tab` (in place) | DONE (fifteenth unit): `major_is_proof` over `is_proof` (`neverZero2`, `majorIsProof2`); columns `CINDUCT`, never-zero flag | 1 (`majorIsProofS`) | 95 + 12 (done; part of est. 250–400) |
| U6-8b | `L2/IsProof`, `L2/FastClass`, `NM/FastClass` (L1), `L2/Store`/`Tab`/`Lazy` (in place) | DONE (sixteenth unit): `is_proof` (`getPrf2`/`putPrf2` on `Tabs.prf`, `isProofFilter2`, `isProofFull2`, `isProof2`) and its reader `fast_class` (`fast2`, `atc2`, `typeNode2`, `termNode2`, `headTC2`, `varTC2`, `constTC2`, `projTC2`); columns `CRESSORT`, `CTBODIES`; `CtOK'.gen`, `CtOK'.bodies`; service `LvlCmp.never` | 3 (`isProofS`, `isProofFilterS`, `isProofFullS`) + the L1 reader `fastV` (new) | 261 + 1,188 + 990 (L1) + 45 (done; est. 350–550 with `case3`) |
| U6-8c | `L2/Case3`, `NM/S/Proj`, `NM/S/Knot` (L1), `L2/Store`/`Tab` (in place) | DONE (sixteenth unit): `iota_case3` (`case3_2`, `neverAt`, `formerSort2`); columns `CNPARAMS`, `CNIDX`; `CtOK'.icaps` | 2 (`case3S`, `formerSortOS` (new)) | 374 + 60 (L1) + 8 (done; est. 450–700) |
| U7-a | `L2/ProjArm`, `L2/CvArm`, `L2/Tab` (in place) | DONE (seventeenth unit): `infer_proj` (`projType2` over `projHead`), `infer` at `N_PROJ` at both grades (`ioProj2`, `projN2`); `Arms.proj`, `Arms.ioProj` discharged over the guard (`Guard`, `Guard.OK`); `Rest` = `sub`, `guard`, `vals`; `CtOK'.tlps` | 0 | 418 + 60 (done) |
| U7-b | `L2/Guard`, `NM/Proj` (L1), `L2/Lazy`, `L2/ProjArm`, `L2/CvArm` (in place) | DONE (nineteenth unit): the body of `check_proj_guard` (`guard2`: `gsAt`, `openParams2`, `guardRows2`, `rowsOk2`, `guardRowsTop2`, `guardTail2`); `Guard`, `Guard.OK` deleted; service `LvlCmp.zww`; L1 `guardRowsM` on the mask bit | 5 (`projGuardS`, `guardRowsS`, `openParamsM`, `guardRowsM`, `rowsOkS`) | 594 + 5 − 14, L1 +32/−17 (done; est. 800–1,200) |
| U7-c | `L2/IoVal`, `L2/CvArm` (in place) | DONE (nineteenth unit): `infer_val_io` at a value (`ioVal2`: `inferAtom2`, `constTy2`, `litTyV2`, `walkIO2`, `ioStep2`, `neutTag2`); `infer_val_full_x` at an atom and a projection (`valP2`); `ValArms` = `appV` (the `V_APP` row of the full grade) | 3 (`ioStepS`, `walkIOS`, `valStepS` away from spines) | 772 (done; est. 800–1,200 for `ioVal`) |
| U7c | `L2/Record` | DONE (fifteenth unit): `Rec2` starts from `recStart` (budget cleared, in-progress stack emptied) | 0 | +30 (done) |
| L1 | `NM/S/ConvRules`, `L2/ConvU` | the identity guard of `conv_u` (`idChk` at the right type) | - | +5/−3 (done) |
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
- `eval`/`evalw`: one L2 definition with a flag. The Pancake copies differ only in the `//W`
  lines.
- The knot (`L2/Whnf`) is written call for call like L1's, by recursion on fuel. Pancake's
  `whnf_core_run` and `whnf` are loops that write `wcc`/`w` for the values on the PATH and
  in another order (and write the self entry `wcc[v] = v` for a stuck value, which L2 also
  does, through `memo2`); L2's recursion writes one entry per recursive call on return.
  RESOLVED by decision 12: `TRel` unchanged; the Pancake-side relation of a column is a
  lookup relation; obligation (b) there (fixed points) is open.
- `core2` fails (`Err.internal`) at a value that is not a thunk, an application or a
  projection, and at a thunk over a node that is neither an application nor a `let`.
  DISCHARGED at nm-pancake 8ed485f: `core_step` throws `E_INTERNAL` in both cases
  (`12_red.pk:44-45,66-67`).
- `unf2`, `delta2`, `projCtor2` read `LLLEN` of a level list as the length of its denotation
  and `CNLPS` as a stored number (`CtOK.defn`: it is the length of `lps`).
- `delta2` passes the NAMES `(ct c).lps` to the instance service; Pancake passes the list id
  `CLPS(c)`. `InstOps.OK` is the statement `inst_mk` must satisfy for that list.
- `unfold` re-tests unfoldability and `VRED` itself; in L2 the knot has done both before
  `delta2` (`unf2`, the `red` memo, `tick2`), in the same order.
- Literal reductions (`L2/Lit`): the dispatch on the constant (`c == G_P_NAT_SUCC`, the table
  `G_P_OPS`, …) is a comparison of NAMES in L2a (`name c = natSuccName`,
  `name c ∈ natBinOpNames`), equal to the id comparison where names are hash-consed and the
  cells hold the ids of those names; the operation is `natOpResult` on the numbers read from
  the denotations (decision 13), where Pancake has one u64 routine per operation
  (`nat_divmod`, the gcd and power loops): each is a Pancake-side lemma "computes
  `natOpResult` below `2^32`, or defers".
- `lit2` is L1's `reduceLitS`: the `Nat` cases, then the byte cases. `reduce_nat` is one
  function that dispatches on the number of arguments first; same calls in the same order
  EXCEPT the flag `G_BYTELIT`, see section 10 (a mismatch).
- L1 reads `deltaStep` before the `red` column, Pancake reads `VRED` after `unfoldable`;
  L2 follows Pancake and `TRel.dred` bridges.
- `K.snap`/`K.hook`: the policy points. No Pancake text.
- Type memos (decision 14): one L2 entry per L1 entry. Pancake has, for a thunk or closure
  VALUE `v` with row `(n, f)`, the column `VTYF(v)` (`VTY(v)` at the cheap grade) next to the
  table entry at `(fr_for(f, n), n)`; and at the cheap grade, for an application or `let`
  NODE, the `T_TYI` entry next to `VTY` of the node's value. Each is a second cache: "if
  set, it holds the type the first cache holds for the same L1 key". L2a models the first
  cache only (a hit on the second is a hit on the first after a pure `eval` that hits `ev`);
  the Pancake proof needs the two statements as invariants of its table relation.
- `inferNode2`/`inferIONode2` read the node row first and call `fr_for` only for a keyed node;
  `infer` calls `fr_for` before the grade test (`13_tc.pk:552`): the same frame, interned
  earlier (no L1 state). At a `λ` node the cheap walk fails before `fr_for`; Pancake reads
  `T_TYI` first (never set for a `λ`) and throws `E_FN`.
- `Leaf2` (the type of a sort node, of a literal node) is a parameter with the contract
  `Leaf2.OK`; `infer`'s `N_SORT` arm and `nat_type`/`str_type`/`bytes_type` satisfy it
  (`leaf2_ok`: `sim_sortTy`, eighth unit; `sim_litTy`, tenth unit).
- Literals: node tags `N_NAT..N_BYTES` map to value tags by `t - 6`; L2 has one `lit kind x`
  row with the same `kind` on both sides.
- `putWcc2`/`putW2` FAIL (`Err.internal`) when the key holds another id (decision 17);
  the Pancake loops write without a test. A requested edit (section 10), or a proof that the
  case does not occur.
- `ensureSort2`/`ensurePi2` fail at a `∀` row (resp. return it) before calling `whnf`;
  `ensure_sort` calls `whnf` on a `V_PI`, which returns at its first line (section 10).
- The shells of inference and `Sim.evalL` take `Covers e fr.slots` of the node under the
  frame: a hypothesis of the simulation, not a test of the program.

- Eighth unit. (a) `LvlOps` (`succ`, `imax`: `lv_mk` of `02_lvl.pk:5-24`) is a parameter
  with the contract `LvlOps.OK` (the id of exactly `Level.succ u` / `Level.imax u v`, the atom
  store grown and still injective), like `AtomOps`. (b) `inferPi2`/`inferLam2`/`inferLet2`/
  `checkLamW2` evaluate what the Pancake arms evaluate, in their order, EXCEPT: `check_lam`
  evaluates the λ's body when its type is a λ-type (`13_tc.pk:335`, for a depth it does not
  read) and `N_LET` evaluates the value twice in that case (`:600,604`); L2 does not (first)
  resp. once: a second `eval` is a hit of `T_EV` on the same frame. (c) L1 evaluates the
  body of a binder under its variable and the value of a `let` before typing; these are pure
  on the L1 side (`eval_total` under coverage) and have no L2 step. (d) `ensureSortT2` fails
  at a λ-type; `ensure_sort` on a `V_LAMTY` id calls `whnf`, which returns it, and throws
  `E_SORT`. (e) `T2`/`Pend2` are sums and pairs of ids, not `V_LAMTY` rows: a λ-type is
  `(node, frame)` (the row's `VA`, `VB`), an origin is `(root node, root frame, σ)` (the `og`
  block's `w0` and `LSPB[off .. off + len)`); "a `V_LAMTY` row is hash-consed on `(VA, VB)`,
  so the id test `tb != cod` on a λ-type is the test on the pair" is a fact for L2b. (f)
  `checkT2` reads the children of the λ node from the node store; `check_lam` reads
  `NB(VA(w))` and `pi_dom(w)` from the `V_LAMTY` row. (g) the level of `check_lam`'s variable
  is `max (max (FVD f) (VVD wa)) (FVD f)` in L2 (L1's `lamLevel` at a λ-closure),
  `max(VVD(wa), VVD(w))` in `13_tc.pk:317-318`: equal when `VVD` of a `V_LAMTY` row is the
  depth of its frame (to be stated with the row, L2b).

- Ninth unit. (a) `walkVal2` is `infer_app_step` at a `∀` (`13_tc.pk:361-371` with
  `pi_cod_og`, `:114-150`): the argument is evaluated only when the codomain node mentions
  its variable (`usesVar`: bit 0 of the node's mask); otherwise the codomain is evaluated
  under `frMake pf pb [0]`, which is the frame L1's `trimFor` gives for any value in the
  unused slot (`trimFor_unused`), so no variant of `frMake` was needed. (b) `checkArg2`
  (`check_arg`, `:295-307`) evaluates the argument BEFORE `check_lam` when its type is a
  λ-type, as the Pancake does; L1 has the value already. (c) `walkLam2` is `pi_cod_walk`
  with `lam == 1` (`:154-190`) EXCEPT the two omissions of section 6 item 8: L2 (as L1)
  always evaluates the argument and always puts `(l, x)` in front of σ; the Pancake leaves
  the entry out when `x == 0` (the caller passes `0` when the λ's body does not mention its
  variable, `:369-371`) and when `len == 0 && x == xc0`. The substituted TYPES agree in both
  cases (entry removal; identity substitution), the stored ORIGINS do not (σ is one entry
  shorter), so this is a difference of table contents and is NOT discharged: section 9.6
  item 10. (d) `walkLam2` reads the node row of the body's λ-type `n'` (to fail where it is
  not a λ: never, by `TOK`); the Pancake tests `VTAG(t) == V_LAMTY` only. (e) The Pancake
  tests "the origin belongs to `w`" at run time (`ld32 og == w`, `:165`) and falls back to
  `w` itself; L2 carries it as the invariant `PT` (root node = the type's node, same
  instance) on every `(T2, Pend2)` pair and in `tyf`, and has no fallback. For L2b: an `og`
  block whose `w` is not the current type must not arise where L2 has `some`; with `PT` the
  two agree. (f) The level of the root's variable is `fvdOf` of the root FRAME in L2,
  `VVD(w0)` in the Pancake (`:170`): equal by (g) of the eighth unit. (g) `inferApp2`
  collects head and argument nodes by `appSpine` (the first loop of `infer_app`, `:377-378`)
  and has no telescope mode (`tel`, `:379-437`: section 6 item 5, still a refinement).
  (h) `og_of_subject`/`og_store` (`:194-246`) have no L2a text: an origin is the second
  component of the pair `tyf` stores (`sim_putTyf`, `sim_memoTyf`); that the Pancake stores
  it only for an `N_BVAR` head and under its `keep` test, and re-reads it through `ORGTY`,
  is a statement about `T_TYO` against `tyf`'s origin column for L2b (section 6 item 4).

- Tenth unit. (a) `check2` at fuel `1` FAILS at a λ-type; L1's `checkS 1` there reduces with
  `whnfS 0` and may answer from the verdict memo. Fuel is a proof device (decision 4): a
  Pancake run corresponds to an L2 run at a fuel large enough, so nothing is to be discharged.
  (b) `inferP2`/`inferIO2` read the row of the value and dispatch on it (`.thunk`/`.lam`/`.pi`
  to the node walk) BEFORE any memo read; `infer_val_full_x` reads `VTYF` first (`13_tc.pk:
  702-`): for a thunk or closure that column is the second cache of section 8 (sixth unit).
  (c) `litTy2` reads the kind of a literal from its DENOTATION (`Atoms.lit kd x` is a `natVal`,
  `strVal` or `byteArrayVal`), where `infer` tests the node tag (`t <= N_BIG`, `N_STR`, else
  bytes, `:551-553`): "the tag of a literal node is the constructor of its denotation" is a
  fact for the ingest (section 10). `LitCfg.strOk`/`.bytesOk` are the conjunctions
  `G_STRLIT && str_table_ok()`, `G_BYTELIT && byte_table_ok()` as stored booleans; the
  Pancake calls the table test at each literal (a pure function of the constant table).
  (d) `inferPiIO2` is the `N_PI` arm at `full == 0`: the same text as `inferPi2` with value
  types and `ensure_sort` on a value.
  (e) Ninth unit (c) is DISCHARGED: at 9a05134 `pi_cod_walk` always puts `(l, x)` in front of
  σ and `infer_app_step` always evaluates the argument at a λ-type of the full walk
  (`13_tc.pk:173-180,372-374`); `walkLam2` is that text. A caller that passes `x == 0`
  stops with `E_INTERNAL` (L2: the argument is always evaluated, never `0`).

- Eleventh unit (`L2/Conv`). (a) `putPos2`/`putNeg2` cons the entry; `pair_store` edits a
  cell, a number and `T_PX` (decision 21: equal up to the two hit functions). `cv` reads the
  negative cell again at the store (`pair_store`'s `p`), L2 and L1 use the entries read before
  the main computation (`q`); they differ when a nested call wrote the same pair in between,
  and then only in which of two entries with the same hits exists. (b) `cvShell` has no
  `V_LAMTY` arm (`14_cv.pk:61-62,68`: decision 15) and no `G_CCHIT` (9.7 item 1: a
  DIFFERENCE, not a deviation). (c) `cv_main` tests `a1 == b1` before `cv_lazy`
  (`14_cv.pk:75`); L1 and L2 make the test as the first line of the round (`lazyStepS`): the
  same test, one fuel unit later. (d) `skip2` reads the two tags as `VRec.kind` (`1` = sort,
  `6` = `∀`). (e) The oracle of a level is a record of functions (`Orc6`); the Pancake has
  one `cv`, `is_proof`, `check_ty` with no level. (f) `checkVal2` (the oracle's `check`) is
  `infer_val_full` then `check_ty`; its Pancake call sites are in ι's certificates (U4e-5),
  to be matched there. (g) `same_closure` returns `1` when no entry differs, BEFORE the
  in-progress guard (`14_cv.pk:112`); L1 runs the guard first. Unreachable: equal frames
  under the same node and tag are the same id (`fnodup`, `vnodup`), and `cv` returned at
  `a == b`; for two applications, equal origins have one `T_EV` value. To be discharged
  with the `same` arm.

- Thirteenth unit (`L2/Spine`, `L2/ConvU`, `L2/More`, `L2/Record`; Pancake at 9d886ec).
  (a) `spineT2` reduces the type of every step by `wh2` and reads the Π row after it;
  `app_rule` (`14_cv.pk:217-284`) keeps the telescope in a mode variable, tests `p != q` before
  it converts an argument pair and takes the codomain only while arguments remain. L2 follows
  `spineTS`. (b) `conv_u` (`:174-200`) calls `check_ty` only `if ta != tb`. DISCHARGED in the
  fourteenth unit by a guard in L1: `convUStepS` calls `idChk chk b Tb t` (sound by
  `idChk_fn`), `convUStep2` calls `idChk2` (`sim_idChk`); `nm_modelS` re-proved. (c) `headTy2` reads the node row of a
  λ-type before it answers (`lamTyOf` denotes a `TVal.lamTy` only at a `.lam` row); the
  Pancake tests the tag `V_LAMTY`. (d) `extMore2` reduces the type by `wh2` and `lam_rule`
  reduces it again (as `extMoreS`); `14_cv.pk` passes the reduced type on. (e)
  `engineRecord2` reduces the type of the type by `wh2` and tests the row; `nm_check`
  (`:541-558`) calls `ensure_sort` (the row first, `whnf` only at a non-sort) and at a λ-type
  of the value calls `check_lam` on the evaluated value, which is `check2` at a `T2.lamTy`.
  (f) `Rec2` started every record from empty caches; `nm_check` calls `nm_boundary`
  (`10_store.pk:470-477`), which resets only when the region is large. DISCHARGED in the
  fourteenth unit (decision 22) for sequences of theorem and definition records and for
  records of other kinds that do not write the region; see the next item.

- Fourteenth unit, `L2/Seta` (Pancake at b9eb9e2, `14_cv.pk:295-340`). (a) `seta_with` tests
  `nargs(a) == CTNP + CTNF` (the counts of the inductive's table) after `lvs_eq`; `seta2`, as
  `setaRuleS`, has only the first test of `seta_rule` (`CCNP + CCNF` of the constructor's row)
  and then walks `take np`/`drop np` of the arguments. Equal when the two sums are equal: a
  fact of the environment (the table of a structure and the counts of its constructor), to be
  added to `CtOK` or derived from `EnvWF`; where they differ L1 and L2 answer `false` after the
  argument walks, the Pancake before them (a table difference). (b) `seta_with` compares the
  list ids `CLPS(VA(h)) != CLPS(t)`; `setaTbl` compares the lists of names. (c) The tests of
  `setaTbl` are one conjunction; the Pancake returns at the first that fails (pure reads, but
  `lvs_eq` may write `T_LVEQ`, below L2a). (d) `setaTbl` reads `LLLEN` as the length of the
  denotation (as `projCtor2`). (e) `infer_val_p` is the cheap inference `inferIO2` here
  (9.7: compared), the three tag tests after it (`V_PI`, `V_LAMTY`, a `V_THUNK` over a node
  that is neither an application nor a `let`) are "the row is a `∀`" by `VR.neverPi`
  (`RowOK` of a thunk; decision 15 for `V_LAMTY`).

- Fourteenth unit, `L2/UnitLike` (Pancake `14_cv.pk:341-405`, `13_tc.pk` `is_prop_sort`,
  `is_prop_type_full`; read at b9eb9e2, the same text at 4b647de). (a) THE OPEN ONE:
  `unit_like` evaluates the whole type of the constructor in `fr_root(inst)` and takes `np`
  codomains by `pi_cod` at the arguments (`:363-369`); `unitLike2`, as L1's `unitShapeM`,
  peels `np` binders of the type NODE (`peelN`) and evaluates the body in the frame
  `⟨inst, args.reverse⟩` (`instFrame`, not trimmed). The same value needs the nested-trimming
  lemma of 9.7 (a)/(b) (`eval` under a trimmed frame of a covered node); until it is proved
  this is an obligation of U8, or L1 changes to the `pi_cod` loop. Also: the Pancake answers
  `0` where a peel meets a non-`∀` after the evaluation; L2 and L1 before it (pure).
  (b) `neut2` is L1's `neutTag` (an application is neutral at a constant, variable,
  projection, sort or literal head); the Pancake text (`:381-384`) refuses the head tags
  `V_LAM`, `V_THUNK`, `V_PI`, `V_LAMTY`: the same set if an application's head is never an
  application or the reserved row (a store invariant, not in `Inv`). (c) The pre-test's
  `infer_val_io` under `G_CHEAP = 1` is `inferIO2`; its `V_LAMTY` test and those after
  `infer_val_full` are `tyQ` (`.lam` answers `false`; a λ-type over a node that is not a λ
  fails: unreachable). (d) `unit_like`'s `V_PI | V_LAMTY` arm is the `∀` row alone (decision
  15); `fresh(VVD(w), d)` is `fresh2 (vdOf w) dom`, L1's `fresh (vds slots) dom` by
  `eval_vd`. (e) The field loop tests `VTAG(tele) != V_PI` on the value as it is (no `whnf`),
  as L1's `unitFieldsS`; `is_prop_type_full` first, `unit_like` at fuel − 1 only after `0`,
  as L1. (f) The tests of `unitHead` are one conjunction (pure reads); `LLLEN(VB(th))` is the
  length of the denotation; the Pancake compares it with `CNLPS(s)` only, L1 and `unitHead`
  also with the constructor's count (`CtOK'.cty`): equal when an inductive and its
  constructor have the same number of level parameters (an environment fact; where it fails
  L1/L2 answer `false`, the Pancake goes on: a table difference, to be closed by `EnvWF` or a
  Pancake test). (g) `lv_eq(VA(w), 0)`: level id 0 is the level zero in the Pancake; L2 has
  the service `LvlCmp.zero` (contract: `Level.isEquiv (lvl l) zero`).

- Fourteenth unit (`L2/Bound`, `L2/Record`; Pancake at b9eb9e2). (a) `Run2.old` leaves the
  state of the flat machine alone. The Pancake checkers of the other record kinds (inductive
  blocks, axioms, quotient, pins: `72_ind*.pk`, `74_pin*.pk`) call the engine through
  `60_xo.pk` (`xe_whnf`, `xe_infer`, `cv`, … on nodes abstracted over their free variables) in
  the SAME region and never reset it (`70_rk_base.pk:26`). The value rows, frames and table
  entries those calls leave are not in the state `Run2` carries, so `Bnd.keep` does not hold
  at the next `nm_check` after such a record: section 10 says what is asked. (b) `Bnd` does
  not read the two limits of `nm_boundary` (2,000,000 value rows, 8,000,000 frame words): any
  choice between `keep` and `reset` is covered. (c) `nm_check` resets `G_SS`, `G_CHEAP`,
  `G_FUEL`, `G_LSPN`, `G_SIPN` after `nm_boundary`; L2 has no cell for the first, second and
  fourth, and carries `Tabs.burn`, `Tabs.sip` as the last record left them, which is the same
  when a record that returns `true` leaves the budget cleared and the in-progress stack empty
  (`probe2` clears the budget at both exits, `sipGuard` restores the stack at both, and the
  state of the boot has both empty; not stated as an L2 invariant, because the simulation does
  not need it: L1 carries the same two fields. The Pancake proof needs it, or `Rec2` gets the
  two resets with L1's start state changed in `burn` and `sip`, which `St.Sub` leaves free).

- Fifteenth unit, `L2/Same` (Pancake `14_cv.pk:87-145` at 4b647de). (a) `same_closure`
  returns 1 at `np == 0` (no differing direct entry) BEFORE the in-progress guard;
  `same2`, as `sameCS`, enters the guard first. The same answer where the guard does not
  refuse, and the guard refuses only a pair already in progress, which is not reachable with
  two closures that differ in no entry and are not the same id (the caller tests `a == b`
  first); stated here, not proved. (b) The Pancake loop runs over the DIFFERING direct entries
  it collected; `pairEq2`/`entriesEq2` run over all slots with L1's tests (`p = q` answers
  `true`, an empty slot on both sides is skipped): the same calls of `conv_u` in the same
  order when the mask words say which slots differ (section 10, the mask row). (c) The origin
  pair: the Pancake reads `VORG(v)` and tests `tab_get(T_EV, VORG) == v` before it uses the
  origin, and dispatches on the tag of the node; `orgOf2` reads the origin column
  (`Caches.org`) and has no such test: the invariants `COK.org` and the new `COK.orgT` (an
  origin's value is a spine row, and the frame recorded with it is trimmed for the node:
  `trimFor_idem`) make it always true on the L2 side. The Pancake-side fact is "`VORG(v) = k`
  set ⇒ `T_EV[k] = v`, or the test fails and the origin is not used", and where the test
  fails the Pancake answers without the origin congruence while L1/L2 use it: a completeness
  difference only if an origin can outlive its `T_EV` entry inside a region (it cannot when
  `T_EV` is only cleared with the region; not checked). `orgOf2_app` is the lemma for the tag
  dispatch. (d) The depth test of `orgOf2` is `fvdOf ≤ vdOf` on the stored columns, L1's
  `St.orgOf`.

- Fifteenth unit, `L2/LitList` (Pancake `12_red.pk:322-366`, `14_cv.pk:426-440` at 4b647de).
  (a) The guard of the string arm (`G_STRLIT`, `str_table_ok()`, the kind tests of `Char`,
  `Char.ofNat`, `String.ofList`) is ONE stored boolean `LitCfg.ofList` with the row
  `CtOK'.lits` (`= ofListOn env`); the Pancake evaluates the tests at each call from the
  constant table (pure reads). The ingest's obligation is the equation, per environment
  (the flag is a function of the environment, so it moves at a record boundary only:
  `setCt`). (b) `str2` reads the code points of the literal from its denotation (`strOf`,
  decision 13); the Pancake walks the bytes of the string row and decodes UTF-8
  (`str_lit_of_list`): the decoder is U8/U9 (the literal store). (c) The level list `[0]` is
  the service `LitOps.zeroList` (contract: an id whose denotation is `[Level.zero]`);
  `ll_mk(b, 1, 0)` with level id 0 = `zero` in the Pancake (U9). (d) `litList2` builds in
  the program's order (type, `nil`, `cons` applied once, `ofNat`, then the elements from the
  last to the first: `mk_small`, `mk_app` twice); the ids of the eight constants are cells of
  `LitCfg` (`G_P_*`), their names rows of `CtOK'.lits`. `uint8`, `uint8OfNat`, `arrayMk` are
  stored for `byte_lit_data` (`projLit`, not written yet). (e) The other side's shape test is
  `litShape` (an application whose head is a constant with the empty level list, one
  argument), L1's match; the Pancake tests `VB(h) == 0` and `nargs == 1` on the row.

- Fifteenth unit, `major_is_proof` (`12_red.pk:457-472` at 4b647de). (a) `neverZero2` tests
  `CKIND(rec) = K_REC` first (L1's `recNeverZero` matches on a recursor); the program calls
  it with a recursor only. (b) `major_is_proof` calls `fast_class` before `is_proof`;
  `majorIsProof2` calls `is_proof` alone, as L1, whose `isProofS` begins with the same reader
  (`readProof2`): equal when `is_proof` begins with `fast_class` (to be checked when
  `is_proof` is written). (c) `CNRULES(rec) == 0` is the empty list of rule rows.

- Fifteenth unit, `nm_check`'s resets (decision (4); `14_cv.pk:542-543` at 4b647de):
  DISCHARGES (c) of the previous item. `Rec2` runs `engineRecord2` from `recStart s` (the
  budget `Tabs.burn` cleared, the in-progress stack `Tabs.sip` emptied), and `rec2_run` runs
  the L1 record from `{t with burn := none, sip := []}`, which is `St.Sub`-below `t` with the
  same clock; `run2_crun` composes by transitivity of `St.Sub`. `G_SS`, `G_CHEAP`, `G_LSPN`
  still have no L2 cell.

- Sixteenth unit, `is_proof` (`13_tc.pk:923-967` at 093467d), `L2/IsProof`. DISCHARGES (b)
  of the fifteenth unit's `major_is_proof`: `is_proof` begins with `fast_class`, so the call
  of `fast_class` in `major_is_proof` before `is_proof` repeats a pure read (up to the flag
  cache below). (a) The memo `VF_PRF`/bit 5 of `VFLAGS` is the association list `Tabs.prf`
  (`getPrf2`, `putPrf2`), like the other per-value columns. (b) `is_proof_full` saves and
  restores `G_CHEAP` around the cheap filter; L2 has no grade cell, the filter calls the
  cheap-grade knot (`inferIO2`) directly. (c) `is_prop_sort` is `whnf` then `lv_eq(VA(w), 0)`:
  `propType2`'s tail (`sortZero`, `LvlCmp.zero`).

- Sixteenth unit, `fast_class` (`13_tc.pk:771-921` at 093467d), `L2/FastClass`. (a) The two
  caches are not modelled: `VF_CLASS` (a value's nonzero answer in its flags) and `CPD` (a
  constant's answer when it has no level parameter); both hold answers of a function of the
  stores and the constant table alone. A reset hands out value ids again with fresh flags
  (LAYOUT-CHANGES, "the per-value columns go with the rows"); `CPD` is permanent, as the
  constant table is. (b) `ZCLASS(l)` reads the flag `LF_ZERO` of a level row; L2 calls
  `LvlCmp.zero` (`= Level.isEquiv u 0 = u.isAlwaysZero`): a fact of the level store (section
  10). (c) `head_type_class` below the full arity walks `NB` without testing the tag and then
  finds a `∀` (answer 0); `resAt` walks with the tag test (`peelSort`); equal under
  `CARITY = piCount`. (d) `type_class_node`'s walk to a binder's domain does not test tags
  either (`domAt` does). (e) `proj_class`: `i >= CTNBODIES` is `bodies[i]? = none`; `t == 0`
  is tested and is dead under `CtOK'.bodies` (every body stored, nonzero id). (f) The value
  recursion (`fast_class` through heads and slots, `applied_type_class` through slots) is by
  fuel `v + 1` in L2; every call is at a smaller id (`RowOK`), so the fuel does not run out
  (not proved: `Sim` asks nothing where L2 fails). (g) `fast_class` at id 0 answers 2 (tag 0
  is below `V_BYTES`); callers test `v == 0` first, and `fast2`'s row `.none` is unreachable
  under `VR`. (h) L1's `isProofS` was changed to this reader (`fastV`, section 9.1): the
  Pancake reader answers on fewer values than con-leche's `proofPW` of the readback
  (`readProof2`): no unfolding of identity wrappers, the stored result sort only at the full
  arity, a thunk's type only at an application node.

- Sixteenth unit, `iota_case3` (`12_red.pk:556-592` at 3953d8e), `L2/Case3`. (a) L1 was
  changed, not L2: where `former_sort_walk` reaches no sort it returns 0 and `iota_case3`
  answers 1 (the certificates run); L1's `case3S` failed there (`formerSortS`) and now
  answers `true` (`formerSortOS`), as the memo-free `case3M` always did. (b) The walk passes a
  `V_LAMTY` as well as a `V_PI`; `formerSort2` has `∀` rows only (decision 15: no λ-type
  value). (c) `pi_dom(w)` is `eval` of the domain node under the row's frame, as in
  `unitFields2` (the column `wcc` of a `∀` row caches it: section 5). (d) `fr_root(inst)` is
  `instFrame` with no slot. (e) `former_never_zero_at` reads `CRESSORT` before the walk: the
  walk runs exactly where `formerResSort` of the type is none (`CtOK'.gen`).

- Seventeenth unit, `infer_proj` (`13_tc.pk:521-542` at 3953d8e) and `infer` at `N_PROJ`
  (`:629-633`), `L2/ProjArm`. No L1 change for `infer_proj` itself. (a) The program's tests come in the order
  `CF_TBL`, `i < CTNBODIES`, `t = sn`, `na = CTNP`, level count; `projHead` makes them in one
  read (they only fail). (b) L2 has no `CTLPS` column (`00_defs.pk:173`): `projHead` reads
  `CLPS` of the structure's row, and `CtOK'.tlps` says it is the table's `levelParams` (an
  ingest fact: the two columns hold the same list). (c) `fr_build(inst, b, na + 1, body)` over
  the scratch block is `instFrame` with no slot, then `frMake` with the arguments and the
  subject (`sim_frMakeN`); `G_SS` has no L2 cell. (d) At the cheap grade L1 fails unless the
  subject's type is "visibly no `∀`" (`neverPi`); the program has no such test and fails at
  `VTAG(h) != V_CONST` (a `∀` row is its own `whnf` and its own head): `ioProj2` has L1's
  test, the outcomes agree. (e) At the full grade a λ-type as the subject's type fails in
  both. (f) The guard is a parameter (`Guard`); READ against L1 with TWO differences.
  The stored-sort branch is SETTLED by an L1 change: the program tests the level count,
  instantiates `CRESSORT`, asks `lv_never_zero`, and runs the rows with the instantiated
  sort; L1's `projGuardS` answered `true` without rows where the stored sort is not
  `isAlwaysZero` and ran the rows with `.zero` otherwise; it is now the program's text
  (`NM/S/Proj`, `projGuardS_sound` re-proved: +18/−6; L1 accepts less than before, as the
  program does). The memo `T_GUARD` was open here; it is L1 and L2 state since the eighteenth
  unit (next item).
- Eighteenth unit, the memo of `check_proj_guard` (`13_tc.pk:459-462,518` at ab85d44),
  `guardMemo2` in `L2/ProjArm`. (a) The program's key is `(hval << 32) | (idx + 1)` in one
  table word; L2's is the pair (head value id, field). (b) The stored value is `1 + may`; L2
  stores presence (the program reads it as nonzero only). (c) The program writes the entry
  once, at the end of a guard that did not throw; `guardMemo2` writes where the guard
  answered `true` (a `false` is the program's throw: `projType2` fails on it). (d) The guard
  itself (the three loops) is still the parameter `Guard`.
- Eighteenth unit, engine queries outside `nm_check` (`Run2.qry`, `Qry2`). (a) `xc_begin`
  (`60_xo.pk:378-388`) sets `G_FUEL = NOFUEL`, `G_SIPN = 0` (and `G_SS`, `G_CHEAP`, `G_LSPN`,
  which have no L2a cell): `Qry2` starts at `recStart`, as a record does. (b) The step is
  placed BETWEEN records and runs at the environment stored so far; the program's queries
  happen inside the other record's checker. For a query made before that record installs
  anything the two are the same; a query made at a staged constant table (an inductive
  block's formers installed, its constructors not yet) is NOT covered (section 10). (c) No
  `xe_*` entry is flat text yet: `Qry2` is stated for any flat computation with a `Sim`
  against an `EngineS` computation.

- Nineteenth unit, the body of `check_proj_guard` (`13_tc.pk:463-517` at ab85d44), `guard2`
  in `L2/Guard`. (a) `guard2` tests `CNLPS(t) = LLLEN(us)` before both branches; the program
  tests it in the stored-sort branch only (`:467`). In the walk branch the test is implied at
  the only call site: `infer_proj` has tested `LLLEN(VB(h)) = LLLEN(CTLPS(t))` and
  `CtOK'.tlps` makes the two counts one. (b) `guardRowsTop2` tests the constructor's
  `CNLPS = LLLEN(us)` before `inst_mk`; the program has no test (`:487-489`): an environment
  fact (a constructor has its inductive's level parameters), like `unit_like` (f); section
  10. (c) A row is typed only where its type is "visibly no `∀`" (L1's `neverPi`), as in the
  earlier units; the program calls `whnf` without the test and fails at `V_SORT`. (d) A row
  that fails `lv_zero_where_zero`, and a walk that finds no sort, make the program throw;
  `guard2` answers `false` and `projType2` fails on it (seventeenth unit). (e) The first loop
  calls `fresh(lvl, d)` with the loop counter; L1's `openParamsM` has `fresh j dom`: the
  same, and `sim_openParams` carries `ct.vd ≤ j` to show the row is the fresh variable of
  that level (`fresh_vd`, `cod_vd`); no test on the tag beyond `V_PI` in either. (f) The
  rows buffer at `G_SS` is the list `guardRows2` returns. (g) The second loop keeps a row of
  an earlier field where `NM1(NB(VA(ct)))`, bit 0 of the codomain node's mask: L1 had the
  exact occurrence test and was CHANGED to the mask bit (`guardRowsM`, `NM/Proj`; sound
  because con-leche's rows are among the machine's); `guardRows2` reads `usesVar`. (h) New
  service field `LvlCmp.zww` for `lv_zero_where_zero` (section 10). (i) In the walk branch
  L1's `formerSortS` is `formerSortOS` followed by a failure at `none` (`formerSortS_eq`);
  the flat text is `formerSort2` of the sixteenth unit.
- Nineteenth unit, `infer_val_io` at a value (`13_tc.pk:644-692` at ab85d44), `ioVal2` in
  `L2/IoVal`. (a) `tel_apply` (`:619-633`) consumes a run of `j` binders with one frame
  (`eval_n`) where the masks allow; `walkIO2` does `ensure_pi`, `pi_cod` ONE binder at a time
  (L1's `walkIOS`): the values agree as L1 values, the frames built are different rows
  (decided in the eighteenth unit; to be discharged with `eval_n` in L2b). (b) At a thunk the
  program walks `NA` to the head node; `ioStep2` reads the head field of the application row
  (`NodesOK.head`: the same node). (c) After `whnf_core` at a thunk whose head evaluates to a
  THUNK, `ioStep2` tests "neutral by tag" on the result (`neutTag2`: not a λ-closure, not a
  thunk, and if a spine its head is a constant, variable, projection, sort or literal); the
  program has no test. PROOF-ARCH 18.1: the test never fails on a result of `whnf_core`;
  that is not proved (L1's `RedFn` does not carry "weak-head normal"), so here L2 can fail
  where the program goes on. At a λ head or a `let` there is no test in either. (d) At a
  spine `ioStep2` tests that the head row is a constant, variable, projection, sort or
  literal before typing it; the program types the head whatever it is (a λ head throws
  `E_FN`, a thunk head is reduced alone). `mk_app` is reached only after `apply_all` forced
  and applied such heads, but "the head of a spine row is neutral" is not in `State.WF`
  (`RowOK` has "not a spine" only); section 10. (e) The memo is `VTY(v)` for every tag; L2's
  `tyio` is keyed by the value at an atom, spine or projection and by (node, frame) at a
  thunk or λ-closure (`L2/TyKey`), where it is one entry with `infer`'s cheap memo of that
  node under that frame: the "second cache" recorded above in this section and in section 10.
  (f) `r == v` after `whnf_core` fails in both. (g) The subject's type at a projection has
  L1's `neverPi` test (seventeenth unit (d)). (h) `infer_atom` picks the literal's type by
  the tag (`V_BIG`, `V_STR`, bytes); `litTyV2` by the literal the atom store returns for the
  row, as `litTy2` does on nodes.
- Nineteenth unit, `infer_val_full_x` away from the spines (`13_tc.pk:693-700,733-736`),
  `valP2`. (a) The memo is `VTYF(v)`; atoms through `inferAtom2` as the program's
  `infer_atom`; a projection through the full type of its subject (a λ-type fails in both)
  and `projType2`. (b) L1 reads the origin table before the step at every value
  (`valStepS`); `orgThunk` answers only at a spine, so away from spines the read is dropped
  (`valStepS_plain`). (c) The `V_APP` row (`:701-731`: `VORG`, the `T_EV` test, `infer` of
  the origin or the walk over the argument VALUES with `og_of_subject`, `og_store`) is the
  parameter `ValArms.appV`.

- Twentieth unit, `infer_val_full_x` at a `V_APP` row (`13_tc.pk:731-757` at ab85d44),
  `appV2` in `L2/AppV`. Two L1 changes made the texts the same (9.1): the origin is typed at
  its NODE, and the root body of a λ-type in the walk is typed as a node. What is left:
  (a) **the depth test.** `orgOf2` (as L1's `St.orgOf`) uses an origin only where
  `fvdOf frame ≤ vdOf value`; the program has the test in `same_closure` only
  (`14_cv.pk:99-100`) and none at `13_tc.pk:732-735` or in `og_of_subject` (`:224`). Where
  the test fails the program types through the origin and L1/L2 by the walk over the
  argument values: different `VTYF` entries (convertible types, not the same id in general).
  `eval_vd` gives the other inequality (`value.vd ≤ vds frame`). The missing one holds for a
  node whose mask has no overflow bit (every slot the trimmed frame keeps occurs in the
  value) and is NOT proved; with the overflow bit a trimmed frame keeps slots the node does
  not mention. To settle: one test in the program (`FVD(o >>> 32) <= VVD(v)` at `:733`), or
  the invariant in L1 with the overflow case excluded. Section 10.
  (b) The `T_EV` test (`tab_get(T_EV, o) == v`, `:733`) has no L2 text: `COK.org` makes it
  true of every recorded origin (`orgNode_abs`), as in `same2` (fifteenth unit (c)).
  (c) `og_of_subject` and `og_store` have no L2a text: the origin is the second component of
  the pair the type memo holds (`TPR`, `tyf`); the program keeps it in `T_TYO` under the
  type-memo key or `(v << 32) | NONE32`, reads it back only where `ld32 og == t` (the
  origin belongs to the type) and writes it only where `keep` holds. L2b facts: `T_TYO` at
  the key of a `VTYF`/`T_TYT` entry holds the origin L2 has in that entry or nothing, and an
  absent record is the empty origin; that an absent record where L2 has a non-empty origin
  only changes which σ the walk carries (the program then substitutes from `w` with no σ)
  is the fall-back of section 10's `og` row, not proved.
  (d) The loop (`:744-751`: `ensure_pi`, the argument's type, `pi_dom`, the id test and
  `check_ty`, `pi_cod_walk`) is `walkVal2`/`walkLam2` at `valArg` in the same order; the
  argument's value is the id itself, so `eval` is not called (the program passes `a`).
  (e) Coverage of the origin's node by its frame is not in `COK`: it comes from the value
  (`Inv.vwf`) by the new L1 lemma `eval_covers` (`NM/EvalTotal`: a node whose value is well
  formed is covered by the frame).
- Twentieth unit, the literal cases of `reduce_proj_core` (`12_red.pk:403-418` at ab85d44),
  `projLit2` in `L2/ProjLit`. (a) The structure id is compared by NAME (`G_P_STRING`,
  `G_P_BYTEARRAY` in the program): the same test where names are hash-consed and the cells
  hold those ids (section 10). (b) `G_STRLIT` with `str_table_ok()` is the stored boolean
  `LitCfg.strOk` (`CtOK'.strOk`), as in `infer` of a literal; the same for byte arrays.
  (c) `str_to_bytes` (the UTF-8 loop over the code points, `blob_mk(1, …)`, `intern(V_BYTES)`)
  is the new service field `LitOps.strBytes` followed by `internV`; its contract is stated on
  denotations ("the literal `(k', x')` is the byte array `str.toUTF8`"), so the encoding loop
  is a fact of the atom store (U9), not of L2a. (d) `byte_lit_data` reads the bytes from the
  blob; `byteData` gets them from the denotation of the row (decision 13), and builds in the
  program's order (`lit_list`, `ll_mk [0]`, `UInt8`, `Array.mk.{0}`, `mk_app`).

- Twenty-first unit, ι (`iota`, `iota_certs`, `prepare_major` with `peek_ctor`, `is_ctor_app`,
  `is_nat_succ_app`, `major_to_ctor`, `lit_to_ctor`: `12_red.pk:436-554`, `:594-712` at
  nm-pancake 2e2d75e), `L2/Iota` and `L2/Prep`. Seven L1 changes made the texts the same
  (9.1). What is left:
  (a) **`RBODY == 0`** (`:674-676`): the program stops with `E_INTERNAL` (65b0f65; a decline
  before); L2 has no test, `RulesR` gives the body node. Nothing to prove: where the program
  stops, nothing is claimed. (`ind_inst_rec` rejects such a rule since 65b0f65.)
  (b) **`V_LAMTY`** is accepted by the walk of `iota_certs` (`:632`) and makes both rescues
  return the major (`:485`, `:510`); L2 has no such row (decision 15).
  (c) **Order in the walk of `iota_certs`** (`:633-635`): the program infers the argument's
  type (`infer_val_full`), then reads the domain (`pi_dom`), then `check_ty_o`; `certWalk2`
  evaluates the domain, then calls the oracle's `check` (inference, then conversion). The
  same calls on the same ids; the order of one `eval` against one inference differs, and
  with it the order of table writes. **CLOSED on the model side** (3197515; L2a only, L1
  unchanged): `Orc6.check` takes the argument, the domain NODE and the frame, and its
  contract is stated for a domain the node evaluates to; `checkVal2` infers the argument,
  then evaluates the domain, then compares, and `certWalk2` calls it without evaluating
  first: the program's order.
  (d) `pi_dom` reads and fills the domain cache of a `∀` row (`13_tc.pk:23-32`); `certWalk2`
  calls the non-writing `eval` (a second cache, as in the nineteenth unit (e)).
  (e) **The residual** (`:640-652`): the program reduces it by `whnf_core` and goes on with
  the result; L1 and L2 FAIL where the result is not the residual itself (`certsEnd2`:
  `K.fail .internal`), and answer `false` where its head is not a constant (the program
  compares whatever arguments the row has). 11.5 items 4 and 5. Not cheap on the model side
  (L1 would have to follow a `whnf_core` step of the residual, i.e. a new reduction in the
  certificate with its soundness). **Pancake edit that closes it** (`12_red.pk` at nm-pancake
  d90c2e3): replace `:641` `ct = whnf_core(ct);` by
  `{ var r = whnf_core(ct); if r != ct { throw Err E_INTERNAL; } };` and add after it
  `if (VTAG(head_of(ct))) != V_CONST { return 0; }`.
  (f) **Level count of the major's head** (`iotaCertsS`, `certs2`): L1 and L2 answer `false`
  where the constructor's level list has not the constructor's count; the program has
  `lvs_eq` only (`:603`). With a plain rule the count follows from `lvs_eq` (the comparand
  list is the constructor's parameters); with stored levels (`RFIRE` 1, 2) it needs the
  environment fact "the stored level list has the constructor's count" or the value
  invariant "a constant row has its constant's level count". Section 10. Not cheap on the
  model side (the value invariant is not one L1 keeps: a constant row is built from any
  level list). **Pancake edit that closes it** (`12_red.pk` at d90c2e3): after the `lvs_eq`
  test of `:603` add `if (LLLEN(VB(mh))) != (CNLPS(cj)) { return 0; }` (`cj` the constant row
  of the major's head).
  (g) `conv_ty(tmaj, tf)` in the K rule (`:498`) is the oracle's `conv` (`Orc6.conv`); the
  two inferences are `infer_val_p` in the program and the oracle's `inferIO` here (as in
  `seta2`, seventeenth unit).
  (h) The η rescue tests `neverPi` of the major's type before `whnf` (L1's `rescueEtaS`; the
  program has no test): as in `seta_rule` (seventeenth unit (d)).
  (i) `apply_all(c, args, n)` at a constant head (`:496`, `:520`) and `mk_app1` in the loop of
  the η rescue are `mkApp2` (`fabM`, `etaFab`): a constant is no λ, so `apply_all` is
  `mk_app`. The loop builds one row per field (`:521-526`), L1's value is the last.
  (j) Names for ids: `VA(h) != t` (`:489`, `:514`), `CTCTOR(t) != ctor` (`:507`),
  `G_P_NAT_SUCC` (`:455`) compare ids, L2 the names (`Atoms.Inj.name`, as `LitCfg`);
  `CLPS(ctor) != CLPS(t)` (`:508`) compares list ids, L2 the name lists; `VB(h) == 0` is
  "the level list is empty" (`lvls_nil_iff`).
  (k) The reduct (`:700-709`): `fr_build` then the non-writing `eval`; L1's origin hook `rc`
  at this point is matched by `K.hook` over the copy of `eval` that writes no origin
  (`sim_hook` at `wr := false`): the snapshot is taken, nothing is written, as the program.
  (l) The comparand level list of a plain rule (`:683-693`: `lv_mk(L_PARAM, …)`, `linst`,
  `ll_mk`, with the scratch at `G_SS`) is the service field `InstOps.lparams` (11.1); with
  stored levels it is `lsinst(RLVLS)`.
  (m) `lit_to_ctor` on a big numeral (`:539-540`: `bg_pred`, `mk_num`) and on a small one
  (`intern(V_NAT, a - 1)`) is `mkNatM li n` (the numeral service; decision 13).
  (n) `peek_ctor` walks the node's applications with a fuel (`stripApp` at `nodes.size`).
  (o) `PrepSim` is stated at a recursor (`kindOf = 6`): `rescuePlan` reads `CRULES` of the
  row, which `CtOK'` describes for recursors only; `iota` calls `prepare_major` there only.

## 9. Status (2026-12-25, after the twenty-third unit: U8 data side)

### 9.1 Proved (0 `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

| theorem | module | statement |
|---|---|---|
| **`nm_modelL2b`** (twenty-second unit), `run2_of_runP`, `Prog.ref`, `IsProg.refines`, the rules of `Ref`/`RefK` | `L2/Refine` | a packed machine whose record function refines `engineRecord2` (`PMach.OK`) and that accepts gives the model and no `False` constant; every program over primitives that refine, refines (2.3) |
| **`Rep`**, `Rep.cache`, `Rep.liftV`, `Rep.liftF`, `internS_ok`, `mkAppS_ok`, `frCommitS_ok`, `frForS_ok`, `frForS_node`, `Rep.reset`, the writes `RepCa.put*`/`evPut`/`tytPut`, `ev_probe_first` (twenty-third unit) | `L2/RepS` | the packed state with every cache; each primitive re-establishes the global relation (2.3) |
| `RepN.read`, `RepN.lp`, `RepN.m1`, `RepN.movf`, `NRowRep.unique`, `CRep`, `RepCt.rules`, `RepCt.body` | `L2/RepN` | node rows and the constant table as word fields |
| `evGetP_eq`, `evPutP_ok`, `tytGetP_eq`, `tytPutP_ok`, `RepM.push`, `ColRep.set`, `frc_hit` | `L2/RepC` | the frames' memo cells with `T_EV`/`T_TYT`; columns; a hit of the frame cache |
| **`frCommitP_ok`**, `frLookupP_eq`, `farLookupP_eq`, `farConsP_ok`, `FRep.inj` | `L2/RepF` | `fr_commit` on rows of words with `T_FT` and hash-consed far cells is `internF`; the slot read |
| **`frForP_ok`**, `fPack_trim`, `FRep.trim`, `trim_own`, `frRootP_ok` | `L2/FTrim` | `fr_for` (trimming on the packed row, the shortcut) is `frFor` |
| `tabGetP_eq`, `tabPutP_ok`, `tabPutP_err`, `TabOK.empty`; `RefT`, `internP_refT`, `mkAppP_refT` | `L2/PTab`, `L2/Refine`, `L2/RepV` | a table with its growth; refinement with fault-freedom |
| `State.WF.fcanon`, `State.COK.evS`, `strictHead2_le` | `L2/Store`, `L2/Eval` | stored slot lists have no trailing empty slot; an `ev` entry exists only at a strict head |
| **`internP_ref`**, **`mkAppP_ref`**, `internG_ok`, `RepV.key`, `VRep.append` | `L2/RepV` | `intern` and `mk_app` on rows of words, the spine pool and the open-addressing `T_VT` refine `internV` and `mkApp2` |
| `OA.get_some_iff`, `get_none_iff`, `put_inv`, `rehash_inv`, `tabGet_assoc`, `tabPut_cons`, `TabRep.regrow`, `TabRep.empty` | `L2/PTab` | linear probing with growth by rehash, once; a key ↦ value table is the association list of `Tabs` |
| `fLookupW_pack`, `popLoop_eq` | `L2/Pack` | `fr_lookup` on the mask word with the `x & (x - 1)` count reads the slot list |
| **`nm_modelL2`** (thirteenth unit; restated in the fourteenth: retention) | `L2/Record` | **the end-to-end theorem of the flat machine, caches retained across records**: a stream accepted by `Run2 (Rec2 ops io li lo cmp)` from the empty environment and a state `s₀` with `Inv s₀` and empty caches (con-leche's `checkDecl` on every other record, the flat state untouched; before a theorem or definition record a boundary `Bnd` (region kept or reset), then the guards `headerB`, `valueB` and a run of `engineRecord2` = `nm_check` on ids over the tower, returning `true` from a state that satisfies `CtOK env` and holds nodes for the type and the value) has a model (`Nonempty (EnvModel V (streamEnv ds))`) and no constant of type `False`. Hypotheses: `AtomOps.OK`/`KeepsInj`, `InstOps.OK`, `LitOps.OK`, `LvlOps.OK`, `LvlCmp.OK` and nothing else about the machine (twenty-first unit: `Rest` is deleted, the parameter `P` is gone from `Rec2`, `partsOf`, `rec2_run`). By `rec2_run` (a `Rec2` record from a state with `Inv` and `TRelN env s t` is a `checkRecordS` run from `t` under `Policy.trace tr` for every trace that agrees with its segment at the clock of `t`, and leaves `Inv`, `TRelN`), `run2_crun` (the L1 run starts each record from the `t₀` of `Bnd.rel`), `nm_modelS` |
| **`sim_iota`** (twenty-first unit), `sim_frBuild`, `iotaRule_spec`, `iotaFireS_eq` | `L2/Iota` | `iota2` (`iota` before its final `apply_all`: the budget, the count tests, the major prepared, the rule by constructor id, the instance, the comparand levels, `iota_case3`, the certificates, `fr_build`, the non-writing `eval` under the origin hook) simulates L1's `iotaFireS`, for every preparation (`PrepSim`) and certificates (`CertsSim`) that simulate |
| **`sim_certs`** (twenty-first unit), `sim_convAll`, `sim_pinsConv`, `sim_certWalk`, `sim_certsEnd`, `sim_certsRest`, `evalList_total`, `iotaCertsS_eq` | `L2/Iota` | `certs2` (`iota_certs`: the level lists, the parameters against the pins of a nested rule (one `fr_build` and `eval` per pin) or against the leading arguments, the walk of the constructor's type along the major's arguments, the residual) simulates `iotaCertsS` |
| **`sim_prep`** (twenty-first unit), `peekCtorS_eq`, `isCtorApp2_spec`, `isNatSucc2_spec`, `kHead_spec`, `sim_rescueK`, `etaHead_spec`, `etaFabG`, `sim_rescueEta`, `rescuePlan_spec`, `sim_majorToCtor`, `sim_litToCtor`, `Sim.grow` | `L2/Prep` | `prepareMajor2` (`prepare_major` with `peek_ctor`, `is_ctor_app`, `is_nat_succ_app`, `major_to_ctor` (K rule, structure η rescue) and `lit_to_ctor`) simulates `prepareMajorS` at a recursor |
| `fLookup_pack`, `fPack_inj`, `trimGoI_noTrail`, `VRep.unique` (U8, first pieces) | `L2/Pack` | the packed frame (mask, entries, far list) read by counting mask bits is the slot list and determines a canonical one; the frames of `eval` are canonical; the word fields of a value row determine the row (2.3) |
| `subOf`, `subOf_ok`, `armsOf_ok`, `partsOf_ok` (twenty-first unit) | `L2/CvArm` | `Parts.OK` of the flat machine from the contracts of the services alone |
| **`sim_appV`** (twentieth unit), `orgNode_abs`, `valArg_ok`, `valArgs_ok` | `L2/AppV` | `appV2` (`infer_val_full_x` at a `V_APP` row: the memo `VTYF`, an origin typed by the node walk at its node under its frame, else the head with its origin and `walkP2` over the argument VALUES) simulates `valStepS` at an application value, for every reduction, value walk, node walk and check that simulate. `ValArms`, `Rest.vals` are gone |
| `sim_walkVal`, `sim_walkLam`, `sim_walkP` over `WArg` (twentieth unit) | `L2/Walk` | the walk of the ninth unit for an ABSTRACT argument (`WArg`: its type computation, its value, its value where the codomain ignores it; `WArgR`); `nodeArg` (a node under a frame, `ArgR.toW`) and `valArg` (a value) are the two instances |
| **`sim_projLit`** (twentieth unit), `eval_byteLitData`, `byteData_spec`, `bytesG` | `L2/ProjLit` | `projLit2` (`reduce_proj_core` at a string or byte array literal) simulates L1's `projLit`. `Sub.projLit` is no parameter: `Rest.sub li o = ⟨P.iota o, projLit2 li⟩`, `Rest.OK.sub` is a theorem |
| `eval_covers`, `covers_of_trim`, `trimGo_get_inv` (twentieth unit) | `NM/EvalTotal` | `eval e fr = some v`, `v.WF` ⇒ `Covers e fr.slots` (the converse of `eval_total`) |
| **`sim_seta`** (fourteenth unit), `setaHead_spec`, `setaTbl_spec`, `sim_etaArgs`, `sim_internProj` | `L2/Seta` | `seta2` (`seta_rule` with `seta_with`: the left side a constructor constant applied to `CCNP + CCNF` arguments, the right side not a λ row, its cheap type not a `∀` row and reduced; the tests on the reduced type by the columns `CKIND`, `CF_TBL` with `CTCTOR`/`CTNP`/`CTNF`, `CF_ETA`, `CNLPS`, `CLPS` of both rows and `LvlCmp.eqs`; the parameters by `convArgs2`, field `j` against the interned row `proj T j b`) simulates `setaRuleS` for every conversion, reduction and cheap inference that simulate. `CvRest.seta` is gone: `lzArms` passes `seta2` over `whnf2` and `inferIO2` of the level |
| **`sim_unitRule`**, **`sim_unitLike`** (fourteenth unit), `sim_propType`, `sim_unitFields`, `unitHead_spec`, `peelN_spec`, `sim_instFrame`, `neut2_spec` | `L2/UnitLike` | `unitRule2` (`unit_rule`: at a known type `unit_like` of it; else the pre-test at a neutral left side by `neut2` and the cheap inference, `unit_like` of the full type, the check of the right side) simulates `unitRuleS`; `unitLike2` at every fuel (`whnf`; a `∀` row entered under `fresh`; else `unitHead`: `CKIND`, `CF_ETA`, `CF_TBL`, `CNLPS` of the inductive and of `CTCTOR`, the argument count, `peelN` of `CTY(tc)`; the frame `instFrame` of `inst_mk(CLPS(tc), VB(th))` over the parameters; the field loop `unitFields2` with `propType2` or the recursion) simulates `unitLikeS`; `propType2` (`is_prop_type_full` with `is_prop_sort`: `LvlCmp.zero`, by `Level.isAlwaysZero u = Level.isEquiv u 0`) simulates `propTypeS`. `CvRest.unit` is gone: `lzArms` passes `unitRule2` over `whnf2`, `inferP2`, `check2`, `inferIO2` of the level at fuel 64 |
| **`Bnd.rel`** (fourteenth unit), `Carry.envLe` | `L2/Bound` | after a boundary from a state with `Carry env s t`: `Inv s'` and `TRelN env s' t₀` for an L1 state `t₀` with `t₀.Sub t` and `t₀.clk = t.clk` (`reset`: the empty tables; `keep`: `t` itself, by `Inv.grow`, `TRelN.grow` to the state with the old constant table, then `Inv.setCt`, `TRelN.setCt`) |
| **`sim_same`** (fifteenth unit), `sameClos_eq`, `slotsShape2_eq`, `orgOf_eq`, `sameOrg_eq`, `sim_sipGuard`, `sim_pairEq`, `sim_entriesEq`, `sim_loop`, `trimFor_idem` | `L2/Same`, `L2/Eval` | `same2` (the guard `sipGuard2` on `Tabs.sip` around: `closPair` of the two rows, `slotsShape2` of the two frames, the loop over the slots with `conv_u`; then the origin pair `orgPair2` read from the origin column and the comparison of the two origins' spines under the proof-irrelevance test) simulates `sameCS` for every inference, `is_proof` and `conv_u` that simulate. `CvRest.same` is gone |
| **`sim_str`**, **`litList2_spec`** (fifteenth unit), `eval_listLit`, `strLitOfList_eq`, `strOfListVal_eq`, `Grow`, `constG`, `appG`, `natG`, `zeroG`, `litGo_spec` | `L2/LitList` | `str2` (the other side is `String.ofList` without levels applied to one argument; the stored guard; `strBuild`: `litList2` at `Char`/`Char.ofNat`, the constant `String.ofList`, `mk_app`) simulates `oneSidedS` at a string literal; `litList2` returns an id that denotes `listLitV elem ofNat xs`, the value L1's `eval` gives the list literal under the root frame. `CvRest` is gone: `lzArms` passes `str2 li` |
| **`sim_majorIsProof`**, `neverZero2_eq` (fifteenth unit) | `L2/CvArm` | `neverZero2 s c = recNeverZero env (name c)` under `CtOK`; `majorIsProof2` over any `is_proof` that simulates `isProofS` simulates `majorIsProofS`. `Rest.majorIsProof` is gone |
| **`sim_isProof`** (sixteenth unit), `sim_getPrf`, `sim_putPrf`, `sim_memoPrf`, `sim_isProofFilter`, `sim_isProofFull`, `isProofFullS_eq`, `isProofFilterS_eq` | `L2/IsProof` | `isProof2 rd` (the reader; `some b` answers; else the memo `Tabs.prf` around the filter (`λ` row, `whnf_core`, cheap inference twice, the sort test) and the full test (`dropP2` of the full inference, `propType2`)) simulates `isProofS` for every reader that computes `fastV env` and every `whnf_core`/`whnf`/inference that simulate |
| **`fastRd_sim`**, **`fast2_spec`**, `atc2_spec`, `typeNode2_spec`, `termNode2_spec`, `headTC2_spec`, `varTC2_spec`, `constTC2_spec`, `projTC2_spec`, `typeLeaf2_spec`, `termLeaf2_spec`, `stripPi_spec`, `stripApp_spec`, `domAt_spec`, `peelSort_spec`, `resAt_spec`, `J.step` (sixteenth unit) | `L2/FastClass` | `fast2 (v+1) v` on a state with `Inv` and `CtOK`, where it returns, has grown the atom stores only (`AStep`) and returns `fastV env (absV s v)`. `RdSim env tr (fastRd ops io cmp) (fastV env)`. `Rest.rd` is gone: `isProofOf` is closed over the services |
| **`fastV_sound`**, `fastV_pt`, `atc_sound`, `typeNode_sound`, `constTC_sound`, `headTC_sound`, `varTC_sound`, `termLeaf_sound` (sixteenth unit; L1) | `NM/FastClass` | `fastV env v = some true`, `v.WF`, `EnvWF env` ⇒ `proofPW env.find? env.findTable? v.rb = some pw` with `pw.isProp`; so `v.rb` is the point wherever it is graded (`prf_core`). `isProofS` reads by `fastV`; `isProofS_sound`, `nm_modelS` re-proved, statements unchanged. The memo-free `NM/Knot` (`isProofM`) still reads by `readProof2` |
| **`sim_case3`**, `sim_formerSort`, `neverAt_spec`, `sortRow_spec`, `case3S_k/noFam/len/nz/res/walk`, `isNever_zeronessOf`, `Sim.astep` (sixteenth unit) | `L2/Case3` | `case3_2` (K flag; `CKIND = K_IND`; `CNLPS` against the level count; the never-zero flag; the stored result sort under `inst_mk`/`linst` with `LvlCmp.never`; else `eval` of `CTY` under the root frame and the walk of `CNPARAMS + CNIDX` `∀` rows on `whnf2`, each entered under a fresh variable, to a sort row) simulates `case3S` over any `whnf` that simulates. `Rest.case3` is gone |
| `formerSortOS_sound`, `case3S_sound` re-proved (sixteenth unit; L1) | `NM/S/Proj`, `NM/S/Knot` | the walk with the answer "no sort reached"; `case3S` answers `true` there. `nm_modelS` re-checked, statement unchanged |
| **`sim_projN`**, **`sim_ioProj`**, `sim_projTail`, `projHead_spec`, `sim_frMakeN`, `proj_view`, `inferProjS_tail`, `inferProjIOS_tail`, `Rest.OK.arms` (seventeenth unit) | `L2/ProjArm`, `L2/CvArm` | `projN2`/`ioProj2` (the subject's node typed, the subject evaluated, `projType2`: `whnf`, the table tests, the guard, the field body under the instance, the arguments and the subject) simulate `nodeStepS`/`nodeStepIOS` at a projection node, for every guard that simulates `projGuardS` over `guardRowsS`. `sim_projTail` is stated for any end (`fin`), so the `V_PROJ` case of the value steps is one call |
| `rec2_run`, `run2_crun` restated (fifteenth unit) | `L2/Record` | a record that the flat machine accepts from `recStart s` is accepted by `checkRecordS` from an L1 state `t₁` with `t₁.Sub t`, `t₁.clk = t.clk` |
| `Inv.setCt`, `TRelN.setCt`, `State.WF.setCt`, `State.COK.setCt`, `absV_setCt` and 17 more | `L2/Bound` | the invariant, the table relation without `CtOK` and every reading (`absV`, `absF`, `absKey`, `absT`, `absPend`, the entry readings) do not depend on the constant table or the literal cells |
| `EnvLe.push`, `deltaBody_envLe`, `deltaStep_envLe`, `TRelN.envLe` | `L2/Bound` | pushing fresh constants keeps every stored constant; `deltaBody` keeps its value and `deltaStep` stays `some`; so the rows `dred`, `unf` survive the growth of the environment |
| `sim_engineRecord` | `L2/Record` | `engineRecord2` simulates `engineRecordS` (`engineRecordS_eq`) for every node walk, reduction and check that simulate, at a closed type and value; `sim_rootF0`, `TRel.fresh` |
| **`partsOf_ok`**, `cvArms_ok`, `lzArms_ok` | `L2/CvArm` | `Parts.OK (partsOf ops io li lo cmp k P) env tr` from the services and `Rest.OK P env tr`: `lazyArm` is in `Parts.cva` with `LzArms.more := more2 …`, `LzArms.app := appRule2 …`, and `CvArms.convU := convUStep2 …` |
| `sim_appRule` (with `sim_convArgs`, `sim_spineT`, `sim_headTy`) | `L2/Spine` | `appRule2` (`app_rule`: lengths, `head_ok`, the head's type by `infer_proj` at a projection head and `infer` else, then the telescope walk or the plain argument walk) simulates `appRuleS` for `cv2`, `wh2`, `infp2`, `infio2` that simulate |
| `sim_convUStep` (with `sim_lamsRule`) | `L2/ConvU` | `convUStep2` (`conv_u`: two λ by two `fresh`; else both sides typed, the types converted, `check_ty`) simulates `convUStepS` |
| `sim_more` (with `extGate2_spec`, `sim_extMore`) | `L2/More` | `more2` (`ext_gate` on the constant table: `CMI`, `CCNP + CCNF`; `extMore`; then `seta_rule` both ways and `unit_rule` as parameters) simulates `moreStepS` |
| **`lazyArm_ok`** (twelfth unit) | `L2/Lazy` | the statement of `CvArms.OK.lazy`: `lazyArm ops S li cmp k L n cv2 lz2 cu2` (one round of `cv_lazy`: quick tests, `Nat` rule, literal step, δ phase, stuck phase, as flat text) simulates `lazyS` at fuel `n + 1`, for every `cv2`, `lz2`, `cu2` that simulate `convTS`, `lazyS`, `convUS` at fuel `n`. Hypotheses: `AtomOps.OK`/`KeepsInj`, `Steps.OK`, `LitOps.OK`, `LvlCmp.OK`, and `LzArms.OK` (three functions: `moreStepS`, `appRuleS`, `oneSidedS` at a string literal) |
| `sim_convPi`, `sim_lamRule` (`sim_extRule`) | `L2/Lazy` | `cv_pi` on ids (`piKids`, two `eval`s of the domains, `fresh2` at the larger depth with the RIGHT domain, two `eval`s of the codomains) against `convPiS`; `lam_rule` (the type by `whnf2`, `ensurePi2`, `fresh(extLevel, d)`, `apply` left then right, `cv2`/`cu2`) against `lamRuleS`/`extRuleS` |
| `sim_natRule` | `L2/Lazy` | the `Nat` rule on ids (`natLit2`, `isZeroC`, `succArg`, the predecessor by `LitOps.mkNat`) against `natRuleS`, by eight case lemmas of `natRuleS` |
| `sim_probe`, `sim_probeB`, `sim_natProbe` | `L2/Lazy` | `probe2 k c` (the budget cell `Tabs.burn` set, `c` run, the cell cleared at `ok` and at `out`, `out` answered `none`) against `probeS`, for any precondition and relation stable under a write of `burn`; the verdict form against `probeB`; the literal step of a side (closed: outright; open: under the budget) against `natProbeS` |
| `lazyStepS_eq`, `sim_lazyStep`, `sim_lazyRest` | `L2/Lazy` | L1's `lazyStepS` is an if-chain on `kindV` followed by `lazyRestS`; the quick tests on ids (identity, two sorts by `LvlCmp.eq`, two `∀`, two `λ`, two literals) and the round after them (the `Nat` rule, the literal step left then right with the restart through `whnf_core`, the δ phase) |
| `unfHead2_spec`, `sim_unfoldM`, `sim_oneSided`, `sim_deltaPhase` | `L2/Lazy` | `unfoldable` by the columns `CRANK`, `CF_REGULAR` (`CEnt.rank`, `.reg`, row `CtOK'.hint`) with the name as a constant id; `unfold` as conversion calls it (`red`, `tick`, `S.delta`, `apply_all`, the write of `red`) against L1's new `unfoldMS`; `one_sided` away from a string literal; the δ phase (none / one side with `one_sided` first / ranks / the same-head attempt outright or under `abbrevBudget` / both, left first) against `deltaPhaseS` |
| `sim_headOk`, `sim_stuck` | `L2/Lazy` | `head_ok` (identical ids; two constants: name id and `LvlCmp.eqs`; two projections: name id, index, `cv2` of the subjects) against `headOkS`; the stuck phase (`head_ok`, `whnf_core_full` of both and the restart through `cv2`, `app_rule`, η by tags `etaK`, the rest) against `stuckStepS` |
| **`tower_ok`** (eleventh unit) | `L2/Conv` | for every level `j`: `(orcAt2 ops io li lo P k j).OK env tr (machineOracleS (Policy.trace tr) env j)`: the six oracle fields of the flat machine at level `j` simulate L1's machine oracle of level `j` (`step2_ok`: one level, against `stepOracleS … (convS … n) n`). Hypotheses: the services and `Parts.OK` |
| **`knot2_tower`**, `conv_tower` | `L2/Conv` | `knot2_flat` with the conversion of the tower: `infer2`/`check2` over `orcAt2 j` simulate `inferNS`/`checkS` over `machineOracleS … j` at every fuel; `convOf (orcAt2 j) n` simulates `convTS` over it. No `CvSim` hypothesis; `Sub.OK`, `Arms.OK`, `CvArms.OK` come from `Parts.OK` |
| **`knotCv_sim`** | `L2/Conv` | at every fuel `n`: `convT2 n`, `lazy2 n`, `convU2 n` simulate `convTS`, `lazyS`, `convUS` at fuel `n`, over a proof test that simulates `O.isProof`, a cheap `whnf_core` that simulates L1's at every fuel, and `CvArms.OK` |
| **`sim_cvShell`**, `sim_cvMain`, `convTS_succ` | `L2/Conv` | `cv(a, b, ty)` on ids (identity, `pos`, `neg`, `cv_main`, the store) is L1's `convTS` at fuel `n + 1` for every `same`, `is_proof`, `whnf_core`, `lazy` that simulate; identity of values is identity of ids (`absV_eq_iff`); the tag test before `is_proof` is `isSortPi` |
| `sim_getPos`, `sim_getNeg`, `sim_putPos`, `sim_putNeg`, `posHit_abs`, `negHit_abs`, `assoc2All_map` | `L2/Conv` | the pair caches on ids are L1's: every entry of the unordered pair, the two hit functions (an untyped entry answers every positive query; any entry answers the untyped negative query), the writes with their policy point |
| `CvInv`, `CvRel` with `grow`, `setT`, `st` | `L2/TyKey`, `L2/Tab` | the tables of conversion in the invariant and in the table relation, kept by every growth of the stores and every write of another column |
| **`knot2_sim`** (tenth unit) | `L2/Knot` | at every fuel `n`: `inferP2 n` (the value walk: a thunk or closure row goes to the node walk, any other row to the arm `valP`), `infer2 n` (`inferNode2` with the leaves, the memo `tyf` at the node key, and `nodeStep2` over `infer2`/`check2` at `n - 1`) and `check2 n` (`cv`, or `checkT2`) simulate `inferPS`, `inferNS`, `checkS` at fuel `n` under `Policy.trace tr`; this discharges `InfNSim`, `ChkSim`, `InfSim` of every rule. Hypotheses: the services, `Leaf2.OK`, `Orc2.OK`, `Arms.OK` |
| **`knotIO_sim`** | `L2/Knot` | the same for the cheap grade: `inferIO2 n` (a `∀` row goes to the node walk, any other row to the arm `ioVal`) and `inferION2 n` (`inferIONode2` with `nodeStepIO2`) simulate `inferIOS`, `inferIONS` |
| **`knot2_flat`**, `orc2_ok`, `leaf2_ok` | `L2/Knot` | the knot instantiated with the leaves of the flat machine and the reductions `whnf2`/`whnfCore2` of `knot_simF'`: conditional on the services, `Sub.OK`, `CvSim` of the conversion test, and `Arms.OK` |
| `sim_litTy`, `sim_internConst` | `L2/Knot` | the type of a literal node is `litType env l` (the flags and the three constant ids are `CtOK` rows): `Leaf2.OK.lit` |
| `sim_inferPiIO`, `sim_nodeStepIO` | `L2/Knot` | the `N_PI` arm at the cheap grade is `inferPiIOS`; the cheap node step is `nodeStepIOS`, the projection arm a parameter |
| `VR.clos`, `inferPS_val`, `inferIOS_val` | `L2/Knot` | a closure or thunk row denotes `nodeVal` of its node over its frame, covered; L1's value walks at any other value are `valStepS`, `ioStepS` |
| **`sim_nodeStep`** (ninth unit) | `L2/Walk` | `nodeStep2` (dispatch on the node row to `inferLam2`, `inferPi2`, `inferLet2`, `inferApp2`; the projection arm a parameter) simulates L1's `nodeStepS`, for every node walk `infn2` with `InfNSim` (a walk with origins that simulates L1's, results in `TPR`) and every `ChkSim`, `RedSim` |
| **`sim_inferApp`**, `appSpine_spec` | `L2/Walk` | the `N_APP` arm: `appSpine` on the node store is `nodeArgs` (every argument evaluates, to a non-dummy), the head typed with its origin, then the walk; against `nodeStepS` at an application |
| **`sim_walkP`** | `L2/Walk` | `walkP2` over the argument nodes simulates `walkPS`, from any `(T, og)` in `TPR`; result in `TPR` |
| **`sim_walkLam`**, `root_facts` | `L2/Walk` | the step at a λ-type with its origin: check against the domain, the ROOT's body typed under the root's canonical variable, `substm`/`substFr` of `(l, a) :: σ`; the new origin is `(n', f', (l, a) :: σ)` and belongs to the new type |
| **`sim_walkVal`**, `sim_checkArg`, `sim_ensurePiW`, `sim_frOpen0`, `trimFor_unused` | `L2/Walk` | the step at a type value: `ensure_pi`, the domain, the argument's type, `check_arg`, the codomain (argument evaluated only if used) typed as a value |
| `PT`, `PT.mono`, `PT.setT` | `L2/TyKey`, `L2/Tab` | new invariant of every `(T2, Pend2)` pair (`TPR`, `TyInv.tyf`, `OptTR`): an origin's root has the node and the instance of its type |
| **`substm_rcov`** (eighth unit), `go_gos_cov`, `substFr_spec` | `L2/SubstCov` | `substm` keeps coverage and the atom stores; `substFr` (`substm` at a λ-type row: the frame re-interned with substituted slots) denotes `substVss` of the slots and covers what the frame covered |
| `eval_vd` | `NM/EvalVd` (L1, new module; no definition changed) | the depth of the value of a node is at most the depth of the frame's slots (so `fresh(FVD(f), d)` is L1's `fresh (vds slots) dom`) |
| **`sim_sortTy`** | `L2/Binder` | the `N_SORT` arm over `LvlOps` satisfies the statement of `Leaf2.OK.sort` |
| `sim_ensureSortV`, `sim_ensureSortT` | `L2/Binder` | `ensure_sort` on a type is L1's `ensureSortS` over `whnfS` |
| **`sim_inferPi`**, **`sim_inferLam`**, **`sim_inferLet`** | `L2/Binder` | the `N_PI`, `N_LAM`, `N_LET` arms on ids are `inferPiS`, `inferLamS`, `inferLetS`, over any node walk that simulates (`InfSim`), any reduction that simulates, any check that simulates (`ChkSim`) |
| `sim_idConv`, `sim_idChk` | `L2/Check` | the id tests before `cv` and before the recursive check are L1's `idConv`, `idChk` (by injectivity of value ids; a λ-type never passes the test) |
| **`sim_checkLamW`** | `L2/Check` | `check_lam` after the reduction of the type is the tail of `checkLamS` (`checkLamS_eq`: `checkLamS = wh A >>= checkLamTail`, by `rfl`) at the reduced type |
| **`sim_checkT`** | `L2/Check` | `check_ty` (`cv`, or `whnf` + the verdict memo around `check_lam`) is one unfolding of L1's `checkS` at fuel `m + 1`, `0 < m`: the second `whnfS` of `checkLamS` is discharged by `whnfS_again` |
| `TOK`, `POK` (restated) | `L2/TyKey` | a λ-type of the state covers its node (kept by growth: `TOK.mono` now needs `State.WF`); an origin holds its root λ-type |
| `RCov.wf`, `RCov.slots`, `RCov.frame` (seventh unit) | `L2/Cov` | under `RCov` (every closure and thunk row's frame covers its node) every value id denotes a `Val.WF` value, every frame a `Frame.WF` |
| `absN_noFvar`, `eval_ret` | `L2/Cov` | a node of the store has no `fvar`; L1's `eval` of a node under a covering frame returns |
| **`eval_rcov`** (`eval_evalSp_cov`), `betaStep2_rcov`, `zeta2_rcov`, `evalHA_rcov`, `RCov.internV`, `mkApp2_plain`, `fresh2_plain`, `mkNatM_plain`, `RCov.setT` | `L2/Cov`, `Core`, `Lit`, `Tab` | coverage is kept by `eval` from a covering frame, β, ζ, `force_app`, `mk_app`, the leaf rows, every table write; `Inv.cov` carries it through `Sim` |
| `defn_value_closed` | `NM/EvalTotal` (L1) | the stored value of a definition is closed (so the root frame covers it) |
| `sim_putWcc`, `sim_putW`, `sim_getWcc`, `sim_getW` (restated) | `L2/Tab` | the write of an id that is the key or a fixed point keeps `Inv` with `Inv.fixC`/`Inv.fixW` (every id a column holds is a fixed point of it) and returns the fixed point; a read returns one |
| **`knot_simF`**, `knot_simF'`, `sim_memoF` | `L2/Whnf`, `L2/Lit` | `knot_sim` with: every result of `whnfCore2` is `FixC`, of `whnf2` is `FixW`; `knot_sim`, `knot_sim'` are corollaries |
| `whnfS_fix`, **`whnfS_again`**, `Sim.stepS` | `L2/Whnf`, `L2/Tab` | L1's `whnfS` of a `whnfTag` value, or at positive fuel of a value `w` maps to itself, returns it in the same state; on related states that is every `FixW` id; the L1 side of a `Sim` may be replaced by what it equals on related states |
| **`neverPi_abs`**, `VR.neverPi` | `L2/Ensure` | on a stored value, `neverPi` is "the row is not a `∀` row" |
| `sim_ensureSort`, `sim_ensurePi` | `L2/Ensure` | `ensure_sort` is `sortOfS` over `whnfS`; `ensure_pi` is `piOfS` over any reduction that simulates, and returns a `∀` row |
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
| `eval_sim`, `betaStep2_sim` (extended) | `L2/Eval`, `L2/Beta` | additionally `Fr ops wr s s' (orgsOf …)` (resp. `orgsSp`, `orgsBeta`): the tables of `L2/Tab` untouched, `Atoms.Inj` kept (under `AtomOps.KeepsInj`), and every entry the run added to the origin column is, read through `absO` in any later state, one of L1's origins of that evaluation; none if `wr = false` |
| `fresh2_spec`, `fresh2_eq` | `L2/Subst` | `fresh(vd, ty)` of `10_store.pk:412-416` interns `var (max l (vd ty)) ty`; it is L1's `fresh l ty` when `vd ty ≤ l` |
| `Sim.bind`, `Sim.bindL`, `Sim.readL`, `Sim.fix`, `Sim.pre`, `Sim.weaken`, `Sim.pure`, `Sim.fail`, `Sim.read`, `Sim.lift` | `L2/Tab` | the rules of the simulation relation of decision 10 |
| **`sim_hook`** | `L2/Tab` | an `M` computation with `Fr ops wr s s' L`, followed by a snapshot, simulates `putOrgs (Policy.trace tr) L` |
| `sim_getWcc/W/Red`, `sim_putWcc/W/Red`, `sim_tick`, `sim_snap` | `L2/Tab` | the columns and the budget against L1's table operations under the trace policy |
| `kind_abs`, `projHead2_spec`, `sim_memo`, `sim_force`, **`sim_applyHead`** | `L2/Whnf` | a row and its value have the same constructor; the projection test of `whnf_core_full`; the memo rule; the force of a thunk head; one round of `apply_all` (β with the hook, or one spine) |
| **`zeta2_sim`** | `L2/Zeta` | ζ at a thunk over a `let` (`12_red.pk:41-47`): `evalw` of the value, one frame cell, `evalw` of the body is L1's `zetaStep`, and the origins written are among `orgsCore`. Not yet wired into `Steps.core` (which needs the other cases of `core_step`) |
| **`knot_sim`** | `L2/Whnf` | for `ops` with `AtomOps.OK`, `KeepsInj` and steps with `Steps.OK`: at every fuel `applyAll2`, `whnfCore2` (both grades), `whnf2` simulate `applyAllS`, `whnfCoreS`, `whnfS` under `Policy.trace tr` |
| `eval_total`, `deltaBody_isSome`, **`deltaStep_isSome_iff`** | `NM/EvalTotal` (L1) | `eval` returns on a node whose loose indices the frame binds and that has no `fvar`; under `EnvWF`, `deltaStep env v` is `some` exactly when the head of `v` is a stored definition with as many levels as parameters |
| `CtOK.mono`, `sim_putUnf` | `L2/Tab` | the constant-table relation survives growth; the `VUNF` write keeps `TRel` |
| `rootFrame_spec`, `headArgs2_spec`, **`sim_unf`**, **`sim_delta`** | `L2/Env` | `unfoldable` by the table is `(deltaStep env X).isSome`; `unfold` after the tick (a `VUNF` hit, or the writing `eval` of the stored value under `fr_root(inst_mk …)`, then the `VUNF` write) returns `deltaBody`'s value and the spine's arguments against `putOrgs (orgsDelta env X)` |
| **`evalHA_sim`** | `L2/Core` | `force_app` is `evalHeadArgs`, origins among `orgsHA` |
| **`projCtor2_spec`**, `sim_proj` | `L2/Core` | `reduce_proj_core` at a constructor application is `projStep` (table, constructor id, field bound, argument count, level count, kind, arity); with the literal case as a parameter it is `projRed` |
| **`sim_core`** | `L2/Core` | `core_step` (ζ through `zeta2_sim` and `sim_hook`; the force of a thunk over an application; λ, thunk, projection and recursor heads; the projection value) is `putOrgs (orgsCore X) >>= coreStepS …` |
| `mkNatM_spec`, `rawNat2_spec`, `rawBytes2_spec`, `litShape_spec`, `sim_natRes`, `sim_natRed`, `sim_byteRed`, **`sim_lit`** | `L2/Lit` | `reduce_nat` is `reduceLitS`, for every numeral service with `LitOps.OK` |
| **`steps_ok`**, **`knot_sim'`** | `L2/Lit` | `Steps.OK` for the steps of the flat machine; the knot simulates L1's at every fuel, for `AtomOps.OK`, `KeepsInj`, `InstOps.OK`, `LitOps.OK` and `Sub.OK` |
| `st0_wf`, `ops0_ok`, `run6_l1` | `L2/Smoke` (not in the default build) | `State.WF` (with `NodesOK` on seven nodes) and `AtomOps.OK` have models; `eval_sim` applied to a concrete run |
| `nm_modelS` (re-proved) | `NM/S/Core` | unchanged statement; `nmCoreS.Run` now admits a flush before a record |
| `nodeVal_good`, `nodeKey_good`, `nodeArgs_spec`, `nodeStepS_sound`, `inferNodeS_sound`, **`inferNPCheckS_sound`** | `NM/S/Infer` (L1, fifth unit) | the node walk `inferNS` is sound with the type memo at the node's key, in one knot with `inferPS` and `checkS`, at every fuel and depth, for every policy |
| `nm_modelS` (re-proved, fifth unit) | `NM/S/Core` | unchanged statement and axioms; `engineRecordS` types the type and the value as nodes under the root frame |
| `idConv_fn`, `idChk_fn` | `NM/S/Kit` (L1, sixth unit) | the identity shortcuts keep `ConvFnS`, `ChkFnS` (reflexivity of conversion; `ChkSem.of_infer`) |
| `nodeStepIOS_sound`, `inferIONodeS_sound`, **`inferIONS_sound`** | `NM/S/Infer` (L1, sixth unit) | the cheap node walk and `inferIOS` are sound in one knot, with `tyio` at the node's key, at every fuel and depth, for every policy |
| `nm_modelS` (re-proved, sixth unit) | `NM/S/Core` | unchanged statement and axioms |
| `absF_inj`, `nodeVal_inj`, `absV_ne_nodeVal`, **`absKey_inj`**, `assoc_map_key` | `L2/TyKey` | frame ids, and the keys of the type memos, are injective; a lookup through an injective reading of the keys is the lookup |
| `absKey_le`, `absT_le`, `absPend_le`, `TyInv.grow`, `TyRel.grow`, `Inv.setTy`, `TRel.setTy` | `L2/TyKey`, `L2/Tab` | the readings survive growth; the invariant and the relation after a write to a type memo |
| `sim_frFor`, `KR.node` | `L2/TyTab` | `fr_for(env, n)` denotes `trimFor`; `(n, fr_for(env, n))` is the key `nodeKey` |
| **`sim_getTyio/Tyf/Chk`**, **`sim_putTyio/Tyf/Chk`** | `L2/TyTab` | the three type memos against L1's table operations under the trace policy |
| `Sim.evalL` | `L2/Infer` | the non-writing `eval`, then a continuation, against an L1 `match eval e fr with …` |
| `sim_memoTyf`, `sim_memoTyio`, `sim_memoChk` | `L2/Infer` | the memo rule at a key, for a monotone precondition |
| **`sim_inferNode`**, **`sim_inferIONode`** | `L2/Infer` | `infer(n, env, 1)` and `infer(n, env, 0)` up to their steps are `inferNodeS` and `inferIONodeS` with the memo at `nodeKey`: for every value walk and step that simulate L1's, and leaves with `Leaf2.OK` |

Executable checks (`L2/Smoke`, `#guard`): `eval` on the seven nodes (rows created, one spine
row for a two-argument application, `ev`/`org`/`cval`/leaf-cache entries, a second run is a
hit that changes nothing); `substm` on a spine and on a closure, and above the value's depth;
one β step with an argument left over.

`knot_sim'` is CONDITIONAL on `Sub.OK` only: two steps are still parameters with their
simulation statements. (1) `Sub.iota` against `iotaFireS O env tick (rcS …)
(prepareMajorS O env wcS whS N) N us Args` (U4e-5). Its definition needs the L2 twins of the
oracle's six functions, so even when written it is conditional on an L2 oracle until U5/U6
exist; "unconditional" for the knot means "over `Orc2.OK`". (2) `Sub.projLit` against
`projLit env N i C` (U4e-6). Everything else of the weak-head machine is the flat machine's:
force, β rounds, the three memos, the projection loop, the budget tick, ζ, `force_app`, the
head cases of `core_step`, projection of a constructor application, the literal reductions,
unfoldability, δ with `VUNF`.

Sixth unit: `sim_inferNode`, `sim_inferIONode` are CONDITIONAL on their parameters: the value
walk, the step, and `Leaf2.OK`. Nothing of U5 is closed yet: no fuel knot, no step. The
conversion-oracle contract has not been needed so far (the shells do not convert).

L1 statement changes: none in `nm_model`, `nm_modelS` (text and axioms). Sixth unit, changed
definitions that `nm_modelS` mentions through `nmCoreS`: `walkPS` and `checkLamS` (the
identity shortcuts), `inferIOS` (a `∀`-closure goes to the node walk), `inferPiIOS` (its `inf`
takes node, frame, value); new: `inferIONS`, `inferIONodeS`, `nodeStepIOS`, `idChk`, `idConv`.
The memo-free machine is untouched. Fifth unit, changed
definitions that `nm_modelS` mentions through `nmCoreS`: `engineRecordS` (nodes), `inferPS`
(thunks and closures go to `inferNS`), `checkS` (the body of a λ-type is typed as a node),
`inferLetS` (the declared type is typed before the value), the `inf` parameter of the five
rules of `S/InferRules`. The memo-free machine (`nm_model`) is untouched. Third unit:
`putOrgs` applies the policy also for an empty list (decision 9). Changed definitions
they mention: `nmCoreS.Run` is `∃ k n st₀, st₀.Sub st ∧ checkRecordS P env k n st₀ … = some st'`
(was: from `st` only); `St` has one more field `clk : Nat := 0` without a row; new definition
`Policy.trace`.

**What is still a parameter after the twentieth unit.** `nm_modelL2` assumes the services
(`LitOps.OK` has one more field, `strBytes`) and `Rest.OK` with ONE field:

- `iota`: for every oracle `o` with `o.OK env tr O` and every pair of reductions that
  simulate, `P.iota o wc2 wh2 c ls args` simulates
  `iotaFireS O env tick (rcS (Policy.trace tr)) (prepareMajorS O env wcS whS N) N us Args`
  from `s.atoms.name c = N`, `ls` a level list of the state denoting `us`, `VRs s args Args`,
  with the result relation `OptPR` (the reduct and the arguments left).

and the driver/ingest facts and the other record kinds as before. The complete list is
section 11. L1 changes of this unit (`NM/S/Infer`; statements of `nm_model`, `nm_modelS`
unchanged in text, both re-proved, axioms re-printed for them and for `nm_modelL2`,
`sim_appV`, `sim_projLit`: [propext, Classical.choice, Quot.sound]):

1. `inferStepS` has a parameter `infe : Expr → Frame → Val → M σ TVal` (the node walk for the
   root body of a λ-type), passed to both calls of `walkS`, where it passed
   `fun _ _ => dropOg infp` (the body's VALUE typed by the value walk); the knot passes
   `fun e fr _ => dropN (inferNS n) e fr`. Reason: `pi_cod_walk` types that body by
   `infer(body0, f2, 1)`, a `T_TYT` entry at (frame, node); L1 wrote the entry of the value.
   `inferStepS_sound` takes `hinfe : ∀ d, InfEFnS m d I infe`.
2. `inferPS (n+1) v` at a value that is not a thunk or closure: `match orgNode org v with
   | some (e, fr) => inferNS n e fr | none => inferStepS …` (was: `orgThunk org v` and
   `inferPS n` of the thunk VALUE, which went to `inferNS` one fuel unit later). New:
   `orgNode`, `orgNode_eq`, `orgNode_spec`. Reason: `infer(o & 0xFFFFFFFF, o >>> 32, 1)` at
   `13_tc.pk:735` needs no thunk row; L2 would have had to intern one.

**What is still a parameter after the nineteenth unit.** `nm_modelL2` assumes: the services
`AtomOps.OK`, `KeepsInj`, `InstOps.OK`, `LitOps.OK`, `LvlOps.OK`, `LvlCmp.OK` (now with the
field `zww`: `lv_zero_where_zero` is `Level.zeroWhereZero`); `Rest.OK` with TWO fields:

- `sub` (`Sub.OK`): iota and `projLit`, unchanged.
- `vals` (`ValArms.OK`), ONE field `appV`: `infer_val_full_x` at a value whose row is a spine
  (`kindV X = 7`) against `valStepS` (the memo `tyf` at the value, `getOrg`/`orgThunk`, the
  walk `walkS` over the argument values), for every `infp2`, `chk2`, `infio2` that simulate.

and the driver/ingest facts and the other record kinds as after the eighteenth unit. Proved
in this unit and no longer assumed: the body of the guard (`sim_guard`, for ANY reduction and
cheap value walk that simulate; `Guard`, `Guard.OK` are deleted and `Rest.arms` builds
`guard2` over `whnf2` and the walk it is given); `infer_val_io` at every value that is not a
`∀`-closure (`sim_ioVal`, `Arms.OK.ioVal`); `infer_val_full_x` at a sort, constant,
variable, literal and projection (`sim_valP`, for any spine arm). L1 change of this unit:
`guardRowsM` keeps a row by bit 0 of the codomain's mask (`(nmask b).keep 0`) instead of
`b.hasLooseBVar 0`; `guardRowsM_sound` now states "con-leche's rows are among the readbacks
and every row is good", `guardRows_fn`, `guardRowsS_fn` are adapted; the statements of
`nm_model`, `nm_modelS` are unchanged (axioms re-checked: `propext`, `Classical.choice`,
`Quot.sound` for `nm_model`, `nm_modelS`, `nm_modelL2`, `sim_guard`, `sim_ioVal`,
`sim_valP`).

**What is still a parameter after the eighteenth unit.** The hypothesis list of `nm_modelL2`
is unchanged in its names: the services `AtomOps.OK`, `KeepsInj`, `InstOps.OK`, `LitOps.OK`,
`LvlOps.OK`, `LvlCmp.OK`; and `Rest.OK` with THREE fields: `sub` (`Sub.OK`: iota, `projLit`),
`guard` (`Guard.OK`), `vals` (`ValArms.OK`: `valP`, `ioVal`). What changed:

- `Guard.OK` is the BODY of `check_proj_guard` only (the stored-sort branch or the walk, then
  the three loops) against `projGuardS` over `guardRowsS`. The memo around it is proved: the
  L1 text of a projection is `guardMemoS P (.const s us) i (projGuardS …)` (`memoGuard`,
  `NM/S/Proj`), the flat text `guardMemo2 hv i (g …)` with `hv` the head value of the
  subject's type (`projType2`), and `sim_guardMemo` relates them; a hit that skips the guard
  is a hit of L1.
- The run relation has a fourth step: `Run2.qry` (a boundary `Bnd`, then `Qry2`: from
  `recStart`, a flat computation with a `Sim` against an L1 computation that is `EngineS`,
  i.e. keeps `St.Inv` at every model of the environment). `qry2_run` turns it into L1's
  `CRun.qry` over `QryS`. So assumption (iv) of the caller is now: every record that is not a
  theorem or definition is checked as con-leche's `checkDecl` checks it (`Run2.old`), and
  what its checker asks the engine is a sequence of `Run2.qry` steps at the environment
  stored BEFORE or AFTER the record's installs, on inputs for which the `Sim` and the
  `EngineS` statements hold (good values, good nodes under good frames: `EngineS.whnf`,
  `.inferN`, `.hasType`). Not covered: a query at a staged constant table (section 10).
- L1 changes. `St` has the table `guard : List (Val × Nat)` with the row `GuardRowS` ("at
  every environment that grew from this one (`EnvLeT`) and every model that agrees on the
  stored names, the entry found for this structure and field satisfies `ProjGuardSem` for
  every `φ`"); `St.Inv`, `St.Sub` have a tenth field. `guardRow_of_sem` pays for the row at
  the write (the entry of a stored structure is the same entry later: `EnvLeT`; the claim
  reads the model at the constructor's and the structure's types only: `towerRowsAtS_back`,
  `eval_congr_M`). The four step functions (`inferStepS`, `nodeStepS`, `nodeStepIOS`,
  `inferIOStepS`) take the memo as a parameter `gm` with the contract `GmFnS`; the knots pass
  `guardMemoS P`. `Core.mono` has one more hypothesis: the pushed tables sit at pushed names
  (`declTables_former` at `CStep.old`, no table at a theorem or definition); `St.Inv.mono`
  needs it, because a guard row speaks of "the table found for this structure" and a table
  pushed for an OLD name would change it. `Core` has the fields `Qry`, `qry`; `CRun` the
  constructor `qry`; `nmCoreS.Qry = QryS` (`EngineS`, its closure lemmas). `nmCore`: both
  trivial. Statements of `nm_model`, `nm_modelS` untouched in text; both re-proved; axioms of
  `nm_model`, `nm_modelS`, `nm_modelL2` re-printed: [propext, Classical.choice, Quot.sound].

**What is still a parameter after the seventeenth unit.** The hypothesis list of `nm_modelL2`
is: the services `AtomOps.OK`, `KeepsInj`, `InstOps.OK`, `LitOps.OK`, `LvlOps.OK`,
`LvlCmp.OK`; and `Rest.OK`, which has THREE fields: `sub` (`Sub.OK`: iota, `projLit`), `guard`
(`Guard.OK`: `check_proj_guard` simulates `projGuardS` over `guardRowsS`, for every cheap
value inference that simulates), `vals` (`ValArms.OK`: `valP` against `valStepS`, `ioVal`
against `ioStepS`). `Arms.proj` and `Arms.ioProj` are gone (`Rest.arms` is a definition,
`Rest.OK.arms` a theorem). The driver's assumptions (i)–(iv) are unchanged. New in `CtOK`:
`CtOK'.tlps` (a structure's `CLPS` is its table's `levelParams`). ONE L1 definition changed:
`projGuardS` at a family whose type shows its sort (level count tested, the stored sort
instantiated, `isNeverZero`, the rows at the instantiated sort); `Guard.OK` is stated against
it.
`nm_model`, `nm_modelS` statements untouched; axioms of `nm_modelL2`, `sim_projN`,
`sim_ioProj` re-printed: [propext, Classical.choice, Quot.sound].

**What is still a parameter after the sixteenth unit.** The hypothesis list of `nm_modelL2`
is: the services `AtomOps.OK`, `KeepsInj`, `InstOps.OK`, `LitOps.OK`, `LvlOps.OK`, `LvlCmp.OK`
(new field `never`: `lv_never_zero(l) = (lvl l).isNeverZero`); and `Rest.OK`, which has TWO
fields: `sub` (iota, `projLit`) and `arms` (`valP`, `proj`, `ioVal`, `ioProj`). `isProof`
(reader included) and `case3` are gone: every field of the oracle is closed over the
services. The driver's assumptions (i)–(iv) are unchanged. New in `CtOK` (the ingest's):
`CtOK'.gen` (for EVERY constant: `CLPS`, `CNLPS`, `CTY` denotes the type, `CARITY = piCount`
of the type, `CRESSORT` = the level of `formerResSort` of the type or none), `CtOK'.bodies` (a
structure's `CTBODIES` has `bodies.size` entries, each a nonzero node id that denotes the
field body), `CtOK'.icaps` (an inductive's `CNPARAMS`, `CNIDX` are `caps.nparams`,
`caps.nIdx`). New columns `CEnt.res`, `CEnt.bodies`, `CEnt.inp`, `CEnt.nidx`. TWO L1
definitions changed: `isProofS` (`NM/S/Knot`) calls `fastV env` (`NM/FastClass`) where it
called `readProof2 env`; `case3S` walks by `formerSortOS` and answers `true` where the walk
reaches no sort (it failed). `nm_model`, `nm_modelS` statements untouched, both re-checked.

**What is still a parameter after the fifteenth unit.** The hypothesis list of `nm_modelL2`
is: the services `AtomOps.OK`, `KeepsInj`, `InstOps.OK`, `LitOps.OK` (new field `zeroList`),
`LvlOps.OK`, `LvlCmp.OK`; and `Rest.OK`, which has FOUR fields: `sub` (iota, `projLit`), `arms`
(`valP`, `proj`, `ioVal`, `ioProj`), `isProof`, `case3`. `cvr` and `majorIsProof` are gone:
nothing of conversion is a parameter. The driver's assumptions (i)–(iv) of the next paragraph
are unchanged. New in `CtOK` (the ingest's): `CtOK'.lits` (the guard of the old
string-literal rule = `ofListOn env`; the names of `Char`, `Char.ofNat`, `List.nil`,
`List.cons`, `String.ofList`, `UInt8`, `UInt8.ofNat`, `Array.mk` at their cells),
`CtOK'.induct` (a constructor's family), `CtOK'.nz` (an inductive's never-zero flag). New in
the store invariant: `COK.orgT`. No L1 definition changed in this unit; `nm_model`,
`nm_modelS` untouched.

**What is still a parameter after the fourteenth unit.** The list of the thirteenth unit
(next paragraph: the services and the four groups of `Rest.OK`) WITHOUT `CvRest.seta` and
`CvRest.unit`: `Rest.cvr` is `same`, `str`. So the hypothesis list of `nm_modelL2` is: the
services `AtomOps.OK`, `KeepsInj`, `InstOps.OK`, `LitOps.OK`, `LvlOps.OK`, `LvlCmp.OK`; and
`Rest.OK`: `sub` (iota, `projLit`), `arms` (`valP`, `proj`, `ioVal`, `ioProj`), `cvr` (`same`,
`str`), `isProof`, `case3`, `majorIsProof`. New in `CtOK` (the ingest's): an inductive's row
holds its level parameters, their count and `CF_ETA` = `caps.eta` (`CtOK'.ind`); a
constructor's row holds its level parameters (`CtOK'.clps`), their count and the node of its
type (`CtOK'.cty`).
What `Run2`/`Rec2` assume of the caller is now: (i) the state before the first record has
`Inv` and empty caches; (ii) at the start of every theorem or definition record the state
satisfies `CtOK env` and holds nodes that denote the record's type and value (ingest and
installs, U10); (iii) the step between two runs of `nm_check` is a `Bnd` (after a `keep`:
`WF` and `Atoms.Inj` of the grown stores, the ingest's; after a `reset`: `Inv` of the new
state); (iv) every other record kind is checked as con-leche's `checkDecl` checks it AND does
not leave value rows, frames or table entries in a region that is then kept (section 10: not
true of nm-pancake b9eb9e2). L1 change of this unit: `convUStepS` (the guard `idChk`);
`nm_model`, `nm_modelS` unchanged in text and axioms, `nm_modelS` re-proved.

**What is still a parameter after the thirteenth unit.** `nm_modelL2` exists; its hypothesis
list IS the open list. The services (`AtomOps.OK`, `KeepsInj`, `InstOps.OK`, `LitOps.OK`,
`LvlOps.OK`, `LvlCmp.OK` with the new field `zero` for `lv_eq(u, 0)`), and the record `Rest`
(`L2/CvArm`), each field a function of the oracle `o` of the level below, stated against the
L1 text over any `O` with `o.OK env tr O`:

- `Rest.sub` (`Sub.OK`): iota (`iotaS`), `projLit`.
- `Rest.arms` (`Arms.OK`): `valP`, `proj`, `ioVal`, `ioProj`.
- `Rest.cvr` (`CvRest.OK`): `same` (`same_closure` with the origin congruence, against
  `sameCS`), `seta` (`seta_rule` against `setaRuleS`), `unit` (`unit_rule`/`unit_like` against
  `unitRuleS`), `str` (`one_sided` at a string literal).
- `Rest.isProof`, `Rest.case3`, `Rest.majorIsProof`.

And what `Rec2` assumes of the caller (the ingest and the driver, section 10): the start state
of every record satisfies `Inv` and `CtOK env`, has empty caches, and holds nodes that denote
the record's type and value; all other record kinds go through con-leche's `checkDecl`.
`LzArms.more`, `LzArms.app`, `CvArms.convU` and the placing of `lazyArm` in `Parts` are no
longer parameters. No L1 definition changed in this unit.

**What is still a parameter after the twelfth unit.** As after the eleventh (list below),
with item 1 replaced: `CvArms.OK.lazy` is `lazyArm_ok` over `LzArms.OK`, whose three fields
are, each against the L1 text at the same fuel:

1a. `LzArms.more`: `ext_gate` (`extMore`), `seta_rule` both ways, `unit_rule` against
    `moreStepS` (it needs `inferS`, `checkS`, `inferIOS` at fuel `n`: `knot2_sim`,
    `knotIO_sim`).
1b. `LzArms.app`: `app_rule` against `appRuleS` (lengths, `head_ok`, the head's type by
    `headTyS`, `spineTS` or `convArgsS`); called by the δ phase and by the stuck phase.
1c. `LzArms.str`: `one_sided` at a string literal against `oneSidedS … (.lit (.strVal l))`
    (a string-literal service for `str_lit_of_list`, and the three table tests).

The record `lazyArm` is not yet put into a `CvArms` (items 2 and 3 below, `convU` and `same`,
are still open, and `LzArms` must become a function of the oracle `o` as the fields of `Parts`
are). The level-comparison service of item 8 is declared: `LvlCmp` (`eq`, `eqs`), `LvlCmp.OK`
(equal to `Level.isEquiv`, `Level.isEquivList` on ids in range). L1 changes of the twelfth
unit: 9.7 items 2–5 and the new item 10; the statements of `nm_model`, `nm_modelS` are
unchanged and both are re-proved.

**What is still a parameter after the eleventh unit.** The hypotheses of `tower_ok` (and of
`knot2_tower`, `conv_tower`) are the services and ONE record, `Parts.OK P env tr`; `CvSim` is
no longer a hypothesis of anything. Each field of `Parts` is a function of the oracle `o` of
the level below, and its statement is against the L1 text over any `O` with `o.OK env tr O`:

1. `Parts.cva`, `CvArms.OK.lazy`: one round of `cv_lazy` (`14_cv.pk:453-530`) against `lazyS`
   at fuel `n + 1`, for every `cv2`, `lz2`, `cu2` that simulate `convTS`, `lazyS`, `convUS` at
   fuel `n`. Contains: the quick tests (identity, sorts, `cv_pi`, `lam_rule`, two literals),
   the `Nat` rule, the literal step with the probe, the three δ cases with `one_sided` and
   the budgeted same-head attempt, the stuck phase (`head_ok`, `whnf_core_full`, `app_rule`,
   η, `ext_gate`, `seta_rule` twice, `unit_rule`).
2. `CvArms.OK.convU`: `conv_u` (`14_cv.pk:169-195`) against `convUS` at fuel `n + 1`.
3. `CvArms.OK.same`: `same_closure` (`14_cv.pk:79-140`) against `sameCS` (closure congruence,
   then the congruence at the recorded origins, both under `sipGuard`).
4. `Parts.isProof`: `is_proof` (`13_tc.pk:887-946`: `fast_class`, the memo, the cheap filter,
   the full rows) against `isProofS` at a fuel.
5. `Parts.case3`, `Parts.majorIsProof`: `iota_case3`, `major_is_proof` against `case3S`,
   `majorIsProofS` (they belong to ι, U4e-5).
6. `Parts.arms`: the four arms of `Arms.OK` (items 1–4 of the list of the tenth unit below).
7. `Parts.sub`: `Sub.OK`: ι and the literal projections (U4e-5, U4e-6).
8. The services: `AtomOps.OK`/`KeepsInj`, `InstOps.OK`, `LitOps.OK`, `LvlOps.OK`; `CtOK` and
   `NodesOK` of the initial state. A level COMPARISON service (`lv_eq`, `lvs_eq` against
   `Level.isEquiv`, `Level.isEquivList`) will be needed by item 1 and is not yet declared.

Each of 1–5 is proved without the tower: its proof has `o.OK`, `(P.sub o).OK`, `(P.arms o).OK`
as hypotheses and may call `knot_simF'`, `knot2_sim`, `knotIO_sim` at any fuel over them. L1
changes of the eleventh unit: `natProbeS` (two lines, 9.7 items 8 and 9); the statements of
`nm_model`, `nm_modelS` are unchanged and both are re-proved.

**What is still a parameter after the tenth unit** (everything else of U5's control flow is
flat text with a simulation theorem). The hypotheses of `knot2_flat`:

1. `Arms.OK.valP`: the value step of the full grade at a row that is not a thunk or closure,
   against `valStepS` (= the memo `tyf` at the value, `getOrg`, `orgThunk`, `inferStepS`:
   sort, literal, constant, variable, the application VALUE walk, the projection value).
2. `Arms.OK.proj`: `infer_proj` with `check_proj_guard` at a projection NODE, full grade,
   against `nodeStepS` at `.proj` (was `hproj` of `sim_nodeStep`).
3. `Arms.OK.ioVal`: the value step of the cheap grade at a row that is not a `∀`, against
   `ioStepS` (= the memo `tyio` at the value and `inferIOStepS`).
4. `Arms.OK.ioProj`: `infer_proj` at a projection node, cheap grade, against `nodeStepIOS` at
   `.proj`.
5. `CvSim env tr cv O.conv`: the conversion test (U6).
6. `Sub.OK`: ι (U4e-5) and the literal projections (U4e-6), inside the reductions.
7. The services: `AtomOps.OK`/`KeepsInj`, `InstOps.OK`, `LitOps.OK`, `LvlOps.OK`; `CtOK` and
   `NodesOK` of the initial state (now also: the two literal-table flags and the ids of
   `Nat`, `String`, `ByteArray`).

Each arm takes the walks it calls as arguments and its statement quantifies over every callee
that simulates, so an arm is proved without the knot and plugs in. Not in the knot at all: the
readers (`fast_class`, `is_proof`), which belong to conversion's oracle; the telescope mode of
`infer_app` (a refinement of `inferApp2`, section 6 item 5). No L1 definition or statement was
changed in the tenth unit.

Assumed as parameters (ninth unit): as the eighth, plus `InfNSim` (the node walk with
origins; `InfSim` of the rules is derived from it by `InfNSim.drop`) and the projection arm of
`sim_nodeStep` (`hproj`: `infer_proj` with its guard, not started). `nodeStep2` is not yet
under `inferNode2`'s memo shell and the knot is not tied. No L1 definition or statement was
changed in the ninth unit.

Assumed as parameters (eighth unit): `LvlOps.OK`; `Leaf2.OK.lit` (the literal type
constants: not started); and, as hypotheses of each rule that the knot will discharge by its
induction on fuel: `InfSim` (the node walk simulates L1's, given coverage of the node by the
frame), `ChkSim`, `CvSim` (the conversion: `Orc2`, U6), `RedSim`/`RedSimW` of the reduction
(`knot_simF'`, itself conditional on `Sub.OK`: ι and the literal projections). No rule is
wired into `inferNode2` yet, and no `Leaf2` instance is assembled.

Assumed as parameters (fourth unit): `InstOps.OK` (`inst_mk` returns the id of exactly
`Inst.mk' lps us`, grows the atom store, keeps it hash-consed), `LitOps.OK` (decision 13),
`CtOK env s` of the initial state (what the ingest must establish for the constant table:
`EnvWF env`; `kind` of every id is the kind of the constant of its name, `0` for no constant;
a definition's row has its level-parameter names, their count, and a value node denoting the
stored value; a constructor's `arity` is the number of leading `∀` of its type, as
`Expr.peelPis` counts them; a row has a projection table exactly when `env.findTable?` of its
name has one, with the constructor's id, the two counts and the number of level parameters;
the literal flags are `natLitStored env`, `byteLitStored env`). The obligation the third
unit announced for `Steps.OK.unf` is discharged in L1 (`NM/EvalTotal`), from `EnvWF`.

Assumed as parameters (third unit): `AtomOps.KeepsInj` (the level services keep the atom
stores hash-consed; separate from `AtomOps.OK` because `eval` alone does not need it and the
smoke model's `ops0` is not hash-consing); `Steps.OK`. Obligation that `Steps.OK.unf` will
raise: `unf v = (deltaStep env X).isSome` needs "the stored value of a definition
evaluates" (`deltaBody` is `some`), an eval-totality fact L1 has only inside soundness
proofs (from `EnvModel.wf.consts`); to be exported as an L1 lemma or carried in the L2
environment invariant.

Assumed as parameters: `AtomOps.OK` (level instantiation), `Atoms.Inj` (injectivity only),
`Atoms.OK` (instance `0` identity, level list `0` empty), `NodesOK` of the initial state.

L1 changes of the twenty-first unit (statements of `nm_model`, `nm_modelS` unchanged; each
makes L1 the program's text, `12_red.pk` at nm-pancake 2e2d75e):

1. `evalList` (`NM/Iota`) evaluates each pin under the frame TRIMMED for it (`trimFor`): the
   program builds one frame per pin (`fr_build`, `:609`).
2. `fireParams`, plain and stored-levels rules: `some none` (the certificate fails) where
   there are fewer arguments than constructor parameters (`:616`); it took a prefix before.
3. `iotaCertsS` (`NM/S/Iota`) takes the reduction `wc` and reduces the residual by it
   (`whnf_core(ct)`, `:641`: the call writes its memo), FAILS if the result is another value
   (the residual of a constructor's type is an application of the family), reads it by
   `headArgs` (was `spine?`), and tests the argument count (`:643-644`) before the
   comparisons. `iotaCertsS_sound` takes `RedFnS … wc`.
4. `iotaFireS` takes `wc` (passed to the certificates); `appStepS` passes it.
5. `prepareMajorS` (`NM/S/WhnfSteps`) expands a literal only under `natLitStored env`
   (`lit_to_ctor` tests `G_NATLIT`, `:532`). The pure `prepareMajor` is unchanged.
6. `Val.isNatSucc` (`NM/Whnf`) asks for the EMPTY level list (`is_nat_succ_app`, `:454`).
7. (L2 statement only) `PrepSim` at a recursor; `Sub.OK.iota` names `wcS` in `iotaFireS`.

New in the model of the stores (`L2/Store`, `L2/Tab`, `L2/Env`): `CEnt.isk` (`CF_ISK`),
`RuleEnt.fire`/`lvls`/`pins` (`RFIRE`, `RLVLS`, the pins), `LitCfg.natZero`/`natSucc`
(`G_P_NAT_ZERO`, `G_P_NAT_SUCC`); `CtOK'.isk`, `CtOK'.natC`, `FireR` inside `RulesR`; the
service field `InstOps.lparams` with its contract.

### 9.2 Measured cost

| part | lines | L1 functions refined | per function |
|---|---|---|---|
| `L2/Store` (one-time) | 761 | - | - |
| `L2/Inj` (one-time) | 300 | - | - |
| `L2/Eval` without tables (U1) | 671 | 6 | 112 |
| tables of `eval` (U2: 4 tables, 3 row kinds) | +302 in `Eval`, +55 in `Store` | 0 | 90 per table |
| `L2/Subst` (U3) | 539: 95 definitions, 444 proof | 3 | 180 |
| `L2/Beta` (first piece of U4) | 184: 45 definitions, 139 proof | 3 | 61 |
| two copies of `eval` + `Fr` (U4b) | +209 in `Eval`, +36 in `Beta` | 0 | - |
| `fresh2` | 24 | 1 | 24 |
| `L2/Tab` (one-time: monad, rules, 4 tables, hook) | 635 | 8 | 80 |
| `L2/Whnf` (the knot) | 594: 190 definitions and statements, 400 proof | 6 | 99 |
| `L2/Zeta` | 83: 14 definition, 55 proof | 1 (`zetaStep`) | 83 |
| constant table, literal cells, `VUNF` as state (`Store`, `Tab`) | +150 | 0 | - |
| `NM/EvalTotal` (L1) | 111 | - | - |
| `L2/Env` (unfoldability, δ) | 304: 60 definitions, 240 proof | 3 | 101 |
| `L2/Core` (`force_app`, projection, `core_step`) | 541: 130 definitions and statements, 410 proof | 6 | 90 |
| `L2/Lit` (numerals, `reduce_nat`, closing the knot) | 545: 150 definitions and statements, 395 proof | 6 | 91 |
| `L2/Smoke` | 278 | - | - |
| L1 (flush, clock, trace policy) | 40 | - | - |
| L1 `inferNS`, full grade (fifth unit) | +533/−124 over `S/Infer`, `S/InferRules`, `S/Kit`, `S/Proj`, `S/Core`: 110 definitions and statements, 290 proof | 5 new (`nodeKey`, `nodeArgs`, `nodeStepS`, `inferNodeS`, `inferNS`), 7 changed | 80 per new function |

| L1, 9.6 items 3, 4 (sixth unit) | +293/−37: 95 definitions and statements, 160 proof | 5 new (`idChk`, `idConv`, `nodeStepIOS`, `inferIONodeS`, `inferIONS`), 4 changed | 50 per new function |
| type memos as state (`Store`, `TyKey`, `Tab`, `TyTab`) | 30 + 260 + 90 + 228 = 608 | 6 table operations, `nodeKey` | 200 per table, of which 110 one-time (keys, injectivity) |
| `L2/Infer` (rule, memo rules, two shells) | 415: 75 definitions and statements, 340 proof | 2 | 125 per shell, 165 one-time |
| `L2/Cov` (coverage as an invariant; seventh unit) | 573, plus 130 at the call sites of `Sim.lift`/`sim_hook` and in the shells | 0 (an invariant kept by 9 store operations) | 60 per operation |
| fixed points of `wcc`/`w` (`Store`, `Tab`, `Whnf`, `Lit`) | +367/−90: `FixC`/`FixW` and the two guarded writes 150, `sim_memoF` and `knot_simF` 85 net, `whnfS_fix`/`whnfS_again` 35, `State.Le` 20 | 0 | - |
| `L2/Ensure` | 160: 35 definitions and statements, 125 proof (of which `neverPi_abs` 25, +15 for `RowOK` of a thunk at 6 sites) | 2 (`sortOfS`, `piOfS`) | 60 |
| `L2/SubstCov` (eighth unit) | 297: `substm_rcov` 229 (est. 60–100: the induction is a second pass over the three closure cases, and needed `substVs` keeps non-dummies), `substFr` 68 | 0 | - |
| `NM/EvalVd` (L1) | 164 | - | - |
| `L2/Binder` | 518: 105 definitions and statements, 410 proof (one-time: `Sim.bindF`/`bindLF`, `sim_evalP`, `sim_fresh`, `sim_frOpen`, `sim_atom` 130) | 4 (`ensureSortS`, `inferPiS`, `inferLamS`, `inferLetS`) + the sort leaf | 80 per rule |
| `L2/Check` | 440: 150 definitions and statements, 290 proof | 5 (`checkLamS`, `checkS`, `idChk`, `idConv`, `lamLevel`) | 88 |
| `L2/Walk` (ninth unit) | 983: `.val` step 400 (of which one-time `sim_substm`/`sim_substFr`/`sim_ensurePiW`/`ArgR` 110), `.lamTy` step 260, walk 85, `appSpine`/`N_APP` 140, node step 100; plus 55 for `PT` in four modules | 5 (`walkPS` both arms, `walkS`, `nodeArgs`, `nodeStepS`) | 200 per arm |

| `L2/Spine`, `L2/ConvU`, `L2/More`, `L2/CvArm` (thirteenth unit) | 1,083 for 9 L1 functions (120 per function): `convArgs` 60, `spineT` 150, `headTy` 110, `app_rule` 90; `lamsRule` 110, `conv_u` 180; `ext_gate` 70, `extMore` 60, `moreStepS` 75; assembly into `Parts` 178; +5 in `Store`/`Tab`/`Core` for the column `CCNF` |
| `L2/Seta` (fourteenth unit) | 435 for one L1 function with 13 branches: the L1 text cut in two (`setaRuleS_eq`, `setaTailS`) 45, the constructor side 75, the type side 130 (of which 50 are the five other kinds of constant, one `simp` each), the field loop with `sim_internProj` 75, the rule 85. Compiled at the second build. The cost is the case analysis on `env.find?` against `CKIND`, not the simulation |
| `L2/UnitLike` (fourteenth unit) | 677 for five L1 functions and one pure one: the L1 text in pieces 80, `propType2` 60, the field loop 65, `peelN` and `unitHead_spec` 190 (the table tests against `unitShapeM`: four nested lookups; the wildcard alternative of `cases` keeps the other kinds of constant at one line each), `instFrame` 30, `unitLike2` 110, `neut2` and the rule 110. Compiled at the second build. The `∀` steps are `piKids_spec`/`pi_evals`/`sim_piCod` of `cv_pi` unchanged: a third user of them |
| `L2/Bound` and the driver of `L2/Record` (fourteenth unit) | 350 + 36 net: the `setCt` family 150 (22 lemmas, 18 of them copies of the `setT` family by text substitution), `TRelN` with `fresh`/`grow`/`setCt` 70, `EnvLe` and the two δ lemmas 45, `Bnd`, `Carry`, `Bnd.rel` 60; `Rec2`/`Run2`/`rec2_run`/`run2_crun`/`nm_modelL2` rewritten (+36). Compiled at the second build |
| `L2/Same` (fifteenth unit) | 668 + 74 in `L2/Eval` for six L1 functions: the closure pair and the shape test on rows 150, the origin column against `St.orgOf` 170 (the reversed association list, the depth test, `absOv`), the guard 90 (`Inv.setSip`, `TRel.setSip` built field by field: the `.st` route gave the wrong L1 state), the two loops 130, the rule 110; `COK.orgT` with `trimFor_idem` and seven patched lemmas 74. Three builds. The estimate (500–800) held; the unplanned part was the invariant |
| `L2/LitList` (fifteenth unit) | 381 + 30 for one arm: the L1 side (`eval` of the literal term under the root frame, by `simp` with the definitions) 85, `Grow` and the four store steps 65, `lit_list` 110, the arm 110. Above the estimate (200–300) by the store bookkeeping of eight sequential interns, which `Grow.trans` keeps at one line each. Compiled at the third build. `projLit` will reuse `litList2_spec` as it is |
| `major_is_proof` in `L2/CvArm` (fifteenth unit) | 95 + 12: one table function against `recNeverZero` (three nested lookups, the wildcard `cases` for the other kinds) and a five-line simulation. Compiled at the first build |
| `L2/Record` (thirteenth unit) | 354: `nm_check` and its simulation 190; `TRel.fresh` 10; `Rec2`, `Run2`, `rec2_run`, `run2_crun`, `nm_modelL2` 150; +3 in `Lazy` (`LvlCmp.zero`) |
| `L2/Lazy` (twelfth unit) | 1,618 for 14 L1 functions (116 per function): level service, `cv_pi`, `lam_rule`/`extRule` 400 (of which `piKids`, `sim_fresh2`, `sim_piCod` 130); `Nat` rule 250 (case lemmas of `natRuleS` 90); probe 200; quick tests and `lazyStepS_eq` 240; δ phase 330 (`unfoldable` 50, `unfold` 55, `one_sided` 95, phase 130); stuck phase 190; assembly 75; +10 in `Store`/`Tab` for the two columns. L1: +75 (`unfoldMS` 40, the four small changes 35) |
| `L2/Conv` (eleventh unit) | 702: small rules and `OTR`/`CP` 70, pair caches 190 (of which definitions 25), `cv` shell 200 (definitions and the L1 text with holes 75), rules as parameters and the knot 75, oracle record, `Parts`, tower 165; +130 in `Store`/`TyKey`/`Tab`/`TyTab` for the four tables | 9 | 92 |
| `L2/Knot` (tenth unit) | 615: the knots and their two theorems 230 (of which definitions and contracts 120), literal leaf and `leaf2` 75, cheap `N_PI` and node step 115, `VR.clos` and selection lemmas 70, oracle 35; +15 in `Store`/`Tab` | 8 | 77 |

- A table that memoises a pure function costs about 90 lines once its row is stated in the
  monotone form; the estimate (150) was high. The proof change in the function that uses it
  is the hit case (5–10 lines) and one `mono` per intermediate state.
- `substm` cost 180 lines per L1 function, above the 112 of `eval`: three closure cases that
  are copies (lam, pi, thunk; 20 lines each), the memo, and `subst_fix` (60 lines), which is
  a fact about the STORE (canonical spines) that L1 did not have.
- The stateful layer is NOT more expensive per function than the pure one once the rules of
  `Sim` exist: the knot cost 99 lines per L1 function against L1's own ~120. The reason is
  that `Sim.bind` carries the invariant, the growth, the table relation and the clock, so a
  case of the knot is one `Sim.bind` per call plus the monotonicity of the relation of the
  values in scope (`VR.mono`). The one-time cost was 635 (`Tab`) + 209 (`Fr`).
- U4e so far: 1,651 lines for 15 L1 functions and the constant table, 90–100 lines per
  function. The functions that "build values AND walk the environment" came in at the
  stateful rate, not at the pure rate on top of it: the environment walk is one `CtOK` field
  per fact read (`kind`, `defn`, `ctor`, `tbl`), and a case of `core_step` is one `Sim.bind`
  per call after the L1 side has been put in the shape of its match arm (`simp only
  [coreStepS, …]` on a value rewritten to its constructor). The recurring cost is the
  row/value correspondence at each `match` on a row (`kind_abs`, `absV_const`, `absV_lam`,
  helper functions on rows with an `_of_kind` lemma for the fall-through arm): 10–20 lines
  per match.
- Eighth unit: a rule of inference costs 80–90 lines with its simulation theorem, once the
  five one-time rules exist. The shape is fixed: `Sim.fix` the entry state, compute every
  pure L1 `eval` up front by `eval_total` (coverage) and rewrite the L1 side to its `some`
  arm, then one `Sim.bindF` (a call) or `Sim.bindLF` (an L2 store step against a pure L1
  value) per line of the program, moving the facts in scope along `State.Le`. Each of
  `sim_inferLet`, `sim_checkLamW`, `sim_checkT` compiled at the first or second attempt.
- Ninth unit: the walk came in at 130–190 proof lines per arm, twice the rate of a rule:
  12–14 program lines per arm, each one `Sim.bindF`/`bindLF` plus the transport of 6–8 facts
  along `State.Le`. Continuation-passing form (the step takes the rest of the walk, with an
  invariant `C` monotone along `State.Le`) kept the recursion a 50-line structural induction
  on the argument list. Splitting L1's `walkPS` into per-argument steps needed no L1 change
  (`walkPS_cons` is `rfl`).
- Tenth unit: tying the knot cost 230 lines and no new idea: both theorems are one induction
  on fuel whose step applies the shell (`sim_inferNode`, `sim_inferIONode`), the node step
  and `sim_checkT` to the induction hypotheses. Two things made it cheap: every rule had
  been stated for ARBITRARY callees with a `…Sim` hypothesis, and the fuel side condition of
  `sim_checkT` is met by failing at fuel 1. The cheap `N_PI` arm compiled at the first
  attempt as a copy of `sim_inferPi` (65 lines of proof).
- Every build of the L2 modules takes under 10 s; each unit took one session.

| `L2/IsProof` (sixteenth unit) | 261 for three L1 functions: the memo pair 55 (copies of `sim_getChk`/`sim_putNeg`), the full test 45, the filter 75, the rule 50. Two builds (one `cases <;> rfl` that needed the inner match unfolded) |
| `L2/FastClass` + `NM/FastClass` (sixteenth unit) | 1,188 + 990. L1 (990): the reader as the program computes it 250 (leaf walks `typeLeaf`/`termLeaf`, the interpreters, two mutual structural recursions on `Val`), its soundness against `proofPW` of the readback 560 (the telescope lemmas for `ins = instLP ∘ instantiateList`: `tsGo_ins`, `binderDom_ins_lt/ge`, `peelPis_ins`; `TSound` with the root telescope generalised; `constTC_sound` through `headTypePW_instantiateLevelParams`), reading equations 180. L2 (1,188): node loops with specs 330, the readers in `M` with `AStep` specs 700 (each spec is "reads, then at most three service calls", composed by `AStep.trans`; the value recursion is a tail call at the unchanged state, so nothing is transported across it), the `Sim` 40. Six builds for L1, four for L2. The estimate of the fifteenth unit (350–550 for `is_proof` with `case3`) missed by a factor of four: it priced the reader as a table lookup, and the reader is a second, different implementation of con-leche's `proofPW` whose agreement with it is a soundness proof, not a simulation |

| `L2/Case3` (sixteenth unit) | 374 + 60 of L1 for two L1 functions: `case3S` by the program's cases 70, the stored-sort branch 45, the walk 75 (a copy of the `∀` branch of `sim_unitLike`), the rule 120. Four builds. Below the estimate (450–700) made two hours earlier: `pi_evals`, `sim_evalP`, `sim_fresh2`, `sim_piCod`, `sim_instFrame`, `eval_total` and the new `AStep` specs were all there |
| `L2/ProjArm` (seventeenth unit) | 418 + 60 in `L2/CvArm`: the table tests 75, `infer_proj` 115, the two node arms 130, the L1 texts factored through one tail 45. Five builds, all elaboration (`subst` direction of `BR`, unification of `pre` under `Sim.readL`, a name clash with `Core.proj2`). Cheap because it only RUNS the machine: every step is an existing lemma (`sim_evalP`, `sim_instFrame`, `frMake_spec`, `headArgs2_spec`, `projEntry_body_wf`) |
| `L2/Guard` (nineteenth unit) | 594: the guard sort at a stored result sort 20, the third loop (rows) 85, the first loop (parameters, with the `vd` invariant for `fresh`) 65, the second loop (fields) 105, the rows of a guard 100, the two branches and the level-count test 160. Three builds; the errors were the state equation of `Sim.pure` closures and `match … = M.lift … >>= …` not closing by `rfl` | 5 | 119 |
| `L2/IoVal` (nineteenth unit) | 772: L1 facts 70, `infer_atom` (constant type, literal type, sort) 165, the telescope walk 65, the step with the thunk, spine and projection cases 230, the memo with the two kinds of key 80, `infer_val_full_x` away from spines 130. Six builds (two of them one-line fixes) | 3 | 257 |

| `L2/AppV` + `L2/Walk` (twentieth unit) | 189 new, `L2/Walk` +237/−145 (the three walk theorems restated over `WArg`; the proofs changed only where the argument was evaluated), `NM/EvalTotal` +162 (`eval_covers`), `NM/S/Infer` +67/−18, wiring 60. One build error in `L2/Walk` (a `-` in a `fun` pattern); `L2/AppV` and the knot compiled at the first build. Against 900–1,300 estimated: the origin needed no `Sim` rule (`Sim.stepS` with `orgOf_eq`, `org_row` of `L2/Same`), and `og_of_subject`/`og_store` are the pair of `TPR` | 1 arm | - |
| `L2/ProjLit` (twentieth unit) | 256: L1 side 25, the two store steps 75, `litOf` 25, the rule 95. Two builds | 1 | 256 |

### 9.3 Revised estimate for L2 (L2a + L2b, without ingest and level store)

Twenty-third unit (U8, data side): +3,106 lines (`L2/RepF` 754, `L2/FTrim` 426, `L2/RepC` 483,
`L2/RepN` 286, `L2/RepS` 827, `L2/PTab` +84, `L2/Refine` +30, `L2/RepV` +56, about 190 in L2a
for `fcanon` and `evS`: `Store`, `Eval`, `Subst`, `SubstCov` and seven callers); the L2b
modules are 4,889 lines. Against the estimate of the twenty-second unit: frames about 1,370
with the L2a part (est. 900–1,300), node and constant
rows 286 (300–500), the state record with the caches and memo cells 1,310 (600–900: every
write has its own lemma). **What remains of the data side: 1,500–2,300 lines** (2.3, unproved
part: (a) `V_LAMTY` 150, (b) pair caches 300–400, (c) `T_TYO` 100–150, (d) pushed frames
300–500, (e) `vd` columns 200–300, (f) second caches 200–300, (g) nested trimming 300–500).
The reification (6,000–10,000 in the estimate below) is on hold and is not repriced here.

Twenty-second unit (U8, first part): +1,739 lines in four modules (`L2/Pack` +163, `L2/PTab`
628, `L2/Refine` 522, `L2/RepV` 426) and +30 net in `L2/Conv`/`L2/Iota` for deviation (c).
Measured: a primitive with a hash-consing table costs about 400 lines (`RepV`), the table
theory was 630 once. **U8 repriced: 9,000–14,000 lines remain**: frames with `fcanon` and
`T_FAR` 900–1,300 (of which 300–500 in L2a callers); node and constant rows 300–500; the
packed state record with every cache as a `TabRep` instance and the frame memo cells
600–900; reification of the ~500 L2a definitions as `Prog` (15–25 lines each where
mechanical; a tactic for `IsProg` would cut this by half or more) 6,000–10,000; the second
caches and the other items of 2.3 "What U8 discharges" 1,000–1,500. The reification is the
bulk and the risk: before starting it, decide between per-function `IsProg` witnesses and
rewriting L2a's store accesses through a small interface (a one-time edit of L2a of
comparable size that makes the packed text the same text).

Twenty-first unit: L2 is at 24,378 lines (+2,043 net: `L2/Iota` 1,047, `L2/Prep` 914, the
columns and the service field 80, `CvArm`/`Record` −45 with `Rest` gone); L1 +30 net. ι was
priced at 2,000–3,000 lines. **L2a has no open part**: every function of `12_red.pk`,
`13_tc.pk`, `14_cv.pk` that `nm_check` reaches has flat text with a simulation theorem, and
`nm_modelL2` assumes the services and the facts of `Run2` only (section 11).

What remains before the Pancake proof, repriced:

| piece | lines | note |
|---|---|---|
| U8 (L2b packing: rows as words, frames as mask/entries/far list, 32-bit fields, table slots, second caches, scratch stacks) | 5,000–8,000 | unchanged; not started. Discharges the L2b rows of 11.4 and the width facts of section 10 |
| U9 (level store, instances, numerals and blobs: the six service contracts) | 3,000–5,000 | `InstOps.lparams` is one more small contract (a loop over `lv_mk`, `linst`, `ll_mk`) |
| U10 (ingest: `CtOK'` rows, `NodesOK`, the other record kinds as `Run2.old`/`Run2.qry`) | 6,000–10,000 | 26 rows of `CtOK'` now (two new, `FireR` in `recr`) |
| open deviations that need a decision first (11.4, 11.5) | 300–800 | the order in the walk of `iota_certs`; the residual; the level count of a constructor row; the older rows |


Twentieth unit: L2 is at 22,359 lines (+536 net); L1 +193 net. `appV` cost about 700 lines
in all against 900–1,300; `projLit` 256 (it was inside the 2,000–3,000 of `Sub`). Left of
`Rest`: ι alone. Repriced after reading `12_red.pk:432-720` at ab85d44 against `NM/S/Iota`,
`S/Rescue`, `S/WhnfSteps`: (i) new columns in `CEnt`/`RuleEnt` with their `CtOK'` rows and
`CtOK.mono` (`CF_ISK`; per rule `RFIRE`, `RLVLS`, the pins `RPINOFF`/`RPINLEN`): 150–250;
(ii) the step itself (`iota`: the three count tests, the rule search `RulesR.find`, the
comparand levels by `lsinst` or by `linst` of the constructor's parameters, `iota_case3`
through the oracle, the frame of the reduct by `instFrame`/`frMake`, `eval`, the hook):
400–600, every piece exists; (iii) `iota_certs` (`fireParams` with `evalList` over the pins,
`convAllS`, `certWalkS` = a walk with `check_ty_o` per argument, the index comparison after
`whnf_core`): 500–800, of which `certWalkS` against the program's loop needs a comparison
first (L1 evaluates domain and codomain by `eval`, the program uses `pi_dom`/`pi_cod` and
accepts a `V_LAMTY`; `res.spine?` against `nargs_of` after `whnf_core`); (iv)
`prepare_major`: `peek_ctor` 80–120, `is_ctor_app`/`is_nat_succ_app` 60, `lit_to_ctor`
100–150 (`bg_pred` is a service), `major_to_ctor` with K (`infer_val_p`, `whnf`, `conv_ty`,
`is_proof`) and structure η (the `V_PROJ` rows of `sim_internProj`, `L2/Seta`) 500–800:
750–1,150. Total 1,800–2,800 for ι, two sessions. The rest of the estimate below is
unchanged.

Nineteenth unit: L2 is at 21,823 lines (+1,361 net: `L2/Guard` 594, `L2/IoVal` 772, the rest
wiring); L1 +32/−17 (`NM/Proj`, `S/Proj`). The body of the guard cost 594 against 800–1,200
estimated (the walk branch and the level services were there; the three loops are 255 of
it). `infer_val_io` cost about 640 of `L2/IoVal` against 800–1,200 (the projection is
`sim_projTail` with `sim_guard`; the thunk case needs only the head of `evalHeadArgs`,
`evalHeadArgs_fn`); `valP` away from the spines about 130. Left of `Rest`: `appV` 900–1,300
(the walk over argument VALUES: `walkVal2`/`walkLam2` of `L2/Walk` take argument NODES under
a frame, `ArgR`; either they are generalised over the argument, about 450 lines of proofs
touched, or copied; plus the origin read: `VORG` and `T_EV` against `getOrg`/`orgThunk`,
for which no `Sim` rule exists yet, and `og_of_subject`/`og_store` against the pair
`(T2 × Pend2)` that `inferP2` already returns), `Sub` 2,000–3,000: 2,900–4,300 to delete
`Rest`. The rest of the estimate below is unchanged.

Eighteenth unit: L2 is at 20,462 lines (+188 net); L1 +263 net (`S/State` +137, `S/Core` +65,
`S/Proj` +26, `Sem` +22, the rest threading). The guard table cost 317 net of L1 and L2
together (181 and 136) against "300–500 of L1" estimated: the row in closure form (`GuardRowS`
quantifies over the grown environment and the agreeing model) makes `stable` and `mono` two
lines each, and the L2 side is the `prf` memo copied. The query step cost 134 net (L1 82, L2
52) and was not in the estimate. Left of `Rest`: the body of the guard 800–1,200 (three
loops; no L1 change expected), `ioVal` 800–1,200, `valP` 900–1,300, `Sub` 2,000–3,000:
4,500–6,700. New, for the other record kinds: the `xe_*` entries as flat text with their
`Sim` (`xc_vars`: a frame of fresh variables; `xe_whnf`, `xe_infer`, `xe_defeq`,
`xe_has_type`, `xe_ensure_sort`; read-back is outside the engine) 600–1,000; the facts that
make their inputs good (9.5 item 4) are the record checkers' (U10) and not estimated; the
restriction lemma for staged tables (section 10) 400–800 of L1, in con-leche's terms.

Seventeenth unit: L2 is at 20,274 lines. The node arms of `infer_proj` came in at 478 against
500–1,000 for one. What is left of `Arms`, repriced after reading the program text: the guard
900–1,400 of L2 plus 300–500 of L1 (a `guard` table in `St` with its row invariant, or a
replay argument; the stored-sort branch re-proved; three loops: parameters, rows, the row
tests); `ioVal` 800–1,200 (the memo `VTY`, `infer_atom` with `const_type`, the thunk case
with `whnf_core`, `tel_apply` against `walkIOS` on value arguments, `V_PROJ` by
`sim_projTail`); `valP` 900–1,300 (as `ioVal` plus origins and `check_ty`). `Arms`
2,600–3,900 more; `Sub` 2,000–3,000 unchanged.

Sixteenth unit: L2 is at 19,806 lines (plus 1,050 of L1). `is_proof` with its reader came
in at 1,449 of L2 and 990 of L1, `case3` at 382 and 60, against 350–550 for both; see 9.2 for
why the reader was mispriced. U6 (the oracle's fields and the rules of conversion) is done.
Unchanged in kind: the four `Arms`, `Sub`, U8 2,500–4,000, the nested-trimming lemma 300–500.
Lesson for the two that are left: a piece that READS STORED DATA to decide something (the
guard of projections, the columns of `infer_proj`, `peek_ctor`, `major_to_ctor` with K and
structure η) has an L1 side that must first be made the program's reader (or checked to be
it already), and that is a soundness proof, not a simulation; a piece that only RUNS the
machine over existing lemmas (`case3`'s walk) costs what the estimates said or less. With
that, `Arms` is more likely 2,600–4,200 and `Sub` 2,000–3,000.

Fifteenth unit: L2 is at 17,915 lines. `same_closure` came in at 742 against 500–800, the
string arm at 411 against 200–300, `major_is_proof` at 107. Left of U6: `is_proof` (the
reader `readProof2`/`fast_class`, the `T_PX` memo, the filter and the full test) with `case3`
(`iotaNoCert`, `formerNeverZero`, `formerResSort` as table columns or node walks, the walk
`formerSortS`, a zeroness service on levels): 350–550 (raised from 250–400 less 107: `case3`
needs more of the constant table than was counted). Unchanged: the four `Arms` 2,300–3,600,
`Sub` 1,700–2,450 (of which `projLit` is now 100–150, since `litList2_spec` exists), U8
2,500–4,000, the nested-trimming lemma 300–500. The other record kinds: the Pancake edit was
chosen (decision (1): a dirty flag that forces a reset at the next boundary; in the nm-pancake
working tree, uncommitted, at the end of this unit), so `Bnd` stays as it is and no model of
`60_xo.pk` is needed for `nm_modelL2`.

Fourteenth unit: L2 is at 16,668 lines (16,390 without the smoke module). Retention came in at
386 against 200–400, `seta_rule` at 447 against 350–500, `unit_rule` with `unit_like` and
`is_prop_type_full` at 686 against 500–800: three estimates in a row inside their ranges.
Left of U6: `same_closure` 500–800; `is_proof` with `case3`/`majorIsProof` 250–400;
`one_sided` at a string 200–300: 950–1,500. Unchanged: the four `Arms` 2,300–3,600, `Sub`
1,700–2,450, U8 2,500–4,000 (plus the nested-trimming lemma for `unit_like` and `app_rule`'s
telescope, 9.7 (a)/(b), est. 300–500 if done in L1/L2 rather than left to U8). New, not in the estimate: the other record kinds on the flat machine (section
10), which is either a Pancake edit (a reset after a record that ran the engine) or a model of
`60_xo.pk` with an L1 step for it (not estimated; larger than U7).

Thirteenth unit: L2 is at 15,153 lines (14,875 without the smoke module). U6 is at 3,543
(+1,083) with 32 of its ~50 L1 functions done; the three pieces came in inside the estimates
of the twelfth unit (`convArgs`/`spineT`/`app_rule`/`headTy` 407 of 400–650; `lamsRule` and
`conv_u` 291 of 250–400; `ext_gate`/`extMore` with the assembly of `moreStepS` 207 of
150–250). Left of U6, unchanged: `seta_rule` 350–500; `unit_rule`, `unit_like`,
`is_prop_type` 500–800; `same_closure` 500–800; `is_proof` with `case3`/`majorIsProof`
250–400; `one_sided` at a string 200–300: 1,800–2,800, so U6 lands at 5,350–6,350. U7 is DONE
at 354 against 800–1,200: the driver modelled resets before every record and leaves the other
record kinds to con-leche's checker, so there is no flush logic and no second record kind in
it; retention across records (`nm_boundary` resets only a large region) is a refinement that
needs `TRel` against a non-empty L1 state (`St.Sub` already permits it: 200–400). Still open
besides U6: the four `Arms` and `Sub` (U5c-7…, U4e-5, U4e-6, as estimated). The total below
is unchanged.

Twelfth unit: L2 is at 13,711 lines (13,433 without the smoke module). U6 is at 2,460 (the
tables 140, `L2/Conv` 702, `L2/Lazy` 1,618) with 23 of its ~50 L1 functions done; measured in
`L2/Lazy`: 116 lines per L1 function, where the estimate of the eleventh unit for the same
pieces (quick tests, `cv_pi`, `lam_rule`, the `Nat` rule and the probe, the δ phase, the stuck
phase and η, `head_ok`) was 1,700–2,700: 1,618 is just below its lower end. Left of U6 at the
same rate: `convArgs`, `spineT`, `app_rule`, `headTy` 400–650; `lamsRule` and `conv_u`
250–400; `ext_gate`/`extMore` 150–250; `seta_rule` 350–500; `unit_rule`, `unit_like`,
`is_prop_type` 500–800; `same_closure` 500–800; `is_proof` 250–400; `one_sided` at a string
200–300: 2,600–4,100, so U6 lands at 5,100–6,600 (the eleventh unit said 4,900–7,400). The
total below is unchanged.

Eleventh unit: L2 is at 12,080 lines (11,802 without the smoke module). U6 is at 830 (the
tables 130, `L2/Conv` 702) with 9 of its ~50 L1 functions done at the stateful rate (92 per
function), and its knot structure complete. The rest of U6 by rule, at 80–110 lines per L1
function plus the pure rate where values are built: quick tests with the level-comparison
service 150–250; `cv_pi`, `lam_rule`/`extRule`, `lamsRule` (three uses of `fresh2`, `frMake`,
`apply`) 400–600; `conv_u` 150–250; `head_ok`, `convArgs`, `spineT`, `app_rule`, `headTy`
500–800 (plus the telescope mode with inference's, section 6 item 5); the `Nat` rule and the
literal step with `probeS`/`probeB` on `K` 350–550; `unfoldable` with ranks, `unfold`,
`one_sided`, the δ phase 500–800 (after 9.7 item 2 is settled in L1); the stuck phase and η
200–300; `ext_gate`, `extMore` 150–250; `seta_rule` 350–500 (constant-table columns `CF_ETA`,
inductive rows, shared with `infer_proj`); `unit_rule`, `unit_like`, `is_prop_type` 500–800;
`same_closure` with `sipGuard`, `entriesEq`, `orgPair` 500–800 (`orgPair` needs "the `T_EV`
entry at the origin is the value" as the reading of L1's `eval e fr = some a`, shared with
`Arms.OK.valP`); `is_proof` with the readers and `prf` 500–800: 4,300–6,800, so U6 lands at
5.1–7.6k (was 5–7.5k). The L1 changes 9.7 asks for (items 2–7): 250–450 lines of L1.
**18–26k for L2 ⟶ L1**, unchanged; done 11.8k, remaining U5 2.3–3.6k, U6 4.3–6.8k, U4e-5/6
1.7–2.5k, U7 0.8–1.2k, U8 2.5–4k.

Tenth unit: L2 is at 11,249 lines (10,971 without the smoke module); U5 is at 5,080 with 27
of its ~55 L1 functions done and the knot tied. The rest of U5 is the four arms and the two
refinements: `infer_proj` with the guard at both grades 700–1,100 (the estimate of 250–350
did not count the constant-table columns for projections and inductives, `former_sort_walk`
and the L2 twins of `openParamsM`/`guardRowsM`), the value step of the full grade 600–900,
of the cheap grade 400–600, readers 300–500, telescope mode 300–500: 2,300–3,600. The σ
item (200–400) is gone (Pancake edit). **18–26k for L2 ⟶ L1**, unchanged; done 11.0k,
remaining U5 2.3–3.6k, U6 5–7.5k, U4e-5/6 1.7–2.5k, U7 0.8–1.2k, U8 2.5–4k.

Ninth unit: L2 is at 10,645 lines (10,367 without the smoke module); U5 is at 4,450 of an
estimated 6,500–9,000, with 19 of its ~55 L1 functions done. The rest of U5 (`infer_proj`
with the guard 250–350, literal leaf and `Leaf2` instance 150–250, memo shell around
`nodeStep2` 100, value walks 600–900, cheap grade 500–800, knot 400–600, readers 300–500,
telescope mode 300–500, the σ omissions of 9.6 item 10 in L1 200–400 unless edited away in
the Pancake): 2,800–4,400. **18–26k for L2 ⟶ L1** (was 18–27k).

Eighth unit: L2 is at 9,600 lines (9,322 without the smoke module); U5 is at 3,400 of an
estimated 6,500–9,000, with 14 of its ~55 L1 functions done at 80–90 lines each. The rest of
U5 (walk with origins and the telescope mode, `infer_proj` with the guard, node step, value
walks, cheap grade, knot, readers, literal leaf): 4,200–6,500 (the walk is the one piece
where the pure rate applies on top: `substFr`, the σ lists, three L1 `eval`s per step).
**18–27k for L2 ⟶ L1** (was 18–28k).

Seventh unit: L2 is at 8,329 lines (8,051 without the smoke module); U5 is at 2,100 of an
estimated 6,500–9,000 (coverage 690, fixed points 280, `Ensure` 170 came in inside their
estimates of 300–500 + 150 once the 190 lines of call-site changes are counted with them).
**18–28k for L2 ⟶ L1**, unchanged. Not in the estimate before and now counted: `substm_rcov`
(60–100).

Sixth unit: L2 is at 7,240 lines (6,962 without the smoke module); U5 is at 1,023 of an
estimated 6,500–9,000 (was 6,000–9,000: the three type tables cost 200 lines each where 90
was assumed, because their keys are not value ids; the shells came in at the stateful rate).
**18–28k for L2 ⟶ L1** (was 17–27k). The L1 work that 9.6 asked for is done or was done in
Pancake; one new difference was found (9.6 item 8).

Fifth unit: the estimate below is unchanged (no L2 line was added); the L1 item `inferNS`
came in at 395 lines for the full grade against 600–1,000 estimated for both grades, and 9.6
adds 400–700 of L1 work that the estimate did not contain (one type column, the memo of
`check_lam`). U5 cannot start before 9.6 items 1–3 are settled, because each of them changes
which table entries exist, i.e. `TRel`.

**17–27k lines for L2 ⟶ L1** (was 18–30k; done: 6,161 with the smoke module, 5,883
without). U4e is at 1,651 of an estimated 3,000–4,500 with ι and the literal projections
left (1,700–2,450), so U4e lands at 3,350–4,100. Earlier text of this paragraph:
18–30k (done then: 4,356 without the smoke module). The
stateful rate is now measured (80–100 lines per function for table plumbing and control
flow), below the 110–150 assumed, and the 300–500 lines of L1 hooks are not needed
(decision 9). Not yet measured: functions that build values AND walk the environment (ι,
literals, the spine walk of inference), where the pure rate of 110–180 applies on top; and
the constant table (U4e), a one-time cost like `Store` (500–800). L1: `inferNS` 600–1,000 as
before. U9 and U10 as before.

### 9.4 Risks

1. **Tables steering control flow need equality, not inclusion** (section 4). Unchanged. The
   Pancake engine is still being edited; it must stay rule for rule equal to L1
   (PROOF-ARCH §9.0) or the difference must be one of section 6's refinements.
2. **Origins**: settled (decision 9). Residual risk: the Pancake engine is still edited;
   every NEW call of `evalw*` must be at a site where L1 hooks, and `evalw` at a site must
   write only origins of the list L1 appends there (`orgsOf` of the same node and frame).
   The codomain of the full walk (`13_tc.pk:403,432`) writes only when `full`; whether L1's
   hook there (PROOF-ARCH 20.1) fires in both grades was not re-checked: if it does, the
   trace policy absorbs the difference; it must fire at least in the full grade.
3. **PO-35**: decided (decision 7); the cost moved to L1 and is an estimate.
4. **`SPTEL` (item 5)** depends on an unchecked mask-inclusion fact at overflow.
5. **Injectivity of atoms** is assumed: the level store must be hash-consed without
   normalisation and `linst` must return the id of exactly `Level.subst`.
6. **Literals** are static in `Atoms`; `Nat` literal reduction creates literals (U4e). At
   nm-pancake eb8cb9e numerals above 2^32 are ids of DIGIT STRINGS in the front end's name
   store with no arithmetic in the engine (`docs/LAYOUT-CHANGES.md`): the literal contract
   is then "small results, or a failure", and `Atoms.Inj` for literals needs "no leading
   zeros" from the front end.
7. **`findIx` twin vs table**: `T_VT`'s slot holds 32 hash bits, `Tab64` holds the key in the
   slot: new table models (PLAN §1.4). `T_EV` is now L2 state as an association list:
   "`tab_get`/`tab_put` on `Tab64` = `assoc`/cons, never dropping inside a region" is a
   Pancake-side lemma of that model.
8. The trace policy makes the final statement existential in the policy
   (`∃ P, CRun (nmCoreS V P) …`); `nm_modelS` holds for every `P`, so nothing is lost, but
   the record driver's simulation (U7) must construct the trace across records (the clock
   is not reset by a flush: `st₀.Sub st` leaves `clk` free, and the driver keeps it).

### 9.5 Next piece

After the twenty-third unit: the data side of U8 is written except the list "Unproved part of
the interface" of 2.3. Next, in this order: (a) `V_LAMTY` (it changes `RepV.internG_ok`, so
before anything is built on `Rep`); (d) the pushed frame builders (`eval`'s β path needs
them); (b) the pair caches; then (c), (e), (f). (g) is independent (L1). Reification waits
for the lifting experiment. The paragraphs below are the plans before this unit.

After the twenty-second unit: **frames**. Add `fcanon` (`NoTrail` of every stored slot
list) to `State.WF` with its hypothesis in `internF_spec` and discharge it at the callers
(`Eval` `frFor`; `Beta`, `Iota`, `Env`, `Record`, `Subst` `clo_frame`, `SubstCov`,
`UnitLike`); then `RepF` (mask word, entries, far list through `T_FAR`, the memo cell) with
`fr_commit` against `internF` (the pattern of `RepV.internG_ok` with `fPack_inj`) and the
slot read by `fLookupW_pack`. Then the packed state record with the caches (`TabRep`), then
the reification of `eval`. The numbered list below is the plan before this unit.

After the twenty-first unit (`Rest` is deleted; L2a is complete):

1. **U8, L2b packing.** The design is section 2.3 (written; first lemmas in `L2/Pack`).
   Next: `Rep` for value rows, the pool and frames with `intern`, `mk_app`, `fr_commit`,
   `fr_lookup`; the machine `popcount` against `popBelow`; the table statement. The state as machine
   words (value rows of 32 bytes, node rows, frames as mask word, entries and far list with
   `popcount` addressing, spines in the pool, 32-bit id fields, open-addressing tables with
   their slot invariant), the refinement statement L2b ⟶ L2a (same control flow; a
   representation relation on states; which rows of 11.4 and which width facts of section 10
   it discharges: `T_TYO`, the second caches, `eval_n`, the scratch stacks, "an `ev` entry
   only at a strict head" as a field of `COK`). First proofs: row encode/decode round trips;
   a frame's slot list against mask, entries and far list with trimming (`trimGoI`).
2. The decisions of 11.4/11.5 that ι added (three rows), with the Pancake side.
3. Items 4 and 5 of the list below (the engine queries of the other record kinds as `Qry2`
   steps; `COK` additions), unchanged.


After the twentieth unit (`appV` and `projLit` are done; `Rest` is `iota` alone):

1. `Rest.iota`, in this order, each a committed piece with `Rest` shrinking to the parts
   not done: (i) the columns (9.3 (i)) and `iota2` over two parameters `prep` and `certs`
   (statement: `Rest.OK.iota` as it stands, with `prepareMajorS` and `iotaCertsS` replaced
   by `Sim` hypotheses); (ii) `certs`; (iii) `prep` (`peek_ctor`, `lit_to_ctor`, K, η).
   Compare first, per piece, the L1 text with `12_red.pk:436-720`; known before starting:
   `iota` tests `CARITY(rec) ≥ mi + 1` (L1: `peelPis (mI + 1)` of the type, `CtOK'.recr`),
   `RBODY == 0` declines (L1 has no such case: an ingest fact "every rule has a body"), the
   rule search is by constructor id (`RulesR.find`), `burn()` comes before the count tests
   (L1's `tk` after the lookup: the same), and the final `apply_all` is outside the step
   (`Sub.iota` returns the arguments left).
2. Then `Rest` is deleted and `nm_modelL2` is restated over the services, the ingest facts
   and the other-record-kinds step (its hypothesis `hP` disappears; nothing else changes).
3. Items 4 and 5 of the list below, unchanged.

After the nineteenth unit (items 1 and the `ioVal` half of 2 of the list below are done;
`Rest` has two fields, `vals` is one arm):

1. `ValArms.appV`: `infer_val_full_x` at a `V_APP` row (`13_tc.pk:701-731` at ab85d44).
   Order: (i) the walk over argument values: an argument is a value `a` with its type
   computation `dropOg infp a` (L1 `walkS … (args.map fun a => (a, dropOg infp a))`), so
   state `walkVal2`/`walkLam2` over an abstract argument (its type computation and its
   value, both available without `eval`) and instantiate at nodes (`ArgR`, as now) and at
   values; (ii) the origin: a `Sim` rule for `getOrg` (L1 `St.orgOf` against `VORG(v)` and
   the `T_EV` entry: `TRel.org`, `absOrg`), `orgThunk`'s test `eval e fr = some v` is the
   program's `tab_get(T_EV, o) == v`; then `infp` at the thunk is `infer(o)`, i.e. `infer2`
   at node and frame, which `valP`'s parameters do not include yet (the arm takes `infp2`
   on values: either intern the thunk row, a deviation, or give the arm the node walk);
   (iii) `og_of_subject` and `og_store` against the origin component of `TPR`.
2. `Rest.sub`: iota, `projLit`. Then `Rest` is deleted.
3. Items 4 and 5 of the list below, unchanged.

After the eighteenth unit (item 1(b) of the list below is done; `Rest` still has three
fields):

1. `Rest.guard`, the body: the three loops of `check_proj_guard` (`13_tc.pk:486-517` at
   ab85d44) against `openParamsM`, `guardRowsM`, `rowsOkS`, with `sim_formerSort` (`L2/Case3`)
   for the walk branch and `LvlCmp.never` for the stored-sort branch. Its statement is
   `Guard.OK` as it stands (the memo is outside it). Compare first: a row of an earlier field
   is kept where `NM1(NB(VA(ct)))`; `infer_val_p` is `infer_val_io` under `G_CHEAP`; a level
   service `lv_zero_where_zero` may be needed in `LvlCmp`.
2. `Rest.vals.ioVal`, then `valP` (one-at-a-time `tel_apply` with a deviation: decided).
3. `Rest.sub`: iota, `projLit`. Then `Rest` is deleted.
4. The other record kinds, what is left after `Run2.qry`: (a) the `xe_*` entries as flat
   text; (b) goodness of their inputs: `EngineS.whnf` needs `v.GoodAt env d`, `.inferN` needs
   `EvOk env d e fr` and a good value of the node, `.hasType` a good type value in addition;
   from `60_xo.pk` the node is the abstraction of an open term over ALL its free variables
   (no `N_FVAR` reaches the engine, `:1-15`), the frame holds `fresh(i, type)` with the type
   evaluated under the variables before it and `VVD(type) <= i` tested (`:467-491`), so
   scoping is the program's; RESOLUTION (every constant of the term is stored, at its level
   count) is not tested by `xe_whnf`, `xe_defeq`, `xe_ensure_sort` before they evaluate, and
   has to come from the caller: in con-leche's `checkDecl` every term handed to `whnf` /
   `isDefEq` / `ensureSort` was inferred before or is built from inferred terms and results
   (`Kernel/Checker.lean`, `Kernel/DeclCheck.lean`, `Kernel/Inductives/*`), so the fact is
   derivable per call site, but it is a per-call-site obligation of U10, not a general lemma;
   (c) staged tables: section 10.
5. U8 addition from the M4 comparison (section 10): `State.COK` gets "an `ev` entry exists
   only at a strict head" (60–100 lines; true of L2's `eval`, not stated).

After the seventeenth unit (`proj`, `ioProj` of item 1 below are done over the guard):

1. `Rest.guard`, L1 first. (a) DONE: `projGuardS`, stored-sort branch, is the program's
   (`gs := s.subst lps us`; `true` where `gs.isNeverZero`; else the rows with `gs`).
   (b) `T_GUARD`: key `(head value, field + 1)`; a hit skips everything. L1 has no table and
   `Sim` needs L1 to answer `true` again: add `guard : List (Val × Nat)` to `St` with the
   row invariant "`ProjGuardSem` for every `φ`" (stable, like `prf`), the L2 table in `Tabs`,
   the relation in `TRel`. (c) Then the three loops of `check_proj_guard` against
   `openParamsM`, `guardRowsM` (a row is kept where `NM1(NB(VA(ct)))`: compare with
   `guardRowsM` first), `rowsOkS` (`infer_val_p` is `infer_val_io` under `G_CHEAP`; L1 passes
   the cheap inference).
2. `Rest.vals.ioVal`, then `valP`: see the estimate in 9.3. `tel_apply` takes several
   binders at once (`eval_n`) where `walkIOS` takes one: either the one-at-a-time text with a
   deviation (as `infer_app` in `L2/Walk`), or the nested-trimming lemma.
3. `Rest.sub` and the other record kinds, as below.

After the sixteenth unit (items 1 and 2 of the list below are done, reader included):

1. `Rest.arms`: constant-table columns for projections and inductives (`CTBODIES` is in),
   the guard (`T_GUARD`), `infer_proj` at both grades (`proj`, `ioProj`); the value steps
   `valP` (memo at the value, `getOrg`/`orgThunk` through the `ev` entry, `inferStepS`;
   `sim_walkP` generalised to value arguments) and `ioVal`. First step: read L1's
   `projGuardS`/`guardRowsS`/`inferProjS` against `13_tc.pk` for reader differences of the
   kind `is_proof` had.
2. `Rest.sub`: iota (`peek_ctor`, `major_to_ctor` with K and structure η, `prepare_major`,
   the certificates, the fire) over the oracle, which is now closed; `projLit`
   (`byte_lit_data` over `litList2`).
3. The decision about the other record kinds, open again (section 10).

After the fifteenth unit (item 1 and `majorIsProof` of item 2 of the list below are done):

1. `Rest.isProof`: `readProof2` (`fast_class`) on rows, the memo `T_PX`
   (`getPrf`/`putPrf`), `isProofFilterS`, `isProofFullS` over `inferP2`/`inferIO2`/`whnf2` of
   the level; check deviation (b) of `major_is_proof` (section 8) against it.
2. `Rest.case3`: `case3Static` (new columns or node walks for `iotaNoCert`,
   `formerNeverZero`, `formerResSort`), `formerSortS` on `whnf2`, the zeroness of a level.
3. `Rest.arms`: constant-table columns for projections and inductives, the guard,
   `infer_proj` at both grades; `valP`, `ioVal`.
4. `Rest.sub`: iota, `projLit` (`byte_lit_data` over `litList2`).

After the fourteenth unit (items 6 and the `conv_u` guard are done; the order of the rest is
the coordinator's):

1. `CvRest`: `same` (`same_closure` and the origin congruence under the guard: `sipGuard` on
   `K` by the pattern of `sim_probe`; `slotsShape` on rows; `entriesEq`; `orgPair`), then
   `str`. (`seta` and `unit` are done.)
2. `Rest.isProof` (readers, `fast_class`), `case3`, `majorIsProof`.
3. `Rest.arms`: constant-table columns for projections and inductives, the guard,
   `infer_proj` at both grades; `valP`, `ioVal`.
4. `Rest.sub`: iota, `projLit`.
5. The decision about the other record kinds (section 10, last rows).

After the thirteenth unit (`nm_modelL2` is proved over `Rest.OK`; items 1, 2 and the
`ext_gate` part of 3 of the list below are done, U7 was taken AHEAD of the remaining arms so
that the top-level theorem exists):

1. `CvRest.seta`: `seta_rule` (`14_cv.pk:295-340` at 9d886ec) against `setaRuleS`: the
   inductive's columns (`CF_ETA`, kind, lps), `LvlCmp.eqs`, the projection rows of
   `etaProjVals`, `infer_proj`/`inferIO` of the other side.
2. `CvRest.unit`: `unit_like` and `unit_rule` (`:341-405`) against `unitLikeS`, `unitRuleS`.
3. `CvRest.same` (`sipGuard` on `K`: the pattern of `sim_probe`; `slotsShape` on rows;
   `entriesEq`; `orgPair`), `Rest.isProof` with the readers, `CvRest.str`, `case3`,
   `majorIsProof`.
4. `Rest.arms`: `valP`, `proj`, `ioVal`, `ioProj`.
5. `Rest.sub`: iota, `projLit`.
6. Retention across records in `Rec2` (start from related, non-empty tables).

Earlier list (twelfth unit). After the twelfth unit (`cv_lazy` is flat text with `lazyArm_ok`, over three rules):

1. `LzArms.app`: `convArgs2`, `spineT2` (per argument: `whnf2` of the type, `ensurePi2`,
   `is_proof`-skipping as `spineTS` has it, `cv2` at the domain, the codomain by `sim_piCod`),
   `headTy2` (`inferP2`, `inferIO2` at a projection head) against `appRuleS`; needs a `TVal`
   relation for the head's type (`.val t` or a λ-type), which `L2/Walk` has as `PT`.
2. `lamsRule2` (two `fresh2`, as `sim_convPi`) and `CvArms.OK.convU` against `convUStepS`.
3. `LzArms.more`: `ext_gate`/`extMore`, `seta_rule` (columns `CF_ETA`, the inductive's counts),
   `unit_rule`. Then make `LzArms` a function of the oracle and put `lazyArm` into `Parts.cva`.
4. `CvArms.OK.same` (`sipGuard` on `K`: the pattern of `sim_probe`; `slotsShape` on rows;
   `entriesEq`; `orgPair`), `Parts.isProof`, `LzArms.str`.
5. The arms of `Arms.OK`, `Sub.OK` (U4e-5, U4e-6), U7.

After the eleventh unit (conversion: the tables, `cv`, the knot and the tower are done; the
rules are three parameters):

1. Settle 9.7 items 1–7 first (each changes which table entries exist): item 2 (`unfold` in
   conversion with the `red` memo, `tick` and the origin hook) is an L1 change and blocks the
   δ phase; items 3, 4, 5 are small L1 changes; items 1, 6, 7 are Pancake edits unless
   measured otherwise.
2. `CvArms.OK.lazy`, split as the L1 text is: (a) the quick tests: identity, two sorts over a
   level-comparison service (`LvlCmp.eq` against `Level.isEquiv`, with `T_LVEQ` as a pure
   cache below L2a), two literals, with `cv_pi` and `lam_rule` (b) as rules over `cv2`/`cu2`
   (`fresh2`, `frMake`, `applyAll2` with one argument, `sim_evalP`); (c) the `Nat` rule
   (`LitOps.mkNat` for the predecessor) and the literal step: `K.probe` with the budget set
   and cleared as `probeS` does (`Tabs.burn`), `lit2` on a closed side; (d) the δ phase:
   `unf2`/`delta2` exist, `CRANK`/`CF_REGULAR` are new columns with `CtOK` rows against
   `hintRank`; (e) the stuck phase: `head_ok` (level lists: `lvs_eq`), `spineT` over
   `whnf2`, the head's type (`inferP2`, or `inferIO2` at a projection head), η, `ext_gate`
   (`CMI`, `CCNP`, `CCNF` are in `CEnt`), `seta_rule`, `unit_rule`.
3. `CvArms.OK.convU` (uses 2b's `lamsRule`), then `CvArms.OK.same` (`sipGuard` on `K`:
   push, run, restore on `ok` and on `out`; `entriesEq` over two frames' slots; `orgPair`
   with `sim_getOrg`).
4. `Parts.isProof` (readers: section 6 item 2), then the arms of `Arms.OK`, U4e-5, U4e-6, U7.

After the tenth unit (the knot is tied; the literal leaf, the `Leaf2` instance and the memo
shell around `nodeStep2` are done; of the cheap grade the node step is done):

1. `Arms.OK.proj` and `.ioProj`: first the columns (`CEnt` gets the projection entry of a
   structure: body node, level-parameter names, counts; and for an inductive the type node,
   `formerResSort`'s stored sort, `nparams + nIdx`), with their `CtOK` rows; then
   `former_sort_walk` (`formerSortS`), `check_proj_guard` (`projGuardS`), the guard rows
   (`guardRowsS`: twins of `openParamsM`/`guardRowsM` build values with `fresh`), `infer_proj`
   (`headArgs2` exists; the body under `fr_make_n`). One proof serves both grades up to the
   type of the subject (`T2` with a `valOfS`-style test against a value).
2. `Arms.OK.valP`: `sim_getOrg` (the origin column read as L1's `orgOf`: first entry of a
   value; `absOrg` is in `TRel`), `orgThunk` as "`VORG` set and its `T_EV` entry is the
   value" (`EvRow` gives `eval e fr = some v`; the converse direction needs the `ev` entry to
   be the ONLY way L2 says yes), then `inferStepS` at each row kind; the application value
   walk is `sim_walkP` with arguments that are values (`ArgR` generalised from "node under
   the walk's frame" to "a computation that simulates").
3. `Arms.OK.ioVal`: `inferIOStepS` (`walkIOS` is `walkVal2` without the check; `spine?`,
   `ioHead`, `redHead`, `redHead0`, `neutTag` as row tests).
4. U6 (`CvSim`), with the readers; U4e-5, U4e-6; U7 and `NM.L2.nm_modelL2`. The telescope
   mode last.

After the ninth unit (item 1 without the telescope mode, and item 3 without the memo
shell, of the list below are done):

1. `infer_proj` with the guard (the `hproj` parameter of `sim_nodeStep`); the literal leaf
   (`Leaf2.OK.lit`) and a `Leaf2` instance.
2. `inferNode2` = leaf cases + `nodeStep2` under `sim_memoTyf` (`InfNSim` at fuel `n + 1`
   from fuel `n`); decide 9.6 item 10 before the tables are compared across the knot.
3. The value walks, the cheap grade, the fuel knot over `Orc2`, the readers.
4. The telescope mode (section 6 item 5). U6, U4e-5, U4e-6, U7 as before.

After the eighth unit (items 1–3 of the list below and `check`/`check_lam`/`let` of item 4
are done):

1. The node step for an application: the `.val` arm of `walkPS` first (`ensurePi2`, the
   domain, `inf2` of the argument, `idChk2` over `checkT2`, the codomain under the argument's
   value; the argument is evaluated only when the codomain's mask has bit 0, `13_tc.pk:371`,
   so `frMake` needs a variant with an unused slot), then the `.lamTy` arm with `Pend2`
   (`substFr` for a λ-type result, `substm` + `substm_rcov` for a value; the root's body is a
   memo hit of `inf2`), then `og_of_subject`/`og_store` as the origin part of `tyf`, then the
   telescope mode as a refinement (section 6 item 5).
2. `infer_proj` with the guard; the literal type constants (`Leaf2.OK.lit`: `LitCfg` ids of
   `Nat`/`String`/`ByteArray` and the two table tests against `strTableOk`/`byteTableOk`).
3. `nodeStepS` on ids (dispatch on the node row to `inferPi2`/`inferLam2`/`inferLet2`/the
   walk, with `noOg`/`dropN`), inside `inferNode2`.
4. The value walks, the cheap grade, the fuel knot (`infer2`/`inferIO2`/`check2`) against
   L1's over `Orc2`. `sim_checkT` needs `0 < m` for the callees' fuel: the knot's fuel map
   must give `whnf` positive fuel wherever `check` runs (L1's `checkS 1` fails or returns at
   a `whnfTag` value only).
5. U6, U4e-5, U4e-6, U7 as before.

After the seventh unit (items 1 and 3a of the list below are done; `check_lam` is unblocked):

1. `substm_rcov` (coverage kept by `substm`: the closure cases re-intern a frame whose slots
   are substituted; `Covers` depends on which slots are bound only, so 60–100 lines), needed
   at the first use of `substm` under `K`.
2. `Leaf2` from a level service `succ`/`imax` and the literal type constants.
3. `inferPiS`/`inferLamS` on ids with `ensureSort2` (`fresh2`, `frMake`; coverage of the body
   under the variable from `RCov` of the closure's frame, `Covers` of a binder node).
4. `walkPS` with `Pend2`; `check`/`check_lam` (`whnfS_again` for the second reduction, the
   memo `chk`, `idChk`/`idConv` as id tests); `let`; `infer_proj` and the guard (`neverPi_abs`).
5. The value walks, the fuel knot over `Orc2`, the readers.


After the sixth unit, U5c in this order:

1. **Coverage as an invariant.** L1 evaluates where Pancake does not (the body of a binder
   under its variable, an argument the codomain does not mention: 9.6), as a `match eval …
   with | none => M.fail`. For the simulation those `eval`s must return: `eval_total` needs
   the frame to cover the node and the node to have no `fvar`. So every `Sim` statement
   about a node under a frame needs L1's `EvOk`-like precondition, and results must give it
   back: an `Inv` conjunct "every value row denotes a `Val.WF` value" (closures and thunks
   cover their nodes), kept by `eval` (L1 has `eval_good`), `mk_app`, `fresh`, `substm`,
   `fr_open`. Est. 300–500 lines; it is also what `core2`'s thunk cases silently assume.
2. `Leaf2` from a level service `succ`/`imax` (contract as `AtomOps`) and the literal type
   constants (`litType`: flags and `CtOK`).
3. `ensure_sort`, then `inferPiS`/`inferLamS` on ids (`fresh2`, `frMake`), which closes the
   first step and measures the rate for the rest.
4. `walkPS` with `Pend2` (`substm` on a `T2.lamTy`: `substVss` on the frame's slots; the
   entry-removal lemma of section 6 item 8), `og_of_subject`/`og_store` as `tyf`'s origin.
5. `check`/`check_lam` (needs 9.6 item 8 settled), `let`, `infer_proj` and the guard.
6. The value walks, the fuel knot over a conversion-oracle contract, the readers.

Earlier text:

After the fifth unit: (1) 9.6 items 1–3 (L1, or a Pancake edit where 9.6 says so); (2) the
cheap grade on nodes (9.6 item 4); (3) then U5 in this order: `tyf` as L2 state (`T_TYT` with
the full bit, the `ty` column, `T_TYO` for the origins) with its row in `TRel`; `nodeKey` on
ids (`frFor` then the row of the thunk/closure: needs `absF_inj`); `infer2` for the leaf
cases and binders; `infer_app` without the telescope mode, then the telescope mode as a
refinement (6 item 5); `check_lam`. U4e-5/U4e-6 (ι, literal projections) are independent of
this and can go in parallel. List after the fourth unit: (1) U4e-5, ι, over `Orc2` (section 7): first the recursor columns in
`CEnt`/`CtOK` (`CMI`, `CRP`, `CF_ISK`, rules with constructor id, field count, body node,
fire mode, pins; `CINDUCT`, `CCNP`, `CF_ETA`, never-zero data), then `peek_ctor`/
`is_ctor_app`/`lit_to_ctor`/`prepare_major`, then the two rescues, then the certificates,
then the fire (the rule body's frame is `frMake`-like: `fr_build`). (2) U4e-6. (3) L1
`inferNS` (decision 7). (4) The `Inv` conjunct of decision 12 (b). (5) The counter for
literal ids (decision 13) when a bignum implementation is chosen. Earlier list, kept for the
items not yet done:

U4e, in this order: (1) `L2/Env`: the constant table as state with its invariant against
`env` (kind, number of level parameters, value node and its root frame, the `VUNF` column as
a pure-function cache like `cval`), and the eval-totality lemma for stored values; (2)
`Steps.unf`, `Steps.delta` (`unfoldable`, `unfold`: `evalw` of the stored value under the
instance frame, `orgsDelta`) with `Steps.OK.unf/delta`; (3) the thunk part of `Steps.core`:
ζ (done: `zeta2_sim`, to be wired through `sim_hook`) and `force_appw` (`evalHeadArgs`, which is NOT `evalSp`: the head is evaluated,
not looked up; a new 150-line recursion with `orgsHA`); (4) projection head and
`reduce_proj_core`; (5) ι with the stored recursor data; (6) literals. Then L1 `inferNS`.
The Pancake packing facts β adds to section 10: `fr_open` and `fr_make_n` build the row
`frMake` interns (in particular `fr_make_n` fails with `E_INTERNAL` where a used binding is
`0`, and L2a does not fail there: L2 fails more often is allowed, the Pancake failing more
often than L2a is a refinement L2b must state as "fails or agrees").

### 9.6 L1 inference after `inferNS` against `nm-pancake/src/13_tc.pk` (8ed485f)

**Status after the seventh unit (Pancake at b2e5fc9; 4754b69 at the end, which changes
`03_big.pk` only).** Item 5: accepted as dead code for L2a (decision 15), and recorded in
section 10 as an OBLIGATION of the Pancake proof (unreachability of every `V_LAMTY` arm), not
as settled. Item 8: FIXED IN PANCAKE (`var lvl = VVD(wa);`, `13_tc.pk:317` at b2e5fc9, read;
`LAYOUT-CHANGES.md` records it); L1 is unchanged and L2 follows L1 (`lamLevel L W slots`).
Item 9: SETTLED. `whnfS_again` (`L2/Whnf`): on related states, L1's `whnfS` at fuel `> 0` of
a value whose id is a fixed point of the column `w` (`FixW`) returns it in the same state; at
any fuel if the value is `whnfTag`. `knot_simF` gives `FixW` for every result of `whnf2`. So
`check_lam` on ids calls `whnf` once and the L1 side's second call is removed by `Sim.stepS`.
The fuel side condition: `checkS` at fuel `n + 1` calls `checkLamS` with `wh` at fuel `n`; at
`n = 0` the first `whnfS 0` returns only `whnfTag` values or fails, so the lemma applies at
every fuel. Item 10: SETTLED, no difference. `neverPi_abs` (`L2/Ensure`): on a value of the
store `neverPi` is exactly "the row is not a `∀` row", because the two other cases where
`neverPi` is `false` (a thunk over a node that is neither an application nor a `let`; a spine
without arguments) are excluded by `RowOK`. So `sortOfS`/`piOfS`/`inferProjIOS`/`rowOkS`
reduce exactly when the tag is not `V_PI`, and at `V_PI` Pancake's `whnf` returns at its first
line and the rule then throws (`E_SORT`, or `E_PROJ` since a `∀` is no constant application),
where L1 fails without the call. `ensure_pi` returns a `V_PI` type without `whnf` on both
sides. `sim_ensureSort`, `sim_ensurePi` are proved; `infer_proj` and `rowOkS` use the same
lemma (U5). New:

11. **A memo column of `whnf_core`/`whnf` must not be overwritten with another id**
   (decision 17): requested Pancake edit, section 10.

**Status after the sixth unit (Pancake at 582ca39).** Item 1: FIXED IN PANCAKE (`VTYF`
column for the full grade, `VTY` for the cheap one, `T_TYT` full entries only, `T_TYI` for
the cheap node entries; read). Item 2: FIXED IN PANCAKE (`T_CHKM` read after the `whnf`,
before the `∀` test; `0` stored for a non-`∀` and for a failed domain comparison; read),
with one residue, item 8 below. Item 3: DONE in L1 (`idChk`, `idConv`; decision 16). Item 4:
DONE in L1 (`inferIONS`; decision 16). Item 5: no L1 function needed (decision 15). Items 6,
7: unchanged. New:

8. **The level of `check_lam`'s variable.** `lvl = max(VVD(a), VVD(w))` with `a` the type
   BEFORE `whnf` (`13_tc.pk:317-318` at 582ca39); L1's `checkS` reduces first and calls
   `checkLamS` with the reduced type `W`, so its variable is at `lamLevel L W slots =
   max(vd L, vd W, vds slots)`. `vd (whnf a) ≤ vd a` and the two differ when reduction drops
   the deepest variable; then the two machines type the body under different variables and
   write different `tyf`/`chk` entries. Fix in Pancake: `var lvl = VVD(wa);` (one line; the
   memo key is already `wa`), or in L1: pass the unreduced type's depth to `checkLamS`
   (`ChkRowS` is at every depth, so the proof change is small). Blocks `check_lam` in U5c.
9. `checkLamS` reduces its type again (`wh W` on the result of `whnfS`); Pancake does not.
   A no-op in L1 exactly when the result of `whnf` is a `whnfTag` value or has its own `w`
   entry: decision 12 (b), still open.
10. The cheap grade's F1/F2 repairs (PROOF-ARCH 18.1: `neverPi` before `whnf` in `piOfS`,
   `sortOfS`, `inferProjIOS`) against `ensure_pi`/`ensure_sort`/`infer_proj`
   (`13_tc.pk:3-22,505`), which reduce without that test: NOT compared in this unit.

Text of the fifth unit:

What the fifth unit did (L1, `NM/S`). `inferNS n e fr` is `infer(n, env, 1)` with `G_CHEAP`
clear: a bound variable and a constant are typed as values (`inferPS` of the looked-up resp.
evaluated value: `infer_val`); a sort and a literal directly, without a memo; every other
node through `tyf` at `nodeKey e fr`, the value `thunk e` over `trimFor e fr` (for a `λ`/`∀`
node the closure, which is the same key the value walk uses), the step under the trimmed
frame: binders and `let` type their sub-nodes under the frames the Pancake text builds
(`fresh (vds slots) dom`, `trimFor b (x :: slots)`), an application types its head NODE and
walks the argument NODES under the application's frame (`nodeArgs`: each argument is its
value with the computation `inferNS a fr`), a projection types the subject's node.
`inferPS` on a thunk or a closure IS `inferNS` on its node and frame (no memo of its own:
the Pancake column `ty` of such a value is a second cache of the same entry); on an
application value with a usable origin it is `inferNS` at the origin; `checkS`'s λ-rule and
the root body of the λ-type walk type the body as a node; the record driver types the
record's type and value as nodes (`nm_check`). The rules of `S/InferRules` were generalised
in place: their `inf` argument takes (node, frame, value) with the claim `InfEFnS` (the value
walk ignores the node, the node walk ignores the value), and the spine walk takes
`List (Val × M TVal)`. The pure `eval`s the rules perform where Pancake does not evaluate
(the body of a λ under its variable, argument values the codomain does not mention) stay in
L1: they have no effect on the state; L2 must show they return (`eval_total` from coverage of
the frame, an `Inv` conjunct U5 needs: "every frame id covers the nodes it is used with").
Fuel: a value typed through its node costs one more level; one fixture of `NM/Smoke` needed
oracle level 28 instead of 24, nothing else changed.

Differences that remain between L1 and the Pancake text, in the order they block U5:

1. **One type column for both grades.** `infer_val_io` returns `VTY(v)` whenever it is set,
   also when it was written by the full grade; `infer_val_full_x` types a value with tag
   below `V_LAM` BY `infer_val_io`, and at the end writes `VTY(v)` only if it is still `0`
   (`13_tc.pk:739-740`): after a cheap inference of `v`, the full grade keeps the CHEAP type
   value and sets `VF_FULL`, and returns it from then on. L1 has two tables (`tyio`, `tyf`)
   with two claims. To be decided: (a) L1 lemma "an io-grade type of a subject that has a
   full-grade type is a full-grade type" (then `tyf` may hold the io value; whether
   `InferIOAt` and `InferAt` combine that way was NOT checked), with `inferPS` reading
   `tyio` first and `inferIOS` reading `tyf`; or (b) the Pancake stores the full type in a
   second column. The same question for `T_TYT`: an entry written by the cheap grade
   (`full` bit clear) is OVERWRITTEN by the full grade (`tab_put` on a present key), a full
   entry is returned to the cheap grade (`13_tc.pk:553`).
2. **`check_lam` (`13_tc.pk:308-339`) against `checkS`/`checkLamS`.** Pancake: `whnf` of the
   type only if its tag is not `V_PI`; not a `∀` → `0`; domains compared (`d != d2` →
   `cv`) BEFORE the `T_CHKM` read; a failed domain comparison returns `0` without a memo
   write; then the memo; the recursive call on the body's λ-type is `check_lam` itself.
   L1: the memo `chk` encloses the domain comparison and stores `false` for a non-`∀` and
   for a failed comparison; `checkLamS` calls `wh` again on the already reduced type.
   Cheapest: edit Pancake (memo read before the domain comparison, store the `0`s); else
   `ChkRowS` becomes "if the domains convert at `d`, then the check holds at `d`"
   (est. 150–250 lines in `S/State`, `S/Infer`).
3. **`check_arg`'s identity test** (`ta == d` → accepted, `13_tc.pk:305`) and `check_lam`'s
   (`tb != cod`, `13_tc.pk:331`): L1 calls `O.conv`; equal if `conv` at identical values returns `true`
   without a table write (to be read off `convTS` when U6 starts).
4. **The cheap grade on nodes** (`infer(n, env, 0)`: `N_LAM` fails, `N_APP`/`N_LET` are
   typed through their value and stored with the `full` bit clear, `N_PI`/`N_PROJ` recurse
   at the cheap grade) is not in L1: `inferIOS` types values. Needed where the engine runs
   with `G_CHEAP` set (`is_proof_full`, `infer_val_p`, `pi_cod_og`, `check_lam` under the
   flag). Depends on item 1.
5. **A `V_LAMTY` VALUE in a type position** (`check_lam`: `ta == V_LAMTY → conv_pi`;
   `infer_val_io` and `infer_val_full_x` at `V_LAMTY`; `conv_lamty`): L1's λ-types are
   `TVal.lamTy`, never a `Val`. L2 needs the invariant "no `V_LAMTY` id reaches a `Val`
   position" for the branches L1 does not have, or L1 gets them.
6. Already listed as refinements (section 6): the telescope mode of `infer_app` (item 5),
   `va = 0` for an unused variable (item 8), the canonical-variable memo `VW(w)` of
   `pi_cod_og` at a λ-type (cheap grade only).
7. Hooks: L1 calls `rc` at every domain, codomain, `let` part (PROOF-ARCH 21.1); the Pancake
   node walk writes origins only at the codomain of the full walk (`pi_cod_og(w, x, 1)`,
   `evalw_n`). Under `Policy.trace` each L1 hook is one ghost snapshot in L2; nothing to do.

**Item 10: CLOSED by a Pancake edit (nm-pancake 9a05134, read).** `pi_cod_walk` always
stores `(l, x)` (`13_tc.pk:173-180`; `x == 0` is now `E_INTERNAL`) and `infer_app_step`
evaluates the argument whenever the function type is a `V_LAMTY` and `G_CHEAP` is clear
(`:372-374`), which is `walkLam2`/L1's `walkPS`. Measured cost there: +0.01 % to +0.05 %
instructions. At a `V_PI` the argument is still evaluated only when the codomain mentions
its variable (`walkVal2`). L2 kept the σ construction in one place (`walkLam2`); nothing
else depended on the decision. Text of the ninth unit:

**Item 10 (found in the ninth unit, nm-pancake 4992e90; OPEN at the time).** `pi_cod_walk`
(`13_tc.pk:176-180`) leaves the entry `(l, x)` out of σ' in two cases; L1's `walkPS` at a
λ-type always conses `(vds s0, a)`, and L2's `walkLam2` follows L1.
(i) `x == 0`: `infer_app_step` passes `0` when the λ's body does not mention its variable
(`:369-371`), and the argument is not evaluated. (ii) `len == 0 && x == xc0`: the argument IS
the root's canonical variable and no argument is pending. The substituted type is the same
in both (for (i): no value typed under the dummy-slot frame mentions level `l`, to be proved
as "the type of a node under `trimFor b (x :: s0)` with `b` not mentioning bvar 0 is
`Below l`" plus the entry-removal lemma of section 6 item 8; for (ii): `substVs [(l, fresh l
d)]` is the identity on values typed at depth `l + 1`). What differs is the stored origin's
σ (`T_TYO`), which later walks substitute again, and in (i) one `eval` (a `T_EV` row and its
values). Two ways: (a) Pancake edit: drop both omissions (evaluate the argument at a λ-type
always). Cost there: one `eval` and one longer σ per such step. (b) L1 change: `walkPS` omits the entry under the same two tests, with
`PendOk` for the shorter σ (the deep part: `PendInv` relates σ to the arguments consumed, so
an omitted entry needs the `Below` fact above inside `Val.substs_good`); est. 200–400 lines
in `NM/SubstVs`, `S/InferRules`. Not attempted. Until then `sim_walkLam` is a theorem about
a program that differs from the Pancake text in these two branches.

### 9.7 L1 conversion (`NM/S/Conv`, `S/ConvRules`, `S/ConvEta`, `S/ClosCongr`, `NM/Origin`, `S/Unit`, `S/Knot`) against `nm-pancake/src/14_cv.pk` (2484ab2)

**Status after the fourteenth unit (Pancake at b9eb9e2).** The difference found in the
thirteenth unit is closed on the L1 side: item 11 below. No item is open.

11. **`conv_u` checks the right type against the left only if they are not the same id**
   (`14_cv.pk:180`: `if ta != tb { … check_ty(VVD(b), tb, ta) … }`). DONE in L1: the first arm
   of `convUStepS` is `andThenS (idChk chk b Tb t) (cv a b (some t))`; `convUStepS_sound` by
   `idChk_fn` (reflexivity of conversion: `ChkSem.of_infer`). The second arm (a λ-type on the
   left, a value type on the right) has no test on either side: the two cannot be the same.
   L2: `idChk2` in `convUStep2`, `sim_idChk`. +5/−3 lines.

**Status after the thirteenth unit (Pancake at 9d886ec).** Items 1 and 7 (a), (b), (c) are
COMMITTED and were re-read at the commit: item 1 in 586f26b (no `G_CCHIT` in `src/` at
9d886ec but the comment at `10_store.pk:9`; `cv_main` stores a verdict of `same_closure` at the
query's type), item 7 in 9d886ec (`14_cv.pk:468-469` two literals of any kinds answer `0`;
`:471-476` the `Nat` rule without a test of `G_NATLIT`; `unit_rule` `:384-405` refuses a
`V_PI`/`V_LAMTY` head). No item of this list is open on the Pancake side. One new difference
was found and is recorded as a deviation (section 8, thirteenth unit, (b)): `conv_u` skips
`check_ty` when the two types are the same id.

**Status after the twelfth unit (Pancake at 2c63db0 plus an uncommitted working tree).**
Items 2, 3, 4, 5: DONE IN L1 (below, each item). Item 10 is new (found while proving
`sim_lamRule`) and DONE in L1. Item 6: FIXED IN PANCAKE at 2c63db0 (`conv`/`conv_ty` and the
new `check_ty_o` clear `G_CHEAP` for the call; `conv_u` and a non-projection head of
`app_rule` by `infer_val_full`; `check_lam`'s body by `infer(body, f2, 1)`; `G_CUFULL` gone;
read in the diff `2484ab2..2c63db0` of `12_red.pk`, `13_tc.pk`, `14_cv.pk`). Items 1 and 7
(a), (b), (c): the edits are in the Pancake WORKING TREE only (not committed at 2c63db0;
read there: no `G_CCHIT`, two literals of any kinds answer `0`, no `G_NATLIT` test at the
`Nat` rule, `unit_rule` refuses a `V_PI`/`V_LAMTY` head too); to be re-read at the commit that
carries them. Line numbers of `14_cv.pk` below are those of 2484ab2.

Read before any proof of U6, rule by rule. "Tables" = the difference changes which entries
exist, so `TRel` (equality) cannot hold across it and it must be settled before the rule is
proved. For each: the recommendation, and what the proofs of this unit assume (L2 follows L1
everywhere; where the recommendation is a Pancake edit, L2 is a theorem about the edited
program).

1. **`G_CCHIT`: a positive verdict found by `same_closure` is stored UNTYPED** (`14_cv.pk:57,
   59-60,69`: `ty = 0` before `pair_store`). L1 stores every `true` at the query's type
   (`putPos P a b A`). Tables: a later query of the pair at another type hits in the Pancake
   and recomputes in L1. Sound on both sides (`sameCS` proves `EqUAt`, which gives the untyped
   claim: `convS_sound` already weakens it by `.tc`). Recommendation: decide by measurement.
   Pancake edit: delete the three lines (two fewer globals in the probe handlers). L1 change:
   `convTS` stores `none` after a `true` of `sameCS` (30–50 lines in `S/Conv`: the post of
   `hmain` by cases on which rule answered; `cvShell`/`sim_cvShell` +10). ASSUMED HERE: the
   Pancake edit.
2. **`unfold` inside `cv_lazy` is the machine's δ step; L1's `unfoldS` is not.** `unfold`
   (`12_red.pk:133-154`) reads `VRED(v)` and returns it, else `burn()`, the `VUNF` body or
   `evalw` of the stored value (origins), `reapply`, and WRITES `VRED(v)`. L1's `unfoldS`
   (`S/ConvRules`) is `deltaStep`, `applyAllS`, `whnfCoreS`: no `red` memo, no `tick`, no
   `putOrgs (orgsDelta …)`. Tables: `red` (entries the Pancake writes in conversion and L1
   does not; a later `whnfS` of that value then ticks in L1 and not in the Pancake), the
   budget (a probe that contains a δ step of conversion runs out in the Pancake and not in
   L1), `org`. PROOF-ARCH 18.8 says "L1 follows the prototype wherever it burns"; here it
   does not. Recommendation: L1 change (the Pancake side is the performance-relevant one):
   `unfoldS` takes the machine's δ step, the text `whnfS` has inline (`memo (getRed v)
   (putRed P v) (tick >>= fun _ => putOrgs P (orgsDelta env v) >>= fun _ => applyAllS n body
   args)`), with `RedRowS` as in `machineS_sound`; est. 80–150 lines in `S/Whnf`,
   `S/ConvRules`, `S/Conv`. DONE (twelfth unit, 7edfbee): `unfoldMS P O env n` in `S/Whnf`
   with `unfoldMS_sound` (a `RedFnS`); `unfoldS unf wc v = unf v >>= wc`; `deltaPhaseS`,
   `lazyStepS` take `unf`; `lazyS` passes `unfoldMS … n`. 75 lines.
3. **`conv_u` returns `1` at identical ids** (`14_cv.pk:170`); L1's `convUStepS` infers both
   sides first. Tables: `tyf` entries of the common value. Reachable (the recursive call on
   two bodies; the entries of `same_closure` are filtered by `p != q`, the other callers come
   from `cv_lazy` after its identity test). Recommendation: L1 change, `if a = b then pure
   true` in front (reflexivity of `DefEqSemU`; est. 10–20 lines). DONE (`convUStepS`,
   `DefEq.refl_soundU`; 6 lines).
4. **`same_closure` compares the frames' shapes before the entries** (`14_cv.pk:100-102`: the
   instance, the mask word, and the word that holds the far list and the entry count must be
   equal; the loop then runs over the 63 direct entries only). L1's `entriesEqS` walks both
   slot lists pairwise: (i) at a pair with exactly one `dummy` it answers `false` AFTER
   having typed and compared the pairs before it; (ii) slots beyond 63 are compared pairwise
   where the Pancake requires the two far lists to be the same id. Tables: `tyf`, `prf`,
   pair caches of the entries. (i) does not arise if a closure's frame is exactly trimmed
   for its node (same node ⇒ same mask), which is true of every frame `eval` and `substm`
   build but is NOT an L2 invariant (`RCov` is coverage only). Recommendation: L1 change,
   `sameClosS` declines unless the two slot lists have the same `dummy` pattern and the same
   tail from index 63 on (a rule that declines more: one more `if`, est. 15–25 lines in
   `S/ClosCongr`; `orgPair`'s thunks inherit it). Alternative: Pancake walks the far lists
   (and L2 gets the invariant "exactly trimmed", est. 150–250). DONE: `slotsShape s s'`
   (the two `isDummy` patterns are equal and `s.drop 63 = s'.drop 63`) is a third conjunct of
   `sameClosS`'s test (`S/ClosCongr`; 8 lines). That the Pancake's test of the mask word and
   of the far word IS `slotsShape` of the two rows is section 10.
5. **`one_sided` at a string literal** returns the constructor form as built
   (`str_lit_of_list`, `14_cv.pk:431`); L1's `oneSidedS` applies `wcf` (`whnfCoreS … false`)
   to it. The form is an application of `String.ofList`, which `whnf_core` does not move, so
   the values agree; L1 writes a `wcc` entry for it. Recommendation: L1 change (drop the
   `wcf`, est. 5–10 lines) or the one-line Pancake edit `whnf_core_full(str_lit_of_list(…))`.
   DONE in L1 (`oneSidedS`: `pure (some r)`; 3 lines).
6. **The grade flags.** `conv_u` types its operands by `infer_val` unless `G_CUFULL`
   (`14_cv.pk:172-173`), `app_rule` types a non-projection head by `infer_val` (`:220`), and
   `check_lam` types the λ's body at the cheap grade under the flag (`13_tc.pk:329`):
   `infer_val` is `infer_val_io` when `G_CHEAP` is set. L1's conversion and check are at the
   FULL grade always (`inferS`, `checkS`; `headTyS` is cheap at a projection head only). The
   flag is set while `cv` runs whenever a cheap inference reduces a type and ι asks for a
   certificate (`infer_val_io → whnf → iota → conv`/`check`). This is more than a table
   difference: the cheap grade at `conv_u` and at the body of `check_lam` are the rules
   PROOF-ARCH 18.7 lists as NOT provable (`IO_VAL` at `conv_u`, `IO_BODY`), so there the
   Pancake runs a rule L1 does not have. Recommendation: Pancake edit: the oracle entries of
   ι (`conv`, `check`) clear `G_CHEAP` and restore it at return; then `G_CUFULL` is always
   implied and can go. Cost unknown (to be measured). ASSUMED HERE: the edit (the flat
   conversion of a level calls `inferP2`, never `inferIO2`, except at a projection head,
   `seta_rule` and the unit pre-test).
7. **Tag tests** (one-line Pancake edits; no reachable difference was exhibited for (b),
   (c)). (a) Two literals of different kinds (`V_NAT`/`V_BIG` against `V_STR`/`V_BYTES`,
   `V_STR` against `V_BYTES`): L1 answers `false` in the quick tests (`.lit _, .lit _`), the
   Pancake goes on to the stuck phase, whose last rule reduces the type (`unit_rule`):
   `w` entries. Edit: `if both tags are in V_NAT..V_BYTES { return 0; }` at `:461-464`.
   (b) The `Nat` rule is under `G_NATLIT` (`:465`); L1's `natRuleS` has no flag. Edit: drop
   the test (L1's rule is proved without it). (c) `unit_rule`'s neutrality test (`:381-384`)
   refuses an application with a `V_LAM`/`V_THUNK` head; L1's `neutTag` accepts only a
   constant, variable, projection, sort or literal head (`ioHead`): they differ at a `∀`
   head. Edit: test the head tag as `ioHead` does.
8. **The literal gate of the probe**: `ISLIT` is `V_NAT`/`V_BIG` (`:452,473,476`); L1's
   `natProbeS` opened at any literal. DONE in L1 (`.lit (.natVal _)`).
9. **The literal step is `reduce_nat`, which has the byte-array cases** (`12_red.pk:227-`);
   L1's `natProbeS` called `reduceNatS`. DONE in L1 (`reduceLitS`, as `whnfS` has it).
10. **The variable of `lam_rule`** (twelfth unit). `fresh(l, d)` (`10_store.pk:420-424` at
   2c63db0) interns the variable at `max l (VVD d)`; L1's `extRuleS` had `fresh (extLevel a b
   T) dom`. The two are the same value whenever the domain is below the level (`extLevel`
   takes the type's depth, and the domain of a `∀` is not deeper than the `∀`), which L1
   proves from `GoodAt` but L2's `VR` does not carry. DONE in L1: the text is `fresh (max
   (extLevel a b T) dom.vd) dom` and `extRuleS_sound` rewrites the `max` away
   (`Val.Below.vd_le`; 5 lines). `convPiS` already had the `max` of the two depths, and its
   flat text adds the domain's depth, shown equal by `VR.vd` and `absV_le'`.

Refinements and deviations (same table entries; a lemma or an unreachability argument is
needed, no rule changes): (a) the telescope mode of `app_rule` (`:225-273`) is section 6
item 5 for conversion's spine walk (`spineTS`), with the same nested-trimming lemma;
(b) `unit_like` evaluates the constructor's type and takes `np` codomains by `pi_cod`
(`:357-365`), L1 peels `np` binders of the type NODE and evaluates the body under the
parameters (`unitShapeM`): the same value under the lemma of (a); (c) `app_rule` guards `cv`
and `pi_dom` by `p != q` and evaluates the codomain only if an argument follows; L1 calls
`cv` (which returns at identity) and has the pure `eval`s with their hooks (ghost
snapshots); (d) `apply` (`11_eval.pk:301-309`) is `applyAllS` at one argument; (e) `pi_dom`
memoises the domain in the `VWCC` cell of the `∀` row (section 10); (f) `lv_eq`/`lvs_eq`
with `T_LVEQ`: a service; (g) `seta_with` takes the counts from the inductive's table, L1
the first test from the constructor's (`cnP + cnF`): equal under a `CtOK` row to be added;
(h) `is_proof` at `cv_main` is the oracle's in L1 (decision 20); (i) section 8, eleventh
unit.

Compared and found equal (reading; each becomes a theorem with its rule): `cv`'s order
(identity, `pos`, `neg`, main, store; nothing stored at an error or a probe exit), the two
hit functions and the cases of `pair_store` (decision 21), `cv_main` (congruence, tag test,
`is_proof` of the LEFT side only, `whnf_core` left then right), `cv_pi`/`convPiS` (domains,
the variable at `max` of the two depths with the RIGHT domain, codomains), `lam_rule`/
`extRuleS` (`whnf` of the type, `E_FN` where L1 fails, `extLevel`, apply left then right),
`conv_u`'s three cases with `check_ty`/`check_lam`/`lamsRuleS`, `head_ok`/`headOkS`,
`app_rule`'s order (lengths, heads, then the head's type), the `Nat` rule's four shapes, the
order of the literal step (left, then right; closed outright, open under budget 32), the δ
phase (ranks, `one_sided` before `unfold`, the same-head attempt outright at a regular
constant and under budget 32 otherwise, then both unfolded left first), the stuck phase
(`head_ok` at two constants or two projections, `whnf_core_full` of both and a restart
through `cv`, `app_rule`, η by tags, `ext_gate` with the second reduction of the type inside
`lam_rule`, `seta_rule` both ways, `unit_rule`), `seta_rule` (constructor arity, `V_LAM`,
the cheap type, `neverPi` as the tag test, `whnf`, the table tests, parameters then
projections), `unit_rule`/`unit_like`/`is_prop_type_full` (the pre-test at the cheap grade,
fuel 64, the field loop), `same_closure` (tags, node, the origin tests with `T_EV` and the
depth test, the guard key `(a, b)` and its restore at return and in the probe handlers, per
entry: full types of both, `is_proof` of both, else `conv_u`), `is_proof_full` (memo, the
cheap filter, the full rows) against `isProofS`.

## 10. Facts the Pancake program must satisfy that L2 assumes and nobody has checked against the source

"Read" = compared with the source text by eye; none is a proof. Rows without a commit id
were read at nm-pancake 223c59b/77a948f (first two units) and not re-read; line numbers of
the third unit are at eb8cb9e. `docs/LAYOUT-CHANGES.md` of nm-pancake (untracked there at the
time of reading, describes eb8cb9e against 223c59b) was read at the end of the third unit:
it changes nothing L2a models (rows written whole; `CVB` validity by generation stamp
instead of clearing, which is the same "emptied when value ids die"; big numerals, see 9.4
risk 6); the scratch and origin-memo areas it lists (`T_TYO`, `LSRB`, `LSPB`, `LSQB`,
`SIPB`) belong to U5/U6.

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
| the `org` column is written only by the `//W` lines, only when it is `0`, only for a `V_APP` value, with the key `(trimmed frame, node)` of the `ev` entry just put or just hit | `orgW`, `Fr`, `EvRow` | read at eb8cb9e (`11_eval.pkt:67,76`) |
| `evalw`/`evalw_c`/`force_appw`/`evalw_n` are called only from β, ζ, thunk force, δ (empty `VUNF`), codomain of the full walk | decision 9; `Sim` of each such site uses `K.hook` | read at eb8cb9e (`11_eval.pk:296,306`, `12_red.pk:44,47,143`, `13_tc.pk:119,403,432`) |
| `fresh(vd, ty)` interns `V_VAR` at level `max(vd, VVD(ty))` | `fresh2` | read at 1c8cc58 (`10_store.pk:412-416`) |
| `whnf_core_run`/`whnf` leave in `VWCC`/`VW` the entries L2's recursion writes (section 8); `VRED` is read after `unfoldable` and written once after `apply_all`; `burn` is called once per δ, before `unfold` | `memo2`, `whnfCore2`, `whnf2`, `tick2` | read at 1c8cc58 (`12_red.pk:13-117`), order of writes NOT matched |
| the level services never merge or rename level, level-list, instance ids | `AtomOps.KeepsInj` | not checked |
| `force_app` at a strict head: `apply_all` reduces to `mk_app` | `eval` calls `mkApp2` | not checked (needs `apply_all`'s first case) |
| `region_reset` empties `T_EV`, `LCB`, `CVB`, the `org` column and every table of section 4 together with the stores | flush = empty state | not checked beyond the call site |
| the `vd` column of a row is the recurrence of `vdOf_row`; of a frame, the maximum over entries and far list | `vdOf`, `fvdOf` | read for `intern`, `mk_app`; frames (`fr_commit`, `far_cons`) not |
| `substm`: `lmin` is the least level of the pairs; the first pair of a level wins; values with tag below `V_LAM` other than `VAR` are returned; a far cell with `vd ≤ lmin` is kept | `substGo`, `look`, `subst_fix` | read (`13_tc.pk:35-110`) |
| `substm`'s closure case re-interns the frame with the SAME mask word | `internF ⟨fr.inst, xs⟩` with the same zero pattern | read; relies on "a substituted value is never id `0`" (proved: `GoSim`) |
| `T_SUB` entries of an earlier generation are never read | memo starts empty | read (`G_SUBGEN` in the key) |
| `fr_for`, `fr_open`, `fr_make_n`, `fr_make_c` (with `FRCB`) return the id of the row `⟨inst if NF_LP else 0, trimGoI mask 0 (pend.reverse ++ slots)⟩`, or fail | `frFor`, `frMake` | `fr_for`: PROVED on the packed rows (`frForP_ok`, twenty-third unit; shortcut `trim_own`); a hit of `FRCB`: `frc_hit`; `fr_open`, `fr_make_n` and the cache write: not proved (2.3 (d)); `fr_make_n` read |
| `apply_all`'s inner loop opens `j` binders exactly when `betaTarget2` says so (nested `N_LAM` bodies up to the number of arguments left; `j = 1` when the body reached has `OVF`) | `betaTarget2`, `betaStep2` | read (`11_eval.pk:97-111`) |
| `unfoldable`: head `V_CONST`, `CKIND == K_DEFN`, `CNLPS(c) == LLLEN(VB(h))`; `unfold`: the same test, `VRED`, `burn`, then `VUNF(h)`, else `evalw(CVAL(c), fr_root(inst_mk(CLPS(c), VB(h))))` stored in `VUNF(h)`, then `reapply` | `unf2`, `delta2`, the knot's order | read at eb8cb9e (`12_red.pk:119-147`) |
| `inst_mk(lps, us)` returns `0` for `lps == 0` and otherwise the id of the pair, the same id for the same pair | `InstOps.OK` (`Inst.mk'`), `Atoms.Inj.inst` | read at eb8cb9e (`02_lvl.pk:321-332`); that the instance DENOTES `⟨names of lps, levels of us⟩` is the level store's (U9) |
| `fr_root(inst)` is the frame with that instance and no slot | `rootFrame` | call read (`10_store.pk:126`), `fr_commit` not |
| `core_step`: at a thunk `N_APP` → `force_appw`, else ζ with `evalw`, `fr_open`, `evalw`; at `V_APP` by the head's tag: `V_CONST` → `iota` only if `CKIND == K_REC`; `V_LAM`/`V_THUNK` → `reapply(h, cur)`; `V_PROJ` → `whnf_core(h)`, `reapply` if changed; at `V_PROJ`: `whnf_core` of the subject, `reduce_proj_core(VA, VHEAD, c)` | `core2` | read at eb8cb9e (`12_red.pk:38-66`) |
| a thunk's node is `N_APP` or `N_LET`; `core_step` is called on `V_THUNK`/`V_APP`/`V_PROJ` only | `core2` fails elsewhere; since the seventh unit ALSO `RowOK` of a thunk row (`NRec.isAL`), proved for L2's `eval` and `substm`, used by `neverPi_abs` | callers read (`12_red.pk:24-28`: the tag test `<+ V_APP` precedes); thunk creation (`11_eval.pkt:79,83`) read in part, the `N_PROJ` case of `eval_c` not |
| `force_app`: head evaluated first, then the arguments left to right, all under the thunk's frame, by the copy it is in | `evalHA` | read at eb8cb9e (`11_eval.pkt:108-121`) |
| `reduce_proj_core`: literal tags first; head `V_CONST`; `CF_TBL`; `VA(h) == CTCTOR(s)`; `i < CTNF`; `nargs == CTNP + CTNF`; `LLLEN(VB(h)) == LLLEN(CTLPS(s))`; `CKIND(tc) == K_CTOR`; `CARITY(tc) >= nargs`; result = argument `np + i` | `projRow`, `projCtor2_spec` | read at eb8cb9e (`12_red.pk:343-371`) |
| `CARITY(c)` of a constructor = number of leading `∀` of its stored type (`Expr.peelPis n ty` is `some` iff `n ≤ CARITY`); `CF_TBL` and the `CT*` fields = `env.findTable?` of the name; `CKIND` = kind of the stored constant, `K_NONE` for an id that is no constant | `CtOK.ctor`, `.tbl`, `.kind` | not checked (front end, `50_fe_3rec.pk`) |
| `reduce_nat`: at most 2 arguments, head constant with level list `0`; `Nat.succ`: flag, `whnf`, `nat_arg`, `mk_small(x + 1)`; binary: the 14 ids of `G_P_OPS` are the names of `natBinOpNames`; flag; `whnf` and `nat_arg` of the first operand BEFORE the `whnf` of the second; a `Bool` result is `mk_const(G_P_BOOL_*, 0)` | `natRed2`, `natRes2` | read at eb8cb9e (`12_red.pk:164-257`); the cell contents not checked |
| (was a MISMATCH at eb8cb9e; per `LAYOUT-CHANGES.md` at 582ca39 the flag is now tested before any operand is reduced; `12_red.pk` not re-read) the byte cases test `G_BYTELIT` AFTER `whnf` of the operand(s) (`12_red.pk:197-202`: `ByteArray.size`; `212-219`: get-as-`Nat`); L1 (`reduceByteS`) and L2 test the flag first and do not reduce when it is off | `byteRed2` | read at eb8cb9e. In an environment with `ByteArray.size` stored and `byteLitStored` false, Pancake writes `w`/`wcc` entries L1 does not. Fix on either side: move the test in Pancake before `whnf` (two lines), or reduce first in L1/L2 |
| `G_NATLIT` set ⇒ a `Bool` constructor the engine returns from `Nat.beq`/`Nat.ble` is a stored constant | `natRes2` returns "not applicable" when `CKIND` of the id is `K_NONE` (as L1's `natResult`) | per `LAYOUT-CHANGES.md` at 582ca39 the rule now declines unless both constants are stored, BEFORE any operand is reduced; L2's `natRes2` tests after the operands: order to be compared when `12_red.pk` is re-read |
| a `Nat` literal row is `V_NAT` (value below `2^32`) or `V_BIG`; `mk_small` throws above; each u64 routine of `reduce_nat` computes `natOpResult` or throws | `LitOps.OK` for `mk_small`; decision 13 | read at eb8cb9e (`12_red.pk:148-163`, `222-255`); the routines not proved |
| `nat_arg`: a `V_CONST` operand is `0` iff its id is `G_P_NAT_ZERO` and its level list is `0` | `rawNat2` | read at eb8cb9e (`12_red.pk:149-155`) |
| the `whnf` loop after `reduce_nat`: a literal result ends the loop, any other result is the next `cur` | `whnf2` calls `whnf2` on the result (a literal returns at once) | read at eb8cb9e (`12_red.pk:93-104`) |
| `VWCC`/`VW` values are fixed points of the column (decision 12 (b)) | Pancake proof of the two loops (the re-write `wcc[m] = m` after a hit is then a no-op) | PROVED in L2 (seventh unit): `Inv.fixC`, `Inv.fixW`, `knot_simF`, under the next row |
| **Pancake edit REQUESTED (decision 17)**: a write of `VWCC(k)` / `VW(k)` (the self-write and the path loop of `whnf_core_run`, `12_red.pk:31-35`; of `whnf`, `12_red.pk:114-116`, at b2e5fc9) finds the cell `0` or already holding the value written; otherwise `throw Err E_INTERNAL`. Without the test the program OVERWRITES, L1 hides the old entry, and the fixed points of the row above are not an invariant | `putWcc2`, `putW2` fail on a key that holds another id; `State.Le.wcc`, `.w` | not in the source at 4754b69; whether an overwrite with another id is reachable was not determined (it needs a nested run, through ι's oracle calls or a budgeted probe, to finish the same key with another result) |
| `whnf` returns its argument at its first line, without a write, when the tag is below `V_APP` and not `V_CONST` (`12_red.pk:88`) | `ensureSort2`/`ensurePi2` test the `∀` row first and fail where `13_tc.pk:5,10` call `whnf` and then throw | read at b2e5fc9 |
| `ensure_sort`: tag `V_SORT` → `VA`; else `whnf`, tag test, `E_SORT`. `ensure_pi`: tag `V_PI` → the value; else `whnf` and the tag test | `sim_ensureSort`, `sim_ensurePi` | read at b2e5fc9 (`13_tc.pk:3-22`) |
| `infer(n, env, 1)`: `N_BVAR` → `infer_val(fr_lookup)`; `N_SORT` → `intern(V_SORT, succ(linst))` without a memo; `N_CONST` → `infer_val(eval)`; literals → the type constant under the flag; else `T_TYT` at `(fr_for(env, n), n)`, the step, `tab_put` with the grade bit | `inferNodeS`, `nodeKey` | read at 8ed485f (`13_tc.pk:528-617`) |
| `infer_app`: the head is the innermost non-application node, typed by `infer(h, f, full)`; arguments in order, each `infer(a, f, 1)` then `pi_dom`, `check_arg`, the codomain; the walk's origin starts from `og_of_subject` only for a `N_BVAR` head with a λ-type and is stored at the node's key | `nodeArgs`, `nodeStepS`, `walkPS` | read at 8ed485f (`13_tc.pk:361-440`); the telescope mode is section 6 item 5 |
| `N_LAM`, `N_PI`, `N_LET`: sub-nodes typed under `f` resp. `fr_open(b, f, fresh(FVD(f), d))` resp. `fr_open(c, f, eval(v, f))`; `let`: declared type first, then the value | `inferLamS`, `inferPiS`, `inferLetS` with the node walk | read at 8ed485f (`13_tc.pk:565-610`) |
| `infer_val_full_x`: `V_THUNK`/`V_PI`/`V_LAM` → `infer(VA, VB, 1)`; `V_APP` with `VORG` whose `T_EV` entry is the value → `infer` at the origin | `inferPS` | read at 8ed485f (`13_tc.pk:693-742`) |
| `nm_check`: `infer(ty, root, 1)`, `ensure_sort`, the `Prop` test for a theorem, `eval(ty)`, `infer(vl, root, 1)`, `check_lam` or `cv` | `engineRecordS` | read at 8ed485f (`14_cv.pk:534-550`); L1 evaluates the value before typing it (pure) |
| the `ty` column and `VF_FULL` of a thunk or closure value hold what `T_TYT` holds at `(VB, VA)` | `inferPS` has no memo of its own at such a value | not checked (9.6) |
| field widths: `nargs ≤ 65535`, value ids below `2^27`, frame ids, node ids in 32 bits | `Err.cap` in `mkApp2`, `vCap`, `fCap` | caps modelled for `nargs` and the two stores only |
| numerals above `2^32` are computed by `src/03_big.pk` (582ca39) instead of `E_DEFER` | `LitOps.OK` is then case (ii) of decision 13: `mkNat` allocates, `Atoms.Ext.lit` needs the counter | not read; `LAYOUT-CHANGES.md` states the invariants (canonical limbs, hash-consed rows) |
| **Pancake edit requested by 9.6 item 1, made at 582ca39**: `infer_val_full_x` reads and writes `VTYF` only; `infer_val_io` reads and writes `VTY` only; atoms are typed by `infer_atom` without a memo read; `infer(n, env, 1)` reads and writes `T_TYT`, `infer(n, env, 0)` reads and writes `T_TYI` | `Tabs.tyf`, `Tabs.tyio` as two tables (decision 14) | read at 582ca39 (`13_tc.pk:552-566,618,644-651,699-743`); the `VTYF` column's reset with the region not checked |
| **Pancake edit requested by 9.6 item 2, made at 582ca39**: `check_lam` reads `T_CHKM` at `(w, whnf a)` before the `∀` test and stores the verdict `0` for a non-`∀` and for a failed domain comparison | `checkS`'s memo encloses `checkLamS` | read at 582ca39 (`13_tc.pk:308-341`). the variable's level (9.6 item 8) is FIXED at b2e5fc9: `var lvl = VVD(wa);` (`13_tc.pk:317`, read) |
| `check_arg`: `ta == d` accepts; `check_lam`: `d != d2` guards `cv`, `tb != cod` guards the recursive check; `cv` returns `1` at identical ids before any table access | `idChk`, `idConv` in L1 (decision 16) | read at 582ca39 (`13_tc.pk:305,325,333`, `14_cv.pk:52`) |
| `infer(n, env, 0)`: `N_LAM` throws; `N_APP`/`N_LET`: `eval(n, fr_for(env, n))`, `infer_val_io`, a `T_TYI` put; `N_PI`/`N_PROJ` recurse at the cheap grade; `infer_val_io` at `V_PI` is `infer(VA, VB, 0)` | `inferIONS`, `inferIONode2` | read at 582ca39 (`13_tc.pk:557-566,579-591,608-613,675`) |
| `full == 0` in `infer` exactly when `G_CHEAP` is set (so `infer_val` inside the cheap walk is `infer_val_io`) | `inferIONodeS` types a variable and a constant by `inferIOS` | read: every `infer(…, 0)` call is under `ch`/`G_CHEAP` (`13_tc.pk:133,139,330`) or inside `infer_val_io`; that `infer_val_io` at `V_PI` runs only with the flag set was traced through its callers, not proved |
| **OBLIGATION of the Pancake proof (decision 15; not settled)**: no `V_LAMTY` id is ever passed where a value is expected, i.e. the `V_LAMTY` arms of `check_lam`, `cv_main`, `infer_val_io`, `infer_val_full_x`, `unit_like`, `former_sort_walk`, ι and the second accepted tag of `ensure_pi`/`ensure_pi_slow` (`13_tc.pk:12,19`) are unreachable | L2a has no `V_LAMTY` row and none of these arms; if one is reachable, L2 and L1 lack a rule the program has | traced by reading at 582ca39, NOT a proof; to be proved as an invariant of the Pancake state (a λ-type lives only in `T2`-typed positions: the `tyf` values, the `chk` key, the walk's current type) |
| the second caches of the type memos (`VTYF`/`VTY` of a thunk or closure value against the table entry at its node key; `T_TYI` of an application or `let` node against `VTY` of its value) hold the first cache's type | section 8 | not checked |
| **Pancake edit of decision 17, made at 33602af**: a write of `VWCC(k)` / `VW(k)` stores only into an empty cell, leaves a cell holding the same id, and stops with `E_MEMO` on a different id | `putWcc2`, `putW2` fail on a key that holds another id | read at 5308d14 (`12_red.pk:33-36,117-119`, `00_defs.pk:290`); `E_MEMO` is an abnormal stop (exit 3), a failure about which L2 claims nothing |
| `lv_mk(tag, a, b)` returns the id of exactly the level `succ a` / `imax a b` (no normalisation), hash-consed | `LvlOps.OK` (`succ`, `imax`, `succInj`, `imaxInj`) | read at 4a4c992 (`02_lvl.pk:5-24`); unchanged at 5308d14 |
| `N_SORT`: `lv_mk(L_SUCC, linst(ld32 q, FINST(env)), 0)` then `intern(V_SORT, …)`; `N_PI`: `infer` of the domain, `ensure_sort`, `eval` of the domain, `fresh(FVD(f), d)`, `fr_open`, `infer` of the body, `ensure_sort`, `lv_mk(L_IMAX, u1, u2)`; `N_LAM`: the same without the second `ensure_sort`, result the `V_LAMTY` of `(n, f)` | `sortTy2`, `inferPi2`, `inferLam2` | read at 4a4c992 (`13_tc.pk:537-541,566-586`); unchanged at 5308d14 |
| `N_LET`: `infer(tn)`, `ensure_sort`, `infer(vn)`, `eval(tn)`, `check_lam` or `cv` (no id test before it: `cv` returns `1` at identical ids, `14_cv.pk:52`), `E_LET` on `0`, `eval(vn)`, `fr_open`, `infer` of the body | `inferLet2` (in the knot its `chk2` is `check2 n`, as L1 passes `checkS n`: no id test in front) | read at 5308d14 (`13_tc.pk:593-606`) |
| `check_lam(svd, w, a)` does not read `svd`; after `whnf`: `T_CHKM` at `(w, wa)`; not a `V_PI` → `0`; `pi_dom` of both, `d != d2` guards `cv`; `fresh(max(VVD(wa), VVD(w)), d)`; `infer` of the body under `fr_open(body, VB(w), x)`; `pi_cod(wa, x)` = `eval` under `fr_open(NB(VA(wa)), VB(wa), x)` for a `V_PI`; `tb != cod` guards the recursive check or `cv` | `checkLamW2`, `checkT2`, `freshL` | read at 5308d14 (`13_tc.pk:308-341,115-121`); the `V_LAMTY` first arm (`conv_pi`, `:312`) is unreachable under the obligation of decision 15 |
| `VVD` of a `V_LAMTY` row `(n, f)` is `FVD(f)`; the row is hash-consed on `(VA, VB)` | section 8, eighth unit (e), (g) | not checked |
| `infer_app_step` at a `V_PI`: `ensure_pi` (reduces only a non-`V_PI`), `pi_dom`, `infer` of the argument node, `check_arg` (`ta == d` accepts; `check_lam` after `eval` of the argument for a `V_LAMTY`; else `cv`), `E_APP` on `0`; the argument is evaluated only if bit 0 of `NMASK` of the codomain node is set, else `x = 0`; `pi_cod_og(w, x, 1)` = `infer_val_full` of `eval(NB(VA), fr_open(…, VB, x))` | `walkVal2`, `checkArg2`, `usesVar` | read at 4992e90 (`13_tc.pk:114-150,295-307,361-371`); unchanged at de038e0 |
| `fr_open(n, f, 0)` for a node whose mask has bit 0 clear builds the row `frMake f n [0]` interns (the trimmed frame has no slot 0) | `sim_frOpen0` | not checked |
| `pi_cod_walk` at a `V_LAMTY` (full grade): root `(w0, off, len)` from `og` if `ld32 og == w`, else `w` with no σ; `pi_dom(w0)`, `fresh(VVD(w0), d0)`, `fr_open(NB(VA(w0)), VB(w0), xc0)`, `infer(body0, f2, 1)` (a memo hit), ONE `substm` of σ' = `(l, x) :: σ`; `og` set to `(s, t, o2, n2)` only when `t` is a `V_LAMTY` | `walkLam2` (differs: 9.6 item 10, the two omitted entries) | read at 4992e90 (`13_tc.pk:154-190`) |
| an `og` block passed to `pi_cod_walk` with `ld32 og != 0` has `ld32 og == w` (the origin belongs to the type it travels with) | `PT` | not checked (the Pancake tests it and falls back; L2 has it as an invariant) |
| `substm` at a `V_LAMTY` row `(n, f)` returns the row `(n, f')` with `f'` the frame of the substituted slots | `substFr`, `sim_substFr` | not checked |
| **Pancake edit requested by 9.6 item 10, made at 9a05134**: `pi_cod_walk` at a `V_LAMTY` always writes `(l, x)` in front of σ and throws `E_INTERNAL` at `x == 0`; `infer_app_step` evaluates the argument when bit 0 of the codomain's mask is set OR the function type is a `V_LAMTY` with `G_CHEAP` clear | `walkLam2` (no omitted entry) | read at 9a05134 (`13_tc.pk:173-180,372-374`); this replaces "differs: 9.6 item 10" in the row of `pi_cod_walk` above |
| `nat_type`/`str_type`/`bytes_type`: the flag (`G_NATLIT`, `G_STRLIT`, `G_BYTELIT`), for strings and byte arrays the table test (`str_table_ok`, `byte_table_ok`), then `mk_const(G_P_NAT / G_P_STRING / G_P_BYTEARRAY, 0)`; `infer` dispatches on the node tag (`<= N_BIG`, `N_STR`, else) | `litTy2`, `sim_litTy` | read at 9a05134 (`13_tc.pk:246-261,551-553`) |
| `G_P_NAT`, `G_P_STRING`, `G_P_BYTEARRAY` hold the name ids of `Nat`, `String`, `ByteArray`; `str_table_ok()` = `strTableOk env`, `byte_table_ok()` = `byteTableOk env`, `G_STRLIT` = `strLitStored env` | `CtOK.natTy`, `.strTy`, `.bytesTy`, `.strOk`, `.bytesOk` | not checked (front end; the two table tests not read) |
| the tag of a literal node (`N_NAT`/`N_BIG`, `N_STR`, `N_BYTES`) is the constructor of the literal it denotes | `litTy2` reads the denotation | not checked (ingest) |
| `infer_val_full_x`/`infer_val_io` at `V_THUNK`/`V_LAM`/`V_PI` (resp. `V_PI`) reach `infer(VA, VB, ·)` whatever the value's own column holds (the column is a second cache of the node's entry) | `inferP2`, `inferIO2` dispatch on the row first | not checked (second caches, as above) |
| `infer_app` without `tel`: head and arguments by the `NA`/`NB` loop, `infer` of the head with `og_of_subject`, then `infer_app_step` per argument, left to right, all under `fr_for(env, n)` of the application node | `inferApp2`, `appSpine` | read at 4992e90 (`13_tc.pk:373-440`); the `tel` branch is not modelled |
| `pair_hit(T_POS, 0, key, ty)` = `posHit2` and `pair_hit(T_NEG, 1, key, ty)` = `negHit2` of the entries L2 has consed for the unordered pair (key = smaller id first); `pair_store` keeps that relation: first entry in the cell, an untyped positive entry replaces the cell's type, a second type gets a pair number (`PDB`) and `T_PX`; a negative untyped write on a pair with an entry is a no-op, a typed negative write replaces an untyped cell | `getPos2`, `putPos2`, `getNeg2`, `putNeg2` (decision 21) | read at 2484ab2 (`14_cv.pk:3-48`); not proved; needs "no eviction of `T_POS`, `T_NEG`, `T_PX` inside a record" (`tab_grow` only) |
| `cv`: `a == b` → `1` before any table access; `pos`, then `neg`, then `cv_main`; the store only after a normal return (a `Probe` or `Err` passes through); key and type unchanged between the reads and the store | `cvShell` | read at 2484ab2 (`14_cv.pk:51-65`); EXCEPT `G_CCHIT` (`:57,59-60`), 9.7 item 1: the edit is assumed |
| `cv_main`: `same_closure`; `is_proof(a)` unless both tags are `V_SORT`/`V_PI`; `whnf_core(a)` then `whnf_core(b)`; `cv_lazy` | `cvMain2` | read at 2484ab2 (`14_cv.pk:66-77`) |
| the in-progress stack holds the ordered pairs `(a << 32) \| b` of the running entry loops; it is restored at the return of `same_closure` and by both probe handlers; `nm_check` starts with it empty | `Tabs.sip`, `CvRel.sip` (L1's `sipGuard` restores at `ok` and at `out`) | read at 2484ab2 (`14_cv.pk:114-120,138,448,537`, `12_red.pk:318`) |
| `T_POS`, `T_NEG`, `T_PX`, `PDB` (`G_PDN`), the `VF_PRF` flags are emptied only with the region | flush = empty state | call read (`10_store.pk:433,442-443`); the flag bits die with the value rows |
| `pi_dom` writes the domain into the `VWCC` cell of a `V_PI` row (`13_tc.pk:23-32`) | L2's `wcc` column has entries at reducible rows only (`whnf_core` returns a `∀` at its first line); the Pancake-side lookup relation of the column must exclude `V_PI` rows, where the cell is a pure cache of `eval` of the domain | read at 2484ab2; not stated anywhere yet |
| **Pancake edits REQUESTED by 9.7**: item 1 (no `G_CCHIT`), item 6 (ι's oracle entries clear `G_CHEAP`; `conv_u` and `app_rule` then type at the full grade as L1 does), item 7 (a) (two literals of any kinds → `0`), (b) (no `G_NATLIT` test at the `Nat` rule), (c) (`unit_rule`'s neutrality by the head tags of `ioHead`) | `cvShell`; `lazyStep2` (two literals), `lazyRest2` (the `Nat` rule unconditionally); the arms of `CvArms` still to be written | item 6: made at 2c63db0, diff read. Items 1, 7: in the working tree after 2c63db0, uncommitted; read there, to be re-read at their commit |
| **L1 changes 9.7 asked for (items 2–5, 10): made in the twelfth unit** | `unfoldM2`, `oneSided2`, `fresh2` in `lamRule2`; `convU`, `same` still to be written | L1 side proved (`nm_modelS`) |
| `lv_eq(a, b)` / `lvs_eq(a, b)` (`02_lvl.pk`, with `T_LVEQ`) answer `Level.isEquiv` / `Level.isEquivList` of the denotations, and write nothing L2 has a row for | `LvlCmp.OK` | not read |
| `CRANK(c)` holds `hintRank` of the definition's hint (abbreviation = the highest), `CF_REGULAR` is set exactly at a `regular` hint; the δ phase compares constants by name id | `CtOK'.hint`, `unfHead2`, `rankGt` on `Option Nat` | not checked (front end; the encoding of the rank word against `Option Nat` and the comparison in `cv_lazy` not read line by line) |
| `unfold(v)` (`12_red.pk:134-` at 2c63db0): head tests (constant, `K_DEFN`, the number of level parameters), `VRED(v)` returned if set, else `burn()`, the body (`VUNF` or `evalw` of the value), `reapply`, the write of `VRED(v)` | `unfoldM2` = `S.unf`, `memo2 (getRed2 v) (putRed2 v) (tick2; S.delta; applyAll2)` | read (`:134-150`); `S.unf`/`S.delta` are the `Steps.OK` contracts of the weak-head machine; a `0` return is L1's `fail` and unreachable after `unfoldable` |
| the handlers of `Probe` (`natlit_probe` in `12_red.pk`, `app_rule_probe` in `14_cv.pk`) restore `G_SS`, `G_CHEAP`, `G_LSPN`, `G_SIPN` and leave every table as the probed call left it; `G_FUEL` is `NOFUEL` again after both exits | `probe2`: `burn := some k`, the call, `burn := none` at `ok` and at `out`; nothing else is restored because L2 has no grade cell (item 6) and `sip` is restored by `sipGuard` in `same` | read at 2c63db0 for the restored cells; that no table write is undone, and nested probes (an inner budget replaces the outer one in L1's `probeS`; what `G_FUEL` holds after an inner probe returns), not checked |
| the mask word and the far/count word of two frame rows are equal exactly when the two slot lists have the same dummy pattern and the same slots from index 63 on (this needs a canonical length of a frame's slot list for its node) | L1's `slotsShape`; `slotsShape2` (fifteenth unit) reads the slot lists, not the words | not checked; the canonical-length invariant is not an L2 invariant yet |
| the `Nat` rule interns the predecessor literal (`nat_pred`, a bignum row above `2^32`) before the recursive `cv`, and nothing when the literal is `0` | `natRule2`: `LitOps.mkNat` then `cv2` | not read line by line |
| `one_sided` at a non-string: `whnf_core_full(s)` only at a `V_PROJ` head, `0` when the result is `s` | `oneSided2` | read at 2c63db0 (`14_cv.pk:425-445`); the string arm is `str2` (fifteenth unit, read at 4b647de `:426-440`; differences: section 8, `L2/LitList` (a)–(e)) |
| `CF_ETA` of an inductive's row is `caps.eta`; `CLPS`/`CNLPS` of an inductive's and of a constructor's row are its level parameters and their count (the same list id for the same list of names) | `CtOK'.ind`, `CtOK'.clps`; `setaTbl` | not checked (front end) |
| `CTY`/`CNLPS` of a constructor's row: the node of its type, the number of its level parameters | `CtOK'.cty`; `unitHead` | not checked (front end) |
| `unit_rule`, `unit_like`, `is_prop_type_full`, `is_prop_sort` | `unitRule2`, `unitLike2`, `propType2` | read at b9eb9e2 (`14_cv.pk:341-405`; unchanged at 4b647de, where `13_tc.pk` differs only in `//#C` counter lines); differences: section 8, fourteenth unit, `L2/UnitLike` (a)–(g). OPEN: (a) the constructor's type by `eval` and `pi_cod` against `peelN` and one frame (nested-trimming lemma); (f) the constructor's level-parameter count |
| `seta_rule`/`seta_with` | `seta2` | read at b9eb9e2 (`14_cv.pk:295-340`); differences: section 8, fourteenth unit, `L2/Seta` (a)–(e); (a) needs "the table's counts are the constructor's" |
| `ext_gate`: the head constant's row is a constructor row whose inductive has one constructor and no indices, and the spine has `CCNP + CCNF` arguments | `extGate2`, `CtOK.ctor` (`cnp`, `cnf`), `CEnt.cnf` | read at 9d886ec (`14_cv.pk:285-294`); that the columns `CCNP`, `CCNF`, `CMI` hold the constructor's counts is an obligation of the ingest |
| `app_rule`, `head_ok`, `conv_u` | `appRule2`, `convUStep2` | read at 9d886ec (`14_cv.pk:201-284`, `:174-200`); differences: section 8, thirteenth unit (a), (b), (c) |
| `lv_eq(u, 0)` decides `Level.isEquiv u .zero` (level id 0 is `zero`) | `LvlCmp.OK.zero` | not checked (`02_lvl.pk`; U9) |
| every theorem or definition record starts from a state with `CtOK env` and nodes that denote its type and value; the state of the boot has `Inv` and empty caches | `Rec2`, `nm_modelL2` | the ingest's and the installs' (U10); not checked |
| `nm_boundary` either leaves the region alone or calls `region_reset`; `region_reset` empties every table L2 has as state (`T_EV`, `LCB`, `CVB` by generation, the value columns with the rows, `T_TYT`, `T_TYI`, `T_POS`, `T_NEG`, `T_PX`, `PDB`, `T_CHKM`, `T_TYO`, `SIPB`) and the value and frame stores | `Bnd.reset` (empty caches), `Bnd.keep` | read at b9eb9e2 (`10_store.pk:430-477`); `T_GUARD` (the guard of `check_proj_guard`) is cleared too (`Tabs.guard` since the eighteenth unit); `T_LINST`, `T_LSINST` are cleared only when large (pure caches of the level services, below L2a) |
| between two runs of `nm_check` without a reset: no value row, frame or table entry of the region changes; node ids, level, level-list, instance and name ids in use keep their denotation; the grown node store is well formed (`NodesOK`) and the atom stores hash-consed | `Bnd.keep` | not checked; FALSE at b9eb9e2 when a record of another kind lies between (next row) |
| DECIDED (eighteenth unit; the reset is not adopted, +11.8% on mathlib): the checkers of the other record kinds run the engine in the retained region (`60_xo.pk:606-672` at ab85d44: `xe_whnf`, `xe_infer`, `xe_infer_whnf`, `xe_sort_of`, `xe_ensure_sort`, `xe_defeq`, `xe_has_type`; every one passes through `xc_begin`) and the region is not reset after them | `Run2.qry` over `Qry2` (L1: `CRun.qry` over `QryS`, `EngineS`): a query step at the environment stored so far keeps `Inv` and `TRelN`, so the next boundary may be a `Bnd.keep` | proved for any flat computation with a `Sim` against an `EngineS` computation. NOT checked against the source: that each `xe_*` entry is such a computation (9.5 item 4(a), (b)) |
| **OPEN**: a query at a STAGED constant table. con-leche checks an inductive block's constructors, positivity and index sorts at `env₁` = the environment with the block's formers pushed (`Kernel/Inductives/BlockInstall.lean:171-187,203,284,300`), and the program installs in stages too (`70_rk_base.pk:22-26` at ab85d44). The rows such a query writes hold at a model of `env₁`; `IndTier.install` (con-leche `Model/Fold.lean:89-97`) gives a model of the old and of the final environment only | `Run2.qry` runs at the environment before or after the record, not between | precondition that cannot be supplied today: `EnvModel V env₁` whose `M` is the final model's. Cheapest fix (proof side, no cost at run time): a restriction lemma "a model of `env₂` is a model of every `env₁` between `env` and `env₂` that is well-formed" (every law of `EnvModel` quantifies over STORED constants and tables, so it restricts; `EnvWF env₁` is the work), then `CStep.old` takes a list of `(env₁, Qry env₁)` and `CStep.inv` runs them at the final model: `stable`, `mono` to `env₁` (needs `Core.mono` for a growth that is not one `pushDelta`: `EnvLeT` is already the form `St.Inv.push` takes), `qry`, `mono` to `env₂`. Estimate 400–800. Until then `nm_modelL2` covers the driver on streams whose inductive blocks are followed by a reset before the next retained use, or whose staged queries write no row |
| `same_closure` | `same2` | read at 4b647de (`14_cv.pk:87-145`); differences: section 8, fifteenth unit, `L2/Same` (a)–(d). Needs: `VORG(v)` set to `k` ⇒ `T_EV[k] = v` while the region lives; the value with an origin is a spine row and the frame stored with the origin is the trimmed one (`COK.org`, `COK.orgT` are the L2 side) |
| `lit_list`, `str_lit_of_list`, `str_table_ok` | `litList2`, `strBuild`, `LitCfg.ofList` | read at 4b647de (`12_red.pk:322-366`); the UTF-8 walk of the string row and `ll_mk(b, 1, 0)` are below L2a (`strOf`, `LitOps.zeroList`) |
| the guard of the old string rule is `ofListOn env`; the cells `G_P_CHAR`, `G_P_CHAR_OFNAT`, `G_P_LIST_NIL`, `G_P_LIST_CONS`, `G_P_STRING_OFLIST`, `G_P_UINT8`, `G_P_UINT8_OFNAT`, `G_P_ARRAY_MK` hold the ids of those names | `CtOK'.lits` | not checked (front end) |
| `CINDUCT` of a constructor's row is its family; bit 2 of `CFLAGS` of an inductive's row is `caps.neverZero` | `CtOK'.induct`, `CtOK'.nz`; `neverZero2` | not checked (front end); `rules_never_zero` read at 4b647de (`12_red.pk:457-464`) |
| `nm_check` clears the budget and the in-progress stack at the start of every record (`st G_FUEL, NOFUEL; st G_SIPN, 0`) | `recStart` | read at 4b647de (`14_cv.pk:542-543`); documented in `LAYOUT-CHANGES.md` at 3953d8e ("What `nm_check` resets per record and what it keeps"), which agrees |
| a record checker of another kind that runs the engine sets a dirty flag, and `nm_boundary` resets the region when it is set (requested in the fifteenth unit) | not needed since the eighteenth unit (`Run2.qry`), except for staged tables (row above) | WITHDRAWN: measured at +20.3% / +14.3% / +11.8% (init / cslib / mathlib) on the branch `m4-xdirty` (0bf02a4), not adopted on main (LAYOUT-CHANGES, M4) |
| **REQUESTED (decision (3))**: two Pancake tests of table counts: `seta_with` (`CTNP + CTNF` against the constructor's `CCNP + CCNF`) and `unit_like` (the constructor's level-parameter count) | L2 follows L1 (`seta2`, `unitHead`) | IN at nm-pancake 60e3a77 (LAYOUT-CHANGES, M4; not re-read line by line). Left: where the constructor's sum passes and the table's differs the program answers before the argument walks, the model after them; needs the environment fact "the table's counts are the constructor's" |
| `fe_inst` writes for EVERY constant `CTY`, `CLPS`, `CNLPS`, `CARITY` (the count of leading `N_PI` of the type node) and `CRESSORT` (the level of the `N_SORT` under them, else `NONE32`) | `CtOK'.gen`; `headTC2`, `resAt`, `constTC2`, `famTC2` | read at 3953d8e (`50_fe_3rec.pk:144-157`): the loop and the stores are as stated; that every kind of record goes through `fe_inst` not checked |
| a structure's `CTBODIES` holds `CTNBODIES` = `bodies.size` node ids, none of them 0, each denoting the field's body | `CtOK'.bodies`; `projTC2` | not checked (front end). If a body can be absent (id 0), `proj_class` answers 0 there and `CtOK'.bodies` must be weakened with L1's `projTC` |
| `LF_ZERO` of a level row (bit 1 of the byte at `+9`) is set exactly when the level is zero under every assignment; `lv_never_zero(l)` is `Level.isNeverZero` | `LvlCmp.zero` (already the contract of `lv_eq(l, 0)`), `LvlCmp.never` | `02_lvl.pk:15-16` read at 3953d8e (`max`: both flags; `imax`: the right flag), the rest not; a fact of U9 |
| `VF_CLASS` of a value's flags, where nonzero, is `fast_class` of the value; `CPD(c)`, where nonzero, is `const_class(c, us) + 1` for the empty level list | not modelled (section 8, sixteenth unit, `fast_class` (a)) | read at 093467d (`13_tc.pk:874-883`, `:908-921`): written only there, with the function's own result |
| `CNPARAMS`, `CNIDX` of an inductive's row are `caps.nparams`, `caps.nIdx` | `CtOK'.icaps`; `case3_2` | not checked (front end); `iota_case3`, `former_never_zero_at`, `former_sort_walk` read at 3953d8e (`12_red.pk:556-592`) |
| `CTLPS(t)` of a structure's row is the list `CLPS(t)` (the table's level parameters are the inductive's) | `CtOK'.tlps`; `projHead` reads `lps` | not checked (front end); `infer_proj` read at 3953d8e (`13_tc.pk:521-542`), the macro at `00_defs.pk:173` |
| `T_GUARD` holds `(head value, field + 1) ↦ 1 + may` only after `check_proj_guard` ran to its end for that key; a hit returns before any other test of the guard | `Tabs.guard`, `guardMemo2`, `sim_guardMemo` (L1 `St.guard`, `GuardRowS`, `guardMemoS`); `CvInv.guard`: the key's value id is a row | read at ab85d44 (`13_tc.pk:459-462`: the probe is the first statement; `:518`: one `tab_put`, the last statement); the key's head value is region-local and `region_reset` clears the table (`Bnd.reset`: empty caches) |
| `lv_zero_where_zero(a, b)` is `Level.zeroWhereZero` of the two levels | `LvlCmp.zww` (nineteenth unit); `rowsOk2` | NOT read beyond its head (`02_lvl.pk:49-`); a level-store fact (U9) |
| the constructor of a structure has as many level parameters as the structure (`CNLPS(CTCTOR(t)) = CNLPS(t)`) | `guardRowsTop2` TESTS the constructor's count against the use's levels; `check_proj_guard` does not (`13_tc.pk:487-489` at ab85d44) | not checked (front end); with it the test never fails and the texts agree |
| `NM1(n)` is bit 0 of `nmask` of the node | `usesVar` (`NodesOK.mask`); L1 `guardRowsM` reads the same bit since the nineteenth unit | LAYOUT-CHANGES (M3, "Node masks in 32 bits"): bit 0 of the word is the mask's bit 0 in both encodings; `00_defs.pk:66` read at ab85d44 |
| the head of a `V_APP` row is a constant, variable, projection, sort or literal row (never a λ-closure, a thunk or a `∀`) | `ioStep2` TESTS it before the telescope walk; `infer_val_io` does not (`13_tc.pk:680-682`) | not proved: `RowOK` has "the head is not a spine" only. True if every `mk_app` call has a head `apply_all` could not apply (`11_eval.pk:455-456` read at ab85d44; the other callers not read) |
| a result of `whnf_core` is a λ-closure or "neutral by tag" | `ioStep2` TESTS it after the reduction at a thunk whose head evaluated to a thunk; the program does not | PROOF-ARCH 18.1 (argued, not proved in L1 or L2) |
| M4 call structure of `eval` (LAYOUT-CHANGES, "Representation changes of M4"): `T_EV` is probed before the strict/thunk test of the head; an entry exists only for a strict application; a miss inserts at its own probe's empty slot when the table has not grown | `eval` (`L2/Eval`, the `.app` arm): `frFor`, then `strictHead2`, then the probe `assoc (f, n) ev`; hit: the value (and `orgW`); miss: `evalSp`, `mkApp2`, `evPut`, `orgW` | COMPARED at ab85d44 (`11_eval.pk:56-96` `eval_app2`, `:97-101` `eval_app1`, `:105-165` `eval`; the writing copies `:273-321`, `:325-370`). Entries, values and their order are L2's: the only writer is the strict arm of `eval_app2` (`:83-95`, the store at `:88`), keyed `(f << 32) \| n` with `f = fr_for(env, n)` (or `env` itself where the node's mask is the frame's), value `force_app(n, f)`; the hit paths and the miss path write the origin where `orgW` does (`:281,303,359`; at a miss the program writes the origin before the entry, L2 after: two writes to different tables). The insertion at the probe's slot is `tab_put` of an absent key: no entry is removed inside a region and `force_app` evaluates proper subterms only, so the key is still absent and an empty `p` is still the end of its probe sequence; otherwise the program falls back to `tab_put`. The ORDER differs from L2's text (probe first, strictness second) and agrees with it under "an `ev` entry exists only at a strict head", which holds of L2's `eval` (`evPut` is called under `strictHead2 = true` only, and `strictHead2` of a node under a frame does not change when the stores grow) but is NOT a field of `State.COK`: to add at U8 (9.5 item 5). No change of L2 text |
| every record that is not a theorem or definition is checked as con-leche's `checkDecl` checks it, with the engine's answers (`xe_*`) in the place of con-leche's `pureOps` | `Run2.old` (acceptance), `Run2.qry` (the tables) | not modelled (the other record kinds of the Pancake driver, `72_ind*.pk`, `74_pin*.pk`): that the engine's answers decide what `pureOps` decides is U10's |
| bignum ids (nm-pancake efe05c2): `bg_trim` is called only by `region_reset`; it keeps the ids below `G_BGKEEP` with their rows and re-enters them in `T_BIG`; `nd_new` raises `G_BGKEEP` above the id of every `N_BIG` node; no other holder of a bignum id survives a reset | decision 23: `Bnd.reset` asks nothing across the boundary; `NodesOK`, `CtOK`, `NR` of the new state under its own `Atoms.lit` | read at efe05c2 (`03_big.pk:135-162`, `10_store.pk:440`, `50_fe_1node.pk:220-221`); "no other holder" (the pins tables, the front end's literal table, `CVB`, a constant row) not checked: a holder that is not a node and survives a reset would make `CtOK` or `NodesOK` of the new state false, not the model unsound |
| `NF_OK` is set by a sweep in id order before a value record's syntactic tests (nm-pancake 74131c5, `fe_ok_sweep`) | nothing: `NF_OK` is front-end state, not in `NodesOK`, read by no L2 function (`headerB`/`valueB` are con-leche's guards on terms) | commit message and file list read; the flag becomes a fact for U10 ("`NF_OK` of a node ⇔ `Expr.constsResolve` of its term at the environment of the sweep"), where the order of the sweep against the installs matters |
| an origin's frame is not deeper than its value: `VORG(v) = (f, n)` ⇒ `FVD(f) ≤ VVD(v)` (twentieth unit) | `orgOf2` in `appV2`: with it L2's depth test never fails and the texts agree with `13_tc.pk:732-735` and `og_of_subject` (`:224`), which have no test | NOT proved and not in the program; false in general only through the overflow bit of a mask (section 8, twentieth unit (a)). Either a Pancake edit (one test) or an L1 invariant |
| `T_TYO` at the key of a full-grade type entry (`T_TYT` key, or `(v << 32) \| NONE32`) holds the origin record of that entry's type, or nothing; `og_of_subject` returns it only where `ld32 og == t`; `og_store` writes only under `keep` | the origin component of `TPR` (`tyf` holds the pair) | read at ab85d44 (`13_tc.pk:195-244`); an L2b statement, not made |
| `str_to_bytes` returns the `V_BYTES` row of the UTF-8 encoding of the string row's code points (`12_red.pk:386-401`); the blob store hands out one id per byte sequence | `LitOps.OK.strBytes` | read at ab85d44; the four-way encoding against `String.toUTF8` not proved (U9) |
| `G_P_UINT8`, `G_P_UINT8_OFNAT`, `G_P_ARRAY_MK`, `G_P_LIST_NIL`, `G_P_LIST_CONS` hold the ids of those names; `G_BYTELIT` with `byte_table_ok()` is `byteLitStored env && byteTableOk env` | `CtOK'.lits`, `CtOK'.bytesOk` in `sim_projLit` | not checked (front end); `byte_lit_data` read at ab85d44 (`12_red.pk:346-359`) |
| `CF_ISK` of a recursor's row is the stored K flag; `RFIRE`, `RLVLS` and the pins (`RPINOFF`, `RPINLEN` in the pool `CX`) of a rule are the stored firing datum (0 plain; 1 nested: level list and pin nodes; 2 levels: level list); `G_P_NAT_ZERO`, `G_P_NAT_SUCC` hold the ids of those names (twenty-first unit) | `CtOK'.isk`, `FireR` in `CtOK'.recr`, `CtOK'.natC`; `iota2`, `certs2`, `rescuePlan`, `litToCtor2` | not checked (front end: `ind_inst_rec`, `72_ind1.pk`); the readers read at 2e2d75e (`12_red.pk:436-554`, `:594-712`) |
| every stored rule has a body node (`RBODY != 0`) | `RulesR` (the body denotes the right-hand side under its λs); `iota2` has no test | IN at nm-pancake 65b0f65: `ind_inst_rec` rejects (`72_ind1.pk:454-456`), `iota` stops with `E_INTERNAL` (`12_red.pk:674-676`); `fe_quot_rule` not read |
| the residual of a constructor's type along the constructor's arguments does not move under `whnf_core`, and its head is a constant (the family) | `certsEnd2`: FAILS where `whnf_core` moves it; `false` at another head (L1 `iotaCertsS`, section 8 twenty-first unit (e)) | not proved. True of a constructor type accepted by the inductive checker (its result is the family applied to parameters and indices); needs that as an environment fact (U10) or two Pancake tests (identity: an internal error; head: return 0) |
| a constant row whose constant is a constructor has the constructor's level count (the major's head), or: the stored level list of a rule with `RFIRE` 1 or 2 has it | `certs2` TESTS the count; `iota_certs` does not (`:603`, `lvs_eq` only) | not checked. With it the test never fails beyond `lvs_eq` |
| `lv_mk(L_PARAM, p)` returns the id of the parameter level; the loop at `12_red.pk:683-693` builds the list of `linst` of the constructor's parameters and restores `G_SS` | `InstOps.OK.lparams` | read at 2e2d75e; a level-store fact (U9) |

## 11. What is assumed, in one list (after the twenty-first unit; for planning U8, U9, U10 and the Pancake proof)

`nm_modelL2` (`L2/Record`) reads: for services `ops io li lo cmp` (with `ops.OK`,
`ops.KeepsInj`, `io.OK`, `li.OK`, `lo.OK`, `cmp.OK`), from `Inv s₀`, `s₀.c = {}` and `Run2 (Rec2
ops io li lo cmp) (Qry2 V) pins Env.empty s₀ ds env' L`, the stream `ds` has a model and no
constant of type `False`. There is no other hypothesis (twenty-first unit). Everything below is a
hypothesis of that statement or a fact hidden in `Run2`, `Rec2`, `Qry2`, `Bnd`, `Inv`. Line
numbers of the program are at nm-pancake ab85d44 (ι: 2e2d75e).

After the twenty-second unit the packed-level theorem `nm_modelL2b` (2.3) assumes this list and `PMach.OK` (the packed record function refines `engineRecord2`; what of it is proved is in 2.3).

### 11.1 (a) Service contracts

Each service is a function on the atom stores `Atoms` (levels `lvl`/`nl`, level lists
`lvls`/`nls`, instances `inst`/`nin`, names, literals `lit k x`); "extends" is `Atoms.Ext`
(ids in use keep their denotation; `name` and `lit` do not change as functions).

| contract | field | statement | meant to satisfy it |
|---|---|---|---|
| `AtomOps.OK` | `linst a l i` | extends; the result is a level id denoting `Level.subst` of level `l` by instance `i` | `linst` (`02_lvl.pk`, with the cache `T_LINST`) |
| | `lsinst a l i` | extends; the result is a level-list id denoting the map of `Level.subst` over list `l` | `lsinst` (`T_LSINST`) |
| `AtomOps.KeepsInj` | both | `Atoms.Inj` (equal denotations ⇒ equal ids, for levels, lists, instances, names, literals) is kept | hash-consing of `T_LV`, `T_LL`, `T_INST` |
| `InstOps.OK` | `instMk a ps ls` | extends; the result is an instance id denoting `Inst.mk' ps (lvls ls)`; keeps `Inj` | `inst_mk(CLPS, VB)` (`02_lvl.pk:321-332`); L2 passes the NAMES `ps`, the program a list id (U8: `CLPS` as a list id) |
| | `lparams a ps i` (new, twenty-first unit) | for an instance id `i` in use: extends; the result is a level-list id denoting the map of `Level.subst` (by instance `i`) over the parameter levels `ps`; keeps `Inj` | the loop of `iota` at `12_red.pk:683-693` (`lv_mk(L_PARAM, …)`, `linst`, `ll_mk`); L2 passes the NAMES `ps` |
| `LitOps.OK` | `mkNat a m` | extends; the result `(k, x)` has `lit k x = natVal m`; keeps `Inj` | `mk_small`, `mk_num`, the bignum store `03_big.pk` (`V_NAT` below 2^32, `V_BIG` above) |
| | `zeroList a` | extends; a level-list id denoting `[zero]`; keeps `Inj` | `ll_mk(b, 1, 0)` in `lit_list`, `byte_lit_data` |
| | `strBytes a k x` (new) | extends; keeps `Inj`; if `lit k x = strVal s` the result denotes `byteArrayVal s.toUTF8` | `str_to_bytes` (`12_red.pk:386-401`) |
| `LvlOps.OK` | `succ`, `imax` | extends; the result denotes `succ l` / `imax l1 l2` (no normalisation); `succInj`, `imaxInj`: keep `Inj` | `lv_mk(L_SUCC / L_IMAX, …)` (`02_lvl.pk:5-24`) |
| `LvlCmp.OK` | `eq`, `eqs` | `= Level.isEquiv` / `Level.isEquivList` of the denotations | `lv_eq`, `lvs_eq` (`T_LVEQ`) |
| | `zero` | `= Level.isEquiv l zero` | `lv_eq(u, 0)` (the theorem test of `nm_check`) |
| | `never` | `= Level.isNeverZero` | `lv_never_zero`, `LF_ZERO` |
| | `zww` | `= Level.zeroWhereZero` | `lv_zero_where_zero` (`02_lvl.pk:49-`) |

Known gap of the service model (9.4, section 10): `Atoms.Ext.lit` says the literal function
never changes, while `mk_small`/`mk_num`/`str_to_bytes` ALLOCATE ids and `bg_trim` drops
bignums no node holds; the contract must become "ids in use keep their denotation" with a
counter, as for levels, before U9 can discharge `LitOps.OK`. None of the services is proved
against the program; all are U9 (level store, blobs, bignums).

### 11.2 Parameters that are not services

None since the twenty-first unit: `Rest` is deleted, ι is `iota2` over `prepareMajor2` and
`certs2` (`subOf`, `L2/CvArm`).

### 11.3 (b) Ingest facts

**Per record** (`Rec2`, the hypotheses of every theorem or definition record; U10):

1. `headerB env cv && valueB env cv value` (`NM/Core`: the name is not stored, not a
   reserved basis name and not a `Nat` operation; the level parameters have no duplicate;
   type and value have no loose bound variable and no free variable, mention only declared
   level parameters, their constants resolve in `env`; `litShapeOk`) hold of the record as
   DECODED: the program's `pk_value` tests them on nodes (`NF_OK` by `fe_ok_sweep`, section 10
   last row); that those tests are these booleans is not modelled.
2. `NR s tn cv.type`, `NR s vn value`: the two node ids the driver passes are nodes of the
   state and denote the record's type and value (`absN`).
3. `CtOK env s` at the state the record starts from: the 26 rows of `CtOK'` (`L2/Tab`), all
   front-end facts about the constant rows and the literal cells:
   `wf` (`EnvWF env`); `natLit`, `byteLit`, `strOk`, `bytesOk`, `lits.1` (`G_NATLIT`,
   `G_BYTELIT`, `G_STRLIT` with the two table tests, the guard of the old string rule);
   `natTy`, `strTy`, `bytesTy`, `lits` (the `G_P_*` cells hold the ids of the eleven names);
   `kind` (`CKIND`); `gen` (every constant: `CLPS`, `CNLPS`, `CTY`, `CARITY` = leading `∀`,
   `CRESSORT`); `defn` (`CVAL`); `hint` (`CRANK`, `CF_REGULAR`); `ctor` (`CCNP`, `CCNF`,
   `CARITY` against `peelPis`), `clps`, `cty`, `induct` (`CINDUCT`); `ind` (`CF_ETA`), `nz`
   (flag bit 2), `icaps` (`CNPARAMS`, `CNIDX`); `recr` (`CMI`, `CRP`, `CARITY`, the rules:
   `RCTOR`, `RNFIELDS`, `RBODY` denotes the right-hand side under its λs); `tbl` (`CF_TBL`,
   `CTCTOR`, `CTNP`, `CTNF`, the level count), `bodies` (`CTBODIES`, none 0), `tlps`
   (`CTLPS` = `CLPS`). Twenty-first unit: `isk` (`CF_ISK`), `natC` (`G_P_NAT_ZERO`,
   `G_P_NAT_SUCC`), and inside `recr` per rule `FireR` (`RFIRE`; `RLVLS` a level-list id in
   use denoting the stored levels; the pins node ids denoting the stored pins).
4. The run itself, from `recStart s` (budget and in-progress stack cleared, as `nm_check`
   does, `14_cv.pk:542-543`): `engineRecord2 … tn vn isThm (recStart s) = .ok true s' seg` for SOME
   level `j` of the tower and fuels `k`, `n`: the Pancake proof must exhibit them for the
   run of `nm_check` (the program has no fuel; a terminating run determines them).

**Per boundary** (`Bnd s s'`, before every record and every query; `nm_boundary`,
`10_store.pk:470-477`):

5. `reset`: `Inv s'` and `s'.c = {}` (`region_reset` empties every table L2 has as state and
   the new stores satisfy the invariant); or
6. `keep`: the atom stores extend (`Atoms.Ext`), every node keeps its row, `vals`, `frames`
   and all caches are unchanged, `s'.WF` (in particular `NodesOK` of the GROWN node store:
   item 8) and `s'.atoms.Inj`. The constant table and the literal cells are free (they are
   re-established by item 3).

**Once**: 7. `Inv s₀`, `s₀.c = {}` for the state of the boot.

**Inside `Inv`/`State.WF`, about stored data the engine did not build** (front end, U10):

8. `NodesOK` (`L2/Store`): `kids` (children have smaller ids), `atoms` (the atom ids of a
   row are in range), `mask` (the mask word is `nmask` of the denoted term, overflow bit
   included), `lp` (`NF_LP` = `hasLevelParam`), `head` (field `c` of an application node is
   the node of the spine's head), `nodup` (hash-consed on the row).
9. `Atoms.OK` (instance 0 is the identity, level list 0 is empty), `Atoms.Inj`.
10. The literal tag of a node (`N_NAT`/`N_BIG`, `N_STR`, `N_BYTES`) is the constructor of
    the literal `Atoms.lit` gives (L2a reads the denotation, decision 13).

**The other record kinds** (`Run2.old`, `Run2.qry`; U10):

11. `Run2.old`: the record is accepted by con-leche's `checkDecl .verified (pureOps …)` and
    the flat state is not touched. The program's checkers (`72_ind*.pk`, `74_pin*.pk`) must
    be shown to accept only what `checkDecl` accepts, given the engine's answers.
12. `Run2.qry`: each engine call of those checkers is a `Qry2` step: `CtOK env s` at the
    environment stored so far, a flat computation with a `Sim` (for every trace) against an
    L1 computation that is `EngineS` (keeps `St.Inv` at every model). No `xe_*` entry is
    flat text yet (9.5 item 4 (a)); their inputs must be good (item 4 (b)); a query at a
    STAGED table is not covered (section 10, "OPEN").

### 11.4 (c) Deviations still open, and facts not read

Open deviations of section 8 (the L2 text is not the program's text, and the difference is
not discharged by a proved lemma). Each names what would close it.

| deviation | where | closes by |
|---|---|---|
| order in the walk of `iota_certs` | twenty-first unit (c) | CLOSED on the model side (3197515, `Orc6.check` on the domain node) |
| residual of `iota_certs`; level count at the major's head | twenty-first unit (e), (f) | the two Pancake edits written out at section 8 (e), (f); not cheap on the model side |
| origin depth test absent in the program | twentieth unit (a) | CLOSED on the Pancake side at nm-pancake 0f66a46 (`13_tc.pk:227-230`, `:751-754`: the test of `same_closure` at both readers); not re-proved, read at 2e2d75e |
| the residual of `iota_certs`: L2 fails where `whnf_core` moves it and answers `false` at a non-constant head | twenty-first unit (e) | 11.5 items 4, 5 |
| the level count of the major's head, tested by L2 only | twenty-first unit (f) | the fact of section 10 (value invariant or environment fact) |
| `conv_ty` and `infer_val_p` in the K rule against the oracle's `conv` and `inferIO` | twenty-first unit (g) | as `seta_rule`: the oracle's fields are the program's functions at the grades the L1 text names (U8 statement of `Orc6`) |
| `pi_dom`'s domain cache | twenty-first unit (d) | L2b (second caches): open, 2.3 (f) |
| `T_TYO`: the origin lives beside the type memo, read back under `ld32 og == t`, written under `keep` | twentieth unit (c) | proved on the packed state: 2.3 (c), `TyD`, `Rep.tyfGet`, `Rep.tyfPutN` |
| `tel_apply` / the `tel` branch of `infer_app` open several binders with one frame (`eval_n`); L2 one at a time | nineteenth unit `ioVal2` (a); section 10 `infer_app` row | L2b with `eval_n` (same L1 values, other rows): open, 2.3 (g) |
| second caches: `VTY`/`VTYF` of a thunk or closure value, `T_TYI` of an application or `let` node | nineteenth unit (e); section 10 | L2b: "the column holds what the table holds at the node key": open, 2.3 (f); the columns and `T_TYI` themselves are in `RepCa` |
| `neutTag2` after `whnf_core`; neutral head of a spine | nineteenth unit (c), (d) | 11.5 |
| `neverPi` before typing a row / a projection subject at the cheap grade | seventeenth (d), nineteenth guard (c) | outcomes agree (the program fails later); needs "`whnf` of a `∀` row is itself" on the Pancake side |
| level-count tests L2 makes and the program does not (`guard2` in the walk branch; `guardRowsTop2` on the constructor) | nineteenth guard (a), (b) | environment facts: `CTLPS` = `CLPS`; a constructor has its inductive's level parameters |
| a guard row that fails, a walk that finds no sort: the program throws, L2 answers `false` and fails later | nineteenth guard (d) | both fail; nothing to prove beyond "failure" |
| `seta_with`: table counts tested before the argument walks, L2 after | LAYOUT-CHANGES M4 | environment fact "the table's counts are the constructor's" |
| `same_closure`: answer at `np == 0` before the in-progress guard; the loop over differing entries only; the `T_EV` test of an origin | fifteenth unit (a)–(c) | (a) unreachable-pair argument, not proved; (b) the mask row of section 10; (c) "an origin does not outlive its `T_EV` entry in a region" |
| order of the `VWCC`/`VW` writes | section 10 (`whnf_core_run` row) | decision 17 (`E_MEMO`) makes any order with the same final cells acceptable; the final-cell statement is not written |
| engine queries placed BETWEEN records | eighteenth unit (b) | correct for queries before the record's installs; staged tables open |
| scratch areas without an L2 cell (`G_SS`, `LSPB`/`G_LSPN`, the `og` block) | throughout | L2b: stack discipline (every user restores): open, 2.3 (f); `SIPB` is `RepCa.sip` |
| names compared instead of ids (`G_P_*` cells, the δ phase) | `LitCfg` | `Atoms.Inj.name` and the cell contents (11.3 item 3) |

Facts of section 10 that nobody has read against the source ("not checked", "not read"):
the node store rows (hash-consing, head field, mask, child order); value id 0 and row
order; `intern`/`fr_commit` returning existing rows (`T_VT`/`T_FT`); instance 0 and list 0;
`linst`/`lsinst`, level and literal hash-consing, "never rename an id"; `tab_get` probing;
the reset of `CVB`, of `VTYF`, of every region table together; `force_app` at a strict head;
the `vd` column of frames (`fr_commit`, `far_cons`); `fr_for`/`fr_open`/`fr_make_*` with
`FRCB`; `mk_app1`/`reapply`; the `CtOK` rows (all front end); the cell contents `G_P_*`;
`lv_eq`/`lvs_eq`, `lv_zero_where_zero`, `LF_ZERO`; `03_big.pk` (`bg_*`, `nat_pred`); the
u64 routines of `reduce_nat`; `pair_hit`/`pair_store` without eviction inside a record; the
mask-word/far-word equality of two frames (needs a canonical slot-list length); `VVD` and
hash-consing of `V_LAMTY` rows, `substm` at a `V_LAMTY`; `fr_open(n, f, 0)` where bit 0 is
clear; "no `V_LAMTY` id where a value is expected" (decision 15, an invariant to prove);
"a result of `whnf_core` is a λ-closure or neutral by tag"; "the head of a `V_APP` row is
neutral"; the Probe handlers (no table write undone, nested probes); `nm_boundary`'s `keep`
case across a record of another kind; the checkers of the other record kinds. Read but not
proved: everything else in section 10 (a reading is not a proof).

### 11.5 (d) Where L2 tests something the program does not, and can stop where the program goes on

1. `ioStep2` (`L2/IoVal`), after `whnf_core` at a thunk whose head evaluates to a thunk:
   `neutTag2` on the result. Never fails if "a result of `whnf_core` is a λ-closure or
   neutral by tag" (PROOF-ARCH 18.1, argued, not proved).
2. `ioStep2` at a spine: the head row must be a constant, variable, projection, sort or
   literal before it is typed. Never fails if "the head of a `V_APP` row is neutral" (true
   if every `mk_app` call has a head `apply_all` could not consume; not in `State.WF`).
3. `orgOf2` (`L2/Same`), used by `appV2` and `same2`: an origin is used only where
   `fvdOf frame ≤ vdOf value`. In `appV2` the program has no such test (11.4 first row);
   here L2 does not stop, it takes the other branch (the walk), and the tables differ.

4. `certsEnd2` (`L2/Iota`), where the recursor has indices: the residual of the constructor's
   type must be a fixed point of `whnf_core` (`K.fail .internal` otherwise); the program
   continues with the reduced value (`12_red.pk:641`). Never fails if the residual is the
   family applied to arguments (section 10).
5. `certsEnd2`: the residual's head must be a constant row, else the answer is `false`; the
   program compares the arguments of whatever row it has. Here L2 does not stop, it answers
   (ι does not fire): the outcomes differ only if the program's comparisons all succeed at
   a non-constant head, which the same fact excludes.
6. `certs2`: the level count of the major's head (11.4); L2 answers `false`, the program
   may go on.

Status of 1–3 on the Pancake side: the program now has the tests of 1 and 2 as
internal-error exits (nm-pancake f1aec1d, `13_tc.pk:700-707`, `:721-724`) and the depth test
of 3 at both readers (0f66a46): with them the texts agree there and nothing is assumed.
In 4 a failing test makes the L2 run fail, so `nm_modelL2` says nothing about a program run
that passes there; in 5 and 6 L2 declines where the program may fire. The Pancake proof
needs the facts of section 10, or the program gets the same tests (4: an internal error;
5, 6: `return 0`), which costs nothing on a well-formed environment. All other extra tests
of L2 (11.4: `neverPi`, the level counts of the guard) fail only where the program fails
too.
