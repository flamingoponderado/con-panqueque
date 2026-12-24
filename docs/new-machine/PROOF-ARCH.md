# PROOF-ARCH: how the new core is proved sound

Scope: the verified version of the environment machine of `PROTOTYPE-SPEC.md` Part C, for
theorem and plain-definition records, against con-leche's set model. Lean sources:
`ConPanqueque/NM/` (build: `lake build ConPanqueque.NM`; not imported by `ConPanqueque.lean`).
Status of what is proved is in section 8.

## 1. Layers

```
Pancake program
   │  (later)  Spec/SR technique of ConPanqueque/T, clock = fuel
L2 flat twin: ids, arrays, hash-consing, sp pool, masks as words, far lists, width limits
   │  (later)  data refinement, same control flow; success of L2 ⇒ success of L1
L1 abstract machine: inductive values, frames as lists, memo tables as finite maps, fuel
   │  soundness by ghost readback  rb : Val → Expr   (this work)
con-leche's set model: RedRow / ConvRow / InferRow  ⇒  ValueRows, PropRows
   │  NM/Sem.lean (done): thmStepSem, defnStepSem, CStep.inv
core_model:  Nonempty (EnvModel V (streamEnv ds)) ∧ no constant of type False
```

**L1 and L2 are not merged.** Reasons:

- The soundness argument is substitution algebra on trees (`instantiateList`, `mkAppN`,
  λ-telescopes). Hash-consing, the in-place extension of `sp`, `popcount` indexing of frame
  entries, far lists, `frc`/`ft`/`vt`/`ev`/`lc`/`cval` and every width limit are facts about a
  representation, none of them semantic. Mixing them would put an id-to-tree abstraction
  function under every model lemma.
- The existing chain has the same cut (flat twin in `AM` ⟶ pure con-leche by Theorem 1).
- L1 already carries the state that matters for soundness (memo tables keyed by values), so
  L1 and L2 have the same control flow and the L2 proof is a simulation without semantic
  content.

What L1 must get exactly right, because L2 can only refine it if it does:

- **Identity.** An L2 id denotes an L1 value injectively; id equality is structural
  equality in L1. So L1 makes the same trimming choices as the prototype (the mask is defined
  bit for bit, `NM/Mask.lean`), frames are canonical (a dropped slot is `dummy`, trailing
  `dummy` slots are removed), spines are flat.
- **Order of table reads and writes** for every table whose content is not a function of its
  key (`wcc`, `w`, `red`, `unf`, `ty`, `tyt`, `pos`, `neg`, `uf`, class flags, `org`,
  `guard_ok`). These are L1 state.
- Tables that memoise or intern a **pure total function** (`vt`, `ft`, `far_tab`, `frc`, `ev`,
  `lc`, `cval`, level and literal interning) do not exist in L1. L2 proves "entry = function
  value". `eval` is such a function (structural recursion, no fuel).
- **Failure.** L1 returns `none` where the prototype raises `ERR`; L2 may fail more often
  (capacity, `poison`). Refinement is stated on success only.

## 2. Modules

| module | content | state |
|---|---|---|
| `NM/Sem.lean` | fold glue, rows, `MachineSound`, `Core`, `core_model` | done (695 lines) |
| `NM/Subst.lean` | `instantiateList` on exact loose indices: congruence, closedness, append, λ-telescopes | done (249) |
| `NM/Value.lean` | `Inst`, `Val`, `Frame`, `rb`, `clos`, `Covers`, `Val.WF`, `rb_closed` | done (273) |
| `NM/Mask.lean` | `Mask`, `rng`, `nmask`, `nmask_sound`, `trimFor`, `trimFor_rb` | done (272) |
| `NM/Eval.lean` | `eval`, `evalSp`, `mkApp`, `eval_rb`, `eval_sound`, `eval_den` | done (315) |
| `NM/Step.lean` | `betaStep`, `zetaStep`, `deltaBody`, `projStep` and their rows | done (311) |
| `NM/Whnf0.lean` | pilot of the fuel induction: memo-free, ι-free cheap whnf-core | done (287) |
| `NM/Canon.lean` | `Val.beq`, `DecidableEq Val` | done (118); canonical forms, `vd`, `fresh` (PO-1) to do |
| `NM/Res.lean` | `Val.Res`, supports, resolution kept by `eval` and the steps, monotone | done (382) |
| `NM/Ok.lean` | `Val.Good`, `EvalRel`, the `eval`/`evalTop` fields of `MachineSound` | done (70) |
| `NM/Oracle.lean` | `Oracle`, `Oracle.Sound` (what whnf asks of inference and conversion), `PtRow`, `Goods` | done (110) |
| `NM/Iota.lean` | `certWalk`, `convAll`, `fireParams`, `iotaCerts`, `iotaFire` and `iotaFire_sound` (ι on a constructor major, case 3 certificates) | done (650) |
| `NM/State.lean` | machine state, monad, `Inv`, `stable`, `mono`, supports | to do |
| `NM/Whnf.lean` | `whnfCore`, `whnf`, `unfold` with memos | to do |
| `NM/Iota.lean`, `NM/Lit.lean` | ι (three cases, K, rescues), literal acceleration | to do |
| `NM/Infer.lean` | `infer`, `infer_val`, telescopes, projection typing, `V_LAMTY` | to do |
| `NM/Class.lean` | sort classes, proof flags, signature bits | to do |
| `NM/Conv.lean`, `NM/UF.lean` | conversion, pair caches, union-find with scopes | to do |
| `NM/Core.lean` | record driver, `nmCore : Core V`, final theorem | to do |

## 3. L1 data

- **Terms** are con-leche's `Expr`, free of `fvar` (an `fvar` node evaluates to `none`). A
  node's mask, range and level-parameter flag are functions of the term. No translation layer.
- **Universe instance** `Inst = (ps, us)`; the identity is `([], [])`. Levels are substituted
  only at `sort` and `const` leaves (`Level.subst`), exactly `Expr.instantiateLevelParams`.
- **Values** (`Val`): `dummy` (the prototype's id 0, only as a frame slot), `sort`, `lit`,
  `const c us`, `var l T`, `lam`/`pi` closures (node, instance, environment), `app head args`
  (N-ary), `proj s i subj`, `thunk` (node, instance, environment). `V_LAMTY` is not yet a
  constructor (section 7).
- **Frames**: instance plus a list of values by de Bruijn index.
- **Readback** `rb`: a closure reads back as `clos e i (rbs env) =
  (e.instantiateLevelParams i.ps i.us).instantiateList (rbs env) 0`, a spine as `mkAppN`, a
  variable as `.fvar l (rb T)`, `dummy` as `.sort .zero`. This is `Machine.rbClosure` of
  `Sem.lean`.

## 4. Invariants

1. **Value well-formedness** (`Val.WF`, proved preserved by everything so far): every
   closure's environment *covers* its node (each loose index has a slot that is not `dummy`),
   hereditarily, and `dummy` occurs only as a slot. Consequences: `rb v` is closed
   (`Val.rb_closed`), so `eval_instantiateList` applies; `eval`'s "loose bound variable" error
   is unreachable from the front door, whose guard `looseBVarsBounded 0` gives `Covers e []`.
2. **Readback rows.** Every operation's claim is a row of `Sem.lean` between readbacks:
   `eval`: syntactic identity `v.rb = fr.rb e`, hence `RedRow` by reflexivity; whnf, ι,
   projection, literals: `RedRow`; δ, ζ: `RedRowU`; conversion: `ConvRow`, upgraded to `EqRow`
   only as in SEMANTICS §3.4; inference: `InferRow`.
3. **Infer before use.** A `RedRow` speaks only where its subject is graded and not the
   point. Grading comes from `InferRow` (full grade) on the same readback. The state invariant
   records, per value, which grade has been established (`VF_FULL`, the `full` bit of `tyt`);
   no operation's row assumes grading, each row is conditional as in `RedSem`.
4. **Frame trimming** needs only that the mask over-approximates the loose indices
   (`nmask_sound`). Exactness of masks, and PO-34 (multi-binder frames equal step-by-step
   frames), are not needed: L1 builds the same frame the prototype builds, and the β row is
   proved for that frame directly (`betaStep_sound`, by `Red.betaSpine_sound` and
   `instantiateList_append`).
5. **N-ary spines.** `rb (mkApp f more) = mkAppN f.rb (rbs more)` for every `f`
   (`rb_mkApp`); sharing of `sp` words is invisible in L1. The shape invariant (head not `app`,
   `lam`, `thunk`; arguments not empty) is needed by L2 and by exhaustive case analysis, not
   by any row; it goes into `Val.Canon`.
6. **State invariant** `Inv env M st` (to do): each entry of each L1 table satisfies its row
   at `M`, its values are well formed, and its readbacks have support in `env` (`Supp`). Then
   `Core.stable` is `RedRow.agree`/`ConvRow.agree`/`EqRow.agree`/`InferRow.agree` and
   `Core.mono` is `constsResolve_mono`. Needed first: `Supp env v.rb` for well-formed values
   whose nodes resolve in `env` (add "nodes resolve" to `Val.WF`).
7. **Variables** (PO-1): `var l T` with `l ≥ vd T`; `fresh` picks `l = vd` of the frame. The
   rows are quantified over all `d` and all `σ` placing the subject's leaves, so the level
   discipline is needed only to open binders (`FvarsOk.open`, `Frame`), in inference and
   conversion.

## 5. Partiality: fuel

L1 operations that may loop take a fuel argument and return `none` when it runs out; all
mutually recursive operations decrease the same fuel. Claims are "success implies".

- Soundness is one induction on fuel over the conjunction of all operations' claims
  (`whnfCore_applyAll_sound` is the pilot). No admissibility side conditions, no fixpoint
  induction principle, and the monad may be any `StateT … (Except …)`.
- Refinement: the Pancake semantics is clocked and the existing twin's knot is indexed by a
  fuel level (`coreKnot : Nat → CoreFnsA`, `ConRon/Arena/Core.lean`), related to Pancake by
  `Spec` with "clock exhausted = stop". A terminating Pancake run with clock `c` is matched by
  L1 at fuel `c`: every L1 recursive call corresponds to at least one Pancake call.
- `partial_fixpoint` would need a CCPO structure on the state monad and a `knot_induct_sat`
  for a machine whose results depend on cache state; it buys fuel-free statements nobody needs,
  since `Core.Run` is a relation ("some fuel succeeds").
- The prototype's probe budget (`fuel`, `burn`) is different: it changes results. It is
  explicit L1 state, not the termination fuel.

Consequence for `Sem.lean`: `Core.run : … → Option St` became the relation `Core.Run`.

## 6. Target theorem

```lean
def nmCore (V) [SetTheory V] : Core V where
  St   := NM.State
  init := NM.State.empty
  Inv  := fun env M st => st.Inv env M
  Run  := fun env st cv value isThm st' =>
            ∃ fuel, NM.checkRecord fuel env cv value isThm st = .ok ((), st')
  stable := …   mono := …   init_inv := …
  sound  := …   -- HeaderGuards ∧ ValueGuards ∧ ValueRows m.M cv value ∧
                -- (isThm → PropRows m.M cv) ∧ Inv env m.M st'

theorem nm_model {ds env' st'} (h : CRun (nmCore V) pins Env.empty State.empty ds env' st') :
    Nonempty (EnvModel V (streamEnv ds)) ∧
    ∀ c ∈ (streamEnv ds).consts, c.toConstantVal.type = .const falseName [] → False :=
  core_model (nmCore V) h
```

`sound` is `rows_of_accepts` applied to per-operation statements of the shape of
`MachineSound`, each under `Inv` and returning `Inv`: "from a state satisfying `Inv`, on
well-formed inputs, a successful run returns well-formed outputs, the row, and a state
satisfying `Inv`". `MachineSound` as written has no such premises; its fields will be
instantiated by relations that include them (`K.Eval env e ps us vs v := Frame.WF … ∧ eval … =
some v`), or the structure will be restated over states. `checkRecord` is the driver of
PROTOTYPE-SPEC B.3 (`check_type`, `check_value`, `thm_is_prop`).

## 7. Milestones

Sizes are my estimates except where marked done.

| # | milestone | lines |
|---|---|---|
| M0 | fold glue (`Sem.lean`) | 695 done |
| M1 | substitution algebra, values, readback, masks, trimming, `eval` | 1109 done |
| M2 | β (multi-binder), ζ, δ, projection steps; pilot fuel induction | 598 done |
| M3 | canonical forms, decidable equality, `vd`, `fresh` | 0.5–0.8k |
| M4 | state, monad, `Inv`, `stable`, `mono`, supports | 1.5–2k |
| M5 | `whnfCore`, `whnf`, `unfold` with memos, projection-head unblocking | 0.8–1.2k |
| M6 | ι: general, K, case 3 with certificates, structure-η rescue, `Quot` | 2.5–3.5k |
| M7 | literals: Nat operations, literal vs constructor, String and ByteArray | 1–1.5k |
| M8 | inference: nodes, values, telescopes, projection typing and guard, `V_LAMTY` | 3–4k |
| M9 | sort classes, proof flags, signature bits | 1–1.5k |
| M10 | conversion: congruences, lazy δ, type-directed λ/η, proof irrelevance, η rules, pair caches | 4–6k |
| M11 | union-find with scopes | 1.5–2.5k |
| M12 | record driver, `nmCore`, `nm_model` | 0.6–1k |

Remaining: 17–24k lines. With M0–M2: 19–26k. A cache-free end-to-end theorem (M3, M5 without
memos, M8 and M10 without `V_LAMTY`, shortcuts and tables, M12) is about 8–10k and should come
first, as SEMANTICS §5 proposes.

Open design problems, in order of concern:

1. **`subst` (Part C §3.9, PO-18) reduces in argument position.** `subst_go` rebuilds a
   spine whose head was the replaced variable with `apply_all`, wherever that spine sits,
   including inside an argument of the type being substituted. The model justifies β only at
   a redex that is graded and not the point (`Red.beta_sound`); an argument may be a proof
   whose redex is the point, and then the reduct's value is unconstrained (SEMANTICS §2,
   "reduction in argument position"). At the head of a type β is fine (types are not the
   point). I have not found a true lemma that makes the nested case go through with the
   `WellDenoted` invariant alone. Remedies: (a) a value form for a suspended application of a
   value to values, so that `subst` is a pure substitution and
   `rb (subst t x a) = (rb t)[x := rb a]` syntactically; (b) no `subst`: re-infer the body
   with the argument bound; (c) a stronger per-value invariant ("fully inferred,
   hereditarily"). (a) or (b) change the prototype and need measuring. Not yet confirmed by a
   failed proof attempt; it follows from reading the pseudo-code.
2. **`V_LAMTY` has no readback of its own.** Its codomain is the inferred type of the body,
   computed on demand and stored in `vm.w`. In the pseudo-code a `V_LAMTY` occurs only as a
   whole type value, never inside a frame, a spine or a variable's type. Proposal: L1 keeps it
   outside `Val`, in a type `TVal = val v | lamTy closure`; "`e` has type `lamTy c`" means
   `e`'s readback is the closure's, and the content moves to `pi_dom`, `pi_cod` and
   `infer_val`. To be checked against conversion on `V_LAMTY` (3.11) before M8.
3. **Stuck detection by identity** (`hp != h`, `e1 != cur`) needs decidable equality on `Val`
   (nested inductive; by hand, M3).
4. **Supports** for cache survival (invariant 6) are not started.

## 8. Changes fed back to the prototype

### 8.1 `subst` must not reduce below the root (replaces the APP case of `subst_go`, §3.9)

Variant to prove (A), "raw spine":

- **What is built.** In `subst_go`, for `APP(h; a1..ak)` let `h' = go(h)`, `ai' = go(ai)`.
  If `h'` is not `V_LAM` and not `V_THUNK`: `mk_app(h', [a1'..ak'])` as today. Otherwise, and
  only when this `APP` is NOT the root value passed to `subst`: build the spine
  `raw_app(h'; a1'..ak')`, i.e. a `V_APP` whose head is the `V_LAM`/`V_THUNK` (hash-consed on
  head and arguments like any `V_APP`; if `h'` is itself a raw spine, extend it). No `apply`,
  no `whnf_core`, no β. At the root, `apply_all(h', args')` as today.
- **Readback.** Unchanged: `mkAppN (rb h') [rb a1' .. rb ak']`. With it
  `rb (subst t xc a) = (rb t)[xc := rb a]` holds syntactically below the root, and at the root
  up to one `RedRow` (β at the head of a type, which is never the point).
- **When it is forced.** A raw spine is "reducible by core": `core_step` gets the case
  `APP with head V_LAM or V_THUNK → some(apply_all(head, args))`, memoised in `wcc` like a
  thunk. Nothing else changes, provided every consumer that reads `head_of(v)` expecting a
  constant, variable or projection has passed `v` through `whnf_core` first. Places to check
  in the prototype: `unfoldable`/`unfold`, `iota`, `reduce_nat`, `lazy_delta`'s same-head
  comparison, `infer_val(APP)` (fine as is: `infer_val(V_LAM)` is the `V_LAMTY`),
  `fast_class`. Section 1.7's invariant "the head is never `V_LAM`/`V_THUNK`" becomes "except
  in raw spines, which only `subst` builds".
- L1 needs no new constructor: `Val.app` already admits any head and `rb_mkApp` holds for
  every head.

Cheaper to prove, possibly slower (B), "no `subst`": in `pi_cod(V_LAMTY w, x)` with
`x ≠ xc`, return `infer(body, open(body, frame(w), x), full = false)` (memoised by `tyt` on the
frame). Its row is the ordinary inference row at the actual frame; no substitution lemma on
values is needed at all. Cost: one inference of the body per distinct argument.

Neither is proved yet (unit 3 of stage 2).

### 8.2 Nothing else so far.

## 9. Status

Build: `lake build ConPanqueque.NM`, 0 errors, 0 `sorry`; axioms of every theorem below are
`propext`, `Classical.choice`, `Quot.sound`.

**Proved** (statements trimmed):

- `instantiateList_congr`: environments agreeing, with closed entries, at the loose indices of
  `e` give `e.instantiateList vs d = e.instantiateList ws d`.
- `instantiateList_closed`, `instantiateList_append`, `stripLams_instantiateList`,
  `hasLooseBVar_of_stripLams`, `bounded_of_noLoose`.
- `Val.rb_closed : v.WF → v.rb.looseBVarsBounded 0 = true`.
- `nmask_sound : e.hasLooseBVar i = true → (nmask e).keep i = true`; `lt_rng`.
- `trimFor_rb : fr.WF e → (trimFor e fr).rb e = fr.rb e`; `trimFor_WF`.
- `rb_mkApp : (mkApp f more).rb = Expr.mkAppN f.rb (rbs more)`; `WF_mkApp`.
- `eval_rb : fr.WF e → eval e fr = some v → v.rb = fr.rb e ∧ v.WF ∧ v.isDummy = false`.
- `eval_sound : … → RedRow M (fr.rb e) v.rb`.
- `eval_den : … → eval M φ σ ρ₀ v.rb = eval M (Level.substFn φ ps us) σ (instEList 0 (slot
  values) ρ₀) e`.
- `betaStep_sound : betaStep b inst env a rest = some (v, rest') → RedRow M (mkAppN (lam ty b
  inst env).rb (rbs (a :: rest))) (mkAppN v.rb (rbs rest'))`, with well-formedness of `v` and
  `rest'`.
- `zetaStep_sound : zetaStep v b fr = some r → RedRowU M (fr.rb (.letE ty v b)) r.rb`.
- `deltaBody_sound : deltaBody env c us = some body → RedRowU m.M (mkAppN (.const c us) xs)
  (mkAppN body.rb xs)`.
- `projStep_sound : projStep env s i c = some r → RedRow m.M (Val.proj s i c).rb r.rb`.
- `whnfCore_applyAll_sound`, `whnfCore_sound : whnfCore n env v = some r → RedRow m.M v.rb
  r.rb ∧ r.OK` (fragment: no memo, no ι, no literals).
- `Sem.lean` as before, with `Core.Run`.

Stage 2, unit 1 (done):

- `DecidableEq Val` from `Val.beq_iff : a.beq b = true ↔ a = b`.
- `Val.Res.rb : v.Res env → Res env v.rb`, `Val.Res.supp : v.Res env → Supp env v.rb`
  (with `leaves_res`, the induction SEMANTICS §5 risk 8 asked for), `Val.Res.mono`,
  `eval_res`, `betaStep_res`, `zetaStep_res`, `deltaBody_res`, `projStep_res`.
- `MachineSound` restated: `Machine.Ok`, every field takes `Ok` of its inputs and returns `Ok`
  of its outputs, the top entries take the guards; `rows_of_accepts`, `accepts_of_machine`,
  `core_model` unchanged in statement and still proved.
- `evalRel_sound`, `evalTop_sound`: the `eval` and `evalTop` fields for the concrete `eval`.

Stage 2, unit 2 (in progress): `iotaFire_sound` (ι on a constructor-headed major, all of
`Red.iota_sound`'s hypotheses discharged from the machine's checks, `EnvWF` and `Oracle.Sound`).

Stage 2, not started: the rest of unit 2 (ι, literals, `Quot`, lazy δ, full `whnf`), unit 3 (inference),
unit 4 (conversion), unit 5 (driver, `nm_model`). **Next unit: 2**, beginning with ι on a
constructor-headed major (`Red.iota_sound`, `IotaSound.lean:923`; its hypotheses have not yet
been compared with §3.7).

**Stated only:** nothing in Lean. Sections 4 (items 3, 6, 7), 6 and 7 of this note are plans.

**Differences from SEMANTICS.md and PROTOTYPE-SPEC.md**

- `Core.run` is the relation `Core.Run` (fuel).
- A dropped frame slot is the value `dummy`, as in the prototype (id 0), not an option; frames
  are lists with trailing `dummy` slots removed.
- `eval`'s strict branch builds the spine with `mkApp` on the evaluated head and arguments
  instead of going through `force_app`/`apply_all`. Same result, since the head is neither a
  λ-closure nor a thunk; it makes `eval` structurally recursive and total.
- `eval` on a `proj` node whose subject fails returns `none`; on an `fvar` node `none`.
- `clip` (the final AND with `2^rng − 1`) is applied at every composite node, `proj`
  included. If the prototype does not clip at `proj`, the two masks keep the same indices
  there; say so if the code differs elsewhere.
- `Whnf0` decides "the projection head is stuck" from the projection step's outcome, not from
  `hp != h`. The final machine follows the prototype.
- PO-34 and mask exactness are not proof obligations (section 4, item 4). PO-4 is
  `nmask_sound` plus `Covers`.
- **No change to the algorithm was forced by stage 1.** Two are anticipated and need the
  prototype's attention before M8: `subst` (problem 1) and the placement of `V_LAMTY`
  (problem 2).
