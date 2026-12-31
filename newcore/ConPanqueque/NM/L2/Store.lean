import ConPanqueque.NM.Eval
import ConPanqueque.NM.S.State

/-!
# NM/L2/Store: the flat stores of layer L2 and their abstraction to L1

Layer L2 names everything by an id (a `Nat` that the Pancake program holds in a 32-bit field):
nodes, values, frames, and the atoms (levels, level lists, names, literals, universe instances).
A store is an array of RECORDS whose fields are ids; a record is the decoded view of the
Pancake row (`docs/new-machine/L2-ARCH.md` §2 gives the row layouts).

* `Atoms`: the denotation of atom ids, as the level and name stores provide it.  Only its
  growth (`Atoms.Ext`) is used here; the operations are parameters of the engine (`L2/Eval`).
* `absN`: node id ↦ `Expr`; `NodesOK`: the invariant the ingest must establish (children below
  parents, derived fields `mask`, `lp`, `head` correct, hash-consed).
* `absV`, `absF`: value id ↦ `Val`, frame id ↦ `Frame`; `State.WF`: the store invariant.
* `State.Le`: growth.  `absN_ext`, `absV_le`, `absF_le`: every earlier id keeps its meaning.
* `internV`, `internF`: the hash-consing constructors, as "the index of the row equal to the
  key, else a new row" (the open-addressed table is a fact about the Pancake memory, discharged
  by `ConsModel.probe_correct`, and does not appear here).
-/

namespace NM.L2
open ConLeche

/-! ## Arrays -/

theorem lt_of_get {α : Type} {xs : Array α} {i : Nat} {x : α} (h : xs[i]? = some x) :
    i < xs.size := by
  by_cases hi : i < xs.size
  · exact hi
  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hi)] at h; exact nomatch h

theorem get_of_lt {α : Type} {xs : Array α} {i : Nat} (h : i < xs.size) : ∃ x, xs[i]? = some x :=
  ⟨xs[i], Array.getElem?_eq_getElem h⟩

theorem get_push_old {α : Type} {xs : Array α} {i : Nat} {x y : α} (h : xs[i]? = some x) :
    (xs.push y)[i]? = some x := by
  rw [Array.getElem?_push]
  have := lt_of_get h
  split
  · omega
  · exact h

theorem get_push_cases {α : Type} {xs : Array α} {i : Nat} {x y : α}
    (h : (xs.push y)[i]? = some x) : xs[i]? = some x ∨ (i = xs.size ∧ x = y) := by
  rw [Array.getElem?_push] at h
  split at h
  · rename_i hi; exact Or.inr ⟨hi, (Option.some.inj h).symm⟩
  · exact Or.inl h

/-- The index of the first element equal to `a`, counted from `k`. -/
def findIx {α : Type} [DecidableEq α] (a : α) : List α → Nat → Option Nat
  | [], _ => none
  | x :: xs, k => if x = a then some k else findIx a xs (k + 1)

theorem findIx_some {α : Type} [DecidableEq α] {a : α} : ∀ {l : List α} {k i : Nat},
    findIx a l k = some i → ∃ j, i = k + j ∧ l[j]? = some a
  | [], _, _, h => nomatch h
  | x :: xs, k, i, h => by
    rw [findIx] at h
    split at h
    · rename_i hx
      exact ⟨0, by simpa using (Option.some.inj h).symm, by simp [hx]⟩
    · obtain ⟨j, hj, hg⟩ := findIx_some h
      exact ⟨j + 1, by omega, by simpa using hg⟩

theorem findIx_none {α : Type} [DecidableEq α] {a : α} : ∀ {l : List α} {k : Nat},
    findIx a l k = none → a ∉ l
  | [], _, _ => by simp
  | x :: xs, k, h => by
    rw [findIx] at h
    split at h
    · exact nomatch h
    · rename_i hx
      intro hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hx rfl
      · exact findIx_none h hm

/-! ## Atoms -/

/-- The denotations of atom ids.  `nl`, `nls`, `nin` bound the ids in use, `litR` says which
literals `(kind, id)` are in use; names are not created by the functions of this unit. -/
structure Atoms where
  nl : Nat
  lvl : Nat → Level
  nls : Nat
  lvls : Nat → List Level
  nin : Nat
  inst : Nat → Inst
  name : Nat → Name
  lit : Nat → Nat → Literal
  litR : Nat → Nat → Prop

/-- Growth of the atom stores: ids in use keep their denotation. -/
structure Atoms.Ext (a a' : Atoms) : Prop where
  nl : a.nl ≤ a'.nl
  lvl : ∀ i, i < a.nl → a'.lvl i = a.lvl i
  nls : a.nls ≤ a'.nls
  lvls : ∀ i, i < a.nls → a'.lvls i = a.lvls i
  nin : a.nin ≤ a'.nin
  inst : ∀ i, i < a.nin → a'.inst i = a.inst i
  name : a'.name = a.name
  lit : ∀ k x, a.litR k x → a'.litR k x ∧ a'.lit k x = a.lit k x

theorem Atoms.Ext.refl (a : Atoms) : a.Ext a :=
  ⟨Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, fun _ _ => rfl,
    rfl, fun _ _ h => ⟨h, rfl⟩⟩

theorem Atoms.Ext.trans {a b c : Atoms} (h1 : a.Ext b) (h2 : b.Ext c) : a.Ext c where
  nl := Nat.le_trans h1.nl h2.nl
  lvl i hi := by rw [h2.lvl i (Nat.lt_of_lt_of_le hi h1.nl), h1.lvl i hi]
  nls := Nat.le_trans h1.nls h2.nls
  lvls i hi := by rw [h2.lvls i (Nat.lt_of_lt_of_le hi h1.nls), h1.lvls i hi]
  nin := Nat.le_trans h1.nin h2.nin
  inst i hi := by rw [h2.inst i (Nat.lt_of_lt_of_le hi h1.nin), h1.inst i hi]
  name := by rw [h2.name, h1.name]
  lit k x h :=
    have ⟨a1, a2⟩ := h1.lit k x h
    have ⟨b1, b2⟩ := h2.lit k x a1
    ⟨b1, b2.trans a2⟩

/-- Instance id `0` is the identity instance; level-list id `0` is the empty list. -/
structure Atoms.OK (a : Atoms) : Prop where
  nin : 0 < a.nin
  inst0 : a.inst 0 = Inst.id
  nls : 0 < a.nls
  lvls0 : a.lvls 0 = []

theorem Atoms.OK.ext {a a' : Atoms} (h : a.OK) (hx : a.Ext a') : a'.OK :=
  ⟨Nat.lt_of_lt_of_le h.nin hx.nin, by rw [hx.inst 0 h.nin, h.inst0],
    Nat.lt_of_lt_of_le h.nls hx.nls, by rw [hx.lvls 0 h.nls, h.lvls0]⟩

/-- The atom stores are hash-consed.  (`name` is a ghost function on all ids; the store's
denotation is extended injectively outside its range.) -/
structure Atoms.Inj (a : Atoms) : Prop where
  lvl : ∀ (i j : Nat), i < a.nl → j < a.nl → a.lvl i = a.lvl j → i = j
  lvls : ∀ (i j : Nat), i < a.nls → j < a.nls → a.lvls i = a.lvls j → i = j
  inst : ∀ (i j : Nat), i < a.nin → j < a.nin → a.inst i = a.inst j → i = j
  name : ∀ (i j : Nat), a.name i = a.name j → i = j
  lit : ∀ (k x k' x' : Nat), a.litR k x → a.litR k' x' → a.lit k x = a.lit k' x' → k = k' ∧ x = x'

/-! ## Nodes -/

/-- A node row, decoded: `tag` and the fields `a`, `b`, `c` of the 16-byte node.  In `app` the
third field is the head node of the spine. -/
inductive NRec where
  | bvar (i : Nat)
  | sort (l : Nat)
  | const (c ls : Nat)
  | app (f x head : Nat)
  | lam (ty b : Nat)
  | pi (ty b : Nat)
  | letE (ty v b : Nat)
  | lit (kind x : Nat)
  | proj (s i e : Nat)
  deriving DecidableEq

/-- A node with its derived data: the mask word and the level-parameter flag. -/
structure NEnt where
  row : NRec
  mask : Mask
  /-- the lower bound of the indices from 63 on -/
  far : Nat
  lp : Bool

/-- The node ids a row refers to. -/
def NRec.kids : NRec → List Nat
  | .app f x _ => [f, x]
  | .lam ty b => [ty, b]
  | .pi ty b => [ty, b]
  | .letE ty v b => [ty, v, b]
  | .proj _ _ e => [e]
  | _ => []

/-- The atom ids of a row are in use. -/
def NRec.AtomsOK (a : Atoms) : NRec → Prop
  | .sort l => l < a.nl
  | .const _ ls => ls < a.nls
  | .lit k x => a.litR k x
  | _ => True

/-- One row, given the denotation of the node ids it refers to. -/
def absNRow (a : Atoms) (g : Nat → Expr) : NRec → Expr
  | .bvar i => .bvar i
  | .sort l => .sort (a.lvl l)
  | .const c ls => .const (a.name c) (a.lvls ls)
  | .app f x _ => .app (g f) (g x)
  | .lam ty b => .lam (g ty) (g b)
  | .pi ty b => .forallE (g ty) (g b)
  | .letE ty v b => .letE (g ty) (g v) (g b)
  | .lit k x => .lit (a.lit k x)
  | .proj s i e => .proj (a.name s) i (g e)

/-- **The term of a node id.**  (An id out of range, or a child not below its parent, reads as
`sort 0`; `NodesOK` excludes both.) -/
def absN (a : Atoms) (ns : Array NEnt) (n : Nat) : Expr :=
  match ns[n]? with
  | none => .sort .zero
  | some e => absNRow a (fun m => if _h : m < n then absN a ns m else .sort .zero) e.row
termination_by n

theorem absNRow_congr {a : Atoms} {g g' : Nat → Expr} {r : NRec}
    (h : ∀ m ∈ r.kids, g m = g' m) : absNRow a g r = absNRow a g' r := by
  cases r <;> simp_all [absNRow, NRec.kids]

theorem absN_eq {a : Atoms} {ns : Array NEnt} {n : Nat} {e : NEnt}
    (hk : ∀ m ∈ e.row.kids, m < n) (h : ns[n]? = some e) :
    absN a ns n = absNRow a (absN a ns) e.row := by
  rw [absN]
  simp only [h]
  exact absNRow_congr fun m hm => by simp [hk m hm]

/-- **The node-store invariant** (what the ingest establishes and the engine assumes). -/
structure NodesOK (a : Atoms) (ns : Array NEnt) : Prop where
  kids : ∀ (n : Nat) (e : NEnt), ns[n]? = some e → ∀ m ∈ e.row.kids, m < n
  atoms : ∀ (n : Nat) (e : NEnt), ns[n]? = some e → e.row.AtomsOK a
  mask : ∀ (n : Nat) (e : NEnt), ns[n]? = some e → e.mask = nmask (absN a ns n)
  far : ∀ (n : Nat) (e : NEnt), ns[n]? = some e → e.far = nfar (absN a ns n)
  lp : ∀ (n : Nat) (e : NEnt), ns[n]? = some e → e.lp = (absN a ns n).hasLevelParam
  head : ∀ (n : Nat) (e : NEnt) (f x h : Nat), ns[n]? = some e → e.row = .app f x h →
    h < n ∧ absN a ns h = (absN a ns f).getAppFn
  nodup : ∀ (n m : Nat) (e e' : NEnt), ns[n]? = some e → ns[m]? = some e' → e.row = e'.row →
    n = m

theorem NRec.AtomsOK.ext {a a' : Atoms} {r : NRec} (h : r.AtomsOK a) (hx : a.Ext a') :
    r.AtomsOK a' := by
  cases r with
  | sort l => exact Nat.lt_of_lt_of_le h hx.nl
  | const c ls => exact Nat.lt_of_lt_of_le h hx.nls
  | lit k x => exact (hx.lit k x h).1
  | _ => trivial

theorem absNRow_ext {a a' : Atoms} {g g' : Nat → Expr} {r : NRec} (hx : a.Ext a')
    (hr : r.AtomsOK a) (hg : ∀ m ∈ r.kids, g' m = g m) : absNRow a' g' r = absNRow a g r := by
  cases r with
  | bvar i => rfl
  | sort l => simp only [absNRow]; rw [hx.lvl l hr]
  | const c ls => simp only [absNRow]; rw [hx.lvls ls hr, hx.name]
  | app f x h =>
    simp only [absNRow]; rw [hg f (by simp [NRec.kids]), hg x (by simp [NRec.kids])]
  | lam ty b =>
    simp only [absNRow]; rw [hg ty (by simp [NRec.kids]), hg b (by simp [NRec.kids])]
  | pi ty b =>
    simp only [absNRow]; rw [hg ty (by simp [NRec.kids]), hg b (by simp [NRec.kids])]
  | letE ty v b =>
    simp only [absNRow]
    rw [hg ty (by simp [NRec.kids]), hg v (by simp [NRec.kids]), hg b (by simp [NRec.kids])]
  | lit k x => simp only [absNRow]; rw [(hx.lit k x hr).2]
  | proj s i e => simp only [absNRow, hx.name]; rw [hg e (by simp [NRec.kids])]

/-- **Nodes keep their terms** when the atom stores and the node store grow. -/
theorem absN_ext {a a' : Atoms} {ns ns' : Array NEnt} (hok : NodesOK a ns) (hx : a.Ext a')
    (hp : ∀ (n : Nat) (e : NEnt), ns[n]? = some e → ns'[n]? = some e) :
    ∀ (n : Nat) (e : NEnt), ns[n]? = some e → absN a' ns' n = absN a ns n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro e h
    rw [absN_eq (hok.kids n e h) (hp n e h), absN_eq (hok.kids n e h) h]
    refine absNRow_ext hx (hok.atoms n e h) fun m hm => ?_
    have hmn := hok.kids n e h m hm
    obtain ⟨e', he'⟩ := get_of_lt (Nat.lt_trans hmn (lt_of_get h))
    exact ih m hmn e' he'

theorem NodesOK.ext {a a' : Atoms} {ns : Array NEnt} (hok : NodesOK a ns) (hx : a.Ext a') :
    NodesOK a' ns where
  kids := hok.kids
  atoms n e h := (hok.atoms n e h).ext hx
  mask n e h := by rw [absN_ext hok hx (fun _ _ h => h) n e h]; exact hok.mask n e h
  far n e h := by rw [absN_ext hok hx (fun _ _ h => h) n e h]; exact hok.far n e h
  lp n e h := by rw [absN_ext hok hx (fun _ _ h => h) n e h]; exact hok.lp n e h
  head n e f x hd h hr := by
    obtain ⟨h1, h2⟩ := hok.head n e f x hd h hr
    have hf : f < n := hok.kids n e h f (by rw [hr]; simp [NRec.kids])
    obtain ⟨e1, he1⟩ := get_of_lt (Nat.lt_trans h1 (lt_of_get h))
    obtain ⟨e2, he2⟩ := get_of_lt (Nat.lt_trans hf (lt_of_get h))
    rw [absN_ext hok hx (fun _ _ h => h) hd e1 he1, absN_ext hok hx (fun _ _ h => h) f e2 he2]
    exact ⟨h1, h2⟩
  nodup := hok.nodup

/-! ## Values and frames -/

/-- A value row, decoded.  Row `0` is `none` (id `0` is "no value", the `dummy` of L1).  In
`app` the arguments are the slice of the spine pool the row points to. -/
inductive VRec where
  | none
  | sort (l : Nat)
  | lit (kind x : Nat)
  | const (c ls : Nat)
  | var (lvl ty : Nat)
  | lam (n f : Nat)
  | pi (n f : Nat)
  | app (head : Nat) (args : List Nat)
  | proj (s i subj : Nat)
  | thunk (n f : Nat)
  deriving DecidableEq

/-- A frame row, decoded: the instance id and the slots by de Bruijn index (`0` = no binding);
`L2-ARCH.md` §2.3 gives the packing into mask word, entries and far list. -/
structure FRec where
  inst : Nat
  slots : List Nat
  deriving DecidableEq

/-- **The key of a type memo.**  A value id (a row that is not a thunk or a closure), or a node
under a trimmed frame: `T_TYT`'s key `frame << 32 | node`, which L1 reads as the thunk of the
node over the frame, the closure for a `λ`/`∀` node (`NM.nodeKey`).  No value row is created
for a node key. -/
inductive TKey where
  | val (v : Nat)
  | node (n f : Nat)
  deriving DecidableEq

/-- **A type as inference returns it** (`NM.TVal`): a value id, or the type of the λ-closure
of node `n` over frame `f` (a `V_LAMTY` row `(n, f)`).  L2a keeps the two apart by
construction, as L1 does: no `T2.lamTy` is ever a value id (L2-ARCH 9.6 item 5). -/
inductive T2 where
  | val (v : Nat)
  | lamTy (n f : Nat)
  deriving DecidableEq

/-- The origin of a λ-type (`NM.Pend`; the walk's `og` block and `T_TYO`): the ROOT λ-type as
its node and frame (the `V_LAMTY` id `w0` of the block) and the pending substitution as (level,
value id) pairs, newest first.  L1's origin holds the root's slots only; the node is the node
of the type the origin belongs to, which the walk tests (`L2/Walk.lean`). -/
abbrev Pend2 := Option (Nat × Nat × List (Nat × Nat))

/-- **The tables that are L1 state** (`NM/S/State.lean`, `St`), on ids; `L2/Tab.lean` relates
them to an L1 state (`TRel`).

* `wcc`, `w`, `red`: the memo columns of the value rows (`VWCC`, `VW`, `VRED`), as association
  lists in write order (newest first), like L1's.
* `tyio`, `tyf`, `chk`: the type memos (cheap grade; full grade with the origin of a λ-type;
  the verdicts of `check_lam` keyed by (λ node, its frame, the reduced type)), L1's tables of
  the same names; keys are `TKey`s (`L2/TyKey.lean`).
* `unf`: the column `VUNF` of a constant value: the body it unfolds to.  Not an L1 table (it
  memoises the pure `deltaBody`); it lives here because its row needs the environment, which
  the table relation of `L2/Tab.lean` has and the invariant of `eval`'s tables has not.

The origin column's history, which the simulation of the stateful functions needs (one snapshot
per point where L1 applies its `Policy`), is not state: it is in the outcome of the monad `K`
(`L2/Tab.lean`). -/
structure Tabs where
  wcc : List (Nat × Nat) := []
  w : List (Nat × Nat) := []
  red : List (Nat × Nat) := []
  unf : List (Nat × Nat) := []
  /-- the domains of `∀` values and of λ-types (`pi_dom`, `13_tc.pk`): in the program the word
  `VWCC` of the row, which `whnf_core` does not use at these rows -/
  dom : List (T2 × Nat) := []
  tyio : List (TKey × Nat) := []
  tyf : List (TKey × (T2 × Pend2)) := []
  chk : List (((Nat × Nat) × Nat) × Bool) := []
  /-- positive pair cache (`T_POS` with `PDB`, `T_PX`): (a, b) ↦ untyped or the type id -/
  pos : List ((Nat × Nat) × Option Nat) := []
  /-- negative pair cache (`T_NEG`) -/
  neg : List ((Nat × Nat) × Option Nat) := []
  /-- the pairs whose closure-congruence attempt is running (`SIPB[0 .. G_SIPN)`) -/
  sip : List (Nat × Nat) := []
  /-- the `is_proof` memo (`VF_PRF` with the verdict bit) -/
  prf : List (Nat × Bool) := []
  /-- the memo of the projection guard (`T_GUARD`): (head value, field) of a guard that ran to
  its end (the Pancake key is `head << 32 | field + 1`, the value `1 + may`: read as nonzero) -/
  guard : List (Nat × Nat) := []

/-- The tables `eval` reads and writes (`L2/Eval.lean` gives their invariant, `State.COK`).
Each memoises a pure function of ids; none is part of the store invariant `State.WF`.

* `ev` (`T_EV`): (trimmed frame, application node) ↦ the value of the strict application.  A
  growing table: an entry is never dropped inside a region.
* `lc` (`LCB`, direct-mapped): slot ↦ ((instance, node), value) for a sort or constant node; the
  FIRST entry of a slot is the slot's content (a write to a slot hides the entry before it).
* `cval` (`CVB`): constant id ↦ the value of the constant without levels.
* `org` (the `org` column of the value rows): value ↦ (trimmed frame, node) of the first strict
  application that evaluated to it; written once per value. -/
structure Caches where
  ev : List ((Nat × Nat) × Nat) := []
  lc : List (Nat × ((Nat × Nat) × Nat)) := []
  cval : List (Nat × Nat) := []
  org : List (Nat × (Nat × Nat)) := []
  t : Tabs := {}

/-- A recursor rule, decoded (32 B at `RLB + (r << 5)`): the constructor's id, the number of
fields, the node of the right-hand side under its `rP + nfields` lambdas (`RBODY`). -/
structure RuleEnt where
  ctor : Nat
  nfields : Nat
  body : Nat
  /-- `RFIRE`: the firing mode (0 plain, 1 nested, 2 levels) -/
  fire : Nat := 0
  /-- `RLVLS`: the stored comparand levels of a rule that is not plain (a level-list id) -/
  lvls : Nat := 0
  /-- the pins of a nested rule (`CX[RPINOFF .. RPINOFF + RPINLEN)`): node ids -/
  pins : List Nat := []

/-- **A row of the constant table**, decoded (`CIB + (c << 7)`, `00_defs.pk`): what the engine
reads of a constant.  The id of a constant is its NAME id.

* `kind`: `CKIND` (`K_NONE` 0, `K_AX` 1, `K_DEFN` 2, `K_THM` 3, `K_IND` 4, `K_CTOR` 5,
  `K_REC` 6).
* `lps`: the names of the level-parameter list `CLPS` (a list id of the level store in Pancake;
  L2a holds the names, as it holds lists of ids in a spine row); `nlps` = `CNLPS`.
* `ty`, `val`: the type node and the value node (`CTY`, `CVAL`).
* `arity`: `CARITY`, the number of leading `∀` of the type node.
* `tbl`: the projection table of a structure (`CF_TBL`): `CTCTOR`, `CTNP`, `CTNF`, and the
  length of the list `CTLPS`.
* `cnp`: `CCNP`, a constructor's number of parameters; `cnf`: `CCNF`, its number of fields.
* `mi`, `rp`, `rules`: a recursor's major index `CMI`, rule prefix `CRP`, and its rules
  (`CRULES`, `CNRULES`). -/
structure CEnt where
  kind : Nat := 0
  lps : List Name := []
  nlps : Nat := 0
  ty : Nat := 0
  val : Nat := 0
  arity : Nat := 0
  tbl : Option (Nat × Nat × Nat × Nat) := none
  cnp : Nat := 0
  cnf : Nat := 0
  mi : Nat := 0
  rp : Nat := 0
  rules : List RuleEnt := []
  /-- `CRANK`: the rank of a definition's hint (`none` = an abbreviation, the highest) -/
  rank : Option Nat := none
  /-- `CF_REGULAR` -/
  reg : Bool := false
  /-- `CF_ETA`: an inductive with structure η -/
  eta : Bool := false
  /-- `CINDUCT`: a constructor's family -/
  induct : Nat := 0
  /-- bit 2 of `CFLAGS`: an inductive whose sort is never zero -/
  nz : Bool := false
  /-- `CRESSORT`: the level id of the sort under the type's leading `∀` (`none` = `NONE32`) -/
  res : Option Nat := none
  /-- `CTBODIES`: a structure's field-type body nodes, by field -/
  bodies : List Nat := []
  /-- `CNPARAMS`, `CNIDX`: an inductive's parameter and index counts -/
  inp : Nat := 0
  nidx : Nat := 0
  /-- `CF_ISK`: a recursor with the K rule -/
  isk : Bool := false
  /-- `CCTORS`, `CNCTORS`: an inductive's constructors -/
  cts : List Nat := []

/-- The constant table: constant (name) id ↦ row. -/
abbrev CTab := Nat → CEnt

/-- The cells of the literal reductions (`reduce_nat`, `12_red.pk`): the flags `G_NATLIT`,
`G_BYTELIT` and the ids `G_P_BOOL_TRUE`, `G_P_BOOL_FALSE`.  (The other `G_P_*` cells are
compared with a constant id; L2a compares the NAMES of the ids, which is the same test where
names are hash-consed.) -/
structure LitCfg where
  natLit : Bool := false
  byteLit : Bool := false
  boolTrue : Nat := 0
  boolFalse : Nat := 0
  /-- `G_STRLIT` with the table test of `str_type`; the same for byte arrays. -/
  strOk : Bool := false
  bytesOk : Bool := false
  /-- The constants `Nat`, `String`, `ByteArray` (`G_P_NAT`, …). -/
  natTy : Nat := 0
  strTy : Nat := 0
  bytesTy : Nat := 0
  /-- The guard of the old string-literal rule (`one_sided`: `G_STRLIT`, `str_table_ok()` and
  the three kind tests), as one stored boolean. -/
  ofList : Bool := false
  /-- The constants of the constructor forms of literals (`G_P_CHAR`, `G_P_CHAR_OFNAT`,
  `G_P_LIST_NIL`, `G_P_LIST_CONS`, `G_P_STRING_OFLIST`, `G_P_UINT8`, `G_P_UINT8_OFNAT`,
  `G_P_ARRAY_MK`). -/
  charC : Nat := 0
  charOfNat : Nat := 0
  listNil : Nat := 0
  listCons : Nat := 0
  strOfList : Nat := 0
  uint8 : Nat := 0
  uint8OfNat : Nat := 0
  arrayMk : Nat := 0
  /-- `G_P_NAT_ZERO`, `G_P_NAT_SUCC` -/
  natZero : Nat := 0
  natSucc : Nat := 0

/-- **The L2 state**: the stores, the tables of `eval` and of the stateful machine, and the
constant table `ct`.  The engine only READS `ct` (`State.Le.ct`); it grows between records, in
the record driver.  Its relation to the L1 environment is `CtOK` (`L2/Tab.lean`). -/
structure State where
  atoms : Atoms
  nodes : Array NEnt
  vals : Array VRec
  frames : Array FRec
  c : Caches := {}
  ct : CTab := fun _ => {}
  cfg : LitCfg := {}

/-- The slots of a frame id. -/
def kidsF (fs : Array FRec) (f : Nat) : List Nat :=
  match fs[f]? with
  | some fr => fr.slots
  | none => []

/-- The value ids a row refers to, directly or through its frame. -/
def VRec.kids (fs : Array FRec) : VRec → List Nat
  | .var _ ty => [ty]
  | .lam _ f => kidsF fs f
  | .pi _ f => kidsF fs f
  | .app h args => h :: args
  | .proj _ _ v => [v]
  | .thunk _ f => kidsF fs f
  | _ => []

/-- A frame id's instance and environment, given the denotation of value ids. -/
def absEnv (a : Atoms) (fs : Array FRec) (g : Nat → Val) (f : Nat) : Inst × List Val :=
  match fs[f]? with
  | some fr => (a.inst fr.inst, fr.slots.map g)
  | none => (Inst.id, [])

/-- One value row, given the denotation of the value ids it refers to. -/
def absRow (a : Atoms) (ns : Array NEnt) (fs : Array FRec) (g : Nat → Val) : VRec → Val
  | .none => .dummy
  | .sort l => .sort (a.lvl l)
  | .lit k x => .lit (a.lit k x)
  | .const c ls => .const (a.name c) (a.lvls ls)
  | .var l ty => .var l (g ty)
  | .lam n f =>
    match absN a ns n with
    | .lam ty b => .lam ty b (absEnv a fs g f).1 (absEnv a fs g f).2
    | _ => .dummy
  | .pi n f =>
    match absN a ns n with
    | .forallE ty b => .pi ty b (absEnv a fs g f).1 (absEnv a fs g f).2
    | _ => .dummy
  | .app h args => .app (g h) (args.map g)
  | .proj s i v => .proj (a.name s) i (g v)
  | .thunk n f => .thunk (absN a ns n) (absEnv a fs g f).1 (absEnv a fs g f).2

/-- **The value of a value id** (`absV s 0 = dummy` under `State.WF`). -/
def absV (s : State) (id : Nat) : Val :=
  match s.vals[id]? with
  | none => .dummy
  | some r =>
    absRow s.atoms s.nodes s.frames (fun x => if _h : x < id then absV s x else .dummy) r
termination_by id

/-- **The frame of a frame id.** -/
def absF (s : State) (f : Nat) : Frame :=
  ⟨(absEnv s.atoms s.frames (absV s) f).1, (absEnv s.atoms s.frames (absV s) f).2⟩

theorem kidsF_of {fs : Array FRec} {f : Nat} {fr : FRec} (h : fs[f]? = some fr) :
    kidsF fs f = fr.slots := by
  simp [kidsF, h]

theorem absEnv_of {a : Atoms} {fs : Array FRec} {g : Nat → Val} {f : Nat} {fr : FRec}
    (h : fs[f]? = some fr) : absEnv a fs g f = (a.inst fr.inst, fr.slots.map g) := by
  simp [absEnv, h]

theorem absF_of {s : State} {f : Nat} {fr : FRec} (h : s.frames[f]? = some fr) :
    absF s f = ⟨s.atoms.inst fr.inst, fr.slots.map (absV s)⟩ := by
  simp [absF, absEnv_of h]

theorem absEnv_congr {a : Atoms} {fs : Array FRec} {g g' : Nat → Val} {f : Nat}
    (h : ∀ x ∈ kidsF fs f, g x = g' x) : absEnv a fs g f = absEnv a fs g' f := by
  unfold absEnv kidsF at *
  cases hf : fs[f]? with
  | none => rfl
  | some fr =>
    rw [hf] at h
    simp only
    rw [List.map_congr_left h]

theorem absRow_congr {a : Atoms} {ns : Array NEnt} {fs : Array FRec} {g g' : Nat → Val}
    {r : VRec} (h : ∀ x ∈ r.kids fs, g x = g' x) : absRow a ns fs g r = absRow a ns fs g' r := by
  cases r with
  | var l ty => simp only [absRow]; rw [h ty (by simp [VRec.kids])]
  | lam n f => simp only [absRow]; rw [absEnv_congr (g := g) (g' := g') h]
  | pi n f => simp only [absRow]; rw [absEnv_congr (g := g) (g' := g') h]
  | thunk n f => simp only [absRow]; rw [absEnv_congr (g := g) (g' := g') h]
  | app hd args =>
    simp only [absRow]
    rw [h hd (by simp [VRec.kids]),
      List.map_congr_left fun x hx => h x (by simp [VRec.kids, hx])]
  | proj s i v => simp only [absRow]; rw [h v (by simp [VRec.kids])]
  | _ => rfl

theorem absV_eq {s : State} {id : Nat} {r : VRec} (hk : ∀ x ∈ r.kids s.frames, x < id)
    (h : s.vals[id]? = some r) : absV s id = absRow s.atoms s.nodes s.frames (absV s) r := by
  rw [absV]
  simp only [h]
  exact absRow_congr fun x hx => by simp [hk x hx]

/-! ## The store invariant -/

/-- A canonical slot list: no trailing empty slot.  The program holds a frame as a mask word,
the entries present and a far list (`L2/Pack`), which cannot tell a slot list from the same list
with empty slots after it; hash-consing on the packed form is hash-consing on `FRec` only for
canonical lists (`fPack_inj`). -/
def NoTrail (xs : List Nat) : Prop := xs.getLast? ≠ some 0

theorem NoTrail.nil : NoTrail [] := by simp [NoTrail]

theorem NoTrail.tail {x : Nat} {xs : List Nat} (h : NoTrail (x :: xs)) : NoTrail xs := by
  cases xs with
  | nil => simp [NoTrail]
  | cons y ys => simpa [NoTrail, List.getLast?_cons_cons] using h

theorem NoTrail.cons {x : Nat} {xs : List Nat} (h : NoTrail xs) (hx : xs = [] → x ≠ 0) :
    NoTrail (x :: xs) := by
  cases xs with
  | nil => simpa [NoTrail] using hx rfl
  | cons y ys => simpa [NoTrail, List.getLast?_cons_cons] using h

/-- A slot list without an empty slot is canonical. -/
theorem NoTrail.of_pos : ∀ {xs : List Nat}, (∀ x ∈ xs, 0 < x) → NoTrail xs
  | [], _ => NoTrail.nil
  | x :: _xs, h =>
    (NoTrail.of_pos fun y hy => h y (List.mem_cons_of_mem _ hy)).cons fun _ =>
      Nat.pos_iff_ne_zero.mp (h x List.mem_cons_self)

def VRec.isApp : VRec → Bool
  | .app _ _ => true
  | _ => false

/-- The frame of a row exists and its slots are below the row. -/
def FrOK (s : State) (id f : Nat) : Prop :=
  ∃ fr, s.frames[f]? = some fr ∧ ∀ x ∈ fr.slots, x < id

/-- An application or a `let` node: the nodes a thunk row suspends (`eval` of `11_eval.pk`
makes a thunk of nothing else, and `substm` keeps the node). -/
def NRec.isAL : NRec → Bool
  | .app .. => true
  | .letE .. => true
  | _ => false

/-- A well-formed row at `id`: what it refers to exists, and value ids are below `id`; a spine
is canonical (it has an argument, and its head is not a spine: `mk_app` extends, never nests). -/
def RowOK (s : State) (id : Nat) : VRec → Prop
  | .none => id = 0
  | .sort l => l < s.atoms.nl
  | .lit k x => s.atoms.litR k x
  | .const _ ls => ls < s.atoms.nls
  | .var _ ty => 0 < ty ∧ ty < id
  | .lam n f => (∃ e ty b, s.nodes[n]? = some e ∧ e.row = .lam ty b) ∧ FrOK s id f
  | .pi n f => (∃ e ty b, s.nodes[n]? = some e ∧ e.row = .pi ty b) ∧ FrOK s id f
  | .app h args => ((0 < h ∧ h < id) ∧ ∀ x ∈ args, 0 < x ∧ x < id) ∧ args ≠ [] ∧
      ∃ rh, s.vals[h]? = some rh ∧ rh.isApp = false
  | .proj _ _ v => 0 < v ∧ v < id
  | .thunk n f => (∃ e, s.nodes[n]? = some e ∧ e.row.isAL = true) ∧ FrOK s id f

/-- **The store invariant.**  `vnodup`, `fnodup`: the stores are hash-consed. -/
structure State.WF (s : State) : Prop where
  atoms : s.atoms.OK
  nodes : NodesOK s.atoms s.nodes
  v0 : s.vals[0]? = some .none
  rows : ∀ (id : Nat) (r : VRec), s.vals[id]? = some r → RowOK s id r
  frames : ∀ (f : Nat) (fr : FRec), s.frames[f]? = some fr →
    fr.inst < s.atoms.nin ∧ ∀ x ∈ fr.slots, x < s.vals.size
  vnodup : ∀ (i j : Nat) (r : VRec), s.vals[i]? = some r → s.vals[j]? = some r → i = j
  fnodup : ∀ (i j : Nat) (r : FRec), s.frames[i]? = some r → s.frames[j]? = some r → i = j
  /-- every stored slot list is canonical (what `fr_commit`'s packed key needs: L2b) -/
  fcanon : ∀ (f : Nat) (fr : FRec), s.frames[f]? = some fr → NoTrail fr.slots

/-- **Growth**: atoms grow, the three stores are extended at the end, and what the memo
columns `wcc` and `w` hold for a key stays (a column of a value is written once, or again with
the same id: `putWcc2`, `putW2` of `L2/Tab.lean`). -/
structure State.Le (s s' : State) : Prop where
  atoms : s.atoms.Ext s'.atoms
  nodes : ∀ (n : Nat) (e : NEnt), s.nodes[n]? = some e → s'.nodes[n]? = some e
  vals : ∀ (i : Nat) (r : VRec), s.vals[i]? = some r → s'.vals[i]? = some r
  frames : ∀ (f : Nat) (fr : FRec), s.frames[f]? = some fr → s'.frames[f]? = some fr
  ct : s'.ct = s.ct
  cfg : s'.cfg = s.cfg
  wcc : ∀ (k r : Nat), assoc k s.c.t.wcc = some r → assoc k s'.c.t.wcc = some r
  w : ∀ (k r : Nat), assoc k s.c.t.w = some r → assoc k s'.c.t.w = some r

theorem State.Le.refl (s : State) : s.Le s :=
  ⟨.refl _, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, rfl, rfl, fun _ _ h => h,
    fun _ _ h => h⟩

theorem State.Le.trans {a b c : State} (h1 : a.Le b) (h2 : b.Le c) : a.Le c :=
  ⟨h1.atoms.trans h2.atoms, fun n e h => h2.nodes n e (h1.nodes n e h),
    fun n e h => h2.vals n e (h1.vals n e h), fun n e h => h2.frames n e (h1.frames n e h),
    h2.ct.trans h1.ct, h2.cfg.trans h1.cfg, fun k r h => h2.wcc k r (h1.wcc k r h),
    fun k r h => h2.w k r (h1.w k r h)⟩

theorem State.Le.vlt {s s' : State} (h : s.Le s') {i : Nat} (hi : i < s.vals.size) :
    i < s'.vals.size := by
  obtain ⟨r, hr⟩ := get_of_lt hi
  exact lt_of_get (h.vals i r hr)

theorem State.Le.flt {s s' : State} (h : s.Le s') {i : Nat} (hi : i < s.frames.size) :
    i < s'.frames.size := by
  obtain ⟨r, hr⟩ := get_of_lt hi
  exact lt_of_get (h.frames i r hr)

theorem State.Le.nlt {s s' : State} (h : s.Le s') {i : Nat} (hi : i < s.nodes.size) :
    i < s'.nodes.size := by
  obtain ⟨r, hr⟩ := get_of_lt hi
  exact lt_of_get (h.nodes i r hr)

theorem FrOK.mono {s s' : State} {id id' f : Nat} (hle : s.Le s') (hid : id ≤ id')
    (h : FrOK s id f) : FrOK s' id' f := by
  obtain ⟨fr, hf, hx⟩ := h
  exact ⟨fr, hle.frames f fr hf, fun x hm => Nat.lt_of_lt_of_le (hx x hm) hid⟩

theorem RowOK.mono {s s' : State} {id : Nat} {r : VRec} (hle : s.Le s') (h : RowOK s id r) :
    RowOK s' id r := by
  cases r with
  | none => exact h
  | sort l => exact Nat.lt_of_lt_of_le h hle.atoms.nl
  | lit k x => exact (hle.atoms.lit k x h).1
  | const c ls => exact Nat.lt_of_lt_of_le h hle.atoms.nls
  | var _ ty => exact h
  | lam n f =>
    obtain ⟨⟨e, ty, b, he, hr⟩, hf⟩ := h
    exact ⟨⟨e, ty, b, hle.nodes n e he, hr⟩, hf.mono hle (Nat.le_refl _)⟩
  | pi n f =>
    obtain ⟨⟨e, ty, b, he, hr⟩, hf⟩ := h
    exact ⟨⟨e, ty, b, hle.nodes n e he, hr⟩, hf.mono hle (Nat.le_refl _)⟩
  | app hd args =>
    obtain ⟨h1, h2, rh, h3, h4⟩ := h
    exact ⟨h1, h2, rh, hle.vals hd rh h3, h4⟩
  | proj _ _ v => exact h
  | thunk n f =>
    obtain ⟨⟨e, he, hal⟩, hf⟩ := h
    exact ⟨⟨e, hle.nodes n e he, hal⟩, hf.mono hle (Nat.le_refl _)⟩

/-- The value ids of a well-formed row are below it. -/
theorem RowOK.kids {s : State} {id : Nat} {r : VRec} (h : RowOK s id r) :
    ∀ x ∈ r.kids s.frames, x < id := by
  cases r with
  | var _ ty => intro x hx; simp only [VRec.kids, List.mem_singleton] at hx; subst hx; exact h.2
  | lam n f => obtain ⟨_, fr, hf, hx⟩ := h; simp only [VRec.kids]; rw [kidsF_of hf]; exact hx
  | pi n f => obtain ⟨_, fr, hf, hx⟩ := h; simp only [VRec.kids]; rw [kidsF_of hf]; exact hx
  | thunk n f => obtain ⟨_, fr, hf, hx⟩ := h; simp only [VRec.kids]; rw [kidsF_of hf]; exact hx
  | app hd args =>
    intro x hx
    simp only [VRec.kids, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h.1.1.2
    · exact (h.1.2 x hx).2
  | proj _ _ v => intro x hx; simp only [VRec.kids, List.mem_singleton] at hx; subst hx; exact h.2
  | _ => intro x hx; simp [VRec.kids] at hx

/-- The unfolding of `absV` at a row of a well-formed store. -/
theorem State.WF.absV_eq {s : State} (hwf : s.WF) {id : Nat} {r : VRec}
    (h : s.vals[id]? = some r) : absV s id = absRow s.atoms s.nodes s.frames (absV s) r :=
  L2.absV_eq (hwf.rows id r h).kids h

theorem State.WF.absV_zero {s : State} (hwf : s.WF) : absV s 0 = .dummy := by
  rw [hwf.absV_eq hwf.v0]; rfl

/-- One row read in a grown state. -/
theorem absRow_ext {s s' : State} (hwf : s.WF) (hle : s.Le s') {id : Nat} {r : VRec}
    (hr : RowOK s id r) {g g' : Nat → Val} (hg : ∀ x ∈ r.kids s.frames, g' x = g x) :
    absRow s'.atoms s'.nodes s'.frames g' r = absRow s.atoms s.nodes s.frames g r := by
  have henv : ∀ f, FrOK s id f → (∀ x ∈ kidsF s.frames f, g' x = g x) →
      absEnv s'.atoms s'.frames g' f = absEnv s.atoms s.frames g f := by
    rintro f ⟨fr, hf, -⟩ hk
    rw [absEnv_of hf, absEnv_of (hle.frames f fr hf), hle.atoms.inst _ (hwf.frames f fr hf).1]
    rw [kidsF_of hf] at hk
    rw [List.map_congr_left hk]
  cases r with
  | none => rfl
  | sort l => simp only [absRow]; rw [hle.atoms.lvl l hr]
  | lit k x => simp only [absRow]; rw [(hle.atoms.lit k x hr).2]
  | const c ls => simp only [absRow]; rw [hle.atoms.lvls ls hr, hle.atoms.name]
  | var l ty => simp only [absRow]; rw [hg ty (by simp [VRec.kids])]
  | lam n f =>
    obtain ⟨⟨e, ty, b, he, -⟩, hf⟩ := hr
    simp only [absRow]
    rw [absN_ext hwf.nodes hle.atoms hle.nodes n e he, henv f hf hg]
  | pi n f =>
    obtain ⟨⟨e, ty, b, he, -⟩, hf⟩ := hr
    simp only [absRow]
    rw [absN_ext hwf.nodes hle.atoms hle.nodes n e he, henv f hf hg]
  | thunk n f =>
    obtain ⟨⟨e, he, -⟩, hf⟩ := hr
    simp only [absRow]
    rw [absN_ext hwf.nodes hle.atoms hle.nodes n e he, henv f hf hg]
  | app hd args =>
    simp only [absRow]
    rw [hg hd (by simp [VRec.kids]),
      List.map_congr_left fun x hx => hg x (by simp [VRec.kids, hx])]
  | proj sn i v => simp only [absRow, hle.atoms.name]; rw [hg v (by simp [VRec.kids])]

/-- **Every earlier value id keeps its meaning.** -/
theorem absV_le {s s' : State} (hwf : s.WF) (hle : s.Le s') :
    ∀ id r, s.vals[id]? = some r → absV s' id = absV s id := by
  intro id
  induction id using Nat.strongRecOn with
  | _ id ih =>
    intro r h
    have hr := hwf.rows id r h
    have hk' : ∀ x ∈ r.kids s'.frames, x < id := (hr.mono hle).kids
    rw [L2.absV_eq hk' (hle.vals id r h), hwf.absV_eq h]
    refine absRow_ext hwf hle hr fun x hx => ?_
    have hxi := hr.kids x hx
    obtain ⟨r', hr'⟩ := get_of_lt (Nat.lt_trans hxi (lt_of_get h))
    exact ih x hxi r' hr'

theorem absV_le' {s s' : State} (hwf : s.WF) (hle : s.Le s') {id : Nat}
    (h : id < s.vals.size) : absV s' id = absV s id := by
  obtain ⟨r, hr⟩ := get_of_lt h
  exact absV_le hwf hle id r hr

/-- **Every earlier frame id keeps its meaning.** -/
theorem absF_le {s s' : State} (hwf : s.WF) (hle : s.Le s') {f : Nat} {fr : FRec}
    (h : s.frames[f]? = some fr) : absF s' f = absF s f := by
  rw [absF_of h, absF_of (hle.frames f fr h), hle.atoms.inst _ (hwf.frames f fr h).1]
  rw [List.map_congr_left fun x hx => absV_le' hwf hle ((hwf.frames f fr h).2 x hx)]

theorem absN_le {s s' : State} (hwf : s.WF) (hle : s.Le s') {n : Nat} (h : n < s.nodes.size) :
    absN s'.atoms s'.nodes n = absN s.atoms s.nodes n := by
  obtain ⟨e, he⟩ := get_of_lt h
  exact absN_ext hwf.nodes hle.atoms hle.nodes n e he

/-- A value id other than `0` does not denote `dummy`. -/
theorem State.WF.absV_ne_dummy {s : State} (hwf : s.WF) {id : Nat} (h0 : 0 < id)
    (h : id < s.vals.size) : (absV s id).isDummy = false := by
  obtain ⟨r, hr⟩ := get_of_lt h
  have hok := hwf.rows id r hr
  rw [hwf.absV_eq hr]
  cases r with
  | none => exact absurd hok (by show ¬ id = 0; omega)
  | lam n f =>
    obtain ⟨⟨e, ty, b, he, hrec⟩, -⟩ := hok
    simp only [absRow]
    rw [absN_eq (hwf.nodes.kids n e he) he, hrec]
    rfl
  | pi n f =>
    obtain ⟨⟨e, ty, b, he, hrec⟩, -⟩ := hok
    simp only [absRow]
    rw [absN_eq (hwf.nodes.kids n e he) he, hrec]
    rfl
  | _ => rfl

/-! ## Errors, and the hash-consing constructors -/

/-- L2 failures.  `cap`: a capacity or a field width was exceeded (not a verdict). -/
inductive Err where
  | fuel
  | loose
  | cap
  | internal
  deriving DecidableEq, Repr

/-- L2 computations: `StateT State (Except Err)`, written out. -/
abbrev M (α : Type) := State → Except Err (α × State)

theorem ebind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e =>
    exact ⟨fun h => (nomatch (show (Except.error e : Except ε β) = .ok b from h)),
      fun ⟨a, h, _⟩ => (nomatch h)⟩
  | ok a => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨a', h, h'⟩ => by cases h; exact h'⟩

/-- The value store holds ids `[1, vCap)` (the Pancake band `[2^27 + 1, 2^28 - 1)`). -/
def vCap : Nat := 2 ^ 27 - 1

/-- The frame store's capacity in frames (a bound; the Pancake band is counted in words). -/
def fCap : Nat := 2 ^ 30

/-- **`intern`**: the id of the row equal to `r`, a new row if there is none. -/
def internV (r : VRec) : M Nat := fun s =>
  match findIx r s.vals.toList 0 with
  | some i => .ok (i, s)
  | none =>
    if s.vals.size < vCap then .ok (s.vals.size, { s with vals := s.vals.push r })
    else .error .cap

/-- **`fr_commit`**: the id of the frame equal to `fr`, a new frame if there is none. -/
def internF (fr : FRec) : M Nat := fun s =>
  match findIx fr s.frames.toList 0 with
  | some i => .ok (i, s)
  | none =>
    if s.frames.size < fCap then .ok (s.frames.size, { s with frames := s.frames.push fr })
    else .error .cap

/-- **`intern` returns the id of the row**: the store grows, stays well formed (in particular
hash-consed: the id is the only one with this row), and only the value store changes. -/
theorem internV_spec {s s' : State} {r : VRec} {v : Nat} (hwf : s.WF)
    (hr : RowOK s s.vals.size r) (hne : r ≠ .none) (h : internV r s = .ok (v, s')) :
    s.Le s' ∧ s'.WF ∧ s'.vals[v]? = some r ∧ 0 < v ∧ s'.atoms = s.atoms ∧
      s'.nodes = s.nodes ∧ s'.frames = s.frames := by
  unfold internV at h
  split at h
  · rename_i i hi
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    obtain ⟨j, hj, hg⟩ := findIx_some hi
    rw [Array.getElem?_toList] at hg
    obtain rfl : i = j := by omega
    refine ⟨.refl _, hwf, hg, ?_, rfl, rfl, rfl⟩
    refine Nat.pos_of_ne_zero fun h0 => ?_
    subst h0
    rw [hwf.v0] at hg
    exact hne (Option.some.inj hg).symm
  · rename_i hi
    split at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      have hnew : ∀ i, s.vals[i]? ≠ some r := fun i hg =>
        findIx_none hi (List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact hg))
      have hle : s.Le { s with vals := s.vals.push r } :=
        ⟨.refl _, fun _ _ h => h, fun _ _ h => get_push_old h, fun _ _ h => h, rfl, rfl,
          fun _ _ h => h, fun _ _ h => h⟩
      refine ⟨hle, ?_, by simp, lt_of_get hwf.v0, rfl, rfl, rfl⟩
      refine ⟨hwf.atoms, hwf.nodes, get_push_old hwf.v0, ?_, ?_, ?_, hwf.fnodup, hwf.fcanon⟩
      · intro id r' hg
        rcases get_push_cases hg with hg | ⟨rfl, rfl⟩
        · exact (hwf.rows id r' hg).mono hle
        · exact hr.mono hle
      · intro f fr hf
        refine ⟨(hwf.frames f fr hf).1, fun x hx => ?_⟩
        have := (hwf.frames f fr hf).2 x hx
        simp only [Array.size_push]; omega
      · intro i j r' h1 h2
        rcases get_push_cases h1 with g1 | ⟨rfl, rfl⟩
        · rcases get_push_cases h2 with g2 | ⟨rfl, rfl⟩
          · exact hwf.vnodup i j r' g1 g2
          · exact absurd g1 (hnew i)
        · rcases get_push_cases h2 with g2 | ⟨rfl, -⟩
          · exact absurd g2 (hnew j)
          · rfl
    · exact nomatch h

theorem internV_c {s s' : State} {r : VRec} {v : Nat} (h : internV r s = .ok (v, s')) :
    s'.c = s.c := by
  unfold internV at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); rfl
  · split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); rfl
    · exact nomatch h

theorem internF_c {s s' : State} {fr : FRec} {f : Nat} (h : internF fr s = .ok (f, s')) :
    s'.c = s.c := by
  unfold internF at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); rfl
  · split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); rfl
    · exact nomatch h

/-- A change of the tables alone is a growth, if the columns `wcc` and `w` keep what they hold
(by default: they are not touched), and keeps the store invariant. -/
theorem State.WF.setC {s : State} (hwf : s.WF) (c' : Caches)
    (hwcc : ∀ (k r : Nat), assoc k s.c.t.wcc = some r → assoc k c'.t.wcc = some r := by
      exact fun _ _ h => h)
    (hw : ∀ (k r : Nat), assoc k s.c.t.w = some r → assoc k c'.t.w = some r := by
      exact fun _ _ h => h) :
    s.Le { s with c := c' } ∧ ({ s with c := c' } : State).WF := by
  have hle : s.Le { s with c := c' } :=
    ⟨.refl _, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, rfl, rfl, hwcc, hw⟩
  exact ⟨hle, hwf.atoms, hwf.nodes, hwf.v0, fun id r h => (hwf.rows id r h).mono hle, hwf.frames,
    hwf.vnodup, hwf.fnodup, hwf.fcanon⟩

/-- **`fr_commit` returns the id of the frame**; only the frame store changes.  The slot list
is canonical (`hnt`): the obligation of every caller. -/
theorem internF_spec {s s' : State} {fr : FRec} {f : Nat} (hwf : s.WF)
    (hi : fr.inst < s.atoms.nin) (hs : ∀ x ∈ fr.slots, x < s.vals.size)
    (hnt : NoTrail fr.slots) (h : internF fr s = .ok (f, s')) :
    s.Le s' ∧ s'.WF ∧ s'.frames[f]? = some fr ∧ s'.atoms = s.atoms ∧ s'.nodes = s.nodes ∧
      s'.vals = s.vals := by
  unfold internF at h
  split at h
  · rename_i i hi
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    obtain ⟨j, hj, hg⟩ := findIx_some hi
    rw [Array.getElem?_toList] at hg
    obtain rfl : i = j := by omega
    exact ⟨.refl _, hwf, hg, rfl, rfl, rfl⟩
  · rename_i hfi
    split at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      have hnew : ∀ i, s.frames[i]? ≠ some fr := fun i hg =>
        findIx_none hfi (List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact hg))
      have hle : s.Le { s with frames := s.frames.push fr } :=
        ⟨.refl _, fun _ _ h => h, fun _ _ h => h, fun _ _ h => get_push_old h, rfl, rfl,
          fun _ _ h => h, fun _ _ h => h⟩
      refine ⟨hle, ?_, by simp, rfl, rfl, rfl⟩
      refine ⟨hwf.atoms, hwf.nodes, hwf.v0, fun id r' hg => (hwf.rows id r' hg).mono hle, ?_,
        hwf.vnodup, ?_, ?_⟩
      rotate_left 2
      · intro g fr' hf
        rcases get_push_cases hf with hf | ⟨rfl, rfl⟩
        · exact hwf.fcanon g fr' hf
        · exact hnt
      · intro g fr' hf
        rcases get_push_cases hf with hf | ⟨rfl, rfl⟩
        · exact hwf.frames g fr' hf
        · exact ⟨hi, hs⟩
      · intro i j r' h1 h2
        rcases get_push_cases h1 with g1 | ⟨rfl, rfl⟩
        · rcases get_push_cases h2 with g2 | ⟨rfl, rfl⟩
          · exact hwf.fnodup i j r' g1 g2
          · exact absurd g1 (hnew i)
        · rcases get_push_cases h2 with g2 | ⟨rfl, -⟩
          · exact absurd g2 (hnew j)
          · rfl
    · exact nomatch h

end NM.L2
