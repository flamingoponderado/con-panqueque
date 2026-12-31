import ConPanqueque.NM.L2.RepC

/-!
# NM/L2/RepN: the read-only rows (U8, L2b): nodes, constants, recursor rules

The engine only reads these stores (`State.Le.nodes`, `State.Le.ct`); they are written by the
ingest (U10).  A packed row is its word fields; the relation to the decoded record of L2a is
field by field, so every field of the relations below is the read lemma of one field.

* `NW`, `NRep`, `RepN`: a node row (16 B at `n << 4`: `a`, `b`, `c`, tag, flags; `00_defs.pk:31-67`
  at nm-pancake 552abcc) and its 64-bit mask (`nd_mask`: the 32-bit word `NMW` or the wide mask
  it points to) against `NEnt`.  `NRep.unique`: the words determine the row; `RepN.tag_*`: the
  tag tests; `RepN.lp`, `RepN.keep`, `RepN.m1` (`NM1`: bit 0 of the mask word is `keep 0`).
* `CW`, `RW`, `CRep`, `RepCt`: a constant row (128 B at `CIB`, through the index `CIXB`; `:140-193`)
  with the pool `CX` and the rule rows against `CEnt`.  Three decodings are parameters, because
  they belong to stores U8 does not model: `names` (the names of a level-parameter list id:
  the level-list store), `llen` (`LLLEN`), `rankOf` (the u64 `CRANK` as a rank).
-/

namespace NM.L2
open ConLeche

/-! ## Nodes -/

/-- The words of a node row: `NA`, `NB`, `NC`, `NTAG`, `NFLAGS`, and the 64-bit mask. -/
structure NW where
  a : Nat
  b : Nat
  c : Nat
  tag : Nat
  flags : Nat
  nm : Nat

/-- **The fields `w` hold the row `r`**: tags `N_BVAR` 1, `N_SORT` 2, `N_CONST` 3, `N_APP` 4
(function, argument, head of the spine), `N_LAM` 5, `N_PI` 6, `N_LET` 7 (type, value, body),
the literal tags 8–11 (the kind + 6: `eval_c` interns the tag `t - 6`, `11_eval.pk:45`),
`N_PROJ` 12 (structure, subject, index in `c`). -/
def NRowRep (w : NW) : NRec → Prop
  | .bvar i => w.tag = 1 ∧ w.a = i
  | .sort l => w.tag = 2 ∧ w.a = l
  | .const c ls => w.tag = 3 ∧ w.a = c ∧ w.b = ls
  | .app f x hd => w.tag = 4 ∧ w.a = f ∧ w.b = x ∧ w.c = hd
  | .lam ty b => w.tag = 5 ∧ w.a = ty ∧ w.b = b
  | .pi ty b => w.tag = 6 ∧ w.a = ty ∧ w.b = b
  | .letE ty v b => w.tag = 7 ∧ w.a = ty ∧ w.b = v ∧ w.c = b
  | .lit k x => w.tag = k + 6 ∧ 2 ≤ k ∧ k ≤ 5 ∧ w.a = x
  | .proj s i e => w.tag = 12 ∧ w.a = s ∧ w.b = e ∧ w.c = i

/-- **The words hold the node**: the row, the flag `NF_LP` (bit 0 of the flags), and the mask
(the mask word is a u64 whose bits 0–62 and bit 63 are what the mask keeps). -/
structure NRep (w : NW) (e : NEnt) : Prop where
  row : NRowRep w e.row
  lp : (w.flags % 2 = 1) ↔ e.lp = true
  nm : w.nm < 2 ^ 64
  keep : ∀ i, e.mask.keep i = (Mask.ofWord w.nm).keep i

/-- **The words determine the row.** -/
theorem NRowRep.unique {w : NW} {r r' : NRec} (h : NRowRep w r) (h' : NRowRep w r') : r = r' := by
  cases r <;> cases r' <;> simp only [NRowRep] at h h' <;>
    first
      | (exfalso; omega)
      | (obtain ⟨-, rfl⟩ := h; obtain ⟨-, rfl⟩ := h'; rfl)
      | (obtain ⟨-, rfl, rfl⟩ := h; obtain ⟨-, rfl, rfl⟩ := h'; rfl)
      | (obtain ⟨-, rfl, rfl, rfl⟩ := h; obtain ⟨-, rfl, rfl, rfl⟩ := h'; rfl)
      | (obtain ⟨h1, -, -, rfl⟩ := h; obtain ⟨h1', -, -, rfl⟩ := h'
         obtain rfl : _ = _ := Nat.add_right_cancel (h1.symm.trans h1'); rfl)

/-- **The packed node store represents the nodes of `s`.** -/
structure RepN (ns : Array NW) (s : State) : Prop where
  size : ns.size = s.nodes.size
  row : ∀ (n : Nat) (e : NEnt), s.nodes[n]? = some e → ∃ w, ns[n]? = some w ∧ NRep w e

theorem RepN.congr {ns : Array NW} {s s' : State} (h : RepN ns s) (hn : s'.nodes = s.nodes) :
    RepN ns s' := ⟨by rw [hn]; exact h.size, by rw [hn]; exact h.row⟩

/-- The tag of a node id (0 outside the store). -/
def nTag (ns : Array NW) (n : Nat) : Nat := ((ns[n]?).map (·.tag)).getD 0

/-- The row a node's words decode to. -/
def decN (w : NW) : Option NRec :=
  if w.tag = 1 then some (.bvar w.a)
  else if w.tag = 2 then some (.sort w.a)
  else if w.tag = 3 then some (.const w.a w.b)
  else if w.tag = 4 then some (.app w.a w.b w.c)
  else if w.tag = 5 then some (.lam w.a w.b)
  else if w.tag = 6 then some (.pi w.a w.b)
  else if w.tag = 7 then some (.letE w.a w.b w.c)
  else if w.tag = 12 then some (.proj w.a w.c w.b)
  else if 8 ≤ w.tag ∧ w.tag ≤ 11 then some (.lit (w.tag - 6) w.a)
  else none

theorem decN_of {w : NW} {r : NRec} (h : NRowRep w r) : decN w = some r := by
  cases r with
  | lit k x =>
    obtain ⟨h1, h2, h3, rfl⟩ := h
    have a1 : w.tag ≠ 1 := by omega
    have a2 : w.tag ≠ 2 := by omega
    have a3 : w.tag ≠ 3 := by omega
    have a4 : w.tag ≠ 4 := by omega
    have a5 : w.tag ≠ 5 := by omega
    have a6 : w.tag ≠ 6 := by omega
    have a7 : w.tag ≠ 7 := by omega
    have a8 : w.tag ≠ 12 := by omega
    have a9 : 8 ≤ w.tag ∧ w.tag ≤ 11 := by omega
    have a10 : w.tag - 6 = k := by omega
    simp only [decN, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, ↓reduceIte, and_self]
  | bvar i => obtain ⟨h1, h2⟩ := h; simp [decN, h1, h2]
  | sort l => obtain ⟨h1, h2⟩ := h; simp [decN, h1, h2]
  | const c ls => obtain ⟨h1, h2, h3⟩ := h; simp [decN, h1, h2, h3]
  | app f x hd => obtain ⟨h1, h2, h3, h4⟩ := h; simp [decN, h1, h2, h3, h4]
  | lam ty b => obtain ⟨h1, h2, h3⟩ := h; simp [decN, h1, h2, h3]
  | pi ty b => obtain ⟨h1, h2, h3⟩ := h; simp [decN, h1, h2, h3]
  | letE ty v b => obtain ⟨h1, h2, h3, h4⟩ := h; simp [decN, h1, h2, h3, h4]
  | proj sn i e => obtain ⟨h1, h2, h3, h4⟩ := h; simp [decN, h1, h2, h3, h4]

/-- **The node read**: the row L2a holds at a node id is the decoding of its words. -/
theorem RepN.read {ns : Array NW} {s : State} (h : RepN ns s) (n : Nat) :
    (ns[n]?).bind decN = (s.nodes[n]?).map (·.row) := by
  cases hn : s.nodes[n]? with
  | none =>
    have : ns[n]? = none := by
      rw [Array.getElem?_eq_none_iff] at hn ⊢
      rw [h.size]; exact hn
    rw [this]; rfl
  | some e =>
    obtain ⟨w, hw, hr⟩ := h.row n e hn
    rw [hw]
    exact decN_of hr.row

/-- **`NLP(n)`**: the flag is the level-parameter flag. -/
theorem RepN.lp {ns : Array NW} {s : State} (h : RepN ns s) {n : Nat} {e : NEnt} {w : NW}
    (he : s.nodes[n]? = some e) (hw : ns[n]? = some w) : decide (w.flags % 2 = 1) = e.lp := by
  obtain ⟨w', hw', hr⟩ := h.row n e he
  obtain rfl : w = w' := Option.some.inj (hw.symm.trans hw')
  cases hl : e.lp with
  | false =>
    have h1 := hr.lp
    rw [hl] at h1
    exact decide_eq_false fun h' => nomatch h1.mp h'
  | true => exact decide_eq_true (hr.lp.mpr hl)

/-- **`NM1(n)`** (`00_defs.pk:66`): bit 0 of the mask word is "the node uses the innermost
binding". -/
theorem RepN.m1 {ns : Array NW} {s : State} (h : RepN ns s) {n : Nat} {e : NEnt} {w : NW}
    (he : s.nodes[n]? = some e) (hw : ns[n]? = some w) : decide (w.nm % 2 = 1) = e.mask.keep 0 := by
  obtain ⟨w', hw', hr⟩ := h.row n e he
  obtain rfl : w = w' := Option.some.inj (hw.symm.trans hw')
  rw [hr.keep 0]
  unfold Mask.keep Mask.ofWord
  simp only [show (0 : Nat) < 63 by omega, ↓reduceIte, Nat.testBit_zero]
  have : w.nm % 2 ^ 63 % 2 = w.nm % 2 := by
    have := Nat.mod_mul_right_mod w.nm 2 (2 ^ 62)
    rwa [show 2 * 2 ^ 62 = 2 ^ 63 by decide] at this
  rw [this]

/-- **`NMOVF(n)`** (`00_defs.pk:67`): bit 63 of the mask is the overflow bit. -/
theorem RepN.movf {ns : Array NW} {s : State} (h : RepN ns s) {n : Nat} {e : NEnt} {w : NW}
    (he : s.nodes[n]? = some e) (hw : ns[n]? = some w) :
    decide (2 ^ 63 ≤ w.nm) = e.mask.keep 63 := by
  obtain ⟨w', hw', hr⟩ := h.row n e he
  obtain rfl : w = w' := Option.some.inj (hw.symm.trans hw')
  rw [hr.keep 63]
  rfl

/-! ## Constants and recursor rules -/

/-- The words of a rule row (32 B at `RLB + (r << 5)`, `00_defs.pk:185-193`). -/
structure RW where
  ctor : Nat
  nfields : Nat
  body : Nat
  fire : Nat
  lvls : Nat
  pinoff : Nat
  pinlen : Nat

/-- The rule a rule row decodes to, over the pool `CX`. -/
def decR (cx : List Nat) (r : RW) : RuleEnt :=
  { ctor := r.ctor, nfields := r.nfields, body := r.body, fire := r.fire, lvls := r.lvls,
    pins := (cx.drop r.pinoff).take r.pinlen }

/-- The words of a constant row (128 B, `00_defs.pk:156-182`). -/
structure CW where
  kind : Nat := 0
  flags : Nat := 0
  ty : Nat := 0
  val : Nat := 0
  lps : Nat := 0
  nlps : Nat := 0
  arity : Nat := 0
  ressort : Nat := 0
  nparams : Nat := 0
  nidx : Nat := 0
  cnp : Nat := 0
  cnf : Nat := 0
  induct : Nat := 0
  mi : Nat := 0
  rp : Nat := 0
  rank : Nat := 0
  rules : Nat := 0
  nrules : Nat := 0
  tctor : Nat := 0
  tnp : Nat := 0
  tnf : Nat := 0
  tlps : Nat := 0
  tnbodies : Nat := 0
  tbodies : Nat := 0

/-- `NONE32`. -/
def none32 : Nat := 2 ^ 32 - 1

/-- **The words hold the constant row `e`**, over the pool `cx` and the rule rows `rl`: every
field of this structure is the read of one field (`CKIND`, the bits `CF_REGULAR` 1, `CF_ETA` 2,
`CF_NEVERZ` 4, `CF_ISK` 8, `CF_TBL` 16 of `CFLAGS`, `CTY`, `CVAL`, `CLPS`, `CNLPS`, `CARITY`,
`CRESSORT`, `CNPARAMS`, `CNIDX`, `CCNP`, `CCNF`, `CINDUCT`, `CMI`, `CRP`, `CRANK`, the rule
window `CRULES`/`CNRULES`, the projection table `CTCTOR`, `CTNP`, `CTNF`, `CTLPS`, and the pool
window `CTBODIES`/`CTNBODIES`). -/
structure CRep (names : Nat → List Name) (llen : Nat → Nat) (rankOf : Nat → Option Nat)
    (cx : List Nat) (rl : List RW) (w : CW) (e : CEnt) : Prop where
  kind : w.kind = e.kind
  reg : decide (w.flags % 2 = 1) = e.reg
  eta : decide (w.flags / 2 % 2 = 1) = e.eta
  nz : decide (w.flags / 4 % 2 = 1) = e.nz
  isk : decide (w.flags / 8 % 2 = 1) = e.isk
  ty : w.ty = e.ty
  val : w.val = e.val
  lps : names w.lps = e.lps
  nlps : w.nlps = e.nlps
  arity : w.arity = e.arity
  res : (if w.ressort = none32 then none else some w.ressort) = e.res
  inp : w.nparams = e.inp
  nidx : w.nidx = e.nidx
  cnp : w.cnp = e.cnp
  cnf : w.cnf = e.cnf
  induct : w.induct = e.induct
  mi : w.mi = e.mi
  rp : w.rp = e.rp
  rank : rankOf w.rank = e.rank
  rules : ((rl.drop w.rules).take w.nrules).map (decR cx) = e.rules
  tbl : (if w.flags / 16 % 2 = 1 then some (w.tctor, w.tnp, w.tnf, llen w.tlps) else none) = e.tbl
  bodies : w.flags / 16 % 2 = 1 → (cx.drop w.tbodies).take w.tnbodies = e.bodies

/-- The packed constant table: the index `CIXB` (name id ↦ row; 0 = the all-zero row), the
rows, the pool `CX` and the rule rows. -/
structure PCt where
  cix : Nat → Nat
  rows : Array CW
  cx : List Nat
  rl : List RW

/-- The row of a constant (name) id (`c_row` and the `C*` macros: the row at the index). -/
def PCt.row (p : PCt) (c : Nat) : CW := (p.rows[p.cix c]?).getD {}

/-- **The packed constant table represents `State.ct`.** -/
def RepCt (names : Nat → List Name) (llen : Nat → Nat) (rankOf : Nat → Option Nat) (p : PCt)
    (s : State) : Prop :=
  ∀ c, CRep names llen rankOf p.cx p.rl (p.row c) (s.ct c)

theorem RepCt.congr {names : Nat → List Name} {llen : Nat → Nat} {rankOf : Nat → Option Nat}
    {p : PCt} {s s' : State} (h : RepCt names llen rankOf p s) (hc : s'.ct = s.ct) :
    RepCt names llen rankOf p s' := fun c => by rw [hc]; exact h c

/-- **The rule lookup by constructor id** (`iota`, `12_red.pk:679-680`: the rows
`CRULES .. CRULES + CNRULES` searched for `RCTOR`) reads the rules of the row. -/
theorem RepCt.rules {names : Nat → List Name} {llen : Nat → Nat} {rankOf : Nat → Option Nat}
    {p : PCt} {s : State} (h : RepCt names llen rankOf p s) (c i : Nat) :
    (((p.rl.drop (p.row c).rules).take (p.row c).nrules)[i]?).map (decR p.cx) =
      (s.ct c).rules[i]? := by
  rw [← (h c).rules, List.getElem?_map]

/-- **A field-type body of a structure** (`infer_proj`, `13_tc.pk:531-533`: `CX(CTBODIES + i)`
below `CTNBODIES`). -/
theorem RepCt.body {names : Nat → List Name} {llen : Nat → Nat} {rankOf : Nat → Option Nat}
    {p : PCt} {s : State} (h : RepCt names llen rankOf p s) {c : Nat}
    (ht : (p.row c).flags / 16 % 2 = 1) (i : Nat) :
    (if i < (p.row c).tnbodies then p.cx[(p.row c).tbodies + i]? else none) =
      (s.ct c).bodies[i]? := by
  rw [← (h c).bodies ht, List.getElem?_take]
  split
  · rw [List.getElem?_drop]
  · rfl

end NM.L2

#print axioms NM.L2.RepN.read
#print axioms NM.L2.RepCt.rules
