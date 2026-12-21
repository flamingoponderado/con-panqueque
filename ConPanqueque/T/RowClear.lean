import ConPanqueque.T.Memo
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V ConPanqueque.ConsModel ConPanqueque.ConsTbl
open ConRon.Arena

/-!
# The row walk's pieces

For row `i` of a table, `rowBody` hashes the row's key (`hashLoop`), probes from the key's home slot to the
slot naming row `i` (value `i + 1`, `findSlot`) and zeroes that slot; `rowLoop` runs it for the rows from
`cj0` to the count.  The mask is the table's live mask, read from its word at `C + 16` (`maskE`: the tables are
growable, `V/Grow.lean`).  Its one user is the undo of a table's newest insert (`T/RowUndo.lean`,
`T/MemoUndo.lean`); a whole table is emptied by zeroing its live slots (`T/MemoClear.lean`, `clearCode`),
which replaced the round-6 row clear `rowClear` that walked every row.
-/

namespace ConPanqueque.T

def lJ0 := ofString "cj0"
def rJ := ofString "rcj"
def rV := ofString "rcv"

/-- The live mask, read from the table's word at `C + 16` (a growable table, `V/Grow.lean`). -/
def maskE (g : VGeo) : ExpHOL 64 := .load .one (.const (g.C + 16))
def slotE (g : VGeo) : ExpHOL 64 := .op .add [.const g.S, .shift .lsl (vv rJ) (.const 3)]
def rowE (g : VGeo) : ExpHOL 64 := .op .add [.const g.R, .shift .lsl (vv lJ0) (.const 4)]

/-- Probe forward from `rcj` to the slot holding `cj0 + 1`. -/
def findSlot (g : VGeo) : ProgHOL 64 :=
  .while (.cmp .notEqual (VTag.lowE rV) (.op .add [vv lJ0, .const 1]))
    (.seq (.assign .local rJ (.op .and [.op .add [vv rJ, .const 1], maskE g]))
      (.assign .local rV (.load .one (slotE g))))

def rowBody (g : VGeo) : ProgHOL 64 :=
  .seq (.assign .local lWa (.load .one (rowE g)))
  (.seq (.assign .local lWn (.load .one (.op .add [rowE g, .const 8])))
  (.seq (.assign .local lWh (.const 0))
  (.seq (.assign .local lWg (.const 1))
  (.seq hashLoop
  (.seq (.assign .local rJ (.op .and [vv lWh, maskE g]))
  (.seq (.assign .local rV (.load .one (slotE g)))
  (.seq (findSlot g)
  (.seq (.store (slotE g) (.const 0))
    (.assign .local lJ0 (.op .add [vv lJ0, .const 1]))))))))))

def rowLoop (g : VGeo) : ProgHOL 64 :=
  .while (.cmp .lower (vv lJ0) (.load .one (.const g.C))) (rowBody g)

def tmpR : List MlS := [lWa, lWn, lWh, lWg, rJ, rV]

theorem at_succ' (n h d : Nat) : (at_ n h d + 1) % n = at_ n h (d + 1) := by
  simp only [at_]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

theorem at_inj {n h d d' : Nat} (hd : d < n) (hd' : d' < n) (e : at_ n h d = at_ n h d') : d = d' := by
  simp only [at_] at e
  have : (h + d) % n = (h + d') % n := e
  rcases Nat.lt_or_ge d d' with c | c
  · have := Nat.sub_mod_eq_zero_of_mod_eq this.symm
    rw [show h + d' - (h + d) = d' - d by omega] at this
    have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero this); omega
  · rcases Nat.lt_or_ge d' d with c' | c'
    · have := Nat.sub_mod_eq_zero_of_mod_eq this
      rw [show h + d - (h + d') = d - d' by omega] at this
      have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero this); omega
    · omega

section
variable {σ : Type}

theorem ofNat_ne_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a = BitVec.ofNat 64 b) ↔ a = b := by
  constructor
  · intro e; have := congrArg BitVec.toNat e; simp at this; omega
  · intro e; rw [e]

/-- The slot address of slot `j`. -/
theorem eval_slotE (s : PState σ) (g : VGeo) (j : Nat) (hj : j < 2 ^ 60)
    (hJ : s.locals.lookup rJ = some (.val (.word (BitVec.ofNat 64 j)))) :
    T.EV s (slotE g) = some (.val (.word (g.S + BitVec.ofNat 64 (8 * j)))) := by
  have e := eval_add2 s (.const g.S) (.shift .lsl (vv rJ) (.const 3)) g.S _ (eval_const s g.S)
    (eval_shl s (vv rJ) 3 _ (eval_vv s rJ _ hJ) (by decide))
  rw [show (3 : BitVec 64).toNat = 3 from rfl, shl_ofNat _ _ (by omega)] at e
  exact e

theorem eval_rowE (s : PState σ) (g : VGeo) (i : Nat) (hi : i < 2 ^ 58)
    (hI : s.locals.lookup lJ0 = some (.val (.word (BitVec.ofNat 64 i)))) :
    T.EV s (rowE g) = some (.val (.word (g.R + BitVec.ofNat 64 (16 * i)))) := by
  have e := eval_add2 s (.const g.R) (.shift .lsl (vv lJ0) (.const 4)) g.R _ (eval_const s g.R)
    (eval_shl s (vv lJ0) 4 _ (eval_vv s lJ0 _ hI) (by decide))
  rw [show (4 : BitVec 64).toNat = 4 from rfl, shl_ofNat _ _ (by omega)] at e
  exact e

/-- Addresses of the table: what the row clear needs of `VT`'s layout. -/
theorem slot_toNat (g : VGeo) (hS : g.S.toNat + 8 * g.n < 2 ^ 64) (j : Nat) (hj : j < g.n) :
    (g.S + BitVec.ofNat 64 (8 * j)).toNat = g.S.toNat + 8 * j := toNat_add_of_lt _ _ (by omega)

theorem slot_inj (g : VGeo) (hS : g.S.toNat + 8 * g.n < 2 ^ 64) {j j' : Nat} (hj : j < g.n) (hj' : j' < g.n)
    (e : g.S + BitVec.ofNat 64 (8 * j) = g.S + BitVec.ofNat 64 (8 * j')) : j = j' := by
  have := congrArg BitVec.toNat e; rw [slot_toNat g hS j hj, slot_toNat g hS j' hj'] at this; omega

/-- An address at or above `R` is no slot. -/
theorem not_slot (g : VGeo) (hS : g.S.toNat + 8 * g.n ≤ g.R.toNat) (c : BitVec 64) (hc : g.R.toNat ≤ c.toNat)
    (j : Nat) (hj : j < g.n) : c ≠ g.S + BitVec.ofNat 64 (8 * j) := by
  intro e; have := congrArg BitVec.toNat e
  rw [toNat_add_of_lt _ _ (by have := c.isLt; omega)] at this; omega

end

end ConPanqueque.T
