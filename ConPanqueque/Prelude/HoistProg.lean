import ConPanqueque.Prelude.BlkEq
import ConPanqueque.Prelude.HoistW
import ConPanqueque.T.Ind.MentionsAny

/-! # The hoist pass: its program

Over the registry at `kRB` (`L`, `ℓ` records), with a fresh block of `2ℓ` words (`allocP`): the target
codes `T` at `hz_a` (`0`: none; `2t+1`: reached from operation `t`, not yet expanded; `2t+2`: reached
and expanded) and a copy of the registry's slots at `hz_cb`.

* `firstP`: the first record declaring the handle in `ov_key` (`declP`), `ℓ` when none (`hz_j`).
* `mentP`: does an expression of the record at `hz_dk` mention the name at `hz_pa + 8` (one
  `mentionsAnyGo` call per expression: a value record's type and value, a block member's type and a
  recursor's rule right-hand sides)?  The answer is `hz_mf`.
* `nameStep`, `edgeP`: is a name of record `hz_m` first declared there and mentioned by the record at
  `hz_dk` (`hz_e`)?
* `seedP g`: the first record declaring ground slot `g`'s pin word, when after `hz_i` and unreached,
  is reached from `hz_i`.  `opsP`: at an operation's record, its grounds.
* `closureP`: expand every record reached from `hz_i` until none is pending (`expandP`: mark the
  unreached records after `hz_i` record `hz_k` has an edge to).
* `outP`: for each position `p`, the records whose code says target `p`, then `p` itself unless it
  moved — written back into the registry from the copy.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConPanqueque.V

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T

def hzN := ofString "hz_n"
def hzA := ofString "hz_a"
def hzCb := ofString "hz_cb"
def hzI := ofString "hz_i"
def hzD := ofString "hz_d"
def hzTg := ofString "hz_tg"
def hzNm := ofString "hz_nm"
def hzX := ofString "hz_x"
def hzOp := ofString "hz_op"
def hzP1 := ofString "hz_p1"
def hzP2 := ofString "hz_p2"
def hzJ := ofString "hz_j"
def hzFm := ofString "hz_fm"
def hzCh := ofString "hz_ch"
def hzK := ofString "hz_k"
def hzM := ofString "hz_m"
def hzE := ofString "hz_e"
def hzV := ofString "hz_v"
def hzDm := ofString "hz_dm"
def hzTm := ofString "hz_tm"
def hzBm := ofString "hz_bm"
def hzQn := ofString "hz_qn"
def hzQ := ofString "hz_q"
def hzPa := ofString "hz_pa"
def hzMf := ofString "hz_mf"
def hzDk := ofString "hz_dk"
def hzTk := ofString "hz_tk"
def hzBk := ofString "hz_bk"
def hzQn2 := ofString "hz_qn2"
def hzQ2 := ofString "hz_q2"
def hzCk := ofString "hz_ck"
def hzCt := ofString "hz_ct"
def hzXe := ofString "hz_xe"
def hzRb := ofString "hz_rb"
def hzNr := ofString "hz_nr"
def hzR := ofString "hz_r"
def hzRr := ofString "hz_rr"
def hzW := ofString "hz_w"
def hzP := ofString "hz_p"

/-- The pass's locals. -/
def hzVars : List MlS := [hzN, hzA, hzCb, hzI, hzD, hzTg, hzNm, hzX, hzOp, hzP1, hzP2, hzJ, hzFm, hzCh, hzK, hzM, hzE,
  hzV, hzDm, hzTm, hzBm, hzQn, hzQ, hzPa, hzMf, hzDk, hzTk, hzBk, hzQn2, hzQ2, hzCk, hzCt, hzXe, hzRb, hzNr, hzR, hzRr,
  hzW, hzP]

/-! ## The first record declaring a handle -/

def firstBody : ProgHOL 64 :=
  .seq (.assign .local ovX (.load .one (slotE kRB hzFm 1)))
  (.seq declP
    (.ite (.cmp .equal (vv ovFL) (.const 0))
      (.assign .local hzFm (.op .add [vv hzFm, .const 1]))
      (.seq (.assign .local hzJ (vv hzFm)) (.assign .local hzFm (vv hzN)))))

/-- `hz_j :=` the first record declaring `ov_key`, `ℓ` when none. -/
def firstP : ProgHOL 64 :=
  .seq (.assign .local hzJ (vv hzN))
  (.seq (.assign .local hzFm (.const 0))
    (.while (.cmp .lower (vv hzFm) (vv hzN)) firstBody))

/-! ## Does a record mention a name? -/

/-- One expression (`hz_xe`) against the name block at `hz_pa`. -/
def mentCall : ProgHOL 64 :=
  .seq (.call (some (some (.local, hzRr), none)) WC.fMx
    [.const (BitVec.ofNat 64 coreWalkFuel), vv hzPa, .const 1, vv hzXe, .const 0])
  (.seq (.assign .local hzV (.load .one (vv hzRr)))
    (.assign .local hzMf (.op .or [vv hzMf, vv hzV])))

/-- A recursor's rules. -/
def ruleBody : ProgHOL 64 :=
  .seq (.assign .local hzXe (.load .one (slotE hzRb hzR 1)))
  (.seq (.assign .local hzXe (.load .one (offE hzXe 5)))
  (.seq mentCall
    (.assign .local hzR (.op .add [vv hzR, .const 1]))))

/-- A block member: its type, a recursor's rule right-hand sides. -/
def memberBody : ProgHOL 64 :=
  .seq (.assign .local hzCk (.load .one (slotE hzBk hzQ2 1)))
  (.seq (.assign .local hzXe (.load .one (offE hzCk 3)))
  (.seq mentCall
  (.seq (.assign .local hzCt (.load .one (vv hzCk)))
  (.seq (.ite (.cmp .equal (vv hzCt) (.const 5))
      (.seq (.assign .local hzRb (.load .one (offE hzCk 7)))
      (.seq (.assign .local hzNr (.load .one (vv hzRb)))
      (.seq (.assign .local hzR (.const 0))
        (.while (.cmp .lower (vv hzR) (vv hzNr)) ruleBody))))
      .skip)
    (.assign .local hzQ2 (.op .add [vv hzQ2, .const 1]))))))

/-- `hz_mf :=` does an expression of the record at `hz_dk` mention the name at `hz_pa + 8`? -/
def mentP : ProgHOL 64 :=
  .seq (.assign .local hzMf (.const 0))
  (.seq (.assign .local hzTk (.load .one (vv hzDk)))
    (.ite (.cmp .equal (vv hzTk) (.const 4))
      (.seq (.assign .local hzBk (.load .one (offE hzDk 2)))
      (.seq (.assign .local hzQn2 (.load .one (vv hzBk)))
      (.seq (.assign .local hzQ2 (.const 0))
        (.while (.cmp .lower (vv hzQ2) (vv hzQn2)) memberBody))))
      (.ite (.cmp .equal (vv hzTk) (.const 6)) .skip
        (.seq (.assign .local hzXe (.load .one (offE hzDk 3)))
        (.seq mentCall
          (.ite (.cmp .lower (vv hzTk) (.const 4))
            (.seq (.assign .local hzXe (.load .one (offE hzDk 4))) mentCall)
            .skip))))))

/-! ## Edges -/

/-- The name at `hz_pa + 8`: mentioned by the record at `hz_dk` and first declared at `hz_m`? -/
def nameStep : ProgHOL 64 :=
  .seq mentP
    (.ite (.cmp .equal (vv hzMf) (.const 0)) .skip
      (.seq (.assign .local ovKey (.load .one (offE hzPa 1)))
      (.seq firstP
        (.ite (.cmp .equal (vv hzJ) (vv hzM)) (.assign .local hzE (.const 1)) .skip))))

def edgeNameBody : ProgHOL 64 :=
  .seq (.assign .local hzPa (.load .one (slotE hzBm hzQ 1)))
  (.seq nameStep
    (.assign .local hzQ (.op .add [vv hzQ, .const 1])))

/-- `hz_e :=` does the record at `hz_dk` have an edge to record `hz_m`? -/
def edgeP : ProgHOL 64 :=
  .seq (.assign .local hzE (.const 0))
  (.seq (.assign .local hzDm (.load .one (slotE kRB hzM 1)))
  (.seq (.assign .local hzTm (.load .one (vv hzDm)))
    (.ite (.cmp .equal (vv hzTm) (.const 4))
      (.seq (.assign .local hzBm (.load .one (offE hzDm 2)))
      (.seq (.assign .local hzQn (.load .one (vv hzBm)))
      (.seq (.assign .local hzQ (.const 0))
        (.while (.cmp .lower (vv hzQ) (vv hzQn)) edgeNameBody))))
      (.seq (.assign .local hzPa (vv hzDm)) nameStep))))

/-! ## The closure of an operation -/

def expandBody : ProgHOL 64 :=
  .seq (.ite (.cmp .equal (vv hzM) (vv hzK)) .skip
    (.seq (.assign .local hzV (.load .one (slotE hzA hzM 0)))
      (.ite (.cmp .equal (vv hzV) (.const 0))
        (.seq edgeP
          (.ite (.cmp .equal (vv hzE) (.const 0)) .skip (.store (slotE hzA hzM 0) (vv hzP1))))
        .skip)))
  (.assign .local hzM (.op .add [vv hzM, .const 1]))

/-- Mark the unreached records after `hz_i` that record `hz_k` has an edge to. -/
def expandP : ProgHOL 64 :=
  .seq (.assign .local hzDk (.load .one (slotE kRB hzK 1)))
  (.seq (.assign .local hzM (.op .add [vv hzI, .const 1]))
    (.while (.cmp .lower (vv hzM) (vv hzN)) expandBody))

def scanBody : ProgHOL 64 :=
  .seq (.assign .local hzV (.load .one (slotE hzA hzK 0)))
  (.seq (.ite (.cmp .equal (vv hzV) (vv hzP1))
      (.seq (.store (slotE hzA hzK 0) (vv hzP2)) (.seq (.assign .local hzCh (.const 1)) expandP))
      .skip)
    (.assign .local hzK (.op .add [vv hzK, .const 1])))

def closureBody : ProgHOL 64 :=
  .seq (.assign .local hzCh (.const 0))
  (.seq (.assign .local hzK (.op .add [vv hzI, .const 1]))
    (.while (.cmp .lower (vv hzK) (vv hzN)) scanBody))

/-- Expand the records reached from `hz_i` until none is pending. -/
def closureP : ProgHOL 64 :=
  .seq (.assign .local hzCh (.const 1))
    (.while (.cmp .notEqual (vv hzCh) (.const 0)) closureBody)

/-! ## The operations' grounds -/

/-- Ground slot `g` of the operation at `hz_i`. -/
def seedP (g : Nat) : ProgHOL 64 :=
  .seq (.assign .local ovKey (.load .one (.const (ConPanqueque.Start.ecb (64 + g)))))
  (.seq firstP
    (.ite (.cmp .lower (vv hzI) (vv hzJ))
      (.ite (.cmp .lower (vv hzJ) (vv hzN))
        (.seq (.assign .local hzV (.load .one (slotE hzA hzJ 0)))
          (.ite (.cmp .equal (vv hzV) (.const 0)) (.store (slotE hzA hzJ 0) (vv hzP1)) .skip))
        .skip)
      .skip))

def seedsP : List Nat → ProgHOL 64
  | [] => .skip
  | g :: gs => .seq (seedP g) (seedsP gs)

/-- At the record named `hz_nm`, each matching operation's grounds; `hz_op := 1` on a match. -/
def opsP : List (Nat × List Nat) → ProgHOL 64
  | [] => .skip
  | (o, gs) :: t => .seq (.assign .local hzX (.load .one (.const (ConPanqueque.Start.ecb (64 + o)))))
      (.seq (.ite (.cmp .equal (vv hzNm) (vv hzX)) (.seq (seedsP gs) (.assign .local hzOp (.const 1))) .skip)
        (opsP t))

/-- One record of the outer loop. -/
def recordBody : ProgHOL 64 :=
  .seq (.assign .local hzD (.load .one (slotE kRB hzI 1)))
  (.seq (.assign .local hzTg (.load .one (vv hzD)))
  (.seq (.assign .local hzP1 (.op .add [.shift .lsl (vv hzI) (.const 1), .const 1]))
  (.seq (.assign .local hzP2 (.op .add [.shift .lsl (vv hzI) (.const 1), .const 2]))
  (.seq (.ite (.cmp .equal (vv hzTg) (.const 1))
      (.seq (.assign .local hzNm (.load .one (offE hzD 1)))
      (.seq (.assign .local hzOp (.const 0))
      (.seq (opsP opTable)
        (.ite (.cmp .equal (vv hzOp) (.const 0)) .skip closureP))))
      .skip)
    (.assign .local hzI (.op .add [vv hzI, .const 1]))))))

/-! ## Setting up and writing back -/

def initBody : ProgHOL 64 :=
  .seq (.store (slotE hzA hzK 0) (.const 0))
  (.seq (.assign .local hzV (.load .one (slotE kRB hzK 1)))
  (.seq (.store (slotE hzCb hzK 0) (vv hzV))
    (.assign .local hzK (.op .add [vv hzK, .const 1]))))

/-- `hz_op := 1` iff the record named `hz_nm` is a pinned operation's. -/
def opTestP : List (Nat × List Nat) → ProgHOL 64
  | [] => .skip
  | (o, _) :: t => .seq (.assign .local hzX (.load .one (.const (ConPanqueque.Start.ecb (64 + o)))))
      (.seq (.ite (.cmp .equal (vv hzNm) (vv hzX)) (.assign .local hzOp (.const 1)) .skip) (opTestP t))

def moveBody : ProgHOL 64 :=
  .seq (.assign .local hzV (.load .one (slotE hzA hzK 0)))
  (.seq (.ite (.cmp .equal (vv hzV) (vv hzP2))
      (.seq (.assign .local hzV (.load .one (slotE hzCb hzK 0)))
      (.seq (.store (slotE kRB hzW 1) (vv hzV))
        (.assign .local hzW (.op .add [vv hzW, .const 1]))))
      .skip)
    (.assign .local hzK (.op .add [vv hzK, .const 1])))

def outBody : ProgHOL 64 :=
  .seq (.assign .local hzD (.load .one (slotE hzCb hzP 0)))
  (.seq (.assign .local hzTg (.load .one (vv hzD)))
  (.seq (.assign .local hzOp (.const 0))
  (.seq (.ite (.cmp .equal (vv hzTg) (.const 1))
      (.seq (.assign .local hzNm (.load .one (offE hzD 1))) (opTestP opTable))
      .skip)
  (.seq (.ite (.cmp .equal (vv hzOp) (.const 0)) .skip
      (.seq (.assign .local hzP2 (.op .add [.shift .lsl (vv hzP) (.const 1), .const 2]))
      (.seq (.assign .local hzK (.const 0))
        (.while (.cmp .lower (vv hzK) (vv hzN)) moveBody))))
  (.seq (.assign .local hzV (.load .one (slotE hzA hzP 0)))
  (.seq (.ite (.cmp .equal (vv hzV) (.const 0))
      (.seq (.assign .local hzV (.load .one (slotE hzCb hzP 0)))
      (.seq (.store (slotE kRB hzW 1) (vv hzV))
        (.assign .local hzW (.op .add [vv hzW, .const 1]))))
      .skip)
    (.assign .local hzP (.op .add [vv hzP, .const 1]))))))))

/-- After the allocation. -/
def hoistRestP (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local hzCb (.op .add [vv hzA, .shift .lsl (vv hzN) (.const 3)]))
  (.seq (.assign .local hzK (.const 0))
  (.seq (.while (.cmp .lower (vv hzK) (vv hzN)) initBody)
  (.seq (.assign .local hzI (.const 0))
  (.seq (.while (.cmp .lower (vv hzI) (vv hzN)) recordBody)
  (.seq (.assign .local hzW (.const 0))
  (.seq (.assign .local hzP (.const 0))
    (.seq (.while (.cmp .lower (vv hzP) (vv hzN)) outBody) rest)))))))

/-- **The hoist pass.** -/
def hoistP (Cp : Ctx) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local hzN (.load .one (vv kRB)))
  (.ite (.cmp .lower (vv hzN) (.const (BitVec.ofNat 64 (2 ^ 58))))
    (allocP Cp hzA (.shift .lsl (vv hzN) (.const 4)) (hoistRestP rest))
    hang)

end ConPanqueque.Prelude
