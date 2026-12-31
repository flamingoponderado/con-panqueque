import Flapjack.Parser
import Flapjack.Pancake.PanLang.Decl
import Flapjack.Pancake.PanLang.Prog

/-!
# Import of a `.pnk` file as Lean syntax trees (untrusted tool)

`lake env lean --run ConPanqueque/Lift/Import.lean FILE.pnk OUT.lean NAMESPACE [fun ...]`
parses the file with Flapjack's parser and writes one `def` of type `ProgHOL 64` per function
(all functions, or the named ones), the list `prog : Prog`, and the list `exns`.

The parser of the Flapjack revision this repository builds with follows CakeML's
`localise_prog`, which has no clause for `ld32`/`st32`: variables under them stay `Global`.
The compiler that builds the checker (`fj-opt`) localises them.  `fixP` re-runs the
localisation on every expression, which gives the compiler's tree.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.Basis.Pure.MlString

namespace ConPanqueque.Lift.Import

abbrev E := ExpHOL 64
abbrev P := ProgHOL 64

def lk (sc : List MlS) (k : VarKind) (x : MlS) : VarKind := if sc.contains x then .local else k

partial def fixE (sc : List MlS) : E → E
  | .var k x => .var (lk sc k x) x
  | .load sh a => .load sh (fixE sc a)
  | .load32 a => .load32 (fixE sc a)
  | .loadByte a => .loadByte (fixE sc a)
  | .op o as => .op o (as.map (fixE sc))
  | .panop o as => .panop o (as.map (fixE sc))
  | .cmp o a b => .cmp o (fixE sc a) (fixE sc b)
  | .shift o a b => .shift o (fixE sc a) (fixE sc b)
  | e => e

partial def fixP (sc : List MlS) : P → P
  | .dec x sh e b => .dec x sh (fixE sc e) (fixP (x :: sc) b)
  | .assign k x e => .assign (lk sc k x) x (fixE sc e)
  | .store a e => .store (fixE sc a) (fixE sc e)
  | .store32 a e => .store32 (fixE sc a) (fixE sc e)
  | .storeByte a e => .storeByte (fixE sc a) (fixE sc e)
  | .seq p q => .seq (fixP sc p) (fixP sc q)
  | .ite c p q => .ite (fixE sc c) (fixP sc p) (fixP sc q)
  | .while c b => .while (fixE sc c) (fixP sc b)
  | .call none f as => .call none f (as.map (fixE sc))
  | .call (some (t, none)) f as =>
      .call (some (t.map (fun kx => (lk sc kx.1 kx.2, kx.2)), none)) f (as.map (fixE sc))
  | .call (some (t, some (i, v, h))) f as =>
      .call (some (t.map (fun kx => (lk sc kx.1 kx.2, kx.2)), some (i, v, fixP (v :: sc) h))) f
        (as.map (fixE sc))
  | .decCall x sh f as b => .decCall x sh f (as.map (fixE sc)) (fixP (x :: sc) b)
  | .extCall f a b c d => .extCall f (fixE sc a) (fixE sc b) (fixE sc c) (fixE sc d)
  | .raise i e => .raise i (fixE sc e)
  | .return e => .return (fixE sc e)
  | p => p

def str (m : MlS) : String := String.ofList (m.explode.map (fun b => Char.ofNat b.toNat))
def ppN (m : MlS) : String := s!"(nm {m.explode.map (·.toNat)})"
def ppK : VarKind → String
  | .local => ".local"
  | .global => ".global"
def ppSh : ShapeHOL → String
  | .one => ".one"
  | _ => "(UNSUPPORTED_SHAPE)"
def ppOp : BinOp → String
  | .add => ".add" | .sub => ".sub" | .and => ".and" | .or => ".or" | .xor => ".xor"
def ppCmp : Cmp → String
  | .equal => ".equal" | .lower => ".lower" | .less => ".less" | .test => ".test"
  | .notEqual => ".notEqual" | .notLower => ".notLower" | .notLess => ".notLess"
  | .notTest => ".notTest"
def ppShift : Shift → String
  | .lsl => ".lsl" | .lsr => ".lsr" | .asr => ".asr" | .ror => ".ror"
def lst (l : List String) : String := "[" ++ ", ".intercalate l ++ "]"

partial def ppE : E → String
  | .const w => s!"(.const {w.toNat})"
  | .var k x => s!"(.var {ppK k} {ppN x})"
  | .load sh a => s!"(.load {ppSh sh} {ppE a})"
  | .load32 a => s!"(.load32 {ppE a})"
  | .loadByte a => s!"(.loadByte {ppE a})"
  | .op o as => s!"(.op {ppOp o} {lst (as.map ppE)})"
  | .panop _ as => s!"(.panop .mul {lst (as.map ppE)})"
  | .cmp o a b => s!"(.cmp {ppCmp o} {ppE a} {ppE b})"
  | .shift o a b => s!"(.shift {ppShift o} {ppE a} {ppE b})"
  | .baseAddr => ".baseAddr"
  | .topAddr => ".topAddr"
  | .bytesInWord => ".bytesInWord"
  | _ => "(UNSUPPORTED_EXP)"

def ppT (t : Option (VarKind × MlS)) : String :=
  match t with
  | none => "none"
  | some (k, x) => s!"(some ({ppK k}, {ppN x}))"

partial def ppP (ind : String) : P → String
  | .skip => ".skip"
  | .break => ".break"
  | .continue => ".continue"
  | .tick => ".tick"
  | .annot a b => s!"(.annot {ppN a} {ppN b})"
  | .dec x sh e b => s!"(.dec {ppN x} {ppSh sh} {ppE e}\n{ind}{ppP ind b})"
  | .assign k x e => s!"(.assign {ppK k} {ppN x} {ppE e})"
  | .store a e => s!"(.store {ppE a} {ppE e})"
  | .store32 a e => s!"(.store32 {ppE a} {ppE e})"
  | .storeByte a e => s!"(.storeByte {ppE a} {ppE e})"
  | .seq p q => s!"(.seq {ppP (ind ++ " ") p}\n{ind}{ppP ind q})"
  | .ite c p q => s!"(.ite {ppE c}\n{ind} {ppP (ind ++ " ") p}\n{ind} {ppP (ind ++ " ") q})"
  | .while c b => s!"(.while {ppE c}\n{ind} {ppP (ind ++ " ") b})"
  | .call none f as => s!"(.call none {ppN f} {lst (as.map ppE)})"
  | .call (some (t, none)) f as => s!"(.call (some ({ppT t}, none)) {ppN f} {lst (as.map ppE)})"
  | .call (some (t, some (i, v, h))) f as =>
      s!"(.call (some ({ppT t}, some ({ppN i}, {ppN v},\n{ind} {ppP (ind ++ " ") h}))) {ppN f} {lst (as.map ppE)})"
  | .decCall x sh f as b => s!"(.decCall {ppN x} {ppSh sh} {ppN f} {lst (as.map ppE)}\n{ind}{ppP ind b})"
  | .extCall f a b c d => s!"(.extCall {ppN f} {ppE a} {ppE b} {ppE c} {ppE d})"
  | .raise i e => s!"(.raise {ppN i} {ppE e})"
  | .return e => s!"(.return {ppE e})"
  | _ => "(UNSUPPORTED_PROG)"

/-- Number of statements (nodes other than `seq` and `skip`). -/
partial def count : P → Nat
  | .seq p q => count p + count q
  | .skip => 0
  | .dec _ _ _ b => 1 + count b
  | .ite _ p q => 1 + count p + count q
  | .while _ b => 1 + count b
  | .decCall _ _ _ _ b => 1 + count b
  | .call (some (_, some (_, _, h))) _ _ => 1 + count h
  | _ => 1

/-- The functions called (with the number of arguments). -/
partial def calls : P → List (MlS × Nat)
  | .seq p q => calls p ++ calls q
  | .dec _ _ _ b => calls b
  | .ite _ p q => calls p ++ calls q
  | .while _ b => calls b
  | .decCall _ _ f as b => (f, as.length) :: calls b
  | .call (some (_, some (_, _, h))) f as => (f, as.length) :: calls h
  | .call _ f as => [(f, as.length)]
  | _ => []

def ident (s : String) : String := "«" ++ s ++ "»"

/-- Where a function is in the program, as text. -/
def arText (i : Nat) (f : MlS) (ps : List MlS) : String :=
  let n := str f
  let as := (List.range ps.length).map fun i => s!"a{i}"
  let asS := " ".intercalate as
  let bind := if as.isEmpty then "" else s!" ({asS} : W)"
  let ws := lst as
  let pl := lst (ps.map ppN)
  let b := ident ("b_" ++ n)
  s!"theorem {ident ("ar_" ++ n)}{bind} : arity prog {ppN f} {ws} = some ({pl}, {b}) :=\n" ++
  s!"  arity_of_lookup (lookup_of_idx prog _ {i} ({ppN f}, {pl}, {b}) (by decide +kernel) rfl)\n" ++
  "    (by decide +kernel) rfl\n"

/-- The lifting of one function, as text: the normal form of `den` on its body is found by
`lift_norm` and becomes the definition (the anonymous-constructor hole is filled by `rfl`).
`cs` are the callees with their arity and whether they have been lifted already; one that has
not (recursion) stays as `Fd C prog g args`. -/
def liftText (f : MlS) (ps : List MlS) (cs : List (MlS × Nat × Bool)) : String :=
  let n := str f
  let as := (List.range ps.length).map fun i => s!"a{i}"
  let asS := " ".intercalate as
  let bind := if as.isEmpty then "" else s!" ({asS} : W)"
  let ws := lst as
  let pl := lst (ps.map ppN)
  let b := ident ("b_" ++ n)
  let tm (c : MlS × Nat × Bool) (xs : List String) : String :=
    if c.2.2 then s!"{ident ("l_" ++ str c.1)} C {" ".intercalate xs}"
    else s!"Fd C prog {ppN c.1} {lst xs}"
  let hyp (c : MlS × Nat × Bool) : String :=
    let xs := (List.range c.2.1).map fun i => s!"x{i}"
    let all := if xs.isEmpty then "" else "∀ " ++ " ".intercalate xs ++ ", "
    s!"({all}Φ {ppN c.1} {lst xs} = some ({tm c xs})) →\n      "
  let hs := (List.range cs.length).map fun i => s!"h{i}"
  let fn := if hs.isEmpty then "fun Φ" else "fun Φ " ++ " ".intercalate hs
  let simpArgs := ", ".intercalate (b :: hs)
  let callee := " ".intercalate (cs.map fun c =>
    if c.2.2 then s!"({ident ("F_" ++ str c.1)} h)"
    else
      let us := " ".intercalate (List.replicate c.2.1 "_")
      if c.2.1 == 0 then s!"(F_some {ident ("ar_" ++ str c.1)})"
      else s!"(fun {us} => F_some ({ident ("ar_" ++ str c.1)} {us}))")
  s!"noncomputable def {ident ("s_" ++ n)} (C : Ctx){bind} :\n" ++
  "    { m : PM σ W // ∀ Φ : MlS → List W → Option (PM σ W),\n      " ++
  String.join (cs.map hyp) ++ s!"PM.retS (den C Φ {pl} {b} {ws}) = m } :=\n" ++
  s!"  ⟨_, {fn} => by lift_norm [{simpArgs}]; rfl⟩\n" ++
  s!"noncomputable def {ident ("l_" ++ n)} (C : Ctx){bind} : PM σ W := ({ident ("s_" ++ n)} C {asS}).1\n" ++
  s!"theorem {ident ("F_" ++ n)} " ++ "{C : Ctx}" ++ s!" (h : CtxOK C prog exns){bind} :\n" ++
  s!"    F (σ := σ) C prog {ppN f} {ws} = some ({ident ("l_" ++ n)} C {asS}) := by\n" ++
  s!"  rw [ConPanqueque.Lift.F_unfold h, {ident ("ar_" ++ n)}]; exact congrArg some (({ident ("s_" ++ n)} C {asS}).2 _ {callee})\n" ++
  s!"theorem {ident ("lifts_" ++ n)} " ++ "{C : Ctx}" ++ s!" (h : CtxOK C prog exns){bind} (s : St σ) :\n" ++
  s!"    RelF C (evaluateHOLFiniteState (mk C (envOf {pl} {ws}) s) {b})\n" ++
  s!"      ({ident ("l_" ++ n)} C {asS} s) :=\n" ++
  s!"  F_lifts h _ _ _ _ _ ({ident ("ar_" ++ n)} {asS}) ({ident ("F_" ++ n)} h {asS}) s\n\n"

def run (args : List String) : IO Unit := do
  match args with
  | file :: out :: ns :: sel =>
    let src ← IO.FS.readFile file
    let t0 ← IO.monoMsNow
    let ds ← match Flapjack.Parser.parseTopDecs (BitVec.ofInt 64) src with
      | .ok ds => pure ds
      | .error errs => throw (IO.userError s!"parse errors: {errs.length}")
    let hs := ds.map (declToHOL (width := 64))
    let t1 ← IO.monoMsNow
    let funs := hs.filterMap fun d => match d with
      | .function f => if sel.isEmpty || sel.contains (str f.name) then some f else none
      | _ => none
    let exns := hs.filterMap fun d => match d with
      | .exnDecl i _ => some i
      | _ => none
    let mut o := "import ConPanqueque.Lift.Ast\n\n/-! Generated by `ConPanqueque/Lift/Import.lean` from `" ++
      (file.splitOn "/").getLast! ++ "`. Do not edit. -/\n\n" ++
      "open Flapjack Flapjack.Pancake.PanLang ConPanqueque.Lift\n\nnamespace " ++ ns ++ "\n\nset_option maxRecDepth 100000\n\n"
    let mut total := 0
    for f in funs do
      let b := fixP (f.params.map Prod.fst) f.body
      total := total + count b
      o := o ++ s!"/-- `{str f.name}`: {count b} statements. -/\ndef {ident ("b_" ++ str f.name)} : ProgHOL 64 :=\n  {ppP "  " b}\n\n"
    o := o ++ "noncomputable def prog : Prog :=\n  [" ++ ",\n   ".intercalate (funs.map fun f =>
      s!"({ppN f.name}, {lst (f.params.map (fun p => ppN p.1))}, {ident ("b_" ++ str f.name)})") ++ "]\n\n"
    o := o ++ s!"def exns : List MlS := {lst (exns.map ppN)}\n\nend {ns}\n"
    IO.FS.writeFile out o
    -- the liftings, callees first; then the recursive functions and those that depend on
    -- them, with the callees not lifted so far left as `Fd`
    let pos (f : MlS) : Nat := (funs.map (·.name)).idxOf f
    let ar (f : MlS) : Nat := match funs.find? (·.name == f) with
      | some g => g.params.length
      | none => 0
    let mut done : List MlS := []
    let mut l := "import ConPanqueque.Lift.Norm\nimport " ++
      (".".intercalate ((out.splitOn ".lean").head!.splitOn "/")) ++
      "\n\n/-! Generated by `ConPanqueque/Lift/Import.lean`. Do not edit. -/\n\n" ++
      "open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift\n\n" ++
      "namespace " ++ ns ++ "\n\nvariable {σ : Type}\n\nset_option maxRecDepth 100000\n\n" ++
      "theorem wf : prog.all (fun e => WfP exns e.2.2) = true := by decide +kernel\n\n"
    let mut progress := true
    let mut rest := funs
    let mut nst := 0
    while progress do
      progress := false
      let mut rest' := []
      for f in rest do
        let b := fixP (f.params.map Prod.fst) f.body
        let cs := ((calls b).map Prod.fst).eraseDups
        if cs.all (fun c => done.contains c) then
          l := l ++ arText (pos f.name) f.name (f.params.map Prod.fst) ++
            liftText f.name (f.params.map Prod.fst) (cs.map fun c => (c, ar c, true))
          done := f.name :: done
          nst := nst + count b
          progress := true
        else rest' := f :: rest'
      rest := rest'.reverse
    let nrec := rest.length
    -- arities first: a recursive function's callee may come later
    let direct := done
    for f in rest do
      l := l ++ arText (pos f.name) f.name (f.params.map Prod.fst)
    for f in rest do
      let b := fixP (f.params.map Prod.fst) f.body
      let cs := ((calls b).map Prod.fst).eraseDups
      l := l ++ liftText f.name (f.params.map Prod.fst)
        (cs.map fun c => (c, ar c, direct.contains c))
      nst := nst + count b
    l := l ++ s!"end {ns}\n"
    IO.FS.writeFile ((out.splitOn ".lean").head! ++ "Lift.lean") l
    IO.println s!"lifted {funs.length} functions, {nst} statements; {nrec} of them recursive or above a recursive one"
    IO.println s!"parse {t1 - t0} ms; {funs.length} functions, {total} statements, {o.length} bytes"
  | _ => throw (IO.userError "usage: FILE.pnk OUT.lean NAMESPACE [fun ...]")

end ConPanqueque.Lift.Import

def main (args : List String) : IO Unit := ConPanqueque.Lift.Import.run args
