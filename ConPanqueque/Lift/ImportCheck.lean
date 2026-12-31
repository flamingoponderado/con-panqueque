import ConPanqueque.Lift.Import
import ConPanqueque.Lift.Checker.Nm

/-! Checks, for the program text (`build/nm.pnk`, or `$NM_PNK`), the hypothesis `parsed.map declToHOL = declsNm inl` of the theorems about the
machine code, by evaluation: `Nm.prog` and `Nm.exns` are evaluated as they stand in the compiled module, and compared with
what the compiler's parser gives for the text, exception by exception and function by function (name, parameters, body), in
order; every shape must be one word and no function exported.  Fails if anything differs.  Prints the number of functions, and
how many are marked `inline` (`inl` in the theorem).

`lake build` runs it on `build/nm.pnk`, the text that `scripts/generate.sh` generated the program from.  For another text:
    NM_PNK=FILE.pnk lake lean ConPanqueque/Lift/ImportCheck.lean -/

open Lean Meta Flapjack Flapjack.Pancake.PanLang ConPanqueque.Lift ConPanqueque.Lift.Import

unsafe def progV : MetaM ConPanqueque.Lift.Prog := do
  let some ci := (← getEnv).find? ``Nm.prog | throwError "no program"
  evalExpr ConPanqueque.Lift.Prog (mkConst ``ConPanqueque.Lift.Prog) ci.value!

/-- The body as text; everything a body can hold is printed, but for the forms that the lift does not have. -/
def txt (p : ProgHOL 64) : Except String String :=
  let s := ppP "" p
  if (s.splitOn "UNSUPPORTED").length = 1 then .ok s else .error "a form the lift does not have"

unsafe def checkText : MetaM Unit := do
  let f := (← IO.getEnv "NM_PNK").getD "build/nm.pnk"
  let ds ← match Flapjack.Parser.parseTopDecs (BitVec.ofInt 64) (← IO.FS.readFile f) with
    | .error e => throwError "parse errors: {e.length}"
    | .ok ds => pure (ds.map (declToHOL (width := 64)))
  let P ← progV
  let mut xs := Nm.exns
  let mut fs := P
  let mut inl : Nat := 0
  for d in ds do
    match d with
    | .exnDecl n sh =>
      let x :: r := xs | throwError "an exception too many: {str n}"
      unless n.explode == x.explode && ppSh sh == ppSh .one && fs.length == P.length do throwError "exception {str n}"
      xs := r
    | .function g =>
      let (n, ps, b) :: r := fs | throwError "a function too many: {str g.name}"
      let b1 ← ofExcept (txt b)
      let b2 ← ofExcept (txt g.body)
      unless g.name.explode == n.explode && g.params.map (·.1.explode) == ps.map (·.explode) && b1 == b2 do throwError "function {str g.name} differs"
      unless g.params.all (fun q => ppSh q.2 == ppSh .one) && ppSh g.returnShape == ppSh .one && !g.exported do throwError "function {str g.name}: shapes or export"
      if g.inline then inl := inl + 1
      fs := r
    | _ => throwError "a declaration of another kind"
  unless xs.isEmpty && fs.isEmpty do throwError "declarations are missing in the text"
  logInfo m!"the same: {P.length} functions, {Nm.exns.length} exception; {inl} marked inline"

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
#eval checkText
