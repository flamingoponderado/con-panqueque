import ConPanqueque.Lift.Checker.McCase

/-!
The body of the loop in `m_run`, cut into named pieces.

`cut_def N := A at p₁ p₂ …` defines `N` as the part of the program `A` (a function of the context and of the lists of variables) at the given place: `m` and `k` are the first part and the rest of `m; k`, `a` and `b` the branches of a
test, `r` what is done with a call's result, `i` the body of a loop.  The parts are definitionally what stands in the lifted text; nothing is trusted here.
-/

namespace ConPanqueque.Lift.Stores
open Lean Meta Elab Command

private partial def descend (e : Expr) (p : List String) (fvs : Array Expr) (k : Expr → Array Expr → MetaM α) : MetaM α := do
  let e := e.headBeta
  match e with
  | .lam .. => lambdaBoundedTelescope e 1 fun xs b => descend b p (fvs ++ xs) k
  | .mdata _ e => descend e p fvs k
  | _ => match p with
    | [] => k e fvs
    | w :: p =>
      let fn := e.getAppFn.constName?.getD .anonymous
      let as := e.getAppArgs
      let n := as.size
      let bad : MetaM α := throwError "no part {w} in {fn}"
      match fn.getString!, w with
      | "seqS", "m" | "popS", "m" | "retS", "m" | "ite", "b" | "ev", "k" | "upd", "k" | "seqS", "k" => 
        let i := if fn.getString! == "seqS" && w == "m" then n - 2 else n - 1
        descend as[i]! p fvs k
      | "ite", "a" => descend as[n - 2]! p fvs k
      | "while", "i" => descend as[n - 2]! p fvs k
      | "call", "r" => descend as[n - 2]! p fvs k
      | _, _ => bad

elab "cut_def " n:ident " := " a:ident " at " p:ident* : command => liftTermElabM do
  let c ← realizeGlobalConstNoOverloadWithInfo a
  let ci ← getConstInfo c
  let ns ← getCurrNamespace
  let nm := ns ++ n.getId
  let v := ci.value!
  lambdaTelescope v fun xs b => do
    -- the text itself, when `A` is a lifted function
    let b := if b.isAppOf ``Subtype.mk then b.getAppArgs[b.getAppNumArgs - 2]! else b
    descend b (p.toList.map (·.getId.toString)) xs fun e fvs => do
      let used := (collectFVars {} e).fvarSet
      let fvs := fvs.filter fun f => used.contains f.fvarId! || f == fvs[0]! || f == fvs[1]!
      let val ← mkLambdaFVars fvs e
      let ty ← inferType val
      addDecl (.defnDecl { name := nm, levelParams := ci.levelParams, type := ty, value := val, hints := .regular 1000, safety := .safe })
      logInfo m!"{nm} : {ty}"


-- the loop's body
cut_def runBody := Nm.s_m_run at k m k m m i
-- its three parts: a node, a reference, a constant
cut_def runNode := runBody at m a
cut_def runRef := runBody at k m a
cut_def runConst := runBody at k k
-- a reference that is not a constant's
cut_def refRest := runRef at k
-- a node
cut_def nodeApp1 := runNode at k m m a
cut_def nodeR1 := runNode at k m k
cut_def nodeLam := nodeR1 at m a
cut_def nodeR2 := nodeR1 at k
cut_def nodeVar := nodeR2 at m a
cut_def nodeR3 := nodeR2 at k
cut_def nodeConst := nodeR3 at m a
cut_def nodeR4 := nodeR3 at k
cut_def nodeApp2 := nodeR4 at m a
cut_def nodeR5 := nodeR4 at k
cut_def nodeLet := nodeR5 at m a
cut_def nodeR6 := nodeR5 at k
cut_def nodeProj := nodeR6 at m a
cut_def nodeLast := nodeR6 at k
-- a constant
cut_def constDef := runConst at k k k m m a
cut_def constR1 := runConst at k k k m k
cut_def constRec := constR1 at m a
cut_def constR2 := constR1 at k
cut_def constCtor := constR2 at m a
cut_def constObj := constR2 at k
-- the unfolding of a definition
cut_def defNat := constDef at k m
cut_def defR1 := constDef at k k
-- the unfolding itself
cut_def defDelta := defR1 at k k k k k k a k k k
end ConPanqueque.Lift.Stores
