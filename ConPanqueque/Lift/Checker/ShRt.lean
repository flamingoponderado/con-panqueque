import ConPanqueque.Lift.Checker.NmLift

/-!
# a lifted text in pieces

The text of a long function is one large term.  `split_text f, p` gives names to its parts: what stands behind a sequence, and the body of a loop, becomes a
definition of its own (`p_1`, `p_2`, …, the inner ones first), and the part around it refers to it by name.  All of them are equal to the text by definition;
the kernel checks that wherever one is used for the other.
-/

open Lean Meta Elab Command

namespace ConPanqueque.Lift

partial def splitText (pre : Name) (e C σ : Expr) (ctr : IO.Ref Nat) : MetaM Expr := do
  let rec go (e : Expr) : MetaM Expr := do
    let mk (k : Expr) : MetaM Expr := do
      let k' ← go k
      if k'.hasLooseBVars then return k'
      ctr.modify (· + 1)
      let n := pre.appendAfter s!"_{← ctr.get}"
      let v ← mkLambdaFVars #[σ, C] k'
      addDecl (.defnDecl { name := n, levelParams := [], type := ← inferType v, value := v, hints := .abbrev, safety := .safe })
      return mkAppN (mkConst n) #[σ, C]
    if e.isAppOfArity ``PM.seqS 3 then
      let a := e.getAppArgs
      return mkAppN e.getAppFn #[a[0]!, ← go a[1]!, ← mk a[2]!]
    if e.isAppOfArity ``PM.while 4 then
      let a := e.getAppArgs
      return mkAppN e.getAppFn #[a[0]!, a[1]!, ← mk a[2]!, a[3]!]
    match e with
    | .app f a => return .app (← go f) (← go a)
    | .lam n t b i => return .lam n t (← go b) i
    | _ => return e
  go e

elab "split_text " f:ident ", " p:ident : command => liftTermElabM do
  let some v := (← getConstInfo (← realizeGlobalConstNoOverload f)).value? | throwError "no value"
  let ns ← getCurrNamespace
  let ctr ← IO.mkRef 0
  lambdaTelescope v fun xs b => do
    let b := b.headBeta
    unless b.isAppOf ``Subtype.mk do throwError "not a lifted text"
    let r ← splitText (ns ++ p.getId) b.getAppArgs[2]! xs[1]! xs[0]! ctr
    let v ← mkLambdaFVars xs r
    addDecl (.defnDecl { name := ns ++ p.getId, levelParams := [], type := ← inferType v, value := v, hints := .abbrev, safety := .safe })

end ConPanqueque.Lift

namespace ConPanqueque.Lift.Sh
split_text Nm.«s_sc_run», run

theorem run_eq {σ : Type} (C : Ctx) (a b c : W) : Nm.l_sc_run (σ := σ) C a b c = run C a b c := rfl
end ConPanqueque.Lift.Sh
