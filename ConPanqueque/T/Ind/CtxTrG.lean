import ConPanqueque.T.CtxTr
import ConPanqueque.T.Decl.ConstsResolve

/-!
# `ctx_trg h`: `ctx_tr h` at a general context

`ctx_tr h` compares the two contexts field by field at every step; when the goal's context holds a grown
environment or heap image, each comparison may unfold it.  `ctx_trg h` first replaces the fields a bundle does not
read (heap image, store floor, saved memos, environment) by variables, transports the bundle once at that general
context, and then instantiates the variables with the goal's own fields.

The bundles read one thing of the constant index: its literal names (`Comp.AllCodes`).  When the goal's index is not
the hypothesis's, the two lists of literal names are equal by computation, or by two `LitsPinned` facts in the
local context.
-/

open Lean Meta Elab Tactic

namespace ConPanqueque.T.Ind.CtxTrG

open ConRon.Arena ConPanqueque.T

/-- `fe` with the literal names `l`. -/
@[reducible] def withLits (fe : IFEnv) (l : List NIdx) : IFEnv := { fe with base := { fe.base with lits := l } }

theorem withLits_eq {fe fe0 : IFEnv} (h : fe.base.lits = fe0.base.lits) : withLits fe fe0.base.lits = fe := by
  unfold withLits; rw [← h]

theorem lits_of {fe fe0 : IFEnv} {p : Pins} (h : Decl.LitsPinned fe p) (h0 : Decl.LitsPinned fe0 p) :
    fe.base.lits = fe0.base.lits := h.trans h0.symm

/-- The contexts occurring in `e` (outermost occurrences, without bound variables). -/
partial def ctxs (e : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
  if (e.isApp || e.isFVar) && !e.hasLooseBVars then
    let t ← whnfR (← inferType e)
    if t.isConstOf ``Ctx then return if acc.contains e then acc else acc.push e
  match e with
  | .app f a => ctxs a (← ctxs f acc)
  | .lam _ t b _ | .forallE _ t b _ => ctxs b (← ctxs t acc)
  | .letE _ t v b _ => ctxs b (← ctxs v (← ctxs t acc))
  | .mdata _ b | .proj _ _ b => ctxs b acc
  | _ => return acc

/-- The fields a code bundle does not read (`fe`: but for its literal names). -/
def free : List Name := [`H, `saved, `St, `fe, `EH, `envM, `tblM]

/-- The literal names of `fe'` and `fe` are equal: by computation, or by `LitsPinned` facts in context. -/
def litsEq? (fe' fe : Expr) : MetaM (Option Expr) := do
  let L e := do mkProjection (← mkProjection e `base) `lits
  let mut l' : Array Expr := #[]
  let mut l : Array Expr := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``Decl.LitsPinned 2 then
      let a := t.getAppArgs[0]!
      if ← withNewMCtxDepth (isDefEq a fe') then l' := l'.push d.toExpr
      if ← withNewMCtxDepth (isDefEq a fe) then l := l.push d.toExpr
  for a in l' do
    for b in l do
      try return some (← mkAppM ``lits_of #[a, b]) catch _ => pure ()
  if ← isDefEq (← L fe') (← L fe) then
    return some (← mkExpectedTypeHint (← mkEqRefl (← L fe)) (← mkEq (← L fe') (← L fe)))
  return none

elab "ctx_trg " h:term : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  let h ← instantiateMVars (← elabTerm h none)
  let ht ← instantiateMVars (← inferType h)
  let v ← do
    if let (#[c'], #[c]) := (← ctxs goal #[], ← ctxs ht #[]) then
      if c' == c then pure h else
      let fs := getStructureFields (← getEnv) ``Ctx
      let vals ← fs.mapM fun f => mkProjection (if free.contains f then c' else c) f
      let fe' ← mkProjection c' `fe
      let fe ← mkProjection c `fe
      let sameFe ← withReducibleAndInstances (isDefEq fe' fe)
      let hb ← if sameFe then pure none else litsEq? fe' fe
      let decls ← (fs.toList.filter free.contains).mapM fun f => do
        let t ← inferType (← mkProjection c' f)
        return (f, fun (_ : Array Expr) => (pure t : TacticM Expr))
      withLocalDeclsD decls.toArray fun xs => do
        let mk (feOf : Expr → TacticM Expr) : TacticM Expr := do
          let mut args := #[]
          let mut i := 0
          for f in fs, w in vals do
            if free.contains f then
              args := args.push (← if f == `fe then feOf xs[i]! else pure xs[i]!)
              i := i + 1
            else args := args.push w
          let c'' := mkAppN (.const ``Ctx.mk []) args
          return goal.replace fun e => if e == c' then some c'' else none
        let as := (fs.zip vals).filterMap fun (f, w) => if free.contains f then some w else none
        if sameFe then
          let g ← mk fun _ => pure fe
          return (← mkLambdaFVars xs (← mkExpectedTypeHint (← CtxTr.tr h g) g)).beta as
        match hb with
        | none =>
          let g ← mk pure
          return (← mkLambdaFVars xs (← mkExpectedTypeHint (← CtxTr.tr h g) g)).beta as
        | some hb =>
          let l ← mkProjection (← mkProjection fe `base) `lits
          let g ← mk fun x => return mkApp2 (.const ``withLits []) x l
          let p := (← mkLambdaFVars xs (← mkExpectedTypeHint (← CtxTr.tr h g) g)).beta as
          let some k := (fs.toList.filter free.contains).idxOf? `fe | throwError "ctx_trg: no index field"
          let mot ← mkLambdaFVars #[xs[k]!] (((← mkLambdaFVars (xs.eraseIdx! k) (← mk pure))).beta (as.eraseIdx! k))
          let e ← mkAppM ``withLits_eq #[hb]
          mkEqMP (← mkCongrArg mot e) p
    else CtxTr.tr h goal
  closeMainGoal `ctx_trg v

end ConPanqueque.T.Ind.CtxTrG
