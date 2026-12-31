import ConPanqueque.NM.Blk.Scope
import ConPanqueque.NM.Blk.SemOps

/-!
# NM/Blk/ConstQ: a constant of the block passes con-leche's header check

**`CvQ`**: what `q_const` establishes of a constant of the block, at the model of the environment before it.
**`CvQ.check`**: then `checkConstantVal` accepts it over the true answers, in an environment that has the constants of
the telescope.
-/

namespace NM.Blk
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules
open ConLeche.Verify (Res EnvExt)

universe w
variable {V : Type w} [SetTheory V]

/-- **The tests without a model.** -/
structure CvS (env : Env) (n : Name) (ps : List Name) (t : Expr) : Prop where
  fresh : env.find? n = none
  op : natOpName n = false
  red : n ∉ reduceOpNames
  sor : n ≠ sorryAxName
  lit : litShapeOk (.axiomInfo ⟨n, ps, t⟩) = true
  nd : Name.nodup ps = true
  cl : t.looseBVarsBounded 0 = true
  nf : t.hasFvar = false

/-- **What is asked about it.** -/
def CvQ (env : Env) (M : Name → List Nat → V) (Q : QCtx) (T : Nat → Expr) (ps : List Name) (t : Expr) : Prop :=
  ∃ cx d us, ScoQ env Q T cx d ps t ∧ TypedQ env M Q T cx d us t

/-- **The environment `env'` has the constants of the telescope** besides those of `env`; their levels are the parameters `ps`. -/
structure Stg (Q : QCtx) (T : Nat → Expr) (env env' : Env) (ps : List Name) : Prop where
  has : QHasT Q T env'
  old : ∀ n, (env.find? n).isSome = true → (env'.find? n).isSome = true
  lv : ∀ {c j}, Q.pos c = some j → Q.lv j = ps.map Level.param

theorem Stg.qin {Q : QCtx} {T : Nat → Expr} {env env' : Env} {ps : List Name} (h : Stg Q T env env' ps) (lp : Option (List Name)) (hl : ∀ qs, lp = some qs → qs = ps) : QIn Q env env' lp where
  old := h.old
  new q := by obtain ⟨ci, h1, -⟩ := h.has.has q; rw [h1]; rfl
  lv q qs e := by
    obtain rfl := hl qs e
    rw [h.lv q, List.all_eq_true]
    intro u hu
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hu
    simp only [Level.allParamsDefined, List.contains_iff_mem]; exact hp

theorem QHasT.ext {Q : QCtx} {T : Nat → Expr} {env env' : Env} (h : QHasT Q T env) (hx : env' = env ∨ EnvExt env env') : QHasT Q T env' := by
  rcases hx with rfl | hx
  · exact h
  · exact ⟨h.lt, h.inj, fun q => (h.has q).imp fun ci hc => ⟨hx.find _ _ hc.1, hc.2⟩⟩

/-- **A checked type has a sort**, at every model of the extensions. -/
theorem TypedQ.row {env env' : Env} {M : Name → List Nat → V} {Q : QCtx} {T : Nat → Expr} {cx : Nat → Option Expr} {d : Nat} {us : List Level} {e : Expr} (h : TypedQ env M Q T cx d us e) (hQ : QHasT Q T env') (hr : Res env' e) (d' : Nat) :
    InfRow V env M env' d' e (.sort (us.getD (Q.nq + d) .zero)) :=
  ⟨⟨hr, by obtain ⟨_, _, -, -, -, h4, -⟩ := h; exact h4⟩, fun env'' hx m hM _ φ => (h.says m hM (hQ.ext hx) φ).2 d'⟩

/-- **The header check.** -/
theorem CvQ.check {env env' : Env} {M : Name → List Nat → V} {Q : QCtx} {T : Nat → Expr} {n : Name} {ps : List Name} {t : Expr} (h : CvQ env M Q T ps t) (hs : CvS env n ps t) (hf : env'.find? n = none) (hQ : Stg Q T env env' ps) (s : Level) :
    checkConstantVal (semOps V env M s) env' ⟨n, ps, t⟩ = .ok () ∧ ∃ u, InfRow V env M env' 0 t (.sort u) := by
  obtain ⟨cx, d, us, h1, h2⟩ := h
  obtain ⟨r1, r2⟩ := h1.says (hQ.qin (some ps) fun _ e => (Option.some.inj e).symm)
  have hi := h2.row hQ.has r1 0
  obtain ⟨t', v, e1, e2, -⟩ := semSort_ok (s := s) hi
  refine ⟨?_, _, hi⟩
  have hred : reduceOpNames.contains n = false := by rw [List.contains_eq_mem]; exact decide_eq_false hs.red
  have hsor : sorryAxNameAt n = false := by unfold sorryAxNameAt; exact beq_eq_false_iff_ne.2 hs.sor
  unfold checkConstantVal
  simp only [hf, hs.op, hred, hsor, hs.lit, hs.nd, hs.cl, hs.nf, r2, show Expr.constsResolve env' t = true from r1, Option.isSome_none, Bool.false_and, bind, Except.bind, pure, Except.pure, e1, e2, if_true, Bool.false_eq_true, if_false, ite_true, ite_false]
end NM.Blk
#print axioms NM.Blk.CvQ.check
