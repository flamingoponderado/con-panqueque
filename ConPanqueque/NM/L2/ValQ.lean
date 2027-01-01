import ConPanqueque.NM.L2.RecRows
import ConPanqueque.NM.Gate
import ConPanqueque.NM.Sh.Accept

/-!
# NM/L2/ValQ: a record with a value, whoever checked it

**`ValQ`**: between two states of the flat machine the rows of a record were established, by the machine or by the core on shared terms (`Settled`).
With the guards of the front door that justifies the record: **`ValQ.thm`**, **`ValQ.defn`**, **`ValQ.opq`**.
-/

namespace NM.L2
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory

universe w
variable {V : Type w} [SetTheory V] {env : Env} {s s' s'' : State} {cv : ConstantVal} {value : Expr}

/-- **The rows of a record**, for a theorem with its proposition. -/
def ValQ (V : Type w) [SetTheory V] (env : Env) (s s' : State) (cv : ConstantVal) (value : Expr) (thm : Bool) : Prop :=
  ∃ L, QP2 V env s s' L fun m => ValueRows m.M cv value ∧ (thm = true → PropRows m.M cv)

/-- Nothing was asked, and what was known of the tables is known. -/
theorem QP2.skp (h : ∀ t, Carry env s t → ∃ t0 : St, t0.Sub t ∧ t0.clk = t.clk ∧ Carry env s' t0) : QP2 V env s s' [] fun _ => True := fun _ t _ hC => by
  obtain ⟨t0, h1, h2, h3⟩ := h t hC
  exact ⟨t0, fun m _ hI => ⟨trivial, hI.weaken h1⟩, by rw [h2]; rfl, h3⟩

/-- What the core on shared terms has settled. -/
theorem ValQ.settled {thm : Bool} (h : ∀ t, Carry env s t → ∃ t0 : St, t0.Sub t ∧ t0.clk = t.clk ∧ Carry env s' t0) (hs : NM.Sh.Settled env cv.type value thm) (g : HeaderG env cv) (gv : ValueGuards env cv value) : ValQ V env s s' cv value thm :=
  ⟨[], (QP2.skp h).mono fun m hoff _ => hs.rows m (fun φ => rulesInputsS_of m hoff φ) g.nofvar g.closed gv.nofvar gv.closed⟩

theorem SemStep.thm (g : HeaderGuards env cv) : SemStep V env (.thmDecl cv value) (env.consC (thmC cv)) fun m => ValueRows m.M cv value ∧ PropRows m.M cv where
  step m _ hcov _ h := thmStepSem m hcov g h.1 h.2
  nat hN := (PlainStep.cons (c := thmC cv) g.unreserved).nat hN
  fresh c hc := by rw [List.mem_singleton.mp hc]; exact g.fresh
  nodup := List.pairwise_singleton _ _
  tables _ ht := nomatch ht
  push := rfl
  rd _ _ h := nomatch h

theorem SemStep.defn {hint : ReducibilityHint} (g : HeaderGuards env cv) (gv : ValueGuards env cv value) : SemStep V env (.defnDecl cv value hint) (env.consC (defnC cv value hint)) fun m => ValueRows m.M cv value where
  step m _ hcov _ h := defnStepSem m hcov hint g gv h
  nat hN := (PlainStep.cons (c := defnC cv value hint) g.unreserved).nat hN
  fresh c hc := by rw [List.mem_singleton.mp hc]; exact g.fresh
  nodup := List.pairwise_singleton _ _
  tables _ ht := nomatch ht
  push := rfl
  rd _ _ h := nomatch h

theorem SemStep.opq (g : HeaderGuards env cv) (gv : ValueGuards env cv value) (hnr : cv.name ∉ reduceOpNames) : SemStep V env (.opaqueDecl cv value) (env.consC (.axiomInfo cv)) fun m => ValueRows m.M cv value where
  step m _ hcov _ h := opaqueStepSem m hcov g gv h hnr
  nat hN := (PlainStep.cons (c := .axiomInfo cv) g.unreserved).nat hN
  fresh c hc := by rw [List.mem_singleton.mp hc]; exact g.fresh
  nodup := List.pairwise_singleton _ _
  tables _ ht := nomatch ht
  push := rfl
  rd _ _ h := nomatch h

theorem ValQ.thm (h : ValQ V env s s' cv value true) (g : HeaderGuards env cv) : ∃ L, Oth2 V env s (.thmDecl cv value) (env.consC (thmC cv)) s' L :=
  h.imp fun _ q => ⟨_, q.mono fun _ _ x => ⟨x.1, x.2 rfl⟩, SemStep.thm g⟩

theorem ValQ.defn {hint : ReducibilityHint} {b : Bool} (h : ValQ V env s s' cv value b) (g : HeaderGuards env cv) (gv : ValueGuards env cv value) : ∃ L, Oth2 V env s (.defnDecl cv value hint) (env.consC (defnC cv value hint)) s' L :=
  h.imp fun _ q => ⟨_, q.mono fun _ _ x => x.1, SemStep.defn g gv⟩

theorem ValQ.opq {b : Bool} (h : ValQ V env s s' cv value b) (g : HeaderGuards env cv) (gv : ValueGuards env cv value) (hnr : cv.name ∉ reduceOpNames) : ∃ L, Oth2 V env s (.opaqueDecl cv value) (env.consC (.axiomInfo cv)) s' L :=
  h.imp fun _ q => ⟨_, q.mono fun _ _ x => x.1, SemStep.opq g gv hnr⟩
end NM.L2
#print axioms NM.L2.ValQ.thm
#print axioms NM.L2.ValQ.defn
#print axioms NM.L2.ValQ.opq
