import ConPanqueque.NM.L2.Ctx

/-!
# NM/L2/CtxQ: a run of `nm_ctx`, whatever it answers

`Ctx2R`: as `Ctx2`, with any answer.  **`QP2.ctxR`**: the answer `true`, or any answer in mode 0, establishes `CtxRows`.
**`Ctx2R.carry`**: related tables go on being there.
-/

namespace NM.L2
open ConLeche ConLeche.Model SetTheory

universe w
variable {V : Type w} [SetTheory V] {ops : AtomOps} {io : InstOps} {li : LitOps} {lo : LvlOps}
  {cmp : LvlCmp}

/-- **A judgement below two telescopes run by the flat machine**, with the ids of the sorts of the
domains and the answer. -/
def Ctx2R (ops : AtomOps) (io : InstOps) (li : LitOps) (lo : LvlOps) (cmp : LvlCmp) (env : Env)
    (s s' : State) (n : Nat) (A B : Expr) (mode : Nat) (r : List Nat × Bool) (seg : List Snap) : Prop :=
  tyB env A = true ∧ tyB env B = true ∧
    ∃ (an bn k j f : Nat), CtOK env s ∧ NR s an A ∧ NR s bn B ∧
      ctx2 ops k
        (infer2 ops lo (leaf2 ops lo)
          (orcOf ops io li (partsOf ops io li lo cmp k) k
            (orcAt2 ops io li lo (partsOf ops io li lo cmp k) k j))
          ((partsOf ops io li lo cmp k).arms
            (orcAt2 ops io li lo (partsOf ops io li lo cmp k) k j)) k f)
        (whnf2 ops
          (steps ops io li
            ((partsOf ops io li lo cmp k).sub
              (orcAt2 ops io li lo (partsOf ops io li lo cmp k) k j)) k) f)
        (orcAt2 ops io li lo (partsOf ops io li lo cmp k) k j).conv
        (check2 ops lo (leaf2 ops lo)
          (orcOf ops io li (partsOf ops io li lo cmp k) k
            (orcAt2 ops io li lo (partsOf ops io li lo cmp k) k j))
          ((partsOf ops io li lo cmp k).arms
            (orcAt2 ops io li lo (partsOf ops io li lo cmp k) k j)) k (f + 1))
        n an bn mode (recStart s) = .ok r s' seg

theorem Ctx2R.sim (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hli : li.OK) (hlo : lo.OK)
    (hcmp : cmp.OK) {env : Env} {s s' : State} {n mode : Nat} {A B : Expr} {r : List Nat × Bool}
    {seg : List Snap} (h : Ctx2R ops io li lo cmp env s s' n A B mode r seg) :
    CtOK env s ∧ ∃ (c2 : K (List Nat × Bool)) (j f : Nat), c2 (recStart s) = .ok r s' seg ∧
      ∀ tr : Nat → Option Snap, Sim env tr (fun x => x = recStart s) c2
        (engineCtxS (Policy.trace tr) env j f n A B mode) fun s r R => LvsR s r.1 R.1 ∧ R.2 = r.2 := by
  obtain ⟨gA, gB, an, bn, k, j, f, hct, ha, hb, hrun⟩ := h
  refine ⟨hct, _, j, f, hrun, fun tr => ?_⟩
  have hPP := partsOf_ok (env := env) (tr := tr) (k := k) hops hk hio hli hlo hcmp
  have ho := tower_ok (env := env) (tr := tr) (k := k) hops hk hio hli hlo hPP j
  have hSb := hPP.sub _ _ ho
  exact (sim_ctx (env := env) (tr := tr) hops hk (k := k)
    (knot2_tower (k := k) hops hk hio hli hlo hPP j f).1
    (knot_simF' hops hk hio hli hSb k f).2.2.red ho.conv
    (knot2_tower (k := k) hops hk hio hli hlo hPP j (f + 1)).2 (tyB_sound gA).1 (tyB_sound gB).1
    n an bn mode).pre fun x _ (hx : x = _) => by subst hx; exact ⟨ha, hb⟩

/-- **The answer `true` establishes the rows**, at the levels its ids denote. -/
theorem QP2.ctxR (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hli : li.OK) (hlo : lo.OK)
    (hcmp : cmp.OK) {env : Env} {s s' : State} {n mode : Nat} {A B : Expr} {r : List Nat × Bool}
    {seg : List Snap} (h : Ctx2R ops io li lo cmp env s s' n A B mode r seg) :
    QP2 V env s s' [seg] fun m => (r.2 = true ∨ mode = 0) → CtxRows m.M n A B mode (r.1.map s'.atoms.lvl) := by
  obtain ⟨hct, c2, j, f, hrun, hsim⟩ := h.sim hops hk hio hli hlo hcmp
  refine QP2.qry (Qs := fun _ m (r : List Level × Bool) => (r.2 = true ∨ mode = 0) → CtxRows m.M n A B mode r.1)
    (cS := fun tr => engineCtxS (Policy.trace tr) env j f n A B mode)
    (R := fun s r R => LvsR s r.1 R.1 ∧ R.2 = r.2) hct hsim
    (fun _ m hoff => engineCtxS_sound m hoff h.1 h.2.1) hrun fun _ _ b _ e q hr => ?_
  rw [e.1.2]; exact q (hr.imp_left e.2.trans)

/-- Related tables go on being there. -/
theorem Ctx2R.carry (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hli : li.OK) (hlo : lo.OK)
    (hcmp : cmp.OK) {env : Env} {s s' : State} {n mode : Nat} {A B : Expr} {r : List Nat × Bool}
    {seg : List Snap} (h : Ctx2R ops io li lo cmp env s s' n A B mode r seg) (hc : ∃ t, Carry env s t) :
    ∃ t, Carry env s' t := by
  obtain ⟨hct, c2, j, n, hrun, hsim⟩ := h.sim hops hk hio hli hlo hcmp
  obtain ⟨t, hI, env₀, he, hT⟩ := hc
  obtain ⟨hIb, -⟩ := hI.setBurn none
  obtain ⟨hIs, -⟩ := hIb.setSip [] (fun _ hp => nomatch hp)
  have hTs : TRel env (recStart s) { t with burn := none, sip := [] } := (((hT.envLe he).rel hct).setBurn none).setSip [] [] rfl
  have h1 := hsim (fun j => seg[j - t.clk]?) (recStart s) { t with burn := none, sip := [] } hIs rfl hTs
  rw [hrun] at h1
  obtain ⟨hI', -, b, t', hS, hT', -⟩ := h1 fun i x hx => by show seg[t.clk + i - t.clk]? = _; rw [Nat.add_sub_cancel_left]; exact hx
  exact ⟨t', hI', env, EnvLe.refl _, hT'.toN⟩

#print axioms NM.L2.QP2.ctxR
#print axioms NM.L2.Ctx2R.carry
end NM.L2
