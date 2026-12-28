import ConPanqueque.NM.L2.Record
import ConPanqueque.NM.Closed

/-!
# NM/L2/RecRows: an accepted record of the flat machine gives its rows

`Rec2G`: the run of a record whose name may have a gate.  **`QP2.recG`**: it establishes `ValueRows`.  **`QP2.thm`**: the run of a closed statement and its proof establishes `Thm`.
-/

namespace NM.L2
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory

universe w
variable {V : Type w} [SetTheory V] {ops : AtomOps} {io : InstOps} {li : LitOps} {lo : LvlOps} {cmp : LvlCmp}

/-- **A record accepted by the flat machine, at any fresh name.** -/
def Rec2G (ops : AtomOps) (io : InstOps) (li : LitOps) (lo : LvlOps) (cmp : LvlCmp) (env : Env) (s s' : State) (cv : ConstantVal) (value : Expr) (isThm : Bool) (seg : List Snap) : Prop :=
  HeaderG env cv ∧ ValueGuards env cv value ∧
    ∃ (tn vn k j n : Nat),
      CtOK env s ∧ NR s tn cv.type ∧ NR s vn value ∧
        engineRecord2 ops cmp k
          (infer2 ops lo (leaf2 ops lo)
            (orcOf ops io li (partsOf ops io li lo cmp k) k
              (orcAt2 ops io li lo (partsOf ops io li lo cmp k) k j))
            ((partsOf ops io li lo cmp k).arms
              (orcAt2 ops io li lo (partsOf ops io li lo cmp k) k j)) k n)
          (whnf2 ops
            (steps ops io li
              ((partsOf ops io li lo cmp k).sub
                (orcAt2 ops io li lo (partsOf ops io li lo cmp k) k j)) k) n)
          (check2 ops lo (leaf2 ops lo)
            (orcOf ops io li (partsOf ops io li lo cmp k) k
              (orcAt2 ops io li lo (partsOf ops io li lo cmp k) k j))
            ((partsOf ops io li lo cmp k).arms
              (orcAt2 ops io li lo (partsOf ops io li lo cmp k) k j)) k (n + 1))
          tn vn isThm (recStart s) = .ok true s' seg

/-- The run of such a record simulates a computation of L1's engine. -/
theorem Rec2G.sim (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hli : li.OK) (hlo : lo.OK) (hcmp : cmp.OK) {env : Env} {s s' : State} {cv : ConstantVal} {value : Expr} {isThm : Bool} {seg : List Snap}
    (h : Rec2G ops io li lo cmp env s s' cv value isThm seg) : CtOK env s ∧ ∃ (c2 : K Bool) (j n : Nat), c2 (recStart s) = .ok true s' seg ∧
      ∀ tr : Nat → Option Snap, Sim env tr (fun x => x = recStart s) c2 (engineRecordS (Policy.trace tr) env j n cv value isThm) BR := by
  obtain ⟨g, gv, tn, vn, k, j, n, hct, hnt, hnv, hrun⟩ := h
  refine ⟨hct, _, j, n, hrun, fun tr => ?_⟩
  have hPP := partsOf_ok (env := env) (tr := tr) (k := k) hops hk hio hli hlo hcmp
  have ho := tower_ok (env := env) (tr := tr) (k := k) hops hk hio hli hlo hPP j
  have hSb := hPP.sub _ _ ho
  rw [engineRecordS_eq]
  exact (sim_engineRecord (env := env) (tr := tr) hops hk hcmp (k := k)
    (knot2_tower (k := k) hops hk hio hli hlo hPP j n).1
    (knot_simF' hops hk hio hli hSb k n).2.2.red
    (knot2_tower (k := k) hops hk hio hli hlo hPP j (n + 1)).2 g.closed gv.closed tn vn isThm).pre fun x _ (hx : x = _) => by subst hx; exact ⟨hnt, hnv⟩

theorem QP2.recG (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hli : li.OK) (hlo : lo.OK) (hcmp : cmp.OK) {env : Env} {s s' : State} {cv : ConstantVal} {value : Expr} {isThm : Bool} {seg : List Snap}
    (h : Rec2G ops io li lo cmp env s s' cv value isThm seg) : QP2 V env s s' [seg] fun m => ValueRows m.M cv value ∧ (isThm = true → PropRows m.M cv) := by
  obtain ⟨hct, c2, j, n, hrun, hsim⟩ := h.sim hops hk hio hli hlo hcmp
  exact QP2.qry (Qs := fun _ m r => r = true → ValueRows m.M cv value ∧ (isThm = true → PropRows m.M cv)) (cS := fun tr => engineRecordS (Policy.trace tr) env j n cv value isThm) (R := BR) hct
    hsim (fun _ m hoff => engineRecordS_sound m hoff h.1 h.2.1) hrun fun _ _ _ _ e q => q e

/-- Related tables go on being there. -/
theorem Rec2G.carry (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hli : li.OK) (hlo : lo.OK) (hcmp : cmp.OK) {env : Env} {s s' : State} {cv : ConstantVal} {value : Expr} {isThm : Bool} {seg : List Snap}
    (h : Rec2G ops io li lo cmp env s s' cv value isThm seg) (hc : ∃ t, Carry env s t) : ∃ t, Carry env s' t := by
  obtain ⟨hct, c2, j, n, hrun, hsim⟩ := h.sim hops hk hio hli hlo hcmp
  obtain ⟨t, hI, env₀, he, hT⟩ := hc
  obtain ⟨hIb, -⟩ := hI.setBurn none
  obtain ⟨hIs, -⟩ := hIb.setSip [] (fun _ hp => nomatch hp)
  have hTs : TRel env (recStart s) { t with burn := none, sip := [] } := (((hT.envLe he).rel hct).setBurn none).setSip [] [] rfl
  have h1 := hsim (fun j => seg[j - t.clk]?) (recStart s) { t with burn := none, sip := [] } hIs rfl hTs
  rw [hrun] at h1
  obtain ⟨hI', -, b, t', hS, hT', -⟩ := h1 fun i x hx => by show seg[t.clk + i - t.clk]? = _; rw [Nat.add_sub_cancel_left]; exact hx
  exact ⟨t', hI', env, EnvLe.refl _, hT'.toN⟩

/-! ### Closed statements -/

/-- A name with a number after a number. -/
def numNm (k : Nat) : Name := .num .anonymous k

/-- There is always a name that no constant has. -/
theorem fresh_num (env : Env) : ∃ k, env.find? (numNm k) = none := by
  have h : ∀ l : List ConstantInfo, ∃ B : Nat, ∀ c ∈ l, ∀ k, c.name = numNm k → k < B := by
    intro l
    induction l with
    | nil => exact ⟨0, fun _ h => nomatch h⟩
    | cons c l ih =>
      obtain ⟨B, ih⟩ := ih
      by_cases hc : ∃ k, c.name = numNm k
      · obtain ⟨k0, h0⟩ := hc
        refine ⟨max B (k0 + 1), fun d hd k hk => ?_⟩
        rcases List.mem_cons.1 hd with rfl | hd
        · have : k0 = k := by have e := h0.symm.trans hk; unfold numNm at e; injection e
          omega
        · have := ih d hd k hk; omega
      · refine ⟨B, fun d hd k hk => ?_⟩
        rcases List.mem_cons.1 hd with rfl | hd
        · exact absurd ⟨k, hk⟩ hc
        · exact ih d hd k hk
  obtain ⟨B, hB⟩ := h env.consts
  refine ⟨B, ?_⟩
  cases hf : env.find? (numNm B) with
  | none => rfl
  | some c => exact absurd (hB c (Env.find?_mem hf) B (Env.find?_name hf)) (Nat.lt_irrefl _)

/-- A closed term of the environment without level parameters. -/
structure ClB (env : Env) (e : Expr) : Prop where
  loose : e.looseBVarsBounded 0 = true
  nofvar : e.hasFvar = false
  lps : e.allLevelParamsDefined [] = true
  resolve : e.constsResolve env = true

/-- **A closed statement and its proof accepted by the flat machine.** -/
def Thm2 (ops : AtomOps) (io : InstOps) (li : LitOps) (lo : LvlOps) (cmp : LvlCmp) (env : Env) (s s' : State) (stmt proof : Expr) (seg : List Snap) : Prop :=
  ∃ nm : Name, Rec2G ops io li lo cmp env s s' ⟨nm, [], stmt⟩ proof true seg

theorem header_num {env : Env} {stmt : Expr} (h : ClB env stmt) : ∃ nm : Name, HeaderG env ⟨nm, [], stmt⟩ := by
  obtain ⟨k, hk⟩ := fresh_num env
  exact ⟨numNm k, hk, h.loose, h.nofvar, h.lps, h.resolve, litShapeAt_of_reservedRec rfl, rfl⟩

/-- **It is a theorem of the model.** -/
theorem QP2.thm (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hli : li.OK) (hlo : lo.OK) (hcmp : cmp.OK) {env : Env} {s s' : State} {stmt proof : Expr} {seg : List Snap}
    (h : Thm2 ops io li lo cmp env s s' stmt proof seg) : QP2 V env s s' [seg] fun m => Thm m.M stmt := by
  obtain ⟨nm, h⟩ := h
  exact (QP2.recG hops hk hio hli hlo hcmp h).mono fun m _ q => Thm.of_rows q.1
end NM.L2
#print axioms NM.L2.QP2.thm
