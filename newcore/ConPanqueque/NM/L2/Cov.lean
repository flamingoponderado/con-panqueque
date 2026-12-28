import ConPanqueque.NM.L2.Zeta
import ConPanqueque.NM.EvalTotal

/-!
# NM/L2/Cov: coverage (every closure row's frame binds what its node reads)

L1 evaluates in places where the flat machine does not (the body of a binder under its
variable, an argument the codomain does not mention); for the simulation those `eval`s must
return, which `NM.eval_total` gives for a node without `fvar` under a frame that COVERS it.
So the flat store carries the invariant

* `RCov s`: for every closure or thunk row `(n, f)`, the frame `f` covers the node `n`
  (`CovF`: L1's `Covers` on the abstractions).

It is kept by every constructor: a row that is not a closure adds nothing (`Plain`,
`RCov.plain`: `mk_app`, literals, projections, variables), a closure row is created over the
trimmed frame of a covered node (`eval_rcov`, `betaStep2_rcov`, `zeta2_rcov`).  From it:

* `RCov.wf`: **every value id denotes a `Val.WF` value**;
* `absN_noFvar`, `eval_ret`: `NM.eval` of a covered node returns.
-/

namespace NM.L2
open ConLeche

/-- The frame `f` covers the node `n`. -/
abbrev CovF (s : State) (n f : Nat) : Prop := Covers (absN s.atoms s.nodes n) (absF s f).slots

/-- A closure or thunk row is covered. -/
def RowCov (s : State) : VRec → Prop
  | .lam n f => CovF s n f
  | .pi n f => CovF s n f
  | .thunk n f => CovF s n f
  | _ => True

/-- **Coverage**: every closure and thunk row of the store is covered. -/
@[reducible] def RCov (s : State) : Prop := ∀ (id : Nat) (r : VRec), s.vals[id]? = some r → RowCov s r

/-- A row with a node and a frame (keyed by its node in the type memos, `L2/TyKey`). -/
def VRec.isClos : VRec → Bool
  | .lam _ _ => true
  | .pi _ _ => true
  | .thunk _ _ => true
  | _ => false

theorem RowCov.of_plain {s : State} {r : VRec} (h : r.isClos = false) : RowCov s r := by
  cases r <;> first | trivial | exact nomatch h

theorem CovF.mono {s s' : State} {n f : Nat} {fr : FRec} (hwf : s.WF) (hle : s.Le s')
    (hn : n < s.nodes.size) (hf : s.frames[f]? = some fr) (h : CovF s n f) : CovF s' n f := by
  show Covers _ _
  rw [absN_le hwf hle hn, absF_le hwf hle hf]
  exact h

theorem RowCov.mono {s s' : State} {id : Nat} {r : VRec} (hwf : s.WF) (hle : s.Le s')
    (hr : s.vals[id]? = some r) (h : RowCov s r) : RowCov s' r := by
  have hok := hwf.rows id r hr
  cases r with
  | lam n f =>
    obtain ⟨⟨e, _, _, he, -⟩, fr, hf, -⟩ := hok
    exact CovF.mono hwf hle (lt_of_get he) hf h
  | pi n f =>
    obtain ⟨⟨e, _, _, he, -⟩, fr, hf, -⟩ := hok
    exact CovF.mono hwf hle (lt_of_get he) hf h
  | thunk n f =>
    obtain ⟨⟨e, he⟩, fr, hf, -⟩ := hok
    exact CovF.mono hwf hle (lt_of_get he.1) hf h
  | _ => trivial

/-- Every row of `s'` is a row of `s` or not a closure. -/
@[reducible] def Plain (s s' : State) : Prop :=
  ∀ (id : Nat) (r : VRec), s'.vals[id]? = some r → s.vals[id]? = some r ∨ r.isClos = false

theorem Plain.of_vals {s s' : State} (h : s'.vals = s.vals) : Plain s s' :=
  fun _ _ hr => .inl (h ▸ hr)

theorem Plain.trans {a b c : State} (h1 : Plain a b) (h2 : Plain b c) : Plain a c :=
  fun id r hr => (h2 id r hr).elim (h1 id r) .inr

theorem RCov.plain {s s' : State} (hwf : s.WF) (hle : s.Le s') (h : RCov s) (hp : Plain s s') :
    RCov s' := fun id r hr =>
  (hp id r hr).elim (fun h0 => (h id r h0).mono hwf hle h0) RowCov.of_plain

theorem RCov.setC {s : State} (hwf : s.WF) (h : RCov s) (c' : Caches)
    (hwcc : ∀ (k r : Nat), assoc k s.c.t.wcc = some r → assoc k c'.t.wcc = some r := by
      exact fun _ _ h => h)
    (hw : ∀ (k r : Nat), assoc k s.c.t.w = some r → assoc k c'.t.w = some r := by
      exact fun _ _ h => h) :
    RCov { s with c := c' } := h.plain hwf (hwf.setC c' hwcc hw).1 (Plain.of_vals rfl)

theorem internV_rows {s s' : State} {r : VRec} {v : Nat} (h : internV r s = .ok (v, s')) :
    ∀ (id : Nat) (r' : VRec), s'.vals[id]? = some r' → s.vals[id]? = some r' ∨ r' = r := by
  unfold internV at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); exact fun _ _ hr => .inl hr
  · split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      intro id r' hr
      rcases get_push_cases hr with hr | ⟨-, rfl⟩
      · exact .inl hr
      · exact .inr rfl
    · exact nomatch h

theorem internV_le {s s' : State} {r : VRec} {v : Nat} (h : internV r s = .ok (v, s')) :
    s.Le s' := by
  unfold internV at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); exact .refl _
  · split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact ⟨.refl _, fun _ _ h => h, fun _ _ h => get_push_old h, fun _ _ h => h, rfl, rfl,
        fun _ _ h => h, fun _ _ h => h⟩
    · exact nomatch h

theorem internV_plain {s s' : State} {r : VRec} {v : Nat} (hr : r.isClos = false)
    (h : internV r s = .ok (v, s')) : Plain s s' := fun id r' hr' =>
  (internV_rows h id r' hr').elim .inl fun e => .inr (e ▸ hr)

/-- A closure row over a covered frame keeps the invariant. -/
theorem RCov.internV {s s' : State} {r : VRec} {v : Nat} (hwf : s.WF) (hcov : RCov s)
    (hr : RowCov s' r) (h : internV r s = .ok (v, s')) : RCov s' := fun id r' hr' =>
  (internV_rows h id r' hr').elim (fun h0 => (hcov id r' h0).mono hwf (internV_le h) h0)
    fun e => e ▸ hr

theorem mkApp2_plain {s s' : State} {f v : Nat} {more : List Nat}
    (h : mkApp2 f more s = .ok (v, s')) : Plain s s' := by
  unfold mkApp2 at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); exact Plain.of_vals rfl
  · split at h
    · split at h
      · exact internV_plain rfl h
      · exact nomatch h
    · split at h
      · exact internV_plain rfl h
      · exact nomatch h
    · exact nomatch h

theorem linstM_vals {ops : AtomOps} {s s1 : State} {l i l' : Nat}
    (h : linstM ops l i s = .ok (l', s1)) : s1.vals = s.vals := by
  unfold linstM at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); rfl
  · exact nomatch h

theorem lsinstM_vals {ops : AtomOps} {s s1 : State} {l i l' : Nat}
    (h : lsinstM ops l i s = .ok (l', s1)) : s1.vals = s.vals := by
  unfold lsinstM at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); rfl
  · exact nomatch h

theorem orgW_vals {wr : Bool} {f n v : Nat} {s : State} : (orgW wr f n v s).vals = s.vals := by
  unfold orgW; split <;> rfl

/-! ## Every value is well formed -/

/-- **Every value id denotes a well-formed value** (`Val.WF`: closures cover their nodes, and
`dummy` occurs only as a frame slot, hereditarily). -/
theorem RCov.wf {s : State} (hwf : s.WF) (hcov : RCov s) : ∀ id, (absV s id).WF := by
  intro id
  induction id using Nat.strongRecOn with
  | _ id ih =>
    cases hr : s.vals[id]? with
    | none => rw [absV]; simp [hr, Val.WF]
    | some r =>
      have hok := hwf.rows id r hr
      have hsz := lt_of_get hr
      have hc := hcov id r hr
      have hslots : ∀ (f : Nat) (fr : FRec), s.frames[f]? = some fr → (∀ x ∈ fr.slots, x < id) →
          WFs (fr.slots.map (absV s)) := fun f fr _ hx => WFs_iff.mpr fun v hv => by
        obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hv
        exact ih x (hx x hx')
      rw [hwf.absV_eq hr]
      cases r with
      | none => simp [absRow, Val.WF]
      | sort l => simp [absRow, Val.WF]
      | lit k x => simp [absRow, Val.WF]
      | const c ls => simp [absRow, Val.WF]
      | var l ty =>
        simp only [absRow]
        rw [Val.WF]
        exact ⟨ih ty hok.2, hwf.absV_ne_dummy hok.1 (Nat.lt_trans hok.2 hsz)⟩
      | lam n f =>
        obtain ⟨⟨e, ty, b, he, hrow⟩, fr, hf, hx⟩ := hok
        have hN : absN s.atoms s.nodes n =
            .lam (absN s.atoms s.nodes ty) (absN s.atoms s.nodes b) := by
          rw [absN_eq (hwf.nodes.kids n e he) he, hrow]; rfl
        have hc' : Covers _ _ := hc
        rw [hN, absF_of hf] at hc'
        simp only [absRow, hN, absEnv_of hf]
        rw [Val.WF]
        exact ⟨hc', hslots f fr hf hx⟩
      | pi n f =>
        obtain ⟨⟨e, ty, b, he, hrow⟩, fr, hf, hx⟩ := hok
        have hN : absN s.atoms s.nodes n =
            .forallE (absN s.atoms s.nodes ty) (absN s.atoms s.nodes b) := by
          rw [absN_eq (hwf.nodes.kids n e he) he, hrow]; rfl
        have hc' : Covers _ _ := hc
        rw [hN, absF_of hf] at hc'
        simp only [absRow, hN, absEnv_of hf]
        rw [Val.WF]
        exact ⟨hc', hslots f fr hf hx⟩
      | thunk n f =>
        obtain ⟨-, fr, hf, hx⟩ := hok
        have hc' : Covers _ _ := hc
        rw [absF_of hf] at hc'
        simp only [absRow, absEnv_of hf]
        rw [Val.WF]
        exact ⟨hc', hslots f fr hf hx⟩
      | app h args =>
        simp only [absRow]
        rw [Val.WF]
        refine ⟨⟨ih h hok.1.1.2, WFs_iff.mpr fun v hv => ?_⟩,
          hwf.absV_ne_dummy hok.1.1.1 (Nat.lt_trans hok.1.1.2 hsz), fun v hv => ?_⟩
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
          exact ih x (hok.1.2 x hx).2
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
          exact hwf.absV_ne_dummy (hok.1.2 x hx).1 (Nat.lt_trans (hok.1.2 x hx).2 hsz)
      | proj sn i v =>
        simp only [absRow]
        rw [Val.WF]
        exact ⟨ih v hok.2, hwf.absV_ne_dummy hok.1 (Nat.lt_trans hok.2 hsz)⟩

/-- The slots of every frame are well formed. -/
theorem RCov.slots {s : State} (hwf : s.WF) (hcov : RCov s) (f : Nat) :
    WFs (absF s f).slots := WFs_iff.mpr fun v hv => by
  unfold absF absEnv at hv
  split at hv
  · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hv
    exact hcov.wf hwf x
  · exact nomatch hv

/-- A covering frame is a well-formed frame of the node. -/
theorem RCov.frame {s : State} (hwf : s.WF) (hcov : RCov s) {n f : Nat} (h : CovF s n f) :
    (absF s f).WF (absN s.atoms s.nodes n) := ⟨hcov.slots hwf f, h⟩

/-- No node denotes a term with a free variable. -/
theorem absN_noFvar {a : Atoms} {ns : Array NEnt} (hok : NodesOK a ns) :
    ∀ n, (absN a ns n).hasFvar = false := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    cases h : ns[n]? with
    | none => rw [absN]; simp [h, Expr.hasFvar]
    | some e =>
      have hk := hok.kids n e h
      rw [absN_eq hk h]
      cases hrow : e.row with
      | bvar i => rfl
      | sort l => rfl
      | const c ls => rfl
      | lit k x => rfl
      | app f x hd =>
        rw [hrow] at hk
        simp [absNRow, Expr.hasFvar, ih f (hk f (by simp [NRec.kids])),
          ih x (hk x (by simp [NRec.kids]))]
      | lam ty b =>
        rw [hrow] at hk
        simp [absNRow, Expr.hasFvar, ih ty (hk ty (by simp [NRec.kids])),
          ih b (hk b (by simp [NRec.kids]))]
      | pi ty b =>
        rw [hrow] at hk
        simp [absNRow, Expr.hasFvar, ih ty (hk ty (by simp [NRec.kids])),
          ih b (hk b (by simp [NRec.kids]))]
      | letE ty x b =>
        rw [hrow] at hk
        simp [absNRow, Expr.hasFvar, ih ty (hk ty (by simp [NRec.kids])),
          ih x (hk x (by simp [NRec.kids])), ih b (hk b (by simp [NRec.kids]))]
      | proj sn i x =>
        rw [hrow] at hk
        simp [absNRow, Expr.hasFvar, ih x (hk x (by simp [NRec.kids]))]

/-- **L1's `eval` of a covered node returns.** -/
theorem eval_ret {s : State} (hwf : s.WF) {n f : Nat} (h : CovF s n f) :
    ∃ v, NM.eval (absN s.atoms s.nodes n) (absF s f) = some v :=
  eval_total h (absN_noFvar hwf.nodes n)

/-! ## `eval` keeps coverage -/

def EvalCov (ops : AtomOps) (k : Nat) : Prop :=
  ∀ (wr : Bool) (n env : Nat) (s s' : State) (v : Nat) (fr0 : FRec), s.WF → s.COK → RCov s →
    s.frames[env]? = some fr0 → CovF s n env → eval ops wr k n env s = .ok (v, s') → RCov s'

def EvalSpCov (ops : AtomOps) (k : Nat) : Prop :=
  ∀ (wr : Bool) (n fr : Nat) (s s' : State) (p : Nat × List Nat) (fr0 : FRec) (F0 : Frame),
    s.WF → s.COK → RCov s → s.frames[fr]? = some fr0 →
    NM.strictHead (absN s.atoms s.nodes n).getAppFn F0 = true → CovF s n fr →
    evalSp ops wr k n fr s = .ok (p, s') → RCov s'

theorem evalSp_cov_step {ops : AtomOps} (hops : ops.OK) {k : Nat} (ihE : EvalCov ops k)
    (ihS : EvalSpCov ops k) : EvalSpCov ops (k + 1) := by
  intro wr n fr s s' p fr0 F0 hwf hcok hcov hfr hhd hcf h
  have hsim := eval_evalSp_sim hops k
  rw [evalSp] at h
  cases hn : s.nodes[n]? with
  | none => simp [hn] at h
  | some e =>
    have hE := absN_eq (a := s.atoms) (hwf.nodes.kids n e hn) hn
    have hnn := lt_of_get hn
    cases hrow : e.row with
    | app f x hd =>
      simp only [hn, hrow] at h
      obtain ⟨⟨p1, s1⟩, h1, h⟩ := ebind_ok.mp h
      obtain ⟨⟨v, s2⟩, h2, h⟩ := ebind_ok.mp h
      dsimp only at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      have hEn : absN s.atoms s.nodes n =
          .app (absN s.atoms s.nodes f) (absN s.atoms s.nodes x) := by rw [hE, hrow]; rfl
      have hxn : x < n := hwf.nodes.kids n e hn x (by rw [hrow]; simp [NRec.kids])
      have hcf' : Covers (.app (absN s.atoms s.nodes f) (absN s.atoms s.nodes x))
          (absF s fr).slots := hEn ▸ hcf
      have hhd' : NM.strictHead (absN s.atoms s.nodes f).getAppFn F0 = true := by
        rw [hEn] at hhd; simpa [Expr.getAppFn] using hhd
      obtain ⟨hle1, hwf1, hc1, -⟩ := hsim.2 wr f fr s s1 p1 fr0 F0 hwf hcok hfr hhd' h1
      have hcov1 := ihS wr f fr s s1 p1 fr0 F0 hwf hcok hcov hfr hhd' hcf'.app.1 h1
      exact ihE wr x fr s1 s2 v fr0 hwf1 hc1 hcov1 (hle1.frames fr fr0 hfr)
        (CovF.mono hwf hle1 (Nat.lt_trans hxn hnn) hfr hcf'.app.2) h2
    | _ =>
      simp only [hn, hrow] at h
      obtain ⟨⟨h1, s1⟩, hev, h⟩ := ebind_ok.mp h
      dsimp only at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact ihE wr n fr s s1 h1 fr0 hwf hcok hcov hfr hcf hev

theorem eval_cov_step {ops : AtomOps} (hops : ops.OK) {k : Nat} (ihE : EvalCov ops k)
    (ihS : EvalSpCov ops k) : EvalCov ops (k + 1) := by
  intro wr n env s s' v fr0 hwf hcok hcov hfr hcf h
  have hsim := eval_evalSp_sim hops k
  obtain ⟨hle, -⟩ := (eval_evalSp_sim hops (k + 1)).1 wr n env s s' v fr0 hwf hcok hfr h
  rw [eval] at h
  cases hn : s.nodes[n]? with
  | none => simp [hn] at h
  | some e =>
    have hE := absN_eq (a := s.atoms) (hwf.nodes.kids n e hn) hn
    have hnn := lt_of_get hn
    -- a closure or a lazy application over the trimmed frame
    have closure : ∀ (r : VRec) (f : Nat) (s1 : State), frFor env n s = .ok (f, s1) →
        internV r s1 = .ok (v, s') → (∀ s2, CovF s2 n f → RowCov s2 r) → RCov s' := by
      intro r f s1 h1 h2 hr
      obtain ⟨hle1, hwf1, ⟨fr', hf'⟩, hv1, hF⟩ := frFor_spec hwf hn hfr h1
      have hcf1 : CovF s1 n f := by
        show Covers _ _
        rw [absN_le hwf hle1 hnn, hF]
        exact trimFor_covers hcf
      exact (hcov.plain hwf hle1 (Plain.of_vals hv1)).internV hwf1
        (hr _ (CovF.mono hwf1 (internV_le h2) (hle1.nlt hnn) hf' hcf1)) h2
    cases hrow : e.row with
    | bvar i =>
      simp only [hn, hrow] at h
      split at h
      · exact nomatch h
      · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); exact hcov
    | sort l =>
      simp only [hn, hrow] at h
      split at h
      · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); exact hcov
      · obtain ⟨⟨l', s1⟩, h1, h⟩ := ebind_ok.mp h
        obtain ⟨⟨w, s2⟩, h2, h⟩ := ebind_ok.mp h
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        exact hcov.plain hwf hle ((Plain.of_vals (linstM_vals h1)).trans
          ((internV_plain rfl h2).trans (Plain.of_vals rfl)))
    | const c ls =>
      simp only [hn, hrow] at h
      split at h
      · split at h
        · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); exact hcov
        · obtain ⟨⟨w, s1⟩, h1, h⟩ := ebind_ok.mp h
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
          exact hcov.plain hwf hle ((internV_plain rfl h1).trans (Plain.of_vals rfl))
      · split at h
        · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); exact hcov
        · obtain ⟨⟨l', s1⟩, h1, h⟩ := ebind_ok.mp h
          obtain ⟨⟨w, s2⟩, h2, h⟩ := ebind_ok.mp h
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
          exact hcov.plain hwf hle ((Plain.of_vals (lsinstM_vals h1)).trans
            ((internV_plain rfl h2).trans (Plain.of_vals rfl)))
    | lit kd x =>
      simp only [hn, hrow] at h
      exact hcov.plain hwf hle (internV_plain rfl h)
    | proj sn i e' =>
      simp only [hn, hrow] at h
      obtain ⟨⟨v1, s1⟩, h1, h⟩ := ebind_ok.mp h
      have hEn : absN s.atoms s.nodes n =
          .proj (s.atoms.name sn) i (absN s.atoms s.nodes e') := by rw [hE, hrow]; rfl
      have hcf' : Covers (.proj (s.atoms.name sn) i (absN s.atoms s.nodes e'))
          (absF s env).slots := hEn ▸ hcf
      obtain ⟨-, hwf1, -⟩ := hsim.1 wr e' env s s1 v1 fr0 hwf hcok hfr h1
      exact (ihE wr e' env s s1 v1 fr0 hwf hcok hcov hfr hcf'.proj h1).plain hwf1 (internV_le h)
        (internV_plain rfl h)
    | lam ty b =>
      simp only [hn, hrow] at h
      obtain ⟨⟨f, s1⟩, h1, h⟩ := ebind_ok.mp h
      exact closure (.lam n f) f s1 h1 h fun _ hc => hc
    | pi ty b =>
      simp only [hn, hrow] at h
      obtain ⟨⟨f, s1⟩, h1, h⟩ := ebind_ok.mp h
      exact closure (.pi n f) f s1 h1 h fun _ hc => hc
    | letE ty x b =>
      simp only [hn, hrow] at h
      obtain ⟨⟨f, s1⟩, h1, h⟩ := ebind_ok.mp h
      exact closure (.thunk n f) f s1 h1 h fun _ hc => hc
    | app f x hd =>
      simp only [hn, hrow] at h
      obtain ⟨⟨fid, s1⟩, h1, h⟩ := ebind_ok.mp h
      dsimp only at h
      split at h
      · rename_i hs
        obtain ⟨hle1, hwf1, ⟨fr', hf'⟩, hv1, hF⟩ := frFor_spec hwf hn hfr h1
        have hc1 : s1.COK := hcok.mono hwf hle1 (frFor_c h1)
        have hcov1 : RCov s1 := hcov.plain hwf hle1 (Plain.of_vals hv1)
        have hN1 := absN_le hwf hle1 hnn
        have hcf1 : CovF s1 n fid := by
          show Covers _ _
          rw [hN1, hF]
          exact trimFor_covers hcf
        split at h
        · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
          exact hcov.plain hwf hle (Plain.of_vals (orgW_vals.trans hv1))
        · obtain ⟨⟨p, s2⟩, h2, h⟩ := ebind_ok.mp h
          obtain ⟨⟨w, s3⟩, h3, h⟩ := ebind_ok.mp h
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
          obtain ⟨hhd, hhead⟩ := hwf.nodes.head n e f x hd hn hrow
          obtain ⟨ehd, hehd⟩ := get_of_lt (Nat.lt_trans hhd hnn)
          have hEn : absN s.atoms s.nodes n =
              .app (absN s.atoms s.nodes f) (absN s.atoms s.nodes x) := by rw [hE, hrow]; rfl
          have hstrict : NM.strictHead (absN s1.atoms s1.nodes n).getAppFn (absF s1 fid) =
              true := by
            rw [strictHead2_eq hwf1 (hle1.nodes hd ehd hehd) hf',
              absN_le hwf hle1 (Nat.lt_trans hhd hnn), hhead] at hs
            rw [hN1, hEn]
            simpa [Expr.getAppFn] using hs
          obtain ⟨hle2, hwf2, hc2, hp, hargs, -⟩ :=
            hsim.2 wr n fid s1 s2 p fr' _ hwf1 hc1 hf' hstrict h2
          have hcov2 := ihS wr n fid s1 s2 p fr' _ hwf1 hc1 hcov1 hf' hstrict hcf1 h2
          obtain ⟨hle3, hwf3, -⟩ := mkApp2_spec hwf2 hp hargs h3
          have hcov3 := hcov2.plain hwf2 hle3 (mkApp2_plain h3)
          have hcov4 := hcov3.setC hwf3 { s3.c with ev := ((fid, n), w) :: s3.c.ev }
          unfold orgW
          split
          · exact hcov4.setC (hwf3.setC _).2 _
          · exact hcov4
      · obtain ⟨hle1, hwf1, ⟨fr', hf'⟩, hv1, hF⟩ := frFor_spec hwf hn hfr h1
        have hcf1 : CovF s1 n fid := by
          show Covers _ _
          rw [absN_le hwf hle1 hnn, hF]
          exact trimFor_covers hcf
        exact (hcov.plain hwf hle1 (Plain.of_vals hv1)).internV (r := .thunk n fid) hwf1
          (CovF.mono hwf1 (internV_le h) (hle1.nlt hnn) hf' hcf1) h

theorem eval_evalSp_cov {ops : AtomOps} (hops : ops.OK) :
    ∀ k, EvalCov ops k ∧ EvalSpCov ops k
  | 0 => ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ h => by simp [eval] at h,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by simp [evalSp] at h⟩
  | k + 1 =>
    have ih := eval_evalSp_cov hops k
    ⟨eval_cov_step hops ih.1 ih.2, evalSp_cov_step hops ih.1 ih.2⟩

/-- **`eval` keeps coverage**, from a frame that covers the node. -/
theorem eval_rcov {ops : AtomOps} (hops : ops.OK) {wr : Bool} {k n env v : Nat} {s s' : State}
    {fr0 : FRec} (hwf : s.WF) (hc : s.COK) (hcov : RCov s) (hfr : s.frames[env]? = some fr0)
    (hcf : CovF s n env) (h : eval ops wr k n env s = .ok (v, s')) : RCov s' :=
  (eval_evalSp_cov hops k).1 wr n env s s' v fr0 hwf hc hcov hfr hcf h

/-! ## β and ζ keep coverage -/

/-- The body the β step reaches is covered by the frame extended with the consumed
arguments. -/
theorem beta_covers {ty b : Expr} {slots xs : List Val} {n : Nat}
    (hcov : Covers (.lam ty b) slots) (hn : xs.length = (betaTarget b n).1 + 1)
    (hxs : ∀ x ∈ xs, x.isDummy = false) : Covers (betaTarget b n).2 (xs.reverse ++ slots) := by
  obtain ⟨-, bs, hs⟩ := betaTarget_spec b n
  have hstrip : (Expr.lam ty b).stripLams xs.reverse.length =
      some (ty :: bs, (betaTarget b n).2) := by
    rw [List.length_reverse, hn]; simp only [Expr.stripLams, hs, Option.map_some]
  exact Covers.stripLams hstrip hcov fun x hx => hxs x (List.mem_reverse.mp hx)

theorem frMake_vals {s s1 : State} {env n f : Nat} {pend : List Nat}
    (h : frMake env n pend s = .ok (f, s1)) : s1.vals = s.vals := by
  unfold frMake at h
  split at h
  · unfold internF at h
    split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); rfl
    · split at h
      · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); rfl
      · exact nomatch h
  · exact nomatch h

theorem betaStep2_rcov {ops : AtomOps} (hops : ops.OK) {k f a n fr v : Nat}
    {rest rest' : List Nat} {s s' : State} (hwf : s.WF) (hc : s.COK) (hcov : RCov s)
    (hf : s.vals[f]? = some (.lam n fr)) (ha : 0 < a ∧ a < s.vals.size)
    (hrest : ∀ x ∈ rest, 0 < x ∧ x < s.vals.size)
    (h : betaStep2 ops k f a rest s = .ok ((v, rest'), s')) : RCov s' := by
  have hcf : Covers _ _ := hcov f _ hf
  obtain ⟨⟨e, tn, bn, he, hrow⟩, fr0, hfr, -⟩ := hwf.rows f _ hf
  have hkids := hwf.nodes.kids n e he
  have hN : absN s.atoms s.nodes n =
      .lam (absN s.atoms s.nodes tn) (absN s.atoms s.nodes bn) := by
    rw [absN_eq hkids he, hrow]; rfl
  have hbn : bn < s.nodes.size :=
    Nat.lt_trans (hkids bn (by rw [hrow]; simp [NRec.kids])) (lt_of_get he)
  rw [hN] at hcf
  unfold betaStep2 at h
  simp only [hf, he, hrow] at h
  obtain ⟨ht1, ht2⟩ := betaTarget2_spec hwf.nodes rest.length hbn
  have hj := (betaTarget_spec (absN s.atoms s.nodes bn) rest.length).1
  have hbc := beta_covers (n := rest.length)
    (xs := (a :: rest.take (betaTarget2 s bn rest.length).1).map (absV s)) hcf
    (by rw [ht2] at hj ⊢; simp only [List.length_map, List.length_cons, List.length_take]
        have : (betaTarget2 s bn rest.length).1 ≤ rest.length := hj
        omega)
    (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hwf.absV_ne_dummy ha.1 ha.2
      · exact hwf.absV_ne_dummy (hrest y (List.mem_of_mem_take hy)).1
          (hrest y (List.mem_of_mem_take hy)).2)
  rw [ht2] at hbc
  generalize betaTarget2 s bn rest.length = t at h ht1 ht2 hbc
  obtain ⟨⟨fid, s1⟩, h1, h⟩ := ebind_ok.mp h
  obtain ⟨⟨w, s2⟩, h2, h⟩ := ebind_ok.mp h
  obtain ⟨et, het⟩ := get_of_lt ht1
  obtain ⟨hle1, hwf1, ⟨fr', hf'⟩, hv1, hF⟩ := frMake_spec hwf het hfr (fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha.2
    · exact (hrest x (List.mem_of_mem_take hx)).2) h1
  dsimp only at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  refine eval_rcov hops hwf1 (hc.mono hwf hle1 (frMake_c h1))
    (hcov.plain hwf hle1 (Plain.of_vals hv1)) hf' ?_ h2
  show Covers _ _
  rw [absN_le hwf hle1 ht1, hF]
  exact trimFor_covers hbc

theorem zeta2_rcov {ops : AtomOps} (hops : ops.OK) {k v n f ty x b r : Nat} {e : NEnt}
    {s s' : State} (hwf : s.WF) (hc : s.COK) (hcov : RCov s)
    (hv : s.vals[v]? = some (.thunk n f)) (he : s.nodes[n]? = some e)
    (hrow : e.row = .letE ty x b) (h : zeta2 ops k v s = .ok (r, s')) : RCov s' := by
  have hcf : Covers _ _ := hcov v _ hv
  obtain ⟨-, fr0, hfr, -⟩ := hwf.rows v _ hv
  have hkids := hwf.nodes.kids n e he
  have hN : absN s.atoms s.nodes n = .letE (absN s.atoms s.nodes ty) (absN s.atoms s.nodes x)
      (absN s.atoms s.nodes b) := by
    rw [absN_eq hkids he, hrow]; rfl
  have hbn : b < s.nodes.size :=
    Nat.lt_trans (hkids b (by rw [hrow]; simp [NRec.kids])) (lt_of_get he)
  rw [hN] at hcf
  unfold zeta2 at h
  simp only [hv, he, hrow] at h
  obtain ⟨⟨xv, s1⟩, h1, h⟩ := ebind_ok.mp h
  obtain ⟨⟨fid, s2⟩, h2, h⟩ := ebind_ok.mp h
  dsimp only at h
  obtain ⟨hle1, hwf1, hc1, hx0, hxv, -⟩ := eval_sim hops hwf hc hfr h1
  have hcov1 := eval_rcov hops hwf hc hcov hfr hcf.letVal h1
  obtain ⟨eb, heb⟩ := get_of_lt hbn
  obtain ⟨hle2, hwf2, ⟨fr', hf'⟩, hv2, hF⟩ := frMake_spec hwf1 (hle1.nodes b eb heb)
    (hle1.frames f fr0 hfr) (fun y hy => by obtain rfl := List.mem_singleton.mp hy; exact hxv) h2
  refine eval_rcov hops hwf2 (hc1.mono hwf1 hle2 (frMake_c h2))
    (hcov1.plain hwf1 hle2 (Plain.of_vals hv2)) hf' ?_ h
  show Covers _ _
  rw [absN_le hwf1 hle2 (lt_of_get (hle1.nodes b eb heb)), absN_le hwf hle1 hbn, hF,
    absN_le hwf hle1 hbn, absF_le hwf hle1 hfr]
  exact trimFor_covers (fr := ⟨_, _⟩) (hcf.letBody (hwf1.absV_ne_dummy hx0 hxv))

theorem fresh2_plain {l ty v : Nat} {s s' : State} (h : fresh2 l ty s = .ok (v, s')) :
    Plain s s' := internV_plain rfl h

end NM.L2

#print axioms NM.L2.RCov.wf
#print axioms NM.L2.eval_rcov
#print axioms NM.L2.betaStep2_rcov
