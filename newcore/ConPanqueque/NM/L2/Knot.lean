import ConPanqueque.NM.L2.NodeStep
import ConPanqueque.NM.L2.Lit

/-!
# NM/L2/Knot: the fuel knot of inference on the flat stores

* `Orc2`, `Orc2.OK`: **the oracle contract of inference**: a conversion test that simulates
  `O.conv` (`CvSim`; to be discharged by the flat conversion, U6) and the two reductions at
  every fuel (`RedSimW`, `RedSimC`; `orc2_ok` builds them from `knot_simF'`).
* `Arms`, `Arms.OK`: the arms of the walks that are not yet flat text, each with the statement
  it must satisfy against the L1 text (L2-ARCH 9.1 lists them): the value step of the full
  grade (`valStepS`: the memo at the value, the origin, `inferStepS`), the projection arm of
  the node step, the value step and the projection arm of the cheap grade.
* `litTy2`, `leaf2`, `leaf2_ok`: the literal leaf and the leaves of the flat machine.
* `inferPiIO2`, `nodeStepIO2`: the node step of the cheap grade (`sim_nodeStepIO`).
* `inferIO2`/`inferION2` and `inferP2`/`infer2`/`check2`: **the knots**
  (`infer_val_io`/`infer(·, ·, 0)` and `infer_val_full`/`infer(·, ·, 1)`/`check_ty`), by
  recursion on fuel, call for call like L1's `inferIOS`/`inferIONS` and
  `inferPS`/`inferNS`/`checkS`.
* **`knotIO_sim`, `knot2_sim`**: at every fuel they simulate L1's knots.  `check2` at fuel `1`
  fails at a λ-type (L1's `checkS 1` may answer from the verdict memo there; the callees of
  `sim_checkT` need positive fuel), which the direction of the simulation allows.
-/

namespace NM.L2
open ConLeche

section
variable {env : Env} {tr : Nat → Option Snap}

/-- A cheap value walk simulates L1's. -/
def IoSim (env : Env) (tr : Nat → Option Snap) (inf2 : Nat → K Nat)
    (infS : Val → NM.M St Val) : Prop :=
  ∀ v X, Sim env tr (fun s => VR s v X) (inf2 v) (infS X) VR

/-- A cheap node walk simulates L1's. -/
def IoNSim (env : Env) (tr : Nat → Option Snap) (inf2 : Nat → Nat → K Nat)
    (infS : Expr → Frame → NM.M St Val) : Prop :=
  ∀ n f e fr, Covers e fr.slots →
    Sim env tr (fun s => NR s n e ∧ FR s f fr) (inf2 n f) (infS e fr) VR

/-- A value walk with origins simulates L1's. -/
def InfPSim (env : Env) (tr : Nat → Option Snap) (inf2 : Nat → K (T2 × Pend2))
    (infS : Val → NM.M St (TVal × Pend)) : Prop :=
  ∀ v X, Sim env tr (fun s => VR s v X) (inf2 v) (infS X) TPR

/-! ## The literal leaf, and the leaves of the flat machine -/

/-- `intern(V_CONST, c, 0)`. -/
theorem sim_internConst {c : Nat} {N : Name} :
    Sim env tr (fun s => s.atoms.name c = N) (K.lift (internV (.const c 0)))
      (Pure.pure (Val.const N []) : NM.M St Val) VR := by
  refine Sim.lift fun s v s' hI hp hm => ?_
  obtain ⟨hle, hwf, hv0, hv, habs⟩ := internV_abs hI.wf (r := .const c 0) hI.wf.atoms.nls
    (fun hh => nomatch hh) hm
  have hc := internV_c hm
  exact ⟨hle, hwf, hI.cok.mono hI.wf hle hc, internV_atoms hm ▸ hI.inj, by rw [hc], by rw [hc],
    hI.cov.plain hI.wf hle (internV_plain rfl hm), ⟨hv0, hv⟩, by
      rw [habs]; simp only [absRow]; rw [hp, hI.wf.atoms.lvls0]⟩

/-- **The type of a literal node** (`nat_type`, `str_type`, `bytes_type`: `13_tc.pk:542-550`):
the type constant, under the flag of its kind. -/
def litTy2 (n : Nat) : K Nat :=
  K.read (fun s => (nodeRow s n, s.cfg, s.atoms)) >>= fun q =>
    match q.1 with
    | some (.lit kd x) =>
      match q.2.2.lit kd x with
      | .natVal _ =>
        if q.2.1.natLit = true then K.lift (internV (.const q.2.1.natTy 0)) else K.fail .internal
      | .strVal _ =>
        if q.2.1.strOk = true then K.lift (internV (.const q.2.1.strTy 0)) else K.fail .internal
      | .byteArrayVal _ =>
        if q.2.1.bytesOk = true then K.lift (internV (.const q.2.1.bytesTy 0))
        else K.fail .internal
    | _ => K.fail .internal

/-- **The literal leaf satisfies `Leaf2.OK.lit`.** -/
theorem sim_litTy (n : Nat) (l : Literal) :
    Sim env tr (fun s => NR s n (.lit l)) (litTy2 n) (M.lift (litType env l)) VR := by
  unfold litTy2
  refine Sim.readLT fun s0 hI0 hn hct _ => ?_
  obtain ⟨en, hen⟩ := get_of_lt hn.1
  have hrow : nodeRow s0 n = some en.row := by simp [nodeRow, hen]
  have habs := absN_eq (a := s0.atoms) (hI0.wf.nodes.kids n en hen) hen
  rw [hn.2] at habs
  rw [hrow]
  cases hr : en.row with
  | lit kd x =>
    rw [hr] at habs
    obtain rfl : l = s0.atoms.lit kd x := Expr.lit.inj habs
    dsimp only
    cases hl : s0.atoms.lit kd x with
    | natVal m =>
      dsimp only
      by_cases hf : s0.cfg.natLit = true
      · have hf' : natLitStored env = true := by rw [← hct.natLit]; exact hf
        rw [ite_eq_left hf]
        show Sim env tr _ _ (M.lift (if natLitStored env = true then _ else _)) _
        rw [ite_eq_left hf']
        exact sim_internConst.pre (by rintro s - rfl; exact hct.natTy)
      · rw [ite_eq_right hf]; exact Sim.fail
    | strVal m =>
      dsimp only
      by_cases hf : s0.cfg.strOk = true
      · have hf' : strLitStored env = true ∧ strTableOk env = true := by
          rw [hct.strOk] at hf; simpa using hf
        rw [ite_eq_left hf]
        show Sim env tr _ _ (M.lift (if strLitStored env = true ∧ strTableOk env = true then _
          else _)) _
        rw [ite_eq_left hf']
        exact sim_internConst.pre (by rintro s - rfl; exact hct.strTy)
      · rw [ite_eq_right hf]; exact Sim.fail
    | byteArrayVal m =>
      dsimp only
      by_cases hf : s0.cfg.bytesOk = true
      · have hf' : byteLitStored env = true ∧ byteTableOk env = true := by
          rw [hct.bytesOk] at hf; simpa using hf
        rw [ite_eq_left hf]
        show Sim env tr _ _ (M.lift (if byteLitStored env = true ∧ byteTableOk env = true then _
          else _)) _
        rw [ite_eq_left hf']
        exact sim_internConst.pre (by rintro s - rfl; exact hct.bytesTy)
      · rw [ite_eq_right hf]; exact Sim.fail
  | _ => exact Sim.fail

/-- The leaves of the flat machine. -/
def leaf2 (ops : AtomOps) (lo : LvlOps) : Leaf2 where
  sortTy := sortTy2 ops lo
  litTy := litTy2

/-- **The leaves of the flat machine satisfy `Leaf2.OK`.** -/
theorem leaf2_ok {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {lo : LvlOps}
    (hlo : lo.OK) : (leaf2 ops lo).OK env tr where
  sort := sim_sortTy hops hk hlo
  lit := sim_litTy

/-! ## The node step of the cheap grade -/

/-- **The `N_PI` arm of `infer(n, env, 0)`** (`13_tc.pk:575-586` with `full == 0`): as
`inferPi2`, the two types being values. -/
def inferPiIO2 (ops : AtomOps) (lo : LvlOps) (k : Nat) (wh2 : Nat → K Nat)
    (inf2 : Nat → Nat → K Nat) (dn bn f : Nat) : K Nat :=
  K.snap >>= fun _ =>
    inf2 dn f >>= fun td => ensureSort2 wh2 td >>= fun u1 =>
      K.lift (eval ops false k dn f) >>= fun d =>
        K.lift (freshF f d) >>= fun x =>
          K.lift (frMake f bn [x]) >>= fun f2 =>
            K.snap >>= fun _ =>
              inf2 bn f2 >>= fun tb => ensureSort2 wh2 tb >>= fun u2 =>
                K.lift (atomM fun a => lo.imax a u1 u2) >>= fun l => K.lift (internV (.sort l))

/-- **The cheap `N_PI` arm is L1's `inferPiIOS`.** -/
theorem sim_inferPiIO {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {lo : LvlOps}
    (hlo : lo.OK) {O : OracleS St} {m k : Nat} {wh2 : Nat → K Nat}
    (hwh : RedSim env tr wh2 (whnfS (Policy.trace tr) O env m)) {inf2 : Nat → Nat → K Nat}
    {infS : Expr → Frame → NM.M St Val} (hinf : IoNSim env tr inf2 infS)
    {dn bn f : Nat} {ty b : Expr} {inst : Inst} {slots : List Val}
    (hcv : Covers (.forallE ty b) slots) :
    Sim env tr (fun s => NR s dn ty ∧ NR s bn b ∧ FR s f ⟨inst, slots⟩)
      (inferPiIO2 ops lo k wh2 inf2 dn bn f)
      (inferPiIOS (rcS (Policy.trace tr)) (whnfS (Policy.trace tr) O env m)
        (fun e fr _ => infS e fr) ty b inst slots) VR := by
  refine Sim.fix fun s0 hI0 ⟨hnd, hnb, hf⟩ => ?_
  obtain ⟨dom, body, hcd, hdom, hcb, hbody⟩ := binder_evals (inst := inst) hI0 hnd hnb
    (fun i hi => by simp [Expr.hasLooseBVar, hi]) (fun i hi => by simp [Expr.hasLooseBVar, hi])
    hcv
  have hvd := eval_vd hdom
  unfold inferPiIO2 inferPiIOS
  rw [hdom]
  dsimp only
  rw [hbody]
  dsimp only
  refine Sim.bindF sim_snap fun _ _ s1 hI1 hle1 _ => ?_
  refine Sim.bindF ((hinf dn f ty ⟨inst, slots⟩ hcd).pre (by
    rintro s - rfl; exact ⟨hnd.mono hI0.wf hle1, hf.mono hI0.wf hle1⟩))
    fun td TD s2 hI2 hle2 htd => ?_
  refine Sim.bindF ((sim_ensureSort hwh td TD).pre (by rintro s - rfl; exact htd))
    fun u1 U1 s2' hI2' hle2' hu1 => ?_
  have hle02 := (hle1.trans hle2).trans hle2'
  refine Sim.bindLF (b := dom) (R := VR) ((sim_evalP hops hk hcd hdom).pre (by
    rintro s - rfl; exact ⟨hnd.mono hI0.wf hle02, hf.mono hI0.wf hle02⟩))
    fun d s3 hI3 hle3 hd => ?_
  have hle03 := hle02.trans hle3
  refine Sim.bindLF (b := fresh (vds slots) dom) (R := VR)
    ((sim_fresh (fr := ⟨inst, slots⟩) hvd).pre (by
      rintro s - rfl; exact ⟨hf.mono hI0.wf hle03, hd⟩)) fun x s4 hI4 hle4 hx => ?_
  have hle04 := hle03.trans hle4
  refine Sim.bindLF (b := trimFor b ⟨inst, fresh (vds slots) dom :: slots⟩) (R := FR)
    ((sim_frOpen (fr := ⟨inst, slots⟩)).pre (by
      rintro s - rfl; exact ⟨hnb.mono hI0.wf hle04, hf.mono hI0.wf hle04, hx⟩))
    fun f2 s5 hI5 hle5 hf2 => ?_
  have hle05 := hle04.trans hle5
  refine Sim.bindF sim_snap fun _ _ s6 hI6 hle6 _ => ?_
  refine Sim.bindF ((hinf bn f2 b _ (trimFor_covers hcb)).pre (by
    rintro s - rfl; exact ⟨hnb.mono hI0.wf (hle05.trans hle6), hf2.mono hI5.wf hle6⟩))
    fun tb TB s7 hI7 hle7 htb => ?_
  refine Sim.bindF ((sim_ensureSort hwh tb TB).pre (by rintro s - rfl; exact htb))
    fun u2 U2 s8 hI8 hle8 hu2 => ?_
  have hu1' : LvR s8 u1 U1 :=
    hu1.mono (hle3.trans (hle4.trans (hle5.trans (hle6.trans (hle7.trans hle8)))))
  refine Sim.bindLF (b := Level.imax U1 U2) (R := LvR) (sim_atom fun s l' a' hI hs hm => ?_)
    fun l s9 hI9 hle9 hl => ?_
  · subst hs
    obtain ⟨hx', h1, h2⟩ := hlo.imax _ _ _ _ _ hu1'.1 hu2.1 hm
    exact ⟨hx', hlo.imaxInj _ _ _ _ _ hI.inj hm, h1, by rw [h2, hu1'.2, hu2.2]⟩
  exact sim_internSort.pre (by rintro s - rfl; exact hl)

/-- **One step of the cheap node walk** (`infer(n, env, 0)` after the `T_TYI` miss): a `∀`
types its sub-nodes; the projection arm is a parameter. -/
def nodeStepIO2 (ops : AtomOps) (lo : LvlOps) (k : Nat) (wh2 : Nat → K Nat)
    (infn2 : Nat → Nat → K Nat) (proj2 : Nat → Nat → K Nat) (n f : Nat) : K Nat :=
  K.read (fun s => nodeRow s n) >>= fun r =>
    match r with
    | some (.pi dn bn) => inferPiIO2 ops lo k wh2 infn2 dn bn f
    | some (.proj _ _ _) => proj2 n f
    | _ => K.fail .internal

/-- **The cheap node step on ids is L1's `nodeStepIOS`**, for every projection arm that
simulates L1's. -/
theorem sim_nodeStepIO {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {lo : LvlOps}
    (hlo : lo.OK) {O : OracleS St} {m k : Nat} {wh2 : Nat → K Nat}
    (hwh : RedSim env tr wh2 (whnfS (Policy.trace tr) O env m))
    {infn2 : Nat → Nat → K Nat} {infnS : Expr → Frame → NM.M St Val}
    (hinf : IoNSim env tr infn2 infnS) {infvS : Val → NM.M St Val}
    {proj2 : Nat → Nat → K Nat}
    (hproj : ∀ n f sn i x fr, Covers (.proj sn i x) fr.slots →
      Sim env tr (fun s => NR s n (.proj sn i x) ∧ FR s f fr) (proj2 n f)
        (nodeStepIOS env (guardMemoS (Policy.trace tr)) (rcS (Policy.trace tr)) (whnfS (Policy.trace tr) O env m) infnS infvS
          (.proj sn i x) fr) VR)
    (n f : Nat) (e : Expr) (fr : Frame) (hcv : Covers e fr.slots) :
    Sim env tr (fun s => NR s n e ∧ FR s f fr) (nodeStepIO2 ops lo k wh2 infn2 proj2 n f)
      (nodeStepIOS env (guardMemoS (Policy.trace tr)) (rcS (Policy.trace tr)) (whnfS (Policy.trace tr) O env m) infnS infvS
        e fr) VR := by
  unfold nodeStepIO2
  refine Sim.readL fun s0 hI0 ⟨hn, hf⟩ => ?_
  obtain ⟨en, hen⟩ := get_of_lt hn.1
  have hkids := hI0.wf.nodes.kids n en hen
  have hrow : nodeRow s0 n = some en.row := by simp [nodeRow, hen]
  have habs := absN_eq (a := s0.atoms) hkids hen
  rw [hn.2] at habs
  have hkid : ∀ x ∈ en.row.kids, NR s0 x (absN s0.atoms s0.nodes x) :=
    fun x hx => ⟨Nat.lt_trans (hkids x hx) hn.1, rfl⟩
  have hfr : FR s0 f ⟨fr.inst, fr.slots⟩ := hf
  rw [hrow]
  cases hr : en.row with
  | pi dn bn =>
    rw [hr] at habs hkid
    obtain rfl : e = .forallE (absN s0.atoms s0.nodes dn) (absN s0.atoms s0.nodes bn) := habs
    dsimp only
    exact (sim_inferPiIO hops hk hlo hwh hinf hcv).pre (by
      rintro s - rfl
      exact ⟨hkid dn (by simp [NRec.kids]), hkid bn (by simp [NRec.kids]), hfr⟩)
  | proj sn i x =>
    rw [hr] at habs
    obtain rfl : e = .proj (s0.atoms.name sn) i (absN s0.atoms s0.nodes x) := habs
    dsimp only
    exact (hproj n f _ i _ fr hcv).pre (by rintro s - rfl; exact ⟨hn, hf⟩)
  | _ => exact Sim.fail

/-! ## The oracle of inference -/

/-- **What inference calls and does not define**: the conversion test and the two reductions
(at a fuel). -/
structure Orc2 where
  cv : Nat → Nat → K Bool
  wh : Nat → Nat → K Nat
  wc : Nat → Nat → K Nat

/-- **The oracle contract.** -/
structure Orc2.OK (o : Orc2) (env : Env) (tr : Nat → Option Snap) (O : OracleS St) : Prop where
  cv : CvSim env tr o.cv O.conv
  wh : ∀ n, RedSimW env tr (o.wh n) (whnfS (Policy.trace tr) O env n)
  wc : ∀ n, RedSimC env tr (o.wc n) (whnfCoreS (Policy.trace tr) O env n true)

/-- The oracle whose reductions are the flat weak-head machine. -/
noncomputable def orc2 (ops : AtomOps) (io : InstOps) (li : LitOps) (Sb : Sub) (k : Nat)
    (cv : Nat → Nat → K Bool) : Orc2 where
  cv := cv
  wh := whnf2 ops (steps ops io li Sb k)
  wc := fun n => whnfCore2 ops (steps ops io li Sb k) n true

theorem orc2_ok {ops : AtomOps} {io : InstOps} {li : LitOps} {Sb : Sub} {O : OracleS St}
    (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hli : li.OK) (hSb : Sb.OK env tr O)
    (k : Nat) {cv : Nat → Nat → K Bool} (hcv : CvSim env tr cv O.conv) :
    (orc2 ops io li Sb k cv).OK env tr O where
  cv := hcv
  wh := fun n => (knot_simF' hops hk hio hli hSb k n).2.2
  wc := fun n => (knot_simF' hops hk hio hli hSb k n).2.1 true

/-! ## The L1 text of the value steps -/

/-- L1's `inferPS` at a value that is not typed through a node: the memo at the value, the
origin, the step. -/
def valStepS (O : OracleS St) (env : Env) (tr : Nat → Option Snap) (n : Nat)
    (infpS : Val → NM.M St (TVal × Pend)) (infnS : Expr → Frame → NM.M St (TVal × Pend))
    (chkS : Val → TVal → Val → NM.M St Bool)
    (infioS : Val → NM.M St Val) (v : Val) : NM.M St (TVal × Pend) :=
  memoF (getTyf v) (putTyf (Policy.trace tr) v)
    (getOrg >>= fun org =>
      match orgNode org v with
      | some (e, fr) => infnS e fr
      | none =>
        inferStepS env (guardMemoS (Policy.trace tr)) (rcS (Policy.trace tr))
          (rhS (Policy.trace tr))
          (whnfS (Policy.trace tr) O env n) infpS (fun e fr _ => dropN infnS e fr) chkS infioS
          v)

/-- L1's `inferIOS` at a value that is not a `∀`-closure. -/
def ioStepS (O : OracleS St) (env : Env) (tr : Nat → Option Snap) (n : Nat)
    (infioS : Val → NM.M St Val) (v : Val) : NM.M St Val :=
  memo (getTyio v) (putTyio (Policy.trace tr) v)
    (inferIOStepS (rcS (Policy.trace tr)) env (guardMemoS (Policy.trace tr))
      (whnfCoreS (Policy.trace tr) O env n true)
      (whnfS (Policy.trace tr) O env n) infioS v)

theorem inferPS_val {O : OracleS St} {n : Nat} {X : Val}
    (h : kindV X ≠ 5 ∧ kindV X ≠ 6 ∧ kindV X ≠ 9) :
    inferPS (Policy.trace tr) O env (n + 1) X =
      valStepS O env tr n (inferPS (Policy.trace tr) O env n) (inferNS (Policy.trace tr) O env n)
        (checkS (Policy.trace tr) O env n)
        (inferIOS (Policy.trace tr) O env n) X := by
  cases X <;> first
    | (exfalso; simp [kindV] at h; done)
    | (rw [inferPS] <;> first | rfl | (intros; contradiction))

theorem inferIOS_val {O : OracleS St} {n : Nat} {X : Val} (h : kindV X ≠ 6) :
    inferIOS (Policy.trace tr) O env (n + 1) X =
      ioStepS O env tr n (inferIOS (Policy.trace tr) O env n) X := by
  cases X <;> first
    | (exfalso; simp [kindV] at h; done)
    | (rw [inferIOS] <;> first | rfl | (intros; contradiction))

/-! ## The arms that are parameters -/

/-- **The arms of the walks that are not yet flat text.**  Each takes the walks it calls and the
fuel of its callees. -/
structure Arms where
  /-- `infer_val_full_x` at a value that is not a thunk or a closure (the value walk, the
  node walk, the check, the cheap value walk, the fuel of the callees, the value). -/
  valP : (Nat → K (T2 × Pend2)) → (Nat → Nat → K (T2 × Pend2)) → (T2 → Nat → K Bool) →
    (Nat → K Nat) → Nat → Nat → K (T2 × Pend2)
  /-- `infer_proj` at the full grade: node and frame. -/
  proj : (Nat → Nat → K (T2 × Pend2)) → (Nat → K Nat) → Nat → Nat → Nat → K (T2 × Pend2)
  /-- `infer_val_io` at a value that is not a `∀`-closure. -/
  ioVal : (Nat → K Nat) → Nat → Nat → K Nat
  /-- `infer_proj` at the cheap grade: node and frame. -/
  ioProj : (Nat → Nat → K Nat) → (Nat → K Nat) → Nat → Nat → Nat → K Nat

/-- **The statements of the arms**, against the L1 text, for every callee that simulates. -/
structure Arms.OK (A : Arms) (env : Env) (tr : Nat → Option Snap) (O : OracleS St) : Prop where
  valP : ∀ (m : Nat) infp2 infpS infn2 infnS chk2 chkS infio2 infioS,
    InfPSim env tr infp2 infpS → InfNSim env tr infn2 infnS →
    ChkSim env tr chk2 chkS → IoSim env tr infio2 infioS → ∀ v X,
    kindV X ≠ 5 ∧ kindV X ≠ 6 ∧ kindV X ≠ 9 →
    Sim env tr (fun s => VR s v X) (A.valP infp2 infn2 chk2 infio2 m v)
      (valStepS O env tr m infpS infnS chkS infioS X) TPR
  proj : ∀ (m : Nat) infn2 infnS infv2 infvS (chkS : Val → TVal → Val → NM.M St Bool),
    InfNSim env tr infn2 infnS → IoSim env tr infv2 infvS →
    ∀ n f sn i x fr, Covers (.proj sn i x) fr.slots →
      Sim env tr (fun s => NR s n (.proj sn i x) ∧ FR s f fr) (A.proj infn2 infv2 m n f)
        (nodeStepS env (guardMemoS (Policy.trace tr)) (rcS (Policy.trace tr)) (whnfS (Policy.trace tr) O env m) infnS chkS
          infvS (.proj sn i x) fr) TPR
  ioVal : ∀ (m : Nat) infio2 infioS, IoSim env tr infio2 infioS → ∀ v X, kindV X ≠ 6 →
    Sim env tr (fun s => VR s v X) (A.ioVal infio2 m v) (ioStepS O env tr m infioS X) VR
  ioProj : ∀ (m : Nat) infn2 infnS infv2 infvS, IoNSim env tr infn2 infnS →
    IoSim env tr infv2 infvS → ∀ n f sn i x fr, Covers (.proj sn i x) fr.slots →
      Sim env tr (fun s => NR s n (.proj sn i x) ∧ FR s f fr) (A.ioProj infn2 infv2 m n f)
        (nodeStepIOS env (guardMemoS (Policy.trace tr)) (rcS (Policy.trace tr)) (whnfS (Policy.trace tr) O env m) infnS infvS
          (.proj sn i x) fr) VR

/-! ## A value typed through its node -/

theorem ioSel {α : Type} (r : VRec) (x : Nat → Nat → α) (y : α) :
    (¬∃ pn pf, r = .pi pn pf) →
    (match r with
      | .pi pn pf => x pn pf
      | _ => y) = y := by
  intro h
  cases r <;> first | rfl | exact absurd ⟨_, _, rfl⟩ h

theorem pSel {α : Type} (r : VRec) (x : Nat → Nat → α) (y : α) :
    (¬∃ a f, r = .lam a f ∨ r = .pi a f ∨ r = .thunk a f) →
    (match r with
      | .thunk a f => x a f
      | .lam a f => x a f
      | .pi a f => x a f
      | _ => y) = y := by
  intro h
  cases r <;> first
    | rfl
    | exact absurd ⟨_, _, .inl rfl⟩ h
    | exact absurd ⟨_, _, .inr (.inl rfl)⟩ h
    | exact absurd ⟨_, _, .inr (.inr rfl)⟩ h

/-- What a closure or thunk row holds: its node under its frame, covered, and the value. -/
theorem VR.clos {s : State} (hI : Inv s) {v n f : Nat} {X : Val} (hv : VR s v X) {r : VRec}
    (hr : s.vals[v]? = some r) (hc : r = .lam n f ∨ r = .pi n f ∨ r = .thunk n f) :
    ∃ e fr, NR s n e ∧ FR s f fr ∧ Covers e fr.slots ∧
      ((r = .lam n f ∧ ∃ ty b, e = .lam ty b ∧ X = .lam ty b fr.inst fr.slots) ∨
       (r = .pi n f ∧ ∃ ty b, e = .forallE ty b ∧ X = .pi ty b fr.inst fr.slots) ∨
       (r = .thunk n f ∧ X = .thunk e fr.inst fr.slots)) := by
  have hrow := hI.wf.rows v _ hr
  have hcov := hI.cov v _ hr
  rcases hc with rfl | rfl | rfl
  · obtain ⟨⟨e, ty, b, he, hrw⟩, ⟨pfr, hpfr, -⟩⟩ := hrow
    have hN : absN s.atoms s.nodes n =
        .lam (absN s.atoms s.nodes ty) (absN s.atoms s.nodes b) := by
      rw [absN_eq (hI.wf.nodes.kids n e he) he, hrw]; rfl
    refine ⟨_, absF s f, ⟨lt_of_get he, rfl⟩, ⟨lt_of_get hpfr, rfl⟩, hcov,
      .inl ⟨rfl, _, _, hN, ?_⟩⟩
    rw [← hv.2, hI.wf.absV_eq hr]
    simp only [absRow, hN]
    rfl
  · obtain ⟨⟨e, ty, b, he, hrw⟩, ⟨pfr, hpfr, -⟩⟩ := hrow
    have hN : absN s.atoms s.nodes n =
        .forallE (absN s.atoms s.nodes ty) (absN s.atoms s.nodes b) := by
      rw [absN_eq (hI.wf.nodes.kids n e he) he, hrw]; rfl
    refine ⟨_, absF s f, ⟨lt_of_get he, rfl⟩, ⟨lt_of_get hpfr, rfl⟩, hcov,
      .inr (.inl ⟨rfl, _, _, hN, ?_⟩)⟩
    rw [← hv.2, hI.wf.absV_eq hr]
    simp only [absRow, hN]
    rfl
  · obtain ⟨⟨e, he, -⟩, ⟨pfr, hpfr, -⟩⟩ := hrow
    refine ⟨_, absF s f, ⟨lt_of_get he, rfl⟩, ⟨lt_of_get hpfr, rfl⟩, hcov,
      .inr (.inr ⟨rfl, ?_⟩)⟩
    rw [← hv.2, hI.wf.absV_eq hr]
    rfl

/-! ## The knots -/

section Knot
variable (ops : AtomOps) (lo : LvlOps) (lf : Leaf2) (o : Orc2) (A : Arms) (k : Nat)

mutual
/-- **`infer_val_io`** (`13_tc.pk:644-692`): a `∀`-closure is typed through its node. -/
def inferIO2 : Nat → Nat → K Nat
  | 0, _ => K.fail .fuel
  | n + 1, v =>
    K.read (fun s => rowD s v) >>= fun r =>
      match r with
      | .pi pn pf => inferION2 n pn pf
      | _ => A.ioVal (inferIO2 n) n v
/-- **`infer(n, env, 0)`**. -/
def inferION2 : Nat → Nat → Nat → K Nat
  | 0, _, _ => K.fail .fuel
  | n + 1, e, f =>
    inferIONode2 ops lf k (inferIO2 n)
      (nodeStepIO2 ops lo k (o.wh n) (inferION2 n) (A.ioProj (inferION2 n) (inferIO2 n) n)) e f
end

mutual
/-- **`infer_val_full_x`** (`13_tc.pk:693-742`): a thunk and a closure are typed through their
node under their frame. -/
def inferP2 : Nat → Nat → K (T2 × Pend2)
  | 0, _ => K.fail .fuel
  | n + 1, v =>
    K.read (fun s => rowD s v) >>= fun r =>
      match r with
      | .thunk a f => infer2 n a f
      | .lam a f => infer2 n a f
      | .pi a f => infer2 n a f
      | _ => A.valP (inferP2 n) (infer2 n) (check2 n) (inferIO2 ops lo lf o A k n) n v
/-- **`infer(n, env, 1)`** (`13_tc.pk:528-617`). -/
def infer2 : Nat → Nat → Nat → K (T2 × Pend2)
  | 0, _, _ => K.fail .fuel
  | n + 1, e, f =>
    inferNode2 ops lf k (inferP2 n)
      (nodeStep2 ops lo k (o.wh n) (infer2 n) (check2 n)
        (A.proj (infer2 n) (inferIO2 ops lo lf o A k n) n)) e f
/-- **`check_ty`** (`13_tc.pk:291-341`).  At fuel `1` a λ-type is refused: its callees would
have no fuel. -/
def check2 : Nat → T2 → Nat → K Bool
  | 0, _, _ => K.fail .fuel
  | n + 1, T, a =>
    if n = 0 then
      match T with
      | .val ta => o.cv ta a
      | .lamTy _ _ => K.fail .fuel
    else checkT2 ops k (o.wh n) o.cv (dropN2 (infer2 n)) (check2 n) T a
end

theorem check2_succ (n : Nat) (T : T2) (a : Nat) :
    check2 ops lo lf o A k (n + 1) T a =
      if n = 0 then
        (match T with
          | .val ta => o.cv ta a
          | .lamTy _ _ => K.fail .fuel)
      else checkT2 ops k (o.wh n) o.cv (dropN2 (infer2 ops lo lf o A k n))
        (check2 ops lo lf o A k n) T a := by
  rw [check2.eq_def]

end Knot

variable {ops : AtomOps} {lo : LvlOps} {lf : Leaf2} {o : Orc2} {A : Arms} {k : Nat}
  {O : OracleS St}

/-- **The knot of the cheap grade simulates L1's**, at every fuel. -/
theorem knotIO_sim (hops : ops.OK) (hk : ops.KeepsInj) (hlo : lo.OK) (hlf : lf.OK env tr)
    (ho : o.OK env tr O) (hA : A.OK env tr O) (n : Nat) :
    IoSim env tr (inferIO2 ops lo lf o A k n) (inferIOS (Policy.trace tr) O env n) ∧
      IoNSim env tr (inferION2 ops lo lf o A k n) (inferIONS (Policy.trace tr) O env n) := by
  induction n with
  | zero =>
    refine ⟨fun v X => ?_, fun n f e fr _ => ?_⟩
    · rw [inferIO2]; exact Sim.fail
    · rw [inferION2]; exact Sim.fail
  | succ n ih =>
    refine ⟨fun v X => ?_, fun n' f e fr hcv => ?_⟩
    · rw [inferIO2]
      refine Sim.readL fun s0 hI0 hv => ?_
      obtain ⟨r, hr⟩ := get_of_lt hv.1.2
      rw [rowD_of hr]
      have hkind := kind_abs hI0.wf hr
      rw [hv.2] at hkind
      by_cases hp : ∃ pn pf, r = .pi pn pf
      · obtain ⟨pn, pf, rfl⟩ := hp
        obtain ⟨e, fr, hn, hf, hcv, h | h | h⟩ := VR.clos hI0 hv hr (.inr (.inl rfl))
        · exact nomatch h.1
        · obtain ⟨-, ty, b, rfl, rfl⟩ := h
          dsimp only
          rw [inferIOS]
          exact (ih.2 pn pf _ fr hcv).pre (by rintro s - rfl; exact ⟨hn, hf⟩)
        · exact nomatch h.1
      · have hne : kindV X ≠ 6 := by
          rw [hkind]; intro h6
          obtain ⟨a, b, rfl⟩ := row_pi_of_kind h6
          exact hp ⟨a, b, rfl⟩
        rw [inferIOS_val hne]
        rw [ioSel r _ _ hp]
        exact (hA.ioVal n _ _ ih.1 v X hne).pre (by rintro s - rfl; exact hv)
    · rw [inferION2, inferIONS]
      exact sim_inferIONode hops hk hlf ih.1
        (fun n f e fr hcv => sim_nodeStepIO hops hk hlo (ho.wh _).red ih.2
          (fun n f sn i x fr hcv => hA.ioProj _ _ _ _ _ ih.2 ih.1 n f sn i x fr hcv)
          n f e fr hcv) n' f e fr hcv

/-- **The knot of inference simulates L1's**: at every fuel the value walk, the node walk and
the check on ids are `inferPS`, `inferNS`, `checkS` under the trace policy, over an oracle with
`Orc2.OK` and arms with `Arms.OK`. -/
theorem knot2_sim (hops : ops.OK) (hk : ops.KeepsInj) (hlo : lo.OK) (hlf : lf.OK env tr)
    (ho : o.OK env tr O) (hA : A.OK env tr O) (n : Nat) :
    InfPSim env tr (inferP2 ops lo lf o A k n) (inferPS (Policy.trace tr) O env n) ∧
      InfNSim env tr (infer2 ops lo lf o A k n) (inferNS (Policy.trace tr) O env n) ∧
      ChkSim env tr (check2 ops lo lf o A k n) (checkS (Policy.trace tr) O env n) := by
  induction n with
  | zero =>
    refine ⟨fun v X => ?_, fun n f e fr _ => ?_, fun Ta a x Tx X => ?_⟩
    · rw [inferP2]; exact Sim.fail
    · rw [infer2]; exact Sim.fail
    · rw [check2]; exact Sim.fail
  | succ n ih =>
    obtain ⟨ihP, ihN, ihC⟩ := ih
    have ihIO := (knotIO_sim (k := k) hops hk hlo hlf ho hA n).1
    refine ⟨fun v X => ?_, fun n' f e fr hcv => ?_, fun Ta a x Tx X => ?_⟩
    · rw [inferP2]
      refine Sim.readL fun s0 hI0 hv => ?_
      obtain ⟨r, hr⟩ := get_of_lt hv.1.2
      rw [rowD_of hr]
      have hkind := kind_abs hI0.wf hr
      rw [hv.2] at hkind
      by_cases hp : ∃ a f, r = .lam a f ∨ r = .pi a f ∨ r = .thunk a f
      · obtain ⟨a, f, hc⟩ := hp
        obtain ⟨e, fr, hn, hf, hcv, h⟩ := VR.clos hI0 hv hr hc
        have hgo : Sim env tr (fun s => s = s0) (infer2 ops lo lf o A k n a f)
            (inferNS (Policy.trace tr) O env n e fr) TPR :=
          (ihN a f e fr hcv).pre (by rintro s - rfl; exact ⟨hn, hf⟩)
        rcases h with ⟨rfl, ty, b, rfl, rfl⟩ | ⟨rfl, ty, b, rfl, rfl⟩ | ⟨rfl, rfl⟩
        · dsimp only; rw [inferPS]; exact hgo
        · dsimp only; rw [inferPS]; exact hgo
        · dsimp only; rw [inferPS]; exact hgo
      · have hne : kindV X ≠ 5 ∧ kindV X ≠ 6 ∧ kindV X ≠ 9 := by
          rw [hkind]
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
            (cases r <;> first
              | (simp [VRec.kind] at h; done)
              | exact hp ⟨_, _, .inl rfl⟩
              | exact hp ⟨_, _, .inr (.inl rfl)⟩
              | exact hp ⟨_, _, .inr (.inr rfl)⟩)
        rw [inferPS_val hne]
        rw [pSel r _ _ hp]
        exact (hA.valP n _ _ _ _ _ _ _ _ ihP ihN ihC ihIO v X hne).pre (by
          rintro s - rfl; exact hv)
    · rw [infer2, inferNS]
      exact sim_inferNode hops hk hlf ihP
        (fun n f e fr hcv => sim_nodeStep hops hk hlo (ho.wh _).red ihN ihC
          (fun n f sn i x fr hcv => hA.proj _ _ _ _ _ _ ihN ihIO n f sn i x fr hcv) n f e fr hcv)
        n' f e fr hcv
    · rw [check2_succ]
      by_cases h0 : n = 0
      · subst h0
        rw [ite_eq_left rfl]
        refine Sim.fix fun s0 hI0 ⟨hT, hA'⟩ => ?_
        cases Ta with
        | lamTy _ _ => exact Sim.fail
        | val ta =>
          obtain ⟨hta, rfl⟩ := hT
          show Sim env tr _ (o.cv ta a)
            (checkS (Policy.trace tr) O env (0 + 1) x (.val (absV s0 ta)) X) _
          rw [checkS]
          exact (ho.cv ta a _ X).pre (by rintro s - rfl; exact ⟨⟨hta, rfl⟩, hA'⟩)
      · rw [ite_eq_right h0]
        exact sim_checkT hops hk (Nat.pos_of_ne_zero h0) (ho.wh n) ho.cv ihN.drop ihC Ta a x Tx X

/-- **The knot of the flat machine**: with the leaves `leaf2` and the reductions of the flat
weak-head machine, the node walk and the check on ids simulate L1's at every fuel.  What it
still assumes: the services (`AtomOps`, `InstOps`, `LitOps`, `LvlOps`), the conversion test
(`CvSim`), ι and the literal projections (`Sub.OK`), and the four arms (`Arms.OK`). -/
theorem knot2_flat {io : InstOps} {li : LitOps} {Sb : Sub} {cv : Nat → Nat → K Bool}
    (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hli : li.OK) (hlo : lo.OK)
    (hSb : Sb.OK env tr O) (hcv : CvSim env tr cv O.conv) (hA : A.OK env tr O) (k n : Nat) :
    InfNSim env tr (infer2 ops lo (leaf2 ops lo) (orc2 ops io li Sb k cv) A k n)
        (inferNS (Policy.trace tr) O env n) ∧
      ChkSim env tr (check2 ops lo (leaf2 ops lo) (orc2 ops io li Sb k cv) A k n)
        (checkS (Policy.trace tr) O env n) :=
  (knot2_sim hops hk hlo (leaf2_ok hops hk hlo) (orc2_ok hops hk hio hli hSb k hcv) hA n).2

end

end NM.L2

#print axioms NM.L2.knot2_flat
#print axioms NM.L2.knotIO_sim
#print axioms NM.L2.knot2_sim
