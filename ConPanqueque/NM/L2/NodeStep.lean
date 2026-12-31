import ConPanqueque.NM.L2.WalkTel

/-!
# NM/L2/NodeStep: one step of the node walk

`inferApp2` (`infer_app`, `13_tc.pk`), `nodeStep2`, **`sim_nodeStep`**.
-/

namespace NM.L2
open ConLeche

section
variable {env : Env} {tr : Nat → Option Snap} {γ δ : Type}

/-! ## The application arm of the node step -/

/-- **The head and the argument nodes of an application node** (`infer_app`'s first loop,
`13_tc.pk:377-378`), with the node id as fuel. -/
def appSpine (s : State) : Nat → Nat → Nat × List Nat
  | 0, n => (n, [])
  | k + 1, n =>
    match nodeRow s n with
    | some (.app f x _) => ((appSpine s k f).1, (appSpine s k f).2 ++ [x])
    | _ => (n, [])

/-- `appSpine` is L1's `nodeArgs`: under a frame that covers the node, every argument
evaluates. -/
theorem appSpine_spec {s : State} (hI : Inv s) {inf : Expr → NM.M St TVal}
    {infS : Expr → Frame → Val → NM.M St TVal} {fr : Frame}
    (hinf : ∀ e v, infS e fr v = inf e) (hfr : WFs fr.slots) :
    ∀ (k n : Nat), n < k → n < s.nodes.size → Covers (absN s.atoms s.nodes n) fr.slots →
      ∃ AS, nodeArgs inf fr (absN s.atoms s.nodes n) =
          some (absN s.atoms s.nodes (appSpine s k n).1, AS) ∧
        (appSpine s k n).1 < s.nodes.size ∧
        Covers (absN s.atoms s.nodes (appSpine s k n).1) fr.slots ∧
        ArgsR infS fr s (appSpine s k n).2 AS
  | 0, n, h, _, _ => absurd h (Nat.not_lt_zero n)
  | k + 1, n, hk, hn, hcv => by
    obtain ⟨e, he⟩ := get_of_lt hn
    have hkids := hI.wf.nodes.kids n e he
    have habs := absN_eq (a := s.atoms) hkids he
    have hrd : nodeRow s n = some e.row := by simp [nodeRow, he]
    have leaf : (appSpine s (k + 1) n = (n, [])) →
        nodeArgs inf fr (absN s.atoms s.nodes n) = some (absN s.atoms s.nodes n, []) →
        ∃ AS, nodeArgs inf fr (absN s.atoms s.nodes n) =
            some (absN s.atoms s.nodes (appSpine s (k + 1) n).1, AS) ∧
          (appSpine s (k + 1) n).1 < s.nodes.size ∧
          Covers (absN s.atoms s.nodes (appSpine s (k + 1) n).1) fr.slots ∧
          ArgsR infS fr s (appSpine s (k + 1) n).2 AS := fun h1 h2 => by
      rw [h1]; exact ⟨[], h2, hn, hcv, .nil⟩
    cases hrow : e.row with
    | app f x hd =>
      have hf : f < n := hkids f (by rw [hrow]; simp [NRec.kids])
      have hx : x < n := hkids x (by rw [hrow]; simp [NRec.kids])
      have hN : absN s.atoms s.nodes n =
          .app (absN s.atoms s.nodes f) (absN s.atoms s.nodes x) := by rw [habs, hrow]; rfl
      rw [hN] at hcv ⊢
      have hcf : Covers (absN s.atoms s.nodes f) fr.slots :=
        hcv.mono fun i hi => by simp [Expr.hasLooseBVar, hi]
      have hcx : Covers (absN s.atoms s.nodes x) fr.slots :=
        hcv.mono fun i hi => by simp [Expr.hasLooseBVar, hi]
      obtain ⟨AS, h1, h2, h3, h4⟩ := appSpine_spec hI hinf hfr k f (by omega)
        (Nat.lt_trans hf hn) hcf
      obtain ⟨v, hv⟩ := eval_total (fr := fr) hcx (absN_noFvar hI.wf.nodes x)
      have hvd := (eval_rb ⟨hfr, hcx⟩ hv).2.2
      have e1 : appSpine s (k + 1) n = ((appSpine s k f).1, (appSpine s k f).2 ++ [x]) := by
        rw [appSpine, hrd, hrow]
      rw [e1]
      refine ⟨AS ++ [(v, inf (absN s.atoms s.nodes x))], ?_, h2, h3,
        h4.snoc ⟨_, ⟨Nat.lt_trans hx hn, rfl⟩, hcx, hv, hvd, (hinf _ _).symm⟩⟩
      rw [nodeArgs, h1, hv]
    | bvar i =>
      exact leaf (by rw [appSpine, hrd, hrow]) (by rw [habs, hrow]; rfl)
    | sort l =>
      exact leaf (by rw [appSpine, hrd, hrow]) (by rw [habs, hrow]; rfl)
    | const c ls =>
      exact leaf (by rw [appSpine, hrd, hrow]) (by rw [habs, hrow]; rfl)
    | lam a b =>
      exact leaf (by rw [appSpine, hrd, hrow]) (by rw [habs, hrow]; rfl)
    | pi a b =>
      exact leaf (by rw [appSpine, hrd, hrow]) (by rw [habs, hrow]; rfl)
    | letE a b c =>
      exact leaf (by rw [appSpine, hrd, hrow]) (by rw [habs, hrow]; rfl)
    | lit kd x =>
      exact leaf (by rw [appSpine, hrd, hrow]) (by rw [habs, hrow]; rfl)
    | proj a i b =>
      exact leaf (by rw [appSpine, hrd, hrow]) (by rw [habs, hrow]; rfl)

theorem nodeStepS_app {σ : Type} (env : Env) (gm : Val → Nat → NM.M σ Bool → NM.M σ Bool)
    (rc : Expr → Frame → NM.M σ Unit)
    (wh : Val → NM.M σ Val) (infn : Expr → Frame → NM.M σ (TVal × Pend))
    (chk : Val → TVal → Val → NM.M σ Bool) (infv : Val → NM.M σ Val) (g a : Expr) (fr : Frame) :
    nodeStepS env gm rc wh infn chk infv (.app g a) fr =
      (match nodeArgs (fun x => dropN infn x fr) fr (.app g a) with
        | some (h, as) =>
          infn h fr >>= fun Th => walkS rc wh (fun e fr _ => dropN infn e fr) chk Th as
        | none => M.fail) := by
  rw [nodeStepS]
  generalize nodeArgs (fun x => dropN infn x fr) fr (.app g a) = o
  cases o with
  | none => rfl
  | some p => cases p; rfl

/-- A node walk with origins simulates L1's. -/
def InfNSim (env : Env) (tr : Nat → Option Snap) (infn2 : Nat → Nat → K (T2 × Pend2))
    (infnS : Expr → Frame → NM.M St (TVal × Pend)) : Prop :=
  ∀ n f e fr, Covers e fr.slots →
    Sim env tr (fun s => NR s n e ∧ FR s f fr) (infn2 n f) (infnS e fr) TPR

/-- The type of a node, without the origin. -/
def dropN2 (infn2 : Nat → Nat → K (T2 × Pend2)) (n f : Nat) : K T2 :=
  infn2 n f >>= fun p => pure p.1

theorem InfNSim.drop {infn2 : Nat → Nat → K (T2 × Pend2)}
    {infnS : Expr → Frame → NM.M St (TVal × Pend)} (h : InfNSim env tr infn2 infnS) :
    InfSim env tr (dropN2 infn2) fun e fr _ => dropN infnS e fr := by
  intro n f e fr X hcv
  refine Sim.bind (h n f e fr hcv) fun p P => ?_
  exact Sim.pure fun s _ hp => hp.1.1

/-- **The `N_APP` arm of `infer`** (`infer_app`, `13_tc.pk`): the head node is typed with its
origin, then the walk with its telescope over the argument nodes, all under the node's frame. -/
def inferApp2 (ops : AtomOps) (k : Nat) (wh2 : Nat → K Nat)
    (infn2 : Nat → Nat → K (T2 × Pend2)) (chk2 : T2 → Nat → K Bool) (n f : Nat) :
    K (T2 × Pend2) :=
  K.read (fun s => appSpine s (n + 1) n) >>= fun p =>
    infn2 p.1 f >>= fun Th =>
      walkT2 ops k wh2 (dropN2 infn2) chk2 (p.2.map (nodeArg ops k (dropN2 infn2) f)) (.ty Th.1 Th.2)

/-- **The application arm is L1's** (`nodeStepS` at an application: `nodeArgs`, the head's
type, `walkS`). -/
theorem sim_inferApp {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {O : OracleS St}
    {m k : Nat} {wh2 : Nat → K Nat}
    (hwh : RedSim env tr wh2 (whnfS (Policy.trace tr) O env m))
    {infn2 : Nat → Nat → K (T2 × Pend2)} {infnS : Expr → Frame → NM.M St (TVal × Pend)}
    (hinf : InfNSim env tr infn2 infnS) {chk2 : T2 → Nat → K Bool}
    {chkS : Val → TVal → Val → NM.M St Bool} (hchk : ChkSim env tr chk2 chkS)
    {infvS : Val → NM.M St Val} {n f : Nat} {g a : Expr} {fr : Frame}
    (hcv : Covers (.app g a) fr.slots) :
    Sim env tr (fun s => NR s n (.app g a) ∧ FR s f fr)
      (inferApp2 ops k wh2 infn2 chk2 n f)
      (nodeStepS env (guardMemoS (Policy.trace tr)) (rcS (Policy.trace tr)) (whnfS (Policy.trace tr) O env m) infnS chkS infvS
        (.app g a) fr) TPR := by
  rw [nodeStepS_app]
  unfold inferApp2
  refine Sim.readL fun s0 hI0 ⟨hn, hf⟩ => ?_
  have hfw : WFs fr.slots := by rw [← hf.2]; exact hI0.cov.slots hI0.wf f
  obtain ⟨AS, h1, h2, h3, h4⟩ := appSpine_spec hI0 (inf := fun x => dropN infnS x fr)
    (infS := fun e fr _ => dropN infnS e fr) (fun _ _ => rfl) hfw (n + 1) n (Nat.lt_succ_self n)
    hn.1 (by rw [hn.2]; exact hcv)
  rw [hn.2] at h1
  rw [h1]
  dsimp only
  refine Sim.bindF ((hinf _ f _ fr h3).pre (by rintro s - rfl; exact ⟨⟨h2, rfl⟩, hf⟩))
    fun Th TH s1 hI1 hle1 hTh => ?_
  exact (sim_walkT hops hk hwh hinf.drop hchk _ AS (.ty Th.1 Th.2) TH.1 TH.2).pre (by
    rintro s - rfl
    exact ⟨(h4.mono hI0.wf hle1).toW hops hk hinf.drop (hf.mono hI0.wf hle1), hTh⟩)

/-! ## The node step -/

/-- A type without origin. -/
def noOg2 (c : K T2) : K (T2 × Pend2) := c >>= fun T => pure (T, none)

theorem sim_noOg {pre : State → Prop} {c2 : K T2} {cS : NM.M St TVal}
    (h : Sim env tr pre c2 cS TR) : Sim env tr pre (noOg2 c2) (noOg cS) TPR :=
  Sim.bind h fun T _ => Sim.pure fun _ _ hp => ⟨hp.1, ⟨trivial, rfl⟩, by cases T <;> trivial⟩

/-- **One step of the node walk** (`infer` after the `T_TYT` miss, `13_tc.pk:565-614`), by the
row of the node, under the frame trimmed for it.  The projection arm (`infer_proj` with its
guard) is a parameter. -/
def nodeStep2 (ops : AtomOps) (lo : LvlOps) (k : Nat) (wh2 : Nat → K Nat)
    (infn2 : Nat → Nat → K (T2 × Pend2)) (chk2 : T2 → Nat → K Bool)
    (proj2 : Nat → Nat → K (T2 × Pend2)) (n f : Nat) : K (T2 × Pend2) :=
  K.read (fun s => nodeRow s n) >>= fun r =>
    match r with
    | some (.lam dn bn) => noOg2 (inferLam2 ops k wh2 (dropN2 infn2) n dn bn f)
    | some (.pi dn bn) => noOg2 (inferPi2 ops lo k wh2 (dropN2 infn2) dn bn f)
    | some (.letE tn vn bn) => noOg2 (inferLet2 ops k wh2 (dropN2 infn2) chk2 tn vn bn f)
    | some (.app _ _ _) => inferApp2 ops k wh2 infn2 chk2 n f
    | some (.proj _ _ _) => proj2 n f
    | _ => K.fail .internal

/-- **The node step on ids is L1's `nodeStepS`**, for every projection arm that simulates
L1's. -/
theorem sim_nodeStep {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {lo : LvlOps}
    (hlo : lo.OK) {O : OracleS St} {m k : Nat} {wh2 : Nat → K Nat}
    (hwh : RedSim env tr wh2 (whnfS (Policy.trace tr) O env m))
    {infn2 : Nat → Nat → K (T2 × Pend2)} {infnS : Expr → Frame → NM.M St (TVal × Pend)}
    (hinf : InfNSim env tr infn2 infnS) {chk2 : T2 → Nat → K Bool}
    {chkS : Val → TVal → Val → NM.M St Bool} (hchk : ChkSim env tr chk2 chkS)
    {infvS : Val → NM.M St Val} {proj2 : Nat → Nat → K (T2 × Pend2)}
    (hproj : ∀ n f sn i x fr, Covers (.proj sn i x) fr.slots →
      Sim env tr (fun s => NR s n (.proj sn i x) ∧ FR s f fr) (proj2 n f)
        (nodeStepS env (guardMemoS (Policy.trace tr)) (rcS (Policy.trace tr)) (whnfS (Policy.trace tr) O env m) infnS chkS
          infvS (.proj sn i x) fr) TPR)
    (n f : Nat) (e : Expr) (fr : Frame) (hcv : Covers e fr.slots) :
    Sim env tr (fun s => NR s n e ∧ FR s f fr) (nodeStep2 ops lo k wh2 infn2 chk2 proj2 n f)
      (nodeStepS env (guardMemoS (Policy.trace tr)) (rcS (Policy.trace tr)) (whnfS (Policy.trace tr) O env m) infnS chkS infvS
        e fr) TPR := by
  unfold nodeStep2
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
  | lam dn bn =>
    rw [hr] at habs hkid
    obtain rfl : e = .lam (absN s0.atoms s0.nodes dn) (absN s0.atoms s0.nodes bn) := habs
    dsimp only
    exact sim_noOg ((sim_inferLam hops hk hwh hinf.drop hcv).pre (by
      rintro s - rfl
      exact ⟨hn, hkid dn (by simp [NRec.kids]), hkid bn (by simp [NRec.kids]), hfr⟩))
  | pi dn bn =>
    rw [hr] at habs hkid
    obtain rfl : e = .forallE (absN s0.atoms s0.nodes dn) (absN s0.atoms s0.nodes bn) := habs
    dsimp only
    exact sim_noOg ((sim_inferPi hops hk hlo hwh hinf.drop hcv).pre (by
      rintro s - rfl
      exact ⟨hkid dn (by simp [NRec.kids]), hkid bn (by simp [NRec.kids]), hfr⟩))
  | letE tn vn bn =>
    rw [hr] at habs hkid
    obtain rfl : e = .letE (absN s0.atoms s0.nodes tn) (absN s0.atoms s0.nodes vn)
      (absN s0.atoms s0.nodes bn) := habs
    dsimp only
    exact sim_noOg ((sim_inferLet hops hk hwh hinf.drop hchk hcv).pre (by
      rintro s - rfl
      exact ⟨hkid tn (by simp [NRec.kids]), hkid vn (by simp [NRec.kids]),
        hkid bn (by simp [NRec.kids]), hfr⟩))
  | app g a hd =>
    rw [hr] at habs
    obtain rfl : e = .app (absN s0.atoms s0.nodes g) (absN s0.atoms s0.nodes a) := habs
    show Sim env tr _ (inferApp2 ops k wh2 infn2 chk2 n f) _ _
    refine Sim.pre (pre' := fun s => NR s n (.app (absN s0.atoms s0.nodes g)
      (absN s0.atoms s0.nodes a)) ∧ FR s f fr) (sim_inferApp hops hk hwh hinf hchk hcv) ?_
    rintro s - rfl
    exact ⟨hn, hf⟩
  | proj sn i x =>
    rw [hr] at habs
    obtain rfl : e = .proj (s0.atoms.name sn) i (absN s0.atoms s0.nodes x) := habs
    dsimp only
    exact (hproj n f _ i _ fr hcv).pre (by rintro s - rfl; exact ⟨hn, hf⟩)
  | bvar i => exact Sim.fail
  | sort l => exact Sim.fail
  | const c ls => exact Sim.fail
  | lit kd x => exact Sim.fail

end

end NM.L2
#print axioms NM.L2.sim_inferApp
#print axioms NM.L2.sim_nodeStep
