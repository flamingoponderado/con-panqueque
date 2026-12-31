import ConPanqueque.NM.L2.Tab
import ConPanqueque.NM.L2.Mach

/-!
# NM/L2/Whnf: the knot of weak-head reduction on the flat stores

`applyAll2`, `whnfCore2`, `whnf2`: `apply_all`, `whnf_core`/`whnf_core_full`, `whnf` of
`nm-pancake/src/11_eval.pk`, `12_red.pk`, written call for call like L1's `applyAllS`,
`whnfCoreS`, `whnfS` (`NM/S/Whnf.lean`), with the memo columns `wcc`, `w`, `red`.

The knot is closed over the steps that are not defined here (`Steps`: one `whnf_core` step,
the projection step, the literal step, the unfoldability test and δ), each with the statement
that it simulates its L1 counterpart (`Steps.OK`), exactly as L1's knot is closed over its
oracle.  `knot_sim`: for steps that satisfy their statements, the three functions simulate
L1's at every fuel: same results, same tables (`TRel`), under `Policy.trace`.  `knot_simF`:
moreover a result of `whnf_core` (`whnf`) is a FIXED POINT of the column `wcc` (`w`): not
reducible by its tag, or held by the column for itself (`FixC`, `FixW`; `Inv.fixC`, `Inv.fixW`
say every id of the columns is one).  `whnfS_again`: so L1's `whnf` of a result of `whnf` is
a read.

What is defined and proved here outright: the force of a thunk head, one round of `apply_all`
(β through `betaStep2` with the origin hook, or one spine through `mkApp2`), the three memos,
the loop of `whnf_core`, the projection loop of `whnf_core_full`, the loop of `whnf` with the
budget tick before δ.
-/

namespace NM.L2
open ConLeche

/-! ## Rows and the constructors they denote -/

/-- The constructor of an L1 value, numbered like the rows. -/
def kindV : Val → Nat
  | .dummy => 0
  | .sort _ => 1
  | .lit _ => 2
  | .const _ _ => 3
  | .var _ _ => 4
  | .lam .. => 5
  | .pi .. => 6
  | .app .. => 7
  | .proj .. => 8
  | .thunk .. => 9

theorem absV_lam {s : State} (hwf : s.WF) {v n f : Nat} (hr : s.vals[v]? = some (.lam n f)) :
    ∃ ty b, absV s v = .lam ty b (absF s f).inst (absF s f).slots := by
  obtain ⟨⟨e, ty, b, he, hrow⟩, -⟩ := hwf.rows v _ hr
  have hN : absN s.atoms s.nodes n = .lam (absN s.atoms s.nodes ty) (absN s.atoms s.nodes b) := by
    rw [absN_eq (hwf.nodes.kids n e he) he, hrow]; rfl
  refine ⟨absN s.atoms s.nodes ty, absN s.atoms s.nodes b, ?_⟩
  rw [hwf.absV_eq hr]
  simp only [absRow, hN]
  rfl

theorem absV_pi {s : State} (hwf : s.WF) {v n f : Nat} (hr : s.vals[v]? = some (.pi n f)) :
    ∃ ty b, absV s v = .pi ty b (absF s f).inst (absF s f).slots := by
  obtain ⟨⟨e, ty, b, he, hrow⟩, -⟩ := hwf.rows v _ hr
  have hN : absN s.atoms s.nodes n =
      .forallE (absN s.atoms s.nodes ty) (absN s.atoms s.nodes b) := by
    rw [absN_eq (hwf.nodes.kids n e he) he, hrow]; rfl
  refine ⟨absN s.atoms s.nodes ty, absN s.atoms s.nodes b, ?_⟩
  rw [hwf.absV_eq hr]
  simp only [absRow, hN]
  rfl

/-- **A row and the value it denotes have the same constructor.** -/
theorem kind_abs {s : State} (hwf : s.WF) {v : Nat} {r : VRec} (hr : s.vals[v]? = some r) :
    kindV (absV s v) = r.kind := by
  cases r with
  | lam n f => obtain ⟨ty, b, h⟩ := absV_lam hwf hr; rw [h]; rfl
  | pi n f => obtain ⟨ty, b, h⟩ := absV_pi hwf hr; rw [h]; rfl
  | _ => rw [hwf.absV_eq hr]; rfl

theorem VR.kind {s : State} {v : Nat} {X : Val} (hI : Inv s) (h : VR s v X) :
    kindV X = (rowD s v).kind := by
  obtain ⟨r, hr⟩ := get_of_lt h.1.2
  rw [rowD_of hr, ← h.2, kind_abs hI.wf hr]

theorem row_lam_of_kind {r : VRec} (h : r.kind = 5) : ∃ n f, r = .lam n f := by
  cases r <;> first | exact ⟨_, _, rfl⟩ | exact absurd h (by simp [VRec.kind])

theorem redTag_kind (X : Val) : X.redTag = redK (kindV X) := by cases X <;> rfl
theorem whnfTag_kind (X : Val) : X.whnfTag = whnfK (kindV X) := by cases X <;> rfl

theorem forceThunkS_kind {σ : Type} (force : Val → NM.M σ Val) (F : Val) :
    forceThunkS force F = if kindV F = 9 then force F else pure F := by cases F <;> rfl

theorem applyHeadS_not_lam {σ : Type} (cont : Val → List Val → NM.M σ Val) (F a : Val)
    (rest : List Val) (h : kindV F ≠ 5) :
    applyHeadS cont F a rest = pure (mkApp F (a :: rest)) := by
  cases F <;> first | rfl | exact absurd rfl h

theorem headArgs_fst_of_kind {X : Val} (h : kindV X ≠ 7) : X.headArgs.1 = X := by
  cases X <;> first | rfl | exact absurd rfl h

/-- The projection at the head of a value (`whnf_core_full`'s test): structure name id, field
index, subject, and the arguments of the spine. -/
def projHead2 (s : State) (cur : Nat) : Option (Nat × Nat × Nat × List Nat) :=
  match rowD s cur with
  | .app h args =>
    match rowD s h with
    | .proj sn i subj => some (sn, i, subj, args)
    | _ => none
  | .proj sn i subj => some (sn, i, subj, [])
  | _ => none

theorem projHead2_spec {s : State} {cur : Nat} {X : Val} (hI : Inv s) (h : VR s cur X) :
    (∀ sn i subj args, projHead2 s cur = some (sn, i, subj, args) →
      X.headArgs = (.proj (s.atoms.name sn) i (absV s subj), args.map (absV s)) ∧
        VOK s subj ∧ ∀ x ∈ args, VOK s x) ∧
    (projHead2 s cur = none → kindV X.headArgs.1 ≠ 8) := by
  obtain ⟨r, hr⟩ := get_of_lt h.1.2
  have hX : X = absRow s.atoms s.nodes s.frames (absV s) r := by rw [← h.2, hI.wf.absV_eq hr]
  have hok := hI.wf.rows cur r hr
  have hkd : kindV X = r.kind := by rw [← h.2]; exact kind_abs hI.wf hr
  unfold projHead2
  rw [rowD_of hr]
  cases r with
  | app hd args =>
    obtain ⟨⟨hhd, hargs⟩, -, rh, hrh, -⟩ := hok
    have hXa : X = .app (absV s hd) (args.map (absV s)) := hX
    dsimp only
    rw [rowD_of hrh, hXa]
    have hkh := kind_abs hI.wf hrh
    cases rh with
    | proj sn i subj =>
      refine ⟨fun sn' i' subj' args' he => ?_, fun he => nomatch he⟩
      obtain ⟨rfl, rfl, rfl, rfl⟩ : sn = sn' ∧ i = i' ∧ subj = subj' ∧ args = args' := by
        simpa using he
      have hsub := hI.wf.rows hd _ hrh
      refine ⟨?_, ⟨hsub.1, Nat.lt_trans (Nat.lt_trans hsub.2 hhd.2) h.1.2⟩,
        fun x hx => ⟨(hargs x hx).1, Nat.lt_trans (hargs x hx).2 h.1.2⟩⟩
      show (absV s hd, args.map (absV s)) = _
      rw [hI.wf.absV_eq hrh]
      rfl
    | _ =>
      refine ⟨fun _ _ _ _ he => (nomatch he), fun _ => ?_⟩
      show kindV (absV s hd) ≠ 8
      rw [hkh]
      simp [VRec.kind]
  | proj sn i subj =>
    refine ⟨fun sn' i' subj' args' he => ?_, fun he => nomatch he⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ : sn = sn' ∧ i = i' ∧ subj = subj' ∧ [] = args' := by
      simpa using he
    have hXp : X = .proj (s.atoms.name sn) i (absV s subj) := hX
    rw [hXp]
    exact ⟨rfl, ⟨hok.1, Nat.lt_trans hok.2 h.1.2⟩, fun x hx => nomatch hx⟩
  | _ =>
    refine ⟨fun _ _ _ _ he => (nomatch he), fun _ => ?_⟩
    have hk7 : kindV X ≠ 7 := by rw [hkd]; simp [VRec.kind]
    rw [headArgs_fst_of_kind hk7, hkd]
    simp [VRec.kind]

/-! ## The functions -/

/-- **Read the column, or compute and write** (`memo`). -/
def memo2 {α : Type} (get : K (Option α)) (put : α → K Unit) (c : K α) : K α :=
  get >>= fun o =>
    match o with
    | some r => pure r
    | none => c >>= fun r => put r >>= fun _ => pure r

/-- **`memo2` with a short cut** (`memoM`). -/
def memoM2 {α : Type} (get : K (Option α)) (put : α → K Unit) (mc : K (Option α)) (c : K α) : K α :=
  get >>= fun o =>
    match o with
    | some r => pure r
    | none => mc >>= fun o =>
      match o with
      | some r => memo2 get put (pure r)
      | none => c >>= fun r => put r >>= fun _ => pure r

/-- **`memo2` with a second look**: an entry that `c` has stored for the same key stays. -/
def memoF2 {α : Type} (get : K (Option α)) (put : α → K Unit) (c : K α) : K α :=
  memo2 get put (c >>= fun r => get >>= fun o => pure (o.getD r))

/-- A thunk head is forced. -/
def forceThunk2 (force : Nat → K Nat) (f : Nat) : K Nat :=
  K.read (fun s => (rowD s f).kind) >>= fun k => if k = 9 then force f else pure f

/-- One round of `apply_all` on a forced head: β at a λ-closure (the writing copy of `eval`,
then L1's policy point), one spine otherwise. -/
def applyHead2 (ops : AtomOps) (k : Nat) (cont : Nat → List Nat → K Nat) (f a : Nat)
    (rest : List Nat) : K Nat :=
  K.read (fun s => (rowD s f).kind) >>= fun kd =>
    if kd = 5 then K.hook (betaStep2 ops k f a rest) >>= fun p => cont p.1 p.2
    else K.snap >>= fun _ => K.lift (mkApp2 f (a :: rest))

/-- **The steps the knot is closed over.**

* `core ap wc wh v`: one step of `whnf_core` at `v` (`core_step`: ζ, the force of a thunk over
  an application, a λ/thunk/projection head, ι), INCLUDING the policy point of L1's origin hook
  at this step; `none` = no step.
* `proj sn i c`: `reduce_proj_core` on the reduced subject.
* `lit wh v`: `reduce_nat` and the literal readers.
* `unf v`: whether `v` unfolds (`unfoldable`).
* `delta v`: the unfolded body (`VUNF`, or the writing `eval` of the stored value) and the
  arguments of `v`, with the policy point of L1's hook. -/
structure Steps where
  core : (Nat → List Nat → K Nat) → (Nat → K Nat) → (Nat → K Nat) → Nat → K (Option Nat)
  proj : Nat → Nat → Nat → K (Option Nat)
  lit : (Nat → K Nat) → Nat → K (Option Nat)
  unf : Nat → K Bool
  delta : Nat → K (Nat × List Nat)

section Defs
variable (ops : AtomOps) (S : Steps)

noncomputable section
mutual
/-- `apply_all`. -/
def applyAll2 : Nat → Nat → List Nat → K Nat
  | _, f, [] => pure f
  | 0, _, _ :: _ => K.fail .fuel
  | n + 1, f, a :: rest =>
    forceThunk2 (whnfCore2 n true) f >>= fun f' => applyHead2 ops n (applyAll2 n) f' a rest
/-- `whnf_core` (`cheap`) and `whnf_core_full`, with the column `wcc`. -/
def whnfCore2 : Nat → Bool → Nat → K Nat
  | 0, _, v => K.read (fun s => (rowD s v).kind) >>= fun k =>
      if redK k then K.fail .fuel else pure v
  | n + 1, cheap, v =>
    K.read (fun s => (rowD s v).kind) >>= fun k =>
      if redK k = false then pure v
      else
        memo2 (getWcc2 v) (putWcc2 v)
          (S.core (applyAll2 n) (whnfCore2 n true) (whnf2 n) v >>= fun o =>
            match o with
            | some nx => whnfCore2 n true nx
            | none => pure v) >>= fun cur =>
        if cheap then pure cur
        else
          K.read (fun s => projHead2 s cur) >>= fun ph =>
            match ph with
            | some (sn, i, subj, args) =>
              whnf2 n subj >>= fun c => S.proj sn i c >>= fun o =>
                match o with
                | none => pure cur
                | some x => applyAll2 n x args >>= fun y => whnfCore2 n false y
            | none => pure cur
/-- `whnf`, with the columns `w` and `red`. -/
def whnf2 : Nat → Nat → K Nat
  | 0, v => K.read (fun s => (rowD s v).kind) >>= fun k =>
      if whnfK k then pure v else K.fail .fuel
  | n + 1, v =>
    K.read (fun s => (rowD s v).kind) >>= fun k =>
      if whnfK k then pure v
      else
        memoM2 (getW2 v) (putW2 v) (mach2 (whnf2 n) v)
          (whnfCore2 n false v >>= fun e1 =>
            if e1 ≠ v then whnf2 n e1
            else
              S.lit (whnf2 n) v >>= fun o =>
                match o with
                | some e2 => whnf2 n e2
                | none =>
                  S.unf v >>= fun u =>
                    match u with
                    | false => pure v
                    | true =>
                      memo2 (getRed2 v) (putRed2 v)
                        (S.delta v >>= fun p => applyAll2 n p.1 p.2) >>=
                          fun e2 => whnf2 n e2)
end

end

end Defs

/-! ## The simulation -/

section Sims
variable {env : Env} {tr : Nat → Option Snap}

/-- An application function simulates L1's. -/
def ApSim (env : Env) (tr : Nat → Option Snap) (ap2 : Nat → List Nat → K Nat)
    (apS : Val → List Val → NM.M St Val) : Prop :=
  ∀ f args F Args, Sim env tr (fun s => VR s f F ∧ VRs s args Args) (ap2 f args) (apS F Args) VR

/-- A reduction function simulates L1's. -/
def RedSim (env : Env) (tr : Nat → Option Snap) (w2 : Nat → K Nat) (wS : Val → NM.M St Val) :
    Prop :=
  ∀ v X, Sim env tr (fun s => VR s v X) (w2 v) (wS X) VR

/-- **The statements of the steps** (`Steps`), against L1's `coreStepS` with its origin hook,
`projRed`, `reduceLitS`, `deltaStep` and the hook of δ. -/
structure Steps.OK (S : Steps) (env : Env) (tr : Nat → Option Snap) (O : OracleS St) : Prop where
  core : ∀ ap2 wc2 wh2 apS wcS whS, ApSim env tr ap2 apS → RedSim env tr wc2 wcS →
    RedSim env tr wh2 whS → ∀ v X, Sim env tr (fun s => VR s v X) (S.core ap2 wc2 wh2 v)
      (putOrgs (Policy.trace tr) (orgsCore X) >>= fun _ =>
        coreStepS O env (rcS (Policy.trace tr)) apS wcS whS X) OptR
  proj : ∀ sn i c N C, Sim env tr (fun s => s.atoms.name sn = N ∧ VR s c C) (S.proj sn i c)
    (Pure.pure (projRed env N i C) : NM.M St (Option Val)) OptR
  lit : ∀ wh2 whS, RedSim env tr wh2 whS → ∀ v X,
    Sim env tr (fun s => VR s v X) (S.lit wh2 v) (reduceLitS env whS X) OptR
  unf : ∀ v X, Sim env tr (fun s => VR s v X) (S.unf v) (Pure.pure () : NM.M St Unit)
    fun _ u _ => u = (deltaStep env X).isSome
  delta : ∀ v X B Args, deltaStep env X = some (B, Args) →
    Sim env tr (fun s => VR s v X) (S.delta v) (putOrgs (Policy.trace tr) (orgsDelta env X))
      fun s p _ => VR s p.1 B ∧ VRs s p.2 Args

/-- The memo rule. -/
theorem sim_memo {v : Nat} {X : Val} {get2 : K (Option Nat)} {put2 : Nat → K Unit} {c2 : K Nat}
    {getS : NM.M St (Option Val)} {putS : Val → NM.M St Unit} {cS : NM.M St Val}
    (hget : Sim env tr (fun s => VR s v X) get2 getS OptR)
    (hc : Sim env tr (fun s => VR s v X) c2 cS VR)
    (hput : ∀ r R, Sim env tr (fun s => VR s v X ∧ VR s r R) (put2 r) (putS R)
      fun _ _ _ => True) :
    Sim env tr (fun s => VR s v X) (memo2 get2 put2 c2) (memo getS putS cS) VR := by
  unfold memo2 memo
  refine Sim.bind hget fun o o' => Sim.fix fun s1 hI1 ⟨⟨ho, hval⟩, s0, hI0, hv0, hle⟩ => ?_
  subst ho
  have hv1 := hv0.mono hI0.wf hle
  cases o with
  | some r => exact Sim.pure (by rintro s hI rfl; exact ⟨hval r rfl, rfl⟩)
  | none =>
    refine Sim.bind (hc.pre (by rintro s hI rfl; exact hv1)) fun r R => ?_
    refine Sim.bind ((hput r R).pre (by
      rintro s hI ⟨hr, s', hI', rfl, hle'⟩; exact ⟨hv1.mono hI'.wf hle', hr⟩)) fun _ _ => ?_
    exact Sim.pure (by rintro s hI ⟨-, s', hI', ⟨hr, -⟩, hle'⟩; exact hr.mono hI'.wf hle')

/-- A result of `whnf_core`: a fixed point of the column `wcc`; of `whnf`: of `w`. -/
def VRc (s : State) (r : Nat) (Y : Val) : Prop := VR s r Y ∧ FixC s r
def VRw (s : State) (r : Nat) (Y : Val) : Prop := VR s r Y ∧ FixW s r

/-- A reduction function simulates L1's and returns fixed points of its column. -/
def RedSimC (env : Env) (tr : Nat → Option Snap) (w2 : Nat → K Nat) (wS : Val → NM.M St Val) :
    Prop :=
  ∀ v X, Sim env tr (fun s => VR s v X) (w2 v) (wS X) VRc

def RedSimW (env : Env) (tr : Nat → Option Snap) (w2 : Nat → K Nat) (wS : Val → NM.M St Val) :
    Prop :=
  ∀ v X, Sim env tr (fun s => VR s v X) (w2 v) (wS X) VRw

theorem RedSimC.red {w2 : Nat → K Nat} {wS : Val → NM.M St Val} (h : RedSimC env tr w2 wS) :
    RedSim env tr w2 wS := fun v X => (h v X).weaken (fun _ _ h => h) fun _ _ _ _ h => h.1

theorem RedSimW.red {w2 : Nat → K Nat} {wS : Val → NM.M St Val} (h : RedSimW env tr w2 wS) :
    RedSim env tr w2 wS := fun v X => (h v X).weaken (fun _ _ h => h) fun _ _ _ _ h => h.1

/-- **The memo rule of a column with fixed points** (`wcc`, `w`): a hit returns a fixed point;
at a miss the computed id is the key or a fixed point, and is one after the write. -/
theorem sim_memoF {Fx : State → Nat → Prop} {v : Nat} {X : Val} {get2 : K (Option Nat)}
    {put2 : Nat → K Unit} {c2 : K Nat} {getS : NM.M St (Option Val)}
    {putS : Val → NM.M St Unit} {cS : NM.M St Val}
    (hget : Sim env tr (fun s => VR s v X) get2 getS
      fun s o o' => OptR s o o' ∧ ∀ r, o = some r → Fx s r)
    (hc : Sim env tr (fun s => VR s v X) c2 cS fun s r Y => VR s r Y ∧ (r = v ∨ Fx s r))
    (hput : ∀ r R, Sim env tr (fun s => VR s v X ∧ VR s r R ∧ (r = v ∨ Fx s r)) (put2 r)
      (putS R) fun s _ _ => Fx s r) :
    Sim env tr (fun s => VR s v X) (memo2 get2 put2 c2) (memo getS putS cS)
      fun s r Y => VR s r Y ∧ Fx s r := by
  unfold memo2 memo
  refine Sim.bind hget fun o o' =>
    Sim.fix fun s1 hI1 ⟨⟨⟨ho, hval⟩, hfx⟩, s0, hI0, hv0, hle⟩ => ?_
  subst ho
  have hv1 := hv0.mono hI0.wf hle
  cases o with
  | some r => exact Sim.pure (by rintro s hI rfl; exact ⟨⟨hval r rfl, rfl⟩, hfx r rfl⟩)
  | none =>
    refine Sim.bind (hc.pre (by rintro s hI rfl; exact hv1)) fun r R => ?_
    refine Sim.bind ((hput r R).pre (by
      rintro s hI ⟨hr, s', hI', rfl, hle'⟩; exact ⟨hv1.mono hI'.wf hle', hr.1, hr.2⟩))
      fun _ _ => ?_
    exact Sim.pure (by
      rintro s hI ⟨hfx', s', hI', ⟨hr, -⟩, hle'⟩; exact ⟨hr.1.mono hI'.wf hle', hfx'⟩)

/-- The memo rule with a short cut. -/
theorem sim_memoM {Fx : State → Nat → Prop} {v : Nat} {X : Val} {get2 : K (Option Nat)}
    {put2 : Nat → K Unit} {mc2 : K (Option Nat)} {c2 : K Nat} {getS : NM.M St (Option Val)}
    {putS : Val → NM.M St Unit} {mcS : NM.M St (Option Val)} {cS : NM.M St Val}
    (hget : Sim env tr (fun s => VR s v X) get2 getS
      fun s o o' => OptR s o o' ∧ ∀ r, o = some r → Fx s r)
    (hm : Sim env tr (fun s => VR s v X) mc2 mcS
      fun s o o' => OptR s o o' ∧ ∀ r, o = some r → Fx s r)
    (hc : Sim env tr (fun s => VR s v X) c2 cS fun s r Y => VR s r Y ∧ (r = v ∨ Fx s r))
    (hFx : ∀ s s' r, s.Le s' → VOK s r → Fx s r → Fx s' r)
    (hput : ∀ r R, Sim env tr (fun s => VR s v X ∧ VR s r R ∧ (r = v ∨ Fx s r)) (put2 r)
      (putS R) fun s _ _ => Fx s r) :
    Sim env tr (fun s => VR s v X) (memoM2 get2 put2 mc2 c2) (memoM getS putS mcS cS)
      fun s r Y => VR s r Y ∧ Fx s r := by
  unfold memoM2 memoM
  refine Sim.bind hget fun o o' =>
    Sim.fix fun s1 hI1 ⟨⟨⟨ho, hval⟩, hfx⟩, s0, hI0, hv0, hle⟩ => ?_
  subst ho
  have hv1 := hv0.mono hI0.wf hle
  cases o with
  | some r => exact Sim.pure (by rintro s hI rfl; exact ⟨⟨hval r rfl, rfl⟩, hfx r rfl⟩)
  | none =>
    refine Sim.bind (hm.pre (by rintro s hI rfl; exact hv1)) fun o o' =>
      Sim.fix fun s2 hI2 ⟨⟨⟨ho, hval⟩, hfx⟩, s0', hI0', hv0', hle'⟩ => ?_
    subst ho
    rw [hv0'] at hI0' hle'
    have hv2 := hv1.mono hI0'.wf hle'
    cases o with
    | some r =>
      show Sim env tr _ (memo2 get2 put2 (Pure.pure r)) (memo getS putS (Pure.pure (absV s2 r))) _
      unfold memo2 memo
      refine Sim.bind (hget.pre (by rintro s hI rfl; exact hv2)) fun o o' =>
        Sim.fix fun s3 hI3 ⟨⟨⟨ho, hval3⟩, hfx3⟩, s0'', hI0', hv0', hle'⟩ => ?_
      subst ho
      rw [hv0'] at hI0' hle'
      cases o with
      | some r => exact Sim.pure (by rintro s hI rfl; exact ⟨⟨hval3 r rfl, rfl⟩, hfx3 r rfl⟩)
      | none =>
        have hr : VR s3 r (absV s2 r) := VR.mono hI0'.wf hle' ⟨hval r rfl, rfl⟩
        have hf : Fx s3 r := hFx _ _ _ hle' (hval r rfl) (hfx r rfl)
        refine Sim.bind (R := fun s r' R => s = s3 ∧ r' = r ∧ R = absV s2 r) (Sim.pure fun s _ h => ⟨h, rfl, rfl⟩)
          fun r' R => Sim.fix fun s4 hI4 ⟨⟨h4, hr', hR⟩, _⟩ => ?_
        subst h4 hr' hR
        refine Sim.bind ((hput r' (absV s2 r')).pre (by rintro s hI rfl; exact ⟨hv2.mono hI0'.wf hle', hr, .inr hf⟩))
          fun _ _ => ?_
        exact Sim.pure (by rintro s hI ⟨hfx', s', hI', rfl, hle''⟩; exact ⟨hr.mono hI'.wf hle'', hfx'⟩)
    | none =>
      refine Sim.bind (hc.pre (by rintro s hI rfl; exact hv2)) fun r R => ?_
      refine Sim.bind ((hput r R).pre (by
        rintro s hI ⟨hr, s', hI', hs, hl⟩; subst hs; exact ⟨hv2.mono hI'.wf hl, hr.1, hr.2⟩))
        fun _ _ => ?_
      exact Sim.pure (by
        rintro s hI ⟨hfx', s', hI', ⟨hr, -⟩, hle'⟩; exact ⟨hr.1.mono hI'.wf hle', hfx'⟩)

/-- The force of a thunk head. -/
theorem sim_force {w2 : Nat → K Nat} {wS : Val → NM.M St Val} (h : RedSim env tr w2 wS) :
    RedSim env tr (forceThunk2 w2) (forceThunkS wS) := by
  intro v X
  unfold forceThunk2
  refine Sim.readL fun s0 hI0 hp0 => ?_
  rw [forceThunkS_kind, VR.kind hI0 hp0]
  by_cases hk : (rowD s0 v).kind = 9
  · simp only [hk, ↓reduceIte]
    exact (h v X).pre (by rintro s hI rfl; exact hp0)
  · simp only [hk, ↓reduceIte]
    exact Sim.pure (by rintro s hI rfl; exact hp0)

/-- **One round of `apply_all`** against L1's hook and `applyHeadS`. -/
theorem sim_applyHead {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {k : Nat}
    {cont2 : Nat → List Nat → K Nat} {contS : Val → List Val → NM.M St Val}
    (hcont : ApSim env tr cont2 contS) (f a : Nat) (rest : List Nat) (F A : Val)
    (Rest : List Val) :
    Sim env tr (fun s => VR s f F ∧ VR s a A ∧ VRs s rest Rest) (applyHead2 ops k cont2 f a rest)
      (putOrgs (Policy.trace tr) (orgsBeta F A Rest) >>= fun _ => applyHeadS contS F A Rest)
      VR := by
  unfold applyHead2
  refine Sim.readL fun s0 hI0 ⟨hf, ha, hrest⟩ => ?_
  have hkd := VR.kind hI0 hf
  by_cases hk5 : (rowD s0 f).kind = 5
  · simp only [hk5, ↓reduceIte]
    obtain ⟨r, hr⟩ := get_of_lt hf.1.2
    rw [rowD_of hr] at hk5
    obtain ⟨n, fr, rfl⟩ := row_lam_of_kind hk5
    obtain ⟨ty, b, hF⟩ := absV_lam hI0.wf hr
    rw [hf.2] at hF
    subst hF
    refine Sim.bind (R := fun s1 p _ => VOK s1 p.1 ∧ (∀ x ∈ p.2, VOK s1 x) ∧
        betaStep b (absF s0 fr).inst (absF s0 fr).slots A Rest =
          some (absV s1 p.1, p.2.map (absV s1)))
      (sim_hook hk (wr := true) fun s p s' hI hs hm => ?_) fun p u => ?_
    · subst hs
      obtain ⟨hle, hwf', hc', hv, ty', b', inst', slots', hlam, hbeta, hfr⟩ :=
        betaStep2_sim hops hI.wf hI.cok hr ha.1.2 (fun x hx => (hrest.1 x hx).2) hm
      rw [hf.2] at hlam hfr
      obtain ⟨-, rfl, rfl, rfl⟩ := Val.lam.inj hlam
      rw [ha.2, hrest.2] at hbeta hfr
      have hr' : ∀ x ∈ p.2, VOK s x := fun x hx => hrest.1 x (betaStep2_rest hm x hx)
      refine ⟨hwf', hc', betaStep2_rcov hops hI.wf hI.cok hI.cov hr ha.1 hrest.1 hm, hfr, hv,
        fun x hx => (hr' x hx).mono hle, ?_⟩
      rw [hbeta, List.map_congr_left fun x hx => absV_le' hI.wf hle (hr' x hx).2]
    · refine Sim.fix fun s1 hI1 ⟨⟨hv, hrs, hbeta⟩, _⟩ => ?_
      show Sim env tr _ (cont2 p.1 p.2)
        (applyHeadS contS (.lam ty b (absF s0 fr).inst (absF s0 fr).slots) A Rest) VR
      simp only [applyHeadS, hbeta]
      exact (hcont p.1 p.2 _ _).pre (by rintro s hI rfl; exact ⟨⟨hv, rfl⟩, hrs, rfl⟩)
  · simp only [hk5, ↓reduceIte]
    refine Sim.bind sim_snap fun _ _ => ?_
    show Sim env tr _ _ (applyHeadS contS F A Rest) VR
    rw [applyHeadS_not_lam _ _ _ _ (by rw [hkd]; exact hk5)]
    refine Sim.lift fun s v s' hI hp hm => ?_
    obtain ⟨-, s0', hI0', rfl, hle0⟩ := hp
    have hf' := hf.mono hI0'.wf hle0
    have ha' := ha.mono hI0'.wf hle0
    have hrest' := hrest.mono hI0'.wf hle0
    obtain ⟨hle, hwf', hv0, hv, habs⟩ := mkApp2_spec hI.wf hf'.1 (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha'.1
      · exact hrest'.1 x hx) hm
    refine ⟨hle, hwf', hI.cok.mono hI.wf hle (mkApp2_c hm),
      (Fr.mkApp2 (ops := ops) (wr := true) (L := []) hle hm).inj hk hI.inj,
      by rw [mkApp2_c hm], by rw [mkApp2_c hm], hI.cov.plain hI.wf hle (mkApp2_plain hm),
      ⟨hv0, hv⟩, ?_⟩
    rw [habs, List.map_cons, hf'.2, ha'.2, hrest'.2]

variable {ops : AtomOps} {S : Steps} {O : OracleS St}

/-- **The knot of weak-head reduction on the flat stores simulates L1's**, at every fuel: for
steps that satisfy `Steps.OK`. -/
theorem knot_simF (hops : ops.OK) (hk : ops.KeepsInj) (hS : S.OK env tr O) : ∀ n : Nat,
    ApSim env tr (applyAll2 ops S n) (applyAllS (Policy.trace tr) O env n) ∧
      (∀ cheap, RedSimC env tr (whnfCore2 ops S n cheap)
        (whnfCoreS (Policy.trace tr) O env n cheap)) ∧
      RedSimW env tr (whnf2 ops S n) (whnfS (Policy.trace tr) O env n) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun f args F Args => ?_, fun cheap v X => ?_, fun v X => ?_⟩
    · refine Sim.fix fun s0 hI0 ⟨hf, hargs, hA⟩ => ?_
      subst hA
      cases args with
      | nil =>
        rw [applyAll2]
        show Sim env tr _ _ (applyAllS (Policy.trace tr) O env 0 F []) VR
        rw [applyAllS]
        exact Sim.pure (by rintro s hI rfl; exact hf)
      | cons a rest => rw [applyAll2]; exact Sim.fail
    · rw [whnfCore2, whnfCoreS]
      refine Sim.readL fun s0 hI0 hp0 => ?_
      rw [redTag_kind X, VR.kind hI0 hp0]
      cases hr : redK (rowD s0 v).kind with
      | true => simp only [↓reduceIte]; exact Sim.fail
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact Sim.pure (by rintro s hI rfl; exact ⟨hp0, .inl hr⟩)
    · rw [whnf2, whnfS]
      refine Sim.readL fun s0 hI0 hp0 => ?_
      rw [whnfTag_kind X, VR.kind hI0 hp0]
      cases hr : whnfK (rowD s0 v).kind with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact Sim.fail
      | true =>
        simp only [↓reduceIte]
        exact Sim.pure (by rintro s hI rfl; exact ⟨hp0, .inl hr⟩)
  | succ n ih =>
    obtain ⟨ihA, ihW, ihH⟩ := ih
    have ihW' := fun c => (ihW c).red
    have ihH' := ihH.red
    refine ⟨fun f args F Args => ?_, fun cheap v X => ?_, fun v X => ?_⟩
    · -- apply_all
      refine Sim.fix fun s0 hI0 ⟨hf, hargs, hA⟩ => ?_
      subst hA
      cases args with
      | nil =>
        rw [applyAll2]
        show Sim env tr _ _ (applyAllS (Policy.trace tr) O env (n + 1) F []) VR
        rw [applyAllS]
        exact Sim.pure (by rintro s hI rfl; exact hf)
      | cons a rest =>
        rw [applyAll2]
        show Sim env tr _ _
          (applyAllS (Policy.trace tr) O env (n + 1) F (absV s0 a :: rest.map (absV s0))) VR
        rw [applyAllS]
        refine Sim.bind ((sim_force (ihW' true) f F).pre (by rintro s hI rfl; exact hf))
          fun f' F' => ?_
        exact (sim_applyHead hops hk ihA f' a rest F' _ _).pre (by
          rintro s hI ⟨hf', s', hI', rfl, hle⟩
          exact ⟨hf', ⟨(hargs a List.mem_cons_self).mono hle,
            absV_le' hI'.wf hle (hargs a List.mem_cons_self).2⟩,
            fun x hx => (hargs x (List.mem_cons_of_mem _ hx)).mono hle,
            List.map_congr_left fun x hx =>
              absV_le' hI'.wf hle (hargs x (List.mem_cons_of_mem _ hx)).2⟩)
    · -- whnf_core
      rw [whnfCore2, whnfCoreS]
      refine Sim.readL fun s0 hI0 hp0 => ?_
      rw [redTag_kind X, VR.kind hI0 hp0]
      cases hr : redK (rowD s0 v).kind with
      | false =>
        simp only [↓reduceIte]; exact Sim.pure (by rintro s hI rfl; exact ⟨hp0, .inl hr⟩)
      | true =>
        simp only [Bool.true_eq_false, ↓reduceIte]
        have hcore : Sim env tr (fun s => VR s v X)
            (S.core (applyAll2 ops S n) (whnfCore2 ops S n true) (whnf2 ops S n) v >>= fun o =>
              match o with
              | some nx => whnfCore2 ops S n true nx
              | none => pure v)
            (putOrgs (Policy.trace tr) (orgsCore X) >>= fun _ =>
              coreStepS O env (rcS (Policy.trace tr)) (applyAllS (Policy.trace tr) O env n)
                (whnfCoreS (Policy.trace tr) O env n true) (whnfS (Policy.trace tr) O env n) X >>=
                fun o =>
                  match o with
                  | some nx => whnfCoreS (Policy.trace tr) O env n true nx
                  | none => pure X) (fun s r Y => VR s r Y ∧ (r = v ∨ FixC s r)) := by
          refine Sim.eqS (M.bind_assoc _ _ _).symm ?_
          refine Sim.bind (hS.core _ _ _ _ _ _ ihA (ihW' true) ihH' v X) fun o o' => ?_
          refine Sim.fix fun s1 hI1 ⟨⟨ho, hval⟩, s0', hI0', hv0', hle⟩ => ?_
          subst ho
          cases o with
          | none =>
            exact Sim.pure (by rintro s hI rfl; exact ⟨hv0'.mono hI0'.wf hle, .inl rfl⟩)
          | some nx =>
            exact (ihW true nx _).weaken (by rintro s hI rfl; exact ⟨hval nx rfl, rfl⟩)
              fun s a b _ h => ⟨h.1, .inr h.2⟩
        refine Sim.bind ((sim_memoF sim_getWcc hcore fun r R => sim_putWcc).pre (by
          rintro s hI rfl; exact hp0)) fun cur Cur => ?_
        cases cheap with
        | true => exact Sim.pure fun s hI h => h.1
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine Sim.readL fun s1 hI1 ⟨⟨hcur, hfc⟩, _⟩ => ?_
          obtain ⟨hsome, hnone⟩ := projHead2_spec hI1 hcur
          cases hph : projHead2 s1 cur with
          | none =>
            have hk8 := hnone hph
            obtain ⟨hd, args', hha⟩ : ∃ hd args', Cur.headArgs = (hd, args') := ⟨_, _, rfl⟩
            rw [hha] at hk8 ⊢
            cases hd <;> first
              | exact absurd rfl hk8
              | exact Sim.pure (by rintro s hI rfl; exact ⟨hcur, hfc⟩)
          | some q =>
            obtain ⟨sn, i, subj, args⟩ := q
            obtain ⟨hha, hsubj, hargs⟩ := hsome sn i subj args hph
            rw [hha]
            dsimp only
            refine Sim.bind ((ihH' subj _).pre (by rintro s hI rfl; exact ⟨hsubj, rfl⟩))
              fun c C => ?_
            refine Sim.bindL ((hS.proj sn i c (s1.atoms.name sn) C).pre (by
              rintro s hI ⟨hc, s', hI', rfl, hle⟩
              exact ⟨by rw [hle.atoms.name], hc⟩)) fun o => ?_
            refine Sim.fix fun s3 hI3 ⟨⟨hpr, hval⟩, s2, hI2, ⟨hc, s1', hI1', hs1, hle12⟩,
              hle23⟩ => ?_
            subst hs1
            have hle13 := hle12.trans hle23
            rw [hpr]
            cases o with
            | none =>
              exact Sim.pure (by
                rintro s hI rfl; exact ⟨hcur.mono hI1'.wf hle13, hfc.mono hle13 hcur.1.2⟩)
            | some x =>
              refine Sim.bind ((ihA x args _ _).pre (by
                rintro s hI rfl
                exact ⟨⟨hval x rfl, rfl⟩, fun y hy => (hargs y hy).mono hle13,
                  List.map_congr_left fun y hy => absV_le' hI1'.wf hle13 (hargs y hy).2⟩))
                fun y Y => ?_
              exact (ihW false y Y).pre fun s hI h => h.1
    · -- whnf
      rw [whnf2, whnfS]
      refine Sim.readL fun s0 hI0 hp0 => ?_
      rw [whnfTag_kind X, VR.kind hI0 hp0]
      cases hw : whnfK (rowD s0 v).kind with
      | true =>
        simp only [↓reduceIte]; exact Sim.pure (by rintro s hI rfl; exact ⟨hp0, .inl hw⟩)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine (sim_memoM sim_getW (sim_mach fun v X => (ihH v X).weaken (fun _ _ h => h) fun _ _ _ _ _ => trivial) ?_
          (fun _ _ _ hle hv h => h.mono hle hv.2) fun r R => sim_putW).pre (by rintro s hI rfl; exact hp0)
        refine Sim.bind (ihW' false v X) fun e1 E1 => ?_
        refine Sim.fix fun s1 hI1 ⟨he1, s0', hI0', hv0', hle⟩ => ?_
        have hv1 := hv0'.mono hI0'.wf hle
        by_cases he : e1 = v
        · have hE : E1 = X := by rw [← he1.2, ← hv1.2, he]
          subst he hE
          simp only [ne_eq, not_true_eq_false, ↓reduceIte]
          refine Sim.bind ((hS.lit _ _ ihH' e1 E1).pre (by rintro s hI rfl; exact hv1))
            fun o o' => ?_
          refine Sim.fix fun s2 hI2 ⟨⟨ho, hval⟩, s1', hI1', hs1, hle12⟩ => ?_
          subst ho hs1
          have hv2 := hv1.mono hI1'.wf hle12
          cases o with
          | some e2 =>
            exact (ihH e2 _).weaken (by rintro s hI rfl; exact ⟨hval e2 rfl, rfl⟩)
              fun s a b _ h => ⟨h.1, .inr h.2⟩
          | none =>
            refine Sim.bindL ((hS.unf e1 E1).pre (by rintro s hI rfl; exact hv2)) fun u => ?_
            refine Sim.fix fun s3 hI3 ⟨hu, s2', hI2', hs2, hle23⟩ => ?_
            subst hs2
            have hv3 := hv2.mono hI2'.wf hle23
            cases hd : deltaStep env E1 with
            | none =>
              rw [hd] at hu
              subst hu
              exact Sim.pure (by rintro s hI rfl; exact ⟨hv3, .inl rfl⟩)
            | some p =>
              obtain ⟨B, Args⟩ := p
              rw [hd] at hu
              subst hu
              dsimp only
              have hdelta : Sim env tr (fun s => VR s e1 E1)
                  (S.delta e1 >>= fun p => applyAll2 ops S n p.1 p.2)
                  (putOrgs (Policy.trace tr) (orgsDelta env E1) >>= fun _ =>
                    applyAllS (Policy.trace tr) O env n B Args) VR := by
                refine Sim.bind (hS.delta e1 E1 B Args hd) fun p _ => ?_
                exact (ihA p.1 p.2 B Args).pre fun s hI h => h.1
              refine Sim.bind ((sim_memo sim_getRed hdelta fun r R => sim_putRed.pre (by
                rintro s hI ⟨h1, h2⟩; exact ⟨h1, h2, by rw [hd]; rfl⟩)).pre (by
                  rintro s hI rfl; exact hv3)) fun e2 E2 => ?_
              exact (ihH e2 E2).weaken (fun s hI h => h.1) fun s a b _ h => ⟨h.1, .inr h.2⟩
        · have hE : E1 ≠ X := by
            rw [← he1.2, ← hv1.2]
            exact fun h => he ((absV_eq_iff hI1.wf hI1.inj he1.1.2 hv1.1.2).mp h)
          simp only [ne_eq, he, hE, not_false_eq_true, ↓reduceIte]
          exact (ihH e1 E1).weaken (by rintro s hI rfl; exact he1)
            fun s a b _ h => ⟨h.1, .inr h.2⟩

/-- **The knot simulates L1's** (the statement without the fixed points). -/
theorem knot_sim (hops : ops.OK) (hk : ops.KeepsInj) (hS : S.OK env tr O) (n : Nat) :
    ApSim env tr (applyAll2 ops S n) (applyAllS (Policy.trace tr) O env n) ∧
      (∀ cheap, RedSim env tr (whnfCore2 ops S n cheap)
        (whnfCoreS (Policy.trace tr) O env n cheap)) ∧
      RedSim env tr (whnf2 ops S n) (whnfS (Policy.trace tr) O env n) :=
  have h := knot_simF hops hk hS n
  ⟨h.1, fun c => (h.2.1 c).red, h.2.2.red⟩

/-! ## `whnf` of a fixed point is a read (L2-ARCH 9.6 item 9) -/

/-- **L1: `whnf` of a value in weak-head form by its tag, or that the table `w` maps to
itself, returns it and leaves the state alone** (no write, no policy point, no budget). -/
theorem whnfS_fix {P : Policy} {n : Nat} {W : Val} {t : St}
    (h : W.whnfTag = true ∨ (0 < n ∧ assoc W t.w = some W)) :
    whnfS P O env n W t = .ok W t := by
  by_cases ht : W.whnfTag = true
  · cases n with
    | zero => rw [whnfS]; simp only [ht, ↓reduceIte]; rfl
    | succ m => rw [whnfS]; simp only [ht, ↓reduceIte]; rfl
  · rcases h with h | ⟨hn, h⟩
    · exact absurd h ht
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [whnfS]
      simp only [ht, Bool.false_eq_true, ↓reduceIte]
      unfold memoM
      show M.bind (getW W) _ t = _
      unfold M.bind getW
      simp only [h]
      rfl

/-- **`whnf` of a result of `whnf` is a read**: on the L1 side of a simulation, a second
`whnfS` of a fixed point of the column `w` returns it in the same state.  (`checkLamS` reduces
the type `checkS` has already reduced; `check_lam` of `13_tc.pk` does not.) -/
theorem whnfS_again {s : State} {t : St} (hI : Inv s) (hT : TRel env s t) {w n : Nat} {W : Val}
    (hw : VR s w W) (hf : FixW s w) (hn : 0 < n) :
    whnfS (Policy.trace tr) O env n W t = .ok W t := by
  refine whnfS_fix (hf.elim (fun h => .inl ?_) fun h => .inr ⟨hn, ?_⟩)
  · rw [whnfTag_kind, VR.kind hI hw]; exact h
  · rw [hT.w, ← hw.2, assoc_map_abs hI hI.w hw.1, h]; rfl

end Sims

end NM.L2

#print axioms NM.L2.knot_simF
