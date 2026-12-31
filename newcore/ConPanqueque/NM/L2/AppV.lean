import ConPanqueque.NM.L2.IoVal
import ConPanqueque.NM.L2.Same

/-!
# NM/L2/AppV: `infer_val_full_x` at a spine value (`docs/new-machine/L2-ARCH.md` §9.5)

The `V_APP` arm of `infer_val_full_x` (`nm-pancake/src/13_tc.pk:731-757` at ab85d44): the memo
`VTYF(v)`; the origin `VORG(v)` whose `T_EV` entry is the value, typed by `infer` at its node
under its frame; else the head typed with its origin and the walk over the argument VALUES
(`ensure_pi`, `infer_val_full_x` of the argument, `pi_dom`, the id test and `check_ty`,
`pi_cod_walk`).

* `valArg`, `valArg_ok`, `valArgs_ok`: an argument value as an argument of the walk of
  `L2/Walk` (`WArg`): its type by the value walk, its value a read.
* `orgNode_abs`: L1's `orgNode` at the origin table of a related state is the read `orgOf2` of
  the origin column (`L2/Same`); the evaluation test of `orgThunk` holds by `COK.org`.
* `appV2`, **`sim_appV`**: the arm against L1's `valStepS` at an application value.  With it
  `ValArms` and the parameter of this arm are gone (`L2/CvArm`).

Coverage of the origin's node by its frame is not an invariant of the origin column: it comes
from the value (`Inv.vwf`) by L1's `eval_covers` (`NM/EvalTotal`).
-/

namespace NM.L2
open ConLeche

section
variable {env : Env} {tr : Nat → Option Snap}

/-- **An argument value of a spine row** (`13_tc.pk:745-750`): typed by `infer_val_full_x`,
its value the id itself (`pi_cod_walk(w, a, og)`). -/
def valArg (infp2 : Nat → K (T2 × Pend2)) (a : Nat) : WArg where
  ty := infp2 a >>= fun p => pure p.1
  val := pure a
  val0 := pure a

theorem valArg_ok {infp2 : Nat → K (T2 × Pend2)} {infpS : Val → NM.M St (TVal × Pend)}
    (hinfp : InfPSim env tr infp2 infpS) {s : State} (hI : Inv s) {a : Nat} {X : Val}
    (ha : VR s a X) : WArgR env tr s (valArg infp2 a) (X, dropOg infpS X) := by
  refine ⟨fun s => VR s a X, ha, fun s s' hI hle h => h.mono hI.wf hle, ?_, ?_, ?_, ?_⟩
  · show X.isDummy = false
    rw [← ha.2]; exact hI.wf.absV_ne_dummy ha.1.1 ha.1.2
  · show Sim env tr _ (infp2 a >>= fun p => pure p.1) (infpS X >>= fun p => pure p.1) TR
    exact Sim.bind (hinfp a X) fun p P => Sim.pure fun s _ hp => hp.1.1
  · exact Sim.pure fun s _ h => h
  · exact Sim.pure fun s _ h => .inr h

theorem valArgs_ok {infp2 : Nat → K (T2 × Pend2)} {infpS : Val → NM.M St (TVal × Pend)}
    (hinfp : InfPSim env tr infp2 infpS) {s : State} (hI : Inv s) :
    ∀ (as : List Nat) (Xs : List Val), VRs s as Xs →
      WArgsR env tr s (as.map (valArg infp2)) (Xs.map fun a => (a, dropOg infpS a))
  | [], Xs, h => by
    obtain rfl : [] = Xs := h.2
    exact .nil
  | a :: as, Xs, h => by
    obtain ⟨h1, rfl⟩ := h
    exact .cons (valArg_ok hinfp hI ⟨h1 a List.mem_cons_self, rfl⟩)
      (valArgs_ok hinfp hI as _ ⟨fun x hx => h1 x (List.mem_cons_of_mem _ hx), rfl⟩)

/-- **L1's origin of an application value is the read of the origin column**: the node and the
frame recorded for the value; the test `eval e fr = some v` of `orgThunk` (the program's
`tab_get(T_EV, o) == v`, `13_tc.pk:733`) holds of every recorded origin. -/
theorem orgNode_abs {s : State} {t : St} (hI : Inv s) (hT : TRel env s t) {v : Nat} {X : Val}
    (hv : VR s v X) (hkX : kindV X = 7) :
    orgNode t.orgOf X =
      (orgOf2 s v).map fun o => (absN s.atoms s.nodes o.2, absF s o.1) := by
  cases X with
  | app h args =>
    unfold orgNode orgThunk
    dsimp only
    rw [orgOf_eq hI hT hv]
    cases ho : orgOf2 s v with
    | none => rfl
    | some o =>
      obtain ⟨f, n⟩ := o
      obtain ⟨-, -, hev⟩ := org_row hI hv ho
      have hif : (if NM.eval (absN s.atoms s.nodes n) ⟨(absF s f).inst, (absF s f).slots⟩ =
          some (Val.app h args) then
            some (Val.thunk (absN s.atoms s.nodes n) (absF s f).inst (absF s f).slots)
          else none) = some (Val.thunk (absN s.atoms s.nodes n) (absF s f).inst (absF s f).slots) :=
        ite_eq_left hev
      simp only [Option.map_some, absOv]
      rw [hif]
  | _ => exact absurd hkX (by simp [kindV])

/-- **`infer_val_full_x` at a `V_APP` row** (`13_tc.pk:731-757`): the memo `VTYF(v)`; an origin
is typed at its node under its frame; else the head with its origin, and the walk over the
argument values. -/
def appV2 (ops : AtomOps) (k : Nat) (wh2 : Nat → K Nat) (infp2 : Nat → K (T2 × Pend2))
    (infn2 : Nat → Nat → K (T2 × Pend2)) (chk2 : T2 → Nat → K Bool) (v : Nat) :
    K (T2 × Pend2) :=
  memoF2 (getTyf2 (.val v)) (putTyf2 (.val v))
    (K.read (fun s => orgOf2 s v) >>= fun o =>
      match o with
      | some (f, n) => infn2 n f
      | none =>
        K.read (fun s => rowD s v) >>= fun r =>
          match r with
          | .app h args =>
            infp2 h >>= fun Th =>
              walkP2 ops k wh2 (dropN2 infn2) chk2 Th.1 Th.2 (args.map (valArg infp2))
          | _ => K.fail .internal)

/-- **The spine arm of the full value walk is L1's `valStepS`.** -/
theorem sim_appV {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {O : OracleS St}
    {m k : Nat} {wh2 : Nat → K Nat}
    (hwh : RedSim env tr wh2 (whnfS (Policy.trace tr) O env m))
    {infp2 : Nat → K (T2 × Pend2)} {infpS : Val → NM.M St (TVal × Pend)}
    (hinfp : InfPSim env tr infp2 infpS)
    {infn2 : Nat → Nat → K (T2 × Pend2)} {infnS : Expr → Frame → NM.M St (TVal × Pend)}
    (hinfn : InfNSim env tr infn2 infnS) {chk2 : T2 → Nat → K Bool}
    {chkS : Val → TVal → Val → NM.M St Bool} (hchk : ChkSim env tr chk2 chkS)
    {infioS : Val → NM.M St Val} (v : Nat) (X : Val) (hkX : kindV X = 7) :
    Sim env tr (fun s => VR s v X) (appV2 ops k wh2 infp2 infn2 chk2 v)
      (valStepS O env tr m infpS infnS chkS infioS X) TPR := by
  unfold appV2 valStepS
  refine sim_memoTyf (pre := fun s => VR s v X) (fun s hI hv => ?_)
    (fun s s' hI hle h => h.mono hI.wf hle) ?_
  · refine ⟨⟨hv.1, fun r hr => ?_⟩, hv.2⟩
    have hkr := kind_abs hI.wf hr
    rw [hv.2, hkX] at hkr
    cases r <;> first | rfl | exact absurd hkr (by simp [VRec.kind])
  · refine Sim.readL fun s0 hI0 hv => ?_
    refine Sim.stepS (mS' := match orgOf2 s0 v with
        | some (f, n) => infnS (absN s0.atoms s0.nodes n) (absF s0 f)
        | none =>
          inferStepS env (guardMemoS (Policy.trace tr)) (rcS (Policy.trace tr))
            (rhS (Policy.trace tr)) (whnfS (Policy.trace tr) O env m) infpS
            (fun e fr _ => dropN infnS e fr) chkS infioS X)
      (fun s t hI hs hT => ?_) ?_
    · subst hs
      have he : (match orgNode t.orgOf X with
          | some (e, fr) => infnS e fr
          | none =>
            inferStepS env (guardMemoS (Policy.trace tr)) (rcS (Policy.trace tr))
              (rhS (Policy.trace tr)) (whnfS (Policy.trace tr) O env m) infpS
              (fun e fr _ => dropN infnS e fr) chkS infioS X) =
          (match orgOf2 s v with
          | some (f, n) => infnS (absN s.atoms s.nodes n) (absF s f)
          | none =>
            inferStepS env (guardMemoS (Policy.trace tr)) (rcS (Policy.trace tr))
              (rhS (Policy.trace tr)) (whnfS (Policy.trace tr) O env m) infpS
              (fun e fr _ => dropN infnS e fr) chkS infioS X) := by
        rw [orgNode_abs hI hT hv hkX]
        cases orgOf2 s v with
        | none => rfl
        | some o => rfl
      exact congrFun he t
    · cases ho : orgOf2 s0 v with
      | some o =>
        obtain ⟨f, n⟩ := o
        obtain ⟨hn, hf, hev⟩ := org_row hI0 hv ho
        have hcov : Covers (absN s0.atoms s0.nodes n) (absF s0 f).slots :=
          eval_covers hev (by rw [← hv.2]; exact hI0.vwf v)
        exact (hinfn n f _ _ hcov).pre (by rintro s - rfl; exact ⟨hn, hf⟩)
      | none =>
        dsimp only
        refine Sim.readL fun s0' _ hs => ?_
        subst hs
        obtain ⟨r, hr⟩ := get_of_lt hv.1.2
        rw [rowD_of hr]
        cases r with
        | app h args =>
          have hX : X = .app (absV s0' h) (args.map (absV s0')) := by
            rw [← hv.2, hI0.wf.absV_eq hr]; rfl
          subst hX
          obtain ⟨⟨hh, hargs⟩, -, -⟩ := hI0.wf.rows v _ hr
          have hvh : VR s0' h (absV s0' h) := ⟨⟨hh.1, Nat.lt_trans hh.2 hv.1.2⟩, rfl⟩
          have hvs : VRs s0' args (args.map (absV s0')) :=
            ⟨fun x hx => ⟨(hargs x hx).1, Nat.lt_trans (hargs x hx).2 hv.1.2⟩, rfl⟩
          show Sim env tr _
            (infp2 h >>= fun Th =>
              walkP2 ops k wh2 (dropN2 infn2) chk2 Th.1 Th.2 (args.map (valArg infp2)))
            (infpS (absV s0' h) >>= fun Th =>
              walkS (rcS (Policy.trace tr)) (whnfS (Policy.trace tr) O env m)
                (fun e fr _ => dropN infnS e fr) chkS Th
                ((args.map (absV s0')).map fun a => (a, dropOg infpS a))) TPR
          refine Sim.bindF ((hinfp h _).pre (by rintro s - rfl; exact hvh))
            fun Th TH s1 hI1 hle1 hTh => ?_
          exact (sim_walkP hops hk hwh hinfn.drop hchk _ _ Th.1 Th.2 TH.1 TH.2).pre (by
            rintro s - rfl
            exact ⟨valArgs_ok hinfp hI1 args _ (hvs.mono hI0.wf hle1), hTh⟩)
        | _ => exact Sim.fail

end

end NM.L2

#print axioms NM.L2.sim_appV
