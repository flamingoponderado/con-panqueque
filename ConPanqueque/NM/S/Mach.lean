import ConPanqueque.NM.Mach
import ConPanqueque.NM.S.State

/-!
# NM/S/Mach: a run of the head machine, as the first layer sees it

The first layer does not compute a run of the head machine.  The policy tells it, at the clock of
the run, what the run left to the general engine and its result (`MEv`); `machS` does what was
left, by `whnf`, and accepts the result if the machine's rules derive it from the rows of the
table `w` (`MRed`).  Whatever it is told, it is sound (`machS_sound`).
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V]

/-- What a proposition cannot decide when the machine is executed: only the smoke tests execute
it, with a policy that never gets here. -/
def guardFail (_ : St → Prop) : M St Unit := M.fail

open Classical in
/-- Go on only if `p` holds. -/
@[implemented_by guardFail]
noncomputable def guardS (p : St → Prop) : M St Unit := fun st => if p st then .ok () st else .err

/-- The rows of the table `w`. -/
def rowsW (st : St) (x y : Val) : Prop := (x, y) ∈ st.w

/-- What the policy says of this run; one policy point. -/
def machEv (P : Policy) : M St MEv := fun st => .ok (P.ev st.clk) (P.f st)

/-- One thing that the machine left to the general engine. -/
def MCmd.run (P : Policy) (wh : Val → M St Val) : MCmd → M St Unit
  | .mark K => putW P K K
  | .red X => wh X >>= fun _ => pure ()
  | .org e i l => putOrgs P (orgsOf e ⟨i, l⟩)

def MCmd.val : MCmd → Val
  | .mark K => K
  | .red X => X
  | .org e i l => .thunk e i l

def machRunS (P : Policy) (env : Env) (wh : Val → M St Val) (v : Val) : List MCmd → M St Unit
  | [] => pure ()
  | c :: cs =>
    guardS (fun st => Reach env (rowsW st) v c.val) >>= fun _ => c.run P wh >>= fun _ =>
      machRunS P env wh v cs

/-- **A run of the head machine from `v`**; `none`: the general engine is to do it. -/
def machS (P : Policy) (env : Env) (wh : Val → M St Val) (v : Val) : M St (Option Val) :=
  machEv P >>= fun e =>
    match e with
    | none => pure none
    | some (cs, Y) =>
      machRunS P env wh v cs >>= fun _ => guardS (fun st => MRed env (rowsW st) v Y) >>= fun _ =>
        pure (some Y)

/-! ## Soundness -/

theorem guardS_spec {I : St → Prop} {p : St → Prop} {Q : Prop} (h : ∀ st, I st → p st → Q) :
    Triple I (guardS p) fun _ => Q := by
  intro st hI
  unfold guardS
  split
  · rename_i hp; exact ⟨h st hI hp, hI⟩
  · trivial

theorem machEv_spec {P : Policy} {env : Env} {M : Name → List Nat → V} :
    Triple (St.Inv env M) (machEv P) fun _ => True :=
  fun st hI => ⟨trivial, hI.weaken (P.sub st)⟩

theorem rowsW_sound {env : Env} {M : Name → List Nat → V} {st : St} (hI : St.Inv env M st) :
    ∀ x y, rowsW st x y → ∀ d, x.GoodAt env d → RedAt M d x.rb y.rb ∧ y.GoodAt env d :=
  fun _ _ h d hx => (hI.w _ h).2 d hx.below

variable {P : Policy} {env : Env}

theorem machRunS_spec (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ) {wh : Val → M St Val}
    (hwh : ∀ d, RedFnS m d (St.Inv env m.M) wh) {v : Val} {d : Nat} (hv : v.GoodAt env d) :
    ∀ cs : List MCmd, Triple (St.Inv env m.M) (machRunS P env wh v cs) fun _ => True
  | [] => Triple.pure trivial
  | c :: cs => by
    rw [machRunS]
    refine Triple.bind (guardS_spec (Q := c.val.GoodAt env d) fun st hI hr =>
      hr _ (gclosed_good m hin (rowsW_sound hI) d) hv) fun _ hc => ?_
    refine Triple.bind (P := fun _ => True) ?_ fun _ _ => machRunS_spec m hin hwh hv cs
    cases c with
    | mark K => exact putW_spec ⟨hc.toGood, fun d' hb => ⟨redAt_refl _ _ _, ⟨hc.toGood, hb⟩⟩⟩
    | red X => exact Triple.bind (hwh d X hc) fun _ _ => Triple.pure trivial
    | org e i l => exact putOrgs_spec (orgsOf_good (EvOk.of_thunk hc))

/-- **Whatever the machine is said to have done, what is accepted is sound.** -/
theorem machS_sound (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ) {wh : Val → M St Val}
    (hwh : ∀ d, RedFnS m d (St.Inv env m.M) wh) {v : Val} {d : Nat} (hv : v.GoodAt env d) :
    Triple (St.Inv env m.M) (machS P env wh v) fun o =>
      ∀ r, o = some r → RedAt m.M d v.rb r.rb ∧ r.GoodAt env d := by
  unfold machS
  refine Triple.bind machEv_spec fun e _ => ?_
  split
  · exact Triple.pure fun _ h => nomatch h
  · rename_i cs Y
    refine Triple.bind (machRunS_spec m hin hwh hv cs) fun _ _ => ?_
    refine Triple.bind (guardS_spec (Q := RedAt m.M d v.rb Y.rb ∧ Y.GoodAt env d) fun st hI h =>
      h.sound m hin (rowsW_sound hI) d hv) fun _ h => ?_
    exact Triple.pure fun r hr => by cases hr; exact h

end NM

#print axioms NM.machS_sound
