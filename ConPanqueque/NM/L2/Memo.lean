import ConPanqueque.NM.L2.Seta

/-!
# NM/L2/Memo: the memo table `T_GUARD`

`once2`: a hit answers `true` at once; a computation that ran to its end with `true` is recorded.
`guardMemo2` (`check_proj_guard` at a field) and `unitMemo2` (`unit_like` at a head normal form)
are its two uses, against `guardMemoS` and `unitMemoS` of `NM/S/State.lean`.
-/

namespace NM.L2
open ConLeche

section
variable {env : Env} {tr : Nat → Option Snap}

/-- `tab_get(T_GUARD, key)`: the key is a value and a number, `i + 1` for the guard at the field
`i` of a structure's constant, `0` for a unit-like type. -/
def getGuard2 (v i : Nat) : K Bool := K.read fun s => decide ((v, i) ∈ s.c.t.guard)

/-- `tab_put(T_GUARD, key, …)`. -/
def putGuard2 (v i : Nat) : K Unit := fun s _ =>
  .ok () (setT (fun t => { t with guard := (v, i) :: t.guard }) s) [absOrg s]

/-- A hit answers at once; a computation that ran to its end with `true` is recorded. -/
def once2 (v i : Nat) (c : K Bool) : K Bool :=
  getGuard2 v i >>= fun hit =>
    match hit with
    | true => pure true
    | false => c >>= fun r =>
      match r with
      | true => putGuard2 v i >>= fun _ => pure true
      | false => pure false

/-- **`check_proj_guard` around its body.** -/
def guardMemo2 (v i : Nat) (c : K Bool) : K Bool := once2 v (i + 1) c
/-- **`unit_like` around the fields of a head normal form.** -/
def unitMemo2 (v : Nat) (c : K Bool) : K Bool := once2 v 0 c

theorem guard_mem {s : State} {t : St} (hI : Inv s) (hT : TRel env s t) {v i : Nat} {X : Val}
    (hp : VR s v X) : decide ((X, i) ∈ t.guard) = decide ((v, i) ∈ s.c.t.guard) := by
  rw [hT.ty.cv.guard, ← hp.2]
  refine decide_eq_decide.mpr ⟨fun h => ?_, fun h => List.mem_map.mpr ⟨_, h, rfl⟩⟩
  obtain ⟨p, hp', he⟩ := List.mem_map.mp h
  obtain ⟨p1, p2⟩ := p
  obtain ⟨h1, h2⟩ := Prod.mk.inj he
  have := (absV_eq_iff hI.wf hI.inj (hI.ty.cv.guard _ hp').2 hp.1.2).mp h1
  dsimp only at this h2
  subst this; subst h2
  exact hp'

theorem sim_putGuard {v i : Nat} {X : Val} :
    Sim env tr (fun s => VR s v X) (putGuard2 v i) (putGuard (Policy.trace tr) X i)
      fun _ _ _ => True := by
  intro hh s t hI hp hT hag
  have hag' := agree_one hag
  rw [← hT.org] at hag'
  have hle := (setT_spec hI.wf hI.cok fun t => { t with guard := (v, i) :: t.guard }).1
  have hty : TyInv (setT (fun t => { t with guard := (v, i) :: t.guard }) s) :=
    hI.ty.setT' _ rfl rfl rfl ⟨hI.ty.cv.pos, hI.ty.cv.neg, hI.ty.cv.sip, hI.ty.cv.prf,
      fun p hp' => by
        rcases List.mem_cons.mp hp' with rfl | hp'
        · exact hp.1
        · exact hI.ty.cv.guard p hp'⟩
  refine ⟨hI.setTy _ rfl rfl rfl rfl hty, hle, (),
    { t with guard := (X, i) :: t.guard, clk := t.clk + 1 }, ?_,
    hT.setTy _ rfl rfl rfl rfl rfl rfl rfl rfl
      ⟨by rw [absIo_setT]; exact hT.ty.tyio, by rw [absTf_setT]; exact hT.ty.tyf,
        by rw [absCk_setT]; exact hT.ty.chk, ?_, ?_, ?_, hT.ty.cv.sipOn, ?_, ?_⟩, rfl, trivial⟩
  · show Out.ok () ((Policy.trace tr).f { t with guard := (X, i) :: t.guard }) = _
    rw [trace_keep (st := { t with guard := (X, i) :: t.guard }) hag']
  · rw [absPr_setT]; exact hT.ty.cv.pos
  · rw [absPr_setT]; exact hT.ty.cv.neg
  · rw [absSp_setT]; exact hT.ty.cv.sip
  · rw [absPf_setT]; exact hT.ty.cv.prf
  · rw [absGd_setT]
    show (X, i) :: t.guard = (absV s v, i) :: s.c.t.guard.map (absGd s)
    rw [hT.ty.cv.guard, hp.2]

/-- **The memo rule**, from a fixed state. -/
theorem sim_once {s0 : State} {v i : Nat} {X : Val} {c2 : K Bool} {cS : NM.M St Bool}
    (hv : VR s0 v X) (hc : Sim env tr (fun s => s = s0) c2 cS BR) :
    Sim env tr (fun s => s = s0) (once2 v i c2)
      (onceS (Policy.trace tr) X i cS) BR := by
  unfold once2 getGuard2
  refine Sim.readL fun s1 hI1 hs => ?_
  subst hs
  refine Sim.stepS (mS' := match decide ((v, i) ∈ s1.c.t.guard) with
      | true => pure true
      | false => cS >>= fun r =>
        match r with
        | true => putGuard (Policy.trace tr) X i >>= fun _ => pure true
        | false => pure false) (fun s t hI hs hT => by
      subst hs
      rw [← guard_mem hI hT hv]
      rfl) ?_
  cases decide ((v, i) ∈ s1.c.t.guard) with
  | true => exact Sim.pure fun _ _ _ => rfl
  | false =>
    refine Sim.bindF hc fun r r' s2 hI2 hle2 hr => ?_
    subst hr
    cases r' with
    | false => exact Sim.pure fun _ _ _ => rfl
    | true =>
      refine Sim.bind (sim_putGuard.pre (by rintro s hI rfl; exact hv.mono hI1.wf hle2))
        fun _ _ => ?_
      exact Sim.pure fun _ _ _ => rfl

theorem sim_guardMemo {s0 : State} {v i : Nat} {X : Val} {c2 : K Bool} {cS : NM.M St Bool}
    (hv : VR s0 v X) (hc : Sim env tr (fun s => s = s0) c2 cS BR) :
    Sim env tr (fun s => s = s0) (guardMemo2 v i c2)
      (guardMemoS (Policy.trace tr) X i cS) BR := sim_once hv hc

theorem sim_unitMemo {s0 : State} {v : Nat} {X : Val} {c2 : K Bool} {cS : NM.M St Bool}
    (hv : VR s0 v X) (hc : Sim env tr (fun s => s = s0) c2 cS BR) :
    Sim env tr (fun s => s = s0) (unitMemo2 v c2) (unitMemoS (Policy.trace tr) X cS) BR := sim_once hv hc

end

end NM.L2
