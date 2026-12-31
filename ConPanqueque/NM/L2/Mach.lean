import ConPanqueque.NM.L2.Tab
import ConPanqueque.NM.S.Mach

/-!
# NM/L2/Mach: a run of the head machine on the flat stores

`mach2` takes the next hint: the run's steps that need the general engine or change the stores,
and its result.  It does them in order, `whnf` for `red`, and accepts the result if the machine's
rules derive it from the rows of the column `w`.  The guards speak of every environment that the
constant table describes (`CtOK`); a guard that does not hold is an internal error, about which
the simulation claims nothing.  `sim_mach`: `mach2` simulates `machS` (NM/S/Mach.lean).
-/

namespace NM.L2
open ConLeche

/-- `s'` is a later state of the stores, with the same tables: what the interning functions do. -/
structure Later (s s' : State) : Prop where
  le : s.Le s'
  wf : s'.WF
  cok : s'.COK
  inj : s'.atoms.Inj
  t : s'.c.t = s.c.t
  org : s'.c.org = s.c.org
  cov : RCov s'

theorem Later.trans {a b c : State} (h1 : Later a b) (h2 : Later b c) : Later a c :=
  ⟨h1.le.trans h2.le, h2.wf, h2.cok, h2.inj, h2.t.trans h1.t, h2.org.trans h1.org, h2.cov⟩

/-- `s'` is a later state of the stores, with the same tables and new origins from the list `L` only: what `eval` does. -/
structure LaterO (s s' : State) (L : List OrgE) : Prop where
  le : s.Le s'
  wf : s'.WF
  cok : s'.COK
  inj : s'.atoms.Inj
  t : s'.c.t = s.c.t
  org : ∃ more, s'.c.org = more ++ s.c.org ∧ ∀ p ∈ more, absO s' p ∈ L
  cov : RCov s'

/-- The rows of the column `w`, as values. -/
def rows2 (s : State) (x y : Val) : Prop := ∃ p ∈ s.c.t.w, absV s p.1 = x ∧ absV s p.2 = y

open Classical in
noncomputable def guard2K (p : State → Prop) : K Unit := fun s _ => if p s then .ok () s [] else .err .internal

open Classical in
noncomputable def move2 (s' : State) : K Unit := fun s _ =>
  if ∀ env, CtOK env s → Inv s → Later s s' then .ok () s' [] else .err .internal

/-- The value `K` of the id `k` is met on the way from `v`. -/
def Met (v k : Nat) (K : Val) (s : State) : Prop :=
  VR s k K ∧ ∀ env, CtOK env s → Inv s → Reach env (rows2 s) (absV s v) K

open Classical in
/-- The closure `e`, `i`, `l`, met on the way from `v`, is evaluated; one policy point. -/
noncomputable def org2 (v : Nat) (s' : State) (e : Expr) (i : Inst) (l : List Val) : K Unit := fun s _ =>
  if ∀ env, CtOK env s → Inv s → LaterO s s' (orgsOf e ⟨i, l⟩) ∧ Reach env (rows2 s) (absV s v) (.thunk e i l) then .ok () s' [absOrg s'] else .err .internal

noncomputable def HCmd.run (wh : Nat → K Nat) (v : Nat) : HCmd → K Unit
  | .move s' => move2 s'
  | .mark k K => guard2K (Met v k K) >>= fun _ => putW2 k k
  | .red x X => guard2K (Met v x X) >>= fun _ => wh x >>= fun _ => pure ()
  | .org s' e i l => org2 v s' e i l

noncomputable def machRun2 (wh : Nat → K Nat) (v : Nat) : List HCmd → K Unit
  | [] => pure ()
  | c :: cs => c.run wh v >>= fun _ => machRun2 wh v cs

/-- What a result must satisfy. -/
def Done (v r : Nat) (Y : Val) (s : State) : Prop :=
  VR s r Y ∧ FixW s r ∧ ∀ env, CtOK env s → Inv s → MRed env (rows2 s) (absV s v) Y

/-- **A run of the head machine from `v`**; `none`: the general engine is to do it. -/
noncomputable def mach2 (wh : Nat → K Nat) (v : Nat) : K (Option Nat) :=
  K.hint >>= fun h =>
    match h with
    | none => pure none
    | some (cs, r, Y) => machRun2 wh v cs >>= fun _ => guard2K (Done v r Y) >>= fun _ => pure (some r)

/-! ## The simulation -/

variable {env : Env} {tr : Nat → Option Snap}

theorem rows2_rel {s : State} {t : St} (hT : TRel env s t) {x y : Val} (h : rows2 s x y) : rowsW t x y := by
  obtain ⟨p, hp, rfl, rfl⟩ := h
  show _ ∈ t.w
  rw [hT.w]
  exact List.mem_map_of_mem (f := absP s) hp

theorem sim_chk {pre : State → Prop} {p : State → Prop} {q : St → Prop}
    (h : ∀ s t, Inv s → pre s → TRel env s t → p s → q t) :
    Sim env tr pre (guard2K p) (guardS q) fun s _ _ => p s := by
  intro hh s t hI hp hT
  unfold guard2K guardS
  by_cases hps : p s
  · rw [ite_eq_left hps, ite_eq_left (h s t hI hp hT hps)]
    exact fun _ => ⟨hI, .refl _, (), t, rfl, hT, rfl, hps⟩
  · rw [ite_eq_right hps]; trivial

theorem sim_move {pre : State → Prop} {s' : State} :
    Sim env tr pre (move2 s') (Pure.pure () : NM.M St Unit) fun _ _ _ => True := by
  intro hh s t hI hp hT
  unfold move2
  by_cases hg : ∀ env, CtOK env s → Inv s → Later s s'
  · rw [ite_eq_left hg]
    have g := hg env hT.ct hI
    exact fun _ => ⟨hI.grow g.le g.wf g.cok g.inj g.t g.cov, g.le, (), t, rfl, hT.grow hI g.le g.t g.org, rfl, trivial⟩
  · rw [ite_eq_right hg]; trivial

theorem sim_org {v : Nat} {X : Val} {s' : State} {e : Expr} {i : Inst} {l : List Val} :
    Sim env tr (fun s => VR s v X) (org2 v s' e i l)
      (guardS (fun st => Reach env (rowsW st) X (.thunk e i l)) >>= fun _ => putOrgs (Policy.trace tr) (orgsOf e ⟨i, l⟩)) fun _ _ _ => True := by
  intro hh s t hI hp hT
  unfold org2
  by_cases hg : ∀ env, CtOK env s → Inv s → LaterO s s' (orgsOf e ⟨i, l⟩) ∧ Reach env (rows2 s) (absV s v) (.thunk e i l)
  · rw [ite_eq_left hg]
    obtain ⟨g, hr⟩ := hg env hT.ct hI
    intro hag
    have hr' : Reach env (rowsW t) X (.thunk e i l) := by
      have := hr.mono fun x y h => rows2_rel hT h
      rwa [hp.2] at this
    have hI' := hI.grow g.le g.wf g.cok g.inj g.t g.cov
    obtain ⟨more, hmore, hin⟩ := g.org
    have hsub : ∀ p ∈ absOrg s', p ∈ t.org ++ orgsOf e ⟨i, l⟩ := by
      intro p hp
      unfold absOrg at hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      rw [hmore] at hq
      rcases List.mem_append.mp (List.mem_reverse.mp hq) with hq | hq
      · exact List.mem_append_right _ (hin q hq)
      · refine List.mem_append_left _ ?_
        rw [hT.org, absO_le hI.wf g.le (hI.cok.org q hq)]
        exact List.mem_map.mpr ⟨q, List.mem_reverse.mpr hq, rfl⟩
    refine ⟨hI', g.le, (), { t with clk := t.clk + 1, org := absOrg s' }, ?_, ?_, rfl, trivial⟩
    · show M.bind (guardS _) _ t = _
      unfold M.bind guardS
      rw [ite_eq_left hr']
      show Out.ok () ((Policy.trace tr).f { t with org := t.org ++ orgsOf e ⟨i, l⟩ }) = _
      rw [trace_f (st := { t with org := t.org ++ orgsOf e ⟨i, l⟩ }) (agree_one hag) hsub]
    · refine ⟨?_, ?_, ?_, rfl, ?_, ?_, hT.ct.mono hI.wf g.le, (hT.ty.grow hI.wf hI.ty g.le g.t).st rfl rfl rfl⟩
      · rw [g.t, absP_le hI.wf g.le hI.wcc]; exact hT.wcc
      · rw [g.t, absP_le hI.wf g.le hI.w]; exact hT.w
      · rw [g.t, absP_le hI.wf g.le hI.red]; exact hT.red
      · rw [g.t]
        intro p hp
        rw [absV_le' hI.wf g.le (hI.red p hp).1.2]
        exact hT.dred p hp
      · rw [g.t]
        intro p hp
        rw [absV_le' hI.wf g.le (hI.unf p hp).1.2, absV_le' hI.wf g.le (hI.unf p hp).2.2]
        exact hT.unf p hp
  · rw [ite_eq_right hg]; trivial

theorem sim_hintP {pre : State → Prop} :
    Sim env tr pre K.hint (machEv (Policy.trace tr)) fun s h e => e = h.ev ∧ pre s := by
  intro hh s t hI hp hT
  cases hh with
  | nil => trivial
  | cons x hh =>
    intro hag
    have ha : tr t.clk = some (.mach x.ev) := agree_one hag
    refine ⟨hI, .refl _, _, { t with clk := t.clk + 1 }, ?_, ?_, rfl, rfl, hp⟩
    · show Out.ok ((Policy.trace tr).ev t.clk) ((Policy.trace tr).f t) = _
      have e1 : (Policy.trace tr).ev t.clk = x.ev := by
        show (match tr t.clk with | some (.mach e) => e | _ => none) = _
        rw [ha]
      have e2 : (Policy.trace tr).f t = { t with clk := t.clk + 1 } := by
        show ({ t with clk := t.clk + 1, org := match tr t.clk with
          | some (.org l) => if ∀ p ∈ l, p ∈ t.org then l else t.org
          | _ => t.org } : St) = _
        rw [ha]
      rw [e1, e2]
    · exact ⟨hT.wcc, hT.w, hT.red, hT.org, hT.dred, hT.unf, hT.ct, hT.ty.st rfl rfl rfl⟩

/-- **A choice**: the number of the next hint. -/
def pick2 : K Nat := K.hint >>= fun h => pure h.ev.num

theorem Sim.pick {γ δ : Type} {pre : State → Prop} {f2 : Nat → K γ} {fS : Nat → NM.M St δ} {Q : State → γ → δ → Prop}
    (h : ∀ n, Sim env tr pre (f2 n) (fS n) Q) :
    Sim env tr pre (pick2 >>= f2) (pickS (Policy.trace tr) >>= fS) Q := by
  refine Sim.bind (R := fun s n n' => n' = n ∧ pre s) ?_ fun n n' => Sim.fix fun s0 _ hp => ?_
  · have e : pickS (Policy.trace tr) = machEv (Policy.trace tr) >>= fun e => Pure.pure e.num := rfl
    rw [e]
    unfold pick2
    refine Sim.bind sim_hintP fun h e => ?_
    exact Sim.pure fun _ _ he => ⟨by rw [he.1.1], he.1.2⟩
  · obtain ⟨⟨rfl, hp⟩, -⟩ := hp
    exact (h _).pre fun s _ hs => hs ▸ hp

/-- A rule that is tried unless a choice says no. -/
def try2 (c : K Bool) : K Bool := pick2 >>= fun n => if n = 0 then c else pure false

theorem sim_try {pre : State → Prop} {c2 : K Bool} {cS : NM.M St Bool}
    (h : Sim env tr pre c2 cS fun _ a b => b = a) :
    Sim env tr pre (try2 c2) (tryS (pickS (Policy.trace tr)) cS) fun _ a b => b = a := by
  unfold try2 tryS
  refine Sim.pick fun n => ?_
  split
  · exact h
  · exact Sim.pure fun _ _ _ => rfl

theorem sim_hint {pre : State → Prop} :
    Sim env tr pre K.hint (machEv (Policy.trace tr)) fun _ h e => e = h.ev :=
  sim_hintP.weaken (fun _ _ h => h) fun _ _ _ _ h => h.1

theorem M.bind_assoc {σ α β γ : Type} (m : NM.M σ α) (f : α → NM.M σ β) (g : β → NM.M σ γ) :
    (m >>= f) >>= g = m >>= fun a => f a >>= g := by
  funext st
  show M.bind (M.bind m f) g st = M.bind m (fun a => M.bind (f a) g) st
  unfold M.bind
  cases m st <;> rfl

theorem Sim.eqS {α β : Type} {pre : State → Prop} {m2 : K α} {mS mS' : NM.M St β}
    {R : State → α → β → Prop} (he : mS = mS') (h : Sim env tr pre m2 mS' R) :
    Sim env tr pre m2 mS R := he ▸ h

/-- A value id that is there before is there after. -/
theorem Sim.keepV {α β : Type} {s1 : State} {m2 : K α} {mS : NM.M St β} {R : State → α → β → Prop} {v : Nat} {X : Val}
    (h : Sim env tr (fun s => s = s1) m2 mS R) (hv : VR s1 v X) :
    Sim env tr (fun s => s = s1) m2 mS fun s _ _ => VR s v X := by
  intro hh s t hI hp hT
  have g := h hh s t hI hp hT
  subst hp
  cases hm : m2 s hh with
  | err e => trivial
  | out s' seg => rw [hm] at g; exact g
  | ok a s' seg =>
    rw [hm] at g
    intro hag
    obtain ⟨hI', hle, b, t', e, hT', hc, -⟩ := g hag
    exact ⟨hI', hle, b, t', e, hT', hc, hv.mono hI.wf hle⟩

variable {wh2 : Nat → K Nat} {whS : Val → NM.M St Val} {v : Nat} {X : Val}

theorem sim_machRun (hwh : ∀ v X, Sim env tr (fun s => VR s v X) (wh2 v) (whS X) fun _ _ _ => True) :
    ∀ cs : List HCmd, Sim env tr (fun s => VR s v X) (machRun2 wh2 v cs)
      (machRunS (Policy.trace tr) env whS X (cs.filterMap HCmd.ev)) fun s _ _ => VR s v X
  | [] => Sim.pure fun _ _ h => h
  | c :: cs => by
    rw [machRun2]
    have hguard : ∀ k K, Sim env tr (fun s => VR s v X) (guard2K (Met v k K))
        (guardS fun st => Reach env (rowsW st) X K) fun s _ _ => Met v k K s := fun k K =>
      sim_chk fun s t hI hv hT hm => by
        have := (hm.2 env hT.ct hI).mono fun x y h => rows2_rel hT h
        rwa [hv.2] at this
    cases c with
    | move s' =>
      refine Sim.bindL (b := ()) sim_move fun _ => ?_
      exact (sim_machRun hwh cs).pre fun s _ ⟨_, s0, hI0, hv0, hle⟩ => hv0.mono hI0.wf hle
    | mark k K =>
      show Sim env tr _ ((guard2K (Met v k K) >>= fun _ => putW2 k k) >>= fun _ => machRun2 wh2 v cs)
        (guardS (fun st => Reach env (rowsW st) X K) >>= fun _ => putW (Policy.trace tr) K K >>= fun _ =>
          machRunS (Policy.trace tr) env whS X (cs.filterMap HCmd.ev)) _
      refine Sim.eqS (M.bind_assoc _ _ _).symm ?_
      refine Sim.bind (R := fun s _ _ => VR s v X) ?_ fun _ _ => (sim_machRun hwh cs).pre fun s _ h => h.1
      refine Sim.bind (hguard k K) fun _ _ => ?_
      refine Sim.fix fun s1 hI1 ⟨hm, s0, hI0, hv0, hle⟩ => ?_
      have hv1 := hv0.mono hI0.wf hle
      exact Sim.keepV (sim_putW.pre fun s _ h => by subst h; exact ⟨hm.1, hm.1, .inl rfl⟩) hv1
    | red x Y =>
      show Sim env tr _ ((guard2K (Met v x Y) >>= fun _ => wh2 x >>= fun _ => Pure.pure ()) >>= fun _ => machRun2 wh2 v cs)
        (guardS (fun st => Reach env (rowsW st) X Y) >>= fun _ => (whS Y >>= fun _ => Pure.pure ()) >>= fun _ =>
          machRunS (Policy.trace tr) env whS X (cs.filterMap HCmd.ev)) _
      refine Sim.eqS (M.bind_assoc _ _ _).symm ?_
      refine Sim.bind (R := fun s _ _ => VR s v X) ?_ fun _ _ => (sim_machRun hwh cs).pre fun s _ h => h.1
      refine Sim.bind (hguard x Y) fun _ _ => ?_
      refine Sim.fix fun s1 hI1 ⟨hm, s0, hI0, hv0, hle⟩ => ?_
      have hv1 := hv0.mono hI0.wf hle
      refine Sim.bind (Sim.keepV ((hwh x Y).pre fun s _ h => by subst h; exact hm.1) hv1) fun _ _ => ?_
      exact Sim.pure fun s _ h => h.1

    | org s' e i l =>
      show Sim env tr _ (org2 v s' e i l >>= fun _ => machRun2 wh2 v cs)
        (guardS (fun st => Reach env (rowsW st) X (.thunk e i l)) >>= fun _ => putOrgs (Policy.trace tr) (orgsOf e ⟨i, l⟩) >>= fun _ =>
          machRunS (Policy.trace tr) env whS X (cs.filterMap HCmd.ev)) _
      refine Sim.eqS (M.bind_assoc _ _ _).symm ?_
      refine Sim.bind sim_org fun _ _ => ?_
      exact (sim_machRun hwh cs).pre fun s _ ⟨_, s0, hI0, hv0, hle⟩ => hv0.mono hI0.wf hle

/-- **A run of the head machine on the flat stores is one of the first layer.** -/
theorem sim_mach (hwh : ∀ v X, Sim env tr (fun s => VR s v X) (wh2 v) (whS X) fun _ _ _ => True) :
    Sim env tr (fun s => VR s v X) (mach2 wh2 v) (machS (Policy.trace tr) env whS X)
      fun s o o' => OptR s o o' ∧ ∀ r, o = some r → FixW s r := by
  unfold mach2 machS
  refine Sim.bind sim_hint fun h e => ?_
  refine Sim.fix fun s1 hI1 ⟨he, s0, hI0, hv0, hle⟩ => ?_
  subst he
  have hv1 := hv0.mono hI0.wf hle
  cases h with
  | none => exact Sim.pure fun s _ _ => ⟨⟨rfl, fun _ h => nomatch h⟩, fun _ h => nomatch h⟩
  | some p =>
    obtain ⟨cs, r, Y⟩ := p
    refine Sim.bind ((sim_machRun hwh cs).pre fun s _ h => by subst h; exact hv1) fun _ _ => ?_
    refine Sim.bind (R := fun s _ _ => Done v r Y s) (sim_chk fun s t hI hv hT hd => ?_) fun _ _ => ?_
    · have := (hd.2.2 env hT.ct hI).mono fun x y h => rows2_rel hT h
      rwa [hv.1.2] at this
    · exact Sim.pure fun s _ h => ⟨⟨by rw [Option.map_some, h.1.1.2], fun r' hr => by cases hr; exact h.1.1.1⟩,
        fun r' hr => by cases hr; exact h.1.2.1⟩

/-! ## One step of conversion -/

/-- What the result of a step must satisfy: the machine's rules derive it; it need not be a normal form. -/
def DoneU (v r : Nat) (Y : Val) (s : State) : Prop :=
  VR s r Y ∧ ∀ env, CtOK env s → Inv s → MRed env (rows2 s) (absV s v) Y

/-- **A step of the head machine from `v`** (`m_srun` of `12_red_m.pk`). -/
noncomputable def machU2 (wh : Nat → K Nat) (v : Nat) : K (Option Nat) :=
  K.hint >>= fun h =>
    match h with
    | none => pure none
    | some (cs, r, Y) => machRun2 wh v cs >>= fun _ => guard2K (DoneU v r Y) >>= fun _ => pure (some r)

/-- **A step on the flat stores is a run of the first layer.** -/
theorem sim_machU (hwh : ∀ v X, Sim env tr (fun s => VR s v X) (wh2 v) (whS X) fun _ _ _ => True) :
    Sim env tr (fun s => VR s v X) (machU2 wh2 v) (machS (Policy.trace tr) env whS X) OptR := by
  unfold machU2 machS
  refine Sim.bind sim_hint fun h e => ?_
  refine Sim.fix fun s1 hI1 ⟨he, s0, hI0, hv0, hle⟩ => ?_
  subst he
  have hv1 := hv0.mono hI0.wf hle
  cases h with
  | none => exact Sim.pure fun s _ _ => ⟨rfl, fun _ h => nomatch h⟩
  | some p =>
    obtain ⟨cs, r, Y⟩ := p
    refine Sim.bind ((sim_machRun hwh cs).pre fun s _ h => by subst h; exact hv1) fun _ _ => ?_
    refine Sim.bind (R := fun s _ _ => DoneU v r Y s) (sim_chk fun s t hI hv hT hd => ?_) fun _ _ => ?_
    · have := (hd.2 env hT.ct hI).mono fun x y h => rows2_rel hT h
      rwa [hv.1.2] at this
    · exact Sim.pure fun s _ h => ⟨by rw [Option.map_some, h.1.1.2], fun r' hr => by cases hr; exact h.1.1.1⟩

end NM.L2
