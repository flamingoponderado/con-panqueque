import ConPanqueque.NM.L2.Lazy

/-!
# NM/L2/Spine: `app_rule` on the flat stores (U6)

The same-head rule of conversion (`app_rule`, `14_cv.pk`) against L1's `appRuleS`
(`NM/S/ConvRules`), for every callee that simulates:

* `convArgs2`, **`sim_convArgs`**: the untyped pairwise comparison (`convArgsS`).
* `spineT2`, **`sim_spineT`**: the arguments against the head's type, left to right
  (`spineTS`): `whnf` of the type, the domain by the non-writing `eval`, `cv` at the domain, the
  codomain by `pi_cod` under the LEFT argument; at a type that is no `∀` the rest is compared
  without types.
* `headTy2`, **`sim_headTy`**: the head's type (`headTyS`): the cheap grade at a projection
  row, else the full grade; the answer is a value id, or "a λ-type".
* `appRule2`, **`sim_appRule`**: two application rows with the same number of arguments,
  `head_ok`, the head's type, then the spine.

The telescope mode of the Pancake text (`tel`), its guard `p != q` in front of `cv`, and the
codomain taken only when an argument follows are refinements (L2-ARCH 9.7 (a), (c)); L2 follows
L1 here.
-/

namespace NM.L2
open ConLeche ConLeche.Rules

section
variable {env : Env} {tr : Nat → Option Snap} {α β γ δ : Type}

/-! ## Untyped pairwise comparison -/

/-- **`convArgs`**: pairwise, left to right, without a type. -/
def convArgs2 (cv2 : Nat → Nat → Option Nat → K Bool) : List Nat → List Nat → K Bool
  | [], [] => pure true
  | a :: as, b :: bs =>
    cv2 a b none >>= fun r =>
      match r with
      | true => convArgs2 cv2 as bs
      | false => pure false
  | _, _ => pure false

theorem VRs.cons {s : State} {a : Nat} {as : List Nat} {Xs : List Val}
    (h : VRs s (a :: as) Xs) :
    ∃ X Xs', Xs = X :: Xs' ∧ VR s a X ∧ VRs s as Xs' :=
  ⟨absV s a, as.map (absV s), h.2.symm, ⟨h.1 a List.mem_cons_self, rfl⟩,
    fun v hv => h.1 v (List.mem_cons_of_mem _ hv), rfl⟩

theorem VRs.nil {s : State} {Xs : List Val} (h : VRs s [] Xs) : Xs = [] := h.2.symm

/-- **`convArgs` is L1's `convArgsS`.** -/
theorem sim_convArgs {cv2 : Nat → Nat → Option Nat → K Bool} {cvS : CvS St}
    (hcv : TCvSim env tr cv2 cvS) :
    ∀ (as bs : List Nat) (As Bs : List Val),
      Sim env tr (fun s => VRs s as As ∧ VRs s bs Bs) (convArgs2 cv2 as bs)
        (convArgsS cvS As Bs) BR
  | [], [], As, Bs => by
    refine Sim.fix fun s0 hI0 ⟨ha, hb⟩ => ?_
    obtain rfl := ha.nil
    obtain rfl := hb.nil
    rw [convArgs2, convArgsS]
    exact Sim.pure fun _ _ _ => rfl
  | a :: as, b :: bs, As, Bs => by
    refine Sim.fix fun s0 hI0 ⟨ha, hb⟩ => ?_
    obtain ⟨X, As', rfl, hx, has⟩ := ha.cons
    obtain ⟨Y, Bs', rfl, hy, hbs⟩ := hb.cons
    rw [convArgs2, convArgsS]
    unfold andThenS
    refine Sim.bindF ((hcv a b none X Y none).pre (by
      rintro s - rfl; exact ⟨hx, hy, OTR.none⟩)) fun r r' s1 hI1 hle1 hr => ?_
    subst hr
    cases r' with
    | false => exact Sim.pure fun _ _ _ => rfl
    | true =>
      exact (sim_convArgs hcv as bs As' Bs').pre (by
        rintro s - rfl; exact ⟨has.mono hI0.wf hle1, hbs.mono hI0.wf hle1⟩)
  | [], b :: bs, As, Bs => by
    refine Sim.fix fun s0 hI0 ⟨ha, hb⟩ => ?_
    obtain rfl := ha.nil
    obtain ⟨Y, Bs', rfl, -, -⟩ := hb.cons
    simp only [convArgs2, convArgsS]
    exact Sim.pure fun _ _ _ => rfl
  | a :: as, [], As, Bs => by
    refine Sim.fix fun s0 hI0 ⟨ha, hb⟩ => ?_
    obtain rfl := hb.nil
    obtain ⟨X, As', rfl, -, -⟩ := ha.cons
    simp only [convArgs2, convArgsS]
    exact Sim.pure fun _ _ _ => rfl

/-! ## The spine against the head's type -/

/-- **`spineT`** (the loop of `app_rule` at a typed head, without the telescope mode): the type
reduced to a `∀`, the two arguments compared at its domain, the codomain under the left
argument; at a type that is no `∀`, the arguments left are compared without a type. -/
def spineT2 (ops : AtomOps) (k : Nat) (cv2 : Nat → Nat → Option Nat → K Bool)
    (wh2 : Nat → K Nat) : Nat → List Nat → List Nat → K Bool
  | _, [], [] => pure true
  | t, a :: as, b :: bs =>
    wh2 t >>= fun w =>
      K.read (fun s => piKids s w) >>= fun q =>
        match q with
        | some (pd, pb, pf) =>
          K.lift (domM ops k (.val w) pd pf) >>= fun d =>
            K.snap >>= fun _ =>
              cv2 a b (some d) >>= fun r =>
                match r with
                | true =>
                  piCod2 ops k pb pf a >>= fun t' =>
                    K.snap >>= fun _ => spineT2 ops k cv2 wh2 t' as bs
                | false => pure false
        | none => convArgs2 cv2 (a :: as) (b :: bs)
  | _, _, _ => pure false

/-- L1's `spineTS` after the reduction of the type. -/
def spineStepS {σ : Type} (rc : Expr → Frame → NM.M σ Unit) (cv : CvS σ)
    (wh : Val → NM.M σ Val) (a b : Val) (as bs : List Val) (w : Val) : NM.M σ Bool :=
  match w with
  | .pi ty bd inst slots =>
    match NM.eval ty ⟨inst, slots⟩ with
    | some dom =>
      rc ty ⟨inst, slots⟩ >>= fun _ =>
        cv a b (some dom) >>= fun r =>
          match r with
          | true =>
            match NM.eval bd (trimFor bd ⟨inst, a :: slots⟩) with
            | some t' =>
              rc bd (trimFor bd ⟨inst, a :: slots⟩) >>= fun _ => spineTS rc cv wh t' as bs
            | none => M.fail
          | false => pure false
    | none => M.fail
  | _ => convArgsS cv (a :: as) (b :: bs)

theorem spineTS_cons {σ : Type} (rc : Expr → Frame → NM.M σ Unit) (cv : CvS σ)
    (wh : Val → NM.M σ Val) (t a b : Val) (as bs : List Val) :
    spineTS rc cv wh t (a :: as) (b :: bs) = wh t >>= spineStepS rc cv wh a b as bs := by
  rw [spineTS]; rfl

theorem spineStepS_other {σ : Type} (rc : Expr → Frame → NM.M σ Unit) (cv : CvS σ)
    (wh : Val → NM.M σ Val) (a b : Val) (as bs : List Val) {w : Val} (h : kindV w ≠ 6) :
    spineStepS rc cv wh a b as bs w = convArgsS cv (a :: as) (b :: bs) := by
  cases w <;> first | rfl | exact absurd rfl h

/-- **`spineT` is L1's `spineTS`.** -/
theorem sim_spineT {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {k : Nat}
    {cv2 : Nat → Nat → Option Nat → K Bool} {cvS : CvS St} (hcv : TCvSim env tr cv2 cvS)
    {wh2 : Nat → K Nat} {whS : Val → NM.M St Val} (hwh : RedSim env tr wh2 whS) :
    ∀ (as bs : List Nat) (t : Nat) (T : Val) (As Bs : List Val),
      Sim env tr (fun s => VR s t T ∧ VRs s as As ∧ VRs s bs Bs)
        (spineT2 ops k cv2 wh2 t as bs) (spineTS (rcS (Policy.trace tr)) cvS whS T As Bs) BR
  | [], [], t, T, As, Bs => by
    refine Sim.fix fun s0 hI0 ⟨_, ha, hb⟩ => ?_
    obtain rfl := ha.nil
    obtain rfl := hb.nil
    rw [spineT2, spineTS]
    exact Sim.pure fun _ _ _ => rfl
  | [], b :: bs, t, T, As, Bs => by
    refine Sim.fix fun s0 hI0 ⟨_, ha, hb⟩ => ?_
    obtain rfl := ha.nil
    obtain ⟨Y, Bs', rfl, -, -⟩ := hb.cons
    simp only [spineT2, spineTS]
    exact Sim.pure fun _ _ _ => rfl
  | a :: as, [], t, T, As, Bs => by
    refine Sim.fix fun s0 hI0 ⟨_, ha, hb⟩ => ?_
    obtain rfl := hb.nil
    obtain ⟨X, As', rfl, -, -⟩ := ha.cons
    simp only [spineT2, spineTS]
    exact Sim.pure fun _ _ _ => rfl
  | a :: as, b :: bs, t, T, As, Bs => by
    refine Sim.fix fun s0 hI0 ⟨ht, ha, hb⟩ => ?_
    obtain ⟨X, As', rfl, hx, has⟩ := ha.cons
    obtain ⟨Y, Bs', rfl, hy, hbs⟩ := hb.cons
    rw [spineT2, spineTS_cons]
    refine Sim.bindF ((hwh t T).pre (by rintro s - rfl; exact ht)) fun w W s1 hI1 hle1 hw => ?_
    have hx1 := hx.mono hI0.wf hle1
    have hy1 := hy.mono hI0.wf hle1
    have has1 := has.mono hI0.wf hle1
    have hbs1 := hbs.mono hI0.wf hle1
    refine Sim.readL fun s1' _ hs => ?_
    subst hs
    rcases piKids_spec hI1 hw with h1 | ⟨hkn, hne⟩
    case inr =>
      rw [hkn, spineStepS_other _ _ _ _ _ _ _ hne]
      exact (sim_convArgs hcv (a :: as) (b :: bs) (X :: As') (Y :: Bs')).pre (by
        rintro s - rfl
        exact ⟨⟨fun v hv => by
            rcases List.mem_cons.mp hv with rfl | hv
            · exact hx1.1
            · exact has1.1 v hv, by rw [List.map_cons, hx1.2, has1.2]⟩,
          ⟨fun v hv => by
            rcases List.mem_cons.mp hv with rfl | hv
            · exact hy1.1
            · exact hbs1.1 v hv, by rw [List.map_cons, hy1.2, hbs1.2]⟩⟩)
    obtain ⟨pd, pb, pf, ty, bd, fr, hkids, rfl, hcp, hnd, hnb, hf⟩ := h1
    rw [hkids]
    obtain ⟨hcd, ⟨dom, hdom⟩, hbody⟩ := pi_evals hI1 hnd hnb hcp
    have hXd : X.isDummy = false := by rw [← hx1.2]; exact hI1.wf.absV_ne_dummy hx1.1.1 hx1.1.2
    obtain ⟨hcb, cod, hcod⟩ := hbody X hXd
    unfold spineStepS
    dsimp only
    rw [show (⟨fr.inst, fr.slots⟩ : Frame) = fr from rfl, hdom]
    dsimp only
    rw [hcod]
    dsimp only
    refine Sim.bindLF (b := dom) (R := VR) ((sim_domP hops hk hcd hdom).pre (by
      rintro s - rfl; exact ⟨hkids, hnd, hf⟩)) fun d s2 hI2 hle2 hd => ?_
    refine Sim.bindF sim_snap fun _ _ s3 hI3 hle3 _ => ?_
    have hle13 := hle2.trans hle3
    refine Sim.bindF ((hcv a b (some d) X Y (some dom)).pre (by
      rintro s - rfl
      exact ⟨hx1.mono hI1.wf hle13, hy1.mono hI1.wf hle13, OTR.some (hd.mono hI2.wf hle3)⟩))
      fun r r' s4 hI4 hle4 hr => ?_
    subst hr
    cases r' with
    | false => exact Sim.pure fun _ _ _ => rfl
    | true =>
      dsimp only
      have hle14 := hle13.trans hle4
      refine Sim.bindLF (b := cod) (R := VR) ((sim_piCod hops hk hcb hcod).pre (by
        rintro s - rfl
        exact ⟨hnb.mono hI1.wf hle14, hf.mono hI1.wf hle14, hx1.mono hI1.wf hle14⟩))
        fun t' s5 hI5 hle5 ht' => ?_
      refine Sim.bindF sim_snap fun _ _ s6 hI6 hle6 _ => ?_
      have hle16 := (hle14.trans hle5).trans hle6
      exact (sim_spineT hops hk hcv hwh as bs t' cod As' Bs').pre (by
        rintro s - rfl
        exact ⟨ht'.mono hI5.wf hle6, has1.mono hI1.wf hle16, hbs1.mono hI1.wf hle16⟩)

/-! ## The head's type -/

/-- What `app_rule` needs of the head's type: a value id, or "a λ-type". -/
def HR (s : State) (o : Option Nat) (T : TVal) : Prop :=
  match o with
  | some t => ∃ X, VR s t X ∧ T = .val X
  | none => ∃ ty b inst slots, T = .lamTy ty b inst slots

/-- **The head's type for the spine walk** (`app_rule`): `infer_val_p` at a projection row
(the cheap grade), `infer_val_full` at every other row; `none` for a λ-type (`typed = 0`). -/
def headTy2 (infp2 : Nat → K (T2 × Pend2)) (infio2 : Nat → K Nat) (h : Nat) : K (Option Nat) :=
  K.read (fun s => (rowD s h).kind) >>= fun kd =>
    if kd = 8 then infio2 h >>= fun t => pure (some t)
    else
      infp2 h >>= fun p =>
        match p.1 with
        | .val t => pure (some t)
        | .lamTy n _ =>
          K.read (fun s => nodeRow s n) >>= fun nr =>
            match nr with
            | some (.lam _ _) => pure none
            | _ => K.fail .internal

theorem headTyS_proj {σ : Type} (inf : Val → NM.M σ TVal) (infio : Val → NM.M σ Val) {h : Val}
    (hk : kindV h = 8) : headTyS inf infio h = infio h >>= fun t => pure (.val t) := by
  cases h <;> first | rfl | exact absurd hk (by simp [kindV])

theorem headTyS_other {σ : Type} (inf : Val → NM.M σ TVal) (infio : Val → NM.M σ Val) {h : Val}
    (hk : kindV h ≠ 8) : headTyS inf infio h = inf h := by
  cases h <;> first | rfl | exact absurd rfl hk

/-- **The head's type is L1's `headTyS`.** -/
theorem sim_headTy {infp2 : Nat → K (T2 × Pend2)} {infpS : Val → NM.M St (TVal × Pend)}
    (hinf : InfPSim env tr infp2 infpS) {infio2 : Nat → K Nat} {infioS : Val → NM.M St Val}
    (hio : IoSim env tr infio2 infioS) (h : Nat) (H : Val) :
    Sim env tr (fun s => VR s h H) (headTy2 infp2 infio2 h)
      (headTyS (dropOg infpS) infioS H) HR := by
  unfold headTy2
  refine Sim.readL fun s0 hI0 hh => ?_
  have hkd := VR.kind hI0 hh
  by_cases h8 : (rowD s0 h).kind = 8
  · rw [if_pos h8, headTyS_proj _ _ (hkd.trans h8)]
    refine Sim.bindF ((hio h H).pre (by rintro s - rfl; exact hh)) fun t X s1 hI1 hle1 ht => ?_
    exact Sim.pure fun s _ hs => by subst hs; exact ⟨X, ht, rfl⟩
  · rw [if_neg h8, headTyS_other _ _ (by rw [hkd]; exact h8)]
    unfold dropOg
    refine Sim.bindF ((hinf h H).pre (by rintro s - rfl; exact hh))
      fun p P s1 hI1 hle1 hp => ?_
    obtain ⟨T, og⟩ := p
    obtain ⟨hT, -, -⟩ := hp
    cases T with
    | val t =>
      exact Sim.pure fun s _ hs => by subst hs; exact ⟨absV s t, ⟨hT.1, rfl⟩, hT.2.symm⟩
    | lamTy n f =>
      dsimp only
      refine Sim.readL fun s1' _ hs => ?_
      subst hs
      obtain ⟨⟨hn, hf, -⟩, hTX⟩ := hT
      obtain ⟨e, he⟩ := get_of_lt hn
      have hkids := hI1.wf.nodes.kids n e he
      have hrd : nodeRow s1' n = some e.row := by simp [nodeRow, he]
      rw [hrd]
      cases hrow : e.row with
      | lam dn bn =>
        dsimp only
        refine Sim.pure fun s _ hs => ?_
        subst hs
        have hP : P.1 = .lamTy (absN s.atoms s.nodes dn) (absN s.atoms s.nodes bn)
            (absF s f).inst (absF s f).slots := by
          rw [← hTX]
          show lamTyOf _ _ = _
          rw [absN_eq hkids he, hrow]
          rfl
        exact ⟨_, _, _, _, hP⟩
      | _ => exact Sim.fail

/-! ## `app_rule` -/

/-- **`app_rule`** (`14_cv.pk`): two application rows with the same number of arguments,
`head_ok` of the heads, the head's type, then the arguments against it (`spineT`), or without a
type when the head's type is a λ-type. -/
def appRule2 (ops : AtomOps) (k : Nat) (hd2 : Nat → Nat → K Bool) (hty2 : Nat → K (Option Nat))
    (cv2 : Nat → Nat → Option Nat → K Bool) (wh2 : Nat → K Nat) (a b : Nat) : K Bool :=
  K.read (fun s => ((rowD s a).kind, (rowD s b).kind, headArgs2 s a, headArgs2 s b)) >>= fun q =>
    if q.1 = 7 ∧ q.2.1 = 7 then
      if q.2.2.1.2.length = q.2.2.2.2.length then
        hd2 q.2.2.1.1 q.2.2.2.1 >>= fun ok =>
          match ok with
          | true =>
            hty2 q.2.2.1.1 >>= fun T =>
              match T with
              | some t => spineT2 ops k cv2 wh2 t q.2.2.1.2 q.2.2.2.2
              | none => convArgs2 cv2 q.2.2.1.2 q.2.2.2.2
          | false => pure false
      else pure false
    else pure false

theorem appRuleS_other {σ : Type} (rc : Expr → Frame → NM.M σ Unit) (cv : CvS σ)
    (wh : Val → NM.M σ Val) (inf : Val → NM.M σ TVal) {X Y : Val}
    (h : ¬(kindV X = 7 ∧ kindV Y = 7)) : appRuleS rc cv wh inf X Y = pure false := by
  cases X <;> cases Y <;> first | rfl | exact absurd ⟨rfl, rfl⟩ h

theorem val_app_of_kind {X : Val} (h : kindV X = 7) : X = .app X.headArgs.1 X.headArgs.2 := by
  cases X <;> first | rfl | exact absurd h (by simp [kindV])

/-- **`app_rule` is L1's `appRuleS`**, for every `head_ok`, head type, conversion and reduction
that simulate. -/
theorem sim_appRule {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {k : Nat}
    {cv2 : Nat → Nat → Option Nat → K Bool} {cvS : CvS St} (hcv : TCvSim env tr cv2 cvS)
    {wh2 : Nat → K Nat} {whS : Val → NM.M St Val} (hwh : RedSim env tr wh2 whS)
    {hd2 : Nat → Nat → K Bool} (hhd : CvSim env tr hd2 (headOkS cvS))
    {hty2 : Nat → K (Option Nat)} {infS : Val → NM.M St TVal}
    (hty : ∀ h H, Sim env tr (fun s => VR s h H) (hty2 h) (infS H) HR) :
    CvSim env tr (appRule2 ops k hd2 hty2 cv2 wh2)
      (appRuleS (rcS (Policy.trace tr)) cvS whS infS) := by
  intro a b X Y
  unfold appRule2
  refine Sim.readL fun s0 hI0 ⟨ha, hb⟩ => ?_
  dsimp only
  have hka := VR.kind hI0 ha
  have hkb := VR.kind hI0 hb
  by_cases h7 : (rowD s0 a).kind = 7 ∧ (rowD s0 b).kind = 7
  case neg =>
    rw [if_neg h7, appRuleS_other _ _ _ _ (by rw [hka, hkb]; exact h7)]
    exact Sim.pure fun _ _ _ => rfl
  rw [if_pos h7]
  obtain ⟨eX, hhX, hasX⟩ := headArgs2_spec hI0 ha
  obtain ⟨eY, hhY, hasY⟩ := headArgs2_spec hI0 hb
  have hX := val_app_of_kind (hka.trans h7.1)
  have hY := val_app_of_kind (hkb.trans h7.2)
  rw [eX] at hX
  rw [eY] at hY
  generalize headArgs2 s0 a = pa at hhX hasX hX
  generalize headArgs2 s0 b = pb at hhY hasY hY
  obtain ⟨h, as⟩ := pa
  obtain ⟨h', bs⟩ := pb
  dsimp only at hhX hasX hX hhY hasY hY ⊢
  subst hX
  subst hY
  unfold appRuleS
  dsimp only
  simp only [List.length_map]
  by_cases hl : as.length = bs.length
  case neg =>
    rw [if_neg hl, if_neg hl]
    exact Sim.pure fun _ _ _ => rfl
  rw [if_pos hl, if_pos hl]
  unfold andThenS
  refine Sim.bindF ((hhd h h' _ _).pre (by rintro s - rfl; exact ⟨⟨hhX, rfl⟩, ⟨hhY, rfl⟩⟩))
    fun ok ok' s1 hI1 hle1 hok => ?_
  subst hok
  cases ok' with
  | false => exact Sim.pure fun _ _ _ => rfl
  | true =>
    dsimp only
    have has : VRs s0 as (as.map (absV s0)) := ⟨hasX, rfl⟩
    have hbs : VRs s0 bs (bs.map (absV s0)) := ⟨hasY, rfl⟩
    refine Sim.bindF ((hty h _).pre (by
      rintro s - rfl; exact VR.mono hI0.wf hle1 ⟨hhX, rfl⟩))
      fun T TX s2 hI2 hle2 hT => ?_
    have hle02 := hle1.trans hle2
    cases T with
    | some t =>
      obtain ⟨Tv, htv, rfl⟩ := hT
      dsimp only
      exact (sim_spineT hops hk hcv hwh as bs t Tv _ _).pre (by
        rintro s - rfl; exact ⟨htv, has.mono hI0.wf hle02, hbs.mono hI0.wf hle02⟩)
    | none =>
      obtain ⟨ty, bd, inst, slots, rfl⟩ := hT
      dsimp only
      exact (sim_convArgs hcv as bs _ _).pre (by
        rintro s - rfl; exact ⟨has.mono hI0.wf hle02, hbs.mono hI0.wf hle02⟩)

end

end NM.L2

#print axioms NM.L2.sim_convArgs
#print axioms NM.L2.sim_spineT
#print axioms NM.L2.sim_headTy
#print axioms NM.L2.sim_appRule
