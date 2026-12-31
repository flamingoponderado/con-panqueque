import ConPanqueque.NM.L2.More

/-!
# NM/L2/Seta: structure η on the flat stores (U6)

`seta_rule` with `seta_with` (`14_cv.pk`) against L1's `setaRuleS` (`NM/S/ConvEta`):

* `setaHead`, `setaHead_spec`: the left side is a constructor applied to exactly its parameters
  and fields (`CKIND`, `CCNP`, `CCNF`).
* `setaTbl`, `setaTbl_spec`: the tests of `seta_with` on the reduced type of the right side: a
  constant head whose row is an inductive with a projection table and `CF_ETA`, the table's
  constructor, the argument count, the number of levels, the level parameters, `lvs_eq`.
* `etaArgs2`, `sim_etaArgs`: the field loop: `intern(V_PROJ, t, b, j)` then `cv`, against
  `convArgsS` on `etaProjVals`.
* `seta2`, **`sim_seta`**: the rule, for every conversion, reduction and cheap inference that
  simulate.
-/

namespace NM.L2
open ConLeche ConLeche.Rules

section
variable {env : Env} {tr : Nat → Option Snap} {σ : Type}

/-! ## The L1 text in pieces -/

/-- L1's `setaRuleS` after the reduction of the right side's type. -/
def setaTailS (env : Env) (cv : CvS σ) (c : Name) (us : List Level) (cvc : ConstantVal)
    (as : List Val) (b wtb : Val) : NM.M σ Bool :=
  match wtb.headArgs with
  | (.const T us', targs) =>
    match env.find? T, env.findTable? T with
    | some (.indInfo cvT caps), some tbl =>
      if caps.eta = true ∧ tbl.ctor = c ∧ targs.length = tbl.numParams ∧
          us'.length = cvT.levelParams.length ∧
          cvc.levelParams = cvT.levelParams ∧ Level.isEquivList us us' = true then
        andThenS (convArgsS cv (as.take tbl.numParams) targs)
          (convArgsS cv (as.drop tbl.numParams) (etaProjVals T b tbl.numFields))
      else pure false
    | _, _ => pure false
  | _ => pure false

theorem setaRuleS_eq {cv : CvS σ} {wh inf : Val → NM.M σ Val} {a b : Val} {c : Name}
    {us : List Level} {as : List Val} (h1 : a.headArgs = (.const c us, as))
    {cvc : ConstantVal} {cnP cnF : Nat} {ind : Name}
    (h2 : env.find? c = some (.ctorInfo cvc cnP cnF ind)) (h3 : as.length = cnP + cnF) :
    setaRuleS env cv wh inf a b =
      if b.isLam = true then pure false
      else inf b >>= fun tb =>
        if tb.neverPi = false then pure false
        else wh tb >>= fun wtb => setaTailS env cv c us cvc as b wtb := by
  unfold setaRuleS
  rw [h1]
  simp only [h2, ite_eq_left h3]
  rfl

theorem setaRuleS_head {cv : CvS σ} {wh inf : Val → NM.M σ Val} {a b : Val}
    (h : kindV a.headArgs.1 ≠ 3) : setaRuleS env cv wh inf a b = pure false := by
  unfold setaRuleS
  generalize a.headArgs = p at h
  obtain ⟨H, as⟩ := p
  cases H <;> first | rfl | exact absurd rfl h

theorem etaProjVals_eq (T : Name) (Y : Val) (n : Nat) :
    etaProjVals T Y n = (List.range' 0 n).map fun i => Val.proj T i Y := by
  rw [etaProjVals, List.range_eq_range']

/-! ## The constructor side -/

/-- **The left side of `seta_rule`**: a constructor constant applied to exactly `CCNP + CCNF`
arguments: the constant id, its level list, the arguments. -/
def setaHead (s : State) (a : Nat) : Option (Nat × Nat × List Nat) :=
  match rowD s (headArgs2 s a).1 with
  | .const c ls =>
    if (s.ct c).kind = 5 ∧ (headArgs2 s a).2.length = (s.ct c).cnp + (s.ct c).cnf then
      some (c, ls, (headArgs2 s a).2)
    else none
  | _ => none

theorem setaHead_spec {s : State} (hI : Inv s) (hct : CtOK env s) {a : Nat} {X : Val}
    (ha : VR s a X) :
    (∃ c ls as cvc cnP cnF ind, setaHead s a = some (c, ls, as) ∧
        X.headArgs = (.const (s.atoms.name c) (s.atoms.lvls ls), as.map (absV s)) ∧
        env.find? (s.atoms.name c) = some (.ctorInfo cvc cnP cnF ind) ∧
        as.length = cnP + cnF ∧ ls < s.atoms.nls ∧ ∀ x ∈ as, VOK s x) ∨
      (setaHead s a = none ∧ ∀ (cv : CvS St) (wh inf : Val → NM.M St Val) (Y : Val),
        setaRuleS env cv wh inf X Y = pure false) := by
  obtain ⟨eX, hh, has⟩ := headArgs2_spec hI ha
  obtain ⟨r, hr⟩ := get_of_lt hh.2
  have hkd := kind_abs hI.wf hr
  unfold setaHead
  rw [rowD_of hr]
  by_cases h3 : r.kind = 3
  case neg =>
    refine .inr ⟨by cases r <;> first | rfl | exact absurd rfl h3, fun cv wh inf Y => ?_⟩
    exact setaRuleS_head (by rw [eX, hkd]; exact h3)
  obtain ⟨c, ls, rfl⟩ := row_const_of_kind h3
  rw [absV_const hI.wf hr] at eX
  have hls : ls < s.atoms.nls := hI.wf.rows _ _ hr
  have hkind := hct.kind c
  dsimp only
  cases hf : env.find? (s.atoms.name c) with
  | none =>
    rw [hf] at hkind
    refine .inr ⟨by simp [hkind, kindOf], fun cv wh inf Y => ?_⟩
    unfold setaRuleS; rw [eX]; simp only [hf]
  | some ci =>
    rw [hf] at hkind
    cases ci with
    | ctorInfo cvc np nf ind =>
      obtain ⟨hnp, hnf, -⟩ := hct.ctor c cvc np nf ind hf
      by_cases hl : (headArgs2 s a).2.length = np + nf
      · refine .inl ⟨c, ls, _, cvc, np, nf, ind, ?_, eX, hf, hl, hls, has⟩
        rw [ite_eq_left ⟨by rw [hkind]; rfl, by rw [hnp, hnf]; exact hl⟩]
      · refine .inr ⟨?_, fun cv wh inf Y => ?_⟩
        · rw [ite_eq_right fun h => hl (by rw [← hnp, ← hnf]; exact h.2)]
        · unfold setaRuleS; rw [eX]
          simp only [hf, List.length_map, ite_eq_right hl]
    | axiomInfo _ =>
      refine .inr ⟨by simp [hkind, kindOf], fun cv wh inf Y => ?_⟩
      unfold setaRuleS; rw [eX]; simp only [hf]
    | defnInfo _ _ _ =>
      refine .inr ⟨by simp [hkind, kindOf], fun cv wh inf Y => ?_⟩
      unfold setaRuleS; rw [eX]; simp only [hf]
    | thmInfo _ =>
      refine .inr ⟨by simp [hkind, kindOf], fun cv wh inf Y => ?_⟩
      unfold setaRuleS; rw [eX]; simp only [hf]
    | indInfo _ _ =>
      refine .inr ⟨by simp [hkind, kindOf], fun cv wh inf Y => ?_⟩
      unfold setaRuleS; rw [eX]; simp only [hf]
    | recInfo _ _ _ _ _ =>
      refine .inr ⟨by simp [hkind, kindOf], fun cv wh inf Y => ?_⟩
      unfold setaRuleS; rw [eX]; simp only [hf]

/-! ## The type side -/

/-- **The tests of `seta_with`** on the reduced type `w` of the right side, for the constructor
`c` at the level list `ls`: the inductive's id, its parameter and field counts, the type's
arguments. -/
def setaTbl (cmp : LvlCmp) (s : State) (c ls w : Nat) : Option (Nat × Nat × Nat × List Nat) :=
  match rowD s (headArgs2 s w).1 with
  | .const T ls' =>
    match (s.ct T).tbl with
    | some (tc, np, nf, _) =>
      if (s.ct T).kind = 4 ∧ (s.ct T).eta = true ∧ tc = c ∧ (headArgs2 s w).2.length = np ∧
          (s.atoms.lvls ls').length = (s.ct T).nlps ∧ (s.ct c).lps = (s.ct T).lps ∧
          cmp.eqs s.atoms ls ls' = true then some (T, np, nf, (headArgs2 s w).2)
      else none
    | none => none
  | _ => none

theorem setaTailS_head {cv : CvS σ} {c : Name} {us : List Level} {cvc : ConstantVal}
    {as : List Val} {b wtb : Val} (h : kindV wtb.headArgs.1 ≠ 3) :
    setaTailS env cv c us cvc as b wtb = pure false := by
  unfold setaTailS
  generalize wtb.headArgs = p at h
  obtain ⟨H, xs⟩ := p
  cases H <;> first | rfl | exact absurd rfl h

/-- **The tests of `seta_with` are L1's**: where they pass, the rest of `setaRuleS` is the two
argument walks. -/
theorem setaTbl_spec {cmp : LvlCmp} (hcmp : cmp.OK) {s : State} (hI : Inv s) (hct : CtOK env s)
    {c ls : Nat} (hls : ls < s.atoms.nls) {cvc : ConstantVal} {cnP cnF : Nat} {ind : Name}
    (hc : env.find? (s.atoms.name c) = some (.ctorInfo cvc cnP cnF ind)) {w : Nat} {W : Val}
    (hw : VR s w W) (cv : CvS St) (As : List Val) (Y : Val) :
    (∃ T np nf targs, setaTbl cmp s c ls w = some (T, np, nf, targs) ∧
        (∀ x ∈ targs, VOK s x) ∧
        setaTailS env cv (s.atoms.name c) (s.atoms.lvls ls) cvc As Y W =
          andThenS (convArgsS cv (As.take np) (targs.map (absV s)))
            (convArgsS cv (As.drop np) (etaProjVals (s.atoms.name T) Y nf))) ∨
      (setaTbl cmp s c ls w = none ∧
        setaTailS env cv (s.atoms.name c) (s.atoms.lvls ls) cvc As Y W = pure false) := by
  obtain ⟨eW, hh, htas⟩ := headArgs2_spec hI hw
  obtain ⟨r, hr⟩ := get_of_lt hh.2
  have hkd := kind_abs hI.wf hr
  unfold setaTbl
  rw [rowD_of hr]
  by_cases h3 : r.kind = 3
  case neg =>
    exact .inr ⟨by cases r <;> first | rfl | exact absurd rfl h3,
      setaTailS_head (by rw [eW, hkd]; exact h3)⟩
  obtain ⟨T, ls', rfl⟩ := row_const_of_kind h3
  rw [absV_const hI.wf hr] at eW
  have hls' : ls' < s.atoms.nls := hI.wf.rows _ _ hr
  have hkind := hct.kind T
  have htbl := hct.tbl T
  have hclps := hct.clps c cvc cnP cnF ind hc
  dsimp only
  have hno : ∀ {q : Option (Nat × Nat × Nat × Nat)}, (s.ct T).kind ≠ 4 →
      (match q with
        | some (tc, np, nf, _) =>
          if (s.ct T).kind = 4 ∧ (s.ct T).eta = true ∧ tc = c ∧
              (headArgs2 s w).2.length = np ∧ (s.atoms.lvls ls').length = (s.ct T).nlps ∧
              (s.ct c).lps = (s.ct T).lps ∧ cmp.eqs s.atoms ls ls' = true then
            some (T, np, nf, (headArgs2 s w).2)
          else none
        | none => none) = none := by
    intro q h4
    cases q with
    | none => rfl
    | some x => obtain ⟨tc, np, nf, nl⟩ := x; exact ite_eq_right fun h => h4 h.1
  cases hf : env.find? (s.atoms.name T) with
  | none =>
    rw [hf] at hkind
    refine .inr ⟨hno (by rw [hkind]; simp [kindOf]), ?_⟩
    unfold setaTailS; rw [eW]; simp only [hf]
  | some ci =>
    rw [hf] at hkind
    cases ci with
    | indInfo cvT caps =>
      obtain ⟨hlps, hnlps, heta⟩ := hct.ind T cvT caps hf
      cases hq : (s.ct T).tbl with
      | none =>
        rw [hq] at htbl
        refine .inr ⟨rfl, ?_⟩
        unfold setaTailS; rw [eW]
        cases hft : env.findTable? (s.atoms.name T) with
        | none => simp only [hf, hft]
        | some t => rw [hft] at htbl; exact htbl.elim
      | some x =>
        obtain ⟨tc, np, nf, nl⟩ := x
        rw [hq] at htbl
        cases hft : env.findTable? (s.atoms.name T) with
        | none => rw [hft] at htbl; exact htbl.elim
        | some t =>
          rw [hft] at htbl
          obtain ⟨htc, rfl, rfl, -⟩ := htbl
          have hcond : ((s.ct T).kind = 4 ∧ (s.ct T).eta = true ∧ tc = c ∧
              (headArgs2 s w).2.length = t.numParams ∧
              (s.atoms.lvls ls').length = (s.ct T).nlps ∧ (s.ct c).lps = (s.ct T).lps ∧
              cmp.eqs s.atoms ls ls' = true) ↔
            (caps.eta = true ∧ t.ctor = s.atoms.name c ∧
              ((headArgs2 s w).2.map (absV s)).length = t.numParams ∧
              (s.atoms.lvls ls').length = cvT.levelParams.length ∧
              cvc.levelParams = cvT.levelParams ∧
              Level.isEquivList (s.atoms.lvls ls) (s.atoms.lvls ls') = true) := by
            rw [hcmp.eqs _ _ _ hls hls', heta, hnlps, hclps, hlps, List.length_map, ← htc]
            constructor
            · rintro ⟨-, h1, h2, h3, h4, h5, h6⟩
              exact ⟨h1, by rw [h2], h3, h4, h5, h6⟩
            · rintro ⟨h1, h2, h3, h4, h5, h6⟩
              exact ⟨by rw [hkind]; rfl, h1, hI.inj.name _ _ h2, h3, h4, h5, h6⟩
          by_cases hc' : (s.ct T).kind = 4 ∧ (s.ct T).eta = true ∧ tc = c ∧
              (headArgs2 s w).2.length = t.numParams ∧
              (s.atoms.lvls ls').length = (s.ct T).nlps ∧ (s.ct c).lps = (s.ct T).lps ∧
              cmp.eqs s.atoms ls ls' = true
          · refine .inl ⟨T, t.numParams, t.numFields, _, ite_eq_left hc', htas, ?_⟩
            unfold setaTailS; rw [eW]
            simp only [hf, hft, ite_eq_left (hcond.mp hc')]
          · refine .inr ⟨ite_eq_right hc', ?_⟩
            unfold setaTailS; rw [eW]
            simp only [hf, hft, ite_eq_right (mt hcond.mpr hc')]
    | axiomInfo _ =>
      refine .inr ⟨hno (by rw [hkind]; simp [kindOf]), ?_⟩
      unfold setaTailS; rw [eW]; simp only [hf]
    | defnInfo _ _ _ =>
      refine .inr ⟨hno (by rw [hkind]; simp [kindOf]), ?_⟩
      unfold setaTailS; rw [eW]; simp only [hf]
    | thmInfo _ =>
      refine .inr ⟨hno (by rw [hkind]; simp [kindOf]), ?_⟩
      unfold setaTailS; rw [eW]; simp only [hf]
    | ctorInfo _ _ _ _ =>
      refine .inr ⟨hno (by rw [hkind]; simp [kindOf]), ?_⟩
      unfold setaTailS; rw [eW]; simp only [hf]
    | recInfo _ _ _ _ _ =>
      refine .inr ⟨hno (by rw [hkind]; simp [kindOf]), ?_⟩
      unfold setaTailS; rw [eW]; simp only [hf]

/-! ## The field loop -/

/-- `intern(V_PROJ, t, b, j)`. -/
theorem sim_internProj {T j b : Nat} {N : Name} {Y : Val} :
    Sim env tr (fun s => s.atoms.name T = N ∧ VR s b Y) (K.lift (internV (.proj T j b)))
      (Pure.pure (Val.proj N j Y) : NM.M St Val) VR := by
  refine Sim.lift fun s v s' hI hp hm => ?_
  obtain ⟨hle, hwf, hv0, hv, habs⟩ := internV_abs hI.wf (r := .proj T j b) hp.2.1
    (fun hh => nomatch hh) hm
  have hc := internV_c hm
  exact ⟨hle, hwf, hI.cok.mono hI.wf hle hc, internV_atoms hm ▸ hI.inj, by rw [hc], by rw [hc],
    hI.cov.plain hI.wf hle (internV_plain rfl hm), ⟨hv0, hv⟩, by
      rw [habs]; simp only [absRow]; rw [hp.1, hp.2.2]⟩

/-- **The field loop of `seta_with`**: field `j` of the left side against the projection
`intern(V_PROJ, t, b, j)` of the right side, for `n` fields from `j` on. -/
def etaArgs2 (cv2 : Nat → Nat → Option Nat → K Bool) (T b : Nat) :
    Nat → Nat → List Nat → K Bool
  | _, 0, [] => pure true
  | j, n + 1, a :: as =>
    K.lift (internV (.proj T j b)) >>= fun pj =>
      cv2 a pj none >>= fun r =>
        match r with
        | true => etaArgs2 cv2 T b (j + 1) n as
        | false => pure false
  | _, _, _ => pure false

theorem sim_etaArgs {cv2 : Nat → Nat → Option Nat → K Bool} {cvS : CvS St}
    (hcv : TCvSim env tr cv2 cvS) {T b : Nat} {N : Name} {Y : Val} :
    ∀ (n j : Nat) (as : List Nat) (As : List Val),
      Sim env tr (fun s => VRs s as As ∧ s.atoms.name T = N ∧ VR s b Y)
        (etaArgs2 cv2 T b j n as)
        (convArgsS cvS As ((List.range' j n).map fun i => Val.proj N i Y)) BR
  | 0, j, [], As => by
    refine Sim.fix fun s0 hI0 ⟨ha, _, _⟩ => ?_
    obtain rfl := ha.nil
    rw [etaArgs2]
    simp only [List.range'_zero, List.map_nil, convArgsS]
    exact Sim.pure fun _ _ _ => rfl
  | 0, j, a :: as, As => by
    refine Sim.fix fun s0 hI0 ⟨ha, _, _⟩ => ?_
    obtain ⟨X, As', rfl, -, -⟩ := ha.cons
    simp only [etaArgs2, List.range'_zero, List.map_nil, convArgsS]
    exact Sim.pure fun _ _ _ => rfl
  | n + 1, j, [], As => by
    refine Sim.fix fun s0 hI0 ⟨ha, _, _⟩ => ?_
    obtain rfl := ha.nil
    simp only [etaArgs2, List.range'_succ, List.map_cons, convArgsS]
    exact Sim.pure fun _ _ _ => rfl
  | n + 1, j, a :: as, As => by
    refine Sim.fix fun s0 hI0 ⟨ha, hT, hb⟩ => ?_
    obtain ⟨X, As', rfl, hx, has⟩ := ha.cons
    rw [etaArgs2]
    simp only [List.range'_succ, List.map_cons, convArgsS]
    unfold andThenS
    refine Sim.bindLF (b := Val.proj N j Y) (R := VR) (sim_internProj.pre (by
      rintro s - rfl; exact ⟨hT, hb⟩)) fun pj s1 hI1 hle1 hpj => ?_
    refine Sim.bindF ((hcv a pj none X _ none).pre (by
      rintro s - rfl; exact ⟨hx.mono hI0.wf hle1, hpj, OTR.none⟩)) fun r r' s2 hI2 hle2 hr => ?_
    subst hr
    have hle := hle1.trans hle2
    cases r' with
    | false => exact Sim.pure fun _ _ _ => rfl
    | true =>
      exact (sim_etaArgs hcv n (j + 1) as As').pre (by
        rintro s - rfl
        exact ⟨has.mono hI0.wf hle, by rw [hle.atoms.name]; exact hT, hb.mono hI0.wf hle⟩)

/-! ## The rule -/

theorem VRs.take {s : State} {as : List Nat} {As : List Val} (h : VRs s as As) (n : Nat) :
    VRs s (as.take n) (As.take n) :=
  ⟨fun v hv => h.1 v (List.mem_of_mem_take hv), by rw [← h.2, List.map_take]⟩

theorem VRs.drop {s : State} {as : List Nat} {As : List Val} (h : VRs s as As) (n : Nat) :
    VRs s (as.drop n) (As.drop n) :=
  ⟨fun v hv => h.1 v (List.mem_of_mem_drop hv), by rw [← h.2, List.map_drop]⟩

/-- **`seta_rule`** (`14_cv.pk`): the left side is a fully applied constructor, the right side
is not a λ-closure; its cheap type, unless a `∀`, is reduced, and must be the structure of the
constructor with structure η at equivalent levels (`seta_with`); then the parameters are
compared with the type's arguments and field `j` with the projection `j` of the right side. -/
def seta2 (cmp : LvlCmp) (cv2 : Nat → Nat → Option Nat → K Bool) (wh2 infio2 : Nat → K Nat)
    (a b : Nat) : K Bool :=
  K.read (fun s => (setaHead s a, (rowD s b).kind)) >>= fun q =>
    match q.1 with
    | none => pure false
    | some (c, ls, as) =>
      if q.2 = 5 then pure false
      else
        infio2 b >>= fun tb =>
          K.read (fun s => (rowD s tb).kind) >>= fun kt =>
            if kt = 6 then pure false
            else
              wh2 tb >>= fun wtb =>
                K.read (fun s => setaTbl cmp s c ls wtb) >>= fun r =>
                  match r with
                  | none => pure false
                  | some (T, np, nf, targs) =>
                    andThen2 (convArgs2 cv2 (as.take np) targs)
                      (etaArgs2 cv2 T b 0 nf (as.drop np))

/-- **`seta_rule` is L1's `setaRuleS`**, for every conversion, reduction and cheap inference
that simulate. -/
theorem sim_seta {cmp : LvlCmp} (hcmp : cmp.OK) {cv2 : Nat → Nat → Option Nat → K Bool}
    {cvS : CvS St} (hcv : TCvSim env tr cv2 cvS) {wh2 : Nat → K Nat} {whS : Val → NM.M St Val}
    (hwh : RedSim env tr wh2 whS) {infio2 : Nat → K Nat} {infS : Val → NM.M St Val}
    (hinf : IoSim env tr infio2 infS) :
    CvSim env tr (seta2 cmp cv2 wh2 infio2) (setaRuleS env cvS whS infS) := by
  intro a b X Y
  unfold seta2
  refine Sim.readLT fun s0 hI0 ⟨ha, hb⟩ hct0 _ => ?_
  rcases setaHead_spec hI0 hct0 ha with
    ⟨c, ls, as, cvc, cnP, cnF, ind, hq, eX, hf, hlen, hls, has⟩ | ⟨hq, hno⟩
  case inr =>
    rw [hq, hno]
    exact Sim.pure fun _ _ _ => rfl
  rw [hq, setaRuleS_eq eX hf (by rw [List.length_map]; exact hlen), isLam_kind, VR.kind hI0 hb]
  dsimp only
  by_cases h5 : (rowD s0 b).kind = 5
  · rw [ite_eq_left h5, ite_eq_left (by simpa using h5)]
    exact Sim.pure fun _ _ _ => rfl
  rw [ite_eq_right h5, ite_eq_right (by simpa using h5)]
  refine Sim.bindF ((hinf b Y).pre (by rintro s - rfl; exact hb)) fun tb TB s1 hI1 hle1 htb => ?_
  refine Sim.readL fun s1' _ hs => ?_
  subst hs
  rw [VR.neverPi hI1 htb]
  by_cases h6 : (rowD s1' tb).kind = 6
  · rw [ite_eq_left h6, ite_eq_left (by simp [h6])]
    exact Sim.pure fun _ _ _ => rfl
  rw [ite_eq_right h6, ite_eq_right (by simp [h6])]
  refine Sim.bindF ((hwh tb TB).pre (by rintro s - rfl; exact htb)) fun wtb W s2 hI2 hle2 hw => ?_
  have hle := hle1.trans hle2
  have hAs : VRs s2 as (as.map (absV s0)) := VRs.mono hI0.wf hle ⟨has, rfl⟩
  have hb2 := hb.mono hI0.wf hle
  refine Sim.readLT fun s2' hI2' hs hct2 _ => ?_
  subst hs
  have hf2 : env.find? (s2'.atoms.name c) = some (.ctorInfo cvc cnP cnF ind) := by
    rw [hle.atoms.name]; exact hf
  have hls2 : ls < s2'.atoms.nls := Nat.lt_of_lt_of_le hls hle.atoms.nls
  have e1 : s0.atoms.name c = s2'.atoms.name c := by rw [hle.atoms.name]
  have e2 : s0.atoms.lvls ls = s2'.atoms.lvls ls := (hle.atoms.lvls ls hls).symm
  rw [e1, e2]
  rcases setaTbl_spec hcmp hI2' hct2 hls2 hf2 hw cvS (as.map (absV s0)) Y with
    ⟨T, np, nf, targs, hr, htas, hS⟩ | ⟨hr, hS⟩
  case inr =>
    rw [hr, hS]
    exact Sim.pure fun _ _ _ => rfl
  rw [hr, hS, etaProjVals_eq]
  dsimp only
  have hm : Mono fun s => VRs s as (as.map (absV s0)) ∧ VRs s targs (targs.map (absV s2')) ∧
      s.atoms.name T = s2'.atoms.name T ∧ VR s b Y := fun s s' hI hle' hp =>
    ⟨hp.1.mono hI.wf hle', hp.2.1.mono hI.wf hle', by rw [hle'.atoms.name]; exact hp.2.2.1,
      hp.2.2.2.mono hI.wf hle'⟩
  refine (sim_andThen hm
    ((sim_convArgs hcv (as.take np) targs _ _).pre fun s _ hp => ⟨hp.1.take np, hp.2.1⟩)
    ((sim_etaArgs hcv nf 0 (as.drop np) _).pre fun s _ hp =>
      ⟨hp.1.drop np, hp.2.2.1, hp.2.2.2⟩)).pre ?_
  · rintro s - rfl
    exact ⟨hAs, ⟨htas, rfl⟩, rfl, hb2⟩

end

end NM.L2

#print axioms NM.L2.setaTbl_spec
#print axioms NM.L2.sim_seta
