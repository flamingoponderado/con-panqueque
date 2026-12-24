import ConPanqueque.NM.L2.Iota
import ConPanqueque.NM.L2.LitList
import ConPanqueque.NM.L2.Guard

/-!
# NM/L2/Prep: the preparation of the major premise (U4e-6)

`prepare_major` of `12_red.pk` (`:545-554` at nm-pancake 2e2d75e) with `peek_ctor`,
`is_ctor_app`, `is_nat_succ_app`, `major_to_ctor` (the K rule and the structure η rescue) and
`lit_to_ctor`, against L1's `prepareMajorS` (`NM/S/WhnfSteps`, `NM/S/Rescue`).
-/

namespace NM.L2
open ConLeche ConLeche.Rules

section
variable {env : Env} {tr : Nat → Option Snap} {σ : Type}

/-! ## Readers -/

theorem isCtorName_eq (N : Name) : isCtorName env N = decide (kindOf (env.find? N) = 5) := by
  unfold isCtorName
  cases env.find? N with
  | none => rfl
  | some ci => cases ci <;> rfl

/-- **The test of `peek_ctor`** (`:436-443`): a thunk whose node, under its applications, is a
constructor constant. -/
def peekTest (s : State) (v : Nat) : Bool :=
  match rowD s v with
  | .thunk n _ =>
    match nodeRow s (stripApp s s.nodes.size n 0).1 with
    | some (.const c _) => decide ((s.ct c).kind = 5)
    | _ => false
  | _ => false

theorem peekCtorS_eq {s : State} (hI : Inv s) (hct : CtOK env s) {v : Nat} {X : Val}
    (hv : VR s v X) (wc : Val → NM.M σ Val) :
    peekCtorS env wc X = bif peekTest s v then wc X else pure X := by
  obtain ⟨r, hr⟩ := get_of_lt hv.1.2
  have hkd : kindV X = r.kind := by rw [← hv.2]; exact kind_abs hI.wf hr
  unfold peekTest
  rw [rowD_of hr]
  by_cases h9 : r.kind = 9
  case neg =>
    have h1 : peekCtorS env wc X = pure X := by
      cases X <;> first | rfl | exact absurd hkd.symm h9
    rw [h1]
    cases r <;> first | rfl | exact absurd rfl h9
  obtain ⟨n, f, rfl⟩ : ∃ n f, r = .thunk n f := by
    cases r <;> first | exact ⟨_, _, rfl⟩ | exact absurd h9 (by simp [VRec.kind])
  obtain ⟨fr, hnr, hf, hA⟩ := thunk_view (hI.wf.rows v _ hr)
  have hX : X = .thunk (absN s.atoms s.nodes n) (s.atoms.inst fr.inst)
      (fr.slots.map (absV s)) := by rw [← hv.2, hI.wf.absV_eq hr, hA]
  obtain ⟨-, hh⟩ := stripApp_spec hI.wf s.nodes.size n 0 _ hnr.1 hnr
  obtain ⟨r', hrd, -, -, hE⟩ := node_view hI.wf hh
  subst hX
  unfold peekCtorS
  dsimp only
  rw [hrd, hE]
  cases r' <;> simp only [absNRow]
  case const c ls =>
    rw [isCtorName_eq, ← hct.kind c]
    cases decide ((s.ct c).kind = 5) <;> rfl
  all_goals rfl

/-- **`is_ctor_app`** (`:444-449`). -/
def isCtorApp2 (s : State) (v : Nat) : Bool :=
  match rowD s (headArgs2 s v).1 with
  | .const c _ => decide ((s.ct c).kind = 5)
  | _ => false

theorem isCtorApp2_spec {s : State} (hI : Inv s) (hct : CtOK env s) {v : Nat} {X : Val}
    (hv : VR s v X) : X.isCtorApp env = isCtorApp2 s v := by
  obtain ⟨eX, hh, -⟩ := headArgs2_spec hI hv
  obtain ⟨r, hr⟩ := get_of_lt hh.2
  have hkd := kind_abs hI.wf hr
  unfold isCtorApp2 Val.isCtorApp
  rw [rowD_of hr, eX]
  dsimp only
  by_cases h3 : r.kind = 3
  case neg =>
    generalize absV s (headArgs2 s v).1 = H at hkd
    cases r <;> first
      | exact absurd rfl h3
      | (cases H <;> first | rfl | exact absurd hkd.symm h3)
  obtain ⟨c, ls, rfl⟩ := row_const_of_kind h3
  rw [absV_const hI.wf hr]
  dsimp only
  rw [isCtorName_eq, ← hct.kind c]

/-- **`is_nat_succ_app`** (`:450-456`): one argument, the head the constant `Nat.succ` at the
empty level list. -/
def isNatSucc2 (s : State) (v : Nat) : Bool :=
  decide ((rowD s v).kind = 7) && decide ((headArgs2 s v).2.length = 1) &&
    match rowD s (headArgs2 s v).1 with
    | .const c ls => decide (s.atoms.name c = natSuccName) && (s.atoms.lvls ls).isEmpty
    | _ => false

theorem isNatSucc_eq (X : Val) :
    X.isNatSucc = (decide (kindV X = 7) && decide (X.headArgs.2.length = 1) &&
      match X.headArgs.1 with
      | .const c us => decide (c = natSuccName) && us.isEmpty
      | _ => false) := by
  cases X with
  | app h args =>
    cases args with
    | nil => cases h <;> simp [Val.isNatSucc, Val.headArgs, kindV]
    | cons a as =>
      cases as with
      | cons b bs => cases h <;> simp [Val.isNatSucc, Val.headArgs, kindV]
      | nil =>
        cases h with
        | const c us => cases us <;> simp [Val.isNatSucc, Val.headArgs, kindV]
        | _ => simp [Val.isNatSucc, Val.headArgs, kindV]
  | _ => rfl

theorem isNatSucc2_spec {s : State} (hI : Inv s) {v : Nat} {X : Val} (hv : VR s v X) :
    X.isNatSucc = isNatSucc2 s v := by
  obtain ⟨eX, hh, -⟩ := headArgs2_spec hI hv
  obtain ⟨r, hr⟩ := get_of_lt hh.2
  obtain ⟨rv, hrv⟩ := get_of_lt hv.1.2
  have hkd := kind_abs hI.wf hr
  have hkv : kindV X = rv.kind := by rw [← hv.2]; exact kind_abs hI.wf hrv
  rw [isNatSucc_eq]
  unfold isNatSucc2
  rw [rowD_of hr, rowD_of hrv, eX, hkv]
  dsimp only
  rw [List.length_map]
  congr 1
  by_cases h3 : r.kind = 3
  case neg =>
    generalize absV s (headArgs2 s v).1 = H at hkd
    cases r <;> first
      | exact absurd rfl h3
      | (cases H <;> first | rfl | exact absurd hkd.symm h3)
  obtain ⟨c, ls, rfl⟩ := row_const_of_kind h3
  rw [absV_const hI.wf hr]

/-! ## Builders -/

/-- A builder of plain rows against a pure L1 value. -/
theorem Sim.grow {α β : Type} {pre : State → Prop} {m : M α} {b : β}
    {R : State → α → β → Prop}
    (h : ∀ s a s', Inv s → pre s → m s = .ok (a, s') → Grow s s' ∧ R s' a b) :
    Sim env tr pre (K.lift m) (Pure.pure b : NM.M St β) R :=
  Sim.lift fun s a s' hI hp hm =>
    have ⟨g, hr⟩ := h s a s' hI hp hm
    ⟨g.le, g.wf, g.cok, g.inj hI.inj, by rw [g.c], by rw [g.c],
      hI.cov.plain hI.wf g.le g.plain, hr⟩

theorem projG {s s' : State} {T j b v : Nat} (hwf : s.WF) (hc : s.COK) (hb : VOK s b)
    (h : internV (.proj T j b) s = .ok (v, s')) :
    Grow s s' ∧ VOK s' v ∧ absV s' v = .proj (s.atoms.name T) j (absV s b) := by
  obtain ⟨hle, hwf', hv0, hv, habs⟩ := internV_abs hwf (r := .proj T j b) hb
    (fun hh => nomatch hh) h
  have hcc := internV_c h
  exact ⟨⟨hle, hwf', hc.mono hwf hle hcc, fun hi => internV_atoms h ▸ hi, hcc,
    internV_plain rfl h⟩, ⟨hv0, hv⟩, by rw [habs]; rfl⟩

/-- `mk_const(c, ls)`, then `apply_all` where there are arguments (`:491-493`, `:515-517`). -/
def fabM (c ls : Nat) (args : List Nat) : M Nat := fun s => do
  let (h, s1) ← internV (.const c ls) s
  mkApp2 h args s1

theorem fabG {s s' : State} {c ls v : Nat} {args : List Nat} (hwf : s.WF) (hc : s.COK)
    (hls : ls < s.atoms.nls) (ha : ∀ x ∈ args, VOK s x) (h : fabM c ls args s = .ok (v, s')) :
    Grow s s' ∧ VOK s' v ∧
      absV s' v = NM.mkApp (.const (s.atoms.name c) (s.atoms.lvls ls)) (args.map (absV s)) := by
  unfold fabM at h
  cases h1 : internV (.const c ls) s with
  | error e => rw [h1] at h; exact nomatch h
  | ok p =>
    obtain ⟨hd, s1⟩ := p
    rw [h1] at h
    obtain ⟨g1, hv1, ha1⟩ := constG hwf hc hls h1
    obtain ⟨g2, hv2, ha2⟩ := appG g1.wf g1.cok hv1 (fun x hx => (ha x hx).mono g1.le) h
    refine ⟨g1.trans g2, hv2, ?_⟩
    rw [ha2, ha1, List.map_congr_left fun x hx => absV_le' hwf g1.le (ha x hx).2]

/-! ## The K rule (`major_to_ctor`, `:482-500`) -/

/-- L1's `rescueKS` from the fabricated constructor application on. -/
def kBodyS (O : OracleS σ) (major tmaj fab : Val) : NM.M σ Val :=
  O.inferIO fab >>= fun tf =>
    O.conv tmaj tf >>= fun b =>
      match b with
      | false => pure major
      | true =>
        O.isProof major >>= fun p =>
          match p with
          | false => pure major
          | true => pure fab

/-- L1's `rescueKS` at the reduced type of the major. -/
def rescueKTailS (O : OracleS σ) (major : Val) (ctor : Name) (cvj : ConstantVal) (cnP : Nat)
    (T : Name) (tmaj : Val) : NM.M σ Val :=
  match tmaj.headArgs with
  | (.const T' ust, targs) =>
    if T' = T ∧ cvj.levelParams.length = ust.length ∧ cnP ≤ targs.length then
      kBodyS O major tmaj (NM.mkApp (.const ctor ust) (targs.take cnP))
    else pure major
  | _ => pure major

theorem rescueKS_eq (O : OracleS σ) (wh : Val → NM.M σ Val) (major : Val) (ctor : Name)
    (cvj : ConstantVal) (cnP : Nat) (T : Name) :
    rescueKS O wh major ctor cvj cnP T =
      O.inferIO major >>= fun tm =>
        wh tm >>= fun tmaj => rescueKTailS O major ctor cvj cnP T tmaj := rfl

theorem rescueKTailS_head {O : OracleS σ} {major : Val} {ctor : Name} {cvj : ConstantVal}
    {cnP : Nat} {T : Name} {W : Val} (h : kindV W.headArgs.1 ≠ 3) :
    rescueKTailS O major ctor cvj cnP T W = pure major := by
  unfold rescueKTailS
  generalize W.headArgs = p at h
  obtain ⟨H, xs⟩ := p
  cases H <;> first | rfl | exact absurd rfl h

/-- **The tests of the K rule on the major's reduced type** (`:486-491`): the head is the
family, the level count is the constructor's, there are at least the parameters.  The level
list and the parameters. -/
def kHead (s : State) (ctor t tmaj : Nat) : Option (Nat × List Nat) :=
  match rowD s (headArgs2 s tmaj).1 with
  | .const h lsh =>
    if s.atoms.name h = s.atoms.name t ∧ (s.ct ctor).nlps = (s.atoms.lvls lsh).length ∧
        (s.ct ctor).cnp ≤ (headArgs2 s tmaj).2.length then
      some (lsh, (headArgs2 s tmaj).2.take (s.ct ctor).cnp)
    else none
  | _ => none

theorem kHead_spec {s : State} (hI : Inv s) {ctor t tmaj : Nat} {C T : Name}
    {cvj : ConstantVal} {cnP : Nat} (hnl : (s.ct ctor).nlps = cvj.levelParams.length)
    (hcnp : (s.ct ctor).cnp = cnP) (hT : s.atoms.name t = T) {W : Val} (hw : VR s tmaj W)
    (O : OracleS σ) (major : Val) :
    (∃ lsh targs, kHead s ctor t tmaj = some (lsh, targs) ∧ lsh < s.atoms.nls ∧
        (∀ x ∈ targs, VOK s x) ∧
        rescueKTailS O major C cvj cnP T W =
          kBodyS O major W (NM.mkApp (.const C (s.atoms.lvls lsh)) (targs.map (absV s)))) ∨
      (kHead s ctor t tmaj = none ∧ rescueKTailS O major C cvj cnP T W = pure major) := by
  obtain ⟨eX, hh, has⟩ := headArgs2_spec hI hw
  obtain ⟨r, hr⟩ := get_of_lt hh.2
  have hkd := kind_abs hI.wf hr
  unfold kHead
  rw [rowD_of hr]
  by_cases h3 : r.kind = 3
  case neg =>
    exact .inr ⟨by cases r <;> first | rfl | exact absurd rfl h3,
      rescueKTailS_head (by rw [eX, hkd]; exact h3)⟩
  obtain ⟨h, lsh, rfl⟩ := row_const_of_kind h3
  rw [absV_const hI.wf hr] at eX
  have hls : lsh < s.atoms.nls := hI.wf.rows _ _ hr
  dsimp only
  rw [hT, hnl, hcnp]
  unfold rescueKTailS
  rw [eX]
  dsimp only
  rw [List.length_map]
  by_cases hc : s.atoms.name h = T ∧ cvj.levelParams.length = (s.atoms.lvls lsh).length ∧
      cnP ≤ (headArgs2 s tmaj).2.length
  · refine .inl ⟨lsh, _, ite_pos' hc _ _, hls, fun x hx => has x (List.mem_of_mem_take hx), ?_⟩
    rw [ite_pos' hc, List.map_take]
  · exact .inr ⟨ite_neg' hc _ _, ite_neg' hc _ _⟩

/-- **The K rule** (`:482-500`): the major's type reduced, the tests, the constructor at the
type's levels applied to its parameters, the two types compared, `is_proof` of the major. -/
def rescueK2 (o : Orc6) (wh2 : Nat → K Nat) (major ctor t : Nat) : K Nat :=
  o.inferIO major >>= fun tm =>
    wh2 tm >>= fun tmaj =>
      K.read (fun s => kHead s ctor t tmaj) >>= fun q =>
        match q with
        | none => pure major
        | some (lsh, targs) =>
          K.lift (fabM ctor lsh targs) >>= fun fab =>
            o.inferIO fab >>= fun tf =>
              o.conv tmaj tf >>= fun b =>
                match b with
                | false => pure major
                | true =>
                  o.isProof major >>= fun p =>
                    match p with
                    | false => pure major
                    | true => pure fab

theorem sim_rescueK {o : Orc6} {O : OracleS St} (ho : o.OK env tr O) {wh2 : Nat → K Nat}
    {whS : Val → NM.M St Val} (hwh : RedSim env tr wh2 whS) (major ctor t : Nat) (Major : Val)
    (C : Name) (cvj : ConstantVal) (cnP cnF : Nat) (T : Name) :
    Sim env tr (fun s => VR s major Major ∧ s.atoms.name ctor = C ∧
        env.find? C = some (.ctorInfo cvj cnP cnF T) ∧ s.atoms.name t = T)
      (rescueK2 o wh2 major ctor t) (rescueKS O whS Major C cvj cnP T) VR := by
  unfold rescueK2
  rw [rescueKS_eq]
  refine Sim.fix fun s0 hI0 ⟨hmaj, hC, hf, hT⟩ => ?_
  refine Sim.bindF ((ho.inferIO major Major).pre (by rintro s - rfl; exact hmaj))
    fun tm Tm s1 hI1 hle1 htm => ?_
  refine Sim.bindF ((hwh tm Tm).pre (by rintro s - rfl; exact htm))
    fun tmaj Tmaj s2 hI2 hle2 htmaj => ?_
  refine Sim.readL0 fun _ hct2 => ?_
  have hle02 := hle1.trans hle2
  have hC2 : s2.atoms.name ctor = C := by rw [hle02.atoms.name]; exact hC
  have hf2 : env.find? (s2.atoms.name ctor) = some (.ctorInfo cvj cnP cnF T) := hC2 ▸ hf
  obtain ⟨hcnp, -, -⟩ := hct2.ctor ctor cvj cnP cnF T hf2
  obtain ⟨hnl, -, -⟩ := hct2.cty ctor cvj cnP cnF T hf2
  have hmaj2 := hmaj.mono hI0.wf hle02
  rcases kHead_spec (C := C) (T := T) hI2 hnl hcnp (by rw [hle02.atoms.name]; exact hT) htmaj O Major with
    ⟨lsh, targs, hq, hls, hta, hS⟩ | ⟨hq, hS⟩
  case inr =>
    rw [hq, hS]
    exact Sim.pure (by rintro s - rfl; exact hmaj2)
  rw [hq, hS]
  dsimp only
  unfold kBodyS
  refine Sim.bindLF (b := NM.mkApp (.const C (s2.atoms.lvls lsh)) (targs.map (absV s2)))
    (R := VR) (Sim.grow fun s fab s' hI hs hm => ?_) fun fab s3 hI3 hle3 hfab => ?_
  · subst hs
    obtain ⟨g, hv, ha⟩ := fabG hI.wf hI.cok hls hta hm
    exact ⟨g, hv, by rw [ha, hC2]⟩
  refine Sim.bindF ((ho.inferIO fab (NM.mkApp (.const C (s2.atoms.lvls lsh))
    (targs.map (absV s2)))).pre (by rintro s - rfl; exact hfab)) fun tf Tf s4 hI4 hle4 htf => ?_
  refine Sim.bindF ((ho.conv tmaj tf Tmaj Tf).pre (by
    rintro s - rfl; exact ⟨htmaj.mono hI2.wf (hle3.trans hle4), htf⟩))
    fun b b' s5 hI5 hle5 hb => ?_
  subst hb
  have hle25 := (hle3.trans hle4).trans hle5
  cases b' with
  | false => exact Sim.pure (by rintro s - rfl; exact hmaj2.mono hI2.wf hle25)
  | true =>
    dsimp only
    refine Sim.bindF ((ho.isProof major Major).pre (by
      rintro s - rfl; exact hmaj2.mono hI2.wf hle25)) fun p p' s6 hI6 hle6 hp => ?_
    subst hp
    cases p' with
    | false => exact Sim.pure (by rintro s - rfl; exact hmaj2.mono hI2.wf (hle25.trans hle6))
    | true =>
      exact Sim.pure (by
        rintro s - rfl; exact hfab.mono hI3.wf ((hle4.trans hle5).trans hle6))

/-! ## The structure η rescue (`major_to_ctor`, `:501-527`) -/

/-- L1's `rescueEtaS` at the reduced type of the major. -/
def rescueEtaTailS (major : Val) (T : Name) (cvT : ConstantVal) (tbl : ProjTable)
    (tmaj : Val) : NM.M σ Val :=
  match tmaj.headArgs with
  | (.const T' ust, targs) =>
    if T' = T ∧ targs.length = tbl.numParams ∧ ust.length = cvT.levelParams.length then
      pure (NM.mkApp (.const tbl.ctor ust) (targs ++ etaProjVals T major tbl.numFields))
    else pure major
  | _ => pure major

theorem rescueEtaS_eq (O : OracleS σ) (wh : Val → NM.M σ Val) (major : Val) (T : Name)
    (cvT : ConstantVal) (tbl : ProjTable) :
    rescueEtaS O wh major T cvT tbl =
      O.inferIO major >>= fun tm =>
        if tm.neverPi = false then pure major
        else wh tm >>= fun tmaj => rescueEtaTailS major T cvT tbl tmaj := rfl

theorem rescueEtaTailS_head {major : Val} {T : Name} {cvT : ConstantVal} {tbl : ProjTable}
    {W : Val} (h : kindV W.headArgs.1 ≠ 3) :
    (rescueEtaTailS major T cvT tbl W : NM.M σ Val) = pure major := by
  unfold rescueEtaTailS
  generalize W.headArgs = p at h
  obtain ⟨H, xs⟩ := p
  cases H <;> first | rfl | exact absurd rfl h

/-- **The tests of the η rescue on the major's reduced type** (`:509-514`): the head is the
family, the argument count is the table's parameter count, the level count is the family's.
The level list, the parameters and the field count. -/
def etaHead (s : State) (t tmaj : Nat) : Option (Nat × List Nat × Nat) :=
  match rowD s (headArgs2 s tmaj).1 with
  | .const h lsh =>
    match (s.ct t).tbl with
    | some (_, np, nf, _) =>
      if s.atoms.name h = s.atoms.name t ∧ (headArgs2 s tmaj).2.length = np ∧
          (s.atoms.lvls lsh).length = (s.ct t).nlps then
        some (lsh, (headArgs2 s tmaj).2, nf)
      else none
    | none => none
  | _ => none

theorem etaHead_spec {s : State} (hI : Inv s) {t tmaj tc np nf nl : Nat} {T : Name}
    {cvT : ConstantVal} {tbl : ProjTable} (htb : (s.ct t).tbl = some (tc, np, nf, nl))
    (hnp : np = tbl.numParams) (hnf : nf = tbl.numFields)
    (hnl : (s.ct t).nlps = cvT.levelParams.length) (hT : s.atoms.name t = T) {W : Val}
    (hw : VR s tmaj W) (major : Val) :
    (∃ lsh targs, etaHead s t tmaj = some (lsh, targs, tbl.numFields) ∧ lsh < s.atoms.nls ∧
        (∀ x ∈ targs, VOK s x) ∧
        (rescueEtaTailS major T cvT tbl W : NM.M σ Val) =
          pure (NM.mkApp (.const tbl.ctor (s.atoms.lvls lsh))
            (targs.map (absV s) ++ etaProjVals T major tbl.numFields))) ∨
      (etaHead s t tmaj = none ∧
        (rescueEtaTailS major T cvT tbl W : NM.M σ Val) = pure major) := by
  obtain ⟨eX, hh, has⟩ := headArgs2_spec hI hw
  obtain ⟨r, hr⟩ := get_of_lt hh.2
  have hkd := kind_abs hI.wf hr
  unfold etaHead
  rw [rowD_of hr]
  by_cases h3 : r.kind = 3
  case neg =>
    exact .inr ⟨by cases r <;> first | rfl | exact absurd rfl h3,
      rescueEtaTailS_head (by rw [eX, hkd]; exact h3)⟩
  obtain ⟨h, lsh, rfl⟩ := row_const_of_kind h3
  rw [absV_const hI.wf hr] at eX
  have hls : lsh < s.atoms.nls := hI.wf.rows _ _ hr
  dsimp only
  rw [htb]
  dsimp only
  rw [hT, hnl, hnp, hnf]
  unfold rescueEtaTailS
  rw [eX]
  dsimp only
  rw [List.length_map]
  by_cases hc : s.atoms.name h = T ∧ (headArgs2 s tmaj).2.length = tbl.numParams ∧
      (s.atoms.lvls lsh).length = cvT.levelParams.length
  · exact .inl ⟨lsh, _, ite_pos' hc _ _, hls, has, ite_pos' hc _ _⟩
  · exact .inr ⟨ite_neg' hc _ _, ite_neg' hc _ _⟩

theorem mkApp_const_append (C : Name) (us : List Level) (xs ys : List Val) :
    NM.mkApp (NM.mkApp (.const C us) xs) ys = NM.mkApp (.const C us) (xs ++ ys) := by
  cases xs <;> cases ys <;> simp [NM.mkApp]

/-- The loop of the η rescue (`:518-523`): the projections of the major, one argument at a
time. -/
def etaFab (t major : Nat) : Nat → Nat → Nat → M Nat
  | 0, _, fab => fun s => .ok (fab, s)
  | n + 1, j, fab => fun s =>
    match internV (.proj t j major) s with
    | .error e => .error e
    | .ok (pj, s1) =>
      match mkApp2 fab [pj] s1 with
      | .error e => .error e
      | .ok (fab', s2) => etaFab t major n (j + 1) fab' s2

theorem etaFabG {t major : Nat} {C : Name} {us : List Level} :
    ∀ (n j fab : Nat) (s s' : State) (v : Nat) (xs : List Val), s.WF → s.COK → VOK s major →
      VOK s fab → absV s fab = NM.mkApp (.const C us) xs →
      etaFab t major n j fab s = .ok (v, s') →
      Grow s s' ∧ VOK s' v ∧ absV s' v = NM.mkApp (.const C us)
        (xs ++ (List.range' j n).map fun i => Val.proj (s.atoms.name t) i (absV s major))
  | 0, j, fab, s, s', v, xs, hwf, hc, _, hfab, hab, h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    refine ⟨⟨.refl _, hwf, hc, fun h => h, rfl, Plain.of_vals rfl⟩, hfab, ?_⟩
    rw [hab]; simp
  | n + 1, j, fab, s, s', v, xs, hwf, hc, hmaj, hfab, hab, h => by
    rw [etaFab] at h
    dsimp only at h
    split at h
    · exact nomatch h
    rename_i pj s1 h1
    split at h
    · exact nomatch h
    rename_i fab' s2 h2
    obtain ⟨g1, hv1, ha1⟩ := projG hwf hc hmaj h1
    obtain ⟨g2, hv2, ha2⟩ := appG g1.wf g1.cok (hfab.mono g1.le)
      (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact hv1) h2
    have g12 := g1.trans g2
    have hab2 : absV s2 fab' = NM.mkApp (.const C us)
        (xs ++ [Val.proj (s.atoms.name t) j (absV s major)]) := by
      rw [ha2, absV_le' hwf g1.le hfab.2, hab, List.map_singleton, ha1, mkApp_const_append]
    obtain ⟨g3, hv3, ha3⟩ := etaFabG n (j + 1) fab' s2 s' v _ g2.wf g2.cok
      (hmaj.mono g12.le) hv2 hab2 h
    refine ⟨g12.trans g3, hv3, ?_⟩
    rw [ha3, g12.le.atoms.name, absV_le' hwf g12.le hmaj.2, List.range'_succ,
      List.append_assoc]
    rfl

/-- `mk_const`, `apply_all` over the parameters, then the loop (`:515-523`). -/
def fabEtaM (ctor t major lsh : Nat) (targs : List Nat) (nf : Nat) : M Nat := fun s =>
  match fabM ctor lsh targs s with
  | .error e => .error e
  | .ok (fab, s1) => etaFab t major nf 0 fab s1

theorem bne_six {n : Nat} : ((n != 6) = false) ↔ n = 6 := by simp

/-- **The structure η rescue** (`:501-527`): the major's type (not a `∀`) reduced, the tests,
the constructor at the type's levels applied to the type's parameters and to the projections
of the major. -/
def rescueEta2 (o : Orc6) (wh2 : Nat → K Nat) (major ctor t : Nat) : K Nat :=
  o.inferIO major >>= fun tm =>
    K.read (fun s => (rowD s tm).kind) >>= fun kt =>
      if kt = 6 then pure major
      else
        wh2 tm >>= fun tmaj =>
          K.read (fun s => etaHead s t tmaj) >>= fun q =>
            match q with
            | none => pure major
            | some (lsh, targs, nf) => K.lift (fabEtaM ctor t major lsh targs nf)

theorem sim_rescueEta {o : Orc6} {O : OracleS St} (ho : o.OK env tr O) {wh2 : Nat → K Nat}
    {whS : Val → NM.M St Val} (hwh : RedSim env tr wh2 whS) (major ctor t : Nat) (Major : Val)
    (T : Name) (cvT : ConstantVal) (caps : IndCaps) (tbl : ProjTable) :
    Sim env tr (fun s => VR s major Major ∧ s.atoms.name t = T ∧
        env.find? T = some (.indInfo cvT caps) ∧ env.findTable? T = some tbl ∧
        s.atoms.name ctor = tbl.ctor)
      (rescueEta2 o wh2 major ctor t) (rescueEtaS O whS Major T cvT tbl) VR := by
  unfold rescueEta2
  rw [rescueEtaS_eq]
  refine Sim.fix fun s0 hI0 ⟨hmaj, hT, hfT, hft, hC⟩ => ?_
  refine Sim.bindF ((ho.inferIO major Major).pre (by rintro s - rfl; exact hmaj))
    fun tm Tm s1 hI1 hle1 htm => ?_
  refine Sim.readL0 fun _ _ => ?_
  rw [VR.neverPi hI1 htm]
  by_cases h6 : (rowD s1 tm).kind = 6
  · rw [ite_pos' h6, ite_pos' (bne_six.mpr h6)]
    exact Sim.pure (by rintro s - rfl; exact hmaj.mono hI0.wf hle1)
  rw [ite_neg' h6, ite_neg' (fun h => h6 (bne_six.mp h))]
  refine Sim.bindF ((hwh tm Tm).pre (by rintro s - rfl; exact htm))
    fun tmaj Tmaj s2 hI2 hle2 htmaj => ?_
  refine Sim.readL0 fun _ hct2 => ?_
  have hle02 := hle1.trans hle2
  have hT2 : s2.atoms.name t = T := by rw [hle02.atoms.name]; exact hT
  have hC2 : s2.atoms.name ctor = tbl.ctor := by rw [hle02.atoms.name]; exact hC
  have hmaj2 := hmaj.mono hI0.wf hle02
  obtain ⟨-, hnl, -⟩ := hct2.ind t cvT caps (hT2 ▸ hfT)
  have htbl := hct2.tbl t
  rw [hT2, hft] at htbl
  cases htb : (s2.ct t).tbl with
  | none => rw [htb] at htbl; exact htbl.elim
  | some q =>
    obtain ⟨tc, np, nf, nl⟩ := q
    rw [htb] at htbl
    obtain ⟨-, hnp, hnf, -⟩ := htbl
    rcases etaHead_spec (σ := St) (T := T) hI2 htb hnp hnf hnl hT2 htmaj Major with
      ⟨lsh, targs, hq, hls, hta, hS⟩ | ⟨hq, hS⟩
    case inr =>
      rw [hq, hS]
      exact Sim.pure (by rintro s - rfl; exact hmaj2)
    rw [hq, hS]
    dsimp only
    refine Sim.grow fun s fab s' hI hs hm => ?_
    subst hs
    unfold fabEtaM at hm
    split at hm
    · exact nomatch hm
    rename_i fab0 s3 h1
    obtain ⟨g1, hv1, ha1⟩ := fabG hI.wf hI.cok hls hta h1
    obtain ⟨g2, hv2, ha2⟩ := etaFabG tbl.numFields 0 fab0 s3 s' fab _ g1.wf g1.cok
      (hmaj2.1.mono g1.le) hv1 ha1 hm
    refine ⟨g1.trans g2, hv2, ?_⟩
    rw [ha2, hC2, etaProjVals_eq, g1.le.atoms.name, hT2, absV_le' hI.wf g1.le hmaj2.1.2,
      hmaj2.2]

/-! ## The choice of the rescue (`major_to_ctor`, `:477-482`, `:502-505`) -/

/-- L1's `majorToCtorS` where the major is no constructor application. -/
def rescueS (O : OracleS σ) (env : Env) (wh : Val → NM.M σ Val) (c : Name) (major : Val) :
    NM.M σ Val :=
  match env.find? c with
  | some (.recInfo _ _ _ isK [rl]) =>
    match env.find? rl.ctor with
    | some (.ctorInfo cvj cnP _ T) =>
      match env.find? T with
      | some (.indInfo cvT caps) =>
        if isK then rescueKS O wh major rl.ctor cvj cnP T
        else
          match etaRescueTable? (env.findTable? T) rl.ctor cvj cvT caps with
          | some tbl => rescueEtaS O wh major T cvT tbl
          | none => pure major
      | _ => pure major
    | _ => pure major
  | _ => pure major

theorem majorToCtorS_eq (O : OracleS σ) (wc wh : Val → NM.M σ Val) (c : Name) (major0 : Val) :
    majorToCtorS O env wc wh c major0 =
      peekCtorS env wc major0 >>= fun major =>
        if major.isCtorApp env then pure major else rescueS O env wh c major := rfl

/-- **Which rescue applies** at the recursor `c`: none; the K rule (`true`) or the η rescue
(`false`) with the constructor of the one rule and its family. -/
def rescuePlan (s : State) (c : Nat) : Option (Bool × Nat × Nat) :=
  match (s.ct c).rules with
  | [re] =>
    if (s.ct re.ctor).kind = 5 ∧ (s.ct (s.ct re.ctor).induct).kind = 4 then
      if (s.ct c).isk = true then some (true, re.ctor, (s.ct re.ctor).induct)
      else
        match (s.ct (s.ct re.ctor).induct).tbl with
        | some (tc, _, _, _) =>
          if (s.ct (s.ct re.ctor).induct).eta = true ∧
              s.atoms.name tc = s.atoms.name re.ctor ∧
              (s.ct re.ctor).lps = (s.ct (s.ct re.ctor).induct).lps then
            some (false, re.ctor, (s.ct re.ctor).induct)
          else none
        | none => none
    else none
  | _ => none

theorem rescuePlan_spec {s : State} (hct : CtOK env s) {c : Nat} {cv : ConstantVal}
    {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hrec : env.find? (s.atoms.name c) = some (.recInfo cv mI rP isK rules)) :
    (rescuePlan s c = none ∧ ∀ (O : OracleS σ) (wh : Val → NM.M σ Val) (major : Val),
        rescueS O env wh (s.atoms.name c) major = pure major) ∨
      (∃ ctor t cvj cnP cnF T, rescuePlan s c = some (true, ctor, t) ∧
        env.find? (s.atoms.name ctor) = some (.ctorInfo cvj cnP cnF T) ∧ s.atoms.name t = T ∧
        ∀ (O : OracleS σ) (wh : Val → NM.M σ Val) (major : Val),
          rescueS O env wh (s.atoms.name c) major =
            rescueKS O wh major (s.atoms.name ctor) cvj cnP T) ∨
      (∃ ctor t T cvT caps tbl, rescuePlan s c = some (false, ctor, t) ∧ s.atoms.name t = T ∧
        env.find? T = some (.indInfo cvT caps) ∧ env.findTable? T = some tbl ∧
        s.atoms.name ctor = tbl.ctor ∧
        ∀ (O : OracleS σ) (wh : Val → NM.M σ Val) (major : Val),
          rescueS O env wh (s.atoms.name c) major = rescueEtaS O wh major T cvT tbl) := by
  obtain ⟨-, -, -, -, -, hrules⟩ := hct.recr c cv mI rP isK rules hrec
  have hisk := hct.isk c cv mI rP isK rules hrec
  unfold rescuePlan
  cases hre : (s.ct c).rules with
  | nil =>
    rw [hre] at hrules
    cases rules with
    | cons _ _ => exact hrules.elim
    | nil => exact .inl ⟨rfl, fun O wh major => by unfold rescueS; simp only [hrec]⟩
  | cons re res =>
    rw [hre] at hrules
    cases rules with
    | nil => exact hrules.elim
    | cons rl rls =>
      obtain ⟨⟨hcn, -⟩, htl⟩ := hrules
      cases res with
      | cons re' res' =>
        cases rls with
        | nil => exact htl.elim
        | cons rl' rls' => exact .inl ⟨rfl, fun O wh major => by unfold rescueS; simp only [hrec]⟩
      | nil =>
        cases rls with
        | cons _ _ => exact htl.elim
        | nil =>
          dsimp only
          have hk5 := hct.kind re.ctor
          by_cases h5 : (s.ct re.ctor).kind = 5
          case neg =>
            refine .inl ⟨ite_neg' (fun h => h5 h.1) _ _, fun O wh major => ?_⟩
            unfold rescueS
            cases hfc : env.find? rl.ctor with
            | none => simp only [hrec, hfc]
            | some ci =>
              cases ci <;> first
                | exact absurd (by rw [hk5, hcn, hfc]; rfl) h5
                | simp only [hrec, hfc]
          obtain ⟨cvj, cnP, cnF, T, hfc⟩ := kindOf_eq_five.mp (hk5 ▸ h5)
          have hfc' : env.find? rl.ctor = some (.ctorInfo cvj cnP cnF T) := hcn ▸ hfc
          have hind := hct.induct re.ctor cvj cnP cnF T hfc
          have hk4 := hct.kind (s.ct re.ctor).induct
          by_cases h4 : (s.ct (s.ct re.ctor).induct).kind = 4
          case neg =>
            refine .inl ⟨ite_neg' (fun h => h4 h.2) _ _, fun O wh major => ?_⟩
            unfold rescueS
            cases hfT : env.find? T with
            | none => simp only [hrec, hfc', hfT]
            | some ci =>
              cases ci <;> first
                | exact absurd (by rw [hk4, hind, hfT]; rfl) h4
                | simp only [hrec, hfc', hfT]
          obtain ⟨cvT, caps, hfT⟩ := kindOf_eq_four.mp (hk4 ▸ h4)
          have hfT' : env.find? T = some (.indInfo cvT caps) := hind ▸ hfT
          rw [ite_pos' ⟨h5, h4⟩, hisk]
          cases isK with
          | true =>
            refine .inr (.inl ⟨re.ctor, _, cvj, cnP, cnF, T, rfl, hfc, hind,
              fun O wh major => ?_⟩)
            unfold rescueS
            simp only [hrec, hfc', hfT', ↓reduceIte]
            rw [hcn]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨hlpsT, -, heta⟩ := hct.ind _ cvT caps hfT
            have hclps := hct.clps re.ctor cvj cnP cnF T hfc
            have htbl := hct.tbl (s.ct re.ctor).induct
            rw [hind] at htbl
            cases htb : (s.ct (s.ct re.ctor).induct).tbl with
            | none =>
              cases hft : env.findTable? T with
              | some _ => rw [htb, hft] at htbl; exact htbl.elim
              | none =>
                refine .inl ⟨rfl, fun O wh major => ?_⟩
                unfold rescueS
                simp only [hrec, hfc', hfT', hft, etaRescueTable?, Bool.false_eq_true,
                  ↓reduceIte]
            | some q =>
              obtain ⟨tc, np, nf, nl⟩ := q
              cases hft : env.findTable? T with
              | none => rw [htb, hft] at htbl; exact htbl.elim
              | some tbl =>
                rw [htb, hft] at htbl
                obtain ⟨htc, -, -, -⟩ := htbl
                dsimp only
                have hcond : ((s.ct (s.ct re.ctor).induct).eta = true ∧
                    s.atoms.name tc = s.atoms.name re.ctor ∧
                    (s.ct re.ctor).lps = (s.ct (s.ct re.ctor).induct).lps) ↔
                    (caps.eta && tbl.ctor == rl.ctor &&
                      cvj.levelParams == cvT.levelParams) = true := by
                  rw [heta, htc, hcn, hclps, hlpsT]
                  simp [and_assoc]
                by_cases hc : (s.ct (s.ct re.ctor).induct).eta = true ∧
                    s.atoms.name tc = s.atoms.name re.ctor ∧
                    (s.ct re.ctor).lps = (s.ct (s.ct re.ctor).induct).lps
                · refine .inr (.inr ⟨re.ctor, _, T, cvT, caps, tbl, ite_pos' hc _ _, hind,
                    hfT', hft, hc.2.1.symm.trans htc, fun O wh major => ?_⟩)
                  unfold rescueS
                  simp only [hrec, hfc', hfT', hft, etaRescueTable?, hcond.mp hc, ↓reduceIte,
                    Bool.false_eq_true]
                · refine .inl ⟨ite_neg' hc _ _, fun O wh major => ?_⟩
                  have hb : (caps.eta && tbl.ctor == rl.ctor &&
                      cvj.levelParams == cvT.levelParams) = false := by
                    cases hbb : (caps.eta && tbl.ctor == rl.ctor &&
                      cvj.levelParams == cvT.levelParams) with
                    | false => rfl
                    | true => exact absurd (hcond.mpr hbb) hc
                  unfold rescueS
                  simp only [hrec, hfc', hfT', hft, etaRescueTable?, hb, ↓reduceIte,
                    Bool.false_eq_true]

/-! ## `major_to_ctor`, `lit_to_ctor`, `prepare_major` -/

/-- **`peek_ctor`** (`:436-443`). -/
def peekCtor2 (wc2 : Nat → K Nat) (v : Nat) : K Nat :=
  K.read (fun s => peekTest s v) >>= fun b => bif b then wc2 v else pure v

/-- **`major_to_ctor`** (`:474-528`). -/
def majorToCtor2 (o : Orc6) (wc2 wh2 : Nat → K Nat) (c major0 : Nat) : K Nat :=
  peekCtor2 wc2 major0 >>= fun major =>
    K.read (fun s => (isCtorApp2 s major, rescuePlan s c)) >>= fun q =>
      bif q.1 then pure major
      else
        match q.2 with
        | none => pure major
        | some (true, ctor, t) => rescueK2 o wh2 major ctor t
        | some (false, ctor, t) => rescueEta2 o wh2 major ctor t

theorem sim_majorToCtor {o : Orc6} {O : OracleS St} (ho : o.OK env tr O) {wc2 wh2 : Nat → K Nat}
    {wcS whS : Val → NM.M St Val} (hwc : RedSim env tr wc2 wcS) (hwh : RedSim env tr wh2 whS)
    (c v : Nat) (N : Name) (X : Val) (hN6 : kindOf (env.find? N) = 6) :
    Sim env tr (fun s => s.atoms.name c = N ∧ VR s v X) (majorToCtor2 o wc2 wh2 c v)
      (majorToCtorS O env wcS whS N X) VR := by
  obtain ⟨cv, mI, rP, isK, rules, hrec⟩ := kindOf_eq_six.mp hN6
  unfold majorToCtor2
  rw [majorToCtorS_eq]
  refine Sim.fix fun s0 hI0 ⟨hN, hv⟩ => ?_
  refine Sim.bindF (R := VR) (m2 := peekCtor2 wc2 v) ?_ fun major Major s1 hI1 hle1 hmaj => ?_
  · unfold peekCtor2
    refine Sim.readL0 fun _ hct0 => ?_
    rw [peekCtorS_eq hI0 hct0 hv]
    cases peekTest s0 v with
    | false => exact Sim.pure (by rintro s - rfl; exact hv)
    | true => exact (hwc v X).pre (by rintro s - rfl; exact hv)
  refine Sim.readL0 fun _ hct1 => ?_
  dsimp only
  rw [isCtorApp2_spec hI1 hct1 hmaj]
  cases isCtorApp2 s1 major with
  | true =>
    simp only [↓reduceIte, Bool.cond_true]
    exact Sim.pure (by rintro s - rfl; exact hmaj)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.cond_false]
    have hN1 : s1.atoms.name c = N := by rw [hle1.atoms.name]; exact hN
    subst hN1
    rcases rescuePlan_spec (σ := St) hct1 hrec with ⟨hq, hS⟩ |
      ⟨ctor, t, cvj, cnP, cnF, T, hq, hfc, hT, hS⟩ |
      ⟨ctor, t, T, cvT, caps, tbl, hq, hT, hfT, hft, hC, hS⟩
    · rw [hq, hS]
      exact Sim.pure (by rintro s - rfl; exact hmaj)
    · rw [hq, hS]
      exact (sim_rescueK ho hwh major ctor t Major _ cvj cnP cnF T).pre (by
        rintro s - rfl; exact ⟨hmaj, rfl, hfc, hT⟩)
    · rw [hq, hS]
      exact (sim_rescueEta ho hwh major ctor t Major T cvT caps tbl).pre (by
        rintro s - rfl; exact ⟨hmaj, hT, hfT, hft, hC⟩)

/-- The literal of a row (`none` at any other row). -/
def rowLit (s : State) (v : Nat) : Option Literal :=
  match rowD s v with
  | .lit k x => some (s.atoms.lit k x)
  | _ => none

theorem rowLit_spec {s : State} (hI : Inv s) {v : Nat} {X : Val} (hv : VR s v X) :
    (∃ l, rowLit s v = some l ∧ X = .lit l) ∨ (rowLit s v = none ∧ kindV X ≠ 2) := by
  obtain ⟨r, hr⟩ := get_of_lt hv.1.2
  have hkd : kindV X = r.kind := by rw [← hv.2]; exact kind_abs hI.wf hr
  unfold rowLit
  rw [rowD_of hr]
  cases r with
  | lit k x => exact .inl ⟨_, rfl, by rw [← hv.2, hI.wf.absV_eq hr]; rfl⟩
  | _ => exact .inr ⟨rfl, by rw [hkd]; simp [VRec.kind]⟩

theorem litToCtor_other {X : Val} (h : kindV X ≠ 2) : litToCtor X = X := by
  cases X <;> first | rfl | exact absurd rfl h

/-- `Nat.succ` applied to the numeral `n` (`:535-543`: `mk_num`, `mk_const`, `mk_app1`). -/
def litSuccM (li : LitOps) (sc n : Nat) : M Nat := fun s =>
  match mkNatM li n s with
  | .error e => .error e
  | .ok (m, s1) =>
    match internV (.const sc 0) s1 with
    | .error e => .error e
    | .ok (h, s2) => mkApp2 h [m] s2

/-- **`lit_to_ctor`** (`:529-544`): under `G_NATLIT`, a numeral as `Nat.zero` or as `Nat.succ`
of its predecessor. -/
def litToCtor2 (li : LitOps) (v : Nat) : K Nat :=
  K.read (fun s => (rowLit s v, s.cfg)) >>= fun q =>
    if q.2.natLit = true then
      match q.1 with
      | some (.natVal 0) => K.lift (internV (.const q.2.natZero 0))
      | some (.natVal (n + 1)) => K.lift (litSuccM li q.2.natSucc n)
      | _ => pure v
    else pure v

theorem sim_litToCtor {li : LitOps} (hli : li.OK) (v : Nat) (X : Val) :
    Sim env tr (fun s => VR s v X) (litToCtor2 li v)
      (Pure.pure (if natLitStored env then litToCtor X else X) : NM.M St Val) VR := by
  unfold litToCtor2
  refine Sim.readLT fun s0 hI0 hv hct _ => ?_
  dsimp only
  rw [hct.natLit]
  cases hn : natLitStored env with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact Sim.pure (by rintro s - rfl; exact hv)
  | true =>
    simp only [↓reduceIte]
    rcases rowLit_spec hI0 hv with ⟨l, hq, rfl⟩ | ⟨hq, h2⟩
    case inr =>
      rw [hq, litToCtor_other h2]
      exact Sim.pure (by rintro s - rfl; exact hv)
    rw [hq]
    cases l with
    | strVal _ => exact Sim.pure (by rintro s - rfl; exact hv)
    | byteArrayVal _ => exact Sim.pure (by rintro s - rfl; exact hv)
    | natVal m =>
      cases m with
      | zero =>
        show Sim env tr _ _ (Pure.pure (Val.const natZeroName []) : NM.M St Val) VR
        exact sim_internConst.pre (by rintro s - rfl; exact hct.natC.1)
      | succ n =>
        show Sim env tr _ _ (Pure.pure
          (Val.app (.const natSuccName []) [.lit (.natVal n)]) : NM.M St Val) VR
        refine Sim.grow fun s r s' hI hs hm => ?_
        subst hs
        unfold litSuccM at hm
        split at hm
        · exact nomatch hm
        rename_i m1 s1 h1
        split at hm
        · exact nomatch hm
        rename_i hd s2 h2
        obtain ⟨g1, hv1, ha1⟩ := natG hli hI.wf hI.cok h1
        obtain ⟨g2, hv2, ha2⟩ := constG g1.wf g1.cok g1.wf.atoms.nls h2
        obtain ⟨g3, hv3, ha3⟩ := appG g2.wf g2.cok hv2
          (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact hv1.mono g2.le) hm
        refine ⟨(g1.trans g2).trans g3, hv3, ?_⟩
        rw [ha3, ha2, List.map_singleton, absV_le' g1.wf g2.le hv1.2, ha1, g1.le.atoms.name,
          hct.natC.2, g1.wf.atoms.lvls0]
        rfl

/-- **`prepare_major`** (`:545-554`). -/
def prepareMajor2 (li : LitOps) (o : Orc6) (wc2 wh2 : Nat → K Nat) (c major : Nat) : K Nat :=
  majorToCtor2 o wc2 wh2 c major >>= fun me =>
    K.read (fun s => ((s.ct c).isk, isCtorApp2 s me && !isNatSucc2 s me)) >>= fun q =>
      bif q.1 then pure me
      else bif q.2 then pure me
      else
        o.majorIsProof c me >>= fun p =>
          match p with
          | true => pure me
          | false =>
            wh2 me >>= fun m0 =>
              litToCtor2 li m0 >>= fun m1 => majorToCtor2 o wc2 wh2 c m1

/-- **`prepare_major` is L1's `prepareMajorS`.** -/
theorem sim_prep {li : LitOps} (hli : li.OK) {o : Orc6} {O : OracleS St} (ho : o.OK env tr O)
    {wc2 wh2 : Nat → K Nat} {wcS whS : Val → NM.M St Val} (hwc : RedSim env tr wc2 wcS)
    (hwh : RedSim env tr wh2 whS) : PrepSim env tr O wcS whS (prepareMajor2 li o wc2 wh2) := by
  intro c v N X hN6
  obtain ⟨cv, mI, rP, isK, rules, hrec⟩ := kindOf_eq_six.mp hN6
  unfold prepareMajor2 prepareMajorS
  refine Sim.fix fun s0 hI0 ⟨hN, hv⟩ => ?_
  refine Sim.bindF ((sim_majorToCtor ho hwc hwh c v N X hN6).pre (by
    rintro s - rfl; exact ⟨hN, hv⟩)) fun me Me s1 hI1 hle1 hme => ?_
  refine Sim.readL0 fun _ hct1 => ?_
  dsimp only
  have hN1 : s1.atoms.name c = N := by rw [hle1.atoms.name]; exact hN
  have hrk : recIsK env N = (s1.ct c).isk := by
    rw [hct1.isk c cv mI rP isK rules (hN1 ▸ hrec)]
    unfold recIsK; rw [hrec]
  rw [hrk, isCtorApp2_spec hI1 hct1 hme, isNatSucc2_spec hI1 hme]
  cases (s1.ct c).isk with
  | true =>
    simp only [↓reduceIte, Bool.cond_true]
    exact Sim.pure (by rintro s - rfl; exact hme)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.cond_false]
    cases (isCtorApp2 s1 me && !isNatSucc2 s1 me) with
    | true =>
      simp only [↓reduceIte, Bool.cond_true]
      exact Sim.pure (by rintro s - rfl; exact hme)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.cond_false]
      refine Sim.bindF ((ho.majorIsProof c me N Me).pre (by
        rintro s - rfl; exact ⟨hN1, hme⟩)) fun p p' s2 hI2 hle2 hp => ?_
      subst hp
      cases p' with
      | true => exact Sim.pure (by rintro s - rfl; exact hme.mono hI1.wf hle2)
      | false =>
        dsimp only
        refine Sim.bindF ((hwh me Me).pre (by
          rintro s - rfl; exact hme.mono hI1.wf hle2)) fun m0 M0 s3 hI3 hle3 hm0 => ?_
        refine Sim.bindLF (b := if natLitStored env then litToCtor M0 else M0) (R := VR)
          ((sim_litToCtor hli m0 M0).pre (by rintro s - rfl; exact hm0))
          fun m1 s4 hI4 hle4 hm1 => ?_
        exact (sim_majorToCtor ho hwc hwh c m1 N _ hN6).pre (by
          rintro s - rfl
          exact ⟨by rw [((hle2.trans hle3).trans hle4).atoms.name]; exact hN1, hm1⟩)

end

end NM.L2

#print axioms NM.L2.sim_prep
