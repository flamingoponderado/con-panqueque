import ConPanqueque.NM.L2.Seta
import ConPanqueque.NM.L2.FrBuild
import ConPanqueque.NM.L2.Tel
import ConPanqueque.NM.L2.Memo

/-!
# NM/L2/UnitLike: unit-like η on the flat stores (U6)

`unit_rule`, `unit_like` (`14_cv.pk`) and `is_prop_type_full` (`13_tc.pk`) against L1's
`unitRuleS`, `unitLikeS`, `propTypeS` (`NM/S/ConvEta`, `NM/S/Unit`):

* `propType2`, `sim_propType`: the type's type is reduced to a sort row whose level is
  equivalent to zero (`lv_eq(VA(w), 0)`, the service `LvlCmp.zero`).
* `unitFields2`, `sim_unitFields`: the field loop over `∀` rows (`pi_dom`, the test, `fresh`,
  `pi_cod`).
* `unitHead`, `unitHead_spec`: the table tests of `unit_like` on a head normal form (`CKIND`,
  `CF_ETA`, `CF_TBL`, `CNLPS` of the inductive and of the table's constructor, the argument
  count), and the body of the constructor's type NODE under its `np` leading `∀` (`peelN`).
* `instFrame`, `sim_instFrame`: `inst_mk(lps, us)` and the frame of given slots (used by `infer`).
* the parameters' frame is `frBuild` of the body node (`fr_build`, as in `infer_proj`).
* `unitLike2`, `sim_unitLike`: `unit_like` over its fuel.
* `neut2`, `unitRule2`, **`sim_unitRule`**: the rule.
-/

namespace NM.L2
open ConLeche ConLeche.Rules

section
variable {env : Env} {tr : Nat → Option Snap} {σ : Type}

/-! ## The L1 text in pieces -/

theorem isAlwaysZero_eq (u : Level) : u.isAlwaysZero = Level.isEquiv u .zero := by
  rw [Bool.eq_iff_iff, Level.isAlwaysZero_iff, Level.isEquiv_iff]
  exact Iff.rfl

/-- The last step of `propTypeS`: a sort of a level that is always zero. -/
def propTailS (w : Val) : NM.M σ Bool :=
  match w with
  | .sort u => pure u.isAlwaysZero
  | _ => pure false

theorem propTypeS_eq (wh : Val → NM.M σ Val) (inf : Val → NM.M σ TVal) (T : Val) :
    propTypeS wh inf T = inf T >>= fun S =>
      match S with
      | .val s => wh s >>= propTailS
      | .lamTy .. => pure false := rfl

theorem propTailS_other {w : Val} (h : kindV w ≠ 1) : (propTailS w : NM.M σ Bool) = pure false := by
  cases w <;> first | rfl | exact absurd rfl h

theorem unitFieldsS_other (ul : Val → NM.M σ Bool) (n : Nat) {tele : Val} (h : kindV tele ≠ 6) :
    unitFieldsS ul (n + 1) tele = pure false := by
  cases tele <;> first | rfl | exact absurd rfl h | simp [unitFieldsS]

/-- `unitLikeS` at a head normal form that is not a `∀`. -/
def unitLikeTailS (um : Val → NM.M σ Bool → NM.M σ Bool) (env : Env) (wh : Val → NM.M σ Val) (inf : Val → NM.M σ TVal)
    (rec : Val → NM.M σ Bool) (w : Val) : NM.M σ Bool :=
  match unitShapeM env w with
  | none => M.fail
  | some none => pure false
  | some (some (tele, n)) =>
    um w (unitFieldsS (fun dom =>
      propTypeS wh inf dom >>= fun r =>
        match r with
        | true => pure true
        | false => rec dom) n tele)

/-- `unitLikeS` at a head normal form. -/
def unitLikeBodyS (um : Val → NM.M σ Bool → NM.M σ Bool) (env : Env) (wh : Val → NM.M σ Val) (inf : Val → NM.M σ TVal)
    (rec : Val → NM.M σ Bool) : Val → NM.M σ Bool
  | .pi ty b inst slots =>
    match NM.eval ty ⟨inst, slots⟩ with
    | some dom =>
      match NM.eval b (trimFor b ⟨inst, fresh (vds slots) dom :: slots⟩) with
      | some cod => rec cod
      | none => M.fail
    | none => M.fail
  | w => unitLikeTailS um env wh inf rec w

theorem unitLikeS_succ (um : Val → NM.M σ Bool → NM.M σ Bool) (wh : Val → NM.M σ Val) (inf : Val → NM.M σ TVal) (f : Nat) (T : Val) :
    unitLikeS um env wh inf (f + 1) T =
      wh T >>= unitLikeBodyS um env wh inf (unitLikeS um env wh inf f) := by
  rw [unitLikeS]
  first
    | rfl
    | (congr 1; funext w; cases w <;> rfl)

theorem unitLikeBodyS_other {um : Val → NM.M σ Bool → NM.M σ Bool} {wh : Val → NM.M σ Val} {inf : Val → NM.M σ TVal}
    {rec : Val → NM.M σ Bool} {w : Val} (h : kindV w ≠ 6) :
    unitLikeBodyS um env wh inf rec w = unitLikeTailS um env wh inf rec w := by
  cases w <;> first | rfl | exact absurd rfl h

theorem unitShapeM_head {W : Val} (h : kindV W.headArgs.1 ≠ 3) :
    unitShapeM env W = some none := by
  unfold unitShapeM
  generalize W.headArgs = p at h
  obtain ⟨H, as⟩ := p
  cases H <;> first | rfl | exact absurd rfl h

theorem neutTag_kind (X : Val) :
    X.neutTag = (if kindV X = 5 ∨ kindV X = 9 then false
      else if kindV X = 7 then
        decide (kindV X.headArgs.1 = 3 ∨ kindV X.headArgs.1 = 4 ∨ kindV X.headArgs.1 = 8 ∨
          kindV X.headArgs.1 = 1 ∨ kindV X.headArgs.1 = 2)
      else true) := by
  cases X with
  | app h args =>
    cases h <;> first | rfl | simp [Val.neutTag, Val.ioHead, kindV, Val.headArgs]
  | _ => first | rfl | simp [Val.neutTag, Val.ioHead, kindV, Val.headArgs]

/-! ## `is_prop_type_full` -/

/-- `lv_eq(VA(w), 0)` at a sort row. -/
def sortZero (cmp : LvlCmp) (s : State) (w : Nat) : Bool :=
  match rowD s w with
  | .sort l => cmp.zero s.atoms l
  | _ => false

theorem sortZero_spec {cmp : LvlCmp} (hcmp : cmp.OK) {s : State} (hI : Inv s) {w : Nat} {W : Val}
    (hw : VR s w W) : (propTailS W : NM.M σ Bool) = pure (sortZero cmp s w) := by
  obtain ⟨r, hr⟩ := get_of_lt hw.1.2
  unfold sortZero
  rw [rowD_of hr]
  by_cases h1 : r.kind = 1
  · obtain ⟨l, rfl⟩ := row_sort_of_kind h1
    have hW : W = .sort (s.atoms.lvl l) := by rw [← hw.2, hI.wf.absV_eq hr]; rfl
    have hl : l < s.atoms.nl := hI.wf.rows _ _ hr
    rw [hW]
    show (pure (s.atoms.lvl l).isAlwaysZero : NM.M σ Bool) = pure (cmp.zero s.atoms l)
    rw [hcmp.zero _ _ hl, isAlwaysZero_eq]
  · rw [propTailS_other (by rw [← hw.2, kind_abs hI.wf hr]; exact h1)]
    cases r <;> first | rfl | exact absurd rfl h1

/-- **`is_prop_type_full`** (`13_tc.pk`): the full type of the type, not a λ-type, reduced, is a
sort row at a level equivalent to zero. -/
def propType2 (cmp : LvlCmp) (wh2 : Nat → K Nat) (infp2 : Nat → K (T2 × Pend2)) (t : Nat) :
    K Bool :=
  dropP2 infp2 t >>= fun S =>
    K.read (fun s => tyQ s S) >>= fun q =>
      match q with
      | .val sv =>
        wh2 sv >>= fun w => K.read (fun s => sortZero cmp s w) >>= fun r => pure r
      | .lam _ _ _ => pure false
      | .bad => K.fail .internal

theorem sim_propType {cmp : LvlCmp} (hcmp : cmp.OK) {wh2 : Nat → K Nat}
    {whS : Val → NM.M St Val} (hwh : RedSim env tr wh2 whS) {infp2 : Nat → K (T2 × Pend2)}
    {infpS : Val → NM.M St (TVal × Pend)} (hinf : InfPSim env tr infp2 infpS) :
    PrfSim env tr (propType2 cmp wh2 infp2) (propTypeS whS (dropOg infpS)) := by
  intro t T
  rw [propTypeS_eq]
  unfold propType2
  refine Sim.fix fun s0 hI0 ht => ?_
  refine Sim.bindF ((hinf.dropP t T).pre (by rintro s - rfl; exact ht))
    fun S SX s1 hI1 hle1 hS => ?_
  refine Sim.readL fun s1' _ hs => ?_
  subst hs
  cases S with
  | val sv =>
    obtain ⟨hsv, rfl⟩ := hS
    show Sim env tr _ (wh2 sv >>= _) (whS (absV s1' sv) >>= propTailS) _
    refine Sim.bindF ((hwh sv _).pre (by rintro s - rfl; exact ⟨hsv, rfl⟩))
      fun w W s2 hI2 hle2 hw => ?_
    refine Sim.readL fun s2' _ hs => ?_
    subst hs
    rw [sortZero_spec hcmp hI2 hw]
    exact Sim.pure fun _ _ _ => rfl
  | lamTy n f =>
    rcases tyQ_lam hI1 hS with ⟨d1, b1, ty₁, bd₁, fr₁, hq1, rfl, -⟩ | hq1
    · rw [hq1]; exact Sim.pure fun _ _ _ => rfl
    · rw [hq1]; exact Sim.fail

/-! ## The field loop -/

/-- **The field loop of `unit_like`**: each of `n` fields is a `∀` row whose domain passes the
test; the rest under a fresh variable of the domain. -/
def unitFields2 (ops : AtomOps) (k : Nat) (ul2 : Nat → K Bool) : Nat → Nat → K Bool
  | 0, _ => pure true
  | n + 1, tele =>
    K.read (fun s => (piKids s tele, vdOf s tele)) >>= fun q =>
      match q.1 with
      | some (d, b, pf) =>
        K.lift (domM ops k (.val tele) d pf) >>= fun dom =>
          ul2 dom >>= fun r =>
            match r with
            | true =>
              K.lift (fresh2 q.2 dom) >>= fun x =>
                piCod2 ops k b pf x >>= fun cod => unitFields2 ops k ul2 n cod
            | false => pure false
      | none => pure false

theorem sim_unitFields {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {k : Nat}
    {ul2 : Nat → K Bool} {ulS : Val → NM.M St Bool} (hul : PrfSim env tr ul2 ulS) :
    ∀ (n tele : Nat) (Tele : Val),
      Sim env tr (fun s => VR s tele Tele) (unitFields2 ops k ul2 n tele)
        (unitFieldsS ulS n Tele) BR
  | 0, tele, Tele => by
    rw [unitFields2, unitFieldsS]
    exact Sim.pure fun _ _ _ => rfl
  | n + 1, tele, Tele => by
    rw [unitFields2]
    refine Sim.readL fun s0 hI0 ht => ?_
    dsimp only
    rcases piKids_spec hI0 ht with ⟨pd, pb, pf, ty, b, fr, hk1, rfl, hcp, hnd, hnb, hf⟩ | ⟨hk1, hne⟩
    case inr =>
      rw [hk1, unitFieldsS_other _ _ hne]
      exact Sim.pure fun _ _ _ => rfl
    rw [hk1, ht.vd, show (Val.pi ty b fr.inst fr.slots).vd = vds fr.slots from by rw [Val.vd]]
    dsimp only
    obtain ⟨hcd, ⟨dom, hdom⟩, hbody⟩ := pi_evals hI0 hnd hnb hcp
    obtain ⟨hcb, cod, hcod⟩ := hbody (fresh (vds fr.slots) dom) rfl
    have hvd : dom.vd ≤ vds fr.slots := eval_vd hdom
    rw [unitFieldsS, show (⟨fr.inst, fr.slots⟩ : Frame) = fr from rfl, hdom]
    dsimp only
    refine Sim.bindLF (b := dom) (R := VR) ((sim_domP hops hk hcd hdom).pre (by
      rintro s - rfl; exact ⟨hk1, hnd, hf⟩)) fun d s1 hI1 hle1 hd => ?_
    refine Sim.bindF ((hul d dom).pre (by rintro s - rfl; exact hd))
      fun r r' s2 hI2 hle2 hr => ?_
    subst hr
    cases r' with
    | false => exact Sim.pure fun _ _ _ => rfl
    | true =>
      dsimp only
      rw [hcod]
      dsimp only
      have hle02 := hle1.trans hle2
      refine Sim.bindLF (R := VR) ((sim_fresh2 (l := vds fr.slots) (D := dom)).pre (by
        rintro s - rfl; exact hd.mono hI1.wf hle2)) fun x s3 hI3 hle3 hx => ?_
      rw [Nat.max_eq_left hvd] at hx
      have hle03 := hle02.trans hle3
      refine Sim.bindLF (b := cod) (R := VR) ((sim_piCod hops hk hcb hcod).pre (by
        rintro s - rfl
        exact ⟨hnb.mono hI0.wf hle03, hf.mono hI0.wf hle03, hx⟩)) fun c s4 hI4 hle4 hc => ?_
      exact (sim_unitFields hops hk hul n c cod).pre (by rintro s - rfl; exact hc)

/-! ## The shape of an instance of an η family -/

/-- The body of a node under `k` leading `∀`. -/
def peelN (s : State) : Nat → Nat → Option Nat
  | 0, n => some n
  | k + 1, n =>
    match nodeRow s n with
    | some (.pi _ b) => peelN s k b
    | _ => none

theorem peelN_spec {s : State} (hI : Inv s) : ∀ (k n : Nat) (e : Expr), NR s n e →
    (∃ n' e', peelN s k n = some n' ∧ Expr.peelPis k e = some e' ∧ NR s n' e') ∨
      (peelN s k n = none ∧ Expr.peelPis k e = none)
  | 0, n, e, hn => .inl ⟨n, e, rfl, rfl, hn⟩
  | k + 1, n, e, hn => by
    obtain ⟨en, he⟩ := get_of_lt hn.1
    have hkids := hI.wf.nodes.kids n en he
    have hrd : nodeRow s n = some en.row := by simp [nodeRow, he]
    have hN := absN_eq (a := s.atoms) hkids he
    rw [hn.2] at hN
    cases hrow : en.row with
    | pi d b =>
      have hb : b < s.nodes.size := Nat.lt_trans (hkids b (by rw [hrow]; simp [NRec.kids])) hn.1
      rw [hrow] at hN
      have hN' : e = .forallE (absN s.atoms s.nodes d) (absN s.atoms s.nodes b) := hN
      subst hN'
      have := peelN_spec hI k b _ ⟨hb, rfl⟩
      simpa only [peelN, hrd, hrow, Expr.peelPis] using this
    | _ =>
      rw [hrow] at hN
      refine .inr ⟨by simp only [peelN, hrd, hrow], ?_⟩
      rw [hN]; rfl

/-- **The table tests of `unit_like`** on a head normal form `w`: the body node of the
constructor's type under its parameters, the constructor's level parameters, the level list,
the field count, the arguments. -/
def unitHead (s : State) (w : Nat) : Option (Nat × List Name × Nat × Nat × List Nat) :=
  match rowD s (headArgs2 s w).1 with
  | .const S ls =>
    match (s.ct S).tbl with
    | some (tc, np, nf, _) =>
      if (s.ct S).kind = 4 ∧ (s.ct S).eta = true ∧ (s.atoms.lvls ls).length = (s.ct S).nlps ∧
          (headArgs2 s w).2.length = np ∧ (s.ct tc).kind = 5 ∧
          (s.atoms.lvls ls).length = (s.ct tc).nlps then
        (peelN s np (s.ct tc).ty).map fun body =>
          (body, (s.ct tc).lps, ls, nf, (headArgs2 s w).2)
      else none
    | none => none
  | _ => none

/-- **The tests are `unitShapeM`'s**: where they pass, the shape is the value of the body under
the parameters. -/
theorem unitHead_spec {s : State} (hI : Inv s) (hct : CtOK env s) {w : Nat} {W : Val}
    (hw : VR s w W) :
    (∃ body lps ls nf targs Body, unitHead s w = some (body, lps, ls, nf, targs) ∧
        ls < s.atoms.nls ∧ (∀ x ∈ targs, VOK s x) ∧ NR s body Body ∧
        Body.looseBVarsBounded targs.length = true ∧
        unitShapeM env W =
          (NM.eval Body ⟨Inst.mk' lps (s.atoms.lvls ls), (targs.map (absV s)).reverse⟩).map
            fun t => some (t, nf)) ∨
      (unitHead s w = none ∧ unitShapeM env W = some none) := by
  obtain ⟨eW, hh, htas⟩ := headArgs2_spec hI hw
  obtain ⟨r, hr⟩ := get_of_lt hh.2
  have hkd := kind_abs hI.wf hr
  by_cases h3 : r.kind = 3
  case neg =>
    refine .inr ⟨?_, unitShapeM_head (by rw [eW, hkd]; exact h3)⟩
    unfold unitHead
    rw [rowD_of hr]
    cases r <;> first | rfl | exact absurd rfl h3
  obtain ⟨S, ls, rfl⟩ := row_const_of_kind h3
  rw [absV_const hI.wf hr] at eW
  have hls : ls < s.atoms.nls := hI.wf.rows _ _ hr
  have hU : unitHead s w = (match (s.ct S).tbl with
      | some (tc, np, nf, _) =>
        if (s.ct S).kind = 4 ∧ (s.ct S).eta = true ∧
            (s.atoms.lvls ls).length = (s.ct S).nlps ∧
            (headArgs2 s w).2.length = np ∧ (s.ct tc).kind = 5 ∧
            (s.atoms.lvls ls).length = (s.ct tc).nlps then
          (peelN s np (s.ct tc).ty).map fun body =>
            (body, (s.ct tc).lps, ls, nf, (headArgs2 s w).2)
        else none
      | none => none) := by
    unfold unitHead
    rw [rowD_of hr]
  have hno : (s.ct S).kind ≠ 4 → unitHead s w = none := by
    intro h4
    rw [hU]
    cases (s.ct S).tbl with
    | none => rfl
    | some x => obtain ⟨tc, np, nf, nl⟩ := x; exact ite_eq_right fun h => h4 h.1
  have hkind := hct.kind S
  have htbl := hct.tbl S
  cases hf : env.find? (s.atoms.name S) with
  | none =>
    exact .inr ⟨hno (by rw [hkind, hf]; simp [kindOf]), by
      unfold unitShapeM; rw [eW]; simp only [hf]⟩
  | some ci =>
    cases ci with
    | indInfo cvS caps =>
      obtain ⟨-, hnlps, heta⟩ := hct.ind S cvS caps hf
      cases hq : (s.ct S).tbl with
      | none =>
        rw [hq] at htbl
        refine .inr ⟨by rw [hU, hq], ?_⟩
        cases hft : env.findTable? (s.atoms.name S) with
        | none => unfold unitShapeM; rw [eW]; simp only [hf, hft]
        | some t => rw [hft] at htbl; exact htbl.elim
      | some x =>
        obtain ⟨tc, np, nf, nl⟩ := x
        rw [hq] at htbl
        cases hft : env.findTable? (s.atoms.name S) with
        | none => rw [hft] at htbl; exact htbl.elim
        | some t =>
          rw [hft] at htbl
          obtain ⟨htc, rfl, rfl, -⟩ := htbl
          simp only [hq] at hU
          have hkc := hct.kind tc
          rw [htc] at hkc
          by_cases hA : caps.eta = true ∧ (s.atoms.lvls ls).length = cvS.levelParams.length ∧
              (headArgs2 s w).2.length = t.numParams
          case neg =>
            refine .inr ⟨?_, ?_⟩
            · rw [hU]
              exact ite_eq_right fun h => hA ⟨heta ▸ h.2.1, hnlps ▸ h.2.2.1, h.2.2.2.1⟩
            · unfold unitShapeM; rw [eW]
              simp only [hf, hft, List.length_map, ite_eq_right hA]
          cases hfc : env.find? t.ctor with
          | none =>
            refine .inr ⟨?_, ?_⟩
            · rw [hU]
              refine ite_eq_right fun h => ?_
              have h5 := h.2.2.2.2.1
              rw [hkc, hfc] at h5
              exact absurd h5 (by simp [kindOf])
            · unfold unitShapeM; rw [eW]
              simp only [hf, hft, List.length_map, ite_eq_left hA, hfc]
          | some cc =>
            cases cc with
            | ctorInfo cvC cnp cnf cind =>
              have hfc' : env.find? (s.atoms.name tc) = some (.ctorInfo cvC cnp cnf cind) := by
                rw [htc]; exact hfc
              obtain ⟨hcn, hty, htyN⟩ := hct.cty tc cvC cnp cnf cind hfc'
              have hclps := hct.clps tc cvC cnp cnf cind hfc'
              by_cases hB : (s.atoms.lvls ls).length = cvC.levelParams.length
              case neg =>
                refine .inr ⟨?_, ?_⟩
                · rw [hU]
                  exact ite_eq_right fun h => hB (hcn ▸ h.2.2.2.2.2)
                · unfold unitShapeM; rw [eW]
                  simp only [hf, hft, List.length_map, ite_eq_left hA, hfc, ite_eq_right hB]
              have hcond : (s.ct S).kind = 4 ∧ (s.ct S).eta = true ∧
                  (s.atoms.lvls ls).length = (s.ct S).nlps ∧
                  (headArgs2 s w).2.length = t.numParams ∧ (s.ct tc).kind = 5 ∧
                  (s.atoms.lvls ls).length = (s.ct tc).nlps :=
                ⟨by rw [hkind, hf]; rfl, by rw [heta]; exact hA.1, by rw [hnlps]; exact hA.2.1,
                  hA.2.2, by rw [hkc, hfc]; rfl, by rw [hcn]; exact hB⟩
              rw [ite_eq_left hcond] at hU
              rcases peelN_spec hI t.numParams (s.ct tc).ty cvC.type ⟨hty, htyN⟩ with
                ⟨n', e', hp2, hp1, hNR⟩ | ⟨hp2, hp1⟩
              · obtain ⟨-, -, -, hcl, -, -⟩ := hct.wf.consts _ (Env.find?_mem hfc)
                simp only [ConstantInfo.toConstantVal] at hcl
                have hbb := ConLeche.Model.Rules.looseBVarsBounded_peelPis _ hcl hp1
                rw [Nat.zero_add] at hbb
                refine .inl ⟨n', (s.ct tc).lps, ls, t.numFields, _, e', by rw [hU, hp2]; rfl, hls,
                  htas, hNR, by rw [hA.2.2]; exact hbb, ?_⟩
                unfold unitShapeM; rw [eW]
                simp only [hf, hft, List.length_map, ite_eq_left hA, hfc, ite_eq_left hB, hp1, hclps]
              · refine .inr ⟨by rw [hU, hp2]; rfl, ?_⟩
                unfold unitShapeM; rw [eW]
                simp only [hf, hft, List.length_map, ite_eq_left hA, hfc, ite_eq_left hB, hp1]
            | _ =>
              refine .inr ⟨?_, ?_⟩
              · rw [hU]
                refine ite_eq_right fun h => ?_
                have h5 := h.2.2.2.2.1
                rw [hkc, hfc] at h5
                exact absurd h5 (by simp [kindOf])
              · unfold unitShapeM; rw [eW]
                simp only [hf, hft, List.length_map, ite_eq_left hA, hfc]
    | _ =>
      exact .inr ⟨hno (by rw [hkind, hf]; simp [kindOf]), by
        unfold unitShapeM; rw [eW]; simp only [hf]⟩

/-! ## The frame of the parameters -/

/-- `inst_mk(lps, us)` and the frame of this instance over the given slots. -/
def instFrame (io : InstOps) (ps : List Name) (ls : Nat) (slots : List Nat) : M Nat := fun s =>
  match io.instMk s.atoms ps ls with
  | .ok (i, a') => internF ⟨i, slots⟩ { s with atoms := a' }
  | .error e => .error e

theorem sim_instFrame {io : InstOps} (hio : io.OK) {ps : List Name} {ls : Nat} {xs : List Nat}
    {Xs : List Val} {us : List Level} :
    Sim env tr (fun s => ls < s.atoms.nls ∧ s.atoms.lvls ls = us ∧ VRs s xs Xs)
      (K.lift (instFrame io ps ls xs))
      (Pure.pure (⟨Inst.mk' ps us, Xs⟩ : Frame) : NM.M St Frame) FR := by
  refine Sim.lift fun s f s' hI hp hm => ?_
  obtain ⟨hls, hus, hxs⟩ := hp
  unfold instFrame at hm
  split at hm
  · rename_i i a' hi
    obtain ⟨hx, hin, hinst, hinj⟩ := hio.instMk _ _ _ _ _ hls hi
    obtain ⟨hle1, hwf1⟩ := hI.wf.setAtoms hx
    obtain ⟨hle2, hwf2, hf, ha, -, hv⟩ :=
      internF_spec (fr := ⟨i, xs⟩) hwf1 hin (fun x hx' => (hxs.1 x hx').2)
        (NoTrail.of_pos fun x hx' => (hxs.1 x hx').1) hm
    have hc : s'.c = s.c := internF_c (s := { s with atoms := a' }) hm
    have hle := hle1.trans hle2
    refine ⟨hle, hwf2, hI.cok.mono hI.wf hle hc, by rw [ha]; exact hinj hI.inj, by rw [hc],
      by rw [hc], hI.cov.plain hI.wf hle (Plain.of_vals hv), lt_of_get hf, ?_⟩
    rw [absF_of hf, ha]
    show Frame.mk (a'.inst i) (xs.map (absV s')) = _
    rw [hinst, hus, List.map_congr_left fun v hv' => absV_le' hI.wf hle (hxs.1 v hv').2, hxs.2]
  · exact nomatch hm

/-! ## `unit_like` -/

/-- **`unit_like`** (`14_cv.pk`) over its fuel: the type is reduced; a `∀` is entered under a
fresh variable; otherwise the head must be an η family at its parameters (`unitHead`), and each
field of its constructor, read off the constructor's type at the parameters, is a proposition
type or unit-like. -/
def unitLike2 (io : InstOps) (ops : AtomOps) (cmp : LvlCmp) (k : Nat) (wh2 : Nat → K Nat)
    (infp2 : Nat → K (T2 × Pend2)) : Nat → Nat → K Bool
  | 0, _ => pure false
  | f + 1, t =>
    wh2 t >>= fun w =>
      K.read (fun s => (piKids s w, vdOf s w)) >>= fun q =>
        match q.1 with
        | some (d, b, pf) =>
          K.lift (domM ops k (.val w) d pf) >>= fun dom =>
            K.lift (fresh2 q.2 dom) >>= fun x =>
              piCod2 ops k b pf x >>= fun cod => unitLike2 io ops cmp k wh2 infp2 f cod
        | none =>
          K.read (fun s => unitHead s w) >>= fun h =>
            match h with
            | none => pure false
            | some (body, lps, ls, nf, targs) =>
              unitMemo2 w (K.lift (atomM fun a => io.instMk a lps ls) >>= fun inst =>
              K.lift (frBuild body inst targs) >>= fun fe =>
                K.lift (eval ops false k body fe) >>= fun tele =>
                  unitFields2 ops k (fun dom =>
                    propType2 cmp wh2 infp2 dom >>= fun r =>
                      match r with
                      | true => pure true
                      | false => unitLike2 io ops cmp k wh2 infp2 f dom) nf tele)

/-- **`unit_like` is L1's `unitLikeS`**, at every fuel. -/
theorem sim_unitLike {io : InstOps} {ops : AtomOps} {cmp : LvlCmp} (hops : ops.OK)
    (hk : ops.KeepsInj) (hio : io.OK) (hcmp : cmp.OK) {k : Nat} {wh2 : Nat → K Nat}
    {whS : Val → NM.M St Val} (hwh : RedSim env tr wh2 whS) {infp2 : Nat → K (T2 × Pend2)}
    {infpS : Val → NM.M St (TVal × Pend)} (hinf : InfPSim env tr infp2 infpS) :
    ∀ f : Nat, PrfSim env tr (unitLike2 io ops cmp k wh2 infp2 f)
      (unitLikeS (unitMemoS (Policy.trace tr)) env whS (dropOg infpS) f)
  | 0 => fun t T => by
    rw [unitLike2, unitLikeS]
    exact Sim.pure fun _ _ _ => rfl
  | f + 1 => fun t T => by
    have ih := sim_unitLike (k := k) hops hk hio hcmp hwh hinf f
    rw [unitLike2, unitLikeS_succ]
    refine Sim.fix fun s0 hI0 ht => ?_
    refine Sim.bindF ((hwh t T).pre (by rintro s - rfl; exact ht)) fun w W s1 hI1 hle1 hw => ?_
    refine Sim.readL fun s1' _ hs => ?_
    subst hs
    dsimp only
    rcases piKids_spec hI1 hw with ⟨pd, pb, pf, ty, b, fr, hk1, rfl, hcp, hnd, hnb, hf⟩ | ⟨hk1, hne⟩
    · rw [hk1, hw.vd, show (Val.pi ty b fr.inst fr.slots).vd = vds fr.slots from by rw [Val.vd]]
      dsimp only
      obtain ⟨hcd, ⟨dom, hdom⟩, hbody⟩ := pi_evals hI1 hnd hnb hcp
      obtain ⟨hcb, cod, hcod⟩ := hbody (fresh (vds fr.slots) dom) rfl
      have hvd : dom.vd ≤ vds fr.slots := eval_vd hdom
      have he : unitLikeBodyS (unitMemoS (Policy.trace tr)) env whS (dropOg infpS)
          (unitLikeS (unitMemoS (Policy.trace tr)) env whS (dropOg infpS) f)
          (.pi ty b fr.inst fr.slots) = unitLikeS (unitMemoS (Policy.trace tr)) env whS (dropOg infpS) f cod := by
        rw [unitLikeBodyS, show (⟨fr.inst, fr.slots⟩ : Frame) = fr from rfl, hdom]
        dsimp only
        rw [hcod]
      refine Sim.eqS he ?_
      refine Sim.bindLF (b := dom) (R := VR) ((sim_domP hops hk hcd hdom).pre (by
        rintro s - rfl; exact ⟨hk1, hnd, hf⟩)) fun d s2 hI2 hle2 hd => ?_
      refine Sim.bindLF (R := VR) ((sim_fresh2 (l := vds fr.slots) (D := dom)).pre (by
        rintro s - rfl; exact hd)) fun x s3 hI3 hle3 hx => ?_
      rw [Nat.max_eq_left hvd] at hx
      have hle13 := hle2.trans hle3
      refine Sim.bindLF (b := cod) (R := VR) ((sim_piCod hops hk hcb hcod).pre (by
        rintro s - rfl
        exact ⟨hnb.mono hI1.wf hle13, hf.mono hI1.wf hle13, hx⟩)) fun c s4 hI4 hle4 hc => ?_
      exact (ih c cod).pre (by rintro s - rfl; exact hc)
    · rw [hk1, unitLikeBodyS_other hne]
      dsimp only
      refine Sim.readLT fun s1'' _ hs hct _ => ?_
      subst hs
      rcases unitHead_spec hI1 hct hw with
        ⟨body, lps, ls, nf, targs, Body, hq, hls, htas, hNR, hbb, hS⟩ | ⟨hq, hS⟩
      case inr =>
        rw [hq]
        refine Sim.eqS (mS' := Pure.pure false) (by unfold unitLikeTailS; rw [hS]) ?_
        exact Sim.pure fun _ _ _ => rfl
      rw [hq]
      dsimp only
      have hd : ∀ x ∈ (targs.map (absV s1'')).reverse, x.isDummy = false := by
        intro x hx
        obtain ⟨id, hid, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
        exact hI1.wf.absV_ne_dummy (htas id hid).1 (htas id hid).2
      have hcov : Covers Body (targs.map (absV s1'')).reverse :=
        Covers.of_bounded hbb (by simp) hd
      have hFv : Body.hasFvar = false := by rw [← hNR.2]; exact absN_noFvar hI1.wf.nodes _
      obtain ⟨Tl, hTl⟩ := eval_total
        (fr := ⟨Inst.mk' lps (s1''.atoms.lvls ls), (targs.map (absV s1'')).reverse⟩) hcov hFv
      refine Sim.eqS (mS' := unitMemoS (Policy.trace tr) W (unitFieldsS (fun dom =>
          propTypeS whS (dropOg infpS) dom >>= fun r =>
            match r with
            | true => pure true
            | false => unitLikeS (unitMemoS (Policy.trace tr)) env whS (dropOg infpS) f dom) nf Tl)) (by
        unfold unitLikeTailS; rw [hS, hTl]; rfl) ?_
      refine sim_unitMemo hw ?_
      refine Sim.bindLF (b := Inst.mk' lps (s1''.atoms.lvls ls)) (R := fun s i I => i < s.atoms.nin ∧ s.atoms.inst i = I)
        (sim_atom fun s i a' hI hs hm => ?_) fun inst s2 hI2 hle2 hin => ?_
      · subst hs
        obtain ⟨hx, hin, hinst, hinj⟩ := hio.instMk _ _ _ _ _ hls hm
        exact ⟨hx, hinj hI.inj, hin, hinst⟩
      refine Sim.bindLF
        (b := trimFor Body (⟨Inst.mk' lps (s1''.atoms.lvls ls), (targs.map (absV s1'')).reverse⟩ : Frame))
        (R := FR) ((sim_frBuild (I := Inst.mk' lps (s1''.atoms.lvls ls)) (Vs := targs.map (absV s1''))).pre (by
          rintro s - rfl
          exact ⟨hNR.mono hI1.wf hle2, hin, fun v hv => (htas v hv).mono hle2, by
            rw [List.map_congr_left fun v hv => absV_le' hI1.wf hle2 (htas v hv).2]⟩)) fun fe s3 hI3 hle3 hfe => ?_
      refine Sim.bindLF (b := Tl) (R := VR) ((sim_evalP hops hk (trimFor_covers hcov) (by rw [eval_trim]; exact hTl)).pre (by
          rintro s - rfl; exact ⟨hNR.mono hI1.wf (hle2.trans hle3), hfe⟩)) fun tele s4 hI4' hle4' htl => ?_
      refine (sim_unitFields hops hk (fun d D => ?_) nf tele Tl).pre (by
        rintro s - rfl; exact htl)
      refine Sim.fix fun s4 hI4 hd4 => ?_
      refine Sim.bindF ((sim_propType hcmp hwh hinf d D).pre (by rintro s - rfl; exact hd4))
        fun r r' s5 hI5 hle5 hr => ?_
      subst hr
      cases r' with
      | true => exact Sim.pure fun _ _ _ => rfl
      | false => exact (ih d D).pre (by rintro s - rfl; exact hd4.mono hI4.wf hle5)

/-! ## The rule -/

/-- `unit_rule`'s neutrality test: not a λ or thunk row, and an application only at a constant,
variable, projection, sort or literal head (L1's `neutTag`). -/
def neut2 (s : State) (a : Nat) : Bool :=
  if (rowD s a).kind = 5 ∨ (rowD s a).kind = 9 then false
  else if (rowD s a).kind = 7 then
    decide ((rowD s (headArgs2 s a).1).kind = 3 ∨ (rowD s (headArgs2 s a).1).kind = 4 ∨
      (rowD s (headArgs2 s a).1).kind = 8 ∨ (rowD s (headArgs2 s a).1).kind = 1 ∨
      (rowD s (headArgs2 s a).1).kind = 2)
  else true

theorem neut2_spec {s : State} (hI : Inv s) {a : Nat} {X : Val} (ha : VR s a X) :
    neut2 s a = X.neutTag := by
  obtain ⟨eX, hh, -⟩ := headArgs2_spec hI ha
  have h1 : kindV X.headArgs.1 = (rowD s (headArgs2 s a).1).kind := by
    rw [eX]; exact VR.kind hI ⟨hh, rfl⟩
  rw [neutTag_kind, h1, VR.kind hI ha]
  rfl

/-- **`unit_rule`** (`14_cv.pk`): at a known type, `unit_like` of it; otherwise the cheap
pre-test at a neutral left side, then `unit_like` of the full type of the left side (not a
λ-type) and the check of the right side against it. -/
def unitRule2 (ul2 : Nat → K Bool) (infp2 : Nat → K (T2 × Pend2)) (chk2 : T2 → Nat → K Bool)
    (infio2 : Nat → K Nat) (a b : Nat) : Option Nat → K Bool
  | some t => ul2 t
  | none =>
    K.read (fun s => neut2 s a) >>= fun nt =>
      (if nt = true then infio2 a >>= fun t => ul2 t else pure true) >>= fun p =>
        match p with
        | false => pure false
        | true =>
          dropP2 infp2 a >>= fun Ta =>
            K.read (fun s => tyQ s Ta) >>= fun q =>
              match q with
              | .val ta =>
                ul2 ta >>= fun r =>
                  match r with
                  | true => dropP2 infp2 b >>= fun Tb => chk2 Tb ta
                  | false => pure false
              | .lam _ _ _ => pure false
              | .bad => K.fail .internal

/-- **`unit_rule` is L1's `unitRuleS`**, for every unit-like test, inference and check that
simulate. -/
theorem sim_unitRule {ul2 : Nat → K Bool} {ulS : Val → NM.M St Bool}
    (hul : PrfSim env tr ul2 ulS) {infp2 : Nat → K (T2 × Pend2)}
    {infpS : Val → NM.M St (TVal × Pend)} (hinf : InfPSim env tr infp2 infpS)
    {chk2 : T2 → Nat → K Bool} {chkS : Val → TVal → Val → NM.M St Bool}
    (hchk : ChkSim env tr chk2 chkS) {infio2 : Nat → K Nat} {infvS : Val → NM.M St Val}
    (hio : IoSim env tr infio2 infvS) :
    TCvSim env tr (unitRule2 ul2 infp2 chk2 infio2) (unitRuleS ulS (dropOg infpS) chkS infvS) := by
  intro a b A X Y T
  cases A with
  | some t =>
    refine Sim.fix fun s0 hI0 hp => ?_
    obtain ⟨hA1, rfl⟩ := hp.2.2
    exact (hul t (absV s0 t)).pre (by rintro s - rfl; exact ⟨hA1 t rfl, rfl⟩)
  | none =>
    show Sim env tr _ (K.read (fun s => neut2 s a) >>= _) _ _
    refine Sim.readL fun s0 hI0 hp => ?_
    obtain ⟨ha, hb, -, rfl⟩ := hp
    show Sim env tr _ _ (unitPreS ulS infvS X >>= _) _
    have hpre : Sim env tr (fun s => s = s0)
        (if neut2 s0 a = true then infio2 a >>= fun t => ul2 t else pure true)
        (unitPreS ulS infvS X) BR := by
      unfold unitPreS
      rw [neut2_spec hI0 ha]
      by_cases hn : X.neutTag = true
      · rw [ite_eq_left hn, ite_eq_left hn]
        exact Sim.bind ((hio a X).pre (by rintro s - rfl; exact ha)) fun t Tt =>
          (hul t Tt).pre fun s _ h => h.1
      · rw [ite_eq_right hn, ite_eq_right hn]
        exact Sim.pure fun _ _ _ => rfl
    refine Sim.bindF hpre fun p p' s1 hI1 hle1 hp => ?_
    subst hp
    cases p' with
    | false => exact Sim.pure fun _ _ _ => rfl
    | true =>
      dsimp only
      refine Sim.bindF ((hinf.dropP a X).pre (by rintro s - rfl; exact ha.mono hI0.wf hle1))
        fun Ta TXa s2 hI2 hle2 hTa => ?_
      refine Sim.readL fun s2' _ hs => ?_
      subst hs
      cases Ta with
      | val ta =>
        obtain ⟨hta, rfl⟩ := hTa
        show Sim env tr _ (ul2 ta >>= _) (ulS (absV s2' ta) >>= _) _
        refine Sim.bindF ((hul ta _).pre (by rintro s - rfl; exact ⟨hta, rfl⟩))
          fun r r' s3 hI3 hle3 hr => ?_
        subst hr
        cases r' with
        | false => exact Sim.pure fun _ _ _ => rfl
        | true =>
          dsimp only
          have hle03 := (hle1.trans hle2).trans hle3
          refine Sim.bindF ((hinf.dropP b Y).pre (by
            rintro s - rfl; exact hb.mono hI0.wf hle03)) fun Tb TXb s4 hI4 hle4 hTb => ?_
          exact (hchk Tb ta Y TXb (absV s2' ta)).pre (by
            rintro s - rfl
            exact ⟨hTb, VR.mono hI2.wf (hle3.trans hle4) ⟨hta, rfl⟩⟩)
      | lamTy n f =>
        rcases tyQ_lam hI2 hTa with ⟨d1, b1, ty₁, bd₁, fr₁, hq1, rfl, -⟩ | hq1
        · rw [hq1]; exact Sim.pure fun _ _ _ => rfl
        · rw [hq1]; exact Sim.fail

end

end NM.L2

#print axioms NM.L2.unitHead_spec
#print axioms NM.L2.sim_unitLike
#print axioms NM.L2.sim_unitRule
