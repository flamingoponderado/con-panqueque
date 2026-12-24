import ConPanqueque.NM.L2.UnitLike

/-!
# NM/L2/Iota: ι on the flat stores (U4e-5)

`iota` of `12_red.pk` (`:656-711` at nm-pancake ab85d44) before its final `apply_all`, against
L1's `iotaFireS` (`NM/S/Iota`):

* `frBuild`, `sim_frBuild`: `fr_build(inst, vs, len, n)` (`10_store.pk:283-313`): the frame of
  an instance id over explicit bindings, trimmed for the node.
* `iotaTailS`, `iotaBodyS`, `iotaFireS_eq`: the L1 text in pieces.
* `iotaRule`, `iotaRule_spec`: the tests on the prepared major: a constant head whose row is a
  constructor, the rule of that constructor by id (`RulesR.find`), the argument count.
* `iota2`, **`sim_iota`**: the step over two parameters, the preparation of the major
  (`PrepSim`) and the certificates (`CertsSim`).

The columns it reads beyond those of the earlier units: `CF_ISK` (`CEnt.isk`, `CtOK'.isk`), and
per rule `RFIRE`, `RLVLS` and the pins (`RuleEnt.fire`, `.lvls`, `.pins`; `FireR` inside
`RulesR`).  One level service is new: `InstOps.lparams` (the level list of a constructor's
parameters at the recursor's instance: `lv_mk(L_PARAM, …)`, `linst`, `ll_mk`, `:683-691`).
-/

namespace NM.L2
open ConLeche ConLeche.Rules

section
variable {env : Env} {tr : Nat → Option Snap} {σ : Type}

/-- `iota` of `12_red.pk` before its final `apply_all`, over the two reductions: the recursor,
its level list and the spine; the reduct and the arguments left. -/
abbrev IotaFn : Type :=
  (Nat → K Nat) → (Nat → K Nat) → Nat → Nat → List Nat → K (Option (Nat × List Nat))

/-! ## `fr_build` -/

/-- **`fr_build(inst, vs, len, n)`**: the frame of the instance `i` (dropped when the node has
no level parameter) over the bindings `vs` (outermost first), trimmed for the node `n`. -/
def frBuild (n i : Nat) (vs : List Nat) : M Nat := fun s =>
  match s.nodes[n]? with
  | some e => internF ⟨if e.lp then i else 0, trimGoI e.mask 0 vs.reverse⟩ s
  | none => .error .internal

theorem sim_frBuild {n i : Nat} {vs : List Nat} {e : Expr} {I : Inst} {Vs : List Val} :
    Sim env tr (fun s => NR s n e ∧ (i < s.atoms.nin ∧ s.atoms.inst i = I) ∧ VRs s vs Vs)
      (K.lift (frBuild n i vs)) (Pure.pure (trimFor e ⟨I, Vs.reverse⟩) : NM.M St Frame) FR := by
  refine Sim.lift fun s f s1 hI hp h => ?_
  obtain ⟨⟨hn, hne⟩, ⟨hi, hiI⟩, hvs, hvse⟩ := hp
  obtain ⟨en, hen⟩ := get_of_lt hn
  unfold frBuild at h
  simp only [hen] at h
  have h0 : 0 < s.vals.size := lt_of_get hI.wf.v0
  have hin : (if en.lp = true then i else 0) < s.atoms.nin := by
    split
    · exact hi
    · exact hI.wf.atoms.nin
  have hall : ∀ x ∈ vs.reverse, x < s.vals.size := fun x hx =>
    (hvs x (List.mem_reverse.mp hx)).2
  obtain ⟨hle, hwf1, hf, hat, -, hv⟩ := internF_spec hI.wf hin (fun x hx => by
    rcases trimGoI_mem hx with rfl | hx
    · exact h0
    · exact hall x hx) h
  have hc : s1.c = s.c := internF_c h
  refine ⟨hle, hwf1, hI.cok.mono hI.wf hle hc, hat ▸ hI.inj, by rw [hc], by rw [hc],
    hI.cov.plain hI.wf hle (Plain.of_vals hv), lt_of_get hf, ?_⟩
  have hmap : (trimGoI en.mask 0 vs.reverse).map (absV s1) =
      trimGo en.mask 0 (vs.reverse.map (absV s)) := by
    rw [trimGoI_map hwf1.absV_zero _ 0 fun x hx hx0 =>
      hwf1.absV_ne_dummy (Nat.pos_of_ne_zero hx0) (hle.vlt (hall x hx))]
    rw [List.map_congr_left fun x hx => absV_le' hI.wf hle (hall x hx)]
  rw [absF_of hf, hat]
  unfold trimFor
  simp only [hmap, List.map_reverse]
  rw [← hne, ← hI.wf.nodes.mask n en hen, ← hI.wf.nodes.lp n en hen, hvse]
  cases en.lp <;> simp [hI.wf.atoms.inst0, hiI]

/-! ## The L1 text in pieces -/

/-- L1's `iotaFireS` from the family test on: `iota_case3`, the certificates, the reduct. -/
def iotaBodyS (O : OracleS σ) (rc : Expr → Frame → NM.M σ Unit) (wc : Val → NM.M σ Val)
    (cv : ConstantVal) (mI rP : Nat) (isK : Bool) (us : List Level) (all : List Val)
    (cvj : ConstantVal) (cnP : Nat) (cT : Name) (usj : List Level) (margs : List Val)
    (rl : RecRule) : NM.M σ (Option (Val × List Val)) :=
  O.case3 isK cT (fireLevels rl cv.levelParams us cvj.levelParams) >>= fun c3 =>
    (if c3 then iotaCertsS O wc rl cv mI rP us cvj cnP usj (all.take (mI + 1)) margs
      else pure true) >>= fun ok =>
      match ok with
      | false => pure none
      | true =>
        match NM.eval (rl.rhs.lamBody (rP + rl.nfields))
            (trimFor (rl.rhs.lamBody (rP + rl.nfields)) ⟨Inst.mk' cv.levelParams us,
              (all.take rP ++ margs.drop cnP).reverse⟩) with
        | none => M.fail
        | some r =>
          rc (rl.rhs.lamBody (rP + rl.nfields))
            (trimFor (rl.rhs.lamBody (rP + rl.nfields)) ⟨Inst.mk' cv.levelParams us,
              (all.take rP ++ margs.drop cnP).reverse⟩) >>= fun _ =>
          pure (some (r, all.drop (mI + 1)))

/-- L1's `iotaFireS` after the preparation of the major. -/
def iotaTailS (O : OracleS σ) (env : Env) (rc : Expr → Frame → NM.M σ Unit)
    (wc : Val → NM.M σ Val) (cv : ConstantVal) (mI rP : Nat) (isK : Bool) (rules : List RecRule)
    (us : List Level) (all : List Val) (major : Val) : NM.M σ (Option (Val × List Val)) :=
  match major.headArgs with
  | (.const cj usj, margs) =>
    match env.find? cj, rules.find? (fun r' => r'.ctor == cj) with
    | some (.ctorInfo cvj cnP _ cT), some rl =>
      if margs.length ≠ cnP + rl.nfields then pure none
      else iotaBodyS O rc wc cv mI rP isK us all cvj cnP cT usj margs rl
    | _, _ => pure none
  | _ => pure none

theorem iotaFireS_eq {O : OracleS σ} {tk : NM.M σ Unit} {rc : Expr → Frame → NM.M σ Unit}
    {wc prep : Val → NM.M σ Val} {c : Name} {us : List Level} {all : List Val}
    {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hrec : env.find? c = some (.recInfo cv mI rP isK rules)) :
    iotaFireS O env tk rc wc prep c us all =
      tk >>= fun _ =>
        if us.length ≠ cv.levelParams.length ∨
            (Expr.peelPis (mI + 1) cv.type).isSome = false then pure none
        else
          match all[mI]? with
          | none => pure none
          | some major0 =>
            prep major0 >>= fun major => iotaTailS O env rc wc cv mI rP isK rules us all major := by
  unfold iotaFireS
  simp only [hrec]
  rfl

theorem iotaTailS_head {O : OracleS σ} {rc : Expr → Frame → NM.M σ Unit}
    {wc : Val → NM.M σ Val} {cv : ConstantVal} {mI rP : Nat} {isK : Bool}
    {rules : List RecRule} {us : List Level} {all : List Val} {X : Val}
    (h : kindV X.headArgs.1 ≠ 3) :
    iotaTailS O env rc wc cv mI rP isK rules us all X = pure none := by
  unfold iotaTailS
  generalize X.headArgs = p at h
  obtain ⟨H, xs⟩ := p
  cases H <;> first | rfl | exact absurd rfl h

/-! ## The tests on the prepared major -/

/-- **The tests of `iota` on the prepared major** (`12_red.pk:666-678`): the head is a constant
whose row is a constructor, the recursor has a rule for it (searched by constructor id), and
the major has exactly the constructor's parameters and the rule's fields.  The constructor's
id, its level list, the arguments, the rule and the constructor's row. -/
def iotaRule (s : State) (e : CEnt) (major : Nat) :
    Option (Nat × Nat × List Nat × RuleEnt) :=
  match rowD s (headArgs2 s major).1 with
  | .const cj lsj =>
    match e.rules.find? (fun re => re.ctor == cj) with
    | some re =>
      if (s.ct cj).kind = 5 ∧ (headArgs2 s major).2.length = (s.ct cj).cnp + re.nfields then
        some (cj, lsj, (headArgs2 s major).2, re)
      else none
    | none => none
  | _ => none

/-- **The tests are L1's**: where they pass, the rest of `iotaFireS` is `iotaBodyS` at the
constructor and the rule. -/
theorem iotaRule_spec {s : State} (hI : Inv s) (hct : CtOK env s) {c : Nat} {cv : ConstantVal}
    {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hrec : env.find? (s.atoms.name c) = some (.recInfo cv mI rP isK rules)) {major : Nat}
    {X : Val} (hm : VR s major X) (O : OracleS St) (rc : Expr → Frame → NM.M St Unit)
    (wc : Val → NM.M St Val) (us : List Level) (all : List Val) :
    (∃ cj lsj margs re cvj cnP cnF cT rl,
        iotaRule s (s.ct c) major = some (cj, lsj, margs, re) ∧
        env.find? (s.atoms.name cj) = some (.ctorInfo cvj cnP cnF cT) ∧ rl ∈ rules ∧
        (re.nfields = rl.nfields ∧ re.body < s.nodes.size ∧
          absN s.atoms s.nodes re.body = rl.rhs.lamBody (rP + rl.nfields) ∧
          FireR s.atoms s.nodes re rl) ∧
        margs.length = cnP + rl.nfields ∧ lsj < s.atoms.nls ∧ (∀ x ∈ margs, VOK s x) ∧
        iotaTailS O env rc wc cv mI rP isK rules us all X =
          iotaBodyS O rc wc cv mI rP isK us all cvj cnP cT (s.atoms.lvls lsj)
            (margs.map (absV s)) rl) ∨
      (iotaRule s (s.ct c) major = none ∧
        iotaTailS O env rc wc cv mI rP isK rules us all X = pure none) := by
  obtain ⟨eX, hh, has⟩ := headArgs2_spec hI hm
  obtain ⟨r, hr⟩ := get_of_lt hh.2
  have hkd := kind_abs hI.wf hr
  unfold iotaRule
  rw [rowD_of hr]
  by_cases h3 : r.kind = 3
  case neg =>
    exact .inr ⟨by cases r <;> first | rfl | exact absurd rfl h3,
      iotaTailS_head (by rw [eX, hkd]; exact h3)⟩
  obtain ⟨cj, lsj, rfl⟩ := row_const_of_kind h3
  rw [absV_const hI.wf hr] at eX
  have hls : lsj < s.atoms.nls := hI.wf.rows _ _ hr
  have hkind := hct.kind cj
  obtain ⟨-, -, -, -, -, hrules⟩ := hct.recr c cv mI rP isK rules hrec
  have hfind := RulesR.find hI.inj (cj := cj) hrules
  dsimp only
  cases h1 : (s.ct c).rules.find? (fun re => re.ctor == cj) with
  | none =>
    cases h2 : rules.find? (fun r' => r'.ctor == s.atoms.name cj) with
    | some rl => rw [h1, h2] at hfind; exact hfind.elim
    | none =>
      refine .inr ⟨rfl, ?_⟩
      unfold iotaTailS; rw [eX]
      cases hf : env.find? (s.atoms.name cj) with
      | none => simp only [hf]
      | some ci => cases ci <;> simp only [hf, h2]
  | some re =>
    cases h2 : rules.find? (fun r' => r'.ctor == s.atoms.name cj) with
    | none => rw [h1, h2] at hfind; exact hfind.elim
    | some rl =>
      rw [h1, h2] at hfind
      obtain ⟨-, hnf, hbody⟩ := hfind
      dsimp only
      by_cases h5 : (s.ct cj).kind = 5
      case neg =>
        refine .inr ⟨ite_neg' (fun h => h5 h.1) _ _, ?_⟩
        unfold iotaTailS; rw [eX]
        cases hf : env.find? (s.atoms.name cj) with
        | none => simp only [hf]
        | some ci =>
          cases ci <;> first
            | exact absurd (by rw [hkind, hf]; rfl) h5
            | simp only [hf]
      obtain ⟨cvj, cnP, cnF, cT, hf⟩ := kindOf_eq_five.mp (hkind ▸ h5)
      obtain ⟨hnp, -, -⟩ := hct.ctor cj cvj cnP cnF cT hf
      by_cases hl : (headArgs2 s major).2.length = cnP + rl.nfields
      · refine .inl ⟨cj, lsj, _, re, cvj, cnP, cnF, cT, rl,
          ite_pos' ⟨h5, by rw [hnp, hnf]; exact hl⟩ _ _, hf, List.mem_of_find?_eq_some h2,
          ⟨hnf, hbody⟩, hl, hls, has, ?_⟩
        unfold iotaTailS; rw [eX]
        simp only [hf, h2, List.length_map, hl, ne_eq, not_true_eq_false, ↓reduceIte]
      · refine .inr ⟨ite_neg' (fun h => hl (by rw [← hnp, ← hnf]; exact h.2)) _ _, ?_⟩
        unfold iotaTailS; rw [eX]
        simp only [hf, h2, List.length_map, ne_eq, hl, not_false_eq_true, ↓reduceIte]

/-! ## The step, over the preparation of the major and the certificates -/

/-- The preparation of the major simulates L1's `prepareMajorS`. -/
def PrepSim (env : Env) (tr : Nat → Option Snap) (O : OracleS St) (wcS whS : Val → NM.M St Val)
    (prep2 : Nat → Nat → K Nat) : Prop :=
  ∀ c v N X, Sim env tr (fun s => s.atoms.name c = N ∧ VR s v X) (prep2 c v)
    (prepareMajorS O env wcS whS N X) VR

/-- The certificates simulate L1's `iotaCertsS`: for the rule row `re` of the recursor `c`
against the stored rule `rl`, the constructor `cj` at the level list `lsj`, the instance `i` of
the recursor's parameters, the comparand levels `cmpl`, the recursor's spine up to the major
and the major's arguments. -/
def CertsSim (env : Env) (tr : Nat → Option Snap) (O : OracleS St) (wcS : Val → NM.M St Val)
    (certs2 : RuleEnt → Nat → Nat → Nat → Nat → Nat → List Nat → List Nat → K Bool) : Prop :=
  ∀ (re : RuleEnt) (c cj i lsj cmpl : Nat) (args margs : List Nat) (rl : RecRule)
    (cv : ConstantVal) (mI rP : Nat) (isK : Bool) (rules : List RecRule) (us : List Level)
    (cvj : ConstantVal) (cnP cnF : Nat) (cT : Name) (usj : List Level) (Args Margs : List Val),
    Sim env tr (fun s =>
        env.find? (s.atoms.name c) = some (.recInfo cv mI rP isK rules) ∧ rl ∈ rules ∧
        FireR s.atoms s.nodes re rl ∧
        env.find? (s.atoms.name cj) = some (.ctorInfo cvj cnP cnF cT) ∧
        (i < s.atoms.nin ∧ s.atoms.inst i = Inst.mk' cv.levelParams us) ∧
        (lsj < s.atoms.nls ∧ s.atoms.lvls lsj = usj) ∧
        (cmpl < s.atoms.nls ∧
          s.atoms.lvls cmpl = fireLevels rl cv.levelParams us cvj.levelParams) ∧
        us.length = cv.levelParams.length ∧ VRs s args Args ∧ Args.length = mI + 1 ∧
        VRs s margs Margs ∧ Margs.length = cnP + rl.nfields)
      (certs2 re c cj i lsj cmpl args margs)
      (iotaCertsS O wcS rl cv mI rP us cvj cnP usj Args Margs) BR

/-- **`iota`** before its final `apply_all` (`12_red.pk:656-708`): the budget, the tests on the
recursor's row and the spine, the major prepared, the rule, the instance and the comparand
levels, `iota_case3`, the certificates where it asks for them, and the rule body evaluated (by
the copy of `eval` that writes no origin) under the frame of the leading arguments and the
fields. -/
def iota2 (ops : AtomOps) (io : InstOps) (k : Nat) (o : Orc6) (prep2 : Nat → Nat → K Nat)
    (certs2 : RuleEnt → Nat → Nat → Nat → Nat → Nat → List Nat → List Nat → K Bool)
    (c ls : Nat) (args : List Nat) : K (Option (Nat × List Nat)) :=
  K.read (fun s => (s.ct c, (s.atoms.lvls ls).length)) >>= fun q =>
    if q.1.kind = 6 then
      tick2 >>= fun _ =>
        if q.2 ≠ q.1.nlps ∨ q.1.arity < q.1.mi + 1 then pure none
        else
          match args[q.1.mi]? with
          | none => pure none
          | some major0 =>
            prep2 c major0 >>= fun major =>
              K.read (fun s => (iotaRule s q.1 major, s.ct)) >>= fun r =>
                match r.1 with
                | none => pure none
                | some (cj, lsj, margs, re) =>
                  K.lift (atomM fun a => io.instMk a q.1.lps ls) >>= fun i =>
                    K.lift (atomM fun a =>
                      if re.fire = 0 then io.lparams a (r.2 cj).lps i
                      else ops.lsinst a re.lvls i) >>= fun cmpl =>
                      o.case3 q.1.isk (r.2 cj).induct cmpl >>= fun c3 =>
                        (if c3 then certs2 re c cj i lsj cmpl (args.take (q.1.mi + 1)) margs
                          else pure true) >>= fun ok =>
                          match ok with
                          | false => pure none
                          | true =>
                            K.lift (frBuild re.body i
                              (args.take q.1.rp ++ margs.drop (r.2 cj).cnp)) >>= fun fr =>
                              K.hook (eval ops false k re.body fr) >>= fun r =>
                                pure (some (r, args.drop (q.1.mi + 1)))
    else pure none

theorem VRs.append {s : State} {as bs : List Nat} {As Bs : List Val} (ha : VRs s as As)
    (hb : VRs s bs Bs) : VRs s (as ++ bs) (As ++ Bs) :=
  ⟨fun v hv => (List.mem_append.mp hv).elim (ha.1 v) (hb.1 v), by
    rw [List.map_append, ha.2, hb.2]⟩

theorem VRs.nd {s : State} (hI : Inv s) {as : List Nat} {As : List Val} (h : VRs s as As) :
    ∀ x ∈ As, x.isDummy = false := by
  intro x hx
  rw [← h.2] at hx
  obtain ⟨id, hid, rfl⟩ := List.mem_map.mp hx
  exact hI.wf.absV_ne_dummy (h.1 id hid).1 (h.1 id hid).2

/-- **ι on the flat stores is L1's `iotaFireS`**, over a preparation of the major and
certificates that simulate. -/
theorem sim_iota {ops : AtomOps} {io : InstOps} (hops : ops.OK) (hk : ops.KeepsInj)
    (hio : io.OK) {k : Nat} {o : Orc6} {O : OracleS St} (ho : o.OK env tr O)
    {wcS whS : Val → NM.M St Val} {prep2 : Nat → Nat → K Nat}
    (hprep : PrepSim env tr O wcS whS prep2)
    {certs2 : RuleEnt → Nat → Nat → Nat → Nat → Nat → List Nat → List Nat → K Bool}
    (hcerts : CertsSim env tr O wcS certs2) (c ls : Nat) (args : List Nat) (N : Name)
    (us : List Level) (Args : List Val) :
    Sim env tr (fun s => s.atoms.name c = N ∧ (ls < s.atoms.nls ∧ s.atoms.lvls ls = us) ∧
        VRs s args Args) (iota2 ops io k o prep2 certs2 c ls args)
      (iotaFireS O env tick (rcS (Policy.trace tr)) wcS (prepareMajorS O env wcS whS N) N us
        Args) OptPR := by
  unfold iota2
  refine Sim.readLT fun s0 hI0 ⟨hN, ⟨hls, hus⟩, hargs⟩ hct0 _ => ?_
  have hkk := hct0.kind c
  rw [hN] at hkk
  dsimp only
  by_cases hk6 : (s0.ct c).kind = 6
  case neg =>
    rw [ite_neg' hk6, iotaFireS_not_rec (by rw [← hkk]; exact hk6)]
    exact Sim.pure fun _ _ _ => trivial
  rw [ite_pos' hk6]
  obtain ⟨cv, mI, rP, isK, rules, hrec⟩ := kindOf_eq_six.mp (hkk ▸ hk6)
  obtain ⟨hlps, hnlps, hmi, hrp, har, -⟩ := hct0.recr c cv mI rP isK rules (hN ▸ hrec)
  have hisk := hct0.isk c cv mI rP isK rules (hN ▸ hrec)
  rw [iotaFireS_eq hrec]
  refine Sim.bindF sim_tick fun _ _ s1 hI1 hle1 _ => ?_
  have har' : ((s0.ct c).arity < mI + 1) ↔ ((Expr.peelPis (mI + 1) cv.type).isSome = false) := by
    rw [← Bool.not_eq_true, ← har (mI + 1)]; omega
  simp only [hmi, hlps, hrp, hisk, hnlps, hus, har']
  by_cases hc : us.length ≠ cv.levelParams.length ∨
      (Expr.peelPis (mI + 1) cv.type).isSome = false
  · rw [ite_pos' hc, ite_pos' hc]
    exact Sim.pure fun _ _ _ => trivial
  rw [ite_neg' hc, ite_neg' hc]
  have hlen_us : us.length = cv.levelParams.length :=
    Classical.byContradiction fun h => hc (.inl h)
  have hget : Args[mI]? = (args[mI]?).map (absV s0) := by rw [← hargs.2, List.getElem?_map]
  rw [hget]
  cases hm0 : args[mI]? with
  | none => exact Sim.pure fun _ _ _ => trivial
  | some major0 =>
    have hmIlt : mI < args.length := (List.getElem?_eq_some_iff.mp hm0).1
    have hAlen : Args.length = args.length := by rw [← hargs.2, List.length_map]
    have hmaj : VR s0 major0 (absV s0 major0) := ⟨hargs.1 _ (List.mem_of_getElem? hm0), rfl⟩
    dsimp only [Option.map]
    refine Sim.bindF ((hprep c major0 N _).pre (by
      rintro s - rfl
      exact ⟨by rw [hle1.atoms.name]; exact hN, hmaj.mono hI0.wf hle1⟩))
      fun major Mj s2 hI2 hle2 hmj => ?_
    refine Sim.readL0 fun _ hct2 => ?_
    have hle02 := hle1.trans hle2
    have hN2 : s2.atoms.name c = N := by rw [hle02.atoms.name]; exact hN
    have hrec2 : env.find? (s2.atoms.name c) = some (.recInfo cv mI rP isK rules) := hN2 ▸ hrec
    rcases iotaRule_spec hI2 hct2 hrec2 hmj O (rcS (Policy.trace tr)) wcS us Args with
      ⟨cj, lsj, margs, re, cvj, cnP, cnF, cT, rl, hq, hf, hrl, ⟨hnf, hbl, hbody, hfire⟩, hlen,
        hlsj, hmas, hS⟩ | ⟨hq, hS⟩
    case inr =>
      rw [hle02.ct] at hq
      rw [hq, hS]
      exact Sim.pure fun _ _ _ => trivial
    rw [hle02.ct] at hq
    rw [hq, hS]
    dsimp only
    unfold iotaBodyS
    obtain ⟨hcnp, -, -⟩ := hct2.ctor cj cvj cnP cnF cT hf
    have hclps := hct2.clps cj cvj cnP cnF cT hf
    have hind := hct2.induct cj cvj cnP cnF cT hf
    simp only [hcnp, hclps]
    -- what the later states keep
    have hctx : ∀ s', Inv s' → s2.Le s' →
        env.find? (s'.atoms.name c) = some (.recInfo cv mI rP isK rules) ∧
        FireR s'.atoms s'.nodes re rl ∧
        env.find? (s'.atoms.name cj) = some (.ctorInfo cvj cnP cnF cT) ∧
        (lsj < s'.atoms.nls ∧ s'.atoms.lvls lsj = s2.atoms.lvls lsj) ∧
        VRs s' args Args ∧ VRs s' margs (margs.map (absV s2)) ∧
        s'.atoms.name (s2.ct cj).induct = cT ∧
        NR s' re.body (rl.rhs.lamBody (rP + rl.nfields)) := fun s' _ hle =>
      ⟨by rw [hle.atoms.name]; exact hrec2, hfire.mono hI2.wf hle,
        by rw [hle.atoms.name]; exact hf,
        ⟨Nat.lt_of_lt_of_le hlsj hle.atoms.nls, hle.atoms.lvls lsj hlsj⟩,
        hargs.mono hI0.wf (hle02.trans hle), VRs.mono hI2.wf hle ⟨hmas, rfl⟩,
        by rw [hle.atoms.name]; exact hind, NR.mono hI2.wf hle ⟨hbl, hbody⟩⟩
    -- the instance
    refine Sim.bindLF (b := ()) (R := fun s i _ => i < s.atoms.nin ∧
        s.atoms.inst i = Inst.mk' cv.levelParams us)
      (sim_atom fun s i a' hI hs hm => ?_) fun i s3 hI3 hle3 hi => ?_
    · subst hs
      obtain ⟨hx, hin, hinst, hinj⟩ :=
        hio.instMk _ _ _ _ _ (Nat.lt_of_lt_of_le hls hle02.atoms.nls) hm
      exact ⟨hx, hinj hI.inj, hin, by rw [hinst, hle02.atoms.lvls ls hls, hus]⟩
    -- the comparand levels
    refine Sim.bindLF (b := ()) (R := fun s l _ => l < s.atoms.nls ∧
        s.atoms.lvls l = fireLevels rl cv.levelParams us cvj.levelParams)
      (sim_atom fun s l a' hI hs hm => ?_) fun cmpl s4 hI4 hle4 hcm => ?_
    · subst hs
      have hfire3 := (hctx s hI hle3).2.1
      unfold FireR at hfire3
      unfold fireLevels recFireComparands
      cases hfr : rl.fire with
      | plain =>
        rw [hfr] at hfire3
        dsimp only at hfire3 ⊢
        rw [ite_pos' hfire3] at hm
        obtain ⟨hx, hl, hlv, hinj⟩ := hio.lparams _ _ _ _ _ hi.1 hm
        refine ⟨hx, hinj hI.inj, hl, ?_⟩
        rw [hlv, hi.2]
        exact List.map_congr_left fun p _ => subst_mk' _ _ _
      | nested lvls pins =>
        rw [hfr] at hfire3
        dsimp only at hfire3 ⊢
        rw [ite_neg' (by rw [hfire3.1]; decide)] at hm
        obtain ⟨hx, hl, hlv⟩ := hops.lsinst _ _ _ _ _ hfire3.2.1.1 hi.1 hm
        refine ⟨hx, hk.lsinst _ _ _ _ _ hI.inj hm, hl, ?_⟩
        rw [hlv, hi.2, hfire3.2.1.2]
        exact List.map_congr_left fun p _ => subst_mk' _ _ _
      | levels lvls =>
        rw [hfr] at hfire3
        dsimp only at hfire3 ⊢
        rw [ite_neg' (by rw [hfire3.1]; decide)] at hm
        obtain ⟨hx, hl, hlv⟩ := hops.lsinst _ _ _ _ _ hfire3.2.1 hi.1 hm
        refine ⟨hx, hk.lsinst _ _ _ _ _ hI.inj hm, hl, ?_⟩
        rw [hlv, hi.2, hfire3.2.2]
        exact List.map_congr_left fun p _ => subst_mk' _ _ _
    have hle24 := hle3.trans hle4
    -- `iota_case3`
    refine Sim.bindF ((ho.case3 isK _ cmpl cT _).pre (by
      rintro s - rfl
      exact ⟨(hctx s hI4 hle24).2.2.2.2.2.2.1, hcm.1, hcm.2⟩)) fun c3 c3' s5 hI5 hle5 hc3 => ?_
    subst hc3
    have hle25 := hle24.trans hle5
    have htk : (Args.take (mI + 1)).length = mI + 1 := by rw [List.length_take]; omega
    -- the certificates
    refine Sim.bindF (R := BR) (m2 := if c3' = true then
        certs2 re c cj i lsj cmpl (args.take (mI + 1)) margs else pure true) ?_
      fun ok ok' s6 hI6 hle6 hok => ?_
    · cases c3' with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact Sim.pure fun _ _ _ => rfl
      | true =>
        simp only [↓reduceIte]
        obtain ⟨h1, h2, h3, h4, h5, h6, -, -⟩ := hctx s5 hI5 hle25
        exact (hcerts re c cj i lsj cmpl _ margs rl cv mI rP isK rules us cvj cnP cnF cT _ _
          _).pre (by
            rintro s - rfl
            exact ⟨h1, hrl, h2, h3,
              ⟨Nat.lt_of_lt_of_le hi.1 (hle4.trans hle5).atoms.nin,
                by rw [(hle4.trans hle5).atoms.inst i hi.1]; exact hi.2⟩, h4,
              ⟨Nat.lt_of_lt_of_le hcm.1 hle5.atoms.nls,
                by rw [hle5.atoms.lvls cmpl hcm.1]; exact hcm.2⟩,
              hlen_us, h5.take _, htk, h6, by rw [List.length_map]; exact hlen⟩)
    subst hok
    cases ok' with
    | false => exact Sim.pure fun _ _ _ => trivial
    | true =>
      dsimp only
      have hle26 := hle25.trans hle6
      obtain ⟨-, -, -, -, hA6, hM6, -, hB6⟩ := hctx s6 hI6 hle26
      -- the rule body is covered by the leading arguments and the fields
      obtain ⟨-, -, -, -, -, hrecwf⟩ := hct0.wf.consts _ (Env.find?_mem hrec)
      obtain ⟨-, -, -, hrhscl, -⟩ := hrecwf cv mI rP isK rules rfl rl hrl
      obtain ⟨hrPle, hbinds⟩ := hct0.wf.rules _ (Env.find?_mem hrec) cv mI rP isK rules rfl rl hrl
      obtain ⟨⟨bs, b⟩, hs⟩ := Option.isSome_iff_exists.mp hbinds
      have hvs : VRs s6 (args.take rP ++ margs.drop cnP)
          (Args.take rP ++ (margs.map (absV s2)).drop cnP) :=
        (hA6.take rP).append (hM6.drop cnP)
      have hvlen : (Args.take rP ++ (margs.map (absV s2)).drop cnP).reverse.length =
          rP + rl.nfields := by
        rw [List.length_reverse, List.length_append, List.length_take, List.length_drop,
          List.length_map, hlen]
        omega
      have hnd : ∀ x ∈ (Args.take rP ++ (margs.map (absV s2)).drop cnP).reverse,
          x.isDummy = false := fun x hx => hvs.nd hI6 x (List.mem_reverse.mp hx)
      have hcovB : Covers (rl.rhs.lamBody (rP + rl.nfields))
          (Args.take rP ++ (margs.map (absV s2)).drop cnP).reverse := by
        rw [ConLeche.Expr.lamBody_of_stripLams hs]
        have := Covers.stripLams (env := []) (by rw [hvlen]; exact hs)
          (Covers.of_closed hrhscl _) hnd
        rwa [List.append_nil] at this
      have hFv : (rl.rhs.lamBody (rP + rl.nfields)).hasFvar = false := by
        rw [← hbody]; exact absN_noFvar hI2.wf.nodes _
      obtain ⟨R, hR⟩ := eval_total (fr := trimFor (rl.rhs.lamBody (rP + rl.nfields))
        ⟨Inst.mk' cv.levelParams us, (Args.take rP ++ (margs.map (absV s2)).drop cnP).reverse⟩)
        (trimFor_covers hcovB) hFv
      rw [hR]
      dsimp only
      refine Sim.bindLF (R := FR) ((sim_frBuild (e := rl.rhs.lamBody (rP + rl.nfields))
        (I := Inst.mk' cv.levelParams us)).pre (by
          rintro s - rfl
          exact ⟨hB6, ⟨Nat.lt_of_lt_of_le hi.1 (hle4.trans (hle5.trans hle6)).atoms.nin,
            by rw [(hle4.trans (hle5.trans hle6)).atoms.inst i hi.1]; exact hi.2⟩, hvs⟩))
        fun fr s7 hI7 hle7 hfr => ?_
      refine Sim.bind (R := fun s r _ => VR s r R)
        (sim_hook hk (wr := false) fun s r s' hI hs hm => ?_) fun r _ => Sim.pure ?_
      · subst hs
        obtain ⟨frec, hfrec⟩ := get_of_lt hfr.1
        obtain ⟨hle, hwf', hc', hb0, hb, hev, hfr'⟩ := eval_sim hops hI.wf hI.cok hfrec hm
        have hNR := NR.mono hI6.wf hle7 hB6
        rw [hNR.2, hfr.2] at hev hfr'
        rw [hR] at hev
        exact ⟨hwf', hc', eval_rcov hops hI.wf hI.cok hI.cov hfrec (by
          show Covers _ _
          rw [hNR.2, hfr.2]; exact trimFor_covers hcovB) hm, hfr', ⟨hb0, hb⟩,
          (Option.some.inj hev).symm⟩
      · rintro s hI ⟨hr, s7', hI7', rfl, hle8⟩
        exact ⟨hr, (hA6.drop (mI + 1)).mono hI6.wf (hle7.trans hle8)⟩

/-! ## The certificates (`iota_certs`, `12_red.pk:594-654`) -/

/-- Pairwise conversion of two lists (the loops of `iota_certs`). -/
def convAll2 (cv : Nat → Nat → K Bool) : List Nat → List Nat → K Bool
  | [], [] => pure true
  | a :: as, b :: bs =>
    cv a b >>= fun r =>
      match r with
      | true => convAll2 cv as bs
      | false => pure false
  | _, _ => pure false

theorem sim_convAll {cv : Nat → Nat → K Bool} {O : OracleS St} (hcv : CvSim env tr cv O.conv) :
    ∀ (as bs : List Nat) (As Bs : List Val),
      Sim env tr (fun s => VRs s as As ∧ VRs s bs Bs) (convAll2 cv as bs) (convAllS O As Bs) BR
  | [], [], As, Bs => by
    refine Sim.fix fun s0 hI0 ⟨ha, hb⟩ => ?_
    obtain rfl := ha.nil
    obtain rfl := hb.nil
    rw [convAll2, convAllS]
    exact Sim.pure fun _ _ _ => rfl
  | a :: as, b :: bs, As, Bs => by
    refine Sim.fix fun s0 hI0 ⟨ha, hb⟩ => ?_
    obtain ⟨X, As', rfl, hx, has⟩ := ha.cons
    obtain ⟨Y, Bs', rfl, hy, hbs⟩ := hb.cons
    rw [convAll2, convAllS]
    refine Sim.bindF ((hcv a b X Y).pre (by rintro s - rfl; exact ⟨hx, hy⟩))
      fun r r' s1 hI1 hle1 hr => ?_
    subst hr
    cases r' with
    | false => exact Sim.pure fun _ _ _ => rfl
    | true =>
      exact (sim_convAll hcv as bs As' Bs').pre (by
        rintro s - rfl; exact ⟨has.mono hI0.wf hle1, hbs.mono hI0.wf hle1⟩)
  | [], b :: bs, As, Bs => by
    refine Sim.fix fun s0 hI0 ⟨ha, hb⟩ => ?_
    obtain rfl := ha.nil
    obtain ⟨Y, Bs', rfl, -, -⟩ := hb.cons
    simp only [convAll2, convAllS]
    exact Sim.pure fun _ _ _ => rfl
  | a :: as, [], As, Bs => by
    refine Sim.fix fun s0 hI0 ⟨ha, hb⟩ => ?_
    obtain rfl := hb.nil
    obtain ⟨X, As', rfl, -, -⟩ := ha.cons
    simp only [convAll2, convAllS]
    exact Sim.pure fun _ _ _ => rfl

/-- **The loop over a nested rule's pins** (`:604-613`): each pin evaluated under the frame of
the leading arguments built for it, and compared with the constructor's parameter. -/
def pinsConv2 (ops : AtomOps) (k : Nat) (cv : Nat → Nat → K Bool) (i : Nat) (as : List Nat) :
    List Nat → List Nat → K Bool
  | [], [] => pure true
  | pn :: pins, m :: ms =>
    K.lift (frBuild pn i as) >>= fun fr =>
      K.lift (eval ops false k pn fr) >>= fun pv =>
        cv m pv >>= fun r =>
          match r with
          | true => pinsConv2 ops k cv i as pins ms
          | false => pure false
  | _, _ => pure false

theorem NRs.length {a : Atoms} {ns : Array NEnt} : ∀ {l : List Nat} {l' : List Expr},
    NRs a ns l l' → l.length = l'.length
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: _, _ :: _, ⟨_, h⟩ => by rw [List.length_cons, List.length_cons, NRs.length h]

theorem evalList_total {fr : Frame} : ∀ (ps : List Expr),
    (∀ p ∈ ps, Covers p fr.slots ∧ p.hasFvar = false) → ∃ vs, evalList ps fr = some vs
  | [], _ => ⟨[], rfl⟩
  | p :: ps, h => by
    obtain ⟨v, hv⟩ := eval_total (fr := trimFor p fr)
      (trimFor_covers (h p List.mem_cons_self).1) (h p List.mem_cons_self).2
    obtain ⟨vs, hvs⟩ := evalList_total ps fun q hq => h q (List.mem_cons_of_mem _ hq)
    exact ⟨v :: vs, by rw [evalList, hv, hvs]⟩

theorem sim_pinsConv {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {k : Nat}
    {cv : Nat → Nat → K Bool} {O : OracleS St} (hcv : CvSim env tr cv O.conv) {i : Nat}
    {I : Inst} {as : List Nat} {As : List Val} :
    ∀ (pins ms : List Nat) (Pins : List Expr) (Ms Ps : List Val),
      evalList Pins ⟨I, As.reverse⟩ = some Ps → (∀ p ∈ Pins, Covers p As.reverse) →
      Sim env tr (fun s => NRs s.atoms s.nodes pins Pins ∧
          (i < s.atoms.nin ∧ s.atoms.inst i = I) ∧ VRs s as As ∧ VRs s ms Ms)
        (pinsConv2 ops k cv i as pins ms) (convAllS O Ms Ps) BR
  | [], [], Pins, Ms, Ps, hE, _ => by
    refine Sim.fix fun s0 hI0 ⟨hp, _, _, hm⟩ => ?_
    obtain rfl := hm.nil
    cases Pins with
    | cons _ _ => exact hp.elim
    | nil =>
      obtain rfl : Ps = [] := (Option.some.inj hE).symm
      rw [pinsConv2, convAllS]
      exact Sim.pure fun _ _ _ => rfl
  | [], m :: ms, Pins, Ms, Ps, hE, _ => by
    refine Sim.fix fun s0 hI0 ⟨hp, _, _, hm⟩ => ?_
    obtain ⟨Y, Ms', rfl, -, -⟩ := hm.cons
    cases Pins with
    | cons _ _ => exact hp.elim
    | nil =>
      obtain rfl : Ps = [] := (Option.some.inj hE).symm
      simp only [pinsConv2, convAllS]
      exact Sim.pure fun _ _ _ => rfl
  | pn :: pins, [], Pins, Ms, Ps, hE, _ => by
    refine Sim.fix fun s0 hI0 ⟨hp, _, _, hm⟩ => ?_
    obtain rfl := hm.nil
    cases Pins with
    | nil => exact hp.elim
    | cons P Pins' =>
      rw [evalList] at hE
      split at hE
      · obtain rfl := Option.some.inj hE
        simp only [pinsConv2, convAllS]
        exact Sim.pure fun _ _ _ => rfl
      · exact nomatch hE
  | pn :: pins, m :: ms, Pins, Ms, Ps, hE, hcov => by
    refine Sim.fix fun s0 hI0 ⟨hp, hi, has, hm⟩ => ?_
    obtain ⟨Y, Ms', rfl, hy, hms⟩ := hm.cons
    cases Pins with
    | nil => exact hp.elim
    | cons P Pins' =>
      obtain ⟨hP, hp'⟩ := hp
      rw [evalList] at hE
      split at hE
      case h_2 => exact nomatch hE
      rename_i v vs hv hvs
      obtain rfl := Option.some.inj hE
      rw [pinsConv2, convAllS]
      refine Sim.bindLF (R := FR) ((sim_frBuild (e := P) (I := I)).pre (by
        rintro s - rfl; exact ⟨hP, hi, has⟩)) fun fr s1 hI1 hle1 hfr => ?_
      refine Sim.bindLF (R := VR) ((sim_evalP hops hk
        (trimFor_covers (hcov P List.mem_cons_self)) hv).pre (by
          rintro s - rfl
          exact ⟨(show NR s0 pn P from hP).mono hI0.wf hle1, hfr⟩)) fun pv s2 hI2 hle2 hpv => ?_
      have hle02 := hle1.trans hle2
      refine Sim.bindF ((hcv m pv Y v).pre (by
        rintro s - rfl; exact ⟨hy.mono hI0.wf hle02, hpv⟩)) fun r r' s3 hI3 hle3 hr => ?_
      subst hr
      have hle03 := hle02.trans hle3
      cases r' with
      | false => exact Sim.pure fun _ _ _ => rfl
      | true =>
        exact (sim_pinsConv hops hk hcv pins ms Pins' Ms' vs hvs
          fun q hq => hcov q (List.mem_cons_of_mem _ hq)).pre (by
            rintro s - rfl
            exact ⟨hp'.mono hI0.wf hle03, ⟨Nat.lt_of_lt_of_le hi.1 hle03.atoms.nin,
              by rw [hle03.atoms.inst i hi.1]; exact hi.2⟩, has.mono hI0.wf hle03,
              hms.mono hI0.wf hle03⟩)

/-- **The walk of the constructor's type along the major's arguments** (`:627-638`): each
argument checked against the domain, then the codomain at it.  (The program infers the
argument's type and then reads the domain; here the domain is read first, as L1 does.) -/
def certWalk2 (ops : AtomOps) (k : Nat) (chk : Nat → Nat → K Bool) : Nat → List Nat →
    K (Option Nat)
  | ct, [] => pure (some ct)
  | ct, a :: as =>
    K.read (fun s => piKids s ct) >>= fun q =>
      match q with
      | none => pure none
      | some (pd, pb, pf) =>
        K.lift (eval ops false k pd pf) >>= fun dom =>
          chk a dom >>= fun r =>
            match r with
            | false => pure none
            | true => piCod2 ops k pb pf a >>= fun ct' => certWalk2 ops k chk ct' as

theorem certWalkS_notPi {O : OracleS σ} {CT X : Val} {As : List Val} (h : kindV CT ≠ 6) :
    certWalkS O CT (X :: As) = pure none := by
  cases CT <;> first | rfl | exact absurd rfl h

theorem sim_certWalk {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {k : Nat}
    {chk : Nat → Nat → K Bool} {O : OracleS St} (hchk : CvSim env tr chk O.check) :
    ∀ (as : List Nat) (ct : Nat) (CT : Val) (As : List Val),
      Sim env tr (fun s => VR s ct CT ∧ VRs s as As) (certWalk2 ops k chk ct as)
        (certWalkS O CT As) OptR
  | [], ct, CT, As => by
    refine Sim.fix fun s0 hI0 ⟨hct, ha⟩ => ?_
    obtain rfl := ha.nil
    rw [certWalk2, certWalkS]
    refine Sim.pure ?_
    rintro s hI rfl
    exact ⟨by rw [Option.map, hct.2], fun r hr => by obtain rfl := Option.some.inj hr; exact hct.1⟩
  | a :: as, ct, CT, As => by
    refine Sim.fix fun s0 hI0 ⟨hct, ha⟩ => ?_
    obtain ⟨X, As', rfl, hx, has⟩ := ha.cons
    rw [certWalk2]
    refine Sim.readL0 fun _ _ => ?_
    rcases piKids_spec hI0 hct with ⟨pd, pb, pf, ty, b, fr, hq, rfl, hcp, hnd, hnb, hf⟩ | ⟨hq, hk6⟩
    case inr =>
      rw [hq, certWalkS_notPi hk6]
      exact Sim.pure fun _ _ _ => ⟨rfl, fun r hr => nomatch hr⟩
    rw [hq]
    dsimp only
    obtain ⟨hcd, ⟨dom, hdom⟩, hcod⟩ := pi_evals hI0 hnd hnb hcp
    have hXnd : X.isDummy = false := by
      rw [← hx.2]; exact hI0.wf.absV_ne_dummy hx.1.1 hx.1.2
    obtain ⟨hcb, C, hC⟩ := hcod X hXnd
    rw [certWalkS]
    have hdom' : NM.eval ty ⟨fr.inst, fr.slots⟩ = some dom := hdom
    rw [hdom']
    dsimp only
    refine Sim.bindLF (R := VR) ((sim_evalP hops hk hcd hdom).pre (by
      rintro s - rfl; exact ⟨hnd, hf⟩)) fun d s1 hI1 hle1 hd => ?_
    refine Sim.bindF ((hchk a d X dom).pre (by
      rintro s - rfl; exact ⟨hx.mono hI0.wf hle1, hd⟩)) fun r r' s2 hI2 hle2 hr => ?_
    subst hr
    have hle02 := hle1.trans hle2
    cases r' with
    | false => exact Sim.pure fun _ _ _ => ⟨rfl, fun r hr => nomatch hr⟩
    | true =>
      dsimp only
      have hC' : NM.eval b (trimFor b ⟨fr.inst, X :: fr.slots⟩) = some C := hC
      rw [hC']
      dsimp only
      refine Sim.bindLF (R := VR) ((sim_piCod hops hk hcb hC).pre (by
        rintro s - rfl
        exact ⟨hnb.mono hI0.wf hle02, hf.mono hI0.wf hle02, hx.mono hI0.wf hle02⟩))
        fun ct' s3 hI3 hle3 hct' => ?_
      exact (sim_certWalk hops hk hchk as ct' C As').pre (by
        rintro s - rfl; exact ⟨hct', has.mono hI0.wf (hle02.trans hle3)⟩)

/-- L1's `iotaCertsS` at the residual's spine. -/
def certsResS (O : OracleS σ) (cnP mI rP : Nat) (args : List Val) (res : Val) : NM.M σ Bool :=
  match res.headArgs with
  | (.const _ _, rargs) =>
    if rargs.length < cnP ∨ rargs.length - cnP ≠ mI - rP then pure false
    else convAllS O (rargs.drop cnP) ((args.take mI).drop rP)
  | _ => pure false

theorem certsResS_of {O : OracleS σ} {cnP mI rP : Nat} {args : List Val} {res H : Val}
    {xs : List Val} (h : res.headArgs = (H, xs)) :
    certsResS O cnP mI rP args res =
      if kindV H = 3 then
        (if xs.length < cnP ∨ xs.length - cnP ≠ mI - rP then pure false
          else convAllS O (xs.drop cnP) ((args.take mI).drop rP))
      else pure false := by
  unfold certsResS
  rw [h]
  cases H <;> rfl

/-- L1's `iotaCertsS` from the residual on. -/
def certsEndS (O : OracleS σ) (wc : Val → NM.M σ Val) (cnP mI rP : Nat) (args : List Val)
    (res : Val) : NM.M σ Bool :=
  if mI = rP then pure true
  else
    wc res >>= fun res' =>
      if res' ≠ res then M.fail else certsResS O cnP mI rP args res

/-- L1's `iotaCertsS` after the comparison of the parameters. -/
def certsRestS (O : OracleS σ) (wc : Val → NM.M σ Val) (cvj : ConstantVal) (cnP : Nat)
    (usj : List Level) (mI rP : Nat) (args margs : List Val) (r : Bool) : NM.M σ Bool :=
  match r with
  | false => pure false
  | true =>
    match NM.eval cvj.type (Frame.root (Inst.mk' cvj.levelParams usj)) with
    | none => M.fail
    | some ct =>
      certWalkS O ct margs >>= fun o =>
        match o with
        | none => pure false
        | some res => certsEndS O wc cnP mI rP args res

theorem iotaCertsS_eq {O : OracleS σ} {wc : Val → NM.M σ Val} {rl : RecRule}
    {cv : ConstantVal} {mI rP : Nat} {us : List Level} {cvj : ConstantVal} {cnP : Nat}
    {usj : List Level} {args margs : List Val} :
    iotaCertsS O wc rl cv mI rP us cvj cnP usj args margs =
      if Level.isEquivList usj (fireLevels rl cv.levelParams us cvj.levelParams) = false ∨
          usj.length ≠ cvj.levelParams.length then pure false
      else
        match fireParams rl cnP (Inst.mk' cv.levelParams us) args rP with
        | none => M.fail
        | some none => pure false
        | some (some ps) =>
          convAllS O (margs.take cnP) ps >>= certsRestS O wc cvj cnP usj mI rP args margs := by
  unfold iotaCertsS
  split
  · rfl
  · generalize fireParams rl cnP (Inst.mk' cv.levelParams us) args rP = fp
    cases fp with
    | none => rfl
    | some q =>
      cases q with
      | none => rfl
      | some ps =>
        show _ >>= _ = _ >>= _
        congr 1

/-- **The end of `iota_certs`** (`:639-652`): where the recursor has indices, the residual
reduced by `whnf_core` (it must not move: an internal error otherwise), its head a constant,
the count of its arguments, and the indices compared. -/
def certsEnd2 (o : Orc6) (wc2 : Nat → K Nat) (mi rp cnp : Nat) (args : List Nat) (res : Nat) :
    K Bool :=
  if mi = rp then pure true
  else
    wc2 res >>= fun res' =>
      if res' ≠ res then K.fail .internal
      else
        K.read (fun s => ((rowD s (headArgs2 s res).1).kind, (headArgs2 s res).2)) >>= fun h =>
          if h.1 = 3 then
            (if h.2.length < cnp ∨ h.2.length - cnp ≠ mi - rp then pure false
              else convAll2 o.conv (h.2.drop cnp) ((args.take mi).drop rp))
          else pure false

theorem sim_certsEnd {o : Orc6} {O : OracleS St} (ho : o.OK env tr O) {wc2 : Nat → K Nat}
    {wcS : Val → NM.M St Val} (hwc : RedSim env tr wc2 wcS) (mi rp cnp : Nat)
    (args : List Nat) (res : Nat) (Args : List Val) (Res : Val) :
    Sim env tr (fun s => VR s res Res ∧ VRs s args Args) (certsEnd2 o wc2 mi rp cnp args res)
      (certsEndS O wcS cnp mi rp Args Res) BR := by
  unfold certsEnd2 certsEndS
  by_cases hm : mi = rp
  · rw [ite_pos' hm, ite_pos' hm]
    exact Sim.pure fun _ _ _ => rfl
  rw [ite_neg' hm, ite_neg' hm]
  refine Sim.fix fun s0 hI0 ⟨hres, hargs⟩ => ?_
  refine Sim.bindF ((hwc res Res).pre (by rintro s - rfl; exact hres))
    fun res' Res' s1 hI1 hle1 hr' => ?_
  by_cases hid : res' = res
  case neg =>
    rw [ite_pos' hid]
    exact Sim.fail
  subst hid
  have hres1 := hres.mono hI0.wf hle1
  obtain rfl : Res' = Res := by rw [← hr'.2, ← hres1.2]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  refine Sim.readL0 fun _ _ => ?_
  obtain ⟨eX, hh, has⟩ := headArgs2_spec hI1 hres1
  obtain ⟨r, hr⟩ := get_of_lt hh.2
  rw [certsResS_of eX, kind_abs hI1.wf hr, rowD_of hr, List.length_map]
  dsimp only
  by_cases h3 : r.kind = 3
  case neg =>
    rw [ite_neg' h3, ite_neg' h3]
    exact Sim.pure fun _ _ _ => rfl
  rw [ite_pos' h3, ite_pos' h3]
  by_cases hc : (headArgs2 s1 res').2.length < cnp ∨
      (headArgs2 s1 res').2.length - cnp ≠ mi - rp
  · rw [ite_pos' hc, ite_pos' hc]
    exact Sim.pure fun _ _ _ => rfl
  rw [ite_neg' hc, ite_neg' hc]
  exact (sim_convAll ho.conv ((headArgs2 s1 res').2.drop cnp) ((args.take mi).drop rp)
    (((headArgs2 s1 res').2.map (absV s1)).drop cnp) ((Args.take mi).drop rp)).pre (by
    rintro s - rfl
    exact ⟨VRs.drop ⟨has, rfl⟩ cnp, ((hargs.mono hI0.wf hle1).take mi).drop rp⟩)

/-- **`iota_certs` after the comparison of the parameters** (`:623-652`): the constructor's
type at the major's levels, the walk, the end. -/
def certsRest2 (ops : AtomOps) (io : InstOps) (k : Nat) (o : Orc6) (wc2 : Nat → K Nat)
    (cj lsj mi rp cnp : Nat) (args margs : List Nat) (r : Bool) : K Bool :=
  match r with
  | false => pure false
  | true =>
    K.read (fun s => s.ct cj) >>= fun ej =>
      K.lift (instFrame io ej.lps lsj []) >>= fun cfr =>
        K.lift (eval ops false k ej.ty cfr) >>= fun ct =>
          certWalk2 ops k o.check ct margs >>= fun w =>
            match w with
            | none => pure false
            | some res => certsEnd2 o wc2 mi rp cnp args res

theorem sim_certsRest {ops : AtomOps} {io : InstOps} (hops : ops.OK) (hk : ops.KeepsInj)
    (hio : io.OK) {k : Nat} {o : Orc6} {O : OracleS St} (ho : o.OK env tr O)
    {wc2 : Nat → K Nat} {wcS : Val → NM.M St Val} (hwc : RedSim env tr wc2 wcS)
    (cj lsj mi rp cnp : Nat) (args margs : List Nat) (r : Bool) (cvj : ConstantVal)
    (cnP cnF : Nat) (cT : Name) (usj : List Level) (Args Margs : List Val) :
    Sim env tr (fun s => env.find? (s.atoms.name cj) = some (.ctorInfo cvj cnP cnF cT) ∧
        (lsj < s.atoms.nls ∧ s.atoms.lvls lsj = usj) ∧ VRs s args Args ∧ VRs s margs Margs)
      (certsRest2 ops io k o wc2 cj lsj mi rp cnp args margs r)
      (certsRestS O wcS cvj cnp usj mi rp Args Margs r) BR := by
  unfold certsRest2 certsRestS
  cases r with
  | false => exact Sim.pure fun _ _ _ => rfl
  | true =>
    dsimp only
    refine Sim.readLT fun s0 hI0 ⟨hf, hlsj, hargs, hmargs⟩ hct _ => ?_
    obtain ⟨-, hty, htyN⟩ := hct.cty cj cvj cnP cnF cT hf
    have hlps := hct.clps cj cvj cnP cnF cT hf
    obtain ⟨-, -, -, hcl, -, -⟩ := hct.wf.consts _ (Env.find?_mem hf)
    have hcov : Covers cvj.type (Frame.root (Inst.mk' cvj.levelParams usj)).slots :=
      Covers.of_closed hcl _
    have hFv : cvj.type.hasFvar = false := by rw [← htyN]; exact absN_noFvar hI0.wf.nodes _
    obtain ⟨CT, hCT⟩ := eval_total hcov hFv
    rw [hCT, hlps]
    dsimp only
    refine Sim.bindLF (b := Frame.root (Inst.mk' cvj.levelParams usj)) (R := FR)
      ((sim_instFrame hio).pre (by
        rintro s - rfl
        exact ⟨hlsj.1, hlsj.2, ⟨fun _ hv => (nomatch hv), rfl⟩⟩)) fun fe s1 hI1 hle1 hfe => ?_
    refine Sim.bindLF (R := VR) ((sim_evalP hops hk hcov hCT).pre (by
      rintro s - rfl
      exact ⟨(show NR s0 _ _ from ⟨hty, htyN⟩).mono hI0.wf hle1, hfe⟩))
      fun ct s2 hI2 hle2 hct2 => ?_
    have hle02 := hle1.trans hle2
    refine Sim.bindF ((sim_certWalk hops hk ho.check margs ct CT Margs).pre (by
      rintro s - rfl; exact ⟨hct2, hmargs.mono hI0.wf hle02⟩)) fun w W s3 hI3 hle3 hw => ?_
    obtain ⟨rfl, hw2⟩ := hw
    cases w with
    | none => exact Sim.pure fun _ _ _ => rfl
    | some res =>
      exact (sim_certsEnd ho hwc mi rp cnp args res Args _).pre (by
        rintro s - rfl
        exact ⟨⟨hw2 res rfl, rfl⟩, hargs.mono hI0.wf (hle02.trans hle3)⟩)

/-- **`iota_certs`** (`12_red.pk:594-654`): the major's levels against the comparand levels
(and their count against the constructor's), the constructor's parameters against the pins of
a nested rule or against the recursor's leading arguments, then the rest. -/
def certs2 (ops : AtomOps) (io : InstOps) (cmp : LvlCmp) (k : Nat) (o : Orc6)
    (wc2 : Nat → K Nat) (re : RuleEnt) (c cj i lsj cmpl : Nat) (args margs : List Nat) :
    K Bool :=
  K.read (fun s => (s.ct c, s.ct cj, cmp.eqs s.atoms lsj cmpl, (s.atoms.lvls lsj).length)) >>=
    fun q =>
    if q.2.2.1 = false ∨ q.2.2.2 ≠ q.2.1.nlps then pure false
    else if re.fire = 1 then
      (if re.pins.length ≠ q.2.1.cnp then pure false
        else pinsConv2 ops k o.conv i (args.take q.1.rp) re.pins (margs.take q.2.1.cnp) >>=
          certsRest2 ops io k o wc2 cj lsj q.1.mi q.1.rp q.2.1.cnp args margs)
    else
      (if args.length < q.2.1.cnp then pure false
        else convAll2 o.conv (margs.take q.2.1.cnp) (args.take q.2.1.cnp) >>=
          certsRest2 ops io k o wc2 cj lsj q.1.mi q.1.rp q.2.1.cnp args margs)

theorem fireParams_flat {rl : RecRule} {cnP : Nat} {I : Inst} {args : List Val} {rP : Nat}
    (h : ∀ lvls pins, rl.fire ≠ .nested lvls pins) :
    fireParams rl cnP I args rP =
      if args.length < cnP then some none else some (some (args.take cnP)) := by
  unfold fireParams
  split
  · rename_i lvls pins hf; exact absurd hf (h lvls pins)
  · rfl

/-- **`iota_certs` is L1's `iotaCertsS`.** -/
theorem sim_certs {ops : AtomOps} {io : InstOps} {cmp : LvlCmp} (hops : ops.OK)
    (hk : ops.KeepsInj) (hio : io.OK) (hcmp : cmp.OK) {k : Nat} {o : Orc6} {O : OracleS St}
    (ho : o.OK env tr O) {wc2 : Nat → K Nat} {wcS : Val → NM.M St Val}
    (hwc : RedSim env tr wc2 wcS) : CertsSim env tr O wcS (certs2 ops io cmp k o wc2) := by
  intro re c cj i lsj cmpl args margs rl cv mI rP isK rules us cvj cnP cnF cT usj Args Margs
  unfold certs2
  refine Sim.readLT fun s0 hI0 ⟨hrec, hrl, hfire, hf, hi, hlsj, hcm, hlen_us, hargs, hAlen,
    hmargs, hMlen⟩ hct _ => ?_
  obtain ⟨-, -, hmi, hrp, -, -⟩ := hct.recr c cv mI rP isK rules hrec
  obtain ⟨hcnp, -, -⟩ := hct.ctor cj cvj cnP cnF cT hf
  obtain ⟨hnl, -, -⟩ := hct.cty cj cvj cnP cnF cT hf
  rw [iotaCertsS_eq]
  simp only [hmi, hrp, hcnp, hnl, hcmp.eqs s0.atoms lsj cmpl hlsj.1 hcm.1, hlsj.2, hcm.2]
  by_cases hc : Level.isEquivList usj (fireLevels rl cv.levelParams us cvj.levelParams) = false ∨
      usj.length ≠ cvj.levelParams.length
  · rw [ite_pos' hc, ite_pos' hc]
    exact Sim.pure fun _ _ _ => rfl
  rw [ite_neg' hc, ite_neg' hc]
  have hlen : args.length = Args.length := by rw [← hargs.2, List.length_map]
  have hrest : ∀ r r' s1, s0.Le s1 → r' = r →
      Sim env tr (fun s => s = s1)
        (certsRest2 ops io k o wc2 cj lsj mI rP cnP args margs r)
        (certsRestS O wcS cvj cnP usj mI rP Args Margs r') BR := by
    intro r r' s1 hle hr
    subst hr
    exact (sim_certsRest hops hk hio ho hwc cj lsj mI rP cnP args margs r' cvj cnP cnF cT usj
      Args Margs).pre (by
        rintro s - rfl
        exact ⟨by rw [hle.atoms.name]; exact hf,
          ⟨Nat.lt_of_lt_of_le hlsj.1 hle.atoms.nls, by rw [hle.atoms.lvls lsj hlsj.1]; exact hlsj.2⟩,
          hargs.mono hI0.wf hle, hmargs.mono hI0.wf hle⟩)
  have hflat : re.fire ≠ 1 → (∀ lvls pins, rl.fire ≠ .nested lvls pins) →
      Sim env tr (fun s => s = s0)
        (if re.fire = 1 then
          (if re.pins.length ≠ cnP then pure false
            else pinsConv2 ops k o.conv i (args.take rP) re.pins (margs.take cnP) >>=
              certsRest2 ops io k o wc2 cj lsj mI rP cnP args margs)
        else
          (if args.length < cnP then pure false
            else convAll2 o.conv (margs.take cnP) (args.take cnP) >>=
              certsRest2 ops io k o wc2 cj lsj mI rP cnP args margs))
        (match fireParams rl cnP (Inst.mk' cv.levelParams us) Args rP with
          | none => M.fail
          | some none => pure false
          | some (some ps) =>
            convAllS O (Margs.take cnP) ps >>= certsRestS O wcS cvj cnP usj mI rP Args Margs)
        BR := by
    intro h1 hnn
    rw [ite_neg' h1, fireParams_flat hnn, hlen]
    by_cases hlt : Args.length < cnP
    · rw [ite_pos' hlt, ite_pos' hlt]
      exact Sim.pure fun _ _ _ => rfl
    rw [ite_neg' hlt, ite_neg' hlt]
    dsimp only
    refine Sim.bindF (R := BR) ?_ fun r r' s1 _ hle1 hr => hrest r r' s1 hle1 hr
    exact (sim_convAll ho.conv (margs.take cnP) (args.take cnP) (Margs.take cnP)
      (Args.take cnP)).pre (by rintro s - rfl; exact ⟨hmargs.take cnP, hargs.take cnP⟩)
  unfold FireR at hfire
  cases hfr : rl.fire with
  | plain =>
    rw [hfr] at hfire
    exact hflat (by rw [hfire]; decide) (fun _ _ h => by rw [hfr] at h; exact nomatch h)
  | levels lvls =>
    rw [hfr] at hfire
    exact hflat (by rw [hfire.1]; decide) (fun _ _ h => by rw [hfr] at h; exact nomatch h)
  | nested lvls pins =>
    rw [hfr] at hfire
    obtain ⟨h1, -, hpins⟩ := hfire
    rw [ite_pos' h1]
    have hfp : fireParams rl cnP (Inst.mk' cv.levelParams us) Args rP =
        if pins.length ≠ cnP then some none
        else (evalList pins ⟨Inst.mk' cv.levelParams us, (Args.take rP).reverse⟩).map some := by
      unfold fireParams; rw [hfr]
    rw [hfp, hpins.length]
    by_cases hpl : pins.length ≠ cnP
    · rw [ite_pos' hpl, ite_pos' hpl]
      exact Sim.pure fun _ _ _ => rfl
    rw [ite_neg' hpl, ite_neg' hpl]
    obtain ⟨-, -, -, -, -, hrecwf⟩ := hct.wf.consts _ (Env.find?_mem hrec)
    obtain ⟨-, -, -, -, hnested⟩ := hrecwf cv mI rP isK rules rfl rl hrl
    obtain ⟨hrPle, -⟩ := hct.wf.rules _ (Env.find?_mem hrec) cv mI rP isK rules rfl rl hrl
    obtain ⟨-, -, hp', -⟩ := hnested lvls pins hfr
    have hcovP : ∀ p ∈ pins, Covers p (Args.take rP).reverse := fun p hp =>
      Covers.of_bounded (hp' p hp).2.2.2 (by
        rw [List.length_reverse, List.length_take]; omega)
        fun x hx => (hargs.take rP).nd hI0 x (List.mem_reverse.mp hx)
    obtain ⟨Ps, hPs⟩ := evalList_total
      (fr := ⟨Inst.mk' cv.levelParams us, (Args.take rP).reverse⟩) pins
      fun p hp => ⟨hcovP p hp, (hp' p hp).1⟩
    rw [hPs]
    dsimp only [Option.map]
    refine Sim.bindF (R := BR) ?_ fun r r' s1 _ hle1 hr => hrest r r' s1 hle1 hr
    exact (sim_pinsConv hops hk ho.conv (i := i) (as := args.take rP) re.pins
      (margs.take cnP) pins (Margs.take cnP) Ps hPs hcovP).pre (by
      rintro s - rfl; exact ⟨hpins, hi, hargs.take rP, hmargs.take cnP⟩)

end

end NM.L2

#print axioms NM.L2.iotaRule_spec
#print axioms NM.L2.sim_iota
#print axioms NM.L2.sim_certs
