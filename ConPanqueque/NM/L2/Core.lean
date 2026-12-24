import ConPanqueque.NM.L2.Env
import ConPanqueque.NM.L2.Zeta

/-!
# NM/L2/Core: the steps of the knot on the flat stores

* `evalHA` (`force_app`/`force_appw`, `11_eval.pk`): head and arguments of an application node
  under the thunk's frame, no strictness test.  `evalHA_sim`: it is L1's `evalHeadArgs`, with
  the origins `orgsHA`.
* `projCtor2` (`reduce_proj_core`, constructor case, `12_red.pk`): by the projection table of
  the structure's row.  `projCtor2_spec`: it is L1's `projStep`.
* `core2` (`core_step`): ζ (`zeta2`), the force of a thunk over an application, a
  λ/thunk/projection head, the projection value; the recursor head calls ι.
* `Sub`: the steps that are still parameters (ι, the literal projections), with their
  statements `Sub.OK`.  The knot is closed in `L2/Lit`.
-/

namespace NM.L2
open ConLeche

/-! ## `force_app` -/

/-- **`force_app`**: the head and the arguments of an application node (the head is
EVALUATED, whatever it is), left to right. -/
def evalHA (ops : AtomOps) (wr : Bool) : Nat → Nat → Nat → M (Nat × List Nat)
  | 0, _, _ => fun _ => .error .fuel
  | k + 1, n, fr => fun s =>
    match s.nodes[n]? with
    | none => .error .internal
    | some e =>
      match e.row with
      | .app f x _ => do
        let (p, s1) ← evalHA ops wr k f fr s
        let (v, s2) ← eval ops wr k x fr s1
        pure ((p.1, p.2 ++ [v]), s2)
      | _ => do
        let (v, s1) ← eval ops wr k n fr s
        pure ((v, []), s1)

theorem evalHeadArgs_of_head (e : Expr) (fr : Frame) (h : ∀ F A, e ≠ .app F A) :
    evalHeadArgs e fr = (NM.eval e fr).map (·, []) := by
  cases e <;> first | rfl | exact absurd rfl (h _ _)

theorem orgsHA_of_head (e : Expr) (fr : Frame) (h : ∀ F A, e ≠ .app F A) :
    orgsHA e fr = orgsOf e fr := by
  cases e <;> first | exact absurd rfl (h _ _) | simp [orgsHA, orgsOf]

/-- **`force_app` is L1's `evalHeadArgs`.** -/
theorem evalHA_sim {ops : AtomOps} (hops : ops.OK) : ∀ (k : Nat) (wr : Bool) (n fr : Nat)
    (s s' : State) (p : Nat × List Nat) (fr0 : FRec), s.WF → s.COK →
    s.frames[fr]? = some fr0 → evalHA ops wr k n fr s = .ok (p, s') →
    s.Le s' ∧ s'.WF ∧ s'.COK ∧ (0 < p.1 ∧ p.1 < s'.vals.size) ∧
      (∀ x ∈ p.2, 0 < x ∧ x < s'.vals.size) ∧
      evalHeadArgs (absN s.atoms s.nodes n) (absF s fr) =
        some (absV s' p.1, p.2.map (absV s')) ∧
      Fr ops wr s s' (orgsHA (absN s.atoms s.nodes n) (absF s fr))
  | 0, _, _, _, _, _, _, _, _, _, _, h => by simp [evalHA] at h
  | k + 1, wr, n, fr, s, s', p, fr0, hwf, hcok, hfr, h => by
    rw [evalHA] at h
    cases hn : s.nodes[n]? with
    | none => simp [hn] at h
    | some e =>
      have hE := absN_eq (a := s.atoms) (hwf.nodes.kids n e hn) hn
      cases hrow : e.row with
      | app f x hd =>
        simp only [hn, hrow] at h
        obtain ⟨⟨p1, s1⟩, h1, h⟩ := ebind_ok.mp h
        obtain ⟨⟨v, s2⟩, h2, h⟩ := ebind_ok.mp h
        dsimp only at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        rw [hrow] at hE
        have hxn : x < n := hwf.nodes.kids n e hn x (by rw [hrow]; simp [NRec.kids])
        have hnn := lt_of_get hn
        obtain ⟨hle1, hwf1, hc1, hp1, hargs1, hsp, hfr1⟩ :=
          evalHA_sim hops k wr f fr s s1 p1 fr0 hwf hcok hfr h1
        obtain ⟨hle2, hwf2, hc2, hv0, hv, hev, hfr2⟩ :=
          eval_sim hops hwf1 hc1 (hle1.frames fr fr0 hfr) h2
        rw [absN_le hwf hle1 (Nat.lt_trans hxn hnn), absF_le hwf hle1 hfr] at hev hfr2
        refine ⟨hle1.trans hle2, hwf2, hc2, ⟨hp1.1, hle2.vlt hp1.2⟩, fun y hy => ?_, ?_, by
          rw [hE]; simp only [absNRow, orgsHA]; exact hfr1.trans hfr2⟩
        · rcases List.mem_append.mp hy with hy | hy
          · exact ⟨(hargs1 y hy).1, hle2.vlt (hargs1 y hy).2⟩
          · rw [List.mem_singleton.mp hy]; exact ⟨hv0, hv⟩
        · rw [hE]
          simp only [absNRow, evalHeadArgs, hsp, hev, List.map_append, List.map_cons,
            List.map_nil]
          rw [absV_le' hwf1 hle2 hp1.2,
            List.map_congr_left fun y hy => absV_le' hwf1 hle2 (hargs1 y hy).2]
      | _ =>
        have hna : ∀ f x hd, e.row ≠ .app f x hd := by
          rw [hrow]; intro _ _ _ hh; exact nomatch hh
        simp only [hn, hrow] at h
        obtain ⟨⟨h1, s1⟩, hev, h⟩ := ebind_ok.mp h
        dsimp only at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        obtain ⟨hle, hwf', hc', hv0, hv, hev, hfr1⟩ := eval_sim hops hwf hcok hfr hev
        have hnapp : ∀ F A, absN s.atoms s.nodes n ≠ .app F A := by
          rw [hE]; exact absNRow_not_app hna
        refine ⟨hle, hwf', hc', ⟨hv0, hv⟩, fun y hy => by simp at hy, ?_, by
          rw [orgsHA_of_head _ _ hnapp]; exact hfr1⟩
        rw [evalHeadArgs_of_head _ _ hnapp, hev]
        rfl

/-- `force_app` keeps coverage. -/
theorem evalHA_rcov {ops : AtomOps} (hops : ops.OK) : ∀ (k : Nat) (wr : Bool) (n fr : Nat)
    (s s' : State) (p : Nat × List Nat) (fr0 : FRec), s.WF → s.COK → RCov s →
    s.frames[fr]? = some fr0 → CovF s n fr → evalHA ops wr k n fr s = .ok (p, s') → RCov s'
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [evalHA] at h
  | k + 1, wr, n, fr, s, s', p, fr0, hwf, hcok, hcov, hfr, hcf, h => by
    rw [evalHA] at h
    cases hn : s.nodes[n]? with
    | none => simp [hn] at h
    | some e =>
      have hE := absN_eq (a := s.atoms) (hwf.nodes.kids n e hn) hn
      cases hrow : e.row with
      | app f x hd =>
        simp only [hn, hrow] at h
        obtain ⟨⟨p1, s1⟩, h1, h⟩ := ebind_ok.mp h
        obtain ⟨⟨v, s2⟩, h2, h⟩ := ebind_ok.mp h
        have hEn : absN s.atoms s.nodes n =
            .app (absN s.atoms s.nodes f) (absN s.atoms s.nodes x) := by rw [hE, hrow]; rfl
        have hcf' : Covers (.app (absN s.atoms s.nodes f) (absN s.atoms s.nodes x))
            (absF s fr).slots := hEn ▸ hcf
        have hxn : x < n := hwf.nodes.kids n e hn x (by rw [hrow]; simp [NRec.kids])
        obtain ⟨hle1, hwf1, hc1, -⟩ := evalHA_sim hops k wr f fr s s1 p1 fr0 hwf hcok hfr h1
        have hcov1 := evalHA_rcov hops k wr f fr s s1 p1 fr0 hwf hcok hcov hfr hcf'.app.1 h1
        dsimp only at h
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        exact eval_rcov hops hwf1 hc1 hcov1 (hle1.frames fr fr0 hfr)
          (CovF.mono hwf hle1 (Nat.lt_trans hxn (lt_of_get hn)) hfr hcf'.app.2) h2
      | _ =>
        simp only [hn, hrow] at h
        obtain ⟨⟨h1, s1⟩, hev, h⟩ := ebind_ok.mp h
        dsimp only at h
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        exact eval_rcov hops hwf hcok hcov hfr hcf hev

/-! ## The projection step at a constructor application -/

/-- `reduce_proj_core` after the literal tests, on the row of the subject's head. -/
def projRow (s : State) (sn i : Nat) (args : List Nat) : VRec → Option Nat
  | .const k ls =>
    match (s.ct sn).tbl with
    | some (tc, np, nf, nl) =>
      if k = tc ∧ i < nf ∧ args.length = np + nf ∧ (s.atoms.lvls ls).length = nl ∧
          (s.ct tc).kind = 5 ∧ args.length ≤ (s.ct tc).arity then args[np + i]?
      else none
    | none => none
  | _ => none

/-- **`reduce_proj_core`, constructor case**: field `i` of structure `sn` at the reduced
subject `c`. -/
def projCtor2 (s : State) (sn i c : Nat) : Option Nat :=
  projRow s sn i (headArgs2 s c).2 (rowD s (headArgs2 s c).1)

theorem projRow_of_kind {s : State} {sn i : Nat} {args : List Nat} {r : VRec} (h : r.kind ≠ 3) :
    projRow s sn i args r = none := by
  cases r <;> first | rfl | exact absurd rfl h

theorem kindOf_eq_five {o : Option ConstantInfo} :
    kindOf o = 5 ↔ ∃ cv np nf ind, o = some (.ctorInfo cv np nf ind) := by
  constructor
  · intro h
    cases o with
    | none => exact nomatch h
    | some ci => cases ci <;> first | exact ⟨_, _, _, _, rfl⟩ | exact nomatch h
  · rintro ⟨cv, np, nf, ind, rfl⟩; rfl

theorem projStep_not_const {env : Env} {N : Name} {i : Nat} {C : Val}
    (h : kindV C.headArgs.1 ≠ 3) : projStep env N i C = none := by
  unfold projStep
  obtain ⟨hd, args, hha⟩ : ∃ hd args, C.headArgs = (hd, args) := ⟨_, _, rfl⟩
  rw [hha] at h ⊢
  cases hd <;> first | rfl | exact absurd rfl h

/-- **The constructor case of `reduce_proj_core` is L1's `projStep`.** -/
theorem projCtor2_spec {env : Env} {s : State} (hI : Inv s) (hct : CtOK env s) {c : Nat}
    {C : Val} (hc : VR s c C) (sn i : Nat) :
    projStep env (s.atoms.name sn) i C = (projCtor2 s sn i c).map (absV s) ∧
      ∀ r, projCtor2 s sn i c = some r → VOK s r := by
  obtain ⟨hha, hh, hargs⟩ := headArgs2_spec hI hc
  obtain ⟨r, hr⟩ := get_of_lt hh.2
  have hkd := kind_abs hI.wf hr
  unfold projCtor2
  rw [rowD_of hr]
  by_cases hk3 : r.kind = 3
  · obtain ⟨k, ls, rfl⟩ := row_const_of_kind hk3
    have hcst := absV_const hI.wf hr
    have hok : ∀ r', (projRow s sn i (headArgs2 s c).2 (.const k ls)) = some r' → VOK s r' := by
      intro r' h'
      simp only [projRow] at h'
      split at h'
      · split at h'
        · exact hargs r' (List.mem_of_getElem? h')
        · exact nomatch h'
      · exact nomatch h'
    refine ⟨?_, hok⟩
    unfold projStep Env.findProj?
    rw [hha, hcst]
    have ht := hct.tbl sn
    simp only [projRow]
    cases htb : (s.ct sn).tbl with
    | none =>
      cases hft : env.findTable? (s.atoms.name sn) with
      | none => rfl
      | some t => rw [htb, hft] at ht; exact ht.elim
    | some q =>
      obtain ⟨tc, np, nf, nl⟩ := q
      cases hft : env.findTable? (s.atoms.name sn) with
      | none => rw [htb, hft] at ht; exact ht.elim
      | some t =>
        rw [htb, hft] at ht
        obtain ⟨h1, rfl, rfl, rfl⟩ := ht
        dsimp only
        by_cases hi : i < t.numFields
        · simp only [hi, ↓reduceIte, true_and]
          have hkk := hct.kind tc
          rw [h1] at hkk
          show (match env.find? t.ctor with
            | some (.ctorInfo cvC _ _ _) =>
              if s.atoms.name k = t.ctor ∧ i < t.numFields ∧
                  ((headArgs2 s c).2.map (absV s)).length = t.numParams + t.numFields ∧
                  (s.atoms.lvls ls).length = t.levelParams.length ∧
                  (Expr.peelPis ((headArgs2 s c).2.map (absV s)).length cvC.type).isSome = true
              then ((headArgs2 s c).2.map (absV s))[t.numParams + i]?
              else none
            | _ => none) = _
          rw [List.length_map]
          by_cases hk5 : (s.ct tc).kind = 5
          · obtain ⟨cv, np', nf', ind, hfd⟩ := kindOf_eq_five.mp (hkk ▸ hk5)
            rw [hfd]
            dsimp only
            have hctor := (hct.ctor tc cv np' nf' ind (by rw [h1]; exact hfd)).2.2
            have hname : s.atoms.name k = t.ctor ↔ k = tc := by
              rw [← h1]
              exact ⟨fun h => hI.inj.name _ _ h, fun h => by rw [h]⟩
            by_cases hcond : k = tc ∧ (headArgs2 s c).2.length = t.numParams + t.numFields ∧
                (s.atoms.lvls ls).length = t.levelParams.length ∧
                (headArgs2 s c).2.length ≤ (s.ct tc).arity
            · obtain ⟨c1, c2, c3, c4⟩ := hcond
              rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hname.mpr c1, hi, c2, c3, (hctor _).mp c4⟩),
                ite_eq_left_of_eq_true _ _ (eq_true ⟨c1, c2, c3, hk5, c4⟩), List.getElem?_map]
            · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h =>
                  hcond ⟨hname.mp h.1, h.2.2.1, h.2.2.2.1, (hctor _).mpr h.2.2.2.2⟩),
                ite_eq_right_of_eq_false _ _ (eq_false fun h => hcond ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩)]
              rfl
          · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hk5 h.2.2.2.1)]
            have hne : ∀ cv np' nf' ind, env.find? t.ctor ≠ some (.ctorInfo cv np' nf' ind) :=
              fun cv np' nf' ind hfd => hk5 (hkk ▸ kindOf_eq_five.mpr ⟨_, _, _, _, hfd⟩)
            cases hfd : env.find? t.ctor with
            | none => rfl
            | some ci => cases ci <;> first | rfl | exact absurd hfd (hne _ _ _ _)
        · simp only [hi, ↓reduceIte, false_and, and_false, Option.map_none]
  · rw [projRow_of_kind hk3]
    refine ⟨?_, fun _ h => nomatch h⟩
    rw [projStep_not_const (by rw [hha, hkd]; exact hk3)]
    rfl

/-! ## The steps that are still parameters -/

/-- The relation of ι's result. -/
def OptPR (s : State) (o : Option (Nat × List Nat)) (o' : Option (Val × List Val)) : Prop :=
  match o, o' with
  | some p, some p' => VR s p.1 p'.1 ∧ VRs s p.2 p'.2
  | none, none => True
  | _, _ => False

/-- **The steps not yet defined on the flat stores.**

* `iota wc wh c ls args`: ι at the recursor `c` with level list `ls` on the spine `args`
  (`iota` of `12_red.pk` before its final `apply_all`): the reduct and the arguments left.
* `projLit sn i c`: `reduce_proj_core` at a string or byte-array literal `c`. -/
structure Sub where
  iota : (Nat → K Nat) → (Nat → K Nat) → Nat → Nat → List Nat → K (Option (Nat × List Nat))
  projLit : Nat → Nat → Nat → K (Option Nat)

section Sims
variable {env : Env} {tr : Nat → Option Snap}

/-- The statements of the parameters, against L1's `iotaFireS` (with `prepareMajorS` and the
origin hook `rcS`) and `projLit`. -/
structure Sub.OK (Sb : Sub) (env : Env) (tr : Nat → Option Snap) (O : OracleS St) : Prop where
  iota : ∀ wc2 wh2 wcS whS, RedSim env tr wc2 wcS → RedSim env tr wh2 whS →
    ∀ c ls args N us Args,
      Sim env tr (fun s => s.atoms.name c = N ∧ (ls < s.atoms.nls ∧ s.atoms.lvls ls = us) ∧
          VRs s args Args) (Sb.iota wc2 wh2 c ls args)
        (iotaFireS O env tick (rcS (Policy.trace tr)) wcS (prepareMajorS O env wcS whS N) N us
          Args)
        OptPR
  projLit : ∀ sn i c N C, Sim env tr (fun s => s.atoms.name sn = N ∧ VR s c C) (Sb.projLit sn i c)
    (Pure.pure (NM.projLit env N i C) : NM.M St (Option Val)) OptR

/-! ## The projection step -/

/-- **`reduce_proj_core`**: the literal cases, else the constructor case. -/
def proj2 (Sb : Sub) (sn i c : Nat) : K (Option Nat) :=
  K.read (fun s => (rowD s c).kind) >>= fun kd =>
    if kd = 2 then Sb.projLit sn i c else K.read (fun s => projCtor2 s sn i c)

theorem projLit_not_lit {N : Name} {i : Nat} {C : Val} (h : kindV C ≠ 2) :
    projLit env N i C = none := by
  cases C <;> first | rfl | exact absurd rfl h

theorem sim_proj {Sb : Sub} {O : OracleS St} (hSb : Sb.OK env tr O) (sn i c : Nat) (N : Name)
    (C : Val) :
    Sim env tr (fun s => s.atoms.name sn = N ∧ VR s c C) (proj2 Sb sn i c)
      (Pure.pure (projRed env N i C) : NM.M St (Option Val)) OptR := by
  unfold proj2
  refine Sim.readL fun s0 hI0 ⟨hN, hc⟩ => ?_
  have hkd := VR.kind hI0 hc
  by_cases hk2 : (rowD s0 c).kind = 2
  · simp only [hk2, ↓reduceIte]
    have hps : projStep env N i C = none := by
      refine projStep_not_const ?_
      rw [headArgs_of_kind (by rw [hkd, hk2]; decide), hkd, hk2]
      decide
    have : projRed env N i C = projLit env N i C := by unfold projRed; rw [hps]
    rw [this]
    refine Sim.pre (hSb.projLit sn i c N C) ?_
    rintro s hI rfl
    exact ⟨hN, hc⟩
  · simp only [hk2, ↓reduceIte]
    have hpl : projLit env N i C = none := projLit_not_lit (by rw [hkd]; exact hk2)
    have : projRed env N i C = projStep env N i C := by
      unfold projRed; rw [hpl]; cases projStep env N i C <;> rfl
    rw [this]
    refine Sim.readT fun s hI hct hs => ?_
    subst hs
    obtain ⟨h1, h2⟩ := projCtor2_spec hI hct hc sn i
    rw [hN] at h1
    exact ⟨h1, h2⟩

/-! ## `core_step` -/

/-- The row of a node id. -/
def nodeRow (s : State) (n : Nat) : Option NRec := (s.nodes[n]?).map (·.row)

/-- **`core_step`** at a thunk, an application or a projection (`12_red.pk:38-66`).  The
policy point of L1's hook at the step comes first in every case. -/
def core2 (ops : AtomOps) (Sb : Sub) (k : Nat) (ap : Nat → List Nat → K Nat)
    (wc wh : Nat → K Nat) (v : Nat) : K (Option Nat) :=
  K.read (fun s => rowD s v) >>= fun r =>
    match r with
    | .thunk n f =>
      K.read (fun s => nodeRow s n) >>= fun nr =>
        match nr with
        | some (.letE _ _ _) => K.hook (zeta2 ops k v) >>= fun z => pure (some z)
        | some (.app _ _ _) =>
          K.hook (evalHA ops true k n f) >>= fun p => ap p.1 p.2 >>= fun r => pure (some r)
        | _ => K.fail .internal
    | .proj sn i subj => K.snap >>= fun _ => wc subj >>= fun c => proj2 Sb sn i c
    | .app h args =>
      K.snap >>= fun _ =>
        K.read (fun s => (rowD s h, s.ct)) >>= fun q =>
          match q.1 with
          | .lam _ _ => ap h args >>= fun r => pure (some r)
          | .thunk _ _ => ap h args >>= fun r => pure (some r)
          | .const c ls =>
            if (q.2 c).kind = 6 then
              Sb.iota wc wh c ls args >>= fun o =>
                match o with
                | none => pure none
                | some p => ap p.1 p.2 >>= fun r => pure (some r)
            else pure none
          | .proj _ _ _ =>
            wc h >>= fun hp =>
              if hp = h then pure none else ap hp args >>= fun r => pure (some r)
          | _ => pure none
    | _ => K.fail .internal

theorem M.pure_bind {σ α β : Type} (a : α) (f : α → NM.M σ β) :
    ((Pure.pure a : NM.M σ α) >>= f) = f a := by
  funext st; rfl

theorem kindOf_eq_six {o : Option ConstantInfo} :
    kindOf o = 6 ↔ ∃ cv mI rP isK rules, o = some (.recInfo cv mI rP isK rules) := by
  constructor
  · intro h
    cases o with
    | none => exact nomatch h
    | some ci => cases ci <;> first | exact ⟨_, _, _, _, _, rfl⟩ | exact nomatch h
  · rintro ⟨cv, mI, rP, isK, rules, rfl⟩; rfl

theorem iotaFireS_not_rec {σ : Type} {O : OracleS σ} {tk : NM.M σ Unit}
    {rc : Expr → Frame → NM.M σ Unit} {wc prep : Val → NM.M σ Val} {c : Name} {us : List Level}
    {all : List Val} (h : kindOf (env.find? c) ≠ 6) :
    iotaFireS O env tk rc wc prep c us all = Pure.pure none := by
  unfold iotaFireS
  split
  · rename_i hf; exact absurd (kindOf_eq_six.mpr ⟨_, _, _, _, _, hf⟩) h
  · rfl

theorem appStepS_other {σ : Type} {O : OracleS σ} {tk : NM.M σ Unit}
    {rc : Expr → Frame → NM.M σ Unit} {ap : Val → List Val → NM.M σ Val}
    {wc wh : Val → NM.M σ Val} {H : Val} {args : List Val} (h5 : kindV H ≠ 5)
    (h9 : kindV H ≠ 9) (h3 : kindV H ≠ 3) (h8 : kindV H ≠ 8) :
    appStepS O env tk rc ap wc wh H args = Pure.pure none := by
  cases H <;>
    first | rfl | exact absurd rfl h5 | exact absurd rfl h9 | exact absurd rfl h3 |
      exact absurd rfl h8

theorem Sim.readL0 {α γ δ : Type} {s0 : State} {f : State → α} {f2 : α → K γ}
    {mS : NM.M St δ} {Q : State → γ → δ → Prop}
    (h : Inv s0 → CtOK env s0 → Sim env tr (fun s => s = s0) (f2 (f s0)) mS Q) :
    Sim env tr (fun s => s = s0) (K.read f >>= f2) mS Q :=
  Sim.readLT fun s1 hI hs hct _ => by subst hs; exact h hI hct

/-- A step that ends in `some` of the result of `apply_all`. -/
theorem sim_apSome {ap2 : Nat → List Nat → K Nat} {apS : Val → List Val → NM.M St Val}
    (hap : ApSim env tr ap2 apS) {pre : State → Prop} {f : Nat} {args : List Nat} {F : Val}
    {Args : List Val} (hp : ∀ s, Inv s → pre s → VR s f F ∧ VRs s args Args) :
    Sim env tr pre (ap2 f args >>= fun r => pure (some r))
      (apS F Args >>= fun r => pure (some r)) OptR :=
  Sim.bind ((hap f args F Args).pre hp) fun r R =>
    Sim.pure fun s hI h => ⟨by rw [← h.1.2]; rfl, fun r' hr' => by cases hr'; exact h.1.1⟩

/-- **`core_step` on the flat stores is L1's `coreStepS` with its origin hook.** -/
theorem sim_core {ops : AtomOps} {Sb : Sub} {O : OracleS St} (hops : ops.OK)
    (hk : ops.KeepsInj) (hSb : Sb.OK env tr O) (k : Nat) {ap2 : Nat → List Nat → K Nat}
    {wc2 wh2 : Nat → K Nat} {apS : Val → List Val → NM.M St Val} {wcS whS : Val → NM.M St Val}
    (hap : ApSim env tr ap2 apS) (hwc : RedSim env tr wc2 wcS) (hwh : RedSim env tr wh2 whS)
    (v : Nat) (X : Val) :
    Sim env tr (fun s => VR s v X) (core2 ops Sb k ap2 wc2 wh2 v)
      (putOrgs (Policy.trace tr) (orgsCore X) >>= fun _ =>
        coreStepS O env tick (rcS (Policy.trace tr)) apS wcS whS X) OptR := by
  unfold core2
  refine Sim.readL fun s0 hI0 hv => ?_
  obtain ⟨r, hr⟩ := get_of_lt hv.1.2
  have hX : X = absRow s0.atoms s0.nodes s0.frames (absV s0) r := by
    rw [← hv.2, hI0.wf.absV_eq hr]
  have hok := hI0.wf.rows v r hr
  rw [rowD_of hr]
  cases r with
  | thunk n f =>
    obtain ⟨⟨e, he, -⟩, fr0, hfr, -⟩ := hok
    have hXt : X = .thunk (absN s0.atoms s0.nodes n) (absF s0 f).inst (absF s0 f).slots := by
      rw [hX]; simp only [absRow, absEnv_of hfr, absF_of hfr]
    have hE := absN_eq (a := s0.atoms) (hI0.wf.nodes.kids n e he) he
    dsimp only
    refine Sim.readL0 fun _ _ => ?_
    have hnr : nodeRow s0 n = some e.row := by simp [nodeRow, he]
    rw [hnr]
    cases hrow : e.row with
    | letE ty x b =>
      dsimp only
      refine Sim.bind (R := fun s1 z _ => VOK s1 z ∧ ∃ ty' x' b' inst slots,
          X = .thunk (.letE ty' x' b') inst slots ∧
            zetaStep x' b' ⟨inst, slots⟩ = some (absV s1 z))
        (sim_hook hk (wr := true) fun s z s' hI hs hm => ?_) fun z _ => ?_
      · subst hs
        obtain ⟨hle, hwf', hc', hr', ty', x', b', inst, slots, hA, hz, hfr'⟩ :=
          zeta2_sim hops hI.wf hI.cok hr he hrow hm
        rw [hv.2] at hA hfr'
        exact ⟨hwf', hc', zeta2_rcov hops hI.wf hI.cok hI.cov hr he hrow hm, hfr', hr',
          _, _, _, _, _, hA, hz⟩
      · refine Sim.fix fun s1 hI1 ⟨⟨hz0, ty', x', b', inst, slots, hA, hz⟩, _⟩ => ?_
        subst hA
        simp only [coreStepS, hz]
        exact Sim.pure (by rintro s hI rfl; exact ⟨rfl, fun r hr => by cases hr; exact hz0⟩)
    | app fn x hd =>
      dsimp only
      rw [hrow] at hE
      have hN : absN s0.atoms s0.nodes n =
          .app (absN s0.atoms s0.nodes fn) (absN s0.atoms s0.nodes x) := hE
      rw [hN] at hXt
      subst hXt
      refine Sim.bind (R := fun s1 p _ => VOK s1 p.1 ∧ (∀ y ∈ p.2, VOK s1 y) ∧
          evalHeadArgs (.app (absN s0.atoms s0.nodes fn) (absN s0.atoms s0.nodes x))
            ⟨(absF s0 f).inst, (absF s0 f).slots⟩ = some (absV s1 p.1, p.2.map (absV s1)))
        (sim_hook hk (wr := true) fun s p s' hI hs hm => ?_) fun p _ => ?_
      · subst hs
        obtain ⟨hle, hwf', hc', hp1, hp2, hev, hfr'⟩ := evalHA_sim hops k true n f _ _ p fr0
          hI.wf hI.cok hfr hm
        rw [hN] at hev hfr'
        exact ⟨hwf', hc', evalHA_rcov hops k true n f _ _ p fr0 hI.wf hI.cok hI.cov hfr
          (hI.cov v _ hr) hm, hfr', hp1, hp2, hev⟩
      · refine Sim.fix fun s1 hI1 ⟨⟨hp1, hp2, hev⟩, _⟩ => ?_
        simp only [coreStepS, hev]
        exact sim_apSome hap (by rintro s hI rfl; exact ⟨⟨hp1, rfl⟩, hp2, rfl⟩)
    | _ => exact Sim.fail
  | proj sn i subj =>
    have hXp : X = .proj (s0.atoms.name sn) i (absV s0 subj) := hX
    subst hXp
    dsimp only
    simp only [coreStepS]
    refine Sim.bind sim_snap fun _ _ => ?_
    refine Sim.bind ((hwc subj (absV s0 subj)).pre (by
      rintro s hI ⟨-, s', hI', rfl, hle⟩
      exact VR.mono hI'.wf hle ⟨⟨hok.1, Nat.lt_trans hok.2 hv.1.2⟩, rfl⟩)) fun c C => ?_
    refine Sim.pre (sim_proj hSb sn i c (s0.atoms.name sn) C) ?_
    rintro s hI ⟨hc, s2, hI2, ⟨-, s', hI', rfl, hle⟩, hle2⟩
    exact ⟨by rw [(hle.trans hle2).atoms.name], hc⟩
  | app h args =>
    obtain ⟨⟨hhd, hargs⟩, -, rh, hrh, -⟩ := hok
    have hXa : X = .app (absV s0 h) (args.map (absV s0)) := hX
    subst hXa
    have hh : VR s0 h (absV s0 h) := ⟨⟨hhd.1, Nat.lt_trans hhd.2 hv.1.2⟩, rfl⟩
    have hargs' : VRs s0 args (args.map (absV s0)) :=
      ⟨fun y hy => ⟨(hargs y hy).1, Nat.lt_trans (hargs y hy).2 hv.1.2⟩, rfl⟩
    have hkh := kind_abs hI0.wf hrh
    dsimp only
    simp only [coreStepS]
    refine Sim.bind sim_snap fun _ _ => ?_
    refine Sim.readLT fun s1 hI1 ⟨_, s0', hI0', hs, hle⟩ hct _ => ?_
    subst s0'
    rw [rowD_of (hle.vals h rh hrh)]
    have hh1 := hh.mono hI0.wf hle
    have hargs1 := hargs'.mono hI0.wf hle
    cases rh with
    | lam n f =>
      obtain ⟨ty, b, hF⟩ := absV_lam hI0.wf hrh
      rw [hF] at hh1 ⊢
      simp only [appStepS]
      exact sim_apSome hap (by rintro s hI rfl; exact ⟨hh1, hargs1⟩)
    | thunk n f =>
      have hF : absV s0 h = .thunk _ _ _ := hI0.wf.absV_eq hrh
      rw [hF] at hh1 ⊢
      simp only [appStepS]
      exact sim_apSome hap (by rintro s hI rfl; exact ⟨hh1, hargs1⟩)
    | const c ls =>
      have hF := absV_const hI0.wf hrh
      have hls : ls < s0.atoms.nls := hI0.wf.rows h _ hrh
      rw [hF] at hh1 ⊢
      simp only [appStepS]
      have hkk := hct.kind c
      rw [hle.atoms.name] at hkk
      by_cases hk6 : (s1.ct c).kind = 6
      · simp only [hk6, ↓reduceIte]
        refine Sim.bind ((hSb.iota _ _ _ _ hwc hwh c ls args _ _ _).pre (by
          rintro s hI rfl
          exact ⟨hle.atoms.name ▸ rfl,
            ⟨Nat.lt_of_lt_of_le hls hle.atoms.nls, hle.atoms.lvls ls hls⟩, hargs1⟩)) fun o o' => ?_
        refine Sim.fix fun s2 hI2 ⟨ho, _⟩ => ?_
        cases o with
        | none =>
          cases o' with
          | none => exact Sim.pure fun _ _ _ => ⟨rfl, fun _ h => nomatch h⟩
          | some p' => exact ho.elim
        | some p =>
          cases o' with
          | none => exact ho.elim
          | some p' => exact sim_apSome hap (by rintro s hI rfl; exact ho)
      · simp only [hk6, ↓reduceIte]
        rw [iotaFireS_not_rec (by rw [← hkk]; exact hk6), M.pure_bind]
        exact Sim.pure fun _ _ _ => ⟨rfl, fun _ h => nomatch h⟩
    | proj sn i subj =>
      have hF : absV s0 h = .proj (s0.atoms.name sn) i (absV s0 subj) := hI0.wf.absV_eq hrh
      rw [hF] at hh1 ⊢
      simp only [appStepS]
      refine Sim.bind ((hwc h _).pre (by rintro s hI rfl; exact hh1)) fun hp HP => ?_
      refine Sim.fix fun s2 hI2 ⟨hhp, s1', hI1', hs, hle2⟩ => ?_
      subst s1'
      have hh2 := hh1.mono hI1.wf hle2
      by_cases he : hp = h
      · have hE : HP = .proj (s0.atoms.name sn) i (absV s0 subj) := by
          rw [← hhp.2, ← hh2.2, he]
        simp only [he, hE, ↓reduceIte]
        exact Sim.pure fun _ _ _ => ⟨rfl, fun _ h => nomatch h⟩
      · have hE : HP ≠ .proj (s0.atoms.name sn) i (absV s0 subj) := by
          rw [← hhp.2, ← hh2.2]
          exact fun h' => he ((absV_eq_iff hI2.wf hI2.inj hhp.1.2 hh2.1.2).mp h')
        simp only [he, hE, ↓reduceIte]
        exact sim_apSome hap (by
          rintro s hI rfl; exact ⟨hhp, hargs1.mono hI1.wf hle2⟩)
    | _ =>
      dsimp only
      rw [appStepS_other (by rw [hkh]; simp [VRec.kind]) (by rw [hkh]; simp [VRec.kind])
        (by rw [hkh]; simp [VRec.kind]) (by rw [hkh]; simp [VRec.kind])]
      exact Sim.pure fun _ _ _ => ⟨rfl, fun _ h => nomatch h⟩
  | _ => exact Sim.fail

end Sims

end NM.L2

#print axioms NM.L2.evalHA_sim
#print axioms NM.L2.projCtor2_spec
#print axioms NM.L2.sim_core
