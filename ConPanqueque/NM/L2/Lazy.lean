import ConPanqueque.NM.L2.Conv

/-!
# NM/L2/Lazy: one round of `cv_lazy` on the flat stores (U6)

The rules of `lazyStepS` (`NM/S/ConvRules`), in L1's order, each against the L1 text for every
callee that simulates:

* `LvlCmp`, `LvlCmp.OK`: **the level-comparison service** (`lv_eq`, `lvs_eq` of `02_lvl.pk`;
  the table `T_LVEQ` is a cache of a pure function, below L2a).
* `piKids`, `piKids_spec`: what a `∀` row holds (domain node, body node, frame).
* `sim_fresh2`: `fresh(l, d)` of `10_store.pk` is `fresh (max l d.vd) d`.
* `piCod2`, `sim_piCod`: `pi_cod(w, x)` at a `∀` row (`fr_open`, the non-writing `eval`).
* `convPi2`, **`sim_convPi`**: `cv_pi` (`14_cv.pk`) is `convPiS`.
* `extRule2`, `lamRule2`, **`sim_lamRule`**: `lam_rule` is `lamRuleS` (`extRuleS` at a type,
  `conv_u` without one).
* `natRule2`, **`sim_natRule`**: the `Nat` rule (`nat_zero_like`, `nat_pred_of`) is `natRuleS`.
* `lazyRest2`, `sim_lazyRest`: the literal step of either side, then the δ phase.
* `lazyStep2`, **`sim_lazyStep`**: the quick tests (identity, two sorts, two `∀`, two `λ`, two
  literals) in front, against `lazyStepS`.
-/

namespace NM.L2
open ConLeche ConLeche.Rules

section
variable {env : Env} {tr : Nat → Option Snap} {α β γ δ : Type}

/-! ## The level-comparison service -/

/-- **`lv_eq`, `lvs_eq`** (`02_lvl.pk`): pure functions of the level stores (their memo
`T_LVEQ` is below L2a). -/
structure LvlCmp where
  eq : Atoms → Nat → Nat → Bool
  eqs : Atoms → Nat → Nat → Bool

/-- Their contract: `Level.isEquiv` of the two levels, `Level.isEquivList` of the two lists. -/
structure LvlCmp.OK (c : LvlCmp) : Prop where
  eq : ∀ (a : Atoms) (l1 l2 : Nat), l1 < a.nl → l2 < a.nl →
    c.eq a l1 l2 = Level.isEquiv (a.lvl l1) (a.lvl l2)
  eqs : ∀ (a : Atoms) (l1 l2 : Nat), l1 < a.nls → l2 < a.nls →
    c.eqs a l1 l2 = Level.isEquivList (a.lvls l1) (a.lvls l2)

/-! ## Store steps -/

/-- What a `∀` row holds: the domain node, the body node, the frame. -/
def piKids (s : State) (v : Nat) : Option (Nat × Nat × Nat) :=
  match rowD s v with
  | .pi n f =>
    match nodeRow s n with
    | some (.pi d b) => some (d, b, f)
    | _ => none
  | _ => none

theorem piKids_spec {s : State} (hI : Inv s) {w : Nat} {W : Val} (hw : VR s w W) :
    (∃ pd pb pf ty b fr, piKids s w = some (pd, pb, pf) ∧ W = .pi ty b fr.inst fr.slots ∧
        Covers (.forallE ty b) fr.slots ∧ NR s pd ty ∧ NR s pb b ∧ FR s pf fr) ∨
      (piKids s w = none ∧ kindV W ≠ 6) := by
  obtain ⟨r, hr⟩ := get_of_lt hw.1.2
  have hkd : kindV W = r.kind := by rw [← hw.2]; exact kind_abs hI.wf hr
  by_cases hk : r.kind = 6
  · obtain ⟨pn, pf, rfl⟩ := row_pi_of_kind hk
    obtain ⟨e, pd, pb, ty', b', fr', he, hrow, hW, hcp, hnpd, hnpb, hpf⟩ := VR.piRow hI hw hr
    refine .inl ⟨pd, pb, pf, ty', b', fr', ?_, hW, hcp, hnpd, hnpb, hpf⟩
    simp [piKids, rowD_of hr, nodeRow, he, hrow]
  · refine .inr ⟨?_, by rw [hkd]; exact hk⟩
    unfold piKids
    rw [rowD_of hr]
    cases r <;> first | rfl | exact absurd rfl hk

/-- The domain of a `∀` evaluates, and its body under any binding. -/
theorem pi_evals {s : State} (hI : Inv s) {pd pb : Nat} {ty b : Expr} {fr : Frame}
    (hnd : NR s pd ty) (hnb : NR s pb b) (hcp : Covers (.forallE ty b) fr.slots) :
    Covers ty fr.slots ∧ (∃ dom, NM.eval ty fr = some dom) ∧
      ∀ X : Val, X.isDummy = false → Covers b (X :: fr.slots) ∧
        ∃ cod, NM.eval b (trimFor b ⟨fr.inst, X :: fr.slots⟩) = some cod := by
  have hFty : ty.hasFvar = false := by rw [← hnd.2]; exact absN_noFvar hI.wf.nodes pd
  have hFb : b.hasFvar = false := by rw [← hnb.2]; exact absN_noFvar hI.wf.nodes pb
  have hcd : Covers ty fr.slots := hcp.mono fun i hi => by simp [Expr.hasLooseBVar, hi]
  refine ⟨hcd, eval_total hcd hFty, fun X hX => ?_⟩
  have hcb : Covers b (X :: fr.slots) :=
    Covers.cons (fun i hi => by simp [Expr.hasLooseBVar, hi]) hcp hX
  exact ⟨hcb, eval_total (fr := trimFor b ⟨fr.inst, X :: fr.slots⟩) (trimFor_covers hcb) hFb⟩

/-- **`fresh(l, d)`** (`10_store.pk`): the variable of type `d` at level `max l (vd d)`. -/
theorem sim_fresh2 {l d : Nat} {D : Val} :
    Sim env tr (fun s => VR s d D) (K.lift (fresh2 l d))
      (Pure.pure (fresh (max l D.vd) D) : NM.M St Val) VR := by
  refine Sim.lift fun s v s' hI hd hm => ?_
  obtain ⟨hle, hwf, hc, hat, hv, habs⟩ := fresh2_spec hI.wf hd.1 hm
  refine ⟨hle, hwf, hI.cok.mono hI.wf hle hc, hat ▸ hI.inj, by rw [hc], by rw [hc],
    hI.cov.plain hI.wf hle (fresh2_plain hm), hv, ?_⟩
  rw [habs, hd.2]

/-- **`pi_cod(w, x)`** at a `∀` row (`13_tc.pk`, `pi_cod_og` with `cod = 0`): `fr_open`, then
the non-writing `eval` of the body. -/
def piCod2 (ops : AtomOps) (k pb pf x : Nat) : K Nat :=
  K.lift (frMake pf pb [x]) >>= fun f2 => K.lift (eval ops false k pb f2)

theorem sim_piCod {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {k pb pf x : Nat}
    {b : Expr} {fr : Frame} {X C : Val} (hcb : Covers b (X :: fr.slots))
    (hC : NM.eval b (trimFor b ⟨fr.inst, X :: fr.slots⟩) = some C) :
    Sim env tr (fun s => NR s pb b ∧ FR s pf fr ∧ VR s x X) (piCod2 ops k pb pf x)
      (Pure.pure C : NM.M St Val) VR := by
  refine Sim.fix fun s0 hI0 ⟨hnb, hf, hx⟩ => ?_
  unfold piCod2
  refine Sim.bindLF (b := trimFor b ⟨fr.inst, X :: fr.slots⟩) (R := FR)
    ((sim_frOpen (fr := fr)).pre (by rintro s - rfl; exact ⟨hnb, hf, hx⟩))
    fun f2 s1 hI1 hle1 hf2 => ?_
  exact (sim_evalP hops hk (trimFor_covers hcb) hC).pre (by
    rintro s - rfl; exact ⟨hnb.mono hI0.wf hle1, hf2⟩)

theorem VR.vd {s : State} {v : Nat} {X : Val} (h : VR s v X) : vdOf s v = X.vd := by
  unfold vdOf; rw [h.2]

/-! ## `∀` against `∀` -/

/-- **`cv_pi`** (`14_cv.pk`): the domains, then the codomains under one variable of the RIGHT
domain at the larger of the two depths. -/
def convPi2 (ops : AtomOps) (k : Nat) (cv2 : Nat → Nat → Option Nat → K Bool) (a b : Nat) :
    K Bool :=
  K.read (fun s => (piKids s a, piKids s b, max (vdOf s a) (vdOf s b))) >>= fun q =>
    match q.1, q.2.1 with
    | some (d1, b1, f1), some (d2, b2, f2) =>
      K.lift (eval ops false k d1 f1) >>= fun da =>
        K.lift (eval ops false k d2 f2) >>= fun db =>
          K.snap >>= fun _ => K.snap >>= fun _ =>
            cv2 da db none >>= fun ok =>
              match ok with
              | false => pure false
              | true =>
                K.lift (fresh2 q.2.2 db) >>= fun x =>
                  piCod2 ops k b1 f1 x >>= fun ca =>
                    piCod2 ops k b2 f2 x >>= fun cb =>
                      K.snap >>= fun _ => K.snap >>= fun _ => cv2 ca cb none
    | _, _ => K.fail .internal

/-- **`cv_pi` is L1's `convPiS`.** -/
theorem sim_convPi {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {k : Nat}
    {cv2 : Nat → Nat → Option Nat → K Bool} {cvS : Val → Val → Option Val → NM.M St Bool}
    (hcv : TCvSim env tr cv2 cvS) (a b : Nat) (X Y : Val) :
    Sim env tr (fun s => VR s a X ∧ VR s b Y) (convPi2 ops k cv2 a b)
      (convPiS (rcS (Policy.trace tr)) cvS X Y) BR := by
  unfold convPi2
  refine Sim.readL fun s0 hI0 ⟨ha, hb⟩ => ?_
  dsimp only
  rcases piKids_spec hI0 ha with h1 | ⟨hk1, -⟩
  case inr => rw [hk1]; exact Sim.fail
  obtain ⟨d1, b1, f1, ty₁, bd₁, fr₁, hk1, rfl, hcp1, hnd1, hnb1, hf1⟩ := h1
  rcases piKids_spec hI0 hb with h2 | ⟨hk2, -⟩
  case inr => rw [hk1, hk2]; exact Sim.fail
  obtain ⟨d2, b2, f2, ty₂, bd₂, fr₂, hk2, rfl, hcp2, hnd2, hnb2, hf2⟩ := h2
  rw [hk1, hk2, ha.vd, hb.vd]
  dsimp only
  obtain ⟨hcd1, ⟨dom1, hdom1⟩, hbody1⟩ := pi_evals hI0 hnd1 hnb1 hcp1
  obtain ⟨hcd2, ⟨dom2, hdom2⟩, hbody2⟩ := pi_evals hI0 hnd2 hnb2 hcp2
  have hvd2 : dom2.vd ≤ max (vds fr₁.slots) (vds fr₂.slots) :=
    Nat.le_trans (eval_vd hdom2) (Nat.le_max_right _ _)
  obtain ⟨hcb1, c1, hc1⟩ := hbody1 (fresh (max (vds fr₁.slots) (vds fr₂.slots)) dom2) rfl
  obtain ⟨hcb2, c2, hc2⟩ := hbody2 (fresh (max (vds fr₁.slots) (vds fr₂.slots)) dom2) rfl
  have hvA : (Val.pi ty₁ bd₁ fr₁.inst fr₁.slots).vd = vds fr₁.slots := by rw [Val.vd]
  have hvB : (Val.pi ty₂ bd₂ fr₂.inst fr₂.slots).vd = vds fr₂.slots := by rw [Val.vd]
  rw [hvA, hvB]
  unfold convPiS
  dsimp only
  rw [show (⟨fr₁.inst, fr₁.slots⟩ : Frame) = fr₁ from rfl,
    show (⟨fr₂.inst, fr₂.slots⟩ : Frame) = fr₂ from rfl, hdom1, hdom2]
  dsimp only
  rw [hc1, hc2]
  dsimp only
  refine Sim.bindLF (b := dom1) (R := VR) ((sim_evalP hops hk hcd1 hdom1).pre (by
    rintro s - rfl; exact ⟨hnd1, hf1⟩)) fun da s1 hI1 hle1 hda => ?_
  refine Sim.bindLF (b := dom2) (R := VR) ((sim_evalP hops hk hcd2 hdom2).pre (by
    rintro s - rfl; exact ⟨hnd2.mono hI0.wf hle1, hf2.mono hI0.wf hle1⟩))
    fun db s2 hI2 hle2 hdb => ?_
  refine Sim.bindF sim_snap fun _ _ s3 hI3 hle3 _ => ?_
  refine Sim.bindF sim_snap fun _ _ s4 hI4 hle4 _ => ?_
  have hle04 := ((hle1.trans hle2).trans hle3).trans hle4
  have hdb4 := hdb.mono hI2.wf (hle3.trans hle4)
  unfold andThenS
  refine Sim.bindF ((hcv da db none dom1 dom2 none).pre (by
    rintro s - rfl
    exact ⟨hda.mono hI1.wf ((hle2.trans hle3).trans hle4), hdb4, OTR.none⟩))
    fun ok ok' s5 hI5 hle5 hok => ?_
  subst hok
  cases ok' with
  | false => exact Sim.pure fun _ _ _ => rfl
  | true =>
    dsimp only
    have hle05 := hle04.trans hle5
    refine Sim.bindLF (R := VR)
      ((sim_fresh2 (l := max (vds fr₁.slots) (vds fr₂.slots)) (D := dom2)).pre (by
        rintro s - rfl; exact hdb4.mono hI4.wf hle5)) fun x s6 hI6 hle6 hx => ?_
    rw [Nat.max_eq_left hvd2] at hx
    have hle06 := hle05.trans hle6
    refine Sim.bindLF (b := c1) (R := VR) ((sim_piCod hops hk hcb1 hc1).pre (by
      rintro s - rfl; exact ⟨hnb1.mono hI0.wf hle06, hf1.mono hI0.wf hle06, hx⟩))
      fun ca s7 hI7 hle7 hca => ?_
    have hle07 := hle06.trans hle7
    refine Sim.bindLF (b := c2) (R := VR) ((sim_piCod hops hk hcb2 hc2).pre (by
      rintro s - rfl
      exact ⟨hnb2.mono hI0.wf hle07, hf2.mono hI0.wf hle07, hx.mono hI6.wf hle7⟩))
      fun cb s8 hI8 hle8 hcb => ?_
    refine Sim.bindF sim_snap fun _ _ s9 hI9 hle9 _ => ?_
    refine Sim.bindF sim_snap fun _ _ s10 hI10 hle10 _ => ?_
    exact (hcv ca cb none c1 c2 none).pre (by
      rintro s - rfl
      exact ⟨hca.mono hI7.wf ((hle8.trans hle9).trans hle10),
        hcb.mono hI8.wf (hle9.trans hle10), OTR.none⟩)

/-! ## A λ on either side -/

/-- **`lam_rule` at a type** (`14_cv.pk`): the type as a `∀` (`whnf` unless it is one), both
sides applied to one variable of its domain at the largest of the three depths, compared at the
codomain. -/
def extRule2 (ops : AtomOps) (k : Nat) (cv2 : Nat → Nat → Option Nat → K Bool)
    (wh2 : Nat → K Nat) (ap2 : Nat → List Nat → K Nat) (a b t : Nat) : K Bool :=
  ensurePi2 wh2 t >>= fun w =>
    K.read (fun s => (piKids s w, max (max (vdOf s a) (vdOf s b)) (vdOf s t))) >>= fun q =>
      match q.1 with
      | some (pd, pb, pf) =>
        K.lift (eval ops false k pd pf) >>= fun d =>
          K.lift (fresh2 q.2 d) >>= fun x =>
            K.snap >>= fun _ =>
              ap2 a [x] >>= fun a' =>
                ap2 b [x] >>= fun b' =>
                  piCod2 ops k pb pf x >>= fun c => K.snap >>= fun _ => cv2 a' b' (some c)
      | none => K.fail .internal

/-- **`lam_rule`**: without a type it is `conv_u`. -/
def lamRule2 (ops : AtomOps) (k : Nat) (cv2 : Nat → Nat → Option Nat → K Bool)
    (cu2 : Nat → Nat → K Bool) (wh2 : Nat → K Nat) (ap2 : Nat → List Nat → K Nat) (a b : Nat) :
    Option Nat → K Bool
  | some t => extRule2 ops k cv2 wh2 ap2 a b t
  | none => cu2 a b

theorem sim_extRule {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {k n : Nat}
    {O : OracleS St} {cv2 : Nat → Nat → Option Nat → K Bool}
    {cvS : Val → Val → Option Val → NM.M St Bool} (hcv : TCvSim env tr cv2 cvS)
    {wh2 : Nat → K Nat} (hwh : RedSim env tr wh2 (whnfS (Policy.trace tr) O env n))
    {ap2 : Nat → List Nat → K Nat} {apS : Val → List Val → NM.M St Val}
    (hap : ApSim env tr ap2 apS) (a b t : Nat) (X Y T : Val) :
    Sim env tr (fun s => VR s a X ∧ VR s b Y ∧ VR s t T) (extRule2 ops k cv2 wh2 ap2 a b t)
      (extRuleS (rcS (Policy.trace tr)) cvS (whnfS (Policy.trace tr) O env n) apS X Y T) BR := by
  refine Sim.fix fun s0 hI0 ⟨ha, hb, ht⟩ => ?_
  unfold extRule2 extRuleS
  refine Sim.bindF ((sim_ensurePiW hwh t T).pre (by rintro s - rfl; exact ht))
    fun w W s1 hI1 hle1 ⟨hw, hk6⟩ => ?_
  have ha1 := ha.mono hI0.wf hle1
  have hb1 := hb.mono hI0.wf hle1
  have ht1 := ht.mono hI0.wf hle1
  refine Sim.readL fun s1' _ hs => ?_
  subst hs
  dsimp only
  rcases piKids_spec hI1 hw with h1 | ⟨-, hne⟩
  case inr => exact absurd ((VR.kind hI1 hw).trans hk6) hne
  obtain ⟨pd, pb, pf, ty, bd, fr, hkids, rfl, hcp, hnd, hnb, hf⟩ := h1
  rw [hkids, ha1.vd, hb1.vd, ht1.vd]
  dsimp only
  obtain ⟨hcd, ⟨dom, hdom⟩, hbody⟩ := pi_evals hI1 hnd hnb hcp
  obtain ⟨hcb, cod, hcod⟩ := hbody (fresh (max (extLevel X Y T) dom.vd) dom) rfl
  rw [show (⟨fr.inst, fr.slots⟩ : Frame) = fr from rfl, hdom]
  dsimp only
  rw [hcod]
  dsimp only
  refine Sim.bindLF (b := dom) (R := VR) ((sim_evalP hops hk hcd hdom).pre (by
    rintro s - rfl; exact ⟨hnd, hf⟩)) fun d s2 hI2 hle2 hd => ?_
  refine Sim.bindLF (R := VR)
    ((sim_fresh2 (l := max (max X.vd Y.vd) T.vd) (D := dom)).pre (by
      rintro s - rfl; exact hd)) fun x s3 hI3 hle3 hx => ?_
  have hx' : VR s3 x (fresh (max (extLevel X Y T) dom.vd) dom) := hx
  refine Sim.bindF sim_snap fun _ _ s4 hI4 hle4 _ => ?_
  have hle14 := (hle2.trans hle3).trans hle4
  have hx4 := hx'.mono hI3.wf hle4
  refine Sim.bindF ((hap a [x] X [fresh (max (extLevel X Y T) dom.vd) dom]).pre (by
    rintro s - rfl
    exact ⟨ha1.mono hI1.wf hle14, fun v hv => by
      obtain rfl := List.mem_singleton.mp hv; exact hx4.1, by
      simp only [List.map_cons, List.map_nil]; rw [hx4.2]⟩))
    fun a' A' s5 hI5 hle5 ha' => ?_
  have hx5 := hx4.mono hI4.wf hle5
  refine Sim.bindF ((hap b [x] Y [fresh (max (extLevel X Y T) dom.vd) dom]).pre (by
    rintro s - rfl
    exact ⟨hb1.mono hI1.wf (hle14.trans hle5), fun v hv => by
      obtain rfl := List.mem_singleton.mp hv; exact hx5.1, by
      simp only [List.map_cons, List.map_nil]; rw [hx5.2]⟩))
    fun b' B' s6 hI6 hle6 hb' => ?_
  have hle16 := (hle14.trans hle5).trans hle6
  refine Sim.bindLF (b := cod) (R := VR) ((sim_piCod hops hk hcb hcod).pre (by
    rintro s - rfl
    exact ⟨hnb.mono hI1.wf hle16, hf.mono hI1.wf hle16, hx5.mono hI5.wf hle6⟩))
    fun c s7 hI7 hle7 hc => ?_
  refine Sim.bindF sim_snap fun _ _ s8 hI8 hle8 _ => ?_
  exact (hcv a' b' (some c) A' B' (some cod)).pre (by
    rintro s - rfl
    exact ⟨ha'.mono hI5.wf ((hle6.trans hle7).trans hle8), hb'.mono hI6.wf (hle7.trans hle8),
      OTR.some (hc.mono hI7.wf hle8)⟩)

/-- **`lam_rule` is L1's `lamRuleS`.** -/
theorem sim_lamRule {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {k n : Nat}
    {O : OracleS St} {cv2 : Nat → Nat → Option Nat → K Bool}
    {cvS : Val → Val → Option Val → NM.M St Bool} (hcv : TCvSim env tr cv2 cvS)
    {cu2 : Nat → Nat → K Bool} {cuS : Val → Val → NM.M St Bool} (hcu : CvSim env tr cu2 cuS)
    {wh2 : Nat → K Nat} (hwh : RedSim env tr wh2 (whnfS (Policy.trace tr) O env n))
    {ap2 : Nat → List Nat → K Nat} {apS : Val → List Val → NM.M St Val}
    (hap : ApSim env tr ap2 apS) :
    TCvSim env tr (lamRule2 ops k cv2 cu2 wh2 ap2)
      (lamRuleS (rcS (Policy.trace tr)) cvS cuS (whnfS (Policy.trace tr) O env n) apS) := by
  intro a b A X Y T
  refine Sim.fix fun s0 hI0 ⟨ha, hb, hA⟩ => ?_
  cases A with
  | none =>
    obtain rfl : none = T := hA.2
    exact (hcu a b X Y).pre (by rintro s - rfl; exact ⟨ha, hb⟩)
  | some t =>
    obtain rfl : some (absV s0 t) = T := hA.2
    exact (sim_extRule hops hk hcv hwh hap a b t X Y (absV s0 t)).pre (by
      rintro s - rfl; exact ⟨ha, hb, hA.1 t rfl, rfl⟩)

/-! ## `Nat` literals against constructor forms -/

/-- The number of a `Nat` literal. -/
def natLitV : Val → Option Nat
  | .lit (.natVal n) => some n
  | _ => none

theorem natLitV_some {X : Val} {n : Nat} (h : natLitV X = some n) : X = .lit (.natVal n) := by
  cases X with
  | lit l => cases l with
    | natVal m => simp only [natLitV, Option.some.injEq] at h; rw [h]
    | _ => exact nomatch h
  | _ => exact nomatch h

theorem natLitV_none {X : Val} (h : natLitV X = none) (n : Nat) : X ≠ .lit (.natVal n) := by
  rintro rfl; exact nomatch h

theorem natRuleS_zeroL {σ : Type} (cv : CvS σ) (Y : Val) :
    natRuleS cv (.lit (.natVal 0)) Y =
      if Y = .const natZeroName [] then pure (some true) else pure none := by
  cases Y with
  | const c us =>
    cases us with
    | nil => by_cases h : c = natZeroName <;> simp [natRuleS, h]
    | cons u us => simp [natRuleS]
  | _ => simp [natRuleS]

theorem natRuleS_zeroR {σ : Type} (cv : CvS σ) (X : Val) :
    natRuleS cv X (.lit (.natVal 0)) =
      if X = .const natZeroName [] then pure (some true) else pure none := by
  cases X with
  | const c us =>
    cases us with
    | nil => by_cases h : c = natZeroName <;> simp [natRuleS, h]
    | cons u us => simp [natRuleS]
  | lit l => cases l with
    | natVal n => cases n <;> simp [natRuleS]
    | _ => simp [natRuleS]
  | _ => simp [natRuleS]

theorem natRuleS_succL {σ : Type} (cv : CvS σ) (k : Nat) (x : Val) :
    natRuleS cv (.lit (.natVal (k + 1))) (.app (.const natSuccName []) [x]) =
      (cv (.lit (.natVal k)) x none >>= fun r => pure (some r)) := by
  simp [natRuleS]

theorem natRuleS_succR {σ : Type} (cv : CvS σ) (k : Nat) (x : Val) :
    natRuleS cv (.app (.const natSuccName []) [x]) (.lit (.natVal (k + 1))) =
      (cv x (.lit (.natVal k)) none >>= fun r => pure (some r)) := by
  simp [natRuleS]

theorem natRuleS_noSuccL {σ : Type} (cv : CvS σ) (k : Nat) {Y : Val}
    (h : ∀ x, Y ≠ .app (.const natSuccName []) [x]) :
    natRuleS cv (.lit (.natVal (k + 1))) Y = pure none := by
  cases Y with
  | app hd args =>
    cases hd with
    | const c us =>
      cases us with
      | nil =>
        cases args with
        | nil => simp [natRuleS]
        | cons x t =>
          cases t with
          | nil =>
            have hc : c ≠ natSuccName := fun hc => h x (by rw [hc])
            simp [natRuleS, hc]
          | cons y t => simp [natRuleS]
      | cons u us => simp [natRuleS]
    | _ => simp [natRuleS]
  | const c us => cases us <;> simp [natRuleS]
  | lit l => cases l with
    | natVal n => cases n <;> simp [natRuleS]
    | _ => simp [natRuleS]
  | _ => simp [natRuleS]

theorem natRuleS_noSuccR {σ : Type} (cv : CvS σ) (k : Nat) {X : Val}
    (h : ∀ x, X ≠ .app (.const natSuccName []) [x]) :
    natRuleS cv X (.lit (.natVal (k + 1))) = pure none := by
  cases X with
  | app hd args =>
    cases hd with
    | const c us =>
      cases us with
      | nil =>
        cases args with
        | nil => simp [natRuleS]
        | cons x t =>
          cases t with
          | nil =>
            have hc : c ≠ natSuccName := fun hc => h x (by rw [hc])
            simp [natRuleS, hc]
          | cons y t => simp [natRuleS]
      | cons u us => simp [natRuleS]
    | _ => simp [natRuleS]
  | const c us => cases us <;> simp [natRuleS]
  | lit l => cases l with
    | natVal n => cases n <;> simp [natRuleS]
    | _ => simp [natRuleS]
  | _ => simp [natRuleS]

theorem natRuleS_noLit {σ : Type} (cv : CvS σ) {X Y : Val} (hX : natLitV X = none)
    (hY : natLitV Y = none) : natRuleS cv X Y = pure none := by
  unfold natRuleS
  split
  · exact nomatch hX
  · exact nomatch hY
  · exact nomatch hX
  · exact nomatch hY
  · rfl

theorem natRuleS_lits {σ : Type} (cv : CvS σ) (n m : Nat) :
    natRuleS cv (.lit (.natVal n)) (.lit (.natVal m)) = pure none := by
  cases n <;> cases m <;> simp [natRuleS]

/-- The number of a `Nat` literal row. -/
def natLit2 (s : State) (v : Nat) : Option Nat :=
  match rowD s v with
  | .lit k x =>
    match s.atoms.lit k x with
    | .natVal n => some n
    | _ => none
  | _ => none

theorem natLit2_spec {s : State} (hI : Inv s) {v : Nat} {X : Val} (h : VR s v X) :
    natLit2 s v = natLitV X := by
  obtain ⟨r, hr⟩ := get_of_lt h.1.2
  have hX : X = absRow s.atoms s.nodes s.frames (absV s) r := by rw [← h.2, hI.wf.absV_eq hr]
  have hkd : kindV X = r.kind := by rw [← h.2]; exact kind_abs hI.wf hr
  unfold natLit2
  rw [rowD_of hr]
  cases r with
  | lit k x =>
    have hXl : X = .lit (s.atoms.lit k x) := hX
    rw [hXl]
    dsimp only
    cases s.atoms.lit k x <;> rfl
  | _ =>
    all_goals
      have h2 : kindV X ≠ 2 := by rw [hkd]; simp [VRec.kind]
      cases X <;> first | rfl | exact absurd rfl h2

/-- `Nat.zero` with no levels (`nat_zero_like` at a constant). -/
def isZeroC (s : State) (v : Nat) : Bool :=
  match rowD s v with
  | .const c ls => decide (s.atoms.name c = natZeroName ∧ ls = 0)
  | _ => false

theorem isZeroC_spec {s : State} (hI : Inv s) {v : Nat} {X : Val} (h : VR s v X) :
    isZeroC s v = true ↔ X = .const natZeroName [] := by
  obtain ⟨r, hr⟩ := get_of_lt h.1.2
  have hkd : kindV X = r.kind := by rw [← h.2]; exact kind_abs hI.wf hr
  unfold isZeroC
  rw [rowD_of hr]
  by_cases hk3 : r.kind = 3
  · obtain ⟨c, ls, rfl⟩ := row_const_of_kind hk3
    have hls : ls < s.atoms.nls := hI.wf.rows v _ hr
    have hc := absV_const hI.wf hr
    rw [h.2] at hc
    rw [hc]
    simp only [decide_eq_true_eq, Val.const.injEq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (lvls_nil_iff hI hls).mpr h2⟩,
      fun ⟨h1, h2⟩ => ⟨h1, (lvls_nil_iff hI hls).mp h2⟩⟩
  · have h3 : kindV X ≠ 3 := by rw [hkd]; exact hk3
    constructor
    · intro hh; cases r <;> first | exact absurd rfl hk3 | exact absurd hh Bool.false_ne_true
    · rintro rfl; exact absurd rfl h3

/-- The argument of `Nat.succ x` (`is_nat_succ_app`). -/
def succArg (s : State) (v : Nat) : Option Nat :=
  match litShape s v with
  | some (N, [x]) => if N = natSuccName then some x else none
  | _ => none

theorem succArg_spec {s : State} (hI : Inv s) {v : Nat} {X : Val} (h : VR s v X) :
    (∀ x, succArg s v = some x → X = .app (.const natSuccName []) [absV s x] ∧ VOK s x) ∧
      (succArg s v = none → ∀ x, X ≠ .app (.const natSuccName []) [x]) := by
  obtain ⟨hsome, hnone⟩ := litShape_spec hI h
  unfold succArg
  cases hsh : litShape s v with
  | none =>
    refine ⟨fun x hx => (nomatch hx), fun _ x hX => hnone hsh _ _ hX⟩
  | some p =>
    obtain ⟨N, args⟩ := p
    obtain ⟨hX, hargs⟩ := hsome N args hsh
    match args, hX, hargs with
    | [], hX, _ =>
      dsimp only
      exact ⟨fun x hx => (nomatch hx), fun _ x hx => by rw [hX] at hx; simp at hx⟩
    | [y], hX, hargs =>
      dsimp only
      by_cases hN : N = natSuccName
      · rw [if_pos hN]
        refine ⟨fun x hx => ?_, fun hx => nomatch hx⟩
        obtain rfl := Option.some.inj hx
        exact ⟨by rw [hX, hN]; rfl, hargs _ List.mem_cons_self⟩
      · rw [if_neg hN]
        refine ⟨fun x hx => (nomatch hx), fun _ x hx => ?_⟩
        rw [hX] at hx
        simp only [Val.app.injEq, Val.const.injEq] at hx
        exact hN hx.1.1
    | y :: z :: more, hX, _ =>
      dsimp only
      exact ⟨fun x hx => (nomatch hx), fun _ x hx => by rw [hX] at hx; simp at hx⟩

/-- **The `Nat` rule** (`cv_lazy` of `14_cv.pk`: `nat_zero_like` of both sides, then
`nat_pred_of` of both sides and `cv` of the predecessors).  The predecessor of a literal is
interned before the other side is inspected, as `nat_pred_of(a)` does. -/
def natRule2 (lo : LitOps) (cv2 : Nat → Nat → Option Nat → K Bool) (a b : Nat) :
    K (Option Bool) :=
  K.read (fun s => (natLit2 s a, natLit2 s b, isZeroC s a, isZeroC s b, succArg s a,
      succArg s b)) >>= fun q =>
    match q.1, q.2.1 with
    | some 0, none => pure (if q.2.2.2.1 = true then some true else none)
    | none, some 0 => pure (if q.2.2.1 = true then some true else none)
    | some (k + 1), none =>
      K.lift (mkNatM lo k) >>= fun p =>
        match q.2.2.2.2.2 with
        | some x => cv2 p x none >>= fun r => pure (some r)
        | none => pure none
    | none, some (k + 1) =>
      match q.2.2.2.2.1 with
      | some x => K.lift (mkNatM lo k) >>= fun p => cv2 x p none >>= fun r => pure (some r)
      | none => pure none
    | _, _ => pure none

/-- `mk_small` under `K`, against the literal. -/
theorem sim_mkNatV {lo : LitOps} (hlo : lo.OK) (m : Nat) {pre : State → Prop} :
    Sim env tr pre (K.lift (mkNatM lo m)) (Pure.pure (Val.lit (.natVal m)) : NM.M St Val) VR := by
  refine Sim.lift fun s v s' hI _ hm => ?_
  obtain ⟨hle, hwf, hc, hinj, hcc, hv, habs⟩ := mkNatM_spec hlo hI.wf hI.cok hm
  exact ⟨hle, hwf, hc, hinj hI.inj, by rw [hcc], by rw [hcc],
    hI.cov.plain hI.wf hle (mkNatM_plain hm), hv, habs⟩

/-- **The `Nat` rule is L1's `natRuleS`.** -/
theorem sim_natRule {lo : LitOps} (hlo : lo.OK) {cv2 : Nat → Nat → Option Nat → K Bool}
    {cvS : Val → Val → Option Val → NM.M St Bool} (hcv : TCvSim env tr cv2 cvS) (a b : Nat)
    (X Y : Val) :
    Sim env tr (fun s => VR s a X ∧ VR s b Y) (natRule2 lo cv2 a b) (natRuleS cvS X Y)
      fun _ o o' => o' = o := by
  unfold natRule2
  refine Sim.readL fun s0 hI0 ⟨ha, hb⟩ => ?_
  dsimp only
  rw [natLit2_spec hI0 ha, natLit2_spec hI0 hb]
  have hza := isZeroC_spec hI0 ha
  have hzb := isZeroC_spec hI0 hb
  obtain ⟨hsa, hna⟩ := succArg_spec hI0 ha
  obtain ⟨hsb, hnb⟩ := succArg_spec hI0 hb
  cases hla : natLitV X with
  | none =>
    cases hlb : natLitV Y with
    | none =>
      rw [natRuleS_noLit cvS hla hlb]
      exact Sim.pure fun _ _ _ => rfl
    | some m =>
      obtain rfl := natLitV_some hlb
      cases m with
      | zero =>
        dsimp only
        rw [natRuleS_zeroR]
        by_cases hz : isZeroC s0 a = true
        · rw [if_pos hz, if_pos (hza.mp hz)]; exact Sim.pure fun _ _ _ => rfl
        · rw [if_neg hz, if_neg (mt hza.mpr hz)]; exact Sim.pure fun _ _ _ => rfl
      | succ k =>
        dsimp only
        cases hs : succArg s0 a with
        | none =>
          rw [natRuleS_noSuccR cvS k (hna hs)]
          exact Sim.pure fun _ _ _ => rfl
        | some x =>
          obtain ⟨rfl, hx⟩ := hsa x hs
          dsimp only
          rw [natRuleS_succR]
          refine Sim.bindLF (R := VR) ((sim_mkNatV hlo k).pre (fun _ _ _ => trivial))
            fun p s1 hI1 hle1 hp => ?_
          refine Sim.bindF ((hcv x p none _ _ none).pre (by
            rintro s - rfl; exact ⟨⟨hx.mono hle1, by rw [absV_le' hI0.wf hle1 hx.2]⟩, hp,
              OTR.none⟩)) fun r r' s2 _ _ hr => ?_
          subst hr
          exact Sim.pure fun _ _ _ => rfl
  | some n =>
    obtain rfl := natLitV_some hla
    cases hlb : natLitV Y with
    | some m =>
      obtain rfl := natLitV_some hlb
      rw [natRuleS_lits]
      cases n <;> exact Sim.pure fun _ _ _ => rfl
    | none =>
      cases n with
      | zero =>
        dsimp only
        rw [natRuleS_zeroL]
        by_cases hz : isZeroC s0 b = true
        · rw [if_pos hz, if_pos (hzb.mp hz)]; exact Sim.pure fun _ _ _ => rfl
        · rw [if_neg hz, if_neg (mt hzb.mpr hz)]; exact Sim.pure fun _ _ _ => rfl
      | succ k =>
        dsimp only
        refine Sim.bindLF (R := VR) ((sim_mkNatV hlo k).pre (fun _ _ _ => trivial))
          fun p s1 hI1 hle1 hp => ?_
        cases hs : succArg s0 b with
        | none =>
          rw [natRuleS_noSuccL cvS k (hnb hs)]
          exact Sim.pure fun _ _ _ => rfl
        | some x =>
          obtain ⟨rfl, hx⟩ := hsb x hs
          dsimp only
          rw [natRuleS_succL]
          refine Sim.bindF ((hcv p x none _ _ none).pre (by
            rintro s - rfl; exact ⟨hp, ⟨hx.mono hle1, by rw [absV_le' hI0.wf hle1 hx.2]⟩,
              OTR.none⟩)) fun r r' s2 _ _ hr => ?_
          subst hr
          exact Sim.pure fun _ _ _ => rfl

/-! ## The probe budget -/

theorem Inv.setBurn {s : State} (hI : Inv s) (b : Option Nat) :
    Inv (setT (fun t => { t with burn := b }) s) ∧
      s.Le (setT (fun t => { t with burn := b }) s) := by
  obtain ⟨hle, hwf, hc⟩ := setT_spec hI.wf hI.cok fun t => { t with burn := b }
  exact ⟨⟨hwf, hc, hI.inj, hI.wcc, hI.w, hI.red, hI.unf, hI.ty.setT _ rfl rfl rfl,
    hI.cov.setT hI.wf _, hI.fixC_setT _ rfl, hI.fixW_setT _ rfl⟩, hle⟩

theorem TRel.setBurn {s : State} {t : St} (hT : TRel env s t) (b : Option Nat) :
    TRel env (setT (fun t => { t with burn := b }) s) { t with burn := b } := by
  have hP := absP_setT (fun t => { t with burn := b }) s
  exact ⟨by rw [hP]; exact hT.wcc, by rw [hP]; exact hT.w, by rw [hP]; exact hT.red,
    by rw [absOrg_setT]; exact hT.org, rfl, fun p hp' => by rw [absV_setT]; exact hT.dred p hp',
    fun p hp' => by rw [absV_setT, absV_setT]; exact hT.unf p hp', hT.ct,
    (hT.ty.setT _ rfl rfl rfl).st rfl rfl rfl⟩

/-- **Run under a budget** (`reduce_nat_probe`, `app_rule_probe`: `G_FUEL` set unless a probe is
running, the handler of `Probe`, `G_FUEL` cleared): "out of budget" is the answer `none`. -/
def probe2 (k : Nat) (c : K (Option α)) : K (Option α) := fun s =>
  match s.c.t.burn with
  | some _ => c s
  | none =>
    match c (setT (fun t => { t with burn := some k }) s) with
    | .ok o s' seg => .ok o (setT (fun t => { t with burn := none }) s') seg
    | .out s' seg => .ok none (setT (fun t => { t with burn := none }) s') seg
    | .err e => .err e

/-- **The probe is L1's `probeS`.** -/
theorem sim_probe {k : Nat} {pre : State → Prop} {c2 : K (Option α)}
    {cS : NM.M St (Option β)} {R : State → Option α → Option β → Prop}
    (hpre : ∀ s b, pre s → pre (setT (fun t => { t with burn := b }) s))
    (hR : ∀ s b o o', R s o o' → R (setT (fun t => { t with burn := b }) s) o o')
    (hnone : ∀ s, R s none none) (h : Sim env tr pre c2 cS R) :
    Sim env tr pre (probe2 k c2) (probeS k cS) R := by
  intro s t hI hp hT
  unfold probe2
  have hb := hT.burn
  cases hburn : s.c.t.burn with
  | some j =>
    rw [hburn] at hb
    have g := h s t hI hp hT
    have e : probeS k cS t = cS t := by unfold probeS; rw [hb]
    rw [e]
    exact g
  | none =>
    rw [hburn] at hb
    obtain ⟨hI1, hle1⟩ := hI.setBurn (some k)
    have hT1 := hT.setBurn (some k)
    have g := h _ _ hI1 (hpre s _ hp) hT1
    have e : probeS k cS t =
        match cS { t with burn := some k } with
        | .ok o st' => .ok o { st' with burn := none }
        | .out st' => .ok none { st' with burn := none }
        | .err => .err := by
      unfold probeS; simp only [hb]; cases cS { t with burn := some k } <;> rfl
    rw [e]
    dsimp only
    cases hm : c2 (setT (fun t => { t with burn := some k }) s) with
    | err e => trivial
    | ok o s' seg =>
      rw [hm] at g
      dsimp only
      intro hag
      obtain ⟨hI', hle, b, t', e1, hT', hc, hr⟩ := g hag
      obtain ⟨hI2, hle2⟩ := hI'.setBurn none
      refine ⟨hI2, (hle1.trans hle).trans hle2, b, { t' with burn := none }, ?_,
        hT'.setBurn none, hc, hR _ _ _ _ hr⟩
      rw [e1]
    | out s' seg =>
      rw [hm] at g
      dsimp only
      intro hag
      obtain ⟨hI', hle, t', e1, hT', hc⟩ := g hag
      obtain ⟨hI2, hle2⟩ := hI'.setBurn none
      refine ⟨hI2, (hle1.trans hle).trans hle2, none, { t' with burn := none }, ?_,
        hT'.setBurn none, hc, hnone _⟩
      rw [e1]

theorem VR.setT {s : State} {v : Nat} {X : Val} (h : VR s v X) (f : Tabs → Tabs) :
    VR (L2.setT f s) v X := ⟨h.1, by rw [absV_setT]; exact h.2⟩

theorem OptR.setT {s : State} {o : Option Nat} {o' : Option Val} (h : OptR s o o')
    (f : Tabs → Tabs) : OptR (L2.setT f s) o o' :=
  ⟨by rw [h.1, show absV (L2.setT f s) = absV s from funext (absV_setT f s)], h.2⟩

theorem natProbeS_closed {P : Policy} {O : OracleS St} {n : Nat} {X : Val} (Y : Val)
    (h0 : X.vd = 0) : natProbeS P O env n X Y = reduceLitS env (whnfS P O env n) X := by
  unfold natProbeS; rw [if_pos h0]

theorem natProbeS_lit {P : Policy} {O : OracleS St} {n : Nat} {X : Val} (m : Nat)
    (h0 : ¬X.vd = 0) : natProbeS P O env n X (.lit (.natVal m)) =
      probeS natProbeBudget (reduceLitS env (whnfS P O env n) X) := by
  unfold natProbeS; rw [if_neg h0]

theorem natProbeS_noLit {P : Policy} {O : OracleS St} {n : Nat} {X Y : Val}
    (h0 : ¬X.vd = 0) (hl : natLitV Y = none) : natProbeS P O env n X Y = pure none := by
  unfold natProbeS
  rw [if_neg h0]
  cases Y with
  | lit l => cases l with
    | natVal m => exact nomatch hl
    | _ => rfl
  | _ => rfl

/-- **The literal step of one side** (`cv_lazy` of `14_cv.pk`: `reduce_nat` on a closed side,
`reduce_nat_probe` on an open side when the other side is a `Nat` literal). -/
def natProbe2 (lit2 : Nat → K (Option Nat)) (v other : Nat) : K (Option Nat) :=
  K.read (fun s => (vdOf s v, natLit2 s other)) >>= fun q =>
    if q.1 = 0 then lit2 v
    else
      match q.2 with
      | some _ => probe2 natProbeBudget (lit2 v)
      | none => pure none

/-- **The literal step is L1's `natProbeS`.** -/
theorem sim_natProbe {O : OracleS St} {n : Nat} {lit2 : Nat → K (Option Nat)}
    (hlit : ∀ v X, Sim env tr (fun s => VR s v X) (lit2 v)
      (reduceLitS env (whnfS (Policy.trace tr) O env n) X) OptR) (v other : Nat) (X Y : Val) :
    Sim env tr (fun s => VR s v X ∧ VR s other Y) (natProbe2 lit2 v other)
      (natProbeS (Policy.trace tr) O env n X Y) OptR := by
  unfold natProbe2
  refine Sim.readL fun s0 hI0 ⟨hv, ho⟩ => ?_
  dsimp only
  rw [hv.vd, natLit2_spec hI0 ho]
  by_cases h0 : X.vd = 0
  · rw [if_pos h0, natProbeS_closed Y h0]
    exact (hlit v X).pre (by rintro s - rfl; exact hv)
  · rw [if_neg h0]
    cases hl : natLitV Y with
    | some m =>
      obtain rfl := natLitV_some hl
      rw [natProbeS_lit m h0]
      exact (sim_probe (pre := fun s => VR s v X) (fun s b h => h.setT _)
        (fun s b o o' h => h.setT _) (fun s => optR_none) (hlit v X)).pre (by
          rintro s - rfl; exact hv)
    | none =>
      rw [natProbeS_noLit h0 hl]
      exact Sim.pure fun _ _ _ => optR_none

/-! ## One round -/

/-- The verdict of two sorts. -/
def sortEqV : Val → Val → Bool
  | .sort u, .sort v => Level.isEquiv u v
  | _, _ => false

/-- L1's round after the quick tests: the `Nat` rule, the literal step of either side, the δ
phase `dl`. -/
def lazyRestS {σ : Type} (cv loop : CvS σ) (wc : Val → NM.M σ Val)
    (nat : Val → Val → NM.M σ (Option Val)) (dl : CvS σ) (a b : Val) (A : Option Val) :
    NM.M σ Bool :=
  natRuleS cv a b >>= fun o =>
    match o with
    | some r => pure r
    | none =>
      nat a b >>= fun oa =>
        match oa with
        | some a₂ => wc a₂ >>= fun a₃ => loop a₃ b A
        | none =>
          nat b a >>= fun ob =>
            match ob with
            | some b₂ => wc b₂ >>= fun b₃ => loop a b₃ A
            | none => dl a b A

/-- **`lazyStepS` by tags.** -/
theorem lazyStepS_eq {σ : Type} (rc : Expr → Frame → NM.M σ Unit) (cv loop : CvS σ)
    (cu : Val → Val → NM.M σ Bool) (more : CvS σ) (wh wc wcf unf : Val → NM.M σ Val)
    (ap : Val → List Val → NM.M σ Val) (inf : Val → NM.M σ TVal)
    (nat : Val → Val → NM.M σ (Option Val)) (pr : NM.M σ Bool → NM.M σ Bool) (a b : Val)
    (A : Option Val) :
    lazyStepS rc env cv loop cu more wh wc wcf unf ap inf nat pr a b A =
      if a = b then pure true
      else if kindV a = 1 ∧ kindV b = 1 then pure (sortEqV a b)
      else if kindV a = 6 ∧ kindV b = 6 then convPiS rc cv a b
      else if kindV a = 5 ∧ kindV b = 5 then lamRuleS rc cv cu wh ap a b A
      else if kindV a = 2 ∧ kindV b = 2 then pure false
      else lazyRestS cv loop wc nat
        (deltaPhaseS rc env cv loop cu more wh wc wcf unf ap inf pr) a b A := by
  unfold lazyStepS
  by_cases h : a = b
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    cases a <;> cases b <;> rfl

/-- The verdict of two sort rows. -/
def sortEq2 (cmp : LvlCmp) (s : State) (a b : Nat) : Bool :=
  match rowD s a, rowD s b with
  | .sort l1, .sort l2 => cmp.eq s.atoms l1 l2
  | _, _ => false

theorem row_sort_of_kind {r : VRec} (h : r.kind = 1) : ∃ l, r = .sort l := by
  cases r <;> first | exact ⟨_, rfl⟩ | exact absurd h (by simp [VRec.kind])

theorem sortEq2_spec {cmp : LvlCmp} (hcmp : cmp.OK) {s : State} (hI : Inv s) {a b : Nat}
    {X Y : Val} (ha : VR s a X) (hb : VR s b Y) (hka : (rowD s a).kind = 1)
    (hkb : (rowD s b).kind = 1) : sortEq2 cmp s a b = sortEqV X Y := by
  obtain ⟨l1, h1⟩ := row_sort_of_kind hka
  obtain ⟨l2, h2⟩ := row_sort_of_kind hkb
  obtain ⟨rfl, hl1⟩ := ha.sort hI h1
  obtain ⟨rfl, hl2⟩ := hb.sort hI h2
  unfold sortEq2
  rw [h1, h2]
  exact hcmp.eq _ _ _ hl1 hl2

/-- The round after the quick tests, on ids. -/
def lazyRest2 (natRule2 : Nat → Nat → K (Option Bool)) (nat2 : Nat → Nat → K (Option Nat))
    (wc2 : Nat → K Nat) (loop2 dl2 : Nat → Nat → Option Nat → K Bool) (a b : Nat)
    (A : Option Nat) : K Bool :=
  natRule2 a b >>= fun o =>
    match o with
    | some r => pure r
    | none =>
      nat2 a b >>= fun oa =>
        match oa with
        | some a₂ => wc2 a₂ >>= fun a₃ => loop2 a₃ b A
        | none =>
          nat2 b a >>= fun ob =>
            match ob with
            | some b₂ => wc2 b₂ >>= fun b₃ => loop2 a b₃ A
            | none => dl2 a b A

theorem sim_lazyRest {natRule2 : Nat → Nat → K (Option Bool)}
    {nat2 : Nat → Nat → K (Option Nat)} {wc2 : Nat → K Nat}
    {loop2 dl2 : Nat → Nat → Option Nat → K Bool} {cvS loopS dlS : CvS St}
    {wcS : Val → NM.M St Val} {natS : Val → Val → NM.M St (Option Val)}
    (hnr : ∀ a b X Y, Sim env tr (fun s => VR s a X ∧ VR s b Y) (natRule2 a b)
      (natRuleS cvS X Y) fun _ o o' => o' = o)
    (hnat : ∀ v o X Y, Sim env tr (fun s => VR s v X ∧ VR s o Y) (nat2 v o) (natS X Y) OptR)
    (hwc : RedSim env tr wc2 wcS) (hloop : TCvSim env tr loop2 loopS)
    (hdl : TCvSim env tr dl2 dlS) :
    TCvSim env tr (lazyRest2 natRule2 nat2 wc2 loop2 dl2) (lazyRestS cvS loopS wcS natS dlS) := by
  intro a b A X Y T
  unfold lazyRest2 lazyRestS
  refine Sim.bindM CP.mono ((hnr a b X Y).pre fun s _ h => ⟨h.1, h.2.1⟩) fun o o' =>
    Sim.fix fun s1 hI1 ⟨ho, hP1⟩ => ?_
  subst ho
  cases o' with
  | some r => exact Sim.pure fun _ _ _ => rfl
  | none =>
    dsimp only
    refine Sim.bindF ((hnat a b X Y).pre (by rintro s - rfl; exact ⟨hP1.1, hP1.2.1⟩))
      fun oa oa' s2 hI2 hle2 ⟨hoa, hva⟩ => ?_
    subst hoa
    have hP2 := CP.mono _ _ hI1 hle2 hP1
    cases oa with
    | some a₂ =>
      dsimp only [Option.map_some]
      refine Sim.bindF ((hwc a₂ (absV s2 a₂)).pre (by
        rintro s - rfl; exact ⟨hva a₂ rfl, rfl⟩)) fun a₃ A₃ s3 hI3 hle3 ha3 => ?_
      exact (hloop a₃ b A A₃ Y T).pre (by
        rintro s - rfl
        exact ⟨ha3, hP2.2.1.mono hI2.wf hle3, hP2.2.2.mono hI2.wf hle3⟩)
    | none =>
      dsimp only [Option.map_none]
      refine Sim.bindF ((hnat b a Y X).pre (by rintro s - rfl; exact ⟨hP2.2.1, hP2.1⟩))
        fun ob ob' s3 hI3 hle3 ⟨hob, hvb⟩ => ?_
      subst hob
      have hP3 := CP.mono _ _ hI2 hle3 hP2
      cases ob with
      | some b₂ =>
        dsimp only [Option.map_some]
        refine Sim.bindF ((hwc b₂ (absV s3 b₂)).pre (by
          rintro s - rfl; exact ⟨hvb b₂ rfl, rfl⟩)) fun b₃ B₃ s4 hI4 hle4 hb3 => ?_
        exact (hloop a b₃ A X B₃ T).pre (by
          rintro s - rfl
          exact ⟨hP3.1.mono hI3.wf hle4, hb3, hP3.2.2.mono hI3.wf hle4⟩)
      | none =>
        dsimp only [Option.map_none]
        exact (hdl a b A X Y T).pre (by rintro s - rfl; exact hP3)

/-- **One round of `cv_lazy`, the quick tests in front** (`14_cv.pk`: identity; by equal tags:
two sorts (`lv_eq`), two `∀` (`cv_pi`), two `λ` (`lam_rule`); two literals). -/
def lazyStep2 (cmp : LvlCmp) (cvPi2 : Nat → Nat → K Bool)
    (lam2 rest2 : Nat → Nat → Option Nat → K Bool) (a b : Nat) (A : Option Nat) : K Bool :=
  if a = b then pure true
  else
    K.read (fun s => ((rowD s a).kind, (rowD s b).kind, sortEq2 cmp s a b)) >>= fun q =>
      if q.1 = 1 ∧ q.2.1 = 1 then pure q.2.2
      else if q.1 = 6 ∧ q.2.1 = 6 then cvPi2 a b
      else if q.1 = 5 ∧ q.2.1 = 5 then lam2 a b A
      else if q.1 = 2 ∧ q.2.1 = 2 then pure false
      else rest2 a b A

/-- **The quick tests are L1's** (`lazyStepS_eq`). -/
theorem sim_lazyStep {cmp : LvlCmp} (hcmp : cmp.OK) {cvPi2 : Nat → Nat → K Bool}
    {lam2 rest2 : Nat → Nat → Option Nat → K Bool} {piS : Val → Val → NM.M St Bool}
    {lamS restS : CvS St} (hpi : CvSim env tr cvPi2 piS) (hlam : TCvSim env tr lam2 lamS)
    (hrest : TCvSim env tr rest2 restS) :
    TCvSim env tr (lazyStep2 cmp cvPi2 lam2 rest2) fun X Y T =>
      if X = Y then pure true
      else if kindV X = 1 ∧ kindV Y = 1 then pure (sortEqV X Y)
      else if kindV X = 6 ∧ kindV Y = 6 then piS X Y
      else if kindV X = 5 ∧ kindV Y = 5 then lamS X Y T
      else if kindV X = 2 ∧ kindV Y = 2 then pure false
      else restS X Y T := by
  intro a b A X Y T
  unfold lazyStep2
  refine Sim.fix fun s0 hI0 ⟨ha, hb, hA⟩ => ?_
  have hab : X = Y ↔ a = b := by
    rw [← ha.2, ← hb.2]; exact absV_eq_iff hI0.wf hI0.inj ha.1.2 hb.1.2
  dsimp only
  by_cases h : a = b
  · rw [if_pos h, if_pos (hab.mpr h)]; exact Sim.pure fun _ _ _ => rfl
  rw [if_neg h, if_neg (mt hab.mp h)]
  refine Sim.readL fun s1 hI1 hs => ?_
  subst hs
  dsimp only
  rw [VR.kind hI1 ha, VR.kind hI1 hb]
  by_cases h1 : (rowD s1 a).kind = 1 ∧ (rowD s1 b).kind = 1
  · rw [if_pos h1, if_pos h1, sortEq2_spec hcmp hI1 ha hb h1.1 h1.2]
    exact Sim.pure fun _ _ _ => rfl
  rw [if_neg h1, if_neg h1]
  by_cases h6 : (rowD s1 a).kind = 6 ∧ (rowD s1 b).kind = 6
  · rw [if_pos h6, if_pos h6]
    exact (hpi a b X Y).pre (by rintro s - rfl; exact ⟨ha, hb⟩)
  rw [if_neg h6, if_neg h6]
  by_cases h5 : (rowD s1 a).kind = 5 ∧ (rowD s1 b).kind = 5
  · rw [if_pos h5, if_pos h5]
    exact (hlam a b A X Y T).pre (by rintro s - rfl; exact ⟨ha, hb, hA⟩)
  rw [if_neg h5, if_neg h5]
  by_cases h2 : (rowD s1 a).kind = 2 ∧ (rowD s1 b).kind = 2
  · rw [if_pos h2, if_pos h2]; exact Sim.pure fun _ _ _ => rfl
  rw [if_neg h2, if_neg h2]
  exact (hrest a b A X Y T).pre (by rintro s - rfl; exact ⟨ha, hb, hA⟩)

end

end NM.L2

#print axioms NM.L2.sim_convPi
#print axioms NM.L2.sim_lamRule
#print axioms NM.L2.sim_natRule
#print axioms NM.L2.sim_natProbe
#print axioms NM.L2.sim_lazyStep
