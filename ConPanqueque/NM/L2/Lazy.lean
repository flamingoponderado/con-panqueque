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
  /-- `lv_eq(u, 0)`: the test of the record driver that a theorem's sort is `Prop` -/
  zero : Atoms → Nat → Bool
  /-- `lv_never_zero(u)`: the level is zero under no assignment (`proj_class`) -/
  never : Atoms → Nat → Bool
  /-- `lv_zero_where_zero(s, u)`: `u` is zero under every assignment under which `s` is (the
  rows of `check_proj_guard`) -/
  zww : Atoms → Nat → Nat → Bool

/-- Their contract: `Level.isEquiv` of the two levels, `Level.isEquivList` of the two lists. -/
structure LvlCmp.OK (c : LvlCmp) : Prop where
  eq : ∀ (a : Atoms) (l1 l2 : Nat), l1 < a.nl → l2 < a.nl →
    c.eq a l1 l2 = Level.isEquiv (a.lvl l1) (a.lvl l2)
  eqs : ∀ (a : Atoms) (l1 l2 : Nat), l1 < a.nls → l2 < a.nls →
    c.eqs a l1 l2 = Level.isEquivList (a.lvls l1) (a.lvls l2)
  zero : ∀ (a : Atoms) (l : Nat), l < a.nl → c.zero a l = Level.isEquiv (a.lvl l) .zero
  never : ∀ (a : Atoms) (l : Nat), l < a.nl → c.never a l = (a.lvl l).isNeverZero
  zww : ∀ (a : Atoms) (l1 l2 : Nat), l1 < a.nl → l2 < a.nl →
    c.zww a l1 l2 = Level.zeroWhereZero (a.lvl l1) (a.lvl l2)

/-! ## Store steps -/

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
      K.lift (domM ops k (.val a) d1 f1) >>= fun da =>
        K.lift (domM ops k (.val b) d2 f2) >>= fun db =>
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
  refine Sim.bindLF (b := dom1) (R := VR) ((sim_domP hops hk hcd1 hdom1).pre (by
    rintro s - rfl; exact ⟨hk1, hnd1, hf1⟩)) fun da s1 hI1 hle1 hda => ?_
  refine Sim.bindLF (b := dom2) (R := VR) ((sim_domP hops hk hcd2 hdom2).pre (by
    rintro s - rfl; exact ⟨piKids_le hle1 hk2, hnd2.mono hI0.wf hle1, hf2.mono hI0.wf hle1⟩))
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
        K.lift (domM ops k (.val w) pd pf) >>= fun d =>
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
  refine Sim.bindLF (b := dom) (R := VR) ((sim_domP hops hk hcd hdom).pre (by
    rintro s - rfl; exact ⟨hkids, hnd, hf⟩)) fun d s2 hI2 hle2 hd => ?_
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

/-! ## The literal step -/

theorem VR.setT {s : State} {v : Nat} {X : Val} (h : VR s v X) (f : Tabs → Tabs) :
    VR (L2.setT f s) v X := ⟨h.1, by rw [absV_setT]; exact h.2⟩

theorem OptR.setT {s : State} {o : Option Nat} {o' : Option Val} (h : OptR s o o')
    (f : Tabs → Tabs) : OptR (L2.setT f s) o o' :=
  ⟨by rw [h.1, show absV (L2.setT f s) = absV s from funext (absV_setT f s)], h.2⟩

/-- **The literal step of one side** (`cv_lazy` of `14_cv.pk`): `reduce_nat` on a closed side; an open one is not tried. -/
def natClosed2 (lit2 : Nat → K (Option Nat)) (v _other : Nat) : K (Option Nat) :=
  K.read (fun s => vdOf s v) >>= fun q => if q = 0 then lit2 v else pure none

/-- **The literal step is L1's `natClosedS`.** -/
theorem sim_natClosed {O : OracleS St} {n : Nat} {lit2 : Nat → K (Option Nat)}
    (hlit : ∀ v X, Sim env tr (fun s => VR s v X) (lit2 v)
      (reduceLitS env (whnfS (Policy.trace tr) O env n) X) OptR) (v other : Nat) (X Y : Val) :
    Sim env tr (fun s => VR s v X ∧ VR s other Y) (natClosed2 lit2 v other)
      (natClosedS (Policy.trace tr) O env n X Y) OptR := by
  unfold natClosed2
  refine Sim.readL fun s0 hI0 ⟨hv, ho⟩ => ?_
  rw [hv.vd]
  unfold natClosedS
  by_cases h0 : X.vd = 0
  · rw [if_pos h0, if_pos h0]
    exact (hlit v X).pre (by rintro s - rfl; exact hv)
  · rw [if_neg h0, if_neg h0]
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
theorem lazyStepS_eq {σ : Type} (pk : NM.M σ Nat) (rc : Expr → Frame → NM.M σ Unit) (cv loop : CvS σ)
    (cu : Val → Val → NM.M σ Bool) (fin stuck : CvS σ) (app : Val → Val → NM.M σ Bool)
    (wh wc wcf unf : Val → NM.M σ Val)
    (ap : Val → List Val → NM.M σ Val) (nat : Val → Val → NM.M σ (Option Val))
    (a b : Val) (A : Option Val) :
    lazyStepS pk rc env cv loop cu fin stuck app wh wc wcf unf ap nat a b A =
      if a = b then pure true
      else pk >>= fun stop =>
      if stop ≠ 0 then pure false
      else pk >>= fun e =>
      if e ≠ 0 then fin a b A
      else if kindV a = 1 ∧ kindV b = 1 then pure (sortEqV a b)
      else if kindV a = 6 ∧ kindV b = 6 then convPiS rc cv a b
      else if kindV a = 5 ∧ kindV b = 5 then lamRuleS rc cv cu wh ap a b A
      else if kindV a = 2 ∧ kindV b = 2 then pure false
      else lazyRestS cv loop wc nat
        (deltaPhaseS pk env loop stuck app wh wcf unf) a b A := by
  unfold lazyStepS
  by_cases h : a = b
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    congr 1; funext stop
    by_cases hg : stop ≠ 0
    · rw [if_pos hg, if_pos hg]
    · rw [if_neg hg, if_neg hg]
      congr 1; funext e
      by_cases he : e ≠ 0
      · rw [if_pos he, if_pos he]
      · rw [if_neg he, if_neg he]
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

/-- **One round of `cv_lazy`, the quick tests in front** (`14_cv.pk`: identity; the choice to
stop, a budget in the program; the choice to go to the last rules at once, `fin2`; by equal tags:
two sorts (`lv_eq`), two `∀` (`cv_pi`), two `λ` (`lam_rule`); two literals). -/
def lazyStep2 (cmp : LvlCmp) (cvPi2 : Nat → Nat → K Bool)
    (lam2 fin2 rest2 : Nat → Nat → Option Nat → K Bool) (a b : Nat) (A : Option Nat) : K Bool :=
  if a = b then pure true
  else pick2 >>= fun stop =>
    if stop ≠ 0 then pure false
    else pick2 >>= fun e =>
    if e ≠ 0 then fin2 a b A
    else
    K.read (fun s => ((rowD s a).kind, (rowD s b).kind, sortEq2 cmp s a b)) >>= fun q =>
      if q.1 = 1 ∧ q.2.1 = 1 then pure q.2.2
      else if q.1 = 6 ∧ q.2.1 = 6 then cvPi2 a b
      else if q.1 = 5 ∧ q.2.1 = 5 then lam2 a b A
      else if q.1 = 2 ∧ q.2.1 = 2 then pure false
      else rest2 a b A

/-- **The quick tests are L1's** (`lazyStepS_eq`). -/
theorem sim_lazyStep {cmp : LvlCmp} (hcmp : cmp.OK) {cvPi2 : Nat → Nat → K Bool}
    {lam2 fin2 rest2 : Nat → Nat → Option Nat → K Bool} {piS : Val → Val → NM.M St Bool}
    {lamS finS restS : CvS St} (hpi : CvSim env tr cvPi2 piS) (hlam : TCvSim env tr lam2 lamS)
    (hfin : TCvSim env tr fin2 finS) (hrest : TCvSim env tr rest2 restS) :
    TCvSim env tr (lazyStep2 cmp cvPi2 lam2 fin2 rest2) fun X Y T =>
      if X = Y then pure true
      else pickS (Policy.trace tr) >>= fun stop =>
      if stop ≠ 0 then pure false
      else pickS (Policy.trace tr) >>= fun e =>
      if e ≠ 0 then finS X Y T
      else if kindV X = 1 ∧ kindV Y = 1 then pure (sortEqV X Y)
      else if kindV X = 6 ∧ kindV Y = 6 then piS X Y
      else if kindV X = 5 ∧ kindV Y = 5 then lamS X Y T
      else if kindV X = 2 ∧ kindV Y = 2 then pure false
      else restS X Y T := by
  intro a b A X Y T
  unfold lazyStep2
  refine Sim.fix fun s1 hI1 ⟨ha, hb, hA⟩ => ?_
  have hab : X = Y ↔ a = b := by
    rw [← ha.2, ← hb.2]; exact absV_eq_iff hI1.wf hI1.inj ha.1.2 hb.1.2
  dsimp only
  by_cases h : a = b
  · rw [if_pos h, if_pos (hab.mpr h)]; exact Sim.pure fun _ _ _ => rfl
  rw [if_neg h, if_neg (mt hab.mp h)]
  refine Sim.pick fun stop => ?_
  by_cases hg : stop ≠ 0
  · rw [if_pos hg, if_pos hg]; exact Sim.pure fun _ _ _ => rfl
  rw [if_neg hg, if_neg hg]
  refine Sim.pick fun e => ?_
  by_cases he : e ≠ 0
  · rw [if_pos he, if_pos he]
    exact (hfin a b A X Y T).pre (by rintro s - rfl; exact ⟨ha, hb, hA⟩)
  rw [if_neg he, if_neg he]
  refine Sim.readL fun s1' _ hs => ?_
  subst hs
  dsimp only
  rw [VR.kind hI1 ha, VR.kind hI1 hb]
  by_cases h1 : (rowD s1' a).kind = 1 ∧ (rowD s1' b).kind = 1
  · rw [if_pos h1, if_pos h1, sortEq2_spec hcmp hI1 ha hb h1.1 h1.2]
    exact Sim.pure fun _ _ _ => rfl
  rw [if_neg h1, if_neg h1]
  by_cases h6 : (rowD s1' a).kind = 6 ∧ (rowD s1' b).kind = 6
  · rw [if_pos h6, if_pos h6]
    exact (hpi a b X Y).pre (by rintro s - rfl; exact ⟨ha, hb⟩)
  rw [if_neg h6, if_neg h6]
  by_cases h5 : (rowD s1' a).kind = 5 ∧ (rowD s1' b).kind = 5
  · rw [if_pos h5, if_pos h5]
    exact (hlam a b A X Y T).pre (by rintro s - rfl; exact ⟨ha, hb, hA⟩)
  rw [if_neg h5, if_neg h5]
  by_cases h2 : (rowD s1' a).kind = 2 ∧ (rowD s1' b).kind = 2
  · rw [if_pos h2, if_pos h2]; exact Sim.pure fun _ _ _ => rfl
  rw [if_neg h2, if_neg h2]
  exact (hrest a b A X Y T).pre (by rintro s - rfl; exact ⟨ha, hb, hA⟩)

/-! ## δ -/

/-- **`unfoldable`** with the columns `CRANK`, `CF_REGULAR`: the rank, the regular flag and the
constant id of an unfoldable head. -/
def unfHead2 (s : State) (v : Nat) : Option (Option Nat × Bool × Nat) :=
  match rowD s (headArgs2 s v).1 with
  | .const c ls =>
    if (s.ct c).kind = 2 ∧ (s.ct c).nlps = (s.atoms.lvls ls).length then
      some ((s.ct c).rank, (s.ct c).reg, c)
    else none
  | _ => none

theorem unfHead2_spec {s : State} (hI : Inv s) (hct : CtOK env s) {v : Nat} {X : Val}
    (hv : VR s v X) :
    unfoldable env X = (unfHead2 s v).map fun p => (p.1, p.2.1, s.atoms.name p.2.2) := by
  obtain ⟨hha, hh, -⟩ := headArgs2_spec hI hv
  obtain ⟨r, hr⟩ := get_of_lt hh.2
  have hk := kind_abs hI.wf hr
  unfold unfoldable unfHead2
  rw [hha, rowD_of hr]
  dsimp only
  by_cases hk3 : r.kind = 3
  · obtain ⟨c, ls, rfl⟩ := row_const_of_kind hk3
    rw [absV_const hI.wf hr]
    dsimp only
    have hkc := hct.kind c
    by_cases hk2 : (s.ct c).kind = 2
    · obtain ⟨cv, value, hint, hf⟩ := kindOf_eq_two.mp (by rw [← hkc]; exact hk2)
      rw [hf]
      dsimp only
      obtain ⟨-, hn, -, -⟩ := hct.defn c cv value hint hf
      obtain ⟨hrk, hrg⟩ := hct.hint c cv value hint hf
      by_cases hl : (s.atoms.lvls ls).length = cv.levelParams.length
      · rw [if_pos hl, if_pos ⟨hk2, by rw [hn, hl]⟩]
        simp only [Option.map_some, hrk, hrg]
        cases hint <;> rfl
      · rw [if_neg hl, if_neg (fun h => hl (by rw [← hn]; exact h.2.symm))]
        rfl
    · rw [if_neg (fun h => hk2 h.1)]
      cases hf : env.find? (s.atoms.name c) with
      | none => rfl
      | some ci =>
        cases ci with
        | defnInfo cv value hint =>
          rw [hf] at hkc
          exact absurd hkc hk2
        | _ => rfl
  · generalize absV s (headArgs2 s v).1 = H at hk
    cases H <;> cases r <;> first | rfl | exact absurd rfl hk3 | exact absurd hk.symm hk3

/-- **`m_step(v)`** as conversion calls it (`12_red_m.pk`): the column `red`, else a step of the head machine
(without a hint: the head unfolded once) and `whnf_core`, and the write of `red`. -/
noncomputable def stepM2 (ops : AtomOps) (S : Steps) (n v : Nat) : K Nat :=
  S.unf v >>= fun u =>
    match u with
    | false => K.fail .internal
    | true =>
      memo2 (getRed2 v) (putRed2 v)
        (machU2 (whnf2 ops S n) v >>= fun o =>
          match o with
          | none => (S.delta v >>= fun p => applyAll2 ops S n p.1 p.2) >>= fun r => whnfCore2 ops S n true r
          | some r => whnfCore2 ops S n true r)

/-- **`m_step` in conversion is L1's `stepMS`.** -/
theorem sim_stepM {ops : AtomOps} {S : Steps} {O : OracleS St} (hS : S.OK env tr O) {n : Nat}
    (hap : ApSim env tr (applyAll2 ops S n) (applyAllS (Policy.trace tr) O env n))
    (hwh : RedSim env tr (whnf2 ops S n) (whnfS (Policy.trace tr) O env n))
    (hwc : RedSim env tr (whnfCore2 ops S n true) (whnfCoreS (Policy.trace tr) O env n true)) :
    RedSim env tr (stepM2 ops S n) (stepMS (Policy.trace tr) O env n) := by
  intro v X
  unfold stepM2 stepMS
  refine Sim.bindL (hS.unf v X) fun u => ?_
  refine Sim.fix fun s1 hI1 ⟨hu, s0, hI0, hv0, hle⟩ => ?_
  have hv1 := hv0.mono hI0.wf hle
  cases hd : deltaStep env X with
  | none =>
    rw [hd] at hu
    subst hu
    exact Sim.fail
  | some p =>
    rw [hd] at hu
    subst hu
    dsimp only
    obtain ⟨B, Args⟩ := p
    have hdelta : Sim env tr (fun s => VR s v X)
        (S.delta v >>= fun p => applyAll2 ops S n p.1 p.2)
        (putOrgs (Policy.trace tr) (orgsDelta env X) >>= fun _ =>
          applyAllS (Policy.trace tr) O env n B Args) VR := by
      refine Sim.bind (hS.delta v X B Args hd) fun p _ => ?_
      exact (hap p.1 p.2 B Args).pre fun s hI h => h.1
    have hstep : Sim env tr (fun s => VR s v X)
        (machU2 (whnf2 ops S n) v >>= fun o => match o with | none => (S.delta v >>= fun p => applyAll2 ops S n p.1 p.2) >>= fun r => whnfCore2 ops S n true r | some r => whnfCore2 ops S n true r)
        (machS (Policy.trace tr) env (whnfS (Policy.trace tr) O env n) X >>= fun o =>
          match o with | none => (putOrgs (Policy.trace tr) (orgsDelta env X) >>= fun _ => applyAllS (Policy.trace tr) O env n B Args) >>= fun r => whnfCoreS (Policy.trace tr) O env n true r | some r => whnfCoreS (Policy.trace tr) O env n true r) VR := by
      refine Sim.bind (sim_machU fun v X => (hwh v X).weaken (fun _ _ h => h) fun _ _ _ _ _ => trivial) fun o o' => ?_
      refine Sim.fix fun s2 hI2 ⟨⟨ho, hval⟩, s0', hI0', hv0', hle'⟩ => ?_
      subst ho
      cases o with
      | none =>
        have hv2 := hv0'.mono hI0'.wf hle'
        exact (Sim.bind hdelta fun r R => (hwc r R).pre fun s _ h => h.1).pre (by rintro s hI rfl; exact hv2)
      | some r => exact (hwc r _).pre (by rintro s hI rfl; exact ⟨hval r rfl, rfl⟩)
    exact (sim_memo sim_getRed hstep fun r R => sim_putRed.pre (by
      rintro s hI ⟨h1, h2⟩; exact ⟨h1, h2, by rw [hd]; rfl⟩)).pre (by
        rintro s hI rfl; exact hv1)

/-- A string literal, by tag. -/
def strLitV : Val → Bool
  | .lit (.strVal _) => true
  | _ => false

def strLit2 (s : State) (v : Nat) : Bool :=
  match rowD s v with
  | .lit k x =>
    match s.atoms.lit k x with
    | .strVal _ => true
    | _ => false
  | _ => false

theorem strLit2_spec {s : State} (hI : Inv s) {v : Nat} {X : Val} (h : VR s v X) :
    strLit2 s v = strLitV X := by
  obtain ⟨r, hr⟩ := get_of_lt h.1.2
  have hX : X = absRow s.atoms s.nodes s.frames (absV s) r := by rw [← h.2, hI.wf.absV_eq hr]
  have hkd : kindV X = r.kind := by rw [← h.2]; exact kind_abs hI.wf hr
  unfold strLit2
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

theorem strLitV_true {X : Val} (h : strLitV X = true) : ∃ str, X = .lit (.strVal str) := by
  cases X with
  | lit l => cases l with
    | strVal str => exact ⟨str, rfl⟩
    | _ => exact absurd h Bool.false_ne_true
  | _ => exact absurd h Bool.false_ne_true

/-- **`oneSidedS` away from a string literal**: a full `whnf_core` at a projection head. -/
theorem oneSidedS_proj {σ : Type} {wcf : Val → NM.M σ Val} {X : Val} (Y : Val)
    (hs : strLitV X = false) :
    oneSidedS env wcf X Y =
      if kindV X.headArgs.1 = 8 then
        (wcf X >>= fun s₂ => pure (if s₂ = X then none else some s₂))
      else pure none := by
  unfold oneSidedS
  cases X with
  | lit l => cases l <;> first | rfl | exact Bool.noConfusion hs
  | app h args => cases h <;> rfl
  | _ => rfl

/-- **`one_sided`** (`14_cv.pk`): at a string literal the service `str` (the constructor form,
`str_lit_of_list`, under the tests of the text); else `whnf_core_full` at a projection head,
when it moves. -/
def oneSided2 (str : Nat → Nat → K (Option Nat)) (wcf2 : Nat → K Nat) (s u : Nat) :
    K (Option Nat) :=
  K.read (fun st => (strLit2 st s, (rowD st (headArgs2 st s).1).kind)) >>= fun q =>
    if q.1 = true then str s u
    else if q.2 = 8 then wcf2 s >>= fun s₂ => pure (if s₂ = s then none else some s₂)
    else pure none

theorem sim_oneSided {str : Nat → Nat → K (Option Nat)} {wcf2 : Nat → K Nat}
    {wcfS : Val → NM.M St Val}
    (hstr : ∀ s u l Y, Sim env tr (fun st => VR st s (.lit (.strVal l)) ∧ VR st u Y) (str s u)
      (oneSidedS env wcfS (.lit (.strVal l)) Y) OptR)
    (hwcf : RedSim env tr wcf2 wcfS) (s u : Nat) (X Y : Val) :
    Sim env tr (fun st => VR st s X ∧ VR st u Y) (oneSided2 str wcf2 s u)
      (oneSidedS env wcfS X Y) OptR := by
  unfold oneSided2
  refine Sim.readL fun s0 hI0 ⟨hs, hu⟩ => ?_
  dsimp only
  rw [strLit2_spec hI0 hs]
  cases hsl : strLitV X with
  | true =>
    obtain ⟨l, rfl⟩ := strLitV_true hsl
    rw [if_pos rfl]
    exact (hstr s u l Y).pre (by rintro st - rfl; exact ⟨hs, hu⟩)
  | false =>
    rw [if_neg (by decide), oneSidedS_proj Y hsl]
    obtain ⟨hha, hh, -⟩ := headArgs2_spec hI0 hs
    have hk : kindV X.headArgs.1 = (rowD s0 (headArgs2 s0 s).1).kind := by
      rw [hha]; exact VR.kind hI0 ⟨hh, rfl⟩
    rw [hk]
    by_cases h8 : (rowD s0 (headArgs2 s0 s).1).kind = 8
    · rw [if_pos h8, if_pos h8]
      refine Sim.bindF ((hwcf s X).pre (by rintro st - rfl; exact hs))
        fun s₂ S₂ s1 hI1 hle1 hs2 => ?_
      have hs1 := hs.mono hI0.wf hle1
      have heq : S₂ = X ↔ s₂ = s := by
        rw [← hs2.2, ← hs1.2]; exact absV_eq_iff hI1.wf hI1.inj hs2.1.2 hs1.1.2
      by_cases he : s₂ = s
      · rw [if_pos he, if_pos (heq.mpr he)]; exact Sim.pure fun _ _ _ => optR_none
      · rw [if_neg he, if_neg (mt heq.mp he)]
        exact Sim.pure (by
          rintro st - rfl
          exact ⟨by rw [Option.map_some, hs2.2], fun r hr => by cases hr; exact hs2.1⟩)
    · rw [if_neg h8, if_neg h8]
      exact Sim.pure fun _ _ _ => optR_none

/-- A side unfolded as many times as is told. -/
def unfoldN2 (uw2 : Nat → K Nat) : Nat → Nat → K Nat
  | 0, v => pure v
  | n + 1, v => uw2 v >>= unfoldN2 uw2 n

theorem sim_unfoldN {uw2 : Nat → K Nat} {uwS : Val → NM.M St Val} (h : RedSim env tr uw2 uwS) :
    ∀ n, RedSim env tr (unfoldN2 uw2 n) (unfoldNS uwS n)
  | 0 => fun v X => by rw [unfoldN2, unfoldNS]; exact Sim.pure fun _ _ h => h
  | n + 1 => fun v X => by
    rw [unfoldN2, unfoldNS]
    exact Sim.bind (h v X) fun r R => (sim_unfoldN h n r R).pre fun s _ h => h.1

/-- **Do the two sides meet** after as many unfoldings of each as is told?  (`cv_low`,
`cv_ctorarg` of `14_cv.pk`.) -/
def meet2 (uw2 : Nat → K Nat) (a b : Nat) : K Bool :=
  pick2 >>= fun j => pick2 >>= fun k =>
    unfoldN2 uw2 j a >>= fun a' => unfoldN2 uw2 k b >>= fun b' => pure (decide (a' = b'))

theorem sim_meet {uw2 : Nat → K Nat} {uwS : Val → NM.M St Val} (h : RedSim env tr uw2 uwS) :
    CvSim env tr (meet2 uw2) (meetS (pickS (Policy.trace tr)) uwS) := by
  intro a b X Y
  unfold meet2 meetS
  refine Sim.pick fun j => Sim.pick fun k => ?_
  refine Sim.fix fun s0 hI0 ⟨ha, hb⟩ => ?_
  refine Sim.bindF ((sim_unfoldN h j a X).pre (by rintro s - rfl; exact ha)) fun a' A' s1 hI1 hle1 ha' => ?_
  refine Sim.bindF ((sim_unfoldN h k b Y).pre (by rintro s - rfl; exact hb.mono hI0.wf hle1))
    fun b' B' s2 hI2 hle2 hb' => ?_
  refine Sim.pure fun s _ hs => ?_
  subst hs
  have ha2 := ha'.mono hI1.wf hle2
  refine decide_eq_decide.mpr ?_
  rw [← ha2.2, ← hb'.2]
  exact absV_eq_iff hI2.wf hI2.inj ha2.1.2 hb'.1.2

/-- One unfolding, or all the way (`whnf`), as is told. -/
def go2 (uw2 wh2 : Nat → K Nat) (v : Nat) : K Nat :=
  pick2 >>= fun c => if c = 0 then uw2 v else wh2 v

theorem sim_go {uw2 wh2 : Nat → K Nat} {uwS whS : Val → NM.M St Val} (h : RedSim env tr uw2 uwS)
    (hw : RedSim env tr wh2 whS) : RedSim env tr (go2 uw2 wh2) (goS (pickS (Policy.trace tr)) uwS whS) := by
  intro v X
  unfold go2 goS
  refine Sim.pick fun c => ?_
  by_cases hc : c = 0
  · rw [if_pos hc, if_pos hc]; exact h v X
  · rw [if_neg hc, if_neg hc]; exact hw v X

/-- **The δ phase** (`cv_lazy` of `14_cv.pk`, after the literal steps): neither side unfolds:
the stuck phase; one side: `one_sided` of the other, else `unfold`, or `whnf`; both: the test
whether they meet, then the higher rank first; at equal ranks the same-head comparison, then both. -/
def deltaPhase2 (stuck2 : Nat → Nat → Option Nat → K Bool) (os2 : Nat → Nat → K (Option Nat))
    (unfw2 wh2 : Nat → K Nat) (app2 : Nat → Nat → K Bool)
    (loop2 : Nat → Nat → Option Nat → K Bool) (a b : Nat) (A : Option Nat) : K Bool :=
  K.read (fun s => (unfHead2 s a, unfHead2 s b)) >>= fun q =>
    match q.1, q.2 with
    | none, none => stuck2 a b A
    | some _, none =>
      os2 b a >>= fun o =>
        match o with
        | some b₂ => loop2 a b₂ A
        | none => go2 unfw2 wh2 a >>= fun a₂ => loop2 a₂ b A
    | none, some _ =>
      os2 a b >>= fun o =>
        match o with
        | some a₂ => loop2 a₂ b A
        | none => go2 unfw2 wh2 b >>= fun b₂ => loop2 a b₂ A
    | some (ra, _, ca), some (rb, _, cb) =>
      orElse2 (meet2 unfw2 a b)
        (if rankGt ra rb then unfw2 a >>= fun a₂ => loop2 a₂ b A
        else if rankGt rb ra then unfw2 b >>= fun b₂ => loop2 a b₂ A
        else
          orElse2 (if ca = cb then app2 a b else pure false)
            (unfw2 a >>= fun a₂ => unfw2 b >>= fun b₂ => loop2 a₂ b₂ A))

/-- **The δ phase is L1's `deltaPhaseS`.** -/
theorem sim_deltaPhase {stuck2 loop2 : Nat → Nat → Option Nat → K Bool}
    {os2 : Nat → Nat → K (Option Nat)} {unfw2 wh2 : Nat → K Nat} {app2 : Nat → Nat → K Bool}
    {loopS stuckS : CvS St} {appS : Val → Val → NM.M St Bool} {whS wcfS unfS : Val → NM.M St Val}
    (hstuck : TCvSim env tr stuck2 stuckS)
    (hos : ∀ s u X Y, Sim env tr (fun st => VR st s X ∧ VR st u Y) (os2 s u)
      (oneSidedS env wcfS X Y) OptR)
    (hunfw : RedSim env tr unfw2 unfS) (hwh : RedSim env tr wh2 whS)
    (happ : CvSim env tr app2 appS)
    (hloop : TCvSim env tr loop2 loopS) :
    TCvSim env tr (deltaPhase2 stuck2 os2 unfw2 wh2 app2 loop2)
      (deltaPhaseS (pickS (Policy.trace tr)) env loopS stuckS appS whS wcfS unfS) := by
  intro a b A X Y T
  unfold deltaPhase2 deltaPhaseS
  refine Sim.readLT fun s0 hI0 ⟨ha, hb, hA⟩ hct _ => ?_
  rw [unfHead2_spec hI0 hct ha, unfHead2_spec hI0 hct hb]
  have hgo := sim_go hunfw hwh
  have left : ∀ {f2 : Nat → K Nat} {fS : Val → NM.M St Val}, RedSim env tr f2 fS →
      Sim env tr (CP a b A X Y T) (f2 a >>= fun a₂ => loop2 a₂ b A) (fS X >>= fun a₂ => loopS a₂ Y T) BR := fun hf =>
    Sim.bindM CP.mono ((hf a X).pre fun s _ h => h.1) fun a₂ A₂ =>
      (hloop a₂ b A A₂ Y T).pre fun s _ h => ⟨h.1, h.2.2.1, h.2.2.2⟩
  have right : ∀ {f2 : Nat → K Nat} {fS : Val → NM.M St Val}, RedSim env tr f2 fS →
      Sim env tr (CP a b A X Y T) (f2 b >>= fun b₂ => loop2 a b₂ A) (fS Y >>= fun b₂ => loopS X b₂ T) BR := fun hf =>
    Sim.bindM CP.mono ((hf b Y).pre fun s _ h => h.2.1) fun b₂ B₂ =>
      (hloop a b₂ A X B₂ T).pre fun s _ h => ⟨h.2.1, h.1, h.2.2.2⟩
  have hP : CP a b A X Y T s0 := ⟨ha, hb, hA⟩
  cases hua : unfHead2 s0 a with
  | none =>
    cases hub : unfHead2 s0 b with
    | none =>
      dsimp only [Option.map_none]
      exact (hstuck a b A X Y T).pre (by rintro s - rfl; exact hP)
    | some pb =>
      dsimp only [Option.map_none, Option.map_some]
      refine Sim.bindF ((hos a b X Y).pre (by rintro s - rfl; exact ⟨ha, hb⟩))
        fun o o' s1 hI1 hle1 ⟨ho, hv⟩ => ?_
      subst ho
      cases o with
      | some a₂ =>
        dsimp only [Option.map_some]
        exact (hloop a₂ b A _ Y T).pre (by
          rintro s - rfl
          exact ⟨⟨hv a₂ rfl, rfl⟩, hb.mono hI0.wf hle1, hA.mono hI0.wf hle1⟩)
      | none =>
        dsimp only [Option.map_none]
        exact (right hgo).pre (by rintro s - rfl; exact CP.mono _ _ hI0 hle1 hP)
  | some pa =>
    cases hub : unfHead2 s0 b with
    | none =>
      dsimp only [Option.map_none, Option.map_some]
      refine Sim.bindF ((hos b a Y X).pre (by rintro s - rfl; exact ⟨hb, ha⟩))
        fun o o' s1 hI1 hle1 ⟨ho, hv⟩ => ?_
      subst ho
      cases o with
      | some b₂ =>
        dsimp only [Option.map_some]
        exact (hloop a b₂ A X _ T).pre (by
          rintro s - rfl
          exact ⟨ha.mono hI0.wf hle1, ⟨hv b₂ rfl, rfl⟩, hA.mono hI0.wf hle1⟩)
      | none =>
        dsimp only [Option.map_none]
        exact (left hgo).pre (by rintro s - rfl; exact CP.mono _ _ hI0 hle1 hP)
    | some pb =>
      obtain ⟨ra, reg, ca⟩ := pa
      obtain ⟨rb, regb, cb⟩ := pb
      dsimp only [Option.map_some]
      have hcc : s0.atoms.name ca = s0.atoms.name cb ↔ ca = cb :=
        ⟨hI0.inj.name ca cb, fun h => by rw [h]⟩
      refine Sim.pre (pre' := CP a b A X Y T) ?_ (by rintro s - rfl; exact hP)
      refine sim_orElse CP.mono ((sim_meet hunfw a b X Y).pre fun s _ h => ⟨h.1, h.2.1⟩) ?_
      by_cases h1 : rankGt ra rb = true
      · rw [if_pos h1, if_pos h1]; exact left hunfw
      rw [if_neg h1, if_neg h1]
      by_cases h2 : rankGt rb ra = true
      · rw [if_pos h2, if_pos h2]; exact right hunfw
      rw [if_neg h2, if_neg h2]
      refine sim_orElse CP.mono ?_ ?_
      · by_cases hc : ca = cb
        · rw [if_pos hc, if_pos (hcc.mpr hc)]
          exact (happ a b X Y).pre fun s _ h => ⟨h.1, h.2.1⟩
        · rw [if_neg hc, if_neg (mt hcc.mp hc)]
          exact Sim.pure fun _ _ _ => rfl
      · refine Sim.bindM CP.mono ((hunfw a X).pre fun s _ h => h.1) fun a₂ A₂ => ?_
        have hm : Mono fun s => VR s a₂ A₂ ∧ CP a b A X Y T s := fun s s' hI hle h =>
          ⟨h.1.mono hI.wf hle, CP.mono s s' hI hle h.2⟩
        refine Sim.bindM hm ((hunfw b Y).pre fun s _ h => h.2.2.1) fun b₂ B₂ => ?_
        exact (hloop a₂ b₂ A A₂ B₂ T).pre fun s _ h => ⟨h.2.1, h.1, h.2.2.2.2⟩

/-! ## The stuck phase -/

theorem isLam_kind (X : Val) : X.isLam = (kindV X == 5) := by cases X <;> rfl

theorem etaTag_kind (X : Val) :
    X.etaTag = (kindV X == 7 || kindV X == 3 || kindV X == 4 || kindV X == 8) := by
  cases X <;> rfl

/-- λ-η by tags: exactly one side is a `λ` row, the other an application, a constant, a
variable or a projection. -/
def etaK (ka kb : Nat) : Bool :=
  (ka == 5 && (kb == 7 || kb == 3 || kb == 4 || kb == 8)) ||
    (kb == 5 && (ka == 7 || ka == 3 || ka == 4 || ka == 8))

theorem row_proj_of_kind {r : VRec} (h : r.kind = 8) : ∃ sn i x, r = .proj sn i x := by
  cases r <;> first | exact ⟨_, _, _, rfl⟩ | exact absurd h (by simp [VRec.kind])

theorem headOkS_other {σ : Type} (pj : Name → Nat → Val → Val → NM.M σ Bool) {X Y : Val} (hne : X ≠ Y)
    (h3 : ¬(kindV X = 3 ∧ kindV Y = 3)) (h8 : ¬(kindV X = 8 ∧ kindV Y = 8)) :
    headOkS pj X Y = pure false := by
  unfold headOkS
  rw [if_neg hne]
  cases X <;> cases Y <;>
    first | rfl | exact absurd ⟨rfl, rfl⟩ h3 | exact absurd ⟨rfl, rfl⟩ h8

/-- What `head_ok` does at two rows. -/
inductive HdQ where
  | yes (r : Bool)
  | sub (sn i x x' : Nat)

def headQ (cmp : LvlCmp) (s : State) (a b : Nat) : HdQ :=
  match rowD s a, rowD s b with
  | .const c ls, .const c' ls' => .yes (decide (c = c') && cmp.eqs s.atoms ls ls')
  | .proj sn i x, .proj sn' i' x' => if sn = sn' ∧ i = i' then .sub sn i x x' else .yes false
  | _, _ => .yes false

/-- **`head_ok`** (`14_cv.pk`): identical ids; two constants with the same name id and
equivalent level lists (`lvs_eq`); two projections of the same field: `cv_proj` (`pj2`). -/
def headOk2 (cmp : LvlCmp) (pj2 : Nat → Nat → Nat → Nat → K Bool) (a b : Nat) : K Bool :=
  if a = b then pure true
  else
    K.read (fun s => headQ cmp s a b) >>= fun q =>
      match q with
      | .yes r => pure r
      | .sub sn i x x' => pj2 sn i x x'

/-- **`head_ok` is L1's `headOkS`.** -/
theorem sim_headOk {cmp : LvlCmp} (hcmp : cmp.OK) {pj2 : Nat → Nat → Nat → Nat → K Bool}
    {pjS : Name → Nat → Val → Val → NM.M St Bool} (hpj : PjSim env tr pj2 pjS) :
    CvSim env tr (headOk2 cmp pj2) (headOkS pjS) := by
  intro a b X Y
  unfold headOk2
  refine Sim.fix fun s0 hI0 ⟨ha, hb⟩ => ?_
  have hab : X = Y ↔ a = b := by
    rw [← ha.2, ← hb.2]; exact absV_eq_iff hI0.wf hI0.inj ha.1.2 hb.1.2
  by_cases h : a = b
  · rw [if_pos h]
    unfold headOkS
    rw [if_pos (hab.mpr h)]
    exact Sim.pure fun _ _ _ => rfl
  rw [if_neg h]
  have hne : X ≠ Y := mt hab.mp h
  refine Sim.readL fun s1 hI1 hs => ?_
  subst hs
  obtain ⟨ra, hra⟩ := get_of_lt ha.1.2
  obtain ⟨rb, hrb⟩ := get_of_lt hb.1.2
  have hka : kindV X = ra.kind := by rw [← ha.2]; exact kind_abs hI1.wf hra
  have hkb : kindV Y = rb.kind := by rw [← hb.2]; exact kind_abs hI1.wf hrb
  unfold headQ
  rw [rowD_of hra, rowD_of hrb]
  by_cases h3 : ra.kind = 3 ∧ rb.kind = 3
  · obtain ⟨c, ls, rfl⟩ := row_const_of_kind h3.1
    obtain ⟨c', ls', rfl⟩ := row_const_of_kind h3.2
    have hX := absV_const hI1.wf hra
    rw [ha.2] at hX
    have hY := absV_const hI1.wf hrb
    rw [hb.2] at hY
    subst hX
    subst hY
    unfold headOkS
    rw [if_neg hne]
    dsimp only
    have e1 : decide (s1.atoms.name c = s1.atoms.name c') = decide (c = c') :=
      decide_eq_decide.mpr ⟨hI1.inj.name c c', fun h => by rw [h]⟩
    rw [e1, ← hcmp.eqs _ _ _ (hI1.wf.rows a _ hra) (hI1.wf.rows b _ hrb)]
    exact Sim.pure fun _ _ _ => rfl
  by_cases h8 : ra.kind = 8 ∧ rb.kind = 8
  · obtain ⟨sn, i, x, rfl⟩ := row_proj_of_kind h8.1
    obtain ⟨sn', i', x', rfl⟩ := row_proj_of_kind h8.2
    have hX : X = .proj (s1.atoms.name sn) i (absV s1 x) := by
      rw [← ha.2, hI1.wf.absV_eq hra]; rfl
    have hY : Y = .proj (s1.atoms.name sn') i' (absV s1 x') := by
      rw [← hb.2, hI1.wf.absV_eq hrb]; rfl
    subst hX
    subst hY
    have hx := hI1.wf.rows a _ hra
    have hx' := hI1.wf.rows b _ hrb
    unfold headOkS
    rw [if_neg hne]
    dsimp only
    by_cases hc : sn = sn' ∧ i = i'
    · rw [if_pos hc, if_pos ⟨by rw [hc.1], hc.2⟩]
      dsimp only
      exact (hpj sn i x x' _ _ _).pre (by
        rintro s - rfl
        exact ⟨rfl, ⟨⟨hx.1, Nat.lt_trans hx.2 ha.1.2⟩, rfl⟩,
          ⟨⟨hx'.1, Nat.lt_trans hx'.2 hb.1.2⟩, rfl⟩⟩)
    · rw [if_neg hc, if_neg (fun h => hc ⟨hI1.inj.name _ _ h.1, h.2⟩)]
      exact Sim.pure fun _ _ _ => rfl
  · rw [headOkS_other pjS hne (by rw [hka, hkb]; exact h3) (by rw [hka, hkb]; exact h8)]
    cases ra <;> cases rb <;>
      first
        | exact Sim.pure fun _ _ _ => rfl
        | exact absurd ⟨rfl, rfl⟩ h3
        | exact absurd ⟨rfl, rfl⟩ h8

/-- **The last rules** of `cv_lazy` (`14_cv.pk`): `app_rule`; λ-η by tags; the rest (`ext_gate`,
`seta_rule` both ways, `unit_rule`: `more2`). -/
def end2 (app2 : Nat → Nat → K Bool) (lam2 more2 : Nat → Nat → Option Nat → K Bool) (a b : Nat)
    (A : Option Nat) : K Bool :=
  orElse2 (app2 a b)
    (orElse2 (K.read (fun s => etaK (rowD s a).kind (rowD s b).kind) >>= fun e =>
      if e = true then lam2 a b A else pure false) (more2 a b A))

/-- **The last rules are L1's `endStepS`.** -/
theorem sim_end {app2 : Nat → Nat → K Bool} {lam2 more2 : Nat → Nat → Option Nat → K Bool}
    {pk : NM.M St Nat} {pjS : Name → Nat → Val → Val → NM.M St Bool}
    {rc : Expr → Frame → NM.M St Unit} {cvS moreS : CvS St} {cuS : Val → Val → NM.M St Bool}
    {whS : Val → NM.M St Val} {apS : Val → List Val → NM.M St Val} {infS : Val → NM.M St TVal}
    (happ : CvSim env tr app2 (appRuleS pk pjS rc cvS whS infS))
    (hlam : TCvSim env tr lam2 (lamRuleS rc cvS cuS whS apS)) (hmore : TCvSim env tr more2 moreS) :
    TCvSim env tr (end2 app2 lam2 more2) (endStepS pk pjS rc cvS cuS moreS whS apS infS) := by
  intro a b A X Y T
  unfold end2 endStepS
  refine sim_orElse CP.mono ((happ a b X Y).pre fun s _ h => ⟨h.1, h.2.1⟩) ?_
  refine sim_orElse CP.mono ?_ (hmore a b A X Y T)
  refine Sim.readL fun s0 hI0 hP => ?_
  have he : (X.isLam && Y.etaTag || Y.isLam && X.etaTag) =
      etaK (rowD s0 a).kind (rowD s0 b).kind := by
    rw [isLam_kind, isLam_kind, etaTag_kind, etaTag_kind, VR.kind hI0 hP.1, VR.kind hI0 hP.2.1]
    rfl
  unfold etaRuleS
  rw [he]
  by_cases hk : etaK (rowD s0 a).kind (rowD s0 b).kind = true
  · rw [if_pos hk, if_pos hk]
    exact (hlam a b A X Y T).pre (by rintro s - rfl; exact hP)
  · rw [if_neg hk, if_neg hk]
    exact Sim.pure fun _ _ _ => rfl

/-- **The stuck phase** (`cv_lazy` of `14_cv.pk`, after the loop): `head_ok`; `whnf_core_full`
of both sides and a restart through `cv` when either moved; the last rules (`fin2`). -/
def stuck2 (hd2 : Nat → Nat → K Bool) (wcf2 : Nat → K Nat)
    (fin2 cv2 : Nat → Nat → Option Nat → K Bool) (a b : Nat) (A : Option Nat) : K Bool :=
  orElse2 (hd2 a b)
    (wcf2 a >>= fun a₂ => wcf2 b >>= fun b₂ =>
      if a₂ = a ∧ b₂ = b then fin2 a b A else cv2 a₂ b₂ A)

/-- **The stuck phase is L1's `stuckStepS`.** -/
theorem sim_stuck {hd2 : Nat → Nat → K Bool} {wcf2 : Nat → K Nat}
    {fin2 cv2 : Nat → Nat → Option Nat → K Bool} {pjS : Name → Nat → Val → Val → NM.M St Bool}
    {cvS finS : CvS St} {wcfS : Val → NM.M St Val}
    (hhd : CvSim env tr hd2 (headOkS pjS)) (hwcf : RedSim env tr wcf2 wcfS)
    (hfin : TCvSim env tr fin2 finS) (hcv : TCvSim env tr cv2 cvS) :
    TCvSim env tr (stuck2 hd2 wcf2 fin2 cv2) (stuckStepS pjS cvS finS wcfS) := by
  intro a b A X Y T
  unfold stuck2 stuckStepS
  refine sim_orElse CP.mono ((hhd a b X Y).pre fun s _ h => ⟨h.1, h.2.1⟩) ?_
  refine Sim.fix fun s1 hI1 ⟨ha, hb, hA⟩ => ?_
  refine Sim.bindF ((hwcf a X).pre (by rintro s - rfl; exact ha)) fun a₂ A₂ s2 hI2 hle2 ha2 => ?_
  refine Sim.bindF ((hwcf b Y).pre (by rintro s - rfl; exact hb.mono hI1.wf hle2))
    fun b₂ B₂ s3 hI3 hle3 hb2 => ?_
  have hle13 := hle2.trans hle3
  have ha3 := ha.mono hI1.wf hle13
  have hb3 := hb.mono hI1.wf hle13
  have hA3 := hA.mono hI1.wf hle13
  have ha23 := ha2.mono hI2.wf hle3
  have e1 : A₂ = X ↔ a₂ = a := by
    rw [← ha23.2, ← ha3.2]; exact absV_eq_iff hI3.wf hI3.inj ha23.1.2 ha3.1.2
  have e2 : B₂ = Y ↔ b₂ = b := by
    rw [← hb2.2, ← hb3.2]; exact absV_eq_iff hI3.wf hI3.inj hb2.1.2 hb3.1.2
  by_cases hc : a₂ = a ∧ b₂ = b
  · rw [if_pos hc, if_pos ⟨e1.mpr hc.1, e2.mpr hc.2⟩]
    exact (hfin a b A X Y T).pre (by rintro s - rfl; exact ⟨ha3, hb3, hA3⟩)
  · rw [if_neg hc, if_neg (fun h => hc ⟨e1.mp h.1, e2.mp h.2⟩)]
    exact (hcv a₂ b₂ A A₂ B₂ T).pre (by rintro s - rfl; exact ⟨ha23, hb2, hA3⟩)

/-! ## Two projections of the same field -/

/-- **`cv_proj`** (`14_cv.pk`) from the sides `a`, `b`, with `n` rounds of unfolding to go. -/
def projLoop2 (wc2 unf2 : Nat → K Nat) (app2 : Nat → Nat → K Bool)
    (pr2 : Nat → Nat → Nat → K (Option Nat)) (cv2 : Nat → Nat → Option Nat → K Bool)
    (sn i a₀ b₀ : Nat) : Nat → Nat → Nat → K Bool
  | n, a, b =>
    wc2 a >>= fun a₁ => wc2 b >>= fun b₁ =>
      if a₁ = b₁ then pure true
      else
        match n with
        | 0 =>
          pr2 sn i a₁ >>= fun o =>
            match o with
            | none => cv2 a₀ b₀ none
            | some x =>
              pr2 sn i b₁ >>= fun o =>
                match o with
                | none => cv2 a₀ b₀ none
                | some y => cv2 x y none
        | n + 1 =>
          orElse2 (try2 (app2 a₁ b₁))
            (pick2 >>= fun c =>
              (if c = 1 then pure a₁ else unf2 a₁) >>= fun a₂ =>
                (if c = 0 then pure b₁ else unf2 b₁) >>= fun b₂ =>
                  projLoop2 wc2 unf2 app2 pr2 cv2 sn i a₀ b₀ n a₂ b₂)

def projRule2 (wc2 unf2 : Nat → K Nat) (app2 : Nat → Nat → K Bool)
    (pr2 : Nat → Nat → Nat → K (Option Nat)) (cv2 : Nat → Nat → Option Nat → K Bool)
    (sn i a b : Nat) : K Bool :=
  pick2 >>= fun n => projLoop2 wc2 unf2 app2 pr2 cv2 sn i a b n a b

/-- The state of the loop: the field, the sides at the start, the sides now. -/
def PjP (sn a₀ b₀ a b : Nat) (N : Name) (X₀ Y₀ X Y : Val) (s : State) : Prop :=
  (s.atoms.name sn = N ∧ VR s a₀ X₀ ∧ VR s b₀ Y₀) ∧ VR s a X ∧ VR s b Y

theorem PjP.mono {sn a₀ b₀ a b : Nat} {N : Name} {X₀ Y₀ X Y : Val} :
    Mono (PjP sn a₀ b₀ a b N X₀ Y₀ X Y) := fun _ _ hI hle h =>
  ⟨⟨by rw [hle.atoms.name]; exact h.1.1, h.1.2.1.mono hI.wf hle, h.1.2.2.mono hI.wf hle⟩,
    h.2.1.mono hI.wf hle, h.2.2.mono hI.wf hle⟩

section
variable {wc2 unf2 : Nat → K Nat} {app2 : Nat → Nat → K Bool}
  {pr2 : Nat → Nat → Nat → K (Option Nat)} {cv2 : Nat → Nat → Option Nat → K Bool}
  {wcS unfS : Val → NM.M St Val} {appS : Val → Val → NM.M St Bool} {cvS : CvS St}
  (hwc : RedSim env tr wc2 wcS) (hunf : RedSim env tr unf2 unfS) (happ : CvSim env tr app2 appS)
  (hpr : ∀ sn i c N C, Sim env tr (fun s => s.atoms.name sn = N ∧ VR s c C) (pr2 sn i c)
    (Pure.pure (projRed env N i C) : NM.M St (Option Val)) OptR)
  (hcv : TCvSim env tr cv2 cvS)
include hwc hunf happ hpr hcv

theorem sim_projLoop (sn i a₀ b₀ : Nat) (N : Name) (X₀ Y₀ : Val) : ∀ n a b X Y,
    Sim env tr (PjP sn a₀ b₀ a b N X₀ Y₀ X Y) (projLoop2 wc2 unf2 app2 pr2 cv2 sn i a₀ b₀ n a b)
      (projLoopS (pickS (Policy.trace tr)) env wcS unfS appS cvS N i X₀ Y₀ n X Y) BR := by
  have last : ∀ s0 : State, (s0.atoms.name sn = N ∧ VR s0 a₀ X₀ ∧ VR s0 b₀ Y₀) →
      Sim env tr (fun s => s = s0) (cv2 a₀ b₀ none) (cvS X₀ Y₀ none) BR := fun s0 h =>
    (hcv a₀ b₀ none X₀ Y₀ none).pre (by rintro s - rfl; exact ⟨h.2.1, h.2.2, OTR.none⟩)
  intro n
  induction n with
  | zero =>
    intro a b X Y
    rw [projLoop2, projLoopS]
    refine Sim.fix fun s0 hI0 h0 => ?_
    refine Sim.bindF ((hwc a X).pre (by rintro s - rfl; exact h0.2.1)) fun a₁ A₁ s1 hI1 hle1 ha1 => ?_
    have h1 := PjP.mono _ _ hI0 hle1 h0
    refine Sim.bindF ((hwc b Y).pre (by rintro s - rfl; exact h1.2.2)) fun b₁ B₁ s2 hI2 hle2 hb1 => ?_
    have h2 := PjP.mono _ _ hI1 hle2 h1
    replace ha1 := ha1.mono hI1.wf hle2
    have hab : A₁ = B₁ ↔ a₁ = b₁ := by
      rw [← ha1.2, ← hb1.2]; exact absV_eq_iff hI2.wf hI2.inj ha1.1.2 hb1.1.2
    by_cases h : a₁ = b₁
    · rw [if_pos h, if_pos (hab.mpr h)]; exact Sim.pure fun _ _ _ => rfl
    rw [if_neg h, if_neg (mt hab.mp h)]
    refine Sim.bindLF ((hpr sn i a₁ N A₁).pre (by rintro s - rfl; exact ⟨h2.1.1, ha1⟩))
      fun o s3 hI3 hle3 ho => ?_
    have h3 := PjP.mono _ _ hI2 hle3 h2
    replace hb1 := hb1.mono hI2.wf hle3
    rw [ho.1]
    cases o with
    | none => exact last _ h3.1
    | some x =>
      dsimp only [Option.map_some]
      refine Sim.bindLF ((hpr sn i b₁ N B₁).pre (by rintro s - rfl; exact ⟨h3.1.1, hb1⟩))
        fun o' s4 hI4 hle4 ho' => ?_
      rw [ho'.1]
      cases o' with
      | none => exact last _ (PjP.mono _ _ hI3 hle4 h3).1
      | some y =>
        dsimp only [Option.map_some]
        exact (hcv x y none _ _ none).pre (by
          rintro s - rfl
          exact ⟨VR.mono hI3.wf hle4 ⟨ho.2 x rfl, rfl⟩, ⟨ho'.2 y rfl, rfl⟩, OTR.none⟩)
  | succ n ih =>
    intro a b X Y
    rw [projLoop2, projLoopS]
    refine Sim.fix fun s0 hI0 h0 => ?_
    refine Sim.bindF ((hwc a X).pre (by rintro s - rfl; exact h0.2.1)) fun a₁ A₁ s1 hI1 hle1 ha1 => ?_
    have h1 := PjP.mono _ _ hI0 hle1 h0
    refine Sim.bindF ((hwc b Y).pre (by rintro s - rfl; exact h1.2.2)) fun b₁ B₁ s2 hI2 hle2 hb1 => ?_
    have h2 := PjP.mono _ _ hI1 hle2 h1
    replace ha1 := ha1.mono hI1.wf hle2
    have hab : A₁ = B₁ ↔ a₁ = b₁ := by
      rw [← ha1.2, ← hb1.2]; exact absV_eq_iff hI2.wf hI2.inj ha1.1.2 hb1.1.2
    by_cases h : a₁ = b₁
    · rw [if_pos h, if_pos (hab.mpr h)]; exact Sim.pure fun _ _ _ => rfl
    rw [if_neg h, if_neg (mt hab.mp h)]
    refine Sim.pre (pre' := PjP sn a₀ b₀ a₁ b₁ N X₀ Y₀ A₁ B₁) ?_
      (by rintro s - rfl; exact ⟨h2.1, ha1, hb1⟩)
    refine sim_orElse PjP.mono (sim_try ((happ a₁ b₁ A₁ B₁).pre fun s _ h => h.2)) ?_
    refine Sim.pick fun c => ?_
    have ua : Sim env tr (PjP sn a₀ b₀ a₁ b₁ N X₀ Y₀ A₁ B₁) (if c = 1 then pure a₁ else unf2 a₁)
        (if c = 1 then pure A₁ else unfS A₁) VR := by
      by_cases hc : c = 1
      · rw [if_pos hc, if_pos hc]; exact Sim.pure fun s _ h => h.2.1
      · rw [if_neg hc, if_neg hc]; exact (hunf a₁ A₁).pre fun s _ h => h.2.1
    refine Sim.bindM PjP.mono ua fun a₂ A₂ => ?_
    have hm : Mono fun s => VR s a₂ A₂ ∧ PjP sn a₀ b₀ a₁ b₁ N X₀ Y₀ A₁ B₁ s := fun s s' hI hle h =>
      ⟨h.1.mono hI.wf hle, PjP.mono s s' hI hle h.2⟩
    have ub : Sim env tr (fun s => VR s a₂ A₂ ∧ PjP sn a₀ b₀ a₁ b₁ N X₀ Y₀ A₁ B₁ s)
        (if c = 0 then pure b₁ else unf2 b₁) (if c = 0 then pure B₁ else unfS B₁) VR := by
      by_cases hc : c = 0
      · rw [if_pos hc, if_pos hc]; exact Sim.pure fun s _ h => h.2.2.2
      · rw [if_neg hc, if_neg hc]; exact (hunf b₁ B₁).pre fun s _ h => h.2.2.2
    refine Sim.bindM hm ub fun b₂ B₂ => ?_
    exact (ih a₂ b₂ A₂ B₂).pre fun s _ h => ⟨h.2.2.1, h.2.1, h.1⟩

/-- **`cv_proj` is L1's `projRuleS`.** -/
theorem sim_projRule : PjSim env tr (projRule2 wc2 unf2 app2 pr2 cv2)
    (projRuleS (pickS (Policy.trace tr)) env wcS unfS appS cvS) := by
  intro sn i a b N X Y
  unfold projRule2 projRuleS
  refine Sim.pick fun n => ?_
  exact (sim_projLoop hwc hunf happ hpr hcv sn i a b N X Y n a b X Y).pre
    fun s _ h => ⟨h, h.2.1, h.2.2⟩
end

/-! ## The round assembled -/

/-- **What of one round of `cv_lazy` is not yet flat text**: the last rules
(`ext_gate`, `seta_rule` both ways, `unit_rule`: L1's `moreStepS`), the same-head spine
comparison (`app_rule`, which the δ phase also calls), and `one_sided` at a string literal
(`str_lit_of_list` under the tests of the text). -/
structure LzArms where
  more : Nat → (Nat → Nat → Option Nat → K Bool) → (Nat → Nat → K Bool) → Nat → Nat →
    Option Nat → K Bool
  app : Nat → (Nat → Nat → Option Nat → K Bool) → (Nat → Nat → Nat → Nat → K Bool) →
    Nat → Nat → K Bool
  str : Nat → Nat → K (Option Nat)

/-- Their statements, against the L1 text at the same fuel. -/
structure LzArms.OK (L : LzArms) (env : Env) (tr : Nat → Option Snap) (O : OracleS St) :
    Prop where
  more : ∀ n cv2 cu2, TCvSim env tr cv2 (convTS (Policy.trace tr) O env n) →
    CvSim env tr cu2 (convUS (Policy.trace tr) O env n) →
    TCvSim env tr (L.more n cv2 cu2)
      (moreStepS (unitMemoS (Policy.trace tr)) (rcS (Policy.trace tr)) env (convTS (Policy.trace tr) O env n)
        (convUS (Policy.trace tr) O env n) (whnfS (Policy.trace tr) O env n)
        (applyAllS (Policy.trace tr) O env n) (inferS (Policy.trace tr) O env n)
        (checkS (Policy.trace tr) O env n) (inferIOS (Policy.trace tr) O env n))
  app : ∀ n cv2 pj2, TCvSim env tr cv2 (convTS (Policy.trace tr) O env n) →
    PjSim env tr pj2 (projS (Policy.trace tr) O env n) →
    CvSim env tr (L.app n cv2 pj2)
      (appRuleS (pickS (Policy.trace tr)) (projS (Policy.trace tr) O env n) (rcS (Policy.trace tr))
        (convTS (Policy.trace tr) O env n) (whnfS (Policy.trace tr) O env n)
        (headTyS (inferS (Policy.trace tr) O env n) (inferIOS (Policy.trace tr) O env n)))
  str : ∀ (wcf : Val → NM.M St Val) s u l Y,
    Sim env tr (fun st => VR st s (.lit (.strVal l)) ∧ VR st u Y) (L.str s u)
      (oneSidedS env wcf (.lit (.strVal l)) Y) OptR

/-- **One round of `cv_lazy`** (`14_cv.pk`), in L1's order: the quick tests, the `Nat` rule,
the literal step of either side, the δ phase, the stuck phase.  It has the type of
`CvArms.lazy`. -/
noncomputable def lazyArm (ops : AtomOps) (S : Steps) (li : LitOps) (cmp : LvlCmp) (k : Nat) (L : LzArms)
    (n : Nat) (cv2 lz2 : Nat → Nat → Option Nat → K Bool) (cu2 : Nat → Nat → K Bool)
    (fin2 : Nat → Nat → Option Nat → K Bool) (app2 : Nat → Nat → K Bool)
    (pj2 : Nat → Nat → Nat → Nat → K Bool) : Nat → Nat → Option Nat → K Bool :=
  lazyStep2 cmp (convPi2 ops k cv2)
    (lamRule2 ops k cv2 cu2 (whnf2 ops S n) (applyAll2 ops S n)) fin2
    (lazyRest2 (natRule2 li cv2) (natClosed2 (S.lit (whnf2 ops S n))) (whnfCore2 ops S n true)
      lz2
      (deltaPhase2
        (stuck2 (headOk2 cmp pj2) (whnfCore2 ops S n false) fin2 cv2)
        (oneSided2 L.str (whnfCore2 ops S n false))
        (stepM2 ops S n) (whnf2 ops S n) app2 lz2))

/-- **The last rules of `cv_lazy`** at a level. -/
noncomputable def finArm (ops : AtomOps) (S : Steps) (k : Nat) (L : LzArms) (n : Nat)
    (cv2 : Nat → Nat → Option Nat → K Bool) (cu2 : Nat → Nat → K Bool)
    (pj2 : Nat → Nat → Nat → Nat → K Bool) : Nat → Nat → Option Nat → K Bool :=
  end2 (L.app n cv2 pj2) (lamRule2 ops k cv2 cu2 (whnf2 ops S n) (applyAll2 ops S n)) (L.more n cv2 cu2)

/-- **`cv_proj`** at a level. -/
noncomputable def projArm (ops : AtomOps) (S : Steps) (n : Nat)
    (cv2 : Nat → Nat → Option Nat → K Bool) (app2 : Nat → Nat → K Bool) :
    Nat → Nat → Nat → Nat → K Bool :=
  projRule2 (whnfCore2 ops S n true) (stepM2 ops S n) app2 S.proj cv2

section ArmsOK
variable {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {S : Steps}
  {O : OracleS St} (hS : S.OK env tr O)
include hops hk hS

/-- **One round of `cv_lazy` on ids is L1's `lazyS` at fuel `n + 1`**: the statement of
`CvArms.OK.lazy`, over the steps of the weak-head machine (`Steps.OK`), the numeral and
level-comparison services, and `LzArms.OK`. -/
theorem lazyArm_ok {li : LitOps} (hli : li.OK) {cmp : LvlCmp}
    (hcmp : cmp.OK) {L : LzArms} (hL : L.OK env tr O) (k n : Nat)
    (cv2 lz2 : Nat → Nat → Option Nat → K Bool) (cu2 : Nat → Nat → K Bool)
    (fin2 : Nat → Nat → Option Nat → K Bool) (app2 : Nat → Nat → K Bool)
    (pj2 : Nat → Nat → Nat → Nat → K Bool)
    (hcv : TCvSim env tr cv2 (convTS (Policy.trace tr) O env n))
    (hlz : TCvSim env tr lz2 (lazyS (Policy.trace tr) O env n))
    (hcu : CvSim env tr cu2 (convUS (Policy.trace tr) O env n))
    (hfin : TCvSim env tr fin2 (finS (Policy.trace tr) O env n))
    (happ : CvSim env tr app2 (appS (Policy.trace tr) O env n))
    (hpj : PjSim env tr pj2 (projS (Policy.trace tr) O env n)) :
    TCvSim env tr (lazyArm ops S li cmp k L n cv2 lz2 cu2 fin2 app2 pj2)
      (lazyS (Policy.trace tr) O env (n + 1)) := by
  obtain ⟨hap, hwc, hwh⟩ := knot_simF hops hk hS n
  have hwhr := hwh.red
  intro a b A X Y T
  rw [lazyS, lazyStepS_eq]
  exact sim_lazyStep hcmp (fun a b X Y => sim_convPi hops hk hcv a b X Y)
    (sim_lamRule hops hk hcv hcu hwhr hap) hfin
    (sim_lazyRest (sim_natRule hli hcv)
      (sim_natClosed (hS.lit _ _ hwhr)) (hwc true).red hlz
      (sim_deltaPhase
        (sim_stuck (sim_headOk hcmp hpj) (hwc false).red hfin hcv)
        (sim_oneSided (hL.str _) (hwc false).red)
        (sim_stepM hS hap hwhr (hwc true).red) hwhr happ hlz)) a b A X Y T

theorem finArm_ok {L : LzArms} (hL : L.OK env tr O) (k n : Nat)
    (cv2 : Nat → Nat → Option Nat → K Bool) (cu2 : Nat → Nat → K Bool)
    (pj2 : Nat → Nat → Nat → Nat → K Bool)
    (hcv : TCvSim env tr cv2 (convTS (Policy.trace tr) O env n))
    (hcu : CvSim env tr cu2 (convUS (Policy.trace tr) O env n))
    (hpj : PjSim env tr pj2 (projS (Policy.trace tr) O env n)) :
    TCvSim env tr (finArm ops S k L n cv2 cu2 pj2) (finS (Policy.trace tr) O env (n + 1)) := by
  obtain ⟨hap, -, hwh⟩ := knot_simF hops hk hS n
  intro a b A X Y T
  rw [finS]
  exact sim_end (hL.app n cv2 pj2 hcv hpj) (sim_lamRule hops hk hcv hcu hwh.red hap)
    (hL.more n cv2 cu2 hcv hcu) a b A X Y T

theorem projArm_ok (n : Nat) (cv2 : Nat → Nat → Option Nat → K Bool) (app2 : Nat → Nat → K Bool)
    (hcv : TCvSim env tr cv2 (convTS (Policy.trace tr) O env n))
    (happ : CvSim env tr app2 (appS (Policy.trace tr) O env n)) :
    PjSim env tr (projArm ops S n cv2 app2) (projS (Policy.trace tr) O env (n + 1)) := by
  obtain ⟨hap, hwc, hwh⟩ := knot_simF hops hk hS n
  intro sn i a b N X Y
  rw [projS]
  exact sim_projRule (hwc true).red (sim_stepM hS hap hwh.red (hwc true).red) happ hS.proj hcv sn i a b N X Y
end ArmsOK

end

end NM.L2

#print axioms NM.L2.sim_convPi
#print axioms NM.L2.sim_lamRule
#print axioms NM.L2.sim_natRule
#print axioms NM.L2.sim_natClosed
#print axioms NM.L2.sim_lazyStep
#print axioms NM.L2.sim_stepM
#print axioms NM.L2.sim_oneSided
#print axioms NM.L2.sim_deltaPhase
#print axioms NM.L2.sim_headOk
#print axioms NM.L2.sim_stuck
#print axioms NM.L2.sim_projRule
#print axioms NM.L2.lazyArm_ok
