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
open ConLeche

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

end

end NM.L2

#print axioms NM.L2.sim_convPi
#print axioms NM.L2.sim_lamRule
