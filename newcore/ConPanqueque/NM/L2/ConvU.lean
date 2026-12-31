import ConPanqueque.NM.L2.Spine

/-!
# NM/L2/ConvU: `conv_u` on the flat stores (U6)

The unconditional comparison (`conv_u`, `14_cv.pk`) against L1's `convUStepS`
(`NM/S/ConvRules`), for every callee that simulates:

* `TQ`, `tyQ`, `tyQ_lam`: what a type of the state is for a rule that branches on it: a value
  id, or a λ-type with its domain node, body node and frame.
* `lamsRule2`, **`sim_lamsRule`**: two λ-types (`conv_u`, last case): the domains, one variable
  of the RIGHT domain at the larger of the two frame depths, the bodies by `conv_u`.
* `dropP2`, `InfPSim.dropP`: the type of a value without its origin (`infer_val_full`).
* `convUStep2`, **`sim_convUStep`**: identical ids; both types, left then right; the check of
  the other side's type against a value type, then `cv` at that type; or `lamsRule2`.
-/

namespace NM.L2
open ConLeche ConLeche.Rules

section
variable {env : Env} {tr : Nat → Option Snap} {α β γ δ : Type}

/-! ## A type, as a rule sees it -/

/-- A value type, a λ-type (domain node, body node, frame), or a row L2 does not read. -/
inductive TQ where
  | val (t : Nat)
  | lam (dn bn f : Nat)
  | bad

def tyQ (s : State) : T2 → TQ
  | .val t => .val t
  | .lamTy n f =>
    match nodeRow s n with
    | some (.lam dn bn) => .lam dn bn f
    | _ => .bad

/-- A λ-type of the state is a `TVal.lamTy` whose frame covers the λ, or is not read. -/
theorem tyQ_lam {s : State} (hI : Inv s) {n f : Nat} {TX : TVal} (hT : TR s (.lamTy n f) TX) :
    (∃ dn bn ty b fr, tyQ s (.lamTy n f) = .lam dn bn f ∧ TX = .lamTy ty b fr.inst fr.slots ∧
        Covers (.lam ty b) fr.slots ∧ NR s dn ty ∧ NR s bn b ∧ FR s f fr) ∨
      tyQ s (.lamTy n f) = .bad := by
  obtain ⟨⟨hn, hf, hcov⟩, hTX⟩ := hT
  obtain ⟨e, he⟩ := get_of_lt hn
  have hkids := hI.wf.nodes.kids n e he
  have hrd : nodeRow s n = some e.row := by simp [nodeRow, he]
  simp only [tyQ, hrd]
  cases hrow : e.row with
  | lam dn bn =>
    have hdn : dn < s.nodes.size := Nat.lt_trans (hkids dn (by rw [hrow]; simp [NRec.kids])) hn
    have hbn : bn < s.nodes.size := Nat.lt_trans (hkids bn (by rw [hrow]; simp [NRec.kids])) hn
    have hN : absN s.atoms s.nodes n =
        .lam (absN s.atoms s.nodes dn) (absN s.atoms s.nodes bn) := by
      rw [absN_eq hkids he, hrow]; rfl
    refine .inl ⟨dn, bn, _, _, absF s f, rfl, ?_, ?_, ⟨hdn, rfl⟩, ⟨hbn, rfl⟩, hf, rfl⟩
    · rw [← hTX]
      show lamTyOf _ _ = _
      rw [hN]; rfl
    · rw [← hN]; exact hcov
  | _ => exact .inr rfl

/-- The domain of a `λ` evaluates, and its body under any binding. -/
theorem lam_evals {s : State} (hI : Inv s) {pd pb : Nat} {ty b : Expr} {fr : Frame}
    (hnd : NR s pd ty) (hnb : NR s pb b) (hcp : Covers (.lam ty b) fr.slots) :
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

/-! ## Two λ-types -/

/-- **The last case of `conv_u`** (`14_cv.pk`): the domains of the two λ-types compared without
a type, one variable of the RIGHT domain at the larger of the two frame depths, the two bodies
under it compared by `conv_u`.  Both frames are opened before the first body is evaluated. -/
def lamsRule2 (ops : AtomOps) (k : Nat) (cv2 : Nat → Nat → Option Nat → K Bool)
    (cu2 : Nat → Nat → K Bool) (d1 b1 f1 d2 b2 f2 : Nat) : K Bool :=
  K.lift (eval ops false k d1 f1) >>= fun da =>
    K.lift (eval ops false k d2 f2) >>= fun db =>
      K.snap >>= fun _ => K.snap >>= fun _ =>
        cv2 da db none >>= fun ok =>
          match ok with
          | false => pure false
          | true =>
            K.read (fun s => max (fvdOf s f1) (fvdOf s f2)) >>= fun l =>
              K.lift (fresh2 l db) >>= fun x =>
                K.lift (frMake f1 b1 [x]) >>= fun g1 =>
                  K.lift (frMake f2 b2 [x]) >>= fun g2 =>
                    K.lift (eval ops false k b1 g1) >>= fun ca =>
                      K.lift (eval ops false k b2 g2) >>= fun cb =>
                        K.snap >>= fun _ => K.snap >>= fun _ => cu2 ca cb

/-- **The rule at two λ-types is L1's `lamsRuleS`.** -/
theorem sim_lamsRule {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {k : Nat}
    {cv2 : Nat → Nat → Option Nat → K Bool} {cvS : CvS St} (hcv : TCvSim env tr cv2 cvS)
    {cu2 : Nat → Nat → K Bool} {cuS : Val → Val → NM.M St Bool} (hcu : CvSim env tr cu2 cuS)
    {d1 b1 f1 d2 b2 f2 : Nat} {ty₁ bd₁ ty₂ bd₂ : Expr} {fr₁ fr₂ : Frame}
    (hcp1 : Covers (.lam ty₁ bd₁) fr₁.slots) (hcp2 : Covers (.lam ty₂ bd₂) fr₂.slots) :
    Sim env tr
      (fun s => NR s d1 ty₁ ∧ NR s b1 bd₁ ∧ FR s f1 fr₁ ∧ NR s d2 ty₂ ∧ NR s b2 bd₂ ∧
        FR s f2 fr₂)
      (lamsRule2 ops k cv2 cu2 d1 b1 f1 d2 b2 f2)
      (lamsRuleS (rcS (Policy.trace tr)) cvS cuS ty₁ bd₁ fr₁.inst fr₁.slots ty₂ bd₂ fr₂.inst
        fr₂.slots) BR := by
  refine Sim.fix fun s0 hI0 ⟨hnd1, hnb1, hf1, hnd2, hnb2, hf2⟩ => ?_
  unfold lamsRule2
  obtain ⟨hcd1, ⟨dom1, hdom1⟩, hbody1⟩ := lam_evals hI0 hnd1 hnb1 hcp1
  obtain ⟨hcd2, ⟨dom2, hdom2⟩, hbody2⟩ := lam_evals hI0 hnd2 hnb2 hcp2
  have hvd2 : dom2.vd ≤ max (vds fr₁.slots) (vds fr₂.slots) :=
    Nat.le_trans (eval_vd hdom2) (Nat.le_max_right _ _)
  obtain ⟨hcb1, c1, hc1⟩ := hbody1 (fresh (max (vds fr₁.slots) (vds fr₂.slots)) dom2) rfl
  obtain ⟨hcb2, c2, hc2⟩ := hbody2 (fresh (max (vds fr₁.slots) (vds fr₂.slots)) dom2) rfl
  unfold lamsRuleS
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
    refine Sim.readL fun s5' _ hs => ?_
    subst hs
    have hfv1 : fvdOf s5' f1 = vds fr₁.slots := by
      unfold fvdOf; rw [(hf1.mono hI0.wf hle05).2]
    have hfv2 : fvdOf s5' f2 = vds fr₂.slots := by
      unfold fvdOf; rw [(hf2.mono hI0.wf hle05).2]
    rw [hfv1, hfv2]
    refine Sim.bindLF (R := VR)
      ((sim_fresh2 (l := max (vds fr₁.slots) (vds fr₂.slots)) (D := dom2)).pre (by
        rintro s - rfl; exact hdb4.mono hI4.wf hle5)) fun x s6 hI6 hle6 hx => ?_
    rw [Nat.max_eq_left hvd2] at hx
    have hle06 := hle05.trans hle6
    refine Sim.bindLF (R := FR) ((sim_frOpen (fr := fr₁) (e := bd₁)).pre (by
      rintro s - rfl; exact ⟨hnb1.mono hI0.wf hle06, hf1.mono hI0.wf hle06, hx⟩))
      fun g1 sa hIa hlea hg1 => ?_
    have hle0a := hle06.trans hlea
    refine Sim.bindLF (R := FR) ((sim_frOpen (fr := fr₂) (e := bd₂)).pre (by
      rintro s - rfl
      exact ⟨hnb2.mono hI0.wf hle0a, hf2.mono hI0.wf hle0a, hx.mono hI6.wf hlea⟩))
      fun g2 sb hIb hleb hg2 => ?_
    have hle0b := hle0a.trans hleb
    refine Sim.bindLF (b := c1) (R := VR) ((sim_evalP hops hk (trimFor_covers hcb1) hc1).pre (by
      rintro s - rfl; exact ⟨hnb1.mono hI0.wf hle0b, hg1.mono hIa.wf hleb⟩))
      fun ca s7 hI7 hle7 hca => ?_
    have hle07 := hle0b.trans hle7
    refine Sim.bindLF (b := c2) (R := VR) ((sim_evalP hops hk (trimFor_covers hcb2) hc2).pre (by
      rintro s - rfl
      exact ⟨hnb2.mono hI0.wf hle07, hg2.mono hIb.wf hle7⟩))
      fun cb s8 hI8 hle8 hcb => ?_
    refine Sim.bindF sim_snap fun _ _ s9 hI9 hle9 _ => ?_
    refine Sim.bindF sim_snap fun _ _ s10 hI10 hle10 _ => ?_
    exact (hcu ca cb c1 c2).pre (by
      rintro s - rfl
      exact ⟨hca.mono hI7.wf ((hle8.trans hle9).trans hle10),
        hcb.mono hI8.wf (hle9.trans hle10)⟩)

/-! ## `conv_u` -/

/-- **`infer_val_full`**: the type of a value, without the origin. -/
def dropP2 (infp2 : Nat → K (T2 × Pend2)) (v : Nat) : K T2 := infp2 v >>= fun p => pure p.1

theorem InfPSim.dropP {infp2 : Nat → K (T2 × Pend2)} {infpS : Val → NM.M St (TVal × Pend)}
    (h : InfPSim env tr infp2 infpS) (v : Nat) (X : Val) :
    Sim env tr (fun s => VR s v X) (dropP2 infp2 v) (dropOg infpS X) TR :=
  Sim.bind (h v X) fun _ _ => Sim.pure fun _ _ hp => hp.1.1

/-- A verdict, then a second test only after `true`. -/
def andThen2 (r k : K Bool) : K Bool :=
  r >>= fun x =>
    match x with
    | true => k
    | false => pure false

/-- **`conv_u`** (`14_cv.pk`): identical ids; the two types at the full grade, left then right;
at a value type on the left, the right type is checked against it unless it is the same id
(`if ta != tb`) and the sides are compared at it; at a λ-type on the left and a value type on the right, the same the other way round; at
two λ-types, `lamsRule2`. -/
def convUStep2 (ops : AtomOps) (k : Nat) (cv2 : Nat → Nat → Option Nat → K Bool)
    (cu2 : Nat → Nat → K Bool) (infp2 : Nat → K (T2 × Pend2)) (chk2 : T2 → Nat → K Bool)
    (a b : Nat) : K Bool :=
  if a = b then pure true
  else
    dropP2 infp2 a >>= fun Ta =>
      dropP2 infp2 b >>= fun Tb =>
        K.read (fun s => (tyQ s Ta, tyQ s Tb)) >>= fun q =>
          match q.1 with
          | .val t => andThen2 (idChk2 chk2 Tb t) (cv2 a b (some t))
          | .lam d1 b1 f1 =>
            match q.2 with
            | .val t => andThen2 (chk2 Ta t) (cv2 a b (some t))
            | .lam d2 b2 f2 => lamsRule2 ops k cv2 cu2 d1 b1 f1 d2 b2 f2
            | .bad => K.fail .internal
          | .bad => K.fail .internal

theorem sim_andThen {pre : State → Prop} (hpre : Mono pre) {r2 k2 : K Bool}
    {rS kS : NM.M St Bool} (hr : Sim env tr pre r2 rS BR) (hk : Sim env tr pre k2 kS BR) :
    Sim env tr pre (andThen2 r2 k2) (andThenS rS kS) BR := by
  unfold andThen2 andThenS
  refine Sim.fix fun s0 hI0 hp => ?_
  refine Sim.bindF (hr.pre (by rintro s - rfl; exact hp)) fun x x' s1 hI1 hle1 hx => ?_
  subst hx
  cases x' with
  | false => exact Sim.pure fun _ _ _ => rfl
  | true => exact hk.pre (by rintro s - rfl; exact hpre s0 s hI0 hle1 hp)

/-- **`conv_u` is L1's `convUStepS`**, for every conversion, inference and check that
simulate. -/
theorem sim_convUStep {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {k : Nat}
    {cv2 : Nat → Nat → Option Nat → K Bool} {cvS : CvS St} (hcv : TCvSim env tr cv2 cvS)
    {cu2 : Nat → Nat → K Bool} {cuS : Val → Val → NM.M St Bool} (hcu : CvSim env tr cu2 cuS)
    {infp2 : Nat → K (T2 × Pend2)} {infpS : Val → NM.M St (TVal × Pend)}
    (hinf : InfPSim env tr infp2 infpS) {chk2 : T2 → Nat → K Bool}
    {chkS : Val → TVal → Val → NM.M St Bool} (hchk : ChkSim env tr chk2 chkS) :
    CvSim env tr (convUStep2 ops k cv2 cu2 infp2 chk2)
      (convUStepS (rcS (Policy.trace tr)) cvS cuS (dropOg infpS) chkS) := by
  intro a b X Y
  unfold convUStep2 convUStepS
  refine Sim.fix fun s0 hI0 ⟨ha, hb⟩ => ?_
  have hab : X = Y ↔ a = b := by
    rw [← ha.2, ← hb.2]; exact absV_eq_iff hI0.wf hI0.inj ha.1.2 hb.1.2
  by_cases h : a = b
  · rw [ite_eq_left h, ite_eq_left (hab.mpr h)]
    exact Sim.pure fun _ _ _ => rfl
  rw [ite_eq_right h, ite_eq_right (mt hab.mp h)]
  refine Sim.bindF ((hinf.dropP a X).pre (by rintro s - rfl; exact ha))
    fun Ta TXa s1 hI1 hle1 hTa => ?_
  refine Sim.bindF ((hinf.dropP b Y).pre (by rintro s - rfl; exact hb.mono hI0.wf hle1))
    fun Tb TXb s2 hI2 hle2 hTb => ?_
  have hle02 := hle1.trans hle2
  have ha2 := ha.mono hI0.wf hle02
  have hb2 := hb.mono hI0.wf hle02
  have hTa2 := hTa.mono hI1.wf hle2
  refine Sim.readL fun s2' _ hs => ?_
  subst hs
  dsimp only
  have hm : ∀ {T : T2} {TX : TVal} {t : Nat} {Z : Val}, Mono fun s =>
      VR s a X ∧ VR s b Y ∧ TR s T TX ∧ VR s t Z := fun s s' hI hle hp =>
    ⟨hp.1.mono hI.wf hle, hp.2.1.mono hI.wf hle, hp.2.2.1.mono hI.wf hle,
      hp.2.2.2.mono hI.wf hle⟩
  cases Ta with
  | val t =>
    obtain ⟨hta, rfl⟩ := hTa2
    show Sim env tr _ (andThen2 (idChk2 chk2 Tb t) (cv2 a b (some t))) _ _
    exact (sim_andThen (hm (T := Tb) (TX := TXb) (t := t) (Z := absV s2' t))
      ((sim_idChk hchk Tb t Y TXb _).pre fun s _ hp => ⟨hp.2.2.1, hp.2.2.2⟩)
      ((hcv a b (some t) X Y (some (absV s2' t))).pre fun s _ hp =>
        ⟨hp.1, hp.2.1, OTR.some hp.2.2.2⟩)).pre (by
          rintro s - rfl; exact ⟨ha2, hb2, hTb, hta, rfl⟩)
  | lamTy n1 f1 =>
    rcases tyQ_lam hI2 hTa2 with ⟨d1, b1, ty₁, bd₁, fr₁, hq1, rfl, hcp1, hnd1, hnb1, hf1⟩ | hq1
    case inr => rw [hq1]; exact Sim.fail
    rw [hq1]
    dsimp only
    cases Tb with
    | val t =>
      obtain ⟨htb, rfl⟩ := hTb
      show Sim env tr _ (andThen2 (chk2 (.lamTy n1 f1) t) (cv2 a b (some t))) _ _
      exact (sim_andThen
        (hm (T := .lamTy n1 f1) (TX := .lamTy ty₁ bd₁ fr₁.inst fr₁.slots) (t := t)
          (Z := absV s2' t))
        ((hchk (.lamTy n1 f1) t X _ _).pre fun s _ hp => ⟨hp.2.2.1, hp.2.2.2⟩)
        ((hcv a b (some t) X Y (some (absV s2' t))).pre fun s _ hp =>
          ⟨hp.1, hp.2.1, OTR.some hp.2.2.2⟩)).pre (by
            rintro s - rfl; exact ⟨ha2, hb2, hTa2, htb, rfl⟩)
    | lamTy n2 f2 =>
      rcases tyQ_lam hI2 hTb with ⟨d2, b2, ty₂, bd₂, fr₂, hq2, rfl, hcp2, hnd2, hnb2, hf2⟩ | hq2
      case inr => rw [hq2]; exact Sim.fail
      rw [hq2]
      dsimp only
      exact (sim_lamsRule hops hk hcv hcu hcp1 hcp2).pre (by
        rintro s - rfl; exact ⟨hnd1, hnb1, hf1, hnd2, hnb2, hf2⟩)

end

end NM.L2

#print axioms NM.L2.sim_lamsRule
#print axioms NM.L2.sim_convUStep
