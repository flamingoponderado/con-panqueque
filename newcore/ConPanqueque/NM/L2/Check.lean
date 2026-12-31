import ConPanqueque.NM.L2.Binder

/-!
# L2: `check_lam` on ids (`docs/new-machine/L2-ARCH.md` §9.5)

`check_lam` of `13_tc.pk:308-341` after the reduction of the type and inside the verdict memo:
the λ-type `(n, f)` of a subject against a reduced type `w`.

* `checkLamTail`: L1's `checkLamS` after its `wh` (`checkLamS_eq`, by `rfl`);
* `checkLamW2`: the flat machine's body: a row that is no `∀` is `false`; else the two domains
  are evaluated and compared (the id test, else `cv2`), the λ's body is typed under the variable
  at the level `max (VVD w) (FVD f)`, the codomain is evaluated under the same variable, and the
  two are compared (the id test, else the recursive check);
* **`sim_checkLamW`**: it is L1's tail at the reduced type.

The level: L1's `lamLevel a A slots` reads the type BEFORE its reduction; L1's knot (`checkS`)
passes the reduced type, where the two agree, and so does this file.
-/

namespace NM.L2
open ConLeche

section
variable {env : Env} {tr : Nat → Option Snap} {α β γ δ : Type}

/-- A conversion test simulates L1's. -/
def CvSim (env : Env) (tr : Nat → Option Snap) (cv2 : Nat → Nat → K Bool)
    (cvS : Val → Val → NM.M St Bool) : Prop :=
  ∀ a b X Y, Sim env tr (fun s => VR s a X ∧ VR s b Y) (cv2 a b) (cvS X Y) fun _ r r' => r' = r

/-- L1's `checkLamS` after the reduction `w` of the type `A`. -/
def checkLamTail {σ : Type} (rc : Expr → Frame → NM.M σ Unit) (cv : Val → Val → NM.M σ Bool)
    (inf : Expr → Frame → Val → NM.M σ TVal)
    (rec : Val → TVal → Val → NM.M σ Bool) (a : Val) (ty b : Expr) (inst : Inst)
    (slots : List Val) (A : Val) (w : Val) : NM.M σ Bool :=
  match w with
  | .pi ty' b' inst' slots' =>
    match NM.eval ty ⟨inst, slots⟩, NM.eval ty' ⟨inst', slots'⟩ with
    | some dom, some dom' =>
      rc ty ⟨inst, slots⟩ >>= fun _ =>
      rc ty' ⟨inst', slots'⟩ >>= fun _ =>
      idConv cv dom dom' >>= fun r =>
        match r with
        | true =>
          match NM.eval b (trimFor b ⟨inst, fresh (lamLevel a A slots) dom :: slots⟩),
              NM.eval b' (trimFor b' ⟨inst', fresh (lamLevel a A slots) dom :: slots'⟩) with
          | some body, some cod =>
            rc b (trimFor b ⟨inst, fresh (lamLevel a A slots) dom :: slots⟩) >>= fun _ =>
            rc b' (trimFor b' ⟨inst', fresh (lamLevel a A slots) dom :: slots'⟩) >>= fun _ =>
            inf b (trimFor b ⟨inst, fresh (lamLevel a A slots) dom :: slots⟩) body >>= fun Tb =>
              idChk rec body Tb cod
          | _, _ => M.fail
        | false => pure false
    | _, _ => M.fail
  | _ => pure false

theorem checkLamS_eq {σ : Type} (rc : Expr → Frame → NM.M σ Unit) (cv : Val → Val → NM.M σ Bool)
    (wh : Val → NM.M σ Val) (inf : Expr → Frame → Val → NM.M σ TVal)
    (rec : Val → TVal → Val → NM.M σ Bool) (a : Val) (ty b : Expr) (inst : Inst)
    (slots : List Val) (A : Val) :
    checkLamS rc cv wh inf rec a ty b inst slots A =
      (wh A >>= checkLamTail rc cv inf rec a ty b inst slots A) := by
  rfl

theorem checkLamTail_not {σ : Type} {rc : Expr → Frame → NM.M σ Unit}
    {cv : Val → Val → NM.M σ Bool} {inf : Expr → Frame → Val → NM.M σ TVal}
    {rec : Val → TVal → Val → NM.M σ Bool} {a : Val} {ty b : Expr} {inst : Inst}
    {slots : List Val} {A w : Val} (h : kindV w ≠ 6) :
    checkLamTail rc cv inf rec a ty b inst slots A w = pure false := by
  cases w <;> first | rfl | exact absurd rfl h

/-- The continuation at a `∀` row. -/
def onPi (r : VRec) (y : Nat → Nat → K Bool) : K Bool :=
  match r with
  | .pi n f => y n f
  | _ => pure false

theorem onPi_not {r : VRec} (h : r.kind ≠ 6) (y : Nat → Nat → K Bool) :
    onPi r y = pure false := by
  cases r <;> first | rfl | exact absurd rfl h

theorem row_pi_of_kind {r : VRec} (h : r.kind = 6) : ∃ n f, r = .pi n f := by
  cases r <;> first | exact ⟨_, _, rfl⟩ | exact absurd h (by simp [VRec.kind])

/-- The continuation at the children of a `∀` node. -/
def onPiN (o : Option NRec) (y : Nat → Nat → K Bool) : K Bool :=
  match o with
  | some (.pi d b) => y d b
  | _ => K.fail .internal

/-- The id test before a conversion (`if d != d2` of `13_tc.pk:325`). -/
def idConv2 (cv2 : Nat → Nat → K Bool) (a b : Nat) : K Bool :=
  if a = b then pure true else cv2 a b

theorem sim_idConv {cv2 : Nat → Nat → K Bool} {cvS : Val → Val → NM.M St Bool}
    (hcv : CvSim env tr cv2 cvS) (a b : Nat) (X Y : Val) :
    Sim env tr (fun s => VR s a X ∧ VR s b Y) (idConv2 cv2 a b) (idConv cvS X Y)
      fun _ r r' => r' = r := by
  refine Sim.fix fun s0 hI0 ⟨ha, hb⟩ => ?_
  unfold idConv2 idConv
  by_cases hab : a = b
  · have : X = Y := by rw [← ha.2, ← hb.2, hab]
    rw [ite_eq_left hab, ite_eq_left this]
    exact Sim.pure fun _ _ _ => rfl
  · have : X ≠ Y := fun h => hab ((absV_eq_iff hI0.wf hI0.inj ha.1.2 hb.1.2).mp (by
      rw [ha.2, hb.2, h]))
    rw [ite_eq_right hab, ite_eq_right this]
    exact (hcv a b X Y).pre (by rintro s - rfl; exact ⟨ha, hb⟩)

/-- The id test before a check (`if tb != cod` of `13_tc.pk:333`). -/
def idChk2 (rec2 : T2 → Nat → K Bool) (Tb : T2) (c : Nat) : K Bool :=
  match Tb with
  | .val tb => if tb = c then pure true else rec2 (.val tb) c
  | .lamTy n f => rec2 (.lamTy n f) c

theorem sim_idChk {rec2 : T2 → Nat → K Bool} {recS : Val → TVal → Val → NM.M St Bool}
    (hrec : ChkSim env tr rec2 recS) (Tb : T2) (c : Nat) (x : Val) (TB : TVal) (C : Val) :
    Sim env tr (fun s => TR s Tb TB ∧ VR s c C) (idChk2 rec2 Tb c) (idChk recS x TB C)
      fun _ r r' => r' = r := by
  refine Sim.fix fun s0 hI0 ⟨hT, hc⟩ => ?_
  have hCd : C.isDummy = false := by rw [← hc.2]; exact hI0.wf.absV_ne_dummy hc.1.1 hc.1.2
  cases Tb with
  | val tb =>
    obtain ⟨htb, rfl⟩ := hT
    show Sim env tr _ (if tb = c then pure true else rec2 (.val tb) c)
      (if absV s0 tb = C then pure true else recS x (.val (absV s0 tb)) C) _
    by_cases hab : tb = c
    · have : absV s0 tb = C := by rw [← hc.2, hab]
      rw [ite_eq_left hab, ite_eq_left this]
      exact Sim.pure fun _ _ _ => rfl
    · have : absV s0 tb ≠ C := fun h => hab ((absV_eq_iff hI0.wf hI0.inj htb.2 hc.1.2).mp (by
        rw [hc.2, h]))
      rw [ite_eq_right hab, ite_eq_right this]
      exact (hrec (.val tb) c x _ C).pre (by rintro s - rfl; exact ⟨⟨htb, rfl⟩, hc⟩)
  | lamTy n f =>
    have key : idChk recS x TB C = recS x TB C := by
      rw [← hT.2]
      show idChk recS x (lamTyOf _ _) C = recS x (lamTyOf _ _) C
      unfold lamTyOf
      split
      · rfl
      · have hne : Val.dummy ≠ C := fun h => by rw [← h] at hCd; exact nomatch hCd
        show (if Val.dummy = C then pure true else recS x (.val .dummy) C) = _
        rw [ite_eq_right hne]
    rw [key]
    exact (hrec (.lamTy n f) c x TB C).pre (by rintro s - rfl; exact ⟨hT, hc⟩)

/-- **`fresh(max(VVD(wa), VVD(w)), d)`** of `check_lam` (`13_tc.pk:317-318,326`). -/
def freshL (f w d : Nat) : M Nat := fun s =>
  fresh2 (max (max (fvdOf s f) (vdOf s w)) (fvdOf s f)) d s

theorem sim_freshL {f w d : Nat} {fr : Frame} {W D : Val} (hD : D.vd ≤ vds fr.slots) :
    Sim env tr (fun s => FR s f fr ∧ VR s w W ∧ VR s d D) (K.lift (freshL f w d))
      (Pure.pure (fresh (max (max (vds fr.slots) W.vd) (vds fr.slots)) D) : NM.M St Val) VR := by
  refine Sim.lift fun s v s' hI hs hm => ?_
  obtain ⟨⟨hf, hfe⟩, ⟨hw, hwe⟩, hd, hde⟩ := hs
  have hm' : fresh2 (max (max (fvdOf s f) (vdOf s w)) (fvdOf s f)) d s = .ok (v, s') := hm
  have hfv : fvdOf s f = vds fr.slots := by unfold fvdOf; rw [hfe]
  have hwv : vdOf s w = W.vd := by unfold vdOf; rw [hwe]
  obtain ⟨hle, hwf, hc, hat, hv, -⟩ := fresh2_spec hI.wf hd hm'
  refine ⟨hle, hwf, hI.cok.mono hI.wf hle hc, hat ▸ hI.inj, by rw [hc], by rw [hc],
    hI.cov.plain hI.wf hle (fresh2_plain hm'), hv, ?_⟩
  rw [fresh2_eq hI.wf hd (by
    rw [hde, hfv, hwv]
    exact Nat.le_trans hD (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hm',
    hde, hfv, hwv]

/-- **`check_lam` after the reduction of the type** (`13_tc.pk:320-339`, inside the memo): the
λ-type of the node `n` with children `dn`, `bn` over the frame `f`, against the reduced type `w`. -/
def checkLamW2 (ops : AtomOps) (k : Nat) (cv2 : Nat → Nat → K Bool) (inf2 : Nat → Nat → K T2)
    (rec2 : T2 → Nat → K Bool) (n dn bn f w : Nat) : K Bool :=
  K.read (fun s => rowD s w) >>= fun r =>
    onPi r fun pn pf =>
      K.read (fun s => (s.nodes[pn]?).map (·.row)) >>= fun nr =>
        onPiN nr fun pd pb =>
          K.snap >>= fun _ => K.snap >>= fun _ =>
            K.lift (domM ops k (.lamTy n f) dn f) >>= fun d =>
              K.lift (domM ops k (.val w) pd pf) >>= fun d2 =>
                idConv2 cv2 d d2 >>= fun r =>
                  match r with
                  | true =>
                    K.lift (freshL f w d) >>= fun x =>
                      K.lift (frMake f bn [x]) >>= fun f2 =>
                        K.snap >>= fun _ => K.snap >>= fun _ =>
                          inf2 bn f2 >>= fun Tb =>
                            K.lift (frMake pf pb [x]) >>= fun f3 =>
                              K.lift (eval ops false k pb f3) >>= fun c =>
                                idChk2 rec2 Tb c
                  | false => pure false

/-- **`check_lam` on ids is L1's `checkLamS`** after the reduction of the type. -/
theorem sim_checkLamW {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {k : Nat}
    {cv2 : Nat → Nat → K Bool} {cvS : Val → Val → NM.M St Bool} (hcvS : CvSim env tr cv2 cvS)
    {inf2 : Nat → Nat → K T2} {infS : Expr → Frame → Val → NM.M St TVal}
    (hinf : InfSim env tr inf2 infS)
    {rec2 : T2 → Nat → K Bool} {recS : Val → TVal → Val → NM.M St Bool}
    (hrec : ChkSim env tr rec2 recS)
    {n dn bn f w : Nat} {ty b : Expr} {inst : Inst} {slots : List Val} {W : Val}
    (hcv : Covers (.lam ty b) slots) :
    Sim env tr (fun s => NR s dn ty ∧ NR s bn b ∧ FR s f ⟨inst, slots⟩ ∧ VR s w W ∧ nodeRow s n = some (.lam dn bn))
      (checkLamW2 ops k cv2 inf2 rec2 n dn bn f w)
      (checkLamTail (rcS (Policy.trace tr)) cvS infS recS (.lam ty b inst slots) ty b inst slots
        W W) fun _ r r' => r' = r := by
  unfold checkLamW2
  refine Sim.readL fun s0 hI0 ⟨hnd, hnb, hf, hw, hnr⟩ => ?_
  obtain ⟨r, hr⟩ := get_of_lt hw.1.2
  rw [rowD_of hr]
  by_cases hk6' : ¬ r.kind = 6
  · rw [onPi_not hk6', checkLamTail_not (by rw [← hw.2, kind_abs hI0.wf hr]; exact hk6')]
    exact Sim.pure fun _ _ _ => rfl
  have hk6 : r.kind = 6 := Classical.not_not.mp hk6'
  obtain ⟨pn, pf, rfl⟩ := row_pi_of_kind hk6
  obtain ⟨⟨e, pd, pb, he, hrow⟩, ⟨pfr, hpfr, -⟩⟩ := hI0.wf.rows w _ hr
  have hkids := hI0.wf.nodes.kids pn e he
  have hpn : pn < s0.nodes.size := lt_of_get he
  have hpd : pd < s0.nodes.size := Nat.lt_trans (hkids pd (by rw [hrow]; simp [NRec.kids])) hpn
  have hpb : pb < s0.nodes.size := Nat.lt_trans (hkids pb (by rw [hrow]; simp [NRec.kids])) hpn
  have hN : absN s0.atoms s0.nodes pn =
      .forallE (absN s0.atoms s0.nodes pd) (absN s0.atoms s0.nodes pb) := by
    rw [absN_eq hkids he, hrow]; rfl
  have hWe : W = .pi (absN s0.atoms s0.nodes pd) (absN s0.atoms s0.nodes pb) (absF s0 pf).inst
      (absF s0 pf).slots := by
    rw [← hw.2, hI0.wf.absV_eq hr]
    simp only [absRow, hN]
    rfl
  have hcp : Covers (.forallE (absN s0.atoms s0.nodes pd) (absN s0.atoms s0.nodes pb))
      (absF s0 pf).slots := by
    have := hI0.cov w _ hr
    rw [← hN]
    exact this
  have hnpd : NR s0 pd (absN s0.atoms s0.nodes pd) := ⟨hpd, rfl⟩
  have hnpb : NR s0 pb (absN s0.atoms s0.nodes pb) := ⟨hpb, rfl⟩
  have hpf : FR s0 pf (absF s0 pf) := ⟨lt_of_get hpfr, rfl⟩
  generalize absN s0.atoms s0.nodes pd = ty' at hWe hcp hnpd
  generalize absN s0.atoms s0.nodes pb = b' at hWe hcp hnpb
  generalize absF s0 pf = fr' at hWe hcp hpf
  subst hWe
  have hFty : ty.hasFvar = false := by rw [← hnd.2]; exact absN_noFvar hI0.wf.nodes dn
  have hFb : b.hasFvar = false := by rw [← hnb.2]; exact absN_noFvar hI0.wf.nodes bn
  have hFty' : ty'.hasFvar = false := by rw [← hnpd.2]; exact absN_noFvar hI0.wf.nodes pd
  have hFb' : b'.hasFvar = false := by rw [← hnpb.2]; exact absN_noFvar hI0.wf.nodes pb
  have hcd : Covers ty slots := hcv.mono fun i hi => by simp [Expr.hasLooseBVar, hi]
  have hcd' : Covers ty' fr'.slots := hcp.mono fun i hi => by simp [Expr.hasLooseBVar, hi]
  obtain ⟨dom, hdom⟩ := eval_total (fr := ⟨inst, slots⟩) hcd hFty
  obtain ⟨dom', hdom'⟩ := eval_total (fr := ⟨fr'.inst, fr'.slots⟩) hcd' hFty'
  have hvd := eval_vd hdom
  have hL : lamLevel (.lam ty b inst slots) (.pi ty' b' fr'.inst fr'.slots) slots =
      max (max (vds slots) (Val.pi ty' b' fr'.inst fr'.slots).vd) (vds slots) := by
    unfold lamLevel
    rw [Val.vd]
  generalize hXe : fresh (max (max (vds slots) (Val.pi ty' b' fr'.inst fr'.slots).vd)
    (vds slots)) dom = X
  have hXd : X.isDummy = false := by rw [← hXe]; rfl
  have hcb : Covers b (X :: slots) :=
    Covers.cons (fun i hi => by simp [Expr.hasLooseBVar, hi]) hcv hXd
  have hcb' : Covers b' (X :: fr'.slots) :=
    Covers.cons (fun i hi => by simp [Expr.hasLooseBVar, hi]) hcp hXd
  obtain ⟨body, hbody⟩ := eval_total (fr := trimFor b ⟨inst, X :: slots⟩)
    (trimFor_covers hcb) hFb
  obtain ⟨cod, hcod⟩ := eval_total (fr := trimFor b' ⟨fr'.inst, X :: fr'.slots⟩)
    (trimFor_covers hcb') hFb'
  dsimp only [onPi]
  refine Sim.readL fun s0' _ hs => ?_
  subst hs
  have hrd : (s0'.nodes[pn]?).map (·.row) = some (.pi pd pb) := by
    rw [he]; exact congrArg some hrow
  rw [hrd]
  dsimp only [onPiN, checkLamTail]
  rw [hdom, hdom']
  dsimp only
  rw [hL, hXe, hbody, hcod]
  refine Sim.bindF sim_snap fun _ _ s1 hI1 hle1 _ => ?_
  refine Sim.bindF sim_snap fun _ _ s2 hI2 hle2 _ => ?_
  have hle02 := hle1.trans hle2
  refine Sim.bindLF (b := dom) (R := VR) ((sim_domP hops hk hcd hdom).pre (by
    rintro s - rfl; exact ⟨domKids_le hle02 (domKids_lam hnr), hnd.mono hI0.wf hle02, hf.mono hI0.wf hle02⟩))
    fun d s3 hI3 hle3 hd => ?_
  have hle03 := hle02.trans hle3
  refine Sim.bindLF (b := dom') (R := VR)
    ((sim_domP (pb := pb) (fr := ⟨fr'.inst, fr'.slots⟩) hops hk hcd' hdom').pre (by
      rintro s - rfl; exact ⟨piKids_le hle03 (by simp [piKids, rowD_of hr, nodeRow, he, hrow]), hnpd.mono hI0.wf hle03, hpf.mono hI0.wf hle03⟩))
    fun d2 s4 hI4 hle4 hd2 => ?_
  have hle04 := hle03.trans hle4
  refine Sim.bindF ((sim_idConv hcvS d d2 dom dom').pre (by
    rintro s - rfl; exact ⟨hd.mono hI3.wf hle4, hd2⟩)) fun r r' s5 hI5 hle5 hr => ?_
  subst hr
  have hle05 := hle04.trans hle5
  cases r' with
  | false => exact Sim.pure fun _ _ _ => rfl
  | true =>
    dsimp only
    have hfx : Sim env tr (fun s => FR s f ⟨inst, slots⟩ ∧
        VR s w (.pi ty' b' fr'.inst fr'.slots) ∧ VR s d dom) (K.lift (freshL f w d))
        (Pure.pure X : NM.M St Val) VR := by
      rw [← hXe]; exact sim_freshL (fr := ⟨inst, slots⟩) hvd
    refine Sim.bindLF (b := X) (R := VR) (hfx.pre (by
      rintro s - rfl
      exact ⟨hf.mono hI0.wf hle05, hw.mono hI0.wf hle05, hd.mono hI3.wf (hle4.trans hle5)⟩))
      fun x s6 hI6 hle6 hx => ?_
    have hle06 := hle05.trans hle6
    refine Sim.bindLF (b := trimFor b ⟨inst, X :: slots⟩) (R := FR)
      ((sim_frOpen (fr := ⟨inst, slots⟩)).pre (by
        rintro s - rfl; exact ⟨hnb.mono hI0.wf hle06, hf.mono hI0.wf hle06, hx⟩))
      fun f2 s7 hI7 hle7 hf2 => ?_
    have hle07 := hle06.trans hle7
    refine Sim.bindF sim_snap fun _ _ s8 hI8 hle8 _ => ?_
    refine Sim.bindF sim_snap fun _ _ s9 hI9 hle9 _ => ?_
    refine Sim.bindF ((hinf bn f2 b _ body (trimFor_covers hcb)).pre (by
      rintro s - rfl
      exact ⟨hnb.mono hI0.wf (hle07.trans (hle8.trans hle9)), hf2.mono hI7.wf (hle8.trans hle9)⟩))
      fun Tb TB s10 hI10 hle10 hTb => ?_
    have hle010 := ((hle07.trans hle8).trans hle9).trans hle10
    refine Sim.bindLF (b := trimFor b' ⟨fr'.inst, X :: fr'.slots⟩) (R := FR)
      ((sim_frOpen (fr := fr')).pre (by
        rintro s - rfl
        exact ⟨hnpb.mono hI0.wf hle010, hpf.mono hI0.wf hle010,
          hx.mono hI6.wf (hle7.trans (hle8.trans (hle9.trans hle10)))⟩))
      fun f3 s11 hI11 hle11 hf3 => ?_
    refine Sim.bindLF (b := cod) (R := VR)
      ((sim_evalP hops hk (trimFor_covers hcb') hcod).pre (by
        rintro s - rfl; exact ⟨hnpb.mono hI0.wf (hle010.trans hle11), hf3⟩))
      fun c s12 hI12 hle12 hc => ?_
    exact (sim_idChk hrec Tb c body TB cod).pre (by
      rintro s - rfl; exact ⟨hTb.mono hI10.wf (hle11.trans hle12), hc⟩)

end

end NM.L2

#print axioms NM.L2.sim_checkLamW

/-! ## `check_arg`: the conversion, or `check_lam` under the verdict memo -/

namespace NM.L2
open ConLeche

section
variable {env : Env} {tr : Nat → Option Snap} {O : OracleS St}

/-- **`check_ty`** (`13_tc.pk:291-294`, `check_lam` `:308-341`): a value type is converted; a
λ-type `(n, f)` is checked against the reduction `w` of the type under the verdict memo keyed
by `(n, f, w)`. -/
def checkT2 (ops : AtomOps) (k : Nat) (wh2 : Nat → K Nat) (cv2 : Nat → Nat → K Bool)
    (inf2 : Nat → Nat → K T2) (rec2 : T2 → Nat → K Bool) (T : T2) (A : Nat) : K Bool :=
  match T with
  | .val ta => cv2 ta A
  | .lamTy n f =>
    K.read (fun s => (s.nodes[n]?).map (·.row)) >>= fun (nr : Option NRec) =>
      match nr with
      | some (.lam dn bn) =>
        wh2 A >>= fun w =>
          memo2 (getChk2 n f w) (putChk2 n f w) (checkLamW2 ops k cv2 inf2 rec2 n dn bn f w)
      | _ => K.fail .internal

/-- **`check_ty` on ids is one unfolding of L1's `checkS`** at a positive fuel of the callees:
the second reduction of the type in `checkLamS` is a read of the column `w` on the L1 side. -/
theorem sim_checkT {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {k m : Nat} (hm : 0 < m)
    {wh2 : Nat → K Nat} (hwh : RedSimW env tr wh2 (whnfS (Policy.trace tr) O env m))
    {cv2 : Nat → Nat → K Bool} (hcvS : CvSim env tr cv2 O.conv)
    {inf2 : Nat → Nat → K T2}
    (hinf : InfSim env tr inf2 fun e fr _ => dropN (inferNS (Policy.trace tr) O env m) e fr)
    {rec2 : T2 → Nat → K Bool} (hrec : ChkSim env tr rec2 (checkS (Policy.trace tr) O env m))
    (T : T2) (A : Nat) (x : Val) (TX : TVal) (X : Val) :
    Sim env tr (fun s => TR s T TX ∧ VR s A X) (checkT2 ops k wh2 cv2 inf2 rec2 T A)
      (checkS (Policy.trace tr) O env (m + 1) x TX X) fun _ r r' => r' = r := by
  refine Sim.fix fun s0 hI0 ⟨hT, hA⟩ => ?_
  cases T with
  | val ta =>
    obtain ⟨hta, rfl⟩ := hT
    show Sim env tr _ (cv2 ta A) (checkS (Policy.trace tr) O env (m + 1) x (.val (absV s0 ta)) X) _
    rw [checkS]
    exact (hcvS ta A _ X).pre (by rintro s - rfl; exact ⟨⟨hta, rfl⟩, hA⟩)
  | lamTy n f =>
    obtain ⟨⟨hn, hf, hcov⟩, hTX⟩ := hT
    obtain ⟨e, he⟩ := get_of_lt hn
    have hkids := hI0.wf.nodes.kids n e he
    unfold checkT2
    dsimp only
    refine Sim.readL fun s0' _ hs => ?_
    subst hs
    have hrd : (s0'.nodes[n]?).map (·.row) = some e.row := by rw [he]; rfl
    rw [hrd]
    cases hrow : e.row with
    | lam dn bn =>
      dsimp only
      have hdn : dn < s0'.nodes.size :=
        Nat.lt_trans (hkids dn (by rw [hrow]; simp [NRec.kids])) hn
      have hbn : bn < s0'.nodes.size :=
        Nat.lt_trans (hkids bn (by rw [hrow]; simp [NRec.kids])) hn
      have hN : absN s0'.atoms s0'.nodes n =
          .lam (absN s0'.atoms s0'.nodes dn) (absN s0'.atoms s0'.nodes bn) := by
        rw [absN_eq hkids he, hrow]; rfl
      have hcv : Covers (.lam (absN s0'.atoms s0'.nodes dn) (absN s0'.atoms s0'.nodes bn))
          (absF s0' f).slots := by rw [← hN]; exact hcov
      have hnd : NR s0' dn (absN s0'.atoms s0'.nodes dn) := ⟨hdn, rfl⟩
      have hnb : NR s0' bn (absN s0'.atoms s0'.nodes bn) := ⟨hbn, rfl⟩
      have hfr : FR s0' f ⟨(absF s0' f).inst, (absF s0' f).slots⟩ := ⟨hf, rfl⟩
      have hkr : KR s0' (.node n f) (.lam (absN s0'.atoms s0'.nodes dn)
          (absN s0'.atoms s0'.nodes bn) (absF s0' f).inst (absF s0' f).slots) := by
        refine ⟨⟨hn, hf⟩, ?_⟩
        show nodeVal _ _ = _
        rw [hN]; rfl
      have hTX' : TX = .lamTy (absN s0'.atoms s0'.nodes dn) (absN s0'.atoms s0'.nodes bn)
          (absF s0' f).inst (absF s0' f).slots := by
        rw [← hTX]
        show lamTyOf _ _ = _
        rw [hN]; rfl
      generalize absN s0'.atoms s0'.nodes dn = ty at hcv hnd hkr hTX'
      generalize absN s0'.atoms s0'.nodes bn = b at hcv hnb hkr hTX'
      generalize (absF s0' f).inst = inst at hfr hkr hTX'
      generalize (absF s0' f).slots = slots at hcv hfr hkr hTX'
      subst hTX'
      rw [checkS]
      refine Sim.bindF ((hwh A X).pre (by rintro s - rfl; exact hA))
        fun w W s1 hI1 hle1 hw => ?_
      refine (sim_memoChk (L := .lam ty b inst slots) (A := W)
        (pre := fun s => (NR s dn ty ∧ NR s bn b ∧ FR s f ⟨inst, slots⟩ ∧ VR s w W ∧ nodeRow s n = some (.lam dn bn)) ∧
          FixW s w ∧ KR s (.node n f) (.lam ty b inst slots))
        (fun s _ hp => ⟨hp.2.2, hp.1.2.2.2.1⟩)
        (fun s s' hI hle hp => ⟨⟨hp.1.1.mono hI.wf hle, hp.1.2.1.mono hI.wf hle,
          hp.1.2.2.1.mono hI.wf hle, hp.1.2.2.2.1.mono hI.wf hle, nodeRow_le hle hp.1.2.2.2.2⟩,
          hp.2.1.mono hle hp.1.2.2.2.1.1.2, hp.2.2.mono hI.wf hle⟩) ?_).pre (by
          rintro s - rfl
          exact ⟨⟨hnd.mono hI0.wf hle1, hnb.mono hI0.wf hle1, hfr.mono hI0.wf hle1, hw.1,
            nodeRow_le hle1 (by simp [nodeRow, he, hrow])⟩, hw.2, hkr.mono hI0.wf hle1⟩)
      refine Sim.eqS (checkLamS_eq ..) (Sim.stepS (mS' := checkLamTail (rcS (Policy.trace tr))
        O.conv (fun e fr _ => dropN (inferNS (Policy.trace tr) O env m) e fr)
        (checkS (Policy.trace tr) O env m) (.lam ty b inst slots) ty b inst slots W W)
        (fun s t hI hp hT => ?_)
        ((sim_checkLamW hops hk hcvS hinf hrec hcv).pre fun s _ hp => hp.1))
      show M.bind _ _ t = _
      unfold M.bind
      rw [whnfS_again hI hT hp.1.2.2.2.1 hp.2.1 hm]
    | _ => exact Sim.fail

end

end NM.L2

#print axioms NM.L2.sim_checkT
