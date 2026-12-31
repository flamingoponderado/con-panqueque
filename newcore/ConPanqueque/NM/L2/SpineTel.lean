import ConPanqueque.NM.L2.WalkTel
import ConPanqueque.NM.L2.Spine

/-!
# NM/L2/SpineTel: the argument walk of `app_rule` with its telescope

`app_rule` (`14_cv.pk`) compares the arguments of two spines at the domains of the head's type.  Like `infer_app` it does not make the type between two
binders of one telescope: it keeps the node reached, the frame of the first `∀` and the arguments since (`eval_n` for a domain), and makes the type
only when the next argument finds the telescope closed (not a `∀`, a mask that overflows, 16 arguments).  A pair of one argument is not compared
at its domain, and the type after the last argument is not made.

* `SpSt`: a type, or pending arguments; `spStop2`: the test before an argument;
* `spArg2`: one pair of arguments; `spineP2`: the walk;
* **`sim_spineP`**: it is L1's `spineTS`, which makes every type;
* `appRuleP2`, **`sim_appRuleP`**: `app_rule` over it.
-/

namespace NM.L2
open ConLeche

/-- The state of the walk. -/
inductive SpSt
  | ty (t : Nat)
  | tel (pn pf : Nat) (P : List Nat)

/-- The telescope is closed before the next argument. -/
def spStop2 (s : State) (pn j : Nat) : Bool :=
  match nodeRow s pn with
  | some (.pi _ b) => ovfN s b || decide (16 ≤ j)
  | _ => true

section
variable {env : Env} {tr : Nat → Option Snap}

/-- One pair of arguments, at the domain that `dom` makes; a pair of one argument needs none. -/
def spArg2 (cv2 : Nat → Nat → Option Nat → K Bool) (dom : K Nat) (a b : Nat) : K Bool :=
  if a = b then cv2 a b none else dom >>= fun d => cv2 a b (some d)

/-- One pair at an open telescope. -/
def spTel2 (ops : AtomOps) (k : Nat) (cv2 : Nat → Nat → Option Nat → K Bool) (pn pf : Nat) (P : List Nat) (a b : Nat) (cont : SpSt → K Bool) : K Bool :=
  K.read (fun s => nodeRow s pn) >>= fun nr =>
    match nr with
    | some (.pi pd pb) =>
      K.snap >>= fun _ =>
        spArg2 cv2 (K.lift (evalN ops false k pd pf P)) a b >>= fun r =>
          match r with
          | true => K.snap >>= fun _ => K.read (fun s => usesVar s pb) >>= fun u => cont (.tel pb pf (P ++ [if u = true then a else 0]))
          | false => pure false
    | _ => K.fail .internal

/-- One pair at a type: the telescope is opened, or the pair is compared at the `∀`; other types end the typed walk. -/
def spTy2 (ops : AtomOps) (k : Nat) (cv2 : Nat → Nat → Option Nat → K Bool) (wh2 : Nat → K Nat) (t a b : Nat) (as bs : List Nat) (cont : SpSt → K Bool) : K Bool :=
  wh2 t >>= fun w =>
    K.read (fun s => (telRd s w, piKids s w)) >>= fun q =>
      match q.1, q.2 with
      | some (pn, pf), _ => spTel2 ops k cv2 pn pf [] a b cont
      | none, some (pd, pb, pf) =>
        K.snap >>= fun _ =>
          spArg2 cv2 (K.lift (domM ops k (.val w) pd pf)) a b >>= fun r =>
            match r with
            | true =>
              if as.isEmpty = true then K.snap >>= fun _ => pure true
              else piCod2 ops k pb pf a >>= fun t' => K.snap >>= fun _ => cont (.ty t')
            | false => pure false
      | none, none => convArgs2 cv2 (a :: as) (b :: bs)

/-- **The walk.** -/
def spineP2 (ops : AtomOps) (k : Nat) (cv2 : Nat → Nat → Option Nat → K Bool) (wh2 : Nat → K Nat) : List Nat → List Nat → SpSt → K Bool
  | [], [], _ => pure true
  | a :: as, b :: bs, .ty t => spTy2 ops k cv2 wh2 t a b as bs fun S => spineP2 ops k cv2 wh2 as bs S
  | a :: as, b :: bs, .tel pn pf P =>
    K.read (fun s => spStop2 s pn P.length) >>= fun st =>
      if st = true then K.lift (evalN ops false k pn pf P) >>= fun t => spTy2 ops k cv2 wh2 t a b as bs fun S => spineP2 ops k cv2 wh2 as bs S
      else spTel2 ops k cv2 pn pf P a b fun S => spineP2 ops k cv2 wh2 as bs S
  | _, _, _ => pure false

/-! ### The simulation -/

/-- Pending arguments and the type L1 has made there. -/
structure PndW (s : State) (pn pf : Nat) (P : List Nat) (X : Val) : Prop where
  n : pn < s.nodes.size
  f : pf < s.frames.size
  lt : ∀ x ∈ P, x < s.vals.size
  cov : Covers (absN s.atoms s.nodes pn) (absFP s pf P).slots
  ev : NM.eval (absN s.atoms s.nodes pn) (absFP s pf P) = some X

theorem PndW.mono {s s' : State} (hwf : s.WF) (hle : s.Le s') {pn pf : Nat} {P : List Nat} {X : Val} (h : PndW s pn pf P X) : PndW s' pn pf P X := by
  have eF := absFP_le hwf hle h.f h.lt
  have eN := absN_le hwf hle h.n
  exact ⟨hle.nlt h.n, hle.flt h.f, fun x hx => hle.vlt (h.lt x hx), by rw [eN, eF]; exact h.cov, by rw [eN, eF]; exact h.ev⟩

/-- `eval_n` makes the pending type. -/
theorem sim_evalNP {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {k n pf : Nat} {P : List Nat} {X : Val} :
    Sim env tr (fun s => PndW s n pf P X) (K.lift (evalN ops false k n pf P)) (Pure.pure X : NM.M St Val) VR := by
  refine Sim.lift fun s v s' hI hp hm => ?_
  obtain ⟨fr0, hfr0⟩ := get_of_lt hp.f
  obtain ⟨hle, hwf, hc, h0, hv, hev, hfr⟩ := evalN_sim hops hI.wf hI.cok hfr0 hp.lt hm
  obtain ⟨more, e1, e2, -⟩ := hfr.org
  refine ⟨hle, hwf, hc, hfr.inj hk hI.inj, hfr.t, by rw [e1, e2 rfl]; rfl, evalN_rcov hops hI.wf hI.cok hI.cov hfr0 hp.lt hp.cov hm, ⟨h0, hv⟩, ?_⟩
  rw [hp.ev] at hev
  exact (Option.some.inj hev).symm

/-- Pending arguments at a `∀` whose body's mask does not overflow: an open telescope. -/
theorem PndW.open_ {s : State} (hwf : s.WF) {pn pf : Nat} {P : List Nat} {X : Val} (h : PndW s pn pf P X) (hs : spStop2 s pn P.length = false) : Pnd s pn pf P X := by
  unfold spStop2 at hs
  split at hs
  case h_2 => exact nomatch hs
  rename_i pd pb hnr
  rw [Bool.or_eq_false_iff] at hs
  obtain ⟨e, he, hrow⟩ := nodeRow_get hnr
  have hN : absN s.atoms s.nodes pn = .forallE (absN s.atoms s.nodes pd) (absN s.atoms s.nodes pb) := by rw [absN_eq (hwf.nodes.kids pn e he) he, hrow]; rfl
  have q := h.ev
  refine ⟨h.n, h.f, h.lt, ⟨pd, pb, hnr, hs.1⟩, h.cov, _, _, trimFor (absN s.atoms s.nodes pn) (absFP s pf P), hN, ?_, by rw [hN, trimFor_idem]⟩
  rw [hN] at q ⊢
  simp only [NM.eval, Option.some.injEq] at q
  exact q.symm

/-- The state of the walk against L1's type. -/
def SpR (s : State) (S : SpSt) (X : Val) : Prop :=
  match S with
  | .ty t => VR s t X
  | .tel pn pf P => PndW s pn pf P X

theorem SpR.mono {s s' : State} (hwf : s.WF) (hle : s.Le s') {S : SpSt} {X : Val} (h : SpR s S X) : SpR s' S X := by
  cases S with
  | ty t => exact VR.mono hwf hle h
  | tel pn pf P => exact PndW.mono hwf hle h

/-- L1's comparison of a pair does not read the type where the two are one value. -/
def CvRefl (cvS : CvS St) : Prop := ∀ X A, cvS X X A = cvS X X none

theorem sim_spArg {cv2 : Nat → Nat → Option Nat → K Bool} {cvS : CvS St} (hcv : TCvSim env tr cv2 cvS) (hr : CvRefl cvS) {dom : K Nat} {D : Val} {a b : Nat} {X Y : Val} {pre : State → Prop}
    (hd : Sim env tr pre dom (Pure.pure D : NM.M St Val) VR) (hp : ∀ s, Inv s → pre s → VR s a X ∧ VR s b Y) :
    Sim env tr pre (spArg2 cv2 dom a b) (cvS X Y (some D)) BR := by
  refine Sim.fix fun s0 hI0 h0 => ?_
  obtain ⟨ha, hb⟩ := hp s0 hI0 h0
  unfold spArg2
  by_cases e : a = b
  · subst e
    obtain rfl : X = Y := ha.2.symm.trans hb.2
    rw [ite_eq_left rfl, hr]
    exact (hcv a a none X X none).pre (by rintro s - rfl; exact ⟨ha, hb, OTR.none⟩)
  · rw [ite_eq_right e]
    show Sim env tr _ _ (Pure.pure D >>= fun D => cvS X Y (some D)) _
    refine Sim.bindF (hd.pre (by rintro s - rfl; exact h0)) fun d D' s1 hI1 hle1 hD => ?_
    exact (hcv a b (some d) X Y (some D')).pre (by rintro s - rfl; exact ⟨ha.mono hI0.wf hle1, hb.mono hI0.wf hle1, OTR.some hD⟩)

/-- **One pair at an open telescope is L1's step at the type made there.** -/
theorem sim_spTel {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {k : Nat} {cv2 : Nat → Nat → Option Nat → K Bool} {cvS : CvS St} (hcv : TCvSim env tr cv2 cvS) (hr : CvRefl cvS)
    {whS : Val → NM.M St Val} {a b : Nat} {as bs : List Nat} {X Y : Val} {As Bs : List Val} {cont : SpSt → K Bool}
    (hcont : ∀ S T, Sim env tr (fun s => SpR s S T ∧ VRs s as As ∧ VRs s bs Bs) (cont S) (spineTS (rcS (Policy.trace tr)) cvS whS T As Bs) BR) {pn pf : Nat} {P : List Nat} {W : Val} :
    Sim env tr (fun s => Pnd s pn pf P W ∧ (VR s a X ∧ VR s b Y) ∧ VRs s as As ∧ VRs s bs Bs) (spTel2 ops k cv2 pn pf P a b cont)
      (spineStepS (rcS (Policy.trace tr)) cvS whS X Y As Bs W) BR := by
  refine Sim.fix fun s0 hI0 ⟨hp, ⟨ha, hb⟩, has, hbs⟩ => ?_
  obtain ⟨pd, pb, hnr, ho⟩ := hp.pi
  obtain ⟨e, he, hrow⟩ := nodeRow_get hnr
  have hkids := hI0.wf.nodes.kids pn e he
  have hpd : pd < s0.nodes.size := Nat.lt_trans (hkids pd (by rw [hrow]; simp [NRec.kids])) hp.n
  have hpb : pb < s0.nodes.size := Nat.lt_trans (hkids pb (by rw [hrow]; simp [NRec.kids])) hp.n
  have hN : absN s0.atoms s0.nodes pn = .forallE (absN s0.atoms s0.nodes pd) (absN s0.atoms s0.nodes pb) := by rw [absN_eq hkids he, hrow]; rfl
  have hcv0 := hp.cov
  obtain ⟨ty', b', G, hN', hW, hG⟩ := hp.ev
  rw [hN] at hcv0
  obtain ⟨rfl, rfl⟩ : absN s0.atoms s0.nodes pd = ty' ∧ absN s0.atoms s0.nodes pb = b' := by rw [hN] at hN'; exact ⟨(Expr.forallE.inj hN').1, (Expr.forallE.inj hN').2⟩
  have hAd : X.isDummy = false := by rw [← ha.2]; exact hI0.wf.absV_ne_dummy ha.1.1 ha.1.2
  have hFty : (absN s0.atoms s0.nodes pd).hasFvar = false := absN_noFvar hI0.wf.nodes pd
  have hFb : (absN s0.atoms s0.nodes pb).hasFvar = false := absN_noFvar hI0.wf.nodes pb
  have hcd : Covers (absN s0.atoms s0.nodes pd) (absFP s0 pf P).slots := hcv0.mono fun i hi => by simp [Expr.hasLooseBVar, hi]
  have hcb : Covers (absN s0.atoms s0.nodes pb) (X :: (absFP s0 pf P).slots) := Covers.cons (fun i hi => by simp [Expr.hasLooseBVar, hi]) hcv0 hAd
  obtain ⟨dom, hdom⟩ := eval_total (fr := absFP s0 pf P) hcd hFty
  obtain ⟨cod, hcod⟩ := eval_total (fr := ⟨(absFP s0 pf P).inst, X :: (absFP s0 pf P).slots⟩) hcb hFb
  obtain ⟨-, ho⟩ := ovfN_eq hI0.wf ho
  have hdT : NM.eval (absN s0.atoms s0.nodes pd) ⟨G.inst, G.slots⟩ = some dom := by
    rw [← hdom, ← eval_trim _ ⟨G.inst, G.slots⟩, ← trimFor_sub (e' := .forallE (absN s0.atoms s0.nodes pd) (absN s0.atoms s0.nodes pb)) (fun i h => keep_ty h) (fun h => by simp [Expr.hasLevelParam, h]),
      show trimFor _ (⟨G.inst, G.slots⟩ : Frame) = _ from hG, trimFor_sub (fun i h => keep_ty h) (fun h => by simp [Expr.hasLevelParam, h]), eval_trim]
  have hcT : trimFor (absN s0.atoms s0.nodes pb) ⟨G.inst, X :: G.slots⟩ = trimFor (absN s0.atoms s0.nodes pb) ⟨(absFP s0 pf P).inst, X :: (absFP s0 pf P).slots⟩ := by
    rw [← trim_next (ty := absN s0.atoms s0.nodes pd) X ho, hG, trim_next X ho]
  unfold spTel2
  refine Sim.readL fun s0' _ hs => ?_
  subst hs
  rw [hnr, hW]
  unfold spineStepS
  dsimp only
  rw [hdT]
  dsimp only
  rw [hcT, show NM.eval (absN s0'.atoms s0'.nodes pb) (trimFor (absN s0'.atoms s0'.nodes pb) ⟨(absFP s0' pf P).inst, X :: (absFP s0' pf P).slots⟩) = some cod by rw [eval_trim]; exact hcod]
  dsimp only
  refine Sim.bindF sim_snap fun _ _ s1 hI1 hle1 _ => ?_
  refine Sim.bindF (sim_spArg (pre := fun s => s = s1) (D := dom) hcv hr ((sim_evalNP hops hk).pre (by
    rintro s - rfl; exact PndW.mono hI0.wf hle1 ⟨hpd, hp.f, hp.lt, hcd, hdom⟩)) (by rintro s - rfl; exact ⟨ha.mono hI0.wf hle1, hb.mono hI0.wf hle1⟩)) fun r r' s2 hI2 hle2 hr' => ?_
  subst hr'
  have hle02 := hle1.trans hle2
  cases r' with
  | false => exact Sim.pure fun _ _ _ => rfl
  | true =>
    dsimp only
    refine Sim.bindF sim_snap fun _ _ s3 hI3 hle3 _ => ?_
    have hle03 := hle02.trans hle3
    refine Sim.readL fun s3' _ hs => ?_
    subst hs
    have hu : usesVar s3' pb = (nmask (absN s0'.atoms s0'.nodes pb)).keep 0 := by
      obtain ⟨eb, heb⟩ := get_of_lt (hle03.nlt hpb)
      unfold usesVar
      rw [heb]
      dsimp only
      rw [hI3.wf.nodes.mask pb eb heb, absN_le hI0.wf hle03 hpb]
    rw [hu]
    refine (hcont (.tel pb pf _) cod).pre ?_
    rintro s - rfl
    refine ⟨?_, has.mono hI0.wf hle03, hbs.mono hI0.wf hle03⟩
    obtain ⟨va, hva⟩ : ∃ va, va = if (nmask (absN s0'.atoms s0'.nodes pb)).keep 0 = true then a else 0 := ⟨_, rfl⟩
    rw [← hva]
    have eF : absFP s pf (P ++ [va]) = ⟨(absFP s0' pf P).inst, absV s va :: (absFP s0' pf P).slots⟩ := by
      have q := absFP_le hI0.wf hle03 hp.f hp.lt
      rw [← q]; unfold absFP
      rw [List.map_append, List.reverse_append]; rfl
    have eN := absN_le hI0.wf hle03 hpb
    have h1 : va < s.vals.size ∧ (absV s va = X ∨ (nmask (absN s0'.atoms s0'.nodes pb)).keep 0 = false) := by
      cases hbit : (nmask (absN s0'.atoms s0'.nodes pb)).keep 0 with
      | true => rw [hbit, ite_eq_left rfl] at hva; subst hva; exact ⟨(ha.mono hI0.wf hle03).1.2, .inl (ha.mono hI0.wf hle03).2⟩
      | false => rw [hbit, ite_eq_right (by decide)] at hva; subst hva; exact ⟨lt_of_get hI3.wf.v0, .inr rfl⟩
    have eT : trimFor (absN s0'.atoms s0'.nodes pb) (absFP s pf (P ++ [va])) = trimFor (absN s0'.atoms s0'.nodes pb) ⟨(absFP s0' pf P).inst, X :: (absFP s0' pf P).slots⟩ := by
      rw [eF]
      rcases h1.2 with h | h
      · rw [h]
      · exact trimFor_unused h
    refine ⟨hle03.nlt hpb, hle03.flt hp.f, fun x hx => ?_, ?_, by rw [eN, ← eval_trim, eT, eval_trim]; exact hcod⟩
    · rcases List.mem_append.mp hx with h | h
      · exact hle03.vlt (hp.lt x h)
      · obtain rfl := List.mem_singleton.mp h; exact h1.1
    · rw [eN, eF]
      rcases h1.2 with h | h
      · rw [h]; exact hcb
      · intro i hi
        cases i with
        | zero => exact absurd (nmask_sound _ _ hi) (by rw [h]; decide)
        | succ i => exact hcb (i + 1) hi

/-- **One pair at a type.** -/
theorem sim_spTy {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {k : Nat} {cv2 : Nat → Nat → Option Nat → K Bool} {cvS : CvS St} (hcv : TCvSim env tr cv2 cvS) (hr : CvRefl cvS)
    {wh2 : Nat → K Nat} {whS : Val → NM.M St Val} (hwh : RedSim env tr wh2 whS) {t a b : Nat} {as bs : List Nat} {X Y : Val} {As Bs : List Val} (hl : as.length = bs.length) {cont : SpSt → K Bool}
    (hcont : ∀ S T, Sim env tr (fun s => SpR s S T ∧ VRs s as As ∧ VRs s bs Bs) (cont S) (spineTS (rcS (Policy.trace tr)) cvS whS T As Bs) BR) {T : Val} :
    Sim env tr (fun s => VR s t T ∧ (VR s a X ∧ VR s b Y) ∧ VRs s as As ∧ VRs s bs Bs) (spTy2 ops k cv2 wh2 t a b as bs cont)
      (spineTS (rcS (Policy.trace tr)) cvS whS T (X :: As) (Y :: Bs)) BR := by
  refine Sim.fix fun s0 hI0 ⟨ht, ⟨hx, hy⟩, has, hbs⟩ => ?_
  unfold spTy2
  rw [spineTS_cons]
  refine Sim.bindF ((hwh t T).pre (by rintro s - rfl; exact ht)) fun w W s1 hI1 hle1 hw => ?_
  have hx1 := hx.mono hI0.wf hle1
  have hy1 := hy.mono hI0.wf hle1
  have has1 := has.mono hI0.wf hle1
  have hbs1 := hbs.mono hI0.wf hle1
  refine Sim.readL fun s1' _ hs => ?_
  subst hs
  dsimp only
  cases hq : telRd s1' w with
  | some q =>
    obtain ⟨pn, pf⟩ := q
    dsimp only
    refine (sim_spTel hops hk hcv hr hcont).pre ?_
    rintro s - rfl
    refine ⟨?_, ⟨hx1, hy1⟩, has1, hbs1⟩
    obtain ⟨r, hr⟩ := get_of_lt hw.1.2
    unfold telRd at hq
    rw [rowD_of hr] at hq
    split at hq
    · rename_i pn' pf'
      obtain ⟨e, pd, pb, ty', b', fr', he, hrow, rfl, hcp, hnpd, hnpb, hpf⟩ := VR.piRow hI1 hw hr
      have hnr : nodeRow s pn' = some (.pi pd pb) := by simp [nodeRow, he, hrow]
      rw [hnr] at hq
      dsimp only at hq
      split at hq
      · exact nomatch hq
      · rename_i hov
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hq)
        have hN : absN s.atoms s.nodes pn' = .forallE ty' b' := by rw [absN_eq (hI1.wf.nodes.kids pn' e he) he, hrow, ← hnpd.2, ← hnpb.2]; rfl
        have eF : absFP s pf' [] = fr' := by unfold absFP; rw [hpf.2]; rfl
        exact ⟨lt_of_get he, hpf.1, fun x hx => (nomatch hx), ⟨pd, pb, hnr, by simpa using fun q => hov (.inr q)⟩, by rw [hN, eF]; exact hcp, _, _, _, hN, rfl, by rw [eF]⟩
    · exact nomatch hq
  | none =>
    rcases piKids_spec hI1 hw with h1 | ⟨hkn, hne⟩
    case inr =>
      rw [hkn, spineStepS_other _ _ _ _ _ _ _ hne]
      exact (sim_convArgs hcv (a :: as) (b :: bs) (X :: As) (Y :: Bs)).pre (by
        rintro s - rfl
        exact ⟨⟨fun v hv => by
            rcases List.mem_cons.mp hv with rfl | hv
            · exact hx1.1
            · exact has1.1 v hv, by rw [List.map_cons, hx1.2, has1.2]⟩,
          ⟨fun v hv => by
            rcases List.mem_cons.mp hv with rfl | hv
            · exact hy1.1
            · exact hbs1.1 v hv, by rw [List.map_cons, hy1.2, hbs1.2]⟩⟩)
    obtain ⟨pd, pb, pf, ty, bd, fr, hkids, rfl, hcp, hnd, hnb, hf⟩ := h1
    rw [hkids]
    obtain ⟨hcd, ⟨dom, hdom⟩, hbody⟩ := pi_evals hI1 hnd hnb hcp
    have hXd : X.isDummy = false := by rw [← hx1.2]; exact hI1.wf.absV_ne_dummy hx1.1.1 hx1.1.2
    obtain ⟨hcb, cod, hcod⟩ := hbody X hXd
    unfold spineStepS
    dsimp only
    rw [show (⟨fr.inst, fr.slots⟩ : Frame) = fr from rfl, hdom]
    dsimp only
    rw [hcod]
    dsimp only
    refine Sim.bindF sim_snap fun _ _ s2 hI2 hle2 _ => ?_
    refine Sim.bindF (sim_spArg (pre := fun s => s = s2) (D := dom) hcv hr ((sim_domP hops hk hcd hdom).pre (by
      rintro s - rfl; exact ⟨piKids_le hle2 hkids, hnd.mono hI1.wf hle2, hf.mono hI1.wf hle2⟩)) (by rintro s - rfl; exact ⟨hx1.mono hI1.wf hle2, hy1.mono hI1.wf hle2⟩))
      fun r r' s4 hI4 hle4 hr' => ?_
    subst hr'
    cases r' with
    | false => exact Sim.pure fun _ _ _ => rfl
    | true =>
      dsimp only
      have hle14 := hle2.trans hle4
      by_cases he : as.isEmpty = true
      · rw [ite_eq_left he]
        obtain rfl := List.isEmpty_iff.mp he
        obtain rfl := List.length_eq_zero_iff.mp hl.symm
        obtain rfl := has.nil
        obtain rfl := hbs.nil
        refine Sim.bindF sim_snap fun _ _ s6 hI6 hle6 _ => ?_
        rw [spineTS]
        exact Sim.pure fun _ _ _ => rfl
      rw [ite_eq_right he]
      refine Sim.bindLF (b := cod) (R := VR) ((sim_piCod hops hk hcb hcod).pre (by
        rintro s - rfl
        exact ⟨hnb.mono hI1.wf hle14, hf.mono hI1.wf hle14, hx1.mono hI1.wf hle14⟩))
        fun t' s5 hI5 hle5 ht' => ?_
      refine Sim.bindF sim_snap fun _ _ s6 hI6 hle6 _ => ?_
      have hle16 := (hle14.trans hle5).trans hle6
      exact (hcont (.ty t') cod).pre (by
        rintro s - rfl
        exact ⟨ht'.mono hI5.wf hle6, has1.mono hI1.wf hle16, hbs1.mono hI1.wf hle16⟩)

/-- **The walk of `app_rule` is L1's `spineTS`.** -/
theorem sim_spineP {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {k : Nat} {cv2 : Nat → Nat → Option Nat → K Bool} {cvS : CvS St} (hcv : TCvSim env tr cv2 cvS) (hr : CvRefl cvS)
    {wh2 : Nat → K Nat} {whS : Val → NM.M St Val} (hwh : RedSim env tr wh2 whS) (hfix : ∀ X st, X.whnfTag = true → whS X st = .ok X st) :
    ∀ (as bs : List Nat), as.length = bs.length → ∀ (S : SpSt) (T : Val) (As Bs : List Val),
      Sim env tr (fun s => SpR s S T ∧ VRs s as As ∧ VRs s bs Bs) (spineP2 ops k cv2 wh2 as bs S) (spineTS (rcS (Policy.trace tr)) cvS whS T As Bs) BR
  | [], [], _, S, T, As, Bs => by
    refine Sim.fix fun s0 hI0 ⟨_, ha, hb⟩ => ?_
    obtain rfl := ha.nil
    obtain rfl := hb.nil
    rw [spineP2, spineTS]
    exact Sim.pure fun _ _ _ => rfl
  | [], b :: bs, hl, _, _, _, _ => nomatch hl
  | a :: as, [], hl, _, _, _, _ => nomatch hl
  | a :: as, b :: bs, hl, S, T, As, Bs => by
    refine Sim.fix fun s0 hI0 ⟨ht, ha, hb⟩ => ?_
    obtain ⟨X, As', rfl, hx, has⟩ := ha.cons
    obtain ⟨Y, Bs', rfl, hy, hbs⟩ := hb.cons
    have hl' : as.length = bs.length := Nat.succ.inj hl
    have ih := sim_spineP (k := k) hops hk hcv hr hwh hfix as bs hl'
    cases S with
    | ty t => rw [spineP2]; exact (sim_spTy hops hk hcv hr hwh hl' fun S T => ih S T As' Bs').pre (by rintro s - rfl; exact ⟨ht, ⟨hx, hy⟩, has, hbs⟩)
    | tel pn pf P =>
      rw [spineP2]
      refine Sim.readL fun s0' _ hs => ?_
      subst hs
      cases hst : spStop2 s0' pn P.length with
      | true =>
        rw [ite_eq_left rfl]
        show Sim env tr _ _ (Pure.pure T >>= fun T => spineTS (rcS (Policy.trace tr)) cvS whS T (X :: As') (Y :: Bs')) _
        refine Sim.bindF ((sim_evalNP hops hk).pre (by rintro s - rfl; exact ht)) fun t T s1 hI1 hle1 ht1 => ?_
        exact (sim_spTy hops hk hcv hr hwh hl' fun S T => ih S T As' Bs').pre (by
          rintro s - rfl; exact ⟨ht1, ⟨hx.mono hI0.wf hle1, hy.mono hI0.wf hle1⟩, has.mono hI0.wf hle1, hbs.mono hI0.wf hle1⟩)
      | false =>
        rw [ite_eq_right (by decide)]
        have hp := PndW.open_ hI0.wf ht hst
        have hkT : T.whnfTag = true := by
          obtain ⟨ty, b, G, -, rfl, -⟩ := hp.ev
          rfl
        rw [spineTS_cons]
        refine Sim.stepS (mS' := spineStepS (rcS (Policy.trace tr)) cvS whS X Y As' Bs' T) (fun s t _ _ _ => ?_)
          ((sim_spTel hops hk hcv hr fun S T => ih S T As' Bs').pre (by rintro s - rfl; exact ⟨hp, ⟨hx, hy⟩, has, hbs⟩))
        show NM.M.bind _ _ t = _
        unfold NM.M.bind
        rw [hfix _ _ hkT]

/-- **`app_rule`.** -/
def appRuleP2 (ops : AtomOps) (k : Nat) (hd2 : Nat → Nat → K Bool) (hty2 : Nat → K (Option Nat)) (cv2 : Nat → Nat → Option Nat → K Bool) (wh2 : Nat → K Nat) (a b : Nat) : K Bool :=
  K.read (fun s => ((rowD s a).kind, (rowD s b).kind, headArgs2 s a, headArgs2 s b)) >>= fun q =>
    if q.1 = 7 ∧ q.2.1 = 7 then
      if q.2.2.1.2.length = q.2.2.2.2.length then
        hd2 q.2.2.1.1 q.2.2.2.1 >>= fun ok =>
          match ok with
          | true =>
            first2 cv2 q.2.2.1.2 q.2.2.2.2 >>= fun ok =>
              match ok with
              | true =>
                hty2 q.2.2.1.1 >>= fun T =>
                  match T with
                  | some t => spineP2 ops k cv2 wh2 q.2.2.1.2 q.2.2.2.2 (.ty t)
                  | none => convArgs2 cv2 q.2.2.1.2 q.2.2.2.2
              | false => pure false
          | false => pure false
      else pure false
    else pure false

theorem sim_appRuleP {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {k : Nat} {cv2 : Nat → Nat → Option Nat → K Bool} {cvS : CvS St} (hcv : TCvSim env tr cv2 cvS) (hr : CvRefl cvS)
    {wh2 : Nat → K Nat} {whS : Val → NM.M St Val} (hwh : RedSim env tr wh2 whS) (hfix : ∀ X st, X.whnfTag = true → whS X st = .ok X st)
    {hd2 : Nat → Nat → K Bool} {pjS : Name → Nat → Val → Val → NM.M St Bool} (hhd : CvSim env tr hd2 (headOkS pjS)) {hty2 : Nat → K (Option Nat)} {infS : Val → NM.M St TVal}
    (hty : ∀ h H, Sim env tr (fun s => VR s h H) (hty2 h) (infS H) HR) :
    CvSim env tr (appRuleP2 ops k hd2 hty2 cv2 wh2) (appRuleS (pickS (Policy.trace tr)) pjS (rcS (Policy.trace tr)) cvS whS infS) := by
  intro a b X Y
  unfold appRuleP2
  refine Sim.readL fun s0 hI0 ⟨ha, hb⟩ => ?_
  dsimp only
  have hka := VR.kind hI0 ha
  have hkb := VR.kind hI0 hb
  by_cases h7 : (rowD s0 a).kind = 7 ∧ (rowD s0 b).kind = 7
  case neg =>
    rw [ite_eq_right h7, appRuleS_other _ _ _ _ _ _ (by rw [hka, hkb]; exact h7)]
    exact Sim.pure fun _ _ _ => rfl
  rw [ite_eq_left h7]
  obtain ⟨eX, hhX, hasX⟩ := headArgs2_spec hI0 ha
  obtain ⟨eY, hhY, hasY⟩ := headArgs2_spec hI0 hb
  have hX := val_app_of_kind (hka.trans h7.1)
  have hY := val_app_of_kind (hkb.trans h7.2)
  rw [eX] at hX
  rw [eY] at hY
  generalize headArgs2 s0 a = pa at hhX hasX hX
  generalize headArgs2 s0 b = pb at hhY hasY hY
  obtain ⟨h, as⟩ := pa
  obtain ⟨h', bs⟩ := pb
  dsimp only at hhX hasX hX hhY hasY hY ⊢
  subst hX
  subst hY
  unfold appRuleS
  dsimp only
  simp only [List.length_map]
  by_cases hl : as.length = bs.length
  case neg =>
    rw [ite_eq_right hl, ite_eq_right hl]
    exact Sim.pure fun _ _ _ => rfl
  rw [ite_eq_left hl, ite_eq_left hl]
  unfold andThenS
  refine Sim.bindF ((hhd h h' _ _).pre (by rintro s - rfl; exact ⟨⟨hhX, rfl⟩, ⟨hhY, rfl⟩⟩))
    fun ok ok' s1 hI1 hle1 hok => ?_
  subst hok
  cases ok' with
  | false => exact Sim.pure fun _ _ _ => rfl
  | true =>
    dsimp only
    have has : VRs s0 as (as.map (absV s0)) := ⟨hasX, rfl⟩
    have hbs : VRs s0 bs (bs.map (absV s0)) := ⟨hasY, rfl⟩
    refine Sim.bindF ((sim_first hcv as bs _ _).pre (by
      rintro s - rfl; exact ⟨has.mono hI0.wf hle1, hbs.mono hI0.wf hle1⟩)) fun ok ok' s1' hI1' hle1' hok => ?_
    subst hok
    replace hle1 := hle1.trans hle1'
    cases ok' with
    | false => exact Sim.pure fun _ _ _ => rfl
    | true =>
    dsimp only
    refine Sim.bindF ((hty h _).pre (by
      rintro s - rfl; exact VR.mono hI0.wf hle1 ⟨hhX, rfl⟩))
      fun T TX s2 hI2 hle2 hT => ?_
    have hle02 := hle1.trans hle2
    cases T with
    | some t =>
      obtain ⟨Tv, htv, rfl⟩ := hT
      dsimp only
      exact (sim_spineP hops hk hcv hr hwh hfix as bs hl (.ty t) Tv _ _).pre (by
        rintro s - rfl; exact ⟨htv, has.mono hI0.wf hle02, hbs.mono hI0.wf hle02⟩)
    | none =>
      obtain ⟨ty, bd, inst, slots, rfl⟩ := hT
      dsimp only
      exact (sim_convArgs hcv as bs _ _).pre (by
        rintro s - rfl; exact ⟨has.mono hI0.wf hle02, hbs.mono hI0.wf hle02⟩)

end
end NM.L2
#print axioms NM.L2.sim_spineP
#print axioms NM.L2.sim_appRuleP
