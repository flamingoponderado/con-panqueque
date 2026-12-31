import ConPanqueque.NM.L2.UnitLike

/-!
# NM/L2/IsProof: `is_proof` on the flat stores (U6)

`is_proof`, `is_proof_full` (`13_tc.pk:933-967` at nm-pancake 093467d) against L1's `isProofS`,
`isProofFilterS`, `isProofFullS` (`NM/S/Knot`):

* `getPrf2`, `putPrf2`, `sim_getPrf`, `sim_putPrf`, `sim_memoPrf`: the verdict memo (`VF_PRF`
  and the verdict bit of the value row) as L1's list `prf`.
* `isProofFull2`, `sim_isProofFull`: the full rows (`infer_val_full` twice, `is_prop_sort`).
* `isProofFilter2`, `sim_isProofFilter`: the cheap filter (the λ tests around the cheap
  `whnf_core`, `infer_val_io` twice, `is_prop_sort`).
* `isProof2`, **`sim_isProof`**: the reader, then the memo around the filter and the full rows,
  for every reader that computes L1's.
-/

namespace NM.L2
open ConLeche ConLeche.Rules

section
variable {env : Env} {tr : Nat → Option Snap}

/-! ## The verdict memo -/

/-- `VF_PRF` and the verdict bit, read (`13_tc.pk:935`). -/
def getPrf2 (v : Nat) : K (Option Bool) := K.read fun s => assoc v s.c.t.prf

/-- The verdict stored (`13_tc.pk:958`). -/
def putPrf2 (v : Nat) (r : Bool) : K Unit := fun s _ =>
  .ok () (setT (fun t => { t with prf := (v, r) :: t.prf }) s) [absOrg s]

theorem sim_getPrf {v : Nat} {X : Val} :
    Sim env tr (fun s => VR s v X) (getPrf2 v) (getPrf X) fun _ o o' => o' = o := by
  intro hh s t hI hp hT _
  refine ⟨hI, .refl _, _, t, rfl, hT, rfl, ?_⟩
  show assoc X t.prf = assoc v s.c.t.prf
  rw [hT.ty.cv.prf, ← hp.2]
  have key := assoc_map_key (absV s) (id : Bool → Bool) v s.c.t.prf
    fun p hp' he => (absV_eq_iff hI.wf hI.inj (hI.ty.cv.prf p hp').2 hp.1.2).mp he
  rw [show (assoc v s.c.t.prf).map id = assoc v s.c.t.prf from by
    cases assoc v s.c.t.prf <;> rfl] at key
  exact key

theorem sim_putPrf {v : Nat} {r : Bool} {X : Val} :
    Sim env tr (fun s => VR s v X) (putPrf2 v r) (putPrf (Policy.trace tr) X r)
      fun _ _ _ => True := by
  intro hh s t hI hp hT hag
  have hag' := agree_one hag
  rw [← hT.org] at hag'
  have hle := (setT_spec hI.wf hI.cok fun t => { t with prf := (v, r) :: t.prf }).1
  have hty : TyInv (setT (fun t => { t with prf := (v, r) :: t.prf }) s) :=
    hI.ty.setT' _ rfl rfl rfl ⟨hI.ty.cv.pos, hI.ty.cv.neg, hI.ty.cv.sip, fun p hp' => by
        rcases List.mem_cons.mp hp' with rfl | hp'
        · exact hp.1
        · exact hI.ty.cv.prf p hp', hI.ty.cv.guard⟩
  refine ⟨hI.setTy _ rfl rfl rfl rfl hty, hle, (),
    { t with prf := (X, r) :: t.prf, clk := t.clk + 1 }, ?_,
    hT.setTy _ rfl rfl rfl rfl rfl rfl rfl rfl
      ⟨by rw [absIo_setT]; exact hT.ty.tyio, by rw [absTf_setT]; exact hT.ty.tyf,
        by rw [absCk_setT]; exact hT.ty.chk, ?_, ?_, ?_, hT.ty.cv.sipOn, ?_,
        by rw [absGd_setT]; exact hT.ty.cv.guard⟩, rfl, trivial⟩
  · show Out.ok () ((Policy.trace tr).f { t with prf := (X, r) :: t.prf }) = _
    rw [trace_keep (st := { t with prf := (X, r) :: t.prf }) hag']
  · rw [absPr_setT]; exact hT.ty.cv.pos
  · rw [absPr_setT]; exact hT.ty.cv.neg
  · rw [absSp_setT]; exact hT.ty.cv.sip
  · rw [absPf_setT]
    show (X, r) :: t.prf = (absV s v, r) :: s.c.t.prf.map (absPf s)
    rw [hT.ty.cv.prf, hp.2]

/-- **The memo rule of the verdicts of `is_proof`.** -/
theorem sim_memoPrf {v : Nat} {X : Val} {c2 : K Bool} {cS : NM.M St Bool}
    (hc : Sim env tr (fun s => VR s v X) c2 cS BR) :
    Sim env tr (fun s => VR s v X) (memo2 (getPrf2 v) (putPrf2 v) c2)
      (memo (getPrf X) (putPrf (Policy.trace tr) X) cS) BR := by
  unfold memo2 memo
  refine Sim.bind sim_getPrf fun o o' => Sim.fix fun s1 hI1 ⟨ho, s0, hI0, hp0, hle⟩ => ?_
  subst ho
  have hv1 : VR s1 v X := hp0.mono hI0.wf hle
  cases o' with
  | some r => exact Sim.pure fun _ _ _ => rfl
  | none =>
    refine Sim.bind (hc.pre (by rintro s hI rfl; exact hv1)) fun r r' => ?_
    refine Sim.fix fun s2 hI2 ⟨hr, s', hI', hs', hle'⟩ => ?_
    subst hr
    subst hs'
    refine Sim.bind (sim_putPrf.pre (by rintro s hI rfl; exact hv1.mono hI'.wf hle')) fun _ _ => ?_
    exact Sim.pure fun _ _ _ => rfl

/-! ## The full rows -/

theorem isProofFullS_eq (P : Policy) (O : OracleS St) (env : Env) (n : Nat) (v : Val) :
    isProofFullS P O env n v = inferS P O env n v >>= fun T =>
      match T with
      | .val t => propTypeS (whnfS P O env n) (inferS P O env n) t
      | .lamTy .. => pure false := by
  unfold isProofFullS
  congr 1
  funext T
  cases T with
  | lamTy => rfl
  | val t =>
    show (inferS P O env n t >>= fun T2 => _) = propTypeS _ _ t
    unfold propTypeS
    congr 1
    funext T2
    cases T2 <;> rfl

/-- **The full rows of `is_proof_full`** (`13_tc.pk:950-956`): the full type, not a λ-type; its
full type, not a λ-type, reduced, a sort row at a level equivalent to zero. -/
def isProofFull2 (cmp : LvlCmp) (wh2 : Nat → K Nat) (infp2 : Nat → K (T2 × Pend2)) (v : Nat) :
    K Bool :=
  dropP2 infp2 v >>= fun T =>
    K.read (fun s => tyQ s T) >>= fun q =>
      match q with
      | .val t => propType2 cmp wh2 infp2 t
      | .lam _ _ _ => pure false
      | .bad => K.fail .internal

theorem sim_isProofFull {cmp : LvlCmp} (hcmp : cmp.OK) {P : Policy} {O : OracleS St} {n : Nat}
    {wh2 : Nat → K Nat} (hwh : RedSim env tr wh2 (whnfS P O env n))
    {infp2 : Nat → K (T2 × Pend2)} (hinf : InfPSim env tr infp2 (inferPS P O env n)) :
    PrfSim env tr (isProofFull2 cmp wh2 infp2) (isProofFullS P O env n) := by
  intro v X
  rw [isProofFullS_eq]
  unfold isProofFull2
  refine Sim.fix fun s0 hI0 hv => ?_
  refine Sim.bindF ((hinf.dropP v X).pre (by rintro s - rfl; exact hv))
    fun T TX s1 hI1 hle1 hT => ?_
  refine Sim.readL fun s1' _ hs => ?_
  subst hs
  cases T with
  | val t =>
    obtain ⟨ht, rfl⟩ := hT
    exact (sim_propType hcmp hwh hinf t _).pre (by rintro s - rfl; exact ⟨ht, rfl⟩)
  | lamTy nn f =>
    rcases tyQ_lam hI1 hT with ⟨d1, b1, ty₁, bd₁, fr₁, hq1, rfl, -⟩ | hq1
    · rw [hq1]; exact Sim.pure fun _ _ _ => rfl
    · rw [hq1]; exact Sim.fail

/-! ## The cheap filter -/

/-- The row is a λ-closure (`VTAG(v) == V_LAM`). -/
def isLam2 (s : State) (v : Nat) : Bool := (rowD s v).kind == 5

theorem isLam2_spec {s : State} (hI : Inv s) {v : Nat} {X : Val} (hv : VR s v X) :
    X.isLam = isLam2 s v := by
  rw [isLam_kind, VR.kind hI hv]; rfl

/-- **The cheap filter of `is_proof_full`** (`13_tc.pk:937-948`): a λ row answers no; the cheap
`whnf_core`; a λ row answers no; `infer_val_io` twice, `is_prop_sort`. -/
def isProofFilter2 (cmp : LvlCmp) (wc2 wh2 infio2 : Nat → K Nat) (v : Nat) : K Bool :=
  K.read (fun s => isLam2 s v) >>= fun l =>
    if l then pure false
    else
      wc2 v >>= fun r =>
        K.read (fun s => isLam2 s r) >>= fun l' =>
          if l' then pure false
          else
            infio2 r >>= fun t =>
              infio2 t >>= fun tt =>
                wh2 tt >>= fun w => K.read (fun s => sortZero cmp s w) >>= fun z => pure z

theorem isProofFilterS_eq (P : Policy) (O : OracleS St) (env : Env) (n : Nat) (v : Val) :
    isProofFilterS P O env n v =
      if v.isLam then pure false
      else
        whnfCoreS P O env n true v >>= fun r =>
          if r.isLam then pure false
          else
            inferIOS P O env n r >>= fun t =>
              inferIOS P O env n t >>= fun tt => whnfS P O env n tt >>= propTailS := rfl

theorem sim_isProofFilter {cmp : LvlCmp} (hcmp : cmp.OK) {P : Policy} {O : OracleS St} {n : Nat}
    {wc2 : Nat → K Nat} (hwc : RedSim env tr wc2 (whnfCoreS P O env n true))
    {wh2 : Nat → K Nat} (hwh : RedSim env tr wh2 (whnfS P O env n))
    {infio2 : Nat → K Nat} (hio : IoSim env tr infio2 (inferIOS P O env n)) :
    PrfSim env tr (isProofFilter2 cmp wc2 wh2 infio2) (isProofFilterS P O env n) := by
  intro v X
  rw [isProofFilterS_eq]
  unfold isProofFilter2
  refine Sim.readL fun s0 hI0 hv => ?_
  rw [isLam2_spec hI0 hv]
  cases isLam2 s0 v with
  | true => exact Sim.pure fun _ _ _ => rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    refine Sim.bindF ((hwc v X).pre (by rintro s - rfl; exact hv)) fun r R s1 hI1 hle1 hr => ?_
    refine Sim.readL fun s1' _ hs => ?_
    subst hs
    rw [isLam2_spec hI1 hr]
    cases isLam2 s1' r with
    | true => exact Sim.pure fun _ _ _ => rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine Sim.bindF ((hio r R).pre (by rintro s - rfl; exact hr)) fun t T s2 hI2 hle2 ht => ?_
      refine Sim.bindF ((hio t T).pre (by rintro s - rfl; exact ht))
        fun tt TT s3 hI3 hle3 htt => ?_
      refine Sim.bindF ((hwh tt TT).pre (by rintro s - rfl; exact htt))
        fun w W s4 hI4 hle4 hw => ?_
      refine Sim.readL fun s4' _ hs => ?_
      subst hs
      rw [sortZero_spec hcmp hI4 hw]
      exact Sim.pure fun _ _ _ => rfl

/-! ## `is_proof` -/

/-- A reader computes the L1 reader `rdS`. -/
def RdSim (env : Env) (tr : Nat → Option Snap) (rd2 : Nat → K (Option Bool))
    (rdS : Val → Option Bool) : Prop :=
  ∀ v X, Sim env tr (fun s => VR s v X) (rd2 v) (Pure.pure (rdS X) : NM.M St (Option Bool))
    fun _ r r' => r' = r

/-- **`is_proof`** (`13_tc.pk:962-967`): the reader (`fast_class`), then `is_proof_full`: the
memo, the cheap filter, the full rows. -/
def isProof2 (rd2 : Nat → K (Option Bool)) (cmp : LvlCmp) (wc2 wh2 : Nat → K Nat)
    (infp2 : Nat → K (T2 × Pend2)) (infio2 : Nat → K Nat) (v : Nat) : K Bool :=
  rd2 v >>= fun c =>
    match c with
    | some r => pure r
    | none =>
      memo2 (getPrf2 v) (putPrf2 v)
        (isProofFilter2 cmp wc2 wh2 infio2 v >>= fun f =>
          match f with
          | false => pure false
          | true => isProofFull2 cmp wh2 infp2 v)

theorem sim_isProof {rd2 : Nat → K (Option Bool)} (hrd : RdSim env tr rd2 (fastV env))
    {cmp : LvlCmp} (hcmp : cmp.OK) {P : Policy} {O : OracleS St} {n : Nat}
    (hP : P = Policy.trace tr)
    {wc2 : Nat → K Nat} (hwc : RedSim env tr wc2 (whnfCoreS P O env n true))
    {wh2 : Nat → K Nat} (hwh : RedSim env tr wh2 (whnfS P O env n))
    {infp2 : Nat → K (T2 × Pend2)} (hinf : InfPSim env tr infp2 (inferPS P O env n))
    {infio2 : Nat → K Nat} (hio : IoSim env tr infio2 (inferIOS P O env n)) :
    PrfSim env tr (isProof2 rd2 cmp wc2 wh2 infp2 infio2) (isProofS P O env n) := by
  subst hP
  intro v X
  unfold isProof2 isProofS
  refine Sim.fix fun s0 hI0 hv => ?_
  refine Sim.bindL ((hrd v X).pre (by rintro s - rfl; exact hv)) fun c => ?_
  refine Sim.fix fun s1 hI1 ⟨hc, s0', hI0', hs0, hle⟩ => ?_
  subst hs0
  rw [hc]
  have hv1 : VR s1 v X := hv.mono hI0.wf hle
  cases c with
  | some r => exact Sim.pure fun _ _ _ => rfl
  | none =>
    refine (sim_memoPrf ?_).pre (by rintro s - rfl; exact hv1)
    refine Sim.bind (sim_isProofFilter hcmp hwc hwh hio v X) fun f f' => ?_
    refine Sim.fix fun s2 hI2 ⟨hf, s', hI', hv', hle'⟩ => ?_
    subst hf
    cases f' with
    | false => exact Sim.pure fun _ _ _ => rfl
    | true =>
      exact (sim_isProofFull hcmp hwh hinf v X).pre (by rintro s - rfl; exact hv'.mono hI'.wf hle')

end

end NM.L2

#print axioms NM.L2.sim_isProof
