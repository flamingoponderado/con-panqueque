import ConPanqueque.NM.L2.ConvU

/-!
# NM/L2/More: the rules after λ-η on the flat stores (U6)

`moreStepS` (`NM/S/ConvEta`) is `ext_gate`/`lam_rule`, then `seta_rule` both ways, then
`unit_rule`.  Here:

* `extGate2`, `extGate2_spec`: `ext_gate` (`14_cv.pk`) by the columns `CKIND`, `CMI`, `CCNP`,
  `CCNF` is L1's `extGate`.
* `extMore2`, **`sim_extMore`**: the gate, then `lam_rule` at a type that reduces to a `∀`, or
  `conv_u` without a type, against `extMoreS`.
* `orElse2`, `sim_orElse`; `more2`, **`sim_more`**: the chain, over `seta_rule` and `unit_rule`
  as parameters.
-/

namespace NM.L2
open ConLeche ConLeche.Rules

section
variable {env : Env} {tr : Nat → Option Snap} {α β γ δ : Type}

/-! ## `ext_gate` -/

/-- **`ext_gate`** (`14_cv.pk`): a recursor applied to at most its arguments up to the major
premise, or a constructor short of its fields. -/
def extGate2 (s : State) (v : Nat) : Bool :=
  match rowD s (headArgs2 s v).1 with
  | .const c _ =>
    if (s.ct c).kind = 6 then decide ((headArgs2 s v).2.length ≤ (s.ct c).mi)
    else if (s.ct c).kind = 5 then
      decide ((headArgs2 s v).2.length < (s.ct c).cnp + (s.ct c).cnf)
    else false
  | _ => false

theorem extGate_of_head {X : Val} (h : kindV X.headArgs.1 ≠ 3) : extGate env X = false := by
  unfold extGate
  generalize X.headArgs = p at h
  obtain ⟨H, as⟩ := p
  cases H <;> first | rfl | exact absurd rfl h

theorem extGate_const {X : Val} {N : Name} {us : List Level} {as : List Val}
    (h : X.headArgs = (.const N us, as)) :
    extGate env X =
      match env.find? N with
      | some (.recInfo _ mI _ _ _) => decide (as.length ≤ mI)
      | some (.ctorInfo _ cnP cnF _) => decide (as.length < cnP + cnF)
      | _ => false := by
  unfold extGate
  rw [h]
  rfl

/-- **`ext_gate` is L1's `extGate`.** -/
theorem extGate2_spec {s : State} (hI : Inv s) (hct : CtOK env s) {v : Nat} {X : Val}
    (hv : VR s v X) : extGate2 s v = extGate env X := by
  obtain ⟨eX, hh, -⟩ := headArgs2_spec hI hv
  obtain ⟨r, hr⟩ := get_of_lt hh.2
  have hkd := kind_abs hI.wf hr
  unfold extGate2
  rw [rowD_of hr]
  by_cases h3 : r.kind = 3
  · obtain ⟨c, ls, rfl⟩ := row_const_of_kind h3
    rw [absV_const hI.wf hr] at eX
    rw [extGate_const eX, List.length_map]
    dsimp only
    have hkind := hct.kind c
    cases hf : env.find? (s.atoms.name c) with
    | none => rw [hf] at hkind; simp [hkind, kindOf]
    | some ci =>
      rw [hf] at hkind
      cases ci with
      | recInfo cv mI rP isK rules =>
        obtain ⟨-, -, hmi, -⟩ := hct.recr c cv mI rP isK rules hf
        simp [hkind, kindOf, hmi]
      | ctorInfo cv np nf ind =>
        obtain ⟨hnp, hnf, -⟩ := hct.ctor c cv np nf ind hf
        simp [hkind, kindOf, hnp, hnf]
      | _ => simp [hkind, kindOf]
  · rw [extGate_of_head (by rw [eX, hkd]; exact h3)]
    cases r <;> first | rfl | exact absurd rfl h3

/-! ## `extMore` -/

/-- **The gate and `lam_rule`** (`cv_lazy`, after λ-η): if either side passes `ext_gate`, at a
type that reduces to a `∀` both sides are applied to one variable (`lam_rule`); without a type,
`conv_u`. -/
def extMore2 (ops : AtomOps) (k : Nat) (cv2 : Nat → Nat → Option Nat → K Bool)
    (cu2 : Nat → Nat → K Bool) (wh2 : Nat → K Nat) (ap2 : Nat → List Nat → K Nat) (a b : Nat)
    (A : Option Nat) : K Bool :=
  K.read (fun s => extGate2 s a || extGate2 s b) >>= fun g =>
    if g = true then
      match A with
      | some t =>
        wh2 t >>= fun w =>
          K.read (fun s => (rowD s w).kind) >>= fun kd =>
            if kd = 6 then extRule2 ops k cv2 wh2 ap2 a b t else pure false
      | none => cu2 a b
    else pure false

theorem extMoreS_eq {σ : Type} (rc : Expr → Frame → NM.M σ Unit) (cv : CvS σ)
    (cu : Val → Val → NM.M σ Bool) (wh : Val → NM.M σ Val) (ap : Val → List Val → NM.M σ Val)
    (a b : Val) (A : Option Val) :
    extMoreS rc env cv cu wh ap a b A =
      if extGate env a = true ∨ extGate env b = true then
        match A with
        | some T =>
          wh T >>= fun w => if kindV w = 6 then extRuleS rc cv wh ap a b T else pure false
        | none => cu a b
      else pure false := by
  unfold extMoreS
  by_cases h : extGate env a = true ∨ extGate env b = true
  · rw [if_pos h, if_pos h]
    cases A with
    | none => rfl
    | some T =>
      show (wh T >>= _) = _
      congr 1
      funext w
      cases w <;> rfl
  · rw [if_neg h, if_neg h]

/-- **The gate and `lam_rule` are L1's `extMoreS`.** -/
theorem sim_extMore {ops : AtomOps} (hops : ops.OK) (hk : ops.KeepsInj) {k n : Nat}
    {O : OracleS St} {cv2 : Nat → Nat → Option Nat → K Bool} {cvS : CvS St}
    (hcv : TCvSim env tr cv2 cvS) {cu2 : Nat → Nat → K Bool} {cuS : Val → Val → NM.M St Bool}
    (hcu : CvSim env tr cu2 cuS) {wh2 : Nat → K Nat}
    (hwh : RedSim env tr wh2 (whnfS (Policy.trace tr) O env n)) {ap2 : Nat → List Nat → K Nat}
    {apS : Val → List Val → NM.M St Val} (hap : ApSim env tr ap2 apS) :
    TCvSim env tr (extMore2 ops k cv2 cu2 wh2 ap2)
      (extMoreS (rcS (Policy.trace tr)) env cvS cuS (whnfS (Policy.trace tr) O env n) apS) := by
  intro a b A X Y T
  rw [extMoreS_eq]
  unfold extMore2
  refine Sim.readLT fun s0 hI0 ⟨ha, hb, hA⟩ hct _ => ?_
  rw [extGate2_spec hI0 hct ha, extGate2_spec hI0 hct hb]
  by_cases hg : extGate env X = true ∨ extGate env Y = true
  case neg =>
    rw [if_neg hg, if_neg (by simpa [Bool.or_eq_true] using hg)]
    exact Sim.pure fun _ _ _ => rfl
  rw [if_pos hg, if_pos (by simpa [Bool.or_eq_true] using hg)]
  cases A with
  | none =>
    obtain rfl : none = T := hA.2
    exact (hcu a b X Y).pre (by rintro s - rfl; exact ⟨ha, hb⟩)
  | some t =>
    obtain rfl : some (absV s0 t) = T := hA.2
    have ht : VR s0 t (absV s0 t) := ⟨hA.1 t rfl, rfl⟩
    dsimp only
    refine Sim.bindF ((hwh t _).pre (by rintro s - rfl; exact ht)) fun w W s1 hI1 hle1 hw => ?_
    refine Sim.readL fun s1' _ hs => ?_
    subst hs
    rw [VR.kind hI1 hw]
    by_cases h6 : (rowD s1' w).kind = 6
    · rw [if_pos h6, if_pos h6]
      exact (sim_extRule hops hk hcv hwh hap a b t X Y (absV s0 t)).pre (by
        rintro s - rfl
        exact ⟨ha.mono hI0.wf hle1, hb.mono hI0.wf hle1, ht.mono hI0.wf hle1⟩)
    · rw [if_neg h6, if_neg h6]
      exact Sim.pure fun _ _ _ => rfl

/-! ## The chain -/

/-- A verdict, then a second test only after `false`. -/
def orElse2 (r k : K Bool) : K Bool :=
  r >>= fun x =>
    match x with
    | true => pure true
    | false => k

theorem sim_orElse {pre : State → Prop} (hpre : Mono pre) {r2 k2 : K Bool}
    {rS kS : NM.M St Bool} (hr : Sim env tr pre r2 rS BR) (hk : Sim env tr pre k2 kS BR) :
    Sim env tr pre (orElse2 r2 k2) (orElseS rS kS) BR := by
  unfold orElse2 orElseS
  refine Sim.fix fun s0 hI0 hp => ?_
  refine Sim.bindF (hr.pre (by rintro s - rfl; exact hp)) fun x x' s1 hI1 hle1 hx => ?_
  subst hx
  cases x' with
  | true => exact Sim.pure fun _ _ _ => rfl
  | false => exact hk.pre (by rintro s - rfl; exact hpre s0 s hI0 hle1 hp)

/-- **The rules of `cv_lazy` after λ-η** (`14_cv.pk`): `ext_gate` with `lam_rule`, `seta_rule`
both ways, `unit_rule`. -/
def more2 (ext2 : Nat → Nat → Option Nat → K Bool) (seta2 : Nat → Nat → K Bool)
    (unit2 : Nat → Nat → Option Nat → K Bool) (a b : Nat) (A : Option Nat) : K Bool :=
  orElse2 (ext2 a b A) (orElse2 (seta2 a b) (orElse2 (seta2 b a) (unit2 a b A)))

/-- **The chain is L1's `moreStepS`**, for every `seta_rule` and `unit_rule` that simulate. -/
theorem sim_more {ext2 : Nat → Nat → Option Nat → K Bool} {extS : CvS St}
    (hext : TCvSim env tr ext2 extS) {seta2 : Nat → Nat → K Bool}
    {setaS : Val → Val → NM.M St Bool} (hseta : CvSim env tr seta2 setaS)
    {unit2 : Nat → Nat → Option Nat → K Bool} {unitS : CvS St}
    (hunit : TCvSim env tr unit2 unitS) (a b : Nat) (A : Option Nat) (X Y : Val)
    (T : Option Val) :
    Sim env tr (CP a b A X Y T) (more2 ext2 seta2 unit2 a b A)
      (orElseS (extS X Y T) (orElseS (setaS X Y) (orElseS (setaS Y X) (unitS X Y T)))) BR := by
  unfold more2
  refine sim_orElse CP.mono (hext a b A X Y T) ?_
  refine sim_orElse CP.mono ((hseta a b X Y).pre fun s _ h => ⟨h.1, h.2.1⟩) ?_
  exact sim_orElse CP.mono ((hseta b a Y X).pre fun s _ h => ⟨h.2.1, h.1⟩) (hunit a b A X Y T)

end

end NM.L2

#print axioms NM.L2.extGate2_spec
#print axioms NM.L2.sim_extMore
#print axioms NM.L2.sim_more
