import ConPanqueque.NM.L2.UnitLike

/-!
# NM/L2/CvArm: the rules of conversion assembled over the oracle of a level (U6)

`CvArms` (`L2/Conv`) was three parameters.  Two of them are flat text now:

* `CvRest`, `CvRest.OK`: **what of conversion is still a parameter**: `same_closure`
  (`sameCS`) and `one_sided` at a string literal. (`seta_rule` is `seta2` of `L2/Seta`,
  `unit_rule` is `unitRule2` over `unitLike2` of `L2/UnitLike`.)
* `lzArms`, `lzArms_ok`: the three fields of `LzArms` of one level: the chain after λ-η
  (`more2` over `extMore2`, `seta2` and `unitRule2`), `app_rule` (`appRule2` with `headTy2`
  over the inference knots of
  the level), the string arm.
* `cvArms`, **`cvArms_ok`**: `CvArms` of one level: `same` (parameter), `lazy` = `lazyArm`,
  `convU` = `convUStep2` over the inference knots of the level; `CvArms.OK` from the services,
  the oracle of the level below, `Sub.OK`, `Arms.OK` and `CvRest.OK`.
* `Rest`, `Rest.OK`, `partsOf`, **`partsOf_ok`**: `Parts` with `cva` built this way; the
  hypothesis of the tower (`tower_ok`, `knot2_tower`, `conv_tower`) becomes `Rest.OK`.
-/

namespace NM.L2
open ConLeche ConLeche.Rules

section
variable {env : Env} {tr : Nat → Option Snap}

/-- **The rules of conversion that are not yet flat text**, each at the fuel of its callees. -/
structure CvRest where
  /-- `same_closure` (`14_cv.pk`): closure congruence and the congruence at the recorded
  origins, under the in-progress guard. -/
  same : Nat → (Nat → Nat → K Bool) → Nat → Nat → K Bool
  /-- `one_sided` at a string literal (`str_lit_of_list`). -/
  str : Nat → Nat → K (Option Nat)

/-- Their statements, against the L1 text at the same fuel. -/
structure CvRest.OK (R : CvRest) (env : Env) (tr : Nat → Option Snap) (O : OracleS St) :
    Prop where
  same : ∀ n cu2, CvSim env tr cu2 (convUS (Policy.trace tr) O env n) →
    CvSim env tr (R.same n cu2)
      (sameCS (inferS (Policy.trace tr) O env n) O.isProof (convUS (Policy.trace tr) O env n))
  str : ∀ (wcf : Val → NM.M St Val) s u l Y,
    Sim env tr (fun st => VR st s (.lit (.strVal l)) ∧ VR st u Y) (R.str s u)
      (oneSidedS env wcf (.lit (.strVal l)) Y) OptR

section Build
variable (ops : AtomOps) (io : InstOps) (li : LitOps) (lo : LvlOps) (cmp : LvlCmp) (k : Nat)
  (Sb : Sub) (A : Arms) (o : Orc6) (R : CvRest)

/-- **The three rules inside one round of `cv_lazy`**, over the machine of one level: the
reductions `whnf2`/`applyAll2` over `steps`, the inference knots over the oracle `o`. -/
def lzArms : LzArms where
  more := fun n cv2 cu2 =>
    more2
      (extMore2 ops k cv2 cu2 (whnf2 ops (steps ops io li Sb k) n)
        (applyAll2 ops (steps ops io li Sb k) n))
      (seta2 cmp cv2 (whnf2 ops (steps ops io li Sb k) n)
        (inferIO2 ops lo (leaf2 ops lo) (orc2 ops io li Sb k o.conv) A k n))
      (unitRule2
        (unitLike2 io ops cmp k (whnf2 ops (steps ops io li Sb k) n)
          (inferP2 ops lo (leaf2 ops lo) (orc2 ops io li Sb k o.conv) A k n) 64)
        (inferP2 ops lo (leaf2 ops lo) (orc2 ops io li Sb k o.conv) A k n)
        (check2 ops lo (leaf2 ops lo) (orc2 ops io li Sb k o.conv) A k n)
        (inferIO2 ops lo (leaf2 ops lo) (orc2 ops io li Sb k o.conv) A k n))
  app := fun n cv2 =>
    appRule2 ops k (headOk2 cmp cv2)
      (headTy2 (inferP2 ops lo (leaf2 ops lo) (orc2 ops io li Sb k o.conv) A k n)
        (inferIO2 ops lo (leaf2 ops lo) (orc2 ops io li Sb k o.conv) A k n))
      cv2 (whnf2 ops (steps ops io li Sb k) n)
  str := R.str

/-- **The rules of conversion of one level**: `same_closure` (parameter), one round of
`cv_lazy`, `conv_u`. -/
def cvArms : CvArms where
  same := R.same
  lazy := lazyArm ops (steps ops io li Sb k) li cmp k (lzArms ops io li lo cmp k Sb A o R)
  convU := fun n cv2 cu2 =>
    convUStep2 ops k cv2 cu2
      (inferP2 ops lo (leaf2 ops lo) (orc2 ops io li Sb k o.conv) A k n)
      (check2 ops lo (leaf2 ops lo) (orc2 ops io li Sb k o.conv) A k n)

end Build

section BuildOK
variable {ops : AtomOps} {io : InstOps} {li : LitOps} {lo : LvlOps} {cmp : LvlCmp} {k : Nat}
  {Sb : Sub} {A : Arms} {o : Orc6} {R : CvRest} {O : OracleS St}

theorem lzArms_ok (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hli : li.OK) (hlo : lo.OK)
    (hcmp : cmp.OK) (ho : o.OK env tr O) (hSb : Sb.OK env tr O) (hA : A.OK env tr O)
    (hR : R.OK env tr O) : (lzArms ops io li lo cmp k Sb A o R).OK env tr O := by
  have hO2 : (orc2 ops io li Sb k o.conv).OK env tr O := orc2_ok hops hk hio hli hSb k ho.conv
  have hlf := leaf2_ok (env := env) (tr := tr) hops hk hlo
  refine ⟨fun n cv2 cu2 hcv hcu => ?_, fun n cv2 hcv => ?_, hR.str⟩
  · obtain ⟨hap, -, hwh⟩ := knot_simF' (env := env) (tr := tr) (O := O) hops hk hio hli hSb k n
    intro a b T X Y TX
    have hkn := knot2_sim (env := env) (tr := tr) (k := k) hops hk hlo hlf hO2 hA n
    have hkio := (knotIO_sim (env := env) (tr := tr) (k := k) hops hk hlo hlf hO2 hA n).1
    exact sim_more (sim_extMore hops hk hcv hcu hwh.red hap) (sim_seta hcmp hcv hwh.red hkio)
      (sim_unitRule (sim_unitLike hops hk hio hcmp hwh.red hkn.1 64) hkn.1 hkn.2.2 hkio)
      a b T X Y TX
  · obtain ⟨-, -, hwh⟩ := knot_simF' (env := env) (tr := tr) (O := O) hops hk hio hli hSb k n
    exact sim_appRule hops hk hcv hwh.red (sim_headOk hcmp hcv)
      (sim_headTy (knot2_sim hops hk hlo hlf hO2 hA n).1 (knotIO_sim hops hk hlo hlf hO2 hA n).1)

/-- **`CvArms.OK` of one level**: one round of `cv_lazy` and `conv_u` are flat text over the
knots of reduction and inference of the level; what is left is `CvRest.OK`. -/
theorem cvArms_ok (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hli : li.OK) (hlo : lo.OK)
    (hcmp : cmp.OK) (ho : o.OK env tr O) (hSb : Sb.OK env tr O) (hA : A.OK env tr O)
    (hR : R.OK env tr O) : (cvArms ops io li lo cmp k Sb A o R).OK env tr O := by
  have hO2 : (orc2 ops io li Sb k o.conv).OK env tr O := orc2_ok hops hk hio hli hSb k ho.conv
  have hlf := leaf2_ok (env := env) (tr := tr) hops hk hlo
  refine ⟨hR.same, fun n cv2 lz2 cu2 hcv hlz hcu => ?_, fun n cv2 cu2 hcv hcu a b X Y => ?_⟩
  · exact lazyArm_ok hops hk (steps_ok hops hk hio hli hSb k) hli hcmp
      (lzArms_ok hops hk hio hli hlo hcmp ho hSb hA hR) k n cv2 lz2 cu2 hcv hlz hcu
  · rw [convUS]
    have hkn := knot2_sim (env := env) (tr := tr) (k := k) hops hk hlo hlf hO2 hA n
    exact sim_convUStep hops hk hcv hcu hkn.1 hkn.2.2 a b X Y

end BuildOK

/-! ## `Parts` with the assembled rules -/

/-- **Everything of the flat machine that is still a parameter** (after `cv_lazy`, `app_rule`,
`conv_u`, `ext_gate`): as `Parts`, with `CvRest` in place of `CvArms`. -/
structure Rest where
  sub : Orc6 → Sub
  arms : Orc6 → Arms
  cvr : Orc6 → CvRest
  isProof : Orc6 → Nat → Nat → K Bool
  case3 : Orc6 → Nat → Bool → Nat → Nat → K Bool
  majorIsProof : Orc6 → Nat → Nat → Nat → K Bool

/-- **The statements of the parameters.** -/
structure Rest.OK (P : Rest) (env : Env) (tr : Nat → Option Snap) : Prop where
  sub : ∀ o O, o.OK env tr O → (P.sub o).OK env tr O
  arms : ∀ o O, o.OK env tr O → (P.sub o).OK env tr O → (P.arms o).OK env tr O
  cvr : ∀ o O, o.OK env tr O → (P.sub o).OK env tr O → (P.arms o).OK env tr O →
    (P.cvr o).OK env tr O
  isProof : ∀ o O, o.OK env tr O → (P.sub o).OK env tr O → (P.arms o).OK env tr O → ∀ n,
    PrfSim env tr (P.isProof o n) (isProofS (Policy.trace tr) O env n)
  case3 : ∀ o O, o.OK env tr O → (P.sub o).OK env tr O → ∀ n isK c ls N us,
    Sim env tr (fun s => s.atoms.name c = N ∧ ls < s.atoms.nls ∧ s.atoms.lvls ls = us)
      (P.case3 o n isK c ls) (case3S env (whnfS (Policy.trace tr) O env n) isK N us) BR
  majorIsProof : ∀ o O, o.OK env tr O → (P.sub o).OK env tr O → (P.arms o).OK env tr O →
    ∀ n c v N X, Sim env tr (fun s => s.atoms.name c = N ∧ VR s v X)
      (P.majorIsProof o n c v) (majorIsProofS (Policy.trace tr) O env n N X) BR

/-- `Parts` of the flat machine: the rules of conversion are `cvArms`. -/
def partsOf (ops : AtomOps) (io : InstOps) (li : LitOps) (lo : LvlOps) (cmp : LvlCmp) (k : Nat)
    (P : Rest) : Parts where
  sub := P.sub
  arms := P.arms
  cva := fun o => cvArms ops io li lo cmp k (P.sub o) (P.arms o) o (P.cvr o)
  isProof := P.isProof
  case3 := P.case3
  majorIsProof := P.majorIsProof

/-- **`Parts.OK` from `Rest.OK`** and the services. -/
theorem partsOf_ok {ops : AtomOps} {io : InstOps} {li : LitOps} {lo : LvlOps} {cmp : LvlCmp}
    {k : Nat} {P : Rest} (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hli : li.OK)
    (hlo : lo.OK) (hcmp : cmp.OK) (hP : P.OK env tr) :
    (partsOf ops io li lo cmp k P).OK env tr where
  sub := hP.sub
  arms := hP.arms
  cva := fun o O ho hSb hA =>
    cvArms_ok hops hk hio hli hlo hcmp ho hSb hA (hP.cvr o O ho hSb hA)
  isProof := hP.isProof
  case3 := hP.case3
  majorIsProof := hP.majorIsProof

end

end NM.L2

#print axioms NM.L2.cvArms_ok
#print axioms NM.L2.partsOf_ok
