import ConPanqueque.NM.L2.Prep
import ConPanqueque.NM.L2.Same
import ConPanqueque.NM.L2.LitList
import ConPanqueque.NM.L2.AppV
import ConPanqueque.NM.L2.ProjLit
import ConPanqueque.NM.L2.SpineTel

/-!
# NM/L2/CvArm: the rules of conversion assembled over the oracle of a level (U6)

`CvArms` (`L2/Conv`) was three parameters.  All three are flat text now:

* **Nothing of conversion is a parameter any more**: `seta_rule` is `seta2` of `L2/Seta`,
  `unit_rule` is `unitRule2` over `unitLike2` of `L2/UnitLike`, `same_closure` is `same2` of
  `L2/Same`, `one_sided` at a string literal is `str2` of `L2/LitList`.
* `lzArms`, `lzArms_ok`: the three fields of `LzArms` of one level: the chain after λ-η
  (`more2` over `extMore2`, `seta2` and `unitRule2`), `app_rule` (`appRuleP2` with `headTy2`
  over the inference knots of
  the level), the string arm.
* `cvArms`, **`cvArms_ok`**: `CvArms` of one level: `same` = `same2` over the full inference
  of the level and the oracle's `is_proof`, `lazy` = `lazyArm`,
  `convU` = `convUStep2` over the inference knots of the level; `CvArms.OK` from the services,
  the oracle of the level below, `Sub.OK` and `Arms.OK`.
* `subOf`, `armsOf`, `partsOf`, **`partsOf_ok`**: `Parts` of the flat machine, every part flat
  text; the hypothesis of the tower (`tower_ok`, `knot2_tower`, `conv_tower`) is discharged
  from the contracts of the services.
-/

namespace NM.L2
open ConLeche ConLeche.Rules

section
variable {env : Env} {tr : Nat → Option Snap}

section Build
variable (ops : AtomOps) (io : InstOps) (li : LitOps) (lo : LvlOps) (cmp : LvlCmp) (k : Nat)
  (Sb : Sub) (A : Arms) (o : Orc6)

/-- **The three rules inside one round of `cv_lazy`**, over the machine of one level: the
reductions `whnf2`/`applyAll2` over `steps`, the inference knots over the oracle `o`. -/
noncomputable def lzArms : LzArms where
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
  app := fun n cv2 pj2 =>
    appRuleP2 ops k (headOk2 cmp pj2)
      (headTy2 (inferP2 ops lo (leaf2 ops lo) (orc2 ops io li Sb k o.conv) A k n)
        (inferIO2 ops lo (leaf2 ops lo) (orc2 ops io li Sb k o.conv) A k n))
      cv2 (whnf2 ops (steps ops io li Sb k) n)
  str := str2 li

/-- **The rules of conversion of one level**: `same_closure`, one round of `cv_lazy`,
`conv_u`. -/
noncomputable def cvArms : CvArms where
  same := fun n cu2 =>
    same2 (dropP2 (inferP2 ops lo (leaf2 ops lo) (orc2 ops io li Sb k o.conv) A k n)) o.isProof
      cu2
  lazy := lazyArm ops (steps ops io li Sb k) li cmp k (lzArms ops io li lo cmp k Sb A o)
  fin := finArm ops (steps ops io li Sb k) k (lzArms ops io li lo cmp k Sb A o)
  app := (lzArms ops io li lo cmp k Sb A o).app
  proj := projArm ops (steps ops io li Sb k)
  convU := fun n cv2 cu2 =>
    convUStep2 ops k cv2 cu2
      (inferP2 ops lo (leaf2 ops lo) (orc2 ops io li Sb k o.conv) A k n)
      (check2 ops lo (leaf2 ops lo) (orc2 ops io li Sb k o.conv) A k n)

end Build

section BuildOK
variable {ops : AtomOps} {io : InstOps} {li : LitOps} {lo : LvlOps} {cmp : LvlCmp} {k : Nat}
  {Sb : Sub} {A : Arms} {o : Orc6} {O : OracleS St}

/-- L1's conversion answers a pair of one value before it reads the type. -/
theorem cvRefl_convTS {P : Policy} {O : OracleS St} (n : Nat) : CvRefl (convTS P O env n) := by
  intro X A
  cases n with
  | zero => rw [convTS, convTS]
  | succ n => rw [convTS, convTS, ite_eq_left rfl, ite_eq_left rfl]

theorem lzArms_ok (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hli : li.OK) (hlo : lo.OK)
    (hcmp : cmp.OK) (ho : o.OK env tr O) (hSb : Sb.OK env tr O) (hA : A.OK env tr O) :
    (lzArms ops io li lo cmp k Sb A o).OK env tr O := by
  have hO2 : (orc2 ops io li Sb k o.conv).OK env tr O := orc2_ok hops hk hio hli hSb k ho.conv
  have hlf := leaf2_ok (env := env) (tr := tr) hops hk hlo
  refine ⟨fun n cv2 cu2 hcv hcu => ?_, fun n cv2 pj2 hcv hpj => ?_,
    fun wcf s u l Y => sim_str hli wcf s u l Y⟩
  · obtain ⟨hap, -, hwh⟩ := knot_simF' (env := env) (tr := tr) (O := O) hops hk hio hli hSb k n
    intro a b T X Y TX
    have hkn := knot2_sim (env := env) (tr := tr) (k := k) hops hk hlo hlf hO2 hA n
    have hkio := (knotIO_sim (env := env) (tr := tr) (k := k) hops hk hlo hlf hO2 hA n).1
    exact sim_more (sim_extMore hops hk hcv hcu hwh.red hap) (sim_seta hcmp hcv hwh.red hkio)
      (sim_unitRule (sim_unitLike hops hk hio hcmp hwh.red hkn.1 64) hkn.1 hkn.2.2 hkio)
      a b T X Y TX
  · obtain ⟨-, -, hwh⟩ := knot_simF' (env := env) (tr := tr) (O := O) hops hk hio hli hSb k n
    exact sim_appRuleP hops hk hcv (cvRefl_convTS n) hwh.red (fun X st h => whnfS_fix (.inl h)) (sim_headOk hcmp hpj)
      (sim_headTy (knot2_sim hops hk hlo hlf hO2 hA n).1 (knotIO_sim hops hk hlo hlf hO2 hA n).1)

/-- **`CvArms.OK` of one level**: one round of `cv_lazy` and `conv_u` are flat text over the
knots of reduction and inference of the level. -/
theorem cvArms_ok (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hli : li.OK) (hlo : lo.OK)
    (hcmp : cmp.OK) (ho : o.OK env tr O) (hSb : Sb.OK env tr O) (hA : A.OK env tr O) :
    (cvArms ops io li lo cmp k Sb A o).OK env tr O := by
  have hO2 : (orc2 ops io li Sb k o.conv).OK env tr O := orc2_ok hops hk hio hli hSb k ho.conv
  have hlf := leaf2_ok (env := env) (tr := tr) hops hk hlo
  have hS := steps_ok (env := env) (tr := tr) hops hk hio hli hSb k
  have hL := lzArms_ok (env := env) (tr := tr) (cmp := cmp) (k := k) hops hk hio hli hlo hcmp ho hSb hA
  refine ⟨fun n cu2 hcu => ?_, lazyArm_ok hops hk hS hli hcmp hL k, finArm_ok hops hk hS hL k,
    fun n cv2 pj2 hcv hpj a b X Y => ?_, projArm_ok hops hk hS, fun n cv2 cu2 hcv hcu a b X Y => ?_⟩
  · exact sim_same (knot2_sim (env := env) (tr := tr) (k := k) hops hk hlo hlf hO2 hA n).1.dropP
      ho.isProof hcu
  · rw [appS]
    exact hL.app n cv2 pj2 hcv hpj a b X Y
  · rw [convUS]
    have hkn := knot2_sim (env := env) (tr := tr) (k := k) hops hk hlo hlf hO2 hA n
    exact sim_convUStep hops hk hcv hcu hkn.1 hkn.2.2 a b X Y

end BuildOK

/-! ## `major_is_proof` -/

/-- **`rules_never_zero`** (`12_red.pk:457-464`): the never-zero flag of the family of the
first rule's constructor.  (The test that `c` is a recursor is L1's; the program calls it with
a recursor only.) -/
def neverZero2 (s : State) (c : Nat) : Bool :=
  if (s.ct c).kind = 6 then
    match (s.ct c).rules with
    | [] => false
    | re :: _ =>
      if (s.ct re.ctor).kind = 5 then
        if (s.ct (s.ct re.ctor).induct).kind = 4 then (s.ct (s.ct re.ctor).induct).nz else false
      else false
  else false

theorem neverZero2_eq {s : State} (h : CtOK env s) (c : Nat) :
    neverZero2 s c = recNeverZero env (s.atoms.name c) := by
  unfold neverZero2 recNeverZero
  by_cases hk : (s.ct c).kind = 6
  · rw [ite_eq_left hk]
    obtain ⟨cv, mI, rP, isK, rules, hf⟩ := kindOf_eq_six.mp ((h.kind c).symm.trans hk)
    have hr := (h.recr c cv mI rP isK rules hf).2.2.2.2.2
    rw [hf]
    dsimp only
    cases hrl : (s.ct c).rules with
    | nil =>
      rw [hrl] at hr
      cases rules with
      | nil => rfl
      | cons _ _ => exact hr.elim
    | cons re l =>
      rw [hrl] at hr
      cases rules with
      | nil => exact hr.elim
      | cons rl l' =>
        obtain ⟨⟨hn, -⟩, -⟩ := hr
        dsimp only [rulesNeverZero]
        by_cases h5 : (s.ct re.ctor).kind = 5
        · rw [ite_eq_left h5]
          obtain ⟨cv', np, nf, T, hfc⟩ := kindOf_eq_five.mp ((h.kind re.ctor).symm.trans h5)
          have hT := h.induct re.ctor cv' np nf T hfc
          rw [← hn, hfc]
          dsimp only [ctorFamily]
          by_cases h4 : (s.ct (s.ct re.ctor).induct).kind = 4
          · rw [ite_eq_left h4]
            obtain ⟨cvT, caps, hfi⟩ := kindOf_eq_four.mp ((h.kind _).symm.trans h4)
            rw [← hT, hfi]
            exact h.nz _ cvT caps hfi
          · rw [ite_eq_right h4]
            have h4' : kindOf (env.find? T) ≠ 4 := by rw [← hT, ← h.kind]; exact h4
            cases hfT : env.find? T with
            | none => rfl
            | some ci =>
              cases ci <;> first | rfl | exact absurd (by rw [hfT]; rfl) h4'
        · rw [ite_eq_right h5]
          have h5' : kindOf (env.find? rl.ctor) ≠ 5 := by rw [← hn, ← h.kind]; exact h5
          cases hfc : env.find? rl.ctor with
          | none => rfl
          | some ci =>
            cases ci <;> first | rfl | exact absurd (by rw [hfc]; rfl) h5'
  · rw [ite_eq_right hk]
    have h6 : kindOf (env.find? (s.atoms.name c)) ≠ 6 := by rw [← h.kind]; exact hk
    cases hf : env.find? (s.atoms.name c) with
    | none => rfl
    | some ci => cases ci <;> first | rfl | exact absurd (by rw [hf]; rfl) h6

/-- **`major_is_proof`** (`12_red.pk:465-472`; the two `fast_class` answers are inside
`is_proof`, as in L1). -/
def majorIsProof2 (isp2 : Nat → K Bool) (c v : Nat) : K Bool :=
  K.read (fun s => neverZero2 s c) >>= fun nz => if nz then pure false else isp2 v

theorem sim_majorIsProof {isp2 : Nat → K Bool} {P : Policy} {O : OracleS St} {n : Nat}
    (hisp : PrfSim env tr isp2 (isProofS P O env n)) (c v : Nat) (N : Name) (X : Val) :
    Sim env tr (fun s => s.atoms.name c = N ∧ VR s v X) (majorIsProof2 isp2 c v)
      (majorIsProofS P O env n N X) BR := by
  unfold majorIsProof2 majorIsProofS
  refine Sim.readLT fun s0 hI0 ⟨hN, hv⟩ hct _ => ?_
  rw [neverZero2_eq hct, hN]
  cases recNeverZero env N with
  | true => exact Sim.pure fun _ _ _ => rfl
  | false => exact (hisp v X).pre fun s _ hs => hs ▸ hv

/-! ## `Parts` with the assembled rules -/

/-- **The steps of `L2/Core` that are not defined there**, over the oracle: ι (`iota2` over
`prepareMajor2` and `certs2`, `L2/Iota`, `L2/Prep`) and the projection of a literal
(`projLit2`).  Nothing of the flat machine is a parameter any more. -/
def subOf (ops : AtomOps) (io : InstOps) (li : LitOps) (cmp : LvlCmp) (k : Nat) (o : Orc6) :
    Sub :=
  ⟨fun wc2 wh2 => iota2 ops io k o (prepareMajor2 li o wc2 wh2) (certs2 ops io cmp k o wc2),
    projLit2 li⟩

theorem subOf_ok {ops : AtomOps} {io : InstOps} {li : LitOps} {cmp : LvlCmp} {k : Nat}
    (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hli : li.OK) (hcmp : cmp.OK) (o : Orc6)
    (O : OracleS St) (ho : o.OK env tr O) : (subOf ops io li cmp k o).OK env tr O where
  iota := fun _ _ _ _ hwc hwh =>
    sim_iota hops hk hio ho (sim_prep hli ho hwc hwh) (sim_certs hops hk hio hcmp ho hwc)
  projLit := sim_projLit hli

/-- **The arms of the walks**: `infer_proj` on nodes with its guard (`guard2`) and
`infer_val_io` (`ioVal2`) are flat text. -/
noncomputable def armsOf (ops : AtomOps) (io : InstOps) (li : LitOps) (lo : LvlOps) (cmp : LvlCmp) (k : Nat)
    (o : Orc6) : Arms where
  valP := fun infp2 infn2 chk2 infio2 m =>
    valP2 ops io lo cmp k
      (appV2 ops k (whnf2 ops (steps ops io li (subOf ops io li cmp k o) k) m) infp2 infn2 chk2)
      (whnf2 ops (steps ops io li (subOf ops io li cmp k o) k) m) infp2 infio2
  ioVal := fun infio2 m =>
    ioVal2 ops io lo cmp k (whnfCore2 ops (steps ops io li (subOf ops io li cmp k o) k) m true)
      (whnf2 ops (steps ops io li (subOf ops io li cmp k o) k) m) infio2
  proj := fun infn2 infv2 m =>
    projN2 ops io k
      (guard2 ops io cmp k (whnf2 ops (steps ops io li (subOf ops io li cmp k o) k) m) infv2)
      (whnf2 ops (steps ops io li (subOf ops io li cmp k o) k) m) infn2
  ioProj := fun infn2 infv2 m =>
    ioProj2 ops io k
      (guard2 ops io cmp k (whnf2 ops (steps ops io li (subOf ops io li cmp k o) k) m) infv2)
      (whnf2 ops (steps ops io li (subOf ops io li cmp k o) k) m) infn2

theorem armsOf_ok {ops : AtomOps} {io : InstOps} {li : LitOps} {lo : LvlOps} {cmp : LvlCmp}
    {k : Nat} (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hli : li.OK)
    (hlo : lo.OK) (hcmp : cmp.OK) (o : Orc6) (O : OracleS St)
    (_ho : o.OK env tr O) (hSb : (subOf ops io li cmp k o).OK env tr O) :
    (armsOf ops io li lo cmp k o).OK env tr O where
  valP := fun m _infp2 _infpS _infn2 _infnS _chk2 _chkS _infio2 _infioS hp hn hc hv v X _ =>
    have hkn := knot_simF' (env := env) (tr := tr) (O := O) hops hk hio hli hSb k m
    sim_valP hops hk hio hlo hcmp hkn.2.2.red hp hv
      (fun v X h7 => sim_appV hops hk hkn.2.2.red hp hn hc v X h7) v X
  ioVal := fun m _infio2 _infioS hinf v X _ =>
    have hkn := knot_simF' (env := env) (tr := tr) (O := O) hops hk hio hli hSb k m
    sim_ioVal hops hk hio hlo hcmp (hkn.2.1 true).red hkn.2.2.red hinf v X
  proj := fun m _infn2 _infnS _infv2 infvS chkS hn hv n f sn i x fr hcv =>
    have hwh := (knot_simF' (env := env) (tr := tr) (O := O) hops hk hio hli hSb k m).2.2.red
    sim_projN hops hk hio hwh (sim_guard hops hk hio hcmp hwh hv) hn _ chkS infvS rfl n f sn i x
      fr hcv
  ioProj := fun m _infn2 _infnS _infv2 infvS hn hv n f sn i x fr hcv =>
    have hwh := (knot_simF' (env := env) (tr := tr) (O := O) hops hk hio hli hSb k m).2.2.red
    sim_ioProj hops hk hio hwh (sim_guard hops hk hio hcmp hwh hv) hn _ infvS rfl n f sn i x fr
      hcv

/-- **`is_proof` of one level**: `isProof2` over the reductions and the inference knots of the
level. -/
noncomputable def isProofOf (ops : AtomOps) (io : InstOps) (li : LitOps) (lo : LvlOps) (cmp : LvlCmp) (k : Nat)
    (o : Orc6) (n : Nat) : Nat → K Bool :=
  isProof2 (fastRd ops io cmp) cmp (whnfCore2 ops (steps ops io li (subOf ops io li cmp k o) k) n true)
    (whnf2 ops (steps ops io li (subOf ops io li cmp k o) k) n)
    (inferP2 ops lo (leaf2 ops lo) (orc2 ops io li (subOf ops io li cmp k o) k o.conv) (armsOf ops io li lo cmp k o) k n)
    (inferIO2 ops lo (leaf2 ops lo) (orc2 ops io li (subOf ops io li cmp k o) k o.conv) (armsOf ops io li lo cmp k o) k n)

theorem isProofOf_ok {ops : AtomOps} {io : InstOps} {li : LitOps} {lo : LvlOps} {cmp : LvlCmp}
    {k : Nat} (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hli : li.OK)
    (hlo : lo.OK) (hcmp : cmp.OK) {o : Orc6}
    {O : OracleS St} (ho : o.OK env tr O) (hSb : (subOf ops io li cmp k o).OK env tr O)
    (hA : (armsOf ops io li lo cmp k o).OK env tr O) (n : Nat) :
    PrfSim env tr (isProofOf ops io li lo cmp k o n) (isProofS (Policy.trace tr) O env n) := by
  have hO2 : (orc2 ops io li (subOf ops io li cmp k o) k o.conv).OK env tr O :=
    orc2_ok hops hk hio hli hSb k ho.conv
  have hlf := leaf2_ok (env := env) (tr := tr) hops hk hlo
  obtain ⟨-, hwc, hwh⟩ := knot_simF' (env := env) (tr := tr) (O := O) hops hk hio hli hSb k n
  exact sim_isProof (fastRd_sim hops hk hio hcmp) hcmp rfl (hwc true).red hwh.red
    (knot2_sim (env := env) (tr := tr) (k := k) hops hk hlo hlf hO2 hA n).1
    (knotIO_sim (env := env) (tr := tr) (k := k) hops hk hlo hlf hO2 hA n).1

/-- `Parts` of the flat machine: the rules of conversion are `cvArms`. -/
noncomputable def partsOf (ops : AtomOps) (io : InstOps) (li : LitOps) (lo : LvlOps) (cmp : LvlCmp)
    (k : Nat) : Parts where
  sub := subOf ops io li cmp k
  arms := armsOf ops io li lo cmp k
  cva := fun o => cvArms ops io li lo cmp k (subOf ops io li cmp k o) (armsOf ops io li lo cmp k o) o
  isProof := isProofOf ops io li lo cmp k
  case3 := fun o n => case3_2 ops io cmp k (whnf2 ops (steps ops io li (subOf ops io li cmp k o) k) n)
  majorIsProof := fun o n => majorIsProof2 (isProofOf ops io li lo cmp k o n)

/-- **`Parts.OK` from the services.** -/
theorem partsOf_ok {ops : AtomOps} {io : InstOps} {li : LitOps} {lo : LvlOps} {cmp : LvlCmp}
    {k : Nat} (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hli : li.OK)
    (hlo : lo.OK) (hcmp : cmp.OK) :
    (partsOf ops io li lo cmp k).OK env tr where
  sub := subOf_ok hops hk hio hli hcmp
  arms := armsOf_ok hops hk hio hli hlo hcmp
  cva := fun _o _O ho hSb hA =>
    cvArms_ok hops hk hio hli hlo hcmp ho hSb hA
  isProof := fun _o _O ho hSb hA n => isProofOf_ok hops hk hio hli hlo hcmp ho hSb hA n
  case3 := fun _o O _ho hSb n isK c ls N us =>
    sim_case3 hops hk hio hcmp
      (knot_simF' (env := env) (tr := tr) (O := O) hops hk hio hli hSb k n).2.2.red isK c ls N us
  majorIsProof := fun _o _O ho hSb hA n =>
    sim_majorIsProof (isProofOf_ok hops hk hio hli hlo hcmp ho hSb hA n)

end

end NM.L2

#print axioms NM.L2.cvArms_ok
#print axioms NM.L2.partsOf_ok
