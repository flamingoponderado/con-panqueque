import ConPanqueque.Lift.Trial.Mono

/-!
# Trial: more fuel changes no answer, the reductions of the model
-/

namespace ConPanqueque.Lift.Mono
open ConLeche NM.L2

/-- An oracle that answers at least as often. -/
structure OrcUp (o o' : Orc6) : Prop where
  conv : ∀ a b, o.conv a b ≼ o'.conv a b
  check : ∀ a w pd pf, o.check a w pd pf ≼ o'.check a w pd pf
  inferIO : ∀ v, o.inferIO v ≼ o'.inferIO v
  isProof : ∀ v, o.isProof v ≼ o'.isProof v
  case3 : ∀ q c ls, o.case3 q c ls ≼ o'.case3 q c ls
  majorIsProof : ∀ c v, o.majorIsProof c v ≼ o'.majorIsProof c v

structure SubUp (S S' : Sub) : Prop where
  iota : ∀ {wc wc' wh wh' : Nat → K Nat}, (∀ v, wc v ≼ wc' v) → (∀ v, wh v ≼ wh' v) → ∀ c ls as, S.iota wc wh c ls as ≼ S'.iota wc' wh' c ls as
  projLit : ∀ sn i c, S.projLit sn i c ≼ S'.projLit sn i c

theorem evalHA_step (ops : AtomOps) (wr : Bool) : ∀ k n f s, evalHA ops wr k n f s ≼ evalHA ops wr (k + 1) n f s := by
  intro k
  induction k with
  | zero => intro n f s; rw [evalHA]; exact .inl rfl
  | succ k ih => intro n f s; rw [evalHA, evalHA]; dsimp only; up [ih]

theorem evalHA_up (ops : AtomOps) (wr : Bool) {k k' : Nat} (hk : k ≤ k') (n f : Nat) (s : State) : evalHA ops wr k n f s ≼ evalHA ops wr k' n f s :=
  of_step (f := fun k => evalHA ops wr k n f s) (fun k => evalHA_step ops wr k n f s) hk
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply evalHA_up)

theorem domM_up (ops : AtomOps) {k k' : Nat} (hk : k ≤ k') (w : T2) (pd f : Nat) (s : State) : domM ops k w pd f s ≼ domM ops k' w pd f s := by
  unfold domM
  split
  · exact Up.refl _
  · rcases eval_le ops false hk pd f s with q | q
    · rw [q]; exact .inl rfl
    · rw [q]; exact Up.refl _
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply domM_up)

theorem ensureSort2_up {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) (t : Nat) :
    ensureSort2 wh2 t  ≼ ensureSort2 wh2' t  := by
  unfold ensureSort2; up [hwh2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply ensureSort2_up)

theorem ensurePi2_up {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) (t : Nat) :
    ensurePi2 wh2 t  ≼ ensurePi2 wh2' t  := by
  unfold ensurePi2; up [hwh2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply ensurePi2_up)

theorem zeta2_up (ops : AtomOps) {k k' : Nat} (hk : k ≤ k') (v : Nat) :
    ∀ s, zeta2 ops k v s ≼ zeta2 ops k' v s := by
  intro s
  unfold zeta2; up
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply zeta2_up)

theorem delta2_up (ops : AtomOps) (io : InstOps) {k k' : Nat} (hk : k ≤ k') (v : Nat) :
    delta2 ops io k v  ≼ delta2 ops io k' v  := by
  unfold delta2; up
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply delta2_up)

theorem piCod2_up (ops : AtomOps) {k k' : Nat} (hk : k ≤ k') (pb : Nat) (pf : Nat) (x : Nat) :
    piCod2 ops k pb pf x  ≼ piCod2 ops k' pb pf x  := by
  unfold piCod2; up
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply piCod2_up)

theorem proj2_up {Sb Sb' : Sub} (hSb : SubUp Sb Sb') (sn : Nat) (i : Nat) (c : Nat) :
    proj2 Sb sn i c  ≼ proj2 Sb' sn i c  := by
  unfold proj2; up [hSb.iota, hSb.projLit]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply proj2_up)

theorem natRed2_up (lo : LitOps) {wh wh' : Nat → K Nat} (hwh : ∀ x0, wh x0 ≼ wh' x0) (v : Nat) :
    natRed2 lo wh v  ≼ natRed2 lo wh' v  := by
  unfold natRed2; up [hwh]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply natRed2_up)

theorem byteRed2_up (lo : LitOps) {wh wh' : Nat → K Nat} (hwh : ∀ x0, wh x0 ≼ wh' x0) (v : Nat) :
    byteRed2 lo wh v  ≼ byteRed2 lo wh' v  := by
  unfold byteRed2; up [hwh]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply byteRed2_up)

theorem lit2_up (lo : LitOps) {wh wh' : Nat → K Nat} (hwh : ∀ x0, wh x0 ≼ wh' x0) (v : Nat) :
    lit2 lo wh v  ≼ lit2 lo wh' v  := by
  unfold lit2; up [hwh]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply lit2_up)

theorem convAll2_up {cv cv' : Nat → Nat → K Bool} (hcv : ∀ x0 x1, cv x0 x1 ≼ cv' x0 x1) :
    ∀ y0 y1, convAll2 cv y0 y1 ≼ convAll2 cv' y0 y1 := by
  intro y0 y1
  induction y1 generalizing y0 with
  | nil => cases y0 <;> (simp only [convAll2]; up [hcv])
  | cons a l ih => cases y0 <;> (simp only [convAll2]; up [hcv, ih])
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply convAll2_up)

theorem pinsConv2_up (ops : AtomOps) {k k' : Nat} (hk : k ≤ k') {cv cv' : Nat → Nat → K Bool} (hcv : ∀ x0 x1, cv x0 x1 ≼ cv' x0 x1) (i : Nat) (as : List Nat) :
    ∀ y0 y1, pinsConv2 ops k cv i as y0 y1 ≼ pinsConv2 ops k' cv' i as y0 y1 := by
  intro y0 y1
  induction y0 generalizing y1 with
  | nil => cases y1 <;> (simp only [pinsConv2]; up [hcv])
  | cons a l ih => cases y1 <;> (simp only [pinsConv2]; up [hcv, ih])
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply pinsConv2_up)

theorem certWalk2_up (ops : AtomOps) {k k' : Nat} (hk : k ≤ k') {chk chk' : Nat → Nat → Nat → Nat → K Bool} (hchk : ∀ x0 x1 x2 x3, chk x0 x1 x2 x3 ≼ chk' x0 x1 x2 x3) :
    ∀ y0 y1, certWalk2 ops k chk y0 y1 ≼ certWalk2 ops k' chk' y0 y1 := by
  intro y0 y1
  induction y1 generalizing y0 with
  | nil => (simp only [certWalk2]; up [hchk])
  | cons a l ih => (simp only [certWalk2]; up [hchk, ih])
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply certWalk2_up)

theorem certsEnd2_up {o o' : Orc6} (ho : OrcUp o o') {wc2 wc2' : Nat → K Nat} (hwc2 : ∀ x0, wc2 x0 ≼ wc2' x0) (mi : Nat) (rp : Nat) (cnp : Nat) (args : List Nat) (res : Nat) :
    certsEnd2 o wc2 mi rp cnp args res  ≼ certsEnd2 o' wc2' mi rp cnp args res  := by
  unfold certsEnd2; up [ho.conv, ho.check, ho.inferIO, ho.isProof, ho.case3, ho.majorIsProof, hwc2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply certsEnd2_up)

theorem certsRest2_up (ops : AtomOps) (io : InstOps) {k k' : Nat} (hk : k ≤ k') {o o' : Orc6} (ho : OrcUp o o') {wc2 wc2' : Nat → K Nat} (hwc2 : ∀ x0, wc2 x0 ≼ wc2' x0) (cj : Nat) (lsj : Nat) (mi : Nat) (rp : Nat) (cnp : Nat) (args : List Nat) (margs : List Nat) (r : Bool) :
    certsRest2 ops io k o wc2 cj lsj mi rp cnp args margs r  ≼ certsRest2 ops io k' o' wc2' cj lsj mi rp cnp args margs r  := by
  unfold certsRest2; up [ho.conv, ho.check, ho.inferIO, ho.isProof, ho.case3, ho.majorIsProof, hwc2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply certsRest2_up)

theorem certs2_up (ops : AtomOps) (io : InstOps) (cmp : LvlCmp) {k k' : Nat} (hk : k ≤ k') {o o' : Orc6} (ho : OrcUp o o') {wc2 wc2' : Nat → K Nat} (hwc2 : ∀ x0, wc2 x0 ≼ wc2' x0) (re : RuleEnt) (c : Nat) (cj : Nat) (i : Nat) (lsj : Nat) (cmpl : Nat) (args : List Nat) (margs : List Nat) :
    certs2 ops io cmp k o wc2 re c cj i lsj cmpl args margs  ≼ certs2 ops io cmp k' o' wc2' re c cj i lsj cmpl args margs  := by
  unfold certs2; up [ho.conv, ho.check, ho.inferIO, ho.isProof, ho.case3, ho.majorIsProof, hwc2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply certs2_up)

theorem iota2_up (ops : AtomOps) (io : InstOps) {k k' : Nat} (hk : k ≤ k') {o o' : Orc6} (ho : OrcUp o o') {prep2 prep2' : Nat → Nat → K Nat} (hprep2 : ∀ x0 x1, prep2 x0 x1 ≼ prep2' x0 x1) {certs2 certs2' : RuleEnt → Nat → Nat → Nat → Nat → Nat → List Nat → List Nat → K Bool} (hcerts2 : ∀ x0 x1 x2 x3 x4 x5 x6 x7, certs2 x0 x1 x2 x3 x4 x5 x6 x7 ≼ certs2' x0 x1 x2 x3 x4 x5 x6 x7) (c : Nat) (ls : Nat) (args : List Nat) :
    iota2 ops io k o prep2 certs2 c ls args  ≼ iota2 ops io k' o' prep2' certs2' c ls args  := by
  unfold iota2; up [ho.conv, ho.check, ho.inferIO, ho.isProof, ho.case3, ho.majorIsProof, hprep2, hcerts2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply iota2_up)

theorem rescueK2_up {o o' : Orc6} (ho : OrcUp o o') {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) (major : Nat) (ctor : Nat) (t : Nat) :
    rescueK2 o wh2 major ctor t  ≼ rescueK2 o' wh2' major ctor t  := by
  unfold rescueK2; up [ho.conv, ho.check, ho.inferIO, ho.isProof, ho.case3, ho.majorIsProof, hwh2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply rescueK2_up)

theorem rescueEta2_up {o o' : Orc6} (ho : OrcUp o o') {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) (major : Nat) (ctor : Nat) (t : Nat) :
    rescueEta2 o wh2 major ctor t  ≼ rescueEta2 o' wh2' major ctor t  := by
  unfold rescueEta2; up [ho.conv, ho.check, ho.inferIO, ho.isProof, ho.case3, ho.majorIsProof, hwh2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply rescueEta2_up)

theorem peekCtor2_up {wc2 wc2' : Nat → K Nat} (hwc2 : ∀ x0, wc2 x0 ≼ wc2' x0) (v : Nat) :
    peekCtor2 wc2 v  ≼ peekCtor2 wc2' v  := by
  unfold peekCtor2; up [hwc2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply peekCtor2_up)

theorem majorToCtor2_up {o o' : Orc6} (ho : OrcUp o o') {wc2 wc2' : Nat → K Nat} (hwc2 : ∀ x0, wc2 x0 ≼ wc2' x0) {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) (c : Nat) (major0 : Nat) :
    majorToCtor2 o wc2 wh2 c major0  ≼ majorToCtor2 o' wc2' wh2' c major0  := by
  unfold majorToCtor2; up [ho.conv, ho.check, ho.inferIO, ho.isProof, ho.case3, ho.majorIsProof, hwc2, hwh2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply majorToCtor2_up)

theorem prepareMajor2_up (li : LitOps) {o o' : Orc6} (ho : OrcUp o o') {wc2 wc2' : Nat → K Nat} (hwc2 : ∀ x0, wc2 x0 ≼ wc2' x0) {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) (c : Nat) (major : Nat) :
    prepareMajor2 li o wc2 wh2 c major  ≼ prepareMajor2 li o' wc2' wh2' c major  := by
  unfold prepareMajor2; up [ho.conv, ho.check, ho.inferIO, ho.isProof, ho.case3, ho.majorIsProof, hwc2, hwh2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply prepareMajor2_up)

theorem formerSort2_up (ops : AtomOps) {k k' : Nat} (hk : k ≤ k') {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) :
    ∀ y0 y1, formerSort2 ops k wh2 y0 y1 ≼ formerSort2 ops k' wh2' y0 y1 := by
  intro y0 y1
  induction y0 generalizing y1 with
  | zero => (simp only [formerSort2]; up [hwh2])
  | succ m ih => (simp only [formerSort2]; up [hwh2, ih])
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply formerSort2_up)

theorem case3_2_up (ops : AtomOps) (io : InstOps) (cmp : LvlCmp) {k k' : Nat} (hk : k ≤ k') {wh2 wh2' : Nat → K Nat} (hwh2 : ∀ x0, wh2 x0 ≼ wh2' x0) (isK : Bool) (c : Nat) (ls : Nat) :
    case3_2 ops io cmp k wh2 isK c ls  ≼ case3_2 ops io cmp k' wh2' isK c ls  := by
  unfold case3_2; up [hwh2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply case3_2_up)

theorem majorIsProof2_up {isp2 isp2' : Nat → K Bool} (hisp2 : ∀ x0, isp2 x0 ≼ isp2' x0) (c : Nat) (v : Nat) :
    majorIsProof2 isp2 c v  ≼ majorIsProof2 isp2' c v  := by
  unfold majorIsProof2; up [hisp2]
macro_rules | `(tactic| up1) => `(tactic| with_reducible apply majorIsProof2_up)

end ConPanqueque.Lift.Mono
