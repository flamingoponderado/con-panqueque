import ConPanqueque.Lift.Trial.PinDef

/-!
# Trial: the pinned constants

`PinC`: what the front end's memory holds of con-leche's pinned constants: the ids of their names, and for each its level parameters and its type.  The comparisons of
the axiom's record with them (`px_*`) decide con-leche's `stdAxiomOk`, `trustCompilerOk` and `ofReduceAxOk`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche ConLeche.Model
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt absN NodesOK CtOK CtOK' kindOf NR)

variable {σ : Type}

/-- `Lean.Syntax`. -/
def syntaxNm : Name := .str (.str .anonymous "Lean") "Syntax"

/-- The cells of names that the axioms' records read. -/
def pinCells : List (W × Name) := [(68719477248, natName), (68719477536, sorryAxName), (68719477992, eqName), (68719478016, boolName), (300647710768, quotSoundName),
  (300647710816, propextName), (300647710832, choiceName), (300647710840, iffName), (300647710848, iffIntroName), (300647710856, iffRecName),
  (300647710864, nonemptyName), (300647710872, nonemptyIntroName), (300647710880, nonemptyRecName), (300647710888, trueName), (300647710896, trueIntroName),
  (300647710912, trustCompilerName), (300647710920, reduceNatName), (300647710928, reduceBoolName), (300647710936, ofReduceNatName), (300647710944, ofReduceBoolName),
  (68719477256, natZeroName), (68719477264, natSuccName), (68719477272, natAddName), (68719477280, natSubName), (68719477288, natMulName),
  (68719477296, natPowName), (68719477304, natBeqName), (68719477312, natBleName), (68719477320, natDivName), (68719477328, natModName),
  (68719477336, natGcdName), (68719477344, natLandName), (68719477352, natLorName), (68719477360, natXorName), (68719477368, natShiftLeftName),
  (68719477376, natShiftRightName), (68719477384, boolTrueName), (68719477392, boolFalseName), (68719477400, stringName), (68719477408, stringOfByteArrayName),
  (68719477416, stringOfListName), (68719477424, byteArrayName), (68719477432, byteArrayMkName), (68719477440, arrayName), (68719477448, arrayMkName),
  (68719477456, uint8Name), (68719477464, uint8OfNatName), (68719477472, listName), (68719477480, listNilName), (68719477488, listConsName),
  (68719477496, charName), (68719477504, charOfNatName), (68719477512, byteArraySizeName), (68719477520, byteArrayGetAsNatName), (68719477528, eagerReduceName),
  (68719478000, emptyName), (68719478008, falseName), (300647710720, natPredName), (300647710728, (natName.str "rec")), (300647710736, eqReflName),
  (300647710744, (eqName.str "rec")), (300647710752, (emptyName.str "rec")), (300647710760, (falseName.str "rec")), (300647710776, listUtf8EncodeName), (300647710784, byteArrayIsValidUTF8Name),
  (300647710792, bitVecName), (300647710800, finName), (300647710808, uint32Name), (68719483624, quotName), (68719483632, quotMkName),
  (68719483640, quotLiftName), (68719483648, quotIndName),
  (300647710992, optParamName), (300647711000, autoParamName), (300647711008, outParamName), (300647711016, semiOutParamName),
  (300647711024, syntaxNm), (300647711032, syntaxNm.str "missing")]

/-- The pinned constants, by the addresses of their rows (`PCVB`). -/
def cvPins : List (W × ConstantVal) := [(300647841904, iffA.toConstantVal), (300647841920, iffIntroA.toConstantVal), (300647841936, iffRecA.toConstantVal), (300647841952, propextA),
  (300647841968, nonemptyA.toConstantVal), (300647841984, nonemptyIntroA.toConstantVal), (300647842000, nonemptyRecA.toConstantVal), (300647842016, choiceA), (300647842032, trueCvA),
  (300647842048, trueIntroCvA), (300647842064, trustCompilerA), (300647842080, boolCvA), (300647842096, reduceNatCvA), (300647842112, reduceBoolCvA),
  (300647842128, ofReduceNatA), (300647842144, ofReduceBoolA), (300647842160, natA.toConstantVal),
  (300647841792, quotA.toConstantVal), (300647841808, quotMkA.toConstantVal), (300647841824, quotLiftA.toConstantVal), (300647841840, quotIndA.toConstantVal), (300647841856, quotSoundA.toConstantVal),
  (300647841872, (quotAOf true).toConstantVal), (300647841888, (quotSoundAOf true).toConstantVal)]

/-- The words `PinC` reads. -/
def PinA (q : W) : Prop := (68719477248 ≤ q.toNat ∧ q.toNat < 68719477544) ∨ (68719477992 ≤ q.toNat ∧ q.toNat < 68719478024) ∨ (68719483624 ≤ q.toNat ∧ q.toNat < 68719483656) ∨ q.toNat = 68719478848 ∨ q.toNat = 68719478856 ∨ q.toNat = 68719478864 ∨ (300647710720 ≤ q.toNat ∧ q.toNat < 300647711232) ∨
  (300647841792 ≤ q.toNat ∧ q.toNat < 302795194368)

/-- A node stands for a term. -/
def NdD (A : Atoms) (ns : Array NEnt) (I : IdMap) (nn : Nat) (w : W) (e : Expr) : Prop := ∃ n, n < nn ∧ w = I.N n ∧ absN A ns n = e

/-- A pinned constant's row. -/
structure PinRow (C : Ctx) (m : W → W) (A : Atoms) (ns : Array NEnt) (I : IdMap) (nn nnm : Nat) (nl : Nat → List Name → Prop) (a : W) (p : ConstantVal) : Prop where
  name : ∃ i, i < nnm ∧ ld32 C m a = some (nw i) ∧ A.name i = p.name
  lps : ∃ q, ld32 C m (a + 4) = some (nw q) ∧ q < 2 ^ 28 ∧ nl q p.levelParams
  type : ∃ t, t < nn ∧ ld32 C m (a + 8) = some (I.N t) ∧ absN A ns t = p.type
  nlps : ld32 C m (a + 12) = some (nw p.levelParams.length)

/-- **The pins in memory.** -/
structure PinC (C : Ctx) (m : W → W) (A : Atoms) (ns : Array NEnt) (I : IdMap) (nn nnm : Nat) (nl : Nat → List Name → Prop) : Prop where
  cell : ∀ a n, (a, n) ∈ pinCells → ∃ i, i < nnm ∧ ld64 C m a = some (nw i) ∧ A.name i = n
  row : ∀ a p, (a, p) ∈ cvPins → PinRow C m A ns I nn nnm nl a p
  /-- the pinned blocks -/
  nblk : m 68719478856 = 4
  blk : ∀ j (h : j < kinds.length), PbAt C nl A.name nnm m (NdD A ns I nn) (pbP j) kinds[j].decls
  /-- the pins of the Nat operations: terms, nothing more -/
  tbl : PaI C m (NdD A ns I nn)
  v0 : ∃ w, ld32 C m 300647845888 = some w ∧ NdD A ns I nn w reduceNatDeclPin
  v1 : ∃ w, ld32 C m 300647845892 = some w ∧ NdD A ns I nn w reduceBoolDeclPin

theorem pinCells_at : ∀ x ∈ pinCells, PinA x.1 := by unfold PinA; decide +kernel
theorem cvPins_at : ∀ x ∈ cvPins, 300647841792 ≤ x.1.toNat ∧ x.1.toNat < 300647842176 ∧ x.1.toNat % 16 = 0 := by decide

/-- **The pins stay** while their words, the names, the nodes and the lists do. -/
theorem PinC.keep {C : Ctx} {m m' : W → W} {A A' : Atoms} {ns : Array NEnt} {I I' : IdMap} {nn nnm : Nat} {nl nl' : Nat → List Name → Prop} (h : PinC C m A ns I nn nnm nl)
    (hm : ∀ q, PinA q → m' q = m q) (hn : A'.name = A.name) (hns : ∀ n, n < nn → absN A' ns n = absN A ns n) (hI : I'.N = I.N) (hl : ∀ p xs, nl p xs → nl' p xs) :
    PinC C m' A' ns I' nn nnm nl' := by
  have hd : ∀ w e, NdD A ns I nn w e → NdD A' ns I' nn w e := fun w e ⟨n, n1, n2, n3⟩ => ⟨n, n1, by rw [hI]; exact n2, (hns n n1).trans n3⟩
  refine ⟨fun a n hx => ?_, fun a p hx => ?_, (hm _ (by unfold PinA; decide)).trans h.nblk, fun j hj => ?_, h.tbl.keep hd fun q hq => hm q (by unfold PaW at hq; unfold PinA; omega),
    h.v0.imp fun w ⟨a, b⟩ => ⟨(ld32_congr (by decide) (hm _ (by unfold PinA; decide))).trans a, hd _ _ b⟩, h.v1.imp fun w ⟨a, b⟩ => ⟨(ld32_congr (by decide) (hm _ (by unfold PinA; decide))).trans a, hd _ _ b⟩⟩
  · obtain ⟨i, i1, i2, i3⟩ := h.cell a n hx
    exact ⟨i, i1, (ld64_congr' (hm _ (pinCells_at _ hx))).trans i2, by rw [hn]; exact i3⟩
  · obtain ⟨b1, b2, b3⟩ := cvPins_at _ hx
    have b1 : 300647841792 ≤ a.toNat := b1
    have b2 : a.toNat < 300647842176 := b2
    have b3 : a.toNat % 16 = 0 := b3
    have e : ∀ k : Nat, k < 16 → k % 4 = 0 → ld32 C m' (a + BitVec.ofNat 64 k) = ld32 C m (a + BitVec.ofNat 64 k) := fun k h1 h2 => by
      have r := addK a k (by omega)
      have := align8_toNat (a + BitVec.ofNat 64 k)
      exact ld32_congr (by omega) (hm _ (by unfold PinA; omega))
    have e0 : ld32 C m' a = ld32 C m a := by have := e 0 (by decide) (by decide); rwa [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at this
    obtain ⟨⟨i, i1, i2, i3⟩, ⟨q, q1, q2, q3⟩, ⟨t, t1, t2, t3⟩, g⟩ := h.row a p hx
    exact ⟨⟨i, i1, e0.trans i2, by rw [hn]; exact i3⟩, ⟨q, (e 4 (by decide) (by decide)).trans q1, q2, hl _ _ q3⟩, ⟨t, t1, by rw [hI]; exact (e 8 (by decide) (by decide)).trans t2, (hns t t1).trans t3⟩,
      (e 12 (by decide) (by decide)).trans g⟩
  · have k4 : kinds.length = 4 := rfl
    rw [hn]
    exact (h.blk j hj).keep (by unfold pbP; omega) (by unfold pbP; omega) hl hd fun q q1 q2 => hm q (by unfold pbP at q1 q2; unfold PinA; omega)

theorem PinA.g {q : W} (h : PinA q) : AreaG q ∧ ¬ XoR q := by unfold PinA at h; unfold AreaG XoR; omega

end ConPanqueque.Lift.Front
