import ConPanqueque.Start.Rest2
import ConPanqueque.Prelude.Defs

/-! # A record's kind word and constant value

`tagOf`: the kind word a record's encoding starts with (`recEnc_tag`; 4 is a block); `cvOf`/`recEnc_cv`:
a value record's constant value and its encoding at `o + 1`. -/

open ConRon.Arena ConPanqueque.V

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T

theorem ofNat_inj63 {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) :
    a = b := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

/-- A value record's constant data. -/
def cvOf : IDeclaration → IConstantVal
  | .defnDecl cv .. | .thmDecl cv .. | .opaqueDecl cv .. | .axiomDecl cv | .quotDecl _ cv => cv
  | .indDecl .. => default

theorem valName_cvOf (d : IDeclaration) (h : isVal d = true) : valName d = (cvOf d).name := by
  cases d <;> simp_all [isVal, valName, cvOf]

/-- A value record's kind word. -/
def tagOf : IDeclaration → Nat
  | .defnDecl .. => 1 | .thmDecl .. => 2 | .opaqueDecl .. => 3 | .indDecl .. => 4 | .axiomDecl .. => 5
  | .quotDecl .. => 6

theorem recEnc_tag {C : Ctx} {F : Nat} {H : List (BitVec 64)} {o : Nat} {d : IDeclaration} (h : RecEnc C F H o d) :
    H[o]? = some (BitVec.ofNat 64 (tagOf d)) := by
  cases d with
  | defnDecl => exact h.2.1
  | thmDecl => exact h.2.1
  | opaqueDecl => exact h.2.1
  | axiomDecl => exact h.2.1
  | quotDecl => exact h.2.1
  | indDecl => exact h.2.2.1

theorem recEnc_cv {C : Ctx} {F : Nat} {H : List (BitVec 64)} {o : Nat} {d : IDeclaration} (h : RecEnc C F H o d)
    (hv : isVal d = true) : CVEnc C F H (o + 1) (cvOf d) := by
  cases d with
  | defnDecl => exact h.2.2.1
  | thmDecl => exact h.2.2.1
  | opaqueDecl => exact h.2.2.1
  | axiomDecl => exact h.2.2.1
  | quotDecl => exact h.2.2.1
  | indDecl => simp [isVal] at hv

theorem tagOf_inj {a b : Nat} (ha : a < 7) (hb : b < 7) (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b :=
  ofNat_inj63 (by omega) (by omega) h

theorem tagOf_lt (d : IDeclaration) : tagOf d < 7 := by cases d <;> simp [tagOf]

end ConPanqueque.Prelude
