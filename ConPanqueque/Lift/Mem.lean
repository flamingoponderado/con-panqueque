import Flapjack.Pancake.Semantics.PanSem.EvaluateClock

/-!
# Lift kit, part 1: the state a lifted Pancake function runs on

`St` is what a Pancake run can change and a caller can see: the memory (one 64-bit word per
address of the domain), the clock, the FFI state.  `Ctx` is what never changes: the code table,
the exception shapes, the memory domain, the two address constants.  `mk C locals s` is the
Pancake state they denote; every lifting statement is about states of this form.

The memory operations are Flapjack's own functions, read through `wrapM`/`unwM` (Pancake's
memory holds `HolWordLab`, which has one constructor).  Clean formulas for the 64-bit
operations are definitional; for the 8-bit and 32-bit ones they are the lemmas at the end.
-/

namespace ConPanqueque.Lift
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact

abbrev W := BitVec 64

/-- The part of a Pancake state a run changes. -/
structure St (σ : Type) where
  mem : W → W
  clock : Nat
  ffi : HolFfiState σ

/-- The part of a Pancake state no statement changes. `dom` is the set of mapped addresses. -/
structure Ctx where
  globals : HolFiniteMapExact MlS (ValueHOL 64)
  structs : StructContextExact
  code : HolFiniteMapExact MlS (List (MlS × ShapeHOL) × ProgHOL 64 × ShapeHOL)
  eshapes : HolFiniteMapExact MlS ShapeHOL
  dom : W → Bool
  shdom : W → Prop
  base : W
  top : W

def wrapM (m : W → W) : W → HolWordLab 64 := fun a => .word (m a)
def unwM (m : W → HolWordLab 64) : W → W := fun a => match m a with | .word v => v

@[simp] theorem unwM_wrapM (m : W → W) : unwM (wrapM m) = m := rfl
@[simp] theorem wrapM_unwM (m : W → HolWordLab 64) : wrapM (unwM m) = m := by
  funext a; simp only [wrapM, unwM]

variable {σ : Type}

/-- The Pancake state denoted by a context, a locals map and an `St` (little-endian). -/
def mk (C : Ctx) (locals : HolFiniteMapExact MlS (ValueHOL 64)) (s : St σ) :
    PanSemStateFiniteExact 64 σ where
  locals := locals
  globals := C.globals
  structs := C.structs
  code := C.code
  eshapes := C.eshapes
  memory := wrapM s.mem
  memaddrs := fun a => C.dom a = true
  shMemaddrs := C.shdom
  clock := s.clock
  be := false
  ffi := s.ffi
  baseAddr := C.base
  topAddr := C.top

def St.dec (s : St σ) : St σ := { s with clock := s.clock - 1 }

@[simp] theorem St.dec_clock (s : St σ) : s.dec.clock = s.clock - 1 := rfl
@[simp] theorem St.dec_mem (s : St σ) : s.dec.mem = s.mem := rfl

/-! ## Memory operations (`Option`: `none` is where the Pancake semantics errs) -/

abbrev Dom (C : Ctx) : W → Prop := fun a => C.dom a = true

/-- 64-bit load: the address must be mapped (the semantics does not ask for alignment). -/
def ld64 (C : Ctx) (m : W → W) (a : W) : Option W := if C.dom a then some (m a) else none

/-- 64-bit store. -/
def st64 (C : Ctx) (m : W → W) (a w : W) : Option (W → W) :=
  if C.dom a then some (fun c => if c = a then w else m c) else none

/-! The four narrow operations are opaque constants with a proved equation (`ld32_def`, …): the
kernel must not unfold them.  (Unfolded at an address `x + K` it ends up counting `K` in unary.) -/

noncomputable opaque ld32S : { f : Ctx → (W → W) → W → Option W //
    ∀ C m a, f C m a =
      (@panMemLoad32HOL 64 _ (wrapM m) (Dom C) (fun _ => Classical.propDecidable _) false a).map
    (fun v => BitVec.ofNat 64 v.toNat) } :=
  ⟨fun C m a => (@panMemLoad32HOL 64 _ (wrapM m) (Dom C) (fun _ => Classical.propDecidable _) false a).map
    (fun v => BitVec.ofNat 64 v.toNat), fun _ _ _ => rfl⟩

noncomputable def ld32 (C : Ctx) (m : W → W) (a : W) : Option W := ld32S.1 C m a

theorem ld32_def (C : Ctx) (m : W → W) (a : W) : ld32 C m a =
    (@panMemLoad32HOL 64 _ (wrapM m) (Dom C) (fun _ => Classical.propDecidable _) false a).map
    (fun v => BitVec.ofNat 64 v.toNat) := ld32S.2 C m a

noncomputable opaque ld8S : { f : Ctx → (W → W) → W → Option W //
    ∀ C m a, f C m a =
      (@panMemLoadByteHOL 64 _ (wrapM m) (Dom C) (fun _ => Classical.propDecidable _) false a).map
    (fun v => BitVec.ofNat 64 v.toNat) } :=
  ⟨fun C m a => (@panMemLoadByteHOL 64 _ (wrapM m) (Dom C) (fun _ => Classical.propDecidable _) false a).map
    (fun v => BitVec.ofNat 64 v.toNat), fun _ _ _ => rfl⟩

noncomputable def ld8 (C : Ctx) (m : W → W) (a : W) : Option W := ld8S.1 C m a

theorem ld8_def (C : Ctx) (m : W → W) (a : W) : ld8 C m a =
    (@panMemLoadByteHOL 64 _ (wrapM m) (Dom C) (fun _ => Classical.propDecidable _) false a).map
    (fun v => BitVec.ofNat 64 v.toNat) := ld8S.2 C m a

noncomputable opaque st32S : { f : Ctx → (W → W) → W → W → Option (W → W) //
    ∀ C m a w, f C m a w =
      (@panMemStore32HOL 64 _ (wrapM m) (Dom C) (fun _ => Classical.propDecidable _) false a
    (BitVec.ofNat 32 w.toNat)).map unwM } :=
  ⟨fun C m a w => (@panMemStore32HOL 64 _ (wrapM m) (Dom C) (fun _ => Classical.propDecidable _) false a
    (BitVec.ofNat 32 w.toNat)).map unwM, fun _ _ _ _ => rfl⟩

noncomputable def st32 (C : Ctx) (m : W → W) (a w : W) : Option (W → W) := st32S.1 C m a w

theorem st32_def (C : Ctx) (m : W → W) (a w : W) : st32 C m a w =
    (@panMemStore32HOL 64 _ (wrapM m) (Dom C) (fun _ => Classical.propDecidable _) false a
    (BitVec.ofNat 32 w.toNat)).map unwM := st32S.2 C m a w

noncomputable opaque st8S : { f : Ctx → (W → W) → W → W → Option (W → W) //
    ∀ C m a w, f C m a w =
      (@panMemStoreByteWord8HOL 64 _ (wrapM m) (Dom C) (fun _ => Classical.propDecidable _) false a
    (BitVec.ofNat 8 w.toNat)).map unwM } :=
  ⟨fun C m a w => (@panMemStoreByteWord8HOL 64 _ (wrapM m) (Dom C) (fun _ => Classical.propDecidable _) false a
    (BitVec.ofNat 8 w.toNat)).map unwM, fun _ _ _ _ => rfl⟩

noncomputable def st8 (C : Ctx) (m : W → W) (a w : W) : Option (W → W) := st8S.1 C m a w

theorem st8_def (C : Ctx) (m : W → W) (a w : W) : st8 C m a w =
    (@panMemStoreByteWord8HOL 64 _ (wrapM m) (Dom C) (fun _ => Classical.propDecidable _) false a
    (BitVec.ofNat 8 w.toNat)).map unwM := st8S.2 C m a w

/-! ## Clean formulas for the sub-word operations -/

/-- The aligned address of the word that holds byte `a`. -/
def align8 (a : W) : W := BitVec.ofNat 64 (a.toNat / 8 * 8)

theorem panByteAlign_eq (a : W) : panByteAlignHOL a = align8 a := by
  have h : Nat.log2 (64 / 8) = 3 := by decide
  simp only [panByteAlignHOL, align8, h]

theorem ld8_eq (C : Ctx) (m : W → W) (a : W) :
    ld8 C m a = if C.dom (align8 a) then
      some (BitVec.ofNat 64 ((m (align8 a)).toNat / 256 ^ (a.toNat % 8) % 256)) else none := by
  simp only [ld8_def, panMemLoadByteHOL, wrapM, panByteAlign_eq, panGetByteHOL]
  by_cases h : C.dom (align8 a) = true
  · have : (m (align8 a)).toNat / 256 ^ (a.toNat % (64 / 8)) % 256 < 256 := Nat.mod_lt _ (by decide)
    simp [h, Dom, Nat.mod_eq_of_lt this]
  · simp [h, Dom]

end ConPanqueque.Lift
