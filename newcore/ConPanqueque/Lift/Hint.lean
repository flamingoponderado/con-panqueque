import ConPanqueque.Lift.Wp
import ConPanqueque.Lift.MemFrame
import ConPanqueque.Lift.Ast

/-!
# Lift kit: calls to the runtime that are hints, and clearing an area

`@release(0, 0, a, n)` tells the runtime that the `n` bytes at `a` may be dropped.  What a proof
assumes of it (`HintOk`): the state of the outside world is the same after it, and bytes that were
all zero are all zero.  So on a cleared area it changes nothing but the event log (`SameF`).
`@huge` tells it which memory is used densely; it returns its array as it was (`KeepOk`).  The two go
together: whoever may give pages back may also ask for large ones.
-/

namespace ConPanqueque.Lift
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact

variable {σ : Type}

/-- The same outside world, up to the log of events. -/
def SameF (f f' : HolFfiState σ) : Prop := f'.oracle = f.oracle ∧ f'.ffiState = f.ffiState

theorem SameF.refl (f : HolFfiState σ) : SameF f f := ⟨rfl, rfl⟩
theorem SameF.trans {f g h : HolFfiState σ} (a : SameF f g) (b : SameF g h) : SameF f h :=
  ⟨b.1.trans a.1, b.2.trans a.2⟩

/-- The array comes back as it was. -/
def KeepOk (f : HolFfiState σ) (name : MlS) : Prop :=
  ∀ st c bs, f.oracle (.extCall name) st c bs = .ret st bs

theorem KeepOk.same {f f' : HolFfiState σ} {name : MlS} (h : KeepOk f name) (s : SameF f f') :
    KeepOk f' name := by unfold KeepOk; rw [s.1]; exact h

def hugeName : MlS := nm [104, 117, 103, 101]

def HintOk (f : HolFfiState σ) (name : MlS) : Prop :=
  (∀ st c bs, ∃ nb, f.oracle (.extCall name) st c bs = .ret st nb ∧ nb.length = bs.length ∧
    ((∀ b ∈ bs, b = 0) → ∀ b ∈ nb, b = 0)) ∧ KeepOk f hugeName

theorem HintOk.same {f f' : HolFfiState σ} {name : MlS} (h : HintOk f name) (s : SameF f f') :
    HintOk f' name := by unfold HintOk; rw [s.1]; exact ⟨h.1, h.2.same s⟩

theorem call_hint {f : HolFfiState σ} {name : MlS} (h : HintOk f name) (c bs : List (BitVec 8))
    (hz : ∀ b ∈ bs, b = 0) :
    ∃ f' nb, callFFIHOL f (.extCall name) c bs = .ret f' nb ∧ SameF f f' ∧
      nb.length = bs.length ∧ ∀ b ∈ nb, b = 0 := by
  obtain ⟨nb, h1, h2, h3⟩ := h.1 f.ffiState c bs
  unfold callFFIHOL
  split
  · exact ⟨_, _, rfl, SameF.refl _, rfl, hz⟩
  · rw [h1]; simp only [h2, ite_true]
    exact ⟨_, _, rfl, ⟨rfl, rfl⟩, h2, h3 hz⟩

/-- The `n` bytes at `a` are mapped and lie in words that are zero. -/
def ZeroB (C : Ctx) (m : W → W) (a : W) (n : Nat) : Prop :=
  a.toNat + n < 2 ^ 64 ∧ ∀ x : W, a.toNat ≤ x.toNat → x.toNat < a.toNat + n →
    C.dom (align8 x) = true ∧ m (align8 x) = 0

theorem ZeroB.tail {C : Ctx} {m : W → W} {a : W} {n : Nat} (h : ZeroB C m a (n + 1)) :
    ZeroB C m (a + 1) n := by
  have h1 : (a + 1).toNat = a.toNat + 1 := by
    have h1 : (1 : W).toNat = 1 := rfl
    have := h.1; rw [BitVec.toNat_add, h1]; omega
  exact ⟨by have := h.1; omega, fun x h2 h3 => h.2 x (by omega) (by omega)⟩

theorem getZ (a : W) : panGetByteWord8HOL a (0 : W) false = 0 := by
  simp [panGetByteWord8HOL]

theorem setZ (a : W) : panSetByteHOL a (BitVec.ofNat 64 (0 : BitVec 8).toNat) (0 : W) false = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [setByte_toNat _ _ _ _ rfl]; simp

theorem read_zero {C : Ctx} {m : W → W} : ∀ (n : Nat) (a : W), ZeroB C m a n →
    readBytearrayWordHOL (byteWidth := 8) a n
      (@panMemLoadByteWord8HOL 64 _ (wrapM m) (Dom C) (fun _ => Classical.propDecidable _) false) =
      some (List.replicate n 0)
  | 0, _, _ => rfl
  | n + 1, a, h => by
    obtain ⟨hd, hm⟩ := h.2 a (Nat.le_refl _) (by omega)
    rw [readBytearrayWordHOL, read_zero n _ h.tail]
    have hg := getZ a
    simp [panMemLoadByteWord8HOL, panByteAlign_eq, wrapM, Dom, hd, hm, List.replicate_succ] at hg ⊢
    exact hg

theorem write_zero {C : Ctx} {m : W → W} : ∀ (bs : List (BitVec 8)) (a : W),
    ZeroB C m a bs.length → (∀ b ∈ bs, b = 0) →
    @panWriteBytearrayWord8HOL 64 _ a bs (wrapM m) (Dom C) (fun _ => Classical.propDecidable _)
      false = wrapM m
  | [], _, _, _ => rfl
  | b :: bs, a, h, hz => by
    obtain ⟨hd, hm⟩ := h.2 a (Nat.le_refl _) (by rw [List.length_cons]; omega)
    obtain rfl := hz b List.mem_cons_self
    rw [panWriteBytearrayWord8HOL, write_zero bs _ h.tail fun b hb => hz b (List.mem_cons_of_mem _ hb)]
    simp only [panMemStoreByteWord8HOL, panByteAlign_eq, wrapM, Dom, hd, hm, ite_true]
    funext c
    by_cases hc : c = align8 a
    · simp only [hc, ite_true, setZ, wrapM, hm]
    · simp only [hc, ite_false, wrapM]

/-- **A hint on a cleared area** changes only the event log. -/
theorem wp_hint {C : Ctx} {name : MlS} {a l : W} {k : PM σ SR} {Q : SR → St σ → Prop}
    {X : MlS → W → St σ → Prop} {s : St σ} (hf : HintOk s.ffi name)
    (hz : ZeroB C s.mem a l.toNat)
    (h : ∀ f', SameF s.ffi f' → wp k Q X { s with ffi := f' }) :
    wp (PM.ffi C name 0 0 a l k) Q X s := by
  obtain ⟨f', nb, h1, h2, h3, h4⟩ := call_hint hf [] (List.replicate l.toNat 0)
    (fun b hb => (List.mem_replicate.mp hb).2)
  rw [List.length_replicate] at h3
  have h5 := write_zero nb a (by rw [h3]; exact hz) h4
  have := h f' h2
  unfold wp at this ⊢
  have h0 : readBytearrayWordHOL (byteWidth := 8) (0 : W) (0 : W).toNat
      (@panMemLoadByteWord8HOL 64 _ (wrapM s.mem) (Dom C) (fun _ => Classical.propDecidable _) false)
      = some [] := rfl
  simp only [PM.ffi, read_zero _ _ hz, h0, h1, h5, unwM_wrapM]
  exact this

/-! ### Clearing an area -/

theorem wp_st64 {α : Type} {C : Ctx} {a w : W} {k : PM σ α} {Q : α → St σ → Prop}
    {X : MlS → W → St σ → Prop} {s : St σ} (hd : C.dom a = true)
    (h : wp k Q X { s with mem := upd1 s.mem a w }) :
    wp (PM.upd (fun m => st64 C m a w) k) Q X s :=
  wp_upd (by rw [st64_upd1, ite_eq_left hd]) h

end ConPanqueque.Lift
