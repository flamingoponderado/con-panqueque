import ConPanqueque.NM.L2.Eval

/-!
# NM/L2/Pack: the packed representations of L2b, first pieces (U8)

L2a holds a frame as a list of slots and a value row as a constructor; the program holds a
frame as a mask word, the entries present and a far list (`00_defs.pk:104-111`,
`10_store.pk` `fr_lookup`), and a value row as word fields over the spine pool
(`00_defs.pk:70-99`).  This file states the two representations and proves that each
determines what L2a holds (`L2-ARCH.md` 2.3):

* `maskLow`, `popBelow`, `fPack`, **`fLookup_pack`**: the lookup by counting the mask bits below
  the index reads the slot list; `NoTrail`, `ext_getD`, **`fPack_inj`**: two canonical slot lists
  with the same packing are the same list; `trimGoI_noTrail`: the frames `eval` builds are
  canonical.
* `VW`, `VRep`, **`VRep.unique`**: the word fields of a value row over a pool determine the row.

Nothing here is used by L2a.
-/

namespace NM.L2

/-! ## Frames: mask, entries, far list -/

/-- The low mask of a slot list: bit `i` is set where slot `i` holds a value. -/
def maskLow : List Nat → Nat
  | [] => 0
  | x :: xs => (if x = 0 then 0 else 1) + 2 * maskLow xs

/-- The number of set bits of `m` below bit `i` (what `fr_lookup` computes with `popcount` of
the mask under `(1 << i) - 1`). -/
def popBelow (m : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => m % 2 + popBelow (m / 2) i

theorem popBelow_zero : ∀ i, popBelow 0 i = 0
  | 0 => rfl
  | i + 1 => by rw [popBelow, Nat.zero_div, popBelow_zero i]

theorem testBit_maskLow : ∀ (xs : List Nat) (i : Nat),
    (maskLow xs).testBit i = decide (xs.getD i 0 ≠ 0)
  | [], i => by simp [maskLow]
  | x :: xs, 0 => by
    rw [maskLow, Nat.testBit_zero]
    by_cases hx : x = 0 <;> simp [hx] <;> omega
  | x :: xs, i + 1 => by
    rw [maskLow, Nat.testBit_succ]
    have : ((if x = 0 then 0 else 1) + 2 * maskLow xs) / 2 = maskLow xs := by split <;> omega
    rw [this, testBit_maskLow xs i]
    simp

theorem popBelow_maskLow : ∀ (xs : List Nat) (i : Nat),
    popBelow (maskLow xs) i = ((xs.take i).filter (· ≠ 0)).length
  | [], i => by simp [maskLow, popBelow_zero]
  | x :: xs, 0 => by simp [popBelow]
  | x :: xs, i + 1 => by
    rw [maskLow, popBelow]
    have h1 : ((if x = 0 then 0 else 1) + 2 * maskLow xs) / 2 = maskLow xs := by split <;> omega
    have h2 : ((if x = 0 then 0 else 1) + 2 * maskLow xs) % 2 = if x = 0 then 0 else 1 := by
      split <;> omega
    rw [h1, h2, popBelow_maskLow xs i, List.take_succ_cons]
    by_cases hx : x = 0 <;> simp [hx] <;> omega

/-- The entry of a present slot is found at the count of the present slots below it. -/
theorem filter_getD : ∀ (xs : List Nat) (i : Nat), xs.getD i 0 ≠ 0 →
    (xs.filter (· ≠ 0)).getD ((xs.take i).filter (· ≠ 0)).length 0 = xs.getD i 0
  | [], i, h => by simp at h
  | x :: xs, 0, h => by
    have hx : x ≠ 0 := by simpa using h
    simp [hx]
  | x :: xs, i + 1, h => by
    have h' : xs.getD i 0 ≠ 0 := by simpa using h
    have ih := filter_getD xs i h'
    by_cases hx : x = 0
    · simpa [List.filter_cons, hx] using ih
    · simpa [List.filter_cons, hx] using ih

/-- **A packed frame**: the low mask (bits `0..62` of `FMASK`), the overflow bit (bit 63), the
entries present among the first 63 slots by increasing index, and the far list (`FFAR`: the
slots from 63 on, as a list; its cons cells with length and skip pointer are below this). -/
structure FPk where
  low : Nat
  ovf : Bool
  entries : List Nat
  far : List Nat
  deriving DecidableEq

/-- The packing of a slot list. -/
def fPack (slots : List Nat) : FPk where
  low := maskLow (slots.take 63)
  ovf := !(slots.drop 63).isEmpty
  entries := (slots.take 63).filter (· ≠ 0)
  far := slots.drop 63

/-- **`fr_lookup`** on the packed form: below 63 by the mask bit and the count of the bits
below; from 63 on in the far list. -/
def fLookup (p : FPk) (i : Nat) : Nat :=
  if i < 63 then
    (if p.low.testBit i then p.entries.getD (popBelow p.low i) 0 else 0)
  else p.far.getD (i - 63) 0

/-- **The packed lookup reads the slot list.** -/
theorem fLookup_pack (slots : List Nat) (i : Nat) : fLookup (fPack slots) i = slots.getD i 0 := by
  unfold fLookup fPack
  dsimp only
  by_cases hi : i < 63
  · simp only [hi, ↓reduceIte]
    rw [testBit_maskLow, popBelow_maskLow]
    have hg : (slots.take 63).getD i 0 = slots.getD i 0 := by
      simp [hi]
    rw [hg]
    by_cases h0 : slots.getD i 0 = 0
    · simp only [h0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    · have := filter_getD (slots.take 63) i (by rw [hg]; exact h0)
      simp only [ne_eq, h0, not_false_eq_true, decide_true, ↓reduceIte]
      rw [this, hg]
  · simp only [hi, ↓reduceIte]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
    congr 2
    omega

/-- A canonical slot list: no trailing empty slot. -/
def NoTrail (xs : List Nat) : Prop := xs.getLast? ≠ some 0

theorem NoTrail.tail {x : Nat} {xs : List Nat} (h : NoTrail (x :: xs)) : NoTrail xs := by
  cases xs with
  | nil => simp [NoTrail]
  | cons y ys => simpa [NoTrail, List.getLast?_cons_cons] using h

/-- Two canonical slot lists that agree at every index are the same list. -/
theorem ext_getD : ∀ (xs ys : List Nat), NoTrail xs → NoTrail ys →
    (∀ i, xs.getD i 0 = ys.getD i 0) → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, hy, h => by
    exfalso
    apply hy
    rw [List.getLast?_eq_getElem?]
    have := h ((y :: ys).length - 1)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_nil, Option.getD_none] at this
    have hlt : (y :: ys).length - 1 < (y :: ys).length := by simp
    rw [List.getElem?_eq_getElem hlt] at this ⊢
    simp only [Option.getD_some] at this
    rw [← this]
  | x :: xs, [], hx, _, h => by
    exfalso
    apply hx
    rw [List.getLast?_eq_getElem?]
    have := h ((x :: xs).length - 1)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_nil, Option.getD_none] at this
    have hlt : (x :: xs).length - 1 < (x :: xs).length := by simp
    rw [List.getElem?_eq_getElem hlt] at this ⊢
    simp only [Option.getD_some] at this
    rw [this]
  | x :: xs, y :: ys, hx, hy, h => by
    have h0 : x = y := by simpa using h 0
    have ht : xs = ys := ext_getD xs ys hx.tail hy.tail fun i => by simpa using h (i + 1)
    rw [h0, ht]

/-- **The packing is injective on canonical slot lists**: frames hash-consed on the packed
form are hash-consed on the slot list (`State.WF.fnodup`). -/
theorem fPack_inj {xs ys : List Nat} (hx : NoTrail xs) (hy : NoTrail ys)
    (h : fPack xs = fPack ys) : xs = ys :=
  ext_getD xs ys hx hy fun i => by rw [← fLookup_pack xs i, ← fLookup_pack ys i, h]

/-- **The frames `eval` builds are canonical** (`fr_make`, `fr_for`, `fr_build`: `trimGoI`). -/
theorem trimGoI_noTrail (m : Mask) : ∀ (xs : List Nat) (k : Nat), NoTrail (trimGoI m k xs)
  | [], k => by simp [trimGoI, NoTrail]
  | v :: vs, k => by
    have ih := trimGoI_noTrail m vs (k + 1)
    rw [trimGoI]
    dsimp only
    cases hr : trimGoI m (k + 1) vs with
    | nil =>
      by_cases hx : (if m.keep k = true then v else 0) = 0 <;> simp [NoTrail, hx]
    | cons y ys =>
      rw [hr] at ih
      simpa [NoTrail, List.getLast?_cons_cons] using ih

/-! ## Value rows: word fields over the spine pool -/

/-- The key fields of a value row (`00_defs.pk:70-99`): `a` (offset 0), `b` (4), `head` (8),
the tag byte (20) and the argument count (22).  The memo columns and the depth are not
here. -/
structure VW where
  a : Nat
  b : Nat
  head : Nat
  tag : Nat
  nargs : Nat

/-- **The word fields `w` hold the row `r`**, over the spine pool `sp` (`intern`, `mk_app`,
`10_store.pk:324-412`): the tags `V_SORT` 1, the four literal tags 2–5 (the kind of the
literal), `V_CONST` 6, `V_VAR` 7, `V_LAM` 8, `V_PI` 9, `V_APP` 11 (head in `head`, the
arguments at offset `a` of the pool), `V_PROJ` 12 (structure, subject, the index in `head`),
`V_THUNK` 13.  (`V_LAMTY` 10 is no row of L2a: decision 15.) -/
def VRep (sp : List Nat) (w : VW) : VRec → Prop
  | .none => w.tag = 0
  | .sort l => w.tag = 1 ∧ w.a = l
  | .lit k x => w.tag = k ∧ 2 ≤ k ∧ k ≤ 5 ∧ w.a = x
  | .const c ls => w.tag = 6 ∧ w.a = c ∧ w.b = ls
  | .var lvl ty => w.tag = 7 ∧ w.a = lvl ∧ w.b = ty
  | .lam n f => w.tag = 8 ∧ w.a = n ∧ w.b = f
  | .pi n f => w.tag = 9 ∧ w.a = n ∧ w.b = f
  | .app h args => w.tag = 11 ∧ w.head = h ∧ w.nargs = args.length ∧
      (sp.drop w.a).take w.nargs = args
  | .proj s i v => w.tag = 12 ∧ w.a = s ∧ w.b = v ∧ w.head = i
  | .thunk n f => w.tag = 13 ∧ w.a = n ∧ w.b = f

/-- **The word fields determine the row.** -/
theorem VRep.unique {sp : List Nat} {w : VW} {r r' : VRec} (h : VRep sp w r)
    (h' : VRep sp w r') : r = r' := by
  cases r <;> cases r' <;> simp only [VRep] at h h' <;>
    first
      | rfl
      | (exfalso; omega)
      | (obtain ⟨-, rfl⟩ := h; obtain ⟨-, rfl⟩ := h'; rfl)
      | (obtain ⟨rfl, -, -, rfl⟩ := h; obtain ⟨rfl, -, -, rfl⟩ := h'; rfl)
      | (obtain ⟨-, rfl, rfl⟩ := h; obtain ⟨-, rfl, rfl⟩ := h'; rfl)
      | (obtain ⟨-, rfl, -, rfl⟩ := h; obtain ⟨-, rfl, -, rfl⟩ := h'; rfl)
      | (obtain ⟨-, rfl, rfl, rfl⟩ := h; obtain ⟨-, rfl, rfl, rfl⟩ := h'; rfl)

end NM.L2

#print axioms NM.L2.fLookup_pack
#print axioms NM.L2.fPack_inj
#print axioms NM.L2.trimGoI_noTrail
#print axioms NM.L2.VRep.unique
