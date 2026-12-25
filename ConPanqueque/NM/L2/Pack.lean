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

/-! ## The machine count: `x & (x - 1)` and the mask word -/

theorem and_split (a b : Nat) : a &&& b = 2 * (a / 2 &&& b / 2) + a % 2 * (b % 2) := by
  have h2 : (a &&& b) % 2 = a % 2 * (b % 2) := by
    have := Nat.testBit_and a b 0
    simp only [Nat.testBit_zero] at this
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      rcases Nat.mod_two_eq_zero_or_one (a &&& b) with hc | hc <;> simp_all
  have := Nat.div_add_mod (a &&& b) 2
  rw [Nat.and_div_two, h2] at this
  omega

/-- One turn of the loop of `fr_lookup` (`10_store.pk:85`): the lowest set bit is cleared. -/
def lowClr (x : Nat) : Nat := x &&& (x - 1)

theorem lowClr_odd {x : Nat} (h : x % 2 = 1) : lowClr x = x - 1 := by
  unfold lowClr
  rw [and_split]
  have h1 : (x - 1) / 2 = x / 2 := by omega
  have h2 : (x - 1) % 2 = 0 := by omega
  rw [h1, h2, Nat.and_self]
  omega

theorem lowClr_even {x : Nat} (h : x % 2 = 0) (h0 : 0 < x) : lowClr x = 2 * lowClr (x / 2) := by
  unfold lowClr
  rw [and_split]
  have h1 : (x - 1) / 2 = x / 2 - 1 := by omega
  rw [h1, h]
  omega

/-- Clearing the lowest set bit removes one from the count. -/
theorem popBelow_lowClr : ∀ (w x : Nat), 0 < x → x < 2 ^ w →
    popBelow x w = 1 + popBelow (lowClr x) w
  | 0, x, h0, hx => by simp at hx; omega
  | w + 1, x, h0, hx => by
    rw [popBelow, popBelow]
    rcases Nat.mod_two_eq_zero_or_one x with he | ho
    · have hx2 : x / 2 < 2 ^ w := by rw [Nat.pow_succ] at hx; omega
      rw [lowClr_even he h0, popBelow_lowClr w (x / 2) (by omega) hx2]
      have h1 : 2 * lowClr (x / 2) % 2 = 0 := by omega
      have h2 : 2 * lowClr (x / 2) / 2 = lowClr (x / 2) := by omega
      rw [h1, h2, he]
      omega
    · rw [lowClr_odd ho]
      have h1 : (x - 1) % 2 = 0 := by omega
      have h2 : (x - 1) / 2 = x / 2 := by omega
      rw [h1, h2, ho]
      omega

/-- **The loop of `fr_lookup`**: `while x { x = x & (x - 1); p = p + 4 }` counts its turns. -/
def popLoop : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, x => if x = 0 then 0 else 1 + popLoop f (lowClr x)

theorem popBelow_le : ∀ (w x : Nat), popBelow x w ≤ w
  | 0, _ => Nat.le_refl 0
  | w + 1, x => by
    rw [popBelow]
    have := popBelow_le w (x / 2)
    have := Nat.mod_lt x (show 0 < 2 by omega)
    omega

theorem lowClr_le (x : Nat) : lowClr x ≤ x := Nat.and_le_left

theorem popLoop_eq : ∀ (f x w : Nat), x < 2 ^ w → popBelow x w ≤ f → popLoop f x = popBelow x w
  | 0, x, w, _, hf => by rw [popLoop]; omega
  | f + 1, x, w, hx, hf => by
    rw [popLoop]
    by_cases h0 : x = 0
    · subst h0; simp [popBelow_zero]
    · rw [if_neg h0, popBelow_lowClr w x (Nat.pos_of_ne_zero h0) hx]
      have := popBelow_lowClr w x (Nat.pos_of_ne_zero h0) hx
      rw [popLoop_eq f (lowClr x) w (Nat.lt_of_le_of_lt (lowClr_le x) hx) (by omega)]

/-- The count below `i` reads the bits below `i` only. -/
theorem popBelow_mod : ∀ (i w m : Nat), i ≤ w → popBelow (m % 2 ^ i) w = popBelow m i
  | 0, w, m, _ => by simp [Nat.mod_one, popBelow_zero, popBelow]
  | i + 1, 0, m, h => by omega
  | i + 1, w + 1, m, h => by
    rw [popBelow, popBelow]
    have h1 : m % 2 ^ (i + 1) % 2 = m % 2 := by
      rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.mod_mul_right_mod m 2 (2 ^ i)
    have h2 : m % 2 ^ (i + 1) / 2 = m / 2 % 2 ^ i := by
      rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.mod_mul_right_div_self m 2 (2 ^ i)
    rw [h1, h2, popBelow_mod i w (m / 2) (by omega)]

theorem maskLow_lt : ∀ xs : List Nat, maskLow xs < 2 ^ xs.length
  | [] => by simp [maskLow]
  | x :: xs => by
    have := maskLow_lt xs
    rw [maskLow, List.length_cons, Nat.pow_succ]
    split <;> omega

/-- **The mask word of a packed frame** (`FMASK`, a u64): the low mask in bits `0..62`, the
overflow bit at 63. -/
def FPk.word (p : FPk) : Nat := p.low + (if p.ovf then 2 ^ 63 else 0)

/-- **`fr_lookup` as the program computes it** (`10_store.pk:78-90` at nm-pancake 2e2d75e): the
bit `(m >>> i) & 1`, then the entry at the number of turns of the loop on
`m & ((1 << i) - 1)`; the far list from 63 on. -/
def fLookupW (mask : Nat) (entries far : List Nat) (i : Nat) : Nat :=
  if i < 63 then
    (if (mask >>> i) &&& 1 = 0 then 0
      else entries.getD (popLoop 64 (mask &&& ((1 <<< i) - 1))) 0)
  else far.getD (i - 63) 0

theorem word_mod {p : FPk} {i : Nat} (hi : i ≤ 63) : p.word % 2 ^ i = p.low % 2 ^ i := by
  unfold FPk.word
  split
  · have : (2 : Nat) ^ 63 = 2 ^ i * 2 ^ (63 - i) := by rw [← Nat.pow_add]; congr 1; omega
    rw [this, Nat.add_mul_mod_self_left]
  · rfl

/-- **The program's lookup is the packed lookup** (hence, by `fLookup_pack`, the slot). -/
theorem fLookupW_eq (p : FPk) (i : Nat) :
    fLookupW p.word p.entries p.far i = fLookup p i := by
  unfold fLookupW fLookup
  by_cases hi : i < 63
  · simp only [hi, ↓reduceIte]
    have hbit : ((p.word >>> i) &&& 1 = 0) = (p.low.testBit i = false) := by
      rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
      have h1 : p.word / 2 ^ i % 2 = p.low / 2 ^ i % 2 := by
        have e1 := word_mod (p := p) (i := i + 1) (by omega)
        have a1 : p.word % 2 ^ (i + 1) / 2 ^ i = p.word / 2 ^ i % 2 := by
          rw [Nat.pow_succ]; exact Nat.mod_mul_right_div_self _ _ _
        have a2 : p.low % 2 ^ (i + 1) / 2 ^ i = p.low / 2 ^ i % 2 := by
          rw [Nat.pow_succ]; exact Nat.mod_mul_right_div_self _ _ _
        rw [← a1, ← a2, e1]
      rw [h1, Nat.testBit_eq_decide_div_mod_eq]
      have := Nat.mod_two_eq_zero_or_one (p.low / 2 ^ i)
      apply propext
      constructor
      · intro h; simp [h]
      · intro h; simp at h; omega
    have hcnt : popLoop 64 (p.word &&& ((1 <<< i) - 1)) = popBelow p.low i := by
      rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, word_mod (by omega)]
      have hlt : p.low % 2 ^ i < 2 ^ 64 :=
        Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos i))
          (Nat.pow_le_pow_right (by omega) (by omega))
      rw [popLoop_eq 64 _ 64 hlt (popBelow_le 64 _), popBelow_mod i 64 p.low (by omega)]
    rw [hcnt]
    by_cases hb : p.low.testBit i = false
    · rw [if_pos (hbit ▸ hb)]; simp [hb]
    · rw [if_neg (fun h => hb (hbit ▸ h))]
      simp only [Bool.not_eq_false] at hb
      simp [hb]
  · simp only [hi, ↓reduceIte]

/-- **The program's lookup reads the slot list** of the frame it packs. -/
theorem fLookupW_pack (slots : List Nat) (i : Nat) :
    fLookupW (fPack slots).word (fPack slots).entries (fPack slots).far i = slots.getD i 0 := by
  rw [fLookupW_eq, fLookup_pack]

/-- The mask word is a u64 and determines the low mask and the overflow bit. -/
theorem fPack_word_lt (slots : List Nat) : (fPack slots).word < 2 ^ 64 := by
  have h := maskLow_lt (slots.take 63)
  have hl : (slots.take 63).length ≤ 63 := by simp; omega
  have := Nat.pow_le_pow_right (show 0 < 2 by omega) hl
  unfold FPk.word fPack
  dsimp only
  split <;> omega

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
