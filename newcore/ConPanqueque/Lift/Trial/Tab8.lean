import ConPanqueque.Lift.Trial.Tab64Reset

/-!
# Trial: tables with 8-byte slots (`ITab`)

A slot is one word, 0 = empty: the high half is the hash of the entry, the low half its id.  What
the entry is about lies in a row elsewhere, so the table is a set of words: `Set8 C m d p cap A`.
`itab_grow_wp`: growth keeps the set.  Used by the level lists, the names, the bignums.
-/

namespace ConPanqueque.Lift.T8
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Model
open ConPanqueque.Lift.Trial ConPanqueque.Lift.Memo
open ConPanqueque.Lift.T64 (load_take_succ load_take_le load_zero)

variable {σ : Type}

/-! ### Slots -/

def s8 (b : W) (j : Nat) : W := b + BitVec.ofNat 64 (8 * j)

theorem s8_toNat {b : W} {j n : Nat} (hf : b.toNat + 8 * n < 2 ^ 64) (hj : j ≤ n) :
    (s8 b j).toNat = b.toNat + 8 * j := addK b (8 * j) (by omega)

theorem s8_zero (b : W) : s8 b 0 = b := by simp [s8]

theorem s8_add (b : W) (j k : Nat) : s8 b j + BitVec.ofNat 64 (8 * k) = s8 b (j + k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [s8, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem s8_succ (b : W) (j : Nat) : s8 b j + 8 = s8 b (j + 1) := s8_add b j 1

theorem s8_inj {b : W} {i j n : Nat} (hf : b.toNat + 8 * n < 2 ^ 64) (hi : i ≤ n) (hj : j ≤ n)
    (h : s8 b i = s8 b j) : i = j := by
  have h1 := congrArg BitVec.toNat h
  rw [s8_toNat hf hi, s8_toNat hf hj] at h1; omega

theorem s8_shift (b x : W) : b + x <<< (3 : Nat) = s8 b x.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [s8, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-- The home of a word: its top bits. -/
def home8 (bits : Nat) (x : W) : Nat := (x >>> (64 - bits)).toNat

theorem home8_lt {bits : Nat} (h : bits ≤ 64) (x : W) : home8 bits x < 2 ^ bits := by
  rw [home8, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show bits + (64 - bits) = 64 by omega]
  exact BitVec.isLt _

/-! ### The table in memory -/

def sw : Option W → W
  | none => 0
  | some x => x

structure Lay (C : Ctx) (d p : W) (cap : Nat) : Prop where
  cap_le : cap ≤ 28
  al : p.toNat % 8 = 0
  fits : p.toNat + 16 * 2 ^ cap < 2 ^ 64
  dom : ∀ a : W, a.toNat % 8 = 0 → p.toNat ≤ a.toNat → a.toNat < p.toNat + 16 * 2 ^ cap → C.dom a = true
  d_al : d.toNat % 8 = 0
  d_fits : d.toNat + 64 < 2 ^ 64
  d_dom : ∀ a : W, a.toNat % 8 = 0 → d.toNat ≤ a.toNat → a.toNat < d.toNat + 64 → C.dom a = true
  ap : Apart p.toNat (16 * 2 ^ cap) d.toNat 64

def Sides (p : W) (cap : Nat) (b nb : W) : Prop :=
  (b = p ∧ nb = s8 p (2 ^ cap)) ∨ (b = s8 p (2 ^ cap) ∧ nb = p)

theorem Sides.symm {p b nb : W} {cap : Nat} (h : Sides p cap b nb) : Sides p cap nb b := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inr ⟨h2, h1⟩
  · exact .inl ⟨h2, h1⟩

theorem Sides.facts {C : Ctx} {d p b nb : W} {cap : Nat} (h : Sides p cap b nb) (hL : Lay C d p cap) :
    b.toNat % 8 = 0 ∧ nb.toNat % 8 = 0 ∧ p.toNat ≤ b.toNat ∧ p.toNat ≤ nb.toNat ∧
      b.toNat + 8 * 2 ^ cap ≤ p.toNat + 16 * 2 ^ cap ∧
      nb.toNat + 8 * 2 ^ cap ≤ p.toNat + 16 * 2 ^ cap ∧
      (b.toNat + 8 * 2 ^ cap ≤ nb.toNat ∨ nb.toNat + 8 * 2 ^ cap ≤ b.toNat) := by
  have hf := hL.fits; have ha := hL.al
  have e := s8_toNat (b := p) (j := 2 ^ cap) (n := 2 ^ cap) (by omega) (Nat.le_refl _)
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- The words of the descriptor. -/
structure Desc (m : W → W) (d b nb : W) (bits cap ib n : Nat) : Prop where
  d0 : m d = b
  d1 : m (d + 8) = BitVec.ofNat 64 (64 - bits)
  d2 : m (d + 16) = s8 b (2 ^ bits)
  d3 : m (d + 24) = BitVec.ofNat 64 n
  d4 : m (d + 32) = BitVec.ofNat 64 (2 ^ (bits - 1))
  d5 : m (d + 40) = nb
  d6 : m (d + 48) = BitVec.ofNat 64 ib ||| BitVec.ofNat 64 cap <<< (8 : Nat)
  d7 : m (d + 56) = BitVec.ofNat 64 bits

structure Rep (C : Ctx) (m : W → W) (d p : W) (cap ib : Nat) (b nb : W) (bits : Nat)
    (slots : List (Option W)) : Prop where
  lo : 3 ≤ ib
  il : ib ≤ bits
  le : bits ≤ cap
  sides : Sides p cap b nb
  desc : Desc m d b nb bits cap ib (OA.load slots)
  len : slots.length = 2 ^ bits
  inv : OA.Inv id (home8 bits) slots
  key : ∀ (j : Nat) o, slots[j]? = some o → m (s8 b j) = sw o
  ne : ∀ j : Nat, slots[j]? ≠ some (some 0)
  z1 : ∀ j, 2 ^ bits ≤ j → j < 2 ^ cap → m (s8 b j) = 0
  z2 : ∀ j, j < 2 ^ cap → m (s8 nb j) = 0

/-- **The table is the set `A`** of nonzero words, and `n` is their number. -/
def Set8 (C : Ctx) (m : W → W) (d p : W) (cap : Nat) (A : W → Prop) (n : Nat) : Prop :=
  ∃ ib b nb bits slots, Rep C m d p cap ib b nb bits slots ∧ OA.load slots ≤ 2 ^ (bits - 1) ∧
    n = OA.load slots ∧ ∀ x, A x ↔ ∃ j : Nat, slots[j]? = some (some x)

/-- The words of the table. -/
def Own (d p : W) (cap : Nat) (a : W) : Prop :=
  (d.toNat ≤ a.toNat ∧ a.toNat < d.toNat + 64) ∨ (p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + 16 * 2 ^ cap)

/-- The step to the next slot. -/
theorem s8_next {b : W} {bits i : Nat} (hf : b.toNat + 8 * 2 ^ bits < 2 ^ 64) (hi : i < 2 ^ bits) :
    (s8 b i + 8 = s8 b (2 ^ bits) → b = s8 b (if i + 1 = 2 ^ bits then 0 else i + 1)) ∧
    (s8 b i + 8 ≠ s8 b (2 ^ bits) →
      s8 b i + 8 = s8 b (if i + 1 = 2 ^ bits then 0 else i + 1)) := by
  rw [s8_succ]
  refine ⟨fun he => ?_, fun he => ?_⟩
  · rw [ite_eq_left (s8_inj hf (by omega) (Nat.le_refl _) he)]; simp [s8]
  · rw [ite_eq_right (fun e => he (by rw [e]))]

section
variable {C : Ctx} {m : W → W} {d p b nb : W} {cap ib bits n k : Nat} {slots : List (Option W)}

theorem Rep.pows (h : Rep C m d p cap ib b nb bits slots) :
    2 ^ bits ≤ 2 ^ cap ∧ 2 ^ bits = 2 * 2 ^ (bits - 1) ∧ 0 < 2 ^ (bits - 1) := by
  have := h.lo; have := h.il
  exact ⟨Nat.pow_le_pow_right (by decide) h.le, by rw [← Nat.pow_succ']; congr 1; omega,
    Nat.two_pow_pos _⟩

theorem Lay.rd (hL : Lay C d p cap) (m : W → W) {k : Nat} (h1 : k % 8 = 0) (h2 : k < 64) :
    ld64 C m (d + BitVec.ofNat 64 k) = some (m (d + BitVec.ofNat 64 k)) := by
  have := hL.d_al; have := hL.d_fits
  have e := addK d k (by omega)
  rw [ld64, ite_eq_left (hL.d_dom _ (by omega) (by omega) (by omega))]

theorem Lay.rd0 (hL : Lay C d p cap) (m : W → W) : ld64 C m d = some (m d) := by
  have := hL.d_al; have := hL.d_fits
  rw [ld64, ite_eq_left (hL.d_dom _ (by omega) (by omega) (by omega))]

theorem Sides.slot (h : Sides p cap b nb) (hL : Lay C d p cap) {j : Nat} (hj : j < 2 ^ cap) :
    (s8 b j).toNat = b.toNat + 8 * j ∧ C.dom (s8 b j) = true := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := h.facts hL
  have hf := hL.fits
  have e1 := s8_toNat (b := b) (j := j) (n := 2 ^ cap) (by omega) (by omega)
  exact ⟨e1, hL.dom _ (by omega) (by omega) (by omega)⟩

theorem lt_len (h : Rep C m d p cap ib b nb bits slots) {j : Nat} {o} (hj : slots[j]? = some o) :
    j < 2 ^ bits := h.len ▸ (List.getElem?_eq_some_iff.mp hj).1

theorem Desc.congr {m' : W → W} (h : Desc m d b nb bits cap ib n) (hdf : d.toNat + 64 < 2 ^ 64)
    (e : ∀ a : W, d.toNat ≤ a.toNat → a.toNat < d.toNat + 64 → m' a = m a) :
    Desc m' d b nb bits cap ib n := by
  have q : ∀ j : Nat, j < 64 → m' (d + BitVec.ofNat 64 j) = m (d + BitVec.ofNat 64 j) := fun j hj => by
    have := addK d j (by omega); exact e _ (by omega) (by omega)
  exact ⟨(e d (by omega) (by omega)).trans h.d0, (q 8 (by decide)).trans h.d1, (q 16 (by decide)).trans h.d2,
    (q 24 (by decide)).trans h.d3, (q 32 (by decide)).trans h.d4, (q 40 (by decide)).trans h.d5,
    (q 48 (by decide)).trans h.d6, (q 56 (by decide)).trans h.d7⟩

end

/-! ### Growth -/

/-- The state of the move after `i` slots. -/
structure GInv (m0 m1 : W → W) (p : W) (cap bits : Nat) (b nb : W) (slots : List (Option W))
    (i : Nat) (sl : List (Option W)) (m : W → W) : Prop where
  len : sl.length = 2 ^ (bits + 1)
  inv : OA.Inv id (home8 (bits + 1)) sl
  load : OA.load sl = OA.load (slots.take i)
  mem : ∀ e, (∃ j : Nat, sl[j]? = some (some e)) ↔ ∃ j : Nat, j < i ∧ slots[j]? = some (some e)
  key : ∀ (j : Nat) o, sl[j]? = some o → m (s8 nb j) = sw o
  z : ∀ j, 2 ^ (bits + 1) ≤ j → j < 2 ^ cap → m (s8 nb j) = 0
  old0 : ∀ j, j < i → m (s8 b j) = 0
  old : ∀ j, i ≤ j → j < 2 ^ cap → m (s8 b j) = m0 (s8 b j)
  out : ∀ a : W, (a.toNat < p.toNat ∨ p.toNat + 16 * 2 ^ cap ≤ a.toNat) → m a = m1 a

section
variable {C : Ctx} {m0 m1 m m' : W → W} {d p b nb : W} {cap ib bits i : Nat}
  {slots sl : List (Option W)}

theorem GInv.skip (h : GInv m0 m1 p cap bits b nb slots i sl m)
    (ho : slots[i]? = some none) (hz : m (s8 b i) = 0) :
    GInv m0 m1 p cap bits b nb slots (i + 1) sl m :=
  { h with
    load := by rw [h.load, load_take_succ slots i none ho]; rfl
    mem := fun e => by
      rw [h.mem]
      constructor
      · rintro ⟨j, h1, h2⟩; exact ⟨j, by omega, h2⟩
      · rintro ⟨j, h1, h2⟩
        refine ⟨j, Decidable.byContradiction fun hc => ?_, h2⟩
        obtain rfl : j = i := by omega
        rw [ho] at h2; exact nomatch h2
    old0 := fun j hj => by
      by_cases e : j = i
      · rw [e]; exact hz
      · exact h.old0 j (by omega)
    old := fun j h1 h2 => h.old j (by omega) h2 }

theorem GInv.move (h : GInv m0 m1 p cap bits b nb slots i sl m) (hL : Lay C d p cap)
    (hS : Sides p cap b nb) (hle : bits + 1 ≤ cap) {e : W} (ho : slots[i]? = some (some e))
    (hi : i < 2 ^ bits) (hr : OA.load sl + 1 < sl.length) {j : Nat} (hj : sl[j]? = some none)
    (hput : OA.put id (home8 (bits + 1)) sl e = sl.set j (some e))
    (hnew : ∀ (j : Nat) y, sl[j]? = some (some y) → y ≠ e)
    (w1 : m' (s8 nb j) = e) (w3 : m' (s8 b i) = 0)
    (hk : ∀ a, a ≠ s8 nb j → a ≠ s8 b i → m' a = m a) :
    GInv m0 m1 p cap bits b nb slots (i + 1) (sl.set j (some e)) m' := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hS.facts hL
  have hpb : 2 ^ (bits + 1) ≤ 2 ^ cap := Nat.pow_le_pow_right (by decide) hle
  have hp1 : 2 ^ (bits + 1) = 2 * 2 ^ bits := Nat.pow_succ'
  have hjl : j < sl.length := (List.getElem?_eq_some_iff.mp hj).1
  have hjb : j < 2 ^ (bits + 1) := h.len ▸ hjl
  obtain ⟨n1, -⟩ := hS.symm.slot hL (j := j) (by omega)
  obtain ⟨o1, -⟩ := hS.slot hL (j := i) (by omega)
  have hnb : ∀ k, k < 2 ^ cap → k ≠ j → m' (s8 nb k) = m (s8 nb k) := fun k hk' hn => by
    obtain ⟨q1, -⟩ := hS.symm.slot hL hk'
    exact hk _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega))
  have hb : ∀ k, k < 2 ^ cap → k ≠ i → m' (s8 b k) = m (s8 b k) := fun k hk' hn => by
    obtain ⟨q1, -⟩ := hS.slot hL hk'
    exact hk _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega))
  obtain ⟨hI', -, hm⟩ := OA.put_inv h.inv e hr
  rw [hput] at hI' hm
  exact {
    len := by rw [List.length_set]; exact h.len
    inv := hI'
    load := by rw [OA.load_set_none sl j hj, h.load, load_take_succ slots i _ ho]; rfl
    mem := fun x => by
      rw [hm, h.mem]
      constructor
      · rintro (rfl | ⟨-, k, k1, k2⟩)
        · exact ⟨i, by omega, ho⟩
        · exact ⟨k, by omega, k2⟩
      · rintro ⟨k, k1, k2⟩
        by_cases e1 : k = i
        · subst e1; rw [ho] at k2
          exact .inl (Option.some.inj (Option.some.inj k2)).symm
        · obtain ⟨j', hj'⟩ := (h.mem x).mpr ⟨k, by omega, k2⟩
          exact .inr ⟨hnew j' x hj', k, by omega, k2⟩
    key := fun k o hk' => by
      by_cases e1 : j = k
      · subst e1
        rw [OA.get_set_self hjl] at hk'; obtain rfl := Option.some.inj hk'; exact w1
      · rw [OA.get_set_ne e1] at hk'
        have : k < 2 ^ (bits + 1) := h.len ▸ (List.getElem?_eq_some_iff.mp hk').1
        rw [hnb k (by omega) (Ne.symm e1)]; exact h.key k o hk'
    z := fun k k1 k2 => by rw [hnb k k2 (by omega)]; exact h.z k k1 k2
    old0 := fun k k1 => by
      by_cases e1 : k = i
      · rw [e1]; exact w3
      · rw [hb k (by omega) e1]; exact h.old0 k (by omega)
    old := fun k k1 k2 => by rw [hb k k2 (by omega)]; exact h.old k (by omega) k2
    out := fun a ha => by
      rw [hk _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega))]
      exact h.out a ha }

/-- After the last slot, whatever happened to the words given back. -/
theorem GInv.finish (h0 : Rep C m0 d p cap ib b nb bits slots) (hL : Lay C d p cap)
    (hle : bits + 1 ≤ cap) (hD : Desc m1 d nb b (bits + 1) cap ib (OA.load slots))
    (h : GInv m0 m1 p cap bits b nb slots (2 ^ bits) sl m)
    (hz : ∀ c, m c = 0 → m' c = 0)
    (ho : ∀ c : W, (c.toNat < b.toNat ∨ b.toNat + 8 * 2 ^ cap ≤ c.toNat) → m' c = m c) :
    Rep C m' d p cap ib nb b (bits + 1) sl ∧ OA.load sl = OA.load slots ∧
      ∀ x, (∃ j : Nat, sl[j]? = some (some x)) ↔ ∃ j : Nat, slots[j]? = some (some x) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := h0.sides.facts hL
  have hpb : 2 ^ (bits + 1) ≤ 2 ^ cap := Nat.pow_le_pow_right (by decide) hle
  obtain ⟨p1, p2, p3⟩ := h0.pows
  have hap := hL.ap; have hdf := hL.d_fits; have hf := hL.fits
  simp only [Apart] at hap
  have hl : OA.load sl = OA.load slots := by
    rw [h.load, List.take_of_length_le (by rw [h0.len]; exact Nat.le_refl _)]
  have nn : ∀ j, j < 2 ^ cap → m' (s8 nb j) = m (s8 nb j) := fun j hj => by
    obtain ⟨q1, -⟩ := h0.sides.symm.slot hL hj
    exact ho _ (by omega)
  have hin : ∀ (j : Nat) o, sl[j]? = some o → j < 2 ^ cap := fun j o hj => by
    have : j < 2 ^ (bits + 1) := h.len ▸ (List.getElem?_eq_some_iff.mp hj).1
    omega
  have hmem : ∀ x, (∃ j : Nat, sl[j]? = some (some x)) ↔ ∃ j : Nat, slots[j]? = some (some x) := fun x => by
    rw [h.mem]
    constructor
    · rintro ⟨j, -, hj⟩; exact ⟨j, hj⟩
    · rintro ⟨j, hj⟩; exact ⟨j, lt_len h0 hj, hj⟩
  exact ⟨{
    lo := h0.lo
    il := by have := h0.il; omega
    le := hle
    sides := h0.sides.symm
    desc := by
      rw [hl]
      exact hD.congr hdf fun a a1 a2 => (ho _ (by omega)).trans (h.out _ (by omega))
    len := h.len
    inv := h.inv
    key := fun j o hj => by rw [nn j (hin j o hj)]; exact h.key j o hj
    ne := fun j hj => by
      obtain ⟨i, hi⟩ := (hmem 0).mp ⟨j, hj⟩
      exact h0.ne i hi
    z1 := fun j j1 j2 => by rw [nn j j2]; exact h.z j j1 j2
    z2 := fun j hj => hz _ (by
      by_cases e : j < 2 ^ bits
      · exact h.old0 j e
      · rw [h.old j (by omega) hj]; exact h0.z1 j (by omega) hj) }, hl, hmem⟩

end

/-- **`itab_grow` keeps the set.** -/
theorem itab_grow_wp {C : Ctx} {X : MlS → W → St σ → Prop} (hX : ∀ s, X (nm [69, 114, 114]) 11 s)
    {s : St σ} {d p b nb : W} {cap ib bits : Nat} {slots : List (Option W)}
    (hL : Lay C d p cap) (h : Rep C s.mem d p cap ib b nb bits slots)
    (hload : OA.load slots ≤ 2 ^ (bits - 1)) (hf : DropOk s.ffi relName) :
    wp (Nm.l_itab_grow C d) (fun _ s' => SameF s.ffi s'.ffi ∧
      (∃ sl, Rep C s'.mem d p cap ib nb b (bits + 1) sl ∧ OA.load sl = OA.load slots ∧
        ∀ x, (∃ j : Nat, sl[j]? = some (some x)) ↔ ∃ j : Nat, slots[j]? = some (some x)) ∧
      ∀ a, ¬ Own d p cap a → s'.mem a = s.mem a) X s := by
  have h2 := h.lo; have h3 := h.il; have hc := h.le; have h28 := hL.cap_le
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := h.sides.facts hL
  obtain ⟨p1, p2, p3⟩ := h.pows
  have hap := hL.ap; have hda := hL.d_al; have hdf := hL.d_fits; have hpf := hL.fits
  simp only [Apart] at hap
  have h1w : (1 : W).toNat = 1 := rfl
  have h4w : (3 : W).toNat = 3 := rfl
  have hbits : (BitVec.ofNat 64 bits + 1).toNat = bits + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1w]; omega
  have e6 : s.mem (d + 48) >>> (8 : Nat) = BitVec.ofNat 64 cap := by
    have k : ∀ i, i < 29 → ∀ c, c < 29 →
        (BitVec.ofNat 64 i ||| BitVec.ofNat 64 c <<< (8 : Nat)) >>> (8 : Nat) = BitVec.ofNat 64 c := by
      decide
    rw [h.desc.d6]; exact k ib (by omega) cap (by omega)
  have rd := fun (m : W → W) (k : Nat) h1 h2 => hL.rd m (k := k) h1 h2
  have D : ∀ k : Nat, k % 8 = 0 → k < 64 → C.dom (d + BitVec.ofNat 64 k) = true := fun k k1 k2 => by
    have := addK d k (by omega); exact hL.d_dom _ (by omega) (by omega) (by omega)
  have D0 : C.dom d = true := hL.d_dom _ (by omega) (by omega) (by omega)
  show wp (Nm.s_itab_grow C d).1 _ _ _
  dsimp only [Nm.s_itab_grow]
  refine wp_ev (rd _ 56 (by decide) (by decide)) (wp_ev (rd _ 48 (by decide) (by decide)) ?_)
  rw [show s.mem (d + BitVec.ofNat 64 56) = BitVec.ofNat 64 bits from h.desc.d7,
    show s.mem (d + BitVec.ofNat 64 48) >>> (8 : Nat) = BitVec.ofNat 64 cap from e6]
  refine wp_ite (fun _ => wp_throw (hX _)) fun hle => ?_
  have hlt : bits + 1 ≤ cap := by
    have := hle; rw [BitVec.lt_def, hbits, BitVec.toNat_ofNat] at this; omega
  have hp1 : 2 ^ (bits + 1) = 2 * 2 ^ bits := Nat.pow_succ'
  have hpc : 2 ^ (bits + 1) ≤ 2 ^ cap := Nat.pow_le_pow_right (by decide) hlt
  refine wp_ev (hL.rd0 _) (wp_ev (rd _ 16 (by decide) (by decide)) (wp_ev (rd _ 40 (by decide) (by decide)) ?_))
  rw [h.desc.d0, show s.mem (d + BitVec.ofNat 64 16) = _ from h.desc.d2, show s.mem (d + BitVec.ofNat 64 40) = _ from h.desc.d5]
  have hb5 : (BitVec.ofNat 64 bits + 1 + 3).toNat = bits + 4 := by
    rw [BitVec.toNat_add, hbits, h4w]; omega
  have hb1 : (BitVec.ofNat 64 bits + 1 - 1).toNat = bits := by
    rw [BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  have hsh : (64 - (BitVec.ofNat 64 bits + 1)).toNat = 64 - (bits + 1) := by
    rw [BitVec.toNat_sub, hbits, show (64 : W).toNat = 64 from rfl]; omega
  rw [hb5, hb1, ite_eq_left (by omega), ite_eq_left (by omega)]
  have k16 : nb + (1 : W) <<< (bits + 4) = s8 nb (2 ^ (bits + 1)) := by
    have hp3 : 2 ^ (bits + 4) = 8 * 2 ^ (bits + 1) := by
      rw [show bits + 4 = (bits + 1) + 3 by omega, Nat.pow_add, Nat.mul_comm]
    apply BitVec.eq_of_toNat_eq
    rw [s8, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, h1w,
      Nat.one_shiftLeft, hp3, BitVec.toNat_ofNat]
  rw [k16]
  refine wp_st64 D0 (wp_st64 (D 40 (by decide) (by decide)) (wp_st64 (D 8 (by decide) (by decide))
    (wp_st64 (D 16 (by decide) (by decide)) (wp_st64 (D 32 (by decide) (by decide))
    (wp_st64 (D 56 (by decide) (by decide)) ?_)))))
  dsimp only
  generalize hm1 : upd1 _ (d + 56) _ = m1
  have hD : Desc m1 d nb b (bits + 1) cap ib (OA.load slots) := by
    have up : ∀ (m : W → W) (a w c : W), upd1 m a w c = if c.toNat = a.toNat then w else m c :=
      fun m a w c => by simp only [upd1, BitVec.toNat_inj]
    have d8 : (d + 8).toNat = d.toNat + 8 := addK d 8 (by omega)
    have d16 : (d + 16).toNat = d.toNat + 16 := addK d 16 (by omega)
    have d24 : (d + 24).toNat = d.toNat + 24 := addK d 24 (by omega)
    have d32 : (d + 32).toNat = d.toNat + 32 := addK d 32 (by omega)
    have d40 : (d + 40).toNat = d.toNat + 40 := addK d 40 (by omega)
    have d48 : (d + 48).toNat = d.toNat + 48 := addK d 48 (by omega)
    have d56 : (d + 56).toNat = d.toNat + 56 := addK d 56 (by omega)
    have k8 : 64 - (BitVec.ofNat 64 bits + 1) = BitVec.ofNat 64 (64 - (bits + 1)) := by
      apply BitVec.eq_of_toNat_eq; rw [hsh, BitVec.toNat_ofNat]; omega
    have k32 : (1 : W) <<< bits = BitVec.ofNat 64 (2 ^ (bits + 1 - 1)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, h1w, Nat.one_shiftLeft, BitVec.toNat_ofNat, Nat.add_sub_cancel]
    have k56 : BitVec.ofNat 64 bits + 1 = BitVec.ofNat 64 (bits + 1) := by
      apply BitVec.eq_of_toNat_eq; rw [hbits, BitVec.toNat_ofNat]; omega
    rw [k8, k32, k56] at hm1
    have r3 := h.desc.d3; have r6 := h.desc.d6
    subst hm1
    constructor <;> simp only [up, d8, d16, d24, d32, d40, d48, d56] <;> simp <;>
      first | exact r3 | exact r6
  have qo : ∀ a : W, (a.toNat < d.toNat ∨ d.toNat + 64 ≤ a.toNat) → m1 a = s.mem a := fun a ha => by
    have k : ∀ j : Nat, j < 64 → a ≠ d + BitVec.ofNat 64 j := fun j hj =>
      ne_of_toNat (by rw [addK d j (by omega)]; omega)
    subst hm1
    exact (upd1_ne _ _ (k 56 (by decide))).trans ((upd1_ne _ _ (k 32 (by decide))).trans
      ((upd1_ne _ _ (k 16 (by decide))).trans ((upd1_ne _ _ (k 8 (by decide))).trans
      ((upd1_ne _ _ (k 40 (by decide))).trans (upd1_ne _ _ (ne_of_toNat (by omega)))))))
  clear hm1
  generalize hshv : 64 - (BitVec.ofNat 64 bits + 1) = sh at hsh ⊢
  generalize BitVec.ofNat 64 bits + 1 = b1
  -- the loop over the old slots
  refine wp_retS (wp_seqM (fun vs s' => vs = [s8 b (2 ^ bits), sh, s8 nb (2 ^ (bits + 1)), nb,
      s8 b (2 ^ bits), b, b1, d] ∧ SameF s.ffi s'.ffi ∧
      ∃ sl, GInv s.mem m1 p cap bits b nb slots (2 ^ bits) sl s'.mem) ?_ ?_)
  · refine wp_while (fun vs s' => ∃ i sl, i ≤ 2 ^ bits ∧ vs = [s8 b i, sh, s8 nb (2 ^ (bits + 1)), nb,
        s8 b (2 ^ bits), b, b1, d] ∧ SameF s.ffi s'.ffi ∧
        GInv s.mem m1 p cap bits b nb slots i sl s'.mem) ?_
      ⟨0, List.replicate (2 ^ (bits + 1)) none, Nat.zero_le _, by rw [s8_zero], SameF.refl _, ?_⟩
    · rintro vs ⟨m, c, f⟩ ⟨i, sl, hi, rfl, hff, G⟩
      have hff : SameF s.ffi f := hff
      have G : GInv s.mem m1 p cap bits b nb slots i sl m := G
      have si := s8_toNat (b := b) (j := i) (n := 2 ^ cap) (by omega) (by omega)
      have sN := s8_toNat (b := b) (j := 2 ^ bits) (n := 2 ^ cap) (by omega) (by omega)
      refine ⟨_, rfl, fun h0 => ?_, fun h1 => ?_⟩
      · have : ¬ s8 b i < s8 b (2 ^ bits) := b2w.mp h0
        rw [BitVec.lt_def, si, sN] at this
        obtain rfl : i = 2 ^ bits := by omega
        exact ⟨rfl, hff, sl, G⟩
      have hlt' : s8 b i < s8 b (2 ^ bits) := Decidable.byContradiction fun hn => h1 (b2w.mpr hn)
      rw [BitVec.lt_def, si, sN] at hlt'
      have hib : i < 2 ^ bits := by omega
      obtain ⟨o1, od1⟩ := h.sides.slot hL (j := i) (by omega)
      obtain ⟨o, ho⟩ := OA.get_in (slots := slots) (j := i) (by rw [h.len]; exact hib)
      have hmi : m (s8 b i) = sw o := (G.old i (Nat.le_refl _) (by omega)).trans (h.key i o ho)
      refine wp_ev (a := sw o) (by show ld64 C m (s8 b i) = _; rw [ld64, ite_eq_left od1, hmi]) ?_
      refine wp_popS (wp_seqM (fun vs s' => vs = [sw o, s8 b i, sh, s8 nb (2 ^ (bits + 1)), nb,
        s8 b (2 ^ bits), b, b1, d] ∧ SameF s.ffi s'.ffi ∧
        ∃ sl, GInv s.mem m1 p cap bits b nb slots (i + 1) sl s'.mem) ?_ ?_)
      · cases o with
        | none => exact wp_ite (fun _ => wp_pure ⟨rfl, hff, sl, G.skip ho hmi⟩) fun hn => absurd rfl hn
        | some e =>
          have he : e ≠ 0 := fun e0 => h.ne i (e0 ▸ ho)
          refine wp_ite (fun hn => absurd hn he) fun _ => ?_
          refine wp_ite (fun _ => ?_) fun hn => absurd (by show sh.toNat < 64; rw [hsh]; omega) hn
          have hnew : ∀ (j : Nat) y, sl[j]? = some (some y) → y ≠ e := fun j y hy hk => by
            obtain ⟨j', j1, j2⟩ := (G.mem y).mp ⟨j, hy⟩
            have := h.inv.uniq j' i y e j2 ho hk; omega
          have hroom : OA.load sl + 1 < sl.length := by
            have := load_take_le slots i; rw [G.load, G.len]; omega
          have hstart : nb + e >>> sh.toNat <<< (3 : Nat) =
              s8 nb (home8 (bits + 1) e) := by rw [s8_shift, hsh]; rfl
          refine wp_popS (wp_seqM (fun vs s' => ∃ j, sl[j]? = some none ∧
            OA.put id (home8 (bits + 1)) sl e = sl.set j (some e) ∧
            vs = [s8 nb j, e, s8 b i, sh, s8 nb (2 ^ (bits + 1)), nb, s8 b (2 ^ bits), b, b1, d] ∧
            s'.mem = m ∧ s'.ffi = f) ?_ ?_)
          · show wp (PM.while _ _ ((nb + e >>> sh.toNat <<< (3 : Nat)) :: _)) _ _ _
            rw [hstart]
            refine wp_probeC G.inv e (fun j => [s8 nb j, e, s8 b i, sh, s8 nb (2 ^ (bits + 1)), nb,
              s8 b (2 ^ bits), b, b1, d]) (fun s' => s'.mem = m ∧ s'.ffi = f) ?_ ⟨rfl, rfl⟩
            rintro j o' ⟨m2, c2, f2⟩ ⟨hm2, hf2⟩ ho' hp
            obtain rfl : m2 = m := hm2
            obtain rfl : f2 = f := hf2
            have G : GInv s.mem m1 p cap bits b nb slots i sl m2 := G
            have hj : j < 2 ^ (bits + 1) := G.len ▸ (List.getElem?_eq_some_iff.mp ho').1
            obtain ⟨n1, nd1⟩ := h.sides.symm.slot hL (j := j) (by omega)
            refine ⟨sw o', by show ld64 C m2 (s8 nb j) = _; rw [ld64, ite_eq_left nd1, G.key j o' ho'],
              fun hz => ?_, fun hn => ?_⟩
            · cases o' with
              | some y => exact absurd hz (fun e0 => by obtain ⟨j', -, j2⟩ := (G.mem y).mp ⟨j, ho'⟩; exact h.ne j' (e0 ▸ j2))
              | none =>
                exact ⟨j, ho', by
                  have hp := hp fun _ e => nomatch e
                  unfold OA.put; simp only [id_eq]; rw [hp], rfl, rfl, rfl⟩
            · cases o' with
              | none => exact absurd rfl hn
              | some y =>
                obtain ⟨x1, x2⟩ := s8_next (b := nb) (bits := bits + 1) (i := j) (by omega) hj
                refine wp_ite (fun hq => wp_pure ?_) fun hq => wp_pure ?_
                · exact ⟨by rw [G.len]; exact congrArg (fun z => [z, e, s8 b i, sh,
                    s8 nb (2 ^ (bits + 1)), nb, s8 b (2 ^ bits), b, b1, d]) (x1 hq), ⟨rfl, rfl⟩, y, rfl, hnew j y ho'⟩
                · exact ⟨by rw [G.len]; exact congrArg (fun z => [z, e, s8 b i, sh,
                    s8 nb (2 ^ (bits + 1)), nb, s8 b (2 ^ bits), b, b1, d]) (x2 hq), ⟨rfl, rfl⟩, y, rfl, hnew j y ho'⟩
          · rintro _ ⟨m2, c2, f2⟩ ⟨j, hj, hput, rfl, hm2, hf2⟩
            obtain rfl : m2 = m := hm2
            obtain rfl : f2 = f := hf2
            have G : GInv s.mem m1 p cap bits b nb slots i sl m2 := G
            have hjb : j < 2 ^ (bits + 1) := G.len ▸ (List.getElem?_eq_some_iff.mp hj).1
            obtain ⟨n1, nd1⟩ := h.sides.symm.slot hL (j := j) (by omega)
            have n13 : s8 b i ≠ s8 nb j := ne_of_toNat (by omega)
            refine wp_st64 nd1 (wp_st64 od1 (wp_pure
              ⟨rfl, hff, _, G.move hL h.sides hlt ho hib hroom hj hput hnew ?_ ?_ ?_⟩))
            · show upd1 (upd1 m2 (s8 nb j) e) (s8 b i) 0 (s8 nb j) = _
              rw [upd1_ne _ _ n13.symm, upd1_self]
            · exact upd1_self _ _ _
            · intro a a1 a3
              show upd1 (upd1 m2 (s8 nb j) e) (s8 b i) 0 a = _
              rw [upd1_ne _ _ a3, upd1_ne _ _ a1]
      · rintro _ s' ⟨rfl, hf', sl', G'⟩
        exact wp_pure ⟨i + 1, sl', hib, congrArg (fun z => [z, sh, s8 nb (2 ^ (bits + 1)), nb,
          s8 b (2 ^ bits), b, b1, d]) (s8_succ b i), hf', G'⟩
    · -- nothing moved
      have hin : ∀ j, j < 2 ^ cap → m1 (s8 nb j) = 0 ∧ m1 (s8 b j) = s.mem (s8 b j) := fun j hj => by
        obtain ⟨q1, -⟩ := h.sides.symm.slot hL hj
        obtain ⟨q3, -⟩ := h.sides.slot hL hj
        exact ⟨(qo _ (by omega)).trans (h.z2 j hj), qo _ (by omega)⟩
      exact {
        len := List.length_replicate
        inv := OA.Inv.empty (Nat.two_pow_pos _) fun k => home8_lt (by omega) k
        load := by rw [OA.load_replicate]; rfl
        mem := fun e => ⟨fun ⟨j, hj⟩ => absurd hj OA.replicate_get, fun ⟨j, hj, _⟩ => by omega⟩
        key := fun j o hj => by
          have hl := (List.getElem?_eq_some_iff.mp hj).1
          rw [List.length_replicate] at hl
          obtain rfl : o = none := (List.mem_replicate.mp (List.mem_of_getElem? hj)).2
          exact (hin j (by omega)).1
        z := fun j j1 j2 => (hin j j2).1
        old0 := fun j hj => by omega
        old := fun j _ hj => (hin j hj).2
        out := fun a _ => rfl }
  · rintro _ ⟨m, c, f⟩ ⟨rfl, hff, sl, G⟩
    have hff : SameF s.ffi f := hff
    have G : GInv s.mem m1 p cap bits b nb slots (2 ^ bits) sl m := G
    have out : ∀ m' : W → W, (∀ c : W, (c.toNat < b.toNat ∨ b.toNat + 8 * 2 ^ cap ≤ c.toNat) → m' c = m c) →
        ∀ a, ¬ Own d p cap a → m' a = s.mem a := fun m' hm a ha => by
      simp only [Own, not_or] at ha
      rw [hm a (by omega), G.out a (by omega), qo a (by omega)]
    refine wp_seqS (wp_ite (fun _ => ?_) fun _ => wp_pure (wp_pure ⟨hff,
      ⟨_, G.finish h hL hlt hD (fun _ h => h) (fun _ _ => rfl)⟩, out m fun _ _ => rfl⟩))
    have sN := s8_toNat (b := b) (j := 2 ^ bits) (n := 2 ^ cap) (by omega) (by omega)
    have hlen : (s8 b (2 ^ bits) - b).toNat = 8 * 2 ^ bits := by rw [BitVec.toNat_sub, sN]; omega
    refine wp_call_drop (hf.same hff) ?_ fun m' f' hf' hz ho => wp_pure (wp_pure ⟨hff.trans hf', ?_⟩)
    · show MapB C b (s8 b (2 ^ bits) - b).toNat
      rw [hlen]
      refine ⟨by omega, fun x x1 x2 => ?_⟩
      have := align8_toNat x
      exact hL.dom _ (by omega) (by omega) (by omega)
    · have ho' : ∀ c : W, (c.toNat < b.toNat ∨ b.toNat + 8 * 2 ^ cap ≤ c.toNat) → m' c = m c :=
        fun c hc => ho c fun x (x1 : b.toNat ≤ x.toNat)
          (x2 : x.toNat < b.toNat + (s8 b (2 ^ bits) - b).toNat) e => by
            have := align8_toNat x; rw [e] at this; omega
      exact ⟨⟨_, G.finish h hL hlt hD hz ho'⟩, out m' ho'⟩

/-! ### Clearing -/

/-- The clearing loop, 64 bytes a round; `loc p`: the variables with the pointer at `p`. -/
theorem wp_clearL {C : Ctx} {s : St σ} {b : W} {N : Nat} {cond : List W → St σ → Option W}
    {body : List W → PM σ SR} (loc : W → List W) {X : MlS → W → St σ → Prop} {Q : SR → St σ → Prop}
    (hcond : ∀ p s, cond (loc p) s = some (if p < s8 b (8 * N) then 1 else 0))
    (hbody : ∀ p, body (loc p) = PM.upd (fun m => st64 C m p 0) (PM.upd (fun m => st64 C m (p + 8) 0)
      (PM.upd (fun m => st64 C m (p + 16) 0) (PM.upd (fun m => st64 C m (p + 24) 0)
      (PM.upd (fun m => st64 C m (p + 32) 0) (PM.upd (fun m => st64 C m (p + 40) 0)
      (PM.upd (fun m => st64 C m (p + 48) 0) (PM.upd (fun m => st64 C m (p + 56) 0)
        (PM.pure (SR.norm (loc (p + 64))))))))))))
    (hal : b.toNat % 8 = 0) (hfit : b.toNat + 8 * (8 * N) < 2 ^ 64)
    (hdom : ∀ a : W, a.toNat % 8 = 0 → b.toNat ≤ a.toNat → a.toNat < b.toNat + 64 * N → C.dom a = true)
    (hQ : ∀ (m : W → W) c, (∀ a : W, a.toNat % 8 = 0 → b.toNat ≤ a.toNat → a.toNat < b.toNat + 64 * N → m a = 0) →
      (∀ a : W, (a.toNat < b.toNat ∨ b.toNat + 64 * N ≤ a.toNat) → m a = s.mem a) →
      Q (SR.norm (loc (s8 b (8 * N)))) ⟨m, c, s.ffi⟩) :
    wp (PM.while cond body (loc b)) Q X s := by
  refine wp_while (fun vs s' => ∃ i, i ≤ N ∧ vs = loc (s8 b (8 * i)) ∧ s'.ffi = s.ffi ∧
    (∀ a : W, a.toNat % 8 = 0 → b.toNat ≤ a.toNat → a.toNat < b.toNat + 64 * i → s'.mem a = 0) ∧
    ∀ a : W, (a.toNat < b.toNat ∨ b.toNat + 64 * N ≤ a.toNat) → s'.mem a = s.mem a) ?_
    ⟨0, Nat.zero_le _, by rw [Nat.mul_zero, s8_zero], rfl, fun a _ _ _ => by omega, fun _ _ => rfl⟩
  rintro vs ⟨m, c, f⟩ ⟨i, hi, rfl, hfi, hz, ho⟩
  obtain rfl : f = s.ffi := hfi
  have hz : ∀ a : W, a.toNat % 8 = 0 → b.toNat ≤ a.toNat → a.toNat < b.toNat + 64 * i → m a = 0 := hz
  have ho : ∀ a : W, (a.toNat < b.toNat ∨ b.toNat + 64 * N ≤ a.toNat) → m a = s.mem a := ho
  have si := s8_toNat (b := b) (j := 8 * i) hfit (by omega)
  have sN := s8_toNat (b := b) (j := 8 * N) hfit (Nat.le_refl _)
  refine ⟨_, hcond _ _, fun h0 => ?_, fun h1 => ?_⟩
  · have : ¬ s8 b (8 * i) < s8 b (8 * N) := b2w.mp h0
    rw [BitVec.lt_def, si, sN] at this
    obtain rfl : i = N := by omega
    exact hQ m c hz ho
  · have : s8 b (8 * i) < s8 b (8 * N) := Decidable.byContradiction fun hn => h1 (b2w.mpr hn)
    rw [BitVec.lt_def, si, sN] at this
    rw [hbody]
    refine wp_clear8 (p := s8 b (8 * i)) (by omega) (by omega)
      (fun a a1 a2 a3 => hdom a a1 (by omega) (by omega)) fun m' z1 z2 => wp_pure ?_
    have z2 : ∀ a : W, _ → m' a = m a := z2
    refine ⟨i + 1, by omega, congrArg (fun z => SR.norm (loc z)) (s8_add b (8 * i) 8) |> SR.norm.inj, rfl,
      fun a a1 a2 a3 => ?_, fun a ha => ?_⟩
    · show m' a = 0
      by_cases hb : a.toNat < (s8 b (8 * i)).toNat
      · rw [z2 a (.inl hb)]; exact hz a a1 a2 (by omega)
      · exact z1 a a1 (by omega) (by omega)
    · show m' a = s.mem a
      rw [z2 a (by omega)]; exact ho a ha

/-- An empty table. -/
theorem Rep.empty {C : Ctx} {m : W → W} {d p b nb : W} {cap ib bits : Nat} (hL : Lay C d p cap)
    (h2 : 3 ≤ ib) (h3 : ib ≤ bits) (hc : bits ≤ cap) (hS : Sides p cap b nb)
    (hD : Desc m d b nb bits cap ib 0) (z1 : ∀ j, j < 2 ^ cap → m (s8 b j) = 0)
    (z2 : ∀ j, j < 2 ^ cap → m (s8 nb j) = 0) :
    Rep C m d p cap ib b nb bits (List.replicate (2 ^ bits) none) := by
  have h28 := hL.cap_le
  have hp : 2 ^ bits ≤ 2 ^ cap := Nat.pow_le_pow_right (by decide) hc
  exact {
    lo := h2
    il := h3
    le := hc
    sides := hS
    desc := by rw [OA.load_replicate]; exact hD
    len := List.length_replicate
    inv := OA.Inv.empty (Nat.two_pow_pos _) fun k => home8_lt (by omega) k
    key := fun j o hj => by
      have hl := (List.getElem?_eq_some_iff.mp hj).1
      rw [List.length_replicate] at hl
      obtain rfl : o = none := (List.mem_replicate.mp (List.mem_of_getElem? hj)).2
      exact z1 j (by omega)
    ne := fun j hj => absurd hj OA.replicate_get
    z1 := fun j _ hj => z1 j hj
    z2 := z2 }

section
variable {m : W → W} {d b nb : W} {bits cap ib n k : Nat}

theorem Desc.zero (h : Desc m d b nb bits cap ib n) (hdf : d.toNat + 64 < 2 ^ 64) :
    Desc (upd1 m (d + 24) 0) d b nb bits cap ib 0 := by
  have q : ∀ j : Nat, j < 64 → j ≠ 24 → upd1 m (d + 24) 0 (d + BitVec.ofNat 64 j) = m (d + BitVec.ofNat 64 j) :=
    fun j hj hn => by
      have := addK d j (by omega); have := addK d 24 (by omega)
      exact upd1_ne _ _ (ne_of_toNat (by
        show (d + BitVec.ofNat 64 j).toNat ≠ (d + BitVec.ofNat 64 24).toNat; omega))
  have q0 : upd1 m (d + 24) 0 d = m d := upd1_ne _ _ (ne_of_toNat (by
    have := addK d 24 (by omega); show d.toNat ≠ (d + BitVec.ofNat 64 24).toNat; omega))
  exact ⟨q0.trans h.d0, (q 8 (by decide) (by decide)).trans h.d1, (q 16 (by decide) (by decide)).trans h.d2,
    upd1_self _ _ _, (q 32 (by decide) (by decide)).trans h.d4, (q 40 (by decide) (by decide)).trans h.d5,
    (q 48 (by decide) (by decide)).trans h.d6, (q 56 (by decide) (by decide)).trans h.d7⟩

theorem Desc.size (h : Desc m d b nb bits cap ib n) (hdf : d.toNat + 64 < 2 ^ 64) (h28 : k ≤ 28)
    (h1 : 1 ≤ k) :
    Desc (upd1 (upd1 (upd1 (upd1 m (d + 8) (64 - BitVec.ofNat 64 k)) (d + 16) (b + (1 : W) <<< (k + 3)))
        (d + 32) ((1 : W) <<< (k - 1))) (d + 56) (BitVec.ofNat 64 k)) d b nb k cap ib n ∧
      ∀ a : W, (a.toNat < d.toNat ∨ d.toNat + 64 ≤ a.toNat) →
        upd1 (upd1 (upd1 (upd1 m (d + 8) (64 - BitVec.ofNat 64 k)) (d + 16) (b + (1 : W) <<< (k + 3)))
          (d + 32) ((1 : W) <<< (k - 1))) (d + 56) (BitVec.ofNat 64 k) a = m a := by
  have h1w : (1 : W).toNat = 1 := rfl
  have hkk : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
  have k8 : 64 - BitVec.ofNat 64 k = BitVec.ofNat 64 (64 - k) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hkk, show (64 : W).toNat = 64 from rfl, BitVec.toNat_ofNat]; omega
  have k16 : b + (1 : W) <<< (k + 3) = s8 b (2 ^ k) := by
    have hp3 : 2 ^ (k + 3) = 8 * 2 ^ k := by rw [Nat.pow_add, Nat.mul_comm]
    apply BitVec.eq_of_toNat_eq
    rw [s8, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, h1w, Nat.one_shiftLeft, hp3,
      BitVec.toNat_ofNat]
  have k32 : (1 : W) <<< (k - 1) = BitVec.ofNat 64 (2 ^ (k - 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, h1w, Nat.one_shiftLeft, BitVec.toNat_ofNat]
  rw [k8, k16, k32]
  have up : ∀ (m : W → W) (a w c : W), upd1 m a w c = if c.toNat = a.toNat then w else m c :=
    fun m a w c => by simp only [upd1, BitVec.toNat_inj]
  have d8 : (d + 8).toNat = d.toNat + 8 := addK d 8 (by omega)
  have d16 : (d + 16).toNat = d.toNat + 16 := addK d 16 (by omega)
  have d24 : (d + 24).toNat = d.toNat + 24 := addK d 24 (by omega)
  have d32 : (d + 32).toNat = d.toNat + 32 := addK d 32 (by omega)
  have d40 : (d + 40).toNat = d.toNat + 40 := addK d 40 (by omega)
  have d48 : (d + 48).toNat = d.toNat + 48 := addK d 48 (by omega)
  have d56 : (d + 56).toNat = d.toNat + 56 := addK d 56 (by omega)
  obtain ⟨r0, -, -, r3, -, r5, r6, -⟩ := h
  refine ⟨?_, fun a ha => ?_⟩
  · constructor <;> simp only [up, d8, d16, d24, d32, d40, d48, d56] <;> simp <;>
      first | exact r0 | exact r3 | exact r5 | exact r6
  · rw [upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)),
      upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega))]

end

/-- **`tab_clear(d, keep, 3)` empties a table.** -/
theorem tab_clear_wp {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} {d p b nb keep : W} {cap ib bits : Nat}
    {slots : List (Option W)} (hL : Lay C d p cap) (h : Rep C s.mem d p cap ib b nb bits slots)
    (hf : DropOk s.ffi relName) :
    wp (Nm.l_tab_clear C d keep 3) (fun _ s' => SameF s.ffi s'.ffi ∧
      (∃ bits' slots', Rep C s'.mem d p cap ib b nb bits' slots' ∧ OA.load slots' = 0) ∧
      ∀ a, ¬ Own d p cap a → s'.mem a = s.mem a) X s := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := h.sides.facts hL
  obtain ⟨p1, p2, p3⟩ := h.pows
  have h2 := h.lo; have h3 := h.il; have hc := h.le; have h28 := hL.cap_le
  have hap := hL.ap; have hda := hL.d_al; have hdf := hL.d_fits; have hpf := hL.fits
  simp only [Apart] at hap
  have hll := OA.load_le slots
  rw [h.len] at hll
  have hp28 : 2 ^ cap ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) h28
  have D : ∀ j : Nat, j % 8 = 0 → j < 64 → C.dom (d + BitVec.ofNat 64 j) = true := fun j j1 j2 => by
    have := addK d j (by omega); exact hL.d_dom _ (by omega) (by omega) (by omega)
  show wp (Nm.s_tab_clear C d keep 3).1 _ _ _
  dsimp only [Nm.s_tab_clear]
  refine wp_ev ((hL.rd s.mem (k := 24) (by decide) (by decide)).trans (congrArg some h.desc.d3)) ?_
  refine wp_ite (fun h0 => wp_pure ?_) fun _ => ?_
  · have : OA.load slots = 0 := by
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, show (0 : W).toNat = 0 from rfl] at this; omega
    exact ⟨SameF.refl _, ⟨bits, slots, h, this⟩, fun _ _ => rfl⟩
  refine wp_ev ((hL.rd0 s.mem).trans (congrArg some h.desc.d0))
    (wp_ev ((hL.rd s.mem (k := 16) (by decide) (by decide)).trans (congrArg some h.desc.d2)) ?_)
  obtain ⟨N, hN⟩ : ∃ N, 2 ^ bits = 8 * N := ⟨2 ^ (bits - 3), by
    rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]; congr 1; omega⟩
  rw [ite_eq_right (show ¬ (3 : W) = 4 by decide)]
  refine wp_retS (wp_seqM (fun vs s' => vs = [b, d, keep, 3] ∧ SameF s.ffi s'.ffi ∧
    (∀ a : W, a.toNat % 8 = 0 → b.toNat ≤ a.toNat → a.toNat < b.toNat + 8 * 2 ^ cap → s'.mem a = 0) ∧
    ∀ a : W, (a.toNat < b.toNat ∨ b.toNat + 8 * 2 ^ cap ≤ a.toNat) → s'.mem a = s.mem a) ?_ ?_)
  · rw [hN]
    refine wp_popS (wp_seqS (wp_clearL (fun q => [s8 b (8 * N), q, b, d, keep, 3]) (fun _ _ => rfl)
      (fun _ => rfl) f1 (by omega) (fun a a1 a2 a3 => hL.dom a a1 (by omega) (by omega)) fun m c hz ho => ?_))
    have z1 : ∀ a : W, a.toNat % 8 = 0 → b.toNat ≤ a.toNat → a.toNat < b.toNat + 8 * 2 ^ cap → m a = 0 :=
      fun a a1 a2 a3 => by
        by_cases hb : a.toNat < b.toNat + 64 * N
        · exact hz a a1 a2 hb
        · have e : a = s8 b ((a.toNat - b.toNat) / 8) := BitVec.eq_of_toNat_eq (by
            rw [s8_toNat (n := 2 ^ cap) (by omega) (by omega)]; omega)
          rw [ho a (by omega), e]; exact h.z1 _ (by omega) (by omega)
    have o1 : ∀ a : W, (a.toNat < b.toNat ∨ b.toNat + 8 * 2 ^ cap ≤ a.toNat) → m a = s.mem a :=
      fun a ha => ho a (by omega)
    refine wp_ite (fun _ => ?_) fun _ => wp_pure ⟨rfl, SameF.refl _, z1, o1⟩
    have sN := s8_toNat (b := b) (j := 8 * N) (n := 2 ^ cap) (by omega) (by omega)
    have hlen : (s8 b (8 * N) - b).toNat = 64 * N := by rw [BitVec.toNat_sub, sN]; omega
    refine wp_call_drop (s := ⟨m, c, s.ffi⟩) hf ?_ fun m' f' hf' hz' ho' => wp_pure ⟨rfl, hf',
      fun a a1 a2 a3 => hz' _ (z1 a a1 a2 a3), fun a ha => ?_⟩
    · show MapB C b (s8 b (8 * N) - b).toNat
      rw [hlen]
      refine ⟨by omega, fun x x1 x2 => ?_⟩
      have := align8_toNat x
      exact hL.dom _ (by omega) (by omega) (by omega)
    · refine (ho' a fun x (x1 : b.toNat ≤ x.toNat) (x2 : x.toNat < b.toNat + (s8 b (8 * N) - b).toNat) e => ?_).trans
        (o1 a ha)
      have := align8_toNat x; rw [e] at this; omega
  · rintro _ ⟨m1, c1, f'⟩ ⟨rfl, hf1, z1, o⟩
    have z1 : ∀ a : W, a.toNat % 8 = 0 → b.toNat ≤ a.toNat → a.toNat < b.toNat + 8 * 2 ^ cap → m1 a = 0 := z1
    have o : ∀ a : W, (a.toNat < b.toNat ∨ b.toNat + 8 * 2 ^ cap ≤ a.toNat) → m1 a = s.mem a := o
    have hD := (h.desc.congr (m' := m1) hdf fun a a1 a2 => o a (by omega)).zero hdf
    have o2 : ∀ a : W, (a.toNat < d.toNat ∨ d.toNat + 64 ≤ a.toNat) → upd1 m1 (d + 24) 0 a = m1 a :=
      fun a ha => upd1_ne _ _ (ne_of_toNat (by
        have := addK d 24 (by omega); show a.toNat ≠ (d + BitVec.ofNat 64 24).toNat; omega))
    have fin : ∀ (m3 : W → W) k, ib ≤ k → k ≤ cap → Desc m3 d b nb k cap ib 0 →
        (∀ a : W, (a.toNat < d.toNat ∨ d.toNat + 64 ≤ a.toNat) → m3 a = m1 a) →
        (∃ bits' slots', Rep C m3 d p cap ib b nb bits' slots' ∧ OA.load slots' = 0) ∧
          ∀ a, ¬ Own d p cap a → m3 a = s.mem a := fun m3 k k1 k2 hD3 o3 => by
      refine ⟨⟨k, _, Rep.empty hL h2 k1 k2 h.sides hD3 (fun j hj => ?_) fun j hj => ?_, OA.load_replicate _⟩,
        fun a ha => ?_⟩
      · obtain ⟨q1, -⟩ := h.sides.slot hL hj
        rw [o3 _ (by omega)]; exact z1 _ (by omega) (by omega) (by omega)
      · obtain ⟨q1, -⟩ := h.sides.symm.slot hL hj
        rw [o3 _ (by omega), o _ (by omega)]; exact h.z2 j hj
      · simp only [Own, not_or] at ha
        rw [o3 a (by omega), o a (by omega)]
    refine wp_st64 (D 24 (by decide) (by decide)) ?_
    refine wp_ev ((hL.rd _ (k := 56) (by decide) (by decide)).trans (congrArg some hD.d7)) ?_
    refine wp_seqS (wp_ite (fun _ => ?_) fun _ => wp_pure (wp_pure ⟨hf1, fin _ bits h3 hc hD o2⟩))
    refine wp_ev ((hL.rd _ (k := 48) (by decide) (by decide)).trans (congrArg some hD.d6)) ?_
    rw [T64.ib_of (by omega) (by omega)]
    have hii : (BitVec.ofNat 64 ib).toNat = ib := by rw [BitVec.toNat_ofNat]; omega
    have hi4 : (BitVec.ofNat 64 ib + 3).toNat = ib + 3 := by
      rw [BitVec.toNat_add, hii, show (3 : W).toNat = 3 from rfl]; omega
    have hi1 : (BitVec.ofNat 64 ib - 1).toNat = ib - 1 := by
      rw [BitVec.toNat_sub, hii, show (1 : W).toNat = 1 from rfl]; omega
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [hi4, hi1, ite_eq_left (by omega), ite_eq_left (by omega)]
    obtain ⟨hD3, o3⟩ := hD.size (k := ib) hdf (by omega) (by omega)
    exact wp_st64 (D 8 (by decide) (by decide)) (wp_st64 (D 16 (by decide) (by decide))
      (wp_st64 (D 32 (by decide) (by decide)) (wp_st64 (D 56 (by decide) (by decide))
      (wp_pure (wp_pure ⟨hf1, fin _ ib (Nat.le_refl _) (by omega) hD3 fun a ha => (o3 a ha).trans (o2 a ha)⟩)))))

end ConPanqueque.Lift.T8

#print axioms ConPanqueque.Lift.T8.itab_grow_wp
#print axioms ConPanqueque.Lift.T8.tab_clear_wp
