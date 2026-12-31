import ConPanqueque.Lift.Trial.Reset
import ConPanqueque.Lift.Calls
import ConPanqueque.Lift.WpProbe

/-!
# Trial: tables with 16-byte slots (`Tab64`) as finite maps

A slot is a key word (0 = empty) and a value word, of which the low half counts.  `Rep`: the
memory holds the slot list.  `Map64 C m d p cap f`: the table with descriptor `d` and areas from
`p` is the map `f` (0 = no entry).  `tab_get_wp`: a lookup is `f k`.
-/

namespace ConPanqueque.Lift.T64
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Model
open ConPanqueque.Lift.Trial ConPanqueque.Lift.Memo

variable {σ : Type}

/-! ### Slots -/

def s16 (b : W) (j : Nat) : W := b + BitVec.ofNat 64 (16 * j)

theorem s16_toNat {b : W} {j n : Nat} (hf : b.toNat + 16 * n < 2 ^ 64) (hj : j ≤ n) :
    (s16 b j).toNat = b.toNat + 16 * j := addK b (16 * j) (by omega)

theorem s16_zero (b : W) : s16 b 0 = b := by simp [s16]

theorem s16_succ (b : W) (j : Nat) : s16 b j + 16 = s16 b (j + 1) := by
  have h4 : (16 : W).toNat = 16 := rfl
  apply BitVec.eq_of_toNat_eq
  simp only [s16, BitVec.toNat_add, BitVec.toNat_ofNat, h4]; omega

theorem s16_inj {b : W} {i j n : Nat} (hf : b.toNat + 16 * n < 2 ^ 64) (hi : i ≤ n) (hj : j ≤ n)
    (h : s16 b i = s16 b j) : i = j := by
  have h1 := congrArg BitVec.toNat h
  rw [s16_toNat hf hi, s16_toNat hf hj] at h1; omega

theorem s16_shift (b x : W) : b + x <<< (4 : Nat) = s16 b x.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [s16, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem home4_lt {bits : Nat} (h : bits ≤ 64) (k : W) : home4 bits k < 2 ^ bits := by
  rw [home4, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show bits + (64 - bits) = 64 by omega]
  exact BitVec.isLt _

/-! ### The table in memory -/

/-- The key word of a slot. -/
def kw : Option (W × W) → W
  | none => 0
  | some e => e.1

/-- Where the table lies: the descriptor `d`, two areas of `2 ^ cap` slots from `p`. -/
structure Lay (C : Ctx) (d p : W) (cap : Nat) : Prop where
  cap_le : cap ≤ 28
  al : p.toNat % 8 = 0
  fits : p.toNat + 32 * 2 ^ cap < 2 ^ 64
  dom : ∀ a : W, a.toNat % 8 = 0 → p.toNat ≤ a.toNat → a.toNat < p.toNat + 32 * 2 ^ cap → C.dom a = true
  d_al : d.toNat % 8 = 0
  d_fits : d.toNat + 64 < 2 ^ 64
  d_dom : ∀ a : W, a.toNat % 8 = 0 → d.toNat ≤ a.toNat → a.toNat < d.toNat + 64 → C.dom a = true
  ap : Apart p.toNat (32 * 2 ^ cap) d.toNat 64

/-- The live area and the other one. -/
def Sides (p : W) (cap : Nat) (b nb : W) : Prop :=
  (b = p ∧ nb = s16 p (2 ^ cap)) ∨ (b = s16 p (2 ^ cap) ∧ nb = p)

theorem Sides.symm {p b nb : W} {cap : Nat} (h : Sides p cap b nb) : Sides p cap nb b := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inr ⟨h2, h1⟩
  · exact .inl ⟨h2, h1⟩

/-- What the arithmetic of a proof needs to know of the two areas. -/
theorem Sides.facts {C : Ctx} {d p b nb : W} {cap : Nat} (h : Sides p cap b nb) (hL : Lay C d p cap) :
    b.toNat % 8 = 0 ∧ nb.toNat % 8 = 0 ∧ p.toNat ≤ b.toNat ∧ p.toNat ≤ nb.toNat ∧
      b.toNat + 16 * 2 ^ cap ≤ p.toNat + 32 * 2 ^ cap ∧
      nb.toNat + 16 * 2 ^ cap ≤ p.toNat + 32 * 2 ^ cap ∧
      (b.toNat + 16 * 2 ^ cap ≤ nb.toNat ∨ nb.toNat + 16 * 2 ^ cap ≤ b.toNat) := by
  have hf := hL.fits; have ha := hL.al
  have e := s16_toNat (b := p) (j := 2 ^ cap) (n := 2 ^ cap) (by omega) (Nat.le_refl _)
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

structure Rep (C : Ctx) (m : W → W) (d p : W) (cap ib : Nat) (b nb : W) (bits : Nat)
    (slots : List (Option (W × W))) : Prop where
  lo : 2 ≤ ib
  il : ib ≤ bits
  le : bits ≤ cap
  sides : Sides p cap b nb
  d0 : m d = b
  d1 : m (d + 8) = BitVec.ofNat 64 (64 - bits)
  d2 : m (d + 16) = s16 b (2 ^ bits)
  d3 : m (d + 24) = BitVec.ofNat 64 (OA.load slots)
  d4 : m (d + 32) = BitVec.ofNat 64 (2 ^ (bits - 1))
  d5 : m (d + 40) = nb
  d6 : m (d + 48) = BitVec.ofNat 64 ib ||| BitVec.ofNat 64 cap <<< (8 : Nat)
  d7 : m (d + 56) = BitVec.ofNat 64 bits
  len : slots.length = 2 ^ bits
  inv : OA.Inv Prod.fst (home4 bits) slots
  key : ∀ (j : Nat) o, slots[j]? = some o → m (s16 b j) = kw o
  val : ∀ (j : Nat) e, slots[j]? = some (some e) → e.1 ≠ 0 ∧ lo32 (m (s16 b j + 8)) = e.2
  z1 : ∀ j, 2 ^ bits ≤ j → j < 2 ^ cap → m (s16 b j) = 0
  z2 : ∀ j, j < 2 ^ cap → m (s16 nb j) = 0

/-- What a lookup answers. -/
def fget (bits : Nat) (slots : List (Option (W × W))) (k : W) : W :=
  match OA.get Prod.fst (home4 bits) slots k with
  | none => 0
  | some e => e.2

/-- **The table is the map `f`**, and there is room for one more entry. -/
def Map64 (C : Ctx) (m : W → W) (d p : W) (cap : Nat) (f : W → W) : Prop :=
  ∃ ib b nb bits slots, Rep C m d p cap ib b nb bits slots ∧ OA.load slots < 2 ^ (bits - 1) ∧
    f = fget bits slots

/-- The words of the table. -/
def Own (d p : W) (cap : Nat) (a : W) : Prop :=
  (d.toNat ≤ a.toNat ∧ a.toNat < d.toNat + 64) ∨ (p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + 32 * 2 ^ cap)

/-- The step to the next slot, as the text computes it. -/
theorem s16_next {b : W} {bits i : Nat} (hf : b.toNat + 16 * 2 ^ bits < 2 ^ 64) (hi : i < 2 ^ bits) :
    (s16 b i + 16 = s16 b (2 ^ bits) → b = s16 b (if i + 1 = 2 ^ bits then 0 else i + 1)) ∧
    (s16 b i + 16 ≠ s16 b (2 ^ bits) →
      s16 b i + 16 = s16 b (if i + 1 = 2 ^ bits then 0 else i + 1)) := by
  rw [s16_succ]
  refine ⟨fun he => ?_, fun he => ?_⟩
  · rw [ite_eq_left (s16_inj hf (by omega) (Nat.le_refl _) he)]; simp [s16]
  · rw [ite_eq_right (fun e => he (by rw [e]))]

section
variable {C : Ctx} {m : W → W} {d p b nb : W} {cap ib bits : Nat} {slots : List (Option (W × W))}

theorem Rep.pows (h : Rep C m d p cap ib b nb bits slots) :
    2 ^ bits ≤ 2 ^ cap ∧ 2 ^ bits = 2 * 2 ^ (bits - 1) ∧ 0 < 2 ^ (bits - 1) := by
  have := h.lo; have := h.il
  exact ⟨Nat.pow_le_pow_right (by decide) h.le, by rw [← Nat.pow_succ']; congr 1; omega,
    Nat.two_pow_pos _⟩

/-- A word of the descriptor. -/
theorem Lay.rd (hL : Lay C d p cap) (m : W → W) {k : Nat} (h1 : k % 8 = 0) (h2 : k < 64) :
    ld64 C m (d + BitVec.ofNat 64 k) = some (m (d + BitVec.ofNat 64 k)) := by
  have := hL.d_al; have := hL.d_fits
  have e := addK d k (by omega)
  rw [ld64, ite_eq_left (hL.d_dom _ (by omega) (by omega) (by omega))]

theorem Lay.rd0 (hL : Lay C d p cap) (m : W → W) : ld64 C m d = some (m d) := by
  have := hL.d_al; have := hL.d_fits
  rw [ld64, ite_eq_left (hL.d_dom _ (by omega) (by omega) (by omega))]

/-- The addresses of a slot of either area. -/
theorem Sides.slot (h : Sides p cap b nb) (hL : Lay C d p cap) {j : Nat} (hj : j < 2 ^ cap) :
    (s16 b j).toNat = b.toNat + 16 * j ∧ (s16 b j + 8).toNat = b.toNat + 16 * j + 8 ∧
      C.dom (s16 b j) = true ∧ C.dom (s16 b j + 8) = true := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := h.facts hL
  have hf := hL.fits
  have e1 := s16_toNat (b := b) (j := j) (n := 2 ^ cap) (by omega) (by omega)
  have e2 : (s16 b j + 8).toNat = b.toNat + 16 * j + 8 := by
    have := addK (s16 b j) 8 (by omega); rw [e1] at this; exact this
  exact ⟨e1, e2, hL.dom _ (by omega) (by omega) (by omega), hL.dom _ (by omega) (by omega) (by omega)⟩

theorem lt_len (h : Rep C m d p cap ib b nb bits slots) {j : Nat} {o} (hj : slots[j]? = some o) :
    j < 2 ^ bits := h.len ▸ (List.getElem?_eq_some_iff.mp hj).1

/-- The value word of a slot, as `ld32` reads it. -/
theorem Rep.rdval (h : Rep C m d p cap ib b nb bits slots) (hL : Lay C d p cap) {j : Nat} {e}
    (hj : slots[j]? = some (some e)) : ld32 C m (s16 b j + 8) = some e.2 := by
  have := lt_len h hj; have := h.pows.1
  obtain ⟨e1, e2, d1, d2⟩ := h.sides.slot hL (j := j) (by omega)
  have := (h.sides.facts hL).1
  have h8 : (s16 b j + 8).toNat % 8 = 0 := by omega
  rw [ld32_lo C m _ h8, ite_eq_left d2, (h.val j e hj).2]

end

/-- **`tab_get` is the map.** -/
theorem tab_get_wp {C : Ctx} {s : St σ} {d p k : W} {cap : Nat} {f : W → W} (hL : Lay C d p cap)
    (h : Map64 C s.mem d p cap f) (hk : k ≠ 0) {X : MlS → W → St σ → Prop} :
    wp (Nm.l_tab_get C d k) (fun w s' => w = f k ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) X s := by
  obtain ⟨ib, b, nb, bits, slots, h, -, rfl⟩ := h
  have hp := h.pows.1; have hle := h.le; have h28 := hL.cap_le
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := h.sides.facts hL
  have hf := hL.fits
  have hsh : (BitVec.ofNat 64 (64 - bits)).toNat = 64 - bits := by rw [BitVec.toNat_ofNat]; omega
  have r1 := hL.rd s.mem (k := 8) (by decide) (by decide)
  have r2 := hL.rd s.mem (k := 16) (by decide) (by decide)
  have h2 := h.lo; have h3 := h.il
  show wp (Nm.s_tab_get C d k).1 _ _ _
  dsimp only [Nm.s_tab_get]
  refine wp_ev ((hL.rd0 s.mem).trans (congrArg some h.d0)) (wp_ev (r1.trans (congrArg some h.d1)) ?_)
  rw [hsh, ite_eq_left (by omega), s16_shift]
  refine wp_retS (wp_seqS ?_)
  refine wp_probe h.inv k (fun j => [s16 b j, d, k]) (fun s' => s'.mem = s.mem ∧ s'.ffi = s.ffi)
    (fun _ h => h) ?_ ⟨rfl, rfl⟩
  rintro i o ⟨m', c', f'⟩ ⟨hm, hfi⟩ ho hg
  obtain rfl : m' = s.mem := hm
  obtain rfl : f' = s.ffi := hfi
  have hi := lt_len h ho
  obtain ⟨e1, e2, d1, d2⟩ := h.sides.slot hL (j := i) (by omega)
  refine wp_ev (a := kw o) (by show ld64 C s.mem (s16 b i) = _; rw [ld64, ite_eq_left d1, h.key i o ho]) ?_
  cases o with
  | none =>
    refine wp_ite (fun e => absurd (Eq.symm e) hk) fun _ => wp_ite (fun _ => wp_pure ?_) fun hn => absurd rfl hn
    exact ⟨by rw [fget, hg (fun _ e => nomatch e)], rfl, rfl⟩
  | some e =>
    refine wp_ite (fun e3 => wp_ev (h.rdval hL ho) (wp_pure ?_)) fun e3 =>
      wp_ite (fun e4 => absurd e4 (h.val i e ho).1) fun _ => ?_
    · exact ⟨by rw [fget, hg (fun x hx => Option.some.inj hx ▸ e3)], rfl, rfl⟩
    · obtain ⟨n1, n2⟩ := s16_next (b := b) (bits := bits) (i := i) (by omega) hi
      refine wp_ev (r2.trans (congrArg some h.d2)) (wp_ite (fun he =>
        wp_ev ((hL.rd0 s.mem).trans (congrArg some h.d0)) (wp_pure ?_)) fun he => wp_pure ?_)
      · exact ⟨by rw [h.len]; exact congrArg (fun z => [z, d, k]) (n1 he), ⟨rfl, rfl⟩, e, rfl, e3⟩
      · exact ⟨by rw [h.len]; exact congrArg (fun z => [z, d, k]) (n2 he), ⟨rfl, rfl⟩, e, rfl, e3⟩

/-! ### Writing a slot -/

/-- **A slot written**: the table holds `(k, v)` there. -/
theorem Rep.write {C : Ctx} {m m' : W → W} {d p b nb : W} {cap ib bits : Nat}
    {slots : List (Option (W × W))} (h : Rep C m d p cap ib b nb bits slots) (hL : Lay C d p cap)
    {j : Nat} (hj : j < 2 ^ bits) {k v : W} (hk : k ≠ 0) (w1 : m' (s16 b j) = k)
    (w2 : lo32 (m' (s16 b j + 8)) = v)
    (w3 : m' (d + 24) = BitVec.ofNat 64 (OA.load (slots.set j (some (k, v)))))
    (ho : ∀ a, a ≠ s16 b j → a ≠ s16 b j + 8 → a ≠ d + 24 → m' a = m a)
    (hI : OA.Inv Prod.fst (home4 bits) (slots.set j (some (k, v)))) :
    Rep C m' d p cap ib b nb bits (slots.set j (some (k, v))) := by
  have hp := h.pows.1
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := h.sides.facts hL
  have hf := hL.fits; have hap := hL.ap; have hda := hL.d_al; have hdf := hL.d_fits
  simp only [Apart] at hap
  obtain ⟨e1, e2, -, -⟩ := h.sides.slot hL (j := j) (by omega)
  have e24 : (d + 24).toNat = d.toNat + 24 := addK d 24 (by omega)
  have hd : ∀ i : Nat, i < 64 → i ≠ 24 → m' (d + BitVec.ofNat 64 i) = m (d + BitVec.ofNat 64 i) :=
    fun i hi hn => by
      have := addK d i (by omega)
      exact ho _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega))
  have hd0 : m' d = m d :=
    ho _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega))
  have hb : ∀ i, i < 2 ^ cap → i ≠ j → m' (s16 b i) = m (s16 b i) ∧ m' (s16 b i + 8) = m (s16 b i + 8) :=
    fun i hi hn => by
      obtain ⟨q1, q2, -, -⟩ := h.sides.slot hL hi
      exact ⟨ho _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)),
        ho _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega))⟩
  have hjl : j < slots.length := h.len ▸ hj
  exact { h with
    d0 := hd0.trans h.d0
    d1 := (hd 8 (by decide) (by decide)).trans h.d1
    d2 := (hd 16 (by decide) (by decide)).trans h.d2
    d3 := w3
    d4 := (hd 32 (by decide) (by decide)).trans h.d4
    d5 := (hd 40 (by decide) (by decide)).trans h.d5
    d6 := (hd 48 (by decide) (by decide)).trans h.d6
    d7 := (hd 56 (by decide) (by decide)).trans h.d7
    len := by rw [List.length_set]; exact h.len
    inv := hI
    key := fun i o hi => by
      by_cases hij : j = i
      · subst hij
        rw [OA.get_set_self hjl] at hi; obtain rfl := Option.some.inj hi; exact w1
      · rw [OA.get_set_ne hij] at hi
        have := lt_len h hi
        rw [(hb i (by omega) (Ne.symm hij)).1]; exact h.key i o hi
    val := fun i e hi => by
      by_cases hij : j = i
      · subst hij
        rw [OA.get_set_self hjl] at hi
        obtain rfl := Option.some.inj (Option.some.inj hi); exact ⟨hk, w2⟩
      · rw [OA.get_set_ne hij] at hi
        have := lt_len h hi
        rw [(hb i (by omega) (Ne.symm hij)).2]; exact h.val i e hi
    z1 := fun i i1 i2 => by rw [(hb i i2 (by omega)).1]; exact h.z1 i i1 i2
    z2 := fun i hi => by
      obtain ⟨q1, q2, -, -⟩ := h.sides.symm.slot hL hi
      rw [ho _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega))]
      exact h.z2 i hi }

/-- A lookup after an insertion. -/
theorem fget_put {bits : Nat} {slots : List (Option (W × W))}
    (hI : OA.Inv Prod.fst (home4 bits) slots) (hr : OA.load slots + 1 < slots.length) (k v : W) :
    fget bits (OA.put Prod.fst (home4 bits) slots (k, v)) =
      fun k' => if k' = k then v else fget bits slots k' := by
  obtain ⟨hI', -, hm⟩ := OA.put_inv hI (k, v) hr
  funext k'
  have : OA.get Prod.fst (home4 bits) (OA.put Prod.fst (home4 bits) slots (k, v)) k' =
      if k' = k then some (k, v) else OA.get Prod.fst (home4 bits) slots k' := by
    apply Option.ext; intro x
    rw [OA.get_some_iff hI', hm]
    by_cases hk : k' = k
    · rw [ite_eq_left hk]
      constructor
      · rintro ⟨rfl | ⟨hne, -⟩, hx⟩
        · rfl
        · exact absurd (hx.trans hk) hne
      · intro hx; obtain rfl := Option.some.inj hx; exact ⟨.inl rfl, hk.symm⟩
    · rw [ite_eq_right hk, OA.get_some_iff hI]
      constructor
      · rintro ⟨rfl | ⟨-, hx⟩, hx'⟩
        · exact absurd hx'.symm hk
        · exact ⟨hx, hx'⟩
      · rintro ⟨hx, hx'⟩; exact ⟨.inr ⟨fun e => hk (hx'.symm.trans e), hx⟩, hx'⟩
  unfold fget; rw [this]
  by_cases hk : k' = k
  · rw [ite_eq_left hk, ite_eq_left hk]
  · rw [ite_eq_right hk, ite_eq_right hk]

end ConPanqueque.Lift.T64

#print axioms ConPanqueque.Lift.T64.tab_get_wp
