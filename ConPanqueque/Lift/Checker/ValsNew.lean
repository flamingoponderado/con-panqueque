import ConPanqueque.Lift.Checker.ValsWp

/-!
# a new value row, of any shape

`ValRep C m S`: the memory holds the value store `S`.  `ValRep.push`: what every constructor of a
value does once the words of its row are written (clear the memo columns, advance the next id, set
the slot, count) gives the store with one more row.
-/

namespace ConPanqueque.Lift.Vals
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Model
open ConPanqueque.Lift.Memo (M IdxAt Two Buf Apart ZeroFrom slot4 cell tag_eq tag_lt low_and_not
  slot4_next slot4_shift slot4_toNat addK align8_toNat ne_of_toNat ld32_congr inv_congr
  put_probe_none lo32_small)

variable {σ : Type}

def SPP : W := 68719477776
def TYB : W := 312458870784
def auxV (i : W) : W := i <<< (4 : Nat)
def tyA (i : W) : W := TYB + i <<< (2 : Nat)

theorem rowV_toNat {i : W} (h : i.toNat < 402653184) : (rowV i).toNat = 32 * i.toNat := by
  simp only [rowV, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
theorem auxV_toNat {i : W} (h : i.toNat < 402653184) : (auxV i).toNat = 16 * i.toNat := by
  simp only [auxV, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
theorem tyA_toNat {i : W} (h : i.toNat < 402653184) :
    (tyA i).toNat = 312458870784 + 4 * i.toNat := by
  have : TYB.toNat = 312458870784 := rfl
  simp only [tyA, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, this]; omega

theorem ld8_congr {C : Ctx} {m m' : W → W} {a : W} (e : m' (align8 a) = m (align8 a)) :
    ld8 C m' a = ld8 C m a := by rw [ld8_eq, ld8_eq, e]

/-- A row depends on its first three words and on its arguments. -/
theorem RowAt.frame {C : Ctx} {m m' : W → W} {sp sp' : Nat} {i : W} {k : VKey}
    (h : RowAt C m sp i k) (hi : i.toNat < 402653184) (hsp : sp ≤ sp') (hsp1 : sp ≤ 1879048192)
    (hs : ∀ a : W, a.toNat % 4 = 0 → 6442450944 ≤ a.toNat → a.toNat < 4 * sp →
      ld32 C m' a = ld32 C m a)
    (hr : ∀ a : W, 32 * i.toNat ≤ a.toNat → a.toNat < 32 * i.toNat + 24 → m' a = m a) :
    RowAt C m' sp' i k := by
  have r0 := rowV_toNat hi
  have r8 : (rowV i + 8).toNat = 32 * i.toNat + 8 := by rw [← r0]; exact addK _ 8 (by omega)
  have r20 : (rowV i + 20).toNat = 32 * i.toNat + 20 := by rw [← r0]; exact addK _ 20 (by omega)
  have w0 : m' (rowV i) = m (rowV i) := hr _ (by omega) (by omega)
  have a0 : align8 (rowV i) = rowV i := align8_lo (by omega)
  have w8 : m' (align8 (rowV i + 8)) = m (align8 (rowV i + 8)) :=
    hr _ (by rw [align8_toNat]; omega) (by rw [align8_toNat]; omega)
  have w20 : m' (align8 (rowV i + 20)) = m (align8 (rowV i + 20)) :=
    hr _ (by rw [align8_toNat]; omega) (by rw [align8_toNat]; omega)
  cases k with
  | row t a b k =>
    obtain ⟨hp, h1, h2, h3⟩ := h
    exact ⟨hp, by simp only [ld64, w0]; exact h1, (ld8_congr w20).trans h2,
      fun e => (ld32_congr (by omega) w8).trans (h3 e)⟩
  | app hd as =>
    obtain ⟨p, p0, p1, h1, h2, h3, h4, hl, ⟨w, h5, hw⟩, h6, h7⟩ := h
    have r4 : (rowV i + 4).toNat = 32 * i.toNat + 4 := by rw [← r0]; exact addK _ 4 (by omega)
    have w4 : m' (align8 (rowV i + 4)) = m (align8 (rowV i + 4)) := hr _ (by rw [align8_toNat]; omega) (by rw [align8_toNat]; omega)
    refine ⟨p, p0, by omega, (ld32_congr (by omega) (by rw [a0]; exact w0)).trans h1, h2,
      (ld8_congr w20).trans h3, (ld32_congr (by omega) w8).trans h4,
      hl, ⟨w, (ld32_congr (by omega) w20).trans h5, hw⟩, fun j x hx => ?_, fun x hx => (ld32_congr (by omega) w4).trans (h7 x hx)⟩
    have hj : j < as.length := (List.getElem?_eq_some_iff.mp hx).1
    have hpn : (p <<< (2 : Nat)).toNat = 4 * p.toNat := by
      simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have hs4 := slot4_toNat (b := p <<< (2 : Nat)) (j := j) (n := as.length) (by omega) (by omega)
    exact (hs _ (by omega) (by omega) (by omega)).trans (h6 j x hx)

structure ValSt where
  b : W
  nb : W
  bits : Nat
  cap : Nat
  n : Nat
  sp : Nat
  slots : List (Option W)
  key : W → VKey

def updK (f : W → VKey) (i : W) (k : VKey) : W → VKey := fun j => if j = i then k else f j

def ValSt.push (S : ValSt) (k : VKey) (sp : Nat) : ValSt :=
  { S with
    n := S.n + 1
    sp := sp
    key := updK S.key (BitVec.ofNat 64 S.n) k
    slots := OA.put (updK S.key (BitVec.ofNat 64 S.n) k) (homeV S.bits) S.slots
      (BitVec.ofNat 64 S.n) }

/-- A slot area is away from the rows, the counters and the type column. -/
structure LayV (b : W) (cap : Nat) : Prop where
  hi : 12884901888 ≤ b.toNat
  vn : Apart b.toNat (4 * 2 ^ cap) 68719477768 16
  ty : Apart b.toNat (4 * 2 ^ cap) (312995741696 + 2 ^ 29) (2 ^ 29)
  /-- it is in the area of the index, which has room for two -/
  win : cap = 28 ∧ 181732900864 ≤ b.toNat ∧ b.toNat ≤ 181732900864 + 2 ^ 30

structure DomV (C : Ctx) : Prop where
  lo : ∀ a : W, a.toNat % 8 = 0 → 2 ^ 32 ≤ a.toNat → a.toNat < 12884901888 → C.dom a = true
  vn : C.dom VN = true
  spp : C.dom SPP = true
  pool : ∀ a : W, a.toNat % 8 = 0 → 6442450944 ≤ a.toNat → a.toNat < 7516192768 → C.dom a = true
  ty : ∀ a : W, a.toNat % 8 = 0 → 312995741696 + 2 ^ 29 ≤ a.toNat →
    a.toNat < 312995741696 + 2 ^ 30 → C.dom a = true

structure ValRep (C : Ctx) (m : W → W) (S : ValSt) : Prop where
  dom : DomV C
  lb : LayV S.b S.cap
  lnb : LayV S.nb S.cap
  two : Two C m VT S.b S.nb S.bits S.cap
  idx : IdxAt C m VT S.b S.bits (encV S.key) S.slots
  inv : OA.Inv S.key (homeV S.bits) S.slots
  nxt : m VN = BitVec.ofNat 64 S.n
  n0 : 2 ^ 28 < S.n
  n1 : S.n < 402653184
  spw : m SPP = BitVec.ofNat 64 S.sp
  sp0 : 1610612736 ≤ S.sp
  sp1 : S.sp ≤ 1879048192
  cnt : m (VT + 24) = BitVec.ofNat 64 (S.n - 2 ^ 28 - 1)
  room : OA.load S.slots = S.n - 2 ^ 28 - 1
  ids : ∀ i : W, (∃ j : Nat, S.slots[j]? = some (some i)) ↔ 2 ^ 28 < i.toNat ∧ i.toNat < S.n
  rows : ∀ i : W, 2 ^ 28 < i.toNat → i.toNat < S.n → RowAt C m S.sp i (S.key i)

/-- The store is in the form the lookup reads. -/
theorem ValRep.toIdx {C : Ctx} {m : W → W} {S : ValSt} (h : ValRep C m S) :
    ValIdx C m S.sp S.b S.bits S.slots S.key := by
  have h0 : V0.toNat = 2 ^ 28 := rfl
  have h1 := h.n1
  refine ⟨h.idx, h.inv, fun j i hj => ?_, fun j i hj => ?_⟩ <;>
    obtain ⟨i1, i2⟩ := (h.ids i).mp ⟨j, hj⟩
  · exact ⟨ne_of_toNat (by omega), by omega, by omega⟩
  · exact h.rows i i1 i2

/-- The words written after the row itself. -/
def Post (n : Nat) (b : W) (bits : Nat) (a : W) : Prop :=
  a = VN ∨ a = VT + 24 ∨ (16 * n ≤ a.toNat ∧ a.toNat < 16 * n + 16) ∨ a = align8 (tyA (BitVec.ofNat 64 n)) ∨
    (b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + 4 * 2 ^ bits)

theorem encV_lo {key : W → VKey} {i : W} (h1 : V0.toNat ≤ i.toNat) (h2 : i.toNat < 402653184) :
    lo32 (encV key i) = encV key i := by
  apply lo32_small
  rw [encV, BitVec.toNat_or, BitVec.toNat_and]
  exact Nat.or_lt_two_pow (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))
    (Nat.lt_of_lt_of_le (sub_V0 h1 h2).2 (by decide))

theorem ValRep.push {C : Ctx} {m m3 : W → W} {S : ValSt} (h : ValRep C m S) {k : VKey}
    {sp j : Nat} (hn : S.n + 1 < 402653184) (hc : S.n - 2 ^ 28 - 1 < 2 ^ (S.bits - 1))
    (hsp : S.sp ≤ sp) (hsp1 : sp ≤ 1879048192)
    (hp : OA.probe S.key S.slots (homeV S.bits k) k S.slots.length 0 = some (j, none))
    (e3 : ∀ a : W, a ≠ SPP → (a.toNat < 32 * S.n ∨ 32 * S.n + 32 ≤ a.toNat) →
      (a.toNat < 6442450944 ∨ 7516192768 ≤ a.toNat) → m3 a = m a)
    (s3 : ∀ a : W, a.toNat % 4 = 0 → 6442450944 ≤ a.toNat → a.toNat < 4 * S.sp →
      ld32 C m3 a = ld32 C m a)
    (hspw : m3 SPP = BitVec.ofNat 64 sp) (hrow : RowAt C m3 sp (BitVec.ofNat 64 S.n) k) :
    ∃ m4 m5 m6 m7 m8 m9, st64 C m3 (auxV (BitVec.ofNat 64 S.n)) 0 = some m4 ∧
      st64 C m4 (auxV (BitVec.ofNat 64 S.n) + 8) 0 = some m5 ∧
      st32 C m5 (tyA (BitVec.ofNat 64 S.n)) 0 = some m6 ∧
      st64 C m6 VN (BitVec.ofNat 64 S.n + 1) = some m7 ∧
      st32 C m7 (slot4 S.b j) ((k.hash &&& M) ||| (BitVec.ofNat 64 S.n - V0)) = some m8 ∧
      ld64 C m8 (VT + 24) = some (BitVec.ofNat 64 (S.n - 2 ^ 28 - 1)) ∧
      st64 C m8 (VT + 24) (BitVec.ofNat 64 (S.n - 2 ^ 28 - 1) + 1) = some m9 ∧
      ValRep C m9 (S.push k sp) ∧
      m9 (auxV (BitVec.ofNat 64 S.n)) = 0 ∧ m9 (auxV (BitVec.ofNat 64 S.n) + 8) = 0 ∧
      ld32 C m9 (tyA (BitVec.ofNat 64 S.n)) = some 0 ∧
      (∀ a : W, a.toNat % 4 = 0 → 312995741696 + 2 ^ 29 ≤ a.toNat →
        a.toNat < 312995741696 + 2 ^ 30 → a ≠ tyA (BitVec.ofNat 64 S.n) →
        ld32 C m9 a = ld32 C m3 a) ∧
      ∀ a, ¬ Post S.n S.b S.bits a → m9 a = m3 a := by
  have h1w : (1 : W).toNat = 1 := rfl
  have v0 : V0.toNat = 2 ^ 28 := rfl
  have eVT : VT.toNat = 68719481216 := rfl
  have eVT24 : (VT + 24).toNat = 68719481240 := rfl
  have eVN : VN.toNat = 68719477768 := rfl
  have eSP : SPP.toNat = 68719477776 := rfl
  have n0 := h.n0
  have hin : (BitVec.ofNat 64 S.n).toNat = S.n := by rw [BitVec.toNat_ofNat]; omega
  have hP : S.push k sp = { S with
      n := S.n + 1
      sp := sp
      key := updK S.key (BitVec.ofNat 64 S.n) k
      slots := OA.put (updK S.key (BitVec.ofNat 64 S.n) k) (homeV S.bits) S.slots
        (BitVec.ofNat 64 S.n) } := rfl
  rw [hP]; unfold Post
  generalize hi : BitVec.ofNat 64 S.n = i at hin hrow ⊢
  have hb0 := h.idx.bits_pos; have hbc := h.two.le; have hcap := h.two.cap_le
  have hpow : 2 ^ S.bits = 2 * 2 ^ (S.bits - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hpc : 2 ^ S.bits ≤ 2 ^ S.cap := Nat.pow_le_pow_right (by decide) hbc
  have hbf := h.idx.fits; have hba := h.idx.al
  have hbh := h.lb.hi; have hbv := h.lb.vn; have hbt := h.lb.ty; have hbd := h.two.db
  have hnh := h.lnb.hi; have hnv := h.lnb.vn; have hnt := h.lnb.ty; have hnd := h.two.dn
  have hap := h.two.ap
  simp only [Apart, eVT] at hbv hbt hbd hnv hnt hnd hap
  obtain ⟨hj, -⟩ := OA.probe_sound _ _ hp
  have hjl : j < 2 ^ S.bits := h.idx.len ▸ (List.getElem?_eq_some_iff.mp hj).1
  have held : ∀ (j : Nat) x, S.slots[j]? = some (some x) → x ≠ i := fun j x hx e => by
    have := ((h.ids x).mp ⟨j, hx⟩).2; rw [e] at this; omega
  have hkey : ∀ (j : Nat) x, S.slots[j]? = some (some x) → updK S.key i k x = S.key x :=
    fun j x hx => by simp only [updK, held j x hx, ite_false]
  have hki : updK S.key i k i = k := by simp only [updK, ite_true]
  have hnone : OA.get S.key (homeV S.bits) S.slots k = none := by rw [OA.get, hp]
  have habs := (OA.get_none_iff h.inv).mp hnone
  have hinv' := inv_congr h.inv hkey
  have hput : OA.put (updK S.key i k) (homeV S.bits) S.slots i = S.slots.set j (some i) :=
    put_probe_none hkey hp hki
  have hroom : OA.load S.slots + 1 < S.slots.length := by
    rw [h.idx.len, h.room]
    have : 2 ^ 3 ≤ 2 ^ (S.bits - 1) := Nat.pow_le_pow_right (by decide) (by have := h.two.lo; omega)
    omega
  obtain ⟨hI', -, hmem⟩ := OA.put_inv hinv' i hroom
  -- the addresses
  have a0 := auxV_toNat (i := i) (by omega)
  have a8 : (auxV i + 8).toNat = 16 * S.n + 8 := by
    rw [← hin, ← a0]; exact addK _ 8 (by omega)
  have ty := tyA_toNat (i := i) (by omega)
  have tyw := align8_toNat (tyA i)
  have sl := slot4_toNat hbf (Nat.le_of_lt hjl)
  have slw := align8_toNat (slot4 S.b j)
  -- the writes
  obtain ⟨m4, e4, w4, -, f4⟩ := st64_frame (C := C) (m := m3) 0
    (h.dom.lo (auxV i) (by omega) (by omega) (by omega))
  obtain ⟨m5, e5, w5, -, f5⟩ := st64_frame (C := C) (m := m4) 0
    (h.dom.lo (auxV i + 8) (by omega) (by omega) (by omega))
  obtain ⟨m6, e6, w6, g6, f6⟩ := st32_frame (C := C) (m := m5) 0 (a := tyA i) (by omega)
    (h.dom.ty _ (by omega) (by omega) (by omega))
  obtain ⟨m7, e7, w7, -, f7⟩ := st64_frame (C := C) (m := m6) (i + 1) h.dom.vn
  have old7 : ∀ a : W, a ≠ VN → a.toNat ≠ 16 * S.n → a.toNat ≠ 16 * S.n + 8 → a ≠ align8 (tyA i) →
      m7 a = m3 a := fun a n1 n2 n3 n4 => by
    rw [f7 a n1, f6 a n4, f5 a (ne_of_toNat (by omega)), f4 a (ne_of_toNat (by omega))]
  -- above the rows, and away from the counters and the type column
  have hi7 : ∀ a : W, 12884901888 ≤ a.toNat → a ≠ VN → a ≠ SPP →
      (a.toNat < 312995741696 + 2 ^ 29 ∨ 312995741696 + 2 ^ 30 ≤ a.toNat) → m7 a = m a :=
    fun a n1 n2 n3 n4 => by
      rw [old7 a n2 (by omega) (by omega) (ne_of_toNat (by omega)), e3 a n3 (by omega) (by omega)]
  have idx7 : IdxAt C m7 VT S.b S.bits (encV (updK S.key i k)) S.slots :=
    (h.idx.frame
      (hi7 _ (by decide) (by decide) (by decide) (by decide))
      (hi7 _ (by decide) (by decide) (by decide) (by decide))
      (hi7 _ (by decide) (by decide) (by decide) (by decide))
      (fun j' hj' => by
        have q1 := align8_toNat (slot4 S.b j')
        have q2 := slot4_toNat hbf (Nat.le_of_lt hj')
        exact hi7 _ (by omega) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (by omega))).congr
      (fun j x hx => by simp only [encV, hkey j x hx])
  have hi0 : i ≠ V0 := ne_of_toNat (by omega)
  obtain ⟨m8, e8, idx8, g8, f8⟩ := idx7.set hjl i (encV_ne hi0 (by omega) (by omega))
    (encV_lo (by omega) (by omega))
  have hen : encV (updK S.key i k) i = (k.hash &&& M) ||| (i - V0) := by rw [encV, hki]
  rw [hen] at e8
  have d24 : C.dom (VT + 24) = true := h.two.d_dom _ (by decide) (by decide) (by decide)
  have c8 : m8 (VT + 24) = BitVec.ofNat 64 (S.n - 2 ^ 28 - 1) := by
    rw [f8 _ (ne_of_toNat (by omega)), hi7 _ (by decide) (by decide) (by decide) (by decide), h.cnt]
  obtain ⟨m9, e9, w9, -, f9⟩ := st64_frame (C := C) (m := m8)
    (BitVec.ofNat 64 (S.n - 2 ^ 28 - 1) + 1) d24
  have old9 : ∀ a : W, a ≠ VT + 24 → a ≠ align8 (slot4 S.b j) → m9 a = m7 a := fun a n1 n2 => by
    rw [f9 a n1, f8 a n2]
  have rest : ∀ a, ¬ (a = VN ∨ a = VT + 24 ∨ (16 * S.n ≤ a.toNat ∧ a.toNat < 16 * S.n + 16) ∨
      a = align8 (tyA i) ∨ (S.b.toNat ≤ a.toNat ∧ a.toNat < S.b.toNat + 4 * 2 ^ S.bits)) →
      m9 a = m3 a := fun a hna => by
    have n1 : a ≠ VN := fun e => hna (.inl e)
    have n2 : a ≠ VT + 24 := fun e => hna (.inr (.inl e))
    have n3 : ¬ (16 * S.n ≤ a.toNat ∧ a.toNat < 16 * S.n + 16) := fun e => hna (.inr (.inr (.inl e)))
    have n4 : a ≠ align8 (tyA i) := fun e => hna (.inr (.inr (.inr (.inl e))))
    have n5 : ¬ (S.b.toNat ≤ a.toNat ∧ a.toNat < S.b.toNat + 4 * 2 ^ S.bits) :=
      fun e => hna (.inr (.inr (.inr (.inr e))))
    rw [old9 a n2 (ne_of_toNat (by omega)), old7 a n1 (by omega) (by omega) n4]
  -- below the slots everything but the aux words is as after the row was written
  have low9 : ∀ a : W, 6442450944 ≤ a.toNat ∨ a.toNat < 2 ^ 32 → a.toNat < 12884901888 → m9 a = m3 a :=
    fun a n1 n2 => rest a (by
      rintro (rfl | rfl | ⟨c1, c2⟩ | rfl | ⟨c1, c2⟩) <;> omega)
  have top9 : ∀ a : W, 12884901888 ≤ a.toNat → a ≠ VN → a ≠ SPP → a ≠ VT + 24 →
      (a.toNat < 312995741696 + 2 ^ 29 ∨ 312995741696 + 2 ^ 30 ≤ a.toNat) →
      (a.toNat < S.b.toNat ∨ S.b.toNat + 4 * 2 ^ S.bits ≤ a.toNat) → m9 a = m a :=
    fun a n1 n2 n3 n4 n5 n6 => by
      rw [old9 a n4 (ne_of_toNat (by omega)), hi7 a n1 n2 n3 n5]
  have ld9 : ∀ a : W, a.toNat % 4 = 0 → 6442450944 ≤ a.toNat → a.toNat < 7516192768 → ld32 C m9 a = ld32 C m3 a :=
    fun a n1 n0 n2 => ld32_congr n1 (low9 _ (by rw [align8_toNat]; omega) (by rw [align8_toNat]; omega))
  refine ⟨m4, m5, m6, m7, m8, m9, e4, e5, e6, e7, e8, by rw [ld64, ite_eq_left d24, c8], e9,
    ?_, ?_, ?_, ?_, fun a n1 n2 n3 n4 => ?_, rest⟩
  · refine {
      dom := h.dom
      lb := h.lb
      lnb := h.lnb
      two := ?_
      idx := ?_
      inv := hI'
      nxt := ?_
      n0 := Nat.lt_succ_of_lt n0
      n1 := hn
      spw := ?_
      sp0 := Nat.le_trans h.sp0 hsp
      sp1 := hsp1
      cnt := ?_
      room := ?_
      ids := fun x => ?_
      rows := fun x (x1 : 2 ^ 28 < x.toNat) (x2 : x.toNat < S.n + 1) => ?_ }
    · refine h.two.frame (fun a a1 a2 a3 => ?_) (fun a a1 a2 => ?_) (fun a a1 a2 => ?_)
      · rw [eVT] at a1 a2 a3
        exact top9 a (by omega) (ne_of_toNat (by omega)) (ne_of_toNat (by omega))
          (ne_of_toNat (by omega)) (by omega) (by omega)
      · exact top9 a (by omega) (ne_of_toNat (by omega)) (ne_of_toNat (by omega))
          (ne_of_toNat (by omega)) (by omega) (by omega)
      · exact top9 a (by omega) (ne_of_toNat (by omega)) (ne_of_toNat (by omega))
          (ne_of_toNat (by omega)) (by omega) (by omega)
    · show IdxAt C m9 VT S.b S.bits (encV (updK S.key i k)) (OA.put _ _ _ _)
      rw [hput]
      refine idx8.frame (f9 _ (by decide)) (f9 _ (by decide)) (f9 _ (by decide)) (fun j' hj' =>
        f9 _ (ne_of_toNat ?_))
      have q1 := align8_toNat (slot4 S.b j')
      have q2 := slot4_toNat hbf (Nat.le_of_lt hj')
      omega
    · show m9 VN = BitVec.ofNat 64 (S.n + 1)
      rw [old9 _ (by decide) (ne_of_toNat (by omega)), w7]
      exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, hin, h1w, BitVec.toNat_ofNat])
    · show m9 SPP = BitVec.ofNat 64 sp
      rw [old9 _ (by decide) (ne_of_toNat (by omega)), old7 _ (by decide) (by omega) (by omega)
        (ne_of_toNat (by omega)), hspw]
    · show m9 (VT + 24) = BitVec.ofNat 64 (S.n + 1 - 2 ^ 28 - 1)
      rw [w9]
      exact BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1w, BitVec.toNat_ofNat]; omega)
    · show OA.load (OA.put _ _ _ _) = S.n + 1 - 2 ^ 28 - 1
      rw [hput, OA.load_set_none _ _ hj, h.room]; omega
    · show (∃ j : Nat, (OA.put _ _ _ _)[j]? = some (some x)) ↔ 2 ^ 28 < x.toNat ∧ x.toNat < S.n + 1
      rw [hmem x, hki]
      constructor
      · rintro (rfl | ⟨-, hx⟩)
        · omega
        · have := (h.ids x).mp hx; omega
      · rintro ⟨x1, x2⟩
        by_cases hx : x.toNat = S.n
        · exact .inl (BitVec.eq_of_toNat_eq (by omega))
        · obtain ⟨j', hj'⟩ := (h.ids x).mpr ⟨x1, by omega⟩
          exact .inr ⟨by rw [hkey j' x hj']; exact habs j' x hj', j', hj'⟩
    · show RowAt C m9 sp x (updK S.key i k x)
      by_cases hx : x = i
      · subst hx
        rw [hki]
        exact hrow.frame (by omega) (Nat.le_refl _) hsp1 (fun a b1 b2 b3 => ld9 a b1 b2 (by omega))
          (fun a b1 b2 => low9 a (by omega) (by omega))
      · have hx' : x.toNat ≠ i.toNat := fun e => hx (BitVec.eq_of_toNat_eq e)
        simp only [updK, hx, ite_false]
        have h1 := h.sp1
        exact (h.rows x x1 (by omega)).frame (by omega) hsp h1
          (fun a b1 b2 b3 => (ld9 a b1 b2 (by omega)).trans (s3 a b1 b2 b3))
          (fun a b1 b2 => (low9 a (by omega) (by omega)).trans
            (e3 a (ne_of_toNat (by omega)) (by omega) (by omega)))
  · rw [old9 _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)), f7 _ (ne_of_toNat (by omega)),
      f6 _ (ne_of_toNat (by omega)), f5 _ (ne_of_toNat (by omega)), w4]
  · rw [old9 _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)), f7 _ (ne_of_toNat (by omega)),
      f6 _ (ne_of_toNat (by omega)), w5]
  · rw [ld32_congr (m := m6) (by omega) (by
      rw [old9 _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)), f7 _ (ne_of_toNat (by omega))]), w6]
    rfl
  · have q := align8_toNat a
    rw [ld32_congr (m := m6) n1 (by
      rw [old9 _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)), f7 _ (ne_of_toNat (by omega))]),
      g6 a n1 n4]
    exact ld32_congr n1 (by rw [f5 _ (ne_of_toNat (by omega)), f4 _ (ne_of_toNat (by omega))])

end ConPanqueque.Lift.Vals

#print axioms ConPanqueque.Lift.Vals.ValRep.push
