import ConPanqueque.Lift.Trial.LvlModel
import ConPanqueque.Lift.Trial.EvalInv
import ConPanqueque.Lift.Trial.LvlInit
import ConLeche.Verify.Level

/-!
# Trial: levels in memory, and `lv_mk`

`LvRep C m a`: the rows and the table of the levels hold the levels of `a`.  **`lv_mk_wp`**: `lv_mk` is `putLvl`.
-/

namespace ConPanqueque.Lift.Lvl
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName lo32_small)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start
open ConLeche
open NM.L2 (Atoms)

variable {σ : Type}

/-! ### Bytes of a 32-bit word -/

theorem ld8_of_ld32 {C : Ctx} {m : W → W} {a v : W} (h : a.toNat % 8 = 0) (hv : ld32 C m a = some v) :
    ld8 C m a = some (BitVec.ofNat 64 (v.toNat % 256)) ∧ ld8 C m (a + 1) = some (BitVec.ofNat 64 (v.toNat / 256 % 256)) := by
  have hl := a.isLt
  have e1 : (a + 1).toNat = a.toNat + 1 := addK a 1 (by omega)
  have ea : align8 (a + 1) = a := BitVec.eq_of_toNat_eq (by rw [align8_toNat]; omega)
  rw [ld32_lo C m a h] at hv
  split at hv
  · rename_i hd
    obtain rfl := Option.some.inj hv
    rw [ld8_eq, ld8_eq, ea, align8_lo h, ite_eq_left hd, ite_eq_left hd, h, show (a + 1).toNat % 8 = 1 by omega]
    simp only [lo32, BitVec.toNat_ofNat]
    refine ⟨congrArg some (congrArg _ ?_), congrArg some (congrArg _ ?_)⟩ <;> omega
  · exact nomatch hv

/-! ### Rows -/

def LVA (j : Nat) : W := 86973087744 + nw j <<< (4 : Nat)

theorem LVA_toNat {j : Nat} (h : j < 2 ^ 28) : (LVA j).toNat = 86973087744 + 16 * j := by
  have e : (86973087744 : W).toNat = 86973087744 := rfl
  simp only [LVA, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, nw, BitVec.toNat_ofNat, e]; omega

/-- A row: tag, the two fields, the flags. -/
structure LvK where
  t : Nat
  x : Nat
  y : Nat
  fl : W

def bitP (L : Level) : W := if L.hasParam then 1 else 0
/-- The flag of a level that is zero under every assignment. -/
def bitZ (L : Level) : W := if Level.isEquiv L .zero = true then 2 else 0

theorem bitZ_iff {L : Level} : Level.isEquiv L .zero = true ↔ ∀ φ, L.eval φ = 0 := Level.isEquiv_iff

theorem bitZ_succ (L : Level) : bitZ (.succ L) = 0 := ite_eq_right fun h => by have q := bitZ_iff.mp h fun _ => 0; simp only [Level.eval] at q; omega
theorem bitZ_param (n : ConLeche.Name) : bitZ (.param n) = 0 := ite_eq_right fun h => by have q := bitZ_iff.mp h fun _ => 1; simp only [Level.eval] at q; omega
theorem bitZ_max (L L' : Level) : bitZ (.max L L') = bitZ L &&& bitZ L' := by
  have e : Level.isEquiv (.max L L') .zero = true ↔ Level.isEquiv L .zero = true ∧ Level.isEquiv L' .zero = true := by
    simp only [bitZ_iff, Level.eval]
    exact ⟨fun h => ⟨fun φ => by have := h φ; omega, fun φ => by have := h φ; omega⟩, fun h φ => by have := h.1 φ; have := h.2 φ; omega⟩
  unfold bitZ
  by_cases h1 : Level.isEquiv L .zero = true <;> by_cases h2 : Level.isEquiv L' .zero = true
  · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (e.mpr ⟨h1, h2⟩)]; decide
  · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right fun q => h2 (e.mp q).2]; decide
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right fun q => h1 (e.mp q).1]; decide
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right fun q => h1 (e.mp q).1]; decide
theorem bitZ_imax (L L' : Level) : bitZ (.imax L L') = bitZ L' := by
  have e : Level.isEquiv (.imax L L') .zero = true ↔ Level.isEquiv L' .zero = true := by
    simp only [bitZ_iff, Level.eval]
    refine ⟨fun h φ => ?_, fun h φ => ?_⟩
    · have := h φ; split at this <;> omega
    · rw [h φ]; rfl
  unfold bitZ
  by_cases h2 : Level.isEquiv L' .zero = true
  · rw [ite_eq_left h2, ite_eq_left (e.mpr h2)]
  · rw [ite_eq_right h2, ite_eq_right fun q => h2 (e.mp q)]

/-- The row `k`, whose children are below `n`, denotes `L`. -/
def LvDen (a : Atoms) (n t x y : Nat) (L : Level) : Prop :=
  (t = 1 ∧ y = 0 ∧ x < n ∧ L = .succ (a.lvl x)) ∨ (t = 2 ∧ x < n ∧ y < n ∧ L = .max (a.lvl x) (a.lvl y)) ∨
    (t = 3 ∧ x < n ∧ y < n ∧ L = .imax (a.lvl x) (a.lvl y)) ∨ (t = 4 ∧ y = 0 ∧ x < 2 ^ 28 ∧ L = .param (a.name x))

structure LvRow (C : Ctx) (m : W → W) (a : Atoms) (j : Nat) (k : LvK) : Prop where
  w0 : ld32 C m (LVA j) = some (nw k.x)
  w4 : ld32 C m (LVA j + 4) = some (nw k.y)
  w8 : ld32 C m (LVA j + 8) = some (nw k.t ||| k.fl <<< (8 : Nat))
  f4 : k.fl.toNat < 4
  fp : k.fl &&& 1 = bitP (a.lvl j)
  fz : k.fl &&& 2 = bitZ (a.lvl j)

def lkey (t x y : Nat) : W := nw t <<< (56 : Nat) ||| nw x <<< (28 : Nat) ||| nw y

theorem lkey_toNat {t x y : Nat} (ht : t < 256) (hx : x < 2 ^ 28) (hy : y < 2 ^ 28) :
    (lkey t x y).toNat = t * 2 ^ 56 + x * 2 ^ 28 + y := by
  have e1 : (nw t).toNat = t := by simp only [nw, BitVec.toNat_ofNat]; omega
  have e2 : (nw x).toNat = x := by simp only [nw, BitVec.toNat_ofNat]; omega
  have e3 : (nw y).toNat = y := by simp only [nw, BitVec.toNat_ofNat]; omega
  have h1 : t * 2 ^ 56 ||| x * 2 ^ 28 = t * 2 ^ 56 + x * 2 ^ 28 := by
    have := Nat.shiftLeft_add_eq_or_of_lt (a := t) (b := x * 2 ^ 28) (i := 56) (by omega)
    rw [Nat.shiftLeft_eq] at this; exact this.symm
  have h2 : (t * 2 ^ 28 + x) * 2 ^ 28 ||| y = (t * 2 ^ 28 + x) * 2 ^ 28 + y := by
    have := Nat.shiftLeft_add_eq_or_of_lt (a := t * 2 ^ 28 + x) (b := y) (i := 28) hy
    rw [Nat.shiftLeft_eq] at this; exact this.symm
  have h3 : (t * 2 ^ 28 + x) * 2 ^ 28 = t * 2 ^ 56 + x * 2 ^ 28 := by omega
  unfold lkey
  rw [BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, e1, e2, e3, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), h1, ← h3, h2]

def LvOwn (q : W) : Prop :=
  q.toNat = 68719476752 ∨ (86973087744 ≤ q.toNat ∧ q.toNat < 91268055040) ∨ T64.Own nLV.d nLV.p 28 q

structure LvRep (C : Ctx) (m : W → W) (a : Atoms) : Prop where
  cnt : m 68719476752 = nw a.nl
  pos : 0 < a.nl
  cap : a.nl ≤ 2 ^ 28
  zero : a.lvl 0 = .zero
  name : ∀ i j, a.name i = a.name j → i = j
  ex : ∃ (r : Nat → LvK) (f : W → W), (r 0).t = 0 ∧ (∀ j, j < a.nl → LvRow C m a j (r j)) ∧
    (∀ j, 0 < j → j < a.nl → LvDen a j (r j).t (r j).x (r j).y (a.lvl j)) ∧ T64.Map64 C m nLV.d nLV.p 28 f ∧
    (∀ j, 0 < j → j < a.nl → f (lkey (r j).t (r j).x (r j).y) = nw j) ∧
    ∀ k, f k ≠ 0 → ∃ j, 0 < j ∧ j < a.nl ∧ k = lkey (r j).t (r j).x (r j).y

/-- The memory of the level store is there. -/
structure DomL (C : Ctx) : Prop where
  reg : Region.Dom C
  ss : ∀ a : W, a.toNat % 8 = 0 → SSBn ≤ a.toNat → a.toNat < 148176371712 → C.dom a = true
  lv : ∀ a : W, a.toNat % 8 = 0 → 86973087744 ≤ a.toNat → a.toNat < 94489280512 → C.dom a = true

theorem LvDen.bd {a : Atoms} {n t x y : Nat} {L : Level} (h : LvDen a n t x y L) (hn : n ≤ 2 ^ 28) :
    0 < t ∧ t ≤ 4 ∧ x < 2 ^ 28 ∧ y < 2 ^ 28 := by
  rcases h with h | h | h | h <;> omega

/-- The fields tell the level. -/
theorem LvDen.det {a : Atoms} {n n' t x y : Nat} {L L' : Level} (h : LvDen a n t x y L) (h' : LvDen a n' t x y L') : L = L' := by
  rcases h with ⟨h1, -, -, h2⟩ | ⟨h1, -, -, h2⟩ | ⟨h1, -, -, h2⟩ | ⟨h1, -, -, h2⟩ <;>
    rcases h' with ⟨h3, -, -, h4⟩ | ⟨h3, -, -, h4⟩ | ⟨h3, -, -, h4⟩ | ⟨h3, -, -, h4⟩ <;>
    first | (exfalso; omega) | rw [h2, h4]

/-- The level tells the fields, if the children's ids are told by their levels. -/
theorem LvDen.inj {a : Atoms} {n n' t x y t' x' y' : Nat} {L : Level} (hn : ∀ i j, a.name i = a.name j → i = j)
    (hi : ∀ i j, i < n → j < n' → a.lvl i = a.lvl j → i = j) (h : LvDen a n t x y L) (h' : LvDen a n' t' x' y' L) :
    t = t' ∧ x = x' ∧ y = y' := by
  rcases h with ⟨h1, h5, h6, h2⟩ | ⟨h1, h5, h6, h2⟩ | ⟨h1, h5, h6, h2⟩ | ⟨h1, h5, h6, h2⟩ <;>
    rcases h' with ⟨h3, h7, h8, h4⟩ | ⟨h3, h7, h8, h4⟩ | ⟨h3, h7, h8, h4⟩ | ⟨h3, h7, h8, h4⟩ <;>
    rw [h2] at h4 <;> first
      | exact ⟨h1.trans h3.symm, hi _ _ h6 h8 (Level.succ.inj h4), h5.trans h7.symm⟩
      | exact ⟨h1.trans h3.symm, hi _ _ h5 h7 (Level.max.inj h4).1, hi _ _ h6 h8 (Level.max.inj h4).2⟩
      | exact ⟨h1.trans h3.symm, hi _ _ h5 h7 (Level.imax.inj h4).1, hi _ _ h6 h8 (Level.imax.inj h4).2⟩
      | exact ⟨h1.trans h3.symm, hn _ _ (Level.param.inj h4), h5.trans h7.symm⟩
      | exact nomatch h4

theorem LvDen.nz {a : Atoms} {n t x y : Nat} {L : Level} (h : LvDen a n t x y L) : L ≠ .zero := by
  rintro rfl
  rcases h with ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ <;> exact nomatch h

theorem LvDen.kids {a : Atoms} {n t x y : Nat} {L : Level} (h : LvDen a n t x y L) (hn : n ≤ a.nl) : Kids a L := by
  rcases h with ⟨-, -, h1, rfl⟩ | ⟨-, h1, h2, rfl⟩ | ⟨-, h1, h2, rfl⟩ | ⟨-, -, -, rfl⟩
  · exact ⟨x, by omega, rfl⟩
  · exact ⟨⟨x, by omega, rfl⟩, y, by omega, rfl⟩
  · exact ⟨⟨x, by omega, rfl⟩, y, by omega, rfl⟩
  · trivial

theorem LvDen.ext {a a' : Atoms} {n t x y : Nat} {L : Level} (h : LvDen a n t x y L) (hn : n ≤ a.nl) (hx : a.Ext a') : LvDen a' n t x y L := by
  rcases h with ⟨h0, h3, h1, rfl⟩ | ⟨h0, h1, h2, rfl⟩ | ⟨h0, h1, h2, rfl⟩ | ⟨h0, h1, h2, rfl⟩
  · exact .inl ⟨h0, h3, h1, by rw [hx.lvl x (by omega)]⟩
  · exact .inr (.inl ⟨h0, h1, h2, by rw [hx.lvl x (by omega), hx.lvl y (by omega)]⟩)
  · exact .inr (.inr (.inl ⟨h0, h1, h2, by rw [hx.lvl x (by omega), hx.lvl y (by omega)]⟩))
  · exact .inr (.inr (.inr ⟨h0, h1, h2, by rw [hx.name]⟩))

theorem LvRep.ok {C : Ctx} {m : W → W} {a : Atoms} (h : LvRep C m a) : LvOK a := by
  obtain ⟨r, f, r0, -, hd, -, h1, -⟩ := h.ex
  refine ⟨fun i => ?_, fun j hj => ?_⟩
  · induction i using Nat.strongRecOn with
    | ind i ih =>
      intro j hi hj e
      rcases Nat.eq_zero_or_pos i with rfl | i0
      · rcases Nat.eq_zero_or_pos j with rfl | j0
        · rfl
        · exact absurd (e.symm.trans h.zero) (hd j j0 hj).nz
      · rcases Nat.eq_zero_or_pos j with rfl | j0
        · exact absurd (e.trans h.zero) (hd i i0 hi).nz
        · have di := hd i i0 hi; have dj := hd j j0 hj
          rw [← e] at dj
          obtain ⟨e1, e2, e3⟩ := di.inj h.name (fun x y hx hy q => ih x hx y (by omega) (by omega) q) dj
          have q1 := h1 i i0 hi; have q2 := h1 j j0 hj
          rw [e1, e2, e3, q2] at q1
          have := h.cap
          exact (nw_inj (by omega) (by omega) q1).symm
  · rcases Nat.eq_zero_or_pos j with rfl | j0
    · rw [h.zero]; trivial
    · exact (hd j j0 hj).kids (Nat.le_of_lt hj)

theorem layLV {C : Ctx} (hD : DomL C) : T64.Lay C nLV.d nLV.p 28 := lay16 hD.reg (by decide)

theorem LvRow.addr {j : Nat} (h : j < 2 ^ 28) : (LVA j).toNat = 86973087744 + 16 * j ∧ (LVA j + 4).toNat = 86973087744 + 16 * j + 4 ∧
    (LVA j + 8).toNat = 86973087744 + 16 * j + 8 := by
  have e := LVA_toNat h
  exact ⟨e, by rw [show (LVA j + 4).toNat = (LVA j).toNat + 4 from addK _ 4 (by omega), e], by
    rw [show (LVA j + 8).toNat = (LVA j).toNat + 8 from addK _ 8 (by omega), e]⟩

theorem LvRow.frame {C : Ctx} {m m' : W → W} {a a' : Atoms} {j : Nat} {k : LvK} (h : LvRow C m a j k) (hj : j < 2 ^ 28)
    (hl : a'.lvl j = a.lvl j) (e : ∀ b : W, b.toNat % 4 = 0 → 86973087744 + 16 * j ≤ b.toNat → b.toNat < 86973087744 + 16 * j + 16 →
      ld32 C m' b = ld32 C m b) : LvRow C m' a' j k := by
  obtain ⟨e0, e4, e8⟩ := LvRow.addr hj
  exact ⟨(e _ (by omega) (by omega) (by omega)).trans h.w0, (e _ (by omega) (by omega) (by omega)).trans h.w4,
    (e _ (by omega) (by omega) (by omega)).trans h.w8, h.f4, by rw [hl]; exact h.fp, by rw [hl]; exact h.fz⟩

theorem LvRep.frame {C : Ctx} (hD : DomL C) {m m' : W → W} {a : Atoms} (h : LvRep C m a) (e : ∀ q, LvOwn q → m' q = m q) : LvRep C m' a := by
  obtain ⟨r, f, r0, h1, h2, h3, h4, h5⟩ := h.ex
  have hc := h.cap
  refine { h with cnt := (e _ (.inl rfl)).trans h.cnt, ex := ⟨r, f, r0, fun j hj => (h1 j hj).frame (by omega) rfl fun b b1 b2 b3 => ?_, h2,
    h3.frame (layLV hD) fun q hq => e q (.inr (.inr hq)), h4, h5⟩ }
  refine ld32_congr b1 (e _ (.inr (.inl ?_)))
  rw [align8_toNat]; omega

/-- The bytes of a row. -/
theorem LvRow.bytes {C : Ctx} {m : W → W} {a : Atoms} {j : Nat} {k : LvK} (h : LvRow C m a j k) (hj : j < 2 ^ 28) (ht : k.t ≤ 4) :
    ld8 C m (LVA j + 8) = some (nw k.t) ∧ ld8 C m (LVA j + 9) = some k.fl := by
  obtain ⟨e0, e4, e8⟩ := LvRow.addr hj
  obtain ⟨h1, h2⟩ := ld8_of_ld32 (by omega) h.w8
  have e9 : LVA j + 8 + 1 = LVA j + 9 := by rw [BitVec.add_assoc]; rfl
  rw [e9] at h2
  have hf := h.f4
  have key : ∀ (t : Nat) (fl : W), t ≤ 4 → fl.toNat < 4 → BitVec.ofNat 64 ((nw t ||| fl <<< (8 : Nat)).toNat % 256) = nw t ∧
      BitVec.ofNat 64 ((nw t ||| fl <<< (8 : Nat)).toNat / 256 % 256) = fl := by
    intro t fl h1 h2
    have hfl : fl = 0 ∨ fl = 1 ∨ fl = 2 ∨ fl = 3 := by
      have e0 : (0 : W).toNat = 0 := rfl
      have e1 : (1 : W).toNat = 1 := rfl
      have e2 : (2 : W).toNat = 2 := rfl
      have e3 : (3 : W).toNat = 3 := rfl
      have : fl.toNat = 0 ∨ fl.toNat = 1 ∨ fl.toNat = 2 ∨ fl.toNat = 3 := by omega
      rcases this with q | q | q | q
      · exact .inl (BitVec.eq_of_toNat_eq q)
      · exact .inr (.inl (BitVec.eq_of_toNat_eq q))
      · exact .inr (.inr (.inl (BitVec.eq_of_toNat_eq q)))
      · exact .inr (.inr (.inr (BitVec.eq_of_toNat_eq q)))
    have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> rcases hfl with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨k1, k2⟩ := key k.t k.fl ht hf
  rw [k1] at h1; rw [k2] at h2
  exact ⟨h1, h2⟩

/-- The flags of a level. -/
theorem LvRep.flags {C : Ctx} {m : W → W} {a : Atoms} (h : LvRep C m a) {j : Nat} (hj : j < a.nl) :
    ∃ fl, ld8 C m (LVA j + 9) = some fl ∧ fl.toNat < 4 ∧ fl &&& 1 = bitP (a.lvl j) ∧ fl &&& 2 = bitZ (a.lvl j) := by
  obtain ⟨r, f, r0, h1, h2, -⟩ := h.ex
  have hc := h.cap
  have ht : (r j).t ≤ 4 := by
    rcases Nat.eq_zero_or_pos j with rfl | j0
    · omega
    · exact ((h2 j j0 hj).bd (by omega)).2.1
  exact ⟨_, ((h1 j hj).bytes (by omega) ht).2, (h1 j hj).f4, (h1 j hj).fp, (h1 j hj).fz⟩

/-- The row of a level that is not zero. -/
theorem LvRep.row {C : Ctx} {m : W → W} {a : Atoms} (h : LvRep C m a) {j : Nat} (hj : j < a.nl) (h0 : a.lvl j ≠ .zero) :
    ∃ t x y, ld8 C m (LVA j + 8) = some (nw t) ∧ ld32 C m (LVA j) = some (nw x) ∧ ld32 C m (LVA j + 4) = some (nw y) ∧
      LvDen a j t x y (a.lvl j) := by
  obtain ⟨r, f, r0, h1, h2, -⟩ := h.ex
  have hc := h.cap
  have j0 : 0 < j := Nat.pos_of_ne_zero fun e => h0 (e ▸ h.zero)
  have hr := h1 j hj; have hd := h2 j j0 hj
  exact ⟨_, _, _, (hr.bytes (by omega) (hd.bd (by omega)).2.1).1, hr.w0, hr.w4, hd⟩

/-! ### `lv_mk` -/

/-- A level that is not stored has no key in the table. -/
theorem LvRep.miss {C : Ctx} {m : W → W} {a : Atoms} (h : LvRep C m a) {r : Nat → LvK} {f : W → W} {t x y : Nat} {L : Level}
    (h2 : ∀ j, 0 < j → j < a.nl → LvDen a j (r j).t (r j).x (r j).y (a.lvl j))
    (h4 : ∀ j, 0 < j → j < a.nl → f (lkey (r j).t (r j).x (r j).y) = nw j) (hL : LvDen a a.nl t x y L) (hf : f (lkey t x y) = 0) :
    ¬ Sto a L := by
  rintro ⟨j, hj, e⟩
  have hc := h.cap
  have j0 : 0 < j := Nat.pos_of_ne_zero fun q => hL.nz (by rw [← e, q]; exact h.zero)
  have hd := h2 j j0 hj
  rw [e] at hd
  obtain ⟨e1, e2, e3⟩ := hL.inj h.name (fun p q hp hq => h.ok.inj p q hp (by omega)) hd
  have := h4 j j0 hj
  rw [← e1, ← e2, ← e3, hf] at this
  exact absurd (nw_inj (a := 0) (by decide) (by omega) this) (by omega)

theorem LvRep.key {C : Ctx} {m : W → W} {a : Atoms} (h : LvRep C m a) {t x y t' x' y' : Nat} {n n' : Nat} {L L' : Level}
    (hL : LvDen a n t x y L) (hL' : LvDen a n' t' x' y' L') (hn : n ≤ a.nl) (hn' : n' ≤ a.nl) (e : lkey t x y = lkey t' x' y') :
    t = t' ∧ x = x' ∧ y = y' := by
  have hc := h.cap
  have b1 := hL.bd (by omega); have b2 := hL'.bd (by omega)
  have e := congrArg BitVec.toNat e
  rw [lkey_toNat (by omega) b1.2.2.1 b1.2.2.2, lkey_toNat (by omega) b2.2.2.1 b2.2.2.2] at e
  omega

theorem small4 {x : W} (h : x.toNat < 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  have : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 := by omega
  rcases this with q | q | q | q
  · exact .inl (BitVec.eq_of_toNat_eq q)
  · exact .inr (.inl (BitVec.eq_of_toNat_eq q))
  · exact .inr (.inr (.inl (BitVec.eq_of_toNat_eq q)))
  · exact .inr (.inr (.inr (BitVec.eq_of_toNat_eq q)))

/-- The flags the program gives a level. -/
def flagW (t : Nat) (fa fb : W) : W :=
  if t = 1 then fa &&& 1 else if t = 2 then (fa ||| fb) &&& 1 ||| fa &&& fb &&& 2 else if t = 3 then (fa ||| fb) &&& 1 ||| fb &&& 2 else 1

theorem flagW_ok {a : Atoms} {n t x y : Nat} {L : Level} (h : LvDen a n t x y L) {fa fb : W} (h1 : fa.toNat < 4) (h2 : fb.toNat < 4)
    (h3 : t ≠ 4 → fa &&& 1 = bitP (a.lvl x) ∧ fb &&& 1 = bitP (a.lvl y)) (h3' : t ≠ 4 → fa &&& 2 = bitZ (a.lvl x) ∧ fb &&& 2 = bitZ (a.lvl y)) :
    (flagW t fa fb).toNat < 4 ∧ flagW t fa fb &&& 1 = bitP L ∧ flagW t fa fb &&& 2 = bitZ L := by
  have key : ∀ fa fb : W, fa.toNat < 4 → fb.toNat < 4 → ∀ t, t = 1 ∨ t = 2 ∨ t = 3 → (flagW t fa fb).toNat < 4 ∧
      flagW t fa fb &&& 1 = (if t = 1 then fa &&& 1 else (fa &&& 1) ||| (fb &&& 1)) ∧
      flagW t fa fb &&& 2 = if t = 1 then 0 else if t = 2 then (fa &&& 2) &&& (fb &&& 2) else fb &&& 2 := by
    intro fa fb h1 h2 t ht
    rcases small4 h1 with rfl | rfl | rfl | rfl <;> rcases small4 h2 with rfl | rfl | rfl | rfl <;>
      rcases ht with rfl | rfl | rfl <;> decide
  have or : ∀ L L' : Level, bitP L ||| bitP L' = if (L.hasParam || L'.hasParam) = true then 1 else 0 := by
    intro L L'
    unfold bitP
    cases L.hasParam <;> cases L'.hasParam <;> decide
  rcases h with ⟨rfl, -, -, rfl⟩ | ⟨rfl, -, -, rfl⟩ | ⟨rfl, -, -, rfl⟩ | ⟨rfl, -, -, rfl⟩
  · obtain ⟨k1, k2, k3⟩ := key fa fb h1 h2 1 (.inl rfl)
    exact ⟨k1, k2.trans (h3 (by decide)).1, k3.trans (bitZ_succ _).symm⟩
  · obtain ⟨k1, k2, k3⟩ := key fa fb h1 h2 2 (.inr (.inl rfl))
    refine ⟨k1, k2.trans ?_, k3.trans ?_⟩
    · rw [ite_eq_right (by decide), (h3 (by decide)).1, (h3 (by decide)).2, or]; rfl
    · rw [ite_eq_right (by decide), ite_eq_left rfl, (h3' (by decide)).1, (h3' (by decide)).2, bitZ_max]
  · obtain ⟨k1, k2, k3⟩ := key fa fb h1 h2 3 (.inr (.inr rfl))
    refine ⟨k1, k2.trans ?_, k3.trans ?_⟩
    · rw [ite_eq_right (by decide), (h3 (by decide)).1, (h3 (by decide)).2, or]; rfl
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), (h3' (by decide)).2, bitZ_imax]
  · exact ⟨by show (1 : W).toNat < 4; decide, by show (1 : W) &&& 1 = 1; decide, by rw [bitZ_param]; show (1 : W) &&& 2 = 0; decide⟩

/-- **`lv_mk`** is `putLvl`. -/
theorem lv_mk_wp {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} {a : Atoms} (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s)
    (h : LvRep C s.mem a) (hf : DropOk s.ffi relName) {t x y : Nat} {L : Level} (hL : LvDen a a.nl t x y L) :
    wp (Nm.l_lv_mk C (nw t) (nw x) (nw y)) (fun w s' => SameF s.ffi s'.ffi ∧ ∃ j a', putLvl a L = (j, a') ∧ w = nw j ∧ LvRep C s'.mem a' ∧
      ∀ q, ¬ LvOwn q → s'.mem q = s.mem q) X s := by
  have hc := h.cap; have hp := h.pos
  obtain ⟨t0, t4, bx, by'⟩ := hL.bd hc
  obtain ⟨r, f, r0, h1, h2, h3, h4, h5⟩ := h.ex
  have hkn := lkey_toNat (t := t) (by omega) bx by'
  have hk0 : lkey t x y ≠ 0 := fun q => by
    rw [q] at hkn; have e : (0 : W).toNat = 0 := rfl; omega
  have hv := lkey_toNat (t := t) (by omega) bx by'
  unfold Nm.l_lv_mk
  show wp (Nm.s_lv_mk C _ _ _).1 _ _ _
  dsimp only [Nm.s_lv_mk]
  refine wp_ite (fun q => ?_) fun _ => wp_ite (fun _ => wp_throw (hX _)) fun _ => wp_retS ?_
  · exfalso
    have q := congrArg BitVec.toNat q
    rw [BitVec.toNat_or, BitVec.toNat_or, show (0 : W).toNat = 0 from rfl, nw_toNat (by omega)] at q
    have h1 : t ≤ t ||| (nw x).toNat := Nat.left_le_or
    have h2 : (t ||| (nw x).toNat) ≤ (t ||| (nw x).toNat) ||| (nw y).toNat := Nat.left_le_or
    omega
  refine wp_call ((T64.tab_get_wp (s := s.dec) (layLV hD) h3 hk0).imp ?_ fun _ _ _ x => wp_throw x)
  rintro w ⟨m1, c1, f1⟩ ⟨rfl, rfl, rfl⟩
  refine wp_ite (fun hw => ?_) fun hw => wp_pure ?_
  case refine_2 =>
    obtain ⟨j, j0, j1, e⟩ := h5 _ hw
    have hd := h2 j j0 j1
    obtain ⟨e1, e2, e3⟩ := h.key hL hd (Nat.le_refl _) (Nat.le_of_lt j1) e
    rw [← e1, ← e2, ← e3] at hd
    refine ⟨SameF.refl _, j, a, putLvl_stored h.ok j1 (hd.det hL), ?_, h, fun _ _ => rfl⟩
    show f (lkey t x y) = _
    rw [e]; exact h4 j j0 j1
  have hmiss := h.miss h2 h4 hL hw
  -- the flags of the children
  refine wp_popS (wp_seqI (fun vs s' => (⟨s.mem, c1, s.ffi⟩ : St σ) = s' ∧ ∃ fa fb, vs = [fb, fa, f (lkey t x y), lkey t x y, nw t, nw x, nw y] ∧ fa.toNat < 4 ∧ fb.toNat < 4 ∧
    (t ≠ 4 → (fa &&& 1 = bitP (a.lvl x) ∧ fb &&& 1 = bitP (a.lvl y)) ∧ fa &&& 2 = bitZ (a.lvl x) ∧ fb &&& 2 = bitZ (a.lvl y))) ?_ ?_)
  · refine wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, 0, 0, rfl, by decide, by decide, fun q2 => absurd ?_ q⟩
    · have xy : x < a.nl ∧ y < a.nl := by
        rcases hL with h | h | h | ⟨h, -⟩
        · omega
        · omega
        · omega
        · exact absurd (by rw [h]; rfl) q
      obtain ⟨fa, a1, a2, a3, a4⟩ := h.flags xy.1
      obtain ⟨fb, b1, b2, b3, b4⟩ := h.flags xy.2
      exact wp_ev (a := fa) (by exact a1) (wp_ev (a := fb) (by exact b1) (wp_pure ⟨rfl, fa, fb, rfl, a2, b2, fun _ => ⟨⟨a3, b3⟩, a4, b4⟩⟩))
    · exact fun q3 => q2 (nw_inj (by omega) (by decide) q3)
  rintro vs s' ⟨rfl, fa, fb, rfl, a2, b2, hab⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  obtain ⟨g1, g2, g2'⟩ := flagW_ok hL a2 b2 (fun q => (hab q).1) fun q => (hab q).2
  -- the flags of the new level
  refine wp_popS (wp_seqI (fun vs s' => (⟨s.mem, c1, s.ffi⟩ : St σ) = s' ∧ vs = [if t = 1 then fa &&& 1 else 1, fb, fa, f (lkey t x y), lkey t x y, nw t, nw x, nw y]) ?_ ?_)
  · refine wp_ite (fun q => wp_pure ⟨rfl, ?_⟩) fun q => wp_pure ⟨rfl, ?_⟩
    · rw [ite_eq_left (nw_inj (by omega) (by decide) q)]
    · rw [ite_eq_right fun e => q (by rw [e]; rfl)]
  rintro vs s' ⟨rfl, rfl⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero]
  refine wp_seqI (fun vs s' => (⟨s.mem, c1, s.ffi⟩ : St σ) = s' ∧ vs = [if t = 1 then fa &&& 1 else if t = 2 then (fa ||| fb) &&& 1 ||| fa &&& fb &&& 2 else 1,
    fb, fa, f (lkey t x y), lkey t x y, nw t, nw x, nw y]) ?_ ?_
  · refine wp_ite (fun q => wp_pure ⟨rfl, ?_⟩) fun q => wp_pure ⟨rfl, ?_⟩
    · obtain rfl := nw_inj (by omega) (by decide) q; rfl
    · have : t ≠ 2 := fun e => q (by rw [e]; rfl)
      rw [ite_eq_right this]
  rintro vs s' ⟨rfl, rfl⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero]
  refine wp_seqI (fun vs s' => (⟨s.mem, c1, s.ffi⟩ : St σ) = s' ∧ vs = [flagW t fa fb, fb, fa, f (lkey t x y), lkey t x y, nw t, nw x, nw y]) ?_ ?_
  · refine wp_ite (fun q => wp_pure ⟨rfl, ?_⟩) fun q => wp_pure ⟨rfl, ?_⟩
    · obtain rfl := nw_inj (by omega) (by decide) q; rfl
    · have : t ≠ 3 := fun e => q (by rw [e]; rfl)
      unfold flagW; rw [ite_eq_right this]
  rintro vs s' ⟨rfl, rfl⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero]
  generalize hfl : flagW t fa fb = fl at g1 g2 g2' ⊢
  have G : (68719476752 : W).toNat = 68719476752 := rfl
  have cG : C.dom 68719476752 = true := hD.reg.glob _ (by decide) (by decide) (by decide)
  refine wp_ev (a := nw a.nl) (by show ld64 C s.mem 68719476752 = _; rw [ld64, ite_eq_left cG, h.cnt]) ?_
  refine wp_ite (fun _ => wp_throw (hX _)) fun hcap => ?_
  have hcap : a.nl < 2 ^ 28 := by
    have q : ¬ (268435456 : W).toNat ≤ (nw a.nl).toNat := hcap
    rw [nw_toNat (by omega), show (268435456 : W).toNat = 268435456 from rfl] at q; omega
  obtain ⟨p0, p4, p8⟩ := LvRow.addr hcap
  have dA : ∀ q : W, 86973087744 ≤ q.toNat → q.toNat < 91268055040 → C.dom (align8 q) = true := fun q q1 q2 => by
    have := align8_toNat q; exact hD.lv _ (by omega) (by omega) (by omega)
  obtain ⟨n1, u1, u2, u3, u4⟩ := st32_frame (C := C) (m := s.mem) (a := LVA a.nl) (nw x) (by omega) (dA _ (by omega) (by omega))
  obtain ⟨n2, v1, v2, v3, v4⟩ := st32_frame (C := C) (m := n1) (a := LVA a.nl + 4) (nw y) (by omega) (dA _ (by omega) (by omega))
  obtain ⟨n3, w1, w2, w3, w4⟩ := st32_frame (C := C) (m := n2) (a := LVA a.nl + 8) (nw t ||| fl <<< (8 : Nat)) (by omega) (dA _ (by omega) (by omega))
  obtain ⟨n4, z1, z2, z3, z4⟩ := st64_frame (C := C) (m := n3) (a := 68719476752) (nw a.nl + 1) cG
  refine wp_upd (m := n1) (by exact u1) (wp_upd (m := n2) (by exact v1) (wp_upd (m := n3) (by exact w1) (wp_upd (m := n4) (by exact z1) (wp_popS (wp_seqS ?_)))))
  -- what the four stores leave
  have al : ∀ q : W, (align8 q).toNat = q.toNat / 8 * 8 := align8_toNat
  have o32 : ∀ q : W, q.toNat % 4 = 0 → 86973087744 ≤ q.toNat → q.toNat < 91268055040 →
      (q.toNat < 86973087744 + 16 * a.nl ∨ 86973087744 + 16 * a.nl + 16 ≤ q.toNat) → ld32 C n4 q = ld32 C s.mem q := fun q q1 q2 q3 q4 => by
    have := al q
    rw [z3 q q1 (ne_of_toNat (by omega)), w3 q q1 (ne_of_toNat (by omega)), v3 q q1 (ne_of_toNat (by omega)), u3 q q1 (ne_of_toNat (by omega))]
  have o64 : ∀ q : W, q.toNat ≠ 68719476752 → ¬ (86973087744 ≤ q.toNat ∧ q.toNat < 91268055040) → n4 q = s.mem q := fun q q1 q2 => by
    have a0 := al (LVA a.nl); have a4 := al (LVA a.nl + 4); have a8 := al (LVA a.nl + 8)
    rw [z4 q (ne_of_toNat (by omega)), w4 q (ne_of_toNat (by omega)), v4 q (ne_of_toNat (by omega)), u4 q (ne_of_toNat (by omega))]
  have q0 := al (LVA a.nl); have q4 := al (LVA a.nl + 4); have q8 := al (LVA a.nl + 8)
  have lo : ∀ k, k < 2 ^ 32 → lo32 (nw k) = nw k := fun k hk => lo32_small (by rw [nw_toNat hk]; exact hk)
  have tfl : lo32 (nw t ||| fl <<< (8 : Nat)) = nw t ||| fl <<< (8 : Nat) := by
    have ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
    rcases ht with rfl | rfl | rfl | rfl <;> rcases small4 g1 with e | e | e | e <;> rw [e] <;> decide
  have hx' := pushLvl_ext a L
  have tO : ∀ q, T64.Own nLV.d nLV.p 28 q → q.toNat ≠ 68719476752 ∧ ¬ (86973087744 ≤ q.toNat ∧ q.toNat < 91268055040) := fun q hq => by
    have e1 : nLV.d.toNat = 68719480832 := rfl
    have e2 : nLV.p.toNat = 153545080832 := rfl
    unfold T64.Own at hq; omega
  have hm4 : T64.Map64 C n4 nLV.d nLV.p 28 f := h3.frame (layLV hD) fun q hq => o64 q (tO q hq).1 (tO q hq).2
  refine wp_call ((T64.tab_put_wp (s := St.dec ⟨n4, c1, s.ffi⟩) (v := nw a.nl) hX (layLV hD) hm4 hk0 hf).imp ?_ fun _ _ _ x => wp_throw x)
  rintro _ s5 ⟨y1, y2, y3⟩
  have y3 : ∀ q, ¬ T64.Own nLV.d nLV.p 28 q → s5.mem q = n4 q := y3
  rw [lo _ (by omega)] at y2
  refine wp_pure (wp_pure ⟨y1, a.nl, _, putLvl_new hmiss, rfl, ?_, fun q hq => ?_⟩)
  case refine_2 =>
    simp only [LvOwn, not_or] at hq
    exact (y3 q hq.2.2).trans (o64 q hq.1 hq.2.1)
  have o5 : ∀ q : W, q.toNat % 4 = 0 → 86973087744 ≤ q.toNat → q.toNat < 91268055040 → ld32 C s5.mem q = ld32 C n4 q := fun q q1 q2 q3 => by
    refine ld32_congr q1 (y3 _ fun ho => (tO _ ho).2 ?_)
    rw [al]; omega
  have hnl : nw a.nl + 1 = nw (a.nl + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [nw, BitVec.toNat_add, BitVec.toNat_ofNat, show (1 : W).toNat = 1 from rfl]; omega
  obtain ⟨r', hr1, hr2⟩ : ∃ r' : Nat → LvK, r' a.nl = ⟨t, x, y, fl⟩ ∧ ∀ j, j ≠ a.nl → r' j = r j :=
    ⟨fun j => if j = a.nl then ⟨t, x, y, fl⟩ else r j, ite_eq_left rfl, fun j hj => ite_eq_right hj⟩
  refine ⟨?_, Nat.succ_pos _, hcap, ?_, h.name, r', _, ?_, fun j hj => ?_, fun j j0 hj => ?_, y2, fun j j0 hj => ?_, fun k hk => ?_⟩
  · rw [y3 _ fun ho => (tO _ ho).1 rfl, z2, hnl]
  · exact (hx'.ext.lvl 0 hp).trans h.zero
  · rw [hr2 0 (by omega)]; exact r0
  · dsimp only at hj
    by_cases e : j = a.nl
    · subst e
      rw [hr1]
      refine ⟨?_, ?_, ?_, g1, by dsimp only; rw [ite_eq_left rfl]; exact g2, by dsimp only; rw [ite_eq_left rfl]; exact g2'⟩
      · rw [o5 _ (by omega) (by omega) (by omega), z3 _ (by omega) (ne_of_toNat (by omega)), w3 _ (by omega) (ne_of_toNat (by omega)),
          v3 _ (by omega) (ne_of_toNat (by omega)), u2, lo _ (by omega)]
      · rw [o5 _ (by omega) (by omega) (by omega), z3 _ (by omega) (ne_of_toNat (by omega)), w3 _ (by omega) (ne_of_toNat (by omega)),
          v2, lo _ (by omega)]
      · rw [o5 _ (by omega) (by omega) (by omega), z3 _ (by omega) (ne_of_toNat (by omega)), w2, tfl]
    · rw [hr2 j e]
      have hj' : j < a.nl := by omega
      refine (h1 j hj').frame (by omega) (hx'.ext.lvl j hj') fun b b1 b2 b3 => ?_
      rw [o5 b b1 (by omega) (by omega), o32 b b1 (by omega) (by omega) (by omega)]
  · dsimp only at hj ⊢
    by_cases e : j = a.nl
    · subst e
      rw [hr1, ite_eq_left rfl]; exact hL.ext (Nat.le_refl _) hx'.ext
    · rw [hr2 j e, ite_eq_right e]
      exact (h2 j j0 (by omega)).ext (by omega) hx'.ext
  · dsimp only at hj
    unfold T64.fset
    by_cases e : j = a.nl
    · subst e; rw [hr1, ite_eq_left rfl]
    · rw [hr2 j e, ite_eq_right, h4 j j0 (by omega)]
      intro q
      have := h4 j j0 (by omega)
      rw [q, hw] at this
      exact absurd (nw_inj (a := 0) (by decide) (by omega) this) (by omega)
  · unfold T64.fset at hk
    split at hk
    · rename_i e; exact ⟨a.nl, hp, Nat.lt_succ_self _, by rw [hr1]; exact e⟩
    · obtain ⟨j, j0, j1, e⟩ := h5 k hk
      exact ⟨j, j0, Nat.lt_succ_of_lt j1, by rw [hr2 j (by omega)]; exact e⟩

end ConPanqueque.Lift.Lvl
#print axioms ConPanqueque.Lift.Lvl.LvRep.ok
#print axioms ConPanqueque.Lift.Lvl.LvRep.row
#print axioms ConPanqueque.Lift.Lvl.LvRep.frame
#print axioms ConPanqueque.Lift.Lvl.lv_mk_wp
