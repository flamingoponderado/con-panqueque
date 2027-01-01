import ConPanqueque.Lift.Checker.Tab8
import ConPanqueque.Lift.Checker.RegionReset

/-!
# `bg_trim`

The big numbers: row `i` holds the place of its limbs, their count and the hash of the number; the
table `T_BIG` finds a number by its limbs.  Between two regions the numbers no node refers to are
dropped: ids and limb space are used again.  `bg_trim_wp`: the numbers below the bound are kept
with their limbs.  `bigSpec`: so `region_reset` needs no assumption about it.
-/

namespace ConPanqueque.Lift
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact

/-- The low half of the word in which a write starts at its upper half. -/
theorem write_low {C : Ctx} {m : W → W} : ∀ (bs : List (BitVec 8)) (a : W) (c : W), MapB C a bs.length →
    (∀ x : W, a.toNat ≤ x.toNat → x.toNat < a.toNat + bs.length → align8 x = c → 4 ≤ x.toNat % 8) →
    lo32 (unwM (@panWriteBytearrayWord8HOL 64 _ a bs (wrapM m) (Dom C)
        (fun _ => Classical.propDecidable _) false) c) = lo32 (m c)
  | [], _, _, _, _ => rfl
  | b :: bs, a, c, h, hc => by
    rw [List.length_cons] at h hc
    have h1 := succ_toNat h.1
    have hd := h.2 a (Nat.le_refl _) (by omega)
    obtain ⟨m', e, -⟩ := write_any (m := m) bs _ h.tail
    have ih := write_low (m := m) bs _ c h.tail fun x x1 x2 => hc x (by omega) (by omega)
    rw [e] at ih
    rw [panWriteBytearrayWord8HOL, e]
    simp only [panMemStoreByteWord8HOL, panByteAlign_eq, wrapM, Dom, hd, ite_true]
    by_cases he : c = align8 a
    · have h4 := hc a (Nat.le_refl _) (by omega) he.symm
      rw [← ih, he]
      simp only [unwM, wrapM, ite_true, lo32]
      congr 1
      rw [setByte_toNat a _ _ _ rfl]
      have hi : a.toNat % 8 = 4 ∨ a.toNat % 8 = 5 ∨ a.toNat % 8 = 6 ∨ a.toNat % 8 = 7 := by omega
      rcases hi with hi | hi | hi | hi <;> rw [hi] <;> simp only [Nat.reducePow, Nat.reduceMul] <;> omega
    · rw [← ih]
      simp only [unwM, wrapM, he, ite_false]

/-- `wp_call_any`, with the half word before the array when it starts in the middle of a word. -/
theorem wp_call_half {σ : Type} {C : Ctx} {name : MlS} {a l : W} {k : PM σ SR} {Q : SR → St σ → Prop}
    {X : MlS → W → St σ → Prop} {s : St σ} (hf : RetOk s.ffi name) (h2 : MapB C a l.toNat)
    (h : ∀ m' f', SameF s.ffi f' →
      (∀ c, (∀ x : W, a.toNat ≤ x.toNat → x.toNat < a.toNat + l.toNat → align8 x ≠ c) →
        m' c = s.mem c) →
      (∀ c, (∀ x : W, a.toNat ≤ x.toNat → x.toNat < a.toNat + l.toNat → align8 x = c → 4 ≤ x.toNat % 8) →
        lo32 (m' c) = lo32 (s.mem c)) → wp k Q X { s with mem := m', ffi := f' }) :
    wp (PM.ffi C name 0 0 a l k) Q X s := by
  have h1 : MapB C 0 (0 : W).toNat := MapB.zero C 0
  have hc : ∃ f' nb, callFFIHOL s.ffi (.extCall name) (bytesAt s.mem 0 (0 : W).toNat)
      (bytesAt s.mem a l.toNat) = .ret f' nb ∧ SameF s.ffi f' ∧ nb.length = l.toNat := by
    obtain ⟨nb, e1, e2⟩ := hf s.ffi.ffiState (bytesAt s.mem 0 (0 : W).toNat) (bytesAt s.mem a l.toNat)
    unfold callFFIHOL
    split
    · exact ⟨_, _, rfl, SameF.refl _, bytesAt_length _ _ _⟩
    · rw [e1]; simp only [e2, ite_true]
      exact ⟨_, _, rfl, ⟨rfl, rfl⟩, e2.trans (bytesAt_length _ _ _)⟩
  obtain ⟨f', nb, e1, e2, e3⟩ := hc
  obtain ⟨m', e4, e5⟩ := write_any (m := s.mem) nb a (by rw [e3]; exact h2)
  have e6 := fun c => write_low (m := s.mem) nb a c (by rw [e3]; exact h2)
  rw [e4] at e6
  have := h m' f' e2 (by rw [← e3]; exact e5) (by rw [← e3]; exact e6)
  unfold wp at this ⊢
  simp only [PM.ffi, read_bytes _ _ h1, read_bytes _ _ h2, e1, e4, unwM_wrapM]
  exact this

end ConPanqueque.Lift

namespace ConPanqueque.Lift.T8
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Model
open ConPanqueque.Lift.Checker ConPanqueque.Lift.Memo

/-- Changes elsewhere. -/
theorem Rep.frame {C : Ctx} {m m' : W → W} {d p b nb : W} {cap ib bits : Nat} {slots : List (Option W)}
    (h : Rep C m d p cap ib b nb bits slots) (hL : Lay C d p cap) (e : ∀ a, Own d p cap a → m' a = m a) :
    Rep C m' d p cap ib b nb bits slots := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := h.sides.facts hL
  have hp := h.pows.1
  have sl : ∀ j, j < 2 ^ cap → m' (s8 b j) = m (s8 b j) := fun j hj => by
    obtain ⟨q1, -⟩ := h.sides.slot hL hj; exact e _ (.inr (by omega))
  exact { h with
    desc := h.desc.congr hL.d_fits fun a a1 a2 => e a (.inl ⟨a1, a2⟩)
    key := fun j o hj => (sl j (Nat.lt_of_lt_of_le (lt_len h hj) hp)).trans (h.key j o hj)
    z1 := fun j h1 h2 => (sl j h2).trans (h.z1 j h1 h2)
    z2 := fun j hj => by
      obtain ⟨q1, -⟩ := h.sides.symm.slot hL hj
      rw [e _ (.inr (by omega))]; exact h.z2 j hj }

/-- Another count. -/
theorem Desc.cnt {m : W → W} {d b nb : W} {bits cap ib n : Nat} (h : Desc m d b nb bits cap ib n)
    (hdf : d.toNat + 64 < 2 ^ 64) (n' : Nat) :
    Desc (upd1 m (d + 24) (BitVec.ofNat 64 n')) d b nb bits cap ib n' := by
  have q : ∀ j : Nat, j < 64 → j ≠ 24 → upd1 m (d + 24) (BitVec.ofNat 64 n') (d + BitVec.ofNat 64 j) =
      m (d + BitVec.ofNat 64 j) := fun j hj hn => by
    have := addK d j (by omega); have := addK d 24 (by omega)
    exact upd1_ne _ _ (ne_of_toNat (by
      show (d + BitVec.ofNat 64 j).toNat ≠ (d + BitVec.ofNat 64 24).toNat; omega))
  have q0 : upd1 m (d + 24) (BitVec.ofNat 64 n') d = m d := upd1_ne _ _ (ne_of_toNat (by
    have := addK d 24 (by omega); show d.toNat ≠ (d + BitVec.ofNat 64 24).toNat; omega))
  exact ⟨q0.trans h.d0, (q 8 (by decide) (by decide)).trans h.d1, (q 16 (by decide) (by decide)).trans h.d2,
    upd1_self _ _ _, (q 32 (by decide) (by decide)).trans h.d4, (q 40 (by decide) (by decide)).trans h.d5,
    (q 48 (by decide) (by decide)).trans h.d6, (q 56 (by decide) (by decide)).trans h.d7⟩

/-- A new word in the free slot the probe ends at. -/
theorem Rep.insert {C : Ctx} {m : W → W} {d p b nb x : W} {cap ib bits j : Nat} {slots : List (Option W)}
    (h : Rep C m d p cap ib b nb bits slots) (hL : Lay C d p cap) (hroom : OA.load slots < 2 ^ (bits - 1))
    (hx : x ≠ 0) (hj : slots[j]? = some none)
    (hput : OA.put id (home8 bits) slots x = slots.set j (some x))
    (hnew : ∀ (j : Nat) y, slots[j]? = some (some y) → y ≠ x) :
    Rep C (upd1 (upd1 m (s8 b j) x) (d + 24) (BitVec.ofNat 64 (OA.load slots + 1))) d p cap ib b nb bits
        (slots.set j (some x)) ∧ OA.load (slots.set j (some x)) = OA.load slots + 1 ∧
      ∀ y, (∃ j' : Nat, (slots.set j (some x))[j']? = some (some y)) ↔
        y = x ∨ ∃ j' : Nat, slots[j']? = some (some y) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := h.sides.facts hL
  obtain ⟨p1, p2, p3⟩ := h.pows
  have hap := hL.ap; have hdf := hL.d_fits; have hf := hL.fits
  simp only [Apart] at hap
  have hjl := (List.getElem?_eq_some_iff.mp hj).1
  have hjb := lt_len h hj
  obtain ⟨o1, -⟩ := h.sides.slot hL (j := j) (by omega)
  have d24 : (d + 24).toNat = d.toNat + 24 := addK d 24 (by omega)
  obtain ⟨hI', -, hm⟩ := OA.put_inv h.inv x (by rw [h.len]; omega)
  rw [hput] at hI' hm
  have hl := OA.load_set_none (x := x) slots j hj
  have hb : ∀ k, k < 2 ^ cap → k ≠ j →
      upd1 (upd1 m (s8 b j) x) (d + 24) (BitVec.ofNat 64 (OA.load slots + 1)) (s8 b k) = m (s8 b k) :=
    fun k k1 k2 => by
      obtain ⟨q1, -⟩ := h.sides.slot hL k1
      rw [upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega))]
  refine ⟨{ h with
    desc := by
      rw [hl]
      exact (h.desc.congr hdf fun a a1 a2 => upd1_ne _ _ (ne_of_toNat (by omega))).cnt hdf _
    len := by rw [List.length_set]; exact h.len
    inv := hI'
    key := fun k o hk => by
      by_cases e : j = k
      · subst e
        rw [OA.get_set_self hjl] at hk; obtain rfl := Option.some.inj hk
        rw [upd1_ne _ _ (ne_of_toNat (by omega)), upd1_self]; rfl
      · rw [OA.get_set_ne e] at hk
        have := lt_len h hk
        rw [hb k (by omega) (Ne.symm e)]; exact h.key k o hk
    ne := fun k hk => by
      by_cases e : j = k
      · subst e
        rw [OA.get_set_self hjl] at hk; exact hx (Option.some.inj (Option.some.inj hk))
      · rw [OA.get_set_ne e] at hk; exact h.ne k hk
    z1 := fun k k1 k2 => by rw [hb k k2 (by omega)]; exact h.z1 k k1 k2
    z2 := fun k k1 => by
      obtain ⟨q1, -⟩ := h.sides.symm.slot hL k1
      rw [upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega))]; exact h.z2 k k1 },
    hl, fun y => ?_⟩
  rw [hm]
  constructor
  · rintro (rfl | ⟨-, h⟩)
    · exact .inl rfl
    · exact .inr h
  · rintro (rfl | ⟨k, hk⟩)
    · exact .inl rfl
    · exact .inr ⟨hnew k y hk, k, hk⟩

end ConPanqueque.Lift.T8

namespace ConPanqueque.Lift.Big
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Model
open ConPanqueque.Lift.Checker ConPanqueque.Lift.Memo

variable {σ : Type}

def aB : W := 68719482048
def pB : W := 172335562752

/-- Row `i`. -/
def rowB (i : Nat) : W := 138512695296 + BitVec.ofNat 64 (16 * i)

/-- The word of number `i` in the table. -/
def bw (h i : Nat) : W := BitVec.ofNat 64 (h * 2 ^ 32 + i)

/-- The store holds the numbers `1 .. N - 1`: their limbs start at `off i`, `len i` of them, hash
`hs i`; those below `keep` belong to nodes. -/
structure BigRep (C : Ctx) (m : W → W) (N : Nat) (off len hs : Nat → Nat) (keep : Nat) : Prop where
  n0 : 1 ≤ N
  n1 : N ≤ 2 ^ 24
  bgn : m 68719478032 = BitVec.ofNat 64 N
  lp : m 68719478040 = BitVec.ofNat 64 (off N)
  kp : m 68719478152 = BitVec.ofNat 64 keep
  kn : keep ≤ N
  off1 : off 1 = 0
  step : ∀ i, 1 ≤ i → i < N → off (i + 1) = off i + (len i + 1) / 2 * 2
  pool : off N ≤ 2 ^ 32
  hlt : ∀ i, 1 ≤ i → i < N → hs i < 2 ^ 32 ∧ len i < 2 ^ 32
  r0 : ∀ i, 1 ≤ i → i < N → m (rowB i) = BitVec.ofNat 64 (off i)
  r1 : ∀ i, 1 ≤ i → i < N → m (rowB i + 8) = bw (hs i) (len i)
  tab : T8.Set8 C m aB pB 24 (fun x => ∃ i, 1 ≤ i ∧ i < N ∧ x = bw (hs i) i) (N - 1)

structure DomB (C : Ctx) : Prop where
  rows : ∀ a : W, a.toNat % 8 = 0 → 138512695296 ≤ a.toNat → a.toNat < 138512695296 + 2 ^ 28 → C.dom a = true
  pool : ∀ a : W, a.toNat % 8 = 0 → 317827579904 ≤ a.toNat → a.toNat < 317827579904 + 2 ^ 34 → C.dom a = true

/-- What `bg_trim` may write. -/
def TrimOwn (a : W) : Prop :=
  a.toNat = 68719478032 ∨ a.toNat = 68719478040 ∨ T8.Own aB pB 24 a ∨
    (317827579904 ≤ a.toNat ∧ a.toNat < 317827579904 + 2 ^ 34)

/-- The words of the big numbers. -/
def BigOwn (a : W) : Prop :=
  TrimOwn a ∨ a.toNat = 68719478152 ∨ (138512695296 ≤ a.toNat ∧ a.toNat < 138512695296 + 2 ^ 28)

theorem rowB_toNat {i : Nat} (h : i ≤ 2 ^ 24) : (rowB i).toNat = 138512695296 + 16 * i :=
  addK 138512695296 (16 * i) (by have : (138512695296 : W).toNat = 138512695296 := rfl; omega)

theorem rowB_8 {i : Nat} (h : i < 2 ^ 24) : (rowB i + 8).toNat = 138512695296 + 16 * i + 8 := by
  have := rowB_toNat (i := i) (by omega)
  exact (addK (rowB i) 8 (by omega)).trans (by omega)

theorem bw_toNat {h i : Nat} (h1 : h < 2 ^ 32) (h2 : i < 2 ^ 32) : (bw h i).toNat = h * 2 ^ 32 + i := by
  rw [bw, BitVec.toNat_ofNat]; omega

theorem layB {C : Ctx} (hC : Region.Dom C) : T8.Lay C aB pB 24 := by
  have e1 : aB.toNat = 68719482048 := rfl
  have e2 : pB.toNat = 172335562752 := rfl
  exact ⟨by decide, by decide, by decide, fun a a1 a2 a3 => hC.misc a a1 (by omega) (by omega), by decide, by decide,
    fun a a1 a2 a3 => hC.glob a a1 (by omega) (by omega), by unfold Apart; decide⟩

theorem ownB {a : W} (h : T8.Own aB pB 24 a) : (68719482048 ≤ a.toNat ∧ a.toNat < 68719482112) ∨
    (172335562752 ≤ a.toNat ∧ a.toNat < 172603998208) := by
  have e1 : aB.toNat = 68719482048 := rfl
  have e2 : pB.toNat = 172335562752 := rfl
  unfold T8.Own at h; omega

/-- The home of the word of a number, as the text computes it: from the hash alone. -/
theorem home_bw {h i bits : Nat} (h1 : h < 2 ^ 32) (h2 : i < 2 ^ 32) (hb : bits ≤ 28) (b : W) :
    b + (BitVec.ofNat 64 h <<< (32 : Nat)) >>> (64 - bits) <<< (3 : Nat) =
      T8.s8 b (T8.home8 bits (bw h i)) := by
  rw [T8.s8_shift]
  refine congrArg (T8.s8 b) ?_
  rw [T8.home8, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, bw_toNat h1 h2, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    show 64 - bits = 32 + (32 - bits) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  refine congrArg (· / 2 ^ (32 - bits)) ?_
  omega

theorem or_bw {h i : Nat} (h1 : h < 2 ^ 32) (h2 : i < 2 ^ 32) :
    BitVec.ofNat 64 h <<< (32 : Nat) ||| BitVec.ofNat 64 i = bw h i := by
  apply BitVec.eq_of_toNat_eq
  rw [bw_toNat h1 h2, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : h < 2 ^ 64), Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega), Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt h2]

theorem bw_inj {h h' i i' : Nat} (h1 : h < 2 ^ 32) (h2 : i < 2 ^ 32) (h3 : h' < 2 ^ 32) (h4 : i' < 2 ^ 32)
    (e : bw h i = bw h' i') : i = i' := by
  have := congrArg BitVec.toNat e
  rw [bw_toNat h1 h2, bw_toNat h3 h4] at this; omega

/-- The offsets grow. -/
theorem off_mono {N : Nat} {off len : Nat → Nat} (h : ∀ i, 1 ≤ i → i < N → off (i + 1) = off i + (len i + 1) / 2 * 2) :
    ∀ j i, 1 ≤ i → i + j ≤ N → off i ≤ off (i + j)
  | 0, _, _, _ => Nat.le_refl _
  | j + 1, i, h1, h2 => by
    have := off_mono h j i h1 (by omega)
    have := h (i + j) (by omega) (by omega)
    rw [← Nat.add_assoc]; omega

/-- What the ids below `n` put into the table. -/
def inB (hs : Nat → Nat) (n : Nat) (x : W) : Prop := ∃ i, 1 ≤ i ∧ i < n ∧ x = bw (hs i) i

/-- The state of the re-entry loop before number `i`: `m2` is the memory at its start. -/
def LInv (C : Ctx) (m2 : W → W) (ib : Nat) (hs : Nat → Nat) (i : Nat) (m : W → W) : Prop :=
  (∃ b nb bits slots, T8.Rep C m aB pB 24 ib b nb bits slots ∧ OA.load slots ≤ 2 ^ (bits - 1) ∧
    OA.load slots = i - 1 ∧ ∀ x, (∃ j : Nat, slots[j]? = some (some x)) ↔ inB hs i x) ∧
  ∀ a, ¬ T8.Own aB pB 24 a → m a = m2 a

theorem hi32_bw {h l : Nat} (h1 : h < 2 ^ 32) (h2 : l < 2 ^ 32) : hi32 (bw h l) = BitVec.ofNat 64 h := by
  rw [hi32, bw_toNat h1 h2]; congr 1; omega

set_option maxHeartbeats 1000000 in
/-- **`bg_trim` keeps the numbers below the bound, with their limbs.** -/
theorem bg_trim_wp {C : Ctx} {X : MlS → W → St σ → Prop} (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ}
    {N keep : Nat} {off len hs : Nat → Nat} (hC : Region.Dom C) (hB : DomB C)
    (h : BigRep C s.mem N off len hs keep) (hf : DropOk s.ffi relName) :
    wp (Nm.l_bg_trim C) (fun _ s' => SameF s.ffi s'.ffi ∧ (∃ N', max keep 1 ≤ N' ∧ N' ≤ N ∧
      BigRep C s'.mem N' off len hs keep ∧ ∀ j, j < off N' →
        ld32 C s'.mem (317827579904 + BitVec.ofNat 64 (4 * j)) =
          ld32 C s.mem (317827579904 + BitVec.ofNat 64 (4 * j))) ∧
      ∀ a, ¬ TrimOwn a → s'.mem a = s.mem a) X s := by
  have hL := layB hC
  have n0 := h.n0; have n1 := h.n1; have hkn := h.kn; have hpool := h.pool
  have eL : (317827579904 : W).toNat = 317827579904 := rfl
  have D : ∀ a : W, a.toNat % 8 = 0 → 68719476736 ≤ a.toNat → a.toNat < 68719484928 → C.dom a = true := fun a a1 a2 a3 => hC.glob a a1 a2 (by omega)
  have rd : ∀ (m : W → W) (a : W), a.toNat % 8 = 0 → 68719476736 ≤ a.toNat → a.toNat < 68719484928 →
      ld64 C m a = some (m a) := fun m a h1 h2 h3 => by rw [ld64, ite_eq_left (D a h1 h2 h3)]
  have same : wp (PM.pure (SR.retv 0)) (retQ fun _ s' => SameF s.ffi s'.ffi ∧ (∃ N', max keep 1 ≤ N' ∧ N' ≤ N ∧
      BigRep C s'.mem N' off len hs keep ∧ ∀ j, j < off N' →
        ld32 C s'.mem (317827579904 + BitVec.ofNat 64 (4 * j)) =
          ld32 C s.mem (317827579904 + BitVec.ofNat 64 (4 * j))) ∧
      ∀ a, ¬ TrimOwn a → s'.mem a = s.mem a) X s :=
    wp_pure ⟨SameF.refl _, ⟨N, by omega, Nat.le_refl _, h, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  show wp (Nm.s_bg_trim C).1 _ _ _
  dsimp only [Nm.s_bg_trim]
  refine wp_ev ((rd _ _ (by decide) (by decide) (by decide)).trans (congrArg some h.kp)) ?_
  have hkk : (BitVec.ofNat 64 keep).toNat = keep := by rw [BitVec.toNat_ofNat]; omega
  obtain ⟨K, hK⟩ : ∃ K, K = max keep 1 := ⟨_, rfl⟩
  have hKk : (BitVec.ofNat 64 K).toNat = K := by rw [BitVec.toNat_ofNat]; omega
  refine wp_retS (wp_seqM (fun vs s' => vs = [BitVec.ofNat 64 K] ∧ s = s') ?_ ?_)
  · refine wp_ite (fun h0 => wp_pure ⟨?_, rfl⟩) fun h0 => wp_pure ⟨?_, rfl⟩
    · have := congrArg BitVec.toNat h0
      rw [hkk, show (0 : W).toNat = 0 from rfl] at this
      obtain rfl : K = 1 := by omega
      rfl
    · have : keep ≠ 0 := fun e => h0 (by rw [e]; rfl)
      obtain rfl : K = keep := by omega
      rfl
  rintro _ _ ⟨rfl, rfl⟩
  refine wp_ev ((rd _ _ (by decide) (by decide) (by decide)).trans (congrArg some h.bgn)) ?_
  have hNN : (BitVec.ofNat 64 N).toNat = N := by rw [BitVec.toNat_ofNat]; omega
  refine wp_ite (fun _ => same) fun hlt => ?_
  have hKN : K < N := by
    have hlt := hlt
    simp only [List.getD_cons_zero, BitVec.le_def, hNN, hKk] at hlt; omega
  -- the first number to go
  have rK := rowB_toNat (i := K) (by omega)
  have eK : (138512695296 : W) + BitVec.ofNat 64 K <<< (4 : Nat) = rowB K := by
    rw [rowB]; congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, hKk, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have hoK : off K ≤ off N := by
    have := off_mono h.step (N - K) K (by omega) (by omega)
    rwa [show K + (N - K) = N by omega] at this
  refine wp_ev (a := BitVec.ofNat 64 (off K)) ?_ ?_
  · show ld64 C s.mem (138512695296 + BitVec.ofNat 64 K <<< (4 : Nat)) = _
    rw [eK, ld64, ite_eq_left (hB.rows _ (by omega) (by omega) (by omega)), h.r0 K (by omega) hKN]
  refine wp_ev ((rd _ _ (by decide) (by decide) (by decide)).trans (congrArg some h.lp)) ?_
  refine wp_ite (fun _ => same) fun _ => ?_
  refine wp_st64 (D _ (by decide) (by decide) (by decide)) (wp_st64 (D _ (by decide) (by decide) (by decide)) ?_)
  simp only [List.getD_cons_zero]
  generalize hm1 : upd1 (upd1 s.mem 68719478032 (BitVec.ofNat 64 K)) 68719478040 (BitVec.ofNat 64 (off K)) = m1
  have g1 : m1 68719478032 = BitVec.ofNat 64 K := by
    subst hm1; exact (upd1_ne _ _ (by decide)).trans (upd1_self _ _ _)
  have g2 : m1 68719478040 = BitVec.ofNat 64 (off K) := by subst hm1; exact upd1_self _ _ _
  have o1 : ∀ a : W, a.toNat ≠ 68719478032 → a.toNat ≠ 68719478040 → m1 a = s.mem a := fun a a1 a2 => by
    subst hm1; exact (upd1_ne _ _ (ne_of_toNat a2)).trans (upd1_ne _ _ (ne_of_toNat a1))
  clear hm1
  -- the limbs given back
  have t1 : ((BitVec.ofNat 64 (off K)) <<< (2 : Nat)).toNat = 4 * off K := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have t2 : ((317827579904 : W) + (BitVec.ofNat 64 (off K)) <<< (2 : Nat)).toNat = 317827579904 + 4 * off K := by
    rw [BitVec.toNat_add, t1, eL]; omega
  have t3 : ((BitVec.ofNat 64 (off N) - BitVec.ofNat 64 (off K)) <<< (2 : Nat)).toNat = 4 * (off N - off K) := by
    have : (BitVec.ofNat 64 (off N) - BitVec.ofNat 64 (off K)).toNat = off N - off K := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    rw [BitVec.toNat_shiftLeft, this, Nat.shiftLeft_eq]; omega
  refine wp_popS (wp_seqS (wp_call_half (s := ⟨m1, s.clock, s.ffi⟩) hf.hint.ret ⟨by omega, fun x x1 x2 => ?_⟩ ?_))
  · have := align8_toNat x
    exact hB.pool _ (by omega) (by omega) (by omega)
  intro m2 f2 hf2 o2 l2
  have o2 : ∀ c, _ → m2 c = m1 c := o2
  have l2 : ∀ c, _ → lo32 (m2 c) = lo32 (m1 c) := l2
  have o2' : ∀ a : W, ¬ (317827579904 ≤ a.toNat ∧ a.toNat < 317827579904 + 2 ^ 34) → m2 a = m1 a := fun a ha =>
    o2 a fun x x1 x2 e => ha (by have := align8_toNat x; rw [e] at this; omega)
  have lim : ∀ (m : W → W), (∀ a : W, 317827579904 ≤ a.toNat → a.toNat < 317827579904 + 2 ^ 34 → m a = m2 a) →
      ∀ j, j < off K → ld32 C m (317827579904 + BitVec.ofNat 64 (4 * j)) =
        ld32 C s.mem (317827579904 + BitVec.ofNat 64 (4 * j)) := fun m hm j hj => by
    have ej : ((317827579904 : W) + BitVec.ofNat 64 (4 * j)).toNat = 317827579904 + 4 * j :=
      addK 317827579904 (4 * j) (by omega)
    have ea := align8_toNat ((317827579904 : W) + BitVec.ofNat 64 (4 * j))
    rw [ej] at ea
    rw [ld32_eq C _ (by omega), ld32_eq C _ (by omega), hm _ (by omega) (by omega), ej]
    have e0 : m1 (align8 (317827579904 + BitVec.ofNat 64 (4 * j))) =
        s.mem (align8 (317827579904 + BitVec.ofNat 64 (4 * j))) := o1 _ (by omega) (by omega)
    by_cases hj4 : (317827579904 + 4 * j) % 8 = 0
    · simp only [hj4, ite_true]
      rw [l2 _ fun x x1 x2 e => ?_, e0]
      have := align8_toNat x; rw [e] at this; omega
    · simp only [hj4, ite_false]
      rw [o2 _ fun x x1 x2 e => ?_, e0]
      have := align8_toNat x; rw [e] at this; omega
  -- the table emptied
  obtain ⟨ib, b, nb, bits, slots, hR, -, -, -⟩ := h.tab
  have hR2 : T8.Rep C m2 aB pB 24 ib b nb bits slots := by
    have key : ∀ a, T8.Own aB pB 24 a → m2 a = s.mem a := fun a ha => by
      have := ownB ha
      exact (o2' a (by omega)).trans (o1 a (by omega) (by omega))
    exact hR.frame hL key
  refine wp_pure (T64.seq_call ((T8.tab_clear_wp (s := St.dec ⟨m2, s.clock, f2⟩) (keep := 12) hL hR2
    (hf.same hf2)).imp ?_ fun _ _ _ x => x))
  rintro _ ⟨m3, c3, f3⟩ ⟨hf3, ⟨bits3, sl3, hR3, hl3⟩, o3⟩
  have hf3 : SameF s.ffi f3 := hf2.trans hf3
  have o3 : ∀ a, ¬ T8.Own aB pB 24 a → m3 a = m2 a := o3
  have hR3 : T8.Rep C m3 aB pB 24 ib b nb bits3 sl3 := hR3
  have rest : ∀ a, ¬ TrimOwn a → m2 a = s.mem a := fun a ha => by
    simp only [TrimOwn, not_or] at ha
    exact (o2' a ha.2.2.2).trans (o1 a ha.1 ha.2.1)
  have rowOut : ∀ a : W, 138512695296 ≤ a.toNat → a.toNat < 138512695296 + 2 ^ 28 → ¬ TrimOwn a :=
    fun a a1 a2 ha => by
      rcases ha with ha | ha | ha | ha
      · omega
      · omega
      · have := ownB ha; omega
      · omega
  have rowT : ∀ a : W, 138512695296 ≤ a.toNat → a.toNat < 138512695296 + 2 ^ 28 → ¬ T8.Own aB pB 24 a :=
    fun a a1 a2 ha => rowOut a a1 a2 (.inr (.inr (.inl ha)))
  -- the kept numbers entered again
  refine wp_popS (wp_seqM (fun vs s' => SameF s.ffi s'.ffi ∧ LInv C m2 ib hs K s'.mem) ?_ ?_)
  · refine wp_while (fun vs s' => ∃ i, 1 ≤ i ∧ i ≤ K ∧ vs = [BitVec.ofNat 64 i, BitVec.ofNat 64 (off N),
      BitVec.ofNat 64 (off K), BitVec.ofNat 64 N, BitVec.ofNat 64 K] ∧ SameF s.ffi s'.ffi ∧ LInv C m2 ib hs i s'.mem) ?_
      ⟨1, by omega, by omega, rfl, hf3, ⟨b, nb, bits3, sl3, hR3, hl3 ▸ Nat.zero_le _, hl3, fun x => ⟨fun ⟨j, hj⟩ =>
        absurd hj (T64.load_zero hl3 j x), fun ⟨i, i1, i2, _⟩ => by omega⟩⟩, o3⟩
    rintro _ ⟨m, c, f⟩ ⟨i, i1, i2, rfl, hff, hI, ho⟩
    have hii : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat]; omega
    refine ⟨_, rfl, fun h0 => ?_, fun h1 => ?_⟩
    · have := b2w.mp h0
      simp only [List.getD_cons_zero, List.getD_cons_succ, BitVec.lt_def, hii, hKk] at this
      obtain rfl : i = K := by omega
      exact ⟨hff, hI, ho⟩
    have hiK : i < K := by
      have := Decidable.byContradiction fun hn => h1 (b2w.mpr hn)
      simp only [List.getD_cons_zero, List.getD_cons_succ, BitVec.lt_def, hii, hKk] at this; exact this
    obtain ⟨b1, nb1, bs1, sl1, hR1, hl1, hn1, hA1⟩ := hI
    have ho : ∀ a, ¬ T8.Own aB pB 24 a → m a = m2 a := ho
    have hff : SameF s.ffi f := hff
    have hR1 : T8.Rep C m aB pB 24 ib b1 nb1 bs1 sl1 := hR1
    obtain ⟨hh, hlen⟩ := h.hlt i i1 (by omega)
    have r8 := rowB_8 (i := i) (by omega)
    have r12 : (rowB i + 12).toNat = 138512695296 + 16 * i + 12 := by
      have := rowB_toNat (i := i) (by omega)
      exact (addK (rowB i) 12 (by omega)).trans (by omega)
    have ea : align8 (rowB i + 12) = rowB i + 8 := by
      apply BitVec.eq_of_toNat_eq
      have := align8_toNat (rowB i + 12); omega
    have eI : (138512695296 : W) + BitVec.ofNat 64 i <<< (4 : Nat) = rowB i := by
      rw [rowB]; congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, hii, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    refine wp_ev (a := BitVec.ofNat 64 (hs i)) ?_ ?_
    · show ld32 C m (138512695296 + BitVec.ofNat 64 i <<< (4 : Nat) + 12) = _
      rw [eI, ld32_eq C _ (by omega), ea, ite_eq_left (hB.rows _ (by omega) (by omega) (by omega)),
        ite_eq_right (by omega), ho _ (rowT _ (by omega) (by omega)), rest _ (rowOut _ (by omega) (by omega)),
        h.r1 i i1 (by omega), hi32_bw hh hlen]
    refine wp_ev ((hL.rd m (k := 24) (by decide) (by decide)).trans (congrArg some hR1.desc.d3))
      (wp_ev ((hL.rd m (k := 32) (by decide) (by decide)).trans (congrArg some hR1.desc.d4)) ?_)
    obtain ⟨p1, p2, p3⟩ := hR1.pows
    have p24 : 2 ^ bs1 ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) hR1.le
    have elt : (BitVec.ofNat 64 (2 ^ (bs1 - 1)) ≤ (BitVec.ofNat 64 (OA.load sl1) : W)) ↔
        2 ^ (bs1 - 1) ≤ OA.load sl1 := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    refine wp_popS (wp_seqM (fun vs s' => vs = [BitVec.ofNat 64 (hs i), BitVec.ofNat 64 i, BitVec.ofNat 64 (off N),
      BitVec.ofNat 64 (off K), BitVec.ofNat 64 N, BitVec.ofNat 64 K] ∧ SameF s.ffi s'.ffi ∧
      (∃ b nb bits slots, T8.Rep C s'.mem aB pB 24 ib b nb bits slots ∧ OA.load slots < 2 ^ (bits - 1) ∧
        OA.load slots = i - 1 ∧ ∀ x, (∃ j : Nat, slots[j]? = some (some x)) ↔ inB hs i x) ∧
      ∀ a, ¬ T8.Own aB pB 24 a → s'.mem a = m2 a) ?_ ?_)
    · refine wp_ite (fun hge => ?_) fun hge => wp_pure ⟨rfl, hff, ⟨b1, nb1, bs1, sl1, hR1, ?_, hn1, hA1⟩, ho⟩
      · have g := T8.itab_grow_wp hX (s := St.dec (St.dec ⟨m, c, f⟩)) hL hR1 hl1 (hf.same hff)
        rw [show aB = 68719482048 from rfl] at g
        refine wp_call (g.imp ?_ fun _ _ _ x => wp_throw x)
        rintro _ ⟨m4, c4, f4⟩ ⟨hf4, ⟨B4, sl4, hB4, hR4, hl4, hA4⟩, o4⟩
        have hR4 : T8.Rep C m4 aB pB 24 ib nb1 b1 B4 sl4 := hR4
        refine wp_pure ⟨rfl, hff.trans hf4, ⟨nb1, b1, B4, sl4, hR4, ?_, hl4.trans hn1,
          fun x => (hA4 x).trans (hA1 x)⟩, fun a ha => (o4 a ha).trans (ho a ha)⟩
        rw [hl4]; omega
      · exact Nat.lt_of_not_le fun q => hge (elt.mpr q)
    rintro _ ⟨m5, c5, f5⟩ ⟨rfl, hf5, ⟨b5, nb5, bs5, sl5, hR5, hl5, hn5, hA5⟩, o5⟩
    have hR5 : T8.Rep C m5 aB pB 24 ib b5 nb5 bs5 sl5 := hR5
    have o5 : ∀ a, ¬ T8.Own aB pB 24 a → m5 a = m2 a := o5
    have hf5 : SameF s.ffi f5 := hf5
    obtain ⟨q1, q2, q3⟩ := hR5.pows
    have q24 := hR5.le; have qlo := hR5.lo; have qil := hR5.il
    obtain ⟨g1', g2', g3', g4', g5', g6', g7'⟩ := hR5.sides.facts hL
    have hfit := hL.fits
    have hsh : (BitVec.ofNat 64 (64 - bs5)).toNat = 64 - bs5 := by rw [BitVec.toNat_ofNat]; omega
    refine wp_ev ((hL.rd0 m5).trans (congrArg some hR5.desc.d0))
      (wp_ev ((hL.rd m5 (k := 8) (by decide) (by decide)).trans (congrArg some hR5.desc.d1)) ?_)
    refine wp_ite (fun _ => ?_) fun hn => absurd (by rw [hsh]; omega) hn
    generalize hx : bw (hs i) i = x
    have hx0 : x ≠ 0 := fun e => by
      have := congrArg BitVec.toNat (hx.trans e)
      rw [bw_toNat hh (by omega), show (0 : W).toNat = 0 from rfl] at this; omega
    have hnew : ∀ (j : Nat) y, sl5[j]? = some (some y) → y ≠ x := fun j y hy e => by
      obtain ⟨i', j1, j2, j3⟩ := (hA5 y).mp ⟨j, hy⟩
      have := bw_inj (h.hlt i' j1 (by omega)).1 (by omega) hh (by omega) (j3.symm.trans (e.trans hx.symm))
      omega
    refine wp_popS (wp_seqM (fun vs s' => ∃ j, sl5[j]? = some none ∧
      OA.put id (T8.home8 bs5) sl5 x = sl5.set j (some x) ∧
      vs = [T8.s8 b5 j, BitVec.ofNat 64 (hs i), BitVec.ofNat 64 i, BitVec.ofNat 64 (off N),
        BitVec.ofNat 64 (off K), BitVec.ofNat 64 N, BitVec.ofNat 64 K] ∧ s'.mem = m5 ∧ s'.ffi = f5) ?_ ?_)
    · show wp (PM.while _ _ ((b5 + (BitVec.ofNat 64 (hs i) <<< (32 : Nat)) >>> (BitVec.ofNat 64 (64 - bs5)).toNat
        <<< (3 : Nat)) :: _)) _ _ _
      rw [hsh, home_bw (i := i) hh (by omega) (by omega), hx]
      refine wp_probeC hR5.inv x (fun j => [T8.s8 b5 j, BitVec.ofNat 64 (hs i), BitVec.ofNat 64 i,
        BitVec.ofNat 64 (off N), BitVec.ofNat 64 (off K), BitVec.ofNat 64 N, BitVec.ofNat 64 K])
        (fun s' => s'.mem = m5 ∧ s'.ffi = f5) ?_ ⟨rfl, rfl⟩
      rintro j o' ⟨m6, c6, f6⟩ ⟨hm6, hf6⟩ ho' hp
      obtain rfl : m6 = m5 := hm6
      obtain rfl : f6 = f5 := hf6
      have hR5 : T8.Rep C m6 aB pB 24 ib b5 nb5 bs5 sl5 := hR5
      have hj := T8.lt_len hR5 ho'
      obtain ⟨n1', nd1⟩ := hR5.sides.slot hL (j := j) (by omega)
      refine ⟨T8.sw o', by show ld64 C m6 (T8.s8 b5 j) = _; rw [ld64, ite_eq_left nd1, hR5.key j o' ho'],
        fun hz => ?_, fun hn => ?_⟩
      · cases o' with
        | some y => exact absurd ho' (by rw [show y = 0 from hz]; exact hR5.ne j)
        | none =>
          exact ⟨j, ho', by
            have hp := hp fun _ e => nomatch e
            unfold OA.put; simp only [id_eq]; rw [hp], rfl, rfl, rfl⟩
      · cases o' with
        | none => exact absurd rfl hn
        | some y =>
          obtain ⟨x1, x2⟩ := T8.s8_next (b := b5) (bits := bs5) (i := j) (by omega) hj
          refine wp_ev ((hL.rd m6 (k := 16) (by decide) (by decide)).trans (congrArg some hR5.desc.d2)) ?_
          refine wp_ite (fun hq => wp_ev ((hL.rd0 m6).trans (congrArg some hR5.desc.d0)) (wp_pure ?_))
            fun hq => wp_pure ?_
          · exact ⟨by rw [hR5.len]; exact congrArg (fun z => [z, BitVec.ofNat 64 (hs i), BitVec.ofNat 64 i,
              BitVec.ofNat 64 (off N), BitVec.ofNat 64 (off K), BitVec.ofNat 64 N, BitVec.ofNat 64 K]) (x1 hq),
              ⟨rfl, rfl⟩, y, rfl, hnew j y ho'⟩
          · exact ⟨by rw [hR5.len]; exact congrArg (fun z => [z, BitVec.ofNat 64 (hs i), BitVec.ofNat 64 i,
              BitVec.ofNat 64 (off N), BitVec.ofNat 64 (off K), BitVec.ofNat 64 N, BitVec.ofNat 64 K]) (x2 hq),
              ⟨rfl, rfl⟩, y, rfl, hnew j y ho'⟩
    · rintro _ ⟨m6, c6, f6⟩ ⟨j, hj, hput, rfl, hm6, hf6⟩
      obtain rfl : m6 = m5 := hm6
      obtain rfl : f6 = f5 := hf6
      have hR5 : T8.Rep C m6 aB pB 24 ib b5 nb5 bs5 sl5 := hR5
      have hjb := T8.lt_len hR5 hj
      obtain ⟨n1', nd1⟩ := hR5.sides.slot hL (j := j) (by omega)
      obtain ⟨hR7, hl7, hA7⟩ := hR5.insert hL hl5 hx0 hj hput hnew
      have d24 : (aB + 24).toNat = 68719482072 := rfl
      have hown : ∀ j : Nat, j < 2 ^ 24 → T8.Own aB pB 24 (T8.s8 b5 j) := fun j hj => by
        obtain ⟨z1, -⟩ := hR5.sides.slot hL hj; exact .inr (by omega)
      have hne : aB + 24 ≠ T8.s8 b5 j := ne_of_toNat (by
        have : pB.toNat = 172335562752 := rfl
        omega)
      refine wp_st64 nd1 ?_
      refine wp_ev (a := BitVec.ofNat 64 (OA.load sl5)) ?_ ?_
      · exact (hL.rd _ (k := 24) (by decide) (by decide)).trans
          (congrArg some ((upd1_ne _ _ hne).trans hR5.desc.d3))
      refine wp_st64 (hC.glob _ (by decide) (by decide) (by decide)) (wp_pure ?_)
      refine ⟨i + 1, by omega, by omega, ?_, hf5, ⟨b5, nb5, bs5, sl5.set j (some x), ?_, by omega, by omega,
        fun y => ?_⟩, fun a ha => ?_⟩
      · show [BitVec.ofNat 64 i + 1, _, _, _, _] = _
        rw [show BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) from by rw [BitVec.ofNat_add]; rfl]
      · have e : BitVec.ofNat 64 (OA.load sl5) + 1 = BitVec.ofNat 64 (OA.load sl5 + 1) := by
          rw [BitVec.ofNat_add]; rfl
        rw [← e] at hR7
        show T8.Rep C (upd1 (upd1 m6 (T8.s8 b5 j) (BitVec.ofNat 64 (hs i) <<< (32 : Nat) ||| BitVec.ofNat 64 i))
          (aB + 24) (BitVec.ofNat 64 (OA.load sl5) + 1)) _ _ _ _ _ _ _ _
        rw [or_bw hh (by omega), hx]; exact hR7
      · rw [hA7, hA5]
        constructor
        · rintro (rfl | ⟨i', j1, j2, j3⟩)
          · exact ⟨i, i1, by omega, hx.symm⟩
          · exact ⟨i', j1, by omega, j3⟩
        · rintro ⟨i', j1, j2, j3⟩
          by_cases e : i' = i
          · subst e; exact .inl (j3.trans hx)
          · exact .inr ⟨i', j1, by omega, j3⟩
      · show upd1 (upd1 m6 (T8.s8 b5 j) _) (aB + 24) _ a = _
        rw [upd1_ne _ _ (fun e : a = aB + 24 => ha (by rw [e]; exact .inl (by decide))),
          upd1_ne _ _ (fun e : a = T8.s8 b5 j => ha (by rw [e]; exact hown j (by omega)))]
        exact o5 a ha
  · rintro _ ⟨m8, c8, f8⟩ ⟨hf8, ⟨b8, nb8, bs8, sl8, hR8, hl8, hn8, hA8⟩, o8⟩
    have o8 : ∀ a, ¬ T8.Own aB pB 24 a → m8 a = m2 a := o8
    have fr : ∀ a, ¬ TrimOwn a → m8 a = s.mem a := fun a ha =>
      (o8 a fun q => ha (.inr (.inr (.inl q)))).trans (rest a ha)
    have nt : ∀ a : W, 68719478032 ≤ a.toNat → a.toNat < 68719482048 → ¬ T8.Own aB pB 24 a := fun a a1 a2 q => by
      have := ownB q; omega
    refine wp_pure ⟨hf8, ⟨K, by omega, by omega, ?_, fun j hj => lim m8 (fun a a1 a2 => o8 a fun q => by
      have := ownB q; omega) j hj⟩, fr⟩
    exact {
      n0 := by omega
      n1 := by omega
      bgn := (o8 _ (nt _ (by decide) (by decide))).trans ((o2' _ (by decide)).trans g1)
      lp := (o8 _ (nt _ (by decide) (by decide))).trans ((o2' _ (by decide)).trans g2)
      kp := (fr _ (by
        rintro (q | q | q | q)
        · exact absurd q (by decide)
        · exact absurd q (by decide)
        · exact nt _ (by decide) (by decide) q
        · exact absurd q (by decide))).trans h.kp
      kn := by omega
      off1 := h.off1
      step := fun i a b => h.step i a (by omega)
      pool := by omega
      hlt := fun i a b => h.hlt i a (by omega)
      r0 := fun i a b => by
        have := rowB_toNat (i := i) (by omega)
        exact (fr _ (rowOut _ (by omega) (by omega))).trans (h.r0 i a (by omega))
      r1 := fun i a b => by
        have := rowB_8 (i := i) (by omega)
        exact (fr _ (rowOut _ (by omega) (by omega))).trans (h.r1 i a (by omega))
      tab := ⟨ib, b8, nb8, bs8, sl8, hR8, hl8, hn8.symm, fun x => (hA8 x).symm⟩ }

/-! ### `bg_trim` inside `region_reset` -/

/-- At least the numbers below `keep`, at most those below `B`, with their limbs `lim`. -/
def Kept (C : Ctx) (off len hs : Nat → Nat) (keep B : Nat) (lim : Nat → Option W) (m : W → W) : Prop :=
  ∃ N, (max keep 1 ≤ N ∧ N ≤ B) ∧ BigRep C m N off len hs keep ∧
    ∀ j, j < off N → ld32 C m (317827579904 + BitVec.ofNat 64 (4 * j)) = lim j

theorem BigRep.frame {C : Ctx} {m m' : W → W} {N keep : Nat} {off len hs : Nat → Nat} (hC : Region.Dom C)
    (h : BigRep C m N off len hs keep) (e : ∀ a, BigOwn a → m' a = m a) : BigRep C m' N off len hs keep := by
  have n1 := h.n1
  obtain ⟨ib, b, nb, bits, slots, hR, h1, h2, h3⟩ := h.tab
  exact { h with
    bgn := (e _ (.inl (.inl (by decide)))).trans h.bgn
    lp := (e _ (.inl (.inr (.inl (by decide))))).trans h.lp
    kp := (e _ (.inr (.inl (by decide)))).trans h.kp
    r0 := fun i a b => by
      have := rowB_toNat (i := i) (by omega)
      exact (e _ (.inr (.inr (by omega)))).trans (h.r0 i a b)
    r1 := fun i a b => by
      have := rowB_8 (i := i) (by omega)
      exact (e _ (.inr (.inr (by omega)))).trans (h.r1 i a b)
    tab := ⟨ib, b, nb, bits, slots, hR.frame (layB hC) fun a ha => e a (.inl (.inr (.inr (.inl ha)))), h1, h2, h3⟩ }

theorem Kept.frame {C : Ctx} {m m' : W → W} {keep B : Nat} {off len hs : Nat → Nat} {lim : Nat → Option W}
    (hC : Region.Dom C) (h : Kept C off len hs keep B lim m) (e : ∀ a, BigOwn a → m' a = m a) :
    Kept C off len hs keep B lim m' := by
  obtain ⟨N, h1, h2, h3⟩ := h
  refine ⟨N, h1, h2.frame hC e, fun j hj => ?_⟩
  have hp := h2.pool
  have ej : ((317827579904 : W) + BitVec.ofNat 64 (4 * j)).toNat = 317827579904 + 4 * j :=
    addK 317827579904 (4 * j) (by have : (317827579904 : W).toNat = 317827579904 := rfl; omega)
  have ea := align8_toNat ((317827579904 : W) + BitVec.ofNat 64 (4 * j))
  rw [ej] at ea
  rw [← h3 j hj, ld32_eq C _ (by omega), ld32_eq C _ (by omega),
    e _ (.inl (.inr (.inr (.inr (by omega)))))]

/-- The words of the big numbers, as ranges. -/
theorem bigOwn_range {a : W} (h : BigOwn a) : a.toNat = 68719478032 ∨ a.toNat = 68719478040 ∨ a.toNat = 68719478152 ∨
      (68719482048 ≤ a.toNat ∧ a.toNat < 68719482112) ∨ (172335562752 ≤ a.toNat ∧ a.toNat < 172603998208) ∨
      (317827579904 ≤ a.toNat ∧ a.toNat < 335007449088) ∨ (138512695296 ≤ a.toNat ∧ a.toNat < 138781130752) := by
  rcases h with (h | h | h | h) | h | h
  · omega
  · omega
  · have := ownB h; omega
  · omega
  · omega
  · omega

theorem bigOwn_apart {a : W} (h : BigOwn a) : ¬ Region.RegOwn a := by
  have hr := bigOwn_range h
  have e1 : Region.EP.toNat = 68719477936 := rfl
  have e2 : Region.aVT.toNat = 68719481216 := rfl
  have e3 : Region.aFT.toNat = 68719481280 := rfl
  have e4 : Region.aEV.toNat = 68719481344 := rfl
  have e5 : Region.pVT.toNat = 181732900864 := rfl
  have e6 : Region.pFT.toNat = 183880384512 := rfl
  have e7 : Region.pEV.toNat = 186027868160 := rfl
  have e8 : Region.MP.toNat = 68719479296 := rfl
  rintro ((q | q | q | q | q | q | q | q) | q)
  · unfold Region.isCtr at q; omega
  · have := congrArg BitVec.toNat q; omega
  · unfold Region.isRow at q; omega
  · unfold Region.isCache at q; omega
  · unfold T64.Own4 at q; omega
  · unfold T64.Own4 at q; omega
  · unfold T64.Own4 at q; omega
  · have := Region.allTabs_own q; omega
  · have := congrArg BitVec.toNat q; omega

/-- **What `region_reset` needs of `bg_trim` holds.** -/
theorem bigSpec {C : Ctx} (hC : Region.Dom C) (hB : DomB C) (off len hs : Nat → Nat) (keep B : Nat)
    (lim : Nat → Option W) : Region.BgSpec σ C (Kept C off len hs keep B lim) BigOwn where
  apart := fun _ => bigOwn_apart
  frame := fun _ _ e h => h.frame hC e
  run := fun X s hX hf ⟨N, h1, h2, h3⟩ => (bg_trim_wp hX hC hB h2 hf).imp
    (fun _ _ ⟨r1, ⟨N', n1, n2, r2, r3⟩, r4⟩ => ⟨r1, ⟨N', ⟨n1, Nat.le_trans n2 h1.2⟩, r2, fun j hj => by
      have hn0 := r2.n0
      have hm := off_mono h2.step (N - N') N' (by omega) (by omega)
      rw [show N' + (N - N') = N by omega] at hm
      exact (r3 j hj).trans (h3 j (by omega))⟩, fun a ha => r4 a fun q => ha (.inl q)⟩) fun _ _ _ x => x

/-- **`region_reset` with nothing assumed of the program**: the stores and memos of the region are
empty, the big numbers that nodes refer to are kept with their limbs. -/
theorem region_reset_big {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} {nv nf ne keep B : Nat}
    {off len hs : Nat → Nat} {lim : Nat → Option W} (hC : Region.Dom C) (hB : DomB C)
    (h : Region.Pre C s.mem nv nf ne) (hb : Kept C off len hs keep B lim s.mem) (hf : DropOk s.ffi relName)
    (hst : KeepOk s.ffi Region.statName) (hX : ∀ s', X (nm [69, 114, 114]) 11 s') :
    wp (Nm.l_region_reset C) (fun _ s' => SameF s.ffi s'.ffi ∧ Region.Post C s.mem s'.mem ∧
      Kept C off len hs keep B lim s'.mem ∧ ∀ a, ¬ Region.RegOwn a → ¬ BigOwn a → s'.mem a = s.mem a) X s :=
  Region.region_reset_wp hC (bigSpec hC hB off len hs keep B lim) h hb hf hst hX

end ConPanqueque.Lift.Big

#print axioms ConPanqueque.Lift.Big.region_reset_big
