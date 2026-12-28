import ConPanqueque.Lift.Trial.SpineNew

/-!
# Trial: the frame store (`ft_grow_ret`, and the insertion of a frame)

A frame row is a header of 36 bytes and its entries; the rows lie one after the other, and the id of
a row is its offset in units of 8 bytes.  `Chain key a l n`: the rows with the ids `l` fill the
store from `a` to `n`.
-/

namespace ConPanqueque.Lift.Frames
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Model
open ConPanqueque.Lift.Memo (IdxAt Two Buf Apart ZeroFrom slot4 cell slot4_succ slot4_toNat addK
  align8_toNat ne_of_toNat ld32_congr rtab_double_wp rtab_enter_wp relName b2w tag_eq inv_congr
  put_probe_none lo32_small)
open ConPanqueque.Lift.Vals (hstep)

variable {σ : Type}

/-! ### Tags of four bits -/

def MF : W := 4026531840
def F0 : W := 2147483648

theorem MF_bit (n : Nat) : MF.getLsbD n = (decide (28 ≤ n) && decide (n < 32)) := by
  have h : MF = BitVec.ofNat 64 (2 ^ 28 * (2 ^ 4 - 1)) := rfl
  rw [h, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
  by_cases h1 : 28 ≤ n <;> by_cases h2 : n < 32 <;> simp [h1, h2] <;> omega

theorem low_bit {y : W} (h : y.toNat < 2 ^ 28) {n : Nat} (hn : 28 ≤ n) : y.getLsbD n = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hn))

theorem low_and_not {t i : W} (hi : i.toNat < 2 ^ 28) : i &&& ~~~(t &&& MF) = i := by
  apply BitVec.eq_of_getLsbD_eq; intro n hn
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hn, MF_bit]
  by_cases h : 28 ≤ n
  · rw [low_bit hi h]; rfl
  · simp [h]

theorem tag_lt {t u i : W} (hi : i.toNat < 2 ^ 28)
    (h : (((t &&& MF) ||| i) ^^^ (u &&& MF)).toNat < 2 ^ 28) : t &&& MF = u &&& MF := by
  apply BitVec.eq_of_getLsbD_eq; intro n hn
  by_cases hn27 : 28 ≤ n
  · have h1 := low_bit h hn27
    have h2 := low_bit hi hn27
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or, h2, Bool.or_false] at h1
    revert h1; cases (t &&& MF).getLsbD n <;> cases (u &&& MF).getLsbD n <;> simp
  · simp [BitVec.getLsbD_and, MF_bit, hn27]

/-! ### Rows -/

structure FKey where
  inst : W
  fm : W
  far : W
  ents : List W
deriving DecidableEq

def FKey.pre (k : FKey) : W :=
  k.ents.foldl hstep ((k.fm ^^^ k.inst <<< (32 : Nat) ^^^ k.far) * 11400714819323198485)
def fin29 (h : W) : W := (h ^^^ h >>> (29 : Nat)) * 1609587929392839161
def FKey.hash (k : FKey) : W := fin29 k.pre

def FT : W := 68719481280
def FWP : W := 68719477784
def FTn : Nat := 68719481280

def encF (key : W → FKey) (i : W) : W := ((key i).hash &&& MF) ||| (i - F0)
def homeF (bits : Nat) (k : FKey) : Nat := (k.hash >>> (64 - bits)).toNat
def rowF (i : W) : W := i <<< (3 : Nat)
/-- The size of a row, in units of 8 bytes. -/
def fsize (k : FKey) : Nat := (36 + 4 * k.ents.length + 7) / 8

structure FRow (C : Ctx) (m : W → W) (i : W) (k : FKey) : Prop where
  inst : ld32 C m (rowF i) = some k.inst
  fm : ld64 C m (rowF i + 8) = some k.fm
  far : ld32 C m (rowF i + 16) = some k.far
  cnt : ld32 C m (rowF i + 20) = some (BitVec.ofNat 64 k.ents.length)
  len : k.ents.length ≤ 64
  ents : ArgsAt C m (rowF i + 36) k.ents

theorem rowF_toNat {i : W} (h : i.toNat < 2 ^ 32) : (rowF i).toNat = 8 * i.toNat := by
  simp only [rowF, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

theorem sub_F0 {i : W} (h1 : F0.toNat ≤ i.toNat) (h2 : i.toNat < 2415919104) :
    (i - F0).toNat = i.toNat - F0.toNat ∧ (i - F0).toNat < 2 ^ 28 := by
  have h0 : F0.toNat = 2147483648 := rfl
  rw [BitVec.toNat_sub]; omega

theorem encF_ne {key : W → FKey} {i : W} (h1 : F0.toNat < i.toNat) (h2 : i.toNat < 2415919104) :
    encF key i ≠ 0 := by
  intro e
  have h3 := sub_F0 (Nat.le_of_lt h1) h2
  have h4 : i - F0 = 0 := by
    apply BitVec.eq_of_getLsbD_eq; intro n hn
    have := congrArg (BitVec.getLsbD · n) e
    simp only [encF, BitVec.getLsbD_or] at this
    rw [show (0 : W).getLsbD n = false from BitVec.getLsbD_zero] at this ⊢
    exact (Bool.or_eq_false_iff.mp this).2
  have h5 := congrArg BitVec.toNat h4
  have h6 : (0 : W).toNat = 0 := rfl
  omega

theorem encF_lo {key : W → FKey} {i : W} (h1 : F0.toNat ≤ i.toNat) (h2 : i.toNat < 2415919104) :
    lo32 (encF key i) = encF key i := by
  apply lo32_small
  rw [encF, BitVec.toNat_or, BitVec.toNat_and]
  exact Nat.or_lt_two_pow (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))
    (Nat.lt_of_lt_of_le (sub_F0 h1 h2).2 (by decide))

theorem encF_xor {key : W → FKey} {i u : W} (h1 : F0.toNat ≤ i.toNat) (h2 : i.toNat < 2415919104)
    (hh : (key i).hash &&& MF = u &&& MF) : (encF key i ^^^ (u &&& MF)) + F0 = i := by
  rw [encF, hh, tag_eq, low_and_not (sub_F0 h1 h2).2, BitVec.sub_add_cancel]

theorem homeF_lt {bits : Nat} (h : bits ≤ 64) (k : FKey) : homeF bits k < 2 ^ bits := by
  rw [homeF, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show bits + (64 - bits) = 64 by omega]
  exact BitVec.isLt _

/-- A row depends on its first three words and on its entries (not on its memo cell). -/
theorem FRow.frame {C : Ctx} {m m' : W → W} {i : W} {k : FKey} (h : FRow C m i k)
    (hi : i.toNat < 2415919104)
    (h3 : ∀ c : W, 8 * i.toNat ≤ c.toNat → c.toNat < 8 * i.toNat + 24 → m' c = m c)
    (he : ∀ a : W, a.toNat % 4 = 0 → 8 * i.toNat + 36 ≤ a.toNat →
      a.toNat < 8 * i.toNat + 36 + 4 * k.ents.length → ld32 C m' a = ld32 C m a) :
    FRow C m' i k := by
  have r0 := rowF_toNat (i := i) (by omega)
  have r8 : (rowF i + 8).toNat = 8 * i.toNat + 8 := by rw [← r0]; exact addK _ 8 (by omega)
  have r16 : (rowF i + 16).toNat = 8 * i.toNat + 16 := by rw [← r0]; exact addK _ 16 (by omega)
  have r20 : (rowF i + 20).toNat = 8 * i.toNat + 20 := by rw [← r0]; exact addK _ 20 (by omega)
  have r36 : (rowF i + 36).toNat = 8 * i.toNat + 36 := by rw [← r0]; exact addK _ 36 (by omega)
  have k32 : ∀ a : W, a.toNat % 4 = 0 → 8 * i.toNat ≤ a.toNat → a.toNat < 8 * i.toNat + 24 →
      ld32 C m' a = ld32 C m a := fun a a1 a2 a3 => ld32_congr a1 (by
    have q := align8_toNat a
    exact h3 _ (by omega) (by omega))
  refine ⟨(k32 _ (by omega) (by omega) (by omega)).trans h.inst, ?_,
    (k32 _ (by omega) (by omega) (by omega)).trans h.far,
    (k32 _ (by omega) (by omega) (by omega)).trans h.cnt, h.len,
    h.ents.congr fun a a1 a2 a3 => he a a1 (by omega) (by omega)⟩
  rw [ld64, h3 _ (by omega) (by omega)]; exact h.fm

/-! ### Rows one after the other -/

def Chain (key : W → FKey) : Nat → List Nat → Nat → Prop
  | a, [], n => a = n
  | a, i :: l, n => i = a ∧ Chain key (a + fsize (key (BitVec.ofNat 64 a))) l n

theorem fsize_pos (k : FKey) : 5 ≤ fsize k := by unfold fsize; omega

theorem chain_append {key : W → FKey} : ∀ {l l' : List Nat} {a n : Nat},
    Chain key a (l ++ l') n ↔ ∃ c, Chain key a l c ∧ Chain key c l' n
  | [], l', a, n => ⟨fun h => ⟨a, rfl, h⟩, fun ⟨c, h1, h2⟩ => by cases h1; exact h2⟩
  | i :: l, l', a, n => by
    simp only [List.cons_append, Chain, chain_append (l := l)]
    exact ⟨fun ⟨h1, c, h2, h3⟩ => ⟨c, ⟨h1, h2⟩, h3⟩, fun ⟨c, ⟨h1, h2⟩, h3⟩ => ⟨h1, c, h2, h3⟩⟩

theorem chain_le {key : W → FKey} : ∀ {l : List Nat} {a n : Nat}, Chain key a l n → a ≤ n
  | [], _, _, h => Nat.le_of_eq h
  | _ :: _, _, _, h => Nat.le_trans (Nat.le_add_right _ _) (chain_le h.2)

theorem chain_mem {key : W → FKey} : ∀ {l : List Nat} {a n i : Nat}, Chain key a l n → i ∈ l →
    a ≤ i ∧ i + fsize (key (BitVec.ofNat 64 i)) ≤ n
  | i' :: l, a, n, i, h, hi => by
    obtain ⟨rfl, h2⟩ := h
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨Nat.le_refl _, chain_le h2⟩
    · have := chain_mem h2 hi; omega

theorem chain_congr {key key' : W → FKey} : ∀ {l : List Nat} {a n : Nat}, Chain key a l n →
    (∀ i ∈ l, key' (BitVec.ofNat 64 i) = key (BitVec.ofNat 64 i)) → Chain key' a l n
  | [], _, _, h, _ => h
  | i :: l, a, n, h, hk => by
    obtain ⟨rfl, h2⟩ := h
    refine ⟨rfl, ?_⟩
    rw [hk _ (List.mem_cons_self ..)]
    exact chain_congr h2 fun j hj => hk j (List.mem_cons_of_mem _ hj)

/-! ### The store -/

structure FrSt where
  b : W
  nb : W
  bits : Nat
  cap : Nat
  n : Nat
  ids : List Nat
  slots : List (Option W)
  key : W → FKey

def updF (f : W → FKey) (i : W) (k : FKey) : W → FKey := fun j => if j = i then k else f j

def FrSt.push (S : FrSt) (k : FKey) : FrSt :=
  { S with
    n := S.n + fsize k
    ids := S.ids ++ [S.n]
    key := updF S.key (BitVec.ofNat 64 S.n) k
    slots := OA.put (updF S.key (BitVec.ofNat 64 S.n) k) (homeF S.bits) S.slots
      (BitVec.ofNat 64 S.n) }

structure LayF (b : W) (cap : Nat) : Prop where
  hi : 2 ^ 35 ≤ b.toNat
  fw : Apart b.toNat (4 * 2 ^ cap) 68719477784 8
  /-- it is in the area of the index, which has room for two -/
  win : cap = 28 ∧ 183880384512 ≤ b.toNat ∧ b.toNat ≤ 183880384512 + 2 ^ 30

structure DomF (C : Ctx) : Prop where
  reg : ∀ a : W, a.toNat % 8 = 0 → 2 ^ 34 ≤ a.toNat → a.toNat < 2 ^ 34 + 2 ^ 31 → C.dom a = true
  fw : C.dom FWP = true

structure FrRep (C : Ctx) (m : W → W) (S : FrSt) : Prop where
  dom : DomF C
  lb : LayF S.b S.cap
  lnb : LayF S.nb S.cap
  two : Two C m FT S.b S.nb S.bits S.cap
  idx : IdxAt C m FT S.b S.bits (encF S.key) S.slots
  inv : OA.Inv S.key (homeF S.bits) S.slots
  nxt : m FWP = BitVec.ofNat 64 S.n
  n1 : S.n < 2415919040
  chain : Chain S.key 2147483649 S.ids S.n
  cnt : m (FT + 24) = BitVec.ofNat 64 S.ids.length
  room : OA.load S.slots = S.ids.length
  mem : ∀ i : W, (∃ j : Nat, S.slots[j]? = some (some i)) ↔ i.toNat ∈ S.ids
  rows : ∀ i : W, i.toNat ∈ S.ids → FRow C m i (S.key i)

/-- There is room for another frame before the index has to grow. -/
def SlackF (S : FrSt) : Prop := S.ids.length < 2 ^ (S.bits - 1)

/-- What growth may write. -/
def IxOwnF (S : FrSt) (a : W) : Prop :=
  (FTn ≤ a.toNat ∧ a.toNat < FTn + 64) ∨
    (S.b.toNat ≤ a.toNat ∧ a.toNat < S.b.toNat + 4 * 2 ^ S.cap) ∨
    (S.nb.toNat ≤ a.toNat ∧ a.toNat < S.nb.toNat + 4 * 2 ^ S.cap)

theorem FrRep.id_range {C : Ctx} {m : W → W} {S : FrSt} (h : FrRep C m S) {i : W}
    (hi : i.toNat ∈ S.ids) :
    F0.toNat < i.toNat ∧ i.toNat + fsize (S.key i) ≤ S.n ∧ i.toNat < 2415919104 := by
  have h0 : F0.toNat = 2147483648 := rfl
  have h1 := h.n1
  obtain ⟨a, b⟩ := chain_mem h.chain hi
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at b
  omega

theorem ixOwnF_push {S : FrSt} {k : FKey} {a : W} : IxOwnF (S.push k) a ↔ IxOwnF S a := by
  simp only [IxOwnF, FrSt.push]
theorem ixOwnF_swap {S T : FrSt} {a : W} (hb : T.b = S.nb) (hn : T.nb = S.b) (hc : T.cap = S.cap) :
    IxOwnF T a ↔ IxOwnF S a := by
  simp only [IxOwnF, hb, hn, hc]; exact or_congr Iff.rfl Or.comm

/-- **A new row**, once its words are written: the fill pointer, the slot, the count. -/
theorem FrRep.push {C : Ctx} {m m3 : W → W} {S : FrSt} (h : FrRep C m S) {k : FKey} {j : Nat}
    (hn : S.n + fsize k < 2415919040) (hc : SlackF S)
    (hp : OA.probe S.key S.slots (homeF S.bits k) k S.slots.length 0 = some (j, none))
    (e3 : ∀ a : W, (a.toNat < 8 * S.n ∨ 8 * (S.n + fsize k) ≤ a.toNat) → m3 a = m a)
    (hrow : FRow C m3 (BitVec.ofNat 64 S.n) k) :
    ∃ m4 m5 m6, st64 C m3 FWP (BitVec.ofNat 64 (S.n + fsize k)) = some m4 ∧
      st32 C m4 (slot4 S.b j) ((k.hash &&& MF) ||| (BitVec.ofNat 64 S.n - F0)) = some m5 ∧
      ld64 C m5 (FT + 24) = some (BitVec.ofNat 64 S.ids.length) ∧
      st64 C m5 (FT + 24) (BitVec.ofNat 64 S.ids.length + 1) = some m6 ∧
      FrRep C m6 (S.push k) ∧
      ∀ a, ¬ IxOwnF S a → a ≠ FWP → m6 a = m3 a := by
  have h1w : (1 : W).toNat = 1 := rfl
  have f0 : F0.toNat = 2147483648 := rfl
  have eFT : FT.toNat = 68719481280 := rfl
  have eF24 : (FT + 24).toNat = 68719481304 := rfl
  have eFW : FWP.toNat = 68719477784 := rfl
  have n0 := chain_le h.chain
  have hin : (BitVec.ofNat 64 S.n).toNat = S.n := by rw [BitVec.toNat_ofNat]; omega
  have hfs := fsize_pos k
  have hP : S.push k = { S with
      n := S.n + fsize k
      ids := S.ids ++ [S.n]
      key := updF S.key (BitVec.ofNat 64 S.n) k
      slots := OA.put (updF S.key (BitVec.ofNat 64 S.n) k) (homeF S.bits) S.slots
        (BitVec.ofNat 64 S.n) } := rfl
  rw [hP]
  generalize hi : BitVec.ofNat 64 S.n = i at hin hrow ⊢
  have hbc := h.two.le; have hcap := h.two.cap_le
  have hpc : 2 ^ S.bits ≤ 2 ^ S.cap := Nat.pow_le_pow_right (by decide) hbc
  have hbf := h.idx.fits; have hba := h.idx.al
  have hbh := h.lb.hi; have hbv := h.lb.fw; have hbd := h.two.db
  have hnh := h.lnb.hi; have hnv := h.lnb.fw; have hnd := h.two.dn
  have hap := h.two.ap
  simp only [Apart, eFT] at hbv hbd hnv hnd hap
  obtain ⟨hj, -⟩ := OA.probe_sound _ _ hp
  have hjl : j < 2 ^ S.bits := h.idx.len ▸ (List.getElem?_eq_some_iff.mp hj).1
  have held : ∀ x : W, x.toNat ∈ S.ids → x ≠ i := fun x hx e => by
    have q := (h.id_range hx).2.1; have := fsize_pos (S.key x); rw [e, hin] at q; rw [e] at this; omega
  have hkey : ∀ (j : Nat) x, S.slots[j]? = some (some x) → updF S.key i k x = S.key x :=
    fun j x hx => by simp only [updF, held x ((h.mem x).mp ⟨j, hx⟩), ite_false]
  have hki : updF S.key i k i = k := by simp only [updF, ite_true]
  have hnone : OA.get S.key (homeF S.bits) S.slots k = none := by rw [OA.get, hp]
  have habs := (OA.get_none_iff h.inv).mp hnone
  have hinv' := inv_congr h.inv hkey
  have hput : OA.put (updF S.key i k) (homeF S.bits) S.slots i = S.slots.set j (some i) :=
    put_probe_none hkey hp hki
  have hpow : 2 ^ S.bits = 2 * 2 ^ (S.bits - 1) := by
    have := h.idx.bits_pos
    rw [← Nat.pow_succ']; congr 1; omega
  have hidl : S.ids.length < 2 ^ 28 := Nat.lt_of_lt_of_le hc
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hroom : OA.load S.slots + 1 < S.slots.length := by
    unfold SlackF at hc
    rw [h.idx.len, h.room]
    have : 2 ^ 3 ≤ 2 ^ (S.bits - 1) := Nat.pow_le_pow_right (by decide) (by have := h.two.lo; omega)
    omega
  obtain ⟨hI', -, hmem⟩ := OA.put_inv hinv' i hroom
  obtain ⟨m4, e4, w4, -, f4⟩ := st64_frame (C := C) (m := m3) (BitVec.ofNat 64 (S.n + fsize k))
    h.dom.fw
  have hi4 : ∀ a : W, 2 ^ 35 ≤ a.toNat → a ≠ FWP → m4 a = m a := fun a a1 a2 => by
    rw [f4 a a2, e3 a (by omega)]
  have idx4 : IdxAt C m4 FT S.b S.bits (encF (updF S.key i k)) S.slots :=
    (h.idx.frame (hi4 _ (by decide) (by decide)) (hi4 _ (by decide) (by decide))
      (hi4 _ (by decide) (by decide))
      (fun j' hj' => by
        have q1 := align8_toNat (slot4 S.b j')
        have q2 := slot4_toNat hbf (Nat.le_of_lt hj')
        exact hi4 _ (by omega) (ne_of_toNat (by omega)))).congr
      (fun j x hx => by simp only [encF, hkey j x hx])
  obtain ⟨m5, e5, idx5, g5, f5⟩ := idx4.set hjl i (encF_ne (by omega) (by omega))
    (encF_lo (by omega) (by omega))
  have hen : encF (updF S.key i k) i = (k.hash &&& MF) ||| (i - F0) := by rw [encF, hki]
  rw [hen] at e5
  have sl := slot4_toNat hbf (Nat.le_of_lt hjl)
  have slw := align8_toNat (slot4 S.b j)
  have d24 : C.dom (FT + 24) = true := h.two.d_dom _ (by decide) (by decide) (by decide)
  have c5 : m5 (FT + 24) = BitVec.ofNat 64 S.ids.length := by
    rw [f5 _ (ne_of_toNat (by omega)), hi4 _ (by decide) (by decide), h.cnt]
  obtain ⟨m6, e6, w6, -, f6⟩ := st64_frame (C := C) (m := m5) (BitVec.ofNat 64 S.ids.length + 1) d24
  have old6 : ∀ a : W, a ≠ FT + 24 → a ≠ align8 (slot4 S.b j) → m6 a = m4 a := fun a n1 n2 => by
    rw [f6 a n1, f5 a n2]
  have low6 : ∀ a : W, a.toNat < 2 ^ 35 → m6 a = m3 a := fun a a1 => by
    rw [old6 a (ne_of_toNat (by omega)) (ne_of_toNat (by omega)), f4 a (ne_of_toNat (by omega))]
  have ld6 : ∀ a : W, a.toNat % 4 = 0 → a.toNat < 2 ^ 35 → ld32 C m6 a = ld32 C m3 a :=
    fun a a1 a2 => ld32_congr a1 (low6 _ (by rw [align8_toNat]; omega))
  have top6 : ∀ a : W, 2 ^ 35 ≤ a.toNat → a ≠ FWP → a ≠ FT + 24 →
      (a.toNat < S.b.toNat ∨ S.b.toNat + 4 * 2 ^ S.bits ≤ a.toNat) → m6 a = m a :=
    fun a n1 n2 n3 n4 => by rw [old6 a n3 (ne_of_toNat (by omega)), hi4 a n1 n2]
  refine ⟨m4, m5, m6, e4, e5, by rw [ld64, ite_eq_left d24, c5], e6, ?_, fun a a1 a2 => ?_⟩
  · refine {
      dom := h.dom
      lb := h.lb
      lnb := h.lnb
      two := ?_
      idx := ?_
      inv := hI'
      nxt := ?_
      n1 := hn
      chain := ?_
      cnt := ?_
      room := ?_
      mem := fun x => ?_
      rows := fun x hx => ?_ }
    · refine h.two.frame (fun a a1 a2 a3 => ?_) (fun a a1 a2 => ?_) (fun a a1 a2 => ?_)
      · rw [eFT] at a1 a2 a3
        exact top6 a (by omega) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (by omega)
      · exact top6 a (by omega) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (by omega)
      · exact top6 a (by omega) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (by omega)
    · show IdxAt C m6 FT S.b S.bits (encF (updF S.key i k)) (OA.put _ _ _ _)
      rw [hput]
      refine idx5.frame (f6 _ (by decide)) (f6 _ (by decide)) (f6 _ (by decide)) (fun j' hj' =>
        f6 _ (ne_of_toNat ?_))
      have q1 := align8_toNat (slot4 S.b j')
      have q2 := slot4_toNat hbf (Nat.le_of_lt hj')
      omega
    · show m6 FWP = _
      rw [old6 _ (by decide) (ne_of_toNat (by omega)), w4]
    · refine chain_append.mpr ⟨S.n, chain_congr h.chain fun x hx => ?_, rfl, ?_⟩
      · have q := (chain_mem h.chain hx).2
        have hxn : (BitVec.ofNat 64 x).toNat = x := by rw [BitVec.toNat_ofNat]; omega
        simp only [updF, held _ (hxn.symm ▸ hx), ite_false]
      · show S.n + fsize (updF S.key i k (BitVec.ofNat 64 S.n)) = S.n + fsize k
        rw [hi, hki]
    · show m6 (FT + 24) = BitVec.ofNat 64 (S.ids ++ [S.n]).length
      rw [w6, List.length_append]
      exact BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1w, BitVec.toNat_ofNat, List.length_singleton]; omega)
    · show OA.load (OA.put _ _ _ _) = (S.ids ++ [S.n]).length
      rw [hput, OA.load_set_none _ _ hj, h.room, List.length_append]; rfl
    · show (∃ j : Nat, (OA.put _ _ _ _)[j]? = some (some x)) ↔ x.toNat ∈ S.ids ++ [S.n]
      rw [hmem x, hki, List.mem_append, List.mem_singleton]
      constructor
      · rintro (rfl | ⟨-, hx⟩)
        · exact .inr hin
        · exact .inl ((h.mem x).mp hx)
      · rintro (hx | hx)
        · obtain ⟨j', hj'⟩ := (h.mem x).mpr hx
          exact .inr ⟨by rw [hkey j' x hj']; exact habs j' x hj', j', hj'⟩
        · exact .inl (BitVec.eq_of_toNat_eq (by omega))
    · have hx : x.toNat ∈ S.ids ++ [S.n] := hx
      show FRow C m6 x (updF S.key i k x)
      rcases List.mem_append.mp hx with hx | hx
      · have hr := h.rows x hx
        obtain ⟨x1, x2, x3⟩ := h.id_range hx
        simp only [updF, held x hx, ite_false]
        have hfd : 36 + 4 * (S.key x).ents.length ≤ 8 * fsize (S.key x) := by unfold fsize; omega
        refine hr.frame x3 (fun c c1 c2 => (low6 c (by omega)).trans (e3 c (by omega)))
          (fun a a1 a2 a3 => (ld6 a a1 (by omega)).trans (ld32_congr a1 (e3 _ ?_)))
        have q := align8_toNat a
        omega
      · obtain rfl : x = i := BitVec.eq_of_toNat_eq (by rw [hin]; exact List.mem_singleton.mp hx)
        rw [hki]
        have hl := hrow.len
        exact hrow.frame (by omega) (fun c c1 c2 => low6 c (by omega))
          (fun a a1 a2 a3 => ld6 a a1 (by omega))
  · simp only [IxOwnF, FTn] at a1
    rw [old6 a (ne_of_toNat (by omega)) (ne_of_toNat (by omega)), f4 a a2]

/-- **`ft_grow_ret`**: the index is rebuilt with twice the slots; the rows and their ids stay. -/
theorem ft_grow_wp {C : Ctx} {X : MlS → W → St σ → Prop}
    (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} {S : FrSt} {r : W}
    (h : FrRep C s.mem S) (hfull : S.ids.length ≤ 2 ^ (S.bits - 1)) (hf : HintOk s.ffi relName) :
    wp (Nm.l_ft_grow_ret C r) (fun w s' => w = r ∧ SameF s.ffi s'.ffi ∧
      (∃ slots, FrRep C s'.mem { S with b := S.nb, nb := S.b, bits := S.bits + 1, slots := slots } ∧
        SlackF { S with b := S.nb, nb := S.b, bits := S.bits + 1, slots := slots }) ∧
      ∀ a, ¬ IxOwnF S a → s'.mem a = s.mem a) X s := by
  have eFT : FT.toNat = 68719481280 := rfl
  have eF24 : (FT + 24).toNat = 68719481304 := rfl
  have eFW : FWP.toNat = 68719477784 := rfl
  have f0 : F0.toNat = 2147483648 := rfl
  have n0 := chain_le h.chain; have n1 := h.n1
  have hbh := h.lb.hi; have hbv := h.lb.fw; have hbd := h.two.db
  have hnh := h.lnb.hi; have hnv := h.lnb.fw; have hnd := h.two.dn; have hap := h.two.ap
  have hb0 := h.idx.bits_pos
  simp only [Apart, eFT] at hbv hbd hnv hnd hap
  refine wp_retS (wp_seqS (wp_call ?_))
  show wp (Memo.l_rtab_double C FT) _ _ _
  refine (rtab_double_wp (s := s.dec) hX h.two hf).imp ?_ fun _ _ _ hx => wp_throw hx
  rintro w ⟨m1, c1, f1⟩ ⟨hf1, two1, zero1, hcnt, hfr⟩
  have hf1 : SameF s.ffi f1 := hf1
  have two1 : Two C m1 FT S.nb S.b (S.bits + 1) S.cap := two1
  have zero1 : ZeroFrom m1 S.nb 0 S.cap := zero1
  have hcnt : m1 (FT + 24) = s.mem (FT + 24) := hcnt
  have hfr : ∀ a : W, (a.toNat < FT.toNat ∨ FT.toNat + 64 ≤ a.toNat) →
    (a.toNat < S.b.toNat ∨ S.b.toNat + 4 * 2 ^ S.cap ≤ a.toNat) → m1 a = s.mem a := hfr
  have hpc : 2 ^ (S.bits + 1) ≤ 2 ^ S.cap := Nat.pow_le_pow_right (by decide) two1.le
  have hp1 : 2 ^ (S.bits + 1) = 2 * 2 ^ S.bits := Nat.pow_succ'
  have hp0 : 2 ^ S.bits = 2 * 2 ^ (S.bits - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hle1 := two1.le
  have hcap28 := two1.cap_le
  have hnf := two1.b1.fits; have hna := two1.b1.al
  have low1 : ∀ a : W, a.toNat < 2 ^ 35 → m1 a = s.mem a := fun a ha => hfr a (by omega) (by omega)
  have hFW : m1 FWP = BitVec.ofNat 64 S.n := (hfr FWP (by omega) (by omega)).trans h.nxt
  have rows1 : ∀ (m2 : W → W), (∀ a : W, a.toNat < 2 ^ 35 → m2 a = s.mem a) →
      ∀ i : W, i.toNat ∈ S.ids → FRow C m2 i (S.key i) :=
    fun m2 hm i hi => by
      have q := h.id_range hi
      have hl := (h.rows i hi).len
      exact (h.rows i hi).frame q.2.2 (fun a a1 a2 => hm a (by omega))
        (fun a a1 a2 a3 => ld32_congr a1 (hm _ (by rw [align8_toNat]; omega)))
  refine wp_pure (wp_ev (a := BitVec.ofNat 64 S.n)
    (by show ld64 C m1 FWP = _; rw [ld64, ite_eq_left h.dom.fw, hFW]) (wp_popS ?_))
  refine wp_seqM (fun vs s' => ∃ slots,
    vs = [BitVec.ofNat 64 S.n, BitVec.ofNat 64 S.n, r] ∧ SameF s.ffi s'.ffi ∧
    IdxAt C s'.mem FT S.nb (S.bits + 1) (encF S.key) slots ∧
    OA.Inv S.key (homeF (S.bits + 1)) slots ∧ OA.load slots = S.ids.length ∧
    (∀ x : W, (∃ j : Nat, slots[j]? = some (some x)) ↔ x.toNat ∈ S.ids) ∧
    ∀ a : W, (a.toNat < S.nb.toNat ∨ S.nb.toNat + 4 * 2 ^ (S.bits + 1) ≤ a.toNat) →
      s'.mem a = m1 a) ?_ ?_
  · refine wp_while (fun vs s' => ∃ o pre rest slots, S.ids = pre ++ rest ∧
      Chain S.key 2147483649 pre o ∧ Chain S.key o rest S.n ∧
      vs = [BitVec.ofNat 64 S.n, BitVec.ofNat 64 o, r] ∧ SameF s.ffi s'.ffi ∧
      IdxAt C s'.mem FT S.nb (S.bits + 1) (encF S.key) slots ∧
      OA.Inv S.key (homeF (S.bits + 1)) slots ∧ OA.load slots = pre.length ∧
      (∀ x : W, (∃ j : Nat, slots[j]? = some (some x)) ↔ x.toNat ∈ pre) ∧
      ∀ a : W, (a.toNat < S.nb.toNat ∨ S.nb.toNat + 4 * 2 ^ (S.bits + 1) ≤ a.toNat) →
        s'.mem a = m1 a) ?_
      ⟨2147483649, [], S.ids, _, rfl, rfl, h.chain, rfl, hf1, two1.empty zero1 _,
        OA.Inv.empty (Nat.two_pow_pos _) (fun k => homeF_lt (by omega) k),
        by rw [OA.load_replicate]; rfl,
        fun x => ⟨fun ⟨j, hj⟩ => absurd hj OA.replicate_get, fun h => absurd h List.not_mem_nil⟩,
        fun _ _ => rfl⟩
    rintro vs ⟨m2, c2, f2⟩ ⟨o, pre, rest, slots, hids, hc1, hc2, rfl, hf2, idx, inv, hload, hmem,
      hkeep⟩
    have o0 := chain_le hc1; have o1 := chain_le hc2
    have hin : (BitVec.ofNat 64 S.n).toNat = S.n := by rw [BitVec.toNat_ofNat]; omega
    have hii : (BitVec.ofNat 64 o).toNat = o := by rw [BitVec.toNat_ofNat]; omega
    have hf2 : SameF s.ffi f2 := hf2
    have idx : IdxAt C m2 FT S.nb (S.bits + 1) (encF S.key) slots := idx
    have hkeep : ∀ a : W, (a.toNat < S.nb.toNat ∨ S.nb.toNat + 4 * 2 ^ (S.bits + 1) ≤ a.toNat) →
      m2 a = m1 a := hkeep
    refine ⟨_, rfl, fun h0 => ?_, fun h1 => ?_⟩
    · have : ¬ BitVec.ofNat 64 o < BitVec.ofNat 64 S.n := b2w.mp h0
      rw [BitVec.lt_def, hin, hii] at this
      obtain rfl : o = S.n := by omega
      obtain rfl : rest = [] := by
        cases rest with
        | nil => rfl
        | cons i l =>
          obtain ⟨rfl, q⟩ := hc2
          have := chain_le q; have := fsize_pos (S.key (BitVec.ofNat 64 S.n)); omega
      rw [List.append_nil] at hids
      exact ⟨slots, rfl, hf2, idx, inv, by rw [hids]; exact hload, by rw [hids]; exact hmem, hkeep⟩
    · have hlt : BitVec.ofNat 64 o < BitVec.ofNat 64 S.n :=
        Decidable.byContradiction fun hc => h1 (b2w.mpr hc)
      rw [BitVec.lt_def, hin, hii] at hlt
      obtain ⟨rest', rfl, hc3⟩ : ∃ rest', rest = o :: rest' ∧
          Chain S.key (o + fsize (S.key (BitVec.ofNat 64 o))) rest' S.n := by
        cases rest with
        | nil => exact absurd hc2 (by show ¬ o = S.n; omega)
        | cons i l => obtain ⟨rfl, q⟩ := hc2; exact ⟨l, rfl, q⟩
      generalize hx : BitVec.ofNat 64 o = x at hii hc3 ⊢
      have hxi : x.toNat ∈ S.ids := by rw [hii, hids]; simp
      obtain ⟨x1, x2, x3⟩ := h.id_range hxi
      obtain ⟨r1, r2, r3, r4, r5, r6⟩ :=
        rows1 m2 (fun a ha => (hkeep a (by omega)).trans (low1 a ha)) x hxi
      have hnew : ∀ (j : Nat) y, slots[j]? = some (some y) → S.key y ≠ S.key x := by
        intro j y hy hk
        have hy := (hmem y).mp ⟨j, hy⟩
        obtain ⟨j1, hj1⟩ := (h.mem y).mpr (by rw [hids]; exact List.mem_append_left _ hy)
        obtain ⟨j2, hj2⟩ := (h.mem x).mpr hxi
        obtain rfl := h.inv.uniq j1 j2 y x hj1 hj2 hk
        rw [hj1] at hj2
        obtain rfl := Option.some.inj (Option.some.inj hj2)
        have := (chain_mem hc1 hy).2; have := fsize_pos (S.key (BitVec.ofNat 64 y.toNat)); omega
      generalize hK : S.key x = K at r1 r2 r3 r4 r5 r6 x2 hc3
      have r0 := rowF_toNat (i := x) (by omega)
      have r36 : (rowF x + 36).toNat = 8 * o + 36 := by
        rw [← hii, ← r0]; exact addK _ 36 (by omega)
      have hln : (BitVec.ofNat 64 K.ents.length).toNat = K.ents.length := by
        rw [BitVec.toNat_ofNat]; omega
      have hend := r6.toNat (Nat.le_refl _)
      refine wp_ev r2 (wp_ev r1 (wp_ev r3 (wp_ev r4 (wp_popS (wp_seqS ?_)))))
      show wp (PM.while _ _ ((rowF x + 36 + BitVec.ofNat 64 K.ents.length <<< (2 : Nat)) ::
        (rowF x + 36) :: ((K.fm ^^^ K.inst <<< (32 : Nat) ^^^ K.far) * 11400714819323198485) ::
        rowF x :: _)) _ _ _
      rw [Memo.slot4_shift, hln]
      refine wp_fold (s := ⟨m2, _, f2⟩) r6 (fun q a => [slot4 (rowF x + 36) K.ents.length, q, a,
        rowF x, BitVec.ofNat 64 S.n, x, r]) (fun _ _ _ => rfl) (fun _ _ => rfl) fun c3 => ?_
      refine wp_seqS (wp_call ?_)
      show wp (Memo.l_rtab_enter C FT K.hash ((K.hash &&& MF) ||| (x - F0))) _ _ _
      have henc : (K.hash &&& MF) ||| (x - F0) = encF S.key x := by rw [encF, hK]
      rw [henc]
      refine (rtab_enter_wp (s := St.dec ⟨m2, c3, f2⟩) (d := FT) (hh := K.hash)
        (e := encF S.key) idx inv x (by rw [hK]; rfl) hnew
        (encF_ne x1 x3) (encF_lo (by omega) x3)).imp ?_ fun _ _ _ hx => hx.elim
      rintro w ⟨m4, c4, f4⟩ ⟨-, hf4, idx4, j, hj, -, hw4⟩
      obtain rfl : f4 = f2 := hf4
      have hidl : pre.length < 2 ^ (S.bits - 1) := by
        rw [hids, List.length_append, List.length_cons] at hfull; omega
      have hroom : OA.load slots + 1 < slots.length := by
        rw [idx.len, hload]
        have := Nat.two_pow_pos (S.bits - 1)
        omega
      obtain ⟨inv4, -, hm4⟩ := OA.put_inv inv x hroom
      obtain ⟨j', hp'⟩ : ∃ j', OA.probe S.key slots (homeF (S.bits + 1) (S.key x)) (S.key x)
          slots.length 0 = some (j', none) :=
        (OA.probe_miss inv hnew).elim fun _ h => ⟨_, h.2.1⟩
      have hput : OA.put S.key (homeF (S.bits + 1)) slots x = slots.set j' (some x) := by
        rw [OA.put, hp']
      refine wp_pure (wp_pure ⟨o + fsize K, pre ++ [o], rest', _, by rw [hids]; simp,
        chain_append.mpr ⟨o, hc1, rfl,
          by show o + fsize (S.key (BitVec.ofNat 64 o)) = _; rw [hx, hK]⟩, hc3, ?_, hf2, idx4, inv4, ?_, fun y => ?_,
        fun a ha => ?_⟩)
      · have : (slot4 (rowF x + 36) K.ents.length + 7) >>> (3 : Nat) =
            BitVec.ofNat 64 (o + fsize K) := by
          apply BitVec.eq_of_toNat_eq
          have h7 : (slot4 (rowF x + 36) K.ents.length + 7).toNat =
            8 * o + 36 + 4 * K.ents.length + 7 := by rw [← r36, ← hend]; exact addK _ 7 (by omega)
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h7, BitVec.toNat_ofNat]
          unfold fsize; omega
        exact congrArg (fun z => [BitVec.ofNat 64 S.n, z, r]) this
      · rw [hput, OA.load_set_none _ _ (OA.probe_sound _ _ hp').1, hload, List.length_append]; rfl
      · rw [hm4 y, List.mem_append, List.mem_singleton]
        constructor
        · rintro (rfl | ⟨-, hy⟩)
          · exact .inr hii
          · exact .inl ((hmem y).mp hy)
        · rintro (hy | hy)
          · obtain ⟨j', hj'⟩ := (hmem y).mpr hy
            exact .inr ⟨hnew j' y hj', j', hj'⟩
          · exact .inl (BitVec.eq_of_toNat_eq (by omega))
      · have q := slot4_toNat (b := S.nb) (j := j) (n := 2 ^ (S.bits + 1)) (by omega) (by omega)
        have q2 := align8_toNat (slot4 S.nb j)
        exact (hw4 a (ne_of_toNat (by omega))).trans (hkeep a ha)
  · rintro _ ⟨m2, c2, f2⟩ ⟨slots, rfl, hf2, idx, inv, hload, hmem, hkeep⟩
    have hkeep : ∀ a : W, (a.toNat < S.nb.toNat ∨ S.nb.toNat + 4 * 2 ^ (S.bits + 1) ≤ a.toNat) →
      m2 a = m1 a := hkeep
    refine wp_pure ⟨rfl, hf2, ⟨slots, {
      dom := h.dom
      lb := h.lnb
      lnb := h.lb
      two := two1.frame (fun a a1 a2 a3 => hkeep a (by omega)) (fun a a1 a2 => hkeep a (by omega))
        (fun a a1 a2 => hkeep a (by omega))
      idx := idx
      inv := inv
      nxt := (hkeep FWP (by omega)).trans hFW
      n1 := n1
      chain := h.chain
      cnt := ((hkeep (FT + 24) (by omega)).trans hcnt).trans h.cnt
      room := hload
      mem := hmem
      rows := rows1 m2 fun a ha => (hkeep a (by omega)).trans (low1 a ha) }, ?_⟩, fun a ha => ?_⟩
    · show S.ids.length < 2 ^ (S.bits + 1 - 1)
      rw [Nat.add_sub_cancel]
      have := Nat.two_pow_pos (S.bits - 1); omega
    · simp only [IxOwnF, FTn] at ha
      exact (hkeep a (by omega)).trans (hfr a (by omega) (by omega))

end ConPanqueque.Lift.Frames

#print axioms ConPanqueque.Lift.Frames.FrRep.push
#print axioms ConPanqueque.Lift.Frames.ft_grow_wp
