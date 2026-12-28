import ConPanqueque.Lift.Trial.Double

/-!
# Trial: the memo table of `ev_get`, `tyt_get`, `memo_put` through the `wp` calculus

`Memo C A m f`: the memory `m` holds, inside the words `A`, a memo table whose values are the
function `f` (field, key), 0 where there is none.  `memo_put` changes `f` at one point and nothing
outside `A`; growth leaves `f` as it is; the lookups read `f`.
-/

namespace ConPanqueque.Lift.Memo
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Model
open ConPanqueque.Lift.Trial (GOLD)

variable {σ : Type}

theorem ld32_congr {C : Ctx} {m m' : W → W} {a : W} (h : a.toNat % 4 = 0)
    (e : m' (align8 a) = m (align8 a)) : ld32 C m' a = ld32 C m a := by
  rw [ld32_eq C _ h, ld32_eq C _ h, e]

/-- An index depends on its descriptor and its slots only. -/
theorem IdxAt.frame {ι : Type} {C : Ctx} {m m' : W → W} {d b : W} {bits : Nat} {e : ι → W}
    {slots : List (Option ι)} (h : IdxAt C m d b bits e slots) (h0 : m' d = m d)
    (h1 : m' (d + 8) = m (d + 8)) (h2 : m' (d + 16) = m (d + 16))
    (hs : ∀ j, j < 2 ^ bits → m' (align8 (slot4 b j)) = m (align8 (slot4 b j))) :
    IdxAt C m' d b bits e slots :=
  { h with
    base := by simp only [ld64, h0]; exact h.base
    sh := by simp only [ld64, h1]; exact h.sh
    lim := by simp only [ld64, h2]; exact h.lim
    rd := fun j o ho => by
      have hj : j < 2 ^ bits := h.len ▸ (List.getElem?_eq_some_iff.mp ho).1
      have := h.al
      rw [ld32_congr (by rw [slot4_toNat h.fits (by omega)]; omega) (hs j hj)]; exact h.rd j o ho }

/-- … and on the words of the payloads it holds. -/
theorem IdxAt.congr {ι : Type} {C : Ctx} {m : W → W} {d b : W} {bits : Nat} {e e' : ι → W}
    {slots : List (Option ι)} (h : IdxAt C m d b bits e slots)
    (he : ∀ (j : Nat) x, slots[j]? = some (some x) → e' x = e x) : IdxAt C m d b bits e' slots :=
  { h with
    rd := fun j o ho => by
      rw [h.rd j o ho]
      cases o with
      | none => rfl
      | some x => exact congrArg some (he j x ho).symm
    ne := fun j x hx => by rw [he j x hx]; exact h.ne j x hx }

theorem inv_congr {ι κ : Type} [DecidableEq κ] {key key' : ι → κ} {home : κ → Nat}
    {slots : List (Option ι)} (h : OA.Inv key home slots)
    (he : ∀ (j : Nat) x, slots[j]? = some (some x) → key' x = key x) : OA.Inv key' home slots :=
  ⟨h.home_lt, fun j x hx => by rw [he j x hx]; exact h.reach j x hx,
    fun j j' x x' hx hx' hk => h.uniq j j' x x' hx hx' (by rw [← he j x hx, ← he j' x' hx']; exact hk),
    h.free⟩

/-! ### The table -/

def EVn : Nat := 68719481344
def rowA (rb i : W) : W := rb + i <<< (4 : Nat)

structure MemoSt where
  b : W
  rb : W
  bits : Nat
  n : Nat
  slots : List (Option W)
  key : W → W
  fld : W → W → W

def MemoSt.val (S : MemoSt) (off k : W) : W :=
  match OA.get S.key (home4 S.bits) S.slots k with
  | none => 0
  | some i => S.fld off i

def Fld (off : W) : Prop := off = 8 ∨ off = 12

/-- Where the parts of the table are: the descriptor block, the slots, the rows. -/
structure Lay (C : Ctx) (b rb : W) (bits : Nat) : Prop where
  rb_al : rb.toNat % 8 = 0
  rb_fits : rb.toNat + 2 ^ 31 < 2 ^ 64
  bd : Apart b.toNat (4 * 2 ^ bits) EVn 72
  rd : Apart rb.toNat (2 ^ 31) EVn 72
  br : Apart b.toNat (4 * 2 ^ bits) rb.toNat (2 ^ 31)
  dom_d : ∀ a : W, a.toNat % 8 = 0 → EVn ≤ a.toNat → a.toNat < EVn + 72 → C.dom a = true
  dom_r : ∀ a : W, a.toNat % 8 = 0 → rb.toNat ≤ a.toNat → a.toNat < rb.toNat + 2 ^ 31 →
    C.dom a = true

/-- The words `memo_put` writes when it does not grow: the count, the rows, the slots. -/
def Own (b rb : W) (bits : Nat) (a : W) : Prop :=
  a.toNat = EVn + 24 ∨ (rb.toNat ≤ a.toNat ∧ a.toNat < rb.toNat + 2 ^ 31) ∨
    (b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + 4 * 2 ^ bits)

structure MemoRep (C : Ctx) (m : W → W) (S : MemoSt) : Prop where
  lay : Lay C S.b S.rb S.bits
  idx : IdxAt C m EV S.b S.bits (enc S.key) S.slots
  inv : OA.Inv S.key (home4 S.bits) S.slots
  rows : ld64 C m TYT = some S.rb
  cnt : ld64 C m (EV + 24) = some (BitVec.ofNat 64 S.n)
  lim : ld64 C m (EV + 32) = some (BitVec.ofNat 64 (2 ^ (S.bits - 1)))
  n_lt : S.n < 2 ^ 27
  room : OA.load S.slots ≤ S.n
  ids : ∀ i : W, (∃ j : Nat, S.slots[j]? = some (some i)) ↔ 1 ≤ i.toNat ∧ i.toNat ≤ S.n
  rkey : ∀ i : W, 1 ≤ i.toNat → i.toNat ≤ S.n → m (rowA S.rb i) = S.key i
  rfld : ∀ i : W, 1 ≤ i.toNat → i.toNat ≤ S.n → ∀ off, Fld off →
    ld32 C m (rowA S.rb i + off) = some (S.fld off i)

theorem rowA_toNat {rb i : W} (h : rb.toNat + 2 ^ 31 < 2 ^ 64) (hi : i.toNat < 2 ^ 27) :
    (rowA rb i).toNat = rb.toNat + 16 * i.toNat := by
  simp only [rowA, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

theorem rowF_toNat {rb i off : W} (h : rb.toNat + 2 ^ 31 < 2 ^ 64) (hi : i.toNat < 2 ^ 27)
    (ho : Fld off) : (rowA rb i + off).toNat = rb.toNat + 16 * i.toNat + off.toNat ∧
      (off.toNat = 8 ∨ off.toNat = 12) := by
  have h1 := rowA_toNat h hi
  have h2 : off.toNat = 8 ∨ off.toNat = 12 := by rcases ho with rfl | rfl <;> simp
  refine ⟨?_, h2⟩
  rw [BitVec.toNat_add, h1]; omega

/-- The word both fields of row `i` live in. -/
theorem rowF_word {rb i off : W} (h : rb.toNat + 2 ^ 31 < 2 ^ 64) (ha : rb.toNat % 8 = 0)
    (hi : i.toNat < 2 ^ 27) (ho : Fld off) : align8 (rowA rb i + off) = rowA rb i + 8 := by
  obtain ⟨h1, h2⟩ := rowF_toNat h hi ho
  obtain ⟨h3, -⟩ := rowF_toNat h hi (off := 8) (.inl rfl)
  have h8 : (8 : W).toNat = 8 := rfl
  apply BitVec.eq_of_toNat_eq; rw [align8_toNat, h1, h3]; omega

/-- A write of one field of a row that exists. -/
theorem MemoRep.setF {C : Ctx} {m : W → W} {S : MemoSt} (h : MemoRep C m S) {i off v : W}
    (h1 : 1 ≤ i.toNat) (h2 : i.toNat ≤ S.n) (ho : Fld off) (hv : lo32 v = v) :
    ∃ m', st32 C m (rowA S.rb i + off) v = some m' ∧
      MemoRep C m' { S with fld := fun o j => if o = off ∧ j = i then v else S.fld o j } ∧
      ∀ a, ¬ Own S.b S.rb S.bits a → m' a = m a := by
  have hn := h.n_lt; have hf := h.lay.rb_fits; have ha := h.lay.rb_al
  have hi : i.toNat < 2 ^ 27 := by omega
  obtain ⟨e1, e2⟩ := rowF_toNat hf hi ho
  have e3 := (rowF_toNat hf hi (off := 8) (.inl rfl)).1
  have h8 : (8 : W).toNat = 8 := rfl
  have hw := rowF_word hf ha hi ho
  obtain ⟨m', hm, hs, h32, h64⟩ := st32_frame (C := C) (m := m) v
    (a := rowA S.rb i + off) (by omega)
    (by rw [hw]; exact h.lay.dom_r _ (by omega) (by omega) (by omega))
  rw [hw] at h64
  have out : ∀ a : W, (a.toNat < S.rb.toNat ∨ S.rb.toNat + 2 ^ 31 ≤ a.toNat) → m' a = m a :=
    fun a hh => h64 a (ne_of_toNat (by omega))
  have hrd := h.lay.rd; have hbr := h.lay.br; have hbf := h.idx.fits
  simp only [Apart, EVn] at hrd hbr
  have dw : ∀ a : W, 68719481344 ≤ a.toNat → a.toNat < 68719481344 + 72 → m' a = m a :=
    fun a h1 h2 => out a (by omega)
  refine ⟨m', hm, { h with
    idx := h.idx.frame (dw _ (by decide) (by decide)) (dw _ (by decide) (by decide))
      (dw _ (by decide) (by decide)) (fun j hj => out _ (by
        rw [align8_toNat, slot4_toNat hbf (by omega)]; have := h.idx.al; omega))
    rows := by simp only [ld64, dw TYT (by decide) (by decide)]; exact h.rows
    cnt := by simp only [ld64, dw (EV + 24) (by decide) (by decide)]; exact h.cnt
    lim := by simp only [ld64, dw (EV + 32) (by decide) (by decide)]; exact h.lim
    rkey := fun j j1 (j2 : j.toNat ≤ S.n) => by
      have := rowA_toNat hf (i := j) (by omega)
      show m' (rowA S.rb j) = S.key j
      rw [h64 _ (ne_of_toNat (by omega))]; exact h.rkey j j1 j2
    rfld := fun j j1 (j2 : j.toNat ≤ S.n) o hoo => ?_ }, fun a hna => out a (by
      simp only [Own, not_or, not_and, Nat.not_lt] at hna; omega)⟩
  obtain ⟨g1, g2⟩ := rowF_toNat hf (i := j) (by omega) hoo
  show ld32 C m' (rowA S.rb j + o) = some (if o = off ∧ j = i then v else S.fld o j)
  by_cases hc : o = off ∧ j = i
  · obtain ⟨rfl, rfl⟩ := hc
    rw [hs, hv]; simp
  · rw [h32 _ (by omega) (ne_of_toNat (fun e => hc ?_)), h.rfld j j1 j2 o hoo]
    · simp only [hc, ite_false]
    · exact ⟨BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega)⟩

/-- The probe looks at the keys of payloads held only. -/
theorem probe_congr {ι κ : Type} [DecidableEq κ]
    {key key' : ι → κ} {slots : List (Option ι)} {h : Nat} {k : κ}
    (he : ∀ (j : Nat) x, slots[j]? = some (some x) → key' x = key x) :
    ∀ f d, OA.probe key' slots h k f d = OA.probe key slots h k f d
  | 0, _ => rfl
  | f + 1, d => by
    rw [OA.probe, OA.probe]
    split
    · rfl
    · rfl
    · rename_i x hx; rw [he _ x hx, probe_congr he f (d + 1)]

theorem put_probe_none {ι κ : Type} [DecidableEq κ]
    {key key' : ι → κ} {home : κ → Nat} {slots : List (Option ι)} {i : ι} {k : κ} {j : Nat}
    {r : Option ι} (he : ∀ (j : Nat) x, slots[j]? = some (some x) → key' x = key x)
    (hp : OA.probe key slots (home k) k slots.length 0 = some (j, r)) (hi : key' i = k) :
    OA.put key' home slots i = slots.set j (some i) := by
  rw [OA.put, hi, probe_congr he, hp]

theorem get_key_congr {key key' : W → W} {home : W → Nat} {slots : List (Option W)}
    (h : OA.Inv key home slots)
    (he : ∀ (j : Nat) x, slots[j]? = some (some x) → key' x = key x) (k : W) :
    OA.get key' home slots k = OA.get key home slots k := by
  apply Option.ext; intro x
  rw [OA.get_some_iff h, OA.get_some_iff (inv_congr h he)]
  constructor <;> rintro ⟨⟨j, hj⟩, hk⟩
  · exact ⟨⟨j, hj⟩, by rw [← he j x hj]; exact hk⟩
  · exact ⟨⟨j, hj⟩, by rw [he j x hj]; exact hk⟩

theorem lo32_small {w : W} (h : w.toNat < 2 ^ 32) : lo32 w = w := by
  apply BitVec.eq_of_toNat_eq
  have := w.isLt
  simp only [lo32, BitVec.toNat_ofNat]; omega

theorem enc_lo {key : W → W} {i : W} (hi : i.toNat < 2 ^ 27) : lo32 (enc key i) = enc key i := by
  apply lo32_small
  rw [enc, BitVec.toNat_or, tg, BitVec.toNat_and]
  exact Nat.or_lt_two_pow (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) (by omega)

def upd (f : W → W) (i k : W) : W → W := fun j => if j = i then k else f j

/-- The table with a new row for `k`, whose field `off` is `v`. -/
def MemoSt.ins (S : MemoSt) (k off v : W) : MemoSt :=
  let i := BitVec.ofNat 64 S.n + 1
  { S with
    n := S.n + 1
    key := upd S.key i k
    slots := OA.put (upd S.key i k) (home4 S.bits) S.slots i
    fld := fun o j => if j = i then (if o = off then v else 0) else S.fld o j }

/-- The five writes of a miss. -/
theorem MemoRep.insert {C : Ctx} {m : W → W} {S : MemoSt} (h : MemoRep C m S) {k off v : W}
    (ho : Fld off) (hv : lo32 v = v) (hs : S.n < 2 ^ (S.bits - 1)) (hn : S.n + 1 < 2 ^ 27)
    {j : Nat}
    (hp : OA.probe S.key S.slots (home4 S.bits k) k S.slots.length 0 = some (j, none)) :
    ∃ m1 m2 m3 m4 m5, st64 C m (rowA S.rb (BitVec.ofNat 64 S.n + 1)) k = some m1 ∧
      st64 C m1 (rowA S.rb (BitVec.ofNat 64 S.n + 1) + 8) 0 = some m2 ∧
      st32 C m2 (rowA S.rb (BitVec.ofNat 64 S.n + 1) + off) v = some m3 ∧
      st32 C m3 (slot4 S.b j) (tg k ||| (BitVec.ofNat 64 S.n + 1)) = some m4 ∧
      st64 C m4 (EV + 24) (BitVec.ofNat 64 S.n + 1) = some m5 ∧
      MemoRep C m5 (S.ins k off v) ∧ ∀ a, ¬ Own S.b S.rb S.bits a → m5 a = m a := by
  have h1w : (1 : W).toNat = 1 := rfl
  have h8 : (8 : W).toNat = 8 := rfl
  have hin : (BitVec.ofNat 64 S.n + 1).toNat = S.n + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1w]; omega
  have hSi : S.ins k off v = { S with
      n := S.n + 1
      key := upd S.key (BitVec.ofNat 64 S.n + 1) k
      slots := OA.put (upd S.key (BitVec.ofNat 64 S.n + 1) k) (home4 S.bits) S.slots
        (BitVec.ofNat 64 S.n + 1)
      fld := fun o j => if j = BitVec.ofNat 64 S.n + 1 then (if o = off then v else 0)
        else S.fld o j } := rfl
  rw [hSi]
  generalize hi : BitVec.ofNat 64 S.n + 1 = i at hin ⊢
  have hf := h.lay.rb_fits; have ha := h.lay.rb_al; have hbf := h.idx.fits; have hba := h.idx.al
  have hb0 := h.idx.bits_pos
  have hpow : 2 ^ S.bits = 2 * 2 ^ (S.bits - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hrd := h.lay.rd; have hbr := h.lay.br; have hbd := h.lay.bd
  simp only [Apart, EVn] at hrd hbr hbd
  obtain ⟨hj, -⟩ := OA.probe_sound _ _ hp
  have hjl : j < 2 ^ S.bits := h.idx.len ▸ (List.getElem?_eq_some_iff.mp hj).1
  -- the rows held are old ones, on which the new keys agree
  have held : ∀ (j : Nat) x, S.slots[j]? = some (some x) → x ≠ i := fun j x hx e => by
    have := ((h.ids x).mp ⟨j, hx⟩).2; rw [e] at this; omega
  have hkey : ∀ (j : Nat) x, S.slots[j]? = some (some x) → upd S.key i k x = S.key x :=
    fun j x hx => by simp only [upd, held j x hx, ite_false]
  have hki : upd S.key i k i = k := by simp only [upd, ite_true]
  have hnone : OA.get S.key (home4 S.bits) S.slots k = none := by rw [OA.get, hp]
  have habs := (OA.get_none_iff h.inv).mp hnone
  have hinv' := inv_congr h.inv hkey
  have hput : OA.put (upd S.key i k) (home4 S.bits) S.slots i = S.slots.set j (some i) := 
    put_probe_none hkey hp hki
  have hroom : OA.load S.slots + 1 < S.slots.length := by have := h.room; rw [h.idx.len]; omega
  obtain ⟨hI', -, hmem⟩ := OA.put_inv hinv' i hroom
  -- the addresses
  have r1 := rowA_toNat hf (i := i) (by omega)
  have r2 := (rowF_toNat hf (i := i) (by omega) (off := 8) (.inl rfl)).1
  obtain ⟨r3, r4⟩ := rowF_toNat hf (i := i) (by omega) ho
  have rw3 := rowF_word hf ha (i := i) (by omega) ho
  have sl := slot4_toNat hbf (Nat.le_of_lt hjl)
  have slw := align8_toNat (slot4 S.b j)
  -- the writes
  obtain ⟨m1, e1, w1, -, f1⟩ := st64_frame (C := C) (m := m) k
    (h.lay.dom_r (rowA S.rb i) (by omega) (by omega) (by omega))
  obtain ⟨m2, e2, w2, -, f2⟩ := st64_frame (C := C) (m := m1) 0
    (h.lay.dom_r (rowA S.rb i + 8) (by omega) (by omega) (by omega))
  obtain ⟨m3, e3, w3, g3, f3⟩ := st32_frame (C := C) (m := m2) v (a := rowA S.rb i + off)
    (by omega) (by rw [rw3]; exact h.lay.dom_r _ (by omega) (by omega) (by omega))
  rw [rw3] at f3
  have old3 : ∀ a : W, a.toNat ≠ S.rb.toNat + 16 * (S.n + 1) →
      a.toNat ≠ S.rb.toNat + 16 * (S.n + 1) + 8 → m3 a = m a := fun a n1 n2 => by
    rw [f3 a (ne_of_toNat (by omega)), f2 a (ne_of_toNat (by omega)), f1 a (ne_of_toNat (by omega))]
  have idx3 : IdxAt C m3 EV S.b S.bits (enc (upd S.key i k)) S.slots :=
    (h.idx.frame (old3 _ (by have : EV.toNat = 68719481344 := rfl; omega)
        (by have : EV.toNat = 68719481344 := rfl; omega))
      (old3 _ (by have : (EV + 8).toNat = 68719481352 := rfl; omega)
        (by have : (EV + 8).toNat = 68719481352 := rfl; omega))
      (old3 _ (by have : (EV + 16).toNat = 68719481360 := rfl; omega)
        (by have : (EV + 16).toNat = 68719481360 := rfl; omega))
      (fun j' hj' => old3 _ (by rw [align8_toNat, slot4_toNat hbf (by omega)]; omega)
        (by rw [align8_toNat, slot4_toNat hbf (by omega)]; omega))).congr
      (fun j x hx => by simp only [enc, hkey j x hx])
  have hi0 : i ≠ 0 := ne_of_toNat (by rw [hin]; exact Nat.succ_ne_zero _)
  obtain ⟨m4, e4, idx4, g4, f4⟩ := idx3.set hjl i (enc_ne hi0) (enc_lo (by omega))
  have hen : enc (upd S.key i k) i = tg k ||| i := by rw [enc, hki]
  rw [hen] at e4
  have n24 : (EV + 24).toNat = 68719481368 := rfl
  obtain ⟨m5, e5, w5, -, f5⟩ := st64_frame (C := C) (m := m4) i
    (h.lay.dom_d (EV + 24) (by decide) (by decide) (by decide))
  -- what is as it was
  have old5 : ∀ a : W, a.toNat ≠ S.rb.toNat + 16 * (S.n + 1) →
      a.toNat ≠ S.rb.toNat + 16 * (S.n + 1) + 8 → a.toNat ≠ (S.b.toNat + 4 * j) / 8 * 8 →
      a.toNat ≠ 68719481368 → m5 a = m a := fun a n1 n2 n3 n4 => by
    rw [f5 a (ne_of_toNat (by omega)), f4 a (ne_of_toNat (by omega)), old3 a n1 n2]
  have oldd : ∀ a : W, 68719481344 ≤ a.toNat → a.toNat < 68719481344 + 72 →
      a.toNat ≠ 68719481368 → m5 a = m a := fun a h1 h2 h3 =>
    old5 a (by omega) (by omega) (by omega) h3
  have keep53 : ∀ a : W, S.rb.toNat ≤ a.toNat → a.toNat < S.rb.toNat + 2 ^ 31 → m5 a = m3 a :=
    fun a h1 h2 => by rw [f5 a (ne_of_toNat (by omega)), f4 a (ne_of_toNat (by omega))]
  refine ⟨m1, m2, m3, m4, m5, e1, e2, e3, e4, e5, ?_, fun a hna => ?_⟩
  · refine {
      lay := h.lay
      idx := ?_
      inv := hI'
      rows := by simp only [ld64, oldd TYT (by decide) (by decide) (by decide)]; exact h.rows
      cnt := ?_
      lim := by simp only [ld64, oldd (EV + 32) (by decide) (by decide) (by decide)]; exact h.lim
      n_lt := hn
      room := by
        show OA.load (OA.put _ _ _ _) ≤ S.n + 1
        rw [hput, OA.load_set_none _ _ hj]; exact Nat.succ_le_succ h.room
      ids := fun x => ?_
      rkey := fun x x1 (x2 : x.toNat ≤ S.n + 1) => ?_
      rfld := fun x x1 (x2 : x.toNat ≤ S.n + 1) o hoo => ?_ }
    · show IdxAt C m5 EV S.b S.bits (enc (upd S.key i k)) (OA.put _ _ _ _)
      rw [hput]
      refine idx4.frame (f5 _ (by decide)) (f5 _ (by decide)) (f5 _ (by decide)) (fun j' hj' =>
        f5 _ (ne_of_toNat ?_))
      rw [align8_toNat, slot4_toNat hbf (by omega)]; omega
    · show ld64 C m5 (EV + 24) = some (BitVec.ofNat 64 (S.n + 1))
      rw [ld64, ite_eq_left (h.lay.dom_d (EV + 24) (by decide) (by decide) (by decide)), w5]
      exact congrArg some (BitVec.eq_of_toNat_eq (by rw [hin, BitVec.toNat_ofNat]; omega))
    · show (∃ j : Nat, (OA.put _ _ _ _)[j]? = some (some x)) ↔ 1 ≤ x.toNat ∧ x.toNat ≤ S.n + 1
      rw [hmem x, hki]
      constructor
      · rintro (rfl | ⟨-, hx⟩)
        · omega
        · have := (h.ids x).mp hx; omega
      · rintro ⟨x1, x2⟩
        by_cases hx : x.toNat = S.n + 1
        · exact .inl (BitVec.eq_of_toNat_eq (by omega))
        · obtain ⟨j', hj'⟩ := (h.ids x).mpr ⟨x1, by omega⟩
          exact .inr ⟨by rw [hkey j' x hj']; exact habs j' x hj', j', hj'⟩
    · have q := rowA_toNat hf (i := x) (by omega)
      show m5 (rowA S.rb x) = upd S.key i k x
      rw [keep53 _ (by omega) (by omega)]
      by_cases hx : x = i
      · subst hx
        rw [hki, f3 _ (ne_of_toNat (by omega)), f2 _ (ne_of_toNat (by omega)), w1]
      · have hx' : x.toNat ≠ i.toNat := fun e => hx (BitVec.eq_of_toNat_eq e)
        simp only [upd, hx, ite_false]
        rw [old3 _ (by omega) (by omega)]; exact h.rkey x x1 (by omega)
    · obtain ⟨q1, q2⟩ := rowF_toNat hf (i := x) (by omega) hoo
      have q3 := rowF_word hf ha (i := x) (by omega) hoo
      have q4 := (rowF_toNat hf (i := x) (by omega) (off := 8) (.inl rfl)).1
      show ld32 C m5 (rowA S.rb x + o) =
        some (if x = i then (if o = off then v else 0) else S.fld o x)
      rw [ld32_congr (m := m3) (by omega) (by rw [q3]; exact keep53 _ (by omega) (by omega))]
      by_cases hx : x = i
      · subst hx
        by_cases hoff : o = off
        · subst hoff; rw [w3, hv]; simp
        · rw [g3 _ (by omega) (ne_of_toNat (fun e => hoff (BitVec.eq_of_toNat_eq (by omega))))]
          rw [ld32_eq C _ (by omega), q3, w2,
            ite_eq_left (h.lay.dom_r (rowA S.rb x + 8) (by omega) (by omega) (by omega))]
          simp only [hoff, ite_true, ite_false]
          split <;> rfl
      · have hx' : x.toNat ≠ i.toNat := fun e => hx (BitVec.eq_of_toNat_eq e)
        simp only [hx, ite_false]
        rw [ld32_congr (m := m) (by omega) (by rw [q3]; exact old3 _ (by omega) (by omega))]
        exact h.rfld x x1 (by omega) o hoo
  · simp only [Own, EVn, not_or, not_and, Nat.not_lt] at hna
    exact old5 a (by omega) (by omega) (by omega) (by omega)

/-! ### The table as a function -/

/-- Room for one more row without growing. -/
def Slack (S : MemoSt) : Prop := S.n < 2 ^ (S.bits - 1)

/-- The function `f` with the value `v` at one point. -/
def set2 (f : W → W → W) (off k v : W) : W → W → W :=
  fun o k' => if k' = k ∧ o = off then v else f o k'

theorem val_setF {C : Ctx} {m : W → W} {S : MemoSt} (h : MemoRep C m S) {i k off v : W}
    (hg : OA.get S.key (home4 S.bits) S.slots k = some i) :
    MemoSt.val { S with fld := fun o j => if o = off ∧ j = i then v else S.fld o j } =
      set2 S.val off k v := by
  funext o k'
  simp only [MemoSt.val, set2]
  by_cases hk : k' = k
  · subst hk; simp only [hg, and_true, true_and]
  · cases hg' : OA.get S.key (home4 S.bits) S.slots k' with
    | none => simp [hk]
    | some j =>
      have hj : j ≠ i := fun e => hk (by
        rw [← ((OA.get_some_iff h.inv).mp hg').2, ← ((OA.get_some_iff h.inv).mp hg).2, e])
      simp [hk, hj]

theorem val_ins {C : Ctx} {m m' : W → W} {S : MemoSt} (h : MemoRep C m S) {k off v : W}
    (h' : MemoRep C m' (S.ins k off v)) (hn : S.n + 1 < 2 ^ 27)
    (hnone : OA.get S.key (home4 S.bits) S.slots k = none) :
    (S.ins k off v).val = set2 S.val off k v := by
  have h1w : (1 : W).toNat = 1 := rfl
  have hin : (BitVec.ofNat 64 S.n + 1).toNat = S.n + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1w]; omega
  have held : ∀ (j : Nat) x, S.slots[j]? = some (some x) → x ≠ BitVec.ofNat 64 S.n + 1 :=
    fun j x hx e => by have := ((h.ids x).mp ⟨j, hx⟩).2; rw [e] at this; omega
  have hmem : ∀ x : W, (∃ j : Nat, (S.ins k off v).slots[j]? = some (some x)) ↔
      1 ≤ x.toNat ∧ x.toNat ≤ S.n + 1 := h'.ids
  have inv' : OA.Inv (S.ins k off v).key (home4 S.bits) (S.ins k off v).slots := h'.inv
  have hki : (S.ins k off v).key (BitVec.ofNat 64 S.n + 1) = k := by simp [MemoSt.ins, upd]
  funext o k'
  simp only [set2]
  by_cases hk : k' = k
  · subst hk
    have : OA.get (S.ins k' off v).key (home4 S.bits) (S.ins k' off v).slots k' =
        some (BitVec.ofNat 64 S.n + 1) :=
      (OA.get_some_iff inv').mpr ⟨(hmem _).mpr (by omega), hki⟩
    show (match OA.get (S.ins k' off v).key (home4 S.bits) (S.ins k' off v).slots k' with
      | none => 0 | some i => (S.ins k' off v).fld o i) = _
    rw [this]
    simp [MemoSt.ins, MemoSt.val, hnone]
  · have hge : OA.get (S.ins k off v).key (home4 S.bits) (S.ins k off v).slots k' =
        OA.get S.key (home4 S.bits) S.slots k' := by
      apply Option.ext; intro x
      rw [OA.get_some_iff inv', OA.get_some_iff h.inv, hmem, h.ids]
      by_cases hx : x = BitVec.ofNat 64 S.n + 1
      · subst hx; rw [hki]
        exact ⟨fun e => absurd e.2.symm hk, fun e => by have := e.1.2; omega⟩
      · have hx' : x.toNat ≠ S.n + 1 := fun e => hx (BitVec.eq_of_toNat_eq (by omega))
        have : (S.ins k off v).key x = S.key x := ite_eq_right hx
        rw [this]
        exact ⟨fun e => ⟨by omega, e.2⟩, fun e => ⟨by omega, e.2⟩⟩
    show (match OA.get (S.ins k off v).key (home4 S.bits) (S.ins k off v).slots k' with
      | none => 0 | some i => (S.ins k off v).fld o i) = _
    rw [hge]
    simp only [hk, false_and, ite_false, MemoSt.val]
    cases hg' : OA.get S.key (home4 S.bits) S.slots k' with
    | none => rfl
    | some j =>
      obtain ⟨⟨j', hj'⟩, -⟩ := (OA.get_some_iff h.inv).mp hg'
      exact ite_eq_right (held j' j hj')

/-- The parts of the table with its spare area, and the words `A` they lie in. -/
structure Area (C : Ctx) (A : W → Prop) (rb b nb : W) (cap : Nat) : Prop where
  rb_al : rb.toNat % 8 = 0
  rb_fits : rb.toNat + 2 ^ 31 < 2 ^ 64
  rd : Apart rb.toNat (2 ^ 31) EVn 72
  bd : Apart b.toNat (4 * 2 ^ cap) EVn 72
  nd : Apart nb.toNat (4 * 2 ^ cap) EVn 72
  br : Apart b.toNat (4 * 2 ^ cap) rb.toNat (2 ^ 31)
  nr : Apart nb.toNat (4 * 2 ^ cap) rb.toNat (2 ^ 31)
  dom_d : ∀ a : W, a.toNat % 8 = 0 → EVn ≤ a.toNat → a.toNat < EVn + 72 → C.dom a = true
  dom_r : ∀ a : W, a.toNat % 8 = 0 → rb.toNat ≤ a.toNat → a.toNat < rb.toNat + 2 ^ 31 →
    C.dom a = true
  inA : ∀ a : W, (EVn ≤ a.toNat ∧ a.toNat < EVn + 72) ∨
    (rb.toNat ≤ a.toNat ∧ a.toNat < rb.toNat + 2 ^ 31) ∨
    (b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + 4 * 2 ^ cap) ∨
    (nb.toNat ≤ a.toNat ∧ a.toNat < nb.toNat + 4 * 2 ^ cap) → A a
  /-- where the rows are, and the area of the index, which has room for two -/
  win : cap = 28 ∧ rb = 188175351808 ∧ (186027868160 ≤ b.toNat ∧ b.toNat ≤ 186027868160 + 2 ^ 30) ∧ (186027868160 ≤ nb.toNat ∧ nb.toNat ≤ 186027868160 + 2 ^ 30)

theorem Area.swap {C : Ctx} {A : W → Prop} {rb b nb : W} {cap : Nat} (h : Area C A rb b nb cap) :
    Area C A rb nb b cap :=
  { h with
    bd := h.nd, nd := h.bd, br := h.nr, nr := h.br
    inA := fun a ha => h.inA a (by rcases ha with h | h | h | h <;> simp [h])
    win := ⟨h.win.1, h.win.2.1, h.win.2.2.2, h.win.2.2.1⟩ }

theorem Area.lay {C : Ctx} {A : W → Prop} {rb b nb : W} {cap bits : Nat}
    (h : Area C A rb b nb cap) (hb : bits ≤ cap) : Lay C b rb bits := by
  have hp : 2 ^ bits ≤ 2 ^ cap := Nat.pow_le_pow_right (by decide) hb
  have h1 := h.bd; have h2 := h.br
  exact { h with
    bd := by simp only [Apart] at h1 ⊢; omega
    br := by simp only [Apart] at h2 ⊢; omega }

theorem Area.own {C : Ctx} {A : W → Prop} {rb b nb : W} {cap bits : Nat}
    (h : Area C A rb b nb cap) (hb : bits ≤ cap) {a : W} (ha : Own b rb bits a) : A a := by
  have hp : 2 ^ bits ≤ 2 ^ cap := Nat.pow_le_pow_right (by decide) hb
  apply h.inA
  rcases ha with h | h | h
  · exact .inl (by omega)
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl (by omega)))

/-- The two areas after writes to the live slots, the count and elsewhere. -/
theorem Two.frame {C : Ctx} {m m' : W → W} {d b nb : W} {bits cap : Nat}
    (h : Two C m d b nb bits cap)
    (h1 : ∀ a : W, d.toNat ≤ a.toNat → a.toNat < d.toNat + 64 → a.toNat ≠ d.toNat + 24 → m' a = m a)
    (h2 : ∀ a : W, b.toNat + 4 * 2 ^ bits ≤ a.toNat → a.toNat < b.toNat + 4 * 2 ^ cap → m' a = m a)
    (h3 : ∀ a : W, nb.toNat ≤ a.toNat → a.toNat < nb.toNat + 4 * 2 ^ cap → m' a = m a) :
    Two C m' d b nb bits cap := by
  have hf := h.d_fits
  have k : ∀ j, j < 64 → j ≠ 24 → m' (d + BitVec.ofNat 64 j) = m (d + BitVec.ofNat 64 j) :=
    fun j hj hn => by
      have := addK d j (by omega)
      exact h1 _ (by omega) (by omega) (by omega)
  exact { h with
    p0 := (h1 d (by omega) (by omega) (by omega)).trans h.p0
    p1 := (k 8 (by decide) (by decide)).trans h.p1
    p2 := (k 16 (by decide) (by decide)).trans h.p2
    p4 := (k 32 (by decide) (by decide)).trans h.p4
    p5 := (k 40 (by decide) (by decide)).trans h.p5
    p6 := by rw [show m' (d + 48) = m (d + 48) from k 48 (by decide) (by decide)]; exact h.p6
    p7 := (k 56 (by decide) (by decide)).trans h.p7
    z1 := fun a a1 a2 a3 => (h2 a a2 a3).trans (h.z1 a a1 a2 a3)
    z2 := fun a a1 a2 a3 => (h3 a (by omega) a3).trans (h.z2 a a1 a2 a3) }

/-- The memory holds a memo table with the values `f`, inside the words `A`, with room. -/
def Memo (C : Ctx) (A : W → Prop) (m : W → W) (f : W → W → W) : Prop :=
  ∃ S nb cap, MemoRep C m S ∧ Slack S ∧ Two C m EV S.b nb S.bits cap ∧ Area C A S.rb S.b nb cap ∧
    S.val = f

/-- **`memo_grow_ret`**: a full table gets twice as many slots; its values stay. -/
theorem memo_grow_wp {C : Ctx} {A : W → Prop} {X : MlS → W → St σ → Prop}
    (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} {S : MemoSt} {nb v : W} {cap : Nat}
    (h : MemoRep C s.mem S) (hfull : S.n = 2 ^ (S.bits - 1))
    (h2 : Two C s.mem EV S.b nb S.bits cap) (hA : Area C A S.rb S.b nb cap)
    (hf : HintOk s.ffi relName) :
    wp (l_memo_grow_ret C v) (fun w s' => w = v ∧ SameF s.ffi s'.ffi ∧ Memo C A s'.mem S.val ∧
      ∀ a, ¬ A a → s'.mem a = s.mem a) X s := by
  have e0 : EV.toNat = 68719481344 := rfl
  have e24 : (EV + 24).toNat = 68719481368 := rfl
  have eT : TYT.toNat = 68719481408 := rfl
  have hrf := hA.rb_fits; have hra := hA.rb_al
  have hrd := hA.rd; have hbd := hA.bd; have hnd := hA.nd; have hbr := hA.br; have hnr := hA.nr
  have hap := h2.ap
  simp only [Apart, EVn] at hrd hbd hnd hbr hnr hap
  have hnl := h.n_lt
  refine wp_retS (wp_seqS (wp_call ((rtab_double_wp (s := s.dec) hX h2 hf).imp ?_
    fun _ _ _ hx => wp_throw hx)))
  rintro w ⟨m1, c1, f1⟩ ⟨hf1, two1, zero1, hcnt, hfr⟩
  have hf1 : SameF s.ffi f1 := hf1
  have two1 : Two C m1 EV nb S.b (S.bits + 1) cap := two1
  have zero1 : ZeroFrom m1 nb 0 cap := zero1
  have hcnt : m1 (EV + 24) = s.mem (EV + 24) := hcnt
  have hfr : ∀ a : W, (a.toNat < EV.toNat ∨ EV.toNat + 64 ≤ a.toNat) →
    (a.toNat < S.b.toNat ∨ S.b.toNat + 4 * 2 ^ cap ≤ a.toNat) → m1 a = s.mem a := hfr
  have hle := two1.le
  have hpc : 2 ^ (S.bits + 1) ≤ 2 ^ cap := Nat.pow_le_pow_right (by decide) hle
  have hp1 : 2 ^ (S.bits + 1) = 2 * 2 ^ S.bits := Nat.pow_succ'
  have hb0 := h.idx.bits_pos
  have hp0 : 2 ^ S.bits = 2 * 2 ^ (S.bits - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hcap28 := two1.cap_le
  have hnf := two1.b1.fits
  -- the rows are as they were
  have rows1 : ∀ a : W, S.rb.toNat ≤ a.toNat → a.toNat < S.rb.toNat + 2 ^ 31 → m1 a = s.mem a :=
    fun a h1 h2 => hfr a (by omega) (by omega)
  have hrow : ∀ i : W, 1 ≤ i.toNat → i.toNat ≤ S.n → ld64 C m1 (rowA S.rb i) = some (S.key i) :=
    fun i i1 i2 => by
      have := rowA_toNat hrf (i := i) (by omega)
      rw [ld64, ite_eq_left (hA.dom_r _ (by omega) (by omega) (by omega)),
        rows1 _ (by omega) (by omega), h.rkey i i1 i2]
  have hrows : ld64 C m1 TYT = some S.rb := by
    have := h.rows
    simp only [ld64, hfr TYT (by omega) (by omega)] at this ⊢; exact this
  have hcnt1 : ld64 C m1 (EV + 24) = some (BitVec.ofNat 64 S.n) := by
    have := h.cnt
    simp only [ld64, hcnt] at this ⊢; exact this
  refine wp_pure (wp_ev hrows (wp_ev hcnt1 (wp_popS (wp_seqM (fun vs s' => ∃ slots,
    vs = [BitVec.ofNat 64 S.n, BitVec.ofNat 64 (S.n + 1), S.rb, v] ∧ SameF s.ffi s'.ffi ∧
    IdxAt C s'.mem EV nb (S.bits + 1) (enc S.key) slots ∧
    OA.Inv S.key (home4 (S.bits + 1)) slots ∧ OA.load slots ≤ S.n ∧
    (∀ x : W, (∃ j : Nat, slots[j]? = some (some x)) ↔ 1 ≤ x.toNat ∧ x.toNat ≤ S.n) ∧
    ∀ a : W, (a.toNat < nb.toNat ∨ nb.toNat + 4 * 2 ^ (S.bits + 1) ≤ a.toNat) → s'.mem a = m1 a)
    ?_ ?_))))
  · refine wp_while (fun vs s' => ∃ i slots, i ≤ S.n ∧
      vs = [BitVec.ofNat 64 S.n, BitVec.ofNat 64 (i + 1), S.rb, v] ∧ SameF s.ffi s'.ffi ∧
      IdxAt C s'.mem EV nb (S.bits + 1) (enc S.key) slots ∧
      OA.Inv S.key (home4 (S.bits + 1)) slots ∧ OA.load slots ≤ i ∧
      (∀ x : W, (∃ j : Nat, slots[j]? = some (some x)) ↔ 1 ≤ x.toNat ∧ x.toNat ≤ i) ∧
      ∀ a : W, (a.toNat < nb.toNat ∨ nb.toNat + 4 * 2 ^ (S.bits + 1) ≤ a.toNat) →
        s'.mem a = m1 a) ?_
      ⟨0, _, Nat.zero_le _, rfl, hf1, two1.empty zero1 _, OA.Inv.empty (Nat.two_pow_pos _) (fun k => ?_),
        by rw [OA.load_replicate]; exact Nat.le_refl _,
        fun x => ⟨fun ⟨j, hj⟩ => absurd hj OA.replicate_get, fun h => by omega⟩, fun _ _ => rfl⟩
    · rintro vs ⟨m2, c2, f2⟩ ⟨i, slots, hi, rfl, hf2, idx, inv, hload, hids, hkeep⟩
      have hin : (BitVec.ofNat 64 S.n).toNat = S.n := by rw [BitVec.toNat_ofNat]; omega
      have hii : (BitVec.ofNat 64 (i + 1)).toNat = i + 1 := by rw [BitVec.toNat_ofNat]; omega
      have hf2 : SameF s.ffi f2 := hf2
      have idx : IdxAt C m2 EV nb (S.bits + 1) (enc S.key) slots := idx
      have hkeep : ∀ a : W, (a.toNat < nb.toNat ∨ nb.toNat + 4 * 2 ^ (S.bits + 1) ≤ a.toNat) →
        m2 a = m1 a := hkeep
      refine ⟨_, rfl, fun h0 => ?_, fun h1 => ?_⟩
      · have : ¬ BitVec.ofNat 64 (i + 1) ≤ BitVec.ofNat 64 S.n := fun hc => by
          have h0 : (if BitVec.ofNat 64 (i + 1) ≤ BitVec.ofNat 64 S.n then (1 : W) else 0) = 0 := h0
          rw [ite_eq_left hc] at h0; exact absurd h0 (by decide)
        rw [BitVec.le_def, hin, hii] at this
        obtain rfl : i = S.n := by omega
        exact ⟨slots, rfl, hf2, idx, inv, hload, hids, hkeep⟩
      · have : BitVec.ofNat 64 (i + 1) ≤ BitVec.ofNat 64 S.n := Decidable.byContradiction fun hc => by
          have h1 : (if BitVec.ofNat 64 (i + 1) ≤ BitVec.ofNat 64 S.n then (1 : W) else 0) ≠ 0 := h1
          exact h1 (ite_eq_right hc)
        rw [BitVec.le_def, hin, hii] at this
        generalize hx : BitVec.ofNat 64 (i + 1) = x at hii ⊢
        have hr := rowA_toNat hrf (i := x) (by omega)
        have hread : ld64 C m2 (rowA S.rb x) = some (S.key x) := by
          have := hrow x (by omega) (by omega)
          simp only [ld64, hkeep (rowA S.rb x) (by omega)] at this ⊢; exact this
        refine wp_ev hread (wp_popS (wp_seqS (wp_call ?_)))
        have hx0 : x ≠ 0 := ne_of_toNat (by rw [hii]; exact Nat.succ_ne_zero _)
        have hnew : ∀ (j : Nat) y, slots[j]? = some (some y) → S.key y ≠ S.key x := by
          intro j y hy hk
          obtain ⟨y1, y2⟩ := (hids y).mp ⟨j, hy⟩
          obtain ⟨j1, hj1⟩ := (h.ids y).mpr ⟨y1, by omega⟩
          obtain ⟨j2, hj2⟩ := (h.ids x).mpr ⟨by omega, by omega⟩
          obtain rfl := h.inv.uniq j1 j2 y x hj1 hj2 hk
          rw [hj1] at hj2
          obtain rfl := Option.some.inj (Option.some.inj hj2); omega
        refine (rtab_enter_wp (s := St.dec (St.dec ⟨m2, c2, f2⟩)) (hh := S.key x * GOLD) idx inv x rfl hnew
          (enc_ne hx0) (enc_lo (by omega))).imp ?_ fun _ _ _ hx => hx.elim
        rintro w ⟨m3, c3, f3⟩ ⟨-, hf3, idx3, j, hj, -, hw3⟩
        obtain rfl : f3 = f2 := hf3
        obtain ⟨inv3, hl3, hm3⟩ := OA.put_inv inv x (by rw [idx.len]; omega)
        refine wp_pure (wp_pure ⟨i + 1, _, by omega, ?_, hf2, idx3, inv3, by omega, fun y => ?_,
          fun a ha => ?_⟩)
        · have : x + 1 = BitVec.ofNat 64 (i + 1 + 1) := by
            rw [← hx]; apply BitVec.eq_of_toNat_eq
            have h1w : (1 : W).toNat = 1 := rfl
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h1w]; omega
          exact congrArg (fun z => [BitVec.ofNat 64 S.n, z, S.rb, v]) this
        · rw [hm3 y]
          constructor
          · rintro (rfl | ⟨-, hy⟩)
            · omega
            · have := (hids y).mp hy; omega
          · rintro ⟨y1, y2⟩
            by_cases hy : y.toNat = i + 1
            · exact .inl (BitVec.eq_of_toNat_eq (by omega))
            · obtain ⟨j', hj'⟩ := (hids y).mpr ⟨y1, by omega⟩
              exact .inr ⟨hnew j' y hj', j', hj'⟩
        · have q := slot4_toNat (b := nb) (j := j) (n := 2 ^ (S.bits + 1)) (by omega) (by omega)
          have q2 := align8_toNat (slot4 nb j)
          have hna := two1.b1.al
          exact (hw3 a (ne_of_toNat (by omega))).trans (hkeep a ha)
    · rw [home4, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
        show S.bits + 1 + (64 - (S.bits + 1)) = 64 by omega]
      exact BitVec.isLt _
  · rintro _ ⟨m2, c2, f2⟩ ⟨slots, rfl, hf2, idx, inv, hload, hids, hkeep⟩
    have idx : IdxAt C m2 EV nb (S.bits + 1) (enc S.key) slots := idx
    have hkeep : ∀ a : W, (a.toNat < nb.toNat ∨ nb.toNat + 4 * 2 ^ (S.bits + 1) ≤ a.toNat) →
      m2 a = m1 a := hkeep
    have two2 : Two C m2 EV nb S.b (S.bits + 1) cap := two1.frame
      (fun a a1 a2 _ => hkeep a (by omega)) (fun a a1 _ => hkeep a (.inr a1))
      (fun a a1 a2 => hkeep a (by omega))
    refine wp_pure ⟨rfl, hf2, ⟨{ S with b := nb, bits := S.bits + 1, slots := slots }, S.b, cap,
      ?_, ?_, two2, hA.swap, ?_⟩, fun a ha => ?_⟩
    · have hdm := hA.dom_d
      exact {
        lay := hA.swap.lay hle
        idx := idx
        inv := inv
        rows := by
          have := hrows
          simp only [ld64, hkeep TYT (by omega)] at this ⊢; exact this
        cnt := by
          have := hcnt1
          simp only [ld64, hkeep (EV + 24) (by omega)] at this ⊢; exact this
        lim := by
          show ld64 C m2 (EV + 32) = _
          rw [ld64, ite_eq_left (hdm (EV + 32) (by decide) (by decide) (by decide)), two2.p4]
        n_lt := hnl
        room := hload
        ids := hids
        rkey := fun i i1 (i2 : i.toNat ≤ S.n) => by
          have := rowA_toNat hrf (i := i) (by omega)
          show m2 (rowA S.rb i) = S.key i
          rw [hkeep _ (by omega), rows1 _ (by omega) (by omega)]; exact h.rkey i i1 i2
        rfld := fun i i1 (i2 : i.toNat ≤ S.n) o ho => by
          obtain ⟨q1, q2⟩ := rowF_toNat hrf (i := i) (by omega) ho
          have q3 := align8_toNat (rowA S.rb i + o)
          show ld32 C m2 (rowA S.rb i + o) = some (S.fld o i)
          rw [ld32_congr (m := s.mem) (by omega) (by
            rw [hkeep _ (by omega), rows1 _ (by omega) (by omega)])]
          exact h.rfld i i1 i2 o ho }
    · show S.n < 2 ^ (S.bits + 1 - 1)
      have := Nat.two_pow_pos (S.bits - 1)
      rw [Nat.add_sub_cancel]; omega
    · funext o k
      have : OA.get S.key (home4 (S.bits + 1)) slots k = OA.get S.key (home4 S.bits) S.slots k := by
        apply Option.ext; intro x
        rw [OA.get_some_iff inv, OA.get_some_iff h.inv, hids, h.ids]
      show (match OA.get S.key (home4 (S.bits + 1)) slots k with
        | none => 0 | some i => S.fld o i) = _
      rw [this]; rfl
    · have o1 : ¬ (EVn ≤ a.toNat ∧ a.toNat < EVn + 72) := fun hc => ha (hA.inA a (.inl hc))
      have o2 : ¬ (S.b.toNat ≤ a.toNat ∧ a.toNat < S.b.toNat + 4 * 2 ^ cap) :=
        fun hc => ha (hA.inA a (.inr (.inr (.inl hc))))
      have o3 : ¬ (nb.toNat ≤ a.toNat ∧ a.toNat < nb.toNat + 4 * 2 ^ cap) :=
        fun hc => ha (hA.inA a (.inr (.inr (.inr hc))))
      simp only [EVn] at o1
      exact (hkeep a (by omega)).trans (hfr a (by omega) (by omega))

/-- **`memo_put`** changes the memo at one point, and no memory outside the table. -/
theorem memo_put_wp {C : Ctx} {A : W → Prop} {X : MlS → W → St σ → Prop}
    (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} {f : W → W → W}
    {k off v : W} (h : Memo C A s.mem f) (ho : Fld off) (hv : lo32 v = v)
    (hhint : HintOk s.ffi relName) :
    wp (l_memo_put C k off v) (fun w s' => w = v ∧ SameF s.ffi s'.ffi ∧
      Memo C A s'.mem (set2 f off k v) ∧ ∀ a, ¬ A a → s'.mem a = s.mem a) X s := by
  obtain ⟨S, nb, cap, h, hslack, htwo, hA, rfl⟩ := h
  have hown : ∀ a, Own S.b S.rb S.bits a → A a := fun a ha => hA.own htwo.le ha
  -- writes to the count, the rows and the live slots keep the two areas
  have htwo' : ∀ m', (∀ a, ¬ Own S.b S.rb S.bits a → m' a = s.mem a) →
      Two C m' EV S.b nb S.bits cap := fun m' hm => by
    have hrd := hA.rd; have hbd := hA.bd; have hnd := hA.nd; have hbr := hA.br; have hnr := hA.nr
    have hap := htwo.ap
    have hpc : 2 ^ S.bits ≤ 2 ^ cap := Nat.pow_le_pow_right (by decide) htwo.le
    have e0 : EV.toNat = 68719481344 := rfl
    simp only [Apart, EVn] at hrd hbd hnd hbr hnr hap
    refine htwo.frame (fun a a1 a2 a3 => hm a ?_) (fun a a1 a2 => hm a ?_) (fun a a1 a2 => hm a ?_) <;>
      (simp only [Own, EVn]; omega)
  have h0 := h.idx.bits_pos; have h28 := h.idx.bits_le
  have hsh : (BitVec.ofNat 64 (64 - S.bits)).toNat = 64 - S.bits := by
    rw [BitVec.toNat_ofNat]; omega
  refine wp_ev h.idx.base (wp_ev h.idx.sh (wp_ite (fun _ => ?_)
    (fun hn => absurd (by rw [hsh]; omega) hn)))
  rw [hsh, slot4_shift]
  refine wp_retS (wp_seqS ?_)
  refine wp_probeC h.inv k (fun j => [slot4 S.b j, tg k, k * GOLD, EV, k, off, v])
    (fun s' => s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_ ⟨rfl, rfl⟩
  rintro i o ⟨m', c', f'⟩ ⟨hm, hf⟩ ho' hp
  obtain rfl : m' = s.mem := hm
  obtain rfl : f' = s.ffi := hf
  have hi : i < 2 ^ S.bits := h.idx.len ▸ (List.getElem?_eq_some_iff.mp ho').1
  refine ⟨1, rfl, fun h => absurd h (by decide), fun _ => wp_ev (h.idx.rd i o ho') (wp_popS ?_)⟩
  cases o with
  | none =>
    refine wp_seqS (wp_ite (fun _ => wp_pure ?_) fun hn => absurd rfl hn)
    -- the miss
    have hp := hp (fun _ e => nomatch e)
    have hnone : OA.get S.key (home4 S.bits) S.slots k = none := by rw [OA.get, hp]
    have h1w : (1 : W).toNat = 1 := rfl
    have h27 : (134217728 : W).toNat = 134217728 := rfl
    have hnl := h.n_lt
    have hin : (BitVec.ofNat 64 S.n + 1).toNat = S.n + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1w]; omega
    refine wp_ev h.cnt (wp_ite (fun _ => wp_throw (hX _)) fun hlt => ?_)
    have hn : S.n + 1 < 2 ^ 27 := by rw [BitVec.le_def, hin, h27] at hlt; omega
    obtain ⟨m1, m2, m3, m4, m5, e1, e2, e3, e4, e5, hR, hfr⟩ := h.insert ho hv hslack hn hp
    refine wp_ev h.rows (wp_upd e1 (wp_upd e2 (wp_upd e3 (wp_upd e4 (wp_upd e5 ?_)))))
    refine wp_ev hR.lim ?_
    have hval := val_ins h hR hn hnone
    have hb27 : 2 ^ (S.bits - 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    have hlim : (BitVec.ofNat 64 (2 ^ (S.bits - 1))).toNat = 2 ^ (S.bits - 1) := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hb27
    refine wp_ite (fun hle => ?_) fun hnle => ?_
    · have hfull : S.n + 1 = 2 ^ (S.bits - 1) := by
        have hle : BitVec.ofNat 64 (2 ^ (S.bits - 1)) ≤ BitVec.ofNat 64 S.n + 1 := hle
        rw [BitVec.le_def, hin, hlim] at hle; unfold Slack at hslack; omega
      have hgrow : ∀ c, wp (l_memo_grow_ret C v) (fun w s' => w = v ∧ SameF s.ffi s'.ffi ∧
          Memo C A s'.mem (S.ins k off v).val ∧ ∀ a, ¬ A a → s'.mem a = m5 a) X ⟨m5, c, s.ffi⟩ :=
        fun c => memo_grow_wp (s := ⟨m5, c, s.ffi⟩) hX hR hfull (htwo' _ hfr) hA hhint
      refine wp_popS (wp_call ((hgrow _).imp ?_ ?_))
      · rintro w s2 ⟨rfl, hf2, hM, hfr2⟩
        rw [hval] at hM
        exact wp_pure ⟨rfl, hf2, hM, fun a ha => (hfr2 a ha).trans (hfr a (fun h => ha (hown a h)))⟩
      · intro i w s2 hx; exact wp_throw hx
    · refine wp_pure ⟨rfl, SameF.refl _, ⟨_, nb, cap, hR, ?_, htwo' _ hfr, hA, hval⟩, fun a ha => hfr a (fun h => ha (hown a h))⟩
      have hnle : ¬ BitVec.ofNat 64 (2 ^ (S.bits - 1)) ≤ BitVec.ofNat 64 S.n + 1 := hnle
      rw [BitVec.le_def, hin, hlim] at hnle
      show S.n + 1 < 2 ^ (S.bits - 1); omega
  | some x =>
    obtain ⟨x1, x2⟩ := (h.ids x).mp ⟨i, ho'⟩
    have hnl := h.n_lt
    have hx : x.toNat < 2 ^ 27 := by omega
    have hx0 : x ≠ 0 := fun e => by rw [e] at x1; exact absurd x1 (by decide)
    refine wp_seqS (wp_ite (fun h0 => absurd h0 (enc_ne hx0)) fun _ => wp_pure ?_)
    refine wp_seqI (fun vs s' => ∃ y, vs = [y, slot4 S.b i, tg k, k * GOLD, EV, k, off, v] ∧
      s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ S.key x ≠ k) (wp_ite (fun hlt => ?_) (fun hge => ?_)) ?_
    · have hlt : enc S.key x ^^^ tg k < 134217728 := hlt
      have ht : tg (S.key x) = tg k := tag_lt hx hlt
      have hy : enc S.key x ^^^ tg k = x := by rw [enc, ht, tag_eq]; exact low_and_not hx
      have hr := rowA_toNat h.lay.rb_fits hx
      have hdr := h.lay.dom_r (rowA S.rb x) (by have := h.lay.rb_al; omega) (by omega) (by omega)
      refine wp_ev h.rows (wp_ev (a := S.key x) ?_ (wp_ite (fun hk => ?_) (fun hk => ?_)))
      · show ld64 C s.mem (S.rb + (enc S.key x ^^^ tg k) <<< (4 : Nat)) = _
        rw [hy, ld64, show S.rb + x <<< (4 : Nat) = rowA S.rb x from rfl, ite_eq_left hdr, h.rkey x x1 x2]
      · obtain ⟨m2, e1, hR, hfr⟩ := h.setF x1 x2 ho hv
        have hg : OA.get S.key (home4 S.bits) S.slots k = some x :=
          (OA.get_some_iff h.inv).mpr ⟨⟨i, ho'⟩, hk⟩
        refine wp_upd (m := m2) ?_ (wp_pure ⟨rfl, SameF.refl _, ⟨_, nb, cap, hR, hslack, htwo' _ hfr, hA, val_setF h hg⟩,
          fun a ha => hfr a (fun h => ha (hown a h))⟩)
        show st32 C s.mem (S.rb + (enc S.key x ^^^ tg k) <<< (4 : Nat) + off) v = _
        rw [hy]; exact e1
      · exact wp_pure ⟨_, rfl, rfl, rfl, hk⟩
    · refine wp_pure ⟨_, rfl, rfl, rfl, fun hk => hge ?_⟩
      show (enc S.key x ^^^ tg k).toNat < _
      rw [enc, hk, tag_eq, show x &&& ~~~tg k = x from low_and_not hx]; exact hx
    · rintro _ ⟨m', c2, f'⟩ ⟨y, rfl, hm, hf, hk⟩
      obtain rfl : m' = s.mem := hm
      obtain rfl : f' = s.ffi := hf
      obtain ⟨n1, n2⟩ := slot4_next h.idx hi
      refine wp_ev h.idx.lim (wp_ite (fun he => wp_ev h.idx.base (wp_pure ?_)) fun he => wp_pure ?_)
      · exact ⟨congrArg (fun z => [z, tg k, k * GOLD, EV, k, off, v]) (n1 he), ⟨rfl, rfl⟩, x, rfl, hk⟩
      · exact ⟨congrArg (fun z => [z, tg k, k * GOLD, EV, k, off, v]) (n2 he), ⟨rfl, rfl⟩, x, rfl, hk⟩

/-! ### The lookups, on the same function -/

/-- What `memo_row` finds, read off the function. -/
theorem memo_row_val {C : Ctx} {A : W → Prop} {s : St σ} {f : W → W → W} (h : Memo C A s.mem f)
    (k : W) : wp (l_memo_row C k) (fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧
      ((w = 0 ∧ ∀ o, f o k = 0) ∨
        (w ≠ 0 ∧ ∀ o, Fld o → ld32 C s.mem (w + o) = some (f o k)))) (fun _ _ _ => False) s := by
  obtain ⟨S, nb, cap, h, -, -, hA, rfl⟩ := h
  have hn := h.n_lt; have hrf := hA.rb_fits; have hrd := hA.rd; have hra := hA.rb_al
  have hm : MemoAt C s.mem S.b S.rb S.bits S.slots S.key :=
    ⟨h.idx, h.rows, fun j i hj => by
      have := (h.ids i).mp ⟨j, hj⟩
      exact ⟨ne_of_toNat (by have : (0 : W).toNat = 0 := rfl; omega), by omega⟩, fun j i hj => by
      obtain ⟨i1, i2⟩ := (h.ids i).mp ⟨j, hj⟩
      have q := rowA_toNat hrf (i := i) (by omega)
      show ld64 C s.mem (rowA S.rb i) = _
      rw [ld64, ite_eq_left (hA.dom_r _ (by omega) (by omega) (by omega)), h.rkey i i1 i2]⟩
  refine (memo_row_wp (k := k) hm h.inv).imp ?_ fun _ _ _ x => x
  rintro w s' ⟨h1, h2, hw⟩
  refine ⟨h1, h2, ?_⟩
  cases hg : OA.get S.key (home4 S.bits) S.slots k with
  | none => rw [hg] at hw; exact .inl ⟨hw, fun o => by simp only [MemoSt.val, hg]⟩
  | some i =>
    rw [hg] at hw; obtain rfl : w = rowA S.rb i := hw
    obtain ⟨⟨j, hj⟩, -⟩ := (OA.get_some_iff h.inv).mp hg
    obtain ⟨i1, i2⟩ := (h.ids i).mp ⟨j, hj⟩
    have q := rowA_toNat hrf (i := i) (by omega)
    refine .inr ⟨ne_of_toNat (by have : (0 : W).toNat = 0 := rfl; omega), fun o ho => ?_⟩
    rw [h.rfld i i1 i2 o ho]; simp only [MemoSt.val, hg]

/-- The answer of a lookup of field `o` at `k`, given the frame's own cell `(mn, mv)`. -/
def look (f : W → W → W) (mn mv o k : W) : W :=
  if mn = k &&& 4294967295 then mv else if mn = 0 then 0 else f o k

theorem ev_get_val {C : Ctx} {A : W → Prop} {s : St σ} {f : W → W → W} {k mn mv : W}
    (h : Memo C A s.mem f) (hmn : ld32 C s.mem ((k >>> (32 : Nat)) <<< (3 : Nat) + 24) = some mn)
    (hmv : ld32 C s.mem ((k >>> (32 : Nat)) <<< (3 : Nat) + 28) = some mv) :
    wp (l_ev_get C k) (fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ w = look f mn mv 8 k)
      (fun _ _ _ => False) s := by
  unfold look
  refine wp_ev hmn (wp_ite (fun h1 => wp_ev hmv (wp_pure ⟨rfl, rfl, (ite_eq_left h1).symm⟩)) fun h1 => ?_)
  refine wp_ite (fun h2 => wp_pure ⟨rfl, rfl, by rw [ite_eq_right h1, ite_eq_left h2]⟩) fun h2 => ?_
  rw [ite_eq_right h1, ite_eq_right h2]
  refine wp_retS (wp_call ((memo_row_val (s := s.dec) h k).imp ?_ fun _ _ _ h => h.elim))
  rintro w ⟨m', c', f'⟩ ⟨hm, hf, ⟨rfl, h0⟩ | ⟨hw, h0⟩⟩ <;> obtain rfl : m' = s.mem := hm <;>
    obtain rfl : f' = s.ffi := hf
  · exact wp_ite (fun _ => wp_pure ⟨rfl, rfl, (h0 8).symm⟩) fun h => absurd rfl h
  · exact wp_ite (fun h => absurd h hw) fun _ => wp_ev (h0 8 (.inl rfl)) (wp_pure ⟨rfl, rfl, rfl⟩)

theorem tyt_get_val {C : Ctx} {A : W → Prop} {s : St σ} {f : W → W → W} {k mn mv : W}
    (h : Memo C A s.mem f) (hmn : ld32 C s.mem ((k >>> (32 : Nat)) <<< (3 : Nat) + 24) = some mn)
    (hmv : ld32 C s.mem ((k >>> (32 : Nat)) <<< (3 : Nat) + 32) = some mv) :
    wp (l_tyt_get C k) (fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ w = look f mn mv 12 k)
      (fun _ _ _ => False) s := by
  unfold look
  refine wp_ev hmn (wp_ite (fun h1 => wp_ev hmv (wp_pure ⟨rfl, rfl, (ite_eq_left h1).symm⟩)) fun h1 => ?_)
  refine wp_ite (fun h2 => wp_pure ⟨rfl, rfl, by rw [ite_eq_right h1, ite_eq_left h2]⟩) fun h2 => ?_
  rw [ite_eq_right h1, ite_eq_right h2]
  refine wp_retS (wp_call ((memo_row_val (s := s.dec) h k).imp ?_ fun _ _ _ h => h.elim))
  rintro w ⟨m', c', f'⟩ ⟨hm, hf, ⟨rfl, h0⟩ | ⟨hw, h0⟩⟩ <;> obtain rfl : m' = s.mem := hm <;>
    obtain rfl : f' = s.ffi := hf
  · exact wp_ite (fun _ => wp_pure ⟨rfl, rfl, (h0 12).symm⟩) fun h => absurd rfl h
  · exact wp_ite (fun h => absurd h hw) fun _ => wp_ev (h0 12 (.inr rfl)) (wp_pure ⟨rfl, rfl, rfl⟩)

end ConPanqueque.Lift.Memo
