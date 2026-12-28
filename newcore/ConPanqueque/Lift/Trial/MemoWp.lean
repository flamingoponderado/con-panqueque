import ConPanqueque.Lift.WpProbe
import ConPanqueque.Lift.MemFrame
import ConPanqueque.Lift.Trial.MemoLift
import ConPanqueque.Lift.Trial.TabGet

/-!
# Trial: the 4-byte-slot index (`memo_row`, `ev_get`) through the `wp` calculus

A slot is 0 or `tag | row number`; the tag is a function of the row's key, and the row is read only
where the tags agree (`docs/LAYOUT-CHANGES.md`, M6, in nm-pancake).
-/

namespace ConPanqueque.Lift.Memo
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Model
open ConPanqueque.Lift.Trial (GOLD)

variable {σ : Type}

/-! ### Tags -/

/-- The five tag bits, 27 to 31. -/
def M : W := 4160749568

theorem M_bit (n : Nat) : M.getLsbD n = (decide (27 ≤ n) && decide (n < 32)) := by
  have h : M = BitVec.ofNat 64 (2 ^ 27 * (2 ^ 5 - 1)) := rfl
  rw [h, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
  by_cases h1 : 27 ≤ n <;> by_cases h2 : n < 32 <;> simp [h1, h2] <;> omega

theorem low_bit {y : W} (h : y.toNat < 2 ^ 27) {n : Nat} (hn : 27 ≤ n) : y.getLsbD n = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hn))

/-- Tags that agree leave the row number. -/
theorem tag_eq {t i : W} : (t ||| i) ^^^ t = i &&& ~~~t := by
  apply BitVec.eq_of_getLsbD_eq; intro n hn
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hn]
  cases t.getLsbD n <;> cases i.getLsbD n <;> rfl

theorem low_and_not {t i : W} (hi : i.toNat < 2 ^ 27) : i &&& ~~~(t &&& M) = i := by
  apply BitVec.eq_of_getLsbD_eq; intro n hn
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hn, M_bit]
  by_cases h : 27 ≤ n
  · rw [low_bit hi h]; rfl
  · simp [h]

/-- A small difference means equal tags. -/
theorem tag_lt {t u i : W} (hi : i.toNat < 2 ^ 27)
    (h : (((t &&& M) ||| i) ^^^ (u &&& M)).toNat < 2 ^ 27) : t &&& M = u &&& M := by
  apply BitVec.eq_of_getLsbD_eq; intro n hn
  by_cases hn27 : 27 ≤ n
  · have h1 := low_bit h hn27
    have h2 := low_bit hi hn27
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or, h2, Bool.or_false] at h1
    revert h1; cases (t &&& M).getLsbD n <;> cases (u &&& M).getLsbD n <;> simp
  · simp [BitVec.getLsbD_and, M_bit, hn27]

/-! ### The index in memory -/

def EV : W := 68719481344
def TYT : W := 68719481408

/-- The tag of a key, and the word of a slot that holds row `i` of key `k`. -/
def tg (k : W) : W := (k * GOLD) >>> (8 : Nat) &&& M
def enc (key : W → W) (i : W) : W := tg (key i) ||| i
/-- The word of a slot. -/
def cell {ι : Type} (e : ι → W) : Option ι → W
  | none => 0
  | some x => e x

def slot4 (b : W) (j : Nat) : W := b + BitVec.ofNat 64 (4 * j)
def home4 (bits : Nat) (k : W) : Nat := ((k * GOLD) >>> (64 - bits)).toNat

/-- The memory holds the index `slots`, with descriptor `d` and 4-byte slots at `b`. -/
structure IdxAt {ι : Type} (C : Ctx) (m : W → W) (d b : W) (bits : Nat) (e : ι → W)
    (slots : List (Option ι)) : Prop where
  bits_pos : 0 < bits
  bits_le : bits ≤ 28
  len : slots.length = 2 ^ bits
  fits : b.toNat + 4 * 2 ^ bits < 2 ^ 64
  al : b.toNat % 8 = 0
  base : ld64 C m d = some b
  sh : ld64 C m (d + 8) = some (BitVec.ofNat 64 (64 - bits))
  lim : ld64 C m (d + 16) = some (slot4 b (2 ^ bits))
  rd : ∀ (j : Nat) o, slots[j]? = some o → ld32 C m (slot4 b j) = some (cell e o)
  ne : ∀ (j : Nat) x, slots[j]? = some (some x) → e x ≠ 0
  dom : ∀ j, j < 2 ^ bits → C.dom (align8 (slot4 b j)) = true
  sep : ∀ j, j < 2 ^ bits → align8 (slot4 b j) ≠ d ∧ align8 (slot4 b j) ≠ d + 8 ∧
    align8 (slot4 b j) ≠ d + 16

/-- The memo index and, for the rows it names, their keys. -/
structure MemoAt (C : Ctx) (m : W → W) (b rb : W) (bits : Nat) (slots : List (Option W))
    (key : W → W) : Prop where
  idx : IdxAt C m EV b bits (enc key) slots
  rows : ld64 C m TYT = some rb
  ids : ∀ (j : Nat) i, slots[j]? = some (some i) → i ≠ 0 ∧ i.toNat < 2 ^ 27
  rkey : ∀ (j : Nat) i, slots[j]? = some (some i) → ld64 C m (rb + i <<< (4 : Nat)) = some (key i)

theorem enc_ne {key : W → W} {i : W} (h : i ≠ 0) : enc key i ≠ 0 := by
  intro h0; apply h
  apply BitVec.eq_of_getLsbD_eq; intro n hn
  have := congrArg (BitVec.getLsbD · n) h0
  simp only [enc, BitVec.getLsbD_or] at this
  have hz : (0 : W).getLsbD n = false := BitVec.getLsbD_zero
  rw [hz] at this ⊢; exact (Bool.or_eq_false_iff.mp this).2

theorem slot4_succ (b : W) (j : Nat) : slot4 b j + 4 = slot4 b (j + 1) := by
  have h4 : (4 : W).toNat = 4 := rfl
  apply BitVec.eq_of_toNat_eq
  simp only [slot4, BitVec.toNat_add, BitVec.toNat_ofNat, h4]; omega

theorem slot4_inj {b : W} {i j n : Nat} (hf : b.toNat + 4 * n < 2 ^ 64) (hi : i ≤ n) (hj : j ≤ n)
    (h : slot4 b i = slot4 b j) : i = j := by
  have h1 := congrArg BitVec.toNat h
  simp only [slot4, BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega

theorem slot4_shift (b x : W) : b + x <<< (2 : Nat) = slot4 b x.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [slot4, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-- The step to the next slot, as the text computes it. -/
theorem slot4_next {ι : Type} {C : Ctx} {m : W → W} {d b : W} {bits : Nat} {e : ι → W}
    {slots : List (Option ι)} (h : IdxAt C m d b bits e slots) {i : Nat} (hi : i < 2 ^ bits) :
    (slot4 b i + 4 = slot4 b (2 ^ bits) → b = slot4 b (if i + 1 = slots.length then 0 else i + 1)) ∧
    (slot4 b i + 4 ≠ slot4 b (2 ^ bits) →
      slot4 b i + 4 = slot4 b (if i + 1 = slots.length then 0 else i + 1)) := by
  rw [slot4_succ, h.len]
  refine ⟨fun he => ?_, fun he => ?_⟩
  · rw [ite_eq_left (slot4_inj h.fits (by omega) (Nat.le_refl _) he)]; simp [slot4]
  · rw [ite_eq_right (fun e => he (by rw [e]))]

/-- One slot written: the index now holds `x` there; what else changed is one word. -/
theorem IdxAt.set {ι : Type} {C : Ctx} {m : W → W} {d b : W} {bits : Nat} {e : ι → W}
    {slots : List (Option ι)} (h : IdxAt C m d b bits e slots) {j : Nat} (hj : j < 2 ^ bits)
    (x : ι) (hx : e x ≠ 0) (hlo : lo32 (e x) = e x) :
    ∃ m', st32 C m (slot4 b j) (e x) = some m' ∧ IdxAt C m' d b bits e (slots.set j (some x)) ∧
      (∀ a, a.toNat % 4 = 0 → a ≠ slot4 b j → ld32 C m' a = ld32 C m a) ∧
      (∀ a, a ≠ align8 (slot4 b j) → m' a = m a) := by
  have al4 : ∀ i, i ≤ 2 ^ bits → (slot4 b i).toNat % 4 = 0 := fun i hi => by
    have := h.fits; have := h.al
    simp only [slot4, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨m', hm, hself, h32, h64⟩ := st32_frame (C := C) (m := m) (e x) (al4 j (by omega)) (h.dom j hj)
  obtain ⟨s0, s1, s2⟩ := h.sep j hj
  have keep : ∀ a, a ≠ align8 (slot4 b j) → ld64 C m' a = ld64 C m a := fun a ha => by
    simp only [ld64, h64 a ha]
  have hjl : j < slots.length := h.len ▸ hj
  refine ⟨m', hm, { h with
    len := by rw [List.length_set]; exact h.len
    base := (keep _ s0.symm).trans h.base
    sh := (keep _ s1.symm).trans h.sh
    lim := (keep _ s2.symm).trans h.lim
    rd := fun i o ho => ?_
    ne := fun i y hy => ?_ }, h32, h64⟩
  · by_cases hij : j = i
    · subst hij
      rw [OA.get_set_self hjl] at ho; obtain rfl := Option.some.inj ho
      rw [hself, hlo]; rfl
    · rw [OA.get_set_ne hij] at ho
      have hi : i < 2 ^ bits := h.len ▸ (List.getElem?_eq_some_iff.mp ho).1
      rw [h32 _ (al4 i (by omega)) (fun e => hij (slot4_inj h.fits (by omega) (by omega) e).symm)]
      exact h.rd i o ho
  · by_cases hij : j = i
    · subst hij
      rw [OA.get_set_self hjl] at hy
      obtain rfl := Option.some.inj (Option.some.inj hy); exact hx
    · rw [OA.get_set_ne hij] at hy; exact h.ne i y hy

/-- **`rtab_enter`**: a key the index does not have is entered; one word of memory changes. -/
theorem rtab_enter_wp {ι κ : Type} [DecidableEq κ] {C : Ctx} {s : St σ} {d b hh : W} {bits : Nat}
    {e : ι → W} {key : ι → κ} {home : κ → Nat} {slots : List (Option ι)}
    (h : IdxAt C s.mem d b bits e slots) (hI : OA.Inv key home slots) (x : ι)
    (hhome : home (key x) = (hh >>> (64 - bits)).toNat)
    (hnew : ∀ (j : Nat) y, slots[j]? = some (some y) → key y ≠ key x)
    (hx : e x ≠ 0) (hlo : lo32 (e x) = e x) :
    wp (l_rtab_enter C d hh (e x)) (fun w s' => w = 0 ∧ s'.ffi = s.ffi ∧
      IdxAt C s'.mem d b bits e (OA.put key home slots x) ∧
      ∃ j, j < 2 ^ bits ∧
        (∀ a, a.toNat % 4 = 0 → a ≠ slot4 b j → ld32 C s'.mem a = ld32 C s.mem a) ∧
        (∀ a, a ≠ align8 (slot4 b j) → s'.mem a = s.mem a)) (fun _ _ _ => False) s := by
  have h0 := h.bits_pos; have h28 := h.bits_le
  have hsh : (BitVec.ofNat 64 (64 - bits)).toNat = 64 - bits := by
    rw [BitVec.toNat_ofNat]; omega
  refine wp_ev h.base (wp_ev h.sh (wp_ite (fun _ => ?_) (fun hn => absurd (by rw [hsh]; omega) hn)))
  rw [hsh, slot4_shift, ← hhome]
  refine wp_retS (wp_seqS ?_)
  refine wp_probeC hI (key x) (fun j => [slot4 b j, d, hh, e x])
    (fun s' => s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_ ⟨rfl, rfl⟩
  rintro i o ⟨m', c', f'⟩ ⟨hm, hf⟩ ho hp
  obtain rfl : m' = s.mem := hm
  obtain rfl : f' = s.ffi := hf
  have hi : i < 2 ^ bits := h.len ▸ (List.getElem?_eq_some_iff.mp ho).1
  refine ⟨_, h.rd i o ho, fun hz => ?_, fun hn => ?_⟩
  · cases o with
    | some y => exact absurd hz (h.ne i y ho)
    | none =>
      obtain ⟨m2, hm2, hidx, h32, h64⟩ := h.set hi x hx hlo
      have hput : OA.put key home slots x = slots.set i (some x) := by
        rw [OA.put, hp (fun _ e => nomatch e)]
      exact wp_upd hm2 (wp_pure ⟨rfl, rfl, by rw [hput]; exact hidx, i, hi, h32, h64⟩)
  · cases o with
    | none => exact absurd rfl hn
    | some y =>
      obtain ⟨n1, n2⟩ := slot4_next h hi
      refine wp_ev h.lim (wp_ite (fun he => wp_ev h.base (wp_pure ?_)) fun he => wp_pure ?_)
      · exact ⟨congrArg (fun z => [z, d, hh, e x]) (n1 he), ⟨rfl, rfl⟩, y, rfl, hnew i y ho⟩
      · exact ⟨congrArg (fun z => [z, d, hh, e x]) (n2 he), ⟨rfl, rfl⟩, y, rfl, hnew i y ho⟩

/-- **`memo_row`**: the address of the key's row, 0 if the index has none; memory unchanged. -/
theorem memo_row_wp {C : Ctx} {s : St σ} {k b rb : W} {bits : Nat} {slots : List (Option W)}
    {key : W → W} (h : MemoAt C s.mem b rb bits slots key)
    (hI : OA.Inv key (home4 bits) slots) :
    wp (l_memo_row C k) (fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧
      w = match OA.get key (home4 bits) slots k with
        | none => 0
        | some i => rb + i <<< (4 : Nat)) (fun _ _ _ => False) s := by
  have h0 := h.idx.bits_pos; have h28 := h.idx.bits_le
  have hsh : (BitVec.ofNat 64 (64 - bits)).toNat = 64 - bits := by
    rw [BitVec.toNat_ofNat]; omega
  refine wp_ev h.idx.base (wp_ev h.idx.sh (wp_ite (fun _ => ?_) (fun hn => absurd (by rw [hsh]; omega) hn)))
  rw [hsh, slot4_shift]
  refine wp_retS (wp_seqS ?_)
  refine wp_probe hI k (fun j => [slot4 b j, tg k, k * GOLD, EV, 68719476736, k])
    (fun s' => s'.mem = s.mem ∧ s'.ffi = s.ffi) (fun _ h => h) ?_ ⟨rfl, rfl⟩
  rintro i o ⟨m', c', f'⟩ ⟨hm, hf⟩ ho hg
  obtain rfl : m' = s.mem := hm
  obtain rfl : f' = s.ffi := hf
  have hi : i < 2 ^ bits := h.idx.len ▸ (List.getElem?_eq_some_iff.mp ho).1
  refine wp_ev (h.idx.rd i o ho) ?_
  cases o with
  | none => exact wp_ite (fun _ => wp_pure ⟨rfl, rfl, by rw [hg (fun _ h => nomatch h)]⟩) fun hn => absurd rfl hn
  | some x =>
    obtain ⟨hx0, hx⟩ := h.ids i x ho
    refine wp_ite (fun h0 => absurd h0 (enc_ne hx0)) fun _ => wp_popS ?_
    refine wp_seqI (fun vs s' => ∃ y, vs = [y, slot4 b i, tg k, k * GOLD, EV, 68719476736, k] ∧
      s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ key x ≠ k) (wp_ite (fun hlt => ?_) (fun hge => ?_)) ?_
    · have ht : tg (key x) = tg k := tag_lt hx hlt
      have hy : enc key x ^^^ tg k = x := by
        rw [enc, ht, tag_eq]; exact low_and_not hx
      refine wp_ev h.rows (wp_ev (a := key x) ?_ (wp_ite (fun hk => ?_) (fun hk => ?_)))
      · show ld64 C s.mem (rb + (enc key x ^^^ tg k) <<< (4 : Nat)) = _
        rw [hy]; exact h.rkey i x ho
      · refine wp_pure ⟨rfl, rfl, ?_⟩
        rw [hg (fun y e => Option.some.inj e ▸ hk)]
        exact congrArg (fun z : W => rb + z <<< (4 : Nat)) hy
      · exact wp_pure ⟨_, rfl, rfl, rfl, hk⟩
    · refine wp_pure ⟨_, rfl, rfl, rfl, fun hk => hge ?_⟩
      show (enc key x ^^^ tg k).toNat < _
      rw [enc, hk, tag_eq, show x &&& ~~~tg k = x from low_and_not hx]; exact hx
    · rintro _ ⟨m', c2, f'⟩ ⟨y, rfl, hm, hf, hk⟩
      obtain rfl : m' = s.mem := hm
      obtain rfl : f' = s.ffi := hf
      refine wp_ev h.idx.lim (wp_ite (fun he => wp_ev h.idx.base (wp_pure ?_)) fun he => wp_pure ?_)
      all_goals refine ⟨?_, ⟨rfl, rfl⟩, x, rfl, hk⟩
      · have : i + 1 = slots.length := h.idx.len ▸ slot4_inj h.idx.fits (by omega) (Nat.le_refl _)
          ((slot4_succ b i).symm.trans he)
        rw [ite_eq_left this, show slot4 b 0 = b from by simp [slot4]]; rfl
      · have : i + 1 ≠ slots.length := fun e => he ((slot4_succ b i).trans (by rw [e, h.idx.len]))
        rw [ite_eq_right this, ← slot4_succ]; rfl

end ConPanqueque.Lift.Memo
