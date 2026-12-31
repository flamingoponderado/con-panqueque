import ConPanqueque.Lift.Trial.MemoWp
import ConPanqueque.Lift.Calls

/-!
# Trial: `rtab_double`, the growth of a table with 4-byte slots

Two areas of the same capacity take turns: the live one holds the slots, the other is all zero.
Doubling makes the zero one live (so the new index is empty) and clears the old one.
-/

namespace ConPanqueque.Lift.Memo
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Model

variable {σ : Type}

def Apart (a n b m : Nat) : Prop := a + n ≤ b ∨ b + m ≤ a

theorem align8_toNat (a : W) : (align8 a).toNat = a.toNat / 8 * 8 := by
  have := a.isLt; simp only [align8, BitVec.toNat_ofNat]; omega

theorem ne_of_toNat {a b : W} (h : a.toNat ≠ b.toNat) : a ≠ b := fun e => h (congrArg _ e)

theorem slot4_toNat {b : W} {j n : Nat} (hf : b.toNat + 4 * n < 2 ^ 64) (hj : j ≤ n) :
    (slot4 b j).toNat = b.toNat + 4 * j := by
  simp only [slot4, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem addK (d : W) (k : Nat) (h : d.toNat + k < 2 ^ 64) :
    (d + BitVec.ofNat 64 k).toNat = d.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- An area of `2 ^ cap` slots. -/
structure Buf (C : Ctx) (b : W) (cap : Nat) : Prop where
  al : b.toNat % 8 = 0
  fits : b.toNat + 4 * 2 ^ cap < 2 ^ 64
  dom : ∀ a : W, a.toNat % 8 = 0 → b.toNat ≤ a.toNat → a.toNat < b.toNat + 4 * 2 ^ cap →
    C.dom a = true

/-- Zero from slot `lo` to the end of the area. -/
def ZeroFrom (m : W → W) (b : W) (lo cap : Nat) : Prop :=
  ∀ a : W, a.toNat % 8 = 0 → b.toNat + 4 * lo ≤ a.toNat → a.toNat < b.toNat + 4 * 2 ^ cap → m a = 0

structure Two (C : Ctx) (m : W → W) (d b nb : W) (bits cap : Nat) : Prop where
  lo : 16 ≤ bits
  le : bits ≤ cap
  cap_le : cap ≤ 28
  b1 : Buf C b cap
  b2 : Buf C nb cap
  ap : Apart b.toNat (4 * 2 ^ cap) nb.toNat (4 * 2 ^ cap)
  db : Apart b.toNat (4 * 2 ^ cap) d.toNat 64
  dn : Apart nb.toNat (4 * 2 ^ cap) d.toNat 64
  d_al : d.toNat % 8 = 0
  d_fits : d.toNat + 64 < 2 ^ 64
  d_dom : ∀ a : W, a.toNat % 8 = 0 → d.toNat ≤ a.toNat → a.toNat < d.toNat + 64 → C.dom a = true
  p0 : m d = b
  p1 : m (d + 8) = BitVec.ofNat 64 (64 - bits)
  p2 : m (d + 16) = slot4 b (2 ^ bits)
  p4 : m (d + 32) = BitVec.ofNat 64 (2 ^ (bits - 1))
  p5 : m (d + 40) = nb
  p6 : m (d + 48) = 16 ||| BitVec.ofNat 64 cap <<< (8 : Nat)
  p7 : m (d + 56) = BitVec.ofNat 64 bits
  z1 : ZeroFrom m b (2 ^ bits) cap
  z2 : ZeroFrom m nb 0 cap

theorem Two.p6' {C : Ctx} {m : W → W} {d b nb : W} {bits cap : Nat} (h : Two C m d b nb bits cap) :
    m (d + 48) >>> (8 : Nat) = BitVec.ofNat 64 cap := by
  have k : ∀ c, c < 29 → ((16 : W) ||| BitVec.ofNat 64 c <<< (8 : Nat)) >>> (8 : Nat) =
      BitVec.ofNat 64 c := by decide
  rw [h.p6]; exact k cap (Nat.lt_succ_of_le h.cap_le)

/-- A table whose live area is zero is empty. -/
theorem Two.empty {ι : Type} {C : Ctx} {m : W → W} {d b nb : W} {bits cap : Nat}
    (h : Two C m d b nb bits cap) (hz : ZeroFrom m b 0 cap) (e : ι → W) :
    IdxAt C m d b bits e (List.replicate (2 ^ bits) none) := by
  have hc := h.le; have h4 := h.lo; have h28 := h.cap_le
  have hp : 2 ^ bits ≤ 2 ^ cap := Nat.pow_le_pow_right (by decide) hc
  have hf := h.b1.fits; have hal := h.b1.al
  have hdb := h.db; have hdf := h.d_fits; have hda := h.d_al
  simp only [Apart] at hdb
  have d8 : (d + 8).toNat = d.toNat + 8 := addK d 8 (by omega)
  have d16 : (d + 16).toNat = d.toNat + 16 := addK d 16 (by omega)
  have hsl : ∀ j, j < 2 ^ bits → (slot4 b j).toNat = b.toNat + 4 * j := fun j hj =>
    slot4_toNat hf (by omega)
  refine ⟨by omega, by omega, List.length_replicate, by omega, hal, ?_, ?_, ?_, fun j o ho => ?_,
    fun j x hx => absurd hx OA.replicate_get, fun j hj => ?_, fun j hj => ⟨?_, ?_, ?_⟩⟩
  · rw [ld64, ite_eq_left (h.d_dom d (by omega) (by omega) (by omega)), h.p0]
  · rw [ld64, ite_eq_left (h.d_dom _ (by omega) (by omega) (by omega)), h.p1]
  · rw [ld64, ite_eq_left (h.d_dom _ (by omega) (by omega) (by omega)), h.p2]
  · have hj : j < 2 ^ bits := by
      have := (List.getElem?_eq_some_iff.mp ho).1; rwa [List.length_replicate] at this
    obtain rfl : o = none := (List.mem_replicate.mp (List.mem_of_getElem? ho)).2
    have q := hsl j hj; have q2 := align8_toNat (slot4 b j)
    rw [ld32_eq C _ (by omega), ite_eq_left (h.b1.dom _ (by omega) (by omega) (by omega)),
      hz _ (by omega) (by omega) (by omega)]
    split <;> rfl
  · have q := hsl j hj; have q2 := align8_toNat (slot4 b j)
    exact h.b1.dom _ (by omega) (by omega) (by omega)
  all_goals
    have q := hsl j hj; have q2 := align8_toNat (slot4 b j)
    exact ne_of_toNat (by omega)

/-- Eight stores of zero. -/
theorem wp_clear8 {C : Ctx} {p : W} {k : PM σ SR} {Q : SR → St σ → Prop}
    {X : MlS → W → St σ → Prop} {s : St σ} (hp : p.toNat % 8 = 0) (hf : p.toNat + 64 < 2 ^ 64)
    (hd : ∀ a : W, a.toNat % 8 = 0 → p.toNat ≤ a.toNat → a.toNat < p.toNat + 64 → C.dom a = true)
    (h : ∀ m', (∀ a : W, a.toNat % 8 = 0 → p.toNat ≤ a.toNat → a.toNat < p.toNat + 64 → m' a = 0) →
      (∀ a : W, a.toNat < p.toNat ∨ p.toNat + 64 ≤ a.toNat → m' a = s.mem a) →
      wp k Q X { s with mem := m' }) :
    wp (PM.upd (fun m => st64 C m p 0) (PM.upd (fun m => st64 C m (p + 8) 0)
      (PM.upd (fun m => st64 C m (p + 16) 0) (PM.upd (fun m => st64 C m (p + 24) 0)
      (PM.upd (fun m => st64 C m (p + 32) 0) (PM.upd (fun m => st64 C m (p + 40) 0)
      (PM.upd (fun m => st64 C m (p + 48) 0) (PM.upd (fun m => st64 C m (p + 56) 0) k)))))))) Q X s := by
  have e1 : (p + 8).toNat = p.toNat + 8 := addK p 8 (by omega)
  have e2 : (p + 16).toNat = p.toNat + 16 := addK p 16 (by omega)
  have e3 : (p + 24).toNat = p.toNat + 24 := addK p 24 (by omega)
  have e4 : (p + 32).toNat = p.toNat + 32 := addK p 32 (by omega)
  have e5 : (p + 40).toNat = p.toNat + 40 := addK p 40 (by omega)
  have e6 : (p + 48).toNat = p.toNat + 48 := addK p 48 (by omega)
  have e7 : (p + 56).toNat = p.toNat + 56 := addK p 56 (by omega)
  iterate 8 refine wp_st64 (hd _ (by omega) (by omega) (by omega)) ?_
  refine h (upd1 (upd1 (upd1 (upd1 (upd1 (upd1 (upd1 (upd1 s.mem p 0) (p + 8) 0) (p + 16) 0)
    (p + 24) 0) (p + 32) 0) (p + 40) 0) (p + 48) 0) (p + 56) 0) (fun a a1 a2 a3 => ?_) (fun a ha => ?_)
  · have hc : a = p ∨ a = p + 8 ∨ a = p + 16 ∨ a = p + 24 ∨ a = p + 32 ∨ a = p + 40 ∨
        a = p + 48 ∨ a = p + 56 := by
      simp only [← BitVec.toNat_inj, e1, e2, e3, e4, e5, e6, e7]; omega
    unfold upd1
    rcases hc with h | h | h | h | h | h | h | h <;> simp only [h, ite_true, ite_self]
  · iterate 8 rw [upd1_ne _ _ (ne_of_toNat (by omega))]

theorem b2w {p : Prop} [Decidable p] : (if p then (1 : W) else 0) = 0 ↔ ¬ p := by
  by_cases h : p <;> simp [h]

def relName : MlS := nm [114, 101, 108, 101, 97, 115, 101]

/-- How a table grows: by a factor of two, or of four while it is small. -/
theorem wp_growBits {c : W} {bits : Nat} {d : W} {k : List W → PM σ SR} {Q : SR → St σ → Prop} {X : MlS → W → St σ → Prop} {s : St σ}
    (h : ∀ B, bits < B → B ≤ bits + 2 → wp (k [BitVec.ofNat 64 B, d]) Q X s) :
    wp ((if BitVec.ofNat 64 bits < c then PM.pure (SR.norm [BitVec.ofNat 64 bits + 2, d]) else PM.pure (SR.norm [BitVec.ofNat 64 bits + 1, d])).seqS k) Q X s := by
  have e : ∀ j : Nat, BitVec.ofNat 64 bits + BitVec.ofNat 64 j = BitVec.ofNat 64 (bits + j) := fun j => (BitVec.ofNat_add ..).symm
  refine wp_seqS (wp_ite (fun _ => wp_pure ?_) fun _ => wp_pure ?_)
  · exact e 2 ▸ h (bits + 2) (by omega) (by omega)
  · exact e 1 ▸ h (bits + 1) (by omega) (by omega)

/-- The table's descriptor goes to the runtime: a hint without any effect. -/
theorem wp_hugeD {C : Ctx} {name : MlS} {d : W} {c : Prop} [Decidable c] {k : List W → PM σ SR} {vs : List W} {Q : SR → St σ → Prop} {X : MlS → W → St σ → Prop} {s : St σ} (hf : HintOk s.ffi name)
    (h1 : d.toNat % 8 = 0) (h2 : d.toNat + 64 < 2 ^ 64) (h3 : ∀ a : W, a.toNat % 8 = 0 → d.toNat ≤ a.toNat → a.toNat < d.toNat + 64 → C.dom a = true)
    (h : ∀ f', SameF s.ffi f' → wp (k vs) Q X { s with ffi := f' }) :
    wp ((if c then PM.ffi C hugeName d 64 0 0 (PM.pure (SR.norm vs)) else PM.pure (SR.norm vs)).seqS k) Q X s := by
  refine wp_seqS (wp_ite (fun _ => ?_) fun _ => wp_pure (h _ (SameF.refl _)))
  refine wp_call_keep hf.2 ⟨h2, fun x x1 x2 => ?_⟩ (MapB.zero C 0) fun f' hf' => wp_pure (h f' hf')
  have := align8_toNat x
  have e : (64 : W).toNat = 64 := rfl
  exact h3 _ (by omega) (by omega) (by omega)

/-- **`rtab_double`**. -/
theorem rtab_double_wp {C : Ctx} {X : MlS → W → St σ → Prop}
    (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} {d b nb : W} {bits cap : Nat}
    (h : Two C s.mem d b nb bits cap) (hf : HintOk s.ffi relName) :
    wp (l_rtab_double C d) (fun _ s' => SameF s.ffi s'.ffi ∧ (∃ B, bits < B ∧ Two C s'.mem d nb b B cap) ∧
      ZeroFrom s'.mem nb 0 cap ∧ s'.mem (d + 24) = s.mem (d + 24) ∧
      ∀ a : W, (a.toNat < d.toNat ∨ d.toNat + 64 ≤ a.toNat) →
        (a.toNat < b.toNat ∨ b.toNat + 4 * 2 ^ cap ≤ a.toNat) → s'.mem a = s.mem a) X s := by
  have h4 := h.lo; have hc := h.le; have h28 := h.cap_le
  have hda := h.d_al; have hdf := h.d_fits
  have hbf := h.b1.fits; have hba := h.b1.al; have hnf := h.b2.fits
  have hap := h.ap; have hdb := h.db; have hdn := h.dn
  simp only [Apart] at hap hdb hdn
  have d8 : (d + 8).toNat = d.toNat + 8 := addK d 8 (by omega)
  have d16 : (d + 16).toNat = d.toNat + 16 := addK d 16 (by omega)
  have d24 : (d + 24).toNat = d.toNat + 24 := addK d 24 (by omega)
  have d32 : (d + 32).toNat = d.toNat + 32 := addK d 32 (by omega)
  have d40 : (d + 40).toNat = d.toNat + 40 := addK d 40 (by omega)
  have d48 : (d + 48).toNat = d.toNat + 48 := addK d 48 (by omega)
  have d56 : (d + 56).toNat = d.toNat + 56 := addK d 56 (by omega)
  have rd : ∀ (m : W → W) (a : W), a.toNat % 8 = 0 → d.toNat ≤ a.toNat → a.toNat < d.toNat + 64 →
      ld64 C m a = some (m a) := fun m a h1 h2 h3 => by rw [ld64, ite_eq_left (h.d_dom a h1 h2 h3)]
  have h1w : (1 : W).toNat = 1 := rfl
  have h2w : (2 : W).toNat = 2 := rfl
  show wp (s_rtab_double C d).1 _ _ _
  dsimp only [s_rtab_double]
  refine wp_ev (rd _ (d + 56) (by omega) (by omega) (by omega)) ?_
  refine wp_retS ?_
  rw [h.p7]
  refine wp_growBits fun B hB1 hB2 => ?_
  have hbits : (BitVec.ofNat 64 B).toNat = B := by rw [BitVec.toNat_ofNat]; omega
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  refine wp_ev (rd _ (d + 48) (by omega) (by omega) (by omega)) ?_
  rw [h.p6]
  rw [show ((16 : W) ||| BitVec.ofNat 64 cap <<< (8 : Nat)) >>> (8 : Nat) = BitVec.ofNat 64 cap by rw [← h.p6]; exact h.p6']
  refine wp_ite (fun _ => wp_throw (hX _)) fun hle => ?_
  have hlt : B ≤ cap := by
    have := hle
    rw [BitVec.lt_def, hbits, BitVec.toNat_ofNat] at this; omega
  have hp1 : 2 * 2 ^ bits ≤ 2 ^ B := by rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) hB1
  have hpc : 2 ^ B ≤ 2 ^ cap := Nat.pow_le_pow_right (by decide) hlt
  refine wp_ev (rd _ _ (by omega) (by omega) (by omega)) (wp_ev (rd _ _ (by omega) (by omega) (by omega))
    (wp_ev (rd _ _ (by omega) (by omega) (by omega)) ?_))
  rw [h.p0, h.p2, h.p5]
  have D := fun a h1 h2 h3 => h.d_dom a h1 h2 h3
  refine wp_st64 (D d (by omega) (by omega) (by omega)) ?_
  refine wp_st64 (D (d + 40) (by omega) (by omega) (by omega)) ?_
  refine wp_st64 (D (d + 8) (by omega) (by omega) (by omega)) ?_
  refine wp_ite (fun _ => ?_) fun hn => absurd (by
    rw [BitVec.toNat_add, hbits, h2w]; omega) hn
  refine wp_st64 (D (d + 16) (by omega) (by omega) (by omega)) ?_
  have hb1 : (BitVec.ofNat 64 B - 1).toNat = B - 1 := by
    rw [BitVec.toNat_sub, hbits, h1w]; omega
  refine wp_ite (fun _ => ?_) fun hn => absurd (by rw [hb1]; omega) hn
  refine wp_st64 (D (d + 32) (by omega) (by omega) (by omega)) ?_
  refine wp_st64 (D (d + 56) (by omega) (by omega) (by omega)) ?_
  -- the descriptor is written; what it says now
  have hb3 : (BitVec.ofNat 64 B + 2).toNat = B + 2 := by
    rw [BitVec.toNat_add, hbits, h2w]; omega
  rw [hb3, hb1]
  dsimp only
  generalize hm6 : upd1 _ (d + 56) _ = m6
  have up : ∀ (m : W → W) (a w c : W), upd1 m a w c = if c.toNat = a.toNat then w else m c :=
    fun m a w c => by simp only [upd1, BitVec.toNat_inj]
  have q : m6 d = nb ∧ m6 (d + 8) = BitVec.ofNat 64 (64 - B) ∧
      m6 (d + 16) = slot4 nb (2 ^ B) ∧ m6 (d + 24) = s.mem (d + 24) ∧
      m6 (d + 32) = BitVec.ofNat 64 (2 ^ (B - 1)) ∧ m6 (d + 40) = b ∧
      m6 (d + 48) = s.mem (d + 48) ∧ m6 (d + 56) = BitVec.ofNat 64 B := by
    have k8 : 64 - BitVec.ofNat 64 B = BitVec.ofNat 64 (64 - B) := by
      apply BitVec.eq_of_toNat_eq
      have h64 : (64 : W).toNat = 64 := rfl
      rw [BitVec.toNat_sub, hbits, h64, BitVec.toNat_ofNat]; omega
    have k16 : nb + (1 : W) <<< (B + 2) = slot4 nb (2 ^ B) := by
      have hp3 : 2 ^ (B + 2) = 4 * 2 ^ B := by rw [Nat.pow_add, Nat.mul_comm]
      apply BitVec.eq_of_toNat_eq
      rw [slot4, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, h1w,
        Nat.one_shiftLeft, hp3, BitVec.toNat_ofNat]
    have k32 : (1 : W) <<< (B - 1) = BitVec.ofNat 64 (2 ^ (B - 1)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, h1w, Nat.one_shiftLeft, BitVec.toNat_ofNat]
    rw [k8, k16, k32] at hm6
    subst hm6
    simp only [up, d8, d16, d24, d32, d40, d48, d56]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  have qo : ∀ a : W, (a.toNat < d.toNat ∨ d.toNat + 64 ≤ a.toNat) → m6 a = s.mem a := fun a ha => by
    subst hm6
    iterate 6 rw [upd1_ne _ _ (ne_of_toNat (by omega))]
  clear hm6
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7⟩ := q
  -- the loop
  obtain ⟨N, hN⟩ : ∃ N, 2 ^ bits = 16 * N := ⟨2 ^ (bits - 4), by
    rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add]; congr 1; omega⟩
  have sl : ∀ i, i ≤ N → (slot4 b (16 * i)).toNat = b.toNat + 64 * i := fun i hi => by
    rw [slot4_toNat hbf (by omega)]; omega
  have hend : slot4 b (2 ^ bits) = slot4 b (16 * N) := by rw [hN]
  rw [hend]
  refine wp_popS (wp_hugeD hf hda hdf h.d_dom fun f0 hf0 => ?_)
  refine wp_popS (wp_seqM (fun vs s' =>
    vs = [slot4 b (16 * N), nb, slot4 b (16 * N), b, BitVec.ofNat 64 B, d] ∧
      s'.ffi = f0 ∧ (∀ a : W, a.toNat % 8 = 0 → b.toNat ≤ a.toNat →
        a.toNat < b.toNat + 64 * N → s'.mem a = 0) ∧
      ∀ a : W, (a.toNat < b.toNat ∨ b.toNat + 64 * N ≤ a.toNat) → s'.mem a = m6 a) ?_ ?_)
  · refine wp_while (fun vs s' => ∃ i, i ≤ N ∧
      vs = [slot4 b (16 * i), nb, slot4 b (16 * N), b, BitVec.ofNat 64 B, d] ∧
      s'.ffi = f0 ∧ (∀ a : W, a.toNat % 8 = 0 → b.toNat ≤ a.toNat →
        a.toNat < b.toNat + 64 * i → s'.mem a = 0) ∧
      ∀ a : W, (a.toNat < b.toNat ∨ b.toNat + 64 * N ≤ a.toNat) → s'.mem a = m6 a) ?_
      ⟨0, Nat.zero_le _, by simp [slot4], rfl, fun a _ _ _ => by omega, fun _ _ => rfl⟩
    rintro vs s' ⟨i, hi, rfl, hfi, hz, ho⟩
    have si := sl i hi; have sN := sl N (Nat.le_refl _)
    refine ⟨_, rfl, fun h0 => ?_, fun h1 => ?_⟩
    · have : ¬ slot4 b (16 * i) < slot4 b (16 * N) := b2w.mp h0
      rw [BitVec.lt_def, si, sN] at this
      obtain rfl : i = N := by omega
      exact ⟨rfl, hfi, hz, ho⟩
    · have : slot4 b (16 * i) < slot4 b (16 * N) :=
        Decidable.byContradiction fun hn => h1 (b2w.mpr hn)
      rw [BitVec.lt_def, si, sN] at this
      refine wp_clear8 (p := slot4 b (16 * i)) (by omega) (by omega)
        (fun a a1 a2 a3 => h.b1.dom a a1 (by omega) (by omega)) fun m' z1 z2 => wp_pure ?_
      refine ⟨i + 1, by omega, ?_, hfi, fun a a1 a2 a3 => ?_, fun a ha => ?_⟩
      · have : slot4 b (16 * i) + 64 = slot4 b (16 * (i + 1)) := by
          apply BitVec.eq_of_toNat_eq
          rw [sl (i + 1) (by omega)]
          exact (addK _ 64 (by omega)).trans (by omega)
        exact congrArg (fun z => [z, nb, slot4 b (16 * N), b, BitVec.ofNat 64 B, d]) this
      · show m' a = 0
        by_cases hb : a.toNat < (slot4 b (16 * i)).toNat
        · rw [z2 a (.inl hb)]; exact hz a a1 a2 (by omega)
        · exact z1 a a1 (by omega) (by omega)
      · show m' a = m6 a
        rw [z2 a (by omega)]; exact ho a ha
  · rintro _ ⟨m7, c7, f7⟩ ⟨rfl, hf7, hz, ho⟩
    obtain rfl : f7 = f0 := hf7
    have hz : ∀ a : W, a.toNat % 8 = 0 → b.toNat ≤ a.toNat → a.toNat < b.toNat + 64 * N →
      m7 a = 0 := hz
    have ho : ∀ a : W, (a.toNat < b.toNat ∨ b.toNat + 64 * N ≤ a.toNat) → m7 a = m6 a := ho
    -- what holds after the loop, whatever the log says
    have od : ∀ a : W, d.toNat ≤ a.toNat → a.toNat < d.toNat + 64 → m7 a = m6 a :=
      fun a _ _ => ho a (by omega)
    have fin : ∀ f', SameF s.ffi f' → SameF s.ffi f' ∧ (∃ B, bits < B ∧ Two C m7 d nb b B cap) ∧
        ZeroFrom m7 nb 0 cap ∧ m7 (d + 24) = s.mem (d + 24) ∧
        ∀ a : W, (a.toNat < d.toNat ∨ d.toNat + 64 ≤ a.toNat) →
          (a.toNat < b.toNat ∨ b.toNat + 4 * 2 ^ cap ≤ a.toNat) → m7 a = s.mem a := by
      intro f' hf'
      have zn : ZeroFrom m7 nb 0 cap := fun a a1 a2 a3 => by
        rw [ho a (by omega), qo a (by omega)]; exact h.z2 a a1 a2 a3
      refine ⟨hf', ⟨B, hB1, ?_⟩, zn, (od _ (by omega) (by omega)).trans q3, fun a h1 h2 => by
        rw [ho a (by omega), qo a h1]⟩
      exact {
        lo := by omega, le := hlt, cap_le := h28, b1 := h.b2, b2 := h.b1
        ap := h.ap.symm, db := h.dn, dn := h.db, d_al := hda, d_fits := hdf, d_dom := h.d_dom
        p0 := (od _ (by omega) (by omega)).trans q0
        p1 := (od _ (by omega) (by omega)).trans q1
        p2 := (od _ (by omega) (by omega)).trans q2
        p4 := (od _ (by omega) (by omega)).trans q4
        p5 := (od _ (by omega) (by omega)).trans q5
        p6 := by rw [od _ (by omega) (by omega), q6]; exact h.p6
        p7 := (od _ (by omega) (by omega)).trans q7
        z1 := fun a a1 a2 a3 => zn a a1 (by omega) a3
        z2 := fun a a1 a2 a3 => by
          by_cases hb : a.toNat < b.toNat + 64 * N
          · exact hz a a1 (by omega) hb
          · rw [ho a (by omega), qo a (by omega)]; exact h.z1 a a1 (by omega) a3 }
    refine wp_seqS (wp_ite (fun _ => ?_) fun _ => wp_pure (wp_pure (fin _ hf0)))
    have hlen : (slot4 b (16 * N) - b).toNat = 64 * N := by
      have := sl N (Nat.le_refl _)
      rw [BitVec.toNat_sub, this]; omega
    refine wp_hint (hf.same hf0) ?_ fun f' hf' => wp_pure (wp_pure (fin f' (hf0.trans hf')))
    show ZeroB C m7 b (slot4 b (16 * N) - b).toNat
    rw [hlen]
    refine ⟨by omega, fun x x1 x2 => ?_⟩
    have := align8_toNat x
    exact ⟨h.b1.dom _ (by omega) (by omega) (by omega), hz _ (by omega) (by omega) (by omega)⟩

end ConPanqueque.Lift.Memo
