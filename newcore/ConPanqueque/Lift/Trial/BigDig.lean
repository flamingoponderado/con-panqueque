import ConPanqueque.Lift.Trial.BigBits
import ConPanqueque.Lift.BigDiv

/-!
# Trial: quotient digits, division by one limb

`bg_recip`, `bg_div21`, `bg_div1_raw`.
-/

namespace ConPanqueque.Lift.Big
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_toNat slot4_succ align8_toNat ld32_congr addK ne_of_toNat relName lo32_small)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem shl_or {w c : W} {b : Nat} (hc : c.toNat < 2 ^ b) (hw : w.toNat * 2 ^ b < 2 ^ 64) : (w <<< b ||| c).toNat = 2 ^ b * w.toNat + c.toNat := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hw, Nat.mul_comm w.toNat, ← Nat.two_pow_add_eq_or_of_lt hc]

theorem mask32 (w : W) : (w &&& 4294967295).toNat = w.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_and, show (4294967295 : W).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem nw_self (w : W) : nw w.toNat = w := BitVec.eq_of_toNat_eq (by rw [nw, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt w.isLt)

/-- **`bg_recip`** -/
theorem bg_recip_wp {s : St σ} {d : Nat} (h1 : 2 ^ 31 ≤ d) (h2 : d < 2 ^ 32) : wp (Nm.l_bg_recip C (nw d)) (fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∃ v, w = nw v ∧ Recip d v) X s := by
  show wp (Nm.s_bg_recip C _).1 _ _ _
  dsimp only [Nm.s_bg_recip]
  obtain ⟨r0, hr0⟩ : ∃ r0, r0 = 2 ^ 32 - 1 - d := ⟨_, rfl⟩
  have i0 : 0 * d + r0 + 1 = (2 ^ 32 - d) * 2 ^ (32 - 32) := by
    rw [Nat.zero_mul, Nat.zero_add, Nat.sub_self, Nat.pow_zero, Nat.mul_one]; omega
  have i1 : r0 < d := by omega
  refine wp_retS (wp_seqI (fun vs s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∃ v, vs.getD 2 0 = nw v ∧ Recip d v) ?_ fun vs s' ⟨q1, q2, v, q3, q4⟩ => wp_pure ⟨q1, q2, v, q3, q4⟩)
  refine wp_while (fun vs s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∃ i r q, vs = [nw i, nw r, nw q, nw d] ∧ i ≤ 32 ∧ q * d + r + 1 = (2 ^ 32 - d) * 2 ^ (32 - i) ∧ r < d ∧ q < 2 ^ (32 - i)) ?_
    ⟨rfl, rfl, 32, r0, 0, ?_, Nat.le_refl _, i0, i1, by decide⟩
  rotate_left
  · have : (4294967295 : W) - nw d = nw r0 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, nwT h2, nwT (by omega), show (4294967295 : W).toNat = 4294967295 from rfl]; omega
    rw [this]; rfl
  rintro vs s1 ⟨e1, e2, i, r, q, rfl, hi, hv, hr, hq⟩
  refine ⟨_, rfl, fun z => ?_, fun z => ?_⟩
  · obtain rfl : i = 0 := nw_inj (by omega) (by decide) z
    exact ⟨e1, e2, q, rfl, h1, h2, r + 1, by omega, by omega, by rw [Nat.add_mul]; omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by have : i ≠ 0 := fun e => z (by rw [e]; rfl); omega⟩
  have hk : 32 - n = (32 - (n + 1)) + 1 := by omega
  have hqb : (2 : Nat) ^ (32 - (n + 1)) ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
  have or1 : ∀ {x : Nat}, x < 2 ^ 62 → (nw x <<< (1 : Nat) ||| 1) = nw (2 * x + 1) := fun {x} hx => BitVec.eq_of_toNat_eq (by
    have e : (nw x).toNat = x := by simp only [nw, BitVec.toNat_ofNat]; omega
    have o1 : (1 : W).toNat = 1 := rfl
    rw [shl_or (by decide) (by omega), e, o1]; simp only [nw, BitVec.toNat_ofNat]; omega)
  have sh1 : nw q <<< (1 : Nat) = nw (2 * q) := BitVec.eq_of_toNat_eq (by simp only [nw, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega)
  have or2 : (nw (2 * q) ||| 1) = nw (2 * q + 1) := by rw [← sh1]; exact or1 (by omega)
  have dbl : (2 ^ 32 - d) * 2 ^ (32 - n) = 2 * ((2 ^ 32 - d) * 2 ^ (32 - (n + 1))) := by rw [hk, Nat.pow_succ]; grind
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ, nw_pred', or1 (show r < 2 ^ 62 by omega), sh1, or2]
  refine wp_ite (fun c => wp_pure ⟨e1, e2, n, 2 * r + 1 - d, 2 * q + 1, ?_, by omega, ?_, ?_, by rw [hk, Nat.pow_succ]; omega⟩)
    fun c => wp_pure ⟨e1, e2, n, 2 * r + 1, 2 * q, rfl, by omega, ?_, ?_, by rw [hk, Nat.pow_succ]; omega⟩
  · have c : (nw d).toNat ≤ (nw (2 * r + 1)).toNat := c
    rw [nwT h2, nw, BitVec.toNat_ofNat] at c
    rw [nwSub (by omega) (by omega)]
  · have c : (nw d).toNat ≤ (nw (2 * r + 1)).toNat := c
    rw [nwT h2, nw, BitVec.toNat_ofNat] at c
    rw [dbl, ← hv, Nat.add_mul, Nat.mul_assoc]; omega
  · omega
  · rw [dbl, ← hv, Nat.mul_assoc]; omega
  · have c : ¬ (nw d).toNat ≤ (nw (2 * r + 1)).toNat := c
    rw [nwT h2, nw, BitVec.toNat_ofNat] at c
    omega

/-- `q` and `r` divide `u1 u0` by `d`. -/
def Dig (d u1 u0 q r : Nat) : Prop := q * d + r = u1 * 2 ^ 32 + u0 ∧ r < d ∧ q < 2 ^ 32

/-- **A digit in words**: whatever the first correction leaves, the second gives the digit. -/
theorem digW {d v u1 u0 : Nat} (h : Recip d v) (h1 : u1 < d) (h0 : u0 < 2 ^ 32) {q q1 r : W} (hq : q = nw v * nw u1 + (nw u1 <<< (32 : Nat) ||| nw u0))
    (e1 : q1 = q >>> (32 : Nat) + 1 &&& 4294967295) (e2 : r = nw u0 - q1 * nw d &&& 4294967295) {q2 r2 : W}
    (hc : (q &&& 4294967295 < r ∧ q2 = q1 - 1 &&& 4294967295 ∧ r2 = r + nw d &&& 4294967295) ∨ (¬ q &&& 4294967295 < r ∧ q2 = q1 ∧ r2 = r)) :
    (nw d ≤ r2 → ∃ Q R, q2 + 1 = nw Q ∧ r2 - nw d = nw R ∧ Dig d u1 u0 Q R) ∧ (¬ nw d ≤ r2 → ∃ Q R, q2 = nw Q ∧ r2 = nw R ∧ Dig d u1 u0 Q R) := by
  have hd := h.2.1
  have hv := h.lt
  have o1 : (1 : W).toNat = 1 := rfl
  have td := nwT hd; have t0 := nwT h0; have t1 : (nw u1).toNat = u1 := nwT (by omega)
  have est := (div21_est h h1 h0 rfl).1
  have Tq : q.toNat = v * u1 + (u1 * 2 ^ 32 + u0) := by
    have := Nat.mul_lt_mul'' hv (show u1 < 2 ^ 32 by omega)
    rw [hq, BitVec.toNat_add, BitVec.toNat_mul, shl_or (by rw [t0]; exact h0) (by rw [t1]; omega), t0, t1, nwT hv]; omega
  have Tq1 : q1.toNat = (q.toNat / 2 ^ 32 + 1) % 2 ^ 32 := by
    rw [e1, mask32, BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, o1]; omega
  have q1l : q1.toNat < 2 ^ 32 := by rw [Tq1]; exact Nat.mod_lt _ (by decide)
  have mul := Nat.mul_lt_mul'' q1l hd
  have Tr : r.toNat < 2 ^ 32 ∧ (r.toNat + q1.toNat * d) % 2 ^ 32 = u0 := by
    rw [e2, mask32, BitVec.toNat_sub, BitVec.toNat_mul, t0, td]
    omega
  have hd31 := h.1
  have T2 : (q.toNat % 2 ^ 32 < r.toNat → q2.toNat = (q1.toNat + 2 ^ 32 - 1) % 2 ^ 32 ∧ r2.toNat = (r.toNat + d) % 2 ^ 32) ∧ (¬ q.toNat % 2 ^ 32 < r.toNat → q2.toNat = q1.toNat ∧ r2.toNat = r.toNat) := by
    rcases hc with ⟨c, e3, e4⟩ | ⟨c, e3, e4⟩
    · have c : (q &&& 4294967295).toNat < r.toNat := c
      rw [mask32] at c
      refine ⟨fun _ => ⟨?_, ?_⟩, fun n => absurd c n⟩
      · rw [e3, mask32, BitVec.toNat_sub, o1]; omega
      · rw [e4, mask32, BitVec.toNat_add, td]; omega
    · have c : ¬ (q &&& 4294967295).toNat < r.toNat := c
      rw [mask32] at c
      exact ⟨fun n => absurd n c, fun _ => ⟨by rw [e3], by rw [e4]⟩⟩
  have q2l : q2.toNat < 2 ^ 32 ∧ r2.toNat < 2 ^ 32 := by
    have := Tr.1
    by_cases c : q.toNat % 2 ^ 32 < r.toNat
    · have := T2.1 c; omega
    · have := T2.2 c; omega
  constructor
  · intro c
    have c : (nw d).toNat ≤ r2.toNat := c
    rw [td] at c
    refine ⟨q2.toNat + 1, r2.toNat - d, ?_, ?_, div21_val h h1 h0 Tq Tq1 Tr.1 Tr.2 T2.1 T2.2 (fun _ => ⟨rfl, rfl⟩) fun n => absurd c n⟩
    · conv => lhs; rw [← nw_self q2]
      exact (BitVec.ofNat_add _ _).symm
    · conv => lhs; rw [← nw_self r2]
      exact nwSub c (by omega)
  · intro c
    have c : ¬ (nw d).toNat ≤ r2.toNat := c
    rw [td] at c
    exact ⟨q2.toNat, r2.toNat, (nw_self _).symm, (nw_self _).symm, div21_val h h1 h0 Tq Tq1 Tr.1 Tr.2 T2.1 T2.2 (fun n => absurd n c) fun _ => ⟨rfl, rfl⟩⟩

/-- **`bg_div21`** -/
theorem bg_div21_wp {s : St σ} {d v u1 u0 : Nat} (h : Recip d v) (h1 : u1 < d) (h0 : u0 < 2 ^ 32) :
    wp (Nm.l_bg_div21 C (nw u1) (nw u0) (nw d) (nw v)) (fun w s' => s' = s ∧ ∃ q r, w >>> (32 : Nat) = nw q ∧ w &&& 4294967295 = nw r ∧ Dig d u1 u0 q r) X s := by
  show wp (Nm.s_bg_div21 C _ _ _ _).1 _ _ _
  dsimp only [Nm.s_bg_div21]
  have hd := h.2.1
  obtain ⟨q, hq⟩ : ∃ q, q = nw v * nw u1 + (nw u1 <<< (32 : Nat) ||| nw u0) := ⟨_, rfl⟩
  rw [← hq]
  obtain ⟨q1, hq1⟩ : ∃ q1, q1 = q >>> (32 : Nat) + 1 &&& 4294967295 := ⟨_, rfl⟩
  rw [← hq1]
  obtain ⟨r, hr⟩ : ∃ r, r = nw u0 - q1 * nw d &&& 4294967295 := ⟨_, rfl⟩
  rw [← hr]
  refine wp_retS (wp_seqI (fun vs s' => s' = s ∧ ∃ q2 r2, vs = [r2, q2, q, nw u1, nw u0, nw d, nw v] ∧ ((q &&& 4294967295 < r ∧ q2 = q1 - 1 &&& 4294967295 ∧ r2 = r + nw d &&& 4294967295) ∨
    (¬ q &&& 4294967295 < r ∧ q2 = q1 ∧ r2 = r))) (wp_ite (fun c => wp_pure ⟨rfl, _, _, rfl, .inl ⟨c, rfl, rfl⟩⟩) fun c => wp_pure ⟨rfl, _, _, rfl, .inr ⟨c, rfl, rfl⟩⟩) ?_)
  rintro vs s1 ⟨rfl, q2, r2, rfl, hc⟩
  obtain ⟨g1, g2⟩ := digW h h1 h0 hq hq1 hr hc
  refine wp_seqI (fun vs s' => s' = s1 ∧ ∃ Q R, vs.getD 1 0 = nw Q ∧ vs.getD 0 0 = nw R ∧ Dig d u1 u0 Q R) (wp_ite (fun c => ?_) fun c => ?_) ?_
  · obtain ⟨Q, R, a1, a2, a3⟩ := g1 c
    exact wp_pure ⟨rfl, Q, R, a1, a2, a3⟩
  · obtain ⟨Q, R, a1, a2, a3⟩ := g2 c
    exact wp_pure ⟨rfl, Q, R, a1, a2, a3⟩
  · rintro vs s2 ⟨rfl, Q, R, a1, a2, a3⟩
    rw [a1, a2]
    have hQ := a3.2.2
    have hR : R < 2 ^ 32 := by have := a3.2.1; omega
    have e : (nw Q <<< (32 : Nat) ||| nw R).toNat = 2 ^ 32 * Q + R := by rw [shl_or (by rw [nwT hR]; exact hR) (by rw [nwT hQ]; omega), nwT hQ, nwT hR]
    refine wp_pure ⟨rfl, Q, R, BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_, a3⟩
    · rw [BitVec.toNat_ushiftRight, e, nwT hQ, Nat.shiftRight_eq_div_pow]; omega
    · rw [mask32, e, nwT hR]; omega

/-! ### Division by one limb -/

/-- The limb below `k`. -/
def lw (a : List Nat) (k : Nat) : Nat := if k = 0 then 0 else a.getD (k - 1) 0

/-- The next digit of the shifted dividend. -/
theorem dig_word {s h l : Nat} (hs : s ≤ 32) (hh : h < 2 ^ 32) (hl : l < 2 ^ 32) :
    ((nw h <<< s ||| nw l >>> (32 - s)) &&& 4294967295) = nw (2 ^ s * (h % 2 ^ (32 - s)) + l / 2 ^ (32 - s)) ∧ 2 ^ s * (h % 2 ^ (32 - s)) + l / 2 ^ (32 - s) < 2 ^ 32 := by
  have hp := pow_split hs
  have ht : l / 2 ^ (32 - s) < 2 ^ s := Nat.div_lt_of_lt_mul (by rw [hp]; exact hl)
  have hb : (2 : Nat) ^ s ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hs
  have hm : h * 2 ^ s < 2 ^ 64 := by have := Nat.mul_le_mul (Nat.le_of_lt_succ (show h < 2 ^ 32 - 1 + 1 by omega)) hb; omega
  have h1 := Nat.mul_le_mul_left (2 ^ s) (Nat.succ_le_of_lt (Nat.mod_lt h (Nat.two_pow_pos (32 - s))))
  rw [Nat.mul_comm (2 ^ s) (2 ^ (32 - s)), hp, Nat.mul_succ] at h1
  have hu : 2 ^ s * (h % 2 ^ (32 - s)) + l / 2 ^ (32 - s) < 2 ^ 32 := by omega
  refine ⟨BitVec.eq_of_toNat_eq ?_, hu⟩
  have e1 : (nw l >>> (32 - s)).toNat = l / 2 ^ (32 - s) := by rw [BitVec.toNat_ushiftRight, nwT hl, Nat.shiftRight_eq_div_pow]
  have hd : 2 ^ s * h = 2 ^ 32 * (h / 2 ^ (32 - s)) + 2 ^ s * (h % 2 ^ (32 - s)) := by
    conv => lhs; rw [← Nat.div_add_mod h (2 ^ (32 - s))]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ s) (2 ^ (32 - s)), hp]
  rw [mask32, shl_or (by rw [e1]; exact ht) (by rw [nwT hh]; exact hm), nwT hh, e1, nwT hu, hd]; omega

/-- Bringing down the next digit. -/
theorem dig_down {s h l H : Nat} (hs : s ≤ 32) : (h + 2 ^ 32 * H) * 2 ^ s + l = 2 ^ 32 * (H * 2 ^ s + h / 2 ^ (32 - s)) + (2 ^ s * (h % 2 ^ (32 - s)) + l) := by
  have hp := pow_split hs
  have := Nat.div_add_mod h (2 ^ (32 - s))
  have e : h * 2 ^ s = 2 ^ 32 * (h / 2 ^ (32 - s)) + 2 ^ s * (h % 2 ^ (32 - s)) := by
    conv => lhs; rw [← this]
    rw [Nat.add_mul, Nat.mul_right_comm, hp, Nat.mul_comm (h % _)]
  rw [Nat.add_mul, e]; grind

theorem drop_get {l : List Nat} {k x : Nat} (h : l[k]? = some x) : l.drop k = x :: l.drop (k + 1) := by
  obtain ⟨h', rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.drop_eq_getElem_cons h'

/-- **`bg_div1_raw`**: division by one limb. -/
theorem bg_div1_raw_wp {s : St σ} {pa pr : W} {N d : Nat} {a : List Nat} (hS : Slot C pr N) (ha : Src C s.mem pa a) (a0 : 0 < a.length) (d0 : 0 < d) (hd : d < 2 ^ 32)
    (hN : a.length ≤ N) (hl : N < 2 ^ 32) (aa : Apt pa a.length pr N) :
    wp (Nm.l_bg_div1_raw C pa (nw a.length) (nw d) pr) (fun w s' => s'.ffi = s.ffi ∧ ∃ out r, Arr C s.mem s'.mem pr N out ∧ out.length = a.length ∧ w = nw r ∧ val a = val out * d + r ∧ r < d) X s := by
  show wp (Nm.s_bg_div1_raw C _ _ _ _).1 _ _ _
  dsimp only [Nm.s_bg_div1_raw]
  refine wp_retS (wp_call ((bg_len32_wp (s := s.dec) hd).imp ?_ fun _ _ _ x => wp_throw x))
  rintro w s0 ⟨rfl, l, rfl, l32, b1, b2, -⟩
  obtain ⟨l1, b2⟩ := b2 d0
  obtain ⟨sh, hsh⟩ : ∃ sh, sh = 32 - l := ⟨_, rfl⟩
  have es : (32 : W) - nw l = nw sh := by rw [hsh]; exact nwSub (a := 32) l32 (by decide)
  have es2 : (32 : W) - nw sh = nw (32 - sh) := nwSub (a := 32) (by omega) (by decide)
  have h32 : sh ≤ 32 := by omega
  have Tsh : (nw sh).toNat = sh := nwT (by omega)
  have Tsh2 : (nw (32 - sh)).toNat = 32 - sh := nwT (by omega)
  simp only [es, es2, Tsh, Tsh2, shl_off4]
  refine wp_ite (fun _ => wp_popS ?_) fun z => absurd (by omega) z
  -- the normalised divisor
  have hp : 2 ^ l * 2 ^ sh = 2 ^ 32 := by rw [← Nat.pow_add]; congr 1; omega
  have hp2 : 2 ^ (l - 1) * 2 ^ sh = 2 ^ 31 := by rw [← Nat.pow_add]; congr 1; omega
  have n2 : d * 2 ^ sh < 2 ^ 32 := by rw [← hp]; exact Nat.mul_lt_mul_of_pos_right b1 (Nat.two_pow_pos _)
  have n1 : 2 ^ 31 ≤ d * 2 ^ sh := by rw [← hp2]; exact Nat.mul_le_mul_right _ b2
  have edn : nw d <<< sh = nw (d * 2 ^ sh) := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_shiftLeft, nwT hd, nwT n2, Nat.shiftLeft_eq]; omega)
  rw [edn]
  refine wp_call ((bg_recip_wp (s := St.dec s.dec) n1 n2).imp ?_ fun _ _ _ x => wp_throw x)
  rintro w s1 ⟨e1, e2, v, rfl, hv⟩
  have ha1 : Src C s1.mem pa a := by rw [e1]; exact ha
  have e2 : s1.ffi = s.ffi := e2
  obtain ⟨n, hn⟩ : ∃ n, a.length = n + 1 := ⟨a.length - 1, by omega⟩
  refine wp_ite (fun z => ?_) fun _ => ?_
  · have : off4 a.length = off4 0 := z
    have := congrArg BitVec.toNat this
    rw [off4_toNat (by omega), off4_toNat (by omega)] at this; omega
  obtain ⟨h, hh⟩ := get_of (l := a) (j := n) (by omega)
  have hhl := ha.lim.get hh
  have subo : ∀ k, pa + off4 (k + 1) - 4 = pa + off4 k := fun k => by rw [← off4_succ, ← BitVec.add_assoc, BitVec.add_sub_cancel]
  refine wp_ev (a := nw h) (by rw [hn, subo]; exact ha1.rd hh) (wp_ite (fun _ => wp_popS ?_) fun z => absurd (by omega) z)
  obtain ⟨O, hO, hA0⟩ := Arr.any (m := s1.mem) hS hN
  have gw : ∀ {k x}, a[k]? = some x → lw a (k + 1) = x := fun {k x} hx => by
    rw [lw, ite_eq_right (by omega), Nat.add_sub_cancel, List.getD_eq_getElem?_getD, hx]; rfl
  refine wp_seqI (fun vs s' => s'.ffi = s.ffi ∧ ∃ r O, vs.getD 0 0 = nw r ∧ vs.getD 5 0 = nw sh ∧ Arr C s1.mem s'.mem pr N O ∧ O.length = a.length ∧ r < d * 2 ^ sh ∧ val a * 2 ^ sh = val O * (d * 2 ^ sh) + r) ?_ ?_
  · refine wp_while (fun vs s' => s'.ffi = s.ffi ∧ ∃ k r O, k ≤ a.length ∧ vs = [nw r, nw (lw a k), off4 k, nw v, nw (d * 2 ^ sh), nw sh, nw l, pa, nw a.length, nw d, pr] ∧ Arr C s1.mem s'.mem pr N O ∧ O.length = a.length ∧
      r < d * 2 ^ sh ∧ val (a.drop k) * 2 ^ sh + lw a k / 2 ^ (32 - sh) = val (O.drop k) * (d * 2 ^ sh) + r) ?_
      ⟨e2, a.length, h / 2 ^ (32 - sh), O, Nat.le_refl _, ?_, hA0, hO, ?_, ?_⟩
    rotate_left
    · rw [hn, gw hh]
      refine congrArg (· :: _) (BitVec.eq_of_toNat_eq ?_)
      rw [BitVec.toNat_ushiftRight, nwT hhl, Nat.shiftRight_eq_div_pow, nwT (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hhl)]
    · have hq : h / 2 ^ (32 - sh) < 2 ^ sh := Nat.div_lt_of_lt_mul (by rw [pow_split h32]; exact hhl)
      exact Nat.lt_of_lt_of_le hq (Nat.le_mul_of_pos_left _ d0)
    · rw [List.drop_eq_nil_of_le (Nat.le_refl _), List.drop_eq_nil_of_le (by omega), hn, gw hh]; simp [val]
    rintro vs s2 ⟨f1, k, r, O, hk, rfl, hA, lO, hr, hinv⟩
    refine ⟨_, rfl, fun z => ?_, fun z => ?_⟩
    · have hk0 : k = 0 := by
        have := congrArg BitVec.toNat (show off4 k = off4 0 from z)
        rw [off4_toNat (by omega), off4_toNat (by omega)] at this; omega
      subst hk0
      exact ⟨f1, r, O, rfl, rfl, hA, lO, hr, by simpa [lw] using hinv⟩
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have : k ≠ 0 := fun e => z (by rw [e]; rfl); omega⟩
    obtain ⟨x, hx⟩ := get_of (l := a) (j := k) (by omega)
    have hxl := ha.lim.get hx
    rw [gw hx] at hinv ⊢
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ, off4_pred]
    have ll : lw a k < 2 ^ 32 := by
      unfold lw; split
      · decide
      · obtain ⟨y, hy⟩ := get_of (l := a) (j := k - 1) (by omega)
        rw [List.getD_eq_getElem?_getD, hy]; exact ha.lim.get hy
    refine wp_popS (wp_seqI (fun vs s' => vs = [nw (lw a k), nw r, nw x, off4 k, nw v, nw (d * 2 ^ sh), nw sh, nw l, pa, nw a.length, nw d, pr] ∧ s' = s2.dec) (wp_ite (fun z => ?_) fun z => ?_) ?_)
    · have hk0 : k = 0 := by
        have := congrArg BitVec.toNat (show off4 k = off4 0 from z)
        rw [off4_toNat (by omega), off4_toNat (by omega)] at this; omega
      subst hk0
      exact wp_pure ⟨rfl, rfl⟩
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have : k ≠ 0 := fun e => z (by rw [e]; rfl); omega⟩
      obtain ⟨y, hy⟩ := get_of (l := a) (j := j) (by omega)
      refine wp_ev (a := nw y) (by rw [subo]; exact (hA.out hS ha1 aa).rd hy) (wp_pure ⟨by rw [gw hy], rfl⟩)
    rintro vs _ ⟨rfl, rfl⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ, Tsh, es2, Tsh2]
    refine wp_ite (fun _ => wp_ite (fun _ => wp_popS ?_) fun z => absurd (by omega) z) fun z => absurd (by omega) z
    obtain ⟨u, hu⟩ : ∃ u, u = 2 ^ sh * (x % 2 ^ (32 - sh)) + lw a k / 2 ^ (32 - sh) := ⟨_, rfl⟩
    obtain ⟨w1, w2⟩ := dig_word h32 hxl ll
    rw [← hu] at w1 w2
    rw [w1]
    refine wp_call ((bg_div21_wp (s := St.dec s2.dec) hv hr w2).imp ?_ fun _ _ _ x => wp_throw x)
    rintro w s3 ⟨rfl, Q, R, g1, g2, g3, g4, g5⟩
    obtain ⟨m', m1, m2⟩ := hA.set hS (by omega) (j := k) (by omega) (nw Q)
    rw [nwT g5, Nat.mod_eq_of_lt g5] at m2
    rw [g1, g2]
    refine wp_upd (m := m') (by exact m1) (wp_pure ⟨f1, k, R, _, by omega, rfl, m2, by rw [List.length_set]; exact lO, g4, ?_⟩)
    have e3 : val (O.set k Q |>.drop k) = Q + 2 ^ 32 * val (O.drop (k + 1)) := by rw [drop_set (by omega)]; rfl
    have e4 : val (a.drop k) = x + 2 ^ 32 * val (a.drop (k + 1)) := by rw [drop_get hx]; rfl
    rw [e3, e4, dig_down h32, hinv, ← hu]
    grind
  · rintro vs s2 ⟨f1, r, O, c1, c2, hA, lO, hr, hv⟩
    rw [c1, c2, Tsh]
    have r32 : r < 2 ^ 32 := by omega
    refine wp_ite (fun _ => wp_pure ⟨f1, O, r / 2 ^ sh, ⟨hA.src, fun q hq => (hA.same q hq).trans (congrFun e1 q)⟩, lO, BitVec.eq_of_toNat_eq ?_, ?_, ?_⟩) fun z => absurd (by omega) z
    · rw [BitVec.toNat_ushiftRight, nwT r32, Nat.shiftRight_eq_div_pow, nwT (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) r32)]
    · have := congrArg (· / 2 ^ sh) hv
      rwa [Nat.mul_div_cancel _ (Nat.two_pow_pos _), ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_comm] at this
    · exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)

end ConPanqueque.Lift.Big
#print axioms ConPanqueque.Lift.Big.bg_recip_wp
#print axioms ConPanqueque.Lift.Big.bg_div21_wp
#print axioms ConPanqueque.Lift.Big.bg_div1_raw_wp
