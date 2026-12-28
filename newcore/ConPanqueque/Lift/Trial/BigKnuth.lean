import ConPanqueque.Lift.Trial.BigDig

/-!
# Trial: Knuth's algorithm D

`bg_knuth`.
-/

namespace ConPanqueque.Lift.Big
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_toNat slot4_succ align8_toNat ld32_congr addK ne_of_toNat relName lo32_small)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- `n` limbs from the limb `j` on. -/
def seg (O : List Nat) (j n : Nat) : List Nat := (O.drop j).take n

theorem seg_len {O : List Nat} {j n : Nat} (h : j + n ≤ O.length) : (seg O j n).length = n := by rw [seg, List.length_take, List.length_drop]; omega

theorem seg_succ {O : List Nat} {j k x : Nat} (hx : O[j + k]? = some x) : val (seg O j (k + 1)) = val (seg O j k) + 2 ^ (32 * k) * x :=
  val_take_succ (by rw [List.getElem?_drop]; exact hx)

theorem seg_set {O : List Nat} {j k : Nat} (h : j + k < O.length) (v : Nat) : seg (O.set (j + k) v) j (k + 1) = seg O j k ++ [v] := by
  rw [seg, List.drop_set, ite_eq_right (by omega), Nat.add_sub_cancel_left, take_set (by rw [List.length_drop]; omega)]; rfl

theorem seg_head {O : List Nat} {j n x : Nat} (hx : O[j]? = some x) : val (seg O j (n + 1)) = x + 2 ^ 32 * val (seg O (j + 1) n) := by
  rw [seg, drop_get hx, List.take_succ_cons]; rfl

/-- `O'` differs from `O` only in the limbs `j .. j + n - 1`. -/
structure Only (O O' : List Nat) (j n : Nat) : Prop where
  len : O'.length = O.length
  lo : O'.take j = O.take j
  hi : ∀ i, j + n ≤ i → O'[i]? = O[i]?

theorem Only.refl (O : List Nat) (j n : Nat) : Only O O j n := ⟨rfl, rfl, fun _ _ => rfl⟩

theorem Only.set {O O' : List Nat} {j k n : Nat} (h : Only O O' j n) (hk : k < n) (v : Nat) : Only O (O'.set (j + k) v) j n :=
  ⟨by rw [List.length_set]; exact h.len, by rw [List.take_set_of_le (Nat.le_add_right _ _)]; exact h.lo, fun i hi => by
    rw [List.getElem?_set, ite_eq_right (by omega)]; exact h.hi i hi⟩

theorem Only.trans {O O' O'' : List Nat} {j n : Nat} (h : Only O O' j n) (h' : Only O' O'' j n) : Only O O'' j n :=
  ⟨h'.len.trans h.len, h'.lo.trans h.lo, fun i hi => (h'.hi i hi).trans (h.hi i hi)⟩

theorem Only.mono {O O' : List Nat} {j n n' : Nat} (h : Only O O' j n) (hn : n ≤ n') : Only O O' j n' := ⟨h.len, h.lo, fun i hi => h.hi i (by omega)⟩

/-- One digit of the product is subtracted. -/
theorem msub_word {c bw : W} {q v y : Nat} (hc : c.toNat < 2 ^ 32) (hq : q < 2 ^ 32) (hv : v < 2 ^ 32) (hy : y < 2 ^ 32) (hb : bw.toNat ≤ 1) :
    ((c + nw q * nw v) >>> (32 : Nat)).toNat < 2 ^ 32 ∧ ((nw y - (c + nw q * nw v &&& 4294967295) - bw) >>> (63 : Nat)).toNat ≤ 1 ∧
    (nw y - (c + nw q * nw v &&& 4294967295) - bw).toNat % 2 ^ 32 + (c.toNat + q * v) + bw.toNat = y + 2 ^ 32 * (((c + nw q * nw v) >>> (32 : Nat)).toNat +
      ((nw y - (c + nw q * nw v &&& 4294967295) - bw) >>> (63 : Nat)).toNat) := by
  obtain ⟨p1, p2⟩ := mul_word (o := 0) hc hq hv (by decide)
  rw [show c + nw q * nw v + nw 0 = c + nw q * nw v from BitVec.add_zero _, Nat.add_zero] at p1
  rw [Nat.add_zero] at p2
  have e : (c + nw q * nw v &&& 4294967295) = nw ((c.toNat + q * v) % 2 ^ 32) := BitVec.eq_of_toNat_eq (by rw [mask32, p1, nwT (Nat.mod_lt _ (by decide))])
  rw [e, shr32, p1]
  obtain ⟨s1, s2⟩ := sub_word (bw := bw) hy (Nat.mod_lt (c.toNat + q * v) (show 0 < 2 ^ 32 by decide)) hb
  exact ⟨p2, s1, by omega⟩

theorem msub_step {P o q vk uk c bw d v y w : Nat} (h : o + q * vk = uk + P * (c + bw)) (h1 : d + (c + q * v) + bw = y + 2 ^ 32 * w) :
    (o + P * d) + q * (vk + P * v) = (uk + P * y) + P * 2 ^ 32 * w := by
  have e : P * (d + (c + q * v) + bw) = P * (y + 2 ^ 32 * w) := by rw [h1]
  grind

/-- **The product of the divisor with a digit is subtracted.** -/
theorem wp_msub {s : St σ} {pu pv : W} {N j q : Nat} {O v : List Nat} (hS : Slot C pu N) (hu : Src C s.mem pu O) (hv : Src C s.mem pv v) (hj : j + v.length ≤ O.length) (hN : O.length ≤ N)
    (hl : N < 2 ^ 32) (av : Apt pv v.length pu N) (hq : q < 2 ^ 32) (loc : W → W → W → List W) {cond : List W → St σ → Option W} {body : List W → PM σ SR}
    (hc : ∀ k b c s, cond (loc k b c) s = some (if k < off4 v.length then 1 else 0))
    (hb : ∀ k b c, body (loc k b c) = PM.ev (fun s => ld32 C s.mem (pv + k)) fun x => PM.ev (fun s => ld32 C s.mem (pu + off4 j + k)) fun y =>
      PM.upd (fun m => st32 C m (pu + off4 j + k) (y - (c + nw q * x &&& 4294967295) - b)) (PM.pure (.norm (loc (k + 4) ((y - (c + nw q * x &&& 4294967295) - b) >>> (63 : Nat)) ((c + nw q * x) >>> (32 : Nat))))))
    {Q : SR → St σ → Prop} (hQ : ∀ s' O' b c, s'.ffi = s.ffi → Arr C s.mem s'.mem pu N O' → Only O O' j v.length → b.toNat ≤ 1 → c.toNat < 2 ^ 32 →
      val (seg O' j v.length) + q * val v = val (seg O j v.length) + 2 ^ (32 * v.length) * (c.toNat + b.toNat) → Q (.norm (loc (off4 v.length) b c)) s') :
    wp (PM.while cond body (loc 0 0 0)) Q X s := by
  refine wp_upG (τ := W × W) (n := v.length) (lo := 0) (fun k c => loc (off4 k) c.1 c.2) (fun k c s' => s'.ffi = s.ffi ∧ c.1.toNat ≤ 1 ∧ c.2.toNat < 2 ^ 32 ∧ ∃ O', Arr C s.mem s'.mem pu N O' ∧ Only O O' j k ∧
      val (seg O' j k) + q * val (v.take k) = val (seg O j k) + 2 ^ (32 * k) * (c.2.toNat + c.1.toNat)) (by omega) (fun k c s _ => hc _ _ _ s) ?_
    (fun c s' ⟨q1, q2, q3, O', q4, q5, q6⟩ => hQ s' O' c.1 c.2 q1 q4 q5 q2 q3 (by rw [List.take_length] at q6; exact q6)) (Nat.zero_le _) (c0 := (0, 0))
    ⟨rfl, by decide, by decide, O, ⟨hu, fun _ _ => rfl⟩, .refl _ _ _, by simp [seg, val]⟩
  rintro k ⟨b, c⟩ s1 hk ⟨e1, hb1, hc1, O', hA, ho, hval⟩
  obtain ⟨x, hx⟩ := get_of hk
  obtain ⟨y, hy⟩ := get_of (l := O') (j := j + k) (by rw [ho.len]; omega)
  have hy0 : O[j + k]? = some y := (ho.hi _ (Nat.le_refl _)).symm.trans hy
  have hxl := hv.lim.get hx; have hyl := hu.lim.get hy0
  obtain ⟨t1, t2, t3⟩ := msub_word hc1 hq hxl hyl hb1
  rw [hb]
  obtain ⟨m', g1, g2⟩ := hA.set hS (by rw [ho.len]; exact hN) (j := j + k) (by rw [ho.len]; omega) (nw y - (c + nw q * nw x &&& 4294967295) - b)
  refine wp_ev (a := nw x) (by exact (hA.out hS hv av).rd hx) (wp_ev (a := nw y) (by rw [off4_add]; exact hA.rd hy) (wp_upd (m := m') (by rw [off4_add]; exact g1)
    (wp_pure ⟨((nw y - (c + nw q * nw x &&& 4294967295) - b) >>> (63 : Nat), (c + nw q * nw x) >>> (32 : Nat)), by rw [off4_succ], e1, t2, t1, _, g2, (ho.mono (Nat.le_succ k)).set (Nat.lt_succ_self k) _, ?_⟩)))
  rw [seg_set (by rw [ho.len]; omega), val_snoc, seg_len (by rw [ho.len]; omega), seg_succ hy0, val_take_succ hx, two_pow32]
  exact msub_step hval t3

theorem addb_step {P o vk uk c d v y t : Nat} (h : o + P * c = uk + vk) (ht : t = c + y + v) (hd : d = t % 2 ^ 32) :
    (o + P * d) + P * 2 ^ 32 * (t / 2 ^ 32) = (uk + P * y) + (vk + P * v) := by
  have e1 := Nat.div_add_mod t (2 ^ 32)
  have e : P * (2 ^ 32 * (t / 2 ^ 32) + d) = P * (c + y + v) := by rw [hd, e1, ht]
  grind

/-- **The divisor is added back.** -/
theorem wp_addb {s : St σ} {pu pv : W} {N j : Nat} {O v : List Nat} (hS : Slot C pu N) (hu : Src C s.mem pu O) (hv : Src C s.mem pv v) (hj : j + v.length ≤ O.length) (hN : O.length ≤ N)
    (hl : N < 2 ^ 32) (av : Apt pv v.length pu N) (loc : W → W → List W) {cond : List W → St σ → Option W} {body : List W → PM σ SR}
    (hc : ∀ k c s, cond (loc k c) s = some (if k < off4 v.length then 1 else 0))
    (hb : ∀ k c, body (loc k c) = PM.ev (fun s => ld32 C s.mem (pu + off4 j + k)) fun y => PM.ev (fun s => ld32 C s.mem (pv + k)) fun x =>
      PM.upd (fun m => st32 C m (pu + off4 j + k) (c + y + x)) (PM.pure (.norm (loc (k + 4) ((c + y + x) >>> (32 : Nat))))))
    {Q : SR → St σ → Prop} (hQ : ∀ s' O' c, s'.ffi = s.ffi → Arr C s.mem s'.mem pu N O' → Only O O' j v.length → c.toNat ≤ 1 →
      val (seg O' j v.length) + 2 ^ (32 * v.length) * c.toNat = val (seg O j v.length) + val v → Q (.norm (loc (off4 v.length) c)) s') :
    wp (PM.while cond body (loc 0 0)) Q X s := by
  refine wp_up (n := v.length) (lo := 0) (fun k c => loc (off4 k) c) (fun k c s' => s'.ffi = s.ffi ∧ c.toNat ≤ 1 ∧ ∃ O', Arr C s.mem s'.mem pu N O' ∧ Only O O' j k ∧
      val (seg O' j k) + 2 ^ (32 * k) * c.toNat = val (seg O j k) + val (v.take k)) (by omega) (fun k c s => hc _ _ s) ?_
    (fun c s' ⟨q1, q2, O', q4, q5, q6⟩ => hQ s' O' c q1 q4 q5 q2 (by rw [List.take_length] at q6; exact q6)) (Nat.zero_le _) (c0 := 0)
    ⟨rfl, by decide, O, ⟨hu, fun _ _ => rfl⟩, .refl _ _ _, by simp [seg, val]⟩
  rintro k c s1 hk ⟨e1, hc1, O', hA, ho, hval⟩
  obtain ⟨x, hx⟩ := get_of hk
  obtain ⟨y, hy⟩ := get_of (l := O') (j := j + k) (by rw [ho.len]; omega)
  have hy0 : O[j + k]? = some y := (ho.hi _ (Nat.le_refl _)).symm.trans hy
  have hxl := hv.lim.get hx; have hyl := hu.lim.get hy0
  have t := add3 (c := c) (by omega) hyl hxl
  rw [hb]
  obtain ⟨m', g1, g2⟩ := hA.set hS (by rw [ho.len]; exact hN) (j := j + k) (by rw [ho.len]; omega) (c + nw y + nw x)
  refine wp_ev (a := nw y) (by rw [off4_add]; exact hA.rd hy) (wp_ev (a := nw x) (by exact (hA.out hS hv av).rd hx) (wp_upd (m := m') (by rw [off4_add]; exact g1)
    (wp_pure ⟨(c + nw y + nw x) >>> (32 : Nat), by rw [off4_succ], e1, by rw [shr32, t]; omega, _, g2, (ho.mono (Nat.le_succ k)).set (Nat.lt_succ_self k) _, ?_⟩)))
  rw [seg_set (by rw [ho.len]; omega), val_snoc, seg_len (by rw [ho.len]; omega), seg_succ hy0, val_take_succ hx, two_pow32, shr32]
  exact addb_step hval t rfl

/-! ### The estimate -/

/-- The two highest limbs of the divisor and the three highest of the part of the dividend. -/
structure Tops (W V vt vs u2 u1 u0 : Nat) : Prop where
  ex : ∃ P vl ul, V = (vt * 2 ^ 32 + vs) * P + vl ∧ vl < P ∧ W = ((u2 * 2 ^ 32 + u1) * 2 ^ 32 + u0) * P + ul ∧ ul < P
  vt1 : 2 ^ 31 ≤ vt
  vt2 : vt < 2 ^ 32
  vs1 : vs < 2 ^ 32
  l0 : u0 < 2 ^ 32
  l1 : u1 < 2 ^ 32
  l2 : u2 < 2 ^ 32

theorem Tops.u2_le {W V vt vs u2 u1 u0 : Nat} (h : Tops W V vt vs u2 u1 u0) (hW : W < 2 ^ 32 * V) : u2 ≤ vt := by
  obtain ⟨⟨P, vl, ul, rfl, h2, rfl, h4⟩, -, -, h5, -, -, -⟩ := h
  rcases Nat.lt_or_ge vt u2 with c | c
  · have g1 := Nat.mul_le_mul_right (2 ^ 32 * 2 ^ 32 * P) c
    have g2 : (vs + 1) * (2 ^ 32 * P) ≤ 2 ^ 32 * (2 ^ 32 * P) := Nat.mul_le_mul_right _ h5
    have e1 : (vt + 1) * (2 ^ 32 * 2 ^ 32 * P) = 2 ^ 32 * ((vt * 2 ^ 32) * P) + 2 ^ 32 * (2 ^ 32 * P) := by grind
    have e2 : 2 ^ 32 * ((vt * 2 ^ 32 + vs) * P + vl) = 2 ^ 32 * ((vt * 2 ^ 32) * P) + vs * (2 ^ 32 * P) + 2 ^ 32 * vl := by grind
    have e3 : ((u2 * 2 ^ 32 + u1) * 2 ^ 32 + u0) * P = u2 * (2 ^ 32 * 2 ^ 32 * P) + u1 * (2 ^ 32 * P) + u0 * P := by grind
    have e4 : (vs + 1) * (2 ^ 32 * P) = vs * (2 ^ 32 * P) + 2 ^ 32 * P := by grind
    rw [Nat.succ_eq_add_one, e1] at g1
    rw [e2, e3] at hW
    rw [e4] at g2
    omega
  · exact c

/-- A digit whose product with the highest limb is too large. -/
theorem Tops.above {W V vt vs u2 u1 u0 q : Nat} (h : Tops W V vt vs u2 u1 u0) (hq : u2 * 2 ^ 32 + u1 < (q + 1) * vt) : W < (q + 1) * V := by
  obtain ⟨⟨P, vl, ul, rfl, h2, rfl, h4⟩, -, -, -, h5, -, -⟩ := h
  have g1 := Nat.mul_le_mul_right (2 ^ 32 * P) (Nat.succ_le_of_lt hq)
  have g2 := Nat.mul_le_mul_right P (Nat.succ_le_of_lt h5)
  have e1 : (q + 1) * ((vt * 2 ^ 32 + vs) * P + vl) = (q + 1) * vt * (2 ^ 32 * P) + (q + 1) * (vs * P + vl) := by grind
  have e2 : (u2 * 2 ^ 32 + u1).succ * (2 ^ 32 * P) = (u2 * 2 ^ 32 + u1) * (2 ^ 32 * P) + 2 ^ 32 * P := by grind
  have e3 : ((u2 * 2 ^ 32 + u1) * 2 ^ 32 + u0) * P = (u2 * 2 ^ 32 + u1) * (2 ^ 32 * P) + u0 * P := by grind
  have e4 : (u0 + 1) * P = u0 * P + P := by grind
  rw [Nat.succ_eq_add_one] at g2
  omega

/-- The estimate `q` with the rest `r`, never too small. -/
structure Est (W V vt u2 u1 q r : Nat) : Prop where
  eq : q * vt + r = u2 * 2 ^ 32 + u1
  above : W < (q + 1) * V
  ql : q < 2 ^ 32
  rl : r < 2 ^ 33

/-- The estimate once the second limb of the divisor is taken into account. -/
theorem wp_est {s : St σ} {w v vt vs u2 u1 u0 q r : Nat} (hT : Tops w v vt vs u2 u1 u0) (hE : Est w v vt u2 u1 q r) (loc : W → W → List W)
    {cond : List W → St σ → Option W} {body k : List W → PM σ SR} (hc : ∀ r q s, cond (loc r q) s = some (if r < 4294967296 then 1 else 0))
    (hb : ∀ r q, body (loc r q) = (if q * nw vs ≤ r <<< (32 : Nat) ||| nw u0 then PM.pure (.brk (loc r q)) else PM.pure (.norm (loc r q))).seqS k) (hk : ∀ r q, k (loc r q) = PM.pure (.norm (loc (r + nw vt) (q - 1))))
    {Q : SR → St σ → Prop} (hQ : ∀ c r q, q < 2 ^ 32 → w < (q + 1) * v → q * v ≤ w + v → Q (.norm (loc r (nw q))) ⟨s.mem, c, s.ffi⟩) :
    wp (PM.while cond body (loc (nw r) (nw q))) Q X s := by
  have fin : ∀ {q r}, Est w v vt u2 u1 q r → q * vs ≤ r * 2 ^ 32 + u0 → q * v ≤ w + v := fun {q r} h h2 => by
    obtain ⟨⟨P, vl, ul, e1, e2, e3, e4⟩, t1, -⟩ := hT
    rw [e1, e3]; exact est_ok h.eq h2 e2 (by omega) h.ql
  refine wp_while (fun vs' s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∃ q r, vs' = loc (nw r) (nw q) ∧ Est w v vt u2 u1 q r) ?_ ⟨rfl, rfl, q, r, rfl, hE⟩
  rintro _ ⟨m1, c1, f1⟩ ⟨e1, e2, q, r, rfl, h⟩
  obtain rfl : m1 = s.mem := e1
  obtain rfl : f1 = s.ffi := e2
  have rl := h.rl; have ql := h.ql
  have Tr : (nw r).toNat = r := by simp only [nw, BitVec.toNat_ofNat]; omega
  have T32 : (4294967296 : W).toNat = 2 ^ 32 := rfl
  refine ⟨_, hc _ _ _, fun z => ?_, fun z => ?_⟩
  · have hr : 2 ^ 32 ≤ r := by
      rcases Nat.lt_or_ge r (2 ^ 32) with c | c
      · rw [ite_eq_left (show nw r < 4294967296 by rw [BitVec.lt_def, Tr, T32]; exact c)] at z; exact absurd z (by decide)
      · exact c
    refine hQ c1 _ q ql h.above (fin h ?_)
    have := Nat.mul_le_mul (Nat.le_of_lt ql) (Nat.le_of_lt hT.vs1)
    omega
  have hr : r < 2 ^ 32 := by
    rcases Nat.lt_or_ge r (2 ^ 32) with c | c
    · exact c
    · rw [ite_eq_right (show ¬ nw r < 4294967296 by rw [BitVec.lt_def, Tr, T32]; omega)] at z; exact absurd rfl z
  have E1 : (nw q * nw vs).toNat = q * vs := by
    have := Nat.mul_lt_mul'' ql hT.vs1
    rw [BitVec.toNat_mul, nwT ql, nwT hT.vs1]; omega
  have E2 : (nw r <<< (32 : Nat) ||| nw u0).toNat = 2 ^ 32 * r + u0 := by rw [shl_or (by rw [nwT hT.l0]; exact hT.l0) (by rw [Tr]; omega), Tr, nwT hT.l0]
  rw [hb]
  refine wp_seqS (wp_ite (fun c => wp_pure ?_) fun c => wp_pure ?_)
  · have c : (nw q * nw vs).toNat ≤ (nw r <<< (32 : Nat) ||| nw u0).toNat := c
    rw [E1, E2] at c
    exact hQ _ _ q ql h.above (fin h (by omega))
  · have c : ¬ (nw q * nw vs).toNat ≤ (nw r <<< (32 : Nat) ||| nw u0).toNat := c
    rw [E1, E2] at c
    have q0 : q ≠ 0 := fun e => by rw [e, Nat.zero_mul] at c; omega
    obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have h1 := h.eq; have t2 := hT.vt2
    show wp (k (loc _ _)) _ _ _
    rw [hk]
    refine wp_pure ⟨rfl, rfl, p, r + vt, by rw [nw_pred', show nw r + nw vt = nw (r + vt) from (BitVec.ofNat_add _ _).symm], ?_, ?_, by omega, by omega⟩
    · rw [Nat.add_mul] at h1; omega
    · obtain ⟨⟨P, vl, ul, e1, e2, e3, e4⟩, -⟩ := hT
      rw [e1, e3]; exact est_down h.eq (by omega) e4

/-! ### The loop over the digits -/

theorem uniq_rest {P a b x y : Nat} (h : x + P * a = y + P * b) (hx : x < P) (hy : y < P) : x = y := by
  have := congrArg (· % P) h
  rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

/-- The digit was right. -/
theorem digit0 {P V W q s0 s1 c b u2 t : Nat} (hV : V ≤ P) (h1 : s1 + q * V = s0 + P * (c + b)) (h2 : t + c + b = u2) (hW : W = s0 + P * u2) (ha : W < (q + 1) * V) :
    W = q * V + s1 ∧ s1 < V := by
  have e : P * u2 = P * t + P * (c + b) := by rw [← h2]; grind
  have e2 : (q + 1) * V = q * V + V := by grind
  rcases Nat.eq_zero_or_pos t with c0 | c0
  · rw [c0, Nat.mul_zero] at e; omega
  · have := Nat.mul_le_mul_left P c0; omega

/-- The digit was too large by one. -/
theorem digit1 {P V W q s0 s1 s3 c b c2 u2 t : Nat} (hV : V ≤ P) (h1 : s1 + q * V = s0 + P * (c + b)) (h2 : t + c + b = u2 + 2 ^ 32) (ht : t < 2 ^ 32) (hW : W = s0 + P * u2)
    (hb : q * V ≤ W + V) (hs1 : s1 < P) (hs3 : s3 < P) (h3 : s3 + P * c2 = s1 + V) : ∃ p, q = p + 1 ∧ W = p * V + s3 ∧ s3 < V := by
  have e : P * u2 + P * 2 ^ 32 = P * t + P * (c + b) := by rw [← Nat.mul_add, ← h2]; grind
  have e1 := Nat.mul_le_mul_left P (Nat.succ_le_of_lt ht)
  rw [Nat.mul_succ] at e1
  have h4 : W < q * V := by omega
  have q0 : q ≠ 0 := fun e => by rw [e, Nat.zero_mul] at h4; omega
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  have e2 : (p + 1) * V = p * V + V := by grind
  obtain ⟨R, hR⟩ : ∃ R, W = p * V + R := ⟨W - p * V, by omega⟩
  have : s3 = R := uniq_rest (P := P) (a := c2 + t) (b := 2 ^ 32) (by rw [Nat.mul_add]; omega) hs3 (by omega)
  exact ⟨p, rfl, by rw [this]; exact hR, by omega⟩

theorem seg_keep {O : List Nat} {j k : Nat} (v : Nat) : seg (O.set (j + k) v) j k = seg O j k := by
  rw [seg, List.drop_set, ite_eq_right (by omega), Nat.add_sub_cancel_left, List.take_set_of_le (Nat.le_refl _)]; rfl

theorem take_seg {O : List Nat} {j n : Nat} (h : j + n ≤ O.length) : val (O.take (j + n)) = val (O.take j) + 2 ^ (32 * j) * val (seg O j n) := by
  rw [val_split (O.take (j + n)) j (by rw [List.length_take]; omega), List.take_take, Nat.min_eq_left (Nat.le_add_right _ _), List.drop_take, Nat.add_sub_cancel_left]; rfl

theorem sub8 (p : W) (k : Nat) : p + off4 (k + 2) - 8 = p + off4 k := by
  have : ∀ x : W, x + 4 + 4 - 8 = x := fun x => by bv_omega
  rw [← off4_succ, ← off4_succ, ← BitVec.add_assoc, ← BitVec.add_assoc]; exact this _
theorem sub4 (p : W) (k : Nat) : p + off4 (k + 1) - 4 = p + off4 k := by rw [← off4_succ, ← BitVec.add_assoc, BitVec.add_sub_cancel]

/-- The addresses that the division leaves alone. -/
def KOut (pu pq : W) (N : Nat) (a : W) : Prop := (a.toNat < pu.toNat ∨ pu.toNat + 4 * N ≤ a.toNat) ∧ (a.toNat < pq.toNat ∨ pq.toNat + 4 * N ≤ a.toNat) ∧ a.toNat ≠ 68719478120

/-- The state of the division before the digit `j - 1`. -/
structure KInv (C : Ctx) (s0 s : St σ) (pu pq : W) (N na : Nat) (O0 v : List Nat) (j : Nat) (O Q : List Nat) : Prop where
  ffi : s.ffi = s0.ffi
  same : ∀ a, KOut pu pq N a → s.mem a = s0.mem a
  su : Src C s.mem pu O
  sq : Src C s.mem pq Q
  lu : O.length = na + 1
  lq : Q.length = na - v.length + 1
  eq : val O0 = val (Q.drop j) * 2 ^ (32 * j) * val v + val (O.take (j + v.length))
  rest : val (seg O j v.length) < val v

theorem knuth_eq {A H B32 Pj V tj W q s : Nat} (h : A = H * (Pj * B32) * V + (tj + Pj * W)) (hW : W = q * V + s) : A = (q + B32 * H) * Pj * V + (tj + Pj * s) := by
  subst hW; grind

/-- **`bg_knuth`** -/
theorem bg_knuth_wp (hC : Region.Dom C) {s : St σ} {pu pv pq : W} {N na n : Nat} {O0 v : List Nat} (hU : Slot C pu N) (hQs : Slot C pq N) (hu : Src C s.mem pu O0) (hv : Src C s.mem pv v)
    (lO : O0.length = na + 1) (hN : na + 1 ≤ N) (hl : N < 2 ^ 32) (hn : v.length = n + 2) (hna : v.length ≤ na) {vt x : Nat} (ht : v[n + 1]? = some vt) (hvt : 2 ^ 31 ≤ vt)
    (hx : O0[na]? = some x) (hx31 : x < 2 ^ 31) (a1 : Apt pv v.length pu N) (a2 : Apt pv v.length pq N) (a3 : Apt pu (na + 1) pq N) (a4 : Apt pq (na + 1) pu N)
    (b1 : 68719478128 ≤ pu.toNat) (b2 : 68719478128 ≤ pv.toNat) (b3 : 68719478128 ≤ pq.toNat) :
    wp (Nm.l_bg_knuth C pu (nw na) pv (nw v.length) pq) (fun _ s' => ∃ O Q, KInv C s s' pu pq N na O0 v 0 O Q) X s := by
  show wp (Nm.s_bg_knuth C _ _ _ _ _).1 _ _ _
  dsimp only [Nm.s_bg_knuth]
  simp only [shl_off4]
  obtain ⟨vs, hvs⟩ := get_of (l := v) (j := n) (by omega)
  have vtl := hv.lim.get ht; have vsl := hv.lim.get hvs
  refine wp_ev (a := nw vt) (by rw [hn, sub4]; exact hv.rd ht) (wp_ev (a := nw vs) (by rw [hn, sub8]; exact hv.rd hvs) ?_)
  refine wp_retS (wp_call ((bg_recip_wp (s := s.dec) hvt vtl).imp ?_ fun _ _ _ x => wp_throw x))
  rintro w s1 ⟨e1, e2, rv, rfl, hrv⟩
  refine wp_popS (wp_seqI (fun _ s' => ∃ O Q, KInv C s s' pu pq N na O0 v 0 O Q) ?_ fun _ s' h => wp_pure h)
  -- the divisor
  have eV : val v = (vt * 2 ^ 32 + vs) * 2 ^ (32 * n) + val (v.take n) := by
    have h1 := val_take_succ hvs; have h2 := val_take_succ ht
    rw [show n + 1 + 1 = v.length by omega, List.take_length, h1, two_pow32] at h2
    rw [h2]; grind
  have hVn := val_lt hv.lim
  have hvl := val_lt (hv.lim.take n)
  rw [List.length_take, Nat.min_eq_left (by omega)] at hvl
  have L : ∃ L, L = na - v.length + 1 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ := L
  have eL : nw na - nw v.length + 1 = nw L := by rw [nwSub hna (by omega), hL]; exact (BitVec.ofNat_add _ _).symm
  rw [eL]
  obtain ⟨Q0, lQ0, hQ0⟩ := Arr.any (m := s1.mem) hQs (n := L) (by omega)
  have e1 : s1.mem = s.mem := e1
  let T : List W := [nw rv, nw vs, nw vt, off4 v.length, pu, nw na, pv, nw v.length, pq]
  refine wp_while (fun vs s' => ∃ j O Q, j ≤ L ∧ vs = nw j :: T ∧ KInv C s s' pu pq N na O0 v j O Q) ?_ ⟨L, O0, Q0, Nat.le_refl _, rfl, ?_⟩
  rotate_left
  · refine ⟨e2, fun a _ => congrFun e1 a, by rw [e1]; exact hu, hQ0.src, lO, by rw [lQ0, hL], ?_, ?_⟩
    · rw [List.drop_eq_nil_of_le (by omega), List.take_of_length_le (by omega)]; simp [val]
    · have e : L + (n + 1) = na := by omega
      rw [hn, show n + 2 = n + 1 + 1 from rfl, seg_succ (by rw [e]; exact hx)]
      have g1 := val_lt (l := seg O0 L (n + 1)) ((hu.lim.drop _).take _)
      rw [seg_len (by omega)] at g1
      have g2 := val_take_succ ht
      rw [show n + 1 + 1 = v.length by omega, List.take_length] at g2
      have g3 := Nat.mul_le_mul_left (2 ^ (32 * (n + 1))) (show x + 1 ≤ vt by omega)
      rw [Nat.mul_succ] at g3
      omega
  rintro _ s2 ⟨j, O, Q, hj, rfl, h⟩
  refine ⟨_, rfl, fun z => ?_, fun z => ?_⟩
  · obtain rfl : j = 0 := nw_inj (by omega) (by decide) z
    exact ⟨O, Q, h⟩
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have : j ≠ 0 := fun e => z (by rw [e]; rfl); omega⟩
  have lu := h.lu; have lq := h.lq
  obtain ⟨u0, hu0⟩ := get_of (l := O) (j := j + n) (by omega)
  obtain ⟨u1, hu1⟩ := get_of (l := O) (j := j + (n + 1)) (by omega)
  obtain ⟨u2, hu2⟩ := get_of (l := O) (j := j + (n + 2)) (by omega)
  have l0 := h.su.lim.get hu0; have l1 := h.su.lim.get hu1; have l2 := h.su.lim.get hu2
  obtain ⟨w, hw⟩ : ∃ w, w = val (seg O j (v.length + 1)) := ⟨_, rfl⟩
  have eW0 : w = val (seg O j v.length) + 2 ^ (32 * v.length) * u2 := by rw [hw]; exact seg_succ (by rw [hn]; exact hu2)
  have hT : Tops w (val v) vt vs u2 u1 u0 := by
    refine ⟨⟨2 ^ (32 * n), val (v.take n), val (seg O j n), eV, hvl, ?_, ?_⟩, hvt, vtl, vsl, l0, l1, l2⟩
    · rw [eW0, hn, show n + 2 = n + 1 + 1 from rfl, seg_succ hu1, seg_succ hu0, two_pow32, two_pow32]; grind
    · have := val_lt (l := seg O j n) ((h.su.lim.drop _).take _)
      rwa [seg_len (by omega)] at this
  have hWB : w < 2 ^ 32 * val v := by
    obtain ⟨y, hy⟩ := get_of (l := O) (j := j) (by omega)
    have := h.su.lim.get hy
    have r := h.rest
    rw [hw, seg_head hy]; omega
  have u2le := hT.u2_le hWB
  have eTake : val (O.take (j + 1 + v.length)) = val (O.take j) + 2 ^ (32 * j) * w := by
    rw [hw, show j + 1 + v.length = j + (v.length + 1) by omega]; exact take_seg (by omega)
  simp only [T, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, nw_pred', shl_off4]
  have ad2 : pu + off4 j + off4 v.length = pu + off4 (j + (n + 2)) := by rw [off4_add, hn]
  have ad1 : pu + off4 j + off4 v.length - 4 = pu + off4 (j + (n + 1)) := by rw [ad2]; exact sub4 _ _
  have ad0 : pu + off4 j + off4 v.length - 8 = pu + off4 (j + n) := by rw [ad2]; exact sub8 _ _
  refine wp_ev (a := nw u2) (by rw [ad2]; exact h.su.rd hu2) (wp_ev (a := nw u1) (by rw [ad1]; exact h.su.rd hu1) (wp_ev (a := nw u0) (by rw [ad0]; exact h.su.rd hu0) (wp_popS ?_)))
  let R : List W := [nw u0, nw u1, nw u2, pu + off4 j, nw j, nw rv, nw vs, nw vt, off4 v.length, pu, nw na, pv, nw v.length, pq]
  -- the first estimate
  refine wp_seqI (fun vs' s' => s' = s2.dec ∧ ∃ q r, vs' = nw r :: nw q :: R ∧ Est w (val v) vt u2 u1 q r) ?_ ?_
  · refine wp_ite (fun c => wp_popS ?_) fun c => wp_pure ⟨rfl, 2 ^ 32 - 1, u1 + vt, ?_, ?_⟩
    · have c : (nw u2).toNat < (nw vt).toNat := c
      rw [nwT l2, nwT vtl] at c
      obtain ⟨q, hq⟩ : ∃ q, q = nw rv * nw u2 + (nw u2 <<< (32 : Nat) ||| nw u1) := ⟨_, rfl⟩
      rw [← hq]
      obtain ⟨q1, hq1⟩ : ∃ q1, q1 = q >>> (32 : Nat) + 1 &&& 4294967295 := ⟨_, rfl⟩
      rw [← hq1]
      obtain ⟨r, hr⟩ : ∃ r, r = nw u1 - q1 * nw vt &&& 4294967295 := ⟨_, rfl⟩
      rw [← hr]
      refine wp_seqI (fun vs' s' => s' = s2.dec ∧ ∃ q2 r2, vs' = q :: r2 :: q2 :: R ∧ ((q &&& 4294967295 < r ∧ q2 = q1 - 1 &&& 4294967295 ∧ r2 = r + nw vt &&& 4294967295) ∨
        (¬ q &&& 4294967295 < r ∧ q2 = q1 ∧ r2 = r))) (wp_ite (fun c => wp_pure ⟨rfl, _, _, rfl, .inl ⟨c, rfl, rfl⟩⟩) fun c => wp_pure ⟨rfl, _, _, rfl, .inr ⟨c, rfl, rfl⟩⟩) ?_
      rintro _ _ ⟨rfl, q2, r2, rfl, hc⟩
      obtain ⟨g1, g2⟩ := digW hrv c l1 hq hq1 hr hc
      have mk : ∀ {q' r'}, Dig vt u2 u1 q' r' → Est w (val v) vt u2 u1 q' r' := fun {q' r'} hd => by
        obtain ⟨d1, d2, d3⟩ := hd
        exact ⟨d1, hT.above (by rw [Nat.add_mul]; omega), d3, by omega⟩
      refine wp_ite (fun c => ?_) fun c => ?_
      · obtain ⟨q', r', a1, a2, a3⟩ := g1 c
        exact wp_pure ⟨rfl, q', r', by rw [← a1, ← a2]; rfl, mk a3⟩
      · obtain ⟨q', r', a1, a2, a3⟩ := g2 c
        exact wp_pure ⟨rfl, q', r', by rw [← a1, ← a2]; rfl, mk a3⟩
    · rw [show nw (u1 + vt) = nw u1 + nw vt from BitVec.ofNat_add _ _]; rfl
    · have c : ¬ (nw u2).toNat < (nw vt).toNat := c
      rw [nwT l2, nwT vtl] at c
      obtain rfl : u2 = vt := by omega
      exact ⟨by omega, by rw [show 2 ^ 32 - 1 + 1 = 2 ^ 32 from rfl]; exact hWB, by decide, by omega⟩
  rintro _ _ ⟨rfl, q, r, rfl, hE⟩
  -- the second limb of the divisor
  refine wp_seqI (Q := popQ _ _) (fun vs' s' => s'.mem = s2.mem ∧ s'.ffi = s2.ffi ∧ ∃ r q, vs' = r :: nw q :: R ∧ q < 2 ^ 32 ∧ w < (q + 1) * val v ∧ q * val v ≤ w + val v) ?_ ?_
  · exact wp_est (s := s2.dec) hT hE (fun r q => r :: q :: R) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun c r q g1 g2 g3 => ⟨rfl, rfl, r, q, rfl, g1, g2, g3⟩
  clear hE
  rintro _ s3 ⟨f1, f2, r, q, rfl, ql, above, below⟩
  have hvK : ∀ {m : W → W}, (∀ a, KOut pu pq N a → m a = s.mem a) → Src C m pv v := fun {m} hm => hv.congr fun a a1' a2' a3' => ld32_congr a1' (by
    have := align8_toNat a
    have hU8 := hU.al; have hQ8 := hQs.al
    refine hm _ ?_
    unfold Apt at a1 a2; unfold KOut; omega)
  have su3 : Src C s3.mem pu O := by rw [f1]; exact h.su
  have same3 : ∀ a, KOut pu pq N a → s3.mem a = s.mem a := by rw [f1]; exact h.same
  refine wp_popS (wp_seqI (Q := popQ _ (popQ _ _)) (fun vs' s' => ∃ O' b c, vs' = off4 v.length :: b :: c :: r :: nw q :: R ∧ s'.ffi = s3.ffi ∧ Arr C s3.mem s'.mem pu N O' ∧ Only O O' j v.length ∧ b.toNat ≤ 1 ∧ c.toNat < 2 ^ 32 ∧
    val (seg O' j v.length) + q * val v = val (seg O j v.length) + 2 ^ (32 * v.length) * (c.toNat + b.toNat)) ?_ ?_)
  · exact wp_msub (s := s3) hU su3 (hvK same3) (by omega) (by omega) hl a1 ql (fun k b c => k :: b :: c :: r :: nw q :: R) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)
      fun s' O' b c g1 g2 g3 g4 g5 g6 => ⟨O', b, c, rfl, g1, g2, g3, g4, g5, g6⟩
  rintro _ s4 ⟨O1, b, c, rfl, f3, hA1, ho1, hb1, hc1, hsub⟩
  have lo1 := ho1.len
  obtain ⟨t, ht'⟩ : ∃ t, t = nw u2 - c - b := ⟨_, rfl⟩
  obtain ⟨t1, t2⟩ := sub_word (bw := b) l2 hc1 hb1
  rw [nw_self c, ← ht'] at t1 t2
  simp only [R, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ, ← ht']
  obtain ⟨m5, g1, g2⟩ := hA1.set hU (by omega) (j := j + v.length) (by omega) t
  have hts : t.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  refine wp_upd (m := m5) (by rw [off4_add]; exact g1) (wp_popS ?_)
  have seg1 : (seg O1 j v.length).length = v.length := seg_len (by omega)
  have hs1 := val_lt (l := seg O1 j v.length) ((hA1.src.lim.drop _).take _)
  rw [seg1] at hs1
  -- the digit and the rest are right in the end
  refine wp_seqI (Q := popQ _ (popQ _ (popQ _ _))) (fun vs' s' => ∃ t b c r q' O', vs' = t :: off4 v.length :: b :: c :: r :: nw q' :: R ∧ s'.ffi = s3.ffi ∧ Src C s'.mem pu O' ∧ (∀ a, KOut pu pq N a → s'.mem a = s3.mem a) ∧
    (∀ a, pq.toNat ≤ a.toNat → a.toNat < pq.toNat + 4 * N → s'.mem a = s3.mem a) ∧ O'.length = O.length ∧ O'.take j = O.take j ∧ q' < 2 ^ 32 ∧ w = q' * val v + val (seg O' j v.length) ∧ val (seg O' j v.length) < val v) ?_ ?_
  · have hUq : ∀ a : W, pq.toNat ≤ a.toNat → a.toNat < pq.toNat + 4 * N → a.toNat < pu.toNat ∨ pu.toNat + 4 * N ≤ a.toNat := fun a h1 h2 => by unfold Apt at a3 a4; omega
    refine wp_ite (fun z => wp_pure ⟨t, b, c, r, q, _, rfl, f3, g2.src, fun a ha => g2.same a ha.1, fun a h1 h2 => g2.same a (hUq a h1 h2), by rw [List.length_set, lo1], ?_, ql, ?_⟩) fun z => ?_
    · rw [List.take_set_of_le (Nat.le_add_right _ _)]; exact ho1.lo
    · rw [z] at t2
      rw [seg_keep]
      exact digit0 (Nat.le_of_lt hVn) hsub (by simpa using t2) eW0 above
    · have hb' : (t >>> (63 : Nat)).toNat = 1 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp t1 with e | e
        · exact absurd (BitVec.eq_of_toNat_eq e) z
        · exact e
      rw [hb'] at t2
      have hd : C.dom 68719478120 = true := hC.glob _ (by decide) (by decide) (by decide)
      refine wp_ev (a := m5 68719478120) (by show ld64 C m5 _ = _; rw [ld64, ite_eq_left hd]) (wp_st64 hd ?_)
      obtain ⟨m6, hm6⟩ : ∃ m6, m6 = upd1 m5 68719478120 (m5 68719478120 + 1) := ⟨_, rfl⟩
      rw [← hm6]
      have m6e : ∀ a : W, a.toNat ≠ 68719478120 → m6 a = m5 a := fun a ha => by rw [hm6]; exact upd1_ne _ _ (ne_of_toNat ha)
      have su6 : Src C m6 pu (O1.set (j + v.length) (t.toNat % 2 ^ 32)) := g2.src.congr fun a h1 h2 h3 => ld32_congr h1 (m6e _ (by have := align8_toNat a; omega))
      have lo2 : (O1.set (j + v.length) (t.toNat % 2 ^ 32)).length = na + 1 := by rw [List.length_set]; omega
      have K6 : ∀ a, KOut pu pq N a → m6 a = s3.mem a := fun a ha => (m6e a ha.2.2).trans (g2.same a ha.1)
      refine wp_seqI (fun vs' s' => ∃ O' c2, vs' = t :: off4 v.length :: b :: c2 :: r :: (nw q - 1) :: R ∧ s'.ffi = s3.ffi ∧ Arr C m6 s'.mem pu N O' ∧ Only (O1.set (j + v.length) (t.toNat % 2 ^ 32)) O' j v.length ∧ c2.toNat ≤ 1 ∧
        val (seg O' j v.length) + 2 ^ (32 * v.length) * c2.toNat = val (seg (O1.set (j + v.length) (t.toNat % 2 ^ 32)) j v.length) + val v) ?_ ?_
      · have q1 : j + v.length ≤ (O1.set (j + v.length) (t.toNat % 2 ^ 32)).length := by rw [lo2]; omega
        have q2 : (O1.set (j + v.length) (t.toNat % 2 ^ 32)).length ≤ N := by rw [lo2]; exact hN
        refine wp_addb (s := ⟨m6, s4.clock, s4.ffi⟩) hU su6 (hvK fun a ha => (K6 a ha).trans (same3 a ha)) q1 q2 hl a1 (fun k c => t :: k :: b :: c :: r :: (nw q - 1) :: R) ?_ ?_ ?_
        · exact fun _ _ _ => rfl
        · exact fun _ _ => rfl
        · exact fun s' O' c g1 g2 g3 g4 g5 => ⟨O', c, rfl, g1.trans f3, g2, g3, g4, g5⟩
      rintro _ s7 ⟨O3, c2, rfl, f4, hA3, ho3, hc2, hadd⟩
      rw [seg_keep] at hadd
      have lo3 := ho3.len
      rw [lo2] at lo3
      have hs3 := val_lt (l := seg O3 j v.length) ((hA3.src.lim.drop _).take _)
      rw [seg_len (by omega)] at hs3
      obtain ⟨p, rfl, hW, hR⟩ := digit1 (Nat.le_of_lt hVn) hsub t2 hts eW0 below hs1 hs3 hadd
      simp only [R, List.getD_cons_zero, List.getD_cons_succ, off4_add]
      obtain ⟨y, hy⟩ := get_of (l := O3) (j := j + v.length) (by omega)
      obtain ⟨m8, g3, g4⟩ := hA3.set hU (by omega) (j := j + v.length) (by omega) (nw y + c2)
      refine wp_ev (a := nw y) (by exact hA3.rd hy) (wp_upd (m := m8) (by exact g3) (wp_pure ⟨t, b, c2, r, p, _, by rw [nw_pred'], f4, g4.src, fun a ha => (g4.same a ha.1).trans (K6 a ha),
        fun a h1 h2 => (g4.same a (hUq a h1 h2)).trans ((m6e a (by omega)).trans (g2.same a (hUq a h1 h2))), by rw [List.length_set]; omega, ?_, by omega, ?_⟩))
      · rw [List.take_set_of_le (Nat.le_add_right _ _), ho3.lo, List.take_set_of_le (Nat.le_add_right _ _)]; exact ho1.lo
      · rw [seg_keep]; exact ⟨hW, hR⟩
  rintro _ s8 ⟨t, b, c, r, q', O', rfl, f5, su8, same8, sq8, lo8, tk8, ql8, hW8, hR8⟩
  have sQ : Src C s8.mem pq Q := h.sq.congr fun a h1 h2 h3 => ld32_congr h1 (by
    have := align8_toNat a
    have hQ8 := hQs.al
    rw [sq8 _ (by omega) (by omega), f1])
  obtain ⟨m9, g3, g4⟩ := Arr.set hQs (m0 := s8.mem) ⟨sQ, fun _ _ => rfl⟩ (by omega) (j := j) (by omega) (nw q')
  rw [nwT ql8, Nat.mod_eq_of_lt ql8] at g4
  simp only [R, List.getD_cons_zero, List.getD_cons_succ, shl_off4]
  refine wp_upd (m := m9) (by exact g3) (wp_pure ⟨j, O', Q.set j q', by omega, rfl, ?_⟩)
  refine ⟨f5.trans (f2.trans h.ffi), fun a ha => (g4.same a ha.2.1).trans ((same8 a ha).trans (same3 a ha)), ?_, g4.src, by omega, by rw [List.length_set]; exact lq, ?_, hR8⟩
  · exact g4.out hQs su8 (by rw [lo8, lu]; exact a3)
  · have eD : val ((Q.set j q').drop j) = q' + 2 ^ 32 * val (Q.drop (j + 1)) := by rw [drop_set (by omega)]; rfl
    have hq := h.eq
    rw [eTake, two_pow32] at hq
    rw [eD, take_seg (by omega), tk8]
    exact knuth_eq hq hW8

end ConPanqueque.Lift.Big
#print axioms ConPanqueque.Lift.Big.bg_knuth_wp
