import ConPanqueque.Lift.Trial.BigArr

/-!
# Trial: copies, sums, differences and comparisons of limb arrays

`bg_copy`, `bg_add_raw`, `bg_sub_raw`, `bg_cmp_raw`.
-/

namespace ConPanqueque.Lift.Big
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_toNat slot4_succ align8_toNat ld32_congr addK ne_of_toNat relName lo32_small)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The array at `p` of `n` limbs lies apart from the area. -/
def Apt (p : W) (n : Nat) (d : W) (N : Nat) : Prop := p.toNat + 4 * n ≤ d.toNat ∨ d.toNat + 4 * N + 4 ≤ p.toNat

theorem nwT {n : Nat} (h : n < 2 ^ 32) : (nw n).toNat = n := nw_toNat h

theorem shr32 (c : W) : (c >>> (32 : Nat)).toNat = c.toNat / 2 ^ 32 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem add3 {c : W} {x y : Nat} (hc : c.toNat < 2 ^ 63) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : (c + nw x + nw y).toNat = c.toNat + x + y := by
  rw [BitVec.toNat_add, BitVec.toNat_add, nwT hx, nwT hy]; omega

theorem get_of {l : List Nat} {j : Nat} (h : j < l.length) : ∃ x, l[j]? = some x := ⟨_, List.getElem?_eq_getElem h⟩

theorem bg_copy_wp {s : St σ} {p d : W} {N : Nat} {l : List Nat} (hS : Slot C d N) (h : Src C s.mem p l) (hN : l.length ≤ N) (hl : l.length < 2 ^ 32) (ap : Apt p l.length d N) :
    wp (Nm.l_bg_copy C p d (nw l.length)) (fun _ s' => s'.ffi = s.ffi ∧ Arr C s.mem s'.mem d N l) X s := by
  show wp (Nm.s_bg_copy C _ _ _).1 _ _ _
  dsimp only [Nm.s_bg_copy]
  rw [shl_off4]
  refine wp_retS (wp_seqI (fun _ s' => s'.ffi = s.ffi ∧ Arr C s.mem s'.mem d N l) ?_ fun vs s' q => wp_pure q)
  refine wp_up (n := l.length) (lo := 0) (fun k _ => [off4 l.length, off4 k, p, d, nw l.length]) (fun k _ s' => s'.ffi = s.ffi ∧ Arr C s.mem s'.mem d N (l.take k))
    (by omega) (fun k c s => rfl) ?_ (fun c s' q => by rw [List.take_length] at q; exact q) (Nat.zero_le _) (c0 := 0) ⟨rfl, by rw [List.take_zero]; exact .start hS⟩
  rintro k _ s1 hk ⟨e1, ha⟩
  obtain ⟨x, hx⟩ := get_of hk
  have ls := ha.out hS h ap
  have e : (l.take k).length = k := by rw [List.length_take]; omega
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  refine wp_ev (a := nw x) (by exact ls.rd hx) ?_
  obtain ⟨m', g1, g2⟩ := ha.push hS (by omega) (nw x)
  rw [e] at g1
  refine wp_upd (m := m') (by exact g1) (wp_pure ⟨0, ?_, e1, ?_⟩)
  · show [off4 l.length, off4 k + 4, p, d, nw l.length] = _
    rw [off4_succ]
  · rw [List.take_add_one, hx]; rwa [nwT (h.lim.get hx), Nat.mod_eq_of_lt (h.lim.get hx)] at g2

theorem two_pow32 (k : Nat) : 2 ^ (32 * (k + 1)) = 2 ^ (32 * k) * 2 ^ 32 := by rw [Nat.mul_add, Nat.pow_add]

/-- **`bg_add_raw`**: the sum. -/
theorem bg_add_raw_wp {s : St σ} {pa pb pr : W} {N : Nat} {a b : List Nat} (hS : Slot C pr N) (ha : Src C s.mem pa a) (hb : Src C s.mem pb b)
    (hab : b.length ≤ a.length) (hN : a.length + 1 ≤ N) (hl : N < 2 ^ 32) (aa : Apt pa a.length pr N) (ab : Apt pb b.length pr N) :
    wp (Nm.l_bg_add_raw C pa (nw a.length) pb (nw b.length) pr) (fun w s' => s'.ffi = s.ffi ∧ ∃ out, Arr C s.mem s'.mem pr N out ∧ w = nw out.length ∧
      out.length ≤ a.length + 1 ∧ val out = val a + val b) X s := by
  show wp (Nm.s_bg_add_raw C _ _ _ _ _).1 _ _ _
  dsimp only [Nm.s_bg_add_raw]
  simp only [shl_off4]
  let J : Nat → W → St σ → Prop := fun k c s' => s'.ffi = s.ffi ∧ ∃ out, out.length = k ∧ Arr C s.mem s'.mem pr N out ∧ c.toNat ≤ 1 ∧
    val out + 2 ^ (32 * k) * c.toNat = val (a.take k) + val (b.take k)
  let loc : Nat → W → List W := fun k c => [off4 a.length, off4 b.length, off4 k, c, pa, nw a.length, pb, nw b.length, pr]
  refine wp_retS (wp_seqI (fun vs s' => ∃ c, vs = loc b.length c ∧ J b.length c s') ?_ ?_)
  · refine wp_up (n := b.length) (lo := 0) loc J (by omega) (fun k c s => rfl) ?_ (fun c s' q => ⟨c, rfl, q⟩) (Nat.zero_le _) (c0 := 0)
      ⟨rfl, [], rfl, .start hS, by decide, by simp [val]⟩
    rintro k c s1 hk ⟨e1, out, e, hA, hc, hv⟩
    subst e
    obtain ⟨x, hx⟩ := get_of (Nat.lt_of_lt_of_le hk hab)
    obtain ⟨y, hy⟩ := get_of hk
    simp only [loc, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
    refine wp_ev (a := nw x) (by exact (hA.out hS ha aa).rd hx) (wp_ev (a := nw y) (by exact (hA.out hS hb ab).rd hy) ?_)
    obtain ⟨m', g1, g2⟩ := hA.push hS (by omega) (c + nw x + nw y)
    have hx' := ha.lim.get hx; have hy' := hb.lim.get hy
    have t := add3 (c := c) (by omega) hx' hy'
    refine wp_upd (m := m') (by exact g1) (wp_pure ⟨(c + nw x + nw y) >>> (32 : Nat), ?_, e1, _, List.length_append, g2, ?_, ?_⟩)
    · rw [off4_succ]
    · rw [shr32, t]; omega
    · rw [shr32, t, val_snoc, two_pow32, val_take_succ hx, val_take_succ hy]
      exact add_step hv
  rintro vs s1 ⟨c, rfl, hJ⟩
  refine wp_seqI (fun vs s' => ∃ c, vs = loc a.length c ∧ J a.length c s') ?_ ?_
  · refine wp_up (n := a.length) (lo := b.length) loc (fun k c s => b.length ≤ k ∧ J k c s) (by omega) (fun k c s => rfl) ?_ (fun c s' q => ⟨c, rfl, q.2⟩) hab ⟨Nat.le_refl _, hJ⟩
    rintro k c s1 hk ⟨hkb, e1, out, e, hA, hc, hv⟩
    subst e
    obtain ⟨x, hx⟩ := get_of hk
    simp only [loc, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
    refine wp_ev (a := nw x) (by exact (hA.out hS ha aa).rd hx) ?_
    obtain ⟨m', g1, g2⟩ := hA.push hS (by omega) (c + nw x)
    have hx' := ha.lim.get hx
    have t : (c + nw x).toNat = c.toNat + x := by rw [BitVec.toNat_add, nwT hx']; omega
    refine wp_upd (m := m') (by exact g1) (wp_pure ⟨(c + nw x) >>> (32 : Nat), ?_, Nat.le_succ_of_le hkb, e1, _, List.length_append, g2, ?_, ?_⟩)
    · rw [off4_succ]
    · rw [shr32, t]; omega
    · have h1 := add_step (P := 2 ^ (32 * out.length)) (x := x) (y := 0) hv
      rw [shr32, t, val_snoc, two_pow32, val_take_succ hx, List.take_of_length_le (Nat.le_succ_of_le hkb)]
      rw [List.take_of_length_le hkb] at h1
      simpa using h1
  rintro vs s2 ⟨c, rfl, e1, out, e, hA, hc, hv⟩
  rw [List.take_length, List.take_of_length_le hab] at hv
  simp only [loc, List.getD_cons_zero, List.getD_cons_succ]
  refine wp_ite (fun z => wp_pure ⟨e1, out, hA, by rw [e], by omega, ?_⟩) fun z => ?_
  · have : c = 0 := z
    rw [this] at hv; simpa using hv
  · have hc1 : c.toNat = 1 := by
      have : c.toNat ≠ 0 := fun q => z (BitVec.eq_of_toNat_eq q)
      omega
    obtain ⟨m', g1, g2⟩ := hA.push hS (by omega) c
    rw [hc1] at g2 hv
    refine wp_upd (m := m') (by rw [e] at g1; exact g1) (wp_pure ⟨e1, _, g2, ?_, ?_, ?_⟩)
    · rw [List.length_append, e]; exact (BitVec.ofNat_add _ _).symm
    · rw [List.length_append, e]; exact Nat.le_refl _
    · rw [val_snoc, e]; simpa using hv

/-! ### Differences -/

/-- One digit of a difference, with the borrow. -/
theorem sub_word {bw : W} {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (hb : bw.toNat ≤ 1) :
    ((nw x - nw y - bw) >>> (63 : Nat)).toNat ≤ 1 ∧
    (nw x - nw y - bw).toNat % 2 ^ 32 + y + bw.toNat = x + 2 ^ 32 * ((nw x - nw y - bw) >>> (63 : Nat)).toNat := by
  have e : (nw x - nw y - bw).toNat = if y + bw.toNat ≤ x then x - y - bw.toNat else 2 ^ 64 + x - y - bw.toNat := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub, nwT hx, nwT hy]
    split <;> omega
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, e]
  split <;> omega

theorem sub_step {P o d x y w w' va vb : Nat} (h : o + vb = va + P * w) (h1 : d + y + w = x + 2 ^ 32 * w') :
    (o + P * d) + (vb + P * y) = (va + P * x) + P * 2 ^ 32 * w' := by
  have e : P * (d + y + w) = P * (x + 2 ^ 32 * w') := by rw [h1]
  grind

/-- **`bg_sub_raw`**: the difference, without zero limbs at the top. -/
theorem bg_sub_raw_wp {s : St σ} {pa pb pr : W} {N : Nat} {a b : List Nat} (hS : Slot C pr N) (ha : Src C s.mem pa a) (hb : Src C s.mem pb b)
    (hab : b.length ≤ a.length) (hN : a.length ≤ N) (hl : N < 2 ^ 32) (aa : Apt pa a.length pr N) (ab : Apt pb b.length pr N) (hle : val b ≤ val a) :
    wp (Nm.l_bg_sub_raw C pa (nw a.length) pb (nw b.length) pr) (fun w s' => s'.ffi = s.ffi ∧ ∃ out, (∃ n, n ≤ out.length ∧ w = nw n ∧
      Top (out.take n) ∧ val (out.take n) = val a - val b) ∧ Arr C s.mem s'.mem pr N out ∧ out.length = a.length) X s := by
  show wp (Nm.s_bg_sub_raw C _ _ _ _ _).1 _ _ _
  dsimp only [Nm.s_bg_sub_raw]
  simp only [shl_off4]
  let J : Nat → W → St σ → Prop := fun k c s' => s'.ffi = s.ffi ∧ ∃ out, out.length = k ∧ Arr C s.mem s'.mem pr N out ∧ c.toNat ≤ 1 ∧
    val out + val (b.take k) = val (a.take k) + 2 ^ (32 * k) * c.toNat
  let loc : Nat → W → List W := fun k c => [off4 a.length, off4 b.length, off4 k, c, pa, nw a.length, pb, nw b.length, pr]
  refine wp_retS (wp_seqI (fun vs s' => ∃ c, vs = loc b.length c ∧ J b.length c s') ?_ ?_)
  · refine wp_up (n := b.length) (lo := 0) loc J (by omega) (fun k c s => rfl) ?_ (fun c s' q => ⟨c, rfl, q⟩) (Nat.zero_le _) (c0 := 0)
      ⟨rfl, [], rfl, .start hS, by decide, by simp [val]⟩
    rintro k c s1 hk ⟨e1, out, e, hA, hc, hv⟩
    subst e
    obtain ⟨x, hx⟩ := get_of (Nat.lt_of_lt_of_le hk hab)
    obtain ⟨y, hy⟩ := get_of hk
    simp only [loc, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
    refine wp_ev (a := nw x) (by exact (hA.out hS ha aa).rd hx) (wp_ev (a := nw y) (by exact (hA.out hS hb ab).rd hy) ?_)
    obtain ⟨m', g1, g2⟩ := hA.push hS (by omega) (nw x - nw y - c)
    obtain ⟨t1, t2⟩ := sub_word (ha.lim.get hx) (hb.lim.get hy) hc
    refine wp_upd (m := m') (by exact g1) (wp_pure ⟨(nw x - nw y - c) >>> (63 : Nat), ?_, e1, _, List.length_append, g2, t1, ?_⟩)
    · rw [off4_succ]
    · rw [val_snoc, two_pow32, val_take_succ hx, val_take_succ hy]
      exact sub_step hv t2
  rintro vs s1 ⟨c, rfl, hJ⟩
  refine wp_seqI (fun vs s' => ∃ c, vs = loc a.length c ∧ J a.length c s') ?_ ?_
  · refine wp_up (n := a.length) (lo := b.length) loc (fun k c s => b.length ≤ k ∧ J k c s) (by omega) (fun k c s => rfl) ?_ (fun c s' q => ⟨c, rfl, q.2⟩) hab ⟨Nat.le_refl _, hJ⟩
    rintro k c s1 hk ⟨hkb, e1, out, e, hA, hc, hv⟩
    subst e
    obtain ⟨x, hx⟩ := get_of hk
    simp only [loc, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
    refine wp_ev (a := nw x) (by exact (hA.out hS ha aa).rd hx) ?_
    obtain ⟨m', g1, g2⟩ := hA.push hS (by omega) (nw x - c)
    obtain ⟨t1, t2⟩ := sub_word (y := 0) (ha.lim.get hx) (by decide) hc
    rw [show nw x - nw 0 = nw x from BitVec.sub_zero _] at t1 t2
    refine wp_upd (m := m') (by exact g1) (wp_pure ⟨(nw x - c) >>> (63 : Nat), ?_, Nat.le_succ_of_le hkb, e1, _, List.length_append, g2, t1, ?_⟩)
    · rw [off4_succ]
    · have h1 := sub_step hv t2
      rw [List.take_of_length_le hkb] at h1
      rw [val_snoc, two_pow32, val_take_succ hx, List.take_of_length_le (Nat.le_succ_of_le hkb)]
      simpa using h1
  rintro vs ⟨m2, c2, f2⟩ ⟨c, rfl, e1, out, e, hA, hc, hv⟩
  have hA : Arr C s.mem m2 pr N out := hA
  rw [List.take_length, List.take_of_length_le hab] at hv
  have hvo := val_lt hA.src.lim
  rw [e] at hvo
  have hc0 : c.toNat = 0 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with q | q
    · exact q
    · rw [q] at hv; omega
  rw [hc0] at hv
  simp only [loc, List.getD_cons_zero, List.getD_cons_succ]
  refine wp_popS (wp_seqI (fun vs s' => s'.mem = m2 ∧ s'.ffi = f2 ∧ ∃ n, n ≤ out.length ∧ vs.getD 0 0 = nw n ∧ Top (out.take n) ∧ val (out.take n) = val out) ?_ ?_)
  · refine wp_strip hA.src (n := a.length) (by omega) (by omega) (fun w => [w, off4 a.length, off4 b.length, off4 a.length, c, pa, nw a.length, pb, nw b.length, pr])
      (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) fun n' c' h1 h2 h3 => ⟨rfl, rfl, n', by omega, rfl, h2, ?_⟩
    rw [h3, ← e, List.take_length]
  · rintro vs ⟨m3, c3, f3⟩ ⟨q1, q2, n, h1, h2, h3, h4⟩
    obtain rfl : m3 = m2 := q1
    obtain rfl : f3 = f2 := q2
    exact wp_pure ⟨e1, out, ⟨n, h1, h2, h3, by rw [h4]; simp at hv; omega⟩, hA, e⟩

/-! ### The comparison -/

/-- 0: less, 1: equal, 2: greater. -/
def cmpW (a b : Nat) : W := if a < b then 0 else if a = b then 1 else 2

theorem cmpW_lt {a b : Nat} (h : a < b) : cmpW a b = 0 := ite_eq_left h
theorem cmpW_gt {a b : Nat} (h : b < a) : cmpW a b = 2 := by unfold cmpW; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
theorem cmpW_eq {a b : Nat} (h : a = b) : cmpW a b = 1 := by unfold cmpW; rw [ite_eq_right (by omega), ite_eq_left h]

theorem top_lt {P u v x y U V : Nat} (hu : u < P) (h : x < y) : u + P * (x + 2 ^ 32 * U) < v + P * (y + 2 ^ 32 * U) + V := by
  have := Nat.mul_le_mul_left P (show x + 2 ^ 32 * U + 1 ≤ y + 2 ^ 32 * U by omega)
  rw [Nat.mul_succ] at this; omega

theorem val_drop {l : List Nat} {k x : Nat} (hx : l[k]? = some x) : val (l.drop k) = x + 2 ^ 32 * val (l.drop (k + 1)) := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  rw [List.drop_eq_getElem_cons hk, val]

/-- **`bg_cmp_raw`** compares the values. -/
theorem bg_cmp_raw_wp {s : St σ} {pa pb : W} {a b : List Nat} (ha : Src C s.mem pa a) (hb : Src C s.mem pb b) (la : a.length < 2 ^ 32) (lb : b.length < 2 ^ 32)
    (ta : Top a) (tb : Top b) : wp (Nm.l_bg_cmp_raw C pa (nw a.length) pb (nw b.length)) (fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ w = cmpW (val a) (val b)) X s := by
  show wp (Nm.s_bg_cmp_raw C _ _ _ _).1 _ _ _
  dsimp only [Nm.s_bg_cmp_raw]
  simp only [shl_off4]
  refine wp_ite (fun q => ?_) fun q => ?_
  · refine wp_ite (fun z => wp_pure ⟨rfl, rfl, ?_⟩) fun z => wp_pure ⟨rfl, rfl, ?_⟩
    · have z : (nw a.length).toNat < (nw b.length).toNat := z
      rw [nwT la, nwT lb] at z
      exact (cmpW_lt (tb.len ha.lim z)).symm
    · have z : ¬ (nw a.length).toNat < (nw b.length).toNat := z
      have : a.length ≠ b.length := fun e => q (by rw [e])
      rw [nwT la, nwT lb] at z
      exact (cmpW_gt (ta.len hb.lim (by omega))).symm
  have hl : a.length = b.length := by
    have q : nw a.length = nw b.length := Decidable.of_not_not q
    exact nw_inj la lb q
  refine wp_retS (wp_seqI (Q := retQ _) (fun _ s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ val a = val b) ?_ ?_)
  · refine wp_down (n := a.length) (fun k _ => [off4 k, pa, nw a.length, pb, nw b.length])
      (fun k _ s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ k ≤ a.length ∧ val (a.drop k) = val (b.drop k)) (by omega) (fun _ _ _ => rfl) ?_
      (fun _ s' q => ⟨q.1, q.2.1, q.2.2.2⟩) (c0 := 0) ⟨rfl, rfl, Nat.le_refl _, by rw [List.drop_length, hl, List.drop_length]⟩
    rintro k _ s1 hk ⟨e1, e2, hk1, hv⟩
    obtain ⟨x, hx⟩ := get_of hk
    obtain ⟨y, hy⟩ := get_of (l := b) (j := k) (by omega)
    have x1 := ha.lim.get hx; have y1 := hb.lim.get hy
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, off4_pred]
    have e1' : s1.dec.mem = s.mem := e1
    refine wp_ev (a := nw x) (by rw [e1']; exact ha.rd hx) (wp_ev (a := nw y) (by rw [e1']; exact hb.rd hy) ?_)
    have va := val_split a k (by omega); have vb := val_split b k (by omega)
    rw [val_drop hx] at va; rw [val_drop hy] at vb
    have ua := val_lt (ha.lim.take k); have ub := val_lt (hb.lim.take k)
    rw [List.length_take, Nat.min_eq_left (by omega)] at ua ub
    refine wp_ite (fun q => ?_) fun q => ?_
    · refine wp_ite (fun z => wp_pure ⟨e1, e2, ?_⟩) fun z => wp_pure ⟨e1, e2, ?_⟩
      · have z : (nw x).toNat < (nw y).toNat := z
        rw [nwT x1, nwT y1] at z
        refine (cmpW_lt ?_).symm
        rw [va, vb, hv]; exact top_lt (V := 0) ua z
      · have z : ¬ (nw x).toNat < (nw y).toNat := z
        have : x ≠ y := fun e => q (by rw [e])
        rw [nwT x1, nwT y1] at z
        refine (cmpW_gt ?_).symm
        rw [va, vb, ← hv]; exact top_lt (V := 0) ub (by omega)
    · obtain rfl : x = y := nw_inj x1 y1 (Decidable.of_not_not q)
      exact wp_pure ⟨0, rfl, e1, e2, by omega, by rw [val_drop hx, val_drop hy, hv]⟩
  · rintro vs s1 ⟨e1, e2, e3⟩
    exact wp_pure ⟨e1, e2, (cmpW_eq e3).symm⟩

end ConPanqueque.Lift.Big

#print axioms ConPanqueque.Lift.Big.bg_copy_wp
#print axioms ConPanqueque.Lift.Big.bg_add_raw_wp
#print axioms ConPanqueque.Lift.Big.bg_sub_raw_wp
#print axioms ConPanqueque.Lift.Big.bg_cmp_raw_wp
