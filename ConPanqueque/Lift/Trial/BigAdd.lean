import ConPanqueque.Lift.Trial.BigNew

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

/-! ### Sums -/

theorem val_take_all {l : List Nat} {k : Nat} (h : l.length ≤ k) : val (l.take k) = val l := by rw [List.take_of_length_le h]

theorem val_take_g (l : List Nat) (k : Nat) : val (l.take (k + 1)) = val (l.take k) + 2 ^ (32 * k) * l.getD k 0 := by
  by_cases h : k < l.length
  · exact val_take_succ (get_getD h)
  · rw [val_take_all (by omega), val_take_all (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

theorem val_take_w {l : List Nat} (h : Lim l) (i : Nat) : val (l.take (2 * i + 2)) = val (l.take (2 * i)) + 2 ^ (32 * (2 * i)) * (wd l i).toNat := by
  rw [val_take_g l (2 * i + 1), val_take_g l (2 * i), wd_toNat h, Nat.mul_add 32, Nat.pow_add, Nat.add_assoc, Nat.mul_assoc, ← Nat.mul_add]

theorem getD_big {l : List Nat} {k : Nat} (h : l.length ≤ k) : l.getD k 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

theorem wd_big {l : List Nat} {i : Nat} (h : l.length ≤ 2 * i) : wd l i = 0 := by
  rw [wd, getD_big h, getD_big (by omega)]; rfl

/-- The sum of the lowest `k` limbs is written, `c` is carried. -/
def AddJ (C : Ctx) (m0 : W → W) (pr : W) (a b : List Nat) (k : Nat) (c : W) (m : W → W) : Prop :=
  ∃ out, out.length = k ∧ Tgt C m0 m pr out ∧ c.toNat ≤ 1 ∧ val out + 2 ^ (32 * k) * c.toNat = val (a.take k) + val (b.take k)

/-- The difference of the lowest `k` limbs is written, `c` is borrowed. -/
def SubJ (C : Ctx) (m0 : W → W) (pr : W) (a b : List Nat) (k : Nat) (c : W) (m : W → W) : Prop :=
  ∃ out, out.length = k ∧ Tgt C m0 m pr out ∧ c.toNat ≤ 1 ∧ val out + val (b.take k) = val (a.take k) + 2 ^ (32 * k) * c.toNat

theorem carry_step {P Q o c d c' x y u v : Nat} (h : o + P * c = u + v) (h1 : d + Q * c' = x + y + c) : o + P * d + P * Q * c' = u + P * x + (v + P * y) := by
  have e : P * (d + Q * c') = P * (x + y + c) := by rw [h1]
  grind

theorem borrow_step {P Q o d x y w w' va vb : Nat} (h : o + vb = va + P * w) (h1 : d + y + w = x + Q * w') :
    (o + P * d) + (vb + P * y) = (va + P * x) + P * Q * w' := by
  have e : P * (d + y + w) = P * (x + Q * w') := by rw [h1]
  grind

section
variable {m0 m : W → W} {pr : W} {N : Nat} {a b : List Nat} {k i : Nat} {c : W}

theorem AddJ.one (hS : Slot C pr N) (h : AddJ C m0 pr a b k c m) (hk : k < N) {t c' : W} (h1 : t.toNat % 2 ^ 32 + 2 ^ 32 * c'.toNat = a.getD k 0 + b.getD k 0 + c.toNat)
    (hc : c'.toNat ≤ 1) : ∃ m', st32 C m (pr + off4 k) t = some m' ∧ AddJ C m0 pr a b (k + 1) c' m' := by
  obtain ⟨out, rfl, hT, hc0, hv⟩ := h
  obtain ⟨m', g1, g2⟩ := hT.push hS hk t
  refine ⟨m', g1, _, by rw [List.length_append]; rfl, g2, hc, ?_⟩
  rw [val_snoc, val_take_g, val_take_g, Nat.mul_add, Nat.pow_add]
  exact carry_step hv h1

theorem AddJ.two (hS : Slot C pr N) (ha : Lim a) (hb : Lim b) (h : AddJ C m0 pr a b (2 * i) c m) (hk : 2 * i + 1 < N) {t c' : W}
    (h1 : t.toNat + 2 ^ 64 * c'.toNat = (wd a i).toNat + (wd b i).toNat + c.toNat) (hc : c'.toNat ≤ 1) :
    ∃ m', st64 C m (pr + off4 (2 * i)) t = some m' ∧ AddJ C m0 pr a b (2 * i + 2) c' m' := by
  obtain ⟨out, e, hT, hc0, hv⟩ := h
  obtain ⟨m', g1, g2⟩ := hT.push2 hS (by omega) (by omega) t
  rw [e] at g1
  refine ⟨m', g1, _, by rw [List.length_append, e]; rfl, g2, hc, ?_⟩
  rw [val_snoc2, val_take_w ha, val_take_w hb, e, Nat.mul_add 32 (2 * i) 2, Nat.pow_add]
  exact carry_step hv h1

theorem SubJ.one (hS : Slot C pr N) (h : SubJ C m0 pr a b k c m) (hk : k < N) {t c' : W} (h1 : t.toNat % 2 ^ 32 + b.getD k 0 + c.toNat = a.getD k 0 + 2 ^ 32 * c'.toNat)
    (hc : c'.toNat ≤ 1) : ∃ m', st32 C m (pr + off4 k) t = some m' ∧ SubJ C m0 pr a b (k + 1) c' m' := by
  obtain ⟨out, rfl, hT, hc0, hv⟩ := h
  obtain ⟨m', g1, g2⟩ := hT.push hS hk t
  refine ⟨m', g1, _, by rw [List.length_append]; rfl, g2, hc, ?_⟩
  rw [val_snoc, val_take_g, val_take_g, Nat.mul_add, Nat.pow_add]
  exact borrow_step hv h1

theorem SubJ.two (hS : Slot C pr N) (ha : Lim a) (hb : Lim b) (h : SubJ C m0 pr a b (2 * i) c m) (hk : 2 * i + 1 < N) {t c' : W}
    (h1 : t.toNat + (wd b i).toNat + c.toNat = (wd a i).toNat + 2 ^ 64 * c'.toNat) (hc : c'.toNat ≤ 1) :
    ∃ m', st64 C m (pr + off4 (2 * i)) t = some m' ∧ SubJ C m0 pr a b (2 * i + 2) c' m' := by
  obtain ⟨out, e, hT, hc0, hv⟩ := h
  obtain ⟨m', g1, g2⟩ := hT.push2 hS (by omega) (by omega) t
  rw [e] at g1
  refine ⟨m', g1, _, by rw [List.length_append, e]; rfl, g2, hc, ?_⟩
  rw [val_snoc2, val_take_w ha, val_take_w hb, e, Nat.mul_add 32 (2 * i) 2, Nat.pow_add]
  exact borrow_step hv h1
end

theorem flag (p : Prop) [Decidable p] : (if p then (1 : W) else 0).toNat = if p then 1 else 0 := by split <;> rfl

theorem add_w2 {A B c : W} (hc : c.toNat ≤ 1) : (A + B + c).toNat + 2 ^ 64 * ((if A + B < A then (1 : W) else 0) + if A + B + c < A + B then 1 else 0).toNat = A.toNat + B.toNat + c.toNat ∧
    ((if A + B < A then (1 : W) else 0) + if A + B + c < A + B then 1 else 0).toNat ≤ 1 := by
  have hA := A.isLt; have hB := B.isLt
  rw [BitVec.toNat_add ((if A + B < A then (1 : W) else 0)), flag, flag]
  simp only [BitVec.lt_def, BitVec.toNat_add]
  split <;> split <;> omega

theorem add_w1 {A c : W} (hc : c.toNat ≤ 1) : (A + c).toNat + 2 ^ 64 * (if A + c < A then (1 : W) else 0).toNat = A.toNat + c.toNat ∧ (if A + c < A then (1 : W) else 0).toNat ≤ 1 := by
  have hA := A.isLt
  rw [flag]
  simp only [BitVec.lt_def, BitVec.toNat_add]
  split <;> omega

theorem sub_w1 {A c : W} (hc : c.toNat ≤ 1) : (A - c).toNat + c.toNat = A.toNat + 2 ^ 64 * (if A < c then (1 : W) else 0).toNat ∧ (if A < c then (1 : W) else 0).toNat ≤ 1 := by
  have hA := A.isLt
  rw [flag]
  simp only [BitVec.lt_def, BitVec.toNat_sub]
  split <;> omega

theorem flag_or (p q : Prop) [Decidable p] [Decidable q] : ((if p then (1 : W) else 0) ||| if q then 1 else 0).toNat = if p ∨ q then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem sub_w2 {A B c : W} (hc : c.toNat ≤ 1) : (A - B - c).toNat + B.toNat + c.toNat = A.toNat + 2 ^ 64 * ((if A < B then (1 : W) else 0) ||| if A - B < c then 1 else 0).toNat ∧
    ((if A < B then (1 : W) else 0) ||| if A - B < c then 1 else 0).toNat ≤ 1 := by
  have hA := A.isLt; have hB := B.isLt
  rw [flag_or]
  simp only [BitVec.lt_def, BitVec.toNat_sub]
  split <;> omega

theorem lt4 {k n : Nat} (hk : 4 * k + 4 < 2 ^ 64) (hn : 4 * n < 2 ^ 64) : (off4 k + 4).toNat < (off4 n).toNat ↔ k + 1 < n := by
  rw [show off4 k + 4 = off4 (k + 1) from off4_add k 1, off4_toNat (by omega), off4_toNat hn]; omega

theorem getD_lt {l : List Nat} (h : Lim l) (k : Nat) : (nw (l.getD k 0)).toNat = l.getD k 0 ∧ l.getD k 0 < 2 ^ 32 := ⟨nwT (Lim.getD h k), Lim.getD h k⟩

set_option maxHeartbeats 1000000 in
/-- **`bg_add_raw`**: the sum; it may be made at the place of an operand. -/
theorem bg_add_raw_wp {s : St σ} {pa pb pr : W} {N : Nat} {a b : List Nat} (hS : Slot C pr N) (ha : Src C s.mem pa a) (hb : Src C s.mem pb b)
    (hab : b.length ≤ a.length) (hN : a.length ≤ N) (hN' : a.length + 1 ≤ N ∨ val a + val b < 2 ^ (32 * a.length)) (hl : N < 2 ^ 32) (a8 : pa.toNat % 8 = 0) (b8 : pb.toNat % 8 = 0)
    (aa : Ov pa a.length pr N) (ab : Ov pb b.length pr N) :
    wp (Nm.l_bg_add_raw C pa (nw a.length) pb (nw b.length) pr) (fun w s' => s'.ffi = s.ffi ∧ ∃ out, Tgt C s.mem s'.mem pr out ∧ w = nw out.length ∧
      a.length ≤ out.length ∧ out.length ≤ a.length + 1 ∧ out.length ≤ N ∧ val out = val a + val b) X s := by
  show wp (Nm.s_bg_add_raw C _ _ _ _ _).1 _ _ _
  dsimp only [Nm.s_bg_add_raw]
  rw [half8 (by omega)]
  simp only [shl_off4]
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = off4 (2 * (b.length / 2)) := ⟨_, rfl⟩
  rw [← hZ]
  have p8 := hS.al
  let J : Nat → W → St σ → Prop := fun k c s' => s'.ffi = s.ffi ∧ AddJ C s.mem pr a b k c s'.mem
  let loc : Nat → W → List W := fun k c => [Z, off4 a.length, off4 b.length, off4 k, c, pa, nw a.length, pb, nw b.length, pr]
  -- the reads
  have ra2 : ∀ {i c m}, AddJ C s.mem pr a b (2 * i) c m → 2 * i + 1 < a.length → ld64 C m (pa + off4 (2 * i)) = some (wd a i) := fun ⟨out, e, hT, _⟩ hi =>
    hT.rdo2 ha a8 p8 aa (by omega) (by omega) hi
  have rb2 : ∀ {i c m}, AddJ C s.mem pr a b (2 * i) c m → 2 * i + 1 < b.length → ld64 C m (pb + off4 (2 * i)) = some (wd b i) := fun ⟨out, e, hT, _⟩ hi =>
    hT.rdo2 hb b8 p8 ab (by omega) (by omega) hi
  have ra1 : ∀ {k c m}, AddJ C s.mem pr a b k c m → k < a.length → ld32 C m (pa + off4 k) = some (nw (a.getD k 0)) := fun ⟨out, e, hT, _⟩ hi =>
    hT.rdo ha aa (by omega) (by omega) (get_getD hi)
  have rb1 : ∀ {k c m}, AddJ C s.mem pr a b k c m → k < b.length → ld32 C m (pb + off4 k) = some (nw (b.getD k 0)) := fun ⟨out, e, hT, _⟩ hi =>
    hT.rdo hb ab (by omega) (by omega) (get_getD hi)
  -- one limb of `a` alone
  have one : ∀ {k c m}, AddJ C s.mem pr a b k c m → k < a.length → b.length ≤ k →
      ∃ m', st32 C m (pr + off4 k) (c + nw (a.getD k 0)) = some m' ∧ AddJ C s.mem pr a b (k + 1) ((c + nw (a.getD k 0)) >>> (32 : Nat)) m' := fun {k c m} h hk hb' => by
    obtain ⟨x1, x2⟩ := getD_lt ha.lim k
    have hc := h; obtain ⟨-, -, -, hc, -⟩ := hc
    have t : (c + nw (a.getD k 0)).toNat = c.toNat + a.getD k 0 := by rw [BitVec.toNat_add, x1]; omega
    refine h.one hS (by omega) ?_ ?_
    · rw [getD_big hb', shr32, t]; omega
    · rw [shr32, t]; omega
  refine wp_retS (wp_seqI (fun vs s' => ∃ c, vs = loc (2 * (b.length / 2)) c ∧ J (2 * (b.length / 2)) c s') ?_ ?_)
  · refine wp_popS (wp_seqI (fun vs s' => ∃ c, vs = [pa + Z, pr + Z, pb + Z, pa + Z, Z, off4 a.length, off4 b.length, 0, c, pa, nw a.length, pb, nw b.length, pr] ∧
      J (2 * (b.length / 2)) c s') ?_ ?_)
    · refine wp_it (n := b.length / 2) (lo := 0) (fun i (c : W) => [pa + Z, pr + off4 (2 * i), pb + off4 (2 * i), pa + off4 (2 * i), Z, off4 a.length, off4 b.length, 0, c, pa, nw a.length, pb,
        nw b.length, pr]) (fun i c s' => J (2 * i) c s') (fun i c s' hi => ⟨_, rfl, c_ne ?_⟩) ?_ ?_ (Nat.zero_le _) (c0 := 0)
        ⟨rfl, [], rfl, .start hS, by decide, by simp [val]⟩ (by rw [Nat.mul_zero, at0, at0, at0])
      · show pa + off4 (2 * i) = pa + Z ↔ _
        rw [hZ, at_inj (by omega) (by omega)]; omega
      · rintro i c s1 hi ⟨e1, hJ⟩
        have hc := hJ; obtain ⟨-, -, -, hc, -⟩ := hc
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
        refine wp_ev (a := wd a i) (by exact ra2 hJ (by omega)) (wp_ev (a := wd b i) (by exact rb2 hJ (by omega)) ?_)
        obtain ⟨t1, t2⟩ := add_w2 (A := wd a i) (B := wd b i) hc
        obtain ⟨m', g1, g2⟩ := hJ.two hS ha.lim hb.lim (by omega) t1 t2
        exact wp_upd (m := m') (by exact g1) (wp_pure ⟨_, by rw [at8, at8, at8]; rfl, e1, g2⟩)
      · rintro c s1 hJ
        exact ⟨c, by rw [hZ], hJ⟩
    · rintro vs s1 ⟨c, rfl, hJ⟩
      exact wp_pure ⟨c, by rw [show loc (2 * (b.length / 2)) c = [Z, off4 a.length, off4 b.length, Z, c, pa, nw a.length, pb, nw b.length, pr] by simp only [loc]; rw [← hZ]]; rfl, hJ⟩
  rintro vs s1 ⟨c, rfl, e1, hJ⟩
  refine wp_seqI (fun vs s' => ∃ k c, vs = loc k c ∧ J k c s' ∧ b.length ≤ k ∧ k ≤ a.length ∧ (k % 2 = 0 ∨ k = a.length)) ?_ ?_
  · simp only [loc, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
    refine wp_ite (fun q => ?_) fun q => wp_pure ⟨2 * (b.length / 2), c, rfl, ⟨e1, hJ⟩, ?_, by omega, .inl (by omega)⟩
    · have hne : 2 * (b.length / 2) ≠ b.length := fun e => q (by rw [e])
      have hc := hJ; obtain ⟨-, -, -, hc, -⟩ := hc
      obtain ⟨x1, x2⟩ := getD_lt ha.lim (2 * (b.length / 2)); obtain ⟨y1, y2⟩ := getD_lt hb.lim (2 * (b.length / 2))
      refine wp_ev (a := nw (a.getD (2 * (b.length / 2)) 0)) (by exact ra1 hJ (by omega)) (wp_ev (a := nw (b.getD (2 * (b.length / 2)) 0)) (by exact rb1 hJ (by omega)) ?_)
      have t := add3 (c := c) (by omega) x2 y2
      obtain ⟨m', g1, g2⟩ := hJ.one hS (by omega) (t := c + nw (a.getD (2 * (b.length / 2)) 0) + nw (b.getD (2 * (b.length / 2)) 0))
        (c' := (c + nw (a.getD (2 * (b.length / 2)) 0) + nw (b.getD (2 * (b.length / 2)) 0)) >>> (32 : Nat)) (by rw [shr32, t]; omega) (by rw [shr32, t]; omega)
      refine wp_upd (m := m') (by exact g1) ?_
      rw [off4_succ]
      generalize (c + nw (a.getD (2 * (b.length / 2)) 0) + nw (b.getD (2 * (b.length / 2)) 0)) >>> (32 : Nat) = c1 at g2 ⊢
      refine wp_ite (fun q2 => ?_) fun q2 => wp_pure ⟨_, c1, rfl, ⟨e1, g2⟩, by omega, by omega, .inr ?_⟩
      · have hne2 : 2 * (b.length / 2) + 1 ≠ a.length := fun e => q2 (by rw [e])
        refine wp_ev (a := nw (a.getD (2 * (b.length / 2) + 1) 0)) (by exact ra1 g2 (by omega)) ?_
        obtain ⟨m2, g3, g4⟩ := one g2 (by omega) (by omega)
        exact wp_upd (m := m2) (by exact g3) (wp_pure ⟨_, _, by rw [off4_succ], ⟨e1, g4⟩, by omega, by omega, .inl (by omega)⟩)
      · exact off4_inj (by omega) (by omega) (Decidable.of_not_not q2)
    · have := off4_inj (by omega) (by omega) (Decidable.of_not_not q); omega
  rintro vs s2 ⟨k, c2, rfl, ⟨e2, hJ2⟩, kb, ka, kev⟩
  refine wp_seqI (fun vs s' => ∃ k c, vs = loc k c ∧ J k c s' ∧ b.length ≤ k ∧ k ≤ a.length ∧ a.length ≤ k + 1) ?_ ?_
  · refine wp_it (s := s2) (n := (a.length - k) / 2) (lo := 0) (fun i c => loc (k + 2 * i) c) (fun i c s' => J (k + 2 * i) c s') ?_ ?_ ?_ (Nat.zero_le _) (c0 := c2)
        ⟨e2, hJ2⟩ rfl
    · intro i c s' hi
      refine ⟨_, rfl, c_lt ?_⟩
      show (off4 (k + 2 * i) + 4).toNat < (off4 a.length).toNat ↔ _
      rw [lt4 (by omega) (by omega)]; omega
    · rintro i c s1 hi ⟨e1, hJ⟩
      have hc := hJ; obtain ⟨-, -, -, hc, -⟩ := hc
      obtain ⟨j, hj⟩ : ∃ j, k + 2 * i = 2 * j := ⟨(k + 2 * i) / 2, by omega⟩
      rw [hj] at hJ
      simp only [loc, hj, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
      refine wp_ev (a := wd a j) (by exact ra2 hJ (by omega)) ?_
      obtain ⟨t1, t2⟩ := add_w1 (A := wd a j) hc
      obtain ⟨m', g1, g2⟩ := hJ.two hS ha.lim hb.lim (by omega) (t := wd a j + c) (c' := if wd a j + c < wd a j then 1 else 0) (by rw [wd_big (l := b) (by omega)]; exact t1) t2
      have e3 : k + 2 * (i + 1) = 2 * j + 2 := by omega
      exact wp_upd (m := m') (by exact g1) (wp_pure ⟨_, by rw [e3, off8], e1, by rw [e3]; exact g2⟩)
    · rintro c s1 hJ
      exact ⟨_, c, rfl, hJ, by omega, by omega, by omega⟩
  rintro vs s3 ⟨k3, c3, rfl, ⟨e3, hJ3⟩, kb3, ka3, kl3⟩
  refine wp_seqI (fun vs s' => ∃ c, vs = loc a.length c ∧ J a.length c s') ?_ ?_
  · simp only [loc, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
    refine wp_ite (fun q => ?_) fun q => wp_pure ?_
    · have hne : k3 ≠ a.length := fun e => q (by rw [e])
      refine wp_ev (a := nw (a.getD k3 0)) (by exact ra1 hJ3 (by omega)) ?_
      obtain ⟨m2, g3, g4⟩ := one hJ3 (by omega) (by omega)
      have e4 : k3 + 1 = a.length := by omega
      rw [e4] at g4
      exact wp_upd (m := m2) (by exact g3) (wp_pure ⟨_, by rw [off4_succ, e4], e3, g4⟩)
    · obtain rfl : k3 = a.length := off4_inj (by omega) (by omega) (Decidable.of_not_not q)
      exact ⟨c3, rfl, e3, hJ3⟩
  rintro vs s4 ⟨c, rfl, e4, out, e, hT, hc, hv⟩
  rw [List.take_length, val_take_all hab] at hv
  simp only [loc, List.getD_cons_zero, List.getD_cons_succ]
  refine wp_ite (fun z => wp_pure ⟨e4, out, hT, by rw [e], by omega, by omega, by omega, ?_⟩) fun z => ?_
  · have : c = 0 := z
    rw [this] at hv; simpa using hv
  · have hc1 : c.toNat = 1 := by
      have : c.toNat ≠ 0 := fun q => z (BitVec.eq_of_toNat_eq q)
      omega
    have hN1 : a.length + 1 ≤ N := by
      rcases hN' with h | h
      · exact h
      · rw [hc1, Nat.mul_one] at hv; omega
    obtain ⟨m', g1, g2⟩ := hT.push hS (by omega) c
    rw [hc1] at g2 hv
    refine wp_upd (m := m') (by rw [e] at g1; exact g1) (wp_pure ⟨e4, _, g2, ?_, ?_, ?_, ?_, ?_⟩)
    · rw [List.length_append, e]; exact (BitVec.ofNat_add _ _).symm
    · rw [List.length_append, e]; exact Nat.le_succ _
    · rw [List.length_append, e]; exact Nat.le_refl _
    · rw [List.length_append, e]; exact hN1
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
    (o + P * d) + (vb + P * y) = (va + P * x) + P * 2 ^ 32 * w' := borrow_step h h1

set_option maxHeartbeats 1000000 in
/-- **`bg_sub_raw`**: the difference, without zero limbs at the top; it may be made at the place of an operand. -/
theorem bg_sub_raw_wp {s : St σ} {pa pb pr : W} {N : Nat} {a b : List Nat} (hS : Slot C pr N) (ha : Src C s.mem pa a) (hb : Src C s.mem pb b)
    (hab : b.length ≤ a.length) (hN : a.length ≤ N) (hl : N < 2 ^ 32) (a8 : pa.toNat % 8 = 0) (b8 : pb.toNat % 8 = 0) (aa : Ov pa a.length pr N) (ab : Ov pb b.length pr N)
    (hle : val b ≤ val a) :
    wp (Nm.l_bg_sub_raw C pa (nw a.length) pb (nw b.length) pr) (fun w s' => s'.ffi = s.ffi ∧ ∃ out, (∃ n, n ≤ out.length ∧ w = nw n ∧
      Top (out.take n) ∧ val (out.take n) = val a - val b) ∧ Tgt C s.mem s'.mem pr out ∧ out.length = a.length) X s := by
  show wp (Nm.s_bg_sub_raw C _ _ _ _ _).1 _ _ _
  dsimp only [Nm.s_bg_sub_raw]
  rw [half8 (by omega)]
  simp only [shl_off4]
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = off4 (2 * (b.length / 2)) := ⟨_, rfl⟩
  rw [← hZ]
  have p8 := hS.al
  let J : Nat → W → St σ → Prop := fun k c s' => s'.ffi = s.ffi ∧ SubJ C s.mem pr a b k c s'.mem
  let loc : Nat → W → List W := fun k c => [Z, off4 a.length, off4 b.length, off4 k, c, pa, nw a.length, pb, nw b.length, pr]
  -- the reads
  have ra2 : ∀ {i c m}, SubJ C s.mem pr a b (2 * i) c m → 2 * i + 1 < a.length → ld64 C m (pa + off4 (2 * i)) = some (wd a i) := fun ⟨out, e, hT, _⟩ hi =>
    hT.rdo2 ha a8 p8 aa (by omega) (by omega) hi
  have rb2 : ∀ {i c m}, SubJ C s.mem pr a b (2 * i) c m → 2 * i + 1 < b.length → ld64 C m (pb + off4 (2 * i)) = some (wd b i) := fun ⟨out, e, hT, _⟩ hi =>
    hT.rdo2 hb b8 p8 ab (by omega) (by omega) hi
  have ra1 : ∀ {k c m}, SubJ C s.mem pr a b k c m → k < a.length → ld32 C m (pa + off4 k) = some (nw (a.getD k 0)) := fun ⟨out, e, hT, _⟩ hi =>
    hT.rdo ha aa (by omega) (by omega) (get_getD hi)
  have rb1 : ∀ {k c m}, SubJ C s.mem pr a b k c m → k < b.length → ld32 C m (pb + off4 k) = some (nw (b.getD k 0)) := fun ⟨out, e, hT, _⟩ hi =>
    hT.rdo hb ab (by omega) (by omega) (get_getD hi)
  -- one limb of `a` alone
  have one : ∀ {k c m}, SubJ C s.mem pr a b k c m → k < a.length → b.length ≤ k →
      ∃ m', st32 C m (pr + off4 k) (nw (a.getD k 0) - c) = some m' ∧ SubJ C s.mem pr a b (k + 1) ((nw (a.getD k 0) - c) >>> (63 : Nat)) m' := fun {k c m} h hk hb' => by
    have hc := h; obtain ⟨-, -, -, hc, -⟩ := hc
    obtain ⟨t1, t2⟩ := sub_word (y := 0) (getD_lt ha.lim k).2 (by decide) hc
    rw [show nw (a.getD k 0) - nw 0 = nw (a.getD k 0) from BitVec.sub_zero _] at t1 t2
    exact h.one hS (by omega) (by rw [getD_big hb']; exact t2) t1
  refine wp_retS (wp_seqI (fun vs s' => ∃ c, vs = loc (2 * (b.length / 2)) c ∧ J (2 * (b.length / 2)) c s') ?_ ?_)
  · refine wp_it (n := b.length / 2) (lo := 0) (fun i (c : W) => loc (2 * i) c) (fun i c s' => J (2 * i) c s') (fun i c s' hi => ⟨_, rfl, c_ne ?_⟩) ?_ ?_ (Nat.zero_le _) (c0 := 0)
        ⟨rfl, [], rfl, .start hS, by decide, by simp [val]⟩ rfl
    · show off4 (2 * i) = Z ↔ _
      rw [hZ]; exact ⟨fun h => by have := off4_inj (by omega) (by omega) h; omega, fun h => by rw [h]⟩
    · rintro i c s1 hi ⟨e1, hJ⟩
      have hc := hJ; obtain ⟨-, -, -, hc, -⟩ := hc
      simp only [loc, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
      refine wp_ev (a := wd a i) (by exact ra2 hJ (by omega)) (wp_ev (a := wd b i) (by exact rb2 hJ (by omega)) ?_)
      obtain ⟨t1, t2⟩ := sub_w2 (A := wd a i) (B := wd b i) hc
      obtain ⟨m', g1, g2⟩ := hJ.two hS ha.lim hb.lim (by omega) t1 t2
      exact wp_upd (m := m') (by exact g1) (wp_pure ⟨_, by rw [off8]; rfl, e1, g2⟩)
    · rintro c s1 hJ
      exact ⟨c, rfl, hJ⟩
  rintro vs s1 ⟨c, rfl, e1, hJ⟩
  refine wp_seqI (fun vs s' => ∃ k c, vs = loc k c ∧ J k c s' ∧ b.length ≤ k ∧ k ≤ a.length ∧ (k % 2 = 0 ∨ k = a.length)) ?_ ?_
  · simp only [loc, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
    refine wp_ite (fun q => ?_) fun q => wp_pure ⟨2 * (b.length / 2), c, rfl, ⟨e1, hJ⟩, ?_, by omega, .inl (by omega)⟩
    · have hne : 2 * (b.length / 2) ≠ b.length := fun e => q (by rw [e])
      have hc := hJ; obtain ⟨-, -, -, hc, -⟩ := hc
      refine wp_ev (a := nw (a.getD (2 * (b.length / 2)) 0)) (by exact ra1 hJ (by omega)) (wp_ev (a := nw (b.getD (2 * (b.length / 2)) 0)) (by exact rb1 hJ (by omega)) ?_)
      obtain ⟨t1, t2⟩ := sub_word (getD_lt ha.lim (2 * (b.length / 2))).2 (getD_lt hb.lim (2 * (b.length / 2))).2 hc
      obtain ⟨m', g1, g2⟩ := hJ.one hS (by omega) t2 t1
      refine wp_upd (m := m') (by exact g1) ?_
      rw [off4_succ]
      generalize (nw (a.getD (2 * (b.length / 2)) 0) - nw (b.getD (2 * (b.length / 2)) 0) - c) >>> (63 : Nat) = c1 at g2 ⊢
      refine wp_ite (fun q2 => ?_) fun q2 => wp_pure ⟨_, c1, rfl, ⟨e1, g2⟩, by omega, by omega, .inr ?_⟩
      · have hne2 : 2 * (b.length / 2) + 1 ≠ a.length := fun e => q2 (by rw [e])
        refine wp_ev (a := nw (a.getD (2 * (b.length / 2) + 1) 0)) (by exact ra1 g2 (by omega)) ?_
        obtain ⟨m2, g3, g4⟩ := one g2 (by omega) (by omega)
        exact wp_upd (m := m2) (by exact g3) (wp_pure ⟨_, _, by rw [off4_succ], ⟨e1, g4⟩, by omega, by omega, .inl (by omega)⟩)
      · exact off4_inj (by omega) (by omega) (Decidable.of_not_not q2)
    · have := off4_inj (by omega) (by omega) (Decidable.of_not_not q); omega
  rintro vs s2 ⟨k, c2, rfl, ⟨e2, hJ2⟩, kb, ka, kev⟩
  refine wp_seqI (fun vs s' => ∃ k c, vs = loc k c ∧ J k c s' ∧ b.length ≤ k ∧ k ≤ a.length ∧ a.length ≤ k + 1) ?_ ?_
  · refine wp_it (s := s2) (n := (a.length - k) / 2) (lo := 0) (fun i c => loc (k + 2 * i) c) (fun i c s' => J (k + 2 * i) c s') ?_ ?_ ?_ (Nat.zero_le _) (c0 := c2)
        ⟨e2, hJ2⟩ rfl
    · intro i c s' hi
      refine ⟨_, rfl, c_lt ?_⟩
      show (off4 (k + 2 * i) + 4).toNat < (off4 a.length).toNat ↔ _
      rw [lt4 (by omega) (by omega)]; omega
    · rintro i c s1 hi ⟨e1, hJ⟩
      have hc := hJ; obtain ⟨-, -, -, hc, -⟩ := hc
      obtain ⟨j, hj⟩ : ∃ j, k + 2 * i = 2 * j := ⟨(k + 2 * i) / 2, by omega⟩
      rw [hj] at hJ
      simp only [loc, hj, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
      refine wp_ev (a := wd a j) (by exact ra2 hJ (by omega)) ?_
      obtain ⟨t1, t2⟩ := sub_w1 (A := wd a j) hc
      obtain ⟨m', g1, g2⟩ := hJ.two hS ha.lim hb.lim (by omega) (t := wd a j - c) (c' := if wd a j < c then 1 else 0) (by rw [wd_big (l := b) (by omega)]; exact t1) t2
      have e3 : k + 2 * (i + 1) = 2 * j + 2 := by omega
      exact wp_upd (m := m') (by exact g1) (wp_pure ⟨_, by rw [e3, off8], e1, by rw [e3]; exact g2⟩)
    · rintro c s1 hJ
      exact ⟨_, c, rfl, hJ, by omega, by omega, by omega⟩
  rintro vs s3 ⟨k3, c3, rfl, ⟨e3, hJ3⟩, kb3, ka3, kl3⟩
  refine wp_seqI (fun vs s' => ∃ c, vs = loc a.length c ∧ J a.length c s') ?_ ?_
  · simp only [loc, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
    refine wp_ite (fun q => ?_) fun q => wp_pure ?_
    · have hne : k3 ≠ a.length := fun e => q (by rw [e])
      refine wp_ev (a := nw (a.getD k3 0)) (by exact ra1 hJ3 (by omega)) ?_
      obtain ⟨m2, g3, g4⟩ := one hJ3 (by omega) (by omega)
      have e4 : k3 + 1 = a.length := by omega
      rw [e4] at g4
      exact wp_upd (m := m2) (by exact g3) (wp_pure ⟨_, by rw [off4_succ, e4], e3, g4⟩)
    · obtain rfl : k3 = a.length := off4_inj (by omega) (by omega) (Decidable.of_not_not q)
      exact ⟨c3, rfl, e3, hJ3⟩
  rintro vs ⟨m2, c2, f2⟩ ⟨c, rfl, e1, out, e, hA, hc, hv⟩
  have hA : Tgt C s.mem m2 pr out := hA
  rw [List.take_length, val_take_all hab] at hv
  have hvo := val_lt hA.src.lim
  rw [e] at hvo
  have hc0 : c.toNat = 0 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with q | q
    · exact q
    · rw [q] at hv; omega
  rw [hc0] at hv
  simp only [loc, List.getD_cons_zero, List.getD_cons_succ]
  refine wp_popS (wp_seqI (fun vs s' => s'.mem = m2 ∧ s'.ffi = f2 ∧ ∃ n, n ≤ out.length ∧ vs.getD 0 0 = nw n ∧ Top (out.take n) ∧ val (out.take n) = val out) ?_ ?_)
  · refine wp_strip hA.src (n := a.length) (by omega) (by omega) (fun w => [w, Z, off4 a.length, off4 b.length, off4 a.length, c, pa, nw a.length, pb, nw b.length, pr])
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
