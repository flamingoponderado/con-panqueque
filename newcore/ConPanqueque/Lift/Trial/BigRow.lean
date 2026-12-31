import ConPanqueque.Lift.Trial.BigNum

/-!
# Trial: rows of products

`bg_zero`, `bg_nz`, `bg_row1`, `bg_row2`, `bg_mac`: a multiple of an array is added into an array of fixed length, which has the room for the sum.
-/

namespace ConPanqueque.Lift.Big
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_toNat slot4_succ align8_toNat ld32_congr addK ne_of_toNat relName lo32_small)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- Two arrays that do not meet. -/
def Dis (p : W) (n : Nat) (d : W) (N : Nat) : Prop := p.toNat + 4 * n ≤ d.toNat ∨ d.toNat + 4 * N ≤ p.toNat

theorem Apt.dis {p d : W} {n N : Nat} (h : Apt p n d N) : Dis p n d N := h.imp id fun h => by omega

theorem Src.out' {m m' : W → W} {p d : W} {N : Nat} {l : List Nat} (h : Src C m p l) (e : ∀ a : W, (a.toNat < d.toNat ∨ d.toNat + 4 * N ≤ a.toNat) → m' a = m a)
    (d8 : d.toNat % 8 = 0) (N2 : N % 2 = 0) (ap : Dis p l.length d N) : Src C m' p l :=
  h.congr fun a a1 a2 a3 => ld32_congr a1 (e _ (by have := align8_toNat a; unfold Dis at ap; omega))

theorem Arr.out' {m0 m : W → W} {p d : W} {N : Nat} {l l' : List Nat} (h : Arr C m0 m d N l) (hS : Slot C d N) (N2 : N % 2 = 0) (h' : Src C m0 p l') (ap : Dis p l'.length d N) :
    Src C m p l' := h'.out' h.same hS.al N2 ap

theorem even_half {n : Nat} (h : n + 1 < 2 ^ 32) : (nw n + 1) >>> (1 : Nat) <<< (3 : Nat) = off4 ((n + 1) / 2 * 2) := by
  rw [show nw n + 1 = nw (n + 1) from (BitVec.ofNat_add _ _).symm]
  have h1 : (nw (n + 1)).toNat = n + 1 := nw_toNat (by omega)
  have h2 : (off4 ((n + 1) / 2 * 2)).toNat = 4 * ((n + 1) / 2 * 2) := off4_toNat (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, h1, h2, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega

/-- **`bg_zero`** -/
theorem bg_zero_wp {s : St σ} {p : W} {N n : Nat} (hS : Slot C p N) (hn : (n + 1) / 2 * 2 ≤ N) (hl : n < 2 ^ 31) :
    wp (Nm.l_bg_zero C p (nw n)) (fun _ s' => s'.ffi = s.ffi ∧ Arr C s.mem s'.mem p N (List.replicate ((n + 1) / 2 * 2) 0)) X s := by
  show wp (Nm.s_bg_zero C _ _).1 _ _ _
  dsimp only [Nm.s_bg_zero]
  rw [even_half (by omega)]
  obtain ⟨k0, hk0⟩ : ∃ k0, k0 = (n + 1) / 2 := ⟨_, rfl⟩
  rw [← hk0] at hn ⊢
  refine wp_retS (wp_seqI (fun _ s' => s'.ffi = s.ffi ∧ Tgt C s.mem s'.mem p (List.replicate (k0 * 2) 0)) ?_ fun _ _ q => wp_pure ⟨q.1, q.2.arr (by rw [List.length_replicate]; omega)⟩)
  refine wp_it (n := k0) (lo := 0) (fun k (_ : Unit) => [p + off4 (k0 * 2), p + off4 (k * 2), nw n]) (fun k _ s' => s'.ffi = s.ffi ∧ Tgt C s.mem s'.mem p (List.replicate (k * 2) 0))
    ?_ ?_ (fun _ _ q => q) (Nat.zero_le _) (c0 := ()) ⟨rfl, .start hS⟩ (by rw [Nat.zero_mul, at0])
  · intro k _ s' hk
    refine ⟨_, rfl, c_ne ?_⟩
    show p + off4 (k * 2) = p + off4 (k0 * 2) ↔ _
    rw [at_inj (by omega) (by omega)]; omega
  · rintro k _ s1 hk ⟨e1, hT⟩
    obtain ⟨m', g1, g2⟩ := hT.push2 hS (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega) 0
    rw [List.length_replicate] at g1
    refine wp_upd (m := m') (by exact g1) (wp_pure ⟨(), ?_, e1, ?_⟩)
    · show [p + off4 (k0 * 2), p + off4 (k * 2) + 8, nw n] = _
      rw [at8, show k * 2 + 2 = (k + 1) * 2 by omega]
    · rw [show (k + 1) * 2 = k * 2 + 1 + 1 by omega, List.replicate_succ', List.replicate_succ', List.append_assoc]; exact g2

/-- **`bg_nz`** changes nothing. -/
theorem bg_nz_wp {s : St σ} {p : W} {l : List Nat} (h : Src C s.mem p l) (h8 : p.toNat % 8 = 0) (hl : l.length < 2 ^ 31) :
    wp (Nm.l_bg_nz C p (nw l.length)) (fun _ s' => s'.ffi = s.ffi ∧ s'.mem = s.mem) X s := by
  show wp (Nm.s_bg_nz C _ _).1 _ _ _
  dsimp only [Nm.s_bg_nz]
  have e32 : nw l.length >>> (3 : Nat) <<< (5 : Nat) = off4 (8 * (l.length / 8)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, nw_toNat (by omega), off4_toNat (by omega), Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  rw [e32]
  refine wp_retS (wp_seqI (fun _ s' => s'.ffi = s.ffi ∧ s'.mem = s.mem) ?_ fun _ _ q => wp_pure q)
  refine wp_it (n := l.length / 8) (lo := 0) (fun k (c : W) => [c, p + off4 (8 * (l.length / 8)), p + off4 (8 * k), nw l.length]) (fun k _ s' => s'.ffi = s.ffi ∧ s'.mem = s.mem)
    ?_ ?_ (fun _ _ q => q) (Nat.zero_le _) (c0 := 1) ⟨rfl, rfl⟩ (by rw [Nat.mul_zero, at0])
  · intro k _ s' hk
    refine ⟨_, rfl, c_ne ?_⟩
    show p + off4 (8 * k) = p + off4 (8 * (l.length / 8)) ↔ _
    rw [at_inj (by omega) (by omega)]; omega
  · rintro k c s1 hk ⟨e1, e2⟩
    have m1 : s1.dec.mem = s.mem := e2
    have r := h.rd2 h8 (i := 4 * k) (by omega)
    rw [show 2 * (4 * k) = 8 * k by omega] at r
    refine wp_ev (a := wd l (4 * k)) (by rw [m1]; exact r) ?_
    have e : p + off4 (8 * k) + 32 = p + off4 (8 * (k + 1)) := at_add p (8 * k) 8
    refine wp_seqS (wp_ite (fun _ => wp_pure ?_) fun _ => wp_pure ?_)
    · exact wp_pure ⟨c, by show [c, _, p + off4 (8 * k) + 32, _] = _; rw [e], e1, e2⟩
    · exact wp_pure ⟨c + 4, by show [c + 4, _, p + off4 (8 * k) + 32, _] = _; rw [e], e1, e2⟩

/-! ### Rows -/

theorem mul_word {c : W} {x y o : Nat} (hc : c.toNat < 2 ^ 32) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (ho : o < 2 ^ 32) :
    (c + nw x * nw y + nw o).toNat = c.toNat + x * y + o ∧ (c.toNat + x * y + o) / 2 ^ 32 < 2 ^ 32 := by
  have h : x * y ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  refine ⟨?_, by omega⟩
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, nwT hx, nwT hy, nwT ho]; omega

theorem mul_step {P Q R vs v o t c x y v0 ak : Nat} (h1 : vs + P * o = v + P * (t % 2 ^ 32)) (h2 : t = c + x * y + o) (h3 : v + P * c = v0 + Q * y * ak) (h4 : P = Q * R) :
    vs + P * 2 ^ 32 * (t / 2 ^ 32) = v0 + Q * y * (ak + R * x) := by
  have := Nat.div_add_mod t (2 ^ 32)
  have e : P * t = P * (2 ^ 32 * (t / 2 ^ 32) + t % 2 ^ 32) := by rw [this]
  grind

theorem carry_set {P vs v o t c T : Nat} (h1 : vs + P * o = v + P * (t % 2 ^ 32)) (h2 : t = c + o) (h3 : v + P * c = T) : vs + P * 2 ^ 32 * (t / 2 ^ 32) = T := by
  have := Nat.div_add_mod t (2 ^ 32)
  have e : P * t = P * (2 ^ 32 * (t / 2 ^ 32) + t % 2 ^ 32) := by rw [this]
  grind

/-- A carry that is not zero still has a limb to go to. -/
theorem carry_room {M j c v T : Nat} (hT : T < 2 ^ (32 * M)) (h : v + 2 ^ (32 * j) * c = T) (hc : c ≠ 0) : j < M := by
  rcases Nat.lt_or_ge j M with q | q
  · exact q
  · have h1 : 2 ^ (32 * M) ≤ 2 ^ (32 * j) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ (32 * j) * 1 ≤ 2 ^ (32 * j) * c := Nat.mul_le_mul_left _ (by omega)
    omega

theorem at_at (p : W) (i k : Nat) : p + off4 i + off4 k = p + off4 (i + k) := at_add p i k

set_option maxHeartbeats 1000000 in
/-- **`bg_row1`**: `y` times the array `a` is added from limb `i` on. -/
theorem bg_row1_wp {s : St σ} {m0 : W → W} {pr u : W} {N i y : Nat} {out a : List Nat} (hS : Slot C pr N) (N2 : N % 2 = 0) (hA : Arr C m0 s.mem pr N out) (hM : out.length ≤ N) (hl : N < 2 ^ 32)
    (ha : Src C m0 u a) (ap : Dis u a.length pr N) (hy : y < 2 ^ 32) (hi : i + a.length ≤ out.length) (hT : val out + 2 ^ (32 * i) * y * val a < 2 ^ (32 * out.length)) :
    wp (Nm.l_bg_row1 C u (u + off4 a.length) (pr + off4 i) (nw y)) (fun _ s' => s'.ffi = s.ffi ∧ ∃ out', Arr C m0 s'.mem pr N out' ∧ out'.length = out.length ∧
      val out' = val out + 2 ^ (32 * i) * y * val a) X s := by
  show wp (Nm.s_bg_row1 C _ _ _ _).1 _ _ _
  dsimp only [Nm.s_bg_row1]
  let loc : Nat → W → List W := fun k c => [c, u + off4 k, u + off4 a.length, pr + off4 (i + k), nw y]
  refine wp_retS (wp_seqI (fun vs s' => ∃ c, vs = loc a.length c ∧ c.toNat < 2 ^ 32 ∧ s'.ffi = s.ffi ∧ ∃ out', Arr C m0 s'.mem pr N out' ∧ out'.length = out.length ∧
      val out' + 2 ^ (32 * (i + a.length)) * c.toNat = val out + 2 ^ (32 * i) * y * val a) ?_ ?_)
  · refine wp_it (n := a.length) (lo := 0) loc (fun k c s' => s'.ffi = s.ffi ∧ c.toNat < 2 ^ 32 ∧ ∃ out', Arr C m0 s'.mem pr N out' ∧ out'.length = out.length ∧
      val out' + 2 ^ (32 * (i + k)) * c.toNat = val out + 2 ^ (32 * i) * y * val (a.take k)) ?_ ?_ (fun c s' q => ⟨c, rfl, q.2.1, q.1, by have q := q.2.2; rwa [List.take_length] at q⟩) (Nat.zero_le _)
      (c0 := 0) ⟨rfl, by decide, out, hA, rfl, by simp [val]⟩ (by simp only [loc]; rw [at0, Nat.add_zero])
    · intro k _ s' hk
      refine ⟨_, rfl, c_ne ?_⟩
      show u + off4 k = u + off4 a.length ↔ _
      rw [at_inj (by omega) (by omega)]
    · rintro k c s2 hk ⟨e2, hc, out', hA', hol', hv'⟩
      obtain ⟨x, hx⟩ := get_of hk
      obtain ⟨o, ho⟩ := get_of (l := out') (j := i + k) (by omega)
      have hxl := ha.lim.get hx; have hol2 := hA'.src.lim.get ho
      obtain ⟨t1, t2⟩ := mul_word hc hxl hy hol2
      simp only [loc, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
      refine wp_ev (a := nw x) (by exact (hA'.out' hS N2 ha ap).rd hx) (wp_ev (a := nw o) (by exact hA'.rd ho) ?_)
      obtain ⟨m', g1, g2⟩ := hA'.set hS (by omega) (j := i + k) (by omega) (c + nw x * nw y + nw o)
      refine wp_upd (m := m') (by exact g1) (wp_pure ⟨(c + nw x * nw y + nw o) >>> (32 : Nat), ?_, e2, ?_, _, g2, by rw [List.length_set]; exact hol', ?_⟩)
      · rw [at4, at4]; rfl
      · rw [shr32, t1]; exact t2
      · rw [shr32, t1, val_take_succ hx, ← Nat.add_assoc, two_pow32]
        exact mul_step (val_set _ ho) rfl hv' (by rw [Nat.mul_add, Nat.pow_add])
  rintro vs s1 ⟨c, rfl, c1, e1, out1, hA1, hl1, hv1⟩
  refine wp_seqI (fun vs s' => s'.ffi = s.ffi ∧ ∃ out', Arr C m0 s'.mem pr N out' ∧ out'.length = out.length ∧ val out' = val out + 2 ^ (32 * i) * y * val a) ?_ fun _ _ q => wp_pure q
  refine wp_while (fun vs s' => ∃ j c, vs = [c, u + off4 a.length, u + off4 a.length, pr + off4 j, nw y] ∧ s'.ffi = s.ffi ∧ ∃ out', Arr C m0 s'.mem pr N out' ∧ out'.length = out.length ∧
      val out' + 2 ^ (32 * j) * c.toNat = val out + 2 ^ (32 * i) * y * val a ∧ c.toNat < 2 ^ 63) ?_ ⟨i + a.length, c, rfl, e1, out1, hA1, hl1, hv1, by omega⟩
  · rintro vs s2 ⟨j, c, rfl, e2, out', hA', hol', hv', hc⟩
    refine ⟨_, rfl, fun q => ⟨e2, out', hA', hol', ?_⟩, fun q => ?_⟩
    · have q : c = 0 := q
      rw [q] at hv'; simpa using hv'
    have hj : j < out.length := carry_room hT hv' fun z => q (BitVec.eq_of_toNat_eq z)
    obtain ⟨o, ho⟩ := get_of (l := out') (j := j) (by omega)
    have hol2 := hA'.src.lim.get ho
    have t : (c + nw o).toNat = c.toNat + o := by rw [BitVec.toNat_add, nwT hol2]; omega
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
    refine wp_ev (a := nw o) (by exact hA'.rd ho) ?_
    obtain ⟨m', g1, g2⟩ := hA'.set hS (by omega) (j := j) (by omega) (c + nw o)
    refine wp_upd (m := m') (by exact g1) (wp_pure ⟨j + 1, (c + nw o) >>> (32 : Nat), by rw [at4], e2, _, g2, by rw [List.length_set]; exact hol', ?_, by rw [shr32, t]; omega⟩)
    rw [shr32, t, two_pow32]
    exact carry_set (val_set _ ho) rfl hv'

theorem low32 (c : W) : (c &&& 4294967295).toNat = c.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_and, show (4294967295 : W).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- The second row's sum fits. -/
theorem row_word {c1 : W} {x1 y1 e : Nat} (hc : c1.toNat < 2 ^ 32) (hx : x1 < 2 ^ 32) (hy : y1 < 2 ^ 32) {w : W} (hw : w.toNat = e) (he : e < 2 ^ 32) :
    (c1 + nw x1 * nw y1 + w).toNat = c1.toNat + x1 * y1 + e ∧ (c1.toNat + x1 * y1 + e) / 2 ^ 32 < 2 ^ 32 := by
  have h : x1 * y1 ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  refine ⟨?_, by omega⟩
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, nwT hx, nwT hy, hw]; omega

theorem row2_step {P Q R vs v o c c1 x x1 y y1 t t1 T v0 ak : Nat} (h1 : vs + P * o = v + P * (t1 % 2 ^ 32)) (h2 : t = c + x * y + o) (h2' : t1 = c1 + x1 * y1 + t % 2 ^ 32)
    (h3 : v + P * (c + c1 + x1 * y1) = v0 + Q * (T + (y + 2 ^ 32 * y1) * ak)) (h4 : P = Q * R) :
    vs + P * 2 ^ 32 * (t / 2 ^ 32 + t1 / 2 ^ 32 + x * y1) = v0 + Q * (T + (y + 2 ^ 32 * y1) * (ak + R * x)) := by
  have a1 := Nat.div_add_mod t (2 ^ 32)
  have a2 := Nat.div_add_mod t1 (2 ^ 32)
  have e1 : P * t = P * (2 ^ 32 * (t / 2 ^ 32) + t % 2 ^ 32) := by rw [a1]
  have e2 : P * t1 = P * (2 ^ 32 * (t1 / 2 ^ 32) + t1 % 2 ^ 32) := by rw [a2]
  generalize t % 2 ^ 32 = r at *
  generalize t / 2 ^ 32 = d at *
  generalize t1 % 2 ^ 32 = r1 at *
  generalize t1 / 2 ^ 32 = d1 at *
  grind

set_option maxHeartbeats 2000000 in
/-- **`bg_row2`**: `y + 2 ^ 32 y1` times the array `a`, and `c0`, are added from limb `i` on. -/
theorem bg_row2_wp {s : St σ} {m0 : W → W} {pr u c0 : W} {N i y y1 : Nat} {out a : List Nat} (hS : Slot C pr N) (N2 : N % 2 = 0) (hA : Arr C m0 s.mem pr N out) (hM : out.length ≤ N) (hl : N < 2 ^ 32)
    (ha : Src C m0 u a) (ap : Dis u a.length pr N) (hy : y < 2 ^ 32) (hy1 : y1 < 2 ^ 32) (hc0 : c0.toNat < 2 ^ 32) (hi : i + a.length ≤ out.length)
    (hT : val out + 2 ^ (32 * i) * (c0.toNat + (y + 2 ^ 32 * y1) * val a) < 2 ^ (32 * out.length)) :
    wp (Nm.l_bg_row2 C u (u + off4 a.length) (pr + off4 i) (nw y) (nw y1) c0) (fun _ s' => s'.ffi = s.ffi ∧ ∃ out', Arr C m0 s'.mem pr N out' ∧ out'.length = out.length ∧
      val out' = val out + 2 ^ (32 * i) * (c0.toNat + (y + 2 ^ 32 * y1) * val a)) X s := by
  show wp (Nm.s_bg_row2 C _ _ _ _ _ _).1 _ _ _
  dsimp only [Nm.s_bg_row2]
  let loc : Nat → W × W × Nat → List W := fun k r => [nw r.2.2, r.1, u + off4 k, u + off4 a.length, pr + off4 (i + k), nw y, nw y1, r.2.1]
  refine wp_retS (wp_seqI (fun vs s' => ∃ r, vs = loc a.length r ∧ r.1.toNat < 2 ^ 32 ∧ r.2.1.toNat < 2 ^ 32 ∧ r.2.2 < 2 ^ 32 ∧ s'.ffi = s.ffi ∧ ∃ out', Arr C m0 s'.mem pr N out' ∧
      out'.length = out.length ∧ val out' + 2 ^ (32 * (i + a.length)) * (r.1.toNat + r.2.1.toNat + r.2.2 * y1) = val out + 2 ^ (32 * i) * (c0.toNat + (y + 2 ^ 32 * y1) * val a)) ?_ ?_)
  · refine wp_it (n := a.length) (lo := 0) loc (fun k r s' => r.1.toNat < 2 ^ 32 ∧ r.2.1.toNat < 2 ^ 32 ∧ r.2.2 < 2 ^ 32 ∧ s'.ffi = s.ffi ∧ ∃ out', Arr C m0 s'.mem pr N out' ∧
      out'.length = out.length ∧ val out' + 2 ^ (32 * (i + k)) * (r.1.toNat + r.2.1.toNat + r.2.2 * y1) = val out + 2 ^ (32 * i) * (c0.toNat + (y + 2 ^ 32 * y1) * val (a.take k))) ?_ ?_
      (fun r s' q => ⟨r, rfl, by rw [List.take_length] at q; exact q⟩) (Nat.zero_le _)
      (c0 := (0, c0, 0)) ⟨by show (0 : W).toNat < _; decide, hc0, by show (0 : Nat) < _; decide, rfl, out, hA, rfl, by simp [val]⟩ (by simp only [loc]; rw [at0, Nat.add_zero]; rfl)
    · intro k _ s' hk
      refine ⟨_, rfl, c_ne ?_⟩
      show u + off4 k = u + off4 a.length ↔ _
      rw [at_inj (by omega) (by omega)]
    · rintro k ⟨c, c1, x1⟩ s2 hk ⟨hc, hc1, hx1, e2, out', hA', hol', hv'⟩
      dsimp only at hc hc1 hx1 hv'
      obtain ⟨x, hx⟩ := get_of hk
      obtain ⟨o, ho⟩ := get_of (l := out') (j := i + k) (by omega)
      have hxl := ha.lim.get hx; have hol2 := hA'.src.lim.get ho
      obtain ⟨t1, t2⟩ := mul_word hc hxl hy hol2
      obtain ⟨t3, t4⟩ := row_word hc1 hx1 hy1 (low32 (c + nw x * nw y + nw o)) (Nat.mod_lt _ (by decide))
      simp only [loc, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
      refine wp_ev (a := nw x) (by exact (hA'.out' hS N2 ha ap).rd hx) (wp_ev (a := nw o) (by exact hA'.rd ho) ?_)
      obtain ⟨m', g1, g2⟩ := hA'.set hS (by omega) (j := i + k) (by omega) (c1 + nw x1 * nw y1 + ((c + nw x * nw y + nw o) &&& 4294967295))
      refine wp_upd (m := m') (by exact g1) (wp_pure ⟨((c + nw x * nw y + nw o) >>> (32 : Nat), (c1 + nw x1 * nw y1 + ((c + nw x * nw y + nw o) &&& 4294967295)) >>> (32 : Nat), x), ?_, ?_, ?_, hxl, e2, _, g2,
        by rw [List.length_set]; exact hol', ?_⟩)
      · rw [at4, at4]; rfl
      · rw [shr32, t1]; exact t2
      · rw [shr32, t3]; exact t4
      · dsimp only
        rw [shr32, shr32, t3, t1, val_take_succ hx, ← Nat.add_assoc i k 1, two_pow32]
        exact row2_step (val_set _ ho) rfl rfl hv' (by rw [Nat.mul_add, Nat.pow_add])
  rintro vs s1 ⟨⟨c, c1, x1⟩, rfl, hc, hc1, hx1, e1, out1, hA1, hl1, hv1⟩
  dsimp only at hc hc1 hx1 hv1
  have hs : (c1 + nw x1 * nw y1 + c).toNat = c1.toNat + x1 * y1 + c.toNat := (row_word hc1 hx1 hy1 rfl hc).1
  refine wp_seqI (fun vs s' => s'.ffi = s.ffi ∧ ∃ out', Arr C m0 s'.mem pr N out' ∧ out'.length = out.length ∧
    val out' = val out + 2 ^ (32 * i) * (c0.toNat + (y + 2 ^ 32 * y1) * val a)) ?_ fun _ _ q => wp_pure q
  simp only [loc, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
  refine wp_while (fun vs s' => ∃ j c c1, vs = [nw x1, c, u + off4 a.length, u + off4 a.length, pr + off4 j, nw y, nw y1, c1] ∧ s'.ffi = s.ffi ∧ ∃ out', Arr C m0 s'.mem pr N out' ∧
      out'.length = out.length ∧ val out' + 2 ^ (32 * j) * c1.toNat = val out + 2 ^ (32 * i) * (c0.toNat + (y + 2 ^ 32 * y1) * val a)) ?_
      ⟨i + a.length, c, _, rfl, e1, out1, hA1, hl1, by rw [hs, ← hv1]; congr 2; omega⟩
  rintro vs s2 ⟨j, c, c1, rfl, e2, out', hA', hol', hv'⟩
  refine ⟨_, rfl, fun q => ⟨e2, out', hA', hol', ?_⟩, fun q => ?_⟩
  · have q : c1 = 0 := q
    rw [q] at hv'; simpa using hv'
  have hj : j < out.length := carry_room hT hv' fun z => q (BitVec.eq_of_toNat_eq z)
  obtain ⟨o, ho⟩ := get_of (l := out') (j := j) (by omega)
  have hol2 := hA'.src.lim.get ho
  have hl2 := low32 c1
  have t : ((c1 &&& 4294967295) + nw o).toNat = c1.toNat % 2 ^ 32 + o := by rw [BitVec.toNat_add, nwT hol2, hl2]; omega
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
  refine wp_ev (a := nw o) (by exact hA'.rd ho) ?_
  obtain ⟨m', g1, g2⟩ := hA'.set hS (by omega) (j := j) (by omega) ((c1 &&& 4294967295) + nw o)
  have hb := c1.isLt
  have t5 : (c1 >>> (32 : Nat) + ((c1 &&& 4294967295) + nw o) >>> (32 : Nat)).toNat = (c1.toNat + o) / 2 ^ 32 := by
    rw [BitVec.toNat_add, shr32, shr32, t]; omega
  refine wp_upd (m := m') (by exact g1) (wp_pure ⟨j + 1, _, _, by rw [at4], e2, _, g2, by rw [List.length_set]; exact hol', ?_⟩)
  rw [t5, two_pow32]
  refine carry_set (o := o) (t := c1.toNat + o) ?_ rfl hv'
  have := val_set (((c1 &&& 4294967295) + nw o).toNat % 2 ^ 32) ho
  rw [this, t]; congr 2; omega

theorem wd_split {l : List Nat} (h : Lim l) (i : Nat) : (wd l i &&& 4294967295) = nw (l.getD (2 * i) 0) ∧ wd l i >>> (32 : Nat) = nw (l.getD (2 * i + 1) 0) := by
  have h1 := getD_lt h (2 * i); have h2 := getD_lt h (2 * i + 1)
  constructor
  · exact BitVec.eq_of_toNat_eq (by rw [low32, wd_toNat h, h1.1]; omega)
  · exact BitVec.eq_of_toNat_eq (by rw [shr32, wd_toNat h, h2.1]; omega)

theorem nw_zero_iff {x : Nat} (h : x < 2 ^ 32) : nw x = 0 ↔ x = 0 := ⟨fun e => nw_inj h (by decide) e, fun e => by rw [e]; rfl⟩

/-- A partial sum stays below the whole one. -/
theorem part_lt {A V P w r M T : Nat} (hT : A + V * T < M) (h : P * w + r = T) : A + P * (w * V) < M := by
  have : V * (P * w) ≤ V * T := Nat.mul_le_mul_left _ (by omega)
  have e : P * (w * V) = V * (P * w) := by grind
  omega

set_option maxHeartbeats 2000000 in
/-- **`bg_mac`**: the product is added. -/
theorem bg_mac_wp {s : St σ} {m0 : W → W} {pa pb pr : W} {N : Nat} {out a b : List Nat} (hS : Slot C pr N) (N2 : N % 2 = 0) (hA : Arr C m0 s.mem pr N out) (hM : out.length ≤ N) (hl : N < 2 ^ 31)
    (ha : Src C m0 pa a) (hb : Src C m0 pb b) (aa : Dis pa a.length pr N) (ab : Dis pb b.length pr N) (a8 : pa.toNat % 8 = 0) (b8 : pb.toNat % 8 = 0)
    (hi : a.length + b.length ≤ out.length) (hT : val out + val a * val b < 2 ^ (32 * out.length)) :
    wp (Nm.l_bg_mac C pa (nw a.length) pb (nw b.length) pr) (fun _ s' => s'.ffi = s.ffi ∧ ∃ out', Arr C m0 s'.mem pr N out' ∧ out'.length = out.length ∧
      val out' = val out + val a * val b) X s := by
  show wp (Nm.s_bg_mac C _ _ _ _ _).1 _ _ _
  dsimp only [Nm.s_bg_mac]
  have ha' := hA.out' hS N2 ha aa
  have hb' := hA.out' hS N2 hb ab
  refine wp_retS (wp_seqI (fun vs s' => s'.ffi = s.ffi ∧ s'.mem = s.mem ∧ ∃ p1 l1 p2 l2, vs = [p1, nw l1.length, p2, nw l2.length, pr] ∧ Src C m0 p1 l1 ∧ Src C m0 p2 l2 ∧ Dis p1 l1.length pr N ∧
    Dis p2 l2.length pr N ∧ p2.toNat % 8 = 0 ∧ l1.length + l2.length ≤ out.length ∧ val l1 * val l2 = val a * val b) ?_ ?_)
  · refine wp_ite (fun _ => ?_) fun _ => wp_pure ⟨rfl, rfl, pa, a, pb, b, rfl, ha, hb, aa, ab, b8, hi, rfl⟩
    refine wp_call ((bg_nz_wp (s := s.dec) ha' a8 (by omega)).imp ?_ fun _ _ _ x => wp_throw x)
    rintro w1 s1 ⟨e1, e2⟩
    refine wp_popS (wp_call ((bg_nz_wp (s := s1.dec) (l := b) (by rw [show s1.dec.mem = s.mem from e2]; exact hb') b8 (by omega)).imp ?_ fun _ _ _ x => wp_throw x))
    rintro w2 s2 ⟨e3, e4⟩
    refine wp_ite (fun _ => wp_pure ?_) fun _ => wp_pure ?_
    · exact ⟨e3.trans e1, e4.trans e2, pb, b, pa, a, rfl, hb, ha, ab, aa, a8, by omega, Nat.mul_comm _ _⟩
    · exact ⟨e3.trans e1, e4.trans e2, pa, a, pb, b, rfl, ha, hb, aa, ab, b8, hi, rfl⟩
  rintro vs ⟨m1, c1, f1⟩ ⟨e1, e2, p1, l1, p2, l2, rfl, h1, h2, a1, a2, p8, hi', hv⟩
  obtain rfl : m1 = s.mem := e2
  obtain rfl : f1 = s.ffi := e1
  rw [← hv] at hT ⊢
  clear hv ha hb aa ab a8 b8 ha' hb' hi
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  rw [half8 (by omega), shl_off4]
  refine wp_popS (wp_seqI (fun vs s' => vs = [p2 + off4 (2 * (l2.length / 2)), p1 + off4 l1.length, p1, nw l1.length, p2 + off4 (2 * (l2.length / 2)), nw l2.length, pr + off4 (2 * (l2.length / 2))] ∧
      s'.ffi = s.ffi ∧ ∃ out', Arr C m0 s'.mem pr N out' ∧ out'.length = out.length ∧ val out' = val out + val l1 * val (l2.take (2 * (l2.length / 2)))) ?_ ?_)
  · refine wp_it (s := ⟨s.mem, c1, s.ffi⟩) (n := l2.length / 2) (lo := 0) (fun k (_ : Unit) => [p2 + off4 (2 * (l2.length / 2)), p1 + off4 l1.length, p1, nw l1.length, p2 + off4 (2 * k), nw l2.length, pr + off4 (2 * k)])
      (fun k _ s' => s'.ffi = s.ffi ∧ ∃ out', Arr C m0 s'.mem pr N out' ∧ out'.length = out.length ∧ val out' = val out + val l1 * val (l2.take (2 * k))) ?_ ?_ (fun _ _ q => ⟨rfl, q⟩) (Nat.zero_le _)
      (c0 := ()) ⟨rfl, out, hA, rfl, by simp [val]⟩ (by rw [Nat.mul_zero, at0, at0])
    · intro k _ s' hk
      refine ⟨_, rfl, c_ne ?_⟩
      show p2 + off4 (2 * k) = p2 + off4 (2 * (l2.length / 2)) ↔ _
      rw [at_inj (by omega) (by omega)]; omega
    · rintro k _ s2 hk ⟨e2, out', hA', hol', hv'⟩
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      refine wp_ev (a := wd l2 k) (by exact (hA'.out' hS N2 h2 a2).rd2 p8 (by omega)) ?_
      obtain ⟨w1, w2⟩ := wd_split h2.lim k
      obtain ⟨y0, y0l⟩ := getD_lt h2.lim (2 * k); obtain ⟨y1, y1l⟩ := getD_lt h2.lim (2 * k + 1)
      have wn := wd_toNat h2.lim k
      have vs2 := val_take_w h2.lim k
      -- the target is within the bound
      have hsp := val_split l2 (2 * k + 2) (by omega)
      have hT2 : val out' + 2 ^ (32 * (2 * k)) * ((wd l2 k).toNat * val l1) < 2 ^ (32 * out'.length) := by
        rw [hol', hv']
        have : val l1 * val (l2.take (2 * k)) + 2 ^ (32 * (2 * k)) * ((wd l2 k).toNat * val l1) = val l1 * val (l2.take (2 * k + 2)) := by rw [vs2]; grind
        have h3 : val l1 * val (l2.take (2 * k + 2)) ≤ val l1 * val l2 := Nat.mul_le_mul_left _ (by omega)
        omega
      have fin : ∀ s3 : St σ, s3.ffi = s2.ffi → (∃ o3, Arr C m0 s3.mem pr N o3 ∧ o3.length = out'.length ∧ val o3 = val out' + 2 ^ (32 * (2 * k)) * ((wd l2 k).toNat * val l1)) →
          s3.ffi = s.ffi ∧ ∃ out', Arr C m0 s3.mem pr N out' ∧ out'.length = out.length ∧ val out' = val out + val l1 * val (l2.take (2 * (k + 1))) := fun s3 f1 ⟨o3, f2, f3, f4⟩ =>
        ⟨f1.trans e2, o3, f2, f3.trans hol', by rw [f4, hv', show 2 * (k + 1) = 2 * k + 2 by omega, vs2]; grind⟩
      refine wp_popS (wp_seqI (fun vs s' => ∃ v, vs = [v, p2 + off4 (2 * (l2.length / 2)), p1 + off4 l1.length, p1, nw l1.length, p2 + off4 (2 * k), nw l2.length, pr + off4 (2 * k)] ∧
        s'.ffi = s.ffi ∧ ∃ out', Arr C m0 s'.mem pr N out' ∧ out'.length = out.length ∧ val out' = val out + val l1 * val (l2.take (2 * (k + 1)))) ?_ ?_)
      · refine wp_ite (fun z => wp_pure ⟨_, rfl, fin s2.dec rfl ⟨out', hA', rfl, by rw [show wd l2 k = 0 from z]; simp⟩⟩) fun z0 => ?_
        rw [w2, w1]
        refine wp_ite (fun z => ?_) fun z1 => wp_ite (fun z => ?_) fun z2 => ?_
        · have z : l2.getD (2 * k + 1) 0 = 0 := (nw_zero_iff y1l).mp z
          have wn' : (wd l2 k).toNat = l2.getD (2 * k) 0 := by rw [wn, z]; omega
          refine wp_popS (wp_call ((bg_row1_wp (s := St.dec s2.dec) hS N2 hA' (by omega) (by omega) h1 a1 y0l (by omega) (by rw [Nat.mul_assoc, ← wn']; exact hT2)).imp ?_ fun _ _ _ x => wp_throw x))
          rintro w s3 ⟨f1, o3, f2, f3, f4⟩
          exact wp_pure ⟨_, rfl, fin s3 f1 ⟨o3, f2, f3, by rw [f4, wn', Nat.mul_assoc]⟩⟩
        · have z : l2.getD (2 * k) 0 = 0 := (nw_zero_iff y0l).mp z
          have wn' : (wd l2 k).toNat = 2 ^ 32 * l2.getD (2 * k + 1) 0 := by rw [wn, z]; omega
          have e5 : 2 ^ (32 * (2 * k + 1)) * l2.getD (2 * k + 1) 0 * val l1 = 2 ^ (32 * (2 * k)) * ((wd l2 k).toNat * val l1) := by rw [wn', two_pow32]; grind
          rw [at4]
          refine wp_popS (wp_call ((bg_row1_wp (s := St.dec s2.dec) hS N2 hA' (by omega) (by omega) h1 a1 y1l (by omega) (by rw [e5]; exact hT2)).imp ?_ fun _ _ _ x => wp_throw x))
          rintro w s3 ⟨f1, o3, f2, f3, f4⟩
          exact wp_pure ⟨_, rfl, fin s3 f1 ⟨o3, f2, f3, by rw [f4, e5]⟩⟩
        · have e5 : (0 : W).toNat + (l2.getD (2 * k) 0 + 2 ^ 32 * l2.getD (2 * k + 1) 0) * val l1 = (wd l2 k).toNat * val l1 := by rw [wn]; exact Nat.zero_add _
          refine wp_popS (wp_call ((bg_row2_wp (s := St.dec s2.dec) hS N2 hA' (by omega) (by omega) h1 a1 y0l y1l (by decide) (by omega) (by rw [e5]; exact hT2)).imp ?_ fun _ _ _ x => wp_throw x))
          rintro w s3 ⟨f1, o3, f2, f3, f4⟩
          exact wp_pure ⟨_, rfl, fin s3 f1 ⟨o3, f2, f3, by rw [f4, e5]⟩⟩
      · rintro vs s3 ⟨v, rfl, h3⟩
        refine wp_pure ⟨(), ?_, h3⟩
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ, List.tail_cons]
        rw [at8, at8]; rfl
  rintro vs s2 ⟨rfl, e2, out', hA', hol', hv'⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  refine wp_seqI (fun vs s' => s'.ffi = s.ffi ∧ ∃ out', Arr C m0 s'.mem pr N out' ∧ out'.length = out.length ∧ val out' = val out + val l1 * val l2) ?_ fun _ _ q => wp_pure q
  refine wp_ite (fun q => wp_pure ⟨e2, out', hA', hol', ?_⟩) fun q => ?_
  · have := (odd_iff (by omega)).mp q
    rw [hv', List.take_of_length_le (by omega)]
  · have hod : l2.length % 2 ≠ 0 := fun z => q ((odd_iff (by omega)).mpr z)
    obtain ⟨y0, y0l⟩ := getD_lt h2.lim (2 * (l2.length / 2))
    have hx := get_getD (l := l2) (i := 2 * (l2.length / 2)) (by omega)
    have vs2 := val_take_succ hx
    rw [show 2 * (l2.length / 2) + 1 = l2.length by omega, List.take_length] at vs2
    have e5 : val out' + 2 ^ (32 * (2 * (l2.length / 2))) * l2.getD (2 * (l2.length / 2)) 0 * val l1 = val out + val l1 * val l2 := by rw [hv', vs2]; grind
    refine wp_ev (a := nw (l2.getD (2 * (l2.length / 2)) 0)) (by exact (hA'.out' hS N2 h2 a2).rd hx) ?_
    refine wp_call ((bg_row1_wp (s := s2.dec) hS N2 hA' (by omega) (by omega) h1 a1 y0l (by omega) (by rw [e5, hol']; exact hT)).imp ?_ fun _ _ _ x => wp_throw x)
    rintro w s3 ⟨f1, o3, f2, f3, f4⟩
    exact wp_pure ⟨f1.trans e2, o3, f2, f3.trans hol', by rw [f4, e5]⟩

end ConPanqueque.Lift.Big

#print axioms ConPanqueque.Lift.Big.bg_mac_wp
