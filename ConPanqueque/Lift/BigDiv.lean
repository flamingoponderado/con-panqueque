import ConPanqueque.Lift.BigArith

/-!
# Division by estimates

The arithmetic behind the division of big numbers: a quotient digit by a precomputed reciprocal (Moeller and Granlund, algorithm 4), and the estimate of a digit in Knuth's
algorithm D.  Digits have 32 bits.
-/

namespace ConPanqueque.Lift.Big

/-- `v` is the reciprocal of the normalised digit `d`. -/
def Recip (d v : Nat) : Prop := 2 ^ 31 ≤ d ∧ d < 2 ^ 32 ∧ ∃ K, 1 ≤ K ∧ K ≤ d ∧ (v + 2 ^ 32) * d + K = 2 ^ 64

theorem Recip.lt {d v : Nat} (h : Recip d v) : v < 2 ^ 32 := by
  obtain ⟨h1, h2, K, h3, h4, h5⟩ := h
  rcases Nat.lt_or_ge v (2 ^ 32) with c | c
  · exact c
  · have := Nat.mul_le_mul (show 2 ^ 33 ≤ v + 2 ^ 32 by omega) h1
    omega

/-- The estimate of the digit and of the remainder. -/
theorem div21_est {d v u1 u0 q : Nat} (h : Recip d v) (h1 : u1 < d) (h0 : u0 < 2 ^ 32) (hq : q = v * u1 + (u1 * 2 ^ 32 + u0)) :
    q < 2 ^ 64 ∧ ((q / 2 ^ 32 + 1) * d ≤ u1 * 2 ^ 32 + u0 → u1 * 2 ^ 32 + u0 - (q / 2 ^ 32 + 1) * d < 2 ^ 32 ∧
      (q % 2 ^ 32 < u1 * 2 ^ 32 + u0 - (q / 2 ^ 32 + 1) * d → u1 * 2 ^ 32 + u0 - (q / 2 ^ 32 + 1) * d + d < 2 ^ 32)) ∧
      (u1 * 2 ^ 32 + u0 < (q / 2 ^ 32 + 1) * d → (q / 2 ^ 32 + 1) * d ≤ u1 * 2 ^ 32 + u0 + d ∧ q % 2 ^ 32 + (q / 2 ^ 32 + 1) * d < u1 * 2 ^ 32 + u0 + 2 ^ 32) := by
  obtain ⟨h2, h3, K, k1, k2, k3⟩ := h
  obtain ⟨e, he⟩ : ∃ e, d + e = 2 ^ 32 := ⟨2 ^ 32 - d, by omega⟩
  obtain ⟨q1, hq1⟩ : ∃ q1, q1 = q / 2 ^ 32 := ⟨_, rfl⟩
  obtain ⟨q0, hq0⟩ : ∃ q0, q0 = q % 2 ^ 32 := ⟨_, rfl⟩
  have hdm : q = 2 ^ 32 * q1 + q0 := by rw [hq1, hq0]; exact (Nat.div_add_mod _ _).symm
  have q0l : q0 < 2 ^ 32 := by rw [hq0]; exact Nat.mod_lt _ (by decide)
  rw [← hq1, ← hq0]
  -- the products
  have p1 : u1 * ((v + 2 ^ 32) * d) + u1 * K = u1 * 2 ^ 64 := by rw [← Nat.mul_add, k3]
  have p2 : q * d = u1 * ((v + 2 ^ 32) * d) + u0 * d := by rw [hq]; grind
  have p3 : q * d = 2 ^ 32 * (q1 * d) + q0 * d := by rw [hdm]; grind
  have p4 : u0 * d + u0 * e = u0 * 2 ^ 32 := by rw [← Nat.mul_add, he]
  have p5 : (q1 + 1) * d = q1 * d + d := by grind
  have p6 : u1 * K ≤ (d - 1) * d := Nat.mul_le_mul (by omega) k2
  have p7 : (d - 1) * d + d = d * d := by rw [Nat.sub_one_mul]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left d (by omega))
  have p8 : u0 * e + e ≤ 2 ^ 32 * e := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right e h0
  have p9 : d * d + d * e = d * 2 ^ 32 := by rw [← Nat.mul_add, he]
  have p10 : d * e + e * e = 2 ^ 32 * e := by rw [← Nat.add_mul, he]
  refine ⟨?_, fun hx => ?_, fun hx => ?_⟩
  · -- the product with the reciprocal fits
    have : (u1 + 1) * (v + 2 ^ 32) * d ≤ d * ((v + 2 ^ 32) * d) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ h1
    have g : (u1 + 1) * (v + 2 ^ 32) ≤ (v + 2 ^ 32) * d := Nat.le_of_mul_le_mul_left (by rw [Nat.mul_comm d]; exact this) (show 0 < d by omega)
    have g2 : (u1 + 1) * (v + 2 ^ 32) = v * u1 + u1 * 2 ^ 32 + v + 2 ^ 32 := by grind
    omega
  · obtain ⟨R, hR⟩ : ∃ R, u1 * 2 ^ 32 + u0 = (q1 + 1) * d + R := ⟨_, (Nat.add_sub_cancel' hx).symm⟩
    rw [hR, Nat.add_sub_cancel_left]
    have key : R < e ∨ R < q0 := by
      rcases Nat.lt_or_ge R e with c | c
      · exact .inl c
      rcases Nat.lt_or_ge R q0 with c2 | c2
      · exact .inr c2
      have r1 : d * q0 ≤ d * R := Nat.mul_le_mul_left d c2
      have r2 : e * e ≤ e * R := Nat.mul_le_mul_left e c
      have r3 : d * R + e * R = 2 ^ 32 * R := by rw [← Nat.add_mul, he]
      rw [Nat.mul_comm d q0] at r1
      omega
    exact ⟨by omega, fun _ => by omega⟩
  · obtain ⟨T, hT, hT0⟩ : ∃ T, (q1 + 1) * d = u1 * 2 ^ 32 + u0 + T ∧ 0 < T := ⟨(q1 + 1) * d - (u1 * 2 ^ 32 + u0), by omega, by omega⟩
    have r0 : 2 ^ 32 * T + q0 * d ≤ 2 ^ 32 * d := by omega
    refine ⟨by omega, ?_⟩
    rcases Nat.lt_or_ge (q0 + T) (2 ^ 32) with c | c
    · omega
    · have r1 := Nat.mul_le_mul_right d c
      rw [Nat.add_mul] at r1
      have r2 : T * d + T * e = 2 ^ 32 * T := by rw [← Nat.mul_add, he, Nat.mul_comm]
      have r3 : 0 < T * e := Nat.mul_pos hT0 (by omega)
      omega

/-- One digit: the value of the corrected estimate. -/
theorem div21_val {d v u1 u0 q q1 r q2 r2 q3 r3 : Nat} (h : Recip d v) (h1 : u1 < d) (h0 : u0 < 2 ^ 32) (hq : q = v * u1 + (u1 * 2 ^ 32 + u0))
    (e1 : q1 = (q / 2 ^ 32 + 1) % 2 ^ 32) (er : r < 2 ^ 32) (er' : (r + q1 * d) % 2 ^ 32 = u0)
    (e2 : q % 2 ^ 32 < r → q2 = (q1 + 2 ^ 32 - 1) % 2 ^ 32 ∧ r2 = (r + d) % 2 ^ 32) (e2' : ¬ q % 2 ^ 32 < r → q2 = q1 ∧ r2 = r)
    (e3 : d ≤ r2 → q3 = q2 + 1 ∧ r3 = r2 - d) (e3' : ¬ d ≤ r2 → q3 = q2 ∧ r3 = r2) : q3 * d + r3 = u1 * 2 ^ 32 + u0 ∧ r3 < d ∧ q3 < 2 ^ 32 := by
  obtain ⟨g1, g2, g3⟩ := div21_est h h1 h0 hq
  obtain ⟨n, hn⟩ : ∃ n, n = q / 2 ^ 32 := ⟨_, rfl⟩
  rw [← hn] at g2 g3 e1
  have hnl : n < 2 ^ 32 := by omega
  obtain ⟨h2, h3, -⟩ := h
  have ub : u1 * 2 ^ 32 + u0 < 2 ^ 32 * d := by omega
  -- the congruence, without the reduction of the digit
  have hr : (r + (n + 1) * d) % 2 ^ 32 = u0 := by
    rcases Nat.lt_or_ge (n + 1) (2 ^ 32) with c | c
    · rw [Nat.mod_eq_of_lt c] at e1; rwa [e1] at er'
    · have : n + 1 = 2 ^ 32 := by omega
      rw [this] at e1 ⊢
      rw [e1, Nat.mod_self, Nat.zero_mul] at er'
      omega
  have hs : (n + 1) * d = n * d + d := by grind
  have qlt : ∀ x, x * d ≤ u1 * 2 ^ 32 + u0 → x < 2 ^ 32 := fun x hx => by
    rcases Nat.lt_or_ge x (2 ^ 32) with c | c
    · exact c
    · have := Nat.mul_le_mul_right d c; omega
  have hs2 : (n + 2) * d = n * d + d + d := by grind
  rcases Nat.lt_or_ge (u1 * 2 ^ 32 + u0) ((n + 1) * d) with c | c
  · obtain ⟨g3, g4⟩ := g3 c
    have rv : r = u1 * 2 ^ 32 + u0 + 2 ^ 32 - (n + 1) * d := by omega
    obtain ⟨a1, a2⟩ := e2 (by omega)
    have r2v : r2 = u1 * 2 ^ 32 + u0 - n * d := by omega
    have q2v : q2 = n := by omega
    obtain ⟨a3, a4⟩ := e3' (by omega)
    rw [a3, a4, q2v]
    exact ⟨by omega, by omega, hnl⟩
  · obtain ⟨g4, g5⟩ := g2 c
    have rv : r = u1 * 2 ^ 32 + u0 - (n + 1) * d := by omega
    have n1 := qlt _ c
    rw [Nat.mod_eq_of_lt n1] at e1
    by_cases hc : q % 2 ^ 32 < r
    · obtain ⟨a1, a2⟩ := e2 hc
      have := g5 (by omega)
      have r2v : r2 = u1 * 2 ^ 32 + u0 - n * d := by omega
      obtain ⟨a3, a4⟩ := e3 (by omega)
      have : q3 = n + 1 := by omega
      rw [this]; exact ⟨by omega, by omega, n1⟩
    · obtain ⟨a1, a2⟩ := e2' hc
      by_cases hd : d ≤ r2
      · obtain ⟨a3, a4⟩ := e3 hd
        have : q3 = n + 2 := by omega
        rw [this]; exact ⟨by omega, by omega, qlt _ (by omega)⟩
      · obtain ⟨a3, a4⟩ := e3' hd
        have : q3 = n + 1 := by omega
        rw [this]; exact ⟨by omega, by omega, n1⟩

/-! ### The estimate of algorithm D -/

/-- The estimate is lowered only when it is too large. -/
theorem est_down {P vt vs vl u2 u1 u0 ul q r : Nat} (hq : q * vt + r = u2 * 2 ^ 32 + u1) (hc : r * 2 ^ 32 + u0 < q * vs) (hu : ul < P) :
    ((u2 * 2 ^ 32 + u1) * 2 ^ 32 + u0) * P + ul < q * ((vt * 2 ^ 32 + vs) * P + vl) := by
  have h1 : (u2 * 2 ^ 32 + u1) * 2 ^ 32 + u0 + 1 ≤ q * (vt * 2 ^ 32 + vs) := by
    have : q * (vt * 2 ^ 32 + vs) = q * vt * 2 ^ 32 + q * vs := by grind
    omega
  have h2 := Nat.mul_le_mul_right P h1
  have h3 : q * (vt * 2 ^ 32 + vs) * P ≤ q * ((vt * 2 ^ 32 + vs) * P + vl) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left q (Nat.le_add_right _ _)
  have h4 : ((u2 * 2 ^ 32 + u1) * 2 ^ 32 + u0 + 1) * P = ((u2 * 2 ^ 32 + u1) * 2 ^ 32 + u0) * P + P := by grind
  omega

/-- The estimate that remains is too large by at most one. -/
theorem est_ok {P vt vs vl u2 u1 u0 ul q r : Nat} (hq : q * vt + r = u2 * 2 ^ 32 + u1) (hc : q * vs ≤ r * 2 ^ 32 + u0) (hv : vl < P) (hvt : 1 ≤ vt) (hql : q < 2 ^ 32) :
    q * ((vt * 2 ^ 32 + vs) * P + vl) ≤ ((u2 * 2 ^ 32 + u1) * 2 ^ 32 + u0) * P + ul + ((vt * 2 ^ 32 + vs) * P + vl) := by
  have h1 : q * (vt * 2 ^ 32 + vs) ≤ (u2 * 2 ^ 32 + u1) * 2 ^ 32 + u0 := by
    have : q * (vt * 2 ^ 32 + vs) = q * vt * 2 ^ 32 + q * vs := by grind
    omega
  have h2 := Nat.mul_le_mul_right P h1
  have h3 : q * ((vt * 2 ^ 32 + vs) * P + vl) = q * (vt * 2 ^ 32 + vs) * P + q * vl := by grind
  have h4 : q * vl ≤ (vt * 2 ^ 32 + vs) * P := Nat.mul_le_mul (by omega) (Nat.le_of_lt hv)
  omega

end ConPanqueque.Lift.Big
