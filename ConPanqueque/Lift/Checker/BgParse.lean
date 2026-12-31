import ConPanqueque.Lift.Checker.LnConst
import ConPanqueque.Lift.Checker.LnNat
import ConPanqueque.Lift.Checker.BigMul
import ConPanqueque.Lift.Checker.BigBits
import ConPanqueque.Lift.Checker.BigDig

/-!
# the number spelled by decimal digits

`bg_parse`: nine digits at a time, `r = r * 10 ^ i + chunk`.
-/

namespace ConPanqueque.Lift.Big
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_toNat slot4_succ align8_toNat ld32_congr addK ne_of_toNat relName lo32_small)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open ConPanqueque.Lift.Txt (Bt dg dvf RdOk Bt_congr Bt_lt dvf_succ dvf_lt nw_add off_nat nw64 dig_step)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem dvf_add (F : Nat → Nat) : ∀ a b d z, dvf F d (a + b) z = dvf F (d + a) b (dvf F d a z)
  | 0, b, d, z => by rw [Nat.zero_add]; rfl
  | a + 1, b, d, z => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    show dvf F (d + 1) (a + b) (10 * z + F d) = dvf F (d + (a + 1)) b (dvf F (d + 1) a (10 * z + F d))
    rw [dvf_add F a b, show d + 1 + a = d + (a + 1) by omega]

theorem dvf_lin (F : Nat → Nat) (d z : Nat) : ∀ n, dvf F d n z = z * 10 ^ n + dvf F d n 0
  | 0 => by show z = z * 1 + 0; omega
  | n + 1 => by rw [dvf_succ, dvf_succ, dvf_lin F d z n, Nat.pow_succ]; grind

theorem scale_step {P v' v x m c T A B c0 : Nat} (h1 : v' + P * x = v + P * (T % 2 ^ 32)) (h2 : T = c + x * m) (h3 : v + P * c = A * m + c0 + P * (x + 2 ^ 32 * B)) :
    v' + P * 2 ^ 32 * (T / 2 ^ 32) = (A + P * x) * m + c0 + P * 2 ^ 32 * B := by
  have := Nat.div_add_mod T (2 ^ 32)
  have e : P * T = P * (2 ^ 32 * (T / 2 ^ 32) + T % 2 ^ 32) := by rw [this]
  grind

theorem scale_word {c : W} {x m : Nat} (hc : c.toNat < 2 ^ 32) (hx : x < 2 ^ 32) (hm : m < 2 ^ 32) :
    (c + nw x * nw m).toNat = c.toNat + x * m ∧ (c.toNat + x * m) / 2 ^ 32 < 2 ^ 32 := by
  have h := mul_word hc hx hm (o := 0) (by decide)
  rw [show c + nw x * nw m + nw 0 = c + nw x * nw m from BitVec.add_zero _] at h; exact h

theorem mul10 {i : Nat} (h : i < 9) : nw (10 ^ i) * 10 = nw (10 ^ (i + 1)) := by
  have p : 10 ^ i ≤ 10 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, nw64 (by omega), nw64 (by rw [Nat.pow_succ]; omega), show (10 : W).toNat = 10 from rfl, Nat.pow_succ]; omega

theorem mul10' (c : W) : c * 10 = c <<< (3 : Nat) + c <<< (1 : Nat) := by bv_omega

/-- **`bg_parse`**: the number that the digits spell. -/
theorem bg_parse_wp {N keep : Nat} {off : Nat → Nat} {L : Nat → List Nat} (hC : Region.Dom C) (hB : DomB C) (hD : DomS C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} (h : BigC C s.mem N off L keep) (hf : DropOk s.ffi relName)
    {p : W} {n : Nat} (hr : RdOk C p n) (hp : p.toNat + n ≤ 86973087744) {d k : Nat} (hdk : d + k ≤ n) (hk : ∀ i, i < k → dg (Bt s.mem p) (d + i) ≤ 9) :
    wp (Nm.l_bg_parse C (p + nw d) (nw k)) (NPost C N off L keep (dvf (dg (Bt s.mem p)) d k 0) s) X s := by
  show wp (Nm.s_bg_parse C _ _).1 _ _ _
  dsimp only [Nm.s_bg_parse]
  have hS : Slot C 139049574400 33555456 := slotS hD (k := 2) (by decide) (by decide)
  have e2 : (139049574400 : W).toNat = 139049574400 := rfl
  have hB' := Bt_lt s.mem p
  have rl := hr.lt
  have hlt : ∀ {a b}, a ≤ n → b ≤ n → (p + nw a < p + nw b ↔ a < b) := fun ha hb => by rw [BitVec.lt_def, off_nat (by omega), off_nat (by omega)]; omega
  rw [show p + nw d + nw k = p + nw (d + k) from nw_add p d k]
  refine wp_retS (wp_seqI (fun vs s' => s'.ffi = s.ffi ∧ ∃ l w, vs = [p + nw (d + k), nw l.length, w, nw k] ∧ Arr C s.mem s'.mem 139049574400 33555456 l ∧ l.length ≤ 33554432 ∧ val l = dvf (dg (Bt s.mem p)) d k 0) ?_ ?_)
  · refine wp_while (fun vs s' => s'.ffi = s.ffi ∧ ∃ j l, j ≤ k ∧ vs = [p + nw (d + k), nw l.length, p + nw (d + j), nw k] ∧ Arr C s.mem s'.mem 139049574400 33555456 l ∧ l.length ≤ 33554432 ∧ val l = dvf (dg (Bt s.mem p)) d j 0) ?_
      ⟨rfl, 0, [], Nat.zero_le _, rfl, .start hS, Nat.zero_le _, rfl⟩
    rintro _ s1 ⟨f1, j, l, hj, rfl, hA, hl, hv⟩
    refine ⟨if j < k then 1 else 0, by simp only [List.getD_cons_zero, List.getD_cons_succ, hlt (a := d + j) (b := d + k) (by omega) (by omega), Nat.add_lt_add_iff_left], fun c => ?_, fun c => ?_⟩
    · have : ¬ j < k := fun z => by rw [ite_eq_left z] at c; exact absurd c (by decide)
      obtain rfl : j = k := by omega
      exact ⟨f1, l, _, rfl, hA, hl, hv⟩
    have jk : j < k := Decidable.not_not.mp fun z => c (ite_eq_right z)
    clear c
    refine wp_popS ?_
    -- the next digits
    refine wp_seqI (fun vs s' => s'.ffi = s.ffi ∧ s'.mem = s1.mem ∧ ∃ i, i ≤ 9 ∧ j + i ≤ k ∧ vs = [nw i, nw (10 ^ i), nw (dvf (dg (Bt s.mem p)) (d + j) i 0), p + nw (d + k), nw l.length, p + nw (d + j + i), nw k]) ?_ ?_
    · refine wp_while (fun vs s' => s'.ffi = s.ffi ∧ s'.mem = s1.mem ∧ ∃ i, i ≤ 9 ∧ j + i ≤ k ∧ vs = [nw i, nw (10 ^ i), nw (dvf (dg (Bt s.mem p)) (d + j) i 0), p + nw (d + k), nw l.length, p + nw (d + j + i), nw k]) ?_
        ⟨f1, rfl, 0, by decide, hj, rfl⟩
      rintro _ s2 ⟨f2, m2, i, i9, ik, rfl⟩
      have c1 : nw i < 9 ↔ i < 9 := by rw [BitVec.lt_def, nw64 (by omega), show (9 : W).toNat = 9 from rfl]
      refine ⟨if i < 9 ∧ j + i < k then 1 else 0, ?_, fun c => ⟨f2, m2, i, i9, ik, rfl⟩, fun c => ?_⟩
      · simp only [List.getD_cons_zero, List.getD_cons_succ, hlt (a := d + j + i) (b := d + k) (by omega) (by omega), c1]
        by_cases a1 : i < 9 <;> by_cases a2 : j + i < k
        · rw [ite_eq_left a1, ite_eq_left (by omega), ite_eq_left ⟨a1, a2⟩]; rfl
        · rw [ite_eq_left a1, ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
        · rw [ite_eq_right a1, ite_eq_left (by omega), ite_eq_right (by omega)]; rfl
        · rw [ite_eq_right a1, ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
      obtain ⟨a1, a2⟩ : i < 9 ∧ j + i < k := Decidable.not_not.mp fun z => c (ite_eq_right z)
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
      have eB : Bt s2.mem p (d + j + i) = Bt s.mem p (d + j + i) := Bt_congr hp (fun q hq => by rw [m2]; exact hA.same q (by omega)) (by omega)
      have kd : ∀ a, a < i + 1 → dg (Bt s.mem p) (d + j + a) ≤ 9 := fun a ha => by rw [Nat.add_assoc]; exact hk (j + a) (by omega)
      have h8 := dvf_lt i fun a ha => kd a (by omega)
      have p8 : 10 ^ i ≤ 10 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
      refine wp_ev (hr.b (m := s2.mem) rfl (by omega)) (wp_pure ⟨f2, m2, i + 1, a1, a2, ?_⟩)
      rw [eB, mul10 a1, mul10', dig_step (by omega) (hB' _) (kd i (by omega)), show p + nw (d + j + i) + 1 = p + nw (d + j + (i + 1)) from nw_add p _ 1, show nw i + 1 = nw (i + 1) from (BitVec.ofNat_add _ _).symm, dvf_succ]; rfl
    rintro _ s2 ⟨f2, m2, i, i9, ik, rfl⟩
    have h9 := dvf_lt i (F := dg (Bt s.mem p)) (d := d + j) fun a ha => by rw [Nat.add_assoc]; exact hk (j + a) (by omega)
    have p9 : 10 ^ i ≤ 10 ^ 9 := Nat.pow_le_pow_right (by decide) i9
    have ev : dvf (dg (Bt s.mem p)) d (j + i) 0 = val l * 10 ^ i + dvf (dg (Bt s.mem p)) (d + j) i 0 := by rw [dvf_add, dvf_lin, ← hv]
    generalize dvf (dg (Bt s.mem p)) (d + j) i 0 = c0 at *
    generalize 10 ^ i = m at *
    have hA : Arr C s.mem s2.mem 139049574400 33555456 l := by rw [m2]; exact hA
    refine wp_popS ?_
    simp only [List.getD_cons_zero, List.getD_cons_succ, shl_off4]
    -- times a power of ten, plus them
    refine wp_seqI (fun vs s' => ∃ c : W, vs = [off4 l.length, off4 l.length, nw i, nw m, c, p + nw (d + k), nw l.length, p + nw (d + j + i), nw k] ∧ s'.ffi = s.ffi ∧ c.toNat < 2 ^ 32 ∧ ∃ O, Arr C s.mem s'.mem 139049574400 33555456 O ∧ O.length = l.length ∧
      val O + 2 ^ (32 * l.length) * c.toNat = val l * m + c0) ?_ ?_
    · refine wp_up (n := l.length) (lo := 0) (fun t c => [off4 l.length, off4 t, nw i, nw m, c, p + nw (d + k), nw l.length, p + nw (d + j + i), nw k]) (fun t c s' => s'.ffi = s.ffi ∧ c.toNat < 2 ^ 32 ∧ ∃ O, Arr C s.mem s'.mem 139049574400 33555456 O ∧ O.length = l.length ∧
          (∀ a, t ≤ a → O[a]? = l[a]?) ∧ val O + 2 ^ (32 * t) * c.toNat = val (l.take t) * m + c0 + 2 ^ (32 * t) * val (l.drop t)) (by omega) (fun _ _ _ => rfl) ?_ ?_ (Nat.zero_le _) (c0 := nw c0)
        ⟨f2, by rw [nw64 (by omega)]; omega, l, hA, rfl, fun _ _ => rfl, by rw [nw64 (by omega)]; simp only [List.take_zero, List.drop_zero, val, Nat.mul_zero, Nat.pow_zero, Nat.one_mul, Nat.zero_mul, Nat.zero_add]; omega⟩
      · rintro t c s3 ht ⟨f3, hc, O, hO, lO, tO, vO⟩
        obtain ⟨x, hx⟩ := get_of ht
        have hxl := hA.src.lim.get hx
        obtain ⟨t1, t2⟩ := scale_word hc hxl (m := m) (by omega)
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
        have ho := (tO t (Nat.le_refl _)).trans hx
        refine wp_ev (a := nw x) (by exact hO.rd ho) ?_
        obtain ⟨m', g1, g2⟩ := hO.set hS (by omega) (j := t) (by omega) (c + nw x * nw m)
        refine wp_upd (m := m') g1 (wp_pure ⟨(c + nw x * nw m) >>> (32 : Nat), ?_, f3, ?_, _, g2, by rw [List.length_set]; exact lO, fun a ha => ?_, ?_⟩)
        · rw [show off4 t + 4 = off4 (t + 1) from off4_succ t]
        · rw [shr32, t1]; exact t2
        · rw [List.getElem?_set_ne (by omega)]; exact tO a (by omega)
        · rw [shr32, t1, val_take_succ hx, two_pow32]
          rw [drop_get hx, val] at vO
          exact scale_step (val_set _ ho) rfl vO
      · rintro c s3 ⟨f3, hc, O, hO, lO, -, vO⟩
        refine ⟨c, rfl, f3, hc, O, hO, lO, ?_⟩
        rw [vO, List.take_length, List.drop_length]; simp only [val, Nat.mul_zero, Nat.add_zero]
    rintro _ s3 ⟨c, rfl, f3, hc, O, hO, lO, vO⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
    refine wp_ite (fun z => wp_pure ⟨f3, j + i, O, ik, ?_, hO, by omega, ?_⟩) fun _ => ?_
    · rw [lO, ← Nat.add_assoc]; rfl
    · rw [ev, ← vO, z]; show _ = _ + _ * 0; omega
    obtain ⟨m', g1, g2⟩ := hO.push hS (by omega) c
    rw [lO] at g1
    refine wp_upd g1 (wp_ite (fun _ => wp_throw (hX _)) fun q => wp_pure ⟨f3, j + i, _, ik, ?_, g2, ?_, ?_⟩)
    · rw [List.length_append, lO, ← Nat.add_assoc, show nw l.length + 1 = nw (l.length + 1) from (BitVec.ofNat_add _ _).symm]; rfl
    · rw [show nw l.length + 1 = nw (l.length + 1) from (BitVec.ofNat_add _ _).symm, BitVec.lt_def, nw64 (by omega), show (33554432 : W).toNat = 33554432 from rfl] at q
      rw [List.length_append, lO]; exact Nat.not_lt.mp q
    · rw [val_snoc, lO, Nat.mod_eq_of_lt hc, vO, ev]
  · rintro _ s1 ⟨f1, l, w, rfl, hA, hl, hv⟩
    have := mk2' (X := X) (s1 := s) (s2 := s1.dec) hC hB hX h hf rfl (fun _ _ => rfl) f1 hA (Nat.le_refl _) (by omega)
    rw [List.take_length, hv] at this
    exact wp_call (this.imp (fun _ _ q => wp_pure q) fun _ _ _ x => wp_throw x)

end ConPanqueque.Lift.Big

#print axioms ConPanqueque.Lift.Big.bg_parse_wp
