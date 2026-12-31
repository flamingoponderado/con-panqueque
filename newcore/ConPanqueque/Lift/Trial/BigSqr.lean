import ConPanqueque.Lift.Trial.BigRow

/-!
# Trial: squares

`bg_sqr_raw`: every product of two limbs once, then twice their sum and the squares. `bg_sqr`: the same in halves for long numbers.
-/

namespace ConPanqueque.Lift.Big
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_toNat slot4_succ align8_toNat ld32_congr addK ne_of_toNat relName lo32_small)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- A list whose value needs its top limb. -/
theorem Top.of_ge {l : List Nat} {n : Nat} (hl : Lim l) (h : l.length = n + 1) (hv : 2 ^ (32 * n) ≤ val l) : Top l := by
  obtain ⟨a, x, rfl⟩ : ∃ a x, l = a ++ [x] := ⟨l.dropLast, l.getLast (List.length_pos_iff.mp (by omega)), (List.dropLast_concat_getLast _).symm⟩
  intro e
  rw [List.getLast?_concat] at e
  obtain rfl : x = 0 := Option.some.inj e
  have h1 := val_lt (l := a) fun y hy => hl y (List.mem_append_left _ hy)
  rw [List.length_append, List.length_singleton] at h
  rw [val_snoc, Nat.mul_zero, Nat.add_zero] at hv
  obtain rfl : a.length = n := by omega
  omega

/-- The sum of the squares of the limbs, at their places. -/
def sqs : List Nat → Nat
  | [] => 0
  | x :: l => x * x + 2 ^ 64 * sqs l

theorem sqs_snoc : ∀ (l : List Nat) (x : Nat), sqs (l ++ [x]) = sqs l + 2 ^ (64 * l.length) * (x * x)
  | [], x => by simp [sqs]
  | y :: l, x => by
    rw [List.cons_append, sqs, sqs, sqs_snoc l x, List.length_cons, Nat.mul_add 64, Nat.pow_add]
    grind

theorem sqs_take {l : List Nat} {j x : Nat} (hx : l[j]? = some x) : sqs (l.take (j + 1)) = sqs (l.take j) + 2 ^ (64 * j) * (x * x) := by
  have hj := (List.getElem?_eq_some_iff.mp hx).1
  rw [List.take_add_one, hx]
  show sqs (l.take j ++ [x]) = _
  rw [sqs_snoc, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]

theorem sq_rows {P B o2 o v x y R sq A cl ch : Nat} (h : 2 * v + sq + P * ((x + B * (y + B * R)) * (x + B * (y + B * R))) = A) (h1 : o2 + P * B * o = v + P * B * cl)
    (h2 : x * y + o = B * ch + cl) : 2 * (o2 + P * B * B * (ch + (x + B * y) * R)) + (sq + P * (x * x) + P * (B * B) * (y * y)) + P * (B * B) * (B * B) * (R * R) = A := by
  have e : P * B * (x * y + o) = P * B * (B * ch + cl) := by rw [h2]
  grind

theorem dbl_step {P Q T2 tc o sq x r tc' V : Nat} (h : T2 + P * tc = 2 * V + sq) (h1 : r + Q * tc' = 2 * o + tc + x * x) : T2 + P * r + P * Q * tc' = 2 * (V + P * o) + (sq + P * (x * x)) := by
  have e : P * (r + Q * tc') = P * (2 * o + tc + x * x) := by rw [h1]
  grind

/-- One step of the doubling. -/
theorem dbl_word {o t c : W} {x : Nat} (ht : t.toNat ≤ 1) (hc : c.toNat ≤ 1) (hx : x < 2 ^ 32) :
    ((o <<< (1 : Nat) ||| t) + c + nw x * nw x).toNat + 2 ^ 64 * ((o >>> (63 : Nat)).toNat +
        ((if (o <<< (1 : Nat) ||| t) + c < o <<< (1 : Nat) ||| t then (1 : W) else 0) |||
          if (o <<< (1 : Nat) ||| t) + c + nw x * nw x < (o <<< (1 : Nat) ||| t) + c then 1 else 0).toNat) = 2 * o.toNat + (t.toNat + c.toNat) + x * x ∧
      (o >>> (63 : Nat)).toNat ≤ 1 ∧
        ((if (o <<< (1 : Nat) ||| t) + c < o <<< (1 : Nat) ||| t then (1 : W) else 0) |||
          if (o <<< (1 : Nat) ||| t) + c + nw x * nw x < (o <<< (1 : Nat) ||| t) + c then 1 else 0).toNat ≤ 1 := by
  have ho := o.isLt
  have hm : x * x ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hxx : (nw x * nw x).toNat = x * x := by rw [BitVec.toNat_mul, nwT hx]; omega
  have hz : (o <<< (1 : Nat) ||| t).toNat = 2 * o.toNat % 2 ^ 64 + t.toNat := by
    have e1 : (o <<< (1 : Nat)).toNat = 2 ^ 1 * (o.toNat % 2 ^ 63) := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    rw [BitVec.toNat_or, e1, ← Nat.two_pow_add_eq_or_of_lt (i := 1) (by omega)]; omega
  have ht' : (o >>> (63 : Nat)).toNat = o.toNat / 2 ^ 63 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  generalize o <<< (1 : Nat) ||| t = z at *
  generalize nw x * nw x = q at *
  generalize x * x = xx at *
  rw [flag_or, ht']
  simp only [BitVec.lt_def, BitVec.toNat_add, hxx]
  split <;> omega

theorem shl3_off (i : Nat) : nw i <<< (3 : Nat) = off4 (2 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [nw, off4, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

theorem shl_off (j : Nat) : off4 j <<< (1 : Nat) = off4 (2 * j) := by
  apply BitVec.eq_of_toNat_eq
  simp only [off4, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

theorem shl_two (j : Nat) : nw j <<< (1 : Nat) = nw (2 * j) := by
  apply BitVec.eq_of_toNat_eq
  simp only [nw, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

/-- The limbs of the square. -/
structure SqR (C : Ctx) (m : W → W) (pr : W) (a : List Nat) (w : W) (out : List Nat) (n : Nat) : Prop where
  src : Src C m pr out
  len : out.length = 2 * a.length
  w_ : w = nw n
  n_ : n ≤ out.length
  v : val out = val a * val a
  vt : val (out.take n) = val a * val a

set_option maxHeartbeats 2000000 in
/-- **`bg_sqr_raw`** -/
theorem bg_sqr_raw_wp {s : St σ} {pa pr : W} {a : List Nat} (hS : Slot C pr (2 * a.length)) (ha : Src C s.mem pa a) (h0 : 0 < a.length) (hl : 2 * a.length < 2 ^ 31)
    (ap : Dis pa a.length pr (2 * a.length)) :
    wp (Nm.l_bg_sqr_raw C pa (nw a.length) pr) (fun w s' => s'.ffi = s.ffi ∧ ∃ out n, Arr C s.mem s'.mem pr (2 * a.length) out ∧ SqR C s'.mem pr a w out n ∧ (Top a → Top (out.take n))) X s := by
  show wp (Nm.s_bg_sqr_raw C _ _ _).1 _ _ _
  dsimp only [Nm.s_bg_sqr_raw]
  rw [shl3_off]
  have N2 : 2 * a.length % 2 = 0 := by omega
  refine wp_retS (wp_seqI (fun vs s' => vs = [0, pa, nw a.length, pr] ∧ s'.ffi = s.ffi ∧ Tgt C s.mem s'.mem pr (List.replicate (a.length * 2) 0)) (wp_popS ?_) ?_)
  · refine wp_it (n := a.length) (lo := 0) (fun k (_ : Unit) => [off4 (2 * a.length), off4 (2 * k), 0, pa, nw a.length, pr]) (fun k _ s' => s'.ffi = s.ffi ∧ Tgt C s.mem s'.mem pr (List.replicate (k * 2) 0))
      ?_ ?_ (fun _ _ q => ⟨rfl, q⟩) (Nat.zero_le _) (c0 := ()) ⟨rfl, .start hS⟩ rfl
    · intro k _ s' hk
      refine ⟨_, rfl, c_ne ?_⟩
      show off4 (2 * k) = off4 (2 * a.length) ↔ _
      exact ⟨fun e => by have := off4_inj (by omega) (by omega) e; omega, fun e => by rw [e]⟩
    · rintro k _ s1 hk ⟨e1, hT⟩
      obtain ⟨m', g1, g2⟩ := hT.push2 hS (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega) 0
      rw [List.length_replicate, Nat.mul_comm k 2] at g1
      refine wp_upd (m := m') (by exact g1) (wp_pure ⟨(), ?_, e1, ?_⟩)
      · show [_, off4 (2 * k) + 8, _, _, _, _] = _
        rw [off8]; rfl
      · rw [show (k + 1) * 2 = k * 2 + 1 + 1 by omega, List.replicate_succ', List.replicate_succ', List.append_assoc]; exact g2
  rintro vs s1 ⟨rfl, e1, hT1⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ, shl_off4]
  have hA1 := hT1.arr (N := 2 * a.length) (by rw [List.length_replicate]; omega)
  clear hT1
  refine wp_popS (wp_seqI (fun vs s' => vs = [pa + off4 a.length, nw (2 * (a.length / 2)), pa, nw a.length, pr] ∧ s'.ffi = s.ffi ∧ ∃ out, Arr C s.mem s'.mem pr (2 * a.length) out ∧ out.length = 2 * a.length ∧
    2 * val out + sqs (a.take (2 * (a.length / 2))) + 2 ^ (64 * (2 * (a.length / 2))) * (val (a.drop (2 * (a.length / 2))) * val (a.drop (2 * (a.length / 2)))) = val a * val a) ?_ ?_)
  · refine wp_it (n := a.length / 2) (lo := 0) (fun k (_ : Unit) => [pa + off4 a.length, nw (2 * k), pa, nw a.length, pr])
      (fun k _ s' => s'.ffi = s.ffi ∧ ∃ out, Arr C s.mem s'.mem pr (2 * a.length) out ∧ out.length = 2 * a.length ∧
        2 * val out + sqs (a.take (2 * k)) + 2 ^ (64 * (2 * k)) * (val (a.drop (2 * k)) * val (a.drop (2 * k))) = val a * val a)
      ?_ ?_ (fun _ _ q => ⟨rfl, q⟩) (Nat.zero_le _) (c0 := ()) ⟨e1, _, hA1, by rw [List.length_replicate]; omega, by simp [val_zeros, sqs]⟩ rfl
    · intro k _ s' hk
      refine ⟨_, rfl, c_lt ?_⟩
      show (nw (2 * k) + 1).toNat < (nw a.length).toNat ↔ _
      rw [show nw (2 * k) + 1 = nw (2 * k + 1) from (BitVec.ofNat_add _ _).symm, nwT (by omega), nwT (by omega)]; omega
    · rintro k _ s2 hk ⟨e2, out, hA, hol, hv⟩
      obtain ⟨x, hx⟩ := get_of (l := a) (j := 2 * k) (by omega)
      obtain ⟨y, hy⟩ := get_of (l := a) (j := 2 * k + 1) (by omega)
      obtain ⟨o, ho⟩ := get_of (l := out) (j := 4 * k + 1) (by omega)
      have hxl := ha.lim.get hx; have hyl := ha.lim.get hy; have hol2 := hA.src.lim.get ho
      have ha2 := hA.out' hS N2 ha ap
      obtain ⟨t1, t2⟩ := mul_word (c := 0) (by decide) hxl hyl hol2
      rw [show (0 : W) + nw x * nw y = nw x * nw y from BitVec.zero_add _, show (0 : W).toNat = 0 from rfl, Nat.zero_add] at t1
      rw [show (0 : W).toNat = 0 from rfl, Nat.zero_add] at t2
      simp only [List.getD_cons_zero, List.getD_cons_succ, shl_off4, shl3_off]
      rw [show 2 * (2 * k) = 4 * k by omega, at4, at4]
      refine wp_ev (a := nw x) (by exact ha2.rd hx) (wp_ev (a := nw y) (by exact ha2.rd hy) (wp_ev (a := nw o) (by exact hA.rd ho) ?_))
      obtain ⟨m', g1, g2⟩ := hA.set hS (by omega) (j := 4 * k + 1) (by omega) (nw x * nw y + nw o)
      refine wp_upd (m := m') (by exact g1) (wp_popS ?_)
      rw [val_drop hx, val_drop hy] at hv
      have hst := sq_rows (B := 2 ^ 32) (P := 2 ^ (64 * (2 * k))) (ch := (x * y + o) / 2 ^ 32) (cl := (x * y + o) % 2 ^ 32) (o := o) (o2 := val (out.set (4 * k + 1) ((x * y + o) % 2 ^ 32)))
        hv (by
          have := val_set ((x * y + o) % 2 ^ 32) ho
          rw [← Nat.pow_add, show 64 * (2 * k) + 32 = 32 * (4 * k + 1) by omega]; exact this) (Nat.div_add_mod _ _).symm
      rw [t1] at g2
      have hD := (ha.drop (2 * k + 2) (by omega))
      have e8 : pa + off4 (2 * k) + 8 = pa + off4 (2 * k + 2) := at_add pa (2 * k) 2
      have ee : pa + off4 a.length = pa + off4 (2 * k + 2) + off4 (a.drop (2 * k + 2)).length := by rw [at_at, List.length_drop]; congr 2; omega
      have e9 : pr + off4 (4 * k) + 8 = pr + off4 (4 * k + 2) := at_add pr (4 * k) 2
      have ap2 : Dis (pa + off4 (2 * k + 2)) (a.drop (2 * k + 2)).length pr (2 * a.length) := by
        have := ha.toNat (j := 2 * k + 2) (by omega)
        unfold Dis at ap ⊢
        rw [List.length_drop, this]; omega
      have p1 : 2 ^ (32 * (4 * k + 2)) = 2 ^ (64 * (2 * k)) * 2 ^ 32 * 2 ^ 32 := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      have hb1 : val a * val a < 2 ^ (32 * (2 * a.length)) := by
        have := val_lt ha.lim
        rw [show 32 * (2 * a.length) = 32 * a.length + 32 * a.length by omega, Nat.pow_add]
        exact Nat.mul_lt_mul'' this this
      have hc0 : ((nw x * nw y + nw o) >>> (32 : Nat)).toNat = (x * y + o) / 2 ^ 32 := by rw [shr32, t1]
      rw [e8, ee, e9]
      refine wp_seqI (fun vs s' => ∃ q1 q2 q3 q4 q5, vs = [q1, q2, q3, q4, q5, pa + off4 (2 * k + 2) + off4 (a.drop (2 * k + 2)).length, nw (2 * k), pa, nw a.length, pr] ∧ s'.ffi = s.ffi ∧
        ∃ out', Arr C s.mem s'.mem pr (2 * a.length) out' ∧ out'.length = 2 * a.length ∧
          2 * val out' + sqs (a.take (2 * (k + 1))) + 2 ^ (64 * (2 * (k + 1))) * (val (a.drop (2 * (k + 1))) * val (a.drop (2 * (k + 1)))) = val a * val a) ?_ ?_
      · refine wp_call ((bg_row2_wp (s := St.dec ⟨m', s2.dec.clock, s2.dec.ffi⟩) (c0 := (nw x * nw y + nw o) >>> (32 : Nat)) hS N2 g2 (by rw [List.length_set]; omega) (by omega) hD ap2 hxl hyl (by rw [hc0]; exact t2)
          (by rw [List.length_set, List.length_drop]; omega) ?_).imp ?_ fun _ _ _ x => wp_throw x)
        · rw [hc0, List.length_set, hol, p1]
          have hst2 := hst
          rw [show 2 * k + 1 + 1 = 2 * k + 2 from rfl] at hst2
          omega
        · rintro w s3 ⟨f1, o3, f2, f3, f4⟩
          refine wp_pure ⟨_, _, _, _, _, rfl, f1.trans e2, o3, f2, by rw [f3, List.length_set]; exact hol, ?_⟩
          rw [f4, hc0, p1, show 2 * (k + 1) = 2 * k + 1 + 1 by omega, sqs_take hy, sqs_take hx, ← hst]
          have p2 : 2 ^ (64 * (2 * k + 1)) = 2 ^ (64 * (2 * k)) * (2 ^ 32 * 2 ^ 32) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1
          have p3 : 2 ^ (64 * (2 * k + 1 + 1)) = 2 ^ (64 * (2 * k)) * (2 ^ 32 * 2 ^ 32) * (2 ^ 32 * 2 ^ 32) := by rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1
          rw [p2, p3]
      · rintro vs s3 ⟨q1, q2, q3, q4, q5, rfl, h3⟩
        refine wp_pure ⟨(), ?_, h3⟩
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ, List.tail_cons]
        rw [← ee, show nw (2 * k) + 2 = nw (2 * (k + 1)) from (BitVec.ofNat_add _ _).symm]
  rintro vs s2 ⟨rfl, e2, out, hA, hol, hv⟩
  -- at most one limb is left, and its square is all there is
  have hv : 2 * val out + sqs a = val a * val a := by
    rcases Nat.mod_two_eq_zero_or_one a.length with q | q
    · have e : 2 * (a.length / 2) = a.length := by omega
      rw [e, List.take_length, List.drop_length] at hv
      simpa [val] using hv
    · obtain ⟨x, hx⟩ := get_of (l := a) (j := 2 * (a.length / 2)) (by omega)
      have h1 := sqs_take hx
      have h2 := val_drop hx
      rw [show 2 * (a.length / 2) + 1 = a.length by omega] at h1 h2
      rw [List.take_length] at h1
      rw [List.drop_length] at h2
      rw [h2] at hv
      rw [h1, ← hv]; simp [val, Nat.add_assoc]
  have hb1 : val a * val a < 2 ^ (64 * a.length) := by
    have := val_lt ha.lim
    rw [show 64 * a.length = 32 * a.length + 32 * a.length by omega, Nat.pow_add]
    exact Nat.mul_lt_mul'' this this
  refine wp_popS (wp_seqI (fun vs s' => ∃ q1 q2, vs = [q1, q2, off4 a.length, pa + off4 a.length, nw (2 * (a.length / 2)), pa, nw a.length, pr] ∧ s'.ffi = s.ffi ∧ ∃ tg, Tgt C s2.mem s'.mem pr tg ∧
    tg.length = 2 * a.length ∧ val tg = val a * val a) ?_ ?_)
  · refine wp_it (n := a.length) (lo := 0) (fun k (r : W × W) => [r.1, r.2, off4 k, pa + off4 a.length, nw (2 * (a.length / 2)), pa, nw a.length, pr])
      (fun k r s' => s'.ffi = s.ffi ∧ r.1.toNat ≤ 1 ∧ r.2.toNat ≤ 1 ∧ ∃ tg, Tgt C s2.mem s'.mem pr tg ∧ tg.length = 2 * k ∧
        val tg + 2 ^ (64 * k) * (r.1.toNat + r.2.toNat) = 2 * val (out.take (2 * k)) + sqs (a.take k))
      ?_ ?_ ?_ (Nat.zero_le _) (c0 := (0, 0)) ⟨e2, by show (0 : W).toNat ≤ 1; decide, by show (0 : W).toNat ≤ 1; decide, [], .start hS, rfl, by simp [val, sqs]⟩ rfl
    · intro k _ s' hk
      refine ⟨_, rfl, c_ne ?_⟩
      show off4 k = nw a.length <<< (2 : Nat) ↔ _
      rw [shl_off4]; exact ⟨fun e => off4_inj (by omega) (by omega) e, fun e => by rw [e]⟩
    · rintro k ⟨t, c⟩ s3 hk ⟨e3, ht, hc, tg, hT, htl, hv'⟩
      dsimp only at ht hc hv'
      obtain ⟨x, hx⟩ := get_of hk
      have hxl := ha.lim.get hx
      obtain ⟨w1, w2, w3⟩ := dbl_word (o := wd out k) ht hc hxl
      simp only [List.getD_cons_zero, List.getD_cons_succ, shl_off]
      have hTA := hT.arr (N := 2 * a.length) (by omega)
      have ha3 := hTA.out' hS N2 (hA.out' hS N2 ha ap) ap
      refine wp_ev (a := nw x) (by exact ha3.rd hx) (wp_ev (a := wd out k) (by exact hT.rdo2 (N := 2 * a.length) hA.src hS.al hS.al (.inr rfl) (by omega) (by omega) (by omega)) ?_)
      obtain ⟨m', g1, g2⟩ := hT.push2 hS (by omega) (by omega) ((wd out k <<< (1 : Nat) ||| t) + c + nw x * nw x)
      rw [htl] at g1
      refine wp_upd (m := m') (by exact g1) (wp_pure ⟨(wd out k >>> (63 : Nat), _), ?_, e3, w2, w3, _, g2, by rw [List.length_append, htl]; simp only [List.length_cons, List.length_nil]; omega, ?_⟩)
      · simp only [List.set_cons_zero, List.set_cons_succ]
        rw [off4_succ]
      · dsimp only
        rw [val_snoc2, htl, show 2 * (k + 1) = 2 * k + 2 by omega, val_take_w hA.src.lim, sqs_take hx, show 32 * (2 * k) = 64 * k by omega, show 64 * (k + 1) = 64 * k + 64 by omega, Nat.pow_add]
        exact dbl_step hv' w1
    · rintro ⟨t, c⟩ s3 ⟨e3, ht, hc, tg, hT, htl, hv'⟩
      dsimp only at ht hc hv'
      rw [List.take_length, List.take_of_length_le (by omega), hv] at hv'
      refine ⟨t, c, rfl, e3, tg, hT, htl, ?_⟩
      by_cases z : t.toNat + c.toNat = 0
      · rw [z, Nat.mul_zero, Nat.add_zero] at hv'; exact hv'
      · have : 2 ^ (64 * a.length) * 1 ≤ 2 ^ (64 * a.length) * (t.toNat + c.toNat) := Nat.mul_le_mul_left _ (by omega)
        omega
  rintro vs s3 ⟨q1, q2, rfl, e3, tg, hT, htl, hvt⟩
  have hA3 : Arr C s.mem s3.mem pr (2 * a.length) tg := ⟨hT.src, fun q hq => (hT.same q (by omega)).trans (hA.same q hq)⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ, shl_two]
  obtain ⟨n, hn⟩ : ∃ n, 2 * a.length = n + 1 := ⟨2 * a.length - 1, by omega⟩
  obtain ⟨z, hz⟩ := get_of (l := tg) (j := n) (by omega)
  have hzl := hT.src.lim.get hz
  have h2 := val_take_succ hz
  rw [List.take_of_length_le (by omega)] at h2
  rw [hn, nw_pred', shl_off4]
  have hf : tg = tg.take n ++ [z] := by
    have : tg.take (n + 1) = tg := List.take_of_length_le (by omega)
    conv => lhs; rw [← this, List.take_add_one, hz]
    rfl
  refine wp_ev (a := nw z) (by exact hT.src.rd hz) (wp_popS (wp_seqI (fun vs s' => s' = s3 ∧ ∃ n, vs.getD 0 0 = nw n ∧ n ≤ tg.length ∧ val (tg.take n) = val a * val a ∧ (Top a → Top (tg.take n))) ?_ ?_))
  · refine wp_ite (fun q => wp_pure ⟨rfl, n, rfl, by omega, ?_, fun ta => ?_⟩) fun q => wp_pure ⟨rfl, n + 1, rfl, by omega, ?_, fun ta => ?_⟩
    · obtain rfl : z = 0 := nw_inj hzl (by decide) q
      rw [← hvt, h2]; simp
    · obtain rfl : z = 0 := nw_inj hzl (by decide) q
      refine Top.of_ge (n := n - 1) (hT.src.lim.take n) (by rw [List.length_take]; omega) ?_
      have g1 := ta.ge h0
      have g3 := Nat.mul_le_mul g1 g1
      rw [← Nat.pow_add, ← hvt, h2, Nat.mul_zero, Nat.add_zero, ← Nat.mul_add, show a.length - 1 + (a.length - 1) = n - 1 by omega] at g3
      exact g3
    · rw [List.take_of_length_le (by omega)]; exact hvt
    · rw [List.take_of_length_le (by omega), hf]
      intro e
      rw [List.getLast?_concat] at e
      exact q (by rw [Option.some.inj e]; rfl)
  · rintro vs s4 ⟨rfl, n', g1, g2, g3, g4⟩
    rw [← hn]
    exact wp_pure ⟨e3, tg, n', hA3, ⟨hT.src, htl, g1, g2, hvt, g3⟩, g4⟩

/-! ### Squares in halves -/

/-- A cell of the area. -/
def InR (p : W) (n : Nat) (q : W) : Prop := p.toNat ≤ q.toNat ∧ q.toNat < p.toNat + 4 * n

/-- Only these two areas are written. -/
def Out2 (m m' : W → W) (d : W) (N : Nat) (t : W) (M : Nat) : Prop := ∀ q, ¬ InR d N q → ¬ InR t M q → m' q = m q

theorem Src.far {m m' : W → W} {p d t : W} {N M : Nat} {l : List Nat} (h : Src C m p l) (e : Out2 m m' d N t M) (d8 : d.toNat % 8 = 0) (t8 : t.toNat % 8 = 0) (hN : N % 2 = 0) (hM : M % 2 = 0)
    (a1 : Dis p l.length d N) (a2 : Dis p l.length t M) : Src C m' p l :=
  h.congr fun a b1 b2 b3 => ld32_congr b1 (e _ (by have := align8_toNat a; unfold Dis at a1; unfold InR; omega) (by have := align8_toNat a; unfold Dis at a2; unfold InR; omega))

theorem Src.append' {m : W → W} {p : W} {l l' : List Nat} (h : Src C m p l) (h' : Src C m (p + off4 l.length) l') (hf : p.toNat + 4 * (l.length + l'.length) < 2 ^ 64) : Src C m p (l ++ l') := by
  refine ⟨⟨h.at_.al, by rw [List.length_map, List.length_append]; omega, fun j w hj => ?_⟩, h.lim.append h'.lim⟩
  rw [List.getElem?_map] at hj
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hj
  show ld32 C m (p + off4 j) = _
  by_cases c : j < l.length
  · rw [List.getElem?_append_left c] at hx; exact h.rd hx
  · rw [List.getElem?_append_right (by omega)] at hx
    have := h'.rd hx
    rwa [at_at, show l.length + (j - l.length) = j by omega] at this

theorem Slot.sub {p : W} {N j n : Nat} (h : Slot C p N) (h2 : j % 2 = 0) (hn : j + n ≤ N) : Slot C (p + off4 j) n ∧ (p + off4 j).toNat = p.toNat + 4 * j := by
  have hf := h.fits; have h8 := h.al
  have e : (p + off4 j).toNat = p.toNat + 4 * j := by rw [BitVec.toNat_add, off4_toNat (by omega)]; omega
  exact ⟨⟨by omega, by omega, fun a a1 a2 => h.dom a (by omega) (by omega)⟩, e⟩

theorem Slot.mono {p : W} {N n : Nat} (h : Slot C p N) (hn : n ≤ N) : Slot C p n := ⟨h.al, by have := h.fits; omega, fun a a1 a2 => h.dom a a1 (by omega)⟩

theorem Top.le_len {l : List Nat} {N : Nat} (h : Top l) (hv : val l < 2 ^ (32 * N)) : l.length ≤ N := by
  rcases Nat.lt_or_ge N l.length with c | c
  · have h1 := h.ge (by omega)
    have h2 : 2 ^ (32 * N) ≤ 2 ^ (32 * (l.length - 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · exact c

theorem Fd_bg_sqr (h : CtxOK C Nm.prog Nm.exns) (a b c d : W) : Fd (σ := σ) C Nm.prog (nm [98, 103, 95, 115, 113, 114]) [a, b, c, d] = Nm.l_bg_sqr C a b c d := by
  unfold Fd; rw [Nm.F_bg_sqr h]; rfl

theorem kara {A0 A1 B w0 w1 d e V : Nat} (h1 : w0 + B * w1 = A0 * A0 + B * B * (A1 * A1)) (h2 : e = w1 + d) (h3 : d = (A1 + A0) * (A1 + A0) - A0 * A0 - A1 * A1) (hV : V = A0 + B * A1) :
    w0 + B * e = V * V ∧ B * d ≤ V * V := by
  have h4 : d = 2 * (A0 * A1) := by
    have : (A1 + A0) * (A1 + A0) = A0 * A0 + (A1 * A1 + 2 * (A0 * A1)) := by grind
    omega
  subst h2 hV h4
  have : (A0 + B * A1) * (A0 + B * A1) = A0 * A0 + B * B * (A1 * A1) + B * (2 * (A0 * A1)) := by grind
  constructor
  · rw [this, ← h1]; grind
  · rw [this]; omega

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
/-- **`bg_sqr`** -/
theorem bg_sqr_wp (hctx : CtxOK C Nm.prog Nm.exns) (len : Nat) : ∀ {s : St σ} {pa pr t : W} {a : List Nat}, a.length = len → pa.toNat % 8 = 0 → Slot C pr (2 * a.length) → Slot C t (6 * a.length + 64) →
    Src C s.mem pa a → 0 < a.length → a.length < 2 ^ 23 → Dis pa a.length pr (2 * a.length) → Dis pa a.length t (6 * a.length + 64) → Dis pr (2 * a.length) t (6 * a.length + 64) →
    wp (Nm.l_bg_sqr C pa (nw a.length) pr t) (fun w s' => s'.ffi = s.ffi ∧ Out2 s.mem s'.mem pr (2 * a.length) t (6 * a.length + 64) ∧ ∃ out n, SqR C s'.mem pr a w out n ∧ Top (out.take n)) X s := by
  induction len using Nat.strongRecOn with
  | ind len IH =>
  intro s pa pr t a hlen a8 hS hT ha h0 hl d1 d2 d3
  show wp (Nm.s_bg_sqr C _ _ _ _).1 _ _ _
  dsimp only [Nm.s_bg_sqr]
  simp only [Fd_bg_sqr hctx]
  refine wp_retS (wp_seqI (fun vs s' => ∃ out n, vs = [nw n, pa, nw a.length, pr, t] ∧ s'.ffi = s.ffi ∧ Out2 s.mem s'.mem pr (2 * a.length) t (6 * a.length + 64) ∧ SqR C s'.mem pr a (nw n) out n) ?_ ?_)
  · refine wp_ite (fun _ => ?_) fun q => ?_
    · refine wp_call ((bg_sqr_raw_wp (s := s.dec) hS ha h0 (by omega) d1).imp ?_ fun _ _ _ x => wp_throw x)
      rintro w s1 ⟨e1, out, n, hA, hR, -⟩
      obtain rfl := hR.w_
      exact wp_pure ⟨out, n, rfl, e1, fun q q1 _ => hA.same q (by unfold InR at q1; omega), hR⟩
    have q : ¬ (nw a.length).toNat < (96 : W).toNat := q
    rw [nwT (by omega), show (96 : W).toNat = 96 from rfl] at q
    obtain ⟨h, hh⟩ : ∃ h, h = a.length / 4 * 2 := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m, m = a.length - h := ⟨_, rfl⟩
    have wh : nw a.length >>> (2 : Nat) <<< (1 : Nat) = nw h := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, nwT (by omega), nwT (by omega), Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
    have wm : nw a.length - nw h = nw m := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, nwT (by omega), nwT (by omega), nwT (by omega)]; omega
    have wu : (nw m + 2) >>> (1 : Nat) <<< (3 : Nat) = off4 ((m + 2) / 2 * 2) := by
      rw [← even_half (n := m + 1) (by omega)]; congr 2
      rw [show nw (m + 1) = nw m + 1 from BitVec.ofNat_add _ _, BitVec.add_assoc]; rfl
    simp only [wh, wm, wu, shl_off4, shl3_off]
    obtain ⟨hf1, hf2⟩ := And.intro hS.fits hT.fits
    have a1l : (a.drop h).length = m := by rw [List.length_drop, hm]
    have a0l : (a.take h).length = h := by rw [List.length_take]; omega
    have hsv := val_split a h (by omega)
    have pe := ha.toNat (j := h) (by omega)
    obtain ⟨sr1, re⟩ := hS.sub (j := 2 * h) (n := 2 * m) (by omega) (by omega)
    obtain ⟨su, ue⟩ := hT.sub (j := (m + 2) / 2 * 2) (n := 2 * m + 2) (by omega) (by omega)
    generalize hu : t + off4 ((m + 2) / 2 * 2) = u at su ue ⊢
    unfold Dis at d1 d2 d3
    have sS : ∀ k, k ≤ a.length → Slot C pr (2 * k) := fun k hk => hS.mono (Nat.mul_le_mul_left 2 hk)
    have sT : ∀ k, k ≤ a.length → Slot C t (6 * k + 64) := fun k hk => hT.mono (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hk) 64)
    -- the square of the low half
    have r1 := IH h (by omega) (s := s.dec) (pa := pa) (pr := pr) (t := t) (a := a.take h) a0l a8 (a0l.symm ▸ sS h (by omega)) (a0l.symm ▸ sT h (by omega)) (ha.take h)
      (by omega) (by omega) (by unfold Dis; rw [a0l]; omega) (by unfold Dis; rw [a0l]; omega) (by unfold Dis; rw [a0l]; omega)
    rw [a0l] at r1
    refine wp_popS (wp_call (r1.imp ?_ fun _ _ _ x => wp_throw x))
    rintro w0 s1 ⟨e1, o1, out0, n0, hR0, ht0⟩
    obtain rfl := hR0.w_
    have l0 := hR0.len; rw [a0l] at l0
    have k0 := hR0.n_
    have ha1 : Src C s1.mem pa a := ha.far o1 hS.al hT.al (by omega) (by omega) (by unfold Dis; omega) (by unfold Dis; omega)
    -- and of the high half
    have r2 := IH m (by omega) (s := s1.dec) (pa := pa + off4 h) (pr := pr + off4 (2 * h)) (t := t) (a := a.drop h) a1l (by omega) (a1l.symm ▸ sr1) (a1l.symm ▸ sT m (by omega))
      (ha1.drop h (by omega)) (by omega) (by omega) (by unfold Dis; rw [a1l]; omega) (by unfold Dis; rw [a1l]; omega) (by unfold Dis; rw [a1l]; omega)
    rw [a1l] at r2
    refine wp_popS (wp_call (r2.imp ?_ fun _ _ _ x => wp_throw x))
    rintro w1 s2 ⟨e2, o2, out1, n1, hR1, ht1⟩
    obtain rfl := hR1.w_
    have l1 := hR1.len; rw [a1l] at l1
    have k1 := hR1.n_
    have ha2 : Src C s2.mem pa a := ha1.far o2 sr1.al hT.al (by omega) (by omega) (by unfold Dis; omega) (by unfold Dis; omega)
    have h02 : Src C s2.mem pr out0 := hR0.src.far o2 sr1.al hT.al (by omega) (by omega) (by unfold Dis; omega) (by unfold Dis; omega)
    -- the sum of the halves
    have r3 := bg_add_raw_wp (X := X) (s := s2.dec) (pr := t) (N := (m + 2) / 2 * 2) (hT.mono (by omega)) (ha2.drop h (by omega)) (ha2.take h) (by omega) (by omega) (.inl (by omega)) (by omega) (by omega) a8
      (.inl (by omega)) (.inl (by omega))
    rw [a0l, a1l] at r3
    refine wp_popS (wp_call (r3.imp ?_ fun _ _ _ x => wp_throw x))
    rintro w2 s3 ⟨e3, sm, hT3, rfl, m1, m2, m3, hvs⟩
    have o3 : Out2 s2.mem s3.mem pr 0 t (6 * m + 64) := fun q _ q2 => hT3.same q (by unfold InR at q2; omega)
    have h03 : Src C s3.mem pr out0 := h02.far o3 hS.al hT.al rfl (by omega) (by unfold Dis; omega) (by unfold Dis; omega)
    have h13 : Src C s3.mem (pr + off4 (2 * h)) out1 := hR1.src.far o3 hS.al hT.al rfl (by omega) (by unfold Dis; omega) (by unfold Dis; omega)
    -- its square
    have wt : (nw sm.length + 1) >>> (1 : Nat) <<< (4 : Nat) = off4 ((sm.length + 1) / 2 * 4) := by
      have b1 : (nw (sm.length + 1)).toNat = sm.length + 1 := nwT (by omega)
      have b2 : (off4 ((sm.length + 1) / 2 * 4)).toNat = 4 * ((sm.length + 1) / 2 * 4) := off4_toNat (by omega)
      rw [show nw sm.length + 1 = nw (sm.length + 1) from (BitVec.ofNat_add _ _).symm]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, b1, b2, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
    rw [wt]
    have su2 := hT.sub (j := (m + 2) / 2 * 2 + (sm.length + 1) / 2 * 4) (n := 6 * sm.length + 64) (by omega) (by omega)
    rw [← at_at, hu] at su2
    obtain ⟨su3, ue3⟩ := su2
    generalize u + off4 ((sm.length + 1) / 2 * 4) = u' at su3 ue3 ⊢
    have r4 := IH sm.length (by omega) (s := s3.dec) (pa := t) (pr := u) (t := u') (a := sm) rfl hT.al (su.mono (by omega)) su3 hT3.src (by omega) (by omega)
      (by unfold Dis; omega) (by unfold Dis; omega) (by unfold Dis; omega)
    refine wp_popS (wp_call (r4.imp ?_ fun _ _ _ x => wp_throw x))
    rintro w3 s4 ⟨e4, o4, out2, n2, hR2, ht2⟩
    obtain rfl := hR2.w_
    have l2 := hR2.len; have k2 := hR2.n_
    have h04 : Src C s4.mem pr out0 := h03.far o4 su.al su3.al (by omega) (by omega) (by unfold Dis; omega) (by unfold Dis; omega)
    have h14 : Src C s4.mem (pr + off4 (2 * h)) out1 := h13.far o4 su.al su3.al (by omega) (by omega) (by unfold Dis; omega) (by unfold Dis; omega)
    have t2l : (out2.take n2).length = n2 := by rw [List.length_take]; omega
    have t0l : (out0.take n0).length = n0 := by rw [List.length_take]; omega
    have t1l : (out1.take n1).length = n1 := by rw [List.length_take]; omega
    have le0 : val (out0.take n0) ≤ val (out2.take n2) := by rw [hR0.vt, hR2.vt, hvs]; exact Nat.mul_le_mul (by omega) (by omega)
    have g0 : n0 ≤ n2 := by
      have := ht0.le_len (N := n2) (Nat.lt_of_le_of_lt le0 (by have := val_lt (hR2.src.lim.take n2); rwa [t2l] at this))
      omega
    -- without the square of the low half
    have r5 := bg_sub_raw_wp (X := X) (s := s4.dec) (pr := u) (N := 2 * m + 2) su (hR2.src.take n2) (h04.take n0) (by omega) (by omega) (by omega) su.al hS.al (.inr rfl) (.inl (by omega)) le0
    rw [t2l, t0l] at r5
    refine wp_popS (wp_seqI (fun vs s' => ∃ d1 k, vs = [nw k, nw sm.length, u, nw n1, nw n0, pr + off4 (2 * h), pa + off4 h, nw m, nw h, 0, pa, nw a.length, pr, t] ∧ s'.ffi = s.ffi ∧
      Out2 s4.mem s'.mem pr 0 u (2 * m + 2) ∧ Src C s'.mem u d1 ∧ d1.length ≤ n2 ∧ k ≤ d1.length ∧ val (d1.take k) = (val (a.drop h) + val (a.take h)) * (val (a.drop h) + val (a.take h)) - val (a.take h) * val (a.take h)) ?_ ?_)
    · refine wp_call (r5.imp ?_ fun _ _ _ x => wp_throw x)
      rintro w4 s5 ⟨e5, dd, ⟨k, k1, rfl, -, kv⟩, hT5, dl⟩
      refine wp_pure ⟨dd, k, rfl, e5.trans (e4.trans (e3.trans (e2.trans e1))), fun q _ q2 => hT5.same q (by unfold InR at q2; omega), hT5.src, by omega, k1, ?_⟩
      rw [kv, hR2.vt, hR0.vt, hvs]
    rintro vs s5 ⟨dd, k, rfl, e5, o5, h5, l5, k5, v5⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
    have h05 : Src C s5.mem pr out0 := h04.far o5 hS.al su.al rfl (by omega) (by unfold Dis; omega) (by unfold Dis; omega)
    have h15 : Src C s5.mem (pr + off4 (2 * h)) out1 := h14.far o5 hS.al su.al rfl (by omega) (by unfold Dis; omega) (by unfold Dis; omega)
    have tkl : (dd.take k).length = k := by rw [List.length_take]; omega
    have le1 : val (out1.take n1) ≤ val (dd.take k) := by
      rw [hR1.vt, v5]
      have : (val (a.drop h) + val (a.take h)) * (val (a.drop h) + val (a.take h)) = val (a.take h) * val (a.take h) + (val (a.drop h) * val (a.drop h) + 2 * (val (a.take h) * val (a.drop h))) := by grind
      omega
    have g1 : n1 ≤ k := by
      have := ht1.le_len (N := k) (Nat.lt_of_le_of_lt le1 (by have := val_lt (h5.lim.take k); rwa [tkl] at this))
      omega
    -- and of the high half
    have r6 := bg_sub_raw_wp (X := X) (s := s5.dec) (pr := u) (N := 2 * m + 2) su (h5.take k) (h15.take n1) (by omega) (by omega) (by omega) su.al sr1.al (.inr rfl) (.inl (by omega)) le1
    rw [tkl, t1l] at r6
    refine wp_seqI (fun vs s' => ∃ d2 k, vs = [nw k, nw sm.length, u, nw n1, nw n0, pr + off4 (2 * h), pa + off4 h, nw m, nw h, 0, pa, nw a.length, pr, t] ∧ s'.ffi = s.ffi ∧
      Out2 s5.mem s'.mem pr 0 u (2 * m + 2) ∧ Src C s'.mem u d2 ∧ d2.length ≤ n2 ∧ k ≤ d2.length ∧ Top (d2.take k) ∧
      val (d2.take k) = (val (a.drop h) + val (a.take h)) * (val (a.drop h) + val (a.take h)) - val (a.take h) * val (a.take h) - val (a.drop h) * val (a.drop h)) ?_ ?_
    · refine wp_call (r6.imp ?_ fun _ _ _ x => wp_throw x)
      rintro w4 s6 ⟨e6, d2, ⟨k', k1, rfl, kt, kv⟩, hT6, dl⟩
      refine wp_pure ⟨d2, k', rfl, e6.trans e5, fun q _ q2 => hT6.same q (by unfold InR at q2; omega), hT6.src, by omega, k1, kt, ?_⟩
      rw [kv, v5, hR1.vt]
    rintro vs s6 ⟨d2, k', rfl, e6, o6, h6, l6, k6, kt, v6⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
    have h06 : Src C s6.mem pr out0 := h05.far o6 hS.al su.al rfl (by omega) (by unfold Dis; omega) (by unfold Dis; omega)
    have h16 : Src C s6.mem (pr + off4 (2 * h)) out1 := h15.far o6 hS.al su.al rfl (by omega) (by unfold Dis; omega) (by unfold Dis; omega)
    have hW : Src C s6.mem pr (out0 ++ out1) := h06.append' (by rw [l0]; exact h16) (by omega)
    have lW : (out0 ++ out1).length = 2 * a.length := by rw [List.length_append]; omega
    have vW : val (out0 ++ out1) = val (a.take h) * val (a.take h) + 2 ^ (32 * h) * 2 ^ (32 * h) * (val (a.drop h) * val (a.drop h)) := by
      rw [val_append, l0, hR0.v, hR1.v, ← Nat.pow_add]; congr 3; omega
    have sW := val_split (out0 ++ out1) h (by omega)
    rw [vW] at sW
    have wdl : ((out0 ++ out1).drop h).length = 2 * a.length - h := by rw [List.length_drop, lW]
    have wtl : ((out0 ++ out1).take h).length = h := by rw [List.length_take, lW]; omega
    have kl : (d2.take k').length = k' := by rw [List.length_take]; omega
    obtain ⟨K1, K2⟩ := kara (e := val ((out0 ++ out1).drop h) + val (d2.take k')) sW.symm rfl v6 hsv
    have hb1 : val a * val a < 2 ^ (32 * h) * 2 ^ (32 * (2 * a.length - h)) := by
      have := val_lt ha.lim
      rw [← Nat.pow_add, show 32 * h + 32 * (2 * a.length - h) = 32 * a.length + 32 * a.length by omega, Nat.pow_add]
      exact Nat.mul_lt_mul'' this this
    have b2 : val (d2.take k') < 2 ^ (32 * (2 * a.length - h)) := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt K2 hb1)
    have b3 : val ((out0 ++ out1).drop h) + val (d2.take k') < 2 ^ (32 * (2 * a.length - h)) :=
      Nat.lt_of_mul_lt_mul_left (a := 2 ^ (32 * h)) (by omega)
    have g6 := kt.le_len b2
    rw [kl] at g6
    obtain ⟨sr2, re2⟩ := hS.sub (j := h) (n := 2 * a.length - h) (by omega) (by omega)
    have r7 := bg_add_raw_wp (X := X) (s := s6.dec) (pr := pr + off4 h) (N := 2 * a.length - h) sr2 (hW.drop h (by omega)) (h6.take k') (by omega) (by omega) (.inr (by rw [wdl]; exact b3)) (by omega)
      sr2.al su.al (.inr rfl) (.inl (by omega))
    rw [wdl, kl] at r7
    have w2 : nw a.length <<< (1 : Nat) - nw h = nw (2 * a.length - h) := by
      apply BitVec.eq_of_toNat_eq
      rw [shl_two, BitVec.toNat_sub, nwT (by omega), nwT (by omega), nwT (by omega)]; omega
    rw [w2, shl_off4]
    refine wp_seqI (fun vs s' => vs = [nw k', nw sm.length, u, nw n1, nw n0, pr + off4 (2 * h), pa + off4 h, nw m, nw h, 0, pa, nw a.length, pr, t] ∧ s'.ffi = s.ffi ∧
      Out2 s6.mem s'.mem pr (2 * a.length) u 0 ∧ ∃ out, Src C s'.mem pr out ∧ out.length = 2 * a.length ∧ val out = val a * val a) ?_ ?_
    · refine wp_call (r7.imp ?_ fun _ _ _ x => wp_throw x)
      rintro w4 s7 ⟨e7, oo, hT7, rfl, z1, z2, z3, zv⟩
      refine wp_pure ⟨rfl, e7.trans e6, fun q q1 _ => hT7.same q (by unfold InR at q1; omega), (out0 ++ out1).take h ++ oo, ?_, by rw [List.length_append]; omega, ?_⟩
      · refine Src.append' ((hW.take h).congr fun q q1 q2 q3 => hT7.s32 q q1 (by omega)) (by rw [wtl]; exact hT7.src) (by omega)
      · rw [val_append, wtl, zv]; exact K1
    rintro vs s7 ⟨rfl, e7, o7, out, h7, l7, v7⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ, shl_two]
    refine wp_pure ⟨out, 2 * a.length, rfl, e7, fun q q1 q2 => ?_, h7, l7, rfl, by omega, v7, by rw [List.take_of_length_le (by omega)]; exact v7⟩
    unfold InR at q1 q2
    refine (o7 q (by unfold InR; omega) (by unfold InR; omega)).trans ((o6 q (by unfold InR; omega) (by unfold InR; omega)).trans ((o5 q (by unfold InR; omega) (by unfold InR; omega)).trans
      ((o4 q (by unfold InR; omega) (by unfold InR; omega)).trans ((o3 q (by unfold InR; omega) (by unfold InR; omega)).trans ((o2 q (by unfold InR; omega) (by unfold InR; omega)).trans
        (o1 q (by unfold InR; omega) (by unfold InR; omega)))))))
  rintro vs ⟨m1, c1, f1⟩ ⟨out, n, rfl, e1, o1, hR⟩
  refine wp_seqI (fun vs s' => s'.ffi = s.ffi ∧ Out2 s.mem s'.mem pr (2 * a.length) t (6 * a.length + 64) ∧ ∃ out n, SqR C s'.mem pr a (vs.getD 0 0) out n ∧ Top (out.take n)) ?_ fun _ _ q => wp_pure q
  have hln := hR.len
  have hn := hR.n_
  exact wp_strip hR.src hn (by omega) (fun w => [w, pa, nw a.length, pr, t]) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) fun n' c' h1 h2 h3 =>
    ⟨e1, o1, out, n', ⟨hR.src, hR.len, rfl, Nat.le_trans h1 hn, hR.v, h3.trans hR.vt⟩, h2⟩

end ConPanqueque.Lift.Big

#print axioms ConPanqueque.Lift.Big.bg_sqr_raw_wp
#print axioms ConPanqueque.Lift.Big.bg_sqr_wp
