import ConPanqueque.Lift.Trial.LnStr

/-!
# Trial: a number of at most fourteen digits

`fe_rd_u64`, and what the lines need after a call that writes outside the input.
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_toNat align8_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open ConLeche.Json

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The bytes of the input depend on the input's area only. -/
theorem Bt_same {m m' : W → W} {p : W} {n : Nat} (h0 : 69793218560 ≤ p.toNat) (hp : p.toNat + n ≤ 86973087744) (h : ∀ q : W, 69793218560 ≤ q.toNat → q.toNat < 86973087744 → m' q = m q) {k : Nat} (hk : k < n) : Bt m' p k = Bt m p k := by
  have e := off_nat (p := p) (k := k) (by omega)
  have a := align8_toNat (p + nw k)
  unfold Bt byt; rw [h _ (by omega) (by omega)]

theorem dig_step' {v b : Nat} (hb : b < 256) (h : nw b - 48 < 10) : nw v <<< (3 : Nat) + nw v <<< (1 : Nat) + (nw b - 48) = nw (10 * v + (b ^^^ 48)) := by
  obtain ⟨-, g2⟩ := dg9 _ hb h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, shl_nat, shl_nat, g2]
  unfold nw; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

/-- **A number of at most fourteen digits.** -/
theorem fe_rd_u64_wp (hA : DomAll C) (hP : ∀ s, X (nm [69, 114, 114]) 15 s) {p : W} {n z : Nat} (hr : RdOk C p n) (hzn : z < n) {s : St σ} (hz : Bt s.mem p z = 0) {e : Nat} (he : e ≤ z) :
    wp (Nm.l_fe_rd_u64 C (p + nw e)) (fun w s' => s'.ffi = s.ffi ∧ ∃ k v A, w = nw v ∧ v < 100000000000000 ∧ IntText A v ∧ A.length = k ∧ Ats (Bt s.mem p) e A ∧ 1 ≤ k ∧ k ≤ 14 ∧ s'.mem = upd1 s.mem 68719483392 (p + nw (e + k))) X s := by
  show wp (Nm.s_fe_rd_u64 C _).1 _ _ _
  dsimp only [Nm.s_fe_rd_u64]
  have hB := Bt_lt s.mem p
  have rl := hr.lt
  have lt9 : ∀ w : W, ¬ (9 : W) < w ↔ w < 10 := fun w => by rw [BitVec.lt_def, BitVec.lt_def, show (9 : W).toNat = 9 from rfl, show (10 : W).toNat = 10 from rfl]; omega
  refine wp_ev (hr.b rfl (by omega)) (wp_ite (fun _ => wp_retS (bad_call hA hP _)) fun c0 => ?_)
  have c0 := (lt9 _).1 c0
  obtain ⟨-, g0⟩ := dg9 _ (hB e) c0
  obtain ⟨h0, -, -⟩ := dg9' _ (hB e)
  have e0 : nw (Bt s.mem p e) - 48 = nw (dvf (dg (Bt s.mem p)) e 1 0) := by
    apply BitVec.eq_of_toNat_eq
    rw [g0]; show _ = (nw (10 * 0 + (Bt s.mem p e ^^^ 48))).toNat
    have := h0.1 c0
    rw [nw64 (by omega)]; omega
  refine wp_retS (wp_seqI (fun vs s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∃ k, 1 ≤ k ∧ e + k ≤ z ∧ vs = [p + nw e, nw (dvf (dg (Bt s.mem p)) e k 0), p + nw (e + k)] ∧ ∀ i, i < k → dg (Bt s.mem p) (e + i) ≤ 9) ?_ ?_)
  · have nz : ∀ k, (∀ i, i < k → dg (Bt s.mem p) (e + i) ≤ 9) → e + k ≤ z := fun k hk => by
      refine Nat.not_lt.mp fun c => ?_
      have := hk (z - e) (by omega)
      rw [show e + (z - e) = z by omega] at this
      unfold dg at this; rw [hz] at this; exact absurd this (by decide)
    have k1 : ∀ i, i < 1 → dg (Bt s.mem p) (e + i) ≤ 9 := fun i hi => by
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      exact h0.1 c0
    refine wp_while (fun vs s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∃ k, 1 ≤ k ∧ vs = [p + nw e, nw (dvf (dg (Bt s.mem p)) e k 0), p + nw (e + k)] ∧ ∀ i, i < k → dg (Bt s.mem p) (e + i) ≤ 9) ?_
      ⟨rfl, rfl, 1, Nat.le_refl _, by rw [e0, show p + nw e + 1 = p + nw (e + 1) from nw_add p e 1], k1⟩
    rintro _ ⟨m1, t1, f1⟩ ⟨a1, a2, k, k0, rfl, hk⟩
    dsimp only at a1 a2
    subst a1 a2
    refine ⟨1, rfl, fun c => absurd c (by decide), fun _ => ?_⟩
    have kz := nz k hk
    show wp _ _ _ _
    nrm
    refine wp_ev (hr.b (m := s.mem) rfl (by omega)) (wp_popS (wp_seqS (wp_ite (fun _ => wp_pure ⟨rfl, rfl, k, k0, kz, rfl, hk⟩) fun c => wp_pure ?_)))
    have c := (lt9 _).1 c
    obtain ⟨g1, -, -⟩ := dg9' _ (hB (e + k))
    refine wp_pure ⟨rfl, rfl, k + 1, by omega, ?_, fun i hi => ?_⟩
    · simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ, List.tail_cons]
      rw [dig_step' (hB _) c, show p + nw (e + k) + 1 = p + nw (e + (k + 1)) from nw_add p _ 1, dvf_succ]; rfl
    · by_cases h : i = k
      · subst h; exact g1.1 c
      · exact hk i (by omega)
  · rintro _ ⟨m1, t1, f1⟩ ⟨a1, a2, k, k0, kz, rfl, hk⟩
    dsimp only at a1 a2
    subst a1 a2
    show wp _ _ _ _
    nrm
    rw [nw_sub]
    refine wp_ite (fun _ => bad_call hA hP _) fun c1 => ?_
    have c1 : k ≤ 14 := Nat.not_lt.mp fun h => c1 ((nw_lt (by decide) (by omega)).2 h)
    have p14 : 10 ^ k ≤ 10 ^ 14 := Nat.pow_le_pow_right (by decide) c1
    have vl := dvf_lt k hk
    refine wp_ev (hr.b (m := s.mem) rfl (by omega)) (wp_seqI (fun vs s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ vs = [p + nw e, nw (dvf (dg (Bt s.mem p)) e k 0), p + nw (e + k)] ∧ (Bt s.mem p e = 48 → k = 1)) ?_ ?_)
    · refine wp_ite (fun _ => wp_ite (fun _ => bad_call hA hP _) fun c3 => wp_pure ⟨rfl, rfl, rfl, fun _ => ?_⟩) fun c2 => wp_pure ⟨rfl, rfl, rfl, fun h => absurd (by rw [h]; rfl) c2⟩
      exact (nw_eq (by omega) (by decide)).1 (Decidable.not_not.mp c3)
    · rintro _ ⟨m1, t1, f1⟩ ⟨a1, a2, rfl, h1⟩
      dsimp only at a1 a2
      subst a1 a2
      refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure ⟨rfl, k, _, dl (Bt s.mem p) e k, rfl, by omega, ?_, dl_len _ _ _, dl_ats hB _ _, k0, c1, rfl⟩)
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      by_cases c : Bt s.mem p e = 48
      · obtain rfl : j = 0 := by have := h1 c; omega
        have e1 : dl (Bt s.mem p) e 1 = [48] := by show [UInt8.ofNat (Bt s.mem p e)] = _; rw [c]; rfl
        have e2 : dvf (dg (Bt s.mem p)) e 1 0 = 0 := by show 10 * 0 + (Bt s.mem p e ^^^ 48) = 0; rw [c]; rfl
        rw [e1, e2]; exact .zero
      · refine dl_int hB hk fun q => c ?_
        have := (dg_dig _ (hB e) (hk 0 (by omega))).2.2
        have h4 := (dg_dig _ (hB e) (hk 0 (by omega))).1
        have q : Bt s.mem p e ^^^ 48 = 0 := q
        omega

/-- What a string's reader leaves. -/
structure StrS (C : Ctx) (s s' : St σ) (out : W) (l : List Nat) : Prop where
  ffi : s'.ffi = s.ffi
  same : ∀ q : W, q ≠ 68719483392 → (q.toNat < out.toNat ∨ out.toNat + 1073741824 ≤ q.toNat) → s'.mem q = s.mem q
  len : l.length ≤ 268435452
  args : ArgsAt C s'.mem out (l.map nw)

theorem JsP.dec {p : W} {d : Nat} {out w : W} {s s' : St σ} (h : JsP C p d out s.dec w s') : JsP C p d out s w s' := by
  obtain ⟨k, l, m1, a, ⟨b1, b2, b3, b4, b5⟩, c, d⟩ := h; exact ⟨k, l, m1, a, ⟨b1, b2, b3, b4, b5⟩, c, d⟩

/-- The string's text, and the state after it. -/
theorem JsP.out {p : W} {d : Nat} {out w : W} {s s' : St σ} (h : JsP C p d out s w s') (o1 : 86973087744 ≤ out.toNat) (o2 : out.toNat + 1073741824 ≤ 335007449088) :
    ∃ (k : Nat) (Y : List UInt8) (y : String), w = nw y.toList.length ∧ StringText (34 :: Y ++ [34]) y ∧ Y.length = k ∧ Ats (Bt s.mem p) d Y ∧ (∀ x ∈ Y, x ≠ 0 ∧ x ≠ 10) ∧ Bt s.mem p (d + k) = 34 ∧
      s'.mem 68719483392 = p + nw (d + k + 1) ∧ StrS C s s' out (y.toList.map Char.toNat) := by
  obtain ⟨k, l, m1, rfl, J, hm, h34⟩ := h
  obtain ⟨Y, y, a1, a2, a3, a4, rfl⟩ := J.txt.str
  refine ⟨k, Y, y, by rw [List.length_map], a1, a2, a3, a4, h34, by rw [hm]; exact upd1_self _ _ _, J.ffi, fun q hq h => ?_, J.len, ?_⟩
  · rw [hm, upd1_ne _ _ hq]; exact J.same q h
  · refine argsAt_congr J.args fun q h1 h2 _ => ?_
    have := J.len
    rw [hm]
    have := align8_toNat q
    exact ConPanqueque.Lift.Memo.ld32_congr h1 (upd1_ne _ _ fun c => by rw [c, show (68719483392 : W).toNat = 68719483392 from rfl] at this; omega)

end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.fe_rd_u64_wp
