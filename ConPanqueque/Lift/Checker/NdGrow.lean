import ConPanqueque.Lift.Checker.NdRoom

/-! # `nd_room` -/

namespace ConPanqueque.Lift.Nd
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Front ConPanqueque.Lift.Lvl

variable {σ : Type}

theorem and32 (w : W) : (w &&& 4294967295).toNat = w.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_and, show (4294967295 : W).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
theorem sh32 (w : W) : (w >>> (32 : Nat)).toNat = w.toNat / 2 ^ 32 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- The third component of a row whose tag is not that of an application. -/
theorem nrm1_c {w : W} (h : (nrm1 w >>> (32 : Nat)).toNat = 7) : (nrm1 w).toNat % 2 ^ 32 = w.toNat % 2 ^ 32 := by
  rw [nrm1_tag] at h
  unfold nrm1; rw [ite_eq_right (fun e => by rw [e] at h; exact absurd h (by decide)), and40]; omega

/-- What changes in `nd_room`: the table's area and the two cells of its size. -/
def Fr (m m' : W → W) : Prop := ∀ a, ¬ InT a → a ≠ 68719478024 → a ≠ 68719478144 → m' a = m a

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
/-- **`nd_room`.** -/
theorem nd_room_wp {C : Ctx} (hA : DomAll C) {X : MlS → W → St σ → Prop} (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} {sl : Nat → W} {cnt hn : Nat} (hf : DropOk s.ffi relName)
    (h : NdS C s.mem sl cnt hn) (hl : limF hn ≤ cnt) :
    wp (Nm.l_nd_room C) (fun _ s' => SameF s.ffi s'.ffi ∧ Fr s.mem s'.mem ∧ ∃ sl' hn', NdS C s'.mem sl' cnt hn' ∧ cnt < limF hn') X s := by
  have h0 := h.pos; have h28 := h.hn28; have h20 := h.h20; have hcap := h.tab.cap
  dsimp only [Nm.l_nd_room, Nm.s_nd_room]
  refine wp_ev (a := nw (2 ^ 31 + 16 * cnt)) (by rw [← h.nd]; exact glb hA _ _ (by decide) (by decide) (by decide)) (wp_ite (fun _ => wp_throw (hX _)) fun hc => ?_)
  have h27 : cnt < 117440512 := by
    rw [BitVec.le_def, nw_toNat (by omega), show (4026531840 : W).toNat = 4026531840 from rfl] at hc; omega
  have en : nw (2 ^ 31 + 16 * cnt) = nid cnt := BitVec.eq_of_toNat_eq (by rw [nid_nat (Nat.lt_trans h27 (by decide)), nw_toNat (by omega)])
  have ec : (nw (2 ^ 31 + 16 * cnt) - 2147483648) >>> (4 : Nat) = nw cnt := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_sub, nw_toNat (by omega), nw_toNat (by omega), show (2147483648 : W).toNat = 2 ^ 31 from rfl]; omega)
  refine wp_ev (a := nw hn) (by show ld64 C s.mem _ = _; rw [← h.hnc]; exact glb hA _ _ (by decide) (by decide) (by decide)) ?_
  refine wp_retS ?_
  rw [ec]
  have eL : 106300440576 + (nw hn + nw cnt + 16) <<< (2 : Nat) = slA (hn + cnt + 16) := by
    unfold slA; refine congrArg (fun y : W => 106300440576 + y <<< (2 : Nat)) (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.toNat_add, BitVec.toNat_add, nw_toNat (by omega), nw_toNat (by omega), nw_toNat (by omega), show (16 : W).toNat = 16 from rfl]; omega
  rw [eL]
  -- the table is emptied
  refine wp_seqS (wp_popS (wp_seqS (zero_wp hA (by omega) fun p s1 f1 z1 o1 => ?_)))
  have aL := slA_nat (j := hn + cnt + 16) (by omega)
  show wp _ _ _ _
  try nrm
  have el : (slA (hn + cnt + 16) - 106300440576).toNat = 4 * (hn + cnt + 16) := by
    rw [BitVec.toNat_sub, aL, show (106300440576 : W).toNat = 106300440576 from rfl]; omega
  refine wp_call_drop (hf.same ⟨by rw [f1], by rw [f1]⟩) ⟨by rw [el, show (106300440576 : W).toNat = 106300440576 from rfl]; omega, fun x x1 x2 => ?_⟩ fun m2 f2 hf2 hz2 ho2 => wp_pure ?_
  · rw [el] at x2
    rw [show (106300440576 : W).toNat = 106300440576 from rfl] at x1 x2
    have := align8_toNat x; exact hA _ (by omega) (by omega) (by omega)
  have z2 : ∀ j, j < 2 ^ 29 → ld32 C m2 (slA j) = some 0 := fun j hj => by
    refine rd_zero hA hj (hz2 _ ?_)
    by_cases c : j < hn + cnt + 16
    · exact z1 j c
    · rcases o1 (align8 (slA j)) with e | e
      · -- a slot above the run was empty before
        have q := h.rd j hj
        rw [h.tab.top j (by omega)] at q
        by_cases c2 : j = hn + cnt + 16 ∧ j % 2 = 1
        · have := z1 (j - 1) (by omega)
          have e2 : align8 (slA (j - 1)) = align8 (slA j) := BitVec.eq_of_toNat_eq (by rw [align8_toNat, align8_toNat, slA_nat (by omega), slA_nat hj]; omega)
          rw [← e2]; exact this
        · rw [e]
          -- both halves of the word are empty slots
          have q1 := h.rd (j / 2 * 2) (by omega); have q2 := h.rd (j / 2 * 2 + 1) (by omega)
          rw [h.tab.top _ (by omega)] at q1 q2
          have a1 := slA_nat (j := j / 2 * 2) (by omega); have a2 := slA_nat (j := j / 2 * 2 + 1) (by omega)
          have e1 : align8 (slA (j / 2 * 2)) = align8 (slA j) := BitVec.eq_of_toNat_eq (by rw [align8_toNat, align8_toNat, a1, slA_nat hj]; omega)
          have e2 : align8 (slA (j / 2 * 2 + 1)) = align8 (slA j) := BitVec.eq_of_toNat_eq (by rw [align8_toNat, align8_toNat, a2, slA_nat hj]; omega)
          rw [ld32_eq C _ (by omega), ite_eq_left (dom_sl hA (by omega)).1, e1, ite_eq_left (by omega)] at q1
          rw [ld32_eq C _ (by omega), ite_eq_left (dom_sl hA (by omega)).1, e2, ite_eq_right (by omega)] at q2
          have q1 := congrArg BitVec.toNat (Option.some.inj q1); have q2 := congrArg BitVec.toNat (Option.some.inj q2)
          unfold lo32 at q1; unfold hi32 at q2
          rw [BitVec.toNat_ofNat, show (0 : W).toNat = 0 from rfl] at q1 q2
          have := (s.mem (align8 (slA j))).isLt
          exact BitVec.eq_of_toNat_eq (by rw [show (0 : W).toNat = 0 from rfl]; omega)
      · exact e.1
  have o2 : ∀ a, ¬ InT a → m2 a = s.mem a := fun a ha => by
    rw [ho2 a fun x x1 x2 e => ha ?_]
    · exact (o1 a).resolve_right fun e => ha e.2
    · rw [el] at x2
      rw [show (106300440576 : W).toNat = 106300440576 from rfl] at x1 x2
      have := align8_toNat x; rw [e] at this; unfold InT; omega
  have g0 : ∀ q : W, q.toNat < 106300440576 → ¬ InT q := fun q hq hi => by unfold InT at hi; omega
  obtain ⟨gr, gr'⟩ := limF_grow h20 h28 h.le h27 hl
  generalize hN : min (hn + hn / 2) (2 ^ 28) = hn' at gr gr'
  have hn28' : hn' ≤ 2 ^ 28 := by omega
  have hlF : limF hn' ≤ hn' := by unfold limF; split <;> omega
  try nrm
  -- the new size
  refine wp_seqI (fun vs s' => vs = [nw cnt, nw hn', nw (2 ^ 31 + 16 * cnt)] ∧ s'.mem = m2 ∧ SameF s.ffi s'.ffi) ?_ ?_
  · have hsf : SameF s.ffi f2 := SameF.trans ⟨by rw [f1], by rw [f1]⟩ hf2
    have e15 : (nw hn + nw hn >>> (1 : Nat)).toNat = hn + hn / 2 := by
      rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, nw_toNat (by omega), Nat.shiftRight_eq_div_pow]; omega
    refine wp_ite (fun g => wp_pure ⟨?_, rfl, hsf⟩) fun g => wp_pure ⟨?_, rfl, hsf⟩
    · change (268435456 : W) < nw hn + nw hn >>> (1 : Nat) at g
      show [nw cnt, 268435456, nw (2 ^ 31 + 16 * cnt)] = _
      rw [BitVec.lt_def, e15, show (268435456 : W).toNat = 2 ^ 28 from rfl] at g
      have : hn' = 2 ^ 28 := by omega
      rw [this, show nw (2 ^ 28) = 268435456 by decide]
    · change ¬ (268435456 : W) < nw hn + nw hn >>> (1 : Nat) at g
      show [nw cnt, nw hn + nw hn >>> (1 : Nat), nw (2 ^ 31 + 16 * cnt)] = _
      rw [BitVec.lt_def, e15, show (268435456 : W).toNat = 2 ^ 28 from rfl] at g
      have : nw hn + nw hn >>> (1 : Nat) = nw hn' := BitVec.eq_of_toNat_eq (by rw [e15, nw_toNat (by omega)]; omega)
      rw [← this]
  rintro vs s2 ⟨rfl, m2', f2'⟩
  try nrm
  refine wp_upd (m := upd1 m2 68719478024 (nw hn')) (by show st64 C s2.mem _ _ = _; rw [m2', st64_upd1, ite_eq_left (hA _ (by decide) (by decide) (by decide))]) ?_
  -- the new limit
  refine wp_seqS (wp_popS (wp_seqI (fun vs s' => (∃ w : W, vs = [w, nw cnt, nw hn', nw (2 ^ 31 + 16 * cnt)] ∧ w.toNat = min (2 ^ 31 + 16 * (hn' - hn' / 8)) 4026531840) ∧ s'.mem = upd1 m2 68719478024 (nw hn') ∧ SameF s.ffi s'.ffi) ?_ ?_))
  · have e78 : (2147483648 + (nw hn' - nw hn' >>> (3 : Nat)) <<< (4 : Nat)).toNat = 2 ^ 31 + 16 * (hn' - hn' / 8) := by
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_sub, BitVec.toNat_ushiftRight, nw_toNat (by omega), Nat.shiftRight_eq_div_pow, show (2147483648 : W).toNat = 2 ^ 31 from rfl]; omega
    refine wp_ite (fun g => wp_pure ⟨⟨_, rfl, ?_⟩, rfl, f2'⟩) fun g => wp_pure ⟨⟨_, rfl, ?_⟩, rfl, f2'⟩
    · rw [BitVec.lt_def, e78, show (4026531840 : W).toNat = 4026531840 from rfl] at g
      rw [show (4026531840 : W).toNat = 4026531840 from rfl]; omega
    · rw [BitVec.lt_def, e78, show (4026531840 : W).toNat = 4026531840 from rfl] at g
      rw [e78]; omega
  rintro vs s3 ⟨⟨w, rfl, hw⟩, m3, f3⟩
  try nrm
  refine wp_seqI (fun vs s' => vs = [nw (2 ^ 31 + 16 * limF hn'), nw cnt, nw hn', nw (2 ^ 31 + 16 * cnt)] ∧ s'.mem = upd1 m2 68719478024 (nw hn') ∧ SameF s.ffi s'.ffi) ?_ ?_
  · refine wp_ite (fun g => wp_pure ⟨?_, m3, f3⟩) fun g => wp_pure ⟨?_, m3, f3⟩
    · have g := congrArg BitVec.toNat g
      rw [nw_toNat (by omega), show (268435456 : W).toNat = 2 ^ 28 from rfl] at g
      have : limF hn' = 117440512 := by unfold limF; rw [ite_eq_left g]
      rw [this, show nw (2 ^ 31 + 16 * 117440512) = 4026531840 by decide]
    · have g : hn' ≠ 2 ^ 28 := fun e => g (by rw [e]; decide)
      have : w = nw (2 ^ 31 + 16 * limF hn') := BitVec.eq_of_toNat_eq (by
        have : limF hn' = min (hn' - hn' / 8) 117440512 := by unfold limF; rw [ite_eq_right g]
        rw [hw, nw_toNat (by omega)]; omega)
      rw [this]
  rintro vs s4 ⟨rfl, m4, f4⟩
  try nrm
  generalize hm0 : upd1 (upd1 m2 68719478024 (nw hn')) 68719478144 (nw (2 ^ 31 + 16 * limF hn')) = m0
  refine wp_upd (m := m0) (by show st64 C s4.mem _ _ = _; rw [m4, st64_upd1, ite_eq_left (hA _ (by decide) (by decide) (by decide)), hm0]) (wp_pure ?_)
  show wp _ _ _ _
  try nrm
  have c1 : m0 68719478024 = nw hn' := by rw [← hm0, upd1_ne _ _ (by decide), upd1_self]
  have c2 : m0 68719478144 = nw (2 ^ 31 + 16 * limF hn') := by rw [← hm0, upd1_self]
  have c3 : ∀ a, a ≠ 68719478024 → a ≠ 68719478144 → m0 a = m2 a := fun a x y => by rw [← hm0, upd1_ne _ _ y, upd1_ne _ _ x]
  have z0 : ∀ j, j < 2 ^ 29 → ld32 C m0 (slA j) = some 0 := fun j hj => by
    rw [← z2 j hj, ld32_eq C _ (sl_mod j hj), ld32_eq C _ (sl_mod j hj)]
    have := (dom_sl hA hj).2
    rw [c3 _ (fun e => by rw [e] at this; unfold InT at this; exact absurd this (by decide)) fun e => by rw [e] at this; unfold InT at this; exact absurd this (by decide)]
  have k0 : ∀ m' : W → W, (∀ a, ¬ InT a → m' a = m0 a) → ∀ n, n < 2 ^ 27 → keyOf m' n = keyOf s.mem n := fun m' hm' n hn => by
    refine keyOf_congr (fun a ha => ?_) hn
    rw [hm' a (g0 a (by omega)), c3 a (fun e => by rw [e] at ha; revert ha; decide) (fun e => by rw [e] at ha; revert ha; decide), o2 a (g0 a (by omega))]
  -- every node again
  refine wp_popS (wp_seqS ?_)
  have en1 : (2147483648 + 16 : W) = nid 1 := by decide
  rw [en1, en]
  refine wp_while (fun vs s' => ∃ x sl', 0 < x ∧ x ≤ cnt ∧ vs = [nid x, nw cnt, nw hn', nid cnt] ∧ SameF s.ffi s'.ffi ∧ (∀ a, ¬ InT a → s'.mem a = m0 a) ∧
    NdH sl' (keyOf s.mem) x hn' ∧ ∀ j, j < 2 ^ 29 → ld32 C s'.mem (slA j) = some (sl' j)) ?_ ⟨1, _, by decide, h0, rfl, f4, fun _ _ => rfl, NdH.empty (by omega) _, z0⟩
  rintro vs s5 ⟨x, sl', x0, x1, rfl, f5, o5, t5, r5⟩
  have nx := nid_nat (n := x) (by omega)
  refine ⟨_, rfl, fun g => ?_, fun g => ?_⟩
  · -- done
    have g : ¬ nid x < nid cnt := fun c => by
      simp only [List.getD_cons_zero, List.getD_cons_succ, c, ite_true] at g; exact absurd g (by decide)
    rw [BitVec.lt_def, nx, nid_nat (Nat.lt_trans h27 (by decide))] at g
    obtain rfl : x = cnt := by omega
    show wp _ _ _ _
    have k5 := k0 _ o5
    refine wp_pure ⟨f5, fun a a1 a2 a3 => ?_, sl', hn', ⟨⟨t5.congr fun n q => k5 n (by omega), r5, hn28', ?_⟩, fun n q q' => ?_, h0, by omega, ?_, by omega, ?_⟩, gr⟩
    · rw [o5 a a1, c3 a a2 a3, o2 a a1]
    · rw [o5 _ (g0 _ (by decide)), c1]
    · rw [k5 n (by omega)]; exact h.ch n q q'
    · rw [o5 _ (g0 _ (by decide)), c2]
    · rw [o5 _ (g0 _ (by decide)), c3 _ (by decide) (by decide), o2 _ (g0 _ (by decide)), h.nd]
  have g : nid x < nid cnt := Decidable.byContradiction fun c => by
    simp only [List.getD_cons_zero, List.getD_cons_succ, c, ite_false] at g; exact absurd rfl g
  rw [BitVec.lt_def, nx, nid_nat (Nat.lt_trans h27 (by decide))] at g
  have hx : x < cnt := by omega
  obtain ⟨d1, d0⟩ := dom_w1 (C := C) hA (N := nid x) (by omega) (by omega) (by omega)
  have ek := k0 _ o5 x (by omega)
  have chx := h.ch x x0 hx
  generalize hk : keyOf s.mem x = k at ek chx
  have e0 : s5.mem (nid x) = k.1 := by rw [← ek]; rfl
  generalize hv : s5.mem (w1A (nid x)) = v
  have e1 : k.2 = nrm1 v := by rw [← ek, ← hv]; rfl
  try nrm
  refine wp_ev (a := k.1) (by show ld64 C s5.mem _ = _; rw [← e0]; exact ld64_dom d0) (wp_ev (a := v) (by show ld64 C s5.mem _ = _; rw [← hv]; exact ld64_dom d1) (wp_popS (wp_seqI
    (fun vs s' => vs = [k.2, k.1, nid x, nw cnt, nw hn', nid cnt] ∧ Still s5 s') ?_ ?_)))
  · rw [e1]; unfold nrm1
    refine wp_ite (fun g => ?_) fun g => ?_
    · rw [ite_eq_left g]; exact wp_pure ⟨rfl, rfl, rfl⟩
    · rw [ite_eq_right g]; exact wp_pure ⟨rfl, rfl, rfl⟩
  rintro vs s6 ⟨rfl, m6, f6⟩
  try nrm
  have hs : 106300440576 + (((k.1 * 11400714819323198485 ^^^ (k.1 * 11400714819323198485) >>> (29 : Nat) ^^^ k.2) * 14029467366897019727) >>> (32 : Nat) * nw hn') >>> (32 : Nat) <<< (2 : Nat) = slA (hom k hn') := hom_slot k hn28'
  have ht : ((k.1 * 11400714819323198485 ^^^ (k.1 * 11400714819323198485) >>> (29 : Nat) ^^^ k.2) * 14029467366897019727) >>> (27 : Nat) &&& 15 = htg k := rfl
  rw [hs, ht]
  have lo := and32 k.1; have hi := sh32 k.1
  have ktg' : ktg k = k.2 >>> (32 : Nat) := rfl
  generalize htg' : k.2 >>> (32 : Nat) = tg at ktg'
  -- the newest child
  refine wp_popS (wp_seqS (wp_popS (wp_seqI (fun vs s' => (∃ w : W, vs = [w, tg, htg k, slA (hom k hn'), k.2, k.1, nid x, nw cnt, nw hn', nid cnt] ∧ w.toNat = kch k) ∧ Still s5 s') ?_ ?_)))
  · unfold kch; rw [ktg']
    dsimp only
    refine wp_ite (fun g1 => wp_ite (fun g2 => ?_) fun g2 => wp_ite (fun g3 => wp_pure ⟨⟨_, rfl, ?_⟩, m6, f6⟩) fun g3 => wp_pure ⟨⟨_, rfl, ?_⟩, m6, f6⟩) fun g1 => wp_pure ⟨⟨_, rfl, ?_⟩, m6, f6⟩
    · rw [BitVec.le_def] at g1 g2
      have g1 : 4 ≤ tg.toNat := g1
      have g2 : tg.toNat ≤ 7 := g2
      refine wp_seqI (fun vs s' => (∃ w : W, vs = [w, tg, htg k, slA (hom k hn'), k.2, k.1, nid x, nw cnt, nw hn', nid cnt] ∧ w.toNat = max (k.1.toNat % 2 ^ 32) (k.1.toNat / 2 ^ 32)) ∧ Still s5 s') ?_ ?_
      · refine wp_ite (fun g => wp_pure ⟨⟨_, rfl, ?_⟩, m6, f6⟩) fun g => wp_pure ⟨⟨_, rfl, ?_⟩, m6, f6⟩ <;> rw [BitVec.lt_def, lo, hi] at g
        · rw [hi]; omega
        · rw [lo]; omega
      rintro vs s7 ⟨⟨w, rfl, hw⟩, m7, f7⟩
      try nrm
      rw [ite_eq_left (show 4 ≤ tg.toNat ∧ tg.toNat ≤ 7 from ⟨g1, g2⟩)]
      refine wp_ite (fun g => ?_) fun g => wp_pure ⟨⟨_, rfl, ?_⟩, m7, f7⟩
      · have g : tg.toNat = 7 := by rw [g]; rfl
        have cv : (v &&& 4294967295).toNat = k.2.toNat % 2 ^ 32 := by
          rw [and32, e1]; refine (nrm1_c ?_).symm; rw [← e1, htg', g]
        rw [ite_eq_left g]
        refine wp_ev (a := v) (by show ld64 C s7.mem _ = _; rw [m7, ← hv]; exact ld64_dom d1) (wp_ite (fun g => wp_pure ⟨⟨_, rfl, ?_⟩, m7, f7⟩) fun g => wp_pure ⟨⟨_, rfl, ?_⟩, m7, f7⟩) <;> rw [BitVec.lt_def, cv, hw] at g
        · rw [cv]; omega
        · rw [hw]; omega
      · rw [ite_eq_right (fun e : tg.toNat = 7 => g (BitVec.eq_of_toNat_eq e)), hw]
    · rw [BitVec.le_def] at g2
      have g2 : ¬ tg.toNat ≤ 7 := g2
      rw [ite_eq_right (fun e => g2 e.2), ite_eq_left (by rw [g3]; rfl), hi]
    · rw [BitVec.le_def] at g2
      have g2 : ¬ tg.toNat ≤ 7 := g2
      rw [ite_eq_right (fun e => g2 e.2), ite_eq_right (fun e : tg.toNat = 12 => g3 (BitVec.eq_of_toNat_eq e))]; rfl
    · rw [BitVec.le_def] at g1
      have g1 : ¬ 4 ≤ tg.toNat := g1
      rw [ite_eq_right (fun e => g1 e.1), ite_eq_right (by omega)]; rfl
  rintro vs s7 ⟨⟨w, rfl, hw⟩, m7, f7⟩
  try nrm
  have kx : kch k < 2 ^ 31 + 16 * x := by omega
  have r7 : ∀ j, j < 2 ^ 29 → ld32 C s7.mem (slA j) = some (sl' j) := by rw [m7]; exact r5
  -- the slot, stored
  have fin : ∀ (i : Nat) (s8 : St σ), (∀ i', i' < i → sl' (path k hn' i') ≠ 0) → ((∀ j, i ≤ j → path k hn' (j + 1) = path k hn' j + 1) ∨ sl' (path k hn' i) = 0) → Still s5 s8 →
      wp ((PM.while (fun x1 x2 => ld32 C x2.mem (x1.getD 1 0)) (fun x => PM.pure (SR.norm (x.set 1 (x.getD 1 0 + 4)))) [htg k, slA (path k hn' i), k.2, k.1, nid x, nw cnt, nw hn', nid cnt]).seqS fun x =>
        PM.upd (fun x_1 => st32 C x_1 (x.getD 1 0) (x.getD 4 0 + x.getD 0 0)) (PM.pure (SR.norm (x.set 4 (x.getD 4 0 + 16)))))
      (fun r s' => ∃ q, r = SR.norm (q ++ [nid (x + 1), nw cnt, nw hn', nid cnt]) ∧ q.length = 4 ∧ SameF s.ffi s'.ffi ∧ (∀ a, ¬ InT a → s'.mem a = m0 a) ∧ ∃ sl'', NdH sl'' (keyOf s.mem) (x + 1) hn' ∧ ∀ j, j < 2 ^ 29 → ld32 C s'.mem (slA j) = some (sl'' j)) X s8 := fun i s8 i1 i2 ⟨m8, f8⟩ => by
    refine wp_seqS (skip_wp t5 x0 hn28' (by rw [m8]; exact r5) kx i1 i2 fun j s9 j1 j2 ⟨m9, f9⟩ => ?_)
    show wp _ _ _ _
    try nrm
    have hb := t5.bound x0 kx j1
    rw [enc_eq]
    obtain ⟨m', w1, w2, w3⟩ := slot_st hA r5 (j := path k hn' j) (by omega) (enc_lt (x := x) (by omega) k)
    have tp := t5.put x0 kx j1 j2 (by omega) (by omega) fun n n0 n1 e => by have := h.tab.uq n x n0 (by omega) x0 hx (e.trans hk.symm); omega
    refine wp_upd (m := m') (by show st32 C s9.mem _ _ = _; rw [m9, m8]; exact w1) (wp_pure ⟨[htg k, slA (path k hn' j), k.2, k.1], ?_, rfl, ?_, fun a ha => (w3 a ha).trans (o5 a ha), _, tp.congr fun n _ => ?_, w2⟩)
    · have : nid x + 16 = nid (x + 1) := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, nx, nid_nat (by omega), show (16 : W).toNat = 16 from rfl]; omega)
      rw [← this]; rfl
    · show SameF s.ffi s9.ffi; rw [f9, f8]; exact f5
    · by_cases c : n = x
      · rw [ite_eq_left c, c, hk]
      · rw [ite_eq_right c]
  refine wp_ite (fun g => wp_pure ?_) fun g => ?_
  · have k0 : kch k = 0 := by rw [← hw, g]; rfl
    have p0 : slA (hom k hn') = slA (path k hn' 0) := by rw [path_leaf k0, Nat.add_zero]
    show wp _ _ _ _
    rw [p0]
    refine (fin 0 _ (fun _ h => absurd h (Nat.not_lt_zero _)) (.inl fun j _ => by rw [path_leaf k0, path_leaf k0]; omega) ⟨m7, f7⟩).imp ?_ fun _ _ _ h => h
    rintro r s' ⟨q, rfl, el, g1, g2, sl'', g3, g4⟩
    match q, el with
    | [a, b, c, d], _ => exact ⟨x + 1, sl'', by omega, hx, rfl, g1, g2, g3, g4⟩
  · have k0 : kch k ≠ 0 := fun e => g (BitVec.eq_of_toNat_eq (by rw [hw, e]; rfl))
    have k1 : 2 ^ 31 ≤ kch k := by omega
    have hll : loc k + 16 < 2 ^ 29 := by unfold loc; omega
    rw [loc_slot hw k1 (by omega) (by omega), slA_end hll]
    refine wp_popS (eight_wp r7 hll (fun i p s8 i1 i2 i3 i4 => ?_) fun p s8 i2 i4 => ?_)
    · show wp _ _ _ _
      rw [← path_kid (hn := hn') k0 i1]
      refine (fin i s8 (fun i' h => by rw [path_kid k0 (by omega)]; exact i2 i' h) (.inr (by rw [path_kid k0 i1]; exact i3)) ⟨i4.1.trans m7, i4.2.trans f7⟩).imp ?_ fun _ _ _ h => h
      rintro r s' ⟨q, rfl, el, g1, g2, sl'', g3, g4⟩
      match q, el with
      | [a, b, c, d], _ => exact ⟨x + 1, sl'', by omega, hx, rfl, g1, g2, g3, g4⟩
    · show wp _ _ _ _
      have p8 : slA (hom k hn') = slA (path k hn' 16) := by rw [path_late k0 (Nat.le_refl _), Nat.sub_self, Nat.add_zero]
      rw [p8]
      refine (fin 16 s8 (fun i' h => by rw [path_kid k0 h]; exact i2 i' h) (.inl fun j hj => by rw [path_late k0 (by omega), path_late k0 hj]; omega) ⟨i4.1.trans m7, i4.2.trans f7⟩).imp ?_ fun _ _ _ h => h
      rintro r s' ⟨q, rfl, el, g1, g2, sl'', g3, g4⟩
      match q, el with
      | [a, b, c, d], _ => exact ⟨x + 1, sl'', by omega, hx, rfl, g1, g2, g3, g4⟩
end ConPanqueque.Lift.Nd
#print axioms ConPanqueque.Lift.Nd.nd_room_wp
