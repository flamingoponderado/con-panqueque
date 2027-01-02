import ConPanqueque.Lift.Checker.ShTerm
import ConPanqueque.Lift.Checker.NdMk

/-!
# the number of a permanent term, if there is one

**`nd_get_wp`**: `nd_get` looks for a row in the table of the permanent terms, as `nd_mk` does, and makes none.
-/

namespace ConPanqueque.Lift.Nd
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Front ConPanqueque.Lift.Lvl
open ConLeche NM.L2

variable {σ : Type}

/-- **`nd_get`**: 0, or a node with the key. -/
theorem nd_get_wp {C : Ctx} (hA : DomAll C) {X : MlS → W → St σ → Prop} {s : St σ} {cnt : Nat} {sl : Nat → W} {hn : Nat} (T1 : NdS C s.mem sl cnt hn) {k : Nat} {a b c : W} (hk13 : k ≤ 13)
    (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) (hc : c.toNat < 2 ^ 32) (hkc : kch (mkey k a b c) = 0 ∨ (2 ^ 31 ≤ kch (mkey k a b c) ∧ kch (mkey k a b c) < 2 ^ 31 + 16 * cnt ∧ kch (mkey k a b c) % 16 = 0)) :
    wp (Nm.l_nd_get C (nw k) a b c) (fun w s' => Still s s' ∧ (w = 0 ∨ ∃ n, w = nid n ∧ 0 < n ∧ n < cnt ∧ keyOf s.mem n = mkey k a b c)) X s := by
  have hc27 := T1.tab.cap; have hpos := T1.pos
  have hkn : (nw k).toNat = k := nw_toNat (by omega)
  have hKA := mkey_keyA (a := a) (b := b) hk13 hc
  have hkv := mkey_kch (k := k) hk13 ha hb hc
  have h28 := T1.hn28
  dsimp only [Nm.l_nd_get, Nm.s_nd_get]
  refine wp_retS ?_
  -- the key
  refine wp_seqI (fun vs s2 => vs = [(mkey k a b c).2, (mkey k a b c).1, nw k, a, b, c] ∧ Still s s2) ?_ ?_
  · refine wp_ite (fun g => wp_pure ⟨?_, rfl, rfl⟩) fun g => wp_pure ⟨?_, rfl, rfl⟩
    · have g' : k = 4 := by have g := congrArg BitVec.toNat g; rw [hkn] at g; exact g
      subst g'; rfl
    · have g' : k ≠ 4 := fun e => g (by rw [e]; rfl)
      unfold mkey; simp only [g', ite_false]
  rintro vs s2 ⟨rfl, m2, f2⟩
  nrm
  generalize hky : mkey k a b c = ky at hKA hkc hkv ⊢
  have hit : ∀ i s4, 0 < i → i < cnt → keyOf s.mem i = ky → Still s s4 → Still s s4 ∧ (nid i = 0 ∨ ∃ n, nid i = nid n ∧ 0 < n ∧ n < cnt ∧ keyOf s.mem n = ky) := fun i _ i0 i1 hi st => ⟨st, .inr ⟨i, rfl, i0, i1, hi⟩⟩
  -- where the probe starts
  refine wp_popS (wp_seqI (fun vs s3 => vs = endA ky 0 :: hsh ky >>> (32 : Nat) :: htg ky :: slA (path ky hn 0) :: ky.2 :: ky.1 :: nw k :: [a, b, c] ∧ Still s s3 ∧ ∀ n, 0 < n → n < cnt → Adj ky n → keyOf s.mem n ≠ ky) ?_ ?_)
  · refine wp_popS (wp_seqI (fun vs s3 => ∃ M : W, M.toNat = kch ky ∧ vs = M :: 0 :: hsh ky >>> (32 : Nat) :: htg ky :: hsh ky :: ky.2 :: ky.1 :: nw k :: [a, b, c] ∧ Still s s3) ?_ ?_)
    · simp only [hsh_eq, htg_eq]
      have n4 : (4 : W).toNat = 4 := rfl
      have n7 : (7 : W).toNat = 7 := rfl
      have n12 : (12 : W).toNat = 12 := rfl
      refine wp_ite (fun g => ?_) fun g => wp_pure ⟨0, ?_, rfl, m2, f2⟩
      · rw [BitVec.le_def, hkn, n4] at g
        refine wp_ite (fun g' => ?_) fun g' => ?_ <;> rw [BitVec.le_def, hkn, n7] at g'
        · rw [ite_eq_left ⟨g, g'⟩] at hkv
          refine wp_seqI (fun vs s3 => ∃ M : W, M.toNat = max a.toNat b.toNat ∧ vs = M :: 0 :: hsh ky >>> (32 : Nat) :: htg ky :: hsh ky :: ky.2 :: ky.1 :: nw k :: [a, b, c] ∧ Still s s3) ?_ ?_
          · refine wp_ite (fun l => wp_pure ⟨b, ?_, rfl, m2, f2⟩) fun l => wp_pure ⟨a, ?_, rfl, m2, f2⟩ <;> rw [BitVec.lt_def] at l <;> omega
          rintro vs s3 ⟨M, hM, rfl, m3, f3⟩
          nrm
          refine wp_ite (fun g7 => ?_) fun g7 => wp_pure ⟨M, ?_, rfl, m3, f3⟩
          · have g7 := congrArg BitVec.toNat g7
            rw [hkn, n7] at g7
            rw [ite_eq_left g7] at hkv
            refine wp_ite (fun l => wp_pure ⟨c, ?_, rfl, m3, f3⟩) fun l => wp_pure ⟨M, ?_, rfl, m3, f3⟩ <;> rw [BitVec.lt_def] at l <;> omega
          · rw [ite_eq_right fun e => g7 (by rw [e]; rfl)] at hkv; omega
        · rw [ite_eq_right (by omega)] at hkv
          refine wp_ite (fun g2 => wp_pure ⟨b, ?_, rfl, m2, f2⟩) fun g2 => wp_pure ⟨0, ?_, rfl, m2, f2⟩
          · have g2 := congrArg BitVec.toNat g2
            rw [hkn, n12] at g2
            rw [ite_eq_left g2] at hkv; exact hkv.symm
          · rw [ite_eq_right fun e => g2 (by rw [e]; rfl)] at hkv; exact hkv.symm
      · rw [BitVec.le_def, hkn, n4] at g
        rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hkv; exact hkv.symm
    rintro vs s3 ⟨M, hM, rfl, m3, f3⟩
    nrm
    refine wp_ite (fun g => ?_) fun g => ?_
    · have hz : kch ky = 0 := by rw [← hM, g]; rfl
      refine wp_ev (a := nw hn) (by show ld64 C s3.mem _ = _; rw [m3, ← T1.hnc]; exact ld64_dom (hA _ (by decide) (by decide) (by decide))) (wp_pure ⟨?_, ⟨m3, f3⟩, fun n _ _ q => by have := q.2; omega⟩)
      nrm
      rw [hom_slot ky h28, path_leaf hz]
      unfold endA; rw [ite_eq_left hz, Nat.add_zero]
    · have hz : kch ky ≠ 0 := fun e => g (BitVec.eq_of_toNat_eq (hM.trans e))
      have hr := hkc.resolve_left hz
      have hl : loc ky + 16 < 2 ^ 29 := by unfold loc; omega
      have h27 : kch ky < 4026531840 := by omega
      -- right behind the newer child
      refine wp_seqI (fun vs s4 => vs = [M, 0, hsh ky >>> (32 : Nat), htg ky, hsh ky, ky.2, ky.1, nw k, a, b, c] ∧ Still s s4 ∧ ∀ n, 0 < n → n < cnt → Adj ky n → keyOf s.mem n ≠ ky)
        (adj_wp (k0 := ky.1) (k1 := ky.2) hA (by rw [m3]; exact T1) hKA hM hr.1 hr.2.1 hr.2.2 (fun n n0 n1 e => hit n s3 n0 n1 (by rw [← m3]; exact e) ⟨m3, f3⟩) fun no => ⟨rfl, ⟨m3, f3⟩, fun n n0 n1 q => by rw [← m3]; exact no n n0 n1 q⟩) ?_
      rintro vs s4 ⟨rfl, st, no⟩
      nrm
      refine wp_pure ⟨?_, st, no⟩
      have q1 := loc_slot hM hr.1 h27 hr.2.2
      have q2 := slA_end hl
      have q3 : path ky hn 0 = loc ky := (path_kid hz (Nat.zero_lt_succ 15)).trans (Nat.add_zero _)
      have q4 : endA ky 0 = slA (loc ky + 16) := by unfold endA; rw [ite_eq_right hz, ite_eq_left (Nat.zero_lt_succ 15)]
      rw [q3, q4, ← q2, ← q1]
      clear q1 q2 q3 q4
      generalize (2147483648 : W) = z1
      generalize (106300440576 : W) = z2
      generalize (32 : W) = z3
      rfl
  rintro vs s3 ⟨rfl, ⟨m3, f3⟩, hna⟩
  -- the probe
  have T3 : NdT C s3.mem sl cnt hn := by rw [m3]; exact T1.toNdT
  refine wp_seqS (find_wp (tag := nw k) (k0 := ky.1) (k1 := ky.2) (R := [a, b, c]) hA T3 hpos hKA (by rcases hkc with e | e <;> (show kch ky < _; omega)) (by rw [m3]; exact hna) ?_ ?_)
  · intro i s4 i0 i1 hi ⟨m4, f4⟩
    exact ⟨⟨m4.trans m3, f4.trans f3⟩, .inr ⟨i, rfl, i0, i1, by rw [← m3]; exact hi⟩⟩
  · intro i e s4 _ _ _ ⟨m4, f4⟩
    exact wp_pure ⟨⟨m4.trans m3, f4.trans f3⟩, .inl rfl⟩

end ConPanqueque.Lift.Nd

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

variable {σ : Type}

/-- The memory is there. -/
theorem Dm.of {C : Ctx} (hA : DomAll C) : Dm C := fun k h1 h2 h3 => hA _ (by rw [nw64 (by omega)]; exact h1) (by rw [nw64 (by omega)]; exact h2) (by rw [nw64 (by omega)]; exact h3)

/-- **`nd_get`, as the core uses it.** -/
theorem nd_get_row {C : Ctx} (hA : DomAll C) {X : MlS → W → St σ → Prop} {s : St σ} {cnt : Nat} {sl : Nat → W} {hn : Nat} (T1 : Nd.NdS C s.mem sl cnt hn) {t a b c : Nat} (ht : t < 13)
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32) (hh : Chp (2 ^ 31 + 16 * cnt) t a b c) :
    wp (Nm.l_nd_get C (nw t) (nw a) (nw b) (nw c)) (fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ (w = 0 ∨ ∃ r, w = nw r ∧ N0 < r ∧ r < 2 ^ 31 + 16 * cnt ∧ r % 16 = 0 ∧ s.mem (nw r) = nw (a + 2 ^ 32 * b) ∧
      (t = 4 → ld8 C s.mem (nw (r + 12)) = some (nw 4)) ∧ (t ≠ 4 → s.mem (nw (r + 8)) &&& nw 1099511627775 = nw (c + 2 ^ 32 * t)))) X s := by
  have a1 : (nw a).toNat = a := nw64 (by omega)
  have b1 : (nw b).toNat = b := nw64 (by omega)
  have c1 : (nw c).toNat = c := nw64 (by omega)
  have hc27 := T1.tab.cap
  have n0 : N0 = 2 ^ 31 := rfl
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hh
  refine (Nd.nd_get_wp hA T1 (k := t) (a := nw a) (b := nw b) (c := nw c) (by omega) (by omega) (by omega) (by omega) ?_).imp ?_ fun _ _ _ x => x
  · rw [Nd.mkey_kch (by omega) (by omega) (by omega) (by omega), a1, b1, c1]
    split
    · rename_i q
      have i1 := h1 q.1 q.2; have i2 := h4 q.1 q.2
      split
      · rename_i q7
        have i3 := h2 q7; have i4 := h5 q7
        rcases Nat.le_total (max a b) c with x | x
        · rw [Nat.max_eq_right x]; omega
        · rw [Nat.max_eq_left x]; rcases Nat.le_total a b with y | y
          · rw [Nat.max_eq_right y]; omega
          · rw [Nat.max_eq_left y]; omega
      · rcases Nat.le_total a b with y | y
        · rw [Nat.max_eq_right y]; omega
        · rw [Nat.max_eq_left y]; omega
    · split
      · rename_i q
        have := h3 q; have := h6 (.inl q); omega
      · exact .inl rfl
  · rintro w s' ⟨⟨m1, f1⟩, r⟩
    refine ⟨m1, f1, r.imp id ?_⟩
    rintro ⟨n, rfl, n1, n2, n3⟩
    have e : Nd.nid n = nw (2 ^ 31 + 16 * n) := BitVec.eq_of_toNat_eq (by rw [Nd.nid_nat (by omega), nw64 (by omega)])
    have n3' := Prod.mk.inj n3
    have k0 : s.mem (Nd.nid n) = nw a ||| nw b <<< (32 : Nat) := n3'.1
    have hw : Front.w1A (Nd.nid n) = nw ((2 ^ 31 + 16 * n) + 8) := by unfold Front.w1A; rw [e, show (8 : W) = nw 8 from rfl, nw_add]
    have key := (Nd.key_eq (Nd.mkey_keyA (a := nw a) (b := nw b) (c := nw c) (k := t) (by omega) (by omega)) (m := s.mem) (n := n) k0).1 n3
    rw [hw] at key
    refine ⟨2 ^ 31 + 16 * n, e, by omega, by omega, by omega, ?_, fun q => ?_, fun q => ?_⟩
    · rw [← pair_or ha hb, ← k0, e]
    · rw [ite_eq_left (by rw [q]; rfl)] at key
      rw [ld8_nw (Dm.of hA) (by omega) (by omega), show (2 ^ 31 + 16 * n) + 12 - ((2 ^ 31 + 16 * n) + 12) % 8 = (2 ^ 31 + 16 * n) + 8 by omega, show ((2 ^ 31 + 16 * n) + 12) % 8 = 4 by omega,
        show 256 ^ 4 = 2 ^ 32 from rfl, key]
    · have q' : nw t ≠ 4 := fun x => q ((nw_iff (b := 4) (by omega) (by decide)).1 x)
      rw [ite_eq_right q'] at key
      refine key.trans ?_
      unfold Nd.mkey; simp only [q, ite_false]
      exact pair_or hc (by omega)

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.nd_get_row
