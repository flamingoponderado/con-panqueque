import ConPanqueque.Lift.Trial.NmTab

/-!
# Trial: the bytes of a new name go into the pool, eight at a time
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem W8_dig {B : Nat → Nat} (hB : ∀ k, B k < 256) (d : Nat) : ∀ r, r < 8 → W8 B d / 256 ^ r % 256 = B (d + r) := by
  have h0 := hB d; have h1 := hB (d + 1); have h2 := hB (d + 2); have h3 := hB (d + 3); have h4 := hB (d + 4); have h5 := hB (d + 5); have h6 := hB (d + 6); have h7 := hB (d + 7)
  intro r hr
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  unfold W8
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow, Nat.add_zero] <;> omega

theorem Bt_keep {m m' : W → W} {a : W} {k : Nat} (h : a.toNat + k < 2 ^ 64) (o : ∀ q : W, a.toNat + k ≤ q.toNat + 7 → q.toNat ≤ a.toNat + k → m' q = m q) : Bt m' a k = Bt m a k := by
  have e1 := off_nat (p := a) (k := k) h
  have e2 := align8_toNat (a + nw k)
  show byt _ _ = byt _ _
  unfold byt
  rw [o _ (by omega) (by omega)]

theorem copy8_wp (hA : DomAll C) {s : St σ} {a : W} {l : List UInt8} (hs : SrcB C s.mem a l) {o : W} (o8 : o.toNat % 8 = 0) (o1 : 2 ^ 30 ≤ o.toNat) (o2 : o.toNat + l.length + 8 ≤ 335007449088)
    (hd : a.toNat + l.length + 16 ≤ o.toNat ∨ o.toNat + l.length + 16 ≤ a.toNat) (v x1 x2 x3 x4 x5 : W) {Q : SR → St σ → Prop}
    (hK : ∀ j (s' : St σ), s'.ffi = s.ffi → Ats (Bt s'.mem o) 0 l → (∀ q : W, q.toNat < o.toNat ∨ o.toNat + l.length + 7 ≤ q.toNat → s'.mem q = s.mem q) → Q (.norm [j, o, v, x1, x2, x3, x4, x5, a, nw l.length]) s') :
    wp (PM.while (fun x1 _ => some (if x1.getD 0 0 < x1.getD 9 0 then 1 else 0))
      (fun x => PM.ev (fun s => ld64 C s.mem (x.getD 8 0 + x.getD 0 0 &&& 18446744073709551608)) fun v =>
        if ((x.getD 8 0 + x.getD 0 0 &&& 7) <<< (3 : Nat)).toNat < 64 then
          PM.ev (fun s => ld64 C s.mem ((x.getD 8 0 + x.getD 0 0 &&& 18446744073709551608) + 8)) fun v_3 =>
            if BitVec.toNat (63 ^^^ (x.getD 8 0 + x.getD 0 0 &&& 7) <<< (3 : Nat)) < 64 then
              PM.upd (fun x_1 => st64 C x_1 (x.getD 1 0 + x.getD 0 0) (v >>> ((x.getD 8 0 + x.getD 0 0 &&& 7) <<< (3 : Nat)).toNat ||| v_3 <<< (1 : Nat) <<< BitVec.toNat (63 ^^^ (x.getD 8 0 + x.getD 0 0 &&& 7) <<< (3 : Nat))))
                (PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 8))))
            else PM.fault
        else PM.fault) [0, o, v, x1, x2, x3, x4, x5, a, nw l.length]) Q X s := by
  have hlt := hs.rd.lt
  refine wp_while (fun vs s' => ∃ j, 8 * j ≤ l.length + 7 ∧ vs = [nw (8 * j), o, v, x1, x2, x3, x4, x5, a, nw l.length] ∧ s'.ffi = s.ffi ∧ (∀ i, i < j → s'.mem (o + nw (8 * i)) = nw (W8 (Bt s.mem a) (8 * i))) ∧
    ∀ q : W, q.toNat < o.toNat ∨ o.toNat + 8 * j ≤ q.toNat → s'.mem q = s.mem q) ?_ ⟨0, Nat.zero_le _, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ => rfl⟩
  rintro _ ⟨m1, k1, f1⟩ ⟨j, hj, rfl, f2, hw, hf⟩
  dsimp only at f2 hw hf
  subst f2
  have cc : nw (8 * j) < nw l.length ↔ 8 * j < l.length := nw_lt (by omega) (by omega)
  refine ⟨if 8 * j < l.length then 1 else 0, by simp only [List.getD_cons_zero, List.getD_cons_succ, cc], fun h => ?_, fun h => ?_⟩
  · have hge : ¬ 8 * j < l.length := fun y => by rw [ite_eq_left y] at h; exact absurd h (by decide)
    refine hK _ ⟨m1, k1, s.ffi⟩ rfl (fun i hi => ?_) fun q hq => hf q (by omega)
    rw [← hs.txt i hi, Nat.zero_add]
    have e1 := off_nat (p := o) (k := i) (by omega)
    have e3 := off_nat (p := o) (k := 8 * (i / 8)) (by omega)
    have ea : align8 (o + nw i) = o + nw (8 * (i / 8)) := BitVec.eq_of_toNat_eq (by rw [align8_toNat, e1, e3]; omega)
    show byt m1 (o + nw i) = _
    unfold byt
    rw [ea, hw _ (by omega), nw64 (W8_lt (Bt_lt _ _) _), W8_dig (Bt_lt _ _) _ _ (Nat.mod_lt _ (by decide)), e1]
    congr 1; omega
  have jl : 8 * j < l.length := Decidable.not_not.mp fun y => h (ite_eq_right y)
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero]
  refine wp_ev (hs.rd.w0 (m := m1) rfl (by omega)) (wp_g (sg1 _) (wp_ev (hs.rd.w (m := m1) rfl 8 rfl rfl (by omega)) (wp_g (sg2 _) ?_)))
  have hw2 := hs.rd.win (m := m1) (d := 8 * j) rfl 0 8 rfl rfl (by omega)
  have ew : (wd m1 a (8 * j) 0 >>> ((a + nw (8 * j) &&& 7) <<< (3 : Nat)).toNat ||| wd m1 a (8 * j) 8 <<< (1 : Nat) <<< (63 ^^^ (a + nw (8 * j) &&& 7) <<< (3 : Nat)).toNat) = nw (W8 (Bt s.mem a) (8 * j)) := by
    apply BitVec.eq_of_toNat_eq
    rw [hw2, nw64 (W8_lt (Bt_lt _ _) _)]
    exact W8_congr fun k hk => Bt_keep (by omega) fun q q1 q2 => hf q (by omega)
  rw [ew]
  have e3 := off_nat (p := o) (k := 8 * j) (by omega)
  refine wp_st64 (hA _ (by omega) (by omega) (by omega)) (wp_pure ⟨j + 1, by omega, ?_, rfl, fun i hi => ?_, fun q hq => ?_⟩)
  · rw [show nw (8 * j) + 8 = nw (8 * (j + 1)) from (BitVec.ofNat_add (8 * j) 8).symm]
  · show upd1 m1 _ _ _ = _
    by_cases c : i = j
    · subst c; rw [upd1_self]
    · have e4 := off_nat (p := o) (k := 8 * i) (by omega)
      rw [upd1_ne _ _ fun z => by have := congrArg BitVec.toNat z; omega]; exact hw i (by omega)
  · show upd1 m1 _ _ _ = _
    rw [upd1_ne _ _ fun z => by have := congrArg BitVec.toNat z; omega]; exact hf q (by omega)

end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.copy8_wp
