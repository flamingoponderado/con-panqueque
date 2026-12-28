import ConPanqueque.Lift.Trial.NdHash
import ConPanqueque.Lift.Trial.RecInv

/-!
# Trial: the search in the hash table of the nodes

`NdT`: the table in memory, over the keys that the node rows have.  **`find_wp`**: the probe loop of `nd_mk` returns the node with the key, or stops at the first empty slot of the
path, and then no node has the key.
-/

namespace ConPanqueque.Lift.Nd
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Front ConPanqueque.Lift.Lvl

variable {σ : Type}

theorem _root_.ConPanqueque.Lift.Front.glb {C : Ctx} (hA : DomAll C) (m : W → W) (q : W) (a : q.toNat % 8 = 0) (b : 68719476736 ≤ q.toNat) (c : q.toNat < 335007449088) : ld64 C m q = some (m q) := ld64_dom (hA q a (by omega) c)

/-- A state after some steps that change neither memory nor the foreign state. -/
abbrev _root_.ConPanqueque.Lift.Front.Still (s s' : St σ) : Prop := s'.mem = s.mem ∧ s'.ffi = s.ffi

/-- The id of the node `n`. -/
def nid (n : Nat) : W := 2147483648 + nw n

theorem nid_nat {n : Nat} (h : n < 2 ^ 27) : (nid n).toNat = 2 ^ 31 + n := by
  unfold nid; rw [BitVec.toNat_add, nw_toNat (by omega), show (2147483648 : W).toNat = 2 ^ 31 from rfl]; omega

/-- The second word of a key, from that of a row: the tag and, but for an application, the third component. -/
def nrm1 (w : W) : W := if (w &&& 1099511627775) >>> (32 : Nat) = 4 then 17179869184 else w &&& 1099511627775

/-- The key of a node in memory. -/
def keyOf (m : W → W) (n : Nat) : W × W := (m (nid n <<< (4 : Nat)), nrm1 (m (w1A (nid n))))

/-- The address of a slot. -/
def slA (j : Nat) : W := 106300440576 + nw j <<< (2 : Nat)

theorem slA_nat {j : Nat} (h : j < 2 ^ 29) : (slA j).toNat = 106300440576 + 4 * j := by
  have e : (106300440576 : W).toNat = 106300440576 := rfl
  unfold slA; rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq, e]; omega

/-- **The table in memory.** -/
structure NdT (C : Ctx) (m : W → W) (sl : Nat → W) (cnt hn : Nat) : Prop where
  tab : NdH sl (keyOf m) cnt hn
  rd : ∀ j, j < 2 ^ 29 → ld32 C m (slA j) = some (sl j)
  hn28 : hn ≤ 2 ^ 28
  hnc : m 68719478024 = nw hn

/-- What is known of the arguments: the two words of the key and its tag. -/
structure KeyA (tag k0 k1 : W) : Prop where
  tg : tag.toNat < 256
  lt : k1.toNat < 2 ^ 40
  hi : k1 >>> (32 : Nat) = tag
  ap : tag = 4 → k1 = 17179869184

theorem and40 (w : W) : (w &&& 1099511627775).toNat = w.toNat % 2 ^ 40 := by
  rw [BitVec.toNat_and, show (1099511627775 : W).toNat = 2 ^ 40 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem tag40 (w : W) : ((w &&& 1099511627775) >>> (32 : Nat)).toNat = w.toNat / 2 ^ 32 % 256 := by
  rw [BitVec.toNat_ushiftRight, and40, Nat.shiftRight_eq_div_pow]; omega

/-- The two tests of the probe: an application by its tag, any other node by the word. -/
theorem key_eq {tag k0 k1 : W} (h : KeyA tag k0 k1) {m : W → W} {n : Nat} (h0 : m (nid n <<< (4 : Nat)) = k0) :
    keyOf m n = (k0, k1) ↔ if tag = 4 then (m (w1A (nid n))).toNat / 2 ^ 32 % 256 = 4 else m (w1A (nid n)) &&& 1099511627775 = k1 := by
  generalize hw : m (w1A (nid n)) = w
  have e : keyOf m n = (k0, k1) ↔ nrm1 w = k1 := by
    unfold keyOf; rw [h0, hw]; exact ⟨fun x => (Prod.mk.inj x).2, fun x => by rw [x]⟩
  rw [e]
  have t := tag40 w
  have a : (w &&& 1099511627775) >>> (32 : Nat) = 4 ↔ w.toNat / 2 ^ 32 % 256 = 4 := by
    rw [← t]; exact ⟨fun x => by rw [x]; rfl, fun x => BitVec.eq_of_toNat_eq x⟩
  unfold nrm1
  by_cases c : tag = 4
  · rw [ite_eq_left c, ← a, h.ap c]
    by_cases d : (w &&& 1099511627775) >>> (32 : Nat) = 4
    · simp only [d, ite_true]
    · rw [ite_eq_right d]
      exact ⟨fun x => absurd (by rw [x]; decide) d, fun x => absurd x d⟩
  · rw [ite_eq_right c]
    by_cases d : (w &&& 1099511627775) >>> (32 : Nat) = 4
    · rw [ite_eq_left d]
      constructor
      · intro x; exact absurd (h.hi.symm.trans (by rw [← x]; decide)) c
      · intro x; rw [x, h.hi] at d; exact absurd d c
    · rw [ite_eq_right d]

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} {sl : Nat → W} {cnt hn : Nat}

theorem enc_lo {n : Nat} (h : n < 2 ^ 27) (k : W × W) : (enc n k &&& 134217727) ||| 2147483648 = nid n := by
  refine BitVec.eq_of_toNat_eq ?_
  rw [nid_nat h, BitVec.toNat_or, BitVec.toNat_and, enc_nat h, show (134217727 : W).toNat = 2 ^ 27 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, show (2147483648 : W).toNat = 2 ^ 31 * 1 from rfl,
    Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  omega

theorem enc_hi {n : Nat} (h : n < 2 ^ 27) (k : W × W) : enc n k >>> (27 : Nat) = htg k := by
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_ushiftRight, enc_nat h, Nat.shiftRight_eq_div_pow]; omega

/-- The home slot, as the program computes it. -/
theorem hom_slot (k : W × W) (h : hn ≤ 2 ^ 28) : 106300440576 + (hsh k >>> (32 : Nat) * nw hn) >>> (32 : Nat) <<< (2 : Nat) = slA (hom k hn) := by
  have a : (hsh k >>> (32 : Nat)).toNat < 2 ^ 32 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := (hsh k).isLt; omega
  have b : (hsh k >>> (32 : Nat)).toNat * hn < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt a) h) (by decide)
  unfold slA hom
  congr 2
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, nw_toNat (n := hn) (by omega), Nat.mod_eq_of_lt b, Nat.shiftRight_eq_div_pow, nw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  omega

/-- Where the end of the sixteen slots is, while the probe is in them. -/
def endA (k : W × W) (i : Nat) : W := if kch k = 0 then 0 else if i < 16 then slA (loc k + 16) else 0

/-- **The probe loop.** -/
theorem find_wp (hA : DomAll C) (hT : NdT C s.mem sl cnt hn) (h1 : 0 < cnt) {tag k0 k1 : W} (hK : KeyA tag k0 k1) (hk : kch (k0, k1) < 2 ^ 31 + cnt) {R : List W} {Q : SR → St σ → Prop}
    (hret : ∀ n s', 0 < n → n < cnt → keyOf s.mem n = (k0, k1) → Still s s' → Q (SR.retv (nid n)) s')
    (hmiss : ∀ i e s', (∀ i', i' < i → sl (path (k0, k1) hn i') ≠ 0) → sl (path (k0, k1) hn i) = 0 → (∀ n, 0 < n → n < cnt → keyOf s.mem n ≠ (k0, k1)) → Still s s' →
      Q (SR.norm (e :: hsh (k0, k1) >>> (32 : Nat) :: htg (k0, k1) :: slA (path (k0, k1) hn i) :: k1 :: k0 :: tag :: R)) s') :
    wp (PM.while (fun _ _ => some 1)
      (fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 3 0)) fun v =>
        PM.popS List.tail
          ((if v = 0 then PM.pure (SR.brk (v :: x)) else PM.pure (SR.norm (v :: x))).seqS fun x =>
            (if x.getD 0 0 >>> (27 : Nat) = x.getD 3 0 then
                PM.ev (fun s => ld64 C s.mem ((x.getD 0 0 &&& 134217727 ||| 2147483648) <<< (4 : Nat))) fun v =>
                  if v = x.getD 6 0 then
                    if x.getD 7 0 = 4 then
                      PM.ev (fun s => ld8 C s.mem ((x.getD 0 0 &&& 134217727 ||| 2147483648) <<< (4 : Nat) + 12)) fun v =>
                        if v = 4 then PM.pure (SR.retv (x.getD 0 0 &&& 134217727 ||| 2147483648)) else PM.pure (SR.norm x)
                    else
                      PM.ev (fun s => ld64 C s.mem ((x.getD 0 0 &&& 134217727 ||| 2147483648) <<< (4 : Nat) + 8)) fun v =>
                        if v &&& 1099511627775 = x.getD 5 0 then PM.pure (SR.retv (x.getD 0 0 &&& 134217727 ||| 2147483648)) else PM.pure (SR.norm x)
                  else PM.pure (SR.norm x)
              else PM.pure (SR.norm x)).seqS fun x =>
              if (x.set 4 (x.getD 4 0 + 4)).getD 4 0 = x.getD 1 0 then
                PM.ev (fun s => ld64 C s.mem 68719478024) fun v =>
                  PM.pure (SR.norm (((x.set 4 (x.getD 4 0 + 4)).set 4 (106300440576 + (x.getD 2 0 * v) >>> (32 : Nat) <<< (2 : Nat))).set 1 0))
              else PM.pure (SR.norm (x.set 4 (x.getD 4 0 + 4)))))
      (endA (k0, k1) 0 :: hsh (k0, k1) >>> (32 : Nat) :: htg (k0, k1) :: slA (path (k0, k1) hn 0) :: k1 :: k0 :: tag :: R)) Q X s := by
  have hc := hT.tab.cap
  have h28 := hT.hn28
  refine wp_while (fun vs s' => Still s s' ∧ ∃ i, (∀ i', i' < i → sl (path (k0, k1) hn i') ≠ 0) ∧ (∀ i', i' < i → ∀ n, 0 < n → n < cnt → sl (path (k0, k1) hn i') = enc n (keyOf s.mem n) → keyOf s.mem n ≠ (k0, k1)) ∧
    vs = endA (k0, k1) i :: hsh (k0, k1) >>> (32 : Nat) :: htg (k0, k1) :: slA (path (k0, k1) hn i) :: k1 :: k0 :: tag :: R) ?_
    ⟨⟨rfl, rfl⟩, 0, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _), rfl⟩
  rintro vs s1 ⟨⟨m1, f1⟩, i, h2, h3, rfl⟩
  refine ⟨1, rfl, fun h => absurd h (by decide), fun _ => ?_⟩
  have hb := hT.tab.bound h1 hk h2
  have hj : path (k0, k1) hn i < 2 ^ 29 := by omega
  try nrm
  refine wp_ev (a := sl (path (k0, k1) hn i)) (by show ld32 C s1.mem _ = _; rw [m1]; exact hT.rd _ hj) (wp_popS (wp_seqS (wp_ite (fun e => ?_) fun e => ?_)))
  · refine wp_pure ?_
    exact hmiss i _ _ h2 e (hT.tab.miss e h3) ⟨m1, f1⟩
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  obtain ⟨n, n0, n1, hn'⟩ := (hT.tab.val (path (k0, k1) hn i)).resolve_left e
  have n27 : n < 2 ^ 27 := by omega
  rw [hn', enc_lo n27, enc_hi n27]
  have hid := nid_nat n27
  obtain ⟨d1, d0⟩ := dom_w1 (C := C) hA (N := nid n) (by omega) (by omega)
  obtain ⟨r12, -, -, -, r8⟩ := row_rd (C := C) s1.mem (N := nid n) (by omega) d1
  -- on to the next slot
  refine wp_seqI (fun vs s' => vs = enc n (keyOf s.mem n) :: endA (k0, k1) i :: hsh (k0, k1) >>> (32 : Nat) :: htg (k0, k1) :: slA (path (k0, k1) hn i) :: k1 :: k0 :: tag :: R ∧ Still s s' ∧ keyOf s.mem n ≠ (k0, k1)) ?_ ?_
  · refine wp_ite (fun g1 => ?_) fun g1 => wp_pure ⟨rfl, ⟨m1, f1⟩, fun x => g1 (by rw [x])⟩
    refine wp_ev (a := s.mem (nid n <<< (4 : Nat))) (by show ld64 C s1.mem _ = _; rw [m1]; exact ld64_dom d0) (wp_ite (fun g2 => ?_) fun g2 => wp_pure ⟨rfl, ⟨m1, f1⟩, fun x => g2 (Prod.mk.inj x).1⟩)
    have ke := key_eq hK (m := s.mem) (n := n) g2
    refine wp_ite (fun g3 => ?_) fun g3 => ?_
    · rw [ite_eq_left g3] at ke
      refine wp_ev r12 (wp_ite (fun g4 => wp_pure (hret n _ n0 n1 (ke.2 ?_) ⟨m1, f1⟩)) fun g4 => wp_pure ⟨rfl, ⟨m1, f1⟩, fun x => g4 ?_⟩)
      · have g4 := congrArg BitVec.toNat g4
        rw [BitVec.toNat_ofNat, m1, show (4 : W).toNat = 4 from rfl] at g4; omega
      · rw [m1, ke.1 x]; rfl
    · rw [ite_eq_right g3] at ke
      refine wp_ev r8 (wp_ite (fun g4 => wp_pure (hret n _ n0 n1 (ke.2 ?_) ⟨m1, f1⟩)) fun g4 => wp_pure ⟨rfl, ⟨m1, f1⟩, fun x => g4 ?_⟩)
      · rw [m1] at g4; exact g4
      · rw [m1]; exact ke.1 x
  rintro vs s2 ⟨rfl, ⟨m2, f2⟩, hne⟩
  nrm
  have h2' : ∀ i', i' < i + 1 → sl (path (k0, k1) hn i') ≠ 0 := fun i' x => by
    by_cases y : i' = i
    · rw [y]; exact e
    · exact h2 i' (by omega)
  have h3' : ∀ i', i' < i + 1 → ∀ n, 0 < n → n < cnt → sl (path (k0, k1) hn i') = enc n (keyOf s.mem n) → keyOf s.mem n ≠ (k0, k1) := fun i' x n' a b c => by
    by_cases y : i' = i
    · subst y
      rw [hn'] at c
      rw [← (enc_inj n27 (by omega) c).1]; exact hne
    · exact h3 i' (by omega) n' a b c
  have h4 : slA (path (k0, k1) hn i) + 4 = slA (path (k0, k1) hn i + 1) := by
    refine BitVec.eq_of_toNat_eq ?_
    have hj' : path (k0, k1) hn i + 1 < 2 ^ 29 := by omega
    rw [BitVec.toNat_add, slA_nat hj, slA_nat hj', show (4 : W).toNat = 4 from rfl]; omega
  have s0 : ∀ j, j < 2 ^ 29 → slA j ≠ 0 := fun j hj x => by have := slA_nat hj; rw [x, show (0 : W).toNat = 0 from rfl] at this; omega
  have hl : loc (k0, k1) + 16 < 2 ^ 29 := by unfold loc; omega
  rw [h4]
  have hb' := hT.tab.bound h1 hk h2'
  refine wp_ite (fun g => ?_) fun g => ?_
  · -- the sixteen slots are over
    refine wp_ev (a := nw hn) (by show ld64 C s2.mem _ = _; rw [m2, ← hT.hnc]; exact ld64_dom (hA _ (by decide) (by decide) (by decide))) (wp_pure ⟨⟨m2, f2⟩, i + 1, h2', h3', ?_⟩)
    unfold endA at g
    by_cases c : kch (k0, k1) = 0
    · rw [ite_eq_left c] at g
      refine absurd g (s0 _ ?_)
      unfold path at hb' ⊢; rw [ite_eq_left c] at hb' ⊢; omega
    · rw [ite_eq_right c] at g
      by_cases c2 : i < 16
      · rw [ite_eq_left c2] at g
        have p : path (k0, k1) hn i = loc (k0, k1) + i := by unfold path; rw [ite_eq_right c, ite_eq_left c2]
        have : i = 15 := by
          rw [p] at g
          have a := congrArg BitVec.toNat g
          rw [slA_nat (by omega), slA_nat hl] at a; omega
        subst this
        rw [hom_slot (k0, k1) h28]
        have a1 : path (k0, k1) hn (15 + 1) = hom (k0, k1) hn := by unfold path; rw [ite_eq_right c, ite_eq_right (by omega)]; omega
        have a2 : endA (k0, k1) (15 + 1) = 0 := by unfold endA; rw [ite_eq_right c, ite_eq_right (by omega)]
        rw [a1, a2]
        simp only [List.set, List.tail, List.tail_cons]
      · rw [ite_eq_right c2] at g
        refine absurd g (s0 _ ?_)
        have : path (k0, k1) hn (i + 1) = path (k0, k1) hn i + 1 := by unfold path; rw [ite_eq_right c, ite_eq_right c, ite_eq_right c2, ite_eq_right (by omega)]; omega
        omega
  · refine wp_pure ⟨⟨m2, f2⟩, i + 1, h2', h3', ?_⟩
    have q : path (k0, k1) hn (i + 1) = path (k0, k1) hn i + 1 ∧ endA (k0, k1) (i + 1) = endA (k0, k1) i := by
      unfold path endA at *
      by_cases c : kch (k0, k1) = 0
      · simp only [ite_eq_left c]; exact ⟨by omega, trivial⟩
      · simp only [ite_eq_right c] at g ⊢
        by_cases c2 : i < 16
        · simp only [ite_eq_left c2] at g ⊢
          by_cases c3 : i = 15
          · subst c3; exact absurd rfl g
          · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; exact ⟨by omega, rfl⟩
        · simp only [ite_eq_right c2] at g ⊢
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact ⟨by omega, rfl⟩
    rw [q.1, q.2]
    simp only [List.set, List.tail, List.tail_cons]
end
end ConPanqueque.Lift.Nd
#print axioms ConPanqueque.Lift.Nd.find_wp
