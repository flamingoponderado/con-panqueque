import ConPanqueque.Lift.Checker.NdFind

/-!
# `nd_room`, the node table grown and filled again

`NdS`: the table in memory with its size, its limit and the count of nodes.  **`nd_room_wp`**: from a table at its limit to one that has room, over the same nodes; only the table's
area and the two cells of its size are written.
-/

namespace ConPanqueque.Lift.Nd
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Front ConPanqueque.Lift.Lvl

variable {σ : Type}

theorem NdH.congr {sl : Nat → W} {key key' : Nat → W × W} {cnt hn : Nat} (h : NdH sl key cnt hn) (e : ∀ n, n < cnt → key' n = key n) : NdH sl key' cnt hn :=
  ⟨fun j => (h.val j).imp id fun ⟨n, a, b, c⟩ => ⟨n, a, b, by rw [e n b]; exact c⟩, h.inj, fun n a b => by rw [e n b]; exact h.all n a b, h.top, h.cap, h.hn0, h.hle, fun n n' a b c d q => h.uq n n' a b c d (by rw [← e n b, ← e n' d]; exact q)⟩

/-- The number of nodes at which the table grows. -/
def limF (hn : Nat) : Nat := if hn = 2 ^ 28 then 117440512 else min (hn - hn / 8) 117440512

/-- **The table with its cells.** -/
structure NdS (C : Ctx) (m : W → W) (sl : Nat → W) (cnt hn : Nat) : Prop extends NdT C m sl cnt hn where
  ch : ∀ n, 0 < n → n < cnt → kch (keyOf m n) = 0 ∨ (2 ^ 31 ≤ kch (keyOf m n) ∧ kch (keyOf m n) < 2 ^ 31 + 16 * n ∧ kch (keyOf m n) % 16 = 0)
  pos : 0 < cnt
  h20 : 2 ^ 20 ≤ hn
  lim : m 68719478144 = nw (2 ^ 31 + 16 * limF hn)
  le : cnt ≤ limF hn
  nd : m 68719476744 = nw (2 ^ 31 + 16 * cnt)

/-- The id right behind the newer child. -/
theorem adj_id {k : W × W} {n : Nat} {M : W} (h : Adj k n) (hM : M.toNat = kch k) (hn : n < 2 ^ 27) : M + 16 = nid n := by
  have := h.2
  exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, nid_nat hn, hM, show (16 : W).toNat = 16 from rfl]; omega)

/-- **The look behind the newer child**, before the probe: the node that is there if it is the application with the key, and otherwise no node right behind the newer child has it. -/
theorem adj_wp {C : Ctx} (hA : DomAll C) {X : MlS → W → St σ → Prop} {s : St σ} {sl : Nat → W} {cnt hn : Nat} (hT : NdS C s.mem sl cnt hn) {tag k0 k1 : W} (hK : KeyA tag k0 k1) {M : W} (hM : M.toNat = kch (k0, k1))
    (lo : 2 ^ 31 ≤ kch (k0, k1)) (hi : kch (k0, k1) < 2 ^ 31 + 16 * cnt) (al : kch (k0, k1) % 16 = 0) {vs : List W} {Q : SR → St σ → Prop}
    (hret : ∀ n, 0 < n → n < cnt → keyOf s.mem n = (k0, k1) → Q (SR.retv (nid n)) s) (hno : (∀ n, 0 < n → n < cnt → Adj (k0, k1) n → keyOf s.mem n ≠ (k0, k1)) → Q (SR.norm vs) s) :
    wp (if tag = 4 then PM.ev (fun s => ld64 C s.mem 68719476744) fun v =>
        if M + 16 < v then PM.ev (fun s => ld64 C s.mem (M + 16)) fun v =>
            if v = k0 then PM.ev (fun s => ld8 C s.mem (M + 16 + 12)) fun v => if v = 4 then PM.pure (SR.retv (M + 16)) else PM.pure (SR.norm vs)
            else PM.pure (SR.norm vs)
        else PM.pure (SR.norm vs)
      else PM.pure (SR.norm vs)) Q X s := by
  have hc := hT.tab.cap
  have e16 : (16 : W).toNat = 16 := rfl
  have m16 : (M + 16).toNat = kch (k0, k1) + 16 := by rw [BitVec.toNat_add, hM, e16]; omega
  refine wp_ite (fun c => ?_) fun c => wp_pure (hno fun n _ _ q => absurd (hK.hi.symm.trans q.1) c)
  refine wp_ev (a := nw (2 ^ 31 + 16 * cnt)) (by show ld64 C s.mem _ = _; rw [← hT.nd]; exact ld64_dom (hA _ (by decide) (by decide) (by decide))) (wp_ite (fun g => ?_) fun g => wp_pure (hno fun n _ n1 q => absurd ?_ g))
  · rw [BitVec.lt_def, m16, nw_toNat (by omega)] at g
    obtain ⟨n, hn⟩ : ∃ n, kch (k0, k1) + 16 = 2 ^ 31 + 16 * n := ⟨(kch (k0, k1) + 16 - 2 ^ 31) / 16, by omega⟩
    have n27 : n < 2 ^ 27 := by omega
    have hid := nid_nat n27
    have ha : Adj (k0, k1) n := ⟨hK.hi.trans c, hn⟩
    rw [adj_id ha hM n27]
    have no : keyOf s.mem n ≠ (k0, k1) → Q (SR.norm vs) s := fun ne => hno fun n' _ _ q => by
      have := q.2; obtain rfl : n' = n := by omega
      exact ne
    obtain ⟨d1, d0⟩ := dom_w1 (C := C) hA (N := nid n) (by omega) (by omega) (by omega)
    have r12 := (row_rd (C := C) s.mem (N := nid n) (by omega) (by omega) d1).1
    refine wp_ev (a := s.mem (nid n)) (by exact ld64_dom d0) (wp_ite (fun g2 => ?_) fun g2 => wp_pure (no fun x => g2 (Prod.mk.inj x).1))
    have ke := key_eq hK (m := s.mem) (n := n) g2
    rw [ite_eq_left c] at ke
    refine wp_ev r12 (wp_ite (fun g4 => wp_pure (hret n (by omega) (by omega) (ke.2 ?_))) fun g4 => wp_pure (no fun x => g4 ?_))
    · have g4 := congrArg BitVec.toNat g4
      rw [BitVec.toNat_ofNat, show (4 : W).toNat = 4 from rfl] at g4; omega
    · rw [ke.1 x]; rfl
  · have := q.2
    rw [BitVec.lt_def, m16, nw_toNat (by omega)]; omega

/-- The area of the table. -/
def InT (a : W) : Prop := 106300440576 ≤ a.toNat ∧ a.toNat < 106300440576 + 2 ^ 31

theorem keyOf_congr {m m' : W → W} (h : ∀ a : W, a.toNat < 2 ^ 36 → m' a = m a) {n : Nat} (hn : n < 2 ^ 27) : keyOf m' n = keyOf m n := by
  have e := nid_nat hn
  have b := w1A_toNat (N := nid n) (by omega)
  unfold keyOf; rw [h _ (by omega), h _ (by omega)]

theorem nrm1_lt (w : W) : (nrm1 w).toNat < 2 ^ 40 := by
  unfold nrm1; split
  · decide
  · rw [and40]; omega

/-- The tag of a stored key is that of its row. -/
theorem nrm1_tag (w : W) : nrm1 w >>> (32 : Nat) = (w &&& 1099511627775) >>> (32 : Nat) := by
  unfold nrm1; split
  · rename_i h; rw [h]; decide
  · rfl

theorem sl_mod (j : Nat) (h : j < 2 ^ 29) : (slA j).toNat % 4 = 0 := by rw [slA_nat h]; omega

/-- The area is in the domain, word for word. -/
theorem dom_sl {C : Ctx} (hA : DomAll C) {j : Nat} (h : j < 2 ^ 29) : C.dom (align8 (slA j)) = true ∧ InT (align8 (slA j)) := by
  have a := align8_toNat (slA j); have b := slA_nat h
  exact ⟨hA _ (by omega) (by omega) (by omega), by unfold InT; omega⟩

/-- Two slots are two addresses. -/
theorem slA_inj {i j : Nat} (hi : i < 2 ^ 29) (hj : j < 2 ^ 29) (h : slA i = slA j) : i = j := by
  have := congrArg BitVec.toNat h; rw [slA_nat hi, slA_nat hj] at this; omega

/-- A slot in a zero word. -/
theorem rd_zero {C : Ctx} (hA : DomAll C) {m : W → W} {j : Nat} (h : j < 2 ^ 29) (hz : m (align8 (slA j)) = 0) : ld32 C m (slA j) = some 0 := by
  rw [ld32_eq C m (sl_mod j h), ite_eq_left (dom_sl hA h).1, hz]; split <;> rfl

/-- **Zeros from the start of the table up to `L` slots.** -/
theorem zero_wp {C : Ctx} (hA : DomAll C) {X : MlS → W → St σ → Prop} {s : St σ} {L : Nat} (hL1 : L + 1 < 2 ^ 29) {R : List W} {Q : SR → St σ → Prop}
    (hQ : ∀ p s', s'.ffi = s.ffi → (∀ j, j < L → s'.mem (align8 (slA j)) = 0) → (∀ a, s'.mem a = s.mem a ∨ (s'.mem a = 0 ∧ InT a)) → Q (SR.norm (slA L :: p :: R)) s') :
    wp (PM.while (fun x1 _ => some (if x1.getD 1 0 < x1.getD 0 0 then 1 else 0))
      (fun x => PM.upd (fun x_1 => st64 C x_1 (x.getD 1 0) 0) (PM.pure (SR.norm (x.set 1 (x.getD 1 0 + 8))))) (slA L :: 106300440576 :: R)) Q X s := by
  have hL : L < 2 ^ 29 := by omega
  refine wp_while (fun vs s' => ∃ i, 2 * i ≤ L + 1 ∧ vs = slA L :: slA (2 * i) :: R ∧ s'.ffi = s.ffi ∧ (∀ j, j < 2 * i → s'.mem (align8 (slA j)) = 0) ∧
    (∀ a, s'.mem a = s.mem a ∨ (s'.mem a = 0 ∧ InT a))) ?_ ⟨0, by omega, rfl, rfl, fun j h => absurd h (Nat.not_lt_zero _), fun _ => .inl rfl⟩
  rintro vs s1 ⟨i, hi, rfl, f1, z1, o1⟩
  have a1 := slA_nat (j := 2 * i) (by omega); have a2 := slA_nat hL
  refine ⟨_, rfl, fun h => ?_, fun h => ?_⟩
  · have : ¬ slA (2 * i) < slA L := fun c => by
      simp only [List.getD_cons_zero, List.getD_cons_succ, c, ite_true] at h; exact absurd h (by decide)
    rw [BitVec.lt_def, a1, a2] at this
    exact hQ _ _ f1 (fun j hj => z1 j (by omega)) o1
  · have : slA (2 * i) < slA L := Decidable.byContradiction fun c => by
      simp only [List.getD_cons_zero, List.getD_cons_succ, c, ite_false] at h; exact absurd rfl h
    rw [BitVec.lt_def, a1, a2] at this
    have al : align8 (slA (2 * i)) = slA (2 * i) := align8_lo (by omega)
    obtain ⟨d, t⟩ := dom_sl hA (j := 2 * i) (by omega)
    rw [al] at d t
    refine wp_upd (m := upd1 s1.mem (slA (2 * i)) 0) (by show st64 C s1.mem (slA (2 * i)) 0 = _; rw [st64_upd1, ite_eq_left d]) (wp_pure ⟨i + 1, by omega, ?_, f1, fun j hj => ?_, fun a => ?_⟩)
    · have b := slA_nat (j := 2 * (i + 1)) (by omega)
      have : slA (2 * i) + 8 = slA (2 * (i + 1)) := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, a1, b, show (8 : W).toNat = 8 from rfl]; omega)
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_succ, List.set_cons_zero, this]
    · show upd1 s1.mem (slA (2 * i)) 0 _ = 0
      by_cases c : align8 (slA j) = slA (2 * i)
      · rw [c, upd1_self]
      · rw [upd1_ne _ _ c]
        have b := slA_nat (j := j) (by omega)
        refine z1 j (Decidable.byContradiction fun h' => c (BitVec.eq_of_toNat_eq ?_))
        rw [align8_toNat, a1, b]; omega
    · show upd1 s1.mem (slA (2 * i)) 0 a = _ ∨ upd1 s1.mem (slA (2 * i)) 0 a = 0 ∧ _
      by_cases c : a = slA (2 * i)
      · subst c; exact .inr ⟨upd1_self _ _ _, t⟩
      · rw [upd1_ne _ _ c]; exact o1 a

/-- The next slot. -/
theorem slA_next {j : Nat} (h : j + 1 < 2 ^ 29) : slA j + 4 = slA (j + 1) :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, slA_nat (by omega), slA_nat h, show (4 : W).toNat = 4 from rfl]; omega)

/-- **Up to the first empty slot.** -/
theorem skip_wp {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} {sl : Nat → W} {key : Nat → W × W} {cnt hn : Nat} (hH : NdH sl key cnt hn) (h1 : 0 < cnt) (h28 : hn ≤ 2 ^ 28)
    (rd : ∀ j, j < 2 ^ 29 → ld32 C s.mem (slA j) = some (sl j)) {k : W × W} (hk : kch k < 2 ^ 31 + 16 * cnt) {i : Nat} (hi : ∀ i', i' < i → sl (path k hn i') ≠ 0)
    (hs : (∀ j, i ≤ j → path k hn (j + 1) = path k hn j + 1) ∨ sl (path k hn i) = 0) {t : W} {R : List W} {Q : SR → St σ → Prop}
    (hQ : ∀ j s', (∀ i', i' < j → sl (path k hn i') ≠ 0) → sl (path k hn j) = 0 → Still s s' → Q (SR.norm (t :: slA (path k hn j) :: R)) s') :
    wp (PM.while (fun x1 x2 => ld32 C x2.mem (x1.getD 1 0)) (fun x => PM.pure (SR.norm (x.set 1 (x.getD 1 0 + 4)))) (t :: slA (path k hn i) :: R)) Q X s := by
  have hc := hH.cap
  refine wp_while (fun vs s' => Still s s' ∧ ∃ j, i ≤ j ∧ (∀ i', i' < j → sl (path k hn i') ≠ 0) ∧ vs = t :: slA (path k hn j) :: R) ?_ ⟨⟨rfl, rfl⟩, i, Nat.le_refl _, hi, rfl⟩
  rintro vs s1 ⟨⟨m1, f1⟩, j, hj, h2, rfl⟩
  have hb := hH.bound h1 hk h2
  refine ⟨sl (path k hn j), by show ld32 C s1.mem _ = _; rw [m1]; exact rd _ (by omega), fun h => hQ j _ h2 h ⟨m1, f1⟩, fun h => ?_⟩
  have h2' : ∀ i', i' < j + 1 → sl (path k hn i') ≠ 0 := fun i' x => by
    by_cases y : i' = j
    · rw [y]; exact h
    · exact h2 i' (by omega)
  have hn' : path k hn (j + 1) = path k hn j + 1 := by
    rcases hs with a | a
    · exact a j hj
    · refine absurd a (h2' i (by omega))
  refine wp_pure ⟨⟨m1, f1⟩, j + 1, by omega, h2', ?_⟩
  have hb' := hH.bound h1 hk h2'
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_succ, List.set_cons_zero]
  rw [slA_next (by omega), hn']

/-- **The sixteen slots at the newest child**: the first empty one is put at place 5; if there is none the list stays. -/
theorem eight_wp {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} {sl : Nat → W} (rd : ∀ j, j < 2 ^ 29 → ld32 C s.mem (slA j) = some (sl j)) {l : Nat} (hl : l + 16 < 2 ^ 29) {a b c d : W}
    {R : List W} {Q : SR → St σ → Prop}
    (h1 : ∀ i p s', i < 16 → (∀ i', i' < i → sl (l + i') ≠ 0) → sl (l + i) = 0 → Still s s' → Q (SR.norm (slA (l + 16) :: p :: a :: b :: c :: slA (l + i) :: R)) s')
    (h2 : ∀ p s', (∀ i', i' < 16 → sl (l + i') ≠ 0) → Still s s' → Q (SR.norm (slA (l + 16) :: p :: a :: b :: c :: d :: R)) s') :
    wp (PM.while (fun x1 _ => some (if x1.getD 1 0 < x1.getD 0 0 then 1 else 0))
      (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 1 0)) fun v =>
        (if v = 0 then PM.pure (SR.brk (x.set 5 (x.getD 1 0))) else PM.pure (SR.norm x)).seqS fun x => PM.pure (SR.norm (x.set 1 (x.getD 1 0 + 4))))
      (slA (l + 16) :: slA l :: a :: b :: c :: d :: R)) Q X s := by
  refine wp_while (fun vs s' => Still s s' ∧ ∃ i, i ≤ 16 ∧ (∀ i', i' < i → sl (l + i') ≠ 0) ∧ vs = slA (l + 16) :: slA (l + i) :: a :: b :: c :: d :: R) ?_
    ⟨⟨rfl, rfl⟩, 0, by omega, fun _ h => absurd h (Nat.not_lt_zero _), rfl⟩
  rintro vs s1 ⟨⟨m1, f1⟩, i, hi, h3, rfl⟩
  have a1 := slA_nat (j := l + i) (by omega); have a2 := slA_nat hl
  refine ⟨_, rfl, fun h => ?_, fun h => ?_⟩
  · have : ¬ slA (l + i) < slA (l + 16) := fun c => by
      simp only [List.getD_cons_zero, List.getD_cons_succ, c, ite_true] at h; exact absurd h (by decide)
    rw [BitVec.lt_def, a1, a2] at this
    exact h2 _ _ (fun i' h' => h3 i' (by omega)) ⟨m1, f1⟩
  · have : slA (l + i) < slA (l + 16) := Decidable.byContradiction fun c => by
      simp only [List.getD_cons_zero, List.getD_cons_succ, c, ite_false] at h; exact absurd rfl h
    rw [BitVec.lt_def, a1, a2] at this
    refine wp_ev (a := sl (l + i)) (by show ld32 C s1.mem _ = _; rw [m1]; exact rd _ (by omega)) (wp_seqS (wp_ite (fun e => wp_pure ?_) fun e => wp_pure ?_))
    · exact h1 i _ _ (by omega) h3 e ⟨m1, f1⟩
    · show wp _ _ _ _
      refine wp_pure ⟨⟨m1, f1⟩, i + 1, by omega, fun i' x => ?_, ?_⟩
      · by_cases y : i' = i
        · rw [y]; exact e
        · exact h3 i' (by omega)
      · simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_succ, List.set_cons_zero]
        rw [slA_next (by omega)]; rfl

/-- Storing in a slot. -/
theorem slot_st {C : Ctx} (hA : DomAll C) {m : W → W} {sl : Nat → W} (rd : ∀ j, j < 2 ^ 29 → ld32 C m (slA j) = some (sl j)) {j : Nat} (hj : j < 2 ^ 29) {w : W} (hw : w.toNat < 2 ^ 32) :
    ∃ m', st32 C m (slA j) w = some m' ∧ (∀ i, i < 2 ^ 29 → ld32 C m' (slA i) = some (if i = j then w else sl i)) ∧ ∀ a, ¬ InT a → m' a = m a := by
  obtain ⟨d, t⟩ := dom_sl hA hj
  obtain ⟨m', e1, e2, e3, e4⟩ := st32_frame (C := C) (m := m) w (sl_mod j hj) d
  refine ⟨m', e1, fun i hi => ?_, fun a ha => e4 a fun h => ha (by rw [h]; exact t)⟩
  by_cases c : i = j
  · subst c
    rw [e2, ite_eq_left rfl]
    refine congrArg some (BitVec.eq_of_toNat_eq ?_)
    unfold lo32; rw [BitVec.toNat_ofNat]; omega
  · rw [ite_eq_right c, e3 _ (sl_mod i hi) fun h => c (slA_inj hi hj h)]; exact rd i hi

/-- What a stored node looks like in the program. -/
theorem enc_eq (x : Nat) (k : W × W) : nid x + htg k = enc x k := rfl

theorem enc_lt {x : Nat} (hx : x < 2 ^ 27) (k : W × W) : (enc x k).toNat < 2 ^ 32 := by
  have := enc_nat hx k; have := htg_lt k; omega

theorem loc_slot {k : W × W} {w : W} (hw : w.toNat = kch k) (h0 : 2 ^ 31 ≤ kch k) (h1 : kch k < 4026531840) (h2 : kch k % 16 = 0) :
    106300440576 + (w - 2147483648) >>> (1 : Nat) = slA (loc k) := by
  have a : (w - 2147483648).toNat = kch k - 2 ^ 31 := by
    rw [BitVec.toNat_sub, hw, show (2147483648 : W).toNat = 2 ^ 31 from rfl]; omega
  unfold slA loc
  refine congrArg (fun y : W => 106300440576 + y) (BitVec.eq_of_toNat_eq ?_)
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, a, nw_toNat (by omega)]; omega

theorem slA_end {l : Nat} (h : l + 16 < 2 ^ 29) : slA l + 64 = slA (l + 16) :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, slA_nat (by omega), slA_nat h, show (64 : W).toNat = 64 from rfl]; omega)

theorem path_kid {k : W × W} {hn : Nat} (h : kch k ≠ 0) {i : Nat} (hi : i < 16) : path k hn i = loc k + i := by unfold path; rw [ite_eq_right h, ite_eq_left hi]
theorem path_late {k : W × W} {hn : Nat} (h : kch k ≠ 0) {i : Nat} (hi : 16 ≤ i) : path k hn i = hom k hn + (i - 16) := by unfold path; rw [ite_eq_right h, ite_eq_right (by omega)]
theorem path_leaf {k : W × W} {hn : Nat} (h : kch k = 0) (i : Nat) : path k hn i = hom k hn + i := by unfold path; rw [ite_eq_left h]

theorem limF_le {hn : Nat} (h28 : hn ≤ 2 ^ 28) : limF hn ≤ hn := by
  unfold limF; by_cases c : hn = 2 ^ 28
  · rw [ite_eq_left c, c]; decide
  · rw [ite_eq_right c]; omega

theorem limF_grow {hn cnt : Nat} (h20 : 2 ^ 20 ≤ hn) (h28 : hn ≤ 2 ^ 28) (hc : cnt ≤ limF hn) (h27 : cnt < 117440512) (hl : limF hn ≤ cnt) :
    cnt < limF (min (hn + hn / 2) (2 ^ 28)) ∧ hn ≤ min (hn + hn / 2) (2 ^ 28) := by
  unfold limF at *
  by_cases a : hn = 2 ^ 28
  · rw [ite_eq_left a] at hl; omega
  · rw [ite_eq_right a] at hl hc
    refine ⟨?_, by omega⟩
    by_cases b : min (hn + hn / 2) (2 ^ 28) = 2 ^ 28
    · rw [ite_eq_left b]; omega
    · rw [ite_eq_right b]; omega
end ConPanqueque.Lift.Nd
#print axioms ConPanqueque.Lift.Nd.zero_wp
#print axioms ConPanqueque.Lift.Nd.skip_wp
#print axioms ConPanqueque.Lift.Nd.eight_wp
