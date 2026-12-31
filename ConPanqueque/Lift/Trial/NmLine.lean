import ConPanqueque.Lift.Trial.NmAdd
import ConPanqueque.Lift.Trial.LnMisc

/-!
# Trial: the names of the stream

Name `i` of the input has the id `ix i`.  **`fe_name_add_wp`**: one more.
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_toNat align8_toNat ld32_congr addK ne_of_toNat relName)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front ConPanqueque.Lift.Nd
open ConLeche

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

def nmxA (i : Nat) : W := 114890375168 + nw i <<< (2 : Nat)

theorem nmxA_nat {i : Nat} (h : i ≤ 2 ^ 28) : (nmxA i).toNat = 114890375168 + 4 * i := by
  unfold nmxA; rw [BitVec.toNat_add, shl_nat, nw64 (by omega), show (114890375168 : W).toNat = 114890375168 from rfl]; omega

/-- **The names of the stream**: `N` of them, the `i`th with id `ix i`. -/
structure NmS (C : Ctx) (m : W → W) (nn : Nat) (K : Nat → Nat × Cmpt) (A : Nat → Nat) (e N : Nat) (ix : Nat → Nat) : Prop where
  tab : NmT C m nn K A e
  n0 : 1 ≤ N
  n1 : N ≤ 2 ^ 28
  cnt : m 68719483144 = nw N
  z : ix 0 = 1
  rd : ∀ i, i < N → ld32 C m (nmxA i) = some (nw (ix i)) ∧ ix i < nn
  /-- the rest of the table (the built-in names have the last places) -/
  up : ∀ i, N ≤ i → i < 268435456 → ∀ w, ld32 C m (nmxA i) = some w → w.toNat < 134217728

/-- The words a name line may write. -/
def NmW (q : W) : Prop := NmOwn q ∨ (114890375168 ≤ q.toNat ∧ q.toNat < 115964116992) ∨ q.toNat = 68719483144 ∨ q.toNat = 68719483392 ∨ (132070244352 ≤ q.toNat ∧ q.toNat < 133143986176)

/-- What a name line leaves as it was. -/
structure NmG (s s' : St σ) (nn : Nat) : Prop where
  ffi : SameF s.ffi s'.ffi
  same : ∀ q, ¬ NmW q → s'.mem q = s.mem q
  rows : ∀ i, i < nn → s'.mem (nmr i + 8) = s.mem (nmr i + 8)

/-- One more name of the stream: the ids so far are as they were. -/
structure NmNew (C : Ctx) (s : St σ) (nn : Nat) (K : Nat → Nat × Cmpt) (N : Nat) (ix : Nat → Nat) (q : Nat) (c : Cmpt) (s' : St σ) (nn' : Nat) (K' : Nat → Nat × Cmpt) (A' : Nat → Nat) (e' : Nat) (ix' : Nat → Nat) : Prop where
  st : NmS C s'.mem nn' K' A' e' (N + 1) ix'
  fr : NmG s s' nn
  old : ∀ i, i < N → ix' i = ix i
  new : 1 ≤ ix' N ∧ K' (ix' N) = (q, c)
  le : nn ≤ nn'
  keep : ∀ i, i < nn → K' i = K i
  plain : ∀ i, nn ≤ i → i < nn' → s'.mem (nmr i + 8) >>> (48 : Nat) = 0
  det : ∃ j, ix' = (fun i => if i = N then j else ix i) ∧ ((nn' = nn ∧ K' = K) ∨ (nn' = nn + 1 ∧ j = nn ∧ K' = (fun i => if i = nn then (q, c) else K i) ∧ ∀ i, 1 ≤ i → i < nn → K i ≠ (q, c)))
  /-- the rest of the table is as it was -/
  high : ∀ i, N < i → i < 268435456 → ld32 C s'.mem (nmxA i) = ld32 C s.mem (nmxA i)

theorem NmG.trans {s s1 s2 : St σ} {nn : Nat} (h : NmG s s1 nn) (k : NmG s1 s2 nn) : NmG s s2 nn :=
  ⟨h.ffi.trans k.ffi, fun q hq => (k.same q hq).trans (h.same q hq), fun i hi => (k.rows i hi).trans (h.rows i hi)⟩

theorem NmNew.from {s s1 s' : St σ} {nn N q nn' e' : Nat} {K K' : Nat → Nat × Cmpt} {ix ix' A' : Nat → Nat} {c : Cmpt} (h : NmG s s1 nn) (ht : ∀ q : W, 114890375168 ≤ q.toNat → q.toNat < 115964116992 → s1.mem q = s.mem q) (k : NmNew C s1 nn K N ix q c s' nn' K' A' e' ix') : NmNew C s nn K N ix q c s' nn' K' A' e' ix' :=
  ⟨k.st, h.trans k.fr, k.old, k.new, k.le, k.keep, k.plain, k.det, fun i i1 i2 => by
    have xi := nmxA_nat (i := i) (by omega)
    have a9 := align8_toNat (nmxA i)
    exact (k.high i i1 i2).trans (ld32_congr (by omega) (ht _ (by omega) (by omega)))⟩

set_option maxHeartbeats 1600000 in
theorem fe_name_add_wp (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} {nn e N : Nat} {K : Nat → Nat × Cmpt} {A : Nat → Nat} {ix : Nat → Nat} (hS : NmS C s.mem nn K A e N ix) (hf : DropOk s.ffi relName) (h0 : s.mem 68719483488 = 0)
    {q : Nat} (hq : q < nn) {a : W} {c : Cmpt} (hs : SrcC C s.mem a c) (hap : SrcAt e a c) {p : W} {Q : W → St σ → Prop}
    (hK : ∀ s' nn' K' A' e' ix', NmNew C s nn K N ix q c s' nn' K' A' e' ix' → wp (goLine C p) Q X s') :
    wp (Nm.l_fe_name_add C p (nw q) a c.lenW (nw N)) Q X s := by
  have hN := hS.n1
  have hT := hS.tab
  have hn1 := hT.n1
  dsimp only [Nm.l_fe_name_add, Nm.s_fe_name_add]
  refine wp_ite (fun _ => wp_throw (hX _)) fun g => ?_
  have hN8 : N < 2 ^ 28 := by
    have g : ¬ (268435456 : W).toNat ≤ (nw N).toNat := g
    rw [nw64 (by omega), show (268435456 : W).toNat = 268435456 from rfl] at g; omega
  have e144 : (68719483144 : W).toNat = 68719483144 := rfl
  have xn := nmxA_nat (i := N) (by omega)
  -- the two writes after the interning
  have fin : ∀ (s1 : St σ) (j nn' : Nat) (K' : Nat → Nat × Cmpt) (A' : Nat → Nat) (e' : Nat), 1 ≤ j → j < nn' → nn ≤ nn' → nn' ≤ 2 ^ 27 → K' j = (q, c) → (∀ i, i < nn → K' i = K i) → NmF s s1 nn → NmT C s1.mem nn' K' A' e' →
      (∀ i, nn ≤ i → i < nn' → s1.mem (nmr i + 8) >>> (48 : Nat) = 0) →
      ((nn' = nn ∧ K' = K) ∨ (nn' = nn + 1 ∧ j = nn ∧ K' = (fun i => if i = nn then (q, c) else K i) ∧ ∀ i, 1 ≤ i → i < nn → K i ≠ (q, c))) →
      wp (PM.upd (fun x => st32 C x (114890375168 + nw N <<< (2 : Nat)) (nw j)) (PM.upd (fun x => st64 C x 68719483144 (nw N + 1)) (PM.popS List.tail (PM.call (Fd C Nm.prog (nm [102, 101, 95, 108, 105, 110, 101]) [p]) (fun w => PM.pure (SR.retv w)) PM.throw)))) (retQ Q) X s1 := by
    intro s1 j nn' K' A' e' j0 j1 l1 l2 kj ko hF hT1 hpl hdet
    obtain ⟨m3, v1, v2, v3, v4⟩ := st32_frame (C := C) (m := s1.mem) (a := nmxA N) (nw j) (by omega) (hA _ (by have := align8_toNat (nmxA N); omega) (by have := align8_toNat (nmxA N); omega) (by have := align8_toNat (nmxA N); omega))
    have a8 := align8_toNat (nmxA N)
    refine wp_upd (m := m3) (by exact v1) (wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_)
    have o1 : ∀ k : W, ¬ (114890375168 ≤ k.toNat ∧ k.toNat < 115964116992) → k ≠ 68719483144 → upd1 m3 68719483144 (nw N + 1) k = s1.mem k := fun k k1 k2 =>
      (upd1_ne _ _ k2).trans (v4 k (ne_of_toNat (by omega)))
    have oN : ∀ k, NmOwn k → ¬ (114890375168 ≤ k.toNat ∧ k.toNat < 115964116992) ∧ k ≠ 68719483144 := fun k hk => by
      have : k.toNat ≠ 68719483144 ∧ ¬ (114890375168 ≤ k.toNat ∧ k.toNat < 115964116992) := by
        rcases hk with h | h | h | h
        · omega
        · omega
        · have := ownN h; omega
        · omega
      exact ⟨this.2, ne_of_toNat (by omega)⟩
    refine wp_popS ?_
    refine line_call (s := ⟨upd1 m3 68719483144 (nw N + 1), s1.clock, s1.ffi⟩) (Q' := popQ List.tail (retQ Q)) (Q := Q) (hK (St.dec ⟨upd1 m3 68719483144 (nw N + 1), s1.clock, s1.ffi⟩) nn' K' A' e' (fun i => if i = N then j else ix i) ?_) fun _ _ q => q
    refine ⟨⟨hT1.frame hA fun k hk => o1 k (oN k hk).1 (oN k hk).2, by omega, by omega, (upd1_self m3 68719483144 (nw N + 1)).trans (BitVec.ofNat_add N 1).symm, ?_, fun i hi => ?_, fun i i1 i2 w hw => ?_⟩, ⟨hF.ffi, fun k hk => (o1 k (fun h => hk (.inr (.inl h))) fun h => hk (.inr (.inr (.inl (by rw [h]; rfl))))).trans (hF.same k fun h => hk (.inl h)), fun i hi => ?_⟩,
      fun i hi => ite_eq_right (by omega), ?_, l1, ko, fun i i1 i2 => ?_, ⟨j, rfl, hdet⟩, fun i i1 i2 => ?_⟩
    · rw [ite_eq_right (by have := hS.n0; omega)]; exact hS.z
    · have xi := nmxA_nat (i := i) (by omega)
      have a9 := align8_toNat (nmxA i)
      by_cases z : i = N
      · subst z
        simp only [ite_true]
        exact ⟨(ld32_congr (by omega) (upd1_ne _ _ (ne_of_toNat (by omega)))).trans (v2.trans (congrArg some (lo32_of (by rw [nw64 (by omega)]; omega)))), j1⟩
      · simp only [ite_eq_right z]
        obtain ⟨u1, u2⟩ := hS.rd i (by omega)
        refine ⟨(ld32_congr (by omega) (upd1_ne _ _ (ne_of_toNat (by omega)))).trans ((v3 _ (by omega) (ne_of_toNat (by omega))).trans ((ld32_congr (by omega) (hF.same _ fun h => ?_)).trans u1)), Nat.lt_of_lt_of_le u2 l1⟩
        have := (oN _ h).1; omega
    · have xi := nmxA_nat (i := i) (by omega)
      have a9 := align8_toNat (nmxA i)
      refine hS.up i (by omega) i2 w ((ld32_congr (by omega) (hF.same _ fun h => ?_)).symm.trans ((v3 _ (by omega) (ne_of_toNat (by omega))).symm.trans ((ld32_congr (by omega) (upd1_ne _ _ (ne_of_toNat (by omega)))).symm.trans hw)))
      have := (oN _ h).1; omega
    · obtain ⟨u1, u2⟩ := nmr_nat (i := i) (by omega)
      exact (o1 _ (by omega) (ne_of_toNat (by omega))).trans (hF.rows i hi)
    · simp only [ite_true]; exact ⟨j0, kj⟩
    · obtain ⟨u1, u2⟩ := nmr_nat (i := i) (by omega)
      show upd1 m3 68719483144 (nw N + 1) (nmr i + 8) >>> (48 : Nat) = 0
      rw [o1 _ (by omega) (ne_of_toNat (by omega))]; exact hpl i i1 i2
    · have xi := nmxA_nat (i := i) (by omega)
      have a9 := align8_toNat (nmxA i)
      refine (ld32_congr (by omega) (upd1_ne _ _ (ne_of_toNat (by omega)))).trans ((v3 _ (by omega) (ne_of_toNat (by omega))).trans (ld32_congr (by omega) (hF.same _ fun h => ?_)))
      have := (oN _ h).1; omega
  refine wp_retS (wp_call ((fe_name_intern_wp (s := s.dec) hA hX hT hf hq hs hap (Q := fun w s1 => wp (PM.upd (fun x => st32 C x (114890375168 + nw N <<< (2 : Nat)) w) (PM.upd (fun x => st64 C x 68719483144 (nw N + 1)) (PM.popS List.tail (PM.call (Fd C Nm.prog (nm [102, 101, 95, 108, 105, 110, 101]) [p]) (fun w => PM.pure (SR.retv w)) PM.throw)))) (retQ Q) X s1)
    (fun s1 j j0 j1 kj hF hT1 => ?_) fun s1 a' e' hmiss h27 hF hr a8 hT1 => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x))
  · exact fin s1 j nn K A e j0 j1 (Nat.le_refl _) hn1 kj (fun _ _ => rfl) ⟨hF.ffi, hF.same, hF.rows⟩ hT1 (fun i i1 i2 => absurd i2 (by omega)) (.inl ⟨rfl, rfl⟩)
  · have h48 : a' < 2 ^ 48 := by
      have := hT1.at_ nn hT.n0 (Nat.lt_succ_self _)
      simp only [ite_true] at this
      have e2 := hT1.e2
      cases c with
      | num v => rw [this.1]; exact this.2
      | str l => have := this.2.2.1; omega
    have go : ∀ s2 : St σ, s2.mem = s1.mem → s2.ffi = s1.ffi → _ := fun s2 m2 f2 => fin s2 nn (nn + 1) (fun i => if i = nn then (q, c) else K i) (fun i => if i = nn then a' else A i) e' hT.n0 (Nat.lt_succ_self _) (Nat.le_succ _) h27 (ite_eq_left rfl) (fun i hi => ite_eq_right (by omega))
      ⟨by rw [f2]; exact hF.ffi, fun k hk => by rw [m2]; exact hF.same k hk, fun i hi => by rw [m2]; exact hF.rows i hi⟩ (by rw [m2]; exact hT1) (fun i i1 i2 => by
        obtain rfl : i = nn := by omega
        rw [m2, hr]
        exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ushiftRight, nw64 (by omega), Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h48]; rfl)) (.inr ⟨rfl, rfl, rfl, hmiss⟩)
    cases c with
    | num v => exact go s1 rfl rfl
    | str l =>
      have at1 := hT1.at_ nn hT.n0 (Nat.lt_succ_self _)
      simp only [ite_true] at at1
      obtain ⟨t1, t2, t3, -⟩ := at1
      have e2 := hT1.e2
      have w0 : s1.mem 68719483488 = 0 := (hF.same _ (by
        rintro (h | h | h | h)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd (ownN h) (by decide)
        · exact absurd h (by decide))).trans h0
      refine ⟨fun _ => fe_watch0_wp hA w0 _ _ (a8 l rfl) (by omega) (by omega) (by omega) fun _ s2 m2 f2 => go s2 m2 f2, fun _ => ⟨fun _ => go s1 rfl rfl, fun _ => fe_watch0_wp hA w0 _ _ (a8 l rfl) (by omega) (by omega) (by omega) fun _ s2 m2 f2 => go s2 m2 f2⟩⟩

end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.fe_name_add_wp
