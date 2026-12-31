import ConPanqueque.Lift.Checker.NmAdd
import ConPanqueque.Lift.Checker.LnMisc
import ConPanqueque.Lift.Checker.LnGap

/-!
# the names of the stream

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

/-- The words of the names. -/
def NmWo (q : W) : Prop := NmOwn q ∨ (114890375168 ≤ q.toNat ∧ q.toNat < 115964116992) ∨ q.toNat = 68719483144 ∨ q.toNat = 68719483392 ∨ (132070244352 ≤ q.toNat ∧ q.toNat < 133143986176)

/-- The words a name line may write: those, and the correction of the line's number. -/
def NmW (q : W) : Prop := NmWo q ∨ q.toNat = 68719483184

/-- What a name line leaves as it was. -/
structure NmG (s s' : St σ) (nn : Nat) : Prop where
  ffi : SameF s.ffi s'.ffi
  same : ∀ q, ¬ NmW q → s'.mem q = s.mem q
  rows : ∀ i, i < nn → s'.mem (nmr i + 8) = s.mem (nmr i + 8)

/-- One more name of the stream, with the number `n` and the id `j`: the other ids are as they were. -/
structure NmNew (C : Ctx) (s : St σ) (nn : Nat) (K : Nat → Nat × Cmpt) (N : Nat) (ix : Nat → Nat) (n q : Nat) (c : Cmpt) (s' : St σ) (nn' : Nat) (K' : Nat → Nat × Cmpt) (A' : Nat → Nat) (e' j : Nat) : Prop where
  st : NmS C s'.mem nn' K' A' e' (nxN N n) (nxI N ix n j)
  fr : NmG s s' nn
  /-- the name before the last component has an id -/
  q0 : q ≠ 0
  /-- the number was not taken -/
  free : n < N → ix n = 0
  new : 1 ≤ j ∧ K' j = (q, c)
  lt : j < nn'
  le : nn ≤ nn'
  keep : ∀ i, i < nn → K' i = K i
  plain : ∀ i, nn ≤ i → i < nn' → s'.mem (nmr i + 8) >>> (48 : Nat) = 0
  det : (nn' = nn ∧ K' = K) ∨ (nn' = nn + 1 ∧ j = nn ∧ K' = (fun i => if i = nn then (q, c) else K i) ∧ ∀ i, 1 ≤ i → i < nn → K i ≠ (q, c))
  /-- the rest of the table is as it was -/
  high : ∀ i, nxN N n ≤ i → i < 268435456 → ld32 C s'.mem (nmxA i) = ld32 C s.mem (nmxA i)

theorem NmG.trans {s s1 s2 : St σ} {nn : Nat} (h : NmG s s1 nn) (k : NmG s1 s2 nn) : NmG s s2 nn :=
  ⟨h.ffi.trans k.ffi, fun q hq => (k.same q hq).trans (h.same q hq), fun i hi => (k.rows i hi).trans (h.rows i hi)⟩

theorem NmNew.from {s s1 s' : St σ} {nn N n q nn' e' j : Nat} {K K' : Nat → Nat × Cmpt} {ix A' : Nat → Nat} {c : Cmpt} (h : NmG s s1 nn) (ht : ∀ q : W, 114890375168 ≤ q.toNat → q.toNat < 115964116992 → s1.mem q = s.mem q) (k : NmNew C s1 nn K N ix n q c s' nn' K' A' e' j) : NmNew C s nn K N ix n q c s' nn' K' A' e' j :=
  ⟨k.st, h.trans k.fr, k.q0, k.free, k.new, k.lt, k.le, k.keep, k.plain, k.det, fun i i1 i2 => by
    have xi := nmxA_nat (i := i) (by omega)
    have a9 := align8_toNat (nmxA i)
    exact (k.high i i1 i2).trans (ld32_congr (by omega) (ht _ (by omega) (by omega)))⟩

/-- **After the gap**: the numbers passed over have no id. -/
theorem NmS.gap {m m' : W → W} {nn e N n : Nat} {K : Nat → Nat × Cmpt} {A ix : Nat → Nat} (hA : DomAll C) (h : NmS C m nn K A e N ix) (hn : 1 ≤ nn) (g : Gap C m m' 68719483144 114890375168 240000000 N n) :
    NmS C m' nn K A e (if n < N then N else n) (fun i => if N ≤ i ∧ i < n then 0 else ix i) ∧ (n < N → ix n = 0) ∧ n ≤ (if n < N then N else n) := by
  have N1 := h.n1; have n0 := h.n0; have t1 := h.tab.n1
  have bd := g.bd
  have T0 : (114890375168 : W).toNat = 114890375168 := rfl
  have k0 : (68719483144 : W).toNat = 68719483144 := rfl
  have k1 : (68719483184 : W).toNat = 68719483184 := rfl
  have k2 : (68719483392 : W).toNat = 68719483392 := rfl
  refine ⟨⟨h.tab.frame hA fun k hk => ?_, by split <;> omega, by split <;> omega, g.cnt, ?_, fun i hi => ?_, fun i i1 i2 w hw => ?_⟩, fun x => ?_, by split <;> omega⟩
  · have : k.toNat ≠ 68719483144 ∧ k.toNat ≠ 68719483184 ∧ k.toNat ≠ 68719483392 ∧ ¬ (114890375168 ≤ k.toNat ∧ k.toNat < 115964116992) := by
      rcases hk with x | x | x | x
      · omega
      · omega
      · have := ownN x; omega
      · omega
    exact g.same k (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (by omega)
  · rw [ite_eq_right (by omega)]; exact h.z
  · have e := g.tab i (by split at hi <;> omega)
    by_cases c : N ≤ i ∧ i < n
    · simp only [ite_eq_left c] at e ⊢
      exact ⟨e, by omega⟩
    · simp only [ite_eq_right c] at e ⊢
      obtain ⟨u1, u2⟩ := h.rd i (by split at hi <;> omega)
      exact ⟨e.trans u1, u2⟩
  · have e := g.tab i i2
    rw [ite_eq_right (by split at i1 <;> omega)] at e
    exact h.up i (by split at i1 <;> omega) i2 w (e.symm.trans hw)
  · obtain ⟨u1, u2⟩ := h.rd n x
    exact nw_inj' (by omega) (by decide) (Option.some.inj (u1.symm.trans (g.free x)))

/-- A name after a gap is one more name of the table before. -/
theorem NmNew.ungap {s s1 s' : St σ} {nn N n q nn' e' j : Nat} {K K' : Nat → Nat × Cmpt} {ix A' : Nat → Nat} {c : Cmpt} (hN : N ≤ 2 ^ 28) (hG : NmG s s1 nn) (g : Gap C s.mem s1.mem 68719483144 114890375168 240000000 N n) (hf : n < N → ix n = 0)
    (k : NmNew C s1 nn K (if n < N then N else n) (fun i => if N ≤ i ∧ i < n then 0 else ix i) n q c s' nn' K' A' e' j) : NmNew C s nn K N ix n q c s' nn' K' A' e' j := by
  have e1 : nxN (if n < N then N else n) n = nxN N n := nxN_two
  have e2 : nxI (if n < N then N else n) (fun i => if N ≤ i ∧ i < n then 0 else ix i) n j = nxI N ix n j := funext fun i => by
    unfold nxI
    by_cases c : i = n
    · rw [ite_eq_left c, ite_eq_left c]
    · rw [ite_eq_right c, ite_eq_right c, ite_eq_right (by split <;> omega)]
  refine ⟨by have := k.st; rwa [e1, e2] at this, hG.trans k.fr, k.q0, hf, k.new, k.lt, k.le, k.keep, k.plain, k.det, fun i i1 i2 => ?_⟩
  have e := g.tab i i2
  have := nxN_le (N := N) (n := n)
  rw [ite_eq_right (by omega)] at e
  exact (k.high i (by rw [e1]; exact i1) i2).trans e

set_option maxHeartbeats 1600000 in
theorem fe_name_add_wp (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} {nn e N : Nat} {K : Nat → Nat × Cmpt} {A : Nat → Nat} {ix : Nat → Nat} (hS : NmS C s.mem nn K A e N ix) (hf : DropOk s.ffi relName) (h0 : s.mem 68719483488 = 0)
    {q : Nat} (hq : q < nn) {a : W} {c : Cmpt} (hs : SrcC C s.mem a c) (hap : SrcAt e a c) {n : Nat} (hnN : n ≤ N) (hfr : n < N → ix n = 0) {p : W} {Q : W → St σ → Prop} (hP : ∀ s, X (nm [69, 114, 114]) 15 s)
    (hK : ∀ s' nn' K' A' e' j, NmNew C s nn K N ix n q c s' nn' K' A' e' j → wp (goLine C p) Q X s') :
    wp (Nm.l_fe_name_add C p (nw q) a c.lenW (nw n)) Q X s := by
  have hN := hS.n1
  have hT := hS.tab
  have hn1 := hT.n1
  dsimp only [Nm.l_fe_name_add, Nm.s_fe_name_add]
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun gq => ?_
  have q0 : q ≠ 0 := fun c => gq (by rw [c]; rfl)
  opn
  refine wp_ite (fun _ => wp_throw (hX _)) fun g => ?_
  have hN8 : n < 2 ^ 28 := by
    have g : ¬ (268435456 : W).toNat ≤ (nw n).toNat := g
    rw [nw64 (by omega), show (268435456 : W).toNat = 268435456 from rfl] at g; omega
  have e144 : (68719483144 : W).toNat = 68719483144 := rfl
  have xn := nmxA_nat (i := n) (by omega)
  have nn' := nxN_le (N := N) (n := n)
  -- the two writes after the interning
  have fin : ∀ (s1 : St σ) (j nn' : Nat) (K' : Nat → Nat × Cmpt) (A' : Nat → Nat) (e' : Nat), 1 ≤ j → j < nn' → nn ≤ nn' → nn' ≤ 2 ^ 27 → K' j = (q, c) → (∀ i, i < nn → K' i = K i) → NmF s s1 nn → NmT C s1.mem nn' K' A' e' →
      (∀ i, nn ≤ i → i < nn' → s1.mem (nmr i + 8) >>> (48 : Nat) = 0) →
      ((nn' = nn ∧ K' = K) ∨ (nn' = nn + 1 ∧ j = nn ∧ K' = (fun i => if i = nn then (q, c) else K i) ∧ ∀ i, 1 ≤ i → i < nn → K i ≠ (q, c))) →
      wp (PM.upd (fun x => st32 C x (114890375168 + nw n <<< (2 : Nat)) (nw j)) (PM.ev (fun s => ld64 C s.mem 68719483144) fun v => PM.popS List.tail (PM.seqS (if nw n = v then PM.upd (fun x => st64 C x 68719483144 (nw n + 1)) (PM.pure (SR.norm [nw j, p, nw q, a, c.lenW, nw n])) else PM.pure (SR.norm [nw j, p, nw q, a, c.lenW, nw n])) fun x => PM.call (Fd C Nm.prog (nm [102, 101, 95, 108, 105, 110, 101]) [x.getD 1 0]) (fun w => PM.pure (SR.retv w)) PM.throw))) (retQ Q) X s1 := by
    intro s1 j nn' K' A' e' j0 j1 l1 l2 kj ko hF hT1 hpl hdet
    have a8 := align8_toNat (nmxA n)
    obtain ⟨m3, v1, v2, v3, v4⟩ := st32_frame (C := C) (m := s1.mem) (a := nmxA n) (nw j) (by omega) (hA _ (by omega) (by omega) (by omega))
    have oN : ∀ k, NmOwn k → ¬ (114890375168 ≤ k.toNat ∧ k.toNat < 115964116992) ∧ k ≠ 68719483144 := fun k hk => by
      have : k.toNat ≠ 68719483144 ∧ ¬ (114890375168 ≤ k.toNat ∧ k.toNat < 115964116992) := by
        rcases hk with h | h | h | h
        · omega
        · omega
        · have := ownN h; omega
        · omega
      exact ⟨this.2, ne_of_toNat (by omega)⟩
    have c3 : m3 68719483144 = nw N := (v4 _ (ne_of_toNat (by omega))).trans ((hF.same _ fun h => (oN _ h).2 rfl).trans hS.cnt)
    refine wp_upd (m := m3) (by exact v1) (wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_popS ?_))
    obtain ⟨m4, hm4⟩ : ∃ m4, m4 = if n = N then upd1 m3 68719483144 (nw n + 1) else m3 := ⟨_, rfl⟩
    have c4 : m4 68719483144 = nw (nxN N n) := by
      rw [nxN_of hnN, hm4]
      by_cases z : n = N
      · rw [ite_eq_left z, ite_eq_left z, upd1_self, z]; exact (BitVec.ofNat_add N 1).symm
      · rw [ite_eq_right z, ite_eq_right z]; exact c3
    have o0 : ∀ k : W, k ≠ 68719483144 → m4 k = m3 k := fun k hk => by rw [hm4]; split; exact upd1_ne _ _ hk; rfl
    refine wp_seqI (fun vs s4 => vs = [nw j, p, nw q, a, c.lenW, nw n] ∧ s4.mem = m4 ∧ s4.ffi = s1.ffi) ?_ ?_
    · refine wp_ite (fun z => wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure ⟨rfl, ?_, rfl⟩)) fun z => wp_pure ⟨rfl, ?_, rfl⟩
      · have z : n = N := nw_inj' (by omega) (by omega) (z.trans c3)
        rw [hm4, ite_eq_left z]
      · have z : n ≠ N := fun c => z (by rw [c]; exact c3.symm)
        rw [hm4, ite_eq_right z]
    rintro _ s4 ⟨rfl, me, fe⟩
    have o1 : ∀ k : W, ¬ (114890375168 ≤ k.toNat ∧ k.toNat < 115964116992) → k ≠ 68719483144 → m4 k = s1.mem k := fun k k1 k2 =>
      (o0 _ k2).trans (v4 k (ne_of_toNat (by omega)))
    refine line_call (Q' := popQ List.tail (retQ Q)) (Q := Q) (hK s4.dec nn' K' A' e' j ?_) fun _ _ q => q
    have me' : s4.dec.mem = m4 := me
    have rdx : ∀ i, i < 2 ^ 28 → i ≠ n → ld32 C m4 (nmxA i) = ld32 C s.mem (nmxA i) := fun i hi z => by
      have xi := nmxA_nat (i := i) (by omega)
      have a9 := align8_toNat (nmxA i)
      refine (ld32_congr (by omega) (o0 _ (ne_of_toNat (by omega)))).trans ((v3 _ (by omega) (ne_of_toNat (by omega))).trans (ld32_congr (by omega) (hF.same _ fun h => ?_)))
      have := (oN _ h).1; omega
    have n0 := hS.n0
    have nz : n ≠ 0 := fun c => by have := hfr (by omega); rw [c, hS.z] at this; exact absurd this (by decide)
    refine ⟨?_, ?_, q0, hfr, ⟨j0, kj⟩, j1, l1, ko, fun i i1 i2 => ?_, hdet, fun i i1 i2 => by rw [me']; exact rdx i i2 (by omega)⟩
    · rw [me']
      refine ⟨hT1.frame hA fun k hk => o1 k (oN k hk).1 (oN k hk).2, by omega, nxN_lt hN hN8, c4, ?_, fun i hi => ?_, fun i i1 i2 w hw => hS.up i (by omega) i2 w ((rdx i i2 (by omega)).symm.trans hw)⟩
      · unfold nxI; rw [ite_eq_right (Ne.symm nz), ite_eq_right (by omega)]; exact hS.z
      · have xi := nmxA_nat (i := i) (by have := nxN_lt hN hN8; omega)
        have a9 := align8_toNat (nmxA i)
        unfold nxI
        by_cases z : i = n
        · subst z
          simp only [ite_true]
          exact ⟨(ld32_congr (by omega) (o0 _ (ne_of_toNat (by omega)))).trans (v2.trans (congrArg some (lo32_of (by rw [nw64 (by omega)]; omega)))), j1⟩
        · have iN : i < N := by rw [nxN_of hnN] at hi; split at hi <;> omega
          rw [ite_eq_right z, ite_eq_right (by omega)]
          obtain ⟨u1, u2⟩ := hS.rd i iN
          exact ⟨(rdx i (by omega) z).trans u1, Nat.lt_of_lt_of_le u2 l1⟩
    · refine ⟨by show SameF s.ffi s4.ffi; rw [fe]; exact hF.ffi, fun k hk => ?_, fun i hi => ?_⟩
      · rw [me']; exact (o1 k (fun h => hk (.inl (.inr (.inl h)))) fun h => hk (.inl (.inr (.inr (.inl (by rw [h]; rfl)))))).trans (hF.same k fun h => hk (.inl (.inl h)))
      · obtain ⟨u1, u2⟩ := nmr_nat (i := i) (by omega)
        rw [me']; exact (o1 _ (by omega) (ne_of_toNat (by omega))).trans (hF.rows i hi)
    · obtain ⟨u1, u2⟩ := nmr_nat (i := i) (by omega)
      rw [me', o1 _ (by omega) (ne_of_toNat (by omega))]; exact hpl i i1 i2
  refine wp_retS (wp_call ((fe_name_intern_wp (s := s.dec) hA hX hT hf hq hs hap (Q := fun w s1 => wp (PM.upd (fun x => st32 C x (114890375168 + nw n <<< (2 : Nat)) w) (PM.ev (fun s => ld64 C s.mem 68719483144) fun v => PM.popS List.tail (PM.seqS (if nw n = v then PM.upd (fun x => st64 C x 68719483144 (nw n + 1)) (PM.pure (SR.norm [w, p, nw q, a, c.lenW, nw n])) else PM.pure (SR.norm [w, p, nw q, a, c.lenW, nw n])) fun x => PM.call (Fd C Nm.prog (nm [102, 101, 95, 108, 105, 110, 101]) [x.getD 1 0]) (fun w => PM.pure (SR.retv w)) PM.throw))) (retQ Q) X s1)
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
