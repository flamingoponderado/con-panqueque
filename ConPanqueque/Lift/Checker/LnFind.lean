import ConPanqueque.Lift.Checker.LnWord

/-!
# the probe loop of the inline constructors

`fe_app` and `fe_bind` look for the node as `nd_mk` does, with their own test of a row, and go on with the next line when the node is there.  **`probe_wp`**: the loop with any test `CHK`.
-/

namespace ConPanqueque.Lift.Nd
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Front ConPanqueque.Lift.Lvl
open ConLeche
open NM.L2 (Atoms)

variable {σ : Type}
section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} {sl : Nat → W} {cnt hn : Nat}

/-- **The probe loop with the test `CHK`.** -/
theorem probe_wp (hA : DomAll C) (hT : NdT C s.mem sl cnt hn) (h1 : 0 < cnt) {k0 k1 : W} (hk : kch (k0, k1) < 2 ^ 31 + 16 * cnt) (hna : ∀ n, 0 < n → n < cnt → Adj (k0, k1) n → keyOf s.mem n ≠ (k0, k1)) {R : List W} {Q : SR → St σ → Prop} {CHK : List W → PM σ SR}
    (hchk : ∀ n s' e j, 0 < n → n < cnt → Still s s' →
      wp (CHK (enc n (keyOf s.mem n) :: e :: hsh (k0, k1) >>> (32 : Nat) :: htg (k0, k1) :: slA j :: R)) (midQ (fun vs s2 => vs = enc n (keyOf s.mem n) :: e :: hsh (k0, k1) >>> (32 : Nat) :: htg (k0, k1) :: slA j :: R ∧ Still s s2 ∧ keyOf s.mem n ≠ (k0, k1))
        fun r s2 => ∃ w, r = .retv w ∧ Q (.retv w) s2) X s')
    (hmiss : ∀ i e s', (∀ i', i' < i → sl (path (k0, k1) hn i') ≠ 0) → sl (path (k0, k1) hn i) = 0 → (∀ n, 0 < n → n < cnt → keyOf s.mem n ≠ (k0, k1)) → Still s s' →
      Q (SR.norm (e :: hsh (k0, k1) >>> (32 : Nat) :: htg (k0, k1) :: slA (path (k0, k1) hn i) :: R)) s') :
    wp (PM.while (fun _ _ => some 1)
      (fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 3 0)) fun v =>
        PM.popS List.tail
          ((if v = 0 then PM.pure (SR.brk (v :: x)) else PM.pure (SR.norm (v :: x))).seqS fun x =>
            (CHK x).seqS fun x =>
              if (x.set 4 (x.getD 4 0 + 4)).getD 4 0 = x.getD 1 0 then
                PM.ev (fun s => ld64 C s.mem 68719478024) fun v =>
                  PM.pure (SR.norm (((x.set 4 (x.getD 4 0 + 4)).set 4 (106300440576 + (x.getD 2 0 * v) >>> (32 : Nat) <<< (2 : Nat))).set 1 0))
              else PM.pure (SR.norm (x.set 4 (x.getD 4 0 + 4)))))
      (endA (k0, k1) 0 :: hsh (k0, k1) >>> (32 : Nat) :: htg (k0, k1) :: slA (path (k0, k1) hn 0) :: R)) Q X s := by
  have hc := hT.tab.cap
  have h28 := hT.hn28
  refine wp_while (fun vs s' => Still s s' ∧ ∃ i, (∀ i', i' < i → sl (path (k0, k1) hn i') ≠ 0) ∧ (∀ i', i' < i → ∀ n, 0 < n → n < cnt → sl (path (k0, k1) hn i') = enc n (keyOf s.mem n) → keyOf s.mem n ≠ (k0, k1)) ∧
    vs = endA (k0, k1) i :: hsh (k0, k1) >>> (32 : Nat) :: htg (k0, k1) :: slA (path (k0, k1) hn i) :: R) ?_
    ⟨⟨rfl, rfl⟩, 0, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _), rfl⟩
  rintro vs s1 ⟨⟨m1, f1⟩, i, h2, h3, rfl⟩
  refine ⟨1, rfl, fun h => absurd h (by decide), fun _ => ?_⟩
  have hb := hT.tab.bound h1 hk h2
  have hj : path (k0, k1) hn i < 2 ^ 29 := by omega
  try nrm
  refine wp_ev (a := sl (path (k0, k1) hn i)) (by show ld32 C s1.mem _ = _; rw [m1]; exact hT.rd _ hj) (wp_popS (wp_seqS (wp_ite (fun e => ?_) fun e => ?_)))
  · refine wp_pure ?_
    exact hmiss i _ _ h2 e (hT.tab.miss e h3 hna) ⟨m1, f1⟩
  refine wp_pure ?_
  show wp _ _ _ _
  try nrm
  obtain ⟨n, n0, n1, hn'⟩ := (hT.tab.val (path (k0, k1) hn i)).resolve_left e
  have n27 : n < 2 ^ 27 := by omega
  rw [hn']
  -- on to the next slot
  refine wp_seqI (fun vs s' => vs = enc n (keyOf s.mem n) :: endA (k0, k1) i :: hsh (k0, k1) >>> (32 : Nat) :: htg (k0, k1) :: slA (path (k0, k1) hn i) :: R ∧ Still s s' ∧ keyOf s.mem n ≠ (k0, k1)) ?_ ?_
  · refine (hchk n s1.dec (endA (k0, k1) i) (path (k0, k1) hn i) n0 n1 ⟨m1, f1⟩).imp ?_ fun _ _ _ x => x
    intro r s2 hr
    match r, hr with
    | .norm vs, hr => exact hr
    | .retv w, hr => obtain ⟨w', q1, q2⟩ := hr; rw [q1]; exact q2
    | .brk _, hr => obtain ⟨w', q1, -⟩ := hr; exact nomatch q1
    | .cont _, hr => obtain ⟨w', q1, -⟩ := hr; exact nomatch q1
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

/-- The number of a node and its tag, out of a slot. -/
theorem slot_rd {n : Nat} (h : n < 2 ^ 27) (k : W × W) : enc n k &&& 15 = htg k ∧ enc n k - htg k = nid n := ⟨enc_hi h k, enc_lo n k⟩
end
end ConPanqueque.Lift.Nd
#print axioms ConPanqueque.Lift.Nd.probe_wp
