import ConPanqueque.Lift.Checker.ExTab
import ConPanqueque.Lift.Checker.BkJo
import ConPanqueque.Lift.Checker.BkJp
import ConPanqueque.Lift.Checker.VdFn

/-!
# names that end in `rec` or `rec_<n>`

**`nameIsR_wp`** (`ix_name_is`) and **`nameRecN_wp`** (`ix_name_rec_n`): an answer that is not 0 says what the last component is.
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front ConPanqueque.Lift.Nd

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop} {x : St σ}
variable {nn e : Nat} {K : Nat → Nat × Cmpt} {AN : Nat → Nat}

/-- **`ix_name_prefix`**. -/
theorem nameP_wp (hA : DomAll C) (T : NmQ x.mem nn K AN e) {c : Nat} (c1 : 1 ≤ c) (c2 : c < nn) {Q : W → St σ → Prop} (hk : Q (nw (K c).1) x) : wp (Nm.l_ix_name_prefix C (nw c)) Q X x := by
  have n1 := T.n1; have e2 := T.e2
  have ea := nmr_nat (i := c) (by omega)
  have d1 : C.dom (nmr c) = true := hA _ (by omega) (by omega) (by omega)
  have pr := T.pr c c1 c2
  have ca := T.at_ c c1 c2
  have lc : ∀ l, (K c).2 = .str l → l.length < 2 ^ 32 := fun l q => by rw [q] at ca; have := ca.1; omega
  obtain ⟨-, w0⟩ := nameW0 (pre := (K c).1) (c := (K c).2) (by omega) lc
  dsimp only [Nm.l_ix_name_prefix]
  refine wp_ev (a := x.mem (nmr c)) (ld64_dom d1) (wp_pure ?_)
  rw [T.w0 c c1 c2, w0]; exact hk

set_option maxHeartbeats 4000000 in
/-- **`ix_name_is`** with `rec`, the answer yes. -/
theorem nameIsR_wp (hA : DomAll C) (T : NmQ x.mem nn K AN e) {c : Nat} (c1 : 1 ≤ c) (c2 : c < nn) {Q : W → St σ → Prop} (hk : ∀ y r, Sme x y → (r ≠ 0 → (K c).2 = .str recB) → Q r y) : wp (Nm.l_ix_name_is C (nw c) 3 6514034) Q X x := by
  have n1 := T.n1; have e2 := T.e2
  have ea := nmr_nat (i := c) (by omega)
  have d1 : C.dom (nmr c) = true := hA _ (by omega) (by omega) (by omega)
  have d2 : C.dom (nmr c + 8) = true := hA _ (by omega) (by omega) (by omega)
  have pr := T.pr c c1 c2
  have ca := T.at_ c c1 c2
  have lc : ∀ l, (K c).2 = .str l → l.length < 2 ^ 32 := fun l q => by rw [q] at ca; have := ca.1; omega
  obtain ⟨w0, -⟩ := nameW0 (pre := (K c).1) (c := (K c).2) (by omega) lc
  dsimp only [Nm.l_ix_name_is]
  refine wp_ev (a := x.mem (nmr c)) (ld64_dom d1) ?_
  rw [T.w0 c c1 c2]
  refine wp_ite (fun h3 => wp_pure (hk x _ (.rfl' _) fun c => absurd rfl c)) fun h3 => ?_
  have h3 := Decidable.not_not.mp h3
  rw [w0] at h3
  obtain ⟨l, el⟩ : ∃ l, (K c).2 = .str l := by
    generalize (K c).2 = k at h3
    cases k with
    | str l => exact ⟨l, rfl⟩
    | num _ => exact absurd (show (4294967295 : W) = 3 from h3) (by decide)
  rw [el] at h3 ca
  have l3 : l.length = 3 := nw_inj (by have := ca.1; omega) (by decide) h3
  obtain ⟨-, a1, a2, a3⟩ := ca
  refine wp_ev (a := x.mem (nmr c + 8)) (ld64_dom d2) ?_
  rw [T.w1 c c1 c2]
  refine wp_retS (wp_seqS (wp_while (fun vs y => ∃ j, j ≤ 3 ∧ vs = [nw j, nw (AN c), nmW0 (K c).1 (K c).2, nw c, 3, 6514034] ∧ Sme x y ∧ ∀ k (h : k < 3), k < j → l[k]'(by omega) = recB[k]'h) ?_ ⟨0, by decide, rfl, .rfl' _, fun k _ h => absurd h (Nat.not_lt_zero _)⟩))
  rintro _ y ⟨j, hj, rfl, sm, hb⟩
  refine ⟨if j < 3 then 1 else 0, by
    show some (if nw j < 3 then (1 : W) else 0) = _
    have : (nw j < 3) = (j < 3) := by rw [BitVec.lt_def, nw64 (by omega)]; rfl
    simp only [this], fun z => wp_pure (hk y _ sm fun _ => ?_), fun z => ?_⟩
  · have j3 : ¬ j < 3 := fun h => by rw [ite_eq_left h] at z; exact absurd z (by decide)
    rw [el]
    exact congrArg _ (List.ext_getElem (l3.trans rfl) fun k k1 k2 => hb k k2 (by have : recB.length = 3 := rfl; omega))
  have j3 : j < 3 := Decidable.byContradiction fun c => z (ite_eq_right c)
  have ap : (nw (AN c) + nw j : W).toNat = AN c + j := by rw [BitVec.toNat_add, nw64 (by omega), nw64 (by omega)]; omega
  have ag := align8_toNat (nw (AN c) + nw j)
  have hv : ld8 C y.mem (nw (AN c) + nw j) = some (nw l[j].toNat) := by
    rw [ld8_bt y.mem (hA _ (by omega) (by omega) (by omega)), sm.1]
    have := a3 j (by omega)
    rw [Nat.zero_add] at this
    rw [this]
  refine wp_ev (by exact hv) (wp_ite (fun _ => wp_ite (fun ne => wp_pure ?_) fun ne => wp_pure ?_) fun c => absurd ?_ c)
  · exact hk y.dec _ sm.dec fun c => absurd rfl c
  · refine ⟨j + 1, j3, congrArg (fun q => [q, nw (AN c), nmW0 (K c).1 (K c).2, nw c, 3, 6514034]) (nw_succ j), sm.dec, fun k k1 k2 => ?_⟩
    by_cases e : k = j
    · subst e
      have h := (Decidable.not_not.mp ne).trans (recB_w ⟨k, k1⟩).symm
      have b1 := UInt8.toNat_lt l[k]; have b2 := UInt8.toNat_lt (recB[k]'k1)
      exact UInt8.toNat_inj.1 (nw_inj (by omega) (by omega) h)
    · exact hb k k1 (by omega)
  · show (nw j <<< (3 : Nat)).toNat < 64
    rw [shl_nat, nw64 (by omega)]; omega

/-- Four bytes at an aligned place. -/
theorem ld32_four {m : W → W} {p : W} (hp : p.toNat % 8 = 0) (hp2 : p.toNat < 2 ^ 40) (hd : C.dom p = true) {v : W} (h : ld32 C m p = some v) : v.toNat = Bt m p 0 + 256 * Bt m p 1 + 65536 * Bt m p 2 + 16777216 * Bt m p 3 := by
  have al := align8_lo hp
  rw [ld32_eq C m (by omega), al, ite_eq_left hd, ite_eq_left hp] at h
  obtain rfl := Option.some.inj h
  have b : ∀ k, k < 4 → Bt m p k = (m p).toNat / 256 ^ k % 256 := fun k hk => by
    have e := off_nat (p := p) (k := k) (by omega)
    have a : align8 (p + nw k) = p := BitVec.eq_of_toNat_eq (by rw [align8_toNat, e]; omega)
    unfold Bt byt; rw [a, e, show (p.toNat + k) % 8 = k by omega]
  rw [b 0 (by decide), b 1 (by decide), b 2 (by decide), b 3 (by decide)]
  unfold lo32
  rw [BitVec.toNat_ofNat]; omega

set_option maxHeartbeats 16000000 in
/-- **`ix_name_rec_n`**, the answer yes. -/
theorem nameRecN_wp (hA : DomAll C) (T : NmQ x.mem nn K AN e) {c : Nat} (c1 : 1 ≤ c) (c2 : c < nn) {n : Nat} (hn : n < 2 ^ 32) {Q : W → St σ → Prop} (hk : ∀ y r, Sme x y → (r ≠ 0 → (K c).2 = .str ([114, 101, 99, 95] ++ ((digR n).map fun d => UInt8.ofNat (48 + d)).reverse)) → Q r y) :
    wp (Nm.l_ix_name_rec_n C (nw c) (nw n)) Q X x := by
  have n1 := T.n1; have e2 := T.e2
  have ea := nmr_nat (i := c) (by omega)
  have d1 : C.dom (nmr c) = true := hA _ (by omega) (by omega) (by omega)
  have d2 : C.dom (nmr c + 8) = true := hA _ (by omega) (by omega) (by omega)
  have pr := T.pr c c1 c2
  have ca := T.at_ c c1 c2
  have lc : ∀ l, (K c).2 = .str l → l.length < 2 ^ 32 := fun l q => by rw [q] at ca; have := ca.1; omega
  obtain ⟨w0, -⟩ := nameW0 (pre := (K c).1) (c := (K c).2) (by omega) lc
  have no : ∀ y : St σ, Sme x y → Q 0 y := fun y h => hk y _ h fun c => absurd rfl c
  dsimp only [Nm.l_ix_name_rec_n]
  refine wp_ev (a := x.mem (nmr c)) (ld64_dom d1) ?_
  rw [T.w0 c c1 c2, w0]
  refine wp_ite (fun _ => wp_pure (no x (.rfl' _))) fun h0 => ?_
  obtain ⟨l, el⟩ : ∃ l, (K c).2 = .str l := by
    generalize (K c).2 = k at h0
    cases k with
    | str l => exact ⟨l, rfl⟩
    | num _ => exact absurd rfl h0
  have al := T.al c c1 c2 l el
  rw [el] at ca
  obtain ⟨l30, a1, a2, a3⟩ := ca
  generalize nmW0 (K c).1 (K c).2 = w0' at *
  rw [el]
  show wp (ite (nw l.length < 5) _ _) _ _ _
  refine wp_ite (fun _ => wp_pure (no x (.rfl' _))) fun h5 => ?_
  have l5 : 5 ≤ l.length := by
    refine Classical.byContradiction fun h => h5 ?_
    rw [BitVec.lt_def, nw64 (by omega)]; show l.length < 5; omega
  refine wp_ev (a := x.mem (nmr c + 8)) (ld64_dom d2) ?_
  rw [T.w1 c c1 c2]
  have aA : (nw (AN c) : W).toNat = AN c := nw64 (by omega)
  have dA : C.dom (nw (AN c)) = true := hA _ (by omega) (by omega) (by omega)
  obtain ⟨v, hv⟩ : ∃ v, ld32 C x.mem (nw (AN c)) = some v := ⟨_, by rw [ld32_eq C x.mem (by omega), align8_lo (by omega), ite_eq_left dA]⟩
  have h4 := ld32_four (by omega) (by omega) dA hv
  refine wp_ev hv (wp_ite (fun _ => wp_pure (no x (.rfl' _))) fun hv4 => ?_)
  have hv4 : v.toNat = 1600349554 := by rw [Decidable.not_not.mp hv4]; rfl
  have bt : ∀ k (h : k < l.length), Bt x.mem (nw (AN c)) k = l[k].toNat := fun k h => by have := a3 k h; rwa [Nat.zero_add] at this
  have hd4 : l.take 4 = [114, 101, 99, 95] := by
    rw [hv4, bt 0 (by omega), bt 1 (by omega), bt 2 (by omega), bt 3 (by omega)] at h4
    have q0 := UInt8.toNat_lt (l[0]'(by omega)); have q1 := UInt8.toNat_lt (l[1]'(by omega)); have q2 := UInt8.toNat_lt (l[2]'(by omega)); have q3 := UInt8.toNat_lt (l[3]'(by omega))
    refine List.ext_getElem (by rw [List.length_take]; show min 4 _ = 4; omega) fun k k1 k2 => ?_
    rw [List.getElem_take]
    have k2 : k < 4 := k2
    match k, k2 with
    | 0, _ => exact UInt8.toNat_inj.1 (show (l[0]'(by omega)).toNat = 114 by omega)
    | 1, _ => exact UInt8.toNat_inj.1 (show (l[1]'(by omega)).toNat = 101 by omega)
    | 2, _ => exact UInt8.toNat_inj.1 (show (l[2]'(by omega)).toNat = 99 by omega)
    | 3, _ => exact UInt8.toNat_inj.1 (show (l[3]'(by omega)).toNat = 95 by omega)
  -- the digits, from the end
  refine wp_retS (wp_seqS (wp_while (fun vs y => ∃ i u M, vs = [nw i, nw (AN c), nw l.length, w0', nw c, nw u] ∧ Sme x y ∧ u < 2 ^ 32 ∧ digR n = M ++ digR u ∧ M.length + i = l.length ∧ ∀ k (h : k < M.length), l[l.length - 1 - k]? = some (UInt8.ofNat (48 + M[k]))) ?_
    ⟨l.length, n, [], rfl, .rfl' _, hn, rfl, Nat.zero_add _, fun k h => absurd h (Nat.not_lt_zero _)⟩))
  rintro _ y ⟨i, u, M, rfl, sm, hu, hM, hi, hb⟩
  refine ⟨1, rfl, fun z => absurd z (by decide), fun _ => ?_⟩
  refine wp_ite (fun _ => wp_pure (no y.dec sm.dec)) fun i4 => ?_
  have i4 : 4 < i := by
    refine Classical.byContradiction fun h => i4 ?_
    show nw i ≤ 4
    rw [BitVec.le_def, nw64 (by omega)]; show i ≤ 4; omega
  refine wp_popS (wp_seqS (wp_while (fun vs z => ∃ a b, a + 10 * b = u ∧ vs = [nw a, nw b, nw (i - 1), nw (AN c), nw l.length, w0', nw c, nw u] ∧ Sme x z) ?_ ⟨u, 0, rfl, ?_, sm.dec⟩))
  rotate_left
  · show [nw u, 0, nw i - 1, nw (AN c), nw l.length, w0', nw c, nw u] = _
    rw [show nw i - 1 = nw (i - 1) from nwS (a := i) (b := 1) (by omega)]; rfl
  rintro _ z ⟨a, b, hab, rfl, sz⟩
  refine ⟨if 10 ≤ a then 1 else 0, by
    show some (if (10 : W) ≤ nw a then (1 : W) else 0) = _
    have : ((10 : W) ≤ nw a) = (10 ≤ a) := by rw [BitVec.le_def, nw64 (by omega)]; rfl
    simp only [this], fun q => ?_, fun q => ?_⟩
  rotate_left
  · have h10 : 10 ≤ a := Decidable.byContradiction fun c => q (ite_eq_right c)
    refine wp_pure ⟨a - 10, b + 1, by omega, ?_, sz.dec⟩
    show [nw a - 10, nw b + 1, _, _, _, _, _, _] = _
    rw [show nw a - 10 = nw (a - 10) from nwS h10, show nw b + 1 = nw (b + 1) by rw [← nwA]; rfl]
  have h10 : a < 10 := Decidable.byContradiction fun h => by rw [ite_eq_left (by omega)] at q; exact absurd q (by decide)
  have ap : (nw (AN c) + nw (i - 1) : W).toNat = AN c + (i - 1) := by rw [BitVec.toNat_add, aA, nw64 (by omega)]; omega
  have ag := align8_toNat (nw (AN c) + nw (i - 1))
  have hil : i - 1 < l.length := by omega
  have hvb : ld8 C z.mem (nw (AN c) + nw (i - 1)) = some (nw l[i - 1].toNat) := by
    rw [ld8_bt z.mem (hA _ (by omega) (by omega) (by omega)), sz.1, bt _ hil]
  show wp _ _ _ _
  refine wp_ev (by exact hvb) (wp_ite (fun _ => wp_pure (no z sz)) fun ne => ?_)
  have ne : nw l[i - 1].toNat = nw (48 + a) := (Decidable.not_not.mp ne).trans (nwA 48 a)
  have be : l[i - 1] = UInt8.ofNat (48 + a) := by
    have b1 := UInt8.toNat_lt l[i - 1]
    have := nw_inj (by omega) (by omega) ne
    refine UInt8.toNat_inj.1 (this.trans ?_)
    rw [UInt8.toNat_ofNat']; omega
  have hb' : ∀ k (h : k < (M ++ [a]).length), l[l.length - 1 - k]? = some (UInt8.ofNat (48 + (M ++ [a])[k])) := fun k h => by
    rw [List.length_append, List.length_singleton] at h
    by_cases q : k < M.length
    · rw [List.getElem_append_left q]; exact hb k q
    · obtain rfl : k = M.length := by omega
      rw [List.getElem_concat_length rfl, show l.length - 1 - M.length = i - 1 by omega, List.getElem?_eq_getElem hil, be]
  refine wp_ite (fun q0 => wp_pure ?_) fun q0 => wp_pure ?_
  · have q0 : b = 0 := nw_inj (i := b) (n := 0) (by omega) (by decide) q0
    have hd : digR n = M ++ [a] := by rw [hM, digR_lt (by omega), show u = a by omega]
    refine show wp (PM.pure (SR.retv (if nw (i - 1) = 4 then 1 else 0))) (retQ Q) X z from wp_pure ?_
    show Q (if nw (i - 1) = 4 then 1 else 0) z
    refine hk z _ sz fun h => ?_
    have h5 : i - 1 = 4 := by
      refine nw_inj (i := i - 1) (n := 4) (by omega) (by decide) (Classical.byContradiction fun c => h ?_)
      exact ite_eq_right c
    rw [el, ← List.take_append_drop 4 l, hd4, hd]
    refine congrArg (fun q => Cmpt.str ([114, 101, 99, 95] ++ q)) (List.ext_getElem ?_ fun k k1 k2 => ?_)
    · rw [List.length_drop, List.length_reverse, List.length_map, List.length_append, List.length_singleton]; omega
    · rw [List.length_drop] at k1
      rw [List.getElem_drop, List.getElem_reverse, List.getElem_map]
      have := hb' ((M ++ [a]).length - 1 - k) (by rw [List.length_append, List.length_singleton]; omega)
      rw [show l.length - 1 - ((M ++ [a]).length - 1 - k) = 4 + k by rw [List.length_append, List.length_singleton]; omega, List.getElem?_eq_getElem (by omega)] at this
      rw [Option.some.inj this]
      simp only [List.length_map]
  · have hb0 : b ≠ 0 := fun h => q0 (by subst h; rfl)
    have hd : digR n = (M ++ [a]) ++ digR b := by rw [hM, digR_ge (by omega), show u % 10 = a by omega, show u / 10 = b by omega, List.append_assoc]; rfl
    exact ⟨i - 1, b, M ++ [a], rfl, sz, by omega, hd, by rw [List.length_append, List.length_singleton]; omega, hb'⟩

end ConPanqueque.Lift.Txt
#print axioms ConPanqueque.Lift.Txt.nameIsR_wp
#print axioms ConPanqueque.Lift.Txt.nameRecN_wp
