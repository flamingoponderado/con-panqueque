import ConPanqueque.Lift.Trial.ExTab
import ConPanqueque.Lift.Trial.VdVal
import ConPanqueque.Lift.Trial.RdLines

/-!
# Trial: the functions that the checks of a block call

**`vdK_of`**, **`mnK_of`**: the telescopes' lengths and the prefix of `T.rec`, read from the nodes and from the names' table, are what `ind_validate` and `VdOk.valid` ask.
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front ConPanqueque.Lift.Nd
open ConLeche ConLeche.Frontend
open NM.L2 (Atoms)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop} {A : Atoms} {B : Nat} {x : St σ}

/-! ### Telescopes -/

theorem pi_lt {m : W → W} {w : W} {t : Expr} (h : Den C m A B w t) : indPiTeleLen t ≤ w.toNat := by
  induction h with
  | pi r o1 o2 _ _ _ i2 => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt i2 o2)
  | _ => exact Nat.zero_le _

theorem piSort_len : ∀ {t : Expr} {n : Nat}, t.piSortTeleLen? = some n → n = indPiTeleLen t
  | .forallE _ b, n, h => by
    rw [Expr.piSortTeleLen?] at h
    obtain ⟨k, e, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [piSort_len e]; rfl
  | .sort _, n, h => by cases h; rfl

/-- The loop of both functions. -/
theorem piLoop_wp {w : W} {t : Expr} (h : Den C x.mem A B w t) {k : List W → PM σ SR} {Q : SR → St σ → Prop}
    (hk : ∀ w' t' (y : St σ) kd a b c, Sme x y → Row C y.mem B w' kd a b c → kd ≤ 13 → kd ≠ 6 → View A (Den C y.mem A B) w' a b c kd t' → (∀ n, t.piSortTeleLen? = some n → t'.piSortTeleLen? = some 0) → wp (k [nw (indPiTeleLen t), w']) Q X y) :
    wp ((PM.while (fun x1 x2 => (ld8 C x2.mem (x1.getD 1 0 <<< (4 : Nat) + 12)).bind fun x => some (if x = 6 then 1 else 0))
      (fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 1 0 <<< (4 : Nat) + 4)) fun v => PM.pure (SR.norm ((x.set 0 (x.getD 0 0 + 1)).set 1 v))) [0, w]).seqS k) Q X x := by
  refine wp_seqS (wp_while (fun vs y => ∃ j w' t', vs = [nw j, w'] ∧ Sme x y ∧ Den C y.mem A B w' t' ∧ j + indPiTeleLen t' = indPiTeleLen t ∧ (∀ n, t.piSortTeleLen? = some n → ∃ n', t'.piSortTeleLen? = some n')) ?_ ⟨0, w, t, rfl, .rfl' _, h, Nat.zero_add _, fun n e => ⟨n, e⟩⟩)
  rintro _ y ⟨j, w', t', rfl, sm, d, e, hs⟩
  obtain ⟨kd, a, b, c, r, k13, v⟩ := d.view
  refine ⟨if nw kd = 6 then 1 else 0, by show (ld8 C y.mem (w' <<< (4 : Nat) + 12)).bind _ = _; rw [r.tg]; rfl, fun z => ?_, fun z => ?_⟩
  · have n6 : kd ≠ 6 := fun c => by rw [c] at z; exact absurd z (by decide)
    have z0 : indPiTeleLen t' = 0 := by cases v <;> first | rfl | exact absurd rfl n6
    have := hk w' t' y kd a b c sm r k13 n6 v fun n en => by
      obtain ⟨n', e'⟩ := hs n en
      have := piSort_len e'
      rw [e', this, z0]
    rw [z0, Nat.add_zero] at e
    rw [← e] at this
    exact this
  · have n6 : kd = 6 := Decidable.byContradiction fun c => by
      have : nw kd ≠ 6 := fun q => c (nw_inj (by omega) (by decide) q)
      rw [ite_eq_right this] at z; exact z rfl
    subst n6
    cases v with
    | lit q _ q2 => omega
    | pi o1 o2 d1 d2 =>
      refine wp_ev (by exact r.b) (wp_pure ?_)
      refine ⟨j + 1, b, _, congrArg (fun q => [q, b]) (nw_succ j), sm.dec, d2, ?_, fun n en => ?_⟩
      · rw [← e]; show _ = j + (indPiTeleLen _ + 1); omega
      · obtain ⟨n', e'⟩ := hs n en
        rw [Expr.piSortTeleLen?] at e'
        obtain ⟨q, e2, -⟩ := Option.map_eq_some_iff.mp e'
        exact ⟨q, e2⟩

theorem piCount_wp {w : W} {t : Expr} (h : Den C x.mem A B w t) {Q : W → St σ → Prop} (hk : ∀ y, Sme x y → Q (nw (indPiTeleLen t)) y) : wp (Nm.l_ix_pi_count C w) Q X x := by
  dsimp only [Nm.l_ix_pi_count]
  exact wp_retS (piLoop_wp h fun w' t' y kd a b c sm _ _ _ _ _ => wp_pure (hk y sm))

theorem piSort_wp {w : W} {t : Expr} (h : Den C x.mem A B w t) {Q : W → St σ → Prop} (hk : ∀ y r, Sme x y → (∀ n, t.piSortTeleLen? = some n → n < 2 ^ 32 ∧ r = nw (n + 1)) → Q r y) : wp (Nm.l_ix_pi_sort_len C w) Q X x := by
  dsimp only [Nm.l_ix_pi_sort_len]
  refine wp_retS (piLoop_wp h fun w' t' y kd a b c sm r k13 _ v hs => wp_ev (by exact r.tg) (wp_ite (fun c2 => wp_pure ?_) fun c2 => wp_pure ?_))
  · exact hk y _ sm fun n en => by
      have e := piSort_len en
      have l := pi_lt h
      obtain ⟨_, _, _, _, rw0, -⟩ := h.view
      have hi := rw0.hi
      exact ⟨by omega, by rw [e, ← nw_succ]; rfl⟩
  · exact hk y _ sm fun n en => by
      have := hs n en
      cases v <;> first
        | exact absurd rfl c2
        | exact absurd this (by simp [Expr.piSortTeleLen?])

/-! ### Names -/

/-- The bytes of `rec`. -/
def recB : List UInt8 := [114, 101, 99]

theorem recB_w : ∀ j : Fin 3, nw (recB[j.1]'j.2).toNat = (6514034 : W) >>> (nw j.1 <<< (3 : Nat)).toNat &&& 255 := by decide

theorem nameW0 {pre : Nat} {c : Cmpt} (h : pre < 2 ^ 32) (hc : ∀ l, c = .str l → l.length < 2 ^ 32) : nmW0 pre c >>> (32 : Nat) = c.lenW ∧ nmW0 pre c &&& 4294967295 = nw pre := by
  have hl : c.lenW.toNat < 2 ^ 32 := by
    cases c with
    | str l => have := hc l rfl; show (nw l.length).toNat < _; rw [nw64 (by omega)]; exact this
    | num _ => exact (by decide : (4294967295 : W).toNat < 2 ^ 32)
  have e := nmW0_nat h hc
  refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_⟩
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, e]; omega
  · rw [BitVec.toNat_and, show (4294967295 : W).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, e, nw64 (by omega)]; omega

section
variable {nn e : Nat} {K : Nat → Nat × Cmpt} {AN : Nat → Nat}

theorem nameIs_wp (hA : DomAll C) (T : NmQ x.mem nn K AN e) {c : Nat} (c1 : 1 ≤ c) (c2 : c < nn) {Q : W → St σ → Prop} (hk : ∀ y r, Sme x y → (r = 0 → ∀ q, K c ≠ (q, .str recB)) → Q r y) : wp (Nm.l_ix_name_is C (nw c) 3 6514034) Q X x := by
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
  refine wp_ite (fun h3 => wp_pure (hk x _ (.rfl' _) fun _ q hq => h3 ?_)) fun h3 => ?_
  · rw [w0, hq]; rfl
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
  refine wp_retS (wp_seqS (wp_while (fun vs y => ∃ j, j ≤ 3 ∧ vs = [nw j, nw (AN c), nmW0 (K c).1 (K c).2, nw c, 3, 6514034] ∧ Sme x y) ?_ ⟨0, by decide, rfl, .rfl' _⟩))
  rintro _ y ⟨j, hj, rfl, sm⟩
  refine ⟨if j < 3 then 1 else 0, by
    show some (if nw j < 3 then (1 : W) else 0) = _
    have : (nw j < 3) = (j < 3) := by rw [BitVec.lt_def, nw64 (by omega)]; rfl
    simp only [this], fun _ => wp_pure (hk y _ sm fun c => absurd c (by decide)), fun z => ?_⟩
  have j3 : j < 3 := Decidable.byContradiction fun c => z (ite_eq_right c)
  have ap : (nw (AN c) + nw j : W).toNat = AN c + j := by rw [BitVec.toNat_add, nw64 (by omega), nw64 (by omega)]; omega
  have ag := align8_toNat (nw (AN c) + nw j)
  have hv : ld8 C y.mem (nw (AN c) + nw j) = some (nw l[j].toNat) := by
    rw [ld8_bt y.mem (hA _ (by omega) (by omega) (by omega)), sm.1]
    have := a3 j (by omega)
    rw [Nat.zero_add] at this
    rw [this]
  refine wp_ev (by exact hv) (wp_ite (fun _ => wp_ite (fun ne => wp_pure ?_) fun _ => wp_pure ?_) fun c => absurd ?_ c)
  · show Q 0 y.dec
    refine hk y.dec _ sm.dec fun _ q hq => ne ?_
    have hl : l = recB := by
      have := congrArg Prod.snd hq
      rw [el] at this
      exact Cmpt.str.inj this
    subst hl
    exact recB_w ⟨j, j3⟩
  · exact ⟨j + 1, j3, congrArg (fun q => [q, nw (AN c), nmW0 (K c).1 (K c).2, nw c, 3, 6514034]) (nw_succ j), sm.dec⟩
  · show (nw j <<< (3 : Nat)).toNat < 64
    rw [shl_nat, nw64 (by omega)]; omega

theorem namePre_wp (hA : DomAll C) {c : Nat} (c2 : c < 2 ^ 27) {Q : W → St σ → Prop} (hk : ∀ r, (NmQ x.mem nn K AN e → 1 ≤ c → c < nn → r = nw (K c).1) → Q r x) : wp (Nm.l_ix_name_prefix C (nw c)) Q X x := by
  have ea := nmr_nat (i := c) (by omega)
  have d1 : C.dom (nmr c) = true := hA _ (by omega) (by omega) (by omega)
  dsimp only [Nm.l_ix_name_prefix]
  refine wp_ev (a := x.mem (nmr c)) (ld64_dom d1) (wp_pure (hk _ fun T c1 c2 => ?_))
  have n1 := T.n1
  have pr := T.pr c c1 c2
  have ca := T.at_ c c1 c2
  rw [T.w0 c c1 c2]
  exact (nameW0 (by omega) fun l q => by rw [q] at ca; have := ca.1; omega).2

open Classical in
/-- The prefix of a name that ends in `rec`. -/
noncomputable def recOf (C : Ctx) (m0 : W → W) (nn : Nat) (K : Nat → Nat × Cmpt) (u : Nat) : Option W :=
  if h : ∃ q c, NidR C m0 u (nw c) ∧ 1 ≤ c ∧ c < nn ∧ K c = (q, .str recB) then some (nw h.choose) else none

theorem recOf_some {m0 : W → W} (h1 : nn ≤ 2 ^ 27) {u c q : Nat} (hu : NidR C m0 u (nw c)) (c1 : 1 ≤ c) (c2 : c < nn) (hk : K c = (q, .str recB)) : recOf C m0 nn K u = some (nw q) := by
  have h : ∃ q c, NidR C m0 u (nw c) ∧ 1 ≤ c ∧ c < nn ∧ K c = (q, .str recB) := ⟨q, c, hu, c1, c2, hk⟩
  unfold recOf; rw [dite_eq_left h]
  obtain ⟨c', b1, b2, b3, b4⟩ := h.choose_spec
  obtain rfl : c = c' := nw_inj (by omega) (by omega) (hu.eq b1)
  rw [hk] at b4
  rw [← (Prod.mk.inj b4).1]

theorem recOf_ex {m0 : W → W} {u : Nat} {v : W} (h : recOf C m0 nn K u = some v) : ∃ q c, NidR C m0 u (nw c) ∧ 1 ≤ c ∧ c < nn ∧ K c = (q, .str recB) ∧ v = nw q := by
  unfold recOf at h
  split at h
  · next h' =>
    obtain ⟨c', b1, b2, b3, b4⟩ := h'.choose_spec
    exact ⟨_, c', b1, b2, b3, b4, (Option.some.inj h).symm⟩
  · exact absurd h (by simp)

/-- How an expression is looked up. -/
def ExD (C : Ctx) (m : W → W) (A : Atoms) (B : Nat) (ex : Nat → Frontend.M Expr) (i : Nat) (w : W) : Prop := ∃ t, Den C m A B w t ∧ ex i = .ok t

/-- **What is known of the names**: the table, what its ids mean, and the names of the stream. -/
structure NmK (C : Ctx) (m : W → W) (nn : Nat) (K : Nat → Nat × Cmpt) (AN : Nat → Nat) (e : Nat) (f : Nat → Name) (nm : Nat → Frontend.M Name) : Prop where
  tab : NmQ m nn K AN e
  d : NmD K nn f
  inj : ∀ i j, f i = f j → i = j
  nm : ∀ u w, NidR C m u w → ∃ c, w = nw c ∧ c < nn ∧ nm u = .ok (f c)

variable {F : W → Prop} {s : St σ} {f : Nat → Name} {nm : Nat → Frontend.M Name} {ex : Nat → Frontend.M Expr}

/-- **The called functions compute what the checks use.** -/
theorem vdK_of (hA : DomAll C) (hX : ∀ s, X (ConPanqueque.Lift.nm [69, 114, 114]) 14 s) (N : NmK C s.mem nn K AN e f nm) (hF : ∀ q, F q → ¬ NmOwn q ∧ ¬ (2 ^ 35 ≤ q.toNat ∧ q.toNat < 2 ^ 36)) :
    VdK C X F s (ExD C s.mem A B ex) (fun i => indPiTeleLen (ge ex i)) (fun i => (ge ex i).piSortTeleLen?) (recOf C s.mem nn K) := by
  have den : ∀ {i : Nat} {w : W} {x : St σ}, ExD C s.mem A B ex i w → FF F s x → Den C x.mem A B w (ge ex i) := fun ⟨t, d, e⟩ h => by
    unfold ge; rw [e]
    exact den_mem (fun q a b => h.same q fun c => (hF q c).2 ⟨a, b⟩) d
  have tab : ∀ {x : St σ}, FF F s x → NmQ x.mem nn K AN e := fun h => N.tab.frame fun q q1 q2 => h.same q fun c => (hF q c).1 (.inr (.inr (.inr ⟨q1, q2⟩)))
  have n1 := N.tab.n1
  refine ⟨hX, fun i w x Q h hf => ?_, fun i w x Q h hf hq => ?_, fun u w x Q h w0 hf hq => ?_, fun u w x Q h hf hq => ?_⟩
  · have d := den h hf
    refine ⟨?_, fun hq => piCount_wp d hq⟩
    obtain ⟨_, _, _, _, r, -⟩ := d.view
    exact Nat.lt_of_le_of_lt (pi_lt d) r.hi
  · exact piSort_wp (den h hf) hq
  · obtain ⟨c, rfl, c2, -⟩ := N.nm u w h
    have c1 : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr fun c => w0 (by rw [c]; rfl)
    refine nameIs_wp hA (tab hf) c1 c2 fun y r sm hr => hq y r sm fun r0 => ?_
    cases hv : recOf C s.mem nn K u with
    | none => rfl
    | some v =>
      obtain ⟨q, c', b1, b2, b3, b4, -⟩ := recOf_ex hv
      obtain rfl : c = c' := nw_inj (by omega) (by omega) (h.eq b1)
      exact absurd b4 (hr r0 q)
  · obtain ⟨c, rfl, c2, -⟩ := N.nm u w h
    refine namePre_wp hA (nn := nn) (K := K) (AN := AN) (e := e) (by omega) fun r hr => hq x r (.rfl' _) fun v hv => ?_
    obtain ⟨q, c', b1, b2, b3, b4, rfl⟩ := recOf_ex hv
    obtain rfl : c = c' := nw_inj (by omega) (by omega) (h.eq b1)
    rw [hr (tab hf) b2 c2, b4]

/-- **And that is what con-leche uses.** -/
theorem mnK_of (N : NmK C s.mem nn K AN e f nm) :
    MnK C s.mem (ExD C s.mem A B ex) nm ex (fun w => f w.toNat) (fun i => indPiTeleLen (ge ex i)) (fun i => (ge ex i).piSortTeleLen?) (recOf C s.mem nn K) := by
  have n1 := N.tab.n1
  refine ⟨fun u w h => ?_, fun w w' _ _ e => BitVec.eq_of_toNat_eq (N.inj _ _ e), fun u w h => ?_, fun i w ⟨t, d, e⟩ => ?_, fun u w T h hT => ?_⟩
  · obtain ⟨c, rfl, c2, e⟩ := N.nm u w h
    rw [nw64 (by omega)]; exact e
  · obtain ⟨c, rfl, c2, e⟩ := N.nm u w h
    rw [nw64 (by omega)]; omega
  · unfold ge; rw [e]; exact ⟨t, rfl, rfl, rfl⟩
  · obtain ⟨c, rfl, c2, e⟩ := N.nm u w h
    have hT : f c = .str T "rec" := by rw [← hT, nw64 (by omega)]
    have c0 : c ≠ 0 := fun c0 => by obtain ⟨v, hv⟩ := N.d.z0; rw [c0, hv] at hT; exact nomatch hT
    have c1' : c ≠ 1 := fun c0 => by rw [c0, N.d.z] at hT; exact nomatch hT
    have c1 : 1 ≤ c := by omega
    obtain ⟨p1, p2⟩ := N.d.st c (by omega) c2
    obtain ⟨e1, e2⟩ := p2.inj (c' := .str recB) (p' := T) ⟨"rec", by decide, hT⟩
    have p1' : (K c).1 < 2 ^ 27 := by omega
    refine ⟨nw (K c).1, recOf_some n1 h c1 c2 (Prod.ext rfl e2), ?_, ?_⟩ <;> rw [nw64 (by omega)]
    · omega
    · exact e1
end
end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.vdK_of
#print axioms ConPanqueque.Lift.Txt.mnK_of
