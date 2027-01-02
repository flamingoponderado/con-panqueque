import ConPanqueque.Lift.Checker.LnFind
import ConPanqueque.Lift.Checker.Nx

/-!
# the words of a node built in line, step by step

**`Mid`**: the memory once the slot, the counters, the reader's entry and the two words of the node are written.  **`Mid.done`**: with the mask and the parameter set, the node is there (`LnPost`).
-/

namespace ConPanqueque.Lift.Nd
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Front ConPanqueque.Lift.Lvl
open ConLeche
open NM.L2 (Atoms)

variable {σ : Type}

/-- The word of the expression line `i`. -/
def xiA (i : Nat) : W := 108447924224 + nw i <<< (2 : Nat)

theorem xiA_nat {i : Nat} (h : i < 2 ^ 30) : (xiA i).toNat = 108447924224 + 4 * i := by
  have e : (108447924224 : W).toNat = 108447924224 := rfl
  unfold xiA; rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq, e]; omega

/-- **The counter after the number `i`**, and the word that corrects the number of the line in messages. -/
structure Xn (m m' : W → W) (i : Nat) : Prop where
  cnt : ∀ N, N < 2 ^ 32 → m 68719483136 = nw N → m' 68719483136 = nw (nxN N i)
  out : ∀ q, q ≠ 68719483136 → q ≠ 68719483184 → m' q = m q

/-- **The reader has the node `w` for its line `i`.**  (The count of the lines that met an existing node, the start of the line and the correction of its number are free.) -/
structure LnX (C : Ctx) (m m' : W → W) (i : Nat) (w : W) : Prop where
  xi : ∀ j, j < 2 ^ 30 → ld32 C m' (xiA j) = if j = i then some w else ld32 C m (xiA j)
  nie : ∀ N, N < 2 ^ 32 → m 68719483136 = nw N → m' 68719483136 = nw (nxN N i)
  rest : ∀ q, Prs q → ¬ (108447924224 ≤ q.toNat ∧ q.toNat < 112742891520) → q ≠ 68719483136 → q ≠ 68719483184 → q ≠ 68719483192 → q ≠ 68719483496 → m' q = m q

/-- **After the line `i` whose expression is `t`.** -/
def LnPost (C : Ctx) (A : Atoms) (env : Env) (cnt : Nat) (ps : Nat → List W) (n P : Nat) (k : Nat) (a b c : W) (t : Expr) (i : Nat) (s s' : St σ) : Prop :=
  ∃ w m0 κ, PrF s.mem m0 ∧ MkPost C A env cnt ps n P k a b c t ⟨m0, κ, s.ffi⟩ w s' ∧ LnX C s.mem s'.mem i w

/-- The words so far. -/
structure Mid (C : Ctx) (m m' : W → W) (sl : Nat → W) (cnt : Nat) (hn : Nat) (ky : W × W) (ix i : Nat) (k : Nat) (a b c' fl : W) (r : Nat) : Prop where
  fr : ∀ q, ¬ InT q → q.toNat ≠ 68719476744 → ¬ Prs q → ¬ (2 ^ 31 + 16 * cnt ≤ q.toNat ∧ q.toNat < 2 ^ 31 + 16 * cnt + 16) → m' q = m q
  sl : ∀ j, j < 2 ^ 29 → ld32 C m' (slA j) = some (if j = path ky hn ix then enc cnt ky else sl j)
  nd : m' 68719476744 = nw (2 ^ 31 + 16 * cnt + 16)
  w0 : m' (nw (2 ^ 31 + 16 * cnt)) = a ||| b <<< (32 : Nat)
  w1 : m' (w1A (nw (2 ^ 31 + 16 * cnt))) = c' ||| nw k <<< (32 : Nat) ||| fl <<< (40 : Nat) ||| nw r <<< (48 : Nat)
  x : LnX C m m' i (nw (2 ^ 31 + 16 * cnt))

section
variable {C : Ctx} {s s1 s2 s3 : St σ} {A : Atoms} {env : Env} {cnt : Nat} {ps ps' : Nat → List W} {n P n' P' : Nat} {sl : Nat → W} {hn : Nat}

open Classical in
/-- **The node is there.** -/
theorem Mid.done (hA : DomAll C) (h : NdM C s.mem A env cnt ps n P sl hn) (hr : cnt < limF hn) {k : Nat} {a b c c' fl M Fr : W} {r ix i q : Nat} {t : Expr} (hk : k ≤ 13) (hk9 : k ≠ 9) (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) (hc : c.toNat < 2 ^ 32)
    (hc' : c'.toNat < 2 ^ 32) (hf8 : fl.toNat < 8) (hv : View A (Den C s.mem A (2 ^ 31 + 16 * cnt)) (nw (2 ^ 31 + 16 * cnt)) a b c k t) (hch : Ch C s.mem k a c c')
    (i1 : ∀ i', i' < ix → sl (path (mkey k a b c) hn i') ≠ 0) (i2 : sl (path (mkey k a b c) hn ix) = 0) (i3 : ∀ i, 0 < i → i < cnt → keyOf s.mem i ≠ mkey k a b c)
    (hm : Mid C s.mem s1.mem sl cnt hn (mkey k a b c) ix i k a b c' fl r) (hφ : SameF s.ffi s1.ffi) (hM : MRes C (nw (2 ^ 31 + 16 * cnt)) M Fr s1 s2) (hP : PuRes C ps n P s2 s3 ps' n' P') (hq : q < n')
    (hval : NVal A env (ps' q) t fl r M Fr) :
    ∃ m6, st32 C s3.mem (psA (nw (2 ^ 31 + 16 * cnt))) (nw q) = some m6 ∧ ∀ κ, LnPost C A env cnt ps n P k a b c t i s ⟨m6, κ, s3.ffi⟩ := by
  have hc27 : cnt < 117440512 := by unfold limF at hr; have := h.t.hn28; split at hr <;> omega
  have hNB : (nw (2 ^ 31 + 16 * cnt)).toNat = 2 ^ 31 + 16 * cnt := nw_toNat (by omega)
  have hrr : r ≤ 65535 := by rw [hval.rng]; exact NM.rng_le t
  have hcap := hP.sets.cap
  have hw0 := hm.w0; have hw1 := hm.w1; have hx := hm.x
  generalize hN : nw (2 ^ 31 + 16 * cnt) = N at *
  have pB := psA_nat (N := N) (by omega)
  have mB := mk_ad (N := N) (by omega) (by omega)
  obtain ⟨m6, e1, e2, e3, e4⟩ := st32_frame (C := C) (m := s3.mem) (a := psA N) (nw q) (by omega) (hA _ (by have := align8_toNat (psA N); omega) (by have := align8_toNat (psA N); omega) (by have := align8_toNat (psA N); omega))
  refine ⟨m6, e1, fun κ => ?_⟩
  have pal := align8_toNat (psA N); have mal := align8_toNat (N >>> (2 : Nat) + 536870912)
  have wm1 : WmN s1.mem := by
    have w := h.e.wm; unfold WmN at w ⊢
    rw [hm.fr _ (by unfold InT; decide) (by decide) (by unfold Prs; decide) (by rw [show (68719476840 : W).toNat = 68719476840 from rfl]; omega)]; exact w
  -- the last steps leave the rest
  have f3 : ∀ q : W, ¬ PuOwn q → q.toNat ≠ (536870912 + (2 ^ 31 + 16 * cnt) / 4) / 8 * 8 → q.toNat ≠ 68719476840 → ¬ ((140660178944 ≤ q.toNat ∧ q.toNat < 142807662592) ∨ (264140488704 ≤ q.toNat ∧ q.toNat < 265214230528)) → q.toNat ≠ (118648471552 + (2 ^ 31 + 16 * cnt) / 4) / 8 * 8 → m6 q = s1.mem q := fun q a1 a2 a3 a4 a5 => by
    rw [e4 q (ne_of_toNat (by omega)), hP.fr q a1]
    refine hM.fr q (ne_of_toNat (by omega)) (fun x => a3 (by rw [x]; rfl)) fun k' _ k2 => ⟨fun x => a4 (.inl (by rw [x, wA_nat k2]; omega)), fun x => a4 (.inr ?_)⟩
    have u1 := fA_nat k2; have u2 := align8_toNat (fA k'); rw [x]; omega
  have f6 : ∀ q : W, ¬ ((68719482944 ≤ q.toNat ∧ q.toNat < 68719483008) ∨ q.toNat = 68719483208 ∨ q.toNat = 68719483216 ∨ q.toNat = 68719483400) → ¬ ((123480309760 ≤ q.toNat ∧ q.toNat < 142807662592) ∨ (264140488704 ≤ q.toNat ∧ q.toNat < 265214230528)) → ¬ (176898965504 ≤ q.toNat ∧ q.toNat < 176901062656) →
      ¬ (119185342464 ≤ q.toNat ∧ q.toNat < 119722213376) → ¬ (1073741824 ≤ q.toNat ∧ q.toNat < 1543503872) → q.toNat ≠ 68719476840 → m6 q = s1.mem q := fun q a1 a2 a3 a4 a5 a6 =>
    f3 q (fun c => by have := c.num; omega) (by omega) a6 (by omega) (by omega)
  have aw := w1A_toNat (N := N) (by omega)
  have nd6 : m6 68719476744 = nw (2 ^ 31 + 16 * cnt + 16) := (f6 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hm.nd
  have w06 := (f6 N (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hw0
  have w16 := (f6 (w1A N) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hw1
  obtain ⟨hrow, r2, w, r3, r4⟩ := row_new (C := C) (B := 2 ^ 31 + 16 * cnt + 16) hA (m := m6) (N := N) (by omega) (by omega) (by omega) (by omega) ha hb hc' hk hf8 hrr w06 w16
  have prs6 : ∀ q, Prs q → m6 q = s1.mem q := fun q hq => by unfold Prs at hq; exact f6 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨m0, hm0⟩ : ∃ m0 : W → W, m0 = fun q => if Prs q then m6 q else s.mem q := ⟨_, rfl⟩
  have pr0 : PrF s.mem m0 := fun q hq => by rw [hm0]; exact ite_eq_right hq
  have pr1 : ∀ q, Prs q → m0 q = m6 q := fun q hq => by rw [hm0]; exact ite_eq_left hq
  have h0 := h.prs hA pr0
  have k0 : ∀ i, i < cnt → keyOf m0 i = keyOf s.mem i := fun i hi => by
    have hid := nid_nat (n := i) (by omega)
    have a1 := w1A_toNat (N := nid i) (by omega)
    unfold keyOf; rw [pr0.out (by omega), pr0.out (by omega)]
  have ex3 : 0 < n' := by have := h.e.pv.sets.pos; have := hP.nn; omega
  have cN : ∀ N' : W, N'.toNat < 2 ^ 32 → N' ≠ N → N'.toNat ≠ 2 ^ 31 + 16 * cnt := fun N' _ x c => x (BitVec.eq_of_toNat_eq (c.trans hNB.symm))
  have wm6 : m6 68719476840 = s2.mem 68719476840 := by
    rw [e4 _ (ne_of_toNat (by rw [show (68719476840 : W).toNat = 68719476840 from rfl]; omega)), hP.fr _ fun c => by have := c.num; revert this; decide]
  have wm2 := hM.n
  have wmk : ∀ k', k' < 2 ^ 28 → m6 (wA k') = s2.mem (wA k') ∧ m6 (align8 (fA k')) = s2.mem (align8 (fA k')) := fun k' hk' => by
    have := wA_nat hk'; have := fA_nat hk'; have := align8_toNat (fA k')
    exact ⟨by rw [e4 _ (ne_of_toNat (by omega)), hP.fr _ fun c => by have := c.num; omega], by rw [e4 _ (ne_of_toNat (by omega)), hP.fr _ fun c => by have := c.num; omega]⟩
  have mk : ∀ N' M' F', 2 ^ 31 ≤ N'.toNat → N'.toNat < 2 ^ 32 → N'.toNat % 16 = 0 → MW C s2.mem N' M' F' → MW C m6 N' M' F' := fun N' M' F' n1 n2 na hh => by
    have a5 := mk_ad n1 n2; have a6 := align8_toNat (N' >>> (2 : Nat) + 536870912)
    refine hh.keep n2 na wm2 ?_ (by rw [wm6]; exact Nat.le_refl _) fun k' hk' => wmk k' (by unfold WmN at wm2; omega)
    rw [e4 _ (ne_of_toNat (by omega)), hP.fr _ fun c => by have := c.num; omega]
  have hrow' : Row C m6 (2 ^ 31 + 16 * cnt + 16) (nw (2 ^ 31 + 16 * cnt)) k a b c' := by rw [hN]; exact hrow
  refine ⟨N, m0, 0, pr0, ?_, ⟨fun j hj => ?_, ?_, fun q q1 q2 q3 q4 q5 q6 => (prs6 q q1).trans (hx.rest q q1 q2 q3 q4 q5 q6)⟩⟩
  · rw [← hN]
    refine MkPost.late (s := ⟨m0, 0, s.ffi⟩) (s6 := ⟨m6, κ, s3.ffi⟩) (ps2 := ps') (n2 := n') (P2 := P') hA h0 hr hk hk9 ha hb hc (view_map (hN ▸ hv) fun _ _ hd => hd.prs pr0) i1 i2 (fun i i0 hi => by rw [show keyOf m0 i = _ from k0 i hi]; exact i3 i i0 hi)
      (hφ.trans (by rw [← hM.ffi]; exact hP.ffi)) (fun q hq => ?_) (fun j hj => ?_) hP.nn hP.pp hP.ext (hP.sets.keep hA fun q hq => ?_) (hP.pun.mono (Nat.le_refl _) (fun _ _ => rfl) fun k hk => ?_) hrow' ?_ nd6 ?_ ?_ ?_ ?_
    · show m6 q = m0 q
      by_cases hp : Prs q
      · exact (pr1 q hp).symm
      · rw [pr0 q hp]
        unfold LnW at hq
        rw [f3 q (fun c => hq (.inl c)) (by omega) (by omega) (by omega) (by omega)]
        exact hm.fr q (fun c => hq (.inr (.inl c))) (by omega) hp (by omega)
    · obtain ⟨-, u⟩ := dom_sl (C := C) hA hj
      refine (ld32_congr (sl_mod j hj) (f6 _ ?_ ?_ ?_ ?_ ?_ ?_)).trans (hm.sl j hj) <;> unfold InT at u <;> omega
    · have := PuOwn.num (.inl hq); exact e4 q (ne_of_toNat (by omega))
    · have := (ceA_puown hk).1.num; exact e4 _ (ne_of_toNat (by omega))
    · refine ⟨hch.1, fun e => ?_⟩
      subst e
      obtain ⟨F, E, hF, -, -⟩ := view_bin hv ⟨by decide, by decide⟩
      obtain ⟨_, _, _, _, r', -⟩ := hF.view
      have r1 := r'.lo; have r2 := r'.hi; have r3 := r'.bd
      have a1 := w1A_toNat (N := a) (by omega)
      obtain ⟨g1, g2, g3, g4⟩ := row_same (C := C) (m := s.mem) (m' := m0) (N := a) (by omega) r'.al (pr0.out (by omega)) (pr0.out (by omega))
      obtain ⟨kt, x1, x2, x3⟩ := hch.2 rfl
      exact ⟨kt, g1.trans x1, fun x => g2.trans (x2 x), x3⟩
    · intro N' M' F' n1 n2 na n3 hh
      rw [hN] at n3
      have a5 := mk_ad n1 n2; have a6 := align8_toNat (N' >>> (2 : Nat) + 536870912)
      refine mk N' M' F' n1 n2 na (hM.old N' M' F' n1 n2 na n3 (hh.keep n2 na h0.e.wm ?_ ?_ fun k' hk' => ?_))
      · show s1.mem _ = m0 _
        rw [pr0.out (by omega)]; exact hm.fr _ (by unfold InT; omega) (by omega) (by unfold Prs; omega) (by omega)
      · show (m0 _).toNat ≤ (s1.mem _).toNat
        rw [pr0.out (by decide), hm.fr _ (by unfold InT; decide) (by decide) (by unfold Prs; decide) (by rw [show (68719476840 : W).toNat = 68719476840 from rfl]; omega)]; exact Nat.le_refl _
      · have w := h0.e.wm; unfold WmN at w
        have k28 : k' < 2 ^ 28 := by have hk' : k' < (m0 68719476840).toNat := hk'; have w : (m0 68719476840).toNat ≤ _ := w; omega
        have := wA_nat k28; have := fA_nat k28; have := align8_toNat (fA k')
        refine ⟨?_, ?_⟩ <;> show s1.mem _ = m0 _ <;>
          (rw [pr0.out (by omega)]; exact hm.fr _ (by unfold InT; omega) (by omega) (by unfold Prs; omega) (by omega))
    · intro N' hN' h0N'
      have a5 := psA_nat (N := N') (by omega); have a6 := align8_toNat (psA N')
      show ld32 C m6 _ = ld32 C m0 _
      by_cases hp : Prs (align8 (psA N'))
      · exact ld32_congr (by omega) (pr1 _ hp).symm
      rw [e3 _ (by omega) (ne_of_toNat (by omega))]
      refine ld32_congr (by omega) ?_
      rw [hP.fr _ fun c => by have := c.num; omega, hM.fr _ (ne_of_toNat (by omega)) (ne_of_toNat (by rw [show (68719476840 : W).toNat = 68719476840 from rfl]; omega)) fun k' _ k2 => ⟨ne_of_toNat (by rw [wA_nat k2]; omega), ne_of_toNat (by have := fA_nat k2; have := align8_toNat (fA k'); omega)⟩,
        pr0 _ hp]
      exact hm.fr _ (by unfold InT; omega) (by omega) hp (by omega)
    · unfold WmN at wm2 ⊢; show (m6 _).toNat ≤ _; rw [wm6]; exact wm2
    · rw [hN]
      refine ⟨⟨fl, r2, hval.fl⟩, ⟨w, r3, by rw [r4, hval.rng]⟩, ⟨M, Fr, mk N M Fr (by omega) (by omega) (by omega) hM.mw, hval.mask⟩, ⟨q, hq, ?_, hval.par⟩⟩
      show ld32 C m6 (psA N) = _
      rw [e2, lo32_of (by rw [nw_toNat (by omega)]; omega)]
  · have a5 := xiA_nat hj; have a6 := align8_toNat (xiA j)
    show ld32 C m6 _ = _
    rw [ld32_congr (by omega) (prs6 _ (by unfold Prs; omega))]
    exact hx.xi j hj
  · intro N hN' hN2; exact (prs6 _ (by unfold Prs; decide)).trans (hx.nie N hN' hN2)
end
end ConPanqueque.Lift.Nd
#print axioms ConPanqueque.Lift.Nd.Mid.done
