import ConPanqueque.Lift.Trial.BigGcd

/-!
# Trial: powers

`bg_pow`: the base without its factors of two is raised by squaring; a shift puts the factors back.
-/

namespace ConPanqueque.Lift.Big
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_toNat slot4_succ align8_toNat ld32_congr addK ne_of_toNat relName lo32_small)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop} {N keep : Nat} {off : Nat → Nat} {L : Nat → List Nat}

/-- The result has at most `2 ^ 30` binary digits. -/
theorem pow_size {a y l E : Nat} (ha : a < 2 ^ l) (hl : 1 ≤ l) (h : ((l - 1) / 64 + 1) * 8 * y ≤ 134217728) (hE : E = 2 ^ 30) : a ^ y < 2 ^ E ∨ y = 0 := by
  rcases Nat.eq_zero_or_pos y with h0 | h0
  · exact .inr h0
  refine .inl ?_
  have h1 : l * y ≤ (((l - 1) / 64 + 1) * 8 * y) * 8 := by
    have : l ≤ ((l - 1) / 64 + 1) * 8 * 8 := by omega
    have := Nat.mul_le_mul_right y this
    rw [Nat.mul_right_comm _ 8 y] at this; exact this
  have h2 : a ^ y < (2 ^ l) ^ y := Nat.pow_lt_pow_left ha (by omega)
  rw [← Nat.pow_mul] at h2
  exact Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega))

/-- Two factors of a small number are short. -/
theorem len_two {A B : List Nat} {E : Nat} (tA : Top A) (tB : Top B) (hA : 0 < A.length) (hB : 0 < B.length) (h : val A * val B < 2 ^ E) (hE : E = 2 ^ 30) : A.length + B.length ≤ 33554500 := by
  have h1 := Nat.mul_le_mul (tA.ge hA) (tB.ge hB)
  rw [← Nat.pow_add] at h1
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_le_of_lt h1 h)
  omega

theorem half_shift (y i : Nat) : y >>> i = 2 * (y >>> (i + 1)) + (y >>> i) % 2 := by
  rw [Nat.shiftRight_succ]; omega

/-- One step of the powering. -/
theorem pow_sq {m y i A : Nat} (h : A = m ^ (y >>> (i + 1))) : ((y >>> i) % 2 = 0 → A * A = m ^ (y >>> i)) ∧ ((y >>> i) % 2 = 1 → A * A * m = m ^ (y >>> i)) := by
  have e := half_shift y i
  have e2 : A * A = m ^ (2 * (y >>> (i + 1))) := by rw [h, ← Nat.pow_add]; congr 1; omega
  constructor
  · intro q; rw [e2]; congr 1; omega
  · intro q; rw [e2, ← Nat.pow_succ]; congr 1; omega

theorem shift_le (y i : Nat) : y >>> i ≤ y := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _

theorem and_one (w : W) : w &&& 1 = nw (w.toNat % 2) := BitVec.eq_of_toNat_eq (by
  rw [BitVec.toNat_and, show (1 : W).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, nwT (by omega)])

/-- A product between scratch slots. -/
theorem mulP (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomS C) {s : St σ} {pa pb pr : W} {kr : Nat} {a b : List Nat} (hk : kr < 7) (er : pr.toNat = SA kr) (ha : Src C s.mem pa a) (hb : Src C s.mem pb b) (a0 : 0 < a.length)
    (b0 : 0 < b.length) (hl : a.length + b.length ≤ 33555430) (a8 : pa.toNat % 8 = 0) (b8 : pb.toNat % 8 = 0) (aa : Ap kr pa a.length) (ab : Ap kr pb b.length) (a7 : pa.toNat + 4 * a.length ≤ SA 7) (ta : Top a) (tb : Top b) :
    wp (Nm.l_bg_mul_raw C pa (nw a.length) pb (nw b.length) pr) (fun w s' => s'.ffi = s.ffi ∧ ∃ D, w = nw D.length ∧ Src C s'.mem pr D ∧ Top D ∧ val D = val a * val b ∧
      (∀ p l, Src C s.mem p l → Ap kr p l.length → p.toNat + 4 * l.length ≤ SA 7 → Src C s'.mem p l) ∧ ∀ q, ¬ SOwn q → s'.mem q = s.mem q) X s := by
  have t7 : (139720683520 : W).toNat = SA 7 := rfl
  have e7 : SA 7 = 139720683520 := rfl
  have hr := slotK hD (show kr < 8 by omega) er
  have e8 : SA kr % 8 = 0 := by unfold SA; omega
  have e9 : SA kr + 4 * 33555440 ≤ SA 7 := by unfold SA; omega
  have e10 : 138781130752 ≤ SA kr := by unfold SA; omega
  refine (bg_mul_raw_wp hctx hr (slot7 hD) (by decide) ha hb a0 b0 (by omega) (by decide) a8 b8 (aa.apt er).dis (ab.apt er).dis (.inl (by rw [t7]; exact a7)) (.inl (by rw [t7, er]; exact e9))).imp ?_ fun _ _ _ x => x
  rintro w s' ⟨g1, g2, out, n, h1, h2, rfl, h3, h4, h5, h6⟩
  refine ⟨g1, out.take n, by rw [List.length_take, Nat.min_eq_left h4], h1.take n, h6 ta tb, h5, fun p l hp h7 h8 => hp.far g2 hr.al (by decide) (by decide) (by decide) (h7.apt er).dis (.inl (by rw [t7]; exact h8)), fun q hq => ?_⟩
  unfold SOwn at hq
  exact g2 q (fun z => hq (by unfold InR at z; omega)) (fun z => hq (by unfold InR at z; omega))

/-- **`bg_pow`** -/
theorem bg_pow_wp (hctx : CtxOK C Nm.prog Nm.exns) (hC : Region.Dom C) (hB : DomB C) (hD : DomS C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (hR : Ref X) {s : St σ} (h : BigC C s.mem N off L keep)
    (hf : DropOk s.ffi relName) {x y : W} {a b : Nat} (hx : NRep N L x a) (hy : NRep N L y b) : wp (Nm.l_bg_pow C x y) (NPost C N off L keep (a ^ b) s) X s := by
  show wp (Nm.s_bg_pow C _ _).1 _ _ _
  dsimp only [Nm.s_bg_pow]
  simp only [Fd_bg_mul_raw hctx]
  have ly := hy.lt h; have lx := hx.lt h
  refine wp_ite (fun _ => wp_throw (hR _)) fun q0 => ?_
  have hb := ly.1.mp (BitVec.not_le.mp q0)
  refine wp_ite (fun q => wp_pure ?_) fun q1 => ?_
  · rw [(hy.zero_iff h).mp q, Nat.pow_zero]; exact .old h (.inl ⟨by decide, rfl⟩)
  have b0 : 0 < b := Nat.pos_of_ne_zero fun e => q1 ((hy.zero_iff h).mpr e)
  have a2 : ¬ x < 2 → 2 ≤ a := fun q => by
    have q : ¬ x.toNat < (2 : W).toNat := q
    rw [show (2 : W).toNat = 2 from rfl] at q
    by_cases c : a < 2 ^ 32
    · rw [lx.2 c, nwT c] at q; omega
    · omega
  refine wp_ite (fun q => wp_pure ?_) fun q2 => ?_
  · have hx0 := hx
    have q : x.toNat < (2 : W).toNat := q
    rw [show (2 : W).toNat = 2 from rfl] at q
    have ha := lx.1.mp (by rw [BitVec.lt_def, show (4294967296 : W).toNat = 4294967296 from rfl]; omega)
    rw [lx.2 ha, nwT ha] at q
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (show a ≤ 1 by omega) with rfl | rfl
    · rw [Nat.zero_pow b0]; exact .old h hx0
    · rw [Nat.one_pow]; exact .old h hx0
  have a2 := a2 q2
  rw [ly.2 hb]
  refine wp_retS (wp_ld1 hC hB h hx fun s1 pa la t hB1 => ?_)
  have ka := t.ka
  have la0 : 0 < la.length := List.length_pos_iff.mpr fun e => by have := t.va; rw [e] at this; simp [val] at this; omega
  refine wp_ev (by exact t.ra) (wp_ev (by exact t.na) (wp_popS ?_))
  refine wp_call ((bg_bits_raw_wp (s := s1.dec) t.sa t.ta (by omega)).imp ?_ fun _ _ _ x => wp_throw x)
  rintro w s2 ⟨e1, e2, l, rfl, l1, l2, hbits⟩
  have e1 : s2.mem = s1.mem := e1
  have e2 : s2.ffi = s.ffi := e2.trans t.ffi
  rw [t.va] at hbits
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  rw [sizeW (by omega) (by omega)]
  refine wp_ite (fun _ => wp_throw (hR _)) fun z => ?_
  obtain ⟨E, hE⟩ : ∃ E, E = 2 ^ 30 := ⟨_, rfl⟩
  have hsz : a ^ b < 2 ^ E := by
    have z : ¬ (134217728 : W).toNat < (nw (((l - 1) / 64 + 1) * 8) * nw b).toNat := z
    have m1 : ((l - 1) / 64 + 1) * 8 < 2 ^ 32 := by omega
    have m2 := Nat.mul_lt_mul'' m1 hb
    rw [BitVec.toNat_mul, nwT m1, nwT hb, Nat.mod_eq_of_lt (by omega), show (134217728 : W).toNat = 134217728 from rfl] at z
    rcases pow_size (y := b) hbits.1 (by omega) (by omega) hE with q | q
    · exact q
    · omega
  have o2 : ∀ q, ¬ SOwn q → s2.mem q = s.mem q := fun q hq => by rw [e1]; exact t.out hq
  refine wp_ite (fun z => wp_pure ?_) fun _ => wp_popS ?_
  · obtain rfl : b = 1 := nw_inj hb (by decide) z
    rw [Nat.pow_one]
    exact ⟨by rw [e2]; exact .refl _, fun q _ q2 => o2 q q2, N, off, L, .inl ⟨rfl, rfl, rfl⟩, h.frame hC fun q hq => o2 q fun c => c.out hq, hx⟩
  have sa2 : Src C s2.mem pa la := by rw [e1]; exact t.sa
  have va := t.va
  -- the zero limbs at the bottom
  refine wp_seqI (fun vs s' => ∃ w v, vs = [nw w, nw l, nw la.length, pa, x, nw b] ∧ s'.mem = s2.mem ∧ s'.ffi = s.ffi ∧ la[w]? = some v ∧ v ≠ 0 ∧ val (la.take w) = 0) ?_ ?_
  · refine wp_while (fun vs s' => ∃ w v, vs = [nw w, nw l, nw la.length, pa, x, nw b] ∧ s'.mem = s2.mem ∧ s'.ffi = s.ffi ∧ la[w]? = some v ∧ val (la.take w) = 0) ?_ ?_
    · rintro _ s3 ⟨w, v, rfl, g1, g2, hv, h0⟩
      have hw := (List.getElem?_eq_some_iff.mp hv).1
      have rd : ld32 C s3.mem (pa + nw w <<< (2 : Nat)) = some (nw v) := by rw [shl_off4, g1]; exact sa2.rd hv
      have hvl := sa2.lim.get hv
      refine ⟨if nw v = 0 then 1 else 0, by simp only [List.getD_cons_zero, List.getD_cons_succ]; rw [rd]; rfl, fun z => ?_, fun z => ?_⟩
      · exact ⟨w, v, rfl, g1, g2, hv, fun e => absurd (z.symm.trans (ite_eq_left (by rw [e]; rfl))) (by decide), h0⟩
      · have v0 : v = 0 := by
          by_cases c : nw v = 0
          · exact nw_inj hvl (by decide) c
          · exact absurd (ite_eq_right c) z
        subst v0
        have h1 := val_take_succ hv
        rw [h0] at h1
        have hw1 : w + 1 < la.length := by
          rcases Nat.lt_or_ge (w + 1) la.length with c | c
          · exact c
          · rw [List.take_of_length_le c, va] at h1; omega
        obtain ⟨v', hv'⟩ := get_of hw1
        refine wp_pure ⟨w + 1, v', ?_, g1, g2, hv', by omega⟩
        show (nw w + 1) :: _ = _
        exact congrArg (· :: _) (BitVec.ofNat_add _ _).symm
    · obtain ⟨v, hv⟩ := get_of la0
      exact ⟨0, v, rfl, rfl, e2, hv, rfl⟩
  rintro _ s3 ⟨w, v, rfl, g1, g2, hv, v0, h0⟩
  have hw := (List.getElem?_eq_some_iff.mp hv).1
  have hvl := sa2.lim.get hv
  have sa3 : Src C s3.mem pa la := by rw [g1]; exact sa2
  refine wp_ev (a := nw v) (by simp only [List.getD_cons_zero, List.getD_cons_succ, shl_off4]; exact sa3.rd hv) (wp_popS ?_)
  let K : List W := [nw w, nw l, nw la.length, pa, x, nw b]
  refine wp_seqI (Q := popQ _ _) (fun vs s' => ∃ j, vs = nw (32 * w + j) :: K ∧ s'.mem = s2.mem ∧ s'.ffi = s.ffi ∧ j < 32 ∧ 2 ^ j ∣ v) (wp_popS ?_) ?_
  · refine wp_while (fun vs s' => ∃ j u, vs = nw u :: nw (32 * w + j) :: K ∧ s'.mem = s2.mem ∧ s'.ffi = s.ffi ∧ v = u * 2 ^ j ∧ u ≠ 0) ?_ ⟨0, v, ?_, g1, g2, by simp, v0⟩
    · rintro _ s4 ⟨j, u, rfl, f1, f2, hu, u0⟩
      have hp := Nat.two_pow_pos j
      have hj : j < 32 := by
        rcases Nat.lt_or_ge j 32 with c | c
        · exact c
        · have h1 := Nat.pow_le_pow_right (show 0 < 2 by decide) c
          have h2 := Nat.mul_le_mul (Nat.pos_of_ne_zero u0) h1
          rw [← hu] at h2; omega
      have hul : u < 2 ^ 32 := Nat.lt_of_le_of_lt (by rw [hu]; exact Nat.le_mul_of_pos_right u hp) hvl
      refine ⟨_, rfl, fun _ => ⟨j, rfl, f1, f2, hj, ⟨u, by rw [hu, Nat.mul_comm]⟩⟩, fun z => ?_⟩
      have ev : u % 2 = 0 := by
        have z : (if nw u &&& 1 = 0 then (1 : W) else 0) ≠ 0 := z
        by_cases c : nw u &&& 1 = 0
        · rw [and_one, nwT hul] at c; exact nw_inj (by omega) (by decide) c
        · exact absurd (ite_eq_right c) z
      refine wp_pure ⟨j + 1, u / 2, ?_, f1, f2, ?_, by omega⟩
      · show nw u >>> (1 : Nat) :: (nw (32 * w + j) + 1) :: K = _
        rw [show nw u >>> (1 : Nat) = nw (u / 2) from BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ushiftRight, nwT hul, Nat.shiftRight_eq_div_pow, nwT (by omega)]),
          show nw (32 * w + j) + 1 = nw (32 * w + (j + 1)) from (BitVec.ofNat_add _ _).symm]
      · rw [hu, Nat.pow_succ, Nat.mul_comm (2 ^ j), ← Nat.mul_assoc]
        congr 1; omega
    · show nw v :: nw w <<< (5 : Nat) :: K = _
      refine congrArg (fun z => nw v :: z :: K) (BitVec.eq_of_toNat_eq ?_)
      simp only [nw, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  rintro _ s4 ⟨j, rfl, f1, f2, hj, hdv⟩
  obtain ⟨T, hT⟩ : ∃ T, T = 32 * w + j := ⟨_, rfl⟩
  rw [← hT]
  -- the odd part
  obtain ⟨m, hm⟩ : ∃ m, a = m * 2 ^ T := by
    obtain ⟨c, hc⟩ := hdv
    have h1 := val_split la w (Nat.le_of_lt hw)
    rw [h0, va, val_drop hv, Nat.zero_add] at h1
    refine ⟨c + 2 ^ (32 - j) * val (la.drop (w + 1)), ?_⟩
    have := pow_split (Nat.le_of_lt hj)
    rw [h1, hT, Nat.pow_add, hc, ← this]; grind
  have PT := Nat.two_pow_pos T
  have m0 : 0 < m := Nat.pos_of_ne_zero fun e => by rw [e, Nat.zero_mul] at hm; omega
  have h4 : Slot C 139318018048 33555440 := slotK hD (k := 4) (by decide) rfl
  have h6 : Slot C 139586461696 33555440 := slotK hD (k := 6) (by decide) rfl
  have sa4 : Src C s4.mem pa la := by rw [f1]; exact sa2
  have o4 : ∀ q, ¬ SOwn q → s4.mem q = s.mem q := fun q hq => by rw [f1]; exact o2 q hq
  simp only [K, List.getD_cons_zero, List.getD_cons_succ]
  refine wp_call ((bg_shr_raw_wp (s := s4.dec) (sh := T) h6 sa4 (by omega) (by omega) (by decide) t.a8 ((t.pla.ap 6 (by decide)).apt rfl)).imp ?_ fun _ _ _ x => wp_throw x)
  rintro _ s5 ⟨d1, o5, n5, hA5, d2, rfl, d3, d4, d5⟩
  obtain ⟨sM, lM⟩ := hA5.toSrc d3
  obtain ⟨M, hM⟩ : ∃ M, M = o5.take n5 := ⟨_, rfl⟩
  rw [← hM] at sM lM d4 d5
  rw [va, hm, Nat.mul_div_cancel _ PT] at d4
  subst lM
  have M0 : 0 < M.length := List.length_pos_iff.mpr fun e => by rw [e] at d4; simp [val] at d4; omega
  have o5' : ∀ q, ¬ SOwn q → s5.mem q = s.mem q := fun q hq => (hA5.sown (k := 6) (by decide) (by decide) rfl hq).trans (o4 q hq)
  let K1 : List W := nw T :: K
  have pw : m ^ b * 2 ^ (T * b) = a ^ b := by rw [hm, Nat.mul_pow, ← Nat.pow_mul]
  have small : ∀ e, e ≤ b → m ^ e < 2 ^ E := fun e he => Nat.lt_of_le_of_lt (Nat.pow_le_pow_right m0 he) (Nat.lt_of_le_of_lt (by rw [← pw]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) hsz)
  refine wp_popS (wp_seqI (Q := popQ _ _) (fun vs s' => vs = nw M.length :: 139452239872 :: 139318018048 :: nw M.length :: K1 ∧ s'.ffi = s.ffi ∧ Arr C s5.mem s'.mem 139318018048 33555440 M) ?_ ?_)
  · refine wp_call ((bg_copy_wp (s := s5.dec) h4 sM (by omega) (by omega) ((Ap.slot (j := 6) (k := 4) rfl (by decide) (by omega)).apt rfl)).imp ?_ fun _ _ _ x => wp_throw x)
    rintro _ s6 ⟨u1, u2⟩
    exact wp_pure ⟨rfl, u1.trans (d1.trans f2), u2⟩
  rintro _ s6 ⟨rfl, u1, hA6⟩
  have sM6 : Src C s6.mem 139586461696 M := hA6.out h4 sM ((Ap.slot (j := 6) (k := 4) rfl (by decide) (by omega)).apt rfl)
  have o6 : ∀ q, ¬ SOwn q → s6.mem q = s.mem q := fun q hq => (hA6.sown (k := 4) (by decide) (by decide) rfl hq).trans (o5' q hq)
  -- the state of the powering: the product so far in one of two slots
  let P : Nat → List W → St σ → Prop := fun e vs s' => ∃ A pr po kp ko, vs = [nw A.length, po, pr, nw M.length] ++ K1 ∧ pr.toNat = SA kp ∧ po.toNat = SA ko ∧ 4 ≤ kp ∧ kp < 6 ∧ 4 ≤ ko ∧ ko < 6 ∧ kp ≠ ko ∧
    Src C s'.mem pr A ∧ Top A ∧ val A = m ^ e ∧ Src C s'.mem 139586461696 M ∧ s'.ffi = s.ffi ∧ ∀ q, ¬ SOwn q → s'.mem q = s.mem q
  refine wp_popS (wp_seqI (Q := popQ _ (popQ _ (popQ _ _))) (fun vs s' => ∃ one vs0, vs = one :: vs0 ∧ s' = s6 ∧ (if one = 0 then P 1 vs0 s' else P b vs0 s')) ?_ ?_)
  · have base : ∀ e, val M = m ^ e → P e (nw M.length :: 139452239872 :: 139318018048 :: nw M.length :: K1) s6 := fun e he =>
      ⟨M, _, _, 4, 5, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide, hA6.src, d5, he, sM6, u1, o6⟩
    have b1 := base 1 (by rw [d4, Nat.pow_one])
    refine wp_ite (fun z => ?_) fun _ => wp_pure ⟨0, _, rfl, rfl, b1⟩
    have l1 : M.length = 1 := nw_inj (by omega) (by decide) z
    obtain ⟨v1, hv1⟩ := get_of M0
    have r1 := sM6.rd hv1
    rw [off4_zero, show (139586461696 : W) + 0 = 139586461696 from BitVec.add_zero _] at r1
    refine wp_ev (a := nw v1) (by exact r1) (wp_ite (fun z => wp_pure ⟨1, _, rfl, rfl, ?_⟩) fun _ => wp_pure ⟨0, _, rfl, rfl, b1⟩)
    obtain rfl : v1 = 1 := nw_inj (sM6.lim.get hv1) (by decide) z
    have vm := val_take_succ hv1
    rw [List.take_of_length_le (by omega)] at vm
    have : m = 1 := by rw [← d4, vm]; rfl
    show P b _ _
    exact base b (by rw [d4, this, Nat.one_pow])
  rintro _ s6 ⟨one, vs0, rfl, rfl, hP⟩
  refine wp_seqI (Q := popQ _ (popQ _ (popQ _ _))) (fun vs s' => P b vs.tail s') ?_ ?_
  · refine wp_ite (fun z => ?_) fun z => wp_pure (by have z : ¬ one = 0 := z; rw [ite_eq_right z] at hP; exact hP)
    have z : one = 0 := z
    rw [ite_eq_left z] at hP
    have eb : (one :: vs0).getD 11 0 = nw b := by obtain ⟨A, pr, po, kp, ko, rfl, -⟩ := hP; rfl
    rw [eb]
    refine wp_call ((bg_len32_wp (s := s6.dec) hb).imp ?_ fun _ _ _ x => wp_throw x)
    rintro _ s7 ⟨rfl, lb, rfl, lb32, y1, y2, -⟩
    obtain ⟨lb1, y2⟩ := y2 b0
    obtain ⟨i0, rfl⟩ : ∃ i, lb = i + 1 := ⟨lb - 1, by omega⟩
    rw [nw_pred']
    refine wp_popS (wp_while (fun vs s' => ∃ i vs1, vs = nw i :: one :: vs1 ∧ i < 32 ∧ P (b >>> i) vs1 s') ?_ ⟨i0, vs0, rfl, by omega, ?_⟩)
    rotate_left
    · have : b >>> i0 = 1 := by
        rw [Nat.shiftRight_eq_div_pow]
        rw [Nat.add_sub_cancel] at y2
        exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.pow_succ] at y1; omega)
      rw [this]; exact hP
    rintro _ s7 ⟨i, vs1, rfl, hi, hP⟩
    refine ⟨_, rfl, fun z => ?_, fun z => ?_⟩
    · obtain rfl : i = 0 := nw_inj (by omega) (by decide) z
      exact hP
    obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by have : i ≠ 0 := fun e => z (by rw [e]; rfl); omega⟩
    obtain ⟨A, pr, po, kp, ko, rfl, ep, eo, p1, p2, p3, p4, p5, sA, tA, vA, sM7, w1, w2⟩ := hP
    have hpo : Slot C po 33555440 := slotK hD (by omega) eo
    have hpr : Slot C pr 33555440 := slotK hD (by omega) ep
    have A0 : 0 < A.length := List.length_pos_iff.mpr fun e => by rw [e] at vA; have := Nat.pow_pos (n := b >>> (i + 1)) m0; simp [val] at vA; omega
    obtain ⟨sq0, sq1⟩ := pow_sq vA
    have bi := shift_le b i
    have sqs : val A * val A < 2 ^ E := by
      refine Nat.lt_of_le_of_lt ?_ (small _ bi)
      rcases Nat.mod_two_eq_zero_or_one (b >>> i) with q | q
      · exact Nat.le_of_eq (sq0 q)
      · rw [← sq1 q]; exact Nat.le_mul_of_pos_right _ m0
    have lA := len_two tA tA A0 A0 sqs hE
    let K2 : List W := nw M.length :: K1
    refine wp_seqI (fun vs s' => ∃ B, vs = nw i :: one :: nw B.length :: po :: pr :: K2 ∧ s'.ffi = s.ffi ∧ Src C s'.mem po B ∧ Top B ∧ val B = val A * val A ∧ Src C s'.mem 139586461696 M ∧ ∀ q, ¬ SOwn q → s'.mem q = s.mem q) ?_ ?_
    · have ap := Ap.slot (n := A.length) ep p5 (by omega)
      refine wp_call ((mulP hctx hD (s := St.dec s7.dec) (by omega) eo sA sA A0 A0 (by omega) hpr.al hpr.al ap ap (by rw [ep]; unfold SA; omega) tA tA).imp ?_ fun _ _ _ x => wp_throw x)
      rintro _ s8 ⟨x1, B, rfl, sB, tB, vB, x4, x5⟩
      refine wp_pure ⟨B, ?_, x1.trans w1, sB, tB, vB, x4 _ _ sM7 (Ap.slot (j := 6) (k := ko) rfl (by omega) (by omega)) (by show SA 6 + _ ≤ _; unfold SA; omega),
        fun q hq => (x5 q hq).trans (w2 q hq)⟩
      rw [← nw_pred' i]; rfl
    rintro _ s8 ⟨B, rfl, x1, sB, tB, vB, sM8, x2⟩
    have hi32 : (nw i).toNat = i := nwT (by omega)
    simp only [K2, K1, K, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ, hi32]
    have bit : (nw b >>> i &&& 1 = 0) ↔ (b >>> i) % 2 = 0 := by
      rw [and_one, BitVec.toNat_ushiftRight, nwT hb]
      exact ⟨fun q => nw_inj (by omega) (by decide) q, fun q => by rw [q]; rfl⟩
    refine wp_ite (fun _ => ?_) fun z => absurd (by omega) z
    refine wp_ite (fun c => wp_pure ⟨i, _, rfl, by omega, B, po, pr, ko, kp, rfl, eo, ep, p3, p4, p1, p2, Ne.symm p5, sB, tB, ?_, sM8, x1, x2⟩) fun c => ?_
    · rw [vB]; exact sq0 (bit.mp c)
    · have c1 : (b >>> i) % 2 = 1 := by
        have : ¬ (b >>> i) % 2 = 0 := fun q => c (bit.mpr q)
        omega
      have vBM : val B * val M = m ^ (b >>> i) := by rw [vB, d4]; exact sq1 c1
      have B0 : 0 < B.length := List.length_pos_iff.mpr fun e => by
        have := Nat.pow_pos (n := b >>> i) m0
        rw [← vBM, e] at this; simp [val] at this
      have lBM := len_two tB d5 B0 M0 (by rw [vBM]; exact small _ bi) hE
      refine wp_seqI (fun vs s' => ∃ D, vs = nw i :: one :: nw D.length :: pr :: po :: K2 ∧ s'.ffi = s.ffi ∧ Src C s'.mem pr D ∧ Top D ∧ val D = val B * val M ∧ Src C s'.mem 139586461696 M ∧ ∀ q, ¬ SOwn q → s'.mem q = s.mem q) ?_ ?_
      · refine wp_call ((mulP hctx hD (s := s8.dec) (by omega) ep sB sM8 B0 M0 (by omega) hpo.al (by decide) (Ap.slot (n := B.length) eo (Ne.symm p5) (by omega)) (Ap.slot (j := 6) (k := kp) rfl (by omega) (by omega))
          (by rw [eo]; unfold SA; omega) tB d5).imp ?_ fun _ _ _ x => wp_throw x)
        rintro _ s9 ⟨v1, D, rfl, sD, tD, vD, v4, v5⟩
        exact wp_pure ⟨D, rfl, v1.trans x1, sD, tD, vD, v4 _ _ sM8 (Ap.slot (j := 6) (k := kp) rfl (by omega) (by omega)) (by show SA 6 + _ ≤ _; unfold SA; omega), fun q hq => (v5 q hq).trans (x2 q hq)⟩
      rintro _ s9 ⟨D, rfl, v1, sD, tD, vD, sM9, v2⟩
      exact wp_pure ⟨i, _, rfl, by omega, D, pr, po, kp, ko, rfl, ep, eo, p1, p2, p3, p4, p5, sD, tD, by rw [vD, vBM], sM9, v1, v2⟩
  rintro vs s7 ⟨A, pr, po, kp, ko, hvs, ep, eo, p1, p2, p3, p4, p5, sA, tA, vA, sM7, w1, w2⟩
  obtain ⟨v0, vs1, rfl⟩ : ∃ v0 vs1, vs = v0 :: vs1 := by
    cases vs with
    | nil => exact absurd hvs (by simp)
    | cons v0 vs1 => exact ⟨v0, vs1, rfl⟩
  obtain rfl : vs1 = _ := hvs
  have A0 : 0 < A.length := List.length_pos_iff.mpr fun e => by rw [e] at vA; have := Nat.pow_pos (n := b) m0; simp [val] at vA; omega
  have hlen : 32 * (A.length - 1) + T * b < E := by
    have h1 := Nat.mul_le_mul_right (2 ^ (T * b)) (tA.ge A0)
    rw [vA, pw, ← Nat.pow_add] at h1
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_le_of_lt h1 hsz)
  have eTb : nw T * nw b = nw (T * b) := (BitVec.ofNat_mul _ _).symm
  show wp ((Nm.l_bg_shl_raw C pr (nw A.length) (nw T * nw b) 139049574400).call _ _) _ _ _
  rw [eTb]
  refine wp_call ((bg_shl_raw_wp (s := s7.dec) (sh := T * b) (slotK hD (k := 2) (by decide) rfl) sA A0 (by omega) (by omega) (by decide) ((Ap.slot (n := A.length) (k := 2) ep (by omega) (by omega)).apt rfl)).imp ?_ fun _ _ _ x => wp_throw x)
  rintro _ s8 ⟨x1, o8, n8, hA8, x2, rfl, x3, -, x4, -⟩
  obtain ⟨sR, lR⟩ := hA8.toSrc x3
  rw [vA, pw] at x4
  have := mk3 (X := X) (s2 := s8.dec) hC hB hX h hf (x1.trans w1) (fun q hq => (hA8.sown (k := 2) (by decide) (by decide) rfl hq).trans (w2 q hq)) sR (by decide)
    (by have t2 : (139049574400 : W).toNat = 139049574400 := rfl; rw [t2, lR]; omega)
  rw [lR, x4] at this
  exact wp_popS (wp_call (this.imp (fun _ _ q => wp_pure q) fun _ _ _ x => wp_throw x))

end ConPanqueque.Lift.Big
#print axioms ConPanqueque.Lift.Big.bg_pow_wp
