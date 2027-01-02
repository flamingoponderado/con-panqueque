import ConPanqueque.Lift.Checker.LnApp

/-!
# the binder lines, after decoding

**`fe_bind_wp`**: `fe_bind` makes the node of a `lam` or a `forallE`, or finds it, notes it for its line, and goes on with the next line; as `fe_app_wp`.
-/

namespace NM
open ConLeche

/-- The mask of a binder body that fits, seen from outside. -/
theorem Mask.fit_down {m : Mask} {r r' : Nat} (h : m.clip r = m) (ho : m.ovf = false) (hl : m.low < 2 ^ 63) (hr : r' = r - 1 ∨ (64 ≤ r ∧ 63 ≤ r')) (fr : Nat) : (m.down fr).clip r' = m.down fr := by
  refine Mask.fit_of fun h63 => ?_
  have e : (m.down fr).low = m.low / 2 := by
    show m.low >>> 1 ||| (if m.ovf && fr == 63 then 1 <<< 62 else 0) = _
    rw [ho, Nat.shiftRight_eq_div_pow]; simp
  refine ⟨?_, ho⟩
  rw [e]
  by_cases h1 : r ≤ 63
  · have := (Mask.fit_low h h1).1
    rcases hr with hr | hr
    · subst hr
      by_cases h0 : r = 0
      · subst h0; have : m.low = 0 := by simpa using this
        rw [this]; decide
      · obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
        rw [Nat.add_sub_cancel]; rw [Nat.pow_succ] at this; omega
    · omega
  · have : 2 ^ 62 ≤ 2 ^ r' := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- Cutting one of two masks is enough when the other fits. -/
theorem Mask.clip_half {d m : Mask} {r1 r : Nat} (h : m.clip r1 = m) (h1 : r1 ≤ r) (hr : r ≤ 63) : (d.clip r).or m = (m.or d).clip r := by
  obtain ⟨a1, a2⟩ := Mask.fit_low h (by omega)
  have a3 : m.low < 2 ^ r := Nat.lt_of_lt_of_le a1 (Nat.pow_le_pow_right (by decide) h1)
  unfold Mask.clip
  rw [if_pos hr, if_pos hr]
  refine ConPanqueque.Lift.Nd.mask_ext ?_ ?_
  · show d.low &&& (2 ^ r - 1) ||| m.low = (m.low ||| d.low) &&& (2 ^ r - 1)
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.or_mod_two_pow, Nat.mod_eq_of_lt a3, Nat.or_comm]
  · show (false || m.ovf) = false
    rw [a2]; rfl
end NM

namespace ConPanqueque.Lift.Nd
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Front ConPanqueque.Lift.Lvl
open ConLeche
open NM.L2 (Atoms)

variable {σ : Type}

theorem Fd_bind {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 a3 a4 : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 98, 105, 110, 100]) [a0, a1, a2, a3, a4] = Nm.l_fe_bind C a0 a1 a2 a3 a4 := by
  unfold Fd; rw [Nm.F_fe_bind h]; rfl
theorem Fd_bind_room {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 a3 a4 : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 98, 105, 110, 100, 95, 114, 111, 111, 109]) [a0, a1, a2, a3, a4] = Nm.l_fe_bind_room C a0 a1 a2 a3 a4 := by
  unfold Fd; rw [Nm.F_fe_bind_room h]; rfl
theorem Fd_bind_w {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 a3 : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 98, 105, 110, 100, 95, 119]) [a0, a1, a2, a3] = Nm.l_fe_bind_w C a0 a1 a2 a3 := by
  unfold Fd; rw [Nm.F_fe_bind_w h]; rfl

/-- The term of a binder line. -/
def bdT (k : Nat) (F E : Expr) : Expr := if k = 5 then .lam F E else .forallE F E

/-- The two binders. -/
def IsB (k : Nat) : Prop := k = 5 ∨ k = 6

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {A : Atoms} {env : Env} {cnt : Nat} {ps : Nat → List W} {n P : Nat} {sl : Nat → W} {hn : Nat}

theorem NVal.bind {L L1 L2 : List W} {a b : Expr} {f1 f2 M1 M2 M2' F1 F2 F2' : W} {r1 r2 k : Nat} (hk : IsB k) (ha : NVal A env L1 a f1 r1 M1 F1) (hb : NVal A env L2 b f2 r2 M2 F2) (h1 : SubL L1 L) (h2 : SubL L2 L) {M Fr : W} (hd : Cm M2' F2' ((ow M2).down F2.toNat, (ow M2).fdown F2.toNat))
    (hM : ow M = (ow (M1 ||| M2')).clip (max r1 (dr r2))) (hF : Fcut M Fr (min F1.toNat F2'.toNat)) : NVal A env L (bdT k a b) (((f1 ||| f2) &&& 5) ||| (f1 &&& f2 &&& 2)) (max r1 (dr r2)) M Fr := by
  rcases hk with rfl | rfl
  · exact ha.lam hb h1 h2 hd hM hF
  · exact ha.pi hb h1 h2 hd hM hF

theorem view_bind {D : W → Expr → Prop} {N a b c : W} {F E : Expr} {k : Nat} (hk : IsB k) (h1 : a.toNat < N.toNat) (h2 : b.toNat < N.toNat) (h3 : D a F) (h4 : D b E) : View A D N a b c k (bdT k F E) := by
  rcases hk with rfl | rfl
  · exact .lam h1 h2 h3 h4
  · exact .pi h1 h2 h3 h4

/-- **The second word of a binder.** -/
theorem bind_word {x y : W} {kf ka rf ra k : Nat} {p o p' o' : Bool} {cf ca : W} (hx : WdOf x kf rf (flw p o false) cf) (hy : WdOf y ka ra (flw p' o' false) ca) {R : Nat} :
    ((x ||| y) &&& (1 : W) <<< (40 : Nat)) ||| (x &&& y &&& (2 : W) <<< (40 : Nat)) ||| nw k <<< (32 : Nat) ||| nw R <<< (48 : Nat) =
      0 ||| nw k <<< (32 : Nat) ||| (((flw p o false ||| flw p' o' false) &&& 5) ||| (flw p o false &&& flw p' o' false &&& 2)) <<< (40 : Nat) ||| nw R <<< (48 : Nat) := by
  rw [flags2 hx.fl hy.fl]
  generalize (((flw p o false ||| flw p' o' false) &&& 5) ||| (flw p o false &&& flw p' o' false &&& 2)) <<< (40 : Nat) = z
  rw [show (0 : W) ||| nw k <<< (32 : Nat) = nw k <<< (32 : Nat) from BitVec.zero_or, BitVec.or_comm z]

/-- **The mask of a binder that `fe_bind_wide` computes.** -/
theorem bind_fit {F E : Expr} {M1 M2 : W} (h1 : ow M1 = NM.nmask F) (h2 : ow M2 = NM.nmask E) (F2 : W) :
    (M2.toNat < 2 ^ 63 → ow (M2 >>> (1 : Nat) ||| M1) = (ow (M1 ||| M2 >>> (1 : Nat))).clip (max (NM.rng F) (dr (NM.rng E)))) ∧
    (2 ^ 63 ≤ M2.toNat →
      (max (NM.rng F) (dr (NM.rng E)) < 64 → ow (shM M2 F2 &&& ((1 : W) <<< max (NM.rng F) (dr (NM.rng E)) - 1) ||| M1) = (ow (M1 ||| shM M2 F2)).clip (max (NM.rng F) (dr (NM.rng E)))) ∧
      (¬ max (NM.rng F) (dr (NM.rng E)) < 64 → ow (shM M2 F2 ||| M1) = (ow (M1 ||| shM M2 F2)).clip (max (NM.rng F) (dr (NM.rng E))))) := by
  have f1 : (ow M1).clip (NM.rng F) = ow M1 := by rw [h1]; exact NM.nmask_fit F
  have f2 : (ow M2).clip (NM.rng E) = ow M2 := by rw [h2]; exact NM.nmask_fit E
  have rb := NM.rng_le E
  constructor
  · intro lt
    have d := ow_down1 lt 0
    rw [BitVec.or_comm M1, ow_or, d]
    have fd : ((ow M2).down 0).clip (dr (NM.rng E)) = (ow M2).down 0 := NM.Mask.fit_down f2 (by show decide (2 ^ 63 ≤ M2.toNat) = false; exact decide_eq_false (by omega)) (Nat.mod_lt _ (Nat.two_pow_pos 63)) (by unfold dr; omega) 0
    rw [Nat.max_comm]; exact (NM.Mask.fit_or fd f1).symm
  · intro ge
    refine ⟨fun lt => ?_, fun nlt => ?_⟩
    · rw [ow_or, ow_clip1 (by omega), ow_or M1]
      exact NM.Mask.clip_half f1 (Nat.le_max_left _ _) (by omega)
    · rw [BitVec.or_comm M1]; exact ow_clip2 (by omega) _

set_option maxHeartbeats 1600000 in
/-- **`fe_bind_wide`.** -/
theorem bind_wide_wp (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} {N f a Mf Ma Ff Fa : W} {F E : Expr} (h1 : 2 ^ 31 ≤ N.toNat) (h2 : N.toNat < 2 ^ 32) (h16 : N.toNat % 16 = 0) (hw : WmN s.mem) (hf : MW C s.mem f Mf Ff) (ha : MW C s.mem a Ma Fa)
    (e1 : ow Mf = NM.nmask F) (e2 : Cm Ma Fa (NM.nmaskF E)) :
    wp (Nm.l_fe_bind_wide C N f a (nw (max (NM.rng F) (dr (NM.rng E))))) (fun _ s' => ∃ M Fr M' F', Cm M' F' ((ow Ma).down Fa.toNat, (ow Ma).fdown Fa.toNat) ∧ ow M = (ow (Mf ||| M')).clip (max (NM.rng F) (dr (NM.rng E))) ∧
      Fcut M Fr (min Ff.toNat F'.toNat) ∧ MRes C N M Fr s s') X s := by
  have rl : max (NM.rng F) (dr (NM.rng E)) ≤ 65535 := by have := NM.rng_le F; have := dr_le (NM.rng_le E); omega
  obtain ⟨b1, b2⟩ := bind_fit e1 e2.1 Fa
  obtain ⟨n1, n2, n3⟩ := e2.no
  generalize max (NM.rng F) (dr (NM.rng E)) = r at rl b1 b2 ⊢
  dsimp only [Nm.l_fe_bind_wide, Nm.s_fe_bind_wide]
  refine wp_retS (wp_call ((nd_mask_wp (s := s.dec) (ha.at hA hw)).imp ?_ fun _ _ _ x => wp_throw x))
  rintro _ s1 ⟨q1, m1, g1⟩
  have q1 := q1.symm; subst q1
  have m1 : s1.mem = s.mem := m1
  have g1 : s1.ffi = s.ffi := g1
  refine wp_popS (wp_seqI (fun vs s2 => ∃ M'' M' F0 F', Cm M' F' ((ow Ma).down Fa.toNat, (ow Ma).fdown Fa.toNat) ∧ ow (M'' ||| Mf) = (ow (Mf ||| M')).clip r ∧ (2 ^ 63 ≤ (M'' ||| Mf).toNat → F0.toNat = F'.toNat) ∧
    (M''.toNat < 2 ^ 63 → F0 = 4294967295) ∧ vs = [F0, M'', N, f, a, nw r] ∧ Still s s2) ?_ ?_)
  · refine wp_ite (fun g => ?_) fun g => ?_ <;> rw [BitVec.le_def, show (9223372036854775808 : W).toNat = 2 ^ 63 by decide] at g
    · obtain ⟨b4, b5⟩ := b2 g
      have cm := Cm.down2 (F := Fa) g n2
      refine wp_seqS (wp_call ((nd_far_wp (s := s1.dec) (M := Ma) (F := Fa) (by show WmN s1.mem; rw [m1]; exact hw) (by show MW C s1.mem _ _ _; rw [m1]; exact ha)).imp ?_ fun _ _ _ x => wp_throw x))
      rintro _ s2 ⟨q2, m2, g2⟩
      have q2 := q2.symm; subst q2
      have m2 : s2.mem = s.mem := m2.trans m1
      have g2 : s2.ffi = s.ffi := g2.trans g1
      refine wp_pure ?_
      show wp _ _ _ _
      nrm
      refine wp_ite (fun g2 => ?_) fun g2 => ?_ <;> rw [BitVec.lt_def, nw_toNat (by omega), show (64 : W).toNat = 64 from rfl] at g2
      · refine wp_ite (fun g3 => wp_pure ?_) fun g3 => absurd (by rw [nw_toNat (by omega)]; exact g2) g3
        have b4 := b4 g2
        refine ⟨shM Ma Fa &&& ((1 : W) <<< r - 1), _, _, _, cm, b4, fun q => ?_, fun _ => rfl, by rw [nw_toNat (by omega)]; rfl, m2, by assumption⟩
        have := ow_ovf.2 q
        rw [b4] at this
        unfold NM.Mask.clip at this
        rw [ite_eq_left (by omega)] at this
        exact nomatch this
      · refine wp_pure ⟨_, _, _, _, cm, b5 g2, fun _ => rfl, fun q => ?_, rfl, m2, by assumption⟩
        have := shM_nat Ma Fa; omega
    · exact wp_pure ⟨_, _, _, _, Cm.down1 (by omega), b1 (by omega), fun _ => rfl, fun _ => rfl, rfl, m1, g1⟩
  rintro vs s2 ⟨M'', M', F0, F', d1, d2, d3, d4, rfl, m2, g2⟩
  nrm
  refine wp_call ((nd_mask_wp (s := s2.dec) (N := f) (M := Mf) (by show MaskAt C s2.mem _ _; rw [m2]; exact hf.at hA hw)).imp ?_ fun _ _ _ x => wp_throw x)
  rintro _ s3 ⟨q1, m3, g3⟩
  have q1 := q1.symm; subst q1
  have m3 : s3.mem = s.mem := m3.trans m2
  have g3 : s3.ffi = s.ffi := g3.trans g2
  refine wp_popS (wp_call ((nd_far_wp (s := s3.dec) (M := Mf) (F := Ff) (by show WmN s3.mem; rw [m3]; exact hw) (by show MW C s3.mem _ _ _; rw [m3]; exact hf)).imp ?_ fun _ _ _ x => wp_throw x))
  rintro _ s4 ⟨q4, m4, g4⟩
  have q4 := q4.symm; subst q4
  have m4 : s4.mem = s.mem := m4.trans m3
  have g4 : s4.ffi = s.ffi := g4.trans g3
  refine wp_popS (wp_seqI (fun vs s5 => ∃ x Fr, vs = [x, Mf, Fr, M'', N, f, a, nw r] ∧ Fr.toNat = min Ff.toNat F0.toNat ∧ Still s s5) ?_ ?_)
  · refine wp_ite (fun g => wp_pure ⟨_, _, rfl, ?_, m4, g4⟩) fun g => wp_pure ⟨_, _, rfl, ?_, m4, g4⟩ <;> (rw [BitVec.lt_def] at g; omega)
  rintro vs s5 ⟨x, Fr, rfl, eF, m5, g5⟩
  nrm
  have cF : Fcut (M'' ||| Mf) Fr (min Ff.toNat F'.toNat) := by
    obtain ⟨c1, c2⟩ := fcut_min d4 hf.1 (F := Fr) (by omega)
    exact ⟨fun q => by rw [eF, d3 q], c2⟩
  refine wp_call ((nd_setmask_wp (s := s5.dec) hA hX ⟨cF.2, by have := hf.2.1; omega⟩ h1 h2 h16 (by show WmN s5.mem; rw [m5]; exact hw) (.inr ⟨Mf, Ff, by show MW C s5.mem _ _ _; rw [m5]; exact hf⟩) (.inr ⟨Ma, Fa, by show MW C s5.mem _ _ _; rw [m5]; exact ha⟩) (.inl rfl)).imp ?_ fun _ _ _ x => wp_throw x)
  intro _ s6 r'
  refine wp_pure ?_
  have m4' : s5.dec.mem = s.mem := m5
  have g4' : s5.dec.ffi = s.ffi := g5
  exact ⟨_, Fr, M', F', d1, d2, cF, r'.ffi.trans g4', r'.mw, fun N' M' F' n1 n2 na n3 hh => r'.old N' M' F' n1 n2 na n3 (by rw [m4']; exact hh), by have := r'.fr; rw [m4'] at this; exact this, r'.n⟩

section
variable {f a : W} {F E : Expr} {sl' : Nat → W} {i k : Nat} {s s1 : St σ} {k1 k2 i1 i2 : Nat} {l1 l2 M1 M2 Fr1 Fr2 c1 c2 : W}

set_option maxHeartbeats 1600000 in
/-- **`fe_bind_w`**: a part has a wide mask. -/
theorem fe_bind_w_wp (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (hf : DropOk s.ffi relName) (hk : IsB k)
    (b : BinS C A env cnt ps n P sl sl' hn k f a 0 (((l1 ||| l2) &&& 5) ||| (l1 &&& l2 &&& 2)) (bdT k F E) (max (NM.rng F) (dr (NM.rng E))) i s s1) (hF : Den C s.mem A (2 ^ 31 + 16 * cnt) f F) (hE : Den C s.mem A (2 ^ 31 + 16 * cnt) a E)
    (pf : Part C s.mem A env ps n f F k1 l1 M1 Fr1 i1 c1) (pe : Part C s.mem A env ps n a E k2 l2 M2 Fr2 i2 c2) {q : W} {Q : W → St σ → Prop} (hK : ∀ s', LnPost C A env cnt ps n P k f a 0 (bdT k F E) i s s' → wp (goLine C q) Q X s') :
    wp (Nm.l_fe_bind_w C q (nw (2 ^ 31 + 16 * cnt)) f a) Q X s1 := by
  have c27 := b.c27
  have hNB : (nw (2 ^ 31 + 16 * cnt)).toNat = 2 ^ 31 + 16 * cnt := nw_toNat (by omega)
  have rl : max (NM.rng F) (dr (NM.rng E)) ≤ 65535 := by have := NM.rng_le F; have := dr_le (NM.rng_le E); omega
  obtain ⟨-, -, w, w1, w2⟩ := row_new (C := C) (B := 2 ^ 31 + 16 * cnt + 16) hA (m := s1.mem) (N := nw (2 ^ 31 + 16 * cnt)) (by omega) (by omega) (by omega) (by omega) b.ha b.hb b.hc b.k13 b.f8 rl b.hm.w0 b.hm.w1
  dsimp only [Nm.l_fe_bind_w, Nm.s_fe_bind_w]
  refine wp_ev (a := w) (by exact w1) (wp_retS (wp_seqS ?_))
  rw [w2]
  refine wp_call ((bind_wide_wp (s := s1.dec) hA hX (by omega) (by omega) (by omega) (b.hm.wm b.h c27) (b.hm.msk b.h c27 pf.lo b.ha pf.al pf.msk) (b.hm.msk b.h c27 pe.lo b.hb pe.al pe.msk) pf.val.mask.1 pe.val.mask).imp ?_ fun _ _ _ x => wp_throw x)
  rintro _ s2 ⟨M, Fr, M', F', d1, d2, d3, hM⟩
  have b' := b.dec
  have R := b'.hm.rdy hA b'.h c27 b'.hφ hM hF hE pf pe
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  refine wp_ev (a := nw i1) (by exact R.rf) (wp_ev (a := nw i2) (by exact R.ra) (wp_call ((pun_wp (s := s2.dec) hA hX (hf.same R.ffi) R.sets R.pun R.la R.lb).imp ?_ fun _ _ _ x => wp_throw x)))
  rintro w s3 ⟨j, ps', n', P', rfl, j1, hP, u1, u2⟩
  exact b'.fin hA hM ⟨hP.ffi, hP.fr, hP.nn, hP.pp, hP.ext, hP.sets, hP.pun⟩ j1 (pf.val.bind hk pe.val u1 u2 d1 d2 d3) hK (fun s4 h4 => wp_popS (line_call (Q' := popQ List.tail (retQ Q)) h4 fun _ _ q => q)) ⟨rfl, rfl⟩
end

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6400000 in
/-- **`fe_bind`**, but for the call that makes room. -/
theorem fe_bind_core (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} (hf : DropOk s.ffi relName) {k : Nat} (hk : IsB k) (h : NdM C s.mem A env cnt ps n P sl hn) {f a : W} {F E : Expr}
    (hF : Den C s.mem A (2 ^ 31 + 16 * cnt) f F) (hE : Den C s.mem A (2 ^ 31 + 16 * cnt) a E) (cF : F.hasFvar = false) (cE : E.hasFvar = false) {i : Nat} (hi : i < 2 ^ 30) {q : W} {Q : W → St σ → Prop}
    (hK : ∀ s', LnPost C A env cnt ps n P k f a 0 (bdT k F E) i s s' → wp (goLine C q) Q X s') (hroom : ∀ s', Still s s' → limF hn ≤ cnt → wp (Nm.l_fe_bind_room C q (nw k) f a (nw i)) Q X s') :
    wp (Nm.l_fe_bind C q (nw k) f a (nw i)) Q X s := by
  have hk13 : k ≤ 13 := by rcases hk with rfl | rfl <;> decide
  have hk4 : 4 ≤ k ∧ k ≤ 7 ∧ k ≠ 7 ∧ k ≠ 4 ∧ k ≠ 9 := by rcases hk with rfl | rfl <;> decide
  have hNB : (nw (2 ^ 31 + 16 * cnt)).toNat = 2 ^ 31 + 16 * cnt := by have := h.t.tab.cap; exact nw_toNat (by omega)
  have hcap := h.t.tab.cap; have hpos := h.t.pos; have h28 := h.t.hn28
  obtain ⟨_, _, _, _, rf, -⟩ := hF.view
  obtain ⟨_, _, _, _, ra, -⟩ := hE.view
  have f1 := rf.lo; have f2 := rf.hi; have f3 := rf.bd; have a1 := ra.lo; have a2 := ra.hi; have a3 := ra.bd
  have hv : View A (Den C s.mem A (2 ^ 31 + 16 * cnt)) (nw (2 ^ 31 + 16 * cnt)) f a 0 k (bdT k F E) := view_bind hk (by omega) (by omega) hF hE
  have hkc := view_kch hv hk13 f2 a2 (by decide)
  rw [hNB] at hkc
  have hkv := mkey_kch (k := k) (a := f) (b := a) (c := 0) hk13 f2 a2 (by decide)
  rw [ite_eq_left ⟨hk4.1, hk4.2.1⟩, ite_eq_right hk4.2.2.1] at hkv
  have hKA := mkey_keyA (a := f) (b := a) (k := k) (c := 0) hk13 (by decide)
  have hky : mkey k f a 0 = (f ||| a <<< (32 : Nat), nw k <<< (32 : Nat)) := by
    unfold mkey; rw [ite_eq_right hk4.2.2.2.1]; exact congrArg _ BitVec.zero_or
  rw [hky] at hkc hkv hKA
  dsimp only [Nm.l_fe_bind, Nm.s_fe_bind]
  simp only [hsh_eq, htg_eq]
  generalize hkk : ((f ||| a <<< (32 : Nat), nw k <<< (32 : Nat)) : W × W) = ky at hky hkc hkv hKA ⊢
  have k1 : ky.1 = f ||| a <<< (32 : Nat) := by rw [← hkk]
  have k2 : ky.2 = nw k <<< (32 : Nat) := by rw [← hkk]
  have hz : kch ky ≠ 0 := by omega
  have hr := hkc.resolve_left hz
  have hl : loc ky + 16 < 2 ^ 29 := by unfold loc; omega
  refine wp_retS ?_
  -- where the probe starts
  refine wp_seqI (fun vs s1 => vs = [hsh ky >>> (32 : Nat), htg ky, slA (loc ky), f ||| a <<< (32 : Nat), q, nw k, f, a, nw i] ∧ Still s s1) ?_ ?_
  · refine wp_popS (wp_seqI (fun vs s1 => ∃ M : W, M.toNat = kch ky ∧ vs = [M, hsh ky >>> (32 : Nat), htg ky, hsh ky, f ||| a <<< (32 : Nat), q, nw k, f, a, nw i] ∧ Still s s1) ?_ ?_)
    · refine wp_ite (fun g => wp_pure ⟨a, ?_, rfl, rfl, rfl⟩) fun g => wp_pure ⟨f, ?_, rfl, rfl, rfl⟩ <;> rw [BitVec.lt_def] at g <;> omega
    rintro vs s1 ⟨M, hM, rfl, st⟩
    nrm
    refine wp_pure ?_
    rw [loc_slot hM hr.1 (by omega) hr.2.2]
    exact ⟨rfl, st⟩
  rintro vs s1 ⟨rfl, m1, g1⟩
  nrm
  have p0 : path ky hn 0 = loc ky := (path_kid hz (Nat.zero_lt_succ 15)).trans (Nat.add_zero _)
  have p1 : endA ky 0 = slA (loc ky + 16) := by unfold endA; rw [ite_eq_right hz, ite_eq_left (Nat.zero_lt_succ 15)]
  rw [slA_end hl, ← p1, ← p0]
  -- the probe
  have T : NdT C s1.mem sl cnt hn := by rw [m1]; exact h.t.toNdT
  refine wp_popS (wp_seqS (probe_wp (k0 := ky.1) (k1 := ky.2) (R := [f ||| a <<< (32 : Nat), q, nw k, f, a, nw i]) hA T hpos (by show kch ky < _; omega)
    (fun _ _ _ q => absurd (show ktg ky = 4 from q.1) (by rw [← hky, mkey_tag hk13 (by decide)]; exact fun e => hk4.2.2.2.1 (nw_inj (by omega) (by decide) e))) ?_ ?_))
  · intro j s2 e x j0 j1 ⟨m2, g2⟩
    have c27 : j < 2 ^ 27 := by omega
    have hid := nid_nat c27
    obtain ⟨w1, w2⟩ := slot_rd c27 (keyOf s1.mem j)
    nrm
    rw [w1]
    obtain ⟨d1, d0⟩ := dom_w1 (C := C) hA (N := nid j) (by omega) (by omega) (by omega)
    have r12 := (row_rd (C := C) s2.mem (N := nid j) (by omega) (by omega) d1).2.2.2.2
    refine wp_ite (fun g => ?_) fun g => wp_pure ⟨rfl, ⟨m2, g2⟩, fun x => g (by rw [x])⟩
    have e0 : enc j (keyOf s1.mem j) - htg (ky.1, ky.2) = nid j := by rw [← g]; exact w2
    rw [e0]
    refine wp_ev (a := s1.mem (nid j)) (by show ld64 C s2.mem _ = _; rw [m2]; exact ld64_dom d0) (wp_ite (fun g2' => ?_) fun g2' => wp_pure ⟨rfl, ⟨m2, g2⟩, fun x => g2' (((Prod.mk.inj x).1).trans k1)⟩)
    have ke := key_eq hKA (m := s1.mem) (n := j) (g2'.trans k1.symm)
    rw [ite_eq_right (fun x : nw k = (4 : W) => hk4.2.2.2.1 (nw_inj (by omega) (by decide) x))] at ke
    refine wp_ev r12 (wp_ite (fun g4 => ?_) fun g4 => wp_pure ⟨rfl, ⟨m2, g2⟩, fun x => g4 ?_⟩)
    · -- it is there
      rw [m2] at g4
      have hk' := ke.2 (g4.trans k2.symm)
      have ms : s2.dec.mem = s.mem := m2.trans m1
      have gs : s2.dec.ffi = s.ffi := g2.trans g1
      have hd : Den C s.mem A (2 ^ 31 + 16 * cnt) (nid j) (bdT k F E) := by
        obtain ⟨t', ht'⟩ := h.d j j0 j1
        obtain ⟨k', a', b', c', r', hq', v'⟩ := ht'.view
        have rl := (row_rd (C := C) s.mem r'.hi r'.al (dom_w1 hA r'.lo r'.hi r'.al).1).2.2.1
        rw [m1] at hk'
        have e := (r'.key hA (by omega) hq').symm.trans (hk'.trans hky.symm)
        have aN := (node_ad (N := nid j) r'.hi)
        have a4 := aN 4 (by decide); have a8 := aN 8 (by decide)
        rw [show (4 : W).toNat = 4 from rfl] at a4; rw [show (8 : W).toNat = 8 from rfl] at a8
        obtain ⟨rfl, rfl, rfl, e4'⟩ := mkey_inj hq' hk13 (ld32_lt (by omega) r'.a) (ld32_lt (by omega) r'.b) (ld32_lt (by omega) r'.c) f2 a2 (by decide) e
        exact .of_view r' (view_mv v' (view_c hv e4'))
      rw [Fd_hit hctx]
      refine wp_popS (wp_call ((fe_hit_wp (s := s2.dec) (Q := Q) hA (by rw [ms]; exact h) j0 j1 (by rw [ms]; exact hd) hi fun s' q' => hK s' (.src ⟨ms, gs⟩ q')).imp ?_ fun _ _ _ x => wp_throw x))
      intro w s3 q'
      exact wp_pure ⟨w, rfl, q'⟩
    · rw [m2]; exact (ke.1 x).trans k2
  intro ix e s2 i1 i2 i3 ⟨m2, g2⟩
  replace m2 := m2.trans m1; replace g2 := g2.trans g1
  rw [m1] at i3
  clear T m1 g1
  show wp _ _ _ _
  nrm
  refine wp_ev (a := nw (2 ^ 31 + 16 * cnt)) (by show ld64 C s2.mem _ = _; rw [m2, glb hA _ _ (by decide) (by decide) (by decide), h.t.nd]) (wp_ev (a := nw (2 ^ 31 + 16 * limF hn)) (by show ld64 C s2.mem _ = _; rw [m2, glb hA _ _ (by decide) (by decide) (by decide), h.t.lim]) (wp_ite (fun g => ?_) fun g => ?_))
  · -- the table is full
    have hlim : limF hn ≤ 117440512 := by unfold limF; split <;> omega
    rw [BitVec.le_def, hNB, nw_toNat (by omega)] at g
    rw [Fd_bind_room hctx]
    exact wp_popS (wp_call ((hroom s2.dec ⟨m2, g2⟩ (by omega)).imp (fun w s' q' => wp_pure q') fun _ _ _ x => wp_throw x))
  have hr' : cnt < limF hn := by
    have hlim : limF hn ≤ 117440512 := by unfold limF; split <;> omega
    rw [BitVec.le_def, hNB, nw_toNat (by omega)] at g; omega
  have hlim : limF hn ≤ 117440512 := by unfold limF; split <;> omega
  have hlim8 : limF hn ≤ hn := by unfold limF; split <;> omega
  have c27 : cnt < 2 ^ 27 := by omega
  have enB : nw (2 ^ 31 + 16 * cnt) = nid cnt := BitVec.eq_of_toNat_eq (by rw [hNB, nid_nat c27])
  have hb := h.t.tab.bound hpos (k := ky) (by omega) i1
  have hj : path ky hn ix < 2 ^ 29 := by omega
  obtain ⟨m3, m4, w1, w2, hrest⟩ := mid_writes hA h.t c27 (ix := ix) hi hj f a
  obtain ⟨kf, l1, M1, Fr1, j1, cf, pf⟩ := h.e.part hA hF
  obtain ⟨ka, l2, M2, Fr2, j2, ca, pe⟩ := h.e.part hA hE
  obtain ⟨b1, o1, rfl⟩ := fl_closed pf.val.fl cF
  obtain ⟨b2, o2, rfl⟩ := fl_closed pe.val.fl cE
  refine wp_upd (m := m3) (by show st32 C s2.mem _ _ = _; rw [m2, enB]; exact (congrArg _ (enc_eq cnt ky)).trans w1) (wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_)
  rw [show nw (2 ^ 31 + 16 * cnt) + 16 = nw (2 ^ 31 + 16 * cnt + 16) from (BitVec.ofNat_add _ _).symm]
  refine wp_upd (m := m4) (by exact w2) (xnext_pop hA hi fun m5 hx5 => ?_)
  nrm
  obtain ⟨mA, w3, frA, hmid⟩ := hrest m5 hx5
  have rw1 : ∀ {N : W} {t : Expr}, Den C s.mem A (2 ^ 31 + 16 * cnt) N t → ld64 C mA (N + 8) = some (s.mem (w1A N)) := fun {N t} hd => by
    obtain ⟨_, _, _, _, r, -⟩ := hd.view
    have r1 := r.lo; have r2 := r.hi; have r3 := r.bd; have r4 := r.al
    have aw := w1A_toNat (N := N) (by omega)
    rw [(row_rd (C := C) mA r2 r4 (dom_w1 hA r1 r2 r4).1).2.2.2.2, frA _ (by unfold InT; omega) (by omega) (by unfold Prs; omega) (by omega)]
  refine wp_st64 (hA _ (by omega) (by omega) (by omega)) ?_
  refine wp_ev (a := s.mem (w1A f)) (by show ld64 C (upd1 m5 _ _) _ = _; rw [← w3]; exact rw1 hF) (wp_ev (a := s.mem (w1A a)) (by show ld64 C (upd1 m5 _ _) _ = _; rw [← w3]; exact rw1 hE) ?_)
  -- the second word
  have rb := NM.rng_le E; have rf' := NM.rng_le F; have rd := dr_le rb
  have hRR : max (dr (NM.rng E)) (NM.rng F) = max (NM.rng F) (dr (NM.rng E)) := Nat.max_comm _ _
  have hch : Ch C s.mem k f 0 0 := ⟨fun _ => rfl, fun x => absurd x hk4.2.2.2.1⟩
  refine wp_seqI (fun vs s3 => vs = [nw (2 ^ 31 + 16 * cnt), e, hsh ky >>> (32 : Nat), htg ky, slA (path ky hn ix), f ||| a <<< (32 : Nat), q, nw k, f, a, nw i] ∧
    ∃ s2', BinS C A env cnt ps n P sl (fun j => if j = path ky hn ix then enc cnt ky else sl j) hn k f a 0 (((flw b1 o1 false ||| flw b2 o2 false) &&& 5) ||| (flw b1 o1 false &&& flw b2 o2 false &&& 2)) (bdT k F E) (max (NM.rng F) (dr (NM.rng E))) i s s2' ∧
      ∃ M Fr M' F', Cm M' F' ((ow M2).down Fr2.toNat, (ow M2).fdown Fr2.toNat) ∧ ow M = (ow (M1 ||| M')).clip (max (NM.rng F) (dr (NM.rng E))) ∧
        Fcut M Fr (min Fr1.toNat F'.toNat) ∧ MRes C (nw (2 ^ 31 + 16 * cnt)) M Fr s2' s3) ?_ ?_
  · refine wp_popS (wp_seqI (fun vs s3 => vs = [nw (dr (NM.rng E)), ((s.mem (w1A f) ||| s.mem (w1A a)) &&& (1 : W) <<< (40 : Nat)) ||| (s.mem (w1A f) &&& s.mem (w1A a) &&& (2 : W) <<< (40 : Nat)) ||| nw k <<< (32 : Nat), s.mem (w1A a), s.mem (w1A f),
      nw (2 ^ 31 + 16 * cnt), e, hsh ky >>> (32 : Nat), htg ky, slA (path ky hn ix), f ||| a <<< (32 : Nat), q, nw k, f, a, nw i] ∧ s3.mem = mA ∧ s3.ffi = s.ffi) ?_ ?_)
    · rw [pe.wo.rg]
      refine wp_ite (fun g => wp_pure ⟨?_, w3.symm, g2⟩) fun g => wp_ite (fun g3 => wp_pure ⟨?_, w3.symm, g2⟩) fun g3 => wp_pure ⟨?_, w3.symm, g2⟩
      · have : NM.rng E = 0 := nw_inj (by omega) (by decide) g
        rw [this]; rfl
      · have h0 : NM.rng E ≠ 0 := fun c => g (by rw [c]; rfl)
        have h1 : NM.rng E ≠ 65535 := fun c => g3 (by rw [c]; rfl)
        have : nw (NM.rng E) - 1 = nw (dr (NM.rng E)) := BitVec.eq_of_toNat_eq (by
          unfold dr; rw [BitVec.toNat_sub, nw_toNat (by omega), nw_toNat (by omega), show (1 : W).toNat = 1 from rfl]; omega)
        rw [this]
      · have : NM.rng E = 65535 := nw_inj (by omega) (by decide) (Decidable.byContradiction g3)
        rw [this]; rfl
    rintro vs s3 ⟨rfl, m5, g5⟩
    nrm
    refine wp_seqI (fun vs s4 => vs = [nw (max (NM.rng F) (dr (NM.rng E))), ((s.mem (w1A f) ||| s.mem (w1A a)) &&& (1 : W) <<< (40 : Nat)) ||| (s.mem (w1A f) &&& s.mem (w1A a) &&& (2 : W) <<< (40 : Nat)) ||| nw k <<< (32 : Nat), s.mem (w1A a), s.mem (w1A f),
      nw (2 ^ 31 + 16 * cnt), e, hsh ky >>> (32 : Nat), htg ky, slA (path ky hn ix), f ||| a <<< (32 : Nat), q, nw k, f, a, nw i] ∧ s4.mem = mA ∧ s4.ffi = s.ffi) ?_ ?_
    · rw [pf.wo.rg]
      have mx := nw_max rd rf'
      rw [hRR] at mx
      refine wp_ite (fun g => wp_pure ⟨?_, m5, g5⟩) fun g => wp_pure ⟨?_, m5, g5⟩
      · rw [mx, ite_eq_left g]
      · rw [mx, ite_eq_right g]
    rintro vs s4 ⟨rfl, m6, g6⟩
    nrm
    rw [bind_word pf.wo pe.wo]
    refine wp_st64 (dom_w1 (N := nw (2 ^ 31 + 16 * cnt)) hA (by omega) (by omega) (by omega)).1 ?_
    generalize hs3 : (⟨upd1 s4.mem (nw (2 ^ 31 + 16 * cnt) + 8) _, s4.clock, s4.ffi⟩ : St σ) = s3
    have b : BinS C A env cnt ps n P sl (fun j => if j = path ky hn ix then enc cnt ky else sl j) hn k f a 0 (((flw b1 o1 false ||| flw b2 o2 false) &&& 5) ||| (flw b1 o1 false &&& flw b2 o2 false &&& 2)) (bdT k F E) (max (NM.rng F) (dr (NM.rng E))) i s s3 := by
      refine ⟨h, hr', hk13, hk4.2.2.2.2, f2, a2, by decide, by rw [flw_join]; exact flw_lt _ _ _, hv, hch, by rw [hky]; exact .inl ⟨ix, i1, i2, rfl⟩, by rw [hky]; exact i3, ?_, by rw [← hs3]; show SameF s.ffi s4.ffi; rw [g6]; exact .refl _⟩
      rw [← hs3]
      show Mid C s.mem (upd1 s4.mem _ _) _ _ _ _ _ _ _ _ _
      rw [m6]; exact hmid k _ _ _
    clear hs3
    -- the mask
    have wm3 := b.hm.wm h c27
    have mf := b.hm.msk h c27 f1 f2 pf.al pf.msk; have ma := b.hm.msk h c27 a1 a2 pe.al pe.msk
    obtain ⟨wf, x1, x2⟩ := mf.two hA wm3
    obtain ⟨wa, y1, y2⟩ := ma.two hA wm3
    refine wp_ev (a := wa) (by exact y1) (wp_ev (a := wf) (by exact x1) ?_)
    refine wp_ite (fun g => ?_) fun g => ?_
    · rw [Fd_bind_w hctx]
      refine wp_popS (wp_call ((fe_bind_w_wp (s1 := s3.dec) (Q := Q) hA hX hf hk b.dec hF hE pf pe hK).imp ?_ fun _ _ _ x => wp_throw x))
      intro w s' q'
      exact wp_pure q'
    · rw [BitVec.lt_def, show (2147483647 : W).toNat = 2 ^ 31 - 1 from rfl, BitVec.toNat_or] at g
      have o1 := Nat.left_le_or (n := wa.toNat) (m := wf.toNat); have o2 := Nat.right_le_or (n := wa.toNat) (m := wf.toNat)
      obtain ⟨x3, rfl⟩ := x2.resolve_right fun c => by have := c.1; omega
      obtain ⟨y3, rfl⟩ := y2.resolve_right fun c => by have := c.1; omega
      obtain ⟨d0, d1, d2⟩ := clip_bind pf.val.mask.1 pe.val.mask.1 x3 y3 0
      obtain ⟨m', e1, e2⟩ := mst (C := C) (s := s3) (N := nw (2 ^ 31 + 16 * cnt)) (w := wa >>> (1 : Nat) ||| wf) (M := wa >>> (1 : Nat) ||| wf) (F := 4294967295) hA ⟨fun _ => rfl, by decide⟩ (by omega) (by omega) (by omega) (by omega) wm3 (.inl ⟨d0, rfl⟩)
      exact wp_upd (m := m') e1 (wp_pure ⟨rfl, s3, b, _, _, _, _, Cm.down1 (by omega), d2, ⟨fun q => by omega, fun _ => rfl⟩, e2 _⟩)
  rintro vs s4 ⟨rfl, s3, b, M, Fr, M', F', d1, d2, d3, hM⟩
  nrm
  -- the parameter set
  have R := b.hm.rdy hA h c27 b.hφ hM hF hE pf pe
  have rP : PuRes C ps n P s4 s4 ps n P := .refl R.sets R.pun
  have hcp := R.sets.cap
  have sz : ∀ L, SubL (ps 0) L := fun L x hx => by rw [R.sets.z] at hx; cases hx
  have hval : ∀ L, SubL (ps j1) L → SubL (ps j2) L → NVal A env L (bdT k F E) (((flw b1 o1 false ||| flw b2 o2 false) &&& 5) ||| (flw b1 o1 false &&& flw b2 o2 false &&& 2)) (max (NM.rng F) (dr (NM.rng E))) M Fr := fun L u1 u2 =>
    pf.val.bind hk pe.val u1 u2 d1 d2 d3
  refine wp_ev (a := nw j1) (by exact R.rf) (wp_ev (a := nw j2) (by exact R.ra) (wp_popS ?_))
  refine wp_seqI (fun vs s5 => ∃ j v, j < n ∧ SubL (ps j1) (ps j) ∧ SubL (ps j2) (ps j) ∧ vs = [v, nw j, nw (2 ^ 31 + 16 * cnt), e, hsh ky >>> (32 : Nat), htg ky, slA (path ky hn ix), f ||| a <<< (32 : Nat), q, nw k, f, a, nw i] ∧ Still s4 s5) ?_ ?_
  · refine wp_ite (fun g => wp_ite (fun g2 => wp_pure ?_) fun g2 => wp_ite (fun g3 => wp_pure ?_) fun g3 => ?_) fun g => wp_pure ?_
    · have : j2 = 0 := nw_inj (by have := R.lb; omega) (by decide) g2
      exact ⟨j1, _, R.la, fun _ x => x, by rw [this]; exact sz _, rfl, rfl, rfl⟩
    · have : j1 = 0 := nw_inj (by have := R.la; omega) (by decide) g3
      exact ⟨j2, _, R.lb, by rw [this]; exact sz _, fun _ x => x, rfl, rfl, rfl⟩
    · rw [Fd_fin_pun hctx]
      refine wp_call ((fe_fin_pun_wp (s2' := s4.dec) (Q := Q) hA hX hf b hM R (Nat.pos_of_ne_zero fun c => g3 (by rw [c]; rfl)) (Nat.pos_of_ne_zero fun c => g2 (by rw [c]; rfl)) hval hK ⟨rfl, rfl⟩).imp ?_ fun _ _ _ x => wp_throw x)
      intro w s' q'
      exact wp_pure q'
    · have g : nw j1 = nw j2 := Decidable.byContradiction g
      have : j1 = j2 := nw_inj (by have := R.la; omega) (by have := R.lb; omega) g
      exact ⟨j1, _, R.la, fun _ x => x, by rw [this]; exact fun _ x => x, rfl, rfl, rfl⟩
  rintro vs s5 ⟨j, v, hj', u1, u2, rfl, st⟩
  nrm
  exact b.fin hA hM rP hj' (hval _ u1 u2) hK (fun s6 h6 => line_call (Q := Q) h6 fun _ _ q => q) st

/-- **`fe_bind`.** -/
theorem fe_bind_wp (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} (hf : DropOk s.ffi relName) {k : Nat} (hk : IsB k) (h : NdM C s.mem A env cnt ps n P sl hn) {f a : W} {F E : Expr}
    (hF : Den C s.mem A (2 ^ 31 + 16 * cnt) f F) (hE : Den C s.mem A (2 ^ 31 + 16 * cnt) a E) (cF : F.hasFvar = false) (cE : E.hasFvar = false) {i : Nat} (hi : i < 2 ^ 30) {q : W} {Q : W → St σ → Prop}
    (hK : ∀ s', LnPost C A env cnt ps n P k f a 0 (bdT k F E) i s s' → wp (goLine C q) Q X s') : wp (Nm.l_fe_bind C q (nw k) f a (nw i)) Q X s := by
  refine fe_bind_core hctx hA hX hf hk h hF hE cF cE hi hK fun s1 ⟨m1, g1⟩ hl => ?_
  have c27 := h.t.tab.cap
  dsimp only [Nm.l_fe_bind_room, Nm.s_fe_bind_room]
  refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_retS (wp_seqS ?_))
  have pr : PrF s.mem (upd1 s1.mem 68719483496 q) := fun x hx => by
    rw [upd1_ne _ _ fun c => hx (by rw [c]; unfold Prs; decide), m1]
  refine wp_call ((nd_room_wp (s := St.dec ⟨upd1 s1.mem 68719483496 q, s1.clock, s1.ffi⟩) hA hX (by show DropOk s1.ffi _; rw [g1]; exact hf) (h.t.prs hA pr) hl).imp ?_ fun _ _ _ x => wp_throw x)
  rintro _ s2 ⟨g2, m2, sl', hn', T, hr⟩
  have g2 : SameF s.ffi s2.ffi := by rw [← g1]; exact g2
  have m2 : Fr (upd1 s1.mem 68719483496 q) s2.mem := m2
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  rw [Fd_bind hctx]
  have h' : NdM C s2.mem A env cnt ps n P sl' hn' := ⟨(h.e.prs hA (by omega) pr).frT hA (by omega) m2, T, fun j j0 j1 => (h.d j j0 j1).imp fun _ hd => (hd.prs pr).frT m2⟩
  obtain ⟨_, _, _, _, rf, -⟩ := hF.view
  refine wp_call ((fe_bind_core (s := s2.dec) (Q := Q) hctx hA hX (hf.same g2) hk h' ((hF.prs pr).frT m2) ((hE.prs pr).frT m2) cF cE hi (fun s' q' => hK s' (LnPost.room hA h g2 (fun x x1 x2 x3 x4 => ?_) (fun _ => ⟨rf.lo, rf.hi, rf.al⟩) q')) fun _ _ c => absurd hr (by omega)).imp ?_ fun _ _ _ x => wp_throw x)
  · show s2.mem x = _
    rw [m2 x x1 x2 x3, upd1_ne _ _ x4, m1]
  · intro w s' q'
    exact wp_pure q'
end
end ConPanqueque.Lift.Nd
#print axioms ConPanqueque.Lift.Nd.bind_wide_wp
#print axioms ConPanqueque.Lift.Nd.fe_bind_w_wp
#print axioms ConPanqueque.Lift.Nd.fe_bind_wp
