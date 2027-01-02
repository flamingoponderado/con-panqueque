import ConPanqueque.Lift.Checker.LnStep

/-!
# the application lines, after decoding

**`fe_app_wp`**: `fe_app` makes the node of an application, or finds it, notes it for its line, and goes on with the next line.  The next line is a hypothesis: whatever holds of `fe_line` in every
state with `LnPost` holds of this call.
-/

namespace ConPanqueque.Lift.Nd
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Front ConPanqueque.Lift.Lvl
open ConLeche
open NM.L2 (Atoms)

variable {σ : Type}

/-- The next line. -/
noncomputable def goLine (C : Ctx) (q : W) : PM σ W := Fd C Nm.prog (nm [102, 101, 95, 108, 105, 110, 101]) [q]

theorem Fd_hit {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 104, 105, 116]) [a0, a1, a2] = Nm.l_fe_hit C a0 a1 a2 := by
  unfold Fd; rw [Nm.F_fe_hit h]; rfl
theorem Fd_app {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 a3 : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 97, 112, 112]) [a0, a1, a2, a3] = Nm.l_fe_app C a0 a1 a2 a3 := by
  unfold Fd; rw [Nm.F_fe_app h]; rfl
theorem Fd_app_room {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 a3 : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 97, 112, 112, 95, 114, 111, 111, 109]) [a0, a1, a2, a3] = Nm.l_fe_app_room C a0 a1 a2 a3 := by
  unfold Fd; rw [Nm.F_fe_app_room h]; rfl
theorem Fd_app_w {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 a3 : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 97, 112, 112, 95, 119]) [a0, a1, a2, a3] = Nm.l_fe_app_w C a0 a1 a2 a3 := by
  unfold Fd; rw [Nm.F_fe_app_w h]; rfl
theorem Fd_fin_pun {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 a3 : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 102, 105, 110, 95, 112, 117, 110]) [a0, a1, a2, a3] = Nm.l_fe_fin_pun C a0 a1 a2 a3 := by
  unfold Fd; rw [Nm.F_fe_fin_pun h]; rfl

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {A : Atoms} {env : Env} {cnt : Nat} {ps : Nat → List W} {n P : Nat} {sl : Nat → W} {hn : Nat}

theorem LnPost.dec {k : Nat} {a b c : W} {t : Expr} {i : Nat} {s s' : St σ} (h : LnPost C A env cnt ps n P k a b c t i s s') : LnPost C A env cnt ps n P k a b c t i s s'.dec := by
  obtain ⟨w, m0, κ, h1, h2, h3⟩ := h
  exact ⟨w, m0, κ, h1, ⟨h2.ffi, h2.res⟩, h3⟩

theorem LnPost.src {k : Nat} {a b c : W} {t : Expr} {i : Nat} {s0 s s' : St σ} (hs : Still s0 s) (h : LnPost C A env cnt ps n P k a b c t i s s') : LnPost C A env cnt ps n P k a b c t i s0 s' := by
  obtain ⟨m0, f0⟩ := hs
  unfold LnPost at *; rw [← m0, ← f0]; exact h

/-- The tail call of the next line. -/
theorem line_call {q : W} {Q : W → St σ → Prop} {Q' : SR → St σ → Prop} {s : St σ} (h : wp (goLine C q) Q X s.dec) (hQ : ∀ w s', Q w s' → Q' (.retv w) s') :
    wp ((goLine C q).call (fun w => PM.pure (SR.retv w)) PM.throw) Q' X s :=
  wp_call (h.imp (fun w s' q => wp_pure (hQ w s' q)) fun _ _ _ x => wp_throw x)

/-- **`fe_hit`**: the node is there already. -/
theorem fe_hit_wp (hA : DomAll C) {s : St σ} (h : NdM C s.mem A env cnt ps n P sl hn) {k : Nat} {a b c : W} {t : Expr} {j i : Nat} (j0 : 0 < j) (j1 : j < cnt) (hd : Den C s.mem A (2 ^ 31 + 16 * cnt) (nid j) t) (hi : i < 2 ^ 30) {q : W} {Q : W → St σ → Prop}
    (hK : ∀ s', LnPost C A env cnt ps n P k a b c t i s s' → wp (goLine C q) Q X s') : wp (Nm.l_fe_hit C q (nid j) (nw i)) Q X s := by
  dsimp only [Nm.l_fe_hit, Nm.s_fe_hit]
  have c27 := h.t.tab.cap
  have hj := nid_nat (n := j) (by omega)
  have xn := xiA_nat hi; have xa := align8_toNat (xiA i)
  obtain ⟨m3, v1, v2, v3, v4⟩ := st32_frame (C := C) (m := s.mem) (a := xiA i) (nid j) (by omega) (hA _ (by omega) (by omega) (by omega))
  refine wp_upd (m := m3) (by exact v1) (wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_retS (xnext_in hA hi fun m5 hm => ?_)))
  show wp _ _ _ _
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_)
  have e92 : (68719483192 : W).toNat = 68719483192 := rfl
  have e36 : (68719483136 : W).toNat = 68719483136 := rfl
  have e84 : (68719483184 : W).toNat = 68719483184 := rfl
  refine line_call (Q := Q) (hK _ ?_) fun _ _ q => q
  obtain ⟨m6, hm6⟩ : ∃ m6, m6 = upd1 m5 68719483192 (m5 68719483192 + 1) := ⟨_, rfl⟩
  show LnPost C A env cnt ps n P k a b c t i s (St.dec ⟨upd1 m5 68719483192 (m5 68719483192 + 1), s.clock, s.ffi⟩)
  rw [← hm6]
  have o6 : ∀ q : W, q ≠ 68719483136 → q ≠ 68719483184 → q ≠ 68719483192 → m6 q = m3 q := fun q q1 q2 q3 => by rw [hm6]; exact (upd1_ne _ _ q3).trans (hm.out q q1 q2)
  have pr : PrF s.mem m6 := fun q hq => by
    unfold Prs at hq
    rw [o6 _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)), v4 _ (ne_of_toNat (by omega))]
  refine ⟨nid j, _, 0, pr, ⟨.refl _, .inl ⟨j, sl, hn, rfl, j0, j1, h.prs hA pr, hd.prs pr, fun _ _ _ _ => rfl⟩⟩, ⟨fun j' hj' => ?_, fun N hN hN2 => ?_, fun q q1 q2 q3 q4 q5 q6 => ?_⟩⟩
  · have a5 := xiA_nat hj'; have a6 := align8_toNat (xiA j')
    refine (ld32_congr (m := m3) (by omega) (o6 _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)))).trans ?_
    by_cases c : j' = i
    · subst c; rw [ite_eq_left rfl, v2, lo32_of (by omega)]
    · rw [ite_eq_right c, v3 _ (by omega) (ne_of_toNat (by omega))]
  · show m6 _ = _
    rw [hm6, upd1_ne _ _ (by decide)]; exact hm.cnt N hN ((v4 _ (ne_of_toNat (by omega))).trans hN2)
  · exact (o6 q q3 q4 q5).trans (v4 _ (ne_of_toNat (by omega)))

/-- **The second word of an application.** -/
theorem app_word {x y : W} {kf ka rf ra : Nat} {p o p' o' : Bool} {cf ca c' : W} (hx : WdOf x kf rf (flw p o false) cf) (hy : WdOf y ka ra (flw p' o' false) ca) {R : Nat} :
    ((x ||| y) &&& (1 : W) <<< (40 : Nat)) ||| (x &&& y &&& (2 : W) <<< (40 : Nat)) ||| 17179869184 ||| nw R <<< (48 : Nat) ||| c' =
      c' ||| nw 4 <<< (32 : Nat) ||| (((flw p o false ||| flw p' o' false) &&& 5) ||| (flw p o false &&& flw p' o' false &&& 2)) <<< (40 : Nat) ||| nw R <<< (48 : Nat) := by
  rw [flags2 hx.fl hy.fl]
  generalize (((flw p o false ||| flw p' o' false) &&& 5) ||| (flw p o false &&& flw p' o' false &&& 2)) <<< (40 : Nat) = z
  rw [show (17179869184 : W) = nw 4 <<< (32 : Nat) from by decide]
  generalize nw 4 <<< (32 : Nat) = z1
  generalize nw R <<< (48 : Nat) = z2
  rw [BitVec.or_comm _ c', BitVec.or_comm z z1, BitVec.or_assoc c' z1 z]
  rw [BitVec.or_assoc c' _ z2]

/-- What the last part of an inline constructor has: the words are written, the mask is there. -/
structure Rdy (C : Ctx) (A : Atoms) (env : Env) (cnt : Nat) (ps : Nat → List W) (n P : Nat) (f a : W) (s s2 : St σ) (ia ib : Nat) : Prop where
  ffi : SameF s.ffi s2.ffi
  sets : PsC C s2.mem ps n P
  pun : PunC s2.mem ps n
  la : ia < n
  lb : ib < n
  rf : ld32 C s2.mem (118648471552 + f >>> (2 : Nat)) = some (nw ia)
  ra : ld32 C s2.mem (118648471552 + a >>> (2 : Nat)) = some (nw ib)

/-- After the mask: what is needed for the parameter sets. -/
theorem Mid.rdy (hA : DomAll C) {s s1 s2 : St σ} (h : NdM C s.mem A env cnt ps n P sl hn) (c27 : cnt < 2 ^ 27) {sl' : Nat → W} {i k : Nat} {a b c' fl M Fr : W} {r : Nat} (hm : Mid C s.mem s1.mem sl' cnt i k a b c' fl r) (hφ : SameF s.ffi s1.ffi)
    (hM : MRes C (nw (2 ^ 31 + 16 * cnt)) M Fr s1 s2) {F E : Expr} {f e : W} (hF : Den C s.mem A (2 ^ 31 + 16 * cnt) f F) (hE : Den C s.mem A (2 ^ 31 + 16 * cnt) e E) {k1 k2 i1 i2 : Nat} {l1 l2 M1 M2 Fr1 Fr2 c1 c2 : W} (pf : Part C s.mem A env ps n f F k1 l1 M1 Fr1 i1 c1)
    (pe : Part C s.mem A env ps n e E k2 l2 M2 Fr2 i2 c2) : Rdy C A env cnt ps n P f e s s2 i1 i2 := by
  have hNB : (nw (2 ^ 31 + 16 * cnt)).toNat = 2 ^ 31 + 16 * cnt := nw_toNat (by omega)
  have mB := mk_ad (N := nw (2 ^ 31 + 16 * cnt)) (by omega) (by omega)
  have mal := align8_toNat (nw (2 ^ 31 + 16 * cnt) >>> (2 : Nat) + 536870912)
  have g : ∀ q : W, q.toNat ≠ (536870912 + (2 ^ 31 + 16 * cnt) / 4) / 8 * 8 → q.toNat ≠ 68719476840 → ¬ ((140660178944 ≤ q.toNat ∧ q.toNat < 142807662592) ∨ (264140488704 ≤ q.toNat ∧ q.toNat < 265214230528)) → ¬ InT q → q.toNat ≠ 68719476744 → ¬ Prs q → ¬ (2 ^ 31 + 16 * cnt ≤ q.toNat ∧ q.toNat < 2 ^ 31 + 16 * cnt + 16) → s2.mem q = s.mem q :=
    fun q a1 a2 a3 a4 a5 a6 a7 => (hM.fr q (ne_of_toNat (by omega)) (fun x => a2 (by rw [x]; rfl)) fun k' _ k2 => ⟨fun x => a3 (.inl (by rw [x, wA_nat k2]; omega)), fun x => a3 (.inr (by have u1 := fA_nat k2; have u2 := align8_toNat (fA k'); rw [x]; omega))⟩).trans (hm.fr q a4 a5 a6 a7)
  have pu : ∀ q, PuOwn q → s2.mem q = s.mem q := fun q hq => by
    have := hq.num; exact g q (by omega) (by omega) (by omega) (by unfold InT; omega) (by omega) (by unfold Prs; omega) (by omega)
  have col : ∀ {N : W} {t : Expr}, Den C s.mem A (2 ^ 31 + 16 * cnt) N t → ld32 C s2.mem (118648471552 + N >>> (2 : Nat)) = ld32 C s.mem (118648471552 + N >>> (2 : Nat)) := fun {N t} hd => by
    obtain ⟨_, _, _, _, r, -⟩ := hd.view
    have r1 := r.lo; have r2 := r.hi; have r3 := r.bd; have r4 := r.al
    have a5 := psA_nat (N := N) (by omega); have a6 := align8_toNat (psA N)
    exact ld32_congr (a := psA N) (by omega) (g _ (by omega) (by omega) (by omega) (by unfold InT; omega) (by omega) (by unfold Prs; omega) (by omega))
  exact ⟨hφ.trans (by rw [← hM.ffi]; exact .refl _), h.e.pv.sets.keep hA fun q hq => pu q (.inl hq), h.e.pv.pun.mono (Nat.le_refl _) (fun _ _ => rfl) fun k hk => pu _ (ceA_puown hk).1, pf.il, pe.il, (col hF).trans pf.id, (col hE).trans pe.id⟩

/-- A mask of a part after the words are written. -/
theorem Mid.msk {s s1 : St σ} (h : NdM C s.mem A env cnt ps n P sl hn) (c27 : cnt < 2 ^ 27) {sl' : Nat → W} {i k : Nat} {a b c' fl : W} {r : Nat} (hm : Mid C s.mem s1.mem sl' cnt i k a b c' fl r) {N M Fr : W} (n1 : 2 ^ 31 ≤ N.toNat) (n2 : N.toNat < 2 ^ 32) (na : N.toNat % 16 = 0)
    (hh : MW C s.mem N M Fr) : MW C s1.mem N M Fr := by
  have a5 := mk_ad n1 n2; have a6 := align8_toNat (N >>> (2 : Nat) + 536870912)
  have w := h.e.wm
  refine hh.keep n2 na w (hm.fr _ (by unfold InT; omega) (by omega) (by unfold Prs; omega) (by omega)) ?_ fun k' hk' => ?_
  · rw [hm.fr _ (by unfold InT; decide) (by decide) (by unfold Prs; decide) (by rw [show (68719476840 : W).toNat = 68719476840 from rfl]; omega)]; exact Nat.le_refl _
  · unfold WmN at w
    have := wA_nat (k := k') (by omega); have := fA_nat (k := k') (by omega); have := align8_toNat (fA k')
    constructor <;> exact hm.fr _ (by unfold InT; omega) (by omega) (by unfold Prs; omega) (by omega)

theorem Mid.wm {s s1 : St σ} (h : NdM C s.mem A env cnt ps n P sl hn) (c27 : cnt < 2 ^ 27) {sl' : Nat → W} {i k : Nat} {a b c' fl : W} {r : Nat} (hm : Mid C s.mem s1.mem sl' cnt i k a b c' fl r) : WmN s1.mem := by
  have w := h.e.wm
  unfold WmN at w ⊢
  rw [hm.fr _ (by unfold InT; decide) (by decide) (by unfold Prs; decide) (by rw [show (68719476840 : W).toNat = 68719476840 from rfl]; omega)]; exact w

theorem app_fit {F E : Expr} {M1 M2 : W} (h1 : ow M1 = NM.nmask F) (h2 : ow M2 = NM.nmask E) : ow (M1 ||| M2) = (ow (M1 ||| M2)).clip (max (NM.rng F) (NM.rng E)) := by
  rw [ow_or]
  exact (NM.Mask.fit_or (by rw [h1]; exact NM.nmask_fit F) (by rw [h2]; exact NM.nmask_fit E)).symm

/-- **All that is known when the words of a node with two parts are written.** -/
structure BinS (C : Ctx) (A : Atoms) (env : Env) (cnt : Nat) (ps : Nat → List W) (n P : Nat) (sl sl' : Nat → W) (hn : Nat) (k : Nat) (f a c' fl : W) (t : Expr) (r i : Nat) (s s1 : St σ) : Prop where
  h : NdM C s.mem A env cnt ps n P sl hn
  hr : cnt < limF hn
  k13 : k ≤ 13
  k9 : k ≠ 9
  ha : f.toNat < 2 ^ 32
  hb : a.toNat < 2 ^ 32
  hc : c'.toNat < 2 ^ 32
  f8 : fl.toNat < 8
  hv : View A (Den C s.mem A (2 ^ 31 + 16 * cnt)) (nw (2 ^ 31 + 16 * cnt)) f a 0 k t
  hch : Ch C s.mem k f 0 c'
  i1 : SlNew sl sl' cnt hn (mkey k f a 0)
  i3 : ∀ i, 0 < i → i < cnt → keyOf s.mem i ≠ mkey k f a 0
  hm : Mid C s.mem s1.mem sl' cnt i k f a c' fl r
  hφ : SameF s.ffi s1.ffi

theorem BinS.c27 {k : Nat} {f a c' fl : W} {t : Expr} {sl' : Nat → W} {r i : Nat} {s s1 : St σ} (b : BinS C A env cnt ps n P sl sl' hn k f a c' fl t r i s s1) : cnt < 2 ^ 27 := by
  have h1 := b.hr; unfold limF at h1; have := b.h.t.hn28; split at h1 <;> omega

theorem BinS.dec {k : Nat} {f a c' fl : W} {t : Expr} {sl' : Nat → W} {r i : Nat} {s s1 : St σ} (b : BinS C A env cnt ps n P sl sl' hn k f a c' fl t r i s s1) : BinS C A env cnt ps n P sl sl' hn k f a c' fl t r i s s1.dec :=
  ⟨b.h, b.hr, b.k13, b.k9, b.ha, b.hb, b.hc, b.f8, b.hv, b.hch, b.i1, b.i3, b.hm, b.hφ⟩

/-- **The end of an inline constructor**: the parameter set is stored, and the next line read. -/
theorem BinS.fin (hA : DomAll C) {k : Nat} {f a c' fl M Fr : W} {t : Expr} {sl' : Nat → W} {r i : Nat} {s s1 s2 s3 : St σ} (b : BinS C A env cnt ps n P sl sl' hn k f a c' fl t r i s s1) (hM : MRes C (nw (2 ^ 31 + 16 * cnt)) M Fr s1 s2) {ps' : Nat → List W} {n' P' j : Nat}
    (hP : PuRes C ps n P s2 s3 ps' n' P') (hj : j < n') (hval : NVal A env (ps' j) t fl r M Fr) {q : W} {Q : W → St σ → Prop} (hK : ∀ s', LnPost C A env cnt ps n P k f a 0 t i s s' → wp (goLine C q) Q X s')
    {κ : PM σ SR} {Q' : SR → St σ → Prop} (hκ : ∀ s4, wp (goLine C q) Q X s4.dec → wp κ Q' X s4) {s3' : St σ} (e : Still s3 s3') : wp (PM.upd (fun m => st32 C m (118648471552 + nw (2 ^ 31 + 16 * cnt) >>> (2 : Nat)) (nw j)) κ) Q' X s3' := by
  obtain ⟨m6, e1, e2⟩ := Mid.done hA b.h b.hr b.k13 b.k9 b.ha b.hb (by decide) b.hc b.f8 b.hv b.hch b.i1 b.i3 b.hm b.hφ hM hP hj hval
  obtain ⟨m3, f3⟩ := e
  refine wp_upd (m := m6) (by show st32 C s3'.mem _ _ = _; rw [m3]; exact e1) (hκ _ (hK _ ?_))
  have := (e2 s3'.clock).dec
  rw [← f3] at this; exact this

section
variable {f a c' : W} {F E : Expr} {sl' : Nat → W} {r i : Nat} {s s1 : St σ} {k1 k2 i1 i2 : Nat} {l1 l2 M1 M2 Fr1 Fr2 c1 c2 : W}

set_option maxHeartbeats 1600000 in
/-- **`fe_app_w`**: a part has a wide mask. -/
theorem fe_app_w_wp (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (hf : DropOk s.ffi relName)
    (b : BinS C A env cnt ps n P sl sl' hn 4 f a c' (((l1 ||| l2) &&& 5) ||| (l1 &&& l2 &&& 2)) (.app F E) (max (NM.rng F) (NM.rng E)) i s s1) (hF : Den C s.mem A (2 ^ 31 + 16 * cnt) f F) (hE : Den C s.mem A (2 ^ 31 + 16 * cnt) a E)
    (pf : Part C s.mem A env ps n f F k1 l1 M1 Fr1 i1 c1) (pe : Part C s.mem A env ps n a E k2 l2 M2 Fr2 i2 c2) {q : W} {Q : W → St σ → Prop} (hK : ∀ s', LnPost C A env cnt ps n P 4 f a 0 (.app F E) i s s' → wp (goLine C q) Q X s') :
    wp (Nm.l_fe_app_w C q (nw (2 ^ 31 + 16 * cnt)) f a) Q X s1 := by
  have c27 := b.c27
  have hNB : (nw (2 ^ 31 + 16 * cnt)).toNat = 2 ^ 31 + 16 * cnt := nw_toNat (by omega)
  dsimp only [Nm.l_fe_app_w, Nm.s_fe_app_w]
  refine wp_retS (wp_seqS (wp_call ((app_wide_wp (s := s1.dec) hA hX (by omega) (by omega) (by omega) (b.hm.wm b.h c27) (b.hm.msk b.h c27 pf.lo b.ha pf.al pf.msk) (b.hm.msk b.h c27 pe.lo b.hb pe.al pe.msk)).imp ?_ fun _ _ _ x => wp_throw x)))
  rintro _ s2 ⟨Fr, hF', hM⟩
  have b' := b.dec
  have R := b'.hm.rdy hA b'.h c27 b'.hφ hM hF hE pf pe
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  refine wp_ev (a := nw i1) (by exact R.rf) (wp_ev (a := nw i2) (by exact R.ra) (wp_call ((pun_wp (s := s2.dec) hA hX (hf.same R.ffi) R.sets R.pun R.la R.lb).imp ?_ fun _ _ _ x => wp_throw x)))
  rintro w s3 ⟨j, ps', n', P', rfl, j1, hP, u1, u2⟩
  exact b'.fin hA hM ⟨hP.ffi, hP.fr, hP.nn, hP.pp, hP.ext, hP.sets, hP.pun⟩ j1 (pf.val.app pe.val u1 u2 (app_fit pf.val.mask.1 pe.val.mask.1) hF') hK (fun s4 h4 => wp_popS (line_call (Q' := popQ List.tail (retQ Q)) h4 fun _ _ q => q)) ⟨rfl, rfl⟩

/-- **`fe_fin_pun`**: the parts have different parameter sets. -/
theorem fe_fin_pun_wp (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (hf : DropOk s.ffi relName) {k : Nat} {fl M Fr : W} {t : Expr} {s2 : St σ} (b : BinS C A env cnt ps n P sl sl' hn k f a c' fl t r i s s1) (hM : MRes C (nw (2 ^ 31 + 16 * cnt)) M Fr s1 s2)
    (R : Rdy C A env cnt ps n P f a s s2 i1 i2) (h1 : 0 < i1) (h2 : 0 < i2) (hval : ∀ L, SubL (ps i1) L → SubL (ps i2) L → NVal A env L t fl r M Fr) {q : W} {Q : W → St σ → Prop}
    (hK : ∀ s', LnPost C A env cnt ps n P k f a 0 t i s s' → wp (goLine C q) Q X s') {s2' : St σ} (e : Still s2 s2') : wp (Nm.l_fe_fin_pun C q (nw (2 ^ 31 + 16 * cnt)) (nw i1) (nw i2)) Q X s2' := by
  obtain ⟨m2, f2⟩ := e
  dsimp only [Nm.l_fe_fin_pun, Nm.s_fe_fin_pun]
  refine wp_retS (wp_call ((pun_slow_wp (s := s2'.dec) (ps := ps) (n := n) (P := P) hA hX (by show DropOk s2'.ffi _; rw [f2]; exact hf.same R.ffi) (by show PsC C s2'.mem _ _ _; rw [m2]; exact R.sets) (by show PunC s2'.mem _ _; rw [m2]; exact R.pun) h1 R.la h2 R.lb).imp ?_ fun _ _ _ x => wp_throw x))
  rintro w s3 ⟨j, ps', n', P', rfl, j1, hP, u1, u2⟩
  have m2' : s2'.dec.mem = s2.mem := m2
  have f2' : s2'.dec.ffi = s2.ffi := f2
  exact b.fin hA hM ⟨by rw [← f2']; exact hP.ffi, by rw [← m2']; exact hP.fr, hP.nn, hP.pp, hP.ext, hP.sets, hP.pun⟩ j1 (hval _ u1 u2) hK (fun s4 h4 => wp_popS (line_call (Q' := popQ List.tail (retQ Q)) h4 fun _ _ q => q)) ⟨rfl, rfl⟩
end

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6400000 in
/-- **`fe_app`**, but for the call that makes room. -/
theorem fe_app_core (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} (hf : DropOk s.ffi relName) (h : NdM C s.mem A env cnt ps n P sl hn) {f a : W} {F E : Expr}
    (hF : Den C s.mem A (2 ^ 31 + 16 * cnt) f F) (hE : Den C s.mem A (2 ^ 31 + 16 * cnt) a E) (cF : F.hasFvar = false) (cE : E.hasFvar = false) {i : Nat} (hi : i < 2 ^ 30) {q : W} {Q : W → St σ → Prop}
    (hK : ∀ s', LnPost C A env cnt ps n P 4 f a 0 (.app F E) i s s' → wp (goLine C q) Q X s') (hroom : ∀ s', Still s s' → limF hn ≤ cnt → wp (Nm.l_fe_app_room C q f a (nw i)) Q X s') :
    wp (Nm.l_fe_app C q f a (nw i)) Q X s := by
  have hNB : (nw (2 ^ 31 + 16 * cnt)).toNat = 2 ^ 31 + 16 * cnt := by have := h.t.tab.cap; exact nw_toNat (by omega)
  have hcap := h.t.tab.cap; have hpos := h.t.pos; have h28 := h.t.hn28
  obtain ⟨_, _, _, _, rf, -⟩ := hF.view
  obtain ⟨_, _, _, _, ra, -⟩ := hE.view
  have f1 := rf.lo; have f2 := rf.hi; have f3 := rf.bd; have a1 := ra.lo; have a2 := ra.hi; have a3 := ra.bd
  have hv : View A (Den C s.mem A (2 ^ 31 + 16 * cnt)) (nw (2 ^ 31 + 16 * cnt)) f a 0 4 (.app F E) := .app (by omega) (by omega) hF hE
  have hkc := view_kch hv (by decide) f2 a2 (by decide)
  rw [hNB] at hkc
  have hkv := mkey_kch (k := 4) (a := f) (b := a) (c := 0) (by decide) f2 a2 (by decide)
  rw [ite_eq_left ⟨by decide, by decide⟩, ite_eq_right (by decide)] at hkv
  have hKA := mkey_keyA (a := f) (b := a) (k := 4) (c := 0) (by decide) (by decide)
  have hky : mkey 4 f a 0 = (f ||| a <<< (32 : Nat), 17179869184) := rfl
  rw [hky] at hkc hkv hKA
  dsimp only [Nm.l_fe_app, Nm.s_fe_app]
  have e4 : (4 : W) <<< (32 : Nat) = 17179869184 := by decide
  generalize hkk : ((f ||| a <<< (32 : Nat), 17179869184) : W × W) = ky at hky hkc hkv hKA
  have k1 : ky.1 = f ||| a <<< (32 : Nat) := by rw [← hkk]
  have hz : kch ky ≠ 0 := by omega
  have hr := hkc.resolve_left hz
  have hl : loc ky + 16 < 2 ^ 29 := by unfold loc; omega
  have hlim : limF hn ≤ 117440512 := by unfold limF; split <;> omega
  have hlim8 : limF hn ≤ hn := by unfold limF; split <;> omega
  -- a node with the key: on with the next line
  have hit : ∀ (j : Nat) (s2 : St σ) (Q' : SR → St σ → Prop), 0 < j → j < cnt → keyOf s.mem j = ky → Still s s2 → (∀ w s', Q w s' → Q' (.retv w) s') →
      wp ((Fd C Nm.prog (nm [102, 101, 95, 104, 105, 116]) [q, nid j, nw i]).call (fun w => PM.pure (SR.retv w)) PM.throw) Q' X s2 := by
    intro j s2 Q' j0 j1 hk ⟨m2, g2⟩ hQ
    have c27 : j < 2 ^ 27 := by omega
    have hid := nid_nat c27
    have hd : Den C s.mem A (2 ^ 31 + 16 * cnt) (nid j) (.app F E) := by
      obtain ⟨t', ht'⟩ := h.d j j0 j1
      obtain ⟨k', a', b', c', r', hk', v'⟩ := ht'.view
      have rl := (row_rd (C := C) s.mem r'.hi r'.al (dom_w1 hA r'.lo r'.hi r'.al).1).2.2.1
      have e := (r'.key hA (by omega) hk').symm.trans (hk.trans hky.symm)
      have aN := (node_ad (N := nid j) r'.hi)
      have a4 := aN 4 (by decide); have a8 := aN 8 (by decide)
      rw [show (4 : W).toNat = 4 from rfl] at a4; rw [show (8 : W).toNat = 8 from rfl] at a8
      obtain ⟨rfl, rfl, rfl, e4'⟩ := mkey_inj hk' (by decide) (ld32_lt (by omega) r'.a) (ld32_lt (by omega) r'.b) (ld32_lt (by omega) r'.c) f2 a2 (by decide) e
      exact .of_view r' (view_mv v' (view_c hv e4'))
    have ms : s2.dec.mem = s.mem := m2
    rw [Fd_hit hctx]
    refine wp_call ((fe_hit_wp (s := s2.dec) (Q := Q) hA (by rw [ms]; exact h) j0 j1 (by rw [ms]; exact hd) hi fun s' q' => hK s' (.src ⟨ms, g2⟩ q')).imp ?_ fun _ _ _ x => wp_throw x)
    intro w s3 q'
    exact wp_pure (hQ w s3 q')
  -- the table is full
  have full : ∀ (s2 : St σ) (Q' : SR → St σ → Prop), Still s s2 → limF hn ≤ cnt → (∀ w s', Q w s' → Q' (.retv w) s') →
      wp ((Fd C Nm.prog (nm [102, 101, 95, 97, 112, 112, 95, 114, 111, 111, 109]) [q, f, a, nw i]).call (fun w => PM.pure (SR.retv w)) PM.throw) Q' X s2 := by
    intro s2 Q' st hl hQ
    rw [Fd_app_room hctx]
    exact wp_call ((hroom s2.dec st hl).imp (fun w s' q' => wp_pure (hQ w s' q')) fun _ _ _ x => wp_throw x)
  refine wp_retS ?_
  -- the newer child
  refine wp_seqI (fun vs s1 => ∃ M : W, M.toNat = kch ky ∧ vs = [M, f ||| a <<< (32 : Nat), q, f, a, nw i] ∧ Still s s1) ?_ ?_
  · refine wp_ite (fun g => wp_pure ⟨a, ?_, rfl, rfl, rfl⟩) fun g => wp_pure ⟨f, ?_, rfl, rfl, rfl⟩ <;> rw [BitVec.lt_def] at g <;> omega
  rintro vs s1 ⟨M, hM, rfl, m1, g1⟩
  nrm
  have m16 : (M + 16).toNat = kch ky + 16 := by rw [BitVec.toNat_add, hM, show (16 : W).toNat = 16 from rfl]; omega
  have rlim : ∀ s2 : St σ, Still s s2 → ld64 C s2.mem 68719478144 = some (nw (2 ^ 31 + 16 * limF hn)) := fun s2 st => by rw [st.1, glb hA _ _ (by decide) (by decide) (by decide), h.t.lim]
  refine wp_ev (a := nw (2 ^ 31 + 16 * cnt)) (by show ld64 C s1.mem _ = _; rw [m1, glb hA _ _ (by decide) (by decide) (by decide), h.t.nd]) (wp_popS ?_)
  -- the place of the node: none when it is right behind its newer child, otherwise a slot
  refine wp_seqI (fun vs s2 => vs = [M + 16, nw (2 ^ 31 + 16 * cnt), M, f ||| a <<< (32 : Nat), q, f, a, nw i] ∧ cnt < limF hn ∧ s2.ffi = s.ffi ∧ (∀ n, 0 < n → n < cnt → keyOf s.mem n ≠ ky) ∧
    ∃ sl', SlNew sl sl' cnt hn ky ∧ (∀ j, j < 2 ^ 29 → ld32 C s2.mem (slA j) = some (sl' j)) ∧ ∀ q, ¬ InT q → s2.mem q = s.mem q) ?_ ?_
  · refine wp_ite (fun g => ?_) fun g => ?_
    · -- the next node is right behind the newer child
      have g := congrArg BitVec.toNat g
      rw [m16, hNB] at g
      refine wp_ev (a := nw (2 ^ 31 + 16 * limF hn)) (by exact rlim s1 ⟨m1, g1⟩) (wp_ite (fun g2 => ?_) fun g2 => wp_pure ⟨rfl, ?_, g1, fun n n0 n1 e => ?_, sl, .inr ⟨rfl, ?_, g⟩, by rw [m1]; exact h.t.rd, fun q _ => by rw [m1]⟩)
      · rw [BitVec.le_def, hNB, nw_toNat (by omega)] at g2
        exact full s1 _ ⟨m1, g1⟩ (by omega) fun _ _ x => x
      · rw [BitVec.le_def, hNB, nw_toNat (by omega)] at g2; omega
      · have := h.t.ch n n0 n1; rw [e] at this; omega
      · exact hKA.hi
    have g : kch ky + 16 ≠ 2 ^ 31 + 16 * cnt := fun e => g (BitVec.eq_of_toNat_eq (by rw [m16, hNB, e]))
    obtain ⟨n, hn'⟩ : ∃ n, kch ky + 16 = 2 ^ 31 + 16 * n := ⟨(kch ky + 16 - 2 ^ 31) / 16, by omega⟩
    have n27 : n < 2 ^ 27 := by omega
    have hid := nid_nat n27
    have ha : Adj ky n := ⟨hKA.hi, hn'⟩
    -- the node that is there
    refine wp_ev (a := s.mem (nid n)) (by show ld64 C s1.mem _ = _; rw [m1, adj_id ha hM n27]; exact ld64_dom (dom_w1 (C := C) hA (N := nid n) (by omega) (by omega) (by omega)).2) ?_
    refine wp_seqI (fun vs s2 => vs = [M + 16, nw (2 ^ 31 + 16 * cnt), M, f ||| a <<< (32 : Nat), q, f, a, nw i] ∧ Still s s2 ∧ keyOf s.mem n ≠ ky) ?_ ?_
    · refine wp_ite (fun g2 => ?_) fun g2 => wp_pure ⟨rfl, ⟨m1, g1⟩, fun x => g2 (((Prod.mk.inj x).1).trans k1)⟩
      have ke := key_eq hKA (m := s.mem) (n := n) (g2.trans k1.symm)
      rw [ite_eq_left (show nw 4 = (4 : W) from rfl)] at ke
      have r12 := (row_rd (C := C) s.mem (N := nid n) (by omega) (by omega) (dom_w1 (C := C) hA (N := nid n) (by omega) (by omega) (by omega)).1).1
      refine wp_ev (by show ld8 C s1.mem _ = _; rw [m1, adj_id ha hM n27]; exact r12) (wp_ite (fun g4 => ?_) fun g4 => wp_pure ⟨rfl, ⟨m1, g1⟩, fun x => g4 ?_⟩)
      · have g4 := congrArg BitVec.toNat g4
        rw [BitVec.toNat_ofNat, show (4 : W).toNat = 4 from rfl] at g4
        rw [adj_id ha hM n27]
        exact hit n s1 _ (by omega) (by omega) (ke.2 (by omega)) ⟨m1, g1⟩ fun _ _ x => x
      · rw [ke.1 x]; rfl
    clear m1 g1 s1
    rintro vs s1 ⟨rfl, ⟨m1, g1⟩, hne⟩
    nrm
    -- where the probe starts
    simp only [e4, hsh_eq, htg_eq]
    rw [hkk, loc_slot hM hr.1 (by omega) hr.2.2]
    have p0 : path ky hn 0 = loc ky := (path_kid hz (Nat.zero_lt_succ 15)).trans (Nat.add_zero _)
    have p1 : endA ky 0 = slA (loc ky + 16) := by unfold endA; rw [ite_eq_right hz, ite_eq_left (Nat.zero_lt_succ 15)]
    rw [slA_end hl, ← p1, ← p0]
    -- the probe
    have T : NdT C s1.mem sl cnt hn := by rw [m1]; exact h.t.toNdT
    refine wp_popS (wp_seqS (probe_wp (k0 := ky.1) (k1 := ky.2) (R := [M + 16, nw (2 ^ 31 + 16 * cnt), M, f ||| a <<< (32 : Nat), q, f, a, nw i]) hA T hpos (by show kch ky < _; omega)
      (fun n' _ _ q => by have := q.2; obtain rfl : n' = n := by { have : kch ky + 16 = _ := this; omega }; rw [m1]; exact hne) ?_ ?_))
    · intro j s2 e x j0 j1 ⟨m2, g2⟩
      have c27 : j < 2 ^ 27 := by omega
      have hid := nid_nat c27
      obtain ⟨w1, w2⟩ := slot_rd c27 (keyOf s1.mem j)
      nrm
      rw [w1]
      obtain ⟨d1, d0⟩ := dom_w1 (C := C) hA (N := nid j) (by omega) (by omega) (by omega)
      have r12 := (row_rd (C := C) s2.mem (N := nid j) (by omega) (by omega) d1).1
      refine wp_ite (fun g => ?_) fun g => wp_pure ⟨rfl, ⟨m2, g2⟩, fun x => g (by rw [x])⟩
      have e0 : enc j (keyOf s1.mem j) - htg (ky.1, ky.2) = nid j := by rw [← g]; exact w2
      rw [e0]
      refine wp_ev (a := s1.mem (nid j)) (by show ld64 C s2.mem _ = _; rw [m2]; exact ld64_dom d0) (wp_ite (fun g2' => ?_) fun g2' => wp_pure ⟨rfl, ⟨m2, g2⟩, fun x => g2' (((Prod.mk.inj x).1).trans k1)⟩)
      have ke := key_eq hKA (m := s1.mem) (n := j) (g2'.trans k1.symm)
      rw [ite_eq_left (show nw 4 = (4 : W) from rfl)] at ke
      refine wp_ev r12 (wp_ite (fun g4 => ?_) fun g4 => wp_pure ⟨rfl, ⟨m2, g2⟩, fun x => g4 ?_⟩)
      · -- it is there
        have g4 := congrArg BitVec.toNat g4
        rw [BitVec.toNat_ofNat, m2, show (4 : W).toNat = 4 from rfl] at g4
        have hk := ke.2 (by omega)
        rw [m1] at hk
        exact wp_popS (hit j s2 _ j0 j1 hk ⟨m2.trans m1, g2.trans g1⟩ fun w _ x => ⟨w, rfl, x⟩)
      · rw [m2, ke.1 x]; rfl
    intro ix e s2 i1 i2 i3 ⟨m2, g2⟩
    replace m2 := m2.trans m1; replace g2 := g2.trans g1
    rw [m1] at i3
    show wp _ _ _ _
    nrm
    refine wp_ev (a := nw (2 ^ 31 + 16 * limF hn)) (by exact rlim s2 ⟨m2, g2⟩) (wp_ite (fun g3 => ?_) fun g3 => ?_) <;> rw [BitVec.le_def, hNB, nw_toNat (by omega)] at g3
    · exact full s2 _ ⟨m2, g2⟩ (by omega) fun _ _ x => x
    have hb := h.t.tab.bound hpos (k := ky) (by omega) i1
    obtain ⟨m3, u1, u2, u3⟩ := slot_st (C := C) hA h.t.rd (show path ky hn ix < 2 ^ 29 by omega) (enc_lt (x := cnt) (by omega) ky)
    have enB : nw (2 ^ 31 + 16 * cnt) = nid cnt := BitVec.eq_of_toNat_eq (by rw [hNB, nid_nat (by omega)])
    exact wp_upd (m := m3) (by show st32 C s2.mem _ _ = _; rw [m2, enB]; exact (congrArg _ (enc_eq cnt ky)).trans u1) (wp_pure ⟨rfl, by omega, g2, i3, _, .inl ⟨ix, i1, i2, rfl⟩, u2, u3⟩)
  clear m1 g1 s1
  rintro vs s2 ⟨rfl, hr', g2, i3, sl', hsl, u2, u3⟩
  nrm
  have c27 : cnt < 2 ^ 27 := by omega
  obtain ⟨m4, w2, hrest⟩ := mid_rest hA c27 hi f a u2 u3
  obtain ⟨kf, l1, M1, Fr1, j1, cf, pf⟩ := h.e.part hA hF
  obtain ⟨ka, l2, M2, Fr2, j2, ca, pe⟩ := h.e.part hA hE
  obtain ⟨b1, o1, rfl⟩ := fl_closed pf.val.fl cF
  obtain ⟨b2, o2, rfl⟩ := fl_closed pe.val.fl cE
  refine wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_
  rw [show nw (2 ^ 31 + 16 * cnt) + 16 = nw (2 ^ 31 + 16 * cnt + 16) from (BitVec.ofNat_add _ _).symm]
  refine wp_upd (m := m4) (by exact w2) (xnext_wp hA hi fun m5 hx5 => ?_)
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
  have hRR : max (NM.rng E) (NM.rng F) = max (NM.rng F) (NM.rng E) := Nat.max_comm _ _
  have hch : Ch C s.mem 4 f 0 (if kf = 4 then cf else f) := ⟨fun x => absurd rfl x, fun _ => ⟨_, pf.tg, fun x => by
    have : kf = 4 := nw_inj (by have := pf.k13; omega) (by decide) x
    rw [ite_eq_left this]; exact pf.hd, fun x => ite_eq_right fun y => x (by rw [y]; rfl)⟩⟩
  have hc' : (if kf = 4 then cf else f).toNat < 2 ^ 32 := by split; exact pf.c32; exact f2
  refine wp_seqI (fun vs s3 => vs = [M + 16, nw (2 ^ 31 + 16 * cnt), M, f ||| a <<< (32 : Nat), q, f, a, nw i] ∧
    BinS C A env cnt ps n P sl sl' hn 4 f a (if kf = 4 then cf else f) (((flw b1 o1 false ||| flw b2 o2 false) &&& 5) ||| (flw b1 o1 false &&& flw b2 o2 false &&& 2)) (.app F E) (max (NM.rng F) (NM.rng E)) i s s3) ?_ ?_
  · refine wp_popS (wp_seqI (fun vs s3 => vs = [((s.mem (w1A f) ||| s.mem (w1A a)) &&& (1 : W) <<< (40 : Nat)) ||| (s.mem (w1A f) &&& s.mem (w1A a) &&& (2 : W) <<< (40 : Nat)) ||| 17179869184 ||| nw (max (NM.rng F) (NM.rng E)) <<< (48 : Nat), s.mem (w1A a), s.mem (w1A f),
      M + 16, nw (2 ^ 31 + 16 * cnt), M, f ||| a <<< (32 : Nat), q, f, a, nw i] ∧ s3.mem = mA ∧ s3.ffi = s.ffi) ?_ ?_)
    · rw [pf.wo.rg, pe.wo.rg]
      have mx := nw_max (NM.rng_le E) (NM.rng_le F)
      rw [hRR] at mx
      refine wp_ite (fun g => wp_pure ⟨?_, w3.symm, g2⟩) fun g => wp_pure ⟨?_, w3.symm, g2⟩
      · rw [mx, ite_eq_left g]; rw [e4]
      · rw [mx, ite_eq_right g]; rw [e4]
    rintro vs s3 ⟨rfl, m5, g5⟩
    nrm
    refine wp_seqI (fun vs s4 => vs = [((s.mem (w1A f) ||| s.mem (w1A a)) &&& (1 : W) <<< (40 : Nat)) ||| (s.mem (w1A f) &&& s.mem (w1A a) &&& (2 : W) <<< (40 : Nat)) ||| 17179869184 ||| nw (max (NM.rng F) (NM.rng E)) <<< (48 : Nat) ||| (if kf = 4 then cf else f), s.mem (w1A a), s.mem (w1A f),
      M + 16, nw (2 ^ 31 + 16 * cnt), M, f ||| a <<< (32 : Nat), q, f, a, nw i] ∧ s4.mem = mA ∧ s4.ffi = s.ffi) ?_ ?_
    · rw [pf.wo.tg, pf.wo.lo]
      refine wp_ite (fun g => wp_pure ⟨?_, m5, g5⟩) fun g => wp_pure ⟨?_, m5, g5⟩
      · have : kf = 4 := nw_inj (by have := pf.k13; omega) (by decide) g
        rw [ite_eq_left this]
      · rw [ite_eq_right fun y => g (by rw [y]; rfl)]
    rintro vs s4 ⟨rfl, m6, g6⟩
    nrm
    rw [app_word pf.wo pe.wo]
    refine wp_st64 (dom_w1 (N := nw (2 ^ 31 + 16 * cnt)) hA (by omega) (by omega) (by omega)).1 (wp_pure ?_)
    refine ⟨rfl, h, hr', by decide, by decide, f2, a2, hc', by rw [flw_join]; exact flw_lt _ _ _, hv, hch, by rw [hky]; exact hsl, by rw [hky]; exact i3, ?_, by show SameF s.ffi s4.ffi; rw [g6]; exact .refl _⟩
    show Mid C s.mem (upd1 s4.mem _ _) _ _ _ _ _ _ _ _ _
    rw [m6]; exact hmid 4 _ _ _
  rintro vs s3 ⟨rfl, b⟩
  nrm
  -- the mask
  have wm3 := b.hm.wm h c27
  have mf := b.hm.msk h c27 f1 f2 pf.al pf.msk; have ma := b.hm.msk h c27 a1 a2 pe.al pe.msk
  obtain ⟨wf, x1, x2⟩ := mf.two hA wm3
  obtain ⟨wa, y1, y2⟩ := ma.two hA wm3
  refine wp_ev (a := wf) (by exact x1) (wp_ev (a := wa) (by exact y1) ?_)
  refine wp_seqI (fun vs s4 => vs = [M + 16, nw (2 ^ 31 + 16 * cnt), M, f ||| a <<< (32 : Nat), q, f, a, nw i] ∧ ∃ Fr, Fcut (M1 ||| M2) Fr (min Fr1.toNat Fr2.toNat) ∧ MRes C (nw (2 ^ 31 + 16 * cnt)) (M1 ||| M2) Fr s3 s4) ?_ ?_
  · refine wp_ite (fun g => ?_) fun g => ?_
    · rw [Fd_app_w hctx]
      exact wp_popS (wp_call ((fe_app_w_wp (s1 := s3.dec) (Q := Q) hA hX hf b.dec hF hE pf pe hK).imp (fun w s' q' => wp_pure q') fun _ _ _ x => wp_throw x))
    · rw [BitVec.lt_def, show (2147483647 : W).toNat = 2 ^ 31 - 1 from rfl, BitVec.toNat_or] at g
      have o1 := Nat.left_le_or (n := wf.toNat) (m := wa.toNat); have o2 := Nat.right_le_or (n := wf.toNat) (m := wa.toNat)
      obtain ⟨x3, rfl⟩ := x2.resolve_right fun c => by have := c.1; omega
      obtain ⟨y3, rfl⟩ := y2.resolve_right fun c => by have := c.1; omega
      have lt : (wf ||| wa).toNat < 2 ^ 31 := by rw [BitVec.toNat_or]; exact Nat.or_lt_two_pow x3 y3
      obtain ⟨m', e1, e2⟩ := mst (C := C) (s := s3) (N := nw (2 ^ 31 + 16 * cnt)) (w := wf ||| wa) (M := wf ||| wa) (F := 4294967295) hA ⟨fun _ => rfl, by decide⟩ (by omega) (by omega) (by omega) (by omega) wm3 (.inl ⟨lt, rfl⟩)
      exact wp_upd (m := m') e1 (wp_pure ⟨rfl, _, ⟨fun q => by omega, fun _ => rfl⟩, e2 _⟩)
  rintro vs s4 ⟨rfl, Fr, hF', hM⟩
  nrm
  -- the parameter set
  have R := b.hm.rdy hA h c27 b.hφ hM hF hE pf pe
  have rP : PuRes C ps n P s4 s4 ps n P := .refl R.sets R.pun
  have hcp := R.sets.cap
  have sz : ∀ L, SubL (ps 0) L := fun L x hx => by rw [R.sets.z] at hx; cases hx
  have hval : ∀ L, SubL (ps j1) L → SubL (ps j2) L → NVal A env L (.app F E) (((flw b1 o1 false ||| flw b2 o2 false) &&& 5) ||| (flw b1 o1 false &&& flw b2 o2 false &&& 2)) (max (NM.rng F) (NM.rng E)) (M1 ||| M2) Fr := fun L u1 u2 =>
    pf.val.app pe.val u1 u2 (app_fit pf.val.mask.1 pe.val.mask.1) hF'
  refine wp_ev (a := nw j1) (by exact R.rf) (wp_ev (a := nw j2) (by exact R.ra) (wp_popS ?_))
  refine wp_seqI (fun vs s5 => ∃ j v, j < n ∧ SubL (ps j1) (ps j) ∧ SubL (ps j2) (ps j) ∧ vs = [v, nw j, M + 16, nw (2 ^ 31 + 16 * cnt), M, f ||| a <<< (32 : Nat), q, f, a, nw i] ∧ Still s4 s5) ?_ ?_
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

open Classical in
/-- **After room was made**, the line is the same. -/
theorem LnPost.room {k : Nat} {a b c : W} {t : Expr} {i : Nat} {s sR s' : St σ} (hA : DomAll C) (h : NdM C s.mem A env cnt ps n P sl hn) (hφ : SameF s.ffi sR.ffi) (e : ∀ q, ¬ InT q → q ≠ 68719478024 → q ≠ 68719478144 → q ≠ 68719483496 → sR.mem q = s.mem q)
    (ha : k = 4 → 2 ^ 31 ≤ a.toNat ∧ a.toNat < 2 ^ 32 ∧ a.toNat % 16 = 0) (hp : LnPost C A env cnt ps n P k a b c t i sR s') : LnPost C A env cnt ps n P k a b c t i s s' := by
  obtain ⟨w, m0, κ, h1, h2, h3⟩ := hp
  have c27 := h.t.tab.cap
  have eA : (68719478024 : W).toNat = 68719478024 := rfl
  have eB : (68719478144 : W).toNat = 68719478144 := rfl
  have eC : (68719483496 : W).toNat = 68719483496 := rfl
  obtain ⟨m1, hm1⟩ : ∃ m1 : W → W, m1 = fun q => if Prs q then m0 q else s.mem q := ⟨_, rfl⟩
  have p1 : PrF s.mem m1 := fun q hq => by rw [hm1]; exact ite_eq_right hq
  have fr : Fr m1 m0 := fun q x1 x2 x3 => by
    by_cases hq : Prs q
    · rw [hm1]; exact (ite_eq_left hq).symm
    · rw [p1 q hq, h1 q hq]; exact e q x1 x2 x3 fun x => hq (by rw [x]; unfold Prs; decide)
  have ko : ∀ i, i < cnt → keyOf m0 i = keyOf m1 i := fun i hi => by
    have hid := nid_nat (n := i) (by omega)
    have a1 := w1A_toNat (N := nid i) (by omega)
    unfold keyOf; rw [fr _ (by unfold InT; omega) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)), fr _ (by unfold InT; omega) (ne_of_toNat (by omega)) (ne_of_toNat (by omega))]
  refine ⟨w, m1, κ, p1, ⟨hφ.trans h2.ffi, ?_⟩, ⟨fun j hj => ?_, fun N hN hN2 => h3.nie N hN ((e _ (by unfold InT; decide) (by decide) (by decide) (by decide)).trans hN2), fun q q1 q2 q3 q4 q5 q6 => ?_⟩⟩
  · rcases h2.res with ⟨i, sl', hn', r1, r2, r3, r4, r5, r6⟩ | ⟨ps', n', P', sl', hn', c', r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩
    · exact .inl ⟨i, sl', hn', r1, r2, r3, r4, r5, fun q x1 x2 x3 => (r6 q x1 x2 x3).trans (fr q x1 x2 x3)⟩
    · refine .inr ⟨ps', n', P', sl', hn', c', r1, r2, r3, r4, r5, r6, r7.frT fr ha, fun i i0 hi => ?_, fun q x1 x2 x3 x4 x5 => (r9 q x1 x2 x3 x4 x5).trans (fr q x3 x4 x5), ?_, r11⟩
      · show keyOf m1 i ≠ _
        rw [← ko i hi]; exact r8 i i0 hi
      · show Kp A (m1 68719478152) _
        rw [← fr 68719478152 (by unfold InT; decide) (by decide) (by decide)]; exact r10
  · rw [h3.xi j hj]
    have a5 := xiA_nat hj; have a6 := align8_toNat (xiA j)
    split
    · rfl
    · exact ld32_congr (by omega) (e _ (by unfold InT; omega) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)))
  · rw [h3.rest q q1 q2 q3 q4 q5 q6]
    unfold Prs at q1
    exact e q (by unfold InT; omega) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) q6

/-- **`fe_app`.** -/
theorem fe_app_wp (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} (hf : DropOk s.ffi relName) (h : NdM C s.mem A env cnt ps n P sl hn) {f a : W} {F E : Expr}
    (hF : Den C s.mem A (2 ^ 31 + 16 * cnt) f F) (hE : Den C s.mem A (2 ^ 31 + 16 * cnt) a E) (cF : F.hasFvar = false) (cE : E.hasFvar = false) {i : Nat} (hi : i < 2 ^ 30) {q : W} {Q : W → St σ → Prop}
    (hK : ∀ s', LnPost C A env cnt ps n P 4 f a 0 (.app F E) i s s' → wp (goLine C q) Q X s') : wp (Nm.l_fe_app C q f a (nw i)) Q X s := by
  refine fe_app_core hctx hA hX hf h hF hE cF cE hi hK fun s1 ⟨m1, g1⟩ hl => ?_
  have c27 := h.t.tab.cap
  dsimp only [Nm.l_fe_app_room, Nm.s_fe_app_room]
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
  rw [Fd_app hctx]
  have h' : NdM C s2.mem A env cnt ps n P sl' hn' := ⟨(h.e.prs hA (by omega) pr).frT hA (by omega) m2, T, fun j j0 j1 => (h.d j j0 j1).imp fun _ hd => (hd.prs pr).frT m2⟩
  obtain ⟨_, _, _, _, rf, -⟩ := hF.view
  refine wp_call ((fe_app_core (s := s2.dec) (Q := Q) hctx hA hX (hf.same g2) h' ((hF.prs pr).frT m2) ((hE.prs pr).frT m2) cF cE hi (fun s' q' => hK s' (LnPost.room hA h g2 (fun x x1 x2 x3 x4 => ?_) (fun _ => ⟨rf.lo, rf.hi, rf.al⟩) q')) fun _ _ c => absurd hr (by omega)).imp ?_ fun _ _ _ x => wp_throw x)
  · show s2.mem x = _
    rw [m2 x x1 x2 x3, upd1_ne _ _ x4, m1]
  · intro w s' q'
    exact wp_pure q'
end
end ConPanqueque.Lift.Nd
#print axioms ConPanqueque.Lift.Nd.fe_hit_wp
#print axioms ConPanqueque.Lift.Nd.Mid.rdy
#print axioms ConPanqueque.Lift.Nd.app_word
#print axioms ConPanqueque.Lift.Nd.fe_app_w_wp
#print axioms ConPanqueque.Lift.Nd.fe_fin_pun_wp
#print axioms ConPanqueque.Lift.Nd.fe_app_core
#print axioms ConPanqueque.Lift.Nd.fe_app_wp
