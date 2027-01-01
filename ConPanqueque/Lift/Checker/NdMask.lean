import ConPanqueque.Lift.Checker.NdGrow

/-!
# the mask of a new node, written

`MW C m N M`: the mask word of the node `N` stands for `M`, and if it is wide its cell is below the counter.  **`nd_setmask_wp`**: afterwards `N` has the mask `M`, every other node keeps
its own.
-/

namespace ConPanqueque.Lift.Nd
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Front ConPanqueque.Lift.Lvl

variable {σ : Type}

/-- The word of a wide mask in cell `k`. -/
def wide (k : Nat) (M : W) : W := 2147483648 ||| M >>> (63 : Nat) <<< (30 : Nat) ||| nw k <<< (1 : Nat) ||| M &&& 1

theorem wide_nat {k : Nat} (h : k < 2 ^ 28) (M : W) : (wide k M).toNat = 2 ^ 31 + 2 ^ 30 * (M.toNat / 2 ^ 63) + 2 * k + M.toNat % 2 := by
  have := M.isLt
  have o : M.toNat / 2 ^ 63 < 2 := by omega
  have e1 : (M >>> (63 : Nat) <<< (30 : Nat)).toNat = 2 ^ 30 * (M.toNat / 2 ^ 63) := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
  have e2 : (nw k <<< (1 : Nat)).toNat = 2 ^ 1 * k := by rw [BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
  have e3 : (M &&& 1).toNat = M.toNat % 2 := by rw [BitVec.toNat_and, show (1 : W).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  unfold wide
  rw [BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_or, e1, e2, e3, show (2147483648 : W).toNat = 2 ^ 31 * 1 from rfl, ← Nat.two_pow_add_eq_or_of_lt (by omega),
    show 2 ^ 31 * 1 + 2 ^ 30 * (M.toNat / 2 ^ 63) = 2 ^ 30 * (2 + M.toNat / 2 ^ 63) by omega, ← Nat.two_pow_add_eq_or_of_lt (by omega),
    show 2 ^ 30 * (2 + M.toNat / 2 ^ 63) + 2 ^ 1 * k = 2 ^ 1 * (2 ^ 29 * (2 + M.toNat / 2 ^ 63) + k) by omega, ← Nat.two_pow_add_eq_or_of_lt (by omega)]

/-- What the readers need of a wide word. -/
theorem wide_rd {k : Nat} (h : k < 2 ^ 28) (M : W) : 2147483647 < wide k M ∧ (wide k M).toNat < 2 ^ 32 ∧ (wide k M >>> (1 : Nat) &&& 536870911) = nw k ∧
    (wide k M >>> (30 : Nat) = 3 ↔ 2 ^ 63 ≤ M.toNat) ∧ (wide k M &&& 1 = 0 ↔ M.toNat % 2 = 0) := by
  have e := wide_nat h M; have := M.isLt
  refine ⟨by rw [BitVec.lt_def, e, show (2147483647 : W).toNat = 2 ^ 31 - 1 from rfl]; omega, by omega, BitVec.eq_of_toNat_eq ?_, ?_, ?_⟩
  · rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, e, Nat.shiftRight_eq_div_pow, show (536870911 : W).toNat = 2 ^ 29 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, nw_toNat (by omega)]; omega
  · have q : (wide k M >>> (30 : Nat)).toNat = 2 + M.toNat / 2 ^ 63 := by rw [BitVec.toNat_ushiftRight, e, Nat.shiftRight_eq_div_pow]; omega
    constructor
    · intro x; rw [x, show (3 : W).toNat = 3 from rfl] at q; omega
    · intro x; exact BitVec.eq_of_toNat_eq (by rw [q, show (3 : W).toNat = 3 from rfl]; omega)
  · have q : (wide k M &&& 1).toNat = M.toNat % 2 := by rw [BitVec.toNat_and, show (1 : W).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, e]; omega
    constructor
    · intro x; rw [x, show (0 : W).toNat = 0 from rfl] at q; omega
    · intro x; exact BitVec.eq_of_toNat_eq (by rw [q, x]; rfl)

/-- The cell of a wide mask. -/
def wA (k : Nat) : W := 140660178944 + nw k <<< (3 : Nat)

theorem wA_nat {k : Nat} (h : k < 2 ^ 28) : (wA k).toNat = 140660178944 + 8 * k := by
  unfold wA; rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq, show (140660178944 : W).toNat = 140660178944 from rfl]; omega

/-- The cell of its bound. -/
def fA (k : Nat) : W := 264140488704 + nw k <<< (2 : Nat)

theorem fA_nat {k : Nat} (h : k < 2 ^ 28) : (fA k).toNat = 264140488704 + 4 * k := by
  unfold fA; rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq, show (264140488704 : W).toNat = 264140488704 from rfl]; omega

/-- **The node `N` has the mask `M`, and `F` is the lower bound of its indices from 63 on.** -/
def MW (C : Ctx) (m : W → W) (N M F : W) : Prop :=
  (M.toNat < 2 ^ 63 → F = 4294967295) ∧ F.toNat < 2 ^ 32 ∧
  ∃ w, ld32 C m (N >>> (2 : Nat) + 536870912) = some w ∧ ((M.toNat < 2 ^ 31 ∧ w = M) ∨ (2 ^ 31 ≤ M.toNat ∧ ∃ k, k < (m 68719476840).toNat ∧ w = wide k M ∧ m (wA k) = M ∧ ld32 C m (fA k) = some F))

/-- The counter of the wide masks. -/
def WmN (m : W → W) : Prop := (m 68719476840).toNat ≤ 268435440

theorem MW.at (hA : DomAll C) {m : W → W} (hw : WmN m) {N M F : W} (h : MW C m N M F) : MaskAt C m N M := by
  unfold WmN at hw
  obtain ⟨-, -, w, h1, h2⟩ := h
  refine ⟨w, h1, h2.imp (fun ⟨a, b⟩ => ⟨?_, b.symm⟩) fun ⟨a, k, k1, k2, k3, _⟩ => ?_⟩
  · rw [BitVec.lt_def, b, show (2147483647 : W).toNat = 2 ^ 31 - 1 from rfl]; omega
  · obtain ⟨r1, -, r3, -, -⟩ := wide_rd (k := k) (by omega) M
    have a1 := wA_nat (k := k) (by omega)
    refine ⟨by rw [k2]; exact r1, by rw [BitVec.lt_def, show (2147483647 : W).toNat = 2 ^ 31 - 1 from rfl]; omega, ?_, ?_⟩
    · rw [k2, r3]; show ld64 C m (wA k) = _; rw [ld64_dom (hA _ (by omega) (by omega) (by omega)), k3]
    · rw [k2, r3]; show (wA k).toNat < _; omega

/-- The two bits that are read off the word. -/
theorem MW.bits {m : W → W} (hw : WmN m) {N M F : W} (h : MW C m N M F) :
    ∃ w, ld32 C m (N >>> (2 : Nat) + 536870912) = some w ∧ (w >>> (30 : Nat) = 3 ↔ 2 ^ 63 ≤ M.toNat) ∧ (w &&& 1 = 0 ↔ M.toNat % 2 = 0) := by
  unfold WmN at hw
  obtain ⟨-, -, w, h1, ⟨a, rfl⟩ | ⟨a, k, k1, rfl, k3, -⟩⟩ := h
  · refine ⟨_, h1, ⟨fun x => ?_, fun x => by omega⟩, ?_⟩
    · have := congrArg BitVec.toNat x
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (3 : W).toNat = 3 from rfl] at this; omega
    · have q : (w &&& 1).toNat = w.toNat % 2 := by rw [BitVec.toNat_and, show (1 : W).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      constructor
      · intro x; rw [x, show (0 : W).toNat = 0 from rfl] at q; omega
      · intro x; exact BitVec.eq_of_toNat_eq (by rw [q, x]; rfl)
  · obtain ⟨-, -, -, r4, r5⟩ := wide_rd (k := k) (by omega) M
    exact ⟨_, h1, r4, r5⟩

/-- The bound, where the word says that there are indices from 63 on. -/
theorem MW.farAt {m : W → W} (hw : WmN m) {N M F : W} (h : MW C m N M F) (ho : 2 ^ 63 ≤ M.toNat) :
    ∃ w, ld32 C m (N >>> (2 : Nat) + 536870912) = some w ∧ ld32 C m (264140488704 + (w >>> (1 : Nat) &&& 536870911) <<< (2 : Nat)) = some F ∧
      (264140488704 + (w >>> (1 : Nat) &&& 536870911) <<< (2 : Nat) : W).toNat < 265214230528 := by
  unfold WmN at hw
  obtain ⟨-, -, w, h1, ⟨a, rfl⟩ | ⟨a, k, k1, rfl, k3, k4⟩⟩ := h
  · omega
  · obtain ⟨-, -, r3, -, -⟩ := wide_rd (k := k) (by omega) M
    have a1 := fA_nat (k := k) (by omega)
    exact ⟨_, h1, by rw [r3]; exact k4, by rw [r3]; show (fA k).toNat < _; omega⟩

/-- **`nd_far`**: the bound is read. -/
theorem nd_far_wp {X : MlS → W → St σ → Prop} {s : St σ} (hw : WmN s.mem) {N M F : W} (h : MW C s.mem N M F) : wp (Nm.l_nd_far C N) (fun r s' => r = F ∧ Still s s') X s := by
  obtain ⟨w, h1, h2, -⟩ := h.bits hw
  dsimp only [Nm.l_nd_far, Nm.s_nd_far]
  refine wp_ev (a := w) (by exact h1) (wp_ite (fun g => ?_) fun g => ?_)
  · obtain ⟨w', f1, f2, -⟩ := h.farAt hw (h2.1 g)
    obtain rfl := Option.some.inj (h1.symm.trans f1)
    exact wp_ev (a := w) (by exact h1) (wp_ev (a := F) (by exact f2) (wp_pure ⟨rfl, rfl, rfl⟩))
  · exact wp_pure ⟨(h.1 (Nat.lt_of_not_le fun q => g (h2.2 q))).symm, rfl, rfl⟩

/-- What the call writes: the mask word of `N`, the counter, cells from the counter on. -/
def MFr (N : W) (m m' : W → W) : Prop :=
  ∀ a, a ≠ align8 (N >>> (2 : Nat) + 536870912) → a ≠ 68719476840 → (∀ k, (m 68719476840).toNat ≤ k → k < 2 ^ 28 → a ≠ wA k ∧ a ≠ align8 (fA k)) → m' a = m a

/-- What holds afterwards. -/
structure MRes (C : Ctx) (N M F : W) (s s' : St σ) : Prop where
  ffi : s'.ffi = s.ffi
  mw : MW C s'.mem N M F
  old : ∀ N' M' F', 2 ^ 31 ≤ N'.toNat → N'.toNat < 2 ^ 32 → N'.toNat % 16 = 0 → N' ≠ N → MW C s.mem N' M' F' → MW C s'.mem N' M' F'
  fr : MFr N s.mem s'.mem
  n : WmN s'.mem

theorem mk_ad {N : W} (h1 : 2 ^ 31 ≤ N.toNat) (h2 : N.toNat < 2 ^ 32) : (N >>> (2 : Nat) + 536870912).toNat = N.toNat / 4 + 536870912 := by
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (536870912 : W).toNat = 536870912 from rfl]; omega

theorem lo32_of {w : W} (h : w.toNat < 2 ^ 32) : lo32 w = w := BitVec.eq_of_toNat_eq (by unfold lo32; rw [BitVec.toNat_ofNat]; omega)

/-- A word stored for `N`, when nothing else has changed. -/
theorem mst (hA : DomAll C) {s : St σ} {N w M F : W} (hF : (M.toNat < 2 ^ 63 → F = 4294967295) ∧ F.toNat < 2 ^ 32) (h1 : 2 ^ 31 ≤ N.toNat) (h2 : N.toNat < 2 ^ 32) (h16 : N.toNat % 16 = 0) (hw : w.toNat < 2 ^ 32) (hn : WmN s.mem)
    (hM : (M.toNat < 2 ^ 31 ∧ w = M) ∨ (2 ^ 31 ≤ M.toNat ∧ ∃ k, k < (s.mem 68719476840).toNat ∧ w = wide k M ∧ s.mem (wA k) = M ∧ ld32 C s.mem (fA k) = some F)) :
    ∃ m', st32 C s.mem (N >>> (2 : Nat) + 536870912) w = some m' ∧ ∀ c, MRes C N M F s ⟨m', c, s.ffi⟩ := by
  have a := mk_ad h1 h2
  have al := align8_toNat (N >>> (2 : Nat) + 536870912)
  obtain ⟨m', e1, e2, e3, e4⟩ := st32_frame (C := C) (m := s.mem) (a := N >>> (2 : Nat) + 536870912) w (by omega) (hA _ (by omega) (by omega) (by omega))
  have g : m' 68719476840 = s.mem 68719476840 := e4 _ (ne_of_toNat (by rw [show (68719476840 : W).toNat = 68719476840 from rfl]; omega))
  have gk : ∀ k, k < 2 ^ 28 → m' (wA k) = s.mem (wA k) := fun k hk => e4 _ (ne_of_toNat (by rw [wA_nat hk]; omega))
  have gf : ∀ k, k < 2 ^ 28 → ld32 C m' (fA k) = ld32 C s.mem (fA k) := fun k hk => by
    have b := fA_nat hk; have al2 := align8_toNat (fA k)
    exact e3 _ (by omega) (ne_of_toNat (by omega))
  unfold WmN at hn
  refine ⟨m', e1, fun c => ⟨rfl, ⟨hF.1, hF.2, w, by rw [e2, lo32_of hw], ?_⟩, fun N' M' F' p1 p2 pa p3 ⟨f1, f2, w', q1, q2⟩ => ⟨f1, f2, w', ?_, ?_⟩, fun x x1 _ _ => e4 x x1, by unfold WmN; show (m' _).toNat ≤ _; rw [g]; exact hn⟩⟩
  · exact hM.imp id fun ⟨x, k, k1, k2, k3, k4⟩ => ⟨x, k, by show k < (m' _).toNat; rw [g]; exact k1, k2, (gk k (by omega)).trans k3, (gf k (by omega)).trans k4⟩
  · have b := mk_ad p1 p2
    rw [← q1]; exact e3 _ (by omega) (ne_of_toNat (by have : N'.toNat ≠ N.toNat := fun e => p3 (BitVec.eq_of_toNat_eq e); omega))
  · exact q2.imp id fun ⟨x, k, k1, k2, k3, k4⟩ => ⟨x, k, by show k < (m' _).toNat; rw [g]; exact k1, k2, (gk k (by omega)).trans k3, (gf k (by omega)).trans k4⟩

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}

/-- One child whose wide mask may be the same. -/
theorem share_wp (hA : DomAll C) {s s1 : St σ} (hs : Still s s1) {N M F K : W} (hF : M.toNat < 2 ^ 63 → F = 4294967295) (h1 : 2 ^ 31 ≤ N.toNat) (h2 : N.toNat < 2 ^ 32) (h16 : N.toNat % 16 = 0) (hn : WmN s.mem) (hM : 2 ^ 31 ≤ M.toNat)
    (hK : K = 0 ∨ ∃ M' F', MW C s.mem K M' F') {L : List W} {Q : SR → St σ → Prop} (q1 : ∀ s', Still s s' → Q (.norm L) s') (q2 : ∀ s', MRes C N M F s s' → Q (.retv 0) s') :
    wp (if K = 0 then PM.pure (SR.norm L) else PM.ev (fun x => ld32 C x.mem (K >>> (2 : Nat) + 536870912)) fun v =>
      if 2147483647 < v then PM.ev (fun s => ld64 C s.mem (140660178944 + (v >>> (1 : Nat) &&& 536870911) <<< (3 : Nat))) fun v_1 =>
        if v_1 = M then PM.ev (fun s => ld32 C s.mem (264140488704 + (v >>> (1 : Nat) &&& 536870911) <<< (2 : Nat))) fun v_2 =>
          if v_2 = F then PM.upd (fun x => st32 C x (N >>> (2 : Nat) + 536870912) v) (PM.pure (SR.retv 0)) else PM.pure (SR.norm L) else PM.pure (SR.norm L)
      else PM.pure (SR.norm L)) Q X s1 := by
  obtain ⟨m1, f1⟩ := hs
  have hn' := hn; unfold WmN at hn'
  refine wp_ite (fun _ => wp_pure (q1 _ ⟨m1, f1⟩)) fun k0 => ?_
  obtain ⟨M', F', f1', f2', w, w1, w2⟩ := hK.resolve_left k0
  refine wp_ev (a := w) (by rw [m1]; exact w1) (wp_ite (fun g => ?_) fun _ => wp_pure (q1 _ ⟨m1, f1⟩))
  rw [BitVec.lt_def, show (2147483647 : W).toNat = 2 ^ 31 - 1 from rfl] at g
  rcases w2 with ⟨a, rfl⟩ | ⟨a, k, k1, rfl, k3, k4⟩
  · omega
  obtain ⟨-, r2, r3, -, -⟩ := wide_rd (k := k) (by omega) M'
  have a1 := wA_nat (k := k) (by omega)
  rw [r3]
  refine wp_ev (a := M') (by show ld64 C s1.mem (wA k) = _; rw [m1, ld64_dom (hA _ (by omega) (by omega) (by omega)), k3]) (wp_ite (fun e => ?_) fun _ => wp_pure (q1 _ ⟨m1, f1⟩))
  subst e
  refine wp_ev (a := F') (by show ld32 C s1.mem (fA k) = _; rw [m1]; exact k4) (wp_ite (fun e => ?_) fun _ => wp_pure (q1 _ ⟨m1, f1⟩))
  subst e
  obtain ⟨m', e1, e2⟩ := mst (C := C) (M := M') (F := F') hA ⟨f1', f2'⟩ h1 h2 h16 r2 hn (.inr ⟨hM, k, k1, rfl, k3, k4⟩)
  refine wp_upd (m := m') (by show st32 C s1.mem _ _ = _; rw [m1]; exact e1) (wp_pure ?_)
  have := e2 s1.dec.dec.dec.clock
  exact q2 _ ⟨f1, this.mw, this.old, this.fr, this.n⟩

set_option maxRecDepth 4000 in
/-- **`nd_setmask`.** -/
theorem nd_setmask_wp (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} {N M F a b c : W} (hF : (M.toNat < 2 ^ 63 → F = 4294967295) ∧ F.toNat < 2 ^ 32) (h1 : 2 ^ 31 ≤ N.toNat) (h2 : N.toNat < 2 ^ 32) (h16 : N.toNat % 16 = 0) (hn : WmN s.mem)
    (ha : a = 0 ∨ ∃ M' F', MW C s.mem a M' F') (hb : b = 0 ∨ ∃ M' F', MW C s.mem b M' F') (hc : c = 0 ∨ ∃ M' F', MW C s.mem c M' F') :
    wp (Nm.l_nd_setmask C N M F a b c) (fun _ s' => MRes C N M F s s') X s := by
  dsimp only [Nm.l_nd_setmask, Nm.s_nd_setmask]
  have hn' := hn; unfold WmN at hn'
  refine wp_ite (fun g => ?_) fun g => wp_retS ?_
  · rw [BitVec.le_def, show (2147483647 : W).toNat = 2 ^ 31 - 1 from rfl] at g
    obtain ⟨m', e1, e2⟩ := mst (C := C) (w := M) (M := M) (F := F) hA hF h1 h2 h16 (by omega) hn (.inl ⟨by omega, rfl⟩)
    exact wp_upd (m := m') e1 (wp_pure (e2 _))
  rw [BitVec.le_def, show (2147483647 : W).toNat = 2 ^ 31 - 1 from rfl] at g
  have hM : 2 ^ 31 ≤ M.toNat := by omega
  refine wp_seqI (fun vs s' => vs = [N, M, F, a, b, c] ∧ Still s s') (share_wp hA ⟨rfl, rfl⟩ hF.1 h1 h2 h16 hn hM ha (fun s' t => ⟨rfl, t⟩) fun s' t => t) ?_
  rintro vs s1 ⟨rfl, t1⟩
  try nrm
  refine wp_seqI (fun vs s' => vs = [N, M, F, a, b, c] ∧ Still s s') (share_wp hA t1 hF.1 h1 h2 h16 hn hM hb (fun s' t => ⟨rfl, t⟩) fun s' t => t) ?_
  rintro vs s2 ⟨rfl, t2⟩
  try nrm
  refine wp_seqI (fun vs s' => vs = [N, M, F, a, b, c] ∧ Still s s') (share_wp hA t2 hF.1 h1 h2 h16 hn hM hc (fun s' t => ⟨rfl, t⟩) fun s' t => t) ?_
  rintro vs s3 ⟨rfl, m3, f3⟩
  try nrm
  -- a new cell
  generalize hk : max 1 (s.mem 68719476840).toNat = k
  refine wp_ev (a := s.mem 68719476840) (by show ld64 C s3.mem _ = _; rw [m3]; exact glb hA _ _ (by decide) (by decide) (by decide)) (wp_popS (wp_seqI (fun vs s' => vs = [nw k, N, M, F, a, b, c] ∧ Still s s') ?_ ?_))
  · refine wp_ite (fun g => wp_pure ⟨?_, m3, f3⟩) fun g => wp_pure ⟨?_, m3, f3⟩
    · rw [g] at hk
      have : k = 1 := by rw [← hk]; decide
      rw [this]; rfl
    · have : (s.mem 68719476840).toNat ≠ 0 := fun e => g (BitVec.eq_of_toNat_eq e)
      have : s.mem 68719476840 = nw k := BitVec.eq_of_toNat_eq (by rw [nw_toNat (by omega)]; omega)
      rw [this]
  rintro vs s4 ⟨rfl, m4, f4⟩
  try nrm
  refine wp_ite (fun _ => wp_throw (hX _)) fun g5 => ?_
  rw [BitVec.le_def, nw_toNat (by omega), show (268435440 : W).toNat = 268435440 from rfl] at g5
  have a1 := wA_nat (k := k) (by omega)
  have ag : (68719476840 : W).toNat = 68719476840 := rfl
  have b1 := fA_nat (k := k) (by omega)
  have b2 := align8_toNat (fA k)
  generalize hm5 : upd1 s.mem (wA k) M = m5
  obtain ⟨m5', u1, u2, u3, u4⟩ := st32_frame (C := C) (m := m5) (a := fA k) F (by omega) (hA _ (by omega) (by omega) (by omega))
  generalize hm6 : upd1 m5' 68719476840 (nw (k + 1)) = m6
  have ek : nw k + 1 = nw (k + 1) := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, nw_toNat (by omega), nw_toNat (by omega), show (1 : W).toNat = 1 from rfl]; omega)
  rw [ek]
  refine wp_upd (m := m5) (by show st64 C s4.mem (wA k) M = _; rw [m4, st64_upd1, ite_eq_left (hA _ (by omega) (by omega) (by omega)), hm5])
    (wp_upd (m := m5') (by exact u1) (wp_upd (m := m6) (by show st64 C m5' _ _ = _; rw [st64_upd1, ite_eq_left (hA _ (by decide) (by decide) (by decide)), hm6]) ?_))
  have c1 : m6 68719476840 = nw (k + 1) := by rw [← hm6, upd1_self]
  have c2 : m6 (wA k) = M := by rw [← hm6, upd1_ne _ _ (ne_of_toNat (by omega)), u4 _ (ne_of_toNat (by omega)), ← hm5, upd1_self]
  have c3 : ∀ x, x ≠ 68719476840 → x ≠ wA k → x ≠ align8 (fA k) → m6 x = s.mem x := fun x x1 x2 x3 => by rw [← hm6, upd1_ne _ _ x1, u4 _ x3, ← hm5, upd1_ne _ _ x2]
  have c4 : ∀ x : W, x.toNat % 4 = 0 → 264140488704 ≤ x.toNat → x.toNat < 265214230528 → ld32 C m6 x = ld32 C m5' x := fun x x1 x2 x3 => by
    have := align8_toNat x
    exact ld32_congr x1 (by rw [← hm6, upd1_ne _ _ (ne_of_toNat (by omega))])
  have c5 : ld32 C m6 (fA k) = some F := by rw [c4 _ (by omega) (by omega) (by omega), u2, lo32_of hF.2]
  have c6 : ∀ j, j < 2 ^ 28 → j ≠ k → ld32 C m6 (fA j) = ld32 C s.mem (fA j) := fun j j1 j2 => by
    have d := fA_nat j1; have d2 := align8_toNat (fA j)
    rw [c4 _ (by omega) (by omega) (by omega), u3 _ (by omega) (ne_of_toNat (by omega))]
    exact ld32_congr (by omega) (by rw [← hm5, upd1_ne _ _ (ne_of_toNat (by omega))])
  have n6 : WmN m6 := by unfold WmN; rw [c1, nw_toNat (by omega)]; omega
  obtain ⟨-, r2, -, -, -⟩ := wide_rd (k := k) (by omega) M
  obtain ⟨m7, e1, e2⟩ := mst (C := C) (s := ⟨m6, s.clock, s.ffi⟩) (w := wide k M) (M := M) (F := F) hA hF h1 h2 h16 r2 n6 (.inr ⟨hM, k, by show k < (m6 _).toNat; rw [c1, nw_toNat (by omega)]; omega, rfl, c2, c5⟩)
  refine wp_upd (m := m7) e1 (wp_pure ?_)
  have R := e2 s4.dec.dec.dec.dec.clock
  refine ⟨f4, R.mw, fun N' M' F' p1 p2 pa p3 ⟨f1, f2, w', q1, q2⟩ => R.old N' M' F' p1 p2 pa p3 ⟨f1, f2, w', ?_, ?_⟩, fun x x1 x2 x3 => ?_, R.n⟩
  · have b := mk_ad p1 p2; have al := align8_toNat (N' >>> (2 : Nat) + 536870912)
    rw [← q1]; exact ld32_congr (by omega) (c3 _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)))
  · refine q2.imp id fun ⟨x, j, j1, j2, j3, j4⟩ => ⟨x, j, by show j < (m6 _).toNat; rw [c1, nw_toNat (by omega)]; omega, j2, ?_, ?_⟩
    · have b := wA_nat (k := j) (by omega)
      exact (c3 _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega))).trans j3
    · exact (c6 j (by omega) (by omega)).trans j4
  · have := R.fr x x1 x2 fun j j1 j2 => x3 j (by have j1 : (m6 68719476840).toNat ≤ j := j1; rw [c1, nw_toNat (by omega)] at j1; omega) j2
    have x4 := x3 k (by omega) (by omega)
    exact this.trans (c3 x x2 x4.1 x4.2)
end
end ConPanqueque.Lift.Nd
#print axioms ConPanqueque.Lift.Nd.nd_setmask_wp
