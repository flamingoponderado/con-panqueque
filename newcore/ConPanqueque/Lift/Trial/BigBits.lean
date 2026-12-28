import ConPanqueque.Lift.Trial.BigShift

/-!
# Trial: bit lengths, shifts of numbers, bitwise operations

`bg_len32`, `bg_bits_raw`; `bg_shl`, `bg_shr`, `bg_bitop`.
-/

namespace ConPanqueque.Lift.Big
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_toNat slot4_succ align8_toNat ld32_congr addK ne_of_toNat relName lo32_small)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- `l` is the number of binary digits of `a`. -/
def NBits (a l : Nat) : Prop := a < 2 ^ l ∧ (0 < a → 1 ≤ l ∧ 2 ^ (l - 1) ≤ a) ∧ (a = 0 → l = 0)

/-- What `bg_len32` keeps: `x` is `a` without its `n` lowest digits. -/
def LenI (a j : Nat) (vs : List W) : Prop := ∃ n x, vs = [nw n, nw x] ∧ x = a / 2 ^ n ∧ x < 2 ^ j ∧ (n = 0 ∨ 1 ≤ x) ∧ n + j ≤ 32

theorem len_step {s : St σ} {a j : Nat} {n x : W} {t : W} (hj : 0 < j) (hj' : j ≤ 16) (ht : t.toNat = 2 ^ j) (h : LenI a (2 * j) [n, x]) {k : List W → PM σ SR} {Q : SR → St σ → Prop}
    (hk : ∀ vs, LenI a j vs → wp (k vs) Q X s) :
    wp ((if t ≤ x then PM.pure (SR.norm [n + nw j, x >>> j]) else PM.pure (SR.norm [n, x])).seqS k) Q X s := by
  obtain ⟨n', x', e, h1, h2, h3, h4⟩ := h
  obtain ⟨e1, e2⟩ := List.cons.inj e
  obtain ⟨e2, -⟩ := List.cons.inj e2
  subst e1 e2
  have hb : (2 : Nat) ^ (2 * j) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
  refine wp_seqS (wp_ite (fun q => wp_pure (hk _ ⟨n' + j, x' / 2 ^ j, ?_, ?_, ?_, .inr ?_, by omega⟩)) fun q => wp_pure (hk _ ⟨n', x', rfl, h1, ?_, h3, by omega⟩))
  · rw [show nw n' + nw j = nw (n' + j) from (BitVec.ofNat_add _ _).symm]
    refine congrArg (fun z => [nw (n' + j), z]) (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, nwT (by omega), nwT (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
  · rw [h1, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show j + j = 2 * j by omega]; exact h2
  · have q : t.toNat ≤ (nw x').toNat := q
    rw [ht, nwT (by omega)] at q
    exact Nat.div_pos q (Nat.two_pow_pos _)
  · have q : ¬ t.toNat ≤ (nw x').toNat := q
    rw [ht, nwT (by omega)] at q; omega

/-- **`bg_len32`** -/
theorem bg_len32_wp {s : St σ} {a : Nat} (ha : a < 2 ^ 32) : wp (Nm.l_bg_len32 C (nw a)) (fun w s' => s' = s ∧ ∃ l, w = nw l ∧ l ≤ 32 ∧ NBits a l) X s := by
  show wp (Nm.s_bg_len32 C _).1 _ _ _
  dsimp only [Nm.s_bg_len32]
  refine wp_retS ?_
  have h0 : LenI a 32 [0, nw a] := ⟨0, a, rfl, by simp, ha, .inl rfl, by omega⟩
  refine len_step (a := a) (j := 16) (n := 0) (x := nw a) (t := 65536) (by decide) (by decide) (by decide) h0 fun vs h1 => ?_
  obtain ⟨n, x, rfl, -⟩ := id h1
  refine len_step (j := 8) (t := 256) (by decide) (by decide) (by decide) h1 fun vs h2 => ?_
  obtain ⟨n, x, rfl, -⟩ := id h2
  refine len_step (j := 4) (t := 16) (by decide) (by decide) (by decide) h2 fun vs h3 => ?_
  obtain ⟨n, x, rfl, -⟩ := id h3
  refine len_step (j := 2) (t := 4) (by decide) (by decide) (by decide) h3 fun vs h4 => ?_
  obtain ⟨n, x, rfl, e1, e2, e3, e4⟩ := h4
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  have hd := Nat.div_add_mod a (2 ^ n)
  have hm := Nat.mod_lt a (Nat.two_pow_pos n)
  rw [← e1] at hd
  refine wp_ite (fun q => wp_pure ⟨rfl, n + 2, (BitVec.ofNat_add _ _).symm, by omega, ?_, fun _ => ⟨by omega, ?_⟩, fun z => ?_⟩) fun q => wp_pure ⟨rfl, n + x, (BitVec.ofNat_add _ _).symm, ?_⟩
  · rw [Nat.pow_add]
    have := Nat.mul_le_mul_left (2 ^ n) (show x ≤ 3 by omega)
    omega
  · have q : (2 : W).toNat ≤ (nw x).toNat := q
    rw [nwT (by omega), show (2 : W).toNat = 2 from rfl] at q
    have := Nat.mul_le_mul_left (2 ^ n) q
    rw [show n + 2 - 1 = n + 1 by omega, Nat.pow_succ]; omega
  · have q : (2 : W).toNat ≤ (nw x).toNat := q
    rw [nwT (by omega), show (2 : W).toNat = 2 from rfl] at q
    rw [z, Nat.zero_div] at e1; omega
  · have q : ¬ (2 : W).toNat ≤ (nw x).toNat := q
    rw [nwT (by omega), show (2 : W).toNat = 2 from rfl] at q
    refine ⟨by omega, ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (show x ≤ 1 by omega) with rfl | rfl
    · obtain rfl : n = 0 := by omega
      simp at hd hm
      exact ⟨by simp; omega, fun z => by omega, fun _ => rfl⟩
    · refine ⟨by rw [Nat.pow_succ]; omega, fun _ => ⟨by omega, by rw [Nat.add_sub_cancel]; omega⟩, fun z => ?_⟩
      rw [z, Nat.zero_div] at e1; omega

theorem last_of {l : List Nat} (ht : Top l) (h0 : 0 < l.length) : ∃ x, l[l.length - 1]? = some x ∧ x ≠ 0 := by
  obtain ⟨x, hx⟩ := get_of (l := l) (j := l.length - 1) (by omega)
  refine ⟨x, hx, fun e => ht ?_⟩
  rw [List.getLast?_eq_getElem?, hx, e]

/-- **`bg_bits_raw`**: the number of binary digits. -/
theorem bg_bits_raw_wp {s : St σ} {pa : W} {a : List Nat} (ha : Src C s.mem pa a) (ta : Top a) (hl : a.length < 2 ^ 32) :
    wp (Nm.l_bg_bits_raw C pa (nw a.length)) (fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∃ l, w = nw l ∧ 32 * a.length ≤ l + 31 ∧ l ≤ 32 * a.length ∧ NBits (val a) l) X s := by
  show wp (Nm.s_bg_bits_raw C _ _).1 _ _ _
  dsimp only [Nm.s_bg_bits_raw]
  refine wp_ite (fun q => ?_) fun q => ?_
  · have h0 : a.length = 0 := nw_inj hl (by decide) q
    have : a = [] := List.length_eq_zero_iff.mp h0
    subst this
    exact wp_pure ⟨rfl, rfl, 0, rfl, by simp, Nat.le_refl _, by simp [val], by simp [val], fun _ => rfl⟩
  have h0 : 0 < a.length := by
    rcases Nat.eq_zero_or_pos a.length with e | e
    · exact absurd (by rw [e]; rfl) q
    · exact e
  obtain ⟨x, hx, x0⟩ := last_of ta h0
  obtain ⟨n, hn⟩ : ∃ n, a.length = n + 1 := ⟨a.length - 1, by omega⟩
  rw [hn, Nat.add_sub_cancel] at hx
  have hxl := ha.lim.get hx
  rw [hn, nw_pred', shl_off4]
  refine wp_ev (a := nw x) (by exact ha.rd hx) (wp_retS (wp_call ((bg_len32_wp (s := s.dec) hxl).imp ?_ fun _ _ _ x => wp_throw x)))
  rintro w s1 ⟨rfl, l, rfl, l32, h1, h2, -⟩
  obtain ⟨l1, h2⟩ := h2 (by omega)
  have hv := val_take_succ hx
  rw [List.take_of_length_le (by omega)] at hv
  have hlt := val_lt (ha.lim.take n)
  rw [List.length_take, Nat.min_eq_left (by omega)] at hlt
  refine wp_pure ⟨rfl, rfl, 32 * n + l, ?_, by omega, by omega, ?_, fun _ => ⟨by omega, ?_⟩, fun z => ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [nw, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  · rw [hv, Nat.pow_add]
    have := Nat.mul_le_mul_left (2 ^ (32 * n)) (Nat.succ_le_of_lt h1)
    rw [Nat.mul_succ] at this; omega
  · rw [hv, show 32 * n + l - 1 = 32 * n + (l - 1) by omega, Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_left _ h2) (Nat.le_add_left _ _)
  · rw [hv] at z
    have : 0 < 2 ^ (32 * n) * x := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    omega

section
variable {N keep : Nat} {off : Nat → Nat} {L : Nat → List Nat}

/-- One operand, as the operations read it. -/
structure One (C : Ctx) (s s' : St σ) (a : Nat) (pa : W) (la : List Nat) : Prop where
  ffi : s'.ffi = s.ffi
  same : ∀ q : W, ¬ (68719478048 ≤ q.toNat ∧ q.toNat < 68719478096) → s'.mem q = s.mem q
  ra : ld64 C s'.mem 68719478048 = some pa
  na : ld64 C s'.mem 68719478056 = some (nw la.length)
  sa : Src C s'.mem pa la
  ta : Top la
  va : val la = a
  ka : la.length ≤ 2 ^ 25
  pla : Place pa la.length

/-- One operand is loaded. -/
theorem wp_ld1 (hC : Region.Dom C) (hB : DomB C) {s : St σ} (h : BigC C s.mem N off L keep) {x : W} {a : Nat} (hx : NRep N L x a)
    {V : List W} {K : List W → PM σ SR} {Q : SR → St σ → Prop}
    (hk : ∀ s' pa la, One C s s' a pa la → BigC C s'.mem N off L keep → wp (K V) Q X s') :
    wp (((Nm.l_bg_ld C x 0).call (fun _ => PM.pure (SR.norm V)) PM.throw).seqS K) Q X s := by
  have dg : ∀ q : W, q.toNat % 8 = 0 → 68719478048 ≤ q.toNat → q.toNat < 68719478096 → C.dom q = true := fun q q1 q2 q3 => hC.glob q q1 (by omega) (by omega)
  refine wp_seqI (fun vs s' => vs = V ∧ s'.ffi = s.ffi ∧ (∀ q : W, ¬ (68719478048 ≤ q.toNat ∧ q.toNat < 68719478064) → q.toNat ≠ 68719478080 → s'.mem q = s.mem q) ∧ Opd C s'.mem 0 a) ?_ ?_
  · refine wp_call ((bg_ld_wp (k := 0) (s := s.dec) hC hB h (by decide) hx).imp ?_ fun _ _ _ x => wp_throw x)
    rintro w s1 ⟨h1, h2, h3⟩
    exact wp_pure ⟨rfl, h1, h2, h3⟩
  rintro vs s1 ⟨rfl, e1, e2, pa, la, a1, a2, a3, a4, a5, a6, a7⟩
  have a1 : s1.mem 68719478048 = pa := a1
  have a2 : s1.mem 68719478056 = nw la.length := a2
  have r : ∀ (q : W) v, C.dom q = true → s1.mem q = v → ld64 C s1.mem q = some v := fun q v q1 q2 => by rw [ld64, ite_eq_left q1, q2]
  exact hk s1 pa la ⟨e1, fun q hq => e2 q (by omega) (by omega), r _ _ (dg _ (by decide) (by decide) (by decide)) a1, r _ _ (dg _ (by decide) (by decide) (by decide)) a2, a3, a4, a5, a6,
    by unfold Place; omega⟩ (h.frame hC fun q hq => by have := bigOwn_range hq; exact e2 q (by omega) (by omega))

theorem One.out {s s' : St σ} {a : Nat} {pa : W} {la : List Nat} (h : One C s s' a pa la) {q : W} (hq : ¬ SOwn q) : s'.mem q = s.mem q :=
  h.same q fun c => hq (.inl (by omega))

/-- A result of `n` limbs in slot 2 becomes a number. -/
theorem mk2' (hC : Region.Dom C) (hB : DomB C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s s1 s2 : St σ} (h : BigC C s1.mem N off L keep) (hf : DropOk s.ffi relName)
    (e0 : s1.ffi = s.ffi) (o0 : ∀ q, ¬ SOwn q → s1.mem q = s.mem q) {out : List Nat} (e : s2.ffi = s1.ffi) (hA : Arr C s1.mem s2.mem 139049574400 33555456 out)
    {n : Nat} (hn : n ≤ out.length) (hl : out.length ≤ 33555456) :
    wp (Nm.l_bg_mk C 139049574400 (nw n)) (NPost C N off L keep (val (out.take n)) s) X s2 := by
  have e2 : (139049574400 : W).toNat = 139049574400 := rfl
  have o : ∀ q, ¬ SOwn q → s2.mem q = s1.mem q := fun q hq => hA.same q (by unfold SOwn at hq; omega)
  refine (bg_mk_wp hC hB hX (h.frame hC fun q hq => o q fun c => c.out hq) (by rw [e, e0]; exact hf) hA.src hn (by rw [e2]; omega)).imp (fun w s' hw => ?_) fun _ _ _ x => x
  exact hw.at (by rw [e, e0]; exact .refl _) fun q _ q2 => (o q q2).trans (o0 q q2)

theorem NPost.zero {s : St σ} (h : BigC C s.mem N off L keep) {n : Nat} (e : n = 0) : NPost C N off L keep n s 0 s :=
  ⟨.refl _, fun _ _ _ => rfl, N, off, L, .inl ⟨rfl, rfl, rfl⟩, h, .inl ⟨by omega, by rw [e]; rfl⟩⟩

theorem NRep.zero_iff {s : St σ} (h : BigC C s.mem N off L keep) {x : W} {a : Nat} (hx : NRep N L x a) : x = 0 ↔ a = 0 :=
  hx.eq h (y := 0) (b := 0) (.inl ⟨by decide, rfl⟩)

/-- The size in bytes that the refusals look at. -/
theorem sizeW {l : Nat} (h1 : 1 ≤ l) (h2 : l ≤ 2 ^ 40) : ((nw l - 1) >>> (6 : Nat) + 1) <<< (3 : Nat) = nw (((l - 1) / 64 + 1) * 8) := by
  apply BitVec.eq_of_toNat_eq
  have e : nw l - 1 = nw (l - 1) := nwSub (c := 1) h1 (by omega)
  have o1 : (1 : W).toNat = 1 := rfl
  rw [e]
  simp only [nw, o1, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega

/-- **`bg_shl`** -/
theorem bg_shl_wp (hC : Region.Dom C) (hB : DomB C) (hD : DomS C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (hR : Ref X) {s : St σ} (h : BigC C s.mem N off L keep)
    (hf : DropOk s.ffi relName) {x y : W} {a b : Nat} (hx : NRep N L x a) (hy : NRep N L y b) : wp (Nm.l_bg_shl C x y) (NPost C N off L keep (a * 2 ^ b) s) X s := by
  show wp (Nm.s_bg_shl C _ _).1 _ _ _
  dsimp only [Nm.s_bg_shl]
  refine wp_ite (fun q => wp_pure (.zero h (by rw [(hx.zero_iff h).mp q, Nat.zero_mul]))) fun q => wp_ite (fun _ => wp_throw (hR _)) fun q1 => ?_
  have a0 : a ≠ 0 := fun e => q ((hx.zero_iff h).mpr e)
  have ly := hy.lt h
  have hb := ly.1.mp (BitVec.not_le.mp q1)
  rw [ly.2 hb]
  refine wp_retS (wp_ld1 hC hB h hx fun s1 pa la t hB1 => ?_)
  have ka := t.ka
  have la0 : 0 < la.length := List.length_pos_iff.mpr fun e => a0 (by rw [← t.va, e]; rfl)
  refine wp_ev (by exact t.ra) (wp_ev (by exact t.na) (wp_popS ?_))
  refine wp_call ((bg_bits_raw_wp (s := s1.dec) t.sa t.ta (by omega)).imp ?_ fun _ _ _ x => wp_throw x)
  rintro w s2 ⟨e1, e2, l, rfl, l1, l2, -⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  rw [sizeW (by omega) (by omega)]
  refine wp_ite (fun _ => wp_throw (hR _)) fun z => wp_popS ?_
  have z : ¬ (134217728 : W).toNat < (nw (((l - 1) / 64 + 1) * 8) + nw b >>> (3 : Nat) + 1).toNat := z
  have o1 : (1 : W).toNat = 1 := rfl
  have ez : (nw (((l - 1) / 64 + 1) * 8) + nw b >>> (3 : Nat) + 1).toNat = ((l - 1) / 64 + 1) * 8 + b / 8 + 1 := by
    simp only [nw, o1, BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  rw [ez, show (134217728 : W).toNat = 134217728 from rfl] at z
  have sa2 : Src C s2.mem pa la := by rw [e1]; exact t.sa
  refine wp_call ((bg_shl_raw_wp (s := s2.dec) (slot2 hD) sa2 la0 hb (by omega) (by decide) (t.pla.apt (k := 2) (by decide) (by decide))).imp ?_ fun _ _ _ x => wp_throw x)
  rintro w s3 ⟨g1, out, n, hA, g2, rfl, g3, -, g4, -⟩
  have e12 : s2.mem = s1.mem := e1
  have hA : Arr C s2.mem s3.mem 139049574400 33555456 out := hA
  have := mk2' (X := X) (s2 := s3.dec) hC hB hX hB1 hf t.ffi (fun q hq => t.out hq) (g1.trans e2) (show Arr C s1.mem s3.mem _ _ _ from e12 ▸ hA) g3 (by omega)
  rw [g4, t.va] at this
  exact wp_popS (wp_call (this.imp (fun _ _ q => wp_pure q) fun _ _ _ x => wp_throw x))

theorem NRep.small {s : St σ} (h : BigC C s.mem N off L keep) {x : W} {a : Nat} (hx : NRep N L x a) : a < 2 ^ (2 ^ 30) := by
  rcases hx with ⟨h1, -⟩ | ⟨i, i1, i2, -, rfl⟩
  · exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by decide))
  · refine Nat.lt_of_lt_of_le (val_lt (h.lim i1 i2)) (Nat.pow_le_pow_right (by decide) ?_)
    have := (h.sz i i1 i2).2.1; omega

/-- **`bg_shr`** -/
theorem bg_shr_wp (hC : Region.Dom C) (hB : DomB C) (hD : DomS C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} (h : BigC C s.mem N off L keep)
    (hf : DropOk s.ffi relName) {x y : W} {a b : Nat} (hx : NRep N L x a) (hy : NRep N L y b) : wp (Nm.l_bg_shr C x y) (NPost C N off L keep (a / 2 ^ b) s) X s := by
  show wp (Nm.s_bg_shr C _ _).1 _ _ _
  dsimp only [Nm.s_bg_shr]
  have ly := hy.lt h
  have by_ : ¬ (1073741824 : W) < y → b ≤ 2 ^ 30 := fun q => by
    have q : ¬ (1073741824 : W).toNat < y.toNat := q
    rw [show (1073741824 : W).toNat = 1073741824 from rfl] at q
    have hb := ly.1.mp (by rw [BitVec.lt_def, show (4294967296 : W).toNat = 4294967296 from rfl]; omega)
    rw [ly.2 hb, nwT hb] at q; omega
  refine wp_ite (fun q => wp_pure (.zero h (Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (hx.small h) (Nat.pow_le_pow_right (by decide) ?_))))) fun q => ?_
  · have q : (1073741824 : W).toNat < y.toNat := q
    rw [show (1073741824 : W).toNat = 1073741824 from rfl] at q
    by_cases hb : b < 2 ^ 32
    · rw [ly.2 hb, nwT hb] at q; omega
    · omega
  have hb := by_ q
  rw [ly.2 (by omega)]
  refine wp_retS (wp_ld1 hC hB h hx fun s1 pa la t hB1 => ?_)
  have ka := t.ka
  refine wp_ev (by exact t.ra) (wp_ev (by exact t.na) ?_)
  refine wp_call ((bg_shr_raw_wp (s := s1.dec) (sh := b) (slot2 hD) t.sa (by omega) (by omega) (by decide) (t.pla.apt (k := 2) (by decide) (by decide))).imp ?_ fun _ _ _ x => wp_throw x)
  rintro w s3 ⟨g1, out, n, hA, g2, rfl, g3, g4, -⟩
  have := mk2' (X := X) (s2 := s3.dec) hC hB hX hB1 hf t.ffi (fun q hq => t.out hq) g1 hA g3 (by omega)
  rw [g4, t.va] at this
  exact wp_popS (wp_call (this.imp (fun _ _ q => wp_pure q) fun _ _ _ x => wp_throw x))

/-! ### Bitwise operations -/

/-- `f` works digit by digit as `b` says. -/
structure BOp (f : Nat → Nat → Nat) (b : Bool → Bool → Bool) : Prop where
  bit : ∀ x y i, (f x y).testBit i = b (x.testBit i) (y.testBit i)
  ff : b false false = false
  comm : ∀ p q, b p q = b q p

theorem BOp.swap {f b} (h : BOp f b) (x y : Nat) : f x y = f y x := Nat.eq_of_testBit_eq fun i => by rw [h.bit, h.bit, h.comm]

theorem BOp.lt {f b} (h : BOp f b) {x y n : Nat} (hx : x < 2 ^ n) (hy : y < 2 ^ n) : f x y < 2 ^ n :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by
    rw [h.bit, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi)), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hi)), h.ff]

theorem BOp.split {f b} (h : BOp f b) {x y n : Nat} (hx : x < 2 ^ n) (hy : y < 2 ^ n) (u v : Nat) : f (x + 2 ^ n * u) (y + 2 ^ n * v) = f x y + 2 ^ n * f u v :=
  Nat.eq_of_testBit_eq fun i => by
    rw [h.bit, Nat.add_comm x, Nat.add_comm y, Nat.add_comm (f x y), Nat.testBit_two_pow_mul_add _ hx, Nat.testBit_two_pow_mul_add _ hy, Nat.testBit_two_pow_mul_add _ (h.lt hx hy)]
    split
    · rw [h.bit]
    · rw [h.bit]

theorem bAnd : BOp (· &&& ·) and := ⟨fun x y i => Nat.testBit_and x y i, rfl, by decide⟩
theorem bOr : BOp (· ||| ·) or := ⟨fun x y i => Nat.testBit_or x y i, rfl, by decide⟩
theorem bXor : BOp (· ^^^ ·) xor := ⟨fun x y i => Nat.testBit_xor x y i, rfl, by decide⟩

/-- Two arrays are combined limb by limb. -/
theorem wp_zip {s : St σ} {pa pb pr : W} {M : Nat} {a b : List Nat} (hS : Slot C pr M) (ha : Src C s.mem pa a) (hb : Src C s.mem pb b) (hle : b.length ≤ a.length)
    (hN : a.length ≤ M) (hl : M < 2 ^ 32) (aa : Apt pa a.length pr M) (ab : Apt pb b.length pr M) {f : Nat → Nat → Nat} {bb : Bool → Bool → Bool} (hf : BOp f bb) {g : W → W → W}
    (hg : ∀ x y, x < 2 ^ 32 → y < 2 ^ 32 → (g (nw x) (nw y)).toNat = f x y) (loc : W → List W) {cond : List W → St σ → Option W} {body : List W → PM σ SR}
    (hc : ∀ q s, cond (loc q) s = some (if q < off4 b.length then 1 else 0))
    (hbd : ∀ q, body (loc q) = PM.ev (fun s => ld32 C s.mem (pa + q)) fun v => PM.ev (fun s => ld32 C s.mem (pb + q)) fun v4 => PM.upd (fun m => st32 C m (pr + q) (g v v4)) (PM.pure (.norm (loc (q + 4)))))
    {Q : SR → St σ → Prop} (hQ : ∀ s' out, s'.ffi = s.ffi → Arr C s.mem s'.mem pr M out → out.length = b.length → val out = f (val (a.take b.length)) (val b) → Q (.norm (loc (off4 b.length))) s') :
    wp (PM.while cond body (loc 0)) Q X s := by
  refine wp_up (n := b.length) (lo := 0) (fun k _ => loc (off4 k)) (fun k _ s' => s'.ffi = s.ffi ∧ ∃ out, Arr C s.mem s'.mem pr M out ∧ out.length = k ∧ val out = f (val (a.take k)) (val (b.take k)))
    (by omega) (fun k _ s => hc _ s) ?_ (fun _ s' ⟨q1, O', q2, q3, q4⟩ => hQ s' O' q1 q2 q3 (by rw [List.take_length] at q4; exact q4)) (Nat.zero_le _) (c0 := 0)
    ⟨rfl, [], .start hS, rfl, by
      refine Nat.eq_of_testBit_eq fun i => ?_
      rw [hf.bit]; simp [val, hf.ff]⟩
  rintro k _ s1 hk ⟨e1, out, hA, lo, hv⟩
  subst lo
  obtain ⟨x, hx⟩ := get_of (l := a) (j := out.length) (by omega)
  obtain ⟨y, hy⟩ := get_of hk
  have hxl := ha.lim.get hx; have hyl := hb.lim.get hy
  obtain ⟨m', g1, g2⟩ := hA.push hS (by omega) (g (nw x) (nw y))
  rw [hg _ _ hxl hyl, Nat.mod_eq_of_lt (hf.lt hxl hyl)] at g2
  rw [hbd]
  refine wp_ev (a := nw x) (by exact (hA.out hS ha aa).rd hx) (wp_ev (a := nw y) (by exact (hA.out hS hb ab).rd hy) (wp_upd (m := m') (by exact g1) (wp_pure ⟨0, by rw [off4_succ], e1, _, g2, List.length_append, ?_⟩)))
  have la := val_lt (ha.lim.take out.length); have lb := val_lt (hb.lim.take out.length)
  rw [List.length_take, Nat.min_eq_left (by omega)] at la lb
  rw [val_snoc, hv, val_take_succ hx, val_take_succ hy, hf.split la lb]

/-- The number that operation `op` computes. -/
def bitF (op : W) : Nat → Nat → Nat := if op = 0 then (· &&& ·) else if op = 1 then (· ||| ·) else (· ^^^ ·)

theorem bitF_op (op : W) : ∃ b, BOp (bitF op) b := by
  unfold bitF
  split
  · exact ⟨_, bAnd⟩
  split
  · exact ⟨_, bOr⟩
  · exact ⟨_, bXor⟩

/-- **`bg_bitop`** -/
theorem bg_bitop_wp (hC : Region.Dom C) (hB : DomB C) (hD : DomS C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} (h : BigC C s.mem N off L keep)
    (hf : DropOk s.ffi relName) (op : W) {x y : W} {a b : Nat} (hx : NRep N L x a) (hy : NRep N L y b) : wp (Nm.l_bg_bitop C op x y) (NPost C N off L keep (bitF op a b) s) X s := by
  show wp (Nm.s_bg_bitop C _ _ _).1 _ _ _
  dsimp only [Nm.s_bg_bitop]
  refine wp_retS (wp_ld2 (f := fun x => x.getD 2 0) hC hB h hx hy rfl fun s1 pa pb la lb t hB1 => ?_)
  have ka := t.ka; have kb := t.kb
  have h2 := slot2 hD
  refine wp_ev (by exact t.ra) (wp_ev (by exact t.na) (wp_ev (by exact t.rb) (wp_ev (by exact t.nb) (wp_popS ?_))))
  -- the longer operand first
  refine wp_seqI (fun vs s' => s' = s1 ∧ ∃ p1 l1 p2 l2, vs = [nw l2.length, p2, nw l1.length, p1, op, x, y] ∧ l2.length ≤ l1.length ∧ l1.length ≤ 2 ^ 25 ∧ Src C s1.mem p1 l1 ∧ Src C s1.mem p2 l2 ∧
    Place p1 l1.length ∧ Place p2 l2.length ∧ bitF op (val l1) (val l2) = bitF op a b) ?_ ?_
  · refine wp_ite (fun q => wp_pure ⟨rfl, pb, lb, pa, la, rfl, ?_, kb, t.sb, t.sa, t.plb, t.pla, ?_⟩) fun q => wp_pure ⟨rfl, pa, la, pb, lb, rfl, ?_, ka, t.sa, t.sb, t.pla, t.plb, by rw [t.va, t.vb]⟩
    · have q : (nw la.length).toNat < (nw lb.length).toNat := q
      rw [nwT (by omega), nwT (by omega)] at q; omega
    · obtain ⟨_, hb⟩ := bitF_op op
      rw [t.va, t.vb, hb.swap]
    · have q : ¬ (nw la.length).toNat < (nw lb.length).toNat := q
      rw [nwT (by omega), nwT (by omega)] at q; omega
  rintro vs s0 ⟨rfl, p1, l1, p2, l2, rfl, hle, hl1, s1', s2', pl1, pl2, hop⟩
  have ap1 := pl1.apt (d := 139049574400) (k := 2) (by decide) (by decide)
  have ap2 := pl2.apt (d := 139049574400) (k := 2) (by decide) (by decide)
  simp only [List.getD_cons_zero, List.getD_cons_succ, shl_off4]
  let T : List W := [nw l2.length, p2, nw l1.length, p1, op, x, y]
  have lk := val_lt s2'.lim
  have lt1 := val_lt (s1'.lim.take l2.length)
  rw [List.length_take, Nat.min_eq_left hle] at lt1
  have fin : ∀ (s3 : St σ) (out : List Nat), s3.ffi = s0.ffi → Arr C s0.mem s3.mem 139049574400 33555456 out → out.length ≤ 2 ^ 25 → val out = bitF op a b → ∀ {Q : SR → St σ → Prop}, (∀ w s', NPost C N off L keep (bitF op a b) s w s' → Q (.retv w) s') →
      wp ((Nm.l_bg_mk C 139049574400 (nw out.length)).call (fun w => PM.pure (SR.retv w)) PM.throw) Q X s3 := fun s3 out f1 hA hl hv Q hQ => by
    have := mk2' (X := X) (s2 := s3.dec) hC hB hX hB1 hf t.ffi (fun q hq => t.out hq) f1 hA (Nat.le_refl _) (by omega)
    rw [List.take_length, hv] at this
    exact wp_call (this.imp (fun w s' q => wp_pure (hQ w s' q)) fun _ _ _ x => wp_throw x)
  refine wp_popS (wp_seqI (Q := popQ _ (popQ _ (retQ _))) (fun vs s' => op ≠ 0 ∧ vs = off4 l1.length :: off4 l2.length :: 0 :: T ∧ s' = s0) ?_ ?_)
  · refine wp_ite (fun q => ?_) fun q => wp_pure ⟨q, rfl, rfl⟩
    have q : op = 0 := q
    refine wp_seqI (fun vs s' => vs.getD 3 0 = nw l2.length ∧ s'.ffi = s0.ffi ∧ ∃ out, Arr C s0.mem s'.mem 139049574400 33555456 out ∧ out.length = l2.length ∧ val out = bitF op a b) ?_ ?_
    · refine wp_zip (s := s0) h2 s1' s2' hle (by omega) (by decide) ap1 ap2 bAnd (g := (· &&& ·)) (fun x y hx hy => by rw [BitVec.toNat_and, nwT hx, nwT hy]) (fun q => off4 l1.length :: off4 l2.length :: q :: T)
        (fun _ _ => rfl) (fun _ => rfl) fun s' out e1 hA lo hv => ⟨rfl, e1, out, hA, lo, ?_⟩
      rw [← hop, hv, val_split l1 l2.length hle, bitF, ite_eq_left q]
      have := bAnd.split lt1 lk (val (l1.drop l2.length)) 0
      simp only [Nat.mul_zero, Nat.add_zero, Nat.and_zero] at this
      exact this.symm
    · rintro vs s3 ⟨e1, e2, out, hA, lo, hv⟩
      rw [e1, ← lo]
      exact fin s3 out e2 hA (by omega) hv fun _ _ q => q
  rintro vs s3 ⟨q0, rfl, rfl⟩
  obtain ⟨bb, hbf⟩ := bitF_op op
  have hx0 : ∀ x, bitF op x 0 = x := fun x => by
    unfold bitF; rw [ite_eq_right q0]; split
    · exact Nat.or_zero x
    · exact Nat.xor_zero x
  refine wp_seqI (Q := popQ _ (popQ _ (retQ _))) (fun vs s' => vs = off4 l1.length :: off4 l2.length :: off4 l2.length :: T ∧ s'.ffi = s3.ffi ∧ ∃ out, Arr C s3.mem s'.mem 139049574400 33555456 out ∧
    out.length = l2.length ∧ val out = bitF op (val (l1.take l2.length)) (val l2)) ?_ ?_
  · refine wp_ite (fun q => ?_) fun q => ?_
    · have q : op = 1 := q
      exact wp_zip (s := s3) h2 s1' s2' hle (by omega) (by decide) ap1 ap2 bOr (g := (· ||| ·)) (fun x y hx hy => by rw [BitVec.toNat_or, nwT hx, nwT hy]) (fun q => off4 l1.length :: off4 l2.length :: q :: T)
        (fun _ _ => rfl) (fun _ => rfl) fun s' out e1 hA lo hv => ⟨rfl, e1, out, hA, lo, by rw [bitF, ite_eq_right q0, ite_eq_left q]; exact hv⟩
    · have q : ¬ op = 1 := q
      exact wp_zip (s := s3) h2 s1' s2' hle (by omega) (by decide) ap1 ap2 bXor (g := (· ^^^ ·)) (fun x y hx hy => by rw [BitVec.toNat_xor, nwT hx, nwT hy]) (fun q => off4 l1.length :: off4 l2.length :: q :: T)
        (fun _ _ => rfl) (fun _ => rfl) fun s' out e1 hA lo hv => ⟨rfl, e1, out, hA, lo, by rw [bitF, ite_eq_right q0, ite_eq_right q]; exact hv⟩
  rintro vs s4 ⟨rfl, e1, out, hA, lo, hv⟩
  refine wp_seqI (Q := popQ _ (popQ _ (retQ _))) (fun vs s' => vs.getD 5 0 = nw l1.length ∧ s'.ffi = s3.ffi ∧ ∃ out, Arr C s3.mem s'.mem 139049574400 33555456 out ∧
    out.length = l1.length ∧ val out = bitF op a b) ?_ ?_
  · refine wp_up (n := l1.length) (lo := l2.length) (fun k _ => off4 l1.length :: off4 l2.length :: off4 k :: T) (fun k _ s' => l2.length ≤ k ∧ s'.ffi = s3.ffi ∧ ∃ out, Arr C s3.mem s'.mem 139049574400 33555456 out ∧
      out.length = k ∧ val out = bitF op (val (l1.take k)) (val l2)) (by omega) (fun _ _ _ => rfl) ?_
      (fun _ s' ⟨_, q1, out, q2, q3, q4⟩ => ⟨rfl, q1, out, q2, q3, by rw [q4, List.take_length, hop]⟩) hle (c0 := 0) ⟨Nat.le_refl _, e1, out, hA, lo, hv⟩
    rintro k _ s5 hk ⟨hk2, f1, out, hA, lo, hv⟩
    subst lo
    obtain ⟨x, hx⟩ := get_of hk
    have hxl := s1'.lim.get hx
    obtain ⟨m', g1, g2⟩ := hA.push h2 (by omega) (nw x)
    rw [nwT hxl, Nat.mod_eq_of_lt hxl] at g2
    refine wp_ev (a := nw x) (by exact (hA.out h2 s1' ap1).rd hx) (wp_upd (m := m') (by exact g1) (wp_pure ⟨0, ?_, by omega, f1, _, g2, List.length_append, ?_⟩))
    · show off4 l1.length :: off4 l2.length :: (off4 out.length + 4) :: T = _
      rw [off4_succ]
    · have l1t := val_lt (s1'.lim.take out.length)
      rw [List.length_take, Nat.min_eq_left (by omega)] at l1t
      have := hbf.split l1t (Nat.lt_of_lt_of_le lk (Nat.pow_le_pow_right (by decide) (by omega))) x 0
      rw [Nat.mul_zero, Nat.add_zero, hx0] at this
      rw [val_snoc, hv, val_take_succ hx, this]
  · rintro vs s5 ⟨f1, f2, out, hA, lo, hv⟩
    rw [f1, ← lo]
    exact fin s5 out f2 hA (by omega) hv fun _ _ q => q
end

end ConPanqueque.Lift.Big
#print axioms ConPanqueque.Lift.Big.bg_len32_wp
#print axioms ConPanqueque.Lift.Big.bg_bits_raw_wp
#print axioms ConPanqueque.Lift.Big.bg_shl_wp
#print axioms ConPanqueque.Lift.Big.bg_shr_wp
#print axioms ConPanqueque.Lift.Big.bg_bitop_wp
