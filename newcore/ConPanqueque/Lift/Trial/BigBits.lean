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
structure OneP (P : W → Nat → Prop) (C : Ctx) (s s' : St σ) (a : Nat) (pa : W) (la : List Nat) : Prop where
  ffi : s'.ffi = s.ffi
  same : ∀ q : W, ¬ (68719478048 ≤ q.toNat ∧ q.toNat < 68719478096) → s'.mem q = s.mem q
  ra : ld64 C s'.mem 68719478048 = some pa
  na : ld64 C s'.mem 68719478056 = some (nw la.length)
  sa : Src C s'.mem pa la
  ta : Top la
  va : val la = a
  ka : la.length ≤ 2 ^ 25
  a8 : pa.toNat % 8 = 0
  pla : P pa la.length

/-- The operand is a number of the pool or small. -/
abbrev One (C : Ctx) (s s' : St σ) (a : Nat) (pa : W) (la : List Nat) : Prop := OneP Place C s s' a pa la

/-- One operand is loaded. -/
theorem wp_ldO (hC : Region.Dom C) (hB : DomB C) {R : Prop} {s : St σ} (h : BigC C s.mem N off L keep) {x : W} {a : Nat} (hx : ORep C s.mem N L R x a)
    {V : List W} {K : List W → PM σ SR} {Q : SR → St σ → Prop}
    (hk : ∀ s' pa la, OneP (Pl (off N) R) C s s' a pa la → BigC C s'.mem N off L keep → wp (K V) Q X s') :
    wp (((Nm.l_bg_ld C x 0).call (fun _ => PM.pure (SR.norm V)) PM.throw).seqS K) Q X s := by
  have dg : ∀ q : W, q.toNat % 8 = 0 → 68719478048 ≤ q.toNat → q.toNat < 68719478096 → C.dom q = true := fun q q1 q2 q3 => hC.glob q q1 (by omega) (by omega)
  refine wp_seqI (fun vs s' => vs = V ∧ s'.ffi = s.ffi ∧ (∀ q : W, ¬ (68719478048 ≤ q.toNat ∧ q.toNat < 68719478064) → q.toNat ≠ 68719478080 → s'.mem q = s.mem q) ∧ Opd C s'.mem (off N) R 0 a) ?_ ?_
  · refine wp_call ((bg_ld_wp (k := 0) (s := s.dec) hC hB h (by decide) hx).imp ?_ fun _ _ _ x => wp_throw x)
    rintro w s1 ⟨h1, h2, h3⟩
    exact wp_pure ⟨rfl, h1, h2, h3⟩
  rintro vs s1 ⟨rfl, e1, e2, pa, la, a1, a2, a3, a4, a5, a6, a7, a8⟩
  have a1 : s1.mem 68719478048 = pa := a1
  have a2 : s1.mem 68719478056 = nw la.length := a2
  have r : ∀ (q : W) v, C.dom q = true → s1.mem q = v → ld64 C s1.mem q = some v := fun q v q1 q2 => by rw [ld64, ite_eq_left q1, q2]
  exact hk s1 pa la
    { ffi := e1
      same := fun q hq => e2 q (by omega) (by omega)
      ra := r _ _ (dg _ (by decide) (by decide) (by decide)) a1
      na := r _ _ (dg _ (by decide) (by decide) (by decide)) a2
      sa := a3, ta := a4, va := a5, ka := a6, a8 := a7
      pla := by
        rcases a8 with c | c | c
        · exact .inl c
        · exact .inr (.inl (by omega))
        · exact .inr (.inr ⟨c.1, c.2, a6⟩) } (h.frame hC fun q hq => by
    have := bigOwn_range hq; exact e2 q (by omega) (by omega))

/-- One operand is loaded, a number. -/
theorem wp_ld1 (hC : Region.Dom C) (hB : DomB C) {s : St σ} (h : BigC C s.mem N off L keep) {x : W} {a : Nat} (hx : NRep N L x a)
    {V : List W} {K : List W → PM σ SR} {Q : SR → St σ → Prop}
    (hk : ∀ s' pa la, One C s s' a pa la → BigC C s'.mem N off L keep → wp (K V) Q X s') :
    wp (((Nm.l_bg_ld C x 0).call (fun _ => PM.pure (SR.norm V)) PM.throw).seqS K) Q X s :=
  wp_ldO hC hB h (.inl hx : ORep C s.mem N L False x a) fun s' pa la t hB1 => hk s' pa la { t with pla := t.pla.place h.rep.pool } hB1

theorem One.out {s s' : St σ} {a : Nat} {pa : W} {la : List Nat} (h : One C s s' a pa la) {q : W} (hq : ¬ SOwn q) : s'.mem q = s.mem q :=
  h.same q fun c => hq (.inl (by omega))

/-- A result of `n` limbs in slot 2 becomes a number. -/
theorem mk2' (hC : Region.Dom C) (hB : DomB C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s s1 s2 : St σ} (h : BigC C s1.mem N off L keep) (hf : DropOk s.ffi relName)
    (e0 : s1.ffi = s.ffi) (o0 : ∀ q, ¬ SOwn q → s1.mem q = s.mem q) {out : List Nat} (e : s2.ffi = s1.ffi) (hA : Arr C s1.mem s2.mem 139049574400 33555456 out)
    {n : Nat} (hn : n ≤ out.length) (hl : out.length ≤ 33555456) :
    wp (Nm.l_bg_mk C 139049574400 (nw n)) (NPost C N off L keep (val (out.take n)) s) X s2 := by
  have e2 : (139049574400 : W).toNat = 139049574400 := rfl
  have o : ∀ q, ¬ SOwn q → s2.mem q = s1.mem q := fun q hq => hA.same q (by unfold SOwn at hq; omega)
  refine (bg_mk_wp hC hB hX (h.frame hC fun q hq => o q fun c => c.out hq) (by rw [e, e0]; exact hf) hA.src hn (by omega) (by decide) (.inl (by rw [e2]; omega))).imp (fun w s' hw => ?_) fun _ _ _ x => x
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

theorem pow_le30 {k : Nat} (h : k ≤ 2 ^ 30) : 2 ^ k ≤ 2 ^ (2 ^ 30) := Nat.pow_le_pow_right (by decide) h

theorem NRep.small {s : St σ} (h : BigC C s.mem N off L keep) {x : W} {a : Nat} (hx : NRep N L x a) : a < 2 ^ (2 ^ 30) := by
  rcases hx with ⟨h1, -⟩ | ⟨i, i1, i2, -, rfl⟩
  · exact Nat.lt_of_lt_of_le h1 (pow_le30 (by decide))
  · refine Nat.lt_of_lt_of_le (val_lt (h.lim i1 i2)) (pow_le30 ?_)
    have := (h.sz i i1 i2).2.1; omega

theorem ORep.small {s : St σ} {m : W → W} {R : Prop} (h : BigC C s.mem N off L keep) {x : W} {a : Nat} (hx : ORep C m N L R x a) : a < 2 ^ (2 ^ 30) := by
  rcases hx with hx | ⟨-, j, -, -, l, -, h2, -, rfl, -, h6⟩
  · exact hx.small h
  · exact Nat.lt_of_lt_of_le (val_lt h2.lim) (pow_le30 (by omega))

/-- No limbs: zero. -/
theorem LPost.zero {s : St σ} {d : W} {n : Nat} (hS : Slot C d 33555456) (e : n = 0) : LPost C d n s 0 s :=
  ⟨rfl, fun _ _ _ _ => rfl, [], 0, (Arr.start hS).src, Nat.le_refl _, by decide, rfl, by decide, e.symm⟩

/-- **`bg_shr`** -/
theorem bg_shr_wp (hC : Region.Dom C) (hB : DomB C) {R : Prop} {s : St σ} (h : BigC C s.mem N off L keep)
    {x y d : W} {a b : Nat} (hx : ORep C s.mem N L R x a) (hy : ORep C s.mem N L R y b) (hd : Dst C (off N) R d) : wp (Nm.l_bg_shr C x y d) (LPost C d (a / 2 ^ b) s) X s := by
  show wp (Nm.s_bg_shr C _ _ _).1 _ _ _
  dsimp only [Nm.s_bg_shr]
  have ly := hy.lt h
  have by_ : ¬ (1073741824 : W) < y → b ≤ 2 ^ 30 := fun q => by
    have q : ¬ (1073741824 : W).toNat < y.toNat := q
    rw [show (1073741824 : W).toNat = 1073741824 from rfl] at q
    have hb := ly.1.mp (by rw [BitVec.lt_def, show (4294967296 : W).toNat = 4294967296 from rfl]; omega)
    rw [ly.2 hb, nwT hb] at q; omega
  refine wp_ite (fun q => wp_pure (.zero hd.slot (Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (hx.small h) (Nat.pow_le_pow_right (by decide) ?_))))) fun q => ?_
  · have q : (1073741824 : W).toNat < y.toNat := q
    rw [show (1073741824 : W).toNat = 1073741824 from rfl] at q
    by_cases hb : b < 2 ^ 32
    · rw [ly.2 hb, nwT hb] at q; omega
    · omega
  have hb := by_ q
  rw [ly.2 (by omega)]
  refine wp_retS (wp_ldO hC hB h hx fun s1 pa la t hB1 => ?_)
  have ka := t.ka
  refine wp_ev (by exact t.ra) (wp_ev (by exact t.na) ?_)
  refine wp_call ((bg_shr_raw_wp (s := s1.dec) (sh := b) hd.slot t.sa (by omega) (by omega) (by decide) t.a8 (hd.ap _ _ t.pla)).imp ?_ fun _ _ _ x => wp_throw x)
  rintro w s3 ⟨g1, out, n, hA, g2, rfl, g3, g4, -⟩
  exact wp_pure ⟨g1.trans t.ffi, fun q q1 _ q3 => (hA.same q (by omega)).trans (t.same q q1), out, n, hA.src, g3, by omega, rfl, by omega, by rw [g4, t.va]⟩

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

theorem BOp.zero {f b} (h : BOp f b) : f 0 0 = 0 := Nat.eq_of_testBit_eq fun i => by rw [h.bit]; simp [h.ff]

/-- The lowest `k` limbs are combined. -/
def ZJ (C : Ctx) (m0 : W → W) (pr : W) (f : Nat → Nat → Nat) (a b : List Nat) (k : Nat) (m : W → W) : Prop :=
  ∃ out, out.length = k ∧ Tgt C m0 m pr out ∧ val out = f (val (a.take k)) (val (b.take k))

theorem val_take_lt {l : List Nat} (h : Lim l) (k : Nat) : val (l.take k) < 2 ^ (32 * k) :=
  Nat.lt_of_lt_of_le (val_lt (h.take k)) (Nat.pow_le_pow_right (by decide) (by rw [List.length_take]; omega))

section
variable {m0 m : W → W} {pr : W} {M k i : Nat} {a b : List Nat} {f : Nat → Nat → Nat} {bb : Bool → Bool → Bool}

theorem ZJ.one (hf : BOp f bb) (hS : Slot C pr M) (ha : Lim a) (hb : Lim b) (h : ZJ C m0 pr f a b k m) (hk : k < M) {t : W} (ht : t.toNat = f (a.getD k 0) (b.getD k 0)) :
    ∃ m', st32 C m (pr + off4 k) t = some m' ∧ ZJ C m0 pr f a b (k + 1) m' := by
  obtain ⟨out, rfl, hT, hv⟩ := h
  obtain ⟨m', g1, g2⟩ := hT.push hS hk t
  refine ⟨m', g1, _, List.length_append, g2, ?_⟩
  rw [val_snoc, val_take_g, val_take_g, hf.split (val_take_lt ha _) (val_take_lt hb _), hv, ht, Nat.mod_eq_of_lt (hf.lt (Lim.getD ha _) (Lim.getD hb _))]

theorem ZJ.two (hf : BOp f bb) (hS : Slot C pr M) (ha : Lim a) (hb : Lim b) (h : ZJ C m0 pr f a b k m) (hi : k = 2 * i) (hk : k + 1 < M) {t : W} (ht : t.toNat = f (wd a i).toNat (wd b i).toNat) :
    ∃ m', st64 C m (pr + off4 k) t = some m' ∧ ZJ C m0 pr f a b (k + 2) m' := by
  subst hi
  obtain ⟨out, e, hT, hv⟩ := h
  obtain ⟨m', g1, g2⟩ := hT.push2 hS (by omega) (by omega) t
  rw [e] at g1
  refine ⟨m', g1, _, by rw [List.length_append, e]; rfl, g2, ?_⟩
  rw [val_snoc2, val_take_w ha, val_take_w hb, hf.split (val_take_lt ha _) (val_take_lt hb _), hv, ht, e]
end

/-- Four words are combined. -/
def B4 (C : Ctx) (g : W → W → W) : List W → PM σ SR := fun x =>
  PM.ev (fun s => ld64 C s.mem (x.getD 6 0)) fun v => PM.ev (fun s => ld64 C s.mem (x.getD 4 0)) fun v4 => PM.upd (fun m => st64 C m (x.getD 10 0) (g v v4)) <|
  PM.ev (fun s => ld64 C s.mem (x.getD 6 0 + 8)) fun v => PM.ev (fun s => ld64 C s.mem (x.getD 4 0 + 8)) fun v4 => PM.upd (fun m => st64 C m (x.getD 10 0 + 8) (g v v4)) <|
  PM.ev (fun s => ld64 C s.mem (x.getD 6 0 + 16)) fun v => PM.ev (fun s => ld64 C s.mem (x.getD 4 0 + 16)) fun v4 => PM.upd (fun m => st64 C m (x.getD 10 0 + 16) (g v v4)) <|
  PM.ev (fun s => ld64 C s.mem (x.getD 6 0 + 24)) fun v => PM.ev (fun s => ld64 C s.mem (x.getD 4 0 + 24)) fun v4 => PM.upd (fun m => st64 C m (x.getD 10 0 + 24) (g v v4)) <|
  PM.pure (.norm (((x.set 6 (x.getD 6 0 + 32)).set 4 (x.getD 4 0 + 32)).set 10 (x.getD 10 0 + 32)))

/-- One word. -/
def B1 (C : Ctx) (g : W → W → W) : List W → PM σ SR := fun x =>
  PM.ev (fun s => ld64 C s.mem (x.getD 6 0)) fun v => PM.ev (fun s => ld64 C s.mem (x.getD 4 0)) fun v4 => PM.upd (fun m => st64 C m (x.getD 10 0) (g v v4)) <|
  PM.pure (.norm (((x.set 6 (x.getD 6 0 + 8)).set 4 (x.getD 4 0 + 8)).set 10 (x.getD 10 0 + 8)))

/-- The locals of the loops. -/
def zloc (p1 p2 d op x y : W) (n1 n2 k : Nat) : List W :=
  [p1 + off4 (8 * (n2 / 8)), p1 + off4 (2 * (n2 / 2)), p1 + off4 n1, nw n2, p2 + off4 k, nw n1, p1 + off4 k, op, x, y, d + off4 k]

/-- **The whole words of two arrays are combined.** -/
theorem wp_zipw {s : St σ} {pa pb pr op x y : W} {M : Nat} {a b : List Nat} (hS : Slot C pr M) (M2 : M % 2 = 0) (ha : Src C s.mem pa a) (hb : Src C s.mem pb b) (hle : b.length ≤ a.length)
    (hN : a.length ≤ M) (hl : M < 2 ^ 32) (a8 : pa.toNat % 8 = 0) (b8 : pb.toNat % 8 = 0) (aa : Dis pa a.length pr M) (ab : Dis pb b.length pr M) {f : Nat → Nat → Nat} {bb : Bool → Bool → Bool} (hf : BOp f bb)
    {g : W → W → W} (hg : ∀ x y, (g x y).toNat = f x.toNat y.toNat) {K : List W → PM σ SR} {Q : SR → St σ → Prop}
    (hQ : ∀ s', s'.ffi = s.ffi → ZJ C s.mem pr f a b (2 * (b.length / 2)) s'.mem → wp (K (zloc pa pb pr op x y a.length b.length (2 * (b.length / 2)))) Q X s') :
    wp ((PM.while (fun x _ => some (if x.getD 6 0 ≠ x.getD 0 0 then 1 else 0)) (B4 C g) (zloc pa pb pr op x y a.length b.length 0)).seqS fun x =>
      (PM.while (fun x _ => some (if x.getD 6 0 ≠ x.getD 1 0 then 1 else 0)) (B1 C g) x).seqS K) Q X s := by
  have stp : ∀ {m k i}, ZJ C s.mem pr f a b k m → k = 2 * i → k + 1 < b.length → ld64 C m (pa + off4 k) = some (wd a i) ∧ ld64 C m (pb + off4 k) = some (wd b i) ∧
      ∃ m', st64 C m (pr + off4 k) (g (wd a i) (wd b i)) = some m' ∧ ZJ C s.mem pr f a b (k + 2) m' := fun {m k i} h hi hk => by
    obtain ⟨out, e, hT, -⟩ := id h
    have hA := hT.arr (N := M) (by omega)
    refine ⟨?_, ?_, h.two hf hS ha.lim hb.lim hi (by omega) (hg _ _)⟩
    · rw [hi]; exact (hA.out' hS M2 ha aa).rd2 a8 (by omega)
    · rw [hi]; exact (hA.out' hS M2 hb ab).rd2 b8 (by omega)
  refine wp_seqI (fun vs s' => vs = zloc pa pb pr op x y a.length b.length (8 * (b.length / 8)) ∧ s'.ffi = s.ffi ∧ ZJ C s.mem pr f a b (8 * (b.length / 8)) s'.mem) ?_ ?_
  · refine wp_it (n := b.length / 8) (lo := 0) (fun k (_ : Unit) => zloc pa pb pr op x y a.length b.length (8 * k)) (fun k _ s' => s'.ffi = s.ffi ∧ ZJ C s.mem pr f a b (8 * k) s'.mem)
      ?_ ?_ (fun _ _ q => ⟨rfl, q⟩) (Nat.zero_le _) (c0 := ()) ⟨rfl, [], rfl, .start hS, hf.zero.symm⟩ rfl
    · intro k _ s' hk
      refine ⟨_, rfl, c_ne ?_⟩
      show pa + off4 (8 * k) = pa + off4 (8 * (b.length / 8)) ↔ _
      rw [at_inj (by omega) (by omega)]; omega
    · rintro k _ s1 hk ⟨e1, h0⟩
      obtain ⟨r1, r2, m1, g1, h1⟩ := stp h0 (i := 4 * k) (by omega) (by omega)
      obtain ⟨r3, r4, m2, g2, h2⟩ := stp h1 (i := 4 * k + 1) (by omega) (by omega)
      obtain ⟨r5, r6, m3, g3, h3⟩ := stp h2 (i := 4 * k + 2) (by omega) (by omega)
      obtain ⟨r7, r8, m4, g4, h4⟩ := stp h3 (i := 4 * k + 3) (by omega) (by omega)
      have t1 : ∀ p : W, p + off4 (8 * k) + 8 = p + off4 (8 * k + 2) := fun p => at_add p (8 * k) 2
      have t2 : ∀ p : W, p + off4 (8 * k) + 16 = p + off4 (8 * k + 2 + 2) := fun p => at_add p (8 * k) 4
      have t3 : ∀ p : W, p + off4 (8 * k) + 24 = p + off4 (8 * k + 2 + 2 + 2) := fun p => at_add p (8 * k) 6
      have t4 : ∀ p : W, p + off4 (8 * k) + 32 = p + off4 (8 * (k + 1)) := fun p => at_add p (8 * k) 8
      simp only [B4, zloc, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ, t1, t2, t3, t4]
      exact wp_ev (by exact r1) (wp_ev (by exact r2) (wp_upd (by exact g1) (wp_ev (by exact r3) (wp_ev (by exact r4) (wp_upd (by exact g2) (wp_ev (by exact r5) (wp_ev (by exact r6) (wp_upd (by exact g3)
        (wp_ev (by exact r7) (wp_ev (by exact r8) (wp_upd (by exact g4) (wp_pure ⟨(), rfl, e1, h4⟩))))))))))))
  rintro vs s1 ⟨rfl, e1, h0⟩
  refine wp_seqI (fun vs s' => vs = zloc pa pb pr op x y a.length b.length (2 * (b.length / 2)) ∧ s'.ffi = s.ffi ∧ ZJ C s.mem pr f a b (2 * (b.length / 2)) s'.mem) ?_ ?_
  · refine wp_it (n := b.length / 2) (lo := 4 * (b.length / 8)) (fun k (_ : Unit) => zloc pa pb pr op x y a.length b.length (2 * k)) (fun k _ s' => s'.ffi = s.ffi ∧ ZJ C s.mem pr f a b (2 * k) s'.mem)
      ?_ ?_ (fun _ _ q => ⟨rfl, q⟩) (by omega) (c0 := ()) ⟨e1, by rw [show 2 * (4 * (b.length / 8)) = 8 * (b.length / 8) by omega]; exact h0⟩ (by rw [show 2 * (4 * (b.length / 8)) = 8 * (b.length / 8) by omega])
    · intro k _ s' hk
      refine ⟨_, rfl, c_ne ?_⟩
      show pa + off4 (2 * k) = pa + off4 (2 * (b.length / 2)) ↔ _
      rw [at_inj (by omega) (by omega)]; omega
    · rintro k _ s2 hk ⟨e2, h0⟩
      obtain ⟨r1, r2, m1, g1, h1⟩ := stp h0 (i := k) rfl (by omega)
      simp only [B1, zloc, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ, at8]
      exact wp_ev (by exact r1) (wp_ev (by exact r2) (wp_upd (by exact g1) (wp_pure ⟨(), rfl, e2, h1⟩)))
  rintro vs s2 ⟨rfl, e2, h2⟩
  exact hQ s2 e2 h2

/-- The limb that is left, combined. -/
theorem wp_zip1 {s0 s : St σ} {pa pb pr op x y : W} {M : Nat} {a b : List Nat} (hS : Slot C pr M) (M2 : M % 2 = 0) (ha : Src C s0.mem pa a) (hb : Src C s0.mem pb b) (hle : b.length ≤ a.length)
    (hN : a.length ≤ M) (hl : M < 2 ^ 32) (aa : Dis pa a.length pr M) (ab : Dis pb b.length pr M) {f : Nat → Nat → Nat} {bb : Bool → Bool → Bool} (hf : BOp f bb)
    {g : W → W → W} (hg : ∀ x y, (g x y).toNat = f x.toNat y.toNat) (e : s.ffi = s0.ffi) (h : ZJ C s0.mem pr f a b (2 * (b.length / 2)) s.mem) {F : List W → List W} {Q : SR → St σ → Prop}
    (hQ : ∀ s', s'.ffi = s0.ffi → ZJ C s0.mem pr f a b b.length s'.mem → (b.length % 2 = 0 → Q (.norm (zloc pa pb pr op x y a.length b.length b.length)) s') ∧
      (b.length % 2 = 1 → Q (.norm (F (zloc pa pb pr op x y a.length b.length (b.length - 1)))) s')) :
    wp (if (zloc pa pb pr op x y a.length b.length (2 * (b.length / 2))).getD 3 0 &&& 1 = 0 then PM.pure (.norm (zloc pa pb pr op x y a.length b.length (2 * (b.length / 2)))) else
      PM.ev (fun s => ld32 C s.mem ((zloc pa pb pr op x y a.length b.length (2 * (b.length / 2))).getD 6 0)) fun v =>
        PM.ev (fun s => ld32 C s.mem ((zloc pa pb pr op x y a.length b.length (2 * (b.length / 2))).getD 4 0)) fun v4 =>
          PM.upd (fun m => st32 C m ((zloc pa pb pr op x y a.length b.length (2 * (b.length / 2))).getD 10 0) (g v v4))
            (PM.pure (.norm (F (zloc pa pb pr op x y a.length b.length (2 * (b.length / 2))))))) Q X s := by
  refine wp_ite (fun q => ?_) fun q => ?_
  · have q := (odd_iff (n := b.length) (by omega)).mp q
    have e2 : 2 * (b.length / 2) = b.length := by omega
    rw [e2] at h ⊢
    exact wp_pure ((hQ s e h).1 q)
  · have q : b.length % 2 = 1 := by
      have : ¬ b.length % 2 = 0 := fun z => q ((odd_iff (n := b.length) (by omega)).mpr z)
      omega
    have e2 : 2 * (b.length / 2) = b.length - 1 := by omega
    rw [e2] at h ⊢
    obtain ⟨out, lo, hT, -⟩ := id h
    have hA := hT.arr (N := M) (by omega)
    obtain ⟨m', g1, h1⟩ := h.one hf hS ha.lim hb.lim (by omega) (t := g (nw (a.getD (b.length - 1) 0)) (nw (b.getD (b.length - 1) 0)))
      (by rw [hg, nwT (Lim.getD ha.lim _), nwT (Lim.getD hb.lim _)])
    rw [show b.length - 1 + 1 = b.length by omega] at h1
    refine wp_ev (by exact (hA.out' hS M2 ha aa).rd (get_getD (by omega))) (wp_ev (by exact (hA.out' hS M2 hb ab).rd (get_getD (by omega))) (wp_upd (by exact g1) (wp_pure ?_)))
    exact (hQ ⟨m', s.clock, s.ffi⟩ e h1).2 q

/-- The number that operation `op` computes. -/
def bitF (op : W) : Nat → Nat → Nat := if op = 0 then (· &&& ·) else if op = 1 then (· ||| ·) else (· ^^^ ·)

theorem bitF_op (op : W) : ∃ b, BOp (bitF op) b := by
  unfold bitF
  split
  · exact ⟨_, bAnd⟩
  split
  · exact ⟨_, bOr⟩
  · exact ⟨_, bXor⟩

theorem Pl.lt {e n : Nat} {R : Prop} {p : W} (he : e ≤ 2 ^ 32) (h : Pl e R p n) : p.toNat < 2 ^ 40 := by unfold Pl at h; omega

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
/-- **`bg_bitop`** -/
theorem bg_bitop_wp (hC : Region.Dom C) (hB : DomB C) {R : Prop} {s : St σ} (h : BigC C s.mem N off L keep)
    (op : W) {x y d : W} {a b : Nat} (hx : ORep C s.mem N L R x a) (hy : ORep C s.mem N L R y b) (hd : Dst C (off N) R d) : wp (Nm.l_bg_bitop C op x y d) (LPost C d (bitF op a b) s) X s := by
  show wp (Nm.s_bg_bitop C _ _ _ _).1 _ _ _
  dsimp only [Nm.s_bg_bitop]
  refine wp_retS (wp_ldP (f := fun x => x.getD 2 0) hC hB h hx hy rfl fun s1 pa pb la lb t hB1 => ?_)
  have ka := t.ka; have kb := t.kb
  have hS := hd.slot
  refine wp_ev (by exact t.ra) (wp_ev (by exact t.na) (wp_ev (by exact t.rb) (wp_ev (by exact t.nb) (wp_popS ?_))))
  -- the longer operand first
  refine wp_seqI (fun vs s' => s' = s1 ∧ ∃ p1 l1 p2 l2, vs = [nw l2.length, p2, nw l1.length, p1, op, x, y, d] ∧ l2.length ≤ l1.length ∧ l1.length ≤ 2 ^ 25 ∧ Src C s1.mem p1 l1 ∧ Src C s1.mem p2 l2 ∧
    Pl (off N) R p1 l1.length ∧ Pl (off N) R p2 l2.length ∧ p1.toNat % 8 = 0 ∧ p2.toNat % 8 = 0 ∧ bitF op (val l1) (val l2) = bitF op a b) ?_ ?_
  · refine wp_ite (fun q => wp_pure ⟨rfl, pb, lb, pa, la, rfl, ?_, kb, t.sb, t.sa, t.plb, t.pla, t.b8, t.a8, ?_⟩) fun q => wp_pure ⟨rfl, pa, la, pb, lb, rfl, ?_, ka, t.sa, t.sb, t.pla, t.plb, t.a8, t.b8, by rw [t.va, t.vb]⟩
    · have q : (nw la.length).toNat < (nw lb.length).toNat := q
      rw [nwT (by omega), nwT (by omega)] at q; omega
    · obtain ⟨_, hb⟩ := bitF_op op
      rw [t.va, t.vb, hb.swap]
    · have q : ¬ (nw la.length).toNat < (nw lb.length).toNat := q
      rw [nwT (by omega), nwT (by omega)] at q; omega
  rintro vs s0 ⟨rfl, p1, l1, p2, l2, rfl, hle, hl1, s1', s2', pl1, pl2, a8, b8, hop⟩
  have ap1 := (hd.ap _ _ pl1).dis
  have ap2 := (hd.ap _ _ pl2).dis
  have p1l := pl1.lt h.rep.pool
  have w4 : nw l2.length >>> (3 : Nat) <<< (5 : Nat) = off4 (8 * (l2.length / 8)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, nwT (by omega), off4_toNat (by omega), Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  have w2 : nw l2.length >>> (1 : Nat) <<< (3 : Nat) = off4 (2 * (l2.length / 2)) := half8 (by omega)
  have eL : (p1 + nw l2.length >>> (3 : Nat) <<< (5 : Nat)) :: (p1 + nw l2.length >>> (1 : Nat) <<< (3 : Nat)) :: (p1 + nw l1.length <<< (2 : Nat)) :: [nw l2.length, p2, nw l1.length, p1, op, x, y, d] =
      zloc p1 p2 d op x y l1.length l2.length 0 := by
    rw [w4, w2, shl_off4, zloc, at0, at0, at0]
  have lk := val_lt s2'.lim
  have lt1 := val_take_lt s1'.lim l2.length
  -- the end
  have fin : ∀ (s3 : St σ) (out : List Nat), s3.ffi = s0.ffi → Tgt C s0.mem s3.mem d out → out.length ≤ 2 ^ 25 → val out = bitF op a b → LPost C d (bitF op a b) s (nw out.length) s3 := fun s3 out f1 hT hl hv =>
    t.res f1 (hT.arr (by omega)) (by omega) (Nat.le_refl _) hl (by rw [List.take_length]; exact hv)
  refine wp_popS (wp_seqI (Q := popQ _ (popQ _ (retQ _))) (fun vs s' => op ≠ 0 ∧ vs = zloc p1 p2 d op x y l1.length l2.length 0 ∧ s' = s0) ?_ ?_)
  · refine wp_ite (fun q => ?_) fun q => wp_pure ⟨q, eL, rfl⟩
    have q : op = 0 := q
    show wp ((PM.while _ _ ((p1 + nw l2.length >>> (3 : Nat) <<< (5 : Nat)) :: (p1 + nw l2.length >>> (1 : Nat) <<< (3 : Nat)) :: (p1 + nw l1.length <<< (2 : Nat)) :: [nw l2.length, p2, nw l1.length, p1, op, x, y, d])).seqS _) _ _ _
    rw [eL]
    refine wp_zipw (g := (· &&& ·)) hS (by decide) s1' s2' hle (by omega) (by decide) a8 b8 ap1 ap2 bAnd (fun _ _ => BitVec.toNat_and _ _) fun s3 e3 h3 => ?_
    refine wp_seqI (fun vs s' => vs.getD 3 0 = nw l2.length ∧ s'.ffi = s0.ffi ∧ ZJ C s0.mem d (· &&& ·) l1 l2 l2.length s'.mem) ?_ ?_
    · exact wp_zip1 (g := (· &&& ·)) (F := id) hS (by decide) s1' s2' hle (by omega) (by decide) ap1 ap2 bAnd (fun _ _ => BitVec.toNat_and _ _) e3 h3 fun s' q1 q2 => ⟨fun _ => ⟨rfl, q1, q2⟩, fun _ => ⟨rfl, q1, q2⟩⟩
    · rintro vs s4 ⟨e1, e2, out, lo, hT, hv⟩
      rw [e1, ← lo]
      refine wp_pure (fin s4 out e2 hT (by omega) ?_)
      rw [← hop, hv, val_split l1 l2.length hle, bitF, ite_eq_left q, List.take_length]
      have := bAnd.split lt1 lk (val (l1.drop l2.length)) 0
      simp only [Nat.mul_zero, Nat.add_zero, Nat.and_zero] at this
      exact this.symm
  rintro vs s3 ⟨q0, rfl, rfl⟩
  obtain ⟨bb, hbf⟩ := bitF_op op
  have hx0 : ∀ x, bitF op x 0 = x := fun x => by
    unfold bitF; rw [ite_eq_right q0]; split
    · exact Nat.or_zero x
    · exact Nat.xor_zero x
  have adv : l2.length % 2 = 1 → ((zloc p1 p2 d op x y l1.length l2.length (l2.length - 1)).set 6 ((zloc p1 p2 d op x y l1.length l2.length (l2.length - 1)).getD 6 0 + 4)).set 10
      ((zloc p1 p2 d op x y l1.length l2.length (l2.length - 1)).getD 10 0 + 4) = (zloc p1 p2 d op x y l1.length l2.length l2.length).set 4 (p2 + off4 (l2.length - 1)) := fun o => by
    simp only [zloc, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ, at4]
    rw [show l2.length - 1 + 1 = l2.length by omega]
  -- the locals from here on, whatever the second pointer is
  let loc : Nat → W → List W := fun k c => (zloc p1 p2 d op x y l1.length l2.length k).set 4 c
  have loc0 : ∀ k, zloc p1 p2 d op x y l1.length l2.length k = loc k (p2 + off4 k) := fun k => rfl
  refine wp_seqI (Q := popQ _ (popQ _ (retQ _))) (fun vs s' => (∃ c, vs = loc l2.length c) ∧ s'.ffi = s3.ffi ∧ ZJ C s3.mem d (bitF op) l1 l2 l2.length s'.mem) ?_ ?_
  · refine wp_ite (fun q => ?_) fun q => ?_
    · have q : op = 1 := q
      have ef : bitF op = (· ||| ·) := by unfold bitF; rw [ite_eq_right q0, ite_eq_left q]
      rw [ef]
      refine wp_zipw (g := (· ||| ·)) hS (by decide) s1' s2' hle (by omega) (by decide) a8 b8 ap1 ap2 bOr (fun _ _ => BitVec.toNat_or _ _) fun s4 e4 h4 => ?_
      exact wp_zip1 (g := (· ||| ·)) (F := fun x => (x.set 6 (x.getD 6 0 + 4)).set 10 (x.getD 10 0 + 4)) hS (by decide) s1' s2' hle (by omega) (by decide) ap1 ap2 bOr (fun _ _ => BitVec.toNat_or _ _) e4 h4
        fun s' q1 q2 => ⟨fun _ => ⟨⟨_, loc0 _⟩, q1, q2⟩, fun o => ⟨⟨_, adv o⟩, q1, q2⟩⟩
    · have q : ¬ op = 1 := q
      have ef : bitF op = (· ^^^ ·) := by unfold bitF; rw [ite_eq_right q0, ite_eq_right q]
      rw [ef]
      refine wp_zipw (g := (· ^^^ ·)) hS (by decide) s1' s2' hle (by omega) (by decide) a8 b8 ap1 ap2 bXor (fun _ _ => BitVec.toNat_xor _ _) fun s4 e4 h4 => ?_
      exact wp_zip1 (g := (· ^^^ ·)) (F := fun x => (x.set 6 (x.getD 6 0 + 4)).set 10 (x.getD 10 0 + 4)) hS (by decide) s1' s2' hle (by omega) (by decide) ap1 ap2 bXor (fun _ _ => BitVec.toNat_xor _ _) e4 h4
        fun s' q1 q2 => ⟨fun _ => ⟨⟨_, loc0 _⟩, q1, q2⟩, fun o => ⟨⟨_, adv o⟩, q1, q2⟩⟩
  rintro vs s4 ⟨⟨c, rfl⟩, e4, h4⟩
  -- the rest of the longer one is copied: a limb,
  have cp1 : ∀ {m k}, ZJ C s3.mem d (bitF op) l1 l2 k m → l2.length ≤ k → k < l1.length → ld32 C m (p1 + off4 k) = some (nw (l1.getD k 0)) ∧
      ∃ m', st32 C m (d + off4 k) (nw (l1.getD k 0)) = some m' ∧ ZJ C s3.mem d (bitF op) l1 l2 (k + 1) m' := fun {m k} hz h1 h2 => by
    obtain ⟨out, lo, hT, -⟩ := id hz
    refine ⟨((hT.arr (N := 33555456) (by omega)).out' hS (by decide) s1' ap1).rd (get_getD h2), hz.one hbf hS s1'.lim s2'.lim (by omega) ?_⟩
    rw [getD_big h1, hx0, nwT (Lim.getD s1'.lim _)]
  -- and a word
  have cp2 : ∀ {m k i}, ZJ C s3.mem d (bitF op) l1 l2 k m → k = 2 * i → l2.length ≤ k → k + 1 < l1.length → ld64 C m (p1 + off4 k) = some (wd l1 i) ∧
      ∃ m', st64 C m (d + off4 k) (wd l1 i) = some m' ∧ ZJ C s3.mem d (bitF op) l1 l2 (k + 2) m' := fun {m k i} hz hi h1 h2 => by
    obtain ⟨out, lo, hT, -⟩ := id hz
    refine ⟨?_, hz.two hbf hS s1'.lim s2'.lim hi (by omega) ?_⟩
    · rw [hi]; exact ((hT.arr (N := 33555456) (by omega)).out' hS (by decide) s1' ap1).rd2 a8 (by omega)
    · rw [wd_big (l := l2) (i := i) (by omega), show (0 : W).toNat = 0 from rfl, hx0]
  have pne : ∀ k, k ≤ l1.length → (p1 + off4 k = p1 + off4 l1.length ↔ k = l1.length) := fun k hk => at_inj (by omega) (by omega)
  have w1 := @odd_iff l2.length (by omega)
  refine wp_seqI (Q := popQ _ (popQ _ (retQ _))) (fun vs s' => ∃ k, vs = loc k c ∧ l2.length ≤ k ∧ k ≤ l1.length ∧ (k % 2 = 0 ∨ k = l1.length) ∧ s'.ffi = s3.ffi ∧ ZJ C s3.mem d (bitF op) l1 l2 k s'.mem) ?_ ?_
  · refine wp_ite (fun q => wp_pure ⟨l2.length, rfl, Nat.le_refl _, hle, .inl (w1.mp q), e4, h4⟩) fun q => ?_
    have o : l2.length % 2 = 1 := by
      have : ¬ l2.length % 2 = 0 := fun z => q (w1.mpr z)
      omega
    refine wp_ite (fun z => ?_) fun z => wp_pure ⟨l2.length, rfl, Nat.le_refl _, hle, .inr ((pne _ hle).mp (Decidable.of_not_not z)), e4, h4⟩
    have z : l2.length ≠ l1.length := fun e => z ((pne _ hle).mpr e)
    obtain ⟨r1, m', g1, h5⟩ := cp1 h4 (Nat.le_refl _) (by omega)
    refine wp_ev (by exact r1) (wp_upd (m := m') (by exact g1) (wp_pure ⟨l2.length + 1, ?_, by omega, by omega, .inl (by omega), e4, h5⟩))
    simp only [loc, zloc, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ, at4]
  rintro vs s5 ⟨k0, rfl, k1, k2, k3, e5, h5⟩
  refine wp_seqI (Q := popQ _ (popQ _ (retQ _))) (fun vs s' => ∃ k, vs = loc k c ∧ l2.length ≤ k ∧ (k = l1.length ∨ k + 1 = l1.length) ∧ s'.ffi = s3.ffi ∧ ZJ C s3.mem d (bitF op) l1 l2 k s'.mem) ?_ ?_
  · refine wp_while (fun vs s' => ∃ k, vs = loc k c ∧ l2.length ≤ k ∧ k ≤ l1.length ∧ (k % 2 = 0 ∨ k = l1.length) ∧ s'.ffi = s3.ffi ∧ ZJ C s3.mem d (bitF op) l1 l2 k s'.mem) ?_ ⟨k0, rfl, k1, k2, k3, e5, h5⟩
    rintro vs s6 ⟨k, rfl, k1, k2, k3, e6, h6⟩
    have cnd : (p1 + off4 k + 4).toNat < (p1 + off4 l1.length).toNat ↔ k + 1 < l1.length := by
      rw [at4, BitVec.toNat_add, BitVec.toNat_add, off4_toNat (by omega), off4_toNat (by omega)]; omega
    refine ⟨_, rfl, fun q => ⟨k, rfl, k1, ?_, e6, h6⟩, fun q => ?_⟩
    · have : ¬ k + 1 < l1.length := fun z => by
        have : (if p1 + off4 k + 4 < p1 + off4 l1.length then (1 : W) else 0) = 1 := ite_eq_left (cnd.mpr z)
        exact absurd (this.symm.trans q) (by decide)
      omega
    · have z : k + 1 < l1.length := by
        by_cases z : k + 1 < l1.length
        · exact z
        · exact absurd (ite_eq_right fun y => z (cnd.mp y)) q
      obtain ⟨r1, m', g1, h7⟩ := cp2 h6 (i := k / 2) (by omega) k1 z
      refine wp_ev (by exact r1) (wp_upd (m := m') (by exact g1) (wp_pure ⟨k + 2, ?_, by omega, by omega, by omega, e6, h7⟩))
      simp only [loc, zloc, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ, at8]
  rintro vs s6 ⟨k, rfl, k1, k2, e6, h6⟩
  refine wp_seqI (Q := popQ _ (popQ _ (retQ _))) (fun vs s' => vs = loc k c ∧ s'.ffi = s3.ffi ∧ ZJ C s3.mem d (bitF op) l1 l2 l1.length s'.mem) ?_ ?_
  · refine wp_ite (fun z => ?_) fun z => ?_
    · have z : k ≠ l1.length := fun e => z ((pne _ (by omega)).mpr e)
      have k3 : k + 1 = l1.length := by omega
      obtain ⟨r1, m', g1, h7⟩ := cp1 h6 k1 (by omega)
      rw [k3] at h7
      exact wp_ev (by exact r1) (wp_upd (m := m') (by exact g1) (wp_pure ⟨rfl, e6, h7⟩))
    · have z : k = l1.length := (pne _ (by omega)).mp (Decidable.of_not_not z)
      rw [z] at h6 ⊢
      exact wp_pure ⟨rfl, e6, h6⟩
  rintro vs s7 ⟨rfl, e7, out, lo, hT, hv⟩
  have := fin s7 out e7 hT (by omega) (by rw [hv, List.take_length, List.take_of_length_le hle, hop])
  rw [lo] at this
  exact wp_pure this

end

end ConPanqueque.Lift.Big
#print axioms ConPanqueque.Lift.Big.bg_len32_wp
#print axioms ConPanqueque.Lift.Big.bg_bits_raw_wp
#print axioms ConPanqueque.Lift.Big.bg_shl_wp
#print axioms ConPanqueque.Lift.Big.bg_shr_wp
#print axioms ConPanqueque.Lift.Big.bg_bitop_wp
