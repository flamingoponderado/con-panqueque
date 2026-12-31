import ConPanqueque.Lift.Checker.LnAs
import ConPanqueque.Lift.Checker.Nx

/-!
# a number that is not the next one

**`fe_newix_wp`**: the numbers between the counter and the new number are marked as not taken; a number below the counter must be free.  **`Gap`** says what the call leaves, for the tables of the names and of the levels.
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front

variable {σ : Type}

theorem nw_inj' {i j : Nat} (h1 : i < 2 ^ 64) (h2 : j < 2 ^ 64) (h : nw i = nw j) : i = j := by
  have := congrArg BitVec.toNat h; rwa [nw64 h1, nw64 h2] at this

theorem int_dig {Y : List UInt8} {v : Nat} (h : ConLeche.Json.IntText Y v) : ∀ (k : Nat) (hk : k < Y.length), (Y[k].toNat ^^^ 48) ≤ 9 := by
  have d9 : ∀ b : Fin 256, 48 ≤ b.val → b.val ≤ 57 → (b.val ^^^ 48) ≤ 9 := by decide +kernel
  have dd : ∀ c : UInt8, ConLeche.Json.IsDigit c → (c.toNat ^^^ 48) ≤ 9 := fun c hc => d9 ⟨c.toNat, c.toNat_lt⟩ (UInt8.le_iff_toNat_le.mp hc.1) (UInt8.le_iff_toNat_le.mp hc.2)
  have all : ∀ c ∈ Y, (c.toNat ^^^ 48) ≤ 9 := by
    cases h with
    | zero => intro c hc; rw [List.mem_singleton.mp hc]; decide
    | digits h1 h2 h3 =>
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact dd _ ⟨UInt8.le_iff_toNat_le.mpr (Nat.le_trans (by decide) (UInt8.le_iff_toNat_le.mp h1)), h2⟩
      · exact dd _ (h3 c hc)
  exact fun k hk => all _ (List.getElem_mem hk)

theorem int_fun {Y : List UInt8} {v w : Nat} (h : ConLeche.Json.IntText Y v) (k : ConLeche.Json.IntText Y w) : v = w := by
  cases h with
  | zero => cases k with
    | zero => rfl
    | digits h1 _ _ => exact absurd h1 (by decide)
  | digits h1 _ _ => cases k with
    | zero => exact absurd h1 (by decide)
    | digits _ _ _ => rfl

/-- **A number of the text is one number**: one reading ends at a byte that is no digit, the other before a comma. -/
theorem num_uniq {B : Nat → Nat} {l Y Y' t : List UInt8} {i i' d e : Nat} (h1 : At B (l ++ Y) d) (hd : 9 < dg B d) (I1 : ConLeche.Json.IntText Y i) (h2 : At B ((l ++ Y') ++ 44 :: t) e) (I2 : ConLeche.Json.IntText Y' i') : i = i' := by
  have ld : l.length + Y.length = d := by rw [← List.length_append]; exact h1.len
  have g1 : ∀ (k : Nat) (hk : k < Y.length), B (l.length + k) = Y[k].toNat := fun k hk => by
    have a := h1.ats (l.length + k) (by rw [List.length_append]; omega)
    rw [Nat.zero_add] at a
    rw [a, List.getElem_append_right (Nat.le_add_right _ _)]; simp
  have g2 : ∀ (k : Nat) (hk : k < Y'.length), B (l.length + k) = Y'[k].toNat := fun k hk => by
    have a := h2.ats (l.length + k) (by simp only [List.length_append]; omega)
    rw [Nat.zero_add] at a
    rw [a, List.getElem_append_left (by rw [List.length_append]; omega), List.getElem_append_right (Nat.le_add_right _ _)]; simp
  have g3 : B (l.length + Y'.length) = 44 := by
    have a := h2.ats (l.length + Y'.length) (by simp only [List.length_append, List.length_cons]; omega)
    rw [Nat.zero_add] at a
    rw [a, List.getElem_append_right (by rw [List.length_append]; exact Nat.le_refl _)]; simp
  have hl : Y.length = Y'.length := by
    rcases Nat.lt_trichotomy Y.length Y'.length with x | x | x
    · have a := int_dig I2 Y.length x
      rw [← g2 Y.length x, ld] at a
      unfold dg at hd; omega
    · exact x
    · have a := int_dig I1 Y'.length x
      rw [← g1 Y'.length x, g3] at a
      exact absurd a (by decide)
  have : Y = Y' := List.ext_getElem hl fun k k1 k2 => UInt8.toNat_inj.mp ((g1 k k1).symm.trans (g2 k k2))
  subst this
  exact int_fun I1 I2

theorem Fd_newix {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 a3 a4 : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 110, 101, 119, 105, 120]) [a0, a1, a2, a3, a4] = Nm.l_fe_newix C a0 a1 a2 a3 a4 := by
  unfold Fd; rw [Nm.F_fe_newix h]; rfl
theorem Fd_lvof {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 108, 118, 95, 111, 102]) [a0, a1] = Nm.l_fe_lv_of C a0 a1 := by
  unfold Fd; rw [Nm.F_fe_lv_of h]; rfl

/-- **The counter `c` of the table `T` comes to the number `n`** (it was `N`), when it was below.  (`lim`: the numbers stay below; the end of a number that was read and the correction of the line's number are free.) -/
structure Gap (C : Ctx) (m m' : W → W) (c T : W) (lim N n : Nat) : Prop where
  bd : n = N ∨ n < lim
  same : ∀ q : W, q ≠ c → q ≠ 68719483184 → q ≠ 68719483392 → ¬ (T.toNat ≤ q.toNat ∧ q.toNat < T.toNat + 4 * lim) → m' q = m q
  cnt : m' c = nw (if n < N then N else n)
  free : n < N → ld32 C m (T + nw n <<< (2 : Nat)) = some 0
  tab : ∀ j, j < 2 ^ 28 → ld32 C m' (T + nw j <<< (2 : Nat)) = if N ≤ j ∧ j < n then some 0 else ld32 C m (T + nw j <<< (2 : Nat))

theorem ta_nat {T : W} (hT : T.toNat < 2 ^ 37) {j : Nat} (h : j < 2 ^ 30) : (T + nw j <<< (2 : Nat)).toNat = T.toNat + 4 * j := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega

section
variable {C : Ctx} {m m0 m' : W → W} {c T : W} {lim N n : Nat}

/-- The number is the next one. -/
theorem Gap.refl (h : m c = nw N) : Gap C m m c T lim N N :=
  ⟨.inl rfl, fun _ _ _ _ _ => rfl, by rw [ite_eq_right (Nat.lt_irrefl _)]; exact h, fun x => absurd x (Nat.lt_irrefl _), fun j _ => (ite_eq_right (by omega)).symm⟩

theorem Gap.lt (h : Gap C m m' c T lim N n) (x : n < N) : n < lim := h.bd.resolve_left (Nat.ne_of_lt x)

/-- The end of a number may have been written before. -/
theorem Gap.pre (h : Gap C m m' c T lim N n) (hT : 68720525312 ≤ T.toNat ∧ T.toNat < 2 ^ 37 ∧ T.toNat % 8 = 0) (hl : lim ≤ 2 ^ 28) (o : ∀ q : W, q ≠ 68719483392 → m q = m0 q) : Gap C m0 m' c T lim N n := by
  have e : ∀ j, j < 2 ^ 28 → ld32 C m (T + nw j <<< (2 : Nat)) = ld32 C m0 (T + nw j <<< (2 : Nat)) := fun j hj => by
    have a := ta_nat hT.2.1 (j := j) (by omega)
    have b := align8_toNat (T + nw j <<< (2 : Nat))
    exact ld32_congr (by omega) (o _ (ne_of_toNat (by rw [show (68719483392 : W).toNat = 68719483392 from rfl]; omega)))
  exact ⟨h.bd, fun q q1 q2 q3 q4 => (h.same q q1 q2 q3 q4).trans (o q q3), h.cnt, fun x => (e n (by have := h.lt x; omega)).symm.trans (h.free x), fun j hj => by rw [h.tab j hj, e j hj]⟩

/-- **A second gap adds nothing**, when the first was to the same number, or there was none. -/
theorem Gap.comp {m1 : W → W} {i : Nat} (h : Gap C m m1 c T lim N i) (k : Gap C m1 m' c T lim (if i < N then N else i) n) (hl : lim ≤ 2 ^ 28) (e : i = N ∨ i = n) : Gap C m m' c T lim N n := by
  have b1 := h.bd; have b2 := k.bd
  have bn : n = N ∨ n < lim := by
    rcases e with rfl | rfl
    · rcases b2 with x | x
      · rw [ite_eq_right (Nat.lt_irrefl _)] at x; exact .inl x
      · exact .inr x
    · exact b1
  refine ⟨bn, fun q q1 q2 q3 q4 => (k.same q q1 q2 q3 q4).trans (h.same q q1 q2 q3 q4), k.cnt.trans (congrArg nw (by
    rcases e with rfl | rfl
    · rw [ite_eq_right (Nat.lt_irrefl i)]
    · by_cases x : i < N
      · simp only [ite_eq_left x]
      · simp only [ite_eq_right x, ite_eq_right (Nat.lt_irrefl i)])), fun x => ?_, fun j hj => ?_⟩
  · have xl : n < 2 ^ 28 := by omega
    have a := k.free (by rcases e with rfl | rfl <;> split <;> omega)
    rw [h.tab n xl, ite_eq_right (by omega)] at a
    exact a
  · rw [k.tab j hj, h.tab j hj]
    by_cases x : N ≤ j ∧ j < n
    · rw [ite_eq_left x]
      by_cases y : (if i < N then N else i) ≤ j ∧ j < n
      · rw [ite_eq_left y]
      · rw [ite_eq_right y, ite_eq_left (by rcases e with rfl | rfl <;> split at y <;> omega)]
    · rw [ite_eq_right x, ite_eq_right (by rcases e with rfl | rfl <;> split <;> omega), ite_eq_right (by rcases e with rfl | rfl <;> omega)]

/-- What is outside the table, the counter and the two free words. -/
theorem Gap.txt (h : Gap C m m' c T lim N n) (hT : 86973087744 ≤ T.toNat) (hc : c.toNat < 69793218560) (q : W) (q1 : 69793218560 ≤ q.toNat) (q2 : q.toNat < 86973087744) : m' q = m q :=
  h.same q (ne_of_toNat (by omega)) (ne_of_toNat (by rw [show (68719483184 : W).toNat = 68719483184 from rfl]; omega)) (ne_of_toNat (by rw [show (68719483392 : W).toNat = 68719483392 from rfl]; omega)) (by omega)

set_option maxHeartbeats 1600000 in
/-- **`fe_newix`.** -/
theorem fe_newix_wp (hA : DomAll C) {X : MlS → W → St σ → Prop} (hP : ∀ s, X (nm [69, 114, 114]) 15 s) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} (p : W) (hc : c = 68719483144 ∨ c = 68719483152) (hT : 68720525312 ≤ T.toNat ∧ T.toNat < 2 ^ 37 ∧ T.toNat % 8 = 0) (hl : lim ≤ 2 ^ 28)
    (hN : s.mem c = nw N) (hN28 : N ≤ 2 ^ 28) (hn : n < 2 ^ 63) {Q : W → St σ → Prop} (hK : ∀ s', s'.ffi = s.ffi → Gap C s.mem s'.mem c T lim N n → Q 0 s') : wp (Nm.l_fe_newix C p c T (nw n) (nw lim)) Q X s := by
  have k84 : (68719483184 : W).toNat = 68719483184 := rfl
  have c1 : c.toNat < 68719483184 ∧ 68719483136 < c.toNat ∧ c.toNat % 8 = 0 := by rcases hc with rfl | rfl <;> decide
  have dc : ∀ m : W → W, ld64 C m c = some (m c) := fun m => by unfold ld64; exact ite_eq_left (hA _ (by omega) (by omega) (by omega))
  dsimp only [Nm.l_fe_newix, Nm.s_fe_newix]
  refine wp_ite (fun _ => wp_throw (hX _)) fun g => ?_
  have nl : n < lim := by
    have g : ¬ (nw lim).toNat ≤ (nw n).toNat := g
    rw [nw64 (by omega), nw64 (by omega)] at g; omega
  refine wp_ev (dc _) ?_
  rw [hN]
  refine wp_ite (fun g1 => ?_) fun g1 => ?_
  · have lt : n < N := by rw [BitVec.lt_def, nw64 (by omega), nw64 (by omega)] at g1; exact g1
    obtain ⟨u, hu⟩ := tab_ex hA s.mem T (by omega) (j := n) (by omega)
    refine wp_ev hu (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun u0 => ?_)
    have u0 := Decidable.not_not.mp u0
    refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure ?_))
    refine hK _ rfl ⟨.inr nl, fun q _ q2 _ _ => upd1_ne _ _ q2, ?_, fun _ => by rw [hu, u0], fun j hj => ?_⟩
    · rw [ite_eq_left lt]; exact (upd1_ne _ _ (ne_of_toNat (by omega))).trans hN
    · have a := ta_nat hT.2.1 (j := j) (by omega)
      have b := align8_toNat (T + nw j <<< (2 : Nat))
      rw [ite_eq_right (by omega)]
      exact ld32_congr (by omega) (upd1_ne _ _ (ne_of_toNat (by omega)))
  · have ge : N ≤ n := by rw [BitVec.lt_def, nw64 (by omega), nw64 (by omega)] at g1; exact Nat.not_lt.mp g1
    refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by omega) (by omega) (by omega)) ?_))
    generalize hm1 : upd1 (upd1 s.mem 68719483184 _) c (nw n) = m1
    have o1 : ∀ q, q ≠ c → q ≠ 68719483184 → m1 q = s.mem q := fun q q1 q2 => by rw [← hm1]; exact (upd1_ne _ _ q1).trans (upd1_ne _ _ q2)
    have c2 : m1 c = nw n := by rw [← hm1]; exact upd1_self _ _ _
    have t1 : ∀ j, j < 2 ^ 28 → ld32 C m1 (T + nw j <<< (2 : Nat)) = ld32 C s.mem (T + nw j <<< (2 : Nat)) := fun j hj => by
      have a := ta_nat hT.2.1 (j := j) (by omega)
      have b := align8_toNat (T + nw j <<< (2 : Nat))
      exact ld32_congr (by omega) (o1 _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)))
    refine wp_retS (wp_seqI (fun _ s2 => s2.ffi = s.ffi ∧ (∀ q : W, ¬ (T.toNat ≤ q.toNat ∧ q.toNat < T.toNat + 4 * lim) → s2.mem q = m1 q) ∧ ∀ j, j < 2 ^ 28 → ld32 C s2.mem (T + nw j <<< (2 : Nat)) = if N ≤ j ∧ j < n then some 0 else ld32 C s.mem (T + nw j <<< (2 : Nat)))
      ?_ fun _ s2 ⟨a1, a2, a3⟩ => wp_pure (hK s2 a1 ⟨.inr nl, fun q q1 q2 _ q4 => (a2 q q4).trans (o1 q q1 q2), ?_, fun x => absurd x (Nat.not_lt.mpr ge), a3⟩))
    · refine wp_while (fun vs s2 => ∃ i, N ≤ i ∧ i ≤ n ∧ vs = [nw i, p, c, T, nw n, nw lim] ∧ s2.ffi = s.ffi ∧ (∀ q : W, ¬ (T.toNat ≤ q.toNat ∧ q.toNat < T.toNat + 4 * lim) → s2.mem q = m1 q) ∧
          ∀ j, j < 2 ^ 28 → ld32 C s2.mem (T + nw j <<< (2 : Nat)) = if N ≤ j ∧ j < i then some 0 else ld32 C s.mem (T + nw j <<< (2 : Nat)))
        ?_ ⟨N, Nat.le_refl _, ge, rfl, rfl, fun _ _ => rfl, fun j hj => (t1 j hj).trans (ite_eq_right (by omega)).symm⟩
      rintro _ s2 ⟨i, Ni, iN, rfl, b1, b2, b4⟩
      refine ⟨_, rfl, fun c => ?_, fun c => ?_⟩
      · have e : i = n := by
          refine Nat.le_antisymm iN (Nat.not_lt.mp fun x => ?_)
          exact absurd c (by show ¬ (if nw i < nw n then (1 : W) else 0) = 0; rw [ite_eq_left (BitVec.lt_def.2 (by rw [nw64 (by omega), nw64 (by omega)]; exact x))]; decide)
        subst e
        exact ⟨b1, b2, b4⟩
      · have lt : i < n := Nat.lt_of_le_of_ne iN fun e => c (by
          subst e; show (if nw i < nw i then (1 : W) else 0) = 0
          exact ite_eq_right (BitVec.lt_irrefl _))
        have e1 := ta_nat hT.2.1 (j := i) (by omega)
        have e2 := align8_toNat (T + nw i <<< (2 : Nat))
        obtain ⟨m2, d0, d1, d2, d3⟩ := st32_frame (C := C) (m := s2.mem) (a := T + nw i <<< (2 : Nat)) 0 (by omega) (hA _ (by rw [e2]; omega) (by omega) (by omega))
        refine wp_upd d0 (wp_pure ⟨i + 1, by omega, lt, ?_, b1, fun q hq => (d3 q (ne_of_toNat (by omega))).trans (b2 q hq), fun j hj => ?_⟩)
        · show [nw i + 1, p, _, T, nw n, nw lim] = _; rw [show nw i + 1 = nw (i + 1) from (BitVec.ofNat_add i 1).symm]
        · by_cases x : j = i
          · subst x; rw [ite_eq_left ⟨Ni, Nat.lt_succ_self _⟩]; exact d1.trans (by decide)
          · have := ta_nat hT.2.1 (j := j) (by omega)
            rw [d2 _ (by omega) (ne_of_toNat (by omega)), b4 j hj]
            have : (N ≤ j ∧ j < i) ↔ (N ≤ j ∧ j < i + 1) := by omega
            simp only [this]
    · rw [ite_eq_right (Nat.not_lt.mpr ge)]
      exact (a2 c (by omega)).trans c2

/-- **`fe_lv_of`**: a level's number that is taken. -/
theorem lv_of_wp (hA : DomAll C) {X : MlS → W → St σ → Prop} (hP : ∀ s, X (nm [69, 114, 114]) 15 s) {p : W} {u : Nat} (vu : u < 1000000000) {s : St σ} {Q : W → St σ → Prop}
    (hK : ∀ yu, u < (s.mem 68719483152).toNat → ld32 C s.mem (112742891520 + nw u <<< (2 : Nat)) = some yu → (yu = 0 → u = 0) → Q yu s) : wp (Nm.l_fe_lv_of C p (nw u)) Q X s := by
  dsimp only [Nm.l_fe_lv_of, Nm.s_fe_lv_of]
  refine wp_ev (glb hA s.mem 68719483152 (by decide) (by decide) (by decide)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c1 => ?_)
  have lu : u < (s.mem 68719483152).toNat := by rw [BitVec.le_def, nw_toNat (n := u) (by omega)] at c1; omega
  obtain ⟨yu, hu⟩ := tab_ex hA s.mem 112742891520 (by decide) vu
  refine wp_ev hu ?_
  refine wp_retS (wp_seqI (fun vs s' => vs = [yu, p, nw u] ∧ s' = s ∧ (yu = 0 → u = 0)) ?_ ?_)
  · refine wp_ite (fun h0 => wp_ite (fun _ => by opn; exact bad_call hA hP _) fun h1 => wp_pure ⟨rfl, rfl, fun _ => ?_⟩) fun h0 => wp_pure ⟨rfl, rfl, fun h => absurd h h0⟩
    have := Decidable.not_not.mp h1
    rw [← nw_toNat (n := u) (by omega), this]; rfl
  · rintro _ _ ⟨rfl, rfl, hu0⟩
    exact wp_pure (hK yu lu hu hu0)

/-- The call of `fe_lv_of`. -/
theorem lv_of_call (hA : DomAll C) {X : MlS → W → St σ → Prop} (hP : ∀ s, X (nm [69, 114, 114]) 15 s) {p : W} {u : Nat} (vu : u < 1000000000) {s : St σ} {α : Type} {onRet : W → PM σ α} {Q : α → St σ → Prop}
    (hK : ∀ yu, u < (s.mem 68719483152).toNat → ld32 C s.mem (112742891520 + nw u <<< (2 : Nat)) = some yu → (yu = 0 → u = 0) → wp (onRet yu) Q X s.dec) : wp (PM.call (Nm.l_fe_lv_of C p (nw u)) onRet PM.throw) Q X s :=
  wp_call ((lv_of_wp hA hP vu (s := s.dec) hK).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
end

end ConPanqueque.Lift.Txt
