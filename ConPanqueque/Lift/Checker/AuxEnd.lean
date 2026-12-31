import ConPanqueque.Lift.Checker.Restart

/-!
# the end of one of the program's own texts

**`aux_end_wp`**: the table of the one-level lists is emptied again, the numbers of the names, levels and expressions begin again, and the text at hand is the input.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend

variable {σ : Type}

/-- Several cells are written, one after the other. -/
def mset (m : W → W) (l : List (W × W)) : W → W := l.foldl (fun m x => upd1 m x.1 x.2) m

/-- The last value written at `q`. -/
def lastv : List (W × W) → W → Option W
  | [], _ => none
  | x :: t, q => (lastv t q).or (if q = x.1 then some x.2 else none)

theorem mset_val (q : W) : ∀ (l : List (W × W)) (m : W → W), mset m l q = (lastv l q).getD (m q)
  | [], _ => rfl
  | x :: t, m => by
    show mset (upd1 m x.1 x.2) t q = _
    rw [mset_val q t]
    show _ = ((lastv t q).or (if q = x.1 then some x.2 else none)).getD (m q)
    cases lastv t q with
    | some v => rfl
    | none =>
      by_cases c : q = x.1
      · rw [ite_eq_left c]; subst c; exact upd1_self _ _ _
      · rw [ite_eq_right c]; exact upd1_ne _ _ c

theorem mset_get {m : W → W} {l : List (W × W)} {q v : W} (h : lastv l q = some v) : mset m l q = v := by rw [mset_val, h]; rfl

theorem mset_out {q : W} : ∀ {l : List (W × W)} {m : W → W}, (∀ x ∈ l, q ≠ x.1) → mset m l q = m q
  | [], _, _ => rfl
  | x :: t, m, h => (mset_out (l := t) fun y hy => h y (.tail _ hy)).trans (upd1_ne _ _ (h x (.head _)))

/-- The cells of a text's beginning. -/
def AeW (q : W) : Prop := (113816633344 ≤ q.toNat ∧ q.toNat < 114890375168) ∨ q.toNat = 68719483480 ∨ q.toNat = 68719483616 ∨ q.toNat = 68719483568 ∨ q.toNat = 68719483136 ∨ q.toNat = 68719483144 ∨ q.toNat = 68719483152 ∨
  q.toNat = 68719483192 ∨ q.toNat = 68719483160 ∨ q.toNat = 68719478816 ∨ q.toNat = 68719483184 ∨ (108447924224 ≤ q.toNat ∧ q.toNat < 112742891520)

theorem AeW.st {q : W} (h : AeW q) : StW q := by unfold AeW at h; unfold StW RkW; omega

/-- What `aux_end` leaves. -/
structure AeP (C : Ctx) (s s' : St σ) : Prop where
  ffi : s'.ffi = s.ffi
  out : ∀ q, ¬ AeW q → s'.mem q = s.mem q
  l0 : ld32 C s'.mem (ll1A 0) = ld32 C s.mem (ll1A 0)
  l1 : L1z C s'.mem
  fin : s'.mem 68719483480 = 69793218560 + s.mem 68719476736
  rel : s'.mem 68719483616 = 69793218560
  mta : s'.mem 68719483568 = 0
  nie : s'.mem 68719483136 = 0
  nnm : s'.mem 68719483144 = 1
  nlv : s'.mem 68719483152 = 1
  nrec : s'.mem 68719483160 = 0
  aux : s'.mem 68719478816 = 0

/-- The cells that `aux_end` writes. -/
def aeL (e : W) : List (W × W) := [(68719483480, e), (68719483616, 69793218560), (68719483568, 0), (68719483136, 0), (68719483144, 1), (68719483152, 1), (68719483184, 0), (68719483192, 0), (68719483160, 0), (68719478816, 0)]

theorem aeL_num {e : W} : ∀ x ∈ aeL e, x.1.toNat < 68719483641 ∧ AeW x.1 := by
  unfold aeL AeW
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  and_intros <;> decide

theorem Fd_aux_end {C : Ctx} (hctx : CtxOK C Nm.prog Nm.exns) : (Fd C Nm.prog (nm [97, 117, 120, 95, 101, 110, 100]) [] : PM σ W) = Nm.l_aux_end C := by unfold Fd; rw [Nm.F_aux_end hctx]; rfl

variable {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} {Q : W → St σ → Prop}

/-- What is not known stays not known. -/
theorem L1z.frame {m m' : W → W} (h : L1z C m) (o : ∀ q : W, (113816633344 ≤ q.toNat ∧ q.toNat < 114890375168) ∨ (108447924224 ≤ q.toNat ∧ q.toNat < 112742891520) → m' q = m q) : L1z C m' :=
  ⟨fun i hi => by
      have := xiA_nat hi; have := align8_toNat (xiA i)
      exact (ld32_congr (by omega) (o _ (.inr (by omega)))).trans (h.x i hi),
    fun i i1 i2 => by
      have := ll1A_nat (i := i) (by omega); have := align8_toNat (ll1A i)
      exact (ld32_congr (by omega) (o _ (.inl (by omega)))).trans (h.l i i1 i2)⟩

/-- **`aux_end`.**  The numbers of the levels are below `N`, those of the expressions below `M`. -/
theorem aux_end_wp (hA : DomAll C) {N : Nat} (hN : s.mem 68719483152 = nw N) (h1 : 1 ≤ N) (h27 : N ≤ 134217728) (hz : ∀ i, N ≤ i → i < 134217728 → ld32 C s.mem (ll1A i) = some 0)
    {M : Nat} (hM : s.mem 68719483136 = nw M) (hM9 : M ≤ 1000000000) (hzx : ∀ i, M ≤ i → i < 2 ^ 30 → ld32 C s.mem (xiA i) = some 0)
    (hK : ∀ s', AeP C s s' → Q 0 s') : wp (Nm.l_aux_end C) Q X s := by
  dsimp only [Nm.l_aux_end, Nm.s_aux_end]
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) ?_
  rw [hN]
  refine wp_retS (wp_seqI (fun _ s1 => s1.ffi = s.ffi ∧ (∀ q : W, ¬ (113816633344 ≤ q.toNat ∧ q.toNat < 114890375168) → s1.mem q = s.mem q) ∧ ld32 C s1.mem (ll1A 0) = ld32 C s.mem (ll1A 0) ∧ ∀ i, 1 ≤ i → i < 134217728 → ld32 C s1.mem (ll1A i) = some 0) ?_ fun vs s1 h => ?_)
  · refine wp_popS ?_
    refine wp_while (fun vs s1 => ∃ i, 1 ≤ i ∧ i ≤ N ∧ vs = [nw N, nw i] ∧ s1.ffi = s.ffi ∧ (∀ q : W, ¬ (113816633344 ≤ q.toNat ∧ q.toNat < 114890375168) → s1.mem q = s.mem q) ∧ ld32 C s1.mem (ll1A 0) = ld32 C s.mem (ll1A 0) ∧ (∀ j, 1 ≤ j → j < i → ld32 C s1.mem (ll1A j) = some 0) ∧ ∀ j, N ≤ j → j < 134217728 → ld32 C s1.mem (ll1A j) = some 0)
      ?_ ⟨1, Nat.le_refl _, h1, rfl, rfl, fun _ _ => rfl, rfl, fun j j1 j2 => absurd j2 (by omega), hz⟩
    rintro _ s1 ⟨i, i1, iN, rfl, a1, a2, a3, a4, a5⟩
    refine ⟨_, rfl, fun c => ?_, fun c => ?_⟩
    · have e : i = N := by
        refine Nat.le_antisymm iN (Nat.not_lt.mp fun x => ?_)
        exact absurd c (by show ¬ (if nw i < nw N then (1 : W) else 0) = 0; rw [ite_eq_left (BitVec.lt_def.2 (by rw [nw64 (by omega), nw64 (by omega)]; exact x))]; decide)
      subst e
      exact ⟨a1, a2, a3, fun j j1 j2 => by
        by_cases x : j < i
        · exact a4 j j1 x
        · exact a5 j (Nat.not_lt.mp x) j2⟩
    · have lt : i < N := Nat.lt_of_le_of_ne iN fun e => c (by
        subst e; show (if nw i < nw i then (1 : W) else 0) = 0
        exact ite_eq_right (BitVec.lt_irrefl _))
      have e1 := ll1A_nat (i := i) (by omega)
      have e2 := align8_toNat (ll1A i)
      obtain ⟨m2, b0, b1, b2, b3⟩ := st32_frame (C := C) (m := s1.mem) (a := ll1A i) 0 (by omega) (hA _ (by rw [e2]; omega) (by omega) (by omega))
      refine wp_upd b0 (wp_pure ⟨i + 1, by omega, lt, ?_, a1, fun q hq => (b3 q (ne_of_toNat (by omega))).trans (a2 q hq), ?_, fun j j1 j2 => ?_, fun j j1 j2 => ?_⟩)
      · show [nw N, nw i + 1] = _; rw [Txt.nw_succ i]
      · have := ll1A_nat (i := 0) (by omega)
        exact (b2 _ (by omega) (ne_of_toNat (by omega))).trans a3
      · by_cases x : j = i
        · subst x; exact b1.trans (by decide)
        · have := ll1A_nat (i := j) (by omega)
          exact (b2 _ (by omega) (ne_of_toNat (by omega))).trans (a4 j j1 (by omega))
      · have := ll1A_nat (i := j) (by omega)
        exact (b2 _ (by omega) (ne_of_toNat (by omega))).trans (a5 j j1 j2)
  obtain ⟨a1, a2, a3, a4⟩ := h
  have nx : ∀ {i : Nat}, i < 2 ^ 30 → ∀ m m' : W → W, (∀ q : W, ¬ (113816633344 ≤ q.toNat ∧ q.toNat < 114890375168) → m' q = m q) → ld32 C m' (xiA i) = ld32 C m (xiA i) := fun {i} hi m m' o => by
    have := xiA_nat hi; have := align8_toNat (xiA i)
    exact ld32_congr (by omega) (o _ (by omega))
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) ?_
  rw [a2 _ (by decide), hM]
  refine wp_seqI (fun _ s2 => s2.ffi = s1.ffi ∧ (∀ q : W, ¬ (108447924224 ≤ q.toNat ∧ q.toNat < 112742891520) → s2.mem q = s1.mem q) ∧ ∀ i, i < 2 ^ 30 → ld32 C s2.mem (xiA i) = some 0) ?_ fun vs s2 h => ?_
  · refine wp_popS ?_
    refine wp_while (fun us s2 => ∃ i, i ≤ M ∧ us = nw M :: nw i :: vs ∧ s2.ffi = s1.ffi ∧ (∀ q : W, ¬ (108447924224 ≤ q.toNat ∧ q.toNat < 112742891520) → s2.mem q = s1.mem q) ∧ (∀ j, j < i → ld32 C s2.mem (xiA j) = some 0) ∧ ∀ j, M ≤ j → j < 2 ^ 30 → ld32 C s2.mem (xiA j) = some 0)
      ?_ ⟨0, Nat.zero_le _, rfl, rfl, fun _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero _), fun j j1 j2 => (nx j2 _ _ a2).trans (hzx j j1 j2)⟩
    rintro _ s2 ⟨i, iN, rfl, b1, b2, b4, b5⟩
    refine ⟨_, rfl, fun c => ?_, fun c => ?_⟩
    · have e : i = M := by
        refine Nat.le_antisymm iN (Nat.not_lt.mp fun x => ?_)
        exact absurd c (by show ¬ (if nw i < nw M then (1 : W) else 0) = 0; rw [ite_eq_left (BitVec.lt_def.2 (by rw [nw64 (by omega), nw64 (by omega)]; exact x))]; decide)
      subst e
      exact ⟨b1, b2, fun j j2 => by
        by_cases x : j < i
        · exact b4 j x
        · exact b5 j (Nat.not_lt.mp x) j2⟩
    · have lt : i < M := Nat.lt_of_le_of_ne iN fun e => c (by
        subst e; show (if nw i < nw i then (1 : W) else 0) = 0
        exact ite_eq_right (BitVec.lt_irrefl _))
      have e1 := xiA_nat (i := i) (by omega)
      have e2 := align8_toNat (xiA i)
      obtain ⟨m2, d0, d1, d2, d3⟩ := st32_frame (C := C) (m := s2.mem) (a := xiA i) 0 (by omega) (hA _ (by rw [e2]; omega) (by omega) (by omega))
      refine wp_upd d0 (wp_pure ⟨i + 1, lt, ?_, b1, fun q hq => (d3 q (ne_of_toNat (by omega))).trans (b2 q hq), fun j j2 => ?_, fun j j1 j2 => ?_⟩)
      · show nw M :: (nw i + 1) :: vs = _; rw [Txt.nw_succ i]
      · by_cases x : j = i
        · subst x; exact d1.trans (by decide)
        · have := xiA_nat (i := j) (by omega)
          exact (d2 _ (by omega) (ne_of_toNat (by omega))).trans (b4 j (by omega))
      · have := xiA_nat (i := j) j2
        exact (d2 _ (by omega) (ne_of_toNat (by omega))).trans (b5 j j1 j2)
  · obtain ⟨b1, b2, b3⟩ := h
    refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) ?_
    iterate 10 refine wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_
    refine wp_pure ?_
    refine (fun (s3 : St σ) (h : s3.mem = mset s2.mem (aeL (69793218560 + s2.mem 68719476736)) ∧ s3.ffi = s2.ffi) => ?_ : ∀ s3 : St σ, s3.mem = mset s2.mem (aeL (69793218560 + s2.mem 68719476736)) ∧ s3.ffi = s2.ffi → Q 0 s3) _ ⟨rfl, rfl⟩
    obtain ⟨e, ef⟩ := h
    have g : ∀ q, ¬ AeW q ∨ (113816633344 ≤ q.toNat ∧ q.toNat < 114890375168) ∨ (108447924224 ≤ q.toNat ∧ q.toNat < 112742891520) → s3.mem q = s2.mem q := fun q hq => by
      rw [e]
      refine mset_out fun x hx c => ?_
      have := aeL_num x hx
      rw [← c] at this
      unfold AeW at hq this; omega
    have gl : ∀ i, i < 134217728 → ld32 C s3.mem (ll1A i) = ld32 C s1.mem (ll1A i) := fun i hi => by
      have := ll1A_nat (i := i) (by omega); have := align8_toNat (ll1A i)
      exact ld32_congr (by omega) ((g _ (.inr (.inl (by omega)))).trans (b2 _ (by omega)))
    have gx : ∀ i, i < 2 ^ 30 → ld32 C s3.mem (xiA i) = some 0 := fun i hi => by
      have := xiA_nat hi; have := align8_toNat (xiA i)
      exact (ld32_congr (by omega) (g _ (.inr (.inr (by omega))))).trans (b3 i hi)
    have gm : s2.mem 68719476736 = s.mem 68719476736 := (b2 _ (by decide)).trans (a2 _ (by decide))
    exact hK _ ⟨ef.trans (b1.trans a1), fun q hq => (g q (.inl hq)).trans ((b2 q fun c => hq (by unfold AeW; omega)).trans (a2 q fun c => hq (.inl c))), (gl 0 (by omega)).trans a3, ⟨gx, fun i i1 i2 => (gl i i2).trans (a4 i i1 i2)⟩,
      by rw [e, ← gm]; exact mset_get rfl, by rw [e]; exact mset_get rfl, by rw [e]; exact mset_get rfl, by rw [e]; exact mset_get rfl, by rw [e]; exact mset_get rfl, by rw [e]; exact mset_get rfl, by rw [e]; exact mset_get rfl, by rw [e]; exact mset_get rfl⟩
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.aux_end_wp
