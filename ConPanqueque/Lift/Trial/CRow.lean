import ConPanqueque.Lift.Trial.NameList
import ConPanqueque.Lift.Trial.RecTop
import ConPanqueque.Lift.Trial.FeKeep

/-!
# Trial: the row of a constant is handed out and written

**`c_row_new_wp`**: `c_row` gives a constant a row of its own.  **`fe_pk_wp`**: `fe_pk` writes one word.  **`row_puts`**: the stores of `fe_inst` into the row.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName ld32_congr align8_toNat addK lo32_small ne_of_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit

variable {σ : Type}

/-- The cell with the row of the constant `c`. -/
def cxC (c : Nat) : W := 98784247808 + nw c <<< (2 : Nat)
/-- The address of the row `i`. -/
def rowA (i : Nat) : W := 94489280512 + nw i <<< (7 : Nat)

theorem cxC_nat {c : Nat} (h : c < 2 ^ 27) : (cxC c).toNat = 98784247808 + 4 * c := cxA h
theorem rowA_nat {i : Nat} (h : i < 2 ^ 25) : (rowA i).toNat = 94489280512 + 128 * i := by
  have h1 : (nw i).toNat = i := nw_toNat (by omega)
  have e := ctA (w := nw i) (k := 0) (by rw [h1]; exact h) (by decide)
  rw [show (94489280512 + nw i <<< (7 : Nat) + 0 : W) = rowA i from BitVec.add_zero _, h1] at e
  exact e
theorem rowA_add {i : Nat} (h : i < 2 ^ 25) {k : W} (hk : k.toNat < 128) : (rowA i + k).toNat = 94489280512 + 128 * i + k.toNat := by
  have h1 : (nw i).toNat = i := nw_toNat (by omega)
  have e := ctA (w := nw i) (k := k) (by rw [h1]; exact h) hk
  rw [h1] at e; exact e

/-- **The rows in use**: below the counter, and no two constants share one but row 0. -/
def CinC (C : Ctx) (m : W → W) : Prop := ∃ n, ld64 C m 68719476848 = some (nw n) ∧ n ≤ 2 ^ 25 ∧ (∀ c, c < 2 ^ 27 → ∃ i, ld32 C m (cxC c) = some (nw i) ∧ i < max n 1) ∧
  ∀ c c' i, c < 2 ^ 27 → c' < 2 ^ 27 → 0 < i → i < 2 ^ 25 → ld32 C m (cxC c) = some (nw i) → ld32 C m (cxC c') = some (nw i) → c = c'

theorem CinC.keep {C : Ctx} {m m' : W → W} (h : CinC C m) (e : m' 68719476848 = m 68719476848) (e' : ∀ q : W, 98784247808 ≤ q.toNat → q.toNat < 99321118720 → m' q = m q) : CinC C m' := by
  have e32 : ∀ c, c < 2 ^ 27 → ld32 C m' (cxC c) = ld32 C m (cxC c) := fun c hc => by
    have := cxC_nat hc; have := align8_toNat (cxC c)
    exact ld32_congr (by omega) (e' _ (by omega) (by omega))
  obtain ⟨n, h1, h2, h3, h4⟩ := h
  refine ⟨n, (ld64_congr' e).trans h1, h2, fun c hc => by rw [e32 c hc]; exact h3 c hc, fun c c' i a1 a2 a3 a4 => ?_⟩
  rw [e32 c a1, e32 c' a2]; exact h4 c c' i a1 a2 a3 a4

/-- What `c_row` does. -/
structure CRowP (C : Ctx) (c : Nat) (m : W → W) (i : Nat) (m' : W → W) : Prop where
  pos : 0 < i
  lt : i < 2 ^ 25
  cin : CinC C m'
  own : ld32 C m' (cxC c) = some (nw i)
  oth : ∀ c', c' < 2 ^ 27 → c' ≠ c → ld32 C m' (cxC c') = ld32 C m (cxC c') ∧ ∀ j, j < 2 ^ 25 → ld32 C m (cxC c') = some (nw j) → j ≠ i
  was : ld32 C m (cxC c) = some (nw i) ∨ ld32 C m (cxC c) = some 0
  out : ∀ q : W, q.toNat ≠ 68719476848 → ¬ (98784247808 ≤ q.toNat ∧ q.toNat < 99321118720) → m' q = m q

theorem c_row_new_wp {C : Ctx} {X : MlS → W → St σ → Prop} (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} (hc : CinC C s.mem) {c : Nat} (h : c < 2 ^ 27) :
    wp (Nm.l_c_row C (nw c)) (fun w s' => s'.ffi = s.ffi ∧ ∃ i, w = rowA i ∧ CRowP C c s.mem i s'.mem) X s := by
  have gC : C.dom 68719476848 = true := hA _ (by decide) (by decide) (by decide)
  obtain ⟨n, h1, h2, h3, h4⟩ := hc
  obtain ⟨i, i1, i2⟩ := h3 c h
  have cN := cxC_nat h
  have a8 := align8_toNat (cxC c)
  unfold Nm.l_c_row
  show wp (Nm.s_c_row C _).1 _ _ _
  dsimp only [Nm.s_c_row]
  refine wp_ev (a := nw i) i1 (wp_retS ?_)
  refine wp_seqI (fun vs s' => s'.ffi = s.ffi ∧ ∃ j, vs = [nw j, nw c] ∧ CRowP C c s.mem j s'.mem) (wp_ite (fun q => ?_) fun q => ?_) ?_
  · have i0 : i = 0 := nw_inj (by omega) (by decide) q
    subst i0
    refine wp_ev (a := nw n) h1 (wp_seqI (fun vs s' => s' = s ∧ vs = [nw (max n 1), nw c]) (wp_ite (fun q => wp_pure ⟨rfl, ?_⟩) fun q => wp_pure ⟨rfl, ?_⟩) ?_)
    · obtain rfl : n = 0 := nw_inj (by omega) (by decide) q
      rfl
    · have : n ≠ 0 := fun e => q (by rw [e]; rfl)
      rw [show max n 1 = n by omega]
    rintro vs s1 ⟨rfl, rfl⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    generalize hN : max n 1 = N at *
    refine wp_ite (fun _ => wp_throw (hX _)) fun q => ?_
    have q : N < 33554432 := by
      have : ¬ (33554432 : W).toNat ≤ (nw N).toNat := q
      rw [nw_toNat (by omega), show (33554432 : W).toNat = 33554432 from rfl] at this; omega
    obtain ⟨m1, e1, e2, e3, e4⟩ := st32_frame (C := C) (m := s1.mem) (a := cxC c) (nw N) (by omega) (hA _ (by omega) (by omega) (by omega))
    rw [lo32_small (by rw [nw_toNat (by omega)]; omega)] at e2
    refine wp_upd (m := m1) e1 (wp_upd (m := upd1 m1 68719476848 (nw N + 1)) (st64_dom gC) (wp_pure ⟨rfl, N, rfl, ?_⟩))
    have o1 : ∀ b : W, b.toNat % 4 = 0 → 68719476856 ≤ b.toNat → ld32 C (upd1 m1 68719476848 (nw N + 1)) b = ld32 C m1 b := fun b b1 b2 =>
      ld32_congr b1 (upd1_ne _ _ (ne_of_toNat (by have := align8_toNat b; have : (68719476848 : W).toNat = 68719476848 := rfl; omega)))
    have eo : ∀ c', c' < 2 ^ 27 → c' ≠ c → ld32 C (upd1 m1 68719476848 (nw N + 1)) (cxC c') = ld32 C s1.mem (cxC c') := fun c' h' hne => by
      have := cxC_nat h'
      exact (o1 _ (by omega) (by omega)).trans (e3 _ (by omega) (ne_of_toNat (by omega)))
    have es : ld32 C (upd1 m1 68719476848 (nw N + 1)) (cxC c) = some (nw N) := (o1 _ (by omega) (by omega)).trans e2
    have hlt : ∀ c' j, c' < 2 ^ 27 → j < 2 ^ 25 → ld32 C s1.mem (cxC c') = some (nw j) → j < N := fun c' j h' hj e => by
      obtain ⟨i', a1, a2⟩ := h3 c' h'
      have : j = i' := nw_inj (by omega) (by omega) (Option.some.inj (e.symm.trans a1))
      omega
    refine ⟨by omega, by omega, ⟨N + 1, ?_, by omega, fun c' h' => ?_, fun c' c'' j a1 a2 a3 a4 a5 a6 => ?_⟩, es, fun c' h' hne => ⟨eo c' h' hne, fun j hj e => Nat.ne_of_lt (hlt c' j h' hj e)⟩, .inr i1, fun q q1 q2 => ?_⟩
    · exact (ld64_dom gC).trans (congrArg some ((upd1_self m1 68719476848 (nw N + 1)).trans (nw_succ (by omega))))
    · by_cases e : c' = c
      · subst e; exact ⟨N, es, by omega⟩
      · obtain ⟨i', a1, a2⟩ := h3 c' h'
        exact ⟨i', (eo c' h' e).trans a1, by omega⟩
    · by_cases d1 : c' = c <;> by_cases d2 : c'' = c
      · rw [d1, d2]
      · subst d1; rw [es] at a5; rw [eo c'' a2 d2] at a6
        have := nw_inj (by omega) (by omega) (Option.some.inj a5); have := hlt c'' j a2 a4 a6; omega
      · subst d2; rw [es] at a6; rw [eo c' a1 d1] at a5
        have := nw_inj (by omega) (by omega) (Option.some.inj a6); have := hlt c' j a1 a4 a5; omega
      · rw [eo c' a1 d1] at a5; rw [eo c'' a2 d2] at a6; exact h4 c' c'' j a1 a2 a3 a4 a5 a6
    · show upd1 m1 _ _ q = _
      rw [upd1_ne _ _ (ne_of_toNat q1)]
      exact e4 q (ne_of_toNat (by omega))
  · have i0 : 0 < i := Nat.pos_of_ne_zero fun e => q (by rw [e]; rfl)
    refine wp_pure ⟨rfl, i, rfl, i0, by omega, ⟨n, h1, h2, h3, h4⟩, i1, fun c' h' hne => ⟨rfl, fun j hj e e' => ?_⟩, .inl i1, fun _ _ _ => rfl⟩
    subst e'; exact hne (h4 c' c j h' h i0 hj e i1)
  · rintro vs s1 ⟨f1, j, rfl, hj⟩
    exact wp_pure ⟨f1, j, rfl, hj⟩

theorem fe_pk_wp {C : Ctx} {X : MlS → W → St σ → Prop} (hA : DomAll C) {s : St σ} (c : W) :
    wp (Nm.l_fe_pk C c) (fun _ s' => s'.ffi = s.ffi ∧ ∀ q, q ≠ 68719477984 → s'.mem q = s.mem q) X s := by
  have gl : ∀ a : W, a.toNat % 8 = 0 → 68719476736 ≤ a.toNat → a.toNat < 68719480000 → ld64 C s.mem a = some (s.mem a) := fun a a1 a2 a3 => ld64_dom (hA a a1 (by omega) (by omega))
  unfold Nm.l_fe_pk
  show wp (Nm.s_fe_pk C _).1 _ _ _
  dsimp only [Nm.s_fe_pk]
  have M : ∀ {m : PM σ SR} {k : List W → PM σ SR} {v : W}, (∀ (Q : SR → St σ → Prop), (∀ x, Q (.norm [x, v, c]) s) → wp m Q X s) → (∀ x, wp (k [x, v, c]) (fun r s' => ∃ w, r = .retv w ∧ s'.ffi = s.ffi ∧ ∀ q, q ≠ 68719477984 → s'.mem q = s.mem q) X s) →
      wp (m.seqS k) (fun r s' => ∃ w, r = .retv w ∧ s'.ffi = s.ffi ∧ ∀ q, q ≠ 68719477984 → s'.mem q = s.mem q) X s := fun h1 h2 =>
    wp_seqI (fun vs s' => s' = s ∧ ∃ x, vs = [x, _, c]) (h1 _ fun x => ⟨rfl, x, rfl⟩) (by rintro vs s1 ⟨rfl, x, rfl⟩; exact h2 x)
  refine wp_ev (gl _ (by decide) (by decide) (by decide)) (wp_ev (gl _ (by decide) (by decide) (by decide)) (wp_ev (gl _ (by decide) (by decide) (by decide)) (wp_retS ?_)))
  refine wp.imp (Q := fun r s' => ∃ w, r = .retv w ∧ s'.ffi = s.ffi ∧ ∀ q, q ≠ 68719477984 → s'.mem q = s.mem q) ?_ (fun r s' ⟨w, e, h⟩ => by subst e; exact h) fun _ _ _ x => x
  refine M (fun Q h => wp_ite (fun _ => wp_ite (fun _ => wp_pure (h _)) fun _ => wp_pure (h _)) fun _ => wp_pure (h _)) fun x => ?_
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero]
  refine wp_ev (gl _ (by decide) (by decide) (by decide)) (M (fun Q h => wp_ite (fun _ => wp_ite (fun _ => wp_ite (fun _ => wp_pure (h _)) fun _ => wp_pure (h _)) fun _ => wp_pure (h _)) fun _ => wp_pure (h _)) fun x => ?_)
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero]
  refine wp_ev (gl _ (by decide) (by decide) (by decide)) (M (fun Q h => wp_ite (fun _ => wp_ite (fun _ => wp_ite (fun _ => wp_pure (h _)) fun _ => wp_pure (h _)) fun _ => wp_pure (h _)) fun _ => wp_pure (h _)) fun x => ?_)
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero]
  refine wp_ev (gl _ (by decide) (by decide) (by decide)) (M (fun Q h => wp_ite (fun _ => wp_ite (fun _ => wp_ite (fun _ => wp_pure (h _)) fun _ => wp_pure (h _)) fun _ => wp_pure (h _)) fun _ => wp_pure (h _)) fun x => ?_)
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero]
  refine wp_ev (gl _ (by decide) (by decide) (by decide)) (M (fun Q h => wp_ite (fun _ => wp_ite (fun _ => wp_ite (fun _ => wp_pure (h _)) fun _ => wp_pure (h _)) fun _ => wp_pure (h _)) fun _ => wp_pure (h _)) fun x => ?_)
  exact wp_upd (st64_dom (hA _ (by decide) (by decide) (by decide))) (wp_pure ⟨0, rfl, rfl, fun q hq => upd1_ne _ _ hq⟩)

/-- **The words of the row of an installed constant.** -/
structure RowF (C : Ctx) (m : W → W) (r : W) (kd fl ty vl ls np ar rs : W) : Prop where
  kd : ld8 C m (r) = some kd
  fl : ld8 C m (r + 1) = some fl
  cl : ld8 C m (r + 2) = some 0
  ty : ld32 C m (r + 4) = some ty
  vl : ld32 C m (r + 8) = some vl
  ls : ld32 C m (r + 12) = some ls
  np : ld32 C m (r + 16) = some np
  ar : ld32 C m (r + 20) = some ar
  rs : ld32 C m (r + 24) = some rs

theorem row_puts {C : Ctx} (hA : DomAll C) (m : W → W) {i : Nat} (hi : i < 2 ^ 25) {kd fl ty vl ls np ar rs : W} (h0 : kd.toNat < 256) (h1 : fl.toNat < 256) (h4 : ty.toNat < 2 ^ 32)
    (h8 : vl.toNat < 2 ^ 32) (h12 : ls.toNat < 2 ^ 32) (h16 : np.toNat < 2 ^ 32) (h20 : ar.toNat < 2 ^ 32) (h24 : rs.toNat < 2 ^ 32) :
    ∃ m1 m2 m3 m4 m5 m6 m7 m8 m9, st8 C m (rowA i + 1) fl = some m1 ∧ st8 C m1 (rowA i + 2) 0 = some m2 ∧ st32 C m2 (rowA i + 4) ty = some m3 ∧ st32 C m3 (rowA i + 8) vl = some m4 ∧
      st32 C m4 (rowA i + 12) ls = some m5 ∧ st32 C m5 (rowA i + 16) np = some m6 ∧ st32 C m6 (rowA i + 20) ar = some m7 ∧ st32 C m7 (rowA i + 24) rs = some m8 ∧ st8 C m8 (rowA i) kd = some m9 ∧
      RowF C m9 (rowA i) kd fl ty vl ls np ar rs ∧ ∀ q : W, ¬ (94489280512 + 128 * i ≤ q.toNat ∧ q.toNat < 94489280512 + 128 * i + 32) → m9 q = m q := by
  have r0 := rowA_nat hi
  have rk : ∀ k : W, k.toNat < 128 → (rowA i + k).toNat = 94489280512 + 128 * i + k.toNat := fun k hk => rowA_add hi hk
  have r1 := rk 1 (by decide); have r2 := rk 2 (by decide); have r4 := rk 4 (by decide); have r8 := rk 8 (by decide); have r12 := rk 12 (by decide)
  have r16 := rk 16 (by decide); have r20 := rk 20 (by decide); have r24 := rk 24 (by decide)
  simp only [show (1 : W).toNat = 1 from rfl, show (2 : W).toNat = 2 from rfl, show (4 : W).toNat = 4 from rfl, show (8 : W).toNat = 8 from rfl, show (12 : W).toNat = 12 from rfl,
    show (16 : W).toNat = 16 from rfl, show (20 : W).toNat = 20 from rfl, show (24 : W).toNat = 24 from rfl] at r1 r2 r4 r8 r12 r16 r20 r24
  generalize rowA i = r at *
  generalize g1 : r + 1 = a1 at *; generalize g2 : r + 2 = a2 at *; generalize g4 : r + 4 = a4 at *; generalize g8 : r + 8 = a8 at *; generalize g12 : r + 12 = a12 at *
  generalize g16 : r + 16 = a16 at *; generalize g20 : r + 20 = a20 at *; generalize g24 : r + 24 = a24 at *
  have dm : ∀ a : W, 94489280512 ≤ a.toNat → a.toNat < 98784247808 → C.dom (align8 a) = true := fun a b1 b2 => by
    have := align8_toNat a; exact hA _ (by omega) (by omega) (by omega)
  obtain ⟨m1, s1, x1, o1, y1, z1, -⟩ := st8_frame (C := C) (m := m) (a := a1) fl (dm _ (by omega) (by omega))
  obtain ⟨m2, s2, x2, o2, y2, z2, -⟩ := st8_frame (C := C) (m := m1) (a := a2) 0 (dm _ (by omega) (by omega))
  obtain ⟨m3, s3, x3, z3, o3⟩ := st32_frame (C := C) (m := m2) (a := a4) ty (by omega) (dm _ (by omega) (by omega))
  obtain ⟨m4, s4, x4, z4, o4⟩ := st32_frame (C := C) (m := m3) (a := a8) vl (by omega) (dm _ (by omega) (by omega))
  obtain ⟨m5, s5, x5, z5, o5⟩ := st32_frame (C := C) (m := m4) (a := a12) ls (by omega) (dm _ (by omega) (by omega))
  obtain ⟨m6, s6, x6, z6, o6⟩ := st32_frame (C := C) (m := m5) (a := a16) np (by omega) (dm _ (by omega) (by omega))
  obtain ⟨m7, s7, x7, z7, o7⟩ := st32_frame (C := C) (m := m6) (a := a20) ar (by omega) (dm _ (by omega) (by omega))
  obtain ⟨m8, s8, x8, z8, o8⟩ := st32_frame (C := C) (m := m7) (a := a24) rs (by omega) (dm _ (by omega) (by omega))
  obtain ⟨m9, s9, x9, o9, y9, z9, -⟩ := st8_frame (C := C) (m := m8) (a := r) kd (dm _ (by omega) (by omega))
  rw [lo32_small h4] at x3; rw [lo32_small h8] at x4; rw [lo32_small h12] at x5; rw [lo32_small h16] at x6; rw [lo32_small h20] at x7; rw [lo32_small h24] at x8
  -- the first word of the row
  have w0 : ld32 C m8 r = ld32 C m2 r := by
    rw [z8 r (by omega) (ne_of_toNat (by omega)), z7 r (by omega) (ne_of_toNat (by omega)), z6 r (by omega) (ne_of_toNat (by omega)), z5 r (by omega) (ne_of_toNat (by omega)),
      z4 r (by omega) (ne_of_toNat (by omega)), z3 r (by omega) (ne_of_toNat (by omega))]
  have b0 : ∀ a : W, r.toNat ≤ a.toNat → a.toNat < r.toNat + 4 → ld8 C m8 a = ld8 C m2 a := fun a b1 b2 => ld8_of_half (y := r) (by omega) b1 b2 w0
  have small : ∀ x : W, x.toNat < 256 → BitVec.ofNat 64 (x.toNat % 256) = x := fun x hx => by rw [Nat.mod_eq_of_lt hx]; exact BitVec.ofNat_toNat _ _ |>.trans (by simp)
  refine ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, s1, s2, s3, s4, s5, s6, s7, s8, s9, ⟨x9.trans (congrArg some (small _ h0)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun q hq => ?_⟩
  · rw [g1, y9 _ (ne_of_toNat (by omega)), b0 _ (by omega) (by omega), y2 _ (ne_of_toNat (by omega)), x1, small _ h1]
  · rw [g2, y9 _ (ne_of_toNat (by omega)), b0 _ (by omega) (by omega), x2]; rfl
  · rw [g4, z9 _ (by omega) (by omega), z8 _ (by omega) (ne_of_toNat (by omega)), z7 _ (by omega) (ne_of_toNat (by omega)), z6 _ (by omega) (ne_of_toNat (by omega)), z5 _ (by omega) (ne_of_toNat (by omega)), z4 _ (by omega) (ne_of_toNat (by omega)), x3]
  · rw [g8, z9 _ (by omega) (by omega), z8 _ (by omega) (ne_of_toNat (by omega)), z7 _ (by omega) (ne_of_toNat (by omega)), z6 _ (by omega) (ne_of_toNat (by omega)), z5 _ (by omega) (ne_of_toNat (by omega)), x4]
  · rw [g12, z9 _ (by omega) (by omega), z8 _ (by omega) (ne_of_toNat (by omega)), z7 _ (by omega) (ne_of_toNat (by omega)), z6 _ (by omega) (ne_of_toNat (by omega)), x5]
  · rw [g16, z9 _ (by omega) (by omega), z8 _ (by omega) (ne_of_toNat (by omega)), z7 _ (by omega) (ne_of_toNat (by omega)), x6]
  · rw [g20, z9 _ (by omega) (by omega), z8 _ (by omega) (ne_of_toNat (by omega)), x7]
  · rw [g24, z9 _ (by omega) (by omega), x8]
  · have ne : ∀ a : W, r.toNat ≤ a.toNat → a.toNat < r.toNat + 32 → q ≠ align8 a := fun a b1 b2 => ne_of_toNat (by have := align8_toNat a; omega)
    rw [o9 q (ne _ (by omega) (by omega)), o8 q (ne _ (by omega) (by omega)), o7 q (ne _ (by omega) (by omega)), o6 q (ne _ (by omega) (by omega)), o5 q (ne _ (by omega) (by omega)),
      o4 q (ne _ (by omega) (by omega)), o3 q (ne _ (by omega) (by omega)), o2 q (ne _ (by omega) (by omega)), o1 q (ne _ (by omega) (by omega))]
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.c_row_new_wp
#print axioms ConPanqueque.Lift.Stores.fe_pk_wp
#print axioms ConPanqueque.Lift.Stores.row_puts
