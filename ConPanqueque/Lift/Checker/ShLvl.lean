import ConPanqueque.Lift.Checker.ShDm
import ConLeche.Verify.Inductives.DirectGen

/-!
# levels

**`sc_lz_wp`**: an answer that is not 0 says the level is zero everywhere.  **`sc_lmax_wp`**, **`sc_limax_wp`**: a level with the value of the maximum, and of the
impredicative one.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

section
variable {σ : Type}

theorem Fd_sc_lz {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 108, 122]) [a0] = Nm.l_sc_lz C a0 := by
  unfold Fd; rw [Nm.F_sc_lz h]; rfl
theorem Fd_never {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 : W) : Fd (σ := σ) C Nm.prog (nm [108, 118, 95, 110, 101, 118, 101, 114, 95, 122, 101, 114, 111]) [a0] = Nm.l_lv_never_zero C a0 := by
  unfold Fd; rw [Nm.F_lv_never_zero h]; rfl
theorem Fd_sc_lmax {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 108, 109, 97, 120]) [a0, a1] = Nm.l_sc_lmax C a0 a1 := by
  unfold Fd; rw [Nm.F_sc_lmax h]; rfl

variable {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop}

/-- The tag of a level, and what it says. -/
theorem lvTag {C : Ctx} {m : W → W} {a : Atoms} (h : Lvl.LvRep C m a) {j : Nat} (hj : j < a.nl) :
    ∃ t x y, ld8 C m (Lvl.LVA j + 8) = some (nw t) ∧ ld32 C m (Lvl.LVA j) = some (nw x) ∧ ld32 C m (Lvl.LVA j + 4) = some (nw y) ∧
      ((t = 0 ∧ a.lvl j = .zero) ∨ Lvl.LvDen a j t x y (a.lvl j)) := by
  by_cases h0 : a.lvl j = .zero
  · obtain ⟨r, f, r0, h1, h2, -⟩ := h.ex
    have hc := h.cap
    have j0 : j = 0 := Nat.eq_zero_of_not_pos fun q => (h2 j q hj).nz h0
    have hr := h1 j hj
    exact ⟨(r j).t, _, _, (hr.bytes (by omega) (by rw [j0, r0]; decide)).1, hr.w0, hr.w4, .inl ⟨by rw [j0]; exact r0, h0⟩⟩
  · obtain ⟨t, x, y, h1, h2, h3, h4⟩ := h.row hj h0
    exact ⟨t, x, y, h1, h2, h3, .inr h4⟩

/-- The row of a level. -/
theorem Svc.lrow (hS : Svc σ p) {m : W → W} {g : Gs} (h : Inv p m g) {l : Nat} (hl : l < g.A.nl) : ∃ t x y, t < 5 ∧ ld8 p.C m (86973087744 + nw l <<< (4 : Nat) + 8) = some (nw t) ∧ ld32 p.C m (86973087744 + nw l <<< (4 : Nat)) = some (nw x) ∧
    ld32 p.C m (86973087744 + nw l <<< (4 : Nat) + 4) = some (nw y) ∧ ((t = 0 ∧ g.A.lvl l = .zero) ∨ Lvl.LvDen g.A l t x y (g.A.lvl l)) := by
  obtain ⟨t, x, y, h1, h2, h3, h4⟩ := lvTag (hS.lr _ _ h) hl
  exact ⟨t, x, y, by rcases h4 with h4 | h4 | h4 | h4 | h4 <;> omega, h1, h2, h3, h4⟩

theorem or1 {a b : Prop} [Decidable a] [Decidable b] : ((if a then 1 else 0) ||| if b then 1 else 0 : W) = 0 ↔ ¬ a ∧ ¬ b := by
  by_cases h1 : a <;> by_cases h2 : b <;> simp [h1, h2]
theorem or3 {a b c : Prop} [Decidable a] [Decidable b] [Decidable c] : (((if a then 1 else 0) ||| if b then 1 else 0) ||| if c then 1 else 0 : W) = 0 ↔ ¬ a ∧ ¬ b ∧ ¬ c := by
  by_cases h1 : a <;> by_cases h2 : b <;> by_cases h3 : c <;> simp [h1, h2, h3]
theorem and1 {a b : Prop} [Decidable a] [Decidable b] : ((if a then 1 else 0) &&& if b then 1 else 0 : W) = 0 ↔ ¬ (a ∧ b) := by
  by_cases h1 : a <;> by_cases h2 : b <;> simp [h1, h2]

theorem sc_lz_wp (hctx : CtxOK p.C Nm.prog Nm.exns) (hS : Svc σ p) {g : Gs} : ∀ (N : Nat) (s : St σ) (l : Nat), Inv p s.mem g → s.clock ≤ N → l < g.A.nl →
    wp (Nm.l_sc_lz p.C (nw l)) (fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ (w ≠ 0 ↔ LZero (g.A.lvl l))) X s := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro s l hA hN hl
    show wp (((PM.while _ _ _).seqS _).retS) _ _ _
    simp only [Fd_sc_lz hctx]
    refine wp_retS (wp_seqS (wp_while (fun vs s' => ∃ l', vs = [nw l'] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ s'.clock ≤ N ∧ l' < g.A.nl ∧ (LZero (g.A.lvl l') ↔ LZero (g.A.lvl l))) ?_ ⟨l, rfl, rfl, rfl, hN, hl, .rfl⟩))
    rintro _ s1 ⟨l1, rfl, m1, f1, n1, hl1, hg⟩
    refine ⟨1, rfl, fun h => absurd h (by decide), fun _ => ?_⟩
    have m1 : s1.dec.mem = s.mem := m1
    have f1 : s1.dec.ffi = s.ffi := f1
    have n1 : s1.dec.clock ≤ N := Nat.le_trans (Nat.sub_le _ _) n1
    revert m1 f1 n1; generalize s1.dec = s1; intro m1 f1 n1
    have c2 := (hS.ok _ _ hA).2.1
    obtain ⟨t, x, y, t5, h1, h2, h3, h4⟩ := hS.lrow hA hl1
    rw [← m1] at h1 h2
    refine wp_ite (fun c => wp_pure ⟨m1, f1, fun _ => hg.1 ?_, fun _ => by decide⟩) fun c => wp_ev h1 ?_
    · obtain rfl := (nw_iff (b := 0) (by omega) (by decide)).1 c
      rw [(hS.lr _ _ hA).zero]; exact fun _ => rfl
    have l0 : l1 ≠ 0 := fun h => c (by rw [h]; rfl)
    refine wp_ite (fun c1 => wp_popS (wp_seqS ?_)) fun c1 => wp_pure ⟨m1, f1, fun h => absurd rfl h, fun h => ?_⟩
    rotate_left
    · have h := hg.2 h
      exfalso
      rcases h4 with ⟨rfl, h4⟩ | ⟨rfl, -, -, h4⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -, -, h4⟩
      · obtain ⟨r, f, -, -, e2, -⟩ := (hS.lr _ _ hA).ex
        exact absurd h4 (e2 l1 (Nat.pos_of_ne_zero l0) hl1).nz
      · have := h fun _ => 0; rw [h4] at this; exact absurd this (Nat.succ_ne_zero _)
      · exact c1 (or1.2 ⟨by decide, by decide⟩)
      · exact c1 (or1.2 ⟨by decide, by decide⟩)
      · have := h fun _ => 1; rw [h4] at this; exact absurd this (by decide : ¬ (1 : Nat) = 0)
    have c1 := or1.1 c1
    have t1 : t ≠ 1 := fun h => c1.1 (by rw [h]; rfl)
    have t4 : t ≠ 4 := fun h => c1.2 (by rw [h]; rfl)
    rcases h4 with ⟨rfl, h4⟩ | ⟨rfl, -⟩ | ⟨rfl, a1, a2, a3⟩ | ⟨rfl, a1, a2, a3⟩ | ⟨rfl, -⟩
    · obtain ⟨r, f, -, -, e2, -⟩ := (hS.lr _ _ hA).ex
      exact absurd h4 (e2 l1 (Nat.pos_of_ne_zero l0) hl1).nz
    · exact absurd rfl t1
    · refine wp_pos rfl (wp_ev h2 (wp_callN n1 (fun hc => ih _ hc s1.dec x (by rw [show s1.dec.mem = s.mem from m1]; exact hA) (Nat.le_refl _) (by omega)) ?_))
      rintro w s2 n2 ⟨m2, f2, hw⟩
      have m2 : s2.mem = s.mem := m2.trans m1
      have f2 : s2.ffi = s.ffi := f2.trans f1
      refine wp_ite (fun c => wp_pure ⟨m2, f2, fun h => absurd rfl h, fun h => absurd c (hw.2 fun φ => ?_)⟩) fun c => wp_pure (wp_ev (by rw [m2]; exact h3) (wp_pure ⟨y, rfl, m2, f2, n2, by omega, fun h => hg.1 ?_, fun h φ => ?_⟩))
      · have := hg.2 h φ; rw [a3] at this; exact Nat.le_zero.1 (this ▸ Nat.le_max_left _ _)
      · rw [a3]; intro φ; show max _ _ = 0; rw [hw.1 c φ, h φ]; rfl
      · have := hg.2 h φ; rw [a3] at this; exact Nat.le_zero.1 (this ▸ Nat.le_max_right _ _)
    · refine wp_neg (show ¬ (3 : W) = 2 by decide) (wp_pure (wp_ev (by rw [m1]; exact h3) (wp_pure ⟨y, rfl, m1, f1, n1, by omega, fun h => hg.1 ?_, fun h φ => ?_⟩)))
      · rw [a3]; intro φ; show (if _ = 0 then 0 else _) = 0; rw [ite_eq_left (h φ)]
      · have := hg.2 h φ; rw [a3] at this
        have this : (if (g.A.lvl y).eval φ = 0 then 0 else max ((g.A.lvl x).eval φ) ((g.A.lvl y).eval φ)) = 0 := this
        by_cases c : (g.A.lvl y).eval φ = 0
        · exact c
        · rw [ite_eq_right c] at this; exact Nat.le_zero.1 (this ▸ Nat.le_max_right _ _)
    · exact absurd rfl t4

/-- A level with these values. -/
def Lev (p : Pm) (R : (W → W) → Gs → Prop) (φ : HolFfiState σ) (N : Nat) (g : Gs) (v : (Name → Nat) → Nat) (w : W) (s' : St σ) : Prop :=
  ∃ g' j, w = nw j ∧ j < g'.A.nl ∧ (∀ ψ, (g'.A.lvl j).eval ψ = v ψ) ∧ At p R φ N s' g' ∧ Up g g'

theorem Lev.old {s : St σ} {g : Gs} (hA : At p R φ N s g) {l : Nat} (hl : l < g.A.nl) {v : (Name → Nat) → Nat} (h : ∀ ψ, (g.A.lvl l).eval ψ = v ψ) : Lev p R φ N g v (nw l) s := ⟨g, l, rfl, hl, h, hA, Up.refl _⟩

/-- `lv_mk` called at the end. -/
theorem lv_ret (hY : Hyp p X) (hS : Svc σ p) (hR : Clo R) (hφ : DropOk φ relName) {s : St σ} {g g0 : Gs} (u0 : Up g0 g) (hA : At p R φ N s g) {t x y : Nat} {L : Level} (hL : Lvl.LvDen g.A g.A.nl t x y L) {v : (Name → Nat) → Nat} (h : ∀ ψ, L.eval ψ = v ψ) {α : Type} {k : W → PM σ α} {Q : α → St σ → Prop}
    (hk : ∀ w s', Lev p R φ N g0 v w s' → wp (k w) Q X s') : wp ((Nm.l_lv_mk p.C (nw t) (nw x) (nw y)).call k PM.throw) Q X s := by
  refine wp_nx hR hA (hS.lv X s.dec g t x y L hY hA.dec.inv (hφ.same hA.dec.ffi) hL) ?_
  rintro _ s1 g1 h1 u1 ⟨j, rfl, j1, j2⟩
  exact hk _ _ ⟨g1, j, rfl, j1, by rw [j2]; exact h, h1, u0.trans u1⟩

theorem sc_lmax_wp (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hS : Svc σ p) (hR : Clo R) (hφ : DropOk φ relName) : ∀ (N : Nat) (s : St σ) (g : Gs) (a b : Nat), At p R φ N s g → a < g.A.nl → b < g.A.nl →
    wp (Nm.l_sc_lmax p.C (nw a) (nw b)) (Lev p R φ N g fun ψ => max ((g.A.lvl a).eval ψ) ((g.A.lvl b).eval ψ)) X s := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro s g a b hA ha hb
    have c2 := (hS.ok _ _ hA.inv).2.1
    have z := (hS.lr _ _ hA.inv).zero
    show wp (if nw a = nw b then _ else _) _ _ _
    simp only [Fd_sc_lmax hctx]
    refine wp_ite (fun c => wp_pure (Lev.old hA ha fun ψ => ?_)) fun _ => wp_ite (fun c => wp_pure (Lev.old hA hb fun ψ => ?_)) fun _ => wp_ite (fun c => wp_pure (Lev.old hA ha fun ψ => ?_)) fun _ => ?_
    · obtain rfl := (nw_iff (by omega) (by omega)).1 c; exact (Nat.max_self _).symm
    · obtain rfl := (nw_iff (b := 0) (by omega) (by decide)).1 c; rw [z]; exact (Nat.zero_max _).symm
    · obtain rfl := (nw_iff (b := 0) (by omega) (by decide)).1 c; rw [z]; exact (Nat.max_zero _).symm
    obtain ⟨ta, xa, ya, ta5, a1, a2, a3, a4⟩ := hS.lrow hA.inv ha
    obtain ⟨tb, xb, yb, tb5, b1, b2, b3, b4⟩ := hS.lrow hA.inv hb
    have row2 : ∀ {t x y l : Nat}, l < g.A.nl → t = 2 → ((t = 0 ∧ g.A.lvl l = .zero) ∨ Lvl.LvDen g.A l t x y (g.A.lvl l)) → x < l ∧ y < l ∧ g.A.lvl l = .max (g.A.lvl x) (g.A.lvl y) := fun _ ht h => by
      subst ht; rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> first | exact h | (exact absurd h (by decide))
    have row1 : ∀ {t x y l : Nat}, l < g.A.nl → t = 1 → ((t = 0 ∧ g.A.lvl l = .zero) ∨ Lvl.LvDen g.A l t x y (g.A.lvl l)) → x < l ∧ g.A.lvl l = .succ (g.A.lvl x) := fun _ ht h => by
      subst ht; rcases h with ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> first | exact h | (exact absurd h (by decide))
    refine wp_ev b1 (wp_retS (wp_seqS ?_))
    have last : wp (PM.ev (fun s => ld8 p.C s.mem (86973087744 + nw a <<< (4 : Nat) + 8)) fun v => PM.ev (fun s => ld8 p.C s.mem (86973087744 + nw b <<< (4 : Nat) + 8)) fun v_1 =>
        (if ((if v = 1 then 1 else 0) &&& if v_1 = 1 then 1 else 0 : W) = 0 then PM.pure (SR.norm [nw a, nw b]) else
          PM.ev (fun s => ld32 p.C s.mem (86973087744 + nw a <<< (4 : Nat))) fun y => PM.ev (fun s => ld32 p.C s.mem (86973087744 + nw b <<< (4 : Nat))) fun y_1 =>
            (Nm.l_sc_lmax p.C y y_1).call (fun w => PM.popS List.tail (((Nm.l_lv_mk p.C 1 w 0).call (fun w => PM.pure (SR.norm (w :: [nw a, nw b]))) PM.throw).seqS fun x => PM.pure (SR.retv (x.getD 0 0)))) PM.throw).seqS
          fun x => (Nm.l_lv_mk p.C 2 (x.getD 0 0) (x.getD 1 0)).call (fun w => PM.pure (SR.retv w)) PM.throw) (retQ (Lev p R φ N g fun ψ => max ((g.A.lvl a).eval ψ) ((g.A.lvl b).eval ψ))) X s := by
      refine wp_ev a1 (wp_ev b1 (wp_seqS (wp_ite (fun _ => wp_pure ?_) fun c => ?_)))
      · exact lv_ret hY hS hR hφ (Up.refl _) hA (t := 2) (.inr (.inl ⟨rfl, ha, hb, rfl⟩)) (fun _ => rfl) fun w s' h => wp_pure h
      · have c := Classical.not_not.1 (mt and1.2 c)
        obtain ⟨q1, q2⟩ := row1 ha ((nw_iff (b := 1) (by omega) (by decide)).1 c.1) a4
        obtain ⟨r1, r2⟩ := row1 hb ((nw_iff (b := 1) (by omega) (by decide)).1 c.2) b4
        refine wp_ev a2 (wp_ev b2 (wp_callN hA.clk (fun hc => ih _ hc s.dec g xa xb ⟨hA.inv, hA.r, hA.ffi, Nat.le_refl _⟩ (by omega) (by omega)) ?_))
        rintro _ s1 n1 ⟨g1, j, rfl, j1, j2, h1, u1⟩
        refine wp_popS (wp_seqS (lv_ret hY hS hR hφ u1 (v := fun ψ => max ((g.A.lvl a).eval ψ) ((g.A.lvl b).eval ψ)) ⟨h1.inv, h1.r, h1.ffi, n1⟩ (t := 1) (y := 0) (.inl ⟨rfl, rfl, j1, rfl⟩) (fun ψ => ?_) fun w s' h => wp_pure (wp_pure h)))
        show (g1.A.lvl j).eval ψ + 1 = _
        rw [j2, q2, r2]; exact (Nat.succ_max_succ _ _).symm
    have mid : wp (PM.ev (fun s => ld8 p.C s.mem (86973087744 + nw a <<< (4 : Nat) + 8)) fun v =>
        (if v = 2 then PM.ev (fun s => ld32 p.C s.mem (86973087744 + nw a <<< (4 : Nat))) fun y => PM.ev (fun s => ld32 p.C s.mem (86973087744 + nw a <<< (4 : Nat) + 4)) fun y_1 =>
            if ((if y = nw b then 1 else 0) ||| if y_1 = nw b then 1 else 0 : W) = 0 then PM.pure (SR.norm [nw a, nw b]) else PM.pure (SR.retv (nw a))
          else PM.pure (SR.norm [nw a, nw b])).seqS fun x =>
            PM.ev (fun s => ld8 p.C s.mem (86973087744 + x.getD 0 0 <<< (4 : Nat) + 8)) fun v => PM.ev (fun s => ld8 p.C s.mem (86973087744 + x.getD 1 0 <<< (4 : Nat) + 8)) fun v_1 =>
              (if ((if v = 1 then 1 else 0) &&& if v_1 = 1 then 1 else 0 : W) = 0 then PM.pure (SR.norm x) else
                PM.ev (fun s => ld32 p.C s.mem (86973087744 + x.getD 0 0 <<< (4 : Nat))) fun y => PM.ev (fun s => ld32 p.C s.mem (86973087744 + x.getD 1 0 <<< (4 : Nat))) fun y_1 =>
                  (Nm.l_sc_lmax p.C y y_1).call (fun w => PM.popS List.tail (((Nm.l_lv_mk p.C 1 w 0).call (fun w => PM.pure (SR.norm (w :: x))) PM.throw).seqS fun x => PM.pure (SR.retv (x.getD 0 0)))) PM.throw).seqS
                fun x => (Nm.l_lv_mk p.C 2 (x.getD 0 0) (x.getD 1 0)).call (fun w => PM.pure (SR.retv w)) PM.throw) (retQ (Lev p R φ N g fun ψ => max ((g.A.lvl a).eval ψ) ((g.A.lvl b).eval ψ))) X s := by
      refine wp_ev a1 (wp_seqS (wp_ite (fun c => wp_ev a2 (wp_ev a3 (wp_ite (fun _ => wp_pure last) fun c1 => wp_pure (Lev.old hA ha fun ψ => ?_)))) fun _ => wp_pure last))
      obtain ⟨q1, q2, q3⟩ := row2 ha ((nw_iff (b := 2) (by omega) (by decide)).1 c) a4
      have c1 : ¬ (nw xa ≠ nw b ∧ nw ya ≠ nw b) := mt or1.2 c1
      rw [Classical.not_and_iff_not_or_not] at c1
      rw [q3]; simp only [Level.eval]
      rcases c1 with c1 | c1 <;> (have c1 := (nw_iff (by omega) (by omega)).1 (Classical.not_not.1 c1); subst c1; omega)
    refine wp_ite (fun c => wp_ev b2 (wp_ev b3 (wp_ite (fun _ => wp_pure mid) fun c1 => wp_pure (Lev.old hA hb fun ψ => ?_)))) fun _ => wp_pure mid
    obtain ⟨q1, q2, q3⟩ := row2 hb ((nw_iff (b := 2) (by omega) (by decide)).1 c) b4
    have c1 : ¬ (nw xb ≠ nw a ∧ nw yb ≠ nw a) := mt or1.2 c1
    rw [Classical.not_and_iff_not_or_not] at c1
    rw [q3]; simp only [Level.eval]
    rcases c1 with c1 | c1 <;> (have c1 := (nw_iff (by omega) (by omega)).1 (Classical.not_not.1 c1); subst c1; omega)

theorem imx {u x : Nat} (h : x ≤ u) : u = if u = 0 then 0 else max x u := by split <;> omega

theorem sc_limax_wp (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hS : Svc σ p) (hR : Clo R) (hφ : DropOk φ relName) {s : St σ} {g : Gs} {a b : Nat} (hA : At p R φ N s g) (ha : a < g.A.nl) (hb : b < g.A.nl) :
    wp (Nm.l_sc_limax p.C (nw a) (nw b)) (Lev p R φ N g fun ψ => (Level.imax (g.A.lvl a) (g.A.lvl b)).eval ψ) X s := by
  have c2 := (hS.ok _ _ hA.inv).2.1
  have z := (hS.lr _ _ hA.inv).zero
  show wp (if (((if nw a = nw b then 1 else 0) ||| if nw b = 0 then 1 else 0) ||| if nw a = 0 then 1 else 0 : W) = 0 then _ else _) _ _ _
  simp only [Fd_sc_lmax hctx, Fd_never hctx]
  refine wp_ite (fun c => ?_) fun c => wp_pure (Lev.old hA hb fun ψ => ?_)
  rotate_left
  · have c : nw a = nw b ∨ nw b = 0 ∨ nw a = 0 := by
      have := mt or3.2 c
      by_cases h1 : nw a = nw b
      · exact .inl h1
      by_cases h2 : nw b = 0
      · exact .inr (.inl h2)
      exact .inr (.inr (Classical.not_not.1 fun h3 => this ⟨h1, h2, h3⟩))
    simp only [Level.eval]
    rcases c with c | c | c
    · obtain rfl := (nw_iff (by omega) (by omega)).1 c; split <;> omega
    · obtain rfl := (nw_iff (b := 0) (by omega) (by decide)).1 c; rw [z]; rfl
    · obtain rfl := (nw_iff (b := 0) (by omega) (by decide)).1 c; rw [z]; simp only [Level.eval]; split <;> omega
  have a0 : a ≠ 0 := fun h => (or3.1 c).2.2 (by rw [h]; rfl)
  obtain ⟨ta, xa, ya, ta5, a1, a2, a3, a4⟩ := hS.lrow hA.inv ha
  obtain ⟨tb, xb, yb, tb5, b1, b2, b3, b4⟩ := hS.lrow hA.inv hb
  have mx : (∀ ψ, (g.A.lvl b).eval ψ ≠ 0) → ∀ N' s', At p R φ N' s' g → wp (Nm.l_sc_lmax p.C (nw a) (nw b)) (Lev p R φ N' g fun ψ => (Level.imax (g.A.lvl a) (g.A.lvl b)).eval ψ) X s' := fun h N' s' h' =>
    (sc_lmax_wp hctx hY hS hR hφ N' s' g a b h' ha hb).imp (fun w s2 ⟨g', j, e1, e2, e3, e4⟩ => ⟨g', j, e1, e2, fun ψ => by rw [e3]; simp only [Level.eval]; rw [ite_eq_right (h ψ)], e4⟩) fun _ _ _ x => x
  refine wp_ev b1 (wp_ite (fun c1 => wp_retS (wp_callN hA.clk (fun _ => mx (fun ψ => ?_) N s.dec hA.dec) fun w s' _ h => wp_pure h)) fun c1 => ?_)
  · rcases b4 with ⟨rfl, -⟩ | ⟨-, -, -, h⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> first | exact absurd c1 (by decide) | (rw [h]; exact Nat.succ_ne_zero _)
  have last : wp (((Nm.l_lv_never_zero p.C (nw b)).call (fun w => if w = 0 then PM.pure (SR.norm [nw tb, nw a, nw b]) else
        PM.popS List.tail ((Nm.l_sc_lmax p.C (nw a) (nw b)).call (fun w => PM.pure (SR.retv w)) PM.throw)) PM.throw).seqS fun x =>
          (Nm.l_lv_mk p.C 3 (x.getD 1 0) (x.getD 2 0)).call (fun w => PM.pure (SR.retv w)) PM.throw) (retQ (Lev p R φ N g fun ψ => (Level.imax (g.A.lvl a) (g.A.lvl b)).eval ψ)) X s := by
    refine wp_seqS (wp_callN hA.clk (fun _ => hS.nz X s.dec g b hA.inv hb) ?_)
    rintro w s1 n1 ⟨m1, f1, hw⟩
    have hA1 : At p R φ N s1 g := ⟨by rw [m1]; exact hA.inv, by rw [m1]; exact hA.r, by rw [f1]; exact hA.ffi, n1⟩
    refine wp_ite (fun _ => wp_pure (lv_ret hY hS hR hφ (Up.refl _) hA1 (t := 3) (.inr (.inr (.inl ⟨rfl, ha, hb, rfl⟩))) (fun _ => rfl) fun w s' h => wp_pure h)) fun c => ?_
    have hn : (g.A.lvl b).isNeverZero = true := by
      cases h : (g.A.lvl b).isNeverZero with
      | true => rfl
      | false => exact absurd (hw.2 h) c
    exact wp_popS (wp_callN hA1.clk (fun _ => mx (fun ψ => Level.isNeverZero_sound ψ _ hn) N s1.dec hA1.dec) fun w s' _ h => wp_pure h)
  have mid : wp ((if ((if nw tb = 2 then 1 else 0) ||| if nw tb = 3 then 1 else 0 : W) = 0 then PM.pure (SR.norm [nw tb, nw a, nw b]) else
        PM.ev (fun s => ld32 p.C s.mem (86973087744 + nw b <<< (4 : Nat))) fun y => PM.ev (fun s => ld32 p.C s.mem (86973087744 + nw b <<< (4 : Nat) + 4)) fun y_1 =>
          if ((if y = nw a then 1 else 0) ||| if y_1 = nw a then 1 else 0 : W) = 0 then PM.pure (SR.norm [nw tb, nw a, nw b]) else PM.pure (SR.retv (nw b))).seqS fun x =>
      ((Nm.l_lv_never_zero p.C (x.getD 2 0)).call (fun w => if w = 0 then PM.pure (SR.norm x) else
        PM.popS List.tail ((Nm.l_sc_lmax p.C (x.getD 1 0) (x.getD 2 0)).call (fun w => PM.pure (SR.retv w)) PM.throw)) PM.throw).seqS fun x =>
          (Nm.l_lv_mk p.C 3 (x.getD 1 0) (x.getD 2 0)).call (fun w => PM.pure (SR.retv w)) PM.throw) (retQ (Lev p R φ N g fun ψ => (Level.imax (g.A.lvl a) (g.A.lvl b)).eval ψ)) X s := by
    refine wp_seqS (wp_ite (fun _ => wp_pure last) fun c3 => wp_ev b2 (wp_ev b3 (wp_ite (fun _ => wp_pure last) fun c4 => wp_pure (Lev.old hA hb fun ψ => ?_))))
    have c4 : nw xb = nw a ∨ nw yb = nw a := by have := mt or1.2 c4; rwa [Classical.not_and_iff_not_or_not, Classical.not_not, Classical.not_not] at this
    have c3 : nw tb = 2 ∨ nw tb = 3 := by have := mt or1.2 c3; rwa [Classical.not_and_iff_not_or_not, Classical.not_not, Classical.not_not] at this
    simp only [Level.eval]
    rcases b4 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, q1, q2, q3⟩ | ⟨-, q1, q2, q3⟩ | ⟨rfl, -⟩
    · exact absurd c3 (by decide)
    · exact absurd c3 (by decide)
    · rw [q3]; simp only [Level.eval]
      rcases c4 with c4 | c4 <;> (have c4 := (nw_iff (by omega) (by omega)).1 c4; subst c4)
      all_goals exact imx (by omega)
    · rw [q3]; simp only [Level.eval]
      rcases c4 with c4 | c4 <;> (have c4 := (nw_iff (by omega) (by omega)).1 c4; subst c4; (repeat' split) <;> omega)
    · exact absurd c3 (by decide)
  refine wp_ev a1 (wp_retS (wp_seqS (wp_ite (fun c2 => wp_ev a2 (wp_ite (fun c3 => wp_pure (Lev.old hA hb fun ψ => ?_)) fun _ => wp_pure mid)) fun _ => wp_pure mid)))
  have c2 := (nw_iff (b := 1) (by omega) (by decide)).1 c2
  rcases a4 with ⟨h, -⟩ | ⟨-, -, q1, q2⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> first | (exact absurd (h.symm.trans c2) (by decide)) | skip
  obtain rfl := (nw_iff (b := 0) (by omega) (by decide)).1 c3
  simp only [Level.eval]; rw [q2, z]; simp only [Level.eval]; split <;> omega
end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.sc_lz_wp
#print axioms ConPanqueque.Lift.Sh.sc_lmax_wp
#print axioms ConPanqueque.Lift.Sh.sc_limax_wp
