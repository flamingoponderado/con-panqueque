import ConPanqueque.Lift.Checker.ShG25

/-!
# the terms made on the way are dropped

**`sn_reset_wp`**, **`sk_reset_wp`**: the terms with a free variable go, or all terms that are not permanent.  The facts that are kept at the terms that stay are about terms that stay:
what a closed term reduces to, and its type, are closed; and the cells of permanent terms that name others are in the log.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

theorem no_leaf : ∀ {e : Expr}, e.fvarLeaves = [] → ¬ e.hasFvar = true := by
  intro e
  induction e <;> simp_all [Expr.fvarLeaves, Expr.hasFvar]

/-- The terms below `L`. -/
def cutD (D : Nat → Option Expr) (L : Nat) (n : Nat) : Option Expr := if n < L then D n else none

theorem cutD_lt {D : Nat → Option Expr} {L n : Nat} (h : n < L) : cutD D L n = D n := ite_eq_left h
theorem cutD_some {D : Nat → Option Expr} {L n : Nat} {e : Expr} (h : cutD D L n = some e) : n < L ∧ D n = some e := by
  by_cases c : n < L
  · exact ⟨c, by rwa [cutD_lt c] at h⟩
  · rw [cutD, ite_eq_right c] at h; exact nomatch h

theorem Rd.cut {D : Nat → Option Expr} {A : Atoms} {n t a b c L : Nat} {e : Expr} (hL : n ≤ L) (r : Rd D A n t a b c e) : Rd (cutD D L) A n t a b c e := by
  have g : ∀ {k : Nat} {x : Expr}, D k = some x → k < n → cutD D L k = some x := fun h1 h2 => by rw [cutD_lt (by omega)]; exact h1
  cases r with
  | bvar => exact .bvar
  | sort h => exact .sort h
  | const h1 h2 => exact .const h1 h2
  | app h1 h2 h3 h4 h5 h6 => exact .app (g h1 h4) (g h2 h5) (g h3 h6) h4 h5 h6
  | lam h1 h2 h3 h4 => exact .lam (g h1 h3) (g h2 h4) h3 h4
  | pi h1 h2 h3 h4 => exact .pi (g h1 h3) (g h2 h4) h3 h4
  | letE h1 h2 h3 h4 h5 h6 => exact .letE (g h1 h4) (g h2 h5) (g h3 h6) h4 h5 h6
  | nat => exact .nat
  | big => exact .big
  | str => exact .str
  | bytes => exact .bytes
  | proj h1 h2 h3 => exact .proj h1 (g h2 h3) h3
  | fvar h1 h2 => exact .fvar (g h1 h2) h2

/-- The words that the two resets write. -/
def RkA (k : Nat) : Prop := k = 68720001080 ∨ (68720001088 ≤ k ∧ k < 68720001104) ∨ k = 68720001144 ∨ (68720001152 ≤ k ∧ k < 68720001168) ∨ (68720001280 ≤ k ∧ k < 68720001600) ∨
  (240518168576 ≤ k ∧ k < 240518692864) ∨ (240803381248 ≤ k ∧ k < 240803397632) ∨ (243739394048 ≤ k ∧ k < 244276264960) ∨ (244813135872 ≤ k ∧ k < 245350006784) ∨ (227903799296 ≤ k ∧ k < 237567475712)

section
variable {p : Pm} {m m' : W → W} {g : Gs}

/-- **The terms from `L` on are dropped.** -/
theorem Inv.cut (hP : Fr p.P) (h : Inv p m g) {L sk' : Nat} (hD : ∀ n e, p.D0 n = some e → n < N1) (hop : g.op = []) (hL : (L = N1 ∧ sk' = N1 + 16 ∧ (m (nw 68720001136)).toNat = 0) ∨ (L = N3 ∧ sk' = g.sk))
    (o : ∀ k, k < 2 ^ 64 → ¬ RkA k → m' (nw k) = m (nw k)) (nk : m' (nw 68720001144) = nw sk') (nn : m' (nw 68720001080) = nw (N3 + 16)) (hk : Hsh m' 244813135872 N1 sk' 68720001152)
    (hn : Hsh m' 243739394048 N3 (N3 + 16) 68720001088) (gc : Gch m' (cutD g.D L)) (sl : Sld m' (cutD g.D L) g.A) (fa : Facts p.C p.env m' (cutD g.D L) g.A) :
    Inv p m' { g with D := cutD g.D L, sk := sk', sn := N3 + 16, wk := fun _ => none } := by
  have b1 := h.rows.hB; have b2 := h.rows.hk; have b3 := h.rows.hn
  have rr := h.rows.frame (m' := m') (Atoms.Ext.refl _) fun k h1 h2 => o k (by omega) (by unfold RkA; omega)
  have L1 : N1 ≤ L ∧ L ≤ N3 := by rcases hL with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have low : ∀ n e, g.D n = some e → n < L → (N0 < n ∧ n < p.B) ∨ (L = N3 ∧ N1 < n ∧ n < g.sk) := fun n e h1 h2 => by
    rcases h.rows.rng n e h1 with c | c | c
    · exact .inl c
    · rcases hL with ⟨e, -⟩ | ⟨e, -⟩
      · omega
      · exact .inr ⟨e, c⟩
    · omega
  have hL' : ∀ j, j = 68720001136 ∨ (246960619520 ≤ j ∧ j < 247497490432) → m' (nw j) = m (nw j) := fun j hj => o j (by omega) (by unfold RkA; omega)
  -- a fact about a term that stays is a term that stays
  have keep : ∀ {n : Nat} {e : Expr} {j : Expr → J} {r : Nat}, g.D n = some e → n < L → (L = N1 → r < N1) → Fct p.env g.D e j r → Fct p.env (cutD g.D L) e j r := by
    rintro n e j r h1 h2 h3 ⟨R, q1, q2, q3, q4⟩
    refine ⟨R, ?_, q2, q3, q4⟩
    rw [cutD_lt]
    · exact q1
    rcases hL with ⟨e1, -⟩ | ⟨e1, -⟩
    · rw [e1]; exact h3 e1
    · have f1 : ¬ e.hasFvar = true := fun c => by have := (h.rows.fv _ _ h1).2 c; omega
      have f2 : e.fvarLeaves = [] := Expr.fvarLeaves_eq_nil_of_not_hasFvar (by simpa using f1)
      have f3 : R.fvarLeaves = [] := by
        cases c : R.fvarLeaves with
        | nil => rfl
        | cons x l => have := q3 x (by rw [c]; exact List.mem_cons_self); rw [f2] at this; exact nomatch this
      have f4 : ¬ N3 < r := fun c => no_leaf f3 ((h.rows.fv _ _ q1).1 c)
      have := (h.lt_sn q1).2.2.2.2
      omega
  have nolog : L = N1 → ∀ k, ¬ Lg m k := fun e => by
    rcases hL with ⟨-, -, h0⟩ | ⟨e', -⟩
    · rintro k ⟨i, hi, -⟩; omega
    · omega
  refine ⟨hP _ _ _ h.old fun k hk hn' => o k hk fun c => hn' (by unfold RkA at c; unfold OwnK; omega), fun n e he => by show cutD _ _ _ = _; rw [cutD_lt (Nat.lt_of_lt_of_le (hD n e he) L1.1)]; exact h.perm n e he, ?_, nk, nn, ⟨fun n e he => ?_, fun n h1 h2 h16 h3' => ?_⟩, hk, hn,
    ⟨⟨by rw [o _ (by decide) (by unfold RkA; decide)]; exact h.walks.num.1, h.walks.num.2⟩, fun _ _ => rfl, fun i hi => ⟨by rw [o _ (by omega) (by unfold RkA; omega)]; exact (h.walks.slot i hi).1, fun φ hφ => nomatch hφ⟩⟩, fa,
    ⟨⟨by rw [o _ (by decide) (by unfold RkA; decide)]; exact h.opn.len.1, h.opn.len.2⟩, fun i n hi => ?_, fun n T hn' => ?_⟩, h.log.congr hL', gc, h.lch.congr fun k h1 h2 => o k (by omega) (by unfold RkA; omega),
    ⟨rfl, fun n e he hr => ⟨by
      have q := h.rows.Rng (cutD_some he).2; unfold Rng at q
      have c0 : col N0 = 249108105216 := rfl
      rw [rd_congr (m' := m') (m := m) (by unfold col; omega) (o _ (by unfold col; omega) (by unfold RkA col; omega))]; exact (h.rwm.at_ n e (cutD_some he).2 hr).1, fun φ hφ => nomatch hφ⟩⟩, sl⟩
  · refine ⟨fun n e he => ?_, fun n h1 h2 h16 => ?_, fun n h1 h2 h16 => ?_, fun n h1 h2 h16 => by dsimp only at h2; omega, b1, ?_, ⟨by show 4160749568 < 4160749584; decide, by show 4160749584 ≤ 4294967296; decide⟩, fun n e he => ?_, ⟨fun n e he => h.rows.al.1 n e (cutD_some he).2, h.rows.al.2.1, ?_, by show 4160749584 % 16 = 0; decide⟩, fun n e he => ?_⟩
    · obtain ⟨c1, c2⟩ := cutD_some he
      rcases low n e c2 c1 with c | ⟨c, c'⟩
      · exact .inl c
      · rcases hL with ⟨e1, -⟩ | ⟨e1, e2⟩
        · omega
        · rw [e2]; exact .inr (.inl c')
    · show cutD _ _ _ ≠ _ ∨ _
      rw [cutD_lt (by omega)]
      exact (rr.all1 n h1 h2 h16).imp id fun ⟨a, b, c, t, fl, rg, w, q⟩ => ⟨a, b, c, t, fl, rg, w, q.mono fun j hj e => (cutD_lt (Nat.lt_of_lt_of_le hj L1.1)).trans e⟩
    · show cutD _ _ _ ≠ _
      rcases hL with ⟨e1, e2, -⟩ | ⟨e1, e2⟩
      · dsimp only at h2; omega
      · dsimp only at h2; rw [e2] at h2; rw [cutD_lt (by omega)]; exact h.rows.all2 n h1 h2 h16
    · dsimp only
      rcases hL with ⟨e1, e2, -⟩ | ⟨e1, e2⟩
      · rw [e2]; exact ⟨by decide, by decide⟩
      · rw [e2]; exact b2
    · obtain ⟨c1, c2⟩ := cutD_some he
      obtain ⟨a, b, c, t, fl, rg, h1, h2, h3⟩ := rr.row n e c2
      exact ⟨a, b, c, t, fl, rg, h1, h2.cut (Nat.le_of_lt c1), h3⟩
    · dsimp only
      rcases hL with ⟨e1, e2, -⟩ | ⟨e1, e2⟩
      · rw [e2]
      · rw [e2]; exact h.rows.al.2.2.1
    · obtain ⟨c1, c2⟩ := cutD_some he
      exact h.rows.fv n e c2
  · obtain ⟨c1, c2⟩ := cutD_some he
    have hr := h.rows.Rng c2; unfold Rng at hr
    have cn : ∀ q, q = 0 ∨ q = 4 ∨ q = 8 ∨ q = 12 → rd m' (col n + q) = rd m (col n + q) := fun q hq => rd_congr (by unfold col; omega) (o _ (by unfold col; omega) (by unfold RkA col; omega))
    have cc := (h.cells.at_ n e c2).congr (m' := m') (fun k hk => hk.congr h.log hL') (cn 0 (.inl rfl)) (cn 4 (.inr (.inl rfl))) (cn 8 (.inr (.inr (.inl rfl)))) (cn 12 (.inr (.inr (.inr rfl))))
    have nl : L = N1 → ∀ k, ¬ Lg m' k := fun e => by
      rcases hL with ⟨-, -, h0⟩ | ⟨e', -⟩
      · rintro k ⟨i, hi, -⟩; rw [hL' _ (.inl rfl)] at hi; omega
      · omega
    refine ⟨fun q0 q => keep c2 c1 (fun e => ?_) (cc.ty1 q0 q), fun q0 q q' => keep c2 c1 (fun e => ?_) (cc.ty0 q0 q q'), fun q1 q2 q3 => keep c2 c1 (fun e => ?_) (cc.un q1 q2 q3), fun q1 q0 q2 => keep c2 c1 (fun e => ?_) (cc.co q1 q0 q2), fun q1 q0 q2 => keep c2 c1 (fun e => ?_) (cc.wh q1 q0 q2),
      cc.lty, cc.lun, cc.lco, cc.lwh⟩
    · exact Nat.lt_of_not_le fun c => nl e _ (cc.lty (by omega) q0 (.inl c))
    · exact Nat.lt_of_not_le fun c => nl e _ (cc.lty (by omega) q0 (.inr ⟨c, q'⟩))
    · exact Nat.lt_of_not_le fun c => nl e _ (cc.lun (by omega) q1 c)
    · exact Nat.lt_of_not_le fun c => nl e _ (cc.lco (by omega) q0 c)
    · exact Nat.lt_of_not_le fun c => nl e _ (cc.lwh (by omega) q0 c)
  · rw [o _ (by unfold col; omega) (by unfold RkA col; omega), o _ (by unfold col; omega) (by unfold RkA col; omega)]
    exact h.cells.zero n h1 h2 h16 (by have h3 : cutD g.D L n = none := h3'; rwa [cutD_lt (by omega)] at h3)
  · dsimp only at hi; rw [hop] at hi; exact nomatch hi
  · obtain ⟨c1, c2⟩ := cutD_some hn'
    have := (h.rows.fv _ _ c2).2 rfl
    omega
end

/-! ## `sn_reset` -/

/-- The words that `sn_reset` writes. -/
def RnA (k : Nat) : Prop := k = 68720001080 ∨ (68720001088 ≤ k ∧ k < 68720001104) ∨ (68720001344 ≤ k ∧ k < 68720001600) ∨ (243739394048 ≤ k ∧ k < 244276264960) ∨ (228977541120 ≤ k ∧ k < 237567475712)

/-- The four tables of facts about all terms are there, with what `f` says. -/
def Four (C : Ctx) (m : W → W) (P : (W → W) → Prop) : Prop := (∃ f, T64.Map64 C m tSCP.d tSCP.p tSCP.cap f ∧ P f) ∧ (∃ f, T64.Map64 C m tSCE.d tSCE.p tSCE.cap f ∧ P f) ∧ (∃ f, T64.Map64 C m tSCF.d tSCF.p tSCF.cap f ∧ P f) ∧ ∃ f, T64.Map64 C m tSCK.d tSCK.p tSCK.cap f ∧ P f

/-- **What `sn_reset` leaves.** -/
structure RsN (C : Ctx) (m m' : W → W) : Prop where
  nn : m' (nw 68720001080) = nw (N3 + 16)
  hn : Hsh m' 243739394048 N3 (N3 + 16) 68720001088
  tb : Four C m' fun f => ∀ k, f k = 0
  off : ∀ k, k < 2 ^ 64 → ¬ RnA k → m' (nw k) = m (nw k)

section
variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem Clr.hsh {κ : Kd} {bits nx : Nat} {m m' : W → W} (h : Clr κ bits m m') (b1 : 3 ≤ bits) (b2 : bits ≤ 27) : Hsh m' κ.T κ.lo nx κ.sh := ⟨bits, b1, b2, h.sh, fun j hj => .inl (h.zero j hj)⟩

/-- A table is emptied; the others stay. -/
theorem sn_reset_raw (hC : Dm C) {s : St σ} (hf : DropOk s.ffi relName) (hs : ∃ bits, 3 ≤ bits ∧ bits ≤ 27 ∧ s.mem (nw 68720001088) = nw (64 - bits)) (ht : Four C s.mem fun _ => True) :
    wp (Nm.l_sn_reset C) (fun _ s' => SameF s.ffi s'.ffi ∧ RsN C s.mem s'.mem) X s := by
  obtain ⟨-, l2, l3, l4, l5⟩ := lays hC
  obtain ⟨bits, b1, b2, b3⟩ := hs
  show wp (Nm.s_sn_reset C).1 _ _ _
  dsimp only [Nm.s_sn_reset]
  refine wp_upd (st64_nw hC (k := 68720001080) _ (by decide) (by decide) (by decide)) ?_
  generalize hm1 : upd1 s.mem (nw 68720001080) (4160749568 + 16) = m1
  have e1 : ∀ k, k < 2 ^ 64 → k ≠ 68720001080 → m1 (nw k) = s.mem (nw k) := fun k h1 h2 => by rw [← hm1]; exact upd1_ne _ _ (nw_ne h1 (by decide) h2)
  have e0 : m1 (nw 68720001080) = nw (N3 + 16) := by rw [← hm1]; exact upd1_self _ _ _
  refine wp_ev (ld64_nw hC (k := 68720001088) (by decide) (by decide) (by decide)) ?_
  show wp (((Nm.l_sn_clear C (64 - m1 (nw 68720001088))).call _ _).seqS _).retS _ _ _
  rw [e1 _ (by decide) (by decide), b3, show (64 - nw (64 - bits) : W) = nw bits by rw [show (64 : W) = nw 64 from rfl, nw_sub (by omega) (by omega)]; congr 1; omega, sn_clear_eq]
  refine wp_retS (wp_seqS (wp_call ((clr_wp hC (κ := kN) (.inr rfl) b1 b2).imp ?_ fun _ _ _ x => wp_throw x)))
  rintro _ s2 ⟨f2, c2⟩
  refine wp_pure ?_
  have o2 : ∀ k, k < 2 ^ 64 → ¬ ((68720001088 ≤ k ∧ k < 68720001104) ∨ (243739394048 ≤ k ∧ k < 244276264960)) → s2.mem (nw k) = m1 (nw k) := fun k h1 h2 => c2.off k h1 (fun c => h2 (.inr (by simp only [kN] at c; omega))) (fun c => h2 (.inl (by simp only [kN] at c; omega))) fun c => h2 (.inl (by simp only [kN] at c; omega))
  have o2' : ∀ a : W, (68720001344 ≤ a.toNat ∧ a.toNat < 68720001600) ∨ (228977541120 ≤ a.toNat ∧ a.toNat < 237567475712) → s2.mem a = s.mem a := fun a ha => by
    rw [← nw_self a, o2 _ a.isLt (by omega)]; exact e1 _ a.isLt (by omega)
  obtain ⟨⟨f1, t1, -⟩, ⟨f2', t2, -⟩, ⟨f3, t3, -⟩, ⟨f4, t4, -⟩⟩ := ht
  have t1 := T64.Map64.frame l2 t1 (m' := s2.mem) fun a ha => o2' a (by have := own_tb (d := 68720001344) (p := 228977541120) (cap := 26) (by decide) (by decide) ha; omega)
  have t2 := T64.Map64.frame l3 t2 (m' := s2.mem) fun a ha => o2' a (by have := own_tb (d := 68720001408) (p := 231125024768) (cap := 26) (by decide) (by decide) ha; omega)
  have t3 := T64.Map64.frame l4 t3 (m' := s2.mem) fun a ha => o2' a (by have := own_tb (d := 68720001472) (p := 233272508416) (cap := 26) (by decide) (by decide) ha; omega)
  have t4 := T64.Map64.frame l5 t4 (m' := s2.mem) fun a ha => o2' a (by have := own_tb (d := 68720001536) (p := 235419992064) (cap := 26) (by decide) (by decide) ha; omega)
  have hf2 : DropOk s2.ffi relName := by rw [f2]; exact hf
  have B1 : (68720001344 : Nat) + 64 < 2 ^ 64 ∧ 228977541120 + 32 * 2 ^ 26 < 2 ^ 64 := by decide
  have B2 : (68720001408 : Nat) + 64 < 2 ^ 64 ∧ 231125024768 + 32 * 2 ^ 26 < 2 ^ 64 := by decide
  have B3 : (68720001472 : Nat) + 64 < 2 ^ 64 ∧ 233272508416 + 32 * 2 ^ 26 < 2 ^ 64 := by decide
  have B4 : (68720001536 : Nat) + 64 < 2 ^ 64 ∧ 235419992064 + 32 * 2 ^ 26 < 2 ^ 64 := by decide
  have sf0 : SameF s.ffi s2.ffi := by rw [f2]; exact .refl _
  clear f2
  refine wp_seqS (wp_call ((T64.tab_clear_wp (s := s2.dec) l2 t1 hf2).imp ?_ fun _ _ _ x => wp_throw x))
  rintro _ s3 ⟨g1, g2, g3⟩
  refine wp_pure ?_
  have t2 := tb_old (d := 68720001408) (q := 231125024768) (d' := 68720001344) (q' := 228977541120) l3 t2 g3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have t3 := tb_old (d := 68720001472) (q := 233272508416) (d' := 68720001344) (q' := 228977541120) l4 t3 g3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have t4 := tb_old (d := 68720001536) (q := 235419992064) (d' := 68720001344) (q' := 228977541120) l5 t4 g3 (by decide) (by decide) (by decide) (by decide) (by decide)
  refine wp_seqS (wp_call ((T64.tab_clear_wp (s := s3.dec) l3 t2 (hf2.same g1)).imp ?_ fun _ _ _ x => wp_throw x))
  rintro _ s4 ⟨i1, i2, i3⟩
  refine wp_pure ?_
  have g2 := tb_old (d := 68720001344) (q := 228977541120) (d' := 68720001408) (q' := 231125024768) l2 g2 i3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have t3 := tb_old (d := 68720001472) (q := 233272508416) (d' := 68720001408) (q' := 231125024768) l4 t3 i3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have t4 := tb_old (d := 68720001536) (q := 235419992064) (d' := 68720001408) (q' := 231125024768) l5 t4 i3 (by decide) (by decide) (by decide) (by decide) (by decide)
  refine wp_seqS (wp_call ((T64.tab_clear_wp (s := s4.dec) l4 t3 ((hf2.same g1).same i1)).imp ?_ fun _ _ _ x => wp_throw x))
  rintro _ s5 ⟨j1, j2, j3⟩
  refine wp_pure ?_
  have g2 := tb_old (d := 68720001344) (q := 228977541120) (d' := 68720001472) (q' := 233272508416) l2 g2 j3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have i2 := tb_old (d := 68720001408) (q := 231125024768) (d' := 68720001472) (q' := 233272508416) l3 i2 j3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have t4 := tb_old (d := 68720001536) (q := 235419992064) (d' := 68720001472) (q' := 233272508416) l5 t4 j3 (by decide) (by decide) (by decide) (by decide) (by decide)
  refine wp_seqS (wp_call ((T64.tab_clear_wp (s := s5.dec) l5 t4 (((hf2.same g1).same i1).same j1)).imp ?_ fun _ _ _ x => wp_throw x))
  rintro _ s6 ⟨k1, k2, k3⟩
  refine wp_pure (wp_pure ?_)
  have g2 := tb_old (d := 68720001344) (q := 228977541120) (d' := 68720001536) (q' := 235419992064) l2 g2 k3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have i2 := tb_old (d := 68720001408) (q := 231125024768) (d' := 68720001536) (q' := 235419992064) l3 i2 k3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have j2 := tb_old (d := 68720001472) (q := 233272508416) (d' := 68720001536) (q' := 235419992064) l4 j2 k3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have out : ∀ k, k < 2 ^ 64 → ¬ ((68720001344 ≤ k ∧ k < 68720001600) ∨ (228977541120 ≤ k ∧ k < 237567475712)) → s6.mem (nw k) = s2.mem (nw k) := fun k h1 h2 => by
    refine (k3 _ fun c => ?_).trans ((j3 _ fun c => ?_).trans ((i3 _ fun c => ?_).trans (g3 _ fun c => ?_)))
    · have := own_tb (d := 68720001536) (p := 235419992064) (cap := 26) (by decide) (by decide) c; rw [nw64 h1] at this; omega
    · have := own_tb (d := 68720001472) (p := 233272508416) (cap := 26) (by decide) (by decide) c; rw [nw64 h1] at this; omega
    · have := own_tb (d := 68720001408) (p := 231125024768) (cap := 26) (by decide) (by decide) c; rw [nw64 h1] at this; omega
    · have := own_tb (d := 68720001344) (p := 228977541120) (cap := 26) (by decide) (by decide) c; rw [nw64 h1] at this; omega
  refine ⟨sf0.trans (g1.trans (i1.trans (j1.trans k1))), ⟨?_, ?_, ⟨⟨_, g2, fun _ => rfl⟩, ⟨_, i2, fun _ => rfl⟩, ⟨_, j2, fun _ => rfl⟩, ⟨_, k2, fun _ => rfl⟩⟩, fun k h1 h2 => ?_⟩⟩
  · rw [out _ (by decide) (by decide), o2 _ (by decide) (by decide)]; exact e0
  · exact (c2.hsh (nx := N3 + 16) b1 b2).congr (Nat.le_refl _) (by decide) (out _ (by decide) (by decide)) fun k h1 h2 => out k (by simp only [kN] at h1 h2; omega) (by simp only [kN] at h1 h2; omega)
  · unfold RnA at h2
    rw [out k h1 (by omega), o2 k h1 (by omega)]; exact e1 k h1 (by omega)
end

section
variable {σ : Type} {p : Pm} {X : MlS → W → St σ → Prop}

theorem Facts.four {C : Ctx} {env : Env} {m : W → W} {D : Nat → Option Expr} {A : Atoms} (h : Facts C env m D A) : Four C m fun _ => True :=
  ⟨h.scp.imp fun _ q => ⟨q.1, trivial⟩, h.sce.imp fun _ q => ⟨q, trivial⟩, h.scf.imp fun _ q => ⟨q.1, trivial⟩, h.sck.imp fun _ q => ⟨q.1, trivial⟩⟩

/-- Empty tables say nothing. -/
theorem Four.facts {C : Ctx} {env : Env} {m : W → W} {D : Nat → Option Expr} {A : Atoms} (h : Four C m fun f => ∀ k, f k = 0)
    (h0 : ∃ f, T64.Map64 C m tSCL.d tSCL.p tSCL.cap f ∧ ∀ i e, i < 2 ^ 32 → e < 2 ^ 32 → f (nw (e + 2 ^ 32 * i)) ≠ 0 → i < A.nin ∧ ∃ E r, e < N1 ∧ D e = some E ∧ f (nw (e + 2 ^ 32 * i)) = nw r ∧ r < N3 ∧ D r = some (instE A i E)) : Facts C env m D A := by
  obtain ⟨⟨f1, a1, z1⟩, ⟨f2, a2, z2⟩, ⟨f3, a3, z3⟩, ⟨f4, a4, z4⟩⟩ := h
  exact ⟨h0, ⟨f1, a1, fun _ _ _ _ q => absurd (z1 _) q⟩, ⟨f2, a2⟩, ⟨f3, a3, fun _ _ _ _ _ _ q => absurd (z3 _) q⟩, ⟨f4, a4, fun _ _ _ _ _ q => absurd (z4 _) q, fun _ _ _ _ q => absurd (z4 _) q⟩⟩

/-- **`sn_reset`**: the terms with a free variable are dropped. -/
theorem sn_reset_wp (hY : Hyp p X) {s : St σ} {g : Gs} (h : Inv p s.mem g) (hf : DropOk s.ffi relName) (hD : ∀ n e, p.D0 n = some e → n < N1) (hop : g.op = []) :
    wp (Nm.l_sn_reset p.C) (fun _ s' => SameF s.ffi s'.ffi ∧ s'.mem (nw 68719477760) = s.mem (nw 68719477760) ∧ ∃ g', Inv p s'.mem g' ∧ g'.op = [] ∧ g'.A = g.A) X s := by
  have hC := hY.dm
  obtain ⟨bits, b1, b2, b3, -⟩ := h.hn.ex
  refine (sn_reset_raw hC hf ⟨bits, b1, b2, b3⟩ h.facts.four).imp ?_ fun _ _ _ x => x
  rintro _ s' ⟨sf, r⟩
  have b := h.rows.hk
  have o : ∀ k, k < 2 ^ 64 → ¬ RkA k → s'.mem (nw k) = s.mem (nw k) := fun k h1 h2 => r.off k h1 fun c => h2 (by unfold RnA at c; unfold RkA; omega)
  refine ⟨sf, r.off _ (by decide) (by unfold RnA; decide), _, h.cut (L := N3) hY.fr hD hop (.inr ⟨rfl, rfl⟩) o (by rw [r.off _ (by decide) (by unfold RnA; decide)]; exact h.nk) r.nn
    (h.hk.congr (Nat.le_refl _) (by decide) (r.off _ (by decide) (by unfold RnA; decide)) fun k h1 h2 => r.off k (by omega) (by unfold RnA; omega)) r.hn ⟨fun i hi => ?_⟩ ⟨fun i hi e j he hj h0 hw => ?_⟩ (r.tb.facts ?_), hop, rfl⟩
  · rw [rd_congr (m' := s'.mem) (m := s.mem) (k := 240518168576 + 4 * i) (by omega) (r.off _ (by omega) (by unfold RnA; omega))]
    exact (h.gch.at_ i hi).imp id fun ⟨e, h1, h2⟩ => ⟨e, by rw [cutD_lt h2]; exact h1, h2⟩
  · have q := fun k (h1 : 240803381248 ≤ k) (h2 : k < 240803397632) => r.off k (by omega) (by unfold RnA; omega)
    rw [q _ (by omega) (by omega)] at hw
    obtain ⟨c1, E, r', c2, c3, c4, c5, c6⟩ := h.sld.at_ i hi e j he hj h0 hw
    exact ⟨c1, E, r', c2, by rw [cutD_lt (by omega)]; exact c3, by rw [q _ (by omega) (by omega)]; exact c4, c5, by rw [cutD_lt c5]; exact c6⟩
  · obtain ⟨f, h1, h2⟩ := h.facts.scl
    refine ⟨f, T64.Map64.frame (lays hC).1 h1 fun a ha => ?_, fun i e q1 q2 q3 => ?_⟩
    · have := own_tb (d := 68720001280) (p := 227903799296) (cap := 25) (by decide) (by decide) ha
      rw [← nw_self a]; exact r.off _ a.isLt (by unfold RnA; omega)
    · obtain ⟨c1, E, r', c2, c3, c4, c5, c6⟩ := h2 i e q1 q2 q3
      exact ⟨c1, E, r', c2, by rw [cutD_lt (by omega)]; exact c3, c4, c5, by rw [cutD_lt c5]; exact c6⟩
end

/-! ## `sk_reset` -/

section
variable {p : Pm} {m m' : W → W} {g : Gs}

theorem w32_zero {k j : Nat} (k4 : k % 4 = 0) (hk : k < 2 ^ 64) (hj : j < 2 ^ 64) (h : m (nw j) = 0) : w32 m k 0 (nw j) = 0 := by
  by_cases c : j = k - k % 8
  · unfold w32
    rw [← c, upd1_self]
    by_cases c2 : k % 8 = 0
    · rw [ite_eq_left c2, show k = j by omega, h]; decide
    · rw [ite_eq_right c2]
      rw [show k - 4 = j by omega, h]; decide
  · rw [w32_ne _ hk hj c]; exact h

/-- **A cell of a permanent number is emptied.** -/
theorem Inv.zero (hP : Fr p.P) (hC : Dm p.C) (h : Inv p m g) {k : Nat} (k4 : k % 4 = 0) (k1 : col N0 ≤ k) (k2 : k < col N1) (hwk : ∀ x, g.wk x = none) : Inv p (w32 m k 0) g := by
  have c0 : col N0 = 249108105216 := rfl
  have c1 : col N1 = 250987153408 := rfl
  obtain ⟨n, o, rfl, ho, n16⟩ : ∃ n o, k = col n + o ∧ (o = 0 ∨ o = 4 ∨ o = 8 ∨ o = 12) ∧ n % 16 = 0 := ⟨k - k % 16 - 246960621568, k % 16, by unfold col; omega, by omega, by omega⟩
  cases hn : g.D n with
  | some e =>
    exact (h.putG hP hC hn (o := o) (w := 0) ⟨ho, by decide, fun _ c => absurd c (by decide), fun _ c => absurd rfl c, fun _ _ _ c => absurd rfl c, fun _ _ c => absurd rfl c⟩ (fun _ c _ => by rcases c with c | ⟨-, c, -⟩ <;> exact absurd c (by decide)) (fun _ _ _ c => absurd rfl c) (.inr (.inr ⟨hwk, rfl⟩))).1
  | none =>
    have hb : N0 ≤ n ∧ n < N1 := by unfold col at k1 k2 c0 c1; omega
    have off : ∀ j, j < 2 ^ 64 → ¬ (col n ≤ j ∧ j < col n + 16) → w32 m (col n + o) 0 (nw j) = m (nw j) := fun j h1 h2 => w32_ne _ (by omega) h1 (by unfold col at *; omega)
    have z : ∀ j, j < 2 ^ 64 → m (nw j) = 0 → w32 m (col n + o) 0 (nw j) = 0 := fun j h1 h2 => w32_zero k4 (by omega) h1 h2
    generalize w32 m (col n + o) 0 = m' at *
    have cb : col N0 ≤ col n ∧ col n + 16 ≤ col N1 := by unfold col; omega
    have hL : ∀ j, j = 68720001136 ∨ (246960619520 ≤ j ∧ j < 247497490432) → m' (nw j) = m (nw j) := fun j hj => off j (by omega) (by omega)
    have oc : ∀ i x q, g.D i = some x → q = 0 ∨ q = 4 ∨ q = 8 ∨ q = 12 → rd m' (col i + q) = rd m (col i + q) := fun i x q hi hq => by
      have := h.rows.Rng hi; unfold Rng at this
      have hne : i ≠ n := fun c => by rw [c, hn] at hi; exact nomatch hi
      exact rd_congr (by unfold col; omega) (off _ (by unfold col; omega) (by unfold col; omega))
    refine ⟨hP _ _ _ h.old fun k hk hn' => off k hk fun c => hn' (by unfold OwnK; omega), h.perm, h.rows.frame (Atoms.Ext.refl _) fun k h1 h2 => off k (by omega) (by omega),
      by rw [off _ (by decide) (by omega)]; exact h.nk, by rw [off _ (by decide) (by omega)]; exact h.nn,
      ⟨fun i x hi => (h.cells.at_ i x hi).congr (fun k hk => hk.congr h.log hL) (oc i x 0 hi (.inl rfl)) (oc i x 4 hi (by omega)) (oc i x 8 hi (by omega)) (oc i x 12 hi (by omega)), fun i h1 h2 h16 h3 =>
        ⟨z _ (by unfold col; omega) (h.cells.zero i h1 h2 h16 h3).1, z _ (by unfold col; omega) (h.cells.zero i h1 h2 h16 h3).2⟩⟩,
      h.hk.congr (Nat.le_refl _) (by decide) (off _ (by decide) (by omega)) fun j h1 h2 => off j (by omega) (by omega),
      h.hn.congr (Nat.le_refl _) (by decide) (off _ (by decide) (by omega)) fun j h1 h2 => off j (by omega) (by omega),
      h.walks.congr (off _ (by decide) (by omega)) fun j h1 h2 => off j (by omega) (by omega),
      h.facts.congr hC fun k hk => by unfold TbW at hk; exact off k (by omega) (by omega),
      ⟨by rw [off _ (by decide) (by omega)]; exact h.opn.len, fun i k hi => ?_, fun k T hk => ?_⟩,
      h.log.congr hL, h.gch.congr fun k h1 h2 => off k (by omega) (by omega), h.lch.congr fun k h1 h2 => off k (by omega) (by omega),
      ⟨h.rwm.z, fun i x hi hr => ?_⟩, h.sld.congr fun k h1 h2 => off k (by omega) (by omega)⟩
    · have hi' : i < g.op.length := (List.getElem?_eq_some_iff.mp hi).1
      have := h.opn.len.2
      rw [rd_congr (m' := m') (m := m) (by omega) (off _ (by omega) (by omega))]; exact h.opn.at_ i k hi
    · rw [oc k _ 4 hk (by omega)]; exact h.opn.say k T hk
    · have e0 := oc i x 0 hi (.inl rfl)
      rw [Nat.add_zero] at e0
      rw [e0, oc i x 8 hi (by omega), oc i x 12 hi (by omega)]; exact h.rwm.at_ i x hi hr

/-- **The log is emptied**, when the cells in it are. -/
theorem Inv.log0 (hP : Fr p.P) (hC : Dm p.C) (h : Inv p m g) (hz : ∀ k, k < 2 ^ 64 → k % 4 = 0 → Lg m k → rd m k = 0) : Inv p (upd1 m (nw 68720001136) 0) g := by
  have off : ∀ j, j < 2 ^ 64 → j ≠ 68720001136 → upd1 m (nw 68720001136) 0 (nw j) = m (nw j) := fun j h1 h2 => upd1_ne _ _ (nw_ne h1 (by decide) h2)
  have slf : upd1 m (nw 68720001136) 0 (nw 68720001136) = 0 := upd1_self _ _ _
  generalize upd1 m (nw 68720001136) 0 = m' at *
  have c0 : col N0 = 249108105216 := rfl
  have cE : col NE = 251255588864 := rfl
  have oc : ∀ i x q, g.D i = some x → q = 0 ∨ q = 4 ∨ q = 8 ∨ q = 12 → rd m' (col i + q) = rd m (col i + q) := fun i x q hi hq => by
    have := h.rows.Rng hi; unfold Rng at this
    exact rd_congr (by unfold col; omega) (off _ (by unfold col; omega) (by unfold col; omega))
  refine ⟨hP _ _ _ h.old fun k hk hn' => off k hk fun c => hn' (by unfold OwnK; omega), h.perm, h.rows.frame (Atoms.Ext.refl _) fun k h1 h2 => off k (by omega) (by omega),
    by rw [off _ (by decide) (by decide)]; exact h.nk, by rw [off _ (by decide) (by decide)]; exact h.nn, ⟨fun i x hi => ?_, fun i h1 h2 h16 h3 => ?_⟩,
    h.hk.congr (Nat.le_refl _) (by decide) (off _ (by decide) (by decide)) fun j h1 h2 => off j (by omega) (by omega),
    h.hn.congr (Nat.le_refl _) (by decide) (off _ (by decide) (by decide)) fun j h1 h2 => off j (by omega) (by omega),
    h.walks.congr (off _ (by decide) (by decide)) fun j h1 h2 => off j (by omega) (by omega),
    h.facts.congr hC fun k hk => by unfold TbW at hk; exact off k (by omega) (by omega),
    ⟨by rw [off _ (by decide) (by decide)]; exact h.opn.len, fun i k hi => ?_, fun k T hk => ?_⟩,
    ⟨by rw [slf]; decide, fun i hi => by rw [slf] at hi; exact absurd hi (Nat.not_lt_zero _)⟩, h.gch.congr fun k h1 h2 => off k (by omega) (by omega), h.lch.congr fun k h1 h2 => off k (by omega) (by omega),
    ⟨h.rwm.z, fun i x hi hr => ?_⟩, h.sld.congr fun k h1 h2 => off k (by omega) (by omega)⟩
  · have q := h.cells.at_ i x hi
    have hr := h.rows.Rng hi; unfold Rng at hr
    have e0 := oc i x 0 hi (.inl rfl); have e4 := oc i x 4 hi (by omega); have e8 := oc i x 8 hi (by omega); have e12 := oc i x 12 hi (by omega)
    rw [Nat.add_zero] at e0
    have hz' : ∀ q, q = 0 ∨ q = 4 ∨ q = 8 ∨ q = 12 → Lg m (col i + q) → rd m (col i + q) = 0 := fun q hq => hz _ (by unfold col; omega) (by unfold col; omega)
    refine ⟨by rw [e0]; exact q.ty1, by rw [e0]; exact q.ty0, by rw [e4]; exact q.un, by rw [e8]; exact q.co, by rw [e12]; exact q.wh, ?_, ?_, ?_, ?_⟩
    · rw [e0]; intro h1 h0 h2; have := hz' 0 (.inl rfl) (q.lty h1 h0 h2); rw [Nat.add_zero] at this; omega
    · rw [e4]; intro h1 h2 h3; have := hz' 4 (by omega) (q.lun h1 h2 h3); omega
    · rw [e8]; intro h1 h0 h2; have := hz' 8 (by omega) (q.lco h1 h0 h2); omega
    · rw [e12]; intro h1 h0 h2; have := hz' 12 (by omega) (q.lwh h1 h0 h2); omega
  · rw [off _ (by unfold col; omega) (by unfold col; omega), off _ (by unfold col; omega) (by unfold col; omega)]
    exact h.cells.zero i h1 h2 h16 h3
  · have hi' : i < g.op.length := (List.getElem?_eq_some_iff.mp hi).1
    have := h.opn.len.2
    rw [rd_congr (m' := m') (m := m) (by omega) (off _ (by omega) (by omega))]; exact h.opn.at_ i k hi
  · rw [oc k _ 4 hk (by omega)]; exact h.opn.say k T hk
  · have e0 := oc i x 0 hi (.inl rfl)
    rw [Nat.add_zero] at e0
    rw [e0, oc i x 8 hi (by omega), oc i x 12 hi (by omega)]; exact h.rwm.at_ i x hi hr

/-- The walks' numbers may lose their meaning. -/
theorem Inv.forget (h : Inv p m g) : Inv p m { g with wk := fun _ => none } :=
  { h with
    walks := ⟨h.walks.num, fun _ _ => rfl, fun i hi => ⟨(h.walks.slot i hi).1, fun _ q => nomatch q⟩⟩
    rwm := ⟨rfl, fun n e he hr => ⟨(h.rwm.at_ n e he hr).1, fun _ q => nomatch q⟩⟩ }
end

/-- **What the second part of `sk_reset` leaves.** -/
structure RsK (C : Ctx) (m m' : W → W) : Prop where
  nk : m' (nw 68720001144) = nw (N1 + 16)
  nn : m' (nw 68720001080) = nw (N3 + 16)
  hk : Hsh m' 244813135872 N1 (N1 + 16) 68720001152
  hn : Hsh m' 243739394048 N3 (N3 + 16) 68720001088
  gc : ∀ i, i < 16384 → rd m' (240518168576 + 4 * i) = 0
  sl : ∀ i, i < 1024 → m' (nw (240803381248 + 16 * i)) = 0
  scl : ∃ f, T64.Map64 C m' tSCL.d tSCL.p tSCL.cap f ∧ ∀ k, f k = 0
  tb : Four C m' fun f => ∀ k, f k = 0
  off : ∀ k, k < 2 ^ 64 → ¬ RkA k → m' (nw k) = m (nw k)

/-- The second part, from `st G_SKN` on. -/
noncomputable def skR2 {σ : Type} (C : Ctx) (x : List W) : PM σ SR :=
  PM.upd (fun x => st64 C x 68720001144 (4026531840 + 16))
    ((PM.popS (fun vs => vs.tail.tail)
          (PM.while (fun x1 x2 => some (if x1.getD 1 0 < x1.getD 0 0 then 1 else 0))
            (fun x =>
              PM.upd (fun x_1 => st64 C x_1 (x.getD 1 0) 0)
                (PM.upd (fun x_1 => st64 C x_1 (x.getD 1 0 + 8) 0)
                  (PM.upd (fun x_1 => st64 C x_1 (x.getD 1 0 + 16) 0)
                    (PM.upd (fun x_1 => st64 C x_1 (x.getD 1 0 + 24) 0)
                      (PM.pure (SR.norm (x.set 1 (x.getD 1 0 + 32))))))))
            ((240518168576 + (4 : W) <<< (14 : Nat)) :: 240518168576 :: x))).seqS
      fun x =>
      PM.ev (fun s => ld64 C s.mem 68720001152) fun v =>
        ((Nm.l_sk_clear C (64 - v)).call (fun x_1 => PM.pure (SR.norm x)) PM.throw).seqS fun x =>
          ((Nm.l_tab_clear C 68720001280 12 4).call (fun x_1 => PM.pure (SR.norm x)) PM.throw).seqS fun x =>
            (PM.popS (fun vs => vs.tail.tail)
              (PM.while (fun x1 x2 => some (if x1.getD 1 0 < x1.getD 0 0 then 1 else 0))
                (fun x => PM.upd (fun x_1 => st64 C x_1 (x.getD 1 0) 0) (PM.pure (SR.norm (x.set 1 (x.getD 1 0 + 16)))))
                ((240803381248 + (16 : W) <<< (10 : Nat)) :: 240803381248 :: x))).seqS fun x =>
              ((Nm.l_sn_reset C).call (fun x_1 => PM.pure (SR.norm x)) PM.throw).seqS fun x =>
                PM.pure (SR.retv 0))

/-- The first part: the cells in the log are emptied. -/
noncomputable def skR1 {σ : Type} (C : Ctx) (v : W) : PM σ SR :=
  PM.popS (fun vs => vs.tail.tail)
    ((PM.while (fun x1 x2 => some (if x1.getD 1 0 < x1.getD 0 0 then 1 else 0))
          (fun x =>
            PM.ev (fun x_1 => ld64 C x_1.mem (x.getD 1 0)) fun v =>
              PM.upd (fun x => st32 C x v 0) (PM.pure (SR.norm (x.set 1 (x.getD 1 0 + 8)))))
          [246960619520 + v <<< (3 : Nat), 246960619520]).seqS
      fun x => PM.upd (fun x => st64 C x 68720001136 0) (PM.pure (SR.norm x)))

theorem sk_reset_eq {σ : Type} (C : Ctx) : Nm.l_sk_reset (σ := σ) C = PM.ev (fun s => ld64 C s.mem 68720001136) fun v => ((skR1 C v).seqS fun x => skR2 C x).retS := rfl

section
variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem skR2_wp (hC : Dm C) {s : St σ} (hf : DropOk s.ffi relName) (hs : ∃ bits, 3 ≤ bits ∧ bits ≤ 27 ∧ s.mem (nw 68720001152) = nw (64 - bits)) (hn : ∃ bits, 3 ≤ bits ∧ bits ≤ 27 ∧ s.mem (nw 68720001088) = nw (64 - bits))
    (hl : ∃ f, T64.Map64 C s.mem tSCL.d tSCL.p tSCL.cap f) (ht : Four C s.mem fun _ => True) :
    wp (skR2 C []) (fun r s' => r = .retv 0 ∧ SameF s.ffi s'.ffi ∧ RsK C s.mem s'.mem) X s := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := lays hC
  obtain ⟨bits, b1, b2, b3⟩ := hs
  obtain ⟨bitn, c1, c2, c3⟩ := hn
  unfold skR2
  refine wp_upd (st64_nw hC (k := 68720001144) _ (by decide) (by decide) (by decide)) ?_
  generalize hm1 : upd1 s.mem (nw 68720001144) (4026531840 + 16) = m1
  have e1 : ∀ k, k < 2 ^ 64 → k ≠ 68720001144 → m1 (nw k) = s.mem (nw k) := fun k h1 h2 => by rw [← hm1]; exact upd1_ne _ _ (nw_ne h1 (by decide) h2)
  have e0 : m1 (nw 68720001144) = nw (N1 + 16) := by rw [← hm1]; exact upd1_self _ _ _
  refine wp_seqS (wp_popS ?_)
  refine wp_while (fun vs s' => ∃ i, i ≤ 2048 ∧ vs = [nw (240518168576 + 32 * 2048), nw (240518168576 + 32 * i)] ∧ s'.ffi = s.ffi ∧ (∀ k, k % 8 = 0 → 240518168576 ≤ k → k < 240518168576 + 32 * i → s'.mem (nw k) = 0) ∧
    ∀ k, k < 2 ^ 64 → ¬ (240518168576 ≤ k ∧ k < 240518692864) → s'.mem (nw k) = m1 (nw k)) ?_ ⟨0, Nat.zero_le _, rfl, rfl, fun k _ _ _ => by omega, fun _ _ _ => rfl⟩
  rintro _ s2 ⟨i, hi, rfl, f2, hz, ho⟩
  refine ⟨if nw (240518168576 + 32 * i) < nw (240518168576 + 32 * 2048) then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
  rotate_left
  · have q : nw (240518168576 + 32 * i) < nw (240518168576 + 32 * 2048) := Classical.byContradiction fun c => q (ite_eq_right c)
    rw [nw_lt (by omega) (by omega)] at q
    show wp (PM.upd (fun x_1 => st64 C x_1 (nw (240518168576 + 32 * i)) 0) (PM.upd (fun x_1 => st64 C x_1 (nw (240518168576 + 32 * i) + 8) 0) (PM.upd (fun x_1 => st64 C x_1 (nw (240518168576 + 32 * i) + 16) 0) (PM.upd (fun x_1 => st64 C x_1 (nw (240518168576 + 32 * i) + 24) 0)
      (PM.pure (SR.norm [nw (240518168576 + 32 * 2048), nw (240518168576 + 32 * i) + 32])))))) _ _ _
    rw [show (8 : W) = nw 8 from rfl, show (16 : W) = nw 16 from rfl, show (24 : W) = nw 24 from rfl, show (32 : W) = nw 32 from rfl, nw_add, nw_add, nw_add, nw_add]
    refine wp_upd (st64_nw hC _ (by omega) (by omega) (by omega)) (wp_upd (st64_nw hC _ (by omega) (by omega) (by omega)) (wp_upd (st64_nw hC _ (by omega) (by omega) (by omega)) (wp_upd (st64_nw hC _ (by omega) (by omega) (by omega)) (wp_pure
      ⟨i + 1, by omega, by rw [show 240518168576 + 32 * i + 32 = 240518168576 + 32 * (i + 1) by omega], f2, fun k k1 k2 k3 => ?_, fun k k1 k2 => ?_⟩))))
    · show upd1 (upd1 (upd1 (upd1 s2.mem _ _) _ _) _ _) _ _ _ = 0
      rw [upd_nw _ _ (by omega) (by omega), upd_nw _ _ (by omega) (by omega), upd_nw _ _ (by omega) (by omega), upd_nw _ _ (by omega) (by omega)]
      split
      · rfl
      split
      · rfl
      split
      · rfl
      split
      · rfl
      exact hz k k1 k2 (by omega)
    · show upd1 (upd1 (upd1 (upd1 s2.mem _ _) _ _) _ _) _ _ _ = _
      rw [upd_nw _ _ (by omega) (by omega), ite_eq_right (by omega), upd_nw _ _ (by omega) (by omega), ite_eq_right (by omega), upd_nw _ _ (by omega) (by omega), ite_eq_right (by omega), upd_nw _ _ (by omega) (by omega), ite_eq_right (by omega)]
      exact ho k k1 k2
  have q : ¬ nw (240518168576 + 32 * i) < nw (240518168576 + 32 * 2048) := fun c => absurd q (by rw [ite_eq_left c]; decide)
  rw [nw_lt (by omega) (by omega)] at q
  obtain rfl : i = 2048 := by omega
  have f2' : DropOk s2.ffi relName := by rw [f2]; exact hf
  have sf0 : SameF s.ffi s2.ffi := by rw [f2]; exact .refl _
  have o2 : ∀ k, k < 2 ^ 64 → k ≠ 68720001144 → ¬ (240518168576 ≤ k ∧ k < 240518692864) → s2.mem (nw k) = s.mem (nw k) := fun k h1 h2 h3 => (ho k h1 h3).trans (e1 k h1 h2)
  refine wp_ev (ld64_nw hC (k := 68720001152) (by decide) (by decide) (by decide)) ?_
  rw [o2 _ (by decide) (by decide) (by decide), b3, show (64 - nw (64 - bits) : W) = nw bits by rw [show (64 : W) = nw 64 from rfl, nw_sub (by omega) (by omega)]; congr 1; omega, sk_clear_eq]
  refine wp_seqS (wp_call ((clr_wp hC (κ := kK) (.inl rfl) b1 b2).imp ?_ fun _ _ _ x => wp_throw x))
  rintro _ s3 ⟨f3, k3⟩
  refine wp_pure ?_
  have o3 : ∀ k, k < 2 ^ 64 → ¬ ((68720001152 ≤ k ∧ k < 68720001168) ∨ (244813135872 ≤ k ∧ k < 245350006784)) → s3.mem (nw k) = s2.mem (nw k) := fun k h1 h2 => k3.off k h1 (fun c => h2 (.inr (by simp only [kK] at c; omega))) (fun c => h2 (.inl (by simp only [kK] at c; omega))) fun c => h2 (.inl (by simp only [kK] at c; omega))
  have f3' : DropOk s3.ffi relName := by rw [f3]; exact f2'
  have sf3 : SameF s2.ffi s3.ffi := by rw [f3]; exact .refl _
  have o3' : ∀ a : W, (68720001280 ≤ a.toNat ∧ a.toNat < 68720001600) ∨ (227903799296 ≤ a.toNat ∧ a.toNat < 237567475712) → s3.mem a = s.mem a := fun a ha => by
    rw [← nw_self a, o3 _ a.isLt (by omega)]; exact o2 _ a.isLt (by omega) (by omega)
  obtain ⟨f0, t0⟩ := hl
  have t0 := T64.Map64.frame l1 t0 (m' := s3.mem) fun a ha => o3' a (by have := own_tb (d := 68720001280) (p := 227903799296) (cap := 25) (by decide) (by decide) ha; omega)
  refine wp_seqS (wp_call ((T64.tab_clear_wp (s := s3.dec) l1 t0 f3').imp ?_ fun _ _ _ x => wp_throw x))
  rintro _ s4 ⟨g1, g2, g3⟩
  refine wp_pure ?_
  have o4 : ∀ k, k < 2 ^ 64 → ¬ ((68720001280 ≤ k ∧ k < 68720001344) ∨ (227903799296 ≤ k ∧ k < 228977541120)) → s4.mem (nw k) = s3.mem (nw k) := fun k h1 h2 => g3 _ fun c => by
    have := own_tb (d := 68720001280) (p := 227903799296) (cap := 25) (by decide) (by decide) c; rw [nw64 h1] at this; omega
  have o4' : ∀ a : W, (68720001344 ≤ a.toNat ∧ a.toNat < 68720001600) ∨ (228977541120 ≤ a.toNat ∧ a.toNat < 237567475712) → s4.mem a = s.mem a := fun a ha => by
    refine Eq.trans ?_ (o3' a (by omega)); rw [← nw_self a]; exact o4 _ a.isLt (by omega)
  have ht4 : Four C s4.mem fun _ => True := by
    obtain ⟨⟨f1, t1, -⟩, ⟨f2, t2, -⟩, ⟨f3, t3, -⟩, ⟨f4, t4, -⟩⟩ := ht
    refine ⟨⟨f1, T64.Map64.frame l2 t1 fun a ha => o4' a ?_, trivial⟩, ⟨f2, T64.Map64.frame l3 t2 fun a ha => o4' a ?_, trivial⟩, ⟨f3, T64.Map64.frame l4 t3 fun a ha => o4' a ?_, trivial⟩, ⟨f4, T64.Map64.frame l5 t4 fun a ha => o4' a ?_, trivial⟩⟩
    · have := own_tb (d := 68720001344) (p := 228977541120) (cap := 26) (by decide) (by decide) ha; omega
    · have := own_tb (d := 68720001408) (p := 231125024768) (cap := 26) (by decide) (by decide) ha; omega
    · have := own_tb (d := 68720001472) (p := 233272508416) (cap := 26) (by decide) (by decide) ha; omega
    · have := own_tb (d := 68720001536) (p := 235419992064) (cap := 26) (by decide) (by decide) ha; omega
  refine wp_seqS (wp_popS ?_)
  show wp (PM.while _ _ [nw (240803381248 + 16 * 1024), nw (240803381248 + 16 * 0)]) _ _ _
  refine wp_while (fun vs s' => ∃ i, i ≤ 1024 ∧ vs = [nw (240803381248 + 16 * 1024), nw (240803381248 + 16 * i)] ∧ s'.ffi = s4.ffi ∧ (∀ j, j < i → s'.mem (nw (240803381248 + 16 * j)) = 0) ∧
    ∀ k, k < 2 ^ 64 → ¬ (240803381248 ≤ k ∧ k < 240803397632) → s'.mem (nw k) = s4.mem (nw k)) ?_ ⟨0, Nat.zero_le _, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
  rintro _ s6 ⟨i, hi, rfl, f6, z6, o6⟩
  refine ⟨if nw (240803381248 + 16 * i) < nw (240803381248 + 16 * 1024) then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
  rotate_left
  · have q : nw (240803381248 + 16 * i) < nw (240803381248 + 16 * 1024) := Classical.byContradiction fun c => q (ite_eq_right c)
    rw [nw_lt (by omega) (by omega)] at q
    show wp (PM.upd (fun x_1 => st64 C x_1 (nw (240803381248 + 16 * i)) 0) (PM.pure (SR.norm [nw (240803381248 + 16 * 1024), nw (240803381248 + 16 * i) + 16]))) _ _ _
    rw [show (16 : W) = nw 16 from rfl, nw_add]
    refine wp_upd (st64_nw hC _ (by omega) (by omega) (by omega)) (wp_pure ⟨i + 1, by omega, by rw [show 240803381248 + 16 * i + 16 = 240803381248 + 16 * (i + 1) by omega], f6, fun j hj => ?_, fun k k1 k2 => ?_⟩)
    · show upd1 s6.mem _ _ _ = 0
      rw [upd_nw _ _ (by omega) (by omega)]
      split
      · rfl
      exact z6 j (by omega)
    · show upd1 s6.mem _ _ _ = _
      rw [upd_nw _ _ (by omega) (by omega), ite_eq_right (by omega)]
      exact o6 k k1 k2
  have q : ¬ nw (240803381248 + 16 * i) < nw (240803381248 + 16 * 1024) := fun c => absurd q (by rw [ite_eq_left c]; decide)
  rw [nw_lt (by omega) (by omega)] at q
  obtain rfl : i = 1024 := by omega
  have g1 : SameF s3.ffi s6.ffi := by rw [f6]; exact g1
  have ht6 : Four C s6.mem fun _ => True := by
    obtain ⟨⟨f1, t1, -⟩, ⟨f2, t2, -⟩, ⟨f3, t3, -⟩, ⟨f4, t4, -⟩⟩ := ht4
    have q : ∀ a : W, (68720001344 ≤ a.toNat ∧ a.toNat < 68720001600) ∨ (228977541120 ≤ a.toNat ∧ a.toNat < 237567475712) → s6.mem a = s4.mem a := fun a ha => by rw [← nw_self a]; exact o6 _ a.isLt (by omega)
    refine ⟨⟨f1, T64.Map64.frame l2 t1 fun a ha => q a ?_, trivial⟩, ⟨f2, T64.Map64.frame l3 t2 fun a ha => q a ?_, trivial⟩, ⟨f3, T64.Map64.frame l4 t3 fun a ha => q a ?_, trivial⟩, ⟨f4, T64.Map64.frame l5 t4 fun a ha => q a ?_, trivial⟩⟩
    · have := own_tb (d := 68720001344) (p := 228977541120) (cap := 26) (by decide) (by decide) ha; omega
    · have := own_tb (d := 68720001408) (p := 231125024768) (cap := 26) (by decide) (by decide) ha; omega
    · have := own_tb (d := 68720001472) (p := 233272508416) (cap := 26) (by decide) (by decide) ha; omega
    · have := own_tb (d := 68720001536) (p := 235419992064) (cap := 26) (by decide) (by decide) ha; omega
  refine wp_seqS (wp_call ((sn_reset_raw hC (s := s6.dec) (f3'.same g1) ⟨bitn, c1, c2, by
    show s6.mem _ = _
    rw [o6 _ (by decide) (by decide), o4 _ (by decide) (by decide), o3 _ (by decide) (by decide), o2 _ (by decide) (by decide) (by decide)]; exact c3⟩ ht6).imp ?_ fun _ _ _ x => wp_throw x))
  rintro _ s5 ⟨i1, r⟩
  refine wp_pure (wp_pure ⟨rfl, sf0.trans (sf3.trans (g1.trans i1)), ?_⟩)
  have o5 : ∀ k, k < 2 ^ 64 → ¬ RnA k → s5.mem (nw k) = s6.mem (nw k) := r.off
  have hk3 := k3.hsh (nx := N1 + 16) b1 b2
  refine ⟨?_, r.nn, ?_, r.hn, fun i hi => ?_, fun i hi => (o5 _ (by omega) (by unfold RnA; omega)).trans (z6 i hi), ⟨_, T64.Map64.frame l1 g2 fun a ha => ?_, fun _ => rfl⟩, r.tb, fun k h1 h2 => ?_⟩
  · rw [o5 _ (by decide) (by unfold RnA; decide), o6 _ (by decide) (by decide), o4 _ (by decide) (by decide), o3 _ (by decide) (by decide), ho _ (by decide) (by decide)]; exact e0
  · refine hk3.congr (Nat.le_refl _) (by decide) ?_ fun k h1 h2 => ?_
    · show s5.mem (nw 68720001152) = _
      rw [o5 _ (by decide) (by unfold RnA; decide), o6 _ (by decide) (by decide), o4 _ (by decide) (by decide)]; rfl
    · simp only [kK] at h1 h2
      rw [o5 _ (by omega) (by unfold RnA; omega), o6 _ (by omega) (by omega), o4 _ (by omega) (by omega)]
  · refine rd_zero ?_ (by omega)
    rw [o5 _ (by omega) (by unfold RnA; omega), o6 _ (by omega) (by omega), o4 _ (by omega) (by omega), o3 _ (by omega) (by omega)]
    exact hz _ (by omega) (by omega) (by omega)
  · have := own_tb (d := 68720001280) (p := 227903799296) (cap := 25) (by decide) (by decide) ha
    rw [← nw_self a]; exact (o5 _ a.isLt (by unfold RnA; omega)).trans (o6 _ a.isLt (by omega))
  · unfold RkA at h2
    rw [o5 k h1 (by unfold RnA; omega), o6 k h1 (by omega), o4 k h1 (by omega), o3 k h1 (by omega)]; exact o2 k h1 (by omega) (by omega)
end

section
variable {σ : Type} {p : Pm} {X : MlS → W → St σ → Prop}

/-- The first part keeps the invariant, and the log is empty after it. -/
theorem skR1_wp (hY : Hyp p X) {s : St σ} {g : Gs} (h : Inv p s.mem g) (hwk : ∀ x, g.wk x = none) :
    wp (skR1 p.C (s.mem (nw 68720001136))) (fun r s' => r = .norm [] ∧ s'.ffi = s.ffi ∧ Inv p s'.mem g ∧ s'.mem (nw 68720001136) = 0 ∧ s'.mem (nw 68719477760) = s.mem (nw 68719477760)) X s := by
  have hC := hY.dm
  have c0 : col N0 = 249108105216 := rfl
  have c1 : col N1 = 250987153408 := rfl
  have hl := h.log.len
  have ev : s.mem (nw 68720001136) = nw (s.mem (nw 68720001136)).toNat := (nw_self _).symm
  generalize hn : (s.mem (nw 68720001136)).toNat = n at hl ev
  have hat := h.log.at_; rw [hn] at hat
  rw [ev]
  unfold skR1
  rw [show (246960619520 + nw n <<< (3 : Nat) : W) = nw (246960619520 + 8 * n) by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw64 (by omega), nw64 (by omega), Nat.shiftLeft_eq, show (246960619520 : W).toNat = 246960619520 from rfl]; omega]
  refine wp_popS (wp_seqS ?_)
  refine wp_while (fun vs s' => ∃ i, i ≤ n ∧ vs = [nw (246960619520 + 8 * n), nw (246960619520 + 8 * i)] ∧ s'.ffi = s.ffi ∧ Inv p s'.mem g ∧
    (∀ k, k < 2 ^ 64 → ¬ (col N0 ≤ k ∧ k < col N1) → s'.mem (nw k) = s.mem (nw k)) ∧ ∀ j k, j < i → k < 2 ^ 64 → k % 4 = 0 → s.mem (nw (246960619520 + 8 * j)) = nw k → rd s'.mem k = 0) ?_ ⟨0, Nat.zero_le _, rfl, rfl, h, fun _ _ _ => rfl, fun _ _ c => absurd c (Nat.not_lt_zero _)⟩
  rintro _ s2 ⟨i, hi, rfl, f2, h2, ho, hz⟩
  refine ⟨if nw (246960619520 + 8 * i) < nw (246960619520 + 8 * n) then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
  rotate_left
  · have q : nw (246960619520 + 8 * i) < nw (246960619520 + 8 * n) := Classical.byContradiction fun c => q (ite_eq_right c)
    rw [nw_lt (by omega) (by omega)] at q
    obtain ⟨k, k1, k2, k3, k4⟩ := hat i (by omega)
    show wp (PM.ev (fun x_1 => ld64 p.C x_1.mem (nw (246960619520 + 8 * i))) fun v => PM.upd (fun x => st32 p.C x v 0) (PM.pure (SR.norm [nw (246960619520 + 8 * n), nw (246960619520 + 8 * i) + 8]))) _ _ _
    refine wp_ev (a := nw k) ?_ (wp_upd (st32_nw hC (k := k) 0 k2 (by omega) (by omega)) (wp_pure ⟨i + 1, by omega, by rw [show (8 : W) = nw 8 from rfl, nw_add]; rfl, f2, h2.zero hY.fr hC k2 k3 k4 hwk, fun j h1 h3 => ?_, fun j l h1 h3 h4 h5 => ?_⟩))
    · refine (ld64_nw hC (k := 246960619520 + 8 * i) (by omega) (by omega) (by omega)).trans (congrArg some ?_)
      exact (ho _ (by omega) (by omega)).trans k1
    · exact (w32_ne _ (by omega) h1 (by omega)).trans (ho j h1 h3)
    · show rd (w32 s2.mem k 0) l = 0
      by_cases c : l = k
      · rw [c, rd_self _ k2]; rfl
      · rw [rd_ne _ (by omega) h3 k2 h4 c]
        refine hz j l ?_ h3 h4 h5
        by_cases e : j = i
        · subst e; rw [k1] at h5; exact absurd ((nw_iff h3 (by omega)).1 h5.symm) c
        · omega
  have q : ¬ nw (246960619520 + 8 * i) < nw (246960619520 + 8 * n) := fun c => absurd q (by rw [ite_eq_left c]; decide)
  rw [nw_lt (by omega) (by omega)] at q
  obtain rfl : i = n := by omega
  refine wp_upd (st64_nw hC (k := 68720001136) _ (by decide) (by decide) (by decide)) (wp_pure ⟨rfl, f2, h2.log0 hY.fr hC fun k h1 h3 h4 => ?_, by have e := upd1_self s2.mem (nw 68720001136) 0; dsimp only; exact e, by have e := (upd1_ne s2.mem (0 : W) (nw_ne (a := 68719477760) (b := 68720001136) (by decide) (by decide) (by decide))).trans (ho 68719477760 (by decide) (by omega)); dsimp only; exact e⟩)
  obtain ⟨j, j1, j2⟩ := h4
  rw [ho _ (by decide) (by omega), hn] at j1
  rw [ho _ (by omega) (by omega)] at j2
  exact hz j k j1 h1 h3 j2

/-- **`sk_reset`**: all terms that are not permanent are dropped. -/
theorem sk_reset_wp (hY : Hyp p X) {s : St σ} {g : Gs} (h : Inv p s.mem g) (hf : DropOk s.ffi relName) (hD : ∀ n e, p.D0 n = some e → n < N1) (hop : g.op = []) :
    wp (Nm.l_sk_reset p.C) (fun _ s' => SameF s.ffi s'.ffi ∧ s'.mem (nw 68719477760) = s.mem (nw 68719477760) ∧ ∃ g', Inv p s'.mem g' ∧ g'.op = [] ∧ g'.A = g.A) X s := by
  have hC := hY.dm
  rw [sk_reset_eq]
  refine wp_ev (ld64_nw hC (k := 68720001136) (by decide) (by decide) (by decide)) (wp_retS (wp_seqS ((skR1_wp hY h.forget fun _ => rfl).imp ?_ fun _ _ _ x => x)))
  rintro _ s2 ⟨rfl, f2, h2, hl, ht⟩
  obtain ⟨b1, x1, x2, x3, -⟩ := h2.hk.ex
  obtain ⟨b2, y1, y2, y3, -⟩ := h2.hn.ex
  refine (skR2_wp hC (by rw [f2]; exact hf) ⟨b1, x1, x2, x3⟩ ⟨b2, y1, y2, y3⟩ (h2.facts.scl.imp fun _ q => q.1) h2.facts.four).imp ?_ fun _ _ _ x => x
  rintro _ s3 ⟨rfl, sf, r⟩
  refine ⟨by rw [← f2]; exact sf, (r.off _ (by decide) (by unfold RkA; decide)).trans ht, _, h2.cut (L := N1) hY.fr hD hop (.inl ⟨rfl, rfl, by rw [hl]; rfl⟩) r.off r.nk r.nn r.hk r.hn ⟨fun i hi => .inl (r.gc i hi)⟩ ⟨fun i hi e j he hj h0 hw => absurd ((r.sl i hi).symm.trans hw) fun c => h0 (by have := (nw_iff (a := 0) (by decide) (by omega)).1 c; omega)⟩ (r.tb.facts ?_), hop, rfl⟩
  obtain ⟨f, q1, q2⟩ := r.scl
  exact ⟨f, q1, fun _ _ _ _ c => absurd (q2 _) c⟩
end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.sn_reset_wp
#print axioms ConPanqueque.Lift.Sh.sk_reset_wp
