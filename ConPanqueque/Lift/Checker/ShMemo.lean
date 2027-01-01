import ConPanqueque.Lift.Checker.ShSz

/-!
# walks that remember

A walk has a number; the slots of its memo hold results of the walk with the number that stands there.  **`sc_walk_wp`**: a walk begins, with a meaning `f`.
**`gm_wp`**: a result is looked up.  **`mput_wp`**: one is kept.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

/-- The meaning of a walk that is the function `f`. -/
def mng (f : Expr → Nat → Expr) : Mng := fun E k R => R = f E k

section
variable {p : Pm} {m : W → W} {g : Gs}

/-- The ghost state after a walk was begun. -/
def Gs.walk (g : Gs) (φ : Mng) : Gs := { g with gn := g.gn + 1, wk := fun x => if x = g.gn + 1 then some φ else g.wk x }

/-- **A walk begins.** -/
theorem Inv.walk (hP : Fr p.P) (hC : Dm p.C) (h : Inv p m g) (φ : Mng) {m' : W → W} (hg : g.gn + 1 < 4294967280) (e1 : m' (nw 68720001104) = nw (g.gn + 1))
    (e : ∀ k, k < 2 ^ 64 → k ≠ 68720001024 → k ≠ 68720001104 → m' (nw k) = m (nw k)) : Inv p m' (g.walk φ) ∧ Stp m m' g (g.walk φ) := by
  have cn : ∀ j, col j = 214748366848 + 16 * j := fun _ => rfl
  have hc : ∀ j, col N0 ≤ j → j < col NE → m' (nw j) = m (nw j) := fun j h1 h2 => by rw [cn] at h1 h2; exact e j (by omega) (by omega) (by omega)
  have hL : ∀ j, j = 68720001136 ∨ (246960619520 ≤ j ∧ j < 247497490432) → m' (nw j) = m (nw j) := fun j hj => e j (by omega) (by omega) (by omega)
  have hw : ∀ x, x ≤ g.gn → (g.walk φ).wk x = g.wk x := fun x hx => if_neg (by omega)
  refine ⟨⟨hP _ _ _ h.old fun k hk hn' => e k hk (fun c => hn' (by unfold OwnK; omega)) fun c => hn' (by unfold OwnK; omega), h.perm, h.rows.frame (Atoms.Ext.refl _) fun k h1 h2 => e k (by omega) (by omega) (by omega),
      by rw [e _ (by decide) (by decide) (by decide)]; exact h.nk, by rw [e _ (by decide) (by decide) (by decide)]; exact h.nn, h.cells.congr h.rows h.log hL hc,
      h.hk.congr (Nat.le_refl _) (by decide) (e _ (by decide) (by decide) (by decide)) fun j h1 h2 => e j (by omega) (by omega) (by omega),
      h.hn.congr (Nat.le_refl _) (by decide) (e _ (by decide) (by decide) (by decide)) fun j h1 h2 => e j (by omega) (by omega) (by omega),
      ⟨⟨e1, hg⟩, fun x hx => ?_, fun i hi => ?_⟩,
      h.facts.congr hC fun k hk => by unfold TbW at hk; exact e k (by omega) (by omega) (by omega),
      h.opn.congr h.rows (e _ (by decide) (by decide) (by decide)) (fun j h1 h2 => e j (by omega) (by omega) (by omega)) hc,
      h.log.congr hL, h.gch.congr fun k h1 h2 => e k (by omega) (by omega) (by omega), h.lch.congr fun k h1 h2 => e k (by omega) (by omega) (by omega)⟩,
    ⟨Le.refl _, Atoms.Ext.refl _, Nat.le_succ _, hw, rfl, fun n T hn => rd_col hc (h.rows.Rng hn) (.inr (.inl rfl)), e _ (by decide) (by decide) (by decide), fun k h1 _ h2 => e k (by omega) (by omega) (by omega)⟩⟩
  · have hx : g.gn + 1 < x := hx
    show (if x = g.gn + 1 then _ else _) = none
    rw [if_neg (by omega)]; exact h.walks.new x (by omega)
  · obtain ⟨q1, q2⟩ := h.walks.slot i hi
    rw [e _ (by omega) (by omega) (by omega), e _ (by omega) (by omega) (by omega)]
    refine ⟨Nat.le_succ_of_le q1, fun φ h1 => ?_⟩
    rw [hw _ q1] at h1; exact q2 φ h1

/-- **A result is kept.** -/
theorem Inv.memo (hP : Fr p.P) (hC : Dm p.C) (h : Inv p m g) {γ e k r i : Nat} {φ : Mng} {E R : Expr} (hγ : g.wk γ = some φ) (he : g.D e = some E) (hk : k < 2 ^ 32) (hr : g.D r = some R) (hφ : φ E k R) (hi : i < 8192) {m' : W → W}
    (e1 : m' (nw (242665652224 + 16 * i)) = nw (e + 2 ^ 32 * k)) (e2 : m' (nw (242665652224 + 16 * i + 8)) = nw (r + 2 ^ 32 * γ))
    (o : ∀ k, k < 2 ^ 64 → k ≠ 242665652224 + 16 * i → k ≠ 242665652224 + 16 * i + 8 → m' (nw k) = m (nw k)) : Inv p m' g ∧ Stq m m' g g := by
  have cn : ∀ j, col j = 214748366848 + 16 * j := fun _ => rfl
  have hg := h.walks.num.2
  have hγ' : γ ≤ g.gn := by
    by_cases c : γ ≤ g.gn
    · exact c
    · rw [h.walks.new γ (by omega)] at hγ; exact nomatch hγ
  have hr32 := h.rows.lt32 hr; have he32 := h.rows.lt32 he
  have hc : ∀ j, col N0 ≤ j → j < col NE → m' (nw j) = m (nw j) := fun j h1 h2 => by rw [cn] at h1 h2; exact o j (by omega) (by omega) (by omega)
  have hL : ∀ j, j = 68720001136 ∨ (246960619520 ≤ j ∧ j < 247497490432) → m' (nw j) = m (nw j) := fun j hj => o j (by omega) (by omega) (by omega)
  refine ⟨⟨hP _ _ _ h.old fun k hk hn' => o k hk (fun c => hn' (by unfold OwnK; omega)) fun c => hn' (by unfold OwnK; omega), h.perm, h.rows.frame (Atoms.Ext.refl _) fun k h1 h2 => o k (by omega) (by omega) (by omega),
      by rw [o _ (by decide) (by omega) (by omega)]; exact h.nk, by rw [o _ (by decide) (by omega) (by omega)]; exact h.nn, h.cells.congr h.rows h.log hL hc,
      h.hk.congr (Nat.le_refl _) (by decide) (o _ (by decide) (by omega) (by omega)) fun j h1 h2 => o j (by omega) (by omega) (by omega),
      h.hn.congr (Nat.le_refl _) (by decide) (o _ (by decide) (by omega) (by omega)) fun j h1 h2 => o j (by omega) (by omega) (by omega),
      ⟨by rw [o _ (by decide) (by omega) (by omega)]; exact h.walks.num, h.walks.new, fun j hj => ?_⟩,
      h.facts.congr hC fun k hk => by unfold TbW at hk; exact o k (by omega) (by omega) (by omega),
      h.opn.congr h.rows (o _ (by decide) (by omega) (by omega)) (fun j h1 h2 => o j (by omega) (by omega) (by omega)) hc,
      h.log.congr hL, h.gch.congr fun k h1 h2 => o k (by omega) (by omega) (by omega), h.lch.congr fun k h1 h2 => o k (by omega) (by omega) (by omega)⟩,
    Stq.of_eq h fun j h1 h2 => ?_⟩
  · by_cases c : j = i
    · subst c
      rw [e1, e2, nw64 (by omega), show (r + 2 ^ 32 * γ) / 2 ^ 32 = γ by omega, show (r + 2 ^ 32 * γ) % 2 ^ 32 = r by omega]
      refine ⟨hγ', fun φ' h1 e' k' h2 h3 h4 => ?_⟩
      obtain ⟨rfl, rfl⟩ := pair_inj he32 hk h2 h3 h4
      rw [hγ] at h1; cases h1
      exact ⟨E, R, he, hr, hφ⟩
    · rw [o _ (by omega) (by omega) (by omega), o _ (by omega) (by omega) (by omega)]; exact h.walks.slot j hj
  · rw [cn, cn] at h2; unfold Par at h2; exact o j h1 (by omega) (by omega)
end

section
variable {σ : Type} {p : Pm} {X : MlS → W → St σ → Prop}

/-- **`sc_walk`.** -/
theorem sc_walk_wp (hY : Hyp p X) {s : St σ} {g : Gs} (h : Inv p s.mem g) (hf : DropOk s.ffi relName) (φ : Mng) :
    wp (Nm.l_sc_walk p.C) (fun _ s' => Inv p s'.mem (g.walk φ) ∧ Sta s.mem s'.mem g (g.walk φ) ∧ s'.ffi = s.ffi ∧ s'.mem (nw 68720001024) = nw (g.gn + 1) ∧ ∀ k, k < 2 ^ 64 → k ≠ 68720001024 → k ≠ 68720001104 → s'.mem (nw k) = s.mem (nw k)) X s := by
  have hC := hY.dm
  have hg := h.walks.num
  show wp (PM.ev (fun s => ld64 p.C s.mem (nw 68720001104)) _) _ _ _
  refine wp_ev (ld64_nw hC (by decide) (by decide) (by decide)) ?_
  rw [hg.1, show (1 : W) = nw 1 from rfl, nw_add]
  refine wp_ite (fun _ => wp_throw (hY.ex _ _ g h hf)) fun c => ?_
  have c : g.gn + 1 < 4294967280 := by have := mt (nw_le (a := 4294967280) (b := g.gn + 1) (by omega) (by omega)).2 c; omega
  refine wp_upd (st64_nw hC (k := 68720001024) _ (by decide) (by decide) (by decide)) (wp_upd (st64_nw hC (k := 68720001104) _ (by decide) (by decide) (by decide)) (wp_pure ?_))
  have ev : ∀ k, k < 2 ^ 64 → upd1 (upd1 s.mem (nw 68720001024) (nw (g.gn + 1))) (nw 68720001104) (nw (g.gn + 1)) (nw k) = if k = 68720001104 then nw (g.gn + 1) else if k = 68720001024 then nw (g.gn + 1) else s.mem (nw k) := fun k hk => by
    rw [upd_nw _ _ (by omega) hk, upd_nw _ _ (by omega) hk]
  have o : ∀ k, k < 2 ^ 64 → k ≠ 68720001024 → k ≠ 68720001104 → upd1 (upd1 s.mem (nw 68720001024) (nw (g.gn + 1))) (nw 68720001104) (nw (g.gn + 1)) (nw k) = s.mem (nw k) := fun k h1 h2 h3 => by rw [ev k h1, ite_eq_right h3, ite_eq_right h2]
  obtain ⟨i1, i2⟩ := h.walk hY.fr hC φ c (by rw [ev _ (by omega), ite_eq_left rfl]) o
  exact ⟨i1, ⟨i2, fun k h1 h2 => o k (by omega) (by omega) (by omega)⟩, rfl, (ev 68720001024 (by omega)).trans (by rw [ite_eq_right (by omega), ite_eq_left rfl]), o⟩

/-! ## Looking up, keeping -/

/-- The word that stands for the term `a` under `k` binders. -/
abbrev mkey (a k : W) : W := a ||| k <<< (32 : Nat)
/-- Its slot. -/
abbrev mslot (key : W) : W := 242665652224 + (key * 11400714819323198485) >>> (64 - 13 : W).toNat <<< (4 : Nat)

/-- What is found in the slot (`v1` is its first word, `g` the number of the walk). -/
noncomputable def gmP (C : Ctx) (key g v1 : W) (x : List W) : PM σ SR :=
  if v1 = key then PM.ev (fun s => ld64 C s.mem (mslot key + 8)) fun v2 => if v2 >>> (32 : Nat) = g then PM.pure (SR.retv (v2 &&& 4294967295)) else PM.pure (SR.norm (g :: key :: mslot key :: x))
  else PM.pure (SR.norm (g :: key :: mslot key :: x))

/-- The result `x0` of the walk `x1` is kept for `x2` in `x3`. -/
noncomputable def mputP (C : Ctx) (x : List W) : PM σ SR :=
  PM.upd (fun m => st64 C m (x.getD 3 0) (x.getD 2 0)) (PM.upd (fun m => st64 C m (x.getD 3 0 + 8) (x.getD 1 0 <<< (32 : Nat) ||| x.getD 0 0)) (PM.pure (SR.retv (x.getD 0 0))))

theorem mslot_ix (key : W) : ∃ i, i < 8192 ∧ mslot key = nw (242665652224 + 16 * i) := by
  generalize hh : key * 11400714819323198485 = h
  have hj : h.toNat / 2 ^ 51 < 8192 := by have := h.isLt; omega
  refine ⟨h.toNat / 2 ^ 51, hj, ?_⟩
  show (242665652224 : W) + (key * 11400714819323198485) >>> (51 : Nat) <<< (4 : Nat) = _
  have e : h >>> (51 : Nat) = nw (h.toNat / 2 ^ 51) := by rw [← nw_self h, nw_shr h.isLt, nw64 h.isLt]
  rw [hh, e, nw_shl (by omega), show (242665652224 : W) = nw 242665652224 from rfl, nw_add]

/-- **The walk `γ` is the one at work, and means `f`.** -/
def Wkg (R : (W → W) → Gs → Prop) (γ : Nat) (f : Expr → Nat → Expr) : Prop := ∀ m g, R m g → m (nw 68720001024) = nw γ ∧ g.wk γ = some (mng f)

variable {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat}

theorem Wkg.ld (hC : Dm p.C) {γ : Nat} {f : Expr → Nat → Expr} (hW : Wkg R γ f) {s : St σ} {g : Gs} (hA : At p R φ N s g) : ld64 p.C s.mem 68720001024 = some (nw γ) ∧ γ < 2 ^ 32 := by
  refine ⟨by rw [← (hW _ _ hA.r).1]; exact ld64_nw hC (k := 68720001024) (by decide) (by decide) (by decide), ?_⟩
  have h1 := (hW _ _ hA.r).2; have h2 := hA.inv.walks.num.2
  by_cases c : γ ≤ g.gn
  · omega
  · rw [hA.inv.walks.new γ (by omega)] at h1; exact nomatch h1

/-- **Looking up**: the result, or on with the state as it is. -/
theorem gm_wp (hC : Dm p.C) {γ : Nat} {f : Expr → Nat → Expr} (hW : Wkg R γ f) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e k : Nat} {E : Expr} (he : g.D e = some E) (hk : k < 2 ^ 32) :
    ∃ v1, ld64 p.C s.mem (mslot (mkey (nw e) (nw k))) = some v1 ∧ ∀ (x : List W) (K : List W → PM σ SR) (Q : SR → St σ → Prop), (∀ w s', Ans p R φ N g (f E k) w s' → Q (.retv w) s') →
      wp (K (nw γ :: mkey (nw e) (nw k) :: mslot (mkey (nw e) (nw k)) :: x)) Q X s → wp (gmP p.C (mkey (nw e) (nw k)) (nw γ) v1 x) (seqQ K Q X) X s := by
  have he32 := hA.inv.rows.lt32 he
  obtain ⟨-, hγ⟩ := hW.ld hC hA
  obtain ⟨i, hi, e1⟩ := mslot_ix (mkey (nw e) (nw k))
  refine ⟨_, by rw [e1]; exact ld64_nw hC (by omega) (by omega) (by omega), fun x K Q hQ hK => ?_⟩
  unfold gmP
  refine wp_ite (fun c => ?_) fun _ => wp_pure hK
  rw [e1] at hK ⊢
  rw [show (8 : W) = nw 8 from rfl, nw_add]
  refine wp_ev (ld64_nw hC (by omega) (by omega) (by omega)) (wp_ite (fun c2 => wp_pure (hQ _ _ ?_)) fun _ => wp_pure hK)
  obtain ⟨q1, q2⟩ := hA.inv.walks.slot i hi
  generalize hv : s.mem (nw (242665652224 + 16 * i + 8)) = v at *
  have hvl := v.isLt
  have e3 : v.toNat / 2 ^ 32 = γ := by
    rw [← nw_self v, nw_shr hvl] at c2; exact (nw_iff (by omega) (by omega)).1 c2
  rw [e3] at q2
  obtain ⟨E', R', h1, h2, h3⟩ := q2 _ (hW _ _ hA.r).2 e k he32 hk (by rw [c, mkey, pair_or he32 hk])
  rw [he] at h1; cases h1
  refine ⟨g, v.toNat % 2 ^ 32, ?_, by rw [h2, h3], hA, Up.refl _⟩
  show v &&& nw (2 ^ 32 - 1) = _
  rw [← nw_self v, nw_and hvl, nw64 hvl]

/-- **Keeping.** -/
theorem mput_wp (hY : Hyp p X) (hR : Clo R) {γ : Nat} {f : Expr → Nat → Expr} (hW : Wkg R γ f) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e k r : Nat} {E : Expr} (he : g.D e = some E) (hk : k < 2 ^ 32) (hr : g.D r = some (f E k)) (x : List W) :
    wp (mputP p.C (nw r :: nw γ :: mkey (nw e) (nw k) :: mslot (mkey (nw e) (nw k)) :: x)) (retQ (Ans p R φ N g (f E k))) X s := by
  have hC := hY.dm
  have he32 := hA.inv.rows.lt32 he; have hr32 := hA.inv.rows.lt32 hr
  obtain ⟨-, hγ⟩ := hW.ld hC hA
  obtain ⟨i, hi, e1⟩ := mslot_ix (mkey (nw e) (nw k))
  unfold mputP
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  rw [e1, show (8 : W) = nw 8 from rfl, nw_add, BitVec.or_comm, pair_or hr32 hγ, mkey, pair_or he32 hk]
  refine wp_upd (st64_nw hC _ (by omega) (by omega) (by omega)) (wp_upd (st64_nw hC _ (by omega) (by omega) (by omega)) (wp_pure ?_))
  have ev : ∀ j, j < 2 ^ 64 → upd1 (upd1 s.mem (nw (242665652224 + 16 * i)) (nw (e + 2 ^ 32 * k))) (nw (242665652224 + 16 * i + 8)) (nw (r + 2 ^ 32 * γ)) (nw j) =
      if j = 242665652224 + 16 * i + 8 then nw (r + 2 ^ 32 * γ) else if j = 242665652224 + 16 * i then nw (e + 2 ^ 32 * k) else s.mem (nw j) := fun j hj => by
    rw [upd_nw _ _ (by omega) hj, upd_nw _ _ (by omega) hj]
  obtain ⟨i1, i2⟩ := hA.inv.memo (m' := upd1 (upd1 s.mem (nw (242665652224 + 16 * i)) (nw (e + 2 ^ 32 * k))) (nw (242665652224 + 16 * i + 8)) (nw (r + 2 ^ 32 * γ))) hY.fr hC (hW _ _ hA.r).2 he hk hr rfl hi (by rw [ev _ (by omega), ite_eq_right (by omega), ite_eq_left rfl]) (by rw [ev _ (by omega), ite_eq_left rfl])
    fun j h1 h2 h3 => by rw [ev j h1, ite_eq_right h3, ite_eq_right h2]
  exact ⟨g, r, rfl, hr, ⟨i1, hR _ _ _ _ hA.r i2, hA.ffi, hA.clk⟩, Up.refl _⟩
end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.sc_walk_wp
#print axioms ConPanqueque.Lift.Sh.gm_wp
#print axioms ConPanqueque.Lift.Sh.mput_wp
