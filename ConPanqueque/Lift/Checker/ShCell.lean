import ConPanqueque.Lift.Checker.ShIp

/-!
# what is kept at a term

**`Inv.put`**: a fact is written into a cell.  **`sc_keep_wp`**: the same by `sc_keep`, which logs it if it has to go at the end of the declaration.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

/-- **The number `w` may be written** into the cell `o` of the term `e`. -/
structure Wrt (env : Env) (D : Nat → Option Expr) (e : Expr) (o w : Nat) : Prop where
  ho : o = 0 ∨ o = 4 ∨ o = 8 ∨ o = 12
  lt : w < 2 ^ 32
  ty1 : o = 0 → N0 ≤ w → Fct env D e (.ty true e ·) w
  ty0 : o = 0 → w ≠ 0 → w < N0 → Fct env D e (.ty false e ·) (w + N0)
  un : o = 4 → isApp e = true → NM.rng e = 0 → w ≠ 0 → Fct env D e (.rd e ·) w
  co : o = 8 ∨ o = 12 → isVar e = false → w ≠ 0 → Fct env D e (.rd e ·) w

/-- It names a term that is not permanent. -/
def Big (o w : Nat) : Prop := N1 ≤ w ∨ (o = 0 ∧ N1 ≤ w + N0 ∧ w < N0)

section
variable {p : Pm} {m : W → W} {g : Gs}

/-- Like `Stq`, but variables may be opened and closed. -/
structure Sto (m m' : W → W) (g g' : Gs) : Prop where
  D : Le g.D g'.D
  A : g.A.Ext g'.A
  top : m' (nw 68719477760) = m (nw 68719477760)
  par : ∀ k, Par k → m' (nw k) = m (nw k)
  all : ∀ k, 143881404416 ≤ k → k < 148176371712 → m' (nw k) = m (nw k)
  gn' : g'.gn = g.gn
  wk' : g'.wk = g.wk

theorem Stq.sto {m m' : W → W} {g g' : Gs} (h : Stq m m' g g') : Sto m m' g g' := ⟨h.D, h.A, h.top, h.par, h.all, h.gn', h.wk'⟩
theorem Sto.trans {m m' m'' : W → W} {g g' g'' : Gs} (h : Sto m m' g g') (h' : Sto m' m'' g' g'') : Sto m m'' g g'' :=
  ⟨h.D.trans h'.D, h.A.trans h'.A, h'.top.trans h.top, fun k hk => (h'.par k hk).trans (h.par k hk), fun k h1 h2 => (h'.all k h1 h2).trans (h.all k h1 h2), h'.gn'.trans h.gn', h'.wk'.trans h.wk'⟩
/-- Opened and closed again. -/
theorem Sto.stq {m m' : W → W} {g g' : Gs} (h : Sto m m' g g') (ho : g'.op = g.op) (hs : ∀ n T, g.D n = some (.fvar n T) → rd m' (col n + 4) = rd m (col n + 4)) : Stq m m' g g' :=
  ⟨⟨h.D, h.A, by rw [h.gn']; exact Nat.le_refl _, fun _ _ => by rw [h.wk'], ho, hs, h.top, fun k h1 _ h2 => h.all k h1 h2⟩, h.par, h.all, h.gn', h.wk'⟩

/-- A cell is written; the place of a variable has to be right. -/
theorem Inv.putG (hP : Fr p.P) (hC : Dm p.C) (h : Inv p m g) {n o w : Nat} {e : Expr} (hn : g.D n = some e) (hw : Wrt p.env g.D e o w) (hl : n < N1 → Big o w → (o = 4 → isApp e = true) → Lg m (col n + o)) (hsy : o = 4 → ∀ T, e = .fvar n T → w ≠ 0 → g.op[w - 1]? = some n)
    (hcl : o = 4 ∨ NM.rng e = 0 ∨ ((∀ x, g.wk x = none) ∧ w = 0)) :
    Inv p (w32 m (col n + o) (nw w)) g ∧ Sto m (w32 m (col n + o) (nw w)) g g := by
  have hr := h.rows.Rng hn; unfold Rng at hr
  have ho := hw.ho
  have hb : col N0 + 16 ≤ col n ∧ col n + 16 ≤ col NE := by unfold col; have := h.rows.ne0 hn; omega
  have c0 : col N0 = 249108105216 := rfl
  have cE : col NE = 251255588864 := by rfl
  have c8 : col n % 16 = 0 := by unfold col; omega
  have off : ∀ k, k < 2 ^ 64 → k ≠ col n + o - (col n + o) % 8 → w32 m (col n + o) (nw w) (nw k) = m (nw k) := fun k h1 h2 => w32_ne _ (by omega) h1 h2
  have off' : ∀ k, k < 2 ^ 64 → ¬ (col n ≤ k ∧ k < col n + 16) → w32 m (col n + o) (nw w) (nw k) = m (nw k) := fun k h1 h2 => off k h1 (by omega)
  have slf : rd (w32 m (col n + o) (nw w)) (col n + o) = w := by rw [rd_self _ (by omega), nw64 (by have := hw.lt; omega), Nat.mod_eq_of_lt hw.lt]
  have oth : ∀ k, k < 2 ^ 64 → k % 4 = 0 → k ≠ col n + o → rd (w32 m (col n + o) (nw w)) k = rd m k := fun k h1 h2 h3 => rd_ne _ (by omega) h1 (by omega) h2 h3
  generalize w32 m (col n + o) (nw w) = m' at *
  have hL : ∀ j, j = 68720001136 ∨ (246960619520 ≤ j ∧ j < 247497490432) → m' (nw j) = m (nw j) := fun j hj => off' j (by omega) (by omega)
  have lg : ∀ k, Lg m k → Lg m' k := fun k hk => hk.congr h.log hL
  have oc : ∀ i x q, g.D i = some x → i ≠ n → q = 0 ∨ q = 4 ∨ q = 8 ∨ q = 12 → rd m' (col i + q) = rd m (col i + q) := fun i x q hi hne hq => by
    have := h.rows.Rng hi; unfold Rng at this
    exact oth _ (by unfold col; omega) (by unfold col; omega) (by unfold col; omega)
  refine ⟨⟨hP _ _ _ h.old fun k hk hn' => off' k hk fun c => hn' (by unfold OwnK; omega), h.perm, h.rows.frame (Atoms.Ext.refl _) fun k h1 h2 => off' k (by omega) (by omega),
      by rw [off' _ (by decide) (by omega)]; exact h.nk, by rw [off' _ (by decide) (by omega)]; exact h.nn, ⟨fun i x hi => ?_, fun i h1 h2 h16 h3 => ?_⟩,
      h.hk.congr (Nat.le_refl _) (by decide) (off' _ (by decide) (by omega)) fun j h1 h2 => off' j (by omega) (by omega),
      h.hn.congr (Nat.le_refl _) (by decide) (off' _ (by decide) (by omega)) fun j h1 h2 => off' j (by omega) (by omega),
      h.walks.congr (off' _ (by decide) (by omega)) fun j h1 h2 => off' j (by omega) (by omega),
      h.facts.congr hC fun k hk => by unfold TbW at hk; exact off' k (by omega) (by omega),
      ⟨by rw [off' _ (by decide) (by omega)]; exact h.opn.len, fun i k hi => ?_, fun k T hk => ?_⟩,
      h.log.congr hL, h.gch.congr fun k h1 h2 => off' k (by omega) (by omega), h.lch.congr fun k h1 h2 => off' k (by omega) (by omega),
      ⟨h.rwm.z, fun i x hi hrg => ?_⟩, h.sld.congr fun k h1 h2 => off' k (by omega) (by omega)⟩,
    ⟨Le.refl _, Atoms.Ext.refl _, off' _ (by decide) (by omega), fun k hk => by unfold Par at hk; exact off' k (by omega) (by omega), fun k h1 h2 => off' k (by omega) (by omega), rfl, rfl⟩⟩
  · by_cases c : i = n
    · subst c; rw [hn] at hi; cases hi
      have q := h.cells.at_ _ _ hn
      have e0 : o ≠ 0 → rd m' (col i) = rd m (col i) := fun c => oth _ (by omega) (by omega) (by omega)
      have e4 : o ≠ 4 → rd m' (col i + 4) = rd m (col i + 4) := fun c => oth _ (by omega) (by omega) (by omega)
      have e8 : o ≠ 8 → rd m' (col i + 8) = rd m (col i + 8) := fun c => oth _ (by omega) (by omega) (by omega)
      have e12 : o ≠ 12 → rd m' (col i + 12) = rd m (col i + 12) := fun c => oth _ (by omega) (by omega) (by omega)
      constructor
      · by_cases c : o = 0
        · subst c; rw [show rd m' (col i) = w from slf]; exact fun _ => hw.ty1 rfl
        · rw [e0 c]; exact q.ty1
      · by_cases c : o = 0
        · subst c; rw [show rd m' (col i) = w from slf]; exact fun _ => hw.ty0 rfl
        · rw [e0 c]; exact q.ty0
      · by_cases c : o = 4
        · subst c; rw [slf]; exact hw.un rfl
        · rw [e4 c]; exact q.un
      · by_cases c : o = 8
        · subst c; rw [slf]; exact fun a _ => hw.co (.inl rfl) a
        · rw [e8 c]; exact q.co
      · by_cases c : o = 12
        · subst c; rw [slf]; exact fun a _ => hw.co (.inr rfl) a
        · rw [e12 c]; exact q.wh
      · by_cases c : o = 0
        · subst c; rw [show rd m' (col i) = w from slf]; exact fun h1 _ h2 => lg _ (hl h1 (h2.imp id fun h => ⟨rfl, h⟩) fun c => absurd c (by decide))
        · rw [e0 c]; exact fun h1 h2 h3 => lg _ (q.lty h1 h2 h3)
      · by_cases c : o = 4
        · subst c; rw [slf]; exact fun h1 h3 h2 => lg _ (hl h1 (.inl h2) fun _ => h3)
        · rw [e4 c]; exact fun h1 h2 h3 => lg _ (q.lun h1 h2 h3)
      · by_cases c : o = 8
        · subst c; rw [slf]; exact fun h1 _ h2 => lg _ (hl h1 (.inl h2) fun c => absurd c (by decide))
        · rw [e8 c]; exact fun h1 h2 h3 => lg _ (q.lco h1 h2 h3)
      · by_cases c : o = 12
        · subst c; rw [slf]; exact fun h1 _ h2 => lg _ (hl h1 (.inl h2) fun c => absurd c (by decide))
        · rw [e12 c]; exact fun h1 h2 h3 => lg _ (q.lwh h1 h2 h3)
    · exact (h.cells.at_ i x hi).congr lg (oc i x 0 hi c (.inl rfl)) (oc i x 4 hi c (by omega)) (oc i x 8 hi c (by omega)) (oc i x 12 hi c (by omega))
  · have hB := h.rows.hB
    have : n ≠ i := fun c => by rw [← c, hn] at h3; exact nomatch h3
    rw [off' _ (by unfold col; omega) (by unfold col; omega), off' _ (by unfold col; omega) (by unfold col; omega)]; exact h.cells.zero i h1 h2 h16 h3
  · have := (List.getElem?_eq_some_iff.mp hi).1; have := h.opn.len.2
    rw [oth _ (by omega) (by omega) (by omega)]; exact h.opn.at_ i k hi
  · by_cases c : k = n
    · subst c; rw [hn] at hk; cases hk
      by_cases c : o = 4
      · subst c; rw [slf]; exact hsy rfl T rfl
      · rw [oth _ (by omega) (by omega) (by omega)]; exact h.opn.say _ _ hn
    · rw [oc k _ 4 hk c (by omega)]; exact h.opn.say k T hk
  · obtain ⟨q1, q2⟩ := h.rwm.at_ i x hi hrg
    by_cases c : i = n
    · subst c; rw [hn] at hi; cases hi
      rcases hcl with c4 | c4 | ⟨c4, c5⟩
      · have e0 : rd m' (col i) = rd m (col i) := oth _ (by omega) (by omega) (by omega)
        rw [e0, oth (col i + 8) (by omega) (by omega) (by omega), oth (col i + 12) (by omega) (by omega) (by omega)]; exact ⟨q1, q2⟩
      · omega
      · refine ⟨?_, fun φ q => by rw [c4] at q; exact nomatch q⟩
        by_cases c : o = 12
        · subst c; rw [slf, c5]; exact Nat.zero_le _
        · rw [oth (col i + 12) (by omega) (by omega) (by omega)]; exact q1
    · have e0 := oc i x 0 hi c (.inl rfl)
      rw [Nat.add_zero] at e0
      rw [e0, oc i x 8 hi c (by omega), oc i x 12 hi c (by omega)]; exact ⟨q1, q2⟩

theorem rd_w32_self {m : W → W} {k w : Nat} (h4 : k % 4 = 0) (hw : w < 2 ^ 32) : rd (w32 m k (nw w)) k = w := by rw [rd_self _ h4, nw64 (by omega), Nat.mod_eq_of_lt hw]

theorem Inv.put (hP : Fr p.P) (hC : Dm p.C) (h : Inv p m g) {n o w : Nat} {e : Expr} (hn : g.D n = some e) (hw : Wrt p.env g.D e o w) (hnv : o = 4 → isVar e = false) (hcl : o ≠ 4 → NM.rng e = 0) (hl : n < N1 → Big o w → (o = 4 → isApp e = true) → Lg m (col n + o)) :
    Inv p (w32 m (col n + o) (nw w)) g ∧ Stq m (w32 m (col n + o) (nw w)) g g := by
  obtain ⟨i1, i2⟩ := h.putG hP hC hn hw hl (fun c T hT => by have := hnv c; rw [hT] at this; exact nomatch this) ((Classical.em (o = 4)).imp id fun c => .inl (hcl c))
  have hr := h.rows.Rng hn; unfold Rng at hr
  have ho := hw.ho
  refine ⟨i1, i2.stq rfl fun k T hT => ?_⟩
  have hrk := h.rows.Rng hT; unfold Rng at hrk
  refine rd_ne _ (by unfold col; omega) (by unfold col; omega) (by unfold col; omega) (by unfold col; omega) fun c => ?_
  have : k = n ∧ o = 4 := by unfold col at c; omega
  obtain ⟨rfl, c4⟩ := this
  rw [hn] at hT; cases hT; exact nomatch hnv c4

/-- The log one longer. -/
def lgm (m : W → W) (k : Nat) : W → W := upd1 (upd1 m (nw (246960619520 + 8 * (m (nw 68720001136)).toNat)) (nw k)) (nw 68720001136) (nw ((m (nw 68720001136)).toNat + 1))

theorem Inv.logged (hP : Fr p.P) (hC : Dm p.C) (h : Inv p m g) {k : Nat} (hl : (m (nw 68720001136)).toNat < 67108864) (k4 : k % 4 = 0) (k1 : col N0 ≤ k) (k2 : k < col N1) :
    Inv p (lgm m k) g ∧ Stq m (lgm m k) g g ∧ Lg (lgm m k) k := by
  have cn : ∀ j, col j = 246960621568 + j := fun _ => rfl
  have ev : ∀ j, j < 2 ^ 64 → lgm m k (nw j) = if j = 68720001136 then nw ((m (nw 68720001136)).toNat + 1) else if j = 246960619520 + 8 * (m (nw 68720001136)).toNat then nw k else m (nw j) := fun j hj => by
    unfold lgm; rw [upd_nw _ _ (by omega) hj, upd_nw _ _ (by omega) hj]
  have hlen : (lgm m k (nw 68720001136)).toNat = (m (nw 68720001136)).toNat + 1 := by rw [ev _ (by omega), ite_eq_left rfl, nw64 (by omega)]
  have off : ∀ j, j < 2 ^ 64 → j ≠ 68720001136 → j ≠ 246960619520 + 8 * (m (nw 68720001136)).toNat → lgm m k (nw j) = m (nw j) := fun j h1 h2 h3 => by rw [ev j h1, ite_eq_right h2, ite_eq_right h3]
  have off' : ∀ j, j < 2 ^ 64 → ¬ (j = 68720001136 ∨ (246960619520 ≤ j ∧ j < 247497490432)) → lgm m k (nw j) = m (nw j) := fun j h1 h2 => off j h1 (by omega) (by omega)
  have lgk : Lg (lgm m k) k := ⟨(m (nw 68720001136)).toNat, by omega, by rw [ev _ (by omega), ite_eq_right (by omega), ite_eq_left rfl]⟩
  have lg : ∀ j, Lg m j → Lg (lgm m k) j := fun j ⟨i, h1, h2⟩ => ⟨i, by omega, by rw [off _ (by omega) (by omega) (by omega)]; exact h2⟩
  have hc : ∀ j, col N0 ≤ j → j < col NE → lgm m k (nw j) = m (nw j) := fun j h1 h2 => by rw [cn] at h1 h2; exact off' j (by omega) (by omega)
  have hB := h.rows.hB
  refine ⟨⟨hP _ _ _ h.old fun k hk hn' => off' k hk fun c => hn' (by unfold OwnK; omega), h.perm, h.rows.frame (Atoms.Ext.refl _) fun k h1 h2 => off' k (by omega) (by omega),
      by rw [off' _ (by decide) (by omega)]; exact h.nk, by rw [off' _ (by decide) (by omega)]; exact h.nn, ⟨fun i x hi => ?_, fun i h1 h2 h16 h3 => ?_⟩,
      h.hk.congr (Nat.le_refl _) (by decide) (off' _ (by decide) (by omega)) fun j h1 h2 => off' j (by omega) (by omega),
      h.hn.congr (Nat.le_refl _) (by decide) (off' _ (by decide) (by omega)) fun j h1 h2 => off' j (by omega) (by omega),
      h.walks.congr (off' _ (by decide) (by omega)) fun j h1 h2 => off' j (by omega) (by omega),
      h.facts.congr hC fun k hk => by unfold TbW at hk; exact off' k (by omega) (by omega),
      h.opn.congr h.rows (off' _ (by decide) (by omega)) (fun j h1 h2 => off' j (by omega) (by omega)) hc,
      ⟨by omega, fun i hi => ?_⟩, h.gch.congr fun k h1 h2 => off' k (by omega) (by omega), h.lch.congr fun k h1 h2 => off' k (by omega) (by omega), h.rwm.congr h.rows hc, h.sld.congr fun k h1 h2 => off' k (by omega) (by omega)⟩,
    Stq.of_eq h fun j h1 h2 => ?_, lgk⟩
  · have hr := h.rows.Rng hi
    exact (h.cells.at_ i x hi).congr lg (rd_col hc hr (o := 0) (.inl rfl)) (rd_col hc hr (.inr (.inl rfl))) (rd_col hc hr (.inr (.inr (.inl rfl)))) (rd_col hc hr (.inr (.inr (.inr rfl))))
  · rw [hc _ (by rw [cn, cn]; omega) (by rw [cn, cn]; omega), hc _ (by rw [cn, cn]; omega) (by rw [cn, cn]; omega)]; exact h.cells.zero i h1 h2 h16 h3
  · by_cases c : i = (m (nw 68720001136)).toNat
    · subst c; exact ⟨k, by rw [ev _ (by omega), ite_eq_right (by omega), ite_eq_left rfl], k4, k1, k2⟩
    · rw [off _ (by omega) (by omega) (by omega)]; exact h.log.at_ i (by omega)
  · rw [cn, cn] at h2; unfold Par at h2; exact off' j h1 (by omega)
end

section
variable {σ : Type} {p : Pm} {X : MlS → W → St σ → Prop}

/-- **`sc_keep`** (`a2` is a term that is not permanent, if `w` names such a one). -/
theorem sc_keep_wp (hY : Hyp p X) {s : St σ} {g : Gs} (h : Inv p s.mem g) (hf : DropOk s.ffi relName) {n o w a2 : Nat} {e : Expr} (hn : g.D n = some e) (hw : Wrt p.env g.D e o w) (hnv : o = 4 → isVar e = false) (hcl : o ≠ 4 → NM.rng e = 0) (ha : a2 < 2 ^ 32) (hb : Big o w → N1 ≤ a2) :
    wp (Nm.l_sc_keep p.C (nw (col n + o)) (nw n) (nw a2) (nw w)) (fun _ s' => Inv p s'.mem g ∧ Stq s.mem s'.mem g g ∧ s'.ffi = s.ffi) X s := by
  have hC := hY.dm
  have hr := (h.rows.Rng hn).ad; have hr' := h.rows.Rng hn; unfold Rng at hr'
  have n0 := h.rows.ne0 hn
  have ho := hw.ho
  have cn : ∀ j, col j = 246960621568 + j := fun _ => rfl
  have z1 : (4026531840 : W) ≤ nw a2 ↔ N1 ≤ a2 := nw_le (a := N1) (by omega) (by omega)
  have z2 : nw n < (4026531840 : W) ↔ n < N1 := nw_lt (b := N1) (by omega) (by omega)
  have fin : ∀ s1 : St σ, Inv p s1.mem g → Stq s.mem s1.mem g g → s1.ffi = s.ffi → (n < N1 → Big o w → Lg s1.mem (col n + o)) →
      wp (PM.upd (fun x_1 => st32 p.C x_1 (nw (col n + o)) (nw w)) (PM.pure (SR.retv 0))) (retQ fun _ s' => Inv p s'.mem g ∧ Stq s.mem s'.mem g g ∧ s'.ffi = s.ffi) X s1 := fun s1 h1 h2 h3 h4 => by
    have := h1.put hY.fr hC hn hw hnv hcl fun a b _ => h4 a b
    exact wp_upd (st32_w hC _ (by rw [cn]; omega) (by rw [cn]; omega) (by rw [cn]; omega)) (wp_pure ⟨this.1, h2.trans this.2, h3⟩)
  have hlog := h.log.len
  show wp (PM.retS _) _ X s
  refine wp_retS (wp_seqS ?_)
  by_cases c : N1 ≤ a2 ∧ n < N1
  · rw [ite_eq_left (z1.2 c.1), ite_eq_left (z2.2 c.2)]
    refine wp_neg (by decide) ?_
    have e0 : ld64 p.C s.mem 68720001136 = some (nw (s.mem (nw 68720001136)).toNat) := by rw [nw_self]; exact ld64_nw hC (k := 68720001136) (by decide) (by decide) (by decide)
    refine wp_ev e0 (wp_ite (fun _ => wp_throw (hY.ex _ _ g h hf)) fun c1 => ?_)
    have c2 : (s.mem (nw 68720001136)).toNat < 67108864 := by
      have := mt (nw_le (a := 67108864) (b := (s.mem (nw 68720001136)).toNat) (by omega) (by omega)).2 c1; omega
    obtain ⟨i1, i2, i3⟩ := h.logged hY.fr hC (k := col n + o) c2 (by rw [cn]; omega) (by rw [cn, cn]; omega) (by rw [cn, cn]; omega)
    rw [nw_shl (by omega), show (246960619520 : W) = nw 246960619520 from rfl, nw_add, show (1 : W) = nw 1 from rfl, nw_add]
    refine wp_upd (st64_nw hC _ (by omega) (by omega) (by omega)) (wp_upd (st64_nw hC (k := 68720001136) _ (by decide) (by decide) (by decide)) (wp_pure ?_))
    exact fin _ i1 i2 rfl fun _ _ => i3
  · refine wp_pos ?_ (wp_pure (fin s h (Stq.refl _ _) rfl fun h1 h2 => absurd ⟨hb h2, h1⟩ c))
    by_cases c1 : N1 ≤ a2
    · rw [ite_eq_left (z1.2 c1), ite_eq_right (mt z2.1 fun c2 => c ⟨c1, c2⟩)]; rfl
    · rw [ite_eq_right (mt z1.1 c1)]; split <;> rfl
end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.sc_keep_wp
