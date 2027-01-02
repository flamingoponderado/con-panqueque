import ConPanqueque.Lift.Checker.ShMkT
import ConPanqueque.Lift.Checker.LvlNames

/-!
# the functions that make a term

**`sc_mka_wp`** and **`sc_mk_wp`**: an application and any other term, wherever its parts live; the corollaries give them for each kind of term.
**`Svc`**: what the core asks of the functions of the old program.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

/-- The parts of a term that are terms are below `n`. -/
def Chl (t a b c n : Nat) : Prop := (4 ≤ t → t ≤ 7 → a < n ∧ b < n) ∧ (t = 7 → c < n) ∧ (t = 12 ∨ t = 14 → b < n)

/-- They are numbers of permanent terms; `B` is the next one. -/
def Chp (B t a b c : Nat) : Prop := (4 ≤ t → t ≤ 7 → (N0 < a ∧ a % 16 = 0) ∧ N0 < b ∧ b % 16 = 0) ∧ (t = 7 → N0 < c ∧ c % 16 = 0) ∧ (t = 12 → N0 < b ∧ b % 16 = 0) ∧ Chl t a b c B

section
variable {σ : Type}

/-- **What a function of the old program leaves**: the invariant, maybe with more atoms; nothing of the core's changed. -/
def Nx {σ : Type} (p : Pm) (s : St σ) (g : Gs) (Q : Gs → W → Prop) (w : W) (s' : St σ) : Prop := ∃ g', Inv p s'.mem g' ∧ Stq s.mem s'.mem g g' ∧ SameF s.ffi s'.ffi ∧ Q g' w

/-- **A step that may use the scratch stack above the top**; the parameters are as they were. -/
structure Stu (m m' : W → W) (g g' : Gs) : Prop extends Stp m m' g g' where
  par : ∀ k, Par k → m' (nw k) = m (nw k)

theorem Stw.stu {m m' : W → W} {g g' : Gs} (h : Stw m m' g g') : Stu m m' g g' := ⟨h.toStp, h.par⟩
theorem Stu.refl (m : W → W) (g : Gs) : Stu m m g g := (Stw.refl m g).stu
theorem Stu.trans {m m' m'' : W → W} {g g' g'' : Gs} (h : Stu m m' g g') (h' : Stu m' m'' g' g'') : Stu m m'' g g'' := ⟨h.toStp.trans h'.toStp, fun k hk => (h'.par k hk).trans (h.par k hk)⟩

/-- **What `lsinst` leaves**: it puts its list together above the top of the scratch stack. -/
def Nu {σ : Type} (p : Pm) (s : St σ) (g : Gs) (Q : Gs → W → Prop) (w : W) (s' : St σ) : Prop := ∃ g', Inv p s'.mem g' ∧ Stu s.mem s'.mem g g' ∧ SameF s.ffi s'.ffi ∧ Q g' w

/-- **The top of the scratch stack is in order.** -/
def Tp (m : W → W) : Prop := ssp m % 8 = 0 ∧ 143881404416 ≤ ssp m ∧ ssp m ≤ 148176367616
theorem Tp.of {m m' : W → W} (h : Tp m) (e : m' (nw 68719477760) = m (nw 68719477760)) : Tp m' := by unfold Tp ssp at *; rw [e]; exact h

/-- **What the core asks of the old program.** -/
structure Svc (σ : Type) (p : Pm) : Prop where
  /-- the stores of levels -/
  ok : ∀ m g, Inv p m g → g.A.OK ∧ g.A.nl ≤ 2 ^ 28 ∧ g.A.nls ≤ 2 ^ 28 ∧ g.A.nin ≤ 2 ^ 27
  /-- `linst` -/
  li : ∀ (X : MlS → W → St σ → Prop) (s : St σ) (g : Gs) (l i : Nat), Hyp p X → Inv p s.mem g → DropOk s.ffi relName → l < g.A.nl → i < g.A.nin →
    wp (Nm.l_linst p.C (nw l) (nw i)) (Nx p s g fun g' w => ∃ j, w = nw j ∧ j < g'.A.nl ∧ g'.A.lvl j = (g.A.lvl l).subst (g.A.inst i).ps (g.A.inst i).us) X s
  /-- `lsinst` -/
  ls : ∀ (X : MlS → W → St σ → Prop) (s : St σ) (g : Gs) (l i : Nat), Hyp p X → Inv p s.mem g → Tp s.mem → DropOk s.ffi relName → l < g.A.nls → i < g.A.nin →
    wp (Nm.l_lsinst p.C (nw l) (nw i)) (Nu p s g fun g' w => ∃ j, w = nw j ∧ j < g'.A.nls ∧ g'.A.lvls j = (g.A.lvls l).map fun x => x.subst (g.A.inst i).ps (g.A.inst i).us) X s
  /-- `nd_get`: 0, or the number of the permanent term with this row (without the head, for an application) -/
  nd : ∀ (X : MlS → W → St σ → Prop) (s : St σ) (g : Gs) (t a b c : Nat), Inv p s.mem g → t < 13 → a < 2 ^ 32 → b < 2 ^ 32 → c < 2 ^ 32 → Chp p.B t a b c →
    wp (Nm.l_nd_get p.C (nw t) (nw a) (nw b) (nw c)) (fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ (w = 0 ∨ ∃ r, w = nw r ∧ N0 < r ∧ r < p.B ∧ r % 16 = 0 ∧ s.mem (nw r) = nw (a + 2 ^ 32 * b) ∧
      (t = 4 → ld8 p.C s.mem (nw (r + 12)) = some (nw 4)) ∧ (t ≠ 4 → s.mem (nw (r + 8)) &&& nw 1099511627775 = nw (c + 2 ^ 32 * t)))) X s
  /-- the rows of the levels -/
  lr : ∀ m g, Inv p m g → Lvl.LvRep p.C m g.A
  /-- `lv_mk` -/
  lv : ∀ (X : MlS → W → St σ → Prop) (s : St σ) (g : Gs) (t x y : Nat) (L : Level), Hyp p X → Inv p s.mem g → DropOk s.ffi relName → Lvl.LvDen g.A g.A.nl t x y L →
    wp (Nm.l_lv_mk p.C (nw t) (nw x) (nw y)) (Nx p s g fun g' w => ∃ j, w = nw j ∧ j < g'.A.nl ∧ g'.A.lvl j = L) X s
  /-- `lv_never_zero` -/
  nz : ∀ (X : MlS → W → St σ → Prop) (s : St σ) (g : Gs) (l : Nat), Inv p s.mem g → l < g.A.nl →
    wp (Nm.l_lv_never_zero p.C (nw l)) (fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ (w = 0 ↔ (g.A.lvl l).isNeverZero = false)) X s
  /-- `lv_eq` -/
  le : ∀ (X : MlS → W → St σ → Prop) (s : St σ) (g : Gs) (x y : Nat), Hyp p X → Inv p s.mem g → DropOk s.ffi relName → x < g.A.nl → y < g.A.nl →
    wp (Nm.l_lv_eq p.C (nw x) (nw y)) (Nx p s g fun _ w => w ≠ 0 → Level.isEquiv (g.A.lvl x) (g.A.lvl y) = true) X s
  /-- `lvs_eq` -/
  les : ∀ (X : MlS → W → St σ → Prop) (s : St σ) (g : Gs) (x y : Nat), Hyp p X → Inv p s.mem g → DropOk s.ffi relName → x < g.A.nls → y < g.A.nls →
    wp (Nm.l_lvs_eq p.C (nw x) (nw y)) (Nx p s g fun _ w => w ≠ 0 → Level.isEquivList (g.A.lvls x) (g.A.lvls y) = true) X s
  /-- `inst_mk` -/
  im : ∀ (X : MlS → W → St σ → Prop) (s : St σ) (g : Gs) (q u : Nat) (ps : List Name), Hyp p X → Inv p s.mem g → DropOk s.ffi relName → Lvl.NmL p.C s.mem g.A q ps → u < g.A.nls →
    wp (Nm.l_inst_mk p.C (nw q) (nw u)) (Nx p s g fun g' w => ∃ i, w = nw i ∧ i < g'.A.nin ∧ g'.A.inst i = NM.Inst.mk' ps (g.A.lvls u)) X s
  /-- `ll_mk`, of levels in the scratch stack -/
  ll : ∀ (X : MlS → W → St σ → Prop) (s : St σ) (g : Gs) (b : Nat) (l : List Nat), Hyp p X → Inv p s.mem g → DropOk s.ffi relName → l.length < 2 ^ 28 → b % 4 = 0 → 143881404416 ≤ b → b + 4 * l.length ≤ 148176371712 →
    (∀ j x, l[j]? = some x → rd s.mem (b + 4 * j) = x ∧ x < g.A.nl) →
    wp (Nm.l_ll_mk p.C (nw b) (nw l.length) 0) (Nx p s g fun g' w => ∃ r, w = nw r ∧ r < g'.A.nls ∧ g'.A.lvls r = l.map g.A.lvl) X s

section
variable {p : Pm} {m : W → W} {g : Gs}

theorem Inv.lt_sn (h : Inv p m g) {a : Nat} {e : Expr} (ha : g.D a = some e) : N0 < a ∧ a < g.sn ∧ (a < N3 → a < g.sk) ∧ (a < N1 → a < p.B) ∧ a ≠ N3 := by
  have h1 := h.rows.hB; have h2 := h.rows.hk; have h3 := h.rows.hn
  rcases h.rows.rng a e ha with r | r | r <;> omega

theorem Inv.ne_N1 (h : Inv p m g) {a : Nat} {e : Expr} (ha : g.D a = some e) : a ≠ N1 := by
  have h1 := h.rows.hB; have h2 := h.rows.hk; have h3 := h.rows.hn
  rcases h.rows.rng a e ha with r | r | r <;> omega

/-- A permanent row with parts that are read is a term. -/
theorem Inv.some1 (h : Inv p m g) {n t a b c : Nat} (h1 : N0 < n) (h2 : n < p.B) (h0 : n % 16 = 0) (hr : ¬ Nrd g.D t a b c) (q : ∀ a' b' c' t' fl rg, Rw m n a' b' c' t' fl rg → t' = t ∧ a' = a ∧ b' = b ∧ (t ≠ 4 → c' = c)) : ∃ e, g.D n = some e := by
  rcases h.rows.all1 n h1 h2 h0 with r | ⟨a', b', c', t', fl, rg, w, r⟩
  · exact Option.ne_none_iff_exists'.mp r
  · obtain ⟨rfl, rfl, rfl, qc⟩ := q _ _ _ _ _ _ w
    refine absurd ?_ hr
    rcases r with r | r | ⟨r, r'⟩ | r
    · exact .inl r
    · exact .inr (.inl r)
    · subst r; rw [qc (by decide)] at r'; exact .inr (.inr (.inl ⟨rfl, r'⟩))
    · exact .inr (.inr (.inr r))

theorem Inv.hitS (h : Inv p m g) {n t a b c : Nat} (h1 : N0 < n) (h2 : n < p.B) (h0 : n % 16 = 0) (hr : ¬ Nrd g.D t a b c) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32) (ht : t < 2 ^ 8)
    (q3 : m (nw n) = nw (a + 2 ^ 32 * b)) (q4 : m (nw (n + 8)) &&& nw 1099511627775 = nw (c + 2 ^ 32 * t)) : ∃ e, g.D n = some e := h.some1 h1 h2 h0 hr fun a' b' c' t' fl' rg' r3 => by
  have := r3.a; have := r3.b; have := r3.c; have := r3.t; have := r3.rg; have := r3.fl
  rw [nw_eq r3.w1] at q3
  obtain ⟨rfl, rfl⟩ := pair_inj r3.a r3.b ha hb q3
  rw [nw_eq r3.w2] at q4
  have q4 := (nw_and (k := 40) (by omega)).symm.trans q4
  rw [show (c' + 2 ^ 32 * t' + 2 ^ 40 * fl' + 2 ^ 48 * rg') % 2 ^ 40 = c' + 2 ^ 32 * t' by omega] at q4
  obtain ⟨rfl, rfl⟩ := pair_inj r3.c (by omega) hc (by omega) q4
  exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

theorem Inv.hitAS (hC : Dm p.C) (h : Inv p m g) {n a b : Nat} (h1 : N0 < n) (h2 : n < p.B) (h0 : n % 16 = 0) (hr : ¬ Nrd g.D 4 a b 0) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (q3 : m (nw n) = nw (a + 2 ^ 32 * b)) (q4 : ld8 p.C m (nw (n + 12)) = some (nw 4)) : ∃ e, g.D n = some e := h.some1 h1 h2 h0 hr fun a' b' c' t' fl' rg' r3 => by
  have hB := h.rows.hB
  have hr : Rng n := by unfold Rng; omega
  have k2 := r3.rdT hC hr
  rw [show (12 : W) = nw 12 from rfl, nw_add] at k2
  rw [nw_eq r3.w1] at q3
  obtain ⟨rfl, rfl⟩ := pair_inj r3.a r3.b ha hb q3
  exact ⟨((nw_iff (by omega) (by have := r3.t; omega)).1 (Option.some.inj (q4.symm.trans k2))).symm, rfl, rfl, fun c => absurd rfl c⟩

/-- A row that has these parts is this term. -/
theorem Inv.hit (h : Inv p m g) {n t a b c : Nat} {E : Nat → Expr} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32) (ht : t < 2 ^ 8) (hu : ∀ n e, Rd g.D g.A n t a b c e → e = E n) {e : Expr} (hn : g.D n = some e)
    (q3 : m (nw n) = nw (a + 2 ^ 32 * b)) (q4 : m (nw (n + 8)) &&& nw 1099511627775 = nw (c + 2 ^ 32 * t)) : g.D n = some (E n) := by
  obtain ⟨a', b', c', t', fl', rg', r3, r4, -⟩ := h.rows.row n e hn
  have := r3.a; have := r3.b; have := r3.c; have := r3.t; have := r3.rg; have := r3.fl
  rw [nw_eq r3.w1] at q3
  obtain ⟨rfl, rfl⟩ := pair_inj r3.a r3.b ha hb q3
  rw [nw_eq r3.w2] at q4
  have q4 := (nw_and (k := 40) (by omega)).symm.trans q4
  rw [show (c' + 2 ^ 32 * t' + 2 ^ 40 * fl' + 2 ^ 48 * rg') % 2 ^ 40 = c' + 2 ^ 32 * t' by omega] at q4
  obtain ⟨rfl, rfl⟩ := pair_inj r3.c (by omega) hc (by omega) q4
  rw [hn, hu _ _ r4]

theorem Inv.hitA (hC : Dm p.C) (h : Inv p m g) {n a b : Nat} {F Y e : Expr} (ha : g.D a = some F) (hb : g.D b = some Y) (hn : g.D n = some e)
    (q3 : m (nw n) = nw (a + 2 ^ 32 * b)) (q4 : ld8 p.C m (nw (n + 12)) = some (nw 4)) : g.D n = some (.app F Y) := by
  obtain ⟨a', b', c', t', fl', rg', r3, r4, -⟩ := h.rows.row n e hn
  have hr := h.rows.Rng hn
  have ra := (h.rows.Rng ha).ad; have rb := (h.rows.Rng hb).ad
  have k2 := r3.rdT hC hr
  rw [show (12 : W) = nw 12 from rfl, nw_add] at k2
  rw [nw_eq r3.w1] at q3
  obtain ⟨rfl, rfl⟩ := pair_inj r3.a r3.b ra.1 rb.1 q3
  obtain rfl := (nw_iff (by omega) (by have := r3.t; omega)).1 (Option.some.inj (q4.symm.trans k2))
  rw [hn, r4.app_inv ha hb]

/-- Which terms have a free variable. -/
theorem Inv.fvR (h : Inv p m g) {n t a b c : Nat} {e : Expr} (hr : Rd g.D g.A n t a b c e) :
    e.hasFvar = true ↔ t = 14 ∨ (4 ≤ t ∧ t ≤ 7 ∧ (N3 < a ∨ N3 < b)) ∨ (t = 7 ∧ N3 < c) ∨ (t = 12 ∧ N3 < b) := by
  have f := h.rows.fv
  cases hr with
  | app h1 h2 _ _ _ _ | lam h1 h2 _ _ | pi h1 h2 _ _ => simp only [Expr.hasFvar, Bool.or_eq_true, ← f _ _ h1, ← f _ _ h2]; omega
  | letE h1 h2 h3 _ _ _ => simp only [Expr.hasFvar, Bool.or_eq_true, ← f _ _ h1, ← f _ _ h2, ← f _ _ h3, true_and]; omega
  | proj _ h1 _ => simp only [Expr.hasFvar, ← f _ _ h1, true_and]; omega
  | fvar => simp [Expr.hasFvar]
  | _ => simp [Expr.hasFvar]
end

theorem tag47 {t : Nat} (ht : t < 64) : (1 : W) <<< BitVec.toNat (nw t) &&& 240 = 0 ↔ ¬ (4 ≤ t ∧ t ≤ 7) := by
  rw [nw64 (by omega)]
  have m : ∀ i : Fin 64, (1 : W) <<< i.val &&& 240 = 0 ↔ ¬ (4 ≤ i.val ∧ i.val ≤ 7) := by decide
  exact m ⟨t, ht⟩

/-! ## The last closed terms -/

/-- A slot is given a term. -/
theorem Inv.front {p : Pm} {m : W → W} {g : Gs} (hP : Fr p.P) (hC : Dm p.C) (h : Inv p m g) {j r : Nat} {e : Expr} (hj : j < 16384) (hr : g.D r = some e) (hv : ¬ e.hasFvar = true) :
    Inv p (w32 m (240518168576 + 4 * j) (nw r)) g ∧ Stq m (w32 m (240518168576 + 4 * j) (nw r)) g g := by
  have r1 := (h.rows.Rng hr).ad.1
  have o : ∀ k, k < 2 ^ 64 → ¬ (240518168576 ≤ k ∧ k < 240518692864) → w32 m (240518168576 + 4 * j) (nw r) (nw k) = m (nw k) := fun k k1 k2 => w32_ne _ (by omega) k1 (by omega)
  refine ⟨h.hash hP hC (fun k k1 k2 => o k k1 (by unfold HsW at k2; omega)) (h.hk.congr (Nat.le_refl _) (by decide) (o _ (by decide) (by decide)) fun k h1 h2 => o k (by omega) (by omega))
    (h.hn.congr (Nat.le_refl _) (by decide) (o _ (by decide) (by decide)) fun k h1 h2 => o k (by omega) (by omega)) ⟨fun i hi => ?_⟩ (h.lch.congr fun k h1 h2 => o k (by omega) (by omega)),
    Stq.of_eq h fun k k1 k2 => o k k1 (by unfold Par col at k2; omega)⟩
  by_cases c : i = j
  · subst c; rw [rd_self _ (by omega), nw64 (by omega), Nat.mod_eq_of_lt (by omega)]; exact .inr ⟨e, hr, by have := mt (h.rows.fv _ _ hr).1 hv; have := (h.lt_sn hr).2.2.2.2; omega⟩
  · rw [rd_ne _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.gch.at_ i hi

/-- The answer is remembered. -/
theorem MkN.front {p : Pm} (hP : Fr p.P) (hC : Dm p.C) {g : Gs} {s s' z : St σ} {E : Nat → Expr} {w : W} {j : Nat} (hj : j < 16384) (hv : ∀ n, ¬ (E n).hasFvar = true) (h : MkN p s g E w s') (hz : z.mem = w32 s'.mem (240518168576 + 4 * j) w) (hf : z.ffi = s'.ffi) : MkN p s g E w z := by
  obtain ⟨g', n, rfl, h2, h3, h4, h5⟩ := h
  obtain ⟨i1, i2⟩ := h3.front hP hC hj h2 (hv n)
  exact ⟨g', n, rfl, h2, by rw [hz]; exact i1, by rw [hz]; exact h4.trans i2, hf.trans h5⟩

/-! ## An application -/

theorem sc_mka_wp {p : Pm} {X : MlS → W → St σ → Prop} (hY : Hyp p X) (hS : Svc σ p) {g : Gs} {s : St σ} (h : Inv p s.mem g) (hf : DropOk s.ffi relName) {a b : Nat} {F Y : Expr} (ha : g.D a = some F) (hb : g.D b = some Y) :
    wp (Nm.l_sc_mka p.C (nw a) (nw b)) (Mk p s g (.app F Y)) X s := by
  have hC := hY.dm
  have ra := (h.rows.Rng ha).ad; have rb := (h.rows.Rng hb).ad
  have la := h.lt_sn ha; have lb := h.lt_sn hb
  have fa := h.rows.fv _ _ ha; have fb := h.rows.fv _ _ hb
  have r0 := h.rows.hB; have r1 := h.rows.hk; have r2 := h.rows.hn
  have hfv : (Expr.app F Y).hasFvar = true ↔ N3 < a ∨ N3 < b := by simp only [Expr.hasFvar, Bool.or_eq_true, ← fa, ← fb]
  show wp (Nm.s_sc_mka p.C (nw a) (nw b)).1 _ _ _
  dsimp only [Nm.s_sc_mka]
  refine wp_retS (wp_seqM (fun vs s' => vs = [nw (max a b), nw a, nw b] ∧ s = s') ?_ ?_)
  · refine wp_ite (fun q => wp_pure ⟨?_, rfl⟩) fun q => wp_pure ⟨?_, rfl⟩
    · have q := (nw_lt (by omega) (by omega)).1 q; rw [Nat.max_eq_right (by omega)]
    · rw [nw_lt (by omega) (by omega)] at q; rw [Nat.max_eq_left (by omega)]
  rintro _ _ ⟨rfl, rfl⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  generalize hmx : max a b = mx
  have big : ∀ {k : Nat}, k < 2 ^ 32 → ((nw k ≤ nw mx ↔ k ≤ mx) ∧ (nw mx < nw k ↔ mx < k)) := fun hk => ⟨nw_le (by omega) (by omega), nw_lt (by omega) (by omega)⟩
  refine wp_ite (fun q => ?_) fun q => ?_
  · have q := ((big (k := N3) (by decide)).1).1 q
    refine wp_call ?_
    rw [sn_app_eq]
    exact (app_wp (s := s.dec) hY (.inr ⟨rfl, rfl⟩) h hf ha hb la.2.1 lb.2.1 (by simp only [kN]; omega) (by rw [hfv]; exact ⟨fun _ => by omega, fun _ => rfl⟩)).imp (fun _ _ x => wp_pure x) fun _ _ _ x => wp_throw x
  have q : ¬ N3 ≤ mx := fun c => q (((big (k := N3) (by decide)).1).2 c)
  rw [pair_or ra.1 rb.1, show BitVec.toNat (64 - 14 : W) = 64 - 14 from rfl]
  generalize hk0 : nw (a + 2 ^ 32 * b) = k0
  generalize k0 * 11400714819323198485 = hs
  obtain ⟨j, hj, ej⟩ := slot_ix 240518168576 (by decide) hs (bits := 14) (by decide) (by decide)
  rw [show (240518168576 : W) = nw 240518168576 from rfl, ej]
  refine wp_ev (ld32_rd hC (by omega) (by omega) (by omega)) (wp_popS (wp_seqI (fun vs s' => vs = [nw (240518168576 + 4 * j), k0, nw mx, nw a, nw b] ∧ s = s') ?_ ?_))
  · refine wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun h0 => ?_
    obtain ⟨e, he, -⟩ := (h.gch.at_ j hj).resolve_left fun c => h0 (by rw [c]; rfl)
    generalize rd s.mem (240518168576 + 4 * j) = n at he
    have rn := (h.rows.Rng he).ad
    rw [show (12 : W) = nw 12 from rfl, nw_add]
    refine wp_ev (ld64_nw hC (by omega) (by omega) (by omega)) (wp_ite (fun q1 => ?_) fun _ => wp_pure ⟨rfl, rfl⟩)
    obtain ⟨v8, hv8⟩ : ∃ v, ld8 p.C s.mem (nw (n + 12)) = some v := ⟨_, ld8_nw hC (by omega) (by omega)⟩
    refine wp_ev hv8 (wp_ite (fun q2 => wp_pure ?_) fun _ => wp_pure ⟨rfl, rfl⟩)
    exact MkN.same h (h.hitA hC ha hb he (q1.trans hk0.symm) (by rw [hv8, q2]; rfl)) rfl rfl
  rintro _ _ ⟨rfl, rfl⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  refine wp_popS (wp_seqM (fun vs s' => ∃ w, vs = [w, nw (240518168576 + 4 * j), k0, nw mx, nw a, nw b] ∧ Mk p s g (.app F Y) w s') ?_ ?_)
  · have hv : kK = kN ↔ (Expr.app F Y).hasFvar = true := by rw [hfv]; exact ⟨fun c => absurd c (by decide), fun c => by omega⟩
    refine wp_ite (fun q' => ?_) fun q' => ?_
    · have q' := ((big (k := N1) (by decide)).2).1 q'
      refine wp_seqM (fun vs s' => ∃ w, vs = [w, nw (240518168576 + 4 * j), k0, nw mx, nw a, nw b] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ (w = 0 ∨ Mk p s g (.app F Y) w s')) ?_ ?_
      · refine wp_call ((hS.nd _ s.dec g 4 a b 0 h (by decide) ra.1 rb.1 (by decide) ⟨fun _ _ => ⟨⟨la.1, h.rows.al.1 _ _ ha⟩, lb.1, h.rows.al.1 _ _ hb⟩, fun c => absurd c (by decide), fun c => absurd c (by decide), fun _ _ => by have := la.2.2.2.1; have := lb.2.2.2.1; omega, fun c => absurd c (by decide), fun c => absurd c (by decide)⟩).imp ?_ fun _ _ _ x => wp_throw x)
        rintro w s' ⟨e1, e2, e3⟩
        refine wp_pure ⟨w, rfl, e1, e2, e3.imp id ?_⟩
        rintro ⟨r, rfl, k1, k2, k0, k3, k4, -⟩
        obtain ⟨e, he⟩ := h.hitAS hC k1 k2 k0 (by unfold Nrd; rw [ha, hb]; simp) ra.1 rb.1 k3 (k4 rfl)
        exact MkN.same h (h.hitA hC ha hb he k3 (k4 rfl)) e1 e2
      rintro _ ⟨m', c', f'⟩ ⟨w, rfl, e1, e2, e3⟩
      obtain rfl : m' = s.mem := e1
      obtain rfl : f' = s.ffi := e2
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero]
      refine wp_ite (fun _ => wp_call ?_) fun h0 => wp_pure ⟨w, rfl, e3.resolve_left h0⟩
      rw [sk_appt_eq, ← hk0]
      exact (apt_wp (s := (St.mk s.mem c' s.ffi).dec) hY (.inl ⟨rfl, rfl⟩) h hf ha hb (la.2.2.1 (by omega)) (lb.2.2.1 (by omega)) hv).imp (fun w _ x => wp_pure ⟨w, rfl, x⟩) fun _ _ _ x => wp_throw x
    · have q' : ¬ mx < N1 := fun c => q' (((big (k := N1) (by decide)).2).2 c)
      have na := h.ne_N1 ha; have nb := h.ne_N1 hb
      refine wp_call ?_
      rw [sk_app_eq]
      exact (app_wp (s := s.dec) hY (.inl ⟨rfl, rfl⟩) h hf ha hb (la.2.2.1 (by omega)) (lb.2.2.1 (by omega)) (by simp only [kK]; omega) hv).imp (fun w _ x => wp_pure ⟨w, rfl, x⟩) fun _ _ _ x => wp_throw x
  rintro _ s' ⟨w, rfl, x⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  exact wp_upd (st32_w hC _ (by omega) (by omega) (by omega)) (wp_pure (MkN.front hY.fr hC hj (fun _ c => by have := hfv.1 c; omega) x rfl rfl))

/-! ## Any other term -/

set_option maxHeartbeats 1000000 in
theorem sc_mk_wp {p : Pm} {X : MlS → W → St σ → Prop} (hY : Hyp p X) (hS : Svc σ p) {g : Gs} {s : St σ} (h : Inv p s.mem g) (hf : DropOk s.ffi relName) {t a b c : Nat} {E : Nat → Expr} (hE : t ≠ 14 → ∀ n, E n = E 0)
    (ht : t < 13 ∨ t = 14) (h4 : t ≠ 4) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32)
    (hr : ∀ n, Chl t a b c n → Rd g.D g.A n t a b c (E n)) (hn : Chl t a b c NE) (hu : ∀ n e, Rd g.D g.A n t a b c e → e = E n) :
    wp (Nm.l_sc_mk p.C (nw t) (nw a) (nw b) (nw c)) (MkN p s g E) X s := by
  have hC := hY.dm
  have r0 := h.rows.hB; have r1 := h.rows.hk; have r2 := h.rows.hn
  -- the parts are terms
  have hp : (4 ≤ t → t ≤ 7 → (∃ e, g.D a = some e) ∧ ∃ e, g.D b = some e) ∧ (t = 7 → ∃ e, g.D c = some e) ∧ (t = 12 ∨ t = 14 → ∃ e, g.D b = some e) := by
    have := hr _ hn
    generalize E NE = e0 at this
    cases this with
    | app h1 h2 | lam h1 h2 | pi h1 h2 => exact ⟨fun _ _ => ⟨⟨_, h1⟩, _, h2⟩, fun c => absurd c (by decide), fun c => absurd c (by decide)⟩
    | letE h1 h2 h3 => exact ⟨fun _ _ => ⟨⟨_, h1⟩, _, h2⟩, fun _ => ⟨_, h3⟩, fun c => absurd c (by decide)⟩
    | proj _ h1 | fvar h1 => exact ⟨fun _ c => absurd c (by decide), fun c => absurd c (by decide), fun _ => ⟨_, h1⟩⟩
    | _ => exact ⟨fun c d => by omega, fun c => by omega, fun c => by omega⟩
  have lt : ∀ {k}, (∃ e, g.D k = some e) → N0 < k ∧ k < g.sn ∧ (k < N3 → k < g.sk) ∧ (k < N1 → k < p.B) ∧ k ≠ N3 := fun ⟨e, he⟩ => h.lt_sn he
  have al : ∀ {k}, (∃ e, g.D k = some e) → k % 16 = 0 := fun ⟨e, he⟩ => h.rows.al.1 _ _ he
  have lab : 4 ≤ t → t ≤ 7 → (N0 < a ∧ a < g.sn ∧ (a < N3 → a < g.sk) ∧ (a < N1 → a < p.B) ∧ a ≠ N3) ∧ N0 < b ∧ b < g.sn ∧ (b < N3 → b < g.sk) ∧ (b < N1 → b < p.B) ∧ b ≠ N3 := fun x y => ⟨lt (hp.1 x y).1, lt (hp.1 x y).2⟩
  have lc : t = 7 → N0 < c ∧ c < g.sn ∧ (c < N3 → c < g.sk) ∧ (c < N1 → c < p.B) ∧ c ≠ N3 := fun x => lt (hp.2.1 x)
  have lb : t = 12 ∨ t = 14 → N0 < b ∧ b < g.sn ∧ (b < N3 → b < g.sk) ∧ (b < N1 → b < p.B) ∧ b ≠ N3 := fun x => lt (hp.2.2 x)
  have hsn : Chl t a b c g.sn := ⟨fun x y => ⟨(lab x y).1.2.1, (lab x y).2.2.1⟩, fun x => (lc x).2.1, fun x => (lb x).2.1⟩
  have t8 : t < 2 ^ 8 := by omega
  have goN : ∀ z : St σ, z.mem = s.mem → z.ffi = s.ffi → (E g.sn).hasFvar = true → wp ((Nm.l_sn_mk p.C (nw t) (nw a) (nw b) (nw c)).call (fun w => PM.pure (SR.retv w)) PM.throw) (retQ (MkN p s g E)) X z := by
    rintro ⟨m', c', f'⟩ hz hzf hv
    obtain rfl : m' = s.mem := hz
    obtain rfl : f' = s.ffi := hzf
    refine wp_call ?_
    rw [sn_mk_eq]
    exact (mk_wp (s := (St.mk s.mem c' s.ffi).dec) hY (.inr ⟨rfl, rfl⟩) h hf t8 h4 ha hb hc (hr _ hsn) hu ⟨fun _ => hv, fun _ => rfl⟩).imp (fun _ _ x => wp_pure x) fun _ _ _ x => wp_throw x
  show wp (Nm.s_sc_mk p.C (nw t) (nw a) (nw b) (nw c)).1 _ _ _
  dsimp only [Nm.s_sc_mk]
  have e14 : ∀ {k : Nat}, k < 2 ^ 32 → (nw t = nw k ↔ t = k) := fun hk => nw_iff (by omega) (by omega)
  refine wp_ite (fun q => wp_retS (goN s rfl rfl ((h.fvR (hr _ hsn)).2 (.inl ((e14 (k := 14) (by decide)).1 q))))) fun q => ?_
  have q14 : t ≠ 14 := fun c => q (by rw [c]; rfl)
  refine wp_retS (wp_seqM (fun vs s' => ∃ mx, mx < 2 ^ 32 ∧ vs = [nw mx, nw t, nw a, nw b, nw c] ∧ s = s' ∧ (4 ≤ t → t ≤ 7 → a ≤ mx ∧ b ≤ mx) ∧ (t = 7 → c ≤ mx) ∧ (t = 12 → b ≤ mx) ∧
    (mx = 0 ∨ (4 ≤ t ∧ t ≤ 7 ∧ (mx = a ∨ mx = b)) ∨ (t = 7 ∧ mx = c) ∨ (t = 12 ∧ mx = b))) ?_ ?_)
  · refine wp_ite (fun q => ?_) fun q => ?_
    · have q := (e14 (k := 12) (by decide)).1 q
      exact wp_pure ⟨b, hb, rfl, rfl, by omega, by omega, by omega, by omega⟩
    have q12 : t ≠ 12 := fun c => q (by rw [c]; rfl)
    have hcond := tag47 (t := t) (by omega)
    rw [ite_eq_left (show BitVec.toNat (nw t) < 64 by rw [nw64 (by omega)]; omega)]
    refine wp_ite (fun q => ?_) fun q => ?_
    · have q := hcond.1 q
      exact wp_pure ⟨0, by decide, rfl, rfl, fun x y => absurd ⟨x, y⟩ q, by omega, by omega, .inl rfl⟩
    have q : 4 ≤ t ∧ t ≤ 7 := Classical.not_not.1 fun c => q (hcond.2 c)
    refine wp_seqM (fun vs s' => vs = [nw (max a b), nw t, nw a, nw b, nw c] ∧ s = s') ?_ ?_
    · refine wp_ite (fun q => wp_pure ⟨?_, rfl⟩) fun q => wp_pure ⟨?_, rfl⟩
      · have q := (nw_lt (by omega) (by omega)).1 q; rw [Nat.max_eq_right (by omega)]
      · rw [nw_lt (by omega) (by omega)] at q; rw [Nat.max_eq_left (by omega)]
    rintro _ _ ⟨rfl, rfl⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero]
    generalize hmx : max a b = mx
    refine wp_ite (fun q7 => wp_ite (fun q8 => wp_pure ?_) fun q8 => wp_pure ?_) fun q7 => wp_pure ?_
    · have q7 := (e14 (k := 7) (by decide)).1 q7
      have q8 := (nw_lt (by omega) (by omega)).1 q8
      exact ⟨c, hc, rfl, rfl, by omega, by omega, by omega, by omega⟩
    · have q7 := (e14 (k := 7) (by decide)).1 q7
      rw [nw_lt (by omega) (by omega)] at q8
      exact ⟨mx, by omega, rfl, rfl, by omega, by omega, by omega, by omega⟩
    · have q7 : t ≠ 7 := fun c => q7 (by rw [c]; rfl)
      exact ⟨mx, by omega, rfl, rfl, by omega, by omega, by omega, by omega⟩
  rintro _ _ ⟨mx, m0, rfl, rfl, m1, m2, m3, m4⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  have big : ∀ {k : Nat}, k < 2 ^ 32 → ((nw k ≤ nw mx ↔ k ≤ mx) ∧ (nw mx < nw k ↔ mx < k)) := fun hk => ⟨nw_le (by omega) (by omega), nw_lt (by omega) (by omega)⟩
  refine wp_ite (fun q => ?_) fun q => ?_
  · have q := ((big (k := N3) (by decide)).1).1 q
    refine goN s rfl rfl ((h.fvR (hr _ hsn)).2 ?_)
    rcases m4 with m4 | m4 | m4 | m4
    · omega
    · have := lab m4.1 m4.2.1; omega
    · have := lc m4.1; omega
    · have := lb (.inl m4.1); omega
  have q : ¬ N3 ≤ mx := fun c => q (((big (k := N3) (by decide)).1).2 c)
  have hsk : Chl t a b c g.sk := ⟨fun x y => by have := lab x y; have := m1 x y; omega, fun x => by have := lc x; have := m2 x; omega, fun x => by
    rcases x with x | x
    · have := lb (.inl x); have := m3 x; omega
    · exact absurd x q14⟩
  have hnv : ¬ (E g.sk).hasFvar = true := fun c => by
    rcases (h.fvR (hr _ hsk)).1 c with c | c | c | c
    · exact q14 c
    · have := m1 c.1 c.2.1; omega
    · have := m2 c.1; omega
    · have := m3 c.1; omega
  rw [pair_or ha hb, pair_or hc (by omega), show BitVec.toNat (64 - 14 : W) = 64 - 14 from rfl]
  generalize hk0 : nw (a + 2 ^ 32 * b) = k0
  generalize hk1 : nw (c + 2 ^ 32 * t) = k1
  obtain ⟨j, hj, ej⟩ := slot_ix 240518168576 (by decide) ((k0 ^^^ (k1 - (4 : W) <<< (32 : Nat)) * 14029467366897019727) * 11400714819323198485) (bits := 14) (by decide) (by decide)
  rw [show (240518168576 : W) = nw 240518168576 from rfl, ej]
  refine wp_ev (ld32_rd hC (by omega) (by omega) (by omega)) (wp_popS (wp_seqI (fun vs s' => vs = [nw (240518168576 + 4 * j), k1, k0, nw mx, nw t, nw a, nw b, nw c] ∧ s = s') ?_ ?_))
  · refine wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun h0 => ?_
    obtain ⟨e, he, -⟩ := (h.gch.at_ j hj).resolve_left fun c => h0 (by rw [c]; rfl)
    generalize rd s.mem (240518168576 + 4 * j) = n at he
    have rn := (h.rows.Rng he).ad
    rw [show (8 : W) = nw 8 from rfl, nw_add]
    refine wp_ev (ld64_nw hC (by omega) (by omega) (by omega)) (wp_ite (fun q1 => ?_) fun _ => wp_pure ⟨rfl, rfl⟩)
    refine wp_ev (ld64_nw hC (by omega) (by omega) (by omega)) (wp_ite (fun q2 => wp_pure ?_) fun _ => wp_pure ⟨rfl, rfl⟩)
    exact MkN.same h (h.hit ha hb hc t8 hu he (q1.trans hk0.symm) (q2.trans hk1.symm)) rfl rfl
  rintro _ _ ⟨rfl, rfl⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  refine wp_popS (wp_seqM (fun vs s' => ∃ w, vs = [w, nw (240518168576 + 4 * j), k1, k0, nw mx, nw t, nw a, nw b, nw c] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ (w = 0 ∨ MkN p s g E w s')) ?_ ?_)
  · refine wp_ite (fun q' => ?_) fun _ => wp_pure ⟨0, rfl, rfl, rfl, .inl rfl⟩
    have q' := ((big (k := N1) (by decide)).2).1 q'
    refine wp_call ((hS.nd _ s.dec g t a b c h (by omega) ha hb hc ⟨fun x y => ⟨⟨(lab x y).1.1, al (hp.1 x y).1⟩, (lab x y).2.1, al (hp.1 x y).2⟩, fun x => ⟨(lc x).1, al (hp.2.1 x)⟩, fun x => ⟨(lb (.inl x)).1, al (hp.2.2 (.inl x))⟩, fun x y => by have := m1 x y; have := (lab x y).1.2.2.2.1; have := (lab x y).2.2.2.2.1; omega, fun x => by have := m2 x; have := (lc x).2.2.2.1; omega, fun x => by
      rcases x with x | x
      · have := m3 x; have := (lb (.inl x)).2.2.2.1; omega
      · exact absurd x q14⟩).imp ?_ fun _ _ _ x => wp_throw x)
    rintro w s' ⟨e1, e2, e3⟩
    refine wp_pure ⟨w, rfl, e1, e2, e3.imp id ?_⟩
    rintro ⟨r, rfl, k1, k2, k0', k3, -, k5⟩
    obtain ⟨e, he⟩ := h.hitS k1 k2 k0' (hr _ hsk).nnrd ha hb hc t8 k3 (k5 h4)
    exact MkN.same h (h.hit ha hb hc t8 hu he k3 (k5 h4)) e1 e2
  rintro _ ⟨m', c', f'⟩ ⟨w, rfl, e1, e2, e3⟩
  obtain rfl : m' = s.mem := e1
  obtain rfl : f' = s.ffi := e2
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero]
  refine wp_seqM (fun vs s' => ∃ w, vs = [w, nw (240518168576 + 4 * j), k1, k0, nw mx, nw t, nw a, nw b, nw c] ∧ MkN p s g E w s') ?_ ?_
  · refine wp_ite (fun _ => wp_call ?_) fun h0 => wp_pure ⟨w, rfl, e3.resolve_left h0⟩
    rw [sk_mk_eq]
    exact (mk_wp (s := (St.mk s.mem c' s.ffi).dec) hY (.inl ⟨rfl, rfl⟩) h hf t8 h4 ha hb hc (hr _ hsk) hu ⟨fun c => absurd c (by decide), fun c => absurd c hnv⟩).imp (fun w _ x => wp_pure ⟨w, rfl, x⟩) fun _ _ _ x => wp_throw x
  rintro _ s' ⟨w, rfl, x⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  exact wp_upd (st32_w hC _ (by omega) (by omega) (by omega)) (wp_pure (MkN.front hY.fr hC hj (fun n c => hnv (by rw [hE (by omega) g.sk, ← hE (by omega) n]; exact c)) x rfl rfl))

/-- **A lambda or a product.** -/
theorem sc_mkb_wp {p : Pm} {X : MlS → W → St σ → Prop} (hY : Hyp p X) (hS : Svc σ p) {g : Gs} {s : St σ} (h : Inv p s.mem g) (hf : DropOk s.ffi relName) {t a b : Nat} {E F : Expr} {Y : Expr} (ht : t = 5 ∨ t = 6)
    (ha : g.D a = some E) (hb : g.D b = some F) (hr : ∀ n, Chl t a b 0 n → Rd g.D g.A n t a b 0 Y) (hu : ∀ n e, Rd g.D g.A n t a b 0 e → e = Y) :
    wp (Nm.l_sc_mkb p.C (nw t) (nw a) (nw b)) (Mk p s g Y) X s := by
  have ra := h.rows.Rng ha; have rb := h.rows.Rng hb
  have la := h.lt_sn ha; have lb := h.lt_sn hb
  have r0 := h.rows.hB; have r1 := h.rows.hk; have r2 := h.rows.hn
  have a32 := ra.ad.1; have b32 := rb.ad.1
  show wp (Nm.s_sc_mkb p.C (nw t) (nw a) (nw b)).1 _ _ _
  dsimp only [Nm.s_sc_mkb]
  refine wp_retS (wp_seqM (fun vs s' => vs = [nw (max a b), nw t, nw a, nw b] ∧ s = s') ?_ ?_)
  · refine wp_ite (fun q => wp_pure ⟨?_, rfl⟩) fun q => wp_pure ⟨?_, rfl⟩
    · have q := (nw_lt (by omega) (by omega)).1 q; rw [Nat.max_eq_right (by omega)]
    · rw [nw_lt (by omega) (by omega)] at q; rw [Nat.max_eq_left (by omega)]
  rintro _ _ ⟨rfl, rfl⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  refine wp_ite (fun q => ?_) fun _ => wp_call ?_
  · have q := (nw_le (a := N3) (by decide) (by omega)).1 q
    have hsn : Chl t a b 0 g.sn := ⟨fun _ _ => ⟨la.2.1, lb.2.1⟩, fun c => by omega, fun c => by omega⟩
    refine wp_call ?_
    rw [show (0 : W) = nw 0 from rfl, sn_mk_eq]
    exact (mk_wp (s := s.dec) (E := fun _ => Y) hY (.inr ⟨rfl, rfl⟩) h hf (by omega) (by omega) a32 b32 (by decide) (hr _ hsn) hu ⟨fun _ => (h.fvR (hr _ hsn)).2 (.inr (.inl ⟨by omega, by omega, by omega⟩)), fun _ => rfl⟩).imp (fun _ _ x => wp_pure x) fun _ _ _ x => wp_throw x
  · exact (sc_mk_wp (s := s.dec) (E := fun _ => Y) hY hS h hf (fun _ _ => rfl) (.inl (by omega)) (by omega) a32 b32 (by decide) hr ⟨fun _ _ => ⟨ra.2.1, rb.2.1⟩, fun c => by omega, fun c => by omega⟩ hu).imp (fun _ _ x => wp_pure x) fun _ _ _ x => wp_throw x
end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.sc_mka_wp
#print axioms ConPanqueque.Lift.Sh.sc_mk_wp
#print axioms ConPanqueque.Lift.Sh.sc_mkb_wp
