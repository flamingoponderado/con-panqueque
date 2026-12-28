import ConPanqueque.Lift.Trial.OrdMem

/-!
# Trial: the front of the order

`rk_at`, `rk_declares`, `rk_index`, `rk_front`: they write in the ordering's memory only, and the order is not longer than the list of the records.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Txt
open ConLeche

variable {σ : Type}

/-- The condition of a counting loop. -/
theorem ltc {a b : W} (h : (if a < b then (1 : W) else 0) ≠ 0) : a.toNat < b.toNat := by
  by_cases c : a < b
  · exact BitVec.lt_def.1 c
  · rw [ite_eq_right c] at h; exact absurd rfl h
theorem gec {a b : W} (h : (if a < b then (1 : W) else 0) = 0) : b.toNat ≤ a.toNat := by
  by_cases c : a < b
  · rw [ite_eq_left c] at h; exact absurd h (by decide)
  · exact Nat.le_of_not_lt fun x => c (BitVec.lt_def.2 x)

theorem add1 {a : W} {n : Nat} (h : a.toNat < n) (hn : n < 2 ^ 63) : (a + 1).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : W).toNat = 1 from rfl]; omega

theorem adr5 {b v : W} (hb : b.toNat < 2 ^ 40) (hv : v.toNat < 2 ^ 40) : (b + v <<< (5 : Nat)).toNat = b.toNat + 32 * v.toNat := by
  rw [BitVec.toNat_add, shl_nat]; omega

theorem adr5k {b v k : W} (hb : b.toNat < 2 ^ 40) (hv : v.toNat < 2 ^ 40) (hk : k.toNat < 2 ^ 40) : (b + v <<< (5 : Nat) + k).toNat = b.toNat + 32 * v.toNat + k.toNat := by
  rw [BitVec.toNat_add, adr5 hb hv]; omega

theorem orv_tab {a : W} (h1 : 311385128960 ≤ a.toNat) (h2 : a.toNat < 312995741696) : OrV (align8 a) := by
  have := align8_toNat a; unfold OrV; omega

theorem orv_row {a : W} {r : Nat} (h1 : a.toNat = 309237645312 + 32 * r + 28) (h2 : r < 33554432) : OrV (align8 a) := by
  have := align8_toNat a; unfold OrV; omega

theorem b309 : (309237645312 : W).toNat = 309237645312 := rfl
theorem b310 : (310311387136 : W).toNat = 310311387136 := rfl
theorem b310e : (310848258048 : W).toNat = 310848258048 := rfl
theorem b311 : (311385128960 : W).toNat = 311385128960 := rfl
theorem b3119 : (311921999872 : W).toNat = 311921999872 := rfl
theorem b3121 : (312190435328 : W).toNat = 312190435328 := rfl
theorem b3124 : (312458870784 : W).toNat = 312458870784 := rfl
theorem b3127 : (312727306240 : W).toNat = 312727306240 := rfl

section
variable {C : Ctx} {M : W} {K : Nat} {X : MlS → W → St σ → Prop} {s0 s : St σ} {n nb : Nat}

theorem OrI.num (h : OrI C M K s0 s) (hN : s0.mem 68719478368 = nw n) : s.mem 68719478368 = nw n :=
  (h.same _ (fun x => by have := x.num; have e : (68719478368 : W).toNat = 68719478368 := rfl; omega)).trans hN
theorem OrI.bas (h : OrI C M K s0 s) (hB : s0.mem 68719478448 = nw nb) : s.mem 68719478448 = nw nb :=
  (h.same _ (fun x => by have := x.num; have e : (68719478448 : W).toNat = 68719478448 := rfl; omega)).trans hB

/-- The record at a position. -/
theorem rkat_wp (hA : DomAll C) (hE : ∀ v s, X (nm [69, 114, 114]) v s) (h : OrI C M K s0 s) (hN : s0.mem 68719478368 = nw n) (hn : n < 33554432) {a : W} (ha : a.toNat < 2 ^ 32) :
    wp (Nm.l_rk_at C a) (fun w s' => w.toNat < n ∧ OrI C M K s0 s') X s := by
  dsimp only [Nm.l_rk_at, Nm.s_rk_at]
  have e := adr2 (b := 311921999872) (v := a) (by decide) (by omega)
  rw [b3119] at e
  refine wp_r32 hA (by omega) (by omega) (by omega) fun v _ _ => wp_r64 hA (by decide) (by decide) (by decide) ?_
  rw [h.num hN]
  refine wp_ite (fun _ => wp_throw (hE _ _)) fun c => wp_pure ⟨?_, h⟩
  have : ¬ (nw n).toNat ≤ v.toNat := fun x => c (BitVec.le_def.2 x)
  rw [nw64 (by omega)] at this; omega

/-- Whether a record declares a name. -/
theorem rkdecl_wp (hA : DomAll C) (hE : ∀ v s, X (nm [69, 114, 114]) v s) (h : OrI C M K s0 s) {r c : W} (hr : r.toNat < 33554432) : wp (Nm.l_rk_declares C r c) (fun _ s' => OrI C M K s0 s') X s := by
  dsimp only [Nm.l_rk_declares, Nm.s_rk_declares]
  have e1 := adr5k (b := 309237645312) (v := r) (k := 8) (by decide) (by omega) (by decide)
  have e2 := adr5k (b := 309237645312) (v := r) (k := 12) (by decide) (by omega) (by decide)
  rw [b309, show (8 : W).toNat = 8 from rfl] at e1; rw [b309, show (12 : W).toNat = 12 from rfl] at e2
  refine wp_r32 hA (by omega) (by omega) (by omega) fun v hv _ => wp_r32 hA (by omega) (by omega) (by omega) fun v' hv' _ => wp_ite (fun _ => wp_throw (hE _ _)) fun c' => ?_
  have p1 := adr2 (b := 310311387136) (v := v) (by decide) (by omega)
  rw [b310] at p1
  have p2 := adr2 (b := 310311387136 + v <<< (2 : Nat)) (v := v') (by omega) (by omega)
  have p3 : ¬ (310848258048 : W).toNat < _ := fun x => c' (BitVec.lt_def.2 x)
  rw [b310e] at p3
  generalize 310311387136 + v <<< (2 : Nat) + v' <<< (2 : Nat) = e at p2 p3 ⊢
  generalize 310311387136 + v <<< (2 : Nat) = p at p1 p2 ⊢
  refine wp_retS (wp_seqI (fun _ s' => OrI C M K s0 s') (wp_while (fun vs s' => ∃ q, vs = [e, q, 309237645312 + r <<< (5 : Nat), r, c] ∧ OrI C M K s0 s' ∧ 310311387136 ≤ q.toNat ∧ q.toNat % 4 = 0) ?_ ⟨p, rfl, h, by omega, by omega⟩) fun vs s' h' => wp_pure h')
  rintro vs s1 ⟨q, rfl, h1, q1, q2⟩
  refine ⟨_, rfl, fun _ => h1, fun l => ?_⟩
  have l : q.toNat < e.toNat := ltc l
  refine wp_r32 hA (a := q) (by omega) (by omega) (by omega) fun w _ _ => wp_ite (fun _ => wp_pure h1.dec) fun _ => wp_pure ⟨q + 4, rfl, h1.dec, ?_, ?_⟩ <;>
    (rw [BitVec.toNat_add, show (4 : W).toNat = 4 from rfl]; omega)

/-- **The index of the names.** -/
theorem rkidx_wp (hA : DomAll C) (hE : ∀ v s, X (nm [69, 114, 114]) v s) (h : OrI C M K s0 s) (hN : s0.mem 68719478368 = nw n) (hn : n < 33554432) {o m cl : W} (hm : m.toNat ≤ n) :
    wp (Nm.l_rk_index C o m cl) (fun _ s' => OrI C M K s0 s') X s := by
  dsimp only [Nm.l_rk_index, Nm.s_rk_index]
  refine wp_retS (wp_seqI (fun _ s' => OrI C M K s0 s') (wp_while (fun vs s' => ∃ i, vs = [i, o, m, cl] ∧ OrI C M K s0 s') ?_ ⟨0, rfl, h⟩) fun vs s' h' => wp_pure h')
  rintro vs s1 ⟨i, rfl, h1⟩
  refine ⟨_, rfl, fun _ => h1, fun l => ?_⟩
  have l : i.toNat < m.toNat := ltc l
  clear h
  refine wp_popS (wp_seqI (fun vs s' => ∃ r : W, vs = [r, i, o, m, cl] ∧ r.toNat < n ∧ OrI C M K s0 s') (wp_ite (fun _ => wp_pure ⟨i, rfl, by omega, h1.dec⟩) fun _ => wp_call ((rkat_wp hA hE h1.dec.dec hN hn (a := i) (by omega)).imp (fun w s' q => wp_pure ⟨w, rfl, q⟩) fun _ _ _ x => wp_throw x)) ?_)
  rintro vs s2 ⟨r, rfl, hr, h2⟩
  have e0 := adr5 (b := 309237645312) (v := r) (by decide) (by omega)
  rw [b309] at e0
  nrm
  refine wp_popS (wp_seqI (fun vs s' => ∃ t : W, vs = [t, 309237645312 + r <<< (5 : Nat), r, i, o, m, cl] ∧ OrI C M K s0 s') ?_ ?_)
  · refine wp_ite (fun _ => ?_) fun _ => wp_pure ⟨1, rfl, h2⟩
    have e1 := adr5k (b := 309237645312) (v := r) (k := 28) (by decide) (by omega) (by decide)
    rw [b309, show (28 : W).toNat = 28 from rfl] at e1
    exact wp_r32 hA (by omega) (by omega) (by omega) fun y _ _ => wp_ite (fun _ => wp_pure ⟨1, rfl, h2⟩) fun _ => wp_pure ⟨0, rfl, h2⟩
  rintro vs s3 ⟨t, rfl, h3⟩
  generalize 309237645312 + r <<< (5 : Nat) = row at e0 ⊢
  nrm
  refine wp_seqI (fun vs s' => vs = [t, row, r, i, o, m, cl] ∧ OrI C M K s0 s') ?_ ?_
  · refine wp_ite (fun _ => wp_pure ⟨rfl, h3⟩) fun _ => ?_
    have e1 : (row + 8).toNat = row.toNat + 8 := by rw [BitVec.toNat_add, show (8 : W).toNat = 8 from rfl]; omega
    have e2 : (row + 12).toNat = row.toNat + 12 := by rw [BitVec.toNat_add, show (12 : W).toNat = 12 from rfl]; omega
    refine wp_r32 hA (by omega) (by omega) (by omega) fun v hv _ => wp_r32 hA (by omega) (by omega) (by omega) fun v' hv' _ => wp_ite (fun _ => wp_throw (hE _ _)) fun c => ?_
    have p1 := adr2 (b := 310311387136) (v := v) (by decide) (by omega)
    rw [b310] at p1
    have p2 := adr2 (b := 310311387136 + v <<< (2 : Nat)) (v := v') (by omega) (by omega)
    have p3 : ¬ (310848258048 : W).toNat < _ := fun x => c (BitVec.lt_def.2 x)
    rw [b310e] at p3
    generalize 310311387136 + v <<< (2 : Nat) + v' <<< (2 : Nat) = e at p2 p3 ⊢
    generalize 310311387136 + v <<< (2 : Nat) = p at p1 p2 ⊢
    refine wp_popS (wp_while (fun vs s' => ∃ q, vs = [e, q, t, row, r, i, o, m, cl] ∧ OrI C M K s0 s' ∧ 310311387136 ≤ q.toNat ∧ q.toNat % 4 = 0) ?_ ⟨p, rfl, h3, by omega, by omega⟩)
    rintro vs s4 ⟨q, rfl, h4, q1, q2⟩
    refine ⟨_, rfl, fun _ => ⟨rfl, h4⟩, fun l => ?_⟩
    have l : q.toNat < e.toNat := ltc l
    have q4 : (q + 4).toNat = q.toNat + 4 := by rw [BitVec.toNat_add, show (4 : W).toNat = 4 from rfl]; omega
    refine wp_r32 hA (a := q) (by omega) (by omega) (by omega) fun w hw _ => wp_ite (fun _ => wp_throw (hE _ _)) fun cw => ?_
    have cw : ¬ (134217728 : W).toNat ≤ w.toNat := fun x => cw (BitVec.le_def.2 x)
    rw [show (134217728 : W).toNat = 134217728 from rfl] at cw
    have e3 := adr2 (b := 311385128960) (v := w) (by decide) (by omega)
    rw [b311] at e3
    generalize 311385128960 + w <<< (2 : Nat) = d at e3 ⊢
    refine wp_popS (wp_seqI (fun vs s' => vs = [d, w, e, q, t, row, r, i, o, m, cl] ∧ OrI C M K s0 s') ?_ ?_)
    · refine wp_ite (fun _ => ?_) fun _ => wp_o32 hA h4.dec (a := d) (by omega) (by omega) (by omega) (orv_tab (by omega) (by omega)) fun s5 h5 => wp_pure ⟨rfl, h5⟩
      exact wp_r32 hA (a := d) (by omega) (by omega) (by omega) fun y _ _ => wp_ite (fun _ => wp_o32 hA h4.dec (a := d) (by omega) (by omega) (by omega) (orv_tab (by omega) (by omega)) fun s5 h5 => wp_pure ⟨rfl, h5⟩) fun _ => wp_pure ⟨rfl, h4.dec⟩
    rintro vs s5 ⟨rfl, h5⟩
    exact wp_pure ⟨q + 4, rfl, h5, by omega, by omega⟩
  rintro vs s4 ⟨rfl, h4⟩
  exact wp_pure ⟨i + 1, rfl, h4⟩

/-- A flag of a row is set. -/
theorem wp_flag {α : Type} (hA : DomAll C) (h : OrI C M K s0 s) {r v : W} (hr : r.toNat < 33554432) {k : PM σ α} {Q : α → St σ → Prop} (hk : ∀ s1, OrI C M K s0 s1 → wp k Q X s1) :
    wp (PM.upd (fun m => st32 C m (309237645312 + r <<< (5 : Nat) + 28) v) k) Q X s := by
  have e1 := adr5k (b := 309237645312) (v := r) (k := 28) (by decide) (by omega) (by decide)
  rw [b309, show (28 : W).toNat = 28 from rfl] at e1
  exact wp_o32 hA h (by omega) (by omega) (by omega) (orv_row e1 hr) hk

/-- A field of a row is read. -/
theorem wp_fld {α : Type} (hA : DomAll C) {r j : W} (hr : r.toNat < 33554432) (hj : j.toNat % 4 = 0 ∧ j.toNat < 32) {k : W → PM σ α} {Q : α → St σ → Prop} (hk : ∀ v, v.toNat < 2 ^ 32 → ld32 C s.mem (309237645312 + r <<< (5 : Nat) + j) = some v → wp (k v) Q X s) :
    wp (PM.ev (fun s => ld32 C s.mem (309237645312 + r <<< (5 : Nat) + j)) k) Q X s := by
  have e1 := adr5k (b := 309237645312) (v := r) (k := j) (by decide) (by omega) (by omega)
  rw [b309] at e1
  exact wp_r32 hA (by omega) (by omega) (by omega) hk

/-- An entry of a table is read. -/
theorem wp_ent {α : Type} (hA : DomAll C) {b v : W} (hb : b.toNat % 4 = 0 ∧ 2 ^ 31 ≤ b.toNat ∧ b.toNat ≤ 313000000000) (hv : v.toNat < 2 ^ 32) {k : W → PM σ α} {Q : α → St σ → Prop} (hk : ∀ w, w.toNat < 2 ^ 32 → ld32 C s.mem (b + v <<< (2 : Nat)) = some w → wp (k w) Q X s) :
    wp (PM.ev (fun s => ld32 C s.mem (b + v <<< (2 : Nat))) k) Q X s := by
  have e1 := adr2 (b := b) (v := v) (by omega) (by omega)
  exact wp_r32 hA (by omega) (by omega) (by omega) hk

/-- An entry of a table is written. -/
theorem wp_set {α : Type} (hA : DomAll C) (h : OrI C M K s0 s) {b v w : W} (hb : b.toNat % 4 = 0 ∧ 311385128960 ≤ b.toNat) (hv : v.toNat < 2 ^ 32 ∧ b.toNat + 4 * v.toNat < 312995741696) {k : PM σ α} {Q : α → St σ → Prop} (hk : ∀ s1, OrI C M K s0 s1 → wp k Q X s1) :
    wp (PM.upd (fun m => st32 C m (b + v <<< (2 : Nat)) w) k) Q X s := by
  have e1 := adr2 (b := b) (v := v) (by omega) (by omega)
  exact wp_o32 hA h (by omega) (by omega) (by omega) (orv_tab (by omega) (by omega)) hk

set_option maxRecDepth 8000 in
/-- **The records in front, then the others**: not more positions than records. -/
theorem rkfront_wp (hA : DomAll C) (hE : ∀ v s, X (nm [69, 114, 114]) v s) (h : OrI C M K s0 s) (hN : s0.mem 68719478368 = nw n) (hB : s0.mem 68719478448 = nw nb) (hn : n < 33554432) (hnb : nb ≤ n) :
    wp (Nm.l_rk_front C) (fun w s' => w.toNat ≤ n ∧ OrI C M K s0 s') X s := by
  dsimp only [Nm.l_rk_front, Nm.s_rk_front]
  have n1 := nw64 (k := n) (by omega); have n2 := nw64 (k := nb) (by omega)
  refine wp_r64 hA (by decide) (by decide) (by decide) (wp_r64 hA (by decide) (by decide) (by decide) ?_)
  rw [h.num hN, h.bas hB]
  generalize nw n = N at n1 ⊢; generalize nw nb = B at n2 ⊢
  refine wp_retS (wp_seqI (fun vs s' => vs = [0, B, N] ∧ OrI C M K s0 s') (wp_call ((rkidx_wp hA hE h.dec hN hn (by omega)).imp (fun _ s' q => wp_pure ⟨rfl, q⟩) fun _ _ _ x => wp_throw x)) ?_)
  rintro vs s1 ⟨rfl, h1⟩
  refine wp_popS (wp_seqI (fun vs s' => ∃ b : W, vs = [b, b, B, N] ∧ b.toNat ≤ nb ∧ OrI C M K s0 s') (wp_while (fun vs s' => ∃ b : W, vs = [b, b, B, N] ∧ b.toNat ≤ nb ∧ OrI C M K s0 s') ?_ ⟨0, rfl, Nat.zero_le _, h1⟩) ?_)
  · rintro vs s2 ⟨b, rfl, hb, h2⟩
    refine ⟨_, rfl, fun _ => ⟨b, rfl, hb, h2⟩, fun l => ?_⟩
    have l : b.toNat < B.toNat := ltc l
    nrm
    refine wp_fld hA (by omega) (by decide) fun v _ _ => wp_popS (wp_seqI (fun vs s' => ∃ p : W, vs = [p, 309237645312 + b <<< (5 : Nat), b, b, B, N] ∧ p.toNat < n ∧ OrI C M K s0 s') ?_ ?_)
    · refine wp_ite (fun _ => ?_) fun _ => wp_pure ⟨b, rfl, by omega, h2.dec⟩
      refine wp_fld hA (by omega) (by decide) fun y hy _ => wp_ent hA (by decide) hy fun ky hk _ => wp_ent hA (by decide) hk fun j1 _ _ => wp_ite (fun _ => wp_pure ⟨b, rfl, by omega, h2.dec⟩) fun _ => ?_
      refine wp_popS (wp_seqI (fun vs s' => ∃ j : W, vs = [j, j1, ky, b, 309237645312 + b <<< (5 : Nat), b, b, B, N] ∧ OrI C M K s0 s') (wp_while (fun vs s' => ∃ j : W, vs = [j, j1, ky, b, 309237645312 + b <<< (5 : Nat), b, b, B, N] ∧ OrI C M K s0 s') ?_ ⟨_, rfl, h2.dec⟩) ?_)
      · rintro vs s3 ⟨j, rfl, h3⟩
        refine ⟨_, rfl, fun _ => ⟨j, rfl, h3⟩, fun l => ?_⟩
        have l : j.toNat < N.toNat := ltc l
        nrm
        refine wp_fld hA (by omega) (by decide) fun f _ _ => wp_popS (wp_seqI (fun vs s' => vs = [f, j, j1, ky, b, 309237645312 + b <<< (5 : Nat), b, b, B, N] ∧ OrI C M K s0 s') ?_ ?_)
        · refine wp_ite (fun _ => ?_) fun _ => wp_pure ⟨rfl, h3.dec⟩
          exact wp_call ((rkdecl_wp hA hE h3.dec.dec (r := j) (c := ky) (by omega)).imp (fun w s' q => wp_ite (fun _ => wp_pure ⟨rfl, q⟩) fun _ => wp_pure ⟨j, rfl, q⟩) fun _ _ _ x => wp_throw x)
        rintro vs s4 ⟨rfl, h4⟩
        exact wp_pure ⟨j + 1, rfl, h4⟩
      rintro vs s3 ⟨j, rfl, h3⟩
      nrm
      exact wp_ite (fun l => wp_pure ⟨j, rfl, by have := BitVec.lt_def.1 l; omega, h3⟩) fun _ => wp_pure ⟨b, rfl, by omega, h3⟩
    rintro vs s3 ⟨p, rfl, hp, h3⟩
    nrm
    refine wp_fld hA (by omega) (by decide) fun f _ _ => wp_flag hA h3 (by omega) fun s4 h4 => wp_seqI (fun vs s' => vs = [p, 309237645312 + b <<< (5 : Nat), b, b, B, N] ∧ OrI C M K s0 s') ?_ ?_
    · refine wp_ite (fun _ => ?_) fun _ => wp_pure ⟨rfl, h4⟩
      exact wp_r64 hA (by decide) (by decide) (by decide) (wp_cnt hA h4 (.inr rfl) fun s5 h5 => wp_pure ⟨rfl, h5⟩)
    rintro vs s5 ⟨rfl, h5⟩
    nrm
    refine wp_set hA h5 (b := 311921999872) (v := b) (by decide) ⟨by omega, by rw [b3119]; omega⟩ fun s6 h6 => wp_pure ⟨b + 1, rfl, ?_, h6⟩
    rw [add1 (n := nb) (by omega) (by omega)]; omega
  rintro vs s2 ⟨b, rfl, hb, h2⟩
  nrm
  refine wp_popS (wp_seqI (fun vs s' => ∃ j m : W, vs = [j, b, m, B, N] ∧ m.toNat ≤ n ∧ OrI C M K s0 s') (wp_while (fun vs s' => ∃ j m : W, vs = [j, b, m, B, N] ∧ m.toNat ≤ j.toNat ∧ j.toNat ≤ n ∧ OrI C M K s0 s') ?_ ⟨B, b, rfl, by omega, by omega, h2⟩) ?_)
  · rintro vs s3 ⟨j, m, rfl, m1, m2, h3⟩
    refine ⟨_, rfl, fun _ => ⟨j, m, rfl, by omega, h3⟩, fun l => ?_⟩
    have l : j.toNat < N.toNat := ltc l
    have ej := add1 (a := j) (n := n) (by omega) (by omega)
    nrm
    refine wp_fld hA (by omega) (by decide) fun f _ _ => wp_seqI (fun vs s' => ∃ m : W, vs = [j, b, m, B, N] ∧ m.toNat ≤ j.toNat + 1 ∧ OrI C M K s0 s') ?_ ?_
    · refine wp_ite (fun _ => ?_) fun _ => wp_pure ⟨m, rfl, by omega, h3.dec⟩
      refine wp_set hA h3.dec (b := 311921999872) (v := m) (by decide) ⟨by omega, by rw [b3119]; omega⟩ fun s6 h6 => wp_pure ⟨m + 1, rfl, ?_, h6⟩
      rw [add1 (n := n + 1) (by omega) (by omega)]; omega
    rintro vs s4 ⟨m, rfl, m3, h4⟩
    exact wp_pure ⟨j + 1, m, rfl, by omega, by omega, h4⟩
  rintro vs s3 ⟨j, m, rfl, m1, h3⟩
  nrm
  refine wp_seqI (fun vs s' => vs = [j, b, m, B, N] ∧ OrI C M K s0 s') (wp_call ((rkidx_wp hA hE h3.dec hN hn (by omega)).imp (fun _ s' q => wp_pure ⟨rfl, q⟩) fun _ _ _ x => wp_throw x)) ?_
  rintro vs s4 ⟨rfl, h4⟩
  exact wp_pure ⟨m1, h4⟩
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.rkfront_wp
