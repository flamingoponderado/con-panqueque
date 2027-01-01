import ConPanqueque.Lift.Checker.ShPush
import ConPanqueque.Lift.Checker.LitCfg

/-!
# what the core keeps from one declaration to the next

**`Core`**: at some time the invariant held, and the core's own words are as they were then.  Since then there may be more constants, more permanent terms and more levels.
So a step of the rest of the program keeps it if it leaves these words alone: **`Core.step`**.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConPanqueque.Lift.Lit (CoreW)
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh
open NM (EnvLeT)

/-- **The same levels, lists of levels, instances and names**, and maybe more; nothing about literals. -/
structure LvE (A A' : Atoms) : Prop where
  nl : A.nl ≤ A'.nl
  lvl : ∀ i, i < A.nl → A'.lvl i = A.lvl i
  nls : A.nls ≤ A'.nls
  lvls : ∀ i, i < A.nls → A'.lvls i = A.lvls i
  nin : A.nin ≤ A'.nin
  inst : ∀ i, i < A.nin → A'.inst i = A.inst i
  name : A'.name = A.name

theorem LvE.refl (A : Atoms) : LvE A A := ⟨Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, fun _ _ => rfl, rfl⟩
theorem LvE.of {A A' : Atoms} (h : A.Ext A') : LvE A A' := ⟨h.nl, h.lvl, h.nls, h.lvls, h.nin, h.inst, h.name⟩
theorem LvE.trans {A A' A'' : Atoms} (h : LvE A A') (k : LvE A' A'') : LvE A A'' :=
  ⟨Nat.le_trans h.nl k.nl, fun i hi => (k.lvl i (Nat.lt_of_lt_of_le hi h.nl)).trans (h.lvl i hi), Nat.le_trans h.nls k.nls, fun i hi => (k.lvls i (Nat.lt_of_lt_of_le hi h.nls)).trans (h.lvls i hi),
    Nat.le_trans h.nin k.nin, fun i hi => (k.inst i (Nat.lt_of_lt_of_le hi h.nin)).trans (h.inst i hi), k.name.trans h.name⟩

/-- **The state of the core between two declarations**: `T n e` says that the permanent term `n` is `e`, `B` is the next number. -/
def Core (C : Ctx) (env : Env) (m : W → W) (A : Atoms) (B : Nat) (T : Nat → Expr → Prop) : Prop :=
  ∃ env0 m0 g B0, Inv ⟨fun _ _ => True, C, env0, B0, fun _ => none⟩ m0 g ∧ (∀ q : W, CoreW q.toNat → m q = m0 q) ∧ EnvLeT env0 env ∧ LvE g.A A ∧ B0 ≤ B ∧ ∀ n e, n < N1 → g.D n = some e → T n e

variable {C : Ctx} {env env' : Env} {m m' : W → W} {A A' : Atoms} {B B' : Nat} {T T' : Nat → Expr → Prop}

/-- **A step of the rest of the program.** -/
theorem Core.step (h : Core C env m A B T) (e : ∀ q : W, CoreW q.toNat → m' q = m q) (hE : EnvLeT env env') (hA : LvE A A') (hB : B ≤ B') (hT : ∀ n e, n < N1 → T n e → T' n e) : Core C env' m' A' B' T' := by
  obtain ⟨env0, m0, g, B0, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨env0, m0, g, B0, h1, fun q hq => (e q hq).trans (h2 q hq), h3.trans hE, h4.trans hA, Nat.le_trans h5 hB, fun n x q1 q2 => hT n x q1 (h6 n x q1 q2)⟩

/-- The same constants. -/
theorem Core.mem (h : Core C env m A B T) (e : ∀ q : W, CoreW q.toNat → m' q = m q) (hA : LvE A A') (hT : ∀ n e, n < N1 → T n e → T' n e) : Core C env m' A' B T' := h.step e (EnvLeT.refl _) hA (Nat.le_refl _) hT

/-- **After a declaration.** -/
theorem Inv.core {p : Pm} {g : Gs} (h : Inv p m g) (hD : ∀ n e, n < N1 → g.D n = some e → T n e) : Core p.C p.env m g.A p.B T :=
  ⟨p.env, m, g, p.B, { h with old := trivial, perm := fun _ _ c => nomatch c }, fun _ _ => rfl, EnvLeT.refl _, .refl _, Nat.le_refl _, hD⟩

/-! ## The next declaration -/

theorem Rd.lvE {D : Nat → Option Expr} {n t a b c : Nat} {e : Expr} (h : LvE A A') (r : Rd D A n t a b c e) : Rd D A' n t a b c e := by
  cases r with
  | bvar => exact .bvar
  | sort h1 => rw [← h.lvl _ h1]; exact .sort (Nat.lt_of_lt_of_le h1 h.nl)
  | const h1 h2 => rw [← h.lvls _ h2, ← h.name]; exact .const h1 (Nat.lt_of_lt_of_le h2 h.nls)
  | app h1 h2 h3 h4 h5 h6 => exact .app h1 h2 h3 h4 h5 h6
  | lam h1 h2 h3 h4 => exact .lam h1 h2 h3 h4
  | pi h1 h2 h3 h4 => exact .pi h1 h2 h3 h4
  | letE h1 h2 h3 h4 h5 h6 => exact .letE h1 h2 h3 h4 h5 h6
  | nat => exact .nat
  | big => exact .big
  | str => exact .str
  | bytes => exact .bytes
  | proj h1 h2 h3 => rw [← h.name]; exact .proj h1 h2 h3
  | fvar h1 h2 => exact .fvar h1 h2

theorem Rd.le {D D' : Nat → Option Expr} {n t a b c : Nat} {e : Expr} (h : Le D D') (r : Rd D A n t a b c e) : Rd D' A n t a b c e := r.mono (Atoms.Ext.refl _) h

theorem Cell.envM {m : W → W} {D : Nat → Option Expr} {n : Nat} {e : Expr} (hE : EnvLeT env env') (h : Cell env m D n e) : Cell env' m D n e := by
  have f : ∀ {j : Expr → J} {r : Nat}, Fct env D e j r → Fct env' D e j r := fun ⟨R, h1, h2, h3⟩ => ⟨R, h1, h2.mono hE, h3⟩
  exact ⟨fun a b => f (h.ty1 a b), fun a b c => f (h.ty0 a b c), fun a b c => f (h.un a b c), fun a b c => f (h.co a b c), fun a b c => f (h.wh a b c), h.lty, h.lun, h.lco, h.lwh⟩

theorem Facts.envM {m : W → W} {D : Nat → Option Expr} (hE : EnvLeT env env') (h : Facts C env m D A) : Facts C env' m D A := by
  obtain ⟨h1, ⟨f2, a2, b2⟩, h3, ⟨f4, a4, b4⟩, ⟨f5, a5, b5, c5⟩⟩ := h
  refine ⟨h1, ⟨f2, a2, fun a b q1 q2 q3 q4 => ?_⟩, h3, ⟨f4, a4, fun i s u q1 q2 q3 q4 => ?_⟩, ⟨f5, a5, fun e t q1 q2 q3 q4 => ?_, fun c i q1 q2 q3 => ?_⟩⟩
  · obtain ⟨E, F, x1, x2, x3⟩ := b2 a b q1 q2 q3 q4
    exact ⟨E, F, x1, x2, x3.mono hE⟩
  · obtain ⟨U, r, x1, x2, x3, R, y1, y2, y3⟩ := b4 i s u q1 q2 q3 q4
    exact ⟨U, r, x1, x2, x3, R, y1, y2.mono hE, y3⟩
  · obtain ⟨E, T, x1, x2, x3⟩ := b5 e t q1 q2 q3 q4
    exact ⟨E, T, x1, x2, x3.mono hE⟩
  · obtain ⟨s, us, entry, x1, x2, x3⟩ := c5 c i q1 q2 q3
    exact ⟨s, us, entry, x1, findProj?_mono hE x2, x3.mono hE⟩

/-- More of it, but for the literals. -/
theorem LvE.ex (h : LvE A A') : A.Ext { A' with lit := A.lit, litR := A.litR } := ⟨h.nl, h.lvl, h.nls, h.lvls, h.nin, h.inst, h.name, fun _ _ q => ⟨q, rfl⟩⟩

theorem Facts.lvE {m : W → W} {D : Nat → Option Expr} (hA : LvE A A') (h : Facts C env m D A) : Facts C env m D A' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.mono hA.ex (Le.refl _)
  exact ⟨h1, h2, h3, h4, h5⟩
theorem Facts.monoD {m : W → W} {D D' : Nat → Option Expr} (h : Facts C env m D A) (hD : Le D D') : Facts C env m D' A := h.mono (Atoms.Ext.refl _) hD
theorem rd_z {m : W → W} {k : Nat} (h4 : k % 4 = 0) (h : m (nw (k - k % 8)) = 0) : rd m k = 0 := by
  unfold rd
  by_cases c : k % 8 = 0
  · rw [c, Nat.sub_zero] at h; rw [ite_eq_left c, h]; rfl
  · rw [ite_eq_right c, show k - 4 = k - k % 8 by omega, h]; rfl
theorem Lch.lvE {m : W → W} (hA : LvE A A') (h : Lch m A) : Lch m A' := by
  obtain ⟨h1⟩ := h.mono hA.ex
  exact ⟨h1⟩

/-- **The permanent terms now**, as the core needs them: the numbers, and the rows. -/
structure Perm (m : W → W) (D0 : Nat → Option Expr) (A : Atoms) (B : Nat) : Prop where
  rng : ∀ n e, D0 n = some e → N0 < n ∧ n < B
  hB : N0 < B ∧ B ≤ N1
  /-- a number is the address of its row -/
  al : (∀ n e, D0 n = some e → n % 16 = 0) ∧ B % 16 = 0
  all : ∀ n, N0 < n → n < B → n % 16 = 0 → D0 n ≠ none ∨ ∃ a b c t fl rg, Rw m n a b c t fl rg ∧ Nrd D0 t a b c
  row : ∀ n e, D0 n = some e → ∃ a b c t fl rg, Rw m n a b c t fl rg ∧ Rd D0 A n t a b c e ∧ rg = NM.rng e ∧ (fl % 2 = 0 ↔ e.hasLevelParam = false)
  fv : ∀ n e, D0 n = some e → e.hasFvar = false

/-- **The core at the next declaration**: its invariant holds with the permanent terms of now. -/
theorem Core.enter (h : Core C env m A B T) (hC : Dm C) {P : (W → W) → Atoms → Prop} {D0 : Nat → Option Expr} (hp : Perm m D0 A B) (hT : ∀ n e, n < N1 → N0 < n → T n e → e.hasFvar = false → D0 n = some e) (hP : P m A) :
    ∃ g : Gs, Inv ⟨P, C, env, B, D0⟩ m g ∧ g.A = A := by
  obtain ⟨env0, m0, g, B0, h, hm, hE, hE', hB, hT'⟩ := h
  have w : ∀ k, k < 2 ^ 64 → CoreW k → m (nw k) = m0 (nw k) := fun k h1 h2 => hm _ (by rw [nw64 h1]; exact h2)
  have c0 : col N0 = 249108105216 := rfl
  have cE : col NE = 251255588864 := rfl
  have b0 := h.rows.hB; have b1 := h.rows.hk; have b2 := h.rows.hn; have b3 := hp.hB
  dsimp only at b0
  let D : Nat → Option Expr := fun n => if n < N1 then D0 n else g.D n
  have lo : ∀ {n}, n < N1 → D n = D0 n := fun q => ite_eq_left q
  have hi : ∀ {n}, ¬ n < N1 → D n = g.D n := fun q => ite_eq_right q
  have old : Le g.D D := fun n e q => by
    by_cases c : n < N1
    · rw [lo c]; exact hT n e c (h.rows.ne0 q) (hT' n e c q) (by have := mt (h.rows.fv n e q).2 (by omega); simpa using this)
    · rw [hi c]; exact q
  have pD : Le D0 D := fun n e q => by rw [lo (by have := hp.rng n e q; omega)]; exact q
  have L : ∀ j, j = 68720001136 ∨ (246960619520 ≤ j ∧ j < 247497490432) → m (nw j) = m0 (nw j) := fun j hj => w j (by omega) (by unfold CoreW; omega)
  have cl : ∀ n, n % 16 = 0 → N0 < n → n < NE → ∀ q, q = 0 ∨ q = 4 ∨ q = 8 ∨ q = 12 → rd m (col n + q) = rd m0 (col n + q) := fun n h0 h1 h2 q hq => rd_congr (by unfold col; omega) (w _ (by unfold col; omega) (by unfold CoreW col; omega))
  refine ⟨{ g with D := D, A := A }, ⟨hP, pD, ⟨fun n e q => ?_, fun n h1 h2 h16 => ?_, fun n h1 h2 h16 => ?_, fun n h1 h2 h16 => ?_, hp.hB, b1, b2, fun n e q => ?_, ⟨fun n e q => ?_, hp.al.2, h.rows.al.2.2⟩, fun n e q => ?_⟩, by rw [w _ (by decide) (by unfold CoreW; decide)]; exact h.nk, by rw [w _ (by decide) (by unfold CoreW; decide)]; exact h.nn,
    ⟨fun n e q => ?_, fun n h1 h2 h16 h3 => ?_⟩, h.hk.congr (Nat.le_refl _) (by decide) (w _ (by decide) (by unfold CoreW; decide)) fun j h1 h2 => w j (by omega) (by unfold CoreW; omega),
    h.hn.congr (Nat.le_refl _) (by decide) (w _ (by decide) (by unfold CoreW; decide)) fun j h1 h2 => w j (by omega) (by unfold CoreW; omega), ?_, ?_, ?_, h.log.congr L, ?_, ?_, ?_, ?_⟩, rfl⟩
  · by_cases c : n < N1
    · have q : D n = some e := q
      rw [lo c] at q; exact .inl (hp.rng n e q)
    · have q : D n = some e := q
      rw [hi c] at q
      rcases h.rows.rng n e q with r | r | r
      · dsimp only at r; omega
      · exact .inr (.inl r)
      · exact .inr (.inr r)
  · show D n ≠ none ∨ _
    dsimp only at h2
    rw [lo (by omega)]
    exact (hp.all n h1 h2 h16).imp id fun ⟨a, b, c, t, fl, rg, w, q⟩ => ⟨a, b, c, t, fl, rg, w, q.mono fun j hj e => (lo hj).trans e⟩
  · show D n ≠ none
    rw [hi (by omega)]; exact h.rows.all2 n h1 h2 h16
  · show D n ≠ none
    rw [hi (by omega)]; exact h.rows.all3 n h1 h2 h16
  · have q : D n = some e := q
    by_cases c : n < N1
    · rw [lo c] at q
      obtain ⟨a, b, c', t, fl, rg, x1, x2, x3, x4⟩ := hp.row n e q
      exact ⟨a, b, c', t, fl, rg, x1, x2.le pD, x3, fun _ => x4, fun y => by omega⟩
    · rw [hi c] at q
      obtain ⟨a, b, c', t, fl, rg, x1, x2, x3, x4, x5⟩ := h.rows.row n e q
      have hr := h.rows.Rng q; unfold Rng at hr
      exact ⟨a, b, c', t, fl, rg, x1.congr (w _ (by omega) (by unfold CoreW; omega)) (w _ (by omega) (by unfold CoreW; omega)), (x2.lvE hE').le old, x3, fun y => by omega, x5⟩
  · have q : D n = some e := q
    by_cases c : n < N1
    · rw [lo c] at q; exact hp.al.1 n e q
    · rw [hi c] at q; exact h.rows.al.1 n e q
  · have q : D n = some e := q
    by_cases c : n < N1
    · rw [lo c] at q
      rw [hp.fv n e q]; exact ⟨fun y => by omega, fun y => nomatch y⟩
    · rw [hi c] at q; exact h.rows.fv n e q
  · have q : D n = some e := q
    have n0 : N0 < n ∧ n < NE := by
      by_cases c : n < N1
      · rw [lo c] at q; have := hp.rng n e q; omega
      · rw [hi c] at q; have hr := h.rows.Rng q; unfold Rng at hr; omega
    have n16 : n % 16 = 0 := by
      by_cases c : n < N1
      · rw [lo c] at q; exact hp.al.1 n e q
      · rw [hi c] at q; exact h.rows.al.1 n e q
    have z0 := cl n n16 n0.1 n0.2 0 (.inl rfl); have z4 := cl n n16 n0.1 n0.2 4 (by omega); have z8 := cl n n16 n0.1 n0.2 8 (by omega); have z12 := cl n n16 n0.1 n0.2 12 (by omega)
    cases gn : g.D n with
    | some e' =>
      obtain rfl : e' = e := Option.some.inj ((old n e' gn).symm.trans q)
      exact (((h.cells.at_ n e' gn).congr (fun k hk => hk.congr h.log L) z0 z4 z8 z12).mono old).envM hE
    | none =>
      have n1 : n < N1 := Nat.lt_of_not_le fun c => by rw [hi (by omega), gn] at q; exact nomatch q
      obtain ⟨y1, y2⟩ := h.cells.zero n n0.1 n1 n16 gn
      have cm : col n % 8 = 0 := by unfold col; omega
      have w0 : rd m (col n) = 0 := z0.trans (rd_z (k := col n) (by omega) (by rw [show col n - col n % 8 = col n by omega]; exact y1))
      have w4 : rd m (col n + 4) = 0 := z4.trans (rd_z (by omega) (by rw [show col n + 4 - (col n + 4) % 8 = col n by omega]; exact y1))
      have w8 : rd m (col n + 8) = 0 := z8.trans (rd_z (by omega) (by rw [show col n + 8 - (col n + 8) % 8 = col n + 8 by omega]; exact y2))
      have w12 : rd m (col n + 12) = 0 := z12.trans (rd_z (by omega) (by rw [show col n + 12 - (col n + 12) % 8 = col n + 8 by omega]; exact y2))
      exact ⟨by rw [w0]; intro _ c; exact absurd c (by decide), by rw [w0]; intro _ c; exact absurd rfl c, by rw [w4]; intro _ _ c; exact absurd rfl c, by rw [w8]; intro _ _ c; exact absurd rfl c, by rw [w12]; intro _ _ c; exact absurd rfl c,
        by rw [w0]; intro _ _ c; omega, by rw [w4]; intro _ _ c; omega, by rw [w8]; intro _ _ c; omega, by rw [w12]; intro _ _ c; omega⟩
  · have h3 : D n = none := h3
    have g3 : g.D n = none := by
      cases gn : g.D n with
      | none => rfl
      | some e => rw [old n e gn] at h3; exact nomatch h3
    obtain ⟨y1, y2⟩ := h.cells.zero n h1 h2 h16 g3
    exact ⟨(w _ (by unfold col; omega) (by unfold CoreW col; omega)).trans y1, (w _ (by unfold col; omega) (by unfold CoreW col; omega)).trans y2⟩
  · exact (h.walks.congr (w _ (by decide) (by unfold CoreW; decide)) fun j h1 h2 => w j (by omega) (by unfold CoreW; omega)).mono old
  · exact (((h.facts.congr hC fun k hk => w k (by unfold TbW at hk; omega) (by unfold TbW at hk; unfold CoreW; omega)).envM hE).lvE hE').monoD old
  · refine ⟨by rw [w _ (by decide) (by unfold CoreW; decide)]; exact h.opn.len, fun i n q => ?_, fun n T q => ?_⟩
    · have hi' : i < g.op.length := (List.getElem?_eq_some_iff.mp q).1
      have := h.opn.len.2
      obtain ⟨x1, T, x2⟩ := h.opn.at_ i n q
      exact ⟨(rd_congr (by omega) (w _ (by omega) (by unfold CoreW; omega))).trans x1, T, old _ _ x2⟩
    · have q : D n = some (.fvar n T) := q
      by_cases c : n < N1
      · rw [lo c] at q; exact absurd (hp.fv _ _ q) (by simp [Expr.hasFvar])
      · rw [hi c] at q
        have hr := h.rows.Rng q; unfold Rng at hr
        rw [cl n (h.rows.al.1 _ _ q) (by omega) (by omega) 4 (by omega)]; exact h.opn.say n T q
  · exact (h.gch.congr fun j h1 h2 => w j (by omega) (by unfold CoreW; omega)).mono old
  · exact (h.lch.congr fun j h1 h2 => w j (by omega) (by unfold CoreW; omega)).lvE hE'
  · refine (h.rwm.congr h.rows fun j h1 h2 => w j (by omega) (by unfold CoreW; omega)).mono old fun n e q gn => ?_
    have q : D n = some e := q
    have n1 : n < N1 := Nat.lt_of_not_le fun c => by rw [hi (by omega), gn] at q; exact nomatch q
    have n16 : n % 16 = 0 := by rw [lo n1] at q; exact hp.al.1 n e q
    have n0 : N0 < n := by rw [lo n1] at q; exact (hp.rng n e q).1
    exact (cl n n16 n0 (by omega) 12 (by omega)).trans (rd_z (by unfold col; omega) (by rw [show col n + 12 - (col n + 12) % 8 = col n + 8 by unfold col; omega]; exact (h.cells.zero n n0 n1 n16 gn).2))
  · obtain ⟨s⟩ := (h.sld.congr fun j h1 h2 => w j (by omega) (by unfold CoreW; omega)).mono old hE'.ex
    exact ⟨s⟩

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.Core.enter
