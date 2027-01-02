import ConPanqueque.Lift.Checker.ShInv
import ConPanqueque.Lift.Checker.RegionTabs

/-!
# one term more

**`Inv.push`**: a term is made: its row, its cells (0), its slot in the hash table, the next number.  Nothing that was known is lost (`Stp`).
**`Inv.quiet`**: the words that mean nothing by themselves (parameters, budget, the scratch stack) may change.  **`Inv.hash`**: a hash table may be made anew.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

/-! ## What may change while the core works -/

/-- The top of the scratch stack. -/
def ssp (m : W → W) : Nat := (m (nw 68719477760)).toNat

/-- **A step**: terms, atoms and walks are only added; the same variables are open, at the same places; the scratch stack is as it was up to its top. -/
structure Stp (m m' : W → W) (g g' : Gs) : Prop where
  D : Le g.D g'.D
  A : g.A.Ext g'.A
  gn : g.gn ≤ g'.gn
  wk : ∀ x, x ≤ g.gn → g'.wk x = g.wk x
  op : g'.op = g.op
  pl : ∀ n T, g.D n = some (.fvar n T) → rd m' (col n + 4) = rd m (col n + 4)
  top : m' (nw 68719477760) = m (nw 68719477760)
  ss : ∀ k, 143881404416 ≤ k → k < ssp m → k < 148176371712 → m' (nw k) = m (nw k)

/-- The parameters of a walk, and the budget of a match. -/
def Par (k : Nat) : Prop := k = 68720001024 ∨ k = 68720001032 ∨ k = 68720001040 ∨ k = 68720001056 ∨ k = 68720001128 ∨ k = 68720001168

/-- **A quiet step**: also no walk was begun, and the whole stack is as it was. -/
structure Stq (m m' : W → W) (g g' : Gs) : Prop extends Stp m m' g g' where
  par : ∀ k, Par k → m' (nw k) = m (nw k)
  all : ∀ k, 143881404416 ≤ k → k < 148176371712 → m' (nw k) = m (nw k)
  gn' : g'.gn = g.gn
  wk' : g'.wk = g.wk

section
variable {m m' m'' : W → W} {g g' g'' : Gs}

theorem Stp.refl (m : W → W) (g : Gs) : Stp m m g g := ⟨Le.refl _, Atoms.Ext.refl _, Nat.le_refl _, fun _ _ => rfl, rfl, fun _ _ _ => rfl, rfl, fun _ _ _ _ => rfl⟩
theorem Stq.refl (m : W → W) (g : Gs) : Stq m m g g := ⟨Stp.refl m g, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩

theorem Stp.trans (h : Stp m m' g g') (h' : Stp m' m'' g' g'') : Stp m m'' g g'' :=
  ⟨h.D.trans h'.D, h.A.trans h'.A, Nat.le_trans h.gn h'.gn, fun x hx => (h'.wk x (Nat.le_trans hx h.gn)).trans (h.wk x hx), h'.op.trans h.op,
    fun n T hn => (h'.pl n T (h.D _ _ hn)).trans (h.pl n T hn), h'.top.trans h.top,
    fun k h1 h2 h3 => (h'.ss k h1 (by unfold ssp at *; rw [h.top]; exact h2) h3).trans (h.ss k h1 h2 h3)⟩

theorem Stq.trans (h : Stq m m' g g') (h' : Stq m' m'' g' g'') : Stq m m'' g g'' :=
  ⟨h.toStp.trans h'.toStp, fun k hk => (h'.par k hk).trans (h.par k hk), fun k h1 h2 => (h'.all k h1 h2).trans (h.all k h1 h2), h'.gn'.trans h.gn', h'.wk'.trans h.wk'⟩
end

/-- **A step that leaves the whole stack as it was**; walks may have been begun, and the parameters are anything. -/
structure Sta (m m' : W → W) (g g' : Gs) : Prop extends Stp m m' g g' where
  all : ∀ k, 143881404416 ≤ k → k < 148176371712 → m' (nw k) = m (nw k)

theorem Stq.sta {m m' : W → W} {g g' : Gs} (h : Stq m m' g g') : Sta m m' g g' := ⟨h.toStp, h.all⟩
theorem Sta.refl (m : W → W) (g : Gs) : Sta m m g g := (Stq.refl m g).sta
theorem Sta.trans {m m' m'' : W → W} {g g' g'' : Gs} (h : Sta m m' g g') (h' : Sta m' m'' g' g'') : Sta m m'' g g'' := ⟨h.toStp.trans h'.toStp, fun k h1 h2 => (h'.all k h1 h2).trans (h.all k h1 h2)⟩

/-- **A step with walks of its own**: the parameters and the whole stack are as they were, walks may have been begun and ended. -/
structure Stw (m m' : W → W) (g g' : Gs) : Prop extends Sta m m' g g' where
  par : ∀ k, Par k → m' (nw k) = m (nw k)

theorem Stq.stw {m m' : W → W} {g g' : Gs} (h : Stq m m' g g') : Stw m m' g g' := ⟨h.sta, h.par⟩
theorem Stw.refl (m : W → W) (g : Gs) : Stw m m g g := (Stq.refl m g).stw
theorem Stw.trans {m m' m'' : W → W} {g g' g'' : Gs} (h : Stw m m' g g') (h' : Stw m' m'' g' g'') : Stw m m'' g g'' := ⟨h.toSta.trans h'.toSta, fun k hk => (h'.par k hk).trans (h.par k hk)⟩

/-! ## Parts of the invariant under more terms -/

section
variable {C : Ctx} {env : Env} {m m' : W → W} {D D' : Nat → Option Expr} {A A' : Atoms} {B sk sn : Nat}

theorem Walks.mono {wk : Nat → Option Mng} {gn : Nat} (h : Walks m D wk gn) (hD : Le D D') : Walks m D' wk gn :=
  ⟨h.num, h.new, fun i hi => ⟨(h.slot i hi).1, fun φ h1 e k h2 h3 h4 => by
    obtain ⟨E, R, q1, q2, q3⟩ := (h.slot i hi).2 φ h1 e k h2 h3 h4
    exact ⟨E, R, hD _ _ q1, hD _ _ q2, q3⟩⟩⟩

theorem instE_ext (hA : A.Ext A') {i : Nat} (hi : i < A.nin) (e : Expr) : instE A' i e = instE A i e := by unfold instE; rw [hA.inst i hi]

theorem Facts.mono (h : Facts C env m D A) (hA : A.Ext A') (hD : Le D D') : Facts C env m D' A' := by
  obtain ⟨⟨f1, a1, b1⟩, ⟨f2, a2, b2⟩, h3, ⟨f4, a4, b4⟩, ⟨f5, a5, b5, c5⟩⟩ := h
  refine ⟨⟨f1, a1, fun i e h1 h2 h3 => ?_⟩, ⟨f2, a2, fun a b h1 h2 h3 h4 => ?_⟩, h3, ⟨f4, a4, fun i s u h1 h2 h3 h4 => ?_⟩, ⟨f5, a5, fun e t h1 h2 h3 h4 => ?_, fun c i h1 h2 h3 => ?_⟩⟩
  · obtain ⟨q1, E, r, q2, q3, q4, q5, q6⟩ := b1 i e h1 h2 h3
    exact ⟨Nat.lt_of_lt_of_le q1 hA.nin, E, r, q2, hD _ _ q3, q4, q5, by rw [instE_ext hA q1]; exact hD _ _ q6⟩
  · obtain ⟨E, F, q1, q2, q3⟩ := b2 a b h1 h2 h3 h4
    exact ⟨E, F, hD _ _ q1, hD _ _ q2, q3⟩
  · obtain ⟨U, r, q1, q2, q3, q4⟩ := b4 i s u h1 h2 h3 h4
    exact ⟨U, r, hD _ _ q1, q2, q3, by rw [hA.name]; exact q4.mono hD⟩
  · obtain ⟨E, T, q1, q2, q3⟩ := b5 e t h1 h2 h3 h4
    exact ⟨E, T, hD _ _ q1, hD _ _ q2, q3⟩
  · obtain ⟨s, us, entry, q1, q2, q3⟩ := c5 c i h1 h2 h3
    exact ⟨s, us, entry, hD _ _ q1, q2, q3⟩

/-- Where a table of facts lies. -/
def Lays (C : Ctx) : Prop := T64.Lay C tSCL.d tSCL.p tSCL.cap ∧ T64.Lay C tSCP.d tSCP.p tSCP.cap ∧ T64.Lay C tSCE.d tSCE.p tSCE.cap ∧ T64.Lay C tSCF.d tSCF.p tSCF.cap ∧ T64.Lay C tSCK.d tSCK.p tSCK.cap

theorem lay_of (hD : Dm C) {d p cap : Nat} (hc : cap ≤ 28) (p8 : p % 8 = 0) (d8 : d % 8 = 0) (p1 : 2 ^ 30 ≤ p) (p2 : p + 32 * 2 ^ cap ≤ 335007449088) (d1 : 2 ^ 30 ≤ d) (d2 : d + 64 ≤ p) : T64.Lay C (nw d) (nw p) cap := by
  have hp : 0 < 2 ^ cap := Nat.two_pow_pos _
  have ep : (nw p).toNat = p := nw64 (by omega)
  have ed : (nw d).toNat = d := nw64 (by omega)
  refine ⟨hc, by rw [ep]; exact p8, by rw [ep]; omega, fun a h1 h2 h3 => ?_, by rw [ed]; exact d8, by rw [ed]; omega, fun a h1 h2 h3 => ?_, by unfold Apart; rw [ep, ed]; omega⟩
  · rw [← nw_self a]; rw [ep] at h2 h3; exact hD _ h1 (by omega) (by omega)
  · rw [← nw_self a]; rw [ed] at h2 h3; exact hD _ h1 (by omega) (by omega)

theorem lays (hD : Dm C) : Lays C :=
  ⟨lay_of hD (d := 68720001280) (p := 227903799296) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
   lay_of hD (d := 68720001344) (p := 228977541120) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
   lay_of hD (d := 68720001408) (p := 231125024768) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
   lay_of hD (d := 68720001472) (p := 233272508416) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
   lay_of hD (d := 68720001536) (p := 235419992064) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- The words of the tables of facts. -/
def TbW (k : Nat) : Prop := (68720001280 ≤ k ∧ k < 68720001600) ∨ (227903799296 ≤ k ∧ k < 237567475712)

theorem own_tb {d p cap : Nat} (d2 : d + 64 < 2 ^ 64) (p2 : p + 32 * 2 ^ cap < 2 ^ 64) {a : W} (h : T64.Own (nw d) (nw p) cap a) : (d ≤ a.toNat ∧ a.toNat < d + 64) ∨ (p ≤ a.toNat ∧ a.toNat < p + 32 * 2 ^ cap) := by
  have hp : 0 < 2 ^ cap := Nat.two_pow_pos _
  unfold T64.Own at h
  rwa [show (nw d).toNat = d from nw64 (by omega), show (nw p).toNat = p from nw64 (by omega)] at h

theorem Facts.congr (hC : Dm C) (h : Facts C env m D A) (e : ∀ k, TbW k → m' (nw k) = m (nw k)) : Facts C env m' D A := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := lays hC
  obtain ⟨⟨f1, a1, b1⟩, ⟨f2, a2, b2⟩, ⟨f3, a3⟩, ⟨f4, a4, b4⟩, ⟨f5, a5, b5⟩⟩ := h
  have e' : ∀ a : W, TbW a.toNat → m' a = m a := fun a ha => by rw [← nw_self a]; exact e _ ha
  refine ⟨⟨f1, T64.Map64.frame l1 a1 fun a ha => e' a ?_, b1⟩, ⟨f2, T64.Map64.frame l2 a2 fun a ha => e' a ?_, b2⟩, ⟨f3, T64.Map64.frame l3 a3 fun a ha => e' a ?_⟩, ⟨f4, T64.Map64.frame l4 a4 fun a ha => e' a ?_, b4⟩, ⟨f5, T64.Map64.frame l5 a5 fun a ha => e' a ?_, b5⟩⟩
  · have := own_tb (d := 68720001280) (p := 227903799296) (cap := 25) (by decide) (by decide) ha; unfold TbW; omega
  · have := own_tb (d := 68720001344) (p := 228977541120) (cap := 26) (by decide) (by decide) ha; unfold TbW; omega
  · have := own_tb (d := 68720001408) (p := 231125024768) (cap := 26) (by decide) (by decide) ha; unfold TbW; omega
  · have := own_tb (d := 68720001472) (p := 233272508416) (cap := 26) (by decide) (by decide) ha; unfold TbW; omega
  · have := own_tb (d := 68720001536) (p := 235419992064) (cap := 26) (by decide) (by decide) ha; unfold TbW; omega
end

/-- The open variables stay open. -/
theorem Stp.ops {m m' : W → W} {g g' : Gs} (h : Stp m m' g g') (ho : Opn m g.D g.op) (q : OpnS m g.op) : OpnS m' g.op := fun i n hi => by
  obtain ⟨-, T, hT⟩ := ho.at_ i n hi
  rw [h.pl n T hT]; exact q i n hi

/-! ## Words that mean nothing by themselves -/

/-- Parameters, budget, the scratch stack, the numbers at which the hash tables grow. -/
def Qt (k : Nat) : Prop := (68720001024 ≤ k ∧ k < 68720001080) ∨ k = 68720001096 ∨ k = 68720001112 ∨ k = 68720001128 ∨ k = 68720001160 ∨ k = 68720001168 ∨ k = 68719477760 ∨ (143881404416 ≤ k ∧ k < 148176371712)

section
variable {p : Pm} {m m' : W → W} {g : Gs}

theorem Inv.quiet (hP : Fr p.P) (hC : Dm p.C) (h : Inv p m g) (e : ∀ k, k < 2 ^ 64 → ¬ Qt k → m' (nw k) = m (nw k)) : Inv p m' g := by
  have hL : ∀ j, j = 68720001136 ∨ (246960619520 ≤ j ∧ j < 247497490432) → m' (nw j) = m (nw j) := fun j hj => e j (by omega) (by unfold Qt; omega)
  have hc : ∀ j, col N0 ≤ j → j < col NE → m' (nw j) = m (nw j) := fun j h1 h2 => by unfold col at h1 h2; exact e j (by omega) (by unfold Qt; omega)
  exact ⟨hP _ _ _ h.old fun k hk hn => e k hk fun q => hn (by unfold Qt at q; unfold OwnK; omega), h.perm,
    h.rows.frame (Atoms.Ext.refl _) fun k h1 h2 => e k (by omega) (by unfold Qt; omega),
    by rw [e _ (by decide) (by unfold Qt; omega)]; exact h.nk, by rw [e _ (by decide) (by unfold Qt; omega)]; exact h.nn,
    h.cells.congr h.rows h.log hL hc,
    h.hk.congr (Nat.le_refl _) (by decide) (e _ (by decide) (by unfold Qt; omega)) fun j h1 h2 => e j (by omega) (by unfold Qt; omega),
    h.hn.congr (Nat.le_refl _) (by decide) (e _ (by decide) (by unfold Qt; omega)) fun j h1 h2 => e j (by omega) (by unfold Qt; omega),
    h.walks.congr (e _ (by decide) (by unfold Qt; omega)) fun j h1 h2 => e j (by omega) (by unfold Qt; omega),
    h.facts.congr hC fun k hk => by unfold TbW at hk; exact e k (by omega) (by unfold Qt; omega),
    h.opn.congr h.rows (e _ (by decide) (by unfold Qt; omega)) (fun j h1 h2 => e j (by omega) (by unfold Qt; omega)) hc,
    h.log.congr hL,
    h.gch.congr fun j h1 h2 => e j (by omega) (by unfold Qt; omega), h.lch.congr fun j h1 h2 => e j (by omega) (by unfold Qt; omega),
    h.rwm.congr h.rows hc, h.sld.congr fun j h1 h2 => e j (by omega) (by unfold Qt; omega)⟩

/-- The words of the hash tables, of the last terms and of the last lists. -/
def HsW (k : Nat) : Prop := k = 68720001088 ∨ k = 68720001096 ∨ k = 68720001152 ∨ k = 68720001160 ∨ (243739394048 ≤ k ∧ k < 244276264960) ∨ (244813135872 ≤ k ∧ k < 245350006784) ∨ (240518168576 ≤ k ∧ k < 240786669568)

theorem Inv.hash (hP : Fr p.P) (hC : Dm p.C) (h : Inv p m g) (e : ∀ k, k < 2 ^ 64 → ¬ HsW k → m' (nw k) = m (nw k))
    (hk : Hsh m' 244813135872 N1 g.sk 68720001152) (hn : Hsh m' 243739394048 N3 g.sn 68720001088) (hg : Gch m' g.D) (hl : Lch m' g.A) : Inv p m' g := by
  have hL : ∀ j, j = 68720001136 ∨ (246960619520 ≤ j ∧ j < 247497490432) → m' (nw j) = m (nw j) := fun j hj => e j (by omega) (by unfold HsW; omega)
  have hc : ∀ j, col N0 ≤ j → j < col NE → m' (nw j) = m (nw j) := fun j h1 h2 => by unfold col at h1 h2; exact e j (by omega) (by unfold HsW; omega)
  exact ⟨hP _ _ _ h.old fun k hk hn => e k hk fun q => hn (by unfold HsW at q; unfold OwnK; omega), h.perm,
    h.rows.frame (Atoms.Ext.refl _) fun k h1 h2 => e k (by omega) (by unfold HsW; omega),
    by rw [e _ (by decide) (by unfold HsW; omega)]; exact h.nk, by rw [e _ (by decide) (by unfold HsW; omega)]; exact h.nn,
    h.cells.congr h.rows h.log hL hc, hk, hn,
    h.walks.congr (e _ (by decide) (by unfold HsW; omega)) fun j h1 h2 => e j (by omega) (by unfold HsW; omega),
    h.facts.congr hC fun k hk => by unfold TbW at hk; exact e k (by omega) (by unfold HsW; omega),
    h.opn.congr h.rows (e _ (by decide) (by unfold HsW; omega)) (fun j h1 h2 => e j (by omega) (by unfold HsW; omega)) hc,
    h.log.congr hL,
    hg, hl, h.rwm.congr h.rows hc, h.sld.congr fun j h1 h2 => e j (by omega) (by unfold HsW; omega)⟩

/-- Such a change is a quiet step, if the parameters and the stack are not touched. -/
theorem Stq.of_eq (h : Inv p m g) (e : ∀ k, k < 2 ^ 64 → (Par k ∨ k = 68719477760 ∨ (143881404416 ≤ k ∧ k < 148176371712) ∨ (col N0 ≤ k ∧ k < col NE)) → m' (nw k) = m (nw k)) : Stq m m' g g :=
  ⟨⟨Le.refl _, Atoms.Ext.refl _, Nat.le_refl _, fun _ _ => rfl, rfl, fun n T hn => rd_col (fun j h1 h2 => e j (by unfold col at h2; omega) (.inr (.inr (.inr ⟨h1, h2⟩)))) (h.rows.Rng hn) (.inr (.inl rfl)),
    e _ (by decide) (.inr (.inl rfl)), fun k h1 _ h2 => e k (by omega) (.inr (.inr (.inl ⟨h1, h2⟩)))⟩,
    fun k hk => e k (by unfold Par at hk; omega) (.inl hk), fun k h1 h2 => e k (by omega) (.inr (.inr (.inl ⟨h1, h2⟩))), rfl, rfl⟩

/-- The parameters of the walks may be set. -/
theorem Inv.par (hP : Fr p.P) (hC : Dm p.C) (h : Inv p m g) (e : ∀ k, k < 2 ^ 64 → ¬ Par k → m' (nw k) = m (nw k)) : Inv p m' g ∧ Sta m m' g g :=
  ⟨h.quiet hP hC fun k hk hn => e k hk fun c => hn (by unfold Par at c; unfold Qt; omega),
    ⟨⟨Le.refl _, Atoms.Ext.refl _, Nat.le_refl _, fun _ _ => rfl, rfl, fun n T hn => rd_col (fun j h1 h2 => e j (by unfold col at h2; omega) (by unfold col at h1; unfold Par; omega)) (h.rows.Rng hn) (.inr (.inl rfl)),
      e _ (by decide) (by unfold Par; omega), fun k h1 _ h2 => e k (by omega) (by unfold Par; omega)⟩, fun k h1 h2 => e k (by omega) (by unfold Par; omega)⟩⟩
end

/-! ## A new term -/

/-- One more row. -/
theorem Rows.push {m m' : W → W} {D : Nat → Option Expr} {A : Atoms} {B sk sn sk' sn' n a b c t rg : Nat} {e : Expr} (h : Rows m D A B sk sn)
    (hn : (n = sk ∧ sk' = sk + 16 ∧ sn' = sn ∧ n < N3) ∨ (n = sn ∧ sk' = sk ∧ sn' = sn + 16 ∧ n < NE))
    (hw : Rw m' n a b c t 0 rg) (hr : Rd D A n t a b c e) (hg : rg = NM.rng e) (hf : N3 < n ↔ e.hasFvar = true)
    (o : ∀ k, N0 ≤ k → k < NE → k ≠ n → k ≠ n + 8 → m' (nw k) = m (nw k)) : D n = none ∧ Rows m' (put D n e) A B sk' sn' := by
  have h1 := h.hB; have h2 := h.hk; have h3 := h.hn; have h4 := h.al.2
  have hnone : D n = none := by
    cases q : D n with
    | none => rfl
    | some x => rcases h.rng n x q with r | r | r <;> omega
  refine ⟨hnone, ?_⟩
  have hL : Le D (put D n e) := Le.put hnone
  refine ⟨fun i x q => ?_, fun i q1 q2 q0 => ?_, fun i q1 q2 q0 => ?_, fun i q1 q2 q0 => ?_, h1, by omega, by omega, fun i x q => ?_, ⟨fun i x q => ?_, by omega⟩, fun i x q => ?_⟩
  · by_cases c : i = n
    · omega
    · rw [put_ne c] at q; rcases h.rng i x q with r | r | r <;> omega
  · by_cases c : i = n
    · rw [c, put_self]; exact .inl (Option.some_ne_none _)
    · rw [put_ne c]
      exact (h.all1 i q1 q2 q0).imp id fun ⟨a', b', c', t', fl', rg', w, q⟩ => ⟨a', b', c', t', fl', rg', w.congr (o _ (by omega) (by omega) (by omega) (by omega)) (o _ (by omega) (by omega) (by omega) (by omega)),
        q.mono fun j hj e => by rw [put_ne (by omega)]; exact e⟩
  · by_cases c : i = n
    · rw [c, put_self]; exact Option.some_ne_none _
    · rw [put_ne c]; exact h.all2 i q1 (by omega) q0
  · by_cases c : i = n
    · rw [c, put_self]; exact Option.some_ne_none _
    · rw [put_ne c]; exact h.all3 i q1 (by omega) q0
  · by_cases c' : i = n
    · subst c'
      rw [put_self] at q; obtain rfl := Option.some.inj q
      exact ⟨a, b, c, t, 0, rg, hw, hr.mono (Atoms.Ext.refl _) hL, hg, fun _ => by omega, fun _ => rfl⟩
    · rw [put_ne c'] at q
      obtain ⟨a', b', c'', t', fl', rg', w, r, s⟩ := h.row i x q
      have hi := h.Rng q; unfold Sh.Rng at hi
      exact ⟨a', b', c'', t', fl', rg', w.congr (o _ (by omega) (by omega) (by omega) (by omega)) (o _ (by omega) (by omega) (by omega) (by omega)), r.mono (Atoms.Ext.refl _) hL, s⟩
  · by_cases c : i = n
    · omega
    · rw [put_ne c] at q; exact h.al.1 i x q
  · by_cases c : i = n
    · subst c
      rw [put_self] at q; obtain rfl := Option.some.inj q; exact hf
    · rw [put_ne c] at q; exact h.fv i x q

section
variable {p : Pm} {m m' : W → W} {g : Gs}

/-- Slots may be given the new number. -/
theorem Hsh.push {T lo nx sh : Nat} (h : Hsh m T lo nx sh) (hlo : lo < nx) (h16 : nx % 16 = 0) (e1 : m' (nw sh) = m (nw sh)) (e : ∀ i, i < 2 ^ 27 → rd m' (T + 4 * i) = rd m (T + 4 * i) ∨ rd m' (T + 4 * i) = nx) : Hsh m' T lo (nx + 16) sh := by
  obtain ⟨bits, b1, b2, b3, b4⟩ := h.ex
  refine ⟨bits, b1, b2, by rw [e1]; exact b3, fun i hi => ?_⟩
  have hp : 2 ^ bits ≤ 2 ^ 27 := Nat.pow_le_pow_right (by decide) b2
  rcases e i (by omega) with c | c
  · rw [c]; exact (b4 i hi).imp id fun ⟨c1, c2⟩ => ⟨c1, by omega, c2.2⟩
  · rw [c]; exact .inr ⟨hlo, by omega, h16⟩

/-- **A term is made**, in one of the two ranges (`T`: its hash table, `cn`: the cell of the next number). -/
theorem Inv.push (hP : Fr p.P) (hC : Dm p.C) (h : Inv p m g) {n a b c t rg sk' sn' T cn lo : Nat} {e : Expr}
    (hn : (n = g.sk ∧ sk' = g.sk + 16 ∧ sn' = g.sn ∧ n < N3 ∧ T = 244813135872 ∧ cn = 68720001144 ∧ lo = N1) ∨ (n = g.sn ∧ sk' = g.sk ∧ sn' = g.sn + 16 ∧ n < NE ∧ T = 243739394048 ∧ cn = 68720001080 ∧ lo = N3))
    (hw : Rw m' n a b c t 0 rg) (hr : Rd g.D g.A n t a b c e) (hg : rg = NM.rng e) (hf : N3 < n ↔ e.hasFvar = true)
    (c0 : m' (nw (col n)) = 0) (c8 : m' (nw (col n + 8)) = 0) (ecn : m' (nw cn) = nw (n + 16))
    (ei : ∀ i, i < 2 ^ 27 → rd m' (T + 4 * i) = rd m (T + 4 * i) ∨ rd m' (T + 4 * i) = n)
    (o : ∀ k, k < 2 ^ 64 → ¬ (T ≤ k ∧ k < T + 536870912) → k ≠ cn → k ≠ n → k ≠ n + 8 → k ≠ col n → k ≠ col n + 8 → m' (nw k) = m (nw k)) :
    Inv p m' { g with D := put g.D n e, sk := sk', sn := sn' } ∧ Stq m m' g { g with D := put g.D n e, sk := sk', sn := sn' } := by
  have r1 := h.rows.hB; have r2 := h.rows.hk; have r3 := h.rows.hn; have r4 := h.rows.al.2
  have hT : (T = 244813135872 ∧ cn = 68720001144 ∧ N1 < n ∧ n < N3) ∨ (T = 243739394048 ∧ cn = 68720001080 ∧ N3 < n ∧ n < NE) := by omega
  unfold col at c0 c8 o
  obtain ⟨hnone, hR⟩ := h.rows.push (sk' := sk') (sn' := sn') (by omega) hw hr hg hf fun k h1 h2 h3 h4 => o k (by omega) (by omega) (by omega) h3 h4 (by omega) (by omega)
  have hD : Le g.D (put g.D n e) := Le.put hnone
  have hL : ∀ j, j = 68720001136 ∨ (246960619520 ≤ j ∧ j < 247497490432) → m' (nw j) = m (nw j) := fun j hj => o j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hcl : ∀ i x, g.D i = some x → ∀ q, q = 0 ∨ q = 4 ∨ q = 8 ∨ q = 12 → rd m' (col i + q) = rd m (col i + q) := fun i x hi q hq => by
    have hne : i ≠ n := fun c => by rw [c, hnone] at hi; exact nomatch hi
    have hr := h.rows.Rng hi; unfold Rng at hr
    unfold col
    exact rd_congr (by omega) (o _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have hz : ∀ q, q = 0 ∨ q = 4 ∨ q = 8 ∨ q = 12 → rd m' (col n + q) = 0 := fun q hq => by
    unfold rd col
    rcases hq with rfl | rfl | rfl | rfl
    · rw [ite_eq_left (by omega), Nat.add_zero, c0]; rfl
    · rw [ite_eq_right (by omega), show 246960621568 + n + 4 - 4 = 246960621568 + n by omega, c0]; rfl
    · rw [ite_eq_left (by omega), c8]; rfl
    · rw [ite_eq_right (by omega), show 246960621568 + n + 12 - 4 = 246960621568 + n + 8 by omega, c8]; rfl
  refine ⟨⟨hP _ _ _ h.old fun k hk hn => o k hk ?_ ?_ ?_ ?_ ?_ ?_, h.perm.trans hD, hR, ?_, ?_, ⟨fun i x hi => ?_, fun i h1 h2 h0 h3 => ?_⟩, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, h.log.congr hL,
    (h.gch.congr fun k h1 h2 => o k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mono hD, h.lch.congr fun k h1 h2 => o k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    ⟨h.rwm.z, fun i x hi hr => ?_⟩, (h.sld.congr fun k h1 h2 => o k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mono hD (Atoms.Ext.refl _)⟩,
    ⟨⟨hD, Atoms.Ext.refl _, Nat.le_refl _, fun _ _ => rfl, rfl, fun n T hn => hcl n _ hn 4 (.inr (.inl rfl)), o _ (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), fun k h1 _ h2 => o k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩,
      fun k hk => by unfold Par at hk; exact o k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), fun k h1 h2 => o k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), rfl, rfl⟩⟩
  · unfold OwnK at hn; omega
  · unfold OwnK at hn; omega
  · unfold OwnK at hn; omega
  · unfold OwnK at hn; omega
  · unfold OwnK at hn; omega
  · unfold OwnK at hn; omega
  · show m' _ = nw sk'
    rcases hn with ⟨q1, q2, q3, q4, q5, q6, q7⟩ | ⟨q1, q2, q3, q4, q5, q6, q7⟩
    · rw [← q6, ecn, q1, q2]
    · rw [q2, ← h.nk]; exact o _ (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · show m' _ = nw sn'
    rcases hn with ⟨q1, q2, q3, q4, q5, q6, q7⟩ | ⟨q1, q2, q3, q4, q5, q6, q7⟩
    · rw [q3, ← h.nn]; exact o _ (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [← q6, ecn, q1, q3]
  · show Cell p.env m' (put g.D n e) i x
    by_cases c : i = n
    · subst c
      have z0 := hz 0 (.inl rfl); have z4 := hz 4 (.inr (.inl rfl)); have z8 := hz 8 (.inr (.inr (.inl rfl))); have z12 := hz 12 (.inr (.inr (.inr rfl)))
      rw [Nat.add_zero] at z0
      constructor
      · rw [z0]; intro _ c; exact absurd c (by decide)
      · rw [z0]; intro _ c; exact absurd rfl c
      · rw [z4]; intro _ _ c; exact absurd rfl c
      · rw [z8]; intro _ _ c; exact absurd rfl c
      · rw [z12]; intro _ _ c; exact absurd rfl c
      · intro c; omega
      · intro c; omega
      · intro c; omega
      · intro c; omega
    · have hi : put g.D n e i = some x := hi
      rw [put_ne c] at hi
      have q := hcl i x hi
      exact ((h.cells.at_ i x hi).congr (fun k hk => hk.congr h.log hL) (q 0 (.inl rfl)) (q 4 (.inr (.inl rfl))) (q 8 (.inr (.inr (.inl rfl)))) (q 12 (.inr (.inr (.inr rfl))))).mono hD
  · unfold col
    rw [o _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), o _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact h.cells.zero i h1 h2 h0 (by have h3 : put g.D n e i = none := h3; rwa [put_ne (by omega)] at h3)
  · show Hsh m' 244813135872 N1 sk' 68720001152
    rcases hn with ⟨q1, q2, q3, q4, q5, q6, q7⟩ | ⟨q1, q2, q3, q4, q5, q6, q7⟩
    · subst q5 q7 q2 q1
      exact h.hk.push (by omega) (by omega) (o _ (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) ei
    · rw [q2]
      exact h.hk.congr (Nat.le_refl _) (by decide) (o _ (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) fun k h1 h2 => o k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · show Hsh m' 243739394048 N3 sn' 68720001088
    rcases hn with ⟨q1, q2, q3, q4, q5, q6, q7⟩ | ⟨q1, q2, q3, q4, q5, q6, q7⟩
    · rw [q3]
      exact h.hn.congr (Nat.le_refl _) (by decide) (o _ (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) fun k h1 h2 => o k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · subst q5 q7 q3 q1
      exact h.hn.push (by omega) (by omega) (o _ (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) ei
  · exact (h.walks.congr (o _ (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) fun k h1 h2 => o k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mono hD
  · exact (h.facts.congr hC fun k hk => by unfold TbW at hk; exact o k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mono (Atoms.Ext.refl _) hD
  · show m' _ = nw g.op.length ∧ _
    rw [o _ (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.opn.len
  · intro i k hi
    have hi : g.op[i]? = some k := hi
    obtain ⟨q1, T', q2⟩ := h.opn.at_ i k hi
    have := h.opn.len.2; have := (List.getElem?_eq_some_iff.mp hi).1
    refine ⟨?_, T', hD _ _ q2⟩
    rw [rd_congr (m' := m') (m := m) (by omega) (o _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]; exact q1
  · intro k T' hk
    have hk : put g.D n e k = some (.fvar k T') := hk
    by_cases c : k = n
    · subst c; rw [hz 4 (.inr (.inl rfl))]; exact fun c => absurd rfl c
    · rw [put_ne c] at hk
      rw [hcl k _ hk 4 (.inr (.inl rfl))]; exact h.opn.say k T' hk
  · have hi : put g.D n e i = some x := hi
    by_cases c : i = n
    · subst c; rw [hz 12 (.inr (.inr (.inr rfl)))]; exact ⟨Nat.zero_le _, fun φ q => by have q : g.wk 0 = some φ := q; rw [h.rwm.z] at q; exact nomatch q⟩
    · rw [put_ne c] at hi
      have q0 := hcl i x hi 0 (.inl rfl)
      rw [Nat.add_zero] at q0
      rw [q0, hcl i x hi 8 (.inr (.inr (.inl rfl))), hcl i x hi 12 (.inr (.inr (.inr rfl)))]
      exact ⟨(h.rwm.at_ i x hi hr).1, fun φ q => let ⟨R, r1, r2⟩ := (h.rwm.at_ i x hi hr).2 φ q; ⟨R, hD _ _ r1, r2⟩⟩
end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.Inv.quiet
#print axioms ConPanqueque.Lift.Sh.Inv.hash
#print axioms ConPanqueque.Lift.Sh.Inv.push
