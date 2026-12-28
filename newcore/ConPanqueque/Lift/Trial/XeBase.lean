import ConPanqueque.Lift.Trial.RecInv

/-!
# Trial: the entries of the engine for the record checkers

What the entries `xe_*` (`60_xo.pk`) keep of their own: the context of the judgement at hand (`G_XD`, the array `XCN`) and four memo tables (`XoOK`).  **`xc_begin_wp`**: the
start of a judgement empties them and resets the cells of the engine that belong to one judgement.  `EPre.xo`: the engine does not see the record checkers' memory.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt)

variable {σ : Type}

/-- The memory of the record checkers' entries. -/
def XoR (q : W) : Prop := (68719478272 ≤ q.toNat ∧ q.toNat < 68719478336) ∨ (68719482240 ≤ q.toNat ∧ q.toNat < 68719482496) ∨ (224682573824 ≤ q.toNat ∧ q.toNat < 226427404288) ∨
  (287762808832 ≤ q.toNat ∧ q.toNat < 287763070976) ∨ q.toNat = 68719478352

theorem XoR.g {q : W} (h : XoR q) : AreaG q := by unfold XoR at h; unfold AreaG; omega

/-- `T_XAB`, `T_XRB`, `T_XSC`, `T_XSB`. -/
def xTabs : List T64.Tb := [⟨68719482240, 224682573824, 24⟩, ⟨68719482304, 225219444736, 24⟩, ⟨68719482368, 225756315648, 22⟩, ⟨68719482432, 225890533376, 24⟩]

theorem xLay {C : Ctx} (hD : DomAll C) : ∀ t ∈ xTabs, T64.Lay C t.d t.p t.cap := by
  have go : ∀ t ∈ xTabs, t.cap ≤ 28 ∧ t.p.toNat % 8 = 0 ∧ t.d.toNat % 8 = 0 ∧ 2 ^ 30 ≤ t.d.toNat ∧ t.d.toNat + 64 ≤ t.p.toNat ∧ t.p.toNat + 32 * 2 ^ t.cap ≤ 335007449088 := by decide
  intro t ht
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := go t ht
  exact ⟨h1, h2, by omega, fun a a1 a2 a3 => hD a a1 (by omega) (by omega), h3, by omega, fun a a1 a2 a3 => hD a a1 (by omega) (by omega), by unfold Apart; omega⟩

theorem xOwn {t : T64.Tb} (ht : t ∈ xTabs) {q : W} (h : T64.Own t.d t.p t.cap q) : XoR q ∧ q.toNat ≠ 68719478280 ∧ ∀ t' ∈ xTabs, T64.Own t'.d t'.p t'.cap q → t' = t := by
  have a1 : (68719482240 : W).toNat = 68719482240 := rfl
  have a2 : (68719482304 : W).toNat = 68719482304 := rfl
  have a3 : (68719482368 : W).toNat = 68719482368 := rfl
  have a4 : (68719482432 : W).toNat = 68719482432 := rfl
  have b1 : (224682573824 : W).toNat = 224682573824 := rfl
  have b2 : (225219444736 : W).toNat = 225219444736 := rfl
  have b3 : (225756315648 : W).toNat = 225756315648 := rfl
  have b4 : (225890533376 : W).toNat = 225890533376 := rfl
  simp only [xTabs, List.mem_cons, List.not_mem_nil, or_false] at ht
  refine ⟨?_, ?_, fun t' ht' h' => ?_⟩
  · unfold XoR; unfold T64.Own at h
    rcases ht with rfl | rfl | rfl | rfl <;> dsimp only at h <;> omega
  · unfold T64.Own at h
    rcases ht with rfl | rfl | rfl | rfl <;> dsimp only at h <;> omega
  · simp only [xTabs, List.mem_cons, List.not_mem_nil, or_false] at ht'
    unfold T64.Own at h h'
    rcases ht with rfl | rfl | rfl | rfl <;> rcases ht' with rfl | rfl | rfl | rfl <;> first | rfl | (exfalso; dsimp only at h h'; omega)

theorem xOwnR {t : T64.Tb} (ht : t ∈ xTabs) {q : W} (h : T64.Own t.d t.p t.cap q) : (68719482240 ≤ q.toNat ∧ q.toNat < 68719482496) ∨ (224682573824 ≤ q.toNat ∧ q.toNat < 226427404288) := by
  have go : ∀ t ∈ xTabs, 68719482240 ≤ t.d.toNat ∧ t.d.toNat + 64 ≤ 68719482496 ∧ 224682573824 ≤ t.p.toNat ∧ t.p.toNat + 32 * 2 ^ t.cap ≤ 226427404288 := by decide
  have := go t ht
  unfold T64.Own at h
  omega

/-- **The state of the entries between two judgements.** -/
structure XoOK (C : Ctx) (m : W → W) : Prop where
  xd : (m 68719478280).toNat ≤ 65536
  tab : ∀ t ∈ xTabs, ∃ f, T64.Map64 C m t.d t.p t.cap f

theorem XoOK.keep {C : Ctx} (hD : DomAll C) {m m' : W → W} (h : XoOK C m) (hm : ∀ q, XoR q → m' q = m q) : XoOK C m' :=
  ⟨by rw [hm _ (by unfold XoR; decide)]; exact h.xd, fun t ht => (h.tab t ht).imp fun _ q => q.frame (xLay hD t ht) fun a ha => hm a (xOwn ht ha).1⟩

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}

/-- Emptying one of the tables. -/
theorem xClear (hD : DomAll C) {s : St σ} (h : XoOK C s.mem) (hf : DropOk s.ffi relName) {t : T64.Tb} (ht : t ∈ xTabs) :
    wp (Nm.l_tab_clear C t.d 8 4) (fun _ s' => SameF s.ffi s'.ffi ∧ (∀ q, ¬ XoR q → s'.mem q = s.mem q) ∧ s'.mem 68719478280 = s.mem 68719478280 ∧ XoOK C s'.mem) X s := by
  obtain ⟨f, hF⟩ := h.tab t ht
  refine (T64.tab_clear_wp (keep := 8) (xLay hD t ht) hF hf).imp (fun _ s' ⟨a1, a2, a3⟩ => ?_) fun _ _ _ x => x
  have e : s'.mem 68719478280 = s.mem 68719478280 := a3 _ fun x => (xOwn ht x).2.1 rfl
  refine ⟨a1, fun q hq => a3 q fun x => hq (xOwn ht x).1, e, by rw [e]; exact h.xd, fun t' ht' => ?_⟩
  by_cases c : t' = t
  · subst c; exact ⟨_, a2⟩
  · exact (h.tab t' ht').imp fun _ q => q.frame (xLay hD t' ht') fun a ha => a3 a fun x => c ((xOwn ht x).2.2 t' ht' ha)

set_option maxRecDepth 8000 in
/-- **The start of a judgement.** -/
theorem xc_begin_wp (hD : DomAll C) {s : St σ} (h : XoOK C s.mem) (hf : DropOk s.ffi relName) :
    wp (Nm.l_xc_begin C) (fun _ s' => SameF s.ffi s'.ffi ∧ (∀ q, ¬ XoR q → ¬ Few q → q ≠ GCHP → s'.mem q = s.mem q) ∧ s'.mem 68719478280 = 0 ∧ XoOK C s'.mem ∧
      s'.mem GSS = 143881404416 ∧ s'.mem GFUEL = 18446744073709551615 ∧ s'.mem SIPN = 0 ∧ s'.mem LSPN = 0 ∧ s'.mem GCHP = 0 ∧ s'.mem 68719477856 = s.mem 68719477856 ∧ s'.mem 68719477864 = s.mem 68719477864) X s := by
  have gl : ∀ q : W, q.toNat % 8 = 0 → 68719476736 ≤ q.toNat → q.toNat < 335007449088 → C.dom q = true := fun q a b c => hD q a (by omega) c
  obtain ⟨d, hd, hd'⟩ : ∃ d, s.mem 68719478280 = nw d ∧ d ≤ 65536 := ⟨_, by unfold nw; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq], h.xd⟩
  have xp : (287762808832 : W).toNat = 287762808832 := rfl
  show wp (Nm.s_xc_begin C).1 _ _ _
  dsimp only [Nm.s_xc_begin]
  refine wp_ev ((ld64_dom (gl _ (by decide) (by decide) (by decide))).trans (congrArg some hd)) (wp_retS ?_)
  refine wp_seqI (fun vs s' => (∃ i, i ≤ d ∧ vs = [ad4 287762808832 d, ad4 287762808832 i, nw d]) ∧ s'.ffi = s.ffi ∧ ∀ q : W, ¬ (287762808832 ≤ q.toNat ∧ q.toNat < 287763070976) → s'.mem q = s.mem q)
    (wp_while (fun vs s' => (∃ i, i ≤ d ∧ vs = [ad4 287762808832 d, ad4 287762808832 i, nw d]) ∧ s'.ffi = s.ffi ∧ ∀ q : W, ¬ (287762808832 ≤ q.toNat ∧ q.toNat < 287763070976) → s'.mem q = s.mem q)
      ?_ ⟨⟨0, Nat.zero_le _, by rw [ad4_zero]; rfl⟩, rfl, fun _ _ => rfl⟩) ?_
  · rintro vs s1 ⟨⟨i, hi, rfl⟩, h1, h2⟩
    refine ⟨_, rfl, fun _ => ⟨⟨i, hi, rfl⟩, h1, h2⟩, fun c => ?_⟩
    have hi : i < d := by
      refine (ad4_lt (p := 287762808832) (by omega) hi).mp (Classical.byContradiction fun x => c ?_)
      show (if ad4 287762808832 i < ad4 287762808832 d then (1 : W) else 0) = 0
      rw [ite_eq_right x]
    have e := ad4_toNat (p := 287762808832) (i := i) (by omega)
    have e8 := align8_toNat (ad4 287762808832 i)
    obtain ⟨m1, w1, -, -, w3⟩ := st32_frame (C := C) (m := s1.mem) (a := ad4 287762808832 i) 0 (by omega) (gl _ (by omega) (by omega) (by omega))
    refine wp_upd (by exact w1) (wp_pure ⟨⟨i + 1, hi, ?_⟩, h1, fun q hq => (w3 q fun x => hq (by rw [x]; omega)).trans (h2 q hq)⟩)
    show [ad4 287762808832 d, ad4 287762808832 i + 4, nw d] = _
    rw [ad4_succ]
  rintro vs s1 ⟨⟨i, -, rfl⟩, h1, h2⟩
  refine wp_upd (by exact st64_dom (gl _ (by decide) (by decide) (by decide))) ?_
  have k1 : XoOK C (upd1 s1.mem 68719478280 0) := by
    refine ⟨by rw [upd1_self]; decide, fun t ht => (h.tab t ht).imp fun _ q => q.frame (xLay hD t ht) fun a ha => ?_⟩
    rw [upd1_ne _ _ (fun e => (xOwn ht ha).2.1 (by rw [e]; rfl))]
    exact h2 a fun x => by have := xOwnR ht ha; omega
  have k2 : ∀ q, ¬ XoR q → upd1 s1.mem 68719478280 0 q = s.mem q := fun q hq => by
    rw [upd1_ne _ _ (fun e => hq (by rw [e]; unfold XoR; decide))]
    exact h2 q fun x => hq (.inr (.inr (.inr (.inl x))))
  have k3 : upd1 s1.mem 68719478280 0 68719478280 = 0 := upd1_self ..
  generalize upd1 s1.mem 68719478280 0 = m1 at k1 k2 k3 ⊢
  refine T64.seq_call ((xClear hD (s := (⟨m1, s1.clock, s1.ffi⟩ : St σ).dec) k1 (by show DropOk s1.ffi _; rw [h1]; exact hf) (t := ⟨68719482240, 224682573824, 24⟩) (by simp [xTabs])).imp ?_ fun _ _ _ x => x)
  rintro _ s2 ⟨a1, a2, a3, a4⟩
  have a1 : SameF s.ffi s2.ffi := by rw [← h1]; exact a1
  refine T64.seq_call ((xClear hD (s := s2.dec) a4 (hf.same a1) (t := ⟨68719482304, 225219444736, 24⟩) (by simp [xTabs])).imp ?_ fun _ _ _ x => x)
  rintro _ s3 ⟨b1, b2, b3, b4⟩
  have b1 := a1.trans b1
  refine T64.seq_call ((xClear hD (s := s3.dec) b4 (hf.same b1) (t := ⟨68719482368, 225756315648, 22⟩) (by simp [xTabs])).imp ?_ fun _ _ _ x => x)
  rintro _ s4 ⟨c1, c2, c3, c4⟩
  have c1 := b1.trans c1
  refine T64.seq_call ((xClear hD (s := s4.dec) c4 (hf.same c1) (t := ⟨68719482432, 225890533376, 24⟩) (by simp [xTabs])).imp ?_ fun _ _ _ x => x)
  rintro _ s5 ⟨d1, d2, d3, d4⟩
  have d1 := c1.trans d1
  have n1 : ∀ q, ¬ XoR q → s5.mem q = s.mem q := fun q hq => (d2 q hq).trans ((c2 q hq).trans ((b2 q hq).trans ((a2 q hq).trans (k2 q hq))))
  have n2 : s5.mem 68719478280 = 0 := d3.trans (c3.trans (b3.trans (a3.trans k3)))
  have D : ∀ {m : W → W} {q w : W}, q.toNat % 8 = 0 → 68719476736 ≤ q.toNat → q.toNat < 335007449088 → st64 C m q w = some (upd1 m q w) := fun a b c => st64_dom (gl _ a b c)
  refine wp_upd (D (by decide) (by decide) (by decide)) (wp_upd (D (by decide) (by decide) (by decide)) (wp_upd (D (by decide) (by decide) (by decide)) (wp_upd (D (by decide) (by decide) (by decide))
    (wp_upd (D (by decide) (by decide) (by decide)) (wp_upd (D (by decide) (by decide) (by decide)) (wp_ev (ld64_dom (gl _ (by decide) (by decide) (by decide))) (wp_upd (D (by decide) (by decide) (by decide)) (wp_pure ?_))))))))
  dsimp only [retQ]
  generalize hv : (upd1 _ _ _ (68719478328 : W) + 1 : W) = v
  refine ⟨d1, fun q q1 q2 q3 => ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, n1 _ (by unfold XoR; decide), n1 _ (by unfold XoR; decide)⟩
  · rw [upd1_ne, upd1_ne, upd1_ne, upd1_ne, upd1_ne, upd1_ne, upd1_ne]
    · exact n1 q q1
    · intro x; subst x; exact q1 (by unfold XoR; decide)
    · intro x; subst x; exact q2 (.inl rfl)
    · exact q3
    · intro x; subst x; exact q2 (.inr (.inl rfl))
    · intro x; subst x; exact q2 (.inr (.inr (.inl rfl)))
    · intro x; subst x; exact q2 (.inr (.inr (.inr (.inr (.inr rfl)))))
    · intro x; subst x; exact q1 (by unfold XoR; decide)
  · exact n2
  · refine ⟨by show (s5.mem 68719478280).toNat ≤ _; rw [n2]; decide, fun t ht => (d4.tab t ht).imp fun _ q => q.frame (xLay hD t ht) fun a ha => ?_⟩
    have r := xOwnR ht ha
    rw [upd1_ne, upd1_ne, upd1_ne, upd1_ne, upd1_ne, upd1_ne, upd1_ne]
    all_goals (intro x; subst x; revert r; decide)
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.xc_begin_wp
