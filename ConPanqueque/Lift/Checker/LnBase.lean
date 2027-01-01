import ConPanqueque.Lift.Checker.NdMk
import ConPanqueque.Lift.Checker.NdFront

/-!
# the lines of the export, preparation

The reader keeps, for every line it has read, the id of the expression, level or name (`FE_XI` and its neighbours).  **`NdM.prs`**: what is known of the nodes does not depend on these words.
**`NdS.push`**: the table with one more node, whatever the order in which the words were written.
-/

namespace ConPanqueque.Lift.Nd
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Front ConPanqueque.Lift.Lvl
open ConLeche
open NM.L2 (Atoms)

variable {σ : Type}

/-- A change in the reader's words. -/
def PrF (m m' : W → W) : Prop := ∀ q, ¬ Prs q → m' q = m q

theorem PrF.refl (m : W → W) : PrF m m := fun _ _ => rfl
theorem PrF.symm {m m' : W → W} (h : PrF m m') : PrF m' m := fun q x => (h q x).symm
theorem PrF.trans {m m' m'' : W → W} (h : PrF m m') (h' : PrF m' m'') : PrF m m'' := fun q x => (h' q x).trans (h q x)

section
variable {C : Ctx} {m m' : W → W} {A : Atoms} {env : Env} {B : Nat} {ps : Nat → List W} {n P : Nat} {sl : Nat → W} {cnt hn : Nat}

theorem PrF.out (h : PrF m m') {q : W} (hq : ¬ (108447924224 ≤ q.toNat ∧ q.toNat < 115964116992) ∧ ¬ (68719483136 ≤ q.toNat ∧ q.toNat < 68719483208) ∧ ¬ (68719483456 ≤ q.toNat ∧ q.toNat < 68719483512) ∧ q.toNat ≠ 68719483392) : m' q = m q := h q fun c => by unfold Prs at c; omega

theorem _root_.ConPanqueque.Lift.Front.Den.prs (h : PrF m m') {N : W} {t : Expr} (hd : Den C m A B N t) : Den C m' A B N t := den_mem (fun q q1 q2 => h.out (by omega)) hd

theorem NdE.prs (hA : DomAll C) (h : NdE C m A env B ps n P) (hB : B ≤ 4026531840) (hf : PrF m m') : NdE C m' A env B ps n P := by
  have e840 : (68719476840 : W).toNat = 68719476840 := rfl
  have e744 : (68719476744 : W).toNat = 68719476744 := rfl
  have e : ∀ q : W, ¬ (108447924224 ≤ q.toNat ∧ q.toNat < 115964116992) → ¬ (68719483136 ≤ q.toNat ∧ q.toNat < 68719483208) ∧ ¬ (68719483456 ≤ q.toNat ∧ q.toNat < 68719483512) ∧ q.toNat ≠ 68719483392 → m' q = m q := fun q x y => hf.out ⟨x, y⟩
  have col : ∀ q : W, q.toNat % 4 = 0 → 119185342464 ≤ q.toNat → q.toNat < 125896228864 → ld32 C m' q = ld32 C m q := fun q q4 q1 q2 => by
    have := align8_toNat q; exact ld32_congr q4 (e _ (by omega) (by omega))
  have wm := e 68719476840 (by omega) (by omega)
  have e1 : (68719483216 : W).toNat = 68719483216 := rfl
  have pu : ∀ q, PuOwn q → m' q = m q := fun q hq => by
    rcases hq with (hq | hq | hq | hq) | hq | hq | hq
    · rw [hq]; exact e _ (by decide) (by decide)
    · rw [hq]; exact e _ (by decide) (by decide)
    · exact e _ (by omega) (by omega)
    · have := ownPS hq; exact e _ (by omega) (by omega)
    · unfold InArg at hq; exact e _ (by omega) (by omega)
    · exact e _ (by omega) (by omega)
    · rw [hq]; exact e _ (by decide) (by decide)
  refine ⟨fun N t hd => ?_, ⟨?_, ?_, ?_, ?_, fun _ _ _ => rfl⟩, ?_, ?_, ?_, ?_, ?_, h.lo, ?_⟩
  · obtain ⟨_, _, _, _, r, -⟩ := hd.view
    have r1 := r.lo; have r2 := r.hi; have r3 := r.bd; have r4 := r.al
    have a1 := w1A_toNat (N := N) (by omega)
    have aP := psA_nat (N := N) (by omega)
    refine (h.all N t (hd.prs hf.symm)).keep r2 r.al (Nat.le_refl _) (fun _ _ => rfl) (e _ (by omega) (by omega)) (fun M F hM => ?_) (col _ (by omega) (by omega) (by omega))
    have a5 := mk_ad r1 r2; have a6 := align8_toNat (N >>> (2 : Nat) + 536870912)
    refine hM.keep r2 r.al h.wm (e _ (by omega) (by omega)) (by rw [wm]; exact Nat.le_refl _) fun k' hk' => ?_
    have w := h.wm; unfold WmN at w
    have := wA_nat (k := k') (by omega); have := fA_nat (k := k') (by omega); have := align8_toNat (fA k'); exact ⟨e _ (by omega) (by omega), e _ (by omega) (by omega)⟩
  · exact h.pv.sets.keep hA fun q hq => pu q (.inl hq)
  · exact h.pv.pun.mono (Nat.le_refl _) (fun _ _ => rfl) fun k hk => pu _ (ceA_puown hk).1
  · intro l hl v hv; have := LVM_nat hl; rw [col _ (by omega) (by omega) (by omega)] at hv; exact h.pv.lv l hl v hv
  · intro l hl v hv; have := LSM_nat hl; rw [col _ (by omega) (by omega) (by omega)] at hv; exact h.pv.ls l hl v hv
  · exact Reps_keep hA.domL h.rp fun q hq => by have := hq.num; exact e q (by omega) (by omega)
  · exact h.kd.congr fun q q1 q2 => e q (by omega) (by omega)
  · exact LitI_keep h.li fun q q1 q2 q3 => e q (by omega) (by omega)
  · have w := h.wm; unfold WmN at w ⊢; rw [wm]; exact w
  · rw [e _ (by omega) (by omega)]; exact h.cnt
  · obtain ⟨f, hf'⟩ := h.xf
    exact ⟨f, hf'.frame (layXF hA) fun q hq => by have := ownXF hq; exact e q (by omega) (by omega)⟩

theorem sl_same (hA : DomAll C) (e : ∀ q, InT q → m' q = m q) {j : Nat} (hj : j < 2 ^ 29) : ld32 C m' (slA j) = ld32 C m (slA j) := by
  obtain ⟨-, t⟩ := dom_sl (C := C) hA hj
  exact ld32_congr (sl_mod j hj) (e _ t)

theorem NdS.prs (hA : DomAll C) (h : NdS C m sl cnt hn) (hf : PrF m m') : NdS C m' sl cnt hn := by
  have hc := h.tab.cap
  have k : ∀ i, i < cnt → keyOf m' i = keyOf m i := fun i hi => by
    have hid := nid_nat (n := i) (by omega)
    have a1 := w1A_toNat (N := nid i) (by omega)
    unfold keyOf; rw [hf.out (by omega), hf.out (by omega)]
  exact ⟨⟨h.tab.congr k, fun j hj => (sl_same hA (fun q hq => hf.out (by unfold InT at hq; omega)) hj).trans (h.rd j hj), h.hn28, (hf.out (by decide)).trans h.hnc⟩, fun i i0 hi => by rw [k i hi]; exact h.ch i i0 hi, h.pos, h.h20,
    (hf.out (by decide)).trans h.lim, h.le, (hf.out (by decide)).trans h.nd⟩

/-- **The reader's words do not matter for the nodes.** -/
theorem NdM.prs (hA : DomAll C) (h : NdM C m A env cnt ps n P sl hn) (hf : PrF m m') : NdM C m' A env cnt ps n P sl hn :=
  ⟨h.e.prs hA (by have := h.t.tab.cap; omega) hf, h.t.prs hA hf, fun i i0 hi => (h.d i i0 hi).imp fun _ hd => hd.prs hf⟩

/-- **One more entry in the table.** -/
theorem NdS.push (h : NdS C m sl cnt hn) (hr : cnt < limF hn) {ky : W × W} (hk : kch ky = 0 ∨ (2 ^ 31 ≤ kch ky ∧ kch ky < 2 ^ 31 + 16 * cnt ∧ kch ky % 16 = 0)) {i : Nat} (i1 : ∀ i', i' < i → sl (path ky hn i') ≠ 0) (i2 : sl (path ky hn i) = 0) (hu : ∀ n, 0 < n → n < cnt → keyOf m n ≠ ky)
    (hsl : ∀ j, j < 2 ^ 29 → ld32 C m' (slA j) = some (if j = path ky hn i then enc cnt ky else sl j)) (key : keyOf m' cnt = ky) (keyo : ∀ i, i < cnt → keyOf m' i = keyOf m i)
    (e1 : m' 68719478024 = m 68719478024) (e2 : m' 68719478144 = m 68719478144) (e3 : m' 68719476744 = nw (2 ^ 31 + 16 * (cnt + 1))) :
    NdS C m' (fun j => if j = path ky hn i then enc cnt ky else sl j) (cnt + 1) hn := by
  have hpos := h.pos; have h28 := h.hn28; have h20 := h.h20
  have hlim : limF hn ≤ 117440512 := by unfold limF; split <;> omega
  have hlim8 : limF hn ≤ hn := by unfold limF; split <;> omega
  refine ⟨⟨(h.tab.put hpos (k := ky) (by rcases hk with e | e <;> omega) i1 i2 (by omega) (by omega) hu).congr fun i hi => ?_, hsl, h28, e1.trans h.hnc⟩, fun i i0 hi => ?_, by omega, h.h20, e2.trans h.lim, by omega, e3⟩
  · by_cases c : i = cnt
    · subst c; simp only [ite_true]; exact key
    · simp only [c, ite_false]; exact keyo i (by omega)
  · by_cases c : i = cnt
    · subst c; rw [key]; exact hk
    · rw [keyo i (by omega)]; exact h.ch i i0 (by omega)
end
end ConPanqueque.Lift.Nd
#print axioms ConPanqueque.Lift.Nd.NdM.prs
#print axioms ConPanqueque.Lift.Nd.NdS.push
