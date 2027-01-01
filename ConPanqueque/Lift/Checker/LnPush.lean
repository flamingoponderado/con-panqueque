import ConPanqueque.Lift.Checker.LnBase

/-!
# a node whose words come in another order

`fe_app` and `fe_bind` write the row of the node, then its mask, then compute the parameter set (which may write in the store of the sets), then its column.  **`NdE.late`**: the store with one
more node, from what the memory is in the end.
-/

namespace ConPanqueque.Lift.Nd
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Front ConPanqueque.Lift.Lvl
open ConLeche
open NM.L2 (Atoms)

variable {σ : Type}

theorem PuOwn.ph1 {q : W} (h : PuOwn q) : Ph1 q := .inl (.inl h)

theorem ph1_ph2 {B : Nat} (h1 : 2 ^ 31 ≤ B) (h2 : B < 4026531840) {q : W} (h : Ph1 q) : ¬ Ph2 B q := fun c => by have := h.num; unfold Ph2 at c; omega
theorem inT_ph2 {B : Nat} (h1 : 2 ^ 31 ≤ B) (h2 : B < 4026531840) {q : W} (h : InT q) : ¬ Ph2 B q := fun c => by unfold InT at h; unfold Ph2 at c; omega
theorem inT_ph1 {q : W} (h : InT q) : ¬ Ph1 q := fun c => by have := c.num; unfold InT at h; omega

open Classical in
/-- **One more node, from the memory in the end.** -/
theorem NdE.late (hA : DomAll C) (φ : HolFfiState σ) {m0 m6 : W → W} {A : Atoms} {env : Env} {B : Nat} {ps ps2 : Nat → List W} {n P n2 P2 : Nat} (h : NdE C m0 A env B ps n P) (hB : B < 4026531840)
    (e : ∀ q, ¬ PuOwn q → ¬ Ph2 B q → ¬ InT q → m6 q = m0 q) (hn : n ≤ n2) (hp : P ≤ P2) (hx : ∀ j, j < n → ps2 j = ps j) (hs : PsC C m6 ps2 n2 P2) (hu : PunC m6 ps2 n2) {k : Nat} {a b c : W} {t : Expr}
    (hr : Row C m6 (B + 16) (nw B) k a b c) (hv : View A (Den C m0 A B) (nw B) a b c k t) (hcnt : m6 68719476744 = nw (B + 16))
    (hmw : ∀ N' M' F', 2 ^ 31 ≤ N'.toNat → N'.toNat < 2 ^ 32 → N'.toNat % 16 = 0 → N' ≠ nw B → MW C m0 N' M' F' → MW C m6 N' M' F') (hpa : ∀ N' : W, N'.toNat < B → N'.toNat % 16 = 0 → ld32 C m6 (psA N') = ld32 C m0 (psA N'))
    (hwm : WmN m6) (hxf : ∃ f, T64.Map64 C m6 xfD xfP 24 f) (new : NInf C m6 A env ps2 n2 (nw B) t) : NdE C m6 A env (B + 16) ps2 n2 P2 ∧ Den C m6 A (B + 16) (nw B) t := by
  have hlo := h.lo
  obtain ⟨m1, hm1⟩ : ∃ m1 : W → W, m1 = fun q => if InT q then m6 q else m0 q := ⟨_, rfl⟩
  obtain ⟨mv, hmv⟩ : ∃ mv : W → W, mv = fun q => if Ph2 B q then m0 q else m6 q := ⟨_, rfl⟩
  have f1 : Fr m0 m1 := fun q x _ _ => by rw [hm1]; exact ite_eq_right x
  have E1 := h.frT hA (by omega) f1
  have v6 : ∀ q, ¬ Ph2 B q → mv q = m6 q := fun q x => by rw [hmv]; exact ite_eq_right x
  have v1 : ∀ q, ¬ PuOwn q → mv q = m1 q := fun q x => by
    by_cases y : Ph2 B q
    · rw [hmv, hm1]
      show (if Ph2 B q then m0 q else m6 q) = if InT q then m6 q else m0 q
      rw [ite_eq_left y, ite_eq_right fun z => inT_ph2 hlo hB z y]
    · rw [v6 q y, hm1]
      show _ = if InT q then m6 q else m0 q
      by_cases z : InT q
      · rw [ite_eq_left z]
      · rw [ite_eq_right z]; exact e q x y z
  have v0 : ∀ q, ¬ PuOwn q → ¬ InT q → mv q = m0 q := fun q x y => (v1 q x).trans (by rw [hm1]; exact ite_eq_right y)
  have pp : ∀ q, PuOwn q → mv q = m6 q := fun q hq => v6 q (ph1_ph2 hlo hB hq.ph1)
  have R : PuRes C ps n P (⟨m1, 0, φ⟩ : St σ) ⟨mv, 0, φ⟩ ps2 n2 P2 :=
    ⟨.refl _, v1, hn, hp, hx, hs.keep hA fun q hq => pp q (.inl hq), hu.mono (Nat.le_refl _) (fun _ _ => rfl) fun k hk => pp _ (ceA_puown hk).1⟩
  have Ev : NdE C mv A env B ps2 n2 P2 := (PhS.pun (s := ⟨m1, 0, φ⟩) (s1 := ⟨m1, 0, φ⟩) (s' := ⟨mv, 0, φ⟩) hA (by omega) E1 rfl rfl R).st
  have w0 : ∀ q : W, ¬ (68719482944 ≤ q.toNat ∧ q.toNat < 68719483456) → ¬ (123480309760 ≤ q.toNat ∧ q.toNat < 125896228864) → ¬ (136365211648 ≤ q.toNat ∧ q.toNat < 137438953472) → ¬ (176898965504 ≤ q.toNat ∧ q.toNat < 176901062656) →
      q.toNat ≠ 68719476792 → q.toNat ≠ 68719476800 → q.toNat ≠ 68719476808 → q.toNat ≠ 68719478152 → ¬ InT q → mv q = m0 q := fun q a1 a2 a3 a4 a5 a6 a7 a8 a9 => v0 q (fun c => by have := c.ph1.num; omega) a9
  have e840 : (68719476840 : W).toNat = 68719476840 := rfl
  have wm := w0 68719476840 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold InT; omega)
  refine NdE.push hA Ev hB hr (view_map hv fun _ _ hd => den_mem (fun q q1 q2 => w0 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold InT; omega)) hd) (fun q hq => (v6 q hq).symm) hcnt
    (fun N' M' F' n1 n2 na n3 hM => hmw N' M' F' n1 n2 na n3 ?_) (fun N' hN na => (hpa N' hN na).trans ?_) hwm hxf new
  · have a5 := mk_ad n1 n2; have a6 := align8_toNat (N' >>> (2 : Nat) + 536870912)
    refine hM.keep n2 na Ev.wm (w0 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold InT; omega)).symm (by rw [wm]; exact Nat.le_refl _) fun k' hk' => ?_
    have w := h.wm; unfold WmN at w
    rw [wm] at hk'
    have := wA_nat (k := k') (by omega); have := fA_nat (k := k') (by omega); have := align8_toNat (fA k')
    constructor <;> exact (w0 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold InT; omega)).symm
  · have a5 := psA_nat (N := N') (by omega); have a6 := align8_toNat (psA N')
    exact (ld32_congr (by omega) (w0 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold InT; omega))).symm

end ConPanqueque.Lift.Nd
#print axioms ConPanqueque.Lift.Nd.NdE.late
