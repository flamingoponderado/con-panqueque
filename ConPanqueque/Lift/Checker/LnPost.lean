import ConPanqueque.Lift.Checker.LnPush

/-!
# a node built in line

**`MkPost.late`**: what `nd_mk` promises (`MkPost`), from what the memory is after the words of a node have been written in line.  With it the constructors of the reader give the same as `nd_mk`.
-/

namespace ConPanqueque.Lift.Nd
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Front ConPanqueque.Lift.Lvl
open ConLeche
open NM.L2 (Atoms)

variable {σ : Type}

/-- What an inline constructor writes, for the node `B`. -/
def LnW (B : Nat) (q : W) : Prop := PuOwn q ∨ InT q ∨ q.toNat = 68719476744 ∨ q.toNat = 68719476840 ∨ (B ≤ q.toNat ∧ q.toNat < B + 16) ∨ q.toNat = (536870912 + B / 4) / 8 * 8 ∨ (140660178944 ≤ q.toNat ∧ q.toNat < 142807662592) ∨ (264140488704 ≤ q.toNat ∧ q.toNat < 265214230528) ∨
  q.toNat = (118648471552 + B / 4) / 8 * 8

theorem PuOwn.num {q : W} (h : PuOwn q) : ((68719482944 ≤ q.toNat ∧ q.toNat < 68719483008) ∨ q.toNat = 68719483208 ∨ q.toNat = 68719483216 ∨ q.toNat = 68719483400) ∨ (123480309760 ≤ q.toNat ∧ q.toNat < 125896228864) ∨ (136365211648 ≤ q.toNat ∧ q.toNat < 137438953472) ∨ (176898965504 ≤ q.toNat ∧ q.toNat < 176901062656) := by
  rcases h with (rfl | rfl | h | h) | h | h | rfl
  · decide
  · decide
  · omega
  · have := ownPS h; omega
  · unfold InArg at h; omega
  · omega
  · decide

theorem MkPost.late {C : Ctx} (hA : DomAll C) {A : Atoms} {env : Env} {cnt : Nat} {ps ps2 : Nat → List W} {n P n2 P2 : Nat} {sl : Nat → W} {hn : Nat} {s s6 : St σ} (h : NdM C s.mem A env cnt ps n P sl hn) (hr : cnt < limF hn)
    {k : Nat} {a b c c' : W} {t : Expr} (hk : k ≤ 13) (hk9 : k ≠ 9) (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) (hc : c.toNat < 2 ^ 32) (hv : View A (Den C s.mem A (2 ^ 31 + 16 * cnt)) (nw (2 ^ 31 + 16 * cnt)) a b c k t)
    {i : Nat} (i1 : ∀ i', i' < i → sl (path (mkey k a b c) hn i') ≠ 0) (i2 : sl (path (mkey k a b c) hn i) = 0) (i3 : ∀ i, 0 < i → i < cnt → keyOf s.mem i ≠ mkey k a b c)
    (hφ : SameF s.ffi s6.ffi) (e : ∀ q, ¬ LnW (2 ^ 31 + 16 * cnt) q → s6.mem q = s.mem q)
    (hsl : ∀ j, j < 2 ^ 29 → ld32 C s6.mem (slA j) = some (if j = path (mkey k a b c) hn i then enc cnt (mkey k a b c) else sl j))
    (hnn : n ≤ n2) (hp : P ≤ P2) (hx : ∀ j, j < n → ps2 j = ps j) (hs : PsC C s6.mem ps2 n2 P2) (hu : PunC s6.mem ps2 n2)
    (hrow : Row C s6.mem (2 ^ 31 + 16 * cnt + 16) (nw (2 ^ 31 + 16 * cnt)) k a b c') (hch : Ch C s.mem k a c c') (hcnt : s6.mem 68719476744 = nw (2 ^ 31 + 16 * cnt + 16))
    (hmw : ∀ N' M' F', 2 ^ 31 ≤ N'.toNat → N'.toNat < 2 ^ 32 → N'.toNat % 16 = 0 → N' ≠ nw (2 ^ 31 + 16 * cnt) → MW C s.mem N' M' F' → MW C s6.mem N' M' F') (hpa : ∀ N' : W, N'.toNat < 2 ^ 31 + 16 * cnt → N'.toNat % 16 = 0 → ld32 C s6.mem (psA N') = ld32 C s.mem (psA N'))
    (hwm : WmN s6.mem) (new : NInf C s6.mem A env ps2 n2 (nw (2 ^ 31 + 16 * cnt)) t) : MkPost C A env cnt ps n P k a b c t s (nw (2 ^ 31 + 16 * cnt)) s6 := by
  have hc27 : cnt < 117440512 := by unfold limF at hr; have := h.t.hn28; split at hr <;> omega
  have hNB : (nw (2 ^ 31 + 16 * cnt)).toNat = 2 ^ 31 + 16 * cnt := nw_toNat (by omega)
  have enB : nw (2 ^ 31 + 16 * cnt) = nid cnt := BitVec.eq_of_toNat_eq (by rw [hNB, nid_nat (Nat.lt_trans hc27 (by decide))])
  have e31 : 2 ^ 31 + 16 * (cnt + 1) = 2 ^ 31 + 16 * cnt + 16 := (Nat.add_assoc _ _ _).symm
  have out : ∀ q : W, ¬ (((68719482944 ≤ q.toNat ∧ q.toNat < 68719483008) ∨ q.toNat = 68719483208 ∨ q.toNat = 68719483216 ∨ q.toNat = 68719483400) ∨ (123480309760 ≤ q.toNat ∧ q.toNat < 125896228864) ∨ (136365211648 ≤ q.toNat ∧ q.toNat < 137438953472) ∨ (176898965504 ≤ q.toNat ∧ q.toNat < 176901062656)) →
      ¬ (106300440576 ≤ q.toNat ∧ q.toNat < 108447924224) → q.toNat ≠ 68719476744 → q.toNat ≠ 68719476840 → ¬ (2 ^ 31 + 16 * cnt ≤ q.toNat ∧ q.toNat < 2 ^ 31 + 16 * cnt + 16) → q.toNat ≠ (536870912 + (2 ^ 31 + 16 * cnt) / 4) / 8 * 8 →
      ¬ ((140660178944 ≤ q.toNat ∧ q.toNat < 142807662592) ∨ (264140488704 ≤ q.toNat ∧ q.toNat < 265214230528)) → q.toNat ≠ (118648471552 + (2 ^ 31 + 16 * cnt) / 4) / 8 * 8 → s6.mem q = s.mem q := fun q a1 a2 a3 a4 a5 a6 a7 a8 => e q fun c => by
    rcases c with c | c | c | c | c | c | c | c | c
    · exact a1 c.num
    · exact a2 (by unfold InT at c; omega)
    all_goals omega
  have low : ∀ q : W, 2 ^ 31 ≤ q.toNat → q.toNat < 2 ^ 31 + 16 * cnt → s6.mem q = s.mem q := fun q q1 q2 => out q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have eA : (68719478024 : W).toNat = 68719478024 := rfl
  have eB : (68719478144 : W).toNat = 68719478144 := rfl
  have eC : (68719478152 : W).toNat = 68719478152 := rfl
  have cA := out 68719478024 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have cB := out 68719478144 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have cC := out 68719478152 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hxf : ∃ f, T64.Map64 C s6.mem xfD xfP 24 f := by
    obtain ⟨f, hf⟩ := h.e.xf
    exact ⟨f, hf.frame (layXF hA) fun q hq => by have := ownXF hq; exact out q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  obtain ⟨E6, D6⟩ := NdE.late hA s.ffi h.e (by omega) (fun q x y z => e q fun c => by
    rcases c with c | c | c
    · exact x c
    · exact z c
    · exact y (by unfold Ph2; omega)) hnn hp hx hs hu hrow (view_c hv fun q => hch.1 q) hcnt hmw hpa hwm hxf new
  rw [← e31] at E6 D6 hrow hcnt
  have hkc := view_kch hv hk ha hb hc
  rw [hNB] at hkc
  have hc' : c'.toNat < 2 ^ 32 := by
    have := (node_ad (N := nw (2 ^ 31 + 16 * cnt)) (by omega)) 8 (by decide)
    rw [show (8 : W).toNat = 8 from rfl] at this
    exact ld32_lt (by omega) hrow.c
  have key6 : keyOf s6.mem cnt = mkey k a b c := by
    have r := hrow; rw [enB] at r
    rw [r.key hA (Nat.lt_trans hc27 (by decide)) hk]
    unfold mkey
    by_cases h4 : k = 4
    · simp only [h4, ite_true]
    · rw [hch.1 h4]
  have keyo : ∀ i, i < cnt → keyOf s6.mem i = keyOf s.mem i := fun i hi => by
    have hid := nid_nat (n := i) (by omega)
    have a1 := w1A_toNat (N := nid i) (by omega)
    unfold keyOf; rw [low _ (by omega) (by omega), low _ (by omega) (by omega)]
  refine ⟨hφ, .inr ⟨ps2, n2, P2, _, hn, c', enB, hnn, hx, ⟨E6, h.t.push hr hkc i1 i2 i3 hsl key6 keyo cA cB hcnt, fun i i0 hi => ?_⟩, D6, hrow, hch, i3, fun q q1 q2 q3 _ _ => e q fun c => ?_, .same cC, fun q => absurd q hk9⟩⟩
  · by_cases c : i = cnt
    · subst c; exact ⟨t, by rw [← enB]; exact D6⟩
    · obtain ⟨t', ht'⟩ := h.d i i0 (by omega)
      refine ⟨t', ht'.keepA (.refl _) (by omega) fun N x1 x2 x0 x3 => ?_⟩
      have a1 := w1A_toNat (N := N) (by omega)
      exact row_same x2 x0 (low _ (by omega) (by omega)) (low _ (by omega) (by omega))
  · rcases c with c | c | c
    · exact q1 c.ph1
    · exact q3 c
    · exact q2 (by unfold Ph2; omega)

end ConPanqueque.Lift.Nd
#print axioms ConPanqueque.Lift.Nd.MkPost.late
