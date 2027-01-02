import ConPanqueque.Lift.Checker.ShOpen

/-!
# `sc_ls`: a list of levels instantiated

The last results are remembered by the pair of the list and the instance.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

section
variable {p : Pm} {m : W → W} {g : Gs}

/-- **A result is remembered.** -/
theorem Inv.lput (hP : Fr p.P) (hC : Dm p.C) (h : Inv p m g) {i l j r : Nat} (hi : i < 4096) (hl : l < g.A.nls ∧ l < 2 ^ 32) (hj : j < g.A.nin ∧ j < 2 ^ 32) (hr : r < g.A.nls) (hv : g.A.lvls r = (g.A.lvls l).map fun x => x.subst (g.A.inst j).ps (g.A.inst j).us) {m' : W → W}
    (e1 : m' (nw (240786604032 + 16 * i)) = nw (l + 2 ^ 32 * j)) (e2 : m' (nw (240786604032 + 16 * i + 8)) = nw r)
    (o : ∀ k, k < 2 ^ 64 → k ≠ 240786604032 + 16 * i → k ≠ 240786604032 + 16 * i + 8 → m' (nw k) = m (nw k)) : Inv p m' g ∧ Stq m m' g g := by
  have cn : ∀ j, col j = 246960621568 + j := fun _ => rfl
  have hc : ∀ j, col N0 ≤ j → j < col NE → m' (nw j) = m (nw j) := fun j h1 h2 => by rw [cn] at h1 h2; exact o j (by omega) (by omega) (by omega)
  have hL : ∀ j, j = 68720001136 ∨ (246960619520 ≤ j ∧ j < 247497490432) → m' (nw j) = m (nw j) := fun j hj => o j (by omega) (by omega) (by omega)
  refine ⟨⟨hP _ _ _ h.old fun k hk hn' => o k hk (fun c => hn' (by unfold OwnK; omega)) fun c => hn' (by unfold OwnK; omega), h.perm, h.rows.frame (Atoms.Ext.refl _) fun k h1 h2 => o k (by omega) (by omega) (by omega),
      by rw [o _ (by decide) (by omega) (by omega)]; exact h.nk, by rw [o _ (by decide) (by omega) (by omega)]; exact h.nn, h.cells.congr h.rows h.log hL hc,
      h.hk.congr (Nat.le_refl _) (by decide) (o _ (by decide) (by omega) (by omega)) fun j h1 h2 => o j (by omega) (by omega) (by omega),
      h.hn.congr (Nat.le_refl _) (by decide) (o _ (by decide) (by omega) (by omega)) fun j h1 h2 => o j (by omega) (by omega) (by omega),
      h.walks.congr (o _ (by decide) (by omega) (by omega)) fun j h1 h2 => o j (by omega) (by omega) (by omega),
      h.facts.congr hC fun k hk => by unfold TbW at hk; exact o k (by omega) (by omega) (by omega),
      h.opn.congr h.rows (o _ (by decide) (by omega) (by omega)) (fun j h1 h2 => o j (by omega) (by omega) (by omega)) hc,
      h.log.congr hL, h.gch.congr fun k h1 h2 => o k (by omega) (by omega) (by omega), ⟨fun i' hi' l' j' h1 h2 h3 h4 => ?_⟩, h.rwm.congr h.rows hc, h.sld.congr fun k h1 h2 => o k (by omega) (by omega) (by omega)⟩,
    Stq.of_eq h fun j h1 h2 => ?_⟩
  · by_cases c : i' = i
    · subst c
      rw [e1] at h4
      obtain ⟨rfl, rfl⟩ := pair_inj hl.2 hj.2 h1 h2 h4
      exact ⟨hl.1, hj.1, r, e2, hr, hv⟩
    · rw [o _ (by omega) (by omega) (by omega)] at h4
      rw [o _ (by omega) (by omega) (by omega)]; exact h.lch.at_ i' hi' l' j' h1 h2 h3 h4
  · rw [cn, cn] at h2; unfold Par at h2; exact o j h1 (by omega) (by omega)
end

abbrev lslot (key : W) : W := 240786604032 + (key * 11400714819323198485) >>> (64 - 12 : W).toNat <<< (4 : Nat)

theorem lslot_ix (key : W) : ∃ i, i < 4096 ∧ lslot key = nw (240786604032 + 16 * i) := by
  generalize hh : key * 11400714819323198485 = h
  have hj : h.toNat / 2 ^ 52 < 4096 := by have := h.isLt; omega
  refine ⟨h.toNat / 2 ^ 52, hj, ?_⟩
  show (240786604032 : W) + (key * 11400714819323198485) >>> (52 : Nat) <<< (4 : Nat) = _
  have e : h >>> (52 : Nat) = nw (h.toNat / 2 ^ 52) := by rw [← nw_self h, nw_shr h.isLt, nw64 h.isLt]
  rw [hh, e, nw_shl (by omega), show (240786604032 : W) = nw 240786604032 from rfl, nw_add]

section
variable {σ : Type} {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop}

theorem Fd_ls {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [108, 115, 105, 110, 115, 116]) [a0, a1] = Nm.l_lsinst C a0 a1 := by
  unfold Fd; rw [Nm.F_lsinst h]; rfl
theorem Fd_li {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [108, 105, 110, 115, 116]) [a0, a1] = Nm.l_linst C a0 a1 := by
  unfold Fd; rw [Nm.F_linst h]; rfl
theorem Fd_sc_ls {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 108, 115]) [a0, a1] = Nm.l_sc_ls C a0 a1 := by
  unfold Fd; rw [Nm.F_sc_ls h]; rfl

/-- An old function called. -/
theorem wp_nx (hR : Clo R) {α : Type} {m : PM σ W} {s : St σ} {g : Gs} {P : Gs → W → Prop} (hA : At p R φ N s g) (h : wp m (Nx p s.dec g P) X s.dec) {k : W → PM σ α} {Q : α → St σ → Prop}
    (hk : ∀ w s' g', At p R φ N s' g' → Up g g' → P g' w → wp (k w) Q X s') : wp (PM.call m k PM.throw) Q X s := by
  refine wp_callN hA.clk (fun _ => h) fun w s' hc ⟨g', h1, h2, h3, h4⟩ => hk w s' g' ⟨h1, hR _ _ _ _ hA.r h2, hA.ffi.trans h3, hc⟩ h2.toStp.up h4

/-- `lsinst` called. -/
theorem wp_nu (hR : Clu R) {α : Type} {m : PM σ W} {s : St σ} {g : Gs} {P : Gs → W → Prop} (hA : At p R φ N s g) (h : wp m (Nu p s.dec g P) X s.dec) {k : W → PM σ α} {Q : α → St σ → Prop}
    (hk : ∀ w s' g', At p R φ N s' g' → Up g g' → P g' w → wp (k w) Q X s') : wp (PM.call m k PM.throw) Q X s := by
  refine wp_callN hA.clk (fun _ => h) fun w s' hc ⟨g', h1, h2, h3, h4⟩ => hk w s' g' ⟨h1, hR _ _ _ _ hA.r h2, hA.ffi.trans h3, hc⟩ h2.toStp.up h4

/-- **`sc_ls`.** -/
theorem sc_ls_wp (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hS : Svc σ p) (hR : Clu R) (hφ : DropOk φ relName) {s : St σ} {g : Gs} (hA : At p R φ N s g) {l i : Nat} (hl : l < g.A.nls) (hi : i < g.A.nin) :
    wp (Nm.l_sc_ls p.C (nw l) (nw i)) (fun w s' => ∃ g' r, w = nw r ∧ At p R φ N s' g' ∧ Up g g' ∧ r < g'.A.nls ∧ g'.A.lvls r = (g.A.lvls l).map fun x => x.subst (g.A.inst i).ps (g.A.inst i).us) X s := by
  have hC := hY.dm
  obtain ⟨ok, -, c2, c3⟩ := hS.ok _ _ hA.inv
  show wp (if nw l = 0 then PM.pure 0 else PM.ev (fun s => ld64 p.C s.mem (lslot (mkey (nw l) (nw i)))) _) _ _ _
  simp only [Fd_ls hctx]
  refine wp_ite (fun c => wp_pure ?_) fun c => ?_
  · obtain rfl := (nw_iff (b := 0) (by omega) (by omega)).1 c
    exact ⟨g, 0, rfl, hA, Up.refl _, ok.nls, by rw [ok.lvls0]; rfl⟩
  have l0 : l ≠ 0 := fun h => c (by rw [h]; rfl)
  obtain ⟨x, hx, e1⟩ := lslot_ix (mkey (nw l) (nw i))
  have ek : mkey (nw l) (nw i) = nw (l + 2 ^ 32 * i) := pair_or (by omega) (by omega)
  refine wp_ev (by rw [e1]; exact ld64_nw hC (by omega) (by omega) (by omega)) (wp_ite (fun c1 => ?_) fun _ => wp_retS ?_)
  · obtain ⟨-, -, r, h1, h2, h3⟩ := hA.inv.lch.at_ x hx l i (by omega) (by omega) l0 (by rw [c1]; exact ek)
    refine wp_ev (a := nw r) ?_ (wp_pure ⟨g, r, rfl, hA, Up.refl _, h2, h3⟩)
    show ld64 p.C s.mem (lslot (mkey (nw l) (nw i)) + nw 8) = _
    rw [e1, nw_add, ← h1]; exact ld64_nw hC (by omega) (by omega) (by omega)
  · refine wp_nu hR hA (hS.ls X s.dec g l i hY hA.dec.inv (hR.tp _ _ hA.r) (hφ.same hA.dec.ffi) hl hi) ?_
    rintro _ s1 g1 h1 u1 ⟨r, rfl, r1, r2⟩
    have c2' := (hS.ok _ _ h1.inv).2.2.1
    have e8 : lslot (mkey (nw l) (nw i)) + 8 = nw (240786604032 + 16 * x + 8) := by rw [e1, show (8 : W) = nw 8 from rfl, nw_add]
    refine wp_upd (m := upd1 s1.mem (nw (240786604032 + 16 * x)) (nw (l + 2 ^ 32 * i))) ?_ (wp_upd (m := upd1 (upd1 s1.mem (nw (240786604032 + 16 * x)) (nw (l + 2 ^ 32 * i))) (nw (240786604032 + 16 * x + 8)) (nw r)) ?_ (wp_pure ?_))
    · show st64 p.C _ (lslot (mkey (nw l) (nw i))) (mkey (nw l) (nw i)) = _
      rw [e1, ek]; exact st64_nw hC _ (by omega) (by omega) (by omega)
    · show st64 p.C _ (lslot (mkey (nw l) (nw i)) + 8) _ = _
      rw [e8]; exact st64_nw hC _ (by omega) (by omega) (by omega)
    · have ev : ∀ k, k < 2 ^ 64 → upd1 (upd1 s1.mem (nw (240786604032 + 16 * x)) (nw (l + 2 ^ 32 * i))) (nw (240786604032 + 16 * x + 8)) (nw r) (nw k) =
          if k = 240786604032 + 16 * x + 8 then nw r else if k = 240786604032 + 16 * x then nw (l + 2 ^ 32 * i) else s1.mem (nw k) := fun k hk => by rw [upd_nw _ _ (by omega) hk, upd_nw _ _ (by omega) hk]
      obtain ⟨i1, i2⟩ := h1.inv.lput (m' := upd1 (upd1 s1.mem (nw (240786604032 + 16 * x)) (nw (l + 2 ^ 32 * i))) (nw (240786604032 + 16 * x + 8)) (nw r)) hY.fr hC hx ⟨Nat.lt_of_lt_of_le hl u1.A.nls, by omega⟩ ⟨Nat.lt_of_lt_of_le hi u1.A.nin, by omega⟩ r1 (by rw [r2, u1.A.lvls l hl, u1.A.inst i hi])
        (by rw [ev _ (by omega), ite_eq_right (by omega), ite_eq_left rfl]) (by rw [ev _ (by omega), ite_eq_left rfl]) fun k h1 h2 h3 => by rw [ev k h1, ite_eq_right h3, ite_eq_right h2]
      exact ⟨g1, r, rfl, ⟨i1, hR _ _ _ _ h1.r i2.stw.stu, h1.ffi, h1.clk⟩, u1, r1, r2⟩
end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.sc_ls_wp
