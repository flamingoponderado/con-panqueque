import ConPanqueque.Lift.Checker.SameRead
import ConPanqueque.Lift.Checker.AppBlk
import ConPanqueque.Lift.Checker.FastTy

/-!
# `cv_litof`

**`cv_litof_wp`**: it only reads.  Its answer (the number that a value is, plus 1) only steers choices, so nothing is claimed of it.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (addK slot4 slot4_toNat align8_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (VRec State VOK nodeRow)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop} {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {slot : Nat → Nat → Nat} {S : SPar}
  {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}

/-- The first word of a value. -/
theorem EPre.vw0 (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {v : Nat} (hv : VOK fs v) : ∃ a, ld32 C s.mem (I.V v <<< (5 : Nat)) = some a := by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨S, F, hM⟩ := hp.evm.mach
  have v1 := hM.st.vf.ids.V_lo v hv.1 hv.2
  have v2 := hM.st.vf.ids.V_hi v hv.1 hv.2
  have r0 := rowV_toNat (i := I.V v) (by omega)
  have hd := hM.st.val.dom.lo (rowV (I.V v)) (by omega) (by omega) (by omega)
  have b0 : align8 (rowV (I.V v)) = rowV (I.V v) := BitVec.eq_of_toNat_eq (by rw [align8_toNat]; omega)
  show ∃ a, ld32 C s.mem (rowV (I.V v)) = some a
  rw [ld32_eq C _ (by omega), b0, ite_eq_left hd]
  exact ⟨_, rfl⟩

set_option maxHeartbeats 1000000 in
/-- **`cv_litof`** changes nothing. -/
theorem cv_litof_wp (hV : EnvN (lvlSvc hctx hD hX slot S)) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    wp (Nm.l_cv_litof C (I.V v)) (fun _ s' => s' = s) X s := by
  obtain ⟨r, hr⟩ := NM.L2.get_of_lt hv.2
  obtain ⟨t1, g⟩ := h.vtag hv.1 hr
  dsimp only [Nm.l_cv_litof, Nm.s_cv_litof]
  refine wp_ev (a := tagW r) (by exact t1) (wp_retS (wp_seqI (fun vs s' => vs = [tagW r, I.V v] ∧ s = s') ?_ ?_))
  · refine wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, rfl⟩
    -- a closure: the node may be a literal of `OfNat`
    obtain ⟨n, f, rfl⟩ := tagW_thunk g q
    obtain ⟨w1, -⟩ := h.vrow hv.1 hr rfl
    obtain ⟨r1, t, -, n1, n2, n3, -⟩ := h.ntag g.1
    refine wp_ev (a := I.N n) (by exact w1) (wp_ev (a := t) (by exact n2) (wp_ite (fun _ => wp_pure rfl) fun q => ?_))
    obtain ⟨f1, x1, hd1, rfl⟩ := n3.mp (Decidable.not_not.mp q)
    obtain ⟨-, a1, -, -, l1, -⟩ := n1
    obtain ⟨r2, t, -, n1, n2, n3, -⟩ := h.ntag l1
    refine wp_ev (a := I.N f1) (by exact a1) (wp_ev (a := t) (by exact n2) (wp_ite (fun _ => wp_pure rfl) fun q => ?_))
    obtain ⟨f2, x2, hd2, rfl⟩ := n3.mp (Decidable.not_not.mp q)
    obtain ⟨-, -, a2, -, -, l2, -⟩ := n1
    obtain ⟨r3, t, -, n1, n2, -⟩ := h.ntag l2
    refine wp_ev (a := I.N x2) (by exact a2) (wp_ev (a := t) (by exact n2) (wp_ite (fun _ => wp_pure rfl) fun q => ?_))
    have q := Decidable.not_not.mp q
    have hw : ∃ w, ld32 C s.mem (I.N x2 <<< (4 : Nat)) = some w := by
      cases r3 with
      | bvar i => exact ⟨_, n1.2.1⟩
      | sort l => exact ⟨_, n1.2.1⟩
      | const c ls => exact ⟨_, n1.2.1⟩
      | app f x hd => exact ⟨_, n1.2.1⟩
      | lam d b => exact ⟨_, n1.2.1⟩
      | pi d b => exact ⟨_, n1.2.1⟩
      | letE d v b => exact ⟨_, n1.2.1⟩
      | lit k x => exact ⟨_, n1.2.2.2.1⟩
      | proj sn i e => exact ⟨_, n1.2.1⟩
    obtain ⟨w, hw⟩ := hw
    exact wp_ev (a := w) (by exact hw) (wp_pure rfl)
  rintro _ _ ⟨rfl, rfl⟩
  -- the value itself, or the argument of a spine
  refine wp_popS (wp_seqI (fun vs s' => ∃ (j : W) (k t : W) (x : Nat), vs = [j, t, I.V x] ∧ s = s' ∧ VOK fs x) ?_ ?_)
  · refine wp_ite (fun q => ?_) fun _ => wp_pure ⟨1, 0, tagW r, v, rfl, rfl, hv⟩
    obtain ⟨hd, as, rfl⟩ := tagW_app g q
    have w1 := h.vhead hv.1 hr
    obtain ⟨l1, ⟨w2, a1, a2⟩, p, p1, p2, p3⟩ := h.vspine hv.1 hr
    obtain ⟨⟨hh, has⟩, -⟩ := h.wf.rows v _ hr
    have hhd : VOK fs hd := ⟨hh.1, Nat.lt_trans hh.2 hv.2⟩
    refine wp_ev (a := I.V hd) (by exact w1) (wp_ev (a := w2) (by exact a1) (wp_popS (wp_seqI (fun vs s' => ∃ (j : Nat) (k : W), vs = [nw j, I.V hd, k, tagW (.app hd as), I.V v] ∧ s = s' ∧ j < as.length) ?_ ?_)))
    · refine wp_ite (fun q => ?_) fun _ => ?_
      · obtain ⟨rh, hrh⟩ := NM.L2.get_of_lt hhd.2
        obtain ⟨th, gh⟩ := h.vtag hhd.1 hrh
        have e1 : as.length = 1 := nw_inj (by omega) (by decide) (a2.symm.trans q)
        obtain ⟨w3, a3⟩ := h.vw0 hhd
        refine wp_ev (a := tagW rh) (by exact th) (wp_ite (fun _ => wp_pure rfl) fun _ => wp_ev (a := w3) (by exact a3) (wp_ev (a := s.mem 68719477264) (by exact ite_eq_left (hV.reg.glob _ (by decide) (by decide) (by decide))) (wp_ite (fun _ => wp_pure rfl) fun _ => wp_pure ⟨0, 2, rfl, rfl, by omega⟩)))
      · refine wp_ev (a := w2) (by exact a1) (wp_ite (fun _ => wp_pure rfl) fun q => ?_)
        have e1 : as.length = 3 := nw_inj (by omega) (by decide) (a2.symm.trans (Decidable.not_not.mp q))
        exact wp_pure ⟨1, 1, rfl, rfl, by omega⟩
    rintro _ _ ⟨j, k, rfl, rfl, hj⟩
    have ex := List.getElem?_eq_getElem hj
    have hx : VOK fs as[j] := ⟨(has _ (List.getElem_mem hj)).1, Nat.lt_trans (has _ (List.getElem_mem hj)).2 hv.2⟩
    have p3 := p3 j _ ex
    generalize as[j] = x at p3 hx
    obtain ⟨rx, hrx⟩ := NM.L2.get_of_lt hx.2
    obtain ⟨tx, -⟩ := h.vtag hx.1 hrx
    have e : (p + nw j) <<< (2 : Nat) = slot4 (p <<< (2 : Nat)) j := by
      unfold slot4
      apply BitVec.eq_of_toNat_eq
      have ej := nw_toNat (show j < 2 ^ 32 by omega)
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, ej]
      omega
    refine wp_ev (a := p) (by exact p1) (wp_ev (a := I.V x) (by show ld32 C s.mem ((p + nw j) <<< (2 : Nat)) = _; rw [e]; exact p3) (wp_ev (a := tagW rx) (by exact tx) (wp_pure ⟨k, 0, tagW rx, x, rfl, rfl, hx⟩)))
  rintro _ _ ⟨j, k, t, x, rfl, rfl, hx⟩
  obtain ⟨w, hw⟩ := h.vw0 hx
  exact wp_ite (fun _ => wp_pure rfl) fun _ => wp_ev (a := w) (by exact hw) (wp_pure rfl)

end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.cv_litof_wp
