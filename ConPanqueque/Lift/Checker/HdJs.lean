import ConPanqueque.Lift.Checker.CanRd

/-!
# the header's line

**`HTx.header`**: `fe_header` reads the first line of a file as con-leche's header: an object with the only key `"meta"` whose value is an object.  The value is read by `can_val`, the reader of the re-spelling, so it is JSON by the grammar (`val_wp`); what is written into the work area is not used.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend ConLeche.Json

variable {σ : Type}

/-- A value that begins with a brace is an object. -/
theorem obj_of {S : List UInt8} {v : Json} (h : ValueText S v) (f : ∀ c r, S = c :: r → c.toNat = 123) : ∃ kvs, v = .obj kvs := by
  have t9 : (0x39 : UInt8).toNat = 57 := rfl
  cases h with
  | num h => cases h with
    | nonneg h => cases h with
      | zero => exact absurd (f _ _ rfl) (by decide)
      | digits a b => have := f _ _ rfl; have := UInt8.le_iff_toNat_le.1 b; omega
    | neg h => exact absurd (f _ _ rfl) (by decide)
  | str h => cases h; exact absurd (f _ _ rfl) (by decide)
  | null => exact absurd (f _ _ rfl) (by decide)
  | true => exact absurd (f _ _ rfl) (by decide)
  | false => exact absurd (f _ _ rfl) (by decide)
  | emptyArr _ => exact absurd (f _ _ rfl) (by decide)
  | arr _ _ _ => exact absurd (f _ _ rfl) (by decide)
  | emptyObj _ => exact ⟨_, rfl⟩
  | obj _ _ _ => exact ⟨_, rfl⟩

/-- Only the header's words have changed. -/
structure HW (s s' : St σ) : Prop where
  ffi : s'.ffi = s.ffi
  same : ∀ q : W, ¬ HdW q → s'.mem q = s.mem q

theorem HW.of {s s' : St σ} (h : HS s s') : HW s s' :=
  ⟨h.ffi, fun q hq => h.same q (fun c => hq (.inl (by rw [c]; rfl))) (by unfold HdW at hq; omega)⟩
theorem HW.still {s s' s'' : St σ} (h : HW s s') (h1 : s''.mem = s'.mem) (h2 : s''.ffi = s'.ffi) : HW s s'' := ⟨h2.trans h.ffi, by rw [h1]; exact h.same⟩

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {p : W} {n z : Nat} {s : St σ}

set_option maxRecDepth 8000 in
/-- **`fe_header`**: the text begins with a line `T` that is a header; the reading goes on after it. -/
theorem HTx.header (H : HTx C p n z s) (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hE : ∀ v s, X (nm [69, 114, 114]) v s) :
    wp (Nm.l_fe_header C p) (fun w s2 => (s2.ffi = s.ffi ∧ ∀ q, ¬ HdW q → s2.mem q = s.mem q) ∧ ∃ T e, 8 ≤ e ∧ lineRecord T = some .header ∧ At (Bt s.mem p) T e ∧ (w = p + nw e ∧ s.mem 68719483480 = p + nw e ∨ w = p + nw (e + 1) ∧ Bt s.mem p e = 10)) X s := by
  have q0 : p = p + nw 0 := (BitVec.add_zero p).symm
  have hzn := H.hzn
  dsimp only [Nm.l_fe_header, Nm.s_fe_header]
  refine wp_ev (H.hr.w0 q0 (by omega)) (wp_ite (fun _ => ?_) fun c => absurd (sg1 p) c)
  refine wp_ev (H.hr.w q0 8 rfl rfl (by omega)) (wp_ite (fun _ => ?_) fun c => absurd (sg2 p) c)
  have w8 := H.hr.win (m := s.mem) q0 0 8 rfl rfl (by omega)
  refine wp_ite (fun _ => wp_retS (bad_call hA (hE _) _)) fun k => ?_
  rw [Decidable.not_not.1 k] at w8
  have T0 : At (Bt s.mem p) hdB 8 := ⟨hd_ats w8.symm, rfl, by decide⟩
  have h0 := HS.refl s
  refine wp_retS ?_
  show wp (PM.call (Nm.l_fe_ws C (p + nw 8)) _ _) _ _ _
  refine wp_call ((H.ws h0.dec T0).imp (fun _ s1 ⟨q1, a1, e1, w1, r1, T1, l1⟩ => ?_) fun _ _ _ x => wp_throw x)
  subst r1
  have q1 : HS s s1 := h0.still q1.1 q1.2
  refine wp_ev (H.byte q1 T1) (wp_ite (fun _ => wp_popS (bad_call hA (hE _) _)) fun k1 => ?_)
  have k1 := (nwB (Bt_lt s.mem p e1) (k := 123) (by decide)).1 (Decidable.not_not.1 k1)
  refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_popS (wp_seqS ?_)))
  show wp (PM.call (Fd C Nm.prog (nm [99, 97, 110, 95, 118, 97, 108]) [p + nw e1, 0]) _ _) _ _ ⟨upd1 (upd1 s1.mem 281320357888 273804165120) 281320357896 278099132416, s1.clock, s1.ffi⟩
  obtain ⟨m0, em⟩ : ∃ m0, m0 = upd1 (upd1 s1.mem 281320357888 273804165120) 281320357896 278099132416 := ⟨_, rfl⟩
  rw [← em, Fd_can_val hctx]
  have n0 : ∀ q : W, ¬ CanW q → m0 q = s1.mem q := fun q hq => by
    unfold CanW at hq
    rw [em, upd1_ne _ _ (ne_of_toNat (by show _ ≠ 281320357896; omega)), upd1_ne _ _ (ne_of_toNat (by show _ ≠ 281320357888; omega))]
  have cn : Cn m0 0 0 := ⟨by rw [em, upd1_ne _ _ (by decide), upd1_self]; rfl, by omega, by rw [em, upd1_self]; rfl, by omega⟩
  have hh0 := H.h0; have hh1 := H.h1
  have b1 : ∀ k, k < n → Bt s1.mem p k = Bt s.mem p k := fun k hk => (q1.rd H.hr H.h0 H.h1).bt hk
  have H0 : Tx C p n z (Bt s.mem p) m0 := Tx.step (m := s1.mem) ⟨H.hr, H.h0, H.h1, H.hzn, H.hz, b1⟩ n0
  refine wp_call ((val_wp hctx hA hE _ e1 (Nat.le_refl _) (St.dec ⟨m0, s1.clock, s1.ffi⟩) _ 0 0 0 H0 T1 cn).imp (fun _ s2 ⟨O, O', e2, a, ⟨v, v', v1, v2, v3⟩, ok, r2, T2, l2, _, c2, n2, hs, hS⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x)
  subst r2
  have q2 : HW s s2 := ⟨c2.ffi.trans q1.ffi, fun q hq => (c2.same q fun c => hq (by unfold CanW at c; unfold HdW; omega)).trans ((n0 q fun c => hq (by unfold CanW at c; unfold HdW; omega)).trans (HW.of q1 |>.same q hq))⟩
  obtain ⟨kvs, rfl⟩ : ∃ kvs, v = .obj kvs := by
    have g := T2.ats.split.2
    rw [T1.len, Nat.zero_add] at g
    exact obj_of v1 fun c r q => by subst q; exact (g 0 (Nat.succ_pos _)).symm.trans k1
  have H2 : Tx C p n z (Bt s.mem p) s2.mem := H0.step c2.same
  refine wp_seqS (wp_call ((H2.ws (s := s2.dec) T2 rfl).imp (fun _ s3 ⟨q3, a2, e3, w2, r3, T3, l3⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x))
  subst r3
  have H3 : Tx C p n z (Bt s.mem p) s3.mem := by rw [q3.1]; exact H2
  have q3 : HW s s3 := q2.still q3.1 q3.2
  refine wp_ev (H3.byte T3 rfl) (wp_ite (fun _ => bad_call hA (hE _) _) fun k3 => ?_)
  have k3 := (nwB (Bt_lt s.mem p e3) (k := 125) (by decide)).1 (Decidable.not_not.1 k3)
  have T4 := T3.snoc 125 k3 (by decide)
  refine wp_seqS ?_
  show wp (PM.call (Nm.l_fe_ws C (p + nw e3 + nw 1)) _ _) _ _ _
  rw [nw_add p e3 1]
  refine wp_call ((H3.ws (s := s3.dec) T4 rfl).imp (fun _ s4 ⟨q4, a3, e4, w3, r4, T5, l5⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x)
  subst r4
  have H4 : Tx C p n z (Bt s.mem p) s4.mem := by rw [q4.1]; exact H3
  have q4 : HW s s4 := q3.still q4.1 q4.2
  have hT : lineRecord (hdB ++ a1 ++ O ++ a2 ++ [125] ++ a3) = some .header := by
    have := lineRecord_header w1 v1 w2 w3
    simpa [List.append_assoc] using this
  have fr : ∀ q, ¬ HdW q → upd1 s4.mem 68719483568 1 q = s.mem q := fun q hq => by
    rw [upd1_ne _ _ fun c => hq (.inr (.inl (by rw [c]; rfl)))]
    exact q4.same q hq
  refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) ?_)
  have en : upd1 s4.mem 68719483568 1 68719483480 = s.mem 68719483480 := fr _ (by unfold HdW; decide)
  refine wp_ite (fun c => wp_pure ⟨⟨q4.ffi, fr⟩, _, e4, by omega, hT, T5, .inl ⟨rfl, ?_⟩⟩) fun _ => ?_
  · exact en.symm.trans (Eq.symm c)
  have by5 : ld8 C (upd1 s4.mem 68719483568 1) (p + nw e4) = some (nw (Bt s.mem p e4)) := by
    have t := T5.le_z H.hz
    rw [H.hr.b rfl (by omega), Bt_same H.h0 H.h1 (fun q a b => fr q fun c => by unfold HdW at c; omega) (by omega)]
  refine wp_ev by5 (wp_ite (fun _ => bad_call hA (hE _) _) fun k5 => wp_pure ⟨⟨q4.ffi, fr⟩, _, e4, by omega, hT, T5, .inr ⟨nw_add p e4 1, ?_⟩⟩)
  exact (nwB (Bt_lt s.mem p e4) (k := 10) (by decide)).1 (Decidable.not_not.1 k5)
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.HTx.header
