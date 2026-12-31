import ConPanqueque.Lift.Trial.RcDc1
import ConPanqueque.Lift.Trial.LnDec

/-!
# Trial: the line of a theorem

GENERATED steps (the forms of the templates).
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front
open ConLeche.Json ConLeche.Frontend

variable {σ : Type}

/-- **The line of a theorem.** -/
theorem fe_r_thm_wp {C : Ctx} (hctx : CtxOK C Nm.prog Nm.exns) {X : MlS → W → St σ → Prop} {F : W → Prop} {p : W} {n z : Nat} {s : St σ} (h : RcC C X F p n z s) (hF : ∀ q, RcS q → F q) {Q : W → St σ → Prop}
    (hK : ∀ s' l ps n t v, DcL C F p s s' l ⟨n, ps, t⟩ (.thm ⟨n, ps, t⟩ v) → v < 100000000000000 → wp (Nm.l_fe_decl C 3 0 (nw n) (nw t) (nw v) (nw ps.length) 0 0) (fun _ => Q (p + nw (l.length + 1))) X s') :
    wp (Nm.l_fe_r_thm C p) Q X s := by
  have hA := h.A
  have hP := h.P
  have hzn := h.zn
  have bz0 : 0 ≤ z := Nat.zero_le z
  have hB := Bt_lt s.mem p
  have hr : RdG C p n s.mem s.mem := ⟨h.ok, fun _ _ => rfl⟩
  have T0 := At.nil (Bt s.mem p)
  have hq0 : p = p + nw 0 := (BitVec.add_zero p).symm
  dsimp only [Nm.l_fe_r_thm, Nm.s_fe_r_thm]
  lds hq0
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c1 => ?_
  have T1 : At (Bt s.mem p) _ (8) := T0.lit (lit8 hB (hr.win (m := s.mem) (d := 0) hq0 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c1)) [123, 34, 116, 104, 109, 34, 58, 123] (by decide) (by omega)
  lds hq0
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c2 => ?_
  have T2 : At (Bt s.mem p) _ (14) := T1.lit (litk hB (hr.win (m := s.mem) (d := 0) hq0 8 16 rfl rfl (by omega)) 6 (by decide) (by decide) (Decidable.not_not.mp c2)) [34, 97, 108, 108, 34, 58] (by decide) (by omega)
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq3 := adq hq0 14 14 rfl
  opn
  refine wp_call ((arr_a h (s' := s.dec) (FF.refl rfl rfl) T2 hq3 (o := 132070244352) (by decide) (by decide) (by decide) (fun q h1 h2 => hF q (.inr ⟨Nat.le_trans (by decide) h1, Nat.lt_of_lt_of_le h2 (by decide)⟩)) ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro s4 U us d4 IU Lus Nus T4 bz4 eq4 hs4 gs4 A4
  have hr := h.rd hs4
  have hq4 : p + nw d4 = p + nw d4 := rfl
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  refine wp_ev (glb hA s4.mem 68719483392 (by decide) (by decide) (by decide)) ?_
  rw [eq4]
  try nrm
  lds hq4
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c5 => ?_
  have T5 : At (Bt s.mem p) _ (d4 + 8) := T4.lit (lit8 hB (hr.win (m := s.mem) (d := d4) hq4 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c5)) [44, 34, 108, 101, 118, 101, 108, 80] (by decide) (by omega)
  lds hq4
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c6 => ?_
  have T6 : At (Bt s.mem p) _ (d4 + 15) := T5.lit (litk hB (hr.win (m := s.mem) (d := d4) hq4 8 16 rfl rfl (by omega)) 7 (by decide) (by decide) (Decidable.not_not.mp c6)) [97, 114, 97, 109, 115, 34, 58] (by decide) (by omega)
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq7 := adq hq4 15 15 rfl
  opn
  refine wp_call ((arr_a h (s' := s4.dec) (⟨hs4.ffi, hs4.same⟩) T6 hq7 (o := 133143986176) (by decide) (by decide) (by decide) (fun q h1 h2 => hF q (.inr ⟨Nat.le_trans (by decide) h1, Nat.lt_of_lt_of_le h2 (by decide)⟩)) ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro s8 P ps d8 IP Lps Nps T8 bz8 eq8 hs8 gs8 A8
  have hr := h.rd hs8
  have hq8 : p + nw d8 = p + nw d8 := rfl
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  refine wp_ev (glb hA s8.mem 68719483392 (by decide) (by decide) (by decide)) ?_
  rw [eq8]
  try nrm
  lds hq8
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c9 => ?_
  have T9 : At (Bt s.mem p) _ (d8 + 8) := T8.lit (lit8 hB (hr.win (m := s.mem) (d := d8) hq8 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c9)) [44, 34, 110, 97, 109, 101, 34, 58] (by decide) (by omega)
  have hq10 := adq hq8 8 8 rfl
  opn
  refine wp_call ((rd_a h (s' := s8.dec) (⟨hs8.ffi, hs8.same⟩) T9 hq10 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro s11 n Yn d11 In vn T11 bz11 eq11 hs11 gs11
  have A11 := args_q (o := 133143986176) A8 (by decide) gs11
  have hr := h.rd hs11
  have hq11 : p + nw d11 = p + nw d11 := rfl
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  refine wp_ev (glb hA s11.mem 68719483392 (by decide) (by decide) (by decide)) ?_
  rw [eq11]
  try nrm
  lds hq11
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c12 => ?_
  have T12 : At (Bt s.mem p) _ (d11 + 8) := T11.lit (lit8 hB (hr.win (m := s.mem) (d := d11) hq11 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c12)) [44, 34, 116, 121, 112, 101, 34, 58] (by decide) (by omega)
  have hq13 := adq hq11 8 8 rfl
  opn
  refine wp_call ((rd_a h (s' := s11.dec) (⟨hs11.ffi, hs11.same⟩) T12 hq13 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro s14 t Yt d14 It vt T14 bz14 eq14 hs14 gs14
  have A14 := args_q (o := 133143986176) A11 (by decide) gs14
  have hr := h.rd hs14
  have hq14 : p + nw d14 = p + nw d14 := rfl
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  refine wp_ev (glb hA s14.mem 68719483392 (by decide) (by decide) (by decide)) ?_
  rw [eq14]
  try nrm
  lds hq14
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c15 => ?_
  have T15 : At (Bt s.mem p) _ (d14 + 8) := T14.lit (lit8 hB (hr.win (m := s.mem) (d := d14) hq14 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c15)) [44, 34, 118, 97, 108, 117, 101, 34] (by decide) (by omega)
  lds hq14
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c16 => ?_
  have T16 : At (Bt s.mem p) _ (d14 + 9) := T15.lit (litk hB (hr.win (m := s.mem) (d := d14) hq14 8 16 rfl rfl (by omega)) 1 (by decide) (by decide) (Decidable.not_not.mp c16)) [58] (by decide) (by omega)
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq17 := adq hq14 9 9 rfl
  opn
  refine wp_call ((rd_a h (s' := s14.dec) (⟨hs14.ffi, hs14.same⟩) T16 hq17 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro s18 v Yv d18 Iv vv T18 bz18 eq18 hs18 gs18
  have A18 := args_q (o := 133143986176) A14 (by decide) gs18
  have hr := h.rd hs18
  have hq18 : p + nw d18 = p + nw d18 := rfl
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  refine wp_ev (glb hA s18.mem 68719483392 (by decide) (by decide) (by decide)) ?_
  rw [eq18]
  try nrm
  refine wp_ev (hr.b hq18 (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c19 => ?_)
  have t19 := lit1 (c := 125) 125 rfl (Decidable.not_not.mp c19)
  have T19 : At (Bt s.mem p) _ (d18 + 1) := T18.bytes t19 (by decide) (by omega) rfl
  refine wp_ev (hr.b (adq hq18 1 1 rfl) (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c20 => ?_)
  have t20 := lit1 (c := 125) 125 rfl (Decidable.not_not.mp c20)
  have T20 : At (Bt s.mem p) _ (d18 + 2) := T19.bytes t20 (by decide) (by omega) rfl
  refine wp_ev (hr.b (adq hq18 2 2 rfl) (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c21 => ?_)
  have t21 := lit1 (c := 10) 10 rfl (Decidable.not_not.mp c21)
  have hq22 := adq hq18 3 3 rfl
  have ln : LnAt s.mem p _ _ := T20.line t21 (by omega) (by simpa only [arrT, List.append_assoc, List.cons_append, List.nil_append] using rec_thm IU IP In It Iv)
  opn
  have h := hK s18.dec _ ps n t v  ⟨⟨hs18.ffi, hs18.same⟩, ln, A18, Lps, Nps, vn, vt⟩ vv
  rw [T20.len] at h
  rw [hq22, Fd_decl hctx]
  exact wp_call (h.imp (fun _ _ h => wp_pure (show wp _ _ _ _ from wp_pure h)) fun _ _ _ x => wp_throw x)

end ConPanqueque.Lift.Txt
#print axioms ConPanqueque.Lift.Txt.fe_r_thm_wp
