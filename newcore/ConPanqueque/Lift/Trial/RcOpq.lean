import ConPanqueque.Lift.Trial.RcThm

/-!
# Trial: the line of an opaque constant

GENERATED steps (the forms of the templates).
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front
open ConLeche.Json ConLeche.Frontend

variable {σ : Type}

/-- **The line of an opaque constant.** -/
theorem fe_r_opaque_wp {C : Ctx} (hctx : CtxOK C Nm.prog Nm.exns) {X : MlS → W → St σ → Prop} {F : W → Prop} {p : W} {n z : Nat} {s : St σ} (h : RcC C X F p n z s) (hF : ∀ q, RcS q → F q) {Q : W → St σ → Prop}
    (hK : ∀ s' l ps n t v (b : Bool), DcL C F p s s' l ⟨n, ps, t⟩ (.opaq ⟨n, ps, t⟩ v b) → v < 100000000000000 → wp (Nm.l_fe_decl C 7 (if b then 1 else 0) (nw n) (nw t) (nw v) (nw ps.length) 0 0) (fun _ => Q (p + nw (l.length + 1))) X s') :
    wp (Nm.l_fe_r_opaque C p) Q X s := by
  have hA := h.A
  have hP := h.P
  have hzn := h.zn
  have bz0 : 0 ≤ z := Nat.zero_le z
  have hB := Bt_lt s.mem p
  have hr : RdG C p n s.mem s.mem := ⟨h.ok, fun _ _ => rfl⟩
  have T0 := At.nil (Bt s.mem p)
  have hq0 : p = p + nw 0 := (BitVec.add_zero p).symm
  dsimp only [Nm.l_fe_r_opaque, Nm.s_fe_r_opaque]
  lds hq0
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c1 => ?_
  have T1 : At (Bt s.mem p) _ (8) := T0.lit (lit8 hB (hr.win (m := s.mem) (d := 0) hq0 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c1)) [123, 34, 111, 112, 97, 113, 117, 101] (by decide) (by omega)
  lds hq0
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c2 => ?_
  have T2 : At (Bt s.mem p) _ (16) := T1.lit (lit8 hB (hr.win (m := s.mem) (d := 0) hq0 8 16 rfl rfl (by omega)) (Decidable.not_not.mp c2)) [34, 58, 123, 34, 97, 108, 108, 34] (by decide) (by omega)
  lds hq0
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c3 => ?_
  have T3 : At (Bt s.mem p) _ (17) := T2.lit (litk hB (hr.win (m := s.mem) (d := 0) hq0 16 24 rfl rfl (by omega)) 1 (by decide) (by decide) (Decidable.not_not.mp c3)) [58] (by decide) (by omega)
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq4 := adq hq0 17 17 rfl
  opn
  refine wp_call ((arr_a h (s' := s.dec) (FF.refl rfl rfl) T3 hq4 (o := 132070244352) (by decide) (by decide) (by decide) (fun q h1 h2 => hF q (.inr ⟨Nat.le_trans (by decide) h1, Nat.lt_of_lt_of_le h2 (by decide)⟩)) ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro s5 U us d5 IU Lus Nus T5 bz5 eq5 hs5 gs5 A5
  have hr := h.rd hs5
  have hq5 : p + nw d5 = p + nw d5 := rfl
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  refine wp_ev (glb hA s5.mem 68719483392 (by decide) (by decide) (by decide)) ?_
  rw [eq5]
  try nrm
  lds hq5
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c6 => ?_
  have T6 : At (Bt s.mem p) _ (d5 + 8) := T5.lit (lit8 hB (hr.win (m := s.mem) (d := d5) hq5 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c6)) [44, 34, 105, 115, 85, 110, 115, 97] (by decide) (by omega)
  lds hq5
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c7 => ?_
  have T7 : At (Bt s.mem p) _ (d5 + 12) := T6.lit (litk hB (hr.win (m := s.mem) (d := d5) hq5 8 16 rfl rfl (by omega)) 4 (by decide) (by decide) (Decidable.not_not.mp c7)) [102, 101, 34, 58] (by decide) (by omega)
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq8 := adq hq5 12 12 rfl
  opn
  refine wp_call ((bool_a h (s' := s5.dec) (⟨hs5.ffi, hs5.same⟩) T7 hq8 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro s9 b d9 T9 bz9 eq9 hs9 gs9
  have hr := h.rd hs9
  have hq9 : p + nw d9 = p + nw d9 := rfl
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  refine wp_ev (glb hA s9.mem 68719483392 (by decide) (by decide) (by decide)) ?_
  rw [eq9]
  try nrm
  lds hq9
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c10 => ?_
  have T10 : At (Bt s.mem p) _ (d9 + 8) := T9.lit (lit8 hB (hr.win (m := s.mem) (d := d9) hq9 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c10)) [44, 34, 108, 101, 118, 101, 108, 80] (by decide) (by omega)
  lds hq9
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c11 => ?_
  have T11 : At (Bt s.mem p) _ (d9 + 15) := T10.lit (litk hB (hr.win (m := s.mem) (d := d9) hq9 8 16 rfl rfl (by omega)) 7 (by decide) (by decide) (Decidable.not_not.mp c11)) [97, 114, 97, 109, 115, 34, 58] (by decide) (by omega)
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq12 := adq hq9 15 15 rfl
  opn
  refine wp_call ((arr_a h (s' := s9.dec) (⟨hs9.ffi, hs9.same⟩) T11 hq12 (o := 133143986176) (by decide) (by decide) (by decide) (fun q h1 h2 => hF q (.inr ⟨Nat.le_trans (by decide) h1, Nat.lt_of_lt_of_le h2 (by decide)⟩)) ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro s13 P ps d13 IP Lps Nps T13 bz13 eq13 hs13 gs13 A13
  have hr := h.rd hs13
  have hq13 : p + nw d13 = p + nw d13 := rfl
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  refine wp_ev (glb hA s13.mem 68719483392 (by decide) (by decide) (by decide)) ?_
  rw [eq13]
  try nrm
  lds hq13
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c14 => ?_
  have T14 : At (Bt s.mem p) _ (d13 + 8) := T13.lit (lit8 hB (hr.win (m := s.mem) (d := d13) hq13 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c14)) [44, 34, 110, 97, 109, 101, 34, 58] (by decide) (by omega)
  have hq15 := adq hq13 8 8 rfl
  opn
  refine wp_call ((rd_a h (s' := s13.dec) (⟨hs13.ffi, hs13.same⟩) T14 hq15 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro s16 n Yn d16 In vn T16 bz16 eq16 hs16 gs16
  have A16 := args_q (o := 133143986176) A13 (by decide) gs16
  have hr := h.rd hs16
  have hq16 : p + nw d16 = p + nw d16 := rfl
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  refine wp_ev (glb hA s16.mem 68719483392 (by decide) (by decide) (by decide)) ?_
  rw [eq16]
  try nrm
  lds hq16
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c17 => ?_
  have T17 : At (Bt s.mem p) _ (d16 + 8) := T16.lit (lit8 hB (hr.win (m := s.mem) (d := d16) hq16 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c17)) [44, 34, 116, 121, 112, 101, 34, 58] (by decide) (by omega)
  have hq18 := adq hq16 8 8 rfl
  opn
  refine wp_call ((rd_a h (s' := s16.dec) (⟨hs16.ffi, hs16.same⟩) T17 hq18 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro s19 t Yt d19 It vt T19 bz19 eq19 hs19 gs19
  have A19 := args_q (o := 133143986176) A16 (by decide) gs19
  have hr := h.rd hs19
  have hq19 : p + nw d19 = p + nw d19 := rfl
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  refine wp_ev (glb hA s19.mem 68719483392 (by decide) (by decide) (by decide)) ?_
  rw [eq19]
  try nrm
  lds hq19
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c20 => ?_
  have T20 : At (Bt s.mem p) _ (d19 + 8) := T19.lit (lit8 hB (hr.win (m := s.mem) (d := d19) hq19 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c20)) [44, 34, 118, 97, 108, 117, 101, 34] (by decide) (by omega)
  lds hq19
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c21 => ?_
  have T21 : At (Bt s.mem p) _ (d19 + 9) := T20.lit (litk hB (hr.win (m := s.mem) (d := d19) hq19 8 16 rfl rfl (by omega)) 1 (by decide) (by decide) (Decidable.not_not.mp c21)) [58] (by decide) (by omega)
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq22 := adq hq19 9 9 rfl
  opn
  refine wp_call ((rd_a h (s' := s19.dec) (⟨hs19.ffi, hs19.same⟩) T21 hq22 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro s23 v Yv d23 Iv vv T23 bz23 eq23 hs23 gs23
  have A23 := args_q (o := 133143986176) A19 (by decide) gs23
  have hr := h.rd hs23
  have hq23 : p + nw d23 = p + nw d23 := rfl
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  refine wp_ev (glb hA s23.mem 68719483392 (by decide) (by decide) (by decide)) ?_
  rw [eq23]
  try nrm
  refine wp_ev (hr.b hq23 (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c24 => ?_)
  have t24 := lit1 (c := 125) 125 rfl (Decidable.not_not.mp c24)
  have T24 : At (Bt s.mem p) _ (d23 + 1) := T23.bytes t24 (by decide) (by omega) rfl
  refine wp_ev (hr.b (adq hq23 1 1 rfl) (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c25 => ?_)
  have t25 := lit1 (c := 125) 125 rfl (Decidable.not_not.mp c25)
  have T25 : At (Bt s.mem p) _ (d23 + 2) := T24.bytes t25 (by decide) (by omega) rfl
  refine wp_ev (hr.b (adq hq23 2 2 rfl) (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c26 => ?_)
  have t26 := lit1 (c := 10) 10 rfl (Decidable.not_not.mp c26)
  have hq27 := adq hq23 3 3 rfl
  have ln : LnAt s.mem p _ _ := T25.line t26 (by omega) (by simpa only [arrT, List.append_assoc, List.cons_append, List.nil_append] using rec_opaque IU b IP In It Iv)
  opn
  have h := hK s23.dec _ ps n t v b ⟨⟨hs23.ffi, hs23.same⟩, ln, A23, Lps, Nps, vn, vt⟩ vv
  rw [T25.len] at h
  rw [hq27, Fd_decl hctx]
  exact wp_call (h.imp (fun _ _ h => wp_pure (show wp _ _ _ _ from wp_pure h)) fun _ _ _ x => wp_throw x)

end ConPanqueque.Lift.Txt
#print axioms ConPanqueque.Lift.Txt.fe_r_opaque_wp
