import ConPanqueque.Lift.Checker.LnForm

/-!
# the line readers of the binders

GENERATED steps (the forms of the templates).
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front
open ConLeche.Json

variable {σ : Type}

theorem fe_pi_wp {C : Ctx} (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) {X : MlS → W → St σ → Prop} (hP : ∀ s, X (nm [69, 114, 114]) 15 s) {p : W} {n : Nat} (hr : RdOk C p n) (hn : 512 ≤ n) {z : Nat} (hzn : z < n) {Q : W → St σ → Prop} {s : St σ} (hz : Bt s.mem p z = 0)
    (hK : ∀ s' : St σ, s'.mem = s.mem → s'.ffi = s.ffi → ∀ l i x bi t b y z, LnAt s.mem p l (.expr i (.forallE x bi t b)) → Fre C s.mem i → (z ≠ 0 ∧ b < 1000000000) → (y ≠ 0 ∧ t < 1000000000) → i < 1000000000 →
      ld32 C s.mem (108447924224 + nw t <<< (2 : Nat)) = some y → ld32 C s.mem (108447924224 + nw b <<< (2 : Nat)) = some z → wp (Nm.l_fe_bind C (p + nw (l.length + 1)) 6 y z (nw i)) Q X s') :
    wp (Nm.l_fe_pi C p) Q X s := by
  have hB := Bt_lt s.mem p
  have hq0 : p = p + nw 0 := (BitVec.add_zero p).symm
  have T0 := At.nil (Bt s.mem p)
  dsimp only [Nm.l_fe_pi, Nm.s_fe_pi]
  lds hq0
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c1 => ?_
  have T1 : At (Bt s.mem p) _ (8) := T0.lit (lit8 hB (hr.win (m := s.mem) (d := 0) hq0 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c1)) [123, 34, 102, 111, 114, 97, 108, 108] (by decide) (by omega)
  lds hq0
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c2 => ?_
  have T2 : At (Bt s.mem p) _ (16) := T1.lit (lit8 hB (hr.win (m := s.mem) (d := 0) hq0 8 16 rfl rfl (by omega)) (Decidable.not_not.mp c2)) [69, 34, 58, 123, 34, 98, 105, 110] (by decide) (by omega)
  lds hq0
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c3 => ?_
  have T3 : At (Bt s.mem p) _ (24) := T2.lit (lit8 hB (hr.win (m := s.mem) (d := 0) hq0 16 24 rfl rfl (by omega)) (Decidable.not_not.mp c3)) [100, 101, 114, 73, 110, 102, 111, 34] (by decide) (by omega)
  lds hq0
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c4 => ?_
  have T4 : At (Bt s.mem p) _ (26) := T3.lit (litk hB (hr.win (m := s.mem) (d := 0) hq0 24 32 rfl rfl (by omega)) 2 (by decide) (by decide) (Decidable.not_not.mp c4)) [58, 34] (by decide) (by omega)
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq5 := adq hq0 26 26 rfl
  lds hq5
  opn
  refine wp_bi (p := p) T4 (fun w q => [w, q, p]) ?_ ?_
  · refine wp_ite (fun c6 => ?_) fun _ => ?_
    · have T6 : At (Bt s.mem p) _ (34) := T4.lit (lit8 hB (hr.win (m := s.mem) (d := 26) hq5 0 8 rfl rfl (by omega)) c6) [100, 101, 102, 97, 117, 108, 116, 34] (by decide) (by omega)
      have hq7 := adq hq5 8 8 rfl
      exact wp_pure ⟨rfl, .default, _, _, _, rfl, hq7, by omega, T6⟩
    refine wp_ite (fun c8 => ?_) fun _ => ?_
    · lds hq5
      opn
      refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c9 => ?_
      have T9 : At (Bt s.mem p) _ (34) := T4.lit (lit8 hB (hr.win (m := s.mem) (d := 26) hq5 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c9)) [105, 109, 112, 108, 105, 99, 105, 116] (by decide) (by omega)
      lds hq5
      refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c10 => ?_
      have T10 : At (Bt s.mem p) _ (35) := T9.lit (litk hB (hr.win (m := s.mem) (d := 26) hq5 8 16 rfl rfl (by omega)) 1 (by decide) (by decide) (Decidable.not_not.mp c10)) [34] (by decide) (by omega)
      refine wp_pure ?_
      show wp _ _ _ _
      nrm
      have hq11 := adq hq5 9 9 rfl
      exact wp_pure ⟨rfl, .implicit, _, _, _, rfl, hq11, by omega, T10.assoc⟩
    refine wp_ite (fun c12 => ?_) fun _ => ?_
    · lds hq5
      opn
      refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c13 => ?_
      have T13 : At (Bt s.mem p) _ (34) := T4.lit (lit8 hB (hr.win (m := s.mem) (d := 26) hq5 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c13)) [105, 110, 115, 116, 73, 109, 112, 108] (by decide) (by omega)
      lds hq5
      refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c14 => ?_
      have T14 : At (Bt s.mem p) _ (39) := T13.lit (litk hB (hr.win (m := s.mem) (d := 26) hq5 8 16 rfl rfl (by omega)) 5 (by decide) (by decide) (Decidable.not_not.mp c14)) [105, 99, 105, 116, 34] (by decide) (by omega)
      refine wp_pure ?_
      show wp _ _ _ _
      nrm
      have hq15 := adq hq5 13 13 rfl
      exact wp_pure ⟨rfl, .instImplicit, _, _, _, rfl, hq15, by omega, T14.assoc⟩
    lds hq5
    opn
    refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c16 => ?_
    have T16 : At (Bt s.mem p) _ (34) := T4.lit (lit8 hB (hr.win (m := s.mem) (d := 26) hq5 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c16)) [115, 116, 114, 105, 99, 116, 73, 109] (by decide) (by omega)
    lds hq5
    refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c17 => ?_
    have T17 : At (Bt s.mem p) _ (41) := T16.lit (litk hB (hr.win (m := s.mem) (d := 26) hq5 8 16 rfl rfl (by omega)) 7 (by decide) (by decide) (Decidable.not_not.mp c17)) [112, 108, 105, 99, 105, 116, 34] (by decide) (by omega)
    refine wp_pure ?_
    show wp _ _ _ _
    nrm
    have hq18 := adq hq5 15 15 rfl
    exact wp_pure ⟨rfl, .strictImplicit, _, _, _, rfl, hq18, by omega, T17.assoc⟩
  intro bi wb q19 d19 hq19 b19 T19
  show wp _ _ _ _
  nrm
  lds hq19
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c20 => ?_
  have T20 : At (Bt s.mem p) _ (d19 + 8) := T19.lit (lit8 hB (hr.win (m := s.mem) (d := d19) hq19 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c20)) [44, 34, 98, 111, 100, 121, 34, 58] (by decide) (by omega)
  lds hq19
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq21 := adq hq19 8 8 rfl
  opn
  digs
  refine digT_wp (d := d19 + 8) hq21 (fun k hk => hr.dom _ (by omega)) (xor_win hB (hr.win (m := s.mem) (d := d19) hq19 8 16 rfl rfl (by omega))) (by opn; exact bad_call hA hP _) fun n22 b N22 => ?_
  show wp _ _ _ _
  nrm
  have b22 := N22.n9; have vb := N22.lt
  obtain ⟨Yb, Ib, T22⟩ := T20.num N22 (by omega)
  obtain ⟨d22, hd22⟩ : ∃ x, x = d19 + 8 + n22 := ⟨_, rfl⟩
  rw [← hd22] at T22 ⊢
  have hq22 : p + nw d22 = p + nw d22 := rfl
  lds hq22
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c23 => ?_
  have T23 : At (Bt s.mem p) _ (d22 + 8) := T22.lit (lit8 hB (hr.win (m := s.mem) (d := d22) hq22 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c23)) [44, 34, 110, 97, 109, 101, 34, 58] (by decide) (by omega)
  have hq24 := adq hq22 8 8 rfl
  refine wp_ev (hr.b hq24 (by omega)) ?_
  opn
  refine skip_wp hr hz hzn (T23.le_z hz) hq24 [nw b, wb, 0, p] 2 (by simp only [List.length_cons, List.length_nil]; decide) (by opn; exact bad_call hA hP _) (fun _ _ => bad_call hA hP _) fun s25 n25 x Yx m25 f25 b25 l25 Ix t25 => ?_
  obtain ⟨_, clk25, _⟩ := s25
  dsimp only at m25 f25
  subst m25 f25
  show wp _ _ _ _
  nrm
  have T25 := T23.bytes t25 (int_ok Ix) (by omega) l25
  obtain ⟨d25, hd25⟩ : ∃ x, x = d22 + 8 + n25 := ⟨_, rfl⟩
  rw [← hd25] at T25 ⊢
  have hq25 : p + nw d25 = p + nw d25 := rfl
  lds hq25
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c26 => ?_
  have T26 : At (Bt s.mem p) _ (d25 + 8) := T25.lit (lit8 hB (hr.win (m := s.mem) (d := d25) hq25 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c26)) [44, 34, 116, 121, 112, 101, 34, 58] (by decide) (by omega)
  lds hq25
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq27 := adq hq25 8 8 rfl
  opn
  digs
  refine digT_wp (d := d25 + 8) hq27 (fun k hk => hr.dom _ (by omega)) (xor_win hB (hr.win (m := s.mem) (d := d25) hq25 8 16 rfl rfl (by omega))) (by opn; exact bad_call hA hP _) fun n28 t N28 => ?_
  show wp _ _ _ _
  nrm
  have b28 := N28.n9; have vt := N28.lt
  obtain ⟨Yt, It, T28⟩ := T26.num N28 (by omega)
  obtain ⟨d28, hd28⟩ : ∃ x, x = d25 + 8 + n28 := ⟨_, rfl⟩
  rw [← hd28] at T28 ⊢
  have hq28 : p + nw d28 = p + nw d28 := rfl
  lds hq28
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c29 => ?_
  have T29 : At (Bt s.mem p) _ (d28 + 7) := T28.lit (litk hB (hr.win (m := s.mem) (d := d28) hq28 0 8 rfl rfl (by omega)) 7 (by decide) (by decide) (Decidable.not_not.mp c29)) [125, 44, 34, 105, 101, 34, 58] (by decide) (by omega)
  lds hq28
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq30 := adq hq28 7 7 rfl
  opn
  digs
  refine digT_wp (d := d28 + 7) hq30 (fun k hk => hr.dom _ (by omega)) (xor_win hB (join hB (hr.win (m := s.mem) (d := d28) hq28 0 8 rfl rfl (by omega)) (hr.win (m := s.mem) (d := d28) hq28 8 16 rfl rfl (by omega)) (k := 7) (by decide) (i := 56) (j := 8) rfl rfl)) (by opn; exact bad_call hA hP _) fun n31 i N31 => ?_
  show wp _ _ _ _
  nrm
  have b31 := N31.n9; have vi := N31.lt
  obtain ⟨Yi, Ii, T31⟩ := T29.num N31 (by omega)
  obtain ⟨d31, hd31⟩ : ∃ x, x = d28 + 7 + n31 := ⟨_, rfl⟩
  rw [← hd31] at T31 ⊢
  have hq31 : p + nw d31 = p + nw d31 := rfl
  refine wp_ev (hr.b hq31 (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c32 => ?_)
  have t32 := lit1 (c := 125) 125 rfl (Decidable.not_not.mp c32)
  have T32 : At (Bt s.mem p) _ (d31 + 1) := T31.bytes t32 (by decide) (by omega) rfl
  refine wp_ev (hr.b (adq hq31 1 1 rfl) (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c33 => ?_)
  have t33 := lit1 (c := 10) 10 rfl (Decidable.not_not.mp c33)
  have hq34 := adq hq31 2 2 rfl
  obtain ⟨u0, hu0⟩ := tab_ex hA s.mem 108447924224 (by decide) vi
  refine wp_ev hu0 (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c35 => ?_)
  have hie : Fre C s.mem i := hu0.trans (congrArg some (Decidable.not_not.mp c35))
  obtain ⟨yb, hb⟩ := tab_ex hA s.mem 108447924224 (by decide) vb
  refine wp_ev hb (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c36 => ?_)
  have lb : yb ≠ 0 := c36
  obtain ⟨yt, ht⟩ := tab_ex hA s.mem 108447924224 (by decide) vt
  refine wp_ev ht (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c37 => ?_)
  have lt : yt ≠ 0 := c37
  have ln : LnAt s.mem p _ _ := T32.line t33 (by omega) (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using rec_pi bi Ib Ix It Ii)
  have h := hK (St.dec ⟨s.mem, clk25, s.ffi⟩) rfl rfl _ i x bi t b _ _ ln hie ⟨lb, vb⟩ ⟨lt, vt⟩ vi ht hb
  rw [T32.len] at h
  rw [Nd.Fd_bind hctx, hq34]
  exact wp_call (h.imp (fun _ _ h => wp_pure h) fun _ _ _ x => wp_throw x)

end ConPanqueque.Lift.Txt
#print axioms ConPanqueque.Lift.Txt.fe_pi_wp
