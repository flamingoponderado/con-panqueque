import ConPanqueque.Lift.Trial.LnBv

/-!
# Trial: the line readers of the lines that begin with their index

GENERATED steps (the forms of the templates).
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front
open ConLeche.Json

variable {σ : Type}

theorem fe_ie_wp {C : Ctx} (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) {X : MlS → W → St σ → Prop} (hP : ∀ s, X (nm [69, 114, 114]) 15 s) {p : W} {n : Nat} (hr : RdOk C p n) (hn : 512 ≤ n) {z : Nat} (hzn : z < n) {Q : W → St σ → Prop} {s : St σ} (hz : Bt s.mem p z = 0) (T0 : At (Bt s.mem p) [123, 34, 105, 101, 34, 58] 6)
    (hbind : ∀ s' : St σ, s'.mem = s.mem → s'.ffi = s.ffi → ∀ (l : List UInt8) (i x : Nat) (bi : ConLeche.Frontend.BinderInfoRec) (t b : Nat) (y z : W), LnAt s.mem p l (.expr i (.lam x bi t b)) → s.mem 68719483136 = nw i → b < i → t < i → i < 1000000000 →
      ld32 C s.mem (108447924224 + nw t <<< (2 : Nat)) = some y → ld32 C s.mem (108447924224 + nw b <<< (2 : Nat)) = some z → wp (Nm.l_fe_bind C (p + nw (l.length + 1)) 5 y z (nw i)) Q X s')
    (hsort : ∀ s' : St σ, s'.mem = s.mem → s'.ffi = s.ffi → ∀ (l : List UInt8) (i u : Nat) (y : W), LnAt s.mem p l (.expr i (.sort u)) → s.mem 68719483136 = nw i → i < 1000000000 → u < (s.mem 68719483152).toNat → u < 1000000000 →
      ld32 C s.mem (112742891520 + nw u <<< (2 : Nat)) = some y → wp (Nm.l_fe_misc C (p + nw (l.length + 1)) (nw i) 2 y 0 0) Q X s')
    (hlet : ∀ (d i : Nat) (Yi : List UInt8), IntText Yi i → i < 1000000000 → d ≤ 20 → At (Bt s.mem p) ([123, 34, 105, 101, 34, 58] ++ Yi) d → s.mem 68719483136 = nw i → wp (Fd C Nm.prog (nm [102, 101, 95, 108, 101, 116]) [p, p + nw d, nw i]) Q X s.dec)
    (hproj : ∀ (d i : Nat) (Yi : List UInt8), IntText Yi i → i < 1000000000 → d ≤ 20 → At (Bt s.mem p) ([123, 34, 105, 101, 34, 58] ++ Yi) d → s.mem 68719483136 = nw i → wp (Fd C Nm.prog (nm [102, 101, 95, 112, 114, 111, 106]) [p, p + nw d, nw i]) Q X s.dec)
    (hnat : ∀ (d i : Nat) (Yi : List UInt8), IntText Yi i → i < 1000000000 → d ≤ 20 → At (Bt s.mem p) ([123, 34, 105, 101, 34, 58] ++ Yi) d → s.mem 68719483136 = nw i → wp (Fd C Nm.prog (nm [102, 101, 95, 110, 97, 116]) [p, p + nw d, nw i]) Q X s.dec)
    (hstr : ∀ (d i : Nat) (Yi : List UInt8), IntText Yi i → i < 1000000000 → d ≤ 20 → At (Bt s.mem p) ([123, 34, 105, 101, 34, 58] ++ Yi) d → s.mem 68719483136 = nw i → wp (Fd C Nm.prog (nm [102, 101, 95, 115, 116, 114]) [p, p + nw d, nw i]) Q X s.dec) :
    wp (Nm.l_fe_ie C p) Q X s := by
  have hB := Bt_lt s.mem p
  have hq0 : p + 6 = p + nw 6 := rfl
  dsimp only [Nm.l_fe_ie, Nm.s_fe_ie]
  lds hq0
  opn
  digs
  refine digT_wp (d := 6) hq0 (fun k hk => hr.dom _ (by omega)) (xor_win hB (hr.win (m := s.mem) (d := 6) hq0 0 8 rfl rfl (by omega))) (by opn; exact bad_call hA hP _) fun n1 i N1 => ?_
  show wp _ _ _ _
  nrm
  have b1 := N1.n9; have vi := N1.lt
  obtain ⟨Yi, Ii, T1⟩ := T0.num N1 (by omega)
  obtain ⟨d1, hd1⟩ : ∃ x, x = 6 + n1 := ⟨_, rfl⟩
  rw [← hd1] at T1 ⊢
  have hq1 : p + nw d1 = p + nw d1 := rfl
  refine wp_ev (glb hA s.mem 68719483136 (by decide) (by decide) (by decide)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c2 => ?_)
  have hie := (Decidable.not_not.mp c2).symm
  lds hq1
  opn
  refine wp_ite (fun c3 => ?_) fun _ => ?_
  · have T3 : At (Bt s.mem p) _ (d1 + 8) := T1.lit (lit8 hB (hr.win (m := s.mem) (d := d1) hq1 0 8 rfl rfl (by omega)) c3) [44, 34, 108, 97, 109, 34, 58, 123] (by decide) (by omega)
    have hq4 := adq hq1 8 8 rfl
    lds hq4
    opn
    refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c5 => ?_
    have T5 : At (Bt s.mem p) _ (d1 + 16) := T3.lit (lit8 hB (hr.win (m := s.mem) (d := d1 + 8) hq4 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c5)) [34, 98, 105, 110, 100, 101, 114, 73] (by decide) (by omega)
    lds hq4
    refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c6 => ?_
    have T6 : At (Bt s.mem p) _ (d1 + 22) := T5.lit (litk hB (hr.win (m := s.mem) (d := d1 + 8) hq4 8 16 rfl rfl (by omega)) 6 (by decide) (by decide) (Decidable.not_not.mp c6)) [110, 102, 111, 34, 58, 34] (by decide) (by omega)
    refine wp_pure ?_
    show wp _ _ _ _
    nrm
    have hq7 := adq hq4 14 14 rfl
    lds hq7
    opn
    refine wp_bi (p := p) T6 (fun w q => [w, nw i, q, p]) ?_ ?_
    · refine wp_ite (fun c8 => ?_) fun _ => ?_
      · have T8 : At (Bt s.mem p) _ (d1 + 30) := T6.lit (lit8 hB (hr.win (m := s.mem) (d := d1 + 22) hq7 0 8 rfl rfl (by omega)) c8) [100, 101, 102, 97, 117, 108, 116, 34] (by decide) (by omega)
        have hq9 := adq hq7 8 8 rfl
        exact wp_pure ⟨rfl, .default, _, _, _, rfl, hq9, by omega, T8⟩
      refine wp_ite (fun c10 => ?_) fun _ => ?_
      · lds hq7
        opn
        refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c11 => ?_
        have T11 : At (Bt s.mem p) _ (d1 + 30) := T6.lit (lit8 hB (hr.win (m := s.mem) (d := d1 + 22) hq7 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c11)) [105, 109, 112, 108, 105, 99, 105, 116] (by decide) (by omega)
        lds hq7
        refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c12 => ?_
        have T12 : At (Bt s.mem p) _ (d1 + 31) := T11.lit (litk hB (hr.win (m := s.mem) (d := d1 + 22) hq7 8 16 rfl rfl (by omega)) 1 (by decide) (by decide) (Decidable.not_not.mp c12)) [34] (by decide) (by omega)
        refine wp_pure ?_
        show wp _ _ _ _
        nrm
        have hq13 := adq hq7 9 9 rfl
        exact wp_pure ⟨rfl, .implicit, _, _, _, rfl, hq13, by omega, T12.assoc⟩
      refine wp_ite (fun c14 => ?_) fun _ => ?_
      · lds hq7
        opn
        refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c15 => ?_
        have T15 : At (Bt s.mem p) _ (d1 + 30) := T6.lit (lit8 hB (hr.win (m := s.mem) (d := d1 + 22) hq7 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c15)) [105, 110, 115, 116, 73, 109, 112, 108] (by decide) (by omega)
        lds hq7
        refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c16 => ?_
        have T16 : At (Bt s.mem p) _ (d1 + 35) := T15.lit (litk hB (hr.win (m := s.mem) (d := d1 + 22) hq7 8 16 rfl rfl (by omega)) 5 (by decide) (by decide) (Decidable.not_not.mp c16)) [105, 99, 105, 116, 34] (by decide) (by omega)
        refine wp_pure ?_
        show wp _ _ _ _
        nrm
        have hq17 := adq hq7 13 13 rfl
        exact wp_pure ⟨rfl, .instImplicit, _, _, _, rfl, hq17, by omega, T16.assoc⟩
      lds hq7
      opn
      refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c18 => ?_
      have T18 : At (Bt s.mem p) _ (d1 + 30) := T6.lit (lit8 hB (hr.win (m := s.mem) (d := d1 + 22) hq7 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c18)) [115, 116, 114, 105, 99, 116, 73, 109] (by decide) (by omega)
      lds hq7
      refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c19 => ?_
      have T19 : At (Bt s.mem p) _ (d1 + 37) := T18.lit (litk hB (hr.win (m := s.mem) (d := d1 + 22) hq7 8 16 rfl rfl (by omega)) 7 (by decide) (by decide) (Decidable.not_not.mp c19)) [112, 108, 105, 99, 105, 116, 34] (by decide) (by omega)
      refine wp_pure ?_
      show wp _ _ _ _
      nrm
      have hq20 := adq hq7 15 15 rfl
      exact wp_pure ⟨rfl, .strictImplicit, _, _, _, rfl, hq20, by omega, T19.assoc⟩
    intro bi wb q21 d21 hq21 b21 T21
    show wp _ _ _ _
    nrm
    lds hq21
    opn
    refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c22 => ?_
    have T22 : At (Bt s.mem p) _ (d21 + 8) := T21.lit (lit8 hB (hr.win (m := s.mem) (d := d21) hq21 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c22)) [44, 34, 98, 111, 100, 121, 34, 58] (by decide) (by omega)
    lds hq21
    refine wp_pure ?_
    show wp _ _ _ _
    nrm
    have hq23 := adq hq21 8 8 rfl
    opn
    digs
    refine digT_wp (d := d21 + 8) hq23 (fun k hk => hr.dom _ (by omega)) (xor_win hB (hr.win (m := s.mem) (d := d21) hq21 8 16 rfl rfl (by omega))) (by opn; exact bad_call hA hP _) fun n24 b N24 => ?_
    show wp _ _ _ _
    nrm
    have b24 := N24.n9; have vb := N24.lt
    obtain ⟨Yb, Ib, T24⟩ := T22.num N24 (by omega)
    obtain ⟨d24, hd24⟩ : ∃ x, x = d21 + 8 + n24 := ⟨_, rfl⟩
    rw [← hd24] at T24 ⊢
    have hq24 : p + nw d24 = p + nw d24 := rfl
    lds hq24
    opn
    refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c25 => ?_
    have T25 : At (Bt s.mem p) _ (d24 + 8) := T24.lit (lit8 hB (hr.win (m := s.mem) (d := d24) hq24 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c25)) [44, 34, 110, 97, 109, 101, 34, 58] (by decide) (by omega)
    have hq26 := adq hq24 8 8 rfl
    refine wp_ev (hr.b hq26 (by omega)) ?_
    opn
    refine skip_wp hr hz hzn (T25.le_z hz) hq26 [nw b, wb, nw i, 0, p] 3 (by simp only [List.length_cons, List.length_nil]; decide) (by opn; exact bad_call hA hP _) (fun _ _ => bad_call hA hP _) fun s27 n27 x Yx m27 f27 b27 l27 Ix t27 => ?_
    obtain ⟨_, clk27, _⟩ := s27
    dsimp only at m27 f27
    subst m27 f27
    show wp _ _ _ _
    nrm
    have T27 := T25.bytes t27 (int_ok Ix) (by omega) l27
    obtain ⟨d27, hd27⟩ : ∃ x, x = d24 + 8 + n27 := ⟨_, rfl⟩
    rw [← hd27] at T27 ⊢
    have hq27 : p + nw d27 = p + nw d27 := rfl
    lds hq27
    opn
    refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c28 => ?_
    have T28 : At (Bt s.mem p) _ (d27 + 8) := T27.lit (lit8 hB (hr.win (m := s.mem) (d := d27) hq27 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c28)) [44, 34, 116, 121, 112, 101, 34, 58] (by decide) (by omega)
    lds hq27
    refine wp_pure ?_
    show wp _ _ _ _
    nrm
    have hq29 := adq hq27 8 8 rfl
    opn
    digs
    refine digT_wp (d := d27 + 8) hq29 (fun k hk => hr.dom _ (by omega)) (xor_win hB (hr.win (m := s.mem) (d := d27) hq27 8 16 rfl rfl (by omega))) (by opn; exact bad_call hA hP _) fun n30 t N30 => ?_
    show wp _ _ _ _
    nrm
    have b30 := N30.n9; have vt := N30.lt
    obtain ⟨Yt, It, T30⟩ := T28.num N30 (by omega)
    obtain ⟨d30, hd30⟩ : ∃ x, x = d27 + 8 + n30 := ⟨_, rfl⟩
    rw [← hd30] at T30 ⊢
    have hq30 : p + nw d30 = p + nw d30 := rfl
    refine wp_ev (hr.b hq30 (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c31 => ?_)
    have t31 := lit1 (c := 125) 125 rfl (Decidable.not_not.mp c31)
    have T31 : At (Bt s.mem p) _ (d30 + 1) := T30.bytes t31 (by decide) (by omega) rfl
    refine wp_ev (hr.b (adq hq30 1 1 rfl) (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c32 => ?_)
    have t32 := lit1 (c := 125) 125 rfl (Decidable.not_not.mp c32)
    have T32 : At (Bt s.mem p) _ (d30 + 2) := T31.bytes t32 (by decide) (by omega) rfl
    refine wp_ev (hr.b (adq hq30 2 2 rfl) (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c33 => ?_)
    have t33 := lit1 (c := 10) 10 rfl (Decidable.not_not.mp c33)
    have hq34 := adq hq30 3 3 rfl
    refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c35 => ?_
    have lb : b < i := le_nw (by omega) (by omega) c35
    refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c36 => ?_
    have lt : t < i := le_nw (by omega) (by omega) c36
    obtain ⟨yt, ht⟩ := tab_ex hA s.mem 108447924224 (by decide) vt
    refine wp_ev ht ?_
    obtain ⟨yb, hb⟩ := tab_ex hA s.mem 108447924224 (by decide) vb
    refine wp_ev hb ?_
    have ln : LnAt s.mem p _ _ := T32.line t33 (by omega) (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using rec_lam bi Ib Ix It Ii)
    have h := hbind (St.dec ⟨s.mem, clk27, s.ffi⟩) rfl rfl _ i x bi t b _ _ ln hie lb lt vi ht hb
    rw [T32.len] at h
    rw [Nd.Fd_bind hctx, hq34]
    exact wp_call (h.imp (fun _ _ h => wp_pure h) fun _ _ _ x => wp_throw x)
  try (refine wp_pure ?_; show wp _ _ _ _; nrm)
  opn
  refine wp_ite (fun c38 => ?_) fun _ => ?_
  · have T38 : At (Bt s.mem p) _ (d1 + 8) := T1.lit (lit8 hB (hr.win (m := s.mem) (d := d1) hq1 0 8 rfl rfl (by omega)) c38) [44, 34, 115, 111, 114, 116, 34, 58] (by decide) (by omega)
    have hq39 := adq hq1 8 8 rfl
    lds hq39
    opn
    digs
    refine digT_wp (d := d1 + 8) hq39 (fun k hk => hr.dom _ (by omega)) (xor_win hB (hr.win (m := s.mem) (d := d1 + 8) hq39 0 8 rfl rfl (by omega))) (by opn; exact bad_call hA hP _) fun n40 u N40 => ?_
    show wp _ _ _ _
    nrm
    have b40 := N40.n9; have vu := N40.lt
    obtain ⟨Yu, Iu, T40⟩ := T38.num N40 (by omega)
    obtain ⟨d40, hd40⟩ : ∃ x, x = d1 + 8 + n40 := ⟨_, rfl⟩
    rw [← hd40] at T40 ⊢
    have hq40 : p + nw d40 = p + nw d40 := rfl
    refine wp_ev (hr.b hq40 (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c41 => ?_)
    have t41 := lit1 (c := 125) 125 rfl (Decidable.not_not.mp c41)
    have T41 : At (Bt s.mem p) _ (d40 + 1) := T40.bytes t41 (by decide) (by omega) rfl
    refine wp_ev (hr.b (adq hq40 1 1 rfl) (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c42 => ?_)
    have t42 := lit1 (c := 10) 10 rfl (Decidable.not_not.mp c42)
    have hq43 := adq hq40 2 2 rfl
    refine wp_ev (glb hA s.mem 68719483152 (by decide) (by decide) (by decide)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c44 => ?_)
    have lu : u < (s.mem 68719483152).toNat := by rw [BitVec.le_def, nw_toNat (n := u) (by omega)] at c44; omega
    obtain ⟨yu, hu⟩ := tab_ex hA s.mem 112742891520 (by decide) vu
    refine wp_ev hu ?_
    have ln : LnAt s.mem p _ _ := T41.line t42 (by omega) (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using rec_sort Iu Ii)
    have h := hsort s.dec rfl rfl _ i u _ ln hie vi lu vu hu
    rw [T41.len] at h
    rw [Fd_misc hctx, hq43]
    exact wp_call (h.imp (fun _ _ h => wp_pure h) fun _ _ _ x => wp_throw x)
  try (refine wp_pure ?_; show wp _ _ _ _; nrm)
  opn
  refine wp_ite (fun _ => ?_) fun _ => ?_
  · exact wp_call ((hlet _ i _ Ii vi (by omega) T1 hie).imp (fun _ _ h => wp_pure h) fun _ _ _ x => wp_throw x)
  try (refine wp_pure ?_; show wp _ _ _ _; nrm)
  opn
  refine wp_ite (fun _ => ?_) fun _ => ?_
  · exact wp_call ((hproj _ i _ Ii vi (by omega) T1 hie).imp (fun _ _ h => wp_pure h) fun _ _ _ x => wp_throw x)
  try (refine wp_pure ?_; show wp _ _ _ _; nrm)
  opn
  refine wp_ite (fun _ => ?_) fun _ => ?_
  · exact wp_call ((hnat _ i _ Ii vi (by omega) T1 hie).imp (fun _ _ h => wp_pure h) fun _ _ _ x => wp_throw x)
  try (refine wp_pure ?_; show wp _ _ _ _; nrm)
  opn
  refine wp_ite (fun _ => ?_) fun _ => ?_
  · exact wp_call ((hstr _ i _ Ii vi (by omega) T1 hie).imp (fun _ _ h => wp_pure h) fun _ _ _ x => wp_throw x)
  try (refine wp_pure ?_; show wp _ _ _ _; nrm)
  opn
  exact bad_call hA hP _

end ConPanqueque.Lift.Txt
#print axioms ConPanqueque.Lift.Txt.fe_ie_wp
