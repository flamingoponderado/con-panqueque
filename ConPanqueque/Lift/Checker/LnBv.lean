import ConPanqueque.Lift.Checker.LnForm

/-!
# the line readers of the variables

GENERATED steps (the forms of the templates).
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front
open ConLeche.Json

variable {σ : Type}

theorem Fd_misc {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 a3 a4 a5 : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 109, 105, 115, 99]) [a0, a1, a2, a3, a4, a5] = Nm.l_fe_misc C a0 a1 a2 a3 a4 a5 := by
  unfold Fd; rw [Nm.F_fe_misc h]; rfl

theorem fe_bvar_wp {C : Ctx} (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) {X : MlS → W → St σ → Prop} (hP : ∀ s, X (nm [69, 114, 114]) 15 s) {p : W} {n : Nat} (hr : RdOk C p n) (hn : 512 ≤ n) {z : Nat} (hzn : z < n) {Q : W → St σ → Prop} {s : St σ} (hz : Bt s.mem p z = 0) (T0 : At (Bt s.mem p) [123, 34, 98, 118, 97, 114, 34, 58] 8)
    (hK : ∀ s' : St σ, s'.mem = s.mem → s'.ffi = s.ffi → ∀ (l : List UInt8) (i : Nat) (k : Nat), LnAt s.mem p l (.expr i (.bvar k)) → Fre C s.mem i → i < 1000000000 → k < 1000000000 → wp (Nm.l_fe_misc C (p + nw (l.length + 1)) (nw i) 1 (nw k) 0 0) Q X s') :
    wp (Nm.l_fe_bvar C p) Q X s := by
  have hB := Bt_lt s.mem p
  have hq0 : p + 8 = p + nw 8 := rfl
  dsimp only [Nm.l_fe_bvar, Nm.s_fe_bvar]
  lds hq0
  opn
  digs
  refine digT_wp (d := 8) hq0 (fun k hk => hr.dom _ (by omega)) (xor_win hB (hr.win (m := s.mem) (d := 8) hq0 0 8 rfl rfl (by omega))) (by opn; exact bad_call hA hP _) fun n1 k N1 => ?_
  show wp _ _ _ _
  nrm
  have b1 := N1.n9; have vk := N1.lt
  obtain ⟨Yk, Ik, T1⟩ := T0.num N1 (by omega)
  obtain ⟨d1, hd1⟩ : ∃ x, x = 8 + n1 := ⟨_, rfl⟩
  rw [← hd1] at T1 ⊢
  have hq1 : p + nw d1 = p + nw d1 := rfl
  lds hq1
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c2 => ?_
  have T2 : At (Bt s.mem p) _ (d1 + 6) := T1.lit (litk hB (hr.win (m := s.mem) (d := d1) hq1 0 8 rfl rfl (by omega)) 6 (by decide) (by decide) (Decidable.not_not.mp c2)) [44, 34, 105, 101, 34, 58] (by decide) (by omega)
  lds hq1
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq3 := adq hq1 6 6 rfl
  opn
  digs
  refine digT_wp (d := d1 + 6) hq3 (fun k hk => hr.dom _ (by omega)) (xor_win hB (join hB (hr.win (m := s.mem) (d := d1) hq1 0 8 rfl rfl (by omega)) (hr.win (m := s.mem) (d := d1) hq1 8 16 rfl rfl (by omega)) (k := 6) (by decide) (i := 48) (j := 16) rfl rfl)) (by opn; exact bad_call hA hP _) fun n4 i N4 => ?_
  show wp _ _ _ _
  nrm
  have b4 := N4.n9; have vi := N4.lt
  obtain ⟨Yi, Ii, T4⟩ := T2.num N4 (by omega)
  obtain ⟨d4, hd4⟩ : ∃ x, x = d1 + 6 + n4 := ⟨_, rfl⟩
  rw [← hd4] at T4 ⊢
  have hq4 : p + nw d4 = p + nw d4 := rfl
  refine wp_ev (hr.b hq4 (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c5 => ?_)
  have t5 := lit1 (c := 125) 125 rfl (Decidable.not_not.mp c5)
  have T5 : At (Bt s.mem p) _ (d4 + 1) := T4.bytes t5 (by decide) (by omega) rfl
  refine wp_ev (hr.b (adq hq4 1 1 rfl) (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c6 => ?_)
  have t6 := lit1 (c := 10) 10 rfl (Decidable.not_not.mp c6)
  have hq7 := adq hq4 2 2 rfl
  obtain ⟨u0, hu0⟩ := tab_ex hA s.mem 108447924224 (by decide) vi
  refine wp_ev hu0 (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c8 => ?_)
  have hie : Fre C s.mem i := hu0.trans (congrArg some (Decidable.not_not.mp c8))
  have ln : LnAt s.mem p _ _ := T5.line t6 (by omega) (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using rec_bvar Ik Ii)
  have h := hK s.dec rfl rfl _ i k ln hie vi vk
  rw [T5.len] at h
  rw [Fd_misc hctx, hq7]
  exact wp_call (h.imp (fun _ _ h => wp_pure h) fun _ _ _ x => wp_throw x)

end ConPanqueque.Lift.Txt
#print axioms ConPanqueque.Lift.Txt.fe_bvar_wp
