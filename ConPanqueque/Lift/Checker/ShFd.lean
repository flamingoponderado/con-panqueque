import ConPanqueque.Lift.Checker.ShNst

/-!
# calls by name in the group

Each is the function.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores

variable {σ : Type} {C : Ctx}

theorem Fd_byte_table_ok (h : CtxOK C Nm.prog Nm.exns) : Fd (σ := σ) C Nm.prog (nm [98, 121, 116, 101, 95, 116, 97, 98, 108, 101, 95, 111, 107]) [] = Nm.l_byte_table_ok C  := by unfold Fd; rw [Nm.F_byte_table_ok h]; rfl
theorem Fd_inst_mk (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 115, 116, 95, 109, 107]) [a0, a1] = Nm.l_inst_mk C a0 a1 := by unfold Fd; rw [Nm.F_inst_mk h]; rfl
theorem Fd_ll_mk (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 : W) : Fd (σ := σ) C Nm.prog (nm [108, 108, 95, 109, 107]) [a0, a1, a2] = Nm.l_ll_mk C a0 a1 a2 := by unfold Fd; rw [Nm.F_ll_mk h]; rfl
theorem Fd_lv_eq (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [108, 118, 95, 101, 113]) [a0, a1] = Nm.l_lv_eq C a0 a1 := by unfold Fd; rw [Nm.F_lv_eq h]; rfl
theorem Fd_lv_mk (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 : W) : Fd (σ := σ) C Nm.prog (nm [108, 118, 95, 109, 107]) [a0, a1, a2] = Nm.l_lv_mk C a0 a1 a2 := by unfold Fd; rw [Nm.F_lv_mk h]; rfl
theorem Fd_lvs_eq (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [108, 118, 115, 95, 101, 113]) [a0, a1] = Nm.l_lvs_eq C a0 a1 := by unfold Fd; rw [Nm.F_lvs_eq h]; rfl
theorem Fd_nat_bool_ok (h : CtxOK C Nm.prog Nm.exns) : Fd (σ := σ) C Nm.prog (nm [110, 97, 116, 95, 98, 111, 111, 108, 95, 111, 107]) [] = Nm.l_nat_bool_ok C  := by unfold Fd; rw [Nm.F_nat_bool_ok h]; rfl
theorem Fd_sc_abs (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 97, 98, 115]) [a0, a1] = Nm.l_sc_abs C a0 a1 := by unfold Fd; rw [Nm.F_sc_abs h]; rfl
theorem Fd_sc_args (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 97, 114, 103, 115]) [a0, a1] = Nm.l_sc_args C a0 a1 := by unfold Fd; rw [Nm.F_sc_args h]; rfl
theorem Fd_sc_big (h : CtxOK C Nm.prog Nm.exns) (a0 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 98, 105, 103]) [a0] = Nm.l_sc_big C a0 := by unfold Fd; rw [Nm.F_sc_big h]; rfl
theorem Fd_sc_blk (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 98, 108, 107]) [a0, a1] = Nm.l_sc_blk C a0 a1 := by unfold Fd; rw [Nm.F_sc_blk h]; rfl
theorem Fd_sc_ca (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 a3 a4 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 99, 97]) [a0, a1, a2, a3, a4] = Nm.l_sc_ca C a0 a1 a2 a3 a4 := by unfold Fd; rw [Nm.F_sc_ca h]; rfl
theorem Fd_sc_certs (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 a3 a4 a5 a6 a7 a8 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 99, 101, 114, 116, 115]) [a0, a1, a2, a3, a4, a5, a6, a7, a8] = Nm.l_sc_certs C a0 a1 a2 a3 a4 a5 a6 a7 a8 := by unfold Fd; rw [Nm.F_sc_certs h]; rfl
theorem Fd_sc_chk (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 99, 104, 107]) [a0, a1] = Nm.l_sc_chk C a0 a1 := by unfold Fd; rw [Nm.F_sc_chk h]; rfl
theorem Fd_sc_close (h : CtxOK C Nm.prog Nm.exns) (a0 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 99, 108, 111, 115, 101]) [a0] = Nm.l_sc_close C a0 := by unfold Fd; rw [Nm.F_sc_close h]; rfl
theorem Fd_sc_core (h : CtxOK C Nm.prog Nm.exns) (a0 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 99, 111, 114, 101]) [a0] = Nm.l_sc_core C a0 := by unfold Fd; rw [Nm.F_sc_core h]; rfl
theorem Fd_sc_core1 (h : CtxOK C Nm.prog Nm.exns) (a0 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 99, 111, 114, 101, 49]) [a0] = Nm.l_sc_core1 C a0 := by unfold Fd; rw [Nm.F_sc_core1 h]; rfl
theorem Fd_sc_cval (h : CtxOK C Nm.prog Nm.exns) (a0 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 99, 118, 97, 108]) [a0] = Nm.l_sc_cval C a0 := by unfold Fd; rw [Nm.F_sc_cval h]; rfl
theorem Fd_sc_dproj (h : CtxOK C Nm.prog Nm.exns) (a0 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 100, 112, 114, 111, 106]) [a0] = Nm.l_sc_dproj C a0 := by unfold Fd; rw [Nm.F_sc_dproj h]; rfl
theorem Fd_sc_dstep (h : CtxOK C Nm.prog Nm.exns) (a0 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 100, 115, 116, 101, 112]) [a0] = Nm.l_sc_dstep C a0 := by unfold Fd; rw [Nm.F_sc_dstep h]; rfl
theorem Fd_sc_eq (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 101, 113]) [a0, a1] = Nm.l_sc_eq C a0 a1 := by unfold Fd; rw [Nm.F_sc_eq h]; rfl
theorem Fd_sc_eq1 (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 101, 113, 49]) [a0, a1] = Nm.l_sc_eq1 C a0 a1 := by unfold Fd; rw [Nm.F_sc_eq1 h]; rfl
theorem Fd_sc_eqargs (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 101, 113, 97, 114, 103, 115]) [a0, a1] = Nm.l_sc_eqargs C a0 a1 := by unfold Fd; rw [Nm.F_sc_eqargs h]; rfl
theorem Fd_sc_eqb (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 101, 113, 98]) [a0, a1, a2] = Nm.l_sc_eqb C a0 a1 a2 := by unfold Fd; rw [Nm.F_sc_eqb h]; rfl
theorem Fd_sc_eta (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 101, 116, 97]) [a0, a1] = Nm.l_sc_eta C a0 a1 := by unfold Fd; rw [Nm.F_sc_eta h]; rfl
theorem Fd_sc_etaf (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 101, 116, 97, 102]) [a0, a1] = Nm.l_sc_etaf C a0 a1 := by unfold Fd; rw [Nm.F_sc_etaf h]; rfl
theorem Fd_sc_fld (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 102, 108, 100]) [a0, a1, a2] = Nm.l_sc_fld C a0 a1 a2 := by unfold Fd; rw [Nm.F_sc_fld h]; rfl
theorem Fd_sc_guard (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 103, 117, 97, 114, 100]) [a0, a1, a2] = Nm.l_sc_guard C a0 a1 a2 := by unfold Fd; rw [Nm.F_sc_guard h]; rfl
theorem Fd_sc_hd (h : CtxOK C Nm.prog Nm.exns) (a0 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 104, 100]) [a0] = Nm.l_sc_hd C a0 := by unfold Fd; rw [Nm.F_sc_hd h]; rfl
theorem Fd_sc_inf (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 105, 110, 102]) [a0, a1] = Nm.l_sc_inf C a0 a1 := by unfold Fd; rw [Nm.F_sc_inf h]; rfl
theorem Fd_sc_inf1 (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 105, 110, 102, 49]) [a0, a1] = Nm.l_sc_inf1 C a0 a1 := by unfold Fd; rw [Nm.F_sc_inf1 h]; rfl
theorem Fd_sc_instl (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 a3 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 105, 110, 115, 116, 108]) [a0, a1, a2, a3] = Nm.l_sc_instl C a0 a1 a2 a3 := by unfold Fd; rw [Nm.F_sc_instl h]; rfl
theorem Fd_sc_isctor (h : CtxOK C Nm.prog Nm.exns) (a0 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 105, 115, 99, 116, 111, 114]) [a0] = Nm.l_sc_isctor C a0 := by unfold Fd; rw [Nm.F_sc_isctor h]; rfl
theorem Fd_sc_isop (h : CtxOK C Nm.prog Nm.exns) (a0 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 105, 115, 111, 112]) [a0] = Nm.l_sc_isop C a0 := by unfold Fd; rw [Nm.F_sc_isop h]; rfl
theorem Fd_sc_isprop (h : CtxOK C Nm.prog Nm.exns) (a0 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 105, 115, 112, 114, 111, 112]) [a0] = Nm.l_sc_isprop C a0 := by unfold Fd; rw [Nm.F_sc_isprop h]; rfl
theorem Fd_sc_keep (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 a3 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 107, 101, 101, 112]) [a0, a1, a2, a3] = Nm.l_sc_keep C a0 a1 a2 a3 := by unfold Fd; rw [Nm.F_sc_keep h]; rfl
theorem Fd_sc_lets (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 108, 101, 116, 115]) [a0, a1] = Nm.l_sc_lets C a0 a1 := by unfold Fd; rw [Nm.F_sc_lets h]; rfl
theorem Fd_sc_limax (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 108, 105, 109, 97, 120]) [a0, a1] = Nm.l_sc_limax C a0 a1 := by unfold Fd; rw [Nm.F_sc_limax h]; rfl
theorem Fd_sc_major (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 109, 97, 106, 111, 114]) [a0, a1] = Nm.l_sc_major C a0 a1 := by unfold Fd; rw [Nm.F_sc_major h]; rfl
theorem Fd_sc_mk (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 a3 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 109, 107]) [a0, a1, a2, a3] = Nm.l_sc_mk C a0 a1 a2 a3 := by unfold Fd; rw [Nm.F_sc_mk h]; rfl
theorem Fd_sc_mka (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 109, 107, 97]) [a0, a1] = Nm.l_sc_mka C a0 a1 := by unfold Fd; rw [Nm.F_sc_mka h]; rfl
theorem Fd_sc_nargs (h : CtxOK C Nm.prog Nm.exns) (a0 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 110, 97, 114, 103, 115]) [a0] = Nm.l_sc_nargs C a0 := by unfold Fd; rw [Nm.F_sc_nargs h]; rfl
theorem Fd_sc_nat (h : CtxOK C Nm.prog Nm.exns) (a0 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 110, 97, 116]) [a0] = Nm.l_sc_nat C a0 := by unfold Fd; rw [Nm.F_sc_nat h]; rfl
theorem Fd_sc_nn (h : CtxOK C Nm.prog Nm.exns) (a0 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 110, 110]) [a0] = Nm.l_sc_nn C a0 := by unfold Fd; rw [Nm.F_sc_nn h]; rfl
theorem Fd_sc_nop (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 110, 111, 112]) [a0, a1, a2] = Nm.l_sc_nop C a0 a1 a2 := by unfold Fd; rw [Nm.F_sc_nop h]; rfl
theorem Fd_sc_np (h : CtxOK C Nm.prog Nm.exns) (a0 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 110, 112]) [a0] = Nm.l_sc_np C a0 := by unfold Fd; rw [Nm.F_sc_np h]; rfl
theorem Fd_sc_np1 (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 110, 112, 49]) [a0, a1] = Nm.l_sc_np1 C a0 a1 := by unfold Fd; rw [Nm.F_sc_np1 h]; rfl
theorem Fd_sc_nz (h : CtxOK C Nm.prog Nm.exns) (a0 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 110, 122]) [a0] = Nm.l_sc_nz C a0 := by unfold Fd; rw [Nm.F_sc_nz h]; rfl
theorem Fd_sc_num (h : CtxOK C Nm.prog Nm.exns) (a0 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 110, 117, 109]) [a0] = Nm.l_sc_num C a0 := by unfold Fd; rw [Nm.F_sc_num h]; rfl
theorem Fd_sc_open (h : CtxOK C Nm.prog Nm.exns) (a0 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 111, 112, 101, 110]) [a0] = Nm.l_sc_open C a0 := by unfold Fd; rw [Nm.F_sc_open h]; rfl
theorem Fd_sc_pred (h : CtxOK C Nm.prog Nm.exns) (a0 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 112, 114, 101, 100]) [a0] = Nm.l_sc_pred C a0 := by unfold Fd; rw [Nm.F_sc_pred h]; rfl
theorem Fd_sc_projf (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 112, 114, 111, 106, 102]) [a0, a1, a2] = Nm.l_sc_projf C a0 a1 a2 := by unfold Fd; rw [Nm.F_sc_projf h]; rfl
theorem Fd_sc_pty (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 112, 116, 121]) [a0, a1] = Nm.l_sc_pty C a0 a1 := by unfold Fd; rw [Nm.F_sc_pty h]; rfl
theorem Fd_sc_rb (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 a3 a4 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 114, 98]) [a0, a1, a2, a3, a4] = Nm.l_sc_rb C a0 a1 a2 a3 a4 := by unfold Fd; rw [Nm.F_sc_rb h]; rfl
theorem Fd_sc_re (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 114, 101]) [a0, a1] = Nm.l_sc_re C a0 a1 := by unfold Fd; rw [Nm.F_sc_re h]; rfl
theorem Fd_sc_run (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 114, 117, 110]) [a0, a1, a2] = Nm.l_sc_run C a0 a1 a2 := by unfold Fd; rw [Nm.F_sc_run h]; rfl
theorem Fd_sc_seta (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 115, 101, 116, 97]) [a0, a1] = Nm.l_sc_seta C a0 a1 := by unfold Fd; rw [Nm.F_sc_seta h]; rfl
theorem Fd_sc_sort (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 115, 111, 114, 116]) [a0, a1] = Nm.l_sc_sort C a0 a1 := by unfold Fd; rw [Nm.F_sc_sort h]; rfl
theorem Fd_sc_tick (h : CtxOK C Nm.prog Nm.exns) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 116, 105, 99, 107]) [] = Nm.l_sc_tick C  := by unfold Fd; rw [Nm.F_sc_tick h]; rfl
theorem Fd_sc_uc (h : CtxOK C Nm.prog Nm.exns) (a0 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 117, 99]) [a0] = Nm.l_sc_uc C a0 := by unfold Fd; rw [Nm.F_sc_uc h]; rfl
theorem Fd_sc_whnf (h : CtxOK C Nm.prog Nm.exns) (a0 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 119, 104, 110, 102]) [a0] = Nm.l_sc_whnf C a0 := by unfold Fd; rw [Nm.F_sc_whnf h]; rfl
theorem Fd_str_table_ok (h : CtxOK C Nm.prog Nm.exns) : Fd (σ := σ) C Nm.prog (nm [115, 116, 114, 95, 116, 97, 98, 108, 101, 95, 111, 107]) [] = Nm.l_str_table_ok C  := by unfold Fd; rw [Nm.F_str_table_ok h]; rfl
theorem Fd_tab_get (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [116, 97, 98, 95, 103, 101, 116]) [a0, a1] = Nm.l_tab_get C a0 a1 := by unfold Fd; rw [Nm.F_tab_get h]; rfl
theorem Fd_tab_put (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 : W) : Fd (σ := σ) C Nm.prog (nm [116, 97, 98, 95, 112, 117, 116]) [a0, a1, a2] = Nm.l_tab_put C a0 a1 a2 := by unfold Fd; rw [Nm.F_tab_put h]; rfl

/-- The names of the calls in a text of the group. -/
macro "fds" h:term : tactic => `(tactic| simp only [Fd_byte_table_ok $h, Fd_inst_mk $h, Fd_ll_mk $h, Fd_lv_eq $h, Fd_lv_mk $h, Fd_lvs_eq $h, Fd_nat_bool_ok $h, Fd_sc_abs $h, Fd_sc_args $h, Fd_sc_big $h, Fd_sc_blk $h, Fd_sc_ca $h, Fd_sc_certs $h, Fd_sc_chk $h, Fd_sc_close $h, Fd_sc_core $h, Fd_sc_core1 $h, Fd_sc_cval $h, Fd_sc_dproj $h, Fd_sc_dstep $h, Fd_sc_eq $h, Fd_sc_eq1 $h, Fd_sc_eqargs $h, Fd_sc_eqb $h, Fd_sc_eta $h, Fd_sc_etaf $h, Fd_sc_fld $h, Fd_sc_guard $h, Fd_sc_hd $h, Fd_sc_inf $h, Fd_sc_inf1 $h, Fd_sc_instl $h, Fd_sc_isctor $h, Fd_sc_isop $h, Fd_sc_isprop $h, Fd_sc_keep $h, Fd_sc_lets $h, Fd_sc_limax $h, Fd_sc_major $h, Fd_sc_mk $h, Fd_sc_mka $h, Fd_sc_nargs $h, Fd_sc_nat $h, Fd_sc_nn $h, Fd_sc_nop $h, Fd_sc_np $h, Fd_sc_np1 $h, Fd_sc_nz $h, Fd_sc_num $h, Fd_sc_open $h, Fd_sc_pred $h, Fd_sc_projf $h, Fd_sc_pty $h, Fd_sc_rb $h, Fd_sc_re $h, Fd_sc_run $h, Fd_sc_seta $h, Fd_sc_sort $h, Fd_sc_tick $h, Fd_sc_uc $h, Fd_sc_whnf $h, Fd_str_table_ok $h, Fd_tab_get $h, Fd_tab_put $h, Fd_sc_app $h, Fd_sc_dm $h, Fd_sc_dml $h, Fd_sc_en $h, Fd_sc_fo $h, Fd_sc_inst $h, Fd_sc_instlv $h, Fd_sc_ls $h, Fd_sc_lv1 $h, Fd_sc_lz $h, Fd_li $h, Fd_never $h])

end ConPanqueque.Lift.Sh
