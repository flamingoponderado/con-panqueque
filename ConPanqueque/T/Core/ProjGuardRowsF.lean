import ConPanqueque.T.Core.OpenPisRaw
import ConPanqueque.T.Core.ConstTy
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# `projGuardRows`

The constructor's type at the use's levels (`constTyAt`, a callee), its parameters opened raw
(`openPisRawGo`), then the fast case (`projGuardFast`: one row, its domain substituted) or the substituted
residual stepped (`projGuardRowsGo`). The entry is read from the projection table block; `numParams + idx`
at `2 ^ 56` or more is a resource-limit decline.
-/

namespace ConPanqueque.T.WC

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big
open ConPanqueque.V.Enc

def gwT := ofString "gwn_t"
def gwI := ofString "gwn_i"
def gwUs := ofString "gwn_us"
def gwC := ofString "gwn_c"
def gwNp := ofString "gwn_np"
def gwP := ofString "gwn_p"
def gwQp := ofString "gwn_qp"
def gwN := ofString "gwn_n"
def gwL := ofString "gwn_l"
def gwTy := ofString "gwn_ty"
def gwCt := ofString "gwn_ct"
def gwE0 := ofString "gwn_e0"
def gwO := ofString "gwn_o"
def gwA := ofString "gwn_a"
def gwR := ofString "gwn_r"
def gwF := ofString "gwn_f"
def gwDm := ofString "gwn_dm"
def gwLa := ofString "gwn_la"
def gwD := ofString "gwn_d"
def gwE1 := ofString "gwn_e1"
def gwX := ofString "gwn_x"
def gwB1 := ofString "gwn_b1"
def gwB2 := ofString "gwn_b2"
def gwR2 := ofString "gwn_r2"
def gwE2 := ofString "gwn_e2"
def gwQ := ofString "gwn_q"
def fGw := ofString "projGuardRows"

@[simp] theorem gw_gwT_ne_gwI : gwT ≠ gwI := by decide
@[simp] theorem gw_gwT_ne_gwUs : gwT ≠ gwUs := by decide
@[simp] theorem gw_gwT_ne_gwC : gwT ≠ gwC := by decide
@[simp] theorem gw_gwT_ne_gwNp : gwT ≠ gwNp := by decide
@[simp] theorem gw_gwT_ne_gwP : gwT ≠ gwP := by decide
@[simp] theorem gw_gwT_ne_gwQp : gwT ≠ gwQp := by decide
@[simp] theorem gw_gwT_ne_gwN : gwT ≠ gwN := by decide
@[simp] theorem gw_gwT_ne_gwL : gwT ≠ gwL := by decide
@[simp] theorem gw_gwT_ne_gwTy : gwT ≠ gwTy := by decide
@[simp] theorem gw_gwT_ne_gwCt : gwT ≠ gwCt := by decide
@[simp] theorem gw_gwT_ne_gwE0 : gwT ≠ gwE0 := by decide
@[simp] theorem gw_gwT_ne_gwO : gwT ≠ gwO := by decide
@[simp] theorem gw_gwT_ne_gwA : gwT ≠ gwA := by decide
@[simp] theorem gw_gwT_ne_gwR : gwT ≠ gwR := by decide
@[simp] theorem gw_gwT_ne_gwF : gwT ≠ gwF := by decide
@[simp] theorem gw_gwT_ne_gwDm : gwT ≠ gwDm := by decide
@[simp] theorem gw_gwT_ne_gwLa : gwT ≠ gwLa := by decide
@[simp] theorem gw_gwT_ne_gwD : gwT ≠ gwD := by decide
@[simp] theorem gw_gwT_ne_gwE1 : gwT ≠ gwE1 := by decide
@[simp] theorem gw_gwT_ne_gwX : gwT ≠ gwX := by decide
@[simp] theorem gw_gwT_ne_gwB1 : gwT ≠ gwB1 := by decide
@[simp] theorem gw_gwT_ne_gwB2 : gwT ≠ gwB2 := by decide
@[simp] theorem gw_gwT_ne_gwR2 : gwT ≠ gwR2 := by decide
@[simp] theorem gw_gwT_ne_gwE2 : gwT ≠ gwE2 := by decide
@[simp] theorem gw_gwT_ne_gwQ : gwT ≠ gwQ := by decide
@[simp] theorem gw_gwT_ne_lFl : gwT ≠ lFl := by decide
@[simp] theorem gw_lFl_ne_gwT : lFl ≠ gwT := by decide
@[simp] theorem gw_gwT_ne_lDh : gwT ≠ lDh := by decide
@[simp] theorem gw_lDh_ne_gwT : lDh ≠ gwT := by decide
@[simp] theorem gw_gwT_ne_lDt : gwT ≠ lDt := by decide
@[simp] theorem gw_lDt_ne_gwT : lDt ≠ gwT := by decide
@[simp] theorem gw_gwT_ne_lDg : gwT ≠ lDg := by decide
@[simp] theorem gw_lDg_ne_gwT : lDg ≠ gwT := by decide
@[simp] theorem gw_gwT_ne_lDi : gwT ≠ lDi := by decide
@[simp] theorem gw_lDi_ne_gwT : lDi ≠ gwT := by decide
@[simp] theorem gw_gwT_ne_lRp : gwT ≠ lRp := by decide
@[simp] theorem gw_lRp_ne_gwT : lRp ≠ gwT := by decide
@[simp] theorem gw_gwT_ne_lRn : gwT ≠ lRn := by decide
@[simp] theorem gw_lRn_ne_gwT : lRn ≠ gwT := by decide
@[simp] theorem gw_gwT_ne_lDir : gwT ≠ lDir := by decide
@[simp] theorem gw_lDir_ne_gwT : lDir ≠ gwT := by decide
@[simp] theorem gw_gwT_ne_lFle : gwT ≠ lFle := by decide
@[simp] theorem gw_lFle_ne_gwT : lFle ≠ gwT := by decide
@[simp] theorem gw_gwT_ne_lKb : gwT ≠ lKb := by decide
@[simp] theorem gw_lKb_ne_gwT : lKb ≠ gwT := by decide
@[simp] theorem gw_gwI_ne_gwT : gwI ≠ gwT := by decide
@[simp] theorem gw_gwI_ne_gwUs : gwI ≠ gwUs := by decide
@[simp] theorem gw_gwI_ne_gwC : gwI ≠ gwC := by decide
@[simp] theorem gw_gwI_ne_gwNp : gwI ≠ gwNp := by decide
@[simp] theorem gw_gwI_ne_gwP : gwI ≠ gwP := by decide
@[simp] theorem gw_gwI_ne_gwQp : gwI ≠ gwQp := by decide
@[simp] theorem gw_gwI_ne_gwN : gwI ≠ gwN := by decide
@[simp] theorem gw_gwI_ne_gwL : gwI ≠ gwL := by decide
@[simp] theorem gw_gwI_ne_gwTy : gwI ≠ gwTy := by decide
@[simp] theorem gw_gwI_ne_gwCt : gwI ≠ gwCt := by decide
@[simp] theorem gw_gwI_ne_gwE0 : gwI ≠ gwE0 := by decide
@[simp] theorem gw_gwI_ne_gwO : gwI ≠ gwO := by decide
@[simp] theorem gw_gwI_ne_gwA : gwI ≠ gwA := by decide
@[simp] theorem gw_gwI_ne_gwR : gwI ≠ gwR := by decide
@[simp] theorem gw_gwI_ne_gwF : gwI ≠ gwF := by decide
@[simp] theorem gw_gwI_ne_gwDm : gwI ≠ gwDm := by decide
@[simp] theorem gw_gwI_ne_gwLa : gwI ≠ gwLa := by decide
@[simp] theorem gw_gwI_ne_gwD : gwI ≠ gwD := by decide
@[simp] theorem gw_gwI_ne_gwE1 : gwI ≠ gwE1 := by decide
@[simp] theorem gw_gwI_ne_gwX : gwI ≠ gwX := by decide
@[simp] theorem gw_gwI_ne_gwB1 : gwI ≠ gwB1 := by decide
@[simp] theorem gw_gwI_ne_gwB2 : gwI ≠ gwB2 := by decide
@[simp] theorem gw_gwI_ne_gwR2 : gwI ≠ gwR2 := by decide
@[simp] theorem gw_gwI_ne_gwE2 : gwI ≠ gwE2 := by decide
@[simp] theorem gw_gwI_ne_gwQ : gwI ≠ gwQ := by decide
@[simp] theorem gw_gwI_ne_lFl : gwI ≠ lFl := by decide
@[simp] theorem gw_lFl_ne_gwI : lFl ≠ gwI := by decide
@[simp] theorem gw_gwI_ne_lDh : gwI ≠ lDh := by decide
@[simp] theorem gw_lDh_ne_gwI : lDh ≠ gwI := by decide
@[simp] theorem gw_gwI_ne_lDt : gwI ≠ lDt := by decide
@[simp] theorem gw_lDt_ne_gwI : lDt ≠ gwI := by decide
@[simp] theorem gw_gwI_ne_lDg : gwI ≠ lDg := by decide
@[simp] theorem gw_lDg_ne_gwI : lDg ≠ gwI := by decide
@[simp] theorem gw_gwI_ne_lDi : gwI ≠ lDi := by decide
@[simp] theorem gw_lDi_ne_gwI : lDi ≠ gwI := by decide
@[simp] theorem gw_gwI_ne_lRp : gwI ≠ lRp := by decide
@[simp] theorem gw_lRp_ne_gwI : lRp ≠ gwI := by decide
@[simp] theorem gw_gwI_ne_lRn : gwI ≠ lRn := by decide
@[simp] theorem gw_lRn_ne_gwI : lRn ≠ gwI := by decide
@[simp] theorem gw_gwI_ne_lDir : gwI ≠ lDir := by decide
@[simp] theorem gw_lDir_ne_gwI : lDir ≠ gwI := by decide
@[simp] theorem gw_gwI_ne_lFle : gwI ≠ lFle := by decide
@[simp] theorem gw_lFle_ne_gwI : lFle ≠ gwI := by decide
@[simp] theorem gw_gwI_ne_lKb : gwI ≠ lKb := by decide
@[simp] theorem gw_lKb_ne_gwI : lKb ≠ gwI := by decide
@[simp] theorem gw_gwUs_ne_gwT : gwUs ≠ gwT := by decide
@[simp] theorem gw_gwUs_ne_gwI : gwUs ≠ gwI := by decide
@[simp] theorem gw_gwUs_ne_gwC : gwUs ≠ gwC := by decide
@[simp] theorem gw_gwUs_ne_gwNp : gwUs ≠ gwNp := by decide
@[simp] theorem gw_gwUs_ne_gwP : gwUs ≠ gwP := by decide
@[simp] theorem gw_gwUs_ne_gwQp : gwUs ≠ gwQp := by decide
@[simp] theorem gw_gwUs_ne_gwN : gwUs ≠ gwN := by decide
@[simp] theorem gw_gwUs_ne_gwL : gwUs ≠ gwL := by decide
@[simp] theorem gw_gwUs_ne_gwTy : gwUs ≠ gwTy := by decide
@[simp] theorem gw_gwUs_ne_gwCt : gwUs ≠ gwCt := by decide
@[simp] theorem gw_gwUs_ne_gwE0 : gwUs ≠ gwE0 := by decide
@[simp] theorem gw_gwUs_ne_gwO : gwUs ≠ gwO := by decide
@[simp] theorem gw_gwUs_ne_gwA : gwUs ≠ gwA := by decide
@[simp] theorem gw_gwUs_ne_gwR : gwUs ≠ gwR := by decide
@[simp] theorem gw_gwUs_ne_gwF : gwUs ≠ gwF := by decide
@[simp] theorem gw_gwUs_ne_gwDm : gwUs ≠ gwDm := by decide
@[simp] theorem gw_gwUs_ne_gwLa : gwUs ≠ gwLa := by decide
@[simp] theorem gw_gwUs_ne_gwD : gwUs ≠ gwD := by decide
@[simp] theorem gw_gwUs_ne_gwE1 : gwUs ≠ gwE1 := by decide
@[simp] theorem gw_gwUs_ne_gwX : gwUs ≠ gwX := by decide
@[simp] theorem gw_gwUs_ne_gwB1 : gwUs ≠ gwB1 := by decide
@[simp] theorem gw_gwUs_ne_gwB2 : gwUs ≠ gwB2 := by decide
@[simp] theorem gw_gwUs_ne_gwR2 : gwUs ≠ gwR2 := by decide
@[simp] theorem gw_gwUs_ne_gwE2 : gwUs ≠ gwE2 := by decide
@[simp] theorem gw_gwUs_ne_gwQ : gwUs ≠ gwQ := by decide
@[simp] theorem gw_gwUs_ne_lFl : gwUs ≠ lFl := by decide
@[simp] theorem gw_lFl_ne_gwUs : lFl ≠ gwUs := by decide
@[simp] theorem gw_gwUs_ne_lDh : gwUs ≠ lDh := by decide
@[simp] theorem gw_lDh_ne_gwUs : lDh ≠ gwUs := by decide
@[simp] theorem gw_gwUs_ne_lDt : gwUs ≠ lDt := by decide
@[simp] theorem gw_lDt_ne_gwUs : lDt ≠ gwUs := by decide
@[simp] theorem gw_gwUs_ne_lDg : gwUs ≠ lDg := by decide
@[simp] theorem gw_lDg_ne_gwUs : lDg ≠ gwUs := by decide
@[simp] theorem gw_gwUs_ne_lDi : gwUs ≠ lDi := by decide
@[simp] theorem gw_lDi_ne_gwUs : lDi ≠ gwUs := by decide
@[simp] theorem gw_gwUs_ne_lRp : gwUs ≠ lRp := by decide
@[simp] theorem gw_lRp_ne_gwUs : lRp ≠ gwUs := by decide
@[simp] theorem gw_gwUs_ne_lRn : gwUs ≠ lRn := by decide
@[simp] theorem gw_lRn_ne_gwUs : lRn ≠ gwUs := by decide
@[simp] theorem gw_gwUs_ne_lDir : gwUs ≠ lDir := by decide
@[simp] theorem gw_lDir_ne_gwUs : lDir ≠ gwUs := by decide
@[simp] theorem gw_gwUs_ne_lFle : gwUs ≠ lFle := by decide
@[simp] theorem gw_lFle_ne_gwUs : lFle ≠ gwUs := by decide
@[simp] theorem gw_gwUs_ne_lKb : gwUs ≠ lKb := by decide
@[simp] theorem gw_lKb_ne_gwUs : lKb ≠ gwUs := by decide
@[simp] theorem gw_gwC_ne_gwT : gwC ≠ gwT := by decide
@[simp] theorem gw_gwC_ne_gwI : gwC ≠ gwI := by decide
@[simp] theorem gw_gwC_ne_gwUs : gwC ≠ gwUs := by decide
@[simp] theorem gw_gwC_ne_gwNp : gwC ≠ gwNp := by decide
@[simp] theorem gw_gwC_ne_gwP : gwC ≠ gwP := by decide
@[simp] theorem gw_gwC_ne_gwQp : gwC ≠ gwQp := by decide
@[simp] theorem gw_gwC_ne_gwN : gwC ≠ gwN := by decide
@[simp] theorem gw_gwC_ne_gwL : gwC ≠ gwL := by decide
@[simp] theorem gw_gwC_ne_gwTy : gwC ≠ gwTy := by decide
@[simp] theorem gw_gwC_ne_gwCt : gwC ≠ gwCt := by decide
@[simp] theorem gw_gwC_ne_gwE0 : gwC ≠ gwE0 := by decide
@[simp] theorem gw_gwC_ne_gwO : gwC ≠ gwO := by decide
@[simp] theorem gw_gwC_ne_gwA : gwC ≠ gwA := by decide
@[simp] theorem gw_gwC_ne_gwR : gwC ≠ gwR := by decide
@[simp] theorem gw_gwC_ne_gwF : gwC ≠ gwF := by decide
@[simp] theorem gw_gwC_ne_gwDm : gwC ≠ gwDm := by decide
@[simp] theorem gw_gwC_ne_gwLa : gwC ≠ gwLa := by decide
@[simp] theorem gw_gwC_ne_gwD : gwC ≠ gwD := by decide
@[simp] theorem gw_gwC_ne_gwE1 : gwC ≠ gwE1 := by decide
@[simp] theorem gw_gwC_ne_gwX : gwC ≠ gwX := by decide
@[simp] theorem gw_gwC_ne_gwB1 : gwC ≠ gwB1 := by decide
@[simp] theorem gw_gwC_ne_gwB2 : gwC ≠ gwB2 := by decide
@[simp] theorem gw_gwC_ne_gwR2 : gwC ≠ gwR2 := by decide
@[simp] theorem gw_gwC_ne_gwE2 : gwC ≠ gwE2 := by decide
@[simp] theorem gw_gwC_ne_gwQ : gwC ≠ gwQ := by decide
@[simp] theorem gw_gwC_ne_lFl : gwC ≠ lFl := by decide
@[simp] theorem gw_lFl_ne_gwC : lFl ≠ gwC := by decide
@[simp] theorem gw_gwC_ne_lDh : gwC ≠ lDh := by decide
@[simp] theorem gw_lDh_ne_gwC : lDh ≠ gwC := by decide
@[simp] theorem gw_gwC_ne_lDt : gwC ≠ lDt := by decide
@[simp] theorem gw_lDt_ne_gwC : lDt ≠ gwC := by decide
@[simp] theorem gw_gwC_ne_lDg : gwC ≠ lDg := by decide
@[simp] theorem gw_lDg_ne_gwC : lDg ≠ gwC := by decide
@[simp] theorem gw_gwC_ne_lDi : gwC ≠ lDi := by decide
@[simp] theorem gw_lDi_ne_gwC : lDi ≠ gwC := by decide
@[simp] theorem gw_gwC_ne_lRp : gwC ≠ lRp := by decide
@[simp] theorem gw_lRp_ne_gwC : lRp ≠ gwC := by decide
@[simp] theorem gw_gwC_ne_lRn : gwC ≠ lRn := by decide
@[simp] theorem gw_lRn_ne_gwC : lRn ≠ gwC := by decide
@[simp] theorem gw_gwC_ne_lDir : gwC ≠ lDir := by decide
@[simp] theorem gw_lDir_ne_gwC : lDir ≠ gwC := by decide
@[simp] theorem gw_gwC_ne_lFle : gwC ≠ lFle := by decide
@[simp] theorem gw_lFle_ne_gwC : lFle ≠ gwC := by decide
@[simp] theorem gw_gwC_ne_lKb : gwC ≠ lKb := by decide
@[simp] theorem gw_lKb_ne_gwC : lKb ≠ gwC := by decide
@[simp] theorem gw_gwNp_ne_gwT : gwNp ≠ gwT := by decide
@[simp] theorem gw_gwNp_ne_gwI : gwNp ≠ gwI := by decide
@[simp] theorem gw_gwNp_ne_gwUs : gwNp ≠ gwUs := by decide
@[simp] theorem gw_gwNp_ne_gwC : gwNp ≠ gwC := by decide
@[simp] theorem gw_gwNp_ne_gwP : gwNp ≠ gwP := by decide
@[simp] theorem gw_gwNp_ne_gwQp : gwNp ≠ gwQp := by decide
@[simp] theorem gw_gwNp_ne_gwN : gwNp ≠ gwN := by decide
@[simp] theorem gw_gwNp_ne_gwL : gwNp ≠ gwL := by decide
@[simp] theorem gw_gwNp_ne_gwTy : gwNp ≠ gwTy := by decide
@[simp] theorem gw_gwNp_ne_gwCt : gwNp ≠ gwCt := by decide
@[simp] theorem gw_gwNp_ne_gwE0 : gwNp ≠ gwE0 := by decide
@[simp] theorem gw_gwNp_ne_gwO : gwNp ≠ gwO := by decide
@[simp] theorem gw_gwNp_ne_gwA : gwNp ≠ gwA := by decide
@[simp] theorem gw_gwNp_ne_gwR : gwNp ≠ gwR := by decide
@[simp] theorem gw_gwNp_ne_gwF : gwNp ≠ gwF := by decide
@[simp] theorem gw_gwNp_ne_gwDm : gwNp ≠ gwDm := by decide
@[simp] theorem gw_gwNp_ne_gwLa : gwNp ≠ gwLa := by decide
@[simp] theorem gw_gwNp_ne_gwD : gwNp ≠ gwD := by decide
@[simp] theorem gw_gwNp_ne_gwE1 : gwNp ≠ gwE1 := by decide
@[simp] theorem gw_gwNp_ne_gwX : gwNp ≠ gwX := by decide
@[simp] theorem gw_gwNp_ne_gwB1 : gwNp ≠ gwB1 := by decide
@[simp] theorem gw_gwNp_ne_gwB2 : gwNp ≠ gwB2 := by decide
@[simp] theorem gw_gwNp_ne_gwR2 : gwNp ≠ gwR2 := by decide
@[simp] theorem gw_gwNp_ne_gwE2 : gwNp ≠ gwE2 := by decide
@[simp] theorem gw_gwNp_ne_gwQ : gwNp ≠ gwQ := by decide
@[simp] theorem gw_gwNp_ne_lFl : gwNp ≠ lFl := by decide
@[simp] theorem gw_lFl_ne_gwNp : lFl ≠ gwNp := by decide
@[simp] theorem gw_gwNp_ne_lDh : gwNp ≠ lDh := by decide
@[simp] theorem gw_lDh_ne_gwNp : lDh ≠ gwNp := by decide
@[simp] theorem gw_gwNp_ne_lDt : gwNp ≠ lDt := by decide
@[simp] theorem gw_lDt_ne_gwNp : lDt ≠ gwNp := by decide
@[simp] theorem gw_gwNp_ne_lDg : gwNp ≠ lDg := by decide
@[simp] theorem gw_lDg_ne_gwNp : lDg ≠ gwNp := by decide
@[simp] theorem gw_gwNp_ne_lDi : gwNp ≠ lDi := by decide
@[simp] theorem gw_lDi_ne_gwNp : lDi ≠ gwNp := by decide
@[simp] theorem gw_gwNp_ne_lRp : gwNp ≠ lRp := by decide
@[simp] theorem gw_lRp_ne_gwNp : lRp ≠ gwNp := by decide
@[simp] theorem gw_gwNp_ne_lRn : gwNp ≠ lRn := by decide
@[simp] theorem gw_lRn_ne_gwNp : lRn ≠ gwNp := by decide
@[simp] theorem gw_gwNp_ne_lDir : gwNp ≠ lDir := by decide
@[simp] theorem gw_lDir_ne_gwNp : lDir ≠ gwNp := by decide
@[simp] theorem gw_gwNp_ne_lFle : gwNp ≠ lFle := by decide
@[simp] theorem gw_lFle_ne_gwNp : lFle ≠ gwNp := by decide
@[simp] theorem gw_gwNp_ne_lKb : gwNp ≠ lKb := by decide
@[simp] theorem gw_lKb_ne_gwNp : lKb ≠ gwNp := by decide
@[simp] theorem gw_gwP_ne_gwT : gwP ≠ gwT := by decide
@[simp] theorem gw_gwP_ne_gwI : gwP ≠ gwI := by decide
@[simp] theorem gw_gwP_ne_gwUs : gwP ≠ gwUs := by decide
@[simp] theorem gw_gwP_ne_gwC : gwP ≠ gwC := by decide
@[simp] theorem gw_gwP_ne_gwNp : gwP ≠ gwNp := by decide
@[simp] theorem gw_gwP_ne_gwQp : gwP ≠ gwQp := by decide
@[simp] theorem gw_gwP_ne_gwN : gwP ≠ gwN := by decide
@[simp] theorem gw_gwP_ne_gwL : gwP ≠ gwL := by decide
@[simp] theorem gw_gwP_ne_gwTy : gwP ≠ gwTy := by decide
@[simp] theorem gw_gwP_ne_gwCt : gwP ≠ gwCt := by decide
@[simp] theorem gw_gwP_ne_gwE0 : gwP ≠ gwE0 := by decide
@[simp] theorem gw_gwP_ne_gwO : gwP ≠ gwO := by decide
@[simp] theorem gw_gwP_ne_gwA : gwP ≠ gwA := by decide
@[simp] theorem gw_gwP_ne_gwR : gwP ≠ gwR := by decide
@[simp] theorem gw_gwP_ne_gwF : gwP ≠ gwF := by decide
@[simp] theorem gw_gwP_ne_gwDm : gwP ≠ gwDm := by decide
@[simp] theorem gw_gwP_ne_gwLa : gwP ≠ gwLa := by decide
@[simp] theorem gw_gwP_ne_gwD : gwP ≠ gwD := by decide
@[simp] theorem gw_gwP_ne_gwE1 : gwP ≠ gwE1 := by decide
@[simp] theorem gw_gwP_ne_gwX : gwP ≠ gwX := by decide
@[simp] theorem gw_gwP_ne_gwB1 : gwP ≠ gwB1 := by decide
@[simp] theorem gw_gwP_ne_gwB2 : gwP ≠ gwB2 := by decide
@[simp] theorem gw_gwP_ne_gwR2 : gwP ≠ gwR2 := by decide
@[simp] theorem gw_gwP_ne_gwE2 : gwP ≠ gwE2 := by decide
@[simp] theorem gw_gwP_ne_gwQ : gwP ≠ gwQ := by decide
@[simp] theorem gw_gwP_ne_lFl : gwP ≠ lFl := by decide
@[simp] theorem gw_lFl_ne_gwP : lFl ≠ gwP := by decide
@[simp] theorem gw_gwP_ne_lDh : gwP ≠ lDh := by decide
@[simp] theorem gw_lDh_ne_gwP : lDh ≠ gwP := by decide
@[simp] theorem gw_gwP_ne_lDt : gwP ≠ lDt := by decide
@[simp] theorem gw_lDt_ne_gwP : lDt ≠ gwP := by decide
@[simp] theorem gw_gwP_ne_lDg : gwP ≠ lDg := by decide
@[simp] theorem gw_lDg_ne_gwP : lDg ≠ gwP := by decide
@[simp] theorem gw_gwP_ne_lDi : gwP ≠ lDi := by decide
@[simp] theorem gw_lDi_ne_gwP : lDi ≠ gwP := by decide
@[simp] theorem gw_gwP_ne_lRp : gwP ≠ lRp := by decide
@[simp] theorem gw_lRp_ne_gwP : lRp ≠ gwP := by decide
@[simp] theorem gw_gwP_ne_lRn : gwP ≠ lRn := by decide
@[simp] theorem gw_lRn_ne_gwP : lRn ≠ gwP := by decide
@[simp] theorem gw_gwP_ne_lDir : gwP ≠ lDir := by decide
@[simp] theorem gw_lDir_ne_gwP : lDir ≠ gwP := by decide
@[simp] theorem gw_gwP_ne_lFle : gwP ≠ lFle := by decide
@[simp] theorem gw_lFle_ne_gwP : lFle ≠ gwP := by decide
@[simp] theorem gw_gwP_ne_lKb : gwP ≠ lKb := by decide
@[simp] theorem gw_lKb_ne_gwP : lKb ≠ gwP := by decide
@[simp] theorem gw_gwQp_ne_gwT : gwQp ≠ gwT := by decide
@[simp] theorem gw_gwQp_ne_gwI : gwQp ≠ gwI := by decide
@[simp] theorem gw_gwQp_ne_gwUs : gwQp ≠ gwUs := by decide
@[simp] theorem gw_gwQp_ne_gwC : gwQp ≠ gwC := by decide
@[simp] theorem gw_gwQp_ne_gwNp : gwQp ≠ gwNp := by decide
@[simp] theorem gw_gwQp_ne_gwP : gwQp ≠ gwP := by decide
@[simp] theorem gw_gwQp_ne_gwN : gwQp ≠ gwN := by decide
@[simp] theorem gw_gwQp_ne_gwL : gwQp ≠ gwL := by decide
@[simp] theorem gw_gwQp_ne_gwTy : gwQp ≠ gwTy := by decide
@[simp] theorem gw_gwQp_ne_gwCt : gwQp ≠ gwCt := by decide
@[simp] theorem gw_gwQp_ne_gwE0 : gwQp ≠ gwE0 := by decide
@[simp] theorem gw_gwQp_ne_gwO : gwQp ≠ gwO := by decide
@[simp] theorem gw_gwQp_ne_gwA : gwQp ≠ gwA := by decide
@[simp] theorem gw_gwQp_ne_gwR : gwQp ≠ gwR := by decide
@[simp] theorem gw_gwQp_ne_gwF : gwQp ≠ gwF := by decide
@[simp] theorem gw_gwQp_ne_gwDm : gwQp ≠ gwDm := by decide
@[simp] theorem gw_gwQp_ne_gwLa : gwQp ≠ gwLa := by decide
@[simp] theorem gw_gwQp_ne_gwD : gwQp ≠ gwD := by decide
@[simp] theorem gw_gwQp_ne_gwE1 : gwQp ≠ gwE1 := by decide
@[simp] theorem gw_gwQp_ne_gwX : gwQp ≠ gwX := by decide
@[simp] theorem gw_gwQp_ne_gwB1 : gwQp ≠ gwB1 := by decide
@[simp] theorem gw_gwQp_ne_gwB2 : gwQp ≠ gwB2 := by decide
@[simp] theorem gw_gwQp_ne_gwR2 : gwQp ≠ gwR2 := by decide
@[simp] theorem gw_gwQp_ne_gwE2 : gwQp ≠ gwE2 := by decide
@[simp] theorem gw_gwQp_ne_gwQ : gwQp ≠ gwQ := by decide
@[simp] theorem gw_gwQp_ne_lFl : gwQp ≠ lFl := by decide
@[simp] theorem gw_lFl_ne_gwQp : lFl ≠ gwQp := by decide
@[simp] theorem gw_gwQp_ne_lDh : gwQp ≠ lDh := by decide
@[simp] theorem gw_lDh_ne_gwQp : lDh ≠ gwQp := by decide
@[simp] theorem gw_gwQp_ne_lDt : gwQp ≠ lDt := by decide
@[simp] theorem gw_lDt_ne_gwQp : lDt ≠ gwQp := by decide
@[simp] theorem gw_gwQp_ne_lDg : gwQp ≠ lDg := by decide
@[simp] theorem gw_lDg_ne_gwQp : lDg ≠ gwQp := by decide
@[simp] theorem gw_gwQp_ne_lDi : gwQp ≠ lDi := by decide
@[simp] theorem gw_lDi_ne_gwQp : lDi ≠ gwQp := by decide
@[simp] theorem gw_gwQp_ne_lRp : gwQp ≠ lRp := by decide
@[simp] theorem gw_lRp_ne_gwQp : lRp ≠ gwQp := by decide
@[simp] theorem gw_gwQp_ne_lRn : gwQp ≠ lRn := by decide
@[simp] theorem gw_lRn_ne_gwQp : lRn ≠ gwQp := by decide
@[simp] theorem gw_gwQp_ne_lDir : gwQp ≠ lDir := by decide
@[simp] theorem gw_lDir_ne_gwQp : lDir ≠ gwQp := by decide
@[simp] theorem gw_gwQp_ne_lFle : gwQp ≠ lFle := by decide
@[simp] theorem gw_lFle_ne_gwQp : lFle ≠ gwQp := by decide
@[simp] theorem gw_gwQp_ne_lKb : gwQp ≠ lKb := by decide
@[simp] theorem gw_lKb_ne_gwQp : lKb ≠ gwQp := by decide
@[simp] theorem gw_gwN_ne_gwT : gwN ≠ gwT := by decide
@[simp] theorem gw_gwN_ne_gwI : gwN ≠ gwI := by decide
@[simp] theorem gw_gwN_ne_gwUs : gwN ≠ gwUs := by decide
@[simp] theorem gw_gwN_ne_gwC : gwN ≠ gwC := by decide
@[simp] theorem gw_gwN_ne_gwNp : gwN ≠ gwNp := by decide
@[simp] theorem gw_gwN_ne_gwP : gwN ≠ gwP := by decide
@[simp] theorem gw_gwN_ne_gwQp : gwN ≠ gwQp := by decide
@[simp] theorem gw_gwN_ne_gwL : gwN ≠ gwL := by decide
@[simp] theorem gw_gwN_ne_gwTy : gwN ≠ gwTy := by decide
@[simp] theorem gw_gwN_ne_gwCt : gwN ≠ gwCt := by decide
@[simp] theorem gw_gwN_ne_gwE0 : gwN ≠ gwE0 := by decide
@[simp] theorem gw_gwN_ne_gwO : gwN ≠ gwO := by decide
@[simp] theorem gw_gwN_ne_gwA : gwN ≠ gwA := by decide
@[simp] theorem gw_gwN_ne_gwR : gwN ≠ gwR := by decide
@[simp] theorem gw_gwN_ne_gwF : gwN ≠ gwF := by decide
@[simp] theorem gw_gwN_ne_gwDm : gwN ≠ gwDm := by decide
@[simp] theorem gw_gwN_ne_gwLa : gwN ≠ gwLa := by decide
@[simp] theorem gw_gwN_ne_gwD : gwN ≠ gwD := by decide
@[simp] theorem gw_gwN_ne_gwE1 : gwN ≠ gwE1 := by decide
@[simp] theorem gw_gwN_ne_gwX : gwN ≠ gwX := by decide
@[simp] theorem gw_gwN_ne_gwB1 : gwN ≠ gwB1 := by decide
@[simp] theorem gw_gwN_ne_gwB2 : gwN ≠ gwB2 := by decide
@[simp] theorem gw_gwN_ne_gwR2 : gwN ≠ gwR2 := by decide
@[simp] theorem gw_gwN_ne_gwE2 : gwN ≠ gwE2 := by decide
@[simp] theorem gw_gwN_ne_gwQ : gwN ≠ gwQ := by decide
@[simp] theorem gw_gwN_ne_lFl : gwN ≠ lFl := by decide
@[simp] theorem gw_lFl_ne_gwN : lFl ≠ gwN := by decide
@[simp] theorem gw_gwN_ne_lDh : gwN ≠ lDh := by decide
@[simp] theorem gw_lDh_ne_gwN : lDh ≠ gwN := by decide
@[simp] theorem gw_gwN_ne_lDt : gwN ≠ lDt := by decide
@[simp] theorem gw_lDt_ne_gwN : lDt ≠ gwN := by decide
@[simp] theorem gw_gwN_ne_lDg : gwN ≠ lDg := by decide
@[simp] theorem gw_lDg_ne_gwN : lDg ≠ gwN := by decide
@[simp] theorem gw_gwN_ne_lDi : gwN ≠ lDi := by decide
@[simp] theorem gw_lDi_ne_gwN : lDi ≠ gwN := by decide
@[simp] theorem gw_gwN_ne_lRp : gwN ≠ lRp := by decide
@[simp] theorem gw_lRp_ne_gwN : lRp ≠ gwN := by decide
@[simp] theorem gw_gwN_ne_lRn : gwN ≠ lRn := by decide
@[simp] theorem gw_lRn_ne_gwN : lRn ≠ gwN := by decide
@[simp] theorem gw_gwN_ne_lDir : gwN ≠ lDir := by decide
@[simp] theorem gw_lDir_ne_gwN : lDir ≠ gwN := by decide
@[simp] theorem gw_gwN_ne_lFle : gwN ≠ lFle := by decide
@[simp] theorem gw_lFle_ne_gwN : lFle ≠ gwN := by decide
@[simp] theorem gw_gwN_ne_lKb : gwN ≠ lKb := by decide
@[simp] theorem gw_lKb_ne_gwN : lKb ≠ gwN := by decide
@[simp] theorem gw_gwL_ne_gwT : gwL ≠ gwT := by decide
@[simp] theorem gw_gwL_ne_gwI : gwL ≠ gwI := by decide
@[simp] theorem gw_gwL_ne_gwUs : gwL ≠ gwUs := by decide
@[simp] theorem gw_gwL_ne_gwC : gwL ≠ gwC := by decide
@[simp] theorem gw_gwL_ne_gwNp : gwL ≠ gwNp := by decide
@[simp] theorem gw_gwL_ne_gwP : gwL ≠ gwP := by decide
@[simp] theorem gw_gwL_ne_gwQp : gwL ≠ gwQp := by decide
@[simp] theorem gw_gwL_ne_gwN : gwL ≠ gwN := by decide
@[simp] theorem gw_gwL_ne_gwTy : gwL ≠ gwTy := by decide
@[simp] theorem gw_gwL_ne_gwCt : gwL ≠ gwCt := by decide
@[simp] theorem gw_gwL_ne_gwE0 : gwL ≠ gwE0 := by decide
@[simp] theorem gw_gwL_ne_gwO : gwL ≠ gwO := by decide
@[simp] theorem gw_gwL_ne_gwA : gwL ≠ gwA := by decide
@[simp] theorem gw_gwL_ne_gwR : gwL ≠ gwR := by decide
@[simp] theorem gw_gwL_ne_gwF : gwL ≠ gwF := by decide
@[simp] theorem gw_gwL_ne_gwDm : gwL ≠ gwDm := by decide
@[simp] theorem gw_gwL_ne_gwLa : gwL ≠ gwLa := by decide
@[simp] theorem gw_gwL_ne_gwD : gwL ≠ gwD := by decide
@[simp] theorem gw_gwL_ne_gwE1 : gwL ≠ gwE1 := by decide
@[simp] theorem gw_gwL_ne_gwX : gwL ≠ gwX := by decide
@[simp] theorem gw_gwL_ne_gwB1 : gwL ≠ gwB1 := by decide
@[simp] theorem gw_gwL_ne_gwB2 : gwL ≠ gwB2 := by decide
@[simp] theorem gw_gwL_ne_gwR2 : gwL ≠ gwR2 := by decide
@[simp] theorem gw_gwL_ne_gwE2 : gwL ≠ gwE2 := by decide
@[simp] theorem gw_gwL_ne_gwQ : gwL ≠ gwQ := by decide
@[simp] theorem gw_gwL_ne_lFl : gwL ≠ lFl := by decide
@[simp] theorem gw_lFl_ne_gwL : lFl ≠ gwL := by decide
@[simp] theorem gw_gwL_ne_lDh : gwL ≠ lDh := by decide
@[simp] theorem gw_lDh_ne_gwL : lDh ≠ gwL := by decide
@[simp] theorem gw_gwL_ne_lDt : gwL ≠ lDt := by decide
@[simp] theorem gw_lDt_ne_gwL : lDt ≠ gwL := by decide
@[simp] theorem gw_gwL_ne_lDg : gwL ≠ lDg := by decide
@[simp] theorem gw_lDg_ne_gwL : lDg ≠ gwL := by decide
@[simp] theorem gw_gwL_ne_lDi : gwL ≠ lDi := by decide
@[simp] theorem gw_lDi_ne_gwL : lDi ≠ gwL := by decide
@[simp] theorem gw_gwL_ne_lRp : gwL ≠ lRp := by decide
@[simp] theorem gw_lRp_ne_gwL : lRp ≠ gwL := by decide
@[simp] theorem gw_gwL_ne_lRn : gwL ≠ lRn := by decide
@[simp] theorem gw_lRn_ne_gwL : lRn ≠ gwL := by decide
@[simp] theorem gw_gwL_ne_lDir : gwL ≠ lDir := by decide
@[simp] theorem gw_lDir_ne_gwL : lDir ≠ gwL := by decide
@[simp] theorem gw_gwL_ne_lFle : gwL ≠ lFle := by decide
@[simp] theorem gw_lFle_ne_gwL : lFle ≠ gwL := by decide
@[simp] theorem gw_gwL_ne_lKb : gwL ≠ lKb := by decide
@[simp] theorem gw_lKb_ne_gwL : lKb ≠ gwL := by decide
@[simp] theorem gw_gwTy_ne_gwT : gwTy ≠ gwT := by decide
@[simp] theorem gw_gwTy_ne_gwI : gwTy ≠ gwI := by decide
@[simp] theorem gw_gwTy_ne_gwUs : gwTy ≠ gwUs := by decide
@[simp] theorem gw_gwTy_ne_gwC : gwTy ≠ gwC := by decide
@[simp] theorem gw_gwTy_ne_gwNp : gwTy ≠ gwNp := by decide
@[simp] theorem gw_gwTy_ne_gwP : gwTy ≠ gwP := by decide
@[simp] theorem gw_gwTy_ne_gwQp : gwTy ≠ gwQp := by decide
@[simp] theorem gw_gwTy_ne_gwN : gwTy ≠ gwN := by decide
@[simp] theorem gw_gwTy_ne_gwL : gwTy ≠ gwL := by decide
@[simp] theorem gw_gwTy_ne_gwCt : gwTy ≠ gwCt := by decide
@[simp] theorem gw_gwTy_ne_gwE0 : gwTy ≠ gwE0 := by decide
@[simp] theorem gw_gwTy_ne_gwO : gwTy ≠ gwO := by decide
@[simp] theorem gw_gwTy_ne_gwA : gwTy ≠ gwA := by decide
@[simp] theorem gw_gwTy_ne_gwR : gwTy ≠ gwR := by decide
@[simp] theorem gw_gwTy_ne_gwF : gwTy ≠ gwF := by decide
@[simp] theorem gw_gwTy_ne_gwDm : gwTy ≠ gwDm := by decide
@[simp] theorem gw_gwTy_ne_gwLa : gwTy ≠ gwLa := by decide
@[simp] theorem gw_gwTy_ne_gwD : gwTy ≠ gwD := by decide
@[simp] theorem gw_gwTy_ne_gwE1 : gwTy ≠ gwE1 := by decide
@[simp] theorem gw_gwTy_ne_gwX : gwTy ≠ gwX := by decide
@[simp] theorem gw_gwTy_ne_gwB1 : gwTy ≠ gwB1 := by decide
@[simp] theorem gw_gwTy_ne_gwB2 : gwTy ≠ gwB2 := by decide
@[simp] theorem gw_gwTy_ne_gwR2 : gwTy ≠ gwR2 := by decide
@[simp] theorem gw_gwTy_ne_gwE2 : gwTy ≠ gwE2 := by decide
@[simp] theorem gw_gwTy_ne_gwQ : gwTy ≠ gwQ := by decide
@[simp] theorem gw_gwTy_ne_lFl : gwTy ≠ lFl := by decide
@[simp] theorem gw_lFl_ne_gwTy : lFl ≠ gwTy := by decide
@[simp] theorem gw_gwTy_ne_lDh : gwTy ≠ lDh := by decide
@[simp] theorem gw_lDh_ne_gwTy : lDh ≠ gwTy := by decide
@[simp] theorem gw_gwTy_ne_lDt : gwTy ≠ lDt := by decide
@[simp] theorem gw_lDt_ne_gwTy : lDt ≠ gwTy := by decide
@[simp] theorem gw_gwTy_ne_lDg : gwTy ≠ lDg := by decide
@[simp] theorem gw_lDg_ne_gwTy : lDg ≠ gwTy := by decide
@[simp] theorem gw_gwTy_ne_lDi : gwTy ≠ lDi := by decide
@[simp] theorem gw_lDi_ne_gwTy : lDi ≠ gwTy := by decide
@[simp] theorem gw_gwTy_ne_lRp : gwTy ≠ lRp := by decide
@[simp] theorem gw_lRp_ne_gwTy : lRp ≠ gwTy := by decide
@[simp] theorem gw_gwTy_ne_lRn : gwTy ≠ lRn := by decide
@[simp] theorem gw_lRn_ne_gwTy : lRn ≠ gwTy := by decide
@[simp] theorem gw_gwTy_ne_lDir : gwTy ≠ lDir := by decide
@[simp] theorem gw_lDir_ne_gwTy : lDir ≠ gwTy := by decide
@[simp] theorem gw_gwTy_ne_lFle : gwTy ≠ lFle := by decide
@[simp] theorem gw_lFle_ne_gwTy : lFle ≠ gwTy := by decide
@[simp] theorem gw_gwTy_ne_lKb : gwTy ≠ lKb := by decide
@[simp] theorem gw_lKb_ne_gwTy : lKb ≠ gwTy := by decide
@[simp] theorem gw_gwCt_ne_gwT : gwCt ≠ gwT := by decide
@[simp] theorem gw_gwCt_ne_gwI : gwCt ≠ gwI := by decide
@[simp] theorem gw_gwCt_ne_gwUs : gwCt ≠ gwUs := by decide
@[simp] theorem gw_gwCt_ne_gwC : gwCt ≠ gwC := by decide
@[simp] theorem gw_gwCt_ne_gwNp : gwCt ≠ gwNp := by decide
@[simp] theorem gw_gwCt_ne_gwP : gwCt ≠ gwP := by decide
@[simp] theorem gw_gwCt_ne_gwQp : gwCt ≠ gwQp := by decide
@[simp] theorem gw_gwCt_ne_gwN : gwCt ≠ gwN := by decide
@[simp] theorem gw_gwCt_ne_gwL : gwCt ≠ gwL := by decide
@[simp] theorem gw_gwCt_ne_gwTy : gwCt ≠ gwTy := by decide
@[simp] theorem gw_gwCt_ne_gwE0 : gwCt ≠ gwE0 := by decide
@[simp] theorem gw_gwCt_ne_gwO : gwCt ≠ gwO := by decide
@[simp] theorem gw_gwCt_ne_gwA : gwCt ≠ gwA := by decide
@[simp] theorem gw_gwCt_ne_gwR : gwCt ≠ gwR := by decide
@[simp] theorem gw_gwCt_ne_gwF : gwCt ≠ gwF := by decide
@[simp] theorem gw_gwCt_ne_gwDm : gwCt ≠ gwDm := by decide
@[simp] theorem gw_gwCt_ne_gwLa : gwCt ≠ gwLa := by decide
@[simp] theorem gw_gwCt_ne_gwD : gwCt ≠ gwD := by decide
@[simp] theorem gw_gwCt_ne_gwE1 : gwCt ≠ gwE1 := by decide
@[simp] theorem gw_gwCt_ne_gwX : gwCt ≠ gwX := by decide
@[simp] theorem gw_gwCt_ne_gwB1 : gwCt ≠ gwB1 := by decide
@[simp] theorem gw_gwCt_ne_gwB2 : gwCt ≠ gwB2 := by decide
@[simp] theorem gw_gwCt_ne_gwR2 : gwCt ≠ gwR2 := by decide
@[simp] theorem gw_gwCt_ne_gwE2 : gwCt ≠ gwE2 := by decide
@[simp] theorem gw_gwCt_ne_gwQ : gwCt ≠ gwQ := by decide
@[simp] theorem gw_gwCt_ne_lFl : gwCt ≠ lFl := by decide
@[simp] theorem gw_lFl_ne_gwCt : lFl ≠ gwCt := by decide
@[simp] theorem gw_gwCt_ne_lDh : gwCt ≠ lDh := by decide
@[simp] theorem gw_lDh_ne_gwCt : lDh ≠ gwCt := by decide
@[simp] theorem gw_gwCt_ne_lDt : gwCt ≠ lDt := by decide
@[simp] theorem gw_lDt_ne_gwCt : lDt ≠ gwCt := by decide
@[simp] theorem gw_gwCt_ne_lDg : gwCt ≠ lDg := by decide
@[simp] theorem gw_lDg_ne_gwCt : lDg ≠ gwCt := by decide
@[simp] theorem gw_gwCt_ne_lDi : gwCt ≠ lDi := by decide
@[simp] theorem gw_lDi_ne_gwCt : lDi ≠ gwCt := by decide
@[simp] theorem gw_gwCt_ne_lRp : gwCt ≠ lRp := by decide
@[simp] theorem gw_lRp_ne_gwCt : lRp ≠ gwCt := by decide
@[simp] theorem gw_gwCt_ne_lRn : gwCt ≠ lRn := by decide
@[simp] theorem gw_lRn_ne_gwCt : lRn ≠ gwCt := by decide
@[simp] theorem gw_gwCt_ne_lDir : gwCt ≠ lDir := by decide
@[simp] theorem gw_lDir_ne_gwCt : lDir ≠ gwCt := by decide
@[simp] theorem gw_gwCt_ne_lFle : gwCt ≠ lFle := by decide
@[simp] theorem gw_lFle_ne_gwCt : lFle ≠ gwCt := by decide
@[simp] theorem gw_gwCt_ne_lKb : gwCt ≠ lKb := by decide
@[simp] theorem gw_lKb_ne_gwCt : lKb ≠ gwCt := by decide
@[simp] theorem gw_gwE0_ne_gwT : gwE0 ≠ gwT := by decide
@[simp] theorem gw_gwE0_ne_gwI : gwE0 ≠ gwI := by decide
@[simp] theorem gw_gwE0_ne_gwUs : gwE0 ≠ gwUs := by decide
@[simp] theorem gw_gwE0_ne_gwC : gwE0 ≠ gwC := by decide
@[simp] theorem gw_gwE0_ne_gwNp : gwE0 ≠ gwNp := by decide
@[simp] theorem gw_gwE0_ne_gwP : gwE0 ≠ gwP := by decide
@[simp] theorem gw_gwE0_ne_gwQp : gwE0 ≠ gwQp := by decide
@[simp] theorem gw_gwE0_ne_gwN : gwE0 ≠ gwN := by decide
@[simp] theorem gw_gwE0_ne_gwL : gwE0 ≠ gwL := by decide
@[simp] theorem gw_gwE0_ne_gwTy : gwE0 ≠ gwTy := by decide
@[simp] theorem gw_gwE0_ne_gwCt : gwE0 ≠ gwCt := by decide
@[simp] theorem gw_gwE0_ne_gwO : gwE0 ≠ gwO := by decide
@[simp] theorem gw_gwE0_ne_gwA : gwE0 ≠ gwA := by decide
@[simp] theorem gw_gwE0_ne_gwR : gwE0 ≠ gwR := by decide
@[simp] theorem gw_gwE0_ne_gwF : gwE0 ≠ gwF := by decide
@[simp] theorem gw_gwE0_ne_gwDm : gwE0 ≠ gwDm := by decide
@[simp] theorem gw_gwE0_ne_gwLa : gwE0 ≠ gwLa := by decide
@[simp] theorem gw_gwE0_ne_gwD : gwE0 ≠ gwD := by decide
@[simp] theorem gw_gwE0_ne_gwE1 : gwE0 ≠ gwE1 := by decide
@[simp] theorem gw_gwE0_ne_gwX : gwE0 ≠ gwX := by decide
@[simp] theorem gw_gwE0_ne_gwB1 : gwE0 ≠ gwB1 := by decide
@[simp] theorem gw_gwE0_ne_gwB2 : gwE0 ≠ gwB2 := by decide
@[simp] theorem gw_gwE0_ne_gwR2 : gwE0 ≠ gwR2 := by decide
@[simp] theorem gw_gwE0_ne_gwE2 : gwE0 ≠ gwE2 := by decide
@[simp] theorem gw_gwE0_ne_gwQ : gwE0 ≠ gwQ := by decide
@[simp] theorem gw_gwE0_ne_lFl : gwE0 ≠ lFl := by decide
@[simp] theorem gw_lFl_ne_gwE0 : lFl ≠ gwE0 := by decide
@[simp] theorem gw_gwE0_ne_lDh : gwE0 ≠ lDh := by decide
@[simp] theorem gw_lDh_ne_gwE0 : lDh ≠ gwE0 := by decide
@[simp] theorem gw_gwE0_ne_lDt : gwE0 ≠ lDt := by decide
@[simp] theorem gw_lDt_ne_gwE0 : lDt ≠ gwE0 := by decide
@[simp] theorem gw_gwE0_ne_lDg : gwE0 ≠ lDg := by decide
@[simp] theorem gw_lDg_ne_gwE0 : lDg ≠ gwE0 := by decide
@[simp] theorem gw_gwE0_ne_lDi : gwE0 ≠ lDi := by decide
@[simp] theorem gw_lDi_ne_gwE0 : lDi ≠ gwE0 := by decide
@[simp] theorem gw_gwE0_ne_lRp : gwE0 ≠ lRp := by decide
@[simp] theorem gw_lRp_ne_gwE0 : lRp ≠ gwE0 := by decide
@[simp] theorem gw_gwE0_ne_lRn : gwE0 ≠ lRn := by decide
@[simp] theorem gw_lRn_ne_gwE0 : lRn ≠ gwE0 := by decide
@[simp] theorem gw_gwE0_ne_lDir : gwE0 ≠ lDir := by decide
@[simp] theorem gw_lDir_ne_gwE0 : lDir ≠ gwE0 := by decide
@[simp] theorem gw_gwE0_ne_lFle : gwE0 ≠ lFle := by decide
@[simp] theorem gw_lFle_ne_gwE0 : lFle ≠ gwE0 := by decide
@[simp] theorem gw_gwE0_ne_lKb : gwE0 ≠ lKb := by decide
@[simp] theorem gw_lKb_ne_gwE0 : lKb ≠ gwE0 := by decide
@[simp] theorem gw_gwO_ne_gwT : gwO ≠ gwT := by decide
@[simp] theorem gw_gwO_ne_gwI : gwO ≠ gwI := by decide
@[simp] theorem gw_gwO_ne_gwUs : gwO ≠ gwUs := by decide
@[simp] theorem gw_gwO_ne_gwC : gwO ≠ gwC := by decide
@[simp] theorem gw_gwO_ne_gwNp : gwO ≠ gwNp := by decide
@[simp] theorem gw_gwO_ne_gwP : gwO ≠ gwP := by decide
@[simp] theorem gw_gwO_ne_gwQp : gwO ≠ gwQp := by decide
@[simp] theorem gw_gwO_ne_gwN : gwO ≠ gwN := by decide
@[simp] theorem gw_gwO_ne_gwL : gwO ≠ gwL := by decide
@[simp] theorem gw_gwO_ne_gwTy : gwO ≠ gwTy := by decide
@[simp] theorem gw_gwO_ne_gwCt : gwO ≠ gwCt := by decide
@[simp] theorem gw_gwO_ne_gwE0 : gwO ≠ gwE0 := by decide
@[simp] theorem gw_gwO_ne_gwA : gwO ≠ gwA := by decide
@[simp] theorem gw_gwO_ne_gwR : gwO ≠ gwR := by decide
@[simp] theorem gw_gwO_ne_gwF : gwO ≠ gwF := by decide
@[simp] theorem gw_gwO_ne_gwDm : gwO ≠ gwDm := by decide
@[simp] theorem gw_gwO_ne_gwLa : gwO ≠ gwLa := by decide
@[simp] theorem gw_gwO_ne_gwD : gwO ≠ gwD := by decide
@[simp] theorem gw_gwO_ne_gwE1 : gwO ≠ gwE1 := by decide
@[simp] theorem gw_gwO_ne_gwX : gwO ≠ gwX := by decide
@[simp] theorem gw_gwO_ne_gwB1 : gwO ≠ gwB1 := by decide
@[simp] theorem gw_gwO_ne_gwB2 : gwO ≠ gwB2 := by decide
@[simp] theorem gw_gwO_ne_gwR2 : gwO ≠ gwR2 := by decide
@[simp] theorem gw_gwO_ne_gwE2 : gwO ≠ gwE2 := by decide
@[simp] theorem gw_gwO_ne_gwQ : gwO ≠ gwQ := by decide
@[simp] theorem gw_gwO_ne_lFl : gwO ≠ lFl := by decide
@[simp] theorem gw_lFl_ne_gwO : lFl ≠ gwO := by decide
@[simp] theorem gw_gwO_ne_lDh : gwO ≠ lDh := by decide
@[simp] theorem gw_lDh_ne_gwO : lDh ≠ gwO := by decide
@[simp] theorem gw_gwO_ne_lDt : gwO ≠ lDt := by decide
@[simp] theorem gw_lDt_ne_gwO : lDt ≠ gwO := by decide
@[simp] theorem gw_gwO_ne_lDg : gwO ≠ lDg := by decide
@[simp] theorem gw_lDg_ne_gwO : lDg ≠ gwO := by decide
@[simp] theorem gw_gwO_ne_lDi : gwO ≠ lDi := by decide
@[simp] theorem gw_lDi_ne_gwO : lDi ≠ gwO := by decide
@[simp] theorem gw_gwO_ne_lRp : gwO ≠ lRp := by decide
@[simp] theorem gw_lRp_ne_gwO : lRp ≠ gwO := by decide
@[simp] theorem gw_gwO_ne_lRn : gwO ≠ lRn := by decide
@[simp] theorem gw_lRn_ne_gwO : lRn ≠ gwO := by decide
@[simp] theorem gw_gwO_ne_lDir : gwO ≠ lDir := by decide
@[simp] theorem gw_lDir_ne_gwO : lDir ≠ gwO := by decide
@[simp] theorem gw_gwO_ne_lFle : gwO ≠ lFle := by decide
@[simp] theorem gw_lFle_ne_gwO : lFle ≠ gwO := by decide
@[simp] theorem gw_gwO_ne_lKb : gwO ≠ lKb := by decide
@[simp] theorem gw_lKb_ne_gwO : lKb ≠ gwO := by decide
@[simp] theorem gw_gwA_ne_gwT : gwA ≠ gwT := by decide
@[simp] theorem gw_gwA_ne_gwI : gwA ≠ gwI := by decide
@[simp] theorem gw_gwA_ne_gwUs : gwA ≠ gwUs := by decide
@[simp] theorem gw_gwA_ne_gwC : gwA ≠ gwC := by decide
@[simp] theorem gw_gwA_ne_gwNp : gwA ≠ gwNp := by decide
@[simp] theorem gw_gwA_ne_gwP : gwA ≠ gwP := by decide
@[simp] theorem gw_gwA_ne_gwQp : gwA ≠ gwQp := by decide
@[simp] theorem gw_gwA_ne_gwN : gwA ≠ gwN := by decide
@[simp] theorem gw_gwA_ne_gwL : gwA ≠ gwL := by decide
@[simp] theorem gw_gwA_ne_gwTy : gwA ≠ gwTy := by decide
@[simp] theorem gw_gwA_ne_gwCt : gwA ≠ gwCt := by decide
@[simp] theorem gw_gwA_ne_gwE0 : gwA ≠ gwE0 := by decide
@[simp] theorem gw_gwA_ne_gwO : gwA ≠ gwO := by decide
@[simp] theorem gw_gwA_ne_gwR : gwA ≠ gwR := by decide
@[simp] theorem gw_gwA_ne_gwF : gwA ≠ gwF := by decide
@[simp] theorem gw_gwA_ne_gwDm : gwA ≠ gwDm := by decide
@[simp] theorem gw_gwA_ne_gwLa : gwA ≠ gwLa := by decide
@[simp] theorem gw_gwA_ne_gwD : gwA ≠ gwD := by decide
@[simp] theorem gw_gwA_ne_gwE1 : gwA ≠ gwE1 := by decide
@[simp] theorem gw_gwA_ne_gwX : gwA ≠ gwX := by decide
@[simp] theorem gw_gwA_ne_gwB1 : gwA ≠ gwB1 := by decide
@[simp] theorem gw_gwA_ne_gwB2 : gwA ≠ gwB2 := by decide
@[simp] theorem gw_gwA_ne_gwR2 : gwA ≠ gwR2 := by decide
@[simp] theorem gw_gwA_ne_gwE2 : gwA ≠ gwE2 := by decide
@[simp] theorem gw_gwA_ne_gwQ : gwA ≠ gwQ := by decide
@[simp] theorem gw_gwA_ne_lFl : gwA ≠ lFl := by decide
@[simp] theorem gw_lFl_ne_gwA : lFl ≠ gwA := by decide
@[simp] theorem gw_gwA_ne_lDh : gwA ≠ lDh := by decide
@[simp] theorem gw_lDh_ne_gwA : lDh ≠ gwA := by decide
@[simp] theorem gw_gwA_ne_lDt : gwA ≠ lDt := by decide
@[simp] theorem gw_lDt_ne_gwA : lDt ≠ gwA := by decide
@[simp] theorem gw_gwA_ne_lDg : gwA ≠ lDg := by decide
@[simp] theorem gw_lDg_ne_gwA : lDg ≠ gwA := by decide
@[simp] theorem gw_gwA_ne_lDi : gwA ≠ lDi := by decide
@[simp] theorem gw_lDi_ne_gwA : lDi ≠ gwA := by decide
@[simp] theorem gw_gwA_ne_lRp : gwA ≠ lRp := by decide
@[simp] theorem gw_lRp_ne_gwA : lRp ≠ gwA := by decide
@[simp] theorem gw_gwA_ne_lRn : gwA ≠ lRn := by decide
@[simp] theorem gw_lRn_ne_gwA : lRn ≠ gwA := by decide
@[simp] theorem gw_gwA_ne_lDir : gwA ≠ lDir := by decide
@[simp] theorem gw_lDir_ne_gwA : lDir ≠ gwA := by decide
@[simp] theorem gw_gwA_ne_lFle : gwA ≠ lFle := by decide
@[simp] theorem gw_lFle_ne_gwA : lFle ≠ gwA := by decide
@[simp] theorem gw_gwA_ne_lKb : gwA ≠ lKb := by decide
@[simp] theorem gw_lKb_ne_gwA : lKb ≠ gwA := by decide
@[simp] theorem gw_gwR_ne_gwT : gwR ≠ gwT := by decide
@[simp] theorem gw_gwR_ne_gwI : gwR ≠ gwI := by decide
@[simp] theorem gw_gwR_ne_gwUs : gwR ≠ gwUs := by decide
@[simp] theorem gw_gwR_ne_gwC : gwR ≠ gwC := by decide
@[simp] theorem gw_gwR_ne_gwNp : gwR ≠ gwNp := by decide
@[simp] theorem gw_gwR_ne_gwP : gwR ≠ gwP := by decide
@[simp] theorem gw_gwR_ne_gwQp : gwR ≠ gwQp := by decide
@[simp] theorem gw_gwR_ne_gwN : gwR ≠ gwN := by decide
@[simp] theorem gw_gwR_ne_gwL : gwR ≠ gwL := by decide
@[simp] theorem gw_gwR_ne_gwTy : gwR ≠ gwTy := by decide
@[simp] theorem gw_gwR_ne_gwCt : gwR ≠ gwCt := by decide
@[simp] theorem gw_gwR_ne_gwE0 : gwR ≠ gwE0 := by decide
@[simp] theorem gw_gwR_ne_gwO : gwR ≠ gwO := by decide
@[simp] theorem gw_gwR_ne_gwA : gwR ≠ gwA := by decide
@[simp] theorem gw_gwR_ne_gwF : gwR ≠ gwF := by decide
@[simp] theorem gw_gwR_ne_gwDm : gwR ≠ gwDm := by decide
@[simp] theorem gw_gwR_ne_gwLa : gwR ≠ gwLa := by decide
@[simp] theorem gw_gwR_ne_gwD : gwR ≠ gwD := by decide
@[simp] theorem gw_gwR_ne_gwE1 : gwR ≠ gwE1 := by decide
@[simp] theorem gw_gwR_ne_gwX : gwR ≠ gwX := by decide
@[simp] theorem gw_gwR_ne_gwB1 : gwR ≠ gwB1 := by decide
@[simp] theorem gw_gwR_ne_gwB2 : gwR ≠ gwB2 := by decide
@[simp] theorem gw_gwR_ne_gwR2 : gwR ≠ gwR2 := by decide
@[simp] theorem gw_gwR_ne_gwE2 : gwR ≠ gwE2 := by decide
@[simp] theorem gw_gwR_ne_gwQ : gwR ≠ gwQ := by decide
@[simp] theorem gw_gwR_ne_lFl : gwR ≠ lFl := by decide
@[simp] theorem gw_lFl_ne_gwR : lFl ≠ gwR := by decide
@[simp] theorem gw_gwR_ne_lDh : gwR ≠ lDh := by decide
@[simp] theorem gw_lDh_ne_gwR : lDh ≠ gwR := by decide
@[simp] theorem gw_gwR_ne_lDt : gwR ≠ lDt := by decide
@[simp] theorem gw_lDt_ne_gwR : lDt ≠ gwR := by decide
@[simp] theorem gw_gwR_ne_lDg : gwR ≠ lDg := by decide
@[simp] theorem gw_lDg_ne_gwR : lDg ≠ gwR := by decide
@[simp] theorem gw_gwR_ne_lDi : gwR ≠ lDi := by decide
@[simp] theorem gw_lDi_ne_gwR : lDi ≠ gwR := by decide
@[simp] theorem gw_gwR_ne_lRp : gwR ≠ lRp := by decide
@[simp] theorem gw_lRp_ne_gwR : lRp ≠ gwR := by decide
@[simp] theorem gw_gwR_ne_lRn : gwR ≠ lRn := by decide
@[simp] theorem gw_lRn_ne_gwR : lRn ≠ gwR := by decide
@[simp] theorem gw_gwR_ne_lDir : gwR ≠ lDir := by decide
@[simp] theorem gw_lDir_ne_gwR : lDir ≠ gwR := by decide
@[simp] theorem gw_gwR_ne_lFle : gwR ≠ lFle := by decide
@[simp] theorem gw_lFle_ne_gwR : lFle ≠ gwR := by decide
@[simp] theorem gw_gwR_ne_lKb : gwR ≠ lKb := by decide
@[simp] theorem gw_lKb_ne_gwR : lKb ≠ gwR := by decide
@[simp] theorem gw_gwF_ne_gwT : gwF ≠ gwT := by decide
@[simp] theorem gw_gwF_ne_gwI : gwF ≠ gwI := by decide
@[simp] theorem gw_gwF_ne_gwUs : gwF ≠ gwUs := by decide
@[simp] theorem gw_gwF_ne_gwC : gwF ≠ gwC := by decide
@[simp] theorem gw_gwF_ne_gwNp : gwF ≠ gwNp := by decide
@[simp] theorem gw_gwF_ne_gwP : gwF ≠ gwP := by decide
@[simp] theorem gw_gwF_ne_gwQp : gwF ≠ gwQp := by decide
@[simp] theorem gw_gwF_ne_gwN : gwF ≠ gwN := by decide
@[simp] theorem gw_gwF_ne_gwL : gwF ≠ gwL := by decide
@[simp] theorem gw_gwF_ne_gwTy : gwF ≠ gwTy := by decide
@[simp] theorem gw_gwF_ne_gwCt : gwF ≠ gwCt := by decide
@[simp] theorem gw_gwF_ne_gwE0 : gwF ≠ gwE0 := by decide
@[simp] theorem gw_gwF_ne_gwO : gwF ≠ gwO := by decide
@[simp] theorem gw_gwF_ne_gwA : gwF ≠ gwA := by decide
@[simp] theorem gw_gwF_ne_gwR : gwF ≠ gwR := by decide
@[simp] theorem gw_gwF_ne_gwDm : gwF ≠ gwDm := by decide
@[simp] theorem gw_gwF_ne_gwLa : gwF ≠ gwLa := by decide
@[simp] theorem gw_gwF_ne_gwD : gwF ≠ gwD := by decide
@[simp] theorem gw_gwF_ne_gwE1 : gwF ≠ gwE1 := by decide
@[simp] theorem gw_gwF_ne_gwX : gwF ≠ gwX := by decide
@[simp] theorem gw_gwF_ne_gwB1 : gwF ≠ gwB1 := by decide
@[simp] theorem gw_gwF_ne_gwB2 : gwF ≠ gwB2 := by decide
@[simp] theorem gw_gwF_ne_gwR2 : gwF ≠ gwR2 := by decide
@[simp] theorem gw_gwF_ne_gwE2 : gwF ≠ gwE2 := by decide
@[simp] theorem gw_gwF_ne_gwQ : gwF ≠ gwQ := by decide
@[simp] theorem gw_gwF_ne_lFl : gwF ≠ lFl := by decide
@[simp] theorem gw_lFl_ne_gwF : lFl ≠ gwF := by decide
@[simp] theorem gw_gwF_ne_lDh : gwF ≠ lDh := by decide
@[simp] theorem gw_lDh_ne_gwF : lDh ≠ gwF := by decide
@[simp] theorem gw_gwF_ne_lDt : gwF ≠ lDt := by decide
@[simp] theorem gw_lDt_ne_gwF : lDt ≠ gwF := by decide
@[simp] theorem gw_gwF_ne_lDg : gwF ≠ lDg := by decide
@[simp] theorem gw_lDg_ne_gwF : lDg ≠ gwF := by decide
@[simp] theorem gw_gwF_ne_lDi : gwF ≠ lDi := by decide
@[simp] theorem gw_lDi_ne_gwF : lDi ≠ gwF := by decide
@[simp] theorem gw_gwF_ne_lRp : gwF ≠ lRp := by decide
@[simp] theorem gw_lRp_ne_gwF : lRp ≠ gwF := by decide
@[simp] theorem gw_gwF_ne_lRn : gwF ≠ lRn := by decide
@[simp] theorem gw_lRn_ne_gwF : lRn ≠ gwF := by decide
@[simp] theorem gw_gwF_ne_lDir : gwF ≠ lDir := by decide
@[simp] theorem gw_lDir_ne_gwF : lDir ≠ gwF := by decide
@[simp] theorem gw_gwF_ne_lFle : gwF ≠ lFle := by decide
@[simp] theorem gw_lFle_ne_gwF : lFle ≠ gwF := by decide
@[simp] theorem gw_gwF_ne_lKb : gwF ≠ lKb := by decide
@[simp] theorem gw_lKb_ne_gwF : lKb ≠ gwF := by decide
@[simp] theorem gw_gwDm_ne_gwT : gwDm ≠ gwT := by decide
@[simp] theorem gw_gwDm_ne_gwI : gwDm ≠ gwI := by decide
@[simp] theorem gw_gwDm_ne_gwUs : gwDm ≠ gwUs := by decide
@[simp] theorem gw_gwDm_ne_gwC : gwDm ≠ gwC := by decide
@[simp] theorem gw_gwDm_ne_gwNp : gwDm ≠ gwNp := by decide
@[simp] theorem gw_gwDm_ne_gwP : gwDm ≠ gwP := by decide
@[simp] theorem gw_gwDm_ne_gwQp : gwDm ≠ gwQp := by decide
@[simp] theorem gw_gwDm_ne_gwN : gwDm ≠ gwN := by decide
@[simp] theorem gw_gwDm_ne_gwL : gwDm ≠ gwL := by decide
@[simp] theorem gw_gwDm_ne_gwTy : gwDm ≠ gwTy := by decide
@[simp] theorem gw_gwDm_ne_gwCt : gwDm ≠ gwCt := by decide
@[simp] theorem gw_gwDm_ne_gwE0 : gwDm ≠ gwE0 := by decide
@[simp] theorem gw_gwDm_ne_gwO : gwDm ≠ gwO := by decide
@[simp] theorem gw_gwDm_ne_gwA : gwDm ≠ gwA := by decide
@[simp] theorem gw_gwDm_ne_gwR : gwDm ≠ gwR := by decide
@[simp] theorem gw_gwDm_ne_gwF : gwDm ≠ gwF := by decide
@[simp] theorem gw_gwDm_ne_gwLa : gwDm ≠ gwLa := by decide
@[simp] theorem gw_gwDm_ne_gwD : gwDm ≠ gwD := by decide
@[simp] theorem gw_gwDm_ne_gwE1 : gwDm ≠ gwE1 := by decide
@[simp] theorem gw_gwDm_ne_gwX : gwDm ≠ gwX := by decide
@[simp] theorem gw_gwDm_ne_gwB1 : gwDm ≠ gwB1 := by decide
@[simp] theorem gw_gwDm_ne_gwB2 : gwDm ≠ gwB2 := by decide
@[simp] theorem gw_gwDm_ne_gwR2 : gwDm ≠ gwR2 := by decide
@[simp] theorem gw_gwDm_ne_gwE2 : gwDm ≠ gwE2 := by decide
@[simp] theorem gw_gwDm_ne_gwQ : gwDm ≠ gwQ := by decide
@[simp] theorem gw_gwDm_ne_lFl : gwDm ≠ lFl := by decide
@[simp] theorem gw_lFl_ne_gwDm : lFl ≠ gwDm := by decide
@[simp] theorem gw_gwDm_ne_lDh : gwDm ≠ lDh := by decide
@[simp] theorem gw_lDh_ne_gwDm : lDh ≠ gwDm := by decide
@[simp] theorem gw_gwDm_ne_lDt : gwDm ≠ lDt := by decide
@[simp] theorem gw_lDt_ne_gwDm : lDt ≠ gwDm := by decide
@[simp] theorem gw_gwDm_ne_lDg : gwDm ≠ lDg := by decide
@[simp] theorem gw_lDg_ne_gwDm : lDg ≠ gwDm := by decide
@[simp] theorem gw_gwDm_ne_lDi : gwDm ≠ lDi := by decide
@[simp] theorem gw_lDi_ne_gwDm : lDi ≠ gwDm := by decide
@[simp] theorem gw_gwDm_ne_lRp : gwDm ≠ lRp := by decide
@[simp] theorem gw_lRp_ne_gwDm : lRp ≠ gwDm := by decide
@[simp] theorem gw_gwDm_ne_lRn : gwDm ≠ lRn := by decide
@[simp] theorem gw_lRn_ne_gwDm : lRn ≠ gwDm := by decide
@[simp] theorem gw_gwDm_ne_lDir : gwDm ≠ lDir := by decide
@[simp] theorem gw_lDir_ne_gwDm : lDir ≠ gwDm := by decide
@[simp] theorem gw_gwDm_ne_lFle : gwDm ≠ lFle := by decide
@[simp] theorem gw_lFle_ne_gwDm : lFle ≠ gwDm := by decide
@[simp] theorem gw_gwDm_ne_lKb : gwDm ≠ lKb := by decide
@[simp] theorem gw_lKb_ne_gwDm : lKb ≠ gwDm := by decide
@[simp] theorem gw_gwLa_ne_gwT : gwLa ≠ gwT := by decide
@[simp] theorem gw_gwLa_ne_gwI : gwLa ≠ gwI := by decide
@[simp] theorem gw_gwLa_ne_gwUs : gwLa ≠ gwUs := by decide
@[simp] theorem gw_gwLa_ne_gwC : gwLa ≠ gwC := by decide
@[simp] theorem gw_gwLa_ne_gwNp : gwLa ≠ gwNp := by decide
@[simp] theorem gw_gwLa_ne_gwP : gwLa ≠ gwP := by decide
@[simp] theorem gw_gwLa_ne_gwQp : gwLa ≠ gwQp := by decide
@[simp] theorem gw_gwLa_ne_gwN : gwLa ≠ gwN := by decide
@[simp] theorem gw_gwLa_ne_gwL : gwLa ≠ gwL := by decide
@[simp] theorem gw_gwLa_ne_gwTy : gwLa ≠ gwTy := by decide
@[simp] theorem gw_gwLa_ne_gwCt : gwLa ≠ gwCt := by decide
@[simp] theorem gw_gwLa_ne_gwE0 : gwLa ≠ gwE0 := by decide
@[simp] theorem gw_gwLa_ne_gwO : gwLa ≠ gwO := by decide
@[simp] theorem gw_gwLa_ne_gwA : gwLa ≠ gwA := by decide
@[simp] theorem gw_gwLa_ne_gwR : gwLa ≠ gwR := by decide
@[simp] theorem gw_gwLa_ne_gwF : gwLa ≠ gwF := by decide
@[simp] theorem gw_gwLa_ne_gwDm : gwLa ≠ gwDm := by decide
@[simp] theorem gw_gwLa_ne_gwD : gwLa ≠ gwD := by decide
@[simp] theorem gw_gwLa_ne_gwE1 : gwLa ≠ gwE1 := by decide
@[simp] theorem gw_gwLa_ne_gwX : gwLa ≠ gwX := by decide
@[simp] theorem gw_gwLa_ne_gwB1 : gwLa ≠ gwB1 := by decide
@[simp] theorem gw_gwLa_ne_gwB2 : gwLa ≠ gwB2 := by decide
@[simp] theorem gw_gwLa_ne_gwR2 : gwLa ≠ gwR2 := by decide
@[simp] theorem gw_gwLa_ne_gwE2 : gwLa ≠ gwE2 := by decide
@[simp] theorem gw_gwLa_ne_gwQ : gwLa ≠ gwQ := by decide
@[simp] theorem gw_gwLa_ne_lFl : gwLa ≠ lFl := by decide
@[simp] theorem gw_lFl_ne_gwLa : lFl ≠ gwLa := by decide
@[simp] theorem gw_gwLa_ne_lDh : gwLa ≠ lDh := by decide
@[simp] theorem gw_lDh_ne_gwLa : lDh ≠ gwLa := by decide
@[simp] theorem gw_gwLa_ne_lDt : gwLa ≠ lDt := by decide
@[simp] theorem gw_lDt_ne_gwLa : lDt ≠ gwLa := by decide
@[simp] theorem gw_gwLa_ne_lDg : gwLa ≠ lDg := by decide
@[simp] theorem gw_lDg_ne_gwLa : lDg ≠ gwLa := by decide
@[simp] theorem gw_gwLa_ne_lDi : gwLa ≠ lDi := by decide
@[simp] theorem gw_lDi_ne_gwLa : lDi ≠ gwLa := by decide
@[simp] theorem gw_gwLa_ne_lRp : gwLa ≠ lRp := by decide
@[simp] theorem gw_lRp_ne_gwLa : lRp ≠ gwLa := by decide
@[simp] theorem gw_gwLa_ne_lRn : gwLa ≠ lRn := by decide
@[simp] theorem gw_lRn_ne_gwLa : lRn ≠ gwLa := by decide
@[simp] theorem gw_gwLa_ne_lDir : gwLa ≠ lDir := by decide
@[simp] theorem gw_lDir_ne_gwLa : lDir ≠ gwLa := by decide
@[simp] theorem gw_gwLa_ne_lFle : gwLa ≠ lFle := by decide
@[simp] theorem gw_lFle_ne_gwLa : lFle ≠ gwLa := by decide
@[simp] theorem gw_gwLa_ne_lKb : gwLa ≠ lKb := by decide
@[simp] theorem gw_lKb_ne_gwLa : lKb ≠ gwLa := by decide
@[simp] theorem gw_gwD_ne_gwT : gwD ≠ gwT := by decide
@[simp] theorem gw_gwD_ne_gwI : gwD ≠ gwI := by decide
@[simp] theorem gw_gwD_ne_gwUs : gwD ≠ gwUs := by decide
@[simp] theorem gw_gwD_ne_gwC : gwD ≠ gwC := by decide
@[simp] theorem gw_gwD_ne_gwNp : gwD ≠ gwNp := by decide
@[simp] theorem gw_gwD_ne_gwP : gwD ≠ gwP := by decide
@[simp] theorem gw_gwD_ne_gwQp : gwD ≠ gwQp := by decide
@[simp] theorem gw_gwD_ne_gwN : gwD ≠ gwN := by decide
@[simp] theorem gw_gwD_ne_gwL : gwD ≠ gwL := by decide
@[simp] theorem gw_gwD_ne_gwTy : gwD ≠ gwTy := by decide
@[simp] theorem gw_gwD_ne_gwCt : gwD ≠ gwCt := by decide
@[simp] theorem gw_gwD_ne_gwE0 : gwD ≠ gwE0 := by decide
@[simp] theorem gw_gwD_ne_gwO : gwD ≠ gwO := by decide
@[simp] theorem gw_gwD_ne_gwA : gwD ≠ gwA := by decide
@[simp] theorem gw_gwD_ne_gwR : gwD ≠ gwR := by decide
@[simp] theorem gw_gwD_ne_gwF : gwD ≠ gwF := by decide
@[simp] theorem gw_gwD_ne_gwDm : gwD ≠ gwDm := by decide
@[simp] theorem gw_gwD_ne_gwLa : gwD ≠ gwLa := by decide
@[simp] theorem gw_gwD_ne_gwE1 : gwD ≠ gwE1 := by decide
@[simp] theorem gw_gwD_ne_gwX : gwD ≠ gwX := by decide
@[simp] theorem gw_gwD_ne_gwB1 : gwD ≠ gwB1 := by decide
@[simp] theorem gw_gwD_ne_gwB2 : gwD ≠ gwB2 := by decide
@[simp] theorem gw_gwD_ne_gwR2 : gwD ≠ gwR2 := by decide
@[simp] theorem gw_gwD_ne_gwE2 : gwD ≠ gwE2 := by decide
@[simp] theorem gw_gwD_ne_gwQ : gwD ≠ gwQ := by decide
@[simp] theorem gw_gwD_ne_lFl : gwD ≠ lFl := by decide
@[simp] theorem gw_lFl_ne_gwD : lFl ≠ gwD := by decide
@[simp] theorem gw_gwD_ne_lDh : gwD ≠ lDh := by decide
@[simp] theorem gw_lDh_ne_gwD : lDh ≠ gwD := by decide
@[simp] theorem gw_gwD_ne_lDt : gwD ≠ lDt := by decide
@[simp] theorem gw_lDt_ne_gwD : lDt ≠ gwD := by decide
@[simp] theorem gw_gwD_ne_lDg : gwD ≠ lDg := by decide
@[simp] theorem gw_lDg_ne_gwD : lDg ≠ gwD := by decide
@[simp] theorem gw_gwD_ne_lDi : gwD ≠ lDi := by decide
@[simp] theorem gw_lDi_ne_gwD : lDi ≠ gwD := by decide
@[simp] theorem gw_gwD_ne_lRp : gwD ≠ lRp := by decide
@[simp] theorem gw_lRp_ne_gwD : lRp ≠ gwD := by decide
@[simp] theorem gw_gwD_ne_lRn : gwD ≠ lRn := by decide
@[simp] theorem gw_lRn_ne_gwD : lRn ≠ gwD := by decide
@[simp] theorem gw_gwD_ne_lDir : gwD ≠ lDir := by decide
@[simp] theorem gw_lDir_ne_gwD : lDir ≠ gwD := by decide
@[simp] theorem gw_gwD_ne_lFle : gwD ≠ lFle := by decide
@[simp] theorem gw_lFle_ne_gwD : lFle ≠ gwD := by decide
@[simp] theorem gw_gwD_ne_lKb : gwD ≠ lKb := by decide
@[simp] theorem gw_lKb_ne_gwD : lKb ≠ gwD := by decide
@[simp] theorem gw_gwE1_ne_gwT : gwE1 ≠ gwT := by decide
@[simp] theorem gw_gwE1_ne_gwI : gwE1 ≠ gwI := by decide
@[simp] theorem gw_gwE1_ne_gwUs : gwE1 ≠ gwUs := by decide
@[simp] theorem gw_gwE1_ne_gwC : gwE1 ≠ gwC := by decide
@[simp] theorem gw_gwE1_ne_gwNp : gwE1 ≠ gwNp := by decide
@[simp] theorem gw_gwE1_ne_gwP : gwE1 ≠ gwP := by decide
@[simp] theorem gw_gwE1_ne_gwQp : gwE1 ≠ gwQp := by decide
@[simp] theorem gw_gwE1_ne_gwN : gwE1 ≠ gwN := by decide
@[simp] theorem gw_gwE1_ne_gwL : gwE1 ≠ gwL := by decide
@[simp] theorem gw_gwE1_ne_gwTy : gwE1 ≠ gwTy := by decide
@[simp] theorem gw_gwE1_ne_gwCt : gwE1 ≠ gwCt := by decide
@[simp] theorem gw_gwE1_ne_gwE0 : gwE1 ≠ gwE0 := by decide
@[simp] theorem gw_gwE1_ne_gwO : gwE1 ≠ gwO := by decide
@[simp] theorem gw_gwE1_ne_gwA : gwE1 ≠ gwA := by decide
@[simp] theorem gw_gwE1_ne_gwR : gwE1 ≠ gwR := by decide
@[simp] theorem gw_gwE1_ne_gwF : gwE1 ≠ gwF := by decide
@[simp] theorem gw_gwE1_ne_gwDm : gwE1 ≠ gwDm := by decide
@[simp] theorem gw_gwE1_ne_gwLa : gwE1 ≠ gwLa := by decide
@[simp] theorem gw_gwE1_ne_gwD : gwE1 ≠ gwD := by decide
@[simp] theorem gw_gwE1_ne_gwX : gwE1 ≠ gwX := by decide
@[simp] theorem gw_gwE1_ne_gwB1 : gwE1 ≠ gwB1 := by decide
@[simp] theorem gw_gwE1_ne_gwB2 : gwE1 ≠ gwB2 := by decide
@[simp] theorem gw_gwE1_ne_gwR2 : gwE1 ≠ gwR2 := by decide
@[simp] theorem gw_gwE1_ne_gwE2 : gwE1 ≠ gwE2 := by decide
@[simp] theorem gw_gwE1_ne_gwQ : gwE1 ≠ gwQ := by decide
@[simp] theorem gw_gwE1_ne_lFl : gwE1 ≠ lFl := by decide
@[simp] theorem gw_lFl_ne_gwE1 : lFl ≠ gwE1 := by decide
@[simp] theorem gw_gwE1_ne_lDh : gwE1 ≠ lDh := by decide
@[simp] theorem gw_lDh_ne_gwE1 : lDh ≠ gwE1 := by decide
@[simp] theorem gw_gwE1_ne_lDt : gwE1 ≠ lDt := by decide
@[simp] theorem gw_lDt_ne_gwE1 : lDt ≠ gwE1 := by decide
@[simp] theorem gw_gwE1_ne_lDg : gwE1 ≠ lDg := by decide
@[simp] theorem gw_lDg_ne_gwE1 : lDg ≠ gwE1 := by decide
@[simp] theorem gw_gwE1_ne_lDi : gwE1 ≠ lDi := by decide
@[simp] theorem gw_lDi_ne_gwE1 : lDi ≠ gwE1 := by decide
@[simp] theorem gw_gwE1_ne_lRp : gwE1 ≠ lRp := by decide
@[simp] theorem gw_lRp_ne_gwE1 : lRp ≠ gwE1 := by decide
@[simp] theorem gw_gwE1_ne_lRn : gwE1 ≠ lRn := by decide
@[simp] theorem gw_lRn_ne_gwE1 : lRn ≠ gwE1 := by decide
@[simp] theorem gw_gwE1_ne_lDir : gwE1 ≠ lDir := by decide
@[simp] theorem gw_lDir_ne_gwE1 : lDir ≠ gwE1 := by decide
@[simp] theorem gw_gwE1_ne_lFle : gwE1 ≠ lFle := by decide
@[simp] theorem gw_lFle_ne_gwE1 : lFle ≠ gwE1 := by decide
@[simp] theorem gw_gwE1_ne_lKb : gwE1 ≠ lKb := by decide
@[simp] theorem gw_lKb_ne_gwE1 : lKb ≠ gwE1 := by decide
@[simp] theorem gw_gwX_ne_gwT : gwX ≠ gwT := by decide
@[simp] theorem gw_gwX_ne_gwI : gwX ≠ gwI := by decide
@[simp] theorem gw_gwX_ne_gwUs : gwX ≠ gwUs := by decide
@[simp] theorem gw_gwX_ne_gwC : gwX ≠ gwC := by decide
@[simp] theorem gw_gwX_ne_gwNp : gwX ≠ gwNp := by decide
@[simp] theorem gw_gwX_ne_gwP : gwX ≠ gwP := by decide
@[simp] theorem gw_gwX_ne_gwQp : gwX ≠ gwQp := by decide
@[simp] theorem gw_gwX_ne_gwN : gwX ≠ gwN := by decide
@[simp] theorem gw_gwX_ne_gwL : gwX ≠ gwL := by decide
@[simp] theorem gw_gwX_ne_gwTy : gwX ≠ gwTy := by decide
@[simp] theorem gw_gwX_ne_gwCt : gwX ≠ gwCt := by decide
@[simp] theorem gw_gwX_ne_gwE0 : gwX ≠ gwE0 := by decide
@[simp] theorem gw_gwX_ne_gwO : gwX ≠ gwO := by decide
@[simp] theorem gw_gwX_ne_gwA : gwX ≠ gwA := by decide
@[simp] theorem gw_gwX_ne_gwR : gwX ≠ gwR := by decide
@[simp] theorem gw_gwX_ne_gwF : gwX ≠ gwF := by decide
@[simp] theorem gw_gwX_ne_gwDm : gwX ≠ gwDm := by decide
@[simp] theorem gw_gwX_ne_gwLa : gwX ≠ gwLa := by decide
@[simp] theorem gw_gwX_ne_gwD : gwX ≠ gwD := by decide
@[simp] theorem gw_gwX_ne_gwE1 : gwX ≠ gwE1 := by decide
@[simp] theorem gw_gwX_ne_gwB1 : gwX ≠ gwB1 := by decide
@[simp] theorem gw_gwX_ne_gwB2 : gwX ≠ gwB2 := by decide
@[simp] theorem gw_gwX_ne_gwR2 : gwX ≠ gwR2 := by decide
@[simp] theorem gw_gwX_ne_gwE2 : gwX ≠ gwE2 := by decide
@[simp] theorem gw_gwX_ne_gwQ : gwX ≠ gwQ := by decide
@[simp] theorem gw_gwX_ne_lFl : gwX ≠ lFl := by decide
@[simp] theorem gw_lFl_ne_gwX : lFl ≠ gwX := by decide
@[simp] theorem gw_gwX_ne_lDh : gwX ≠ lDh := by decide
@[simp] theorem gw_lDh_ne_gwX : lDh ≠ gwX := by decide
@[simp] theorem gw_gwX_ne_lDt : gwX ≠ lDt := by decide
@[simp] theorem gw_lDt_ne_gwX : lDt ≠ gwX := by decide
@[simp] theorem gw_gwX_ne_lDg : gwX ≠ lDg := by decide
@[simp] theorem gw_lDg_ne_gwX : lDg ≠ gwX := by decide
@[simp] theorem gw_gwX_ne_lDi : gwX ≠ lDi := by decide
@[simp] theorem gw_lDi_ne_gwX : lDi ≠ gwX := by decide
@[simp] theorem gw_gwX_ne_lRp : gwX ≠ lRp := by decide
@[simp] theorem gw_lRp_ne_gwX : lRp ≠ gwX := by decide
@[simp] theorem gw_gwX_ne_lRn : gwX ≠ lRn := by decide
@[simp] theorem gw_lRn_ne_gwX : lRn ≠ gwX := by decide
@[simp] theorem gw_gwX_ne_lDir : gwX ≠ lDir := by decide
@[simp] theorem gw_lDir_ne_gwX : lDir ≠ gwX := by decide
@[simp] theorem gw_gwX_ne_lFle : gwX ≠ lFle := by decide
@[simp] theorem gw_lFle_ne_gwX : lFle ≠ gwX := by decide
@[simp] theorem gw_gwX_ne_lKb : gwX ≠ lKb := by decide
@[simp] theorem gw_lKb_ne_gwX : lKb ≠ gwX := by decide
@[simp] theorem gw_gwB1_ne_gwT : gwB1 ≠ gwT := by decide
@[simp] theorem gw_gwB1_ne_gwI : gwB1 ≠ gwI := by decide
@[simp] theorem gw_gwB1_ne_gwUs : gwB1 ≠ gwUs := by decide
@[simp] theorem gw_gwB1_ne_gwC : gwB1 ≠ gwC := by decide
@[simp] theorem gw_gwB1_ne_gwNp : gwB1 ≠ gwNp := by decide
@[simp] theorem gw_gwB1_ne_gwP : gwB1 ≠ gwP := by decide
@[simp] theorem gw_gwB1_ne_gwQp : gwB1 ≠ gwQp := by decide
@[simp] theorem gw_gwB1_ne_gwN : gwB1 ≠ gwN := by decide
@[simp] theorem gw_gwB1_ne_gwL : gwB1 ≠ gwL := by decide
@[simp] theorem gw_gwB1_ne_gwTy : gwB1 ≠ gwTy := by decide
@[simp] theorem gw_gwB1_ne_gwCt : gwB1 ≠ gwCt := by decide
@[simp] theorem gw_gwB1_ne_gwE0 : gwB1 ≠ gwE0 := by decide
@[simp] theorem gw_gwB1_ne_gwO : gwB1 ≠ gwO := by decide
@[simp] theorem gw_gwB1_ne_gwA : gwB1 ≠ gwA := by decide
@[simp] theorem gw_gwB1_ne_gwR : gwB1 ≠ gwR := by decide
@[simp] theorem gw_gwB1_ne_gwF : gwB1 ≠ gwF := by decide
@[simp] theorem gw_gwB1_ne_gwDm : gwB1 ≠ gwDm := by decide
@[simp] theorem gw_gwB1_ne_gwLa : gwB1 ≠ gwLa := by decide
@[simp] theorem gw_gwB1_ne_gwD : gwB1 ≠ gwD := by decide
@[simp] theorem gw_gwB1_ne_gwE1 : gwB1 ≠ gwE1 := by decide
@[simp] theorem gw_gwB1_ne_gwX : gwB1 ≠ gwX := by decide
@[simp] theorem gw_gwB1_ne_gwB2 : gwB1 ≠ gwB2 := by decide
@[simp] theorem gw_gwB1_ne_gwR2 : gwB1 ≠ gwR2 := by decide
@[simp] theorem gw_gwB1_ne_gwE2 : gwB1 ≠ gwE2 := by decide
@[simp] theorem gw_gwB1_ne_gwQ : gwB1 ≠ gwQ := by decide
@[simp] theorem gw_gwB1_ne_lFl : gwB1 ≠ lFl := by decide
@[simp] theorem gw_lFl_ne_gwB1 : lFl ≠ gwB1 := by decide
@[simp] theorem gw_gwB1_ne_lDh : gwB1 ≠ lDh := by decide
@[simp] theorem gw_lDh_ne_gwB1 : lDh ≠ gwB1 := by decide
@[simp] theorem gw_gwB1_ne_lDt : gwB1 ≠ lDt := by decide
@[simp] theorem gw_lDt_ne_gwB1 : lDt ≠ gwB1 := by decide
@[simp] theorem gw_gwB1_ne_lDg : gwB1 ≠ lDg := by decide
@[simp] theorem gw_lDg_ne_gwB1 : lDg ≠ gwB1 := by decide
@[simp] theorem gw_gwB1_ne_lDi : gwB1 ≠ lDi := by decide
@[simp] theorem gw_lDi_ne_gwB1 : lDi ≠ gwB1 := by decide
@[simp] theorem gw_gwB1_ne_lRp : gwB1 ≠ lRp := by decide
@[simp] theorem gw_lRp_ne_gwB1 : lRp ≠ gwB1 := by decide
@[simp] theorem gw_gwB1_ne_lRn : gwB1 ≠ lRn := by decide
@[simp] theorem gw_lRn_ne_gwB1 : lRn ≠ gwB1 := by decide
@[simp] theorem gw_gwB1_ne_lDir : gwB1 ≠ lDir := by decide
@[simp] theorem gw_lDir_ne_gwB1 : lDir ≠ gwB1 := by decide
@[simp] theorem gw_gwB1_ne_lFle : gwB1 ≠ lFle := by decide
@[simp] theorem gw_lFle_ne_gwB1 : lFle ≠ gwB1 := by decide
@[simp] theorem gw_gwB1_ne_lKb : gwB1 ≠ lKb := by decide
@[simp] theorem gw_lKb_ne_gwB1 : lKb ≠ gwB1 := by decide
@[simp] theorem gw_gwB2_ne_gwT : gwB2 ≠ gwT := by decide
@[simp] theorem gw_gwB2_ne_gwI : gwB2 ≠ gwI := by decide
@[simp] theorem gw_gwB2_ne_gwUs : gwB2 ≠ gwUs := by decide
@[simp] theorem gw_gwB2_ne_gwC : gwB2 ≠ gwC := by decide
@[simp] theorem gw_gwB2_ne_gwNp : gwB2 ≠ gwNp := by decide
@[simp] theorem gw_gwB2_ne_gwP : gwB2 ≠ gwP := by decide
@[simp] theorem gw_gwB2_ne_gwQp : gwB2 ≠ gwQp := by decide
@[simp] theorem gw_gwB2_ne_gwN : gwB2 ≠ gwN := by decide
@[simp] theorem gw_gwB2_ne_gwL : gwB2 ≠ gwL := by decide
@[simp] theorem gw_gwB2_ne_gwTy : gwB2 ≠ gwTy := by decide
@[simp] theorem gw_gwB2_ne_gwCt : gwB2 ≠ gwCt := by decide
@[simp] theorem gw_gwB2_ne_gwE0 : gwB2 ≠ gwE0 := by decide
@[simp] theorem gw_gwB2_ne_gwO : gwB2 ≠ gwO := by decide
@[simp] theorem gw_gwB2_ne_gwA : gwB2 ≠ gwA := by decide
@[simp] theorem gw_gwB2_ne_gwR : gwB2 ≠ gwR := by decide
@[simp] theorem gw_gwB2_ne_gwF : gwB2 ≠ gwF := by decide
@[simp] theorem gw_gwB2_ne_gwDm : gwB2 ≠ gwDm := by decide
@[simp] theorem gw_gwB2_ne_gwLa : gwB2 ≠ gwLa := by decide
@[simp] theorem gw_gwB2_ne_gwD : gwB2 ≠ gwD := by decide
@[simp] theorem gw_gwB2_ne_gwE1 : gwB2 ≠ gwE1 := by decide
@[simp] theorem gw_gwB2_ne_gwX : gwB2 ≠ gwX := by decide
@[simp] theorem gw_gwB2_ne_gwB1 : gwB2 ≠ gwB1 := by decide
@[simp] theorem gw_gwB2_ne_gwR2 : gwB2 ≠ gwR2 := by decide
@[simp] theorem gw_gwB2_ne_gwE2 : gwB2 ≠ gwE2 := by decide
@[simp] theorem gw_gwB2_ne_gwQ : gwB2 ≠ gwQ := by decide
@[simp] theorem gw_gwB2_ne_lFl : gwB2 ≠ lFl := by decide
@[simp] theorem gw_lFl_ne_gwB2 : lFl ≠ gwB2 := by decide
@[simp] theorem gw_gwB2_ne_lDh : gwB2 ≠ lDh := by decide
@[simp] theorem gw_lDh_ne_gwB2 : lDh ≠ gwB2 := by decide
@[simp] theorem gw_gwB2_ne_lDt : gwB2 ≠ lDt := by decide
@[simp] theorem gw_lDt_ne_gwB2 : lDt ≠ gwB2 := by decide
@[simp] theorem gw_gwB2_ne_lDg : gwB2 ≠ lDg := by decide
@[simp] theorem gw_lDg_ne_gwB2 : lDg ≠ gwB2 := by decide
@[simp] theorem gw_gwB2_ne_lDi : gwB2 ≠ lDi := by decide
@[simp] theorem gw_lDi_ne_gwB2 : lDi ≠ gwB2 := by decide
@[simp] theorem gw_gwB2_ne_lRp : gwB2 ≠ lRp := by decide
@[simp] theorem gw_lRp_ne_gwB2 : lRp ≠ gwB2 := by decide
@[simp] theorem gw_gwB2_ne_lRn : gwB2 ≠ lRn := by decide
@[simp] theorem gw_lRn_ne_gwB2 : lRn ≠ gwB2 := by decide
@[simp] theorem gw_gwB2_ne_lDir : gwB2 ≠ lDir := by decide
@[simp] theorem gw_lDir_ne_gwB2 : lDir ≠ gwB2 := by decide
@[simp] theorem gw_gwB2_ne_lFle : gwB2 ≠ lFle := by decide
@[simp] theorem gw_lFle_ne_gwB2 : lFle ≠ gwB2 := by decide
@[simp] theorem gw_gwB2_ne_lKb : gwB2 ≠ lKb := by decide
@[simp] theorem gw_lKb_ne_gwB2 : lKb ≠ gwB2 := by decide
@[simp] theorem gw_gwR2_ne_gwT : gwR2 ≠ gwT := by decide
@[simp] theorem gw_gwR2_ne_gwI : gwR2 ≠ gwI := by decide
@[simp] theorem gw_gwR2_ne_gwUs : gwR2 ≠ gwUs := by decide
@[simp] theorem gw_gwR2_ne_gwC : gwR2 ≠ gwC := by decide
@[simp] theorem gw_gwR2_ne_gwNp : gwR2 ≠ gwNp := by decide
@[simp] theorem gw_gwR2_ne_gwP : gwR2 ≠ gwP := by decide
@[simp] theorem gw_gwR2_ne_gwQp : gwR2 ≠ gwQp := by decide
@[simp] theorem gw_gwR2_ne_gwN : gwR2 ≠ gwN := by decide
@[simp] theorem gw_gwR2_ne_gwL : gwR2 ≠ gwL := by decide
@[simp] theorem gw_gwR2_ne_gwTy : gwR2 ≠ gwTy := by decide
@[simp] theorem gw_gwR2_ne_gwCt : gwR2 ≠ gwCt := by decide
@[simp] theorem gw_gwR2_ne_gwE0 : gwR2 ≠ gwE0 := by decide
@[simp] theorem gw_gwR2_ne_gwO : gwR2 ≠ gwO := by decide
@[simp] theorem gw_gwR2_ne_gwA : gwR2 ≠ gwA := by decide
@[simp] theorem gw_gwR2_ne_gwR : gwR2 ≠ gwR := by decide
@[simp] theorem gw_gwR2_ne_gwF : gwR2 ≠ gwF := by decide
@[simp] theorem gw_gwR2_ne_gwDm : gwR2 ≠ gwDm := by decide
@[simp] theorem gw_gwR2_ne_gwLa : gwR2 ≠ gwLa := by decide
@[simp] theorem gw_gwR2_ne_gwD : gwR2 ≠ gwD := by decide
@[simp] theorem gw_gwR2_ne_gwE1 : gwR2 ≠ gwE1 := by decide
@[simp] theorem gw_gwR2_ne_gwX : gwR2 ≠ gwX := by decide
@[simp] theorem gw_gwR2_ne_gwB1 : gwR2 ≠ gwB1 := by decide
@[simp] theorem gw_gwR2_ne_gwB2 : gwR2 ≠ gwB2 := by decide
@[simp] theorem gw_gwR2_ne_gwE2 : gwR2 ≠ gwE2 := by decide
@[simp] theorem gw_gwR2_ne_gwQ : gwR2 ≠ gwQ := by decide
@[simp] theorem gw_gwR2_ne_lFl : gwR2 ≠ lFl := by decide
@[simp] theorem gw_lFl_ne_gwR2 : lFl ≠ gwR2 := by decide
@[simp] theorem gw_gwR2_ne_lDh : gwR2 ≠ lDh := by decide
@[simp] theorem gw_lDh_ne_gwR2 : lDh ≠ gwR2 := by decide
@[simp] theorem gw_gwR2_ne_lDt : gwR2 ≠ lDt := by decide
@[simp] theorem gw_lDt_ne_gwR2 : lDt ≠ gwR2 := by decide
@[simp] theorem gw_gwR2_ne_lDg : gwR2 ≠ lDg := by decide
@[simp] theorem gw_lDg_ne_gwR2 : lDg ≠ gwR2 := by decide
@[simp] theorem gw_gwR2_ne_lDi : gwR2 ≠ lDi := by decide
@[simp] theorem gw_lDi_ne_gwR2 : lDi ≠ gwR2 := by decide
@[simp] theorem gw_gwR2_ne_lRp : gwR2 ≠ lRp := by decide
@[simp] theorem gw_lRp_ne_gwR2 : lRp ≠ gwR2 := by decide
@[simp] theorem gw_gwR2_ne_lRn : gwR2 ≠ lRn := by decide
@[simp] theorem gw_lRn_ne_gwR2 : lRn ≠ gwR2 := by decide
@[simp] theorem gw_gwR2_ne_lDir : gwR2 ≠ lDir := by decide
@[simp] theorem gw_lDir_ne_gwR2 : lDir ≠ gwR2 := by decide
@[simp] theorem gw_gwR2_ne_lFle : gwR2 ≠ lFle := by decide
@[simp] theorem gw_lFle_ne_gwR2 : lFle ≠ gwR2 := by decide
@[simp] theorem gw_gwR2_ne_lKb : gwR2 ≠ lKb := by decide
@[simp] theorem gw_lKb_ne_gwR2 : lKb ≠ gwR2 := by decide
@[simp] theorem gw_gwE2_ne_gwT : gwE2 ≠ gwT := by decide
@[simp] theorem gw_gwE2_ne_gwI : gwE2 ≠ gwI := by decide
@[simp] theorem gw_gwE2_ne_gwUs : gwE2 ≠ gwUs := by decide
@[simp] theorem gw_gwE2_ne_gwC : gwE2 ≠ gwC := by decide
@[simp] theorem gw_gwE2_ne_gwNp : gwE2 ≠ gwNp := by decide
@[simp] theorem gw_gwE2_ne_gwP : gwE2 ≠ gwP := by decide
@[simp] theorem gw_gwE2_ne_gwQp : gwE2 ≠ gwQp := by decide
@[simp] theorem gw_gwE2_ne_gwN : gwE2 ≠ gwN := by decide
@[simp] theorem gw_gwE2_ne_gwL : gwE2 ≠ gwL := by decide
@[simp] theorem gw_gwE2_ne_gwTy : gwE2 ≠ gwTy := by decide
@[simp] theorem gw_gwE2_ne_gwCt : gwE2 ≠ gwCt := by decide
@[simp] theorem gw_gwE2_ne_gwE0 : gwE2 ≠ gwE0 := by decide
@[simp] theorem gw_gwE2_ne_gwO : gwE2 ≠ gwO := by decide
@[simp] theorem gw_gwE2_ne_gwA : gwE2 ≠ gwA := by decide
@[simp] theorem gw_gwE2_ne_gwR : gwE2 ≠ gwR := by decide
@[simp] theorem gw_gwE2_ne_gwF : gwE2 ≠ gwF := by decide
@[simp] theorem gw_gwE2_ne_gwDm : gwE2 ≠ gwDm := by decide
@[simp] theorem gw_gwE2_ne_gwLa : gwE2 ≠ gwLa := by decide
@[simp] theorem gw_gwE2_ne_gwD : gwE2 ≠ gwD := by decide
@[simp] theorem gw_gwE2_ne_gwE1 : gwE2 ≠ gwE1 := by decide
@[simp] theorem gw_gwE2_ne_gwX : gwE2 ≠ gwX := by decide
@[simp] theorem gw_gwE2_ne_gwB1 : gwE2 ≠ gwB1 := by decide
@[simp] theorem gw_gwE2_ne_gwB2 : gwE2 ≠ gwB2 := by decide
@[simp] theorem gw_gwE2_ne_gwR2 : gwE2 ≠ gwR2 := by decide
@[simp] theorem gw_gwE2_ne_gwQ : gwE2 ≠ gwQ := by decide
@[simp] theorem gw_gwE2_ne_lFl : gwE2 ≠ lFl := by decide
@[simp] theorem gw_lFl_ne_gwE2 : lFl ≠ gwE2 := by decide
@[simp] theorem gw_gwE2_ne_lDh : gwE2 ≠ lDh := by decide
@[simp] theorem gw_lDh_ne_gwE2 : lDh ≠ gwE2 := by decide
@[simp] theorem gw_gwE2_ne_lDt : gwE2 ≠ lDt := by decide
@[simp] theorem gw_lDt_ne_gwE2 : lDt ≠ gwE2 := by decide
@[simp] theorem gw_gwE2_ne_lDg : gwE2 ≠ lDg := by decide
@[simp] theorem gw_lDg_ne_gwE2 : lDg ≠ gwE2 := by decide
@[simp] theorem gw_gwE2_ne_lDi : gwE2 ≠ lDi := by decide
@[simp] theorem gw_lDi_ne_gwE2 : lDi ≠ gwE2 := by decide
@[simp] theorem gw_gwE2_ne_lRp : gwE2 ≠ lRp := by decide
@[simp] theorem gw_lRp_ne_gwE2 : lRp ≠ gwE2 := by decide
@[simp] theorem gw_gwE2_ne_lRn : gwE2 ≠ lRn := by decide
@[simp] theorem gw_lRn_ne_gwE2 : lRn ≠ gwE2 := by decide
@[simp] theorem gw_gwE2_ne_lDir : gwE2 ≠ lDir := by decide
@[simp] theorem gw_lDir_ne_gwE2 : lDir ≠ gwE2 := by decide
@[simp] theorem gw_gwE2_ne_lFle : gwE2 ≠ lFle := by decide
@[simp] theorem gw_lFle_ne_gwE2 : lFle ≠ gwE2 := by decide
@[simp] theorem gw_gwE2_ne_lKb : gwE2 ≠ lKb := by decide
@[simp] theorem gw_lKb_ne_gwE2 : lKb ≠ gwE2 := by decide
@[simp] theorem gw_gwQ_ne_gwT : gwQ ≠ gwT := by decide
@[simp] theorem gw_gwQ_ne_gwI : gwQ ≠ gwI := by decide
@[simp] theorem gw_gwQ_ne_gwUs : gwQ ≠ gwUs := by decide
@[simp] theorem gw_gwQ_ne_gwC : gwQ ≠ gwC := by decide
@[simp] theorem gw_gwQ_ne_gwNp : gwQ ≠ gwNp := by decide
@[simp] theorem gw_gwQ_ne_gwP : gwQ ≠ gwP := by decide
@[simp] theorem gw_gwQ_ne_gwQp : gwQ ≠ gwQp := by decide
@[simp] theorem gw_gwQ_ne_gwN : gwQ ≠ gwN := by decide
@[simp] theorem gw_gwQ_ne_gwL : gwQ ≠ gwL := by decide
@[simp] theorem gw_gwQ_ne_gwTy : gwQ ≠ gwTy := by decide
@[simp] theorem gw_gwQ_ne_gwCt : gwQ ≠ gwCt := by decide
@[simp] theorem gw_gwQ_ne_gwE0 : gwQ ≠ gwE0 := by decide
@[simp] theorem gw_gwQ_ne_gwO : gwQ ≠ gwO := by decide
@[simp] theorem gw_gwQ_ne_gwA : gwQ ≠ gwA := by decide
@[simp] theorem gw_gwQ_ne_gwR : gwQ ≠ gwR := by decide
@[simp] theorem gw_gwQ_ne_gwF : gwQ ≠ gwF := by decide
@[simp] theorem gw_gwQ_ne_gwDm : gwQ ≠ gwDm := by decide
@[simp] theorem gw_gwQ_ne_gwLa : gwQ ≠ gwLa := by decide
@[simp] theorem gw_gwQ_ne_gwD : gwQ ≠ gwD := by decide
@[simp] theorem gw_gwQ_ne_gwE1 : gwQ ≠ gwE1 := by decide
@[simp] theorem gw_gwQ_ne_gwX : gwQ ≠ gwX := by decide
@[simp] theorem gw_gwQ_ne_gwB1 : gwQ ≠ gwB1 := by decide
@[simp] theorem gw_gwQ_ne_gwB2 : gwQ ≠ gwB2 := by decide
@[simp] theorem gw_gwQ_ne_gwR2 : gwQ ≠ gwR2 := by decide
@[simp] theorem gw_gwQ_ne_gwE2 : gwQ ≠ gwE2 := by decide
@[simp] theorem gw_gwQ_ne_lFl : gwQ ≠ lFl := by decide
@[simp] theorem gw_lFl_ne_gwQ : lFl ≠ gwQ := by decide
@[simp] theorem gw_gwQ_ne_lDh : gwQ ≠ lDh := by decide
@[simp] theorem gw_lDh_ne_gwQ : lDh ≠ gwQ := by decide
@[simp] theorem gw_gwQ_ne_lDt : gwQ ≠ lDt := by decide
@[simp] theorem gw_lDt_ne_gwQ : lDt ≠ gwQ := by decide
@[simp] theorem gw_gwQ_ne_lDg : gwQ ≠ lDg := by decide
@[simp] theorem gw_lDg_ne_gwQ : lDg ≠ gwQ := by decide
@[simp] theorem gw_gwQ_ne_lDi : gwQ ≠ lDi := by decide
@[simp] theorem gw_lDi_ne_gwQ : lDi ≠ gwQ := by decide
@[simp] theorem gw_gwQ_ne_lRp : gwQ ≠ lRp := by decide
@[simp] theorem gw_lRp_ne_gwQ : lRp ≠ gwQ := by decide
@[simp] theorem gw_gwQ_ne_lRn : gwQ ≠ lRn := by decide
@[simp] theorem gw_lRn_ne_gwQ : lRn ≠ gwQ := by decide
@[simp] theorem gw_gwQ_ne_lDir : gwQ ≠ lDir := by decide
@[simp] theorem gw_lDir_ne_gwQ : lDir ≠ gwQ := by decide
@[simp] theorem gw_gwQ_ne_lFle : gwQ ≠ lFle := by decide
@[simp] theorem gw_lFle_ne_gwQ : lFle ≠ gwQ := by decide
@[simp] theorem gw_gwQ_ne_lKb : gwQ ≠ lKb := by decide
@[simp] theorem gw_lKb_ne_gwQ : lKb ≠ gwQ := by decide

def gwParams : List MlS := [gwT, gwI, gwUs]
def gwLocals : List MlS := [lFl, lDh, lDt, lDg, lDi, lRp, lRn, gwC, gwNp, gwP, gwQp, gwN, gwL, gwTy, gwCt, gwE0, gwO, gwA, gwR, gwF, gwDm, gwLa, gwD, gwE1, gwX, gwB1, gwB2, gwR2, gwE2, gwQ]

def gwBody (C : Ctx) : ProgHOL 64 := prologue gwLocals
  (.seq (.assign .local gwC (.load .one (.op .add [(vv gwT), (.const 24)]))) (.seq (.assign .local gwNp (.load .one (.op .add [(vv gwT), (.const 16)]))) (.ite (.cmp .lower (.op .add [(vv gwNp), (vv gwI)]) (.const (BitVec.ofNat 64 (2 ^ 56)))) (envFindP C gwP (vv gwC) (.ite (.cmp .equal (vv gwP) (.const 0)) (.return (.const 0)) (.seq (.assign .local gwQp (.op .sub [(vv gwP), (.const 1)])) (.seq (.assign .local gwN (.load .one (.op .add [(vv gwQp), (.const 8)]))) (.seq (.assign .local gwL (.load .one (.op .add [(vv gwQp), (.const 16)]))) (.seq (.assign .local gwTy (.load .one (.op .add [(vv gwQp), (.const 24)]))) (.seq (.call (some (some (.local, gwCt), none)) CT.fCT [(vv gwN), (vv gwL), (vv gwTy), (vv gwUs)]) (allocP C gwE0 (.const 8) (.seq (.store (vv gwE0) (.const 0)) (.seq (.call (some (some (.local, gwO), none)) fOp [(vv gwE0), (vv gwNp), (vv gwCt), (.const 0)]) (.ite (.cmp .equal (vv gwO) (.const 0)) (.return (.const 0)) (.seq (.assign .local gwA (.load .one (vv gwO))) (.seq (.assign .local gwR (.load .one (.op .add [(vv gwO), (.const 8)]))) (.seq (.call (some (some (.local, gwF), none)) fPf [(vv gwI), (.const 0), (vv gwR)]) (.ite (.cmp .notEqual (vv gwF) (.const 0)) (.seq (.assign .local gwDm (.op .sub [(vv gwF), (.const 1)])) (.seq (.assign .local gwLa (.load .one (vv gwA))) (.seq (.call (some (some (.local, gwD), none)) ExQ.fIrr [(vv gwA), (.const 0), (vv gwLa), (.const (BitVec.ofNat 64 coreWalkFuel)), (vv gwDm), (vv gwI)]) (allocP C gwE1 (.const 8) (.seq (.store (vv gwE1) (.const 0)) (.seq (.assign .local gwX (.op .add [(vv gwNp), (vv gwI)])) (.seq (.call (some (some (.local, gwB1), none)) ExPre.fAppend [(vv gwE1), (vv gwX)]) (.seq (.call (some (some (.local, gwB2), none)) ExPre.fAppend [(vv gwB1), (vv gwD)]) (.return (vv gwB2)))))))))) (.seq (.assign .local gwLa (.load .one (vv gwA))) (.seq (.call (some (some (.local, gwR2), none)) ExQ.fIrr [(vv gwA), (.const 0), (vv gwLa), (.const (BitVec.ofNat 64 coreWalkFuel)), (vv gwR), (.const 0)]) (allocP C gwE2 (.const 8) (.seq (.store (vv gwE2) (.const 0)) (.seq (.call (some (some (.local, gwQ), none)) fGq [(vv gwI), (vv gwNp), (vv gwR2), (vv gwE2)]) (.return (vv gwQ)))))))))))))))))))))) hang)))

section
variable {σ : Type}

theorem gw_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ gwLocals → (ctxEnv C ++ gwParams.zip vals).get x = none :=
  Knot.params_none C gwLocals gwParams vals (by decide) (by decide)

structure GwCodes (C : Ctx) : Prop where
  mg : C.code.lookup fMemoGet = some ([(pG, .one), (pLen, .one)], memoGetBody, .one)
  mp : C.code.lookup fMemoProbe = some ([(pG, .one), (pLen, .one)], memoProbeBody, .one)
  ct : C.code.lookup CT.fCT = some (CV.cvParams.map (fun p => (p, ShapeHOL.one)), CT.ctBody C, .one)
  op : OpCodes C
  gq : GqCodes C

theorem gw_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : GwCodes C)
    (tbl : IProjTable) (ot : Nat) (htb : TblE C.EB C.EH ot tbl) (i : Nat) (hi : i < 2 ^ 63) (us : LsIdx)
    (Q : AState → Prop)
    (hCt : ∀ s1 (ci : IConstantInfo) (oL : Nat), Q s1 → C.fe.find? tbl.ctor = some ci →
      EBlk C.EH oL (ci.toConstantVal.levelParams.map Enc.idxW) →
      SpecR (σ := σ) (Pre C s1 (CV.cvParams.zip [Enc.idxW ci.toConstantVal.name, ecell C oL,
        Enc.idxW ci.toConstantVal.type, Enc.idxW us])) (CT.ctBody C) s1 (constTyAt ci.toConstantVal us) (PostK C))
    (s : AState) (hq : Q s) :
    SpecR (σ := σ) (Pre C s (gwParams.zip [ecell C ot, BitVec.ofNat 64 i, Enc.idxW us])) (gwBody C) s
      (projGuardRows C.fe (tbl.entry i) us) (PostRows C) := by
  refine specR_prologue (postRows_locals C) (gw_none C _) ?_
  obtain ⟨hsn, ⟨wl, hwl, henl⟩, ⟨hnp, hnp63⟩, hcto, _⟩ := htb
  refine specR_envLoadI gwC (.op .add [vv gwT, .const 24]) (ot + 3) (Enc.idxW tbl.ctor) (by decide)
    (by simp +decide [sev, Env.get, gwParams, ctxEnv]; exact fn_ecell24 C ot) hcto ?_
  refine specR_envLoadI gwNp (.op .add [vv gwT, .const 16]) (ot + 2) (BitVec.ofNat 64 tbl.numParams) (by decide)
    (by simp +decide [sev, Env.get, gwParams, ctxEnv]; exact fn_ecell16 C ot) hnp ?_
  have hlw := word_lt_iff (tbl.numParams + i) (2 ^ 56) (by unfold B; omega) (by unfold B; omega)
  by_cases hr : tbl.numParams + i < 2 ^ 56
  swap
  · exact specR_ifI _ 0 (by simp +decide [sev, Env.get, gwParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL,
      BitVec.ofNat_add_ofNat]; rw [Nat.mod_eq_of_lt (show tbl.numParams + i < 18446744073709551616 by omega)]; omega)
      (fun h => absurd rfl h) (fun _ => specR_hangI)
  refine specR_ifI _ 1 (by simp +decide [sev, Env.get, gwParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL,
      BitVec.ofNat_add_ofNat]; rw [Nat.mod_eq_of_lt (show tbl.numParams + i < 18446744073709551616 by omega)]; omega)
    (fun _ => ?_) (fun h => absurd h (by decide))
  refine specR_envFindI hok hc.mg hc.mp gwP (vv gwC) tbl.ctor (by decide) (by simp)
    (by simp +decide [Env.get, ctxEnv] <;> rfl) ?_
  have hrel := find_rel hok tbl.ctor
  revert hrel
  unfold projGuardRows
  simp only [IProjTable.entry]
  rcases hfind : C.fe.find? tbl.ctor with _ | ci
  · intro hrel; simp only at hrel; rw [hrel]
    refine specR_ifI _ 1 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
      (fun h => absurd h (by decide))
    exact specR_returnI _ 0 rfl (fun t ht => ⟨C.H, List.prefix_refl _, sr_of_eq ht.sr rfl rfl rfl rfl,
      fun _ => rfl, fun rows hr => by cases hr⟩)
  intro ⟨o, hm, hci⟩
  rw [hm]
  refine specR_atEntry fun t ht => ?_
  have hoE : o < C.EN := Nat.lt_of_lt_of_le (cie_lt hci) ht.sr.env.1.len
  refine specR_ifI _ 0 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact ecell_succ_ne hok hoE)
    (fun h => absurd rfl h) (fun _ => ?_)
  refine specR_assignI gwQp _ (ecell C o) (by decide) (by simp [sev, optWG]; exact BitVec.add_sub_cancel _ _) ?_
  obtain ⟨hcn, ⟨w2, hw2, oL, hwL, hblk⟩, hcty⟩ := hci.1
  refine specR_envLoadI gwN (.op .add [vv gwQp, .const 8]) (o + 1) (Enc.idxW ci.toConstantVal.name) (by decide)
    (by simp +decide [sev, Env.get]; simpa using ecell_add C o 1) hcn ?_
  refine specR_envLoadI gwL (.op .add [vv gwQp, .const 16]) (o + 1 + 1) w2 (by decide)
    (by simp +decide [sev, Env.get]; simpa [Nat.add_assoc] using fn_ecell16 C o) hw2 ?_
  refine specR_envLoadI gwTy (.op .add [vv gwQp, .const 24]) (o + 1 + 2) (Enc.idxW ci.toConstantVal.type) (by decide)
    (by simp +decide [sev, Env.get]; simpa [Nat.add_assoc] using fn_ecell24 C o) hcty ?_
  subst hwL
  refine specR_callNIH (C := C) gwCt CT.fCT CV.cvParams [vv gwN, vv gwL, vv gwTy, vv gwUs] (CT.ctBody C)
    [Enc.idxW ci.toConstantVal.name, ecell C oL, Enc.idxW ci.toConstantVal.type, Enc.idxW us] (by decide) rfl
    (by decide) hc.ct ⟨by simp, by simp; rfl, by simp, by simp +decide [Env.get, gwParams, ctxEnv], trivial⟩
    (PostK C) (fun a w _ _ => w = Enc.idxW a) (fun a w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu CV.cvParams _ rfl hlk) (hCt s ci oL hq hfind hblk))
    (fun ct w s1 H1 hp1 hw => ?_)
  subst hw
  refine specR_emptyBlk (C0 := C) hok (H := H1) gwE0 (by decide) (fun H2 oe hp2 hbe => ?_)
  refine specR_callNIH (C := ctxH C H2) gwO fOp opParams [vv gwE0, vv gwNp, vv gwCt, .const 0] (opBody C)
    [cellA C oe, BitVec.ofNat 64 tbl.numParams, Enc.idxW ct, BitVec.ofNat 64 0] (by decide) rfl (by decide) hc.op.self
    ⟨by simp <;> rfl, by simp +decide [Env.get, gwParams, ctxEnv], by simp, rfl, trivial⟩
    (PostOp (ctxH C H2)) (fun r w _ H' => (r = none → w = 0) ∧ ∀ fvs acc r', r = some (fvs, acc, r') → ∃ ob oa, w = cellA C ob ∧
        H'[ob]? = some (cellA C oa) ∧ H'[ob + 1]? = some (Enc.idxW r') ∧ BlkAt H' oa (acc.toList.map Enc.idxW) ∧
        acc.size < 2 ^ 58)
    (fun r w s' st ⟨H', hp', hsr, h1, h2⟩ => ⟨H', hp', ⟨h1, h2⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu opParams _ rfl hlk)
      (op_spec ra C hok hc.op tbl.numParams [] ct 0 oe H2 s1 (hp1.trans hp2) (by simpa using hbe) (by simp; omega)
        (by omega) (by simp)))
    (fun r w s2 H3 hp3 ⟨h1, h2⟩ => ?_)
  rcases r with _ | ⟨fvs, acc, r⟩
  · have hw0 := h1 rfl; subst hw0
    refine specR_ifI _ 1 (by simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
      (fun h => absurd h (by decide))
    dsimp only
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H3, hp1.trans (hp2.trans hp3), sr_of_eq ht.sr rfl rfl rfl rfl,
      fun _ => rfl, fun rows hr => by cases hr⟩)
  obtain ⟨ob, oa, hw, hob, hob1, hba, hasz⟩ := h2 fvs acc r rfl
  subst hw
  refine specR_atEntry fun t ht => ?_
  have hobN : ob < C.HN := by
    obtain ⟨H0, hp0, ha0⟩ := ht.sr.heap
    have hl := (List.getElem?_eq_some_iff.mp hob).1
    have := ha0.len; have := hp0.length_le
    show ob < C.HN
    simp only [ctxH] at *; omega
  have hne := ExSP.cellA_ne0 C hok ob hobN
  refine specR_ifI _ 0 (by simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne) (fun h => absurd rfl h)
    (fun _ => ?_)
  dsimp only
  refine UD.specR_heapLoadI' (C := ctxH C H3) gwA (vv gwO) ob (cellA C oa) hob (by decide) (by simp; rfl) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H3) gwR (.op .add [vv gwO, .const 8]) (ob + 1) (Enc.idxW r) hob1 (by decide)
    (by simp [sev]; exact cellA_add8 C ob) ?_
  unfold projGuardRowsAt
  dsimp only
  refine specR_callNIH (C := ctxH C H3) gwF fPf pfParams [vv gwI, .const 0, vv gwR] pfBody
    [BitVec.ofNat 64 i, BitVec.ofNat 64 0, Enc.idxW r] (by decide) rfl (by decide) hc.gq.pf.self
    ⟨by simp +decide [Env.get, gwParams, ctxEnv], rfl, by simp, trivial⟩ (UD.PostO (ctxH C H3)) (fun a w _ _ => w = optW a)
    (fun a w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu pfParams _ rfl hlk)
      (pf_spec C hok hc.gq.pf i 0 r H3 s2 (hp1.trans (hp2.trans hp3)) (by omega)))
    (fun f w s3 H4 hp4 hw => ?_)
  subst hw
  have hba4 := blkAt_mono hba hp4
  obtain ⟨hlo4, hlv4⟩ := blkAt_get0 hba4
  have hla : (ctxH C H4).H[oa]? = some (BitVec.ofNat 64 acc.size) := by
    show H4[oa]? = _; rw [List.getElem?_eq_getElem hlo4, hlv4]; simp
  rcases f with _ | dom
  · refine specR_ifI _ 0 (by simp [sev, optW, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h)
      (fun _ => ?_)
    dsimp only
    refine UD.specR_heapLoadI' (C := ctxH C H4) gwLa (vv gwA) oa _ hla (by decide) (by simp; rfl) ?_
    simp only [instantiateListFast, List.size_toArray]
    refine ILP.callE_spec (C := ctxH C H4) gwR2 ExQ.fIrr ExQ.irrParams
      [vv gwA, .const 0, vv gwLa, .const (BitVec.ofNat 64 coreWalkFuel), vv gwR, .const 0] (ExQ.irrBody C)
      [cellA C oa, BitVec.ofNat 64 0, BitVec.ofNat 64 acc.size, BitVec.ofNat 64 coreWalkFuel, Enc.idxW r,
        BitVec.ofNat 64 0] (by decide) rfl (by decide) hc.op.irr
      ⟨by simp <;> rfl, rfl, by simp, rfl, by simp, rfl, trivial⟩
      (ExQ.irr_spec ra (ctxH C H4) (ctxOK_H hok H4) (codesQ_H hc.op.q H4) acc oa hba4 (by omega) s3
        coreWalkFuel 0 acc.size 0 r CV.coreWalkFuel_lt (by decide) (by omega) (by decide)) (fun r2 s4 => ?_)
    refine specR_emptyBlk (C0 := C) hok (H := H4) gwE2 (by decide) (fun H5 oe2 hp5 hbe2 => ?_)
    refine specR_congr (m' := projGuardRowsGo i tbl.numParams r2 ([] : List (Nat × EIdx)).toArray >>= fun r => pure r)
      (by simp) ?_
    refine specR_callNIH (C := ctxH C H5) gwQ fGq gqParams [vv gwI, vv gwNp, vv gwR2, vv gwE2] gqBody
      [BitVec.ofNat 64 i, BitVec.ofNat 64 tbl.numParams, Enc.idxW r2, cellA C oe2] (by decide) rfl (by decide)
      hc.gq.self ⟨by simp +decide [Env.get, gwParams, ctxEnv], by simp +decide [Env.get, gwParams, ctxEnv], by simp, by simp <;> rfl, trivial⟩
      (PostRows (ctxH C H5)) (fun r w _ H' => (r = none → w = 0) ∧ ∀ rows, r = some rows → ∃ ob, w = cellA C ob ∧
          BlkAt H' ob (rowsW rows.toList) ∧ (∀ p ∈ rows.toList, p.1 < 2 ^ 63) ∧ rows.size < 2 ^ 58)
      (fun r w s' st ⟨H', hp', hsr, h1, h2⟩ => ⟨H', hp', ⟨h1, h2⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu gqParams _ rfl hlk)
        (gq_spec ra C hok hc.gq i tbl.numParams r2 [] oe2 H5 s4 (hp1.trans (hp2.trans (hp3.trans (hp4.trans hp5))))
          hbe2 (by omega) (by simp; omega) (by simp)))
      (fun rr w s5 H6 hp6 ⟨h1, h2⟩ => ?_)
    exact specR_returnI _ w (by simp) (fun t ht => ⟨H6, hp1.trans (hp2.trans (hp3.trans (hp4.trans (hp5.trans hp6)))),
      sr_of_eq ht.sr rfl rfl rfl rfl, h1, h2⟩)
  · refine specR_ifI _ 1 (by simp [sev, optW, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact idxW_add_one_ne dom)
      (fun _ => ?_) (fun h => absurd h (by decide))
    dsimp only
    refine specR_assignI gwDm _ (Enc.idxW dom) (by decide) (by simp [sev, optW, optWG]; exact BitVec.add_sub_cancel _ _) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H4) gwLa (vv gwA) oa _ hla (by decide) (by simp; rfl) ?_
    simp only [instantiateListFast, List.size_toArray]
    refine ILP.callE_spec (C := ctxH C H4) gwD ExQ.fIrr ExQ.irrParams
      [vv gwA, .const 0, vv gwLa, .const (BitVec.ofNat 64 coreWalkFuel), vv gwDm, vv gwI] (ExQ.irrBody C)
      [cellA C oa, BitVec.ofNat 64 0, BitVec.ofNat 64 acc.size, BitVec.ofNat 64 coreWalkFuel, Enc.idxW dom,
        BitVec.ofNat 64 i] (by decide) rfl (by decide) hc.op.irr
      ⟨by simp <;> rfl, rfl, by simp, rfl, by simp, by simp +decide [Env.get, gwParams, ctxEnv], trivial⟩
      (ExQ.irr_spec ra (ctxH C H4) (ctxOK_H hok H4) (codesQ_H hc.op.q H4) acc oa hba4 (by omega) s3
        coreWalkFuel 0 acc.size i dom CV.coreWalkFuel_lt (by decide) (by omega) (by omega)) (fun d s4 => ?_)
    refine specR_emptyBlk (C0 := C) hok (H := H4) gwE1 (by decide) (fun H5 oe1 hp5 hbe1 => ?_)
    refine specR_assignI gwX _ (BitVec.ofNat 64 (tbl.numParams + i)) (by decide)
      (by simp +decide [sev, Env.get, gwParams, ctxEnv]; exact BitVec.ofNat_add_ofNat ..) ?_
    refine ExPre.specR_callApp (C := ctxH C H5) (ctxOK_H hok H5) hc.op.app gwB1 (vv gwE1) (vv gwX) oe1 []
      (BitVec.ofNat 64 (tbl.numParams + i)) (by decide) hbe1 (by simp <;> rfl) (by simp) (fun H6 o6 hp6 hb6 => ?_)
    refine ExPre.specR_callApp (C := ctxH C H6) (ctxOK_H hok H6) hc.op.app gwB2 (vv gwB1) (vv gwD) o6
      [BitVec.ofNat 64 (tbl.numParams + i)] (Enc.idxW d) (by decide) (show BlkAt H6 o6 [_] by simpa using hb6) (by simp <;> rfl) (by simp)
      (fun H7 o7 hp7 hb7 => ?_)
    exact specR_returnI _ (cellA C o7) (by simp; rfl) (fun t ht => ⟨H7,
      hp1.trans (hp2.trans (hp3.trans (hp4.trans (hp5.trans (hp6.trans hp7))))), sr_of_eq ht.sr rfl rfl rfl rfl,
      (fun h => by cases h), fun rows hr => by
        cases hr; exact ⟨o7, rfl, by simpa [rowsW] using hb7, by simp; omega, by simp⟩⟩)

end

end ConPanqueque.T.WC
