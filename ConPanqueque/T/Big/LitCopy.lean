import ConPanqueque.T.Big.Cmp
import ConPanqueque.T.Core.ConstVal
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# A literal's limbs into the value heap

The bignum arithmetic works heap block to heap block. `litToHeap(h)` copies the limbs of the literal at `h`
into a fresh block. The handle is viewed once; the row's key words stay memory facts across the loop's heap
stores (`step_heapStoreKI`) because the key lies below the value heap: `litCore` checks `rp + 8·rn ≤ HB` at run
time (the store bands sit below the heap in the layout, so the check passes; a failing check hangs).
-/

namespace ConPanqueque.T.Big

open ConPanqueque.T ConPanqueque.T.Ex
open ConPanqueque.V.Enc

def cH := ofString "ch"
def cLn := ofString "cln"
def cO := ofString "co"
def cQ := ofString "cq"
def cK := ofString "ck"
def cX := ofString "cx"
def cI := ofString "ci"

@[simp] theorem cH_ne_cLn : cH ≠ cLn := by decide
@[simp] theorem cH_ne_cO : cH ≠ cO := by decide
@[simp] theorem cH_ne_cQ : cH ≠ cQ := by decide
@[simp] theorem cH_ne_cK : cH ≠ cK := by decide
@[simp] theorem cH_ne_cX : cH ≠ cX := by decide
@[simp] theorem cH_ne_cI : cH ≠ cI := by decide
@[simp] theorem cLn_ne_cH : cLn ≠ cH := by decide
@[simp] theorem cLn_ne_cO : cLn ≠ cO := by decide
@[simp] theorem cLn_ne_cQ : cLn ≠ cQ := by decide
@[simp] theorem cLn_ne_cK : cLn ≠ cK := by decide
@[simp] theorem cLn_ne_cX : cLn ≠ cX := by decide
@[simp] theorem cLn_ne_cI : cLn ≠ cI := by decide
@[simp] theorem cO_ne_cH : cO ≠ cH := by decide
@[simp] theorem cO_ne_cLn : cO ≠ cLn := by decide
@[simp] theorem cO_ne_cQ : cO ≠ cQ := by decide
@[simp] theorem cO_ne_cK : cO ≠ cK := by decide
@[simp] theorem cO_ne_cX : cO ≠ cX := by decide
@[simp] theorem cO_ne_cI : cO ≠ cI := by decide
@[simp] theorem cQ_ne_cH : cQ ≠ cH := by decide
@[simp] theorem cQ_ne_cLn : cQ ≠ cLn := by decide
@[simp] theorem cQ_ne_cO : cQ ≠ cO := by decide
@[simp] theorem cQ_ne_cK : cQ ≠ cK := by decide
@[simp] theorem cQ_ne_cX : cQ ≠ cX := by decide
@[simp] theorem cQ_ne_cI : cQ ≠ cI := by decide
@[simp] theorem cK_ne_cH : cK ≠ cH := by decide
@[simp] theorem cK_ne_cLn : cK ≠ cLn := by decide
@[simp] theorem cK_ne_cO : cK ≠ cO := by decide
@[simp] theorem cK_ne_cQ : cK ≠ cQ := by decide
@[simp] theorem cK_ne_cX : cK ≠ cX := by decide
@[simp] theorem cK_ne_cI : cK ≠ cI := by decide
@[simp] theorem cX_ne_cH : cX ≠ cH := by decide
@[simp] theorem cX_ne_cLn : cX ≠ cLn := by decide
@[simp] theorem cX_ne_cO : cX ≠ cO := by decide
@[simp] theorem cX_ne_cQ : cX ≠ cQ := by decide
@[simp] theorem cX_ne_cK : cX ≠ cK := by decide
@[simp] theorem cX_ne_cI : cX ≠ cI := by decide
@[simp] theorem cI_ne_cH : cI ≠ cH := by decide
@[simp] theorem cI_ne_cLn : cI ≠ cLn := by decide
@[simp] theorem cI_ne_cO : cI ≠ cO := by decide
@[simp] theorem cI_ne_cQ : cI ≠ cQ := by decide
@[simp] theorem cI_ne_cK : cI ≠ cK := by decide
@[simp] theorem cI_ne_cX : cI ≠ cX := by decide
@[simp] theorem cH_ne_lFl : cH ≠ lFl := by decide
@[simp] theorem lFl_ne_cH : lFl ≠ cH := by decide
@[simp] theorem cH_ne_lDh : cH ≠ lDh := by decide
@[simp] theorem lDh_ne_cH : lDh ≠ cH := by decide
@[simp] theorem cH_ne_lDt : cH ≠ lDt := by decide
@[simp] theorem lDt_ne_cH : lDt ≠ cH := by decide
@[simp] theorem cH_ne_lDg : cH ≠ lDg := by decide
@[simp] theorem lDg_ne_cH : lDg ≠ cH := by decide
@[simp] theorem cH_ne_lDi : cH ≠ lDi := by decide
@[simp] theorem lDi_ne_cH : lDi ≠ cH := by decide
@[simp] theorem cH_ne_lRp : cH ≠ lRp := by decide
@[simp] theorem lRp_ne_cH : lRp ≠ cH := by decide
@[simp] theorem cH_ne_lRn : cH ≠ lRn := by decide
@[simp] theorem lRn_ne_cH : lRn ≠ cH := by decide
@[simp] theorem cH_ne_lFle : cH ≠ lFle := by decide
@[simp] theorem lFle_ne_cH : lFle ≠ cH := by decide
@[simp] theorem cH_ne_lDir : cH ≠ lDir := by decide
@[simp] theorem lDir_ne_cH : lDir ≠ cH := by decide
@[simp] theorem cH_ne_lFln : cH ≠ lFln := by decide
@[simp] theorem lFln_ne_cH : lFln ≠ cH := by decide
@[simp] theorem cH_ne_lFll : cH ≠ lFll := by decide
@[simp] theorem lFll_ne_cH : lFll ≠ cH := by decide
@[simp] theorem cH_ne_lFls : cH ≠ lFls := by decide
@[simp] theorem lFls_ne_cH : lFls ≠ cH := by decide
@[simp] theorem cH_ne_lKb : cH ≠ lKb := by decide
@[simp] theorem lKb_ne_cH : lKb ≠ cH := by decide
@[simp] theorem cLn_ne_lFl : cLn ≠ lFl := by decide
@[simp] theorem lFl_ne_cLn : lFl ≠ cLn := by decide
@[simp] theorem cLn_ne_lDh : cLn ≠ lDh := by decide
@[simp] theorem lDh_ne_cLn : lDh ≠ cLn := by decide
@[simp] theorem cLn_ne_lDt : cLn ≠ lDt := by decide
@[simp] theorem lDt_ne_cLn : lDt ≠ cLn := by decide
@[simp] theorem cLn_ne_lDg : cLn ≠ lDg := by decide
@[simp] theorem lDg_ne_cLn : lDg ≠ cLn := by decide
@[simp] theorem cLn_ne_lDi : cLn ≠ lDi := by decide
@[simp] theorem lDi_ne_cLn : lDi ≠ cLn := by decide
@[simp] theorem cLn_ne_lRp : cLn ≠ lRp := by decide
@[simp] theorem lRp_ne_cLn : lRp ≠ cLn := by decide
@[simp] theorem cLn_ne_lRn : cLn ≠ lRn := by decide
@[simp] theorem lRn_ne_cLn : lRn ≠ cLn := by decide
@[simp] theorem cLn_ne_lFle : cLn ≠ lFle := by decide
@[simp] theorem lFle_ne_cLn : lFle ≠ cLn := by decide
@[simp] theorem cLn_ne_lDir : cLn ≠ lDir := by decide
@[simp] theorem lDir_ne_cLn : lDir ≠ cLn := by decide
@[simp] theorem cLn_ne_lFln : cLn ≠ lFln := by decide
@[simp] theorem lFln_ne_cLn : lFln ≠ cLn := by decide
@[simp] theorem cLn_ne_lFll : cLn ≠ lFll := by decide
@[simp] theorem lFll_ne_cLn : lFll ≠ cLn := by decide
@[simp] theorem cLn_ne_lFls : cLn ≠ lFls := by decide
@[simp] theorem lFls_ne_cLn : lFls ≠ cLn := by decide
@[simp] theorem cLn_ne_lKb : cLn ≠ lKb := by decide
@[simp] theorem lKb_ne_cLn : lKb ≠ cLn := by decide
@[simp] theorem cO_ne_lFl : cO ≠ lFl := by decide
@[simp] theorem lFl_ne_cO : lFl ≠ cO := by decide
@[simp] theorem cO_ne_lDh : cO ≠ lDh := by decide
@[simp] theorem lDh_ne_cO : lDh ≠ cO := by decide
@[simp] theorem cO_ne_lDt : cO ≠ lDt := by decide
@[simp] theorem lDt_ne_cO : lDt ≠ cO := by decide
@[simp] theorem cO_ne_lDg : cO ≠ lDg := by decide
@[simp] theorem lDg_ne_cO : lDg ≠ cO := by decide
@[simp] theorem cO_ne_lDi : cO ≠ lDi := by decide
@[simp] theorem lDi_ne_cO : lDi ≠ cO := by decide
@[simp] theorem cO_ne_lRp : cO ≠ lRp := by decide
@[simp] theorem lRp_ne_cO : lRp ≠ cO := by decide
@[simp] theorem cO_ne_lRn : cO ≠ lRn := by decide
@[simp] theorem lRn_ne_cO : lRn ≠ cO := by decide
@[simp] theorem cO_ne_lFle : cO ≠ lFle := by decide
@[simp] theorem lFle_ne_cO : lFle ≠ cO := by decide
@[simp] theorem cO_ne_lDir : cO ≠ lDir := by decide
@[simp] theorem lDir_ne_cO : lDir ≠ cO := by decide
@[simp] theorem cO_ne_lFln : cO ≠ lFln := by decide
@[simp] theorem lFln_ne_cO : lFln ≠ cO := by decide
@[simp] theorem cO_ne_lFll : cO ≠ lFll := by decide
@[simp] theorem lFll_ne_cO : lFll ≠ cO := by decide
@[simp] theorem cO_ne_lFls : cO ≠ lFls := by decide
@[simp] theorem lFls_ne_cO : lFls ≠ cO := by decide
@[simp] theorem cO_ne_lKb : cO ≠ lKb := by decide
@[simp] theorem lKb_ne_cO : lKb ≠ cO := by decide
@[simp] theorem cQ_ne_lFl : cQ ≠ lFl := by decide
@[simp] theorem lFl_ne_cQ : lFl ≠ cQ := by decide
@[simp] theorem cQ_ne_lDh : cQ ≠ lDh := by decide
@[simp] theorem lDh_ne_cQ : lDh ≠ cQ := by decide
@[simp] theorem cQ_ne_lDt : cQ ≠ lDt := by decide
@[simp] theorem lDt_ne_cQ : lDt ≠ cQ := by decide
@[simp] theorem cQ_ne_lDg : cQ ≠ lDg := by decide
@[simp] theorem lDg_ne_cQ : lDg ≠ cQ := by decide
@[simp] theorem cQ_ne_lDi : cQ ≠ lDi := by decide
@[simp] theorem lDi_ne_cQ : lDi ≠ cQ := by decide
@[simp] theorem cQ_ne_lRp : cQ ≠ lRp := by decide
@[simp] theorem lRp_ne_cQ : lRp ≠ cQ := by decide
@[simp] theorem cQ_ne_lRn : cQ ≠ lRn := by decide
@[simp] theorem lRn_ne_cQ : lRn ≠ cQ := by decide
@[simp] theorem cQ_ne_lFle : cQ ≠ lFle := by decide
@[simp] theorem lFle_ne_cQ : lFle ≠ cQ := by decide
@[simp] theorem cQ_ne_lDir : cQ ≠ lDir := by decide
@[simp] theorem lDir_ne_cQ : lDir ≠ cQ := by decide
@[simp] theorem cQ_ne_lFln : cQ ≠ lFln := by decide
@[simp] theorem lFln_ne_cQ : lFln ≠ cQ := by decide
@[simp] theorem cQ_ne_lFll : cQ ≠ lFll := by decide
@[simp] theorem lFll_ne_cQ : lFll ≠ cQ := by decide
@[simp] theorem cQ_ne_lFls : cQ ≠ lFls := by decide
@[simp] theorem lFls_ne_cQ : lFls ≠ cQ := by decide
@[simp] theorem cQ_ne_lKb : cQ ≠ lKb := by decide
@[simp] theorem lKb_ne_cQ : lKb ≠ cQ := by decide
@[simp] theorem cK_ne_lFl : cK ≠ lFl := by decide
@[simp] theorem lFl_ne_cK : lFl ≠ cK := by decide
@[simp] theorem cK_ne_lDh : cK ≠ lDh := by decide
@[simp] theorem lDh_ne_cK : lDh ≠ cK := by decide
@[simp] theorem cK_ne_lDt : cK ≠ lDt := by decide
@[simp] theorem lDt_ne_cK : lDt ≠ cK := by decide
@[simp] theorem cK_ne_lDg : cK ≠ lDg := by decide
@[simp] theorem lDg_ne_cK : lDg ≠ cK := by decide
@[simp] theorem cK_ne_lDi : cK ≠ lDi := by decide
@[simp] theorem lDi_ne_cK : lDi ≠ cK := by decide
@[simp] theorem cK_ne_lRp : cK ≠ lRp := by decide
@[simp] theorem lRp_ne_cK : lRp ≠ cK := by decide
@[simp] theorem cK_ne_lRn : cK ≠ lRn := by decide
@[simp] theorem lRn_ne_cK : lRn ≠ cK := by decide
@[simp] theorem cK_ne_lFle : cK ≠ lFle := by decide
@[simp] theorem lFle_ne_cK : lFle ≠ cK := by decide
@[simp] theorem cK_ne_lDir : cK ≠ lDir := by decide
@[simp] theorem lDir_ne_cK : lDir ≠ cK := by decide
@[simp] theorem cK_ne_lFln : cK ≠ lFln := by decide
@[simp] theorem lFln_ne_cK : lFln ≠ cK := by decide
@[simp] theorem cK_ne_lFll : cK ≠ lFll := by decide
@[simp] theorem lFll_ne_cK : lFll ≠ cK := by decide
@[simp] theorem cK_ne_lFls : cK ≠ lFls := by decide
@[simp] theorem lFls_ne_cK : lFls ≠ cK := by decide
@[simp] theorem cK_ne_lKb : cK ≠ lKb := by decide
@[simp] theorem lKb_ne_cK : lKb ≠ cK := by decide
@[simp] theorem cX_ne_lFl : cX ≠ lFl := by decide
@[simp] theorem lFl_ne_cX : lFl ≠ cX := by decide
@[simp] theorem cX_ne_lDh : cX ≠ lDh := by decide
@[simp] theorem lDh_ne_cX : lDh ≠ cX := by decide
@[simp] theorem cX_ne_lDt : cX ≠ lDt := by decide
@[simp] theorem lDt_ne_cX : lDt ≠ cX := by decide
@[simp] theorem cX_ne_lDg : cX ≠ lDg := by decide
@[simp] theorem lDg_ne_cX : lDg ≠ cX := by decide
@[simp] theorem cX_ne_lDi : cX ≠ lDi := by decide
@[simp] theorem lDi_ne_cX : lDi ≠ cX := by decide
@[simp] theorem cX_ne_lRp : cX ≠ lRp := by decide
@[simp] theorem lRp_ne_cX : lRp ≠ cX := by decide
@[simp] theorem cX_ne_lRn : cX ≠ lRn := by decide
@[simp] theorem lRn_ne_cX : lRn ≠ cX := by decide
@[simp] theorem cX_ne_lFle : cX ≠ lFle := by decide
@[simp] theorem lFle_ne_cX : lFle ≠ cX := by decide
@[simp] theorem cX_ne_lDir : cX ≠ lDir := by decide
@[simp] theorem lDir_ne_cX : lDir ≠ cX := by decide
@[simp] theorem cX_ne_lFln : cX ≠ lFln := by decide
@[simp] theorem lFln_ne_cX : lFln ≠ cX := by decide
@[simp] theorem cX_ne_lFll : cX ≠ lFll := by decide
@[simp] theorem lFll_ne_cX : lFll ≠ cX := by decide
@[simp] theorem cX_ne_lFls : cX ≠ lFls := by decide
@[simp] theorem lFls_ne_cX : lFls ≠ cX := by decide
@[simp] theorem cX_ne_lKb : cX ≠ lKb := by decide
@[simp] theorem lKb_ne_cX : lKb ≠ cX := by decide
@[simp] theorem cI_ne_lFl : cI ≠ lFl := by decide
@[simp] theorem lFl_ne_cI : lFl ≠ cI := by decide
@[simp] theorem cI_ne_lDh : cI ≠ lDh := by decide
@[simp] theorem lDh_ne_cI : lDh ≠ cI := by decide
@[simp] theorem cI_ne_lDt : cI ≠ lDt := by decide
@[simp] theorem lDt_ne_cI : lDt ≠ cI := by decide
@[simp] theorem cI_ne_lDg : cI ≠ lDg := by decide
@[simp] theorem lDg_ne_cI : lDg ≠ cI := by decide
@[simp] theorem cI_ne_lDi : cI ≠ lDi := by decide
@[simp] theorem lDi_ne_cI : lDi ≠ cI := by decide
@[simp] theorem cI_ne_lRp : cI ≠ lRp := by decide
@[simp] theorem lRp_ne_cI : lRp ≠ cI := by decide
@[simp] theorem cI_ne_lRn : cI ≠ lRn := by decide
@[simp] theorem lRn_ne_cI : lRn ≠ cI := by decide
@[simp] theorem cI_ne_lFle : cI ≠ lFle := by decide
@[simp] theorem lFle_ne_cI : lFle ≠ cI := by decide
@[simp] theorem cI_ne_lDir : cI ≠ lDir := by decide
@[simp] theorem lDir_ne_cI : lDir ≠ cI := by decide
@[simp] theorem cI_ne_lFln : cI ≠ lFln := by decide
@[simp] theorem lFln_ne_cI : lFln ≠ cI := by decide
@[simp] theorem cI_ne_lFll : cI ≠ lFll := by decide
@[simp] theorem lFll_ne_cI : lFll ≠ cI := by decide
@[simp] theorem cI_ne_lFls : cI ≠ lFls := by decide
@[simp] theorem lFls_ne_cI : lFls ≠ cI := by decide
@[simp] theorem cI_ne_lKb : cI ≠ lKb := by decide
@[simp] theorem lKb_ne_cI : lKb ≠ cI := by decide

@[simp] theorem lFl_ne_lDh' : lFl ≠ lDh := by decide
@[simp] theorem lFl_ne_lDt' : lFl ≠ lDt := by decide
@[simp] theorem lFl_ne_lDg' : lFl ≠ lDg := by decide
@[simp] theorem lFl_ne_lDi' : lFl ≠ lDi := by decide
@[simp] theorem lFl_ne_lRp' : lFl ≠ lRp := by decide
@[simp] theorem lFl_ne_lRn' : lFl ≠ lRn := by decide
@[simp] theorem lFl_ne_lFle' : lFl ≠ lFle := by decide
@[simp] theorem lFl_ne_lDir' : lFl ≠ lDir := by decide
@[simp] theorem lFl_ne_lFln' : lFl ≠ lFln := by decide
@[simp] theorem lFl_ne_lFll' : lFl ≠ lFll := by decide
@[simp] theorem lFl_ne_lFls' : lFl ≠ lFls := by decide
@[simp] theorem lFl_ne_lKb' : lFl ≠ lKb := by decide
@[simp] theorem lDh_ne_lFl' : lDh ≠ lFl := by decide
@[simp] theorem lDh_ne_lDt' : lDh ≠ lDt := by decide
@[simp] theorem lDh_ne_lDg' : lDh ≠ lDg := by decide
@[simp] theorem lDh_ne_lDi' : lDh ≠ lDi := by decide
@[simp] theorem lDh_ne_lRp' : lDh ≠ lRp := by decide
@[simp] theorem lDh_ne_lRn' : lDh ≠ lRn := by decide
@[simp] theorem lDh_ne_lFle' : lDh ≠ lFle := by decide
@[simp] theorem lDh_ne_lDir' : lDh ≠ lDir := by decide
@[simp] theorem lDh_ne_lFln' : lDh ≠ lFln := by decide
@[simp] theorem lDh_ne_lFll' : lDh ≠ lFll := by decide
@[simp] theorem lDh_ne_lFls' : lDh ≠ lFls := by decide
@[simp] theorem lDh_ne_lKb' : lDh ≠ lKb := by decide
@[simp] theorem lDt_ne_lFl' : lDt ≠ lFl := by decide
@[simp] theorem lDt_ne_lDh' : lDt ≠ lDh := by decide
@[simp] theorem lDt_ne_lDg' : lDt ≠ lDg := by decide
@[simp] theorem lDt_ne_lDi' : lDt ≠ lDi := by decide
@[simp] theorem lDt_ne_lRp' : lDt ≠ lRp := by decide
@[simp] theorem lDt_ne_lRn' : lDt ≠ lRn := by decide
@[simp] theorem lDt_ne_lFle' : lDt ≠ lFle := by decide
@[simp] theorem lDt_ne_lDir' : lDt ≠ lDir := by decide
@[simp] theorem lDt_ne_lFln' : lDt ≠ lFln := by decide
@[simp] theorem lDt_ne_lFll' : lDt ≠ lFll := by decide
@[simp] theorem lDt_ne_lFls' : lDt ≠ lFls := by decide
@[simp] theorem lDt_ne_lKb' : lDt ≠ lKb := by decide
@[simp] theorem lDg_ne_lFl' : lDg ≠ lFl := by decide
@[simp] theorem lDg_ne_lDh' : lDg ≠ lDh := by decide
@[simp] theorem lDg_ne_lDt' : lDg ≠ lDt := by decide
@[simp] theorem lDg_ne_lDi' : lDg ≠ lDi := by decide
@[simp] theorem lDg_ne_lRp' : lDg ≠ lRp := by decide
@[simp] theorem lDg_ne_lRn' : lDg ≠ lRn := by decide
@[simp] theorem lDg_ne_lFle' : lDg ≠ lFle := by decide
@[simp] theorem lDg_ne_lDir' : lDg ≠ lDir := by decide
@[simp] theorem lDg_ne_lFln' : lDg ≠ lFln := by decide
@[simp] theorem lDg_ne_lFll' : lDg ≠ lFll := by decide
@[simp] theorem lDg_ne_lFls' : lDg ≠ lFls := by decide
@[simp] theorem lDg_ne_lKb' : lDg ≠ lKb := by decide
@[simp] theorem lDi_ne_lFl' : lDi ≠ lFl := by decide
@[simp] theorem lDi_ne_lDh' : lDi ≠ lDh := by decide
@[simp] theorem lDi_ne_lDt' : lDi ≠ lDt := by decide
@[simp] theorem lDi_ne_lDg' : lDi ≠ lDg := by decide
@[simp] theorem lDi_ne_lRp' : lDi ≠ lRp := by decide
@[simp] theorem lDi_ne_lRn' : lDi ≠ lRn := by decide
@[simp] theorem lDi_ne_lFle' : lDi ≠ lFle := by decide
@[simp] theorem lDi_ne_lDir' : lDi ≠ lDir := by decide
@[simp] theorem lDi_ne_lFln' : lDi ≠ lFln := by decide
@[simp] theorem lDi_ne_lFll' : lDi ≠ lFll := by decide
@[simp] theorem lDi_ne_lFls' : lDi ≠ lFls := by decide
@[simp] theorem lDi_ne_lKb' : lDi ≠ lKb := by decide
@[simp] theorem lRp_ne_lFl' : lRp ≠ lFl := by decide
@[simp] theorem lRp_ne_lDh' : lRp ≠ lDh := by decide
@[simp] theorem lRp_ne_lDt' : lRp ≠ lDt := by decide
@[simp] theorem lRp_ne_lDg' : lRp ≠ lDg := by decide
@[simp] theorem lRp_ne_lDi' : lRp ≠ lDi := by decide
@[simp] theorem lRp_ne_lRn' : lRp ≠ lRn := by decide
@[simp] theorem lRp_ne_lFle' : lRp ≠ lFle := by decide
@[simp] theorem lRp_ne_lDir' : lRp ≠ lDir := by decide
@[simp] theorem lRp_ne_lFln' : lRp ≠ lFln := by decide
@[simp] theorem lRp_ne_lFll' : lRp ≠ lFll := by decide
@[simp] theorem lRp_ne_lFls' : lRp ≠ lFls := by decide
@[simp] theorem lRp_ne_lKb' : lRp ≠ lKb := by decide
@[simp] theorem lRn_ne_lFl' : lRn ≠ lFl := by decide
@[simp] theorem lRn_ne_lDh' : lRn ≠ lDh := by decide
@[simp] theorem lRn_ne_lDt' : lRn ≠ lDt := by decide
@[simp] theorem lRn_ne_lDg' : lRn ≠ lDg := by decide
@[simp] theorem lRn_ne_lDi' : lRn ≠ lDi := by decide
@[simp] theorem lRn_ne_lRp' : lRn ≠ lRp := by decide
@[simp] theorem lRn_ne_lFle' : lRn ≠ lFle := by decide
@[simp] theorem lRn_ne_lDir' : lRn ≠ lDir := by decide
@[simp] theorem lRn_ne_lFln' : lRn ≠ lFln := by decide
@[simp] theorem lRn_ne_lFll' : lRn ≠ lFll := by decide
@[simp] theorem lRn_ne_lFls' : lRn ≠ lFls := by decide
@[simp] theorem lRn_ne_lKb' : lRn ≠ lKb := by decide
@[simp] theorem lFle_ne_lFl' : lFle ≠ lFl := by decide
@[simp] theorem lFle_ne_lDh' : lFle ≠ lDh := by decide
@[simp] theorem lFle_ne_lDt' : lFle ≠ lDt := by decide
@[simp] theorem lFle_ne_lDg' : lFle ≠ lDg := by decide
@[simp] theorem lFle_ne_lDi' : lFle ≠ lDi := by decide
@[simp] theorem lFle_ne_lRp' : lFle ≠ lRp := by decide
@[simp] theorem lFle_ne_lRn' : lFle ≠ lRn := by decide
@[simp] theorem lFle_ne_lDir' : lFle ≠ lDir := by decide
@[simp] theorem lFle_ne_lFln' : lFle ≠ lFln := by decide
@[simp] theorem lFle_ne_lFll' : lFle ≠ lFll := by decide
@[simp] theorem lFle_ne_lFls' : lFle ≠ lFls := by decide
@[simp] theorem lFle_ne_lKb' : lFle ≠ lKb := by decide
@[simp] theorem lDir_ne_lFl' : lDir ≠ lFl := by decide
@[simp] theorem lDir_ne_lDh' : lDir ≠ lDh := by decide
@[simp] theorem lDir_ne_lDt' : lDir ≠ lDt := by decide
@[simp] theorem lDir_ne_lDg' : lDir ≠ lDg := by decide
@[simp] theorem lDir_ne_lDi' : lDir ≠ lDi := by decide
@[simp] theorem lDir_ne_lRp' : lDir ≠ lRp := by decide
@[simp] theorem lDir_ne_lRn' : lDir ≠ lRn := by decide
@[simp] theorem lDir_ne_lFle' : lDir ≠ lFle := by decide
@[simp] theorem lDir_ne_lFln' : lDir ≠ lFln := by decide
@[simp] theorem lDir_ne_lFll' : lDir ≠ lFll := by decide
@[simp] theorem lDir_ne_lFls' : lDir ≠ lFls := by decide
@[simp] theorem lDir_ne_lKb' : lDir ≠ lKb := by decide
@[simp] theorem lFln_ne_lFl' : lFln ≠ lFl := by decide
@[simp] theorem lFln_ne_lDh' : lFln ≠ lDh := by decide
@[simp] theorem lFln_ne_lDt' : lFln ≠ lDt := by decide
@[simp] theorem lFln_ne_lDg' : lFln ≠ lDg := by decide
@[simp] theorem lFln_ne_lDi' : lFln ≠ lDi := by decide
@[simp] theorem lFln_ne_lRp' : lFln ≠ lRp := by decide
@[simp] theorem lFln_ne_lRn' : lFln ≠ lRn := by decide
@[simp] theorem lFln_ne_lFle' : lFln ≠ lFle := by decide
@[simp] theorem lFln_ne_lDir' : lFln ≠ lDir := by decide
@[simp] theorem lFln_ne_lFll' : lFln ≠ lFll := by decide
@[simp] theorem lFln_ne_lFls' : lFln ≠ lFls := by decide
@[simp] theorem lFln_ne_lKb' : lFln ≠ lKb := by decide
@[simp] theorem lFll_ne_lFl' : lFll ≠ lFl := by decide
@[simp] theorem lFll_ne_lDh' : lFll ≠ lDh := by decide
@[simp] theorem lFll_ne_lDt' : lFll ≠ lDt := by decide
@[simp] theorem lFll_ne_lDg' : lFll ≠ lDg := by decide
@[simp] theorem lFll_ne_lDi' : lFll ≠ lDi := by decide
@[simp] theorem lFll_ne_lRp' : lFll ≠ lRp := by decide
@[simp] theorem lFll_ne_lRn' : lFll ≠ lRn := by decide
@[simp] theorem lFll_ne_lFle' : lFll ≠ lFle := by decide
@[simp] theorem lFll_ne_lDir' : lFll ≠ lDir := by decide
@[simp] theorem lFll_ne_lFln' : lFll ≠ lFln := by decide
@[simp] theorem lFll_ne_lFls' : lFll ≠ lFls := by decide
@[simp] theorem lFll_ne_lKb' : lFll ≠ lKb := by decide
@[simp] theorem lFls_ne_lFl' : lFls ≠ lFl := by decide
@[simp] theorem lFls_ne_lDh' : lFls ≠ lDh := by decide
@[simp] theorem lFls_ne_lDt' : lFls ≠ lDt := by decide
@[simp] theorem lFls_ne_lDg' : lFls ≠ lDg := by decide
@[simp] theorem lFls_ne_lDi' : lFls ≠ lDi := by decide
@[simp] theorem lFls_ne_lRp' : lFls ≠ lRp := by decide
@[simp] theorem lFls_ne_lRn' : lFls ≠ lRn := by decide
@[simp] theorem lFls_ne_lFle' : lFls ≠ lFle := by decide
@[simp] theorem lFls_ne_lDir' : lFls ≠ lDir := by decide
@[simp] theorem lFls_ne_lFln' : lFls ≠ lFln := by decide
@[simp] theorem lFls_ne_lFll' : lFls ≠ lFll := by decide
@[simp] theorem lFls_ne_lKb' : lFls ≠ lKb := by decide
@[simp] theorem lKb_ne_lFl' : lKb ≠ lFl := by decide
@[simp] theorem lKb_ne_lDh' : lKb ≠ lDh := by decide
@[simp] theorem lKb_ne_lDt' : lKb ≠ lDt := by decide
@[simp] theorem lKb_ne_lDg' : lKb ≠ lDg := by decide
@[simp] theorem lKb_ne_lDi' : lKb ≠ lDi := by decide
@[simp] theorem lKb_ne_lRp' : lKb ≠ lRp := by decide
@[simp] theorem lKb_ne_lRn' : lKb ≠ lRn := by decide
@[simp] theorem lKb_ne_lFle' : lKb ≠ lFle := by decide
@[simp] theorem lKb_ne_lDir' : lKb ≠ lDir := by decide
@[simp] theorem lKb_ne_lFln' : lKb ≠ lFln := by decide
@[simp] theorem lKb_ne_lFll' : lKb ≠ lFll := by decide
@[simp] theorem lKb_ne_lFls' : lKb ≠ lFls := by decide

def litLoop : ProgHOL 64 :=
  .while (.cmp .lower (vv cI) (vv cLn))
    (.seq (.assign .local cX (.load .one (.op .add [vv lRp, vv cK])))
    (.seq (.store (vv cQ) (vv cX))
    (.seq (.assign .local cQ (.op .add [vv cQ, .const 8]))
    (.seq (.assign .local cK (.op .add [vv cK, .const 8]))
    (.assign .local cI (.op .add [vv cI, .const 1]))))))

/-- After the view: the key's words `rp, rp + 8, …` lie below the heap base (`rp < HB` and `rn ≤ (HB - rp)/8`),
else hang. -/
def litBelow (C : Ctx) (rest : ProgHOL 64) : ProgHOL 64 :=
  .ite (.cmp .lower (vv lRp) (.const C.HB))
    (.ite (.cmp .lower (.shift .lsr (.op .sub [.const C.HB, vv lRp]) (.const 3)) (vv lRn)) hang rest)
    hang

def litCore (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv cH)) (.seq eViewP (litBelow C
  (.seq (.assign .local cLn (.op .sub [vv lRn, .const 1]))
  (allocP C cO (.panop .mul [.op .add [vv cLn, .const 1], .const 8])
  (.seq (.store (vv cO) (vv cLn))
  (.seq (.assign .local cQ (.op .add [vv cO, .const 8]))
  (.seq (.assign .local cK (.const 8)) (.seq (.assign .local cI (.const 0))
  (.seq litLoop (.return (vv cO))))))))))))

def litLocals : List MlS := [lFl, lDh, lDt, lDg, lDi, lRp, lRn, cLn, cO, cQ, cK, cX, cI]
def litBody (C : Ctx) : ProgHOL 64 := prologue litLocals (litCore C)

section
variable {σ : Type}

/-- The expression view as a step: afterwards the row's words are memory facts. -/
theorem step_eViewI {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} (h : EIdx) (v : ENodeView)
    (hv : s.store.view h = some v)
    (hdh : Γ.get lDh = some (Enc.idxW h)) (hfl : Γ.get lFl = some C.FLe) (hdir : Γ.get lDir = some C.L.DIR)
    (hD : lDt ∈ D ∧ lDg ∈ D ∧ lDi ∈ D ∧ lRp ∈ D ∧ lRn ∈ D) :
    Step (Inv (σ := σ) C s Γ M D) eViewP (fun t => ∃ P, Inv C s ((lRp, P) ::
      (lRn, BitVec.ofNat 64 (encEView v).length) :: (lDt, BitVec.ofNat 64 h.tier.toNat) ::
      (lDg, BitVec.ofNat 64 v.tagN) :: (lDi, BitVec.ofNat 64 h.idxNat) :: Γ) (wordsAt P (encEView v) ++ M) D t) := by
  intro t ht
  rcases eView_spec t C.L C.FLe s.store ht.sr.rep.e h (ht.env _ _ hdh) (ht.env _ _ hdir) (ht.env _ _ hfl)
      (ht.decl _ hD.1) (ht.decl _ hD.2.1) (ht.decl _ hD.2.2.1) (ht.decl _ hD.2.2.2.1) (ht.decl _ hD.2.2.2.2) with
    hs | ⟨v', hv', htg, hr⟩
  · exact Or.inl hs
  rw [hv] at hv'; cases hv'
  obtain ⟨hn, hm, hd, hc, hg, _, ⟨P, hrp, hW⟩, hrn, hsh, hdt, hdg, hdi, hfr⟩ := hr
  refine Or.inr ⟨hn, P, sr_of_eq ht.sr hm hd hg hc, fun y w hy => ?_, fun b w hb => ?_, fun y hy => ?_⟩
  · simp only [Env.get] at hy
    split at hy
    · rename_i e; subst e; simp at hy; subst hy; exact hrp
    split at hy
    · rename_i e; subst e; simp at hy; subst hy; exact hrn
    split at hy
    · rename_i e; subst e; simp at hy; subst hy; exact hdt
    split at hy
    · rename_i e; subst e; simp at hy; subst hy; rw [htg]; exact hdg
    split at hy
    · rename_i e; subst e; simp at hy; subst hy; exact hdi
    rename_i e1 e2 e3 e4 e5
    rw [hfr y e1 e2 e3 e4 e5]; exact ht.env y w hy
  · simp only [List.mem_append] at hb
    rcases hb with hb | hb
    · rw [hm, hd]; exact wordsAt_mem hW b w hb
    · rw [hm, hd]; exact ht.mem b w hb
  · by_cases e1 : y = lRp
    · subst e1; exact ⟨P, hrp⟩
    by_cases e2 : y = lRn
    · subst e2; exact ⟨_, hrn⟩
    by_cases e3 : y = lDt
    · subst e3; exact ⟨_, hdt⟩
    by_cases e4 : y = lDg
    · subst e4; exact ⟨_, hdg⟩
    by_cases e5 : y = lDi
    · subst e5; exact ⟨_, hdi⟩
    obtain ⟨w, hw⟩ := ht.decl y hy; exact ⟨w, by rw [hfr y e1 e2 e3 e4 e5]; exact hw⟩

theorem step_ex {α : Type} {P : α → PState σ → Prop} {c : ProgHOL 64} {Q : PState σ → Prop}
    (h : ∀ a, Step (P a) c Q) : Step (fun t => ∃ a, P a t) c Q := by
  intro t ⟨a, ht⟩; exact h a t ht

/-- The loop's environment after `i` limbs. -/
def litG (Γ0 : Env) (C : Ctx) (od i : Nat) : Env :=
  (cI, BitVec.ofNat 64 i) :: (cK, BitVec.ofNat 64 (8 * (i + 1))) :: (cQ, cellA C (od + 1 + i)) :: Γ0

theorem ofNat8_succ (i : Nat) : BitVec.ofNat 64 (8 * (i + 1)) + 8 = BitVec.ofNat 64 (8 * (i + 1 + 1)) := by
  rw [show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.ofNat_add_ofNat]; congr 1

/-- A heap store keeps the memory facts whose addresses lie below the heap base. -/
theorem step_heapStoreKI {C : Ctx} (hok : CtxOK C) {s : AState} {Γ : Env} {M : Mem} {D : List MlS}
    (ea ev : ExpHOL 64) (j : Nat) (hj : j < C.H.length) (w : BitVec 64) (hea : sev Γ ea = some (cellA C j))
    (hev : sev Γ ev = some w) (hM : ∀ a v, (a, v) ∈ M → a.toNat < C.HB.toNat) :
    Step (Inv (σ := σ) C s Γ M D) (.store ea ev) (Inv (ctxH C (C.H.set j w)) s Γ M D) := by
  intro t ht
  obtain ⟨H', hp, ha⟩ := ht.sr.heap
  have hl := hp.length_le
  have hjN : j < C.HN := by have := ha.len; omega
  have lay := hok.heapLay
  rw [store_word t ea ev _ w (inv_ev ht hea) (inv_ev ht hev) (heap_cell ht.sr j hj).1]
  refine Or.inr ⟨rfl, sr_heapStore hok ht.sr j hj w, fun y v hy => ht.env y v hy, fun a v ha' => ?_, ht.decl⟩
  have hne : a ≠ cellA C j := by
    intro e
    have h1 := hM a v ha'
    rw [e] at h1
    simp only [cellA, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
    rw [Nat.mod_eq_of_lt (show 8 * j < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show C.HB.toNat + 8 * j < 2 ^ 64 by omega)] at h1
    omega
  refine ⟨(ht.mem a v ha').1, ?_⟩
  show (if a = cellA C j then _ else _) = _
  rw [if_neg hne]; exact (ht.mem a v ha').2

theorem wordsAt_below {P B : BitVec 64} {xs : List (BitVec 64)} (h : P.toNat + 8 * xs.length ≤ B.toNat) :
    ∀ a v, (a, v) ∈ wordsAt P xs ++ [] → a.toNat < B.toNat := by
  intro a v hm
  simp only [List.append_nil, wordsAt, List.mem_map, Prod.mk.injEq] at hm
  obtain ⟨⟨i, w⟩, hi, rfl, rfl⟩ := hm
  have hi' : i < xs.length := by
    have := List.of_mem_zip hi; simpa using this.1
  have hB := B.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show P.toNat + 8 * i < 2 ^ 64 by omega)]
  omega

/-- The run-time checks of `litBelow` put the row's words below the heap base. -/
theorem below_of_checks {C : Ctx} {P : BitVec 64} {k : Nat} (hl : k < 2 ^ 61)
    (hw1 : P < C.HB) (hw2 : BitVec.ofNat 64 k ≤ (C.HB - P) >>> (3 : Nat)) :
    P.toNat + 8 * k ≤ C.HB.toNat := by
  have hb := C.HB.isLt
  rw [BitVec.lt_def] at hw1
  rw [BitVec.le_def, BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)] at hw2
  have hP := P.isLt
  rw [show 2 ^ 64 - P.toNat + C.HB.toNat = 2 ^ 64 + (C.HB.toNat - P.toNat) by omega, Nat.add_mod_left,
    Nat.mod_eq_of_lt (show C.HB.toNat - P.toNat < 2 ^ 64 by omega), Nat.shiftRight_eq_div_pow] at hw2
  omega

theorem lit_loop {α : Type} {C : Ctx} (hok : CtxOK C) {s : AState} {Γ0 : Env} {D : List MlS} {rest : ProgHOL 64}
    {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (w0 : BitVec 64) (ws : List (BitVec 64)) (P : BitVec 64)
    (B0 : List (BitVec 64)) (od : Nat)
    (hdst : od + 1 + ws.length ≤ B0.length) (h61 : ws.length < 2 ^ 61)
    (hreg : P.toNat + 8 * (w0 :: ws).length ≤ C.HB.toNat)
    (hD : cX ∈ D ∧ cQ ∈ D ∧ cK ∈ D ∧ cI ∈ D)
    (hln : Γ0.get cLn = some (BitVec.ofNat 64 ws.length)) (hrp : Γ0.get lRp = some P)
    (hn : Γ0.get cX = none)
    (hr : SpecR (Inv (ctxH C (fillI B0 ws (od + 1) ws.length)) s
      (litG Γ0 C od ws.length) (wordsAt P (w0 :: ws) ++ []) D) rest s m R) :
    SpecR (Inv (ctxH C (fillI B0 ws (od + 1) 0)) s (litG Γ0 C od 0) (wordsAt P (w0 :: ws) ++ []) D)
      (.seq litLoop rest) s m R := by
  obtain ⟨dx, dq, dk, di⟩ := hD
  have hl := fillI_length B0 ws (od + 1)
  refine specR_forI (σ := σ) (D := D) (M := wordsAt P (w0 :: ws) ++ []) _ _ rest ws.length
    (fun i => ctxH C (fillI B0 ws (od + 1) i)) (litG Γ0 C od)
    (fun i hi => ⟨if Flapjack.Compiler.Encoders.Asm.wordCmpHOL .lower (BitVec.ofNat 64 i)
      (BitVec.ofNat 64 ws.length) then 1 else 0, by simp [sev, litG, Env.get, hln], ?_⟩) (fun i hi => ?_) hr
  · have e := word_lt_iff i ws.length (by unfold B; omega) (by unfold B; omega)
    by_cases h' : i < ws.length
    · simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, e.mpr h', h']
    · have : ¬ BitVec.ofNat 64 i < BitVec.ofNat 64 ws.length := fun x => h' (e.mp x)
      simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, this, h']
  refine step_seq (step_loadI cX _ (P + BitVec.ofNat 64 (8 * (i + 1))) ws[i] dx
    (by simp [sev, litG, hrp]) (wordsAt_get P (w0 :: ws) (i + 1) (by simp; omega) [])) ?_
  have hdi : od + 1 + i < (ctxH C (fillI B0 ws (od + 1) i)).H.length := by
    show od + 1 + i < (fillI B0 ws (od + 1) i).length; rw [hl]; omega
  refine step_seq (step_heapStoreKI (ctxOK_H hok _) (vv cQ) (vv cX) (od + 1 + i) hdi ws[i]
    (by simp [litG]; rfl) (by simp) (wordsAt_below hreg)) ?_
  refine step_seq (step_assignI cQ _ (cellA C (od + 1 + i + 1)) dq (by simp [sev, litG]; exact cellA_add8 C _)) ?_
  refine step_seq (step_assignI cK _ (BitVec.ofNat 64 (8 * (i + 1 + 1))) dk
    (by simp [sev, litG]; exact ofNat8_succ i)) ?_
  refine step_mono (step_assignI cI _ (BitVec.ofNat 64 (i + 1)) di (by simp [sev, litG]; exact word_add1_eq i))
    (fun _ h => h) (fun t ht => ?_)
  have e : (fillI B0 ws (od + 1) i).set (od + 1 + i) ws[i] = fillI B0 ws (od + 1) (i + 1) := by
    simp [fillI, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  refine inv_envMono (by rw [← e]; exact ht) (fun x v hx => ?_)
  simp only [litG, Env.get_cons] at hx ⊢
  by_cases e1 : x = cI
  · subst e1; simp_all
  by_cases e2 : x = cK
  · subst e2; simp_all
  by_cases e3 : x = cQ
  · subst e3; simp_all [Nat.add_assoc]
  simp only [e1, e2, e3, ite_false] at hx
  have f1 : x ≠ cX := by intro e; subst e; rw [hn] at hx; simp at hx
  simp [e1, e2, e3, f1, hx]

/-- The post of a helper returning a fresh limb block for `n` (state unchanged). -/
def PostH (C : Ctx) (s : AState) (n : Nat) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H' o, C.H <+: H' ∧ w = cellA C o ∧ BlkAt H' o ((limbs n)) ∧ s' = s ∧ SR (ctxH C H') s st

theorem postH_locals (C : Ctx) (s : AState) : ∀ (a : Nat) w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostH C s a w s' st → PostH C s a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', o, hp, hw, hb, hs, hsr⟩ => ⟨H', o, hp, hw, hb, hs, sr_of_eq hsr rfl rfl rfl rfl⟩

theorem lit_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ litLocals → (ctxEnv C ++ [cH].zip vals).get x = none :=
  Knot.params_none C litLocals [cH] vals (by decide) (by decide)

theorem prefix_set_ge {P B : List (BitVec 64)} (hp : P <+: B) (j : Nat) (hj : P.length ≤ j) (w : BitVec 64) :
    P <+: B.set j w := by
  obtain ⟨r, rfl⟩ := hp
  exact ⟨r.set (j - P.length) w, by rw [List.set_append_right _ _ hj]⟩

theorem lit_spec (C : Ctx) (hok : CtxOK C) (s : AState) (h : EIdx) (n : Nat)
    (hv : s.store.view h = some (.lit (.natVal n))) :
    SpecR (σ := σ) (Pre C s ([cH].zip [Enc.idxW h])) (litBody C) s (pure n : AM Nat) (PostH C s) := by
  refine specR_prologue (postH_locals C s) (lit_none C _) ?_
  unfold litCore
  refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [Env.get, ctxEnv]) ?_
  refine specR_assignI lDh (vv cH) (Enc.idxW h) (by decide) (by simp +decide [Env.get, ctxEnv]) ?_
  refine specR_congr (m' := ConRon.Arena.view h >>= fun _ => (pure n : AM Nat))
    (by simp only [bind, StateT.bind]; rw [view_run, hv]; rfl) ?_
  refine ILP.specR_viewIv h (by simp) (by simp +decide [Env.get]) (by simp +decide [Env.get, ctxEnv]) (by decide)
    (fun v P hv' _ hl => ?_)
  rw [hv] at hv'; cases hv'
  have ev : encEView (.lit (.natVal n)) = 0 :: limbs n := rfl
  rw [ev] at hl ⊢
  simp only [List.length_cons] at hl
  unfold litBelow
  refine specR_ifI _ _ (by simp [sev, Env.get]; rfl) (fun hw1 => ?_) (fun _ => specR_hangI)
  refine specR_ifI _ _ (by simp [sev, Env.get]; rfl) (fun _ => specR_hangI) (fun hw2 => ?_)
  have hreg : P.toNat + 8 * (0 :: limbs n).length ≤ C.HB.toNat :=
    below_of_checks hl (by simpa [Flapjack.Compiler.Encoders.Asm.wordCmpHOL] using hw1)
      (by simpa [Flapjack.Compiler.Encoders.Asm.wordCmpHOL] using hw2)
  refine specR_assignI cLn _ (BitVec.ofNat 64 (limbs n).length) (by decide)
    (by simp +decide [sev, Env.get]; exact Ex.ofNat_succ_sub_one _) ?_
  refine specR_allocI cO (.panop .mul [.op .add [vv cLn, .const 1], .const 8]) ((limbs n).length + 1) (by omega)
    (by decide) (fun v => by simp [sev, Env.get]; rw [word_add1_eq]; exact CV.mul8_eq _) (fun H' wsN hpre hwl hcap => ?_)
  have hj : H'.length < (ctxH C (H' ++ wsN)).H.length := by show H'.length < (H' ++ wsN).length; simp; omega
  refine specR_step (step_heapStoreKI (C := ctxH C (H' ++ wsN)) (ctxOK_H hok _) (vv cO) (vv cLn) H'.length hj
    (BitVec.ofNat 64 (limbs n).length) (by simp; rfl) (by simp) (wordsAt_below hreg)) ?_
  refine specR_assignI cQ _ (cellA C (H'.length + 1)) (by decide) (by simp [sev]; exact cellA_add8 C _) ?_
  refine specR_assignI cK (.const 8) (BitVec.ofNat 64 (8 * (0 + 1))) (by decide) rfl ?_
  refine specR_assignI cI (.const 0) (BitVec.ofNat 64 0) (by decide) rfl ?_
  let B0 := (H' ++ wsN).set H'.length (BitVec.ofNat 64 (limbs n).length)
  have hB0 : B0.length = H'.length + ((limbs n).length + 1) := by simp [B0, hwl]
  refine specR_envWeak (Γb := litG ([(cLn, BitVec.ofNat 64 (limbs n).length), (cO, cellA C H'.length),
    (lFl, C.FLe), (lDh, Enc.idxW h), (lDir, C.L.DIR), (lRp, P)]) C H'.length 0) (fun x v hx => ?_) ?_
  · simp only [litG, Env.get_cons] at hx ⊢
    by_cases e1 : x = cI
    · subst e1; simpa using hx
    by_cases e2 : x = cK
    · subst e2; simpa using hx
    by_cases e3 : x = cQ
    · subst e3; simpa using hx
    by_cases e4 : x = cLn
    · subst e4; simpa using hx
    by_cases e5 : x = cO
    · subst e5; simpa using hx
    by_cases e6 : x = lFl
    · subst e6; simpa using hx
    by_cases e7 : x = lDh
    · subst e7; simp at hx; subst hx; simp
    by_cases e8 : x = lDir
    · subst e8; simp at hx; subst hx; simp [Env.get, ctxEnv]
    by_cases e9 : x = lRp
    · subst e9; simp at hx; subst hx; simp
    simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, Env.get] at hx
  refine lit_loop (C := C) hok 0 (limbs n) P B0 H'.length (by rw [hB0]; omega) (by omega) hreg
    (by decide) (by simp) (by simp) (by simp +decide [Env.get]) ?_
  refine specR_returnI _ (cellA C H'.length) (by simp [litG]) (fun t ht => ?_)
  refine ⟨fillI B0 (limbs n) (H'.length + 1) (limbs n).length, H'.length, ?_, rfl, ?_, rfl,
    sr_of_eq ht.sr rfl rfl rfl rfl⟩
  · exact CV.prefix_fillI _ _ _ C.H (by have := hpre.length_le; omega)
      (prefix_set_ge (hpre.trans (List.prefix_append _ _)) _ (hpre.length_le) _) _
  · have hl0 := fillI_length B0 (limbs n) (H'.length + 1)
    constructor
    · rw [fillI_get?, ite_eq_right (by omega)]
      show ((H' ++ wsN).set H'.length _)[H'.length]? = _
      rw [List.getElem?_set_self (show H'.length < (H' ++ wsN).length by simp; omega)]
    · intro i hi
      rw [fillI_get?, ite_eq_left ⟨by omega, by omega, by rw [hB0]; omega⟩]
      simp [show H'.length + 1 + i - (H'.length + 1) = i by omega, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi]

end

end ConPanqueque.T.Big
