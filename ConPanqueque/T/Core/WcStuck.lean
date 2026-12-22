import ConPanqueque.T.Core.WcStep
import ConRon.Bridge.Rel
import ConRon.Bridge.Core.Walks.Spine
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# `whnfStuck`: the ι step at a stuck spine

At a constant head that is a stored recursor with its own number of levels, applied to at least `mI + 1`
arguments: `iotaRecAt` (a function given by its spec) on the first `mI + 1`, and a fired reduct applied to the
rest. Otherwise the spine is its own answer.
-/

namespace ConPanqueque.T.WC

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big
open ConPanqueque.V.Enc

theorem viewConst_of_view {st : EStore} {i : EIdx} {n : NIdx} {us : LsIdx}
    (htg : i.tag = ETag.const) (h : st.view i = some (.const n us)) : st.viewConst i = some (n, us) := by
  cases hc : st.viewConst i with
  | some p =>
    obtain ⟨n', us'⟩ := p
    have := ConRon.Bridge.view_of_viewConst htg hc
    rw [h] at this; cases this; rfl
  | none =>
    exfalso
    revert h hc
    simp only [EStore.view, EStore.viewConst, EStore.persGetConst]
    split <;> [skip; split] <;> simp [ETables.get, ETables.getConst, htg] <;>
      (simp only [show ETag.const ≠ ETag.bvar by decide, show ETag.const ≠ ETag.fvar by decide,
        show ETag.const ≠ ETag.sort by decide, ite_false]; intro h1 h2; rw [h2] at h1; simp at h1)

theorem viewLsLen_run (us : LsIdx) (s : AState) (v : LsNodeView) (hv : s.store.lss.view us = some v) :
    viewLsLen us s = .ok (some v.length, s) := by
  show Except.ok (s.store.lss.viewLen us, s) = _
  rw [ConRon.Bridge.Core.lsStore_viewLen_eq, hv]; rfl


def tC := ofString "wtc"
def tU := ofString "wtu"
def tW := ofString "wtw"
def tQ := ofString "wtq"
def tT := ofString "wtt"
def tLp := ofString "wtlp"
def tLl := ofString "wtll"
def tM := ofString "wtm"
def tA := ofString "wta"
def tLen := ofString "wtn"
def tO := ofString "wto"
def tR := ofString "wtr"
def iC := ofString "ioc"
def iU := ofString "iou"
def iQ := ofString "ioq"
def iA := ofString "ioa"
def iK := ofString "iok"
def iE := ofString "ioe"
def iN := ofString "ione"
def fIota := ofString "iotaRecAt"

@[simp] theorem wt_tC_ne_tU : tC ≠ tU := by decide
@[simp] theorem wt_tC_ne_tW : tC ≠ tW := by decide
@[simp] theorem wt_tC_ne_tQ : tC ≠ tQ := by decide
@[simp] theorem wt_tC_ne_tT : tC ≠ tT := by decide
@[simp] theorem wt_tC_ne_tLp : tC ≠ tLp := by decide
@[simp] theorem wt_tC_ne_tLl : tC ≠ tLl := by decide
@[simp] theorem wt_tC_ne_tM : tC ≠ tM := by decide
@[simp] theorem wt_tC_ne_tA : tC ≠ tA := by decide
@[simp] theorem wt_tC_ne_tLen : tC ≠ tLen := by decide
@[simp] theorem wt_tC_ne_tO : tC ≠ tO := by decide
@[simp] theorem wt_tC_ne_tR : tC ≠ tR := by decide
@[simp] theorem wt_tC_ne_iC : tC ≠ iC := by decide
@[simp] theorem wt_tC_ne_iU : tC ≠ iU := by decide
@[simp] theorem wt_tC_ne_iQ : tC ≠ iQ := by decide
@[simp] theorem wt_tC_ne_iA : tC ≠ iA := by decide
@[simp] theorem wt_tC_ne_iK : tC ≠ iK := by decide
@[simp] theorem wt_tC_ne_lFl : tC ≠ lFl := by decide
@[simp] theorem wt_lFl_ne_tC : lFl ≠ tC := by decide
@[simp] theorem wt_tC_ne_lDh : tC ≠ lDh := by decide
@[simp] theorem wt_lDh_ne_tC : lDh ≠ tC := by decide
@[simp] theorem wt_tC_ne_lDt : tC ≠ lDt := by decide
@[simp] theorem wt_lDt_ne_tC : lDt ≠ tC := by decide
@[simp] theorem wt_tC_ne_lDg : tC ≠ lDg := by decide
@[simp] theorem wt_lDg_ne_tC : lDg ≠ tC := by decide
@[simp] theorem wt_tC_ne_lDi : tC ≠ lDi := by decide
@[simp] theorem wt_lDi_ne_tC : lDi ≠ tC := by decide
@[simp] theorem wt_tC_ne_lRp : tC ≠ lRp := by decide
@[simp] theorem wt_lRp_ne_tC : lRp ≠ tC := by decide
@[simp] theorem wt_tC_ne_lRn : tC ≠ lRn := by decide
@[simp] theorem wt_lRn_ne_tC : lRn ≠ tC := by decide
@[simp] theorem wt_tC_ne_kFu : tC ≠ kFu := by decide
@[simp] theorem wt_kFu_ne_tC : kFu ≠ tC := by decide
@[simp] theorem wt_tC_ne_kD : tC ≠ kD := by decide
@[simp] theorem wt_kD_ne_tC : kD ≠ tC := by decide
@[simp] theorem wt_tC_ne_sH : tC ≠ sH := by decide
@[simp] theorem wt_sH_ne_tC : sH ≠ tC := by decide
@[simp] theorem wt_tC_ne_sE : tC ≠ sE := by decide
@[simp] theorem wt_sE_ne_tC : sE ≠ tC := by decide
@[simp] theorem wt_tC_ne_lFle : tC ≠ lFle := by decide
@[simp] theorem wt_lFle_ne_tC : lFle ≠ tC := by decide
@[simp] theorem wt_tC_ne_lFls : tC ≠ lFls := by decide
@[simp] theorem wt_lFls_ne_tC : lFls ≠ tC := by decide
@[simp] theorem wt_tC_ne_lDir : tC ≠ lDir := by decide
@[simp] theorem wt_lDir_ne_tC : lDir ≠ tC := by decide
@[simp] theorem wt_tC_ne_lKb : tC ≠ lKb := by decide
@[simp] theorem wt_lKb_ne_tC : lKb ≠ tC := by decide
@[simp] theorem wt_tC_ne_pFu : tC ≠ pFu := by decide
@[simp] theorem wt_pFu_ne_tC : pFu ≠ tC := by decide
@[simp] theorem wt_tC_ne_pH : tC ≠ pH := by decide
@[simp] theorem wt_pH_ne_tC : pH ≠ tC := by decide
@[simp] theorem wt_tU_ne_tC : tU ≠ tC := by decide
@[simp] theorem wt_tU_ne_tW : tU ≠ tW := by decide
@[simp] theorem wt_tU_ne_tQ : tU ≠ tQ := by decide
@[simp] theorem wt_tU_ne_tT : tU ≠ tT := by decide
@[simp] theorem wt_tU_ne_tLp : tU ≠ tLp := by decide
@[simp] theorem wt_tU_ne_tLl : tU ≠ tLl := by decide
@[simp] theorem wt_tU_ne_tM : tU ≠ tM := by decide
@[simp] theorem wt_tU_ne_tA : tU ≠ tA := by decide
@[simp] theorem wt_tU_ne_tLen : tU ≠ tLen := by decide
@[simp] theorem wt_tU_ne_tO : tU ≠ tO := by decide
@[simp] theorem wt_tU_ne_tR : tU ≠ tR := by decide
@[simp] theorem wt_tU_ne_iC : tU ≠ iC := by decide
@[simp] theorem wt_tU_ne_iU : tU ≠ iU := by decide
@[simp] theorem wt_tU_ne_iQ : tU ≠ iQ := by decide
@[simp] theorem wt_tU_ne_iA : tU ≠ iA := by decide
@[simp] theorem wt_tU_ne_iK : tU ≠ iK := by decide
@[simp] theorem wt_tU_ne_lFl : tU ≠ lFl := by decide
@[simp] theorem wt_lFl_ne_tU : lFl ≠ tU := by decide
@[simp] theorem wt_tU_ne_lDh : tU ≠ lDh := by decide
@[simp] theorem wt_lDh_ne_tU : lDh ≠ tU := by decide
@[simp] theorem wt_tU_ne_lDt : tU ≠ lDt := by decide
@[simp] theorem wt_lDt_ne_tU : lDt ≠ tU := by decide
@[simp] theorem wt_tU_ne_lDg : tU ≠ lDg := by decide
@[simp] theorem wt_lDg_ne_tU : lDg ≠ tU := by decide
@[simp] theorem wt_tU_ne_lDi : tU ≠ lDi := by decide
@[simp] theorem wt_lDi_ne_tU : lDi ≠ tU := by decide
@[simp] theorem wt_tU_ne_lRp : tU ≠ lRp := by decide
@[simp] theorem wt_lRp_ne_tU : lRp ≠ tU := by decide
@[simp] theorem wt_tU_ne_lRn : tU ≠ lRn := by decide
@[simp] theorem wt_lRn_ne_tU : lRn ≠ tU := by decide
@[simp] theorem wt_tU_ne_kFu : tU ≠ kFu := by decide
@[simp] theorem wt_kFu_ne_tU : kFu ≠ tU := by decide
@[simp] theorem wt_tU_ne_kD : tU ≠ kD := by decide
@[simp] theorem wt_kD_ne_tU : kD ≠ tU := by decide
@[simp] theorem wt_tU_ne_sH : tU ≠ sH := by decide
@[simp] theorem wt_sH_ne_tU : sH ≠ tU := by decide
@[simp] theorem wt_tU_ne_sE : tU ≠ sE := by decide
@[simp] theorem wt_sE_ne_tU : sE ≠ tU := by decide
@[simp] theorem wt_tU_ne_lFle : tU ≠ lFle := by decide
@[simp] theorem wt_lFle_ne_tU : lFle ≠ tU := by decide
@[simp] theorem wt_tU_ne_lFls : tU ≠ lFls := by decide
@[simp] theorem wt_lFls_ne_tU : lFls ≠ tU := by decide
@[simp] theorem wt_tU_ne_lDir : tU ≠ lDir := by decide
@[simp] theorem wt_lDir_ne_tU : lDir ≠ tU := by decide
@[simp] theorem wt_tU_ne_lKb : tU ≠ lKb := by decide
@[simp] theorem wt_lKb_ne_tU : lKb ≠ tU := by decide
@[simp] theorem wt_tU_ne_pFu : tU ≠ pFu := by decide
@[simp] theorem wt_pFu_ne_tU : pFu ≠ tU := by decide
@[simp] theorem wt_tU_ne_pH : tU ≠ pH := by decide
@[simp] theorem wt_pH_ne_tU : pH ≠ tU := by decide
@[simp] theorem wt_tW_ne_tC : tW ≠ tC := by decide
@[simp] theorem wt_tW_ne_tU : tW ≠ tU := by decide
@[simp] theorem wt_tW_ne_tQ : tW ≠ tQ := by decide
@[simp] theorem wt_tW_ne_tT : tW ≠ tT := by decide
@[simp] theorem wt_tW_ne_tLp : tW ≠ tLp := by decide
@[simp] theorem wt_tW_ne_tLl : tW ≠ tLl := by decide
@[simp] theorem wt_tW_ne_tM : tW ≠ tM := by decide
@[simp] theorem wt_tW_ne_tA : tW ≠ tA := by decide
@[simp] theorem wt_tW_ne_tLen : tW ≠ tLen := by decide
@[simp] theorem wt_tW_ne_tO : tW ≠ tO := by decide
@[simp] theorem wt_tW_ne_tR : tW ≠ tR := by decide
@[simp] theorem wt_tW_ne_iC : tW ≠ iC := by decide
@[simp] theorem wt_tW_ne_iU : tW ≠ iU := by decide
@[simp] theorem wt_tW_ne_iQ : tW ≠ iQ := by decide
@[simp] theorem wt_tW_ne_iA : tW ≠ iA := by decide
@[simp] theorem wt_tW_ne_iK : tW ≠ iK := by decide
@[simp] theorem wt_tW_ne_lFl : tW ≠ lFl := by decide
@[simp] theorem wt_lFl_ne_tW : lFl ≠ tW := by decide
@[simp] theorem wt_tW_ne_lDh : tW ≠ lDh := by decide
@[simp] theorem wt_lDh_ne_tW : lDh ≠ tW := by decide
@[simp] theorem wt_tW_ne_lDt : tW ≠ lDt := by decide
@[simp] theorem wt_lDt_ne_tW : lDt ≠ tW := by decide
@[simp] theorem wt_tW_ne_lDg : tW ≠ lDg := by decide
@[simp] theorem wt_lDg_ne_tW : lDg ≠ tW := by decide
@[simp] theorem wt_tW_ne_lDi : tW ≠ lDi := by decide
@[simp] theorem wt_lDi_ne_tW : lDi ≠ tW := by decide
@[simp] theorem wt_tW_ne_lRp : tW ≠ lRp := by decide
@[simp] theorem wt_lRp_ne_tW : lRp ≠ tW := by decide
@[simp] theorem wt_tW_ne_lRn : tW ≠ lRn := by decide
@[simp] theorem wt_lRn_ne_tW : lRn ≠ tW := by decide
@[simp] theorem wt_tW_ne_kFu : tW ≠ kFu := by decide
@[simp] theorem wt_kFu_ne_tW : kFu ≠ tW := by decide
@[simp] theorem wt_tW_ne_kD : tW ≠ kD := by decide
@[simp] theorem wt_kD_ne_tW : kD ≠ tW := by decide
@[simp] theorem wt_tW_ne_sH : tW ≠ sH := by decide
@[simp] theorem wt_sH_ne_tW : sH ≠ tW := by decide
@[simp] theorem wt_tW_ne_sE : tW ≠ sE := by decide
@[simp] theorem wt_sE_ne_tW : sE ≠ tW := by decide
@[simp] theorem wt_tW_ne_lFle : tW ≠ lFle := by decide
@[simp] theorem wt_lFle_ne_tW : lFle ≠ tW := by decide
@[simp] theorem wt_tW_ne_lFls : tW ≠ lFls := by decide
@[simp] theorem wt_lFls_ne_tW : lFls ≠ tW := by decide
@[simp] theorem wt_tW_ne_lDir : tW ≠ lDir := by decide
@[simp] theorem wt_lDir_ne_tW : lDir ≠ tW := by decide
@[simp] theorem wt_tW_ne_lKb : tW ≠ lKb := by decide
@[simp] theorem wt_lKb_ne_tW : lKb ≠ tW := by decide
@[simp] theorem wt_tW_ne_pFu : tW ≠ pFu := by decide
@[simp] theorem wt_pFu_ne_tW : pFu ≠ tW := by decide
@[simp] theorem wt_tW_ne_pH : tW ≠ pH := by decide
@[simp] theorem wt_pH_ne_tW : pH ≠ tW := by decide
@[simp] theorem wt_tQ_ne_tC : tQ ≠ tC := by decide
@[simp] theorem wt_tQ_ne_tU : tQ ≠ tU := by decide
@[simp] theorem wt_tQ_ne_tW : tQ ≠ tW := by decide
@[simp] theorem wt_tQ_ne_tT : tQ ≠ tT := by decide
@[simp] theorem wt_tQ_ne_tLp : tQ ≠ tLp := by decide
@[simp] theorem wt_tQ_ne_tLl : tQ ≠ tLl := by decide
@[simp] theorem wt_tQ_ne_tM : tQ ≠ tM := by decide
@[simp] theorem wt_tQ_ne_tA : tQ ≠ tA := by decide
@[simp] theorem wt_tQ_ne_tLen : tQ ≠ tLen := by decide
@[simp] theorem wt_tQ_ne_tO : tQ ≠ tO := by decide
@[simp] theorem wt_tQ_ne_tR : tQ ≠ tR := by decide
@[simp] theorem wt_tQ_ne_iC : tQ ≠ iC := by decide
@[simp] theorem wt_tQ_ne_iU : tQ ≠ iU := by decide
@[simp] theorem wt_tQ_ne_iQ : tQ ≠ iQ := by decide
@[simp] theorem wt_tQ_ne_iA : tQ ≠ iA := by decide
@[simp] theorem wt_tQ_ne_iK : tQ ≠ iK := by decide
@[simp] theorem wt_tQ_ne_lFl : tQ ≠ lFl := by decide
@[simp] theorem wt_lFl_ne_tQ : lFl ≠ tQ := by decide
@[simp] theorem wt_tQ_ne_lDh : tQ ≠ lDh := by decide
@[simp] theorem wt_lDh_ne_tQ : lDh ≠ tQ := by decide
@[simp] theorem wt_tQ_ne_lDt : tQ ≠ lDt := by decide
@[simp] theorem wt_lDt_ne_tQ : lDt ≠ tQ := by decide
@[simp] theorem wt_tQ_ne_lDg : tQ ≠ lDg := by decide
@[simp] theorem wt_lDg_ne_tQ : lDg ≠ tQ := by decide
@[simp] theorem wt_tQ_ne_lDi : tQ ≠ lDi := by decide
@[simp] theorem wt_lDi_ne_tQ : lDi ≠ tQ := by decide
@[simp] theorem wt_tQ_ne_lRp : tQ ≠ lRp := by decide
@[simp] theorem wt_lRp_ne_tQ : lRp ≠ tQ := by decide
@[simp] theorem wt_tQ_ne_lRn : tQ ≠ lRn := by decide
@[simp] theorem wt_lRn_ne_tQ : lRn ≠ tQ := by decide
@[simp] theorem wt_tQ_ne_kFu : tQ ≠ kFu := by decide
@[simp] theorem wt_kFu_ne_tQ : kFu ≠ tQ := by decide
@[simp] theorem wt_tQ_ne_kD : tQ ≠ kD := by decide
@[simp] theorem wt_kD_ne_tQ : kD ≠ tQ := by decide
@[simp] theorem wt_tQ_ne_sH : tQ ≠ sH := by decide
@[simp] theorem wt_sH_ne_tQ : sH ≠ tQ := by decide
@[simp] theorem wt_tQ_ne_sE : tQ ≠ sE := by decide
@[simp] theorem wt_sE_ne_tQ : sE ≠ tQ := by decide
@[simp] theorem wt_tQ_ne_lFle : tQ ≠ lFle := by decide
@[simp] theorem wt_lFle_ne_tQ : lFle ≠ tQ := by decide
@[simp] theorem wt_tQ_ne_lFls : tQ ≠ lFls := by decide
@[simp] theorem wt_lFls_ne_tQ : lFls ≠ tQ := by decide
@[simp] theorem wt_tQ_ne_lDir : tQ ≠ lDir := by decide
@[simp] theorem wt_lDir_ne_tQ : lDir ≠ tQ := by decide
@[simp] theorem wt_tQ_ne_lKb : tQ ≠ lKb := by decide
@[simp] theorem wt_lKb_ne_tQ : lKb ≠ tQ := by decide
@[simp] theorem wt_tQ_ne_pFu : tQ ≠ pFu := by decide
@[simp] theorem wt_pFu_ne_tQ : pFu ≠ tQ := by decide
@[simp] theorem wt_tQ_ne_pH : tQ ≠ pH := by decide
@[simp] theorem wt_pH_ne_tQ : pH ≠ tQ := by decide
@[simp] theorem wt_tT_ne_tC : tT ≠ tC := by decide
@[simp] theorem wt_tT_ne_tU : tT ≠ tU := by decide
@[simp] theorem wt_tT_ne_tW : tT ≠ tW := by decide
@[simp] theorem wt_tT_ne_tQ : tT ≠ tQ := by decide
@[simp] theorem wt_tT_ne_tLp : tT ≠ tLp := by decide
@[simp] theorem wt_tT_ne_tLl : tT ≠ tLl := by decide
@[simp] theorem wt_tT_ne_tM : tT ≠ tM := by decide
@[simp] theorem wt_tT_ne_tA : tT ≠ tA := by decide
@[simp] theorem wt_tT_ne_tLen : tT ≠ tLen := by decide
@[simp] theorem wt_tT_ne_tO : tT ≠ tO := by decide
@[simp] theorem wt_tT_ne_tR : tT ≠ tR := by decide
@[simp] theorem wt_tT_ne_iC : tT ≠ iC := by decide
@[simp] theorem wt_tT_ne_iU : tT ≠ iU := by decide
@[simp] theorem wt_tT_ne_iQ : tT ≠ iQ := by decide
@[simp] theorem wt_tT_ne_iA : tT ≠ iA := by decide
@[simp] theorem wt_tT_ne_iK : tT ≠ iK := by decide
@[simp] theorem wt_tT_ne_lFl : tT ≠ lFl := by decide
@[simp] theorem wt_lFl_ne_tT : lFl ≠ tT := by decide
@[simp] theorem wt_tT_ne_lDh : tT ≠ lDh := by decide
@[simp] theorem wt_lDh_ne_tT : lDh ≠ tT := by decide
@[simp] theorem wt_tT_ne_lDt : tT ≠ lDt := by decide
@[simp] theorem wt_lDt_ne_tT : lDt ≠ tT := by decide
@[simp] theorem wt_tT_ne_lDg : tT ≠ lDg := by decide
@[simp] theorem wt_lDg_ne_tT : lDg ≠ tT := by decide
@[simp] theorem wt_tT_ne_lDi : tT ≠ lDi := by decide
@[simp] theorem wt_lDi_ne_tT : lDi ≠ tT := by decide
@[simp] theorem wt_tT_ne_lRp : tT ≠ lRp := by decide
@[simp] theorem wt_lRp_ne_tT : lRp ≠ tT := by decide
@[simp] theorem wt_tT_ne_lRn : tT ≠ lRn := by decide
@[simp] theorem wt_lRn_ne_tT : lRn ≠ tT := by decide
@[simp] theorem wt_tT_ne_kFu : tT ≠ kFu := by decide
@[simp] theorem wt_kFu_ne_tT : kFu ≠ tT := by decide
@[simp] theorem wt_tT_ne_kD : tT ≠ kD := by decide
@[simp] theorem wt_kD_ne_tT : kD ≠ tT := by decide
@[simp] theorem wt_tT_ne_sH : tT ≠ sH := by decide
@[simp] theorem wt_sH_ne_tT : sH ≠ tT := by decide
@[simp] theorem wt_tT_ne_sE : tT ≠ sE := by decide
@[simp] theorem wt_sE_ne_tT : sE ≠ tT := by decide
@[simp] theorem wt_tT_ne_lFle : tT ≠ lFle := by decide
@[simp] theorem wt_lFle_ne_tT : lFle ≠ tT := by decide
@[simp] theorem wt_tT_ne_lFls : tT ≠ lFls := by decide
@[simp] theorem wt_lFls_ne_tT : lFls ≠ tT := by decide
@[simp] theorem wt_tT_ne_lDir : tT ≠ lDir := by decide
@[simp] theorem wt_lDir_ne_tT : lDir ≠ tT := by decide
@[simp] theorem wt_tT_ne_lKb : tT ≠ lKb := by decide
@[simp] theorem wt_lKb_ne_tT : lKb ≠ tT := by decide
@[simp] theorem wt_tT_ne_pFu : tT ≠ pFu := by decide
@[simp] theorem wt_pFu_ne_tT : pFu ≠ tT := by decide
@[simp] theorem wt_tT_ne_pH : tT ≠ pH := by decide
@[simp] theorem wt_pH_ne_tT : pH ≠ tT := by decide
@[simp] theorem wt_tLp_ne_tC : tLp ≠ tC := by decide
@[simp] theorem wt_tLp_ne_tU : tLp ≠ tU := by decide
@[simp] theorem wt_tLp_ne_tW : tLp ≠ tW := by decide
@[simp] theorem wt_tLp_ne_tQ : tLp ≠ tQ := by decide
@[simp] theorem wt_tLp_ne_tT : tLp ≠ tT := by decide
@[simp] theorem wt_tLp_ne_tLl : tLp ≠ tLl := by decide
@[simp] theorem wt_tLp_ne_tM : tLp ≠ tM := by decide
@[simp] theorem wt_tLp_ne_tA : tLp ≠ tA := by decide
@[simp] theorem wt_tLp_ne_tLen : tLp ≠ tLen := by decide
@[simp] theorem wt_tLp_ne_tO : tLp ≠ tO := by decide
@[simp] theorem wt_tLp_ne_tR : tLp ≠ tR := by decide
@[simp] theorem wt_tLp_ne_iC : tLp ≠ iC := by decide
@[simp] theorem wt_tLp_ne_iU : tLp ≠ iU := by decide
@[simp] theorem wt_tLp_ne_iQ : tLp ≠ iQ := by decide
@[simp] theorem wt_tLp_ne_iA : tLp ≠ iA := by decide
@[simp] theorem wt_tLp_ne_iK : tLp ≠ iK := by decide
@[simp] theorem wt_tLp_ne_lFl : tLp ≠ lFl := by decide
@[simp] theorem wt_lFl_ne_tLp : lFl ≠ tLp := by decide
@[simp] theorem wt_tLp_ne_lDh : tLp ≠ lDh := by decide
@[simp] theorem wt_lDh_ne_tLp : lDh ≠ tLp := by decide
@[simp] theorem wt_tLp_ne_lDt : tLp ≠ lDt := by decide
@[simp] theorem wt_lDt_ne_tLp : lDt ≠ tLp := by decide
@[simp] theorem wt_tLp_ne_lDg : tLp ≠ lDg := by decide
@[simp] theorem wt_lDg_ne_tLp : lDg ≠ tLp := by decide
@[simp] theorem wt_tLp_ne_lDi : tLp ≠ lDi := by decide
@[simp] theorem wt_lDi_ne_tLp : lDi ≠ tLp := by decide
@[simp] theorem wt_tLp_ne_lRp : tLp ≠ lRp := by decide
@[simp] theorem wt_lRp_ne_tLp : lRp ≠ tLp := by decide
@[simp] theorem wt_tLp_ne_lRn : tLp ≠ lRn := by decide
@[simp] theorem wt_lRn_ne_tLp : lRn ≠ tLp := by decide
@[simp] theorem wt_tLp_ne_kFu : tLp ≠ kFu := by decide
@[simp] theorem wt_kFu_ne_tLp : kFu ≠ tLp := by decide
@[simp] theorem wt_tLp_ne_kD : tLp ≠ kD := by decide
@[simp] theorem wt_kD_ne_tLp : kD ≠ tLp := by decide
@[simp] theorem wt_tLp_ne_sH : tLp ≠ sH := by decide
@[simp] theorem wt_sH_ne_tLp : sH ≠ tLp := by decide
@[simp] theorem wt_tLp_ne_sE : tLp ≠ sE := by decide
@[simp] theorem wt_sE_ne_tLp : sE ≠ tLp := by decide
@[simp] theorem wt_tLp_ne_lFle : tLp ≠ lFle := by decide
@[simp] theorem wt_lFle_ne_tLp : lFle ≠ tLp := by decide
@[simp] theorem wt_tLp_ne_lFls : tLp ≠ lFls := by decide
@[simp] theorem wt_lFls_ne_tLp : lFls ≠ tLp := by decide
@[simp] theorem wt_tLp_ne_lDir : tLp ≠ lDir := by decide
@[simp] theorem wt_lDir_ne_tLp : lDir ≠ tLp := by decide
@[simp] theorem wt_tLp_ne_lKb : tLp ≠ lKb := by decide
@[simp] theorem wt_lKb_ne_tLp : lKb ≠ tLp := by decide
@[simp] theorem wt_tLp_ne_pFu : tLp ≠ pFu := by decide
@[simp] theorem wt_pFu_ne_tLp : pFu ≠ tLp := by decide
@[simp] theorem wt_tLp_ne_pH : tLp ≠ pH := by decide
@[simp] theorem wt_pH_ne_tLp : pH ≠ tLp := by decide
@[simp] theorem wt_tLl_ne_tC : tLl ≠ tC := by decide
@[simp] theorem wt_tLl_ne_tU : tLl ≠ tU := by decide
@[simp] theorem wt_tLl_ne_tW : tLl ≠ tW := by decide
@[simp] theorem wt_tLl_ne_tQ : tLl ≠ tQ := by decide
@[simp] theorem wt_tLl_ne_tT : tLl ≠ tT := by decide
@[simp] theorem wt_tLl_ne_tLp : tLl ≠ tLp := by decide
@[simp] theorem wt_tLl_ne_tM : tLl ≠ tM := by decide
@[simp] theorem wt_tLl_ne_tA : tLl ≠ tA := by decide
@[simp] theorem wt_tLl_ne_tLen : tLl ≠ tLen := by decide
@[simp] theorem wt_tLl_ne_tO : tLl ≠ tO := by decide
@[simp] theorem wt_tLl_ne_tR : tLl ≠ tR := by decide
@[simp] theorem wt_tLl_ne_iC : tLl ≠ iC := by decide
@[simp] theorem wt_tLl_ne_iU : tLl ≠ iU := by decide
@[simp] theorem wt_tLl_ne_iQ : tLl ≠ iQ := by decide
@[simp] theorem wt_tLl_ne_iA : tLl ≠ iA := by decide
@[simp] theorem wt_tLl_ne_iK : tLl ≠ iK := by decide
@[simp] theorem wt_tLl_ne_lFl : tLl ≠ lFl := by decide
@[simp] theorem wt_lFl_ne_tLl : lFl ≠ tLl := by decide
@[simp] theorem wt_tLl_ne_lDh : tLl ≠ lDh := by decide
@[simp] theorem wt_lDh_ne_tLl : lDh ≠ tLl := by decide
@[simp] theorem wt_tLl_ne_lDt : tLl ≠ lDt := by decide
@[simp] theorem wt_lDt_ne_tLl : lDt ≠ tLl := by decide
@[simp] theorem wt_tLl_ne_lDg : tLl ≠ lDg := by decide
@[simp] theorem wt_lDg_ne_tLl : lDg ≠ tLl := by decide
@[simp] theorem wt_tLl_ne_lDi : tLl ≠ lDi := by decide
@[simp] theorem wt_lDi_ne_tLl : lDi ≠ tLl := by decide
@[simp] theorem wt_tLl_ne_lRp : tLl ≠ lRp := by decide
@[simp] theorem wt_lRp_ne_tLl : lRp ≠ tLl := by decide
@[simp] theorem wt_tLl_ne_lRn : tLl ≠ lRn := by decide
@[simp] theorem wt_lRn_ne_tLl : lRn ≠ tLl := by decide
@[simp] theorem wt_tLl_ne_kFu : tLl ≠ kFu := by decide
@[simp] theorem wt_kFu_ne_tLl : kFu ≠ tLl := by decide
@[simp] theorem wt_tLl_ne_kD : tLl ≠ kD := by decide
@[simp] theorem wt_kD_ne_tLl : kD ≠ tLl := by decide
@[simp] theorem wt_tLl_ne_sH : tLl ≠ sH := by decide
@[simp] theorem wt_sH_ne_tLl : sH ≠ tLl := by decide
@[simp] theorem wt_tLl_ne_sE : tLl ≠ sE := by decide
@[simp] theorem wt_sE_ne_tLl : sE ≠ tLl := by decide
@[simp] theorem wt_tLl_ne_lFle : tLl ≠ lFle := by decide
@[simp] theorem wt_lFle_ne_tLl : lFle ≠ tLl := by decide
@[simp] theorem wt_tLl_ne_lFls : tLl ≠ lFls := by decide
@[simp] theorem wt_lFls_ne_tLl : lFls ≠ tLl := by decide
@[simp] theorem wt_tLl_ne_lDir : tLl ≠ lDir := by decide
@[simp] theorem wt_lDir_ne_tLl : lDir ≠ tLl := by decide
@[simp] theorem wt_tLl_ne_lKb : tLl ≠ lKb := by decide
@[simp] theorem wt_lKb_ne_tLl : lKb ≠ tLl := by decide
@[simp] theorem wt_tLl_ne_pFu : tLl ≠ pFu := by decide
@[simp] theorem wt_pFu_ne_tLl : pFu ≠ tLl := by decide
@[simp] theorem wt_tLl_ne_pH : tLl ≠ pH := by decide
@[simp] theorem wt_pH_ne_tLl : pH ≠ tLl := by decide
@[simp] theorem wt_tM_ne_tC : tM ≠ tC := by decide
@[simp] theorem wt_tM_ne_tU : tM ≠ tU := by decide
@[simp] theorem wt_tM_ne_tW : tM ≠ tW := by decide
@[simp] theorem wt_tM_ne_tQ : tM ≠ tQ := by decide
@[simp] theorem wt_tM_ne_tT : tM ≠ tT := by decide
@[simp] theorem wt_tM_ne_tLp : tM ≠ tLp := by decide
@[simp] theorem wt_tM_ne_tLl : tM ≠ tLl := by decide
@[simp] theorem wt_tM_ne_tA : tM ≠ tA := by decide
@[simp] theorem wt_tM_ne_tLen : tM ≠ tLen := by decide
@[simp] theorem wt_tM_ne_tO : tM ≠ tO := by decide
@[simp] theorem wt_tM_ne_tR : tM ≠ tR := by decide
@[simp] theorem wt_tM_ne_iC : tM ≠ iC := by decide
@[simp] theorem wt_tM_ne_iU : tM ≠ iU := by decide
@[simp] theorem wt_tM_ne_iQ : tM ≠ iQ := by decide
@[simp] theorem wt_tM_ne_iA : tM ≠ iA := by decide
@[simp] theorem wt_tM_ne_iK : tM ≠ iK := by decide
@[simp] theorem wt_tM_ne_lFl : tM ≠ lFl := by decide
@[simp] theorem wt_lFl_ne_tM : lFl ≠ tM := by decide
@[simp] theorem wt_tM_ne_lDh : tM ≠ lDh := by decide
@[simp] theorem wt_lDh_ne_tM : lDh ≠ tM := by decide
@[simp] theorem wt_tM_ne_lDt : tM ≠ lDt := by decide
@[simp] theorem wt_lDt_ne_tM : lDt ≠ tM := by decide
@[simp] theorem wt_tM_ne_lDg : tM ≠ lDg := by decide
@[simp] theorem wt_lDg_ne_tM : lDg ≠ tM := by decide
@[simp] theorem wt_tM_ne_lDi : tM ≠ lDi := by decide
@[simp] theorem wt_lDi_ne_tM : lDi ≠ tM := by decide
@[simp] theorem wt_tM_ne_lRp : tM ≠ lRp := by decide
@[simp] theorem wt_lRp_ne_tM : lRp ≠ tM := by decide
@[simp] theorem wt_tM_ne_lRn : tM ≠ lRn := by decide
@[simp] theorem wt_lRn_ne_tM : lRn ≠ tM := by decide
@[simp] theorem wt_tM_ne_kFu : tM ≠ kFu := by decide
@[simp] theorem wt_kFu_ne_tM : kFu ≠ tM := by decide
@[simp] theorem wt_tM_ne_kD : tM ≠ kD := by decide
@[simp] theorem wt_kD_ne_tM : kD ≠ tM := by decide
@[simp] theorem wt_tM_ne_sH : tM ≠ sH := by decide
@[simp] theorem wt_sH_ne_tM : sH ≠ tM := by decide
@[simp] theorem wt_tM_ne_sE : tM ≠ sE := by decide
@[simp] theorem wt_sE_ne_tM : sE ≠ tM := by decide
@[simp] theorem wt_tM_ne_lFle : tM ≠ lFle := by decide
@[simp] theorem wt_lFle_ne_tM : lFle ≠ tM := by decide
@[simp] theorem wt_tM_ne_lFls : tM ≠ lFls := by decide
@[simp] theorem wt_lFls_ne_tM : lFls ≠ tM := by decide
@[simp] theorem wt_tM_ne_lDir : tM ≠ lDir := by decide
@[simp] theorem wt_lDir_ne_tM : lDir ≠ tM := by decide
@[simp] theorem wt_tM_ne_lKb : tM ≠ lKb := by decide
@[simp] theorem wt_lKb_ne_tM : lKb ≠ tM := by decide
@[simp] theorem wt_tM_ne_pFu : tM ≠ pFu := by decide
@[simp] theorem wt_pFu_ne_tM : pFu ≠ tM := by decide
@[simp] theorem wt_tM_ne_pH : tM ≠ pH := by decide
@[simp] theorem wt_pH_ne_tM : pH ≠ tM := by decide
@[simp] theorem wt_tA_ne_tC : tA ≠ tC := by decide
@[simp] theorem wt_tA_ne_tU : tA ≠ tU := by decide
@[simp] theorem wt_tA_ne_tW : tA ≠ tW := by decide
@[simp] theorem wt_tA_ne_tQ : tA ≠ tQ := by decide
@[simp] theorem wt_tA_ne_tT : tA ≠ tT := by decide
@[simp] theorem wt_tA_ne_tLp : tA ≠ tLp := by decide
@[simp] theorem wt_tA_ne_tLl : tA ≠ tLl := by decide
@[simp] theorem wt_tA_ne_tM : tA ≠ tM := by decide
@[simp] theorem wt_tA_ne_tLen : tA ≠ tLen := by decide
@[simp] theorem wt_tA_ne_tO : tA ≠ tO := by decide
@[simp] theorem wt_tA_ne_tR : tA ≠ tR := by decide
@[simp] theorem wt_tA_ne_iC : tA ≠ iC := by decide
@[simp] theorem wt_tA_ne_iU : tA ≠ iU := by decide
@[simp] theorem wt_tA_ne_iQ : tA ≠ iQ := by decide
@[simp] theorem wt_tA_ne_iA : tA ≠ iA := by decide
@[simp] theorem wt_tA_ne_iK : tA ≠ iK := by decide
@[simp] theorem wt_tA_ne_lFl : tA ≠ lFl := by decide
@[simp] theorem wt_lFl_ne_tA : lFl ≠ tA := by decide
@[simp] theorem wt_tA_ne_lDh : tA ≠ lDh := by decide
@[simp] theorem wt_lDh_ne_tA : lDh ≠ tA := by decide
@[simp] theorem wt_tA_ne_lDt : tA ≠ lDt := by decide
@[simp] theorem wt_lDt_ne_tA : lDt ≠ tA := by decide
@[simp] theorem wt_tA_ne_lDg : tA ≠ lDg := by decide
@[simp] theorem wt_lDg_ne_tA : lDg ≠ tA := by decide
@[simp] theorem wt_tA_ne_lDi : tA ≠ lDi := by decide
@[simp] theorem wt_lDi_ne_tA : lDi ≠ tA := by decide
@[simp] theorem wt_tA_ne_lRp : tA ≠ lRp := by decide
@[simp] theorem wt_lRp_ne_tA : lRp ≠ tA := by decide
@[simp] theorem wt_tA_ne_lRn : tA ≠ lRn := by decide
@[simp] theorem wt_lRn_ne_tA : lRn ≠ tA := by decide
@[simp] theorem wt_tA_ne_kFu : tA ≠ kFu := by decide
@[simp] theorem wt_kFu_ne_tA : kFu ≠ tA := by decide
@[simp] theorem wt_tA_ne_kD : tA ≠ kD := by decide
@[simp] theorem wt_kD_ne_tA : kD ≠ tA := by decide
@[simp] theorem wt_tA_ne_sH : tA ≠ sH := by decide
@[simp] theorem wt_sH_ne_tA : sH ≠ tA := by decide
@[simp] theorem wt_tA_ne_sE : tA ≠ sE := by decide
@[simp] theorem wt_sE_ne_tA : sE ≠ tA := by decide
@[simp] theorem wt_tA_ne_lFle : tA ≠ lFle := by decide
@[simp] theorem wt_lFle_ne_tA : lFle ≠ tA := by decide
@[simp] theorem wt_tA_ne_lFls : tA ≠ lFls := by decide
@[simp] theorem wt_lFls_ne_tA : lFls ≠ tA := by decide
@[simp] theorem wt_tA_ne_lDir : tA ≠ lDir := by decide
@[simp] theorem wt_lDir_ne_tA : lDir ≠ tA := by decide
@[simp] theorem wt_tA_ne_lKb : tA ≠ lKb := by decide
@[simp] theorem wt_lKb_ne_tA : lKb ≠ tA := by decide
@[simp] theorem wt_tA_ne_pFu : tA ≠ pFu := by decide
@[simp] theorem wt_pFu_ne_tA : pFu ≠ tA := by decide
@[simp] theorem wt_tA_ne_pH : tA ≠ pH := by decide
@[simp] theorem wt_pH_ne_tA : pH ≠ tA := by decide
@[simp] theorem wt_tLen_ne_tC : tLen ≠ tC := by decide
@[simp] theorem wt_tLen_ne_tU : tLen ≠ tU := by decide
@[simp] theorem wt_tLen_ne_tW : tLen ≠ tW := by decide
@[simp] theorem wt_tLen_ne_tQ : tLen ≠ tQ := by decide
@[simp] theorem wt_tLen_ne_tT : tLen ≠ tT := by decide
@[simp] theorem wt_tLen_ne_tLp : tLen ≠ tLp := by decide
@[simp] theorem wt_tLen_ne_tLl : tLen ≠ tLl := by decide
@[simp] theorem wt_tLen_ne_tM : tLen ≠ tM := by decide
@[simp] theorem wt_tLen_ne_tA : tLen ≠ tA := by decide
@[simp] theorem wt_tLen_ne_tO : tLen ≠ tO := by decide
@[simp] theorem wt_tLen_ne_tR : tLen ≠ tR := by decide
@[simp] theorem wt_tLen_ne_iC : tLen ≠ iC := by decide
@[simp] theorem wt_tLen_ne_iU : tLen ≠ iU := by decide
@[simp] theorem wt_tLen_ne_iQ : tLen ≠ iQ := by decide
@[simp] theorem wt_tLen_ne_iA : tLen ≠ iA := by decide
@[simp] theorem wt_tLen_ne_iK : tLen ≠ iK := by decide
@[simp] theorem wt_tLen_ne_lFl : tLen ≠ lFl := by decide
@[simp] theorem wt_lFl_ne_tLen : lFl ≠ tLen := by decide
@[simp] theorem wt_tLen_ne_lDh : tLen ≠ lDh := by decide
@[simp] theorem wt_lDh_ne_tLen : lDh ≠ tLen := by decide
@[simp] theorem wt_tLen_ne_lDt : tLen ≠ lDt := by decide
@[simp] theorem wt_lDt_ne_tLen : lDt ≠ tLen := by decide
@[simp] theorem wt_tLen_ne_lDg : tLen ≠ lDg := by decide
@[simp] theorem wt_lDg_ne_tLen : lDg ≠ tLen := by decide
@[simp] theorem wt_tLen_ne_lDi : tLen ≠ lDi := by decide
@[simp] theorem wt_lDi_ne_tLen : lDi ≠ tLen := by decide
@[simp] theorem wt_tLen_ne_lRp : tLen ≠ lRp := by decide
@[simp] theorem wt_lRp_ne_tLen : lRp ≠ tLen := by decide
@[simp] theorem wt_tLen_ne_lRn : tLen ≠ lRn := by decide
@[simp] theorem wt_lRn_ne_tLen : lRn ≠ tLen := by decide
@[simp] theorem wt_tLen_ne_kFu : tLen ≠ kFu := by decide
@[simp] theorem wt_kFu_ne_tLen : kFu ≠ tLen := by decide
@[simp] theorem wt_tLen_ne_kD : tLen ≠ kD := by decide
@[simp] theorem wt_kD_ne_tLen : kD ≠ tLen := by decide
@[simp] theorem wt_tLen_ne_sH : tLen ≠ sH := by decide
@[simp] theorem wt_sH_ne_tLen : sH ≠ tLen := by decide
@[simp] theorem wt_tLen_ne_sE : tLen ≠ sE := by decide
@[simp] theorem wt_sE_ne_tLen : sE ≠ tLen := by decide
@[simp] theorem wt_tLen_ne_lFle : tLen ≠ lFle := by decide
@[simp] theorem wt_lFle_ne_tLen : lFle ≠ tLen := by decide
@[simp] theorem wt_tLen_ne_lFls : tLen ≠ lFls := by decide
@[simp] theorem wt_lFls_ne_tLen : lFls ≠ tLen := by decide
@[simp] theorem wt_tLen_ne_lDir : tLen ≠ lDir := by decide
@[simp] theorem wt_lDir_ne_tLen : lDir ≠ tLen := by decide
@[simp] theorem wt_tLen_ne_lKb : tLen ≠ lKb := by decide
@[simp] theorem wt_lKb_ne_tLen : lKb ≠ tLen := by decide
@[simp] theorem wt_tLen_ne_pFu : tLen ≠ pFu := by decide
@[simp] theorem wt_pFu_ne_tLen : pFu ≠ tLen := by decide
@[simp] theorem wt_tLen_ne_pH : tLen ≠ pH := by decide
@[simp] theorem wt_pH_ne_tLen : pH ≠ tLen := by decide
@[simp] theorem wt_tO_ne_tC : tO ≠ tC := by decide
@[simp] theorem wt_tO_ne_tU : tO ≠ tU := by decide
@[simp] theorem wt_tO_ne_tW : tO ≠ tW := by decide
@[simp] theorem wt_tO_ne_tQ : tO ≠ tQ := by decide
@[simp] theorem wt_tO_ne_tT : tO ≠ tT := by decide
@[simp] theorem wt_tO_ne_tLp : tO ≠ tLp := by decide
@[simp] theorem wt_tO_ne_tLl : tO ≠ tLl := by decide
@[simp] theorem wt_tO_ne_tM : tO ≠ tM := by decide
@[simp] theorem wt_tO_ne_tA : tO ≠ tA := by decide
@[simp] theorem wt_tO_ne_tLen : tO ≠ tLen := by decide
@[simp] theorem wt_tO_ne_tR : tO ≠ tR := by decide
@[simp] theorem wt_tO_ne_iC : tO ≠ iC := by decide
@[simp] theorem wt_tO_ne_iU : tO ≠ iU := by decide
@[simp] theorem wt_tO_ne_iQ : tO ≠ iQ := by decide
@[simp] theorem wt_tO_ne_iA : tO ≠ iA := by decide
@[simp] theorem wt_tO_ne_iK : tO ≠ iK := by decide
@[simp] theorem wt_tO_ne_lFl : tO ≠ lFl := by decide
@[simp] theorem wt_lFl_ne_tO : lFl ≠ tO := by decide
@[simp] theorem wt_tO_ne_lDh : tO ≠ lDh := by decide
@[simp] theorem wt_lDh_ne_tO : lDh ≠ tO := by decide
@[simp] theorem wt_tO_ne_lDt : tO ≠ lDt := by decide
@[simp] theorem wt_lDt_ne_tO : lDt ≠ tO := by decide
@[simp] theorem wt_tO_ne_lDg : tO ≠ lDg := by decide
@[simp] theorem wt_lDg_ne_tO : lDg ≠ tO := by decide
@[simp] theorem wt_tO_ne_lDi : tO ≠ lDi := by decide
@[simp] theorem wt_lDi_ne_tO : lDi ≠ tO := by decide
@[simp] theorem wt_tO_ne_lRp : tO ≠ lRp := by decide
@[simp] theorem wt_lRp_ne_tO : lRp ≠ tO := by decide
@[simp] theorem wt_tO_ne_lRn : tO ≠ lRn := by decide
@[simp] theorem wt_lRn_ne_tO : lRn ≠ tO := by decide
@[simp] theorem wt_tO_ne_kFu : tO ≠ kFu := by decide
@[simp] theorem wt_kFu_ne_tO : kFu ≠ tO := by decide
@[simp] theorem wt_tO_ne_kD : tO ≠ kD := by decide
@[simp] theorem wt_kD_ne_tO : kD ≠ tO := by decide
@[simp] theorem wt_tO_ne_sH : tO ≠ sH := by decide
@[simp] theorem wt_sH_ne_tO : sH ≠ tO := by decide
@[simp] theorem wt_tO_ne_sE : tO ≠ sE := by decide
@[simp] theorem wt_sE_ne_tO : sE ≠ tO := by decide
@[simp] theorem wt_tO_ne_lFle : tO ≠ lFle := by decide
@[simp] theorem wt_lFle_ne_tO : lFle ≠ tO := by decide
@[simp] theorem wt_tO_ne_lFls : tO ≠ lFls := by decide
@[simp] theorem wt_lFls_ne_tO : lFls ≠ tO := by decide
@[simp] theorem wt_tO_ne_lDir : tO ≠ lDir := by decide
@[simp] theorem wt_lDir_ne_tO : lDir ≠ tO := by decide
@[simp] theorem wt_tO_ne_lKb : tO ≠ lKb := by decide
@[simp] theorem wt_lKb_ne_tO : lKb ≠ tO := by decide
@[simp] theorem wt_tO_ne_pFu : tO ≠ pFu := by decide
@[simp] theorem wt_pFu_ne_tO : pFu ≠ tO := by decide
@[simp] theorem wt_tO_ne_pH : tO ≠ pH := by decide
@[simp] theorem wt_pH_ne_tO : pH ≠ tO := by decide
@[simp] theorem wt_tR_ne_tC : tR ≠ tC := by decide
@[simp] theorem wt_tR_ne_tU : tR ≠ tU := by decide
@[simp] theorem wt_tR_ne_tW : tR ≠ tW := by decide
@[simp] theorem wt_tR_ne_tQ : tR ≠ tQ := by decide
@[simp] theorem wt_tR_ne_tT : tR ≠ tT := by decide
@[simp] theorem wt_tR_ne_tLp : tR ≠ tLp := by decide
@[simp] theorem wt_tR_ne_tLl : tR ≠ tLl := by decide
@[simp] theorem wt_tR_ne_tM : tR ≠ tM := by decide
@[simp] theorem wt_tR_ne_tA : tR ≠ tA := by decide
@[simp] theorem wt_tR_ne_tLen : tR ≠ tLen := by decide
@[simp] theorem wt_tR_ne_tO : tR ≠ tO := by decide
@[simp] theorem wt_tR_ne_iC : tR ≠ iC := by decide
@[simp] theorem wt_tR_ne_iU : tR ≠ iU := by decide
@[simp] theorem wt_tR_ne_iQ : tR ≠ iQ := by decide
@[simp] theorem wt_tR_ne_iA : tR ≠ iA := by decide
@[simp] theorem wt_tR_ne_iK : tR ≠ iK := by decide
@[simp] theorem wt_tR_ne_lFl : tR ≠ lFl := by decide
@[simp] theorem wt_lFl_ne_tR : lFl ≠ tR := by decide
@[simp] theorem wt_tR_ne_lDh : tR ≠ lDh := by decide
@[simp] theorem wt_lDh_ne_tR : lDh ≠ tR := by decide
@[simp] theorem wt_tR_ne_lDt : tR ≠ lDt := by decide
@[simp] theorem wt_lDt_ne_tR : lDt ≠ tR := by decide
@[simp] theorem wt_tR_ne_lDg : tR ≠ lDg := by decide
@[simp] theorem wt_lDg_ne_tR : lDg ≠ tR := by decide
@[simp] theorem wt_tR_ne_lDi : tR ≠ lDi := by decide
@[simp] theorem wt_lDi_ne_tR : lDi ≠ tR := by decide
@[simp] theorem wt_tR_ne_lRp : tR ≠ lRp := by decide
@[simp] theorem wt_lRp_ne_tR : lRp ≠ tR := by decide
@[simp] theorem wt_tR_ne_lRn : tR ≠ lRn := by decide
@[simp] theorem wt_lRn_ne_tR : lRn ≠ tR := by decide
@[simp] theorem wt_tR_ne_kFu : tR ≠ kFu := by decide
@[simp] theorem wt_kFu_ne_tR : kFu ≠ tR := by decide
@[simp] theorem wt_tR_ne_kD : tR ≠ kD := by decide
@[simp] theorem wt_kD_ne_tR : kD ≠ tR := by decide
@[simp] theorem wt_tR_ne_sH : tR ≠ sH := by decide
@[simp] theorem wt_sH_ne_tR : sH ≠ tR := by decide
@[simp] theorem wt_tR_ne_sE : tR ≠ sE := by decide
@[simp] theorem wt_sE_ne_tR : sE ≠ tR := by decide
@[simp] theorem wt_tR_ne_lFle : tR ≠ lFle := by decide
@[simp] theorem wt_lFle_ne_tR : lFle ≠ tR := by decide
@[simp] theorem wt_tR_ne_lFls : tR ≠ lFls := by decide
@[simp] theorem wt_lFls_ne_tR : lFls ≠ tR := by decide
@[simp] theorem wt_tR_ne_lDir : tR ≠ lDir := by decide
@[simp] theorem wt_lDir_ne_tR : lDir ≠ tR := by decide
@[simp] theorem wt_tR_ne_lKb : tR ≠ lKb := by decide
@[simp] theorem wt_lKb_ne_tR : lKb ≠ tR := by decide
@[simp] theorem wt_tR_ne_pFu : tR ≠ pFu := by decide
@[simp] theorem wt_pFu_ne_tR : pFu ≠ tR := by decide
@[simp] theorem wt_tR_ne_pH : tR ≠ pH := by decide
@[simp] theorem wt_pH_ne_tR : pH ≠ tR := by decide
@[simp] theorem wt_iC_ne_tC : iC ≠ tC := by decide
@[simp] theorem wt_iC_ne_tU : iC ≠ tU := by decide
@[simp] theorem wt_iC_ne_tW : iC ≠ tW := by decide
@[simp] theorem wt_iC_ne_tQ : iC ≠ tQ := by decide
@[simp] theorem wt_iC_ne_tT : iC ≠ tT := by decide
@[simp] theorem wt_iC_ne_tLp : iC ≠ tLp := by decide
@[simp] theorem wt_iC_ne_tLl : iC ≠ tLl := by decide
@[simp] theorem wt_iC_ne_tM : iC ≠ tM := by decide
@[simp] theorem wt_iC_ne_tA : iC ≠ tA := by decide
@[simp] theorem wt_iC_ne_tLen : iC ≠ tLen := by decide
@[simp] theorem wt_iC_ne_tO : iC ≠ tO := by decide
@[simp] theorem wt_iC_ne_tR : iC ≠ tR := by decide
@[simp] theorem wt_iC_ne_iU : iC ≠ iU := by decide
@[simp] theorem wt_iC_ne_iQ : iC ≠ iQ := by decide
@[simp] theorem wt_iC_ne_iA : iC ≠ iA := by decide
@[simp] theorem wt_iC_ne_iK : iC ≠ iK := by decide
@[simp] theorem wt_iC_ne_lFl : iC ≠ lFl := by decide
@[simp] theorem wt_lFl_ne_iC : lFl ≠ iC := by decide
@[simp] theorem wt_iC_ne_lDh : iC ≠ lDh := by decide
@[simp] theorem wt_lDh_ne_iC : lDh ≠ iC := by decide
@[simp] theorem wt_iC_ne_lDt : iC ≠ lDt := by decide
@[simp] theorem wt_lDt_ne_iC : lDt ≠ iC := by decide
@[simp] theorem wt_iC_ne_lDg : iC ≠ lDg := by decide
@[simp] theorem wt_lDg_ne_iC : lDg ≠ iC := by decide
@[simp] theorem wt_iC_ne_lDi : iC ≠ lDi := by decide
@[simp] theorem wt_lDi_ne_iC : lDi ≠ iC := by decide
@[simp] theorem wt_iC_ne_lRp : iC ≠ lRp := by decide
@[simp] theorem wt_lRp_ne_iC : lRp ≠ iC := by decide
@[simp] theorem wt_iC_ne_lRn : iC ≠ lRn := by decide
@[simp] theorem wt_lRn_ne_iC : lRn ≠ iC := by decide
@[simp] theorem wt_iC_ne_kFu : iC ≠ kFu := by decide
@[simp] theorem wt_kFu_ne_iC : kFu ≠ iC := by decide
@[simp] theorem wt_iC_ne_kD : iC ≠ kD := by decide
@[simp] theorem wt_kD_ne_iC : kD ≠ iC := by decide
@[simp] theorem wt_iC_ne_sH : iC ≠ sH := by decide
@[simp] theorem wt_sH_ne_iC : sH ≠ iC := by decide
@[simp] theorem wt_iC_ne_sE : iC ≠ sE := by decide
@[simp] theorem wt_sE_ne_iC : sE ≠ iC := by decide
@[simp] theorem wt_iC_ne_lFle : iC ≠ lFle := by decide
@[simp] theorem wt_lFle_ne_iC : lFle ≠ iC := by decide
@[simp] theorem wt_iC_ne_lFls : iC ≠ lFls := by decide
@[simp] theorem wt_lFls_ne_iC : lFls ≠ iC := by decide
@[simp] theorem wt_iC_ne_lDir : iC ≠ lDir := by decide
@[simp] theorem wt_lDir_ne_iC : lDir ≠ iC := by decide
@[simp] theorem wt_iC_ne_lKb : iC ≠ lKb := by decide
@[simp] theorem wt_lKb_ne_iC : lKb ≠ iC := by decide
@[simp] theorem wt_iC_ne_pFu : iC ≠ pFu := by decide
@[simp] theorem wt_pFu_ne_iC : pFu ≠ iC := by decide
@[simp] theorem wt_iC_ne_pH : iC ≠ pH := by decide
@[simp] theorem wt_pH_ne_iC : pH ≠ iC := by decide
@[simp] theorem wt_iU_ne_tC : iU ≠ tC := by decide
@[simp] theorem wt_iU_ne_tU : iU ≠ tU := by decide
@[simp] theorem wt_iU_ne_tW : iU ≠ tW := by decide
@[simp] theorem wt_iU_ne_tQ : iU ≠ tQ := by decide
@[simp] theorem wt_iU_ne_tT : iU ≠ tT := by decide
@[simp] theorem wt_iU_ne_tLp : iU ≠ tLp := by decide
@[simp] theorem wt_iU_ne_tLl : iU ≠ tLl := by decide
@[simp] theorem wt_iU_ne_tM : iU ≠ tM := by decide
@[simp] theorem wt_iU_ne_tA : iU ≠ tA := by decide
@[simp] theorem wt_iU_ne_tLen : iU ≠ tLen := by decide
@[simp] theorem wt_iU_ne_tO : iU ≠ tO := by decide
@[simp] theorem wt_iU_ne_tR : iU ≠ tR := by decide
@[simp] theorem wt_iU_ne_iC : iU ≠ iC := by decide
@[simp] theorem wt_iU_ne_iQ : iU ≠ iQ := by decide
@[simp] theorem wt_iU_ne_iA : iU ≠ iA := by decide
@[simp] theorem wt_iU_ne_iK : iU ≠ iK := by decide
@[simp] theorem wt_iU_ne_lFl : iU ≠ lFl := by decide
@[simp] theorem wt_lFl_ne_iU : lFl ≠ iU := by decide
@[simp] theorem wt_iU_ne_lDh : iU ≠ lDh := by decide
@[simp] theorem wt_lDh_ne_iU : lDh ≠ iU := by decide
@[simp] theorem wt_iU_ne_lDt : iU ≠ lDt := by decide
@[simp] theorem wt_lDt_ne_iU : lDt ≠ iU := by decide
@[simp] theorem wt_iU_ne_lDg : iU ≠ lDg := by decide
@[simp] theorem wt_lDg_ne_iU : lDg ≠ iU := by decide
@[simp] theorem wt_iU_ne_lDi : iU ≠ lDi := by decide
@[simp] theorem wt_lDi_ne_iU : lDi ≠ iU := by decide
@[simp] theorem wt_iU_ne_lRp : iU ≠ lRp := by decide
@[simp] theorem wt_lRp_ne_iU : lRp ≠ iU := by decide
@[simp] theorem wt_iU_ne_lRn : iU ≠ lRn := by decide
@[simp] theorem wt_lRn_ne_iU : lRn ≠ iU := by decide
@[simp] theorem wt_iU_ne_kFu : iU ≠ kFu := by decide
@[simp] theorem wt_kFu_ne_iU : kFu ≠ iU := by decide
@[simp] theorem wt_iU_ne_kD : iU ≠ kD := by decide
@[simp] theorem wt_kD_ne_iU : kD ≠ iU := by decide
@[simp] theorem wt_iU_ne_sH : iU ≠ sH := by decide
@[simp] theorem wt_sH_ne_iU : sH ≠ iU := by decide
@[simp] theorem wt_iU_ne_sE : iU ≠ sE := by decide
@[simp] theorem wt_sE_ne_iU : sE ≠ iU := by decide
@[simp] theorem wt_iU_ne_lFle : iU ≠ lFle := by decide
@[simp] theorem wt_lFle_ne_iU : lFle ≠ iU := by decide
@[simp] theorem wt_iU_ne_lFls : iU ≠ lFls := by decide
@[simp] theorem wt_lFls_ne_iU : lFls ≠ iU := by decide
@[simp] theorem wt_iU_ne_lDir : iU ≠ lDir := by decide
@[simp] theorem wt_lDir_ne_iU : lDir ≠ iU := by decide
@[simp] theorem wt_iU_ne_lKb : iU ≠ lKb := by decide
@[simp] theorem wt_lKb_ne_iU : lKb ≠ iU := by decide
@[simp] theorem wt_iU_ne_pFu : iU ≠ pFu := by decide
@[simp] theorem wt_pFu_ne_iU : pFu ≠ iU := by decide
@[simp] theorem wt_iU_ne_pH : iU ≠ pH := by decide
@[simp] theorem wt_pH_ne_iU : pH ≠ iU := by decide
@[simp] theorem wt_iQ_ne_tC : iQ ≠ tC := by decide
@[simp] theorem wt_iQ_ne_tU : iQ ≠ tU := by decide
@[simp] theorem wt_iQ_ne_tW : iQ ≠ tW := by decide
@[simp] theorem wt_iQ_ne_tQ : iQ ≠ tQ := by decide
@[simp] theorem wt_iQ_ne_tT : iQ ≠ tT := by decide
@[simp] theorem wt_iQ_ne_tLp : iQ ≠ tLp := by decide
@[simp] theorem wt_iQ_ne_tLl : iQ ≠ tLl := by decide
@[simp] theorem wt_iQ_ne_tM : iQ ≠ tM := by decide
@[simp] theorem wt_iQ_ne_tA : iQ ≠ tA := by decide
@[simp] theorem wt_iQ_ne_tLen : iQ ≠ tLen := by decide
@[simp] theorem wt_iQ_ne_tO : iQ ≠ tO := by decide
@[simp] theorem wt_iQ_ne_tR : iQ ≠ tR := by decide
@[simp] theorem wt_iQ_ne_iC : iQ ≠ iC := by decide
@[simp] theorem wt_iQ_ne_iU : iQ ≠ iU := by decide
@[simp] theorem wt_iQ_ne_iA : iQ ≠ iA := by decide
@[simp] theorem wt_iQ_ne_iK : iQ ≠ iK := by decide
@[simp] theorem wt_iQ_ne_lFl : iQ ≠ lFl := by decide
@[simp] theorem wt_lFl_ne_iQ : lFl ≠ iQ := by decide
@[simp] theorem wt_iQ_ne_lDh : iQ ≠ lDh := by decide
@[simp] theorem wt_lDh_ne_iQ : lDh ≠ iQ := by decide
@[simp] theorem wt_iQ_ne_lDt : iQ ≠ lDt := by decide
@[simp] theorem wt_lDt_ne_iQ : lDt ≠ iQ := by decide
@[simp] theorem wt_iQ_ne_lDg : iQ ≠ lDg := by decide
@[simp] theorem wt_lDg_ne_iQ : lDg ≠ iQ := by decide
@[simp] theorem wt_iQ_ne_lDi : iQ ≠ lDi := by decide
@[simp] theorem wt_lDi_ne_iQ : lDi ≠ iQ := by decide
@[simp] theorem wt_iQ_ne_lRp : iQ ≠ lRp := by decide
@[simp] theorem wt_lRp_ne_iQ : lRp ≠ iQ := by decide
@[simp] theorem wt_iQ_ne_lRn : iQ ≠ lRn := by decide
@[simp] theorem wt_lRn_ne_iQ : lRn ≠ iQ := by decide
@[simp] theorem wt_iQ_ne_kFu : iQ ≠ kFu := by decide
@[simp] theorem wt_kFu_ne_iQ : kFu ≠ iQ := by decide
@[simp] theorem wt_iQ_ne_kD : iQ ≠ kD := by decide
@[simp] theorem wt_kD_ne_iQ : kD ≠ iQ := by decide
@[simp] theorem wt_iQ_ne_sH : iQ ≠ sH := by decide
@[simp] theorem wt_sH_ne_iQ : sH ≠ iQ := by decide
@[simp] theorem wt_iQ_ne_sE : iQ ≠ sE := by decide
@[simp] theorem wt_sE_ne_iQ : sE ≠ iQ := by decide
@[simp] theorem wt_iQ_ne_lFle : iQ ≠ lFle := by decide
@[simp] theorem wt_lFle_ne_iQ : lFle ≠ iQ := by decide
@[simp] theorem wt_iQ_ne_lFls : iQ ≠ lFls := by decide
@[simp] theorem wt_lFls_ne_iQ : lFls ≠ iQ := by decide
@[simp] theorem wt_iQ_ne_lDir : iQ ≠ lDir := by decide
@[simp] theorem wt_lDir_ne_iQ : lDir ≠ iQ := by decide
@[simp] theorem wt_iQ_ne_lKb : iQ ≠ lKb := by decide
@[simp] theorem wt_lKb_ne_iQ : lKb ≠ iQ := by decide
@[simp] theorem wt_iQ_ne_pFu : iQ ≠ pFu := by decide
@[simp] theorem wt_pFu_ne_iQ : pFu ≠ iQ := by decide
@[simp] theorem wt_iQ_ne_pH : iQ ≠ pH := by decide
@[simp] theorem wt_pH_ne_iQ : pH ≠ iQ := by decide
@[simp] theorem wt_iA_ne_tC : iA ≠ tC := by decide
@[simp] theorem wt_iA_ne_tU : iA ≠ tU := by decide
@[simp] theorem wt_iA_ne_tW : iA ≠ tW := by decide
@[simp] theorem wt_iA_ne_tQ : iA ≠ tQ := by decide
@[simp] theorem wt_iA_ne_tT : iA ≠ tT := by decide
@[simp] theorem wt_iA_ne_tLp : iA ≠ tLp := by decide
@[simp] theorem wt_iA_ne_tLl : iA ≠ tLl := by decide
@[simp] theorem wt_iA_ne_tM : iA ≠ tM := by decide
@[simp] theorem wt_iA_ne_tA : iA ≠ tA := by decide
@[simp] theorem wt_iA_ne_tLen : iA ≠ tLen := by decide
@[simp] theorem wt_iA_ne_tO : iA ≠ tO := by decide
@[simp] theorem wt_iA_ne_tR : iA ≠ tR := by decide
@[simp] theorem wt_iA_ne_iC : iA ≠ iC := by decide
@[simp] theorem wt_iA_ne_iU : iA ≠ iU := by decide
@[simp] theorem wt_iA_ne_iQ : iA ≠ iQ := by decide
@[simp] theorem wt_iA_ne_iK : iA ≠ iK := by decide
@[simp] theorem wt_iA_ne_lFl : iA ≠ lFl := by decide
@[simp] theorem wt_lFl_ne_iA : lFl ≠ iA := by decide
@[simp] theorem wt_iA_ne_lDh : iA ≠ lDh := by decide
@[simp] theorem wt_lDh_ne_iA : lDh ≠ iA := by decide
@[simp] theorem wt_iA_ne_lDt : iA ≠ lDt := by decide
@[simp] theorem wt_lDt_ne_iA : lDt ≠ iA := by decide
@[simp] theorem wt_iA_ne_lDg : iA ≠ lDg := by decide
@[simp] theorem wt_lDg_ne_iA : lDg ≠ iA := by decide
@[simp] theorem wt_iA_ne_lDi : iA ≠ lDi := by decide
@[simp] theorem wt_lDi_ne_iA : lDi ≠ iA := by decide
@[simp] theorem wt_iA_ne_lRp : iA ≠ lRp := by decide
@[simp] theorem wt_lRp_ne_iA : lRp ≠ iA := by decide
@[simp] theorem wt_iA_ne_lRn : iA ≠ lRn := by decide
@[simp] theorem wt_lRn_ne_iA : lRn ≠ iA := by decide
@[simp] theorem wt_iA_ne_kFu : iA ≠ kFu := by decide
@[simp] theorem wt_kFu_ne_iA : kFu ≠ iA := by decide
@[simp] theorem wt_iA_ne_kD : iA ≠ kD := by decide
@[simp] theorem wt_kD_ne_iA : kD ≠ iA := by decide
@[simp] theorem wt_iA_ne_sH : iA ≠ sH := by decide
@[simp] theorem wt_sH_ne_iA : sH ≠ iA := by decide
@[simp] theorem wt_iA_ne_sE : iA ≠ sE := by decide
@[simp] theorem wt_sE_ne_iA : sE ≠ iA := by decide
@[simp] theorem wt_iA_ne_lFle : iA ≠ lFle := by decide
@[simp] theorem wt_lFle_ne_iA : lFle ≠ iA := by decide
@[simp] theorem wt_iA_ne_lFls : iA ≠ lFls := by decide
@[simp] theorem wt_lFls_ne_iA : lFls ≠ iA := by decide
@[simp] theorem wt_iA_ne_lDir : iA ≠ lDir := by decide
@[simp] theorem wt_lDir_ne_iA : lDir ≠ iA := by decide
@[simp] theorem wt_iA_ne_lKb : iA ≠ lKb := by decide
@[simp] theorem wt_lKb_ne_iA : lKb ≠ iA := by decide
@[simp] theorem wt_iA_ne_pFu : iA ≠ pFu := by decide
@[simp] theorem wt_pFu_ne_iA : pFu ≠ iA := by decide
@[simp] theorem wt_iA_ne_pH : iA ≠ pH := by decide
@[simp] theorem wt_pH_ne_iA : pH ≠ iA := by decide
@[simp] theorem wt_iK_ne_tC : iK ≠ tC := by decide
@[simp] theorem wt_iK_ne_tU : iK ≠ tU := by decide
@[simp] theorem wt_iK_ne_tW : iK ≠ tW := by decide
@[simp] theorem wt_iK_ne_tQ : iK ≠ tQ := by decide
@[simp] theorem wt_iK_ne_tT : iK ≠ tT := by decide
@[simp] theorem wt_iK_ne_tLp : iK ≠ tLp := by decide
@[simp] theorem wt_iK_ne_tLl : iK ≠ tLl := by decide
@[simp] theorem wt_iK_ne_tM : iK ≠ tM := by decide
@[simp] theorem wt_iK_ne_tA : iK ≠ tA := by decide
@[simp] theorem wt_iK_ne_tLen : iK ≠ tLen := by decide
@[simp] theorem wt_iK_ne_tO : iK ≠ tO := by decide
@[simp] theorem wt_iK_ne_tR : iK ≠ tR := by decide
@[simp] theorem wt_iK_ne_iC : iK ≠ iC := by decide
@[simp] theorem wt_iK_ne_iU : iK ≠ iU := by decide
@[simp] theorem wt_iK_ne_iQ : iK ≠ iQ := by decide
@[simp] theorem wt_iK_ne_iA : iK ≠ iA := by decide
@[simp] theorem wt_iK_ne_lFl : iK ≠ lFl := by decide
@[simp] theorem wt_lFl_ne_iK : lFl ≠ iK := by decide
@[simp] theorem wt_iK_ne_lDh : iK ≠ lDh := by decide
@[simp] theorem wt_lDh_ne_iK : lDh ≠ iK := by decide
@[simp] theorem wt_iK_ne_lDt : iK ≠ lDt := by decide
@[simp] theorem wt_lDt_ne_iK : lDt ≠ iK := by decide
@[simp] theorem wt_iK_ne_lDg : iK ≠ lDg := by decide
@[simp] theorem wt_lDg_ne_iK : lDg ≠ iK := by decide
@[simp] theorem wt_iK_ne_lDi : iK ≠ lDi := by decide
@[simp] theorem wt_lDi_ne_iK : lDi ≠ iK := by decide
@[simp] theorem wt_iK_ne_lRp : iK ≠ lRp := by decide
@[simp] theorem wt_lRp_ne_iK : lRp ≠ iK := by decide
@[simp] theorem wt_iK_ne_lRn : iK ≠ lRn := by decide
@[simp] theorem wt_lRn_ne_iK : lRn ≠ iK := by decide
@[simp] theorem wt_iK_ne_kFu : iK ≠ kFu := by decide
@[simp] theorem wt_kFu_ne_iK : kFu ≠ iK := by decide
@[simp] theorem wt_iK_ne_kD : iK ≠ kD := by decide
@[simp] theorem wt_kD_ne_iK : kD ≠ iK := by decide
@[simp] theorem wt_iK_ne_sH : iK ≠ sH := by decide
@[simp] theorem wt_sH_ne_iK : sH ≠ iK := by decide
@[simp] theorem wt_iK_ne_sE : iK ≠ sE := by decide
@[simp] theorem wt_sE_ne_iK : sE ≠ iK := by decide
@[simp] theorem wt_iK_ne_lFle : iK ≠ lFle := by decide
@[simp] theorem wt_lFle_ne_iK : lFle ≠ iK := by decide
@[simp] theorem wt_iK_ne_lFls : iK ≠ lFls := by decide
@[simp] theorem wt_lFls_ne_iK : lFls ≠ iK := by decide
@[simp] theorem wt_iK_ne_lDir : iK ≠ lDir := by decide
@[simp] theorem wt_lDir_ne_iK : lDir ≠ iK := by decide
@[simp] theorem wt_iK_ne_lKb : iK ≠ lKb := by decide
@[simp] theorem wt_lKb_ne_iK : lKb ≠ iK := by decide
@[simp] theorem wt_iK_ne_pFu : iK ≠ pFu := by decide
@[simp] theorem wt_pFu_ne_iK : pFu ≠ iK := by decide
@[simp] theorem wt_iK_ne_pH : iK ≠ pH := by decide
@[simp] theorem wt_pH_ne_iK : pH ≠ iK := by decide

@[simp] theorem wv_lFl_ne_sE : lFl ≠ sE := by decide
@[simp] theorem wv_sE_ne_lFl : sE ≠ lFl := by decide
@[simp] theorem wv_lFl_ne_sH : lFl ≠ sH := by decide
@[simp] theorem wv_sH_ne_lFl : sH ≠ lFl := by decide
@[simp] theorem wv_lFl_ne_kFu : lFl ≠ kFu := by decide
@[simp] theorem wv_kFu_ne_lFl : kFu ≠ lFl := by decide
@[simp] theorem wv_lFl_ne_kD : lFl ≠ kD := by decide
@[simp] theorem wv_kD_ne_lFl : kD ≠ lFl := by decide
@[simp] theorem wv_lFl_ne_kC : lFl ≠ kC := by decide
@[simp] theorem wv_kC_ne_lFl : kC ≠ lFl := by decide
@[simp] theorem wv_lDh_ne_sE : lDh ≠ sE := by decide
@[simp] theorem wv_sE_ne_lDh : sE ≠ lDh := by decide
@[simp] theorem wv_lDh_ne_sH : lDh ≠ sH := by decide
@[simp] theorem wv_sH_ne_lDh : sH ≠ lDh := by decide
@[simp] theorem wv_lDh_ne_kFu : lDh ≠ kFu := by decide
@[simp] theorem wv_kFu_ne_lDh : kFu ≠ lDh := by decide
@[simp] theorem wv_lDh_ne_kD : lDh ≠ kD := by decide
@[simp] theorem wv_kD_ne_lDh : kD ≠ lDh := by decide
@[simp] theorem wv_lDh_ne_kC : lDh ≠ kC := by decide
@[simp] theorem wv_kC_ne_lDh : kC ≠ lDh := by decide
@[simp] theorem wv_lDt_ne_sE : lDt ≠ sE := by decide
@[simp] theorem wv_sE_ne_lDt : sE ≠ lDt := by decide
@[simp] theorem wv_lDt_ne_sH : lDt ≠ sH := by decide
@[simp] theorem wv_sH_ne_lDt : sH ≠ lDt := by decide
@[simp] theorem wv_lDt_ne_kFu : lDt ≠ kFu := by decide
@[simp] theorem wv_kFu_ne_lDt : kFu ≠ lDt := by decide
@[simp] theorem wv_lDt_ne_kD : lDt ≠ kD := by decide
@[simp] theorem wv_kD_ne_lDt : kD ≠ lDt := by decide
@[simp] theorem wv_lDt_ne_kC : lDt ≠ kC := by decide
@[simp] theorem wv_kC_ne_lDt : kC ≠ lDt := by decide
@[simp] theorem wv_lDg_ne_sE : lDg ≠ sE := by decide
@[simp] theorem wv_sE_ne_lDg : sE ≠ lDg := by decide
@[simp] theorem wv_lDg_ne_sH : lDg ≠ sH := by decide
@[simp] theorem wv_sH_ne_lDg : sH ≠ lDg := by decide
@[simp] theorem wv_lDg_ne_kFu : lDg ≠ kFu := by decide
@[simp] theorem wv_kFu_ne_lDg : kFu ≠ lDg := by decide
@[simp] theorem wv_lDg_ne_kD : lDg ≠ kD := by decide
@[simp] theorem wv_kD_ne_lDg : kD ≠ lDg := by decide
@[simp] theorem wv_lDg_ne_kC : lDg ≠ kC := by decide
@[simp] theorem wv_kC_ne_lDg : kC ≠ lDg := by decide
@[simp] theorem wv_lDi_ne_sE : lDi ≠ sE := by decide
@[simp] theorem wv_sE_ne_lDi : sE ≠ lDi := by decide
@[simp] theorem wv_lDi_ne_sH : lDi ≠ sH := by decide
@[simp] theorem wv_sH_ne_lDi : sH ≠ lDi := by decide
@[simp] theorem wv_lDi_ne_kFu : lDi ≠ kFu := by decide
@[simp] theorem wv_kFu_ne_lDi : kFu ≠ lDi := by decide
@[simp] theorem wv_lDi_ne_kD : lDi ≠ kD := by decide
@[simp] theorem wv_kD_ne_lDi : kD ≠ lDi := by decide
@[simp] theorem wv_lDi_ne_kC : lDi ≠ kC := by decide
@[simp] theorem wv_kC_ne_lDi : kC ≠ lDi := by decide
@[simp] theorem wv_lRp_ne_sE : lRp ≠ sE := by decide
@[simp] theorem wv_sE_ne_lRp : sE ≠ lRp := by decide
@[simp] theorem wv_lRp_ne_sH : lRp ≠ sH := by decide
@[simp] theorem wv_sH_ne_lRp : sH ≠ lRp := by decide
@[simp] theorem wv_lRp_ne_kFu : lRp ≠ kFu := by decide
@[simp] theorem wv_kFu_ne_lRp : kFu ≠ lRp := by decide
@[simp] theorem wv_lRp_ne_kD : lRp ≠ kD := by decide
@[simp] theorem wv_kD_ne_lRp : kD ≠ lRp := by decide
@[simp] theorem wv_lRp_ne_kC : lRp ≠ kC := by decide
@[simp] theorem wv_kC_ne_lRp : kC ≠ lRp := by decide
@[simp] theorem wv_lRn_ne_sE : lRn ≠ sE := by decide
@[simp] theorem wv_sE_ne_lRn : sE ≠ lRn := by decide
@[simp] theorem wv_lRn_ne_sH : lRn ≠ sH := by decide
@[simp] theorem wv_sH_ne_lRn : sH ≠ lRn := by decide
@[simp] theorem wv_lRn_ne_kFu : lRn ≠ kFu := by decide
@[simp] theorem wv_kFu_ne_lRn : kFu ≠ lRn := by decide
@[simp] theorem wv_lRn_ne_kD : lRn ≠ kD := by decide
@[simp] theorem wv_kD_ne_lRn : kD ≠ lRn := by decide
@[simp] theorem wv_lRn_ne_kC : lRn ≠ kC := by decide
@[simp] theorem wv_kC_ne_lRn : kC ≠ lRn := by decide

def ioParams : List MlS := [kFu, kD, iC, iU, iQ, iA, iK, iE, iN]
def wstLocals : List MlS := [lFl, lDh, lDt, lDg, lDi, lRp, lRn, tC, tU, tW, tQ, tT, tLp, tLl, tM, tA, tLen, tO, tR]

def wstDone : ProgHOL 64 := .return (.shift .lsl (vv sE) (.const 1))

def wstCore (C : Ctx) : ProgHOL 64 :=
  .ite (tagIsE sH 3)
    (.seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv sH)) (.seq eViewP
    (.seq (.assign .local tC (.load .one (vv lRp))) (.seq (.assign .local tU (.load .one (.op .add [vv lRp, .const 8])))
    (envFindP C tW (vv tC)
    (.ite (.cmp .equal (vv tW) (.const 0)) wstDone
    (.seq (.assign .local tQ (.op .sub [vv tW, .const 1])) (.seq (.assign .local tT (.load .one (vv tQ)))
    (.ite (.cmp .notEqual (vv tT) (.const 5)) wstDone
    (.seq (.assign .local tLp (.load .one (.op .add [vv tQ, .const 16])))
    (.seq (.assign .local tLl (.load .one (vv tLp)))
    (.seq (.assign .local lFl (vv lFls)) (.seq (.assign .local lDh (vv tU)) (.seq lsViewP
    (.ite (.cmp .notEqual (vv lRn) (vv tLl)) wstDone
    (.seq (.assign .local tM (.load .one (.op .add [vv tQ, .const 32])))
    (.seq (.call (some (some (.local, tA), none)) ExG.fGaa [.const (BitVec.ofNat 64 coreWalkFuel), vv sE])
    (.seq (.assign .local tLen (.load .one (vv tA)))
    (.ite (.cmp .lower (vv tLen) (.op .add [vv tM, .const 1])) wstDone
    (.seq (.call (some (some (.local, tO), none)) fIota
      [vv kFu, vv kD, vv tC, vv tU, vv tQ, vv tA, .op .add [vv tM, .const 1], vv sE, vv tLen])
    (.ite (.cmp .equal (vv tO) (.const 0)) wstDone
    (.seq (.call (some (some (.local, tR), none)) ExK.fMka
      [.op .sub [vv tO, .const 1], vv tA, .op .add [vv tM, .const 1], vv tLen])
      (.return (.op .add [.shift .lsl (vv tR) (.const 1), .const 1])))))))))))))))))))))))))
    wstDone

def wstBody (C : Ctx) : ProgHOL 64 := prologue wstLocals (wstCore C)


section
variable {σ : Type}

theorem wst_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ wstLocals → (ctxEnv C ++ stParams.zip vals).get x = none :=
  Knot.params_none C wstLocals stParams vals (by decide) (by decide)

theorem viewConst_run (h : EIdx) (s : AState) : viewConst h s = .ok (s.store.viewConst h, s) := rfl

theorem wst_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (n : Nat) (C : Ctx)
    (hok : CtxOK C) (Bio : ProgHOL 64)
    (hcodeG : C.code.lookup fMemoGet = some ([(pG, .one), (pLen, .one)], memoGetBody, .one))
    (hcodeP : C.code.lookup fMemoProbe = some ([(pG, .one), (pLen, .one)], memoProbeBody, .one))
    (hcg : C.code.lookup ExG.fGaa = some ([(pFu, .one), (pH, .one)], ExG.gaaBody C, .one))
    (hcm : C.code.lookup ExK.fMka = some ([(ExK.pF, .one), (ExK.pP, .one), (ExK.pI, .one), (ExK.pN, .one)],
      ExK.mkaBody, .one))
    (hcI : C.code.lookup fInternApp = some ([(lEf, .one), (lEa, .one)], internAppBody, .one))
    (hcio : C.code.lookup fIota = some (ioParams.map (fun p => (p, ShapeHOL.one)), Bio, .one))
    (s : AState) (d : Nat) (h e : EIdx)
    (hIota : ∀ (H : List (BitVec 64)) s1 o (sargs : List EIdx) c us q cv mI rP isK rules, C.H <+: H →
      BlkAt H o (sargs.map Enc.idxW) → C.fe.find? c = some (.recInfo cv mI rP isK rules) →
      CIE C.EB C.EH q (.recInfo cv mI rP isK rules) → mI + 1 ≤ sargs.length →
      SpecR (σ := σ) (Pre (ctxH C H) s1 (ioParams.zip [BitVec.ofNat 64 n, BitVec.ofNat 64 d, Enc.idxW c, Enc.idxW us,
        ecell C q, cellA C o, BitVec.ofNat 64 (mI + 1), Enc.idxW e, BitVec.ofNat 64 sargs.length])) Bio s1
        (iotaRecAt mode (knot mode C n) C.fe d c us cv mI rP isK rules e sargs.length (takeEidx sargs.toArray (mI + 1)))
        (UD.PostO (ctxH C H))) :
    SpecR (σ := σ) (Pre C s (stParams.zip [BitVec.ofNat 64 n, BitVec.ofNat 64 d, Enc.idxW h, Enc.idxW e]))
      (wstBody C) s (whnfStuck mode (knot mode C n) C.fe d h e) (PostWS C) := by
  refine specR_prologue (postWS_locals C) (wst_none C _) ?_
  unfold wstCore whnfStuck
  have hdone : ∀ {s' : AState} {Γ : Env} {M : Mem} {D : List MlS} {H' : List (BitVec 64)}, C.H <+: H' →
      Γ.get sE = some (Enc.idxW e) →
      SpecR (σ := σ) (Inv (ctxH C H') s' Γ M D) wstDone s' (pure (WhnfStep.done e)) (PostWS C) :=
    fun hp hE => specR_returnI _ (encWS (.done e)) (by simp [wstDone, sev, vv, hE, encWS]) (fun t ht =>
      ⟨_, hp, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  refine Knot.specR_tagIteV sH h 3 (by decide) (by decide) (by simp +decide [Env.get, stParams, ctxEnv])
    (fun htg => ?_) (fun htg => ?_)
  swap
  · rw [ite_eq_right (show ¬ (h.tag == ETag.const) = true by simpa [ETag.const] using htg)]
    refine hdone (H' := C.H) (List.prefix_refl _) ?_
    simp +decide [Env.get, stParams, ctxEnv]
  rw [ite_eq_left (show (h.tag == ETag.const) = true by simp [htg, ETag.const])]
  refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [Env.get, ctxEnv]) ?_
  refine specR_assignI lDh (vv sH) (Enc.idxW h) (by decide) (by simp +decide [Env.get, stParams, ctxEnv]) ?_
  refine specR_viewP h (by simp) (by simp +decide [Env.get]) (by simp +decide [Env.get, ctxEnv]) (by decide)
    (fun v P hv htn _ => ?_)
  have h3 : v.tagN = 3 := by rw [htn, htg]; rfl
  obtain ⟨c, us, rfl⟩ := UD.tagN_const h3
  have hvc : s.store.viewConst h = some (c, us) := viewConst_of_view (by rw [htg]; rfl) hv
  refine specR_runBind (by rw [viewConst_run, hvc]) ?_
  refine specR_loadI' tC (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW c) (by decide) (by simp) (by simp)
    (by simpa [encEView, Enc.encConst] using wordsAt_mem0 P (Enc.idxW c) [Enc.idxW us] []) ?_
  refine specR_loadI' tU _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW us) (by decide) (by simp +decide [sev]) rfl
    (by simpa [encEView, Enc.encConst] using wordsAt_mem1 P (Enc.idxW c) (Enc.idxW us) [] []) ?_
  refine specR_dropM ?_
  refine specR_envFindI hok hcodeG hcodeP tW (vv tC) c (by decide) (by simp) (by simp +decide [Env.get, ctxEnv]) ?_
  have hrel := find_rel hok c
  revert hrel
  rcases hfind : C.fe.find? c with _ | ci
  · intro hrel; simp only at hrel
    rw [hrel]; simp only [hfind]
    refine specR_ifI _ 1 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
      (fun h => absurd h (by decide))
    refine hdone (H' := C.H) (List.prefix_refl _) ?_
    simp +decide [Env.get, stParams, ctxEnv]
  intro ⟨o, hm, hci⟩
  rw [hm]; simp only [hfind]
  refine specR_atEntry fun t ht => ?_
  have hoE : o < C.EN := Nat.lt_of_lt_of_le (cie_lt hci) ht.sr.env.1.len
  refine specR_ifI _ 0 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact ecell_succ_ne hok hoE)
    (fun h => absurd rfl h) (fun _ => ?_)
  refine specR_assignI tQ _ (ecell C o) (by decide) (by simp [sev, optWG]; exact ecell_succ_sub C o) ?_
  refine specR_envLoadI tT (vv tQ) o _ (by decide) (by simp) (UD.cie_tag hci) ?_
  cases ci with
  | recInfo cv mI rP isK rules =>
    refine specR_ifI _ 0 (by simp +decide [sev, UD.ciTag, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun h => absurd rfl h) (fun _ => ?_)
    have hci' := hci
    obtain ⟨⟨_, ⟨w, hw, o', hw', hblk⟩, _⟩, _, hmi, _⟩ := hci
    subst hw'
    refine specR_envLoadI tLp (.op .add [vv tQ, .const 16]) (o + 2) _ (by decide)
      (by simp [sev, vv]; exact UD.ecell_add16 C o) (by simpa using hw) ?_
    have hl0 : C.EH[o']? = some (BitVec.ofNat 64 cv.levelParams.length) := by
      have := hblk.1; simpa [IConstantInfo.toConstantVal] using this
    refine specR_envLoadI tLl (vv tLp) o' _ (by decide) (by simp; rfl) hl0 ?_
    refine specR_assignI lFl (vv lFls) C.FLs (by decide) (by simp +decide [Env.get, stParams, ctxEnv]) ?_
    refine specR_assignI lDh (vv tU) (Enc.idxW us) (by decide) (by simp) ?_
    refine specR_lsviewPI us (by simp) (by simp) (by simp +decide [Env.get, stParams, ctxEnv]) (by decide)
      (fun vl Pl hvl _ hvll => ?_)
    refine specR_runBind (viewLsLen_run us s vl hvl) ?_
    dsimp only
    have hvl' : vl.length < 2 ^ 61 := by simpa using hvll
    have hlp : cv.levelParams.length < 2 ^ 61 := by
      have h1 := blkAt_len (show BlkAt C.EH o' (cv.levelParams.map Enc.idxW) from hblk)
      have h2 := ht.sr.env.1.len; have h3 := hok.envLay
      simp only [List.length_map] at h1; omega
    by_cases hl : vl.length = cv.levelParams.length
    · rw [ite_eq_right (by simpa using hl)]
      refine specR_ifI _ 0 (by simp [sev, hl, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h)
        (fun _ => ?_)
      refine specR_envLoadI tM (.op .add [vv tQ, .const 32]) (o + 4) _ (by decide)
        (by simp [sev, vv]; exact UD.ecell_add32 C o) hmi.1 ?_
      refine specR_dropM ?_
      refine specR_callNIH tA ExG.fGaa [pFu, pH] [.const (BitVec.ofNat 64 coreWalkFuel), vv sE] (ExG.gaaBody C)
        [BitVec.ofNat 64 coreWalkFuel, Enc.idxW e] (by decide) rfl (by decide) hcg
        ⟨rfl, by simp +decide [sev, Env.get, stParams, ctxEnv], trivial⟩
        (PostA C) (fun a w _ H2 => ∃ o2, w = cellA C o2 ∧ BlkAt H2 o2 (a.map Enc.idxW))
        (fun a w s' st ⟨H2, o2, hp, hw, hb, hsr⟩ => ⟨H2, hp, ⟨o2, hw, hb⟩, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [pFu, pH] _ rfl hlk)
          (ExG.gaa_spec C hok hcg coreWalkFuel CV.coreWalkFuel_lt C.H e s))
        (fun args w s2 H2 hp2 ⟨o2, hw, hb⟩ => ?_)
      subst hw
      obtain ⟨hlo, hlv⟩ := blkAt_get0 hb
      have hw0 : (ctxH C H2).H[o2]? = some (BitVec.ofNat 64 args.length) := by
        show H2[o2]? = _; rw [List.getElem?_eq_getElem hlo, hlv]; simp
      refine UD.specR_heapLoadI' (C := ctxH C H2) tLen (vv tA) o2 _ hw0 (by decide) (by simp; rfl) ?_
      refine specR_atEntry fun t2 ht2 => ?_
      have hn59 : args.length < 2 ^ 59 := by
        obtain ⟨H3, hp3, ha3⟩ := ht2.sr.heap
        have := ha3.len; have hbl := blkAt_len hb; have := hp3.length_le; have := hok.heapCap
        rw [List.length_map] at hbl; simp only [ctxH] at *; omega
      have hmi63 := hmi.2
      have hwlt := word_lt_iff args.length (mI + 1) (by unfold B; omega) (by unfold B; omega)
      have hadd : BitVec.ofNat 64 mI + 1#64 = BitVec.ofNat 64 (mI + 1) := word_add1_eq mI
      by_cases hle : mI + 1 ≤ args.length
      · rw [ite_eq_left (by simpa using hle)]
        refine specR_ifI _ 0 (by simp [sev, hadd, Flapjack.Compiler.Encoders.Asm.wordCmpHOL,
          (not_congr hwlt).mpr (by omega)]) (fun h => absurd rfl h) (fun _ => ?_)
        refine specR_callNIH (C := ctxH C H2) tO fIota ioParams
          [vv kFu, vv kD, vv tC, vv tU, vv tQ, vv tA, .op .add [vv tM, .const 1], vv sE, vv tLen] Bio
          [BitVec.ofNat 64 n, BitVec.ofNat 64 d, Enc.idxW c, Enc.idxW us, ecell C o, cellA C o2,
            BitVec.ofNat 64 (mI + 1), Enc.idxW e, BitVec.ofNat 64 args.length] (by decide) rfl (by decide) hcio
          ⟨by simp +decide [Env.get, stParams, ctxEnv], by simp +decide [Env.get, stParams, ctxEnv], by simp,
            by simp, by simp, by simp, by simp [sev, hadd], by simp +decide [Env.get, stParams, ctxEnv], by simp, trivial⟩
          (UD.PostO (ctxH C H2)) (fun r w _ _ => w = optW r) (fun r w s' st ⟨H', hp, hw, hsr⟩ => ⟨H', hp, hw, hsr⟩)
          (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ioParams _ rfl hlk)
            (hIota H2 s2 o2 args c us o cv mI rP isK rules hp2 hb hfind hci' hle))
          (fun r w s3 H3 hp3 hw => ?_)
        subst hw
        rcases r with _ | e2
        · refine specR_ifI _ 1 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
            (fun h => absurd h (by decide))
          refine hdone (H' := H3) (hp2.trans hp3) ?_
          simp +decide [Env.get, stParams, ctxEnv]
        · have hne : optW (some e2) ≠ 0 := WB.idxW_succ_ne e2
          refine specR_ifI _ 0 (by simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
            (fun h => absurd rfl h) (fun _ => ?_)
          refine ILP.callE_spec (C := ctxH C H3) tR ExK.fMka [ExK.pF, ExK.pP, ExK.pI, ExK.pN]
            [.op .sub [vv tO, .const 1], vv tA, .op .add [vv tM, .const 1], vv tLen] ExK.mkaBody
            [Enc.idxW e2, cellA C o2, BitVec.ofNat 64 (mI + 1), BitVec.ofNat 64 args.length] (by decide) rfl
            (by decide) hcm ⟨by simp [sev, optWG, BitVec.add_sub_cancel], by simp, by simp [sev, hadd], by simp, trivial⟩
            (ExK.mkAppNFrom_spec ra (ctxH C H3) (ctxOK_H hok _) hcm hcI o2 args.toArray
              (by simpa using (blkAt_mono hb hp3 : BlkAt (ctxH C H3).H o2 _)) (by simpa using hn59) (mI + 1) (by simpa using hle) e2 s3)
            (fun e3 s4 => ?_)
          exact specR_returnI _ (encWS (.cont e3)) (by simp [sev, vv, encWS]) (fun t ht =>
            ⟨H3, hp2.trans hp3, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
      · rw [ite_eq_right (by simpa using hle)]
        refine specR_ifI _ 1 (by simp [sev, hadd, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hwlt.mpr (by omega)])
          (fun _ => ?_) (fun h => absurd h (by decide))
        refine hdone (H' := H2) hp2 ?_
        simp +decide [Env.get, stParams, ctxEnv]
    · rw [ite_eq_left (by simpa using hl)]
      have hne : BitVec.ofNat 64 vl.length ≠ BitVec.ofNat 64 cv.levelParams.length := fun x =>
        hl ((UD.ofNat_eq_iff_small _ _ (by omega) (by omega)).mp x)
      refine specR_ifI _ 1 (by simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hne]) (fun _ => ?_)
        (fun h => absurd h (by decide))
      refine hdone (H' := C.H) (List.prefix_refl _) ?_
      simp +decide [Env.get, stParams, ctxEnv]
  | _ =>
    refine specR_ifI _ 1 (by simp +decide [sev, UD.ciTag, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
      (fun h => absurd h (by decide))
    refine hdone (H' := C.H) (List.prefix_refl _) ?_
    simp +decide [Env.get, stParams, ctxEnv]

end

end ConPanqueque.T.WC
