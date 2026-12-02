import ConPanqueque.T.Big.WDiv
import ConPanqueque.T.Big.DivMath
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# `Nat.div` and `Nat.mod`

`dm(a, b)`: `b = 0` answers `0` (div) or `a` (mod), as `Nat` does. Otherwise binary long division over raw
limbs, for operands of any length. With `w = limbs b + 1`, one call allocates a remainder block `R` (`w` digits),
a scratch `T` (`w` digits), a copy of `b` padded to `w` digits, and a quotient block `Q` (`limbs a` digits);
nothing is allocated per bit. For each limb of `a` from the top and each of its 64 bits from the top:
`R := 2 R + bit` in place (`shLoop`), `T := R - b` with its borrow (`sbLoop`), `R := T` when there was no
borrow (`copyLoop`), and the verdict is shifted into the quotient word, stored when the limb is done. The
invariant: with `P e = a / 2^e` and `e` the bits still to come, `R = P e % b` and the quotient word holds the
low bits of `P e / b` (`ld_step`). At the end both blocks are trimmed (`subLoop3`) and get their headers.
-/

namespace ConPanqueque.T.Big

open ConPanqueque.T ConPanqueque.T.Ex
open ConPanqueque.V.Enc

def dvW := ofString "lvw"
def dvT := ofString "lvt"
def dvB := ofString "lvb"
def dvR := ofString "lvr"
def dvQ := ofString "lvq"
def dvJ := ofString "lvj"
def dvPa := ofString "lvpa"
def dvPq := ofString "lvpq"
def dvD := ofString "lvd"
def dvQw := ofString "lvqw"
def dvM := ofString "lvm"
def dvS := ofString "lvs"
def dvC := ofString "lvc"
def dvK := ofString "lvk"
def dvP := ofString "lvp"
def dvP2 := ofString "lvp2"

@[simp] theorem dv_dvW_ne_dvT : dvW ≠ dvT := by decide
@[simp] theorem dv_dvW_ne_dvB : dvW ≠ dvB := by decide
@[simp] theorem dv_dvW_ne_dvR : dvW ≠ dvR := by decide
@[simp] theorem dv_dvW_ne_dvQ : dvW ≠ dvQ := by decide
@[simp] theorem dv_dvW_ne_dvJ : dvW ≠ dvJ := by decide
@[simp] theorem dv_dvW_ne_dvPa : dvW ≠ dvPa := by decide
@[simp] theorem dv_dvW_ne_dvPq : dvW ≠ dvPq := by decide
@[simp] theorem dv_dvW_ne_dvD : dvW ≠ dvD := by decide
@[simp] theorem dv_dvW_ne_dvQw : dvW ≠ dvQw := by decide
@[simp] theorem dv_dvW_ne_dvM : dvW ≠ dvM := by decide
@[simp] theorem dv_dvW_ne_dvS : dvW ≠ dvS := by decide
@[simp] theorem dv_dvW_ne_dvC : dvW ≠ dvC := by decide
@[simp] theorem dv_dvW_ne_dvK : dvW ≠ dvK := by decide
@[simp] theorem dv_dvW_ne_dvP : dvW ≠ dvP := by decide
@[simp] theorem dv_dvW_ne_dvP2 : dvW ≠ dvP2 := by decide
@[simp] theorem dv_dvW_ne_rX : dvW ≠ rX := by decide
@[simp] theorem dv_dvW_ne_rY : dvW ≠ rY := by decide
@[simp] theorem dv_dvW_ne_rLa : dvW ≠ rLa := by decide
@[simp] theorem dv_dvW_ne_rLb : dvW ≠ rLb := by decide
@[simp] theorem dv_dvW_ne_rZ : dvW ≠ rZ := by decide
@[simp] theorem dv_dvW_ne_mQz : dvW ≠ mQz := by decide
@[simp] theorem dv_dvW_ne_mZi : dvW ≠ mZi := by decide
@[simp] theorem dv_dvW_ne_mN : dvW ≠ mN := by decide
@[simp] theorem dv_dvW_ne_lSrc : dvW ≠ lSrc := by decide
@[simp] theorem dv_dvW_ne_lDst : dvW ≠ lDst := by decide
@[simp] theorem dv_dvW_ne_lCi : dvW ≠ lCi := by decide
@[simp] theorem dv_dvW_ne_lCz : dvW ≠ lCz := by decide
@[simp] theorem dv_dvW_ne_lCn : dvW ≠ lCn := by decide
@[simp] theorem dv_dvW_ne_sU : dvW ≠ sU := by decide
@[simp] theorem dv_dvW_ne_sV : dvW ≠ sV := by decide
@[simp] theorem dv_dvW_ne_sD1 : dvW ≠ sD1 := by decide
@[simp] theorem dv_dvW_ne_sD : dvW ≠ sD := by decide
@[simp] theorem dv_dvW_ne_sB : dvW ≠ sB := by decide
@[simp] theorem dv_dvW_ne_sQo : dvW ≠ sQo := by decide
@[simp] theorem dv_dvW_ne_sLa : dvW ≠ sLa := by decide
@[simp] theorem dv_dvW_ne_sK : dvW ≠ sK := by decide
@[simp] theorem dv_dvW_ne_sL : dvW ≠ sL := by decide
@[simp] theorem dv_dvW_ne_lDir : dvW ≠ lDir := by decide
@[simp] theorem dv_dvW_ne_lFln : dvW ≠ lFln := by decide
@[simp] theorem dv_dvW_ne_lFll : dvW ≠ lFll := by decide
@[simp] theorem dv_dvW_ne_lFls : dvW ≠ lFls := by decide
@[simp] theorem dv_dvW_ne_lFle : dvW ≠ lFle := by decide
@[simp] theorem dv_dvW_ne_lKb : dvW ≠ lKb := by decide
@[simp] theorem dv_dvT_ne_dvW : dvT ≠ dvW := by decide
@[simp] theorem dv_dvT_ne_dvB : dvT ≠ dvB := by decide
@[simp] theorem dv_dvT_ne_dvR : dvT ≠ dvR := by decide
@[simp] theorem dv_dvT_ne_dvQ : dvT ≠ dvQ := by decide
@[simp] theorem dv_dvT_ne_dvJ : dvT ≠ dvJ := by decide
@[simp] theorem dv_dvT_ne_dvPa : dvT ≠ dvPa := by decide
@[simp] theorem dv_dvT_ne_dvPq : dvT ≠ dvPq := by decide
@[simp] theorem dv_dvT_ne_dvD : dvT ≠ dvD := by decide
@[simp] theorem dv_dvT_ne_dvQw : dvT ≠ dvQw := by decide
@[simp] theorem dv_dvT_ne_dvM : dvT ≠ dvM := by decide
@[simp] theorem dv_dvT_ne_dvS : dvT ≠ dvS := by decide
@[simp] theorem dv_dvT_ne_dvC : dvT ≠ dvC := by decide
@[simp] theorem dv_dvT_ne_dvK : dvT ≠ dvK := by decide
@[simp] theorem dv_dvT_ne_dvP : dvT ≠ dvP := by decide
@[simp] theorem dv_dvT_ne_dvP2 : dvT ≠ dvP2 := by decide
@[simp] theorem dv_dvT_ne_rX : dvT ≠ rX := by decide
@[simp] theorem dv_dvT_ne_rY : dvT ≠ rY := by decide
@[simp] theorem dv_dvT_ne_rLa : dvT ≠ rLa := by decide
@[simp] theorem dv_dvT_ne_rLb : dvT ≠ rLb := by decide
@[simp] theorem dv_dvT_ne_rZ : dvT ≠ rZ := by decide
@[simp] theorem dv_dvT_ne_mQz : dvT ≠ mQz := by decide
@[simp] theorem dv_dvT_ne_mZi : dvT ≠ mZi := by decide
@[simp] theorem dv_dvT_ne_mN : dvT ≠ mN := by decide
@[simp] theorem dv_dvT_ne_lSrc : dvT ≠ lSrc := by decide
@[simp] theorem dv_dvT_ne_lDst : dvT ≠ lDst := by decide
@[simp] theorem dv_dvT_ne_lCi : dvT ≠ lCi := by decide
@[simp] theorem dv_dvT_ne_lCz : dvT ≠ lCz := by decide
@[simp] theorem dv_dvT_ne_lCn : dvT ≠ lCn := by decide
@[simp] theorem dv_dvT_ne_sU : dvT ≠ sU := by decide
@[simp] theorem dv_dvT_ne_sV : dvT ≠ sV := by decide
@[simp] theorem dv_dvT_ne_sD1 : dvT ≠ sD1 := by decide
@[simp] theorem dv_dvT_ne_sD : dvT ≠ sD := by decide
@[simp] theorem dv_dvT_ne_sB : dvT ≠ sB := by decide
@[simp] theorem dv_dvT_ne_sQo : dvT ≠ sQo := by decide
@[simp] theorem dv_dvT_ne_sLa : dvT ≠ sLa := by decide
@[simp] theorem dv_dvT_ne_sK : dvT ≠ sK := by decide
@[simp] theorem dv_dvT_ne_sL : dvT ≠ sL := by decide
@[simp] theorem dv_dvT_ne_lDir : dvT ≠ lDir := by decide
@[simp] theorem dv_dvT_ne_lFln : dvT ≠ lFln := by decide
@[simp] theorem dv_dvT_ne_lFll : dvT ≠ lFll := by decide
@[simp] theorem dv_dvT_ne_lFls : dvT ≠ lFls := by decide
@[simp] theorem dv_dvT_ne_lFle : dvT ≠ lFle := by decide
@[simp] theorem dv_dvT_ne_lKb : dvT ≠ lKb := by decide
@[simp] theorem dv_dvB_ne_dvW : dvB ≠ dvW := by decide
@[simp] theorem dv_dvB_ne_dvT : dvB ≠ dvT := by decide
@[simp] theorem dv_dvB_ne_dvR : dvB ≠ dvR := by decide
@[simp] theorem dv_dvB_ne_dvQ : dvB ≠ dvQ := by decide
@[simp] theorem dv_dvB_ne_dvJ : dvB ≠ dvJ := by decide
@[simp] theorem dv_dvB_ne_dvPa : dvB ≠ dvPa := by decide
@[simp] theorem dv_dvB_ne_dvPq : dvB ≠ dvPq := by decide
@[simp] theorem dv_dvB_ne_dvD : dvB ≠ dvD := by decide
@[simp] theorem dv_dvB_ne_dvQw : dvB ≠ dvQw := by decide
@[simp] theorem dv_dvB_ne_dvM : dvB ≠ dvM := by decide
@[simp] theorem dv_dvB_ne_dvS : dvB ≠ dvS := by decide
@[simp] theorem dv_dvB_ne_dvC : dvB ≠ dvC := by decide
@[simp] theorem dv_dvB_ne_dvK : dvB ≠ dvK := by decide
@[simp] theorem dv_dvB_ne_dvP : dvB ≠ dvP := by decide
@[simp] theorem dv_dvB_ne_dvP2 : dvB ≠ dvP2 := by decide
@[simp] theorem dv_dvB_ne_rX : dvB ≠ rX := by decide
@[simp] theorem dv_dvB_ne_rY : dvB ≠ rY := by decide
@[simp] theorem dv_dvB_ne_rLa : dvB ≠ rLa := by decide
@[simp] theorem dv_dvB_ne_rLb : dvB ≠ rLb := by decide
@[simp] theorem dv_dvB_ne_rZ : dvB ≠ rZ := by decide
@[simp] theorem dv_dvB_ne_mQz : dvB ≠ mQz := by decide
@[simp] theorem dv_dvB_ne_mZi : dvB ≠ mZi := by decide
@[simp] theorem dv_dvB_ne_mN : dvB ≠ mN := by decide
@[simp] theorem dv_dvB_ne_lSrc : dvB ≠ lSrc := by decide
@[simp] theorem dv_dvB_ne_lDst : dvB ≠ lDst := by decide
@[simp] theorem dv_dvB_ne_lCi : dvB ≠ lCi := by decide
@[simp] theorem dv_dvB_ne_lCz : dvB ≠ lCz := by decide
@[simp] theorem dv_dvB_ne_lCn : dvB ≠ lCn := by decide
@[simp] theorem dv_dvB_ne_sU : dvB ≠ sU := by decide
@[simp] theorem dv_dvB_ne_sV : dvB ≠ sV := by decide
@[simp] theorem dv_dvB_ne_sD1 : dvB ≠ sD1 := by decide
@[simp] theorem dv_dvB_ne_sD : dvB ≠ sD := by decide
@[simp] theorem dv_dvB_ne_sB : dvB ≠ sB := by decide
@[simp] theorem dv_dvB_ne_sQo : dvB ≠ sQo := by decide
@[simp] theorem dv_dvB_ne_sLa : dvB ≠ sLa := by decide
@[simp] theorem dv_dvB_ne_sK : dvB ≠ sK := by decide
@[simp] theorem dv_dvB_ne_sL : dvB ≠ sL := by decide
@[simp] theorem dv_dvB_ne_lDir : dvB ≠ lDir := by decide
@[simp] theorem dv_dvB_ne_lFln : dvB ≠ lFln := by decide
@[simp] theorem dv_dvB_ne_lFll : dvB ≠ lFll := by decide
@[simp] theorem dv_dvB_ne_lFls : dvB ≠ lFls := by decide
@[simp] theorem dv_dvB_ne_lFle : dvB ≠ lFle := by decide
@[simp] theorem dv_dvB_ne_lKb : dvB ≠ lKb := by decide
@[simp] theorem dv_dvR_ne_dvW : dvR ≠ dvW := by decide
@[simp] theorem dv_dvR_ne_dvT : dvR ≠ dvT := by decide
@[simp] theorem dv_dvR_ne_dvB : dvR ≠ dvB := by decide
@[simp] theorem dv_dvR_ne_dvQ : dvR ≠ dvQ := by decide
@[simp] theorem dv_dvR_ne_dvJ : dvR ≠ dvJ := by decide
@[simp] theorem dv_dvR_ne_dvPa : dvR ≠ dvPa := by decide
@[simp] theorem dv_dvR_ne_dvPq : dvR ≠ dvPq := by decide
@[simp] theorem dv_dvR_ne_dvD : dvR ≠ dvD := by decide
@[simp] theorem dv_dvR_ne_dvQw : dvR ≠ dvQw := by decide
@[simp] theorem dv_dvR_ne_dvM : dvR ≠ dvM := by decide
@[simp] theorem dv_dvR_ne_dvS : dvR ≠ dvS := by decide
@[simp] theorem dv_dvR_ne_dvC : dvR ≠ dvC := by decide
@[simp] theorem dv_dvR_ne_dvK : dvR ≠ dvK := by decide
@[simp] theorem dv_dvR_ne_dvP : dvR ≠ dvP := by decide
@[simp] theorem dv_dvR_ne_dvP2 : dvR ≠ dvP2 := by decide
@[simp] theorem dv_dvR_ne_rX : dvR ≠ rX := by decide
@[simp] theorem dv_dvR_ne_rY : dvR ≠ rY := by decide
@[simp] theorem dv_dvR_ne_rLa : dvR ≠ rLa := by decide
@[simp] theorem dv_dvR_ne_rLb : dvR ≠ rLb := by decide
@[simp] theorem dv_dvR_ne_rZ : dvR ≠ rZ := by decide
@[simp] theorem dv_dvR_ne_mQz : dvR ≠ mQz := by decide
@[simp] theorem dv_dvR_ne_mZi : dvR ≠ mZi := by decide
@[simp] theorem dv_dvR_ne_mN : dvR ≠ mN := by decide
@[simp] theorem dv_dvR_ne_lSrc : dvR ≠ lSrc := by decide
@[simp] theorem dv_dvR_ne_lDst : dvR ≠ lDst := by decide
@[simp] theorem dv_dvR_ne_lCi : dvR ≠ lCi := by decide
@[simp] theorem dv_dvR_ne_lCz : dvR ≠ lCz := by decide
@[simp] theorem dv_dvR_ne_lCn : dvR ≠ lCn := by decide
@[simp] theorem dv_dvR_ne_sU : dvR ≠ sU := by decide
@[simp] theorem dv_dvR_ne_sV : dvR ≠ sV := by decide
@[simp] theorem dv_dvR_ne_sD1 : dvR ≠ sD1 := by decide
@[simp] theorem dv_dvR_ne_sD : dvR ≠ sD := by decide
@[simp] theorem dv_dvR_ne_sB : dvR ≠ sB := by decide
@[simp] theorem dv_dvR_ne_sQo : dvR ≠ sQo := by decide
@[simp] theorem dv_dvR_ne_sLa : dvR ≠ sLa := by decide
@[simp] theorem dv_dvR_ne_sK : dvR ≠ sK := by decide
@[simp] theorem dv_dvR_ne_sL : dvR ≠ sL := by decide
@[simp] theorem dv_dvR_ne_lDir : dvR ≠ lDir := by decide
@[simp] theorem dv_dvR_ne_lFln : dvR ≠ lFln := by decide
@[simp] theorem dv_dvR_ne_lFll : dvR ≠ lFll := by decide
@[simp] theorem dv_dvR_ne_lFls : dvR ≠ lFls := by decide
@[simp] theorem dv_dvR_ne_lFle : dvR ≠ lFle := by decide
@[simp] theorem dv_dvR_ne_lKb : dvR ≠ lKb := by decide
@[simp] theorem dv_dvQ_ne_dvW : dvQ ≠ dvW := by decide
@[simp] theorem dv_dvQ_ne_dvT : dvQ ≠ dvT := by decide
@[simp] theorem dv_dvQ_ne_dvB : dvQ ≠ dvB := by decide
@[simp] theorem dv_dvQ_ne_dvR : dvQ ≠ dvR := by decide
@[simp] theorem dv_dvQ_ne_dvJ : dvQ ≠ dvJ := by decide
@[simp] theorem dv_dvQ_ne_dvPa : dvQ ≠ dvPa := by decide
@[simp] theorem dv_dvQ_ne_dvPq : dvQ ≠ dvPq := by decide
@[simp] theorem dv_dvQ_ne_dvD : dvQ ≠ dvD := by decide
@[simp] theorem dv_dvQ_ne_dvQw : dvQ ≠ dvQw := by decide
@[simp] theorem dv_dvQ_ne_dvM : dvQ ≠ dvM := by decide
@[simp] theorem dv_dvQ_ne_dvS : dvQ ≠ dvS := by decide
@[simp] theorem dv_dvQ_ne_dvC : dvQ ≠ dvC := by decide
@[simp] theorem dv_dvQ_ne_dvK : dvQ ≠ dvK := by decide
@[simp] theorem dv_dvQ_ne_dvP : dvQ ≠ dvP := by decide
@[simp] theorem dv_dvQ_ne_dvP2 : dvQ ≠ dvP2 := by decide
@[simp] theorem dv_dvQ_ne_rX : dvQ ≠ rX := by decide
@[simp] theorem dv_dvQ_ne_rY : dvQ ≠ rY := by decide
@[simp] theorem dv_dvQ_ne_rLa : dvQ ≠ rLa := by decide
@[simp] theorem dv_dvQ_ne_rLb : dvQ ≠ rLb := by decide
@[simp] theorem dv_dvQ_ne_rZ : dvQ ≠ rZ := by decide
@[simp] theorem dv_dvQ_ne_mQz : dvQ ≠ mQz := by decide
@[simp] theorem dv_dvQ_ne_mZi : dvQ ≠ mZi := by decide
@[simp] theorem dv_dvQ_ne_mN : dvQ ≠ mN := by decide
@[simp] theorem dv_dvQ_ne_lSrc : dvQ ≠ lSrc := by decide
@[simp] theorem dv_dvQ_ne_lDst : dvQ ≠ lDst := by decide
@[simp] theorem dv_dvQ_ne_lCi : dvQ ≠ lCi := by decide
@[simp] theorem dv_dvQ_ne_lCz : dvQ ≠ lCz := by decide
@[simp] theorem dv_dvQ_ne_lCn : dvQ ≠ lCn := by decide
@[simp] theorem dv_dvQ_ne_sU : dvQ ≠ sU := by decide
@[simp] theorem dv_dvQ_ne_sV : dvQ ≠ sV := by decide
@[simp] theorem dv_dvQ_ne_sD1 : dvQ ≠ sD1 := by decide
@[simp] theorem dv_dvQ_ne_sD : dvQ ≠ sD := by decide
@[simp] theorem dv_dvQ_ne_sB : dvQ ≠ sB := by decide
@[simp] theorem dv_dvQ_ne_sQo : dvQ ≠ sQo := by decide
@[simp] theorem dv_dvQ_ne_sLa : dvQ ≠ sLa := by decide
@[simp] theorem dv_dvQ_ne_sK : dvQ ≠ sK := by decide
@[simp] theorem dv_dvQ_ne_sL : dvQ ≠ sL := by decide
@[simp] theorem dv_dvQ_ne_lDir : dvQ ≠ lDir := by decide
@[simp] theorem dv_dvQ_ne_lFln : dvQ ≠ lFln := by decide
@[simp] theorem dv_dvQ_ne_lFll : dvQ ≠ lFll := by decide
@[simp] theorem dv_dvQ_ne_lFls : dvQ ≠ lFls := by decide
@[simp] theorem dv_dvQ_ne_lFle : dvQ ≠ lFle := by decide
@[simp] theorem dv_dvQ_ne_lKb : dvQ ≠ lKb := by decide
@[simp] theorem dv_dvJ_ne_dvW : dvJ ≠ dvW := by decide
@[simp] theorem dv_dvJ_ne_dvT : dvJ ≠ dvT := by decide
@[simp] theorem dv_dvJ_ne_dvB : dvJ ≠ dvB := by decide
@[simp] theorem dv_dvJ_ne_dvR : dvJ ≠ dvR := by decide
@[simp] theorem dv_dvJ_ne_dvQ : dvJ ≠ dvQ := by decide
@[simp] theorem dv_dvJ_ne_dvPa : dvJ ≠ dvPa := by decide
@[simp] theorem dv_dvJ_ne_dvPq : dvJ ≠ dvPq := by decide
@[simp] theorem dv_dvJ_ne_dvD : dvJ ≠ dvD := by decide
@[simp] theorem dv_dvJ_ne_dvQw : dvJ ≠ dvQw := by decide
@[simp] theorem dv_dvJ_ne_dvM : dvJ ≠ dvM := by decide
@[simp] theorem dv_dvJ_ne_dvS : dvJ ≠ dvS := by decide
@[simp] theorem dv_dvJ_ne_dvC : dvJ ≠ dvC := by decide
@[simp] theorem dv_dvJ_ne_dvK : dvJ ≠ dvK := by decide
@[simp] theorem dv_dvJ_ne_dvP : dvJ ≠ dvP := by decide
@[simp] theorem dv_dvJ_ne_dvP2 : dvJ ≠ dvP2 := by decide
@[simp] theorem dv_dvJ_ne_rX : dvJ ≠ rX := by decide
@[simp] theorem dv_dvJ_ne_rY : dvJ ≠ rY := by decide
@[simp] theorem dv_dvJ_ne_rLa : dvJ ≠ rLa := by decide
@[simp] theorem dv_dvJ_ne_rLb : dvJ ≠ rLb := by decide
@[simp] theorem dv_dvJ_ne_rZ : dvJ ≠ rZ := by decide
@[simp] theorem dv_dvJ_ne_mQz : dvJ ≠ mQz := by decide
@[simp] theorem dv_dvJ_ne_mZi : dvJ ≠ mZi := by decide
@[simp] theorem dv_dvJ_ne_mN : dvJ ≠ mN := by decide
@[simp] theorem dv_dvJ_ne_lSrc : dvJ ≠ lSrc := by decide
@[simp] theorem dv_dvJ_ne_lDst : dvJ ≠ lDst := by decide
@[simp] theorem dv_dvJ_ne_lCi : dvJ ≠ lCi := by decide
@[simp] theorem dv_dvJ_ne_lCz : dvJ ≠ lCz := by decide
@[simp] theorem dv_dvJ_ne_lCn : dvJ ≠ lCn := by decide
@[simp] theorem dv_dvJ_ne_sU : dvJ ≠ sU := by decide
@[simp] theorem dv_dvJ_ne_sV : dvJ ≠ sV := by decide
@[simp] theorem dv_dvJ_ne_sD1 : dvJ ≠ sD1 := by decide
@[simp] theorem dv_dvJ_ne_sD : dvJ ≠ sD := by decide
@[simp] theorem dv_dvJ_ne_sB : dvJ ≠ sB := by decide
@[simp] theorem dv_dvJ_ne_sQo : dvJ ≠ sQo := by decide
@[simp] theorem dv_dvJ_ne_sLa : dvJ ≠ sLa := by decide
@[simp] theorem dv_dvJ_ne_sK : dvJ ≠ sK := by decide
@[simp] theorem dv_dvJ_ne_sL : dvJ ≠ sL := by decide
@[simp] theorem dv_dvJ_ne_lDir : dvJ ≠ lDir := by decide
@[simp] theorem dv_dvJ_ne_lFln : dvJ ≠ lFln := by decide
@[simp] theorem dv_dvJ_ne_lFll : dvJ ≠ lFll := by decide
@[simp] theorem dv_dvJ_ne_lFls : dvJ ≠ lFls := by decide
@[simp] theorem dv_dvJ_ne_lFle : dvJ ≠ lFle := by decide
@[simp] theorem dv_dvJ_ne_lKb : dvJ ≠ lKb := by decide
@[simp] theorem dv_dvPa_ne_dvW : dvPa ≠ dvW := by decide
@[simp] theorem dv_dvPa_ne_dvT : dvPa ≠ dvT := by decide
@[simp] theorem dv_dvPa_ne_dvB : dvPa ≠ dvB := by decide
@[simp] theorem dv_dvPa_ne_dvR : dvPa ≠ dvR := by decide
@[simp] theorem dv_dvPa_ne_dvQ : dvPa ≠ dvQ := by decide
@[simp] theorem dv_dvPa_ne_dvJ : dvPa ≠ dvJ := by decide
@[simp] theorem dv_dvPa_ne_dvPq : dvPa ≠ dvPq := by decide
@[simp] theorem dv_dvPa_ne_dvD : dvPa ≠ dvD := by decide
@[simp] theorem dv_dvPa_ne_dvQw : dvPa ≠ dvQw := by decide
@[simp] theorem dv_dvPa_ne_dvM : dvPa ≠ dvM := by decide
@[simp] theorem dv_dvPa_ne_dvS : dvPa ≠ dvS := by decide
@[simp] theorem dv_dvPa_ne_dvC : dvPa ≠ dvC := by decide
@[simp] theorem dv_dvPa_ne_dvK : dvPa ≠ dvK := by decide
@[simp] theorem dv_dvPa_ne_dvP : dvPa ≠ dvP := by decide
@[simp] theorem dv_dvPa_ne_dvP2 : dvPa ≠ dvP2 := by decide
@[simp] theorem dv_dvPa_ne_rX : dvPa ≠ rX := by decide
@[simp] theorem dv_dvPa_ne_rY : dvPa ≠ rY := by decide
@[simp] theorem dv_dvPa_ne_rLa : dvPa ≠ rLa := by decide
@[simp] theorem dv_dvPa_ne_rLb : dvPa ≠ rLb := by decide
@[simp] theorem dv_dvPa_ne_rZ : dvPa ≠ rZ := by decide
@[simp] theorem dv_dvPa_ne_mQz : dvPa ≠ mQz := by decide
@[simp] theorem dv_dvPa_ne_mZi : dvPa ≠ mZi := by decide
@[simp] theorem dv_dvPa_ne_mN : dvPa ≠ mN := by decide
@[simp] theorem dv_dvPa_ne_lSrc : dvPa ≠ lSrc := by decide
@[simp] theorem dv_dvPa_ne_lDst : dvPa ≠ lDst := by decide
@[simp] theorem dv_dvPa_ne_lCi : dvPa ≠ lCi := by decide
@[simp] theorem dv_dvPa_ne_lCz : dvPa ≠ lCz := by decide
@[simp] theorem dv_dvPa_ne_lCn : dvPa ≠ lCn := by decide
@[simp] theorem dv_dvPa_ne_sU : dvPa ≠ sU := by decide
@[simp] theorem dv_dvPa_ne_sV : dvPa ≠ sV := by decide
@[simp] theorem dv_dvPa_ne_sD1 : dvPa ≠ sD1 := by decide
@[simp] theorem dv_dvPa_ne_sD : dvPa ≠ sD := by decide
@[simp] theorem dv_dvPa_ne_sB : dvPa ≠ sB := by decide
@[simp] theorem dv_dvPa_ne_sQo : dvPa ≠ sQo := by decide
@[simp] theorem dv_dvPa_ne_sLa : dvPa ≠ sLa := by decide
@[simp] theorem dv_dvPa_ne_sK : dvPa ≠ sK := by decide
@[simp] theorem dv_dvPa_ne_sL : dvPa ≠ sL := by decide
@[simp] theorem dv_dvPa_ne_lDir : dvPa ≠ lDir := by decide
@[simp] theorem dv_dvPa_ne_lFln : dvPa ≠ lFln := by decide
@[simp] theorem dv_dvPa_ne_lFll : dvPa ≠ lFll := by decide
@[simp] theorem dv_dvPa_ne_lFls : dvPa ≠ lFls := by decide
@[simp] theorem dv_dvPa_ne_lFle : dvPa ≠ lFle := by decide
@[simp] theorem dv_dvPa_ne_lKb : dvPa ≠ lKb := by decide
@[simp] theorem dv_dvPq_ne_dvW : dvPq ≠ dvW := by decide
@[simp] theorem dv_dvPq_ne_dvT : dvPq ≠ dvT := by decide
@[simp] theorem dv_dvPq_ne_dvB : dvPq ≠ dvB := by decide
@[simp] theorem dv_dvPq_ne_dvR : dvPq ≠ dvR := by decide
@[simp] theorem dv_dvPq_ne_dvQ : dvPq ≠ dvQ := by decide
@[simp] theorem dv_dvPq_ne_dvJ : dvPq ≠ dvJ := by decide
@[simp] theorem dv_dvPq_ne_dvPa : dvPq ≠ dvPa := by decide
@[simp] theorem dv_dvPq_ne_dvD : dvPq ≠ dvD := by decide
@[simp] theorem dv_dvPq_ne_dvQw : dvPq ≠ dvQw := by decide
@[simp] theorem dv_dvPq_ne_dvM : dvPq ≠ dvM := by decide
@[simp] theorem dv_dvPq_ne_dvS : dvPq ≠ dvS := by decide
@[simp] theorem dv_dvPq_ne_dvC : dvPq ≠ dvC := by decide
@[simp] theorem dv_dvPq_ne_dvK : dvPq ≠ dvK := by decide
@[simp] theorem dv_dvPq_ne_dvP : dvPq ≠ dvP := by decide
@[simp] theorem dv_dvPq_ne_dvP2 : dvPq ≠ dvP2 := by decide
@[simp] theorem dv_dvPq_ne_rX : dvPq ≠ rX := by decide
@[simp] theorem dv_dvPq_ne_rY : dvPq ≠ rY := by decide
@[simp] theorem dv_dvPq_ne_rLa : dvPq ≠ rLa := by decide
@[simp] theorem dv_dvPq_ne_rLb : dvPq ≠ rLb := by decide
@[simp] theorem dv_dvPq_ne_rZ : dvPq ≠ rZ := by decide
@[simp] theorem dv_dvPq_ne_mQz : dvPq ≠ mQz := by decide
@[simp] theorem dv_dvPq_ne_mZi : dvPq ≠ mZi := by decide
@[simp] theorem dv_dvPq_ne_mN : dvPq ≠ mN := by decide
@[simp] theorem dv_dvPq_ne_lSrc : dvPq ≠ lSrc := by decide
@[simp] theorem dv_dvPq_ne_lDst : dvPq ≠ lDst := by decide
@[simp] theorem dv_dvPq_ne_lCi : dvPq ≠ lCi := by decide
@[simp] theorem dv_dvPq_ne_lCz : dvPq ≠ lCz := by decide
@[simp] theorem dv_dvPq_ne_lCn : dvPq ≠ lCn := by decide
@[simp] theorem dv_dvPq_ne_sU : dvPq ≠ sU := by decide
@[simp] theorem dv_dvPq_ne_sV : dvPq ≠ sV := by decide
@[simp] theorem dv_dvPq_ne_sD1 : dvPq ≠ sD1 := by decide
@[simp] theorem dv_dvPq_ne_sD : dvPq ≠ sD := by decide
@[simp] theorem dv_dvPq_ne_sB : dvPq ≠ sB := by decide
@[simp] theorem dv_dvPq_ne_sQo : dvPq ≠ sQo := by decide
@[simp] theorem dv_dvPq_ne_sLa : dvPq ≠ sLa := by decide
@[simp] theorem dv_dvPq_ne_sK : dvPq ≠ sK := by decide
@[simp] theorem dv_dvPq_ne_sL : dvPq ≠ sL := by decide
@[simp] theorem dv_dvPq_ne_lDir : dvPq ≠ lDir := by decide
@[simp] theorem dv_dvPq_ne_lFln : dvPq ≠ lFln := by decide
@[simp] theorem dv_dvPq_ne_lFll : dvPq ≠ lFll := by decide
@[simp] theorem dv_dvPq_ne_lFls : dvPq ≠ lFls := by decide
@[simp] theorem dv_dvPq_ne_lFle : dvPq ≠ lFle := by decide
@[simp] theorem dv_dvPq_ne_lKb : dvPq ≠ lKb := by decide
@[simp] theorem dv_dvD_ne_dvW : dvD ≠ dvW := by decide
@[simp] theorem dv_dvD_ne_dvT : dvD ≠ dvT := by decide
@[simp] theorem dv_dvD_ne_dvB : dvD ≠ dvB := by decide
@[simp] theorem dv_dvD_ne_dvR : dvD ≠ dvR := by decide
@[simp] theorem dv_dvD_ne_dvQ : dvD ≠ dvQ := by decide
@[simp] theorem dv_dvD_ne_dvJ : dvD ≠ dvJ := by decide
@[simp] theorem dv_dvD_ne_dvPa : dvD ≠ dvPa := by decide
@[simp] theorem dv_dvD_ne_dvPq : dvD ≠ dvPq := by decide
@[simp] theorem dv_dvD_ne_dvQw : dvD ≠ dvQw := by decide
@[simp] theorem dv_dvD_ne_dvM : dvD ≠ dvM := by decide
@[simp] theorem dv_dvD_ne_dvS : dvD ≠ dvS := by decide
@[simp] theorem dv_dvD_ne_dvC : dvD ≠ dvC := by decide
@[simp] theorem dv_dvD_ne_dvK : dvD ≠ dvK := by decide
@[simp] theorem dv_dvD_ne_dvP : dvD ≠ dvP := by decide
@[simp] theorem dv_dvD_ne_dvP2 : dvD ≠ dvP2 := by decide
@[simp] theorem dv_dvD_ne_rX : dvD ≠ rX := by decide
@[simp] theorem dv_dvD_ne_rY : dvD ≠ rY := by decide
@[simp] theorem dv_dvD_ne_rLa : dvD ≠ rLa := by decide
@[simp] theorem dv_dvD_ne_rLb : dvD ≠ rLb := by decide
@[simp] theorem dv_dvD_ne_rZ : dvD ≠ rZ := by decide
@[simp] theorem dv_dvD_ne_mQz : dvD ≠ mQz := by decide
@[simp] theorem dv_dvD_ne_mZi : dvD ≠ mZi := by decide
@[simp] theorem dv_dvD_ne_mN : dvD ≠ mN := by decide
@[simp] theorem dv_dvD_ne_lSrc : dvD ≠ lSrc := by decide
@[simp] theorem dv_dvD_ne_lDst : dvD ≠ lDst := by decide
@[simp] theorem dv_dvD_ne_lCi : dvD ≠ lCi := by decide
@[simp] theorem dv_dvD_ne_lCz : dvD ≠ lCz := by decide
@[simp] theorem dv_dvD_ne_lCn : dvD ≠ lCn := by decide
@[simp] theorem dv_dvD_ne_sU : dvD ≠ sU := by decide
@[simp] theorem dv_dvD_ne_sV : dvD ≠ sV := by decide
@[simp] theorem dv_dvD_ne_sD1 : dvD ≠ sD1 := by decide
@[simp] theorem dv_dvD_ne_sD : dvD ≠ sD := by decide
@[simp] theorem dv_dvD_ne_sB : dvD ≠ sB := by decide
@[simp] theorem dv_dvD_ne_sQo : dvD ≠ sQo := by decide
@[simp] theorem dv_dvD_ne_sLa : dvD ≠ sLa := by decide
@[simp] theorem dv_dvD_ne_sK : dvD ≠ sK := by decide
@[simp] theorem dv_dvD_ne_sL : dvD ≠ sL := by decide
@[simp] theorem dv_dvD_ne_lDir : dvD ≠ lDir := by decide
@[simp] theorem dv_dvD_ne_lFln : dvD ≠ lFln := by decide
@[simp] theorem dv_dvD_ne_lFll : dvD ≠ lFll := by decide
@[simp] theorem dv_dvD_ne_lFls : dvD ≠ lFls := by decide
@[simp] theorem dv_dvD_ne_lFle : dvD ≠ lFle := by decide
@[simp] theorem dv_dvD_ne_lKb : dvD ≠ lKb := by decide
@[simp] theorem dv_dvQw_ne_dvW : dvQw ≠ dvW := by decide
@[simp] theorem dv_dvQw_ne_dvT : dvQw ≠ dvT := by decide
@[simp] theorem dv_dvQw_ne_dvB : dvQw ≠ dvB := by decide
@[simp] theorem dv_dvQw_ne_dvR : dvQw ≠ dvR := by decide
@[simp] theorem dv_dvQw_ne_dvQ : dvQw ≠ dvQ := by decide
@[simp] theorem dv_dvQw_ne_dvJ : dvQw ≠ dvJ := by decide
@[simp] theorem dv_dvQw_ne_dvPa : dvQw ≠ dvPa := by decide
@[simp] theorem dv_dvQw_ne_dvPq : dvQw ≠ dvPq := by decide
@[simp] theorem dv_dvQw_ne_dvD : dvQw ≠ dvD := by decide
@[simp] theorem dv_dvQw_ne_dvM : dvQw ≠ dvM := by decide
@[simp] theorem dv_dvQw_ne_dvS : dvQw ≠ dvS := by decide
@[simp] theorem dv_dvQw_ne_dvC : dvQw ≠ dvC := by decide
@[simp] theorem dv_dvQw_ne_dvK : dvQw ≠ dvK := by decide
@[simp] theorem dv_dvQw_ne_dvP : dvQw ≠ dvP := by decide
@[simp] theorem dv_dvQw_ne_dvP2 : dvQw ≠ dvP2 := by decide
@[simp] theorem dv_dvQw_ne_rX : dvQw ≠ rX := by decide
@[simp] theorem dv_dvQw_ne_rY : dvQw ≠ rY := by decide
@[simp] theorem dv_dvQw_ne_rLa : dvQw ≠ rLa := by decide
@[simp] theorem dv_dvQw_ne_rLb : dvQw ≠ rLb := by decide
@[simp] theorem dv_dvQw_ne_rZ : dvQw ≠ rZ := by decide
@[simp] theorem dv_dvQw_ne_mQz : dvQw ≠ mQz := by decide
@[simp] theorem dv_dvQw_ne_mZi : dvQw ≠ mZi := by decide
@[simp] theorem dv_dvQw_ne_mN : dvQw ≠ mN := by decide
@[simp] theorem dv_dvQw_ne_lSrc : dvQw ≠ lSrc := by decide
@[simp] theorem dv_dvQw_ne_lDst : dvQw ≠ lDst := by decide
@[simp] theorem dv_dvQw_ne_lCi : dvQw ≠ lCi := by decide
@[simp] theorem dv_dvQw_ne_lCz : dvQw ≠ lCz := by decide
@[simp] theorem dv_dvQw_ne_lCn : dvQw ≠ lCn := by decide
@[simp] theorem dv_dvQw_ne_sU : dvQw ≠ sU := by decide
@[simp] theorem dv_dvQw_ne_sV : dvQw ≠ sV := by decide
@[simp] theorem dv_dvQw_ne_sD1 : dvQw ≠ sD1 := by decide
@[simp] theorem dv_dvQw_ne_sD : dvQw ≠ sD := by decide
@[simp] theorem dv_dvQw_ne_sB : dvQw ≠ sB := by decide
@[simp] theorem dv_dvQw_ne_sQo : dvQw ≠ sQo := by decide
@[simp] theorem dv_dvQw_ne_sLa : dvQw ≠ sLa := by decide
@[simp] theorem dv_dvQw_ne_sK : dvQw ≠ sK := by decide
@[simp] theorem dv_dvQw_ne_sL : dvQw ≠ sL := by decide
@[simp] theorem dv_dvQw_ne_lDir : dvQw ≠ lDir := by decide
@[simp] theorem dv_dvQw_ne_lFln : dvQw ≠ lFln := by decide
@[simp] theorem dv_dvQw_ne_lFll : dvQw ≠ lFll := by decide
@[simp] theorem dv_dvQw_ne_lFls : dvQw ≠ lFls := by decide
@[simp] theorem dv_dvQw_ne_lFle : dvQw ≠ lFle := by decide
@[simp] theorem dv_dvQw_ne_lKb : dvQw ≠ lKb := by decide
@[simp] theorem dv_dvM_ne_dvW : dvM ≠ dvW := by decide
@[simp] theorem dv_dvM_ne_dvT : dvM ≠ dvT := by decide
@[simp] theorem dv_dvM_ne_dvB : dvM ≠ dvB := by decide
@[simp] theorem dv_dvM_ne_dvR : dvM ≠ dvR := by decide
@[simp] theorem dv_dvM_ne_dvQ : dvM ≠ dvQ := by decide
@[simp] theorem dv_dvM_ne_dvJ : dvM ≠ dvJ := by decide
@[simp] theorem dv_dvM_ne_dvPa : dvM ≠ dvPa := by decide
@[simp] theorem dv_dvM_ne_dvPq : dvM ≠ dvPq := by decide
@[simp] theorem dv_dvM_ne_dvD : dvM ≠ dvD := by decide
@[simp] theorem dv_dvM_ne_dvQw : dvM ≠ dvQw := by decide
@[simp] theorem dv_dvM_ne_dvS : dvM ≠ dvS := by decide
@[simp] theorem dv_dvM_ne_dvC : dvM ≠ dvC := by decide
@[simp] theorem dv_dvM_ne_dvK : dvM ≠ dvK := by decide
@[simp] theorem dv_dvM_ne_dvP : dvM ≠ dvP := by decide
@[simp] theorem dv_dvM_ne_dvP2 : dvM ≠ dvP2 := by decide
@[simp] theorem dv_dvM_ne_rX : dvM ≠ rX := by decide
@[simp] theorem dv_dvM_ne_rY : dvM ≠ rY := by decide
@[simp] theorem dv_dvM_ne_rLa : dvM ≠ rLa := by decide
@[simp] theorem dv_dvM_ne_rLb : dvM ≠ rLb := by decide
@[simp] theorem dv_dvM_ne_rZ : dvM ≠ rZ := by decide
@[simp] theorem dv_dvM_ne_mQz : dvM ≠ mQz := by decide
@[simp] theorem dv_dvM_ne_mZi : dvM ≠ mZi := by decide
@[simp] theorem dv_dvM_ne_mN : dvM ≠ mN := by decide
@[simp] theorem dv_dvM_ne_lSrc : dvM ≠ lSrc := by decide
@[simp] theorem dv_dvM_ne_lDst : dvM ≠ lDst := by decide
@[simp] theorem dv_dvM_ne_lCi : dvM ≠ lCi := by decide
@[simp] theorem dv_dvM_ne_lCz : dvM ≠ lCz := by decide
@[simp] theorem dv_dvM_ne_lCn : dvM ≠ lCn := by decide
@[simp] theorem dv_dvM_ne_sU : dvM ≠ sU := by decide
@[simp] theorem dv_dvM_ne_sV : dvM ≠ sV := by decide
@[simp] theorem dv_dvM_ne_sD1 : dvM ≠ sD1 := by decide
@[simp] theorem dv_dvM_ne_sD : dvM ≠ sD := by decide
@[simp] theorem dv_dvM_ne_sB : dvM ≠ sB := by decide
@[simp] theorem dv_dvM_ne_sQo : dvM ≠ sQo := by decide
@[simp] theorem dv_dvM_ne_sLa : dvM ≠ sLa := by decide
@[simp] theorem dv_dvM_ne_sK : dvM ≠ sK := by decide
@[simp] theorem dv_dvM_ne_sL : dvM ≠ sL := by decide
@[simp] theorem dv_dvM_ne_lDir : dvM ≠ lDir := by decide
@[simp] theorem dv_dvM_ne_lFln : dvM ≠ lFln := by decide
@[simp] theorem dv_dvM_ne_lFll : dvM ≠ lFll := by decide
@[simp] theorem dv_dvM_ne_lFls : dvM ≠ lFls := by decide
@[simp] theorem dv_dvM_ne_lFle : dvM ≠ lFle := by decide
@[simp] theorem dv_dvM_ne_lKb : dvM ≠ lKb := by decide
@[simp] theorem dv_dvS_ne_dvW : dvS ≠ dvW := by decide
@[simp] theorem dv_dvS_ne_dvT : dvS ≠ dvT := by decide
@[simp] theorem dv_dvS_ne_dvB : dvS ≠ dvB := by decide
@[simp] theorem dv_dvS_ne_dvR : dvS ≠ dvR := by decide
@[simp] theorem dv_dvS_ne_dvQ : dvS ≠ dvQ := by decide
@[simp] theorem dv_dvS_ne_dvJ : dvS ≠ dvJ := by decide
@[simp] theorem dv_dvS_ne_dvPa : dvS ≠ dvPa := by decide
@[simp] theorem dv_dvS_ne_dvPq : dvS ≠ dvPq := by decide
@[simp] theorem dv_dvS_ne_dvD : dvS ≠ dvD := by decide
@[simp] theorem dv_dvS_ne_dvQw : dvS ≠ dvQw := by decide
@[simp] theorem dv_dvS_ne_dvM : dvS ≠ dvM := by decide
@[simp] theorem dv_dvS_ne_dvC : dvS ≠ dvC := by decide
@[simp] theorem dv_dvS_ne_dvK : dvS ≠ dvK := by decide
@[simp] theorem dv_dvS_ne_dvP : dvS ≠ dvP := by decide
@[simp] theorem dv_dvS_ne_dvP2 : dvS ≠ dvP2 := by decide
@[simp] theorem dv_dvS_ne_rX : dvS ≠ rX := by decide
@[simp] theorem dv_dvS_ne_rY : dvS ≠ rY := by decide
@[simp] theorem dv_dvS_ne_rLa : dvS ≠ rLa := by decide
@[simp] theorem dv_dvS_ne_rLb : dvS ≠ rLb := by decide
@[simp] theorem dv_dvS_ne_rZ : dvS ≠ rZ := by decide
@[simp] theorem dv_dvS_ne_mQz : dvS ≠ mQz := by decide
@[simp] theorem dv_dvS_ne_mZi : dvS ≠ mZi := by decide
@[simp] theorem dv_dvS_ne_mN : dvS ≠ mN := by decide
@[simp] theorem dv_dvS_ne_lSrc : dvS ≠ lSrc := by decide
@[simp] theorem dv_dvS_ne_lDst : dvS ≠ lDst := by decide
@[simp] theorem dv_dvS_ne_lCi : dvS ≠ lCi := by decide
@[simp] theorem dv_dvS_ne_lCz : dvS ≠ lCz := by decide
@[simp] theorem dv_dvS_ne_lCn : dvS ≠ lCn := by decide
@[simp] theorem dv_dvS_ne_sU : dvS ≠ sU := by decide
@[simp] theorem dv_dvS_ne_sV : dvS ≠ sV := by decide
@[simp] theorem dv_dvS_ne_sD1 : dvS ≠ sD1 := by decide
@[simp] theorem dv_dvS_ne_sD : dvS ≠ sD := by decide
@[simp] theorem dv_dvS_ne_sB : dvS ≠ sB := by decide
@[simp] theorem dv_dvS_ne_sQo : dvS ≠ sQo := by decide
@[simp] theorem dv_dvS_ne_sLa : dvS ≠ sLa := by decide
@[simp] theorem dv_dvS_ne_sK : dvS ≠ sK := by decide
@[simp] theorem dv_dvS_ne_sL : dvS ≠ sL := by decide
@[simp] theorem dv_dvS_ne_lDir : dvS ≠ lDir := by decide
@[simp] theorem dv_dvS_ne_lFln : dvS ≠ lFln := by decide
@[simp] theorem dv_dvS_ne_lFll : dvS ≠ lFll := by decide
@[simp] theorem dv_dvS_ne_lFls : dvS ≠ lFls := by decide
@[simp] theorem dv_dvS_ne_lFle : dvS ≠ lFle := by decide
@[simp] theorem dv_dvS_ne_lKb : dvS ≠ lKb := by decide
@[simp] theorem dv_dvC_ne_dvW : dvC ≠ dvW := by decide
@[simp] theorem dv_dvC_ne_dvT : dvC ≠ dvT := by decide
@[simp] theorem dv_dvC_ne_dvB : dvC ≠ dvB := by decide
@[simp] theorem dv_dvC_ne_dvR : dvC ≠ dvR := by decide
@[simp] theorem dv_dvC_ne_dvQ : dvC ≠ dvQ := by decide
@[simp] theorem dv_dvC_ne_dvJ : dvC ≠ dvJ := by decide
@[simp] theorem dv_dvC_ne_dvPa : dvC ≠ dvPa := by decide
@[simp] theorem dv_dvC_ne_dvPq : dvC ≠ dvPq := by decide
@[simp] theorem dv_dvC_ne_dvD : dvC ≠ dvD := by decide
@[simp] theorem dv_dvC_ne_dvQw : dvC ≠ dvQw := by decide
@[simp] theorem dv_dvC_ne_dvM : dvC ≠ dvM := by decide
@[simp] theorem dv_dvC_ne_dvS : dvC ≠ dvS := by decide
@[simp] theorem dv_dvC_ne_dvK : dvC ≠ dvK := by decide
@[simp] theorem dv_dvC_ne_dvP : dvC ≠ dvP := by decide
@[simp] theorem dv_dvC_ne_dvP2 : dvC ≠ dvP2 := by decide
@[simp] theorem dv_dvC_ne_rX : dvC ≠ rX := by decide
@[simp] theorem dv_dvC_ne_rY : dvC ≠ rY := by decide
@[simp] theorem dv_dvC_ne_rLa : dvC ≠ rLa := by decide
@[simp] theorem dv_dvC_ne_rLb : dvC ≠ rLb := by decide
@[simp] theorem dv_dvC_ne_rZ : dvC ≠ rZ := by decide
@[simp] theorem dv_dvC_ne_mQz : dvC ≠ mQz := by decide
@[simp] theorem dv_dvC_ne_mZi : dvC ≠ mZi := by decide
@[simp] theorem dv_dvC_ne_mN : dvC ≠ mN := by decide
@[simp] theorem dv_dvC_ne_lSrc : dvC ≠ lSrc := by decide
@[simp] theorem dv_dvC_ne_lDst : dvC ≠ lDst := by decide
@[simp] theorem dv_dvC_ne_lCi : dvC ≠ lCi := by decide
@[simp] theorem dv_dvC_ne_lCz : dvC ≠ lCz := by decide
@[simp] theorem dv_dvC_ne_lCn : dvC ≠ lCn := by decide
@[simp] theorem dv_dvC_ne_sU : dvC ≠ sU := by decide
@[simp] theorem dv_dvC_ne_sV : dvC ≠ sV := by decide
@[simp] theorem dv_dvC_ne_sD1 : dvC ≠ sD1 := by decide
@[simp] theorem dv_dvC_ne_sD : dvC ≠ sD := by decide
@[simp] theorem dv_dvC_ne_sB : dvC ≠ sB := by decide
@[simp] theorem dv_dvC_ne_sQo : dvC ≠ sQo := by decide
@[simp] theorem dv_dvC_ne_sLa : dvC ≠ sLa := by decide
@[simp] theorem dv_dvC_ne_sK : dvC ≠ sK := by decide
@[simp] theorem dv_dvC_ne_sL : dvC ≠ sL := by decide
@[simp] theorem dv_dvC_ne_lDir : dvC ≠ lDir := by decide
@[simp] theorem dv_dvC_ne_lFln : dvC ≠ lFln := by decide
@[simp] theorem dv_dvC_ne_lFll : dvC ≠ lFll := by decide
@[simp] theorem dv_dvC_ne_lFls : dvC ≠ lFls := by decide
@[simp] theorem dv_dvC_ne_lFle : dvC ≠ lFle := by decide
@[simp] theorem dv_dvC_ne_lKb : dvC ≠ lKb := by decide
@[simp] theorem dv_dvK_ne_dvW : dvK ≠ dvW := by decide
@[simp] theorem dv_dvK_ne_dvT : dvK ≠ dvT := by decide
@[simp] theorem dv_dvK_ne_dvB : dvK ≠ dvB := by decide
@[simp] theorem dv_dvK_ne_dvR : dvK ≠ dvR := by decide
@[simp] theorem dv_dvK_ne_dvQ : dvK ≠ dvQ := by decide
@[simp] theorem dv_dvK_ne_dvJ : dvK ≠ dvJ := by decide
@[simp] theorem dv_dvK_ne_dvPa : dvK ≠ dvPa := by decide
@[simp] theorem dv_dvK_ne_dvPq : dvK ≠ dvPq := by decide
@[simp] theorem dv_dvK_ne_dvD : dvK ≠ dvD := by decide
@[simp] theorem dv_dvK_ne_dvQw : dvK ≠ dvQw := by decide
@[simp] theorem dv_dvK_ne_dvM : dvK ≠ dvM := by decide
@[simp] theorem dv_dvK_ne_dvS : dvK ≠ dvS := by decide
@[simp] theorem dv_dvK_ne_dvC : dvK ≠ dvC := by decide
@[simp] theorem dv_dvK_ne_dvP : dvK ≠ dvP := by decide
@[simp] theorem dv_dvK_ne_dvP2 : dvK ≠ dvP2 := by decide
@[simp] theorem dv_dvK_ne_rX : dvK ≠ rX := by decide
@[simp] theorem dv_dvK_ne_rY : dvK ≠ rY := by decide
@[simp] theorem dv_dvK_ne_rLa : dvK ≠ rLa := by decide
@[simp] theorem dv_dvK_ne_rLb : dvK ≠ rLb := by decide
@[simp] theorem dv_dvK_ne_rZ : dvK ≠ rZ := by decide
@[simp] theorem dv_dvK_ne_mQz : dvK ≠ mQz := by decide
@[simp] theorem dv_dvK_ne_mZi : dvK ≠ mZi := by decide
@[simp] theorem dv_dvK_ne_mN : dvK ≠ mN := by decide
@[simp] theorem dv_dvK_ne_lSrc : dvK ≠ lSrc := by decide
@[simp] theorem dv_dvK_ne_lDst : dvK ≠ lDst := by decide
@[simp] theorem dv_dvK_ne_lCi : dvK ≠ lCi := by decide
@[simp] theorem dv_dvK_ne_lCz : dvK ≠ lCz := by decide
@[simp] theorem dv_dvK_ne_lCn : dvK ≠ lCn := by decide
@[simp] theorem dv_dvK_ne_sU : dvK ≠ sU := by decide
@[simp] theorem dv_dvK_ne_sV : dvK ≠ sV := by decide
@[simp] theorem dv_dvK_ne_sD1 : dvK ≠ sD1 := by decide
@[simp] theorem dv_dvK_ne_sD : dvK ≠ sD := by decide
@[simp] theorem dv_dvK_ne_sB : dvK ≠ sB := by decide
@[simp] theorem dv_dvK_ne_sQo : dvK ≠ sQo := by decide
@[simp] theorem dv_dvK_ne_sLa : dvK ≠ sLa := by decide
@[simp] theorem dv_dvK_ne_sK : dvK ≠ sK := by decide
@[simp] theorem dv_dvK_ne_sL : dvK ≠ sL := by decide
@[simp] theorem dv_dvK_ne_lDir : dvK ≠ lDir := by decide
@[simp] theorem dv_dvK_ne_lFln : dvK ≠ lFln := by decide
@[simp] theorem dv_dvK_ne_lFll : dvK ≠ lFll := by decide
@[simp] theorem dv_dvK_ne_lFls : dvK ≠ lFls := by decide
@[simp] theorem dv_dvK_ne_lFle : dvK ≠ lFle := by decide
@[simp] theorem dv_dvK_ne_lKb : dvK ≠ lKb := by decide
@[simp] theorem dv_dvP_ne_dvW : dvP ≠ dvW := by decide
@[simp] theorem dv_dvP_ne_dvT : dvP ≠ dvT := by decide
@[simp] theorem dv_dvP_ne_dvB : dvP ≠ dvB := by decide
@[simp] theorem dv_dvP_ne_dvR : dvP ≠ dvR := by decide
@[simp] theorem dv_dvP_ne_dvQ : dvP ≠ dvQ := by decide
@[simp] theorem dv_dvP_ne_dvJ : dvP ≠ dvJ := by decide
@[simp] theorem dv_dvP_ne_dvPa : dvP ≠ dvPa := by decide
@[simp] theorem dv_dvP_ne_dvPq : dvP ≠ dvPq := by decide
@[simp] theorem dv_dvP_ne_dvD : dvP ≠ dvD := by decide
@[simp] theorem dv_dvP_ne_dvQw : dvP ≠ dvQw := by decide
@[simp] theorem dv_dvP_ne_dvM : dvP ≠ dvM := by decide
@[simp] theorem dv_dvP_ne_dvS : dvP ≠ dvS := by decide
@[simp] theorem dv_dvP_ne_dvC : dvP ≠ dvC := by decide
@[simp] theorem dv_dvP_ne_dvK : dvP ≠ dvK := by decide
@[simp] theorem dv_dvP_ne_dvP2 : dvP ≠ dvP2 := by decide
@[simp] theorem dv_dvP_ne_rX : dvP ≠ rX := by decide
@[simp] theorem dv_dvP_ne_rY : dvP ≠ rY := by decide
@[simp] theorem dv_dvP_ne_rLa : dvP ≠ rLa := by decide
@[simp] theorem dv_dvP_ne_rLb : dvP ≠ rLb := by decide
@[simp] theorem dv_dvP_ne_rZ : dvP ≠ rZ := by decide
@[simp] theorem dv_dvP_ne_mQz : dvP ≠ mQz := by decide
@[simp] theorem dv_dvP_ne_mZi : dvP ≠ mZi := by decide
@[simp] theorem dv_dvP_ne_mN : dvP ≠ mN := by decide
@[simp] theorem dv_dvP_ne_lSrc : dvP ≠ lSrc := by decide
@[simp] theorem dv_dvP_ne_lDst : dvP ≠ lDst := by decide
@[simp] theorem dv_dvP_ne_lCi : dvP ≠ lCi := by decide
@[simp] theorem dv_dvP_ne_lCz : dvP ≠ lCz := by decide
@[simp] theorem dv_dvP_ne_lCn : dvP ≠ lCn := by decide
@[simp] theorem dv_dvP_ne_sU : dvP ≠ sU := by decide
@[simp] theorem dv_dvP_ne_sV : dvP ≠ sV := by decide
@[simp] theorem dv_dvP_ne_sD1 : dvP ≠ sD1 := by decide
@[simp] theorem dv_dvP_ne_sD : dvP ≠ sD := by decide
@[simp] theorem dv_dvP_ne_sB : dvP ≠ sB := by decide
@[simp] theorem dv_dvP_ne_sQo : dvP ≠ sQo := by decide
@[simp] theorem dv_dvP_ne_sLa : dvP ≠ sLa := by decide
@[simp] theorem dv_dvP_ne_sK : dvP ≠ sK := by decide
@[simp] theorem dv_dvP_ne_sL : dvP ≠ sL := by decide
@[simp] theorem dv_dvP_ne_lDir : dvP ≠ lDir := by decide
@[simp] theorem dv_dvP_ne_lFln : dvP ≠ lFln := by decide
@[simp] theorem dv_dvP_ne_lFll : dvP ≠ lFll := by decide
@[simp] theorem dv_dvP_ne_lFls : dvP ≠ lFls := by decide
@[simp] theorem dv_dvP_ne_lFle : dvP ≠ lFle := by decide
@[simp] theorem dv_dvP_ne_lKb : dvP ≠ lKb := by decide
@[simp] theorem dv_dvP2_ne_dvW : dvP2 ≠ dvW := by decide
@[simp] theorem dv_dvP2_ne_dvT : dvP2 ≠ dvT := by decide
@[simp] theorem dv_dvP2_ne_dvB : dvP2 ≠ dvB := by decide
@[simp] theorem dv_dvP2_ne_dvR : dvP2 ≠ dvR := by decide
@[simp] theorem dv_dvP2_ne_dvQ : dvP2 ≠ dvQ := by decide
@[simp] theorem dv_dvP2_ne_dvJ : dvP2 ≠ dvJ := by decide
@[simp] theorem dv_dvP2_ne_dvPa : dvP2 ≠ dvPa := by decide
@[simp] theorem dv_dvP2_ne_dvPq : dvP2 ≠ dvPq := by decide
@[simp] theorem dv_dvP2_ne_dvD : dvP2 ≠ dvD := by decide
@[simp] theorem dv_dvP2_ne_dvQw : dvP2 ≠ dvQw := by decide
@[simp] theorem dv_dvP2_ne_dvM : dvP2 ≠ dvM := by decide
@[simp] theorem dv_dvP2_ne_dvS : dvP2 ≠ dvS := by decide
@[simp] theorem dv_dvP2_ne_dvC : dvP2 ≠ dvC := by decide
@[simp] theorem dv_dvP2_ne_dvK : dvP2 ≠ dvK := by decide
@[simp] theorem dv_dvP2_ne_dvP : dvP2 ≠ dvP := by decide
@[simp] theorem dv_dvP2_ne_rX : dvP2 ≠ rX := by decide
@[simp] theorem dv_dvP2_ne_rY : dvP2 ≠ rY := by decide
@[simp] theorem dv_dvP2_ne_rLa : dvP2 ≠ rLa := by decide
@[simp] theorem dv_dvP2_ne_rLb : dvP2 ≠ rLb := by decide
@[simp] theorem dv_dvP2_ne_rZ : dvP2 ≠ rZ := by decide
@[simp] theorem dv_dvP2_ne_mQz : dvP2 ≠ mQz := by decide
@[simp] theorem dv_dvP2_ne_mZi : dvP2 ≠ mZi := by decide
@[simp] theorem dv_dvP2_ne_mN : dvP2 ≠ mN := by decide
@[simp] theorem dv_dvP2_ne_lSrc : dvP2 ≠ lSrc := by decide
@[simp] theorem dv_dvP2_ne_lDst : dvP2 ≠ lDst := by decide
@[simp] theorem dv_dvP2_ne_lCi : dvP2 ≠ lCi := by decide
@[simp] theorem dv_dvP2_ne_lCz : dvP2 ≠ lCz := by decide
@[simp] theorem dv_dvP2_ne_lCn : dvP2 ≠ lCn := by decide
@[simp] theorem dv_dvP2_ne_sU : dvP2 ≠ sU := by decide
@[simp] theorem dv_dvP2_ne_sV : dvP2 ≠ sV := by decide
@[simp] theorem dv_dvP2_ne_sD1 : dvP2 ≠ sD1 := by decide
@[simp] theorem dv_dvP2_ne_sD : dvP2 ≠ sD := by decide
@[simp] theorem dv_dvP2_ne_sB : dvP2 ≠ sB := by decide
@[simp] theorem dv_dvP2_ne_sQo : dvP2 ≠ sQo := by decide
@[simp] theorem dv_dvP2_ne_sLa : dvP2 ≠ sLa := by decide
@[simp] theorem dv_dvP2_ne_sK : dvP2 ≠ sK := by decide
@[simp] theorem dv_dvP2_ne_sL : dvP2 ≠ sL := by decide
@[simp] theorem dv_dvP2_ne_lDir : dvP2 ≠ lDir := by decide
@[simp] theorem dv_dvP2_ne_lFln : dvP2 ≠ lFln := by decide
@[simp] theorem dv_dvP2_ne_lFll : dvP2 ≠ lFll := by decide
@[simp] theorem dv_dvP2_ne_lFls : dvP2 ≠ lFls := by decide
@[simp] theorem dv_dvP2_ne_lFle : dvP2 ≠ lFle := by decide
@[simp] theorem dv_dvP2_ne_lKb : dvP2 ≠ lKb := by decide
@[simp] theorem dv_rX_ne_dvW : rX ≠ dvW := by decide
@[simp] theorem dv_rX_ne_dvT : rX ≠ dvT := by decide
@[simp] theorem dv_rX_ne_dvB : rX ≠ dvB := by decide
@[simp] theorem dv_rX_ne_dvR : rX ≠ dvR := by decide
@[simp] theorem dv_rX_ne_dvQ : rX ≠ dvQ := by decide
@[simp] theorem dv_rX_ne_dvJ : rX ≠ dvJ := by decide
@[simp] theorem dv_rX_ne_dvPa : rX ≠ dvPa := by decide
@[simp] theorem dv_rX_ne_dvPq : rX ≠ dvPq := by decide
@[simp] theorem dv_rX_ne_dvD : rX ≠ dvD := by decide
@[simp] theorem dv_rX_ne_dvQw : rX ≠ dvQw := by decide
@[simp] theorem dv_rX_ne_dvM : rX ≠ dvM := by decide
@[simp] theorem dv_rX_ne_dvS : rX ≠ dvS := by decide
@[simp] theorem dv_rX_ne_dvC : rX ≠ dvC := by decide
@[simp] theorem dv_rX_ne_dvK : rX ≠ dvK := by decide
@[simp] theorem dv_rX_ne_dvP : rX ≠ dvP := by decide
@[simp] theorem dv_rX_ne_dvP2 : rX ≠ dvP2 := by decide
@[simp] theorem dv_rX_ne_rY : rX ≠ rY := by decide
@[simp] theorem dv_rX_ne_rLa : rX ≠ rLa := by decide
@[simp] theorem dv_rX_ne_rLb : rX ≠ rLb := by decide
@[simp] theorem dv_rX_ne_rZ : rX ≠ rZ := by decide
@[simp] theorem dv_rX_ne_mQz : rX ≠ mQz := by decide
@[simp] theorem dv_rX_ne_mZi : rX ≠ mZi := by decide
@[simp] theorem dv_rX_ne_mN : rX ≠ mN := by decide
@[simp] theorem dv_rX_ne_lSrc : rX ≠ lSrc := by decide
@[simp] theorem dv_rX_ne_lDst : rX ≠ lDst := by decide
@[simp] theorem dv_rX_ne_lCi : rX ≠ lCi := by decide
@[simp] theorem dv_rX_ne_lCz : rX ≠ lCz := by decide
@[simp] theorem dv_rX_ne_lCn : rX ≠ lCn := by decide
@[simp] theorem dv_rX_ne_sU : rX ≠ sU := by decide
@[simp] theorem dv_rX_ne_sV : rX ≠ sV := by decide
@[simp] theorem dv_rX_ne_sD1 : rX ≠ sD1 := by decide
@[simp] theorem dv_rX_ne_sD : rX ≠ sD := by decide
@[simp] theorem dv_rX_ne_sB : rX ≠ sB := by decide
@[simp] theorem dv_rX_ne_sQo : rX ≠ sQo := by decide
@[simp] theorem dv_rX_ne_sLa : rX ≠ sLa := by decide
@[simp] theorem dv_rX_ne_sK : rX ≠ sK := by decide
@[simp] theorem dv_rX_ne_sL : rX ≠ sL := by decide
@[simp] theorem dv_rX_ne_lDir : rX ≠ lDir := by decide
@[simp] theorem dv_rX_ne_lFln : rX ≠ lFln := by decide
@[simp] theorem dv_rX_ne_lFll : rX ≠ lFll := by decide
@[simp] theorem dv_rX_ne_lFls : rX ≠ lFls := by decide
@[simp] theorem dv_rX_ne_lFle : rX ≠ lFle := by decide
@[simp] theorem dv_rX_ne_lKb : rX ≠ lKb := by decide
@[simp] theorem dv_rY_ne_dvW : rY ≠ dvW := by decide
@[simp] theorem dv_rY_ne_dvT : rY ≠ dvT := by decide
@[simp] theorem dv_rY_ne_dvB : rY ≠ dvB := by decide
@[simp] theorem dv_rY_ne_dvR : rY ≠ dvR := by decide
@[simp] theorem dv_rY_ne_dvQ : rY ≠ dvQ := by decide
@[simp] theorem dv_rY_ne_dvJ : rY ≠ dvJ := by decide
@[simp] theorem dv_rY_ne_dvPa : rY ≠ dvPa := by decide
@[simp] theorem dv_rY_ne_dvPq : rY ≠ dvPq := by decide
@[simp] theorem dv_rY_ne_dvD : rY ≠ dvD := by decide
@[simp] theorem dv_rY_ne_dvQw : rY ≠ dvQw := by decide
@[simp] theorem dv_rY_ne_dvM : rY ≠ dvM := by decide
@[simp] theorem dv_rY_ne_dvS : rY ≠ dvS := by decide
@[simp] theorem dv_rY_ne_dvC : rY ≠ dvC := by decide
@[simp] theorem dv_rY_ne_dvK : rY ≠ dvK := by decide
@[simp] theorem dv_rY_ne_dvP : rY ≠ dvP := by decide
@[simp] theorem dv_rY_ne_dvP2 : rY ≠ dvP2 := by decide
@[simp] theorem dv_rY_ne_rX : rY ≠ rX := by decide
@[simp] theorem dv_rY_ne_rLa : rY ≠ rLa := by decide
@[simp] theorem dv_rY_ne_rLb : rY ≠ rLb := by decide
@[simp] theorem dv_rY_ne_rZ : rY ≠ rZ := by decide
@[simp] theorem dv_rY_ne_mQz : rY ≠ mQz := by decide
@[simp] theorem dv_rY_ne_mZi : rY ≠ mZi := by decide
@[simp] theorem dv_rY_ne_mN : rY ≠ mN := by decide
@[simp] theorem dv_rY_ne_lSrc : rY ≠ lSrc := by decide
@[simp] theorem dv_rY_ne_lDst : rY ≠ lDst := by decide
@[simp] theorem dv_rY_ne_lCi : rY ≠ lCi := by decide
@[simp] theorem dv_rY_ne_lCz : rY ≠ lCz := by decide
@[simp] theorem dv_rY_ne_lCn : rY ≠ lCn := by decide
@[simp] theorem dv_rY_ne_sU : rY ≠ sU := by decide
@[simp] theorem dv_rY_ne_sV : rY ≠ sV := by decide
@[simp] theorem dv_rY_ne_sD1 : rY ≠ sD1 := by decide
@[simp] theorem dv_rY_ne_sD : rY ≠ sD := by decide
@[simp] theorem dv_rY_ne_sB : rY ≠ sB := by decide
@[simp] theorem dv_rY_ne_sQo : rY ≠ sQo := by decide
@[simp] theorem dv_rY_ne_sLa : rY ≠ sLa := by decide
@[simp] theorem dv_rY_ne_sK : rY ≠ sK := by decide
@[simp] theorem dv_rY_ne_sL : rY ≠ sL := by decide
@[simp] theorem dv_rY_ne_lDir : rY ≠ lDir := by decide
@[simp] theorem dv_rY_ne_lFln : rY ≠ lFln := by decide
@[simp] theorem dv_rY_ne_lFll : rY ≠ lFll := by decide
@[simp] theorem dv_rY_ne_lFls : rY ≠ lFls := by decide
@[simp] theorem dv_rY_ne_lFle : rY ≠ lFle := by decide
@[simp] theorem dv_rY_ne_lKb : rY ≠ lKb := by decide
@[simp] theorem dv_rLa_ne_dvW : rLa ≠ dvW := by decide
@[simp] theorem dv_rLa_ne_dvT : rLa ≠ dvT := by decide
@[simp] theorem dv_rLa_ne_dvB : rLa ≠ dvB := by decide
@[simp] theorem dv_rLa_ne_dvR : rLa ≠ dvR := by decide
@[simp] theorem dv_rLa_ne_dvQ : rLa ≠ dvQ := by decide
@[simp] theorem dv_rLa_ne_dvJ : rLa ≠ dvJ := by decide
@[simp] theorem dv_rLa_ne_dvPa : rLa ≠ dvPa := by decide
@[simp] theorem dv_rLa_ne_dvPq : rLa ≠ dvPq := by decide
@[simp] theorem dv_rLa_ne_dvD : rLa ≠ dvD := by decide
@[simp] theorem dv_rLa_ne_dvQw : rLa ≠ dvQw := by decide
@[simp] theorem dv_rLa_ne_dvM : rLa ≠ dvM := by decide
@[simp] theorem dv_rLa_ne_dvS : rLa ≠ dvS := by decide
@[simp] theorem dv_rLa_ne_dvC : rLa ≠ dvC := by decide
@[simp] theorem dv_rLa_ne_dvK : rLa ≠ dvK := by decide
@[simp] theorem dv_rLa_ne_dvP : rLa ≠ dvP := by decide
@[simp] theorem dv_rLa_ne_dvP2 : rLa ≠ dvP2 := by decide
@[simp] theorem dv_rLa_ne_rX : rLa ≠ rX := by decide
@[simp] theorem dv_rLa_ne_rY : rLa ≠ rY := by decide
@[simp] theorem dv_rLa_ne_rLb : rLa ≠ rLb := by decide
@[simp] theorem dv_rLa_ne_rZ : rLa ≠ rZ := by decide
@[simp] theorem dv_rLa_ne_mQz : rLa ≠ mQz := by decide
@[simp] theorem dv_rLa_ne_mZi : rLa ≠ mZi := by decide
@[simp] theorem dv_rLa_ne_mN : rLa ≠ mN := by decide
@[simp] theorem dv_rLa_ne_lSrc : rLa ≠ lSrc := by decide
@[simp] theorem dv_rLa_ne_lDst : rLa ≠ lDst := by decide
@[simp] theorem dv_rLa_ne_lCi : rLa ≠ lCi := by decide
@[simp] theorem dv_rLa_ne_lCz : rLa ≠ lCz := by decide
@[simp] theorem dv_rLa_ne_lCn : rLa ≠ lCn := by decide
@[simp] theorem dv_rLa_ne_sU : rLa ≠ sU := by decide
@[simp] theorem dv_rLa_ne_sV : rLa ≠ sV := by decide
@[simp] theorem dv_rLa_ne_sD1 : rLa ≠ sD1 := by decide
@[simp] theorem dv_rLa_ne_sD : rLa ≠ sD := by decide
@[simp] theorem dv_rLa_ne_sB : rLa ≠ sB := by decide
@[simp] theorem dv_rLa_ne_sQo : rLa ≠ sQo := by decide
@[simp] theorem dv_rLa_ne_sLa : rLa ≠ sLa := by decide
@[simp] theorem dv_rLa_ne_sK : rLa ≠ sK := by decide
@[simp] theorem dv_rLa_ne_sL : rLa ≠ sL := by decide
@[simp] theorem dv_rLa_ne_lDir : rLa ≠ lDir := by decide
@[simp] theorem dv_rLa_ne_lFln : rLa ≠ lFln := by decide
@[simp] theorem dv_rLa_ne_lFll : rLa ≠ lFll := by decide
@[simp] theorem dv_rLa_ne_lFls : rLa ≠ lFls := by decide
@[simp] theorem dv_rLa_ne_lFle : rLa ≠ lFle := by decide
@[simp] theorem dv_rLa_ne_lKb : rLa ≠ lKb := by decide
@[simp] theorem dv_rLb_ne_dvW : rLb ≠ dvW := by decide
@[simp] theorem dv_rLb_ne_dvT : rLb ≠ dvT := by decide
@[simp] theorem dv_rLb_ne_dvB : rLb ≠ dvB := by decide
@[simp] theorem dv_rLb_ne_dvR : rLb ≠ dvR := by decide
@[simp] theorem dv_rLb_ne_dvQ : rLb ≠ dvQ := by decide
@[simp] theorem dv_rLb_ne_dvJ : rLb ≠ dvJ := by decide
@[simp] theorem dv_rLb_ne_dvPa : rLb ≠ dvPa := by decide
@[simp] theorem dv_rLb_ne_dvPq : rLb ≠ dvPq := by decide
@[simp] theorem dv_rLb_ne_dvD : rLb ≠ dvD := by decide
@[simp] theorem dv_rLb_ne_dvQw : rLb ≠ dvQw := by decide
@[simp] theorem dv_rLb_ne_dvM : rLb ≠ dvM := by decide
@[simp] theorem dv_rLb_ne_dvS : rLb ≠ dvS := by decide
@[simp] theorem dv_rLb_ne_dvC : rLb ≠ dvC := by decide
@[simp] theorem dv_rLb_ne_dvK : rLb ≠ dvK := by decide
@[simp] theorem dv_rLb_ne_dvP : rLb ≠ dvP := by decide
@[simp] theorem dv_rLb_ne_dvP2 : rLb ≠ dvP2 := by decide
@[simp] theorem dv_rLb_ne_rX : rLb ≠ rX := by decide
@[simp] theorem dv_rLb_ne_rY : rLb ≠ rY := by decide
@[simp] theorem dv_rLb_ne_rLa : rLb ≠ rLa := by decide
@[simp] theorem dv_rLb_ne_rZ : rLb ≠ rZ := by decide
@[simp] theorem dv_rLb_ne_mQz : rLb ≠ mQz := by decide
@[simp] theorem dv_rLb_ne_mZi : rLb ≠ mZi := by decide
@[simp] theorem dv_rLb_ne_mN : rLb ≠ mN := by decide
@[simp] theorem dv_rLb_ne_lSrc : rLb ≠ lSrc := by decide
@[simp] theorem dv_rLb_ne_lDst : rLb ≠ lDst := by decide
@[simp] theorem dv_rLb_ne_lCi : rLb ≠ lCi := by decide
@[simp] theorem dv_rLb_ne_lCz : rLb ≠ lCz := by decide
@[simp] theorem dv_rLb_ne_lCn : rLb ≠ lCn := by decide
@[simp] theorem dv_rLb_ne_sU : rLb ≠ sU := by decide
@[simp] theorem dv_rLb_ne_sV : rLb ≠ sV := by decide
@[simp] theorem dv_rLb_ne_sD1 : rLb ≠ sD1 := by decide
@[simp] theorem dv_rLb_ne_sD : rLb ≠ sD := by decide
@[simp] theorem dv_rLb_ne_sB : rLb ≠ sB := by decide
@[simp] theorem dv_rLb_ne_sQo : rLb ≠ sQo := by decide
@[simp] theorem dv_rLb_ne_sLa : rLb ≠ sLa := by decide
@[simp] theorem dv_rLb_ne_sK : rLb ≠ sK := by decide
@[simp] theorem dv_rLb_ne_sL : rLb ≠ sL := by decide
@[simp] theorem dv_rLb_ne_lDir : rLb ≠ lDir := by decide
@[simp] theorem dv_rLb_ne_lFln : rLb ≠ lFln := by decide
@[simp] theorem dv_rLb_ne_lFll : rLb ≠ lFll := by decide
@[simp] theorem dv_rLb_ne_lFls : rLb ≠ lFls := by decide
@[simp] theorem dv_rLb_ne_lFle : rLb ≠ lFle := by decide
@[simp] theorem dv_rLb_ne_lKb : rLb ≠ lKb := by decide
@[simp] theorem dv_rZ_ne_dvW : rZ ≠ dvW := by decide
@[simp] theorem dv_rZ_ne_dvT : rZ ≠ dvT := by decide
@[simp] theorem dv_rZ_ne_dvB : rZ ≠ dvB := by decide
@[simp] theorem dv_rZ_ne_dvR : rZ ≠ dvR := by decide
@[simp] theorem dv_rZ_ne_dvQ : rZ ≠ dvQ := by decide
@[simp] theorem dv_rZ_ne_dvJ : rZ ≠ dvJ := by decide
@[simp] theorem dv_rZ_ne_dvPa : rZ ≠ dvPa := by decide
@[simp] theorem dv_rZ_ne_dvPq : rZ ≠ dvPq := by decide
@[simp] theorem dv_rZ_ne_dvD : rZ ≠ dvD := by decide
@[simp] theorem dv_rZ_ne_dvQw : rZ ≠ dvQw := by decide
@[simp] theorem dv_rZ_ne_dvM : rZ ≠ dvM := by decide
@[simp] theorem dv_rZ_ne_dvS : rZ ≠ dvS := by decide
@[simp] theorem dv_rZ_ne_dvC : rZ ≠ dvC := by decide
@[simp] theorem dv_rZ_ne_dvK : rZ ≠ dvK := by decide
@[simp] theorem dv_rZ_ne_dvP : rZ ≠ dvP := by decide
@[simp] theorem dv_rZ_ne_dvP2 : rZ ≠ dvP2 := by decide
@[simp] theorem dv_rZ_ne_rX : rZ ≠ rX := by decide
@[simp] theorem dv_rZ_ne_rY : rZ ≠ rY := by decide
@[simp] theorem dv_rZ_ne_rLa : rZ ≠ rLa := by decide
@[simp] theorem dv_rZ_ne_rLb : rZ ≠ rLb := by decide
@[simp] theorem dv_rZ_ne_mQz : rZ ≠ mQz := by decide
@[simp] theorem dv_rZ_ne_mZi : rZ ≠ mZi := by decide
@[simp] theorem dv_rZ_ne_mN : rZ ≠ mN := by decide
@[simp] theorem dv_rZ_ne_lSrc : rZ ≠ lSrc := by decide
@[simp] theorem dv_rZ_ne_lDst : rZ ≠ lDst := by decide
@[simp] theorem dv_rZ_ne_lCi : rZ ≠ lCi := by decide
@[simp] theorem dv_rZ_ne_lCz : rZ ≠ lCz := by decide
@[simp] theorem dv_rZ_ne_lCn : rZ ≠ lCn := by decide
@[simp] theorem dv_rZ_ne_sU : rZ ≠ sU := by decide
@[simp] theorem dv_rZ_ne_sV : rZ ≠ sV := by decide
@[simp] theorem dv_rZ_ne_sD1 : rZ ≠ sD1 := by decide
@[simp] theorem dv_rZ_ne_sD : rZ ≠ sD := by decide
@[simp] theorem dv_rZ_ne_sB : rZ ≠ sB := by decide
@[simp] theorem dv_rZ_ne_sQo : rZ ≠ sQo := by decide
@[simp] theorem dv_rZ_ne_sLa : rZ ≠ sLa := by decide
@[simp] theorem dv_rZ_ne_sK : rZ ≠ sK := by decide
@[simp] theorem dv_rZ_ne_sL : rZ ≠ sL := by decide
@[simp] theorem dv_rZ_ne_lDir : rZ ≠ lDir := by decide
@[simp] theorem dv_rZ_ne_lFln : rZ ≠ lFln := by decide
@[simp] theorem dv_rZ_ne_lFll : rZ ≠ lFll := by decide
@[simp] theorem dv_rZ_ne_lFls : rZ ≠ lFls := by decide
@[simp] theorem dv_rZ_ne_lFle : rZ ≠ lFle := by decide
@[simp] theorem dv_rZ_ne_lKb : rZ ≠ lKb := by decide
@[simp] theorem dv_mQz_ne_dvW : mQz ≠ dvW := by decide
@[simp] theorem dv_mQz_ne_dvT : mQz ≠ dvT := by decide
@[simp] theorem dv_mQz_ne_dvB : mQz ≠ dvB := by decide
@[simp] theorem dv_mQz_ne_dvR : mQz ≠ dvR := by decide
@[simp] theorem dv_mQz_ne_dvQ : mQz ≠ dvQ := by decide
@[simp] theorem dv_mQz_ne_dvJ : mQz ≠ dvJ := by decide
@[simp] theorem dv_mQz_ne_dvPa : mQz ≠ dvPa := by decide
@[simp] theorem dv_mQz_ne_dvPq : mQz ≠ dvPq := by decide
@[simp] theorem dv_mQz_ne_dvD : mQz ≠ dvD := by decide
@[simp] theorem dv_mQz_ne_dvQw : mQz ≠ dvQw := by decide
@[simp] theorem dv_mQz_ne_dvM : mQz ≠ dvM := by decide
@[simp] theorem dv_mQz_ne_dvS : mQz ≠ dvS := by decide
@[simp] theorem dv_mQz_ne_dvC : mQz ≠ dvC := by decide
@[simp] theorem dv_mQz_ne_dvK : mQz ≠ dvK := by decide
@[simp] theorem dv_mQz_ne_dvP : mQz ≠ dvP := by decide
@[simp] theorem dv_mQz_ne_dvP2 : mQz ≠ dvP2 := by decide
@[simp] theorem dv_mQz_ne_rX : mQz ≠ rX := by decide
@[simp] theorem dv_mQz_ne_rY : mQz ≠ rY := by decide
@[simp] theorem dv_mQz_ne_rLa : mQz ≠ rLa := by decide
@[simp] theorem dv_mQz_ne_rLb : mQz ≠ rLb := by decide
@[simp] theorem dv_mQz_ne_rZ : mQz ≠ rZ := by decide
@[simp] theorem dv_mQz_ne_mZi : mQz ≠ mZi := by decide
@[simp] theorem dv_mQz_ne_mN : mQz ≠ mN := by decide
@[simp] theorem dv_mQz_ne_lSrc : mQz ≠ lSrc := by decide
@[simp] theorem dv_mQz_ne_lDst : mQz ≠ lDst := by decide
@[simp] theorem dv_mQz_ne_lCi : mQz ≠ lCi := by decide
@[simp] theorem dv_mQz_ne_lCz : mQz ≠ lCz := by decide
@[simp] theorem dv_mQz_ne_lCn : mQz ≠ lCn := by decide
@[simp] theorem dv_mQz_ne_sU : mQz ≠ sU := by decide
@[simp] theorem dv_mQz_ne_sV : mQz ≠ sV := by decide
@[simp] theorem dv_mQz_ne_sD1 : mQz ≠ sD1 := by decide
@[simp] theorem dv_mQz_ne_sD : mQz ≠ sD := by decide
@[simp] theorem dv_mQz_ne_sB : mQz ≠ sB := by decide
@[simp] theorem dv_mQz_ne_sQo : mQz ≠ sQo := by decide
@[simp] theorem dv_mQz_ne_sLa : mQz ≠ sLa := by decide
@[simp] theorem dv_mQz_ne_sK : mQz ≠ sK := by decide
@[simp] theorem dv_mQz_ne_sL : mQz ≠ sL := by decide
@[simp] theorem dv_mQz_ne_lDir : mQz ≠ lDir := by decide
@[simp] theorem dv_mQz_ne_lFln : mQz ≠ lFln := by decide
@[simp] theorem dv_mQz_ne_lFll : mQz ≠ lFll := by decide
@[simp] theorem dv_mQz_ne_lFls : mQz ≠ lFls := by decide
@[simp] theorem dv_mQz_ne_lFle : mQz ≠ lFle := by decide
@[simp] theorem dv_mQz_ne_lKb : mQz ≠ lKb := by decide
@[simp] theorem dv_mZi_ne_dvW : mZi ≠ dvW := by decide
@[simp] theorem dv_mZi_ne_dvT : mZi ≠ dvT := by decide
@[simp] theorem dv_mZi_ne_dvB : mZi ≠ dvB := by decide
@[simp] theorem dv_mZi_ne_dvR : mZi ≠ dvR := by decide
@[simp] theorem dv_mZi_ne_dvQ : mZi ≠ dvQ := by decide
@[simp] theorem dv_mZi_ne_dvJ : mZi ≠ dvJ := by decide
@[simp] theorem dv_mZi_ne_dvPa : mZi ≠ dvPa := by decide
@[simp] theorem dv_mZi_ne_dvPq : mZi ≠ dvPq := by decide
@[simp] theorem dv_mZi_ne_dvD : mZi ≠ dvD := by decide
@[simp] theorem dv_mZi_ne_dvQw : mZi ≠ dvQw := by decide
@[simp] theorem dv_mZi_ne_dvM : mZi ≠ dvM := by decide
@[simp] theorem dv_mZi_ne_dvS : mZi ≠ dvS := by decide
@[simp] theorem dv_mZi_ne_dvC : mZi ≠ dvC := by decide
@[simp] theorem dv_mZi_ne_dvK : mZi ≠ dvK := by decide
@[simp] theorem dv_mZi_ne_dvP : mZi ≠ dvP := by decide
@[simp] theorem dv_mZi_ne_dvP2 : mZi ≠ dvP2 := by decide
@[simp] theorem dv_mZi_ne_rX : mZi ≠ rX := by decide
@[simp] theorem dv_mZi_ne_rY : mZi ≠ rY := by decide
@[simp] theorem dv_mZi_ne_rLa : mZi ≠ rLa := by decide
@[simp] theorem dv_mZi_ne_rLb : mZi ≠ rLb := by decide
@[simp] theorem dv_mZi_ne_rZ : mZi ≠ rZ := by decide
@[simp] theorem dv_mZi_ne_mQz : mZi ≠ mQz := by decide
@[simp] theorem dv_mZi_ne_mN : mZi ≠ mN := by decide
@[simp] theorem dv_mZi_ne_lSrc : mZi ≠ lSrc := by decide
@[simp] theorem dv_mZi_ne_lDst : mZi ≠ lDst := by decide
@[simp] theorem dv_mZi_ne_lCi : mZi ≠ lCi := by decide
@[simp] theorem dv_mZi_ne_lCz : mZi ≠ lCz := by decide
@[simp] theorem dv_mZi_ne_lCn : mZi ≠ lCn := by decide
@[simp] theorem dv_mZi_ne_sU : mZi ≠ sU := by decide
@[simp] theorem dv_mZi_ne_sV : mZi ≠ sV := by decide
@[simp] theorem dv_mZi_ne_sD1 : mZi ≠ sD1 := by decide
@[simp] theorem dv_mZi_ne_sD : mZi ≠ sD := by decide
@[simp] theorem dv_mZi_ne_sB : mZi ≠ sB := by decide
@[simp] theorem dv_mZi_ne_sQo : mZi ≠ sQo := by decide
@[simp] theorem dv_mZi_ne_sLa : mZi ≠ sLa := by decide
@[simp] theorem dv_mZi_ne_sK : mZi ≠ sK := by decide
@[simp] theorem dv_mZi_ne_sL : mZi ≠ sL := by decide
@[simp] theorem dv_mZi_ne_lDir : mZi ≠ lDir := by decide
@[simp] theorem dv_mZi_ne_lFln : mZi ≠ lFln := by decide
@[simp] theorem dv_mZi_ne_lFll : mZi ≠ lFll := by decide
@[simp] theorem dv_mZi_ne_lFls : mZi ≠ lFls := by decide
@[simp] theorem dv_mZi_ne_lFle : mZi ≠ lFle := by decide
@[simp] theorem dv_mZi_ne_lKb : mZi ≠ lKb := by decide
@[simp] theorem dv_mN_ne_dvW : mN ≠ dvW := by decide
@[simp] theorem dv_mN_ne_dvT : mN ≠ dvT := by decide
@[simp] theorem dv_mN_ne_dvB : mN ≠ dvB := by decide
@[simp] theorem dv_mN_ne_dvR : mN ≠ dvR := by decide
@[simp] theorem dv_mN_ne_dvQ : mN ≠ dvQ := by decide
@[simp] theorem dv_mN_ne_dvJ : mN ≠ dvJ := by decide
@[simp] theorem dv_mN_ne_dvPa : mN ≠ dvPa := by decide
@[simp] theorem dv_mN_ne_dvPq : mN ≠ dvPq := by decide
@[simp] theorem dv_mN_ne_dvD : mN ≠ dvD := by decide
@[simp] theorem dv_mN_ne_dvQw : mN ≠ dvQw := by decide
@[simp] theorem dv_mN_ne_dvM : mN ≠ dvM := by decide
@[simp] theorem dv_mN_ne_dvS : mN ≠ dvS := by decide
@[simp] theorem dv_mN_ne_dvC : mN ≠ dvC := by decide
@[simp] theorem dv_mN_ne_dvK : mN ≠ dvK := by decide
@[simp] theorem dv_mN_ne_dvP : mN ≠ dvP := by decide
@[simp] theorem dv_mN_ne_dvP2 : mN ≠ dvP2 := by decide
@[simp] theorem dv_mN_ne_rX : mN ≠ rX := by decide
@[simp] theorem dv_mN_ne_rY : mN ≠ rY := by decide
@[simp] theorem dv_mN_ne_rLa : mN ≠ rLa := by decide
@[simp] theorem dv_mN_ne_rLb : mN ≠ rLb := by decide
@[simp] theorem dv_mN_ne_rZ : mN ≠ rZ := by decide
@[simp] theorem dv_mN_ne_mQz : mN ≠ mQz := by decide
@[simp] theorem dv_mN_ne_mZi : mN ≠ mZi := by decide
@[simp] theorem dv_mN_ne_lSrc : mN ≠ lSrc := by decide
@[simp] theorem dv_mN_ne_lDst : mN ≠ lDst := by decide
@[simp] theorem dv_mN_ne_lCi : mN ≠ lCi := by decide
@[simp] theorem dv_mN_ne_lCz : mN ≠ lCz := by decide
@[simp] theorem dv_mN_ne_lCn : mN ≠ lCn := by decide
@[simp] theorem dv_mN_ne_sU : mN ≠ sU := by decide
@[simp] theorem dv_mN_ne_sV : mN ≠ sV := by decide
@[simp] theorem dv_mN_ne_sD1 : mN ≠ sD1 := by decide
@[simp] theorem dv_mN_ne_sD : mN ≠ sD := by decide
@[simp] theorem dv_mN_ne_sB : mN ≠ sB := by decide
@[simp] theorem dv_mN_ne_sQo : mN ≠ sQo := by decide
@[simp] theorem dv_mN_ne_sLa : mN ≠ sLa := by decide
@[simp] theorem dv_mN_ne_sK : mN ≠ sK := by decide
@[simp] theorem dv_mN_ne_sL : mN ≠ sL := by decide
@[simp] theorem dv_mN_ne_lDir : mN ≠ lDir := by decide
@[simp] theorem dv_mN_ne_lFln : mN ≠ lFln := by decide
@[simp] theorem dv_mN_ne_lFll : mN ≠ lFll := by decide
@[simp] theorem dv_mN_ne_lFls : mN ≠ lFls := by decide
@[simp] theorem dv_mN_ne_lFle : mN ≠ lFle := by decide
@[simp] theorem dv_mN_ne_lKb : mN ≠ lKb := by decide
@[simp] theorem dv_lSrc_ne_dvW : lSrc ≠ dvW := by decide
@[simp] theorem dv_lSrc_ne_dvT : lSrc ≠ dvT := by decide
@[simp] theorem dv_lSrc_ne_dvB : lSrc ≠ dvB := by decide
@[simp] theorem dv_lSrc_ne_dvR : lSrc ≠ dvR := by decide
@[simp] theorem dv_lSrc_ne_dvQ : lSrc ≠ dvQ := by decide
@[simp] theorem dv_lSrc_ne_dvJ : lSrc ≠ dvJ := by decide
@[simp] theorem dv_lSrc_ne_dvPa : lSrc ≠ dvPa := by decide
@[simp] theorem dv_lSrc_ne_dvPq : lSrc ≠ dvPq := by decide
@[simp] theorem dv_lSrc_ne_dvD : lSrc ≠ dvD := by decide
@[simp] theorem dv_lSrc_ne_dvQw : lSrc ≠ dvQw := by decide
@[simp] theorem dv_lSrc_ne_dvM : lSrc ≠ dvM := by decide
@[simp] theorem dv_lSrc_ne_dvS : lSrc ≠ dvS := by decide
@[simp] theorem dv_lSrc_ne_dvC : lSrc ≠ dvC := by decide
@[simp] theorem dv_lSrc_ne_dvK : lSrc ≠ dvK := by decide
@[simp] theorem dv_lSrc_ne_dvP : lSrc ≠ dvP := by decide
@[simp] theorem dv_lSrc_ne_dvP2 : lSrc ≠ dvP2 := by decide
@[simp] theorem dv_lSrc_ne_rX : lSrc ≠ rX := by decide
@[simp] theorem dv_lSrc_ne_rY : lSrc ≠ rY := by decide
@[simp] theorem dv_lSrc_ne_rLa : lSrc ≠ rLa := by decide
@[simp] theorem dv_lSrc_ne_rLb : lSrc ≠ rLb := by decide
@[simp] theorem dv_lSrc_ne_rZ : lSrc ≠ rZ := by decide
@[simp] theorem dv_lSrc_ne_mQz : lSrc ≠ mQz := by decide
@[simp] theorem dv_lSrc_ne_mZi : lSrc ≠ mZi := by decide
@[simp] theorem dv_lSrc_ne_mN : lSrc ≠ mN := by decide
@[simp] theorem dv_lSrc_ne_lDst : lSrc ≠ lDst := by decide
@[simp] theorem dv_lSrc_ne_lCi : lSrc ≠ lCi := by decide
@[simp] theorem dv_lSrc_ne_lCz : lSrc ≠ lCz := by decide
@[simp] theorem dv_lSrc_ne_lCn : lSrc ≠ lCn := by decide
@[simp] theorem dv_lSrc_ne_sU : lSrc ≠ sU := by decide
@[simp] theorem dv_lSrc_ne_sV : lSrc ≠ sV := by decide
@[simp] theorem dv_lSrc_ne_sD1 : lSrc ≠ sD1 := by decide
@[simp] theorem dv_lSrc_ne_sD : lSrc ≠ sD := by decide
@[simp] theorem dv_lSrc_ne_sB : lSrc ≠ sB := by decide
@[simp] theorem dv_lSrc_ne_sQo : lSrc ≠ sQo := by decide
@[simp] theorem dv_lSrc_ne_sLa : lSrc ≠ sLa := by decide
@[simp] theorem dv_lSrc_ne_sK : lSrc ≠ sK := by decide
@[simp] theorem dv_lSrc_ne_sL : lSrc ≠ sL := by decide
@[simp] theorem dv_lSrc_ne_lDir : lSrc ≠ lDir := by decide
@[simp] theorem dv_lSrc_ne_lFln : lSrc ≠ lFln := by decide
@[simp] theorem dv_lSrc_ne_lFll : lSrc ≠ lFll := by decide
@[simp] theorem dv_lSrc_ne_lFls : lSrc ≠ lFls := by decide
@[simp] theorem dv_lSrc_ne_lFle : lSrc ≠ lFle := by decide
@[simp] theorem dv_lSrc_ne_lKb : lSrc ≠ lKb := by decide
@[simp] theorem dv_lDst_ne_dvW : lDst ≠ dvW := by decide
@[simp] theorem dv_lDst_ne_dvT : lDst ≠ dvT := by decide
@[simp] theorem dv_lDst_ne_dvB : lDst ≠ dvB := by decide
@[simp] theorem dv_lDst_ne_dvR : lDst ≠ dvR := by decide
@[simp] theorem dv_lDst_ne_dvQ : lDst ≠ dvQ := by decide
@[simp] theorem dv_lDst_ne_dvJ : lDst ≠ dvJ := by decide
@[simp] theorem dv_lDst_ne_dvPa : lDst ≠ dvPa := by decide
@[simp] theorem dv_lDst_ne_dvPq : lDst ≠ dvPq := by decide
@[simp] theorem dv_lDst_ne_dvD : lDst ≠ dvD := by decide
@[simp] theorem dv_lDst_ne_dvQw : lDst ≠ dvQw := by decide
@[simp] theorem dv_lDst_ne_dvM : lDst ≠ dvM := by decide
@[simp] theorem dv_lDst_ne_dvS : lDst ≠ dvS := by decide
@[simp] theorem dv_lDst_ne_dvC : lDst ≠ dvC := by decide
@[simp] theorem dv_lDst_ne_dvK : lDst ≠ dvK := by decide
@[simp] theorem dv_lDst_ne_dvP : lDst ≠ dvP := by decide
@[simp] theorem dv_lDst_ne_dvP2 : lDst ≠ dvP2 := by decide
@[simp] theorem dv_lDst_ne_rX : lDst ≠ rX := by decide
@[simp] theorem dv_lDst_ne_rY : lDst ≠ rY := by decide
@[simp] theorem dv_lDst_ne_rLa : lDst ≠ rLa := by decide
@[simp] theorem dv_lDst_ne_rLb : lDst ≠ rLb := by decide
@[simp] theorem dv_lDst_ne_rZ : lDst ≠ rZ := by decide
@[simp] theorem dv_lDst_ne_mQz : lDst ≠ mQz := by decide
@[simp] theorem dv_lDst_ne_mZi : lDst ≠ mZi := by decide
@[simp] theorem dv_lDst_ne_mN : lDst ≠ mN := by decide
@[simp] theorem dv_lDst_ne_lSrc : lDst ≠ lSrc := by decide
@[simp] theorem dv_lDst_ne_lCi : lDst ≠ lCi := by decide
@[simp] theorem dv_lDst_ne_lCz : lDst ≠ lCz := by decide
@[simp] theorem dv_lDst_ne_lCn : lDst ≠ lCn := by decide
@[simp] theorem dv_lDst_ne_sU : lDst ≠ sU := by decide
@[simp] theorem dv_lDst_ne_sV : lDst ≠ sV := by decide
@[simp] theorem dv_lDst_ne_sD1 : lDst ≠ sD1 := by decide
@[simp] theorem dv_lDst_ne_sD : lDst ≠ sD := by decide
@[simp] theorem dv_lDst_ne_sB : lDst ≠ sB := by decide
@[simp] theorem dv_lDst_ne_sQo : lDst ≠ sQo := by decide
@[simp] theorem dv_lDst_ne_sLa : lDst ≠ sLa := by decide
@[simp] theorem dv_lDst_ne_sK : lDst ≠ sK := by decide
@[simp] theorem dv_lDst_ne_sL : lDst ≠ sL := by decide
@[simp] theorem dv_lDst_ne_lDir : lDst ≠ lDir := by decide
@[simp] theorem dv_lDst_ne_lFln : lDst ≠ lFln := by decide
@[simp] theorem dv_lDst_ne_lFll : lDst ≠ lFll := by decide
@[simp] theorem dv_lDst_ne_lFls : lDst ≠ lFls := by decide
@[simp] theorem dv_lDst_ne_lFle : lDst ≠ lFle := by decide
@[simp] theorem dv_lDst_ne_lKb : lDst ≠ lKb := by decide
@[simp] theorem dv_lCi_ne_dvW : lCi ≠ dvW := by decide
@[simp] theorem dv_lCi_ne_dvT : lCi ≠ dvT := by decide
@[simp] theorem dv_lCi_ne_dvB : lCi ≠ dvB := by decide
@[simp] theorem dv_lCi_ne_dvR : lCi ≠ dvR := by decide
@[simp] theorem dv_lCi_ne_dvQ : lCi ≠ dvQ := by decide
@[simp] theorem dv_lCi_ne_dvJ : lCi ≠ dvJ := by decide
@[simp] theorem dv_lCi_ne_dvPa : lCi ≠ dvPa := by decide
@[simp] theorem dv_lCi_ne_dvPq : lCi ≠ dvPq := by decide
@[simp] theorem dv_lCi_ne_dvD : lCi ≠ dvD := by decide
@[simp] theorem dv_lCi_ne_dvQw : lCi ≠ dvQw := by decide
@[simp] theorem dv_lCi_ne_dvM : lCi ≠ dvM := by decide
@[simp] theorem dv_lCi_ne_dvS : lCi ≠ dvS := by decide
@[simp] theorem dv_lCi_ne_dvC : lCi ≠ dvC := by decide
@[simp] theorem dv_lCi_ne_dvK : lCi ≠ dvK := by decide
@[simp] theorem dv_lCi_ne_dvP : lCi ≠ dvP := by decide
@[simp] theorem dv_lCi_ne_dvP2 : lCi ≠ dvP2 := by decide
@[simp] theorem dv_lCi_ne_rX : lCi ≠ rX := by decide
@[simp] theorem dv_lCi_ne_rY : lCi ≠ rY := by decide
@[simp] theorem dv_lCi_ne_rLa : lCi ≠ rLa := by decide
@[simp] theorem dv_lCi_ne_rLb : lCi ≠ rLb := by decide
@[simp] theorem dv_lCi_ne_rZ : lCi ≠ rZ := by decide
@[simp] theorem dv_lCi_ne_mQz : lCi ≠ mQz := by decide
@[simp] theorem dv_lCi_ne_mZi : lCi ≠ mZi := by decide
@[simp] theorem dv_lCi_ne_mN : lCi ≠ mN := by decide
@[simp] theorem dv_lCi_ne_lSrc : lCi ≠ lSrc := by decide
@[simp] theorem dv_lCi_ne_lDst : lCi ≠ lDst := by decide
@[simp] theorem dv_lCi_ne_lCz : lCi ≠ lCz := by decide
@[simp] theorem dv_lCi_ne_lCn : lCi ≠ lCn := by decide
@[simp] theorem dv_lCi_ne_sU : lCi ≠ sU := by decide
@[simp] theorem dv_lCi_ne_sV : lCi ≠ sV := by decide
@[simp] theorem dv_lCi_ne_sD1 : lCi ≠ sD1 := by decide
@[simp] theorem dv_lCi_ne_sD : lCi ≠ sD := by decide
@[simp] theorem dv_lCi_ne_sB : lCi ≠ sB := by decide
@[simp] theorem dv_lCi_ne_sQo : lCi ≠ sQo := by decide
@[simp] theorem dv_lCi_ne_sLa : lCi ≠ sLa := by decide
@[simp] theorem dv_lCi_ne_sK : lCi ≠ sK := by decide
@[simp] theorem dv_lCi_ne_sL : lCi ≠ sL := by decide
@[simp] theorem dv_lCi_ne_lDir : lCi ≠ lDir := by decide
@[simp] theorem dv_lCi_ne_lFln : lCi ≠ lFln := by decide
@[simp] theorem dv_lCi_ne_lFll : lCi ≠ lFll := by decide
@[simp] theorem dv_lCi_ne_lFls : lCi ≠ lFls := by decide
@[simp] theorem dv_lCi_ne_lFle : lCi ≠ lFle := by decide
@[simp] theorem dv_lCi_ne_lKb : lCi ≠ lKb := by decide
@[simp] theorem dv_lCz_ne_dvW : lCz ≠ dvW := by decide
@[simp] theorem dv_lCz_ne_dvT : lCz ≠ dvT := by decide
@[simp] theorem dv_lCz_ne_dvB : lCz ≠ dvB := by decide
@[simp] theorem dv_lCz_ne_dvR : lCz ≠ dvR := by decide
@[simp] theorem dv_lCz_ne_dvQ : lCz ≠ dvQ := by decide
@[simp] theorem dv_lCz_ne_dvJ : lCz ≠ dvJ := by decide
@[simp] theorem dv_lCz_ne_dvPa : lCz ≠ dvPa := by decide
@[simp] theorem dv_lCz_ne_dvPq : lCz ≠ dvPq := by decide
@[simp] theorem dv_lCz_ne_dvD : lCz ≠ dvD := by decide
@[simp] theorem dv_lCz_ne_dvQw : lCz ≠ dvQw := by decide
@[simp] theorem dv_lCz_ne_dvM : lCz ≠ dvM := by decide
@[simp] theorem dv_lCz_ne_dvS : lCz ≠ dvS := by decide
@[simp] theorem dv_lCz_ne_dvC : lCz ≠ dvC := by decide
@[simp] theorem dv_lCz_ne_dvK : lCz ≠ dvK := by decide
@[simp] theorem dv_lCz_ne_dvP : lCz ≠ dvP := by decide
@[simp] theorem dv_lCz_ne_dvP2 : lCz ≠ dvP2 := by decide
@[simp] theorem dv_lCz_ne_rX : lCz ≠ rX := by decide
@[simp] theorem dv_lCz_ne_rY : lCz ≠ rY := by decide
@[simp] theorem dv_lCz_ne_rLa : lCz ≠ rLa := by decide
@[simp] theorem dv_lCz_ne_rLb : lCz ≠ rLb := by decide
@[simp] theorem dv_lCz_ne_rZ : lCz ≠ rZ := by decide
@[simp] theorem dv_lCz_ne_mQz : lCz ≠ mQz := by decide
@[simp] theorem dv_lCz_ne_mZi : lCz ≠ mZi := by decide
@[simp] theorem dv_lCz_ne_mN : lCz ≠ mN := by decide
@[simp] theorem dv_lCz_ne_lSrc : lCz ≠ lSrc := by decide
@[simp] theorem dv_lCz_ne_lDst : lCz ≠ lDst := by decide
@[simp] theorem dv_lCz_ne_lCi : lCz ≠ lCi := by decide
@[simp] theorem dv_lCz_ne_lCn : lCz ≠ lCn := by decide
@[simp] theorem dv_lCz_ne_sU : lCz ≠ sU := by decide
@[simp] theorem dv_lCz_ne_sV : lCz ≠ sV := by decide
@[simp] theorem dv_lCz_ne_sD1 : lCz ≠ sD1 := by decide
@[simp] theorem dv_lCz_ne_sD : lCz ≠ sD := by decide
@[simp] theorem dv_lCz_ne_sB : lCz ≠ sB := by decide
@[simp] theorem dv_lCz_ne_sQo : lCz ≠ sQo := by decide
@[simp] theorem dv_lCz_ne_sLa : lCz ≠ sLa := by decide
@[simp] theorem dv_lCz_ne_sK : lCz ≠ sK := by decide
@[simp] theorem dv_lCz_ne_sL : lCz ≠ sL := by decide
@[simp] theorem dv_lCz_ne_lDir : lCz ≠ lDir := by decide
@[simp] theorem dv_lCz_ne_lFln : lCz ≠ lFln := by decide
@[simp] theorem dv_lCz_ne_lFll : lCz ≠ lFll := by decide
@[simp] theorem dv_lCz_ne_lFls : lCz ≠ lFls := by decide
@[simp] theorem dv_lCz_ne_lFle : lCz ≠ lFle := by decide
@[simp] theorem dv_lCz_ne_lKb : lCz ≠ lKb := by decide
@[simp] theorem dv_lCn_ne_dvW : lCn ≠ dvW := by decide
@[simp] theorem dv_lCn_ne_dvT : lCn ≠ dvT := by decide
@[simp] theorem dv_lCn_ne_dvB : lCn ≠ dvB := by decide
@[simp] theorem dv_lCn_ne_dvR : lCn ≠ dvR := by decide
@[simp] theorem dv_lCn_ne_dvQ : lCn ≠ dvQ := by decide
@[simp] theorem dv_lCn_ne_dvJ : lCn ≠ dvJ := by decide
@[simp] theorem dv_lCn_ne_dvPa : lCn ≠ dvPa := by decide
@[simp] theorem dv_lCn_ne_dvPq : lCn ≠ dvPq := by decide
@[simp] theorem dv_lCn_ne_dvD : lCn ≠ dvD := by decide
@[simp] theorem dv_lCn_ne_dvQw : lCn ≠ dvQw := by decide
@[simp] theorem dv_lCn_ne_dvM : lCn ≠ dvM := by decide
@[simp] theorem dv_lCn_ne_dvS : lCn ≠ dvS := by decide
@[simp] theorem dv_lCn_ne_dvC : lCn ≠ dvC := by decide
@[simp] theorem dv_lCn_ne_dvK : lCn ≠ dvK := by decide
@[simp] theorem dv_lCn_ne_dvP : lCn ≠ dvP := by decide
@[simp] theorem dv_lCn_ne_dvP2 : lCn ≠ dvP2 := by decide
@[simp] theorem dv_lCn_ne_rX : lCn ≠ rX := by decide
@[simp] theorem dv_lCn_ne_rY : lCn ≠ rY := by decide
@[simp] theorem dv_lCn_ne_rLa : lCn ≠ rLa := by decide
@[simp] theorem dv_lCn_ne_rLb : lCn ≠ rLb := by decide
@[simp] theorem dv_lCn_ne_rZ : lCn ≠ rZ := by decide
@[simp] theorem dv_lCn_ne_mQz : lCn ≠ mQz := by decide
@[simp] theorem dv_lCn_ne_mZi : lCn ≠ mZi := by decide
@[simp] theorem dv_lCn_ne_mN : lCn ≠ mN := by decide
@[simp] theorem dv_lCn_ne_lSrc : lCn ≠ lSrc := by decide
@[simp] theorem dv_lCn_ne_lDst : lCn ≠ lDst := by decide
@[simp] theorem dv_lCn_ne_lCi : lCn ≠ lCi := by decide
@[simp] theorem dv_lCn_ne_lCz : lCn ≠ lCz := by decide
@[simp] theorem dv_lCn_ne_sU : lCn ≠ sU := by decide
@[simp] theorem dv_lCn_ne_sV : lCn ≠ sV := by decide
@[simp] theorem dv_lCn_ne_sD1 : lCn ≠ sD1 := by decide
@[simp] theorem dv_lCn_ne_sD : lCn ≠ sD := by decide
@[simp] theorem dv_lCn_ne_sB : lCn ≠ sB := by decide
@[simp] theorem dv_lCn_ne_sQo : lCn ≠ sQo := by decide
@[simp] theorem dv_lCn_ne_sLa : lCn ≠ sLa := by decide
@[simp] theorem dv_lCn_ne_sK : lCn ≠ sK := by decide
@[simp] theorem dv_lCn_ne_sL : lCn ≠ sL := by decide
@[simp] theorem dv_lCn_ne_lDir : lCn ≠ lDir := by decide
@[simp] theorem dv_lCn_ne_lFln : lCn ≠ lFln := by decide
@[simp] theorem dv_lCn_ne_lFll : lCn ≠ lFll := by decide
@[simp] theorem dv_lCn_ne_lFls : lCn ≠ lFls := by decide
@[simp] theorem dv_lCn_ne_lFle : lCn ≠ lFle := by decide
@[simp] theorem dv_lCn_ne_lKb : lCn ≠ lKb := by decide
@[simp] theorem dv_sU_ne_dvW : sU ≠ dvW := by decide
@[simp] theorem dv_sU_ne_dvT : sU ≠ dvT := by decide
@[simp] theorem dv_sU_ne_dvB : sU ≠ dvB := by decide
@[simp] theorem dv_sU_ne_dvR : sU ≠ dvR := by decide
@[simp] theorem dv_sU_ne_dvQ : sU ≠ dvQ := by decide
@[simp] theorem dv_sU_ne_dvJ : sU ≠ dvJ := by decide
@[simp] theorem dv_sU_ne_dvPa : sU ≠ dvPa := by decide
@[simp] theorem dv_sU_ne_dvPq : sU ≠ dvPq := by decide
@[simp] theorem dv_sU_ne_dvD : sU ≠ dvD := by decide
@[simp] theorem dv_sU_ne_dvQw : sU ≠ dvQw := by decide
@[simp] theorem dv_sU_ne_dvM : sU ≠ dvM := by decide
@[simp] theorem dv_sU_ne_dvS : sU ≠ dvS := by decide
@[simp] theorem dv_sU_ne_dvC : sU ≠ dvC := by decide
@[simp] theorem dv_sU_ne_dvK : sU ≠ dvK := by decide
@[simp] theorem dv_sU_ne_dvP : sU ≠ dvP := by decide
@[simp] theorem dv_sU_ne_dvP2 : sU ≠ dvP2 := by decide
@[simp] theorem dv_sU_ne_rX : sU ≠ rX := by decide
@[simp] theorem dv_sU_ne_rY : sU ≠ rY := by decide
@[simp] theorem dv_sU_ne_rLa : sU ≠ rLa := by decide
@[simp] theorem dv_sU_ne_rLb : sU ≠ rLb := by decide
@[simp] theorem dv_sU_ne_rZ : sU ≠ rZ := by decide
@[simp] theorem dv_sU_ne_mQz : sU ≠ mQz := by decide
@[simp] theorem dv_sU_ne_mZi : sU ≠ mZi := by decide
@[simp] theorem dv_sU_ne_mN : sU ≠ mN := by decide
@[simp] theorem dv_sU_ne_lSrc : sU ≠ lSrc := by decide
@[simp] theorem dv_sU_ne_lDst : sU ≠ lDst := by decide
@[simp] theorem dv_sU_ne_lCi : sU ≠ lCi := by decide
@[simp] theorem dv_sU_ne_lCz : sU ≠ lCz := by decide
@[simp] theorem dv_sU_ne_lCn : sU ≠ lCn := by decide
@[simp] theorem dv_sU_ne_sV : sU ≠ sV := by decide
@[simp] theorem dv_sU_ne_sD1 : sU ≠ sD1 := by decide
@[simp] theorem dv_sU_ne_sD : sU ≠ sD := by decide
@[simp] theorem dv_sU_ne_sB : sU ≠ sB := by decide
@[simp] theorem dv_sU_ne_sQo : sU ≠ sQo := by decide
@[simp] theorem dv_sU_ne_sLa : sU ≠ sLa := by decide
@[simp] theorem dv_sU_ne_sK : sU ≠ sK := by decide
@[simp] theorem dv_sU_ne_sL : sU ≠ sL := by decide
@[simp] theorem dv_sU_ne_lDir : sU ≠ lDir := by decide
@[simp] theorem dv_sU_ne_lFln : sU ≠ lFln := by decide
@[simp] theorem dv_sU_ne_lFll : sU ≠ lFll := by decide
@[simp] theorem dv_sU_ne_lFls : sU ≠ lFls := by decide
@[simp] theorem dv_sU_ne_lFle : sU ≠ lFle := by decide
@[simp] theorem dv_sU_ne_lKb : sU ≠ lKb := by decide
@[simp] theorem dv_sV_ne_dvW : sV ≠ dvW := by decide
@[simp] theorem dv_sV_ne_dvT : sV ≠ dvT := by decide
@[simp] theorem dv_sV_ne_dvB : sV ≠ dvB := by decide
@[simp] theorem dv_sV_ne_dvR : sV ≠ dvR := by decide
@[simp] theorem dv_sV_ne_dvQ : sV ≠ dvQ := by decide
@[simp] theorem dv_sV_ne_dvJ : sV ≠ dvJ := by decide
@[simp] theorem dv_sV_ne_dvPa : sV ≠ dvPa := by decide
@[simp] theorem dv_sV_ne_dvPq : sV ≠ dvPq := by decide
@[simp] theorem dv_sV_ne_dvD : sV ≠ dvD := by decide
@[simp] theorem dv_sV_ne_dvQw : sV ≠ dvQw := by decide
@[simp] theorem dv_sV_ne_dvM : sV ≠ dvM := by decide
@[simp] theorem dv_sV_ne_dvS : sV ≠ dvS := by decide
@[simp] theorem dv_sV_ne_dvC : sV ≠ dvC := by decide
@[simp] theorem dv_sV_ne_dvK : sV ≠ dvK := by decide
@[simp] theorem dv_sV_ne_dvP : sV ≠ dvP := by decide
@[simp] theorem dv_sV_ne_dvP2 : sV ≠ dvP2 := by decide
@[simp] theorem dv_sV_ne_rX : sV ≠ rX := by decide
@[simp] theorem dv_sV_ne_rY : sV ≠ rY := by decide
@[simp] theorem dv_sV_ne_rLa : sV ≠ rLa := by decide
@[simp] theorem dv_sV_ne_rLb : sV ≠ rLb := by decide
@[simp] theorem dv_sV_ne_rZ : sV ≠ rZ := by decide
@[simp] theorem dv_sV_ne_mQz : sV ≠ mQz := by decide
@[simp] theorem dv_sV_ne_mZi : sV ≠ mZi := by decide
@[simp] theorem dv_sV_ne_mN : sV ≠ mN := by decide
@[simp] theorem dv_sV_ne_lSrc : sV ≠ lSrc := by decide
@[simp] theorem dv_sV_ne_lDst : sV ≠ lDst := by decide
@[simp] theorem dv_sV_ne_lCi : sV ≠ lCi := by decide
@[simp] theorem dv_sV_ne_lCz : sV ≠ lCz := by decide
@[simp] theorem dv_sV_ne_lCn : sV ≠ lCn := by decide
@[simp] theorem dv_sV_ne_sU : sV ≠ sU := by decide
@[simp] theorem dv_sV_ne_sD1 : sV ≠ sD1 := by decide
@[simp] theorem dv_sV_ne_sD : sV ≠ sD := by decide
@[simp] theorem dv_sV_ne_sB : sV ≠ sB := by decide
@[simp] theorem dv_sV_ne_sQo : sV ≠ sQo := by decide
@[simp] theorem dv_sV_ne_sLa : sV ≠ sLa := by decide
@[simp] theorem dv_sV_ne_sK : sV ≠ sK := by decide
@[simp] theorem dv_sV_ne_sL : sV ≠ sL := by decide
@[simp] theorem dv_sV_ne_lDir : sV ≠ lDir := by decide
@[simp] theorem dv_sV_ne_lFln : sV ≠ lFln := by decide
@[simp] theorem dv_sV_ne_lFll : sV ≠ lFll := by decide
@[simp] theorem dv_sV_ne_lFls : sV ≠ lFls := by decide
@[simp] theorem dv_sV_ne_lFle : sV ≠ lFle := by decide
@[simp] theorem dv_sV_ne_lKb : sV ≠ lKb := by decide
@[simp] theorem dv_sD1_ne_dvW : sD1 ≠ dvW := by decide
@[simp] theorem dv_sD1_ne_dvT : sD1 ≠ dvT := by decide
@[simp] theorem dv_sD1_ne_dvB : sD1 ≠ dvB := by decide
@[simp] theorem dv_sD1_ne_dvR : sD1 ≠ dvR := by decide
@[simp] theorem dv_sD1_ne_dvQ : sD1 ≠ dvQ := by decide
@[simp] theorem dv_sD1_ne_dvJ : sD1 ≠ dvJ := by decide
@[simp] theorem dv_sD1_ne_dvPa : sD1 ≠ dvPa := by decide
@[simp] theorem dv_sD1_ne_dvPq : sD1 ≠ dvPq := by decide
@[simp] theorem dv_sD1_ne_dvD : sD1 ≠ dvD := by decide
@[simp] theorem dv_sD1_ne_dvQw : sD1 ≠ dvQw := by decide
@[simp] theorem dv_sD1_ne_dvM : sD1 ≠ dvM := by decide
@[simp] theorem dv_sD1_ne_dvS : sD1 ≠ dvS := by decide
@[simp] theorem dv_sD1_ne_dvC : sD1 ≠ dvC := by decide
@[simp] theorem dv_sD1_ne_dvK : sD1 ≠ dvK := by decide
@[simp] theorem dv_sD1_ne_dvP : sD1 ≠ dvP := by decide
@[simp] theorem dv_sD1_ne_dvP2 : sD1 ≠ dvP2 := by decide
@[simp] theorem dv_sD1_ne_rX : sD1 ≠ rX := by decide
@[simp] theorem dv_sD1_ne_rY : sD1 ≠ rY := by decide
@[simp] theorem dv_sD1_ne_rLa : sD1 ≠ rLa := by decide
@[simp] theorem dv_sD1_ne_rLb : sD1 ≠ rLb := by decide
@[simp] theorem dv_sD1_ne_rZ : sD1 ≠ rZ := by decide
@[simp] theorem dv_sD1_ne_mQz : sD1 ≠ mQz := by decide
@[simp] theorem dv_sD1_ne_mZi : sD1 ≠ mZi := by decide
@[simp] theorem dv_sD1_ne_mN : sD1 ≠ mN := by decide
@[simp] theorem dv_sD1_ne_lSrc : sD1 ≠ lSrc := by decide
@[simp] theorem dv_sD1_ne_lDst : sD1 ≠ lDst := by decide
@[simp] theorem dv_sD1_ne_lCi : sD1 ≠ lCi := by decide
@[simp] theorem dv_sD1_ne_lCz : sD1 ≠ lCz := by decide
@[simp] theorem dv_sD1_ne_lCn : sD1 ≠ lCn := by decide
@[simp] theorem dv_sD1_ne_sU : sD1 ≠ sU := by decide
@[simp] theorem dv_sD1_ne_sV : sD1 ≠ sV := by decide
@[simp] theorem dv_sD1_ne_sD : sD1 ≠ sD := by decide
@[simp] theorem dv_sD1_ne_sB : sD1 ≠ sB := by decide
@[simp] theorem dv_sD1_ne_sQo : sD1 ≠ sQo := by decide
@[simp] theorem dv_sD1_ne_sLa : sD1 ≠ sLa := by decide
@[simp] theorem dv_sD1_ne_sK : sD1 ≠ sK := by decide
@[simp] theorem dv_sD1_ne_sL : sD1 ≠ sL := by decide
@[simp] theorem dv_sD1_ne_lDir : sD1 ≠ lDir := by decide
@[simp] theorem dv_sD1_ne_lFln : sD1 ≠ lFln := by decide
@[simp] theorem dv_sD1_ne_lFll : sD1 ≠ lFll := by decide
@[simp] theorem dv_sD1_ne_lFls : sD1 ≠ lFls := by decide
@[simp] theorem dv_sD1_ne_lFle : sD1 ≠ lFle := by decide
@[simp] theorem dv_sD1_ne_lKb : sD1 ≠ lKb := by decide
@[simp] theorem dv_sD_ne_dvW : sD ≠ dvW := by decide
@[simp] theorem dv_sD_ne_dvT : sD ≠ dvT := by decide
@[simp] theorem dv_sD_ne_dvB : sD ≠ dvB := by decide
@[simp] theorem dv_sD_ne_dvR : sD ≠ dvR := by decide
@[simp] theorem dv_sD_ne_dvQ : sD ≠ dvQ := by decide
@[simp] theorem dv_sD_ne_dvJ : sD ≠ dvJ := by decide
@[simp] theorem dv_sD_ne_dvPa : sD ≠ dvPa := by decide
@[simp] theorem dv_sD_ne_dvPq : sD ≠ dvPq := by decide
@[simp] theorem dv_sD_ne_dvD : sD ≠ dvD := by decide
@[simp] theorem dv_sD_ne_dvQw : sD ≠ dvQw := by decide
@[simp] theorem dv_sD_ne_dvM : sD ≠ dvM := by decide
@[simp] theorem dv_sD_ne_dvS : sD ≠ dvS := by decide
@[simp] theorem dv_sD_ne_dvC : sD ≠ dvC := by decide
@[simp] theorem dv_sD_ne_dvK : sD ≠ dvK := by decide
@[simp] theorem dv_sD_ne_dvP : sD ≠ dvP := by decide
@[simp] theorem dv_sD_ne_dvP2 : sD ≠ dvP2 := by decide
@[simp] theorem dv_sD_ne_rX : sD ≠ rX := by decide
@[simp] theorem dv_sD_ne_rY : sD ≠ rY := by decide
@[simp] theorem dv_sD_ne_rLa : sD ≠ rLa := by decide
@[simp] theorem dv_sD_ne_rLb : sD ≠ rLb := by decide
@[simp] theorem dv_sD_ne_rZ : sD ≠ rZ := by decide
@[simp] theorem dv_sD_ne_mQz : sD ≠ mQz := by decide
@[simp] theorem dv_sD_ne_mZi : sD ≠ mZi := by decide
@[simp] theorem dv_sD_ne_mN : sD ≠ mN := by decide
@[simp] theorem dv_sD_ne_lSrc : sD ≠ lSrc := by decide
@[simp] theorem dv_sD_ne_lDst : sD ≠ lDst := by decide
@[simp] theorem dv_sD_ne_lCi : sD ≠ lCi := by decide
@[simp] theorem dv_sD_ne_lCz : sD ≠ lCz := by decide
@[simp] theorem dv_sD_ne_lCn : sD ≠ lCn := by decide
@[simp] theorem dv_sD_ne_sU : sD ≠ sU := by decide
@[simp] theorem dv_sD_ne_sV : sD ≠ sV := by decide
@[simp] theorem dv_sD_ne_sD1 : sD ≠ sD1 := by decide
@[simp] theorem dv_sD_ne_sB : sD ≠ sB := by decide
@[simp] theorem dv_sD_ne_sQo : sD ≠ sQo := by decide
@[simp] theorem dv_sD_ne_sLa : sD ≠ sLa := by decide
@[simp] theorem dv_sD_ne_sK : sD ≠ sK := by decide
@[simp] theorem dv_sD_ne_sL : sD ≠ sL := by decide
@[simp] theorem dv_sD_ne_lDir : sD ≠ lDir := by decide
@[simp] theorem dv_sD_ne_lFln : sD ≠ lFln := by decide
@[simp] theorem dv_sD_ne_lFll : sD ≠ lFll := by decide
@[simp] theorem dv_sD_ne_lFls : sD ≠ lFls := by decide
@[simp] theorem dv_sD_ne_lFle : sD ≠ lFle := by decide
@[simp] theorem dv_sD_ne_lKb : sD ≠ lKb := by decide
@[simp] theorem dv_sB_ne_dvW : sB ≠ dvW := by decide
@[simp] theorem dv_sB_ne_dvT : sB ≠ dvT := by decide
@[simp] theorem dv_sB_ne_dvB : sB ≠ dvB := by decide
@[simp] theorem dv_sB_ne_dvR : sB ≠ dvR := by decide
@[simp] theorem dv_sB_ne_dvQ : sB ≠ dvQ := by decide
@[simp] theorem dv_sB_ne_dvJ : sB ≠ dvJ := by decide
@[simp] theorem dv_sB_ne_dvPa : sB ≠ dvPa := by decide
@[simp] theorem dv_sB_ne_dvPq : sB ≠ dvPq := by decide
@[simp] theorem dv_sB_ne_dvD : sB ≠ dvD := by decide
@[simp] theorem dv_sB_ne_dvQw : sB ≠ dvQw := by decide
@[simp] theorem dv_sB_ne_dvM : sB ≠ dvM := by decide
@[simp] theorem dv_sB_ne_dvS : sB ≠ dvS := by decide
@[simp] theorem dv_sB_ne_dvC : sB ≠ dvC := by decide
@[simp] theorem dv_sB_ne_dvK : sB ≠ dvK := by decide
@[simp] theorem dv_sB_ne_dvP : sB ≠ dvP := by decide
@[simp] theorem dv_sB_ne_dvP2 : sB ≠ dvP2 := by decide
@[simp] theorem dv_sB_ne_rX : sB ≠ rX := by decide
@[simp] theorem dv_sB_ne_rY : sB ≠ rY := by decide
@[simp] theorem dv_sB_ne_rLa : sB ≠ rLa := by decide
@[simp] theorem dv_sB_ne_rLb : sB ≠ rLb := by decide
@[simp] theorem dv_sB_ne_rZ : sB ≠ rZ := by decide
@[simp] theorem dv_sB_ne_mQz : sB ≠ mQz := by decide
@[simp] theorem dv_sB_ne_mZi : sB ≠ mZi := by decide
@[simp] theorem dv_sB_ne_mN : sB ≠ mN := by decide
@[simp] theorem dv_sB_ne_lSrc : sB ≠ lSrc := by decide
@[simp] theorem dv_sB_ne_lDst : sB ≠ lDst := by decide
@[simp] theorem dv_sB_ne_lCi : sB ≠ lCi := by decide
@[simp] theorem dv_sB_ne_lCz : sB ≠ lCz := by decide
@[simp] theorem dv_sB_ne_lCn : sB ≠ lCn := by decide
@[simp] theorem dv_sB_ne_sU : sB ≠ sU := by decide
@[simp] theorem dv_sB_ne_sV : sB ≠ sV := by decide
@[simp] theorem dv_sB_ne_sD1 : sB ≠ sD1 := by decide
@[simp] theorem dv_sB_ne_sD : sB ≠ sD := by decide
@[simp] theorem dv_sB_ne_sQo : sB ≠ sQo := by decide
@[simp] theorem dv_sB_ne_sLa : sB ≠ sLa := by decide
@[simp] theorem dv_sB_ne_sK : sB ≠ sK := by decide
@[simp] theorem dv_sB_ne_sL : sB ≠ sL := by decide
@[simp] theorem dv_sB_ne_lDir : sB ≠ lDir := by decide
@[simp] theorem dv_sB_ne_lFln : sB ≠ lFln := by decide
@[simp] theorem dv_sB_ne_lFll : sB ≠ lFll := by decide
@[simp] theorem dv_sB_ne_lFls : sB ≠ lFls := by decide
@[simp] theorem dv_sB_ne_lFle : sB ≠ lFle := by decide
@[simp] theorem dv_sB_ne_lKb : sB ≠ lKb := by decide
@[simp] theorem dv_sQo_ne_dvW : sQo ≠ dvW := by decide
@[simp] theorem dv_sQo_ne_dvT : sQo ≠ dvT := by decide
@[simp] theorem dv_sQo_ne_dvB : sQo ≠ dvB := by decide
@[simp] theorem dv_sQo_ne_dvR : sQo ≠ dvR := by decide
@[simp] theorem dv_sQo_ne_dvQ : sQo ≠ dvQ := by decide
@[simp] theorem dv_sQo_ne_dvJ : sQo ≠ dvJ := by decide
@[simp] theorem dv_sQo_ne_dvPa : sQo ≠ dvPa := by decide
@[simp] theorem dv_sQo_ne_dvPq : sQo ≠ dvPq := by decide
@[simp] theorem dv_sQo_ne_dvD : sQo ≠ dvD := by decide
@[simp] theorem dv_sQo_ne_dvQw : sQo ≠ dvQw := by decide
@[simp] theorem dv_sQo_ne_dvM : sQo ≠ dvM := by decide
@[simp] theorem dv_sQo_ne_dvS : sQo ≠ dvS := by decide
@[simp] theorem dv_sQo_ne_dvC : sQo ≠ dvC := by decide
@[simp] theorem dv_sQo_ne_dvK : sQo ≠ dvK := by decide
@[simp] theorem dv_sQo_ne_dvP : sQo ≠ dvP := by decide
@[simp] theorem dv_sQo_ne_dvP2 : sQo ≠ dvP2 := by decide
@[simp] theorem dv_sQo_ne_rX : sQo ≠ rX := by decide
@[simp] theorem dv_sQo_ne_rY : sQo ≠ rY := by decide
@[simp] theorem dv_sQo_ne_rLa : sQo ≠ rLa := by decide
@[simp] theorem dv_sQo_ne_rLb : sQo ≠ rLb := by decide
@[simp] theorem dv_sQo_ne_rZ : sQo ≠ rZ := by decide
@[simp] theorem dv_sQo_ne_mQz : sQo ≠ mQz := by decide
@[simp] theorem dv_sQo_ne_mZi : sQo ≠ mZi := by decide
@[simp] theorem dv_sQo_ne_mN : sQo ≠ mN := by decide
@[simp] theorem dv_sQo_ne_lSrc : sQo ≠ lSrc := by decide
@[simp] theorem dv_sQo_ne_lDst : sQo ≠ lDst := by decide
@[simp] theorem dv_sQo_ne_lCi : sQo ≠ lCi := by decide
@[simp] theorem dv_sQo_ne_lCz : sQo ≠ lCz := by decide
@[simp] theorem dv_sQo_ne_lCn : sQo ≠ lCn := by decide
@[simp] theorem dv_sQo_ne_sU : sQo ≠ sU := by decide
@[simp] theorem dv_sQo_ne_sV : sQo ≠ sV := by decide
@[simp] theorem dv_sQo_ne_sD1 : sQo ≠ sD1 := by decide
@[simp] theorem dv_sQo_ne_sD : sQo ≠ sD := by decide
@[simp] theorem dv_sQo_ne_sB : sQo ≠ sB := by decide
@[simp] theorem dv_sQo_ne_sLa : sQo ≠ sLa := by decide
@[simp] theorem dv_sQo_ne_sK : sQo ≠ sK := by decide
@[simp] theorem dv_sQo_ne_sL : sQo ≠ sL := by decide
@[simp] theorem dv_sQo_ne_lDir : sQo ≠ lDir := by decide
@[simp] theorem dv_sQo_ne_lFln : sQo ≠ lFln := by decide
@[simp] theorem dv_sQo_ne_lFll : sQo ≠ lFll := by decide
@[simp] theorem dv_sQo_ne_lFls : sQo ≠ lFls := by decide
@[simp] theorem dv_sQo_ne_lFle : sQo ≠ lFle := by decide
@[simp] theorem dv_sQo_ne_lKb : sQo ≠ lKb := by decide
@[simp] theorem dv_sLa_ne_dvW : sLa ≠ dvW := by decide
@[simp] theorem dv_sLa_ne_dvT : sLa ≠ dvT := by decide
@[simp] theorem dv_sLa_ne_dvB : sLa ≠ dvB := by decide
@[simp] theorem dv_sLa_ne_dvR : sLa ≠ dvR := by decide
@[simp] theorem dv_sLa_ne_dvQ : sLa ≠ dvQ := by decide
@[simp] theorem dv_sLa_ne_dvJ : sLa ≠ dvJ := by decide
@[simp] theorem dv_sLa_ne_dvPa : sLa ≠ dvPa := by decide
@[simp] theorem dv_sLa_ne_dvPq : sLa ≠ dvPq := by decide
@[simp] theorem dv_sLa_ne_dvD : sLa ≠ dvD := by decide
@[simp] theorem dv_sLa_ne_dvQw : sLa ≠ dvQw := by decide
@[simp] theorem dv_sLa_ne_dvM : sLa ≠ dvM := by decide
@[simp] theorem dv_sLa_ne_dvS : sLa ≠ dvS := by decide
@[simp] theorem dv_sLa_ne_dvC : sLa ≠ dvC := by decide
@[simp] theorem dv_sLa_ne_dvK : sLa ≠ dvK := by decide
@[simp] theorem dv_sLa_ne_dvP : sLa ≠ dvP := by decide
@[simp] theorem dv_sLa_ne_dvP2 : sLa ≠ dvP2 := by decide
@[simp] theorem dv_sLa_ne_rX : sLa ≠ rX := by decide
@[simp] theorem dv_sLa_ne_rY : sLa ≠ rY := by decide
@[simp] theorem dv_sLa_ne_rLa : sLa ≠ rLa := by decide
@[simp] theorem dv_sLa_ne_rLb : sLa ≠ rLb := by decide
@[simp] theorem dv_sLa_ne_rZ : sLa ≠ rZ := by decide
@[simp] theorem dv_sLa_ne_mQz : sLa ≠ mQz := by decide
@[simp] theorem dv_sLa_ne_mZi : sLa ≠ mZi := by decide
@[simp] theorem dv_sLa_ne_mN : sLa ≠ mN := by decide
@[simp] theorem dv_sLa_ne_lSrc : sLa ≠ lSrc := by decide
@[simp] theorem dv_sLa_ne_lDst : sLa ≠ lDst := by decide
@[simp] theorem dv_sLa_ne_lCi : sLa ≠ lCi := by decide
@[simp] theorem dv_sLa_ne_lCz : sLa ≠ lCz := by decide
@[simp] theorem dv_sLa_ne_lCn : sLa ≠ lCn := by decide
@[simp] theorem dv_sLa_ne_sU : sLa ≠ sU := by decide
@[simp] theorem dv_sLa_ne_sV : sLa ≠ sV := by decide
@[simp] theorem dv_sLa_ne_sD1 : sLa ≠ sD1 := by decide
@[simp] theorem dv_sLa_ne_sD : sLa ≠ sD := by decide
@[simp] theorem dv_sLa_ne_sB : sLa ≠ sB := by decide
@[simp] theorem dv_sLa_ne_sQo : sLa ≠ sQo := by decide
@[simp] theorem dv_sLa_ne_sK : sLa ≠ sK := by decide
@[simp] theorem dv_sLa_ne_sL : sLa ≠ sL := by decide
@[simp] theorem dv_sLa_ne_lDir : sLa ≠ lDir := by decide
@[simp] theorem dv_sLa_ne_lFln : sLa ≠ lFln := by decide
@[simp] theorem dv_sLa_ne_lFll : sLa ≠ lFll := by decide
@[simp] theorem dv_sLa_ne_lFls : sLa ≠ lFls := by decide
@[simp] theorem dv_sLa_ne_lFle : sLa ≠ lFle := by decide
@[simp] theorem dv_sLa_ne_lKb : sLa ≠ lKb := by decide
@[simp] theorem dv_sK_ne_dvW : sK ≠ dvW := by decide
@[simp] theorem dv_sK_ne_dvT : sK ≠ dvT := by decide
@[simp] theorem dv_sK_ne_dvB : sK ≠ dvB := by decide
@[simp] theorem dv_sK_ne_dvR : sK ≠ dvR := by decide
@[simp] theorem dv_sK_ne_dvQ : sK ≠ dvQ := by decide
@[simp] theorem dv_sK_ne_dvJ : sK ≠ dvJ := by decide
@[simp] theorem dv_sK_ne_dvPa : sK ≠ dvPa := by decide
@[simp] theorem dv_sK_ne_dvPq : sK ≠ dvPq := by decide
@[simp] theorem dv_sK_ne_dvD : sK ≠ dvD := by decide
@[simp] theorem dv_sK_ne_dvQw : sK ≠ dvQw := by decide
@[simp] theorem dv_sK_ne_dvM : sK ≠ dvM := by decide
@[simp] theorem dv_sK_ne_dvS : sK ≠ dvS := by decide
@[simp] theorem dv_sK_ne_dvC : sK ≠ dvC := by decide
@[simp] theorem dv_sK_ne_dvK : sK ≠ dvK := by decide
@[simp] theorem dv_sK_ne_dvP : sK ≠ dvP := by decide
@[simp] theorem dv_sK_ne_dvP2 : sK ≠ dvP2 := by decide
@[simp] theorem dv_sK_ne_rX : sK ≠ rX := by decide
@[simp] theorem dv_sK_ne_rY : sK ≠ rY := by decide
@[simp] theorem dv_sK_ne_rLa : sK ≠ rLa := by decide
@[simp] theorem dv_sK_ne_rLb : sK ≠ rLb := by decide
@[simp] theorem dv_sK_ne_rZ : sK ≠ rZ := by decide
@[simp] theorem dv_sK_ne_mQz : sK ≠ mQz := by decide
@[simp] theorem dv_sK_ne_mZi : sK ≠ mZi := by decide
@[simp] theorem dv_sK_ne_mN : sK ≠ mN := by decide
@[simp] theorem dv_sK_ne_lSrc : sK ≠ lSrc := by decide
@[simp] theorem dv_sK_ne_lDst : sK ≠ lDst := by decide
@[simp] theorem dv_sK_ne_lCi : sK ≠ lCi := by decide
@[simp] theorem dv_sK_ne_lCz : sK ≠ lCz := by decide
@[simp] theorem dv_sK_ne_lCn : sK ≠ lCn := by decide
@[simp] theorem dv_sK_ne_sU : sK ≠ sU := by decide
@[simp] theorem dv_sK_ne_sV : sK ≠ sV := by decide
@[simp] theorem dv_sK_ne_sD1 : sK ≠ sD1 := by decide
@[simp] theorem dv_sK_ne_sD : sK ≠ sD := by decide
@[simp] theorem dv_sK_ne_sB : sK ≠ sB := by decide
@[simp] theorem dv_sK_ne_sQo : sK ≠ sQo := by decide
@[simp] theorem dv_sK_ne_sLa : sK ≠ sLa := by decide
@[simp] theorem dv_sK_ne_sL : sK ≠ sL := by decide
@[simp] theorem dv_sK_ne_lDir : sK ≠ lDir := by decide
@[simp] theorem dv_sK_ne_lFln : sK ≠ lFln := by decide
@[simp] theorem dv_sK_ne_lFll : sK ≠ lFll := by decide
@[simp] theorem dv_sK_ne_lFls : sK ≠ lFls := by decide
@[simp] theorem dv_sK_ne_lFle : sK ≠ lFle := by decide
@[simp] theorem dv_sK_ne_lKb : sK ≠ lKb := by decide
@[simp] theorem dv_sL_ne_dvW : sL ≠ dvW := by decide
@[simp] theorem dv_sL_ne_dvT : sL ≠ dvT := by decide
@[simp] theorem dv_sL_ne_dvB : sL ≠ dvB := by decide
@[simp] theorem dv_sL_ne_dvR : sL ≠ dvR := by decide
@[simp] theorem dv_sL_ne_dvQ : sL ≠ dvQ := by decide
@[simp] theorem dv_sL_ne_dvJ : sL ≠ dvJ := by decide
@[simp] theorem dv_sL_ne_dvPa : sL ≠ dvPa := by decide
@[simp] theorem dv_sL_ne_dvPq : sL ≠ dvPq := by decide
@[simp] theorem dv_sL_ne_dvD : sL ≠ dvD := by decide
@[simp] theorem dv_sL_ne_dvQw : sL ≠ dvQw := by decide
@[simp] theorem dv_sL_ne_dvM : sL ≠ dvM := by decide
@[simp] theorem dv_sL_ne_dvS : sL ≠ dvS := by decide
@[simp] theorem dv_sL_ne_dvC : sL ≠ dvC := by decide
@[simp] theorem dv_sL_ne_dvK : sL ≠ dvK := by decide
@[simp] theorem dv_sL_ne_dvP : sL ≠ dvP := by decide
@[simp] theorem dv_sL_ne_dvP2 : sL ≠ dvP2 := by decide
@[simp] theorem dv_sL_ne_rX : sL ≠ rX := by decide
@[simp] theorem dv_sL_ne_rY : sL ≠ rY := by decide
@[simp] theorem dv_sL_ne_rLa : sL ≠ rLa := by decide
@[simp] theorem dv_sL_ne_rLb : sL ≠ rLb := by decide
@[simp] theorem dv_sL_ne_rZ : sL ≠ rZ := by decide
@[simp] theorem dv_sL_ne_mQz : sL ≠ mQz := by decide
@[simp] theorem dv_sL_ne_mZi : sL ≠ mZi := by decide
@[simp] theorem dv_sL_ne_mN : sL ≠ mN := by decide
@[simp] theorem dv_sL_ne_lSrc : sL ≠ lSrc := by decide
@[simp] theorem dv_sL_ne_lDst : sL ≠ lDst := by decide
@[simp] theorem dv_sL_ne_lCi : sL ≠ lCi := by decide
@[simp] theorem dv_sL_ne_lCz : sL ≠ lCz := by decide
@[simp] theorem dv_sL_ne_lCn : sL ≠ lCn := by decide
@[simp] theorem dv_sL_ne_sU : sL ≠ sU := by decide
@[simp] theorem dv_sL_ne_sV : sL ≠ sV := by decide
@[simp] theorem dv_sL_ne_sD1 : sL ≠ sD1 := by decide
@[simp] theorem dv_sL_ne_sD : sL ≠ sD := by decide
@[simp] theorem dv_sL_ne_sB : sL ≠ sB := by decide
@[simp] theorem dv_sL_ne_sQo : sL ≠ sQo := by decide
@[simp] theorem dv_sL_ne_sLa : sL ≠ sLa := by decide
@[simp] theorem dv_sL_ne_sK : sL ≠ sK := by decide
@[simp] theorem dv_sL_ne_lDir : sL ≠ lDir := by decide
@[simp] theorem dv_sL_ne_lFln : sL ≠ lFln := by decide
@[simp] theorem dv_sL_ne_lFll : sL ≠ lFll := by decide
@[simp] theorem dv_sL_ne_lFls : sL ≠ lFls := by decide
@[simp] theorem dv_sL_ne_lFle : sL ≠ lFle := by decide
@[simp] theorem dv_sL_ne_lKb : sL ≠ lKb := by decide
@[simp] theorem dv_lDir_ne_dvW : lDir ≠ dvW := by decide
@[simp] theorem dv_lDir_ne_dvT : lDir ≠ dvT := by decide
@[simp] theorem dv_lDir_ne_dvB : lDir ≠ dvB := by decide
@[simp] theorem dv_lDir_ne_dvR : lDir ≠ dvR := by decide
@[simp] theorem dv_lDir_ne_dvQ : lDir ≠ dvQ := by decide
@[simp] theorem dv_lDir_ne_dvJ : lDir ≠ dvJ := by decide
@[simp] theorem dv_lDir_ne_dvPa : lDir ≠ dvPa := by decide
@[simp] theorem dv_lDir_ne_dvPq : lDir ≠ dvPq := by decide
@[simp] theorem dv_lDir_ne_dvD : lDir ≠ dvD := by decide
@[simp] theorem dv_lDir_ne_dvQw : lDir ≠ dvQw := by decide
@[simp] theorem dv_lDir_ne_dvM : lDir ≠ dvM := by decide
@[simp] theorem dv_lDir_ne_dvS : lDir ≠ dvS := by decide
@[simp] theorem dv_lDir_ne_dvC : lDir ≠ dvC := by decide
@[simp] theorem dv_lDir_ne_dvK : lDir ≠ dvK := by decide
@[simp] theorem dv_lDir_ne_dvP : lDir ≠ dvP := by decide
@[simp] theorem dv_lDir_ne_dvP2 : lDir ≠ dvP2 := by decide
@[simp] theorem dv_lDir_ne_rX : lDir ≠ rX := by decide
@[simp] theorem dv_lDir_ne_rY : lDir ≠ rY := by decide
@[simp] theorem dv_lDir_ne_rLa : lDir ≠ rLa := by decide
@[simp] theorem dv_lDir_ne_rLb : lDir ≠ rLb := by decide
@[simp] theorem dv_lDir_ne_rZ : lDir ≠ rZ := by decide
@[simp] theorem dv_lDir_ne_mQz : lDir ≠ mQz := by decide
@[simp] theorem dv_lDir_ne_mZi : lDir ≠ mZi := by decide
@[simp] theorem dv_lDir_ne_mN : lDir ≠ mN := by decide
@[simp] theorem dv_lDir_ne_lSrc : lDir ≠ lSrc := by decide
@[simp] theorem dv_lDir_ne_lDst : lDir ≠ lDst := by decide
@[simp] theorem dv_lDir_ne_lCi : lDir ≠ lCi := by decide
@[simp] theorem dv_lDir_ne_lCz : lDir ≠ lCz := by decide
@[simp] theorem dv_lDir_ne_lCn : lDir ≠ lCn := by decide
@[simp] theorem dv_lDir_ne_sU : lDir ≠ sU := by decide
@[simp] theorem dv_lDir_ne_sV : lDir ≠ sV := by decide
@[simp] theorem dv_lDir_ne_sD1 : lDir ≠ sD1 := by decide
@[simp] theorem dv_lDir_ne_sD : lDir ≠ sD := by decide
@[simp] theorem dv_lDir_ne_sB : lDir ≠ sB := by decide
@[simp] theorem dv_lDir_ne_sQo : lDir ≠ sQo := by decide
@[simp] theorem dv_lDir_ne_sLa : lDir ≠ sLa := by decide
@[simp] theorem dv_lDir_ne_sK : lDir ≠ sK := by decide
@[simp] theorem dv_lDir_ne_sL : lDir ≠ sL := by decide
@[simp] theorem dv_lDir_ne_lFln : lDir ≠ lFln := by decide
@[simp] theorem dv_lDir_ne_lFll : lDir ≠ lFll := by decide
@[simp] theorem dv_lDir_ne_lFls : lDir ≠ lFls := by decide
@[simp] theorem dv_lDir_ne_lFle : lDir ≠ lFle := by decide
@[simp] theorem dv_lDir_ne_lKb : lDir ≠ lKb := by decide
@[simp] theorem dv_lFln_ne_dvW : lFln ≠ dvW := by decide
@[simp] theorem dv_lFln_ne_dvT : lFln ≠ dvT := by decide
@[simp] theorem dv_lFln_ne_dvB : lFln ≠ dvB := by decide
@[simp] theorem dv_lFln_ne_dvR : lFln ≠ dvR := by decide
@[simp] theorem dv_lFln_ne_dvQ : lFln ≠ dvQ := by decide
@[simp] theorem dv_lFln_ne_dvJ : lFln ≠ dvJ := by decide
@[simp] theorem dv_lFln_ne_dvPa : lFln ≠ dvPa := by decide
@[simp] theorem dv_lFln_ne_dvPq : lFln ≠ dvPq := by decide
@[simp] theorem dv_lFln_ne_dvD : lFln ≠ dvD := by decide
@[simp] theorem dv_lFln_ne_dvQw : lFln ≠ dvQw := by decide
@[simp] theorem dv_lFln_ne_dvM : lFln ≠ dvM := by decide
@[simp] theorem dv_lFln_ne_dvS : lFln ≠ dvS := by decide
@[simp] theorem dv_lFln_ne_dvC : lFln ≠ dvC := by decide
@[simp] theorem dv_lFln_ne_dvK : lFln ≠ dvK := by decide
@[simp] theorem dv_lFln_ne_dvP : lFln ≠ dvP := by decide
@[simp] theorem dv_lFln_ne_dvP2 : lFln ≠ dvP2 := by decide
@[simp] theorem dv_lFln_ne_rX : lFln ≠ rX := by decide
@[simp] theorem dv_lFln_ne_rY : lFln ≠ rY := by decide
@[simp] theorem dv_lFln_ne_rLa : lFln ≠ rLa := by decide
@[simp] theorem dv_lFln_ne_rLb : lFln ≠ rLb := by decide
@[simp] theorem dv_lFln_ne_rZ : lFln ≠ rZ := by decide
@[simp] theorem dv_lFln_ne_mQz : lFln ≠ mQz := by decide
@[simp] theorem dv_lFln_ne_mZi : lFln ≠ mZi := by decide
@[simp] theorem dv_lFln_ne_mN : lFln ≠ mN := by decide
@[simp] theorem dv_lFln_ne_lSrc : lFln ≠ lSrc := by decide
@[simp] theorem dv_lFln_ne_lDst : lFln ≠ lDst := by decide
@[simp] theorem dv_lFln_ne_lCi : lFln ≠ lCi := by decide
@[simp] theorem dv_lFln_ne_lCz : lFln ≠ lCz := by decide
@[simp] theorem dv_lFln_ne_lCn : lFln ≠ lCn := by decide
@[simp] theorem dv_lFln_ne_sU : lFln ≠ sU := by decide
@[simp] theorem dv_lFln_ne_sV : lFln ≠ sV := by decide
@[simp] theorem dv_lFln_ne_sD1 : lFln ≠ sD1 := by decide
@[simp] theorem dv_lFln_ne_sD : lFln ≠ sD := by decide
@[simp] theorem dv_lFln_ne_sB : lFln ≠ sB := by decide
@[simp] theorem dv_lFln_ne_sQo : lFln ≠ sQo := by decide
@[simp] theorem dv_lFln_ne_sLa : lFln ≠ sLa := by decide
@[simp] theorem dv_lFln_ne_sK : lFln ≠ sK := by decide
@[simp] theorem dv_lFln_ne_sL : lFln ≠ sL := by decide
@[simp] theorem dv_lFln_ne_lDir : lFln ≠ lDir := by decide
@[simp] theorem dv_lFln_ne_lFll : lFln ≠ lFll := by decide
@[simp] theorem dv_lFln_ne_lFls : lFln ≠ lFls := by decide
@[simp] theorem dv_lFln_ne_lFle : lFln ≠ lFle := by decide
@[simp] theorem dv_lFln_ne_lKb : lFln ≠ lKb := by decide
@[simp] theorem dv_lFll_ne_dvW : lFll ≠ dvW := by decide
@[simp] theorem dv_lFll_ne_dvT : lFll ≠ dvT := by decide
@[simp] theorem dv_lFll_ne_dvB : lFll ≠ dvB := by decide
@[simp] theorem dv_lFll_ne_dvR : lFll ≠ dvR := by decide
@[simp] theorem dv_lFll_ne_dvQ : lFll ≠ dvQ := by decide
@[simp] theorem dv_lFll_ne_dvJ : lFll ≠ dvJ := by decide
@[simp] theorem dv_lFll_ne_dvPa : lFll ≠ dvPa := by decide
@[simp] theorem dv_lFll_ne_dvPq : lFll ≠ dvPq := by decide
@[simp] theorem dv_lFll_ne_dvD : lFll ≠ dvD := by decide
@[simp] theorem dv_lFll_ne_dvQw : lFll ≠ dvQw := by decide
@[simp] theorem dv_lFll_ne_dvM : lFll ≠ dvM := by decide
@[simp] theorem dv_lFll_ne_dvS : lFll ≠ dvS := by decide
@[simp] theorem dv_lFll_ne_dvC : lFll ≠ dvC := by decide
@[simp] theorem dv_lFll_ne_dvK : lFll ≠ dvK := by decide
@[simp] theorem dv_lFll_ne_dvP : lFll ≠ dvP := by decide
@[simp] theorem dv_lFll_ne_dvP2 : lFll ≠ dvP2 := by decide
@[simp] theorem dv_lFll_ne_rX : lFll ≠ rX := by decide
@[simp] theorem dv_lFll_ne_rY : lFll ≠ rY := by decide
@[simp] theorem dv_lFll_ne_rLa : lFll ≠ rLa := by decide
@[simp] theorem dv_lFll_ne_rLb : lFll ≠ rLb := by decide
@[simp] theorem dv_lFll_ne_rZ : lFll ≠ rZ := by decide
@[simp] theorem dv_lFll_ne_mQz : lFll ≠ mQz := by decide
@[simp] theorem dv_lFll_ne_mZi : lFll ≠ mZi := by decide
@[simp] theorem dv_lFll_ne_mN : lFll ≠ mN := by decide
@[simp] theorem dv_lFll_ne_lSrc : lFll ≠ lSrc := by decide
@[simp] theorem dv_lFll_ne_lDst : lFll ≠ lDst := by decide
@[simp] theorem dv_lFll_ne_lCi : lFll ≠ lCi := by decide
@[simp] theorem dv_lFll_ne_lCz : lFll ≠ lCz := by decide
@[simp] theorem dv_lFll_ne_lCn : lFll ≠ lCn := by decide
@[simp] theorem dv_lFll_ne_sU : lFll ≠ sU := by decide
@[simp] theorem dv_lFll_ne_sV : lFll ≠ sV := by decide
@[simp] theorem dv_lFll_ne_sD1 : lFll ≠ sD1 := by decide
@[simp] theorem dv_lFll_ne_sD : lFll ≠ sD := by decide
@[simp] theorem dv_lFll_ne_sB : lFll ≠ sB := by decide
@[simp] theorem dv_lFll_ne_sQo : lFll ≠ sQo := by decide
@[simp] theorem dv_lFll_ne_sLa : lFll ≠ sLa := by decide
@[simp] theorem dv_lFll_ne_sK : lFll ≠ sK := by decide
@[simp] theorem dv_lFll_ne_sL : lFll ≠ sL := by decide
@[simp] theorem dv_lFll_ne_lDir : lFll ≠ lDir := by decide
@[simp] theorem dv_lFll_ne_lFln : lFll ≠ lFln := by decide
@[simp] theorem dv_lFll_ne_lFls : lFll ≠ lFls := by decide
@[simp] theorem dv_lFll_ne_lFle : lFll ≠ lFle := by decide
@[simp] theorem dv_lFll_ne_lKb : lFll ≠ lKb := by decide
@[simp] theorem dv_lFls_ne_dvW : lFls ≠ dvW := by decide
@[simp] theorem dv_lFls_ne_dvT : lFls ≠ dvT := by decide
@[simp] theorem dv_lFls_ne_dvB : lFls ≠ dvB := by decide
@[simp] theorem dv_lFls_ne_dvR : lFls ≠ dvR := by decide
@[simp] theorem dv_lFls_ne_dvQ : lFls ≠ dvQ := by decide
@[simp] theorem dv_lFls_ne_dvJ : lFls ≠ dvJ := by decide
@[simp] theorem dv_lFls_ne_dvPa : lFls ≠ dvPa := by decide
@[simp] theorem dv_lFls_ne_dvPq : lFls ≠ dvPq := by decide
@[simp] theorem dv_lFls_ne_dvD : lFls ≠ dvD := by decide
@[simp] theorem dv_lFls_ne_dvQw : lFls ≠ dvQw := by decide
@[simp] theorem dv_lFls_ne_dvM : lFls ≠ dvM := by decide
@[simp] theorem dv_lFls_ne_dvS : lFls ≠ dvS := by decide
@[simp] theorem dv_lFls_ne_dvC : lFls ≠ dvC := by decide
@[simp] theorem dv_lFls_ne_dvK : lFls ≠ dvK := by decide
@[simp] theorem dv_lFls_ne_dvP : lFls ≠ dvP := by decide
@[simp] theorem dv_lFls_ne_dvP2 : lFls ≠ dvP2 := by decide
@[simp] theorem dv_lFls_ne_rX : lFls ≠ rX := by decide
@[simp] theorem dv_lFls_ne_rY : lFls ≠ rY := by decide
@[simp] theorem dv_lFls_ne_rLa : lFls ≠ rLa := by decide
@[simp] theorem dv_lFls_ne_rLb : lFls ≠ rLb := by decide
@[simp] theorem dv_lFls_ne_rZ : lFls ≠ rZ := by decide
@[simp] theorem dv_lFls_ne_mQz : lFls ≠ mQz := by decide
@[simp] theorem dv_lFls_ne_mZi : lFls ≠ mZi := by decide
@[simp] theorem dv_lFls_ne_mN : lFls ≠ mN := by decide
@[simp] theorem dv_lFls_ne_lSrc : lFls ≠ lSrc := by decide
@[simp] theorem dv_lFls_ne_lDst : lFls ≠ lDst := by decide
@[simp] theorem dv_lFls_ne_lCi : lFls ≠ lCi := by decide
@[simp] theorem dv_lFls_ne_lCz : lFls ≠ lCz := by decide
@[simp] theorem dv_lFls_ne_lCn : lFls ≠ lCn := by decide
@[simp] theorem dv_lFls_ne_sU : lFls ≠ sU := by decide
@[simp] theorem dv_lFls_ne_sV : lFls ≠ sV := by decide
@[simp] theorem dv_lFls_ne_sD1 : lFls ≠ sD1 := by decide
@[simp] theorem dv_lFls_ne_sD : lFls ≠ sD := by decide
@[simp] theorem dv_lFls_ne_sB : lFls ≠ sB := by decide
@[simp] theorem dv_lFls_ne_sQo : lFls ≠ sQo := by decide
@[simp] theorem dv_lFls_ne_sLa : lFls ≠ sLa := by decide
@[simp] theorem dv_lFls_ne_sK : lFls ≠ sK := by decide
@[simp] theorem dv_lFls_ne_sL : lFls ≠ sL := by decide
@[simp] theorem dv_lFls_ne_lDir : lFls ≠ lDir := by decide
@[simp] theorem dv_lFls_ne_lFln : lFls ≠ lFln := by decide
@[simp] theorem dv_lFls_ne_lFll : lFls ≠ lFll := by decide
@[simp] theorem dv_lFls_ne_lFle : lFls ≠ lFle := by decide
@[simp] theorem dv_lFls_ne_lKb : lFls ≠ lKb := by decide
@[simp] theorem dv_lFle_ne_dvW : lFle ≠ dvW := by decide
@[simp] theorem dv_lFle_ne_dvT : lFle ≠ dvT := by decide
@[simp] theorem dv_lFle_ne_dvB : lFle ≠ dvB := by decide
@[simp] theorem dv_lFle_ne_dvR : lFle ≠ dvR := by decide
@[simp] theorem dv_lFle_ne_dvQ : lFle ≠ dvQ := by decide
@[simp] theorem dv_lFle_ne_dvJ : lFle ≠ dvJ := by decide
@[simp] theorem dv_lFle_ne_dvPa : lFle ≠ dvPa := by decide
@[simp] theorem dv_lFle_ne_dvPq : lFle ≠ dvPq := by decide
@[simp] theorem dv_lFle_ne_dvD : lFle ≠ dvD := by decide
@[simp] theorem dv_lFle_ne_dvQw : lFle ≠ dvQw := by decide
@[simp] theorem dv_lFle_ne_dvM : lFle ≠ dvM := by decide
@[simp] theorem dv_lFle_ne_dvS : lFle ≠ dvS := by decide
@[simp] theorem dv_lFle_ne_dvC : lFle ≠ dvC := by decide
@[simp] theorem dv_lFle_ne_dvK : lFle ≠ dvK := by decide
@[simp] theorem dv_lFle_ne_dvP : lFle ≠ dvP := by decide
@[simp] theorem dv_lFle_ne_dvP2 : lFle ≠ dvP2 := by decide
@[simp] theorem dv_lFle_ne_rX : lFle ≠ rX := by decide
@[simp] theorem dv_lFle_ne_rY : lFle ≠ rY := by decide
@[simp] theorem dv_lFle_ne_rLa : lFle ≠ rLa := by decide
@[simp] theorem dv_lFle_ne_rLb : lFle ≠ rLb := by decide
@[simp] theorem dv_lFle_ne_rZ : lFle ≠ rZ := by decide
@[simp] theorem dv_lFle_ne_mQz : lFle ≠ mQz := by decide
@[simp] theorem dv_lFle_ne_mZi : lFle ≠ mZi := by decide
@[simp] theorem dv_lFle_ne_mN : lFle ≠ mN := by decide
@[simp] theorem dv_lFle_ne_lSrc : lFle ≠ lSrc := by decide
@[simp] theorem dv_lFle_ne_lDst : lFle ≠ lDst := by decide
@[simp] theorem dv_lFle_ne_lCi : lFle ≠ lCi := by decide
@[simp] theorem dv_lFle_ne_lCz : lFle ≠ lCz := by decide
@[simp] theorem dv_lFle_ne_lCn : lFle ≠ lCn := by decide
@[simp] theorem dv_lFle_ne_sU : lFle ≠ sU := by decide
@[simp] theorem dv_lFle_ne_sV : lFle ≠ sV := by decide
@[simp] theorem dv_lFle_ne_sD1 : lFle ≠ sD1 := by decide
@[simp] theorem dv_lFle_ne_sD : lFle ≠ sD := by decide
@[simp] theorem dv_lFle_ne_sB : lFle ≠ sB := by decide
@[simp] theorem dv_lFle_ne_sQo : lFle ≠ sQo := by decide
@[simp] theorem dv_lFle_ne_sLa : lFle ≠ sLa := by decide
@[simp] theorem dv_lFle_ne_sK : lFle ≠ sK := by decide
@[simp] theorem dv_lFle_ne_sL : lFle ≠ sL := by decide
@[simp] theorem dv_lFle_ne_lDir : lFle ≠ lDir := by decide
@[simp] theorem dv_lFle_ne_lFln : lFle ≠ lFln := by decide
@[simp] theorem dv_lFle_ne_lFll : lFle ≠ lFll := by decide
@[simp] theorem dv_lFle_ne_lFls : lFle ≠ lFls := by decide
@[simp] theorem dv_lFle_ne_lKb : lFle ≠ lKb := by decide
@[simp] theorem dv_lKb_ne_dvW : lKb ≠ dvW := by decide
@[simp] theorem dv_lKb_ne_dvT : lKb ≠ dvT := by decide
@[simp] theorem dv_lKb_ne_dvB : lKb ≠ dvB := by decide
@[simp] theorem dv_lKb_ne_dvR : lKb ≠ dvR := by decide
@[simp] theorem dv_lKb_ne_dvQ : lKb ≠ dvQ := by decide
@[simp] theorem dv_lKb_ne_dvJ : lKb ≠ dvJ := by decide
@[simp] theorem dv_lKb_ne_dvPa : lKb ≠ dvPa := by decide
@[simp] theorem dv_lKb_ne_dvPq : lKb ≠ dvPq := by decide
@[simp] theorem dv_lKb_ne_dvD : lKb ≠ dvD := by decide
@[simp] theorem dv_lKb_ne_dvQw : lKb ≠ dvQw := by decide
@[simp] theorem dv_lKb_ne_dvM : lKb ≠ dvM := by decide
@[simp] theorem dv_lKb_ne_dvS : lKb ≠ dvS := by decide
@[simp] theorem dv_lKb_ne_dvC : lKb ≠ dvC := by decide
@[simp] theorem dv_lKb_ne_dvK : lKb ≠ dvK := by decide
@[simp] theorem dv_lKb_ne_dvP : lKb ≠ dvP := by decide
@[simp] theorem dv_lKb_ne_dvP2 : lKb ≠ dvP2 := by decide
@[simp] theorem dv_lKb_ne_rX : lKb ≠ rX := by decide
@[simp] theorem dv_lKb_ne_rY : lKb ≠ rY := by decide
@[simp] theorem dv_lKb_ne_rLa : lKb ≠ rLa := by decide
@[simp] theorem dv_lKb_ne_rLb : lKb ≠ rLb := by decide
@[simp] theorem dv_lKb_ne_rZ : lKb ≠ rZ := by decide
@[simp] theorem dv_lKb_ne_mQz : lKb ≠ mQz := by decide
@[simp] theorem dv_lKb_ne_mZi : lKb ≠ mZi := by decide
@[simp] theorem dv_lKb_ne_mN : lKb ≠ mN := by decide
@[simp] theorem dv_lKb_ne_lSrc : lKb ≠ lSrc := by decide
@[simp] theorem dv_lKb_ne_lDst : lKb ≠ lDst := by decide
@[simp] theorem dv_lKb_ne_lCi : lKb ≠ lCi := by decide
@[simp] theorem dv_lKb_ne_lCz : lKb ≠ lCz := by decide
@[simp] theorem dv_lKb_ne_lCn : lKb ≠ lCn := by decide
@[simp] theorem dv_lKb_ne_sU : lKb ≠ sU := by decide
@[simp] theorem dv_lKb_ne_sV : lKb ≠ sV := by decide
@[simp] theorem dv_lKb_ne_sD1 : lKb ≠ sD1 := by decide
@[simp] theorem dv_lKb_ne_sD : lKb ≠ sD := by decide
@[simp] theorem dv_lKb_ne_sB : lKb ≠ sB := by decide
@[simp] theorem dv_lKb_ne_sQo : lKb ≠ sQo := by decide
@[simp] theorem dv_lKb_ne_sLa : lKb ≠ sLa := by decide
@[simp] theorem dv_lKb_ne_sK : lKb ≠ sK := by decide
@[simp] theorem dv_lKb_ne_sL : lKb ≠ sL := by decide
@[simp] theorem dv_lKb_ne_lDir : lKb ≠ lDir := by decide
@[simp] theorem dv_lKb_ne_lFln : lKb ≠ lFln := by decide
@[simp] theorem dv_lKb_ne_lFll : lKb ≠ lFll := by decide
@[simp] theorem dv_lKb_ne_lFls : lKb ≠ lFls := by decide
@[simp] theorem dv_lKb_ne_lFle : lKb ≠ lFle := by decide

/-- A block for a word `w` (`0` or one limb). -/
def wordBlk (C : Ctx) (v : MlS) : ProgHOL 64 :=
  allocP C rZ (.const 16) (.seq (.store (vv rZ) (.cmp .notEqual (vv v) (.const 0)))
    (.seq (.store (.op .add [vv rZ, .const 8]) (vv v)) (.return (vv rZ))))

def dmSmall (C : Ctx) (isMod : Bool) : ProgHOL 64 := if isMod then .return (vv rX) else zeroBlk C


/-- `R := 2 R + c` in place over `w` digits: `u := *p; *p := (u << 1) + c; c := u >> 63`. -/
def shLoop : ProgHOL 64 :=
  .while (.cmp .lower (vv dvK) (vv dvW))
    (.seq (.assign .local sU (.load .one (vv dvP)))
    (.seq (.store (vv dvP) (.op .add [.shift .lsl (vv sU) (.const 1), vv dvC]))
    (.seq (.assign .local dvC (.shift .lsr (vv sU) (.const 63)))
    (.seq (.assign .local dvP (.op .add [vv dvP, .const 8]))
    (.assign .local dvK (.op .add [vv dvK, .const 1]))))))

/-- `T := R - b` over `w` digits with the borrow chain of `Sub.lean`. -/
def sbLoop : ProgHOL 64 :=
  .while (.cmp .lower (vv dvK) (vv dvW))
    (.seq (.assign .local sU (.load .one (vv dvP)))
    (.seq (.assign .local sV (.load .one (vv dvP2)))
    (.seq sdigitP
    (.seq (.assign .local dvP (.op .add [vv dvP, .const 8]))
    (.seq (.assign .local dvP2 (.op .add [vv dvP2, .const 8]))
    (.seq (.assign .local sQo (.op .add [vv sQo, .const 8]))
    (.assign .local dvK (.op .add [vv dvK, .const 1]))))))))

/-- `R := T`. -/
def cpBlk : ProgHOL 64 :=
  .seq (.assign .local lSrc (.op .add [vv dvT, .const 8])) (.seq (.assign .local lDst (.op .add [vv dvR, .const 8]))
  (.seq (.assign .local lCi (.const 0)) copyLoop))

/-- One bit of the dividend: bit `63 - m` of the current limb `d`. -/
def ldBitBody : ProgHOL 64 :=
  .seq (.assign .local dvS (.op .sub [.const 63, vv dvM]))
  (.seq (.assign .local dvC (.op .and [.shift .lsr (vv dvD) (vv dvS), .const 1]))
  (.seq (.assign .local dvP (.op .add [vv dvR, .const 8])) (.seq (.assign .local dvK (.const 0))
  (.seq shLoop
  (.seq (.assign .local sB (.const 0)) (.seq (.assign .local sQo (.op .add [vv dvT, .const 8]))
  (.seq (.assign .local dvP2 (vv dvB)) (.seq (.assign .local dvP (.op .add [vv dvR, .const 8]))
  (.seq (.assign .local dvK (.const 0))
  (.seq sbLoop
  (.seq (.ite (.cmp .equal (vv sB) (.const 0)) cpBlk .skip)
  (.seq (.assign .local dvQw (.op .add [.op .add [vv dvQw, vv dvQw], .op .sub [.const 1, vv sB]]))
  (.assign .local dvM (.op .add [vv dvM, .const 1]))))))))))))))

def ldBitLoop : ProgHOL 64 := .while (.cmp .lower (vv dvM) (.const 64)) ldBitBody

/-- One limb of the dividend, from the top; its quotient digit is stored at the end. -/
def limbBody : ProgHOL 64 :=
  .seq (.assign .local dvD (.load .one (vv dvPa)))
  (.seq (.assign .local dvQw (.const 0)) (.seq (.assign .local dvM (.const 0))
  (.seq ldBitLoop
  (.seq (.store (vv dvPq) (vv dvQw))
  (.seq (.assign .local dvPa (.op .sub [vv dvPa, .const 8]))
  (.seq (.assign .local dvPq (.op .sub [vv dvPq, .const 8]))
  (.assign .local dvJ (.op .add [vv dvJ, .const 1]))))))))

def limbLoop : ProgHOL 64 := .while (.cmp .lower (vv dvJ) (vv rLa)) limbBody

/-- Trim the `n` digits of block `o`, write the header, answer the block. -/
def trimRet (o n : MlS) : ProgHOL 64 :=
  .seq (.assign .local sLa (vv n)) (.seq (.assign .local sL (.const 0))
  (.seq (.assign .local sQo (.op .add [vv o, .const 8])) (.seq (.assign .local sK (.const 0)) (.seq subLoop3 (.seq (.store (vv o) (vv sL))
  (.return (vv o)))))))

def dmFin (isMod : Bool) : ProgHOL 64 := if isMod then trimRet dvR dvW else trimRet dvQ rLa

def dmMain (C : Ctx) (isMod : Bool) : ProgHOL 64 :=
  .seq (.assign .local dvW (.op .add [vv rLb, .const 1]))
  (allocP C dvT (.panop .mul [.op .add [vv dvW, .const 1], .const 8])
  (allocP C dvB (.panop .mul [vv dvW, .const 8])
  (allocP C dvR (.panop .mul [.op .add [vv dvW, .const 1], .const 8])
  (allocP C dvQ (.panop .mul [.op .add [vv rLa, .const 1], .const 8])
  (.seq (.assign .local mN (vv dvW)) (.seq (.assign .local mQz (.op .add [vv dvR, .const 8]))
  (.seq (.assign .local mZi (.const 0)) (.seq mulZero
  (.seq (.assign .local lCn (vv rLb)) (.seq (.assign .local lSrc (.op .add [vv rY, .const 8]))
  (.seq (.assign .local lDst (vv dvB)) (.seq (.assign .local lCi (.const 0)) (.seq copyLoop
  (.seq (.store (vv lDst) (.const 0)) (.seq (.assign .local lCn (vv dvW))
  (.seq (.assign .local dvPq (.op .add [vv dvQ, .panop .mul [vv rLa, .const 8]]))
  (.seq (.assign .local dvPa (.op .add [vv rX, .panop .mul [vv rLa, .const 8]]))
  (.seq (.assign .local dvJ (.const 0))
  (.seq limbLoop (dmFin isMod))))))))))))))))))))

def dmCore (C : Ctx) (isMod : Bool) : ProgHOL 64 :=
  .seq (.assign .local rLa (.load .one (vv rX)))
  (.seq (.assign .local rLb (.load .one (vv rY)))
  (.ite (.cmp .equal (vv rLb) (.const 0)) (dmSmall C isMod) (dmMain C isMod)))

def dmLocals : List MlS := [rLa, rLb, rZ, dvW, dvT, dvB, dvR, dvQ, mN, mQz, mZi, lCn, lSrc, lDst, lCi, lCz, dvJ, dvPa, dvPq,
  dvD, dvQw, dvM, dvS, dvC, dvK, dvP, dvP2, sU, sV, sD1, sD, sB, sQo, sLa, sK, sL]
def dmParams : List MlS := [rX, rY]
def dmBody (C : Ctx) (isMod : Bool) : ProgHOL 64 := prologue dmLocals (dmCore C isMod)

def dmRes (isMod : Bool) (a b : Nat) : Nat := if isMod then a % b else a / b

section
variable {σ : Type}

theorem limbs_word (w : Nat) (hw : w < B) : limbs w = if w = 0 then [] else [BitVec.ofNat 64 w] := by
  by_cases h : w = 0
  · subst h; simp [limbs_zero]
  · rw [ite_eq_right h, limbs_pos h, Nat.div_eq_of_lt hw, limbs_zero, Nat.mod_eq_of_lt hw]

theorem wordBlk_spec {C : Ctx} (hok : CtxOK C) {s : AState} {Γ : Env} {D : List MlS} {v : MlS} (w : Nat)
    (hw : w < B) (hv : Γ.get v = some (BitVec.ofNat 64 w)) (hvz : v ≠ rZ) (hz : rZ ∈ D) :
    SpecR (σ := σ) (Inv C s Γ [] D) (wordBlk C v) s (pure w : AM Nat) (PostH C s) := by
  unfold wordBlk
  refine specR_allocI rZ (.const 16) 2 (by norm_num) hz (fun v => by simp [sev]) (fun H' ws hpre hwl hcap => ?_)
  have hj : H'.length < (ctxH C (H' ++ ws)).H.length := by show _ < (H' ++ ws).length; simp; omega
  have hB : B = 2 ^ 64 := rfl
  let hdr : BitVec 64 := BitVec.ofNat 64 (limbs w).length
  refine specR_heapStoreI (ctxOK_H hok _) (vv rZ) _ _ hj hdr (by simp; rfl) ?_ ?_
  · simp [sev, hv, hvz, hdr, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, limbs_word w hw]
    by_cases h0 : w = 0
    · simp [h0]
    · have : BitVec.ofNat 64 w ≠ 0 := by
        intro e; have := congrArg BitVec.toNat e; simp at this; omega
      simp [h0]; exact this
  have hj2 : H'.length + 1 < (ctxH C ((H' ++ ws).set H'.length hdr)).H.length := by
    show _ < ((H' ++ ws).set _ _).length; simp; omega
  refine specR_heapStoreI (ctxOK_H hok _) _ (vv v) _ hj2 (BitVec.ofNat 64 w)
    (by simp [sev, hvz]; exact cellA_add8 C _) (by simp [sev, hv, hvz]) ?_
  refine specR_returnI _ (cellA C H'.length) (by simp) (fun t ht => ?_)
  have hp1 := prefix_set_ge (hpre.trans (List.prefix_append _ ws)) _ hpre.length_le hdr
  have hp2 := prefix_set_ge hp1 (H'.length + 1) (by have := hpre.length_le; omega) (BitVec.ofNat 64 w)
  refine ⟨_, H'.length, hp2, rfl, ?_, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩
  have e1 : (((H' ++ ws).set H'.length hdr).set (H'.length + 1) (BitVec.ofNat 64 w))[H'.length]? = some hdr := by
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp; omega)]
  have e2 : (((H' ++ ws).set H'.length hdr).set (H'.length + 1) (BitVec.ofNat 64 w))[H'.length + 1]? =
      some (BitVec.ofNat 64 w) := by
    rw [List.getElem?_set_self (by simp; omega)]
  refine ⟨e1, fun i hi => ?_⟩
  have hl : (limbs w).length = if w = 0 then 0 else 1 := by rw [limbs_word w hw]; split <;> rfl
  by_cases h0 : w = 0
  · rw [hl, ite_eq_left h0] at hi; omega
  have hi0 : i = 0 := by rw [hl, ite_eq_right h0] at hi; omega
  subst hi0
  rw [limbs_getElem w 0 hi]
  simpa [Nat.mod_eq_of_lt hw] using e2


theorem dm_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ dmLocals → (ctxEnv C ++ dmParams.zip vals).get x = none :=
  Knot.params_none C dmLocals dmParams vals (by decide) (by decide)

theorem dmSmall_spec {C : Ctx} (hok : CtxOK C) {s : AState} {Γ : Env} {D : List MlS} (isMod : Bool)
    (a b oa : Nat) (hba : BlkAt C.H oa (limbs a)) (hab : a < b ∨ b = 0)
    (hX : Γ.get rX = some (cellA C oa)) (hz : rZ ∈ D) :
    SpecR (σ := σ) (Inv C s Γ [] D) (dmSmall C isMod) s (pure (dmRes isMod a b) : AM Nat) (PostH C s) := by
  cases isMod
  · have : dmRes false a b = 0 := by
      rcases hab with h | h
      · exact Nat.div_eq_of_lt h
      · simp [dmRes, h]
    rw [this]; exact zeroBlk_spec hok hz
  · have : dmRes true a b = a := by
      rcases hab with h | h
      · exact Nat.mod_eq_of_lt h
      · simp [dmRes, h]
    rw [this]
    refine specR_returnI _ (cellA C oa) (by simpa [sev] using hX) (fun t ht => ?_)
    exact ⟨C.H, oa, List.prefix_refl _, rfl, hba, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩

/-! ## Raw digit runs and the heap images the loops write -/

/-- `n` raw digits of `v` at `o`. -/
def RawAt (H : List (BitVec 64)) (o n v : Nat) : Prop :=
  ∀ k, k < n → H[o + k]? = some (BitVec.ofNat 64 (dg v k))

/-- The first `n` digits of `v`. -/
def dvDl (v n : Nat) : List (BitVec 64) := (List.range n).map fun k => BitVec.ofNat 64 (dg v k)

theorem dvDl_get (v n k : Nat) (hk : k < n) : (dvDl v n)[k]? = some (BitVec.ofNat 64 (dg v k)) := by
  simp [dvDl, hk]

theorem fill_out (H W : List (BitVec 64)) (o i k : Nat) (hk : k < o ∨ o + i ≤ k) :
    (fillI H W o i)[k]? = H[k]? := by
  rw [fillI_get?, ite_eq_right (by omega)]

theorem fill_in (H W : List (BitVec 64)) (o n k : Nat) (hk : k < n) (hl : o + n ≤ H.length) :
    (fillI H W o n)[o + k]? = some (W.getD k 0) := by
  rw [fillI_get?, ite_eq_left (by omega)]; simp

theorem raw_fill (H : List (BitVec 64)) (v o n : Nat) (hl : o + n ≤ H.length) :
    RawAt (fillI H (dvDl v n) o n) o n v := by
  intro k hk
  rw [fill_in H _ o n k hk hl]
  simp [dvDl, List.getD_eq_getElem?_getD, hk]

theorem raw_fill_out {H : List (BitVec 64)} {o' n' v : Nat} (h : RawAt H o' n' v) (W : List (BitVec 64)) (o i : Nat)
    (hd : o' + n' ≤ o ∨ o + i ≤ o') : RawAt (fillI H W o i) o' n' v := fun k hk => by
  rw [fill_out _ _ _ _ _ (by omega)]; exact h k hk

theorem raw_set_out {H : List (BitVec 64)} {o' n' v : Nat} (h : RawAt H o' n' v) (j : Nat) (x : BitVec 64)
    (hd : j < o' ∨ o' + n' ≤ j) : RawAt (H.set j x) o' n' v := fun k hk => by
  rw [List.getElem?_set_ne (by omega)]; exact h k hk

theorem dv_cellA_sub8 (C : Ctx) (k : Nat) : cellA C (k + 1) - 8 = cellA C k := by
  rw [← cellA_add8 C k, BitVec.add_sub_cancel]

theorem step_skipD {P Q : PState σ → Prop} (h : ∀ t, P t → Q t) : Step P .skip Q := by
  intro t ht
  right
  have e : evaluateHOLFiniteState t .skip = (none, t) := by rw [evaluateHOLFiniteState_eq_evaluate_def]
  rw [e]; exact ⟨rfl, h t ht⟩

theorem step_ifD {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {Q : PState σ → Prop}
    {c1 c2 : ProgHOL 64} (e : ExpHOL 64) (w : BitVec 64) (he : sev Γ e = some w)
    (h1 : w ≠ 0 → Step (Inv C s Γ M D) c1 Q) (h2 : w = 0 → Step (Inv C s Γ M D) c2 Q) :
    Step (Inv C s Γ M D) (.ite e c1 c2) Q := by
  intro t ht
  rw [ite_word t e c1 c2 w (inv_ev ht he)]
  by_cases hw : w ≠ 0
  · rw [ite_eq_left hw]; exact h1 hw t ht
  · rw [ite_eq_right hw]; exact h2 (by simpa using hw) t ht

/-- A counted loop whose invariant fixes the image and the locals only up to a predicate. -/
theorem step_forH {D : List MlS} {M : Mem} {s : AState} (c : ExpHOL 64) (body : ProgHOL 64) (n : Nat)
    (I : Nat → Ctx → Env → Prop)
    (hc : ∀ i K G, i ≤ n → I i K G → ∃ w, sev G c = some w ∧ (w ≠ 0 ↔ i < n))
    (hb : ∀ i K G, i < n → I i K G →
      Step (Inv (σ := σ) K s G M D) body (fun t => ∃ K' G', I (i + 1) K' G' ∧ Inv K' s G' M D t)) :
    Step (fun t => ∃ K G, I 0 K G ∧ Inv (σ := σ) K s G M D t) (.while c body)
      (fun t => ∃ K G, I n K G ∧ Inv K s G M D t) := by
  intro t ht
  refine while_stop (σ := σ) c body (fun u => ∃ i, i ≤ n ∧ ∃ K G, I i K G ∧ Inv K s G M D u)
    (fun u => ∃ K G, I n K G ∧ Inv K s G M D u) ?_ t ?_
  · intro u hu
    obtain ⟨i, hi, K, G, hI, hu⟩ := hu
    obtain ⟨w, hw, hiff⟩ := hc i K G hi hI
    refine ⟨w, ?_, fun h0 => ?_, fun hn _ => ?_⟩
    · simp only [evalHOLFinite]; exact inv_ev hu hw
    · have : i = n := by
        rcases Nat.lt_or_ge i n with hlt | hge
        · exact absurd h0 (hiff.mpr hlt)
        · omega
      subst this; exact ⟨K, G, hI, hu⟩
    · have hlt := hiff.mp hn
      rcases hb i K G hlt hI _ (inv_decClock hu) with hs | ⟨hn', hq⟩
      · exact Or.inl hs
      · obtain ⟨K', G', hI', hq⟩ := hq
        exact Or.inr ⟨hn', i + 1, by omega, K', G', hI', hq⟩
  · obtain ⟨K, G, hI, ht⟩ := ht; exact ⟨0, Nat.zero_le _, K, G, hI, ht⟩

theorem env_drop {Γ : Env} (J : Env) (hJ : ∀ p ∈ J, Γ.get p.1 = none) :
    ∀ z u, Γ.get z = some u → (J ++ Γ).get z = some u := by
  intro z u hz
  induction J with
  | nil => exact hz
  | cons p J ih =>
    obtain ⟨y, v⟩ := p
    have hy := hJ (y, v) (List.mem_cons_self ..)
    have hne : z ≠ y := by intro e; subst e; simp at hy; rw [hy] at hz; simp at hz
    simp only [List.cons_append, Env.get_cons, hne, ite_false]
    exact ih (fun p hp => hJ p (List.mem_cons_of_mem _ hp))

theorem word_cmp_lt (i n : Nat) (hi : i ≤ n) (hn : n < 2 ^ 63) :
    ((if Flapjack.Compiler.Encoders.Asm.wordCmpHOL .lower (BitVec.ofNat 64 i) (BitVec.ofNat 64 n) then (1 : BitVec 64)
      else 0) ≠ 0 ↔ i < n) := by
  have e := word_lt_iff i n (by unfold B; omega) (by unfold B; omega)
  by_cases h' : i < n
  · simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, e.mpr h', h']
  · have : ¬ BitVec.ofNat 64 i < BitVec.ofNat 64 n := fun x => h' (e.mp x)
    simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, this, h']

/-! ## The shift loop -/

def shG (Γ0 : Env) (C : Ctx) (oP r c0 i : Nat) : Env :=
  (dvK, BitVec.ofNat 64 i) :: (dvP, cellA C (oP + i)) :: (dvC, BitVec.ofNat 64 (shc r c0 i)) :: Γ0

theorem sh_loop {C : Ctx} (hok : CtxOK C) {s : AState} {Γ0 : Env} {D : List MlS} (H : List (BitVec 64))
    (oP w r c0 : Nat) (hc0 : c0 ≤ 1) (hraw : RawAt H oP w r) (hlen : oP + w ≤ H.length) (hw : w < 2 ^ 61)
    (hD : sU ∈ D ∧ dvC ∈ D ∧ dvP ∈ D ∧ dvK ∈ D)
    (hW : Γ0.get dvW = some (BitVec.ofNat 64 w)) (hn : Γ0.get sU = none) :
    Step (Inv (σ := σ) (ctxH C H) s (shG Γ0 C oP r c0 0) [] D) shLoop
      (Inv (ctxH C (fillI H (dvDl (2 * r + c0) w) oP w)) s (shG Γ0 C oP r c0 w) [] D) := by
  obtain ⟨du, dc, dp, dk⟩ := hD
  have hl := fillI_length H (dvDl (2 * r + c0) w) oP
  refine step_forI (σ := σ) (D := D) (M := []) _ _ w (fun i => ctxH C (fillI H (dvDl (2 * r + c0) w) oP i))
    (shG Γ0 C oP r c0)
    (fun i hi => ⟨if Flapjack.Compiler.Encoders.Asm.wordCmpHOL .lower (BitVec.ofNat 64 i) (BitVec.ofNat 64 w)
      then 1 else 0, by simp [sev, shG, hW], word_cmp_lt i w hi (by omega)⟩) (fun i hi => ?_)
  have hri : (fillI H (dvDl (2 * r + c0) w) oP i)[oP + i]? = some (BitVec.ofNat 64 (dg r i)) := by
    rw [fill_out _ _ _ _ _ (Or.inr (Nat.le_refl _))]; exact hraw i hi
  refine step_seq (step_heapLoadI' (C := ctxH C _) sU (vv dvP) (oP + i) _ hri du (by simp [shG]; rfl)) ?_
  have hd : dg r i < B := Nat.mod_lt _ Bpos
  have hcl := shc_le r c0 i hc0
  obtain ⟨w1, w2⟩ := shl1_words (dg r i) (shc r c0 i) hd hcl
  have hj : oP + i < (ctxH C (fillI H (dvDl (2 * r + c0) w) oP i)).H.length := by
    show _ < (fillI _ _ _ _).length; rw [hl]; omega
  refine step_seq (step_heapStoreI (ctxOK_H hok _) (vv dvP) _ (oP + i) hj (BitVec.ofNat 64 (dg (2 * r + c0) i))
    (by simp [shG]; rfl) (by simp [sev, shG]; rw [shl1_digit]; exact w1)) ?_
  change Step (Inv (ctxH C ((fillI H (dvDl (2 * r + c0) w) oP i).set (oP + i)
    (BitVec.ofNat 64 (dg (2 * r + c0) i)))) s _ [] D) _ _
  rw [fillI_succ_eq _ _ _ _ _ (dvDl_get _ _ _ hi)]
  refine step_seq (step_assignI dvC _ (BitVec.ofNat 64 (shc r c0 (i + 1))) dc
    (by simp [sev, shG]; rw [shc_succ r c0 i hc0]; exact w2)) ?_
  refine step_seq (step_assignI dvP _ (cellA C (oP + i + 1)) dp (by simp [sev, shG]; exact cellA_add8 C _)) ?_
  refine step_mono (step_assignI dvK _ (BitVec.ofNat 64 (i + 1)) dk (by simp [sev, shG]; exact word_add1_eq i))
    (fun _ h => h) (fun t ht => inv_envMono ht (fun z v hz => ?_))
  simp only [shG, Env.get_cons] at hz ⊢
  by_cases e1 : z = dvK
  · subst e1; simp_all
  by_cases e2 : z = dvP
  · subst e2; simp_all [Nat.add_assoc]
  by_cases e3 : z = dvC
  · subst e3; simp_all
  simp only [e1, e2, e3, ite_false] at hz
  have f1 : z ≠ sU := by intro e; subst e; rw [hn] at hz; simp at hz
  simp [e1, e2, e3, f1, hz]

/-! ## The subtraction loop -/

def sbG (Γ0 : Env) (C : Ctx) (oP oB oT x y i : Nat) : Env :=
  (dvK, BitVec.ofNat 64 i) :: (dvP, cellA C (oP + i)) :: (dvP2, cellA C (oB + i)) :: (sQo, cellA C (oT + 1 + i)) ::
    (sB, BitVec.ofNat 64 (bor x y i)) :: Γ0

theorem sb_loop {C : Ctx} (hok : CtxOK C) {s : AState} {Γ0 : Env} {D : List MlS} (H : List (BitVec 64))
    (oP oB oT w x y : Nat) (hxy : y ≤ x)
    (hx : ∀ k, k < w → H[oP + k]? = some (BitVec.ofNat 64 (x / B ^ k % B)))
    (hy : ∀ k, k < w → H[oB + k]? = some (BitVec.ofNat 64 (y / B ^ k % B)))
    (hdP : oP + w ≤ oT + 1 ∨ oT + 1 + w ≤ oP) (hdB : oB + w ≤ oT + 1 ∨ oT + 1 + w ≤ oB)
    (hlen : oT + 1 + w ≤ H.length) (hw : w < 2 ^ 61)
    (hD : sU ∈ D ∧ sV ∈ D ∧ sD1 ∈ D ∧ sD ∈ D ∧ sB ∈ D ∧ dvP ∈ D ∧ dvP2 ∈ D ∧ sQo ∈ D ∧ dvK ∈ D)
    (hW : Γ0.get dvW = some (BitVec.ofNat 64 w))
    (hn : Γ0.get sU = none ∧ Γ0.get sV = none ∧ Γ0.get sD1 = none ∧ Γ0.get sD = none) :
    Step (Inv (σ := σ) (ctxH C H) s (sbG Γ0 C oP oB oT x y 0) [] D) sbLoop
      (Inv (ctxH C (fillI H (subW x y w) (oT + 1) w)) s (sbG Γ0 C oP oB oT x y w) [] D) := by
  obtain ⟨du, dv, d1, d2, dc, dp, dp2, dqo, dk⟩ := hD
  obtain ⟨n1, n2, n3, n4⟩ := hn
  refine step_forI (σ := σ) (D := D) (M := []) _ _ w (fun i => ctxH C (fillI H (subW x y w) (oT + 1) i))
    (sbG Γ0 C oP oB oT x y)
    (fun i hi => ⟨if Flapjack.Compiler.Encoders.Asm.wordCmpHOL .lower (BitVec.ofNat 64 i) (BitVec.ofNat 64 w)
      then 1 else 0, by simp [sev, sbG, hW], word_cmp_lt i w hi (by omega)⟩) (fun i hi => ?_)
  have hxi : (fillI H (subW x y w) (oT + 1) i)[oP + i]? = some (BitVec.ofNat 64 (x / B ^ i % B)) := by
    rw [fill_out _ _ _ _ _ (by omega)]; exact hx i hi
  have hyi : (fillI H (subW x y w) (oT + 1) i)[oB + i]? = some (BitVec.ofNat 64 (y / B ^ i % B)) := by
    rw [fill_out _ _ _ _ _ (by omega)]; exact hy i hi
  refine step_seq (step_heapLoadI' (C := ctxH C _) sU (vv dvP) (oP + i) _ hxi du (by simp [sbG]; rfl)) ?_
  refine step_seq (step_heapLoadI' (C := ctxH C _) sV (vv dvP2) (oB + i) _ hyi dv (by simp [sbG]; rfl)) ?_
  refine step_seq (step_sdigit hok H (subW x y w) oT i x y hxy (subW_get x y _ i hi) (by omega)
    (by simp) (by simp) (by simp [sbG]) (by simp [sbG]) ⟨d1, d2, dc⟩) ?_
  refine step_seq (step_assignI dvP _ (cellA C (oP + i + 1)) dp (by simp [sev, sbG]; exact cellA_add8 C _)) ?_
  refine step_seq (step_assignI dvP2 _ (cellA C (oB + i + 1)) dp2 (by simp [sev, sbG]; exact cellA_add8 C _)) ?_
  refine step_seq (step_assignI sQo _ (cellA C (oT + 1 + i + 1)) dqo (by simp [sev, sbG]; exact cellA_add8 C _)) ?_
  refine step_mono (step_assignI dvK _ (BitVec.ofNat 64 (i + 1)) dk (by simp [sev, sbG]; exact word_add1_eq i))
    (fun _ h => h) (fun t ht => inv_envMono ht (fun z v hz => ?_))
  simp only [sbG, Env.get_cons] at hz ⊢
  by_cases e1 : z = dvK
  · subst e1; simp_all
  by_cases e2 : z = dvP
  · subst e2; simp_all [Nat.add_assoc]
  by_cases e3 : z = dvP2
  · subst e3; simp_all [Nat.add_assoc]
  by_cases e4 : z = sQo
  · subst e4; simp_all [Nat.add_assoc]
  by_cases e5 : z = sB
  · subst e5; simp_all
  simp only [e1, e2, e3, e4, e5, ite_false] at hz
  have f1 : z ≠ sU := by intro e; subst e; rw [n1] at hz; simp at hz
  have f2 : z ≠ sV := by intro e; subst e; rw [n2] at hz; simp at hz
  have f3 : z ≠ sD1 := by intro e; subst e; rw [n3] at hz; simp at hz
  have f4 : z ≠ sD := by intro e; subst e; rw [n4] at hz; simp at hz
  simp [e1, e2, e3, e4, e5, f1, f2, f3, f4, hz]

/-! ## The copy loop, as a step -/

def cpG (Γ : Env) (C : Ctx) (os od i : Nat) : Env :=
  (lCi, BitVec.ofNat 64 i) :: (lDst, cellA C (od + i)) :: (lSrc, cellA C (os + i)) :: Γ

theorem cp_loop {C : Ctx} (hok : CtxOK C) {s : AState} {Γ : Env} {D : List MlS}
    (H ws : List (BitVec 64)) (os od : Nat) (hD : lSrc ∈ D ∧ lDst ∈ D ∧ lCi ∈ D ∧ lCz ∈ D)
    (hsrc : ∀ j (hj : j < ws.length), H[os + j]? = some ws[j]) (hdis : os + ws.length ≤ od ∨ od + ws.length ≤ os)
    (hdst : od + ws.length ≤ H.length) (hn : ws.length < 2 ^ 61)
    (hCn : Γ.get lCn = some (BitVec.ofNat 64 ws.length)) (hzn : Γ.get lCz = none) :
    Step (Inv (σ := σ) (ctxH C H) s (cpG Γ C os od 0) [] D) copyLoop
      (Inv (ctxH C (fillI H ws od ws.length)) s (cpG Γ C os od ws.length) [] D) := by
  have hl := fillI_length H ws od
  refine step_forI (σ := σ) (D := D) (M := []) _ _ ws.length (fun i => ctxH C (fillI H ws od i)) (cpG Γ C os od)
    (fun i hi => ⟨if Flapjack.Compiler.Encoders.Asm.wordCmpHOL .lower (BitVec.ofNat 64 i) (BitVec.ofNat 64 ws.length)
      then 1 else 0, by simp [sev, cpG, hCn], word_cmp_lt i _ hi (by omega)⟩) (fun i hi => ?_)
  have hvi : (fillI H ws od i)[os + i]? = some ws[i] := by
    rw [fill_out _ _ _ _ _ (by omega)]; exact hsrc i hi
  have hdi : od + i < (ctxH C (fillI H ws od i)).H.length := by
    show od + i < (fillI H ws od i).length; rw [hl]; omega
  refine step_seq (step_heapLoadI' (C := ctxH C _) lCz (vv lSrc) (os + i) _ hvi hD.2.2.2 (by simp [cpG]; rfl)) ?_
  refine step_seq (step_heapStoreI (ctxOK_H hok _) (vv lDst) (vv lCz) (od + i) hdi ws[i]
    (by simp [cpG]; rfl) (by simp)) ?_
  refine step_seq (step_assignI lSrc _ (cellA C (os + i + 1)) hD.1 (by simp [sev, cpG]; exact cellA_add8 C _)) ?_
  refine step_seq (step_assignI lDst _ (cellA C (od + i + 1)) hD.2.1 (by simp [sev, cpG]; exact cellA_add8 C _)) ?_
  refine step_mono (step_assignI lCi _ (BitVec.ofNat 64 (i + 1)) hD.2.2.1 (by simp [sev, cpG]; exact word_add1_eq i))
    (fun _ h => h) (fun t ht => ?_)
  have e : (fillI H ws od i).set (od + i) ws[i] = fillI H ws od (i + 1) := by
    simp [fillI, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  refine inv_envMono (by rw [← e]; exact ht) (fun z v hz => ?_)
  simp only [cpG, Env.get_cons] at hz ⊢
  by_cases e1 : z = lCi
  · subst e1; simp_all
  by_cases e2 : z = lDst
  · subst e2; simp_all [Nat.add_assoc]
  by_cases e3 : z = lSrc
  · subst e3; simp_all [Nat.add_assoc]
  simp only [e1, e2, e3, ite_false] at hz
  have f1 : z ≠ lCz := by intro e; subst e; rw [hzn] at hz; simp at hz
  simp [e1, e2, e3, f1, hz]

/-! ## One bit of the long division -/

/-- The scratch layout: `T` (header slot, `w` digits), the padded divisor, `R` (header, `w` digits), `Q` (header,
`nq` digits), all above the caller's image. -/
structure DLay (C : Ctx) (oT oB oR oQ w nq b : Nat) (H : List (BitVec 64)) : Prop where
  pre : C.H <+: H
  lT : C.H.length ≤ oT
  lB : oT + 1 + w ≤ oB
  lR : oB + w ≤ oR
  lQ : oR + 1 + w ≤ oQ
  len : oQ + 1 + nq ≤ H.length
  rawB : RawAt H oB w b

theorem dlay_fill {C : Ctx} {oT oB oR oQ w nq b : Nat} {H : List (BitVec 64)} (h : DLay C oT oB oR oQ w nq b H)
    (W : List (BitVec 64)) (o n : Nat) (ho : oT ≤ o) (hd : o + n ≤ oB ∨ oB + w ≤ o) :
    DLay C oT oB oR oQ w nq b (fillI H W o n) :=
  ⟨CV.prefix_fillI H W o C.H (by have := h.lT; omega) h.pre n, h.lT, h.lB, h.lR, h.lQ,
    by rw [fillI_length]; exact h.len, raw_fill_out h.rawB W o n (by omega)⟩

theorem dlay_set {C : Ctx} {oT oB oR oQ w nq b : Nat} {H : List (BitVec 64)} (h : DLay C oT oB oR oQ w nq b H)
    (j : Nat) (x : BitVec 64) (ho : oT ≤ j) (hd : j < oB ∨ oB + w ≤ j) :
    DLay C oT oB oR oQ w nq b (H.set j x) :=
  ⟨prefix_set_ge h.pre j (by have := h.lT; omega) x, h.lT, h.lB, h.lR, h.lQ,
    by rw [List.length_set]; exact h.len, raw_set_out h.rawB j x (by omega)⟩

/-- The quotient digits from `nq - j` up are written. -/
def QD (H : List (BitVec 64)) (oQ nq j a b : Nat) : Prop :=
  ∀ k, nq - j ≤ k → k < nq → H[oQ + 1 + k]? = some (BitVec.ofNat 64 (dg (a / b) k))

theorem qd_fill {H : List (BitVec 64)} {oQ nq j a b : Nat} (h : QD H oQ nq j a b) (W : List (BitVec 64)) (o n : Nat)
    (hd : o + n ≤ oQ + 1) : QD (fillI H W o n) oQ nq j a b := fun k h1 h2 => by
  rw [fill_out _ _ _ _ _ (by omega)]; exact h k h1 h2

def dD : List MlS := ctxLocals ++ dmLocals

def Gm (Γo : Env) (m qw : Nat) : Env := (dvM, BitVec.ofNat 64 m) :: (dvQw, BitVec.ofNat 64 qw) :: Γo

/-- The locals a limb iteration keeps. -/
structure GoOK (C : Ctx) (Γo : Env) (dk oT oB oR w : Nat) : Prop where
  d : Γo.get dvD = some (BitVec.ofNat 64 dk)
  r : Γo.get dvR = some (cellA C oR)
  b : Γo.get dvB = some (cellA C oB)
  t : Γo.get dvT = some (cellA C oT)
  vw : Γo.get dvW = some (BitVec.ofNat 64 w)
  cn : Γo.get lCn = some (BitVec.ofNat 64 w)
  fresh : ∀ x ∈ [dvM, dvQw, dvS, dvC, dvK, dvP, dvP2, sQo, sB, sU, sV, sD1, sD, lSrc, lDst, lCi, lCz], Γo.get x = none

def dvEm (k m : Nat) : Nat := 64 * k + (64 - m)

theorem step_exH {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {c : ProgHOL 64}
    {Ph : List (BitVec 64) → Prop} {Q : PState σ → Prop} (h : ∀ H, Ph H → Step (Inv (ctxH C H) s Γ M D) c Q) :
    Step (fun t => ∃ H, Ph H ∧ Inv (ctxH C H) s Γ M D t) c Q := fun t ⟨H, hP, ht⟩ => h H hP t ht

theorem sub63 (m : Nat) (hm : m < 64) : (63 : BitVec 64) - BitVec.ofNat 64 m = BitVec.ofNat 64 (63 - m) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub]
  omega

theorem one_sub_bor (t b : Nat) :
    1#64 - BitVec.ofNat 64 (if t < b then 1 else 0) = BitVec.ofNat 64 (if b ≤ t then 1 else 0) := by
  by_cases h : t < b
  · simp [h, show ¬ b ≤ t by omega]
  · simp [h, show b ≤ t by omega]

theorem bit_step {C : Ctx} (hok : CtxOK C) {s : AState} (a b k m w oT oB oR oQ nq j : Nat) (Γo : Env)
    (H : List (BitVec 64)) (hm : m < 64) (hb : 0 < b) (hbw : b < B ^ (w - 1) * 1) (hw1 : 1 ≤ w) (hw : w < 2 ^ 58)
    (hG : GoOK C Γo (dg a k) oT oB oR w) (hL : DLay C oT oB oR oQ w nq b H)
    (hr : RawAt H (oR + 1) w (a / 2 ^ dvEm k m % b)) (hq : QD H oQ nq j a b) :
    Step (Inv (σ := σ) (ctxH C H) s (Gm Γo m (a / 2 ^ dvEm k m / b % 2 ^ m)) [] dD) ldBitBody
      (fun t => ∃ H', DLay C oT oB oR oQ w nq b H' ∧ RawAt H' (oR + 1) w (a / 2 ^ dvEm k (m + 1) % b) ∧
        QD H' oQ nq j a b ∧
        Inv (ctxH C H') s (Gm Γo (m + 1) (a / 2 ^ dvEm k (m + 1) / b % 2 ^ (m + 1))) [] dD t) := by
  have hem : dvEm k m = 64 * k + (63 - m) + 1 := by unfold dvEm; omega
  have hem' : dvEm k (m + 1) = 64 * k + (63 - m) := by unfold dvEm; omega
  rw [hem] at hr ⊢
  rw [hem']
  generalize he : 64 * k + (63 - m) = e at hr ⊢
  have fr := hG.fresh
  have nM : Γo.get dvM = none := fr dvM (by simp)
  have nQw : Γo.get dvQw = none := fr dvQw (by simp)
  have nS : Γo.get dvS = none := fr dvS (by simp)
  have nC : Γo.get dvC = none := fr dvC (by simp)
  have nK : Γo.get dvK = none := fr dvK (by simp)
  have nP : Γo.get dvP = none := fr dvP (by simp)
  have nP2 : Γo.get dvP2 = none := fr dvP2 (by simp)
  have nQo : Γo.get sQo = none := fr sQo (by simp)
  have nB : Γo.get sB = none := fr sB (by simp)
  have nU : Γo.get sU = none := fr sU (by simp)
  have nV : Γo.get sV = none := fr sV (by simp)
  have nD1 : Γo.get sD1 = none := fr sD1 (by simp)
  have nDd : Γo.get sD = none := fr sD (by simp)
  have nSrc : Γo.get lSrc = none := fr lSrc (by simp)
  have nDst : Γo.get lDst = none := fr lDst (by simp)
  have nCi : Γo.get lCi = none := fr lCi (by simp)
  have nCz : Γo.get lCz = none := fr lCz (by simp)
  -- the numbers of this step
  generalize hp : a / 2 ^ (e + 1) = p at hr ⊢
  have hBw : B ^ (w - 1) * 1 ≤ B ^ w := by
    obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
    rw [Nat.pow_succ]; simp only [Nat.add_sub_cancel]; exact Nat.mul_le_mul_left _ (by decide)
  have hbB : b < B ^ w := by omega
  have hrb : p % b < b := Nat.mod_lt _ hb
  have hc0 : a / 2 ^ e % 2 ≤ 1 := by have := Nat.mod_lt (a / 2 ^ e) (show 0 < 2 by decide); omega
  have hst := ld_step a b e hb
  rw [hp] at hst
  generalize hr0 : p % b = r at hr hst hrb
  generalize hc : a / 2 ^ e % 2 = c0 at hst hc0
  have htB : 2 * r + c0 < B ^ w := shl1_lt r b c0 w hrb hbw hw1 hc0
  generalize htt : 2 * r + c0 = t at hst htB
  have hdk : dg a k < B := Nat.mod_lt _ Bpos
  have hlay := hL
  obtain ⟨hpre, hlT, hlB, hlR, hlQ, hlen, hrawB⟩ := hL
  unfold ldBitBody
  -- dvS, dvC
  refine step_seq (step_assignI dvS _ (BitVec.ofNat 64 (63 - m)) (by decide)
    (by simp [sev, Gm]; exact sub63 m hm)) ?_
  refine step_seq (step_assignI dvC _ (BitVec.ofNat 64 (shc r c0 0)) (by decide) ?_) ?_
  · have h63 : (BitVec.ofNat 64 (63 - m)).toNat = 63 - m := by simp; omega
    simp [sev, vv, Gm, hG.d, h63, show 63 - m < 64 by omega, shc_zero]
    rw [bit_word' _ _ hdk (by omega), bit_limb a k (63 - m) (by omega), he, hc]
  refine step_seq (step_assignI dvP _ (cellA C (oR + 1 + 0)) (by decide)
    (by simp [sev, Gm, nS, nC, hG.r]; exact cellA_add8 C _)) ?_
  refine step_seq (step_assignI dvK (.const 0) (BitVec.ofNat 64 0) (by decide) rfl) ?_
  -- the shift
  have hRl : oR + 1 + w ≤ H.length := by omega
  refine step_seq (sh_loop (Γ0 := (dvS, BitVec.ofNat 64 (63 - m)) :: Gm Γo m (p / b % 2 ^ m)) hok H (oR + 1) w r c0
    hc0 hr hRl (by omega) (by decide) (by simp [Gm, hG.vw]) (by simp [Gm, nU])) ?_
  rw [htt]
  generalize hH1 : fillI H (dvDl t w) (oR + 1) w = H1
  have hH1l : H1.length = H.length := by rw [← hH1, fillI_length]
  have hraw1 : RawAt H1 (oR + 1) w t := by rw [← hH1]; exact raw_fill H t _ w hRl
  have hrawB1 : RawAt H1 oB w b := by rw [← hH1]; exact raw_fill_out hrawB _ _ _ (by omega)
  -- the subtraction
  refine step_seq (step_assignI sB (.const 0) (BitVec.ofNat 64 (bor (t + B ^ w) b 0)) (by decide)
    (by rw [bor_zero]; rfl)) ?_
  refine step_seq (step_assignI sQo _ (cellA C (oT + 1 + 0)) (by decide)
    (by simp [sev, shG, Gm, nS, hG.t]; exact cellA_add8 C _)) ?_
  refine step_seq (step_assignI dvP2 _ (cellA C (oB + 0)) (by decide) (by simp [sev, shG, Gm, nS, hG.b])) ?_
  refine step_seq (step_assignI dvP _ (cellA C (oR + 1 + 0)) (by decide)
    (by simp [sev, shG, Gm, nS, hG.r]; exact cellA_add8 C _)) ?_
  refine step_seq (step_assignI dvK (.const 0) (BitVec.ofNat 64 0) (by decide) rfl) ?_
  have hTl : oT + 1 + w ≤ H1.length := by omega
  refine step_seq (sb_loop (Γ0 := shG ((dvS, BitVec.ofNat 64 (63 - m)) :: Gm Γo m (p / b % 2 ^ m)) C (oR + 1) r c0 w)
    hok H1 (oR + 1) oB oT w (t + B ^ w) b (by omega)
    (fun k hk => by rw [hraw1 k hk, ← dg_add_top t w k hk]; rfl) (fun k hk => by rw [hrawB1 k hk]; rfl)
    (Or.inr (by omega)) (Or.inr (by omega)) hTl (by omega) (by decide) (by simp [shG, Gm, hG.vw])
    ⟨by simp [shG, Gm, nU], by simp [shG, Gm, nV], by simp [shG, Gm, nD1], by simp [shG, Gm, nDd]⟩) ?_
  generalize hH2 : fillI H1 (subW (t + B ^ w) b w) (oT + 1) w = H2
  have hH2l : H2.length = H.length := by rw [← hH2, fillI_length, hH1l]
  let Γs : Env := sbG (shG ((dvS, BitVec.ofNat 64 (63 - m)) :: Gm Γo m (p / b % 2 ^ m)) C (oR + 1) r c0 w) C (oR + 1)
    oB oT (t + B ^ w) b w
  have hsB : Γs.get sB = some (BitVec.ofNat 64 (if t < b then 1 else 0)) := by
    simp [Γs, sbG, bor_top t b w htB hbB]
  have hlay2 : DLay C oT oB oR oQ w nq b H2 := by
    rw [← hH2, ← hH1]
    exact dlay_fill (dlay_fill hlay _ _ _ (by omega) (Or.inr (by omega))) _ _ _ (by omega) (Or.inl (by omega))
  have hq2 : QD H2 oQ nq j a b := by
    rw [← hH2, ← hH1]; exact qd_fill (qd_fill hq _ _ _ (by omega)) _ _ _ (by omega)
  -- the conditional copy
  let r' := if b ≤ t then t - b else t
  refine step_seq (Q := fun st => ∃ H3, (DLay C oT oB oR oQ w nq b H3 ∧ RawAt H3 (oR + 1) w r' ∧ QD H3 oQ nq j a b) ∧
      Inv (ctxH C H3) s Γs [] dD st)
    (step_ifD (Γ := Γs) _ (if Flapjack.Compiler.Encoders.Asm.wordCmpHOL .equal (BitVec.ofNat 64 (if t < b then 1 else 0)) 0
      then 1 else 0) (by simp only [sev, sev_vv, hsB]; rfl) (fun hne => ?_) (fun h0 => ?_)) ?_
  · -- no borrow: R := T
    have hbt : b ≤ t := by
      by_cases h : t < b
      · simp [h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hne
      · omega
    have hsl : (subW (t + B ^ w) b w).length = w := by simp [subW]
    unfold cpBlk
    refine step_seq (step_assignI lSrc _ (cellA C (oT + 1 + 0)) (by decide)
      (by simp [sev, Γs, sbG, shG, Gm, nS, hG.t]; exact cellA_add8 C _)) ?_
    refine step_seq (step_assignI lDst _ (cellA C (oR + 1 + 0)) (by decide)
      (by simp [sev, Γs, sbG, shG, Gm, nS, hG.r]; exact cellA_add8 C _)) ?_
    refine step_seq (step_assignI lCi (.const 0) (BitVec.ofNat 64 0) (by decide) rfl) ?_
    have hsrc : ∀ j (hj : j < (subW (t + B ^ w) b w).length), H2[oT + 1 + j]? = some (subW (t + B ^ w) b w)[j] := by
      intro j hj
      rw [← hH2, fill_in _ _ _ _ _ (by omega) (by omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    refine step_mono (cp_loop (Γ := Γs) hok H2 (subW (t + B ^ w) b w) (oT + 1) (oR + 1) (by decide) hsrc
      (Or.inl (by omega)) (by omega) (by omega) (by rw [hsl]; simp [Γs, sbG, shG, Gm, nS, hG.cn])
      (by simp [Γs, sbG, shG, Gm, nS, nCz])) (fun _ h => h) (fun st hst' => ?_)
    rw [hsl] at hst'
    refine ⟨fillI H2 (subW (t + B ^ w) b w) (oR + 1) w, ⟨dlay_fill hlay2 _ _ _ (by omega) (Or.inr (by omega)), ?_,
      qd_fill hq2 _ _ _ (by omega)⟩, inv_envMono hst' ?_⟩
    · intro k hk
      rw [fill_in _ _ _ _ _ hk (by omega)]
      simp only [r', ite_eq_left hbt, subW, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
        Option.map_some, Option.getD_some]
      rw [show (t + B ^ w - b) / B ^ k % B = dg (t + B ^ w - b) k from rfl, dg_sub_top t b w k hbt hk]
    · refine env_drop (Γ := Γs) [(lCi, BitVec.ofNat 64 w), (lDst, cellA C (oR + 1 + w)),
        (lSrc, cellA C (oT + 1 + w))] ?_
      simp [Γs, sbG, shG, Gm, nS, nCi, nDst, nSrc]
  · -- a borrow: `R` keeps `t`
    have hbt : t < b := by
      by_cases h : t < b
      · exact h
      · simp [h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at h0
    refine step_skipD (fun st hst' => ⟨H2, ⟨hlay2, ?_, hq2⟩, hst'⟩)
    intro k hk
    simp only [r', ite_eq_right (show ¬ b ≤ t by omega)]
    rw [← hH2, fill_out _ _ _ _ _ (by omega)]; exact hraw1 k hk
  -- the quotient bit and the counter
  refine step_exH (fun H3 ⟨hlay3, hraw3, hq3⟩ => ?_)
  have hqm : p / b % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have h2m : 2 ^ (m + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  refine step_seq (step_assignI dvQw _ (BitVec.ofNat 64 (2 * (p / b % 2 ^ m) + (if b ≤ t then 1 else 0)))
    (by decide) ?_) ?_
  · simp only [sev, sev_vv, Env.get_cons]
    simp [Γs, sbG, shG, Gm, nS, bor_top t b w htB hbB]
    rw [one_sub_bor t b, qw_word _ _ (by rw [Nat.pow_succ] at h2m; split <;> omega)]
  refine step_mono (step_assignI dvM _ (BitVec.ofNat 64 (m + 1)) (by decide)
    (by simp [sev, Γs, sbG, shG, Gm, nS]; exact word_add1_eq m)) (fun _ h => h) (fun st hst' => ?_)
  refine ⟨H3, hlay3, ?_, hq3, inv_envMono hst' ?_⟩
  · rw [hst.1]; exact hraw3
  · have hq' : a / 2 ^ e / b % 2 ^ (m + 1) = 2 * (p / b % 2 ^ m) + (if b ≤ t then 1 else 0) := by
      rw [hst.2, qw_step _ _ _ (by split <;> omega)]
    rw [hq']
    intro z v hz
    simp only [Gm, Env.get_cons] at hz ⊢
    by_cases e1 : z = dvM
    · subst e1; simpa using hz
    by_cases e2 : z = dvQw
    · subst e2; simp [e1] at hz ⊢; exact hz
    simp only [e1, e2, ite_false] at hz ⊢
    exact env_drop (Γ := Γo) [(dvK, BitVec.ofNat 64 w), (dvP, cellA C (oR + 1 + w)), (dvP2, cellA C (oB + w)),
      (sQo, cellA C (oT + 1 + w)), (sB, BitVec.ofNat 64 (bor (t + B ^ w) b w)), (dvK, BitVec.ofNat 64 w),
      (dvP, cellA C (oR + 1 + w)), (dvC, BitVec.ofNat 64 (shc r c0 w)), (dvS, BitVec.ofNat 64 (63 - m)),
      (dvM, BitVec.ofNat 64 m), (dvQw, BitVec.ofNat 64 (p / b % 2 ^ m))]
      (by simp [nK, nP, nP2, nQo, nB, nC, nS, nM, nQw]) z v hz

/-! ## The 64 bits of one limb -/

theorem bit_loop {C : Ctx} (hok : CtxOK C) {s : AState} (a b k w oT oB oR oQ nq j : Nat) (Γo : Env)
    (H : List (BitVec 64)) (hb : 0 < b) (hbw : b < B ^ (w - 1) * 1) (hw1 : 1 ≤ w) (hw : w < 2 ^ 58)
    (hG : GoOK C Γo (dg a k) oT oB oR w) (hL : DLay C oT oB oR oQ w nq b H)
    (hr : RawAt H (oR + 1) w (a / 2 ^ dvEm k 0 % b)) (hq : QD H oQ nq j a b) :
    Step (Inv (σ := σ) (ctxH C H) s (Gm Γo 0 0) [] dD) ldBitLoop
      (fun t => ∃ H', (DLay C oT oB oR oQ w nq b H' ∧ RawAt H' (oR + 1) w (a / 2 ^ (64 * k) % b) ∧
        QD H' oQ nq j a b) ∧ Inv (ctxH C H') s (Gm Γo 64 (dg (a / b) k)) [] dD t) := by
  let I : Nat → Ctx → Env → Prop := fun m K G => ∃ H, K = ctxH C H ∧ G = Gm Γo m (a / 2 ^ dvEm k m / b % 2 ^ m) ∧
    DLay C oT oB oR oQ w nq b H ∧ RawAt H (oR + 1) w (a / 2 ^ dvEm k m % b) ∧ QD H oQ nq j a b
  refine step_mono (step_forH (σ := σ) (D := dD) (M := []) (s := s) _ ldBitBody 64 I ?_ ?_) ?_ ?_
  · intro m K G hm ⟨H', hK, hG', _⟩
    subst hG'
    refine ⟨if Flapjack.Compiler.Encoders.Asm.wordCmpHOL .lower (BitVec.ofNat 64 m) (BitVec.ofNat 64 64)
      then 1 else 0, by simp [sev, Gm], word_cmp_lt m 64 hm (by decide)⟩
  · intro m K G hm ⟨H', hK, hG', hL', hr', hq'⟩
    subst hK hG'
    exact step_mono (bit_step hok a b k m w oT oB oR oQ nq j Γo H' hm hb hbw hw1 hw hG hL' hr' hq') (fun _ h => h)
      (fun t ⟨H'', h1, h2, h3, h4⟩ => ⟨_, _, ⟨H'', rfl, rfl, h1, h2, h3⟩, h4⟩)
  · intro t ht
    refine ⟨_, _, ⟨H, rfl, ?_, hL, hr, hq⟩, ht⟩
    simp [Nat.mod_one]
  · intro t ⟨K, G, ⟨H', hK, hG', hL', hr', hq'⟩, ht⟩
    subst hK hG'
    have e1 : dvEm k 64 = 64 * k := by unfold dvEm; omega
    rw [e1] at hr' ht
    refine ⟨H', ⟨hL', hr', hq'⟩, ?_⟩
    rw [div_digit]; exact ht

/-! ## One limb of the dividend -/

def Go (Γc : Env) (C : Ctx) (oa oQ nq j : Nat) : Env :=
  (dvJ, BitVec.ofNat 64 j) :: (dvPa, cellA C (oa + nq - j)) :: (dvPq, cellA C (oQ + nq - j)) :: Γc

/-- The locals the whole division keeps. -/
structure GcOK (C : Ctx) (Γc : Env) (nq oT oB oR w : Nat) : Prop where
  r : Γc.get dvR = some (cellA C oR)
  b : Γc.get dvB = some (cellA C oB)
  t : Γc.get dvT = some (cellA C oT)
  vw : Γc.get dvW = some (BitVec.ofNat 64 w)
  cn : Γc.get lCn = some (BitVec.ofNat 64 w)
  la : Γc.get rLa = some (BitVec.ofNat 64 nq)
  fresh : ∀ x ∈ [dvJ, dvPa, dvPq, dvD, dvM, dvQw, dvS, dvC, dvK, dvP, dvP2, sQo, sB, sU, sV, sD1, sD, lSrc, lDst, lCi, lCz],
    Γc.get x = none

theorem limb_step {C : Ctx} (hok : CtxOK C) {s : AState} (a b w oa oT oB oR oQ nq j k : Nat) (Γc : Env)
    (H : List (BitVec 64)) (hj : j + k + 1 = nq) (hb : 0 < b) (hbw : b < B ^ (w - 1) * 1) (hw1 : 1 ≤ w) (hw : w < 2 ^ 58)
    (hnq : nq < 2 ^ 58) (hba : BlkAt C.H oa (limbs a)) (hla : (limbs a).length = nq)
    (hG : GcOK C Γc nq oT oB oR w) (hL : DLay C oT oB oR oQ w nq b H)
    (hr : RawAt H (oR + 1) w (a / 2 ^ (64 * (nq - j)) % b)) (hq : QD H oQ nq j a b) :
    Step (Inv (σ := σ) (ctxH C H) s (Go Γc C oa oQ nq j) [] dD) limbBody
      (fun t => ∃ H', (DLay C oT oB oR oQ w nq b H' ∧ RawAt H' (oR + 1) w (a / 2 ^ (64 * (nq - (j + 1))) % b) ∧
        QD H' oQ nq (j + 1) a b) ∧ Inv (ctxH C H') s (Go Γc C oa oQ nq (j + 1)) [] dD t) := by
  have fr := hG.fresh
  have nJ : Γc.get dvJ = none := fr dvJ (by simp)
  have nPa : Γc.get dvPa = none := fr dvPa (by simp)
  have nPq : Γc.get dvPq = none := fr dvPq (by simp)
  have nD : Γc.get dvD = none := fr dvD (by simp)
  have nM : Γc.get dvM = none := fr dvM (by simp)
  have nQw : Γc.get dvQw = none := fr dvQw (by simp)
  unfold limbBody
  -- the limb
  have hlimb : H[oa + 1 + k]? = some (BitVec.ofNat 64 (dg a k)) := by
    rw [(blkAt_mono hba hL.pre).2 k (by omega), limbs_getElem a k (by omega)]; rfl
  refine step_seq (step_heapLoadI' (C := ctxH C H) dvD (vv dvPa) (oa + 1 + k) _ hlimb (by decide)
    (by simp [Go, show oa + nq - j = oa + 1 + k by omega]; rfl)) ?_
  refine step_seq (step_assignI dvQw (.const 0) (BitVec.ofNat 64 0) (by decide) rfl) ?_
  refine step_seq (step_assignI dvM (.const 0) (BitVec.ofNat 64 0) (by decide) rfl) ?_
  have hGo : GoOK C ((dvD, BitVec.ofNat 64 (dg a k)) :: Go Γc C oa oQ nq j) (dg a k) oT oB oR w :=
    ⟨by simp, by simp [Go, hG.r], by simp [Go, hG.b], by simp [Go, hG.t], by simp [Go, hG.vw], by simp [Go, hG.cn],
     fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Go, fr]⟩
  have e0 : dvEm k 0 = 64 * (nq - j) := by unfold dvEm; omega
  refine step_seq (bit_loop hok a b k w oT oB oR oQ nq j _ H hb hbw hw1 hw hGo hL (by rw [e0]; exact hr) hq) ?_
  refine step_exH (fun H1 ⟨hL1, hr1, hq1⟩ => ?_)
  -- store the quotient digit
  have hj1 : oQ + 1 + k < (ctxH C H1).H.length := by have := hL1.len; show _ < H1.length; omega
  refine step_seq (step_heapStoreI (ctxOK_H hok _) (vv dvPq) (vv dvQw) (oQ + 1 + k) hj1
    (BitVec.ofNat 64 (dg (a / b) k)) (by simp [Gm, Go, show oQ + nq - j = oQ + 1 + k by omega]; rfl) (by simp [Gm])) ?_
  refine step_seq (step_assignI dvPa _ (cellA C (oa + nq - (j + 1))) (by decide) ?_) ?_
  · simp [sev, Gm, Go]
    rw [show oa + nq - j = oa + nq - (j + 1) + 1 by omega]; exact dv_cellA_sub8 C _
  refine step_seq (step_assignI dvPq _ (cellA C (oQ + nq - (j + 1))) (by decide) ?_) ?_
  · simp [sev, Gm, Go]
    rw [show oQ + nq - j = oQ + nq - (j + 1) + 1 by omega]; exact dv_cellA_sub8 C _
  refine step_mono (step_assignI dvJ _ (BitVec.ofNat 64 (j + 1)) (by decide)
    (by simp [sev, Gm, Go]; exact word_add1_eq j)) (fun _ h => h) (fun t ht => ?_)
  refine ⟨H1.set (oQ + 1 + k) (BitVec.ofNat 64 (dg (a / b) k)), ⟨?_, ?_, ?_⟩, inv_envMono ht ?_⟩
  · exact dlay_set hL1 _ _ (by have := hL1.lT; have := hL1.lB; have := hL1.lR; have := hL1.lQ; omega)
      (Or.inr (by have := hL1.lR; have := hL1.lQ; omega))
  · have e1 : 64 * k = 64 * (nq - (j + 1)) := by omega
    rw [← e1]
    exact raw_set_out hr1 _ _ (Or.inr (by have := hL1.lQ; omega))
  · intro k' h1 h2
    by_cases e : k' = k
    · subst e; rw [List.getElem?_set_self (by have := hL1.len; omega)]
    · rw [List.getElem?_set_ne (by omega)]; exact hq1 k' (by omega) h2
  · intro z v hz
    simp only [Go, Env.get_cons] at hz ⊢
    by_cases e1 : z = dvJ
    · subst e1; simpa using hz
    by_cases e2 : z = dvPa
    · subst e2; simp [e1] at hz ⊢; exact hz
    by_cases e3 : z = dvPq
    · subst e3; simp [e1, e2] at hz ⊢; exact hz
    simp only [e1, e2, e3, ite_false] at hz ⊢
    exact env_drop (Γ := Γc) [(dvM, BitVec.ofNat 64 64), (dvQw, BitVec.ofNat 64 (dg (a / b) k)),
      (dvD, BitVec.ofNat 64 (dg a k)), (dvJ, BitVec.ofNat 64 j), (dvPa, cellA C (oa + nq - j)),
      (dvPq, cellA C (oQ + nq - j))] (by simp [nM, nQw, nD, nJ, nPa, nPq]) z v hz

theorem limb_loop {C : Ctx} (hok : CtxOK C) {s : AState} (a b w oa oT oB oR oQ nq : Nat) (Γc : Env)
    (H : List (BitVec 64)) (hb : 0 < b) (hbw : b < B ^ (w - 1) * 1) (hw1 : 1 ≤ w) (hw : w < 2 ^ 58)
    (hnq : nq < 2 ^ 58) (hba : BlkAt C.H oa (limbs a)) (hla : (limbs a).length = nq)
    (hG : GcOK C Γc nq oT oB oR w) (hL : DLay C oT oB oR oQ w nq b H)
    (hr : RawAt H (oR + 1) w 0) :
    Step (Inv (σ := σ) (ctxH C H) s (Go Γc C oa oQ nq 0) [] dD) limbLoop
      (fun t => ∃ H', (DLay C oT oB oR oQ w nq b H' ∧ RawAt H' (oR + 1) w (a % b) ∧
        QD H' oQ nq nq a b) ∧ Inv (ctxH C H') s (Go Γc C oa oQ nq nq) [] dD t) := by
  let I : Nat → Ctx → Env → Prop := fun j K G => ∃ H, K = ctxH C H ∧ G = Go Γc C oa oQ nq j ∧
    DLay C oT oB oR oQ w nq b H ∧ RawAt H (oR + 1) w (a / 2 ^ (64 * (nq - j)) % b) ∧ QD H oQ nq j a b
  refine step_mono (step_forH (σ := σ) (D := dD) (M := []) (s := s) _ limbBody nq I ?_ ?_) ?_ ?_
  · intro j K G hj ⟨H', hK, hG', _⟩
    subst hG'
    exact ⟨if Flapjack.Compiler.Encoders.Asm.wordCmpHOL .lower (BitVec.ofNat 64 j) (BitVec.ofNat 64 nq)
      then 1 else 0, by simp [sev, Go, hG.la], word_cmp_lt j nq hj (by omega)⟩
  · intro j K G hj ⟨H', hK, hG', hL', hr', hq'⟩
    subst hK hG'
    exact step_mono (limb_step hok a b w oa oT oB oR oQ nq j (nq - 1 - j) Γc H' (by omega) hb hbw hw1 hw hnq hba hla hG hL' hr' hq')
      (fun _ h => h) (fun t ⟨H'', ⟨h1, h2, h3⟩, h4⟩ => ⟨_, _, ⟨H'', rfl, rfl, h1, h2, h3⟩, h4⟩)
  · intro t ht
    refine ⟨_, _, ⟨H, rfl, rfl, hL, ?_, fun k h1 h2 => absurd h2 (by omega)⟩, ht⟩
    have haB : a < B ^ nq := by rw [← hla]; exact (limbs_length_lt_iff a _).mp (Nat.le_refl _)
    have h0 : a / 2 ^ (64 * (nq - 0)) = 0 := by
      apply Nat.div_eq_of_lt; rw [Nat.sub_zero, Nat.pow_mul]; exact haB
    rw [h0, Nat.zero_mod]; exact hr
  · intro t ⟨K, G, ⟨H', hK, hG', hL', hr', hq'⟩, ht⟩
    subst hK hG'
    refine ⟨H', ⟨hL', ?_, hq'⟩, ht⟩
    simpa using hr'

/-! ## Trimming a result block -/

theorem specR_exH {α : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {c : ProgHOL 64} {m : AM α}
    {R : α → BitVec 64 → AState → PState σ → Prop} {Ph : List (BitVec 64) → Prop}
    (h : ∀ H, Ph H → SpecR (Inv (ctxH C H) s Γ M D) c s m R) :
    SpecR (fun t => ∃ H, Ph H ∧ Inv (ctxH C H) s Γ M D t) c s m R := fun t ⟨H, hP, ht⟩ => h H hP t ht

theorem fin_spec {C : Ctx} (hok : CtxOK C) {s : AState} (n lx o : Nat) (H : List (BitVec 64)) (Γ2 : Env)
    (xo xn : MlS) (hraw : RawAt H (o + 1) lx n) (hnB : n < B ^ lx) (hl : o + 1 + lx ≤ H.length)
    (hpre : C.H <+: H) (hCo : C.H.length ≤ o) (hlx : lx < 2 ^ 58)
    (hxo : Γ2.get xo = some (cellA C o)) (hxn : Γ2.get xn = some (BitVec.ofNat 64 lx)) (hU : Γ2.get sU = none)
    (hne : xo ≠ sLa ∧ xo ≠ sK ∧ xo ≠ sL ∧ xo ≠ sQo) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ2 [] dD) (trimRet xo xn) s (pure n : AM Nat) (PostH C s) := by
  obtain ⟨n1, n2, n3, n4⟩ := hne
  unfold trimRet
  refine specR_assignI sLa _ (BitVec.ofNat 64 lx) (by decide) (by simp [hxn]) ?_
  refine specR_assignI sL (.const 0) (BitVec.ofNat 64 (limbs (n % B ^ 0)).length) (by decide)
    (by simp [Nat.mod_one, limbs_zero]; rfl) ?_
  refine specR_assignI sQo _ (cellA C (o + 1 + 0)) (by decide) (by simp [sev, n1, n3, hxo]; exact cellA_add8 C _) ?_
  refine specR_assignI sK (.const 0) (BitVec.ofNat 64 0) (by decide) rfl ?_
  refine sub_loop3 (Γ2 := (sLa, BitVec.ofNat 64 lx) :: Γ2) n lx H [] o (fun k hk => hraw k hk) (by omega)
    (by decide) (by simp) (by simp [hU]) ?_
  have hmod : n % B ^ lx = n := Nat.mod_eq_of_lt hnB
  have hj : o < (ctxH C H).H.length := by show o < H.length; omega
  refine specR_heapStoreI (ctxOK_H hok _) (vv xo) (vv sL) o hj (BitVec.ofNat 64 (limbs n).length)
    (by simp [subG3, n1, n2, n3, n4, hxo]; rfl) (by simp [subG3, hmod]) ?_
  refine specR_returnI _ (cellA C o) (by simp [subG3, n1, n2, n3, n4, hxo]) (fun t ht => ?_)
  refine ⟨_, o, prefix_set_ge hpre o hCo _, rfl, ?_, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩
  have hlen := (limbs_length_lt_iff n lx).mpr hnB
  constructor
  · rw [List.getElem?_set_self (by omega)]
  · intro i hi
    rw [List.getElem?_set_ne (by omega), hraw i (by omega), limbs_getElem n i hi]; rfl

/-! ## The division -/

def dGc (C : Ctx) (oa ob oT oB oR oQ nq lb : Nat) : Env :=
  (lCn, BitVec.ofNat 64 (lb + 1)) :: (dvQ, cellA C oQ) :: (dvR, cellA C oR) :: (dvB, cellA C oB) :: (dvT, cellA C oT) ::
    (dvW, BitVec.ofNat 64 (lb + 1)) :: (rLb, BitVec.ofNat 64 lb) :: (rLa, BitVec.ofNat 64 nq) ::
    (ctxEnv C ++ dmParams.zip [cellA C oa, cellA C ob])

theorem gp_keys (C : Ctx) (va vb : BitVec 64) (z : MlS) (v : BitVec 64)
    (h : (ctxEnv C ++ dmParams.zip [va, vb]).get z = some v) :
    z = lDir ∨ z = lFln ∨ z = lFll ∨ z = lFls ∨ z = lFle ∨ z = lKb ∨ z = rX ∨ z = rY := by
  by_cases e1 : z = lDir
  · exact Or.inl e1
  by_cases e2 : z = lFln
  · exact Or.inr (Or.inl e2)
  by_cases e3 : z = lFll
  · exact Or.inr (Or.inr (Or.inl e3))
  by_cases e4 : z = lFls
  · exact Or.inr (Or.inr (Or.inr (Or.inl e4)))
  by_cases e5 : z = lFle
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e5))))
  by_cases e6 : z = lKb
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e6)))))
  by_cases e7 : z = rX
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e7))))))
  by_cases e8 : z = rY
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e8))))))
  simp [ctxEnv, dmParams, Env.get, e1, e2, e3, e4, e5, e6, e7, e8] at h

theorem dGc_ok (C : Ctx) (oa ob oT oB oR oQ nq lb : Nat) :
    GcOK C (dGc C oa ob oT oB oR oQ nq lb) nq oT oB oR (lb + 1) :=
  ⟨by simp [dGc], by simp [dGc], by simp [dGc], by simp [dGc], by simp [dGc], by simp [dGc], fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> simp [dGc, ctxEnv, dmParams, Env.get]⟩

theorem dm_spec (C : Ctx) (hok : CtxOK C) (s : AState) (isMod : Bool) (a b : Nat) (oa ob : Nat)
    (hba : BlkAt C.H oa (limbs a)) (hbb : BlkAt C.H ob (limbs b)) :
    SpecR (σ := σ) (Pre C s (dmParams.zip [cellA C oa, cellA C ob])) (dmBody C isMod) s
      (pure (dmRes isMod a b) : AM Nat) (PostH C s) := by
  refine specR_prologue (postH_locals C s) (dm_none C _) ?_
  unfold dmCore
  have hla0 : C.H[oa]? = some (BitVec.ofNat 64 (limbs a).length) := by simpa using hba.1
  have hlb0 : C.H[ob]? = some (BitVec.ofNat 64 (limbs b).length) := by simpa using hbb.1
  refine UD.specR_heapLoadI' rLa (vv rX) oa _ hla0 (by decide) (by simp +decide [Env.get, dmParams, ctxEnv]) ?_
  refine UD.specR_heapLoadI' rLb (vv rY) ob _ hlb0 (by decide) (by simp +decide [Env.get, dmParams, ctxEnv]) ?_
  have hX : Env.get ((rLb, BitVec.ofNat 64 (limbs b).length) :: (rLa, BitVec.ofNat 64 (limbs a).length) ::
      (ctxEnv C ++ dmParams.zip [cellA C oa, cellA C ob])) rX = some (cellA C oa) := by
    simp +decide [Env.get, dmParams, ctxEnv]
  refine specR_atEntry fun t0 ht0 => ?_
  obtain ⟨H0, hp0, ha0⟩ := ht0.sr.heap
  have hbl := blkAt_len hba
  have hbl2 := blkAt_len hbb
  have hcap := hok.heapCap
  have hlen0 := ha0.len
  have hp0l := hp0.length_le
  have hla58 : (limbs a).length < 2 ^ 58 := by omega
  have hlb58 : (limbs b).length < 2 ^ 58 := by omega
  have haB : a < B ^ (limbs a).length := (limbs_length_lt_iff a _).mp (Nat.le_refl _)
  have hbB : b < B ^ (limbs b).length := (limbs_length_lt_iff b _).mp (Nat.le_refl _)
  by_cases hb0 : (limbs b).length = 0
  · have hbz : b = 0 := by
      have := (limbs_length_lt_iff b 0).mp (by omega); simpa using this
    refine specR_ifI _ 1 (by simp [sev, Env.get, hb0, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
      (fun h => absurd h (by decide))
    exact dmSmall_spec hok isMod a b oa hba (Or.inr hbz) hX (by decide)
  have hb0w : BitVec.ofNat 64 (limbs b).length ≠ 0 := fun e => hb0 (by
    have := congrArg BitVec.toNat e; simp at this; omega)
  refine specR_ifI _ 0 (by simp [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hb0w)
    (fun h => absurd rfl h) (fun _ => ?_)
  have hbpos : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h, limbs_zero] at hb0; simp at hb0
    · exact h
  generalize hnq : (limbs a).length = nq at *
  generalize hlb : (limbs b).length = lb at *
  unfold dmMain
  refine specR_assignI dvW _ (BitVec.ofNat 64 (lb + 1)) (by decide) (by simp [sev]; exact word_add1_eq lb) ?_
  -- the four blocks
  refine specR_allocI dvT _ (lb + 2) (by omega) (by decide) (fun v => by
      simp [sev]; rw [word_add1_eq]; exact CV.mul8_eq _) (fun H0' ws0 hp0' hws0 hc0 => ?_)
  refine specR_allocI (C := ctxH C (H0' ++ ws0)) dvB _ (lb + 1) (by omega) (by decide) (fun v => by
      simp [sev]; exact CV.mul8_eq _) (fun H1' ws1 hp1' hws1 hc1 => ?_)
  refine specR_allocI (C := ctxH C (H1' ++ ws1)) dvR _ (lb + 2) (by omega) (by decide) (fun v => by
      simp [sev]; rw [word_add1_eq]; exact CV.mul8_eq _) (fun H2' ws2 hp2' hws2 hc2 => ?_)
  refine specR_allocI (C := ctxH C (H2' ++ ws2)) dvQ _ (nq + 1) (by omega) (by decide) (fun v => by
      simp [sev]; rw [word_add1_eq]; exact CV.mul8_eq _) (fun H3' ws3 hp3' hws3 hc3 => ?_)
  change SpecR (Inv (ctxH C (H3' ++ ws3)) s ((dvQ, cellA C H3'.length) :: (dvR, cellA C H2'.length) ::
    (dvB, cellA C H1'.length) :: (dvT, cellA C H0'.length) :: (dvW, BitVec.ofNat 64 (lb + 1)) ::
    (rLb, BitVec.ofNat 64 lb) :: (rLa, BitVec.ofNat 64 nq) :: (ctxEnv C ++ dmParams.zip [cellA C oa, cellA C ob]))
    [] (ctxLocals ++ dmLocals)) _ s _ _
  change C.H <+: H0' at hp0'
  change H0' ++ ws0 <+: H1' at hp1'
  change H1' ++ ws1 <+: H2' at hp2'
  change H2' ++ ws2 <+: H3' at hp3'
  change H3'.length + (nq + 1) ≤ C.HN at hc3
  have l1 := hp1'.length_le
  have l2 := hp2'.length_le
  have l3 := hp3'.length_le
  simp only [List.length_append] at l1 l2 l3
  have l0 := hp0'.length_le
  generalize hoT : H0'.length = oT at *
  generalize hoB : H1'.length = oB at *
  generalize hoR : H2'.length = oR at *
  generalize hoQ : H3'.length = oQ at *
  have hpf : C.H <+: H3' ++ ws3 :=
    hp0'.trans ((List.prefix_append _ _).trans (hp1'.trans ((List.prefix_append _ _).trans
      (hp2'.trans ((List.prefix_append _ _).trans (hp3'.trans (List.prefix_append _ _)))))))
  generalize hHf : H3' ++ ws3 = Hf at hpf
  have hHfl : Hf.length = oQ + (nq + 1) := by rw [← hHf, List.length_append, hoQ, hws3]
  change SpecR (Inv (ctxH C Hf) s _ [] _) _ _ _ _
  -- zero the remainder
  refine specR_assignI mN _ (BitVec.ofNat 64 (lb + 1)) (by decide) (by simp [sev]) ?_
  refine specR_assignI mQz _ (cellA C (oR + 1 + 0)) (by decide) (by simp [sev]; exact cellA_add8 C _) ?_
  refine specR_assignI mZi (.const 0) (BitVec.ofNat 64 0) (by decide) rfl ?_
  refine mul_zero hok (lb + 1) Hf oR (by omega) (by omega) (by decide) (by simp) ?_
  generalize hHz : fillI Hf (List.replicate (lb + 1) 0) (oR + 1) (lb + 1) = Hz
  have hHzl : Hz.length = Hf.length := by rw [← hHz, fillI_length]
  have hzR : RawAt Hz (oR + 1) (lb + 1) 0 := by
    intro k hk
    rw [← hHz, fill_in _ _ _ _ _ hk (by omega)]
    simp [dg, List.getD_eq_getElem?_getD, List.getElem?_replicate, hk]
  have hpz : C.H <+: Hz := by rw [← hHz]; exact CV.prefix_fillI _ _ _ C.H (by omega) hpf _
  -- copy the divisor
  refine specR_assignI lCn _ (BitVec.ofNat 64 lb) (by decide) (by simp [sev, mulGz]) ?_
  refine specR_assignI lSrc _ (cellA C (ob + 1 + 0)) (by decide)
    (by simp [sev, mulGz]; simp +decide [Env.get, dmParams, ctxEnv]; exact cellA_add8 C _) ?_
  refine specR_assignI lDst _ (cellA C (oB + 0)) (by decide) (by simp [sev, mulGz]) ?_
  refine specR_assignI lCi (.const 0) (BitVec.ofNat 64 0) (by decide) rfl ?_
  have hbbz : BlkAt Hz ob (limbs b) := blkAt_mono hbb hpz
  refine specR_copyI hok Hz (limbs b) (ob + 1) oB (by decide) (fun j hj => hbbz.2 j hj) (by omega)
    (by omega) (by omega) (by simp [hlb]) (by decide) (by simp [mulGz, ctxEnv, dmParams, Env.get]) ?_
  rw [hlb]
  generalize hHc : fillI Hz (limbs b) oB lb = Hc
  have hHcl : Hc.length = Hf.length := by rw [← hHc, fillI_length, hHzl]
  have hjc : oB + lb < (ctxH C Hc).H.length := by show _ < Hc.length; omega
  refine specR_heapStoreI (ctxOK_H hok _) (vv lDst) (.const 0) (oB + lb) hjc 0 (by simp; rfl) rfl ?_
  change SpecR (Inv (ctxH C (Hc.set (oB + lb) 0)) s _ [] _) _ _ _ _
  generalize hHs : Hc.set (oB + lb) 0 = Hs
  have hHsl : Hs.length = Hf.length := by rw [← hHs, List.length_set, hHcl]
  have hrawB : RawAt Hs oB (lb + 1) b := by
    intro k hk
    rw [← hHs]
    by_cases e : k = lb
    · subst e
      rw [List.getElem?_set_self (by omega), dg_big b _ hbB]; rfl
    · rw [List.getElem?_set_ne (by omega), ← hHc, fill_in _ _ _ _ _ (by omega) (by omega)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        limbs_getElem b k (by omega)]; rfl
  have hzR' : RawAt Hs (oR + 1) (lb + 1) 0 := by
    rw [← hHs, ← hHc]; exact raw_set_out (raw_fill_out hzR _ _ _ (Or.inr (by omega))) _ _ (Or.inl (by omega))
  have hps : C.H <+: Hs := by
    rw [← hHs, ← hHc]; exact prefix_set_ge (CV.prefix_fillI _ _ _ C.H (by omega) hpz _) _ (by omega) _
  have hL : DLay C oT oB oR oQ (lb + 1) nq b Hs := ⟨hps, by omega, by omega, by omega, by omega, by omega, hrawB⟩
  refine specR_assignI lCn _ (BitVec.ofNat 64 (lb + 1)) (by decide) (by simp [sev, mulGz]) ?_
  -- the limbs
  refine specR_assignI dvPq _ (cellA C (oQ + nq - 0)) (by decide) (by
    simp [sev, mulGz]
    try simp +decide [Env.get, dmParams, ctxEnv]
    have m8 : BitVec.ofNat 64 nq * 8#64 = BitVec.ofNat 64 (8 * nq) := CV.mul8_eq _
    rw [m8]; unfold cellA; rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega) ?_
  refine specR_assignI dvPa _ (cellA C (oa + nq - 0)) (by decide) (by
    simp [sev, mulGz]
    try simp +decide [Env.get, dmParams, ctxEnv]
    have m8 : BitVec.ofNat 64 nq * 8#64 = BitVec.ofNat 64 (8 * nq) := CV.mul8_eq _
    rw [m8]; unfold cellA; rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega) ?_
  refine specR_assignI dvJ (.const 0) (BitVec.ofNat 64 0) (by decide) rfl ?_
  refine specR_envWeak (Γb := Go (dGc C oa ob oT oB oR oQ nq lb) C oa oQ nq 0) ?_ ?_
  · intro z v hz
    simp only [Go, dGc, Env.get_cons] at hz
    by_cases e1 : z = dvJ
    · subst e1; simp at hz; subst hz; simp [mulGz]
    by_cases e2 : z = dvPa
    · subst e2; simp at hz; subst hz; simp [mulGz]
    by_cases e3 : z = dvPq
    · subst e3; simp at hz; subst hz; simp [mulGz]
    by_cases e4 : z = lCn
    · subst e4; simp at hz; subst hz; simp [mulGz]
    by_cases e5 : z = dvQ
    · subst e5; simp at hz; subst hz; simp [mulGz]
    by_cases e6 : z = dvR
    · subst e6; simp at hz; subst hz; simp [mulGz]
    by_cases e7 : z = dvB
    · subst e7; simp at hz; subst hz; simp [mulGz]
    by_cases e8 : z = dvT
    · subst e8; simp at hz; subst hz; simp [mulGz]
    by_cases e9 : z = dvW
    · subst e9; simp at hz; subst hz; simp [mulGz]
    by_cases e10 : z = rLb
    · subst e10; simp at hz; subst hz; simp [mulGz]
    by_cases e11 : z = rLa
    · subst e11; simp at hz; subst hz; simp [mulGz]
    simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, ite_false] at hz
    rcases gp_keys C _ _ z v hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [mulGz, ctxEnv, dmParams, Env.get] at hz ⊢ <;> exact hz
  have hw58 : lb + 1 < 2 ^ 58 := by omega
  have hbw : b < B ^ (lb + 1 - 1) * 1 := by simpa using hbB
  refine specR_step (limb_loop hok a b (lb + 1) oa oT oB oR oQ nq _ Hs hbpos hbw (by omega) hw58 hla58 hba hnq
    (dGc_ok C oa ob oT oB oR oQ nq lb) hL hzR') ?_
  refine specR_exH (fun H' ⟨hL', hr', hq'⟩ => ?_)
  have hpre' := hL'.pre
  have hlen' := hL'.len
  cases isMod
  · show SpecR _ (trimRet dvQ rLa) _ (pure (a / b)) _
    have hdB : a / b < B ^ nq := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) haB
    exact fin_spec hok (a / b) nq oQ H' _ dvQ rLa (fun k hk => hq' k (by omega) hk) hdB (by omega) hpre'
      (by have := hL'.lT; have := hL'.lB; have := hL'.lR; have := hL'.lQ; omega) hla58
      (by simp [Go, dGc]) (by simp [Go, dGc]) (by simp [Go, dGc, ctxEnv, dmParams, Env.get]) (by decide)
  · show SpecR _ (trimRet dvR dvW) _ (pure (a % b)) _
    have hmB : a % b < B ^ (lb + 1) := by
      have := Nat.mod_lt a hbpos
      have : B ^ lb ≤ B ^ (lb + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact fin_spec hok (a % b) (lb + 1) oR H' _ dvR dvW hr' hmB
      (by have := hL'.lQ; omega) hpre' (by have := hL'.lT; have := hL'.lB; have := hL'.lR; omega) hw58
      (by simp [Go, dGc]) (by simp [Go, dGc]) (by simp [Go, dGc, ctxEnv, dmParams, Env.get]) (by decide)


end

end ConPanqueque.T.Big
