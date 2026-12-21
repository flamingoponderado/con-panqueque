import ConPanqueque.T.Big.Sub
import ConPanqueque.T.Big.MulLimbs
import ConPanqueque.T.Big.MulRow
import ConPanqueque.T.Big.MulBF
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# Multiplying `Nat`s

`mulCore(x, y)`: zero the `lx + ly` result cells, then for each limb `x_i` a row `r[i + j] += x_i * y_j` with a
carry (the multiply-accumulate of `T/Big/MulMath.lean`), the row's carry into `r[i + ly]`; finally the canonical
length by a counted scan.
-/

namespace ConPanqueque.T.Big

open ConPanqueque.T ConPanqueque.T.Ex
open ConPanqueque.V.Enc

def mX := ofString "mx"
def mY := ofString "my"
def mLa := ofString "mla"
def mLb := ofString "mlb"
def mN := ofString "mn"
def mO := ofString "mo"
def mQz := ofString "mqz"
def mZi := ofString "mzi"
def mI := ofString "mi"
def mJ := ofString "mj"
def mQa := ofString "mqa"
def mQb := ofString "mqb"
def mQr := ofString "mqr"
def mQr0 := ofString "mqr0"
def mU := ofString "mu"
def mV := ofString "mv"
def mR := ofString "mr"
def mC := ofString "mc"
def mA0 := ofString "ma0"
def mA1 := ofString "ma1"
def mB0 := ofString "mb0"
def mB1 := ofString "mb1"
def mP00 := ofString "mp00"
def mP01 := ofString "mp01"
def mP10 := ofString "mp10"
def mP11 := ofString "mp11"
def mMd := ofString "mmd"
def mM1 := ofString "mm1"
def mLo1 := ofString "mlo1"
def mC1 := ofString "mc1"
def mHi1 := ofString "mhi1"
def mLo2 := ofString "mlo2"
def mC2 := ofString "mc2"
def mLo3 := ofString "mlo3"
def mC3 := ofString "mc3"
def mHi3 := ofString "mhi3"
def mK := ofString "mk"
def mL := ofString "ml"

@[simp] theorem mX_ne_mY : mX ≠ mY := by decide
@[simp] theorem mX_ne_mLa : mX ≠ mLa := by decide
@[simp] theorem mX_ne_mLb : mX ≠ mLb := by decide
@[simp] theorem mX_ne_mN : mX ≠ mN := by decide
@[simp] theorem mX_ne_mO : mX ≠ mO := by decide
@[simp] theorem mX_ne_mQz : mX ≠ mQz := by decide
@[simp] theorem mX_ne_mZi : mX ≠ mZi := by decide
@[simp] theorem mX_ne_mI : mX ≠ mI := by decide
@[simp] theorem mX_ne_mJ : mX ≠ mJ := by decide
@[simp] theorem mX_ne_mQa : mX ≠ mQa := by decide
@[simp] theorem mX_ne_mQb : mX ≠ mQb := by decide
@[simp] theorem mX_ne_mQr : mX ≠ mQr := by decide
@[simp] theorem mX_ne_mQr0 : mX ≠ mQr0 := by decide
@[simp] theorem mX_ne_mU : mX ≠ mU := by decide
@[simp] theorem mX_ne_mV : mX ≠ mV := by decide
@[simp] theorem mX_ne_mR : mX ≠ mR := by decide
@[simp] theorem mX_ne_mC : mX ≠ mC := by decide
@[simp] theorem mX_ne_mA0 : mX ≠ mA0 := by decide
@[simp] theorem mX_ne_mA1 : mX ≠ mA1 := by decide
@[simp] theorem mX_ne_mB0 : mX ≠ mB0 := by decide
@[simp] theorem mX_ne_mB1 : mX ≠ mB1 := by decide
@[simp] theorem mX_ne_mP00 : mX ≠ mP00 := by decide
@[simp] theorem mX_ne_mP01 : mX ≠ mP01 := by decide
@[simp] theorem mX_ne_mP10 : mX ≠ mP10 := by decide
@[simp] theorem mX_ne_mP11 : mX ≠ mP11 := by decide
@[simp] theorem mX_ne_mMd : mX ≠ mMd := by decide
@[simp] theorem mX_ne_mM1 : mX ≠ mM1 := by decide
@[simp] theorem mX_ne_mLo1 : mX ≠ mLo1 := by decide
@[simp] theorem mX_ne_mC1 : mX ≠ mC1 := by decide
@[simp] theorem mX_ne_mHi1 : mX ≠ mHi1 := by decide
@[simp] theorem mX_ne_mLo2 : mX ≠ mLo2 := by decide
@[simp] theorem mX_ne_mC2 : mX ≠ mC2 := by decide
@[simp] theorem mX_ne_mLo3 : mX ≠ mLo3 := by decide
@[simp] theorem mX_ne_mC3 : mX ≠ mC3 := by decide
@[simp] theorem mX_ne_mHi3 : mX ≠ mHi3 := by decide
@[simp] theorem mX_ne_mK : mX ≠ mK := by decide
@[simp] theorem mX_ne_mL : mX ≠ mL := by decide
@[simp] theorem mY_ne_mX : mY ≠ mX := by decide
@[simp] theorem mY_ne_mLa : mY ≠ mLa := by decide
@[simp] theorem mY_ne_mLb : mY ≠ mLb := by decide
@[simp] theorem mY_ne_mN : mY ≠ mN := by decide
@[simp] theorem mY_ne_mO : mY ≠ mO := by decide
@[simp] theorem mY_ne_mQz : mY ≠ mQz := by decide
@[simp] theorem mY_ne_mZi : mY ≠ mZi := by decide
@[simp] theorem mY_ne_mI : mY ≠ mI := by decide
@[simp] theorem mY_ne_mJ : mY ≠ mJ := by decide
@[simp] theorem mY_ne_mQa : mY ≠ mQa := by decide
@[simp] theorem mY_ne_mQb : mY ≠ mQb := by decide
@[simp] theorem mY_ne_mQr : mY ≠ mQr := by decide
@[simp] theorem mY_ne_mQr0 : mY ≠ mQr0 := by decide
@[simp] theorem mY_ne_mU : mY ≠ mU := by decide
@[simp] theorem mY_ne_mV : mY ≠ mV := by decide
@[simp] theorem mY_ne_mR : mY ≠ mR := by decide
@[simp] theorem mY_ne_mC : mY ≠ mC := by decide
@[simp] theorem mY_ne_mA0 : mY ≠ mA0 := by decide
@[simp] theorem mY_ne_mA1 : mY ≠ mA1 := by decide
@[simp] theorem mY_ne_mB0 : mY ≠ mB0 := by decide
@[simp] theorem mY_ne_mB1 : mY ≠ mB1 := by decide
@[simp] theorem mY_ne_mP00 : mY ≠ mP00 := by decide
@[simp] theorem mY_ne_mP01 : mY ≠ mP01 := by decide
@[simp] theorem mY_ne_mP10 : mY ≠ mP10 := by decide
@[simp] theorem mY_ne_mP11 : mY ≠ mP11 := by decide
@[simp] theorem mY_ne_mMd : mY ≠ mMd := by decide
@[simp] theorem mY_ne_mM1 : mY ≠ mM1 := by decide
@[simp] theorem mY_ne_mLo1 : mY ≠ mLo1 := by decide
@[simp] theorem mY_ne_mC1 : mY ≠ mC1 := by decide
@[simp] theorem mY_ne_mHi1 : mY ≠ mHi1 := by decide
@[simp] theorem mY_ne_mLo2 : mY ≠ mLo2 := by decide
@[simp] theorem mY_ne_mC2 : mY ≠ mC2 := by decide
@[simp] theorem mY_ne_mLo3 : mY ≠ mLo3 := by decide
@[simp] theorem mY_ne_mC3 : mY ≠ mC3 := by decide
@[simp] theorem mY_ne_mHi3 : mY ≠ mHi3 := by decide
@[simp] theorem mY_ne_mK : mY ≠ mK := by decide
@[simp] theorem mY_ne_mL : mY ≠ mL := by decide
@[simp] theorem mLa_ne_mX : mLa ≠ mX := by decide
@[simp] theorem mLa_ne_mY : mLa ≠ mY := by decide
@[simp] theorem mLa_ne_mLb : mLa ≠ mLb := by decide
@[simp] theorem mLa_ne_mN : mLa ≠ mN := by decide
@[simp] theorem mLa_ne_mO : mLa ≠ mO := by decide
@[simp] theorem mLa_ne_mQz : mLa ≠ mQz := by decide
@[simp] theorem mLa_ne_mZi : mLa ≠ mZi := by decide
@[simp] theorem mLa_ne_mI : mLa ≠ mI := by decide
@[simp] theorem mLa_ne_mJ : mLa ≠ mJ := by decide
@[simp] theorem mLa_ne_mQa : mLa ≠ mQa := by decide
@[simp] theorem mLa_ne_mQb : mLa ≠ mQb := by decide
@[simp] theorem mLa_ne_mQr : mLa ≠ mQr := by decide
@[simp] theorem mLa_ne_mQr0 : mLa ≠ mQr0 := by decide
@[simp] theorem mLa_ne_mU : mLa ≠ mU := by decide
@[simp] theorem mLa_ne_mV : mLa ≠ mV := by decide
@[simp] theorem mLa_ne_mR : mLa ≠ mR := by decide
@[simp] theorem mLa_ne_mC : mLa ≠ mC := by decide
@[simp] theorem mLa_ne_mA0 : mLa ≠ mA0 := by decide
@[simp] theorem mLa_ne_mA1 : mLa ≠ mA1 := by decide
@[simp] theorem mLa_ne_mB0 : mLa ≠ mB0 := by decide
@[simp] theorem mLa_ne_mB1 : mLa ≠ mB1 := by decide
@[simp] theorem mLa_ne_mP00 : mLa ≠ mP00 := by decide
@[simp] theorem mLa_ne_mP01 : mLa ≠ mP01 := by decide
@[simp] theorem mLa_ne_mP10 : mLa ≠ mP10 := by decide
@[simp] theorem mLa_ne_mP11 : mLa ≠ mP11 := by decide
@[simp] theorem mLa_ne_mMd : mLa ≠ mMd := by decide
@[simp] theorem mLa_ne_mM1 : mLa ≠ mM1 := by decide
@[simp] theorem mLa_ne_mLo1 : mLa ≠ mLo1 := by decide
@[simp] theorem mLa_ne_mC1 : mLa ≠ mC1 := by decide
@[simp] theorem mLa_ne_mHi1 : mLa ≠ mHi1 := by decide
@[simp] theorem mLa_ne_mLo2 : mLa ≠ mLo2 := by decide
@[simp] theorem mLa_ne_mC2 : mLa ≠ mC2 := by decide
@[simp] theorem mLa_ne_mLo3 : mLa ≠ mLo3 := by decide
@[simp] theorem mLa_ne_mC3 : mLa ≠ mC3 := by decide
@[simp] theorem mLa_ne_mHi3 : mLa ≠ mHi3 := by decide
@[simp] theorem mLa_ne_mK : mLa ≠ mK := by decide
@[simp] theorem mLa_ne_mL : mLa ≠ mL := by decide
@[simp] theorem mLb_ne_mX : mLb ≠ mX := by decide
@[simp] theorem mLb_ne_mY : mLb ≠ mY := by decide
@[simp] theorem mLb_ne_mLa : mLb ≠ mLa := by decide
@[simp] theorem mLb_ne_mN : mLb ≠ mN := by decide
@[simp] theorem mLb_ne_mO : mLb ≠ mO := by decide
@[simp] theorem mLb_ne_mQz : mLb ≠ mQz := by decide
@[simp] theorem mLb_ne_mZi : mLb ≠ mZi := by decide
@[simp] theorem mLb_ne_mI : mLb ≠ mI := by decide
@[simp] theorem mLb_ne_mJ : mLb ≠ mJ := by decide
@[simp] theorem mLb_ne_mQa : mLb ≠ mQa := by decide
@[simp] theorem mLb_ne_mQb : mLb ≠ mQb := by decide
@[simp] theorem mLb_ne_mQr : mLb ≠ mQr := by decide
@[simp] theorem mLb_ne_mQr0 : mLb ≠ mQr0 := by decide
@[simp] theorem mLb_ne_mU : mLb ≠ mU := by decide
@[simp] theorem mLb_ne_mV : mLb ≠ mV := by decide
@[simp] theorem mLb_ne_mR : mLb ≠ mR := by decide
@[simp] theorem mLb_ne_mC : mLb ≠ mC := by decide
@[simp] theorem mLb_ne_mA0 : mLb ≠ mA0 := by decide
@[simp] theorem mLb_ne_mA1 : mLb ≠ mA1 := by decide
@[simp] theorem mLb_ne_mB0 : mLb ≠ mB0 := by decide
@[simp] theorem mLb_ne_mB1 : mLb ≠ mB1 := by decide
@[simp] theorem mLb_ne_mP00 : mLb ≠ mP00 := by decide
@[simp] theorem mLb_ne_mP01 : mLb ≠ mP01 := by decide
@[simp] theorem mLb_ne_mP10 : mLb ≠ mP10 := by decide
@[simp] theorem mLb_ne_mP11 : mLb ≠ mP11 := by decide
@[simp] theorem mLb_ne_mMd : mLb ≠ mMd := by decide
@[simp] theorem mLb_ne_mM1 : mLb ≠ mM1 := by decide
@[simp] theorem mLb_ne_mLo1 : mLb ≠ mLo1 := by decide
@[simp] theorem mLb_ne_mC1 : mLb ≠ mC1 := by decide
@[simp] theorem mLb_ne_mHi1 : mLb ≠ mHi1 := by decide
@[simp] theorem mLb_ne_mLo2 : mLb ≠ mLo2 := by decide
@[simp] theorem mLb_ne_mC2 : mLb ≠ mC2 := by decide
@[simp] theorem mLb_ne_mLo3 : mLb ≠ mLo3 := by decide
@[simp] theorem mLb_ne_mC3 : mLb ≠ mC3 := by decide
@[simp] theorem mLb_ne_mHi3 : mLb ≠ mHi3 := by decide
@[simp] theorem mLb_ne_mK : mLb ≠ mK := by decide
@[simp] theorem mLb_ne_mL : mLb ≠ mL := by decide
@[simp] theorem mN_ne_mX : mN ≠ mX := by decide
@[simp] theorem mN_ne_mY : mN ≠ mY := by decide
@[simp] theorem mN_ne_mLa : mN ≠ mLa := by decide
@[simp] theorem mN_ne_mLb : mN ≠ mLb := by decide
@[simp] theorem mN_ne_mO : mN ≠ mO := by decide
@[simp] theorem mN_ne_mQz : mN ≠ mQz := by decide
@[simp] theorem mN_ne_mZi : mN ≠ mZi := by decide
@[simp] theorem mN_ne_mI : mN ≠ mI := by decide
@[simp] theorem mN_ne_mJ : mN ≠ mJ := by decide
@[simp] theorem mN_ne_mQa : mN ≠ mQa := by decide
@[simp] theorem mN_ne_mQb : mN ≠ mQb := by decide
@[simp] theorem mN_ne_mQr : mN ≠ mQr := by decide
@[simp] theorem mN_ne_mQr0 : mN ≠ mQr0 := by decide
@[simp] theorem mN_ne_mU : mN ≠ mU := by decide
@[simp] theorem mN_ne_mV : mN ≠ mV := by decide
@[simp] theorem mN_ne_mR : mN ≠ mR := by decide
@[simp] theorem mN_ne_mC : mN ≠ mC := by decide
@[simp] theorem mN_ne_mA0 : mN ≠ mA0 := by decide
@[simp] theorem mN_ne_mA1 : mN ≠ mA1 := by decide
@[simp] theorem mN_ne_mB0 : mN ≠ mB0 := by decide
@[simp] theorem mN_ne_mB1 : mN ≠ mB1 := by decide
@[simp] theorem mN_ne_mP00 : mN ≠ mP00 := by decide
@[simp] theorem mN_ne_mP01 : mN ≠ mP01 := by decide
@[simp] theorem mN_ne_mP10 : mN ≠ mP10 := by decide
@[simp] theorem mN_ne_mP11 : mN ≠ mP11 := by decide
@[simp] theorem mN_ne_mMd : mN ≠ mMd := by decide
@[simp] theorem mN_ne_mM1 : mN ≠ mM1 := by decide
@[simp] theorem mN_ne_mLo1 : mN ≠ mLo1 := by decide
@[simp] theorem mN_ne_mC1 : mN ≠ mC1 := by decide
@[simp] theorem mN_ne_mHi1 : mN ≠ mHi1 := by decide
@[simp] theorem mN_ne_mLo2 : mN ≠ mLo2 := by decide
@[simp] theorem mN_ne_mC2 : mN ≠ mC2 := by decide
@[simp] theorem mN_ne_mLo3 : mN ≠ mLo3 := by decide
@[simp] theorem mN_ne_mC3 : mN ≠ mC3 := by decide
@[simp] theorem mN_ne_mHi3 : mN ≠ mHi3 := by decide
@[simp] theorem mN_ne_mK : mN ≠ mK := by decide
@[simp] theorem mN_ne_mL : mN ≠ mL := by decide
@[simp] theorem mO_ne_mX : mO ≠ mX := by decide
@[simp] theorem mO_ne_mY : mO ≠ mY := by decide
@[simp] theorem mO_ne_mLa : mO ≠ mLa := by decide
@[simp] theorem mO_ne_mLb : mO ≠ mLb := by decide
@[simp] theorem mO_ne_mN : mO ≠ mN := by decide
@[simp] theorem mO_ne_mQz : mO ≠ mQz := by decide
@[simp] theorem mO_ne_mZi : mO ≠ mZi := by decide
@[simp] theorem mO_ne_mI : mO ≠ mI := by decide
@[simp] theorem mO_ne_mJ : mO ≠ mJ := by decide
@[simp] theorem mO_ne_mQa : mO ≠ mQa := by decide
@[simp] theorem mO_ne_mQb : mO ≠ mQb := by decide
@[simp] theorem mO_ne_mQr : mO ≠ mQr := by decide
@[simp] theorem mO_ne_mQr0 : mO ≠ mQr0 := by decide
@[simp] theorem mO_ne_mU : mO ≠ mU := by decide
@[simp] theorem mO_ne_mV : mO ≠ mV := by decide
@[simp] theorem mO_ne_mR : mO ≠ mR := by decide
@[simp] theorem mO_ne_mC : mO ≠ mC := by decide
@[simp] theorem mO_ne_mA0 : mO ≠ mA0 := by decide
@[simp] theorem mO_ne_mA1 : mO ≠ mA1 := by decide
@[simp] theorem mO_ne_mB0 : mO ≠ mB0 := by decide
@[simp] theorem mO_ne_mB1 : mO ≠ mB1 := by decide
@[simp] theorem mO_ne_mP00 : mO ≠ mP00 := by decide
@[simp] theorem mO_ne_mP01 : mO ≠ mP01 := by decide
@[simp] theorem mO_ne_mP10 : mO ≠ mP10 := by decide
@[simp] theorem mO_ne_mP11 : mO ≠ mP11 := by decide
@[simp] theorem mO_ne_mMd : mO ≠ mMd := by decide
@[simp] theorem mO_ne_mM1 : mO ≠ mM1 := by decide
@[simp] theorem mO_ne_mLo1 : mO ≠ mLo1 := by decide
@[simp] theorem mO_ne_mC1 : mO ≠ mC1 := by decide
@[simp] theorem mO_ne_mHi1 : mO ≠ mHi1 := by decide
@[simp] theorem mO_ne_mLo2 : mO ≠ mLo2 := by decide
@[simp] theorem mO_ne_mC2 : mO ≠ mC2 := by decide
@[simp] theorem mO_ne_mLo3 : mO ≠ mLo3 := by decide
@[simp] theorem mO_ne_mC3 : mO ≠ mC3 := by decide
@[simp] theorem mO_ne_mHi3 : mO ≠ mHi3 := by decide
@[simp] theorem mO_ne_mK : mO ≠ mK := by decide
@[simp] theorem mO_ne_mL : mO ≠ mL := by decide
@[simp] theorem mQz_ne_mX : mQz ≠ mX := by decide
@[simp] theorem mQz_ne_mY : mQz ≠ mY := by decide
@[simp] theorem mQz_ne_mLa : mQz ≠ mLa := by decide
@[simp] theorem mQz_ne_mLb : mQz ≠ mLb := by decide
@[simp] theorem mQz_ne_mN : mQz ≠ mN := by decide
@[simp] theorem mQz_ne_mO : mQz ≠ mO := by decide
@[simp] theorem mQz_ne_mZi : mQz ≠ mZi := by decide
@[simp] theorem mQz_ne_mI : mQz ≠ mI := by decide
@[simp] theorem mQz_ne_mJ : mQz ≠ mJ := by decide
@[simp] theorem mQz_ne_mQa : mQz ≠ mQa := by decide
@[simp] theorem mQz_ne_mQb : mQz ≠ mQb := by decide
@[simp] theorem mQz_ne_mQr : mQz ≠ mQr := by decide
@[simp] theorem mQz_ne_mQr0 : mQz ≠ mQr0 := by decide
@[simp] theorem mQz_ne_mU : mQz ≠ mU := by decide
@[simp] theorem mQz_ne_mV : mQz ≠ mV := by decide
@[simp] theorem mQz_ne_mR : mQz ≠ mR := by decide
@[simp] theorem mQz_ne_mC : mQz ≠ mC := by decide
@[simp] theorem mQz_ne_mA0 : mQz ≠ mA0 := by decide
@[simp] theorem mQz_ne_mA1 : mQz ≠ mA1 := by decide
@[simp] theorem mQz_ne_mB0 : mQz ≠ mB0 := by decide
@[simp] theorem mQz_ne_mB1 : mQz ≠ mB1 := by decide
@[simp] theorem mQz_ne_mP00 : mQz ≠ mP00 := by decide
@[simp] theorem mQz_ne_mP01 : mQz ≠ mP01 := by decide
@[simp] theorem mQz_ne_mP10 : mQz ≠ mP10 := by decide
@[simp] theorem mQz_ne_mP11 : mQz ≠ mP11 := by decide
@[simp] theorem mQz_ne_mMd : mQz ≠ mMd := by decide
@[simp] theorem mQz_ne_mM1 : mQz ≠ mM1 := by decide
@[simp] theorem mQz_ne_mLo1 : mQz ≠ mLo1 := by decide
@[simp] theorem mQz_ne_mC1 : mQz ≠ mC1 := by decide
@[simp] theorem mQz_ne_mHi1 : mQz ≠ mHi1 := by decide
@[simp] theorem mQz_ne_mLo2 : mQz ≠ mLo2 := by decide
@[simp] theorem mQz_ne_mC2 : mQz ≠ mC2 := by decide
@[simp] theorem mQz_ne_mLo3 : mQz ≠ mLo3 := by decide
@[simp] theorem mQz_ne_mC3 : mQz ≠ mC3 := by decide
@[simp] theorem mQz_ne_mHi3 : mQz ≠ mHi3 := by decide
@[simp] theorem mQz_ne_mK : mQz ≠ mK := by decide
@[simp] theorem mQz_ne_mL : mQz ≠ mL := by decide
@[simp] theorem mZi_ne_mX : mZi ≠ mX := by decide
@[simp] theorem mZi_ne_mY : mZi ≠ mY := by decide
@[simp] theorem mZi_ne_mLa : mZi ≠ mLa := by decide
@[simp] theorem mZi_ne_mLb : mZi ≠ mLb := by decide
@[simp] theorem mZi_ne_mN : mZi ≠ mN := by decide
@[simp] theorem mZi_ne_mO : mZi ≠ mO := by decide
@[simp] theorem mZi_ne_mQz : mZi ≠ mQz := by decide
@[simp] theorem mZi_ne_mI : mZi ≠ mI := by decide
@[simp] theorem mZi_ne_mJ : mZi ≠ mJ := by decide
@[simp] theorem mZi_ne_mQa : mZi ≠ mQa := by decide
@[simp] theorem mZi_ne_mQb : mZi ≠ mQb := by decide
@[simp] theorem mZi_ne_mQr : mZi ≠ mQr := by decide
@[simp] theorem mZi_ne_mQr0 : mZi ≠ mQr0 := by decide
@[simp] theorem mZi_ne_mU : mZi ≠ mU := by decide
@[simp] theorem mZi_ne_mV : mZi ≠ mV := by decide
@[simp] theorem mZi_ne_mR : mZi ≠ mR := by decide
@[simp] theorem mZi_ne_mC : mZi ≠ mC := by decide
@[simp] theorem mZi_ne_mA0 : mZi ≠ mA0 := by decide
@[simp] theorem mZi_ne_mA1 : mZi ≠ mA1 := by decide
@[simp] theorem mZi_ne_mB0 : mZi ≠ mB0 := by decide
@[simp] theorem mZi_ne_mB1 : mZi ≠ mB1 := by decide
@[simp] theorem mZi_ne_mP00 : mZi ≠ mP00 := by decide
@[simp] theorem mZi_ne_mP01 : mZi ≠ mP01 := by decide
@[simp] theorem mZi_ne_mP10 : mZi ≠ mP10 := by decide
@[simp] theorem mZi_ne_mP11 : mZi ≠ mP11 := by decide
@[simp] theorem mZi_ne_mMd : mZi ≠ mMd := by decide
@[simp] theorem mZi_ne_mM1 : mZi ≠ mM1 := by decide
@[simp] theorem mZi_ne_mLo1 : mZi ≠ mLo1 := by decide
@[simp] theorem mZi_ne_mC1 : mZi ≠ mC1 := by decide
@[simp] theorem mZi_ne_mHi1 : mZi ≠ mHi1 := by decide
@[simp] theorem mZi_ne_mLo2 : mZi ≠ mLo2 := by decide
@[simp] theorem mZi_ne_mC2 : mZi ≠ mC2 := by decide
@[simp] theorem mZi_ne_mLo3 : mZi ≠ mLo3 := by decide
@[simp] theorem mZi_ne_mC3 : mZi ≠ mC3 := by decide
@[simp] theorem mZi_ne_mHi3 : mZi ≠ mHi3 := by decide
@[simp] theorem mZi_ne_mK : mZi ≠ mK := by decide
@[simp] theorem mZi_ne_mL : mZi ≠ mL := by decide
@[simp] theorem mI_ne_mX : mI ≠ mX := by decide
@[simp] theorem mI_ne_mY : mI ≠ mY := by decide
@[simp] theorem mI_ne_mLa : mI ≠ mLa := by decide
@[simp] theorem mI_ne_mLb : mI ≠ mLb := by decide
@[simp] theorem mI_ne_mN : mI ≠ mN := by decide
@[simp] theorem mI_ne_mO : mI ≠ mO := by decide
@[simp] theorem mI_ne_mQz : mI ≠ mQz := by decide
@[simp] theorem mI_ne_mZi : mI ≠ mZi := by decide
@[simp] theorem mI_ne_mJ : mI ≠ mJ := by decide
@[simp] theorem mI_ne_mQa : mI ≠ mQa := by decide
@[simp] theorem mI_ne_mQb : mI ≠ mQb := by decide
@[simp] theorem mI_ne_mQr : mI ≠ mQr := by decide
@[simp] theorem mI_ne_mQr0 : mI ≠ mQr0 := by decide
@[simp] theorem mI_ne_mU : mI ≠ mU := by decide
@[simp] theorem mI_ne_mV : mI ≠ mV := by decide
@[simp] theorem mI_ne_mR : mI ≠ mR := by decide
@[simp] theorem mI_ne_mC : mI ≠ mC := by decide
@[simp] theorem mI_ne_mA0 : mI ≠ mA0 := by decide
@[simp] theorem mI_ne_mA1 : mI ≠ mA1 := by decide
@[simp] theorem mI_ne_mB0 : mI ≠ mB0 := by decide
@[simp] theorem mI_ne_mB1 : mI ≠ mB1 := by decide
@[simp] theorem mI_ne_mP00 : mI ≠ mP00 := by decide
@[simp] theorem mI_ne_mP01 : mI ≠ mP01 := by decide
@[simp] theorem mI_ne_mP10 : mI ≠ mP10 := by decide
@[simp] theorem mI_ne_mP11 : mI ≠ mP11 := by decide
@[simp] theorem mI_ne_mMd : mI ≠ mMd := by decide
@[simp] theorem mI_ne_mM1 : mI ≠ mM1 := by decide
@[simp] theorem mI_ne_mLo1 : mI ≠ mLo1 := by decide
@[simp] theorem mI_ne_mC1 : mI ≠ mC1 := by decide
@[simp] theorem mI_ne_mHi1 : mI ≠ mHi1 := by decide
@[simp] theorem mI_ne_mLo2 : mI ≠ mLo2 := by decide
@[simp] theorem mI_ne_mC2 : mI ≠ mC2 := by decide
@[simp] theorem mI_ne_mLo3 : mI ≠ mLo3 := by decide
@[simp] theorem mI_ne_mC3 : mI ≠ mC3 := by decide
@[simp] theorem mI_ne_mHi3 : mI ≠ mHi3 := by decide
@[simp] theorem mI_ne_mK : mI ≠ mK := by decide
@[simp] theorem mI_ne_mL : mI ≠ mL := by decide
@[simp] theorem mJ_ne_mX : mJ ≠ mX := by decide
@[simp] theorem mJ_ne_mY : mJ ≠ mY := by decide
@[simp] theorem mJ_ne_mLa : mJ ≠ mLa := by decide
@[simp] theorem mJ_ne_mLb : mJ ≠ mLb := by decide
@[simp] theorem mJ_ne_mN : mJ ≠ mN := by decide
@[simp] theorem mJ_ne_mO : mJ ≠ mO := by decide
@[simp] theorem mJ_ne_mQz : mJ ≠ mQz := by decide
@[simp] theorem mJ_ne_mZi : mJ ≠ mZi := by decide
@[simp] theorem mJ_ne_mI : mJ ≠ mI := by decide
@[simp] theorem mJ_ne_mQa : mJ ≠ mQa := by decide
@[simp] theorem mJ_ne_mQb : mJ ≠ mQb := by decide
@[simp] theorem mJ_ne_mQr : mJ ≠ mQr := by decide
@[simp] theorem mJ_ne_mQr0 : mJ ≠ mQr0 := by decide
@[simp] theorem mJ_ne_mU : mJ ≠ mU := by decide
@[simp] theorem mJ_ne_mV : mJ ≠ mV := by decide
@[simp] theorem mJ_ne_mR : mJ ≠ mR := by decide
@[simp] theorem mJ_ne_mC : mJ ≠ mC := by decide
@[simp] theorem mJ_ne_mA0 : mJ ≠ mA0 := by decide
@[simp] theorem mJ_ne_mA1 : mJ ≠ mA1 := by decide
@[simp] theorem mJ_ne_mB0 : mJ ≠ mB0 := by decide
@[simp] theorem mJ_ne_mB1 : mJ ≠ mB1 := by decide
@[simp] theorem mJ_ne_mP00 : mJ ≠ mP00 := by decide
@[simp] theorem mJ_ne_mP01 : mJ ≠ mP01 := by decide
@[simp] theorem mJ_ne_mP10 : mJ ≠ mP10 := by decide
@[simp] theorem mJ_ne_mP11 : mJ ≠ mP11 := by decide
@[simp] theorem mJ_ne_mMd : mJ ≠ mMd := by decide
@[simp] theorem mJ_ne_mM1 : mJ ≠ mM1 := by decide
@[simp] theorem mJ_ne_mLo1 : mJ ≠ mLo1 := by decide
@[simp] theorem mJ_ne_mC1 : mJ ≠ mC1 := by decide
@[simp] theorem mJ_ne_mHi1 : mJ ≠ mHi1 := by decide
@[simp] theorem mJ_ne_mLo2 : mJ ≠ mLo2 := by decide
@[simp] theorem mJ_ne_mC2 : mJ ≠ mC2 := by decide
@[simp] theorem mJ_ne_mLo3 : mJ ≠ mLo3 := by decide
@[simp] theorem mJ_ne_mC3 : mJ ≠ mC3 := by decide
@[simp] theorem mJ_ne_mHi3 : mJ ≠ mHi3 := by decide
@[simp] theorem mJ_ne_mK : mJ ≠ mK := by decide
@[simp] theorem mJ_ne_mL : mJ ≠ mL := by decide
@[simp] theorem mQa_ne_mX : mQa ≠ mX := by decide
@[simp] theorem mQa_ne_mY : mQa ≠ mY := by decide
@[simp] theorem mQa_ne_mLa : mQa ≠ mLa := by decide
@[simp] theorem mQa_ne_mLb : mQa ≠ mLb := by decide
@[simp] theorem mQa_ne_mN : mQa ≠ mN := by decide
@[simp] theorem mQa_ne_mO : mQa ≠ mO := by decide
@[simp] theorem mQa_ne_mQz : mQa ≠ mQz := by decide
@[simp] theorem mQa_ne_mZi : mQa ≠ mZi := by decide
@[simp] theorem mQa_ne_mI : mQa ≠ mI := by decide
@[simp] theorem mQa_ne_mJ : mQa ≠ mJ := by decide
@[simp] theorem mQa_ne_mQb : mQa ≠ mQb := by decide
@[simp] theorem mQa_ne_mQr : mQa ≠ mQr := by decide
@[simp] theorem mQa_ne_mQr0 : mQa ≠ mQr0 := by decide
@[simp] theorem mQa_ne_mU : mQa ≠ mU := by decide
@[simp] theorem mQa_ne_mV : mQa ≠ mV := by decide
@[simp] theorem mQa_ne_mR : mQa ≠ mR := by decide
@[simp] theorem mQa_ne_mC : mQa ≠ mC := by decide
@[simp] theorem mQa_ne_mA0 : mQa ≠ mA0 := by decide
@[simp] theorem mQa_ne_mA1 : mQa ≠ mA1 := by decide
@[simp] theorem mQa_ne_mB0 : mQa ≠ mB0 := by decide
@[simp] theorem mQa_ne_mB1 : mQa ≠ mB1 := by decide
@[simp] theorem mQa_ne_mP00 : mQa ≠ mP00 := by decide
@[simp] theorem mQa_ne_mP01 : mQa ≠ mP01 := by decide
@[simp] theorem mQa_ne_mP10 : mQa ≠ mP10 := by decide
@[simp] theorem mQa_ne_mP11 : mQa ≠ mP11 := by decide
@[simp] theorem mQa_ne_mMd : mQa ≠ mMd := by decide
@[simp] theorem mQa_ne_mM1 : mQa ≠ mM1 := by decide
@[simp] theorem mQa_ne_mLo1 : mQa ≠ mLo1 := by decide
@[simp] theorem mQa_ne_mC1 : mQa ≠ mC1 := by decide
@[simp] theorem mQa_ne_mHi1 : mQa ≠ mHi1 := by decide
@[simp] theorem mQa_ne_mLo2 : mQa ≠ mLo2 := by decide
@[simp] theorem mQa_ne_mC2 : mQa ≠ mC2 := by decide
@[simp] theorem mQa_ne_mLo3 : mQa ≠ mLo3 := by decide
@[simp] theorem mQa_ne_mC3 : mQa ≠ mC3 := by decide
@[simp] theorem mQa_ne_mHi3 : mQa ≠ mHi3 := by decide
@[simp] theorem mQa_ne_mK : mQa ≠ mK := by decide
@[simp] theorem mQa_ne_mL : mQa ≠ mL := by decide
@[simp] theorem mQb_ne_mX : mQb ≠ mX := by decide
@[simp] theorem mQb_ne_mY : mQb ≠ mY := by decide
@[simp] theorem mQb_ne_mLa : mQb ≠ mLa := by decide
@[simp] theorem mQb_ne_mLb : mQb ≠ mLb := by decide
@[simp] theorem mQb_ne_mN : mQb ≠ mN := by decide
@[simp] theorem mQb_ne_mO : mQb ≠ mO := by decide
@[simp] theorem mQb_ne_mQz : mQb ≠ mQz := by decide
@[simp] theorem mQb_ne_mZi : mQb ≠ mZi := by decide
@[simp] theorem mQb_ne_mI : mQb ≠ mI := by decide
@[simp] theorem mQb_ne_mJ : mQb ≠ mJ := by decide
@[simp] theorem mQb_ne_mQa : mQb ≠ mQa := by decide
@[simp] theorem mQb_ne_mQr : mQb ≠ mQr := by decide
@[simp] theorem mQb_ne_mQr0 : mQb ≠ mQr0 := by decide
@[simp] theorem mQb_ne_mU : mQb ≠ mU := by decide
@[simp] theorem mQb_ne_mV : mQb ≠ mV := by decide
@[simp] theorem mQb_ne_mR : mQb ≠ mR := by decide
@[simp] theorem mQb_ne_mC : mQb ≠ mC := by decide
@[simp] theorem mQb_ne_mA0 : mQb ≠ mA0 := by decide
@[simp] theorem mQb_ne_mA1 : mQb ≠ mA1 := by decide
@[simp] theorem mQb_ne_mB0 : mQb ≠ mB0 := by decide
@[simp] theorem mQb_ne_mB1 : mQb ≠ mB1 := by decide
@[simp] theorem mQb_ne_mP00 : mQb ≠ mP00 := by decide
@[simp] theorem mQb_ne_mP01 : mQb ≠ mP01 := by decide
@[simp] theorem mQb_ne_mP10 : mQb ≠ mP10 := by decide
@[simp] theorem mQb_ne_mP11 : mQb ≠ mP11 := by decide
@[simp] theorem mQb_ne_mMd : mQb ≠ mMd := by decide
@[simp] theorem mQb_ne_mM1 : mQb ≠ mM1 := by decide
@[simp] theorem mQb_ne_mLo1 : mQb ≠ mLo1 := by decide
@[simp] theorem mQb_ne_mC1 : mQb ≠ mC1 := by decide
@[simp] theorem mQb_ne_mHi1 : mQb ≠ mHi1 := by decide
@[simp] theorem mQb_ne_mLo2 : mQb ≠ mLo2 := by decide
@[simp] theorem mQb_ne_mC2 : mQb ≠ mC2 := by decide
@[simp] theorem mQb_ne_mLo3 : mQb ≠ mLo3 := by decide
@[simp] theorem mQb_ne_mC3 : mQb ≠ mC3 := by decide
@[simp] theorem mQb_ne_mHi3 : mQb ≠ mHi3 := by decide
@[simp] theorem mQb_ne_mK : mQb ≠ mK := by decide
@[simp] theorem mQb_ne_mL : mQb ≠ mL := by decide
@[simp] theorem mQr_ne_mX : mQr ≠ mX := by decide
@[simp] theorem mQr_ne_mY : mQr ≠ mY := by decide
@[simp] theorem mQr_ne_mLa : mQr ≠ mLa := by decide
@[simp] theorem mQr_ne_mLb : mQr ≠ mLb := by decide
@[simp] theorem mQr_ne_mN : mQr ≠ mN := by decide
@[simp] theorem mQr_ne_mO : mQr ≠ mO := by decide
@[simp] theorem mQr_ne_mQz : mQr ≠ mQz := by decide
@[simp] theorem mQr_ne_mZi : mQr ≠ mZi := by decide
@[simp] theorem mQr_ne_mI : mQr ≠ mI := by decide
@[simp] theorem mQr_ne_mJ : mQr ≠ mJ := by decide
@[simp] theorem mQr_ne_mQa : mQr ≠ mQa := by decide
@[simp] theorem mQr_ne_mQb : mQr ≠ mQb := by decide
@[simp] theorem mQr_ne_mQr0 : mQr ≠ mQr0 := by decide
@[simp] theorem mQr_ne_mU : mQr ≠ mU := by decide
@[simp] theorem mQr_ne_mV : mQr ≠ mV := by decide
@[simp] theorem mQr_ne_mR : mQr ≠ mR := by decide
@[simp] theorem mQr_ne_mC : mQr ≠ mC := by decide
@[simp] theorem mQr_ne_mA0 : mQr ≠ mA0 := by decide
@[simp] theorem mQr_ne_mA1 : mQr ≠ mA1 := by decide
@[simp] theorem mQr_ne_mB0 : mQr ≠ mB0 := by decide
@[simp] theorem mQr_ne_mB1 : mQr ≠ mB1 := by decide
@[simp] theorem mQr_ne_mP00 : mQr ≠ mP00 := by decide
@[simp] theorem mQr_ne_mP01 : mQr ≠ mP01 := by decide
@[simp] theorem mQr_ne_mP10 : mQr ≠ mP10 := by decide
@[simp] theorem mQr_ne_mP11 : mQr ≠ mP11 := by decide
@[simp] theorem mQr_ne_mMd : mQr ≠ mMd := by decide
@[simp] theorem mQr_ne_mM1 : mQr ≠ mM1 := by decide
@[simp] theorem mQr_ne_mLo1 : mQr ≠ mLo1 := by decide
@[simp] theorem mQr_ne_mC1 : mQr ≠ mC1 := by decide
@[simp] theorem mQr_ne_mHi1 : mQr ≠ mHi1 := by decide
@[simp] theorem mQr_ne_mLo2 : mQr ≠ mLo2 := by decide
@[simp] theorem mQr_ne_mC2 : mQr ≠ mC2 := by decide
@[simp] theorem mQr_ne_mLo3 : mQr ≠ mLo3 := by decide
@[simp] theorem mQr_ne_mC3 : mQr ≠ mC3 := by decide
@[simp] theorem mQr_ne_mHi3 : mQr ≠ mHi3 := by decide
@[simp] theorem mQr_ne_mK : mQr ≠ mK := by decide
@[simp] theorem mQr_ne_mL : mQr ≠ mL := by decide
@[simp] theorem mQr0_ne_mX : mQr0 ≠ mX := by decide
@[simp] theorem mQr0_ne_mY : mQr0 ≠ mY := by decide
@[simp] theorem mQr0_ne_mLa : mQr0 ≠ mLa := by decide
@[simp] theorem mQr0_ne_mLb : mQr0 ≠ mLb := by decide
@[simp] theorem mQr0_ne_mN : mQr0 ≠ mN := by decide
@[simp] theorem mQr0_ne_mO : mQr0 ≠ mO := by decide
@[simp] theorem mQr0_ne_mQz : mQr0 ≠ mQz := by decide
@[simp] theorem mQr0_ne_mZi : mQr0 ≠ mZi := by decide
@[simp] theorem mQr0_ne_mI : mQr0 ≠ mI := by decide
@[simp] theorem mQr0_ne_mJ : mQr0 ≠ mJ := by decide
@[simp] theorem mQr0_ne_mQa : mQr0 ≠ mQa := by decide
@[simp] theorem mQr0_ne_mQb : mQr0 ≠ mQb := by decide
@[simp] theorem mQr0_ne_mQr : mQr0 ≠ mQr := by decide
@[simp] theorem mQr0_ne_mU : mQr0 ≠ mU := by decide
@[simp] theorem mQr0_ne_mV : mQr0 ≠ mV := by decide
@[simp] theorem mQr0_ne_mR : mQr0 ≠ mR := by decide
@[simp] theorem mQr0_ne_mC : mQr0 ≠ mC := by decide
@[simp] theorem mQr0_ne_mA0 : mQr0 ≠ mA0 := by decide
@[simp] theorem mQr0_ne_mA1 : mQr0 ≠ mA1 := by decide
@[simp] theorem mQr0_ne_mB0 : mQr0 ≠ mB0 := by decide
@[simp] theorem mQr0_ne_mB1 : mQr0 ≠ mB1 := by decide
@[simp] theorem mQr0_ne_mP00 : mQr0 ≠ mP00 := by decide
@[simp] theorem mQr0_ne_mP01 : mQr0 ≠ mP01 := by decide
@[simp] theorem mQr0_ne_mP10 : mQr0 ≠ mP10 := by decide
@[simp] theorem mQr0_ne_mP11 : mQr0 ≠ mP11 := by decide
@[simp] theorem mQr0_ne_mMd : mQr0 ≠ mMd := by decide
@[simp] theorem mQr0_ne_mM1 : mQr0 ≠ mM1 := by decide
@[simp] theorem mQr0_ne_mLo1 : mQr0 ≠ mLo1 := by decide
@[simp] theorem mQr0_ne_mC1 : mQr0 ≠ mC1 := by decide
@[simp] theorem mQr0_ne_mHi1 : mQr0 ≠ mHi1 := by decide
@[simp] theorem mQr0_ne_mLo2 : mQr0 ≠ mLo2 := by decide
@[simp] theorem mQr0_ne_mC2 : mQr0 ≠ mC2 := by decide
@[simp] theorem mQr0_ne_mLo3 : mQr0 ≠ mLo3 := by decide
@[simp] theorem mQr0_ne_mC3 : mQr0 ≠ mC3 := by decide
@[simp] theorem mQr0_ne_mHi3 : mQr0 ≠ mHi3 := by decide
@[simp] theorem mQr0_ne_mK : mQr0 ≠ mK := by decide
@[simp] theorem mQr0_ne_mL : mQr0 ≠ mL := by decide
@[simp] theorem mU_ne_mX : mU ≠ mX := by decide
@[simp] theorem mU_ne_mY : mU ≠ mY := by decide
@[simp] theorem mU_ne_mLa : mU ≠ mLa := by decide
@[simp] theorem mU_ne_mLb : mU ≠ mLb := by decide
@[simp] theorem mU_ne_mN : mU ≠ mN := by decide
@[simp] theorem mU_ne_mO : mU ≠ mO := by decide
@[simp] theorem mU_ne_mQz : mU ≠ mQz := by decide
@[simp] theorem mU_ne_mZi : mU ≠ mZi := by decide
@[simp] theorem mU_ne_mI : mU ≠ mI := by decide
@[simp] theorem mU_ne_mJ : mU ≠ mJ := by decide
@[simp] theorem mU_ne_mQa : mU ≠ mQa := by decide
@[simp] theorem mU_ne_mQb : mU ≠ mQb := by decide
@[simp] theorem mU_ne_mQr : mU ≠ mQr := by decide
@[simp] theorem mU_ne_mQr0 : mU ≠ mQr0 := by decide
@[simp] theorem mU_ne_mV : mU ≠ mV := by decide
@[simp] theorem mU_ne_mR : mU ≠ mR := by decide
@[simp] theorem mU_ne_mC : mU ≠ mC := by decide
@[simp] theorem mU_ne_mA0 : mU ≠ mA0 := by decide
@[simp] theorem mU_ne_mA1 : mU ≠ mA1 := by decide
@[simp] theorem mU_ne_mB0 : mU ≠ mB0 := by decide
@[simp] theorem mU_ne_mB1 : mU ≠ mB1 := by decide
@[simp] theorem mU_ne_mP00 : mU ≠ mP00 := by decide
@[simp] theorem mU_ne_mP01 : mU ≠ mP01 := by decide
@[simp] theorem mU_ne_mP10 : mU ≠ mP10 := by decide
@[simp] theorem mU_ne_mP11 : mU ≠ mP11 := by decide
@[simp] theorem mU_ne_mMd : mU ≠ mMd := by decide
@[simp] theorem mU_ne_mM1 : mU ≠ mM1 := by decide
@[simp] theorem mU_ne_mLo1 : mU ≠ mLo1 := by decide
@[simp] theorem mU_ne_mC1 : mU ≠ mC1 := by decide
@[simp] theorem mU_ne_mHi1 : mU ≠ mHi1 := by decide
@[simp] theorem mU_ne_mLo2 : mU ≠ mLo2 := by decide
@[simp] theorem mU_ne_mC2 : mU ≠ mC2 := by decide
@[simp] theorem mU_ne_mLo3 : mU ≠ mLo3 := by decide
@[simp] theorem mU_ne_mC3 : mU ≠ mC3 := by decide
@[simp] theorem mU_ne_mHi3 : mU ≠ mHi3 := by decide
@[simp] theorem mU_ne_mK : mU ≠ mK := by decide
@[simp] theorem mU_ne_mL : mU ≠ mL := by decide
@[simp] theorem mV_ne_mX : mV ≠ mX := by decide
@[simp] theorem mV_ne_mY : mV ≠ mY := by decide
@[simp] theorem mV_ne_mLa : mV ≠ mLa := by decide
@[simp] theorem mV_ne_mLb : mV ≠ mLb := by decide
@[simp] theorem mV_ne_mN : mV ≠ mN := by decide
@[simp] theorem mV_ne_mO : mV ≠ mO := by decide
@[simp] theorem mV_ne_mQz : mV ≠ mQz := by decide
@[simp] theorem mV_ne_mZi : mV ≠ mZi := by decide
@[simp] theorem mV_ne_mI : mV ≠ mI := by decide
@[simp] theorem mV_ne_mJ : mV ≠ mJ := by decide
@[simp] theorem mV_ne_mQa : mV ≠ mQa := by decide
@[simp] theorem mV_ne_mQb : mV ≠ mQb := by decide
@[simp] theorem mV_ne_mQr : mV ≠ mQr := by decide
@[simp] theorem mV_ne_mQr0 : mV ≠ mQr0 := by decide
@[simp] theorem mV_ne_mU : mV ≠ mU := by decide
@[simp] theorem mV_ne_mR : mV ≠ mR := by decide
@[simp] theorem mV_ne_mC : mV ≠ mC := by decide
@[simp] theorem mV_ne_mA0 : mV ≠ mA0 := by decide
@[simp] theorem mV_ne_mA1 : mV ≠ mA1 := by decide
@[simp] theorem mV_ne_mB0 : mV ≠ mB0 := by decide
@[simp] theorem mV_ne_mB1 : mV ≠ mB1 := by decide
@[simp] theorem mV_ne_mP00 : mV ≠ mP00 := by decide
@[simp] theorem mV_ne_mP01 : mV ≠ mP01 := by decide
@[simp] theorem mV_ne_mP10 : mV ≠ mP10 := by decide
@[simp] theorem mV_ne_mP11 : mV ≠ mP11 := by decide
@[simp] theorem mV_ne_mMd : mV ≠ mMd := by decide
@[simp] theorem mV_ne_mM1 : mV ≠ mM1 := by decide
@[simp] theorem mV_ne_mLo1 : mV ≠ mLo1 := by decide
@[simp] theorem mV_ne_mC1 : mV ≠ mC1 := by decide
@[simp] theorem mV_ne_mHi1 : mV ≠ mHi1 := by decide
@[simp] theorem mV_ne_mLo2 : mV ≠ mLo2 := by decide
@[simp] theorem mV_ne_mC2 : mV ≠ mC2 := by decide
@[simp] theorem mV_ne_mLo3 : mV ≠ mLo3 := by decide
@[simp] theorem mV_ne_mC3 : mV ≠ mC3 := by decide
@[simp] theorem mV_ne_mHi3 : mV ≠ mHi3 := by decide
@[simp] theorem mV_ne_mK : mV ≠ mK := by decide
@[simp] theorem mV_ne_mL : mV ≠ mL := by decide
@[simp] theorem mR_ne_mX : mR ≠ mX := by decide
@[simp] theorem mR_ne_mY : mR ≠ mY := by decide
@[simp] theorem mR_ne_mLa : mR ≠ mLa := by decide
@[simp] theorem mR_ne_mLb : mR ≠ mLb := by decide
@[simp] theorem mR_ne_mN : mR ≠ mN := by decide
@[simp] theorem mR_ne_mO : mR ≠ mO := by decide
@[simp] theorem mR_ne_mQz : mR ≠ mQz := by decide
@[simp] theorem mR_ne_mZi : mR ≠ mZi := by decide
@[simp] theorem mR_ne_mI : mR ≠ mI := by decide
@[simp] theorem mR_ne_mJ : mR ≠ mJ := by decide
@[simp] theorem mR_ne_mQa : mR ≠ mQa := by decide
@[simp] theorem mR_ne_mQb : mR ≠ mQb := by decide
@[simp] theorem mR_ne_mQr : mR ≠ mQr := by decide
@[simp] theorem mR_ne_mQr0 : mR ≠ mQr0 := by decide
@[simp] theorem mR_ne_mU : mR ≠ mU := by decide
@[simp] theorem mR_ne_mV : mR ≠ mV := by decide
@[simp] theorem mR_ne_mC : mR ≠ mC := by decide
@[simp] theorem mR_ne_mA0 : mR ≠ mA0 := by decide
@[simp] theorem mR_ne_mA1 : mR ≠ mA1 := by decide
@[simp] theorem mR_ne_mB0 : mR ≠ mB0 := by decide
@[simp] theorem mR_ne_mB1 : mR ≠ mB1 := by decide
@[simp] theorem mR_ne_mP00 : mR ≠ mP00 := by decide
@[simp] theorem mR_ne_mP01 : mR ≠ mP01 := by decide
@[simp] theorem mR_ne_mP10 : mR ≠ mP10 := by decide
@[simp] theorem mR_ne_mP11 : mR ≠ mP11 := by decide
@[simp] theorem mR_ne_mMd : mR ≠ mMd := by decide
@[simp] theorem mR_ne_mM1 : mR ≠ mM1 := by decide
@[simp] theorem mR_ne_mLo1 : mR ≠ mLo1 := by decide
@[simp] theorem mR_ne_mC1 : mR ≠ mC1 := by decide
@[simp] theorem mR_ne_mHi1 : mR ≠ mHi1 := by decide
@[simp] theorem mR_ne_mLo2 : mR ≠ mLo2 := by decide
@[simp] theorem mR_ne_mC2 : mR ≠ mC2 := by decide
@[simp] theorem mR_ne_mLo3 : mR ≠ mLo3 := by decide
@[simp] theorem mR_ne_mC3 : mR ≠ mC3 := by decide
@[simp] theorem mR_ne_mHi3 : mR ≠ mHi3 := by decide
@[simp] theorem mR_ne_mK : mR ≠ mK := by decide
@[simp] theorem mR_ne_mL : mR ≠ mL := by decide
@[simp] theorem mC_ne_mX : mC ≠ mX := by decide
@[simp] theorem mC_ne_mY : mC ≠ mY := by decide
@[simp] theorem mC_ne_mLa : mC ≠ mLa := by decide
@[simp] theorem mC_ne_mLb : mC ≠ mLb := by decide
@[simp] theorem mC_ne_mN : mC ≠ mN := by decide
@[simp] theorem mC_ne_mO : mC ≠ mO := by decide
@[simp] theorem mC_ne_mQz : mC ≠ mQz := by decide
@[simp] theorem mC_ne_mZi : mC ≠ mZi := by decide
@[simp] theorem mC_ne_mI : mC ≠ mI := by decide
@[simp] theorem mC_ne_mJ : mC ≠ mJ := by decide
@[simp] theorem mC_ne_mQa : mC ≠ mQa := by decide
@[simp] theorem mC_ne_mQb : mC ≠ mQb := by decide
@[simp] theorem mC_ne_mQr : mC ≠ mQr := by decide
@[simp] theorem mC_ne_mQr0 : mC ≠ mQr0 := by decide
@[simp] theorem mC_ne_mU : mC ≠ mU := by decide
@[simp] theorem mC_ne_mV : mC ≠ mV := by decide
@[simp] theorem mC_ne_mR : mC ≠ mR := by decide
@[simp] theorem mC_ne_mA0 : mC ≠ mA0 := by decide
@[simp] theorem mC_ne_mA1 : mC ≠ mA1 := by decide
@[simp] theorem mC_ne_mB0 : mC ≠ mB0 := by decide
@[simp] theorem mC_ne_mB1 : mC ≠ mB1 := by decide
@[simp] theorem mC_ne_mP00 : mC ≠ mP00 := by decide
@[simp] theorem mC_ne_mP01 : mC ≠ mP01 := by decide
@[simp] theorem mC_ne_mP10 : mC ≠ mP10 := by decide
@[simp] theorem mC_ne_mP11 : mC ≠ mP11 := by decide
@[simp] theorem mC_ne_mMd : mC ≠ mMd := by decide
@[simp] theorem mC_ne_mM1 : mC ≠ mM1 := by decide
@[simp] theorem mC_ne_mLo1 : mC ≠ mLo1 := by decide
@[simp] theorem mC_ne_mC1 : mC ≠ mC1 := by decide
@[simp] theorem mC_ne_mHi1 : mC ≠ mHi1 := by decide
@[simp] theorem mC_ne_mLo2 : mC ≠ mLo2 := by decide
@[simp] theorem mC_ne_mC2 : mC ≠ mC2 := by decide
@[simp] theorem mC_ne_mLo3 : mC ≠ mLo3 := by decide
@[simp] theorem mC_ne_mC3 : mC ≠ mC3 := by decide
@[simp] theorem mC_ne_mHi3 : mC ≠ mHi3 := by decide
@[simp] theorem mC_ne_mK : mC ≠ mK := by decide
@[simp] theorem mC_ne_mL : mC ≠ mL := by decide
@[simp] theorem mA0_ne_mX : mA0 ≠ mX := by decide
@[simp] theorem mA0_ne_mY : mA0 ≠ mY := by decide
@[simp] theorem mA0_ne_mLa : mA0 ≠ mLa := by decide
@[simp] theorem mA0_ne_mLb : mA0 ≠ mLb := by decide
@[simp] theorem mA0_ne_mN : mA0 ≠ mN := by decide
@[simp] theorem mA0_ne_mO : mA0 ≠ mO := by decide
@[simp] theorem mA0_ne_mQz : mA0 ≠ mQz := by decide
@[simp] theorem mA0_ne_mZi : mA0 ≠ mZi := by decide
@[simp] theorem mA0_ne_mI : mA0 ≠ mI := by decide
@[simp] theorem mA0_ne_mJ : mA0 ≠ mJ := by decide
@[simp] theorem mA0_ne_mQa : mA0 ≠ mQa := by decide
@[simp] theorem mA0_ne_mQb : mA0 ≠ mQb := by decide
@[simp] theorem mA0_ne_mQr : mA0 ≠ mQr := by decide
@[simp] theorem mA0_ne_mQr0 : mA0 ≠ mQr0 := by decide
@[simp] theorem mA0_ne_mU : mA0 ≠ mU := by decide
@[simp] theorem mA0_ne_mV : mA0 ≠ mV := by decide
@[simp] theorem mA0_ne_mR : mA0 ≠ mR := by decide
@[simp] theorem mA0_ne_mC : mA0 ≠ mC := by decide
@[simp] theorem mA0_ne_mA1 : mA0 ≠ mA1 := by decide
@[simp] theorem mA0_ne_mB0 : mA0 ≠ mB0 := by decide
@[simp] theorem mA0_ne_mB1 : mA0 ≠ mB1 := by decide
@[simp] theorem mA0_ne_mP00 : mA0 ≠ mP00 := by decide
@[simp] theorem mA0_ne_mP01 : mA0 ≠ mP01 := by decide
@[simp] theorem mA0_ne_mP10 : mA0 ≠ mP10 := by decide
@[simp] theorem mA0_ne_mP11 : mA0 ≠ mP11 := by decide
@[simp] theorem mA0_ne_mMd : mA0 ≠ mMd := by decide
@[simp] theorem mA0_ne_mM1 : mA0 ≠ mM1 := by decide
@[simp] theorem mA0_ne_mLo1 : mA0 ≠ mLo1 := by decide
@[simp] theorem mA0_ne_mC1 : mA0 ≠ mC1 := by decide
@[simp] theorem mA0_ne_mHi1 : mA0 ≠ mHi1 := by decide
@[simp] theorem mA0_ne_mLo2 : mA0 ≠ mLo2 := by decide
@[simp] theorem mA0_ne_mC2 : mA0 ≠ mC2 := by decide
@[simp] theorem mA0_ne_mLo3 : mA0 ≠ mLo3 := by decide
@[simp] theorem mA0_ne_mC3 : mA0 ≠ mC3 := by decide
@[simp] theorem mA0_ne_mHi3 : mA0 ≠ mHi3 := by decide
@[simp] theorem mA0_ne_mK : mA0 ≠ mK := by decide
@[simp] theorem mA0_ne_mL : mA0 ≠ mL := by decide
@[simp] theorem mA1_ne_mX : mA1 ≠ mX := by decide
@[simp] theorem mA1_ne_mY : mA1 ≠ mY := by decide
@[simp] theorem mA1_ne_mLa : mA1 ≠ mLa := by decide
@[simp] theorem mA1_ne_mLb : mA1 ≠ mLb := by decide
@[simp] theorem mA1_ne_mN : mA1 ≠ mN := by decide
@[simp] theorem mA1_ne_mO : mA1 ≠ mO := by decide
@[simp] theorem mA1_ne_mQz : mA1 ≠ mQz := by decide
@[simp] theorem mA1_ne_mZi : mA1 ≠ mZi := by decide
@[simp] theorem mA1_ne_mI : mA1 ≠ mI := by decide
@[simp] theorem mA1_ne_mJ : mA1 ≠ mJ := by decide
@[simp] theorem mA1_ne_mQa : mA1 ≠ mQa := by decide
@[simp] theorem mA1_ne_mQb : mA1 ≠ mQb := by decide
@[simp] theorem mA1_ne_mQr : mA1 ≠ mQr := by decide
@[simp] theorem mA1_ne_mQr0 : mA1 ≠ mQr0 := by decide
@[simp] theorem mA1_ne_mU : mA1 ≠ mU := by decide
@[simp] theorem mA1_ne_mV : mA1 ≠ mV := by decide
@[simp] theorem mA1_ne_mR : mA1 ≠ mR := by decide
@[simp] theorem mA1_ne_mC : mA1 ≠ mC := by decide
@[simp] theorem mA1_ne_mA0 : mA1 ≠ mA0 := by decide
@[simp] theorem mA1_ne_mB0 : mA1 ≠ mB0 := by decide
@[simp] theorem mA1_ne_mB1 : mA1 ≠ mB1 := by decide
@[simp] theorem mA1_ne_mP00 : mA1 ≠ mP00 := by decide
@[simp] theorem mA1_ne_mP01 : mA1 ≠ mP01 := by decide
@[simp] theorem mA1_ne_mP10 : mA1 ≠ mP10 := by decide
@[simp] theorem mA1_ne_mP11 : mA1 ≠ mP11 := by decide
@[simp] theorem mA1_ne_mMd : mA1 ≠ mMd := by decide
@[simp] theorem mA1_ne_mM1 : mA1 ≠ mM1 := by decide
@[simp] theorem mA1_ne_mLo1 : mA1 ≠ mLo1 := by decide
@[simp] theorem mA1_ne_mC1 : mA1 ≠ mC1 := by decide
@[simp] theorem mA1_ne_mHi1 : mA1 ≠ mHi1 := by decide
@[simp] theorem mA1_ne_mLo2 : mA1 ≠ mLo2 := by decide
@[simp] theorem mA1_ne_mC2 : mA1 ≠ mC2 := by decide
@[simp] theorem mA1_ne_mLo3 : mA1 ≠ mLo3 := by decide
@[simp] theorem mA1_ne_mC3 : mA1 ≠ mC3 := by decide
@[simp] theorem mA1_ne_mHi3 : mA1 ≠ mHi3 := by decide
@[simp] theorem mA1_ne_mK : mA1 ≠ mK := by decide
@[simp] theorem mA1_ne_mL : mA1 ≠ mL := by decide
@[simp] theorem mB0_ne_mX : mB0 ≠ mX := by decide
@[simp] theorem mB0_ne_mY : mB0 ≠ mY := by decide
@[simp] theorem mB0_ne_mLa : mB0 ≠ mLa := by decide
@[simp] theorem mB0_ne_mLb : mB0 ≠ mLb := by decide
@[simp] theorem mB0_ne_mN : mB0 ≠ mN := by decide
@[simp] theorem mB0_ne_mO : mB0 ≠ mO := by decide
@[simp] theorem mB0_ne_mQz : mB0 ≠ mQz := by decide
@[simp] theorem mB0_ne_mZi : mB0 ≠ mZi := by decide
@[simp] theorem mB0_ne_mI : mB0 ≠ mI := by decide
@[simp] theorem mB0_ne_mJ : mB0 ≠ mJ := by decide
@[simp] theorem mB0_ne_mQa : mB0 ≠ mQa := by decide
@[simp] theorem mB0_ne_mQb : mB0 ≠ mQb := by decide
@[simp] theorem mB0_ne_mQr : mB0 ≠ mQr := by decide
@[simp] theorem mB0_ne_mQr0 : mB0 ≠ mQr0 := by decide
@[simp] theorem mB0_ne_mU : mB0 ≠ mU := by decide
@[simp] theorem mB0_ne_mV : mB0 ≠ mV := by decide
@[simp] theorem mB0_ne_mR : mB0 ≠ mR := by decide
@[simp] theorem mB0_ne_mC : mB0 ≠ mC := by decide
@[simp] theorem mB0_ne_mA0 : mB0 ≠ mA0 := by decide
@[simp] theorem mB0_ne_mA1 : mB0 ≠ mA1 := by decide
@[simp] theorem mB0_ne_mB1 : mB0 ≠ mB1 := by decide
@[simp] theorem mB0_ne_mP00 : mB0 ≠ mP00 := by decide
@[simp] theorem mB0_ne_mP01 : mB0 ≠ mP01 := by decide
@[simp] theorem mB0_ne_mP10 : mB0 ≠ mP10 := by decide
@[simp] theorem mB0_ne_mP11 : mB0 ≠ mP11 := by decide
@[simp] theorem mB0_ne_mMd : mB0 ≠ mMd := by decide
@[simp] theorem mB0_ne_mM1 : mB0 ≠ mM1 := by decide
@[simp] theorem mB0_ne_mLo1 : mB0 ≠ mLo1 := by decide
@[simp] theorem mB0_ne_mC1 : mB0 ≠ mC1 := by decide
@[simp] theorem mB0_ne_mHi1 : mB0 ≠ mHi1 := by decide
@[simp] theorem mB0_ne_mLo2 : mB0 ≠ mLo2 := by decide
@[simp] theorem mB0_ne_mC2 : mB0 ≠ mC2 := by decide
@[simp] theorem mB0_ne_mLo3 : mB0 ≠ mLo3 := by decide
@[simp] theorem mB0_ne_mC3 : mB0 ≠ mC3 := by decide
@[simp] theorem mB0_ne_mHi3 : mB0 ≠ mHi3 := by decide
@[simp] theorem mB0_ne_mK : mB0 ≠ mK := by decide
@[simp] theorem mB0_ne_mL : mB0 ≠ mL := by decide
@[simp] theorem mB1_ne_mX : mB1 ≠ mX := by decide
@[simp] theorem mB1_ne_mY : mB1 ≠ mY := by decide
@[simp] theorem mB1_ne_mLa : mB1 ≠ mLa := by decide
@[simp] theorem mB1_ne_mLb : mB1 ≠ mLb := by decide
@[simp] theorem mB1_ne_mN : mB1 ≠ mN := by decide
@[simp] theorem mB1_ne_mO : mB1 ≠ mO := by decide
@[simp] theorem mB1_ne_mQz : mB1 ≠ mQz := by decide
@[simp] theorem mB1_ne_mZi : mB1 ≠ mZi := by decide
@[simp] theorem mB1_ne_mI : mB1 ≠ mI := by decide
@[simp] theorem mB1_ne_mJ : mB1 ≠ mJ := by decide
@[simp] theorem mB1_ne_mQa : mB1 ≠ mQa := by decide
@[simp] theorem mB1_ne_mQb : mB1 ≠ mQb := by decide
@[simp] theorem mB1_ne_mQr : mB1 ≠ mQr := by decide
@[simp] theorem mB1_ne_mQr0 : mB1 ≠ mQr0 := by decide
@[simp] theorem mB1_ne_mU : mB1 ≠ mU := by decide
@[simp] theorem mB1_ne_mV : mB1 ≠ mV := by decide
@[simp] theorem mB1_ne_mR : mB1 ≠ mR := by decide
@[simp] theorem mB1_ne_mC : mB1 ≠ mC := by decide
@[simp] theorem mB1_ne_mA0 : mB1 ≠ mA0 := by decide
@[simp] theorem mB1_ne_mA1 : mB1 ≠ mA1 := by decide
@[simp] theorem mB1_ne_mB0 : mB1 ≠ mB0 := by decide
@[simp] theorem mB1_ne_mP00 : mB1 ≠ mP00 := by decide
@[simp] theorem mB1_ne_mP01 : mB1 ≠ mP01 := by decide
@[simp] theorem mB1_ne_mP10 : mB1 ≠ mP10 := by decide
@[simp] theorem mB1_ne_mP11 : mB1 ≠ mP11 := by decide
@[simp] theorem mB1_ne_mMd : mB1 ≠ mMd := by decide
@[simp] theorem mB1_ne_mM1 : mB1 ≠ mM1 := by decide
@[simp] theorem mB1_ne_mLo1 : mB1 ≠ mLo1 := by decide
@[simp] theorem mB1_ne_mC1 : mB1 ≠ mC1 := by decide
@[simp] theorem mB1_ne_mHi1 : mB1 ≠ mHi1 := by decide
@[simp] theorem mB1_ne_mLo2 : mB1 ≠ mLo2 := by decide
@[simp] theorem mB1_ne_mC2 : mB1 ≠ mC2 := by decide
@[simp] theorem mB1_ne_mLo3 : mB1 ≠ mLo3 := by decide
@[simp] theorem mB1_ne_mC3 : mB1 ≠ mC3 := by decide
@[simp] theorem mB1_ne_mHi3 : mB1 ≠ mHi3 := by decide
@[simp] theorem mB1_ne_mK : mB1 ≠ mK := by decide
@[simp] theorem mB1_ne_mL : mB1 ≠ mL := by decide
@[simp] theorem mP00_ne_mX : mP00 ≠ mX := by decide
@[simp] theorem mP00_ne_mY : mP00 ≠ mY := by decide
@[simp] theorem mP00_ne_mLa : mP00 ≠ mLa := by decide
@[simp] theorem mP00_ne_mLb : mP00 ≠ mLb := by decide
@[simp] theorem mP00_ne_mN : mP00 ≠ mN := by decide
@[simp] theorem mP00_ne_mO : mP00 ≠ mO := by decide
@[simp] theorem mP00_ne_mQz : mP00 ≠ mQz := by decide
@[simp] theorem mP00_ne_mZi : mP00 ≠ mZi := by decide
@[simp] theorem mP00_ne_mI : mP00 ≠ mI := by decide
@[simp] theorem mP00_ne_mJ : mP00 ≠ mJ := by decide
@[simp] theorem mP00_ne_mQa : mP00 ≠ mQa := by decide
@[simp] theorem mP00_ne_mQb : mP00 ≠ mQb := by decide
@[simp] theorem mP00_ne_mQr : mP00 ≠ mQr := by decide
@[simp] theorem mP00_ne_mQr0 : mP00 ≠ mQr0 := by decide
@[simp] theorem mP00_ne_mU : mP00 ≠ mU := by decide
@[simp] theorem mP00_ne_mV : mP00 ≠ mV := by decide
@[simp] theorem mP00_ne_mR : mP00 ≠ mR := by decide
@[simp] theorem mP00_ne_mC : mP00 ≠ mC := by decide
@[simp] theorem mP00_ne_mA0 : mP00 ≠ mA0 := by decide
@[simp] theorem mP00_ne_mA1 : mP00 ≠ mA1 := by decide
@[simp] theorem mP00_ne_mB0 : mP00 ≠ mB0 := by decide
@[simp] theorem mP00_ne_mB1 : mP00 ≠ mB1 := by decide
@[simp] theorem mP00_ne_mP01 : mP00 ≠ mP01 := by decide
@[simp] theorem mP00_ne_mP10 : mP00 ≠ mP10 := by decide
@[simp] theorem mP00_ne_mP11 : mP00 ≠ mP11 := by decide
@[simp] theorem mP00_ne_mMd : mP00 ≠ mMd := by decide
@[simp] theorem mP00_ne_mM1 : mP00 ≠ mM1 := by decide
@[simp] theorem mP00_ne_mLo1 : mP00 ≠ mLo1 := by decide
@[simp] theorem mP00_ne_mC1 : mP00 ≠ mC1 := by decide
@[simp] theorem mP00_ne_mHi1 : mP00 ≠ mHi1 := by decide
@[simp] theorem mP00_ne_mLo2 : mP00 ≠ mLo2 := by decide
@[simp] theorem mP00_ne_mC2 : mP00 ≠ mC2 := by decide
@[simp] theorem mP00_ne_mLo3 : mP00 ≠ mLo3 := by decide
@[simp] theorem mP00_ne_mC3 : mP00 ≠ mC3 := by decide
@[simp] theorem mP00_ne_mHi3 : mP00 ≠ mHi3 := by decide
@[simp] theorem mP00_ne_mK : mP00 ≠ mK := by decide
@[simp] theorem mP00_ne_mL : mP00 ≠ mL := by decide
@[simp] theorem mP01_ne_mX : mP01 ≠ mX := by decide
@[simp] theorem mP01_ne_mY : mP01 ≠ mY := by decide
@[simp] theorem mP01_ne_mLa : mP01 ≠ mLa := by decide
@[simp] theorem mP01_ne_mLb : mP01 ≠ mLb := by decide
@[simp] theorem mP01_ne_mN : mP01 ≠ mN := by decide
@[simp] theorem mP01_ne_mO : mP01 ≠ mO := by decide
@[simp] theorem mP01_ne_mQz : mP01 ≠ mQz := by decide
@[simp] theorem mP01_ne_mZi : mP01 ≠ mZi := by decide
@[simp] theorem mP01_ne_mI : mP01 ≠ mI := by decide
@[simp] theorem mP01_ne_mJ : mP01 ≠ mJ := by decide
@[simp] theorem mP01_ne_mQa : mP01 ≠ mQa := by decide
@[simp] theorem mP01_ne_mQb : mP01 ≠ mQb := by decide
@[simp] theorem mP01_ne_mQr : mP01 ≠ mQr := by decide
@[simp] theorem mP01_ne_mQr0 : mP01 ≠ mQr0 := by decide
@[simp] theorem mP01_ne_mU : mP01 ≠ mU := by decide
@[simp] theorem mP01_ne_mV : mP01 ≠ mV := by decide
@[simp] theorem mP01_ne_mR : mP01 ≠ mR := by decide
@[simp] theorem mP01_ne_mC : mP01 ≠ mC := by decide
@[simp] theorem mP01_ne_mA0 : mP01 ≠ mA0 := by decide
@[simp] theorem mP01_ne_mA1 : mP01 ≠ mA1 := by decide
@[simp] theorem mP01_ne_mB0 : mP01 ≠ mB0 := by decide
@[simp] theorem mP01_ne_mB1 : mP01 ≠ mB1 := by decide
@[simp] theorem mP01_ne_mP00 : mP01 ≠ mP00 := by decide
@[simp] theorem mP01_ne_mP10 : mP01 ≠ mP10 := by decide
@[simp] theorem mP01_ne_mP11 : mP01 ≠ mP11 := by decide
@[simp] theorem mP01_ne_mMd : mP01 ≠ mMd := by decide
@[simp] theorem mP01_ne_mM1 : mP01 ≠ mM1 := by decide
@[simp] theorem mP01_ne_mLo1 : mP01 ≠ mLo1 := by decide
@[simp] theorem mP01_ne_mC1 : mP01 ≠ mC1 := by decide
@[simp] theorem mP01_ne_mHi1 : mP01 ≠ mHi1 := by decide
@[simp] theorem mP01_ne_mLo2 : mP01 ≠ mLo2 := by decide
@[simp] theorem mP01_ne_mC2 : mP01 ≠ mC2 := by decide
@[simp] theorem mP01_ne_mLo3 : mP01 ≠ mLo3 := by decide
@[simp] theorem mP01_ne_mC3 : mP01 ≠ mC3 := by decide
@[simp] theorem mP01_ne_mHi3 : mP01 ≠ mHi3 := by decide
@[simp] theorem mP01_ne_mK : mP01 ≠ mK := by decide
@[simp] theorem mP01_ne_mL : mP01 ≠ mL := by decide
@[simp] theorem mP10_ne_mX : mP10 ≠ mX := by decide
@[simp] theorem mP10_ne_mY : mP10 ≠ mY := by decide
@[simp] theorem mP10_ne_mLa : mP10 ≠ mLa := by decide
@[simp] theorem mP10_ne_mLb : mP10 ≠ mLb := by decide
@[simp] theorem mP10_ne_mN : mP10 ≠ mN := by decide
@[simp] theorem mP10_ne_mO : mP10 ≠ mO := by decide
@[simp] theorem mP10_ne_mQz : mP10 ≠ mQz := by decide
@[simp] theorem mP10_ne_mZi : mP10 ≠ mZi := by decide
@[simp] theorem mP10_ne_mI : mP10 ≠ mI := by decide
@[simp] theorem mP10_ne_mJ : mP10 ≠ mJ := by decide
@[simp] theorem mP10_ne_mQa : mP10 ≠ mQa := by decide
@[simp] theorem mP10_ne_mQb : mP10 ≠ mQb := by decide
@[simp] theorem mP10_ne_mQr : mP10 ≠ mQr := by decide
@[simp] theorem mP10_ne_mQr0 : mP10 ≠ mQr0 := by decide
@[simp] theorem mP10_ne_mU : mP10 ≠ mU := by decide
@[simp] theorem mP10_ne_mV : mP10 ≠ mV := by decide
@[simp] theorem mP10_ne_mR : mP10 ≠ mR := by decide
@[simp] theorem mP10_ne_mC : mP10 ≠ mC := by decide
@[simp] theorem mP10_ne_mA0 : mP10 ≠ mA0 := by decide
@[simp] theorem mP10_ne_mA1 : mP10 ≠ mA1 := by decide
@[simp] theorem mP10_ne_mB0 : mP10 ≠ mB0 := by decide
@[simp] theorem mP10_ne_mB1 : mP10 ≠ mB1 := by decide
@[simp] theorem mP10_ne_mP00 : mP10 ≠ mP00 := by decide
@[simp] theorem mP10_ne_mP01 : mP10 ≠ mP01 := by decide
@[simp] theorem mP10_ne_mP11 : mP10 ≠ mP11 := by decide
@[simp] theorem mP10_ne_mMd : mP10 ≠ mMd := by decide
@[simp] theorem mP10_ne_mM1 : mP10 ≠ mM1 := by decide
@[simp] theorem mP10_ne_mLo1 : mP10 ≠ mLo1 := by decide
@[simp] theorem mP10_ne_mC1 : mP10 ≠ mC1 := by decide
@[simp] theorem mP10_ne_mHi1 : mP10 ≠ mHi1 := by decide
@[simp] theorem mP10_ne_mLo2 : mP10 ≠ mLo2 := by decide
@[simp] theorem mP10_ne_mC2 : mP10 ≠ mC2 := by decide
@[simp] theorem mP10_ne_mLo3 : mP10 ≠ mLo3 := by decide
@[simp] theorem mP10_ne_mC3 : mP10 ≠ mC3 := by decide
@[simp] theorem mP10_ne_mHi3 : mP10 ≠ mHi3 := by decide
@[simp] theorem mP10_ne_mK : mP10 ≠ mK := by decide
@[simp] theorem mP10_ne_mL : mP10 ≠ mL := by decide
@[simp] theorem mP11_ne_mX : mP11 ≠ mX := by decide
@[simp] theorem mP11_ne_mY : mP11 ≠ mY := by decide
@[simp] theorem mP11_ne_mLa : mP11 ≠ mLa := by decide
@[simp] theorem mP11_ne_mLb : mP11 ≠ mLb := by decide
@[simp] theorem mP11_ne_mN : mP11 ≠ mN := by decide
@[simp] theorem mP11_ne_mO : mP11 ≠ mO := by decide
@[simp] theorem mP11_ne_mQz : mP11 ≠ mQz := by decide
@[simp] theorem mP11_ne_mZi : mP11 ≠ mZi := by decide
@[simp] theorem mP11_ne_mI : mP11 ≠ mI := by decide
@[simp] theorem mP11_ne_mJ : mP11 ≠ mJ := by decide
@[simp] theorem mP11_ne_mQa : mP11 ≠ mQa := by decide
@[simp] theorem mP11_ne_mQb : mP11 ≠ mQb := by decide
@[simp] theorem mP11_ne_mQr : mP11 ≠ mQr := by decide
@[simp] theorem mP11_ne_mQr0 : mP11 ≠ mQr0 := by decide
@[simp] theorem mP11_ne_mU : mP11 ≠ mU := by decide
@[simp] theorem mP11_ne_mV : mP11 ≠ mV := by decide
@[simp] theorem mP11_ne_mR : mP11 ≠ mR := by decide
@[simp] theorem mP11_ne_mC : mP11 ≠ mC := by decide
@[simp] theorem mP11_ne_mA0 : mP11 ≠ mA0 := by decide
@[simp] theorem mP11_ne_mA1 : mP11 ≠ mA1 := by decide
@[simp] theorem mP11_ne_mB0 : mP11 ≠ mB0 := by decide
@[simp] theorem mP11_ne_mB1 : mP11 ≠ mB1 := by decide
@[simp] theorem mP11_ne_mP00 : mP11 ≠ mP00 := by decide
@[simp] theorem mP11_ne_mP01 : mP11 ≠ mP01 := by decide
@[simp] theorem mP11_ne_mP10 : mP11 ≠ mP10 := by decide
@[simp] theorem mP11_ne_mMd : mP11 ≠ mMd := by decide
@[simp] theorem mP11_ne_mM1 : mP11 ≠ mM1 := by decide
@[simp] theorem mP11_ne_mLo1 : mP11 ≠ mLo1 := by decide
@[simp] theorem mP11_ne_mC1 : mP11 ≠ mC1 := by decide
@[simp] theorem mP11_ne_mHi1 : mP11 ≠ mHi1 := by decide
@[simp] theorem mP11_ne_mLo2 : mP11 ≠ mLo2 := by decide
@[simp] theorem mP11_ne_mC2 : mP11 ≠ mC2 := by decide
@[simp] theorem mP11_ne_mLo3 : mP11 ≠ mLo3 := by decide
@[simp] theorem mP11_ne_mC3 : mP11 ≠ mC3 := by decide
@[simp] theorem mP11_ne_mHi3 : mP11 ≠ mHi3 := by decide
@[simp] theorem mP11_ne_mK : mP11 ≠ mK := by decide
@[simp] theorem mP11_ne_mL : mP11 ≠ mL := by decide
@[simp] theorem mMd_ne_mX : mMd ≠ mX := by decide
@[simp] theorem mMd_ne_mY : mMd ≠ mY := by decide
@[simp] theorem mMd_ne_mLa : mMd ≠ mLa := by decide
@[simp] theorem mMd_ne_mLb : mMd ≠ mLb := by decide
@[simp] theorem mMd_ne_mN : mMd ≠ mN := by decide
@[simp] theorem mMd_ne_mO : mMd ≠ mO := by decide
@[simp] theorem mMd_ne_mQz : mMd ≠ mQz := by decide
@[simp] theorem mMd_ne_mZi : mMd ≠ mZi := by decide
@[simp] theorem mMd_ne_mI : mMd ≠ mI := by decide
@[simp] theorem mMd_ne_mJ : mMd ≠ mJ := by decide
@[simp] theorem mMd_ne_mQa : mMd ≠ mQa := by decide
@[simp] theorem mMd_ne_mQb : mMd ≠ mQb := by decide
@[simp] theorem mMd_ne_mQr : mMd ≠ mQr := by decide
@[simp] theorem mMd_ne_mQr0 : mMd ≠ mQr0 := by decide
@[simp] theorem mMd_ne_mU : mMd ≠ mU := by decide
@[simp] theorem mMd_ne_mV : mMd ≠ mV := by decide
@[simp] theorem mMd_ne_mR : mMd ≠ mR := by decide
@[simp] theorem mMd_ne_mC : mMd ≠ mC := by decide
@[simp] theorem mMd_ne_mA0 : mMd ≠ mA0 := by decide
@[simp] theorem mMd_ne_mA1 : mMd ≠ mA1 := by decide
@[simp] theorem mMd_ne_mB0 : mMd ≠ mB0 := by decide
@[simp] theorem mMd_ne_mB1 : mMd ≠ mB1 := by decide
@[simp] theorem mMd_ne_mP00 : mMd ≠ mP00 := by decide
@[simp] theorem mMd_ne_mP01 : mMd ≠ mP01 := by decide
@[simp] theorem mMd_ne_mP10 : mMd ≠ mP10 := by decide
@[simp] theorem mMd_ne_mP11 : mMd ≠ mP11 := by decide
@[simp] theorem mMd_ne_mM1 : mMd ≠ mM1 := by decide
@[simp] theorem mMd_ne_mLo1 : mMd ≠ mLo1 := by decide
@[simp] theorem mMd_ne_mC1 : mMd ≠ mC1 := by decide
@[simp] theorem mMd_ne_mHi1 : mMd ≠ mHi1 := by decide
@[simp] theorem mMd_ne_mLo2 : mMd ≠ mLo2 := by decide
@[simp] theorem mMd_ne_mC2 : mMd ≠ mC2 := by decide
@[simp] theorem mMd_ne_mLo3 : mMd ≠ mLo3 := by decide
@[simp] theorem mMd_ne_mC3 : mMd ≠ mC3 := by decide
@[simp] theorem mMd_ne_mHi3 : mMd ≠ mHi3 := by decide
@[simp] theorem mMd_ne_mK : mMd ≠ mK := by decide
@[simp] theorem mMd_ne_mL : mMd ≠ mL := by decide
@[simp] theorem mM1_ne_mX : mM1 ≠ mX := by decide
@[simp] theorem mM1_ne_mY : mM1 ≠ mY := by decide
@[simp] theorem mM1_ne_mLa : mM1 ≠ mLa := by decide
@[simp] theorem mM1_ne_mLb : mM1 ≠ mLb := by decide
@[simp] theorem mM1_ne_mN : mM1 ≠ mN := by decide
@[simp] theorem mM1_ne_mO : mM1 ≠ mO := by decide
@[simp] theorem mM1_ne_mQz : mM1 ≠ mQz := by decide
@[simp] theorem mM1_ne_mZi : mM1 ≠ mZi := by decide
@[simp] theorem mM1_ne_mI : mM1 ≠ mI := by decide
@[simp] theorem mM1_ne_mJ : mM1 ≠ mJ := by decide
@[simp] theorem mM1_ne_mQa : mM1 ≠ mQa := by decide
@[simp] theorem mM1_ne_mQb : mM1 ≠ mQb := by decide
@[simp] theorem mM1_ne_mQr : mM1 ≠ mQr := by decide
@[simp] theorem mM1_ne_mQr0 : mM1 ≠ mQr0 := by decide
@[simp] theorem mM1_ne_mU : mM1 ≠ mU := by decide
@[simp] theorem mM1_ne_mV : mM1 ≠ mV := by decide
@[simp] theorem mM1_ne_mR : mM1 ≠ mR := by decide
@[simp] theorem mM1_ne_mC : mM1 ≠ mC := by decide
@[simp] theorem mM1_ne_mA0 : mM1 ≠ mA0 := by decide
@[simp] theorem mM1_ne_mA1 : mM1 ≠ mA1 := by decide
@[simp] theorem mM1_ne_mB0 : mM1 ≠ mB0 := by decide
@[simp] theorem mM1_ne_mB1 : mM1 ≠ mB1 := by decide
@[simp] theorem mM1_ne_mP00 : mM1 ≠ mP00 := by decide
@[simp] theorem mM1_ne_mP01 : mM1 ≠ mP01 := by decide
@[simp] theorem mM1_ne_mP10 : mM1 ≠ mP10 := by decide
@[simp] theorem mM1_ne_mP11 : mM1 ≠ mP11 := by decide
@[simp] theorem mM1_ne_mMd : mM1 ≠ mMd := by decide
@[simp] theorem mM1_ne_mLo1 : mM1 ≠ mLo1 := by decide
@[simp] theorem mM1_ne_mC1 : mM1 ≠ mC1 := by decide
@[simp] theorem mM1_ne_mHi1 : mM1 ≠ mHi1 := by decide
@[simp] theorem mM1_ne_mLo2 : mM1 ≠ mLo2 := by decide
@[simp] theorem mM1_ne_mC2 : mM1 ≠ mC2 := by decide
@[simp] theorem mM1_ne_mLo3 : mM1 ≠ mLo3 := by decide
@[simp] theorem mM1_ne_mC3 : mM1 ≠ mC3 := by decide
@[simp] theorem mM1_ne_mHi3 : mM1 ≠ mHi3 := by decide
@[simp] theorem mM1_ne_mK : mM1 ≠ mK := by decide
@[simp] theorem mM1_ne_mL : mM1 ≠ mL := by decide
@[simp] theorem mLo1_ne_mX : mLo1 ≠ mX := by decide
@[simp] theorem mLo1_ne_mY : mLo1 ≠ mY := by decide
@[simp] theorem mLo1_ne_mLa : mLo1 ≠ mLa := by decide
@[simp] theorem mLo1_ne_mLb : mLo1 ≠ mLb := by decide
@[simp] theorem mLo1_ne_mN : mLo1 ≠ mN := by decide
@[simp] theorem mLo1_ne_mO : mLo1 ≠ mO := by decide
@[simp] theorem mLo1_ne_mQz : mLo1 ≠ mQz := by decide
@[simp] theorem mLo1_ne_mZi : mLo1 ≠ mZi := by decide
@[simp] theorem mLo1_ne_mI : mLo1 ≠ mI := by decide
@[simp] theorem mLo1_ne_mJ : mLo1 ≠ mJ := by decide
@[simp] theorem mLo1_ne_mQa : mLo1 ≠ mQa := by decide
@[simp] theorem mLo1_ne_mQb : mLo1 ≠ mQb := by decide
@[simp] theorem mLo1_ne_mQr : mLo1 ≠ mQr := by decide
@[simp] theorem mLo1_ne_mQr0 : mLo1 ≠ mQr0 := by decide
@[simp] theorem mLo1_ne_mU : mLo1 ≠ mU := by decide
@[simp] theorem mLo1_ne_mV : mLo1 ≠ mV := by decide
@[simp] theorem mLo1_ne_mR : mLo1 ≠ mR := by decide
@[simp] theorem mLo1_ne_mC : mLo1 ≠ mC := by decide
@[simp] theorem mLo1_ne_mA0 : mLo1 ≠ mA0 := by decide
@[simp] theorem mLo1_ne_mA1 : mLo1 ≠ mA1 := by decide
@[simp] theorem mLo1_ne_mB0 : mLo1 ≠ mB0 := by decide
@[simp] theorem mLo1_ne_mB1 : mLo1 ≠ mB1 := by decide
@[simp] theorem mLo1_ne_mP00 : mLo1 ≠ mP00 := by decide
@[simp] theorem mLo1_ne_mP01 : mLo1 ≠ mP01 := by decide
@[simp] theorem mLo1_ne_mP10 : mLo1 ≠ mP10 := by decide
@[simp] theorem mLo1_ne_mP11 : mLo1 ≠ mP11 := by decide
@[simp] theorem mLo1_ne_mMd : mLo1 ≠ mMd := by decide
@[simp] theorem mLo1_ne_mM1 : mLo1 ≠ mM1 := by decide
@[simp] theorem mLo1_ne_mC1 : mLo1 ≠ mC1 := by decide
@[simp] theorem mLo1_ne_mHi1 : mLo1 ≠ mHi1 := by decide
@[simp] theorem mLo1_ne_mLo2 : mLo1 ≠ mLo2 := by decide
@[simp] theorem mLo1_ne_mC2 : mLo1 ≠ mC2 := by decide
@[simp] theorem mLo1_ne_mLo3 : mLo1 ≠ mLo3 := by decide
@[simp] theorem mLo1_ne_mC3 : mLo1 ≠ mC3 := by decide
@[simp] theorem mLo1_ne_mHi3 : mLo1 ≠ mHi3 := by decide
@[simp] theorem mLo1_ne_mK : mLo1 ≠ mK := by decide
@[simp] theorem mLo1_ne_mL : mLo1 ≠ mL := by decide
@[simp] theorem mC1_ne_mX : mC1 ≠ mX := by decide
@[simp] theorem mC1_ne_mY : mC1 ≠ mY := by decide
@[simp] theorem mC1_ne_mLa : mC1 ≠ mLa := by decide
@[simp] theorem mC1_ne_mLb : mC1 ≠ mLb := by decide
@[simp] theorem mC1_ne_mN : mC1 ≠ mN := by decide
@[simp] theorem mC1_ne_mO : mC1 ≠ mO := by decide
@[simp] theorem mC1_ne_mQz : mC1 ≠ mQz := by decide
@[simp] theorem mC1_ne_mZi : mC1 ≠ mZi := by decide
@[simp] theorem mC1_ne_mI : mC1 ≠ mI := by decide
@[simp] theorem mC1_ne_mJ : mC1 ≠ mJ := by decide
@[simp] theorem mC1_ne_mQa : mC1 ≠ mQa := by decide
@[simp] theorem mC1_ne_mQb : mC1 ≠ mQb := by decide
@[simp] theorem mC1_ne_mQr : mC1 ≠ mQr := by decide
@[simp] theorem mC1_ne_mQr0 : mC1 ≠ mQr0 := by decide
@[simp] theorem mC1_ne_mU : mC1 ≠ mU := by decide
@[simp] theorem mC1_ne_mV : mC1 ≠ mV := by decide
@[simp] theorem mC1_ne_mR : mC1 ≠ mR := by decide
@[simp] theorem mC1_ne_mC : mC1 ≠ mC := by decide
@[simp] theorem mC1_ne_mA0 : mC1 ≠ mA0 := by decide
@[simp] theorem mC1_ne_mA1 : mC1 ≠ mA1 := by decide
@[simp] theorem mC1_ne_mB0 : mC1 ≠ mB0 := by decide
@[simp] theorem mC1_ne_mB1 : mC1 ≠ mB1 := by decide
@[simp] theorem mC1_ne_mP00 : mC1 ≠ mP00 := by decide
@[simp] theorem mC1_ne_mP01 : mC1 ≠ mP01 := by decide
@[simp] theorem mC1_ne_mP10 : mC1 ≠ mP10 := by decide
@[simp] theorem mC1_ne_mP11 : mC1 ≠ mP11 := by decide
@[simp] theorem mC1_ne_mMd : mC1 ≠ mMd := by decide
@[simp] theorem mC1_ne_mM1 : mC1 ≠ mM1 := by decide
@[simp] theorem mC1_ne_mLo1 : mC1 ≠ mLo1 := by decide
@[simp] theorem mC1_ne_mHi1 : mC1 ≠ mHi1 := by decide
@[simp] theorem mC1_ne_mLo2 : mC1 ≠ mLo2 := by decide
@[simp] theorem mC1_ne_mC2 : mC1 ≠ mC2 := by decide
@[simp] theorem mC1_ne_mLo3 : mC1 ≠ mLo3 := by decide
@[simp] theorem mC1_ne_mC3 : mC1 ≠ mC3 := by decide
@[simp] theorem mC1_ne_mHi3 : mC1 ≠ mHi3 := by decide
@[simp] theorem mC1_ne_mK : mC1 ≠ mK := by decide
@[simp] theorem mC1_ne_mL : mC1 ≠ mL := by decide
@[simp] theorem mHi1_ne_mX : mHi1 ≠ mX := by decide
@[simp] theorem mHi1_ne_mY : mHi1 ≠ mY := by decide
@[simp] theorem mHi1_ne_mLa : mHi1 ≠ mLa := by decide
@[simp] theorem mHi1_ne_mLb : mHi1 ≠ mLb := by decide
@[simp] theorem mHi1_ne_mN : mHi1 ≠ mN := by decide
@[simp] theorem mHi1_ne_mO : mHi1 ≠ mO := by decide
@[simp] theorem mHi1_ne_mQz : mHi1 ≠ mQz := by decide
@[simp] theorem mHi1_ne_mZi : mHi1 ≠ mZi := by decide
@[simp] theorem mHi1_ne_mI : mHi1 ≠ mI := by decide
@[simp] theorem mHi1_ne_mJ : mHi1 ≠ mJ := by decide
@[simp] theorem mHi1_ne_mQa : mHi1 ≠ mQa := by decide
@[simp] theorem mHi1_ne_mQb : mHi1 ≠ mQb := by decide
@[simp] theorem mHi1_ne_mQr : mHi1 ≠ mQr := by decide
@[simp] theorem mHi1_ne_mQr0 : mHi1 ≠ mQr0 := by decide
@[simp] theorem mHi1_ne_mU : mHi1 ≠ mU := by decide
@[simp] theorem mHi1_ne_mV : mHi1 ≠ mV := by decide
@[simp] theorem mHi1_ne_mR : mHi1 ≠ mR := by decide
@[simp] theorem mHi1_ne_mC : mHi1 ≠ mC := by decide
@[simp] theorem mHi1_ne_mA0 : mHi1 ≠ mA0 := by decide
@[simp] theorem mHi1_ne_mA1 : mHi1 ≠ mA1 := by decide
@[simp] theorem mHi1_ne_mB0 : mHi1 ≠ mB0 := by decide
@[simp] theorem mHi1_ne_mB1 : mHi1 ≠ mB1 := by decide
@[simp] theorem mHi1_ne_mP00 : mHi1 ≠ mP00 := by decide
@[simp] theorem mHi1_ne_mP01 : mHi1 ≠ mP01 := by decide
@[simp] theorem mHi1_ne_mP10 : mHi1 ≠ mP10 := by decide
@[simp] theorem mHi1_ne_mP11 : mHi1 ≠ mP11 := by decide
@[simp] theorem mHi1_ne_mMd : mHi1 ≠ mMd := by decide
@[simp] theorem mHi1_ne_mM1 : mHi1 ≠ mM1 := by decide
@[simp] theorem mHi1_ne_mLo1 : mHi1 ≠ mLo1 := by decide
@[simp] theorem mHi1_ne_mC1 : mHi1 ≠ mC1 := by decide
@[simp] theorem mHi1_ne_mLo2 : mHi1 ≠ mLo2 := by decide
@[simp] theorem mHi1_ne_mC2 : mHi1 ≠ mC2 := by decide
@[simp] theorem mHi1_ne_mLo3 : mHi1 ≠ mLo3 := by decide
@[simp] theorem mHi1_ne_mC3 : mHi1 ≠ mC3 := by decide
@[simp] theorem mHi1_ne_mHi3 : mHi1 ≠ mHi3 := by decide
@[simp] theorem mHi1_ne_mK : mHi1 ≠ mK := by decide
@[simp] theorem mHi1_ne_mL : mHi1 ≠ mL := by decide
@[simp] theorem mLo2_ne_mX : mLo2 ≠ mX := by decide
@[simp] theorem mLo2_ne_mY : mLo2 ≠ mY := by decide
@[simp] theorem mLo2_ne_mLa : mLo2 ≠ mLa := by decide
@[simp] theorem mLo2_ne_mLb : mLo2 ≠ mLb := by decide
@[simp] theorem mLo2_ne_mN : mLo2 ≠ mN := by decide
@[simp] theorem mLo2_ne_mO : mLo2 ≠ mO := by decide
@[simp] theorem mLo2_ne_mQz : mLo2 ≠ mQz := by decide
@[simp] theorem mLo2_ne_mZi : mLo2 ≠ mZi := by decide
@[simp] theorem mLo2_ne_mI : mLo2 ≠ mI := by decide
@[simp] theorem mLo2_ne_mJ : mLo2 ≠ mJ := by decide
@[simp] theorem mLo2_ne_mQa : mLo2 ≠ mQa := by decide
@[simp] theorem mLo2_ne_mQb : mLo2 ≠ mQb := by decide
@[simp] theorem mLo2_ne_mQr : mLo2 ≠ mQr := by decide
@[simp] theorem mLo2_ne_mQr0 : mLo2 ≠ mQr0 := by decide
@[simp] theorem mLo2_ne_mU : mLo2 ≠ mU := by decide
@[simp] theorem mLo2_ne_mV : mLo2 ≠ mV := by decide
@[simp] theorem mLo2_ne_mR : mLo2 ≠ mR := by decide
@[simp] theorem mLo2_ne_mC : mLo2 ≠ mC := by decide
@[simp] theorem mLo2_ne_mA0 : mLo2 ≠ mA0 := by decide
@[simp] theorem mLo2_ne_mA1 : mLo2 ≠ mA1 := by decide
@[simp] theorem mLo2_ne_mB0 : mLo2 ≠ mB0 := by decide
@[simp] theorem mLo2_ne_mB1 : mLo2 ≠ mB1 := by decide
@[simp] theorem mLo2_ne_mP00 : mLo2 ≠ mP00 := by decide
@[simp] theorem mLo2_ne_mP01 : mLo2 ≠ mP01 := by decide
@[simp] theorem mLo2_ne_mP10 : mLo2 ≠ mP10 := by decide
@[simp] theorem mLo2_ne_mP11 : mLo2 ≠ mP11 := by decide
@[simp] theorem mLo2_ne_mMd : mLo2 ≠ mMd := by decide
@[simp] theorem mLo2_ne_mM1 : mLo2 ≠ mM1 := by decide
@[simp] theorem mLo2_ne_mLo1 : mLo2 ≠ mLo1 := by decide
@[simp] theorem mLo2_ne_mC1 : mLo2 ≠ mC1 := by decide
@[simp] theorem mLo2_ne_mHi1 : mLo2 ≠ mHi1 := by decide
@[simp] theorem mLo2_ne_mC2 : mLo2 ≠ mC2 := by decide
@[simp] theorem mLo2_ne_mLo3 : mLo2 ≠ mLo3 := by decide
@[simp] theorem mLo2_ne_mC3 : mLo2 ≠ mC3 := by decide
@[simp] theorem mLo2_ne_mHi3 : mLo2 ≠ mHi3 := by decide
@[simp] theorem mLo2_ne_mK : mLo2 ≠ mK := by decide
@[simp] theorem mLo2_ne_mL : mLo2 ≠ mL := by decide
@[simp] theorem mC2_ne_mX : mC2 ≠ mX := by decide
@[simp] theorem mC2_ne_mY : mC2 ≠ mY := by decide
@[simp] theorem mC2_ne_mLa : mC2 ≠ mLa := by decide
@[simp] theorem mC2_ne_mLb : mC2 ≠ mLb := by decide
@[simp] theorem mC2_ne_mN : mC2 ≠ mN := by decide
@[simp] theorem mC2_ne_mO : mC2 ≠ mO := by decide
@[simp] theorem mC2_ne_mQz : mC2 ≠ mQz := by decide
@[simp] theorem mC2_ne_mZi : mC2 ≠ mZi := by decide
@[simp] theorem mC2_ne_mI : mC2 ≠ mI := by decide
@[simp] theorem mC2_ne_mJ : mC2 ≠ mJ := by decide
@[simp] theorem mC2_ne_mQa : mC2 ≠ mQa := by decide
@[simp] theorem mC2_ne_mQb : mC2 ≠ mQb := by decide
@[simp] theorem mC2_ne_mQr : mC2 ≠ mQr := by decide
@[simp] theorem mC2_ne_mQr0 : mC2 ≠ mQr0 := by decide
@[simp] theorem mC2_ne_mU : mC2 ≠ mU := by decide
@[simp] theorem mC2_ne_mV : mC2 ≠ mV := by decide
@[simp] theorem mC2_ne_mR : mC2 ≠ mR := by decide
@[simp] theorem mC2_ne_mC : mC2 ≠ mC := by decide
@[simp] theorem mC2_ne_mA0 : mC2 ≠ mA0 := by decide
@[simp] theorem mC2_ne_mA1 : mC2 ≠ mA1 := by decide
@[simp] theorem mC2_ne_mB0 : mC2 ≠ mB0 := by decide
@[simp] theorem mC2_ne_mB1 : mC2 ≠ mB1 := by decide
@[simp] theorem mC2_ne_mP00 : mC2 ≠ mP00 := by decide
@[simp] theorem mC2_ne_mP01 : mC2 ≠ mP01 := by decide
@[simp] theorem mC2_ne_mP10 : mC2 ≠ mP10 := by decide
@[simp] theorem mC2_ne_mP11 : mC2 ≠ mP11 := by decide
@[simp] theorem mC2_ne_mMd : mC2 ≠ mMd := by decide
@[simp] theorem mC2_ne_mM1 : mC2 ≠ mM1 := by decide
@[simp] theorem mC2_ne_mLo1 : mC2 ≠ mLo1 := by decide
@[simp] theorem mC2_ne_mC1 : mC2 ≠ mC1 := by decide
@[simp] theorem mC2_ne_mHi1 : mC2 ≠ mHi1 := by decide
@[simp] theorem mC2_ne_mLo2 : mC2 ≠ mLo2 := by decide
@[simp] theorem mC2_ne_mLo3 : mC2 ≠ mLo3 := by decide
@[simp] theorem mC2_ne_mC3 : mC2 ≠ mC3 := by decide
@[simp] theorem mC2_ne_mHi3 : mC2 ≠ mHi3 := by decide
@[simp] theorem mC2_ne_mK : mC2 ≠ mK := by decide
@[simp] theorem mC2_ne_mL : mC2 ≠ mL := by decide
@[simp] theorem mLo3_ne_mX : mLo3 ≠ mX := by decide
@[simp] theorem mLo3_ne_mY : mLo3 ≠ mY := by decide
@[simp] theorem mLo3_ne_mLa : mLo3 ≠ mLa := by decide
@[simp] theorem mLo3_ne_mLb : mLo3 ≠ mLb := by decide
@[simp] theorem mLo3_ne_mN : mLo3 ≠ mN := by decide
@[simp] theorem mLo3_ne_mO : mLo3 ≠ mO := by decide
@[simp] theorem mLo3_ne_mQz : mLo3 ≠ mQz := by decide
@[simp] theorem mLo3_ne_mZi : mLo3 ≠ mZi := by decide
@[simp] theorem mLo3_ne_mI : mLo3 ≠ mI := by decide
@[simp] theorem mLo3_ne_mJ : mLo3 ≠ mJ := by decide
@[simp] theorem mLo3_ne_mQa : mLo3 ≠ mQa := by decide
@[simp] theorem mLo3_ne_mQb : mLo3 ≠ mQb := by decide
@[simp] theorem mLo3_ne_mQr : mLo3 ≠ mQr := by decide
@[simp] theorem mLo3_ne_mQr0 : mLo3 ≠ mQr0 := by decide
@[simp] theorem mLo3_ne_mU : mLo3 ≠ mU := by decide
@[simp] theorem mLo3_ne_mV : mLo3 ≠ mV := by decide
@[simp] theorem mLo3_ne_mR : mLo3 ≠ mR := by decide
@[simp] theorem mLo3_ne_mC : mLo3 ≠ mC := by decide
@[simp] theorem mLo3_ne_mA0 : mLo3 ≠ mA0 := by decide
@[simp] theorem mLo3_ne_mA1 : mLo3 ≠ mA1 := by decide
@[simp] theorem mLo3_ne_mB0 : mLo3 ≠ mB0 := by decide
@[simp] theorem mLo3_ne_mB1 : mLo3 ≠ mB1 := by decide
@[simp] theorem mLo3_ne_mP00 : mLo3 ≠ mP00 := by decide
@[simp] theorem mLo3_ne_mP01 : mLo3 ≠ mP01 := by decide
@[simp] theorem mLo3_ne_mP10 : mLo3 ≠ mP10 := by decide
@[simp] theorem mLo3_ne_mP11 : mLo3 ≠ mP11 := by decide
@[simp] theorem mLo3_ne_mMd : mLo3 ≠ mMd := by decide
@[simp] theorem mLo3_ne_mM1 : mLo3 ≠ mM1 := by decide
@[simp] theorem mLo3_ne_mLo1 : mLo3 ≠ mLo1 := by decide
@[simp] theorem mLo3_ne_mC1 : mLo3 ≠ mC1 := by decide
@[simp] theorem mLo3_ne_mHi1 : mLo3 ≠ mHi1 := by decide
@[simp] theorem mLo3_ne_mLo2 : mLo3 ≠ mLo2 := by decide
@[simp] theorem mLo3_ne_mC2 : mLo3 ≠ mC2 := by decide
@[simp] theorem mLo3_ne_mC3 : mLo3 ≠ mC3 := by decide
@[simp] theorem mLo3_ne_mHi3 : mLo3 ≠ mHi3 := by decide
@[simp] theorem mLo3_ne_mK : mLo3 ≠ mK := by decide
@[simp] theorem mLo3_ne_mL : mLo3 ≠ mL := by decide
@[simp] theorem mC3_ne_mX : mC3 ≠ mX := by decide
@[simp] theorem mC3_ne_mY : mC3 ≠ mY := by decide
@[simp] theorem mC3_ne_mLa : mC3 ≠ mLa := by decide
@[simp] theorem mC3_ne_mLb : mC3 ≠ mLb := by decide
@[simp] theorem mC3_ne_mN : mC3 ≠ mN := by decide
@[simp] theorem mC3_ne_mO : mC3 ≠ mO := by decide
@[simp] theorem mC3_ne_mQz : mC3 ≠ mQz := by decide
@[simp] theorem mC3_ne_mZi : mC3 ≠ mZi := by decide
@[simp] theorem mC3_ne_mI : mC3 ≠ mI := by decide
@[simp] theorem mC3_ne_mJ : mC3 ≠ mJ := by decide
@[simp] theorem mC3_ne_mQa : mC3 ≠ mQa := by decide
@[simp] theorem mC3_ne_mQb : mC3 ≠ mQb := by decide
@[simp] theorem mC3_ne_mQr : mC3 ≠ mQr := by decide
@[simp] theorem mC3_ne_mQr0 : mC3 ≠ mQr0 := by decide
@[simp] theorem mC3_ne_mU : mC3 ≠ mU := by decide
@[simp] theorem mC3_ne_mV : mC3 ≠ mV := by decide
@[simp] theorem mC3_ne_mR : mC3 ≠ mR := by decide
@[simp] theorem mC3_ne_mC : mC3 ≠ mC := by decide
@[simp] theorem mC3_ne_mA0 : mC3 ≠ mA0 := by decide
@[simp] theorem mC3_ne_mA1 : mC3 ≠ mA1 := by decide
@[simp] theorem mC3_ne_mB0 : mC3 ≠ mB0 := by decide
@[simp] theorem mC3_ne_mB1 : mC3 ≠ mB1 := by decide
@[simp] theorem mC3_ne_mP00 : mC3 ≠ mP00 := by decide
@[simp] theorem mC3_ne_mP01 : mC3 ≠ mP01 := by decide
@[simp] theorem mC3_ne_mP10 : mC3 ≠ mP10 := by decide
@[simp] theorem mC3_ne_mP11 : mC3 ≠ mP11 := by decide
@[simp] theorem mC3_ne_mMd : mC3 ≠ mMd := by decide
@[simp] theorem mC3_ne_mM1 : mC3 ≠ mM1 := by decide
@[simp] theorem mC3_ne_mLo1 : mC3 ≠ mLo1 := by decide
@[simp] theorem mC3_ne_mC1 : mC3 ≠ mC1 := by decide
@[simp] theorem mC3_ne_mHi1 : mC3 ≠ mHi1 := by decide
@[simp] theorem mC3_ne_mLo2 : mC3 ≠ mLo2 := by decide
@[simp] theorem mC3_ne_mC2 : mC3 ≠ mC2 := by decide
@[simp] theorem mC3_ne_mLo3 : mC3 ≠ mLo3 := by decide
@[simp] theorem mC3_ne_mHi3 : mC3 ≠ mHi3 := by decide
@[simp] theorem mC3_ne_mK : mC3 ≠ mK := by decide
@[simp] theorem mC3_ne_mL : mC3 ≠ mL := by decide
@[simp] theorem mHi3_ne_mX : mHi3 ≠ mX := by decide
@[simp] theorem mHi3_ne_mY : mHi3 ≠ mY := by decide
@[simp] theorem mHi3_ne_mLa : mHi3 ≠ mLa := by decide
@[simp] theorem mHi3_ne_mLb : mHi3 ≠ mLb := by decide
@[simp] theorem mHi3_ne_mN : mHi3 ≠ mN := by decide
@[simp] theorem mHi3_ne_mO : mHi3 ≠ mO := by decide
@[simp] theorem mHi3_ne_mQz : mHi3 ≠ mQz := by decide
@[simp] theorem mHi3_ne_mZi : mHi3 ≠ mZi := by decide
@[simp] theorem mHi3_ne_mI : mHi3 ≠ mI := by decide
@[simp] theorem mHi3_ne_mJ : mHi3 ≠ mJ := by decide
@[simp] theorem mHi3_ne_mQa : mHi3 ≠ mQa := by decide
@[simp] theorem mHi3_ne_mQb : mHi3 ≠ mQb := by decide
@[simp] theorem mHi3_ne_mQr : mHi3 ≠ mQr := by decide
@[simp] theorem mHi3_ne_mQr0 : mHi3 ≠ mQr0 := by decide
@[simp] theorem mHi3_ne_mU : mHi3 ≠ mU := by decide
@[simp] theorem mHi3_ne_mV : mHi3 ≠ mV := by decide
@[simp] theorem mHi3_ne_mR : mHi3 ≠ mR := by decide
@[simp] theorem mHi3_ne_mC : mHi3 ≠ mC := by decide
@[simp] theorem mHi3_ne_mA0 : mHi3 ≠ mA0 := by decide
@[simp] theorem mHi3_ne_mA1 : mHi3 ≠ mA1 := by decide
@[simp] theorem mHi3_ne_mB0 : mHi3 ≠ mB0 := by decide
@[simp] theorem mHi3_ne_mB1 : mHi3 ≠ mB1 := by decide
@[simp] theorem mHi3_ne_mP00 : mHi3 ≠ mP00 := by decide
@[simp] theorem mHi3_ne_mP01 : mHi3 ≠ mP01 := by decide
@[simp] theorem mHi3_ne_mP10 : mHi3 ≠ mP10 := by decide
@[simp] theorem mHi3_ne_mP11 : mHi3 ≠ mP11 := by decide
@[simp] theorem mHi3_ne_mMd : mHi3 ≠ mMd := by decide
@[simp] theorem mHi3_ne_mM1 : mHi3 ≠ mM1 := by decide
@[simp] theorem mHi3_ne_mLo1 : mHi3 ≠ mLo1 := by decide
@[simp] theorem mHi3_ne_mC1 : mHi3 ≠ mC1 := by decide
@[simp] theorem mHi3_ne_mHi1 : mHi3 ≠ mHi1 := by decide
@[simp] theorem mHi3_ne_mLo2 : mHi3 ≠ mLo2 := by decide
@[simp] theorem mHi3_ne_mC2 : mHi3 ≠ mC2 := by decide
@[simp] theorem mHi3_ne_mLo3 : mHi3 ≠ mLo3 := by decide
@[simp] theorem mHi3_ne_mC3 : mHi3 ≠ mC3 := by decide
@[simp] theorem mHi3_ne_mK : mHi3 ≠ mK := by decide
@[simp] theorem mHi3_ne_mL : mHi3 ≠ mL := by decide
@[simp] theorem mK_ne_mX : mK ≠ mX := by decide
@[simp] theorem mK_ne_mY : mK ≠ mY := by decide
@[simp] theorem mK_ne_mLa : mK ≠ mLa := by decide
@[simp] theorem mK_ne_mLb : mK ≠ mLb := by decide
@[simp] theorem mK_ne_mN : mK ≠ mN := by decide
@[simp] theorem mK_ne_mO : mK ≠ mO := by decide
@[simp] theorem mK_ne_mQz : mK ≠ mQz := by decide
@[simp] theorem mK_ne_mZi : mK ≠ mZi := by decide
@[simp] theorem mK_ne_mI : mK ≠ mI := by decide
@[simp] theorem mK_ne_mJ : mK ≠ mJ := by decide
@[simp] theorem mK_ne_mQa : mK ≠ mQa := by decide
@[simp] theorem mK_ne_mQb : mK ≠ mQb := by decide
@[simp] theorem mK_ne_mQr : mK ≠ mQr := by decide
@[simp] theorem mK_ne_mQr0 : mK ≠ mQr0 := by decide
@[simp] theorem mK_ne_mU : mK ≠ mU := by decide
@[simp] theorem mK_ne_mV : mK ≠ mV := by decide
@[simp] theorem mK_ne_mR : mK ≠ mR := by decide
@[simp] theorem mK_ne_mC : mK ≠ mC := by decide
@[simp] theorem mK_ne_mA0 : mK ≠ mA0 := by decide
@[simp] theorem mK_ne_mA1 : mK ≠ mA1 := by decide
@[simp] theorem mK_ne_mB0 : mK ≠ mB0 := by decide
@[simp] theorem mK_ne_mB1 : mK ≠ mB1 := by decide
@[simp] theorem mK_ne_mP00 : mK ≠ mP00 := by decide
@[simp] theorem mK_ne_mP01 : mK ≠ mP01 := by decide
@[simp] theorem mK_ne_mP10 : mK ≠ mP10 := by decide
@[simp] theorem mK_ne_mP11 : mK ≠ mP11 := by decide
@[simp] theorem mK_ne_mMd : mK ≠ mMd := by decide
@[simp] theorem mK_ne_mM1 : mK ≠ mM1 := by decide
@[simp] theorem mK_ne_mLo1 : mK ≠ mLo1 := by decide
@[simp] theorem mK_ne_mC1 : mK ≠ mC1 := by decide
@[simp] theorem mK_ne_mHi1 : mK ≠ mHi1 := by decide
@[simp] theorem mK_ne_mLo2 : mK ≠ mLo2 := by decide
@[simp] theorem mK_ne_mC2 : mK ≠ mC2 := by decide
@[simp] theorem mK_ne_mLo3 : mK ≠ mLo3 := by decide
@[simp] theorem mK_ne_mC3 : mK ≠ mC3 := by decide
@[simp] theorem mK_ne_mHi3 : mK ≠ mHi3 := by decide
@[simp] theorem mK_ne_mL : mK ≠ mL := by decide
@[simp] theorem mL_ne_mX : mL ≠ mX := by decide
@[simp] theorem mL_ne_mY : mL ≠ mY := by decide
@[simp] theorem mL_ne_mLa : mL ≠ mLa := by decide
@[simp] theorem mL_ne_mLb : mL ≠ mLb := by decide
@[simp] theorem mL_ne_mN : mL ≠ mN := by decide
@[simp] theorem mL_ne_mO : mL ≠ mO := by decide
@[simp] theorem mL_ne_mQz : mL ≠ mQz := by decide
@[simp] theorem mL_ne_mZi : mL ≠ mZi := by decide
@[simp] theorem mL_ne_mI : mL ≠ mI := by decide
@[simp] theorem mL_ne_mJ : mL ≠ mJ := by decide
@[simp] theorem mL_ne_mQa : mL ≠ mQa := by decide
@[simp] theorem mL_ne_mQb : mL ≠ mQb := by decide
@[simp] theorem mL_ne_mQr : mL ≠ mQr := by decide
@[simp] theorem mL_ne_mQr0 : mL ≠ mQr0 := by decide
@[simp] theorem mL_ne_mU : mL ≠ mU := by decide
@[simp] theorem mL_ne_mV : mL ≠ mV := by decide
@[simp] theorem mL_ne_mR : mL ≠ mR := by decide
@[simp] theorem mL_ne_mC : mL ≠ mC := by decide
@[simp] theorem mL_ne_mA0 : mL ≠ mA0 := by decide
@[simp] theorem mL_ne_mA1 : mL ≠ mA1 := by decide
@[simp] theorem mL_ne_mB0 : mL ≠ mB0 := by decide
@[simp] theorem mL_ne_mB1 : mL ≠ mB1 := by decide
@[simp] theorem mL_ne_mP00 : mL ≠ mP00 := by decide
@[simp] theorem mL_ne_mP01 : mL ≠ mP01 := by decide
@[simp] theorem mL_ne_mP10 : mL ≠ mP10 := by decide
@[simp] theorem mL_ne_mP11 : mL ≠ mP11 := by decide
@[simp] theorem mL_ne_mMd : mL ≠ mMd := by decide
@[simp] theorem mL_ne_mM1 : mL ≠ mM1 := by decide
@[simp] theorem mL_ne_mLo1 : mL ≠ mLo1 := by decide
@[simp] theorem mL_ne_mC1 : mL ≠ mC1 := by decide
@[simp] theorem mL_ne_mHi1 : mL ≠ mHi1 := by decide
@[simp] theorem mL_ne_mLo2 : mL ≠ mLo2 := by decide
@[simp] theorem mL_ne_mC2 : mL ≠ mC2 := by decide
@[simp] theorem mL_ne_mLo3 : mL ≠ mLo3 := by decide
@[simp] theorem mL_ne_mC3 : mL ≠ mC3 := by decide
@[simp] theorem mL_ne_mHi3 : mL ≠ mHi3 := by decide
@[simp] theorem mL_ne_mK : mL ≠ mK := by decide
@[simp] theorem mX_ne_lFl : mX ≠ lFl := by decide
@[simp] theorem lFl_ne_mX : lFl ≠ mX := by decide
@[simp] theorem mX_ne_lDh : mX ≠ lDh := by decide
@[simp] theorem lDh_ne_mX : lDh ≠ mX := by decide
@[simp] theorem mX_ne_lDt : mX ≠ lDt := by decide
@[simp] theorem lDt_ne_mX : lDt ≠ mX := by decide
@[simp] theorem mX_ne_lDg : mX ≠ lDg := by decide
@[simp] theorem lDg_ne_mX : lDg ≠ mX := by decide
@[simp] theorem mX_ne_lDi : mX ≠ lDi := by decide
@[simp] theorem lDi_ne_mX : lDi ≠ mX := by decide
@[simp] theorem mX_ne_lRp : mX ≠ lRp := by decide
@[simp] theorem lRp_ne_mX : lRp ≠ mX := by decide
@[simp] theorem mX_ne_lRn : mX ≠ lRn := by decide
@[simp] theorem lRn_ne_mX : lRn ≠ mX := by decide
@[simp] theorem mX_ne_lFle : mX ≠ lFle := by decide
@[simp] theorem lFle_ne_mX : lFle ≠ mX := by decide
@[simp] theorem mX_ne_lDir : mX ≠ lDir := by decide
@[simp] theorem lDir_ne_mX : lDir ≠ mX := by decide
@[simp] theorem mX_ne_lFln : mX ≠ lFln := by decide
@[simp] theorem lFln_ne_mX : lFln ≠ mX := by decide
@[simp] theorem mX_ne_lFll : mX ≠ lFll := by decide
@[simp] theorem lFll_ne_mX : lFll ≠ mX := by decide
@[simp] theorem mX_ne_lFls : mX ≠ lFls := by decide
@[simp] theorem lFls_ne_mX : lFls ≠ mX := by decide
@[simp] theorem mX_ne_lKb : mX ≠ lKb := by decide
@[simp] theorem lKb_ne_mX : lKb ≠ mX := by decide
@[simp] theorem mY_ne_lFl : mY ≠ lFl := by decide
@[simp] theorem lFl_ne_mY : lFl ≠ mY := by decide
@[simp] theorem mY_ne_lDh : mY ≠ lDh := by decide
@[simp] theorem lDh_ne_mY : lDh ≠ mY := by decide
@[simp] theorem mY_ne_lDt : mY ≠ lDt := by decide
@[simp] theorem lDt_ne_mY : lDt ≠ mY := by decide
@[simp] theorem mY_ne_lDg : mY ≠ lDg := by decide
@[simp] theorem lDg_ne_mY : lDg ≠ mY := by decide
@[simp] theorem mY_ne_lDi : mY ≠ lDi := by decide
@[simp] theorem lDi_ne_mY : lDi ≠ mY := by decide
@[simp] theorem mY_ne_lRp : mY ≠ lRp := by decide
@[simp] theorem lRp_ne_mY : lRp ≠ mY := by decide
@[simp] theorem mY_ne_lRn : mY ≠ lRn := by decide
@[simp] theorem lRn_ne_mY : lRn ≠ mY := by decide
@[simp] theorem mY_ne_lFle : mY ≠ lFle := by decide
@[simp] theorem lFle_ne_mY : lFle ≠ mY := by decide
@[simp] theorem mY_ne_lDir : mY ≠ lDir := by decide
@[simp] theorem lDir_ne_mY : lDir ≠ mY := by decide
@[simp] theorem mY_ne_lFln : mY ≠ lFln := by decide
@[simp] theorem lFln_ne_mY : lFln ≠ mY := by decide
@[simp] theorem mY_ne_lFll : mY ≠ lFll := by decide
@[simp] theorem lFll_ne_mY : lFll ≠ mY := by decide
@[simp] theorem mY_ne_lFls : mY ≠ lFls := by decide
@[simp] theorem lFls_ne_mY : lFls ≠ mY := by decide
@[simp] theorem mY_ne_lKb : mY ≠ lKb := by decide
@[simp] theorem lKb_ne_mY : lKb ≠ mY := by decide
@[simp] theorem mLa_ne_lFl : mLa ≠ lFl := by decide
@[simp] theorem lFl_ne_mLa : lFl ≠ mLa := by decide
@[simp] theorem mLa_ne_lDh : mLa ≠ lDh := by decide
@[simp] theorem lDh_ne_mLa : lDh ≠ mLa := by decide
@[simp] theorem mLa_ne_lDt : mLa ≠ lDt := by decide
@[simp] theorem lDt_ne_mLa : lDt ≠ mLa := by decide
@[simp] theorem mLa_ne_lDg : mLa ≠ lDg := by decide
@[simp] theorem lDg_ne_mLa : lDg ≠ mLa := by decide
@[simp] theorem mLa_ne_lDi : mLa ≠ lDi := by decide
@[simp] theorem lDi_ne_mLa : lDi ≠ mLa := by decide
@[simp] theorem mLa_ne_lRp : mLa ≠ lRp := by decide
@[simp] theorem lRp_ne_mLa : lRp ≠ mLa := by decide
@[simp] theorem mLa_ne_lRn : mLa ≠ lRn := by decide
@[simp] theorem lRn_ne_mLa : lRn ≠ mLa := by decide
@[simp] theorem mLa_ne_lFle : mLa ≠ lFle := by decide
@[simp] theorem lFle_ne_mLa : lFle ≠ mLa := by decide
@[simp] theorem mLa_ne_lDir : mLa ≠ lDir := by decide
@[simp] theorem lDir_ne_mLa : lDir ≠ mLa := by decide
@[simp] theorem mLa_ne_lFln : mLa ≠ lFln := by decide
@[simp] theorem lFln_ne_mLa : lFln ≠ mLa := by decide
@[simp] theorem mLa_ne_lFll : mLa ≠ lFll := by decide
@[simp] theorem lFll_ne_mLa : lFll ≠ mLa := by decide
@[simp] theorem mLa_ne_lFls : mLa ≠ lFls := by decide
@[simp] theorem lFls_ne_mLa : lFls ≠ mLa := by decide
@[simp] theorem mLa_ne_lKb : mLa ≠ lKb := by decide
@[simp] theorem lKb_ne_mLa : lKb ≠ mLa := by decide
@[simp] theorem mLb_ne_lFl : mLb ≠ lFl := by decide
@[simp] theorem lFl_ne_mLb : lFl ≠ mLb := by decide
@[simp] theorem mLb_ne_lDh : mLb ≠ lDh := by decide
@[simp] theorem lDh_ne_mLb : lDh ≠ mLb := by decide
@[simp] theorem mLb_ne_lDt : mLb ≠ lDt := by decide
@[simp] theorem lDt_ne_mLb : lDt ≠ mLb := by decide
@[simp] theorem mLb_ne_lDg : mLb ≠ lDg := by decide
@[simp] theorem lDg_ne_mLb : lDg ≠ mLb := by decide
@[simp] theorem mLb_ne_lDi : mLb ≠ lDi := by decide
@[simp] theorem lDi_ne_mLb : lDi ≠ mLb := by decide
@[simp] theorem mLb_ne_lRp : mLb ≠ lRp := by decide
@[simp] theorem lRp_ne_mLb : lRp ≠ mLb := by decide
@[simp] theorem mLb_ne_lRn : mLb ≠ lRn := by decide
@[simp] theorem lRn_ne_mLb : lRn ≠ mLb := by decide
@[simp] theorem mLb_ne_lFle : mLb ≠ lFle := by decide
@[simp] theorem lFle_ne_mLb : lFle ≠ mLb := by decide
@[simp] theorem mLb_ne_lDir : mLb ≠ lDir := by decide
@[simp] theorem lDir_ne_mLb : lDir ≠ mLb := by decide
@[simp] theorem mLb_ne_lFln : mLb ≠ lFln := by decide
@[simp] theorem lFln_ne_mLb : lFln ≠ mLb := by decide
@[simp] theorem mLb_ne_lFll : mLb ≠ lFll := by decide
@[simp] theorem lFll_ne_mLb : lFll ≠ mLb := by decide
@[simp] theorem mLb_ne_lFls : mLb ≠ lFls := by decide
@[simp] theorem lFls_ne_mLb : lFls ≠ mLb := by decide
@[simp] theorem mLb_ne_lKb : mLb ≠ lKb := by decide
@[simp] theorem lKb_ne_mLb : lKb ≠ mLb := by decide
@[simp] theorem mN_ne_lFl : mN ≠ lFl := by decide
@[simp] theorem lFl_ne_mN : lFl ≠ mN := by decide
@[simp] theorem mN_ne_lDh : mN ≠ lDh := by decide
@[simp] theorem lDh_ne_mN : lDh ≠ mN := by decide
@[simp] theorem mN_ne_lDt : mN ≠ lDt := by decide
@[simp] theorem lDt_ne_mN : lDt ≠ mN := by decide
@[simp] theorem mN_ne_lDg : mN ≠ lDg := by decide
@[simp] theorem lDg_ne_mN : lDg ≠ mN := by decide
@[simp] theorem mN_ne_lDi : mN ≠ lDi := by decide
@[simp] theorem lDi_ne_mN : lDi ≠ mN := by decide
@[simp] theorem mN_ne_lRp : mN ≠ lRp := by decide
@[simp] theorem lRp_ne_mN : lRp ≠ mN := by decide
@[simp] theorem mN_ne_lRn : mN ≠ lRn := by decide
@[simp] theorem lRn_ne_mN : lRn ≠ mN := by decide
@[simp] theorem mN_ne_lFle : mN ≠ lFle := by decide
@[simp] theorem lFle_ne_mN : lFle ≠ mN := by decide
@[simp] theorem mN_ne_lDir : mN ≠ lDir := by decide
@[simp] theorem lDir_ne_mN : lDir ≠ mN := by decide
@[simp] theorem mN_ne_lFln : mN ≠ lFln := by decide
@[simp] theorem lFln_ne_mN : lFln ≠ mN := by decide
@[simp] theorem mN_ne_lFll : mN ≠ lFll := by decide
@[simp] theorem lFll_ne_mN : lFll ≠ mN := by decide
@[simp] theorem mN_ne_lFls : mN ≠ lFls := by decide
@[simp] theorem lFls_ne_mN : lFls ≠ mN := by decide
@[simp] theorem mN_ne_lKb : mN ≠ lKb := by decide
@[simp] theorem lKb_ne_mN : lKb ≠ mN := by decide
@[simp] theorem mO_ne_lFl : mO ≠ lFl := by decide
@[simp] theorem lFl_ne_mO : lFl ≠ mO := by decide
@[simp] theorem mO_ne_lDh : mO ≠ lDh := by decide
@[simp] theorem lDh_ne_mO : lDh ≠ mO := by decide
@[simp] theorem mO_ne_lDt : mO ≠ lDt := by decide
@[simp] theorem lDt_ne_mO : lDt ≠ mO := by decide
@[simp] theorem mO_ne_lDg : mO ≠ lDg := by decide
@[simp] theorem lDg_ne_mO : lDg ≠ mO := by decide
@[simp] theorem mO_ne_lDi : mO ≠ lDi := by decide
@[simp] theorem lDi_ne_mO : lDi ≠ mO := by decide
@[simp] theorem mO_ne_lRp : mO ≠ lRp := by decide
@[simp] theorem lRp_ne_mO : lRp ≠ mO := by decide
@[simp] theorem mO_ne_lRn : mO ≠ lRn := by decide
@[simp] theorem lRn_ne_mO : lRn ≠ mO := by decide
@[simp] theorem mO_ne_lFle : mO ≠ lFle := by decide
@[simp] theorem lFle_ne_mO : lFle ≠ mO := by decide
@[simp] theorem mO_ne_lDir : mO ≠ lDir := by decide
@[simp] theorem lDir_ne_mO : lDir ≠ mO := by decide
@[simp] theorem mO_ne_lFln : mO ≠ lFln := by decide
@[simp] theorem lFln_ne_mO : lFln ≠ mO := by decide
@[simp] theorem mO_ne_lFll : mO ≠ lFll := by decide
@[simp] theorem lFll_ne_mO : lFll ≠ mO := by decide
@[simp] theorem mO_ne_lFls : mO ≠ lFls := by decide
@[simp] theorem lFls_ne_mO : lFls ≠ mO := by decide
@[simp] theorem mO_ne_lKb : mO ≠ lKb := by decide
@[simp] theorem lKb_ne_mO : lKb ≠ mO := by decide
@[simp] theorem mQz_ne_lFl : mQz ≠ lFl := by decide
@[simp] theorem lFl_ne_mQz : lFl ≠ mQz := by decide
@[simp] theorem mQz_ne_lDh : mQz ≠ lDh := by decide
@[simp] theorem lDh_ne_mQz : lDh ≠ mQz := by decide
@[simp] theorem mQz_ne_lDt : mQz ≠ lDt := by decide
@[simp] theorem lDt_ne_mQz : lDt ≠ mQz := by decide
@[simp] theorem mQz_ne_lDg : mQz ≠ lDg := by decide
@[simp] theorem lDg_ne_mQz : lDg ≠ mQz := by decide
@[simp] theorem mQz_ne_lDi : mQz ≠ lDi := by decide
@[simp] theorem lDi_ne_mQz : lDi ≠ mQz := by decide
@[simp] theorem mQz_ne_lRp : mQz ≠ lRp := by decide
@[simp] theorem lRp_ne_mQz : lRp ≠ mQz := by decide
@[simp] theorem mQz_ne_lRn : mQz ≠ lRn := by decide
@[simp] theorem lRn_ne_mQz : lRn ≠ mQz := by decide
@[simp] theorem mQz_ne_lFle : mQz ≠ lFle := by decide
@[simp] theorem lFle_ne_mQz : lFle ≠ mQz := by decide
@[simp] theorem mQz_ne_lDir : mQz ≠ lDir := by decide
@[simp] theorem lDir_ne_mQz : lDir ≠ mQz := by decide
@[simp] theorem mQz_ne_lFln : mQz ≠ lFln := by decide
@[simp] theorem lFln_ne_mQz : lFln ≠ mQz := by decide
@[simp] theorem mQz_ne_lFll : mQz ≠ lFll := by decide
@[simp] theorem lFll_ne_mQz : lFll ≠ mQz := by decide
@[simp] theorem mQz_ne_lFls : mQz ≠ lFls := by decide
@[simp] theorem lFls_ne_mQz : lFls ≠ mQz := by decide
@[simp] theorem mQz_ne_lKb : mQz ≠ lKb := by decide
@[simp] theorem lKb_ne_mQz : lKb ≠ mQz := by decide
@[simp] theorem mZi_ne_lFl : mZi ≠ lFl := by decide
@[simp] theorem lFl_ne_mZi : lFl ≠ mZi := by decide
@[simp] theorem mZi_ne_lDh : mZi ≠ lDh := by decide
@[simp] theorem lDh_ne_mZi : lDh ≠ mZi := by decide
@[simp] theorem mZi_ne_lDt : mZi ≠ lDt := by decide
@[simp] theorem lDt_ne_mZi : lDt ≠ mZi := by decide
@[simp] theorem mZi_ne_lDg : mZi ≠ lDg := by decide
@[simp] theorem lDg_ne_mZi : lDg ≠ mZi := by decide
@[simp] theorem mZi_ne_lDi : mZi ≠ lDi := by decide
@[simp] theorem lDi_ne_mZi : lDi ≠ mZi := by decide
@[simp] theorem mZi_ne_lRp : mZi ≠ lRp := by decide
@[simp] theorem lRp_ne_mZi : lRp ≠ mZi := by decide
@[simp] theorem mZi_ne_lRn : mZi ≠ lRn := by decide
@[simp] theorem lRn_ne_mZi : lRn ≠ mZi := by decide
@[simp] theorem mZi_ne_lFle : mZi ≠ lFle := by decide
@[simp] theorem lFle_ne_mZi : lFle ≠ mZi := by decide
@[simp] theorem mZi_ne_lDir : mZi ≠ lDir := by decide
@[simp] theorem lDir_ne_mZi : lDir ≠ mZi := by decide
@[simp] theorem mZi_ne_lFln : mZi ≠ lFln := by decide
@[simp] theorem lFln_ne_mZi : lFln ≠ mZi := by decide
@[simp] theorem mZi_ne_lFll : mZi ≠ lFll := by decide
@[simp] theorem lFll_ne_mZi : lFll ≠ mZi := by decide
@[simp] theorem mZi_ne_lFls : mZi ≠ lFls := by decide
@[simp] theorem lFls_ne_mZi : lFls ≠ mZi := by decide
@[simp] theorem mZi_ne_lKb : mZi ≠ lKb := by decide
@[simp] theorem lKb_ne_mZi : lKb ≠ mZi := by decide
@[simp] theorem mI_ne_lFl : mI ≠ lFl := by decide
@[simp] theorem lFl_ne_mI : lFl ≠ mI := by decide
@[simp] theorem mI_ne_lDh : mI ≠ lDh := by decide
@[simp] theorem lDh_ne_mI : lDh ≠ mI := by decide
@[simp] theorem mI_ne_lDt : mI ≠ lDt := by decide
@[simp] theorem lDt_ne_mI : lDt ≠ mI := by decide
@[simp] theorem mI_ne_lDg : mI ≠ lDg := by decide
@[simp] theorem lDg_ne_mI : lDg ≠ mI := by decide
@[simp] theorem mI_ne_lDi : mI ≠ lDi := by decide
@[simp] theorem lDi_ne_mI : lDi ≠ mI := by decide
@[simp] theorem mI_ne_lRp : mI ≠ lRp := by decide
@[simp] theorem lRp_ne_mI : lRp ≠ mI := by decide
@[simp] theorem mI_ne_lRn : mI ≠ lRn := by decide
@[simp] theorem lRn_ne_mI : lRn ≠ mI := by decide
@[simp] theorem mI_ne_lFle : mI ≠ lFle := by decide
@[simp] theorem lFle_ne_mI : lFle ≠ mI := by decide
@[simp] theorem mI_ne_lDir : mI ≠ lDir := by decide
@[simp] theorem lDir_ne_mI : lDir ≠ mI := by decide
@[simp] theorem mI_ne_lFln : mI ≠ lFln := by decide
@[simp] theorem lFln_ne_mI : lFln ≠ mI := by decide
@[simp] theorem mI_ne_lFll : mI ≠ lFll := by decide
@[simp] theorem lFll_ne_mI : lFll ≠ mI := by decide
@[simp] theorem mI_ne_lFls : mI ≠ lFls := by decide
@[simp] theorem lFls_ne_mI : lFls ≠ mI := by decide
@[simp] theorem mI_ne_lKb : mI ≠ lKb := by decide
@[simp] theorem lKb_ne_mI : lKb ≠ mI := by decide
@[simp] theorem mJ_ne_lFl : mJ ≠ lFl := by decide
@[simp] theorem lFl_ne_mJ : lFl ≠ mJ := by decide
@[simp] theorem mJ_ne_lDh : mJ ≠ lDh := by decide
@[simp] theorem lDh_ne_mJ : lDh ≠ mJ := by decide
@[simp] theorem mJ_ne_lDt : mJ ≠ lDt := by decide
@[simp] theorem lDt_ne_mJ : lDt ≠ mJ := by decide
@[simp] theorem mJ_ne_lDg : mJ ≠ lDg := by decide
@[simp] theorem lDg_ne_mJ : lDg ≠ mJ := by decide
@[simp] theorem mJ_ne_lDi : mJ ≠ lDi := by decide
@[simp] theorem lDi_ne_mJ : lDi ≠ mJ := by decide
@[simp] theorem mJ_ne_lRp : mJ ≠ lRp := by decide
@[simp] theorem lRp_ne_mJ : lRp ≠ mJ := by decide
@[simp] theorem mJ_ne_lRn : mJ ≠ lRn := by decide
@[simp] theorem lRn_ne_mJ : lRn ≠ mJ := by decide
@[simp] theorem mJ_ne_lFle : mJ ≠ lFle := by decide
@[simp] theorem lFle_ne_mJ : lFle ≠ mJ := by decide
@[simp] theorem mJ_ne_lDir : mJ ≠ lDir := by decide
@[simp] theorem lDir_ne_mJ : lDir ≠ mJ := by decide
@[simp] theorem mJ_ne_lFln : mJ ≠ lFln := by decide
@[simp] theorem lFln_ne_mJ : lFln ≠ mJ := by decide
@[simp] theorem mJ_ne_lFll : mJ ≠ lFll := by decide
@[simp] theorem lFll_ne_mJ : lFll ≠ mJ := by decide
@[simp] theorem mJ_ne_lFls : mJ ≠ lFls := by decide
@[simp] theorem lFls_ne_mJ : lFls ≠ mJ := by decide
@[simp] theorem mJ_ne_lKb : mJ ≠ lKb := by decide
@[simp] theorem lKb_ne_mJ : lKb ≠ mJ := by decide
@[simp] theorem mQa_ne_lFl : mQa ≠ lFl := by decide
@[simp] theorem lFl_ne_mQa : lFl ≠ mQa := by decide
@[simp] theorem mQa_ne_lDh : mQa ≠ lDh := by decide
@[simp] theorem lDh_ne_mQa : lDh ≠ mQa := by decide
@[simp] theorem mQa_ne_lDt : mQa ≠ lDt := by decide
@[simp] theorem lDt_ne_mQa : lDt ≠ mQa := by decide
@[simp] theorem mQa_ne_lDg : mQa ≠ lDg := by decide
@[simp] theorem lDg_ne_mQa : lDg ≠ mQa := by decide
@[simp] theorem mQa_ne_lDi : mQa ≠ lDi := by decide
@[simp] theorem lDi_ne_mQa : lDi ≠ mQa := by decide
@[simp] theorem mQa_ne_lRp : mQa ≠ lRp := by decide
@[simp] theorem lRp_ne_mQa : lRp ≠ mQa := by decide
@[simp] theorem mQa_ne_lRn : mQa ≠ lRn := by decide
@[simp] theorem lRn_ne_mQa : lRn ≠ mQa := by decide
@[simp] theorem mQa_ne_lFle : mQa ≠ lFle := by decide
@[simp] theorem lFle_ne_mQa : lFle ≠ mQa := by decide
@[simp] theorem mQa_ne_lDir : mQa ≠ lDir := by decide
@[simp] theorem lDir_ne_mQa : lDir ≠ mQa := by decide
@[simp] theorem mQa_ne_lFln : mQa ≠ lFln := by decide
@[simp] theorem lFln_ne_mQa : lFln ≠ mQa := by decide
@[simp] theorem mQa_ne_lFll : mQa ≠ lFll := by decide
@[simp] theorem lFll_ne_mQa : lFll ≠ mQa := by decide
@[simp] theorem mQa_ne_lFls : mQa ≠ lFls := by decide
@[simp] theorem lFls_ne_mQa : lFls ≠ mQa := by decide
@[simp] theorem mQa_ne_lKb : mQa ≠ lKb := by decide
@[simp] theorem lKb_ne_mQa : lKb ≠ mQa := by decide
@[simp] theorem mQb_ne_lFl : mQb ≠ lFl := by decide
@[simp] theorem lFl_ne_mQb : lFl ≠ mQb := by decide
@[simp] theorem mQb_ne_lDh : mQb ≠ lDh := by decide
@[simp] theorem lDh_ne_mQb : lDh ≠ mQb := by decide
@[simp] theorem mQb_ne_lDt : mQb ≠ lDt := by decide
@[simp] theorem lDt_ne_mQb : lDt ≠ mQb := by decide
@[simp] theorem mQb_ne_lDg : mQb ≠ lDg := by decide
@[simp] theorem lDg_ne_mQb : lDg ≠ mQb := by decide
@[simp] theorem mQb_ne_lDi : mQb ≠ lDi := by decide
@[simp] theorem lDi_ne_mQb : lDi ≠ mQb := by decide
@[simp] theorem mQb_ne_lRp : mQb ≠ lRp := by decide
@[simp] theorem lRp_ne_mQb : lRp ≠ mQb := by decide
@[simp] theorem mQb_ne_lRn : mQb ≠ lRn := by decide
@[simp] theorem lRn_ne_mQb : lRn ≠ mQb := by decide
@[simp] theorem mQb_ne_lFle : mQb ≠ lFle := by decide
@[simp] theorem lFle_ne_mQb : lFle ≠ mQb := by decide
@[simp] theorem mQb_ne_lDir : mQb ≠ lDir := by decide
@[simp] theorem lDir_ne_mQb : lDir ≠ mQb := by decide
@[simp] theorem mQb_ne_lFln : mQb ≠ lFln := by decide
@[simp] theorem lFln_ne_mQb : lFln ≠ mQb := by decide
@[simp] theorem mQb_ne_lFll : mQb ≠ lFll := by decide
@[simp] theorem lFll_ne_mQb : lFll ≠ mQb := by decide
@[simp] theorem mQb_ne_lFls : mQb ≠ lFls := by decide
@[simp] theorem lFls_ne_mQb : lFls ≠ mQb := by decide
@[simp] theorem mQb_ne_lKb : mQb ≠ lKb := by decide
@[simp] theorem lKb_ne_mQb : lKb ≠ mQb := by decide
@[simp] theorem mQr_ne_lFl : mQr ≠ lFl := by decide
@[simp] theorem lFl_ne_mQr : lFl ≠ mQr := by decide
@[simp] theorem mQr_ne_lDh : mQr ≠ lDh := by decide
@[simp] theorem lDh_ne_mQr : lDh ≠ mQr := by decide
@[simp] theorem mQr_ne_lDt : mQr ≠ lDt := by decide
@[simp] theorem lDt_ne_mQr : lDt ≠ mQr := by decide
@[simp] theorem mQr_ne_lDg : mQr ≠ lDg := by decide
@[simp] theorem lDg_ne_mQr : lDg ≠ mQr := by decide
@[simp] theorem mQr_ne_lDi : mQr ≠ lDi := by decide
@[simp] theorem lDi_ne_mQr : lDi ≠ mQr := by decide
@[simp] theorem mQr_ne_lRp : mQr ≠ lRp := by decide
@[simp] theorem lRp_ne_mQr : lRp ≠ mQr := by decide
@[simp] theorem mQr_ne_lRn : mQr ≠ lRn := by decide
@[simp] theorem lRn_ne_mQr : lRn ≠ mQr := by decide
@[simp] theorem mQr_ne_lFle : mQr ≠ lFle := by decide
@[simp] theorem lFle_ne_mQr : lFle ≠ mQr := by decide
@[simp] theorem mQr_ne_lDir : mQr ≠ lDir := by decide
@[simp] theorem lDir_ne_mQr : lDir ≠ mQr := by decide
@[simp] theorem mQr_ne_lFln : mQr ≠ lFln := by decide
@[simp] theorem lFln_ne_mQr : lFln ≠ mQr := by decide
@[simp] theorem mQr_ne_lFll : mQr ≠ lFll := by decide
@[simp] theorem lFll_ne_mQr : lFll ≠ mQr := by decide
@[simp] theorem mQr_ne_lFls : mQr ≠ lFls := by decide
@[simp] theorem lFls_ne_mQr : lFls ≠ mQr := by decide
@[simp] theorem mQr_ne_lKb : mQr ≠ lKb := by decide
@[simp] theorem lKb_ne_mQr : lKb ≠ mQr := by decide
@[simp] theorem mQr0_ne_lFl : mQr0 ≠ lFl := by decide
@[simp] theorem lFl_ne_mQr0 : lFl ≠ mQr0 := by decide
@[simp] theorem mQr0_ne_lDh : mQr0 ≠ lDh := by decide
@[simp] theorem lDh_ne_mQr0 : lDh ≠ mQr0 := by decide
@[simp] theorem mQr0_ne_lDt : mQr0 ≠ lDt := by decide
@[simp] theorem lDt_ne_mQr0 : lDt ≠ mQr0 := by decide
@[simp] theorem mQr0_ne_lDg : mQr0 ≠ lDg := by decide
@[simp] theorem lDg_ne_mQr0 : lDg ≠ mQr0 := by decide
@[simp] theorem mQr0_ne_lDi : mQr0 ≠ lDi := by decide
@[simp] theorem lDi_ne_mQr0 : lDi ≠ mQr0 := by decide
@[simp] theorem mQr0_ne_lRp : mQr0 ≠ lRp := by decide
@[simp] theorem lRp_ne_mQr0 : lRp ≠ mQr0 := by decide
@[simp] theorem mQr0_ne_lRn : mQr0 ≠ lRn := by decide
@[simp] theorem lRn_ne_mQr0 : lRn ≠ mQr0 := by decide
@[simp] theorem mQr0_ne_lFle : mQr0 ≠ lFle := by decide
@[simp] theorem lFle_ne_mQr0 : lFle ≠ mQr0 := by decide
@[simp] theorem mQr0_ne_lDir : mQr0 ≠ lDir := by decide
@[simp] theorem lDir_ne_mQr0 : lDir ≠ mQr0 := by decide
@[simp] theorem mQr0_ne_lFln : mQr0 ≠ lFln := by decide
@[simp] theorem lFln_ne_mQr0 : lFln ≠ mQr0 := by decide
@[simp] theorem mQr0_ne_lFll : mQr0 ≠ lFll := by decide
@[simp] theorem lFll_ne_mQr0 : lFll ≠ mQr0 := by decide
@[simp] theorem mQr0_ne_lFls : mQr0 ≠ lFls := by decide
@[simp] theorem lFls_ne_mQr0 : lFls ≠ mQr0 := by decide
@[simp] theorem mQr0_ne_lKb : mQr0 ≠ lKb := by decide
@[simp] theorem lKb_ne_mQr0 : lKb ≠ mQr0 := by decide
@[simp] theorem mU_ne_lFl : mU ≠ lFl := by decide
@[simp] theorem lFl_ne_mU : lFl ≠ mU := by decide
@[simp] theorem mU_ne_lDh : mU ≠ lDh := by decide
@[simp] theorem lDh_ne_mU : lDh ≠ mU := by decide
@[simp] theorem mU_ne_lDt : mU ≠ lDt := by decide
@[simp] theorem lDt_ne_mU : lDt ≠ mU := by decide
@[simp] theorem mU_ne_lDg : mU ≠ lDg := by decide
@[simp] theorem lDg_ne_mU : lDg ≠ mU := by decide
@[simp] theorem mU_ne_lDi : mU ≠ lDi := by decide
@[simp] theorem lDi_ne_mU : lDi ≠ mU := by decide
@[simp] theorem mU_ne_lRp : mU ≠ lRp := by decide
@[simp] theorem lRp_ne_mU : lRp ≠ mU := by decide
@[simp] theorem mU_ne_lRn : mU ≠ lRn := by decide
@[simp] theorem lRn_ne_mU : lRn ≠ mU := by decide
@[simp] theorem mU_ne_lFle : mU ≠ lFle := by decide
@[simp] theorem lFle_ne_mU : lFle ≠ mU := by decide
@[simp] theorem mU_ne_lDir : mU ≠ lDir := by decide
@[simp] theorem lDir_ne_mU : lDir ≠ mU := by decide
@[simp] theorem mU_ne_lFln : mU ≠ lFln := by decide
@[simp] theorem lFln_ne_mU : lFln ≠ mU := by decide
@[simp] theorem mU_ne_lFll : mU ≠ lFll := by decide
@[simp] theorem lFll_ne_mU : lFll ≠ mU := by decide
@[simp] theorem mU_ne_lFls : mU ≠ lFls := by decide
@[simp] theorem lFls_ne_mU : lFls ≠ mU := by decide
@[simp] theorem mU_ne_lKb : mU ≠ lKb := by decide
@[simp] theorem lKb_ne_mU : lKb ≠ mU := by decide
@[simp] theorem mV_ne_lFl : mV ≠ lFl := by decide
@[simp] theorem lFl_ne_mV : lFl ≠ mV := by decide
@[simp] theorem mV_ne_lDh : mV ≠ lDh := by decide
@[simp] theorem lDh_ne_mV : lDh ≠ mV := by decide
@[simp] theorem mV_ne_lDt : mV ≠ lDt := by decide
@[simp] theorem lDt_ne_mV : lDt ≠ mV := by decide
@[simp] theorem mV_ne_lDg : mV ≠ lDg := by decide
@[simp] theorem lDg_ne_mV : lDg ≠ mV := by decide
@[simp] theorem mV_ne_lDi : mV ≠ lDi := by decide
@[simp] theorem lDi_ne_mV : lDi ≠ mV := by decide
@[simp] theorem mV_ne_lRp : mV ≠ lRp := by decide
@[simp] theorem lRp_ne_mV : lRp ≠ mV := by decide
@[simp] theorem mV_ne_lRn : mV ≠ lRn := by decide
@[simp] theorem lRn_ne_mV : lRn ≠ mV := by decide
@[simp] theorem mV_ne_lFle : mV ≠ lFle := by decide
@[simp] theorem lFle_ne_mV : lFle ≠ mV := by decide
@[simp] theorem mV_ne_lDir : mV ≠ lDir := by decide
@[simp] theorem lDir_ne_mV : lDir ≠ mV := by decide
@[simp] theorem mV_ne_lFln : mV ≠ lFln := by decide
@[simp] theorem lFln_ne_mV : lFln ≠ mV := by decide
@[simp] theorem mV_ne_lFll : mV ≠ lFll := by decide
@[simp] theorem lFll_ne_mV : lFll ≠ mV := by decide
@[simp] theorem mV_ne_lFls : mV ≠ lFls := by decide
@[simp] theorem lFls_ne_mV : lFls ≠ mV := by decide
@[simp] theorem mV_ne_lKb : mV ≠ lKb := by decide
@[simp] theorem lKb_ne_mV : lKb ≠ mV := by decide
@[simp] theorem mR_ne_lFl : mR ≠ lFl := by decide
@[simp] theorem lFl_ne_mR : lFl ≠ mR := by decide
@[simp] theorem mR_ne_lDh : mR ≠ lDh := by decide
@[simp] theorem lDh_ne_mR : lDh ≠ mR := by decide
@[simp] theorem mR_ne_lDt : mR ≠ lDt := by decide
@[simp] theorem lDt_ne_mR : lDt ≠ mR := by decide
@[simp] theorem mR_ne_lDg : mR ≠ lDg := by decide
@[simp] theorem lDg_ne_mR : lDg ≠ mR := by decide
@[simp] theorem mR_ne_lDi : mR ≠ lDi := by decide
@[simp] theorem lDi_ne_mR : lDi ≠ mR := by decide
@[simp] theorem mR_ne_lRp : mR ≠ lRp := by decide
@[simp] theorem lRp_ne_mR : lRp ≠ mR := by decide
@[simp] theorem mR_ne_lRn : mR ≠ lRn := by decide
@[simp] theorem lRn_ne_mR : lRn ≠ mR := by decide
@[simp] theorem mR_ne_lFle : mR ≠ lFle := by decide
@[simp] theorem lFle_ne_mR : lFle ≠ mR := by decide
@[simp] theorem mR_ne_lDir : mR ≠ lDir := by decide
@[simp] theorem lDir_ne_mR : lDir ≠ mR := by decide
@[simp] theorem mR_ne_lFln : mR ≠ lFln := by decide
@[simp] theorem lFln_ne_mR : lFln ≠ mR := by decide
@[simp] theorem mR_ne_lFll : mR ≠ lFll := by decide
@[simp] theorem lFll_ne_mR : lFll ≠ mR := by decide
@[simp] theorem mR_ne_lFls : mR ≠ lFls := by decide
@[simp] theorem lFls_ne_mR : lFls ≠ mR := by decide
@[simp] theorem mR_ne_lKb : mR ≠ lKb := by decide
@[simp] theorem lKb_ne_mR : lKb ≠ mR := by decide
@[simp] theorem mC_ne_lFl : mC ≠ lFl := by decide
@[simp] theorem lFl_ne_mC : lFl ≠ mC := by decide
@[simp] theorem mC_ne_lDh : mC ≠ lDh := by decide
@[simp] theorem lDh_ne_mC : lDh ≠ mC := by decide
@[simp] theorem mC_ne_lDt : mC ≠ lDt := by decide
@[simp] theorem lDt_ne_mC : lDt ≠ mC := by decide
@[simp] theorem mC_ne_lDg : mC ≠ lDg := by decide
@[simp] theorem lDg_ne_mC : lDg ≠ mC := by decide
@[simp] theorem mC_ne_lDi : mC ≠ lDi := by decide
@[simp] theorem lDi_ne_mC : lDi ≠ mC := by decide
@[simp] theorem mC_ne_lRp : mC ≠ lRp := by decide
@[simp] theorem lRp_ne_mC : lRp ≠ mC := by decide
@[simp] theorem mC_ne_lRn : mC ≠ lRn := by decide
@[simp] theorem lRn_ne_mC : lRn ≠ mC := by decide
@[simp] theorem mC_ne_lFle : mC ≠ lFle := by decide
@[simp] theorem lFle_ne_mC : lFle ≠ mC := by decide
@[simp] theorem mC_ne_lDir : mC ≠ lDir := by decide
@[simp] theorem lDir_ne_mC : lDir ≠ mC := by decide
@[simp] theorem mC_ne_lFln : mC ≠ lFln := by decide
@[simp] theorem lFln_ne_mC : lFln ≠ mC := by decide
@[simp] theorem mC_ne_lFll : mC ≠ lFll := by decide
@[simp] theorem lFll_ne_mC : lFll ≠ mC := by decide
@[simp] theorem mC_ne_lFls : mC ≠ lFls := by decide
@[simp] theorem lFls_ne_mC : lFls ≠ mC := by decide
@[simp] theorem mC_ne_lKb : mC ≠ lKb := by decide
@[simp] theorem lKb_ne_mC : lKb ≠ mC := by decide
@[simp] theorem mA0_ne_lFl : mA0 ≠ lFl := by decide
@[simp] theorem lFl_ne_mA0 : lFl ≠ mA0 := by decide
@[simp] theorem mA0_ne_lDh : mA0 ≠ lDh := by decide
@[simp] theorem lDh_ne_mA0 : lDh ≠ mA0 := by decide
@[simp] theorem mA0_ne_lDt : mA0 ≠ lDt := by decide
@[simp] theorem lDt_ne_mA0 : lDt ≠ mA0 := by decide
@[simp] theorem mA0_ne_lDg : mA0 ≠ lDg := by decide
@[simp] theorem lDg_ne_mA0 : lDg ≠ mA0 := by decide
@[simp] theorem mA0_ne_lDi : mA0 ≠ lDi := by decide
@[simp] theorem lDi_ne_mA0 : lDi ≠ mA0 := by decide
@[simp] theorem mA0_ne_lRp : mA0 ≠ lRp := by decide
@[simp] theorem lRp_ne_mA0 : lRp ≠ mA0 := by decide
@[simp] theorem mA0_ne_lRn : mA0 ≠ lRn := by decide
@[simp] theorem lRn_ne_mA0 : lRn ≠ mA0 := by decide
@[simp] theorem mA0_ne_lFle : mA0 ≠ lFle := by decide
@[simp] theorem lFle_ne_mA0 : lFle ≠ mA0 := by decide
@[simp] theorem mA0_ne_lDir : mA0 ≠ lDir := by decide
@[simp] theorem lDir_ne_mA0 : lDir ≠ mA0 := by decide
@[simp] theorem mA0_ne_lFln : mA0 ≠ lFln := by decide
@[simp] theorem lFln_ne_mA0 : lFln ≠ mA0 := by decide
@[simp] theorem mA0_ne_lFll : mA0 ≠ lFll := by decide
@[simp] theorem lFll_ne_mA0 : lFll ≠ mA0 := by decide
@[simp] theorem mA0_ne_lFls : mA0 ≠ lFls := by decide
@[simp] theorem lFls_ne_mA0 : lFls ≠ mA0 := by decide
@[simp] theorem mA0_ne_lKb : mA0 ≠ lKb := by decide
@[simp] theorem lKb_ne_mA0 : lKb ≠ mA0 := by decide
@[simp] theorem mA1_ne_lFl : mA1 ≠ lFl := by decide
@[simp] theorem lFl_ne_mA1 : lFl ≠ mA1 := by decide
@[simp] theorem mA1_ne_lDh : mA1 ≠ lDh := by decide
@[simp] theorem lDh_ne_mA1 : lDh ≠ mA1 := by decide
@[simp] theorem mA1_ne_lDt : mA1 ≠ lDt := by decide
@[simp] theorem lDt_ne_mA1 : lDt ≠ mA1 := by decide
@[simp] theorem mA1_ne_lDg : mA1 ≠ lDg := by decide
@[simp] theorem lDg_ne_mA1 : lDg ≠ mA1 := by decide
@[simp] theorem mA1_ne_lDi : mA1 ≠ lDi := by decide
@[simp] theorem lDi_ne_mA1 : lDi ≠ mA1 := by decide
@[simp] theorem mA1_ne_lRp : mA1 ≠ lRp := by decide
@[simp] theorem lRp_ne_mA1 : lRp ≠ mA1 := by decide
@[simp] theorem mA1_ne_lRn : mA1 ≠ lRn := by decide
@[simp] theorem lRn_ne_mA1 : lRn ≠ mA1 := by decide
@[simp] theorem mA1_ne_lFle : mA1 ≠ lFle := by decide
@[simp] theorem lFle_ne_mA1 : lFle ≠ mA1 := by decide
@[simp] theorem mA1_ne_lDir : mA1 ≠ lDir := by decide
@[simp] theorem lDir_ne_mA1 : lDir ≠ mA1 := by decide
@[simp] theorem mA1_ne_lFln : mA1 ≠ lFln := by decide
@[simp] theorem lFln_ne_mA1 : lFln ≠ mA1 := by decide
@[simp] theorem mA1_ne_lFll : mA1 ≠ lFll := by decide
@[simp] theorem lFll_ne_mA1 : lFll ≠ mA1 := by decide
@[simp] theorem mA1_ne_lFls : mA1 ≠ lFls := by decide
@[simp] theorem lFls_ne_mA1 : lFls ≠ mA1 := by decide
@[simp] theorem mA1_ne_lKb : mA1 ≠ lKb := by decide
@[simp] theorem lKb_ne_mA1 : lKb ≠ mA1 := by decide
@[simp] theorem mB0_ne_lFl : mB0 ≠ lFl := by decide
@[simp] theorem lFl_ne_mB0 : lFl ≠ mB0 := by decide
@[simp] theorem mB0_ne_lDh : mB0 ≠ lDh := by decide
@[simp] theorem lDh_ne_mB0 : lDh ≠ mB0 := by decide
@[simp] theorem mB0_ne_lDt : mB0 ≠ lDt := by decide
@[simp] theorem lDt_ne_mB0 : lDt ≠ mB0 := by decide
@[simp] theorem mB0_ne_lDg : mB0 ≠ lDg := by decide
@[simp] theorem lDg_ne_mB0 : lDg ≠ mB0 := by decide
@[simp] theorem mB0_ne_lDi : mB0 ≠ lDi := by decide
@[simp] theorem lDi_ne_mB0 : lDi ≠ mB0 := by decide
@[simp] theorem mB0_ne_lRp : mB0 ≠ lRp := by decide
@[simp] theorem lRp_ne_mB0 : lRp ≠ mB0 := by decide
@[simp] theorem mB0_ne_lRn : mB0 ≠ lRn := by decide
@[simp] theorem lRn_ne_mB0 : lRn ≠ mB0 := by decide
@[simp] theorem mB0_ne_lFle : mB0 ≠ lFle := by decide
@[simp] theorem lFle_ne_mB0 : lFle ≠ mB0 := by decide
@[simp] theorem mB0_ne_lDir : mB0 ≠ lDir := by decide
@[simp] theorem lDir_ne_mB0 : lDir ≠ mB0 := by decide
@[simp] theorem mB0_ne_lFln : mB0 ≠ lFln := by decide
@[simp] theorem lFln_ne_mB0 : lFln ≠ mB0 := by decide
@[simp] theorem mB0_ne_lFll : mB0 ≠ lFll := by decide
@[simp] theorem lFll_ne_mB0 : lFll ≠ mB0 := by decide
@[simp] theorem mB0_ne_lFls : mB0 ≠ lFls := by decide
@[simp] theorem lFls_ne_mB0 : lFls ≠ mB0 := by decide
@[simp] theorem mB0_ne_lKb : mB0 ≠ lKb := by decide
@[simp] theorem lKb_ne_mB0 : lKb ≠ mB0 := by decide
@[simp] theorem mB1_ne_lFl : mB1 ≠ lFl := by decide
@[simp] theorem lFl_ne_mB1 : lFl ≠ mB1 := by decide
@[simp] theorem mB1_ne_lDh : mB1 ≠ lDh := by decide
@[simp] theorem lDh_ne_mB1 : lDh ≠ mB1 := by decide
@[simp] theorem mB1_ne_lDt : mB1 ≠ lDt := by decide
@[simp] theorem lDt_ne_mB1 : lDt ≠ mB1 := by decide
@[simp] theorem mB1_ne_lDg : mB1 ≠ lDg := by decide
@[simp] theorem lDg_ne_mB1 : lDg ≠ mB1 := by decide
@[simp] theorem mB1_ne_lDi : mB1 ≠ lDi := by decide
@[simp] theorem lDi_ne_mB1 : lDi ≠ mB1 := by decide
@[simp] theorem mB1_ne_lRp : mB1 ≠ lRp := by decide
@[simp] theorem lRp_ne_mB1 : lRp ≠ mB1 := by decide
@[simp] theorem mB1_ne_lRn : mB1 ≠ lRn := by decide
@[simp] theorem lRn_ne_mB1 : lRn ≠ mB1 := by decide
@[simp] theorem mB1_ne_lFle : mB1 ≠ lFle := by decide
@[simp] theorem lFle_ne_mB1 : lFle ≠ mB1 := by decide
@[simp] theorem mB1_ne_lDir : mB1 ≠ lDir := by decide
@[simp] theorem lDir_ne_mB1 : lDir ≠ mB1 := by decide
@[simp] theorem mB1_ne_lFln : mB1 ≠ lFln := by decide
@[simp] theorem lFln_ne_mB1 : lFln ≠ mB1 := by decide
@[simp] theorem mB1_ne_lFll : mB1 ≠ lFll := by decide
@[simp] theorem lFll_ne_mB1 : lFll ≠ mB1 := by decide
@[simp] theorem mB1_ne_lFls : mB1 ≠ lFls := by decide
@[simp] theorem lFls_ne_mB1 : lFls ≠ mB1 := by decide
@[simp] theorem mB1_ne_lKb : mB1 ≠ lKb := by decide
@[simp] theorem lKb_ne_mB1 : lKb ≠ mB1 := by decide
@[simp] theorem mP00_ne_lFl : mP00 ≠ lFl := by decide
@[simp] theorem lFl_ne_mP00 : lFl ≠ mP00 := by decide
@[simp] theorem mP00_ne_lDh : mP00 ≠ lDh := by decide
@[simp] theorem lDh_ne_mP00 : lDh ≠ mP00 := by decide
@[simp] theorem mP00_ne_lDt : mP00 ≠ lDt := by decide
@[simp] theorem lDt_ne_mP00 : lDt ≠ mP00 := by decide
@[simp] theorem mP00_ne_lDg : mP00 ≠ lDg := by decide
@[simp] theorem lDg_ne_mP00 : lDg ≠ mP00 := by decide
@[simp] theorem mP00_ne_lDi : mP00 ≠ lDi := by decide
@[simp] theorem lDi_ne_mP00 : lDi ≠ mP00 := by decide
@[simp] theorem mP00_ne_lRp : mP00 ≠ lRp := by decide
@[simp] theorem lRp_ne_mP00 : lRp ≠ mP00 := by decide
@[simp] theorem mP00_ne_lRn : mP00 ≠ lRn := by decide
@[simp] theorem lRn_ne_mP00 : lRn ≠ mP00 := by decide
@[simp] theorem mP00_ne_lFle : mP00 ≠ lFle := by decide
@[simp] theorem lFle_ne_mP00 : lFle ≠ mP00 := by decide
@[simp] theorem mP00_ne_lDir : mP00 ≠ lDir := by decide
@[simp] theorem lDir_ne_mP00 : lDir ≠ mP00 := by decide
@[simp] theorem mP00_ne_lFln : mP00 ≠ lFln := by decide
@[simp] theorem lFln_ne_mP00 : lFln ≠ mP00 := by decide
@[simp] theorem mP00_ne_lFll : mP00 ≠ lFll := by decide
@[simp] theorem lFll_ne_mP00 : lFll ≠ mP00 := by decide
@[simp] theorem mP00_ne_lFls : mP00 ≠ lFls := by decide
@[simp] theorem lFls_ne_mP00 : lFls ≠ mP00 := by decide
@[simp] theorem mP00_ne_lKb : mP00 ≠ lKb := by decide
@[simp] theorem lKb_ne_mP00 : lKb ≠ mP00 := by decide
@[simp] theorem mP01_ne_lFl : mP01 ≠ lFl := by decide
@[simp] theorem lFl_ne_mP01 : lFl ≠ mP01 := by decide
@[simp] theorem mP01_ne_lDh : mP01 ≠ lDh := by decide
@[simp] theorem lDh_ne_mP01 : lDh ≠ mP01 := by decide
@[simp] theorem mP01_ne_lDt : mP01 ≠ lDt := by decide
@[simp] theorem lDt_ne_mP01 : lDt ≠ mP01 := by decide
@[simp] theorem mP01_ne_lDg : mP01 ≠ lDg := by decide
@[simp] theorem lDg_ne_mP01 : lDg ≠ mP01 := by decide
@[simp] theorem mP01_ne_lDi : mP01 ≠ lDi := by decide
@[simp] theorem lDi_ne_mP01 : lDi ≠ mP01 := by decide
@[simp] theorem mP01_ne_lRp : mP01 ≠ lRp := by decide
@[simp] theorem lRp_ne_mP01 : lRp ≠ mP01 := by decide
@[simp] theorem mP01_ne_lRn : mP01 ≠ lRn := by decide
@[simp] theorem lRn_ne_mP01 : lRn ≠ mP01 := by decide
@[simp] theorem mP01_ne_lFle : mP01 ≠ lFle := by decide
@[simp] theorem lFle_ne_mP01 : lFle ≠ mP01 := by decide
@[simp] theorem mP01_ne_lDir : mP01 ≠ lDir := by decide
@[simp] theorem lDir_ne_mP01 : lDir ≠ mP01 := by decide
@[simp] theorem mP01_ne_lFln : mP01 ≠ lFln := by decide
@[simp] theorem lFln_ne_mP01 : lFln ≠ mP01 := by decide
@[simp] theorem mP01_ne_lFll : mP01 ≠ lFll := by decide
@[simp] theorem lFll_ne_mP01 : lFll ≠ mP01 := by decide
@[simp] theorem mP01_ne_lFls : mP01 ≠ lFls := by decide
@[simp] theorem lFls_ne_mP01 : lFls ≠ mP01 := by decide
@[simp] theorem mP01_ne_lKb : mP01 ≠ lKb := by decide
@[simp] theorem lKb_ne_mP01 : lKb ≠ mP01 := by decide
@[simp] theorem mP10_ne_lFl : mP10 ≠ lFl := by decide
@[simp] theorem lFl_ne_mP10 : lFl ≠ mP10 := by decide
@[simp] theorem mP10_ne_lDh : mP10 ≠ lDh := by decide
@[simp] theorem lDh_ne_mP10 : lDh ≠ mP10 := by decide
@[simp] theorem mP10_ne_lDt : mP10 ≠ lDt := by decide
@[simp] theorem lDt_ne_mP10 : lDt ≠ mP10 := by decide
@[simp] theorem mP10_ne_lDg : mP10 ≠ lDg := by decide
@[simp] theorem lDg_ne_mP10 : lDg ≠ mP10 := by decide
@[simp] theorem mP10_ne_lDi : mP10 ≠ lDi := by decide
@[simp] theorem lDi_ne_mP10 : lDi ≠ mP10 := by decide
@[simp] theorem mP10_ne_lRp : mP10 ≠ lRp := by decide
@[simp] theorem lRp_ne_mP10 : lRp ≠ mP10 := by decide
@[simp] theorem mP10_ne_lRn : mP10 ≠ lRn := by decide
@[simp] theorem lRn_ne_mP10 : lRn ≠ mP10 := by decide
@[simp] theorem mP10_ne_lFle : mP10 ≠ lFle := by decide
@[simp] theorem lFle_ne_mP10 : lFle ≠ mP10 := by decide
@[simp] theorem mP10_ne_lDir : mP10 ≠ lDir := by decide
@[simp] theorem lDir_ne_mP10 : lDir ≠ mP10 := by decide
@[simp] theorem mP10_ne_lFln : mP10 ≠ lFln := by decide
@[simp] theorem lFln_ne_mP10 : lFln ≠ mP10 := by decide
@[simp] theorem mP10_ne_lFll : mP10 ≠ lFll := by decide
@[simp] theorem lFll_ne_mP10 : lFll ≠ mP10 := by decide
@[simp] theorem mP10_ne_lFls : mP10 ≠ lFls := by decide
@[simp] theorem lFls_ne_mP10 : lFls ≠ mP10 := by decide
@[simp] theorem mP10_ne_lKb : mP10 ≠ lKb := by decide
@[simp] theorem lKb_ne_mP10 : lKb ≠ mP10 := by decide
@[simp] theorem mP11_ne_lFl : mP11 ≠ lFl := by decide
@[simp] theorem lFl_ne_mP11 : lFl ≠ mP11 := by decide
@[simp] theorem mP11_ne_lDh : mP11 ≠ lDh := by decide
@[simp] theorem lDh_ne_mP11 : lDh ≠ mP11 := by decide
@[simp] theorem mP11_ne_lDt : mP11 ≠ lDt := by decide
@[simp] theorem lDt_ne_mP11 : lDt ≠ mP11 := by decide
@[simp] theorem mP11_ne_lDg : mP11 ≠ lDg := by decide
@[simp] theorem lDg_ne_mP11 : lDg ≠ mP11 := by decide
@[simp] theorem mP11_ne_lDi : mP11 ≠ lDi := by decide
@[simp] theorem lDi_ne_mP11 : lDi ≠ mP11 := by decide
@[simp] theorem mP11_ne_lRp : mP11 ≠ lRp := by decide
@[simp] theorem lRp_ne_mP11 : lRp ≠ mP11 := by decide
@[simp] theorem mP11_ne_lRn : mP11 ≠ lRn := by decide
@[simp] theorem lRn_ne_mP11 : lRn ≠ mP11 := by decide
@[simp] theorem mP11_ne_lFle : mP11 ≠ lFle := by decide
@[simp] theorem lFle_ne_mP11 : lFle ≠ mP11 := by decide
@[simp] theorem mP11_ne_lDir : mP11 ≠ lDir := by decide
@[simp] theorem lDir_ne_mP11 : lDir ≠ mP11 := by decide
@[simp] theorem mP11_ne_lFln : mP11 ≠ lFln := by decide
@[simp] theorem lFln_ne_mP11 : lFln ≠ mP11 := by decide
@[simp] theorem mP11_ne_lFll : mP11 ≠ lFll := by decide
@[simp] theorem lFll_ne_mP11 : lFll ≠ mP11 := by decide
@[simp] theorem mP11_ne_lFls : mP11 ≠ lFls := by decide
@[simp] theorem lFls_ne_mP11 : lFls ≠ mP11 := by decide
@[simp] theorem mP11_ne_lKb : mP11 ≠ lKb := by decide
@[simp] theorem lKb_ne_mP11 : lKb ≠ mP11 := by decide
@[simp] theorem mMd_ne_lFl : mMd ≠ lFl := by decide
@[simp] theorem lFl_ne_mMd : lFl ≠ mMd := by decide
@[simp] theorem mMd_ne_lDh : mMd ≠ lDh := by decide
@[simp] theorem lDh_ne_mMd : lDh ≠ mMd := by decide
@[simp] theorem mMd_ne_lDt : mMd ≠ lDt := by decide
@[simp] theorem lDt_ne_mMd : lDt ≠ mMd := by decide
@[simp] theorem mMd_ne_lDg : mMd ≠ lDg := by decide
@[simp] theorem lDg_ne_mMd : lDg ≠ mMd := by decide
@[simp] theorem mMd_ne_lDi : mMd ≠ lDi := by decide
@[simp] theorem lDi_ne_mMd : lDi ≠ mMd := by decide
@[simp] theorem mMd_ne_lRp : mMd ≠ lRp := by decide
@[simp] theorem lRp_ne_mMd : lRp ≠ mMd := by decide
@[simp] theorem mMd_ne_lRn : mMd ≠ lRn := by decide
@[simp] theorem lRn_ne_mMd : lRn ≠ mMd := by decide
@[simp] theorem mMd_ne_lFle : mMd ≠ lFle := by decide
@[simp] theorem lFle_ne_mMd : lFle ≠ mMd := by decide
@[simp] theorem mMd_ne_lDir : mMd ≠ lDir := by decide
@[simp] theorem lDir_ne_mMd : lDir ≠ mMd := by decide
@[simp] theorem mMd_ne_lFln : mMd ≠ lFln := by decide
@[simp] theorem lFln_ne_mMd : lFln ≠ mMd := by decide
@[simp] theorem mMd_ne_lFll : mMd ≠ lFll := by decide
@[simp] theorem lFll_ne_mMd : lFll ≠ mMd := by decide
@[simp] theorem mMd_ne_lFls : mMd ≠ lFls := by decide
@[simp] theorem lFls_ne_mMd : lFls ≠ mMd := by decide
@[simp] theorem mMd_ne_lKb : mMd ≠ lKb := by decide
@[simp] theorem lKb_ne_mMd : lKb ≠ mMd := by decide
@[simp] theorem mM1_ne_lFl : mM1 ≠ lFl := by decide
@[simp] theorem lFl_ne_mM1 : lFl ≠ mM1 := by decide
@[simp] theorem mM1_ne_lDh : mM1 ≠ lDh := by decide
@[simp] theorem lDh_ne_mM1 : lDh ≠ mM1 := by decide
@[simp] theorem mM1_ne_lDt : mM1 ≠ lDt := by decide
@[simp] theorem lDt_ne_mM1 : lDt ≠ mM1 := by decide
@[simp] theorem mM1_ne_lDg : mM1 ≠ lDg := by decide
@[simp] theorem lDg_ne_mM1 : lDg ≠ mM1 := by decide
@[simp] theorem mM1_ne_lDi : mM1 ≠ lDi := by decide
@[simp] theorem lDi_ne_mM1 : lDi ≠ mM1 := by decide
@[simp] theorem mM1_ne_lRp : mM1 ≠ lRp := by decide
@[simp] theorem lRp_ne_mM1 : lRp ≠ mM1 := by decide
@[simp] theorem mM1_ne_lRn : mM1 ≠ lRn := by decide
@[simp] theorem lRn_ne_mM1 : lRn ≠ mM1 := by decide
@[simp] theorem mM1_ne_lFle : mM1 ≠ lFle := by decide
@[simp] theorem lFle_ne_mM1 : lFle ≠ mM1 := by decide
@[simp] theorem mM1_ne_lDir : mM1 ≠ lDir := by decide
@[simp] theorem lDir_ne_mM1 : lDir ≠ mM1 := by decide
@[simp] theorem mM1_ne_lFln : mM1 ≠ lFln := by decide
@[simp] theorem lFln_ne_mM1 : lFln ≠ mM1 := by decide
@[simp] theorem mM1_ne_lFll : mM1 ≠ lFll := by decide
@[simp] theorem lFll_ne_mM1 : lFll ≠ mM1 := by decide
@[simp] theorem mM1_ne_lFls : mM1 ≠ lFls := by decide
@[simp] theorem lFls_ne_mM1 : lFls ≠ mM1 := by decide
@[simp] theorem mM1_ne_lKb : mM1 ≠ lKb := by decide
@[simp] theorem lKb_ne_mM1 : lKb ≠ mM1 := by decide
@[simp] theorem mLo1_ne_lFl : mLo1 ≠ lFl := by decide
@[simp] theorem lFl_ne_mLo1 : lFl ≠ mLo1 := by decide
@[simp] theorem mLo1_ne_lDh : mLo1 ≠ lDh := by decide
@[simp] theorem lDh_ne_mLo1 : lDh ≠ mLo1 := by decide
@[simp] theorem mLo1_ne_lDt : mLo1 ≠ lDt := by decide
@[simp] theorem lDt_ne_mLo1 : lDt ≠ mLo1 := by decide
@[simp] theorem mLo1_ne_lDg : mLo1 ≠ lDg := by decide
@[simp] theorem lDg_ne_mLo1 : lDg ≠ mLo1 := by decide
@[simp] theorem mLo1_ne_lDi : mLo1 ≠ lDi := by decide
@[simp] theorem lDi_ne_mLo1 : lDi ≠ mLo1 := by decide
@[simp] theorem mLo1_ne_lRp : mLo1 ≠ lRp := by decide
@[simp] theorem lRp_ne_mLo1 : lRp ≠ mLo1 := by decide
@[simp] theorem mLo1_ne_lRn : mLo1 ≠ lRn := by decide
@[simp] theorem lRn_ne_mLo1 : lRn ≠ mLo1 := by decide
@[simp] theorem mLo1_ne_lFle : mLo1 ≠ lFle := by decide
@[simp] theorem lFle_ne_mLo1 : lFle ≠ mLo1 := by decide
@[simp] theorem mLo1_ne_lDir : mLo1 ≠ lDir := by decide
@[simp] theorem lDir_ne_mLo1 : lDir ≠ mLo1 := by decide
@[simp] theorem mLo1_ne_lFln : mLo1 ≠ lFln := by decide
@[simp] theorem lFln_ne_mLo1 : lFln ≠ mLo1 := by decide
@[simp] theorem mLo1_ne_lFll : mLo1 ≠ lFll := by decide
@[simp] theorem lFll_ne_mLo1 : lFll ≠ mLo1 := by decide
@[simp] theorem mLo1_ne_lFls : mLo1 ≠ lFls := by decide
@[simp] theorem lFls_ne_mLo1 : lFls ≠ mLo1 := by decide
@[simp] theorem mLo1_ne_lKb : mLo1 ≠ lKb := by decide
@[simp] theorem lKb_ne_mLo1 : lKb ≠ mLo1 := by decide
@[simp] theorem mC1_ne_lFl : mC1 ≠ lFl := by decide
@[simp] theorem lFl_ne_mC1 : lFl ≠ mC1 := by decide
@[simp] theorem mC1_ne_lDh : mC1 ≠ lDh := by decide
@[simp] theorem lDh_ne_mC1 : lDh ≠ mC1 := by decide
@[simp] theorem mC1_ne_lDt : mC1 ≠ lDt := by decide
@[simp] theorem lDt_ne_mC1 : lDt ≠ mC1 := by decide
@[simp] theorem mC1_ne_lDg : mC1 ≠ lDg := by decide
@[simp] theorem lDg_ne_mC1 : lDg ≠ mC1 := by decide
@[simp] theorem mC1_ne_lDi : mC1 ≠ lDi := by decide
@[simp] theorem lDi_ne_mC1 : lDi ≠ mC1 := by decide
@[simp] theorem mC1_ne_lRp : mC1 ≠ lRp := by decide
@[simp] theorem lRp_ne_mC1 : lRp ≠ mC1 := by decide
@[simp] theorem mC1_ne_lRn : mC1 ≠ lRn := by decide
@[simp] theorem lRn_ne_mC1 : lRn ≠ mC1 := by decide
@[simp] theorem mC1_ne_lFle : mC1 ≠ lFle := by decide
@[simp] theorem lFle_ne_mC1 : lFle ≠ mC1 := by decide
@[simp] theorem mC1_ne_lDir : mC1 ≠ lDir := by decide
@[simp] theorem lDir_ne_mC1 : lDir ≠ mC1 := by decide
@[simp] theorem mC1_ne_lFln : mC1 ≠ lFln := by decide
@[simp] theorem lFln_ne_mC1 : lFln ≠ mC1 := by decide
@[simp] theorem mC1_ne_lFll : mC1 ≠ lFll := by decide
@[simp] theorem lFll_ne_mC1 : lFll ≠ mC1 := by decide
@[simp] theorem mC1_ne_lFls : mC1 ≠ lFls := by decide
@[simp] theorem lFls_ne_mC1 : lFls ≠ mC1 := by decide
@[simp] theorem mC1_ne_lKb : mC1 ≠ lKb := by decide
@[simp] theorem lKb_ne_mC1 : lKb ≠ mC1 := by decide
@[simp] theorem mHi1_ne_lFl : mHi1 ≠ lFl := by decide
@[simp] theorem lFl_ne_mHi1 : lFl ≠ mHi1 := by decide
@[simp] theorem mHi1_ne_lDh : mHi1 ≠ lDh := by decide
@[simp] theorem lDh_ne_mHi1 : lDh ≠ mHi1 := by decide
@[simp] theorem mHi1_ne_lDt : mHi1 ≠ lDt := by decide
@[simp] theorem lDt_ne_mHi1 : lDt ≠ mHi1 := by decide
@[simp] theorem mHi1_ne_lDg : mHi1 ≠ lDg := by decide
@[simp] theorem lDg_ne_mHi1 : lDg ≠ mHi1 := by decide
@[simp] theorem mHi1_ne_lDi : mHi1 ≠ lDi := by decide
@[simp] theorem lDi_ne_mHi1 : lDi ≠ mHi1 := by decide
@[simp] theorem mHi1_ne_lRp : mHi1 ≠ lRp := by decide
@[simp] theorem lRp_ne_mHi1 : lRp ≠ mHi1 := by decide
@[simp] theorem mHi1_ne_lRn : mHi1 ≠ lRn := by decide
@[simp] theorem lRn_ne_mHi1 : lRn ≠ mHi1 := by decide
@[simp] theorem mHi1_ne_lFle : mHi1 ≠ lFle := by decide
@[simp] theorem lFle_ne_mHi1 : lFle ≠ mHi1 := by decide
@[simp] theorem mHi1_ne_lDir : mHi1 ≠ lDir := by decide
@[simp] theorem lDir_ne_mHi1 : lDir ≠ mHi1 := by decide
@[simp] theorem mHi1_ne_lFln : mHi1 ≠ lFln := by decide
@[simp] theorem lFln_ne_mHi1 : lFln ≠ mHi1 := by decide
@[simp] theorem mHi1_ne_lFll : mHi1 ≠ lFll := by decide
@[simp] theorem lFll_ne_mHi1 : lFll ≠ mHi1 := by decide
@[simp] theorem mHi1_ne_lFls : mHi1 ≠ lFls := by decide
@[simp] theorem lFls_ne_mHi1 : lFls ≠ mHi1 := by decide
@[simp] theorem mHi1_ne_lKb : mHi1 ≠ lKb := by decide
@[simp] theorem lKb_ne_mHi1 : lKb ≠ mHi1 := by decide
@[simp] theorem mLo2_ne_lFl : mLo2 ≠ lFl := by decide
@[simp] theorem lFl_ne_mLo2 : lFl ≠ mLo2 := by decide
@[simp] theorem mLo2_ne_lDh : mLo2 ≠ lDh := by decide
@[simp] theorem lDh_ne_mLo2 : lDh ≠ mLo2 := by decide
@[simp] theorem mLo2_ne_lDt : mLo2 ≠ lDt := by decide
@[simp] theorem lDt_ne_mLo2 : lDt ≠ mLo2 := by decide
@[simp] theorem mLo2_ne_lDg : mLo2 ≠ lDg := by decide
@[simp] theorem lDg_ne_mLo2 : lDg ≠ mLo2 := by decide
@[simp] theorem mLo2_ne_lDi : mLo2 ≠ lDi := by decide
@[simp] theorem lDi_ne_mLo2 : lDi ≠ mLo2 := by decide
@[simp] theorem mLo2_ne_lRp : mLo2 ≠ lRp := by decide
@[simp] theorem lRp_ne_mLo2 : lRp ≠ mLo2 := by decide
@[simp] theorem mLo2_ne_lRn : mLo2 ≠ lRn := by decide
@[simp] theorem lRn_ne_mLo2 : lRn ≠ mLo2 := by decide
@[simp] theorem mLo2_ne_lFle : mLo2 ≠ lFle := by decide
@[simp] theorem lFle_ne_mLo2 : lFle ≠ mLo2 := by decide
@[simp] theorem mLo2_ne_lDir : mLo2 ≠ lDir := by decide
@[simp] theorem lDir_ne_mLo2 : lDir ≠ mLo2 := by decide
@[simp] theorem mLo2_ne_lFln : mLo2 ≠ lFln := by decide
@[simp] theorem lFln_ne_mLo2 : lFln ≠ mLo2 := by decide
@[simp] theorem mLo2_ne_lFll : mLo2 ≠ lFll := by decide
@[simp] theorem lFll_ne_mLo2 : lFll ≠ mLo2 := by decide
@[simp] theorem mLo2_ne_lFls : mLo2 ≠ lFls := by decide
@[simp] theorem lFls_ne_mLo2 : lFls ≠ mLo2 := by decide
@[simp] theorem mLo2_ne_lKb : mLo2 ≠ lKb := by decide
@[simp] theorem lKb_ne_mLo2 : lKb ≠ mLo2 := by decide
@[simp] theorem mC2_ne_lFl : mC2 ≠ lFl := by decide
@[simp] theorem lFl_ne_mC2 : lFl ≠ mC2 := by decide
@[simp] theorem mC2_ne_lDh : mC2 ≠ lDh := by decide
@[simp] theorem lDh_ne_mC2 : lDh ≠ mC2 := by decide
@[simp] theorem mC2_ne_lDt : mC2 ≠ lDt := by decide
@[simp] theorem lDt_ne_mC2 : lDt ≠ mC2 := by decide
@[simp] theorem mC2_ne_lDg : mC2 ≠ lDg := by decide
@[simp] theorem lDg_ne_mC2 : lDg ≠ mC2 := by decide
@[simp] theorem mC2_ne_lDi : mC2 ≠ lDi := by decide
@[simp] theorem lDi_ne_mC2 : lDi ≠ mC2 := by decide
@[simp] theorem mC2_ne_lRp : mC2 ≠ lRp := by decide
@[simp] theorem lRp_ne_mC2 : lRp ≠ mC2 := by decide
@[simp] theorem mC2_ne_lRn : mC2 ≠ lRn := by decide
@[simp] theorem lRn_ne_mC2 : lRn ≠ mC2 := by decide
@[simp] theorem mC2_ne_lFle : mC2 ≠ lFle := by decide
@[simp] theorem lFle_ne_mC2 : lFle ≠ mC2 := by decide
@[simp] theorem mC2_ne_lDir : mC2 ≠ lDir := by decide
@[simp] theorem lDir_ne_mC2 : lDir ≠ mC2 := by decide
@[simp] theorem mC2_ne_lFln : mC2 ≠ lFln := by decide
@[simp] theorem lFln_ne_mC2 : lFln ≠ mC2 := by decide
@[simp] theorem mC2_ne_lFll : mC2 ≠ lFll := by decide
@[simp] theorem lFll_ne_mC2 : lFll ≠ mC2 := by decide
@[simp] theorem mC2_ne_lFls : mC2 ≠ lFls := by decide
@[simp] theorem lFls_ne_mC2 : lFls ≠ mC2 := by decide
@[simp] theorem mC2_ne_lKb : mC2 ≠ lKb := by decide
@[simp] theorem lKb_ne_mC2 : lKb ≠ mC2 := by decide
@[simp] theorem mLo3_ne_lFl : mLo3 ≠ lFl := by decide
@[simp] theorem lFl_ne_mLo3 : lFl ≠ mLo3 := by decide
@[simp] theorem mLo3_ne_lDh : mLo3 ≠ lDh := by decide
@[simp] theorem lDh_ne_mLo3 : lDh ≠ mLo3 := by decide
@[simp] theorem mLo3_ne_lDt : mLo3 ≠ lDt := by decide
@[simp] theorem lDt_ne_mLo3 : lDt ≠ mLo3 := by decide
@[simp] theorem mLo3_ne_lDg : mLo3 ≠ lDg := by decide
@[simp] theorem lDg_ne_mLo3 : lDg ≠ mLo3 := by decide
@[simp] theorem mLo3_ne_lDi : mLo3 ≠ lDi := by decide
@[simp] theorem lDi_ne_mLo3 : lDi ≠ mLo3 := by decide
@[simp] theorem mLo3_ne_lRp : mLo3 ≠ lRp := by decide
@[simp] theorem lRp_ne_mLo3 : lRp ≠ mLo3 := by decide
@[simp] theorem mLo3_ne_lRn : mLo3 ≠ lRn := by decide
@[simp] theorem lRn_ne_mLo3 : lRn ≠ mLo3 := by decide
@[simp] theorem mLo3_ne_lFle : mLo3 ≠ lFle := by decide
@[simp] theorem lFle_ne_mLo3 : lFle ≠ mLo3 := by decide
@[simp] theorem mLo3_ne_lDir : mLo3 ≠ lDir := by decide
@[simp] theorem lDir_ne_mLo3 : lDir ≠ mLo3 := by decide
@[simp] theorem mLo3_ne_lFln : mLo3 ≠ lFln := by decide
@[simp] theorem lFln_ne_mLo3 : lFln ≠ mLo3 := by decide
@[simp] theorem mLo3_ne_lFll : mLo3 ≠ lFll := by decide
@[simp] theorem lFll_ne_mLo3 : lFll ≠ mLo3 := by decide
@[simp] theorem mLo3_ne_lFls : mLo3 ≠ lFls := by decide
@[simp] theorem lFls_ne_mLo3 : lFls ≠ mLo3 := by decide
@[simp] theorem mLo3_ne_lKb : mLo3 ≠ lKb := by decide
@[simp] theorem lKb_ne_mLo3 : lKb ≠ mLo3 := by decide
@[simp] theorem mC3_ne_lFl : mC3 ≠ lFl := by decide
@[simp] theorem lFl_ne_mC3 : lFl ≠ mC3 := by decide
@[simp] theorem mC3_ne_lDh : mC3 ≠ lDh := by decide
@[simp] theorem lDh_ne_mC3 : lDh ≠ mC3 := by decide
@[simp] theorem mC3_ne_lDt : mC3 ≠ lDt := by decide
@[simp] theorem lDt_ne_mC3 : lDt ≠ mC3 := by decide
@[simp] theorem mC3_ne_lDg : mC3 ≠ lDg := by decide
@[simp] theorem lDg_ne_mC3 : lDg ≠ mC3 := by decide
@[simp] theorem mC3_ne_lDi : mC3 ≠ lDi := by decide
@[simp] theorem lDi_ne_mC3 : lDi ≠ mC3 := by decide
@[simp] theorem mC3_ne_lRp : mC3 ≠ lRp := by decide
@[simp] theorem lRp_ne_mC3 : lRp ≠ mC3 := by decide
@[simp] theorem mC3_ne_lRn : mC3 ≠ lRn := by decide
@[simp] theorem lRn_ne_mC3 : lRn ≠ mC3 := by decide
@[simp] theorem mC3_ne_lFle : mC3 ≠ lFle := by decide
@[simp] theorem lFle_ne_mC3 : lFle ≠ mC3 := by decide
@[simp] theorem mC3_ne_lDir : mC3 ≠ lDir := by decide
@[simp] theorem lDir_ne_mC3 : lDir ≠ mC3 := by decide
@[simp] theorem mC3_ne_lFln : mC3 ≠ lFln := by decide
@[simp] theorem lFln_ne_mC3 : lFln ≠ mC3 := by decide
@[simp] theorem mC3_ne_lFll : mC3 ≠ lFll := by decide
@[simp] theorem lFll_ne_mC3 : lFll ≠ mC3 := by decide
@[simp] theorem mC3_ne_lFls : mC3 ≠ lFls := by decide
@[simp] theorem lFls_ne_mC3 : lFls ≠ mC3 := by decide
@[simp] theorem mC3_ne_lKb : mC3 ≠ lKb := by decide
@[simp] theorem lKb_ne_mC3 : lKb ≠ mC3 := by decide
@[simp] theorem mHi3_ne_lFl : mHi3 ≠ lFl := by decide
@[simp] theorem lFl_ne_mHi3 : lFl ≠ mHi3 := by decide
@[simp] theorem mHi3_ne_lDh : mHi3 ≠ lDh := by decide
@[simp] theorem lDh_ne_mHi3 : lDh ≠ mHi3 := by decide
@[simp] theorem mHi3_ne_lDt : mHi3 ≠ lDt := by decide
@[simp] theorem lDt_ne_mHi3 : lDt ≠ mHi3 := by decide
@[simp] theorem mHi3_ne_lDg : mHi3 ≠ lDg := by decide
@[simp] theorem lDg_ne_mHi3 : lDg ≠ mHi3 := by decide
@[simp] theorem mHi3_ne_lDi : mHi3 ≠ lDi := by decide
@[simp] theorem lDi_ne_mHi3 : lDi ≠ mHi3 := by decide
@[simp] theorem mHi3_ne_lRp : mHi3 ≠ lRp := by decide
@[simp] theorem lRp_ne_mHi3 : lRp ≠ mHi3 := by decide
@[simp] theorem mHi3_ne_lRn : mHi3 ≠ lRn := by decide
@[simp] theorem lRn_ne_mHi3 : lRn ≠ mHi3 := by decide
@[simp] theorem mHi3_ne_lFle : mHi3 ≠ lFle := by decide
@[simp] theorem lFle_ne_mHi3 : lFle ≠ mHi3 := by decide
@[simp] theorem mHi3_ne_lDir : mHi3 ≠ lDir := by decide
@[simp] theorem lDir_ne_mHi3 : lDir ≠ mHi3 := by decide
@[simp] theorem mHi3_ne_lFln : mHi3 ≠ lFln := by decide
@[simp] theorem lFln_ne_mHi3 : lFln ≠ mHi3 := by decide
@[simp] theorem mHi3_ne_lFll : mHi3 ≠ lFll := by decide
@[simp] theorem lFll_ne_mHi3 : lFll ≠ mHi3 := by decide
@[simp] theorem mHi3_ne_lFls : mHi3 ≠ lFls := by decide
@[simp] theorem lFls_ne_mHi3 : lFls ≠ mHi3 := by decide
@[simp] theorem mHi3_ne_lKb : mHi3 ≠ lKb := by decide
@[simp] theorem lKb_ne_mHi3 : lKb ≠ mHi3 := by decide
@[simp] theorem mK_ne_lFl : mK ≠ lFl := by decide
@[simp] theorem lFl_ne_mK : lFl ≠ mK := by decide
@[simp] theorem mK_ne_lDh : mK ≠ lDh := by decide
@[simp] theorem lDh_ne_mK : lDh ≠ mK := by decide
@[simp] theorem mK_ne_lDt : mK ≠ lDt := by decide
@[simp] theorem lDt_ne_mK : lDt ≠ mK := by decide
@[simp] theorem mK_ne_lDg : mK ≠ lDg := by decide
@[simp] theorem lDg_ne_mK : lDg ≠ mK := by decide
@[simp] theorem mK_ne_lDi : mK ≠ lDi := by decide
@[simp] theorem lDi_ne_mK : lDi ≠ mK := by decide
@[simp] theorem mK_ne_lRp : mK ≠ lRp := by decide
@[simp] theorem lRp_ne_mK : lRp ≠ mK := by decide
@[simp] theorem mK_ne_lRn : mK ≠ lRn := by decide
@[simp] theorem lRn_ne_mK : lRn ≠ mK := by decide
@[simp] theorem mK_ne_lFle : mK ≠ lFle := by decide
@[simp] theorem lFle_ne_mK : lFle ≠ mK := by decide
@[simp] theorem mK_ne_lDir : mK ≠ lDir := by decide
@[simp] theorem lDir_ne_mK : lDir ≠ mK := by decide
@[simp] theorem mK_ne_lFln : mK ≠ lFln := by decide
@[simp] theorem lFln_ne_mK : lFln ≠ mK := by decide
@[simp] theorem mK_ne_lFll : mK ≠ lFll := by decide
@[simp] theorem lFll_ne_mK : lFll ≠ mK := by decide
@[simp] theorem mK_ne_lFls : mK ≠ lFls := by decide
@[simp] theorem lFls_ne_mK : lFls ≠ mK := by decide
@[simp] theorem mK_ne_lKb : mK ≠ lKb := by decide
@[simp] theorem lKb_ne_mK : lKb ≠ mK := by decide
@[simp] theorem mL_ne_lFl : mL ≠ lFl := by decide
@[simp] theorem lFl_ne_mL : lFl ≠ mL := by decide
@[simp] theorem mL_ne_lDh : mL ≠ lDh := by decide
@[simp] theorem lDh_ne_mL : lDh ≠ mL := by decide
@[simp] theorem mL_ne_lDt : mL ≠ lDt := by decide
@[simp] theorem lDt_ne_mL : lDt ≠ mL := by decide
@[simp] theorem mL_ne_lDg : mL ≠ lDg := by decide
@[simp] theorem lDg_ne_mL : lDg ≠ mL := by decide
@[simp] theorem mL_ne_lDi : mL ≠ lDi := by decide
@[simp] theorem lDi_ne_mL : lDi ≠ mL := by decide
@[simp] theorem mL_ne_lRp : mL ≠ lRp := by decide
@[simp] theorem lRp_ne_mL : lRp ≠ mL := by decide
@[simp] theorem mL_ne_lRn : mL ≠ lRn := by decide
@[simp] theorem lRn_ne_mL : lRn ≠ mL := by decide
@[simp] theorem mL_ne_lFle : mL ≠ lFle := by decide
@[simp] theorem lFle_ne_mL : lFle ≠ mL := by decide
@[simp] theorem mL_ne_lDir : mL ≠ lDir := by decide
@[simp] theorem lDir_ne_mL : lDir ≠ mL := by decide
@[simp] theorem mL_ne_lFln : mL ≠ lFln := by decide
@[simp] theorem lFln_ne_mL : lFln ≠ mL := by decide
@[simp] theorem mL_ne_lFll : mL ≠ lFll := by decide
@[simp] theorem lFll_ne_mL : lFll ≠ mL := by decide
@[simp] theorem mL_ne_lFls : mL ≠ lFls := by decide
@[simp] theorem lFls_ne_mL : lFls ≠ mL := by decide
@[simp] theorem mL_ne_lKb : mL ≠ lKb := by decide
@[simp] theorem lKb_ne_mL : lKb ≠ mL := by decide

/-- The carry out of `x + y` into `s = x + y`, from the top bits (`MulBF.carryW`): no compare, so no branch. -/
def carryE (x y s : MlS) : ExpHOL 64 :=
  .shift .lsr (.op .or [.op .and [vv x, vv y], .op .and [.op .or [vv x, vv y], .op .xor [vv s, .const 18446744073709551615]]])
    (.const 63)

/-- `(lo3, hi3) := u * v + r + c`, from 32-bit halves; the halves regrouped so the product needs no carry
(`MulBF.mulwB`). -/
def mulaccP : ProgHOL 64 :=
  .seq (.assign .local mA0 (.op .and [vv mU, .const 0xffffffff]))
  (.seq (.assign .local mA1 (.shift .lsr (vv mU) (.const 32)))
  (.seq (.assign .local mB0 (.op .and [vv mV, .const 0xffffffff]))
  (.seq (.assign .local mB1 (.shift .lsr (vv mV) (.const 32)))
  (.seq (.assign .local mP00 (.panop .mul [vv mA0, vv mB0]))
  (.seq (.assign .local mP01 (.panop .mul [vv mA0, vv mB1]))
  (.seq (.assign .local mP10 (.panop .mul [vv mA1, vv mB0]))
  (.seq (.assign .local mP11 (.panop .mul [vv mA1, vv mB1]))
  (.seq (.assign .local mMd (.op .add [vv mP10, .shift .lsr (vv mP00) (.const 32)]))
  (.seq (.assign .local mM1 (.op .add [.op .and [vv mMd, .const 0xffffffff], vv mP01]))
  (.seq (.assign .local mLo1 (.op .add [.shift .lsl (vv mM1) (.const 32), .op .and [vv mP00, .const 0xffffffff]]))
  (.seq (.assign .local mHi1 (.op .add [.op .add [vv mP11, .shift .lsr (vv mMd) (.const 32)],
      .shift .lsr (vv mM1) (.const 32)]))
  (.seq (.assign .local mLo2 (.op .add [vv mLo1, vv mR]))
  (.seq (.assign .local mC2 (carryE mLo1 mR mLo2))
  (.seq (.assign .local mLo3 (.op .add [vv mLo2, vv mC]))
  (.seq (.assign .local mC3 (carryE mLo2 mC mLo3))
  (.assign .local mHi3 (.op .add [.op .add [vv mHi1, vv mC2], vv mC3])))))))))))))))))

def mulInner : ProgHOL 64 :=
  .while (.cmp .lower (vv mJ) (vv mLb))
    (.seq (.assign .local mV (.load .one (vv mQb)))
    (.seq (.assign .local mR (.load .one (vv mQr)))
    (.seq mulaccP
    (.seq (.store (vv mQr) (vv mLo3))
    (.seq (.assign .local mC (vv mHi3))
    (.seq (.assign .local mQb (.op .add [vv mQb, .const 8]))
    (.seq (.assign .local mQr (.op .add [vv mQr, .const 8]))
    (.assign .local mJ (.op .add [vv mJ, .const 1])))))))))

/-- One row: `r[i + j] += x_i * y_j` with the carry, the carry into `r[i + ly]`. -/
def mulRowP : ProgHOL 64 :=
  .seq (.assign .local mC (.const 0))
  (.seq (.assign .local mQb (.op .add [vv mY, .const 8]))
  (.seq (.assign .local mQr (vv mQr0))
  (.seq (.assign .local mJ (.const 0))
  (.seq mulInner
  (.store (vv mQr) (vv mC))))))

/-- The rows; a zero limb `x_i` skips its row (it would add zero, and `r[i + ly]` is still zero). -/
def mulOuter : ProgHOL 64 :=
  .while (.cmp .lower (vv mI) (vv mLa))
    (.seq (.assign .local mU (.load .one (vv mQa)))
    (.seq (.ite (vv mU) mulRowP .skip)
    (.seq (.assign .local mQa (.op .add [vv mQa, .const 8]))
    (.seq (.assign .local mQr0 (.op .add [vv mQr0, .const 8]))
    (.assign .local mI (.op .add [vv mI, .const 1]))))))

def mulZero : ProgHOL 64 :=
  .while (.cmp .lower (vv mZi) (vv mN))
    (.seq (.store (vv mQz) (.const 0))
    (.seq (.assign .local mQz (.op .add [vv mQz, .const 8]))
    (.assign .local mZi (.op .add [vv mZi, .const 1]))))

def mulTrimE : ExpHOL 64 :=
  .op .add [vv mL, .panop .mul [.cmp .notEqual (vv mR) (.const 0), .op .sub [.op .add [vv mK, .const 1], vv mL]]]

def mulTrim : ProgHOL 64 :=
  .while (.cmp .lower (vv mK) (vv mN))
    (.seq (.assign .local mR (.load .one (vv mQr)))
    (.seq (.assign .local mL mulTrimE)
    (.seq (.assign .local mQr (.op .add [vv mQr, .const 8]))
    (.assign .local mK (.op .add [vv mK, .const 1])))))

def mulCore (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local mLa (.load .one (vv mX)))
  (.seq (.assign .local mLb (.load .one (vv mY)))
  (.seq (.assign .local mN (.op .add [vv mLa, vv mLb]))
  (allocP C mO (.panop .mul [.op .add [vv mN, .const 2], .const 8])
  (.seq (.assign .local mQz (.op .add [vv mO, .const 8])) (.seq (.assign .local mZi (.const 0))
  (.seq mulZero
  (.seq (.assign .local mQa (.op .add [vv mX, .const 8]))
  (.seq (.assign .local mQr0 (.op .add [vv mO, .const 8])) (.seq (.assign .local mI (.const 0))
  (.seq mulOuter
  (.seq (.assign .local mK (.const 0)) (.seq (.assign .local mL (.const 0))
  (.seq (.assign .local mQr (.op .add [vv mO, .const 8]))
  (.seq mulTrim
  (.seq (.store (vv mO) (vv mL))
  (.return (vv mO)))))))))))))))))

def mulLocals : List MlS := [mLa, mLb, mN, mO, mQz, mZi, mI, mJ, mQa, mQb, mQr, mQr0, mU, mV, mR, mC,
  mA0, mA1, mB0, mB1, mP00, mP01, mP10, mP11, mMd, mM1, mLo1, mHi1, mLo2, mC2, mLo3, mC3, mHi3, mK, mL]
def mulParams : List MlS := [mX, mY]
def mulBody (C : Ctx) : ProgHOL 64 := prologue mulLocals (mulCore C)

section
variable {σ : Type}

def mulTemps : List MlS := [mA0, mA1, mB0, mB1, mP00, mP01, mP10, mP11, mMd, mM1, mLo1, mHi1, mLo2, mC2, mLo3,
  mC3, mHi3]

/-- The multiply-accumulate as a step: afterwards `lo3`/`hi3` hold the low and high words of `u * v + r + c`. -/
theorem step_mulacc {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} (a b r c : Nat) (ha : a < B)
    (hb : b < B) (hr : r < B) (hc : c < B)
    (hu : Γ.get mU = some (BitVec.ofNat 64 a)) (hv : Γ.get mV = some (BitVec.ofNat 64 b))
    (hR : Γ.get mR = some (BitVec.ofNat 64 r)) (hC : Γ.get mC = some (BitVec.ofNat 64 c))
    (hD : ∀ x ∈ mulTemps, x ∈ D) (hn : ∀ x ∈ mulTemps, Γ.get x = none) :
    Step (Inv (σ := σ) C s Γ M D) mulaccP
      (Inv C s ((mHi3, BitVec.ofNat 64 ((a * b + r + c) / B)) :: (mLo3, BitVec.ofNat 64 ((a * b + r + c) % B)) ::
        Γ) M D) := by
  obtain ⟨wl, wh⟩ := MulBF.mulwB a b r c ha hb hr hc
  let A := BitVec.ofNat 64 a
  let Bb := BitVec.ofNat 64 b
  let a0 := A &&& 0xffffffff
  let a1 := A >>> 32
  let b0 := Bb &&& 0xffffffff
  let b1 := Bb >>> 32
  let p00 := a0 * b0
  let p01 := a0 * b1
  let p10 := a1 * b0
  let p11 := a1 * b1
  let mid := p10 + (p00 >>> 32)
  let m1 := (mid &&& 0xffffffff) + p01
  let lo1 := (m1 <<< 32) + (p00 &&& 0xffffffff)
  let hi1 := p11 + (mid >>> 32) + (m1 >>> 32)
  let lo2 := lo1 + BitVec.ofNat 64 r
  let c2 := MulBF.carryW lo1 (BitVec.ofNat 64 r) lo2
  let lo3 := lo2 + BitVec.ofNat 64 c
  let c3 := MulBF.carryW lo2 (BitVec.ofNat 64 c) lo3
  have hd : ∀ x ∈ mulTemps, x ∈ D := hD
  simp only [mulTemps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hd hn
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d13, d14, d15, d16, d17, d18⟩ := hd
  unfold mulaccP
  refine step_seq (step_assignI mA0 _ a0 d1 (by simp [sev, hu]; rfl)) ?_
  refine step_seq (step_assignI mA1 _ a1 d2 (by simp [sev, hu]; rfl)) ?_
  refine step_seq (step_assignI mB0 _ b0 d3 (by simp [sev, hv]; rfl)) ?_
  refine step_seq (step_assignI mB1 _ b1 d4 (by simp [sev, hv]; rfl)) ?_
  refine step_seq (step_assignI mP00 _ p00 d5 (by simp [sev]; rfl)) ?_
  refine step_seq (step_assignI mP01 _ p01 d6 (by simp [sev]; rfl)) ?_
  refine step_seq (step_assignI mP10 _ p10 d7 (by simp [sev]; rfl)) ?_
  refine step_seq (step_assignI mP11 _ p11 d8 (by simp [sev]; rfl)) ?_
  refine step_seq (step_assignI mMd _ mid d9 (by simp [sev]; rfl)) ?_
  refine step_seq (step_assignI mM1 _ m1 d10 (by simp [sev]; rfl)) ?_
  refine step_seq (step_assignI mLo1 _ lo1 d11 (by simp [sev]; rfl)) ?_
  refine step_seq (step_assignI mHi1 _ hi1 d13 (by simp [sev]; rfl)) ?_
  refine step_seq (step_assignI mLo2 _ lo2 d14 (by simp [sev, hR]; rfl)) ?_
  refine step_seq (step_assignI mC2 _ c2 d15 (by simp [sev, carryE, hR]; rfl)) ?_
  refine step_seq (step_assignI mLo3 _ (BitVec.ofNat 64 ((a * b + r + c) % B)) d16
    (by simp [sev, hC]; exact wl)) ?_
  refine step_seq (step_assignI mC3 _ c3 d17
    (by simp [sev, carryE, hC]; rw [← wl]; rfl)) ?_
  refine step_mono (step_assignI mHi3 _ (BitVec.ofNat 64 ((a * b + r + c) / B)) d18 (by simp [sev]; exact wh))
    (fun _ h => h) (fun t ht => inv_envMono ht (fun z v hz => ?_))
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n13, n14, n15, n16, n17, n18⟩ := hn
  simp only [Env.get_cons] at hz ⊢
  by_cases e1 : z = mHi3
  · subst e1; simp_all
  by_cases e2 : z = mLo3
  · subst e2; simp_all
  simp only [e1, e2, ite_false] at hz
  have f : ∀ y, Γ.get y = none → z ≠ y := fun y hy e => by subst e; rw [hy] at hz; simp at hz
  simp [e1, e2, f _ n1, f _ n2, f _ n3, f _ n4, f _ n5, f _ n6, f _ n7, f _ n8, f _ n9, f _ n10, f _ n11,
    f _ n13, f _ n14, f _ n15, f _ n17, hz]

def mulGin (Γr : Env) (C : Ctx) (od ob x y i j : Nat) : Env :=
  (mJ, BitVec.ofNat 64 j) :: (mQr, cellA C (od + 1 + i + j)) :: (mQb, cellA C (ob + 1 + j)) ::
    (mC, BitVec.ofNat 64 (cr x y i j)) :: Γr

theorem step_mulInner {C : Ctx} (hok : CtxOK C) {s : AState} {Γr : Env} {D : List MlS} (x y N : Nat)
    (B0 : List (BitVec 64)) (od ob i : Nat) (hbb : BlkAt B0 ob (limbs y)) (hlb : ob + 1 + (limbs y).length ≤ od + 1)
    (hN : i + (limbs y).length < N) (hdst : od + 1 + N ≤ B0.length) (h61 : (limbs y).length < 2 ^ 61)
    (hD : ∀ z ∈ mulTemps, z ∈ D) (hD2 : mV ∈ D ∧ mR ∈ D ∧ mC ∈ D ∧ mQb ∈ D ∧ mQr ∈ D ∧ mJ ∈ D)
    (hLb : Γr.get mLb = some (BitVec.ofNat 64 (limbs y).length))
    (hU : Γr.get mU = some (BitVec.ofNat 64 (x / B ^ i % B)))
    (hn : ∀ z ∈ mulTemps, Γr.get z = none) (hnV : Γr.get mV = none) (hnR : Γr.get mR = none) :
    Step (Inv (σ := σ) (ctxH C (setR B0 (od + 1) (Rl x y N i 0))) s (mulGin Γr C od ob x y i 0) [] D) mulInner
      (Inv (ctxH C (setR B0 (od + 1) (Rl x y N i (limbs y).length))) s
        (mulGin Γr C od ob x y i (limbs y).length) [] D) := by
  obtain ⟨dv, dr, dc, dqb, dqr, dj⟩ := hD2
  refine step_forI (σ := σ) (D := D) (M := []) _ _ (limbs y).length
    (fun j => ctxH C (setR B0 (od + 1) (Rl x y N i j))) (mulGin Γr C od ob x y i)
    (fun j hj => ⟨if Flapjack.Compiler.Encoders.Asm.wordCmpHOL .lower (BitVec.ofNat 64 j)
      (BitVec.ofNat 64 (limbs y).length) then 1 else 0, by simp [sev, mulGin, Env.get, hLb], ?_⟩) (fun j hj => ?_)
  · have e := word_lt_iff j (limbs y).length (by unfold B; omega) (by unfold B; omega)
    by_cases h' : j < (limbs y).length
    · simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, e.mpr h', h']
    · have : ¬ BitVec.ofNat 64 j < BitVec.ofNat 64 (limbs y).length := fun x => h' (e.mp x)
      simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, this, h']
  have hRl := Rl_length x y N i j
  have hlen : od + 1 + (Rl x y N i j).length ≤ B0.length := by rw [hRl]; omega
  -- y's limb, below the result
  have hyj : (setR B0 (od + 1) (Rl x y N i j))[ob + 1 + j]? = some (BitVec.ofNat 64 (y / B ^ j % B)) := by
    rw [setR_get_lo _ _ _ _ (by omega) (by omega), hbb.2 j (by simpa using hj)]
    simp [limbs_getElem y j hj]
  refine step_seq (step_heapLoadI' (C := ctxH C _) mV (vv mQb) (ob + 1 + j) _ hyj dv (by simp [mulGin]; rfl)) ?_
  have hrd : (setR B0 (od + 1) (Rl x y N i j))[od + 1 + i + j]? =
      some (BitVec.ofNat 64 (dg (Pm x y i) (i + j))) := by
    rw [show od + 1 + i + j = od + 1 + (i + j) by omega, setR_get_in _ _ _ _ hlen (by rw [hRl]; omega)]
    have := Rl_read x y N i j (by omega)
    rw [List.getElem?_eq_getElem (by rw [hRl]; omega)] at this
    exact this
  refine step_seq (step_heapLoadI' (C := ctxH C _) mR (vv mQr) (od + 1 + i + j) _ hrd dr (by simp [mulGin]; rfl)) ?_
  have hdx := Nat.mod_lt (x / B ^ i) Bpos
  have hdy := Nat.mod_lt (y / B ^ j) Bpos
  have hdr := Nat.mod_lt (Pm x y i / B ^ (i + j)) Bpos
  have hcr := cr_lt x y i j
  refine step_seq (step_mulacc (x / B ^ i % B) (y / B ^ j % B) (dg (Pm x y i) (i + j)) (cr x y i j) hdx hdy hdr hcr
    (by simp [mulGin, hU]) (by simp) (by simp) (by simp [mulGin]) hD
    (fun z hz => by
      have h1 := hn z hz
      simp only [mulTemps, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simpa [mulGin] using h1)) ?_
  obtain ⟨ds, dc2⟩ := digit_step x y i j
  rw [← ds, ← dc2]
  have hj1 : od + 1 + i + j < (ctxH C (setR B0 (od + 1) (Rl x y N i j))).H.length := by
    show _ < (setR B0 (od + 1) (Rl x y N i j)).length; rw [setR_length _ _ _ hlen]; omega
  refine step_seq (step_heapStoreI (ctxOK_H hok _) (vv mQr) (vv mLo3) _ hj1 (BitVec.ofNat 64 (dg (Tm x y i (j + 1)) (i + j)))
    (by simp [mulGin]; rfl) (by simp)) ?_
  change Step (Inv (ctxH C ((setR B0 (od + 1) (Rl x y N i j)).set (od + 1 + i + j) _)) s _ [] D) _ _
  rw [show od + 1 + i + j = od + 1 + (i + j) by omega, setR_set _ _ _ _ _ hlen (by rw [hRl]; omega),
    Rl_step x y N i j (by omega)]
  refine step_seq (step_assignI mC (vv mHi3) (BitVec.ofNat 64 (cr x y i (j + 1))) dc (by simp)) ?_
  refine step_seq (step_assignI mQb _ (cellA C (ob + 1 + j + 1)) dqb (by simp [sev, mulGin]; exact cellA_add8 C _)) ?_
  refine step_seq (step_assignI mQr _ (cellA C (od + 1 + (i + j) + 1)) dqr
    (by simp [sev, mulGin]; rw [show od + 1 + i + j = od + 1 + (i + j) by omega]; exact cellA_add8 C _)) ?_
  refine step_mono (step_assignI mJ _ (BitVec.ofNat 64 (j + 1)) dj (by simp [sev, mulGin]; exact word_add1_eq j))
    (fun _ h => h) (fun t ht => inv_envMono ht (fun z v hz => ?_))
  simp only [mulGin, Env.get_cons] at hz ⊢
  by_cases e1 : z = mJ
  · subst e1; simp_all
  by_cases e2 : z = mQr
  · subst e2; simp_all [Nat.add_assoc]
  by_cases e3 : z = mQb
  · subst e3; simp_all [Nat.add_assoc]
  by_cases e4 : z = mC
  · subst e4; simp_all
  simp only [e1, e2, e3, e4, ite_false] at hz
  have f : ∀ w, Γr.get w = none → z ≠ w := fun w hw e => by subst e; rw [hw] at hz; simp at hz
  have hn' : ∀ w ∈ mulTemps, z ≠ w := fun w hw => f w (hn w hw)
  simp only [mulTemps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hn'
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g13, g14, g15, g16, g17, g18⟩ := hn'
  simp [e1, e2, e3, e4, f _ hnV, f _ hnR, g16, g18, hz]

def mulGout (Γ0 : Env) (C : Ctx) (od oa i : Nat) : Env :=
  (mI, BitVec.ofNat 64 i) :: (mQr0, cellA C (od + 1 + i)) :: (mQa, cellA C (oa + 1 + i)) :: Γ0

theorem step_skipM {P Q : PState σ → Prop} (h : ∀ t, P t → Q t) : Step P .skip Q := by
  intro t ht
  right
  have e : evaluateHOLFiniteState t .skip = (none, t) := by rw [evaluateHOLFiniteState_eq_evaluate_def]
  rw [e]; exact ⟨rfl, h t ht⟩

theorem step_ifM {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {Q : PState σ → Prop}
    {c1 c2 : ProgHOL 64} (e : ExpHOL 64) (w : BitVec 64) (he : sev Γ e = some w)
    (h1 : w ≠ 0 → Step (Inv C s Γ M D) c1 Q) (h2 : w = 0 → Step (Inv C s Γ M D) c2 Q) :
    Step (Inv C s Γ M D) (.ite e c1 c2) Q := by
  intro t ht
  rw [ite_word t e c1 c2 w (inv_ev ht he)]
  by_cases hw : w ≠ 0
  · rw [ite_eq_left hw]; exact h1 hw t ht
  · rw [ite_eq_right hw]; exact h2 (by simpa using hw) t ht

theorem mul_outer {α : Type} {C : Ctx} (hok : CtxOK C) {s : AState} {Γ0 : Env} {D : List MlS} {rest : ProgHOL 64}
    {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (x y N : Nat) (B0 : List (BitVec 64)) (od oa ob : Nat)
    (hba : BlkAt B0 oa (limbs x)) (hbb : BlkAt B0 ob (limbs y))
    (hla : oa + 1 + (limbs x).length ≤ od + 1) (hlb : ob + 1 + (limbs y).length ≤ od + 1)
    (hN : N = (limbs x).length + (limbs y).length) (hdst : od + 1 + N ≤ B0.length) (h61 : N < 2 ^ 61)
    (hD : ∀ z ∈ mulTemps, z ∈ D)
    (hD2 : mU ∈ D ∧ mV ∈ D ∧ mR ∈ D ∧ mC ∈ D ∧ mQa ∈ D ∧ mQb ∈ D ∧ mQr ∈ D ∧ mQr0 ∈ D ∧ mJ ∈ D ∧ mI ∈ D)
    (hLa : Γ0.get mLa = some (BitVec.ofNat 64 (limbs x).length))
    (hLb : Γ0.get mLb = some (BitVec.ofNat 64 (limbs y).length)) (hY : Γ0.get mY = some (cellA C ob))
    (hn : ∀ z ∈ mulTemps, Γ0.get z = none)
    (hn2 : Γ0.get mU = none ∧ Γ0.get mV = none ∧ Γ0.get mR = none ∧ Γ0.get mC = none ∧ Γ0.get mQb = none ∧
      Γ0.get mQr = none ∧ Γ0.get mJ = none)
    (hr : SpecR (Inv (ctxH C (setR B0 (od + 1) (Rl x y N (limbs x).length 0))) s
      (mulGout Γ0 C od oa (limbs x).length) [] D) rest s m R) :
    SpecR (Inv (ctxH C (setR B0 (od + 1) (Rl x y N 0 0))) s (mulGout Γ0 C od oa 0) [] D) (.seq mulOuter rest) s m R := by
  obtain ⟨du, dv, dr, dc, dqa, dqb, dqr, dqr0, dj, di⟩ := hD2
  obtain ⟨nu, nv, nr, nc, nqb, nqr, nj⟩ := hn2
  have hyB : y < B ^ (limbs y).length := (limbs_length_lt_iff y _).mp (Nat.le_refl _)
  refine specR_forI (σ := σ) (D := D) (M := []) _ _ rest (limbs x).length
    (fun i => ctxH C (setR B0 (od + 1) (Rl x y N i 0))) (mulGout Γ0 C od oa)
    (fun i hi => ⟨if Flapjack.Compiler.Encoders.Asm.wordCmpHOL .lower (BitVec.ofNat 64 i)
      (BitVec.ofNat 64 (limbs x).length) then 1 else 0, by simp [sev, mulGout, Env.get, hLa], ?_⟩) (fun i hi => ?_) hr
  · have e := word_lt_iff i (limbs x).length (by unfold B; omega) (by unfold B; omega)
    by_cases h' : i < (limbs x).length
    · simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, e.mpr h', h']
    · have : ¬ BitVec.ofNat 64 i < BitVec.ofNat 64 (limbs x).length := fun x => h' (e.mp x)
      simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, this, h']
  have hlen0 : od + 1 + (Rl x y N i 0).length ≤ B0.length := by rw [Rl_length]; omega
  have hxi : (setR B0 (od + 1) (Rl x y N i 0))[oa + 1 + i]? = some (BitVec.ofNat 64 (x / B ^ i % B)) := by
    rw [setR_get_lo _ _ _ _ (by omega) (by omega), hba.2 i (by simpa using hi)]
    simp [limbs_getElem x i hi]
  refine step_seq (step_heapLoadI' (C := ctxH C _) mU (vv mQa) (oa + 1 + i) _ hxi du (by simp [mulGout]; rfl)) ?_
  let Γr : Env := (mU, BitVec.ofNat 64 (x / B ^ i % B)) :: mulGout Γ0 C od oa i
  have hdx := Nat.mod_lt (x / B ^ i) Bpos
  -- the row, or nothing for a zero limb: either way the cells are `Rl x y N (i + 1) 0`
  refine step_seq (Q := Inv (ctxH C (setR B0 (od + 1) (Rl x y N (i + 1) 0))) s Γr [] D)
    (step_ifM (vv mU) (BitVec.ofNat 64 (x / B ^ i % B)) (by simp) (fun hw => ?_) (fun hw => ?_)) ?_
  · unfold mulRowP
    refine step_seq (step_assignI mC (.const 0) (BitVec.ofNat 64 0) dc rfl) ?_
    refine step_seq (step_assignI mQb _ (cellA C (ob + 1 + 0)) dqb (by simp [sev, mulGout, hY]; exact cellA_add8 C _)) ?_
    refine step_seq (step_assignI mQr (vv mQr0) (cellA C (od + 1 + i + 0)) dqr (by simp [mulGout])) ?_
    refine step_seq (step_assignI mJ (.const 0) (BitVec.ofNat 64 0) dj rfl) ?_
    refine step_seq (step_mono (step_mulInner (C := C) (Γr := Γr) hok x y N B0 od ob i hbb hlb (by omega) (by omega)
      (by omega) hD ⟨dv, dr, dc, dqb, dqr, dj⟩ (by simp [Γr, mulGout, hLb]) (by simp [Γr])
      (fun z hz => by
        have h1 := hn z hz
        simp only [mulTemps, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simpa [Γr, mulGout] using h1)
      (by simp [Γr, mulGout, nv]) (by simp [Γr, mulGout, nr]))
      (fun t ht => inv_envMono ht (fun z v hz => ?_)) (fun _ h => h)) ?_
    · simp only [mulGin, Γr, mulGout, Env.get_cons, cr_zero] at hz ⊢
      by_cases e1 : z = mJ
      · subst e1; simpa using hz
      by_cases e2 : z = mQr
      · subst e2; simpa using hz
      by_cases e3 : z = mQb
      · subst e3; simpa using hz
      by_cases e4 : z = mC
      · subst e4; simpa using hz
      simp [e1, e2, e3, e4] at hz ⊢; exact hz
    have hlenL : od + 1 + (Rl x y N i (limbs y).length).length ≤ B0.length := by rw [Rl_length]; omega
    have hj1 : od + 1 + i + (limbs y).length < (ctxH C (setR B0 (od + 1) (Rl x y N i (limbs y).length))).H.length := by
      show _ < (setR B0 (od + 1) _).length; rw [setR_length _ _ _ hlenL]; omega
    refine step_mono (step_heapStoreI (ctxOK_H hok _) (vv mQr) (vv mC) _ hj1 (BitVec.ofNat 64 (cr x y i (limbs y).length))
      (by simp [mulGin]; rfl) (by simp [mulGin])) (fun _ h => h) (fun t ht => ?_)
    change Inv (ctxH C ((setR B0 (od + 1) (Rl x y N i (limbs y).length)).set (od + 1 + i + (limbs y).length) _))
      s _ [] D t at ht
    rw [show od + 1 + i + (limbs y).length = od + 1 + (i + (limbs y).length) by omega,
      setR_set _ _ _ _ _ hlenL (by rw [Rl_length]; omega), Rl_row x y N i hyB (by omega)] at ht
    refine inv_envMono ht (fun z v hz => ?_)
    simp only [mulGin, Env.get_cons]
    by_cases e1 : z = mJ
    · subst e1; simp [Γr, mulGout, nj] at hz
    by_cases e2 : z = mQr
    · subst e2; simp [Γr, mulGout, nqr] at hz
    by_cases e3 : z = mQb
    · subst e3; simp [Γr, mulGout, nqb] at hz
    by_cases e4 : z = mC
    · subst e4; simp [Γr, mulGout, nc] at hz
    simp [e1, e2, e3, e4]; exact hz
  · have h0 : x / B ^ i % B = 0 := by
      have := congrArg BitVec.toNat hw
      simp only [BitVec.toNat_ofNat] at this
      rwa [Nat.mod_eq_of_lt hdx] at this
    refine step_skipM (fun t ht => ?_)
    rw [Rl_zero_row x y N i hyB h0]; exact ht
  refine step_seq (step_assignI mQa _ (cellA C (oa + 1 + i + 1)) dqa (by simp [sev, Γr, mulGout]; exact cellA_add8 C _)) ?_
  refine step_seq (step_assignI mQr0 _ (cellA C (od + 1 + i + 1)) dqr0
    (by simp [sev, Γr, mulGout]; exact cellA_add8 C _)) ?_
  refine step_mono (step_assignI mI _ (BitVec.ofNat 64 (i + 1)) di (by simp [sev, Γr, mulGout]; exact word_add1_eq i))
    (fun _ h => h) (fun t ht => inv_envMono ht (fun z v hz => ?_))
  simp only [mulGout, Env.get_cons] at hz ⊢
  by_cases e1 : z = mI
  · subst e1; simp_all
  by_cases e2 : z = mQr0
  · subst e2; simp_all [Nat.add_assoc]
  by_cases e3 : z = mQa
  · subst e3; simp_all [Nat.add_assoc]
  simp only [e1, e2, e3, ite_false] at hz
  have f : ∀ w, Γ0.get w = none → z ≠ w := fun w hw e => by subst e; rw [hw] at hz; simp at hz
  simp [Γr, mulGout, e1, e2, e3, f _ nu, hz]

def mulG3 (Γ2 : Env) (C : Ctx) (od n k : Nat) : Env :=
  (mK, BitVec.ofNat 64 k) :: (mQr, cellA C (od + 1 + k)) :: (mL, BitVec.ofNat 64 (limbs (n % B ^ k)).length) :: Γ2

theorem mul_trim {α : Type} {C : Ctx} {s : AState} {Γ2 : Env} {D : List MlS} {rest : ProgHOL 64}
    {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (n lx : Nat) (Bf W : List (BitVec 64)) (od : Nat)
    (hW : ∀ k, k < lx → Bf[od + 1 + k]? = some (BitVec.ofNat 64 (n / B ^ k % B))) (h61 : lx < 2 ^ 61)
    (hD : mR ∈ D ∧ mL ∈ D ∧ mQr ∈ D ∧ mK ∈ D)
    (hLa : Γ2.get mN = some (BitVec.ofNat 64 lx)) (hn : Γ2.get mR = none)
    (hr : SpecR (Inv (ctxH C Bf) s (mulG3 Γ2 C od n lx) [] D) rest s m R) :
    SpecR (Inv (ctxH C Bf) s (mulG3 Γ2 C od n 0) [] D) (.seq mulTrim rest) s m R := by
  obtain ⟨du, dl, dq, dk⟩ := hD
  refine specR_forI (σ := σ) (D := D) (M := []) _ _ rest lx (fun _ => ctxH C Bf) (mulG3 Γ2 C od n)
    (fun i hi => ⟨if Flapjack.Compiler.Encoders.Asm.wordCmpHOL .lower (BitVec.ofNat 64 i) (BitVec.ofNat 64 lx)
      then 1 else 0, by simp [sev, mulG3, Env.get, hLa], ?_⟩) (fun i hi => ?_) hr
  · have e := word_lt_iff i lx (by unfold B; omega) (by unfold B; omega)
    by_cases h' : i < lx
    · simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, e.mpr h', h']
    · have : ¬ BitVec.ofNat 64 i < BitVec.ofNat 64 lx := fun x => h' (e.mp x)
      simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, this, h']
  refine step_seq (step_heapLoadI' (C := ctxH C Bf) mR (vv mQr) (od + 1 + i) _ (hW i hi) du
    (by simp [mulG3]; rfl)) ?_
  refine step_seq (step_assignI mL mulTrimE (BitVec.ofNat 64 (limbs (n % B ^ (i + 1))).length) dl ?_) ?_
  · simp only [mulTrimE, sev, sev_vv, Env.get_cons, mulG3]
    simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
    rw [len_mod_succ, ← trim_word _ i _ (Nat.mod_lt _ Bpos)]
    simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
  refine step_seq (step_assignI mQr _ (cellA C (od + 1 + i + 1)) dq (by simp [sev, mulG3]; exact cellA_add8 C _)) ?_
  refine step_mono (step_assignI mK _ (BitVec.ofNat 64 (i + 1)) dk (by simp [sev, mulG3]; exact word_add1_eq i))
    (fun _ h => h) (fun t ht => inv_envMono ht (fun z v hz => ?_))
  simp only [mulG3, Env.get_cons] at hz ⊢
  by_cases e1 : z = mK
  · subst e1; simp_all
  by_cases e2 : z = mQr
  · subst e2; simp_all [Nat.add_assoc]
  by_cases e3 : z = mL
  · subst e3; simp_all
  simp only [e1, e2, e3, ite_false] at hz
  have f1 : z ≠ mR := by intro e; subst e; rw [hn] at hz; simp at hz
  simp [e1, e2, e3, f1, hz]


theorem setR_get_hi (B0 R : List (BitVec 64)) (o k : Nat) (h : o + R.length ≤ B0.length) (hk : o + R.length ≤ k) :
    (setR B0 o R)[k]? = B0[k]? := by
  simp only [setR, List.append_assoc]
  have ht : (List.take o B0).length = o := by simp; omega
  rw [List.getElem?_append_right (by omega), ht, List.getElem?_append_right (by omega), List.getElem?_drop]
  congr 1; omega

theorem fillI_eq_setR (B0 W : List (BitVec 64)) (o : Nat) (h : o + W.length ≤ B0.length) :
    fillI B0 W o W.length = setR B0 o W := by
  apply List.ext_getElem?
  intro k
  rw [fillI_get?]
  by_cases h1 : o ≤ k ∧ k < o + W.length
  · rw [ite_eq_left ⟨h1.1, h1.2, by omega⟩]
    obtain ⟨d, rfl⟩ : ∃ d, k = o + d := ⟨k - o, by omega⟩
    rw [setR_get_in _ _ _ _ h (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show d < W.length by omega)]
  · rw [ite_eq_right (by omega)]
    by_cases h2 : k < o
    · rw [setR_get_lo _ _ _ _ (by omega) h2]
    · rw [setR_get_hi _ _ _ _ h (by omega)]

def mulGz (Γ0 : Env) (C : Ctx) (od i : Nat) : Env :=
  (mZi, BitVec.ofNat 64 i) :: (mQz, cellA C (od + 1 + i)) :: Γ0

theorem mul_zero {α : Type} {C : Ctx} (hok : CtxOK C) {s : AState} {Γ0 : Env} {D : List MlS} {rest : ProgHOL 64}
    {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (N : Nat) (B0 : List (BitVec 64)) (od : Nat)
    (hdst : od + 1 + N ≤ B0.length) (h61 : N < 2 ^ 61) (hD : mQz ∈ D ∧ mZi ∈ D)
    (hN : Γ0.get mN = some (BitVec.ofNat 64 N))
    (hr : SpecR (Inv (ctxH C (fillI B0 (List.replicate N 0) (od + 1) N)) s (mulGz Γ0 C od N) [] D) rest s m R) :
    SpecR (Inv (ctxH C (fillI B0 (List.replicate N 0) (od + 1) 0)) s (mulGz Γ0 C od 0) [] D) (.seq mulZero rest) s m R := by
  obtain ⟨dq, di⟩ := hD
  have hl := fillI_length B0 (List.replicate N 0) (od + 1)
  refine specR_forI (σ := σ) (D := D) (M := []) _ _ rest N
    (fun i => ctxH C (fillI B0 (List.replicate N 0) (od + 1) i)) (mulGz Γ0 C od)
    (fun i hi => ⟨if Flapjack.Compiler.Encoders.Asm.wordCmpHOL .lower (BitVec.ofNat 64 i) (BitVec.ofNat 64 N)
      then 1 else 0, by simp [sev, mulGz, Env.get, hN], ?_⟩) (fun i hi => ?_) hr
  · have e := word_lt_iff i N (by unfold B; omega) (by unfold B; omega)
    by_cases h' : i < N
    · simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, e.mpr h', h']
    · have : ¬ BitVec.ofNat 64 i < BitVec.ofNat 64 N := fun x => h' (e.mp x)
      simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, this, h']
  have hj : od + 1 + i < (ctxH C (fillI B0 (List.replicate N 0) (od + 1) i)).H.length := by
    show _ < (fillI _ _ _ _).length; rw [hl]; omega
  refine step_seq (step_heapStoreI (ctxOK_H hok _) (vv mQz) (.const 0) _ hj 0 (by simp [mulGz]; rfl) rfl) ?_
  change Step (Inv (ctxH C ((fillI B0 (List.replicate N 0) (od + 1) i).set (od + 1 + i) 0)) s _ [] D) _ _
  rw [fillI_succ_eq _ _ _ _ _ (by simp [hi])]
  refine step_seq (step_assignI mQz _ (cellA C (od + 1 + i + 1)) dq (by simp [sev, mulGz]; exact cellA_add8 C _)) ?_
  refine step_mono (step_assignI mZi _ (BitVec.ofNat 64 (i + 1)) di (by simp [sev, mulGz]; exact word_add1_eq i))
    (fun _ h => h) (fun t ht => inv_envMono ht (fun z v hz => ?_))
  simp only [mulGz, Env.get_cons] at hz ⊢
  by_cases e1 : z = mZi
  · subst e1; simp_all
  by_cases e2 : z = mQz
  · subst e2; simp_all [Nat.add_assoc]
  simp [e1, e2] at hz ⊢; exact hz

theorem mul_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ mulLocals → (ctxEnv C ++ mulParams.zip vals).get x = none :=
  Knot.params_none C mulLocals mulParams vals (by decide) (by decide)

theorem mul_spec (C : Ctx) (hok : CtxOK C) (s : AState) (x y : Nat) (oa ob : Nat)
    (hba : BlkAt C.H oa (limbs x)) (hbb : BlkAt C.H ob (limbs y))
    (h59 : (limbs x).length + (limbs y).length < 2 ^ 59) :
    SpecR (σ := σ) (Pre C s (mulParams.zip [cellA C oa, cellA C ob])) (mulBody C) s (pure (x * y) : AM Nat)
      (PostH C s) := by
  refine specR_prologue (postH_locals C s) (mul_none C _) ?_
  unfold mulCore
  have hla0 : C.H[oa]? = some (BitVec.ofNat 64 (limbs x).length) := by simpa using hba.1
  have hlb0 : C.H[ob]? = some (BitVec.ofNat 64 (limbs y).length) := by simpa using hbb.1
  refine UD.specR_heapLoadI' mLa (vv mX) oa _ hla0 (by decide) (by simp +decide [Env.get, mulParams, ctxEnv]) ?_
  refine UD.specR_heapLoadI' mLb (vv mY) ob _ hlb0 (by decide) (by simp +decide [Env.get, mulParams, ctxEnv]) ?_
  generalize hN : (limbs x).length + (limbs y).length = N at h59
  refine specR_assignI mN _ (BitVec.ofNat 64 N) (by decide) (by simp [sev]; rw [BitVec.ofNat_add_ofNat, hN]) ?_
  refine specR_allocI mO (.panop .mul [.op .add [vv mN, .const 2], .const 8]) (N + 2) (by omega)
    (by decide) (fun v => by
      simp [sev, Env.get]
      rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, BitVec.ofNat_add_ofNat]; exact CV.mul8_eq _)
    (fun H' wsN hpre hwl hcap => ?_)
  have hbl := blkAt_len hba
  have hbl2 := blkAt_len hbb
  have hpl := hpre.length_le
  let B0 := H' ++ wsN
  have hB0 : B0.length = H'.length + (N + 2) := by simp [B0, hwl]
  have hba' : BlkAt B0 oa (limbs x) := blkAt_mono hba (hpre.trans (List.prefix_append _ _))
  have hbb' : BlkAt B0 ob (limbs y) := blkAt_mono hbb (hpre.trans (List.prefix_append _ _))
  refine specR_assignI mQz _ (cellA C (H'.length + 1 + 0)) (by decide) (by simp [sev]; exact cellA_add8 C _) ?_
  refine specR_assignI mZi (.const 0) (BitVec.ofNat 64 0) (by decide) rfl ?_
  let Γ0 : Env := [(mN, BitVec.ofNat 64 N), (mO, cellA C H'.length), (mLa, BitVec.ofNat 64 (limbs x).length),
    (mLb, BitVec.ofNat 64 (limbs y).length), (mX, cellA C oa), (mY, cellA C ob)]
  refine specR_envWeak (Γb := mulGz Γ0 C H'.length 0) (fun z v hz => ?_) ?_
  · simp only [mulGz, Γ0, Env.get_cons] at hz ⊢
    by_cases e1 : z = mZi
    · subst e1; simpa using hz
    by_cases e2 : z = mQz
    · subst e2; simpa using hz
    by_cases e3 : z = mN
    · subst e3; simpa using hz
    by_cases e4 : z = mO
    · subst e4; simpa using hz
    by_cases e5 : z = mLa
    · subst e5; simpa using hz
    by_cases e6 : z = mLb
    · subst e6; simpa using hz
    by_cases e7 : z = mX
    · subst e7; simp at hz; subst hz; simp +decide [Env.get, mulParams, ctxEnv]
    by_cases e8 : z = mY
    · subst e8; simp at hz; subst hz; simp +decide [Env.get, mulParams, ctxEnv]
    simp [e1, e2, e3, e4, e5, e6, e7, e8, Env.get] at hz
  refine mul_zero hok N B0 H'.length (by rw [hB0]; omega) (by omega) (by decide) (by simp [mulGz, Γ0]) ?_
  have ez := fillI_eq_setR B0 (List.replicate N (0 : BitVec 64)) (H'.length + 1) (by simp; rw [hB0]; omega)
  rw [List.length_replicate] at ez
  rw [ez, ← Rl_init x y N]
  refine specR_assignI mQa _ (cellA C (oa + 1 + 0)) (by decide) (by simp [sev, mulGz, Γ0]; exact cellA_add8 C _) ?_
  refine specR_assignI mQr0 _ (cellA C (H'.length + 1 + 0)) (by decide) (by simp [sev, mulGz, Γ0]; exact cellA_add8 C _) ?_
  refine specR_assignI mI (.const 0) (BitVec.ofNat 64 0) (by decide) rfl ?_
  refine specR_envWeak (Γb := mulGout Γ0 C H'.length oa 0) (fun z v hz => ?_) ?_
  · simp only [mulGout, mulGz, Env.get_cons] at hz ⊢
    by_cases e1 : z = mI
    · subst e1; simpa using hz
    by_cases e2 : z = mQr0
    · subst e2; simpa using hz
    by_cases e3 : z = mQa
    · subst e3; simpa using hz
    have f1 : z ≠ mZi := by intro e; subst e; simp [Γ0, Env.get] at hz
    have f2 : z ≠ mQz := by intro e; subst e; simp [Γ0, Env.get] at hz
    simp [e1, e2, e3, f1, f2] at hz ⊢; exact hz
  refine mul_outer hok x y N B0 H'.length oa ob hba' hbb' (by omega) (by omega) hN.symm (by rw [hB0]; omega) (by omega)
    (by decide) (by decide) (by simp [Γ0]) (by simp [Γ0]) (by simp [Γ0])
    (fun z hz => by
      simp only [mulTemps, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Γ0, Env.get])
    (by simp [Γ0, Env.get]) ?_
  refine specR_assignI mK (.const 0) (BitVec.ofNat 64 0) (by decide) rfl ?_
  refine specR_assignI mL (.const 0) (BitVec.ofNat 64 0) (by decide) rfl ?_
  refine specR_assignI mQr _ (cellA C (H'.length + 1)) (by decide) (by simp [sev, mulGout, Γ0]; exact cellA_add8 C _) ?_
  let Bf := setR B0 (H'.length + 1) (Rl x y N (limbs x).length 0)
  have hlenR : H'.length + 1 + (Rl x y N (limbs x).length 0).length ≤ B0.length := by rw [Rl_length, hB0]; omega
  have hWf : ∀ k, k < N → Bf[H'.length + 1 + k]? = some (BitVec.ofNat 64 (x * y / B ^ k % B)) := by
    intro k hk
    rw [setR_get_in _ _ _ _ hlenR (by rw [Rl_length]; exact hk)]
    have := Rl_final x y N k hk
    rw [List.getElem?_eq_getElem (by rw [Rl_length]; exact hk)] at this
    exact this
  refine specR_envWeak (Γb := mulG3 Γ0 C H'.length (x * y) 0) (fun z v hz => ?_) ?_
  · simp only [mulG3, mulGout, Env.get_cons, Nat.pow_zero, Nat.mod_one, Nat.add_zero] at hz ⊢
    by_cases e1 : z = mK
    · subst e1; simpa using hz
    by_cases e2 : z = mQr
    · subst e2; simpa using hz
    by_cases e3 : z = mL
    · subst e3; simp at hz ⊢; rw [← hz, limbs_zero]; rfl
    simp only [e1, e2, e3, ite_false] at hz ⊢
    have f1 : z ≠ mI := by intro e; subst e; simp [Γ0, Env.get] at hz
    have f2 : z ≠ mQr0 := by intro e; subst e; simp [Γ0, Env.get] at hz
    have f3 : z ≠ mQa := by intro e; subst e; simp [Γ0, Env.get] at hz
    simp [f1, f2, f3]; exact hz
  refine mul_trim (x * y) N Bf (Rl x y N (limbs x).length 0) H'.length hWf (by omega) (by decide)
    (by simp [Γ0]) (by simp [Γ0, Env.get]) ?_
  have hxB : x < B ^ (limbs x).length := (limbs_length_lt_iff x _).mp (Nat.le_refl _)
  have hyB : y < B ^ (limbs y).length := (limbs_length_lt_iff y _).mp (Nat.le_refl _)
  have hxy : x * y < B ^ N := hN ▸ prod_lt x y _ _ hxB hyB
  have hmod : x * y % B ^ N = x * y := Nat.mod_eq_of_lt hxy
  have hlf : Bf.length = B0.length := setR_length _ _ _ hlenR
  have hj2 : H'.length < (ctxH C Bf).H.length := by show _ < Bf.length; rw [hlf, hB0]; omega
  refine specR_heapStoreI (ctxOK_H hok _) (vv mO) (vv mL) _ hj2 (BitVec.ofNat 64 (limbs (x * y)).length)
    (by simp [mulG3, Γ0]; rfl) (by simp [mulG3, hmod]) ?_
  refine specR_returnI _ (cellA C H'.length) (by simp [mulG3, Γ0]) (fun t ht => ?_)
  refine ⟨_, H'.length, ?_, rfl, ?_, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩
  · exact prefix_set_ge (setR_prefix (hpre.trans (List.prefix_append _ _)) (by omega)) _ hpl _
  · have hlen := (limbs_length_lt_iff (x * y) N).mpr hxy
    constructor
    · rw [List.getElem?_set_self (by show H'.length < Bf.length; rw [hlf, hB0]; omega)]
    · intro i hi
      rw [List.getElem?_set_ne (by omega)]
      show Bf[H'.length + 1 + i]? = _
      rw [hWf i (by omega), limbs_getElem (x * y) i hi]

end

end ConPanqueque.T.Big
