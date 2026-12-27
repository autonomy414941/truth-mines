module

public import Scratch15.Transfer
public import Mathlib.NumberTheory.LSeries.Linearity

/-!
Logarithmic derivative coefficients before any analytic continuation.
The arithmetic function is obtained by Dirichlet inversion of the
actual integral coefficients of the number-field L-series.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Projection.Euler
open TruthMines.Core.NumberTheory.EllipticArithmetic
open scoped LSeries.notation

variable {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)

def coeff : ArithmeticFunction ℂ where
  toFun n := W.LFunction n
  map_zero' := by simp

theorem isUnit_coeff : IsUnit (coeff W) := by
  rw [ArithmeticFunction.isUnit_iff_isUnit_apply_one]
  simp [coeff, LFunction.numberField_LFunction_one]

def target : ArithmeticFunction ℂ where
  toFun n := -LSeries.logMul (coeff W) n
  map_zero' := by simp [LSeries.logMul]

/-- With the sign of L'/L. -/
def jump : ArithmeticFunction ℂ :=
  target W * ↑((isUnit_coeff W).unit⁻¹)

theorem jump_convolution : ⇑(jump W) ⍟ ⇑(coeff W) = fun n => -LSeries.logMul (coeff W) n := by
  rw [ArithmeticFunction.coe_mul]
  have h : (jump W) * coeff W = target W := by
    unfold jump
    rw [mul_assoc, (isUnit_coeff W).val_inv_mul, mul_one]
  rw [h]
  rfl

/-- Proved directly from the Dirichlet series. The conditional input
is summability of the signed jumps, only needed far to the right. -/
theorem logDeriv_eq {s : ℂ} (hs : 3/2 < s.re)
    (hj : LSeriesSummable (jump W) s) :
    logDeriv W.LSeries s = LSeries (jump W) s := by
  have ha : LSeries.abscissaOfAbsConv (coeff W) < s.re :=
    lt_of_le_of_lt (LFunction.abscissaOfAbsConv_numberField_LFunction_le W)
      (EReal.coe_lt_coe_iff.mpr hs)
  have hc := LSeries_convolution' hj (LSeriesSummable_of_abscissaOfAbsConv_lt_re ha)
  rw [jump_convolution] at hc
  change LSeries (-(LSeries.logMul (coeff W))) s =
    LSeries (jump W) s * LSeries (coeff W) s at hc
  rw [LSeries_neg] at hc
  rw [logDeriv_apply, div_eq_iff (LFunction.weierstrassLSeries_ne_zero W hs)]
  exact (LSeries_hasDerivAt ha).deriv.trans hc

end Projection.Euler
