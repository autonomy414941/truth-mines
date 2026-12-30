module

public import TruthMines.Core.Analysis.BesselKernels

/-!
# Backwards-Compatible Re-Exports of Integer-Order Bessel Kernels

The shared integer-order Bessel function `J_n` and four-dimensional radial spherical kernel `Ω₄`
foundations live in `TruthMines.Core.Analysis.BesselKernels` and are re-exported here in
`TruthMines.UnitDistanceDensity4D` so existing packages and concurrent branches resolve unchanged.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity4D

export TruthMines.Core.Analysis.BesselKernels (
  besselJ
  omega4
  omega4Deriv
  omega4Deriv2
  besselJDeriv
  besselJ2Deriv2
  besselJ_zero_at_zero
  besselJ_succ_at_zero
  abs_besselJ_le_one
  integral_sin_sq_zero_pi
  omega4_zero
  abs_omega4_le_one
  continuous_besselJ
  hasDerivAt_besselJ_zero
  hasDerivAt_besselJ_succ
  hasDerivAt_besselJ
  mul_besselJ_add_eq
  omega4_eq_besselJ_zero_add_two
  mul_omega4_eq_two_besselJ_one
  omega4_eq_two_besselJ_one_div
  hasDerivAt_omega4
  omega4Deriv_eq_neg_two_besselJ_two_div
  hasDerivAt_omega4_scale
  abs_omega4_diff_quotient_le
  hasDerivAt_omega4Deriv
  hasDerivAt_besselJ2Deriv
  abs_besselJ2Deriv2_le_one
  abs_omega4Deriv2_le_quarter
  omega4Deriv2_eq_large
  besselJ2Deriv2_eq_large
  besselJSuccDeriv2
  hasDerivAt_besselJDeriv_succ
  bessel_ode_succ
  le_of_second_deriv_bound
)

theorem omega4_neg (x : ℝ) : omega4 (-x) = omega4 x := by
  unfold omega4
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [neg_mul, Real.cos_neg]

end TruthMines.UnitDistanceDensity4D
