/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Analytic.ZetaVerticalBounds

/-! Compatibility API for the general pole-removed zeta and Euler–Maclaurin estimates.
The verified mathematics now lives under Core, with no duplicate proof. -/

@[expose] public section

namespace TruthMines.Results.BeyondEndoscopySymPower

export TruthMines.Core.NumberTheory.Analytic.ZetaVerticalBounds (
  zetaMulSubOne zetaMulSubOne_one zetaMulSubOne_eq_of_ne riemannZeta_eq_zetaMulSubOne_div
  differentiable_zetaMulSubOne continuous_zetaMulSubOne exists_zetaMulSubOne_ball_bounds trapezoidTerm
  trapezoidStep_eq trapezoid_weight_integral norm_trapezoidTerm_le summable_trapezoidTerm
  hasDerivAt_trapezoidTerm differentiable_trapezoidTerm differentiableOn_tsum_trapezoidTerm trapezoid_partial_sum_eq
  zetaMulSubOne_eq_trapezoid riemannZeta_eq_trapezoid_one riemannZeta_eq_trapezoid_cutoff tsum_trapezoidTerm_one
  hasSum_deriv_trapezoidTerm_one norm_trapezoid_tail_le norm_riemannZeta_one_add_le_log norm_riemannZeta_strip_le_rpow)

end TruthMines.Results.BeyondEndoscopySymPower
