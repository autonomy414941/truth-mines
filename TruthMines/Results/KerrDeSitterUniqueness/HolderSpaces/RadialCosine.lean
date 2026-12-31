/- SPDX-License-Identifier: MIT -/
module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Analytic cosine of a Euclidean radius

The even cosine series gives an ordinary convergent power series in
the square of the radius, including at the origin.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped ContDiff NNReal ENNReal

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces


variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private def radialCosSeries : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ (fun n => (-1:ℝ)^n / ((2*n).factorial:ℝ))

private theorem radialCosSeries_radius_pos : 0 < radialCosSeries.radius := by
  have h : (1:ℝ≥0∞) ≤ radialCosSeries.radius := by
    apply radialCosSeries.le_radius_of_bound 1 (r := 1)
    intro n
    rw [radialCosSeries,FormalMultilinearSeries.ofScalars_norm,NNReal.coe_one,one_pow,mul_one,
      norm_div,norm_pow,norm_neg,norm_one,one_pow]
    have h : (1:ℝ) ≤ ((2*n).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [Real.norm_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).2 h
  exact zero_lt_one.trans_le h

omit [InnerProductSpace ℝ X] in
private theorem cos_norm_eq_series (x : X) :
    Real.cos ‖x‖ = radialCosSeries.sum (‖x‖^2) := by
  rw [Real.cos_eq_tsum]
  change _ = FormalMultilinearSeries.ofScalarsSum _ _
  rw [FormalMultilinearSeries.ofScalars_sum_eq]
  apply tsum_congr
  intro n
  rw [← pow_mul]
  ring

/-- The actual cosine of a Euclidean radius is analytic, not merely
smooth away from its axis. -/
theorem contDiff_cos_norm : ContDiff ℝ ω (fun x : X => Real.cos ‖x‖) := by
  apply contDiff_iff_contDiffAt.2
  intro x
  by_cases hx : x = 0
  · subst x
    have ha := (radialCosSeries.hasFPowerSeriesOnBall radialCosSeries_radius_pos).analyticAt
    have hc : ContDiffAt ℝ ω radialCosSeries.sum (‖(0:X)‖^2) := by
      simpa using ha.contDiffAt
    rw [show (fun x : X => Real.cos ‖x‖) = fun x : X => radialCosSeries.sum (‖x‖^2) from
      funext cos_norm_eq_series]
    exact hc.comp 0 (contDiff_norm_sq ℝ).contDiffAt
  · exact Real.contDiff_cos.contDiffAt.comp x (contDiffAt_norm ℝ hx)

end TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
end
