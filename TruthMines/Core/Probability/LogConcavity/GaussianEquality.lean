module

public import TruthMines.Core.Probability.LogConcavity.Normalized
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian equality in the uniform-curvature variance bound

The quadratic potential on the real line and the identity test show
the universal coefficient in the constant-curvature inequality is
attained. The law is identified with Mathlib's actual real Gaussian.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory NNReal

noncomputable section

namespace TruthMines.Core.Probability.LogConcavity

/-- The canonical tilt by a quadratic potential is the real Gaussian of
variance equal to the reciprocal curvature. -/
theorem quadraticPotential_tilt_eq_gaussianReal {ρ : ℝ} (hρ : 0 < ρ) :
    (volume : Measure ℝ).tilted (fun x ↦ -(ρ / 2 * x ^ 2)) = gaussianReal 0 (ρ⁻¹).toNNReal := by
  let v := (ρ⁻¹).toNNReal
  have hv : v ≠ 0 := by
    dsimp [v]
    exact ne_of_gt (Real.toNNReal_pos.mpr (inv_pos.mpr hρ))
  have hvc : (v : ℝ) = ρ⁻¹ := Real.coe_toNNReal _ (inv_nonneg.mpr hρ.le)
  have hZ : (∫ x : ℝ, Real.exp (-(ρ / 2 * x ^ 2))) = Real.sqrt (2 * Real.pi * (v : ℝ)) := by
    have he : (fun x : ℝ ↦ Real.exp (-(ρ / 2 * x ^ 2))) = (fun x ↦ Real.exp (-(ρ / 2) * x ^ 2)) := by
      funext x
      congr 1
      ring
    rw [he, integral_gaussian, hvc]
    congr 1
    ring
  rw [Measure.tilted, gaussianReal_of_var_ne_zero _ hv, gaussianPDF_def, gaussianPDFReal_def]
  congr 1
  funext x
  apply congrArg ENNReal.ofReal
  change Real.exp (-(ρ / 2 * x ^ 2)) / (∫ y, Real.exp (-(ρ / 2 * y ^ 2))) =
    (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ)))
  rw [hZ, sub_zero, hvc]
  have he : -(x ^ 2) / (2 * ρ⁻¹) = -(ρ / 2 * x ^ 2) := by field_simp [hρ.ne']; ring
  rw [he]
  ring

/-- The universal Poincaré coefficient is attained by the identity
observable for the normalized quadratic potential on the real line. -/
theorem brascampLieb_uniform_gaussian_equality {ρ : ℝ} (hρ : 0 < ρ) :
    Var[id; (volume : Measure ℝ).tilted (fun x ↦ -(ρ / 2 * x ^ 2))] =
      (∫ x, ‖fderiv ℝ (id : ℝ → ℝ) x‖ ^ 2
        ∂((volume : Measure ℝ).tilted (fun y ↦ -(ρ / 2 * y ^ 2)))) / ρ := by
  rw [quadraticPotential_tilt_eq_gaussianReal hρ, variance_id_gaussianReal]
  simp [Real.coe_toNNReal _ (inv_nonneg.mpr hρ.le), fderiv_id, ContinuousLinearMap.norm_id, one_div]

end TruthMines.Core.Probability.LogConcavity
