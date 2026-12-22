module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometry of an oriented Weyl rod endpoint

The positive distance scale at the north junction is
`sqrt (ρ² + z²) - z`, with `z` measured from that junction. The
oriented south junction reverses the sign of `z`. These are the scales
of the axial norm in regular rotation coordinates. This file starts by
relating the scale to the actual Killing Gram determinant and the
uniform quadratic-sector estimate on the Weyl height.
-/

@[expose] public section

namespace TruthMines.Core.Geometry.Lorentzian.Ernst

noncomputable section

/-- Negative determinant of a Lorentzian Killing Gram matrix under the
scaling of the regular rotation and corotation frame by their geometric
normal coordinates. -/
theorem neg_det_scaled_killing_gram (u v a b d : ℝ) :
    - (!![u^2*a, u*v*b; u*v*b, v^2*d] : Matrix (Fin 2) (Fin 2) ℝ).det =
      (u*v)^2 * (b^2-a*d) := by
  simp [Matrix.det_fin_two]
  ring

/-- At an interior point of a regular quadrant, the Weyl area radius is
the product of the two axis distances and a nonsingular metric factor. -/
theorem areaRadius_of_regular_killing_frame {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (a b d : ℝ) :
    √(- (!![u^2*a, u*v*b; u*v*b, v^2*d] : Matrix (Fin 2) (Fin 2) ℝ).det) =
      u*v*√(b^2-a*d) := by
  rw [neg_det_scaled_killing_gram, Real.sqrt_mul (sq_nonneg (u*v)), Real.sqrt_sq (mul_nonneg hu hv)]

/-- Positive axial scale for the north endpoint, with centered Weyl height. -/
def endpointAxialScale (ρ z : ℝ) : ℝ := √(ρ^2+z^2)-z

/-- Uniform corner comparison: the axis scale is comparable to the
squared regular rotation coordinate, even in arbitrarily thin sectors.
The inputs are quadratic bounds from the conjugate Weyl coordinate and
biquadratic bounds from the Killing area radius. -/
theorem endpointAxialScale_bounds
    {u v ρ z a A b B : ℝ} (hρ : 0 < ρ) (hb : 0 ≤ b) (hB : 0 ≤ B)
    (hzₗ : a*v^2-B*u^2 ≤ z) (hzᵤ : z ≤ A*v^2-b*u^2)
    (hρₗ : 4*b*A*u^2*v^2 ≤ ρ^2) (hρᵤ : ρ^2 ≤ 4*B*a*u^2*v^2) :
    2*b*u^2 ≤ endpointAxialScale ρ z ∧ endpointAxialScale ρ z ≤ 2*B*u^2 := by
  let R := √(ρ^2+z^2)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR₂ : R^2=ρ^2+z^2 := Real.sq_sqrt (by positivity)
  have hRz : 0 < R+z := by
    by_contra H
    have hneg : 0 ≤ -z-R := by linarith [le_of_not_gt H]
    have hcon : 0 ≤ -z+R := by linarith
    nlinarith only [hR₂,mul_nonneg hneg hcon,sq_pos_of_pos hρ]
  have hfactor (t : ℝ) : (t-(R-z))*(t+R+z) = t^2 + 2*z*t - ρ^2 := by
    linear_combination -hR₂
  have hl : (2*b*u^2-(R-z))*(2*b*u^2+R+z) ≤ 0 := by
    rw [hfactor]
    nlinarith only [hρₗ, mul_nonneg (show 0 ≤ 4*b*u^2 by positivity) (sub_nonneg.mpr hzᵤ)]
  have hu : 0 ≤ (2*B*u^2-(R-z))*(2*B*u^2+R+z) := by
    rw [hfactor]
    nlinarith only [hρᵤ, mul_nonneg (show 0 ≤ 4*B*u^2 by positivity) (sub_nonneg.mpr hzₗ)]
  change 2*b*u^2 ≤ R-z ∧ R-z ≤ 2*B*u^2
  constructor
  · apply le_of_not_gt
    intro H
    have hp : 0 < 2*b*u^2+R+z := by linarith [show 0 ≤ 2*b*u^2 by positivity]
    exact (not_lt_of_ge hl) (mul_pos (sub_pos.mpr H) hp)
  · apply le_of_not_gt
    intro H
    have hp : 0 < 2*B*u^2+R+z := by linarith [show 0 ≤ 2*B*u^2 by positivity]
    exact (not_lt_of_ge hu) (mul_neg_of_neg_of_pos (sub_neg.mpr H) hp)

end

end TruthMines.Core.Geometry.Lorentzian.Ernst
