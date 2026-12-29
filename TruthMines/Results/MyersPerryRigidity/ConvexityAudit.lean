/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.MyersPerryRigidity.Convexity
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace TruthMines.Results.MyersPerryRigidity

/-- The mixed tangent Hessian error includes the independent norm bound
M for X. Here z = sqrt ρ, y = ‖Y‖ and 0 ≤ z ≤ 1. This is the scalar
part of the geometric estimate, not a proof of its geometric bounds. -/
theorem mixed_hessian_bound {ρ z y C₁ C₂ M c Hxx Hxy Hyy : ℝ}
    (hρ : 0 ≤ ρ) (hz : 0 ≤ z) (hz₁ : z ≤ 1)
    (hy : 0 ≤ y) (hyz : y ≤ C₂*z)
    (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hM : 0 ≤ M)
    (hx : Hxx ≤ -c*ρ) (hxy : |Hxy| ≤ C₁*ρ*M*y)
    (hyy : |Hyy| ≤ C₁*ρ*y^2) :
    Hxx + 2*Hxy + Hyy ≤ -c*ρ + (C₁*(2*M*C₂+C₂^2))*ρ*z := by
  have hs : z^2 ≤ z := by nlinarith [mul_nonneg hz (sub_nonneg.mpr hz₁)]
  have hsq : y^2 ≤ (C₂*z)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hyz) (add_nonneg hy (mul_nonneg h₂ hz))]
  have hsq' : y^2 ≤ C₂^2*z := calc
    y^2 ≤ (C₂*z)^2 := hsq
    _ = C₂^2 * z^2 := by ring
    _ ≤ C₂^2*z := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
  have hxy' : Hxy ≤ C₁*ρ*M*(C₂*z) :=
    (le_abs_self Hxy).trans (hxy.trans (mul_le_mul_of_nonneg_left hyz
      (mul_nonneg (mul_nonneg h₁ hρ) hM)))
  have hyy' : Hyy ≤ C₁*ρ*(C₂^2*z) :=
    (le_abs_self Hyy).trans (hyy.trans (mul_le_mul_of_nonneg_left hsq'
      (mul_nonneg h₁ hρ)))
  calc
    _ ≤ -c*ρ + 2*(C₁*ρ*M*(C₂*z)) + C₁*ρ*(C₂^2*z) := by
      linarith only [hx,hxy',hyy']
    _ = _ := by ring

/-- Algebraic expansion of the lower-order null log-weight potential.
The inputs Lf, Lp, boxp and boxs stand for the corresponding actual
derivatives after the product/quotient identities have been proved.
This isolates the scalar ring identity only. -/
theorem null_potential_expansion {s f Lf p Lp boxp boxs lam : ℝ}
    (hs : 0 < s) :
    -(lam*(s*boxp-2*Lp+(2*f-boxs)*p)/s^2) -
      2*(lam/s)*(lam*(lam+1/2)*(Lf-f^2)/s) -
      2*(lam*f/(2*s))*(lam*(lam+1/2)*f/s) =
      lam^2*(lam+1/2)*(f^2-2*Lf)/s^2 -
        lam*(s*boxp-2*Lp+(2*f-boxs)*p)/s^2 := by
  field_simp [hs.ne']
  ring

end TruthMines.Results.MyersPerryRigidity
