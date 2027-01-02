/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialLiftFlatKernelBounds
import Mathlib.Tactic

/-! # The actual annular sector geometry

The signed/radial meridional projections contract the true
Euclidean distance. At a flat principal-quadrant center,
the larger coordinate stays uniformly comparable to the center
radius throughout the true radius-quarter annular ball.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

theorem signedRadialFlatProjection_dist_le (j:ℕ)(x y:Euclidean (1+(j+2))):
    dist (signedRadialFlatProjection j x) (signedRadialFlatProjection j y)≤dist x y:=by
  unfold signedRadialFlatProjection
  rw [dist_eq_norm,dist_eq_norm,←meridionalDistance_eq_norm,←euclideanSignedRadialSplit_distance (j+2) x y]
  exact meridionalDistance_le id norm _ _ _ (by simp [Real.norm_eq_abs]) (abs_norm_sub_norm_le _ _)

theorem radialSignedFlatProjection_dist_le (j:ℕ)(x y:Euclidean ((j+2)+1)):
    dist (radialSignedFlatProjection j x) (radialSignedFlatProjection j y)≤dist x y:=by
  unfold radialSignedFlatProjection
  rw [dist_eq_norm,dist_eq_norm,←meridionalDistance_eq_norm,←euclideanRadialSignedSplit_distance (j+2) x y]
  exact meridionalDistance_le norm id _ _ _ (abs_norm_sub_norm_le _ _) (by simp [Real.norm_eq_abs])

/-- On a small genuine annular disk the nonradial, larger
coordinate is bounded below, without an inverse-axis weight
estimate outside this disk. -/
theorem annular_sector_coordinate_bound {z₀:E₂}(h₀:∀i:Fin 2,0≤z₀ i)
    (i:Fin 2)(hlarge:∀j:Fin 2,z₀ j≤z₀ i)
    (hz:0<‖z₀‖):
    ∀z∈ball z₀ (‖z₀‖/4),‖z₀‖/4≤z i∧3*‖z₀‖/4≤‖z‖:=by
  have H0:=pow_le_pow_left₀ (h₀ 0) (hlarge 0) 2
  have H1:=pow_le_pow_left₀ (h₀ 1) (hlarge 1) 2
  have H:‖z₀‖^2=(z₀ 0)^2+(z₀ 1)^2:=by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp [Real.norm_eq_abs,sq_abs]
  have hlarge':‖z₀‖/2≤z₀ i:=by
    by_contra! h
    have h':=mul_pos (show 0<‖z₀‖-2*z₀ i by linarith)
      (add_pos_of_pos_of_nonneg hz (mul_nonneg (by norm_num : 0≤(2:ℝ)) (h₀ i)))
    nlinarith [sq_nonneg (z₀ i)]
  intro z h
  have hd:‖z-z₀‖<‖z₀‖/4:=by simpa only [dist_eq_norm] using mem_ball.mp h
  have hi:|z i-z₀ i|≤‖z-z₀‖:=by
    simpa only [PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (z-z₀) i
  have ht:‖z₀‖≤‖z‖+‖z-z₀‖:=by
    calc
      _=‖z+(z₀-z)‖:=by congr 1;abel
      _≤‖z‖+‖z₀-z‖:=norm_add_le _ _
      _=_:=by rw [norm_sub_rev]
  exact ⟨by linarith [(abs_le.mp hi).1],by linarith⟩

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
end
