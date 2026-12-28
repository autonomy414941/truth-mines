module

public import TruthMines.Results.FiveBody.Radial
public import Mathlib.Tactic.Module

/-!
# Newtonian potential, gradient and tidal tensor
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-- Potential per unit mass product. -/
def newton (y : Space) : ℝ := -(1/‖y‖)

/-- Its gradient at nonzero separation. -/
def grav (y : Space) : Space := (1/‖y‖^3) • y

/-- Linear part of the change of gradient. -/
def tidal (y z : Space) : Space :=
  (1/‖y‖^3) • z - (3*⟪y,z⟫/‖y‖^5) • y

lemma grav_neg (y : Space) : grav (-y) = -grav y := by
  simp [grav]

lemma grav_norm (y : Space) : ‖grav y‖ = 1/‖y‖^2 := by
  rw [grav, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  by_cases h : y = 0
  · simp [h]
  · have := norm_pos_iff.mpr h
    field_simp

lemma tidal_smul (y z : Space) (r : ℝ) : tidal y (r • z) = r • tidal y z := by
  rw [tidal, tidal, real_inner_smul_right]
  module

lemma half_norm {y z : Space} (h : ‖z‖ ≤ ‖y‖/2) : ‖y‖ ≤ 2*‖y+z‖ := by
  have he := norm_sub_norm_le y (y+z)
  rw [sub_add_cancel_left, norm_neg] at he
  linarith

lemma perturb_nonzero {y z : Space} (hy : y ≠ 0) (h : ‖z‖ ≤ ‖y‖/2) : y+z ≠ 0 :=
  norm_pos_iff.mp (by linarith [half_norm h,norm_pos_iff.mpr hy])

lemma radial_diff (y z : Space) : |‖y+z‖ - ‖y‖| ≤ ‖z‖ := by
  simpa using abs_norm_sub_norm_le (y+z) y

lemma newton_error {y z : Space} (hy : y ≠ 0) (h : ‖z‖ ≤ ‖y‖/2) :
    |newton (y+z) - newton y - ⟪grav y,z⟫| ≤ 3 * ‖z‖^2 / ‖y‖^3 := by
  simp only [newton, sub_neg_eq_add, grav, real_inner_smul_left, one_div, inv_mul_eq_div]
  simpa only [one_div] using Radial.inv_error (norm_pos_iff.mpr hy) (norm_pos_iff.mpr (perturb_nonzero hy h))
    (half_norm h) (radial_diff _ _) (norm_add_sq_real _ _)

lemma grav_variation {y z : Space} (hy : y ≠ 0) (h : ‖z‖ ≤ ‖y‖/2) :
    ‖grav (y+z) - grav y‖ ≤ 22 * ‖z‖ / ‖y‖^3 := by
  have ha := norm_pos_iff.mpr hy
  have hb := norm_pos_iff.mpr (perturb_nonzero hy h)
  have hc := half_norm h
  have hd := Radial.inv_cube_diff ha hb hc (radial_diff _ _)
  rw [grav,grav, show (1/‖y+z‖^3) • (y+z) - (1/‖y‖^3) • y =
    (1/‖y+z‖^3 - 1/‖y‖^3) • y + (1/‖y+z‖^3) • z by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (show 0 < 1 / ‖y+z‖^3 by positivity)]
  calc
    _ ≤ 14*‖z‖/‖y‖^4 * ‖y‖ + 1/(‖y‖/2)^3 * ‖z‖ := by gcongr; linarith
    _ = _ := by field_simp; ring

lemma grav_error {y z : Space} (hy : y ≠ 0) (h : ‖z‖ ≤ ‖y‖/2) :
    ‖grav (y+z) - grav y - tidal y z‖ ≤ 38 * ‖z‖^2 / ‖y‖^4 := by
  have ha := norm_pos_iff.mpr hy
  have hb := norm_pos_iff.mpr (perturb_nonzero hy h)
  have hc := half_norm h
  have hd := Radial.inv_cube_diff ha hb hc (radial_diff _ _)
  have he := Radial.inv_cube_error ha hb hc (radial_diff _ _) (norm_add_sq_real _ _)
  rw [show grav (y+z) - grav y - tidal y z =
    (1/‖y+z‖^3 - 1/‖y‖^3 + 3*⟪y,z⟫/‖y‖^5) • y + (1/‖y+z‖^3 - 1/‖y‖^3) • z by
      unfold grav tidal; module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    _ ≤ 24*‖z‖^2/‖y‖^5 * ‖y‖ + 14*‖z‖/‖y‖^4 * ‖z‖ := by gcongr
    _ = _ := by field_simp; ring

end TruthMines.FiveBody
