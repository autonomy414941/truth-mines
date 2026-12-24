module

public import TruthMines.MixedRamification.Avoidance

/-!
# Positivity along a real arc of periods

The three pairwise orthogonal directions at the distinguished place
have signatures −,+,+. Adding a small multiple of the first to the
second leaves a positive plane.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

open KS
open scoped TensorProduct

namespace Family

theorem axis_value : Q.baseChange ℝ (project axis) = -60 + 12*t := by
  have e := polar_project axis axis
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_smul, coefficient,
    (axis_pair _).1, (axis_pair _).2] at e
  norm_num [axis] at e ⊢
  linear_combination e / 2 - 12 * t_square

theorem row_value : Q.baseChange ℝ (project row) = 220 + 100*t := by
  have e := polar_project row row
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_smul, coefficient,
    (row_pair _).1, (row_pair _).2] at e
  norm_num [row] at e ⊢
  linear_combination e / 2 + 44 * t_square

theorem column_value : Q.baseChange ℝ (project column) = -40 + 24*t := by
  have e := polar_project column column
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_smul, coefficient,
    (column_pair _).1, (column_pair _).2] at e
  norm_num [column] at e ⊢
  linear_combination e / 2 - 8 * t_square

theorem row_axis : (Q.baseChange ℝ).polarBilin (project row) (project axis) = 0 := by
  rw [polar_project, coefficient, (row_pair _).1, (row_pair _).2]
  norm_num [axis]

theorem row_column : (Q.baseChange ℝ).polarBilin (project row) (project column) = 0 := by
  rw [polar_project, coefficient, (row_pair _).1, (row_pair _).2]
  norm_num [column]

theorem axis_column : (Q.baseChange ℝ).polarBilin (project axis) (project column) = 0 := by
  rw [polar_project, coefficient, (axis_pair _).1, (axis_pair _).2]
  norm_num [column]

theorem moving_positive {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    0 < Q.baseChange ℝ (moving a) := by
  have hz : QuadraticMap.polar (Q.baseChange ℝ) (project row) (a • project axis) = 0 := by
    rw [← QuadraticMap.polarBilin_apply_apply, map_smul, row_axis, smul_zero]
  rw [moving, QuadraticMap.map_add (Q.baseChange ℝ), hz, add_zero, QuadraticMap.map_smul, smul_eq_mul,
    row_value, axis_value]
  have he : a*a ≤ 1 := by nlinarith [ha.1, ha.2]
  have hn : 12*t < 60 := by linarith [t_bounds.2]
  nlinarith [mul_le_mul_of_nonpos_right he (sub_nonpos.mpr hn.le), t_bounds.1]

theorem column_positive : 0 < Q.baseChange ℝ (project column) := by
  rw [column_value]
  linarith [t_bounds.1]

theorem moving_column (a : ℝ) :
    (Q.baseChange ℝ).polarBilin (moving a) (project column) = 0 := by
  rw [moving, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    row_column, axis_column, smul_zero, add_zero]

theorem moving_eigen (a : ℝ) :
    sqrtFive.baseChange ℝ (moving a) = t • moving a := by
  rw [moving, map_add, map_smul, project_eigen, project_eigen, smul_add, smul_comm a t]

end Family

end

end TruthMines.MixedRamification
