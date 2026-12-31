module

public import TruthMines.Results.UnitDistanceDensity2D.Statement
public import TruthMines.Core.Geometry.QuaternionRotation

/-!
# Planar coordinate helpers

Two-dimensional vector construction and coordinate identities used in the planar
rotation and spectral proofs. Density and periodization use the canonical Core API.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity2D

/-- Construct a vector `(x, y)` in `Space2 = ℝ²`. -/
noncomputable abbrev mk2 (x y : ℝ) : Space2 :=
  TruthMines.Core.Geometry.QuaternionRotation.mk2 x y

@[simp]
theorem mk2_apply_zero (x y : ℝ) : mk2 x y 0 = x := rfl

@[simp]
theorem mk2_apply_one (x y : ℝ) : mk2 x y 1 = y := rfl

theorem norm_sq_eq_two (v : Space2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 :=
  TruthMines.Core.Geometry.QuaternionRotation.norm_sq_eq_two v

theorem inner_eq_two (u v : Space2) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

end TruthMines.UnitDistanceDensity2D
