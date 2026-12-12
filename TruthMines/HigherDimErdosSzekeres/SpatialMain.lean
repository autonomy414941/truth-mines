import TruthMines.HigherDimErdosSzekeres.SpatialEightGon
import TruthMines.HigherDimErdosSzekeres.SpatialNineGon
import TruthMines.HigherDimErdosSzekeres.SpatialSevenGon

/-!
# Spatial Three-Dimensional Erdős–Szekeres and Convex Hole Lower Bounds

Combines the three-dimensional general-position witnesses in `ℝ^3` to establish unconditional
kernel-verified lower bounds `g^(3)(7) ≥ 13`, `h^(3)(7) ≥ 13`, `g^(3)(8) ≥ 17`, `h^(3)(8) ≥ 17`,
`g^(3)(9) ≥ 20`, `h^(3)(9) ≥ 20`, `g^(3)(10) ≥ 21`, and `h^(3)(10) ≥ 21`.
-/

set_option autoImplicit false

namespace TruthMines.HigherDimErdosSzekeres

/-- Combined spatial seven-gon lower bounds: `g^(3)(7) ≥ 13` and `h^(3)(7) ≥ 13`. -/
theorem spatial_seven_gon_and_hole_lower_bounds :
    ((13 : ℕ) : ENat) ≤ erdosSzekeresThreshold 3 7 ∧
    ((13 : ℕ) : ENat) ≤ convexHoleThreshold 3 7 :=
  ⟨erdosSzekeresThreshold_three_seven_ge, convexHoleThreshold_three_seven_ge⟩

/-- Combined spatial eight-gon lower bounds: `g^(3)(8) ≥ 17` and `h^(3)(8) ≥ 17`. -/
theorem spatial_eight_gon_and_hole_lower_bounds :
    ((17 : ℕ) : ENat) ≤ erdosSzekeresThreshold 3 8 ∧
    ((17 : ℕ) : ENat) ≤ convexHoleThreshold 3 8 :=
  ⟨erdosSzekeresThreshold_three_eight_ge, convexHoleThreshold_three_eight_ge⟩

/-- Combined spatial nine-gon and ten-gon lower bounds: `g^(3)(9) ≥ 20`, `h^(3)(9) ≥ 20`,
`g^(3)(10) ≥ 21`, and `h^(3)(10) ≥ 21`. -/
theorem spatial_nine_and_ten_gon_lower_bounds :
    ((20 : ℕ) : ENat) ≤ erdosSzekeresThreshold 3 9 ∧
    ((20 : ℕ) : ENat) ≤ convexHoleThreshold 3 9 ∧
    ((21 : ℕ) : ENat) ≤ erdosSzekeresThreshold 3 10 ∧
    ((21 : ℕ) : ENat) ≤ convexHoleThreshold 3 10 :=
  ⟨erdosSzekeresThreshold_three_nine_ge, convexHoleThreshold_three_nine_ge,
    erdosSzekeresThreshold_three_ten_ge, convexHoleThreshold_three_ten_ge⟩

/-- Combined spatial threshold summary across `k ∈ {7, 8, 9, 10}` in `ℝ^3`. -/
theorem spatial_erdos_szekeres_flagship_bounds :
    ((13 : ℕ) : ENat) ≤ erdosSzekeresThreshold 3 7 ∧
    ((13 : ℕ) : ENat) ≤ convexHoleThreshold 3 7 ∧
    ((17 : ℕ) : ENat) ≤ erdosSzekeresThreshold 3 8 ∧
    ((17 : ℕ) : ENat) ≤ convexHoleThreshold 3 8 ∧
    ((20 : ℕ) : ENat) ≤ erdosSzekeresThreshold 3 9 ∧
    ((20 : ℕ) : ENat) ≤ convexHoleThreshold 3 9 ∧
    ((21 : ℕ) : ENat) ≤ erdosSzekeresThreshold 3 10 ∧
    ((21 : ℕ) : ENat) ≤ convexHoleThreshold 3 10 :=
  ⟨erdosSzekeresThreshold_three_seven_ge, convexHoleThreshold_three_seven_ge,
    erdosSzekeresThreshold_three_eight_ge, convexHoleThreshold_three_eight_ge,
    erdosSzekeresThreshold_three_nine_ge, convexHoleThreshold_three_nine_ge,
    erdosSzekeresThreshold_three_ten_ge, convexHoleThreshold_three_ten_ge⟩

end TruthMines.HigherDimErdosSzekeres
