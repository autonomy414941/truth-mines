import TruthMines.HigherDimErdosSzekeres.FiveDimNineGon
import TruthMines.HigherDimErdosSzekeres.FourDimEightGon
import TruthMines.HigherDimErdosSzekeres.FourDimNineGon

/-!
# Higher-Dimensional Erdős–Szekeres and Convex Hole Lower Bounds

This module combines the five-dimensional and four-dimensional general-position witnesses to
establish unconditional kernel-verified lower bounds:

- `g^(5)(9) ≥ 13` and `h^(5)(9) ≥ 13` (`FiveDimNineGon.lean`),
- `g^(4)(8) ≥ 13` and `h^(4)(8) ≥ 13` (`FourDimEightGon.lean`),
- `g^(4)(9) ≥ 15` and `h^(4)(9) ≥ 15` (`FourDimNineGon.lean`).

Combined with Scheucher's upper bounds (`arXiv:2105.08406`), the first four settle the exact
values `g^(5)(9) = h^(5)(9) = 13` and `g^(4)(8) = h^(4)(8) = 13`, while `g^(4)(9) ≥ 15` and
`h^(4)(9) ≥ 15` settle `FourDimNineGonLowerBound`.
-/

set_option autoImplicit false

namespace TruthMines.HigherDimErdosSzekeres

/-- Combined five-dimensional lower bounds: `g^(5)(9) ≥ 13` and `h^(5)(9) ≥ 13`. -/
theorem five_dim_nine_gon_and_hole_lower_bounds :
    ((13 : ℕ) : ENat) ≤ erdosSzekeresThreshold 5 9 ∧
    ((13 : ℕ) : ENat) ≤ convexHoleThreshold 5 9 :=
  ⟨erdosSzekeresThreshold_five_nine_ge, convexHoleThreshold_five_nine_ge⟩

/-- Combined four-dimensional lower bounds: `g^(4)(8) ≥ 13` and `h^(4)(8) ≥ 13`. -/
theorem four_dim_eight_gon_and_hole_lower_bounds :
    ((13 : ℕ) : ENat) ≤ erdosSzekeresThreshold 4 8 ∧
    ((13 : ℕ) : ENat) ≤ convexHoleThreshold 4 8 :=
  ⟨erdosSzekeresThreshold_four_eight_ge, convexHoleThreshold_four_eight_ge⟩

/-- Combined four-dimensional nine-gon lower bounds: `g^(4)(9) ≥ 15` and `h^(4)(9) ≥ 15`. -/
theorem four_dim_nine_gon_and_hole_lower_bounds :
    ((15 : ℕ) : ENat) ≤ erdosSzekeresThreshold 4 9 ∧
    ((15 : ℕ) : ENat) ≤ convexHoleThreshold 4 9 :=
  ⟨erdosSzekeresThreshold_four_nine_ge, convexHoleThreshold_four_nine_ge⟩

/-- Combined flagship threshold summary for all higher-dimensional instances. -/
theorem higher_dim_erdos_szekeres_flagship_bounds :
    ((13 : ℕ) : ENat) ≤ erdosSzekeresThreshold 5 9 ∧
    ((13 : ℕ) : ENat) ≤ convexHoleThreshold 5 9 ∧
    ((13 : ℕ) : ENat) ≤ erdosSzekeresThreshold 4 8 ∧
    ((13 : ℕ) : ENat) ≤ convexHoleThreshold 4 8 ∧
    ((15 : ℕ) : ENat) ≤ erdosSzekeresThreshold 4 9 ∧
    ((15 : ℕ) : ENat) ≤ convexHoleThreshold 4 9 :=
  ⟨erdosSzekeresThreshold_five_nine_ge, convexHoleThreshold_five_nine_ge,
    erdosSzekeresThreshold_four_eight_ge, convexHoleThreshold_four_eight_ge,
    erdosSzekeresThreshold_four_nine_ge, convexHoleThreshold_four_nine_ge⟩

end TruthMines.HigherDimErdosSzekeres
