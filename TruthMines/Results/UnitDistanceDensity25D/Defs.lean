module

public import TruthMines.Results.UnitDistanceDensity25D.Statement

/-!
# Helper Lemmas for Unit-Distance-Avoiding Density and Measurable Colorings in `ℝ²⁵`

Provides the coloring and measurable chromatic number deduction lemmas from an upper bound on
`unitDistanceSupremeDensity` (definitions live in `Statement.lean`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity25D

open MeasureTheory

theorem not_exists_measurableUnitDistanceColoring_of_supreme_le {k : ℕ} {B : ℝ}
    (hB : unitDistanceSupremeDensity ≤ B) (hB_nn : 0 ≤ B) (hkB : (k : ℝ) * B < 1) :
    ¬ ∃ c : Space25 → Fin k, IsMeasurableUnitDistanceColoring k c := by
  rintro ⟨c, hc⟩
  have hge := TruthMines.Core.Geometry.EuclideanPeriodization.card_ge_of_measurable_coloring
    hc hB hB_nn hkB
  omega

theorem measurableChromaticNumber_ge_of_supreme_le {m : ℕ} {B : ℝ}
    (hB : unitDistanceSupremeDensity ≤ B) (hB_nn : 0 ≤ B) (hmB : (m : ℝ) * B < 1) :
    m + 1 ≤ measurableChromaticNumber :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber_ge_of_supreme_le hB hB_nn hmB

end TruthMines.UnitDistanceDensity25D
