# Planar Unit-Equilateral-Triangle-Avoiding Upper Banach Density (`TruthMines.UnitEquilateralTriangleDensity`)

Lean 4 formalization targeting Optimization Constant `C₁₀₀`: the supremum of the upper Banach
density `d*(E)` over all Lebesgue-measurable planar sets `E ⊆ ℝ²` containing no unit equilateral
triangle.

## Current Verified Modules

- `Defs.lean` — Defines `Plane`, `IsUnitEquilateralTriangle`, `AvoidsUnitEquilateralTriangle`,
  `squareAt`, `squareDensityAt`, `upperBanachDensity`, and `unitEquilateralSupremeDensity`.
- `HorizontalStripLowerBound.lean` — Proves the vertical-gap polynomial identity
  `vertical_gap_quadratic_eq_three` (`4 (α² + α β + β²) = 3`) and establishes
  `avoidsUnitEquilateralTriangle_horizontalStrips` for the periodic horizontal strips of width
  `√3 / 2` (Erdős–Graham–Montgomery–Rothschild–Spencer–Straus, 1973).
- `AlgebraicProbe.lean` — Formalizes the coordinate ring `ℤ[ω, η]` (`ω = (1 + i √3) / 2`,
  `η = (5 + i √11) / 6`), proves the exact Euclidean bridge `dist_sq_toPlane_mul_144`, and
  certifies the 20-point, 18-triangle coupled Moser-spindle configuration yielding the upper bound
  `110559 / 200000 = 0.552795 < 691 / 1250 = 0.5528` (`K = 200000000`, `H(0) = 2363532`,
  `a = -15700286`, `B = 107399812`, `20` distinct pair radii, `249004` admissible masks).
